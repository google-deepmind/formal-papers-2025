module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dargaville, R. P. Smedley-Stevenson, P.
   N. Smith, C. C. Pain, "Solving advection equations with reduction multigrids on GPUs",
   arXiv:2508.17517v3, https://arxiv.org/abs/2508.17517. Original paper copyright (c) 2025 the
   author(s) (UK Ministry of Defence © Crown owned copyright 2025/AWE), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Multigrid
public import Papers.arxiv_2508_17517.AdvectionDiscretization
public import Papers.arxiv_2508_17517.AirgAlgorithm
public import Papers.arxiv_2508_17517.GmresPolynomials
public import Papers.arxiv_2508_17517.SplittingCleanup

import Papers.arxiv_2508_17517.ReductionMultigrid

/-!
# AIRG Storage/Cycle Complexity Bounds and End-to-End 2D Upwind Advection Pipeline

Formalization under standard Lean axioms of the AIRG storage and V-cycle work complexity
analysis, F-only vs. F+C smoothing memory savings, hierarchy-truncation tradeoffs, geometric
coarsening bounds, and end-to-end 2D structured upwind advection witnesses from Sections 2 and 3 of
Dargaville, Smedley-Stevenson, Smith, and Pain, "Solving advection equations with reduction
multigrids on GPUs" (`arXiv:2508.17517v3`).

## Main declarations

1. **Storage and cycle complexity, truncation tradeoff, and geometric coarsening**:
   `airgStorageNnz`, `fcSmoothStorageNnz`, `airgStorageNnz_le_fcSmoothStorageNnz`,
   `airgStorageComplexity`, `airgCycleWork`, `airgCycleComplexity`, `truncatedCycleWork`,
   `untruncatedCycleWork`, `truncatedCycleWork_le_untruncatedCycleWork_iff`,
   `coarseSolveComplexity_le_of_isGeometricCoarsening`,
   `airgStorageNnz_le_of_isGeometricCoarsening`, `airgCycleWork_le_of_isGeometricCoarsening`.
2. **End-to-end 2D upwind advection benchmarks**: `checkerboardF`,
   `isPMISRIndependent_upwindFDMatrix_checkerboardF`, `endToEnd_upwind2x2_piDivFour_witness`,
   `endToEnd_upwind3x3_piDivFour_witness`, `endToEnd_gridAligned_cyclicReduction_witness`,
   `upwindFDMatrix_vy_zero_slice_evenOdd_schurComplement_isTridiagonal`.

## Source correspondence

- `paper.tex` (`arXiv:2508.17517v3`):
  - Sections 2.1–2.4 & Section 3: `airgStorageComplexity`, `airgCycleComplexity`, F-only vs. F+C
    storage savings, automatic truncation work/storage tradeoffs, geometric coarsening complexity
    bounds, and 2D structured upwind advection benchmarks (`v = (cos(π/4), sin(π/4))` and
    grid-aligned `v = (1, 0)`).
-/

public section

open Polynomial

open scoped Matrix

namespace Papers.arxiv_2508_17517

private lemma inv_smul_one_eq {I : Type*} [Fintype I] [DecidableEq I] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix I I ℝ))⁻¹ = c⁻¹ • (1 : Matrix I I ℝ) :=
  Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul,
    Matrix.one_mul])

/-! ### 1. Storage Complexity, Cycle Complexity, Truncation Tradeoff, and Coarsening Bounds -/

section Complexity

/-- Total number of nonzero matrix entries stored during the AIRG solve (F-only smoothing):
`A_ff.nnz + A_fc.nnz + Z.nnz` on refined levels plus `A_coarsest.nnz` at the leaf. -/
noncomputable def airgStorageNnz.{v} :
    ∀ {n : Type v} {A : Matrix n n ℝ}, AirgHierarchy A → ℕ
  | _, A, .coarsest _ _ => A.nnz
  | _, A, @AirgHierarchy.refine _ instFn instDn _ F _ Z _ coarse =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      (cfBlock₁₁ A F).nnz + (cfBlock₁₂ A F).nnz + Z.nnz + airgStorageNnz coarse

/-- Non-coarsest AIRG stored nonzeros (summing `A_ff.nnz + A_fc.nnz + Z.nnz` over refined
levels only). -/
noncomputable def airgNonCoarsestStorageNnz.{v} :
    ∀ {n : Type v} {A : Matrix n n ℝ}, AirgHierarchy A → ℕ
  | _, _, .coarsest _ _ => 0
  | _, A, @AirgHierarchy.refine _ instFn instDn _ F _ Z _ coarse =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      (cfBlock₁₁ A F).nnz + (cfBlock₁₂ A F).nnz + Z.nnz + airgNonCoarsestStorageNnz coarse

/-- Storage nonzero count for `AirgSolveData`. -/
noncomputable def solveDataStorageNnz.{v} : ∀ {n : Type v}, AirgSolveData n → ℕ
  | _, .coarsest A_coarsest _ => A_coarsest.nnz
  | _, @AirgSolveData.refine _ instFn instDn _ A_ff A_fc _ Z coarse =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      A_ff.nnz + A_fc.nnz + Z.nnz + solveDataStorageNnz coarse

/-- `airgStorageNnz` counts precisely the matrices retained in `toSolveData H`. -/
theorem airgStorageNnz_eq_solveDataStorageNnz.{v} :
    ∀ {n : Type v} {A : Matrix n n ℝ} (H : AirgHierarchy A),
      airgStorageNnz H = solveDataStorageNnz (toSolveData H)
  | _, _, .coarsest _ _ => by simp [airgStorageNnz, toSolveData_coarsest, solveDataStorageNnz]
  | _, A, @AirgHierarchy.refine _ instFn instDn _ F _ Z _ coarse => by
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      rw [toSolveData_refine]
      dsimp only [airgStorageNnz, solveDataStorageNnz]
      rw [airgStorageNnz_eq_solveDataStorageNnz coarse]

/-- Total nonzeros when C-point smoothing is also performed (requiring full `A.nnz + Z.nnz` on
every refined level and `A_coarsest.nnz` at the leaf). -/
noncomputable def fcSmoothStorageNnz.{v} :
    ∀ {n : Type v} {A : Matrix n n ℝ}, AirgHierarchy A → ℕ
  | _, A, .coarsest _ _ => A.nnz
  | _, A, @AirgHierarchy.refine _ instFn instDn _ _ _ Z _ coarse =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      A.nnz + Z.nnz + fcSmoothStorageNnz coarse

/-- Sum of `A_cf.nnz + A_cc.nnz` dropped from solve-time storage across all refined levels. -/
noncomputable def droppedCBlocksStorageNnz.{v} :
    ∀ {n : Type v} {A : Matrix n n ℝ}, AirgHierarchy A → ℕ
  | _, _, .coarsest _ _ => 0
  | _, A, @AirgHierarchy.refine _ instFn instDn _ F _ _ _ coarse =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      (cfBlock₂₁ A F).nnz + (cfBlock₂₂ A F).nnz + droppedCBlocksStorageNnz coarse

/-- Exact identity `fcSmoothStorageNnz H = airgStorageNnz H + droppedCBlocksStorageNnz H`. -/
theorem fcSmoothStorageNnz_eq_airgStorageNnz_add.{v} :
    ∀ {n : Type v} {A : Matrix n n ℝ} (H : AirgHierarchy A),
      fcSmoothStorageNnz H = airgStorageNnz H + droppedCBlocksStorageNnz H
  | _, _, .coarsest _ _ => by
      simp [fcSmoothStorageNnz, airgStorageNnz, droppedCBlocksStorageNnz]
  | _, A, @AirgHierarchy.refine _ instFn instDn _ F _ Z _ coarse => by
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      dsimp only [fcSmoothStorageNnz, airgStorageNnz, droppedCBlocksStorageNnz]
      have ih := fcSmoothStorageNnz_eq_airgStorageNnz_add coarse
      have hannz := nnz_eq_sum_cfBlocks A F
      omega

/-- **F-only smoothing storage advantage**: `airgStorageNnz H ≤ fcSmoothStorageNnz H`. -/
theorem airgStorageNnz_le_fcSmoothStorageNnz {n : Type*} {A : Matrix n n ℝ}
    (H : AirgHierarchy A) : airgStorageNnz H ≤ fcSmoothStorageNnz H := by
  rw [fcSmoothStorageNnz_eq_airgStorageNnz_add H]; exact Nat.le_add_right _ _

/-- Strict F-only storage savings whenever any refined level has a nonzero `A_cf` or `A_cc`. -/
theorem airgStorageNnz_lt_fcSmoothStorageNnz_of_refine_ne_zero {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} {F : Finset n} {q_f : ℝ[X]} {Z : Matrix ↥(Fᶜ) F ℝ}
    {A_coarse : Matrix ↥(Fᶜ) ↥(Fᶜ) ℝ} {coarse : AirgHierarchy A_coarse}
    (hne : cfBlock₂₁ A F ≠ 0 ∨ cfBlock₂₂ A F ≠ 0) :
    airgStorageNnz (.refine A F q_f Z A_coarse coarse) <
      fcSmoothStorageNnz (.refine A F q_f Z A_coarse coarse) := by
  rw [fcSmoothStorageNnz_eq_airgStorageNnz_add]
  have hpos : 0 < droppedCBlocksStorageNnz (.refine A F q_f Z A_coarse coarse) := by
    dsimp only [droppedCBlocksStorageNnz]
    rcases hne with h21 | h22
    · have h0 : (cfBlock₂₁ A F).nnz ≠ 0 := mt Matrix.nnz_eq_zero_iff.mp h21; omega
    · have h0 : (cfBlock₂₂ A F).nnz ≠ 0 := mt Matrix.nnz_eq_zero_iff.mp h22; omega
  omega

/-- Solve storage complexity `airgStorageNnz H / A.nnz` (guarded to `0` when `A.nnz = 0`). -/
noncomputable def airgStorageComplexity {n : Type*} {A : Matrix n n ℝ}
    (H : AirgHierarchy A) : ℝ :=
  if A.nnz = 0 then 0 else (airgStorageNnz H : ℝ) / (A.nnz : ℝ)

/-- F+C smoothing storage complexity `fcSmoothStorageNnz H / A.nnz` (guarded at `0`). -/
noncomputable def fcSmoothStorageComplexity {n : Type*} {A : Matrix n n ℝ}
    (H : AirgHierarchy A) : ℝ :=
  if A.nnz = 0 then 0 else (fcSmoothStorageNnz H : ℝ) / (A.nnz : ℝ)

/-- When `0 < A.nnz`, `airgStorageComplexity H` equals the unguarded ratio
`(airgStorageNnz H : ℝ) / (A.nnz : ℝ)`. -/
theorem airgStorageComplexity_of_pos {n : Type*} {A : Matrix n n ℝ}
    (H : AirgHierarchy A) (hnnz : 0 < A.nnz) :
    airgStorageComplexity H = (airgStorageNnz H : ℝ) / (A.nnz : ℝ) := by
  rw [airgStorageComplexity, ite_eq_right hnnz.ne']

/-- Storage complexity with F-only smoothing never exceeds F+C storage complexity. -/
theorem airgStorageComplexity_le_fcSmoothStorageComplexity {n : Type*} {A : Matrix n n ℝ}
    (H : AirgHierarchy A) : airgStorageComplexity H ≤ fcSmoothStorageComplexity H := by
  rw [airgStorageComplexity, fcSmoothStorageComplexity]
  split_ifs with h0
  · exact le_rfl
  · exact div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (airgStorageNnz_le_fcSmoothStorageNnz H)) (Nat.cast_nonneg _)

/-- Nonzero SpMV work count on one refined level (`Z` restriction, `A_fc` coupling, and
`q_f.natDegree` matrix-free Horner SpMVs with `A_ff`). -/
noncomputable def airgLevelWork {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (F : Finset n) (q_f : ℝ[X]) (Z : Matrix ↥(Fᶜ) F ℝ) : ℕ :=
  Z.nnz + (cfBlock₁₂ A F).nnz + q_f.natDegree * (cfBlock₁₁ A F).nnz

/-- Total V-cycle SpMV nonzero work across `AirgHierarchy A`. -/
noncomputable def airgCycleWork.{v} :
    ∀ {n : Type v} {A : Matrix n n ℝ}, AirgHierarchy A → ℕ
  | _, A, .coarsest _ q_coarse => q_coarse.natDegree * A.nnz
  | _, A, @AirgHierarchy.refine _ instFn instDn _ F q_f Z _ coarse =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      airgLevelWork A F q_f Z + airgCycleWork coarse

/-- V-cycle complexity `airgCycleWork H / A.nnz` (guarded to `0` when `A.nnz = 0`). -/
noncomputable def airgCycleComplexity {n : Type*} {A : Matrix n n ℝ} (H : AirgHierarchy A) : ℝ :=
  if A.nnz = 0 then 0 else (airgCycleWork H : ℝ) / (A.nnz : ℝ)

/-- When `0 < A.nnz`, `airgCycleComplexity H` equals the unguarded ratio
`(airgCycleWork H : ℝ) / (A.nnz : ℝ)`. -/
theorem airgCycleComplexity_of_pos {n : Type*} {A : Matrix n n ℝ}
    (H : AirgHierarchy A) (hnnz : 0 < A.nnz) :
    airgCycleComplexity H = (airgCycleWork H : ℝ) / (A.nnz : ℝ) := by
  rw [airgCycleComplexity, ite_eq_right hnnz.ne']

/-- Exact Horner SpMV count match at a refined level: evaluating `q_f` over `cfBlock₁₁ A F` with
degree `< q_f.natDegree + 1` executes `q_f.natDegree` matrix-vector products. -/
theorem horner_spmv_count_eq_natDegree {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (F : Finset n) (q_f : ℝ[X]) (v : F → ℝ) :
    (hornerPolyEvalCount (cfBlock₁₁ A F)
        (List.ofFn fun i : Fin (q_f.natDegree + 1) ↦ q_f.coeff i) v).2 *
      (cfBlock₁₁ A F).nnz = q_f.natDegree * (cfBlock₁₁ A F).nnz := by
  rw [hornerPolyEvalCount_snd_eq_length_sub_one, List.length_ofFn, Nat.add_sub_cancel]

section TruncationTradeoff

/-- Cycle work for a hierarchy truncated at level `L` with coarse polynomial SpMV count `m_coarse`
on `A_L` having `nnzL` nonzeros. -/
def truncatedCycleWork (L : ℕ) (levelWork : ℕ → ℕ) (m_coarse nnzL : ℕ) : ℕ :=
  (∑ k ∈ Finset.range L, levelWork k) + m_coarse * nnzL

/-- Cycle work for an untruncated `L_full`-level hierarchy with leaf SpMV count `m_full` on
`A_{L_full}` having `nnzFull` nonzeros. -/
def untruncatedCycleWork (L_full : ℕ) (levelWork : ℕ → ℕ) (m_full nnzFull : ℕ) : ℕ :=
  (∑ k ∈ Finset.range L_full, levelWork k) + m_full * nnzFull

/-- Storage nonzeros for a hierarchy truncated at level `L`. -/
def truncatedStorageNnz (L : ℕ) (levelStorage : ℕ → ℕ) (nnzL : ℕ) : ℕ :=
  (∑ k ∈ Finset.range L, levelStorage k) + nnzL

/-- Storage nonzeros for an untruncated `L_full`-level hierarchy. -/
def untruncatedStorageNnz (L_full : ℕ) (levelStorage : ℕ → ℕ) (nnzFull : ℕ) : ℕ :=
  (∑ k ∈ Finset.range L_full, levelStorage k) + nnzFull

private lemma sum_range_eq_sum_range_add_Ico (f : ℕ → ℕ) {L L_full : ℕ} (hL : L ≤ L_full) :
    ∑ k ∈ Finset.range L_full, f k =
      (∑ k ∈ Finset.range L, f k) + ∑ k ∈ Finset.Ico L L_full, f k := by
  have hunion : Finset.range L_full = Finset.range L ∪ Finset.Ico L L_full := by
    ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range L) (Finset.Ico L L_full) :=
    Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
  rw [hunion, Finset.sum_union hdisj]

/-- **Exact truncation cycle-work tradeoff**: truncating at `L ≤ L_full` reduces cycle work iff
`m_coarse * nnzL ≤ (∑ k ∈ Finset.Ico L L_full, levelWork k) + m_full * nnzFull`. -/
theorem truncatedCycleWork_le_untruncatedCycleWork_iff {L L_full : ℕ} (hL : L ≤ L_full)
    (levelWork : ℕ → ℕ) (m_coarse nnzL m_full nnzFull : ℕ) :
    truncatedCycleWork L levelWork m_coarse nnzL ≤
        untruncatedCycleWork L_full levelWork m_full nnzFull ↔
      m_coarse * nnzL ≤ (∑ k ∈ Finset.Ico L L_full, levelWork k) + m_full * nnzFull := by
  rw [truncatedCycleWork, untruncatedCycleWork, sum_range_eq_sum_range_add_Ico levelWork hL,
    add_assoc]
  exact Nat.add_le_add_iff_left

/-- **Exact truncation storage tradeoff**: truncating at `L ≤ L_full` reduces storage iff
`nnzL ≤ (∑ k ∈ Finset.Ico L L_full, levelStorage k) + nnzFull`. -/
theorem truncatedStorageNnz_le_untruncatedStorageNnz_iff {L L_full : ℕ} (hL : L ≤ L_full)
    (levelStorage : ℕ → ℕ) (nnzL nnzFull : ℕ) :
    truncatedStorageNnz L levelStorage nnzL ≤ untruncatedStorageNnz L_full levelStorage nnzFull ↔
      nnzL ≤ (∑ k ∈ Finset.Ico L L_full, levelStorage k) + nnzFull := by
  rw [truncatedStorageNnz, untruncatedStorageNnz, sum_range_eq_sum_range_add_Ico levelStorage hL,
    add_assoc]
  exact Nat.add_le_add_iff_left

/-- Direct hierarchy-level truncation work comparison. -/
theorem airgCycleWork_coarsest_le_refine_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A_L : Matrix n n ℝ) (F_L : Finset n) (q_fL : ℝ[X]) (Z_L : Matrix ↥(F_Lᶜ) F_L ℝ)
    (A_next : Matrix ↥(F_Lᶜ) ↥(F_Lᶜ) ℝ) (child : AirgHierarchy A_next) (q_coarse : ℝ[X]) :
    airgCycleWork (.coarsest A_L q_coarse) ≤
        airgCycleWork (.refine A_L F_L q_fL Z_L A_next child) ↔
      q_coarse.natDegree * A_L.nnz ≤ airgLevelWork A_L F_L q_fL Z_L + airgCycleWork child :=
  Iff.rfl

/-- Direct hierarchy-level truncation storage comparison. -/
theorem airgStorageNnz_coarsest_le_refine_iff {n : Type*} [Fintype n] [DecidableEq n]
    (A_L : Matrix n n ℝ) (F_L : Finset n) (q_fL : ℝ[X]) (Z_L : Matrix ↥(F_Lᶜ) F_L ℝ)
    (A_next : Matrix ↥(F_Lᶜ) ↥(F_Lᶜ) ℝ) (child : AirgHierarchy A_next) (q_coarse : ℝ[X]) :
    airgStorageNnz (.coarsest A_L q_coarse) ≤
        airgStorageNnz (.refine A_L F_L q_fL Z_L A_next child) ↔
      (cfBlock₂₁ A_L F_L).nnz + (cfBlock₂₂ A_L F_L).nnz ≤ Z_L.nnz + airgStorageNnz child := by
  dsimp only [airgStorageNnz]; rw [nnz_eq_sum_cfBlocks A_L F_L]; omega

/-- **Weak-scaling coarse-solver relative work decay**: under geometric coarsening
`Matrix.IsGeometricCoarsening C_m L coarseNnz`, `(m_coarse * coarseNnz L) / coarseNnz 0` decays
as `(m_coarse : ℝ) / C_m ^ L`. -/
theorem coarseSolveComplexity_le_of_isGeometricCoarsening {C_m : ℝ} {L : ℕ}
    {coarseNnz : ℕ → ℕ} (hgeom : Matrix.IsGeometricCoarsening C_m L coarseNnz)
    (hn0 : 0 < coarseNnz 0) (m_coarse : ℕ) :
    (m_coarse * (coarseNnz L : ℝ)) / (coarseNnz 0 : ℝ) ≤ (m_coarse : ℝ) / C_m ^ L := by
  have hdec := hgeom.level_le (k := L) le_rfl
  rw [div_le_iff₀ (Nat.cast_pos.mpr hn0)]
  calc
    (m_coarse : ℝ) * (coarseNnz L : ℝ) ≤ (m_coarse : ℝ) * ((coarseNnz 0 : ℝ) / C_m ^ L) :=
      mul_le_mul_of_nonneg_left hdec (Nat.cast_nonneg _)
    _ = ((m_coarse : ℝ) / C_m ^ L) * (coarseNnz 0 : ℝ) := by ring

end TruncationTradeoff

section GeometricBounds

/-- Number of refinement levels above the coarsest leaf (`0` for `.coarsest`). -/
def AirgHierarchy.depth.{v} : ∀ {n : Type v} {A : Matrix n n ℝ}, AirgHierarchy A → ℕ
  | _, _, .coarsest _ _ => 0
  | _, _, @AirgHierarchy.refine _ instFn instDn _ _ _ _ _ coarse =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      coarse.depth + 1

/-- Matrix nonzero count `nnz A_k` at level `k` (`0` for `k > H.depth`). -/
noncomputable def AirgHierarchy.levelMatrixNnz.{v} :
    ∀ {n : Type v} {A : Matrix n n ℝ}, AirgHierarchy A → ℕ → ℕ
  | _, A, .coarsest _ _, 0 => A.nnz
  | _, _, .coarsest _ _, _ + 1 => 0
  | _, A, @AirgHierarchy.refine _ instFn instDn _ _ _ _ _ _, 0 =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      A.nnz
  | _, _, @AirgHierarchy.refine _ instFn instDn _ _ _ _ _ coarse, k + 1 =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      coarse.levelMatrixNnz k

/-- Solve storage nonzero count at level `k` (`0` for `k > H.depth`). -/
noncomputable def AirgHierarchy.levelStorageNnz.{v} :
    ∀ {n : Type v} {A : Matrix n n ℝ}, AirgHierarchy A → ℕ → ℕ
  | _, A, .coarsest _ _, 0 => A.nnz
  | _, _, .coarsest _ _, _ + 1 => 0
  | _, A, @AirgHierarchy.refine _ instFn instDn _ F _ Z _ _, 0 =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      (cfBlock₁₁ A F).nnz + (cfBlock₁₂ A F).nnz + Z.nnz
  | _, _, @AirgHierarchy.refine _ instFn instDn _ _ _ _ _ coarse, k + 1 =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      coarse.levelStorageNnz k

/-- Cycle SpMV nonzero work at level `k` (`0` for `k > H.depth`). -/
noncomputable def AirgHierarchy.levelWorkNnz.{v} :
    ∀ {n : Type v} {A : Matrix n n ℝ}, AirgHierarchy A → ℕ → ℕ
  | _, A, .coarsest _ q_coarse, 0 => q_coarse.natDegree * A.nnz
  | _, _, .coarsest _ _, _ + 1 => 0
  | _, A, @AirgHierarchy.refine _ instFn instDn _ F q_f Z _ _, 0 =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      airgLevelWork A F q_f Z
  | _, _, @AirgHierarchy.refine _ instFn instDn _ _ _ _ _ coarse, k + 1 =>
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      coarse.levelWorkNnz k

@[simp] theorem AirgHierarchy.levelMatrixNnz_zero.{v} :
    ∀ {n : Type v} {A : Matrix n n ℝ} (H : AirgHierarchy A), H.levelMatrixNnz 0 = A.nnz
  | _, _, .coarsest _ _ => rfl
  | _, _, @AirgHierarchy.refine _ instFn instDn _ _ _ _ _ _ => by
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      rfl

/-- `airgStorageNnz H` decomposes as `∑ k ∈ Finset.range (H.depth + 1), H.levelStorageNnz k`. -/
theorem airgStorageNnz_eq_sum_levelStorageNnz.{v} :
    ∀ {n : Type v} {A : Matrix n n ℝ} (H : AirgHierarchy A),
      airgStorageNnz H = ∑ k ∈ Finset.range (H.depth + 1), H.levelStorageNnz k
  | _, A, .coarsest _ _ => by
      simp [airgStorageNnz, AirgHierarchy.depth, AirgHierarchy.levelStorageNnz]
  | _, A, @AirgHierarchy.refine _ instFn instDn _ F _ Z _ coarse => by
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      dsimp only [airgStorageNnz, AirgHierarchy.depth]
      rw [Finset.sum_range_succ']
      simp only [AirgHierarchy.levelStorageNnz]
      rw [airgStorageNnz_eq_sum_levelStorageNnz coarse, add_comm]

/-- `airgNonCoarsestStorageNnz H` equals `∑ k ∈ Finset.range H.depth, H.levelStorageNnz k`. -/
theorem airgNonCoarsestStorageNnz_eq_sum.{v} :
    ∀ {n : Type v} {A : Matrix n n ℝ} (H : AirgHierarchy A),
      airgNonCoarsestStorageNnz H = ∑ k ∈ Finset.range H.depth, H.levelStorageNnz k
  | _, _, .coarsest _ _ => by simp [airgNonCoarsestStorageNnz, AirgHierarchy.depth]
  | _, A, @AirgHierarchy.refine _ instFn instDn _ F _ Z _ coarse => by
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      dsimp only [airgNonCoarsestStorageNnz, AirgHierarchy.depth]
      rw [Finset.sum_range_succ']
      simp only [AirgHierarchy.levelStorageNnz]
      rw [airgNonCoarsestStorageNnz_eq_sum coarse, add_comm]

/-- `airgCycleWork H` decomposes as `∑ k ∈ Finset.range (H.depth + 1), H.levelWorkNnz k`. -/
theorem airgCycleWork_eq_sum_levelWorkNnz.{v} :
    ∀ {n : Type v} {A : Matrix n n ℝ} (H : AirgHierarchy A),
      airgCycleWork H = ∑ k ∈ Finset.range (H.depth + 1), H.levelWorkNnz k
  | _, A, .coarsest _ q_coarse => by
      simp [airgCycleWork, AirgHierarchy.depth, AirgHierarchy.levelWorkNnz]
  | _, A, @AirgHierarchy.refine _ instFn instDn _ F q_f Z _ coarse => by
      let : Fintype _ := instFn
      let : DecidableEq _ := instDn
      dsimp only [airgCycleWork, AirgHierarchy.depth]
      rw [Finset.sum_range_succ']
      simp only [AirgHierarchy.levelWorkNnz]
      rw [airgCycleWork_eq_sum_levelWorkNnz coarse, add_comm]

/-- **Geometric storage complexity bound**: under `Matrix.IsGeometricCoarsening C_m H.depth
H.levelMatrixNnz` (`1 < C_m`) and per-level bound `(H.levelStorageNnz k : ℝ) ≤ c_s *
(H.levelMatrixNnz k : ℝ)` (`0 ≤ c_s`), `(airgStorageNnz H : ℝ) ≤ c_s * (C_m / (C_m - 1)) *
(A.nnz : ℝ)`. -/
theorem airgStorageNnz_le_of_isGeometricCoarsening {n : Type*} {A : Matrix n n ℝ}
    {H : AirgHierarchy A} {C_m c_s : ℝ}
    (hgeom : Matrix.IsGeometricCoarsening C_m H.depth H.levelMatrixNnz) (hcs : 0 ≤ c_s)
    (hbound : ∀ k ≤ H.depth, (H.levelStorageNnz k : ℝ) ≤ c_s * (H.levelMatrixNnz k : ℝ)) :
    (airgStorageNnz H : ℝ) ≤ c_s * (C_m / (C_m - 1)) * (A.nnz : ℝ) := by
  rw [airgStorageNnz_eq_sum_levelStorageNnz]
  push_cast
  have hsum : ∑ k ∈ Finset.range (H.depth + 1), (H.levelStorageNnz k : ℝ) ≤
      c_s * ∑ k ∈ Finset.range (H.depth + 1), (H.levelMatrixNnz k : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k hk ↦ hbound k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hgeom_sum := hgeom.sum_le_geom
  rw [AirgHierarchy.levelMatrixNnz_zero] at hgeom_sum
  calc
    ∑ k ∈ Finset.range (H.depth + 1), (H.levelStorageNnz k : ℝ)
        ≤ c_s * ∑ k ∈ Finset.range (H.depth + 1), (H.levelMatrixNnz k : ℝ) := hsum
    _ ≤ c_s * ((C_m / (C_m - 1)) * (A.nnz : ℝ)) := mul_le_mul_of_nonneg_left hgeom_sum hcs
    _ = c_s * (C_m / (C_m - 1)) * (A.nnz : ℝ) := by ring

/-- Factor-of-`2` storage complexity bound when `c_s = 1` and `2 ≤ C_m`. -/
theorem airgStorageComplexity_le_two_of_isGeometricCoarsening {n : Type*} {A : Matrix n n ℝ}
    {H : AirgHierarchy A} {C_m : ℝ}
    (hgeom : Matrix.IsGeometricCoarsening C_m H.depth H.levelMatrixNnz) (hC2 : 2 ≤ C_m)
    (hbound : ∀ k ≤ H.depth, H.levelStorageNnz k ≤ H.levelMatrixNnz k) :
    airgStorageComplexity H ≤ 2 := by
  rw [airgStorageComplexity]
  split_ifs with h0
  · norm_num
  · rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0))]
    have h1 := airgStorageNnz_le_of_isGeometricCoarsening hgeom zero_le_one (fun k hk ↦ by
      simpa using (Nat.cast_le (α := ℝ)).mpr (hbound k hk))
    have hratio : C_m / (C_m - 1) ≤ 2 := by
      rw [div_le_iff₀ (by linarith : 0 < C_m - 1)]; linarith
    calc
      (airgStorageNnz H : ℝ) ≤ 1 * (C_m / (C_m - 1)) * (A.nnz : ℝ) := h1
      _ = (C_m / (C_m - 1)) * (A.nnz : ℝ) := by ring
      _ ≤ 2 * (A.nnz : ℝ) := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)

/-- **Geometric V-cycle work complexity bound**: connects `airgCycleWork H` directly to
`Matrix.vCycleWork` and `Matrix.IsGeometricCoarsening`. -/
theorem airgCycleWork_le_of_isGeometricCoarsening {n : Type*} {A : Matrix n n ℝ}
    {H : AirgHierarchy A} {C_m w_smooth w_coarse : ℝ}
    (hgeom : Matrix.IsGeometricCoarsening C_m H.depth H.levelMatrixNnz)
    (hw : 0 ≤ max w_smooth w_coarse)
    (hs : ∀ k < H.depth, (H.levelWorkNnz k : ℝ) ≤ w_smooth * (H.levelMatrixNnz k : ℝ))
    (hc : (H.levelWorkNnz H.depth : ℝ) ≤ w_coarse * (H.levelMatrixNnz H.depth : ℝ)) :
    (airgCycleWork H : ℝ) ≤ Matrix.vCycleWork H.depth H.levelMatrixNnz w_smooth w_coarse ∧
      (airgCycleWork H : ℝ) ≤ (C_m / (C_m - 1)) * max w_smooth w_coarse * (A.nnz : ℝ) := by
  have hvc :
      (airgCycleWork H : ℝ) ≤ Matrix.vCycleWork H.depth H.levelMatrixNnz w_smooth w_coarse := by
    rw [airgCycleWork_eq_sum_levelWorkNnz, Finset.sum_range_succ, Matrix.vCycleWork_def]
    push_cast
    exact add_le_add (Finset.sum_le_sum fun k hk ↦ hs k (Finset.mem_range.mp hk)) hc
  refine ⟨hvc, ?_⟩
  have hbound := hgeom.vCycleWork_le hw
  rw [AirgHierarchy.levelMatrixNnz_zero] at hbound
  exact hvc.trans hbound

end GeometricBounds

end Complexity

/-! ### 2. End-to-End Intended-Domain Pipeline on 2D Upwind Advection -/

section EndToEndUpwindAdvection

/-- Red-black checkerboard F-point splitting `{(i, j) | (i + j) % 2 = 0}` on the `N_x × N_y`
structured lexicographic grid. -/
def checkerboardF (Nx Ny : ℕ) : Finset (Fin Nx ×ₗ Fin Ny) :=
  Finset.univ.filter fun p ↦ ((ofLex p).1.val + (ofLex p).2.val) % 2 = 0

@[simp, grind =] theorem mem_checkerboardF_iff {Nx Ny : ℕ} (p : Fin Nx ×ₗ Fin Ny) :
    p ∈ checkerboardF Nx Ny ↔ ((ofLex p).1.val + (ofLex p).2.val) % 2 = 0 := by
  simp [checkerboardF]

private lemma upwindFDMatrix_apply_eq_zero_of_same_parity {Nx Ny : ℕ} (hx hy vx vy : ℝ)
    {p q : Fin Nx ×ₗ Fin Ny} (hpq : p ≠ q)
    (hpar : ((ofLex p).1.val + (ofLex p).2.val) % 2 =
      ((ofLex q).1.val + (ofLex q).2.val) % 2) :
    upwindFDMatrix Nx Ny hx hy vx vy p q = 0 := by
  refine upwindFDMatrix_apply_of_ne hx hy vx vy hpq ?_ ?_
  · rintro ⟨_, h2⟩; have h2' : (ofLex p).2.val = (ofLex q).2.val := congrArg Fin.val h2; omega
  · rintro ⟨h1, _⟩; have h1' : (ofLex p).1.val = (ofLex q).1.val := congrArg Fin.val h1; omega

/-- For any grid dimensions `N_x, N_y`, `checkerboardF N_x N_y` is a threshold-`0` PMISR
independent set of `upwindFDMatrix N_x N_y h_x h_y v_x v_y`. -/
theorem isPMISRIndependent_upwindFDMatrix_checkerboardF (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    IsPMISRIndependent (upwindFDMatrix Nx Ny hx hy vx vy) 0 (checkerboardF Nx Ny) := by
  rw [isPMISRIndependent_iff]
  intro p hp q hq hpq hs
  rw [strongAdj_zero_iff, Matrix.offDiagAdj_iff] at hs
  rw [mem_checkerboardF_iff] at hp hq
  exact hs.2 (upwindFDMatrix_apply_eq_zero_of_same_parity hx hy vx vy hpq (hp.trans hq.symm))

/-- On `checkerboardF N_x N_y`, `cfBlock₁₁ (upwindFDMatrix N_x N_y h_x h_y v_x v_y)` equals the
scaled identity `(v_x / h_x + v_y / h_y) • 1`. -/
theorem cfBlock₁₁_upwindFDMatrix_checkerboardF (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    cfBlock₁₁ (upwindFDMatrix Nx Ny hx hy vx vy) (checkerboardF Nx Ny) =
      (vx / hx + vy / hy) • (1 : Matrix (checkerboardF Nx Ny) (checkerboardF Nx Ny) ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hi := (mem_checkerboardF_iff i.1).mp i.2
    have hj := (mem_checkerboardF_iff j.1).mp j.2
    simp only [cfBlock₁₁_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]
    exact upwindFDMatrix_apply_eq_zero_of_same_parity hx hy vx vy
      (Subtype.coe_ne_coe.mpr hij) (hi.trans hj.symm)

/-- On `(checkerboardF N_x N_y)ᶜ`, `cfBlock₂₂` of `upwindFDMatrix` equals
`(v_x / h_x + v_y / h_y) • 1`. -/
theorem cfBlock₂₂_upwindFDMatrix_checkerboardF (Nx Ny : ℕ) (hx hy vx vy : ℝ) :
    cfBlock₂₂ (upwindFDMatrix Nx Ny hx hy vx vy) (checkerboardF Nx Ny) =
      (vx / hx + vy / hy) •
        (1 : Matrix ↥((checkerboardF Nx Ny)ᶜ) ↥((checkerboardF Nx Ny)ᶜ) ℝ) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have hi' : ((ofLex i.1).1.val + (ofLex i.1).2.val) % 2 = 1 := by
      have hm := Finset.mem_compl.mp i.2; rw [mem_checkerboardF_iff] at hm; omega
    have hj' : ((ofLex j.1).1.val + (ofLex j.1).2.val) % 2 = 1 := by
      have hm := Finset.mem_compl.mp j.2; rw [mem_checkerboardF_iff] at hm; omega
    simp only [cfBlock₂₂_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero]
    exact upwindFDMatrix_apply_eq_zero_of_same_parity hx hy vx vy
      (Subtype.coe_ne_coe.mpr hij) (hi'.trans hj'.symm)

/-- When `h_x, h_y > 0`, `v_x, v_y ≥ 0`, and `v_x + v_y > 0`, `cfBlock₁₁` on
`checkerboardF N_x N_y` is strictly row diagonally dominant and `IsUnit`, and DDC cleanup leaves
`checkerboardF N_x N_y` intact. -/
theorem ddcCleanupPass_upwindFDMatrix_checkerboardF (Nx Ny : ℕ) {hx hy vx vy : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (hvx : 0 ≤ vx) (hvy : 0 ≤ vy) (hv : 0 < vx + vy) :
    let A := upwindFDMatrix Nx Ny hx hy vx vy
    let F := checkerboardF Nx Ny
    ddcCleanupPass A F 1 = F ∧ (cfBlock₁₁ A F).IsDiag ∧ IsUnit (cfBlock₁₁ A F) := by
  intro A F
  have hd : vx / hx + vy / hy ≠ 0 := by
    rcases eq_or_lt_of_le hvx with rfl | hvx_pos
    · have hvy_pos : 0 < vy := by linarith
      exact (by positivity : 0 < 0 / hx + vy / hy).ne'
    · exact (by positivity : 0 < vx / hx + vy / hy).ne'
  have hpmisr : IsPMISRIndependent A 0 F :=
    isPMISRIndependent_upwindFDMatrix_checkerboardF Nx Ny hx hy vx vy
  have hdiag : ∀ i ∈ F, A i i ≠ 0 := fun i _ ↦ by simpa [A] using hd
  have hstrict := isStrictlyRowDiagDominant_fineSubmatrix_of_isPMISRIndependent_zero hpmisr hdiag
  have hddc : ddcCleanupPass A F 1 = F := by
    ext i; rw [mem_ddcCleanupPass]
    refine ⟨fun h ↦ h.1, fun hi ↦ ⟨hi, ?_⟩⟩
    simpa [one_mul] using (isStrictlyRowDiagDominant_fineSubmatrix_iff A F).mp hstrict i hi
  exact ⟨hddc, isDiag_cfBlock₁₁_of_isPMISRIndependent_zero hpmisr,
    isUnit_cfBlock₁₁_of_isPMISRIndependent_zero hpmisr hdiag⟩

private lemma isUnit_smul_one {I : Type*} [Fintype I] [DecidableEq I] {c : ℝ} (hc : c ≠ 0) :
    IsUnit (c • (1 : Matrix I I ℝ)) :=
  isUnit_iff_exists_inv.mpr ⟨c⁻¹ • (1 : Matrix I I ℝ), by
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, one_smul, Matrix.one_mul]⟩

private lemma twoByTwo_Z_mul_Afc_zero {vx vy : ℝ} :
    let A := upwindFDMatrix 2 2 1 1 vx vy
    let F := checkerboardF 2 2
    idealRestrictionBlock (cfBlock₁₁ A F) (cfBlock₂₁ A F) * cfBlock₁₂ A F = 0 := by
  intro A F
  ext c₁ c₂
  simp only [idealRestrictionBlock_def, Matrix.neg_mul, Matrix.neg_apply, Matrix.zero_apply]
  rw [neg_eq_zero, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  have hc₂_sum : ((ofLex c₂.1).1.val + (ofLex c₂.1).2.val) % 2 = 1 := by
    have hm := Finset.mem_compl.mp c₂.2; rw [mem_checkerboardF_iff] at hm; omega
  by_cases hf00 : f.1 = toLex ((0 : Fin 2), (0 : Fin 2))
  · have hfc0 : cfBlock₁₂ A F f c₂ = 0 := by
      rw [cfBlock₁₂_apply, hf00]
      refine upwindFDMatrix_apply_of_ne 1 1 vx vy (fun h ↦ by rw [← h] at hc₂_sum; simp at hc₂_sum)
        (fun ⟨h1, _⟩ ↦ by simp at h1) (fun ⟨_, h2⟩ ↦ by simp at h2)
    rw [hfc0, mul_zero]
  · have hf11 : f.1 = toLex ((1 : Fin 2), (1 : Fin 2)) := by
      rcases f with ⟨fval, hfmem⟩
      rw [mem_checkerboardF_iff] at hfmem
      have hor : fval = toLex ((0 : Fin 2), (0 : Fin 2)) ∨
          fval = toLex ((1 : Fin 2), (1 : Fin 2)) := by
        revert fval hfmem; decide
      exact hor.resolve_left hf00
    have hcf0 : cfBlock₂₁ A F c₁ f = 0 := by
      rw [cfBlock₂₁_apply, hf11]
      refine upwindFDMatrix_apply_of_ne 1 1 vx vy
        (fun h ↦ (Finset.mem_compl.mp c₁.2) (by rw [h, mem_checkerboardF_iff]; simp))
        (fun ⟨h1, _⟩ ↦ by simp at h1; omega) (fun ⟨_, h2⟩ ↦ by simp at h2; omega)
    have hinv_diag : (cfBlock₁₁ A F)⁻¹.IsDiag := by
      rw [cfBlock₁₁_upwindFDMatrix_checkerboardF]
      by_cases hc0 : vx / 1 + vy / 1 = 0
      · rw [hc0, zero_smul, Matrix.inv_zero]; exact Matrix.isDiag_zero
      · rw [inv_smul_one_eq hc0]; intro x y hxy; simp [hxy]
    have hcol : (cfBlock₂₁ A F * (cfBlock₁₁ A F)⁻¹) c₁ f = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun g _ ↦ ?_
      by_cases hgf : g = f
      · subst hgf; rw [hcf0, zero_mul]
      · rw [hinv_diag hgf, mul_zero]
    rw [hcol, zero_mul]

/-- **End-to-end 2×2 2D upwind advection pipeline witness** at `v = (cos(π/4), sin(π/4))`:
unites the continuous PDE (`advectionOp`, `advection_uniqueness`), the upwind discretization
`upwindFDMatrix 2 2 1 1 (cos(π/4)) (sin(π/4))`, threshold-`0` PMISR + DDC splitting
`checkerboardF 2 2`, `airgBuildLevel` with `1`-step GMRES polynomials, the 2-level `AirgHierarchy`,
exact 1-V-cycle convergence `A *ᵥ airgVCycleStep H b x₀ = b`, and strict F-only storage savings. -/
theorem endToEnd_upwind2x2_piDivFour_witness :
    let vx := Real.cos (Real.pi / 4)
    let vy := Real.sin (Real.pi / 4)
    let v : Fin 2 → ℝ := ![vx, vy]
    let A := upwindFDMatrix 2 2 1 1 vx vy
    let F := checkerboardF 2 2
    let b_f : EuclideanSpace ℝ F := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let lvl := airgBuildLevel A F b_f 1 0 0
    let b_c : EuclideanSpace ℝ ↥(Fᶜ) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let q_c := gmresInversePoly lvl.aCoarse b_c 1
    let H : AirgHierarchy A := AirgHierarchy.ofLevel lvl (.coarsest lvl.aCoarse q_c)
    (0 < v 0 ∧ 0 < v 1) ∧
      (∀ u₁ u₂ : (Fin 2 → ℝ) → ℝ, DifferentiableOn ℝ u₁ (advectionDomain 1 1) →
        DifferentiableOn ℝ u₂ (advectionDomain 1 1) →
        (∀ y ∈ advectionDomain 1 1, advectionOp v u₁ y = advectionOp v u₂ y) →
        (∀ y ∈ inflowBoundary 1 1 v, u₁ y = u₂ y) →
        ∀ x ∈ advectionDomain 1 1, u₁ x = u₂ x) ∧
      A.IsLowerTriangular ∧ A.IsRowDiagDominant ∧ IsUnit A ∧
      IsPMISRIndependent A 0 F ∧ ddcCleanupPass A F 1 = F ∧
      (cfBlock₁₁ A F).IsDiag ∧ IsUnit (cfBlock₁₁ A F) ∧
      lvl.Z = idealRestrictionBlock (cfBlock₁₁ A F) (cfBlock₂₁ A F) ∧
      lvl.aCoarse = Real.sqrt 2 • (1 : Matrix ↥(Fᶜ) ↥(Fᶜ) ℝ) ∧
      IsExactAirgHierarchy H ∧
      (∀ b x₀ : (Fin 2 ×ₗ Fin 2) → ℝ, A *ᵥ airgVCycleStep H b x₀ = b) ∧
      airgStorageNnz H < fcSmoothStorageNnz H := by
  intro vx vy v A F b_f lvl b_c q_c H
  have hvx_eq : vx = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hvy_eq : vy = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hvx : 0 < vx := by rw [hvx_eq]; positivity
  have hvy : 0 < vy := by rw [hvy_eq]; positivity
  have hd_eq : vx / 1 + vy / 1 = Real.sqrt 2 := by rw [div_one, div_one, hvx_eq, hvy_eq]; ring
  have hd_ne : Real.sqrt 2 ≠ 0 := by positivity
  have h11_eq : cfBlock₁₁ A F = Real.sqrt 2 • (1 : Matrix F F ℝ) := by
    rw [cfBlock₁₁_upwindFDMatrix_checkerboardF, hd_eq]
  have h22_eq : cfBlock₂₂ A F = Real.sqrt 2 • (1 : Matrix ↥(Fᶜ) ↥(Fᶜ) ℝ) := by
    rw [cfBlock₂₂_upwindFDMatrix_checkerboardF, hd_eq]
  have hbf_ne : b_f ≠ 0 := fun h0 ↦ by
    have h := congr_fun (congr_arg WithLp.ofLp h0) ⟨toLex ((0 : Fin 2), (0 : Fin 2)), by simp [F]⟩
    norm_num [b_f] at h
  have hbc_ne : b_c ≠ 0 := fun h0 ↦ by
    have h := congr_fun (congr_arg WithLp.ofLp h0) ⟨toLex ((0 : Fin 2), (1 : Fin 2)), by simp [F]⟩
    norm_num [b_c] at h
  have hddc := ddcCleanupPass_upwindFDMatrix_checkerboardF 2 2 zero_lt_one zero_lt_one
    hvx.le hvy.le (add_pos hvx hvy)
  have hqf : aeval (cfBlock₁₁ A F) (gmresInversePoly (cfBlock₁₁ A F) b_f 1) =
      (cfBlock₁₁ A F)⁻¹ := by
    rw [h11_eq]; exact aeval_gmresInversePoly_eq_inv_of_smul_one hd_ne le_rfl hbf_ne
  have hhat : lvl.bHat = (cfBlock₁₁ A F)⁻¹ :=
    airgBuildLevel_B_hat_eq_inv_of_isDiag hddc.2.1 (fun i ↦ by rw [h11_eq]; simp [hd_ne]) hqf
  have hZ : lvl.Z = idealRestrictionBlock (cfBlock₁₁ A F) (cfBlock₂₁ A F) :=
    airgBuildLevel_Z_eq_ideal le_rfl hhat
  have hAc_eq : lvl.aCoarse = Real.sqrt 2 • (1 : Matrix ↥(Fᶜ) ↥(Fᶜ) ℝ) := by
    rw [airgBuildLevel_A_coarse_of_nonpos A F b_f 1 0 le_rfl, hZ, twoByTwo_Z_mul_Afc_zero,
      add_zero, h22_eq]
  have hAc_unit : IsUnit lvl.aCoarse := by rw [hAc_eq]; exact isUnit_smul_one hd_ne
  have hqc : aeval lvl.aCoarse q_c = lvl.aCoarse⁻¹ := by
    dsimp only [q_c]; rw [hAc_eq]
    exact aeval_gmresInversePoly_eq_inv_of_smul_one hd_ne le_rfl hbc_ne
  have hex : IsExactAirgHierarchy H :=
    isExactAirgHierarchy_of_airgBuildLevel_isDiag hddc.2.2 hddc.2.1
      (fun i ↦ by rw [h11_eq]; simp [hd_ne]) hqf le_rfl le_rfl
      (.coarsest lvl.aCoarse q_c) ((isExactAirgHierarchy_coarsest _ _).mpr ⟨hAc_unit, hqc⟩)
  have hne22 : cfBlock₂₂ A F ≠ 0 := fun h0 ↦ by
    have hc0 : cfBlock₂₂ A F ⟨toLex (0, 1), by simp [F]⟩ ⟨toLex (0, 1), by simp [F]⟩ = 0 := by
      rw [h0]; rfl
    rw [h22_eq] at hc0; simp [hd_ne] at hc0
  exact ⟨⟨hvx, hvy⟩, fun u₁ u₂ hu₁ hu₂ hpde hbc ↦
      advection_uniqueness zero_lt_one zero_lt_one (fun h0 ↦ hvx.ne' (congrFun h0 0))
        hu₁ hu₂ hpde hbc,
    upwindFDMatrix_isLowerTriangular 2 2 1 1 vx vy,
    upwindFDMatrix_isRowDiagDominant 2 2 zero_lt_one zero_lt_one hvx.le hvy.le,
    upwindFDMatrix_isUnit 2 2 zero_lt_one zero_lt_one hvx.le hvy.le (add_pos hvx hvy),
    isPMISRIndependent_upwindFDMatrix_checkerboardF 2 2 1 1 vx vy, hddc.1, hddc.2.1, hddc.2.2,
    hZ, hAc_eq, hex, fun b x₀ ↦ (airgVCycleStep_exact hex b x₀).2,
    by dsimp only [H]; rw [AirgHierarchy.ofLevel_def]
       exact airgStorageNnz_lt_fcSmoothStorageNnz_of_refine_ne_zero (Or.inr hne22)⟩

private lemma threeByThree_coarse_mul_zero {vx vy : ℝ} (p q : Fin 3 ×ₗ Fin 3)
    (hsum : ∀ r : Fin 3 ×ₗ Fin 3, r ∈ checkerboardF 3 3 →
      upwindFDMatrix 3 3 (1 / 3) (1 / 3) vx vy p r = 0 ∨
      upwindFDMatrix 3 3 (1 / 3) (1 / 3) vx vy r q = 0) :
    let A := upwindFDMatrix 3 3 (1 / 3) (1 / 3) vx vy
    let F := checkerboardF 3 3
    ∀ (hp : p ∈ Fᶜ) (hq : q ∈ Fᶜ),
      (idealRestrictionBlock (cfBlock₁₁ A F) (cfBlock₂₁ A F) * cfBlock₁₂ A F)
        ⟨p, hp⟩ ⟨q, hq⟩ = 0 := by
  intro A F hp hq
  simp only [idealRestrictionBlock_def, Matrix.neg_mul, Matrix.neg_apply]
  rw [neg_eq_zero, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  have hinv_diag : (cfBlock₁₁ A F)⁻¹.IsDiag := by
    rw [cfBlock₁₁_upwindFDMatrix_checkerboardF]
    by_cases hc0 : vx / (1 / 3) + vy / (1 / 3) = 0
    · rw [hc0, zero_smul, Matrix.inv_zero]; exact Matrix.isDiag_zero
    · rw [inv_smul_one_eq hc0]; intro a b hab; simp [hab]
  have hrow : (cfBlock₂₁ A F * (cfBlock₁₁ A F)⁻¹) ⟨p, hp⟩ r =
      A p r.1 * (cfBlock₁₁ A F)⁻¹ r r := by
    rw [Matrix.mul_apply, Finset.sum_eq_single r]
    · rw [cfBlock₂₁_apply]
    · intro x _ hxr; rw [hinv_diag hxr, mul_zero]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  rw [hrow]
  rcases hsum r.1 r.2 with hpr | hrq
  · rw [cfBlock₁₂_apply,
      show A p r.1 = upwindFDMatrix 3 3 (1 / 3) (1 / 3) vx vy p r.1 from rfl, hpr,
      zero_mul, zero_mul]
  · rw [cfBlock₁₂_apply,
      show A r.1 q = upwindFDMatrix 3 3 (1 / 3) (1 / 3) vx vy r.1 q from rfl, hrq,
      mul_zero]

private lemma upwind3_apply_ne_zero_sum_eq {vx vy : ℝ} {p q : Fin 3 ×ₗ Fin 3} (hpq : p ≠ q)
    (hnz : upwindFDMatrix 3 3 (1 / 3) (1 / 3) vx vy p q ≠ 0) :
    (ofLex p).1.val + (ofLex p).2.val = (ofLex q).1.val + (ofLex q).2.val + 1 := by
  by_contra h
  exact hnz (upwindFDMatrix_apply_of_ne (1 / 3) (1 / 3) vx vy hpq
    (fun ⟨h1, h2⟩ ↦ h (by rw [h1, congrArg Fin.val h2]; omega))
    (fun ⟨h1, h2⟩ ↦ h (by rw [congrArg Fin.val h1, h2]; omega)))

private lemma upwind3_12_to_01_only {vx vy : ℝ} (r : checkerboardF 3 3)
    (hr1 : r.1 ≠ toLex ((0 : Fin 3), (2 : Fin 3)))
    (hr2 : r.1 ≠ toLex ((1 : Fin 3), (1 : Fin 3))) :
    upwindFDMatrix 3 3 (1 / 3) (1 / 3) vx vy (toLex ((1 : Fin 3), (2 : Fin 3))) r.1 *
      upwindFDMatrix 3 3 (1 / 3) (1 / 3) vx vy r.1 (toLex ((0 : Fin 3), (1 : Fin 3))) = 0 := by
  by_cases hpr : upwindFDMatrix 3 3 (1 / 3) (1 / 3) vx vy (toLex ((1 : Fin 3), (2 : Fin 3))) r.1 = 0
  · rw [hpr, zero_mul]
  · have hne1 : toLex ((1 : Fin 3), (2 : Fin 3)) ≠ r.1 := fun h ↦ by
      have hm := (mem_checkerboardF_iff r.1).mp r.2; rw [← h] at hm; simp at hm
    have hnot : False := by
      have h0 := upwindFDMatrix_apply_of_ne (1 / 3) (1 / 3) vx vy hne1
      rcases r with ⟨rval, hrm⟩
      have hi1 : ¬ ((1 : ℕ) = (ofLex rval).1.val + 1 ∧ (2 : Fin 3) = (ofLex rval).2) :=
        fun ⟨h1, h2⟩ ↦ hr1 (ofLex.injective (Prod.ext (Fin.ext (by simp; omega)) h2.symm))
      have hi2 : ¬ ((1 : Fin 3) = (ofLex rval).1 ∧ (2 : ℕ) = (ofLex rval).2.val + 1) :=
        fun ⟨h1, h2⟩ ↦ hr2 (ofLex.injective (Prod.ext h1.symm (Fin.ext (by simp; omega))))
      exact hpr (h0 hi1 hi2)
    exact False.elim hnot

/-- **End-to-end 3×3 2D upwind advection 3-level witness** at `v = (cos(π/4), sin(π/4))`:
builds a genuinely 3-level AIRG hierarchy (`9 → 4 → 2`) whose level-1 coarse matrix `A₁` is
asymmetric and non-diagonal (`¬ A₁.IsDiag`), applies threshold-`0` PMISR + DDC on both level 0
and level 1, and proves exact 1-V-cycle convergence `A *ᵥ airgVCycleStep H b x₀ = b`. -/
theorem endToEnd_upwind3x3_piDivFour_witness :
    let vx := Real.cos (Real.pi / 4)
    let vy := Real.sin (Real.pi / 4)
    let A := upwindFDMatrix 3 3 (1 / 3) (1 / 3) vx vy
    let F₀ := checkerboardF 3 3
    let b_f0 : EuclideanSpace ℝ F₀ := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let lvl₀ := airgBuildLevel A F₀ b_f0 1 0 0
    let A₁ := lvl₀.aCoarse
    let F₁ : Finset ↥(F₀ᶜ) :=
      Finset.univ.filter fun c ↦ (ofLex c.1).1.val + (ofLex c.1).2.val = 1
    let b_f1 : EuclideanSpace ℝ F₁ := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let lvl₁ := airgBuildLevel A₁ F₁ b_f1 1 0 0
    let b_c2 : EuclideanSpace ℝ ↥(F₁ᶜ) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let q_c2 := gmresInversePoly lvl₁.aCoarse b_c2 1
    let H : AirgHierarchy A :=
      AirgHierarchy.ofLevel lvl₀ (AirgHierarchy.ofLevel lvl₁ (.coarsest lvl₁.aCoarse q_c2))
    IsPMISRIndependent A 0 F₀ ∧ ddcCleanupPass A F₀ 1 = F₀ ∧
      ¬ A₁.IsDiag ∧
      IsPMISRIndependent A₁ 0 F₁ ∧ ddcCleanupPass A₁ F₁ 1 = F₁ ∧
      (cfBlock₁₁ A₁ F₁).IsDiag ∧ IsUnit (cfBlock₁₁ A₁ F₁) ∧
      IsExactAirgHierarchy H ∧
      (∀ b x₀ : (Fin 3 ×ₗ Fin 3) → ℝ, A *ᵥ airgVCycleStep H b x₀ = b) ∧
      airgStorageNnz H < fcSmoothStorageNnz H := by
  intro vx vy A F₀ b_f0 lvl₀ A₁ F₁ b_f1 lvl₁ b_c2 q_c2 H
  have hvx_eq : vx = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hvy_eq : vy = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hvx : 0 < vx := by rw [hvx_eq]; positivity
  have hvy : 0 < vy := by rw [hvy_eq]; positivity
  have hh : (0 : ℝ) < 1 / 3 := by norm_num
  have hd_eq : vx / (1 / 3) + vy / (1 / 3) = 3 * Real.sqrt 2 := by
    rw [hvx_eq, hvy_eq]; ring
  have hd_ne : 3 * Real.sqrt 2 ≠ 0 := by positivity
  have h11_0 : cfBlock₁₁ A F₀ = (3 * Real.sqrt 2) • (1 : Matrix F₀ F₀ ℝ) := by
    rw [cfBlock₁₁_upwindFDMatrix_checkerboardF, hd_eq]
  have h22_0 : cfBlock₂₂ A F₀ = (3 * Real.sqrt 2) • (1 : Matrix ↥(F₀ᶜ) ↥(F₀ᶜ) ℝ) := by
    rw [cfBlock₂₂_upwindFDMatrix_checkerboardF, hd_eq]
  have hbf0_ne : b_f0 ≠ 0 := fun h0 ↦ by
    have h := congr_fun (congr_arg WithLp.ofLp h0) ⟨toLex ((0 : Fin 3), (0 : Fin 3)), by simp [F₀]⟩
    norm_num [b_f0] at h
  have hddc0 := ddcCleanupPass_upwindFDMatrix_checkerboardF 3 3 hh hh hvx.le hvy.le
    (add_pos hvx hvy)
  have hqf0 : aeval (cfBlock₁₁ A F₀) (gmresInversePoly (cfBlock₁₁ A F₀) b_f0 1) =
      (cfBlock₁₁ A F₀)⁻¹ := by
    rw [h11_0]; exact aeval_gmresInversePoly_eq_inv_of_smul_one hd_ne le_rfl hbf0_ne
  have hhat0 : lvl₀.bHat = (cfBlock₁₁ A F₀)⁻¹ :=
    airgBuildLevel_B_hat_eq_inv_of_isDiag hddc0.2.1 (fun i ↦ by rw [h11_0]; simp [hd_ne]) hqf0
  have hZ0 : lvl₀.Z = idealRestrictionBlock (cfBlock₁₁ A F₀) (cfBlock₂₁ A F₀) :=
    airgBuildLevel_Z_eq_ideal le_rfl hhat0
  have hA1_eq : A₁ = cfBlock₂₂ A F₀ +
      idealRestrictionBlock (cfBlock₁₁ A F₀) (cfBlock₂₁ A F₀) * cfBlock₁₂ A F₀ := by
    dsimp only [A₁]; rw [airgBuildLevel_A_coarse_of_nonpos A F₀ b_f0 1 0 le_rfl, hZ0]
  have hA1_not_diag : ¬ A₁.IsDiag := by
    intro hdiag
    let p₁ : ↥(F₀ᶜ) := ⟨toLex ((1 : Fin 3), (2 : Fin 3)), by simp [F₀]⟩
    let p₀ : ↥(F₀ᶜ) := ⟨toLex ((0 : Fin 3), (1 : Fin 3)), by simp [F₀]⟩
    have hpne : p₁ ≠ p₀ := by decide
    have h0 := hdiag hpne
    rw [hA1_eq, Matrix.add_apply, h22_0, Matrix.smul_apply, Matrix.one_apply_ne hpne,
      smul_eq_mul, mul_zero, zero_add, idealRestrictionBlock_def, Matrix.neg_mul,
      Matrix.neg_apply, neg_eq_zero] at h0
    have hinv_eq : (cfBlock₁₁ A F₀)⁻¹ = (3 * Real.sqrt 2)⁻¹ • (1 : Matrix F₀ F₀ ℝ) := by
      rw [h11_0]; exact inv_smul_one_eq hd_ne
    have hterm : ∀ r : F₀,
        (cfBlock₂₁ A F₀ * ((3 * Real.sqrt 2)⁻¹ • (1 : Matrix F₀ F₀ ℝ))) p₁ r *
          cfBlock₁₂ A F₀ r p₀ =
        (3 * Real.sqrt 2)⁻¹ * (A p₁.1 r.1 * A r.1 p₀.1) := fun r ↦ by
      rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
        cfBlock₂₁_apply, cfBlock₁₂_apply]; ring
    let r02 : F₀ := ⟨toLex ((0 : Fin 3), (2 : Fin 3)), by simp [F₀]⟩
    let r11 : F₀ := ⟨toLex ((1 : Fin 3), (1 : Fin 3)), by simp [F₀]⟩
    have hne_r : r02 ≠ r11 := by decide
    have hsum : ∑ r : F₀, A p₁.1 r.1 * A r.1 p₀.1 =
        A p₁.1 r02.1 * A r02.1 p₀.1 + A p₁.1 r11.1 * A r11.1 p₀.1 := by
      rw [← Finset.add_sum_erase Finset.univ (fun r : F₀ ↦ A p₁.1 r.1 * A r.1 p₀.1)
          (Finset.mem_univ r02),
        ← Finset.add_sum_erase (Finset.univ.erase r02)
          (fun r : F₀ ↦ A p₁.1 r.1 * A r.1 p₀.1)
          (Finset.mem_erase.mpr ⟨hne_r.symm, Finset.mem_univ r11⟩)]
      congr 1
      rw [add_eq_left]
      exact Finset.sum_eq_zero fun r hr ↦ upwind3_12_to_01_only r
        (fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1 (Subtype.ext h))
        (fun h ↦ (Finset.mem_erase.mp hr).1 (Subtype.ext h))
    have h1 : A p₁.1 r02.1 = -(3 * Real.sqrt 2 / 2) := by
      rw [show A p₁.1 r02.1 = -(vx / (1 / 3)) from
        upwindFDMatrix_apply_west (1 / 3) (1 / 3) vx vy (by decide) (by decide), hvx_eq]; ring
    have h2 : A r02.1 p₀.1 = -(3 * Real.sqrt 2 / 2) := by
      rw [show A r02.1 p₀.1 = -(vy / (1 / 3)) from
        upwindFDMatrix_apply_south (1 / 3) (1 / 3) vx vy (by decide) (by decide), hvy_eq]; ring
    have h3 : A p₁.1 r11.1 = -(3 * Real.sqrt 2 / 2) := by
      rw [show A p₁.1 r11.1 = -(vy / (1 / 3)) from
        upwindFDMatrix_apply_south (1 / 3) (1 / 3) vx vy (by decide) (by decide), hvy_eq]; ring
    have h4 : A r11.1 p₀.1 = -(3 * Real.sqrt 2 / 2) := by
      rw [show A r11.1 p₀.1 = -(vx / (1 / 3)) from
        upwindFDMatrix_apply_west (1 / 3) (1 / 3) vx vy (by decide) (by decide), hvx_eq]; ring
    rw [Matrix.mul_apply, hinv_eq] at h0
    simp_rw [hterm, ← Finset.mul_sum, hsum, h1, h2, h3, h4] at h0
    have hval : (3 * Real.sqrt 2)⁻¹ * (-(3 * Real.sqrt 2 / 2) * -(3 * Real.sqrt 2 / 2) +
        -(3 * Real.sqrt 2 / 2) * -(3 * Real.sqrt 2 / 2)) = 3 * Real.sqrt 2 / 2 := by
      field_simp; ring
    rw [hval] at h0
    have hpos : (0 : ℝ) < 3 * Real.sqrt 2 / 2 := by positivity
    linarith
  have hcompl_sum : ∀ c : ↥(F₀ᶜ),
      (ofLex c.1).1.val + (ofLex c.1).2.val = 1 ∨
        (ofLex c.1).1.val + (ofLex c.1).2.val = 3 := by
    intro ⟨cval, hc⟩
    have hm := Finset.mem_compl.mp hc
    rw [show F₀ = checkerboardF 3 3 from rfl, mem_checkerboardF_iff] at hm
    revert cval hm; decide
  have hA1_off : ∀ u v : ↥(F₀ᶜ),
      ((ofLex u.1).1.val + (ofLex u.1).2.val = (ofLex v.1).1.val + (ofLex v.1).2.val ∨
        (ofLex u.1).1.val + (ofLex u.1).2.val = 1) → u ≠ v → A₁ u v = 0 := by
    intro u v hcnd huv
    rw [hA1_eq, Matrix.add_apply, h22_0, Matrix.smul_apply, Matrix.one_apply_ne huv,
      smul_eq_mul, mul_zero, zero_add]
    refine threeByThree_coarse_mul_zero u.1 v.1 (fun r hr ↦ ?_) u.2 v.2
    have hrF : r ∈ F₀ := hr
    by_cases hur : u.1 = r
    · exact Or.inl (absurd (hur ▸ hrF) (Finset.mem_compl.mp u.2))
    · by_cases hrv : r = v.1
      · exact Or.inr (absurd (hrv ▸ hrF) (Finset.mem_compl.mp v.2))
      · by_contra hnot; push Not at hnot
        have hs1 := upwind3_apply_ne_zero_sum_eq hur hnot.1
        have hs2 := upwind3_apply_ne_zero_sum_eq hrv hnot.2
        rcases hcompl_sum v with hv1 | hv3 <;> rcases hcnd with h | h <;> omega
  have hA1_diag : ∀ u : ↥(F₀ᶜ), A₁ u u = 3 * Real.sqrt 2 := by
    intro u
    rw [hA1_eq, Matrix.add_apply, h22_0, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
    have hmul0 : (idealRestrictionBlock (cfBlock₁₁ A F₀) (cfBlock₂₁ A F₀) * cfBlock₁₂ A F₀) u u =
        0 := by
      refine threeByThree_coarse_mul_zero u.1 u.1 (fun r hr ↦ ?_) u.2 u.2
      have hur : u.1 ≠ r := fun h ↦ (Finset.mem_compl.mp u.2) (h ▸ hr)
      by_contra hnot; push Not at hnot
      have hs1 := upwind3_apply_ne_zero_sum_eq hur hnot.1
      have hs2 := upwind3_apply_ne_zero_sum_eq hur.symm hnot.2
      omega
    rw [hmul0, add_zero]
  have hpmisr1 : IsPMISRIndependent A₁ 0 F₁ := by
    rw [isPMISRIndependent_iff]
    intro u hu v hv huv hs
    rw [strongAdj_zero_iff, Matrix.offDiagAdj_iff] at hs
    exact hs.2 (hA1_off u v (Or.inr (Finset.mem_filter.mp hu).2) huv)
  have h11_1 : cfBlock₁₁ A₁ F₁ = (3 * Real.sqrt 2) • (1 : Matrix F₁ F₁ ℝ) := by
    ext u v; by_cases huv : u = v
    · subst huv; simp [hA1_diag]
    · simp only [cfBlock₁₁_apply, Matrix.smul_apply, Matrix.one_apply_ne huv, smul_eq_mul, mul_zero]
      exact hA1_off u.1 v.1 (Or.inr (Finset.mem_filter.mp u.2).2) (Subtype.coe_ne_coe.mpr huv)
  have h22_1 : cfBlock₂₂ A₁ F₁ = (3 * Real.sqrt 2) • (1 : Matrix ↥(F₁ᶜ) ↥(F₁ᶜ) ℝ) := by
    ext u v; by_cases huv : u = v
    · subst huv; simp [hA1_diag]
    · have hu : (ofLex u.1.1).1.val + (ofLex u.1.1).2.val = 3 := by
        have hm := Finset.mem_compl.mp u.2
        simp only [F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact (hcompl_sum u.1).resolve_left hm
      have hv : (ofLex v.1.1).1.val + (ofLex v.1.1).2.val = 3 := by
        have hm := Finset.mem_compl.mp v.2
        simp only [F₁, Finset.mem_filter, Finset.mem_univ, true_and] at hm
        exact (hcompl_sum v.1).resolve_left hm
      simp only [cfBlock₂₂_apply, Matrix.smul_apply, Matrix.one_apply_ne huv, smul_eq_mul, mul_zero]
      exact hA1_off u.1 v.1 (Or.inl (hu.trans hv.symm)) (Subtype.coe_ne_coe.mpr huv)
  have h12_1 : cfBlock₁₂ A₁ F₁ = 0 := by
    ext u v
    simp only [cfBlock₁₂_apply, Matrix.zero_apply]
    exact hA1_off u.1 v.1 (Or.inr (Finset.mem_filter.mp u.2).2)
      (fun h ↦ (Finset.mem_compl.mp v.2) (h ▸ u.2))
  have hddc1 : ddcCleanupPass A₁ F₁ 1 = F₁ := by
    ext u; rw [mem_ddcCleanupPass]
    refine ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, ?_⟩⟩
    have hdiag1 := isStrictlyRowDiagDominant_fineSubmatrix_of_isPMISRIndependent_zero hpmisr1
      (fun w _ ↦ by rw [hA1_diag]; exact hd_ne)
    simpa [one_mul] using (isStrictlyRowDiagDominant_fineSubmatrix_iff A₁ F₁).mp hdiag1 u hu
  have h11_1_diag : (cfBlock₁₁ A₁ F₁).IsDiag := isDiag_cfBlock₁₁_of_isPMISRIndependent_zero hpmisr1
  have h11_1_unit : IsUnit (cfBlock₁₁ A₁ F₁) :=
    isUnit_cfBlock₁₁_of_isPMISRIndependent_zero hpmisr1 (fun w _ ↦ by rw [hA1_diag]; exact hd_ne)
  have hbf1_ne : b_f1 ≠ 0 := fun h0 ↦ by
    have h := congr_fun (congr_arg WithLp.ofLp h0)
      ⟨⟨toLex ((0 : Fin 3), (1 : Fin 3)), by simp [F₀]⟩, by simp [F₁]⟩
    norm_num [b_f1] at h
  have hbc2_ne : b_c2 ≠ 0 := fun h0 ↦ by
    have h := congr_fun (congr_arg WithLp.ofLp h0)
      ⟨⟨toLex ((1 : Fin 3), (2 : Fin 3)), by simp [F₀]⟩, by simp [F₁]⟩
    norm_num [b_c2] at h
  have hqf1 : aeval (cfBlock₁₁ A₁ F₁) (gmresInversePoly (cfBlock₁₁ A₁ F₁) b_f1 1) =
      (cfBlock₁₁ A₁ F₁)⁻¹ := by
    rw [h11_1]; exact aeval_gmresInversePoly_eq_inv_of_smul_one hd_ne le_rfl hbf1_ne
  have hAc2_eq : lvl₁.aCoarse = (3 * Real.sqrt 2) • (1 : Matrix ↥(F₁ᶜ) ↥(F₁ᶜ) ℝ) := by
    rw [airgBuildLevel_A_coarse_of_nonpos A₁ F₁ b_f1 1 0 le_rfl, h12_1, Matrix.mul_zero, add_zero,
      h22_1]
  have hqc2 : aeval lvl₁.aCoarse q_c2 = lvl₁.aCoarse⁻¹ := by
    dsimp only [q_c2]; rw [hAc2_eq]
    exact aeval_gmresInversePoly_eq_inv_of_smul_one hd_ne le_rfl hbc2_ne
  have hex1 : IsExactAirgHierarchy (AirgHierarchy.ofLevel lvl₁ (.coarsest lvl₁.aCoarse q_c2)) :=
    isExactAirgHierarchy_of_airgBuildLevel_isDiag h11_1_unit h11_1_diag
      (fun w ↦ by rw [h11_1]; simp [hd_ne]) hqf1 le_rfl le_rfl
      (.coarsest lvl₁.aCoarse q_c2)
      ((isExactAirgHierarchy_coarsest _ _).mpr
        ⟨by rw [hAc2_eq]; exact isUnit_smul_one hd_ne, hqc2⟩)
  have hex0 : IsExactAirgHierarchy H :=
    isExactAirgHierarchy_of_airgBuildLevel_isDiag hddc0.2.2 hddc0.2.1
      (fun i ↦ by rw [h11_0]; simp [hd_ne]) hqf0 le_rfl le_rfl _ hex1
  have hne22_0 : cfBlock₂₂ A F₀ ≠ 0 := fun h0 ↦ by
    have hc0 : cfBlock₂₂ A F₀ ⟨toLex (0, 1), by simp [F₀]⟩ ⟨toLex (0, 1), by simp [F₀]⟩ = 0 := by
      rw [h0]; rfl
    rw [h22_0] at hc0; simp [hd_ne] at hc0
  exact ⟨isPMISRIndependent_upwindFDMatrix_checkerboardF 3 3 (1 / 3) (1 / 3) vx vy, hddc0.1,
    hA1_not_diag, hpmisr1, hddc1, h11_1_diag, h11_1_unit, hex0,
    fun b x₀ ↦ (airgVCycleStep_exact hex0 b x₀).2,
    by dsimp only [H]; rw [AirgHierarchy.ofLevel_def]
       exact airgStorageNnz_lt_fcSmoothStorageNnz_of_refine_ne_zero (Or.inr hne22_0)⟩

/-- **Grid-aligned 1D cyclic reduction witness**: along `v = (1, 0)` on `3 × 3`, each `j`-slice
`S := lowerBidiag 3 (-3)` with red-black splitting `F = {0, 2}`, `C = {1}` gives diagonal
`A_ff = 3 • 1` (`IsPMISRIndependent S 0 F`), a `1 × 1` Schur complement, and exact 1-V-cycle
convergence `S *ᵥ airgVCycleStep H b x₀ = b`. -/
theorem endToEnd_gridAligned_cyclicReduction_witness (j : Fin 3) :
    let C_grid := upwindFDMatrix 3 3 (1 / 3) (1 / 3) 1 0
    let S := C_grid.submatrix (fun i ↦ toLex (i, j)) (fun i' ↦ toLex (i', j))
    let F : Finset (Fin 3) := {0, 2}
    let b_f : EuclideanSpace ℝ F := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let lvl := airgBuildLevel S F b_f 1 0 0
    let b_c : EuclideanSpace ℝ ↥(Fᶜ) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let q_c := gmresInversePoly lvl.aCoarse b_c 1
    let H : AirgHierarchy S := AirgHierarchy.ofLevel lvl (.coarsest lvl.aCoarse q_c)
    S = Matrix.lowerBidiag (fun _ : Fin 3 ↦ (3 : ℝ)) (fun _ : Fin 2 ↦ (-3 : ℝ)) ∧
      IsPMISRIndependent S 0 F ∧ ddcCleanupPass S F 1 = F ∧
      cfBlock₁₁ S F = (3 : ℝ) • (1 : Matrix F F ℝ) ∧ IsUnit (cfBlock₁₁ S F) ∧
      IsExactAirgHierarchy H ∧ (∀ b x₀ : Fin 3 → ℝ, S *ᵥ airgVCycleStep H b x₀ = b) ∧
      airgStorageNnz H < fcSmoothStorageNnz H := by
  intro C_grid S F b_f lvl b_c q_c H
  have hS_eq : S = Matrix.lowerBidiag (fun _ : Fin 3 ↦ (3 : ℝ)) (fun _ : Fin 2 ↦ (-3 : ℝ)) := by
    simpa [C_grid, S, show (1 : ℝ) / (1 / 3) = 3 by norm_num] using
      upwindFDMatrix_vy_zero_slice_eq_lowerBidiag 3 3 (1 / 3) (1 / 3) 1 j
  have h02 : Matrix.lowerBidiag (fun _ : Fin 3 ↦ (3 : ℝ)) (fun _ : Fin 2 ↦ (-3 : ℝ)) 0 2 = 0 :=
    Matrix.lowerBidiag_apply_ne _ _ (by decide)
  have h20 : Matrix.lowerBidiag (fun _ : Fin 3 ↦ (3 : ℝ)) (fun _ : Fin 2 ↦ (-3 : ℝ)) 2 0 = 0 :=
    Matrix.lowerBidiag_apply_ne _ _ (by decide)
  have hpmisr : IsPMISRIndependent S 0 F := by
    rw [isPMISRIndependent_iff]
    intro a ha b hb hab hs
    rw [strongAdj_zero_iff, Matrix.offDiagAdj_iff, hS_eq] at hs
    have ha' : a = 0 ∨ a = 2 := by simpa [F] using ha
    have hb' : b = 0 ∨ b = 2 := by simpa [F] using hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact hab rfl
    · exact hs.2 h02
    · exact hs.2 h20
    · exact hab rfl
  have h11_eq : cfBlock₁₁ S F = (3 : ℝ) • (1 : Matrix F F ℝ) := by
    ext a b; by_cases hab : a = b
    · subst hab
      have hdiag : S a.1 a.1 = 3 := by rw [hS_eq, Matrix.lowerBidiag_apply_self]
      simp [cfBlock₁₁_apply, hdiag]
    · simp only [cfBlock₁₁_apply, Matrix.smul_apply, Matrix.one_apply_ne hab, smul_eq_mul, mul_zero]
      rw [hS_eq]
      rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      have hab' : a ≠ b := Subtype.coe_ne_coe.mpr hab
      have ha' : a = 0 ∨ a = 2 := by simpa [F] using ha
      have hb' : b = 0 ∨ b = 2 := by simpa [F] using hb
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
      · exact absurd rfl hab'
      · exact h02
      · exact h20
      · exact absurd rfl hab'
  have h11_diag : (cfBlock₁₁ S F).IsDiag := isDiag_cfBlock₁₁_of_isPMISRIndependent_zero hpmisr
  have hS_diag : ∀ a ∈ F, S a a ≠ 0 := fun a _ ↦ by
    rw [hS_eq, Matrix.lowerBidiag_apply_self]; norm_num
  have h11_unit : IsUnit (cfBlock₁₁ S F) :=
    isUnit_cfBlock₁₁_of_isPMISRIndependent_zero hpmisr hS_diag
  have hddc : ddcCleanupPass S F 1 = F := by
    ext a; rw [mem_ddcCleanupPass]
    refine ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, ?_⟩⟩
    have hstrict :=
      isStrictlyRowDiagDominant_fineSubmatrix_of_isPMISRIndependent_zero hpmisr hS_diag
    simpa [one_mul] using (isStrictlyRowDiagDominant_fineSubmatrix_iff S F).mp hstrict a ha
  have hbf_ne : b_f ≠ 0 := fun h0 ↦ by
    have h := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, by simp [F]⟩; norm_num [b_f] at h
  have hqf : aeval (cfBlock₁₁ S F) (gmresInversePoly (cfBlock₁₁ S F) b_f 1) =
      (cfBlock₁₁ S F)⁻¹ := by
    rw [h11_eq]; exact aeval_gmresInversePoly_eq_inv_of_smul_one (by norm_num) le_rfl hbf_ne
  have hhat : lvl.bHat = (cfBlock₁₁ S F)⁻¹ :=
    airgBuildLevel_B_hat_eq_inv_of_isDiag h11_diag (fun a ↦ by rw [h11_eq]; simp) hqf
  have hZ : lvl.Z = idealRestrictionBlock (cfBlock₁₁ S F) (cfBlock₂₁ S F) :=
    airgBuildLevel_Z_eq_ideal le_rfl hhat
  have hc_only : ∀ c : ↥(Fᶜ), c.1 = 1 := fun ⟨c, hc⟩ ↦ by
    have hm := Finset.mem_compl.mp hc
    have : c = 0 ∨ c = 1 ∨ c = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [F] at hm ⊢
  have hAc_3 : lvl.aCoarse = (3 : ℝ) • (1 : Matrix ↥(Fᶜ) ↥(Fᶜ) ℝ) := by
    rw [airgBuildLevel_A_coarse_of_nonpos S F b_f 1 0 le_rfl, hZ]
    have hZ12_zero : idealRestrictionBlock (cfBlock₁₁ S F) (cfBlock₂₁ S F) * cfBlock₁₂ S F = 0 := by
      have hinv : (cfBlock₁₁ S F)⁻¹ = (3 : ℝ)⁻¹ • (1 : Matrix F F ℝ) := by
        rw [h11_eq]; exact inv_smul_one_eq (by norm_num)
      ext c₁ c₂
      have hc1 : c₁.1 = 1 := hc_only c₁
      have hc2 : c₂.1 = 1 := hc_only c₂
      simp only [idealRestrictionBlock_def, Matrix.neg_mul, Matrix.neg_apply, Matrix.zero_apply]
      rw [neg_eq_zero, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun ⟨f, hf⟩ _ ↦ ?_
      rw [hinv, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
        cfBlock₂₁_apply, cfBlock₁₂_apply, hc1, hc2, hS_eq]
      have hf' : f = 0 ∨ f = 2 := by simpa [F] using hf
      rcases hf' with rfl | rfl
      · have h01 : Matrix.lowerBidiag (fun _ : Fin 3 ↦ (3 : ℝ)) (fun _ : Fin 2 ↦ (-3 : ℝ))
            0 1 = 0 := Matrix.lowerBidiag_apply_ne _ _ (by decide)
        rw [h01, mul_zero]
      · have h12 : Matrix.lowerBidiag (fun _ : Fin 3 ↦ (3 : ℝ)) (fun _ : Fin 2 ↦ (-3 : ℝ))
            1 2 = 0 := Matrix.lowerBidiag_apply_ne _ _ (by decide)
        rw [h12, mul_zero, zero_mul]
    rw [hZ12_zero, add_zero]
    ext c₁ c₂
    have hc1 : c₁.1 = 1 := hc_only c₁
    have hc2 : c₂.1 = 1 := hc_only c₂
    have hcc : c₁ = c₂ := Subtype.ext (hc1.trans hc2.symm)
    subst hcc
    simp [cfBlock₂₂_apply, hS_eq, Matrix.lowerBidiag_apply_self]
  have hbc_ne : b_c ≠ 0 := fun h0 ↦ by
    have h := congr_fun (congr_arg WithLp.ofLp h0) ⟨1, by simp [F]⟩; norm_num [b_c] at h
  have hqc : aeval lvl.aCoarse q_c = lvl.aCoarse⁻¹ := by
    dsimp only [q_c]; rw [hAc_3]
    exact aeval_gmresInversePoly_eq_inv_of_smul_one (by norm_num) le_rfl hbc_ne
  have hex : IsExactAirgHierarchy H :=
    isExactAirgHierarchy_of_airgBuildLevel_isDiag h11_unit h11_diag (fun a ↦ by rw [h11_eq]; simp)
      hqf le_rfl le_rfl (.coarsest lvl.aCoarse q_c)
      ((isExactAirgHierarchy_coarsest _ _).mpr
        ⟨by rw [hAc_3]; exact isUnit_smul_one (by norm_num), hqc⟩)
  have hne22 : cfBlock₂₂ S F ≠ 0 := fun h0 ↦ by
    have h11 : cfBlock₂₂ S F ⟨1, by simp [F]⟩ ⟨1, by simp [F]⟩ = 0 := by rw [h0]; rfl
    rw [cfBlock₂₂_apply, hS_eq, Matrix.lowerBidiag_apply_self] at h11; norm_num at h11
  exact ⟨hS_eq, hpmisr, hddc, h11_eq, h11_unit, hex, fun b x₀ ↦ (airgVCycleStep_exact hex b x₀).2,
    by dsimp only [H]; rw [AirgHierarchy.ofLevel_def]
       exact airgStorageNnz_lt_fcSmoothStorageNnz_of_refine_ne_zero (Or.inr hne22)⟩

/-- **Direct inter-module cyclic reduction on 2D grid-aligned upwind slices**: for any grid size
`N_x, N_y` and `v_y = 0`, every `j`-slice `S` of `upwindFDMatrix N_x N_y h_x h_y v_x 0` satisfies
`S.IsTridiagonal` (`AdvectionDiscretization`) and therefore yields diagonal `F–F` and `C–C` blocks
and a tridiagonal Schur complement under `evenOddEquiv N_x` (`ReductionMultigrid`). -/
theorem upwindFDMatrix_vy_zero_slice_evenOdd_schurComplement_isTridiagonal
    (Nx Ny : ℕ) (hx hy vx : ℝ) (j : Fin Ny) :
    let S := (upwindFDMatrix Nx Ny hx hy vx 0).submatrix
      (fun i ↦ toLex (i, j)) (fun i' ↦ toLex (i', j))
    let B := S.submatrix (evenOddEquiv Nx) (evenOddEquiv Nx)
    B.toBlocks₁₁.IsDiag ∧ B.toBlocks₂₂.IsDiag ∧
      (Matrix.genSchurComplement₁₁ B.toBlocks₁₂ B.toBlocks₂₁ B.toBlocks₂₂
        B.toBlocks₁₁⁻¹).IsTridiagonal := by
  have hS := upwindFDMatrix_vy_zero_slice_isTridiagonal Nx Ny hx hy vx j
  exact ⟨evenOdd_toBlocks₁₁_isDiag_of_isTridiagonal hS,
    evenOdd_toBlocks₂₂_isDiag_of_isTridiagonal hS,
    evenOdd_schurComplement_isTridiagonal hS⟩

end EndToEndUpwindAdvection

end Papers.arxiv_2508_17517

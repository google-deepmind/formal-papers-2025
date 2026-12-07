module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabia Bayer, Remco I. Leine, "Explicit
   error bounds and guaranteed convergence of the Koopman-Hill projection stability method for
   linear time-periodic dynamics", arXiv:2503.21318v2, https://arxiv.org/abs/2503.21318, DOI:
   https://doi.org/10.1007/s00332-026-10287-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ComplexFloquet
public import Papers.arxiv_2503_21318.MatrixLpNorm
public import Papers.arxiv_2503_21318.ScalarFactor

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Fundamental Solution Matrix and Koopman-Hill Series Expansions

Formalizes the truncated Hill matrix `hillMatrix`, the Koopman-Hill lifted matrix `hillQ`, the
direct Koopman-Hill projection `directKoopmanHill`, the eligible index parallelotopes
`eligibleSet` ($\mathcal{P}_j^{(m)}$), and the absolutely convergent Taylor-Fourier series
expansions for both the true fundamental solution matrix `TauCeti.dysonSeriesLeft J t` and the
Koopman-Hill approximations (`arXiv:2503.21318v2`).

## Main declarations

* **Hill matrices and Koopman-Hill projection (`\label{eq:background:H:finite}`,
  `\label{eq:proof:KoopHill:Q_defin}`, `\label{eq:background:KoopHill}`)**:
  `zeroBlockIdx`, `zeroBlockIdx_def`, `coe_zeroBlockIdx`, `eq_zeroBlockIdx_iff`, `hillDiag`,
  `hillDiag_def`, `blockEntry_hillDiag`, `hillStack`, `hillStack_def`, `colBlockEntry_hillStack`,
  `hillExtract`, `hillExtract_def`, `rowBlockEntry_hillExtract`,
  `hillExtract_mul_eq_colBlockEntry`, `hillMatrix`, `hillMatrix_def`, `blockEntry_hillMatrix`,
  `hillQ`, `hillQ_def`, `hillQ_zero`, `directKoopmanHill`, `directKoopmanHill_def`,
  `directKoopmanHill_zero`, `directKoopmanHill_eq_colBlockEntry_zero`.
* **Eligible index sets (`\label{eq:proof:Pj}`, `\label{eq:proof:KoopHill:P}`,
  `\label{eq:subh:Q:p}`)**:
  `eligibleSet`, `eligibleSet_def`, `mem_eligibleSet`, `eligibleSet_zero`,
  `mem_eligibleSet_succ_iff`, `mem_eligibleSet_blockIdx_succ_iff`,
  `abs_le_two_mul_of_mem_eligibleSet`, `natAbs_le_two_mul_of_mem_eligibleSet`,
  `eligibleSet_subset_piFinset`, `finite_eligibleSet`.
* **Continuous LTP path, Floquet representation, and propagator series
  (`\label{eq:background:ode:matrix}`, `\label{eq:background:floquet}`,
  `\label{thm:proof:Phi_series:xi}`)**:
  `summable_norm_lpOp_of_decay`, `summable_norm_of_decay`, `hasSum_fourierSeries_continuous`,
  `hasSum_fourierSeries_periodic`, `fundMat_hasDerivAt`, `fundMat_unique`,
  `floquet_representation_ltp`, `summable_norm_lpOp_scalarFactor_smul_fourierProd`,
  `tsum_norm_lpOp_scalarFactor_smul_fourierProd_le`,
  `summable_norm_lpOp_sigma_scalarFactor_smul_fourierProd`,
  `tsum_norm_lpOp_sigma_scalarFactor_smul_fourierProd_le`,
  `summable_norm_sigma_scalarFactor_smul_fourierProd`, `dysonSeriesLeft_eq_tsum_scalarFactor`,
  `eq_tsum_scalarFactor_of_hasDerivAt`.
* **Series expressions for `hillQ` and `directKoopmanHill` (`\label{eq:proof:Q:ode}`,
  `\label{thm:proof:Q}`, `\label{cor:KHP}`)**:
  `hasDerivAt_hillQ`, `blockEntry_hillQ_generator`, `summable_norm_hillQSeries`,
  `colBlockEntry_hillQ_eq_tsum`, `directKoopmanHill_eq_tsum`.

## Source correspondence

* `main.tex`:
  `\label{eq:background:fourier}` (L68--L70), `\label{eq:background:ode:matrix}` (L74--L76),
  `\label{eq:background:floquet}` (L80--L82), `\label{eq:background:H:finite}` (L193--L225),
  `\label{eq:proof:KoopHill:Q_defin}` (L280--L282), `\label{eq:background:KoopHill}` (L284--L290),
  `\label{assu:b}` (L355--L360), `\label{thm:proof:Phi_series:xi}` (L367--L381, L953--L1007),
  `\label{thm:proof:Q}` (L418--L428, L1016--L1062), `\label{cor:KHP}` (L431--L440),
  `\label{eq:subh:Q:p}` (L668), and `\label{eq:proof:Q:ode}` (L1010--L1013).

-/

@[expose] public section

namespace Papers.arxiv_2503_21318

open Filter
open scoped Matrix Matrix.Norms.Operator Finset Topology ENNReal

/-! ### Hill matrices and Koopman-Hill projection -/

section HillMatrices

/-- The center block index `0 ∈ {-N, ..., N}`. -/
def zeroBlockIdx (N : ℕ) : BlockIdx N :=
  ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩

/-- Definitional unfolding of `zeroBlockIdx`. -/
theorem zeroBlockIdx_def (N : ℕ) :
    zeroBlockIdx N = ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩ := rfl

/-- Coercion of `zeroBlockIdx N` to `ℤ` is `0`. -/
@[simp, grind =]
theorem coe_zeroBlockIdx (N : ℕ) : ((zeroBlockIdx N : BlockIdx N) : ℤ) = 0 := rfl

/-- Characterization of equality with `zeroBlockIdx N`. -/
@[simp]
theorem eq_zeroBlockIdx_iff {N : ℕ} (k : BlockIdx N) :
    k = zeroBlockIdx N ↔ (k : ℤ) = 0 := by
  simp [zeroBlockIdx_def, Subtype.ext_iff]

/-- The frequency block-diagonal matrix `D = diag(-N, ..., N) ⊗ I_n`. -/
def hillDiag (N n : ℕ) : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ :=
  blockDiag fun j : BlockIdx N ↦ ((j.1 : ℤ) : ℂ)

/-- Definitional unfolding of `hillDiag`. -/
theorem hillDiag_def (N n : ℕ) :
    hillDiag N n = blockDiag fun j : BlockIdx N ↦ ((j.1 : ℤ) : ℂ) := rfl

/-- Block entry evaluation of `hillDiag`. -/
@[simp, grind =]
theorem blockEntry_hillDiag (N n : ℕ) (j k : BlockIdx N) :
    blockEntry (hillDiag N n) j k = if j = k then ((j.1 : ℤ) : ℂ) • 1 else 0 := by
  rw [hillDiag_def, blockEntry_blockDiag]

/-- The vertical stack `W = (I, ..., I)ᵀ` of `2N + 1` identity blocks. -/
def hillStack (N n : ℕ) : Matrix (BlockIdx N × Fin n) (Fin n) ℂ :=
  ofColBlocks fun _ : BlockIdx N ↦ (1 : Matrix (Fin n) (Fin n) ℂ)

/-- Definitional unfolding of `hillStack`. -/
theorem hillStack_def (N n : ℕ) :
    hillStack N n = ofColBlocks fun _ : BlockIdx N ↦ (1 : Matrix (Fin n) (Fin n) ℂ) := rfl

/-- Column block entry evaluation of `hillStack`. -/
@[simp, grind =]
theorem colBlockEntry_hillStack (N n : ℕ) (j : BlockIdx N) :
    colBlockEntry (hillStack N n) j = 1 := by
  rw [hillStack_def, colBlockEntry_ofColBlocks]

/-- The central-block extractor `C = (0, ..., 0, I, 0, ..., 0)`. -/
def hillExtract (N n : ℕ) : Matrix (Fin n) (BlockIdx N × Fin n) ℂ :=
  ofRowBlocks fun j : BlockIdx N ↦ if j.1 = 0 then (1 : Matrix (Fin n) (Fin n) ℂ) else 0

/-- Definitional unfolding of `hillExtract`. -/
theorem hillExtract_def (N n : ℕ) :
    hillExtract N n =
      ofRowBlocks fun j : BlockIdx N ↦ if j.1 = 0 then (1 : Matrix (Fin n) (Fin n) ℂ) else 0 :=
  rfl

/-- Row block entry evaluation of `hillExtract`. -/
@[simp, grind =]
theorem rowBlockEntry_hillExtract (N n : ℕ) (j : BlockIdx N) :
    rowBlockEntry (hillExtract N n) j = if j.1 = 0 then 1 else 0 := by
  rw [hillExtract_def, rowBlockEntry_ofRowBlocks]

/-- Left multiplication by `hillExtract N n` extracts the center block `zeroBlockIdx N`. -/
theorem hillExtract_mul_eq_colBlockEntry {N n : ℕ}
    (M : Matrix (BlockIdx N × Fin n) (Fin n) ℂ) :
    hillExtract N n * M = colBlockEntry M (zeroBlockIdx N) := by
  rw [rowBlockEntry_mul_colBlocks]
  refine (Finset.sum_eq_single (zeroBlockIdx N) (fun k _ hk ↦ ?_) (fun hnot ↦ ?_)).trans ?_
  · rw [rowBlockEntry_hillExtract]
    have hk0 : k.1 ≠ 0 := (eq_zeroBlockIdx_iff k).not.1 hk
    simp [hk0]
  · exact absurd (Finset.mem_univ (zeroBlockIdx N)) hnot
  · simp [rowBlockEntry_hillExtract]

/-- The truncated Hill matrix `H` of truncation order `N`: its `(j, k)`-th `n × n` block is
`Jc (j - k) - δ_{j,k} (i ω j) I`. -/
noncomputable def hillMatrix (N : ℕ) {n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ :=
  ofBlocks (fun j k ↦ Jc (j.1 - k.1)) - (Complex.I * (ω : ℂ)) • hillDiag N n

/-- Definitional unfolding of `hillMatrix`. -/
theorem hillMatrix_def (N : ℕ) {n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) :
    hillMatrix N ω Jc =
      ofBlocks (fun j k ↦ Jc (j.1 - k.1)) - (Complex.I * (ω : ℂ)) • hillDiag N n := rfl

/-- Block entry evaluation of `hillMatrix`. -/
@[simp, grind =]
theorem blockEntry_hillMatrix (N : ℕ) {n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (j k : BlockIdx N) :
    blockEntry (hillMatrix N ω Jc) j k =
      Jc (j.1 - k.1) - if j = k then (Complex.I * (ω : ℂ) * ((j.1 : ℤ) : ℂ)) • 1 else 0 := by
  rw [hillMatrix_def, blockEntry_sub, blockEntry_ofBlocks, blockEntry_smul, blockEntry_hillDiag]
  by_cases hjk : j = k <;> simp [hjk, smul_smul]

/-- The lifted Koopman-Hill block-column matrix `Q(t) = exp(i ω D t) exp(H t) W`. -/
noncomputable def hillQ (N : ℕ) {n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) : Matrix (BlockIdx N × Fin n) (Fin n) ℂ :=
  NormedSpace.exp ((Complex.I * (ω : ℂ) * (t : ℂ)) • hillDiag N n) *
    NormedSpace.exp ((t : ℝ) • hillMatrix N ω Jc) * hillStack N n

/-- Definitional unfolding of `hillQ`. -/
theorem hillQ_def (N : ℕ) {n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    hillQ N ω Jc t =
      NormedSpace.exp ((Complex.I * (ω : ℂ) * (t : ℂ)) • hillDiag N n) *
        NormedSpace.exp ((t : ℝ) • hillMatrix N ω Jc) * hillStack N n := rfl

/-- Initial value of `hillQ` at `t = 0`. -/
@[simp, grind =]
theorem hillQ_zero (N : ℕ) {n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) :
    hillQ N ω Jc 0 = hillStack N n := by
  rw [hillQ_def]; simp

/-- The direct Koopman-Hill projection `C exp(H t) W`. -/
noncomputable def directKoopmanHill (N : ℕ) {n : ℕ} (ω : ℝ)
    (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  hillExtract N n * NormedSpace.exp ((t : ℝ) • hillMatrix N ω Jc) * hillStack N n

/-- Definitional unfolding of `directKoopmanHill`. -/
theorem directKoopmanHill_def (N : ℕ) {n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) :
    directKoopmanHill N ω Jc t =
      hillExtract N n * NormedSpace.exp ((t : ℝ) • hillMatrix N ω Jc) * hillStack N n := rfl

/-- Initial value of `directKoopmanHill` at `t = 0`. -/
@[simp, grind =]
theorem directKoopmanHill_zero (N : ℕ) {n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) :
    directKoopmanHill N ω Jc 0 = 1 := by
  rw [directKoopmanHill_def, zero_smul, NormedSpace.exp_zero, Matrix.mul_one,
    hillExtract_mul_eq_colBlockEntry, colBlockEntry_hillStack]

/-- The direct Koopman-Hill projection equals the center block `Q_0(t)` of `hillQ`. -/
theorem directKoopmanHill_eq_colBlockEntry_zero (N : ℕ) {n : ℕ} (ω : ℝ)
    (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    directKoopmanHill N ω Jc t = colBlockEntry (hillQ N ω Jc t) (zeroBlockIdx N) := by
  rw [directKoopmanHill_def, hillQ_def, hillDiag_def]
  have hmul := colBlockEntry_exp_smul_blockDiag_mul
    (Complex.I * (ω : ℂ) * (t : ℂ)) (fun j : BlockIdx N ↦ ((j.1 : ℤ) : ℂ))
    (NormedSpace.exp ((t : ℝ) • hillMatrix N ω Jc) * hillStack N n) (zeroBlockIdx N)
  rw [Matrix.mul_assoc (NormedSpace.exp _), hmul, coe_zeroBlockIdx, Int.cast_zero, mul_zero,
    Complex.exp_zero, one_smul, Matrix.mul_assoc (hillExtract N n),
    hillExtract_mul_eq_colBlockEntry]

end HillMatrices

/-! ### Eligible index sets -/

section EligibleSet

/-- The eligible integer index parallelotope $\mathcal{P}_j^{(m)}$: tuples `q : Fin m → ℤ` whose
partial sums remain within `N` of `j`. -/
def eligibleSet (N : ℕ) (j : ℝ) (m : ℕ) : Set (Fin m → ℤ) :=
  { q | ∀ w : Fin m, |j - (partialSum q w : ℝ)| ≤ (N : ℝ) }

/-- Definitional unfolding of `eligibleSet`. -/
theorem eligibleSet_def (N : ℕ) (j : ℝ) (m : ℕ) :
    eligibleSet N j m = { q | ∀ w : Fin m, |j - (partialSum q w : ℝ)| ≤ (N : ℝ) } := rfl

/-- Membership characterization for `eligibleSet`. -/
@[simp, grind =]
theorem mem_eligibleSet {N : ℕ} {j : ℝ} {m : ℕ} {q : Fin m → ℤ} :
    q ∈ eligibleSet N j m ↔ ∀ w : Fin m, |j - (partialSum q w : ℝ)| ≤ (N : ℝ) := Iff.rfl

/-- For `m = 0`, `eligibleSet N j 0` is `Set.univ`. -/
@[simp]
theorem eligibleSet_zero (N : ℕ) (j : ℝ) : eligibleSet N j 0 = Set.univ := by ext q; simp

/-- Recursive decomposition of `eligibleSet N j (m + 1)` by splitting off `q 0` and `Fin.tail q`. -/
theorem mem_eligibleSet_succ_iff {N : ℕ} {j : ℝ} {m : ℕ} {q : Fin (m + 1) → ℤ} :
    q ∈ eligibleSet N j (m + 1) ↔
      |j - (q 0 : ℝ)| ≤ (N : ℝ) ∧ Fin.tail q ∈ eligibleSet N (j - (q 0 : ℝ)) m := by
  rw [mem_eligibleSet, Fin.forall_fin_succ, mem_eligibleSet, partialSum_zero]
  refine and_congr Iff.rfl (forall_congr' fun w ↦ ?_)
  rw [partialSum_succ, Int.cast_add, sub_add_eq_sub_sub]

private lemma sub_mem_blockIdx_of_abs_le {N : ℕ} {a b : ℤ}
    (h : |(a : ℝ) - (b : ℝ)| ≤ (N : ℝ)) : a - b ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
  have hle : -(N : ℝ) ≤ ((a - b : ℤ) : ℝ) ∧ ((a - b : ℤ) : ℝ) ≤ (N : ℝ) := by
    simpa only [Int.cast_sub] using abs_le.1 h
  have hlo : ((-(N : ℤ) : ℤ) : ℝ) ≤ ((a - b : ℤ) : ℝ) := by
    simpa only [Int.cast_neg, Int.cast_natCast] using hle.1
  exact Finset.mem_Icc.2 ⟨by exact_mod_cast hlo, by exact_mod_cast hle.2⟩

/-- Block-index characterization of `eligibleSet N (j : ℝ) (m + 1)` for `j : BlockIdx N`. -/
theorem mem_eligibleSet_blockIdx_succ_iff {N : ℕ} {j : BlockIdx N} {m : ℕ}
    {q : Fin (m + 1) → ℤ} :
    q ∈ eligibleSet N (j.1 : ℝ) (m + 1) ↔
      ∃ l : BlockIdx N, q 0 = j.1 - l.1 ∧ Fin.tail q ∈ eligibleSet N (l.1 : ℝ) m := by
  rw [mem_eligibleSet_succ_iff]
  constructor
  · rintro ⟨hhead, htail⟩
    refine ⟨⟨j.1 - q 0, sub_mem_blockIdx_of_abs_le hhead⟩, by ring, ?_⟩
    simpa only [Int.cast_sub] using htail
  · rintro ⟨l, hq0, htail⟩
    have hl_mem := Finset.mem_Icc.1 l.2
    have hl_abs : |(l.1 : ℝ)| ≤ (N : ℝ) :=
      abs_le.2 ⟨by exact_mod_cast hl_mem.1, by exact_mod_cast hl_mem.2⟩
    have hsub : (j.1 : ℝ) - (q 0 : ℝ) = (l.1 : ℝ) := by rw [hq0]; push_cast; ring
    rw [hsub]
    exact ⟨hl_abs, htail⟩

private lemma partialSum_succ_eq_add_castSucc {m : ℕ} (q : Fin (m + 1) → ℤ) (k : Fin m) :
    partialSum q k.succ = q k.succ + partialSum q k.castSucc := by
  rw [partialSum_eq_sum_Iic, partialSum_eq_sum_Iic]
  have hIic : Finset.Iic k.succ = insert k.succ (Finset.Iic k.castSucc) := by
    ext l
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.val_succ, Fin.val_castSucc,
      Fin.ext_iff]
    omega
  have hnot : k.succ ∉ Finset.Iic k.castSucc := by simp [Finset.mem_Iic, Fin.le_def]
  rw [hIic, Finset.sum_insert hnot]

private lemma natAbs_cast_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]

private lemma abs_coord_le_of_mem_eligibleSet {N : ℕ} {j : ℝ} {m : ℕ}
    {q : Fin m → ℤ} (hq : q ∈ eligibleSet N j m) (k : Fin m) :
    |(q k : ℝ)| ≤ max (|j| + (N : ℝ)) (2 * (N : ℝ)) := by
  cases m with
  | zero => exact Fin.elim0 k
  | succ m' =>
    cases k using Fin.cases with
    | zero =>
      have h0 : |j - (q 0 : ℝ)| ≤ (N : ℝ) := by simpa [partialSum_zero] using hq 0
      refine le_trans ?_ (le_max_left _ _)
      calc |(q 0 : ℝ)| = |j - (j - (q 0 : ℝ))| := by ring_nf
        _ ≤ |j| + |j - (q 0 : ℝ)| := abs_sub _ _
        _ ≤ |j| + (N : ℝ) := add_le_add_right h0 _
    | succ k' =>
      have h1 : |j - (partialSum q k'.castSucc : ℝ)| ≤ (N : ℝ) := hq k'.castSucc
      have h2 : |j - (partialSum q k'.succ : ℝ)| ≤ (N : ℝ) := hq k'.succ
      have hdiff : (q k'.succ : ℝ) =
          (j - (partialSum q k'.castSucc : ℝ)) - (j - (partialSum q k'.succ : ℝ)) := by
        rw [partialSum_succ_eq_add_castSucc]; push_cast; ring
      refine le_trans ?_ (le_max_right _ _)
      calc |(q k'.succ : ℝ)|
          = |(j - (partialSum q k'.castSucc : ℝ)) - (j - (partialSum q k'.succ : ℝ))| := by
            rw [hdiff]
        _ ≤ |j - (partialSum q k'.castSucc : ℝ)| + |j - (partialSum q k'.succ : ℝ)| :=
            abs_sub _ _
        _ ≤ 2 * (N : ℝ) := by linarith

/-- Uniform real coordinate bound for `q ∈ eligibleSet N j m` whenever `|j| ≤ N`. -/
theorem abs_le_two_mul_of_mem_eligibleSet {N : ℕ} {j : ℝ} {m : ℕ} {q : Fin m → ℤ}
    (hj : |j| ≤ (N : ℝ)) (hq : q ∈ eligibleSet N j m) (k : Fin m) :
    |(q k : ℝ)| ≤ 2 * (N : ℝ) :=
  (abs_coord_le_of_mem_eligibleSet hq k).trans (max_le (by linarith) le_rfl)

/-- Uniform integer `natAbs` coordinate bound for `q ∈ eligibleSet N j m` whenever `|j| ≤ N`. -/
theorem natAbs_le_two_mul_of_mem_eligibleSet {N : ℕ} {j : ℝ} {m : ℕ} {q : Fin m → ℤ}
    (hj : |j| ≤ (N : ℝ)) (hq : q ∈ eligibleSet N j m) (k : Fin m) :
    (q k).natAbs ≤ 2 * N := by
  have hreal : ((q k).natAbs : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by
    rw [natAbs_cast_real]; exact_mod_cast abs_le_two_mul_of_mem_eligibleSet hj hq k
  exact_mod_cast hreal

/-- Containment of `eligibleSet N j m` in the coordinate box `[-2N, 2N]^m` when `|j| ≤ N`. -/
theorem eligibleSet_subset_piFinset {N : ℕ} {j : ℝ} {m : ℕ} (hj : |j| ≤ (N : ℝ)) :
    eligibleSet N j m ⊆
      (Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)) :
        Set (Fin m → ℤ)) := by
  intro q hq
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro k
  have hna : (q k).natAbs ≤ 2 * N := natAbs_le_two_mul_of_mem_eligibleSet hj hq k
  rw [Finset.mem_Icc]
  omega

/-- Finiteness of `eligibleSet N j m` for all `N : ℕ`, `j : ℝ`, and `m : ℕ`. -/
theorem finite_eligibleSet (N : ℕ) (j : ℝ) (m : ℕ) : (eligibleSet N j m).Finite := by
  let B : ℕ := Nat.ceil |j| + 2 * N
  let S : Finset (Fin m → ℤ) :=
    Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(B : ℤ)) (B : ℤ)
  refine S.finite_toSet.subset fun q hq ↦ ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro k
  have hreal : ((q k).natAbs : ℝ) ≤ (B : ℝ) := by
    rw [natAbs_cast_real]
    refine (abs_coord_le_of_mem_eligibleSet hq k).trans ?_
    have hceil : |j| ≤ (Nat.ceil |j| : ℝ) := Nat.le_ceil |j|
    dsimp [B]; push_cast
    exact max_le (by linarith [show (0 : ℝ) ≤ N from Nat.cast_nonneg N])
      (by linarith [show (0 : ℝ) ≤ (Nat.ceil |j| : ℝ) from Nat.cast_nonneg _])
  have hna : (q k).natAbs ≤ B := by exact_mod_cast hreal
  rw [Finset.mem_Icc]
  omega

end EligibleSet

/-! ### Continuous LTP path, Floquet representation, and propagator series -/

section PropagatorSeries

private lemma summable_exp_neg_abs {b : ℝ} (hb : 0 < b) :
    Summable fun k : ℤ ↦ Real.exp (-b * |(k : ℝ)|) := by
  have hgeom : Summable fun n : ℕ ↦ (Real.exp (-b)) ^ n :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hb))
  refine summable_int_iff_summable_nat_and_neg.2 ⟨?_, ?_⟩
  · refine hgeom.congr fun n ↦ ?_
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n), mul_comm, Real.exp_nat_mul]
  · refine hgeom.congr fun n ↦ ?_
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg n), mul_comm,
      Real.exp_nat_mul]

/-- Absolute summability of `‖lpOp p (Jc k)‖` under exponential Fourier decay. -/
theorem summable_norm_lpOp_of_decay (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {a b : ℝ}
    (hb : 0 < b) {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|)) :
    Summable fun k : ℤ ↦ ‖lpOp p (Jc k)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdecay ((summable_exp_neg_abs hb).mul_left a)

/-- Absolute summability of `‖Jc k‖` (operator `∞`-norm) under exponential Fourier decay. -/
theorem summable_norm_of_decay (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {a b : ℝ}
    (hb : 0 < b) {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|)) :
    Summable fun k : ℤ ↦ ‖Jc k‖ :=
  (summable_norm_iff_summable_norm_lpOp p).2 (summable_norm_lpOp_of_decay p hb hdecay)

private lemma norm_exp_I_int_mul_ofReal (k : ℤ) (ω s : ℝ) :
    ‖Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (s : ℂ))‖ = 1 := by
  have harg : Complex.I * (k : ℂ) * (ω : ℂ) * (s : ℂ) =
      (((k : ℝ) * ω * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]

/-- Continuity of `J : ℝ → Matrix (Fin n) (Fin n) ℂ` from its exponentially decaying Fourier
series. -/
theorem hasSum_fourierSeries_continuous (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {ω a b : ℝ}
    (hb : 0 < b) {J : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (hJ : ∀ t : ℝ, HasSum
      (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k) (J t)) :
    Continuous J := by
  have hJeq : J = fun t : ℝ ↦
      ∑' k : ℤ, Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k :=
    funext fun t ↦ (hJ t).tsum_eq.symm
  have hcont (k : ℤ) : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).smul
      continuous_const
  rw [hJeq]
  refine continuous_tsum hcont (summable_norm_of_decay p hb hdecay) fun k t ↦ ?_
  rw [norm_smul, norm_exp_I_int_mul_ofReal, one_mul]

/-- Periodicity of `J` with period `T` whenever `ω * T = 2 * π` and `J` has a pointwise
convergent Fourier series with frequency `ω`. -/
theorem hasSum_fourierSeries_periodic {n : ℕ} {ω T : ℝ} (hT : ω * T = 2 * Real.pi)
    {J : ℝ → Matrix (Fin n) (Fin n) ℂ} {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hJ : ∀ t : ℝ, HasSum
      (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k) (J t)) :
    Function.Periodic J T := by
  intro t
  have hTC : (ω : ℂ) * (T : ℂ) = 2 * (Real.pi : ℂ) := by exact_mod_cast hT
  have hcongr : (fun k : ℤ ↦
      Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * ((t + T : ℝ) : ℂ)) • Jc k) =
      fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k := by
    funext k; congr 1
    rw [show Complex.I * (k : ℂ) * (ω : ℂ) * ((t + T : ℝ) : ℂ) =
        Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ) + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
      calc Complex.I * (k : ℂ) * (ω : ℂ) * ((t + T : ℝ) : ℂ)
          = Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ) +
              (k : ℂ) * ((ω : ℂ) * (T : ℂ) * Complex.I) := by push_cast; ring
        _ = _ := by rw [hTC]]
    exact Complex.exp_periodic.int_mul k _
  have hsum := hJ (t + T)
  rw [hcongr] at hsum
  exact hsum.unique (hJ t)

/-- The principal fundamental solution matrix `TauCeti.dysonSeriesLeft J` solves
$\dot{\Phi}(t) = J(t) \Phi(t)$. -/
theorem fundMat_hasDerivAt {n : ℕ} {J : ℝ → Matrix (Fin n) (Fin n) ℂ} (hJ : Continuous J)
    (t : ℝ) :
    HasDerivAt (TauCeti.dysonSeriesLeft J) (J t * TauCeti.dysonSeriesLeft J t) t :=
  TauCeti.hasDerivAt_dysonSeriesLeft hJ t

/-- Uniqueness of the principal fundamental solution matrix solving $\dot{\Phi} = J \Phi$ with
$\Phi(0) = I$. -/
theorem fundMat_unique {n : ℕ} {J : ℝ → Matrix (Fin n) (Fin n) ℂ} (hJ : Continuous J)
    {Φ : ℝ → Matrix (Fin n) (Fin n) ℂ} (hΦ0 : Φ 0 = 1)
    (hΦ : ∀ t, HasDerivAt Φ (J t * Φ t) t) (t : ℝ) :
    Φ t = TauCeti.dysonSeriesLeft J t := by
  simpa [hΦ0] using TauCeti.eq_dysonSeriesLeft_mul hJ hΦ t

/-- Floquet decomposition $\Phi(t) = P(t) e^{Q t}$ for a continuous $T$-periodic complex matrix
system with nonzero period `T ≠ 0`. -/
theorem floquet_representation_ltp {n : ℕ} {J : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hJ : Continuous J) {T : ℝ} (hT : T ≠ 0) (hper : Function.Periodic J T) :
    ∃ (P : ℝ → Matrix (Fin n) (Fin n) ℂ) (Q : Matrix (Fin n) (Fin n) ℂ),
      TauCeti.IsFloquetRepresentation J T P Q ∧ P 0 = 1 ∧
        ∀ t, HasDerivAt P (J t * P t - P t * Q) t :=
  TauCeti.exists_isFloquetRepresentation_of_continuous_periodic hJ hT hper

private def intIndexSigmaEquiv (m : ℕ) :
    (Fin m → ℤ) ≃ Σ M : ℕ, ↥(intIndexFinset m M) where
  toFun q := ⟨∑ k, (q k).natAbs, ⟨q, mem_intIndexFinset.2 rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨M, ⟨q, hq⟩⟩
    have hsum : ∑ k, (q k).natAbs = M := mem_intIndexFinset.1 hq
    subst hsum; rfl

private lemma card_intIndexFinset_le_choose {m : ℕ} (hm : 1 ≤ m) (M : ℕ) :
    #(intIndexFinset m M) ≤ 2 ^ m * (M + (m - 1)).choose (m - 1) := by
  have h1 := card_intIndexFinset_le m M
  rw [← card_natIndexFinset_eq_multichoose, card_natIndexFinset_eq_choose hm M] at h1
  simpa only [show M + m - 1 = M + (m - 1) by omega] using h1

private lemma hasSum_exp_neg_l1_fiber {m : ℕ} (hm : 1 ≤ m) {b : ℝ} (hb : 0 < b) :
    HasSum (fun M : ℕ ↦ (2 : ℝ) ^ m * (((M + (m - 1)).choose (m - 1) : ℝ) * (Real.exp (-b)) ^ M))
      (2 ^ m * (1 - Real.exp (-b)) ^ (-(m : ℤ))) := by
  have hx : |Real.exp (-b)| < 1 :=
    abs_lt.2 ⟨by linarith [Real.exp_pos (-b)], Real.exp_lt_one_iff.2 (neg_lt_zero.2 hb)⟩
  have hs := (hasSum_choose_mul_pow (m - 1) hx).mul_left ((2 : ℝ) ^ m)
  have hexp : -(1 + ((m - 1 : ℕ) : ℤ)) = -(m : ℤ) := by omega
  rwa [hexp] at hs

private lemma summable_exp_neg_l1 {m : ℕ} (hm : 1 ≤ m) {b : ℝ} (hb : 0 < b) :
    Summable fun q : Fin m → ℤ ↦ (Real.exp (-b)) ^ (∑ k : Fin m, (q k).natAbs) := by
  let g : (Σ M : ℕ, ↥(intIndexFinset m M)) → ℝ :=
    fun x ↦ (Real.exp (-b)) ^ (∑ k : Fin m, (x.2.1 k).natAbs)
  suffices h : Summable g from (intIndexSigmaEquiv m).summable_iff.2 h
  refine (summable_sigma_of_nonneg ?_).2 ⟨fun _ ↦ Summable.of_finite, ?_⟩
  · intro _; dsimp [g]; positivity
  · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by dsimp [g]; positivity)
      (fun M ↦ ?_) (hasSum_exp_neg_l1_fiber hm hb).summable
    rw [tsum_fintype]
    have hsum : ∑ q : ↥(intIndexFinset m M), g ⟨M, q⟩ =
        (#(intIndexFinset m M) : ℝ) * (Real.exp (-b)) ^ M := by
      have hc : ∀ q : ↥(intIndexFinset m M), g ⟨M, q⟩ = (Real.exp (-b)) ^ M :=
        fun q ↦ by dsimp [g]; rw [mem_intIndexFinset.1 q.2]
      simp [hc]
    rw [hsum]
    have hcard : (#(intIndexFinset m M) : ℝ) ≤
        (2 : ℝ) ^ m * ((M + (m - 1)).choose (m - 1) : ℝ) := by
      exact_mod_cast card_intIndexFinset_le_choose hm M
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)

private lemma tsum_exp_neg_l1_le {m : ℕ} (hm : 1 ≤ m) {b : ℝ} (hb : 0 < b) :
    (∑' q : Fin m → ℤ, (Real.exp (-b)) ^ (∑ k : Fin m, (q k).natAbs)) ≤
      2 ^ m * (1 - Real.exp (-b)) ^ (-(m : ℤ)) := by
  let g : (Σ M : ℕ, ↥(intIndexFinset m M)) → ℝ :=
    fun x ↦ (Real.exp (-b)) ^ (∑ k : Fin m, (x.2.1 k).natAbs)
  have hsig : Summable g := (intIndexSigmaEquiv m).summable_iff.1 (summable_exp_neg_l1 hm hb)
  have heq : (∑' q : Fin m → ℤ, (Real.exp (-b)) ^ (∑ k : Fin m, (q k).natAbs)) = ∑' x, g x :=
    (intIndexSigmaEquiv m).tsum_eq g
  rw [heq, hsig.tsum_sigma]
  have husum := hasSum_exp_neg_l1_fiber hm hb
  have hle (M : ℕ) : (∑' q : ↥(intIndexFinset m M), g ⟨M, q⟩) ≤
      (2 : ℝ) ^ m * (((M + (m - 1)).choose (m - 1) : ℝ) * (Real.exp (-b)) ^ M) := by
    rw [tsum_fintype]
    have hsum : ∑ q : ↥(intIndexFinset m M), g ⟨M, q⟩ =
        (#(intIndexFinset m M) : ℝ) * (Real.exp (-b)) ^ M := by
      have hc : ∀ q : ↥(intIndexFinset m M), g ⟨M, q⟩ = (Real.exp (-b)) ^ M :=
        fun q ↦ by dsimp [g]; rw [mem_intIndexFinset.1 q.2]
      simp [hc]
    rw [hsum]
    have hcard : (#(intIndexFinset m M) : ℝ) ≤
        (2 : ℝ) ^ m * ((M + (m - 1)).choose (m - 1) : ℝ) := by
      exact_mod_cast card_intIndexFinset_le_choose hm M
    exact (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq (by ring)
  have hfib : Summable fun M ↦ ∑' q : ↥(intIndexFinset m M), g ⟨M, q⟩ :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by dsimp [g]; positivity)
      hle husum.summable
  exact (hfib.tsum_le_tsum hle husum.summable).trans_eq husum.tsum_eq

private lemma norm_lpOp_fourierProd_decay_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    {a b : ℝ} {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    {m : ℕ} (q : Fin m → ℤ) :
    ‖lpOp p (fourierProd Jc q)‖ ≤
      a ^ m * (Real.exp (-b)) ^ (∑ k : Fin m, (q k).natAbs) := by
  refine (norm_lpOp_fourierProd_le p Jc q).trans ?_
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun k _ ↦ hdecay (q k))).trans_eq ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  have hsum : ∑ k : Fin m, -b * |(q k : ℝ)| = ((∑ k : Fin m, (q k).natAbs : ℕ) : ℝ) * (-b) := by
    rw [← Finset.mul_sum]
    have hcast : ∑ k : Fin m, |(q k : ℝ)| = ((∑ k : Fin m, (q k).natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun k _ ↦ (natAbs_cast_real (q k)).symm
    rw [hcast, mul_comm]
  rw [hsum, Real.exp_nat_mul]

private lemma norm_lpOp_scalarFactor_smul_fourierProd_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    {ω a b : ℝ} (ha : 0 < a) {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    {m : ℕ} (hm : 1 ≤ m) (t : ℝ) (q : Fin m → ℤ) :
    ‖lpOp p (scalarFactor m ω t q • fourierProd Jc q)‖ ≤
      (|a * t| ^ m / (m.factorial : ℝ)) * (Real.exp (-b)) ^ (∑ k : Fin m, (q k).natAbs) := by
  rw [lpOp_smul, norm_smul]
  refine (mul_le_mul (norm_scalarFactor_le hm ω t q)
    (norm_lpOp_fourierProd_decay_le p hdecay q) (norm_nonneg _) (by positivity)).trans_eq ?_
  have ha_abs : a ^ m * |t| ^ m = |a * t| ^ m := by rw [abs_mul, abs_of_pos ha, mul_pow]
  calc (|t| ^ m / (m.factorial : ℝ)) * (a ^ m * (Real.exp (-b)) ^ (∑ k : Fin m, (q k).natAbs))
      = (a ^ m * |t| ^ m / (m.factorial : ℝ)) * (Real.exp (-b)) ^ (∑ k : Fin m, (q k).natAbs) := by
        ring
    _ = (|a * t| ^ m / (m.factorial : ℝ)) * (Real.exp (-b)) ^ (∑ k : Fin m, (q k).natAbs) := by
        rw [ha_abs]

/-- Level-`m` absolute summability in `lpOp p` norm for `1 ≤ m`. -/
theorem summable_norm_lpOp_scalarFactor_smul_fourierProd (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    {ω a b : ℝ} (ha : 0 < a) (hb : 0 < b) {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    Summable fun q : Fin m → ℤ ↦ ‖lpOp p (scalarFactor m ω t q • fourierProd Jc q)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_lpOp_scalarFactor_smul_fourierProd_le p ha hdecay hm t)
    ((summable_exp_neg_l1 hm hb).mul_left (|a * t| ^ m / (m.factorial : ℝ)))

/-- Level-`m` `lpOp p` norm bound `≤ |2 * a * t| ^ m / m! * (1 - exp(-b)) ^ (-m)` for `1 ≤ m`. -/
theorem tsum_norm_lpOp_scalarFactor_smul_fourierProd_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    {ω a b : ℝ} (ha : 0 < a) (hb : 0 < b) {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    (∑' q : Fin m → ℤ, ‖lpOp p (scalarFactor m ω t q • fourierProd Jc q)‖) ≤
      |2 * a * t| ^ m / (m.factorial : ℝ) * (1 - Real.exp (-b)) ^ (-(m : ℤ)) := by
  have hsum_maj : Summable fun q : Fin m → ℤ ↦
      (|a * t| ^ m / (m.factorial : ℝ)) * (Real.exp (-b)) ^ (∑ k : Fin m, (q k).natAbs) :=
    (summable_exp_neg_l1 hm hb).mul_left _
  have hsum_lhs := summable_norm_lpOp_scalarFactor_smul_fourierProd p (ω := ω) ha hb hdecay hm t
  refine (hsum_lhs.tsum_le_tsum (norm_lpOp_scalarFactor_smul_fourierProd_le p ha hdecay hm t)
    hsum_maj).trans ?_
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left (tsum_exp_neg_l1_le hm hb) (by positivity)).trans_eq ?_
  have h2at : (2 : ℝ) ^ m * |a * t| ^ m = |2 * a * t| ^ m := by
    have h2 : |2| = (2 : ℝ) := abs_of_pos (two_pos : (0 : ℝ) < 2)
    have hmul : (2 : ℝ) * |a * t| = |2 * a * t| := by
      calc (2 : ℝ) * |a * t| = |2| * |a * t| := by rw [h2]
        _ = |2 * a * t| := by rw [← abs_mul, mul_assoc]
    rw [← mul_pow, hmul]
  calc (|a * t| ^ m / (m.factorial : ℝ)) * (2 ^ m * (1 - Real.exp (-b)) ^ (-(m : ℤ)))
      = (2 ^ m * |a * t| ^ m / (m.factorial : ℝ)) * (1 - Real.exp (-b)) ^ (-(m : ℤ)) := by ring
    _ = _ := by rw [h2at]

private lemma hasSum_pnat_exp_sub_one (u : ℝ) :
    HasSum (fun m : ℕ+ ↦ u ^ (m : ℕ) / ((m : ℕ).factorial : ℝ)) (Real.exp u - 1) := by
  have hexp_nat : HasSum (fun n : ℕ ↦ u ^ n / (n.factorial : ℝ)) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp u
  have hexp_pos : HasSum (fun n : ℕ ↦ u ^ (n + 1) / ((n + 1).factorial : ℝ)) (Real.exp u - 1) := by
    simpa using (hasSum_nat_add_iff' 1).2 hexp_nat
  exact (Equiv.pnatEquivNat.symm.hasSum_iff
    (f := fun m : ℕ+ ↦ u ^ (m : ℕ) / ((m : ℕ).factorial : ℝ))).1
    (hexp_pos.congr_fun fun n ↦ by simp [Equiv.pnatEquivNat])

private lemma pnat_bound_eq {a b t : ℝ} (m : ℕ+) :
    |2 * a * t| ^ (m : ℕ) / ((m : ℕ).factorial : ℝ) * (1 - Real.exp (-b)) ^ (-((m : ℕ) : ℤ)) =
      (|2 * a * t| / (1 - Real.exp (-b))) ^ (m : ℕ) / ((m : ℕ).factorial : ℝ) := by
  rw [zpow_neg, zpow_natCast, div_pow]; ring

/-- Global sigma-type absolute summability in `lpOp p` norm over `(m : ℕ+) × (Fin m → ℤ)`. -/
theorem summable_norm_lpOp_sigma_scalarFactor_smul_fourierProd (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    {ω a b : ℝ} (ha : 0 < a) (hb : 0 < b) {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|)) (t : ℝ) :
    Summable fun x : (m : ℕ+) × (Fin m → ℤ) ↦
      ‖lpOp p (scalarFactor x.1 ω t x.2 • fourierProd Jc x.2)‖ := by
  refine (summable_sigma_of_nonneg ?_).2 ⟨fun m ↦ by
    dsimp only
    exact summable_norm_lpOp_scalarFactor_smul_fourierProd p (ω := ω) ha hb hdecay m.2 t, ?_⟩
  · intro _; exact norm_nonneg _
  · let u : ℝ := |2 * a * t| / (1 - Real.exp (-b))
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (hasSum_pnat_exp_sub_one u).summable
    dsimp only; rw [← pnat_bound_eq m]
    exact tsum_norm_lpOp_scalarFactor_smul_fourierProd_le p ha hb hdecay m.2 t

/-- Total `lpOp p` norm bound `≤ exp(|2 a t| / (1 - exp(-b))) - 1`. -/
theorem tsum_norm_lpOp_sigma_scalarFactor_smul_fourierProd_le (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    {ω a b : ℝ} (ha : 0 < a) (hb : 0 < b) {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|)) (t : ℝ) :
    (∑' x : (m : ℕ+) × (Fin m → ℤ),
        ‖lpOp p (scalarFactor x.1 ω t x.2 • fourierProd Jc x.2)‖) ≤
      Real.exp (|2 * a * t| / (1 - Real.exp (-b))) - 1 := by
  have hsig := summable_norm_lpOp_sigma_scalarFactor_smul_fourierProd p (ω := ω) ha hb hdecay t
  rw [hsig.tsum_sigma]
  let u : ℝ := |2 * a * t| / (1 - Real.exp (-b))
  have husum := hasSum_pnat_exp_sub_one u
  have hle : ∀ m : ℕ+, (∑' q : Fin m → ℤ,
        ‖lpOp p (scalarFactor m ω t q • fourierProd Jc q)‖) ≤
      u ^ (m : ℕ) / ((m : ℕ).factorial : ℝ) := fun m ↦ by
    rw [← pnat_bound_eq m]
    exact tsum_norm_lpOp_scalarFactor_smul_fourierProd_le p ha hb hdecay m.2 t
  have houter : Summable fun m : ℕ+ ↦
      ∑' q : Fin m → ℤ, ‖lpOp p (scalarFactor m ω t q • fourierProd Jc q)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hle husum.summable
  exact (houter.tsum_le_tsum hle husum.summable).trans_eq husum.tsum_eq

/-- Global sigma-type absolute summability in `Matrix.Norms.Operator` norm. -/
theorem summable_norm_sigma_scalarFactor_smul_fourierProd (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    {ω a b : ℝ} (ha : 0 < a) (hb : 0 < b) {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|)) (t : ℝ) :
    Summable fun x : (m : ℕ+) × (Fin m → ℤ) ↦
      ‖scalarFactor x.1 ω t x.2 • fourierProd Jc x.2‖ :=
  (summable_norm_iff_summable_norm_lpOp p).2
    (summable_norm_lpOp_sigma_scalarFactor_smul_fourierProd p ha hb hdecay t)

private lemma scalarFactor_zero (ω t : ℝ) (q : Fin 0 → ℤ) : scalarFactor 0 ω t q = 1 := by
  rw [scalarFactor_def, tsum_fintype, Finset.univ_unique, Finset.sum_singleton]
  simp [xiTerm_def]

private lemma hasDerivAt_scalarFactor_smul {n : ℕ} (ω : ℝ) (m' : ℕ) (q : Fin (m' + 1) → ℤ)
    (A : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) :
    HasDerivAt (fun u : ℝ ↦ scalarFactor (m' + 1) ω u q • A)
      ((scalarFactor m' ω s (Fin.tail q) *
        Complex.exp (Complex.I * (q 0 : ℂ) * (ω : ℂ) * (s : ℂ))) • A) s := by
  have hsf : HasDerivAt (fun u : ℝ ↦ scalarFactor (m' + 1) ω u q)
      (scalarFactor m' ω s (Fin.tail q) *
        Complex.exp (Complex.I * (q 0 : ℂ) * (ω : ℂ) * (s : ℂ))) s := by
    cases m' with
    | zero => simpa only [scalarFactor_zero, one_mul] using hasDerivAt_scalarFactor_one ω s q
    | succ m'' => exact hasDerivAt_scalarFactor_succ (Nat.succ_le_succ (Nat.zero_le m'')) ω s q
  let L : ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
    ((ContinuousLinearMap.id ℂ ℂ).smulRight A).restrictScalars ℝ
  exact L.hasFDerivAt.comp_hasDerivAt s hsf

private def sigmaPnatEquiv :
    ((m : ℕ+) × (Fin m → ℤ)) ≃ Σ m' : ℕ, (Fin (m' + 1) → ℤ) where
  toFun
    | ⟨⟨0, h⟩, _⟩ => absurd h (Nat.lt_irrefl 0)
    | ⟨⟨m' + 1, _⟩, q⟩ => ⟨m', q⟩
  invFun y := ⟨⟨y.1 + 1, Nat.succ_pos y.1⟩, y.2⟩
  left_inv
    | ⟨⟨0, h⟩, _⟩ => absurd h (Nat.lt_irrefl 0)
    | ⟨⟨_ + 1, _⟩, _⟩ => rfl
  right_inv _ := rfl

private def sigmaSuccEquiv :
    (Σ m'' : ℕ, Fin (m'' + 2) → ℤ) ≃ ℤ × (Σ m'' : ℕ, Fin (m'' + 1) → ℤ) where
  toFun x := (x.2 0, ⟨x.1, Fin.tail x.2⟩)
  invFun y := ⟨y.2.1, Fin.cons y.1 y.2.2⟩
  left_inv x := by rcases x with ⟨m'', q⟩; exact Sigma.ext rfl (heq_of_eq (Fin.cons_self_tail q))
  right_inv y := by rcases y with ⟨k, ⟨m'', q'⟩⟩; simp

private lemma summable_exp_neg_l1_shift {R a b : ℝ} (hR : 0 ≤ R) (ha : 0 < a) (hb : 0 < b) :
    Summable fun x : Σ m' : ℕ, Fin (m' + 1) → ℤ ↦
      (R ^ x.1 / (x.1.factorial : ℝ)) * a ^ (x.1 + 1) *
        (Real.exp (-b)) ^ (∑ k : Fin (x.1 + 1), (x.2 k).natAbs) := by
  refine (summable_sigma_of_nonneg ?_).2 ⟨fun m' ↦ by
    dsimp only
    exact (summable_exp_neg_l1 (Nat.succ_le_succ (Nat.zero_le m')) hb).mul_left
      ((R ^ m' / (m'.factorial : ℝ)) * a ^ (m' + 1)), ?_⟩
  · intro _; positivity
  · have houter_le (m' : ℕ) :
        (∑' q : Fin (m' + 1) → ℤ,
            ((R ^ m' / (m'.factorial : ℝ)) * a ^ (m' + 1)) *
              (Real.exp (-b)) ^ (∑ k : Fin (m' + 1), (q k).natAbs)) ≤
          ((2 * a) / (1 - Real.exp (-b))) *
            (((2 * a * R / (1 - Real.exp (-b))) ^ m') / (m'.factorial : ℝ)) := by
      rw [tsum_mul_left]
      refine (mul_le_mul_of_nonneg_left
        (tsum_exp_neg_l1_le (Nat.succ_le_succ (Nat.zero_le m')) hb) (by positivity)).trans_eq ?_
      set q : ℝ := 1 - Real.exp (-b)
      have hpow :
          (2 : ℝ) ^ (m' + 1) * a ^ (m' + 1) * q ^ (-((m' + 1 : ℕ) : ℤ)) =
            ((2 * a) / q) * ((2 * a / q) ^ m') := by
        rw [zpow_neg, zpow_natCast, div_pow, mul_pow, pow_succ (2 : ℝ) m', pow_succ a m',
          pow_succ q m', mul_inv]
        ring
      calc ((R ^ m' / (m'.factorial : ℝ)) * a ^ (m' + 1)) *
            ((2 : ℝ) ^ (m' + 1) * q ^ (-((m' + 1 : ℕ) : ℤ)))
          = (R ^ m' / (m'.factorial : ℝ)) *
              ((2 : ℝ) ^ (m' + 1) * a ^ (m' + 1) * q ^ (-((m' + 1 : ℕ) : ℤ))) := by ring
        _ = (R ^ m' / (m'.factorial : ℝ)) * (((2 * a) / q) * ((2 * a / q) ^ m')) := by
            rw [hpow]
        _ = _ := by rw [div_pow, mul_pow]; ring
    have hexp_sum : Summable fun m' : ℕ ↦ ((2 * a) / (1 - Real.exp (-b))) *
        (((2 * a * R / (1 - Real.exp (-b))) ^ m') / (m'.factorial : ℝ)) :=
      (NormedSpace.expSeries_div_hasSum_exp (2 * a * R / (1 - Real.exp (-b)))).summable.mul_left
        ((2 * a) / (1 - Real.exp (-b)))
    exact Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) houter_le hexp_sum

/-- Taylor-Fourier series for the fundamental solution matrix: under exponential decay of the
Fourier coefficients, `TauCeti.dysonSeriesLeft J t` equals
$I + \sum_{m=1}^{\infty} \sum_{\mathbf{p} \in \mathbb{Z}^m} \xi_{\mathbf{p}}(t)
\mathcal{J}_{\mathbf{p}}$. -/
theorem dysonSeriesLeft_eq_tsum_scalarFactor (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {ω a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {J : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (hJ : ∀ t : ℝ, HasSum
      (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k) (J t))
    (t : ℝ) :
    TauCeti.dysonSeriesLeft J t =
      1 + ∑' m : ℕ+, ∑' q : Fin m → ℤ, scalarFactor m ω t q • fourierProd Jc q := by
  let term : (Σ m' : ℕ, Fin (m' + 1) → ℤ) → ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun x s ↦ scalarFactor (x.1 + 1) ω s x.2 • fourierProd Jc x.2
  let term' : (Σ m' : ℕ, Fin (m' + 1) → ℤ) → ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun x s ↦ (scalarFactor x.1 ω s (Fin.tail x.2) *
      Complex.exp (Complex.I * (x.2 0 : ℂ) * (ω : ℂ) * (s : ℂ))) • fourierProd Jc x.2
  let Φ : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s ↦ 1 + ∑' x, term x s
  have hterm_eq (s : ℝ) :
      (∑' m : ℕ+, ∑' q : Fin m → ℤ, scalarFactor m ω s q • fourierProd Jc q) = ∑' x, term x s := by
    have hsig : Summable fun x : (m : ℕ+) × (Fin m → ℤ) ↦
        scalarFactor x.1 ω s x.2 • fourierProd Jc x.2 :=
      (summable_norm_sigma_scalarFactor_smul_fourierProd p (ω := ω) ha hb hdecay s).of_norm
    exact hsig.tsum_sigma.symm.trans (sigmaPnatEquiv.symm.tsum_eq _).symm
  have hΦ_deriv (s : ℝ) : HasDerivAt Φ (J s * Φ s) s := by
    let R : ℝ := |s| + 1
    have hR : 0 < R := by positivity
    let u_lp : (Σ m' : ℕ, Fin (m' + 1) → ℤ) → ℝ := fun x ↦
      (R ^ x.1 / (x.1.factorial : ℝ)) * a ^ (x.1 + 1) *
        (Real.exp (-b)) ^ (∑ k : Fin (x.1 + 1), (x.2 k).natAbs)
    have hbound_lp : ∀ (x : Σ m' : ℕ, Fin (m' + 1) → ℤ) (y : ℝ), y ∈ Metric.ball (0 : ℝ) R →
        ‖lpOp p (term' x y)‖ ≤ u_lp x := by
      intro x y hy
      rcases x with ⟨m', q⟩
      have hyR : |y| ≤ R := by simpa [Real.dist_eq] using (Metric.mem_ball.1 hy).le
      rw [lpOp_smul, norm_smul, norm_mul, norm_exp_I_int_mul_ofReal, mul_one]
      have hsf_le : ‖scalarFactor m' ω y (Fin.tail q)‖ ≤ R ^ m' / (m'.factorial : ℝ) := by
        cases m' with
        | zero => simp [scalarFactor_zero]
        | succ m'' =>
          refine (norm_scalarFactor_le (Nat.succ_le_succ (Nat.zero_le m'')) ω y
            (Fin.tail q)).trans ?_
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) hyR _)
            (Nat.cast_nonneg _)
      exact (mul_le_mul hsf_le (norm_lpOp_fourierProd_decay_le p hdecay q) (norm_nonneg _)
        (by positivity)).trans_eq (by ring)
    have hu_lp : Summable u_lp := summable_exp_neg_l1_shift hR.le ha hb
    have h0 : Summable fun x ↦ lpOp p (term x 0) := by
      simp_rw [show ∀ x, lpOp p (term x 0) = 0 from fun x ↦ by
        simp [term, scalarFactor_zero_time]]
      exact summable_zero
    have htsum_lp := hasDerivAt_tsum_of_isPreconnected hu_lp Metric.isOpen_ball
      (convex_ball (0 : ℝ) R).isPreconnected
      (fun x y _ ↦ (hasDerivAt_lpOp_iff p).2
        (hasDerivAt_scalarFactor_smul ω x.1 x.2 (fourierProd Jc x.2) y))
      hbound_lp (Metric.mem_ball_self hR) h0 (show s ∈ Metric.ball (0 : ℝ) R by simp [R])
    have htsum : HasDerivAt (fun u : ℝ ↦ ∑' x, term x u) (∑' x, term' x s) s := by
      rw [← hasDerivAt_lpOp_iff p]
      simpa only [lpOp_tsum] using htsum_lp
    have hΦ_hasDeriv : HasDerivAt Φ (∑' x, term' x s) s :=
      htsum.const_add (1 : Matrix (Fin n) (Fin n) ℂ)
    have hsum_term' : Summable fun x ↦ term' x s :=
      ((summable_norm_iff_summable_norm_lpOp p).2
        (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun x ↦ hbound_lp x s (by simp [R])) hu_lp)).of_norm
    have hsum_term_norm : Summable fun x ↦ ‖term x s‖ :=
      sigmaPnatEquiv.symm.summable_iff.2
        (summable_norm_sigma_scalarFactor_smul_fourierProd p (ω := ω) ha hb hdecay s)
    have hsum_J_norm : Summable fun k : ℤ ↦
        ‖Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (s : ℂ)) • Jc k‖ := by
      refine (summable_norm_of_decay p hb hdecay).congr fun k ↦ ?_
      rw [norm_smul, norm_exp_I_int_mul_ofReal, one_mul]
    have hrhs : (∑' x, term' x s) = J s * Φ s := by
      have h1 := hsum_term'.tsum_sigma
      have houter := hsum_term'.sigma
      have h2 := houter.tsum_eq_zero_add
      have hm0 : (∑' q : Fin 1 → ℤ, term' ⟨0, q⟩ s) = J s := by
        have hcongr : ∀ q : Fin 1 → ℤ, term' ⟨0, q⟩ s =
            Complex.exp (Complex.I * (q 0 : ℂ) * (ω : ℂ) * (s : ℂ)) • Jc (q 0) :=
          fun q ↦ by simp [term', scalarFactor_zero]
        exact (tsum_congr hcongr).trans
          (((Equiv.funUnique (Fin 1) ℤ).tsum_eq
            (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (s : ℂ)) • Jc k)).trans
            (hJ s).tsum_eq)
      have hm_succ : (∑' m'' : ℕ, ∑' q : Fin (m'' + 2) → ℤ, term' ⟨m'' + 1, q⟩ s) =
          J s * ∑' x, term x s := by
        have hsub : Summable fun x : Σ m'' : ℕ, Fin (m'' + 2) → ℤ ↦ term' ⟨x.1 + 1, x.2⟩ s :=
          hsum_term'.comp_injective fun ⟨m1, q1⟩ ⟨m2, q2⟩ h ↦ by cases h; rfl
        have hprod := (congrArg (· * ∑' y, term y s) (hJ s).tsum_eq.symm).trans
          (tsum_mul_tsum_of_summable_norm hsum_J_norm hsum_term_norm)
        refine hsub.tsum_sigma.symm.trans
          ((sigmaSuccEquiv.symm.tsum_eq fun x ↦ term' ⟨x.1 + 1, x.2⟩ s).symm.trans ?_)
        refine (tsum_congr fun ⟨k, ⟨m'', q'⟩⟩ ↦ ?_).trans hprod.symm
        dsimp [sigmaSuccEquiv, term', term]
        rw [Fin.cons_zero, Fin.tail_cons, fourierProd_cons, mul_smul_comm, smul_mul_assoc,
          smul_smul]
      refine (h1.trans h2).trans ((congrArg₂ (· + ·) hm0 hm_succ).trans ?_)
      rw [show Φ s = 1 + ∑' x, term x s from rfl, mul_add, mul_one]
    exact hΦ_hasDeriv.congr_deriv hrhs
  have hΦ0 : Φ 0 = 1 := by
    simp [Φ, show ∀ x, term x 0 = 0 from fun x ↦ by simp [term, scalarFactor_zero_time]]
  rw [hterm_eq t]
  exact (fundMat_unique (hasSum_fourierSeries_continuous p hb hdecay hJ) hΦ0 hΦ_deriv t).symm

/-- Any matrix solution of $\dot{\Phi}(t) = J(t) \Phi(t)$ with $\Phi(0) = I$ equals the
Taylor-Fourier series when the Fourier coefficients of `J` decay exponentially. -/
theorem eq_tsum_scalarFactor_of_hasDerivAt (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ} {ω a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) {J : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {Jc : ℤ → Matrix (Fin n) (Fin n) ℂ}
    (hdecay : ∀ k : ℤ, ‖lpOp p (Jc k)‖ ≤ a * Real.exp (-b * |(k : ℝ)|))
    (hJ : ∀ t : ℝ, HasSum
      (fun k : ℤ ↦ Complex.exp (Complex.I * (k : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc k) (J t))
    {Φ : ℝ → Matrix (Fin n) (Fin n) ℂ} (hΦ0 : Φ 0 = 1)
    (hΦ : ∀ s, HasDerivAt Φ (J s * Φ s) s) (t : ℝ) :
    Φ t = 1 + ∑' m : ℕ+, ∑' q : Fin m → ℤ, scalarFactor m ω t q • fourierProd Jc q := by
  rw [fundMat_unique (hasSum_fourierSeries_continuous p hb hdecay hJ) hΦ0 hΦ t]
  exact dysonSeriesLeft_eq_tsum_scalarFactor p ha hb hdecay hJ t

end PropagatorSeries

/-! ### Series expressions for `hillQ` and `directKoopmanHill` -/

section KoopmanHillSeries

/-- The matrix ODE satisfied by `hillQ N ω Jc`. -/
theorem hasDerivAt_hillQ {N n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    HasDerivAt (hillQ N ω Jc)
      (((Complex.I * (ω : ℂ)) • hillDiag N n +
        NormedSpace.exp ((Complex.I * (ω : ℂ) * (t : ℂ)) • hillDiag N n) *
          hillMatrix N ω Jc *
          NormedSpace.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)) • hillDiag N n)) *
        hillQ N ω Jc t) t := by
  let X : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ :=
    (Complex.I * (ω : ℂ)) • hillDiag N n
  have hX_smul (s : ℝ) : s • X = (Complex.I * (ω : ℂ) * (s : ℂ)) • hillDiag N n := by
    dsimp [X]; rw [← Complex.coe_smul, smul_smul]; congr 1; ring
  have hA : HasDerivAt
      (fun s : ℝ ↦ NormedSpace.exp ((Complex.I * (ω : ℂ) * (s : ℂ)) • hillDiag N n))
      (X * NormedSpace.exp ((Complex.I * (ω : ℂ) * (t : ℂ)) • hillDiag N n)) t := by
    rw [show (fun s : ℝ ↦ NormedSpace.exp ((Complex.I * (ω : ℂ) * (s : ℂ)) • hillDiag N n)) =
          fun s ↦ NormedSpace.exp (s • X) from
        funext fun s ↦ congrArg NormedSpace.exp (hX_smul s).symm, ← hX_smul t]
    exact hasDerivAt_exp_smul_const' (𝕂 := ℝ) X t
  have hB : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • hillMatrix N ω Jc))
      (hillMatrix N ω Jc * NormedSpace.exp (t • hillMatrix N ω Jc)) t :=
    hasDerivAt_exp_smul_const' (𝕂 := ℝ) (hillMatrix N ω Jc) t
  let Rmul : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ →L[ℝ]
      Matrix (BlockIdx N × Fin n) (Fin n) ℂ :=
    LinearMap.mkContinuous
      { toFun := fun M ↦ M * hillStack N n
        map_add' := fun M₁ M₂ ↦ Matrix.add_mul M₁ M₂ _
        map_smul' := fun r M ↦ Matrix.smul_mul r M _ }
      ‖hillStack N n‖ fun M ↦ (Matrix.linfty_opNorm_mul M _).trans_eq (mul_comm _ _)
  let E : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ :=
    NormedSpace.exp ((Complex.I * (ω : ℂ) * (t : ℂ)) • hillDiag N n)
  let E' : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ :=
    NormedSpace.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)) • hillDiag N n)
  let F : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ :=
    NormedSpace.exp (t • hillMatrix N ω Jc)
  have hcancel : E' * E = 1 := by
    dsimp [E, E']
    rw [hillDiag_def, ← blockDiag_smul, ← blockDiag_smul, exp_blockDiag, exp_blockDiag,
      ← blockDiag_mul]
    convert blockDiag_one (N := N) (n := n)
    ext j; simp [← Complex.exp_add]
  have hQ_eq : hillQ N ω Jc = fun s : ℝ ↦
      Rmul (NormedSpace.exp ((Complex.I * (ω : ℂ) * (s : ℂ)) • hillDiag N n) *
        NormedSpace.exp (s • hillMatrix N ω Jc)) :=
    funext fun s ↦ hillQ_def N ω Jc s
  rw [hQ_eq]
  refine (Rmul.hasFDerivAt.comp_hasDerivAt t (hA.mul hB)).congr_deriv ?_
  dsimp only [Rmul, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  change (X * E * F + E * (hillMatrix N ω Jc * F)) * hillStack N n =
    (X + E * hillMatrix N ω Jc * E') * (E * F * hillStack N n)
  calc (X * E * F + E * (hillMatrix N ω Jc * F)) * hillStack N n
      = X * (E * F * hillStack N n) +
          E * hillMatrix N ω Jc * (E' * E) * (F * hillStack N n) := by
        rw [hcancel, mul_one]; simp only [Matrix.add_mul, Matrix.mul_assoc]
    _ = (X + E * hillMatrix N ω Jc * E') * (E * F * hillStack N n) := by
        simp only [Matrix.add_mul, Matrix.mul_assoc]

/-- Block entry evaluation of the time-dependent generator in `hasDerivAt_hillQ`: its `(j, k)`-th
block equals `exp(i (j - k) ω t) • Jc (j - k)`. -/
theorem blockEntry_hillQ_generator {N n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) (j k : BlockIdx N) :
    blockEntry
        ((Complex.I * (ω : ℂ)) • hillDiag N n +
          NormedSpace.exp ((Complex.I * (ω : ℂ) * (t : ℂ)) • hillDiag N n) *
            hillMatrix N ω Jc *
            NormedSpace.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)) • hillDiag N n))
        j k =
      Complex.exp (Complex.I * ((j.1 - k.1 : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ)) • Jc (j.1 - k.1) := by
  let d : BlockIdx N → ℂ := fun r ↦ ((r.1 : ℤ) : ℂ)
  have hexp1 : NormedSpace.exp ((Complex.I * (ω : ℂ) * (t : ℂ)) • hillDiag N n) =
      blockDiag fun r : BlockIdx N ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ) * d r) := by
    rw [hillDiag_def, ← blockDiag_smul, exp_blockDiag]; rfl
  have hexp2 : NormedSpace.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)) • hillDiag N n) =
      blockDiag fun r : BlockIdx N ↦ Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)) * d r) := by
    rw [hillDiag_def, ← blockDiag_smul, exp_blockDiag]; rfl
  rw [blockEntry_add, blockEntry_smul, blockEntry_hillDiag, hexp1, hexp2,
    blockEntry_mul_blockDiag, blockEntry_blockDiag_mul, blockEntry_hillMatrix, smul_smul,
    smul_sub]
  have hexp_mul :
      Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)) * d k) *
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ) * d j) =
        Complex.exp (Complex.I * ((j.1 - k.1 : ℤ) : ℂ) * (ω : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; dsimp [d]; push_cast; ring
  rw [hexp_mul]
  by_cases hjk : j = k
  · subst hjk; simp [smul_smul]
  · simp [hjk]

private lemma norm_one_matrix_le (n : ℕ) : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ ≤ 1 := by
  cases n with
  | zero => simp [Matrix.linfty_opNorm_def]
  | succ n' => simp

private lemma norm_fourierProd_le {n : ℕ} (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ) {m : ℕ}
    (q : Fin m → ℤ) :
    ‖fourierProd Jc q‖ ≤ ∏ k : Fin m, ‖Jc (q k)‖ := by
  rw [fourierProd_def]
  induction m with
  | zero => simpa using norm_one_matrix_le n
  | succ m' ih =>
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (ih (Fin.tail q)) (norm_nonneg _))

private lemma norm_fourierProd_le_sup {N n : ℕ} (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ)
    {j : BlockIdx N} {m : ℕ} {q : Fin m → ℤ} (hq : q ∈ eligibleSet N (j.1 : ℝ) m) :
    ‖fourierProd Jc q‖ ≤
      ((Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))).sup'
        ⟨0, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩ fun k ↦ ‖Jc k‖) ^ m := by
  have hj_mem := Finset.mem_Icc.1 j.2
  have hj : |(j.1 : ℝ)| ≤ (N : ℝ) :=
    abs_le.2 ⟨by exact_mod_cast hj_mem.1, by exact_mod_cast hj_mem.2⟩
  let I : Finset ℤ := Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))
  have h0I : (0 : ℤ) ∈ I := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  let M : ℝ := I.sup' ⟨0, h0I⟩ fun k ↦ ‖Jc k‖
  refine (norm_fourierProd_le Jc q).trans ?_
  have hprod : ∏ k : Fin m, ‖Jc (q k)‖ ≤ ∏ _k : Fin m, M := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦ ?_
    have hkI : q k ∈ I := by
      have hna := natAbs_le_two_mul_of_mem_eligibleSet hj hq k
      exact Finset.mem_Icc.2 (by omega)
    exact Finset.le_sup' (fun r ↦ ‖Jc r‖) hkI
  simpa [M] using hprod

private lemma card_eligibleSet_le {N : ℕ} {j : ℝ} (hj : |j| ≤ (N : ℝ)) (m : ℕ) :
    Nat.card ↥(eligibleSet N j m) ≤ (4 * N + 1) ^ m := by
  classical
  let S : Finset (Fin m → ℤ) :=
    Fintype.piFinset fun _ : Fin m ↦ Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))
  let f : ↥(eligibleSet N j m) → ↥S :=
    fun q ↦ ⟨q.1, Finset.mem_coe.1 (eligibleSet_subset_piFinset hj q.2)⟩
  have hf : Function.Injective f :=
    fun _ _ h ↦ Subtype.ext (by simpa [f] using congrArg Subtype.val h)
  have hle := Nat.card_le_card_of_injective f hf
  have hS : Nat.card ↥S = (4 * N + 1) ^ m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    congr 1; omega
  exact hle.trans_eq hS

private lemma tsum_const_of_finite {α : Type*} (h : Finite α) (c : ℝ) :
    (∑' _ : α, c) = (Nat.card α : ℝ) * c := by
  cases nonempty_fintype α
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]

private lemma summable_eligible_const_bound {N : ℕ} {j : BlockIdx N} {C R : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R) :
    Summable fun x : Σ m' : ℕ, ↥(eligibleSet N (j.1 : ℝ) (m' + 1)) ↦
      (R ^ x.1 / (x.1.factorial : ℝ)) * C ^ (x.1 + 1) := by
  have hj_mem := Finset.mem_Icc.1 j.2
  have hj : |(j.1 : ℝ)| ≤ (N : ℝ) :=
    abs_le.2 ⟨by exact_mod_cast hj_mem.1, by exact_mod_cast hj_mem.2⟩
  refine (summable_sigma_of_nonneg ?_).2 ⟨fun m' ↦ ?_, ?_⟩
  · intro _; positivity
  · have : Finite ↥(eligibleSet N (j.1 : ℝ) (m' + 1)) :=
      (finite_eligibleSet N (j.1 : ℝ) (m' + 1)).to_subtype
    exact Summable.of_finite
  · have hexp : Summable fun m' : ℕ ↦ ((4 * (N : ℝ) + 1) * C) *
        (((4 * (N : ℝ) + 1) * C * R) ^ m' / (m'.factorial : ℝ)) :=
      (NormedSpace.expSeries_div_hasSum_exp ((4 * (N : ℝ) + 1) * C * R)).summable.mul_left
        ((4 * (N : ℝ) + 1) * C)
    refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) (fun m' ↦ ?_) hexp
    dsimp only
    rw [tsum_const_of_finite (finite_eligibleSet N (j.1 : ℝ) (m' + 1)).to_subtype]
    calc
      (Nat.card ↥(eligibleSet N (j.1 : ℝ) (m' + 1)) : ℝ) *
          ((R ^ m' / (m'.factorial : ℝ)) * C ^ (m' + 1))
        ≤ ((4 * N + 1) ^ (m' + 1) : ℝ) * ((R ^ m' / (m'.factorial : ℝ)) * C ^ (m' + 1)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_eligibleSet_le hj (m' + 1)
      _ = ((4 * (N : ℝ) + 1) * C) * (((4 * (N : ℝ) + 1) * C * R) ^ m' / (m'.factorial : ℝ)) := by
          rw [pow_succ, pow_succ, mul_pow, mul_pow]; ring

private def hillQSigmaEquiv (N : ℕ) (j : BlockIdx N) :
    ((m : ℕ+) × ↥(eligibleSet N (j.1 : ℝ) m)) ≃
      Σ m' : ℕ, ↥(eligibleSet N (j.1 : ℝ) (m' + 1)) where
  toFun
    | ⟨⟨0, h⟩, _⟩ => absurd h (Nat.lt_irrefl 0)
    | ⟨⟨m' + 1, _⟩, q⟩ => ⟨m', q⟩
  invFun y := ⟨⟨y.1 + 1, Nat.succ_pos y.1⟩, y.2⟩
  left_inv
    | ⟨⟨0, h⟩, _⟩ => absurd h (Nat.lt_irrefl 0)
    | ⟨⟨_ + 1, _⟩, _⟩ => rfl
  right_inv _ := rfl

/-- Unconditional absolute summability of the series for `colBlockEntry (hillQ N ω Jc t) j`. -/
theorem summable_norm_hillQSeries {N n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) (j : BlockIdx N) :
    Summable fun x : (m : ℕ+) × ↥(eligibleSet N (j.1 : ℝ) m) ↦
      ‖scalarFactor x.1 ω t x.2.1 • fourierProd Jc x.2.1‖ := by
  let I : Finset ℤ := Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))
  have h0I : (0 : ℤ) ∈ I := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  let M : ℝ := I.sup' ⟨0, h0I⟩ fun k ↦ ‖Jc k‖
  have hM0 : 0 ≤ M := (norm_nonneg (Jc 0)).trans (Finset.le_sup' (fun k ↦ ‖Jc k‖) h0I)
  refine (hillQSigmaEquiv N j).symm.summable_iff.1 ?_
  have hu := (summable_eligible_const_bound (j := j) hM0 (abs_nonneg t)).mul_left |t|
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun y ↦ ?_) hu
  rcases y with ⟨m', ⟨q, hq⟩⟩
  dsimp [hillQSigmaEquiv]
  rw [norm_smul]
  have hsf := norm_scalarFactor_le (Nat.succ_le_succ (Nat.zero_le m')) ω t q
  have hfp := norm_fourierProd_le_sup Jc hq
  refine (mul_le_mul hsf hfp (norm_nonneg _) (by positivity)).trans ?_
  have hfac : ((m' + 1).factorial : ℝ) = ((m' + 1 : ℕ) : ℝ) * (m'.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ m'
  rw [pow_succ |t| m', hfac]
  calc
    (|t| ^ m' * |t| / (((m' + 1 : ℕ) : ℝ) * (m'.factorial : ℝ))) * M ^ (m' + 1)
      ≤ (|t| ^ m' * |t| / (1 * (m'.factorial : ℝ))) * M ^ (m' + 1) := by
        gcongr; exact_mod_cast Nat.succ_pos m'
    _ = |t| * ((|t| ^ m' / (m'.factorial : ℝ)) * M ^ (m' + 1)) := by ring

private def hillQOneEquiv (N : ℕ) (j : BlockIdx N) :
    BlockIdx N ≃ ↥(eligibleSet N (j.1 : ℝ) 1) where
  toFun k := ⟨fun _ ↦ j.1 - k.1, by
    rw [mem_eligibleSet_succ_iff]
    have hk := Finset.mem_Icc.1 k.2
    have hsub : (j.1 : ℝ) - ((j.1 - k.1 : ℤ) : ℝ) = (k.1 : ℝ) := by push_cast; ring
    rw [hsub, eligibleSet_zero]
    exact ⟨abs_le.2 ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩, trivial⟩⟩
  invFun q := ⟨j.1 - q.1 0, sub_mem_blockIdx_of_abs_le (mem_eligibleSet_succ_iff.1 q.2).1⟩
  left_inv k := Subtype.ext (by dsimp; ring)
  right_inv q := Subtype.ext (funext fun i ↦ by fin_cases i; dsimp; ring)

private lemma blockIdx_sigma_subtype_ext {N : ℕ} {α : Type*} {S : BlockIdx N → Set α}
    {k₁ k₂ : BlockIdx N} {x₁ : ↥(S k₁)} {x₂ : ↥(S k₂)}
    (hk : k₁.1 = k₂.1) (hx : x₁.1 = x₂.1) :
    (⟨k₁, x₁⟩ : Σ k : BlockIdx N, ↥(S k)) = ⟨k₂, x₂⟩ := by
  obtain rfl : k₁ = k₂ := Subtype.ext hk
  exact congrArg (Sigma.mk k₁) (Subtype.ext hx)

private def hillQSuccEquiv (N : ℕ) (j : BlockIdx N) (m'' : ℕ) :
    (Σ k : BlockIdx N, ↥(eligibleSet N (k.1 : ℝ) (m'' + 1))) ≃
      ↥(eligibleSet N (j.1 : ℝ) (m'' + 2)) where
  toFun x := ⟨Fin.cons (j.1 - x.1.1) x.2.1,
    (mem_eligibleSet_blockIdx_succ_iff).2 ⟨x.1, by simp, x.2.2⟩⟩
  invFun q :=
    let k : BlockIdx N :=
      ⟨j.1 - q.1 0, sub_mem_blockIdx_of_abs_le (mem_eligibleSet_succ_iff.1 q.2).1⟩
    ⟨k, ⟨Fin.tail q.1, by simpa only [k, Int.cast_sub] using (mem_eligibleSet_succ_iff.1 q.2).2⟩⟩
  left_inv := fun ⟨k, ⟨q', hq'⟩⟩ ↦ by
    dsimp only
    refine blockIdx_sigma_subtype_ext
      (S := fun l : BlockIdx N ↦ eligibleSet N (l.1 : ℝ) (m'' + 1)) ?_ ?_
    · change j.1 - (Fin.cons (j.1 - k.1) q' : Fin (m'' + 2) → ℤ) 0 = k.1
      rw [Fin.cons_zero]; ring
    · change Fin.tail (Fin.cons (j.1 - k.1) q' : Fin (m'' + 2) → ℤ) = q'
      simp
  right_inv q := by
    rcases q with ⟨q, hq⟩
    refine Subtype.ext ?_; dsimp
    have h0 : j.1 - (j.1 - q 0) = q 0 := by ring
    rw [h0, Fin.cons_self_tail]

private lemma hasDerivAt_ofColBlocks {N n : ℕ}
    {M : ℝ → BlockIdx N → Matrix (Fin n) (Fin n) ℂ}
    {M' : BlockIdx N → Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hM : ∀ j : BlockIdx N, HasDerivAt (fun s ↦ M s j) (M' j) t) :
    HasDerivAt (fun s ↦ ofColBlocks (M s)) (ofColBlocks M') t := by
  let colCLM (j : BlockIdx N) :
      Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (BlockIdx N × Fin n) (Fin n) ℂ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ ofColBlocks (Pi.single j A)
        map_add' := fun A₁ A₂ ↦ by rw [Pi.single_add, ofColBlocks_add]
        map_smul' := fun r A ↦ by
          change ofColBlocks (Pi.single j ((r : ℂ) • A)) = (r : ℂ) • ofColBlocks (Pi.single j A)
          rw [Pi.single_smul, ofColBlocks_smul] }
      1 fun A ↦ by
        rw [one_mul, Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def, NNReal.coe_le_coe]
        refine Finset.sup_le fun ⟨i, r⟩ _ ↦ ?_
        by_cases hij : i = j
        · subst hij
          simpa [ofColBlocks_apply] using
            Finset.le_sup (f := fun r : Fin n ↦ ∑ s : Fin n, ‖A r s‖₊) (Finset.mem_univ r)
        · simp [ofColBlocks_apply, hij]
  have hsum_eq (B : BlockIdx N → Matrix (Fin n) (Fin n) ℂ) :
      ofColBlocks B = ∑ j : BlockIdx N, colCLM j (B j) := by
    ext ⟨i, r⟩ c
    rw [ofColBlocks_apply, Matrix.sum_apply (i, r) c Finset.univ (fun k ↦ colCLM k (B k))]
    symm
    refine (Finset.sum_eq_single i (fun k _ hk ↦ ?_) (fun hnot ↦ ?_)).trans ?_
    · change (ofColBlocks (Pi.single k (B k))) (i, r) c = 0
      simp [ofColBlocks_apply, hk]
    · exact absurd (Finset.mem_univ i) hnot
    · change (ofColBlocks (Pi.single i (B i))) (i, r) c = B i r c
      simp [ofColBlocks_apply]
  have hsum_deriv : HasDerivAt (fun s ↦ ∑ j : BlockIdx N, colCLM j (M s j))
      (∑ j : BlockIdx N, colCLM j (M' j)) t :=
    HasDerivAt.fun_sum fun j _ ↦ (colCLM j).hasFDerivAt.comp_hasDerivAt t (hM j)
  simpa only [← hsum_eq] using hsum_deriv

private lemma hasDerivAt_hillQ_block {N n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (r : BlockIdx N) (s : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ 1 + ∑' x : Σ m' : ℕ, ↥(eligibleSet N (r.1 : ℝ) (m' + 1)),
        scalarFactor (x.1 + 1) ω u x.2.1 • fourierProd Jc x.2.1)
      (∑ k : BlockIdx N,
        (Complex.exp (Complex.I * ((r.1 - k.1 : ℤ) : ℂ) * (ω : ℂ) * (s : ℂ)) • Jc (r.1 - k.1)) *
          (1 + ∑' y : Σ m' : ℕ, ↥(eligibleSet N (k.1 : ℝ) (m' + 1)),
            scalarFactor (y.1 + 1) ω s y.2.1 • fourierProd Jc y.2.1)) s := by
  let P : BlockIdx N → (m' : ℕ) → Type := fun l m' ↦ ↥(eligibleSet N (l.1 : ℝ) (m' + 1))
  let term : ∀ (l : BlockIdx N), (Σ m' : ℕ, P l m') → ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun _ x u ↦ scalarFactor (x.1 + 1) ω u x.2.1 • fourierProd Jc x.2.1
  let term' : ∀ (l : BlockIdx N), (Σ m' : ℕ, P l m') → ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun _ x u ↦ (scalarFactor x.1 ω u (Fin.tail x.2.1) *
      Complex.exp (Complex.I * (x.2.1 0 : ℂ) * (ω : ℂ) * (u : ℂ))) • fourierProd Jc x.2.1
  let I : Finset ℤ := Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))
  have h0I : (0 : ℤ) ∈ I := Finset.mem_Icc.2 ⟨by omega, by omega⟩
  let M : ℝ := I.sup' ⟨0, h0I⟩ fun k ↦ ‖Jc k‖
  have hM0 : 0 ≤ M := (norm_nonneg (Jc 0)).trans (Finset.le_sup' (fun k ↦ ‖Jc k‖) h0I)
  let R : ℝ := |s| + 1
  have hR : 0 < R := by positivity
  let u : (Σ m' : ℕ, P r m') → ℝ := fun x ↦ (R ^ x.1 / (x.1.factorial : ℝ)) * M ^ (x.1 + 1)
  have hbound : ∀ (x : Σ m' : ℕ, P r m') (y : ℝ), y ∈ Metric.ball (0 : ℝ) R →
      ‖term' r x y‖ ≤ u x := by
    intro x y hy
    rcases x with ⟨m', ⟨q, hq⟩⟩
    have hyR : |y| ≤ R := by simpa [Real.dist_eq] using (Metric.mem_ball.1 hy).le
    rw [norm_smul, norm_mul, norm_exp_I_int_mul_ofReal, mul_one]
    have hsf_le : ‖scalarFactor m' ω y (Fin.tail q)‖ ≤ R ^ m' / (m'.factorial : ℝ) := by
      cases m' with
      | zero => simp [scalarFactor_zero]
      | succ m'' =>
        refine (norm_scalarFactor_le (Nat.succ_le_succ (Nat.zero_le m'')) ω y
          (Fin.tail q)).trans ?_
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg y) hyR _)
          (Nat.cast_nonneg _)
    exact mul_le_mul hsf_le (norm_fourierProd_le_sup Jc hq) (norm_nonneg _) (by positivity)
  have hu : Summable u := summable_eligible_const_bound hM0 hR.le
  have h0 : Summable fun x : Σ m' : ℕ, P r m' ↦ term r x 0 := by
    simp_rw [show ∀ x : Σ m' : ℕ, P r m', term r x 0 = 0 from fun x ↦ by
      simp [term, scalarFactor_zero_time]]
    exact summable_zero
  have htsum := hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℝ) R).isPreconnected
    (fun x y _ ↦ hasDerivAt_scalarFactor_smul ω x.1 x.2.1 (fourierProd Jc x.2.1) y)
    hbound (Metric.mem_ball_self hR) h0 (show s ∈ Metric.ball (0 : ℝ) R by simp [R])
  have hQblk_deriv : HasDerivAt (fun v : ℝ ↦ 1 + ∑' x : Σ m' : ℕ, P r m', term r x v)
      (∑' x : Σ m' : ℕ, P r m', term' r x s) s :=
    htsum.const_add (1 : Matrix (Fin n) (Fin n) ℂ)
  have hsum_term' : Summable fun x : Σ m' : ℕ, P r m' ↦ term' r x s :=
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun x ↦ hbound x s (by simp [R])) hu).of_norm
  have hsum_term (k : BlockIdx N) : Summable fun x : Σ m' : ℕ, P k m' ↦ term k x s :=
    (hillQSigmaEquiv N k).symm.summable_iff.2 (summable_norm_hillQSeries ω Jc s k).of_norm
  have hrhs : (∑' x : Σ m' : ℕ, P r m', term' r x s) =
      ∑ k : BlockIdx N,
        (Complex.exp (Complex.I * ((r.1 - k.1 : ℤ) : ℂ) * (ω : ℂ) * (s : ℂ)) • Jc (r.1 - k.1)) *
          (1 + ∑' y : Σ m' : ℕ, P k m', term k y s) := by
    have h1 := hsum_term'.tsum_sigma
    have houter := hsum_term'.sigma
    have h2 := houter.tsum_eq_zero_add
    have hm0 : (∑' q : P r 0, term' r ⟨0, q⟩ s) = ∑ k : BlockIdx N,
        (Complex.exp (Complex.I * ((r.1 - k.1 : ℤ) : ℂ) * (ω : ℂ) * (s : ℂ)) •
          Jc (r.1 - k.1)) * 1 := by
      rw [← (hillQOneEquiv N r).tsum_eq (fun q ↦ term' r ⟨0, q⟩ s), tsum_fintype]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [hillQOneEquiv, term']; simp [scalarFactor_zero]
    have hm_succ : (∑' m'' : ℕ, ∑' q : P r (m'' + 1), term' r ⟨m'' + 1, q⟩ s) =
        ∑ k : BlockIdx N,
          (Complex.exp (Complex.I * ((r.1 - k.1 : ℤ) : ℂ) * (ω : ℂ) * (s : ℂ)) •
            Jc (r.1 - k.1)) * (∑' y : Σ m'' : ℕ, P k m'', term k y s) := by
      let c (k : BlockIdx N) : Matrix (Fin n) (Fin n) ℂ :=
        Complex.exp (Complex.I * ((r.1 - k.1 : ℤ) : ℂ) * (ω : ℂ) * (s : ℂ)) • Jc (r.1 - k.1)
      have hfin : ∀ (k : BlockIdx N) (m'' : ℕ), Finite (P k m'') :=
        fun k m'' ↦ (finite_eligibleSet N (k.1 : ℝ) (m'' + 1)).to_subtype
      have hlevel (m'' : ℕ) :
          (∑' q : P r (m'' + 1), term' r ⟨m'' + 1, q⟩ s) =
            ∑ k : BlockIdx N, c k * ∑' q' : P k m'', term k ⟨m'', q'⟩ s := by
        have : Finite (P r (m'' + 1)) := hfin r (m'' + 1)
        have : Finite (Σ k : BlockIdx N, P k m'') :=
          have := hfin; Finite.instSigma
        have hsig : Summable fun x : Σ k : BlockIdx N, P k m'' ↦
            term' r ⟨m'' + 1, hillQSuccEquiv N r m'' x⟩ s := Summable.of_finite
        have hts1 := ((hillQSuccEquiv N r m'').tsum_eq fun q ↦ term' r ⟨m'' + 1, q⟩ s).symm
        have hts2 : (∑' x : Σ k : BlockIdx N, P k m'',
              term' r ⟨m'' + 1, hillQSuccEquiv N r m'' x⟩ s) =
            ∑ k : BlockIdx N, ∑' q' : P k m'',
              term' r ⟨m'' + 1, hillQSuccEquiv N r m'' ⟨k, q'⟩⟩ s :=
          hsig.tsum_sigma.trans (tsum_fintype _)
        refine hts1.trans (hts2.trans (Finset.sum_congr rfl fun k _ ↦ ?_))
        have : Finite (P k m'') := hfin k m''
        have hk_sum : Summable fun q' : P k m'' ↦ term k ⟨m'', q'⟩ s := Summable.of_finite
        have heq_k : ∀ q' : P k m'',
            term' r ⟨m'' + 1, hillQSuccEquiv N r m'' ⟨k, q'⟩⟩ s = c k * term k ⟨m'', q'⟩ s := by
          rintro ⟨q', hq'⟩
          dsimp [c, hillQSuccEquiv, term', term]
          rw [Fin.cons_zero, Fin.tail_cons, fourierProd_cons, mul_smul_comm, smul_mul_assoc,
            smul_smul]
        exact (tsum_congr heq_k).trans (hk_sum.tsum_mul_left (c k))
      have hsum_k (k : BlockIdx N) :
          Summable fun m'' : ℕ ↦ c k * ∑' q' : P k m'', term k ⟨m'', q'⟩ s :=
        (hsum_term k).sigma.mul_left (c k)
      have hts_comm :
          (∑' m'' : ℕ, ∑ k : BlockIdx N, c k * ∑' q' : P k m'', term k ⟨m'', q'⟩ s) =
            ∑ k : BlockIdx N, ∑' m'' : ℕ, c k * ∑' q' : P k m'', term k ⟨m'', q'⟩ s :=
        Summable.tsum_finsetSum fun k _ ↦ hsum_k k
      refine (tsum_congr hlevel).trans (hts_comm.trans (Finset.sum_congr rfl fun k _ ↦ ?_))
      exact ((hsum_term k).sigma.tsum_mul_left (c k)).trans
        (congrArg (c k * ·) (hsum_term k).tsum_sigma.symm)
    refine (h1.trans h2).trans ((congrArg₂ (· + ·) hm0 hm_succ).trans ?_)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ (mul_add _ _ _).symm
  exact hQblk_deriv.congr_deriv hrhs

/-- Series expression for all blocks of `hillQ`: for every $j \in \{-N, \dots, N\}$, the $j$-th
$n \times n$ block of `hillQ N ω Jc t` equals
$I + \sum_{m=1}^{\infty} \sum_{\mathbf{p} \in \mathcal{P}_j^{(m)}} \xi_{\mathbf{p}}(t)
\mathcal{J}_{\mathbf{p}}$, without requiring exponential decay of `Jc`. -/
theorem colBlockEntry_hillQ_eq_tsum {N n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) (j : BlockIdx N) :
    colBlockEntry (hillQ N ω Jc t) j =
      1 + ∑' m : ℕ+, ∑' q : ↥(eligibleSet N (j.1 : ℝ) m),
        scalarFactor m ω t q.1 • fourierProd Jc q.1 := by
  let P : BlockIdx N → (m' : ℕ) → Type :=
    fun r m' ↦ ↥(eligibleSet N (r.1 : ℝ) (m' + 1))
  let term : ∀ (r : BlockIdx N), (Σ m' : ℕ, P r m') → ℝ → Matrix (Fin n) (Fin n) ℂ :=
    fun _ x s ↦ scalarFactor (x.1 + 1) ω s x.2.1 • fourierProd Jc x.2.1
  let Qblk : ℝ → BlockIdx N → Matrix (Fin n) (Fin n) ℂ :=
    fun s r ↦ 1 + ∑' x : Σ m' : ℕ, P r m', term r x s
  let Qseries : ℝ → Matrix (BlockIdx N × Fin n) (Fin n) ℂ := fun s ↦ ofColBlocks (Qblk s)
  have hterm_eq (s : ℝ) (r : BlockIdx N) :
      (∑' m : ℕ+, ∑' q : ↥(eligibleSet N (r.1 : ℝ) m),
          scalarFactor m ω s q.1 • fourierProd Jc q.1) =
        ∑' x : Σ m' : ℕ, P r m', term r x s := by
    have hsig : Summable fun x : (m : ℕ+) × ↥(eligibleSet N (r.1 : ℝ) m) ↦
        scalarFactor x.1 ω s x.2.1 • fourierProd Jc x.2.1 :=
      (summable_norm_hillQSeries ω Jc s r).of_norm
    exact hsig.tsum_sigma.symm.trans ((hillQSigmaEquiv N r).symm.tsum_eq _).symm
  let gen : ℝ → Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ := fun s ↦
    (Complex.I * (ω : ℂ)) • hillDiag N n +
      NormedSpace.exp ((Complex.I * (ω : ℂ) * (s : ℂ)) • hillDiag N n) *
        hillMatrix N ω Jc *
        NormedSpace.exp (-(Complex.I * (ω : ℂ) * (s : ℂ)) • hillDiag N n)
  have hQseries_deriv (s : ℝ) : HasDerivAt Qseries (gen s * Qseries s) s := by
    refine (hasDerivAt_ofColBlocks (fun r ↦ hasDerivAt_hillQ_block ω Jc r s)).congr_deriv ?_
    refine colBlockEntry_ext fun r ↦ ?_
    rw [colBlockEntry_ofColBlocks, colBlockEntry_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [blockEntry_hillQ_generator, colBlockEntry_ofColBlocks]
  let mulCLM : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ →L[ℝ]
      (Matrix (BlockIdx N × Fin n) (Fin n) ℂ →L[ℝ] Matrix (BlockIdx N × Fin n) (Fin n) ℂ) :=
    LinearMap.mkContinuous₂
      { toFun := fun A ↦
          { toFun := fun Q ↦ A * Q
            map_add' := fun Q₁ Q₂ ↦ Matrix.mul_add A Q₁ Q₂
            map_smul' := fun c Q ↦ Matrix.mul_smul A c Q }
        map_add' := fun A₁ A₂ ↦ by ext Q i j; simp [Matrix.add_mul]
        map_smul' := fun c A ↦ by ext Q i j; simp [Matrix.smul_mul] }
      1 fun A Q ↦ by simpa [one_mul] using Matrix.linfty_opNorm_mul A Q
  have hgen_cont : Continuous gen := by
    let X : Matrix (BlockIdx N × Fin n) (BlockIdx N × Fin n) ℂ :=
      (Complex.I * (ω : ℂ)) • hillDiag N n
    have hX_smul (s : ℝ) : s • X = (Complex.I * (ω : ℂ) * (s : ℂ)) • hillDiag N n := by
      dsimp [X]; rw [← Complex.coe_smul, smul_smul]; congr 1; ring
    have hnegX_smul (s : ℝ) : (-s) • X = (-(Complex.I * (ω : ℂ) * (s : ℂ))) • hillDiag N n := by
      rw [neg_smul, hX_smul, neg_smul]
    have hcont_exp : Continuous fun s : ℝ ↦
        NormedSpace.exp ((Complex.I * (ω : ℂ) * (s : ℂ)) • hillDiag N n) := by
      simp_rw [← hX_smul]; exact differentiable_exp_smul_const ℝ X |>.continuous
    have hcont_exp_neg : Continuous fun s : ℝ ↦
        NormedSpace.exp (-(Complex.I * (ω : ℂ) * (s : ℂ)) • hillDiag N n) := by
      simp_rw [← hnegX_smul]
      exact (differentiable_exp_smul_const ℝ X |>.comp differentiable_neg).continuous
    exact continuous_const.add ((hcont_exp.mul continuous_const).mul hcont_exp_neg)
  have hL_cont : Continuous fun s ↦ mulCLM (gen s) := mulCLM.continuous.comp hgen_cont
  have hQseries0 : Qseries 0 = hillQ N ω Jc 0 := by
    rw [hillQ_zero]
    refine colBlockEntry_ext fun r ↦ ?_
    simp [Qseries, Qblk, show ∀ x : Σ m' : ℕ, P r m', term r x 0 = 0 from fun x ↦ by
      simp [term, scalarFactor_zero_time]]
  have heq := hL_cont.eq_of_hasDerivAt_clm_apply hQseries_deriv (hasDerivAt_hillQ ω Jc) hQseries0
  have heq_t := congrArg (fun f ↦ colBlockEntry (f t) j) heq
  simpa [Qseries, Qblk, hterm_eq t j] using heq_t.symm

/-- Series expression for the direct Koopman-Hill projection over the central eligible
parallelotope `eligibleSet N 0 m`. -/
theorem directKoopmanHill_eq_tsum {N n : ℕ} (ω : ℝ) (Jc : ℤ → Matrix (Fin n) (Fin n) ℂ)
    (t : ℝ) :
    directKoopmanHill N ω Jc t =
      1 + ∑' m : ℕ+, ∑' q : ↥(eligibleSet N (0 : ℝ) m),
        scalarFactor m ω t q.1 • fourierProd Jc q.1 := by
  rw [directKoopmanHill_eq_colBlockEntry_zero, colBlockEntry_hillQ_eq_tsum, coe_zeroBlockIdx,
    Int.cast_zero]

end KoopmanHillSeries

end Papers.arxiv_2503_21318

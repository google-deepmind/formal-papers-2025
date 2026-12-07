module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Whiting, "Boundary measurements of
   positive networks on a cylinder of maximal rank 2 and 3", arXiv:2503.19275,
   https://arxiv.org/abs/2503.19275. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19275.MainTheorem
public import Papers.arxiv_2503_19275.PerfectNetworks

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Classification Theorem (`Theorem 1.1`) and Joint Non-Vacuity Witnesses

This module unites the constructive column-operation characterizations (`Theorem 4.9` and
`Theorem 5.8`) with the full bidirectional cylindrical network decomposition and realization
(`Proposition 3.5`, `prop_construct_network`) to prove the complete `↔` main classification theorem
(`Theorem 1.1`) of David Whiting, *Boundary measurements of positive networks on
a cylinder of maximal rank 2 and 3* (`arXiv:2503.19275`), together with counterexamples refuting
omitted hypotheses in literal `Theorem 1.1(i)` and joint intended-domain non-vacuity witnesses for
rank `3`, `Figure 1`, and rank `2`.

## Main declarations

- `Papers.arxiv_2503_19275.Thm_main_part1_iff`: full `↔` classification of `Theorem 1.1(i)`
  (`IsBoundaryMeasurementMatrix M ↔ IsNonnegMatrix M ∧ cvar M = 2` for zero-column-free `2 × n`
  matrices of rank `2`).
- `Papers.arxiv_2503_19275.Thm_main_part1_general_iff`: general `↔` classification of
  `Theorem 1.1(i)` (`IsBoundaryMeasurementMatrix M ↔ IsNonnegMatrix M ∧
  cvar (nonzeroColsMatrix M) = 2` for arbitrary `2 × n` matrices of rank `2`).
- `Papers.arxiv_2503_19275.Thm_main_part2_iff`: full `↔` classification of `Theorem 1.1(ii)`
  (`IsBoundaryMeasurementMatrix M ↔ HasNonnegOddMinors M` for `3 × n` matrices of rank `3`).
- `Papers.arxiv_2503_19275.Thm_main`: complete bidirectional main classification theorem
  (`Theorem 1.1`) for maximal rank `m ∈ {2, 3}`.
- `Papers.arxiv_2503_19275.nonneg_necessary_in_Thm_main_part1`,
  `Papers.arxiv_2503_19275.nonzero_col_necessary_in_Thm_main_part1`: counterexamples showing
  that literal `Theorem 1.1(i)` (`main.tex`, lines 67–69) fails if either `IsNonnegMatrix M` or
  zero-column-freeness is omitted.
- `Papers.arxiv_2503_19275.nonvacuity_rank3_network`,
  `Papers.arxiv_2503_19275.nonvacuity_figure1_network`,
  `Papers.arxiv_2503_19275.nonvacuity_rank2_network`: joint non-vacuity witnesses on genuine
  cylindrical networks.
-/

public section

namespace Papers.arxiv_2503_19275

section BoundaryClassification

/-- Every boundary measurement matrix is entrywise nonnegative. -/
theorem IsBoundaryMeasurementMatrix.isNonneg {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (h : IsBoundaryMeasurementMatrix M) : IsNonnegMatrix M := by
  obtain ⟨N, srcs, snks, _, _, _, _, _, rfl⟩ := h
  exact N.boundaryMatrix_isNonneg srcs snks

/-- **Theorem 1.1(i) (sufficiency)**: Every nonnegative `2 × n` real matrix `M`
of rank `2` with no zero columns and `cvar M = 2` is the boundary measurement matrix of a positive
cylindrical network. -/
theorem Thm_main_part1_sufficient {n : ℕ} (M : Matrix (Fin 2) (Fin n) ℝ)
    (hM : IsNonnegMatrix M) (hnz : ∀ j : Fin n, M.col j ≠ 0) (hrank : M.rank = 2)
    (hcvar : cvar M = 2) :
    IsBoundaryMeasurementMatrix M :=
  isBoundaryMeasurementMatrix_of_isConstructibleFrom_one
    ((Thm_main_2xn M hM hnz hrank).1 hcvar)

/-- **Theorem 1.1(i) (general sufficiency)**: Every nonnegative `2 × n` real
matrix `M` of rank `2` with `cvar (nonzeroColsMatrix M) = 2` is the boundary measurement matrix of
a positive cylindrical network (including matrices with zero columns). -/
theorem Thm_main_part1_general_sufficient {n : ℕ} (M : Matrix (Fin 2) (Fin n) ℝ)
    (hM : IsNonnegMatrix M) (hrank : M.rank = 2)
    (hcvar : cvar (nonzeroColsMatrix M) = 2) :
    IsBoundaryMeasurementMatrix M :=
  isBoundaryMeasurementMatrix_of_isConstructibleFrom_one
    ((Thm_main_2xn_general M hM hrank).1 hcvar)

/-- **Theorem 1.1(ii) (sufficiency)**: Every `3 × n` real matrix `M` of rank `3`
whose odd-dimensional minors are all nonnegative (`HasNonnegOddMinors M`) is the boundary
measurement matrix of a positive cylindrical network. -/
theorem Thm_main_part2_sufficient {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ)
    (hodd : HasNonnegOddMinors M) (hrank : M.rank = 3) :
    IsBoundaryMeasurementMatrix M :=
  isBoundaryMeasurementMatrix_of_isConstructibleFrom_one
    ((Thm_main_3xn_iff M hrank).1 hodd)

/-- **Theorem 1.1(i) (full equivalence, zero-column-free form)**: A `2 × n`
real matrix `M` of rank `2` with no zero columns is a boundary measurement matrix of a positive
cylindrical network if and only if `M` is entrywise nonnegative and `cvar M = 2`. -/
theorem Thm_main_part1_iff {n : ℕ} (M : Matrix (Fin 2) (Fin n) ℝ)
    (hnz : ∀ j : Fin n, M.col j ≠ 0) (hrank : M.rank = 2) :
    IsBoundaryMeasurementMatrix M ↔ IsNonnegMatrix M ∧ cvar M = 2 := by
  have hn : 0 < n := by
    have hle : M.rank ≤ n := by simpa using M.rank_le_card_width
    omega
  constructor
  · intro hbm
    have hM : IsNonnegMatrix M := hbm.isNonneg
    have hcons : IsConstructibleFrom M (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      (prop_construct_network (by decide) hn M).mp hbm
    exact ⟨hM, (Thm_main_2xn M hM hnz hrank).mpr hcons⟩
  · rintro ⟨hM, hcvar⟩
    exact Thm_main_part1_sufficient M hM hnz hrank hcvar

/-- **Theorem 1.1(i) (full equivalence, general form allowing zero columns)**:
A `2 × n` real matrix `M` of rank `2` is a boundary measurement matrix of a positive cylindrical
network if and only if `M` is entrywise nonnegative and `cvar (nonzeroColsMatrix M) = 2`. -/
theorem Thm_main_part1_general_iff {n : ℕ} (M : Matrix (Fin 2) (Fin n) ℝ)
    (hrank : M.rank = 2) :
    IsBoundaryMeasurementMatrix M ↔ IsNonnegMatrix M ∧ cvar (nonzeroColsMatrix M) = 2 := by
  have hn : 0 < n := by
    have hle : M.rank ≤ n := by simpa using M.rank_le_card_width
    omega
  constructor
  · intro hbm
    have hM : IsNonnegMatrix M := hbm.isNonneg
    have hcons : IsConstructibleFrom M (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
      (prop_construct_network (by decide) hn M).mp hbm
    exact ⟨hM, (Thm_main_2xn_general M hM hrank).mpr hcons⟩
  · rintro ⟨hM, hcvar⟩
    exact Thm_main_part1_general_sufficient M hM hrank hcvar

/-- **Theorem 1.1(ii) (full equivalence)**: A `3 × n` real matrix `M` of
rank `3` is a boundary measurement matrix of a positive cylindrical network if and only if every
odd-dimensional (`1 × 1` and `3 × 3`) minor of `M` is nonnegative (`HasNonnegOddMinors M`). -/
theorem Thm_main_part2_iff {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ)
    (hrank : M.rank = 3) :
    IsBoundaryMeasurementMatrix M ↔ HasNonnegOddMinors M := by
  have hn : 0 < n := by
    have hle : M.rank ≤ n := by simpa using M.rank_le_card_width
    omega
  rw [prop_construct_network (by decide) hn M]
  exact (Thm_main_3xn_iff M hrank).symm

/-- **Theorem 1.1**: Complete bidirectional classification of boundary
measurement matrices of maximal rank `m ∈ {2, 3}` via constructibility from `I_m` (`Theorem 4.9`
and `Theorem 5.8`) and cylindrical network decomposition/realization (`Proposition 3.5`):
1. For a nonnegative `2 × n` matrix `M` of rank `2`:
   - `cvar (nonzeroColsMatrix M) = 2 ↔ IsConstructibleFrom M I₂`, and
     `cvar (nonzeroColsMatrix M) = 2 ↔ IsBoundaryMeasurementMatrix M`;
   - when `M` has no zero columns, `cvar M = 2 ↔ IsConstructibleFrom M I₂` and
     `cvar M = 2 ↔ IsBoundaryMeasurementMatrix M`.
2. For a `3 × n` matrix `M` of rank `3`,
   `HasNonnegOddMinors M ↔ IsConstructibleFrom M I₃`, and
   `HasNonnegOddMinors M ↔ IsBoundaryMeasurementMatrix M`. -/
theorem Thm_main :
    (∀ {n : ℕ} (M : Matrix (Fin 2) (Fin n) ℝ),
      IsNonnegMatrix M → M.rank = 2 →
      (cvar (nonzeroColsMatrix M) = 2 ↔ IsConstructibleFrom M (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (cvar (nonzeroColsMatrix M) = 2 ↔ IsBoundaryMeasurementMatrix M)) ∧
    (∀ {n : ℕ} (M : Matrix (Fin 2) (Fin n) ℝ),
      IsNonnegMatrix M → (∀ j : Fin n, M.col j ≠ 0) → M.rank = 2 →
      (cvar M = 2 ↔ IsConstructibleFrom M (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
      (cvar M = 2 ↔ IsBoundaryMeasurementMatrix M)) ∧
    (∀ {n : ℕ} (M : Matrix (Fin 3) (Fin n) ℝ),
      M.rank = 3 →
      (HasNonnegOddMinors M ↔ IsConstructibleFrom M (1 : Matrix (Fin 3) (Fin 3) ℝ)) ∧
      (HasNonnegOddMinors M ↔ IsBoundaryMeasurementMatrix M)) := by
  refine
    ⟨fun M hM hrank ↦
      ⟨Thm_main_2xn_general M hM hrank,
       ⟨Thm_main_part1_general_sufficient M hM hrank,
        fun hbm ↦ ((Thm_main_part1_general_iff M hrank).mp hbm).2⟩⟩,
     fun M hM hnz hrank ↦
      ⟨Thm_main_2xn M hM hnz hrank,
       ⟨Thm_main_part1_sufficient M hM hnz hrank,
        fun hbm ↦ ((Thm_main_part1_iff M hnz hrank).mp hbm).2⟩⟩,
     fun M hrank ↦
      ⟨Thm_main_3xn_iff M hrank, (Thm_main_part2_iff M hrank).symm⟩⟩

/-- **Counterexample to literal Theorem 1.1(i) (`main.tex`, lines 67–69) without entrywise
nonnegativity**: `M = !![1, 0; 0, -1]` has no zero columns, `M.rank = 2`, and `cvar M = 2`, yet is
not a boundary measurement matrix of any positive cylindrical network (since `M 1 1 = -1 < 0`). -/
theorem nonneg_necessary_in_Thm_main_part1 :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    (∀ j : Fin 2, M.col j ≠ 0) ∧
    M.rank = 2 ∧
    cvar M = 2 ∧
    ¬ IsBoundaryMeasurementMatrix M := by
  intro M
  have hnz : ∀ j : Fin 2, M.col j ≠ 0 := by
    intro j hcol
    fin_cases j
    · have h0 := congrFun hcol 0; simp [M] at h0
    · have h1 := congrFun hcol 1; simp [M] at h1
  have hrk : M.rank = 2 := by
    have hle : M.rank ≤ 2 := by simpa using M.rank_le_card_height
    have hge : 2 ≤ M.rank :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
        ⟨(RelEmbedding.refl (· ≤ ·) : Fin 2 ↪o Fin 2).toEmbedding,
         (RelEmbedding.refl (· ≤ ·) : Fin 2 ↪o Fin 2).toEmbedding, by
          change M.det ≠ 0; rw [Matrix.det_fin_two]; simp [M]⟩
    omega
  obtain ⟨hcvar, _⟩ := nonneg_necessary_in_Thm_main_2xn
  refine ⟨hnz, hrk, hcvar, fun hbm ↦ ?_⟩
  have h11 : (0 : ℝ) ≤ M 1 1 := hbm.isNonneg 1 1
  norm_num [M] at h11

/-- **Counterexample to literal Theorem 1.1(i) (`main.tex`, lines 67–69) with zero columns**:
`M = !![1, 0, 1, 0, 0; 0, 1, 0, 1, 0]` is entrywise nonnegative of rank `2` with `cvar M = 2`, yet
is not a boundary measurement matrix of any cylindrical network. -/
theorem nonzero_col_necessary_in_Thm_main_part1 :
    let M : Matrix (Fin 2) (Fin 5) ℝ := !![1, 0, 1, 0, 0; 0, 1, 0, 1, 0]
    IsNonnegMatrix M ∧
    M.rank = 2 ∧
    cvar M = 2 ∧
    ¬ IsBoundaryMeasurementMatrix M := by
  intro M
  obtain ⟨hM, hrk, hcvar, hnot_cons⟩ := nonzero_col_necessary_in_Thm_main_2xn
  refine ⟨hM, hrk, hcvar, fun hbm ↦ hnot_cons ?_⟩
  exact (prop_construct_network (by decide) (by decide) M).mp hbm

/-- **Joint non-vacuity witness for rank `3` (`Theorem 1.1(ii)`)**: The `3 × 3` matrix
`B = !![1, 1, 0; 0, 1, 1; 1, 0, 1]` (`det B = 2 > 0`) simultaneously satisfies every hypothesis
of `Thm_main_part2_iff` and `Thm_main_3xn_iff` (`rank = 3`, no zero columns,
`HasNonnegOddMinors`, `IsConstructibleFrom _ I₃`, and `IsBoundaryMeasurementMatrix`). -/
theorem nonvacuity_rank3_network :
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![1, 1, 0; 0, 1, 1; 1, 0, 1]
    B.rank = 3 ∧
    (∀ j : Fin 3, B.col j ≠ 0) ∧
    HasNonnegOddMinors B ∧
    IsConstructibleFrom B (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    IsBoundaryMeasurementMatrix B := by
  intro B
  have hdet : B.det = 2 := by
    norm_num [Matrix.det_fin_three, B]
  have hrk : B.rank = 3 := by
    have hle : B.rank ≤ 3 := by
      simpa using B.rank_le_card_height
    have hge : 3 ≤ B.rank :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.2
        ⟨(RelEmbedding.refl (· ≤ ·) : Fin 3 ↪o Fin 3).toEmbedding,
         (RelEmbedding.refl (· ≤ ·) : Fin 3 ↪o Fin 3).toEmbedding, by
          change B.det ≠ 0; rw [hdet]; norm_num⟩
    omega
  have hnz : ∀ j : Fin 3, B.col j ≠ 0 := by
    intro j hcol
    fin_cases j
    · have h0 := congrFun hcol 0; simp [B] at h0
    · have h1 := congrFun hcol 1; simp [B] at h1
    · have h2 := congrFun hcol 2; simp [B] at h2
  have hodd : HasNonnegOddMinors B := by
    rw [hasNonnegOddMinors_fin3_iff]
    refine ⟨fun r j ↦ ?_, (hasNonnegThreeMinors_fin3_iff _).2 fun c ↦ ?_⟩
    · fin_cases r <;> fin_cases j <;> simp [B]
    · rw [orderEmb_fin3_eq_id c, Matrix.submatrix_id_id, hdet]; norm_num
  exact ⟨hrk, hnz, hodd, (Thm_main_3xn_iff B hrk).1 hodd,
    Thm_main_part2_sufficient B hodd hrk⟩

/-- **Joint non-vacuity witness for Figure 1**: The explicit
perfect cylindrical network `figure1Network` realizes `B = !![1, 2, 1; 1, 2, 1; 0, 1, 1]`,
which simultaneously satisfies `IsNonnegMatrix`, no zero columns, `rank = 2`,
`HasNonnegOddMinors`, and `IsBoundaryMeasurementMatrix`. -/
theorem nonvacuity_figure1_network :
    let B : Matrix (Fin 3) (Fin 3) ℝ := !![1, 2, 1; 1, 2, 1; 0, 1, 1]
    IsNonnegMatrix B ∧
    (∀ j : Fin 3, B.col j ≠ 0) ∧
    B.rank = 2 ∧
    HasNonnegOddMinors B ∧
    IsBoundaryMeasurementMatrix B := by
  intro B
  have hB : IsNonnegMatrix B := by
    intro r j; fin_cases r <;> fin_cases j <;> simp [B]
  have hnz : ∀ j : Fin 3, B.col j ≠ 0 := by
    intro j hcol
    fin_cases j
    · have h0 := congrFun hcol 0; simp [B] at h0
    · have h1 := congrFun hcol 1; simp [B] at h1
    · have h2 := congrFun hcol 2; simp [B] at h2
  have hdet : B.det = 0 := by
    rw [Matrix.det_fin_three]; simp [B]
  have hrk : B.rank = 2 := by
    let c₀ : Fin 2 ↪o Fin 3 :=
      ⟨⟨![0, 2], fun {a b} h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩,
       fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩
    let r₀ : Fin 2 ↪o Fin 3 :=
      ⟨⟨![1, 2], fun {a b} h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩,
       fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩
    have hge : 2 ≤ B.rank :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.2
        ⟨r₀.toEmbedding, c₀.toEmbedding, by
          rw [Matrix.det_fin_two]; change ¬ (B 1 0 * B 2 2 - B 1 2 * B 2 0 = 0)
          simp [B]⟩
    have hle : B.rank ≤ 2 := by
      have hcol1 : B.col 1 = B.col 0 + B.col 2 := by
        ext r; fin_cases r <;> simp [B] <;> norm_num
      have hcols : ∀ j : Fin 3,
          B.col j ∈ Submodule.span ℝ ({B.col 0, B.col 2} : Set (Fin 3 → ℝ)) := by
        intro j; fin_cases j
        · exact Submodule.subset_span (by simp)
        · exact hcol1 ▸ Submodule.add_mem _ (Submodule.subset_span (by simp))
            (Submodule.subset_span (by simp))
        · exact Submodule.subset_span (by simp)
      have hrange : LinearMap.range B.mulVecLin ≤
          Submodule.span ℝ ({B.col 0, B.col 2} : Set (Fin 3 → ℝ)) := by
        rintro _ ⟨v, rfl⟩
        have hmv : B.mulVecLin v = v 0 • B.col 0 + v 1 • B.col 1 + v 2 • B.col 2 := by
          ext r
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
            Pi.add_apply, Pi.smul_apply, Matrix.col_apply, smul_eq_mul]
          ring
        rw [hmv]
        exact Submodule.add_mem _
          (Submodule.add_mem _ (Submodule.smul_mem _ _ (hcols 0))
            (Submodule.smul_mem _ _ (hcols 1)))
          (Submodule.smul_mem _ _ (hcols 2))
      calc B.rank = Module.finrank ℝ (LinearMap.range B.mulVecLin) := rfl
        _ ≤ Module.finrank ℝ (Submodule.span ℝ ({B.col 0, B.col 2} : Set (Fin 3 → ℝ))) :=
            Submodule.finrank_mono hrange
        _ ≤ ({B.col 0, B.col 2} : Set (Fin 3 → ℝ)).toFinset.card :=
            finrank_span_le_card _
        _ ≤ 2 := by
            rw [Set.toFinset_insert, Set.toFinset_singleton]
            exact (Finset.card_insert_le _ _).trans (by simp)
    omega
  have hodd : HasNonnegOddMinors B := by
    rw [hasNonnegOddMinors_fin3_iff]
    refine ⟨hB, (hasNonnegThreeMinors_fin3_iff _).2 fun c ↦ ?_⟩
    rw [orderEmb_fin3_eq_id c, Matrix.submatrix_id_id, hdet]
  exact ⟨hB, hnz, hrk, hodd, figure1Network_isBoundaryMeasurementMatrix⟩

/-- **Joint non-vacuity witness for rank `2` (`Theorem 1.1(i)`)**: The `2 × 3` matrix
`!![1, 1, 0; 0, 1, 1]` simultaneously satisfies every hypothesis of `Thm_main_part1_iff`
and `Thm_main_2xn` (`IsNonnegMatrix`, no zero columns, `rank = 2`, `cvar = 2`,
`IsPosConstructibleFrom _ I₂`, and `IsBoundaryMeasurementMatrix`). -/
theorem nonvacuity_rank2_network :
    let M : Matrix (Fin 2) (Fin 3) ℝ := !![1, 1, 0; 0, 1, 1]
    IsNonnegMatrix M ∧
    (∀ j : Fin 3, M.col j ≠ 0) ∧
    M.rank = 2 ∧
    cvar M = 2 ∧
    IsPosConstructibleFrom M (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    IsBoundaryMeasurementMatrix M := by
  intro M
  have hM : IsNonnegMatrix M := by
    intro r j; fin_cases r <;> fin_cases j <;> simp [M]
  have hnz : ∀ j : Fin 3, M.col j ≠ 0 := by
    intro j hcol
    fin_cases j
    · have h0 := congrFun hcol 0; simp [M] at h0
    · have h0 := congrFun hcol 0; simp [M] at h0
    · have h1 := congrFun hcol 1; simp [M] at h1
  have hrk : M.rank = 2 := by
    have hle : M.rank ≤ 2 := by simpa using M.rank_le_card_height
    let c₀ : Fin 2 ↪o Fin 3 :=
      ⟨⟨![0, 2], fun {a b} h ↦ by fin_cases a <;> fin_cases b <;> simp_all⟩,
       fun {a b} ↦ by fin_cases a <;> fin_cases b <;> decide⟩
    have hge : 2 ≤ M.rank :=
      Matrix.le_rank_iff_exists_det_submatrix_ne_zero.2
        ⟨(RelEmbedding.refl (· ≤ ·) : Fin 2 ↪o Fin 2).toEmbedding, c₀.toEmbedding, by
          rw [Matrix.det_fin_two]; change ¬ (M 0 0 * M 1 2 - M 0 2 * M 1 0 = 0)
          dsimp [M]; norm_num⟩
    omega
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let A₁ := colDouble I₂ 1
  let A₂ := colDouble A₁ 0
  let A₃ := colJoin A₂ 1
  have hA₃ : A₃ = M := by
    ext r j; fin_cases r <;> fin_cases j <;>
      simp [A₃, A₂, A₁, I₂, M, colJoin_apply, colDouble_apply, Matrix.one_apply]
  have hpos_cons : IsPosConstructibleFrom M I₂ := by
    rw [← hA₃]
    exact (PosColOpStep.join A₂ 1).toIsPosConstructibleFrom.trans
      ((PosColOpStep.double A₁ 0).toIsPosConstructibleFrom.trans
        (PosColOpStep.double I₂ 1).toIsPosConstructibleFrom)
  have hcvar : cvar M = 2 := (Thm_main_2xn M hM hnz hrk).2 hpos_cons.toIsConstructibleFrom
  exact ⟨hM, hnz, hrk, hcvar, hpos_cons,
    isBoundaryMeasurementMatrix_of_isPosConstructibleFrom_one hpos_cons⟩

end BoundaryClassification

end Papers.arxiv_2503_19275

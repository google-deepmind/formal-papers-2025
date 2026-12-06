module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Machado Pacheco, Pedro Marcolin
   Antunes, Eduardo Camponogara, Laio Oriel Seman, Vinícius Ramos Rosa, Bruno Ferreira Vieira,
   Cesar Longhi, "A relax-fix-and-exclude algorithm for an MINLP problem with multilinear
   interpolations", arXiv:2502.21249 (v2), https://arxiv.org/abs/2502.21249, DOI:
   https://doi.org/10.1007/s10898-026-01603-y. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_21249.Defs

import Mathlib.Topology.Order.Compact

/-!
# Subproblem Fixing, Exclusion Cuts, and Compactness (`arXiv:2502.21249v2`, Sections 3.2–3.3)

Formalizes the fixing, finite-cover, exclusion-cut, and compactness foundations of the
Relax-Fix-and-Exclude (RFE) framework for `MINLP` problems with multilinear interpolations:
binary `SOS2` selector reformulation (`erealExtMilpOpt = erealMilpOpt`), consecutive-breakpoint
hyperrectangle localization and ceiling rounding `ceilVec`, exact finite subproblem covers,
zero-gap optimality certificates, strict and binary-selector no-good cuts, and Weierstrass global
minimum attainment under `IsClosed P.X` and standard Lean axioms.

## Main declarations

- **Binary `SOS2` & fixing**: `MultilinearMINLP.MilpFeasible.extMilpFeasible_ceilVec`,
  `MultilinearMINLP.ExtMilpFeasible.milpFeasible`,
  `MultilinearMINLP.milpFeasible_iff_exists_extMilpFeasible`,
  `MultilinearMINLP.erealExtMilpOpt_eq_erealMilpOpt`,
  `MultilinearMINLP.exists_cell_interval_of_isSOS2Selector`,
  `MultilinearMINLP.exists_hyperrectangle_of_isSOS2Selector`,
  `MultilinearMINLP.mem_minlpFeasibleSet_iff_mem_fixedMinlpSet_ceilVec`,
  `MultilinearMINLP.mem_milpFeasibleSet_iff_mem_fixedMilpSet_ceilVec`.
- **Covers & exclusion cuts**: `MultilinearMINLP.iUnion_fixedMinlpSet_eq`,
  `MultilinearMINLP.iUnion_fixedMilpSet_eq`, `MultilinearMINLP.iUnion_fixedExtMilpSet_eq`,
  `noGoodCutExpr_nonneg`, `noGoodCutExpr_self_eq_zero`, `ne_of_one_le_noGoodCutExpr`,
  `MultilinearMINLP.isMinOn_minlpFeasibleSet_of_le_milp`,
  `MultilinearMINLP.zero_gap_optimality_certificate`,
  `MultilinearMINLP.diff_fixedMinlpSet_subset_proj_diff_fixedMilpSet`,
  `MultilinearMINLP.noGoodCutExpr_pos_iff_not_mem_fixedMilpSet`,
  `MultilinearMINLP.one_le_noGoodCutExpr_ceilVec_of_not_mem_fixedMinlpSet`,
  `MultilinearMINLP.mem_excludedExtMilpSet_of_not_mem_fixedMinlpSet`,
  `MultilinearMINLP.noGoodCutExpr_ceilVec_eq_zero_of_interior`.
- **Compactness & attainment**: `MultilinearMINLP.isCompact_minlpFeasibleSet`,
  `MultilinearMINLP.isCompact_fixedMinlpSet`, `MultilinearMINLP.isCompact_milpFeasibleSet`,
  `MultilinearMINLP.isCompact_fixedMilpSet`, `MultilinearMINLP.isCompact_excludedExtMilpSet`,
  `MultilinearMINLP.exists_isMinOn_fixedMinlpSet`,
  `MultilinearMINLP.exists_isMinOn_excludedExtMilpSet`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.21249v2`):
- Section 3.2: binary `SOS2` formulation Eq. (19), fixed `NLP` subproblem Eq. (20),
  consecutive-breakpoint cell localization, and ceiling rounding Eq. (21).
- Section 3.3: zero-gap optimality certificate, complement inclusions, strict combinatorial cut
  Eq. (24), binary-selector no-good cut Eq. (25), and exact finite subproblem covers Eq. (26).

## Formalization Notes

None in this module; see `README.md#formalization-notes` for the interior-breakpoint cut
parameterization analysis in Algorithm 1.
-/

public section

namespace Papers.arxiv_2502_21249

open Optimization Optimization.MultilinearInterp

/-! ### 1. Combinatorial properties of `noGoodCutExpr` -/

private lemma one_sub_binary_mul_nonneg {z₀ x : ℝ} (hz₀ : IsBinary z₀) (hx : 0 ≤ x) :
    0 ≤ (1 - z₀) * x := mul_nonneg (sub_nonneg.mpr hz₀.le_one) hx

private lemma one_sub_binary_mul_eq_zero_iff {z₀ x : ℝ} (hz₀ : IsBinary z₀) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) : (1 - z₀) * x = 0 ↔ x ≤ z₀ := by
  rw [isBinary_iff] at hz₀
  rcases hz₀ with rfl | rfl
  · exact ⟨fun h ↦ by linarith, fun h ↦ by simp [le_antisymm h hx0]⟩
  · simp [hx1]

private lemma binary_symmDiff_nonneg {b₀ b : ℝ} (hb₀ : IsBinary b₀) (hb : IsBinary b) :
    0 ≤ b₀ * (1 - b) + (1 - b₀) * b :=
  add_nonneg (mul_nonneg hb₀.nonneg (sub_nonneg.mpr hb.le_one))
    (mul_nonneg (sub_nonneg.mpr hb₀.le_one) hb.nonneg)

private lemma binary_symmDiff_eq_zero_iff {b₀ b : ℝ} (hb₀ : IsBinary b₀) (hb : IsBinary b) :
    b₀ * (1 - b) + (1 - b₀) * b = 0 ↔ b = b₀ := by
  rw [isBinary_iff] at hb₀ hb; rcases hb₀ with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

private lemma one_le_one_sub_binary_mul_of_not_le {z₀ z : ℝ} (hz₀ : IsBinary z₀)
    (hz : IsBinary z) (hnot : ¬ z ≤ z₀) : 1 ≤ (1 - z₀) * z := by
  rw [isBinary_iff] at hz₀ hz
  rcases hz₀ with rfl | rfl <;> rcases hz with rfl | rfl <;> simp at hnot ⊢

private lemma one_le_binary_symmDiff_of_ne {b₀ b : ℝ} (hb₀ : IsBinary b₀) (hb : IsBinary b)
    (hne : b ≠ b₀) : 1 ≤ b₀ * (1 - b) + (1 - b₀) * b := by
  rw [isBinary_iff] at hb₀ hb
  rcases hb₀ with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hne ⊢

/-- Nonnegativity of `noGoodCutExpr` whenever `ζ₀`, `y₀`, and `y` are binary and `ξ ≥ 0`. -/
theorem noGoodCutExpr_nonneg {n p : ℕ} {dims : Fin n → ℕ}
    {ζ₀ ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y₀ y : Fin p → ℝ}
    (hζ₀ : ∀ j : Fin n, IsBinaryVec (ζ₀ j)) (hy₀ : IsBinaryVec y₀)
    (hξ : ∀ (j : Fin n) (i : Fin (dims j + 1)), 0 ≤ ξ j i) (hy : IsBinaryVec y) :
    0 ≤ noGoodCutExpr ζ₀ y₀ ξ y := by
  rw [noGoodCutExpr_apply]
  exact add_nonneg
    (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
      one_sub_binary_mul_nonneg (hζ₀ j i) (hξ j i))
    (Finset.sum_nonneg fun l _ ↦ binary_symmDiff_nonneg (hy₀ l) (hy l))

/-- Self-evaluation of `noGoodCutExpr` at binary `(ζ₀, y₀)` vanishes identically. -/
theorem noGoodCutExpr_self_eq_zero {n p : ℕ} {dims : Fin n → ℕ}
    {ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y₀ : Fin p → ℝ}
    (hζ₀ : ∀ j : Fin n, IsBinaryVec (ζ₀ j)) (hy₀ : IsBinaryVec y₀) :
    noGoodCutExpr ζ₀ y₀ ζ₀ y₀ = 0 := by
  rw [noGoodCutExpr_apply]
  have h1 : (∑ j : Fin n, ∑ i : Fin (dims j + 1), (1 - ζ₀ j i) * ζ₀ j i) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ by
      have hmul := (hζ₀ j i).mul_self; linarith
  have h2 : (∑ l : Fin p, (y₀ l * (1 - y₀ l) + (1 - y₀ l) * y₀ l)) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ (binary_symmDiff_eq_zero_iff (hy₀ l) (hy₀ l)).mpr rfl
  linarith

/-- Any `(ζ, y)` satisfying `1 ≤ noGoodCutExpr ζ₀ y₀ ζ y` is distinct from `(ζ₀, y₀)`. -/
theorem ne_of_one_le_noGoodCutExpr {n p : ℕ} {dims : Fin n → ℕ}
    {ζ₀ ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y₀ y : Fin p → ℝ}
    (hζ₀ : ∀ j : Fin n, IsBinaryVec (ζ₀ j)) (hy₀ : IsBinaryVec y₀)
    (hcut : 1 ≤ noGoodCutExpr ζ₀ y₀ ζ y) : (ζ, y) ≠ (ζ₀, y₀) := by
  rintro heq; injection heq with hζeq hyeq; subst hζeq hyeq
  linarith [noGoodCutExpr_self_eq_zero hζ₀ hy₀]

private lemma noGoodCutExpr_eq_zero_iff_le_and_eq {n p : ℕ} {dims : Fin n → ℕ}
    {ζ₀ ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y₀ y : Fin p → ℝ}
    (hζ₀ : ∀ j : Fin n, IsBinaryVec (ζ₀ j)) (hy₀ : IsBinaryVec y₀)
    (hξ : ∀ j : Fin n, IsUnitIntervalVec (ξ j)) (hy : IsBinaryVec y) :
    noGoodCutExpr ζ₀ y₀ ξ y = 0 ↔ (∀ j : Fin n, ξ j ≤ ζ₀ j) ∧ y = y₀ := by
  rw [noGoodCutExpr_apply, add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
      one_sub_binary_mul_nonneg (hζ₀ j i) (hξ j i).1)
    (Finset.sum_nonneg fun l _ ↦ binary_symmDiff_nonneg (hy₀ l) (hy l))]
  have h1 : (∑ j : Fin n, ∑ i : Fin (dims j + 1), (1 - ζ₀ j i) * ξ j i = 0) ↔
      ∀ j : Fin n, ξ j ≤ ζ₀ j := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
      one_sub_binary_mul_nonneg (hζ₀ j i) (hξ j i).1]
    refine ⟨fun hall j i ↦ ?_, fun hle j _ ↦ Finset.sum_eq_zero fun i _ ↦
      (one_sub_binary_mul_eq_zero_iff (hζ₀ j i) (hξ j i).1 (hξ j i).2).mpr (hle j i)⟩
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
      one_sub_binary_mul_nonneg (hζ₀ j i') (hξ j i').1).mp (hall j (Finset.mem_univ j))
      i (Finset.mem_univ i)
    exact (one_sub_binary_mul_eq_zero_iff (hζ₀ j i) (hξ j i).1 (hξ j i).2).mp hij
  have h2 : (∑ l : Fin p, (y₀ l * (1 - y l) + (1 - y₀ l) * y l) = 0) ↔ y = y₀ := by
    rw [Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦ binary_symmDiff_nonneg (hy₀ l) (hy l)]
    refine ⟨fun hall ↦ funext fun l ↦ (binary_symmDiff_eq_zero_iff (hy₀ l) (hy l)).mp
      (hall l (Finset.mem_univ l)), ?_⟩
    rintro rfl l _; exact (binary_symmDiff_eq_zero_iff (hy₀ l) (hy₀ l)).mpr rfl
  rw [h1, h2]

private lemma one_le_noGoodCutExpr_of_binary_not_le_and_eq {n p : ℕ} {dims : Fin n → ℕ}
    {ζ₀ ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y₀ y : Fin p → ℝ}
    (hζ₀ : ∀ j : Fin n, IsBinaryVec (ζ₀ j)) (hy₀ : IsBinaryVec y₀)
    (hζ : ∀ j : Fin n, IsBinaryVec (ζ j)) (hy : IsBinaryVec y)
    (hnot : ¬ ((∀ j : Fin n, ζ j ≤ ζ₀ j) ∧ y = y₀)) :
    1 ≤ noGoodCutExpr ζ₀ y₀ ζ y := by
  rw [noGoodCutExpr_apply]
  have hs1 : 0 ≤ ∑ j : Fin n, ∑ i : Fin (dims j + 1), (1 - ζ₀ j i) * ζ j i :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun i _ ↦
      one_sub_binary_mul_nonneg (hζ₀ j i) (hζ j i).nonneg
  have hs2 : 0 ≤ ∑ l : Fin p, (y₀ l * (1 - y l) + (1 - y₀ l) * y l) :=
    Finset.sum_nonneg fun l _ ↦ binary_symmDiff_nonneg (hy₀ l) (hy l)
  by_cases hle : ∀ j : Fin n, ζ j ≤ ζ₀ j
  · have hyne : y ≠ y₀ := fun hyeq ↦ hnot ⟨hle, hyeq⟩
    have hex : ∃ l : Fin p, y l ≠ y₀ l := by
      by_contra hall; push Not at hall; exact hyne (funext hall)
    rcases hex with ⟨l₀, hl₀⟩
    linarith [one_le_binary_symmDiff_of_ne (hy₀ l₀) (hy l₀) hl₀,
      Finset.single_le_sum (fun l _ ↦ binary_symmDiff_nonneg (hy₀ l) (hy l)) (Finset.mem_univ l₀)]
  · push Not at hle; rcases hle with ⟨j₀, hj₀⟩
    have hex : ∃ i₀ : Fin (dims j₀ + 1), ¬ ζ j₀ i₀ ≤ ζ₀ j₀ i₀ := by
      by_contra hall; push Not at hall; exact hj₀ hall
    rcases hex with ⟨i₀, hi₀⟩
    have hle_in := Finset.single_le_sum
      (fun i _ ↦ one_sub_binary_mul_nonneg (hζ₀ j₀ i) (hζ j₀ i).nonneg) (Finset.mem_univ i₀)
    have hle_out := Finset.single_le_sum
      (f := fun j ↦ ∑ i : Fin (dims j + 1), (1 - ζ₀ j i) * ζ j i)
      (fun j _ ↦ Finset.sum_nonneg fun i _ ↦
        one_sub_binary_mul_nonneg (hζ₀ j i) (hζ j i).nonneg) (Finset.mem_univ j₀)
    linarith [one_le_one_sub_binary_mul_of_not_le (hζ₀ j₀ i₀) (hζ j₀ i₀) hi₀]

namespace MultilinearMINLP

/-! ### 2. Binary `SOS2` reformulation (Eq. (19)) -/

section BinarySOS2

variable {n m p : ℕ} {dims : Fin n → ℕ} {P : MultilinearMINLP n dims m p}

/-- Any `MILP`-feasible `(ξ, lam, y)` lifts to `ExtMilpFeasible` via `fun j ↦ ceilVec (ξ j)`. -/
theorem MilpFeasible.extMilpFeasible_ceilVec {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ}
    {lam : MultiIdx dims → ℝ} {y : Fin p → ℝ} (h : P.MilpFeasible ξ lam y) :
    P.ExtMilpFeasible ξ lam (fun j ↦ ceilVec (ξ j)) y := by
  have hunit : ∀ j : Fin n, IsUnitIntervalVec (ξ j) := h.isUnitIntervalVec_xi
  rw [P.milpFeasible_iff] at h; rw [P.extMilpFeasible_iff]
  exact ⟨fun j ↦ (h.1 j).1, isSOS2Selector_ceilVec hunit fun j ↦ (h.1 j).2,
    fun j ↦ le_ceilVec (ξ j), h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Projecting away the selector `ζ` from `ExtMilpFeasible` yields `MilpFeasible`. -/
theorem ExtMilpFeasible.milpFeasible {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ}
    {lam : MultiIdx dims → ℝ} {ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y : Fin p → ℝ}
    (h : P.ExtMilpFeasible ξ lam ζ y) : P.MilpFeasible ξ lam y := by
  rw [P.extMilpFeasible_iff] at h; rw [P.milpFeasible_iff]
  have hsos : ∀ j : Fin n, IsSOS2 (ξ j) := fun j ↦ by
    have hnonneg := h.2.2.2.2.1.nonneg_xi_of_nonneg_lam (fun k ↦ (h.2.2.2.1 k).1) j
    exact ((isSOS2_iff_exists_binary_ge hnonneg).mpr
      ⟨ζ j, h.2.1.isBinaryVec j, h.2.1.isSOS2 j, h.2.2.1 j⟩).2
  exact ⟨fun j ↦ ⟨h.1 j, hsos j⟩, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
    h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- Equivalence between `MilpFeasible` and existence of a selector `ζ` for `ExtMilpFeasible`. -/
theorem milpFeasible_iff_exists_extMilpFeasible {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ}
    {lam : MultiIdx dims → ℝ} {y : Fin p → ℝ} :
    P.MilpFeasible ξ lam y ↔ ∃ ζ, P.ExtMilpFeasible ξ lam ζ y :=
  ⟨fun h ↦ ⟨fun j ↦ ceilVec (ξ j), h.extMilpFeasible_ceilVec⟩, fun ⟨_, h⟩ ↦ h.milpFeasible⟩

/-- Equality of extended-real optimal values `P.erealExtMilpOpt = P.erealMilpOpt`. -/
theorem erealExtMilpOpt_eq_erealMilpOpt (P : MultilinearMINLP n dims m p) :
    P.erealExtMilpOpt = P.erealMilpOpt := by
  rw [P.erealExtMilpOpt_def, P.erealMilpOpt_def]
  exact le_antisymm
    (erealInf_le_erealInf_of_map (fun q ↦ (q.1, q.2.1, (fun j ↦ ceilVec (q.1 j)), q.2.2))
      (fun _ hq ↦ P.mem_extMilpFeasibleSet_iff.mpr
        (P.mem_milpFeasibleSet_iff.mp hq).extMilpFeasible_ceilVec) (fun _ _ ↦ rfl))
    (erealInf_le_erealInf_of_map (fun q ↦ (q.1, q.2.1, q.2.2.2))
      (fun _ hq ↦ P.mem_milpFeasibleSet_iff.mpr (P.mem_extMilpFeasibleSet_iff.mp hq).milpFeasible)
      (fun _ _ ↦ rfl))

end BinarySOS2

/-! ### 3. Subproblem fixing, hyperrectangle cell localization, and rounding -/

section FixingAndRounding

variable {n m p : ℕ} {dims : Fin n → ℕ} {P : MultilinearMINLP n dims m p}

/-- Inclusion `P.fixedMinlpSet ζ₀ y₀ ⊆ P.minlpFeasibleSet`. -/
theorem fixedMinlpSet_subset (P : MultilinearMINLP n dims m p)
    (ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y₀ : Fin p → ℝ) :
    P.fixedMinlpSet ζ₀ y₀ ⊆ P.minlpFeasibleSet :=
  fun _ hq ↦ P.mem_minlpFeasibleSet_iff.mpr (P.mem_fixedMinlpSet_iff.mp hq).1

/-- Inclusion `P.fixedMilpSet ζ₀ y₀ ⊆ P.milpFeasibleSet`. -/
theorem fixedMilpSet_subset (P : MultilinearMINLP n dims m p)
    (ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y₀ : Fin p → ℝ) :
    P.fixedMilpSet ζ₀ y₀ ⊆ P.milpFeasibleSet :=
  fun _ hq ↦ P.mem_milpFeasibleSet_iff.mpr (P.mem_fixedMilpSet_iff.mp hq).1

/-- Inclusion `P.fixedExtMilpSet ζ₀ y₀ ⊆ P.extMilpFeasibleSet`. -/
theorem fixedExtMilpSet_subset (P : MultilinearMINLP n dims m p)
    (ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y₀ : Fin p → ℝ) :
    P.fixedExtMilpSet ζ₀ y₀ ⊆ P.extMilpFeasibleSet :=
  fun _ hq ↦ P.mem_extMilpFeasibleSet_iff.mpr (P.mem_fixedExtMilpSet_iff.mp hq).1

/-- Equivalence of `fixedMilpSet ζ₀ y₀` and `fixedExtMilpSet ζ₀ y₀` under `IsSOS2Selector ζ₀`. -/
theorem mem_fixedMilpSet_iff_mem_fixedExtMilpSet
    {ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} (hζ₀ : IsSOS2Selector ζ₀) {y₀ : Fin p → ℝ}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam : MultiIdx dims → ℝ} {y : Fin p → ℝ} :
    (ξ, lam, y) ∈ P.fixedMilpSet ζ₀ y₀ ↔ (ξ, lam, ζ₀, y) ∈ P.fixedExtMilpSet ζ₀ y₀ := by
  rw [P.mem_fixedMilpSet_iff, P.mem_fixedExtMilpSet_iff]
  refine ⟨?_, fun ⟨hext, _, hy⟩ ↦ ⟨hext.milpFeasible, hy, (P.extMilpFeasible_iff.mp hext).2.2.1⟩⟩
  rintro ⟨hmilp, rfl, hle⟩; rw [P.milpFeasible_iff] at hmilp
  exact ⟨P.extMilpFeasible_iff.mpr ⟨fun j ↦ (hmilp.1 j).1, hζ₀, hle, hmilp.2.1,
    hmilp.2.2.1, hmilp.2.2.2.1, hmilp.2.2.2.2.1, hmilp.2.2.2.2.2⟩, rfl, rfl⟩

private lemma coordOfWeights_mem_interval_of_le_pair (P : MultilinearMINLP n dims m p)
    {ζ₀ ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {j : Fin n} {k : Fin (dims j)}
    (hbin : IsBinaryVec (ζ₀ j))
    (hpair : ∀ i : Fin (dims j + 1), ζ₀ j i = 1 → (i : ℕ) = (k : ℕ) ∨ (i : ℕ) = (k : ℕ) + 1)
    (hnonneg : ∀ i : Fin (dims j + 1), 0 ≤ ξ j i)
    (hsum : ∑ i : Fin (dims j + 1), ξ j i = 1) (hle : ξ j ≤ ζ₀ j) :
    P.coordOfWeights ξ j ∈
      Set.Icc ((P.grid.axis j).point k.castSucc) ((P.grid.axis j).point k.succ) := by
  have hsupp : ∀ i : Fin (dims j + 1), ξ j i ≠ 0 →
      (i : ℕ) = (k : ℕ) ∨ (i : ℕ) = (k : ℕ) + 1 := fun i hne ↦ by
    have hpos : 0 < ζ₀ j i := lt_of_lt_of_le (lt_of_le_of_ne (hnonneg i) hne.symm) (hle i)
    exact hpair i ((hbin i).eq_one_of_ne_zero (ne_of_gt hpos))
  rw [P.coordOfWeights_apply]
  refine ⟨?_, ?_⟩
  · calc
      (P.grid.axis j).point k.castSucc
          = ∑ i : Fin (dims j + 1), ξ j i * (P.grid.axis j).point k.castSucc := by
        rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ i : Fin (dims j + 1), ξ j i * (P.grid.axis j).point i :=
        Finset.sum_le_sum fun i _ ↦ by
          by_cases hxi : ξ j i = 0
          · simp [hxi]
          · have hle_idx : k.castSucc ≤ i := by
              rw [Fin.le_def, Fin.val_castSucc]; rcases hsupp i hxi with h0 | h1 <;> omega
            exact mul_le_mul_of_nonneg_left ((P.grid.axis j).point_mono hle_idx) (hnonneg i)
  · calc
      ∑ i : Fin (dims j + 1), ξ j i * (P.grid.axis j).point i
          ≤ ∑ i : Fin (dims j + 1), ξ j i * (P.grid.axis j).point k.succ :=
        Finset.sum_le_sum fun i _ ↦ by
          by_cases hxi : ξ j i = 0
          · simp [hxi]
          · have hle_idx : i ≤ k.succ := by
              rw [Fin.le_def, Fin.val_succ]; rcases hsupp i hxi with h0 | h1 <;> omega
            exact mul_le_mul_of_nonneg_left ((P.grid.axis j).point_mono hle_idx) (hnonneg i)
      _ = (P.grid.axis j).point k.succ := by rw [← Finset.sum_mul, hsum, one_mul]

/-- **Uniform axis-cell localization**: for `IsSOS2Selector ζ₀` and axis `j` with `0 < dims j`,
there exists a single consecutive breakpoint interval determined solely by `ζ₀ j` containing
`P.coordOfWeights ξ j` across both `P.fixedMinlpSet ζ₀ y₀` and `P.fixedMilpSet ζ₀ y₀`. -/
theorem exists_cell_interval_of_isSOS2Selector (P : MultilinearMINLP n dims m p)
    {ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} (hζ₀ : IsSOS2Selector ζ₀) (j : Fin n)
    (hd : 0 < dims j) :
    ∃ k : Fin (dims j),
      (∀ (y₀ : Fin p → ℝ) (q : (∀ j' : Fin n, Fin (dims j' + 1) → ℝ) × (Fin p → ℝ)),
        q ∈ P.fixedMinlpSet ζ₀ y₀ → P.coordOfWeights q.1 j ∈
          Set.Icc ((P.grid.axis j).point k.castSucc) ((P.grid.axis j).point k.succ)) ∧
      (∀ (y₀ : Fin p → ℝ)
        (q : (∀ j' : Fin n, Fin (dims j' + 1) → ℝ) × (MultiIdx dims → ℝ) × (Fin p → ℝ)),
        q ∈ P.fixedMilpSet ζ₀ y₀ → P.coordOfWeights q.1 j ∈
          Set.Icc ((P.grid.axis j).point k.castSucc) ((P.grid.axis j).point k.succ)) := by
  rcases hζ₀.exists_pair_succ j hd with ⟨k, hk⟩
  refine ⟨k, fun y₀ q hq ↦ ?_, fun y₀ q hq ↦ ?_⟩
  · rw [P.mem_fixedMinlpSet_iff, P.minlpFeasible_iff] at hq
    exact P.coordOfWeights_mem_interval_of_le_pair (hζ₀.isBinaryVec j) hk
      (hq.1.1 j).1 (hq.1.1 j).2.1 (hq.2.2 j)
  · rw [P.mem_fixedMilpSet_iff] at hq
    exact P.coordOfWeights_mem_interval_of_le_pair (hζ₀.isBinaryVec j) hk
      (hq.1.xi_nonneg j) ((P.milpFeasible_iff.mp hq.1).1 j).1 (hq.2.2 j)

/-- **Uniform hyperrectangle cell localization**: when `∀ j, 0 < dims j`, `IsSOS2Selector ζ₀`
restricts `P.coordOfWeights` across `P.fixedMinlpSet ζ₀ y₀` and `P.fixedMilpSet ζ₀ y₀` to a
single grid hyperrectangle of consecutive breakpoints. -/
theorem exists_hyperrectangle_of_isSOS2Selector (P : MultilinearMINLP n dims m p)
    {ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} (hζ₀ : IsSOS2Selector ζ₀)
    (hdims : ∀ j : Fin n, 0 < dims j) :
    ∃ k : ∀ j : Fin n, Fin (dims j),
      (∀ (y₀ : Fin p → ℝ) (q : (∀ j' : Fin n, Fin (dims j' + 1) → ℝ) × (Fin p → ℝ)),
        q ∈ P.fixedMinlpSet ζ₀ y₀ → ∀ j : Fin n, P.coordOfWeights q.1 j ∈
          Set.Icc ((P.grid.axis j).point (k j).castSucc) ((P.grid.axis j).point (k j).succ)) ∧
      (∀ (y₀ : Fin p → ℝ)
        (q : (∀ j' : Fin n, Fin (dims j' + 1) → ℝ) × (MultiIdx dims → ℝ) × (Fin p → ℝ)),
        q ∈ P.fixedMilpSet ζ₀ y₀ → ∀ j : Fin n, P.coordOfWeights q.1 j ∈
          Set.Icc ((P.grid.axis j).point (k j).castSucc) ((P.grid.axis j).point (k j).succ)) := by
  choose k hkMinlp hkMilp using fun j ↦ P.exists_cell_interval_of_isSOS2Selector hζ₀ j (hdims j)
  exact ⟨k, fun y₀ q hq j ↦ hkMinlp j y₀ q hq, fun y₀ q hq j ↦ hkMilp j y₀ q hq⟩

/-- Ceiling rounding Eq. (21): `(ξ, y) ∈ P.minlpFeasibleSet` belongs to
`P.fixedMinlpSet (fun j ↦ ceilVec (ξ j)) y`. -/
theorem mem_fixedMinlpSet_ceilVec {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y : Fin p → ℝ}
    (h : (ξ, y) ∈ P.minlpFeasibleSet) : (ξ, y) ∈ P.fixedMinlpSet (fun j ↦ ceilVec (ξ j)) y :=
  P.mem_fixedMinlpSet_iff.mpr ⟨P.mem_minlpFeasibleSet_iff.mp h, rfl, fun j ↦ le_ceilVec (ξ j)⟩

/-- Exact equivalence `(ξ, y) ∈ P.minlpFeasibleSet ↔ (ξ, y) ∈ P.fixedMinlpSet (ceilVec ∘ ξ) y`. -/
theorem mem_minlpFeasibleSet_iff_mem_fixedMinlpSet_ceilVec
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y : Fin p → ℝ} :
    (ξ, y) ∈ P.minlpFeasibleSet ↔ (ξ, y) ∈ P.fixedMinlpSet (fun j ↦ ceilVec (ξ j)) y :=
  ⟨mem_fixedMinlpSet_ceilVec, fun h ↦ P.fixedMinlpSet_subset _ _ h⟩

/-- Every `(ξ, lam, y) ∈ P.milpFeasibleSet` belongs to `P.fixedMilpSet (ceilVec ∘ ξ) y`. -/
theorem mem_fixedMilpSet_ceilVec {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ}
    {lam : MultiIdx dims → ℝ} {y : Fin p → ℝ} (h : (ξ, lam, y) ∈ P.milpFeasibleSet) :
    (ξ, lam, y) ∈ P.fixedMilpSet (fun j ↦ ceilVec (ξ j)) y :=
  P.mem_fixedMilpSet_iff.mpr ⟨P.mem_milpFeasibleSet_iff.mp h, rfl, fun j ↦ le_ceilVec (ξ j)⟩

/-- Exact equivalence for rounded `MILP` subproblem self-membership. -/
theorem mem_milpFeasibleSet_iff_mem_fixedMilpSet_ceilVec
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam : MultiIdx dims → ℝ} {y : Fin p → ℝ} :
    (ξ, lam, y) ∈ P.milpFeasibleSet ↔
      (ξ, lam, y) ∈ P.fixedMilpSet (fun j ↦ ceilVec (ξ j)) y :=
  ⟨mem_fixedMilpSet_ceilVec, fun h ↦ P.fixedMilpSet_subset _ _ h⟩

end FixingAndRounding

/-! ### 4. Exact finite subproblem covers (Eq. (26)) -/

section FiniteCovers

variable {n m p : ℕ} {dims : Fin n → ℕ}

/-- Exact finite cover of `P.minlpFeasibleSet` by `P.fixedMinlpSet ζ y`. -/
theorem iUnion_fixedMinlpSet_eq (P : MultilinearMINLP n dims m p) :
    (⋃ (y : Fin p → ℝ) (_ : IsBinaryVec y)
      (ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (_ : IsSOS2Selector ζ),
      P.fixedMinlpSet ζ y) = P.minlpFeasibleSet := by
  refine Set.Subset.antisymm
    (Set.iUnion₂_subset fun y _ ↦ Set.iUnion₂_subset fun ζ _ ↦ P.fixedMinlpSet_subset ζ y) ?_
  rintro ⟨ξ, y⟩ hmem
  have hfeas : P.MinlpFeasible ξ y := P.mem_minlpFeasibleSet_iff.mp hmem
  have hunit := fun j ↦ (hfeas.isGridWeights j).isUnitIntervalVec
  have hsos := fun j ↦ ((P.minlpFeasible_iff.mp hfeas).1 j).2.2
  exact Set.mem_iUnion₂.mpr ⟨y, (P.minlpFeasible_iff.mp hfeas).2.2.1, Set.mem_iUnion₂.mpr
    ⟨fun j ↦ ceilVec (ξ j), isSOS2Selector_ceilVec hunit hsos, mem_fixedMinlpSet_ceilVec hmem⟩⟩

/-- Exact finite cover of `P.milpFeasibleSet` by `P.fixedMilpSet ζ y` (Eq. (26)). -/
theorem iUnion_fixedMilpSet_eq (P : MultilinearMINLP n dims m p) :
    (⋃ (y : Fin p → ℝ) (_ : IsBinaryVec y)
      (ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (_ : IsSOS2Selector ζ),
      P.fixedMilpSet ζ y) = P.milpFeasibleSet := by
  refine Set.Subset.antisymm
    (Set.iUnion₂_subset fun y _ ↦ Set.iUnion₂_subset fun ζ _ ↦ P.fixedMilpSet_subset ζ y) ?_
  rintro ⟨ξ, lam, y⟩ hmem
  have hfeas : P.MilpFeasible ξ lam y := P.mem_milpFeasibleSet_iff.mp hmem
  have hsos := fun j ↦ ((P.milpFeasible_iff.mp hfeas).1 j).2
  exact Set.mem_iUnion₂.mpr ⟨y, (P.milpFeasible_iff.mp hfeas).2.2.2.2.1, Set.mem_iUnion₂.mpr
    ⟨fun j ↦ ceilVec (ξ j), isSOS2Selector_ceilVec hfeas.isUnitIntervalVec_xi hsos,
      mem_fixedMilpSet_ceilVec hmem⟩⟩

/-- Exact finite cover of `P.extMilpFeasibleSet` by `P.fixedExtMilpSet ζ y`. -/
theorem iUnion_fixedExtMilpSet_eq (P : MultilinearMINLP n dims m p) :
    (⋃ (y : Fin p → ℝ) (_ : IsBinaryVec y)
      (ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (_ : IsSOS2Selector ζ),
      P.fixedExtMilpSet ζ y) = P.extMilpFeasibleSet := by
  refine Set.Subset.antisymm
    (Set.iUnion₂_subset fun y _ ↦ Set.iUnion₂_subset fun ζ _ ↦ P.fixedExtMilpSet_subset ζ y) ?_
  rintro ⟨ξ, lam, ζ, y⟩ hmem
  have hfeas : P.ExtMilpFeasible ξ lam ζ y := P.mem_extMilpFeasibleSet_iff.mp hmem
  exact Set.mem_iUnion₂.mpr ⟨y, (P.extMilpFeasible_iff.mp hfeas).2.2.2.2.2.2.1,
    Set.mem_iUnion₂.mpr ⟨ζ, (P.extMilpFeasible_iff.mp hfeas).2.1,
      P.mem_fixedExtMilpSet_iff.mpr ⟨hfeas, rfl, rfl⟩⟩⟩

end FiniteCovers

/-! ### 5. Optimality certificate, complement inclusion, and exclusion cuts -/

section ExclusionCuts

variable {n m p : ℕ} {dims : Fin n → ℕ} {P : MultilinearMINLP n dims m p}

private lemma minlpFeasible_prodWeights_milpFeasible
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y : Fin p → ℝ} (h : P.MinlpFeasible ξ y) :
    P.MilpFeasible ξ (prodWeights ξ) y := by
  have hunit := fun j ↦ (h.isGridWeights j).isUnitIntervalVec
  rw [P.minlpFeasible_iff] at h; rw [P.milpFeasible_iff]
  refine ⟨fun j ↦ (h.1 j).2, fun k ↦ ⟨prodWeights_nonneg (fun j i ↦ (h.1 j).1 i) k, ?_⟩,
    isMarginalConstraints_prodWeights fun j ↦ (h.1 j).2.1, h.2.1, h.2.2.1, h.2.2.2⟩
  rw [prodWeights_apply]
  exact Finset.prod_le_one₀ (fun j _ ↦ (hunit j (k j)).1) fun j _ ↦ (hunit j (k j)).2

/-- Global `MINLP` optimality of `(ξ_tilde, y_tilde) ∈ P.minlpFeasibleSet` whenever its objective
value is at most the `MILP` objective of a lower-bound minimizer on `P.milpFeasibleSet`. -/
theorem isMinOn_minlpFeasibleSet_of_le_milp
    {ξ_bar ξ_tilde : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam_bar : MultiIdx dims → ℝ}
    {y_bar y_tilde : Fin p → ℝ}
    (hMinBar : IsMinOn (fun q ↦ P.interpObj q.2.1 q.2.2) P.milpFeasibleSet
      (ξ_bar, lam_bar, y_bar))
    (hTilde : (ξ_tilde, y_tilde) ∈ P.minlpFeasibleSet)
    (hle : P.interpObj (prodWeights ξ_tilde) y_tilde ≤ P.interpObj lam_bar y_bar) :
    IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2) P.minlpFeasibleSet (ξ_tilde, y_tilde) ∧
      (P.interpObj (prodWeights ξ_tilde) y_tilde : EReal) = P.erealMinlpOpt := by
  have hMinTilde :
      IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2) P.minlpFeasibleSet
        (ξ_tilde, y_tilde) := by
    rintro ⟨ξ, y⟩ hmem
    have hmilp : (ξ, prodWeights ξ, y) ∈ P.milpFeasibleSet :=
      P.mem_milpFeasibleSet_iff.mpr
        (minlpFeasible_prodWeights_milpFeasible (P.mem_minlpFeasibleSet_iff.mp hmem))
    exact le_trans hle (hMinBar hmilp)
  exact ⟨hMinTilde, by rw [P.erealMinlpOpt_def, erealInf_eq_coe_of_isMinOn hTilde hMinTilde]⟩

/-- **Zero-gap optimality certificate**: if `(ξ_bar, lam_bar, y_bar) ∈ P.milpFeasibleSet`
minimizes the `MILP` relaxation and `(ξ_tilde, y_tilde) ∈ P.minlpFeasibleSet` satisfies
`P.interpObj (prodWeights ξ_tilde) y_tilde ≤ P.interpObj lam_bar y_bar`, then `(ξ_tilde, y_tilde)`
globally minimizes `MINLP` and `P.erealMinlpOpt = P.erealMilpOpt`. -/
theorem zero_gap_optimality_certificate
    {ξ_bar ξ_tilde : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam_bar : MultiIdx dims → ℝ}
    {y_bar y_tilde : Fin p → ℝ} (hBar : (ξ_bar, lam_bar, y_bar) ∈ P.milpFeasibleSet)
    (hMinBar : IsMinOn (fun q ↦ P.interpObj q.2.1 q.2.2) P.milpFeasibleSet
      (ξ_bar, lam_bar, y_bar))
    (hTilde : (ξ_tilde, y_tilde) ∈ P.minlpFeasibleSet)
    (hle : P.interpObj (prodWeights ξ_tilde) y_tilde ≤ P.interpObj lam_bar y_bar) :
    IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2) P.minlpFeasibleSet (ξ_tilde, y_tilde) ∧
      (P.interpObj (prodWeights ξ_tilde) y_tilde : EReal) = P.erealMinlpOpt ∧
      P.erealMinlpOpt = P.erealMilpOpt := by
  rcases isMinOn_minlpFeasibleSet_of_le_milp hMinBar hTilde hle with ⟨hMinTilde, hOptTilde⟩
  have hmilpTilde : (ξ_tilde, prodWeights ξ_tilde, y_tilde) ∈ P.milpFeasibleSet :=
    P.mem_milpFeasibleSet_iff.mpr
      (minlpFeasible_prodWeights_milpFeasible (P.mem_minlpFeasibleSet_iff.mp hTilde))
  have heqReal := le_antisymm hle (hMinBar hmilpTilde)
  refine ⟨hMinTilde, hOptTilde, ?_⟩
  rw [← hOptTilde, heqReal, P.erealMilpOpt_def, erealInf_eq_coe_of_isMinOn hBar hMinBar]

/-- Characterization of `fixedMinlpSet` via `MinlpFeasible` and lifted `fixedMilpSet`. -/
theorem mem_fixedMinlpSet_iff_minlpFeasible_and_mem_fixedMilpSet
    {ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y₀ : Fin p → ℝ}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y : Fin p → ℝ} :
    (ξ, y) ∈ P.fixedMinlpSet ζ₀ y₀ ↔
      P.MinlpFeasible ξ y ∧ (ξ, prodWeights ξ, y) ∈ P.fixedMilpSet ζ₀ y₀ := by
  rw [P.mem_fixedMinlpSet_iff, P.mem_fixedMilpSet_iff]
  exact ⟨fun ⟨hminlp, hy, hle⟩ ↦ ⟨hminlp, minlpFeasible_prodWeights_milpFeasible hminlp, hy, hle⟩,
    fun ⟨hminlp, _, hy, hle⟩ ↦ ⟨hminlp, hy, hle⟩⟩

/-- Projection inclusion $P(\bm{\zeta}_0, \bm{y}_0) \subseteq
\mathrm{Proj}_{\bm{\xi}\bm{y}}(\overline{P}(\bm{\zeta}_0, \bm{y}_0))$. -/
theorem fixedMinlpSet_subset_proj_fixedMilpSet (P : MultilinearMINLP n dims m p)
    (ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y₀ : Fin p → ℝ) :
    P.fixedMinlpSet ζ₀ y₀ ⊆ (fun q ↦ (q.1, q.2.2)) '' P.fixedMilpSet ζ₀ y₀ :=
  fun ⟨ξ, _⟩ hmem ↦
    ⟨(ξ, prodWeights ξ, _), (mem_fixedMinlpSet_iff_minlpFeasible_and_mem_fixedMilpSet.mp hmem).2,
      rfl⟩

/-- Complement projection inclusion $P \setminus P(\bm{\zeta}_0, \bm{y}_0) \subseteq
\mathrm{Proj}_{\bm{\xi}\bm{y}}(\overline{P} \setminus \overline{P}(\bm{\zeta}_0, \bm{y}_0))$. -/
theorem diff_fixedMinlpSet_subset_proj_diff_fixedMilpSet (P : MultilinearMINLP n dims m p)
    (ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y₀ : Fin p → ℝ) :
    P.minlpFeasibleSet \ P.fixedMinlpSet ζ₀ y₀ ⊆
      (fun q ↦ (q.1, q.2.2)) '' (P.milpFeasibleSet \ P.fixedMilpSet ζ₀ y₀) := by
  rintro ⟨ξ, y⟩ ⟨hfeas, hnot⟩
  have hminlp : P.MinlpFeasible ξ y := P.mem_minlpFeasibleSet_iff.mp hfeas
  exact ⟨(ξ, prodWeights ξ, y), ⟨P.mem_milpFeasibleSet_iff.mpr
    (minlpFeasible_prodWeights_milpFeasible hminlp), fun hfixMilp ↦
      hnot (mem_fixedMinlpSet_iff_minlpFeasible_and_mem_fixedMilpSet.mpr ⟨hminlp, hfixMilp⟩)⟩,
    rfl⟩

/-- Any `MINLP`-feasible `(ξ, y)` outside all `fixedMinlpSet` subproblems in `cuts` lifts via
`prodWeights ξ` into `P.excludedMilpSet cuts`. -/
theorem mem_excludedMilpSet_prodWeights_of_not_mem_fixedMinlpSet
    {cuts : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y : Fin p → ℝ}
    (hfeas : (ξ, y) ∈ P.minlpFeasibleSet)
    (hnot : ∀ c ∈ cuts, (ξ, y) ∉ P.fixedMinlpSet c.1 c.2) :
    (ξ, prodWeights ξ, y) ∈ P.excludedMilpSet cuts := by
  have hminlp : P.MinlpFeasible ξ y := P.mem_minlpFeasibleSet_iff.mp hfeas
  exact P.mem_excludedMilpSet_iff.mpr
    ⟨P.mem_milpFeasibleSet_iff.mpr (minlpFeasible_prodWeights_milpFeasible hminlp),
      fun c hc hfix ↦ hnot c hc
        (mem_fixedMinlpSet_iff_minlpFeasible_and_mem_fixedMilpSet.mpr ⟨hminlp, hfix⟩)⟩

/-- Exact zero-set characterization of `noGoodCutExpr` on `P.milpFeasibleSet`. -/
theorem noGoodCutExpr_eq_zero_iff_mem_fixedMilpSet
    {ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y₀ : Fin p → ℝ}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam : MultiIdx dims → ℝ} {y : Fin p → ℝ}
    (hmilp : (ξ, lam, y) ∈ P.milpFeasibleSet)
    (hζ₀ : ∀ j : Fin n, IsBinaryVec (ζ₀ j)) (hy₀ : IsBinaryVec y₀) :
    noGoodCutExpr ζ₀ y₀ ξ y = 0 ↔ (ξ, lam, y) ∈ P.fixedMilpSet ζ₀ y₀ := by
  have hfeas : P.MilpFeasible ξ lam y := P.mem_milpFeasibleSet_iff.mp hmilp
  rw [noGoodCutExpr_eq_zero_iff_le_and_eq hζ₀ hy₀ hfeas.isUnitIntervalVec_xi
    (P.milpFeasible_iff.mp hfeas).2.2.2.2.1, P.mem_fixedMilpSet_iff]
  exact ⟨fun ⟨hle, hyEq⟩ ↦ ⟨hfeas, hyEq, hle⟩, fun ⟨_, hyEq, hle⟩ ↦ ⟨hle, hyEq⟩⟩

/-- **Exactness of the strict combinatorial cut Eq. (24)**: on `P.milpFeasibleSet` for
binary `(ζ₀, y₀)`, `0 < noGoodCutExpr ζ₀ y₀ ξ y ↔ (ξ, lam, y) ∉ P.fixedMilpSet ζ₀ y₀`. -/
theorem noGoodCutExpr_pos_iff_not_mem_fixedMilpSet
    {ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y₀ : Fin p → ℝ}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam : MultiIdx dims → ℝ} {y : Fin p → ℝ}
    (hmilp : (ξ, lam, y) ∈ P.milpFeasibleSet)
    (hζ₀ : ∀ j : Fin n, IsBinaryVec (ζ₀ j)) (hy₀ : IsBinaryVec y₀) :
    0 < noGoodCutExpr ζ₀ y₀ ξ y ↔ (ξ, lam, y) ∉ P.fixedMilpSet ζ₀ y₀ := by
  have hfeas : P.MilpFeasible ξ lam y := P.mem_milpFeasibleSet_iff.mp hmilp
  have hnonneg := noGoodCutExpr_nonneg hζ₀ hy₀ (fun j i ↦ hfeas.xi_nonneg j i)
    (P.milpFeasible_iff.mp hfeas).2.2.2.2.1
  rw [lt_iff_le_and_ne]
  exact ⟨fun ⟨_, hne⟩ hmem ↦ hne
      ((noGoodCutExpr_eq_zero_iff_mem_fixedMilpSet hmilp hζ₀ hy₀).mpr hmem).symm,
    fun hnot ↦ ⟨hnonneg, fun hzero ↦ hnot
      ((noGoodCutExpr_eq_zero_iff_mem_fixedMilpSet hmilp hζ₀ hy₀).mp hzero.symm)⟩⟩

/-- **Validity of the binary-selector no-good cut Eq. (25)**: any
`MINLP`-feasible `(ξ, y)` outside `P.fixedMinlpSet ζ₀ y₀` satisfies
`1 ≤ noGoodCutExpr ζ₀ y₀ (fun j ↦ ceilVec (ξ j)) y`. -/
theorem one_le_noGoodCutExpr_ceilVec_of_not_mem_fixedMinlpSet
    {ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y₀ : Fin p → ℝ}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y : Fin p → ℝ}
    (hfeas : (ξ, y) ∈ P.minlpFeasibleSet) (hnot : (ξ, y) ∉ P.fixedMinlpSet ζ₀ y₀)
    (hζ₀ : ∀ j : Fin n, IsBinaryVec (ζ₀ j)) (hy₀ : IsBinaryVec y₀) :
    1 ≤ noGoodCutExpr ζ₀ y₀ (fun j ↦ ceilVec (ξ j)) y := by
  have hminlp : P.MinlpFeasible ξ y := P.mem_minlpFeasibleSet_iff.mp hfeas
  have hbinCeil := fun j ↦ isBinaryVec_ceilVec (hminlp.isGridWeights j).isUnitIntervalVec
  refine one_le_noGoodCutExpr_of_binary_not_le_and_eq hζ₀ hy₀ hbinCeil
    (P.minlpFeasible_iff.mp hminlp).2.2.1 ?_
  rintro ⟨hle, rfl⟩
  exact hnot
    (P.mem_fixedMinlpSet_iff.mpr ⟨hminlp, rfl, fun j ↦ le_trans (le_ceilVec (ξ j)) (hle j)⟩)

/-- Any `MINLP`-feasible `(ξ, y)` outside every `P.fixedMinlpSet c.1 c.2` for binary cuts
`c ∈ cuts` lifts via `(ξ, prodWeights ξ, ceilVec ∘ ξ, y)` into `P.excludedExtMilpSet cuts`. -/
theorem mem_excludedExtMilpSet_of_not_mem_fixedMinlpSet
    {cuts : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y : Fin p → ℝ}
    (hfeas : (ξ, y) ∈ P.minlpFeasibleSet)
    (hcuts : ∀ c ∈ cuts,
      (∀ j : Fin n, IsBinaryVec (c.1 j)) ∧ IsBinaryVec c.2 ∧ (ξ, y) ∉ P.fixedMinlpSet c.1 c.2) :
    (ξ, prodWeights ξ, (fun j ↦ ceilVec (ξ j)), y) ∈ P.excludedExtMilpSet cuts := by
  have hminlp : P.MinlpFeasible ξ y := P.mem_minlpFeasibleSet_iff.mp hfeas
  refine P.mem_excludedExtMilpSet_iff.mpr ⟨P.mem_extMilpFeasibleSet_iff.mpr
    (minlpFeasible_prodWeights_milpFeasible hminlp).extMilpFeasible_ceilVec, fun c hc ↦ ?_⟩
  rcases hcuts c hc with ⟨hc1, hc2, hnot⟩
  exact one_le_noGoodCutExpr_ceilVec_of_not_mem_fixedMinlpSet hfeas hnot hc1 hc2

/-- **Interior-cell exclusion under ceiling cut Eq. (25)**: if
`(ξ, lam, ζ, y) ∈ P.extMilpFeasibleSet` lies in `P.fixedMilpSet (ceilVec ∘ ξ₀) y₀` and every axis
satisfies `2 ≤ {i | ξ j i ≠ 0}.ncard`, then `noGoodCutExpr (ceilVec ∘ ξ₀) y₀ ζ y = 0`. -/
theorem noGoodCutExpr_ceilVec_eq_zero_of_interior
    {ξ₀ ξ ζ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam : MultiIdx dims → ℝ} {y₀ y : Fin p → ℝ}
    (hext : (ξ, lam, ζ, y) ∈ P.extMilpFeasibleSet)
    (hfix : (ξ, lam, y) ∈ P.fixedMilpSet (fun j ↦ ceilVec (ξ₀ j)) y₀)
    (hy₀ : IsBinaryVec y₀) (hξ₀ : ∀ j : Fin n, IsUnitIntervalVec (ξ₀ j))
    (hint : ∀ j : Fin n, 2 ≤ {i : Fin (dims j + 1) | ξ j i ≠ 0}.ncard) :
    noGoodCutExpr (fun j ↦ ceilVec (ξ₀ j)) y₀ ζ y = 0 := by
  have hextFeas : P.ExtMilpFeasible ξ lam ζ y := P.mem_extMilpFeasibleSet_iff.mp hext
  have hζ : IsSOS2Selector ζ := (P.extMilpFeasible_iff.mp hextFeas).2.1
  have hle_ζ : ∀ j : Fin n, ξ j ≤ ζ j := (P.extMilpFeasible_iff.mp hextFeas).2.2.1
  have hy : IsBinaryVec y := (P.extMilpFeasible_iff.mp hextFeas).2.2.2.2.2.2.1
  have hnonneg_ξ := hextFeas.milpFeasible.xi_nonneg
  have hfixProp : P.MilpFeasible ξ lam y ∧ y = y₀ ∧ ∀ j : Fin n, ξ j ≤ ceilVec (ξ₀ j) :=
    P.mem_fixedMilpSet_iff.mp hfix
  rcases hfixProp with ⟨_, rfl, hle_ceil⟩
  have hbinCeil := fun j ↦ isBinaryVec_ceilVec (hξ₀ j)
  refine (noGoodCutExpr_eq_zero_iff_le_and_eq hbinCeil hy₀
    (fun j ↦ (hζ.isBinaryVec j).isUnitIntervalVec) hy).mpr ⟨fun j i ↦ ?_, rfl⟩
  have hsub : {i' : Fin (dims j + 1) | ξ j i' ≠ 0} ⊆ {i' : Fin (dims j + 1) | ζ j i' ≠ 0} :=
    fun i' hxi hζz ↦ hxi (le_antisymm (hζz ▸ hle_ζ j i') (hnonneg_ξ j i'))
  have hsupp_eq := Set.eq_of_subset_of_ncard_le hsub
    (le_trans (hζ.isSOS2 j).ncard_support_le_two (hint j)) (Set.toFinite _)
  by_cases hζi : ζ j i = 0
  · rw [hζi]; exact (hbinCeil j i).nonneg
  · have hxi : ξ j i ≠ 0 := by
      have hi_mem : i ∈ {i' : Fin (dims j + 1) | ζ j i' ≠ 0} := hζi
      rwa [← hsupp_eq] at hi_mem
    have hpos : 0 < ceilVec (ξ₀ j) i :=
      lt_of_lt_of_le (lt_of_le_of_ne (hnonneg_ξ j i) hxi.symm) (hle_ceil j i)
    rw [(hbinCeil j i).eq_one_of_ne_zero (ne_of_gt hpos)]
    exact (hζ.isBinaryVec j i).le_one

end ExclusionCuts

/-! ### 6. Compactness and Weierstrass global attainment under `IsClosed P.X` -/

section Compactness

variable {n m p : ℕ} {dims : Fin n → ℕ} {P : MultilinearMINLP n dims m p}

private lemma isClosed_and {α : Type*} [TopologicalSpace α] {A B : α → Prop}
    (hA : IsClosed {x | A x}) (hB : IsClosed {x | B x}) :
    IsClosed {x | A x ∧ B x} := hA.inter hB

private lemma isClosed_forall {α : Type*} {ι : Sort*} [TopologicalSpace α] {A : ι → α → Prop}
    (hA : ∀ i, IsClosed {x | A i x}) : IsClosed {x | ∀ i, A i x} := by
  have heq : {x | ∀ i, A i x} = ⋂ i, {x | A i x} := by ext; simp
  exact heq ▸ isClosed_iInter hA

private lemma isCompact_unitCube {ι : Type*} :
    IsCompact {v : ι → ℝ | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} := by
  have heq : {v : ι → ℝ | ∀ i, v i ∈ Set.Icc (0 : ℝ) 1} =
      Set.pi Set.univ fun _ : ι ↦ Set.Icc (0 : ℝ) 1 := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  exact heq ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma isCompact_xiCube :
    IsCompact {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ | ∀ j i, ξ j i ∈ Set.Icc (0 : ℝ) 1} := by
  have heq : {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ | ∀ j i, ξ j i ∈ Set.Icc (0 : ℝ) 1} =
      Set.pi Set.univ fun j : Fin n ↦ Set.pi Set.univ fun _ : Fin (dims j + 1) ↦
        Set.Icc (0 : ℝ) 1 := by
    ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left]
  exact heq ▸ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma continuous_xi_axis (j : Fin n) :
    Continuous (fun ξ : ∀ j' : Fin n, Fin (dims j' + 1) → ℝ ↦ ξ j) := continuous_apply j

private lemma continuous_xi_entry (j : Fin n) (i : Fin (dims j + 1)) :
    Continuous (fun ξ : ∀ j' : Fin n, Fin (dims j' + 1) → ℝ ↦ ξ j i) :=
  (continuous_apply i).comp (continuous_xi_axis j)

private lemma continuous_prodWeights_aux :
    Continuous (prodWeights (n := n) (dims := dims)) :=
  continuous_pi fun k ↦ by
    simp_rw [prodWeights_apply]
    exact continuous_finsetProd Finset.univ fun j _ ↦ continuous_xi_entry j (k j)

private lemma continuous_multilinearEval_const (table : MultiIdx dims → ℝ) :
    Continuous (multilinearEval table) := by
  have heq : multilinearEval table = fun lam ↦ ∑ k, lam k * table k :=
    funext fun lam ↦ multilinearEval_apply table lam
  exact heq ▸ continuous_finsetSum Finset.univ fun k _ ↦ (continuous_apply k).mul continuous_const

private lemma isClosed_isBinaryVec {ι : Type*} : IsClosed {v : ι → ℝ | IsBinaryVec v} := by
  simp_rw [isBinaryVec_iff, isBinary_iff]
  exact isClosed_forall fun i ↦
    (isClosed_eq (continuous_apply i) continuous_const).union
      (isClosed_eq (continuous_apply i) continuous_const)

private lemma isClosed_isSOS2 {d : ℕ} : IsClosed {v : Fin d → ℝ | IsSOS2 v} := by
  have heq : {v : Fin d → ℝ | IsSOS2 v} =
      {v | ∀ k₁ k₂ : Fin d,
        ¬ ((k₁ : ℕ) ≤ (k₂ : ℕ) + 1 ∧ (k₂ : ℕ) ≤ (k₁ : ℕ) + 1) → v k₁ = 0 ∨ v k₂ = 0} := by
    ext v; simp only [Set.mem_ofPred_eq, isSOS2_iff]
    refine ⟨fun hv k₁ k₂ hnot ↦ ?_, fun hv k₁ k₂ hk₁ hk₂ ↦ ?_⟩
    · by_contra hboth; push Not at hboth; exact hnot (hv k₁ k₂ hboth.1 hboth.2)
    · by_contra hnot; rcases hv k₁ k₂ hnot with h0 | h0 <;> contradiction
  rw [heq]
  refine isClosed_forall fun k₁ ↦ isClosed_forall fun k₂ ↦ ?_
  by_cases hadj : (k₁ : ℕ) ≤ (k₂ : ℕ) + 1 ∧ (k₂ : ℕ) ≤ (k₁ : ℕ) + 1
  · simp [hadj, isClosed_univ]
  · simp only [hadj, not_false_eq_true, true_implies]
    exact (isClosed_eq (continuous_apply k₁) continuous_const).union
      (isClosed_eq (continuous_apply k₂) continuous_const)

private lemma isClosed_isMarginalConstraints :
    IsClosed {q : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ) |
      IsMarginalConstraints q.1 q.2} := by
  simp_rw [isMarginalConstraints_iff]
  exact isClosed_forall fun j ↦ isClosed_forall fun i ↦ isClosed_eq
    ((continuous_xi_entry j i).comp continuous_fst)
    (continuous_finsetSum _ fun k _ ↦ (continuous_apply k).comp continuous_snd)

/-- Continuity of the coordinate map `P.coordOfWeights`. -/
theorem continuous_coordOfWeights (P : MultilinearMINLP n dims m p) :
    Continuous P.coordOfWeights :=
  continuous_pi fun j ↦ by
    simp_rw [P.coordOfWeights_apply]
    exact continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_xi_entry j i).mul continuous_const

/-- Continuity of the extended-space objective `(lam, y) ↦ P.interpObj lam y`. -/
theorem continuous_interpObj (P : MultilinearMINLP n dims m p) :
    Continuous (fun q : (MultiIdx dims → ℝ) × (Fin p → ℝ) ↦ P.interpObj q.1 q.2) := by
  simp_rw [P.interpObj_apply]
  exact ((continuous_multilinearEval_const _).comp continuous_fst).add
    (continuous_finsetSum Finset.univ fun l _ ↦
      continuous_const.mul ((continuous_apply l).comp continuous_snd))

/-- Continuity of the `MINLP` objective `(ξ, y) ↦ P.interpObj (prodWeights ξ) y`. -/
theorem continuous_minlpObj (P : MultilinearMINLP n dims m p) :
    Continuous (fun q : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ) ↦
      P.interpObj (prodWeights q.1) q.2) :=
  P.continuous_interpObj.comp ((continuous_prodWeights_aux.comp continuous_fst).prodMk
    continuous_snd)

/-- Compactness of `P.minlpFeasibleSet` whenever `IsClosed P.X`. -/
theorem isCompact_minlpFeasibleSet (hX : IsClosed P.X) : IsCompact P.minlpFeasibleSet := by
  refine (isCompact_xiCube.prod isCompact_unitCube).of_isClosed_subset ?_ ?_
  · simp only [P.minlpFeasibleSet_def, P.minlpFeasible_def]
    refine isClosed_and ?_ (isClosed_and ?_ (isClosed_and ?_ ?_))
    · exact isClosed_forall fun j ↦ isClosed_and
        (isClosed_forall fun i ↦
          isClosed_le continuous_const ((continuous_xi_entry j i).comp continuous_fst))
        (isClosed_and
          (isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦
            (continuous_xi_entry j i).comp continuous_fst) continuous_const)
          (isClosed_isSOS2.preimage ((continuous_xi_axis j).comp continuous_fst)))
    · exact hX.preimage (P.continuous_coordOfWeights.comp continuous_fst)
    · exact isClosed_isBinaryVec.preimage continuous_snd
    · exact isClosed_forall fun i ↦ isClosed_le
        (((continuous_multilinearEval_const _).comp
          (continuous_prodWeights_aux.comp continuous_fst)).add
          (continuous_finsetSum Finset.univ fun l _ ↦
            continuous_const.mul ((continuous_apply l).comp continuous_snd)))
        continuous_const
  · rintro ⟨ξ, y⟩ hmem
    have hfeas : P.MinlpFeasible ξ y := P.mem_minlpFeasibleSet_iff.mp hmem
    exact ⟨fun j i ↦ (hfeas.isGridWeights j).isUnitIntervalVec i,
      fun l ↦ ((P.minlpFeasible_iff.mp hfeas).2.2.1 l).mem_Icc⟩

/-- Compactness of every fixed `NLP` subproblem `P.fixedMinlpSet ζ₀ y₀` under `IsClosed P.X`. -/
theorem isCompact_fixedMinlpSet (hX : IsClosed P.X)
    (ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y₀ : Fin p → ℝ) :
    IsCompact (P.fixedMinlpSet ζ₀ y₀) := by
  refine (P.isCompact_minlpFeasibleSet hX).of_isClosed_subset ?_ (P.fixedMinlpSet_subset ζ₀ y₀)
  rw [P.fixedMinlpSet_def]
  exact isClosed_and (P.minlpFeasibleSet_def ▸ (P.isCompact_minlpFeasibleSet hX).isClosed)
    (isClosed_and (isClosed_eq continuous_snd continuous_const)
      (isClosed_forall fun j ↦ isClosed_forall fun i ↦
        isClosed_le ((continuous_xi_entry j i).comp continuous_fst) continuous_const))

/-- Compactness of `P.milpFeasibleSet` whenever `IsClosed P.X`. -/
theorem isCompact_milpFeasibleSet (hX : IsClosed P.X) : IsCompact P.milpFeasibleSet := by
  refine (isCompact_xiCube.prod (isCompact_unitCube.prod isCompact_unitCube)).of_isClosed_subset
    ?_ ?_
  · simp only [P.milpFeasibleSet_def, P.milpFeasible_def]
    refine isClosed_and ?_ (isClosed_and ?_ (isClosed_and ?_
      (isClosed_and ?_ (isClosed_and ?_ ?_))))
    · exact isClosed_forall fun j ↦ isClosed_and
        (isClosed_eq (continuous_finsetSum Finset.univ fun i _ ↦
          (continuous_xi_entry j i).comp continuous_fst) continuous_const)
        (isClosed_isSOS2.preimage ((continuous_xi_axis j).comp continuous_fst))
    · exact isClosed_forall fun k ↦ isClosed_Icc.preimage
        ((continuous_apply k).comp (continuous_fst.comp continuous_snd))
    · exact isClosed_isMarginalConstraints.preimage
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    · exact hX.preimage (P.continuous_coordOfWeights.comp continuous_fst)
    · exact isClosed_isBinaryVec.preimage (continuous_snd.comp continuous_snd)
    · exact isClosed_forall fun i ↦ isClosed_le
        (((continuous_multilinearEval_const _).comp (continuous_fst.comp continuous_snd)).add
          (continuous_finsetSum Finset.univ fun l _ ↦ continuous_const.mul
            ((continuous_apply l).comp (continuous_snd.comp continuous_snd))))
        continuous_const
  · rintro ⟨ξ, lam, y⟩ hmem
    have hfeas : P.MilpFeasible ξ lam y := P.mem_milpFeasibleSet_iff.mp hmem
    exact ⟨fun j i ↦ hfeas.isUnitIntervalVec_xi j i,
      fun k ↦ (P.milpFeasible_iff.mp hfeas).2.1 k,
      fun l ↦ ((P.milpFeasible_iff.mp hfeas).2.2.2.2.1 l).mem_Icc⟩

/-- Compactness of every fixed `MILP` subproblem `P.fixedMilpSet ζ₀ y₀` under `IsClosed P.X`. -/
theorem isCompact_fixedMilpSet (hX : IsClosed P.X)
    (ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y₀ : Fin p → ℝ) :
    IsCompact (P.fixedMilpSet ζ₀ y₀) := by
  refine (P.isCompact_milpFeasibleSet hX).of_isClosed_subset ?_ (P.fixedMilpSet_subset ζ₀ y₀)
  rw [P.fixedMilpSet_def]
  exact isClosed_and (P.milpFeasibleSet_def ▸ (P.isCompact_milpFeasibleSet hX).isClosed)
    (isClosed_and (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const)
      (isClosed_forall fun j ↦ isClosed_forall fun i ↦
        isClosed_le ((continuous_xi_entry j i).comp continuous_fst) continuous_const))

/-- Compactness of `P.extMilpFeasibleSet` whenever `IsClosed P.X`. -/
theorem isCompact_extMilpFeasibleSet (hX : IsClosed P.X) : IsCompact P.extMilpFeasibleSet := by
  refine (isCompact_xiCube.prod (isCompact_unitCube.prod
    (isCompact_xiCube.prod isCompact_unitCube))).of_isClosed_subset ?_ ?_
  · have hprojζ : Continuous
        (fun q : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (MultiIdx dims → ℝ) ×
          (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ) ↦ q.2.2.1) :=
      continuous_fst.comp (continuous_snd.comp continuous_snd)
    have heq : P.extMilpFeasibleSet =
        {q | (q.1, q.2.1, q.2.2.2) ∈ P.milpFeasibleSet ∧
          (∀ j : Fin n, IsBinaryVec (q.2.2.1 j) ∧ IsSOS2 (q.2.2.1 j)) ∧
          ∀ (j : Fin n) (i : Fin (dims j + 1)), q.1 j i ≤ q.2.2.1 j i} := by
      ext ⟨ξ, lam, ζ, y⟩
      simp only [P.mem_extMilpFeasibleSet_iff, Set.mem_ofPred_eq, P.mem_milpFeasibleSet_iff]
      refine ⟨fun hext ↦ ⟨hext.milpFeasible, isSOS2Selector_iff.mp (P.extMilpFeasible_iff.mp
        hext).2.1, fun j i ↦ (P.extMilpFeasible_iff.mp hext).2.2.1 j i⟩, ?_⟩
      rintro ⟨hmilp, hζ, hle⟩
      rw [P.milpFeasible_iff] at hmilp; rw [P.extMilpFeasible_iff]
      exact ⟨fun j ↦ (hmilp.1 j).1, isSOS2Selector_iff.mpr hζ, fun j i ↦ hle j i,
        hmilp.2.1, hmilp.2.2.1, hmilp.2.2.2.1, hmilp.2.2.2.2.1, hmilp.2.2.2.2.2⟩
    rw [heq]
    refine isClosed_and ?_ (isClosed_and ?_ ?_)
    · exact (P.isCompact_milpFeasibleSet hX).isClosed.preimage
        (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_snd))))
    · exact isClosed_forall fun j ↦ isClosed_and
        (isClosed_isBinaryVec.preimage ((continuous_xi_axis j).comp hprojζ))
        (isClosed_isSOS2.preimage ((continuous_xi_axis j).comp hprojζ))
    · exact isClosed_forall fun j ↦ isClosed_forall fun i ↦ isClosed_le
        ((continuous_xi_entry j i).comp continuous_fst)
        ((continuous_xi_entry j i).comp hprojζ)
  · rintro ⟨ξ, lam, ζ, y⟩ hmem
    have hext : P.ExtMilpFeasible ξ lam ζ y := P.mem_extMilpFeasibleSet_iff.mp hmem
    have hmilp := hext.milpFeasible
    have hζ := (P.extMilpFeasible_iff.mp hext).2.1
    exact ⟨fun j i ↦ hmilp.isUnitIntervalVec_xi j i,
      fun k ↦ (P.milpFeasible_iff.mp hmilp).2.1 k,
      fun j i ↦ (hζ.isBinaryVec j i).mem_Icc,
      fun l ↦ ((P.milpFeasible_iff.mp hmilp).2.2.2.2.1 l).mem_Icc⟩

private lemma continuous_noGoodCutExpr {n p : ℕ} {dims : Fin n → ℕ}
    (ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ) (y₀ : Fin p → ℝ) :
    Continuous (fun q : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ) ↦
      noGoodCutExpr ζ₀ y₀ q.1 q.2) := by
  simp_rw [noGoodCutExpr_apply]
  exact (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_finsetSum Finset.univ fun i _ ↦
        continuous_const.mul ((continuous_xi_entry j i).comp continuous_fst)).add
    (continuous_finsetSum Finset.univ fun l _ ↦
      (continuous_const.mul (continuous_const.sub ((continuous_apply l).comp continuous_snd))).add
        (continuous_const.mul ((continuous_apply l).comp continuous_snd)))

/-- Compactness of `P.excludedExtMilpSet cuts` under `IsClosed P.X`. -/
theorem isCompact_excludedExtMilpSet (hX : IsClosed P.X)
    (cuts : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))) :
    IsCompact (P.excludedExtMilpSet cuts) := by
  refine (P.isCompact_extMilpFeasibleSet hX).of_isClosed_subset ?_
    (fun _ hq ↦ (P.mem_excludedExtMilpSet_iff.mp hq).1)
  rw [P.excludedExtMilpSet_def]
  exact isClosed_and (P.isCompact_extMilpFeasibleSet hX).isClosed
    (isClosed_forall fun c ↦ isClosed_forall fun _ ↦ isClosed_le continuous_const
      ((continuous_noGoodCutExpr c.1 c.2).comp (continuous_snd.comp continuous_snd)))

/-- **Weierstrass global minimum attainment on `fixedMinlpSet`** under `IsClosed P.X`. -/
theorem exists_isMinOn_fixedMinlpSet (hX : IsClosed P.X)
    {ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y₀ : Fin p → ℝ}
    (hne : (P.fixedMinlpSet ζ₀ y₀).Nonempty) :
    ∃ q ∈ P.fixedMinlpSet ζ₀ y₀,
      IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2) (P.fixedMinlpSet ζ₀ y₀) q :=
  (P.isCompact_fixedMinlpSet hX ζ₀ y₀).exists_isMinOn hne P.continuous_minlpObj.continuousOn

/-- **Weierstrass global minimum attainment on `excludedExtMilpSet`** under `IsClosed P.X`. -/
theorem exists_isMinOn_excludedExtMilpSet (hX : IsClosed P.X)
    {cuts : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))}
    (hne : (P.excludedExtMilpSet cuts).Nonempty) :
    ∃ q ∈ P.excludedExtMilpSet cuts,
      IsMinOn (fun q ↦ P.interpObj q.2.1 q.2.2.2) (P.excludedExtMilpSet cuts) q :=
  (P.isCompact_excludedExtMilpSet hX cuts).exists_isMinOn hne
    (P.continuous_interpObj.comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_snd.comp (continuous_snd.comp continuous_snd)))).continuousOn

end Compactness

end MultilinearMINLP

end Papers.arxiv_2502_21249

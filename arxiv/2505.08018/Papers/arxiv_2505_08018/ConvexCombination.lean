module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Sebastian Degen, "The
   polytope of all $q$-rank functions", arXiv:2505.08018, https://arxiv.org/abs/2505.08018v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.QMatroid.Polymatroid

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convex Combinations of $q$-(Poly)matroids

Formalization of Section 4 of Gianira N. Alfarano and Sebastian Degen, *The polytope of all
$q$-rank functions* (`arXiv:2505.08018`), studying real and rational convex combinations of
$q$-polymatroids and $q$-matroids on a common ground space `E`, together with their flats, cyclic
spaces, cyclic flats, fullness, principal denominators, and $\mu$-independent / $\mu$-circuit
collections.

## Main declarations

- `Papers.arxiv_2505_08018.qMatroidFinConvComb`,
  `Papers.arxiv_2505_08018.qMatroidConvComb`,
  `Papers.arxiv_2505_08018.qMatroidRatConvComb`,
  `Papers.arxiv_2505_08018.IsStrictConvCombOf`: real and rational convex combinations of
  $q$-matroids and strict binary convex combinations of $q$-polymatroids.
- `Papers.arxiv_2505_08018.convComb_isFlat_iff`,
  `Papers.arxiv_2505_08018.forall_isStrictConvCombOf_isFlat_iff`,
  `Papers.arxiv_2505_08018.IsStrictConvCombOf.isFlat_of_or`: characterization and preservation of
  flats under strict convex combinations.
- `Papers.arxiv_2505_08018.HasNoLoops`, `Papers.arxiv_2505_08018.strictHypers`,
  `Papers.arxiv_2505_08018.qMatroidConvComb_isCyclic_iff`,
  `Papers.arxiv_2505_08018.forall_isStrictConvCombOf_isCyclic_iff`,
  `Papers.arxiv_2505_08018.IsStrictConvCombOf.isCyclic_of_hasNoLoops_of_or`,
  `Papers.arxiv_2505_08018.IsStrictConvCombOf.isCyclicFlat_of_hasNoLoops_of_or`,
  `Papers.arxiv_2505_08018.IsStrictConvCombOf.isFull_of_isFull_left`: cyclic spaces, loop
  counterexample on `Fin 2 → ZMod 2`, cyclic flats, and fullness of convex combinations.
- `Papers.arxiv_2505_08018.qMatroidRatConvComb_isPrincipalDenominator_den`,
  `Papers.arxiv_2505_08018.qMatroidRatConvComb_isMuIndep_of_eq_div`,
  `Papers.arxiv_2505_08018.qMatroidRatConvComb_isMuIndep_den`,
  `Papers.arxiv_2505_08018.qMatroidRatConvComb_isMuDep_den_imp_isDep`,
  `Papers.arxiv_2505_08018.qMatroidRatConvComb_isMuCircuit_den_of_isCircuit`: principal
  denominator theorem, $\mu$-independence preservation, $\mu$-dependence and $\mu$-circuit
  corollaries, and concrete non-vacuity checks on `Fin 3 → ZMod 2`.

## Source correspondence

In `main.tex` (`arXiv:2505.08018`,
lines 529–730):
- `\label{def: conv_combi}` and Remark 4.2 (lines 533–541): `qMatroidFinConvComb`,
  `qMatroidConvComb`, `qMatroidRatConvComb`, `IsStrictConvCombOf`.
- `\label{subsec: flats}`,
  `\label{coro:flats_conv_comb}` (lines 548–586): `mem_clLines_iff_le_closure`,
  `closure_isFlat_and_eq_of_isFlat`, `convComb_isFlat_iff`, `forall_isStrictConvCombOf_isFlat_iff`,
  `IsStrictConvCombOf.isFlat_of_or`.
- `\label{subsec: cyclic}`,
  Remark 4.8, Corollary 4.9, Definition 4.10, Proposition 4.11 (lines 590–666): `HasNoLoops`,
  `strictHypers`, `qMatroidConvComb_isCyclic_iff`, `forall_isStrictConvCombOf_isCyclic_iff`,
  `IsStrictConvCombOf.isCyclic_of_hasNoLoops_of_or`, `not_isCyclic_closure_bot_of_hasNoLoops`,
  `loopProjZMod2_half_free_counterexample`, `IsStrictConvCombOf.isCyclicFlat_of_hasNoLoops_of_or`,
  `IsStrictConvCombOf.isFull_of_isFull_left`.
- `\label{subsec: mu_indeps}`, Theorem 4.12, Corollary 4.15 (lines 669–730):
  `qMatroidRatConvComb_isDenominator_den`, `qMatroidRatConvComb_isPrincipalDenominator_den`,
  `qMatroidRatConvComb_isMuIndep_of_eq_div`, `qMatroidRatConvComb_isMuIndep_den`,
  `qMatroidRatConvComb_isMuDep_den_imp_isDep`, `qMatroidRatConvComb_isMuCircuit_den_of_isCircuit`,
  `thirdUniformOneTwoZMod2_isPrincipalDenominator_three`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2505_08018

open Combinatorics Submodule

/-! ### 1. Convex Combinations of $q$-(Poly)matroids -/

section ConvexCombinations

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- Finite convex combination `∑ i ∈ s, w i • (M i).toQPolymatroid` of $q$-matroids on `E`. -/
noncomputable def qMatroidFinConvComb {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (M : ι → QMatroid F E) (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    QPolymatroid F E :=
  QPolymatroid.finConvComb s w (fun i ↦ (M i).toQPolymatroid) hw hsum

theorem qMatroidFinConvComb_def {ι : Type*} (s : Finset ι) (w : ι → ℝ) (M : ι → QMatroid F E)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    qMatroidFinConvComb s w M hw hsum =
      QPolymatroid.finConvComb s w (fun i ↦ (M i).toQPolymatroid) hw hsum := by rfl

@[simp] theorem qMatroidFinConvComb_rk_apply {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (M : ι → QMatroid F E) (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1)
    (X : Submodule F E) :
    (qMatroidFinConvComb s w M hw hsum).rk X = ∑ i ∈ s, w i * ((M i).rk X : ℝ) := by
  simp [qMatroidFinConvComb_def]

@[simp] theorem qMatroidFinConvComb_rank {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (M : ι → QMatroid F E) (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    (qMatroidFinConvComb s w M hw hsum).rank = ∑ i ∈ s, w i * ((M i).rank : ℝ) := by
  simp [qMatroidFinConvComb_def, QPolymatroid.finConvComb_rank]

/-- Binary real convex combination `w • M₁ + (1 - w) • M₂` of two $q$-matroids on `E`. -/
noncomputable def qMatroidConvComb (M₁ M₂ : QMatroid F E) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    QPolymatroid F E :=
  M₁.toQPolymatroid.convComb M₂.toQPolymatroid w hw0 hw1

theorem qMatroidConvComb_def (M₁ M₂ : QMatroid F E) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    qMatroidConvComb M₁ M₂ w hw0 hw1 = M₁.toQPolymatroid.convComb M₂.toQPolymatroid w hw0 hw1 := by
  rfl

@[simp] theorem qMatroidConvComb_rk_apply (M₁ M₂ : QMatroid F E) (w : ℝ) (hw0 : 0 ≤ w)
    (hw1 : w ≤ 1) (X : Submodule F E) :
    (qMatroidConvComb M₁ M₂ w hw0 hw1).rk X = w * (M₁.rk X : ℝ) + (1 - w) * (M₂.rk X : ℝ) := by
  simp [qMatroidConvComb_def]

@[simp] theorem qMatroidConvComb_rank (M₁ M₂ : QMatroid F E) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (qMatroidConvComb M₁ M₂ w hw0 hw1).rank = w * (M₁.rank : ℝ) + (1 - w) * (M₂.rank : ℝ) := by
  simp [qMatroidConvComb_def, QPolymatroid.convComb_rank]

/-- Symmetry of binary real convex combinations of $q$-matroids under `w ↦ 1 - w`. -/
theorem qMatroidConvComb_symm (M₁ M₂ : QMatroid F E) (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    qMatroidConvComb M₁ M₂ w hw0 hw1 =
      qMatroidConvComb M₂ M₁ (1 - w) (by linarith) (by linarith) :=
  M₁.toQPolymatroid.convComb_symm M₂.toQPolymatroid w hw0 hw1

/-- Binary rational convex combination `q • M₁ + (1 - q) • M₂` of two $q$-matroids on `E`. -/
noncomputable def qMatroidRatConvComb (M₁ M₂ : QMatroid F E) (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    QPolymatroid F E :=
  qMatroidConvComb M₁ M₂ (q : ℝ) (by positivity) (by exact_mod_cast hq1)

theorem qMatroidRatConvComb_def (M₁ M₂ : QMatroid F E) (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    qMatroidRatConvComb M₁ M₂ q hq0 hq1 =
      qMatroidConvComb M₁ M₂ (q : ℝ) (by positivity) (by exact_mod_cast hq1) := by rfl

@[simp] theorem qMatroidRatConvComb_rk_apply (M₁ M₂ : QMatroid F E) (q : ℚ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (X : Submodule F E) :
    (qMatroidRatConvComb M₁ M₂ q hq0 hq1).rk X =
      (q : ℝ) * (M₁.rk X : ℝ) + (1 - (q : ℝ)) * (M₂.rk X : ℝ) := by
  simp [qMatroidRatConvComb_def]

@[simp] theorem qMatroidRatConvComb_rank (M₁ M₂ : QMatroid F E) (q : ℚ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) :
    (qMatroidRatConvComb M₁ M₂ q hq0 hq1).rank =
      (q : ℝ) * (M₁.rank : ℝ) + (1 - (q : ℝ)) * (M₂.rank : ℝ) := by
  simp [qMatroidRatConvComb_def]

/-- Symmetry of binary rational convex combinations of $q$-matroids under `q ↦ 1 - q`. -/
theorem qMatroidRatConvComb_symm (M₁ M₂ : QMatroid F E) (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    qMatroidRatConvComb M₁ M₂ q hq0 hq1 =
      qMatroidRatConvComb M₂ M₁ (1 - q) (sub_nonneg.mpr hq1) (by linarith) := by
  refine QPolymatroid.ext_rk fun X ↦ ?_
  simp only [qMatroidRatConvComb_rk_apply, Rat.cast_sub, Rat.cast_one]
  ring

/-- Any positive integer `μ` representing `q = a / μ` with `a ≤ μ` is a denominator of
`qMatroidRatConvComb M₁ M₂ q hq0 hq1`. -/
theorem qMatroidRatConvComb_isDenominator_of_eq_div (M₁ M₂ : QMatroid F E) (q : ℚ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {a μ : ℕ} (hμ : 1 ≤ μ) (haμ : a ≤ μ)
    (hq : q = (a : ℚ) / (μ : ℚ)) :
    (qMatroidRatConvComb M₁ M₂ q hq0 hq1).IsDenominator (μ : ℚ) := by
  rw [QPolymatroid.isDenominator_def]
  have hμpos : (0 : ℚ) < (μ : ℚ) := by exact_mod_cast (by omega : 0 < μ)
  have hμR0 : (μ : ℝ) ≠ 0 := by exact_mod_cast hμpos.ne'
  refine ⟨hμpos, fun X ↦ ⟨a * M₁.rk X + (μ - a) * M₂.rk X, ?_⟩⟩
  have hqR : (μ : ℝ) * (q : ℝ) = (a : ℝ) := by
    rw [hq, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, mul_div_cancel₀ _ hμR0]
  rw [qMatroidRatConvComb_rk_apply, Rat.cast_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub haμ]
  calc (μ : ℝ) * ((q : ℝ) * (M₁.rk X : ℝ) + (1 - (q : ℝ)) * (M₂.rk X : ℝ))
      = ((μ : ℝ) * (q : ℝ)) * (M₁.rk X : ℝ) +
          ((μ : ℝ) - (μ : ℝ) * (q : ℝ)) * (M₂.rk X : ℝ) := by ring
    _ = (a : ℝ) * (M₁.rk X : ℝ) + ((μ : ℝ) - (a : ℝ)) * (M₂.rk X : ℝ) := by rw [hqR]

/-- The reduced denominator `q.den` of `q` is a denominator of `qMatroidRatConvComb M₁ M₂ q`. -/
theorem qMatroidRatConvComb_isDenominator_den (M₁ M₂ : QMatroid F E) (q : ℚ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (qMatroidRatConvComb M₁ M₂ q hq0 hq1).IsDenominator (q.den : ℚ) := by
  have hnum_eq : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq0)
  have hle : q.num.toNat ≤ q.den := by
    have hmul : q * (q.den : ℚ) ≤ 1 * (q.den : ℚ) :=
      mul_le_mul_of_nonneg_right hq1 (Nat.cast_nonneg q.den)
    rwa [Rat.mul_den_eq_num, one_mul, ← hnum_eq, Int.cast_natCast, Nat.cast_le] at hmul
  have hqeq : q = (q.num.toNat : ℚ) / (q.den : ℚ) := by
    have hnum_q : (q.num.toNat : ℚ) = (q.num : ℚ) := by exact_mod_cast hnum_eq
    rw [hnum_q, Rat.num_div_den]
  exact qMatroidRatConvComb_isDenominator_of_eq_div M₁ M₂ q hq0 hq1 q.den_pos hle hqeq

/-- Every rational convex combination of two $q$-matroids is a rational $q$-polymatroid. -/
theorem qMatroidRatConvComb_isRational (M₁ M₂ : QMatroid F E) (q : ℚ)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (qMatroidRatConvComb M₁ M₂ q hq0 hq1).IsRational :=
  (qMatroidRatConvComb_isDenominator_den M₁ M₂ q hq0 hq1).isRational

/-- Predicate stating that `M` is a binary convex combination `w • M₁ + (1 - w) • M₂` with strict
coefficient `0 < w < 1`. -/
def IsStrictConvCombOf (M M₁ M₂ : QPolymatroid F E) : Prop :=
  ∃ w : ℝ, 0 < w ∧ w < 1 ∧ ∃ hw0 hw1, M = M₁.convComb M₂ w hw0 hw1

theorem isStrictConvCombOf_def (M M₁ M₂ : QPolymatroid F E) :
    IsStrictConvCombOf M M₁ M₂ ↔
      ∃ w : ℝ, 0 < w ∧ w < 1 ∧ ∃ hw0 hw1, M = M₁.convComb M₂ w hw0 hw1 := by rfl

theorem isStrictConvCombOf_iff {M M₁ M₂ : QPolymatroid F E} :
    IsStrictConvCombOf M M₁ M₂ ↔
      ∃ w : ℝ, 0 < w ∧ w < 1 ∧ ∃ hw0 hw1, M = M₁.convComb M₂ w hw0 hw1 := by rfl

/-- Strict binary convex combinations are symmetric in `M₁` and `M₂`. -/
theorem IsStrictConvCombOf.symm {M M₁ M₂ : QPolymatroid F E} (h : IsStrictConvCombOf M M₁ M₂) :
    IsStrictConvCombOf M M₂ M₁ := by
  rcases h with ⟨w, hw0, hw1, hw0', hw1', rfl⟩
  exact ⟨1 - w, by linarith, by linarith, by linarith, by linarith,
    M₁.convComb_symm M₂ w hw0' hw1'⟩

theorem isStrictConvCombOf_comm (M M₁ M₂ : QPolymatroid F E) :
    IsStrictConvCombOf M M₁ M₂ ↔ IsStrictConvCombOf M M₂ M₁ :=
  ⟨IsStrictConvCombOf.symm, IsStrictConvCombOf.symm⟩

/-- For `0 < w < 1`, `M₁.convComb M₂ w` is a strict convex combination of `M₁` and `M₂`. -/
theorem isStrictConvCombOf_convComb (M₁ M₂ : QPolymatroid F E) {w : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) {hw0' : 0 ≤ w} {hw1' : w ≤ 1} :
    IsStrictConvCombOf (M₁.convComb M₂ w hw0' hw1') M₁ M₂ :=
  ⟨w, hw0, hw1, hw0', hw1', rfl⟩

/-- For `0 < w < 1`, `qMatroidConvComb M₁ M₂ w` is a strict convex combination of `M₁` and `M₂`. -/
theorem isStrictConvCombOf_qMatroidConvComb (M₁ M₂ : QMatroid F E) {w : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) {hw0' : 0 ≤ w} {hw1' : w ≤ 1} :
    IsStrictConvCombOf (qMatroidConvComb M₁ M₂ w hw0' hw1')
      M₁.toQPolymatroid M₂.toQPolymatroid :=
  ⟨w, hw0, hw1, hw0', hw1', rfl⟩

/-- For rational `0 < q < 1`, `qMatroidRatConvComb M₁ M₂ q` is a strict convex combination. -/
theorem isStrictConvCombOf_qMatroidRatConvComb (M₁ M₂ : QMatroid F E) {q : ℚ}
    (hq0 : 0 < q) (hq1 : q < 1) {hq0' : 0 ≤ q} {hq1' : q ≤ 1} :
    IsStrictConvCombOf (qMatroidRatConvComb M₁ M₂ q hq0' hq1')
      M₁.toQPolymatroid M₂.toQPolymatroid :=
  isStrictConvCombOf_qMatroidConvComb M₁ M₂ (by exact_mod_cast hq0) (by exact_mod_cast hq1)

end ConvexCombinations

/-! ### 2. Flats of Convex Combinations -/

section Flats

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- Membership in `M.clLines A` holds iff `x` is `1`-dimensional and `x ≤ M.closure A`. -/
theorem mem_clLines_iff_le_closure (M : QPolymatroid F E) (A x : Submodule F E) :
    x ∈ M.clLines A ↔ Module.finrank F x = 1 ∧ x ≤ M.closure A := by
  refine ⟨fun hx ↦ ?_, fun ⟨hx1, hxcl⟩ ↦ ?_⟩
  · have hx' := (M.mem_clLines_iff A x).mp hx
    rw [M.closure_def]; exact ⟨hx'.1, le_sSup hx⟩
  · rw [M.mem_clLines_iff]
    refine ⟨hx1, ?_⟩
    linarith [M.rk_mono (le_sup_left : A ≤ A ⊔ x),
      M.rk_mono (sup_le (M.le_closure A) hxcl), M.rk_closure A]

/-- Basic closure-flat properties for a $q$-polymatroid `M`: `M.closure X` is a flat, every flat
equals its closure, and all `1`-dimensional subspaces of `X` lie in `M.clLines X`. -/
theorem closure_isFlat_and_eq_of_isFlat (M : QPolymatroid F E) (X : Submodule F E) :
    M.IsFlat (M.closure X) ∧ (M.IsFlat X → M.closure X = X) ∧
      {x : Submodule F E | Module.finrank F x = 1 ∧ x ≤ X} ⊆ M.clLines X :=
  ⟨M.isFlat_closure X, (M.isFlat_iff_closure_eq X).mp, M.lines_le_subset_clLines X⟩

/-- Closure-lines characterization for an embedded $q$-matroid `M.toQPolymatroid`. -/
@[simp] theorem toQPolymatroid_clLines (M : QMatroid F E) (A : Submodule F E) :
    M.toQPolymatroid.clLines A =
      {x : Submodule F E | Module.finrank F x = 1 ∧ M.rk (A ⊔ x) = M.rk A} := by
  ext x; simp [QPolymatroid.mem_clLines_iff]

/-- Pointwise characterization of flats of `M₁.convComb M₂ w` (`0 < w < 1`): `U` is a flat if and
only if `M₁.clLines U ∩ M₂.clLines U` equals the set of `1`-dimensional subspaces of `U`. -/
theorem convComb_isFlat_iff (M₁ M₂ : QPolymatroid F E) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {hw0' : 0 ≤ w} {hw1' : w ≤ 1} (U : Submodule F E) :
    (M₁.convComb M₂ w hw0' hw1').IsFlat U ↔
      M₁.clLines U ∩ M₂.clLines U = {x : Submodule F E | Module.finrank F x = 1 ∧ x ≤ U} := by
  rw [QPolymatroid.isFlat_def]
  have hw1_pos : 0 < 1 - w := sub_pos.mpr hw1
  refine ⟨fun hflat ↦ Set.Subset.antisymm (fun x hx ↦ ?_)
    (Set.subset_inter (M₁.lines_le_subset_clLines U) (M₂.lines_le_subset_clLines U)),
    fun hinter x hx1 hxU ↦ ?_⟩
  · obtain ⟨hx1, hr₁⟩ := (M₁.mem_clLines_iff U x).mp hx.1
    obtain ⟨_, hr₂⟩ := (M₂.mem_clLines_iff U x).mp hx.2
    refine ⟨hx1, ?_⟩
    by_contra hxU
    have hlt := hflat x hx1 hxU
    simp only [QPolymatroid.convComb_rk_apply, hr₁, hr₂] at hlt
    exact lt_irrefl _ hlt
  · have hnotMem : x ∉ M₁.clLines U ∩ M₂.clLines U := hinter ▸ fun h ↦ hxU h.2
    have hle₁ : M₁.rk U ≤ M₁.rk (U ⊔ x) := M₁.rk_mono le_sup_left
    have hle₂ : M₂.rk U ≤ M₂.rk (U ⊔ x) := M₂.rk_mono le_sup_left
    simp only [QPolymatroid.convComb_rk_apply]
    by_cases h₁ : M₁.rk (U ⊔ x) = M₁.rk U
    · have h₂ne : M₂.rk (U ⊔ x) ≠ M₂.rk U := fun h₂ ↦
        hnotMem ⟨(M₁.mem_clLines_iff U x).mpr ⟨hx1, h₁⟩, (M₂.mem_clLines_iff U x).mpr ⟨hx1, h₂⟩⟩
      have hlt₂ : M₂.rk U < M₂.rk (U ⊔ x) := lt_of_le_of_ne hle₂ h₂ne.symm
      nlinarith
    · have hlt₁ : M₁.rk U < M₁.rk (U ⊔ x) := lt_of_le_of_ne hle₁ (Ne.symm h₁)
      nlinarith

/-- Flatness characterization for any strict convex combination `M` of `M₁` and `M₂`. -/
theorem IsStrictConvCombOf.isFlat_iff {M M₁ M₂ : QPolymatroid F E}
    (hM : IsStrictConvCombOf M M₁ M₂) (U : Submodule F E) :
    M.IsFlat U ↔
      M₁.clLines U ∩ M₂.clLines U = {x : Submodule F E | Module.finrank F x = 1 ∧ x ≤ U} := by
  rcases hM with ⟨w, hw0, hw1, _, _, rfl⟩
  exact convComb_isFlat_iff M₁ M₂ hw0 hw1 U

/-- A subspace `U` is a flat of every strict convex combination of `M₁` and `M₂` if and only if
`M₁.clLines U ∩ M₂.clLines U` equals the set of `1`-dimensional subspaces of `U`. -/
theorem forall_isStrictConvCombOf_isFlat_iff (M₁ M₂ : QPolymatroid F E) (U : Submodule F E) :
    (∀ M : QPolymatroid F E, IsStrictConvCombOf M M₁ M₂ → M.IsFlat U) ↔
      M₁.clLines U ∩ M₂.clLines U = {x : Submodule F E | Module.finrank F x = 1 ∧ x ≤ U} := by
  refine ⟨fun hall ↦ ?_, fun hinter _ hM ↦ (hM.isFlat_iff U).mpr hinter⟩
  have hhalf := isStrictConvCombOf_convComb M₁ M₂ (w := 1 / 2) (by norm_num) (by norm_num)
    (hw0' := by norm_num) (hw1' := by norm_num)
  exact (hhalf.isFlat_iff U).mp (hall _ hhalf)

/-- Every flat of either `M₁` or `M₂` is a flat of every strict convex combination of `M₁` and
`M₂`. -/
theorem IsStrictConvCombOf.isFlat_of_or {M M₁ M₂ : QPolymatroid F E}
    (hM : IsStrictConvCombOf M M₁ M₂) {U : Submodule F E} (hU : M₁.IsFlat U ∨ M₂.IsFlat U) :
    M.IsFlat U := by
  rw [hM.isFlat_iff]
  rcases hU with h₁ | h₂
  · rw [(M₁.isFlat_iff_clLines_eq U).mp h₁, Set.inter_eq_left.mpr (M₂.lines_le_subset_clLines U)]
  · rw [(M₂.isFlat_iff_clLines_eq U).mp h₂, Set.inter_eq_right.mpr (M₁.lines_le_subset_clLines U)]

/-- Every flat of either $q$-matroid `M₁` or `M₂` is a flat of any strict convex combination. -/
theorem IsStrictConvCombOf.isFlat_of_qMatroid_or {M : QPolymatroid F E} {M₁ M₂ : QMatroid F E}
    (hM : IsStrictConvCombOf M M₁.toQPolymatroid M₂.toQPolymatroid) {U : Submodule F E}
    (hU : M₁.IsFlat U ∨ M₂.IsFlat U) :
    M.IsFlat U :=
  hM.isFlat_of_or (hU.imp (M₁.toQPolymatroid_isFlat_iff U).mpr
    (M₂.toQPolymatroid_isFlat_iff U).mpr)

end Flats

/-! ### 3. Cyclic Spaces, Cyclic Flats, and Fullness -/

section CyclicSpaces

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- A $q$-matroid `M` has no loops if every `1`-dimensional subspace has rank `1`. -/
def HasNoLoops (M : QMatroid F E) : Prop :=
  ∀ x : Submodule F E, Module.finrank F x = 1 → M.rk x = 1

theorem hasNoLoops_def (M : QMatroid F E) :
    HasNoLoops M ↔ ∀ x : Submodule F E, Module.finrank F x = 1 → M.rk x = 1 := by rfl

/-- A $q$-matroid `M` has no loops if and only if its loop space `M.closure ⊥` is `⊥`. -/
theorem hasNoLoops_iff_closure_bot (M : QMatroid F E) :
    HasNoLoops M ↔ M.closure ⊥ = ⊥ := by
  refine ⟨fun h ↦ eq_bot_iff.mpr fun v hv ↦ ?_, fun h x hx1 ↦ ?_⟩
  · by_contra hv0
    have hm := (M.mem_closure_iff ⊥ v).mp hv
    rw [bot_sup_eq, M.rk_bot, h (F ∙ v) (finrank_span_singleton hv0)] at hm
    omega
  · have hxne : x ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hx1; omega
    obtain ⟨v, hvx, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hxne
    have hspan : (F ∙ v) = x := Submodule.eq_of_le_of_finrank_eq
      (span_le.mpr (Set.singleton_subset_iff.mpr hvx)) (by rw [finrank_span_singleton hv0, hx1])
    have hrkne : M.rk x ≠ 0 := fun hrk0 ↦ hv0 <| by
      rw [← Submodule.mem_bot (R := F), ← h, M.mem_closure_iff, bot_sup_eq, hspan, M.rk_bot]
      exact hrk0
    have hrkle : M.rk x ≤ 1 := hx1 ▸ M.rk_le_finrank x
    omega

/-- A $q$-matroid `M` has no loops if and only if `⊥` is a flat of `M`. -/
theorem hasNoLoops_iff_isFlat_bot (M : QMatroid F E) :
    HasNoLoops M ↔ M.IsFlat ⊥ := by
  rw [hasNoLoops_iff_closure_bot, ← M.toQPolymatroid_closure,
    ← M.toQPolymatroid.isFlat_iff_closure_eq, M.toQPolymatroid_isFlat_iff]

/-- Every uniform $q$-matroid `uniform F E k` of rank parameter `1 ≤ k` has no loops. -/
theorem hasNoLoops_uniform {k : ℕ} (hk : 1 ≤ k) : HasNoLoops (QMatroid.uniform F E k) :=
  fun x hx1 ↦ by rw [QMatroid.uniform_rk_apply, hx1]; omega

/-- The free $q$-matroid on `E` has no loops. -/
@[simp] theorem hasNoLoops_free : HasNoLoops (QMatroid.free F E) :=
  fun x hx1 ↦ by rw [QMatroid.free_rk_apply, hx1]

/-- The collection $\mathcal{N}_M(X)$ of codimension-`1` subspaces `H ≤ X` with strictly smaller
rank `M.rk H < M.rk X`. -/
def strictHypers (M : QMatroid F E) (X : Submodule F E) : Set (Submodule F E) :=
  {H : Submodule F E | H ≤ X ∧ Module.finrank F H + 1 = Module.finrank F X ∧ M.rk H < M.rk X}

theorem strictHypers_def (M : QMatroid F E) (X : Submodule F E) :
    strictHypers M X =
      {H : Submodule F E |
        H ≤ X ∧ Module.finrank F H + 1 = Module.finrank F X ∧ M.rk H < M.rk X} := by rfl

@[simp] theorem mem_strictHypers_iff (M : QMatroid F E) (X H : Submodule F E) :
    H ∈ strictHypers M X ↔
      H ≤ X ∧ Module.finrank F H + 1 = Module.finrank F X ∧ M.rk H < M.rk X := by rfl

private lemma rk_eq_or_eq_add_one_of_codim_one (M : QMatroid F E) {H X : Submodule F E}
    (hHX : H ≤ X) (hdim : Module.finrank F H + 1 = Module.finrank F X) :
    M.rk X = M.rk H ∨ M.rk X = M.rk H + 1 := by
  have := M.rk_mono hHX; have := M.rk_sub_le_rk_sup_add_finrank hHX; omega

private lemma exists_line_le_not_le_of_codim_one {H X : Submodule F E}
    (hdim : Module.finrank F H + 1 = Module.finrank F X) :
    ∃ a : Submodule F E, Module.finrank F a = 1 ∧ a ≤ X ∧ ¬ a ≤ H := by
  obtain ⟨v, hvX, hvH⟩ := IsConcreteLE.not_le_iff_exists.mp
    (fun hle : X ≤ H ↦ by have := Submodule.finrank_mono hle; omega)
  exact ⟨F ∙ v, finrank_span_singleton (fun h0 ↦ hvH (h0 ▸ H.zero_mem)),
    span_le.mpr (Set.singleton_subset_iff.mpr hvX),
    fun hle ↦ hvH (hle (mem_span_singleton_self v))⟩

/-- A subspace `X` of a $q$-matroid `M` is cyclic if and only if `strictHypers M X = ∅`. -/
theorem isCyclic_iff_strictHypers_eq_empty (M : QMatroid F E) (X : Submodule F E) :
    M.IsCyclic X ↔ strictHypers M X = ∅ := by
  rw [M.isCyclic_iff_forall_codim_one, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h H hmem ↦ ?_, fun h H hHX hdim ↦ ?_⟩
  · obtain ⟨hHX, hdim, hlt⟩ := (mem_strictHypers_iff M X H).mp hmem
    have heq := h H hHX hdim; omega
  · by_contra hne
    exact h H ((mem_strictHypers_iff M X H).mpr ⟨hHX, hdim, lt_of_le_of_ne (M.rk_mono hHX) hne⟩)

/-- Pointwise characterization of cyclic spaces in a strict convex combination of two loop-free
$q$-matroids: `X` is cyclic in `qMatroidConvComb M₁ M₂ w` (`0 < w < 1`) if and only if
`strictHypers M₁ X ∩ strictHypers M₂ X = ∅`. -/
theorem qMatroidConvComb_isCyclic_iff {M₁ M₂ : QMatroid F E}
    (h₁ : HasNoLoops M₁) (h₂ : HasNoLoops M₂) {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1)
    {hw0' : 0 ≤ w} {hw1' : w ≤ 1} (X : Submodule F E) :
    (qMatroidConvComb M₁ M₂ w hw0' hw1').IsCyclic X ↔
      strictHypers M₁ X ∩ strictHypers M₂ X = ∅ := by
  rw [QPolymatroid.isCyclic_def, Set.eq_empty_iff_forall_notMem]
  refine ⟨fun hcyc H hmem ↦ ?_, fun hinter H hHX hdim ↦ ?_⟩
  · obtain ⟨hHX, hdim, hlt₁⟩ := (mem_strictHypers_iff M₁ X H).mp hmem.1
    obtain ⟨_, _, hlt₂⟩ := (mem_strictHypers_iff M₂ X H).mp hmem.2
    have hr₁ : M₁.rk X = M₁.rk H + 1 := by
      rcases rk_eq_or_eq_add_one_of_codim_one M₁ hHX hdim with _ | _ <;> omega
    have hr₂ : M₂.rk X = M₂.rk H + 1 := by
      rcases rk_eq_or_eq_add_one_of_codim_one M₂ hHX hdim with _ | _ <;> omega
    have hdiff : (qMatroidConvComb M₁ M₂ w hw0' hw1').rk X -
        (qMatroidConvComb M₁ M₂ w hw0' hw1').rk H = 1 := by
      simp only [qMatroidConvComb_rk_apply, hr₁, hr₂, Nat.cast_add, Nat.cast_one]; ring
    rcases hcyc H hHX hdim with heq | ⟨_, a, ha1, _, _, hal⟩
    · linarith
    · have hra : (qMatroidConvComb M₁ M₂ w hw0' hw1').rk a = 1 := by
        simp only [qMatroidConvComb_rk_apply, h₁ a ha1, h₂ a ha1, Nat.cast_one]; ring
      linarith
  · rcases rk_eq_or_eq_add_one_of_codim_one M₁ hHX hdim with hr₁ | hr₁ <;>
      rcases rk_eq_or_eq_add_one_of_codim_one M₂ hHX hdim with hr₂ | hr₂
    · left; simp only [qMatroidConvComb_rk_apply, hr₁, hr₂]
    · right
      obtain ⟨a, ha1, haX, haH⟩ := exists_line_le_not_le_of_codim_one hdim
      have hdiff : (qMatroidConvComb M₁ M₂ w hw0' hw1').rk X -
          (qMatroidConvComb M₁ M₂ w hw0' hw1').rk H = 1 - w := by
        simp only [qMatroidConvComb_rk_apply, hr₁, hr₂, Nat.cast_add, Nat.cast_one]; ring
      have hra : (qMatroidConvComb M₁ M₂ w hw0' hw1').rk a = 1 := by
        simp only [qMatroidConvComb_rk_apply, h₁ a ha1, h₂ a ha1, Nat.cast_one]; ring
      exact ⟨by linarith, a, ha1, haX, haH, by linarith⟩
    · right
      obtain ⟨a, ha1, haX, haH⟩ := exists_line_le_not_le_of_codim_one hdim
      have hdiff : (qMatroidConvComb M₁ M₂ w hw0' hw1').rk X -
          (qMatroidConvComb M₁ M₂ w hw0' hw1').rk H = w := by
        simp only [qMatroidConvComb_rk_apply, hr₁, hr₂, Nat.cast_add, Nat.cast_one]; ring
      have hra : (qMatroidConvComb M₁ M₂ w hw0' hw1').rk a = 1 := by
        simp only [qMatroidConvComb_rk_apply, h₁ a ha1, h₂ a ha1, Nat.cast_one]; ring
      exact ⟨by linarith, a, ha1, haX, haH, by linarith⟩
    · exfalso
      exact hinter H ⟨(mem_strictHypers_iff M₁ X H).mpr ⟨hHX, hdim, by omega⟩,
        (mem_strictHypers_iff M₂ X H).mpr ⟨hHX, hdim, by omega⟩⟩

/-- Cyclic-space characterization for any strict convex combination of two loop-free $q$-matroids.
-/
theorem IsStrictConvCombOf.isCyclic_iff_of_hasNoLoops {M : QPolymatroid F E}
    {M₁ M₂ : QMatroid F E} (h₁ : HasNoLoops M₁) (h₂ : HasNoLoops M₂)
    (hM : IsStrictConvCombOf M M₁.toQPolymatroid M₂.toQPolymatroid) (X : Submodule F E) :
    M.IsCyclic X ↔ strictHypers M₁ X ∩ strictHypers M₂ X = ∅ := by
  rcases hM with ⟨w, hw0, hw1, _, _, rfl⟩
  exact qMatroidConvComb_isCyclic_iff h₁ h₂ hw0 hw1 X

/-- For loop-free $q$-matroids `M₁` and `M₂`, `X` is cyclic in every strict convex combination of
`M₁` and `M₂` if and only if `strictHypers M₁ X ∩ strictHypers M₂ X = ∅`. -/
theorem forall_isStrictConvCombOf_isCyclic_iff {M₁ M₂ : QMatroid F E}
    (h₁ : HasNoLoops M₁) (h₂ : HasNoLoops M₂) (X : Submodule F E) :
    (∀ M : QPolymatroid F E,
        IsStrictConvCombOf M M₁.toQPolymatroid M₂.toQPolymatroid → M.IsCyclic X) ↔
      strictHypers M₁ X ∩ strictHypers M₂ X = ∅ := by
  refine ⟨fun hall ↦ ?_, fun hinter _ hM ↦ (hM.isCyclic_iff_of_hasNoLoops h₁ h₂ X).mpr hinter⟩
  have hhalf := isStrictConvCombOf_qMatroidConvComb M₁ M₂ (w := 1 / 2) (by norm_num) (by norm_num)
    (hw0' := by norm_num) (hw1' := by norm_num)
  exact (hhalf.isCyclic_iff_of_hasNoLoops h₁ h₂ X).mp (hall _ hhalf)

/-- Every cyclic space of either loop-free $q$-matroid `M₁` or `M₂` is cyclic in every strict
convex combination of `M₁` and `M₂`. -/
theorem IsStrictConvCombOf.isCyclic_of_hasNoLoops_of_or {M : QPolymatroid F E}
    {M₁ M₂ : QMatroid F E} (h₁ : HasNoLoops M₁) (h₂ : HasNoLoops M₂)
    (hM : IsStrictConvCombOf M M₁.toQPolymatroid M₂.toQPolymatroid) {X : Submodule F E}
    (hX : M₁.IsCyclic X ∨ M₂.IsCyclic X) :
    M.IsCyclic X := by
  rw [hM.isCyclic_iff_of_hasNoLoops h₁ h₂ X]
  rcases hX with hc₁ | hc₂
  · rw [(isCyclic_iff_strictHypers_eq_empty M₁ X).mp hc₁, Set.empty_inter]
  · rw [(isCyclic_iff_strictHypers_eq_empty M₂ X).mp hc₂, Set.inter_empty]

/-- If `M₂` has no loops and the loop space `L = M₁.closure ⊥` of `M₁` is not cyclic in `M₂`, then
`L` is cyclic in `M₁` yet fails to be cyclic in any strict convex combination of `M₁` and `M₂`. -/
theorem not_isCyclic_closure_bot_of_hasNoLoops {M : QPolymatroid F E} {M₁ M₂ : QMatroid F E}
    (h₂ : HasNoLoops M₂) (hnot : ¬ M₂.IsCyclic (M₁.closure ⊥))
    (hM : IsStrictConvCombOf M M₁.toQPolymatroid M₂.toQPolymatroid) :
    M₁.IsCyclic (M₁.closure ⊥) ∧ ¬ M.IsCyclic (M₁.closure ⊥) := by
  set L := M₁.closure ⊥
  have hrL : M₁.rk L = 0 := by
    have hc : M₁.toQPolymatroid.rk (M₁.toQPolymatroid.closure ⊥) = 0 := by
      rw [M₁.toQPolymatroid.rk_closure, M₁.toQPolymatroid.rk_bot]
    rw [M₁.toQPolymatroid_closure, M₁.toQPolymatroid_rk] at hc; exact_mod_cast hc
  refine ⟨(M₁.isCyclic_iff_forall_codim_one L).mpr fun H hHL _ ↦ by
    have := M₁.rk_mono hHL; omega, fun hcycM ↦ ?_⟩
  rcases hM with ⟨w, hw0, hw1, hw0', hw1', rfl⟩
  rw [QPolymatroid.isCyclic_def] at hcycM
  obtain ⟨H, hHmem⟩ := Set.nonempty_iff_ne_empty.mpr fun he ↦
    hnot ((isCyclic_iff_strictHypers_eq_empty M₂ L).mpr he)
  obtain ⟨hHL, hdim, hlt₂⟩ := (mem_strictHypers_iff M₂ L H).mp hHmem
  have hr₂ : M₂.rk L = M₂.rk H + 1 := by
    rcases rk_eq_or_eq_add_one_of_codim_one M₂ hHL hdim with _ | _ <;> omega
  have hrH₁ : M₁.rk H = 0 := Nat.eq_zero_of_le_zero (hrL ▸ M₁.rk_mono hHL)
  have hdiff : (M₁.toQPolymatroid.convComb M₂.toQPolymatroid w hw0' hw1').rk L -
      (M₁.toQPolymatroid.convComb M₂.toQPolymatroid w hw0' hw1').rk H = 1 - w := by
    simp only [QPolymatroid.convComb_rk_apply, QMatroid.toQPolymatroid_rk, hrL, hrH₁, hr₂,
      Nat.cast_zero, Nat.cast_add, Nat.cast_one]; ring
  rcases hcycM H hHL hdim with heq | ⟨_, a, ha1, haL, _, hal⟩
  · linarith
  · have hra₁ : M₁.rk a = 0 := Nat.eq_zero_of_le_zero (hrL ▸ M₁.rk_mono haL)
    have hra : (M₁.toQPolymatroid.convComb M₂.toQPolymatroid w hw0' hw1').rk a = 1 - w := by
      simp only [QPolymatroid.convComb_rk_apply, QMatroid.toQPolymatroid_rk, hra₁, h₂ a ha1,
        Nat.cast_zero, Nat.cast_one]; ring
    linarith

/-- Rank-`1` $q$-matroid on `Fin 2 → ZMod 2` induced by coordinate projection onto index `1`. -/
noncomputable def loopProjZMod2 : QMatroid (ZMod 2) (Fin 2 → ZMod 2) where
  rk V := Module.finrank (ZMod 2) (V.map (LinearMap.proj 1))
  rk_le_finrank V := Submodule.finrank_map_le (LinearMap.proj 1) V
  rk_mono _ _ hVW := Submodule.finrank_mono (Submodule.map_mono hVW)
  rk_submodular V W := by
    have hsup : (V ⊔ W).map (LinearMap.proj 1) =
        V.map (LinearMap.proj 1) ⊔ W.map (LinearMap.proj 1) :=
      Submodule.map_sup V W (LinearMap.proj 1)
    have hinf := Submodule.finrank_mono
      (Submodule.map_inf_le (LinearMap.proj 1) (p := V) (q := W))
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
      (V.map (LinearMap.proj 1)) (W.map (LinearMap.proj 1))
    change Module.finrank (ZMod 2) ((V ⊔ W).map (LinearMap.proj 1)) +
      Module.finrank (ZMod 2) ((V ⊓ W).map (LinearMap.proj 1)) ≤
      Module.finrank (ZMod 2) (V.map (LinearMap.proj 1)) +
      Module.finrank (ZMod 2) (W.map (LinearMap.proj 1))
    rw [hsup]; omega

/-- The `1`-dimensional subspace `(ZMod 2) ∙ ![1, 0]` of `Fin 2 → ZMod 2`. -/
def loopLineZMod2 : Submodule (ZMod 2) (Fin 2 → ZMod 2) :=
  (ZMod 2) ∙ (![1, 0] : Fin 2 → ZMod 2)

/-- Concrete counterexample on `Fin 2 → ZMod 2` showing loop-freeness cannot be dropped: `L` is the
`1`-dimensional loop space of `loopProjZMod2` (hence cyclic in `loopProjZMod2`), `free` has no
loops with `L` non-cyclic, and `L` fails to be cyclic in `(1/2) loopProjZMod2 + (1/2) free`. -/
theorem loopProjZMod2_half_free_counterexample :
    let M₁ := loopProjZMod2
    let M₂ := QMatroid.free (ZMod 2) (Fin 2 → ZMod 2)
    let L := loopLineZMod2
    let M := qMatroidRatConvComb M₁ M₂ (1 / 2) (by norm_num) (by norm_num)
    Module.finrank (ZMod 2) L = 1 ∧ M₁.closure ⊥ = L ∧ M₁.IsCyclic L ∧
      HasNoLoops M₂ ∧ ¬ M₂.IsCyclic L ∧ ¬ M.IsCyclic L := by
  intro M₁ M₂ L M
  have he0 : (![1, 0] : Fin 2 → ZMod 2) ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp at h0
  have hdimL : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton he0
  have hrkL : M₁.rk L = 0 := by
    have hmap : L.map (LinearMap.proj 1) = ⊥ := eq_bot_iff.mpr fun y hy ↦ by
      rcases Submodule.mem_map.mp hy with ⟨x, hx, hy⟩
      rcases mem_span_singleton.mp hx with ⟨c, rfl⟩
      subst hy; simp
    change Module.finrank (ZMod 2) (L.map (LinearMap.proj 1)) = 0
    rw [hmap, finrank_bot]
  have hcl : M₁.closure ⊥ = L := by
    refine le_antisymm (fun x hx ↦ ?_) fun x hx ↦ ?_
    · have hm := (M₁.mem_closure_iff ⊥ x).mp hx
      rw [bot_sup_eq, M₁.rk_bot] at hm
      have hx1 : x 1 = 0 := by
        by_contra hx1
        have htop : ((ZMod 2) ∙ x).map (LinearMap.proj 1) = ⊤ := eq_top_iff.mpr fun y _ ↦
          ⟨(y * (x 1)⁻¹) • x, mem_span_singleton.mpr ⟨y * (x 1)⁻¹, rfl⟩, by
            simp [mul_assoc, inv_mul_cancel₀ hx1]⟩
        change Module.finrank (ZMod 2) (((ZMod 2) ∙ x).map (LinearMap.proj 1)) = 0 at hm
        rw [htop, finrank_top, Module.finrank_self] at hm; omega
      refine mem_span_singleton.mpr ⟨x 0, ?_⟩
      ext i; fin_cases i <;> simp [hx1]
    · rw [M₁.mem_closure_iff, bot_sup_eq, M₁.rk_bot]
      exact Nat.eq_zero_of_le_zero
        (hrkL ▸ M₁.rk_mono (span_le.mpr (Set.singleton_subset_iff.mpr hx)))
  have hnotCyc₂ : ¬ M₂.IsCyclic L := fun hall ↦ by
    have h01 := (M₂.isCyclic_iff_forall_codim_one L).mp hall ⊥ bot_le (by rw [finrank_bot, hdimL])
    rw [QMatroid.free_rk_apply, QMatroid.free_rk_apply, finrank_bot, hdimL] at h01; omega
  have hstrict := isStrictConvCombOf_qMatroidRatConvComb M₁ M₂ (q := 1 / 2)
    (by norm_num) (by norm_num) (hq0' := by norm_num) (hq1' := by norm_num)
  have hrem := not_isCyclic_closure_bot_of_hasNoLoops hasNoLoops_free (hcl ▸ hnotCyc₂) hstrict
  rw [hcl] at hrem
  exact ⟨hdimL, hcl, hrem.1, hasNoLoops_free, hnotCyc₂, hrem.2⟩

/-- Cyclic-flat characterization for any strict convex combination of two loop-free $q$-matroids.
-/
theorem IsStrictConvCombOf.isCyclicFlat_iff_of_hasNoLoops {M : QPolymatroid F E}
    {M₁ M₂ : QMatroid F E} (h₁ : HasNoLoops M₁) (h₂ : HasNoLoops M₂)
    (hM : IsStrictConvCombOf M M₁.toQPolymatroid M₂.toQPolymatroid) (X : Submodule F E) :
    M.IsCyclicFlat X ↔
      M₁.toQPolymatroid.clLines X ∩ M₂.toQPolymatroid.clLines X =
        {x : Submodule F E | Module.finrank F x = 1 ∧ x ≤ X} ∧
      strictHypers M₁ X ∩ strictHypers M₂ X = ∅ := by
  rw [QPolymatroid.isCyclicFlat_def, hM.isFlat_iff X, hM.isCyclic_iff_of_hasNoLoops h₁ h₂ X]

/-- Every cyclic flat of either loop-free $q$-matroid `M₁` or `M₂` is a cyclic flat of any strict
convex combination of `M₁` and `M₂`. -/
theorem IsStrictConvCombOf.isCyclicFlat_of_hasNoLoops_of_or {M : QPolymatroid F E}
    {M₁ M₂ : QMatroid F E} (h₁ : HasNoLoops M₁) (h₂ : HasNoLoops M₂)
    (hM : IsStrictConvCombOf M M₁.toQPolymatroid M₂.toQPolymatroid) {X : Submodule F E}
    (hX : M₁.IsCyclicFlat X ∨ M₂.IsCyclicFlat X) :
    M.IsCyclicFlat X := by
  rw [QPolymatroid.isCyclicFlat_def]
  rcases hX with hcf₁ | hcf₂
  · rw [← M₁.toQPolymatroid_isCyclicFlat_iff, QPolymatroid.isCyclicFlat_def,
      M₁.toQPolymatroid_isFlat_iff, M₁.toQPolymatroid_isCyclic_iff] at hcf₁
    exact ⟨hM.isFlat_of_qMatroid_or (Or.inl hcf₁.1),
      hM.isCyclic_of_hasNoLoops_of_or h₁ h₂ (Or.inl hcf₁.2)⟩
  · rw [← M₂.toQPolymatroid_isCyclicFlat_iff, QPolymatroid.isCyclicFlat_def,
      M₂.toQPolymatroid_isFlat_iff, M₂.toQPolymatroid_isCyclic_iff] at hcf₂
    exact ⟨hM.isFlat_of_qMatroid_or (Or.inr hcf₂.1),
      hM.isCyclic_of_hasNoLoops_of_or h₁ h₂ (Or.inr hcf₂.2)⟩

/-- An embedded $q$-matroid `M.toQPolymatroid` is full iff `HasNoLoops M` and `M.IsCyclic ⊤`. -/
@[simp] theorem toQPolymatroid_isFull_iff (M : QMatroid F E) :
    M.toQPolymatroid.IsFull ↔ HasNoLoops M ∧ M.IsCyclic ⊤ := by
  rw [QPolymatroid.isFull_def, M.toQPolymatroid_isFlat_iff, M.toQPolymatroid_isCyclic_iff,
    hasNoLoops_iff_isFlat_bot]

/-- If `M₁` is full and `M₂` has no loops, then every strict convex combination of `M₁` and `M₂`
is full. -/
theorem IsStrictConvCombOf.isFull_of_isFull_left {M : QPolymatroid F E} {M₁ M₂ : QMatroid F E}
    (h₁ : M₁.toQPolymatroid.IsFull) (h₂ : HasNoLoops M₂)
    (hM : IsStrictConvCombOf M M₁.toQPolymatroid M₂.toQPolymatroid) :
    M.IsFull := by
  obtain ⟨hnoloops₁, hcyc₁⟩ := (toQPolymatroid_isFull_iff M₁).mp h₁
  rw [QPolymatroid.isFull_def]
  exact ⟨hM.isFlat_of_qMatroid_or (Or.inl ((hasNoLoops_iff_isFlat_bot M₁).mp hnoloops₁)),
    hM.isCyclic_of_hasNoLoops_of_or hnoloops₁ h₂ (Or.inl hcyc₁)⟩

/-- Symmetric fullness preservation when `M₁` has no loops and `M₂` is full. -/
theorem IsStrictConvCombOf.isFull_of_isFull_right {M : QPolymatroid F E} {M₁ M₂ : QMatroid F E}
    (h₁ : HasNoLoops M₁) (h₂ : M₂.toQPolymatroid.IsFull)
    (hM : IsStrictConvCombOf M M₁.toQPolymatroid M₂.toQPolymatroid) :
    M.IsFull :=
  hM.symm.isFull_of_isFull_left h₂ h₁

end CyclicSpaces

/-! ### 4. $\mu$-Independent Spaces and Principal Denominator -/

section MuIndependence

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

private lemma isCircuit_rk_add_one_eq_finrank {M : QMatroid F E} {C : Submodule F E}
    (hC : M.IsCircuit C) : M.rk C + 1 = Module.finrank F C := by
  have hne : C ≠ ⊥ := fun hbot ↦ M.not_isCircuit_bot (hbot ▸ hC)
  have hpos : 0 < Module.finrank F C := Nat.pos_of_ne_zero fun h0 ↦ hne (finrank_eq_zero.mp h0)
  obtain ⟨D, hDC, hdimD⟩ :=
    Submodule.exists_le_and_finrank_eq C (by omega : Module.finrank F C - 1 ≤ Module.finrank F C)
  have hlt : D < C := lt_of_le_of_ne hDC fun heq ↦ by rw [heq] at hdimD; omega
  have := (hC.2 D hlt).rk_eq_finrank
  have := (M.isDep_iff_rk_lt_finrank C).mp hC.1
  have := M.rk_mono hDC
  omega

private lemma den_dvd_of_natCast_mul_eq_intCast {q : ℚ} {m : ℕ} {z : ℤ}
    (h : (m : ℚ) * q = (z : ℚ)) : q.den ∣ m := by
  have hmul : (m : ℚ) * (q * (q.den : ℚ)) = (z : ℚ) * (q.den : ℚ) := by
    calc (m : ℚ) * (q * (q.den : ℚ)) = ((m : ℚ) * q) * (q.den : ℚ) := by ring
      _ = (z : ℚ) * (q.den : ℚ) := by rw [h]
  rw [Rat.mul_den_eq_num] at hmul
  have hint : (m : ℤ) * q.num = z * (q.den : ℤ) := by exact_mod_cast hmul
  have hnat : m * q.num.natAbs = z.natAbs * q.den := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hint
  exact q.reduced.symm.dvd_of_dvd_mul_right ⟨z.natAbs, by linarith⟩

/-- For distinct $q$-matroids `M₁ ≠ M₂` and rational `0 < q < 1`, if `qMatroidRatConvComb M₁ M₂ q`
admits a `1`-dimensional strong independent subspace, then `q.den` is its principal denominator. -/
theorem qMatroidRatConvComb_isPrincipalDenominator_den {M₁ M₂ : QMatroid F E} (hne : M₁ ≠ M₂)
    {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1) {hq0' : 0 ≤ q} {hq1' : q ≤ 1}
    (hex : ∃ x : Submodule F E,
      Module.finrank F x = 1 ∧ (qMatroidRatConvComb M₁ M₂ q hq0' hq1').IsStrongIndep x) :
    (qMatroidRatConvComb M₁ M₂ q hq0' hq1').IsPrincipalDenominator (q.den : ℚ) := by
  rw [QPolymatroid.isPrincipalDenominator_def]
  refine ⟨qMatroidRatConvComb_isDenominator_den M₁ M₂ q hq0.le hq1.le, fun ν hν ↦ ?_⟩
  obtain ⟨m, hm1, rfl⟩ := hν.exists_nat_of_exists_isStrongIndep hex
  have hdiff : ∃ X : Submodule F E, ¬ (M₁.IsIndep X ↔ M₂.IsIndep X) := by
    by_contra hall; push Not at hall; exact hne (QMatroid.ext_of_isIndep_iff hall)
  obtain ⟨X, hX⟩ := hdiff
  have hor : (M₁.IsIndep X ∧ M₂.IsDep X) ∨ (M₂.IsIndep X ∧ M₁.IsDep X) := by
    by_cases h1 : M₁.IsIndep X
    · exact Or.inl ⟨h1, fun h2 ↦ hX ⟨fun _ ↦ h2, fun _ ↦ h1⟩⟩
    · exact Or.inr ⟨by_contra fun h2 ↦ hX ⟨fun h ↦ absurd h h1, fun h ↦ absurd h h2⟩, h1⟩
  have hdvd : q.den ∣ m := by
    rcases hor with ⟨hI₁, hD₂⟩ | ⟨hI₂, hD₁⟩
    · obtain ⟨C, hCX, hC₂⟩ := hD₂.exists_isCircuit_le
      have hCrk : M₁.rk C = M₂.rk C + 1 := by
        have := (hI₁.mono hCX).rk_eq_finrank; have := isCircuit_rk_add_one_eq_finrank hC₂; omega
      obtain ⟨k, hk⟩ := ((QPolymatroid.isDenominator_def _ _).mp hν).2 C
      have hkR : (m : ℝ) * ((q : ℝ) * ((M₂.rk C : ℝ) + 1) +
          (1 - (q : ℝ)) * (M₂.rk C : ℝ)) = (k : ℝ) := by
        simpa [qMatroidRatConvComb_rk_apply, hCrk] using hk
      have hR : (((m : ℚ) * q : ℚ) : ℝ) =
          ((((k : ℤ) - (m : ℤ) * (M₂.rk C : ℤ) : ℤ) : ℚ) : ℝ) := by
        push_cast; linarith
      exact den_dvd_of_natCast_mul_eq_intCast (Rat.cast_injective (α := ℝ) hR)
    · obtain ⟨C, hCX, hC₁⟩ := hD₁.exists_isCircuit_le
      have hCrk : M₂.rk C = M₁.rk C + 1 := by
        have := (hI₂.mono hCX).rk_eq_finrank; have := isCircuit_rk_add_one_eq_finrank hC₁; omega
      obtain ⟨k, hk⟩ := ((QPolymatroid.isDenominator_def _ _).mp hν).2 C
      have hkR : (m : ℝ) * ((q : ℝ) * (M₁.rk C : ℝ) +
          (1 - (q : ℝ)) * ((M₁.rk C : ℝ) + 1)) = (k : ℝ) := by
        simpa [qMatroidRatConvComb_rk_apply, hCrk] using hk
      have hR : (((m : ℚ) * q : ℚ) : ℝ) =
          ((((m : ℤ) * (M₁.rk C : ℤ) + (m : ℤ) - (k : ℤ) : ℤ) : ℚ) : ℝ) := by
        push_cast; linarith
      exact den_dvd_of_natCast_mul_eq_intCast (Rat.cast_injective (α := ℝ) hR)
  exact_mod_cast Nat.le_of_dvd (by omega) hdvd

/-- For any integer representation `q = a / μ` with `1 ≤ a < μ`, every subspace independent in
either `M₁` or `M₂` is `μ`-independent in `qMatroidRatConvComb M₁ M₂ q`. -/
theorem qMatroidRatConvComb_isMuIndep_of_eq_div {M₁ M₂ : QMatroid F E} {q : ℚ}
    {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {a μ : ℕ} (ha : 1 ≤ a) (haμ : a < μ)
    (hq : q = (a : ℚ) / (μ : ℚ)) {X : Submodule F E} (hX : M₁.IsIndep X ∨ M₂.IsIndep X) :
    (qMatroidRatConvComb M₁ M₂ q hq0 hq1).IsMuIndep (μ : ℚ) X := by
  rw [QPolymatroid.isMuIndep_def]; intro Y hYX
  have hμR : (0 : ℝ) < (μ : ℝ) := by exact_mod_cast (by omega : 0 < μ)
  have hqR : (q : ℝ) = (a : ℝ) / (μ : ℝ) := by
    rw [hq, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  simp only [qMatroidRatConvComb_rk_apply, Rat.cast_natCast]
  rcases hX with h₁ | h₂
  · have hY₁ : M₁.rk Y = Module.finrank F Y := (h₁.mono hYX).rk_eq_finrank
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hle : (Module.finrank F Y : ℝ) / (μ : ℝ) ≤ (q : ℝ) * (Module.finrank F Y : ℝ) := by
      rw [hqR, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (by nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank F Y)]) hμR.le
    have hnonneg₂ : 0 ≤ (1 - (q : ℝ)) * (M₂.rk Y : ℝ) :=
      mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hq1)) (Nat.cast_nonneg _)
    rw [hY₁]; linarith
  · have hY₂ : M₂.rk Y = Module.finrank F Y := (h₂.mono hYX).rk_eq_finrank
    have hba : (1 : ℝ) ≤ (μ : ℝ) - (a : ℝ) := by
      have hcast : (a : ℝ) + 1 ≤ (μ : ℝ) := by exact_mod_cast (haμ : a + 1 ≤ μ)
      linarith
    have hle : (Module.finrank F Y : ℝ) / (μ : ℝ) ≤ (1 - (q : ℝ)) * (Module.finrank F Y : ℝ) := by
      rw [hqR, one_sub_div hμR.ne', div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (by nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank F Y)]) hμR.le
    have hnonneg₁ : 0 ≤ (q : ℝ) * (M₁.rk Y : ℝ) :=
      mul_nonneg (by exact_mod_cast hq0) (Nat.cast_nonneg _)
    rw [hY₂]; linarith

/-- For `0 < q < 1` and `μ = q.den`, every subspace independent in either `M₁` or `M₂` is
`μ`-independent in `qMatroidRatConvComb M₁ M₂ q`. -/
theorem qMatroidRatConvComb_isMuIndep_den {M₁ M₂ : QMatroid F E} {q : ℚ}
    (hq0 : 0 < q) (hq1 : q < 1) {hq0' : 0 ≤ q} {hq1' : q ≤ 1} {X : Submodule F E}
    (hX : M₁.IsIndep X ∨ M₂.IsIndep X) :
    (qMatroidRatConvComb M₁ M₂ q hq0' hq1').IsMuIndep (q.den : ℚ) X := by
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq0
  have hnum_eq : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos.le
  have ha_lt : q.num.toNat < q.den := by
    have hmul : q * (q.den : ℚ) < 1 * (q.den : ℚ) :=
      mul_lt_mul_of_pos_right hq1 (by exact_mod_cast q.den_pos)
    rwa [Rat.mul_den_eq_num, one_mul, ← hnum_eq, Int.cast_natCast, Nat.cast_lt] at hmul
  have hqeq : q = (q.num.toNat : ℚ) / (q.den : ℚ) := by
    have hnum_q : (q.num.toNat : ℚ) = (q.num : ℚ) := by exact_mod_cast hnum_eq
    rw [hnum_q, Rat.num_div_den]
  exact qMatroidRatConvComb_isMuIndep_of_eq_div (by omega) ha_lt hqeq hX

/-- For `q = a / μ` with `1 ≤ a < μ`, every `μ`-dependent subspace of `qMatroidRatConvComb M₁ M₂ q`
is dependent in both `M₁` and `M₂`. -/
theorem qMatroidRatConvComb_isMuDep_imp_isDep_of_eq_div {M₁ M₂ : QMatroid F E} {q : ℚ}
    {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {a μ : ℕ} (ha : 1 ≤ a) (haμ : a < μ)
    (hq : q = (a : ℚ) / (μ : ℚ)) {X : Submodule F E}
    (hdep : (qMatroidRatConvComb M₁ M₂ q hq0 hq1).IsMuDep (μ : ℚ) X) :
    M₁.IsDep X ∧ M₂.IsDep X := by
  rw [QPolymatroid.isMuDep_def] at hdep
  exact ⟨fun h₁ ↦ hdep (qMatroidRatConvComb_isMuIndep_of_eq_div ha haμ hq (Or.inl h₁)),
    fun h₂ ↦ hdep (qMatroidRatConvComb_isMuIndep_of_eq_div ha haμ hq (Or.inr h₂))⟩

/-- Every `q.den`-dependent subspace of `qMatroidRatConvComb M₁ M₂ q` (`0 < q < 1`) is dependent in
both `M₁` and `M₂`. -/
theorem qMatroidRatConvComb_isMuDep_den_imp_isDep {M₁ M₂ : QMatroid F E} {q : ℚ}
    (hq0 : 0 < q) (hq1 : q < 1) {hq0' : 0 ≤ q} {hq1' : q ≤ 1} {X : Submodule F E}
    (hdep : (qMatroidRatConvComb M₁ M₂ q hq0' hq1').IsMuDep (q.den : ℚ) X) :
    M₁.IsDep X ∧ M₂.IsDep X := by
  rw [QPolymatroid.isMuDep_def] at hdep
  exact ⟨fun h₁ ↦ hdep (qMatroidRatConvComb_isMuIndep_den hq0 hq1 (Or.inl h₁)),
    fun h₂ ↦ hdep (qMatroidRatConvComb_isMuIndep_den hq0 hq1 (Or.inr h₂))⟩

/-- For `q = a / μ` with `1 ≤ a < μ`, any circuit of `M₁` or `M₂` that is `μ`-dependent in
`qMatroidRatConvComb M₁ M₂ q` is a `μ`-circuit of `qMatroidRatConvComb M₁ M₂ q`. -/
theorem qMatroidRatConvComb_isMuCircuit_of_eq_div {M₁ M₂ : QMatroid F E} {q : ℚ}
    {hq0 : 0 ≤ q} {hq1 : q ≤ 1} {a μ : ℕ} (ha : 1 ≤ a) (haμ : a < μ)
    (hq : q = (a : ℚ) / (μ : ℚ)) {X : Submodule F E}
    (hcirc : M₁.IsCircuit X ∨ M₂.IsCircuit X)
    (hdep : (qMatroidRatConvComb M₁ M₂ q hq0 hq1).IsMuDep (μ : ℚ) X) :
    (qMatroidRatConvComb M₁ M₂ q hq0 hq1).IsMuCircuit (μ : ℚ) X := by
  rw [QPolymatroid.isMuCircuit_def]
  refine ⟨hdep, fun Y hYX ↦ ?_⟩
  rcases hcirc with hc₁ | hc₂
  · exact qMatroidRatConvComb_isMuIndep_of_eq_div ha haμ hq (Or.inl (hc₁.2 Y hYX))
  · exact qMatroidRatConvComb_isMuIndep_of_eq_div ha haμ hq (Or.inr (hc₂.2 Y hYX))

/-- Any circuit of `M₁` or `M₂` that is `q.den`-dependent in `qMatroidRatConvComb M₁ M₂ q`
(`0 < q < 1`) is a `q.den`-circuit of `qMatroidRatConvComb M₁ M₂ q`. -/
theorem qMatroidRatConvComb_isMuCircuit_den_of_isCircuit {M₁ M₂ : QMatroid F E} {q : ℚ}
    (hq0 : 0 < q) (hq1 : q < 1) {hq0' : 0 ≤ q} {hq1' : q ≤ 1} {X : Submodule F E}
    (hcirc : M₁.IsCircuit X ∨ M₂.IsCircuit X)
    (hdep : (qMatroidRatConvComb M₁ M₂ q hq0' hq1').IsMuDep (q.den : ℚ) X) :
    (qMatroidRatConvComb M₁ M₂ q hq0' hq1').IsMuCircuit (q.den : ℚ) X := by
  rw [QPolymatroid.isMuCircuit_def]
  refine ⟨hdep, fun Y hYX ↦ ?_⟩
  rcases hcirc with hc₁ | hc₂
  · exact qMatroidRatConvComb_isMuIndep_den hq0 hq1 (Or.inl (hc₁.2 Y hYX))
  · exact qMatroidRatConvComb_isMuIndep_den hq0 hq1 (Or.inr (hc₂.2 Y hYX))

/-- Rational convex combination `(1 / 3) U_{1,3}(2) + (2 / 3) U_{2,3}(2)` on `Fin 3 → ZMod 2`. -/
noncomputable def thirdUniformOneTwoZMod2 : QPolymatroid (ZMod 2) (Fin 3 → ZMod 2) :=
  qMatroidRatConvComb
    (QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 1)
    (QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 2)
    (1 / 3) (by norm_num) (by norm_num)

/-- `thirdUniformOneTwoZMod2` has principal denominator `3`. -/
theorem thirdUniformOneTwoZMod2_isPrincipalDenominator_three :
    thirdUniformOneTwoZMod2.IsPrincipalDenominator 3 := by
  have hne : QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 1 ≠
      QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 2 := fun heq ↦ by
    have hr := congrArg QMatroid.rank heq; simp at hr
  let x : Submodule (ZMod 2) (Fin 3 → ZMod 2) := (ZMod 2) ∙ (![1, 0, 0] : Fin 3 → ZMod 2)
  have hx0 : (![1, 0, 0] : Fin 3 → ZMod 2) ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp at h0
  have hxdim : Module.finrank (ZMod 2) x = 1 := finrank_span_singleton hx0
  have hxind : thirdUniformOneTwoZMod2.IsStrongIndep x := by
    rw [QPolymatroid.isStrongIndep_def, thirdUniformOneTwoZMod2, qMatroidRatConvComb_rk_apply,
      QMatroid.uniform_rk_apply, QMatroid.uniform_rk_apply, hxdim]; norm_num
  have hprin := qMatroidRatConvComb_isPrincipalDenominator_den hne
    (q := 1 / 3) (by norm_num) (by norm_num) ⟨x, hxdim, hxind⟩
  have hden : ((1 / 3 : ℚ).den : ℚ) = 3 := by simp [Rat.den_inv]
  rwa [hden] at hprin

/-- `thirdUniformOneTwoZMod2` is a full $q$-polymatroid. -/
theorem thirdUniformOneTwoZMod2_isFull : thirdUniformOneTwoZMod2.IsFull := by
  have hfull₁ : (QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 1).toQPolymatroid.IsFull := by
    rw [toQPolymatroid_isFull_iff]
    refine ⟨hasNoLoops_uniform le_rfl, (QMatroid.isCyclic_iff_forall_codim_one _ _).mpr ?_⟩
    intro H _ hdim
    rw [finrank_top, Module.finrank_fin_fun] at hdim
    rw [QMatroid.uniform_rk_apply, QMatroid.uniform_rk_apply, finrank_top, Module.finrank_fin_fun]
    omega
  exact (isStrictConvCombOf_qMatroidRatConvComb _ _ (by norm_num)
    (by norm_num)).isFull_of_isFull_left hfull₁ (hasNoLoops_uniform (by omega))

/-- The ambient space `⊤` of `Fin 3 → ZMod 2` is dependent in both `U_{1,3}(2)` and `U_{2,3}(2)`
yet `3`-independent in `thirdUniformOneTwoZMod2`, witnessing strictness of the inclusion
`IsMuIndep ⊇ IsIndep₁ ∪ IsIndep₂`. -/
theorem thirdUniformOneTwoZMod2_top_isMuIndep_not_isIndep :
    ¬ (QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 1).IsIndep ⊤ ∧
      ¬ (QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 2).IsIndep ⊤ ∧
      thirdUniformOneTwoZMod2.IsMuIndep 3 ⊤ := by
  refine ⟨?_, ?_, (QPolymatroid.isMuIndep_def _ _ _).mpr fun J _ ↦ ?_⟩
  · rw [QMatroid.uniform_isIndep_iff, finrank_top, Module.finrank_fin_fun]; omega
  · rw [QMatroid.uniform_isIndep_iff, finrank_top, Module.finrank_fin_fun]; omega
  · have hle : Module.finrank (ZMod 2) J ≤ 3 := by
      have h := Submodule.finrank_le J; rwa [Module.finrank_fin_fun] at h
    simp only [thirdUniformOneTwoZMod2, qMatroidRatConvComb_rk_apply, QMatroid.uniform_rk_apply]
    interval_cases hdim : Module.finrank (ZMod 2) J <;> norm_num

end MuIndependence

end Papers.arxiv_2505_08018

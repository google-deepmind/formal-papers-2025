module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aamir Farooq, Rewayat Khan, Uzma Rani, M. Tariq Rahim, "Rigorous Perturbation Bounds for the QX
Decomposition for Centrosymmetric Matrices", arXiv:2502.04698 (v1),
https://arxiv.org/abs/2502.04698 (DOI: 10.1080/03081087.2025.2464652). Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FloatingPoint.MatrixError
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Mixed, Componentwise, and Involution-Structured Condition Numbers

This module formalizes the Xie–Li–Jin entrywise vector/matrix division, componentwise relative
distance, componentwise relative perturbation ball, the Cucker–Diao–Wei mixed and componentwise
condition numbers, their closed-form Fréchet derivative representations, and their structured
involution-subspace counterparts for perturbations restricted to the fixed-point subspace of an
involutive coordinate permutation (such as vectorized centrosymmetric matrix perturbations).

## Main declarations

* `vecAbs`, `entrywiseDiv`, `matrixEntrywiseDiv`: entrywise vector absolute
  value and Xie–Li–Jin entrywise division (`x i / y i` when `y i ≠ 0`, `x i` when `y i = 0`),
  compatible with `Matrix.entryAbs`, `Matrix.vec`, and `Matrix.maxNorm`.
* `compDist`, `compRelBall`: componentwise distance `‖entrywiseDiv (x - y) y‖` and
  componentwise relative perturbation ball `{a | ∀ i, |a i - x i| ≤ ε * |x i|}`.
* `mixedCondQuotSup`, `compCondQuotSup`, `mixedCondNumber`,
  `componentwiseCondNumber`: Cucker–Diao–Wei mixed and componentwise condition numbers.
* `clmMatrix`, `mixedCondNumber_eq_of_hasFDerivAt`,
  `componentwiseCondNumber_eq_of_hasFDerivAt`, `mixedCondNumber_eq_of_isOpen`,
  `componentwiseCondNumber_eq_of_isOpen`: canonical matrix representation of continuous
  linear maps `(ι → ℝ) →L[ℝ] (κ → ℝ)` and closed-form Fréchet derivative formulas.
* `involutionFixedSet`, `involutionProjMatrix`,
  `involutionMixedCondQuotSup`, `involutionCompCondQuotSup`,
  `involutionMixedCondNumber`, `involutionComponentwiseCondNumber`,
  `involutionMixedCondNumber_eq_of_hasFDerivWithinAt`,
  `involutionComponentwiseCondNumber_eq_of_hasFDerivWithinAt`,
  `involutionMixedCondNumber_le_unstructured`,
  `involutionComponentwiseCondNumber_le_unstructured`: structured involution-subspace
  condition numbers, closed-form projected derivative formulas, and unstructured dominance bounds.
* `benchCancelMap`, `mixedCondNumber_benchCancelMap`,
  `componentwiseCondNumber_benchCancelMap`,
  `involutionMixedCondNumber_benchCancelMap`,
  `involutionComponentwiseCondNumber_benchCancelMap`: `Fin 2` benchmark verifying both the
  zero-denominator branch of componentwise conditioning and strict structured dominance (`1 < 2`).

## Source correspondence

Corresponds to `arXiv:2502.04698v1` (`paper_2.tex`):
* Section 1 (lines 248–261): `vecAbs`, `entrywiseDiv`,
  `matrixEntrywiseDiv`, `compDist`, `compRelBall`.
* Section 1, Definition 1.2 (lines 263–273): `mixedCondQuotSup`,
  `compCondQuotSup`, `mixedCondNumber`, `componentwiseCondNumber`.
* Section 1, Lemma 1.3 (lines 277–284): `clmMatrix`,
  `mixedCondNumber_eq_of_hasFDerivAt`, `componentwiseCondNumber_eq_of_hasFDerivAt`,
  `mixedCondNumber_eq_of_isOpen`, `componentwiseCondNumber_eq_of_isOpen`.
* Section 3: structured involution-subspace condition number infrastructure
  (`involutionFixedSet`, `involutionProjMatrix`,
  `involutionMixedCondNumber`, `involutionComponentwiseCondNumber`).

## Formalization Notes

None.
-/

public section

open Filter Topology

namespace Papers.arxiv_2502_04698

open Matrix

/-! ### 1. Entrywise division, componentwise distance, and componentwise relative balls -/

section EntrywiseOps

variable {ι I J : Type*}

/-- Entrywise absolute value of a real coordinate vector `x : ι → ℝ`. -/
def vecAbs (x : ι → ℝ) : ι → ℝ := fun i ↦ |x i|

/-- Definitional expansion of `vecAbs`. -/
theorem vecAbs_def (x : ι → ℝ) : vecAbs x = fun i ↦ |x i| := by rfl
@[simp, grind =] theorem vecAbs_apply (x : ι → ℝ) (i : ι) : vecAbs x i = |x i| := by rfl
/-- Every coordinate of `vecAbs x` is nonnegative. -/
theorem vecAbs_nonneg (x : ι → ℝ) (i : ι) : 0 ≤ vecAbs x i := abs_nonneg (x i)
@[simp, grind =] theorem vecAbs_zero : vecAbs (0 : ι → ℝ) = 0 := by ext i; simp
@[simp, grind =] theorem vecAbs_neg (x : ι → ℝ) : vecAbs (-x) = vecAbs x := by ext i; simp
@[simp, grind =] theorem vecAbs_smul (c : ℝ) (x : ι → ℝ) : vecAbs (c • x) = |c| • vecAbs x := by
  ext i; simp [abs_mul]
@[simp, grind =] theorem vecAbs_vecAbs (x : ι → ℝ) : vecAbs (vecAbs x) = vecAbs x := by ext i; simp
@[simp, grind =] theorem vecAbs_eq_zero_iff {x : ι → ℝ} : vecAbs x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ abs_eq_zero.mp (congr_fun h i), fun h ↦ by simp [h]⟩

/-- Entrywise absolute value preserves the `ℓ^∞` supremum norm on `ι → ℝ`. -/
@[simp, grind =] theorem norm_vecAbs [Fintype ι] (x : ι → ℝ) : ‖vecAbs x‖ = ‖x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (vecAbs x))).mpr fun i ↦ ?_)
  · simpa only [vecAbs_apply, Real.norm_eq_abs, abs_abs] using norm_le_pi_norm x i
  · simpa only [vecAbs_apply, Real.norm_eq_abs, abs_abs] using norm_le_pi_norm (vecAbs x) i

/-- Vectorization commutes with entrywise absolute value. -/
@[simp, grind =] theorem vecAbs_vec (A : Matrix I J ℝ) : vecAbs A.vec = A.entryAbs.vec := by
  ext ij; simp

/-- The `ℓ^∞` norm of `A.vec` coincides with `A.maxNorm`. -/
@[simp, grind =] theorem norm_vec [Fintype I] [Fintype J] (A : Matrix I J ℝ) :
    ‖A.vec‖ = A.maxNorm := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (maxNorm_nonneg A)).mpr fun ij ↦ ?_)
    ((maxNorm_le_iff (norm_nonneg A.vec)).mpr fun i j ↦ ?_)
  · simpa only [vec, Real.norm_eq_abs] using abs_apply_le_maxNorm A ij.2 ij.1
  · simpa only [vec, Real.norm_eq_abs] using norm_le_pi_norm A.vec (j, i)

/-- Xie–Li–Jin entrywise division of vectors `x, y : ι → ℝ`, returning `x i / y i` where `y i ≠ 0`
and `x i` where `y i = 0`. -/
noncomputable def entrywiseDiv (x y : ι → ℝ) : ι → ℝ :=
  fun i ↦ if y i ≠ 0 then x i / y i else x i

/-- Definitional expansion of `entrywiseDiv`. -/
theorem entrywiseDiv_def (x y : ι → ℝ) :
    entrywiseDiv x y = fun i ↦ if y i ≠ 0 then x i / y i else x i := by rfl
@[simp, grind =] theorem entrywiseDiv_apply (x y : ι → ℝ) (i : ι) :
    entrywiseDiv x y i = if y i ≠ 0 then x i / y i else x i := by rfl
/-- Evaluation of `entrywiseDiv x y i` at a nonzero denominator coordinate `y i ≠ 0`. -/
theorem entrywiseDiv_of_ne_zero (x : ι → ℝ) {y : ι → ℝ} {i : ι} (hy : y i ≠ 0) :
    entrywiseDiv x y i = x i / y i := by simp [hy]
/-- Evaluation of `entrywiseDiv x y i` at a zero denominator coordinate `y i = 0`. -/
theorem entrywiseDiv_of_eq_zero (x : ι → ℝ) {y : ι → ℝ} {i : ι} (hy : y i = 0) :
    entrywiseDiv x y i = x i := by simp [hy]

/-- Entrywise absolute value distributes over `entrywiseDiv`. -/
@[simp, grind =] theorem vecAbs_entrywiseDiv (x y : ι → ℝ) :
    vecAbs (entrywiseDiv x y) = entrywiseDiv (vecAbs x) (vecAbs y) := by
  ext i; by_cases hy : y i = 0 <;> simp [hy, abs_div]
@[simp, grind =] theorem entrywiseDiv_zero_left (y : ι → ℝ) : entrywiseDiv (0 : ι → ℝ) y = 0 := by
  ext i; simp
@[simp, grind =] theorem entrywiseDiv_zero_right (x : ι → ℝ) : entrywiseDiv x (0 : ι → ℝ) = x := by
  ext i; simp

/-- Nonnegativity of `entrywiseDiv` for entrywise nonnegative numerator and denominator. -/
theorem entrywiseDiv_nonneg {u w : ι → ℝ} (hu : ∀ i, 0 ≤ u i) (hw : ∀ i, 0 ≤ w i) (i : ι) :
    0 ≤ entrywiseDiv u w i := by
  rw [entrywiseDiv_apply]; split_ifs
  · exact div_nonneg (hu i) (hw i)
  · exact hu i

/-- Coordinatewise monotonicity of `entrywiseDiv` in the numerator for nonnegative denominators. -/
theorem entrywiseDiv_mono_of_nonneg {u v w : ι → ℝ} (huv : ∀ i, u i ≤ v i)
    (hw : ∀ i, 0 ≤ w i) (i : ι) :
    entrywiseDiv u w i ≤ entrywiseDiv v w i := by
  rw [entrywiseDiv_apply, entrywiseDiv_apply]; split_ifs
  · exact div_le_div_of_nonneg_right (huv i) (hw i)
  · exact huv i

/-- Supremum-norm monotonicity of `entrywiseDiv` for nonnegative numerators and denominators. -/
theorem norm_entrywiseDiv_mono_of_nonneg [Fintype ι] {u v w : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (huv : ∀ i, u i ≤ v i) (hw : ∀ i, 0 ≤ w i) :
    ‖entrywiseDiv u w‖ ≤ ‖entrywiseDiv v w‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (entrywiseDiv_nonneg hu hw i)]
  exact (entrywiseDiv_mono_of_nonneg huv hw i).trans ((le_abs_self _).trans
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (entrywiseDiv v w) i))

/-- Xie–Li–Jin entrywise division of real matrices `A, B : Matrix I J ℝ`, returning
`A i j / B i j` where `B i j ≠ 0` and `A i j` where `B i j = 0`. -/
noncomputable def matrixEntrywiseDiv (A B : Matrix I J ℝ) : Matrix I J ℝ :=
  Matrix.of fun i j ↦ if B i j ≠ 0 then A i j / B i j else A i j

/-- Definitional expansion of `matrixEntrywiseDiv`. -/
theorem matrixEntrywiseDiv_def (A B : Matrix I J ℝ) :
    matrixEntrywiseDiv A B = Matrix.of fun i j ↦ if B i j ≠ 0 then A i j / B i j else A i j := by
  rfl
@[simp, grind =] theorem matrixEntrywiseDiv_apply (A B : Matrix I J ℝ) (i : I) (j : J) :
    matrixEntrywiseDiv A B i j = if B i j ≠ 0 then A i j / B i j else A i j := by rfl
/-- Evaluation of `matrixEntrywiseDiv A B i j` where `B i j ≠ 0`. -/
theorem matrixEntrywiseDiv_of_ne_zero (A : Matrix I J ℝ) {B : Matrix I J ℝ} {i : I} {j : J}
    (hB : B i j ≠ 0) : matrixEntrywiseDiv A B i j = A i j / B i j := by simp [hB]
/-- Evaluation of `matrixEntrywiseDiv A B i j` where `B i j = 0`. -/
theorem matrixEntrywiseDiv_of_eq_zero (A : Matrix I J ℝ) {B : Matrix I J ℝ} {i : I} {j : J}
    (hB : B i j = 0) : matrixEntrywiseDiv A B i j = A i j := by simp [hB]
@[simp, grind =] theorem entryAbs_matrixEntrywiseDiv (A B : Matrix I J ℝ) :
    (matrixEntrywiseDiv A B).entryAbs = matrixEntrywiseDiv A.entryAbs B.entryAbs := by
  ext i j; by_cases hB : B i j = 0 <;> simp [hB, abs_div]
/-- Vectorizing `matrixEntrywiseDiv A B` yields `entrywiseDiv A.vec B.vec`. -/
@[simp, grind =] theorem vec_matrixEntrywiseDiv (A B : Matrix I J ℝ) :
    (matrixEntrywiseDiv A B).vec = entrywiseDiv A.vec B.vec := by ext ij; rfl
/-- The max norm of `matrixEntrywiseDiv A B` equals `‖entrywiseDiv A.vec B.vec‖`. -/
@[simp, grind =] theorem maxNorm_matrixEntrywiseDiv [Fintype I] [Fintype J] (A B : Matrix I J ℝ) :
    (matrixEntrywiseDiv A B).maxNorm = ‖entrywiseDiv A.vec B.vec‖ := by
  rw [← norm_vec, vec_matrixEntrywiseDiv]

end EntrywiseOps

section CompDistAndBall

variable {ι : Type*}

/-- Componentwise relative-or-absolute distance `d(x, y) = ‖entrywiseDiv (x - y) y‖` on `ι → ℝ`. -/
noncomputable def compDist [Fintype ι] (x y : ι → ℝ) : ℝ := ‖entrywiseDiv (x - y) y‖
/-- Definitional expansion of `compDist`. -/
theorem compDist_def [Fintype ι] (x y : ι → ℝ) : compDist x y = ‖entrywiseDiv (x - y) y‖ := by rfl
/-- `compDist x y` is always nonnegative. -/
theorem compDist_nonneg [Fintype ι] (x y : ι → ℝ) : 0 ≤ compDist x y := norm_nonneg _
@[simp, grind =] theorem compDist_self [Fintype ι] (x : ι → ℝ) : compDist x x = 0 := by
  simp [compDist_def]
@[simp, grind =] theorem compDist_zero_right [Fintype ι] (x : ι → ℝ) : compDist x 0 = ‖x‖ := by
  simp [compDist_def]

/-- Coordinatewise bound `|entrywiseDiv (x - y) y i| ≤ compDist x y`. -/
theorem abs_entrywiseDiv_sub_le_compDist [Fintype ι] (x y : ι → ℝ) (i : ι) :
    |entrywiseDiv (x - y) y i| ≤ compDist x y := by
  rw [compDist_def]; simpa only [Real.norm_eq_abs] using norm_le_pi_norm (entrywiseDiv (x - y) y) i

/-- Upper-bound characterization of `compDist x y` for `0 ≤ r`. -/
theorem compDist_le_iff [Fintype ι] {x y : ι → ℝ} {r : ℝ} (hr : 0 ≤ r) :
    compDist x y ≤ r ↔ ∀ i, |entrywiseDiv (x - y) y i| ≤ r := by
  simpa only [compDist_def, Real.norm_eq_abs] using
    (pi_norm_le_iff_of_nonneg (x := entrywiseDiv (x - y) y) hr)

/-- `compDist x y` vanishes if and only if `x = y`. -/
@[simp, grind =] theorem compDist_eq_zero_iff [Fintype ι] {x y : ι → ℝ} :
    compDist x y = 0 ↔ x = y := by
  rw [compDist_def, norm_eq_zero]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  have hi : entrywiseDiv (x - y) y i = 0 := congr_fun h i
  by_cases hy : y i = 0
  · simp only [entrywiseDiv_apply, Pi.sub_apply, hy, ne_eq, not_true_eq_false, ↓reduceIte,
      sub_zero] at hi
    exact hi.trans hy.symm
  · simp only [entrywiseDiv_apply, Pi.sub_apply, hy, ne_eq, not_false_eq_true, ↓reduceIte,
      div_eq_zero_iff, or_false] at hi
    exact sub_eq_zero.mp hi

/-- `compDist x y` is strictly positive if and only if `x ≠ y`. -/
theorem compDist_pos_iff [Fintype ι] {x y : ι → ℝ} : 0 < compDist x y ↔ x ≠ y :=
  (compDist_nonneg x y).lt_iff_ne'.trans (not_iff_not.mpr compDist_eq_zero_iff)

/-- Componentwise relative ball `B⁰(x, ε) = {a | ∀ i, |a i - x i| ≤ ε * |x i|}`. -/
def compRelBall (x : ι → ℝ) (ε : ℝ) : Set (ι → ℝ) := {a | ∀ i, |a i - x i| ≤ ε * |x i|}
/-- Definitional expansion of `compRelBall`. -/
theorem compRelBall_def (x : ι → ℝ) (ε : ℝ) :
    compRelBall x ε = {a | ∀ i, |a i - x i| ≤ ε * |x i|} := by rfl
@[simp, grind =] theorem mem_compRelBall_iff {x a : ι → ℝ} {ε : ℝ} :
    a ∈ compRelBall x ε ↔ ∀ i, |a i - x i| ≤ ε * |x i| := Iff.rfl

/-- Center membership `x ∈ compRelBall x ε` for `0 ≤ ε`. -/
theorem self_mem_compRelBall (x : ι → ℝ) {ε : ℝ} (hε : 0 ≤ ε) : x ∈ compRelBall x ε := fun i ↦ by
  simp only [sub_self, abs_zero]; exact mul_nonneg hε (abs_nonneg (x i))

/-- Every vector in `compRelBall x ε` vanishes at coordinates where `x` vanishes. -/
theorem eq_zero_of_mem_compRelBall_of_eq_zero {x a : ι → ℝ} {ε : ℝ}
    (ha : a ∈ compRelBall x ε) {i : ι} (hx : x i = 0) : a i = 0 := by
  have hi := ha i; rw [hx, sub_zero, abs_zero, mul_zero] at hi; exact abs_nonpos_iff.mp hi

/-- Coordinatewise error bound in terms of `compDist a x` for `a ∈ compRelBall x ε`. -/
theorem abs_sub_le_compDist_mul_abs [Fintype ι] {x a : ι → ℝ} {ε : ℝ}
    (ha : a ∈ compRelBall x ε) (i : ι) : |a i - x i| ≤ compDist a x * |x i| := by
  by_cases hxi : x i = 0
  · rw [eq_zero_of_mem_compRelBall_of_eq_zero ha hxi, hxi, sub_self, abs_zero, mul_zero]
  · have hdiv := abs_entrywiseDiv_sub_le_compDist a x i
    rw [entrywiseDiv_of_ne_zero (a - x) hxi, Pi.sub_apply, abs_div] at hdiv
    exact (div_le_iff₀ (abs_pos.mpr hxi)).mp hdiv

/-- Supremum-norm error bound `‖a - x‖ ≤ compDist a x * ‖x‖` on `compRelBall x ε`. -/
theorem norm_sub_le_compDist_mul_norm [Fintype ι] {x a : ι → ℝ} {ε : ℝ}
    (ha : a ∈ compRelBall x ε) : ‖a - x‖ ≤ compDist a x * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg
    (mul_nonneg (compDist_nonneg a x) (norm_nonneg x))).mpr fun i ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs]
  exact (abs_sub_le_compDist_mul_abs ha i).trans (mul_le_mul_of_nonneg_left
    (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i) (compDist_nonneg a x))

/-- On `compRelBall x ε` with `0 ≤ ε`, the componentwise distance satisfies `compDist a x ≤ ε`. -/
theorem compDist_le_of_mem_compRelBall [Fintype ι] {x a : ι → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (ha : a ∈ compRelBall x ε) : compDist a x ≤ ε := by
  rw [compDist_le_iff hε]; intro i
  by_cases hxi : x i = 0
  · rw [entrywiseDiv_of_eq_zero (a - x) hxi, Pi.sub_apply,
      eq_zero_of_mem_compRelBall_of_eq_zero ha hxi, hxi, sub_self, abs_zero]; exact hε
  · rw [entrywiseDiv_of_ne_zero (a - x) hxi, Pi.sub_apply, abs_div]
    exact (div_le_iff₀ (abs_pos.mpr hxi)).mpr (ha i)

/-- For `x ≠ 0` and `0 < ε`, the punctured ball `compRelBall x ε \ {x}` is nonempty. -/
theorem compRelBall_diff_singleton_nonempty {x : ι → ℝ} {ε : ℝ} (hx : x ≠ 0) (hε : 0 < ε) :
    (compRelBall x ε \ {x}).Nonempty := by
  refine ⟨(1 + ε) • x, fun i ↦ ?_, fun heq ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    rw [show (1 + ε) * x i - x i = ε * x i by ring, abs_mul, abs_of_pos hε]
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    have h0 : (1 + ε) * x i₀ = x i₀ := congr_fun heq i₀
    exact (mul_ne_zero hε.ne' hi₀) (by linarith)

/-- Any open neighborhood `U` of `x` contains `compRelBall x ε` for all small `ε > 0`. -/
theorem compRelBall_subset_of_isOpen [Finite ι] {x : ι → ℝ} {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hxU : x ∈ U) :
    ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0), compRelBall x ε ⊆ U := by
  cases nonempty_fintype ι
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  by_cases hx : x = 0
  · refine Eventually.of_forall fun ε a ha ↦ hball ?_
    have ha0 : a = 0 := funext fun i ↦ eq_zero_of_mem_compRelBall_of_eq_zero ha (by simp [hx])
    simpa [ha0, hx] using hr
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    filter_upwards [Ioo_mem_nhdsGT (div_pos hr hx_pos)] with ε hε a ha
    refine hball ((Metric.mem_ball.trans (dist_pi_lt_iff hr)).mpr fun i ↦ ?_)
    rw [Real.dist_eq]
    exact (ha i).trans_lt ((mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i) hε.1.le).trans_lt
      ((lt_div_iff₀ hx_pos).mp hε.2))

end CompDistAndBall

/-! ### 2. Mixed and componentwise condition numbers -/

section ConditionNumberDefs

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Finite-radius supremum quotient for the Cucker–Diao–Wei mixed condition number of `F` at `x`. -/
noncomputable def mixedCondQuotSup (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) (ε : ℝ) : ℝ :=
  sSup ((fun a ↦ (‖F a - F x‖ / ‖F x‖) * (compDist a x)⁻¹) '' (compRelBall x ε \ {x}))
/-- Definitional expansion of `mixedCondQuotSup`. -/
theorem mixedCondQuotSup_def (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) (ε : ℝ) :
    mixedCondQuotSup F x ε =
      sSup ((fun a ↦ (‖F a - F x‖ / ‖F x‖) * (compDist a x)⁻¹) '' (compRelBall x ε \ {x})) := by
  rfl

/-- Finite-radius supremum quotient for the Cucker–Diao–Wei componentwise condition number of `F`
at `x`. -/
noncomputable def compCondQuotSup (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) (ε : ℝ) : ℝ :=
  sSup ((fun a ↦ compDist (F a) (F x) * (compDist a x)⁻¹) '' (compRelBall x ε \ {x}))
/-- Definitional expansion of `compCondQuotSup`. -/
theorem compCondQuotSup_def (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) (ε : ℝ) :
    compCondQuotSup F x ε =
      sSup ((fun a ↦ compDist (F a) (F x) * (compDist a x)⁻¹) '' (compRelBall x ε \ {x})) := by
  rfl

/-- Cucker–Diao–Wei mixed condition number `m(F, x)` as `ε → 0⁺`. -/
noncomputable def mixedCondNumber (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) : ℝ :=
  limUnder (nhdsWithin 0 (Set.Ioi 0)) (mixedCondQuotSup F x)
/-- Definitional expansion of `mixedCondNumber`. -/
theorem mixedCondNumber_def (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) :
    mixedCondNumber F x = limUnder (nhdsWithin 0 (Set.Ioi 0)) (mixedCondQuotSup F x) := by rfl

/-- Cucker–Diao–Wei componentwise condition number `c(F, x)` as `ε → 0⁺`. -/
noncomputable def componentwiseCondNumber (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) : ℝ :=
  limUnder (nhdsWithin 0 (Set.Ioi 0)) (compCondQuotSup F x)
/-- Definitional expansion of `componentwiseCondNumber`. -/
theorem componentwiseCondNumber_def (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) :
    componentwiseCondNumber F x = limUnder (nhdsWithin 0 (Set.Ioi 0)) (compCondQuotSup F x) := by
  rfl

end ConditionNumberDefs

/-! ### 3. Matrix of a continuous linear map and structured involution infrastructure -/

section ClmAndInvolution

variable {ι κ : Type*}

/-- Canonical matrix `Matrix κ ι ℝ` representing a continuous linear map
`L : (ι → ℝ) →L[ℝ] (κ → ℝ)` in the standard coordinate bases. -/
noncomputable def clmMatrix (L : (ι → ℝ) →L[ℝ] (κ → ℝ)) : Matrix κ ι ℝ := by
  classical exact Matrix.of fun r c ↦ L (Pi.single c 1) r

/-- Definitional expansion of `clmMatrix`. -/
theorem clmMatrix_def (L : (ι → ℝ) →L[ℝ] (κ → ℝ)) :
    clmMatrix L = by classical exact Matrix.of fun r c ↦ L (Pi.single c 1) r := by rfl

@[simp, grind =] theorem clmMatrix_apply [DecidableEq ι] (L : (ι → ℝ) →L[ℝ] (κ → ℝ))
    (r : κ) (c : ι) : clmMatrix L r c = L (Pi.single c 1) r := by
  rw [Matrix.ext_iff.mpr (clmMatrix_def L) r c, of_apply]
  exact congr_fun (congrArg (⇑L) (by ext j; by_cases h : j = c <;> simp [h])) r

/-- Matrix-vector multiplication by `clmMatrix L` reproduces `L v`. -/
@[simp, grind =] theorem clmMatrix_mulVec [Fintype ι] (L : (ι → ℝ) →L[ℝ] (κ → ℝ)) (v : ι → ℝ) :
    clmMatrix L *ᵥ v = L v := by
  classical
  have hv : ∑ c : ι, v c • Pi.single c (1 : ℝ) = v := by ext j; simp [Pi.single_apply]
  ext r
  calc (clmMatrix L *ᵥ v) r
      = ∑ c : ι, v c * L (Pi.single c 1) r := by simp [mulVec, dotProduct, mul_comm]
    _ = L (∑ c : ι, v c • Pi.single c 1) r := by simp [map_sum]
    _ = L v r := by rw [hv]

/-- Fixed-point set `{v : ι → ℝ | ∀ i, v (τ i) = v i}` of a coordinate permutation `τ`. -/
def involutionFixedSet (τ : Equiv.Perm ι) : Set (ι → ℝ) := {v | ∀ i, v (τ i) = v i}

/-- Definitional expansion of `involutionFixedSet`. -/
theorem involutionFixedSet_def (τ : Equiv.Perm ι) :
    involutionFixedSet τ = {v | ∀ i, v (τ i) = v i} := by rfl
@[simp, grind =] theorem mem_involutionFixedSet_iff {τ : Equiv.Perm ι} {v : ι → ℝ} :
    v ∈ involutionFixedSet τ ↔ ∀ i, v (τ i) = v i := Iff.rfl
@[simp, grind =] theorem involutionFixedSet_refl :
    involutionFixedSet (Equiv.refl ι) = Set.univ := by ext v; simp
theorem zero_mem_involutionFixedSet (τ : Equiv.Perm ι) : (0 : ι → ℝ) ∈ involutionFixedSet τ :=
  fun _ ↦ rfl
theorem sub_mem_involutionFixedSet {τ : Equiv.Perm ι} {u v : ι → ℝ}
    (hu : u ∈ involutionFixedSet τ) (hv : v ∈ involutionFixedSet τ) :
    u - v ∈ involutionFixedSet τ := fun i ↦ by simp [hu i, hv i]
theorem vecAbs_mem_involutionFixedSet {τ : Equiv.Perm ι} {v : ι → ℝ}
    (hv : v ∈ involutionFixedSet τ) : vecAbs v ∈ involutionFixedSet τ := fun i ↦ by simp [hv i]

/-- Averaging projection matrix `2⁻¹ • (1 + P_τ)` onto `involutionFixedSet τ`. -/
noncomputable def involutionProjMatrix (τ : Equiv.Perm ι) : Matrix ι ι ℝ := by
  classical exact (2 : ℝ)⁻¹ • (1 + (1 : Matrix ι ι ℝ).submatrix τ id)

/-- Definitional expansion of `involutionProjMatrix`. -/
theorem involutionProjMatrix_def (τ : Equiv.Perm ι) :
    involutionProjMatrix τ =
      by classical exact (2 : ℝ)⁻¹ • (1 + (1 : Matrix ι ι ℝ).submatrix τ id) := by rfl

@[simp, grind =] theorem involutionProjMatrix_apply [DecidableEq ι] (τ : Equiv.Perm ι) (i j : ι) :
    involutionProjMatrix τ i j =
      (2 : ℝ)⁻¹ * ((if i = j then 1 else 0) + (if τ i = j then 1 else 0)) := by
  rw [Matrix.ext_iff.mpr (involutionProjMatrix_def τ) i j]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.submatrix_apply, id_eq,
    @Matrix.one_apply ι ℝ (Classical.decEq ι), smul_eq_mul]
  congr 2
  · by_cases heq : i = j <;> simp [heq]
  · by_cases heq : τ i = j <;> simp [heq]

/-- Every entry of `involutionProjMatrix τ` is nonnegative. -/
theorem involutionProjMatrix_nonneg (τ : Equiv.Perm ι) (i j : ι) :
    0 ≤ involutionProjMatrix τ i j := by
  classical rw [involutionProjMatrix_apply]; split_ifs <;> norm_num

@[simp, grind =] theorem entryAbs_involutionProjMatrix (τ : Equiv.Perm ι) :
    (involutionProjMatrix τ).entryAbs = involutionProjMatrix τ := by
  ext i j; rw [entryAbs_apply, abs_of_nonneg (involutionProjMatrix_nonneg τ i j)]

@[simp, grind =] theorem involutionProjMatrix_refl [DecidableEq ι] :
    involutionProjMatrix (Equiv.refl ι) = 1 := by
  ext i j; rw [involutionProjMatrix_apply, Matrix.one_apply]
  by_cases h : i = j <;> simp [h]; norm_num

/-- Symmetry `(involutionProjMatrix τ)ᵀ = involutionProjMatrix τ` for involutive `τ`. -/
theorem transpose_involutionProjMatrix {τ : Equiv.Perm ι} (hτ : Function.Involutive τ) :
    (involutionProjMatrix τ)ᵀ = involutionProjMatrix τ := by
  classical
  ext i j
  simp only [transpose_apply, involutionProjMatrix_apply]
  have h1 : (j = i) ↔ (i = j) := eq_comm
  have h2 : (τ j = i) ↔ (τ i = j) := ⟨fun h ↦ by rw [← h, hτ j], fun h ↦ by rw [← h, hτ i]⟩
  simp only [h1, h2]

/-- Coordinate formula `(involutionProjMatrix τ *ᵥ v) i = 2⁻¹ * (v i + v (τ i))`. -/
theorem involutionProjMatrix_mulVec [Fintype ι] (τ : Equiv.Perm ι) (v : ι → ℝ) (i : ι) :
    (involutionProjMatrix τ *ᵥ v) i = (2 : ℝ)⁻¹ * (v i + v (τ i)) := by
  classical
  simp [mulVec, dotProduct, involutionProjMatrix_apply, add_mul, mul_add, Finset.sum_add_distrib]

/-- When `τ` is involutive, `involutionProjMatrix τ *ᵥ v` lies in `involutionFixedSet τ`. -/
theorem involutionProjMatrix_mulVec_mem [Fintype ι] {τ : Equiv.Perm ι}
    (hτ : Function.Involutive τ) (v : ι → ℝ) :
    involutionProjMatrix τ *ᵥ v ∈ involutionFixedSet τ := fun i ↦ by
  rw [involutionProjMatrix_mulVec, involutionProjMatrix_mulVec, hτ i, add_comm]

/-- `involutionProjMatrix τ` acts as the identity on `involutionFixedSet τ`. -/
theorem involutionProjMatrix_mulVec_of_mem [Fintype ι] {τ : Equiv.Perm ι} {v : ι → ℝ}
    (hv : v ∈ involutionFixedSet τ) : involutionProjMatrix τ *ᵥ v = v := by
  ext i; rw [involutionProjMatrix_mulVec, hv i]; ring

/-- Idempotence `P_τ * P_τ = P_τ` for any involutive permutation `τ`. -/
theorem involutionProjMatrix_mul_self [Fintype ι] {τ : Equiv.Perm ι}
    (hτ : Function.Involutive τ) :
    involutionProjMatrix τ * involutionProjMatrix τ = involutionProjMatrix τ := by
  classical
  refine Matrix.ext_of_mulVec_single fun c ↦ ?_
  rw [← mulVec_mulVec]
  exact involutionProjMatrix_mulVec_of_mem (involutionProjMatrix_mulVec_mem hτ _)

/-- Right column invariance
`(A * involutionProjMatrix τ) r (τ c) = (A * involutionProjMatrix τ) r c`
for any involutive permutation `τ`. -/
theorem mul_involutionProjMatrix_apply_perm_right [Fintype ι] {τ : Equiv.Perm ι}
    (hτ : Function.Involutive τ) (A : Matrix κ ι ℝ) (r : κ) (c : ι) :
    (A * involutionProjMatrix τ) r (τ c) = (A * involutionProjMatrix τ) r c := by
  classical
  simp only [Matrix.mul_apply, involutionProjMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (i = τ c) ↔ (τ i = c) := ⟨fun h ↦ by rw [h, hτ c], fun h ↦ by rw [← h, hτ i]⟩
  simp only [h1, τ.injective.eq_iff]; ring

/-- Entrywise dominance `|(A * P_τ)| *ᵥ |x| ≤ |A| *ᵥ |x|` when `x ∈ involutionFixedSet τ`. -/
theorem entryAbs_mul_involutionProjMatrix_mulVec_le [Fintype ι] {τ : Equiv.Perm ι}
    (A : Matrix κ ι ℝ) {x : ι → ℝ} (hxτ : x ∈ involutionFixedSet τ) (r : κ) :
    ((A * involutionProjMatrix τ).entryAbs *ᵥ vecAbs x) r ≤ (A.entryAbs *ᵥ vecAbs x) r := by
  have hmul : ∀ c, (A * involutionProjMatrix τ).entryAbs r c ≤
      (A.entryAbs * involutionProjMatrix τ) r c := fun c ↦ by
    simpa only [entryAbs_involutionProjMatrix] using entryAbs_mul_le A (involutionProjMatrix τ) r c
  have hstep : ((A * involutionProjMatrix τ).entryAbs *ᵥ vecAbs x) r ≤
      ((A.entryAbs * involutionProjMatrix τ) *ᵥ vecAbs x) r :=
    Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right (hmul c) (vecAbs_nonneg x c)
  rwa [← mulVec_mulVec, involutionProjMatrix_mulVec_of_mem (vecAbs_mem_involutionFixedSet hxτ)]
    at hstep

/-- Finite-radius supremum quotient for the structured mixed condition number on
`involutionFixedSet τ`. -/
noncomputable def involutionMixedCondQuotSup [Fintype ι] [Fintype κ] (τ : Equiv.Perm ι)
    (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) (ε : ℝ) : ℝ :=
  sSup ((fun a ↦ (‖F a - F x‖ / ‖F x‖) * (compDist a x)⁻¹) ''
    ((compRelBall x ε ∩ involutionFixedSet τ) \ {x}))
/-- Definitional expansion of `involutionMixedCondQuotSup`. -/
theorem involutionMixedCondQuotSup_def [Fintype ι] [Fintype κ] (τ : Equiv.Perm ι)
    (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) (ε : ℝ) :
    involutionMixedCondQuotSup τ F x ε =
      sSup ((fun a ↦ (‖F a - F x‖ / ‖F x‖) * (compDist a x)⁻¹) ''
        ((compRelBall x ε ∩ involutionFixedSet τ) \ {x})) := by rfl

/-- Finite-radius supremum quotient for the structured componentwise condition number on
`involutionFixedSet τ`. -/
noncomputable def involutionCompCondQuotSup [Fintype ι] [Fintype κ] (τ : Equiv.Perm ι)
    (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) (ε : ℝ) : ℝ :=
  sSup ((fun a ↦ compDist (F a) (F x) * (compDist a x)⁻¹) ''
    ((compRelBall x ε ∩ involutionFixedSet τ) \ {x}))
/-- Definitional expansion of `involutionCompCondQuotSup`. -/
theorem involutionCompCondQuotSup_def [Fintype ι] [Fintype κ] (τ : Equiv.Perm ι)
    (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) (ε : ℝ) :
    involutionCompCondQuotSup τ F x ε =
      sSup ((fun a ↦ compDist (F a) (F x) * (compDist a x)⁻¹) ''
        ((compRelBall x ε ∩ involutionFixedSet τ) \ {x})) := by rfl

/-- Structured mixed condition number on `involutionFixedSet τ` as `ε → 0⁺`. -/
noncomputable def involutionMixedCondNumber [Fintype ι] [Fintype κ] (τ : Equiv.Perm ι)
    (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) : ℝ :=
  limUnder (nhdsWithin 0 (Set.Ioi 0)) (involutionMixedCondQuotSup τ F x)
/-- Definitional expansion of `involutionMixedCondNumber`. -/
theorem involutionMixedCondNumber_def [Fintype ι] [Fintype κ] (τ : Equiv.Perm ι)
    (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) :
    involutionMixedCondNumber τ F x =
      limUnder (nhdsWithin 0 (Set.Ioi 0)) (involutionMixedCondQuotSup τ F x) := by rfl

/-- Structured componentwise condition number on `involutionFixedSet τ` as `ε → 0⁺`. -/
noncomputable def involutionComponentwiseCondNumber [Fintype ι] [Fintype κ] (τ : Equiv.Perm ι)
    (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) : ℝ :=
  limUnder (nhdsWithin 0 (Set.Ioi 0)) (involutionCompCondQuotSup τ F x)
/-- Definitional expansion of `involutionComponentwiseCondNumber`. -/
theorem involutionComponentwiseCondNumber_def [Fintype ι] [Fintype κ] (τ : Equiv.Perm ι)
    (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) :
    involutionComponentwiseCondNumber τ F x =
      limUnder (nhdsWithin 0 (Set.Ioi 0)) (involutionCompCondQuotSup τ F x) := by rfl

@[simp, grind =] theorem involutionMixedCondQuotSup_refl [Fintype ι] [Fintype κ]
    (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) (ε : ℝ) :
    involutionMixedCondQuotSup (Equiv.refl ι) F x ε = mixedCondQuotSup F x ε := by
  simp [involutionMixedCondQuotSup_def, mixedCondQuotSup_def]
@[simp, grind =] theorem involutionCompCondQuotSup_refl [Fintype ι] [Fintype κ]
    (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) (ε : ℝ) :
    involutionCompCondQuotSup (Equiv.refl ι) F x ε = compCondQuotSup F x ε := by
  simp [involutionCompCondQuotSup_def, compCondQuotSup_def]
@[simp, grind =] theorem involutionMixedCondNumber_refl [Fintype ι] [Fintype κ]
    (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) :
    involutionMixedCondNumber (Equiv.refl ι) F x = mixedCondNumber F x := by
  rw [involutionMixedCondNumber_def, mixedCondNumber_def,
    funext (involutionMixedCondQuotSup_refl F x)]
@[simp, grind =] theorem involutionComponentwiseCondNumber_refl [Fintype ι] [Fintype κ]
    (F : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) :
    involutionComponentwiseCondNumber (Equiv.refl ι) F x = componentwiseCondNumber F x := by
  rw [involutionComponentwiseCondNumber_def, componentwiseCondNumber_def,
    funext (involutionCompCondQuotSup_refl F x)]

end ClmAndInvolution

/-! ### 4. Closed-form Fréchet derivative formulas and unstructured dominance -/

section FrechetHelpers

variable {ι κ : Type*}

private noncomputable def denomWeight (y : κ → ℝ) (r : κ) : ℝ := if y r ≠ 0 then |y r| else 1
private theorem denomWeight_pos (y : κ → ℝ) (r : κ) : 0 < denomWeight y r := by
  rw [denomWeight]; split_ifs with h
  · exact abs_pos.mpr h
  · exact one_pos
private theorem abs_entrywiseDiv_eq_div_denomWeight (z y : κ → ℝ) (r : κ) :
    |entrywiseDiv z y r| = |z r| / denomWeight y r := by
  rw [entrywiseDiv_apply, denomWeight]; split_ifs with h
  · exact abs_div (z r) (y r)
  · simp
private theorem entrywiseDiv_vecAbs_eq_div_denomWeight (u y : κ → ℝ) (r : κ) :
    entrywiseDiv u (vecAbs y) r = u r / denomWeight y r := by
  by_cases hy : y r = 0 <;> simp [denomWeight, hy]

private noncomputable def signPerturb (M : Matrix κ ι ℝ) (x : ι → ℝ) (r : κ) (ε : ℝ) : ι → ℝ :=
  fun c ↦ x c + ε * (if 0 ≤ M r c then 1 else -1) * |x c|
private theorem signPerturb_abs_sub {M : Matrix κ ι ℝ} {x : ι → ℝ} {r : κ} {ε : ℝ}
    (hε : 0 ≤ ε) (c : ι) : |signPerturb M x r ε c - x c| = ε * |x c| := by
  have hs : |(if 0 ≤ M r c then (1 : ℝ) else -1)| = 1 := by split_ifs <;> norm_num
  rw [signPerturb, add_sub_cancel_left, abs_mul, abs_mul, abs_of_nonneg hε, hs, mul_one, abs_abs]
private theorem signPerturb_mem_compRelBall {M : Matrix κ ι ℝ} {x : ι → ℝ} {r : κ} {ε : ℝ}
    (hε : 0 ≤ ε) : signPerturb M x r ε ∈ compRelBall x ε := fun c ↦ (signPerturb_abs_sub hε c).le
private theorem compDist_signPerturb [Fintype ι] {M : Matrix κ ι ℝ} {x : ι → ℝ} {r : κ} {ε : ℝ}
    (hx : x ≠ 0) (hε : 0 ≤ ε) : compDist (signPerturb M x r ε) x = ε := by
  refine le_antisymm (compDist_le_of_mem_compRelBall hε (signPerturb_mem_compRelBall hε)) ?_
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hx
  have hdiv := abs_entrywiseDiv_sub_le_compDist (signPerturb M x r ε) x c₀
  rwa [entrywiseDiv_of_ne_zero _ hc₀, Pi.sub_apply, abs_div, signPerturb_abs_sub hε c₀,
    mul_div_cancel_right₀ ε (abs_ne_zero.mpr hc₀)] at hdiv
private theorem signPerturb_mem_involutionFixedSet {τ : Equiv.Perm ι} {M : Matrix κ ι ℝ}
    {x : ι → ℝ} {r : κ} {ε : ℝ} (hM : ∀ c, M r (τ c) = M r c) (hxτ : x ∈ involutionFixedSet τ) :
    signPerturb M x r ε ∈ involutionFixedSet τ := fun c ↦ by simp only [signPerturb, hxτ c, hM c]
private theorem mulVec_signPerturb_sub [Fintype ι] (M : Matrix κ ι ℝ) (x : ι → ℝ) (r : κ)
    (ε : ℝ) : (M *ᵥ (signPerturb M x r ε - x)) r = ε * (M.entryAbs *ᵥ vecAbs x) r := by
  simp only [mulVec, dotProduct, Pi.sub_apply, signPerturb, add_sub_cancel_left, entryAbs_apply,
    vecAbs_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases h : 0 ≤ M r c
  · simp only [h, ↓reduceIte, abs_of_nonneg h]; ring
  · simp only [h, ↓reduceIte, abs_of_neg (not_le.mp h)]; ring

private theorem abs_mulVec_sub_le_compDist [Fintype ι] {τ : Equiv.Perm ι}
    (L : (ι → ℝ) →L[ℝ] (κ → ℝ)) {x a : ι → ℝ} {ε : ℝ}
    (ha_ball : a ∈ compRelBall x ε) (ha_sub : a - x ∈ involutionFixedSet τ) (r : κ) :
    |(L (a - x)) r| ≤
      compDist a x * ((clmMatrix L * involutionProjMatrix τ).entryAbs *ᵥ vecAbs x) r := by
  set M := clmMatrix L * involutionProjMatrix τ
  have hLM : L (a - x) = M *ᵥ (a - x) := by
    calc L (a - x) = clmMatrix L *ᵥ (a - x) := (clmMatrix_mulVec L (a - x)).symm
      _ = clmMatrix L *ᵥ (involutionProjMatrix τ *ᵥ (a - x)) := by
          rw [involutionProjMatrix_mulVec_of_mem ha_sub]
      _ = M *ᵥ (a - x) := mulVec_mulVec _ _ _
  rw [hLM, mulVec, dotProduct]
  calc |∑ c : ι, M r c * (a - x) c|
      ≤ ∑ c : ι, |M r c * (a - x) c| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ c : ι, |M r c| * (compDist a x * |x c|) := Finset.sum_le_sum fun c _ ↦ by
        rw [abs_mul, Pi.sub_apply]
        exact mul_le_mul_of_nonneg_left (abs_sub_le_compDist_mul_abs ha_ball c) (abs_nonneg _)
    _ = compDist a x * (M.entryAbs *ᵥ vecAbs x) r := by
        simp only [mulVec, dotProduct, entryAbs_apply, vecAbs_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

end FrechetHelpers

section FrechetFormulas

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

private noncomputable def weightedQuot (w : κ → ℝ) (F : (ι → ℝ) → (κ → ℝ)) (x a : ι → ℝ) : ℝ :=
  ‖fun r ↦ (F a r - F x r) / w r‖ * (compDist a x)⁻¹

private theorem exists_apply_eq_norm_of_nonneg [Nonempty κ] {g : κ → ℝ} (hg : ∀ r, 0 ≤ g r) :
    ∃ r₀ : κ, g r₀ = ‖g‖ := by
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
  refine ⟨r₀, le_antisymm
    (by simpa only [Real.norm_eq_abs, abs_of_nonneg (hg r₀)] using norm_le_pi_norm g r₀) ?_⟩
  refine (pi_norm_le_iff_of_nonneg (hg r₀)).mpr fun r ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hg r), ← hr₀]; exact Finset.le_sup' g (Finset.mem_univ r)

private theorem tendsto_weightedQuot_sSup [Nonempty κ] {τ : Equiv.Perm ι}
    (hτ : Function.Involutive τ) {F : (ι → ℝ) → (κ → ℝ)} {L : (ι → ℝ) →L[ℝ] (κ → ℝ)}
    {x : ι → ℝ} (hxτ : x ∈ involutionFixedSet τ) (hx : x ≠ 0)
    (hF : HasFDerivWithinAt F L (involutionFixedSet τ) x)
    {w : κ → ℝ} (hw : ∀ r, 0 < w r) :
    Tendsto
      (fun ε ↦ sSup (weightedQuot w F x '' ((compRelBall x ε ∩ involutionFixedSet τ) \ {x})))
      (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ‖fun r ↦ ((clmMatrix L * involutionProjMatrix τ).entryAbs *ᵥ vecAbs x) r / w r‖) := by
  set M := clmMatrix L * involutionProjMatrix τ
  set v : κ → ℝ := M.entryAbs *ᵥ vecAbs x
  set g : κ → ℝ := fun r ↦ v r / w r
  have hv_nn : ∀ r, 0 ≤ v r := fun r ↦ Finset.sum_nonneg fun c _ ↦
    mul_nonneg (entryAbs_nonneg M r c) (vecAbs_nonneg x c)
  have hg_nn : ∀ r, 0 ≤ g r := fun r ↦ div_nonneg (hv_nn r) (hw r).le
  obtain ⟨r₀, hr₀⟩ := exists_apply_eq_norm_of_nonneg hg_nn
  set w_min : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hw_min_pos : 0 < w_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun r _ ↦ hw r
  have hw_min_le : ∀ r, w_min ≤ w r := fun r ↦ Finset.inf'_le w (Finset.mem_univ r)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε_t hε_t
  set η : ℝ := ε_t / 2 * w_min / ‖x‖
  have hη_pos : 0 < η := by positivity
  have hη_bound : ∀ r, η * ‖x‖ / w r ≤ ε_t / 2 := fun r ↦ by
    rw [div_mul_cancel₀ (ε_t / 2 * w_min) hx_pos.ne']
    exact (div_le_iff₀ (hw r)).mpr (mul_le_mul_of_nonneg_left (hw_min_le r) (by positivity))
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhdsWithin_iff.mp
    (Asymptotics.isLittleO_iff.mp hF.isLittleO hη_pos)
  have hρ : ∀ {a}, dist a x < ρ → a ∈ involutionFixedSet τ →
      ‖F a - F x - L (a - x)‖ ≤ η * ‖a - x‖ := fun ha_dist ha_fix ↦ hρ_sub ⟨ha_dist, ha_fix⟩
  refine ⟨ρ / ‖x‖, div_pos hρ_pos hx_pos, fun {ε} hε_mem hε_dist ↦ ?_⟩
  have hε_pos : 0 < ε := hε_mem
  have hε_mul : ε * ‖x‖ < ρ := by
    rw [Real.dist_0_eq_abs, abs_of_pos hε_pos] at hε_dist; exact (lt_div_iff₀ hx_pos).mp hε_dist
  set S := (compRelBall x ε ∩ involutionFixedSet τ) \ {x}
  have hupper : ∀ a ∈ S, weightedQuot w F x a ≤ ‖g‖ + ε_t / 2 := by
    rintro a ⟨⟨ha_ball, ha_fix⟩, ha_ne⟩
    set d := compDist a x
    have hd_pos : 0 < d := compDist_pos_iff.mpr ha_ne
    have hd_le : d ≤ ε := compDist_le_of_mem_compRelBall hε_pos.le ha_ball
    have hnorm_sub : ‖a - x‖ ≤ d * ‖x‖ := norm_sub_le_compDist_mul_norm ha_ball
    have hdist_ax : dist a x < ρ := (dist_eq_norm a x).symm ▸
      hnorm_sub.trans_lt ((mul_le_mul_of_nonneg_right hd_le hx_pos.le).trans_lt hε_mul)
    have hrem : ‖F a - F x - L (a - x)‖ ≤ η * (d * ‖x‖) :=
      (hρ hdist_ax ha_fix).trans (mul_le_mul_of_nonneg_left hnorm_sub hη_pos.le)
    have hcoord : ‖fun r ↦ (F a r - F x r) / w r‖ ≤ d * (‖g‖ + ε_t / 2) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun r ↦ ?_
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (hw r)]
      have hr_le : ‖(F a - F x - L (a - x)) r‖ ≤ ‖F a - F x - L (a - x)‖ := norm_le_pi_norm _ r
      rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs] at hr_le
      have hlin_r := abs_mulVec_sub_le_compDist L ha_ball (sub_mem_involutionFixedSet ha_fix hxτ) r
      have habs := abs_add_le ((F a r - F x r) - (L (a - x)) r) ((L (a - x)) r)
      rw [sub_add_cancel] at habs
      have htri : |F a r - F x r| ≤ d * (v r + η * ‖x‖) := by linarith [hr_le.trans hrem]
      have hdiv : |F a r - F x r| / w r ≤ d * (g r + η * ‖x‖ / w r) :=
        (div_le_div_of_nonneg_right htri (hw r).le).trans_eq (by dsimp only [g]; ring)
      have hg_le : g r ≤ ‖g‖ := by
        simpa only [Real.norm_eq_abs, abs_of_nonneg (hg_nn r)] using norm_le_pi_norm g r
      exact hdiv.trans (mul_le_mul_of_nonneg_left (add_le_add hg_le (hη_bound r)) hd_pos.le)
    rw [weightedQuot, ← div_eq_mul_inv, div_le_iff₀ hd_pos]; linarith [hcoord]
  set a₀ := signPerturb M x r₀ ε
  have ha₀_ball : a₀ ∈ compRelBall x ε := signPerturb_mem_compRelBall hε_pos.le
  have ha₀_fix : a₀ ∈ involutionFixedSet τ := signPerturb_mem_involutionFixedSet
    (mul_involutionProjMatrix_apply_perm_right hτ (clmMatrix L) r₀) hxτ
  have ha₀_dist : compDist a₀ x = ε := compDist_signPerturb hx hε_pos.le
  have ha₀_mem : a₀ ∈ S := ⟨⟨ha₀_ball, ha₀_fix⟩, compDist_pos_iff.mp (ha₀_dist ▸ hε_pos)⟩
  have hbdd : BddAbove (weightedQuot w F x '' S) :=
    ⟨‖g‖ + ε_t / 2, by rintro _ ⟨a, ha, rfl⟩; exact hupper a ha⟩
  have hsup_le : sSup (weightedQuot w F x '' S) ≤ ‖g‖ + ε_t / 2 :=
    csSup_le ⟨weightedQuot w F x a₀, Set.mem_image_of_mem _ ha₀_mem⟩
      (by rintro _ ⟨a, ha, rfl⟩; exact hupper a ha)
  have hle_sup : ‖g‖ - ε_t / 2 ≤ sSup (weightedQuot w F x '' S) := by
    refine (le_csSup hbdd (Set.mem_image_of_mem _ ha₀_mem)).trans' ?_
    have hnorm_a₀ : ‖a₀ - x‖ ≤ ε * ‖x‖ := ha₀_dist ▸ norm_sub_le_compDist_mul_norm ha₀_ball
    have hdist_a₀ : dist a₀ x < ρ := (dist_eq_norm a₀ x).symm ▸ hnorm_a₀.trans_lt hε_mul
    have hrem_a₀ : ‖F a₀ - F x - L (a₀ - x)‖ ≤ η * (ε * ‖x‖) :=
      (hρ hdist_a₀ ha₀_fix).trans (mul_le_mul_of_nonneg_left hnorm_a₀ hη_pos.le)
    have hr_le : ‖(F a₀ - F x - L (a₀ - x)) r₀‖ ≤ ‖F a₀ - F x - L (a₀ - x)‖ :=
      norm_le_pi_norm _ r₀
    rw [Pi.sub_apply, Pi.sub_apply, Real.norm_eq_abs] at hr_le
    have hrem_r₀ : |(F a₀ r₀ - F x r₀) - (L (a₀ - x)) r₀| ≤ ε * (η * ‖x‖) := by
      linarith [hr_le.trans hrem_a₀]
    have hlin_r₀ : (L (a₀ - x)) r₀ = ε * v r₀ := by
      rw [← clmMatrix_mulVec]
      conv_lhs => rw [← involutionProjMatrix_mulVec_of_mem (sub_mem_involutionFixedSet ha₀_fix hxτ)]
      rw [mulVec_mulVec, mulVec_signPerturb_sub]
    have hlow_r₀ : ε * (v r₀ - η * ‖x‖) ≤ |F a₀ r₀ - F x r₀| := by
      have habs := abs_add_le (F a₀ r₀ - F x r₀) ((L (a₀ - x)) r₀ - (F a₀ r₀ - F x r₀))
      rw [add_sub_cancel, abs_sub_comm (L (a₀ - x) r₀),
        abs_of_nonneg (hlin_r₀ ▸ mul_nonneg hε_pos.le (hv_nn r₀)), hlin_r₀] at habs
      rw [hlin_r₀] at hrem_r₀; linarith
    have hdiv_r₀ : ε * (g r₀ - η * ‖x‖ / w r₀) ≤ ‖fun r ↦ (F a₀ r - F x r) / w r‖ := by
      have hstep : ε * (g r₀ - η * ‖x‖ / w r₀) ≤ |(F a₀ r₀ - F x r₀) / w r₀| := by
        rw [abs_div, abs_of_pos (hw r₀)]
        exact (show ε * (g r₀ - η * ‖x‖ / w r₀) = (ε * (v r₀ - η * ‖x‖)) / w r₀ by
          dsimp only [g]; ring).trans_le (div_le_div_of_nonneg_right hlow_r₀ (hw r₀).le)
      exact hstep.trans (by
        simpa only [Real.norm_eq_abs] using norm_le_pi_norm (fun r ↦ (F a₀ r - F x r) / w r) r₀)
    rw [weightedQuot, ha₀_dist]
    have hcancel : g r₀ - η * ‖x‖ / w r₀ ≤ ‖fun r ↦ (F a₀ r - F x r) / w r‖ * ε⁻¹ :=
      (le_mul_inv_iff₀ hε_pos).mpr (by linarith [hdiv_r₀])
    linarith [hη_bound r₀, hr₀]
  rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩

private theorem norm_div_const (u : κ → ℝ) {c : ℝ} (hc : 0 < c) :
    ‖fun r ↦ u r / c‖ = ‖u‖ / c := by
  have heq : (fun r ↦ u r / c) = c⁻¹ • u := by ext r; simp [div_eq_inv_mul]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc), div_eq_inv_mul]

/-- Limit representation of `involutionMixedCondQuotSup` under `HasFDerivWithinAt` on
`involutionFixedSet τ`. -/
theorem tendsto_involutionMixedCondQuotSup {τ : Equiv.Perm ι} (hτ : Function.Involutive τ)
    {F : (ι → ℝ) → (κ → ℝ)} {L : (ι → ℝ) →L[ℝ] (κ → ℝ)} {x : ι → ℝ}
    (hxτ : x ∈ involutionFixedSet τ) (hx : x ≠ 0) (hFx : F x ≠ 0)
    (hF : HasFDerivWithinAt F L (involutionFixedSet τ) x) :
    Tendsto (involutionMixedCondQuotSup τ F x) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (‖(clmMatrix L * involutionProjMatrix τ).entryAbs *ᵥ vecAbs x‖ / ‖F x‖)) := by
  have hκ : Nonempty κ := ⟨Classical.choose (Function.ne_iff.mp hFx)⟩
  have hFx_pos : 0 < ‖F x‖ := norm_pos_iff.mpr hFx
  have ht := tendsto_weightedQuot_sSup hτ hxτ hx hF (fun _ : κ ↦ hFx_pos)
  have hquot : weightedQuot (fun _ : κ ↦ ‖F x‖) F x =
      fun a ↦ (‖F a - F x‖ / ‖F x‖) * (compDist a x)⁻¹ := by
    ext a; rw [weightedQuot]; congr 1; exact norm_div_const (F a - F x) hFx_pos
  rw [hquot, norm_div_const _ hFx_pos] at ht
  rwa [funext (involutionMixedCondQuotSup_def τ F x)]

/-- Closed-form projected Fréchet derivative formula for `involutionMixedCondNumber` under
`HasFDerivWithinAt` on `involutionFixedSet τ`. -/
theorem involutionMixedCondNumber_eq_of_hasFDerivWithinAt {τ : Equiv.Perm ι}
    (hτ : Function.Involutive τ) {F : (ι → ℝ) → (κ → ℝ)} {L : (ι → ℝ) →L[ℝ] (κ → ℝ)}
    {x : ι → ℝ} (hxτ : x ∈ involutionFixedSet τ) (hx : x ≠ 0) (hFx : F x ≠ 0)
    (hF : HasFDerivWithinAt F L (involutionFixedSet τ) x) :
    involutionMixedCondNumber τ F x =
      ‖(clmMatrix L * involutionProjMatrix τ).entryAbs *ᵥ vecAbs x‖ / ‖F x‖ :=
  (tendsto_involutionMixedCondQuotSup hτ hxτ hx hFx hF).limUnder_eq

/-- Limit representation of `involutionCompCondQuotSup` under `HasFDerivWithinAt` on
`involutionFixedSet τ`. -/
theorem tendsto_involutionCompCondQuotSup {τ : Equiv.Perm ι} (hτ : Function.Involutive τ)
    {F : (ι → ℝ) → (κ → ℝ)} {L : (ι → ℝ) →L[ℝ] (κ → ℝ)} {x : ι → ℝ}
    (hxτ : x ∈ involutionFixedSet τ) (hx : x ≠ 0) (hFx : F x ≠ 0)
    (hF : HasFDerivWithinAt F L (involutionFixedSet τ) x) :
    Tendsto (involutionCompCondQuotSup τ F x) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ‖entrywiseDiv ((clmMatrix L * involutionProjMatrix τ).entryAbs *ᵥ vecAbs x)
        (vecAbs (F x))‖) := by
  have hκ : Nonempty κ := ⟨Classical.choose (Function.ne_iff.mp hFx)⟩
  have ht := tendsto_weightedQuot_sSup hτ hxτ hx hF (denomWeight_pos (F x))
  have hquot : weightedQuot (denomWeight (F x)) F x =
      fun a ↦ compDist (F a) (F x) * (compDist a x)⁻¹ := by
    ext a; simp only [weightedQuot, compDist_def]; congr 1
    have hnorm : ‖vecAbs (fun r ↦ (F a r - F x r) / denomWeight (F x) r)‖ =
        ‖vecAbs (entrywiseDiv (F a - F x) (F x))‖ := by
      congr 1; ext r; rw [vecAbs_apply, vecAbs_apply, abs_div,
        abs_of_pos (denomWeight_pos (F x) r), abs_entrywiseDiv_eq_div_denomWeight, Pi.sub_apply]
    simpa only [norm_vecAbs] using hnorm
  have hlim : (fun r ↦ ((clmMatrix L * involutionProjMatrix τ).entryAbs *ᵥ vecAbs x) r /
      denomWeight (F x) r) =
      entrywiseDiv ((clmMatrix L * involutionProjMatrix τ).entryAbs *ᵥ vecAbs x) (vecAbs (F x)) :=
    funext fun r ↦ (entrywiseDiv_vecAbs_eq_div_denomWeight _ (F x) r).symm
  rw [hquot, hlim] at ht; rwa [funext (involutionCompCondQuotSup_def τ F x)]

/-- Closed-form projected Fréchet derivative formula for `involutionComponentwiseCondNumber`
under `HasFDerivWithinAt` on `involutionFixedSet τ`. -/
theorem involutionComponentwiseCondNumber_eq_of_hasFDerivWithinAt {τ : Equiv.Perm ι}
    (hτ : Function.Involutive τ) {F : (ι → ℝ) → (κ → ℝ)} {L : (ι → ℝ) →L[ℝ] (κ → ℝ)}
    {x : ι → ℝ} (hxτ : x ∈ involutionFixedSet τ) (hx : x ≠ 0) (hFx : F x ≠ 0)
    (hF : HasFDerivWithinAt F L (involutionFixedSet τ) x) :
    involutionComponentwiseCondNumber τ F x =
      ‖entrywiseDiv ((clmMatrix L * involutionProjMatrix τ).entryAbs *ᵥ vecAbs x) (vecAbs (F x))‖ :=
  (tendsto_involutionCompCondQuotSup hτ hxτ hx hFx hF).limUnder_eq

/-- Closed-form projected Fréchet derivative formula for `involutionMixedCondNumber` under
full Fréchet differentiability `HasFDerivAt F L x`. -/
theorem involutionMixedCondNumber_eq_of_hasFDerivAt {τ : Equiv.Perm ι}
    (hτ : Function.Involutive τ) {F : (ι → ℝ) → (κ → ℝ)} {L : (ι → ℝ) →L[ℝ] (κ → ℝ)}
    {x : ι → ℝ} (hxτ : x ∈ involutionFixedSet τ) (hx : x ≠ 0) (hFx : F x ≠ 0)
    (hF : HasFDerivAt F L x) :
    involutionMixedCondNumber τ F x =
      ‖(clmMatrix L * involutionProjMatrix τ).entryAbs *ᵥ vecAbs x‖ / ‖F x‖ :=
  involutionMixedCondNumber_eq_of_hasFDerivWithinAt hτ hxτ hx hFx hF.hasFDerivWithinAt

/-- Closed-form projected Fréchet derivative formula for `involutionComponentwiseCondNumber`
under full Fréchet differentiability `HasFDerivAt F L x`. -/
theorem involutionComponentwiseCondNumber_eq_of_hasFDerivAt {τ : Equiv.Perm ι}
    (hτ : Function.Involutive τ) {F : (ι → ℝ) → (κ → ℝ)} {L : (ι → ℝ) →L[ℝ] (κ → ℝ)}
    {x : ι → ℝ} (hxτ : x ∈ involutionFixedSet τ) (hx : x ≠ 0) (hFx : F x ≠ 0)
    (hF : HasFDerivAt F L x) :
    involutionComponentwiseCondNumber τ F x =
      ‖entrywiseDiv ((clmMatrix L * involutionProjMatrix τ).entryAbs *ᵥ vecAbs x) (vecAbs (F x))‖ :=
  involutionComponentwiseCondNumber_eq_of_hasFDerivWithinAt hτ hxτ hx hFx hF.hasFDerivWithinAt

/-- Closed-form projected Fréchet derivative formula for `involutionMixedCondNumber` when `F` is
differentiable at `x` within `U ∩ involutionFixedSet τ` for an open neighborhood `U` of `x`. -/
theorem involutionMixedCondNumber_eq_of_isOpen {τ : Equiv.Perm ι}
    (hτ : Function.Involutive τ) {U : Set (ι → ℝ)} (hU : IsOpen U) {x : ι → ℝ} (hxU : x ∈ U)
    {F : (ι → ℝ) → (κ → ℝ)} {L : (ι → ℝ) →L[ℝ] (κ → ℝ)}
    (hxτ : x ∈ involutionFixedSet τ) (hx : x ≠ 0) (hFx : F x ≠ 0)
    (hF : HasFDerivWithinAt F L (U ∩ involutionFixedSet τ) x) :
    involutionMixedCondNumber τ F x =
      ‖(clmMatrix L * involutionProjMatrix τ).entryAbs *ᵥ vecAbs x‖ / ‖F x‖ := by
  rw [Set.inter_comm, hasFDerivWithinAt_inter (hU.mem_nhds hxU)] at hF
  exact involutionMixedCondNumber_eq_of_hasFDerivWithinAt hτ hxτ hx hFx hF

/-- Closed-form projected Fréchet derivative formula for `involutionComponentwiseCondNumber` when
`F` is differentiable at `x` within `U ∩ involutionFixedSet τ` for an open neighborhood `U` of
`x`. -/
theorem involutionComponentwiseCondNumber_eq_of_isOpen {τ : Equiv.Perm ι}
    (hτ : Function.Involutive τ) {U : Set (ι → ℝ)} (hU : IsOpen U) {x : ι → ℝ} (hxU : x ∈ U)
    {F : (ι → ℝ) → (κ → ℝ)} {L : (ι → ℝ) →L[ℝ] (κ → ℝ)}
    (hxτ : x ∈ involutionFixedSet τ) (hx : x ≠ 0) (hFx : F x ≠ 0)
    (hF : HasFDerivWithinAt F L (U ∩ involutionFixedSet τ) x) :
    involutionComponentwiseCondNumber τ F x =
      ‖entrywiseDiv ((clmMatrix L * involutionProjMatrix τ).entryAbs *ᵥ vecAbs x)
        (vecAbs (F x))‖ := by
  rw [Set.inter_comm, hasFDerivWithinAt_inter (hU.mem_nhds hxU)] at hF
  exact involutionComponentwiseCondNumber_eq_of_hasFDerivWithinAt hτ hxτ hx hFx hF

/-- Limit representation of `mixedCondQuotSup` under `HasFDerivAt F L x`. -/
theorem tendsto_mixedCondQuotSup {F : (ι → ℝ) → (κ → ℝ)} {L : (ι → ℝ) →L[ℝ] (κ → ℝ)}
    {x : ι → ℝ} (hx : x ≠ 0) (hFx : F x ≠ 0) (hF : HasFDerivAt F L x) :
    Tendsto (mixedCondQuotSup F x) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 (‖(clmMatrix L).entryAbs *ᵥ vecAbs x‖ / ‖F x‖)) := by
  classical
  have ht := tendsto_involutionMixedCondQuotSup (τ := Equiv.refl ι) (fun _ ↦ rfl)
    (fun _ ↦ rfl) hx hFx (involutionFixedSet_refl.symm ▸ hasFDerivWithinAt_univ.mpr hF)
  rwa [funext (involutionMixedCondQuotSup_refl F x), involutionProjMatrix_refl,
    Matrix.mul_one] at ht

/-- Closed-form Fréchet derivative formula for the Cucker–Diao–Wei mixed condition number
`m(F, x) = ‖|DF(x)| |x|‖_∞ / ‖F(x)‖_∞`. -/
theorem mixedCondNumber_eq_of_hasFDerivAt {F : (ι → ℝ) → (κ → ℝ)}
    {L : (ι → ℝ) →L[ℝ] (κ → ℝ)} {x : ι → ℝ} (hx : x ≠ 0) (hFx : F x ≠ 0)
    (hF : HasFDerivAt F L x) :
    mixedCondNumber F x = ‖(clmMatrix L).entryAbs *ᵥ vecAbs x‖ / ‖F x‖ :=
  (tendsto_mixedCondQuotSup hx hFx hF).limUnder_eq

/-- Limit representation of `compCondQuotSup` under `HasFDerivAt F L x`. -/
theorem tendsto_compCondQuotSup {F : (ι → ℝ) → (κ → ℝ)} {L : (ι → ℝ) →L[ℝ] (κ → ℝ)}
    {x : ι → ℝ} (hx : x ≠ 0) (hFx : F x ≠ 0) (hF : HasFDerivAt F L x) :
    Tendsto (compCondQuotSup F x) (nhdsWithin 0 (Set.Ioi 0))
      (𝓝 ‖entrywiseDiv ((clmMatrix L).entryAbs *ᵥ vecAbs x) (vecAbs (F x))‖) := by
  classical
  have ht := tendsto_involutionCompCondQuotSup (τ := Equiv.refl ι) (fun _ ↦ rfl)
    (fun _ ↦ rfl) hx hFx (involutionFixedSet_refl.symm ▸ hasFDerivWithinAt_univ.mpr hF)
  rwa [funext (involutionCompCondQuotSup_refl F x), involutionProjMatrix_refl, Matrix.mul_one] at ht

/-- Closed-form Fréchet derivative formula for the Cucker–Diao–Wei componentwise condition number
`c(F, x) = ‖(|DF(x)| |x|) / |F(x)|‖_∞`. -/
theorem componentwiseCondNumber_eq_of_hasFDerivAt {F : (ι → ℝ) → (κ → ℝ)}
    {L : (ι → ℝ) →L[ℝ] (κ → ℝ)} {x : ι → ℝ} (hx : x ≠ 0) (hFx : F x ≠ 0)
    (hF : HasFDerivAt F L x) :
    componentwiseCondNumber F x =
      ‖entrywiseDiv ((clmMatrix L).entryAbs *ᵥ vecAbs x) (vecAbs (F x))‖ :=
  (tendsto_compCondQuotSup hx hFx hF).limUnder_eq

/-- Closed-form Fréchet derivative formula for `mixedCondNumber` on an open domain `U` with
`x ∈ U` and `HasFDerivWithinAt F L U x`. -/
theorem mixedCondNumber_eq_of_isOpen {U : Set (ι → ℝ)} (hU : IsOpen U) {x : ι → ℝ} (hxU : x ∈ U)
    {F : (ι → ℝ) → (κ → ℝ)} {L : (ι → ℝ) →L[ℝ] (κ → ℝ)} (hx : x ≠ 0) (hFx : F x ≠ 0)
    (hF : HasFDerivWithinAt F L U x) :
    mixedCondNumber F x = ‖(clmMatrix L).entryAbs *ᵥ vecAbs x‖ / ‖F x‖ :=
  mixedCondNumber_eq_of_hasFDerivAt hx hFx (hF.hasFDerivAt (hU.mem_nhds hxU))

/-- Closed-form Fréchet derivative formula for `componentwiseCondNumber` on an open domain `U`
with `x ∈ U` and `HasFDerivWithinAt F L U x`. -/
theorem componentwiseCondNumber_eq_of_isOpen {U : Set (ι → ℝ)} (hU : IsOpen U)
    {x : ι → ℝ} (hxU : x ∈ U) {F : (ι → ℝ) → (κ → ℝ)} {L : (ι → ℝ) →L[ℝ] (κ → ℝ)}
    (hx : x ≠ 0) (hFx : F x ≠ 0) (hF : HasFDerivWithinAt F L U x) :
    componentwiseCondNumber F x =
      ‖entrywiseDiv ((clmMatrix L).entryAbs *ᵥ vecAbs x) (vecAbs (F x))‖ :=
  componentwiseCondNumber_eq_of_hasFDerivAt hx hFx (hF.hasFDerivAt (hU.mem_nhds hxU))

/-- Unstructured dominance for `involutionMixedCondNumber`: restricting perturbations to
`involutionFixedSet τ` never exceeds `‖|DF(x)| |x|‖_∞ / ‖F(x)‖_∞`. -/
theorem involutionMixedCondNumber_le_unstructured {τ : Equiv.Perm ι}
    (hτ : Function.Involutive τ) {F : (ι → ℝ) → (κ → ℝ)} {L : (ι → ℝ) →L[ℝ] (κ → ℝ)}
    {x : ι → ℝ} (hxτ : x ∈ involutionFixedSet τ) (hx : x ≠ 0) (hFx : F x ≠ 0)
    (hF : HasFDerivWithinAt F L (involutionFixedSet τ) x) :
    involutionMixedCondNumber τ F x ≤ ‖(clmMatrix L).entryAbs *ᵥ vecAbs x‖ / ‖F x‖ := by
  rw [involutionMixedCondNumber_eq_of_hasFDerivWithinAt hτ hxτ hx hFx hF]
  refine div_le_div_of_nonneg_right ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun r ↦ ?_)
    (norm_nonneg _)
  have hnn : 0 ≤ ((clmMatrix L * involutionProjMatrix τ).entryAbs *ᵥ vecAbs x) r :=
    Finset.sum_nonneg fun c _ ↦ mul_nonneg (entryAbs_nonneg _ r c) (vecAbs_nonneg x c)
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact (entryAbs_mul_involutionProjMatrix_mulVec_le (clmMatrix L) hxτ r).trans
    ((le_abs_self _).trans
      (by simpa only [Real.norm_eq_abs] using
        norm_le_pi_norm ((clmMatrix L).entryAbs *ᵥ vecAbs x) r))

/-- Unstructured dominance for `involutionComponentwiseCondNumber`: restricting perturbations to
`involutionFixedSet τ` never exceeds `‖(|DF(x)| |x|) / |F(x)|‖_∞`. -/
theorem involutionComponentwiseCondNumber_le_unstructured {τ : Equiv.Perm ι}
    (hτ : Function.Involutive τ) {F : (ι → ℝ) → (κ → ℝ)} {L : (ι → ℝ) →L[ℝ] (κ → ℝ)}
    {x : ι → ℝ} (hxτ : x ∈ involutionFixedSet τ) (hx : x ≠ 0) (hFx : F x ≠ 0)
    (hF : HasFDerivWithinAt F L (involutionFixedSet τ) x) :
    involutionComponentwiseCondNumber τ F x ≤
      ‖entrywiseDiv ((clmMatrix L).entryAbs *ᵥ vecAbs x) (vecAbs (F x))‖ := by
  rw [involutionComponentwiseCondNumber_eq_of_hasFDerivWithinAt hτ hxτ hx hFx hF]
  exact norm_entrywiseDiv_mono_of_nonneg
    (fun r ↦ Finset.sum_nonneg fun c _ ↦ mul_nonneg (entryAbs_nonneg _ r c) (vecAbs_nonneg x c))
    (entryAbs_mul_involutionProjMatrix_mulVec_le (clmMatrix L) hxτ) (vecAbs_nonneg (F x))

/-- Under full Fréchet differentiability `HasFDerivAt F L x`, the structured mixed condition
number is bounded above by `mixedCondNumber F x`. -/
theorem involutionMixedCondNumber_le_mixedCondNumber {τ : Equiv.Perm ι}
    (hτ : Function.Involutive τ) {F : (ι → ℝ) → (κ → ℝ)} {L : (ι → ℝ) →L[ℝ] (κ → ℝ)}
    {x : ι → ℝ} (hxτ : x ∈ involutionFixedSet τ) (hx : x ≠ 0) (hFx : F x ≠ 0)
    (hF : HasFDerivAt F L x) :
    involutionMixedCondNumber τ F x ≤ mixedCondNumber F x :=
  (mixedCondNumber_eq_of_hasFDerivAt hx hFx hF).symm ▸
    involutionMixedCondNumber_le_unstructured hτ hxτ hx hFx hF.hasFDerivWithinAt

/-- Under full Fréchet differentiability `HasFDerivAt F L x`, the structured componentwise
condition number is bounded above by `componentwiseCondNumber F x`. -/
theorem involutionComponentwiseCondNumber_le_componentwiseCondNumber {τ : Equiv.Perm ι}
    (hτ : Function.Involutive τ) {F : (ι → ℝ) → (κ → ℝ)} {L : (ι → ℝ) →L[ℝ] (κ → ℝ)}
    {x : ι → ℝ} (hxτ : x ∈ involutionFixedSet τ) (hx : x ≠ 0) (hFx : F x ≠ 0)
    (hF : HasFDerivAt F L x) :
    involutionComponentwiseCondNumber τ F x ≤ componentwiseCondNumber F x :=
  (componentwiseCondNumber_eq_of_hasFDerivAt hx hFx hF).symm ▸
    involutionComponentwiseCondNumber_le_unstructured hτ hxτ hx hFx hF.hasFDerivWithinAt

end FrechetFormulas

/-! ### 5. Concrete `Fin 2` benchmark (`(F x) 1 = 0` and strict structured dominance) -/

section FinTwoBenchmark

/-- Continuous linear benchmark map `F (u₀, u₁) = (u₀, u₀ - u₁)` on `Fin 2 → ℝ`. -/
noncomputable def benchCancelCLM : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u i ↦ if i = 0 then u 0 else u 0 - u 1
      map_add' := fun u v ↦ by ext i; by_cases h : i = 0 <;> simp [h]; ring
      map_smul' := fun c u ↦ by ext i; by_cases h : i = 0 <;> simp [h]; ring }

/-- Underlying function `(u₀, u₁) ↦ (u₀, u₀ - u₁)` on `Fin 2 → ℝ`. -/
noncomputable def benchCancelMap (u : Fin 2 → ℝ) : Fin 2 → ℝ := benchCancelCLM u
/-- Definitional expansion of `benchCancelMap`. -/
theorem benchCancelMap_def (u : Fin 2 → ℝ) : benchCancelMap u = benchCancelCLM u := by rfl
@[simp, grind =] theorem benchCancelMap_apply (u : Fin 2 → ℝ) (i : Fin 2) :
    benchCancelMap u i = if i = 0 then u 0 else u 0 - u 1 := by rfl

/-- Benchmark evaluation point `x = (1, 1) : Fin 2 → ℝ`, fixed by `Equiv.swap 0 1` and satisfying
`(benchCancelMap benchOnes) 1 = 0`. -/
def benchOnes : Fin 2 → ℝ := fun _ ↦ 1
/-- Definitional expansion of `benchOnes`. -/
theorem benchOnes_def : benchOnes = fun _ : Fin 2 ↦ (1 : ℝ) := by rfl
@[simp, grind =] theorem benchOnes_apply (i : Fin 2) : benchOnes i = 1 := by rfl

private theorem benchOnes_ne_zero : benchOnes ≠ 0 := by
  intro h; have h0 : benchOnes 0 = 0 := congr_fun h 0; norm_num at h0
private theorem benchCancelMap_benchOnes_ne_zero : benchCancelMap benchOnes ≠ 0 := by
  intro h; have h0 : benchCancelMap benchOnes 0 = 0 := congr_fun h 0; norm_num at h0

/-- At `x = (1, 1)`, the second coordinate of `benchCancelMap` vanishes (`1 - 1 = 0`), exercising
the zero-denominator branch of Xie–Li–Jin `entrywiseDiv`. -/
theorem benchCancelMap_benchOnes_one : benchCancelMap benchOnes 1 = 0 := by simp

private theorem swap_fin_two_involutive : Function.Involutive (Equiv.swap (0 : Fin 2) 1) :=
  fun i ↦ Equiv.swap_apply_self 0 1 i

private theorem norm_fin_two_ite {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖fun i : Fin 2 ↦ if i = 0 then a else b‖ = max a b := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_trans ha (le_max_left a b))).mpr fun i ↦ ?_) ?_
  · fin_cases i <;> simp [abs_of_nonneg ha, abs_of_nonneg hb]
  · exact max_le
      (by simpa [abs_of_nonneg ha] using norm_le_pi_norm (fun i : Fin 2 ↦ if i = 0 then a else b) 0)
      (by simpa [abs_of_nonneg hb] using norm_le_pi_norm (fun i : Fin 2 ↦ if i = 0 then a else b) 1)

private theorem norm_benchCancelMap_benchOnes : ‖benchCancelMap benchOnes‖ = 1 := by
  have heq : benchCancelMap benchOnes = fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0 := by
    ext i; fin_cases i <;> simp
  rw [heq, norm_fin_two_ite zero_le_one le_rfl]; norm_num

/-- At `x = (1, 1)`, `mixedCondNumber benchCancelMap benchOnes = 2`. -/
theorem mixedCondNumber_benchCancelMap : mixedCondNumber benchCancelMap benchOnes = 2 := by
  rw [mixedCondNumber_eq_of_hasFDerivAt benchOnes_ne_zero benchCancelMap_benchOnes_ne_zero
    benchCancelCLM.hasFDerivAt]
  have hnum : (clmMatrix benchCancelCLM).entryAbs *ᵥ vecAbs benchOnes =
      fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2 := by
    ext i; rw [mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> simp [benchCancelCLM]; norm_num
  rw [hnum, norm_fin_two_ite zero_le_one (by norm_num), norm_benchCancelMap_benchOnes]; norm_num

/-- At `x = (1, 1)`, `componentwiseCondNumber benchCancelMap benchOnes = 2`. -/
theorem componentwiseCondNumber_benchCancelMap :
    componentwiseCondNumber benchCancelMap benchOnes = 2 := by
  rw [componentwiseCondNumber_eq_of_hasFDerivAt benchOnes_ne_zero
    benchCancelMap_benchOnes_ne_zero benchCancelCLM.hasFDerivAt]
  have hdiv : entrywiseDiv ((clmMatrix benchCancelCLM).entryAbs *ᵥ vecAbs benchOnes)
      (vecAbs (benchCancelMap benchOnes)) = fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 2 := by
    ext i; rw [entrywiseDiv_apply, mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> simp [benchCancelCLM]; norm_num
  rw [hdiv, norm_fin_two_ite zero_le_one (by norm_num)]; norm_num

/-- Under the reversal involution `Equiv.swap 0 1` on `Fin 2`, the structured mixed condition
number at `x = (1, 1)` drops strictly from `2` to `1`. -/
theorem involutionMixedCondNumber_benchCancelMap :
    involutionMixedCondNumber (Equiv.swap 0 1) benchCancelMap benchOnes = 1 := by
  rw [involutionMixedCondNumber_eq_of_hasFDerivAt swap_fin_two_involutive (fun _ ↦ rfl)
    benchOnes_ne_zero benchCancelMap_benchOnes_ne_zero benchCancelCLM.hasFDerivAt]
  have hnum : (clmMatrix benchCancelCLM * involutionProjMatrix (Equiv.swap 0 1)).entryAbs *ᵥ
      vecAbs benchOnes = fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0 := by
    ext i; rw [mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, benchCancelCLM]; norm_num
  rw [hnum, norm_fin_two_ite zero_le_one le_rfl, norm_benchCancelMap_benchOnes]; norm_num

/-- Under the reversal involution `Equiv.swap 0 1` on `Fin 2`, the structured componentwise
condition number at `x = (1, 1)` drops strictly from `2` to `1`. -/
theorem involutionComponentwiseCondNumber_benchCancelMap :
    involutionComponentwiseCondNumber (Equiv.swap 0 1) benchCancelMap benchOnes = 1 := by
  rw [involutionComponentwiseCondNumber_eq_of_hasFDerivAt swap_fin_two_involutive (fun _ ↦ rfl)
    benchOnes_ne_zero benchCancelMap_benchOnes_ne_zero benchCancelCLM.hasFDerivAt]
  have hdiv : entrywiseDiv
      ((clmMatrix benchCancelCLM * involutionProjMatrix (Equiv.swap 0 1)).entryAbs *ᵥ
        vecAbs benchOnes) (vecAbs (benchCancelMap benchOnes)) =
      fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0 := by
    ext i; rw [entrywiseDiv_apply, mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, benchCancelCLM]; norm_num
  rw [hdiv, norm_fin_two_ite zero_le_one le_rfl]; norm_num

end FinTwoBenchmark

end Papers.arxiv_2502_04698

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Serban Cristian Tudosie, Alexander Denker,
   Zeljko Kereta, Simon Arridge, "Learning Binary Sampling Patterns for Single-Pixel Imaging
   using Bilevel Optimisation", arXiv:2508.19068 (v2), https://arxiv.org/abs/2508.19068v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.HadamardMatrix.PlugIn
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2508_19068.SignAndSTE

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bilevel Optimization for Binary Single-Pixel Imaging Sampling Patterns

This module formalizes the mathematical framework of Sections I, II, IV.B, IV.D, and IV.G of
Tudosie, Denker, Kereta, and Arridge, *"Learning Binary Sampling Patterns for Single-Pixel
Imaging using Bilevel Optimisation"* (`arXiv:2508.19068v2`):

1. **Binary & Unipolar Sensing Matrices, Sequential Subtraction, and Scrambled Hadamard
   Patterns** (Section I): bipolar $\{-1, 1\}^{M \times N}$ (`Matrix.IsPmOne`) and unipolar
   $\{0, 1\}^{M \times N}$ sampling patterns, sequential measurement subtraction coupling unipolar
   patterns $U$ and their complements $\mathbf{1} - U$, Hadamard orthogonality (`Matrix.IsHadamard`)
   and its invariance under row and column permutations (Scrambled Hadamard patterns), and the
   combinatorial search space cardinality $|\{-1, 1\}^{M \times N}| = 2^{MN}$.
2. **Linear Forward Model, Noising Process, and Empirical Reconstruction Error** (Section I,
   Eqs. 1–2, 5; Section IV.D): linear measurement operator $\mathbf{A}\mathbf{x}$, additive
   noise corruption $P_\xi(\mathbf{y}) = \mathbf{y} + \boldsymbol{\xi}$, squared Euclidean loss
   $\|\mathbf{x} - \hat{\mathbf{x}}\|_2^2$ bridged to `EuclideanSpace ℝ n`, its gradient and
   exact quadratic expansion, and the empirical dataset reconstruction objective.
3. **Relax-and-Penalise (RnP), Exact Penalty Equivalence, and DCAN Multi-Well Potential**
   (Section I, Eqs. 3–4; Section IV.B): box-relaxed matrices $[-a, a]^{M \times N}$, the concave
   RnP penalty $\frac{1}{\varepsilon} \sum_{i,j} (1 - A_{ij})(1 + A_{ij})$, the exact-penalty
   equivalence theorem for $\varepsilon L < 1$, and the fourth-order multi-well potential
   $\frac{1}{\varepsilon} \sum_{i,j} (1 - A_{ij})^2(1 + A_{ij})^2$.
4. **Bilevel Variational Problem and Algorithm 1 Operators** (Section II, Eqs. 6–7 & Algorithm 1):
   lower-level variational reconstruction objective, upper-level empirical bilevel loss, lower-level
   gradient, and Algorithm 1 one-step gradient descent operator.
5. **Reduced Single-Image Bilevel Problem with Canonical Pseudoinverse** (Section IV.G, Eq. 21 &
   Fig. 10): canonical Moore–Penrose pseudoinverse reconstruction (`Matrix.pinv`), exact recovery
   under injective forward operators, measurement consistency, minimum-norm property, Pythagorean
   loss decomposition, and existence of a global binary minimizer.
6. **Concrete Non-Degenerate `2 × 2` Hadamard Witness**: explicit $2 \times 2$ Hadamard sensing
   matrix, its exact Moore–Penrose pseudoinverse $(1/2) H^\top$, and simultaneous vanishing of the
   RnP penalty, multi-well potential, and reduced bilevel loss.

## Main declarations

* `Papers.arxiv_2508_19068.IsUnipolarMatrix`, `Papers.arxiv_2508_19068.complementUnipolar`,
  `Papers.arxiv_2508_19068.unipolarToBipolar`, `Papers.arxiv_2508_19068.scrambledHadamard`,
  `Papers.arxiv_2508_19068.boolMatrixEquivPmOneMatrix`,
  `Papers.arxiv_2508_19068.card_pmOneMatrix`
* `Papers.arxiv_2508_19068.forwardOp`, `Papers.arxiv_2508_19068.noisyForwardOp`,
  `Papers.arxiv_2508_19068.additiveNoise`, `Papers.arxiv_2508_19068.sqLoss`,
  `Papers.arxiv_2508_19068.sqLoss_eq_norm_toLp_sq`, `Papers.arxiv_2508_19068.gradSqLoss`,
  `Papers.arxiv_2508_19068.empiricalLoss`
* `Papers.arxiv_2508_19068.IsBoxRelaxed`, `Papers.arxiv_2508_19068.rnpPenalty`,
  `Papers.arxiv_2508_19068.rnpPenalty_exact_penalty`,
  `Papers.arxiv_2508_19068.multiWellPenalty`
* `Papers.arxiv_2508_19068.lowerLevelObjective`,
  `Papers.arxiv_2508_19068.IsLowerLevelMinimizer`,
  `Papers.arxiv_2508_19068.upperLevelObjective`, `Papers.arxiv_2508_19068.lowerLevelGrad`,
  `Papers.arxiv_2508_19068.gradientStepOp`
* `Papers.arxiv_2508_19068.pinvReconstruct`, `Papers.arxiv_2508_19068.reducedBilevelLoss`,
  `Papers.arxiv_2508_19068.pinvReconstruct_min_norm`,
  `Papers.arxiv_2508_19068.sqLoss_pinvReconstruct_pythagoras`,
  `Papers.arxiv_2508_19068.exists_pmOneMatrix_global_minimizer`
* `Papers.arxiv_2508_19068.hadamard2`, `Papers.arxiv_2508_19068.isHadamard_hadamard2`,
  `Papers.arxiv_2508_19068.pinv_hadamard2`,
  `Papers.arxiv_2508_19068.hadamard2_zero_penalties_and_loss`

## Source correspondence

* Section I, lines 104–176 (Eqs. 1–5)
* Section II, lines 207–288 (Eqs. 6–8, Algorithm 1)
* Section IV.B, line 497 (RnP exact penalty equivalence)
* Section IV.D, line 537 (additive noise corruption)
* Section IV.G, lines 591–615 (Eq. 21 & Fig. 10, reduced single-image bilevel problem)

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_19068

open scoped BigOperators Matrix

/-! ### 1. Binary & Unipolar Patterns, Sequential Subtraction, and Scrambled Hadamard -/

theorem entry_sq_of_isPmOne {m n : Type*} {A : Matrix m n ℝ}
    (hA : A.IsPmOne) (i : m) (j : n) : A i j ^ 2 = 1 := by
  rcases hA i j with h | h <;> simp [h]

theorem abs_entry_of_isPmOne {m n : Type*} {A : Matrix m n ℝ}
    (hA : A.IsPmOne) (i : m) (j : n) : |A i j| = 1 := by
  rcases hA i j with h | h <;> simp [h]

/-- A matrix `U ∈ ℝ^{m × n}` is a unipolar binary sampling matrix if every entry lies in
`{0, 1}`, modeling physical micromirror states (Section I, lines 113–117). -/
def IsUnipolarMatrix {m n : Type*} (U : Matrix m n ℝ) : Prop :=
  ∀ i j, U i j = 0 ∨ U i j = 1

theorem isUnipolarMatrix_iff {m n : Type*} {U : Matrix m n ℝ} :
    IsUnipolarMatrix U ↔ ∀ i j, U i j = 0 ∨ U i j = 1 := by
  rfl

/-- The complementary unipolar pattern `1 - U` with entries `1 - U_{ij}`
(Section I, lines 116–117). -/
def complementUnipolar {m n : Type*} (U : Matrix m n ℝ) : Matrix m n ℝ :=
  Matrix.of fun i j ↦ 1 - U i j

@[simp]
theorem complementUnipolar_apply {m n : Type*} (U : Matrix m n ℝ) (i : m) (j : n) :
    complementUnipolar U i j = 1 - U i j := by
  rfl

/-- Sequential measurement subtraction converting a unipolar pattern `U ∈ {0, 1}^{m × n}` and its
complement `1 - U` into a bipolar pattern `U - (1 - U) ∈ {-1, 1}^{m × n}`
(Section I, lines 116–117). -/
def unipolarToBipolar {m n : Type*} (U : Matrix m n ℝ) : Matrix m n ℝ :=
  U - complementUnipolar U

theorem unipolarToBipolar_apply {m n : Type*} (U : Matrix m n ℝ) (i : m) (j : n) :
    unipolarToBipolar U i j = 2 * U i j - 1 := by
  change U i j - (1 - U i j) = 2 * U i j - 1
  ring

theorem isUnipolarMatrix_complementUnipolar {m n : Type*} {U : Matrix m n ℝ}
    (hU : IsUnipolarMatrix U) : IsUnipolarMatrix (complementUnipolar U) := by
  intro i j
  rcases hU i j with h | h
  · right; simp [h]
  · left; simp [h]

theorem isPmOne_unipolarToBipolar {m n : Type*} {U : Matrix m n ℝ}
    (hU : IsUnipolarMatrix U) : (unipolarToBipolar U).IsPmOne := by
  intro i j
  rw [unipolarToBipolar_apply]
  rcases hU i j with h | h
  · right; linarith
  · left; linarith

/-- Sequential measurement subtraction: applying `unipolarToBipolar U` to a target image `x`
equals subtracting the complementary unipolar measurement from the direct unipolar measurement
(Section I, lines 116–117). -/
theorem unipolarToBipolar_mulVec {m n : Type*} (U : Matrix m n ℝ) [Fintype n] (x : n → ℝ) :
    (unipolarToBipolar U).mulVec x = U.mulVec x - (complementUnipolar U).mulVec x := by
  ext i
  change ∑ j, (U i j - (1 - U i j)) * x j =
    (∑ j, U i j * x j) - ∑ j, (1 - U i j) * x j
  simp [sub_mul, Finset.sum_sub_distrib]

/-- A Scrambled Hadamard (SH) pattern obtained by permuting rows by `πr` and columns by `πc`
(Section I, lines 131–133). -/
def scrambledHadamard {m n : Type*} (πr : m ≃ m) (πc : n ≃ n) (H : Matrix m n ℝ) :
    Matrix m n ℝ :=
  Matrix.submatrix H πr πc

theorem scrambledHadamard_def {m n : Type*} (πr : m ≃ m) (πc : n ≃ n) (H : Matrix m n ℝ) :
    scrambledHadamard πr πc H = Matrix.submatrix H πr πc := by
  rfl

theorem isPmOne_scrambledHadamard {m n : Type*} (πr : m ≃ m) (πc : n ≃ n)
    {H : Matrix m n ℝ} (hH : H.IsPmOne) :
    (scrambledHadamard πr πc H).IsPmOne := by
  rw [scrambledHadamard_def]
  exact hH.submatrix πr πc

/-- Row and column permutations of a Hadamard matrix preserve `Matrix.IsHadamard`
(Section I, lines 131–133). -/
theorem isHadamard_scrambledHadamard {n : Type*} [Fintype n] [DecidableEq n]
    (πr πc : n ≃ n) {H : Matrix n n ℝ} (hH : H.IsHadamard) :
    (scrambledHadamard πr πc H).IsHadamard := by
  rw [scrambledHadamard_def, Matrix.isHadamard_submatrix_equiv_iff]
  exact hH

/-- Explicit equivalence between Boolean matrices `Matrix m n Bool` and bipolar `±1` matrices
`{A : Matrix m n ℝ // A.IsPmOne}` mapping `true ↦ 1` and `false ↦ -1`. -/
def boolMatrixEquivPmOneMatrix (m n : Type*) :
    Matrix m n Bool ≃ {A : Matrix m n ℝ // A.IsPmOne} where
  toFun B :=
    ⟨Matrix.of fun i j ↦ if B i j then (1 : ℝ) else -1, fun i j ↦ by
      by_cases h : B i j <;> simp [h]⟩
  invFun A := Matrix.of fun i j ↦ decide (A.1 i j = 1)
  left_inv B := by
    ext i j
    cases h : B i j <;> norm_num [h]
  right_inv A := by
    ext i j
    rcases A.2 i j with h | h <;> norm_num [h]

/-- The combinatorial search space of bipolar sampling patterns `{-1, 1}^{m × n}` has exact
cardinality `2^{|m| · |n|}` (Section I, line 157). -/
theorem card_pmOneMatrix (m n : Type*) [Fintype m] [Fintype n] :
    Nat.card {A : Matrix m n ℝ // A.IsPmOne} = 2 ^ (Fintype.card m * Fintype.card n) := by
  classical
  have heq : Nat.card {A : Matrix m n ℝ // A.IsPmOne} = Nat.card (m → n → Bool) :=
    (Nat.card_congr (boolMatrixEquivPmOneMatrix m n)).symm
  rw [heq, Nat.card_eq_fintype_card]
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_bool]
  rw [← pow_mul, mul_comm]

/-! ### 2. Linear Forward Model, Additive Noise, Squared L² Loss, and Empirical Loss -/

/-- The single-pixel imaging linear forward measurement operator `y = A x`
(Section I, Eq. 1, line 106). -/
def forwardOp {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (x : n → ℝ) : m → ℝ :=
  A.mulVec x

theorem forwardOp_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (x : n → ℝ) :
    forwardOp A x = A.mulVec x := by
  rfl

@[simp]
theorem forwardOp_apply {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (x : n → ℝ) (i : m) :
    forwardOp A x i = ∑ j, A i j * x j := by
  rfl

theorem forwardOp_add {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (x z : n → ℝ) :
    forwardOp A (x + z) = forwardOp A x + forwardOp A z := by
  simpa only [forwardOp_def] using Matrix.mulVec_add A x z

theorem forwardOp_smul {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (c : ℝ) (x : n → ℝ) :
    forwardOp A (c • x) = c • forwardOp A x := by
  simpa only [forwardOp_def] using Matrix.mulVec_smul A c x

/-- Noisy measurement forward model `y = P(A x)` with noise corruption operator `P`
(Section I, Eq. 1, line 106). -/
def noisyForwardOp {m n : Type*} [Fintype n] (P : (m → ℝ) → (m → ℝ))
    (A : Matrix m n ℝ) (x : n → ℝ) : m → ℝ :=
  P (forwardOp A x)

theorem noisyForwardOp_def {m n : Type*} [Fintype n] (P : (m → ℝ) → (m → ℝ))
    (A : Matrix m n ℝ) (x : n → ℝ) :
    noisyForwardOp P A x = P (forwardOp A x) := by
  rfl

/-- Additive noise corruption process `P_ξ(y) = y + ξ` (Section IV.D, line 537). -/
def additiveNoise {m : Type*} (ξ : m → ℝ) (y : m → ℝ) : m → ℝ :=
  y + ξ

theorem additiveNoise_def {m : Type*} (ξ : m → ℝ) (y : m → ℝ) :
    additiveNoise ξ y = y + ξ := by
  rfl

@[simp]
theorem additiveNoise_zero {m : Type*} (y : m → ℝ) :
    additiveNoise (0 : m → ℝ) y = y := by
  rw [additiveNoise_def, add_zero]

/-- Squared Euclidean reconstruction loss `L(x, xHat) = ‖x - xHat‖_2^2 = ∑_j (x_j - xHat_j)^2`
(Section I, line 147). -/
def sqLoss {n : Type*} [Fintype n] (x xHat : n → ℝ) : ℝ :=
  ∑ j, (x j - xHat j) ^ 2

theorem sqLoss_def {n : Type*} [Fintype n] (x xHat : n → ℝ) :
    sqLoss x xHat = ∑ j, (x j - xHat j) ^ 2 := by
  rfl

/-- Bridge identifying `sqLoss` with the squared norm in canonical `EuclideanSpace ℝ n`. -/
theorem sqLoss_eq_norm_toLp_sq {n : Type*} [Fintype n] (x xHat : n → ℝ) :
    sqLoss x xHat = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ n) - WithLp.toLp 2 xHat‖ ^ 2 := by
  rw [sqLoss_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

theorem sqLoss_nonneg {n : Type*} [Fintype n] (x xHat : n → ℝ) :
    0 ≤ sqLoss x xHat := by
  rw [sqLoss_def]
  exact Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j - xHat j)

@[simp]
theorem sqLoss_self {n : Type*} [Fintype n] (x : n → ℝ) :
    sqLoss x x = 0 := by
  simp [sqLoss_def]

theorem sqLoss_comm {n : Type*} [Fintype n] (x xHat : n → ℝ) :
    sqLoss x xHat = sqLoss xHat x := by
  rw [sqLoss_def, sqLoss_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem sqLoss_eq_zero_iff {n : Type*} [Fintype n] (x xHat : n → ℝ) :
    sqLoss x xHat = 0 ↔ x = xHat := by
  constructor
  · intro h
    rw [sqLoss_def] at h
    have hall : ∀ j ∈ Finset.univ, (x j - xHat j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (x j - xHat j)).mp h
    ext j
    have hj := sq_eq_zero_iff.mp (hall j (Finset.mem_univ j))
    linarith
  · rintro rfl
    exact sqLoss_self x

/-- Gradient of `sqLoss x` with respect to the reconstructed image `xHat`,
`∇_{xHat} ‖x - xHat‖_2^2 = 2 (xHat - x)` (Section II, Algorithm 1 line 13). -/
def gradSqLoss {n : Type*} (x xHat : n → ℝ) : n → ℝ :=
  fun j ↦ 2 * (xHat j - x j)

theorem gradSqLoss_def {n : Type*} (x xHat : n → ℝ) :
    gradSqLoss x xHat = fun j ↦ 2 * (xHat j - x j) := by
  rfl

/-- Exact second-order Taylor expansion of `sqLoss x` around `xHat` along perturbation `δ`. -/
theorem sqLoss_add_right {n : Type*} [Fintype n] (x xHat δ : n → ℝ) :
    sqLoss x (xHat + δ) =
      sqLoss x xHat + (∑ j, gradSqLoss x xHat j * δ j) + ∑ j, δ j ^ 2 := by
  simp only [sqLoss_def, gradSqLoss_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Empirical dataset reconstruction loss `(1 / K) ∑_{i=1}^K L(x_i, R(P(A x_i)))`
(Section I, Eqs. 2 and 5, lines 145, 174). -/
def empiricalLoss {k m n : Type*} [Fintype k] [Fintype n]
    (D : k → n → ℝ) (R : (m → ℝ) → (n → ℝ)) (P : (m → ℝ) → (m → ℝ))
    (A : Matrix m n ℝ) : ℝ :=
  (1 / (Fintype.card k : ℝ)) * ∑ i, sqLoss (D i) (R (noisyForwardOp P A (D i)))

theorem empiricalLoss_def {k m n : Type*} [Fintype k] [Fintype n]
    (D : k → n → ℝ) (R : (m → ℝ) → (n → ℝ)) (P : (m → ℝ) → (m → ℝ))
    (A : Matrix m n ℝ) :
    empiricalLoss D R P A =
      (1 / (Fintype.card k : ℝ)) * ∑ i, sqLoss (D i) (R (noisyForwardOp P A (D i))) := by
  rfl

theorem empiricalLoss_nonneg {k m n : Type*} [Fintype k] [Fintype n]
    (D : k → n → ℝ) (R : (m → ℝ) → (n → ℝ)) (P : (m → ℝ) → (m → ℝ))
    (A : Matrix m n ℝ) :
    0 ≤ empiricalLoss D R P A := by
  rw [empiricalLoss_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sqLoss_nonneg _ _)

theorem empiricalLoss_eq_zero_iff {k m n : Type*} [Fintype k] [Nonempty k] [Fintype n]
    (D : k → n → ℝ) (R : (m → ℝ) → (n → ℝ)) (P : (m → ℝ) → (m → ℝ))
    (A : Matrix m n ℝ) :
    empiricalLoss D R P A = 0 ↔ ∀ i, R (noisyForwardOp P A (D i)) = D i := by
  rw [empiricalLoss_def]
  have hcard : (1 / (Fintype.card k : ℝ)) ≠ 0 :=
    one_div_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  rw [mul_eq_zero, or_iff_right hcard,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sqLoss_nonneg _ _]
  refine ⟨fun h i ↦ (sqLoss_eq_zero_iff _ _).mp (h i (Finset.mem_univ i)) |>.symm,
    fun h i _ ↦ (sqLoss_eq_zero_iff _ _).mpr (h i).symm⟩

/-! ### 3. Relax-and-Penalise (RnP), Exact Penalty Equivalence, and Multi-Well Potential -/

/-- Box constraint `A ∈ [-a, a]^{m × n}` relaxing the discrete constraint `{-1, 1}^{m × n}`
(Section I, lines 160–163). -/
def IsBoxRelaxed {m n : Type*} (a : ℝ) (A : Matrix m n ℝ) : Prop :=
  ∀ i j, A i j ∈ Set.Icc (-a) a

theorem isBoxRelaxed_iff {m n : Type*} {a : ℝ} {A : Matrix m n ℝ} :
    IsBoxRelaxed a A ↔ ∀ i j, A i j ∈ Set.Icc (-a) a := by
  rfl

theorem isBoxRelaxed_one_of_isPmOne {m n : Type*} {A : Matrix m n ℝ}
    (hA : A.IsPmOne) : IsBoxRelaxed 1 A := by
  intro i j
  rcases hA i j with h | h <;> constructor <;> linarith

/-- Relax-and-Penalise (RnP) concave penalty `(1 / ε) ∑_{i,j} (1 - A_{ij})(1 + A_{ij})`
(Section I, Eq. 3, line 162). -/
def rnpPenalty {m n : Type*} [Fintype m] [Fintype n] (ε : ℝ) (A : Matrix m n ℝ) : ℝ :=
  (1 / ε) * ∑ i, ∑ j, (1 - A i j) * (1 + A i j)

theorem rnpPenalty_def {m n : Type*} [Fintype m] [Fintype n] (ε : ℝ) (A : Matrix m n ℝ) :
    rnpPenalty ε A = (1 / ε) * ∑ i, ∑ j, (1 - A i j) * (1 + A i j) := by
  rfl

theorem rnpPenalty_eq_sum_one_sub_sq {m n : Type*} [Fintype m] [Fintype n]
    (ε : ℝ) (A : Matrix m n ℝ) :
    rnpPenalty ε A = (1 / ε) * ∑ i, ∑ j, (1 - A i j ^ 2) := by
  rw [rnpPenalty_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private theorem one_sub_sq_nonneg_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ 1 - x ^ 2 := by
  have h1 : 0 ≤ 1 - x := by linarith [hx.2]
  have h2 : 0 ≤ 1 + x := by linarith [hx.1]
  have h3 : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  rw [h3]
  exact mul_nonneg h1 h2

private theorem abs_sub_binarySign_le_one_sub_sq {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |t - binarySign t| ≤ 1 - t ^ 2 := by
  by_cases h0 : 0 ≤ t
  · rw [binarySign_of_nonneg h0, abs_of_nonpos (by linarith [ht.2])]
    nlinarith [ht.2]
  · have hneg : t < 0 := not_le.mp h0
    rw [binarySign_of_neg hneg, sub_neg_eq_add, abs_of_nonneg (by linarith [ht.1])]
    nlinarith [ht.1]

theorem rnpPenalty_nonneg {m n : Type*} [Fintype m] [Fintype n] {ε : ℝ} (hε : 0 < ε)
    {A : Matrix m n ℝ} (hA : IsBoxRelaxed 1 A) :
    0 ≤ rnpPenalty ε A := by
  rw [rnpPenalty_eq_sum_one_sub_sq]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
  exact one_sub_sq_nonneg_of_mem_Icc (hA i j)

theorem rnpPenalty_eq_zero_of_isPmOne {m n : Type*} [Fintype m] [Fintype n]
    {ε : ℝ} (A : Matrix m n ℝ) (hA : A.IsPmOne) :
    rnpPenalty ε A = 0 := by
  rw [rnpPenalty_eq_sum_one_sub_sq]
  simp [entry_sq_of_isPmOne hA]

/-- On the box `[-1, 1]^{m × n}`, the RnP penalty vanishes if and only if `A` is a bipolar `±1`
matrix (Section I, lines 160–164). -/
theorem rnpPenalty_eq_zero_iff_isPmOne {m n : Type*} [Fintype m] [Fintype n]
    {ε : ℝ} (hε : 0 < ε) {A : Matrix m n ℝ} (hA : IsBoxRelaxed 1 A) :
    rnpPenalty ε A = 0 ↔ A.IsPmOne := by
  constructor
  · intro h
    rw [rnpPenalty_eq_sum_one_sub_sq] at h
    have hε' : (1 / ε) ≠ 0 := one_div_ne_zero hε.ne'
    have hsum : (∑ i, ∑ j, (1 - A i j ^ 2)) = 0 := (mul_eq_zero.mp h).resolve_left hε'
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      one_sub_sq_nonneg_of_mem_Icc (hA i j)).mp hsum
    intro i j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      one_sub_sq_nonneg_of_mem_Icc (hA i k)).mp (hi i (Finset.mem_univ i)) j (Finset.mem_univ j)
    have hmul : (A i j - 1) * (A i j + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · left; linarith
    · right; linarith
  · exact rnpPenalty_eq_zero_of_isPmOne A

@[simp]
theorem rnpPenalty_matrixSign {m n : Type*} [Fintype m] [Fintype n]
    (ε : ℝ) (Z : Matrix m n ℝ) :
    rnpPenalty ε (matrixSign Z) = 0 :=
  rnpPenalty_eq_zero_of_isPmOne (matrixSign Z) (isPmOne_matrixSign Z)

/-- **RnP exact-penalty rounding inequality (Section IV.B, line 497 / Lucidi–Rinaldi 2010).**
If `f` is `L`-Lipschitz on the unit box `[-1, 1]^{m × n}` with respect to entrywise `ℓ₁` distance
and `ε * L < 1`, then rounding `A` via `matrixSign` never increases `f A + rnpPenalty ε A`, and
strictly decreases it whenever `A` is not binary. -/
theorem rnpPenalty_exact_penalty_rounding {m n : Type*} [Fintype m] [Fintype n]
    {f : Matrix m n ℝ → ℝ} {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) (hεL : ε * L < 1)
    (hf : ∀ A B : Matrix m n ℝ, IsBoxRelaxed 1 A → IsBoxRelaxed 1 B →
      |f A - f B| ≤ L * ∑ i, ∑ j, |A i j - B i j|)
    {A : Matrix m n ℝ} (hA : IsBoxRelaxed 1 A) :
    f (matrixSign A) ≤ f A + rnpPenalty ε A ∧
      (¬ A.IsPmOne → f (matrixSign A) < f A + rnpPenalty ε A) := by
  set D : ℝ := ∑ i, ∑ j, (1 - A i j ^ 2)
  have hD_nonneg : 0 ≤ D :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      one_sub_sq_nonneg_of_mem_Icc (hA i j)
  have hSbox : IsBoxRelaxed 1 (matrixSign A) :=
    isBoxRelaxed_one_of_isPmOne (isPmOne_matrixSign A)
  have hlip : f (matrixSign A) - f A ≤ L * D := by
    have h1 : f (matrixSign A) - f A ≤ |f A - f (matrixSign A)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    have h2 := hf A (matrixSign A) hA hSbox
    have h3 : ∑ i, ∑ j, |A i j - matrixSign A i j| ≤ D :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        simpa only [matrixSign_apply] using abs_sub_binarySign_le_one_sub_sq (hA i j)
    exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 hL))
  have hL_lt : L < 1 / ε := by rw [lt_div_iff₀ hε]; linarith
  have hrnp : rnpPenalty ε A = (1 / ε) * D := rnpPenalty_eq_sum_one_sub_sq ε A
  refine ⟨by rw [hrnp]; nlinarith, fun hnot ↦ ?_⟩
  have hne : rnpPenalty ε A ≠ 0 := mt (rnpPenalty_eq_zero_iff_isPmOne hε hA).mp hnot
  have hpos : 0 < rnpPenalty ε A := lt_of_le_of_ne (rnpPenalty_nonneg hε hA) hne.symm
  have hD_pos : 0 < D := by rw [hrnp] at hpos; exact pos_of_mul_pos_right hpos (by positivity)
  rw [hrnp]
  nlinarith

/-- **Exact penalty equivalence for Relax-and-Penalise (Section IV.B, line 497).**
For any `L`-Lipschitz objective `f` on `[-1, 1]^{m × n}` (with respect to entrywise `ℓ₁` distance)
and penalty parameter `ε > 0` satisfying `ε * L < 1`, `A_star` globally minimizes
`A ↦ f A + rnpPenalty ε A` over `[-1, 1]^{m × n}` if and only if `A_star.IsPmOne` and `A_star`
globally minimizes `f` over `{-1, 1}^{m × n}`. -/
theorem rnpPenalty_exact_penalty {m n : Type*} [Fintype m] [Fintype n]
    {f : Matrix m n ℝ → ℝ} {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 < ε) (hεL : ε * L < 1)
    (hf : ∀ A B : Matrix m n ℝ, IsBoxRelaxed 1 A → IsBoxRelaxed 1 B →
      |f A - f B| ≤ L * ∑ i, ∑ j, |A i j - B i j|)
    (A_star : Matrix m n ℝ) :
    (IsBoxRelaxed 1 A_star ∧
      ∀ A : Matrix m n ℝ, IsBoxRelaxed 1 A →
        f A_star + rnpPenalty ε A_star ≤ f A + rnpPenalty ε A) ↔
    (A_star.IsPmOne ∧ ∀ A : Matrix m n ℝ, A.IsPmOne → f A_star ≤ f A) := by
  constructor
  · rintro ⟨hBox, hMin⟩
    have hPm : A_star.IsPmOne := by
      by_contra hnot
      have hlt := (rnpPenalty_exact_penalty_rounding hL hε hεL hf hBox).2 hnot
      have hle := hMin (matrixSign A_star) (isBoxRelaxed_one_of_isPmOne (isPmOne_matrixSign A_star))
      rw [rnpPenalty_matrixSign, add_zero] at hle
      linarith
    refine ⟨hPm, fun A hA ↦ ?_⟩
    have hle := hMin A (isBoxRelaxed_one_of_isPmOne hA)
    rw [rnpPenalty_eq_zero_of_isPmOne A_star hPm, rnpPenalty_eq_zero_of_isPmOne A hA,
      add_zero, add_zero] at hle
    exact hle
  · rintro ⟨hPm, hMin⟩
    refine ⟨isBoxRelaxed_one_of_isPmOne hPm, fun A hA ↦ ?_⟩
    rw [rnpPenalty_eq_zero_of_isPmOne A_star hPm, add_zero]
    exact (hMin (matrixSign A) (isPmOne_matrixSign A)).trans
      (rnpPenalty_exact_penalty_rounding hL hε hεL hf hA).1

/-- DCAN fourth-order multi-well potential penalty
`(1 / ε) ∑_{i,j} (1 - A_{ij})^2 (1 + A_{ij})^2` (Section I, Eq. 4,
line 168). -/
def multiWellPenalty {m n : Type*} [Fintype m] [Fintype n] (ε : ℝ) (A : Matrix m n ℝ) : ℝ :=
  (1 / ε) * ∑ i, ∑ j, (1 - A i j) ^ 2 * (1 + A i j) ^ 2

theorem multiWellPenalty_def {m n : Type*} [Fintype m] [Fintype n]
    (ε : ℝ) (A : Matrix m n ℝ) :
    multiWellPenalty ε A = (1 / ε) * ∑ i, ∑ j, (1 - A i j) ^ 2 * (1 + A i j) ^ 2 := by
  rfl

theorem multiWellPenalty_eq_sum_one_sub_sq_sq {m n : Type*} [Fintype m] [Fintype n]
    (ε : ℝ) (A : Matrix m n ℝ) :
    multiWellPenalty ε A = (1 / ε) * ∑ i, ∑ j, (1 - A i j ^ 2) ^ 2 := by
  rw [multiWellPenalty_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem multiWellPenalty_nonneg {m n : Type*} [Fintype m] [Fintype n]
    {ε : ℝ} (hε : 0 < ε) (A : Matrix m n ℝ) :
    0 ≤ multiWellPenalty ε A := by
  rw [multiWellPenalty_eq_sum_one_sub_sq_sq]
  refine mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

/-- Unlike the RnP penalty, the multi-well potential is non-negative on all of `ℝ^{m × n}` and
vanishes if and only if `A ∈ {-1, 1}^{m × n}` without requiring a box constraint
(Section I, lines 166–170). -/
theorem multiWellPenalty_eq_zero_iff_isPmOne {m n : Type*} [Fintype m] [Fintype n]
    {ε : ℝ} (hε : 0 < ε) (A : Matrix m n ℝ) :
    multiWellPenalty ε A = 0 ↔ A.IsPmOne := by
  rw [multiWellPenalty_eq_sum_one_sub_sq_sq]
  have hε' : (1 / ε) ≠ 0 := one_div_ne_zero hε.ne'
  rw [mul_eq_zero, or_iff_right hε']
  constructor
  · intro hsum i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
      Finset.sum_nonneg fun j _ ↦ sq_nonneg (1 - A i j ^ 2)).mp hsum i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      sq_nonneg (1 - A i j ^ 2)).mp hi j (Finset.mem_univ j)
    have hsq := sq_eq_zero_iff.mp hj
    have hmul : (A i j - 1) * (A i j + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h1 | h2
    · left; linarith
    · right; linarith
  · intro hA
    simp [entry_sq_of_isPmOne hA]

/-- On the unit box `[-1, 1]^{m × n}`, the fourth-order multi-well penalty is bounded above by
the quadratic RnP penalty. -/
theorem multiWellPenalty_le_rnpPenalty {m n : Type*} [Fintype m] [Fintype n]
    {ε : ℝ} (hε : 0 < ε) {A : Matrix m n ℝ} (hA : IsBoxRelaxed 1 A) :
    multiWellPenalty ε A ≤ rnpPenalty ε A := by
  rw [multiWellPenalty_eq_sum_one_sub_sq_sq, rnpPenalty_eq_sum_one_sub_sq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have h0 : 0 ≤ 1 - A i j ^ 2 := one_sub_sq_nonneg_of_mem_Icc (hA i j)
  have h1 : 1 - A i j ^ 2 ≤ 1 := by linarith [sq_nonneg (A i j)]
  nlinarith

@[simp]
theorem multiWellPenalty_matrixSign {m n : Type*} [Fintype m] [Fintype n]
    (ε : ℝ) (Z : Matrix m n ℝ) :
    multiWellPenalty ε (matrixSign Z) = 0 := by
  rw [multiWellPenalty_eq_sum_one_sub_sq_sq]
  simp

/-! ### 4. Bilevel Variational Problem and Algorithm 1 Operator Definitions -/

/-- Lower-level variational reconstruction objective
`(1 / 2) ‖A x - y‖_2^2 + α J(x)` (Section II, Eq. 7, line 216). -/
def lowerLevelObjective {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (α : ℝ) (y : m → ℝ) (J : (n → ℝ) → ℝ) (x : n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * sqLoss (A.mulVec x) y + α * J x

theorem lowerLevelObjective_def {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (α : ℝ) (y : m → ℝ) (J : (n → ℝ) → ℝ) (x : n → ℝ) :
    lowerLevelObjective A α y J x = (1 / 2 : ℝ) * sqLoss (A.mulVec x) y + α * J x := by
  rfl

/-- Predicate asserting that `xHat` is a global minimizer of the lower-level variational
reconstruction problem (Section II, Eq. 7, line 216). -/
def IsLowerLevelMinimizer {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (α : ℝ) (y : m → ℝ) (J : (n → ℝ) → ℝ) (xHat : n → ℝ) : Prop :=
  ∀ x : n → ℝ, lowerLevelObjective A α y J xHat ≤ lowerLevelObjective A α y J x

theorem isLowerLevelMinimizer_iff {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {α : ℝ} {y : m → ℝ} {J : (n → ℝ) → ℝ} {xHat : n → ℝ} :
    IsLowerLevelMinimizer A α y J xHat ↔
      ∀ x : n → ℝ, lowerLevelObjective A α y J xHat ≤ lowerLevelObjective A α y J x := by
  rfl

/-- Upper-level empirical bilevel objective `∑_i ‖x_i - xHat(sgn(Z), α; P_i(sgn(Z) x_i))‖_2^2`
(Section II, Eq. 6, line 214). -/
def upperLevelObjective {k m n : Type*} [Fintype k] [Fintype n]
    (D : k → n → ℝ) (xHat : Matrix m n ℝ → ℝ → (m → ℝ) → (n → ℝ))
    (P : k → (m → ℝ) → (m → ℝ)) (Z : Matrix m n ℝ) (α : ℝ) : ℝ :=
  ∑ i : k, sqLoss (D i) (xHat (matrixSign Z) α (P i ((matrixSign Z).mulVec (D i))))

theorem upperLevelObjective_def {k m n : Type*} [Fintype k] [Fintype n]
    (D : k → n → ℝ) (xHat : Matrix m n ℝ → ℝ → (m → ℝ) → (n → ℝ))
    (P : k → (m → ℝ) → (m → ℝ)) (Z : Matrix m n ℝ) (α : ℝ) :
    upperLevelObjective D xHat P Z α =
      ∑ i : k, sqLoss (D i) (xHat (matrixSign Z) α (P i ((matrixSign Z).mulVec (D i)))) := by
  rfl

/-- First-order gradient of the lower-level variational objective with respect to `x`:
`A^T (A x - y) + α ∇_x J(x)` (Section II, Algorithm 1 line 12, line 282). -/
def lowerLevelGrad {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (α : ℝ) (y : m → ℝ) (gradJ : (n → ℝ) → (n → ℝ)) (x : n → ℝ) : n → ℝ :=
  A.transpose.mulVec (A.mulVec x - y) + α • gradJ x

theorem lowerLevelGrad_def {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (α : ℝ) (y : m → ℝ) (gradJ : (n → ℝ) → (n → ℝ)) (x : n → ℝ) :
    lowerLevelGrad A α y gradJ x = A.transpose.mulVec (A.mulVec x - y) + α • gradJ x := by
  rfl

/-- Algorithm 1 one-step gradient descent operator at the lower-level fixed point:
`T(xHat) = xHat - (1 / L) (A^T (A xHat - y) + α ∇_x J(xHat))`
(Section II, Eq. 8 & Algorithm 1 line 12, lines 224, 282). -/
def gradientStepOp {m n : Type*} [Fintype m] [Fintype n]
    (L : ℝ) (A : Matrix m n ℝ) (α : ℝ) (y : m → ℝ) (gradJ : (n → ℝ) → (n → ℝ))
    (xHat : n → ℝ) : n → ℝ :=
  xHat - (1 / L) • lowerLevelGrad A α y gradJ xHat

theorem gradientStepOp_def {m n : Type*} [Fintype m] [Fintype n]
    (L : ℝ) (A : Matrix m n ℝ) (α : ℝ) (y : m → ℝ) (gradJ : (n → ℝ) → (n → ℝ))
    (xHat : n → ℝ) :
    gradientStepOp L A α y gradJ xHat = xHat - (1 / L) • lowerLevelGrad A α y gradJ xHat := by
  rfl

/-- Fixed points of `gradientStepOp L` (`L ≠ 0`) are precisely the stationary points where
`lowerLevelGrad A α y gradJ xHat = 0`. -/
theorem gradientStepOp_eq_self_iff {m n : Type*} [Fintype m] [Fintype n]
    {L : ℝ} (hL : L ≠ 0) (A : Matrix m n ℝ) (α : ℝ) (y : m → ℝ)
    (gradJ : (n → ℝ) → (n → ℝ)) (xHat : n → ℝ) :
    gradientStepOp L A α y gradJ xHat = xHat ↔ lowerLevelGrad A α y gradJ xHat = 0 := by
  rw [gradientStepOp_def, sub_eq_self, smul_eq_zero, or_iff_right (one_div_ne_zero hL)]

/-! ### 5. Reduced Single-Image Bilevel Problem with Canonical `Matrix.pinv` -/

/-- Canonical Moore–Penrose pseudoinverse reconstruction map `xHat(A; y) = A^† y`
(Section IV.G, Eq. 21, line 599). -/
def pinvReconstruct {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (y : m → ℝ) : n → ℝ :=
  A.pinv.mulVec y

theorem pinvReconstruct_def {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (y : m → ℝ) :
    pinvReconstruct A y = A.pinv.mulVec y := by
  rfl

/-- Reduced single-image noiseless bilevel objective `‖x - sgn(Z)^† (sgn(Z) x)‖_2^2`
using the canonical Moore–Penrose pseudoinverse `Matrix.pinv`
(Section IV.G, Eq. 21, line 599). -/
def reducedBilevelLoss {m n : Type*} [Fintype m] [Fintype n]
    (x : n → ℝ) (Z : Matrix m n ℝ) : ℝ :=
  sqLoss x (pinvReconstruct (matrixSign Z) (forwardOp (matrixSign Z) x))

theorem reducedBilevelLoss_def {m n : Type*} [Fintype m] [Fintype n]
    (x : n → ℝ) (Z : Matrix m n ℝ) :
    reducedBilevelLoss x Z =
      sqLoss x (pinvReconstruct (matrixSign Z) (forwardOp (matrixSign Z) x)) := by
  rfl

theorem reducedBilevelLoss_nonneg {m n : Type*} [Fintype m] [Fintype n]
    (x : n → ℝ) (Z : Matrix m n ℝ) :
    0 ≤ reducedBilevelLoss x Z := by
  rw [reducedBilevelLoss_def]
  exact sqLoss_nonneg _ _

/-- When `A.mulVec` is injective (full column rank), the Moore–Penrose pseudoinverse `A.pinv` is
an exact left inverse: `A.pinv * A = 1`. -/
theorem pinv_mul_self_of_mulVec_injective {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) :
    A.pinv * A = 1 := by
  rw [Matrix.pinv_eq_of_mulVec_injective hA, Matrix.mul_assoc]
  have hunit : IsUnit (Aᴴ * A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective A).mpr hA)
  exact Matrix.nonsing_inv_mul (Aᴴ * A) hunit

/-- When `A.mulVec` is injective, pseudoinverse reconstruction recovers `x` exactly from
`forwardOp A x` and achieves zero squared reconstruction loss. -/
theorem pinvReconstruct_forwardOp_of_mulVec_injective {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} (hA : Function.Injective A.mulVec) (x : n → ℝ) :
    pinvReconstruct A (forwardOp A x) = x ∧
      sqLoss x (pinvReconstruct A (forwardOp A x)) = 0 := by
  classical
  have hrec : pinvReconstruct A (forwardOp A x) = x := by
    rw [pinvReconstruct_def, forwardOp_def, Matrix.mulVec_mulVec,
      pinv_mul_self_of_mulVec_injective hA, Matrix.one_mulVec]
  exact ⟨hrec, by rw [hrec, sqLoss_self]⟩

/-- Measurement consistency of pseudoinverse reconstruction: `A (A^† (A x)) = A x`. -/
theorem pinvReconstruct_consistent {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    A.mulVec (pinvReconstruct A (forwardOp A x)) = forwardOp A x := by
  rw [pinvReconstruct_def, forwardOp_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_pinv_mul_self]

private theorem dotProduct_pinvReconstruct_eq_zero_of_mulVec_eq_zero {m n : Type*}
    [Fintype m] [Fintype n] (A : Matrix m n ℝ) (x d : n → ℝ) (hd : A.mulVec d = 0) :
    ∑ j, pinvReconstruct A (forwardOp A x) j * d j = 0 := by
  have hsymm : (A.pinv * A)ᵀ = A.pinv * A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (Matrix.isHermitian_pinv_mul A).eq
  change pinvReconstruct A (forwardOp A x) ⬝ᵥ d = 0
  rw [pinvReconstruct_def, forwardOp_def, Matrix.mulVec_mulVec, dotProduct_comm,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm, ← Matrix.mulVec_mulVec, hd,
    Matrix.mulVec_zero, zero_dotProduct]

/-- **Minimum-norm solution property (Section IV.G, Fig. 10 caption, line 615).**
Among all vectors `x'` consistent with `A x' = A x`, the Moore–Penrose pseudoinverse
reconstruction `A^† (A x)` attains minimum squared Euclidean norm. -/
theorem pinvReconstruct_min_norm {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x x' : n → ℝ) (hx' : A.mulVec x' = forwardOp A x) :
    ∑ j, (pinvReconstruct A (forwardOp A x) j) ^ 2 ≤ ∑ j, x' j ^ 2 := by
  set xHat := pinvReconstruct A (forwardOp A x)
  set d := x' - xHat
  have hd : A.mulVec d = 0 := by
    rw [Matrix.mulVec_sub, hx', pinvReconstruct_consistent, sub_self]
  have horth : ∑ j, xHat j * d j = 0 :=
    dotProduct_pinvReconstruct_eq_zero_of_mulVec_eq_zero A x d hd
  have hexp : ∑ j, x' j ^ 2 = (∑ j, xHat j ^ 2) + 2 * (∑ j, xHat j * d j) + ∑ j, d j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hxj : x' j = xHat j + d j := by simp [d]
    rw [hxj]; ring
  have hd_nonneg : 0 ≤ ∑ j, d j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  linarith

/-- **Pythagorean loss decomposition for Moore–Penrose reconstruction.**
Because `x - A^† (A x)` is orthogonal to `A^† (A x)`, the squared reconstruction error satisfies
`‖x - A^† (A x)‖_2^2 = ‖x‖_2^2 - ‖A^† (A x)‖_2^2`. -/
theorem sqLoss_pinvReconstruct_pythagoras {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    sqLoss x (pinvReconstruct A (forwardOp A x)) =
      (∑ j, x j ^ 2) - ∑ j, (pinvReconstruct A (forwardOp A x) j) ^ 2 := by
  set xHat := pinvReconstruct A (forwardOp A x)
  set d := x - xHat
  have hd : A.mulVec d = 0 := by
    rw [Matrix.mulVec_sub, pinvReconstruct_consistent, forwardOp_def, sub_self]
  have horth : ∑ j, xHat j * d j = 0 :=
    dotProduct_pinvReconstruct_eq_zero_of_mulVec_eq_zero A x d hd
  have hexp : ∑ j, x j ^ 2 = (∑ j, xHat j ^ 2) + 2 * (∑ j, xHat j * d j) + sqLoss x xHat := by
    rw [sqLoss_def, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hxj : x j = xHat j + d j := by simp [d]
    have hdj : d j = x j - xHat j := rfl
    rw [← hdj, hxj]; ring
  linarith

/-- The reduced bilevel reconstruction loss never exceeds the target signal energy `‖x‖_2^2`. -/
theorem reducedBilevelLoss_le_sq_norm {m n : Type*} [Fintype m] [Fintype n]
    (x : n → ℝ) (Z : Matrix m n ℝ) :
    reducedBilevelLoss x Z ≤ ∑ j, x j ^ 2 := by
  rw [reducedBilevelLoss_def, sqLoss_pinvReconstruct_pythagoras]
  have hnonneg : 0 ≤ ∑ j, (pinvReconstruct (matrixSign Z) (forwardOp (matrixSign Z) x) j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  linarith

/-- Because `matrixSign` projects all latent matrices `Z ∈ ℝ^{m × n}` onto the finite set of
`2^{|m| · |n|}` bipolar `±1` matrices, there always exists an optimal binary sensing pattern
`A_star ∈ {-1, 1}^{m × n}` that globally minimizes the single-image pseudoinverse reconstruction
loss over all bipolar patterns and over all continuous latent matrices `Z`
(Section IV.G, Eq. 21, lines 594–605). -/
theorem exists_pmOneMatrix_global_minimizer {m n : Type*} [Fintype m] [Fintype n]
    (x : n → ℝ) :
    ∃ A_star : Matrix m n ℝ, A_star.IsPmOne ∧
      (∀ A : Matrix m n ℝ, A.IsPmOne →
        sqLoss x (pinvReconstruct A_star (forwardOp A_star x)) ≤
          sqLoss x (pinvReconstruct A (forwardOp A x))) ∧
      (∀ Z : Matrix m n ℝ,
        sqLoss x (pinvReconstruct A_star (forwardOp A_star x)) ≤
          reducedBilevelLoss x Z) := by
  classical
  let f : (m → n → Bool) → ℝ := fun B ↦
    let A := (boolMatrixEquivPmOneMatrix m n B).1
    sqLoss x (pinvReconstruct A (forwardOp A x))
  obtain ⟨B_star, _, hmin⟩ :=
    Finset.exists_min_image Finset.univ f ⟨fun _ _ ↦ true, Finset.mem_univ _⟩
  refine ⟨(boolMatrixEquivPmOneMatrix m n B_star).1,
    (boolMatrixEquivPmOneMatrix m n B_star).2, ?_, ?_⟩
  · intro A hA
    have hB := hmin ((boolMatrixEquivPmOneMatrix m n).symm ⟨A, hA⟩) (Finset.mem_univ _)
    simpa [f] using hB
  · intro Z
    have hB := hmin ((boolMatrixEquivPmOneMatrix m n).symm
      ⟨matrixSign Z, isPmOne_matrixSign Z⟩) (Finset.mem_univ _)
    simpa [f, reducedBilevelLoss_def] using hB

/-! ### 6. Concrete Non-Degenerate `2 × 2` Hadamard Witness -/

/-- Concrete `2 × 2` Hadamard sensing matrix `[[1, 1], [1, -1]]` (Section I, lines 128–133). -/
def hadamard2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1

theorem hadamard2_def :
    hadamard2 = Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then -1 else 1 := by
  rfl

theorem isPmOne_hadamard2 : hadamard2.IsPmOne := by
  intro i j
  rw [hadamard2_def]
  fin_cases i <;> fin_cases j <;> simp

/-- `hadamard2` is a genuine `2 × 2` Hadamard matrix (`Matrix.IsHadamard`). -/
theorem isHadamard_hadamard2 : hadamard2.IsHadamard := by
  rw [Matrix.isHadamard_real_iff_isPmOne]
  refine ⟨isPmOne_hadamard2, ?_⟩
  ext i j
  rw [hadamard2_def]
  (fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]); norm_num

/-- The canonical Moore–Penrose pseudoinverse of `hadamard2` equals `(1 / 2) • hadamard2ᵀ`. -/
theorem pinv_hadamard2 : hadamard2.pinv = (1 / 2 : ℝ) • hadamard2ᵀ := by
  rw [Matrix.pinv_eq_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  have hmul : hadamard2 * ((1 / 2 : ℝ) • hadamard2ᵀ) = 1 := by
    have hH := (Matrix.isHadamard_real_iff_isPmOne.mp isHadamard_hadamard2).2
    rw [Matrix.mul_smul, hH, smul_smul]; norm_num
  have hmul' : ((1 / 2 : ℝ) • hadamard2ᵀ) * hadamard2 = 1 := by
    have hH := isHadamard_hadamard2.conjTranspose_mul
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hH
    rw [Matrix.smul_mul, hH, smul_smul]; norm_num
  exact ⟨by rw [hmul, Matrix.one_mul], by rw [hmul', Matrix.one_mul],
    hmul ▸ Matrix.isHermitian_one, hmul' ▸ Matrix.isHermitian_one⟩

/-- Both the RnP penalty and the DCAN multi-well potential vanish on `hadamard2`, and the
canonical reduced bilevel reconstruction loss is identically zero for every target image
`x : Fin 2 → ℝ`. -/
theorem hadamard2_zero_penalties_and_loss (x : Fin 2 → ℝ) :
    rnpPenalty 1 hadamard2 = 0 ∧
      multiWellPenalty 1 hadamard2 = 0 ∧
      reducedBilevelLoss x hadamard2 = 0 := by
  refine ⟨rnpPenalty_eq_zero_of_isPmOne hadamard2 isPmOne_hadamard2, ?_, ?_⟩
  · exact (multiWellPenalty_eq_zero_iff_isPmOne zero_lt_one hadamard2).mpr isPmOne_hadamard2
  · rw [reducedBilevelLoss_def, matrixSign_of_isPmOne isPmOne_hadamard2, pinvReconstruct_def,
      forwardOp_def, pinv_hadamard2, Matrix.mulVec_mulVec]
    have hH := isHadamard_hadamard2.conjTranspose_mul
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hH
    have hleft : ((1 / 2 : ℝ) • hadamard2ᵀ) * hadamard2 = 1 := by
      rw [Matrix.smul_mul, hH, smul_smul]; norm_num
    rw [hleft, Matrix.one_mulVec, sqLoss_self]

end Papers.arxiv_2508_19068
end

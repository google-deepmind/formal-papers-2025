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
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Binary Sign Binarization and Straight-Through Estimator Surrogates

This module formalizes the binary sign function, its vanishing exact derivative, element-wise
matrix binarization, and the Straight-Through Estimator (STE) surrogate gradients from Section II
(Eqs. 6, 11–12, Footnote 1, lines 214–221, 304–321) and Section III (lines 361, 385–387) of
Tudosie, Denker, Kereta, and Arridge, *"Learning Binary Sampling Patterns for Single-Pixel Imaging
using Bilevel Optimisation"* (`arXiv:2508.19068v2`).

## Main declarations

* `Papers.arxiv_2508_19068.heavisideStep`, `Papers.arxiv_2508_19068.binarySign` — the
  right-continuous Heaviside step function $H(x) = \mathbf{1}_{x \ge 0}$ and binary sign
  $\mathrm{sgn}(x) = 2H(x) - 1 \in \{-1, +1\}$ (lines 178, 361), together with
  `not_differentiableAt_binarySign_zero` and `deriv_binarySign` (Eq. 11 & Footnote 1).
* `Papers.arxiv_2508_19068.matrixSign` — element-wise matrix binarization
  $\mathrm{sgn}(\mathbf{Z}) = \mathbf{Z}.\mathrm{map}(\mathrm{binarySign})$ landing in
  `Matrix.IsPmOne` (Eq. 6, line 221).
* `Papers.arxiv_2508_19068.idSTE`, `Papers.arxiv_2508_19068.clippedSTE`,
  `Papers.arxiv_2508_19068.tanhSTE` — the Identity, Clipped, and Tanh STE surrogate gradients
  (lines 317–319), their support characterizations (`support_clippedSTE`, `support_clippedSTE_mono`,
  `support_tanhSTE`), and total-jump integral identities.
* `Papers.arxiv_2508_19068.steGrad` — element-wise Hadamard STE backpropagation
  $g(\mathbf{Z}) \odot \mathbf{G}$ expressed via Mathlib's `Matrix.hadamard` (`⊙`) (Eq. 12,
  line 312; Algorithm 1, line 13).

## Source correspondence

* Section I, line 178 & Section II, Eq. (6), lines 214–221: `matrixSign`,
  `isPmOne_matrixSign`, `matrixSign_of_isPmOne`, `matrixSign_idempotent`.
* Section II, Eq. (11) & Footnote 1, lines 304–309: `binarySign`,
  `hasDerivAt_binarySign_of_ne_zero`, `not_differentiableAt_binarySign_zero`, `deriv_binarySign`,
  `steGrad_deriv_binarySign_eq_zero`.
* Section II, Eq. (12), lines 310–320 & Section III, lines 361, 385–387: `heavisideStep`,
  `binarySign_eq_two_mul_heavisideStep_sub_one`, `idSTE`, `clippedSTE`, `tanhSTE`, `steGrad`,
  `support_clippedSTE`, `support_clippedSTE_mono`, `support_tanhSTE`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Matrix

namespace Papers.arxiv_2508_19068

/-! ### 1. Heaviside Step and Binary Sign Function -/

/-- The right-continuous Heaviside step function $H(x) = 1$ for $x \ge 0$ and $0$ for $x < 0$
(Section III, Proof of Lemma 2, line 361). -/
def heavisideStep (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else 0

/-- Unfolding lemma for `heavisideStep`. -/
theorem heavisideStep_def (x : ℝ) : heavisideStep x = if 0 ≤ x then 1 else 0 := by
  rfl

/-- `heavisideStep` evaluates to `1` on `[0, ∞)`. -/
@[simp]
theorem heavisideStep_of_nonneg {x : ℝ} (hx : 0 ≤ x) : heavisideStep x = 1 := by
  rw [heavisideStep_def, ite_eq_left hx]

/-- `heavisideStep` evaluates to `0` on `(-∞, 0)`. -/
@[simp]
theorem heavisideStep_of_neg {x : ℝ} (hx : x < 0) : heavisideStep x = 0 := by
  rw [heavisideStep_def, ite_eq_right (not_le.mpr hx)]

/-- `heavisideStep` is Borel measurable. -/
theorem measurable_heavisideStep : Measurable heavisideStep :=
  measurable_const.ite measurableSet_Ici measurable_const

/-- The paper's binary sign function $\mathrm{sgn}(x) \in \{-1, +1\}$ with $\mathrm{sgn}(x) = +1$
for $x \ge 0$ and $\mathrm{sgn}(x) = -1$ for $x < 0$ (Section I, line 178; Section III,
line 361). -/
def binarySign (x : ℝ) : ℝ :=
  if 0 ≤ x then 1 else -1

/-- Unfolding lemma for `binarySign`. -/
theorem binarySign_def (x : ℝ) : binarySign x = if 0 ≤ x then 1 else -1 := by
  rfl

/-- `binarySign` evaluates to `1` on `[0, ∞)`. -/
@[simp]
theorem binarySign_of_nonneg {x : ℝ} (hx : 0 ≤ x) : binarySign x = 1 := by
  rw [binarySign_def, ite_eq_left hx]

/-- `binarySign` evaluates to `-1` on `(-∞, 0)`. -/
@[simp]
theorem binarySign_of_neg {x : ℝ} (hx : x < 0) : binarySign x = -1 := by
  rw [binarySign_def, ite_eq_right (not_le.mpr hx)]

/-- `binarySign` is Borel measurable. -/
theorem measurable_binarySign : Measurable binarySign :=
  measurable_const.ite measurableSet_Ici measurable_const

/-- Decomposition $\mathrm{sgn}(x) = 2 H(x) - 1$ into the Heaviside step function (Section III,
Proof of Lemma 2, line 361). -/
theorem binarySign_eq_two_mul_heavisideStep_sub_one (x : ℝ) :
    binarySign x = 2 * heavisideStep x - 1 := by
  rw [binarySign_def, heavisideStep_def]
  split_ifs <;> norm_num

/-- Every value of `binarySign` lies in `{1, -1}`. -/
theorem binarySign_eq_one_or_neg_one (x : ℝ) : binarySign x = 1 ∨ binarySign x = -1 := by
  rw [binarySign_def]
  split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- The square of `binarySign` is identically `1`. -/
@[simp]
theorem binarySign_sq (x : ℝ) : binarySign x ^ 2 = 1 := by
  rcases binarySign_eq_one_or_neg_one x with h | h <;> simp [h]

/-- The absolute value of `binarySign` is identically `1`. -/
@[simp]
theorem abs_binarySign (x : ℝ) : |binarySign x| = 1 := by
  rcases binarySign_eq_one_or_neg_one x with h | h <;> simp [h]

/-- Away from `0`, `binarySign` coincides with `Real.sign`. -/
theorem binarySign_eq_sign_of_ne_zero {x : ℝ} (hx : x ≠ 0) : binarySign x = Real.sign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [binarySign_of_neg h, Real.sign_of_neg h]
  · exact absurd rfl hx
  · rw [binarySign_of_nonneg h.le, Real.sign_of_pos h]

/-- `binarySign` agrees almost everywhere with `Real.sign` with respect to Lebesgue measure. -/
theorem binarySign_ae_eq_sign : binarySign =ᵐ[volume] Real.sign := by
  refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))) ?_
  intro x hx
  exact binarySign_eq_sign_of_ne_zero hx

/-- Translated `binarySign (z + ·)` agrees almost everywhere with `Real.sign (z + ·)`. -/
theorem binarySign_add_ae_eq_sign_add (z : ℝ) :
    (fun ε ↦ binarySign (z + ε)) =ᵐ[volume] (fun ε ↦ Real.sign (z + ε)) := by
  refine Filter.eventually_of_mem (compl_mem_ae_iff.mpr (measure_singleton (-z))) ?_
  intro ε hε
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε
  exact binarySign_eq_sign_of_ne_zero fun h ↦ hε (by linarith)

/-- Away from the jump at `0`, `binarySign` is locally constant and has derivative `0`
(Section II, line 309). -/
theorem hasDerivAt_binarySign_of_ne_zero {z : ℝ} (hz : z ≠ 0) :
    HasDerivAt binarySign 0 z := by
  rcases lt_trichotomy z 0 with h | rfl | h
  · refine (hasDerivAt_const z (-1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx
    exact binarySign_of_neg hx
  · exact absurd rfl hz
  · refine (hasDerivAt_const z (1 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx
    exact binarySign_of_nonneg (le_of_lt hx)

/-- `binarySign` has a jump discontinuity at `0` and is therefore not differentiable at `0`
(Section II, line 309 & Footnote 1). -/
theorem not_differentiableAt_binarySign_zero : ¬ DifferentiableAt ℝ binarySign 0 := by
  intro hdiff
  have hcont : ContinuousAt binarySign 0 := hdiff.continuousAt
  have hmem : binarySign ⁻¹' Set.Ioi (0 : ℝ) ∈ 𝓝 (0 : ℝ) :=
    hcont.preimage_mem_nhds (Ioi_mem_nhds (by simp : (0 : ℝ) < binarySign 0))
  rcases Metric.mem_nhds_iff.mp hmem with ⟨δ, hδ, hball⟩
  have hneg : -δ / 2 < 0 := by linarith
  have hin : -δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg hneg]
    linarith
  have hpos : 0 < binarySign (-δ / 2) := hball hin
  rw [binarySign_of_neg hneg] at hpos
  linarith

/-- The derivative `deriv binarySign` vanishes identically on `ℝ`: it is `0` for `z ≠ 0` by local
constancy and `0` at `z = 0` by non-differentiability, matching Footnote 1 ($\mathrm{sgn}'(0) = 0$,
Section II, line 309). -/
@[simp]
theorem deriv_binarySign (z : ℝ) : deriv binarySign z = 0 := by
  by_cases hz : z = 0
  · subst hz
    exact deriv_zero_of_not_differentiableAt not_differentiableAt_binarySign_zero
  · exact (hasDerivAt_binarySign_of_ne_zero hz).deriv

/-! ### 2. Element-Wise Matrix Binarization -/

/-- Element-wise sign binarization $\mathbf{A} = \mathrm{sgn}(\mathbf{Z})$ mapping continuous
latent weights $\mathbf{Z} \in \mathbb{R}^{m \times n}$ to $\{-1, 1\}^{m \times n}$ via
`binarySign` (Section I, line 178; Section II, Eq. 6, line 221). -/
def matrixSign {m n : Type*} (Z : Matrix m n ℝ) : Matrix m n ℝ :=
  Z.map binarySign

/-- Unfolding lemma for `matrixSign`. -/
theorem matrixSign_def {m n : Type*} (Z : Matrix m n ℝ) :
    matrixSign Z = Z.map binarySign := by
  rfl

/-- Entrywise evaluation of `matrixSign`. -/
@[simp]
theorem matrixSign_apply {m n : Type*} (Z : Matrix m n ℝ) (i : m) (j : n) :
    matrixSign Z i j = binarySign (Z i j) := by
  rfl

/-- Every output of `matrixSign` is a bipolar $\{-1, 1\}$ matrix (`Matrix.IsPmOne`). -/
theorem isPmOne_matrixSign {m n : Type*} (Z : Matrix m n ℝ) :
    (matrixSign Z).IsPmOne :=
  fun i j ↦ binarySign_eq_one_or_neg_one (Z i j)

/-- `matrixSign` fixes every bipolar $\{-1, 1\}$ matrix. -/
theorem matrixSign_of_isPmOne {m n : Type*} {A : Matrix m n ℝ} (hA : A.IsPmOne) :
    matrixSign A = A := by
  ext i j
  rcases hA i j with h | h <;> simp [h]

/-- `matrixSign` is idempotent. -/
@[simp]
theorem matrixSign_idempotent {m n : Type*} (Z : Matrix m n ℝ) :
    matrixSign (matrixSign Z) = matrixSign Z :=
  matrixSign_of_isPmOne (isPmOne_matrixSign Z)

/-- Positive scalar rescaling of the latent weights leaves `matrixSign` unchanged. -/
theorem matrixSign_smul_of_pos {m n : Type*} {c : ℝ} (hc : 0 < c) (Z : Matrix m n ℝ) :
    matrixSign (c • Z) = matrixSign Z := by
  ext i j
  simp [matrixSign_apply, binarySign_def, mul_nonneg_iff_of_pos_left hc]

/-! ### 3. STE Surrogate Gradients and Matrix Hadamard Backpropagation -/

/-- The Identity Straight-Through Estimator surrogate gradient $g^{\mathrm{id}}(z) = 1$
(Section II, line 317). -/
def idSTE (_z : ℝ) : ℝ :=
  1

/-- Unfolding lemma for `idSTE`. -/
theorem idSTE_def (z : ℝ) : idSTE z = 1 := by
  rfl

/-- `idSTE` evaluates to `1` everywhere. -/
@[simp]
theorem idSTE_apply (z : ℝ) : idSTE z = 1 := by
  rfl

/-- The Clipped Straight-Through Estimator surrogate gradient
$g^{\mathrm{clipped}}_a(z) = \frac{1}{a} \mathbf{1}_{|z| \le a}$ (Section II, line 318; Section III,
Lemma 1, Eq. 15). -/
def clippedSTE (a z : ℝ) : ℝ :=
  if |z| ≤ a then 1 / a else 0

/-- Unfolding lemma for `clippedSTE`. -/
theorem clippedSTE_def (a z : ℝ) : clippedSTE a z = if |z| ≤ a then 1 / a else 0 := by
  rfl

/-- Inside `[-a, a]`, `clippedSTE a z` equals `1 / a`. -/
@[simp]
theorem clippedSTE_of_abs_le {a z : ℝ} (h : |z| ≤ a) : clippedSTE a z = 1 / a := by
  rw [clippedSTE_def, ite_eq_left h]

/-- Outside `[-a, a]`, `clippedSTE a z` vanishes. -/
@[simp]
theorem clippedSTE_of_lt_abs {a z : ℝ} (h : a < |z|) : clippedSTE a z = 0 := by
  rw [clippedSTE_def, ite_eq_right (not_le.mpr h)]

/-- The Hyperbolic-Tangent Straight-Through Estimator surrogate gradient
$g^{\tanh}_\beta(z) = \beta (1 - \tanh^2(\beta z))$ (Section II, line 319; Section III,
Lemma 2, Eq. 20). -/
def tanhSTE (β z : ℝ) : ℝ :=
  β * (1 - Real.tanh (β * z) ^ 2)

/-- Unfolding lemma for `tanhSTE`. -/
theorem tanhSTE_def (β z : ℝ) : tanhSTE β z = β * (1 - Real.tanh (β * z) ^ 2) := by
  rfl

/-- Hyperbolic-secant form $g^{\tanh}_\beta(z) = \beta / \cosh^2(\beta z)$. -/
theorem tanhSTE_eq_div_cosh_sq (β z : ℝ) :
    tanhSTE β z = β / Real.cosh (β * z) ^ 2 := by
  rw [tanhSTE_def, Real.one_sub_tanh_sq, mul_one_div]

/-- Element-wise Hadamard STE backpropagation operator
$g^{\mathrm{STE}}(\mathbf{Z}) \odot \mathbf{G}$ expressed via Mathlib's `Matrix.hadamard` (`⊙`)
(Section II, Eqs. 11–12, line 312; Algorithm 1, line 13). -/
def steGrad {m n : Type*} (g : ℝ → ℝ) (Z G : Matrix m n ℝ) : Matrix m n ℝ :=
  Z.map g ⊙ G

/-- Unfolding lemma for `steGrad`. -/
theorem steGrad_def {m n : Type*} (g : ℝ → ℝ) (Z G : Matrix m n ℝ) :
    steGrad g Z G = Z.map g ⊙ G := by
  rfl

/-- Entrywise evaluation of `steGrad`. -/
@[simp]
theorem steGrad_apply {m n : Type*} (g : ℝ → ℝ) (Z G : Matrix m n ℝ) (i : m) (j : n) :
    steGrad g Z G i j = g (Z i j) * G i j := by
  rfl

/-- Exact chain-rule backpropagation through `binarySign` yields the zero matrix everywhere
(Section II, Eq. 11, lines 306–309). -/
theorem steGrad_deriv_binarySign_eq_zero {m n : Type*} (Z G : Matrix m n ℝ) :
    steGrad (deriv binarySign) Z G = 0 := by
  ext i j
  simp

/-- The Identity STE passes the upstream gradient matrix unchanged. -/
@[simp]
theorem steGrad_idSTE {m n : Type*} (Z G : Matrix m n ℝ) :
    steGrad idSTE Z G = G := by
  ext i j
  simp

/-- `clippedSTE a` is an even function of `z`. -/
@[simp]
theorem clippedSTE_neg (a z : ℝ) : clippedSTE a (-z) = clippedSTE a z := by
  simp [clippedSTE_def]

/-- `tanhSTE β` is an even function of `z`. -/
@[simp]
theorem tanhSTE_neg (β z : ℝ) : tanhSTE β (-z) = tanhSTE β z := by
  simp [tanhSTE_def, mul_neg, Real.tanh_neg]

/-- For $a > 0$, `clippedSTE a` is nonnegative everywhere. -/
theorem clippedSTE_nonneg {a : ℝ} (ha : 0 < a) (z : ℝ) : 0 ≤ clippedSTE a z := by
  rw [clippedSTE_def]
  split_ifs <;> positivity

/-- At $z = 0$, `clippedSTE a 0 = 1 / a` for $a > 0$. -/
@[simp]
theorem clippedSTE_zero {a : ℝ} (ha : 0 < a) : clippedSTE a 0 = 1 / a := by
  simp [ha.le]

/-- For $a > 0$, the support of `clippedSTE a` is the compact active window $[-a, a]$
(Section III, line 385). -/
theorem support_clippedSTE {a : ℝ} (ha : 0 < a) :
    Function.support (clippedSTE a) = Set.Icc (-a) a := by
  ext z
  simp only [Function.mem_support, clippedSTE_def, ne_eq, ite_eq_right_iff, one_div, inv_eq_zero,
    ha.ne', imp_false, not_not, abs_le, Set.mem_Icc]

/-- Increasing the uniform noise scale $a$ enlarges the active gradient support of `clippedSTE`
(Section III, lines 385–386). -/
theorem support_clippedSTE_mono {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (h : a₁ ≤ a₂) :
    Function.support (clippedSTE a₁) ⊆ Function.support (clippedSTE a₂) := by
  rw [support_clippedSTE ha₁, support_clippedSTE (ha₁.trans_le h)]
  exact Set.Icc_subset_Icc (neg_le_neg h) h

/-- The integral of `clippedSTE a` across its active window $[-a, a]$ equals the total sign jump
$1 - (-1) = 2$. -/
theorem intervalIntegral_clippedSTE_full {a : ℝ} (ha : 0 < a) :
    ∫ z in (-a)..a, clippedSTE a z = 2 := by
  have hcongr : Set.EqOn (clippedSTE a) (fun _ ↦ 1 / a) (Set.uIcc (-a) a) := by
    intro z hz
    rw [Set.uIcc_of_le (by linarith)] at hz
    exact clippedSTE_of_abs_le (abs_le.mpr hz)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [ha.ne']
  ring

/-- For $\beta > 0$, `tanhSTE β z` is strictly positive for all $z \in \mathbb{R}$
(Section III, line 387). -/
theorem tanhSTE_pos {β : ℝ} (hβ : 0 < β) (z : ℝ) : 0 < tanhSTE β z := by
  rw [tanhSTE_eq_div_cosh_sq]
  exact div_pos hβ (sq_pos_of_pos (Real.cosh_pos _))

/-- For $\beta > 0$, `tanhSTE β z` is bounded above by its peak value $\beta$ at $z = 0$. -/
theorem tanhSTE_le {β : ℝ} (hβ : 0 < β) (z : ℝ) : tanhSTE β z ≤ β := by
  rw [tanhSTE_def]
  nlinarith [sq_nonneg (Real.tanh (β * z))]

/-- At $z = 0$, `tanhSTE β 0 = β`. -/
@[simp]
theorem tanhSTE_zero (β : ℝ) : tanhSTE β 0 = β := by
  simp [tanhSTE_def]

/-- For $\beta > 0$, `tanhSTE β` has full support $\mathbb{R}$, providing non-zero gradients at all
magnitudes (Section III, line 387). -/
theorem support_tanhSTE {β : ℝ} (hβ : 0 < β) :
    Function.support (tanhSTE β) = Set.univ := by
  ext z
  simp [(tanhSTE_pos hβ z).ne']

end Papers.arxiv_2508_19068
end

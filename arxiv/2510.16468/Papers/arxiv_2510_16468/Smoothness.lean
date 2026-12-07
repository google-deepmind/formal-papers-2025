module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Vyguzov, F. S. Stonyakin,
   "Frank-Wolfe Algorithms for (L0, L1)-smooth functions", arXiv:2510.16468 (v5),
   https://arxiv.org/abs/2510.16468, DOI: https://doi.org/10.23952/jnva.10.2026.3.05. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.AffineSmoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# $(L_0, L_1)$-Smoothness Definitions, Exponential Descent Bound, and Converse Counterexamples

Formalization of the $(L_0, L_1)$-smoothness foundations from A. A. Vyguzov and F. S. Stonyakin,
*Frank-Wolfe Algorithms for $(L_0, L_1)$-smooth functions* (`arXiv:2510.16468v5`, compiled source
`FW_L0,L1.tex`), on general real Hilbert spaces `E`.

## Main declarations

- **Twice-differentiable $(L_0, L_1)$-smoothness**:
  `Papers.arxiv_2510_16468.IsTwiceDiffL0L1Smooth` (`_def`, `_iff`, `.nonneg_left`,
  `.nonneg_right`, `.contDiff`, `.differentiable`, `.norm_fderiv_gradient_le`, `.mono`,
  `.isL0L1Smooth`), `Papers.arxiv_2510_16468.isTwiceDiffL0L1Smooth_iff_isL0L1Smooth`.
- **Local first-order $(L_0, L_1)$-smoothness**:
  `Papers.arxiv_2510_16468.IsLocalL0L1Smooth` (`_def`, `_iff`, `.nonneg_left`,
  `.nonneg_right`, `.differentiable`, `.norm_gradient_sub_le_of_mul_le`,
  `.norm_gradient_sub_le_of_le_inv`, `.continuous_gradient`, `.continuous`, `.mono`,
  `.of_hasLipschitzGrad`, `.of_lipschitz_grad`).
- **Exponential gradient and quadratic upper bounds**:
  `Papers.arxiv_2510_16468.IsLocalL0L1Smooth.norm_gradient_sub_le_exp`,
  `Papers.arxiv_2510_16468.IsLocalL0L1Smooth.apply_le_add_inner_add_exp_mul_norm_sq`,
  `Papers.arxiv_2510_16468.isL0L1Smooth_apply_le_add_inner_add_exp_mul_norm_sq`.
- **Counterexamples to the converse of the exponential upper bound**:
  `Papers.arxiv_2510_16468.exists_convex_smooth_upper_bnd_not_isLocalL0L1Smooth`,
  `Papers.arxiv_2510_16468.exists_nonconvex_upper_bnd_not_isLocalL0L1Smooth`.

## Source correspondence

Read against `FW_L0,L1.tex` (`arXiv:2510.16468v5`):

- Section 2, Definition 1 / Eq. (2) (`FW_L0,L1.tex`, lines 69–74): `IsTwiceDiffL0L1Smooth`,
  `isTwiceDiffL0L1Smooth_iff_isL0L1Smooth`.
- Section 2, Eq. (3) (`FW_L0,L1.tex`, lines 80–83): `IsLocalL0L1Smooth`.
- Section 2, Lemma 1 (`FW_L0,L1.tex`, lines 166–172, forward):
  `IsLocalL0L1Smooth.norm_gradient_sub_le_exp`,
  `IsLocalL0L1Smooth.apply_le_add_inner_add_exp_mul_norm_sq`,
  `isL0L1Smooth_apply_le_add_inner_add_exp_mul_norm_sq`.
- Section 2, Lemma 1 (`FW_L0,L1.tex`, lines 166–172, converse counterexamples):
  `exists_convex_smooth_upper_bnd_not_isLocalL0L1Smooth` (`cosh (x 0) - 1` on
  `EuclideanSpace ℝ (Fin 1)`),
  `exists_nonconvex_upper_bnd_not_isLocalL0L1Smooth` (`-2 * ‖x‖ ^ 2`).
  The source states that Eq. (3) holds iff the exponential quadratic upper bound holds for all
  `x, y`; only the forward direction holds with the same `(L₀, L₁)`.
-/

public section

namespace Papers.arxiv_2510_16468

open Filter MeasureTheory Optimization Set
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

/-! ### Twice-differentiable `(L₀, L₁)`-smoothness -/

section TwiceDiffL0L1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Twice-differentiable `(L₀, L₁)`-smoothness.** A `C²` function `f : E → ℝ` on a real Hilbert
space with `0 ≤ L₀`, `0 ≤ L₁`, and `‖fderiv ℝ (gradient f) x‖ ≤ L₀ + L₁ * ‖gradient f x‖` for
all `x : E`. -/
def IsTwiceDiffL0L1Smooth (L₀ L₁ : ℝ) (f : E → ℝ) : Prop :=
  0 ≤ L₀ ∧ 0 ≤ L₁ ∧ ContDiff ℝ 2 f ∧
    ∀ x : E, ‖fderiv ℝ (gradient f) x‖ ≤ L₀ + L₁ * ‖gradient f x‖

/-- Definitional unfolding of `IsTwiceDiffL0L1Smooth`. -/
theorem isTwiceDiffL0L1Smooth_def (L₀ L₁ : ℝ) (f : E → ℝ) :
    IsTwiceDiffL0L1Smooth L₀ L₁ f =
      (0 ≤ L₀ ∧ 0 ≤ L₁ ∧ ContDiff ℝ 2 f ∧
        ∀ x : E, ‖fderiv ℝ (gradient f) x‖ ≤ L₀ + L₁ * ‖gradient f x‖) := by rfl

@[grind =]
theorem isTwiceDiffL0L1Smooth_iff (L₀ L₁ : ℝ) (f : E → ℝ) :
    IsTwiceDiffL0L1Smooth L₀ L₁ f ↔
      0 ≤ L₀ ∧ 0 ≤ L₁ ∧ ContDiff ℝ 2 f ∧
        ∀ x : E, ‖fderiv ℝ (gradient f) x‖ ≤ L₀ + L₁ * ‖gradient f x‖ := Iff.rfl

namespace IsTwiceDiffL0L1Smooth

/-- Nonnegativity of `L₀` from `IsTwiceDiffL0L1Smooth`. -/
theorem nonneg_left {L₀ L₁ : ℝ} {f : E → ℝ} (h : IsTwiceDiffL0L1Smooth L₀ L₁ f) : 0 ≤ L₀ :=
  (isTwiceDiffL0L1Smooth_iff L₀ L₁ f).1 h |>.1

/-- Nonnegativity of `L₁` from `IsTwiceDiffL0L1Smooth`. -/
theorem nonneg_right {L₀ L₁ : ℝ} {f : E → ℝ} (h : IsTwiceDiffL0L1Smooth L₀ L₁ f) : 0 ≤ L₁ :=
  (isTwiceDiffL0L1Smooth_iff L₀ L₁ f).1 h |>.2.1

/-- Second-order continuous differentiability from `IsTwiceDiffL0L1Smooth`. -/
theorem contDiff {L₀ L₁ : ℝ} {f : E → ℝ} (h : IsTwiceDiffL0L1Smooth L₀ L₁ f) : ContDiff ℝ 2 f :=
  (isTwiceDiffL0L1Smooth_iff L₀ L₁ f).1 h |>.2.2.1

/-- Everywhere Fréchet differentiability from `IsTwiceDiffL0L1Smooth`. -/
theorem differentiable {L₀ L₁ : ℝ} {f : E → ℝ} (h : IsTwiceDiffL0L1Smooth L₀ L₁ f) :
    Differentiable ℝ f := h.contDiff.differentiable (by norm_num)

/-- Pointwise operator-norm Hessian bound of `IsTwiceDiffL0L1Smooth`. -/
theorem norm_fderiv_gradient_le {L₀ L₁ : ℝ} {f : E → ℝ} (h : IsTwiceDiffL0L1Smooth L₀ L₁ f)
    (x : E) : ‖fderiv ℝ (gradient f) x‖ ≤ L₀ + L₁ * ‖gradient f x‖ :=
  ((isTwiceDiffL0L1Smooth_iff L₀ L₁ f).1 h).2.2.2 x

/-- Monotonicity of `IsTwiceDiffL0L1Smooth` in `L₀ ≤ L₀'` and `L₁ ≤ L₁'`. -/
theorem mono {L₀ L₁ L₀' L₁' : ℝ} {f : E → ℝ} (h : IsTwiceDiffL0L1Smooth L₀ L₁ f)
    (hL₀ : L₀ ≤ L₀') (hL₁ : L₁ ≤ L₁') : IsTwiceDiffL0L1Smooth L₀' L₁' f :=
  (isTwiceDiffL0L1Smooth_iff _ _ _).2
    ⟨h.nonneg_left.trans hL₀, h.nonneg_right.trans hL₁, h.contDiff, fun x ↦
      (h.norm_fderiv_gradient_le x).trans (by nlinarith [norm_nonneg (gradient f x)])⟩

/-- A convex twice-differentiable `(L₀, L₁)`-smooth function satisfies `IsL0L1Smooth L₀ L₁ f`. -/
theorem isL0L1Smooth {L₀ L₁ : ℝ} {f : E → ℝ} (h : IsTwiceDiffL0L1Smooth L₀ L₁ f)
    (hconv : ConvexOn ℝ univ f) : IsL0L1Smooth L₀ L₁ f := by
  rw [isL0L1Smooth_iff]
  exact (isGenSmooth_iff_norm_fderiv_gradient_le h.contDiff hconv
    (by fun_prop : Continuous (fun s : ℝ ↦ L₀ + L₁ * s)).continuousOn
    (fun _ _ _ _ hab ↦ by nlinarith [h.nonneg_right])
    (fun s hs ↦ by nlinarith [h.nonneg_left, h.nonneg_right])).2 h.norm_fderiv_gradient_le

end IsTwiceDiffL0L1Smooth

/-- Equivalence between twice-differentiable `(L₀, L₁)`-smoothness and `IsL0L1Smooth` for
convex `C²` functions on a real Hilbert space when `0 ≤ L₀` and `0 ≤ L₁`. -/
theorem isTwiceDiffL0L1Smooth_iff_isL0L1Smooth {L₀ L₁ : ℝ} {f : E → ℝ} (hL₀ : 0 ≤ L₀)
    (hL₁ : 0 ≤ L₁) (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ univ f) :
    IsTwiceDiffL0L1Smooth L₀ L₁ f ↔ IsL0L1Smooth L₀ L₁ f := by
  rw [isTwiceDiffL0L1Smooth_iff, isL0L1Smooth_iff,
    isGenSmooth_iff_norm_fderiv_gradient_le hf hconv
      (by fun_prop : Continuous (fun s : ℝ ↦ L₀ + L₁ * s)).continuousOn
      (fun _ _ _ _ hab ↦ by nlinarith) (fun s hs ↦ by nlinarith)]
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨hL₀, hL₁, hf, h⟩⟩

end TwiceDiffL0L1

/-! ### Local first-order `(L₀, L₁)`-smoothness -/

section LocalL0L1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Local first-order `(L₀, L₁)`-smoothness.** A differentiable function `f : E → ℝ` with
`0 ≤ L₀`, `0 ≤ L₁`, and `‖∇ f x - ∇ f y‖ ≤ (L₀ + L₁ * ‖∇ f y‖) * ‖x - y‖` whenever
`L₁ * ‖x - y‖ ≤ 1`. This agrees with `‖x - y‖ ≤ 1 / L₁` when `0 < L₁` and reduces to
global `L₀`-Lipschitz gradient when `L₁ = 0`. -/
def IsLocalL0L1Smooth (L₀ L₁ : ℝ) (f : E → ℝ) : Prop :=
  0 ≤ L₀ ∧ 0 ≤ L₁ ∧ Differentiable ℝ f ∧
    ∀ x y : E, L₁ * ‖x - y‖ ≤ 1 →
      ‖gradient f x - gradient f y‖ ≤ (L₀ + L₁ * ‖gradient f y‖) * ‖x - y‖

/-- Definitional unfolding of `IsLocalL0L1Smooth`. -/
theorem isLocalL0L1Smooth_def (L₀ L₁ : ℝ) (f : E → ℝ) :
    IsLocalL0L1Smooth L₀ L₁ f =
      (0 ≤ L₀ ∧ 0 ≤ L₁ ∧ Differentiable ℝ f ∧
        ∀ x y : E, L₁ * ‖x - y‖ ≤ 1 →
          ‖gradient f x - gradient f y‖ ≤ (L₀ + L₁ * ‖gradient f y‖) * ‖x - y‖) := by rfl

@[grind =]
theorem isLocalL0L1Smooth_iff (L₀ L₁ : ℝ) (f : E → ℝ) :
    IsLocalL0L1Smooth L₀ L₁ f ↔
      0 ≤ L₀ ∧ 0 ≤ L₁ ∧ Differentiable ℝ f ∧
        ∀ x y : E, L₁ * ‖x - y‖ ≤ 1 →
          ‖gradient f x - gradient f y‖ ≤ (L₀ + L₁ * ‖gradient f y‖) * ‖x - y‖ := Iff.rfl

namespace IsLocalL0L1Smooth

/-- Nonnegativity of `L₀` from `IsLocalL0L1Smooth`. -/
theorem nonneg_left {L₀ L₁ : ℝ} {f : E → ℝ} (h : IsLocalL0L1Smooth L₀ L₁ f) : 0 ≤ L₀ :=
  ((isLocalL0L1Smooth_iff L₀ L₁ f).1 h).1

/-- Nonnegativity of `L₁` from `IsLocalL0L1Smooth`. -/
theorem nonneg_right {L₀ L₁ : ℝ} {f : E → ℝ} (h : IsLocalL0L1Smooth L₀ L₁ f) : 0 ≤ L₁ :=
  ((isLocalL0L1Smooth_iff L₀ L₁ f).1 h).2.1

/-- Everywhere Fréchet differentiability from `IsLocalL0L1Smooth`. -/
theorem differentiable {L₀ L₁ : ℝ} {f : E → ℝ} (h : IsLocalL0L1Smooth L₀ L₁ f) :
    Differentiable ℝ f :=
  ((isLocalL0L1Smooth_iff L₀ L₁ f).1 h).2.2.1

/-- Local gradient Lipschitz bound under `L₁ * ‖x - y‖ ≤ 1`. -/
theorem norm_gradient_sub_le_of_mul_le {L₀ L₁ : ℝ} {f : E → ℝ} (h : IsLocalL0L1Smooth L₀ L₁ f)
    {x y : E} (hxy : L₁ * ‖x - y‖ ≤ 1) :
    ‖gradient f x - gradient f y‖ ≤ (L₀ + L₁ * ‖gradient f y‖) * ‖x - y‖ :=
  ((isLocalL0L1Smooth_iff L₀ L₁ f).1 h).2.2.2 x y hxy

/-- Local gradient Lipschitz bound under `‖x - y‖ ≤ L₁⁻¹` for `0 < L₁`. -/
theorem norm_gradient_sub_le_of_le_inv {L₀ L₁ : ℝ} {f : E → ℝ} (h : IsLocalL0L1Smooth L₀ L₁ f)
    (hL₁ : 0 < L₁) {x y : E} (hxy : ‖x - y‖ ≤ L₁⁻¹) :
    ‖gradient f x - gradient f y‖ ≤ (L₀ + L₁ * ‖gradient f y‖) * ‖x - y‖ :=
  h.norm_gradient_sub_le_of_mul_le (by rwa [← le_div_iff₀' hL₁, one_div])

/-- The gradient of a locally `(L₀, L₁)`-smooth function is continuous everywhere. -/
theorem continuous_gradient {L₀ L₁ : ℝ} {f : E → ℝ} (h : IsLocalL0L1Smooth L₀ L₁ f) :
    Continuous (gradient f) := by
  rw [continuous_iff_continuousAt]
  intro y
  rw [Metric.continuousAt_iff]
  intro ε hε
  set M : ℝ := L₀ + L₁ * ‖gradient f y‖ + 1
  have hM : 0 < M := by positivity [h.nonneg_left, h.nonneg_right]
  have hL₁_pos : 0 < L₁ + 1 := by linarith [h.nonneg_right]
  refine ⟨min (ε / M) (1 / (L₁ + 1)), lt_min (div_pos hε hM) (one_div_pos.2 hL₁_pos),
    fun {x} hx ↦ ?_⟩
  rw [dist_eq_norm] at hx ⊢
  have hmul : L₁ * ‖x - y‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hx.trans_le (min_le_right _ _)).le h.nonneg_right).trans
      (by rw [mul_one_div, div_le_one hL₁_pos]; linarith)
  calc ‖gradient f x - gradient f y‖ ≤ (L₀ + L₁ * ‖gradient f y‖) * ‖x - y‖ :=
        h.norm_gradient_sub_le_of_mul_le hmul
    _ ≤ M * ‖x - y‖ := mul_le_mul_of_nonneg_right (by simp only [M]; linarith) (norm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left (hx.trans_le (min_le_left _ _)) hM
    _ = ε := mul_div_cancel₀ ε hM.ne'

/-- Continuity of a locally `(L₀, L₁)`-smooth function. -/
theorem continuous {L₀ L₁ : ℝ} {f : E → ℝ} (h : IsLocalL0L1Smooth L₀ L₁ f) : Continuous f :=
  h.differentiable.continuous

/-- Monotonicity of `IsLocalL0L1Smooth` in `L₀ ≤ L₀'` and `L₁ ≤ L₁'`. -/
theorem mono {L₀ L₁ L₀' L₁' : ℝ} {f : E → ℝ} (h : IsLocalL0L1Smooth L₀ L₁ f)
    (hL₀ : L₀ ≤ L₀') (hL₁ : L₁ ≤ L₁') : IsLocalL0L1Smooth L₀' L₁' f := by
  refine (isLocalL0L1Smooth_iff _ _ _).2
    ⟨h.nonneg_left.trans hL₀, h.nonneg_right.trans hL₁, h.differentiable, fun x y hxy ↦ ?_⟩
  exact (h.norm_gradient_sub_le_of_mul_le
      ((mul_le_mul_of_nonneg_right hL₁ (norm_nonneg _)).trans hxy)).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg (gradient f y)]) (norm_nonneg _))

/-- A function with globally `L₀`-Lipschitz gradient field (`TauCeti.HasLipschitzGrad`) is
locally `(L₀, L₁)`-smooth for every `L₁ ≥ 0`. -/
theorem of_hasLipschitzGrad {L₀ L₁ : ℝ} {f : E → ℝ} {g : E → E}
    (h : TauCeti.HasLipschitzGrad L₀ f g) (hL₁ : 0 ≤ L₁) : IsLocalL0L1Smooth L₀ L₁ f := by
  refine (isLocalL0L1Smooth_iff _ _ _).2
    ⟨h.nonneg, hL₁, fun x ↦ (h.hasFDerivAt x).differentiableAt, fun x y _ ↦ ?_⟩
  rw [(hasGradientAt_iff_hasFDerivAt.2 (h.hasFDerivAt x)).gradient,
    (hasGradientAt_iff_hasFDerivAt.2 (h.hasFDerivAt y)).gradient]
  exact (h.lipschitz x y).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (mul_nonneg hL₁ (norm_nonneg _))) (norm_nonneg _))

/-- A differentiable function with globally `L₀`-Lipschitz gradient is locally `(L₀, L₁)`-smooth
for every `L₀ ≥ 0` and `L₁ ≥ 0`. -/
theorem of_lipschitz_grad {L₀ L₁ : ℝ} {f : E → ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hdiff : Differentiable ℝ f)
    (hlip : ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L₀ * ‖x - y‖) :
    IsLocalL0L1Smooth L₀ L₁ f :=
  of_hasLipschitzGrad (PaperLib.Optimization.hasLipschitzGrad_gradient_iff.2 ⟨hL₀, hdiff, hlip⟩)
    hL₁

end IsLocalL0L1Smooth

end LocalL0L1

/-! ### Exponential gradient and quadratic upper bounds -/

section UpperBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem exp_sub_one_le_mul_exp (s : ℝ) : Real.exp s - 1 ≤ s * Real.exp s := by
  have h := mul_le_mul_of_nonneg_right (Real.exp_neg s ▸ Real.add_one_le_exp (-s))
    (Real.exp_pos s).le
  rw [inv_mul_cancel₀ (Real.exp_pos s).ne'] at h
  linarith

namespace IsLocalL0L1Smooth

/-- **Exponential gradient increment bound** for locally `(L₀, L₁)`-smooth functions with `0 < L₁`,
established by uniform subdivision of the segment `[x, y]` without finite-dimensionality or
convexity. -/
theorem norm_gradient_sub_le_exp {L₀ L₁ : ℝ} {f : E → ℝ} (hf : IsLocalL0L1Smooth L₀ L₁ f)
    (hL₁ : 0 < L₁) (x y : E) :
    ‖gradient f y - gradient f x‖ ≤
      (L₀ + L₁ * ‖gradient f x‖) / L₁ * (Real.exp (L₁ * ‖y - x‖) - 1) := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (L₁ * ‖y - x‖)
  set N : ℕ := max N₀ 1
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1))
  have hLN : L₁ * ‖y - x‖ ≤ N := hN₀.trans (Nat.cast_le.2 (le_max_left N₀ 1))
  set δ : ℝ := L₁ * ‖y - x‖ / N
  have hδ0 : 0 ≤ δ := by positivity
  let p : ℕ → E := fun k ↦ x + ((k : ℝ) / (N : ℝ)) • (y - x)
  let a : ℕ → ℝ := fun k ↦ L₀ + L₁ * ‖gradient f (p k)‖
  have hstep_norm : ∀ k : ℕ, ‖p (k + 1) - p k‖ = ‖y - x‖ / N := fun k ↦ by
    rw [show p (k + 1) - p k = ((1 : ℝ) / (N : ℝ)) • (y - x) by
        simp only [p, Nat.cast_add, Nat.cast_one, add_sub_add_left_eq_sub, ← sub_smul]
        congr 1; ring,
      norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hN_pos.le), one_div_mul_eq_div]
  have hgrad_step : ∀ k : ℕ, ‖gradient f (p (k + 1)) - gradient f (p k)‖ ≤ a k * (‖y - x‖ / N) :=
    fun k ↦ (hf.norm_gradient_sub_le_of_mul_le (by
      rw [hstep_norm k, ← mul_div_assoc, div_le_one hN_pos]; exact hLN)).trans_eq
      (by rw [hstep_norm k])
  have ha_pow : ∀ k : ℕ, a k ≤ a 0 * (1 + δ) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hL₁_nn : 0 ≤ L₁ := hf.nonneg_right
      have htri := norm_le_norm_sub_add (gradient f (p (k + 1))) (gradient f (p k))
      have ha_k : a (k + 1) ≤ a k * (1 + δ) := by
        calc a (k + 1) = L₀ + L₁ * ‖gradient f (p (k + 1))‖ := rfl
          _ ≤ L₀ + L₁ * (‖gradient f (p (k + 1)) - gradient f (p k)‖ + ‖gradient f (p k)‖) := by
              gcongr
          _ ≤ L₀ + L₁ * (a k * (‖y - x‖ / N) + ‖gradient f (p k)‖) := by
              gcongr; exact hgrad_step k
          _ = a k * (1 + δ) := by simp only [a, δ]; ring
      exact ha_k.trans ((mul_le_mul_of_nonneg_right ih (by linarith)).trans_eq (by ring))
  have hp0 : p 0 = x := by simp [p]
  have hsum : ‖gradient f y - gradient f x‖ ≤ (a 0 / L₁) * ((1 + δ) ^ N - 1) := by
    have htele : gradient f y - gradient f x =
        ∑ k ∈ Finset.range N, (gradient f (p (k + 1)) - gradient f (p k)) := by
      rw [← hp0, ← show p N = y by simp [p, div_self hN_pos.ne']]
      exact (Finset.sum_range_sub (fun k ↦ gradient f (p k)) N).symm
    calc ‖gradient f y - gradient f x‖
        = ‖∑ k ∈ Finset.range N, (gradient f (p (k + 1)) - gradient f (p k))‖ := by rw [htele]
      _ ≤ ∑ k ∈ Finset.range N, ‖gradient f (p (k + 1)) - gradient f (p k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range N, a k * (‖y - x‖ / N) := Finset.sum_le_sum fun k _ ↦ hgrad_step k
      _ ≤ ∑ k ∈ Finset.range N, (a 0 * (1 + δ) ^ k) * (‖y - x‖ / N) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (ha_pow k) (by positivity)
      _ = (a 0 / L₁) * ((∑ k ∈ Finset.range N, (1 + δ) ^ k) * δ) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by simp only [δ]; field_simp [hL₁.ne', hN_pos.ne']
      _ = (a 0 / L₁) * ((1 + δ) ^ N - 1) := by
          rw [show (∑ k ∈ Finset.range N, (1 + δ) ^ k) * δ = (1 + δ) ^ N - 1 by
            simpa [add_sub_cancel_left] using geom_sum_mul (1 + δ) N]
  have hexp_pow : (1 + δ) ^ N ≤ Real.exp (L₁ * ‖y - x‖) := by
    have h1 := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp δ) N
    rw [← Real.exp_nat_mul, add_comm δ 1] at h1
    exact h1.trans_eq (congrArg Real.exp (by simp only [δ]; field_simp [hN_pos.ne']))
  have ha0 : 0 ≤ a 0 / L₁ := div_nonneg (by positivity [hf.nonneg_left, hf.nonneg_right]) hL₁.le
  calc ‖gradient f y - gradient f x‖ ≤ (a 0 / L₁) * ((1 + δ) ^ N - 1) := hsum
    _ ≤ (a 0 / L₁) * (Real.exp (L₁ * ‖y - x‖) - 1) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right hexp_pow 1) ha0
    _ = (L₀ + L₁ * ‖gradient f x‖) / L₁ * (Real.exp (L₁ * ‖y - x‖) - 1) := by simp only [a, hp0]

/-- **Exponential quadratic upper bound** for locally `(L₀, L₁)`-smooth functions: for all
`x, y : E`, `f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
  (L₀ + L₁ * ‖gradient f x‖) / 2 * Real.exp (L₁ * ‖x - y‖) * ‖x - y‖ ^ 2`. -/
theorem apply_le_add_inner_add_exp_mul_norm_sq {L₀ L₁ : ℝ} {f : E → ℝ}
    (hf : IsLocalL0L1Smooth L₀ L₁ f) (x y : E) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
      (L₀ + L₁ * ‖gradient f x‖) / 2 * Real.exp (L₁ * ‖x - y‖) * ‖x - y‖ ^ 2 := by
  rcases hf.nonneg_right.eq_or_lt with hL₁ | hL₁
  · have hlip : TauCeti.HasLipschitzGrad L₀ f (gradient f) :=
      PaperLib.Optimization.hasLipschitzGrad_gradient_iff.2
        ⟨hf.nonneg_left, hf.differentiable, fun u v ↦ by
          simpa [← hL₁] using hf.norm_gradient_sub_le_of_mul_le (by simp [← hL₁])⟩
    simpa [← hL₁, norm_sub_rev x y] using hlip.apply_le_add_inner_add_div_norm_sq x y
  · let γ : ℝ → E := fun t ↦ x + t • (y - x)
    have hF_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ f (γ s)) ⟪gradient f (γ t), y - x⟫_ℝ t :=
      fun t ↦ by
        have hγ : HasDerivAt γ (y - x) t := by
          simpa [γ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
        simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
          (hf.differentiable (γ t)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hγ
    have hcont_g : Continuous (fun t : ℝ ↦ gradient f (γ t)) :=
      hf.continuous_gradient.comp (continuous_const.add (continuous_id.smul continuous_const))
    have hdiff_int : f y - f x - ⟪gradient f x, y - x⟫_ℝ =
        ∫ t in (0 : ℝ)..1, ⟪gradient f (γ t) - gradient f x, y - x⟫_ℝ := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t)
        ((hcont_g.inner continuous_const).intervalIntegrable (0 : ℝ) (1 : ℝ))
      simp_rw [inner_sub_left]
      rw [intervalIntegral.integral_sub
          ((hcont_g.inner continuous_const).intervalIntegrable (0 : ℝ) (1 : ℝ))
          intervalIntegrable_const, hftc]
      simp [γ]
    set a : ℝ := L₀ + L₁ * ‖gradient f x‖
    have ha0 : 0 ≤ a := by positivity [hf.nonneg_left, hf.nonneg_right]
    have hpt : ∀ t ∈ Icc (0 : ℝ) 1, ⟪gradient f (γ t) - gradient f x, y - x⟫_ℝ ≤
        t * (a * Real.exp (L₁ * ‖y - x‖) * ‖y - x‖ ^ 2) := fun t ht ↦ by
      have hgb := hf.norm_gradient_sub_le_exp hL₁ x (γ t)
      rw [show γ t - x = t • (y - x) by simp [γ], norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ht.1] at hgb
      have hexp1 : Real.exp (L₁ * (t * ‖y - x‖)) - 1 ≤
          L₁ * (t * ‖y - x‖) * Real.exp (L₁ * ‖y - x‖) :=
        (exp_sub_one_le_mul_exp _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
          (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) ht.2) hL₁.le))
          (mul_nonneg hL₁.le (mul_nonneg ht.1 (norm_nonneg _))))
      have hgb' : ‖gradient f (γ t) - gradient f x‖ ≤
          a * (t * ‖y - x‖) * Real.exp (L₁ * ‖y - x‖) :=
        (hgb.trans (mul_le_mul_of_nonneg_left hexp1 (div_nonneg ha0 hL₁.le))).trans_eq
          (by field_simp [hL₁.ne']; ring)
      exact (real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right hgb' (norm_nonneg _)).trans_eq (by ring))
    have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (((hcont_g.sub continuous_const).inner continuous_const).intervalIntegrable (0 : ℝ) (1 : ℝ))
      (Continuous.intervalIntegrable (by fun_prop) (0 : ℝ) (1 : ℝ)) hpt
    rw [intervalIntegral.integral_mul_const, integral_id] at hmono
    rw [norm_sub_rev x y]; linarith [hdiff_int, hmono]

end IsLocalL0L1Smooth

/-- **Exponential quadratic upper bound** for `IsL0L1Smooth` with any `0 ≤ L₀` and `0 ≤ L₁`,
including boundary cases `L₀ = 0` or `L₁ = 0`. -/
theorem isL0L1Smooth_apply_le_add_inner_add_exp_mul_norm_sq {L₀ L₁ : ℝ} {f : E → ℝ}
    (hf : IsL0L1Smooth L₀ L₁ f) (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁) (x y : E) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
      (L₀ + L₁ * ‖gradient f x‖) / 2 * Real.exp (L₁ * ‖x - y‖) * ‖x - y‖ ^ 2 := by
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
      ((L₀ + ε) + (L₁ + ε) * ‖gradient f x‖) / 2 * Real.exp ((L₁ + ε) * ‖x - y‖) * ‖x - y‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hdesc := (hf.mono (L₀' := L₀ + ε) (L₁' := L₁ + ε)
      (by linarith) (by linarith)).apply_le_local_descent (by linarith) (by linarith) x y
    rw [norm_sub_rev y x] at hdesc; exact hdesc.trans_eq (by ring)
  have hcont : Continuous fun ε : ℝ ↦ f x + ⟪gradient f x, y - x⟫_ℝ +
      ((L₀ + ε) + (L₁ + ε) * ‖gradient f x‖) / 2 * Real.exp ((L₁ + ε) * ‖x - y‖) * ‖x - y‖ ^ 2 := by
    fun_prop
  exact ge_of_tendsto (by simpa using (hcont.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto) hev

end UpperBounds

/-! ### Counterexamples to the converse of the exponential upper bound -/

section ErratumCounterexamples

/-- **Convex `C²` counterexample to the converse of the exponential quadratic upper bound.**
On `EuclideanSpace ℝ (Fin 1)`, `f x = Real.cosh (x 0) - 1` is convex, `C²`, satisfies
`IsTwiceDiffL0L1Smooth 1 1 f`, `IsL0L1Smooth 1 1 f`, and satisfies the exponential quadratic upper
bound with `(1, 1)` everywhere, yet `¬ IsLocalL0L1Smooth 1 1 f`. -/
theorem exists_convex_smooth_upper_bnd_not_isLocalL0L1Smooth :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ,
      ConvexOn ℝ univ f ∧ ContDiff ℝ 2 f ∧
        IsTwiceDiffL0L1Smooth 1 1 f ∧ IsL0L1Smooth 1 1 f ∧
        (∀ x y : EuclideanSpace ℝ (Fin 1),
          f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
            (1 + 1 * ‖gradient f x‖) / 2 * Real.exp (1 * ‖x - y‖) * ‖x - y‖ ^ 2) ∧
        ¬ IsLocalL0L1Smooth 1 1 f := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
      invFun := fun t ↦ WithLp.toLp 2 (fun _ ↦ t), left_inv := fun x ↦ by ext i; fin_cases i; rfl
      right_inv := fun _ ↦ rfl
      norm_map' := fun x ↦ by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]; change |x 0| = √(‖x 0‖ ^ 2)
        rw [Real.norm_eq_abs, sq_abs]; exact (Real.sqrt_sq_eq_abs (x 0)).symm }
  let φ : ℝ → ℝ := fun t ↦ Real.cosh t - 1
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := φ ∘ e
  have hφ_c2 : ContDiff ℝ 2 φ := Real.contDiff_cosh.sub contDiff_const
  have hf_c2 : ContDiff ℝ 2 f := hφ_c2.comp e.contDiff
  have hφ_d1 : ∀ t : ℝ, HasDerivAt φ (Real.sinh t) t := fun t ↦ (Real.hasDerivAt_cosh t).sub_const 1
  have hφ_conv : ConvexOn ℝ univ φ :=
    convexOn_of_hasDerivWithinAt2_nonneg convex_univ hφ_c2.continuous.continuousOn
      (fun t _ ↦ (hφ_d1 t).hasDerivWithinAt) (fun t _ ↦ (Real.hasDerivAt_sinh t).hasDerivWithinAt)
      (fun t _ ↦ (Real.cosh_pos t).le)
  have hf_conv : ConvexOn ℝ univ f := hφ_conv.comp_linearMap e.toLinearMap
  have hφ_smooth : IsL0L1Smooth 1 1 φ := by
    rw [isL0L1Smooth_iff]
    refine (isGenSmooth_iff_norm_fderiv_gradient_le hφ_c2 hφ_conv
      (by fun_prop : Continuous (fun s : ℝ ↦ 1 + 1 * s)).continuousOn
      (fun _ _ _ _ h ↦ by nlinarith) (fun s hs ↦ by nlinarith)).2 fun t ↦ ?_
    have hgrad_eq : gradient φ = Real.sinh := by
      ext s; rw [gradient_eq_deriv]; exact (hφ_d1 s).deriv
    have hfd : fderiv ℝ (gradient φ) t = (Real.cosh t) • ContinuousLinearMap.id ℝ ℝ := by
      rw [hgrad_eq, (Real.hasDerivAt_sinh t).hasFDerivAt.fderiv]
      exact ContinuousLinearMap.ext fun s ↦ by simp [smul_eq_mul, mul_comm]
    rw [hfd, hgrad_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos t),
      Real.norm_eq_abs, one_mul]
    have hle1 := mul_le_of_le_one_right (Real.cosh_pos t).le
      (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := ℝ))
    have hsq : Real.cosh t ^ 2 ≤ (1 + |Real.sinh t|) ^ 2 := by
      have hcs := Real.cosh_sq_sub_sinh_sq t
      rw [show (1 + |Real.sinh t|) ^ 2 = 1 + 2 * |Real.sinh t| + |Real.sinh t| ^ 2 by ring, sq_abs]
      nlinarith [abs_nonneg (Real.sinh t)]
    exact hle1.trans (by nlinarith [Real.cosh_pos t, abs_nonneg (Real.sinh t)])
  have hf_smooth : IsL0L1Smooth 1 1 f := by
    rw [isL0L1Smooth_iff] at hφ_smooth ⊢; exact hφ_smooth.comp_linearIsometryEquiv e
  refine ⟨f, hf_conv, hf_c2,
    (isTwiceDiffL0L1Smooth_iff_isL0L1Smooth zero_le_one zero_le_one hf_c2 hf_conv).2 hf_smooth,
    hf_smooth,
    isL0L1Smooth_apply_le_add_inner_add_exp_mul_norm_sq hf_smooth zero_le_one zero_le_one,
    fun hloc ↦ ?_⟩
  have hgrad_f : ∀ z, gradient f z = e.symm (Real.sinh (e z)) := fun z ↦ by
    rw [show f = φ ∘ e from rfl, TauCeti.gradient_comp_linearIsometryEquiv_right e φ z,
      gradient_eq_deriv, (hφ_d1 (e z)).deriv]; simp
  set x : EuclideanSpace ℝ (Fin 1) := e.symm 1
  have hstep := hloc.norm_gradient_sub_le_of_mul_le (x := x) (y := 0) (by simp [x])
  rw [hgrad_f x, hgrad_f 0, map_zero, Real.sinh_zero, map_zero, sub_zero, norm_zero, mul_zero,
    add_zero, one_mul, show ‖x - 0‖ = 1 by simp [x], e.symm.norm_map, Real.norm_eq_abs,
    show e x = 1 from e.apply_symm_apply 1] at hstep
  have hsinh_gt : 1 < Real.sinh 1 := by
    rw [Real.sinh_eq]
    have hexp_gt : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp_neg : Real.exp (-1) < 1 / 2 :=
      Real.exp_neg 1 ▸ inv_lt_of_inv_lt₀ (by norm_num) (by linarith)
    linarith
  linarith [le_abs_self (Real.sinh 1)]

/-- **Nonconvex counterexample to the converse of the exponential quadratic upper bound.**
On any nontrivial real Hilbert space `E`, `f x = -2 * ‖x‖ ^ 2` satisfies the exponential quadratic
upper bound with `(1, 1)` everywhere, yet is not convex and fails `IsLocalL0L1Smooth 1 1 f`. -/
theorem exists_nonconvex_upper_bnd_not_isLocalL0L1Smooth
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    ∃ f : E → ℝ,
      Differentiable ℝ f ∧ ¬ ConvexOn ℝ univ f ∧
        (∀ x y : E,
          f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
            (1 + 1 * ‖gradient f x‖) / 2 * Real.exp (1 * ‖x - y‖) * ‖x - y‖ ^ 2) ∧
        ¬ IsLocalL0L1Smooth 1 1 f := by
  let f : E → ℝ := fun x ↦ -2 * ‖x‖ ^ 2
  have hgrad : ∀ x : E, HasGradientAt f ((-4 : ℝ) • x) x := fun x ↦ by
    simpa [f, add_zero, show (-4 : ℝ) / 2 = -2 by norm_num] using
      TauCeti.hasGradientAt_mul_norm_sq_add (E := E) (-4) 0 x
  have hnonconv : ¬ ConvexOn ℝ univ f := fun hc ↦ by
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    have hmid := hc.2 (mem_univ (0 : E)) (mem_univ u) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [f, smul_zero, zero_add, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, smul_eq_mul] at hmid
    nlinarith [sq_pos_of_pos (norm_pos_iff.2 hu)]
  have hub : ∀ x y : E, f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ +
      (1 + 1 * ‖gradient f x‖) / 2 * Real.exp (1 * ‖x - y‖) * ‖x - y‖ ^ 2 := fun x y ↦ by
    rw [(hgrad x).gradient]
    have hexp : f y - (f x + ⟪(-4 : ℝ) • x, y - x⟫_ℝ) = -2 * ‖y - x‖ ^ 2 := by
      simp only [f, inner_smul_left, RCLike.conj_to_real, inner_sub_right,
        real_inner_self_eq_norm_sq]
      rw [norm_sub_sq_real y x, real_inner_comm y x]; ring
    linarith [sq_nonneg ‖y - x‖,
      show 0 ≤ (1 + 1 * ‖(-4 : ℝ) • x‖) / 2 * Real.exp (1 * ‖x - y‖) * ‖x - y‖ ^ 2 by positivity]
  refine ⟨f, fun x ↦ (hgrad x).differentiableAt, hnonconv, hub, fun hloc ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  set x : E := ‖u‖⁻¹ • u
  have hx : ‖x‖ = 1 := by simp [x, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hu)]
  have hstep :=
    hloc.norm_gradient_sub_le_of_mul_le (x := x) (y := 0) (by rw [sub_zero, hx, mul_one])
  rw [(hgrad x).gradient, (hgrad 0).gradient, smul_zero, sub_zero, sub_zero, norm_zero, mul_zero,
    add_zero, one_mul, norm_smul, Real.norm_eq_abs, hx, mul_one] at hstep
  norm_num at hstep

end ErratumCounterexamples

end Papers.arxiv_2510_16468

end

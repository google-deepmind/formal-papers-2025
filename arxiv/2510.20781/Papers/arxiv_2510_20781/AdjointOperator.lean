module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley J. M. Ridgway, Mohit P. Dalwadi,
   Philip Pearce, S. Jonathan Chapman, "A Weakly Nonlinear Theory for Pattern Formation in
   Structured Models with Localized Solutions", arXiv:2510.20781,
   https://arxiv.org/abs/2510.20781. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20781.FirstOrderWKBJ
public import Papers.arxiv_2510_20781.LinearStability

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Adjoint Operator, Green–Lagrange Duality, and Fredholm Solvability

This module formalizes under standard Lean axioms the coupled inner product, formal adjoint
linearized operator $\mathcal{L}^*$, state-space and two-dimensional Green–Lagrange duality,
conservation and Fourier cosine adjoint nullmodes, equivalence of the adjoint and direct
bifurcation conditions, recursive power-series hierarchy $\updown{W}{j}{\ell}$ and smooth Taylor
jet uniqueness for $W(u)$, and Fredholm solvability conditions together with their satisfaction at
$\mathcal{O}(\delta^2)$ in Ridgway, Dalwadi, Pearce, and Chapman (`arXiv:2510.20781v1`).

## Main declarations

- `Papers.arxiv_2510_20781.wnaInnerProd`, `Papers.arxiv_2510_20781.adjOpDensity`,
  `Papers.arxiv_2510_20781.adjOpSignal`: coupled inner product and formal adjoint $\mathcal{L}^*$.
- `Papers.arxiv_2510_20781.tendsto_gaussKernel_mul_deriv_atTop`,
  `Papers.arxiv_2510_20781.isExpSmall_gaussKernel_zero_mul_deriv`,
  `Papers.arxiv_2510_20781.isExpSmall_gaussKernel_zero_mul_deriv_family`:
  state-space boundary decay as $u \to \infty$ and exponential smallness at $u = 0$.
- `Papers.arxiv_2510_20781.stateBoundaryPairing`,
  `Papers.arxiv_2510_20781.stateSpace_green_lagrange_Ioi`,
  `Papers.arxiv_2510_20781.wnaInnerProd_linOp_eq_adjOp`: Green–Lagrange adjoint identities.
- `Papers.arxiv_2510_20781.adjOpDensity_const_one_zero`,
  `Papers.arxiv_2510_20781.adjOpSignal_const_one_zero_steadyDensityLead`,
  `Papers.arxiv_2510_20781.isExpSmall_adjOpSignal_const_one_zero`,
  `Papers.arxiv_2510_20781.adjOpDensity_separable`,
  `Papers.arxiv_2510_20781.adjOpSignal_separable`,
  `Papers.arxiv_2510_20781.adjoint_bifurcation_integral_eq`,
  `Papers.arxiv_2510_20781.isExpSmall_adjoint_bifurcation_integral_wkbjEta`:
  adjoint nullmodes $(1, 0)$ and $(W(u)\cos(kx), \cos(kx))$ and bifurcation equivalence.
- `Papers.arxiv_2510_20781.wCoeff`, `Papers.arxiv_2510_20781.wCoeff_zero_one_closed`,
  `Papers.arxiv_2510_20781.iteratedDeriv_eq_wCoeff`: power-series recurrence and jet uniqueness.
- `Papers.arxiv_2510_20781.fredholm_solvability_first_eq`,
  `Papers.arxiv_2510_20781.isExpSmall_fredholm_solvability_first`,
  `Papers.arxiv_2510_20781.fredholm_solvability_second_eq_zero`,
  `Papers.arxiv_2510_20781.secondOrder_solvability_second_eq_zero`,
  `Papers.arxiv_2510_20781.isExpSmall_secondOrder_solvability_first`:
  Fredholm solvability conditions and their $\mathcal{O}(\delta^2)$ satisfaction.

## Source correspondence

- Section 4.2 (`main.tex`, lines 349–446):
  Eq. (4.18), and Eq. (4.28).

## Formalization Notes

None.
-/

public section
noncomputable section

open Real Set MeasureTheory Filter Asymptotics
open scoped Topology Nat

namespace Papers.arxiv_2510_20781

/-! ### Part 1: Coupled Inner Product and Adjoint Linearized Operator -/

/-- Coupled $L^2$ inner product $\langle \mathbf{v}, \mathbf{w} \rangle$ on
$(0, L) \times (0, \infty)$ and $(0, L)$. -/
def wnaInnerProd (L : ℝ) (v1 : ℝ → ℝ → ℝ) (v2 : ℝ → ℝ) (w1 : ℝ → ℝ → ℝ) (w2 : ℝ → ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..L, ∫ u in Ioi (0 : ℝ), v1 x u * w1 x u) + ∫ x in (0 : ℝ)..L, v2 x * w2 x

/-- Defining formula for `wnaInnerProd`. -/
theorem wnaInnerProd_def (L : ℝ) (v1 : ℝ → ℝ → ℝ) (v2 : ℝ → ℝ)
    (w1 : ℝ → ℝ → ℝ) (w2 : ℝ → ℝ) :
    wnaInnerProd L v1 v2 w1 w2 =
      (∫ x in (0 : ℝ)..L, ∫ u in Ioi (0 : ℝ), v1 x u * w1 x u) +
        ∫ x in (0 : ℝ)..L, v2 x * w2 x := by
  rfl

/-- Simp evaluation lemma for `wnaInnerProd`. -/
@[simp, grind =]
theorem wnaInnerProd_apply (L : ℝ) (v1 : ℝ → ℝ → ℝ) (v2 : ℝ → ℝ)
    (w1 : ℝ → ℝ → ℝ) (w2 : ℝ → ℝ) :
    wnaInnerProd L v1 v2 w1 w2 =
      (∫ x in (0 : ℝ)..L, ∫ u in Ioi (0 : ℝ), v1 x u * w1 x u) +
        ∫ x in (0 : ℝ)..L, v2 x * w2 x := by
  rfl

/-- Symmetry of the coupled inner product `wnaInnerProd`. -/
theorem wnaInnerProd_comm (L : ℝ) (v1 : ℝ → ℝ → ℝ) (v2 : ℝ → ℝ)
    (w1 : ℝ → ℝ → ℝ) (w2 : ℝ → ℝ) :
    wnaInnerProd L v1 v2 w1 w2 = wnaInnerProd L w1 w2 v1 v2 := by
  simp only [wnaInnerProd_apply, mul_comm]

/-- Density component of the formal adjoint operator $\mathcal{L}^*$ around $(n^*, c^*)$. -/
def adjOpDensity (D0 : ℝ → ℝ) (ε lam uStar alpha0 : ℝ) (w1 : ℝ → ℝ → ℝ) (w2 : ℝ → ℝ)
    (x u : ℝ) : ℝ :=
  D0 u * iteratedDeriv 2 (fun x' ↦ w1 x' u) x + ε * iteratedDeriv 2 (fun u' ↦ w1 x u') u -
    lam * (u - uStar) * deriv (fun u' ↦ w1 x u') u + alpha0 * u * w2 x

/-- Defining formula for `adjOpDensity`. -/
theorem adjOpDensity_def (D0 : ℝ → ℝ) (ε lam uStar alpha0 : ℝ)
    (w1 : ℝ → ℝ → ℝ) (w2 : ℝ → ℝ) (x u : ℝ) :
    adjOpDensity D0 ε lam uStar alpha0 w1 w2 x u =
      D0 u * iteratedDeriv 2 (fun x' ↦ w1 x' u) x + ε * iteratedDeriv 2 (fun u' ↦ w1 x u') u -
        lam * (u - uStar) * deriv (fun u' ↦ w1 x u') u + alpha0 * u * w2 x := by rfl

/-- Simp evaluation lemma for `adjOpDensity`. -/
@[simp, grind =]
theorem adjOpDensity_apply (D0 : ℝ → ℝ) (ε lam uStar alpha0 : ℝ)
    (w1 : ℝ → ℝ → ℝ) (w2 : ℝ → ℝ) (x u : ℝ) :
    adjOpDensity D0 ε lam uStar alpha0 w1 w2 x u =
      D0 u * iteratedDeriv 2 (fun x' ↦ w1 x' u) x + ε * iteratedDeriv 2 (fun u' ↦ w1 x u') u -
        lam * (u - uStar) * deriv (fun u' ↦ w1 x u') u + alpha0 * u * w2 x := by rfl

/-- Drift identification with `kinetics` when $g(c^*) - \lambda u^* = 0$. -/
theorem adjOpDensity_eq_kinetics {g : ℝ → ℝ} {cStar lam uStar : ℝ} (hk : g cStar - lam * uStar = 0)
    (D0 : ℝ → ℝ) (ε alpha0 : ℝ) (w1 : ℝ → ℝ → ℝ) (w2 : ℝ → ℝ) (x u : ℝ) :
    adjOpDensity D0 ε lam uStar alpha0 w1 w2 x u =
      D0 u * iteratedDeriv 2 (fun x' ↦ w1 x' u) x + ε * iteratedDeriv 2 (fun u' ↦ w1 x u') u +
        kinetics g lam u cStar * deriv (fun u' ↦ w1 x u') u + alpha0 * u * w2 x := by
  rw [adjOpDensity_def, kinetics_def, sub_eq_zero.mp hk]; ring

/-- Autoinducer component of the formal adjoint operator $\mathcal{L}^*$ at $x$. -/
def adjOpSignal (Dc beta gp : ℝ) (nStar : ℝ → ℝ)
    (w1 : ℝ → ℝ → ℝ) (w2 : ℝ → ℝ) (x : ℝ) : ℝ :=
  Dc * iteratedDeriv 2 w2 x - beta * w2 x - ∫ u in Ioi (0 : ℝ), gp * deriv nStar u * w1 x u

/-- Defining formula for `adjOpSignal`. -/
theorem adjOpSignal_def (Dc beta gp : ℝ) (nStar : ℝ → ℝ)
    (w1 : ℝ → ℝ → ℝ) (w2 : ℝ → ℝ) (x : ℝ) :
    adjOpSignal Dc beta gp nStar w1 w2 x =
      Dc * iteratedDeriv 2 w2 x - beta * w2 x -
        ∫ u in Ioi (0 : ℝ), gp * deriv nStar u * w1 x u := by
  rfl

/-- Simp evaluation lemma for `adjOpSignal`. -/
@[simp, grind =]
theorem adjOpSignal_apply (Dc beta gp : ℝ) (nStar : ℝ → ℝ)
    (w1 : ℝ → ℝ → ℝ) (w2 : ℝ → ℝ) (x : ℝ) :
    adjOpSignal Dc beta gp nStar w1 w2 x =
      Dc * iteratedDeriv 2 w2 x - beta * w2 x -
        ∫ u in Ioi (0 : ℝ), gp * deriv nStar u * w1 x u := by
  rfl

/-! ### Part 2: Adjoint State-Space Boundary Decay -/

private lemma isExpSmall_gaussKernel_zero {lam uStar : ℝ} (hlam : 0 < lam) (huStar : 0 < uStar) :
    IsExpSmall (fun ε ↦ gaussKernel lam uStar ε 0) := (isExpSmall_iff _).mpr
  ⟨1, zero_lt_one, lam * uStar ^ 2 / 2, by positivity, Eventually.of_forall fun ε ↦ by
    rw [gaussKernel_def, abs_of_pos (Real.exp_pos _), one_mul]
    exact le_of_eq (by congr 1; ring)⟩

private lemma isExpSmall_mul_isBigO_rpow {r f : ℝ → ℝ} {p : ℝ}
    (hr : IsExpSmall r) (hf : f =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p)) :
    IsExpSmall (fun ε ↦ r ε * f ε) := by
  obtain ⟨M, hM⟩ := hf.bound
  refine ((hr.mul_rpow p).const_mul (max M 1)).of_abs_le ?_
  filter_upwards [self_mem_nhdsWithin, hM] with ε (hε : 0 < ε) hMε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hε p)] at hMε
  have hM_le := hMε.trans (mul_le_mul_of_nonneg_right (le_max_left M 1) (rpow_pos_of_pos hε p).le)
  rw [abs_mul, abs_mul, abs_of_nonneg (zero_le_one.trans (le_max_right M 1)), abs_mul,
    abs_of_pos (rpow_pos_of_pos hε p)]
  exact (mul_le_mul_of_nonneg_left hM_le (abs_nonneg _)).trans_eq (by ring)

/-- Far-field decay as $u \to \infty$ of `gaussKernel` times a polynomially bounded profile. -/
theorem tendsto_gaussKernel_mul_atTop {lam uStar ε : ℝ} {ϕ : ℝ → ℝ}
    (hlam : 0 < lam) (hε : 0 < ε) (hϕ : IsPolyBoundedOnIoi ϕ uStar) :
    Tendsto (fun u ↦ gaussKernel lam uStar ε u * ϕ u) atTop (𝓝 0) := by
  rw [isPolyBoundedOnIoi_iff] at hϕ; rcases hϕ with ⟨C, _, N, hN⟩
  have hb : 0 < lam / (2 * ε) := div_pos hlam (mul_pos zero_lt_two hε)
  have htend_pow : ∀ m : ℕ, Tendsto (fun u : ℝ ↦ |u - uStar| ^ m * gaussKernel lam uStar ε u)
      atTop (𝓝 0) := fun m ↦ by
    have hlim := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb (m : ℝ)).trans_tendsto
      (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)))
    refine (hlim.comp (tendsto_id.atTop_add (tendsto_const_nhds (x := -uStar)))).congr' ?_
    filter_upwards [Ioi_mem_atTop uStar] with u hu
    dsimp only [Function.comp_def, id_eq]
    rw [← sub_eq_add_neg, abs_of_nonneg (sub_nonneg.mpr hu.le), rpow_natCast, gaussKernel_def]
    congr 2; ring
  refine squeeze_zero_norm' ?_ (by
    simpa only [add_zero, mul_zero] using ((htend_pow 0).add (htend_pow N)).const_mul C)
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u (hu : 0 < u)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussKernel_pos lam uStar ε u), pow_zero]
  nlinarith [hN u hu, gaussKernel_pos lam uStar ε u]

/-- Far-field adjoint state-space boundary decay $K_\varepsilon(u) w'(u) \to 0$ as
$u \to \infty$. -/
theorem tendsto_gaussKernel_mul_deriv_atTop {lam uStar ε : ℝ} {w : ℝ → ℝ}
    (hlam : 0 < lam) (hε : 0 < ε) (hw : IsPolyBoundedOnIoi (deriv w) uStar) :
    Tendsto (fun u ↦ gaussKernel lam uStar ε u * deriv w u) atTop (𝓝 0) :=
  tendsto_gaussKernel_mul_atTop hlam hε hw

/-- Exponential smallness at $u = 0$ of $K_\varepsilon(0) w_\varepsilon'(0)$ under algebraic
growth. -/
theorem isExpSmall_gaussKernel_zero_mul_deriv_family {lam uStar p : ℝ} {w : ℝ → ℝ → ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar)
    (hw : (fun ε ↦ deriv (w ε) 0) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p)) :
    IsExpSmall (fun ε ↦ gaussKernel lam uStar ε 0 * deriv (w ε) 0) :=
  isExpSmall_mul_isBigO_rpow (isExpSmall_gaussKernel_zero hlam huStar) hw

/-- Exponential smallness at $u = 0$ of $K_\varepsilon(0) w'(0)$ when $\lambda, u^* > 0$. -/
theorem isExpSmall_gaussKernel_zero_mul_deriv {lam uStar : ℝ} (hlam : 0 < lam)
    (huStar : 0 < uStar) (w : ℝ → ℝ) :
    IsExpSmall (fun ε ↦ gaussKernel lam uStar ε 0 * deriv w 0) :=
  ((isExpSmall_gaussKernel_zero hlam huStar).const_mul (deriv w 0)).congr
    (Eventually.of_forall fun _ ↦ mul_comm _ _)

/-! ### Part 3: State-Space and Two-Dimensional Green–Lagrange Adjoint Duality -/

/-- State-space Green–Lagrange boundary pairing. -/
def stateBoundaryPairing (ε lam uStar : ℝ) (η W : ℝ → ℝ) (u : ℝ) : ℝ :=
  (ε * deriv η u + lam * (u - uStar) * η u) * W u - ε * η u * deriv W u

/-- Unapplied defining formula for `stateBoundaryPairing`. -/
theorem stateBoundaryPairing_def (ε lam uStar : ℝ) (η W : ℝ → ℝ) :
    stateBoundaryPairing ε lam uStar η W =
      fun u ↦ (ε * deriv η u + lam * (u - uStar) * η u) * W u - ε * η u * deriv W u := by rfl

/-- Simp evaluation lemma for `stateBoundaryPairing`. -/
@[simp, grind =]
theorem stateBoundaryPairing_apply (ε lam uStar : ℝ) (η W : ℝ → ℝ) (u : ℝ) :
    stateBoundaryPairing ε lam uStar η W u =
      (ε * deriv η u + lam * (u - uStar) * η u) * W u - ε * η u * deriv W u := by rfl

private lemma integral_Ioi_of_hasDerivAt_of_tendsto_nhdsGT {B f : ℝ → ℝ} {B0 Btop : ℝ}
    (hderiv : ∀ u > 0, HasDerivAt B (f u) u) (hint : IntegrableOn f (Ioi (0 : ℝ)))
    (h0 : Tendsto B (𝓝[>] 0) (𝓝 B0)) (htop : Tendsto B atTop (𝓝 Btop)) :
    ∫ u in Ioi (0 : ℝ), f u = Btop - B0 := by
  classical
  let G : ℝ → ℝ := Function.update B 0 B0
  have hG0 : G 0 = B0 := Function.update_self 0 B0 B
  have hG_cont : ContinuousWithinAt G (Ici (0 : ℝ)) 0 := by
    rw [show Ici (0 : ℝ) = insert 0 (Ioi 0) by ext y; simp [le_iff_eq_or_lt, eq_comm],
      continuousWithinAt_insert_self]
    exact (by rwa [hG0] : Tendsto B (𝓝[>] 0) (𝓝 (G 0))).congr'
      (by filter_upwards [self_mem_nhdsWithin] with u hu
          exact (Function.update_of_ne (ne_of_gt hu) B0 B).symm)
  have hG_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt G (f u) u := fun u hu ↦
    (hderiv u hu).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hu] with v hv; exact Function.update_of_ne hv.ne' B0 B)
  have hG_top : Tendsto G atTop (𝓝 Btop) := htop.congr'
    (by filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u hu
        exact (Function.update_of_ne (ne_of_gt hu) B0 B).symm)
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hG_cont hG_deriv hint hG_top, hG0]

private lemma hasDerivAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  have h1 : ContDiffAt ℝ 1 (deriv f) x := by
    simpa only [iteratedDeriv_one] using hf.derivWithin (m := 1) (by norm_num)
  rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (h1.differentiableAt one_ne_zero).hasDerivAt

/-- Pointwise derivative of `stateBoundaryPairing` yielding the Green–Lagrange integrand. -/
theorem hasDerivAt_stateBoundaryPairing (D0 : ℝ → ℝ) {η W : ℝ → ℝ} {ε lam uStar c u : ℝ}
    (hη : ContDiffAt ℝ 2 η u) (hW : ContDiffAt ℝ 2 W u) :
    HasDerivAt (stateBoundaryPairing ε lam uStar η W)
      ((ε * iteratedDeriv 2 η u + deriv (fun u' ↦ lam * (u' - uStar) * η u') u -
          D0 u * c * η u) * W u -
        η u * (ε * iteratedDeriv 2 W u - lam * (u - uStar) * deriv W u - D0 u * c * W u)) u := by
  have hη0 := hη.differentiableAt (by norm_num)
  have hW0 := hW.differentiableAt (by norm_num)
  have hdrift : DifferentiableAt ℝ (fun u' ↦ lam * (u' - uStar) * η u') u :=
    ((differentiableAt_id.sub_const uStar).const_mul lam).mul hη0
  have hF := ((hasDerivAt_deriv_of_contDiffAt_two hη).const_mul ε).fun_add hdrift.hasDerivAt
  have hG := (hη0.hasDerivAt.fun_mul (hasDerivAt_deriv_of_contDiffAt_two hW)).const_mul ε
  exact (((hF.fun_mul hW0.hasDerivAt).fun_sub hG).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by rw [stateBoundaryPairing_apply]; ring)).congr_deriv (by
      generalize deriv (fun u' ↦ lam * (u' - uStar) * η u') u = dη; ring)

/-- One-dimensional state-space Green–Lagrange identity on $(0, \infty)$ for arbitrary
$c \in \mathbb{R}$. -/
theorem stateSpace_green_lagrange_Ioi {D0 η W : ℝ → ℝ} {ε lam uStar c B0 : ℝ}
    (hη : ∀ u > 0, ContDiffAt ℝ 2 η u) (hW : ∀ u > 0, ContDiffAt ℝ 2 W u)
    (hint1 : IntegrableOn (fun u ↦ (ε * iteratedDeriv 2 η u +
      deriv (fun u' ↦ lam * (u' - uStar) * η u') u - D0 u * c * η u) * W u) (Ioi (0 : ℝ)))
    (hint2 : IntegrableOn (fun u ↦ η u * (ε * iteratedDeriv 2 W u -
      lam * (u - uStar) * deriv W u - D0 u * c * W u)) (Ioi (0 : ℝ)))
    (h0 : Tendsto (stateBoundaryPairing ε lam uStar η W) (𝓝[>] 0) (𝓝 B0))
    (htop : Tendsto (stateBoundaryPairing ε lam uStar η W) atTop (𝓝 0)) :
    (∫ u in Ioi (0 : ℝ), (ε * iteratedDeriv 2 η u +
        deriv (fun u' ↦ lam * (u' - uStar) * η u') u - D0 u * c * η u) * W u) -
      (∫ u in Ioi (0 : ℝ), η u * (ε * iteratedDeriv 2 W u -
        lam * (u - uStar) * deriv W u - D0 u * c * W u)) = -B0 := by
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto_nhdsGT
    (fun u hu ↦ hasDerivAt_stateBoundaryPairing D0 (c := c) (hη u hu) (hW u hu))
    (hint1.sub hint2) h0 htop
  rwa [integral_sub hint1 hint2, zero_sub] at hFTC

private lemma contDiffAt_two_continuousOn {f : ℝ → ℝ} {L : ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) L, ContDiffAt ℝ 2 f x) :
    ContinuousOn f (Icc 0 L) ∧ ContinuousOn (deriv f) (Icc 0 L) ∧
      ContinuousOn (iteratedDeriv 2 f) (Icc 0 L) := by
  refine ⟨fun x hx ↦ (hf x hx).continuousAt.continuousWithinAt,
    fun x hx ↦ (hasDerivAt_deriv_of_contDiffAt_two (hf x hx)).continuousAt.continuousWithinAt,
    fun x hx ↦ ?_⟩
  have h1 : ContDiffAt ℝ 1 (deriv f) x := by
    simpa only [iteratedDeriv_one] using (hf x hx).derivWithin (m := 1) (by norm_num)
  have h2 : ContDiffAt ℝ 0 (deriv (deriv f)) x := by
    simpa only [iteratedDeriv_one] using h1.derivWithin (m := 0) (by norm_num)
  rw [iteratedDeriv_succ, iteratedDeriv_one]; exact h2.continuousAt.continuousWithinAt

private lemma spatial_green_lagrange_interval {f g : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x ∈ Icc (0 : ℝ) L, ContDiffAt ℝ 2 f x) (hg : ∀ x ∈ Icc (0 : ℝ) L, ContDiffAt ℝ 2 g x)
    (hf0 : deriv f 0 = 0) (hfL : deriv f L = 0) (hg0 : deriv g 0 = 0) (hgL : deriv g L = 0) :
    (∫ x in (0 : ℝ)..L, iteratedDeriv 2 f x * g x) =
      ∫ x in (0 : ℝ)..L, f x * iteratedDeriv 2 g x := by
  obtain ⟨hf_c0, hf_c1, hf_c2⟩ := contDiffAt_two_continuousOn hf
  obtain ⟨hg_c0, hg_c1, hg_c2⟩ := contDiffAt_two_continuousOn hg
  let Wx : ℝ → ℝ := fun x ↦ deriv f x * g x - f x * deriv g x
  have hWx_deriv : ∀ x ∈ Ioo (0 : ℝ) L,
      HasDerivAt Wx (iteratedDeriv 2 f x * g x - f x * iteratedDeriv 2 g x) x := fun x hx ↦ by
    have hx' := Ioo_subset_Icc_self hx
    exact (((hasDerivAt_deriv_of_contDiffAt_two (hf x hx')).fun_mul
      ((hg x hx').differentiableAt (by norm_num)).hasDerivAt).fun_sub
      (((hf x hx').differentiableAt (by norm_num)).hasDerivAt.fun_mul
        (hasDerivAt_deriv_of_contDiffAt_two (hg x hx')))).congr_deriv (by ring)
  have hi1 : IntervalIntegrable (fun x ↦ iteratedDeriv 2 f x * g x) volume 0 L :=
    (hf_c2.mul hg_c0).intervalIntegrable_of_Icc hL
  have hi2 : IntervalIntegrable (fun x ↦ f x * iteratedDeriv 2 g x) volume 0 L :=
    (hf_c0.mul hg_c2).intervalIntegrable_of_Icc hL
  have hWx_c : ContinuousOn Wx (Icc 0 L) := (hf_c1.mul hg_c0).sub (hf_c0.mul hg_c1)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hL hWx_c hWx_deriv (hi1.sub hi2)
  rw [show Wx L = 0 by simp [Wx, hfL, hgL], show Wx 0 = 0 by simp [Wx, hf0, hg0], sub_self,
    intervalIntegral.integral_sub hi1 hi2] at hFTC
  exact sub_eq_zero.mp hFTC

private lemma integral_Ioo_Ioi_add3 {L : ℝ} {f f1 f2 f3 : ℝ → ℝ → ℝ}
    (hpt : ∀ x u, f x u = f1 x u + f2 x u + f3 x u)
    (h1 : Integrable (Function.uncurry f1)
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))))
    (h2 : Integrable (Function.uncurry f2)
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))))
    (h3 : Integrable (Function.uncurry f3)
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ))))) :
    (∫ x in Ioo (0 : ℝ) L, ∫ u in Ioi (0 : ℝ), f x u) =
      (∫ x in Ioo (0 : ℝ) L, ∫ u in Ioi (0 : ℝ), f1 x u) +
        (∫ x in Ioo (0 : ℝ) L, ∫ u in Ioi (0 : ℝ), f2 x u) +
        ∫ x in Ioo (0 : ℝ) L, ∫ u in Ioi (0 : ℝ), f3 x u := by
  have i1 : IntegrableOn (fun x ↦ ∫ u in Ioi (0 : ℝ), f1 x u) (Ioo 0 L) := h1.integral_prod_left
  have i2 : IntegrableOn (fun x ↦ ∫ u in Ioi (0 : ℝ), f2 x u) (Ioo 0 L) := h2.integral_prod_left
  have i3 : IntegrableOn (fun x ↦ ∫ u in Ioi (0 : ℝ), f3 x u) (Ioo 0 L) := h3.integral_prod_left
  have hae : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) L), (∫ u in Ioi (0 : ℝ), f x u) =
      ((∫ u in Ioi (0 : ℝ), f1 x u) + ∫ u in Ioi (0 : ℝ), f2 x u) +
        ∫ u in Ioi (0 : ℝ), f3 x u := by
    filter_upwards [h1.prod_right_ae, h2.prod_right_ae, h3.prod_right_ae] with x hx1 hx2 hx3
    have j1 : IntegrableOn (f1 x) (Ioi 0) := hx1
    have j2 : IntegrableOn (f2 x) (Ioi 0) := hx2
    have j3 : IntegrableOn (f3 x) (Ioi 0) := hx3
    simp_rw [hpt x]; rw [integral_add (j1.fun_add j2) j3, integral_add j1 j2]
  rw [integral_congr_ae hae, integral_add (i1.fun_add i2) i3, integral_add i1 i2]

/-- Two-dimensional Green–Lagrange adjoint identity
$\langle \mathcal{L}(\mathbf{v}), \mathbf{w} \rangle =
\langle \mathbf{v}, \mathcal{L}^*(\mathbf{w}) \rangle$. -/
theorem wnaInnerProd_linOp_eq_adjOp {L Dc beta alpha0 ε lam uStar gp : ℝ}
    {D0 nStar v2 w2 : ℝ → ℝ} {v1 w1 : ℝ → ℝ → ℝ} (hL : 0 ≤ L)
    (hv2_cd : ∀ x ∈ Icc (0 : ℝ) L, ContDiffAt ℝ 2 v2 x)
    (hw2_cd : ∀ x ∈ Icc (0 : ℝ) L, ContDiffAt ℝ 2 w2 x)
    (hv1_x : ∀ u > 0, ∀ x ∈ Icc (0 : ℝ) L, ContDiffAt ℝ 2 (fun x' ↦ v1 x' u) x)
    (hw1_x : ∀ u > 0, ∀ x ∈ Icc (0 : ℝ) L, ContDiffAt ℝ 2 (fun x' ↦ w1 x' u) x)
    (hv1_u : ∀ x ∈ Ioo (0 : ℝ) L, ∀ u > 0, ContDiffAt ℝ 2 (fun u' ↦ v1 x u') u)
    (hw1_u : ∀ x ∈ Ioo (0 : ℝ) L, ∀ u > 0, ContDiffAt ℝ 2 (fun u' ↦ w1 x u') u)
    (hv1_bc0 : ∀ u > 0, deriv (fun x ↦ v1 x u) 0 = 0)
    (hv1_bcL : ∀ u > 0, deriv (fun x ↦ v1 x u) L = 0)
    (hv2_bc0 : deriv v2 0 = 0) (hv2_bcL : deriv v2 L = 0)
    (hw1_bc0 : ∀ u > 0, deriv (fun x ↦ w1 x u) 0 = 0)
    (hw1_bcL : ∀ u > 0, deriv (fun x ↦ w1 x u) L = 0)
    (hw2_bc0 : deriv w2 0 = 0) (hw2_bcL : deriv w2 L = 0)
    (hbc_u0 : ∀ x ∈ Ioo (0 : ℝ) L,
      Tendsto (stateBoundaryPairing ε lam uStar (fun u ↦ v1 x u) (fun u ↦ w1 x u)) (𝓝[>] 0) (𝓝 0))
    (hbc_utop : ∀ x ∈ Ioo (0 : ℝ) L,
      Tendsto (stateBoundaryPairing ε lam uStar (fun u ↦ v1 x u) (fun u ↦ w1 x u)) atTop (𝓝 0))
    (hint_vx : Integrable
      (Function.uncurry fun x u ↦ D0 u * iteratedDeriv 2 (fun x' ↦ v1 x' u) x * w1 x u)
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))))
    (hint_wx : Integrable
      (Function.uncurry fun x u ↦ v1 x u * (D0 u * iteratedDeriv 2 (fun x' ↦ w1 x' u) x))
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))))
    (hint_vu : Integrable (Function.uncurry fun x u ↦ (ε * iteratedDeriv 2 (fun u' ↦ v1 x u') u +
      deriv (fun u' ↦ lam * (u' - uStar) * v1 x u') u) * w1 x u)
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))))
    (hint_wu : Integrable (Function.uncurry fun x u ↦ v1 x u *
      (ε * iteratedDeriv 2 (fun u' ↦ w1 x u') u - lam * (u - uStar) * deriv (fun u' ↦ w1 x u') u))
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))))
    (hint_vw_nStar : Integrable (Function.uncurry fun x u ↦ v2 x * gp * deriv nStar u * w1 x u)
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))))
    (hint_vw_u : Integrable (Function.uncurry fun x u ↦ v1 x u * (alpha0 * u * w2 x))
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ))))) :
    wnaInnerProd L (linOpDensity D0 ε lam uStar gp nStar v1 v2)
        (linOpSignal Dc beta alpha0 v1 v2) w1 w2 =
      wnaInnerProd L v1 v2 (adjOpDensity D0 ε lam uStar alpha0 w1 w2)
        (adjOpSignal Dc beta gp nStar w1 w2) := by
  have hivl : ∀ F : ℝ → ℝ, (∫ x in (0 : ℝ)..L, F x) = ∫ x in Ioo (0 : ℝ) L, F x := fun F ↦ by
    rw [intervalIntegral.integral_of_le hL, integral_Ioc_eq_integral_Ioo]
  obtain ⟨hv2_c0, _, hv2_c2⟩ := contDiffAt_two_continuousOn hv2_cd
  obtain ⟨hw2_c0, _, hw2_c2⟩ := contDiffAt_two_continuousOn hw2_cd
  have to_Ioo : ∀ {F : ℝ → ℝ}, ContinuousOn F (Icc 0 L) → IntegrableOn F (Ioo 0 L) := fun hF ↦ by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp (hF.intervalIntegrable_of_Icc hL)
  have hint_vw_nStar_neg : Integrable
      (Function.uncurry fun x u ↦ -(v2 x * gp * deriv nStar u * w1 x u))
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))) := hint_vw_nStar.neg
  have hlhs1 := integral_Ioo_Ioi_add3
    (f := fun x u ↦ linOpDensity D0 ε lam uStar gp nStar v1 v2 x u * w1 x u)
    (fun x u ↦ by simp only [linOpDensity_apply]; ring) hint_vx hint_vu hint_vw_nStar_neg
  have hrhs1 := integral_Ioo_Ioi_add3
    (f := fun x u ↦ v1 x u * adjOpDensity D0 ε lam uStar alpha0 w1 w2 x u)
    (fun x u ↦ by simp only [adjOpDensity_apply]; ring) hint_wx hint_wu hint_vw_u
  have hi_vw_u_left : IntegrableOn
      (fun x ↦ ∫ u in Ioi (0 : ℝ), v1 x u * (alpha0 * u * w2 x)) (Ioo 0 L) :=
    hint_vw_u.integral_prod_left
  have hi_vw_n_left : IntegrableOn
      (fun x ↦ ∫ u in Ioi (0 : ℝ), v2 x * gp * deriv nStar u * w1 x u) (Ioo 0 L) :=
    hint_vw_nStar.integral_prod_left
  have hi_sig_l : IntegrableOn (fun x ↦ (Dc * iteratedDeriv 2 v2 x - beta * v2 x) * w2 x)
      (Ioo 0 L) :=
    to_Ioo (((continuousOn_const.mul hv2_c2).sub (continuousOn_const.mul hv2_c0)).mul hw2_c0)
  have hi_sig_r : IntegrableOn (fun x ↦ v2 x * (Dc * iteratedDeriv 2 w2 x - beta * w2 x))
      (Ioo 0 L) :=
    to_Ioo (hv2_c0.mul ((continuousOn_const.mul hw2_c2).sub (continuousOn_const.mul hw2_c0)))
  have hlhs2 : (∫ x in Ioo (0 : ℝ) L, linOpSignal Dc beta alpha0 v1 v2 x * w2 x) =
      (∫ x in Ioo (0 : ℝ) L, (Dc * iteratedDeriv 2 v2 x - beta * v2 x) * w2 x) +
        ∫ x in Ioo (0 : ℝ) L, ∫ u in Ioi (0 : ℝ), v1 x u * (alpha0 * u * w2 x) := by
    have hcongr : EqOn (fun x ↦ linOpSignal Dc beta alpha0 v1 v2 x * w2 x)
        (fun x ↦ (Dc * iteratedDeriv 2 v2 x - beta * v2 x) * w2 x +
          ∫ u in Ioi (0 : ℝ), v1 x u * (alpha0 * u * w2 x)) (Ioo (0 : ℝ) L) := fun x _ ↦ by
      dsimp only; rw [linOpSignal_apply, add_mul]; congr 1
      rw [show (alpha0 * ∫ u in Ioi (0 : ℝ), u * v1 x u) * w2 x =
        (alpha0 * w2 x) * ∫ u in Ioi (0 : ℝ), u * v1 x u by ring, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_add hi_sig_l hi_vw_u_left]
  have hrhs2 : (∫ x in Ioo (0 : ℝ) L, v2 x * adjOpSignal Dc beta gp nStar w1 w2 x) =
      (∫ x in Ioo (0 : ℝ) L, v2 x * (Dc * iteratedDeriv 2 w2 x - beta * w2 x)) -
        ∫ x in Ioo (0 : ℝ) L, ∫ u in Ioi (0 : ℝ), v2 x * gp * deriv nStar u * w1 x u := by
    have hcongr : EqOn (fun x ↦ v2 x * adjOpSignal Dc beta gp nStar w1 w2 x)
        (fun x ↦ v2 x * (Dc * iteratedDeriv 2 w2 x - beta * w2 x) -
          ∫ u in Ioi (0 : ℝ), v2 x * gp * deriv nStar u * w1 x u) (Ioo (0 : ℝ) L) := fun x _ ↦ by
      dsimp only; rw [adjOpSignal_apply, mul_sub]; congr 1; rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_sub hi_sig_r hi_vw_n_left]
  have hpair_x : (∫ x in Ioo (0 : ℝ) L,
        ∫ u in Ioi (0 : ℝ), D0 u * iteratedDeriv 2 (fun x' ↦ v1 x' u) x * w1 x u) =
      ∫ x in Ioo (0 : ℝ) L,
        ∫ u in Ioi (0 : ℝ), v1 x u * (D0 u * iteratedDeriv 2 (fun x' ↦ w1 x' u) x) := by
    rw [MeasureTheory.integral_integral_swap hint_vx, MeasureTheory.integral_integral_swap hint_wx]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [← hivl, ← hivl,
      show (fun x ↦ D0 u * iteratedDeriv 2 (fun x' ↦ v1 x' u) x * w1 x u) =
        fun x ↦ D0 u * (iteratedDeriv 2 (fun x' ↦ v1 x' u) x * w1 x u) by ext x; ring,
      show (fun x ↦ v1 x u * (D0 u * iteratedDeriv 2 (fun x' ↦ w1 x' u) x)) =
        fun x ↦ D0 u * (v1 x u * iteratedDeriv 2 (fun x' ↦ w1 x' u) x) by ext x; ring,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      spatial_green_lagrange_interval hL (hv1_x u hu) (hw1_x u hu)
        (hv1_bc0 u hu) (hv1_bcL u hu) (hw1_bc0 u hu) (hw1_bcL u hu)]
  have hpair_u : (∫ x in Ioo (0 : ℝ) L, ∫ u in Ioi (0 : ℝ),
        (ε * iteratedDeriv 2 (fun u' ↦ v1 x u') u +
          deriv (fun u' ↦ lam * (u' - uStar) * v1 x u') u) * w1 x u) =
      ∫ x in Ioo (0 : ℝ) L, ∫ u in Ioi (0 : ℝ),
        v1 x u * (ε * iteratedDeriv 2 (fun u' ↦ w1 x u') u -
          lam * (u - uStar) * deriv (fun u' ↦ w1 x u') u) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hint_vu.prod_right_ae,
      hint_wu.prod_right_ae] with x hx hi1 hi2
    have j1 : IntegrableOn (fun u ↦ (ε * iteratedDeriv 2 (fun u' ↦ v1 x u') u +
      deriv (fun u' ↦ lam * (u' - uStar) * v1 x u') u) * w1 x u) (Ioi (0 : ℝ)) := hi1
    have j2 : IntegrableOn (fun u ↦ v1 x u * (ε * iteratedDeriv 2 (fun u' ↦ w1 x u') u -
      lam * (u - uStar) * deriv (fun u' ↦ w1 x u') u)) (Ioi (0 : ℝ)) := hi2
    have hgl := stateSpace_green_lagrange_Ioi (D0 := D0) (c := 0) (hv1_u x hx) (hw1_u x hx)
      (j1.congr_fun (fun u _ ↦ by dsimp only; ring) measurableSet_Ioi)
      (j2.congr_fun (fun u _ ↦ by dsimp only; ring) measurableSet_Ioi)
      (hbc_u0 x hx) (hbc_utop x hx)
    simp only [mul_zero, zero_mul, sub_zero, neg_zero] at hgl; exact sub_eq_zero.mp hgl
  have hpair_sig : (∫ x in Ioo (0 : ℝ) L, (Dc * iteratedDeriv 2 v2 x - beta * v2 x) * w2 x) =
      ∫ x in Ioo (0 : ℝ) L, v2 x * (Dc * iteratedDeriv 2 w2 x - beta * w2 x) := by
    rw [← hivl, ← hivl]
    have hi_vw : IntervalIntegrable (fun x ↦ beta * (v2 x * w2 x)) volume 0 L :=
      (continuousOn_const.mul (hv2_c0.mul hw2_c0)).intervalIntegrable_of_Icc hL
    have hi_d1 : IntervalIntegrable (fun x ↦ Dc * (iteratedDeriv 2 v2 x * w2 x)) volume 0 L :=
      (continuousOn_const.mul (hv2_c2.mul hw2_c0)).intervalIntegrable_of_Icc hL
    have hi_d2 : IntervalIntegrable (fun x ↦ Dc * (v2 x * iteratedDeriv 2 w2 x)) volume 0 L :=
      (continuousOn_const.mul (hv2_c0.mul hw2_c2)).intervalIntegrable_of_Icc hL
    rw [show (fun x ↦ (Dc * iteratedDeriv 2 v2 x - beta * v2 x) * w2 x) =
        fun x ↦ Dc * (iteratedDeriv 2 v2 x * w2 x) - beta * (v2 x * w2 x) by ext x; ring,
      show (fun x ↦ v2 x * (Dc * iteratedDeriv 2 w2 x - beta * w2 x)) =
        fun x ↦ Dc * (v2 x * iteratedDeriv 2 w2 x) - beta * (v2 x * w2 x) by ext x; ring,
      intervalIntegral.integral_sub hi_d1 hi_vw,
      intervalIntegral.integral_sub hi_d2 hi_vw,
      intervalIntegral.integral_const_mul Dc, intervalIntegral.integral_const_mul Dc,
      spatial_green_lagrange_interval hL hv2_cd hw2_cd hv2_bc0 hv2_bcL hw2_bc0 hw2_bcL]
  have hneg_eq : (∫ x in Ioo (0 : ℝ) L, ∫ u in Ioi (0 : ℝ),
        -(v2 x * gp * deriv nStar u * w1 x u)) =
      -∫ x in Ioo (0 : ℝ) L, ∫ u in Ioi (0 : ℝ), v2 x * gp * deriv nStar u * w1 x u := by
    simp_rw [integral_neg]
  rw [wnaInnerProd_def, wnaInnerProd_def, hivl, hivl, hivl, hivl, hlhs1, hrhs1, hlhs2, hrhs2,
    hneg_eq, hpair_x, hpair_u, hpair_sig]; ring

/-! ### Part 4: Conservation Nullmode `(1, 0)` and Separable Cosine Adjoint Mode -/

/-- Exact vanishing of `adjOpDensity` on the constant conservation pair $(w_1, w_2) = (1, 0)$. -/
theorem adjOpDensity_const_one_zero (D0 : ℝ → ℝ) (ε lam uStar alpha0 x u : ℝ) :
    adjOpDensity D0 ε lam uStar alpha0 (fun _ _ ↦ 1) (fun _ ↦ 0) x u = 0 := by
  simp [adjOpDensity_apply, iteratedDeriv_const]

private lemma steadyDensityLead_ftc (rhoStar : ℝ) {lam uStar ε : ℝ}
    (hlam : 0 < lam) (hε : 0 < ε) :
    Continuous (steadyDensityLead rhoStar lam uStar ε) ∧
      IntegrableOn (deriv (steadyDensityLead rhoStar lam uStar ε)) (Ioi (0 : ℝ)) ∧
      Tendsto (steadyDensityLead rhoStar lam uStar ε) atTop (𝓝 0) ∧
      (∫ u in Ioi (0 : ℝ), deriv (steadyDensityLead rhoStar lam uStar ε) u) =
        -steadyDensityLead rhoStar lam uStar ε 0 := by
  have hcont : Continuous (steadyDensityLead rhoStar lam uStar ε) := by
    rw [show steadyDensityLead rhoStar lam uStar ε =
      fun u ↦ steadyNormLead rhoStar lam ε * gaussKernel lam uStar ε u from
      funext fun _ ↦ steadyDensityLead_apply _ _ _ _ _]
    exact continuous_const.mul (continuous_gaussKernel lam uStar ε)
  have hint : IntegrableOn (deriv (steadyDensityLead rhoStar lam uStar ε)) (Ioi (0 : ℝ)) := by
    rw [show deriv (steadyDensityLead rhoStar lam uStar ε) =
        fun u ↦ (-ε ^ (-(3 / 2 : ℝ)) * rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi))) *
          ((u - uStar) ^ 1 * gaussKernel lam uStar ε u) by
      ext u; rw [deriv_steadyDensityLead rhoStar hlam hε uStar u, pow_one]; ring]
    exact ((integrable_sub_pow_gaussKernel hlam hε uStar 1).const_mul _).integrableOn
  have htop : Tendsto (steadyDensityLead rhoStar lam uStar ε) atTop (𝓝 0) :=
    (tendsto_gaussKernel_mul_atTop hlam hε
      (IsPolyBoundedOnIoi.const (steadyNormLead rhoStar lam ε) uStar)).congr'
      (by filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u _; rw [steadyDensityLead_apply, mul_comm])
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt (steadyDensityLead rhoStar lam uStar ε)
      (deriv (steadyDensityLead rhoStar lam uStar ε) u) u := fun u _ ↦
    ((((hasDerivAt_gaussKernel lam uStar ε u).const_mul
      (steadyNormLead rhoStar lam ε)).congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ steadyDensityLead_apply _ _ _ _ v)).differentiableAt).hasDerivAt
  refine ⟨hcont, hint, htop, ?_⟩
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont.continuousAt.continuousWithinAt
    hderiv hint htop
  linarith

/-- Evaluation of `adjOpSignal` on $(1, 0)$ for `steadyDensityLead`. -/
theorem adjOpSignal_const_one_zero_steadyDensityLead (Dc beta gp rhoStar : ℝ)
    {lam uStar ε : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (x : ℝ) :
    adjOpSignal Dc beta gp (steadyDensityLead rhoStar lam uStar ε) (fun _ _ ↦ 1) (fun _ ↦ 0) x =
      gp * steadyDensityLead rhoStar lam uStar ε 0 := by
  rw [adjOpSignal_def]
  simp only [iteratedDeriv_const, Nat.reduceEqDiff, ↓reduceIte, mul_zero, sub_self, mul_one,
    zero_sub]
  rw [integral_const_mul, (steadyDensityLead_ftc rhoStar hlam hε).2.2.2]; ring

private lemma isExpSmall_steadyDensityLead_zero (rhoStar : ℝ) {lam uStar : ℝ}
    (hlam : 0 < lam) (huStar : 0 < uStar) :
    IsExpSmall (fun ε ↦ steadyDensityLead rhoStar lam uStar ε 0) := by
  refine (((isExpSmall_gaussKernel_zero hlam huStar).mul_rpow (-(1 / 2 : ℝ))).const_mul
    (rhoStar * Real.sqrt (lam / (2 * Real.pi)))).congr ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [steadyDensityLead_def, steadyNormLead_def,
    show lam / (2 * Real.pi * ε) = (lam / (2 * Real.pi)) / ε by ring,
    Real.sqrt_div (by positivity : 0 ≤ lam / (2 * Real.pi)) ε,
    div_eq_mul_inv _ (Real.sqrt ε), Real.sqrt_eq_rpow ε, ← rpow_neg hε.le]; ring

/-- Exponential smallness of `adjOpSignal` on $(1, 0)$ for `steadyDensityLead`
($\lambda, u^* > 0$). -/
theorem isExpSmall_adjOpSignal_const_one_zero (Dc beta gp rhoStar : ℝ)
    {lam uStar : ℝ} (hlam : 0 < lam) (huStar : 0 < uStar) (x : ℝ) :
    IsExpSmall (fun ε ↦ adjOpSignal Dc beta gp (steadyDensityLead rhoStar lam uStar ε)
      (fun _ _ ↦ 1) (fun _ ↦ 0) x) := by
  refine ((isExpSmall_steadyDensityLead_zero rhoStar hlam huStar).const_mul gp).congr ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact (adjOpSignal_const_one_zero_steadyDensityLead Dc beta gp rhoStar hlam hε x).symm

/-- Separable cosine-mode factorization of `adjOpDensity` for $(W(u)\cos(kx), \cos(kx))$. -/
theorem adjOpDensity_separable (D0 : ℝ → ℝ) (ε lam uStar alpha0 k : ℝ) (W : ℝ → ℝ) (x u : ℝ) :
    adjOpDensity D0 ε lam uStar alpha0
        (fun x' u' ↦ W u' * Real.cos (k * x')) (fun x' ↦ Real.cos (k * x')) x u =
      Real.cos (k * x) * (ε * iteratedDeriv 2 W u - lam * (u - uStar) * deriv W u -
        D0 u * k ^ 2 * W u + alpha0 * u) := by
  have hx : iteratedDeriv 2 (fun x' ↦ W u * Real.cos (k * x')) x =
      W u * (-k ^ 2 * Real.cos (k * x)) := by
    rw [iteratedDeriv_const_mul_field (W u) (fun x' ↦ Real.cos (k * x')),
      iteratedDeriv_two_cos_mul]
  have hu2 : iteratedDeriv 2 (fun u' ↦ W u' * Real.cos (k * x)) u =
      Real.cos (k * x) * iteratedDeriv 2 W u := by
    rw [show (fun u' ↦ W u' * Real.cos (k * x)) = fun u' ↦ Real.cos (k * x) * W u' by
      ext u'; ring, iteratedDeriv_const_mul_field]
  have hu1 : deriv (fun u' ↦ W u' * Real.cos (k * x)) u = Real.cos (k * x) * deriv W u := by
    rw [show (fun u' ↦ W u' * Real.cos (k * x)) = fun u' ↦ Real.cos (k * x) * W u' by
      ext u'; ring, deriv_const_mul_field]
  rw [adjOpDensity_def, hx, hu2, hu1]; ring

/-- Equivalence for `adjOpDensity = 0` on $(W(u)\cos(kx), \cos(kx))$ when $\cos(kx) \neq 0$. -/
theorem adjOpDensity_separable_eq_zero_iff (D0 : ℝ → ℝ) (ε lam uStar alpha0 k : ℝ)
    (W : ℝ → ℝ) {x u : ℝ} (hcos : Real.cos (k * x) ≠ 0) :
    adjOpDensity D0 ε lam uStar alpha0
        (fun x' u' ↦ W u' * Real.cos (k * x')) (fun x' ↦ Real.cos (k * x')) x u = 0 ↔
      ε * iteratedDeriv 2 W u - lam * (u - uStar) * deriv W u -
        D0 u * k ^ 2 * W u = -alpha0 * u := by
  rw [adjOpDensity_separable, mul_eq_zero, or_iff_right hcos]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Separable cosine-mode factorization of `adjOpSignal` for $(W(u)\cos(kx), \cos(kx))$. -/
theorem adjOpSignal_separable (Dc beta gp k : ℝ) (nStar W : ℝ → ℝ) (x : ℝ) :
    adjOpSignal Dc beta gp nStar
        (fun x' u' ↦ W u' * Real.cos (k * x')) (fun x' ↦ Real.cos (k * x')) x =
      -Real.cos (k * x) * (Dc * k ^ 2 + beta + ∫ u in Ioi (0 : ℝ), gp * deriv nStar u * W u) := by
  rw [adjOpSignal_def, iteratedDeriv_two_cos_mul k x,
    show (fun u ↦ gp * deriv nStar u * (W u * Real.cos (k * x))) =
      fun u ↦ Real.cos (k * x) * (gp * deriv nStar u * W u) by ext u; ring,
    integral_const_mul]; ring

/-- Equivalence for `adjOpSignal = 0` on $(W(u)\cos(kx), \cos(kx))$ when $\cos(kx) \neq 0$. -/
theorem adjOpSignal_separable_eq_zero_iff (Dc beta gp k : ℝ) (nStar W : ℝ → ℝ) {x : ℝ}
    (hcos : Real.cos (k * x) ≠ 0) :
    adjOpSignal Dc beta gp nStar
        (fun x' u' ↦ W u' * Real.cos (k * x')) (fun x' ↦ Real.cos (k * x')) x = 0 ↔
      Dc * k ^ 2 + beta + ∫ u in Ioi (0 : ℝ), gp * deriv nStar u * W u = 0 := by
  rw [adjOpSignal_separable, mul_eq_zero, neg_eq_zero, or_iff_right hcos]

/-- Green–Lagrange identity relating the direct and adjoint nonlocal bifurcation integrals. -/
theorem adjoint_bifurcation_integral_eq {D0 nStar η W : ℝ → ℝ} {ε lam uStar k gp alpha0 B0 : ℝ}
    (hη_cd : ∀ u > 0, ContDiffAt ℝ 2 η u) (hW_cd : ∀ u > 0, ContDiffAt ℝ 2 W u)
    (hη_ode : ∀ u > 0, ε * iteratedDeriv 2 η u +
      deriv (fun u' ↦ lam * (u' - uStar) * η u') u - D0 u * k ^ 2 * η u = gp * deriv nStar u)
    (hW_ode : ∀ u > 0, ε * iteratedDeriv 2 W u - lam * (u - uStar) * deriv W u -
      D0 u * k ^ 2 * W u = -alpha0 * u)
    (hint_nStar : IntegrableOn (fun u ↦ gp * deriv nStar u * W u) (Ioi (0 : ℝ)))
    (hint_η : IntegrableOn (fun u ↦ u * η u) (Ioi (0 : ℝ)))
    (h0 : Tendsto (stateBoundaryPairing ε lam uStar η W) (𝓝[>] 0) (𝓝 B0))
    (htop : Tendsto (stateBoundaryPairing ε lam uStar η W) atTop (𝓝 0)) :
    (alpha0 * ∫ u in Ioi (0 : ℝ), u * η u) -
      (-∫ u in Ioi (0 : ℝ), gp * deriv nStar u * W u) = -B0 := by
  have h1_eq : EqOn (fun u ↦ (ε * iteratedDeriv 2 η u +
        deriv (fun u' ↦ lam * (u' - uStar) * η u') u - D0 u * k ^ 2 * η u) * W u)
      (fun u ↦ gp * deriv nStar u * W u) (Ioi (0 : ℝ)) :=
    fun u hu ↦ by dsimp only; rw [hη_ode u hu]
  have h2_eq : EqOn (fun u ↦ η u * (ε * iteratedDeriv 2 W u -
        lam * (u - uStar) * deriv W u - D0 u * k ^ 2 * W u))
      (fun u ↦ -alpha0 * (u * η u)) (Ioi (0 : ℝ)) :=
    fun u hu ↦ by dsimp only; rw [hW_ode u hu]; ring
  have hgl := stateSpace_green_lagrange_Ioi hη_cd hW_cd
    (IntegrableOn.congr_fun hint_nStar h1_eq.symm measurableSet_Ioi)
    (IntegrableOn.congr_fun (hint_η.const_mul (-alpha0)) h2_eq.symm measurableSet_Ioi) h0 htop
  rw [setIntegral_congr_fun measurableSet_Ioi h1_eq,
    setIntegral_congr_fun measurableSet_Ioi h2_eq, integral_const_mul] at hgl; linarith

/-- Equivalence between the adjoint and direct nonlocal bifurcation conditions when $B_0 = 0$. -/
theorem adjoint_bifurcation_condition_iff {D0 nStar η W : ℝ → ℝ}
    {Dc beta ε lam uStar k gp alpha0 : ℝ}
    (hη_cd : ∀ u > 0, ContDiffAt ℝ 2 η u) (hW_cd : ∀ u > 0, ContDiffAt ℝ 2 W u)
    (hη_ode : ∀ u > 0, ε * iteratedDeriv 2 η u +
      deriv (fun u' ↦ lam * (u' - uStar) * η u') u - D0 u * k ^ 2 * η u = gp * deriv nStar u)
    (hW_ode : ∀ u > 0, ε * iteratedDeriv 2 W u - lam * (u - uStar) * deriv W u -
      D0 u * k ^ 2 * W u = -alpha0 * u)
    (hint_nStar : IntegrableOn (fun u ↦ gp * deriv nStar u * W u) (Ioi (0 : ℝ)))
    (hint_η : IntegrableOn (fun u ↦ u * η u) (Ioi (0 : ℝ)))
    (h0 : Tendsto (stateBoundaryPairing ε lam uStar η W) (𝓝[>] 0) (𝓝 0))
    (htop : Tendsto (stateBoundaryPairing ε lam uStar η W) atTop (𝓝 0)) :
    Dc * k ^ 2 + beta + (∫ u in Ioi (0 : ℝ), gp * deriv nStar u * W u) = 0 ↔
      Dc * k ^ 2 + beta - alpha0 * (∫ u in Ioi (0 : ℝ), u * η u) = 0 := by
  have heq := adjoint_bifurcation_integral_eq hη_cd hW_cd hη_ode hW_ode hint_nStar hint_η h0 htop
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exponential smallness of the discrepancy between the direct WKBJ and adjoint bifurcation
integrals for `wkbjEta` and `steadyDensityLead`. -/
theorem isExpSmall_adjoint_bifurcation_integral_wkbjEta {D0 : ℝ → ℝ} {q W : ℝ → ℝ → ℝ}
    {lam uStar rhoStar gp alpha0 k p : ℝ} (hlam : 0 < lam) (huStar : 0 < uStar)
    (hq_cd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ≥ 0, ContDiffAt ℝ 2 (q ε) u)
    (hW_cd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ≥ 0, ContDiffAt ℝ 2 (W ε) u)
    (hq_poly : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPolyBoundedOnIoi (q ε) uStar ∧
      IsPolyBoundedOnIoi (deriv (q ε)) uStar)
    (hW_poly : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPolyBoundedOnIoi (W ε) uStar ∧
      IsPolyBoundedOnIoi (deriv (W ε)) uStar)
    (hη_ode : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u > 0, ε * iteratedDeriv 2 (wkbjEta lam uStar ε (q ε)) u +
      deriv (fun u' ↦ lam * (u' - uStar) * wkbjEta lam uStar ε (q ε) u') u -
      D0 u * k ^ 2 * wkbjEta lam uStar ε (q ε) u =
      gp * deriv (steadyDensityLead rhoStar lam uStar ε) u)
    (hW_ode : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u > 0,
      ε * iteratedDeriv 2 (W ε) u - lam * (u - uStar) * deriv (W ε) u -
        D0 u * k ^ 2 * W ε u = -alpha0 * u)
    (hq0_bigO : (fun ε ↦ q ε 0) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p))
    (hq1_bigO : (fun ε ↦ deriv (q ε) 0) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p))
    (hW0_bigO : (fun ε ↦ W ε 0) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p))
    (hW1_bigO : (fun ε ↦ deriv (W ε) 0) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p)) :
    IsExpSmall (fun ε ↦
      (alpha0 * ∫ u in Ioi (0 : ℝ), u * wkbjEta lam uStar ε (q ε) u) -
        (-∫ u in Ioi (0 : ℝ), gp * deriv (steadyDensityLead rhoStar lam uStar ε) u * W ε u)) := by
  have hrp : (fun ε : ℝ ↦ ε ^ p * ε ^ p) =ᶠ[𝓝[>] (0 : ℝ)] fun ε ↦ ε ^ (p + p) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε); exact (rpow_add hε p p).symm
  have hexp1 := (isExpSmall_mul_isBigO_rpow (isExpSmall_gaussKernel_zero hlam huStar)
    ((hq1_bigO.mul hW0_bigO).congr' EventuallyEq.rfl hrp)).mul_rpow (-(1 / 2 : ℝ))
  have hexp2 := (isExpSmall_mul_isBigO_rpow (isExpSmall_gaussKernel_zero hlam huStar)
    ((hq0_bigO.mul hW1_bigO).congr' EventuallyEq.rfl hrp)).mul_rpow (-(1 / 2 : ℝ))
  refine (hexp1.sub hexp2).neg.congr ?_
  filter_upwards [self_mem_nhdsWithin, hq_cd, hW_cd, hq_poly, hW_poly, hη_ode, hW_ode] with
    ε (hε : 0 < ε) hqc hWc ⟨hqp, hq'p⟩ ⟨hWp, hW'p⟩ hηe hWe
  have hη_c2 : ∀ u ≥ 0, ContDiffAt ℝ 2 (wkbjEta lam uStar ε (q ε)) u := fun u hu ↦ by
    rw [show wkbjEta lam uStar ε (q ε) =
      fun v ↦ ε ^ (-(3 / 2 : ℝ)) * q ε v * gaussKernel lam uStar ε v from
      funext fun _ ↦ wkbjEta_apply _ _ _ _ _]
    exact (contDiffAt_const.mul (hqc u hu)).mul (contDiff_gaussKernel lam uStar ε).contDiffAt
  have hq_meas : AEStronglyMeasurable (q ε) (volume.restrict (Ioi (0 : ℝ))) :=
    ContinuousOn.aestronglyMeasurable
      (fun u (hu : 0 < u) ↦ (hqc u hu.le).continuousAt.continuousWithinAt) measurableSet_Ioi
  have hW_meas : AEStronglyMeasurable (W ε) (volume.restrict (Ioi (0 : ℝ))) :=
    ContinuousOn.aestronglyMeasurable
      (fun u (hu : 0 < u) ↦ (hWc u hu.le).continuousAt.continuousWithinAt) measurableSet_Ioi
  have hint_nStar : IntegrableOn
      (fun u ↦ gp * deriv (steadyDensityLead rhoStar lam uStar ε) u * W ε u) (Ioi (0 : ℝ)) := by
    rw [show (fun u ↦ gp * deriv (steadyDensityLead rhoStar lam uStar ε) u * W ε u) =
        fun u ↦ ((-gp * ε ^ (-(3 / 2 : ℝ)) * rhoStar * Real.sqrt (lam ^ 3 / (2 * Real.pi))) *
          ((u - uStar) ^ 1 * W ε u)) * gaussKernel lam uStar ε u by
      ext u; rw [deriv_steadyDensityLead rhoStar hlam hε uStar u, pow_one]; ring]
    have hsub_meas : AEStronglyMeasurable (fun u ↦ (u - uStar) ^ 1 * W ε u)
        (volume.restrict (Ioi (0 : ℝ))) :=
      (((continuous_id.sub (continuous_const (y := uStar))).pow 1).aestronglyMeasurable).mul hW_meas
    exact integrableOn_mul_gaussKernel_Ioi hlam hε (hsub_meas.const_mul _)
      (((IsPolyBoundedOnIoi.sub_pow 1 uStar).mul hWp).const_mul _)
  have hint_η : IntegrableOn (fun u ↦ u * wkbjEta lam uStar ε (q ε) u) (Ioi (0 : ℝ)) := by
    rw [show (fun u ↦ u * wkbjEta lam uStar ε (q ε) u) =
        fun u ↦ (ε ^ (-(3 / 2 : ℝ)) * (u * q ε u)) * gaussKernel lam uStar ε u by
      ext u; simp only [wkbjEta_apply]; ring]
    exact integrableOn_mul_gaussKernel_Ioi hlam hε
      ((continuous_id.aestronglyMeasurable.mul hq_meas).const_mul _)
      (((IsPolyBoundedOnIoi.id uStar).mul hqp).const_mul _)
  have hB_cont0 : ContinuousAt (stateBoundaryPairing ε lam uStar
      (wkbjEta lam uStar ε (q ε)) (W ε)) 0 := by
    have hη1 : ContDiffAt ℝ 1 (deriv (wkbjEta lam uStar ε (q ε))) 0 := by
      simpa only [iteratedDeriv_one] using (hη_c2 0 le_rfl).derivWithin (m := 1) (by norm_num)
    have hW1 : ContDiffAt ℝ 1 (deriv (W ε)) 0 := by
      simpa only [iteratedDeriv_one] using (hWc 0 le_rfl).derivWithin (m := 1) (by norm_num)
    rw [stateBoundaryPairing_def]
    exact (((continuousAt_const.mul hη1.continuousAt).add
      ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul
        (hη_c2 0 le_rfl).continuousAt)).mul (hWc 0 le_rfl).continuousAt).sub
      ((continuousAt_const.mul (hη_c2 0 le_rfl).continuousAt).mul hW1.continuousAt)
  have hpow : ε * ε ^ (-(3 / 2 : ℝ)) = ε ^ (-(1 / 2 : ℝ)) := by
    nth_rw 1 [← rpow_one ε]; rw [← rpow_add hε]; norm_num
  have htop : Tendsto (stateBoundaryPairing ε lam uStar (wkbjEta lam uStar ε (q ε)) (W ε))
      atTop (𝓝 0) := by
    have htsub := (tendsto_gaussKernel_mul_atTop hlam hε
      ((hq'p.mul hWp).const_mul (ε ^ (-(1 / 2 : ℝ))))).sub
      (tendsto_gaussKernel_mul_atTop hlam hε ((hqp.mul hW'p).const_mul (ε ^ (-(1 / 2 : ℝ)))))
    rw [sub_zero] at htsub
    refine htsub.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u (hu : 0 < u)
    rw [stateBoundaryPairing_apply,
      wkbjEta_stateFlux hε ((hqc u hu.le).differentiableAt (by norm_num)), wkbjEta_apply]
    linear_combination (q ε u * gaussKernel lam uStar ε u * deriv (W ε) u) * hpow
  rw [adjoint_bifurcation_integral_eq (fun u hu ↦ hη_c2 u hu.le) (fun u hu ↦ hWc u hu.le)
    hηe hWe hint_nStar hint_η (hB_cont0.tendsto.mono_left nhdsWithin_le_nhds) htop,
    stateBoundaryPairing_apply,
    wkbjEta_stateFlux hε ((hqc 0 le_rfl).differentiableAt (by norm_num)), wkbjEta_apply]
  linear_combination -(q ε 0 * gaussKernel lam uStar ε 0 * deriv (W ε) 0) * hpow

/-! ### Part 5: Adjoint Power-Series Recurrence `wCoeff` and Smooth Jet Uniqueness -/

/-- Recursive power-series coefficients $\updown{W}{j}{\ell}$ around $u = u^*$, where `D0Jet m`
represents $\mathcal{D}_0^{(m)}(u^*)$. -/
def wCoeff (D0Jet : ℕ → ℝ) (k lam alpha0 uStar : ℝ) : ℕ → ℕ → ℝ
  | 0, 0 => alpha0 * uStar / (D0Jet 0 * k ^ 2)
  | 0, 1 =>
    (alpha0 - wCoeff D0Jet k lam alpha0 uStar 0 0 * D0Jet 1 * k ^ 2) / (D0Jet 0 * k ^ 2 + lam)
  | 0, ℓ + 2 => (-k ^ 2 * ∑ m ∈ Finset.Icc 1 (ℓ + 2), if 1 ≤ m then
      (D0Jet m / (m.factorial : ℝ)) * wCoeff D0Jet k lam alpha0 uStar 0 (ℓ + 2 - m) else 0) /
      (D0Jet 0 * k ^ 2 + ((ℓ + 2 : ℕ) : ℝ) * lam)
  | j + 1, ℓ =>
    ((((ℓ + 1 : ℕ) : ℝ) * ((ℓ + 2 : ℕ) : ℝ) * wCoeff D0Jet k lam alpha0 uStar j (ℓ + 2)) -
      k ^ 2 * ∑ m ∈ Finset.Icc 1 ℓ, if 1 ≤ m ∧ m ≤ ℓ then
        (D0Jet m / (m.factorial : ℝ)) * wCoeff D0Jet k lam alpha0 uStar (j + 1) (ℓ - m) else 0) /
      (D0Jet 0 * k ^ 2 + (ℓ : ℝ) * lam)
termination_by j ℓ => (j, ℓ)
decreasing_by
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self j)
  · exact Prod.Lex.right _ (by omega)

/-- Defining recurrence evaluation for `wCoeff` at `(0, 0)`. -/
theorem wCoeff_zero_zero (D0Jet : ℕ → ℝ) (k lam alpha0 uStar : ℝ) :
    wCoeff D0Jet k lam alpha0 uStar 0 0 = alpha0 * uStar / (D0Jet 0 * k ^ 2) := by simp [wCoeff]

/-- Defining recurrence evaluation for `wCoeff` at `(0, 1)`. -/
theorem wCoeff_zero_one (D0Jet : ℕ → ℝ) (k lam alpha0 uStar : ℝ) :
    wCoeff D0Jet k lam alpha0 uStar 0 1 =
      (alpha0 - wCoeff D0Jet k lam alpha0 uStar 0 0 * D0Jet 1 * k ^ 2) /
        (D0Jet 0 * k ^ 2 + lam) := by rw [wCoeff.eq_2]

/-- Closed-form expression for $\updown{W}{0}{1}$ when $\mathcal{D}_{0*} \neq 0$ and $k \neq 0$. -/
theorem wCoeff_zero_one_closed (D0Jet : ℕ → ℝ) {k : ℝ} (lam alpha0 uStar : ℝ)
    (hD0 : D0Jet 0 ≠ 0) (hk : k ≠ 0) :
    wCoeff D0Jet k lam alpha0 uStar 0 1 =
      alpha0 * (1 - uStar * D0Jet 1 / D0Jet 0) / (D0Jet 0 * k ^ 2 + lam) := by
  rw [wCoeff_zero_one, wCoeff_zero_zero]; congr 1; field_simp [hD0, hk]

/-- Defining recurrence evaluation for `wCoeff` at `(0, ℓ + 2)`. -/
theorem wCoeff_zero_add_two (D0Jet : ℕ → ℝ) (k lam alpha0 uStar : ℝ) (ℓ : ℕ) :
    wCoeff D0Jet k lam alpha0 uStar 0 (ℓ + 2) = (-k ^ 2 * ∑ m ∈ Finset.Icc 1 (ℓ + 2),
      (D0Jet m / (m.factorial : ℝ)) * wCoeff D0Jet k lam alpha0 uStar 0 (ℓ + 2 - m)) /
      (D0Jet 0 * k ^ 2 + ((ℓ + 2 : ℕ) : ℝ) * lam) := by
  have hsum : (∑ m ∈ Finset.Icc 1 (ℓ + 2), if 1 ≤ m then
        (D0Jet m / (m.factorial : ℝ)) * wCoeff D0Jet k lam alpha0 uStar 0 (ℓ + 2 - m) else 0) =
      ∑ m ∈ Finset.Icc 1 (ℓ + 2),
        (D0Jet m / (m.factorial : ℝ)) * wCoeff D0Jet k lam alpha0 uStar 0 (ℓ + 2 - m) :=
    Finset.sum_congr rfl fun m hm ↦ by simp [(Finset.mem_Icc.mp hm).1]
  rw [wCoeff.eq_3, hsum]

/-- Explicit unfolding of $\updown{W}{0}{2}$. -/
theorem wCoeff_zero_two (D0Jet : ℕ → ℝ) (k lam alpha0 uStar : ℝ) :
    wCoeff D0Jet k lam alpha0 uStar 0 2 =
      -k ^ 2 * (D0Jet 1 * wCoeff D0Jet k lam alpha0 uStar 0 1 +
        (D0Jet 2 / 2) * wCoeff D0Jet k lam alpha0 uStar 0 0) / (D0Jet 0 * k ^ 2 + 2 * lam) := by
  rw [wCoeff_zero_add_two, show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
  norm_num

/-- Explicit unfolding of $\updown{W}{0}{3}$. -/
theorem wCoeff_zero_three (D0Jet : ℕ → ℝ) (k lam alpha0 uStar : ℝ) :
    wCoeff D0Jet k lam alpha0 uStar 0 3 =
      -k ^ 2 * (D0Jet 1 * wCoeff D0Jet k lam alpha0 uStar 0 2 +
        (D0Jet 2 / 2) * wCoeff D0Jet k lam alpha0 uStar 0 1 +
        (D0Jet 3 / 6) * wCoeff D0Jet k lam alpha0 uStar 0 0) / (D0Jet 0 * k ^ 2 + 3 * lam) := by
  rw [wCoeff_zero_add_two, show Finset.Icc 1 3 = insert 1 {2, 3} by decide,
    Finset.sum_insert (by simp), Finset.sum_pair (by norm_num)]; norm_num; ring

/-- Defining recurrence evaluation for `wCoeff` at `(j + 1, ℓ)`. -/
theorem wCoeff_succ_eq (D0Jet : ℕ → ℝ) (k lam alpha0 uStar : ℝ) (j ℓ : ℕ) :
    wCoeff D0Jet k lam alpha0 uStar (j + 1) ℓ =
      ((((ℓ + 1 : ℕ) : ℝ) * ((ℓ + 2 : ℕ) : ℝ) * wCoeff D0Jet k lam alpha0 uStar j (ℓ + 2)) -
        k ^ 2 * ∑ m ∈ Finset.Icc 1 ℓ,
          (D0Jet m / (m.factorial : ℝ)) * wCoeff D0Jet k lam alpha0 uStar (j + 1) (ℓ - m)) /
        (D0Jet 0 * k ^ 2 + (ℓ : ℝ) * lam) := by
  have hsum : (∑ m ∈ Finset.Icc 1 ℓ, if 1 ≤ m ∧ m ≤ ℓ then
        (D0Jet m / (m.factorial : ℝ)) * wCoeff D0Jet k lam alpha0 uStar (j + 1) (ℓ - m) else 0) =
      ∑ m ∈ Finset.Icc 1 ℓ,
        (D0Jet m / (m.factorial : ℝ)) * wCoeff D0Jet k lam alpha0 uStar (j + 1) (ℓ - m) :=
    Finset.sum_congr rfl fun m hm ↦ by simp [Finset.mem_Icc.mp hm]
  rw [wCoeff.eq_4, hsum]

/-- Defining recurrence evaluation for `wCoeff` at `(j + 1, 0)`. -/
theorem wCoeff_succ_zero (D0Jet : ℕ → ℝ) (k lam alpha0 uStar : ℝ) (j : ℕ) :
    wCoeff D0Jet k lam alpha0 uStar (j + 1) 0 =
      2 * wCoeff D0Jet k lam alpha0 uStar j 2 / (D0Jet 0 * k ^ 2) := by rw [wCoeff_succ_eq]; simp

private lemma iteratedDeriv_wODE_lhs {D0 W : ℝ → ℝ} {uStar k lam : ℝ} {ℓ : ℕ}
    (hD0 : ContDiffAt ℝ ⊤ D0 uStar) (hW : ContDiffAt ℝ ⊤ W uStar) :
    iteratedDeriv ℓ (fun u ↦ lam * (u - uStar) * deriv W u + D0 u * k ^ 2 * W u) uStar =
      (D0 uStar * k ^ 2 + (ℓ : ℝ) * lam) * iteratedDeriv ℓ W uStar +
        k ^ 2 * (ℓ.factorial : ℝ) * ∑ m ∈ Finset.Icc 1 ℓ, (iteratedDeriv m D0 uStar /
          (m.factorial : ℝ)) * (iteratedDeriv (ℓ - m) W uStar / ((ℓ - m).factorial : ℝ)) := by
  have hD0_l : ContDiffAt ℝ (ℓ : ℕ) D0 uStar := hD0.of_le le_top
  have hW_l1 : ContDiffAt ℝ (ℓ + 1 : ℕ) W uStar := hW.of_le le_top
  have hW_l : ContDiffAt ℝ (ℓ : ℕ) W uStar := hW_l1.of_le (by norm_cast; omega)
  have ha : ContDiffAt ℝ (ℓ : ℕ) (fun u ↦ u - uStar) uStar := contDiffAt_id.sub contDiffAt_const
  have hb : ContDiffAt ℝ (ℓ : ℕ) (deriv W) uStar := by
    simpa only [iteratedDeriv_one] using hW_l1.derivWithin (m := (ℓ : ℕ)) le_rfl
  have hdr : iteratedDeriv ℓ (fun u ↦ (u - uStar) * deriv W u) uStar =
      (ℓ : ℝ) * iteratedDeriv ℓ W uStar := by
    rw [iteratedDeriv_fun_mul ha hb]
    have hid : ∀ i, iteratedDeriv i (fun u ↦ u - uStar) uStar = if i = 1 then 1 else 0 :=
      fun i ↦ by
        have hs := congrFun (iteratedDeriv_comp_sub_const i (fun x : ℝ ↦ x) uStar) uStar
        rw [sub_self] at hs; exact hs.trans iteratedDeriv_fun_id_zero
    cases ℓ with
    | zero => simp [hid]
    | succ n =>
      rw [Finset.sum_eq_single 1]; · simp [hid, iteratedDeriv_succ']
      · intro i _ hi; simp [hid i, hi]
      · intro hm; simp [Finset.mem_range] at hm
  have hpr : iteratedDeriv ℓ (fun u ↦ D0 u * W u) uStar = D0 uStar * iteratedDeriv ℓ W uStar +
      (ℓ.factorial : ℝ) * ∑ m ∈ Finset.Icc 1 ℓ, (iteratedDeriv m D0 uStar / (m.factorial : ℝ)) *
        (iteratedDeriv (ℓ - m) W uStar / ((ℓ - m).factorial : ℝ)) := by
    rw [iteratedDeriv_fun_mul hD0_l hW_l, ← Nat.Ico_zero_eq_range,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ ℓ)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
      show Finset.Ico 1 (ℓ + 1) = Finset.Icc 1 ℓ by ext m; simp]
    congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hreal : (ℓ.choose m : ℝ) * ((m.factorial : ℝ) * ((ℓ - m).factorial : ℝ)) =
        (ℓ.factorial : ℝ) := by
      exact_mod_cast (by simpa [mul_assoc] using
        Nat.choose_mul_factorial_mul_factorial (Finset.mem_Icc.mp hm).2 :
          ℓ.choose m * (m ! * (ℓ - m)!) = ℓ !)
    have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos m).ne'
    have hnm_ne : ((ℓ - m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
    rw [show (ℓ.choose m : ℝ) = (ℓ.factorial : ℝ) / ((m.factorial : ℝ) * ((ℓ - m).factorial : ℝ))
      by field_simp [hm_ne, hnm_ne]; linarith]; ring
  rw [show (fun u ↦ lam * (u - uStar) * deriv W u + D0 u * k ^ 2 * W u) =
      fun u ↦ lam * ((u - uStar) * deriv W u) + k ^ 2 * (D0 u * W u) by ext u; ring,
    iteratedDeriv_fun_add (contDiffAt_const.mul (ha.mul hb))
      (contDiffAt_const.mul (hD0_l.mul hW_l)),
    iteratedDeriv_const_mul_field lam (fun u ↦ (u - uStar) * deriv W u),
    iteratedDeriv_const_mul_field (k ^ 2) (fun u ↦ D0 u * W u), hdr, hpr]; ring

private lemma sum_Icc_iteratedDeriv_wCoeff {D0 W : ℝ → ℝ} {uStar k lam alpha0 : ℝ} {j ℓ : ℕ}
    (hih : ∀ m ∈ Finset.Icc 1 ℓ, iteratedDeriv (ℓ - m) W uStar = (((ℓ - m).factorial : ℝ)) *
      wCoeff (fun r ↦ iteratedDeriv r D0 uStar) k lam alpha0 uStar j (ℓ - m)) :
    (∑ m ∈ Finset.Icc 1 ℓ, (iteratedDeriv m D0 uStar / (m.factorial : ℝ)) *
        (iteratedDeriv (ℓ - m) W uStar / ((ℓ - m).factorial : ℝ))) =
      ∑ m ∈ Finset.Icc 1 ℓ, (iteratedDeriv m D0 uStar / (m.factorial : ℝ)) *
        wCoeff (fun r ↦ iteratedDeriv r D0 uStar) k lam alpha0 uStar j (ℓ - m) :=
  Finset.sum_congr rfl fun m hm ↦ by
    rw [hih m hm, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne')]

/-- Taylor jet uniqueness for the smooth outer adjoint ODE hierarchy around $u = u^*$. -/
theorem iteratedDeriv_eq_wCoeff {D0 : ℝ → ℝ} {WSeq : ℕ → ℝ → ℝ} {uStar k lam alpha0 : ℝ}
    (hD0_cd : ContDiffAt ℝ ⊤ D0 uStar) (hD0_pos : 0 < D0 uStar) (hk : k ≠ 0) (hlam : 0 < lam)
    (hW_cd : ∀ j : ℕ, ContDiffAt ℝ ⊤ (WSeq j) uStar)
    (hW0 : ∀ᶠ u in 𝓝 uStar,
      lam * (u - uStar) * deriv (WSeq 0) u + D0 u * k ^ 2 * WSeq 0 u = alpha0 * u)
    (hW_step : ∀ j ≥ 1, ∀ᶠ u in 𝓝 uStar, lam * (u - uStar) * deriv (WSeq j) u +
      D0 u * k ^ 2 * WSeq j u = iteratedDeriv 2 (WSeq (j - 1)) u) :
    ∀ j ℓ : ℕ, iteratedDeriv ℓ (WSeq j) uStar =
      (ℓ.factorial : ℝ) * wCoeff (fun m ↦ iteratedDeriv m D0 uStar) k lam alpha0 uStar j ℓ := by
  let D0Jet : ℕ → ℝ := fun m ↦ iteratedDeriv m D0 uStar
  have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
  intro j; induction j with
  | zero =>
    intro ℓ; induction ℓ using Nat.strong_induction_on with
    | _ ℓ ih =>
      rcases ℓ with _ | _ | n
      · have hpt := Filter.EventuallyEq.eq_of_nhds hW0
        simp only [sub_self, mul_zero, zero_mul, zero_add] at hpt
        rw [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul, wCoeff_zero_zero,
          show iteratedDeriv 0 D0 uStar = D0 uStar by simp, eq_div_iff (mul_pos hD0_pos hk2).ne']
        linarith
      · have hderiv := Filter.EventuallyEq.iteratedDeriv_eq 1 hW0
        rw [iteratedDeriv_wODE_lhs hD0_cd (hW_cd 0)] at hderiv
        have hsum := sum_Icc_iteratedDeriv_wCoeff fun m hm ↦
          ih (1 - m) (by have := (Finset.mem_Icc.mp hm).1; omega)
        change _ = iteratedDeriv 1 (fun u ↦ alpha0 * u) uStar at hderiv
        rw [hsum, show iteratedDeriv 1 (fun u ↦ alpha0 * u) uStar = alpha0 by
          rw [iteratedDeriv_const_mul_field, iteratedDeriv_one, deriv_id'', mul_one],
          Finset.Icc_self, Finset.sum_singleton] at hderiv
        rw [Nat.factorial_one, Nat.cast_one, one_mul, wCoeff_zero_one,
          show iteratedDeriv 0 D0 uStar = D0 uStar by simp,
          eq_div_iff (by positivity : 0 < D0 uStar * k ^ 2 + lam).ne']
        simp only [Nat.cast_one, one_mul, Nat.factorial_one, div_one, Nat.sub_self] at hderiv
        linarith
      · have hderiv := Filter.EventuallyEq.iteratedDeriv_eq (n + 2) hW0
        rw [iteratedDeriv_wODE_lhs hD0_cd (hW_cd 0)] at hderiv
        have hsum := sum_Icc_iteratedDeriv_wCoeff fun m hm ↦
          ih (n + 2 - m) (by have := (Finset.mem_Icc.mp hm).1; omega)
        change _ = iteratedDeriv (n + 2) (fun u ↦ alpha0 * u) uStar at hderiv
        rw [hsum, show iteratedDeriv (n + 2) (fun u ↦ alpha0 * u) uStar = 0 by
          rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_id]; simp] at hderiv
        change iteratedDeriv (n + 2) (WSeq 0) uStar =
          ((n + 2).factorial : ℝ) * wCoeff D0Jet k lam alpha0 uStar 0 (n + 2)
        rw [wCoeff_zero_add_two, show D0Jet 0 = D0 uStar by simp [D0Jet], mul_div_assoc',
          eq_div_iff (by positivity : 0 < D0 uStar * k ^ 2 + ((n + 2 : ℕ) : ℝ) * lam).ne']
        change _ + k ^ 2 * ((n + 2).factorial : ℝ) * (∑ m ∈ Finset.Icc 1 (n + 2),
          (D0Jet m / (m.factorial : ℝ)) * wCoeff D0Jet k lam alpha0 uStar 0 (n + 2 - m)) = 0
          at hderiv
        linear_combination hderiv
  | succ j ihj =>
    intro ℓ; induction ℓ using Nat.strong_induction_on with
    | _ ℓ ih =>
      have hderiv := Filter.EventuallyEq.iteratedDeriv_eq ℓ (hW_step (j + 1) (Nat.succ_pos j))
      simp only [Nat.add_sub_cancel] at hderiv
      rw [iteratedDeriv_wODE_lhs hD0_cd (hW_cd (j + 1))] at hderiv
      have hsum := sum_Icc_iteratedDeriv_wCoeff fun m hm ↦
        ih (ℓ - m) (by have := Finset.mem_Icc.mp hm; omega)
      have hrhs : iteratedDeriv ℓ (iteratedDeriv 2 (WSeq j)) uStar =
          (ℓ.factorial : ℝ) * ((ℓ + 1 : ℕ) : ℝ) * ((ℓ + 2 : ℕ) : ℝ) *
            wCoeff D0Jet k lam alpha0 uStar j (ℓ + 2) := by
        rw [show iteratedDeriv ℓ (iteratedDeriv 2 (WSeq j)) uStar =
            iteratedDeriv (ℓ + 2) (WSeq j) uStar by
          simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply], ihj (ℓ + 2),
          show ((ℓ + 2).factorial : ℝ) =
            (ℓ.factorial : ℝ) * ((ℓ + 1 : ℕ) : ℝ) * ((ℓ + 2 : ℕ) : ℝ) by
          rw [Nat.factorial_succ (ℓ + 1), Nat.factorial_succ ℓ]; push_cast; ring]
      rw [hsum, hrhs] at hderiv
      rw [wCoeff_succ_eq, show iteratedDeriv 0 D0 uStar = D0 uStar by simp, mul_div_assoc',
        eq_div_iff (by positivity : 0 < D0 uStar * k ^ 2 + (ℓ : ℝ) * lam).ne',
        mul_comm (iteratedDeriv ℓ _ _), mul_sub, mul_left_comm (ℓ.factorial : ℝ) (k ^ 2),
        ← mul_assoc (k ^ 2)]
      push_cast at hderiv ⊢; linarith

/-! ### Part 6: Fredholm Solvability Conditions and Second-Order Satisfaction -/

/-- First Fredholm solvability identity under Neumann spatial BCs and vanishing state flux. -/
theorem fredholm_solvability_first_eq {L ε lam uStar gp : ℝ} {D0 nStar v2 : ℝ → ℝ}
    {v1 g1 : ℝ → ℝ → ℝ} (hL : 0 ≤ L)
    (heq : ∀ x ∈ Ioo (0 : ℝ) L, ∀ u > 0, linOpDensity D0 ε lam uStar gp nStar v1 v2 x u = g1 x u)
    (hv1_x : ∀ u > 0, ∀ x ∈ Icc (0 : ℝ) L, ContDiffAt ℝ 2 (fun x' ↦ v1 x' u) x)
    (hv1_u : ∀ x ∈ Ioo (0 : ℝ) L, ∀ u > 0, ContDiffAt ℝ 2 (fun u' ↦ v1 x u') u)
    (hv1_bc0 : ∀ u > 0, deriv (fun x ↦ v1 x u) 0 = 0)
    (hv1_bcL : ∀ u > 0, deriv (fun x ↦ v1 x u) L = 0)
    (hflux_0 : ∀ x ∈ Ioo (0 : ℝ) L, Tendsto
      (fun u ↦ ε * deriv (fun u' ↦ v1 x u') u + lam * (u - uStar) * v1 x u) (𝓝[>] 0) (𝓝 0))
    (hflux_top : ∀ x ∈ Ioo (0 : ℝ) L, Tendsto
      (fun u ↦ ε * deriv (fun u' ↦ v1 x u') u + lam * (u - uStar) * v1 x u) atTop (𝓝 0))
    (hint_vx : Integrable (Function.uncurry fun x u ↦ D0 u * iteratedDeriv 2 (fun x' ↦ v1 x' u) x)
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))))
    (hint_vu : ∀ x ∈ Ioo (0 : ℝ) L, IntegrableOn
      (fun u ↦ ε * iteratedDeriv 2 (fun u' ↦ v1 x u') u +
        deriv (fun u' ↦ lam * (u' - uStar) * v1 x u') u) (Ioi (0 : ℝ)))
    (hint_nStar : IntegrableOn (deriv nStar) (Ioi (0 : ℝ)))
    (hint_v2 : IntervalIntegrable v2 volume 0 L) :
    (∫ x in (0 : ℝ)..L, ∫ u in Ioi (0 : ℝ), g1 x u) =
      -gp * (∫ u in Ioi (0 : ℝ), deriv nStar u) * (∫ x in (0 : ℝ)..L, v2 x) := by
  rw [intervalIntegral.integral_of_le hL, integral_Ioc_eq_integral_Ioo]
  have hae : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) L), (∫ u in Ioi (0 : ℝ), g1 x u) =
      (∫ u in Ioi (0 : ℝ), D0 u * iteratedDeriv 2 (fun x' ↦ v1 x' u) x) -
        (gp * ∫ u in Ioi (0 : ℝ), deriv nStar u) * v2 x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hint_vx.prod_right_ae] with x hx hx_int
    let f1 : ℝ → ℝ := fun u ↦ D0 u * iteratedDeriv 2 (fun x' ↦ v1 x' u) x
    let f2 : ℝ → ℝ := fun u ↦ ε * iteratedDeriv 2 (fun u' ↦ v1 x u') u +
      deriv (fun u' ↦ lam * (u' - uStar) * v1 x u') u
    let f3 : ℝ → ℝ := fun u ↦ (v2 x * gp) * deriv nStar u
    have hi1 : IntegrableOn f1 (Ioi (0 : ℝ)) := hx_int
    have hi2 : IntegrableOn f2 (Ioi (0 : ℝ)) := hint_vu x hx
    have hi3 : IntegrableOn f3 (Ioi (0 : ℝ)) := hint_nStar.const_mul (v2 x * gp)
    have hpt : EqOn (fun u ↦ g1 x u) (fun u ↦ (f1 u + f2 u) - f3 u) (Ioi (0 : ℝ)) := fun u hu ↦ by
      dsimp only [f1, f2, f3]; rw [← heq x hx u hu, linOpDensity_apply]; ring
    have hvu_zero : (∫ u in Ioi (0 : ℝ), f2 u) = 0 := by
      have hgl := stateSpace_green_lagrange_Ioi (D0 := D0) (W := fun _ ↦ 1) (c := 0) (B0 := 0)
        (hv1_u x hx) (fun _ _ ↦ contDiffAt_const) (by simpa [f2] using hi2)
        (by simp [iteratedDeriv_const]) (by simpa [stateBoundaryPairing_def] using hflux_0 x hx)
        (by simpa [stateBoundaryPairing_def] using hflux_top x hx)
      simpa [f2, iteratedDeriv_const] using hgl
    rw [setIntegral_congr_fun measurableSet_Ioi hpt,
      integral_sub (f := fun u ↦ f1 u + f2 u) (g := f3) (hi1.add hi2) hi3,
      integral_add (f := f1) (g := f2) hi1 hi2, hvu_zero, add_zero]
    dsimp only [f1, f3]; rw [integral_const_mul]; ring
  have hi_v2_Ioo : IntegrableOn v2 (Ioo (0 : ℝ) L) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hL).mp hint_v2
  have hvx_zero : (∫ x in Ioo (0 : ℝ) L,
      ∫ u in Ioi (0 : ℝ), D0 u * iteratedDeriv 2 (fun x' ↦ v1 x' u) x) = 0 := by
    rw [MeasureTheory.integral_integral_swap hint_vx]
    have hu_ae : EqOn (fun u ↦ ∫ x in Ioo (0 : ℝ) L, D0 u * iteratedDeriv 2 (fun x' ↦ v1 x' u) x)
        (fun _ ↦ 0) (Ioi (0 : ℝ)) := fun u hu ↦ by
      dsimp only; rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL,
        intervalIntegral.integral_const_mul]
      have hgl := spatial_green_lagrange_interval hL (hv1_x u hu) (fun _ _ ↦ contDiffAt_const)
        (hv1_bc0 u hu) (hv1_bcL u hu) (deriv_const 0 1) (deriv_const L 1)
      simp only [mul_one, iteratedDeriv_const, Nat.reduceEqDiff, ↓reduceIte, mul_zero,
        intervalIntegral.integral_zero] at hgl
      rw [hgl, mul_zero]
    rw [setIntegral_congr_fun measurableSet_Ioi hu_ae, setIntegral_const, smul_zero]
  have hi_vx_left : IntegrableOn
      (fun x ↦ ∫ u in Ioi (0 : ℝ), D0 u * iteratedDeriv 2 (fun x' ↦ v1 x' u) x) (Ioo 0 L) :=
    hint_vx.integral_prod_left
  rw [integral_congr_ae hae, integral_sub hi_vx_left (hi_v2_Ioo.const_mul _), hvx_zero, zero_sub,
    integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hL]
  ring

/-- Exponential smallness of the first Fredholm solvability integral for `steadyDensityLead`. -/
theorem isExpSmall_fredholm_solvability_first {L lam uStar rhoStar gp p : ℝ}
    {D0 : ℝ → ℝ} {v2 : ℝ → ℝ → ℝ} {v1 g1 : ℝ → ℝ → ℝ → ℝ}
    (hL : 0 ≤ L) (hlam : 0 < lam) (huStar : 0 < uStar)
    (heq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) L, ∀ u > 0,
      linOpDensity D0 ε lam uStar gp (steadyDensityLead rhoStar lam uStar ε)
        (v1 ε) (v2 ε) x u = g1 ε x u)
    (hv1_x : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u > 0, ∀ x ∈ Icc (0 : ℝ) L,
      ContDiffAt ℝ 2 (fun x' ↦ v1 ε x' u) x)
    (hv1_u : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) L, ∀ u > 0,
      ContDiffAt ℝ 2 (fun u' ↦ v1 ε x u') u)
    (hv1_bc0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u > 0, deriv (fun x ↦ v1 ε x u) 0 = 0)
    (hv1_bcL : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u > 0, deriv (fun x ↦ v1 ε x u) L = 0)
    (hflux_0 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) L,
      Tendsto (fun u ↦ ε * deriv (fun u' ↦ v1 ε x u') u + lam * (u - uStar) * v1 ε x u)
        (𝓝[>] 0) (𝓝 0))
    (hflux_top : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) L,
      Tendsto (fun u ↦ ε * deriv (fun u' ↦ v1 ε x u') u + lam * (u - uStar) * v1 ε x u)
        atTop (𝓝 0))
    (hint_vx : ∀ᶠ ε in 𝓝[>] (0 : ℝ), Integrable
      (Function.uncurry fun x u ↦ D0 u * iteratedDeriv 2 (fun x' ↦ v1 ε x' u) x)
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))))
    (hint_vu : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ Ioo (0 : ℝ) L, IntegrableOn
      (fun u ↦ ε * iteratedDeriv 2 (fun u' ↦ v1 ε x u') u +
        deriv (fun u' ↦ lam * (u' - uStar) * v1 ε x u') u) (Ioi (0 : ℝ)))
    (hint_v2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntervalIntegrable (v2 ε) volume 0 L)
    (hv2_bigO : (fun ε ↦ ∫ x in (0 : ℝ)..L, v2 ε x) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p)) :
    IsExpSmall (fun ε ↦ ∫ x in (0 : ℝ)..L, ∫ u in Ioi (0 : ℝ), g1 ε x u) := by
  refine ((isExpSmall_mul_isBigO_rpow (isExpSmall_steadyDensityLead_zero rhoStar hlam huStar)
    hv2_bigO).const_mul gp).congr ?_
  filter_upwards [self_mem_nhdsWithin, heq, hv1_x, hv1_u, hv1_bc0, hv1_bcL, hflux_0, hflux_top,
    hint_vx, hint_vu, hint_v2] with ε (hε : 0 < ε) he hvx hvu hbc0 hbcL hf0 hftop hivx hivu hiv2
  obtain ⟨_, hint_nStar, _, hval_nStar⟩ := steadyDensityLead_ftc rhoStar (uStar := uStar) hlam hε
  rw [fredholm_solvability_first_eq hL he hvx hvu hbc0 hbcL hf0 hftop hivx hivu hint_nStar hiv2,
    hval_nStar]; ring

/-- Second Fredholm solvability orthogonality against $(W(u)\cos(k_n x), \cos(k_n x))$. -/
theorem fredholm_solvability_second_eq_zero {L Dc beta alpha0 ε lam uStar gp : ℝ} {n : ℕ}
    {D0 nStar v2 g2 W : ℝ → ℝ} {v1 g1 : ℝ → ℝ → ℝ} (hL : 0 < L)
    (heq1 : ∀ x ∈ Ioo (0 : ℝ) L, ∀ u > 0, linOpDensity D0 ε lam uStar gp nStar v1 v2 x u = g1 x u)
    (heq2 : ∀ x ∈ Ioo (0 : ℝ) L, linOpSignal Dc beta alpha0 v1 v2 x = g2 x)
    (hW_cd : ∀ u > 0, ContDiffAt ℝ 2 W u)
    (hW_ode : ∀ u > 0, ε * iteratedDeriv 2 W u - lam * (u - uStar) * deriv W u -
      D0 u * neumannWavenumber L n ^ 2 * W u = -alpha0 * u)
    (hW_bif : Dc * neumannWavenumber L n ^ 2 + beta +
      (∫ u in Ioi (0 : ℝ), gp * deriv nStar u * W u) = 0)
    (hv2_cd : ∀ x ∈ Icc (0 : ℝ) L, ContDiffAt ℝ 2 v2 x)
    (hv1_x : ∀ u > 0, ∀ x ∈ Icc (0 : ℝ) L, ContDiffAt ℝ 2 (fun x' ↦ v1 x' u) x)
    (hv1_u : ∀ x ∈ Ioo (0 : ℝ) L, ∀ u > 0, ContDiffAt ℝ 2 (fun u' ↦ v1 x u') u)
    (hv1_bc0 : ∀ u > 0, deriv (fun x ↦ v1 x u) 0 = 0)
    (hv1_bcL : ∀ u > 0, deriv (fun x ↦ v1 x u) L = 0)
    (hv2_bc0 : deriv v2 0 = 0) (hv2_bcL : deriv v2 L = 0)
    (hbc_u0 : ∀ x ∈ Ioo (0 : ℝ) L, Tendsto (stateBoundaryPairing ε lam uStar (fun u ↦ v1 x u)
      (fun u ↦ W u * Real.cos (neumannWavenumber L n * x))) (𝓝[>] 0) (𝓝 0))
    (hbc_utop : ∀ x ∈ Ioo (0 : ℝ) L, Tendsto (stateBoundaryPairing ε lam uStar (fun u ↦ v1 x u)
      (fun u ↦ W u * Real.cos (neumannWavenumber L n * x))) atTop (𝓝 0))
    (hint_nStar_W : IntegrableOn (fun u ↦ gp * deriv nStar u * W u) (Ioi (0 : ℝ)))
    (hint_vx : Integrable
      (Function.uncurry fun x u ↦ D0 u * iteratedDeriv 2 (fun x' ↦ v1 x' u) x *
        (W u * Real.cos (neumannWavenumber L n * x)))
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))))
    (hint_wx : Integrable (Function.uncurry fun x u ↦ v1 x u *
      (D0 u * iteratedDeriv 2 (fun x' ↦ W u * Real.cos (neumannWavenumber L n * x')) x))
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))))
    (hint_vu : Integrable (Function.uncurry fun x u ↦ (ε * iteratedDeriv 2 (fun u' ↦ v1 x u') u +
      deriv (fun u' ↦ lam * (u' - uStar) * v1 x u') u) *
      (W u * Real.cos (neumannWavenumber L n * x)))
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))))
    (hint_wu : Integrable (Function.uncurry fun x u ↦ v1 x u *
      (ε * iteratedDeriv 2 (fun u' ↦ W u' * Real.cos (neumannWavenumber L n * x)) u -
        lam * (u - uStar) * deriv (fun u' ↦ W u' * Real.cos (neumannWavenumber L n * x)) u))
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))))
    (hint_vw_u : Integrable
      (Function.uncurry fun x u ↦ v1 x u * (alpha0 * u * Real.cos (neumannWavenumber L n * x)))
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ))))) :
    (∫ x in (0 : ℝ)..L, ∫ u in Ioi (0 : ℝ),
        g1 x u * W u * Real.cos (neumannWavenumber L n * x)) +
      (∫ x in (0 : ℝ)..L, g2 x * Real.cos (neumannWavenumber L n * x)) = 0 := by
  let k := neumannWavenumber L n
  let w1 : ℝ → ℝ → ℝ := fun x u ↦ W u * Real.cos (k * x)
  let w2 : ℝ → ℝ := fun x ↦ Real.cos (k * x)
  have hw2_cd : ∀ x ∈ Icc (0 : ℝ) L, ContDiffAt ℝ 2 w2 x := fun x _ ↦
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffAt
  have hw2_bc0 : deriv w2 0 = 0 := deriv_cos_neumannWavenumber_zero L n
  have hw2_bcL : deriv w2 L = 0 := deriv_cos_neumannWavenumber_L hL.ne' n
  have hint_vw_nStar : Integrable (Function.uncurry fun x u ↦ v2 x * gp * deriv nStar u * w1 x u)
      ((volume.restrict (Ioo (0 : ℝ) L)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    obtain ⟨hv2_c0, _, _⟩ := contDiffAt_two_continuousOn hv2_cd
    have hx_int : IntegrableOn (fun x ↦ v2 x * Real.cos (k * x)) (Ioo (0 : ℝ) L) := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hL.le).mp ((hv2_c0.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
          ).intervalIntegrable_of_Icc hL.le)
    exact (hx_int.mul_prod hint_nStar_W).congr
      (Eventually.of_forall fun ⟨x, u⟩ ↦ by dsimp only [Function.uncurry, w1]; ring)
  have hadj := wnaInnerProd_linOp_eq_adjOp (Dc := Dc) (beta := beta) (w1 := w1) (w2 := w2)
    hL.le hv2_cd hw2_cd hv1_x (fun _ _ x hx ↦ contDiffAt_const.mul (hw2_cd x hx)) hv1_u
    (fun _ _ u hu ↦ (hW_cd u hu).mul contDiffAt_const) hv1_bc0 hv1_bcL hv2_bc0 hv2_bcL
    (fun u _ ↦ by
      change deriv (fun x ↦ W u * w2 x) 0 = 0; rw [deriv_const_mul_field, hw2_bc0, mul_zero])
    (fun u _ ↦ by
      change deriv (fun x ↦ W u * w2 x) L = 0; rw [deriv_const_mul_field, hw2_bcL, mul_zero])
    hw2_bc0 hw2_bcL hbc_u0 hbc_utop hint_vx hint_wx hint_vu hint_wu hint_vw_nStar hint_vw_u
  have hrhs_zero : wnaInnerProd L v1 v2 (adjOpDensity D0 ε lam uStar alpha0 w1 w2)
      (adjOpSignal Dc beta gp nStar w1 w2) = 0 := by
    rw [wnaInnerProd_def]
    have hd0 : ∀ x, (∫ u in Ioi (0 : ℝ),
        v1 x u * adjOpDensity D0 ε lam uStar alpha0 w1 w2 x u) = 0 := fun x ↦ by
      have hpt : EqOn (fun u ↦ v1 x u * adjOpDensity D0 ε lam uStar alpha0 w1 w2 x u)
          (fun _ ↦ 0) (Ioi (0 : ℝ)) := fun u hu ↦ by
        dsimp only [w1, w2]
        rw [adjOpDensity_separable, show ε * iteratedDeriv 2 W u - lam * (u - uStar) * deriv W u -
          D0 u * k ^ 2 * W u + alpha0 * u = 0 by linarith [hW_ode u hu]]; ring
      rw [setIntegral_congr_fun measurableSet_Ioi hpt, setIntegral_const, smul_zero]
    have hs0 : ∀ x, v2 x * adjOpSignal Dc beta gp nStar w1 w2 x = 0 := fun x ↦ by
      dsimp only [w1, w2]; rw [adjOpSignal_separable, hW_bif, mul_zero, mul_zero]
    rw [funext hd0, funext hs0]; simp
  rw [hrhs_zero, wnaInnerProd_def, intervalIntegral.integral_of_le hL.le,
    integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le hL.le,
    integral_Ioc_eq_integral_Ioo] at hadj
  rw [intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hL.le, integral_Ioc_eq_integral_Ioo,
    setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
      setIntegral_congr_fun measurableSet_Ioi fun u hu ↦
        (by dsimp only [w1, k]; rw [← heq1 x hx u hu]; ring :
          g1 x u * W u * Real.cos (neumannWavenumber L n * x) =
            linOpDensity D0 ε lam uStar gp nStar v1 v2 x u * w1 x u),
    setIntegral_congr_fun measurableSet_Ioo fun x hx ↦
      (by dsimp only [w2, k]; rw [← heq2 x hx] :
        g2 x * Real.cos (neumannWavenumber L n * x) = linOpSignal Dc beta alpha0 v1 v2 x * w2 x)]
  exact hadj

private lemma secondOrderDensityRHS_separable (gp gpp A k : ℝ) (nStar η : ℝ → ℝ) (x u : ℝ) :
    secondOrderDensityRHS gp gpp nStar (fun x' u' ↦ A * η u' * Real.cos (k * x'))
        (fun x' ↦ A * Real.cos (k * x')) x u =
      (A ^ 2 * Real.cos (k * x) ^ 2) * ((gpp / 2) * deriv nStar u + gp * deriv η u) := by
  have hd : deriv (fun u' ↦ A * η u' * Real.cos (k * x)) u =
      (A * Real.cos (k * x)) * deriv η u := by
    rw [show (fun u' ↦ A * η u' * Real.cos (k * x)) = fun u' ↦ (A * Real.cos (k * x)) * η u' by
      ext u'; ring, deriv_const_mul_field]
  rw [secondOrderDensityRHS_def, hd]; ring

/-- Exact vanishing of the second Fredholm solvability integral at $\mathcal{O}(\delta^2)$. -/
theorem secondOrder_solvability_second_eq_zero {L : ℝ} (hL : L ≠ 0) {n : ℕ} (hn : n ≠ 0)
    (gp gpp A : ℝ) (nStar η W : ℝ → ℝ) :
    (∫ x in (0 : ℝ)..L, ∫ u in Ioi (0 : ℝ),
      secondOrderDensityRHS gp gpp nStar
        (fun x' u' ↦ A * η u' * Real.cos (neumannWavenumber L n * x'))
        (fun x' ↦ A * Real.cos (neumannWavenumber L n * x')) x u *
        W u * Real.cos (neumannWavenumber L n * x)) = 0 := by
  let Iu : ℝ := ∫ u in Ioi (0 : ℝ), ((gpp / 2) * deriv nStar u + gp * deriv η u) * W u
  have hinner : ∀ x : ℝ, (∫ u in Ioi (0 : ℝ), secondOrderDensityRHS gp gpp nStar
        (fun x' u' ↦ A * η u' * Real.cos (neumannWavenumber L n * x'))
        (fun x' ↦ A * Real.cos (neumannWavenumber L n * x')) x u *
        W u * Real.cos (neumannWavenumber L n * x)) =
      (A ^ 2 * Iu) * Real.cos (neumannWavenumber L n * x) ^ 3 := fun x ↦ by
    rw [show (fun u ↦ secondOrderDensityRHS gp gpp nStar
          (fun x' u' ↦ A * η u' * Real.cos (neumannWavenumber L n * x'))
          (fun x' ↦ A * Real.cos (neumannWavenumber L n * x')) x u *
          W u * Real.cos (neumannWavenumber L n * x)) =
        fun u ↦ (A ^ 2 * Real.cos (neumannWavenumber L n * x) ^ 3) *
          (((gpp / 2) * deriv nStar u + gp * deriv η u) * W u) by
      ext u; rw [secondOrderDensityRHS_separable]; ring, integral_const_mul]
    dsimp only [Iu]; ring
  rw [funext hinner, intervalIntegral.integral_const_mul,
    integral_cos_pow_three_neumannWavenumber hL hn, mul_zero]

/-- Exact evaluation of the first Fredholm solvability integral at $\mathcal{O}(\delta^2)$. -/
theorem secondOrder_solvability_first_eq {L : ℝ} (hL : L ≠ 0) {n : ℕ} (hn : n ≠ 0)
    (gp gpp A : ℝ) {nStar η : ℝ → ℝ} (hn_cont0 : ContinuousWithinAt nStar (Ici 0) 0)
    (hn_diff : ∀ u > 0, DifferentiableAt ℝ nStar u)
    (hn_int : IntegrableOn (deriv nStar) (Ioi (0 : ℝ))) (hn_top : Tendsto nStar atTop (𝓝 0))
    (hη_cont0 : ContinuousWithinAt η (Ici 0) 0) (hη_diff : ∀ u > 0, DifferentiableAt ℝ η u)
    (hη_int : IntegrableOn (deriv η) (Ioi (0 : ℝ))) (hη_top : Tendsto η atTop (𝓝 0)) :
    (∫ x in (0 : ℝ)..L, ∫ u in Ioi (0 : ℝ), secondOrderDensityRHS gp gpp nStar
      (fun x' u' ↦ A * η u' * Real.cos (neumannWavenumber L n * x'))
      (fun x' ↦ A * Real.cos (neumannWavenumber L n * x')) x u) =
      -(A ^ 2 * L / 2) * ((gpp / 2) * nStar 0 + gp * η 0) := by
  have hn_ftc : (∫ u in Ioi (0 : ℝ), deriv nStar u) = -nStar 0 := by
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto hn_cont0
      (fun u hu ↦ (hn_diff u hu).hasDerivAt) hn_int hn_top
  have hη_ftc : (∫ u in Ioi (0 : ℝ), deriv η u) = -η 0 := by
    simpa using integral_Ioi_of_hasDerivAt_of_tendsto hη_cont0
      (fun u hu ↦ (hη_diff u hu).hasDerivAt) hη_int hη_top
  have hinner : ∀ x : ℝ, (∫ u in Ioi (0 : ℝ), secondOrderDensityRHS gp gpp nStar
        (fun x' u' ↦ A * η u' * Real.cos (neumannWavenumber L n * x'))
        (fun x' ↦ A * Real.cos (neumannWavenumber L n * x')) x u) =
      -(A ^ 2 * ((gpp / 2) * nStar 0 + gp * η 0)) *
        Real.cos (neumannWavenumber L n * x) ^ 2 := fun x ↦ by
    simp_rw [secondOrderDensityRHS_separable]
    rw [integral_const_mul, integral_add (hn_int.const_mul _) (hη_int.const_mul _),
      integral_const_mul, integral_const_mul, hn_ftc, hη_ftc]; ring
  rw [funext hinner, intervalIntegral.integral_const_mul,
    integral_cos_sq_neumannWavenumber hL hn]; ring

/-- Exponential smallness of the first Fredholm solvability integral at $\mathcal{O}(\delta^2)$
for `steadyDensityLead` and `wkbjEta`. -/
theorem isExpSmall_secondOrder_solvability_first {L lam uStar rhoStar gp gpp A p : ℝ}
    {n : ℕ} {q : ℝ → ℝ → ℝ} (hL : L ≠ 0) (hn : n ≠ 0) (hlam : 0 < lam) (huStar : 0 < uStar)
    (hq_cd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u ≥ 0, ContDiffAt ℝ 1 (q ε) u)
    (hq_poly : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IsPolyBoundedOnIoi (q ε) uStar ∧
      IsPolyBoundedOnIoi (deriv (q ε)) uStar)
    (hq0_bigO : (fun ε ↦ q ε 0) =O[𝓝[>] (0 : ℝ)] (fun ε ↦ ε ^ p)) :
    IsExpSmall (fun ε ↦ ∫ x in (0 : ℝ)..L, ∫ u in Ioi (0 : ℝ),
      secondOrderDensityRHS gp gpp (steadyDensityLead rhoStar lam uStar ε)
        (fun x' u' ↦ A * wkbjEta lam uStar ε (q ε) u' * Real.cos (neumannWavenumber L n * x'))
        (fun x' ↦ A * Real.cos (neumannWavenumber L n * x')) x u) := by
  have hexp_n := (isExpSmall_steadyDensityLead_zero rhoStar hlam huStar).const_mul (gpp / 2)
  have hexp_η := ((isExpSmall_mul_isBigO_rpow (isExpSmall_gaussKernel_zero hlam huStar)
    hq0_bigO).mul_rpow (-(3 / 2 : ℝ))).const_mul gp
  refine ((hexp_n.add hexp_η).const_mul (-(A ^ 2 * L / 2))).congr ?_
  filter_upwards [self_mem_nhdsWithin, hq_cd, hq_poly] with ε (hε : 0 < ε) hqc ⟨hqp, hq'p⟩
  obtain ⟨hn_cont, hn_int, hn_top, _⟩ := steadyDensityLead_ftc rhoStar (uStar := uStar) hlam hε
  have hn_diff : ∀ u > 0, DifferentiableAt ℝ (steadyDensityLead rhoStar lam uStar ε) u :=
    fun u _ ↦ (((hasDerivAt_gaussKernel lam uStar ε u).const_mul
      (steadyNormLead rhoStar lam ε)).congr_of_eventuallyEq
      (Eventually.of_forall fun v ↦ steadyDensityLead_apply _ _ _ _ v)).differentiableAt
  have hη_diff_all : ∀ u ≥ 0, DifferentiableAt ℝ (wkbjEta lam uStar ε (q ε)) u := fun u hu ↦ by
    rw [show wkbjEta lam uStar ε (q ε) =
      fun v ↦ ε ^ (-(3 / 2 : ℝ)) * q ε v * gaussKernel lam uStar ε v from
      funext fun _ ↦ wkbjEta_apply _ _ _ _ _]
    exact ((differentiableAt_const _).mul ((hqc u hu).differentiableAt one_ne_zero)).mul
      (differentiable_gaussKernel lam uStar ε u)
  have hη_int : IntegrableOn (deriv (wkbjEta lam uStar ε (q ε))) (Ioi (0 : ℝ)) := by
    have hq_meas : AEStronglyMeasurable (q ε) (volume.restrict (Ioi (0 : ℝ))) :=
      ContinuousOn.aestronglyMeasurable
        (fun u (hu : 0 < u) ↦ (hqc u hu.le).continuousAt.continuousWithinAt) measurableSet_Ioi
    have hq'_meas : AEStronglyMeasurable (deriv (q ε)) (volume.restrict (Ioi (0 : ℝ))) :=
      ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦ by
        have h0 : ContDiffAt ℝ 0 (deriv (q ε)) u := by
          simpa only [iteratedDeriv_one] using (hqc u hu.le).derivWithin (m := 0) (by norm_num)
        exact h0.continuousAt.continuousWithinAt) measurableSet_Ioi
    have hpt : EqOn (deriv (wkbjEta lam uStar ε (q ε)))
        (fun u ↦ (ε ^ (-(3 / 2 : ℝ)) * (deriv (q ε) u - (lam / ε) * (u - uStar) ^ 1 * q ε u)) *
          gaussKernel lam uStar ε u) (Ioi (0 : ℝ)) := fun u (hu : 0 < u) ↦ by
      dsimp only
      have hd' : HasDerivAt (wkbjEta lam uStar ε (q ε)) _ u :=
        ((((hqc u hu.le).differentiableAt one_ne_zero).hasDerivAt.fun_mul
          (hasDerivAt_gaussKernel lam uStar ε u)).const_mul (ε ^ (-(3 / 2 : ℝ)))
          ).congr_of_eventuallyEq (Eventually.of_forall fun v ↦ by rw [wkbjEta_apply]; ring)
      rw [hd'.deriv, pow_one]; ring
    have hlin_meas : AEStronglyMeasurable (fun u ↦ (lam / ε) * (u - uStar) ^ 1)
        (volume.restrict (Ioi (0 : ℝ))) :=
      (((continuous_id.sub continuous_const).pow 1).aestronglyMeasurable).const_mul (lam / ε)
    have hlin_poly := ((IsPolyBoundedOnIoi.sub_pow 1 uStar).const_mul (lam / ε)).mul hqp
    exact (integrableOn_mul_gaussKernel_Ioi hlam hε
      ((hq'_meas.sub (hlin_meas.mul hq_meas)).const_mul _)
      ((hq'p.sub hlin_poly).const_mul _)).congr_fun hpt.symm measurableSet_Ioi
  have hη_top : Tendsto (wkbjEta lam uStar ε (q ε)) atTop (𝓝 0) :=
    (tendsto_gaussKernel_mul_atTop hlam hε (hqp.const_mul (ε ^ (-(3 / 2 : ℝ))))).congr'
      (by filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u _; rw [wkbjEta_apply]; ring)
  rw [secondOrder_solvability_first_eq hL hn gp gpp A hn_cont.continuousAt.continuousWithinAt
    hn_diff hn_int hn_top (hη_diff_all 0 le_rfl).continuousAt.continuousWithinAt
    (fun u hu ↦ hη_diff_all u hu.le) hη_int hη_top, wkbjEta_apply]; ring

end Papers.arxiv_2510_20781

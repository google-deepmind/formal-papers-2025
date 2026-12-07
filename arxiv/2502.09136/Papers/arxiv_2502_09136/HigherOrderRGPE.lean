module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls", arXiv:2502.09136 (v2),
   https://arxiv.org/abs/2502.09136v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09136.GenericQBallRG
public import Papers.arxiv_2502_09136.DressedGenericOscillon
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Section 6 (Part 1): Fifth-Order RGPE, Deformed $Q$-Balls, and Exact Breather Verification

Formalizes the cubic-quintic RGPE equivalence, exact deformed $Q$-ball solutions, and exact
sine-Gordon breather verification from Section 6 of *Oscillons from $Q$-balls*
(`arXiv:2502.09136v2`, Eqs. 1064–1100, 1115, 1121):
* Cubic-quintic renormalization-group coefficients `\alpha` (`higherOrderAlpha`, Eq. 1064) and
  `\beta` (`higherOrderBeta`, Eq. 1065), rescaling `higherOrderDressedPsi` (Eq. 1080), and exact
  equivalence theorem `higherOrderDressedPsi_iff_rgSecularOp` between the 5th-order RG equation
  `2i\partial_\theta A + \partial^2 A = \alpha\varepsilon^2 A|A|^2 - \beta\varepsilon^4 A|A|^4`
  (Eq. 1075) and the non-universal relativistic PDE
  `(\partial^2 + 1)\Psi = 4\Psi|\Psi|^2 - (16\beta/\alpha^2)\Psi|\Psi|^4` (Eq. 1084).
* Exact deformed $Q$-ball solution `deformedQBall` (Eqs. 1090–1095) and pointwise PDE verification
  `deformedQBall_solves_eq`: `(\partial^2 + 1)\Psi = 4\Psi|\Psi|^2 - \gamma\Psi|\Psi|^4` holds on
  `ℝ^2` for all `|\lambda| \le 1` with `\gamma\lambda^2 < 3`.
* Model specializations `sgHigherOrder_params` (sine-Gordon, Eq. 1098) and
  `cubicQBall_closed_form` (repaired Eq. 1121 for the cubic potential), exact PDE verification
  `sgBreather_solves_sineGordon` of `sgBreather` (Eq. 1115) for `0 \le \lambda < 1`, and explicit
  counterexamples `erratum_eq1100_sgQBall_counterexample` and
  `erratum_eq1121_cubicQBall_counterexample`.

The fifth-order bare hierarchy `\phi_1, \dots, \phi_5` lives in `HigherOrderHierarchy.lean`,
minimal-subtraction RG flow and higher-order dressing live in `HigherOrderMinSub.lean`, the
sine-Gordon breather `O(\lambda^3)` match lives in `HigherOrderBreatherMatch.lean`, and the cubic
dressed `O(\lambda^3)` expansion and Eq. (1127) counterexample live in `HigherOrderCubicMatch.lean`.

## Source correspondence

* `RG_oscillon_long_v9.tex` (`arXiv:2502.09136v2`), Section 6, Eqs. (1064)–(1100), (1115), (1121).

## Formalization Notes

* Eq. (1100): writes `\cosh(2\lambda x)` outside the square root in
  `\Psi_{\mathrm{sG}}^{Q\text{-ball}}`, whereas Eq. (1090) has
  `\sqrt{\tilde{\omega}\cosh(2\lambda x) + 1}` with `\tilde{\omega} = \sqrt{1 - 2\lambda^2}`
  (`erratum_eq1100_sgQBall_counterexample`).
* Eq. (1121): writes `3\sqrt{2}` (`= \sqrt{18}`) instead of `\sqrt{15}` in the numerator of
  `\Psi_{\mathrm{cubic}}^{Q\text{-ball}}` (`erratum_eq1121_cubicQBall_counterexample`, repaired in
  `cubicQBall_closed_form`).
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2502_09136

private lemma diffAt_fst'' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hF : Differentiable ℝ F) (x y : ℝ) :
    DifferentiableAt ℝ (fun s ↦ F (s, y)) x :=
  (hF (x, y)).comp x (differentiableAt_id.prodMk (differentiableAt_const y))

private lemma diffAt_snd'' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hF : Differentiable ℝ F) (x y : ℝ) :
    DifferentiableAt ℝ (fun s ↦ F (x, s)) y :=
  (hF (x, y)).comp y ((differentiableAt_const x).prodMk differentiableAt_id)

/-! ### 1. Cubic-Quintic RG Coefficients and Relativistic PDE Equivalence (Eqs. 1064–1084) -/

section CubicQuinticRG

/-- Cubic RG coefficient `\alpha = 10 a_3^2 / 3 + 3 a_4` (Eq. 1064). -/
def higherOrderAlpha (a₃ a₄ : ℝ) : ℝ :=
  10 * a₃ ^ 2 / 3 + 3 * a₄

theorem higherOrderAlpha_def (a₃ a₄ : ℝ) :
    higherOrderAlpha a₃ a₄ = 10 * a₃ ^ 2 / 3 + 3 * a₄ := rfl

/-- Quintic RG coefficient
`\beta = a_3^4 / 18 + 3 a_4^2 / 8 - 10 a_6 - 56 a_3 a_5 / 3 - 9 a_3^2 a_4` (Eq. 1065). -/
def higherOrderBeta (a₃ a₄ a₅ a₆ : ℝ) : ℝ :=
  a₃ ^ 4 / 18 + 3 * a₄ ^ 2 / 8 - 10 * a₆ - 56 * a₃ * a₅ / 3 - 9 * a₃ ^ 2 * a₄

theorem higherOrderBeta_def (a₃ a₄ a₅ a₆ : ℝ) :
    higherOrderBeta a₃ a₄ a₅ a₆ =
      a₃ ^ 4 / 18 + 3 * a₄ ^ 2 / 8 - 10 * a₆ - 56 * a₃ * a₅ / 3 - 9 * a₃ ^ 2 * a₄ := rfl

/-- Rescaling factor `\sqrt{5 a_3^2 / 6 + 3 a_4 / 4} = \sqrt{\alpha / 4}` relating `A` and
`\Psi` in Eq. (1080). -/
def higherOrderQBallScale (a₃ a₄ : ℝ) : ℝ :=
  Real.sqrt (5 * a₃ ^ 2 / 6 + 3 * a₄ / 4)

theorem higherOrderQBallScale_def (a₃ a₄ : ℝ) :
    higherOrderQBallScale a₃ a₄ = Real.sqrt (5 * a₃ ^ 2 / 6 + 3 * a₄ / 4) := rfl

/-- Dressed complex field `\Psi(p) = \varepsilon \sqrt{5 a_3^2 / 6 + 3 a_4 / 4}\,`
`A(\theta, \bar{\theta}) e^{i\theta}` (Eq. 1080). -/
def higherOrderDressedPsi (ε a₃ a₄ q : ℝ) (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((ε * higherOrderQBallScale a₃ a₄ : ℝ) : ℂ) *
    A (lorentzTheta q p, lorentzThetaBar q p) *
    Complex.exp (Complex.I * (lorentzTheta q p : ℂ))

theorem higherOrderDressedPsi_apply (ε a₃ a₄ q : ℝ) (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    higherOrderDressedPsi ε a₃ a₄ q A p =
      ((ε * higherOrderQBallScale a₃ a₄ : ℝ) : ℂ) *
        A (lorentzTheta q p, lorentzThetaBar q p) *
        Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := rfl

theorem higherOrderQBallScale_sq {a₃ a₄ : ℝ} (hα : 0 < higherOrderAlpha a₃ a₄) :
    higherOrderQBallScale a₃ a₄ ^ 2 = higherOrderAlpha a₃ a₄ / 4 := by
  have hnn : 0 ≤ 5 * a₃ ^ 2 / 6 + 3 * a₄ / 4 := by
    simp only [higherOrderAlpha] at hα
    linarith
  rw [higherOrderQBallScale, Real.sq_sqrt hnn]
  simp only [higherOrderAlpha]
  ring

/-- Exact equivalence theorem (Eqs. 1075, 1080, 1084): when `\varepsilon \ne 0` and
`\alpha = 10 a_3^2 / 3 + 3 a_4 > 0`, `A` solves the 5th-order RG equation
`2i\partial_\theta A + \partial^2 A = \alpha \varepsilon^2 A |A|^2 - \beta \varepsilon^4 A |A|^4`
iff `\Psi` solves
`(\partial^2 + 1)\Psi = 4\Psi |\Psi|^2 - (16\beta / \alpha^2)\Psi |\Psi|^4`. -/
theorem higherOrderDressedPsi_iff_rgSecularOp {ε a₃ a₄ a₅ a₆ q : ℝ} (hε : ε ≠ 0)
    (hα : 0 < higherOrderAlpha a₃ a₄) {A : ℝ × ℝ → ℂ} (hA : ContDiff ℝ 2 A) :
    (∀ p, kleinGordonOp (higherOrderDressedPsi ε a₃ a₄ q A) p =
      4 * higherOrderDressedPsi ε a₃ a₄ q A p *
        (Complex.normSq (higherOrderDressedPsi ε a₃ a₄ q A p) : ℂ) -
      ((16 * higherOrderBeta a₃ a₄ a₅ a₆ / higherOrderAlpha a₃ a₄ ^ 2 : ℝ) : ℂ) *
        higherOrderDressedPsi ε a₃ a₄ q A p *
        (Complex.normSq (higherOrderDressedPsi ε a₃ a₄ q A p) : ℂ) ^ 2) ↔
      (∀ r, rgSecularOp A r =
        ((higherOrderAlpha a₃ a₄ * ε ^ 2 : ℝ) : ℂ) * A r * (Complex.normSq (A r) : ℂ) -
          ((higherOrderBeta a₃ a₄ a₅ a₆ * ε ^ 4 : ℝ) : ℂ) * A r *
            (Complex.normSq (A r) : ℂ) ^ 2) := by
  let α := higherOrderAlpha a₃ a₄
  let β := higherOrderBeta a₃ a₄ a₅ a₆
  let c := higherOrderQBallScale a₃ a₄
  have hc2 : c ^ 2 = α / 4 := higherOrderQBallScale_sq hα
  have hcpos : 0 < c := by
    apply Real.sqrt_pos.mpr
    simp only [higherOrderAlpha] at hα
    linarith
  have hfac : ((ε * c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hε hcpos.ne')
  have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  have heq : higherOrderDressedPsi ε a₃ a₄ q A = fun p ↦ ((ε * c : ℝ) : ℂ) *
      (A (lorentzTheta q p, lorentzThetaBar q p) *
        Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) := by
    ext p; simp only [higherOrderDressedPsi, c]; ring
  have hnorm (p : ℝ × ℝ) :
      (Complex.normSq (higherOrderDressedPsi ε a₃ a₄ q A p) : ℂ) =
        ((ε ^ 2 * c ^ 2 : ℝ) : ℂ) *
          (Complex.normSq (A (lorentzTheta q p, lorentzThetaBar q p)) : ℂ) := by
    simp only [higherOrderDressedPsi, c, Complex.normSq_mul, Complex.normSq_ofReal]
    have hre : (Complex.I * (lorentzTheta q p : ℂ)).re = 0 := by simp
    have hnorm1 : ‖Complex.exp (Complex.I * (lorentzTheta q p : ℂ))‖ = 1 := by
      rw [Complex.norm_exp, hre, Real.exp_zero]
    have hce : Complex.normSq (Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm1, one_pow]
    rw [hce, mul_one]; push_cast; ring
  have hleft (p : ℝ × ℝ) :
      kleinGordonOp (higherOrderDressedPsi ε a₃ a₄ q A) p =
        ((ε * c : ℝ) : ℂ) * rgSecularOp A (lorentzTheta q p, lorentzThetaBar q p) *
          Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by
    rw [heq, kleinGordonOp_const_mul, kleinGordonOp_mul_cexp_lorentz q hA p]; ring
  have hc2C : (4 : ℂ) * (c : ℂ) ^ 2 = (α : ℂ) := by
    have := congrArg (fun x : ℝ ↦ (x : ℂ)) hc2
    push_cast at this
    linear_combination 4 * this
  have hc4C : (16 : ℂ) * (c : ℂ) ^ 4 = (α : ℂ) ^ 2 := by
    calc (16 : ℂ) * (c : ℂ) ^ 4 = ((4 : ℂ) * (c : ℂ) ^ 2) ^ 2 := by ring
    _ = (α : ℂ) ^ 2 := by rw [hc2C]
  have hright (p : ℝ × ℝ) :
      4 * higherOrderDressedPsi ε a₃ a₄ q A p *
          (Complex.normSq (higherOrderDressedPsi ε a₃ a₄ q A p) : ℂ) -
        ((16 * β / α ^ 2 : ℝ) : ℂ) * higherOrderDressedPsi ε a₃ a₄ q A p *
          (Complex.normSq (higherOrderDressedPsi ε a₃ a₄ q A p) : ℂ) ^ 2 =
        ((ε * c : ℝ) : ℂ) *
          (((α * ε ^ 2 : ℝ) : ℂ) * A (lorentzTheta q p, lorentzThetaBar q p) *
              (Complex.normSq (A (lorentzTheta q p, lorentzThetaBar q p)) : ℂ) -
            ((β * ε ^ 4 : ℝ) : ℂ) * A (lorentzTheta q p, lorentzThetaBar q p) *
              (Complex.normSq (A (lorentzTheta q p, lorentzThetaBar q p)) : ℂ) ^ 2) *
          Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by
    rw [hnorm]
    simp only [higherOrderDressedPsi]
    push_cast
    let Av := A (lorentzTheta q p, lorentzThetaBar q p)
    let Nv : ℂ := (Complex.normSq Av : ℂ)
    let E := Complex.exp (Complex.I * (lorentzTheta q p : ℂ))
    change 4 * ((ε : ℂ) * (c : ℂ) * Av * E) * (((ε : ℂ) ^ 2 * (c : ℂ) ^ 2) * Nv) -
        (16 * (β : ℂ) / (α : ℂ) ^ 2) * ((ε : ℂ) * (c : ℂ) * Av * E) *
          (((ε : ℂ) ^ 2 * (c : ℂ) ^ 2) * Nv) ^ 2 =
      (ε : ℂ) * (c : ℂ) * ((α : ℂ) * (ε : ℂ) ^ 2 * Av * Nv -
        (β : ℂ) * (ε : ℂ) ^ 4 * Av * Nv ^ 2) * E
    have ht1 : 4 * ((ε : ℂ) * (c : ℂ) * Av * E) * (((ε : ℂ) ^ 2 * (c : ℂ) ^ 2) * Nv) =
        (ε : ℂ) * (c : ℂ) * ((α : ℂ) * (ε : ℂ) ^ 2 * Av * Nv) * E := by
      calc 4 * ((ε : ℂ) * (c : ℂ) * Av * E) * (((ε : ℂ) ^ 2 * (c : ℂ) ^ 2) * Nv)
          = (ε : ℂ) * (c : ℂ) * (((4 : ℂ) * (c : ℂ) ^ 2) * (ε : ℂ) ^ 2 * Av * Nv) * E := by ring
        _ = (ε : ℂ) * (c : ℂ) * ((α : ℂ) * (ε : ℂ) ^ 2 * Av * Nv) * E := by rw [hc2C]
    have ht2 : (16 * (β : ℂ) / (α : ℂ) ^ 2) * ((ε : ℂ) * (c : ℂ) * Av * E) *
          (((ε : ℂ) ^ 2 * (c : ℂ) ^ 2) * Nv) ^ 2 =
        (ε : ℂ) * (c : ℂ) * ((β : ℂ) * (ε : ℂ) ^ 4 * Av * Nv ^ 2) * E := by
      have h16 : (16 : ℂ) * (β : ℂ) / (α : ℂ) ^ 2 * (c : ℂ) ^ 4 = (β : ℂ) := by
        calc (16 : ℂ) * (β : ℂ) / (α : ℂ) ^ 2 * (c : ℂ) ^ 4
            = (β : ℂ) * ((16 : ℂ) * (c : ℂ) ^ 4) / (α : ℂ) ^ 2 := by ring
          _ = (β : ℂ) * (α : ℂ) ^ 2 / (α : ℂ) ^ 2 := by rw [hc4C]
          _ = (β : ℂ) := by field_simp [hα_ne]
      calc (16 * (β : ℂ) / (α : ℂ) ^ 2) * ((ε : ℂ) * (c : ℂ) * Av * E) *
            (((ε : ℂ) ^ 2 * (c : ℂ) ^ 2) * Nv) ^ 2
          = (ε : ℂ) * (c : ℂ) *
              (((16 : ℂ) * (β : ℂ) / (α : ℂ) ^ 2 * (c : ℂ) ^ 4) * (ε : ℂ) ^ 4 * Av * Nv ^ 2) *
              E := by ring
        _ = (ε : ℂ) * (c : ℂ) * ((β : ℂ) * (ε : ℂ) ^ 4 * Av * Nv ^ 2) * E := by rw [h16]
    rw [ht1, ht2]
    ring
  have hsurj : Function.Surjective (fun p : ℝ × ℝ ↦ (lorentzTheta q p, lorentzThetaBar q p)) := by
    intro r
    refine ⟨(-q * r.1 + Real.sqrt (1 + q ^ 2) * r.2, -Real.sqrt (1 + q ^ 2) * r.1 + q * r.2), ?_⟩
    have hsq : Real.sqrt (1 + q ^ 2) ^ 2 = 1 + q ^ 2 := Real.sq_sqrt (by positivity)
    ext <;> simp [lorentzTheta_apply, lorentzThetaBar_apply] <;> ring_nf <;> rw [hsq] <;> ring
  constructor
  · intro hPsi r
    obtain ⟨p, hp⟩ := hsurj r
    dsimp only at hp
    have hp0 := hPsi p
    rw [hleft p, hright p, hp] at hp0
    exact mul_left_cancel₀ hfac (mul_right_cancel₀ (Complex.exp_ne_zero _) hp0)
  · intro hA_eq p
    rw [hleft p, hright p, hA_eq (lorentzTheta q p, lorentzThetaBar q p)]

end CubicQuinticRG

/-! ### 2. Exact Deformed $Q$-Ball Solution of the Cubic-Quintic PDE (Eqs. 1090–1095) -/

section DeformedQBall

/-- Exact stationary deformed $Q$-ball solution of
`(\partial^2 + 1)\Psi = 4\Psi|\Psi|^2 - \gamma\Psi|\Psi|^4` (Eqs. 1090–1095):
`\Psi^{Q\text{-ball}}(x, t) = \lambda e^{i\omega t} / \sqrt{\tilde{\omega}\cosh(2\lambda x) + 1}`
where `\omega = \sqrt{1 - \lambda^2}` and `\tilde{\omega} = \sqrt{1 - \gamma\lambda^2 / 3}`
(`\gamma = 16\beta/\alpha^2`). -/
def deformedQBall (γ lam : ℝ) (p : ℝ × ℝ) : ℂ :=
  let w := Real.sqrt (1 - lam ^ 2)
  let wtilde := Real.sqrt (1 - γ * lam ^ 2 / 3)
  ((lam / Real.sqrt (wtilde * Real.cosh (2 * lam * p.1) + 1) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (w * p.2 : ℂ))

private lemma deformedQBall_radial_deriv2 {γ lam : ℝ} (hγ : γ * lam ^ 2 < 3) (x : ℝ) :
    let wtilde := Real.sqrt (1 - γ * lam ^ 2 / 3)
    let f : ℝ → ℝ := fun y ↦ lam * (wtilde * Real.cosh (2 * lam * y) + 1) ^ (-1 / 2 : ℝ)
    ContDiff ℝ 2 f ∧
    deriv (deriv f) x =
      lam ^ 2 * f x - 4 * f x ^ 3 + γ * f x ^ 5 := by
  intro wtilde f
  have hwt_pos : 0 < wtilde := Real.sqrt_pos.mpr (by linarith)
  have hwt_sq : wtilde ^ 2 = 1 - γ * lam ^ 2 / 3 := Real.sq_sqrt (by linarith)
  let u : ℝ → ℝ := fun y ↦ wtilde * Real.cosh (2 * lam * y) + 1
  have hu_pos (y : ℝ) : 0 < u y := by
    have hch : 1 ≤ Real.cosh (2 * lam * y) := Real.one_le_cosh _
    dsimp [u]
    nlinarith
  have hu_cont : ContDiff ℝ 3 u :=
    (contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))).add
      contDiff_const
  have hf_cont : ContDiff ℝ 2 f := by
    have hr := hu_cont.rpow_const_of_ne (p := (-1 / 2 : ℝ)) (fun y ↦ (hu_pos y).ne')
    exact (contDiff_const.mul hr).of_le (by norm_num)
  have hu_d1 (y : ℝ) : HasDerivAt u (2 * lam * wtilde * Real.sinh (2 * lam * y)) y := by
    have h1 : HasDerivAt (fun s ↦ 2 * lam * s) (2 * lam) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * lam)
    have h2 := ((Real.hasDerivAt_cosh (2 * lam * y)).comp y h1).const_mul wtilde
    refine (h2.add_const 1).congr_deriv ?_
    ring
  have hu_d2 (y : ℝ) : HasDerivAt (fun s ↦ 2 * lam * wtilde * Real.sinh (2 * lam * s))
      (4 * lam ^ 2 * (u y - 1)) y := by
    have h1 : HasDerivAt (fun s ↦ 2 * lam * s) (2 * lam) y := by
      simpa using (hasDerivAt_id y).const_mul (2 * lam)
    have h2 := ((Real.hasDerivAt_sinh (2 * lam * y)).comp y h1).const_mul (2 * lam * wtilde)
    refine h2.congr_deriv ?_
    dsimp [u]; ring
  have hf_d1 (y : ℝ) : HasDerivAt f
      (lam * (-1 / 2 : ℝ) * (u y) ^ (-3 / 2 : ℝ) *
        (2 * lam * wtilde * Real.sinh (2 * lam * y))) y := by
    have h1 := ((hu_d1 y).rpow_const (p := (-1 / 2 : ℝ)) (Or.inl (hu_pos y).ne')).const_mul lam
    refine h1.congr_deriv ?_
    have hexp : (-1 / 2 : ℝ) - 1 = -3 / 2 := by norm_num
    rw [hexp]
    ring
  have hf_d2 : HasDerivAt (fun y ↦ lam * (-1 / 2 : ℝ) * (u y) ^ (-3 / 2 : ℝ) *
      (2 * lam * wtilde * Real.sinh (2 * lam * y)))
      (lam * (-1 / 2 : ℝ) * ((-3 / 2 : ℝ) * (u x) ^ (-5 / 2 : ℝ) *
          (2 * lam * wtilde * Real.sinh (2 * lam * x))) *
        (2 * lam * wtilde * Real.sinh (2 * lam * x)) +
      lam * (-1 / 2 : ℝ) * (u x) ^ (-3 / 2 : ℝ) * (4 * lam ^ 2 * (u x - 1))) x := by
    have h1 := ((hu_d1 x).rpow_const (p := (-3 / 2 : ℝ)) (Or.inl (hu_pos x).ne')).const_mul
      (lam * (-1 / 2 : ℝ))
    have h2 := hu_d2 x
    have h3 := h1.mul h2
    refine h3.congr_deriv ?_
    have hexp : (-3 / 2 : ℝ) - 1 = -5 / 2 := by norm_num
    rw [hexp]
    ring
  have hdd : deriv (deriv f) x =
      lam * (-1 / 2 : ℝ) * ((-3 / 2 : ℝ) * (u x) ^ (-5 / 2 : ℝ) *
          (2 * lam * wtilde * Real.sinh (2 * lam * x))) *
        (2 * lam * wtilde * Real.sinh (2 * lam * x)) +
      lam * (-1 / 2 : ℝ) * (u x) ^ (-3 / 2 : ℝ) * (4 * lam ^ 2 * (u x - 1)) := by
    have heq : deriv f = fun y ↦ lam * (-1 / 2 : ℝ) * (u y) ^ (-3 / 2 : ℝ) *
        (2 * lam * wtilde * Real.sinh (2 * lam * y)) := funext (fun y ↦ (hf_d1 y).deriv)
    rw [heq, hf_d2.deriv]
  refine ⟨hf_cont, ?_⟩
  rw [hdd]
  have hsinh2 : (2 * lam * wtilde * Real.sinh (2 * lam * x)) ^ 2 =
      4 * lam ^ 2 * ((u x - 1) ^ 2 - wtilde ^ 2) := by
    have hcs := Real.cosh_sq_sub_sinh_sq (2 * lam * x)
    dsimp [u]
    calc (2 * lam * wtilde * Real.sinh (2 * lam * x)) ^ 2
        = 4 * lam ^ 2 * wtilde ^ 2 * (Real.sinh (2 * lam * x) ^ 2) := by ring
      _ = 4 * lam ^ 2 * wtilde ^ 2 * (Real.cosh (2 * lam * x) ^ 2 - 1) := by
          linear_combination -4 * lam ^ 2 * wtilde ^ 2 * hcs
      _ = 4 * lam ^ 2 * ((wtilde * Real.cosh (2 * lam * x) + 1 - 1) ^ 2 - wtilde ^ 2) := by ring
  have hup := hu_pos x
  have hu_pow3 : (u x) ^ (-3 / 2 : ℝ) = (u x) * (u x) ^ (-5 / 2 : ℝ) := by
    calc (u x) ^ (-3 / 2 : ℝ) = (u x) ^ ((1 : ℝ) + (-5 / 2 : ℝ)) := by norm_num
    _ = (u x) ^ (1 : ℝ) * (u x) ^ (-5 / 2 : ℝ) := Real.rpow_add hup _ _
    _ = (u x) * (u x) ^ (-5 / 2 : ℝ) := by rw [Real.rpow_one]
  have hf3 : f x ^ 3 = lam ^ 3 * (u x) ^ (-3 / 2 : ℝ) := by
    dsimp [f]
    rw [mul_pow, ← Real.rpow_natCast ((u x) ^ (-1 / 2 : ℝ)) 3, ← Real.rpow_mul hup.le]
    norm_num
  have hf5 : f x ^ 5 = lam ^ 5 * (u x) ^ (-5 / 2 : ℝ) := by
    dsimp [f]
    rw [mul_pow, ← Real.rpow_natCast ((u x) ^ (-1 / 2 : ℝ)) 5, ← Real.rpow_mul hup.le]
    norm_num
  have hf1 : f x = lam * ((u x) ^ 2 * (u x) ^ (-5 / 2 : ℝ)) := by
    dsimp [f]
    congr 1
    calc (u x) ^ (-1 / 2 : ℝ) = (u x) ^ ((2 : ℝ) + (-5 / 2 : ℝ)) := by norm_num
    _ = (u x) ^ (2 : ℝ) * (u x) ^ (-5 / 2 : ℝ) := Real.rpow_add hup _ _
    _ = (u x) ^ 2 * (u x) ^ (-5 / 2 : ℝ) := by norm_cast
  rw [hf3, hf5]
  have hsq_rewrite : lam * (-1 / 2 : ℝ) * ((-3 / 2 : ℝ) * (u x) ^ (-5 / 2 : ℝ) *
      (2 * lam * wtilde * Real.sinh (2 * lam * x))) *
    (2 * lam * wtilde * Real.sinh (2 * lam * x)) =
      (3 / 4 : ℝ) * lam * (u x) ^ (-5 / 2 : ℝ) *
        (2 * lam * wtilde * Real.sinh (2 * lam * x)) ^ 2 := by ring
  rw [hsq_rewrite, hsinh2, hwt_sq, hu_pow3, hf1]
  ring

/-- Main deformed $Q$-ball PDE theorem (Eq. 1090 solves Eq. 1084): for all `|\lambda| \le 1`
with `\gamma\lambda^2 < 3`, `deformedQBall \gamma \lambda` solves
`(\partial^2 + 1)\Psi = 4\Psi|\Psi|^2 - \gamma\Psi|\Psi|^4` pointwise on `ℝ^2`. -/
theorem deformedQBall_solves_eq {γ lam : ℝ} (hlam : |lam| ≤ 1) (hγ : γ * lam ^ 2 < 3)
    (p : ℝ × ℝ) :
    kleinGordonOp (deformedQBall γ lam) p =
      4 * deformedQBall γ lam p * (Complex.normSq (deformedQBall γ lam p) : ℂ) -
        (γ : ℂ) * deformedQBall γ lam p *
          (Complex.normSq (deformedQBall γ lam p) : ℂ) ^ 2 := by
  let w := Real.sqrt (1 - lam ^ 2)
  let wtilde := Real.sqrt (1 - γ * lam ^ 2 / 3)
  let f : ℝ → ℝ := fun y ↦ lam * (wtilde * Real.cosh (2 * lam * y) + 1) ^ (-1 / 2 : ℝ)
  have hwt_pos : 0 < wtilde := Real.sqrt_pos.mpr (by linarith)
  have hu_pos (y : ℝ) : 0 < wtilde * Real.cosh (2 * lam * y) + 1 := by
    have hch : 1 ≤ Real.cosh (2 * lam * y) := Real.one_le_cosh _
    nlinarith
  have hf_eq_deformed : deformedQBall γ lam =
      fun q ↦ (f q.1 : ℂ) * Complex.exp (Complex.I * (w * q.2 : ℂ)) := by
    ext q
    have hrpow : (wtilde * Real.cosh (2 * lam * q.1) + 1) ^ (-1 / 2 : ℝ) =
        (Real.sqrt (wtilde * Real.cosh (2 * lam * q.1) + 1))⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -((1 / 2 : ℝ)) by norm_num,
        Real.rpow_neg (hu_pos q.1).le, ← Real.sqrt_eq_rpow]
    dsimp [deformedQBall, f, w, wtilde]
    dsimp [wtilde] at hrpow
    rw [hrpow, div_eq_mul_inv]
  obtain ⟨hf_cont, hdd⟩ := deformedQBall_radial_deriv2 hγ p.1
  have hω : 1 - w ^ 2 = lam ^ 2 := by
    have hnn : 0 ≤ 1 - lam ^ 2 := by
      have := (sq_le_one_iff_abs_le_one lam).mpr hlam; linarith
    dsimp [w]; rw [Real.sq_sqrt hnn]; ring
  have hkg := kleinGordonOp_real_mul_cexp_time hf_cont w p
  have hns : (Complex.normSq (deformedQBall γ lam p) : ℂ) = ((f p.1 ^ 2 : ℝ) : ℂ) := by
    rw [hf_eq_deformed, Complex.normSq_mul, Complex.normSq_ofReal]
    have hre : (Complex.I * (w * p.2 : ℂ)).re = 0 := by simp
    have hnorm1 : ‖Complex.exp (Complex.I * (w * p.2 : ℂ))‖ = 1 := by
      rw [Complex.norm_exp, hre, Real.exp_zero]
    have hce : Complex.normSq (Complex.exp (Complex.I * (w * p.2 : ℂ))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm1, one_pow]
    rw [hce, mul_one]; push_cast; ring
  rw [hns, hf_eq_deformed, hkg]
  have hsub : (1 - w ^ 2) * f p.1 - deriv (deriv f) p.1 = 4 * f p.1 ^ 3 - γ * f p.1 ^ 5 := by
    rw [hω, hdd]; ring
  rw [hsub]
  push_cast
  ring

end DeformedQBall

/-! ### 3. Sine-Gordon and Cubic Model Applications + Errata Counterexamples (Eqs. 1098–1121) -/

section SineGordonAndCubic

/-- Parameter values for the sine-Gordon potential (`a_3 = a_5 = 0, a_4 = 1/6, a_6 = -1/120`,
Eq. 1098): `\alpha = 1/2`, `\beta = 3/32`, `16\beta/\alpha^2 = 6`, `16\beta/(3\alpha^2) = 2`,
and `\kappa_{\mathrm{Eq.1080}} = \sqrt{2}/4`. -/
theorem sgHigherOrder_params :
    higherOrderAlpha 0 (1 / 6) = 1 / 2 ∧
    higherOrderBeta 0 (1 / 6) 0 (-1 / 120) = 3 / 32 ∧
    16 * higherOrderBeta 0 (1 / 6) 0 (-1 / 120) / higherOrderAlpha 0 (1 / 6) ^ 2 = 6 ∧
    16 * higherOrderBeta 0 (1 / 6) 0 (-1 / 120) / (3 * higherOrderAlpha 0 (1 / 6) ^ 2) = 2 ∧
    higherOrderQBallScale 0 (1 / 6) = Real.sqrt 2 / 4 := by
  refine ⟨by norm_num [higherOrderAlpha], by norm_num [higherOrderBeta],
    by norm_num [higherOrderAlpha, higherOrderBeta],
    by norm_num [higherOrderAlpha, higherOrderBeta], ?_⟩
  simp only [higherOrderQBallScale]
  rw [show (5 * (0 : ℝ) ^ 2 / 6 + 3 * (1 / 6 : ℝ) / 4) = 2 / 16 by norm_num,
    Real.sqrt_div (by norm_num), show Real.sqrt 16 = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- Counterexample to Eq. (1100): in `\Psi_{\mathrm{sG}}^{Q\text{-ball}}`, Eq. (1090) gives
`\frac{\lambda e^{i\omega t}}{\sqrt{\sqrt{1-2\lambda^2}\cosh(2\lambda x)+1}}` (`\cosh(2\lambda x)`
inside the square root), whereas Eq. (1100) writes `\cosh(2\lambda x)` outside the square root.
At `\lambda = 1/2, (x, t) = (1, 0)`, the two expressions differ. -/
theorem erratum_eq1100_sgQBall_counterexample :
    deformedQBall 6 (1 / 2) (1, 0) ≠
      (((1 / 2 : ℝ) / (Real.sqrt (1 + Real.sqrt (1 - 2 * (1 / 2 : ℝ) ^ 2)) *
        Real.cosh (2 * (1 / 2 : ℝ) * 1)) : ℝ) : ℂ) := by
  simp only [deformedQBall, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
  intro h
  have hr := Complex.ofReal_injective h
  have h1 : (6 : ℝ) * (1 / 2 : ℝ) ^ 2 / 3 = 2 * (1 / 2 : ℝ) ^ 2 := by ring
  rw [h1] at hr
  have hpos1 :
      0 < Real.sqrt (Real.sqrt (1 - 2 * (1 / 2 : ℝ) ^ 2) * Real.cosh (2 * (1 / 2) * 1) + 1) := by
    apply Real.sqrt_pos.mpr
    have hch : 1 ≤ Real.cosh (2 * (1 / 2 : ℝ) * 1) := Real.one_le_cosh _
    have hwt : 0 ≤ Real.sqrt (1 - 2 * (1 / 2 : ℝ) ^ 2) := Real.sqrt_nonneg _
    nlinarith
  have hpos2 : 0 < Real.sqrt (1 + Real.sqrt (1 - 2 * (1 / 2 : ℝ) ^ 2)) *
      Real.cosh (2 * (1 / 2 : ℝ) * 1) := by
    have h1p : 0 < Real.sqrt (1 + Real.sqrt (1 - 2 * (1 / 2 : ℝ) ^ 2)) := by
      apply Real.sqrt_pos.mpr
      have hwt : 0 ≤ Real.sqrt (1 - 2 * (1 / 2 : ℝ) ^ 2) := Real.sqrt_nonneg _
      linarith
    exact mul_pos h1p (Real.cosh_pos _)
  have hden_eq :
      Real.sqrt (Real.sqrt (1 - 2 * (1 / 2 : ℝ) ^ 2) * Real.cosh (2 * (1 / 2) * 1) + 1) =
        Real.sqrt (1 + Real.sqrt (1 - 2 * (1 / 2 : ℝ) ^ 2)) *
          Real.cosh (2 * (1 / 2 : ℝ) * 1) := by
    have hne1 :
        Real.sqrt (Real.sqrt (1 - 2 * (1 / 2 : ℝ) ^ 2) * Real.cosh (2 * (1 / 2) * 1) + 1) ≠ 0 :=
      hpos1.ne'
    have hne2 : Real.sqrt (1 + Real.sqrt (1 - 2 * (1 / 2 : ℝ) ^ 2)) *
        Real.cosh (2 * (1 / 2 : ℝ) * 1) ≠ 0 := hpos2.ne'
    field_simp [hne1, hne2] at hr
    linarith
  have hsq_eq := congrArg (fun z : ℝ ↦ z ^ 2) hden_eq
  rw [mul_pow, Real.sq_sqrt (by
      have hch : 1 ≤ Real.cosh (2 * (1 / 2 : ℝ) * 1) := Real.one_le_cosh _
      have hwt : 0 ≤ Real.sqrt (1 - 2 * (1 / 2 : ℝ) ^ 2) := Real.sqrt_nonneg _
      nlinarith),
    Real.sq_sqrt (by
      have hwt : 0 ≤ Real.sqrt (1 - 2 * (1 / 2 : ℝ) ^ 2) := Real.sqrt_nonneg _
      linarith)] at hsq_eq
  have hwt_val : Real.sqrt (1 - 2 * (1 / 2 : ℝ) ^ 2) = Real.sqrt (1 / 2) := by
    congr 1; norm_num
  rw [hwt_val] at hsq_eq
  have hch1 : Real.cosh (2 * (1 / 2 : ℝ) * 1) = Real.cosh 1 := by congr 1; ring
  rw [hch1] at hsq_eq
  have hch_gt1 : 1 < Real.cosh 1 := by
    have hcs := Real.cosh_sq_sub_sinh_sq 1
    have hsh : Real.sinh 1 ≠ 0 := Real.sinh_ne_zero.mpr one_ne_zero
    have hsh2 : 0 < Real.sinh 1 ^ 2 := sq_pos_of_ne_zero hsh
    have hcp : 0 < Real.cosh 1 := Real.cosh_pos 1
    nlinarith
  have hwt_pos : 0 < Real.sqrt (1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  have hch_lt_sq : Real.cosh 1 < Real.cosh 1 ^ 2 := by nlinarith
  have h1_lt_sq : 1 < Real.cosh 1 ^ 2 := by nlinarith
  have hlt : Real.sqrt (1 / 2) * Real.cosh 1 + 1 < (1 + Real.sqrt (1 / 2)) * Real.cosh 1 ^ 2 := by
    nlinarith
  linarith

/-- Exact stationary sine-Gordon breather solution (Eq. 1115):
`\phi_{\mathrm{breather}}(x, t) =`
`4 \arctan\bigl(\frac{\lambda\cos(\omega t)}{\sqrt{1-\lambda^2}\cosh(\lambda x)}\bigr)`
with `\omega = \sqrt{1 - \lambda^2}`. -/
def sgBreather (lam : ℝ) (p : ℝ × ℝ) : ℝ :=
  let w := Real.sqrt (1 - lam ^ 2)
  4 * Real.arctan (lam * Real.cos (w * p.2) / (w * Real.cosh (lam * p.1)))

@[simp] theorem sgBreather_apply (lam : ℝ) (p : ℝ × ℝ) :
    sgBreather lam p =
      4 * Real.arctan
        (lam * Real.cos (Real.sqrt (1 - lam ^ 2) * p.2) /
          (Real.sqrt (1 - lam ^ 2) * Real.cosh (lam * p.1))) := rfl

/-- Exact PDE verification of the sine-Gordon breather (Eq. 1115): for `0 \le \lambda < 1`,
`sgBreather lam` solves `(\partial^2 + 1)\phi = \phi - \sin\phi`
(`dAlembertian (sgBreather lam) p + Real.sin (sgBreather lam p) = 0`) everywhere on `ℝ^2`. -/
theorem sgBreather_solves_sineGordon {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam < 1) (p : ℝ × ℝ) :
    dAlembertian (sgBreather lam) p + Real.sin (sgBreather lam p) = 0 := by
  let w := Real.sqrt (1 - lam ^ 2)
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (by nlinarith)
  have hw2 : w ^ 2 = 1 - lam ^ 2 := Real.sq_sqrt (by nlinarith)
  let u : ℝ × ℝ → ℝ := fun q ↦ lam * Real.cos (w * q.2) / (w * Real.cosh (lam * q.1))
  have hsin4 (y : ℝ) : Real.sin (4 * Real.arctan y) =
      4 * y * (1 - y ^ 2) / (1 + y ^ 2) ^ 2 := by
    have h2 : 4 * Real.arctan y = 2 * (2 * Real.arctan y) := by ring
    rw [h2, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul,
      Real.sin_arctan, Real.cos_arctan]
    have hden : Real.sqrt (1 + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hsq : Real.sqrt (1 + y ^ 2) ^ 2 = 1 + y ^ 2 := Real.sq_sqrt (by positivity)
    have hsq4 : Real.sqrt (1 + y ^ 2) ^ 4 = (1 + y ^ 2) ^ 2 := by
      calc Real.sqrt (1 + y ^ 2) ^ 4 = (Real.sqrt (1 + y ^ 2) ^ 2) ^ 2 := by ring
      _ = (1 + y ^ 2) ^ 2 := by rw [hsq]
    field_simp [hden]
    rw [hsq4, hsq]
    ring
  have hux_fun (q : ℝ × ℝ) : partialX u q =
      -(lam * Real.tanh (lam * q.1)) * u q := by
    simp only [partialX_apply, partialFst_def]
    have hd := (hasDerivAt_inv_cosh_mul lam q.1).const_mul (lam * Real.cos (w * q.2) / w)
    have heq : (fun x ↦ u (x, q.2)) =
        fun x ↦ (lam * Real.cos (w * q.2) / w) * (Real.cosh (lam * x))⁻¹ := by
      ext x; simp only [u]; ring
    rw [heq, hd.deriv]
    dsimp [u]; ring
  have hut_fun (q : ℝ × ℝ) : partialT u q =
      -(lam * Real.sin (w * q.2) / Real.cosh (lam * q.1)) := by
    simp only [partialT_apply, partialSnd_def]
    have harg : HasDerivAt (fun t : ℝ ↦ w * t) w q.2 := by
      simpa using (hasDerivAt_id q.2).const_mul w
    have hcos : HasDerivAt (fun t : ℝ ↦ (lam / (w * Real.cosh (lam * q.1))) * Real.cos (w * t))
        ((lam / (w * Real.cosh (lam * q.1))) * (-Real.sin (w * q.2) * w)) q.2 :=
      ((Real.hasDerivAt_cos (w * q.2)).comp q.2 harg).const_mul (lam / (w * Real.cosh (lam * q.1)))
    have heq : (fun t ↦ u (q.1, t)) =
        fun t ↦ (lam / (w * Real.cosh (lam * q.1))) * Real.cos (w * t) := by
      ext t; simp only [u]; ring
    rw [heq, hcos.deriv]
    field_simp [hw_pos.ne', (Real.cosh_pos (lam * q.1)).ne']
  have huxx : partialX (partialX u) p =
      (lam ^ 2 - 2 * lam ^ 2 * (Real.cosh (lam * p.1))⁻¹ ^ 2) * u p := by
    rw [show partialX u = fun q ↦ -(lam * Real.tanh (lam * q.1)) * u q from funext hux_fun]
    simp only [partialX_apply, partialFst_def]
    have ht_d : HasDerivAt (fun x ↦ -(lam * Real.tanh (lam * x)))
        (-(lam ^ 2 * (Real.cosh (lam * p.1))⁻¹ ^ 2)) p.1 := by
      have harg : HasDerivAt (fun x : ℝ ↦ lam * x) lam p.1 := by
        simpa using (hasDerivAt_id p.1).const_mul lam
      have ht := ((Real.hasDerivAt_tanh (lam * p.1)).comp p.1 harg).const_mul lam |>.neg
      refine ht.congr_deriv ?_
      ring
    have hu_d : HasDerivAt (fun x ↦ u (x, p.2)) (partialX u p) p.1 := by
      have hu1 : Differentiable ℝ u := by
        have hch : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ w * Real.cosh (lam * q.1)) :=
          contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_fst))
        have hnum : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ lam * Real.cos (w * q.2)) :=
          contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd))
        exact (hnum.div hch (fun q ↦ mul_ne_zero hw_pos.ne' (Real.cosh_pos _).ne')).differentiable
          (by norm_num)
      exact (diffAt_fst'' hu1 p.1 p.2).hasDerivAt
    have hmul_d := ht_d.mul hu_d
    rw [show deriv (fun x ↦ -(lam * Real.tanh (lam * x)) * u (x, p.2)) p.1 =
        -(lam ^ 2 * (Real.cosh (lam * p.1))⁻¹ ^ 2) * u (p.1, p.2) +
          -(lam * Real.tanh (lam * p.1)) * partialX u p from hmul_d.deriv, hux_fun p]
    have hth : Real.tanh (lam * p.1) ^ 2 = 1 - (Real.cosh (lam * p.1))⁻¹ ^ 2 := by
      have hcosh : Real.cosh (lam * p.1) ≠ 0 := (Real.cosh_pos _).ne'
      rw [Real.tanh_eq_sinh_div_cosh]
      have hcs := Real.cosh_sq_sub_sinh_sq (lam * p.1)
      field_simp [hcosh]; linarith
    calc -(lam ^ 2 * (Real.cosh (lam * p.1))⁻¹ ^ 2) * u p +
          -(lam * Real.tanh (lam * p.1)) * (-(lam * Real.tanh (lam * p.1)) * u p)
        = (lam ^ 2 * Real.tanh (lam * p.1) ^ 2 -
            lam ^ 2 * (Real.cosh (lam * p.1))⁻¹ ^ 2) * u p := by ring
      _ = (lam ^ 2 * (1 - (Real.cosh (lam * p.1))⁻¹ ^ 2) -
            lam ^ 2 * (Real.cosh (lam * p.1))⁻¹ ^ 2) * u p := by rw [hth]
      _ = (lam ^ 2 - 2 * lam ^ 2 * (Real.cosh (lam * p.1))⁻¹ ^ 2) * u p := by ring
  have hutt : partialT (partialT u) p = -w ^ 2 * u p := by
    rw [show partialT u = fun q ↦ -(lam * Real.sin (w * q.2) / Real.cosh (lam * q.1)) from
      funext hut_fun]
    simp only [partialT_apply, partialSnd_def]
    have harg : HasDerivAt (fun t : ℝ ↦ w * t) w p.2 := by
      simpa using (hasDerivAt_id p.2).const_mul w
    have hsin : HasDerivAt (fun t : ℝ ↦ -(lam / Real.cosh (lam * p.1)) * Real.sin (w * t))
        (-(lam / Real.cosh (lam * p.1)) * (Real.cos (w * p.2) * w)) p.2 :=
      ((Real.hasDerivAt_sin (w * p.2)).comp p.2 harg).const_mul (-(lam / Real.cosh (lam * p.1)))
    have heq : (fun t ↦ -(lam * Real.sin (w * t) / Real.cosh (lam * p.1))) =
        fun t ↦ -(lam / Real.cosh (lam * p.1)) * Real.sin (w * t) := by
      ext t; ring
    rw [heq, hsin.deriv]
    dsimp [u]
    field_simp [hw_pos.ne', (Real.cosh_pos (lam * p.1)).ne']
  have hu1 : ContDiff ℝ 2 u := by
    have hch : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ w * Real.cosh (lam * q.1)) :=
      contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_fst))
    have hnum : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ lam * Real.cos (w * q.2)) :=
      contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_snd))
    exact hnum.div hch (fun q ↦ mul_ne_zero hw_pos.ne' (Real.cosh_pos _).ne')
  have hatan_x (q : ℝ × ℝ) : partialX (sgBreather lam) q =
      4 * partialX u q / (1 + u q ^ 2) := by
    simp only [partialX_apply, partialFst_def]
    have hux : HasDerivAt (fun x ↦ u (x, q.2)) (partialX u q) q.1 :=
      (diffAt_fst'' (hu1.differentiable (by norm_num)) q.1 q.2).hasDerivAt
    have hd : HasDerivAt (fun x ↦ 4 * Real.arctan (u (x, q.2)))
        (4 * (1 / (1 + u q ^ 2) * partialX u q)) q.1 :=
      (hux.arctan).const_mul 4
    have heq : (fun x ↦ sgBreather lam (x, q.2)) = fun x ↦ 4 * Real.arctan (u (x, q.2)) := by
      ext x; simp [sgBreather, u, w]
    rw [heq, hd.deriv]
    simp only [partialX_apply, partialFst_def]
    ring
  have hatan_t (q : ℝ × ℝ) : partialT (sgBreather lam) q =
      4 * partialT u q / (1 + u q ^ 2) := by
    simp only [partialT_apply, partialSnd_def]
    have hut : HasDerivAt (fun t ↦ u (q.1, t)) (partialT u q) q.2 :=
      (diffAt_snd'' (hu1.differentiable (by norm_num)) q.1 q.2).hasDerivAt
    have hd : HasDerivAt (fun t ↦ 4 * Real.arctan (u (q.1, t)))
        (4 * (1 / (1 + u q ^ 2) * partialT u q)) q.2 :=
      (hut.arctan).const_mul 4
    have heq : (fun t ↦ sgBreather lam (q.1, t)) = fun t ↦ 4 * Real.arctan (u (q.1, t)) := by
      ext t; simp [sgBreather, u, w]
    rw [heq, hd.deriv]
    simp only [partialT_apply, partialSnd_def]
    ring
  have hatan_xx : partialX (partialX (sgBreather lam)) p =
      4 * (partialX (partialX u) p * (1 + u p ^ 2) - 2 * u p * partialX u p ^ 2) /
        (1 + u p ^ 2) ^ 2 := by
    rw [show partialX (sgBreather lam) = fun q ↦ 4 * partialX u q / (1 + u q ^ 2) from
      funext hatan_x]
    have huxx_d : HasDerivAt (fun x ↦ partialX u (x, p.2)) (partialX (partialX u) p) p.1 :=
      (diffAt_fst'' ((contDiff_partialX (n := 1) hu1).differentiable (by norm_num))
        p.1 p.2).hasDerivAt
    have hux_d : HasDerivAt (fun x ↦ u (x, p.2)) (partialX u p) p.1 :=
      (diffAt_fst'' (hu1.differentiable (by norm_num)) p.1 p.2).hasDerivAt
    have hden_d : HasDerivAt (fun x ↦ 1 + u (x, p.2) ^ 2) (2 * u p * partialX u p) p.1 := by
      refine ((hux_d.pow 2).const_add 1).congr_deriv ?_
      change (2 : ℝ) * u p ^ (2 - 1) * partialX u p = 2 * u p * partialX u p
      ring
    have hden_ne : 1 + u p ^ 2 ≠ 0 := by positivity
    have hdiv := (huxx_d.const_mul 4).div hden_d hden_ne
    have hderiv : deriv (fun x ↦ 4 * partialX u (x, p.2) / (1 + u (x, p.2) ^ 2)) p.1 =
        (4 * partialX (partialX u) p * (1 + u p ^ 2) -
          4 * partialX u p * (2 * u p * partialX u p)) / (1 + u p ^ 2) ^ 2 := hdiv.deriv
    change deriv (fun x ↦ 4 * partialX u (x, p.2) / (1 + u (x, p.2) ^ 2)) p.1 = _
    rw [hderiv]
    congr 1
    ring
  have hatan_tt : partialT (partialT (sgBreather lam)) p =
      4 * (partialT (partialT u) p * (1 + u p ^ 2) - 2 * u p * partialT u p ^ 2) /
        (1 + u p ^ 2) ^ 2 := by
    rw [show partialT (sgBreather lam) = fun q ↦ 4 * partialT u q / (1 + u q ^ 2) from
      funext hatan_t]
    have hutt_d : HasDerivAt (fun t ↦ partialT u (p.1, t)) (partialT (partialT u) p) p.2 :=
      (diffAt_snd'' ((contDiff_partialT (n := 1) hu1).differentiable (by norm_num))
        p.1 p.2).hasDerivAt
    have hut_d : HasDerivAt (fun t ↦ u (p.1, t)) (partialT u p) p.2 :=
      (diffAt_snd'' (hu1.differentiable (by norm_num)) p.1 p.2).hasDerivAt
    have hden_d : HasDerivAt (fun t ↦ 1 + u (p.1, t) ^ 2) (2 * u p * partialT u p) p.2 := by
      refine ((hut_d.pow 2).const_add 1).congr_deriv ?_
      change (2 : ℝ) * u p ^ (2 - 1) * partialT u p = 2 * u p * partialT u p
      ring
    have hden_ne : 1 + u p ^ 2 ≠ 0 := by positivity
    have hdiv := (hutt_d.const_mul 4).div hden_d hden_ne
    have hderiv : deriv (fun t ↦ 4 * partialT u (p.1, t) / (1 + u (p.1, t) ^ 2)) p.2 =
        (4 * partialT (partialT u) p * (1 + u p ^ 2) -
          4 * partialT u p * (2 * u p * partialT u p)) / (1 + u p ^ 2) ^ 2 := hdiv.deriv
    change deriv (fun t ↦ 4 * partialT u (p.1, t) / (1 + u (p.1, t) ^ 2)) p.2 = _
    rw [hderiv]
    congr 1
    ring
  have hden_ne : (1 + u p ^ 2) ^ 2 ≠ 0 := by positivity
  have hsg_p : sgBreather lam p = 4 * Real.arctan (u p) := by simp [sgBreather, u, w]
  rw [dAlembertian_apply, hatan_tt, hatan_xx, hsg_p, hsin4 (u p)]
  field_simp [hden_ne]
  rw [hutt, huxx, hut_fun p, hux_fun p]
  have hth : Real.tanh (lam * p.1) ^ 2 = 1 - (Real.cosh (lam * p.1))⁻¹ ^ 2 := by
    have hcosh : Real.cosh (lam * p.1) ≠ 0 := (Real.cosh_pos _).ne'
    rw [Real.tanh_eq_sinh_div_cosh]
    have hcs := Real.cosh_sq_sub_sinh_sq (lam * p.1)
    field_simp [hcosh]; linarith
  have hcs_t : Real.sin (w * p.2) ^ 2 = 1 - Real.cos (w * p.2) ^ 2 := Real.sin_sq _
  have hu_def : u p = lam * Real.cos (w * p.2) / (w * Real.cosh (lam * p.1)) := rfl
  have hcosh_ne : Real.cosh (lam * p.1) ≠ 0 := (Real.cosh_pos _).ne'
  have hgrad_id : (-(lam * Real.sin (w * p.2) / Real.cosh (lam * p.1))) ^ 2 -
      (-(lam * Real.tanh (lam * p.1)) * u p) ^ 2 =
      lam ^ 2 * (Real.cosh (lam * p.1))⁻¹ ^ 2 * (1 + u p ^ 2) - u p ^ 2 := by
    calc (-(lam * Real.sin (w * p.2) / Real.cosh (lam * p.1))) ^ 2 -
          (-(lam * Real.tanh (lam * p.1)) * u p) ^ 2
        = lam ^ 2 * Real.sin (w * p.2) ^ 2 * (Real.cosh (lam * p.1))⁻¹ ^ 2 -
            lam ^ 2 * Real.tanh (lam * p.1) ^ 2 * u p ^ 2 := by ring
      _ = lam ^ 2 * (1 - Real.cos (w * p.2) ^ 2) * (Real.cosh (lam * p.1))⁻¹ ^ 2 -
            lam ^ 2 * (1 - (Real.cosh (lam * p.1))⁻¹ ^ 2) * u p ^ 2 := by rw [hcs_t, hth]
      _ = lam ^ 2 * (Real.cosh (lam * p.1))⁻¹ ^ 2 * (1 + u p ^ 2) -
            (lam ^ 2 * Real.cos (w * p.2) ^ 2 * (Real.cosh (lam * p.1))⁻¹ ^ 2 +
              lam ^ 2 * u p ^ 2) := by ring
      _ = lam ^ 2 * (Real.cosh (lam * p.1))⁻¹ ^ 2 * (1 + u p ^ 2) -
            (w ^ 2 * u p ^ 2 + lam ^ 2 * u p ^ 2) := by
          congr 1; congr 1
          rw [hu_def]
          field_simp [hw_pos.ne', hcosh_ne]
      _ = lam ^ 2 * (Real.cosh (lam * p.1))⁻¹ ^ 2 * (1 + u p ^ 2) - u p ^ 2 := by
          linear_combination -u p ^ 2 * hw2
  linear_combination -8 * u p * hgrad_id - 4 * u p * (1 + u p ^ 2) * hw2

/-- Repaired closed form of the cubic-model deformed $Q$-ball (Eq. 1121 with corrected numerator
`\sqrt{15}\,\lambda`): for `a_3 = 1, a_4 = a_5 = a_6 = 0` (`\gamma = 16\beta/\alpha^2 = 2/25`),
multiplying numerator and denominator of `deformedQBall (2 / 25) \lambda (x, t)` by `\sqrt{15}`
yields `\frac{\sqrt{15}\,\lambda\,e^{i\omega t}}{\sqrt{15 + \sqrt{225 - 6\lambda^2}`
`\cosh(2\lambda x)}}`. -/
theorem cubicQBall_closed_form (lam : ℝ) (p : ℝ × ℝ) :
    deformedQBall (2 / 25) lam p =
      (((Real.sqrt 15 * lam /
          Real.sqrt (15 + Real.sqrt (225 - 6 * lam ^ 2) *
            Real.cosh (2 * lam * p.1))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.sqrt (1 - lam ^ 2) * p.2 : ℂ)) := by
  let c : ℝ := Real.cosh (2 * lam * p.1)
  let d : ℝ := Real.sqrt (1 - (2 / 25 : ℝ) * lam ^ 2 / 3) * c + 1
  have hs15_pos : 0 < Real.sqrt 15 := Real.sqrt_pos.mpr (by norm_num)
  have h15_eq : Real.sqrt 225 = (15 : ℝ) := by
    rw [show (225 : ℝ) = 15 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrad :
      15 * Real.sqrt (1 - (2 / 25 : ℝ) * lam ^ 2 / 3) = Real.sqrt (225 - 6 * lam ^ 2) := by
    by_cases h : 0 ≤ 1 - (2 / 25 : ℝ) * lam ^ 2 / 3
    · rw [← h15_eq, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 225)]
      congr 1
      ring
    · have hlt : 1 - (2 / 25 : ℝ) * lam ^ 2 / 3 < 0 := lt_of_not_ge h
      have hlt2 : 225 - 6 * lam ^ 2 ≤ 0 := by linarith
      rw [Real.sqrt_eq_zero_of_nonpos hlt.le, Real.sqrt_eq_zero_of_nonpos hlt2, mul_zero]
  have hd15 : 15 * d = 15 + Real.sqrt (225 - 6 * lam ^ 2) * c := by
    dsimp [d]
    linear_combination c * hrad
  have hden_eq :
      Real.sqrt 15 * Real.sqrt d = Real.sqrt (15 + Real.sqrt (225 - 6 * lam ^ 2) * c) := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 15) d, hd15]
  have hquot :
      lam / Real.sqrt d =
        Real.sqrt 15 * lam / Real.sqrt (15 + Real.sqrt (225 - 6 * lam ^ 2) * c) := by
    rw [← hden_eq, mul_div_mul_left lam (Real.sqrt d) hs15_pos.ne']
  dsimp [deformedQBall]
  change ((lam / Real.sqrt d : ℝ) : ℂ) * _ = _
  rw [hquot]

/-- Parameter values and counterexample to Eq. (1121) for the cubic potential
(`a_3 = 1, a_4 = a_5 = a_6 = 0`): `\alpha = 10/3`, `\beta = 1/18`, `16\beta/\alpha^2 = 2/25`.
Since `|1| \le 1` and `(2/25) \cdot 1^2 < 3`, `deformedQBall (2/25) 1` solves the deformed $Q$-ball
PDE by `deformedQBall_solves_eq`. By `cubicQBall_closed_form`, the numerator over
`\sqrt{15 + \sqrt{225 - 6\lambda^2}\cosh(2\lambda x)}` is `\sqrt{15}\,\lambda`, whereas Eq. (1121)
prints `3\sqrt{2}\,\lambda`; at `\lambda = 1, (x, t) = (0, 0)`, the two fields differ. -/
theorem erratum_eq1121_cubicQBall_counterexample :
    higherOrderAlpha 1 0 = 10 / 3 ∧
    higherOrderBeta 1 0 0 0 = 1 / 18 ∧
    16 * higherOrderBeta 1 0 0 0 / higherOrderAlpha 1 0 ^ 2 = 2 / 25 ∧
    deformedQBall (2 / 25) 1 (0, 0) ≠
      (((3 * Real.sqrt 2 * 1 /
          Real.sqrt (15 + Real.sqrt (225 - 6 * (1 : ℝ) ^ 2) *
            Real.cosh (2 * 1 * 0))) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.sqrt (1 - (1 : ℝ) ^ 2) * 0 : ℂ)) := by
  refine ⟨by norm_num [higherOrderAlpha], by norm_num [higherOrderBeta],
    by norm_num [higherOrderAlpha, higherOrderBeta], ?_⟩
  rw [cubicQBall_closed_form 1 (0, 0)]
  intro h
  simp only [mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one] at h
  have h1 := Complex.ofReal_injective h
  have hden_pos :
      0 < Real.sqrt (15 + Real.sqrt (225 - 6 * (1 : ℝ) ^ 2) * Real.cosh (2 * 1 * 0)) := by
    apply Real.sqrt_pos.mpr
    have hnn : 0 ≤ Real.sqrt (225 - 6 * (1 : ℝ) ^ 2) * Real.cosh (2 * 1 * 0) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.cosh_pos _).le
    linarith
  have hne := hden_pos.ne'
  have hnum : Real.sqrt 15 = 3 * Real.sqrt 2 := by
    field_simp [hne] at h1
    linarith
  have hsq := congrArg (fun z : ℝ ↦ z ^ 2) hnum
  rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end SineGordonAndCubic

end Papers.arxiv_2502_09136

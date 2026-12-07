module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Dorodnitsyn, Roman Kozlov, Sergey
   Meleshko, "Symmetry Approach to Integration of Ordinary Differential Equations with Retarded
   Argument", arXiv:2510.25391 (v3), https://arxiv.org/abs/2510.25391, DOI:
   https://doi.org/10.46298/ocnmp.16819. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25391.LagrangianVariational
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Noether's Operator Identity, Noether-Type Theorems, and Integral Stationarity

Formalizes Subsection 5.4 and the Subsection 5.2 integral stationarity characterizations of
Dorodnitsyn, Kozlov, and Meleshko (`arXiv:2510.25391v3`), under standard Lean axioms.

## Main declarations & source correspondence

* Subsection 5.4 Noether currents: `uncurry8`,
  `lagNoetherCurrent`, `lagNoetherCurrent_eq_sub`, `lagNoetherDiffTerm`,
  `lagNoetherDiffTerm_add_delay`, `lagNoetherCurrentJet`, `evalFirstOrderJet_lagNoetherCurrentJet`,
  `lagNoetherDiffTermJet`, `evalSecondOrderLagJet_lagNoetherDiffTermJet`.
* Lemma 5.4 (`\label{lem_D3_L}`, where Eq. `(5.17)` writes $C^I, C^J$ as an
  index slip for $C, P$ defined in Eqs. `(5.18)`–`(5.19)`): `hasDerivAt_evalLag`,
  `differentiableAt_lagNoetherCurrent`, `lagrangian_noether_identity`,
  `lagrangian_noether_identity_shiftDiffOp`, `lagrangian_noether_identity_of_contDiff`.
* Theorem 5.5 & Corollaries 5.6–5.8:
  `lagrangian_noether_theorem`, `IsDivergenceInvariantDelayLagrangian`,
  `lagrangian_noether_divergence`, `lagrangian_noether_divergence_jet`,
  `lagNoetherDifferentialIntegralJet`, `lagrangian_differential_first_integral_of_noether`,
  `deriv_evalFirstOrderJet_lagNoetherDifferentialIntegralJet_eq_zero`,
  `evalTotalDerivFirstOrderJet_lagNoetherDifferentialIntegralJet_eq_zero`,
  `lagNoetherDifferenceIntegralJet`, `lagrangian_difference_first_integral_of_noether`,
  `periodic_lagNoetherDiffTerm_sub_of_noether`,
  `shiftDiffOp_evalSecondOrderLagJet_lagNoetherDifferenceIntegralJet_eq_zero`.
* Subsection 5.2 stationarity: `delay_variational_integral_identity`,
  `elsgoltsOperator_eq_zero_on_iff_integral_mul_eq_zero`,
  `elsgoltsOperator_eq_zero_on_iff_vertical_variation`,
  `lagrangianHorizontalVar_eq_zero_on_iff_integral_mul_eq_zero`,
  `lagrangianHorizontalVar_eq_zero_on_iff_horizontal_variation`,
  `lagrangianLocalExtremal_eq_zero_on_iff_orbit_variation`.
-/

public section

open scoped ContDiff Topology

namespace Papers.arxiv_2510_25391

/-- Uncurrying adapter turning an eight-argument real function into a function on `Fin 8 → ℝ`. -/
@[expose] def uncurry8 (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x : Fin 8 → ℝ) : ℝ :=
  f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
theorem uncurry8_def (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    uncurry8 f = fun x ↦ f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) := by rfl
@[simp, grind =] theorem uncurry8_apply (f : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (x : Fin 8 → ℝ) :
    uncurry8 f x = f (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7) := by rfl

/-! ### Subsection 5.4: Noether Currents $C$ and $P$ at Trajectory and Jet Levels -/

/-- Noether continuous current $C = \xi L + (\eta - \dot{u}\xi)(\partial_{\dot{u}} L +
\partial_{\dot{u}} L^+)$ along $u$ (Eq. `(5.17a)`). -/
noncomputable def lagNoetherCurrent (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  lagXi ξ u t * evalLag τ L u t + (lagEta η u t - deriv u t * lagXi ξ u t) *
    (evalLag τ (lagPartialDu L) u t + evalLag τ (lagPartialDuMinus L) u (t + τ))
theorem lagNoetherCurrent_def (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagNoetherCurrent τ L ξ η u t = lagXi ξ u t * evalLag τ L u t + (lagEta η u t -
      deriv u t * lagXi ξ u t) * (evalLag τ (lagPartialDu L) u t +
        evalLag τ (lagPartialDuMinus L) u (t + τ)) := by rfl

/-- Decomposition $C = \eta(\partial_{\dot{u}} L + \partial_{\dot{u}} L^+) -
\xi(\dot{u}(\partial_{\dot{u}} L + \partial_{\dot{u}} L^+) - L)$. -/
theorem lagNoetherCurrent_eq_sub (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagNoetherCurrent τ L ξ η u t =
      lagEta η u t * (evalLag τ (lagPartialDu L) u t + evalLag τ (lagPartialDuMinus L) u (t + τ)) -
      lagXi ξ u t * (deriv u t * (evalLag τ (lagPartialDu L) u t +
        evalLag τ (lagPartialDuMinus L) u (t + τ)) - evalLag τ L u t) := by
  rw [lagNoetherCurrent_def]; ring

/-- Noether difference term $P = \xi^-\,\partial_{t^-} L + \eta^-\,\partial_{u^-} L +
\zeta_1^-\,\partial_{\dot{u}^-} L$ along $u$ (Eq. `(5.17b)`). -/
noncomputable def lagNoetherDiffTerm (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  lagXi ξ u (t - τ) * evalLag τ (lagPartialTMinus L) u t +
    lagEta η u (t - τ) * evalLag τ (lagPartialUMinus L) u t +
    lagZeta1 ξ η u (t - τ) * evalLag τ (lagPartialDuMinus L) u t
theorem lagNoetherDiffTerm_def (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagNoetherDiffTerm τ L ξ η u t = lagXi ξ u (t - τ) * evalLag τ (lagPartialTMinus L) u t +
      lagEta η u (t - τ) * evalLag τ (lagPartialUMinus L) u t +
      lagZeta1 ξ η u (t - τ) * evalLag τ (lagPartialDuMinus L) u t := by rfl

/-- Forward-shifted evaluation $(S_+ P)(t) = P(t + \tau)$ of `lagNoetherDiffTerm`. -/
@[simp, grind =] theorem lagNoetherDiffTerm_add_delay (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagNoetherDiffTerm τ L ξ η u (t + τ) = lagXi ξ u t * evalLag τ (lagPartialTMinus L) u (t + τ) +
      lagEta η u t * evalLag τ (lagPartialUMinus L) u (t + τ) +
      lagZeta1 ξ η u t * evalLag τ (lagPartialDuMinus L) u (t + τ) := by
  rw [lagNoetherDiffTerm_def]; simp only [add_sub_cancel_right]

/-- Nine-argument first-order three-point jet lift of the Noether continuous current $C$. -/
noncomputable def lagNoetherCurrentJet (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (ξ η : ℝ → ℝ → ℝ) :
    ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun tp t tm up u um dup du dum ↦ ξ t u * L t tm u um du dum +
    (η t u - du * ξ t u) * (lagPartialDu L t tm u um du dum + lagPartialDuMinus L tp t up u dup du)
theorem lagNoetherCurrentJet_def (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (ξ η : ℝ → ℝ → ℝ) :
    lagNoetherCurrentJet L ξ η = fun tp t tm up u um dup du dum ↦ ξ t u * L t tm u um du dum +
      (η t u - du * ξ t u) *
        (lagPartialDu L t tm u um du dum + lagPartialDuMinus L tp t up u dup du) := by rfl
@[simp, grind =] theorem lagNoetherCurrentJet_apply (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (tp t tm up u um dup du dum : ℝ) :
    lagNoetherCurrentJet L ξ η tp t tm up u um dup du dum = ξ t u * L t tm u um du dum +
      (η t u - du * ξ t u) *
        (lagPartialDu L t tm u um du dum + lagPartialDuMinus L tp t up u dup du) := by rfl

/-- Evaluating `lagNoetherCurrentJet` along $u$ gives `lagNoetherCurrent`. -/
@[grind =] theorem evalFirstOrderJet_lagNoetherCurrentJet (τ : ℝ)
    (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    evalFirstOrderJet τ u (lagNoetherCurrentJet L ξ η) t = lagNoetherCurrent τ L ξ η u t := by
  rw [evalFirstOrderJet_def, lagNoetherCurrentJet_apply, lagNoetherCurrent_def, lagXi_apply,
    lagEta_apply, evalLag_add_delay, evalLag_def, evalLag_def]

/-- Eight-argument second-order lag jet lift of the Noether difference term $P$. -/
noncomputable def lagNoetherDiffTermJet (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (ξ η : ℝ → ℝ → ℝ) :
    ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun t tm u um du dum _ _ ↦ ξ tm um * lagPartialTMinus L t tm u um du dum +
    η tm um * lagPartialUMinus L t tm u um du dum +
    prolongationZeta1 ξ η tm um dum * lagPartialDuMinus L t tm u um du dum
theorem lagNoetherDiffTermJet_def (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (ξ η : ℝ → ℝ → ℝ) :
    lagNoetherDiffTermJet L ξ η = fun t tm u um du dum _ _ ↦
      ξ tm um * lagPartialTMinus L t tm u um du dum + η tm um * lagPartialUMinus L t tm u um du dum
        + prolongationZeta1 ξ η tm um dum * lagPartialDuMinus L t tm u um du dum := by rfl
@[simp, grind =] theorem lagNoetherDiffTermJet_apply (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (t tm u um du dum ddu ddum : ℝ) :
    lagNoetherDiffTermJet L ξ η t tm u um du dum ddu ddum =
      ξ tm um * lagPartialTMinus L t tm u um du dum + η tm um * lagPartialUMinus L t tm u um du dum
        + prolongationZeta1 ξ η tm um dum * lagPartialDuMinus L t tm u um du dum := by rfl

/-- Evaluating `lagNoetherDiffTermJet` along $u$ agrees with `lagNoetherDiffTerm` when $\xi, \eta$
and $u$ are differentiable at $t - \tau$. -/
theorem evalSecondOrderLagJet_lagNoetherDiffTermJet (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) (hξ : DifferentiableAt ℝ (uncurry2 ξ) ![t - τ, u (t - τ)])
    (hη : DifferentiableAt ℝ (uncurry2 η) ![t - τ, u (t - τ)])
    (hum : DifferentiableAt ℝ u (t - τ)) :
    evalSecondOrderLagJet τ u (lagNoetherDiffTermJet L ξ η) t = lagNoetherDiffTerm τ L ξ η u t := by
  rw [evalSecondOrderLagJet_def, lagNoetherDiffTermJet_apply, lagNoetherDiffTerm_def, lagXi_apply,
    lagEta_apply, lagZeta1_eq_prolongationZeta1 ξ η u (t - τ) hξ hη hum,
    evalLag_def, evalLag_def, evalLag_def]

/-! ### Lemma 5.4: Noether's Operator Identity -/

/-- Multivariable chain rule for the trajectory-evaluated delay Lagrangian `evalLag τ L u`. -/
theorem hasDerivAt_evalLag (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hu : DifferentiableAt ℝ u t) (hum : DifferentiableAt ℝ u (t - τ))
    (hdu : DifferentiableAt ℝ (deriv u) t) (hdum : DifferentiableAt ℝ (deriv u) (t - τ))
    (hL : DifferentiableAt ℝ (uncurry6 L)
      ![t, t - τ, u t, u (t - τ), deriv u t, deriv u (t - τ)]) :
    HasDerivAt (evalLag τ L u) (evalLag τ (lagPartialT L) u t + evalLag τ (lagPartialTMinus L) u t +
      deriv u t * evalLag τ (lagPartialU L) u t +
      deriv u (t - τ) * evalLag τ (lagPartialUMinus L) u t +
      deriv (deriv u) t * evalLag τ (lagPartialDu L) u t +
      deriv (deriv u) (t - τ) * evalLag τ (lagPartialDuMinus L) u t) t := by
  let γ : Fin 6 → ℝ → ℝ := fun i s ↦ ![s, s - τ, u s, u (s - τ), deriv u s, deriv u (s - τ)] i
  let γ' : Fin 6 → ℝ := ![1, 1, deriv u t, deriv u (t - τ), deriv (deriv u) t,
    deriv (deriv u) (t - τ)]
  have hx0 : (fun i ↦ γ i t) = ![t, t - τ, u t, u (t - τ), deriv u t, deriv u (t - τ)] := by
    ext i; fin_cases i <;> rfl
  have hsub : ∀ {g : ℝ → ℝ} {g' : ℝ}, HasDerivAt g g' (t - τ) →
      HasDerivAt (fun s ↦ g (s - τ)) g' t := fun {g g'} hg ↦
    (HasDerivAt.comp t hg ((hasDerivAt_id t).sub_const τ)).congr_deriv (mul_one g')
  have hγ : ∀ i : Fin 6, HasDerivAt (γ i) (γ' i) t := fun i ↦ by
    fin_cases i <;> dsimp only [γ, γ']
    exacts [hasDerivAt_id t, (hasDerivAt_id t).sub_const τ, hu.hasDerivAt, hsub hum.hasDerivAt,
      hdu.hasDerivAt, hsub hdum.hasDerivAt]
  have hchain := hasDerivAt_comp_fin (hx0.symm ▸ hL) hγ
  rw [show (fun s ↦ uncurry6 L (fun i ↦ γ i s)) = evalLag τ L u from
    funext fun s ↦ (evalLag_def τ L u s).symm] at hchain
  refine hchain.congr_deriv ?_
  simp_rw [hx0, congr_fun hx0]
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩ :=
    uncurry6_update_vec L t (t - τ) (u t) (u (t - τ)) (deriv u t) (deriv u (t - τ))
  rw [Fin.sum_univ_six, hp0, hp1, hp2, hp3, hp4, hp5]
  simp only [γ', evalLag_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Differentiability of `lagNoetherCurrent` at $t$ from differentiability of $u$, $\dot{u}$, $L$,
the generator coefficients, and the momentum terms. -/
theorem differentiableAt_lagNoetherCurrent (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) (hu : DifferentiableAt ℝ u t)
    (hum : DifferentiableAt ℝ u (t - τ)) (hdu : DifferentiableAt ℝ (deriv u) t)
    (hdum : DifferentiableAt ℝ (deriv u) (t - τ))
    (hL : DifferentiableAt ℝ (uncurry6 L) ![t, t - τ, u t, u (t - τ), deriv u t, deriv u (t - τ)])
    (hXi : DifferentiableAt ℝ (lagXi ξ u) t) (hEta : DifferentiableAt ℝ (lagEta η u) t)
    (hDu : DifferentiableAt ℝ (evalLag τ (lagPartialDu L) u) t)
    (hDuPlus : DifferentiableAt ℝ (fun s ↦ evalLag τ (lagPartialDuMinus L) u (s + τ)) t) :
    DifferentiableAt ℝ (lagNoetherCurrent τ L ξ η u) t := by
  have hM := hDu.add hDuPlus
  have hH := (hdu.mul hM).sub (hasDerivAt_evalLag τ L u t hu hum hdu hdum hL).differentiableAt
  rw [funext fun s ↦ lagNoetherCurrent_eq_sub τ L ξ η u s]; exact (hEta.mul hM).sub (hXi.mul hH)

/-- **Noether's operator identity** (Lemma 5.4, Eq. `(5.16)`):
$X L + L\,D(\xi) = \xi\,\frac{\delta L}{\delta t} + \eta\,\frac{\delta L}{\delta u} + D(C) +
(1 - S_+) P$. -/
theorem lagrangian_noether_identity (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) (hu : DifferentiableAt ℝ u t)
    (hum : DifferentiableAt ℝ u (t - τ)) (hdu : DifferentiableAt ℝ (deriv u) t)
    (hdum : DifferentiableAt ℝ (deriv u) (t - τ))
    (hL : DifferentiableAt ℝ (uncurry6 L) ![t, t - τ, u t, u (t - τ), deriv u t, deriv u (t - τ)])
    (hXi : DifferentiableAt ℝ (lagXi ξ u) t) (hEta : DifferentiableAt ℝ (lagEta η u) t)
    (hDu : DifferentiableAt ℝ (evalLag τ (lagPartialDu L) u) t)
    (hDuPlus : DifferentiableAt ℝ (fun s ↦ evalLag τ (lagPartialDuMinus L) u (s + τ)) t) :
    lagInvarianceLHS τ L ξ η u t = lagrangianLocalExtremal τ L ξ η u t +
      deriv (lagNoetherCurrent τ L ξ η u) t +
      (lagNoetherDiffTerm τ L ξ η u t - lagNoetherDiffTerm τ L ξ η u (t + τ)) := by
  have hM := hDu.add hDuPlus
  have hH := (hdu.mul hM).sub (hasDerivAt_evalLag τ L u t hu hum hdu hdum hL).differentiableAt
  have hC_deriv : HasDerivAt (lagNoetherCurrent τ L ξ η u)
      ((deriv (lagEta η u) t *
          (evalLag τ (lagPartialDu L) u t + evalLag τ (lagPartialDuMinus L) u (t + τ)) +
        lagEta η u t * deriv (fun s ↦ evalLag τ (lagPartialDu L) u s +
          evalLag τ (lagPartialDuMinus L) u (s + τ)) t) -
      (deriv (lagXi ξ u) t * (deriv u t * (evalLag τ (lagPartialDu L) u t +
          evalLag τ (lagPartialDuMinus L) u (t + τ)) - evalLag τ L u t) +
        lagXi ξ u t * deriv (fun s ↦ deriv u s * (evalLag τ (lagPartialDu L) u s +
          evalLag τ (lagPartialDuMinus L) u (s + τ)) - evalLag τ L u s) t)) t := by
    rw [funext fun s ↦ lagNoetherCurrent_eq_sub τ L ξ η u s]
    exact (hEta.hasDerivAt.mul hM.hasDerivAt).sub (hXi.hasDerivAt.mul hH.hasDerivAt)
  rw [hC_deriv.deriv, lagNoetherDiffTerm_add_delay, lagNoetherDiffTerm_def,
    lagInvarianceLHS_def, lagProlongedX_def, lagZeta1_def, lagrangianLocalExtremal_def,
    lagrangianHorizontalVar_def, elsgoltsOperator_def]
  simp only [lagXi_apply, lagEta_apply]; ring

/-- Shift-difference operator form of Noether's identity using `- shiftDiffOp τ P t`. -/
theorem lagrangian_noether_identity_shiftDiffOp (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) (hu : DifferentiableAt ℝ u t)
    (hum : DifferentiableAt ℝ u (t - τ)) (hdu : DifferentiableAt ℝ (deriv u) t)
    (hdum : DifferentiableAt ℝ (deriv u) (t - τ))
    (hL : DifferentiableAt ℝ (uncurry6 L) ![t, t - τ, u t, u (t - τ), deriv u t, deriv u (t - τ)])
    (hXi : DifferentiableAt ℝ (lagXi ξ u) t) (hEta : DifferentiableAt ℝ (lagEta η u) t)
    (hDu : DifferentiableAt ℝ (evalLag τ (lagPartialDu L) u) t)
    (hDuPlus : DifferentiableAt ℝ (fun s ↦ evalLag τ (lagPartialDuMinus L) u (s + τ)) t) :
    lagInvarianceLHS τ L ξ η u t = lagrangianLocalExtremal τ L ξ η u t +
      deriv (lagNoetherCurrent τ L ξ η u) t - shiftDiffOp τ (lagNoetherDiffTerm τ L ξ η u) t := by
  rw [lagrangian_noether_identity τ L ξ η u t hu hum hdu hdum hL hXi hEta hDu hDuPlus,
    shiftDiffOp_apply]; ring

/-! ### Smoothness Helpers for $C^2$ Data -/

private theorem contDiff_one_deriv_of_two {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (deriv u) := ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hu).2.2
private theorem contDiff_add_const (c : ℝ) : ContDiff ℝ 1 (fun s : ℝ ↦ s + c) :=
  contDiff_id.add contDiff_const
private theorem contDiff_sub_const (c : ℝ) : ContDiff ℝ 1 (fun s : ℝ ↦ s - c) :=
  contDiff_id.sub contDiff_const

private theorem contDiff_one_evalLag_of_contDiff_one (τ : ℝ)
    {G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hG : ContDiff ℝ 1 (uncurry6 G)) (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1 (evalLag τ G u) := by
  have hdu := contDiff_one_deriv_of_two hu; have hu1 := hu.of_le one_le_two
  have hjet : ContDiff ℝ 1 (fun s : ℝ ↦
      (![s, s - τ, u s, u (s - τ), deriv u s, deriv u (s - τ)] : Fin 6 → ℝ)) :=
    contDiff_pi.mpr fun i ↦ by
      fin_cases i; exacts [contDiff_id, contDiff_sub_const τ, hu1, hu1.comp (contDiff_sub_const τ),
        hdu, hdu.comp (contDiff_sub_const τ)]
  rw [show evalLag τ G u = (uncurry6 G) ∘ (fun s ↦
      (![s, s - τ, u s, u (s - τ), deriv u s, deriv u (s - τ)] : Fin 6 → ℝ)) from
      funext fun s ↦ evalLag_def τ G u s]
  exact hG.comp hjet

private theorem contDiff_one_coordPartial (i : Fin 6) {L G : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hL : ContDiff ℝ 2 (uncurry6 L)) (hG : ∀ x : Fin 6 → ℝ,
      deriv (fun s ↦ uncurry6 L (Function.update x i s)) (x i) = uncurry6 G x) :
    ContDiff ℝ 1 (uncurry6 G) := by
  rw [show uncurry6 G = fun x ↦ fderiv ℝ (uncurry6 L) x (Pi.single i 1) from funext fun x ↦ by
    rw [← hG x, deriv_update_eq_fderiv_single (hL.differentiable two_ne_zero x) i]]
  exact (hL.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const

private theorem contDiff_one_uncurry6_partials {L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hL : ContDiff ℝ 2 (uncurry6 L)) :
    ContDiff ℝ 1 (uncurry6 (lagPartialT L)) ∧ ContDiff ℝ 1 (uncurry6 (lagPartialTMinus L)) ∧
      ContDiff ℝ 1 (uncurry6 (lagPartialU L)) ∧ ContDiff ℝ 1 (uncurry6 (lagPartialUMinus L)) ∧
      ContDiff ℝ 1 (uncurry6 (lagPartialDu L)) ∧ ContDiff ℝ 1 (uncurry6 (lagPartialDuMinus L)) := by
  have hv : ∀ x : Fin 6 → ℝ, ![x 0, x 1, x 2, x 3, x 4, x 5] = x := fun x ↦ by
    ext i; fin_cases i <;> rfl
  have hp := fun x : Fin 6 → ℝ ↦ uncurry6_update_vec L (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
  exact ⟨contDiff_one_coordPartial 0 hL fun x ↦ by have h := (hp x).1; rwa [hv x] at h,
    contDiff_one_coordPartial 1 hL fun x ↦ by have h := (hp x).2.1; rwa [hv x] at h,
    contDiff_one_coordPartial 2 hL fun x ↦ by have h := (hp x).2.2.1; rwa [hv x] at h,
    contDiff_one_coordPartial 3 hL fun x ↦ by have h := (hp x).2.2.2.1; rwa [hv x] at h,
    contDiff_one_coordPartial 4 hL fun x ↦ by have h := (hp x).2.2.2.2.1; rwa [hv x] at h,
    contDiff_one_coordPartial 5 hL fun x ↦ by have h := (hp x).2.2.2.2.2; rwa [hv x] at h⟩

private theorem contDiff_comp_traj {n : WithTop ℕ∞} {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hf : ContDiff ℝ n (uncurry2 f)) (hu : ContDiff ℝ n u) : ContDiff ℝ n (fun s ↦ f s (u s)) :=
  hf.comp (show ContDiff ℝ n (fun s : ℝ ↦ (![s, u s] : Fin 2 → ℝ)) from
    contDiff_pi.mpr fun i ↦ by fin_cases i; exacts [contDiff_id, hu])

private theorem contDiff_lagXi {n : WithTop ℕ∞} {ξ : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hξ : ContDiff ℝ n (uncurry2 ξ)) (hu : ContDiff ℝ n u) : ContDiff ℝ n (lagXi ξ u) := by
  rw [lagXi_def]; exact contDiff_comp_traj hξ hu

private theorem contDiff_lagEta {n : WithTop ℕ∞} {η : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hη : ContDiff ℝ n (uncurry2 η)) (hu : ContDiff ℝ n u) : ContDiff ℝ n (lagEta η u) := by
  rw [lagEta_def]; exact contDiff_comp_traj hη hu

private theorem contDiff_one_lagMomentumSum (τ : ℝ) {L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hL : ContDiff ℝ 2 (uncurry6 L)) (hu : ContDiff ℝ 2 u) : ContDiff ℝ 1
      (fun s ↦ evalLag τ (lagPartialDu L) u s + evalLag τ (lagPartialDuMinus L) u (s + τ)) := by
  obtain ⟨-, -, -, -, hpDu, hpDuM⟩ := contDiff_one_uncurry6_partials hL
  exact (contDiff_one_evalLag_of_contDiff_one τ hpDu hu).add
    ((contDiff_one_evalLag_of_contDiff_one τ hpDuM hu).comp (contDiff_add_const τ))

/-- Automatic $C^2$ specialization of Noether's operator identity discharging all pointwise
differentiability hypotheses. -/
theorem lagrangian_noether_identity_of_contDiff (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) (hL : ContDiff ℝ 2 (uncurry6 L))
    (hξ : ContDiff ℝ 1 (uncurry2 ξ)) (hη : ContDiff ℝ 1 (uncurry2 η)) (hu : ContDiff ℝ 2 u) :
    lagInvarianceLHS τ L ξ η u t = lagrangianLocalExtremal τ L ξ η u t +
      deriv (lagNoetherCurrent τ L ξ η u) t +
      (lagNoetherDiffTerm τ L ξ η u t - lagNoetherDiffTerm τ L ξ η u (t + τ)) := by
  have hdu := contDiff_one_deriv_of_two hu; have hu1 := hu.of_le one_le_two
  obtain ⟨-, -, -, -, hpDu, hpDuM⟩ := contDiff_one_uncurry6_partials hL
  have hDu := contDiff_one_evalLag_of_contDiff_one τ hpDu hu
  have hDuM := (contDiff_one_evalLag_of_contDiff_one τ hpDuM hu).comp (contDiff_add_const τ)
  exact lagrangian_noether_identity τ L ξ η u t
    (hu1.differentiable one_ne_zero t) (hu1.differentiable one_ne_zero (t - τ))
    (hdu.differentiable one_ne_zero t) (hdu.differentiable one_ne_zero (t - τ))
    (hL.differentiable two_ne_zero _) ((contDiff_lagXi hξ hu1).differentiable one_ne_zero t)
    ((contDiff_lagEta hη hu1).differentiable one_ne_zero t)
    (hDu.differentiable one_ne_zero t) (hDuM.differentiable one_ne_zero t)

/-! ### Theorem 5.5 and Corollaries 5.6–5.8: Noether-Type Conservation Laws -/

/-- **Noether's theorem for delay functionals** (Theorem 5.5, Eq. `(5.19)`): if $X L + L\,D(\xi) =
0$ at a solution point of $\xi(\delta L / \delta t) + \eta(\delta L / \delta u) = 0$, then
$D(C) = (S_+ - 1) P$. -/
theorem lagrangian_noether_theorem (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) (hu : DifferentiableAt ℝ u t)
    (hum : DifferentiableAt ℝ u (t - τ)) (hdu : DifferentiableAt ℝ (deriv u) t)
    (hdum : DifferentiableAt ℝ (deriv u) (t - τ))
    (hL : DifferentiableAt ℝ (uncurry6 L) ![t, t - τ, u t, u (t - τ), deriv u t, deriv u (t - τ)])
    (hXi : DifferentiableAt ℝ (lagXi ξ u) t) (hEta : DifferentiableAt ℝ (lagEta η u) t)
    (hDu : DifferentiableAt ℝ (evalLag τ (lagPartialDu L) u) t)
    (hDuPlus : DifferentiableAt ℝ (fun s ↦ evalLag τ (lagPartialDuMinus L) u (s + τ)) t)
    (hInv : lagInvarianceLHS τ L ξ η u t = 0) (hExt : lagrangianLocalExtremal τ L ξ η u t = 0) :
    deriv (lagNoetherCurrent τ L ξ η u) t = shiftDiffOp τ (lagNoetherDiffTerm τ L ξ η u) t := by
  have hId := lagrangian_noether_identity_shiftDiffOp τ L ξ η u t
    hu hum hdu hdum hL hXi hEta hDu hDuPlus
  linarith

/-- Divergence invariance condition $X L + L\,D(\xi) = D(V) + (1 - S_+) W$ with nine-argument jet
$V$ and eight-argument lag jet $W$ (Eq. `(5.20)`). -/
def IsDivergenceInvariantDelayLagrangian (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (V : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (W : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : Prop :=
  lagInvarianceLHS τ L ξ η u t =
    deriv (evalFirstOrderJet τ u V) t - shiftDiffOp τ (evalSecondOrderLagJet τ u W) t
theorem isDivergenceInvariantDelayLagrangian_def (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (V : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (W : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    IsDivergenceInvariantDelayLagrangian τ L ξ η V W u t = (lagInvarianceLHS τ L ξ η u t =
      deriv (evalFirstOrderJet τ u V) t - shiftDiffOp τ (evalSecondOrderLagJet τ u W) t) := by rfl
@[simp, grind =] theorem isDivergenceInvariantDelayLagrangian_iff (τ : ℝ)
    (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (ξ η : ℝ → ℝ → ℝ)
    (V : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (W : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    IsDivergenceInvariantDelayLagrangian τ L ξ η V W u t ↔ lagInvarianceLHS τ L ξ η u t =
      deriv (evalFirstOrderJet τ u V) t - shiftDiffOp τ (evalSecondOrderLagJet τ u W) t := by rfl

/-- **Bessel–Hagen divergence-invariance Noether corollary** (Corollary 5.6, Eq. `(5.21)`): if
$X L + L\,D(\xi) = D(V) + (1 - S_+) W$ along a local extremal solution, then
$D(C - V) = (S_+ - 1)(P - W)$. -/
theorem lagrangian_noether_divergence (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (u V W : ℝ → ℝ) (t : ℝ) (hu : DifferentiableAt ℝ u t)
    (hum : DifferentiableAt ℝ u (t - τ)) (hdu : DifferentiableAt ℝ (deriv u) t)
    (hdum : DifferentiableAt ℝ (deriv u) (t - τ))
    (hL : DifferentiableAt ℝ (uncurry6 L) ![t, t - τ, u t, u (t - τ), deriv u t, deriv u (t - τ)])
    (hXi : DifferentiableAt ℝ (lagXi ξ u) t) (hEta : DifferentiableAt ℝ (lagEta η u) t)
    (hDu : DifferentiableAt ℝ (evalLag τ (lagPartialDu L) u) t)
    (hDuPlus : DifferentiableAt ℝ (fun s ↦ evalLag τ (lagPartialDuMinus L) u (s + τ)) t)
    (hV : DifferentiableAt ℝ V t)
    (hDiv : lagInvarianceLHS τ L ξ η u t = deriv V t + (W t - W (t + τ)))
    (hExt : lagrangianLocalExtremal τ L ξ η u t = 0) :
    deriv (fun s ↦ lagNoetherCurrent τ L ξ η u s - V s) t =
      shiftDiffOp τ (fun s ↦ lagNoetherDiffTerm τ L ξ η u s - W s) t := by
  have hC := differentiableAt_lagNoetherCurrent τ L ξ η u t
    hu hum hdu hdum hL hXi hEta hDu hDuPlus
  have hsub : HasDerivAt (fun s ↦ lagNoetherCurrent τ L ξ η u s - V s)
      (deriv (lagNoetherCurrent τ L ξ η u) t - deriv V t) t := hC.hasDerivAt.sub hV.hasDerivAt
  have hId := lagrangian_noether_identity τ L ξ η u t hu hum hdu hdum hL hXi hEta hDu hDuPlus
  rw [hsub.deriv, shiftDiffOp_apply]; linarith

/-- Jet-level Bessel–Hagen Noether corollary (Corollary 5.6) stated via
`IsDivergenceInvariantDelayLagrangian`, `evalFirstOrderJet`, and `evalSecondOrderLagJet`. -/
theorem lagrangian_noether_divergence_jet (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (V : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (W : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hu : DifferentiableAt ℝ u t) (hum : DifferentiableAt ℝ u (t - τ))
    (hdu : DifferentiableAt ℝ (deriv u) t) (hdum : DifferentiableAt ℝ (deriv u) (t - τ))
    (hL : DifferentiableAt ℝ (uncurry6 L) ![t, t - τ, u t, u (t - τ), deriv u t, deriv u (t - τ)])
    (hXi : DifferentiableAt ℝ (lagXi ξ u) t) (hEta : DifferentiableAt ℝ (lagEta η u) t)
    (hDu : DifferentiableAt ℝ (evalLag τ (lagPartialDu L) u) t)
    (hDuPlus : DifferentiableAt ℝ (fun s ↦ evalLag τ (lagPartialDuMinus L) u (s + τ)) t)
    (hV : DifferentiableAt ℝ (evalFirstOrderJet τ u V) t)
    (hDiv : IsDivergenceInvariantDelayLagrangian τ L ξ η V W u t)
    (hExt : lagrangianLocalExtremal τ L ξ η u t = 0) :
    deriv (fun s ↦ lagNoetherCurrent τ L ξ η u s - evalFirstOrderJet τ u V s) t =
      shiftDiffOp τ (fun s ↦ lagNoetherDiffTerm τ L ξ η u s - evalSecondOrderLagJet τ u W s) t := by
  refine lagrangian_noether_divergence τ L ξ η u (evalFirstOrderJet τ u V)
    (evalSecondOrderLagJet τ u W) t hu hum hdu hdum hL hXi hEta hDu hDuPlus hV ?_ hExt
  rw [isDivergenceInvariantDelayLagrangian_iff, shiftDiffOp_apply] at hDiv; linarith

/-- Nine-argument first-order jet $I = C - V$ for the differential first integral (Cor. 5.7). -/
noncomputable def lagNoetherDifferentialIntegralJet (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (V : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun tp t tm up u um dup du dum ↦
  lagNoetherCurrentJet L ξ η tp t tm up u um dup du dum - V tp t tm up u um dup du dum
theorem lagNoetherDifferentialIntegralJet_def (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (V : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    lagNoetherDifferentialIntegralJet L ξ η V = fun tp t tm up u um dup du dum ↦
      lagNoetherCurrentJet L ξ η tp t tm up u um dup du dum - V tp t tm up u um dup du dum := by rfl
@[grind =] theorem evalFirstOrderJet_lagNoetherDifferentialIntegralJet (τ : ℝ)
    (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (ξ η : ℝ → ℝ → ℝ)
    (V : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    evalFirstOrderJet τ u (lagNoetherDifferentialIntegralJet L ξ η V) t =
      lagNoetherCurrent τ L ξ η u t - evalFirstOrderJet τ u V t := by
  rw [evalFirstOrderJet_def, lagNoetherDifferentialIntegralJet_def,
    ← evalFirstOrderJet_lagNoetherCurrentJet, evalFirstOrderJet_def, evalFirstOrderJet_def]

/-- **Corollary 5.7**: $D(C) = (S_+ - 1) P = D(V)$ gives
$D(C - V) = 0$. -/
theorem lagrangian_differential_first_integral_of_noether (τ : ℝ)
    (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (ξ η : ℝ → ℝ → ℝ) (u V : ℝ → ℝ) (t : ℝ)
    (hC : DifferentiableAt ℝ (lagNoetherCurrent τ L ξ η u) t) (hV : DifferentiableAt ℝ V t)
    (hDD : deriv (lagNoetherCurrent τ L ξ η u) t = shiftDiffOp τ (lagNoetherDiffTerm τ L ξ η u) t)
    (hP : shiftDiffOp τ (lagNoetherDiffTerm τ L ξ η u) t = deriv V t) :
    deriv (fun s ↦ lagNoetherCurrent τ L ξ η u s - V s) t = 0 := by
  have hsub : HasDerivAt (fun s ↦ lagNoetherCurrent τ L ξ η u s - V s)
      (deriv (lagNoetherCurrent τ L ξ η u) t - deriv V t) t := hC.hasDerivAt.sub hV.hasDerivAt
  rw [hsub.deriv, hDD, hP, sub_self]

/-- Jet-level form of Corollary 5.7 showing `deriv (evalFirstOrderJet τ u (C - V)) t = 0`. -/
theorem deriv_evalFirstOrderJet_lagNoetherDifferentialIntegralJet_eq_zero (τ : ℝ)
    (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (ξ η : ℝ → ℝ → ℝ)
    (V : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hC : DifferentiableAt ℝ (lagNoetherCurrent τ L ξ η u) t)
    (hV : DifferentiableAt ℝ (evalFirstOrderJet τ u V) t)
    (hDD : deriv (lagNoetherCurrent τ L ξ η u) t = shiftDiffOp τ (lagNoetherDiffTerm τ L ξ η u) t)
    (hP : shiftDiffOp τ (lagNoetherDiffTerm τ L ξ η u) t = deriv (evalFirstOrderJet τ u V) t) :
    deriv (evalFirstOrderJet τ u (lagNoetherDifferentialIntegralJet L ξ η V)) t = 0 := by
  rw [funext fun s ↦ evalFirstOrderJet_lagNoetherDifferentialIntegralJet τ L ξ η V u s]
  exact lagrangian_differential_first_integral_of_noether τ L ξ η u _ t hC hV hDD hP

/-- Formal total-derivative bridge for Corollary 5.7 via `evalTotalDerivFirstOrderJet`. -/
theorem evalTotalDerivFirstOrderJet_lagNoetherDifferentialIntegralJet_eq_zero (τ : ℝ)
    (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (ξ η : ℝ → ℝ → ℝ)
    (V : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hJet : DifferentiableAt ℝ (uncurry9 (lagNoetherDifferentialIntegralJet L ξ η V))
      ![t + τ, t, t - τ, u (t + τ), u t, u (t - τ), deriv u (t + τ), deriv u t, deriv u (t - τ)])
    (hup : DifferentiableAt ℝ u (t + τ)) (hu : DifferentiableAt ℝ u t)
    (hum : DifferentiableAt ℝ u (t - τ)) (hdup : DifferentiableAt ℝ (deriv u) (t + τ))
    (hdu : DifferentiableAt ℝ (deriv u) t) (hdum : DifferentiableAt ℝ (deriv u) (t - τ))
    (hC : DifferentiableAt ℝ (lagNoetherCurrent τ L ξ η u) t)
    (hV : DifferentiableAt ℝ (evalFirstOrderJet τ u V) t)
    (hDD : deriv (lagNoetherCurrent τ L ξ η u) t = shiftDiffOp τ (lagNoetherDiffTerm τ L ξ η u) t)
    (hP : shiftDiffOp τ (lagNoetherDiffTerm τ L ξ η u) t = deriv (evalFirstOrderJet τ u V) t) :
    evalTotalDerivFirstOrderJet τ u (lagNoetherDifferentialIntegralJet L ξ η V) t = 0 := by
  rw [← (hasDerivAt_evalFirstOrderJet τ u (lagNoetherDifferentialIntegralJet L ξ η V) t
    hJet hup hu hum hdup hdu hdum).deriv]
  exact deriv_evalFirstOrderJet_lagNoetherDifferentialIntegralJet_eq_zero τ L ξ η V u t hC hV hDD hP

/-- Eight-argument second-order lag jet $J = P - W$ representing the difference first integral of
Corollary 5.8. -/
noncomputable def lagNoetherDifferenceIntegralJet (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (W : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun t tm u um du dum ddu ddum ↦
    lagNoetherDiffTermJet L ξ η t tm u um du dum ddu ddum - W t tm u um du dum ddu ddum
theorem lagNoetherDifferenceIntegralJet_def (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (W : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    lagNoetherDifferenceIntegralJet L ξ η W = fun t tm u um du dum ddu ddum ↦
      lagNoetherDiffTermJet L ξ η t tm u um du dum ddu ddum - W t tm u um du dum ddu ddum := by rfl

/-- **Corollary 5.8**: if $D(C) = (S_+ - 1) P$ and
$D(C) = (S_+ - 1) W$, then $J = P - W$ satisfies $(S_+ - 1)(P - W) = 0$. -/
theorem lagrangian_difference_first_integral_of_noether (τ : ℝ)
    (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (ξ η : ℝ → ℝ → ℝ) (u W : ℝ → ℝ) (t : ℝ)
    (hDD : deriv (lagNoetherCurrent τ L ξ η u) t = shiftDiffOp τ (lagNoetherDiffTerm τ L ξ η u) t)
    (hW : deriv (lagNoetherCurrent τ L ξ η u) t = shiftDiffOp τ W t) :
    shiftDiffOp τ (fun s ↦ lagNoetherDiffTerm τ L ξ η u s - W s) t = 0 := by
  simp only [shiftDiffOp_apply] at hDD hW ⊢; linarith

/-- Global $\tau$-periodicity of $J = P - W$ when Corollary 5.8 holds on all of $\mathbb{R}$. -/
theorem periodic_lagNoetherDiffTerm_sub_of_noether (τ : ℝ)
    (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (ξ η : ℝ → ℝ → ℝ) (u W : ℝ → ℝ)
    (hDD : ∀ t : ℝ, deriv (lagNoetherCurrent τ L ξ η u) t =
      shiftDiffOp τ (lagNoetherDiffTerm τ L ξ η u) t)
    (hW : ∀ t : ℝ, deriv (lagNoetherCurrent τ L ξ η u) t = shiftDiffOp τ W t) :
    Function.Periodic (fun s ↦ lagNoetherDiffTerm τ L ξ η u s - W s) τ :=
  (shiftDiffOp_eq_zero_iff_periodic _ _).mp fun t ↦
    lagrangian_difference_first_integral_of_noether τ L ξ η u W t (hDD t) (hW t)

/-- Jet-level form of Corollary 5.8 for an eight-argument second-order lag jet $W$. -/
theorem shiftDiffOp_evalSecondOrderLagJet_lagNoetherDifferenceIntegralJet_eq_zero (τ : ℝ)
    (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (ξ η : ℝ → ℝ → ℝ)
    (W : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hξ_m : DifferentiableAt ℝ (uncurry2 ξ) ![t - τ, u (t - τ)])
    (hη_m : DifferentiableAt ℝ (uncurry2 η) ![t - τ, u (t - τ)])
    (hξ : DifferentiableAt ℝ (uncurry2 ξ) ![t, u t])
    (hη : DifferentiableAt ℝ (uncurry2 η) ![t, u t])
    (hum : DifferentiableAt ℝ u (t - τ)) (hu : DifferentiableAt ℝ u t)
    (hDD : deriv (lagNoetherCurrent τ L ξ η u) t = shiftDiffOp τ (lagNoetherDiffTerm τ L ξ η u) t)
    (hW : deriv (lagNoetherCurrent τ L ξ η u) t = shiftDiffOp τ (evalSecondOrderLagJet τ u W) t) :
    shiftDiffOp τ (evalSecondOrderLagJet τ u (lagNoetherDifferenceIntegralJet L ξ η W)) t = 0 := by
  have hJ : ∀ s, DifferentiableAt ℝ (uncurry2 ξ) ![s - τ, u (s - τ)] →
      DifferentiableAt ℝ (uncurry2 η) ![s - τ, u (s - τ)] → DifferentiableAt ℝ u (s - τ) →
      evalSecondOrderLagJet τ u (lagNoetherDifferenceIntegralJet L ξ η W) s =
        lagNoetherDiffTerm τ L ξ η u s - evalSecondOrderLagJet τ u W s := fun s h1 h2 h3 ↦ by
    rw [evalSecondOrderLagJet_def, lagNoetherDifferenceIntegralJet_def,
      ← evalSecondOrderLagJet_lagNoetherDiffTermJet τ L ξ η u s h1 h2 h3,
      evalSecondOrderLagJet_def, evalSecondOrderLagJet_def]
  have hpt : t + τ - τ = t := add_sub_cancel_right t τ
  have h0 := lagrangian_difference_first_integral_of_noether τ L ξ η u
    (evalSecondOrderLagJet τ u W) t hDD hW
  rw [shiftDiffOp_apply] at h0 ⊢
  rw [hJ t hξ_m hη_m hum, hJ (t + τ) (by rwa [hpt]) (by rwa [hpt]) (by rwa [hpt])]; exact h0

/-! ### Subsection 5.2: Integral First-Variation Stationarity Characterizations -/

private theorem deriv_eq_zero_outside_Ioo {α β : ℝ} (_hαβ : α < β) {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (h0 : ∀ t ∉ Set.Ioo α β, f t = 0)
    {x : ℝ} (hx : x ∉ Set.Ioo α β) : deriv f x = 0 := by
  rcases le_or_gt x α with hle | hgt
  · have hc : ∀ t ∈ Set.Iic x, f t = 0 := fun t ht ↦ h0 t fun h ↦ not_lt_of_ge (ht.trans hle) h.1
    exact UniqueDiffWithinAt.eq_deriv (Set.Iic x) (uniqueDiffWithinAt_Iic x)
      (hf x).hasDerivAt.hasDerivWithinAt
      ((hasDerivWithinAt_const x (Set.Iic x) (0 : ℝ)).congr hc (hc x le_rfl))
  · have hge : β ≤ x := le_of_not_gt fun hlt ↦ hx ⟨hgt, hlt⟩
    have hc : ∀ t ∈ Set.Ici x, f t = 0 := fun t ht ↦ h0 t fun h ↦ not_lt_of_ge (hge.trans ht) h.2
    exact UniqueDiffWithinAt.eq_deriv (Set.Ici x) (uniqueDiffWithinAt_Ici x)
      (hf x).hasDerivAt.hasDerivWithinAt
      ((hasDerivWithinAt_const x (Set.Ici x) (0 : ℝ)).congr hc (hc x le_rfl))

private theorem continuous_elsgoltsOperator_of_contDiff (τ : ℝ)
    {L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hL : ContDiff ℝ 2 (uncurry6 L)) (hu : ContDiff ℝ 2 u) :
    Continuous (elsgoltsOperator τ L u) := by
  obtain ⟨-, -, hpU, hpUM, -, -⟩ := contDiff_one_uncurry6_partials hL
  rw [funext fun t ↦ elsgoltsOperator_def τ L u t]
  exact ((contDiff_one_evalLag_of_contDiff_one τ hpU hu).continuous.add
    ((contDiff_one_evalLag_of_contDiff_one τ hpUM hu).comp (contDiff_add_const τ)).continuous).sub
    ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp
      (contDiff_one_lagMomentumSum τ hL hu)).2.2.continuous

private theorem continuous_lagrangianHorizontalVar_of_contDiff (τ : ℝ)
    {L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hL : ContDiff ℝ 2 (uncurry6 L)) (hu : ContDiff ℝ 2 u) :
    Continuous (lagrangianHorizontalVar τ L u) := by
  obtain ⟨hpT, hpTM, -, -, -, -⟩ := contDiff_one_uncurry6_partials hL
  have hH := ((contDiff_one_deriv_of_two hu).mul (contDiff_one_lagMomentumSum τ hL hu)).sub
    (contDiff_one_evalLag_of_contDiff_one τ (hL.of_le one_le_two) hu)
  rw [funext fun t ↦ lagrangianHorizontalVar_def τ L u t]
  exact ((contDiff_one_evalLag_of_contDiff_one τ hpT hu).continuous.add
    ((contDiff_one_evalLag_of_contDiff_one τ hpTM hu).comp (contDiff_add_const τ)).continuous).add
    ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hH).2.2.continuous

private theorem contDiff_one_lagNoetherCurrent_of_contDiff (τ : ℝ)
    {L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {ξ η : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hL : ContDiff ℝ 2 (uncurry6 L)) (hξ : ContDiff ℝ 1 (uncurry2 ξ))
    (hη : ContDiff ℝ 1 (uncurry2 η)) (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (lagNoetherCurrent τ L ξ η u) := by
  have hu1 := hu.of_le one_le_two
  rw [funext fun t ↦ lagNoetherCurrent_def τ L ξ η u t]
  exact ((contDiff_lagXi hξ hu1).mul
      (contDiff_one_evalLag_of_contDiff_one τ (hL.of_le one_le_two) hu)).add
    (((contDiff_lagEta hη hu1).sub
      ((contDiff_one_deriv_of_two hu).mul (contDiff_lagXi hξ hu1))).mul
      (contDiff_one_lagMomentumSum τ hL hu))

private theorem continuous_lagNoetherDiffTerm_of_contDiff (τ : ℝ)
    {L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {ξ η : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hL : ContDiff ℝ 2 (uncurry6 L)) (hξ : ContDiff ℝ 1 (uncurry2 ξ))
    (hη : ContDiff ℝ 1 (uncurry2 η)) (hu : ContDiff ℝ 2 u) :
    Continuous (lagNoetherDiffTerm τ L ξ η u) := by
  obtain ⟨-, hpTM, -, hpUM, -, hpDuM⟩ := contDiff_one_uncurry6_partials hL
  have hu1 := hu.of_le one_le_two
  have hXi1 := contDiff_lagXi hξ hu1; have hEta1 := contDiff_lagEta hη hu1
  have hdXi := ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hXi1).2.2.continuous
  have hdEta := ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hEta1).2.2.continuous
  have hZeta : Continuous (lagZeta1 ξ η u) := by
    rw [funext fun s ↦ lagZeta1_def ξ η u s]
    exact hdEta.sub ((contDiff_one_deriv_of_two hu).continuous.mul hdXi)
  have hshift : Continuous (fun s : ℝ ↦ s - τ) := continuous_id.sub continuous_const
  rw [funext fun t ↦ lagNoetherDiffTerm_def τ L ξ η u t]
  exact (((hXi1.continuous.comp hshift).mul
      (contDiff_one_evalLag_of_contDiff_one τ hpTM hu).continuous).add
    ((hEta1.continuous.comp hshift).mul
      (contDiff_one_evalLag_of_contDiff_one τ hpUM hu).continuous)).add
    ((hZeta.comp hshift).mul (contDiff_one_evalLag_of_contDiff_one τ hpDuM hu).continuous)

/-- **Integrated delay first-variation identity** (Subsection 5.2, Eqs. `(5.8)`–`(5.12)`): for
$\tau > 0$, $a + \tau < b$, $C^2$ $L, u$, and $C^1$ perturbations $\xi, \eta$ vanishing outside
$(a, b - \tau)$, $\int_a^b (X L + L\,D(\xi))\,dt =
\int_a^b (\xi\,\frac{\delta L}{\delta t} + \eta\,\frac{\delta L}{\delta u})\,dt$. -/
theorem delay_variational_integral_identity {τ a b : ℝ} (hτ : 0 < τ) (hab : a + τ < b)
    (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u ξ η : ℝ → ℝ)
    (hL : ContDiff ℝ 2 (uncurry6 L)) (hu : ContDiff ℝ 2 u) (hξ : ContDiff ℝ 1 ξ)
    (hη : ContDiff ℝ 1 η) (hξ0 : ∀ t ∉ Set.Ioo a (b - τ), ξ t = 0)
    (hη0 : ∀ t ∉ Set.Ioo a (b - τ), η t = 0) :
    (∫ t in a..b, lagInvarianceLHS τ L (fun s _ ↦ ξ s) (fun s _ ↦ η s) u t) =
      ∫ t in a..b, (ξ t * lagrangianHorizontalVar τ L u t + η t * elsgoltsOperator τ L u t) := by
  set ξ2 : ℝ → ℝ → ℝ := fun s _ ↦ ξ s; set η2 : ℝ → ℝ → ℝ := fun s _ ↦ η s
  have hξ2 : ContDiff ℝ 1 (uncurry2 ξ2) := hξ.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)
  have hη2 : ContDiff ℝ 1 (uncurry2 η2) := hη.comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)
  have hC1 := contDiff_one_lagNoetherCurrent_of_contDiff τ hL hξ2 hη2 hu
  have hdC := ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hC1).2.2.continuous
  have hP := continuous_lagNoetherDiffTerm_of_contDiff τ hL hξ2 hη2 hu
  have hExt : Continuous (lagrangianLocalExtremal τ L ξ2 η2 u) := by
    rw [funext fun t ↦ lagrangianLocalExtremal_def τ L ξ2 η2 u t]
    exact (hξ.continuous.mul (continuous_lagrangianHorizontalVar_of_contDiff τ hL hu)).add
      (hη.continuous.mul (continuous_elsgoltsOperator_of_contDiff τ hL hu))
  have hC0 : ∀ x ∉ Set.Ioo a (b - τ), lagNoetherCurrent τ L ξ2 η2 u x = 0 := fun x hx ↦ by
    rw [lagNoetherCurrent_def, lagXi_apply, lagEta_apply]; simp [ξ2, η2, hξ0 x hx, hη0 x hx]
  have hIntC : (∫ t in a..b, deriv (lagNoetherCurrent τ L ξ2 η2 u) t) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ (hC1.differentiable one_ne_zero t).hasDerivAt) (hdC.intervalIntegrable a b),
      hC0 b (fun h ↦ by linarith [h.2, hτ]), hC0 a (fun h ↦ by linarith [h.1]), sub_self]
  have hP0 : ∀ s, s - τ ∉ Set.Ioo a (b - τ) → lagNoetherDiffTerm τ L ξ2 η2 u s = 0 :=
    fun s hs ↦ by
      have hdξ := deriv_eq_zero_outside_Ioo (by linarith) (hξ.differentiable one_ne_zero) hξ0 hs
      have hdη := deriv_eq_zero_outside_Ioo (by linarith) (hη.differentiable one_ne_zero) hη0 hs
      have h1 : lagXi ξ2 u = ξ := funext fun _ ↦ by simp [ξ2]
      have h2 : lagEta η2 u = η := funext fun _ ↦ by simp [η2]
      rw [lagNoetherDiffTerm_def, lagZeta1_def, h1, h2, hξ0 _ hs, hη0 _ hs, hdξ, hdη]; ring
  have hPa : (∫ s in a..(a + τ), lagNoetherDiffTerm τ L ξ2 η2 u s) = 0 :=
    (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hs
      exact hP0 s fun h ↦ by linarith [hs.2, h.1]).trans intervalIntegral.integral_zero
  have hPb : (∫ s in b..(b + τ), lagNoetherDiffTerm τ L ξ2 η2 u s) = 0 :=
    (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
      rw [Set.uIcc_of_le (by linarith)] at hs
      exact hP0 s fun h ↦ by linarith [hs.1, h.2]).trans intervalIntegral.integral_zero
  have hShift : (∫ t in a..b, lagNoetherDiffTerm τ L ξ2 η2 u (t + τ)) =
      ∫ t in a..b, lagNoetherDiffTerm τ L ξ2 η2 u t := by
    rw [intervalIntegral.integral_comp_add_right]
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hP.intervalIntegrable (μ := MeasureTheory.volume) a b)
      (hP.intervalIntegrable (μ := MeasureTheory.volume) b (b + τ))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hP.intervalIntegrable (μ := MeasureTheory.volume) a (a + τ))
      (hP.intervalIntegrable (μ := MeasureTheory.volume) (a + τ) (b + τ))
    linarith
  have hiP : IntervalIntegrable (lagNoetherDiffTerm τ L ξ2 η2 u) MeasureTheory.volume a b :=
    hP.intervalIntegrable a b
  have hiPs : IntervalIntegrable (fun t ↦ lagNoetherDiffTerm τ L ξ2 η2 u (t + τ))
      MeasureTheory.volume a b :=
    (hP.comp (continuous_id.add continuous_const)).intervalIntegrable a b
  have hIntP : (∫ t in a..b,
      (lagNoetherDiffTerm τ L ξ2 η2 u t - lagNoetherDiffTerm τ L ξ2 η2 u (t + τ))) = 0 := by
    rw [intervalIntegral.integral_sub hiP hiPs, hShift, sub_self]
  rw [intervalIntegral.integral_congr fun t _ ↦
      lagrangian_noether_identity_of_contDiff τ L ξ2 η2 u t hL hξ2 hη2 hu,
    intervalIntegral.integral_add ((hExt.intervalIntegrable a b).add (hdC.intervalIntegrable a b))
      (hiP.sub hiPs),
    intervalIntegral.integral_add (hExt.intervalIntegrable a b) (hdC.intervalIntegrable a b),
    hIntC, hIntP, add_zero, add_zero]
  exact intervalIntegral.integral_congr fun t _ ↦ lagrangianLocalExtremal_def τ L ξ2 η2 u t

private theorem eq_zero_on_Ioo_iff_integral_mul_eq_zero {a b α β : ℝ}
    (ha : a ≤ α) (_hαβ : α < β) (hb : β ≤ b) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioo α β)) :
    (∀ t ∈ Set.Ioo α β, g t = 0) ↔
      ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → tsupport ψ ⊆ Set.Ioo α β → ∫ t in a..b, ψ t * g t = 0 := by
  refine ⟨fun hZero ψ _ hψU ↦ (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t _ ↦ ?_
      ).trans intervalIntegral.integral_zero, fun hInt t₀ ht₀ ↦ ?_⟩
  · by_cases ht : t ∈ Set.Ioo α β
    · rw [hZero t ht, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ ht (hψU h)), zero_mul]
  · have htest : ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Set.Ioo α β →
        ∫ x, ψ x • g x = 0 := fun ψ hψ _ hψU ↦ by
      have h1 : ∫ x in a..b, ψ x • g x = 0 := by simpa only [smul_eq_mul] using hInt ψ hψ hψU
      rw [intervalIntegral.integral_of_le (by linarith [ht₀.1, ht₀.2])] at h1
      rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_, h1]
      have hx' : x ∉ Set.Ioo α β := fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hx' (hψU h)), zero_smul]
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq (f := g) (g := 0)
      ((MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr
        (isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
          (hg.locallyIntegrableOn measurableSet_Ioo) htest)) isOpen_Ioo hg continuousOn_const ht₀

/-- Fundamental-lemma characterization of $\delta L / \delta u = 0$ on $(a, b - \tau)$. -/
theorem elsgoltsOperator_eq_zero_on_iff_integral_mul_eq_zero {τ a b : ℝ} (hτ : 0 < τ)
    (hab : a + τ < b) {L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hg : ContinuousOn (elsgoltsOperator τ L u) (Set.Ioo a (b - τ))) :
    (∀ t ∈ Set.Ioo a (b - τ), elsgoltsOperator τ L u t = 0) ↔ ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η →
      tsupport η ⊆ Set.Ioo a (b - τ) → ∫ t in a..b, η t * elsgoltsOperator τ L u t = 0 :=
  eq_zero_on_Ioo_iff_integral_mul_eq_zero le_rfl (by linarith [hab]) (by linarith [hτ]) hg

/-- Fundamental-lemma characterization of $\delta L / \delta t = 0$ on $(a, b - \tau)$. -/
theorem lagrangianHorizontalVar_eq_zero_on_iff_integral_mul_eq_zero {τ a b : ℝ} (hτ : 0 < τ)
    (hab : a + τ < b) {L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hg : ContinuousOn (lagrangianHorizontalVar τ L u) (Set.Ioo a (b - τ))) :
    (∀ t ∈ Set.Ioo a (b - τ), lagrangianHorizontalVar τ L u t = 0) ↔
      ∀ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ → tsupport ξ ⊆ Set.Ioo a (b - τ) →
        ∫ t in a..b, ξ t * lagrangianHorizontalVar τ L u t = 0 :=
  eq_zero_on_Ioo_iff_integral_mul_eq_zero le_rfl (by linarith [hab]) (by linarith [hτ]) hg

/-- **Group-orbit local extremal stationarity characterization** (Subsection 5.2, Eqs.
`(5.11)`–`(5.13)`): $\xi(\delta L / \delta t) + \eta(\delta L / \delta u) = 0$ on
$(a, b - \tau)$ iff integrated variations along $(\varphi\xi, \varphi\eta)$ vanish. -/
theorem lagrangianLocalExtremal_eq_zero_on_iff_orbit_variation {τ a b : ℝ} (hτ : 0 < τ)
    (hab : a + τ < b) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ)
    (hL : ContDiff ℝ 2 (uncurry6 L)) (hξ : ContDiff ℝ 1 (uncurry2 ξ))
    (hη : ContDiff ℝ 1 (uncurry2 η)) (hu : ContDiff ℝ 2 u) :
    (∀ t ∈ Set.Ioo a (b - τ), lagrangianLocalExtremal τ L ξ η u t = 0) ↔
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Set.Ioo a (b - τ) → ∫ t in a..b,
        lagInvarianceLHS τ L (fun s v ↦ φ s * ξ s v) (fun s v ↦ φ s * η s v) u t = 0 := by
  have hu1 := hu.of_le one_le_two
  have hXi1 := contDiff_lagXi hξ hu1; have hEta1 := contDiff_lagEta hη hu1
  have hExt_cont : Continuous (lagrangianLocalExtremal τ L ξ η u) := by
    rw [show lagrangianLocalExtremal τ L ξ η u = fun t ↦
        lagXi ξ u t * lagrangianHorizontalVar τ L u t + lagEta η u t * elsgoltsOperator τ L u t
      from funext fun t ↦ by rw [lagrangianLocalExtremal_def, lagXi_apply, lagEta_apply]]
    exact (hXi1.continuous.mul (continuous_lagrangianHorizontalVar_of_contDiff τ hL hu)).add
      (hEta1.continuous.mul (continuous_elsgoltsOperator_of_contDiff τ hL hu))
  rw [eq_zero_on_Ioo_iff_integral_mul_eq_zero (a := a) (b := b)
    le_rfl (by linarith [hab]) (by linarith [hτ]) hExt_cont.continuousOn]
  have hEqLHS : ∀ (φ : ℝ → ℝ) (t : ℝ),
      lagInvarianceLHS τ L (fun s v ↦ φ s * ξ s v) (fun s v ↦ φ s * η s v) u t =
        lagInvarianceLHS τ L (fun s _ ↦ φ s * lagXi ξ u s) (fun s _ ↦ φ s * lagEta η u s) u t := by
    intro φ t
    have h1 : lagXi (fun s v ↦ φ s * ξ s v) u = lagXi (fun s _ ↦ φ s * lagXi ξ u s) u :=
      funext fun _ ↦ by simp
    have h2 : lagEta (fun s v ↦ φ s * η s v) u = lagEta (fun s _ ↦ φ s * lagEta η u s) u :=
      funext fun _ ↦ by simp
    rw [lagInvarianceLHS_def, lagInvarianceLHS_def, lagProlongedX_def, lagProlongedX_def,
      lagZeta1_def, lagZeta1_def, lagZeta1_def, lagZeta1_def, h1, h2]
  refine forall_congr' fun φ ↦ imp_congr_right fun hφ ↦ imp_congr_right fun hφU ↦ ?_
  simp_rw [hEqLHS φ]
  rw [delay_variational_integral_identity hτ hab L u
    (fun s ↦ φ s * lagXi ξ u s) (fun s ↦ φ s * lagEta η u s) hL hu
    ((hφ.of_le (by norm_num)).mul hXi1) ((hφ.of_le (by norm_num)).mul hEta1)
    (fun t ht ↦ by rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ ht (hφU hm)), zero_mul])
    (fun t ht ↦ by rw [image_eq_zero_of_notMem_tsupport (fun hm ↦ ht (hφU hm)), zero_mul]),
    show (∫ t in a..b, φ t * lagrangianLocalExtremal τ L ξ η u t) =
      ∫ t in a..b, (φ t * lagXi ξ u t * lagrangianHorizontalVar τ L u t +
        φ t * lagEta η u t * elsgoltsOperator τ L u t) from
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [lagrangianLocalExtremal_def, lagXi_apply, lagEta_apply]; ring]

/-- **Vertical-variation stationarity characterization** (Subsection 5.2, Eq. `(5.9)`): for $C^2$
$L, u$, $\delta L / \delta u = 0$ on $(a, b - \tau)$ iff $\int_a^b X_{(0, \eta)} L\,dt = 0$
for all smooth $\eta$ supported in $(a, b - \tau)$. -/
theorem elsgoltsOperator_eq_zero_on_iff_vertical_variation {τ a b : ℝ}
    (hτ : 0 < τ) (hab : a + τ < b) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ)
    (hL : ContDiff ℝ 2 (uncurry6 L)) (hu : ContDiff ℝ 2 u) :
    (∀ t ∈ Set.Ioo a (b - τ), elsgoltsOperator τ L u t = 0) ↔
      ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → tsupport η ⊆ Set.Ioo a (b - τ) →
        ∫ t in a..b, lagInvarianceLHS τ L (fun _ _ ↦ 0) (fun s _ ↦ η s) u t = 0 := by
  have h := lagrangianLocalExtremal_eq_zero_on_iff_orbit_variation hτ hab L
    (fun _ _ ↦ 0) (fun _ _ ↦ 1) u hL contDiff_const contDiff_const hu
  simpa only [lagrangianLocalExtremal_zero_xi, one_mul, mul_zero, mul_one] using h

/-- **Horizontal-variation stationarity characterization** (Subsection 5.2, Eq. `(5.10)`): for
$C^2$ $L, u$, $\delta L / \delta t = 0$ on $(a, b - \tau)$ iff
$\int_a^b (X_{(\xi, 0)} L + L\,D(\xi))\,dt = 0$ for all smooth $\xi$ supported in
$(a, b - \tau)$. -/
theorem lagrangianHorizontalVar_eq_zero_on_iff_horizontal_variation {τ a b : ℝ}
    (hτ : 0 < τ) (hab : a + τ < b) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ)
    (hL : ContDiff ℝ 2 (uncurry6 L)) (hu : ContDiff ℝ 2 u) :
    (∀ t ∈ Set.Ioo a (b - τ), lagrangianHorizontalVar τ L u t = 0) ↔
      ∀ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ → tsupport ξ ⊆ Set.Ioo a (b - τ) →
        ∫ t in a..b, lagInvarianceLHS τ L (fun s _ ↦ ξ s) (fun _ _ ↦ 0) u t = 0 := by
  have h := lagrangianLocalExtremal_eq_zero_on_iff_orbit_variation hτ hab L
    (fun _ _ ↦ 1) (fun _ _ ↦ 0) u hL contDiff_const contDiff_const hu
  simpa only [lagrangianLocalExtremal_zero_eta, one_mul, mul_zero, mul_one] using h

end Papers.arxiv_2510_25391
end

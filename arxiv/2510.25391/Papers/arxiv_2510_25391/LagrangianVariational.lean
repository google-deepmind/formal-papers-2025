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

public import PaperLib.Analysis.Variational.NullLagrangian
public import Papers.arxiv_2510_25391.LiePointSymmetries
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Lagrangian Variational Operators and Invariance of Delay Functionals

This module formalizes Subsections 5.1–5.3 of Section 5 ("Lagrangian approach for DODEs") of
Dorodnitsyn, Kozlov, and Meleshko, *Symmetry Approach to Integration of Ordinary Differential
Equations with Retarded Argument* (`arXiv:2510.25391v3`), under standard Lean axioms. Noether's
operator identity, Noether-type theorems, and the integral first-variation stationarity
equivalences deduced from Noether's identity are proved in
`Papers.arxiv_2510_25391.LagrangianNoether`, and the delay oscillator example (Subsection 5.5)
is formalized in `Papers.arxiv_2510_25391.LagrangianOscillator`.

## Main declarations

* Subsection 5.1 (ODE case — Euler–Lagrange and Du Bois-Reymond equations):
  `odeActionFunctional`, `odeActionFunctional_eq_lagrangianAction`, `odeLagPartialT`,
  `odeLagPartialU`, `odeLagPartialDu`, `odeEulerLagrange`,
  `odeEulerLagrange_eq_neg_eulerLagrange1D`, `isActionStationary_iff_odeEulerLagrange_eq_zero`,
  `odeDuBoisReymond`, `ode_duBoisReymond_eq_neg_mul_eulerLagrange`,
  `ode_duBoisReymond_eq_zero_iff_eulerLagrange_eq_zero`.
* Subsection 5.2 (Variational operators for delay functionals):
  `lagPartialT`, `lagPartialTMinus`, `lagPartialU`, `lagPartialUMinus`, `lagPartialDu`,
  `lagPartialDuMinus`, `IsNondegenerateDelayLagrangian`, `evalLag`, `evalLag_add_delay`,
  `delayActionFunctional`, `elsgoltsOperator`, `lagrangianHorizontalVar`,
  `lagrangianLocalExtremal`.
* Subsection 5.3 (Invariance of delay functionals):
  `lagXi`, `lagEta`, `lagZeta1`, `lagZeta1_eq_prolongationZeta1`, `lagProlongedX`,
  `lagInvarianceLHS`, `lagTransformedTime`, `lagTransformedState`, `lagTransformedVel`,
  `lagTransformedActionDensity`, `hasDerivAt_lagTransformedVel_zero`,
  `lagrangian_action_variation_hasDerivAt`, `lagrangian_invariance_iff`,
  `hasDerivAt_integral_lagTransformedActionDensity_zero`, `lagrangian_integral_invariance_iff`.

## Source correspondence

* Subsection 5.1: `odeActionFunctional`, `odeActionFunctional_eq_lagrangianAction`,
  `odeEulerLagrange`, `isActionStationary_iff_odeEulerLagrange_eq_zero`, `odeDuBoisReymond`,
  `ode_duBoisReymond_eq_neg_mul_eulerLagrange`,
  `ode_duBoisReymond_eq_zero_iff_eulerLagrange_eq_zero`.
* Subsection 5.2 (`\label{local_extremal}`, Eq. `(5.6)`): `IsNondegenerateDelayLagrangian`,
  `evalLag`, `delayActionFunctional`,
  `elsgoltsOperator`, `lagrangianHorizontalVar`, `lagrangianLocalExtremal`.
* Subsection 5.3: `lagTransformedTime`,
  `lagTransformedState`, `lagTransformedVel`, `lagTransformedActionDensity`,
  `hasDerivAt_lagTransformedVel_zero`, `lagrangian_action_variation_hasDerivAt`,
  `lagrangian_invariance_iff`, `lagrangian_integral_invariance_iff`.

## Formalization Notes

None in Subsections 5.1–5.3.
-/

public section

open scoped ContDiff Topology

namespace Papers.arxiv_2510_25391

/-! ### Subsection 5.1: ODE Case — Euler–Lagrange and Du Bois-Reymond Equations -/

/-- The first-order ODE action functional $\mathcal{L}[u] = \int_a^b L(t, u(t), \dot{u}(t))\,dt$. -/
noncomputable def odeActionFunctional (L : ℝ → ℝ → ℝ → ℝ) (a b : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, L t (u t) (deriv u t)

theorem odeActionFunctional_def (L : ℝ → ℝ → ℝ → ℝ) (a b : ℝ) (u : ℝ → ℝ) :
    odeActionFunctional L a b u = ∫ t in a..b, L t (u t) (deriv u t) := by rfl

@[simp, grind =]
theorem odeActionFunctional_same (L : ℝ → ℝ → ℝ → ℝ) (a : ℝ) (u : ℝ → ℝ) :
    odeActionFunctional L a a u = 0 := intervalIntegral.integral_same

/-- Agreement of `odeActionFunctional` with `TauCeti.lagrangianAction`. -/
theorem odeActionFunctional_eq_lagrangianAction (L : ℝ → ℝ → ℝ → ℝ) (a b : ℝ) (u : ℝ → ℝ) :
    odeActionFunctional L a b u = TauCeti.lagrangianAction (fun t pv ↦ L t pv.1 pv.2) u a b := by
  rw [odeActionFunctional_def, TauCeti.lagrangianAction_def]

/-- Partial derivative $\partial L / \partial t$ of an ODE Lagrangian $L(t, u, \dot{u})$. -/
noncomputable def odeLagPartialT (L : ℝ → ℝ → ℝ → ℝ) (t u du : ℝ) : ℝ :=
  deriv (fun s ↦ L s u du) t

theorem odeLagPartialT_def (L : ℝ → ℝ → ℝ → ℝ) (t u du : ℝ) :
    odeLagPartialT L t u du = deriv (fun s ↦ L s u du) t := by rfl

/-- Partial derivative $\partial L / \partial u$ of an ODE Lagrangian $L(t, u, \dot{u})$. -/
noncomputable def odeLagPartialU (L : ℝ → ℝ → ℝ → ℝ) (t u du : ℝ) : ℝ :=
  deriv (fun s ↦ L t s du) u

theorem odeLagPartialU_def (L : ℝ → ℝ → ℝ → ℝ) (t u du : ℝ) :
    odeLagPartialU L t u du = deriv (fun s ↦ L t s du) u := by rfl

/-- Partial derivative $\partial L / \partial \dot{u}$ of an ODE Lagrangian $L(t, u, \dot{u})$. -/
noncomputable def odeLagPartialDu (L : ℝ → ℝ → ℝ → ℝ) (t u du : ℝ) : ℝ :=
  deriv (fun s ↦ L t u s) du

theorem odeLagPartialDu_def (L : ℝ → ℝ → ℝ → ℝ) (t u du : ℝ) :
    odeLagPartialDu L t u du = deriv (fun s ↦ L t u s) du := by rfl

/-- The Euler–Lagrange variational expression
$\delta L / \delta u = \partial L / \partial u - D(\partial L / \partial \dot{u})$ along $u$. -/
noncomputable def odeEulerLagrange (L : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  odeLagPartialU L t (u t) (deriv u t) - deriv (fun s ↦ odeLagPartialDu L s (u s) (deriv u s)) t

theorem odeEulerLagrange_def (L : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    odeEulerLagrange L u t = odeLagPartialU L t (u t) (deriv u t) -
      deriv (fun s ↦ odeLagPartialDu L s (u s) (deriv u s)) t := by rfl

/-- Relationship between `odeEulerLagrange` (using $\partial_u L - D(\partial_{\dot{u}} L)$) and
`TauCeti.eulerLagrange1D` (using $D(\partial_{\dot{u}} L) - \partial_u L$). -/
theorem odeEulerLagrange_eq_neg_eulerLagrange1D (L : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    odeEulerLagrange L u t =
      - TauCeti.eulerLagrange1D (fun z : ℝ × ℝ × ℝ ↦ L z.2.2 z.2.1 z.1) u t := by
  rw [odeEulerLagrange_def, TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def,
    odeLagPartialU_def]
  have hmom : (fun s ↦ odeLagPartialDu L s (u s) (deriv u s)) =
      TauCeti.lagrangianMomentum (fun z : ℝ × ℝ × ℝ ↦ L z.2.2 z.2.1 z.1) u := by
    ext s
    rw [odeLagPartialDu_def, TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
  rw [hmom]; ring

/-- Variational stationarity (`TauCeti.IsActionStationary`) of the ODE action functional on
$[a, b]$ is equivalent to the vanishing of `odeEulerLagrange L u` on the open interval between $a$
and $b$. -/
theorem isActionStationary_iff_odeEulerLagrange_eq_zero {n : WithTop ℕ∞}
    (hn : 2 ≤ n) (hn' : n ≤ ∞) {L : ℝ → ℝ → ℝ → ℝ} {u : ℝ → ℝ} {a b : ℝ}
    (hu : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ n u t)
    (hL : ∀ t ∈ Set.uIcc a b,
      ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ L z.1 z.2.1 z.2.2) (t, u t, deriv u t)) :
    TauCeti.IsActionStationary n (fun t pv ↦ L t pv.1 pv.2) u a b ↔
      ∀ t ∈ Set.uIoo a b, odeEulerLagrange L u t = 0 := by
  have hstat := TauCeti.isActionStationary_iff_eulerLagrange1D hn hn'
    (L := fun z : ℝ × ℝ × ℝ ↦ L z.2.2 z.2.1 z.1) hu hL
  refine hstat.trans ⟨fun h t ht ↦ ?_, fun h t ht ↦ ?_⟩
  · rw [odeEulerLagrange_eq_neg_eulerLagrange1D, h t ht, neg_zero]
  · have h0 := h t ht
    rw [odeEulerLagrange_eq_neg_eulerLagrange1D, neg_eq_zero] at h0
    exact h0

/-- The Du Bois-Reymond horizontal variational expression
$\delta L / \delta t = \partial L / \partial t + D(\dot{u}\,\partial L / \partial \dot{u} - L)$
along $u$. -/
noncomputable def odeDuBoisReymond (L : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  odeLagPartialT L t (u t) (deriv u t) +
    deriv (fun s ↦ deriv u s * odeLagPartialDu L s (u s) (deriv u s) - L s (u s) (deriv u s)) t

theorem odeDuBoisReymond_def (L : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    odeDuBoisReymond L u t = odeLagPartialT L t (u t) (deriv u t) +
      deriv (fun s ↦ deriv u s * odeLagPartialDu L s (u s) (deriv u s) -
        L s (u s) (deriv u s)) t := by rfl

/-- Proportionality $\delta L / \delta t = -\dot{u}\,(\delta L / \delta u)$ of the Du Bois-Reymond
and Euler–Lagrange variational expressions for a jointly differentiable ODE Lagrangian $L$. -/
theorem ode_duBoisReymond_eq_neg_mul_eulerLagrange (L : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hu : DifferentiableAt ℝ u t) (hdu : DifferentiableAt ℝ (deriv u) t)
    (hL : DifferentiableAt ℝ (uncurry3 L) ![t, u t, deriv u t])
    (hLdu : DifferentiableAt ℝ (fun s ↦ odeLagPartialDu L s (u s) (deriv u s)) t) :
    odeDuBoisReymond L u t = - deriv u t * odeEulerLagrange L u t := by
  let γ : Fin 3 → ℝ → ℝ := fun i s ↦ ![s, u s, deriv u s] i
  let γ' : Fin 3 → ℝ := ![1, deriv u t, deriv (deriv u) t]
  have hx0 : (fun i ↦ γ i t) = ![t, u t, deriv u t] := by ext i; fin_cases i <;> rfl
  have hγ : ∀ i : Fin 3, HasDerivAt (γ i) (γ' i) t := fun i ↦ by
    fin_cases i
    · dsimp only [γ, γ']; exact hasDerivAt_id t
    · dsimp only [γ, γ']; exact hu.hasDerivAt
    · dsimp only [γ, γ']; exact hdu.hasDerivAt
  have hchain : HasDerivAt (fun s ↦ L s (u s) (deriv u s))
      (odeLagPartialT L t (u t) (deriv u t) + deriv u t * odeLagPartialU L t (u t) (deriv u t) +
        deriv (deriv u) t * odeLagPartialDu L t (u t) (deriv u t)) t := by
    refine (hasDerivAt_comp_fin (hx0.symm ▸ hL) hγ).congr_deriv ?_
    rw [Fin.sum_univ_three, hx0]
    have h0 : (fun s ↦ uncurry3 L (Function.update ![t, u t, deriv u t] 0 s)) =
        fun s ↦ L s (u t) (deriv u t) := by ext s; simp
    have h1 : (fun s ↦ uncurry3 L (Function.update ![t, u t, deriv u t] 1 s)) =
        fun s ↦ L t s (deriv u t) := by ext s; simp
    have h2 : (fun s ↦ uncurry3 L (Function.update ![t, u t, deriv u t] 2 s)) =
        fun s ↦ L t (u t) s := by ext s; simp
    simp only [γ, γ', h0, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [← odeLagPartialT_def, ← odeLagPartialU_def, ← odeLagPartialDu_def]; ring
  have hsub : HasDerivAt
      (fun s ↦ deriv u s * odeLagPartialDu L s (u s) (deriv u s) - L s (u s) (deriv u s)) _ t :=
    (hdu.hasDerivAt.mul hLdu.hasDerivAt).sub hchain
  rw [odeDuBoisReymond_def, odeEulerLagrange_def, hsub.deriv]; ring

/-- Along a trajectory with $\dot{u}(t) \neq 0$, the Du Bois-Reymond equation $\delta L / \delta t =
0$ is equivalent to the Euler–Lagrange equation $\delta L / \delta u = 0$. -/
theorem ode_duBoisReymond_eq_zero_iff_eulerLagrange_eq_zero (L : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hu : DifferentiableAt ℝ u t) (hdu : DifferentiableAt ℝ (deriv u) t)
    (hL : DifferentiableAt ℝ (uncurry3 L) ![t, u t, deriv u t])
    (hLdu : DifferentiableAt ℝ (fun s ↦ odeLagPartialDu L s (u s) (deriv u s)) t)
    (hvel : deriv u t ≠ 0) :
    odeDuBoisReymond L u t = 0 ↔ odeEulerLagrange L u t = 0 := by
  rw [ode_duBoisReymond_eq_neg_mul_eulerLagrange L u t hu hdu hL hLdu]; simp [hvel]

/-! ### Subsection 5.2: Variational Operators for Delay Functionals -/

/-- Partial derivative $\partial L / \partial t$ of $L(t, t^-, u, u^-, \dot{u}, \dot{u}^-)$. -/
noncomputable def lagPartialT (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (t tm u um du dum : ℝ) : ℝ := deriv (fun s ↦ L s tm u um du dum) t
theorem lagPartialT_def (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t tm u um du dum : ℝ) :
    lagPartialT L t tm u um du dum = deriv (fun s ↦ L s tm u um du dum) t := by rfl

/-- Partial derivative $\partial L / \partial t^-$ of $L(t, t^-, u, u^-, \dot{u}, \dot{u}^-)$. -/
noncomputable def lagPartialTMinus (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (t tm u um du dum : ℝ) : ℝ := deriv (fun s ↦ L t s u um du dum) tm
theorem lagPartialTMinus_def (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t tm u um du dum : ℝ) :
    lagPartialTMinus L t tm u um du dum = deriv (fun s ↦ L t s u um du dum) tm := by rfl

/-- Partial derivative $\partial L / \partial u$ of $L(t, t^-, u, u^-, \dot{u}, \dot{u}^-)$. -/
noncomputable def lagPartialU (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (t tm u um du dum : ℝ) : ℝ := deriv (fun s ↦ L t tm s um du dum) u
theorem lagPartialU_def (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t tm u um du dum : ℝ) :
    lagPartialU L t tm u um du dum = deriv (fun s ↦ L t tm s um du dum) u := by rfl

/-- Partial derivative $\partial L / \partial u^-$ of $L(t, t^-, u, u^-, \dot{u}, \dot{u}^-)$. -/
noncomputable def lagPartialUMinus (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (t tm u um du dum : ℝ) : ℝ := deriv (fun s ↦ L t tm u s du dum) um
theorem lagPartialUMinus_def (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t tm u um du dum : ℝ) :
    lagPartialUMinus L t tm u um du dum = deriv (fun s ↦ L t tm u s du dum) um := by rfl

/-- Partial derivative $\partial L / \partial \dot{u}$ of
$L(t, t^-, u, u^-, \dot{u}, \dot{u}^-)$. -/
noncomputable def lagPartialDu (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (t tm u um du dum : ℝ) : ℝ := deriv (fun s ↦ L t tm u um s dum) du
theorem lagPartialDu_def (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t tm u um du dum : ℝ) :
    lagPartialDu L t tm u um du dum = deriv (fun s ↦ L t tm u um s dum) du := by rfl

/-- Partial derivative $\partial L / \partial \dot{u}^-$ of
$L(t, t^-, u, u^-, \dot{u}, \dot{u}^-)$. -/
noncomputable def lagPartialDuMinus (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (t tm u um du dum : ℝ) : ℝ := deriv (fun s ↦ L t tm u um du s) dum
theorem lagPartialDuMinus_def (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t tm u um du dum : ℝ) :
    lagPartialDuMinus L t tm u um du dum = deriv (fun s ↦ L t tm u um du s) dum := by rfl

/-- Coordinate update derivatives of `uncurry6 L` expressed via the six partial derivative
operators `lagPartial*`. -/
theorem uncurry6_update_vec (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) :
    let x : Fin 6 → ℝ := ![a₀, a₁, a₂, a₃, a₄, a₅]
    deriv (fun s ↦ uncurry6 L (Function.update x 0 s)) (x 0) =
        lagPartialT L a₀ a₁ a₂ a₃ a₄ a₅ ∧
      deriv (fun s ↦ uncurry6 L (Function.update x 1 s)) (x 1) =
        lagPartialTMinus L a₀ a₁ a₂ a₃ a₄ a₅ ∧
      deriv (fun s ↦ uncurry6 L (Function.update x 2 s)) (x 2) =
        lagPartialU L a₀ a₁ a₂ a₃ a₄ a₅ ∧
      deriv (fun s ↦ uncurry6 L (Function.update x 3 s)) (x 3) =
        lagPartialUMinus L a₀ a₁ a₂ a₃ a₄ a₅ ∧
      deriv (fun s ↦ uncurry6 L (Function.update x 4 s)) (x 4) =
        lagPartialDu L a₀ a₁ a₂ a₃ a₄ a₅ ∧
      deriv (fun s ↦ uncurry6 L (Function.update x 5 s)) (x 5) =
        lagPartialDuMinus L a₀ a₁ a₂ a₃ a₄ a₅ := by
  intro x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lagPartialT_def]; exact congrArg (deriv · a₀) (funext fun s ↦ by simp [x])
  · rw [lagPartialTMinus_def]; exact congrArg (deriv · a₁) (funext fun s ↦ by simp [x])
  · rw [lagPartialU_def]; exact congrArg (deriv · a₂) (funext fun s ↦ by simp [x])
  · rw [lagPartialUMinus_def]; exact congrArg (deriv · a₃) (funext fun s ↦ by simp [x])
  · rw [lagPartialDu_def]; exact congrArg (deriv · a₄) (funext fun s ↦ by simp [x])
  · rw [lagPartialDuMinus_def]; exact congrArg (deriv · a₅) (funext fun s ↦ by simp [x])

/-- Nondegeneracy condition $(\partial L / \partial u)^2 + (\partial L / \partial \dot{u})^2
\not\equiv 0$ and $(\partial L / \partial u^-)^2 + (\partial L / \partial \dot{u}^-)^2 \not\equiv 0$
for a first-order delay Lagrangian $L$. -/
def IsNondegenerateDelayLagrangian (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  (∃ t tm u um du dum,
      lagPartialU L t tm u um du dum ^ 2 + lagPartialDu L t tm u um du dum ^ 2 ≠ 0) ∧
    (∃ t tm u um du dum,
      lagPartialUMinus L t tm u um du dum ^ 2 + lagPartialDuMinus L t tm u um du dum ^ 2 ≠ 0)

theorem isNondegenerateDelayLagrangian_def (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsNondegenerateDelayLagrangian L =
      ((∃ t tm u um du dum,
          lagPartialU L t tm u um du dum ^ 2 + lagPartialDu L t tm u um du dum ^ 2 ≠ 0) ∧
        (∃ t tm u um du dum,
          lagPartialUMinus L t tm u um du dum ^ 2 +
            lagPartialDuMinus L t tm u um du dum ^ 2 ≠ 0)) := by rfl

@[simp, grind =]
theorem isNondegenerateDelayLagrangian_iff (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) :
    IsNondegenerateDelayLagrangian L ↔
      (∃ t tm u um du dum,
          lagPartialU L t tm u um du dum ^ 2 + lagPartialDu L t tm u um du dum ^ 2 ≠ 0) ∧
        (∃ t tm u um du dum,
          lagPartialUMinus L t tm u um du dum ^ 2 +
            lagPartialDuMinus L t tm u um du dum ^ 2 ≠ 0) := by rfl

/-- Evaluation $L(t, t - \tau, u(t), u(t - \tau), \dot{u}(t), \dot{u}(t - \tau))$ of a six-argument
delay function along $u$ with constant delay $\tau$. -/
noncomputable def evalLag (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℝ → ℝ) (t : ℝ) : ℝ := L t (t - τ) (u t) (u (t - τ)) (deriv u t) (deriv u (t - τ))

theorem evalLag_def (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    evalLag τ L u t = L t (t - τ) (u t) (u (t - τ)) (deriv u t) (deriv u (t - τ)) := by rfl

/-- Forward-shifted evaluation $(S_+ L)(t) = L(t + \tau, t, u^+, u, \dot{u}^+, \dot{u})$. -/
@[simp, grind =]
theorem evalLag_add_delay (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    evalLag τ L u (t + τ) = L (t + τ) t (u (t + τ)) (u t) (deriv u (t + τ)) (deriv u t) := by
  simp [evalLag]

/-- The constant-delay action functional
$\mathcal{L}[u] = \int_a^b L(t, t - \tau, u(t), u(t - \tau), \dot{u}(t), \dot{u}(t - \tau))\,dt$. -/
noncomputable def delayActionFunctional (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (a b : ℝ) (u : ℝ → ℝ) : ℝ := ∫ t in a..b, evalLag τ L u t

theorem delayActionFunctional_def (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (a b : ℝ) (u : ℝ → ℝ) : delayActionFunctional τ L a b u = ∫ t in a..b, evalLag τ L u t := by rfl

@[simp, grind =]
theorem delayActionFunctional_same (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (a : ℝ) (u : ℝ → ℝ) : delayActionFunctional τ L a a u = 0 := intervalIntegral.integral_same

/-- The vertical variational operator (Elsgolts operator)
$\delta L / \delta u = \partial L / \partial u + \partial L^+ / \partial u -
D(\partial L / \partial \dot{u} + \partial L^+ / \partial \dot{u})$. -/
noncomputable def elsgoltsOperator (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  evalLag τ (lagPartialU L) u t + evalLag τ (lagPartialUMinus L) u (t + τ) -
    deriv (fun s ↦ evalLag τ (lagPartialDu L) u s + evalLag τ (lagPartialDuMinus L) u (s + τ)) t

theorem elsgoltsOperator_def (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    elsgoltsOperator τ L u t =
      evalLag τ (lagPartialU L) u t + evalLag τ (lagPartialUMinus L) u (t + τ) -
        deriv (fun s ↦ evalLag τ (lagPartialDu L) u s +
          evalLag τ (lagPartialDuMinus L) u (s + τ)) t := by rfl

/-- The horizontal variational operator
$\delta L / \delta t = \partial L / \partial t + \partial L^+ / \partial t +
D(\dot{u}(\partial L / \partial \dot{u} + \partial L^+ / \partial \dot{u}) - L)$. -/
noncomputable def lagrangianHorizontalVar (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  evalLag τ (lagPartialT L) u t + evalLag τ (lagPartialTMinus L) u (t + τ) +
    deriv (fun s ↦
      deriv u s * (evalLag τ (lagPartialDu L) u s + evalLag τ (lagPartialDuMinus L) u (s + τ)) -
        evalLag τ L u s) t

theorem lagrangianHorizontalVar_def (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℝ → ℝ) (t : ℝ) :
    lagrangianHorizontalVar τ L u t =
      evalLag τ (lagPartialT L) u t + evalLag τ (lagPartialTMinus L) u (t + τ) +
        deriv (fun s ↦
          deriv u s * (evalLag τ (lagPartialDu L) u s +
            evalLag τ (lagPartialDuMinus L) u (s + τ)) - evalLag τ L u s) t := by rfl

/-- The symmetry-adapted local extremal expression
$\xi(t, u(t))\,(\delta L / \delta t)(t) + \eta(t, u(t))\,(\delta L / \delta u)(t)$. -/
noncomputable def lagrangianLocalExtremal (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  ξ t (u t) * lagrangianHorizontalVar τ L u t + η t (u t) * elsgoltsOperator τ L u t

theorem lagrangianLocalExtremal_def (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagrangianLocalExtremal τ L ξ η u t =
      ξ t (u t) * lagrangianHorizontalVar τ L u t + η t (u t) * elsgoltsOperator τ L u t := by rfl

@[simp, grind =]
theorem lagrangianLocalExtremal_zero_xi (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagrangianLocalExtremal τ L (fun _ _ ↦ 0) η u t = η t (u t) * elsgoltsOperator τ L u t := by
  simp [lagrangianLocalExtremal]

@[simp, grind =]
theorem lagrangianLocalExtremal_zero_eta (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagrangianLocalExtremal τ L ξ (fun _ _ ↦ 0) u t =
      ξ t (u t) * lagrangianHorizontalVar τ L u t := by
  simp [lagrangianLocalExtremal]

/-! ### Subsection 5.3: Invariance of Delay Functionals -/

/-- Time-component generator coefficient $\xi(t, u(t))$ along $u$. -/
def lagXi (ξ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ := ξ t (u t)
theorem lagXi_def (ξ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) : lagXi ξ u = fun t ↦ ξ t (u t) := by rfl
@[simp, grind =] theorem lagXi_apply (ξ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagXi ξ u t = ξ t (u t) := by rfl
@[simp] theorem lagXi_const (c : ℝ) (u : ℝ → ℝ) : lagXi (fun _ _ ↦ c) u = fun _ ↦ c := by rfl

/-- State-component generator coefficient $\eta(t, u(t))$ along $u$. -/
def lagEta (η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ := η t (u t)
theorem lagEta_def (η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) : lagEta η u = fun t ↦ η t (u t) := by rfl
@[simp, grind =] theorem lagEta_apply (η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagEta η u t = η t (u t) := by rfl
@[simp] theorem lagEta_const (c : ℝ) (u : ℝ → ℝ) : lagEta (fun _ _ ↦ c) u = fun _ ↦ c := by rfl

/-- First-order prolongation coefficient $\zeta_1(t) = D(\eta)(t) - \dot{u}(t)\,D(\xi)(t)$ along
$u$. -/
noncomputable def lagZeta1 (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (lagEta η u) t - deriv u t * deriv (lagXi ξ u) t

theorem lagZeta1_def (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagZeta1 ξ η u t = deriv (lagEta η u) t - deriv u t * deriv (lagXi ξ u) t := by rfl

/-- Agreement between the trajectory-evaluated prolongation `lagZeta1` and the formal jet
prolongation `prolongationZeta1`. -/
theorem lagZeta1_eq_prolongationZeta1 (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hξ : DifferentiableAt ℝ (uncurry2 ξ) ![t, u t])
    (hη : DifferentiableAt ℝ (uncurry2 η) ![t, u t])
    (hu : DifferentiableAt ℝ u t) :
    lagZeta1 ξ η u t = prolongationZeta1 ξ η t (u t) (deriv u t) := by
  rw [lagZeta1_def, lagXi_def, lagEta_def]
  exact (prolongationZeta1_eq_deriv ξ η u t hξ hη hu).symm

/-- Prolonged generator action $X L$ on a first-order delay Lagrangian $L$ along $u$. -/
noncomputable def lagProlongedX (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  lagXi ξ u t * evalLag τ (lagPartialT L) u t +
    lagXi ξ u (t - τ) * evalLag τ (lagPartialTMinus L) u t +
    lagEta η u t * evalLag τ (lagPartialU L) u t +
    lagEta η u (t - τ) * evalLag τ (lagPartialUMinus L) u t +
    lagZeta1 ξ η u t * evalLag τ (lagPartialDu L) u t +
    lagZeta1 ξ η u (t - τ) * evalLag τ (lagPartialDuMinus L) u t

theorem lagProlongedX_def (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagProlongedX τ L ξ η u t =
      lagXi ξ u t * evalLag τ (lagPartialT L) u t +
        lagXi ξ u (t - τ) * evalLag τ (lagPartialTMinus L) u t +
        lagEta η u t * evalLag τ (lagPartialU L) u t +
        lagEta η u (t - τ) * evalLag τ (lagPartialUMinus L) u t +
        lagZeta1 ξ η u t * evalLag τ (lagPartialDu L) u t +
        lagZeta1 ξ η u (t - τ) * evalLag τ (lagPartialDuMinus L) u t := by rfl

/-- Infinitesimal invariance expression $X L + L\,D(\xi)$ for a delay Lagrangian $L$ along $u$. -/
noncomputable def lagInvarianceLHS (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  lagProlongedX τ L ξ η u t + evalLag τ L u t * deriv (lagXi ξ u) t

theorem lagInvarianceLHS_def (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagInvarianceLHS τ L ξ η u t =
      lagProlongedX τ L ξ η u t + evalLag τ L u t * deriv (lagXi ξ u) t := by rfl

/-- Transformed independent variable $f_a(t) = F(a, t, u(t))$ along $u$. -/
def lagTransformedTime (F : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (a t : ℝ) : ℝ := F a t (u t)
theorem lagTransformedTime_def (F : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (a : ℝ) :
    lagTransformedTime F u a = fun t ↦ F a t (u t) := by rfl
@[simp, grind =] theorem lagTransformedTime_apply (F : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (a t : ℝ) :
    lagTransformedTime F u a t = F a t (u t) := by rfl

/-- Transformed dependent variable $g_a(t) = G(a, t, u(t))$ along $u$. -/
def lagTransformedState (G : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (a t : ℝ) : ℝ := G a t (u t)
theorem lagTransformedState_def (G : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (a : ℝ) :
    lagTransformedState G u a = fun t ↦ G a t (u t) := by rfl
@[simp, grind =] theorem lagTransformedState_apply (G : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (a t : ℝ) :
    lagTransformedState G u a t = G a t (u t) := by rfl

/-- Transformed first derivative $\dot{g}_a(t) = D(g_a)(t) / D(f_a)(t)$ along $u$. -/
noncomputable def lagTransformedVel (F G : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (a t : ℝ) : ℝ :=
  deriv (lagTransformedState G u a) t / deriv (lagTransformedTime F u a) t
theorem lagTransformedVel_def (F G : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (a : ℝ) :
    lagTransformedVel F G u a =
      fun t ↦ deriv (lagTransformedState G u a) t / deriv (lagTransformedTime F u a) t := by rfl
@[simp, grind =] theorem lagTransformedVel_apply (F G : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (a t : ℝ) :
    lagTransformedVel F G u a t =
      deriv (lagTransformedState G u a) t / deriv (lagTransformedTime F u a) t := by rfl

/-- Transformed elementary action density
$L(f_a(t), f_a(t - \tau), g_a(t), g_a(t - \tau), \dot{g}_a(t), \dot{g}_a(t - \tau))\,D(f_a)(t)$. -/
noncomputable def lagTransformedActionDensity (τ : ℝ)
    (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (F G : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (a t : ℝ) : ℝ :=
  L (lagTransformedTime F u a t) (lagTransformedTime F u a (t - τ))
    (lagTransformedState G u a t) (lagTransformedState G u a (t - τ))
    (lagTransformedVel F G u a t) (lagTransformedVel F G u a (t - τ)) *
    deriv (lagTransformedTime F u a) t

theorem lagTransformedActionDensity_def (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (F G : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (a t : ℝ) :
    lagTransformedActionDensity τ L F G u a t =
      L (lagTransformedTime F u a t) (lagTransformedTime F u a (t - τ))
        (lagTransformedState G u a t) (lagTransformedState G u a (t - τ))
        (lagTransformedVel F G u a t) (lagTransformedVel F G u a (t - τ)) *
        deriv (lagTransformedTime F u a) t := by rfl

private theorem hasDerivAt_deriv_swap (Φ : ℝ → ℝ → ℝ)
    (hΦ : ContDiff ℝ 2 (Function.uncurry Φ)) (a₀ t₀ : ℝ) :
    HasDerivAt (fun a ↦ deriv (Φ a) t₀) (deriv (fun s ↦ deriv (fun a ↦ Φ a s) a₀) t₀) a₀ := by
  have hcont : ContDiffWithinAt ℝ (minSmoothness ℝ 2) (Function.uncurry Φ)
      (Set.univ ×ˢ Set.univ) (a₀, t₀) := by
    rw [Set.univ_prod_univ, contDiffWithinAt_univ, minSmoothness_of_isRCLikeNormedField]
    exact hΦ.contDiffAt
  have hslice := TauCeti.hasDerivAt_fderivWithin_slice hcont uniqueDiffOn_univ (by simp)
    (Set.mem_univ t₀)
  simp only [fderivWithin_univ, Function.uncurry_apply_pair] at hslice
  simpa only [ContinuousLinearMap.map_zero, add_zero, fderiv_apply_one_eq_deriv] using
    hslice.clm_apply (hasDerivAt_const a₀ (1 : ℝ))

private theorem contDiff_two_uncurry_comp_traj (H : ℝ → ℝ → ℝ → ℝ) {u : ℝ → ℝ}
    (hH : ContDiff ℝ 2 (uncurry3 H)) (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 2 (Function.uncurry (fun a t ↦ H a t (u t))) := by
  have hmap : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ (![p.1, p.2, u p.2] : Fin 3 → ℝ)) :=
    contDiff_pi.mpr fun i ↦ by
      fin_cases i
      · exact contDiff_fst
      · exact contDiff_snd
      · exact hu.comp contDiff_snd
  exact hH.comp hmap

/-- For a $C^2$ one-parameter point transformation $(F, G)$ reducing to the identity at $a = 0$
with generator $(\xi, \eta)$, the transformed slope $\dot{g}_a(t)$ along a $C^2$ trajectory $u$ has
group-parameter derivative $\zeta_1(t) = D(\eta)(t) - \dot{u}(t) D(\xi)(t)$ at $a = 0$. -/
theorem hasDerivAt_lagTransformedVel_zero
    (F G : ℝ → ℝ → ℝ → ℝ) (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hF : ContDiff ℝ 2 (uncurry3 F)) (hG : ContDiff ℝ 2 (uncurry3 G))
    (hu : ContDiff ℝ 2 u) (hF0 : ∀ s v, F 0 s v = s) (hG0 : ∀ s v, G 0 s v = v)
    (hF_gen : ∀ s v, HasDerivAt (fun a ↦ F a s v) (ξ s v) 0)
    (hG_gen : ∀ s v, HasDerivAt (fun a ↦ G a s v) (η s v) 0) :
    HasDerivAt (fun a ↦ lagTransformedVel F G u a t) (lagZeta1 ξ η u t) 0 := by
  have hF_swap := hasDerivAt_deriv_swap (lagTransformedTime F u)
    (contDiff_two_uncurry_comp_traj F hF hu) 0 t
  have hG_swap := hasDerivAt_deriv_swap (lagTransformedState G u)
    (contDiff_two_uncurry_comp_traj G hG hu) 0 t
  have hXi_eq : (fun s ↦ deriv (fun a ↦ lagTransformedTime F u a s) 0) = lagXi ξ u :=
    funext fun s ↦ (hF_gen s (u s)).deriv
  have hEta_eq : (fun s ↦ deriv (fun a ↦ lagTransformedState G u a s) 0) = lagEta η u :=
    funext fun s ↦ (hG_gen s (u s)).deriv
  rw [hXi_eq] at hF_swap; rw [hEta_eq] at hG_swap
  have hF0_eq : lagTransformedTime F u 0 = id := funext fun s ↦ by simp [hF0]
  have hG0_eq : lagTransformedState G u 0 = u := funext fun s ↦ by simp [hG0]
  have hdf0 : deriv (lagTransformedTime F u 0) t = 1 := by rw [hF0_eq, deriv_id]
  have hdg0 : deriv (lagTransformedState G u 0) t = deriv u t := by rw [hG0_eq]
  simp only [lagTransformedVel_apply]
  refine (hG_swap.div hF_swap (by rw [hdf0]; exact one_ne_zero)).congr_deriv ?_
  rw [hdf0, hdg0, lagZeta1_def]; ring

/-- Under a $C^2$ one-parameter point transformation $(F, G)$ reducing to the identity at $a = 0$
with generator $(\xi, \eta)$, the transformed elementary action density along a $C^2$ trajectory
$u$ has group-parameter derivative $X L + L\,D(\xi)$ at $a = 0$. -/
theorem lagrangian_action_variation_hasDerivAt (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (F G : ℝ → ℝ → ℝ → ℝ) (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hF : ContDiff ℝ 2 (uncurry3 F)) (hG : ContDiff ℝ 2 (uncurry3 G)) (hu : ContDiff ℝ 2 u)
    (hL : DifferentiableAt ℝ (uncurry6 L)
      ![t, t - τ, u t, u (t - τ), deriv u t, deriv u (t - τ)])
    (hF0 : ∀ s v, F 0 s v = s) (hG0 : ∀ s v, G 0 s v = v)
    (hF_gen : ∀ s v, HasDerivAt (fun a ↦ F a s v) (ξ s v) 0)
    (hG_gen : ∀ s v, HasDerivAt (fun a ↦ G a s v) (η s v) 0) :
    HasDerivAt (fun a ↦ lagTransformedActionDensity τ L F G u a t)
      (lagInvarianceLHS τ L ξ η u t) 0 := by
  let γ : Fin 6 → ℝ → ℝ := fun i a ↦
    ![lagTransformedTime F u a t, lagTransformedTime F u a (t - τ),
      lagTransformedState G u a t, lagTransformedState G u a (t - τ),
      lagTransformedVel F G u a t, lagTransformedVel F G u a (t - τ)] i
  let γ' : Fin 6 → ℝ :=
    ![lagXi ξ u t, lagXi ξ u (t - τ), lagEta η u t, lagEta η u (t - τ),
      lagZeta1 ξ η u t, lagZeta1 ξ η u (t - τ)]
  have hF0_eq : lagTransformedTime F u 0 = id := funext fun s ↦ by simp [hF0]
  have hG0_eq : lagTransformedState G u 0 = u := funext fun s ↦ by simp [hG0]
  have hvel0 : ∀ s, lagTransformedVel F G u 0 s = deriv u s := fun s ↦ by
    rw [lagTransformedVel_apply, hF0_eq, hG0_eq, deriv_id, div_one]
  have hx0 : (fun i ↦ γ i 0) = ![t, t - τ, u t, u (t - τ), deriv u t, deriv u (t - τ)] := by
    ext i; fin_cases i
    · dsimp only [γ]; simp [hF0]
    · dsimp only [γ]; simp [hF0]
    · dsimp only [γ]; simp [hG0]
    · dsimp only [γ]; simp [hG0]
    · exact hvel0 t
    · exact hvel0 (t - τ)
  have hγ : ∀ i : Fin 6, HasDerivAt (γ i) (γ' i) 0 := fun i ↦ by
    fin_cases i
    · dsimp only [γ, γ']; simp only [lagTransformedTime_apply, lagXi_apply]; exact hF_gen t (u t)
    · dsimp only [γ, γ']; simp only [lagTransformedTime_apply, lagXi_apply]
      exact hF_gen (t - τ) (u (t - τ))
    · dsimp only [γ, γ']; simp only [lagTransformedState_apply, lagEta_apply]; exact hG_gen t (u t)
    · dsimp only [γ, γ']; simp only [lagTransformedState_apply, lagEta_apply]
      exact hG_gen (t - τ) (u (t - τ))
    · exact hasDerivAt_lagTransformedVel_zero F G ξ η u t hF hG hu hF0 hG0 hF_gen hG_gen
    · exact hasDerivAt_lagTransformedVel_zero F G ξ η u (t - τ) hF hG hu hF0 hG0 hF_gen hG_gen
  have hL_comp : HasDerivAt
      (fun a ↦ L (lagTransformedTime F u a t) (lagTransformedTime F u a (t - τ))
        (lagTransformedState G u a t) (lagTransformedState G u a (t - τ))
        (lagTransformedVel F G u a t) (lagTransformedVel F G u a (t - τ)))
      (lagProlongedX τ L ξ η u t) 0 := by
    refine (hasDerivAt_comp_fin (hx0.symm ▸ hL) hγ).congr_deriv ?_
    have hx0' : ∀ i, γ i 0 = ![t, t - τ, u t, u (t - τ), deriv u t, deriv u (t - τ)] i :=
      congr_fun hx0
    simp_rw [hx0, hx0']
    obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5⟩ :=
      uncurry6_update_vec L t (t - τ) (u t) (u (t - τ)) (deriv u t) (deriv u (t - τ))
    rw [Fin.sum_univ_six, hp0, hp1, hp2, hp3, hp4, hp5, lagProlongedX_def]
    simp only [γ', evalLag_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hF_swap := hasDerivAt_deriv_swap (lagTransformedTime F u)
    (contDiff_two_uncurry_comp_traj F hF hu) 0 t
  have hXi_eq : (fun s ↦ deriv (fun a ↦ lagTransformedTime F u a s) 0) = lagXi ξ u :=
    funext fun s ↦ (hF_gen s (u s)).deriv
  rw [hXi_eq] at hF_swap
  have hdf0 : deriv (lagTransformedTime F u 0) t = 1 := by rw [hF0_eq, deriv_id]
  have hL0 : L (lagTransformedTime F u 0 t) (lagTransformedTime F u 0 (t - τ))
      (lagTransformedState G u 0 t) (lagTransformedState G u 0 (t - τ))
      (lagTransformedVel F G u 0 t) (lagTransformedVel F G u 0 (t - τ)) = evalLag τ L u t := by
    rw [lagTransformedTime_apply, lagTransformedTime_apply, lagTransformedState_apply,
      lagTransformedState_apply, hF0, hF0, hG0, hG0, hvel0, hvel0, evalLag_def]
  have hmul := hL_comp.mul hF_swap
  rw [hL0, hdf0, mul_one, ← lagInvarianceLHS_def] at hmul
  exact hmul.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun a ↦ lagTransformedActionDensity_def τ L F G u a t)

/-- Infinitesimal invariance criterion for the elementary delay action density: the group-parameter
derivative at $a = 0$ vanishes if and only if $X L + L\,D(\xi) = 0$. -/
theorem lagrangian_invariance_iff (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (F G : ℝ → ℝ → ℝ → ℝ) (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hF : ContDiff ℝ 2 (uncurry3 F)) (hG : ContDiff ℝ 2 (uncurry3 G)) (hu : ContDiff ℝ 2 u)
    (hL : DifferentiableAt ℝ (uncurry6 L)
      ![t, t - τ, u t, u (t - τ), deriv u t, deriv u (t - τ)])
    (hF0 : ∀ s v, F 0 s v = s) (hG0 : ∀ s v, G 0 s v = v)
    (hF_gen : ∀ s v, HasDerivAt (fun a ↦ F a s v) (ξ s v) 0)
    (hG_gen : ∀ s v, HasDerivAt (fun a ↦ G a s v) (η s v) 0) :
    deriv (fun a ↦ lagTransformedActionDensity τ L F G u a t) 0 = 0 ↔
      lagInvarianceLHS τ L ξ η u t = 0 := by
  rw [(lagrangian_action_variation_hasDerivAt τ L F G ξ η u t
    hF hG hu hL hF0 hG0 hF_gen hG_gen).deriv]

private theorem contDiff_one_deriv_transformed (H : ℝ → ℝ → ℝ → ℝ) {u : ℝ → ℝ}
    (hH : ContDiff ℝ 2 (uncurry3 H)) (hu : ContDiff ℝ 2 u) :
    ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ deriv (fun s ↦ H z.1 s (u s)) z.2) := by
  set Ψ : ℝ × ℝ → ℝ := Function.uncurry (fun a s ↦ H a s (u s))
  have hΨ : ContDiff ℝ 2 Ψ := contDiff_two_uncurry_comp_traj H hH hu
  have hEq : (fun z : ℝ × ℝ ↦ deriv (fun s ↦ H z.1 s (u s)) z.2) =
      fun z : ℝ × ℝ ↦ fderiv ℝ Ψ z (0, 1) :=
    funext fun ⟨a, s⟩ ↦ (TauCeti.hasDerivAt_timeSlice_uncurry
      (hΨ.differentiable two_ne_zero (a, s))).deriv
  rw [hEq]; exact (hΨ.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const

private theorem contDiffAt_one_transformedActionDensity
    (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (F G : ℝ → ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hF : ContDiff ℝ 2 (uncurry3 F)) (hG : ContDiff ℝ 2 (uncurry3 G))
    (hu : ContDiff ℝ 2 u) (hL : ContDiff ℝ 1 (uncurry6 L)) (hF0 : ∀ s v, F 0 s v = s) :
    ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦ lagTransformedActionDensity τ L F G u z.1 z.2) (0, t) := by
  have hF_c1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ lagTransformedTime F u z.1 z.2) := by
    rw [show (fun z : ℝ × ℝ ↦ lagTransformedTime F u z.1 z.2) =
      Function.uncurry (fun a s ↦ F a s (u s)) from funext fun ⟨a, s⟩ ↦ lagTransformedTime_apply ..]
    exact (contDiff_two_uncurry_comp_traj F hF hu).of_le one_le_two
  have hG_c1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ lagTransformedState G u z.1 z.2) := by
    rw [show (fun z : ℝ × ℝ ↦ lagTransformedState G u z.1 z.2) =
      Function.uncurry (fun a s ↦ G a s (u s)) from
      funext fun ⟨a, s⟩ ↦ lagTransformedState_apply ..]
    exact (contDiff_two_uncurry_comp_traj G hG hu).of_le one_le_two
  have hdF : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ deriv (lagTransformedTime F u z.1) z.2) := by
    rw [show (fun z : ℝ × ℝ ↦ deriv (lagTransformedTime F u z.1) z.2) =
      fun z : ℝ × ℝ ↦ deriv (fun s ↦ F z.1 s (u s)) z.2 from
      funext fun z ↦ by rw [lagTransformedTime_def]]
    exact contDiff_one_deriv_transformed F hF hu
  have hdG : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ deriv (lagTransformedState G u z.1) z.2) := by
    rw [show (fun z : ℝ × ℝ ↦ deriv (lagTransformedState G u z.1) z.2) =
      fun z : ℝ × ℝ ↦ deriv (fun s ↦ G z.1 s (u s)) z.2 from
      funext fun z ↦ by rw [lagTransformedState_def]]
    exact contDiff_one_deriv_transformed G hG hu
  have hF0_eq : lagTransformedTime F u 0 = id := funext fun s ↦ by simp [hF0]
  have hdf0 : ∀ s, deriv (lagTransformedTime F u 0) s = 1 := fun s ↦ by rw [hF0_eq, deriv_id]
  have hvel_at : ∀ s, ContDiffAt ℝ 1
      (fun z : ℝ × ℝ ↦ lagTransformedVel F G u z.1 z.2) (0, s) := fun s ↦
    (hdG.contDiffAt.div hdF.contDiffAt (by simp [hdf0 s])).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ lagTransformedVel_apply F G u z.1 z.2)
  have hshift : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ (z.1, z.2 - τ)) :=
    contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)
  have hvel_shift : ContDiffAt ℝ 1
      (fun z : ℝ × ℝ ↦ lagTransformedVel F G u z.1 (z.2 - τ)) (0, t) :=
    ContDiffAt.comp (g := fun z : ℝ × ℝ ↦ lagTransformedVel F G u z.1 z.2)
      (0, t) (hvel_at (t - τ)) hshift.contDiffAt
  have hjet : ContDiffAt ℝ 1 (fun z : ℝ × ℝ ↦
      (![lagTransformedTime F u z.1 z.2, lagTransformedTime F u z.1 (z.2 - τ),
        lagTransformedState G u z.1 z.2, lagTransformedState G u z.1 (z.2 - τ),
        lagTransformedVel F G u z.1 z.2, lagTransformedVel F G u z.1 (z.2 - τ)] : Fin 6 → ℝ))
      (0, t) := contDiffAt_pi.mpr fun i ↦ by
    fin_cases i
    · exact hF_c1.contDiffAt
    · exact (hF_c1.comp hshift).contDiffAt
    · exact hG_c1.contDiffAt
    · exact (hG_c1.comp hshift).contDiffAt
    · exact hvel_at t
    · exact hvel_shift
  exact ((hL.contDiffAt.comp (0, t) hjet).mul hdF.contDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ lagTransformedActionDensity_def τ L F G u z.1 z.2)

/-- Differentiation under the integral sign at $a = 0$ for the transformed delay action functional
on $[t_1, t_2]$: its derivative equals $\int_{t_1}^{t_2} (X L + L\,D(\xi))\,dt$. -/
theorem hasDerivAt_integral_lagTransformedActionDensity_zero
    (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (F G : ℝ → ℝ → ℝ → ℝ) (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t₁ t₂ : ℝ)
    (hF : ContDiff ℝ 2 (uncurry3 F)) (hG : ContDiff ℝ 2 (uncurry3 G))
    (hu : ContDiff ℝ 2 u) (hL : ContDiff ℝ 1 (uncurry6 L))
    (hF0 : ∀ s v, F 0 s v = s) (hG0 : ∀ s v, G 0 s v = v)
    (hF_gen : ∀ s v, HasDerivAt (fun a ↦ F a s v) (ξ s v) 0)
    (hG_gen : ∀ s v, HasDerivAt (fun a ↦ G a s v) (η s v) 0) :
    HasDerivAt (fun a ↦ ∫ t in t₁..t₂, lagTransformedActionDensity τ L F G u a t)
      (∫ t in t₁..t₂, lagInvarianceLHS τ L ξ η u t) 0 := by
  set H : ℝ × ℝ → ℝ := fun z ↦ lagTransformedActionDensity τ L F G u z.1 z.2
  have hH_at : ∀ t : ℝ, ContDiffAt ℝ 1 H (0, t) := fun t ↦
    contDiffAt_one_transformedActionDensity τ L F G u t hF hG hu hL hF0
  set W : Set (ℝ × ℝ) := {z | ContDiffAt ℝ 1 H z}
  have hWo : IsOpen W := isOpen_iff_mem_nhds.2 fun z hz ↦ hz.eventually (by simp)
  have hHon : ContDiffOn ℝ 1 H W := fun z hz ↦ (hz : ContDiffAt ℝ 1 H z).contDiffWithinAt
  have hH_slice : ∀ t : ℝ, fderiv ℝ H (0, t) (1, 0) = lagInvarianceLHS τ L ξ η u t := fun t ↦ by
    have hp := hasDerivAt_parameterCurve ((hH_at t).differentiableAt one_ne_zero)
    rw [timeFDeriv_apply] at hp
    exact hp.unique (lagrangian_action_variation_hasDerivAt τ L F G ξ η u t hF hG hu
      (hL.differentiable one_ne_zero _) hF0 hG0 hF_gen hG_gen)
  obtain ⟨-, hd⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hWo hHon (x₀ := 0)
    (a := t₁) (b := t₂) (by rintro ⟨a, t⟩ ⟨rfl, _⟩; exact hH_at t)
  exact hd.congr_deriv (intervalIntegral.integral_congr fun t _ ↦ hH_slice t)

/-- Infinitesimal invariance criterion for the integral delay action functional: under a $C^2$
one-parameter point transformation $(F, G)$ reducing to the identity at $a = 0$ with generator
$(\xi, \eta)$, a $C^1$ delay Lagrangian $L$, and a $C^2$ trajectory $u$, the group-parameter
derivative at $a = 0$ of the transformed action integral vanishes on every compact interval
$[t_1, t_2]$ if and only if $X L + L\,D(\xi) = 0$ holds pointwise for all $t \in \mathbb{R}$. -/
theorem lagrangian_integral_invariance_iff (τ : ℝ) (L : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (F G : ℝ → ℝ → ℝ → ℝ) (ξ η : ℝ → ℝ → ℝ) (u : ℝ → ℝ)
    (hF : ContDiff ℝ 2 (uncurry3 F)) (hG : ContDiff ℝ 2 (uncurry3 G))
    (hu : ContDiff ℝ 2 u) (hL : ContDiff ℝ 1 (uncurry6 L))
    (hF0 : ∀ s v, F 0 s v = s) (hG0 : ∀ s v, G 0 s v = v)
    (hF_gen : ∀ s v, HasDerivAt (fun a ↦ F a s v) (ξ s v) 0)
    (hG_gen : ∀ s v, HasDerivAt (fun a ↦ G a s v) (η s v) 0) :
    (∀ t₁ t₂ : ℝ, t₁ ≤ t₂ →
        deriv (fun a ↦ ∫ t in t₁..t₂, lagTransformedActionDensity τ L F G u a t) 0 = 0) ↔
      ∀ t : ℝ, lagInvarianceLHS τ L ξ η u t = 0 := by
  set H : ℝ × ℝ → ℝ := fun z ↦ lagTransformedActionDensity τ L F G u z.1 z.2
  have hH_at : ∀ t : ℝ, ContDiffAt ℝ 1 H (0, t) := fun t ↦
    contDiffAt_one_transformedActionDensity τ L F G u t hF hG hu hL hF0
  set W : Set (ℝ × ℝ) := {z | ContDiffAt ℝ 1 H z}
  have hWo : IsOpen W := isOpen_iff_mem_nhds.2 fun z hz ↦ hz.eventually (by simp)
  have hHon : ContDiffOn ℝ 1 H W := fun z hz ↦ (hz : ContDiffAt ℝ 1 H z).contDiffWithinAt
  have hH_slice : ∀ t : ℝ, fderiv ℝ H (0, t) (1, 0) = lagInvarianceLHS τ L ξ η u t := fun t ↦ by
    have hp := hasDerivAt_parameterCurve ((hH_at t).differentiableAt one_ne_zero)
    rw [timeFDeriv_apply] at hp
    exact hp.unique (lagrangian_action_variation_hasDerivAt τ L F G ξ η u t hF hG hu
      (hL.differentiable one_ne_zero _) hF0 hG0 hF_gen hG_gen)
  have hIntDeriv := fun t₁ t₂ ↦ hasDerivAt_integral_lagTransformedActionDensity_zero τ L F G ξ η u
    t₁ t₂ hF hG hu hL hF0 hG0 hF_gen hG_gen
  constructor
  · intro hZero t
    have hg_cont : Continuous (lagInvarianceLHS τ L ξ η u) :=
      (((hHon.continuousOn_fderiv_of_isOpen hWo le_rfl).clm_apply
        continuousOn_const).comp_continuous (continuous_const.prodMk continuous_id) hH_at).congr
        hH_slice
    have hprim : (fun x : ℝ ↦ ∫ s in (0 : ℝ)..x, lagInvarianceLHS τ L ξ η u s) = fun _ ↦ 0 := by
      ext x; rcases le_total 0 x with hx | hx
      · have h1 := hZero 0 x hx; rwa [(hIntDeriv 0 x).deriv] at h1
      · rw [intervalIntegral.integral_symm x 0]
        have h1 := hZero x 0 hx; rw [(hIntDeriv x 0).deriv] at h1; rw [h1, neg_zero]
    have hftc := intervalIntegral.deriv_integral_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 t)) hg_cont.continuousAt
    rw [hprim, deriv_const] at hftc; exact hftc.symm
  · intro hZero t₁ t₂ _; rw [(hIntDeriv t₁ t₂).deriv]; simp [hZero]

end Papers.arxiv_2510_25391
end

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
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hamiltonian Variational Operators and Delay Legendre Transformation

Formalizes Subsections 6.1–6.3 of Dorodnitsyn, Kozlov, and Meleshko (`arXiv:2510.25391v3`) under
standard Lean axioms.

## Main declarations

* Subsection 6.1: `odeHamActionFunctional`, `IsOdeCanonicalHamSolution`, `odeHamVarP`, `odeHamVarQ`,
  `odeHamVarT`, `odeHamVarT_eq_of_differentiableAt`, `odeLegendreHamiltonian`,
  `odeHamVar_eq_zero_iff_eulerLagrange`, `phaseSpaceGenerator`, `legendre_momentum_not_point_map`.
* Subsection 6.2: `hamPartialT`–`hamPartialPMinus`, `uncurry6_hamPartial_vec`, `evalHam`,
  `hamTilde`, `delayHamActionFunctional`, `hamVarP`, `hamVarQ`, `hamVarT`, `hamLocalExtremal`,
  `IsDelayCanonicalHamSolution`, `delay_canonical_not_implies_hamVarT_eq_zero`.
* Subsection 6.3: `delayLegendreHamiltonian`, `hamPartialP_delayLegendreHamiltonian`–
  `hamPartialTMinus_delayLegendreHamiltonian`, `IsShiftCompatibleMomentum`, `quadDelayLagrangian`,
  `elsgoltsOperator_quadDelayLagrangian`, `quadDelay_legendre_momentum_iff`,
  `quadDelayHamiltonian`, `quadDelayHamiltonian_eq_delayLegendreHamiltonian`,
  `elsgoltsOperator_eq_zero_of_quadDelay_canonical`, `quadDelay_canonical_iff_elsgolts`,
  `isDelayCanonicalHamSolution_quadDelayHamiltonian_iff`.

## Source correspondence

* Subsections 6.1–6.3.

## Formalization Notes

None in Subsections 6.1–6.3.
-/

public section
open scoped ContDiff
namespace Papers.arxiv_2510_25391

private theorem hasDerivAt_update_comp {n : ℕ} {Φ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hΦ : DifferentiableAt ℝ Φ x) (i : Fin n) :
    HasDerivAt (fun s ↦ Φ (Function.update x i s))
      (deriv (fun s ↦ Φ (Function.update x i s)) (x i)) (x i) :=
  (((Function.update_eq_self i x).symm ▸ hΦ).comp (x i)
    (hasDerivAt_update x i (x i)).differentiableAt).hasDerivAt
private theorem hasDerivAt_update_coord {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) :
    HasDerivAt (fun s ↦ Function.update x i s j) (if j = i then 1 else 0) (x i) := by
  split_ifs with hji
  · subst hji; exact (hasDerivAt_id' (x j)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ Function.update_self j s x)
  · exact (hasDerivAt_const (x i) (x j)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ Function.update_of_ne hji s x)
private theorem hasDerivAt_uncurry3_comp (F : ℝ → ℝ → ℝ → ℝ) (g₀ g₁ g₂ : ℝ → ℝ)
    (g₀' g₁' g₂' s₀ : ℝ) (hF : DifferentiableAt ℝ (uncurry3 F) ![g₀ s₀, g₁ s₀, g₂ s₀])
    (h₀ : HasDerivAt g₀ g₀' s₀) (h₁ : HasDerivAt g₁ g₁' s₀) (h₂ : HasDerivAt g₂ g₂' s₀) :
    HasDerivAt (fun s ↦ F (g₀ s) (g₁ s) (g₂ s))
      (deriv (fun r ↦ F r (g₁ s₀) (g₂ s₀)) (g₀ s₀) * g₀' +
        deriv (fun r ↦ F (g₀ s₀) r (g₂ s₀)) (g₁ s₀) * g₁' +
        deriv (fun r ↦ F (g₀ s₀) (g₁ s₀) r) (g₂ s₀) * g₂') s₀ := by
  set x₀ : Fin 3 → ℝ := ![g₀ s₀, g₁ s₀, g₂ s₀]
  let γ : Fin 3 → ℝ → ℝ := fun i s ↦ ![g₀ s, g₁ s, g₂ s] i
  have hx0 : (fun i ↦ γ i s₀) = x₀ := by ext i; fin_cases i <;> rfl
  have hγ : ∀ i : Fin 3, HasDerivAt (γ i) (![g₀', g₁', g₂'] i) s₀ := fun i ↦ by
    fin_cases i <;> [exact h₀; exact h₁; exact h₂]
  refine (hasDerivAt_comp_fin (hx0.symm ▸ hF) hγ).congr_deriv ?_
  rw [Fin.sum_univ_three, hx0,
    show (fun r ↦ uncurry3 F (Function.update x₀ 0 r)) = fun r ↦ F r (g₁ s₀) (g₂ s₀) by
      ext r; simp [x₀],
    show (fun r ↦ uncurry3 F (Function.update x₀ 1 r)) = fun r ↦ F (g₀ s₀) r (g₂ s₀) by
      ext r; simp [x₀],
    show (fun r ↦ uncurry3 F (Function.update x₀ 2 r)) = fun r ↦ F (g₀ s₀) (g₁ s₀) r by
      ext r; simp [x₀]]
  simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
private theorem deriv_quad_poly (a b c x : ℝ) :
    deriv (fun s : ℝ ↦ a * s ^ 2 + b * s + c) x = 2 * a * x + b := by
  rw [((((hasDerivAt_pow 2 x).const_mul a).fun_add ((hasDerivAt_id' x).const_mul b)).fun_add
    (hasDerivAt_const x c)).deriv]; norm_num; ring
private theorem hasDerivAt_comp_sub_const {g : ℝ → ℝ} {g' : ℝ} (t τ : ℝ)
    (hg : HasDerivAt g g' (t - τ)) : HasDerivAt (fun s ↦ g (s - τ)) g' t :=
  (HasDerivAt.comp t hg ((hasDerivAt_id' t).sub_const τ)).congr_deriv (mul_one g')
private theorem hasDerivAt_comp_add_const {g : ℝ → ℝ} {g' : ℝ} (t τ : ℝ)
    (hg : HasDerivAt g g' (t + τ)) : HasDerivAt (fun s ↦ g (s + τ)) g' t :=
  (HasDerivAt.comp t hg ((hasDerivAt_id' t).add_const τ)).congr_deriv (mul_one g')

/-! ### Subsection 6.1: ODE Case — The Canonical Hamiltonian Equations -/

section OdeHamiltonian
variable (H : ℝ → ℝ → ℝ → ℝ)

/-- Partial derivative $\partial H / \partial t$ of an ODE Hamiltonian $H(t, q, p)$. -/
noncomputable def odeHamPartialT (t q p : ℝ) : ℝ := deriv (fun s ↦ H s q p) t
theorem odeHamPartialT_def (t q p) : odeHamPartialT H t q p = deriv (fun s ↦ H s q p) t := by rfl
/-- Partial derivative $\partial H / \partial q$ of an ODE Hamiltonian $H(t, q, p)$. -/
noncomputable def odeHamPartialQ (t q p : ℝ) : ℝ := deriv (fun s ↦ H t s p) q
theorem odeHamPartialQ_def (t q p) : odeHamPartialQ H t q p = deriv (fun s ↦ H t s p) q := by rfl
/-- Partial derivative $\partial H / \partial p$ of an ODE Hamiltonian $H(t, q, p)$. -/
noncomputable def odeHamPartialP (t q p : ℝ) : ℝ := deriv (fun s ↦ H t q s) p
theorem odeHamPartialP_def (t q p) : odeHamPartialP H t q p = deriv (fun s ↦ H t q s) p := by rfl
/-- Phase-space action integrand $\tilde{H}(t) = p(t)\,\dot{q}(t) - H(t, q(t), p(t))$. -/
noncomputable def odeHamTilde (q p : ℝ → ℝ) (t : ℝ) : ℝ := p t * deriv q t - H t (q t) (p t)
theorem odeHamTilde_def (q p t) : odeHamTilde H q p t = p t * deriv q t - H t (q t) (p t) := by rfl
/-- Phase-space Hamiltonian action $\mathcal{H}[q, p] = \int_a^b (p\dot{q} - H(t, q, p))\,dt$. -/
noncomputable def odeHamActionFunctional (a b : ℝ) (q p : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, (p t * deriv q t - H t (q t) (p t))
theorem odeHamActionFunctional_def (a b q p) :
    odeHamActionFunctional H a b q p = ∫ t in a..b, (p t * deriv q t - H t (q t) (p t)) := by rfl
@[simp, grind =] theorem odeHamActionFunctional_same (a q p) :
    odeHamActionFunctional H a a q p = 0 := intervalIntegral.integral_same
/-- Predicate that $(q, p)$ solves $\dot{q} = \partial_p H$ and $\dot{p} = -\partial_q H$. -/
def IsOdeCanonicalHamSolution (q p : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, deriv q t = odeHamPartialP H t (q t) (p t) ∧ deriv p t = - odeHamPartialQ H t (q t) (p t)
@[simp, grind =] theorem isOdeCanonicalHamSolution_iff (q p) :
    IsOdeCanonicalHamSolution H q p ↔ ∀ t : ℝ,
      deriv q t = odeHamPartialP H t (q t) (p t) ∧
        deriv p t = - odeHamPartialQ H t (q t) (p t) := by rfl
/-- Momentum variational expression $\delta \tilde{H} / \delta p = \dot{q} - \partial_p H$. -/
noncomputable def odeHamVarP (q p : ℝ → ℝ) (t : ℝ) : ℝ := deriv q t - odeHamPartialP H t (q t) (p t)
theorem odeHamVarP_def (q p t) : odeHamVarP H q p t = deriv q t - odeHamPartialP H t (q t) (p t) :=
  by rfl
/-- Coordinate variational expression $\delta \tilde{H} / \delta q = -\dot{p} - \partial_q H$. -/
noncomputable def odeHamVarQ (q p : ℝ → ℝ) (t : ℝ) : ℝ :=
  - deriv p t - odeHamPartialQ H t (q t) (p t)
theorem odeHamVarQ_def (q p t) :
    odeHamVarQ H q p t = - deriv p t - odeHamPartialQ H t (q t) (p t) := by rfl
/-- Equivalence of `IsOdeCanonicalHamSolution` with vanishing of `odeHamVarP` and `odeHamVarQ`. -/
theorem isOdeCanonicalHamSolution_iff_odeHamVar_eq_zero (q p : ℝ → ℝ) :
    IsOdeCanonicalHamSolution H q p ↔
      ∀ t : ℝ, odeHamVarP H q p t = 0 ∧ odeHamVarQ H q p t = 0 := by
  simp only [isOdeCanonicalHamSolution_iff, odeHamVarP_def, odeHamVarQ_def]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- Horizontal variational expression $\delta \tilde{H} / \delta t = D(H) - \partial_t H$. -/
noncomputable def odeHamVarT (q p : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ H s (q s) (p s)) t - odeHamPartialT H t (q t) (p t)
theorem odeHamVarT_def (q p t) :
    odeHamVarT H q p t = deriv (fun s ↦ H s (q s) (p s)) t - odeHamPartialT H t (q t) (p t) := by
  rfl
/-- Chain-rule identity $\delta \tilde{H} / \delta t = (\delta \tilde{H} / \delta p)\,\partial_q H
- (\delta \tilde{H} / \delta q)\,\partial_p H$ along differentiable trajectories. -/
theorem odeHamVarT_eq_of_differentiableAt (q p : ℝ → ℝ) (t : ℝ)
    (hH : DifferentiableAt ℝ (uncurry3 H) ![t, q t, p t])
    (hq : DifferentiableAt ℝ q t) (hp : DifferentiableAt ℝ p t) :
    odeHamVarT H q p t = odeHamVarP H q p t * odeHamPartialQ H t (q t) (p t) -
      odeHamVarQ H q p t * odeHamPartialP H t (q t) (p t) := by
  have hc := hasDerivAt_uncurry3_comp H (fun s ↦ s) q p 1 (deriv q t) (deriv p t) t hH
    (hasDerivAt_id' t) hq.hasDerivAt hp.hasDerivAt
  rw [odeHamVarT_def, odeHamVarP_def, odeHamVarQ_def, hc.deriv,
    ← odeHamPartialT_def, ← odeHamPartialQ_def, ← odeHamPartialP_def]; ring
/-- In the ODE case, $\delta \tilde{H} / \delta t = 0$ holds automatically on canonical paths. -/
theorem odeHamVarT_eq_zero_of_canonical (q p : ℝ → ℝ) (t : ℝ)
    (hH : DifferentiableAt ℝ (uncurry3 H) ![t, q t, p t])
    (hq : DifferentiableAt ℝ q t) (hp : DifferentiableAt ℝ p t)
    (hP : odeHamVarP H q p t = 0) (hQ : odeHamVarQ H q p t = 0) :
    odeHamVarT H q p t = 0 := by
  rw [odeHamVarT_eq_of_differentiableAt H q p t hH hq hp, hP, hQ]; ring
end OdeHamiltonian

/-- The ODE Legendre-transformed Hamiltonian $H(t, q, p) = p\,v(t, q, p) - L(t, q, v(t, q, p))$. -/
def odeLegendreHamiltonian (L v : ℝ → ℝ → ℝ → ℝ) (t q p : ℝ) : ℝ := p * v t q p - L t q (v t q p)
theorem odeLegendreHamiltonian_def (L v t q p) :
    odeLegendreHamiltonian L v t q p = p * v t q p - L t q (v t q p) := by rfl

section OdeLegendrePartials
variable (L v : ℝ → ℝ → ℝ → ℝ) (t q p : ℝ) (hp : p = odeLagPartialDu L t q (v t q p))
  (hL : DifferentiableAt ℝ (uncurry3 L) ![t, q, v t q p])
  (hv : DifferentiableAt ℝ (uncurry3 v) ![t, q, p])
include hp hL hv
private theorem deriv_odeLegendre_update (i : Fin 3) :
    deriv (fun s ↦ uncurry3 (odeLegendreHamiltonian L v) (Function.update ![t, q, p] i s))
        (![t, q, p] i) = (if (2 : Fin 3) = i then 1 else 0) * v t q p -
        (odeLagPartialT L t q (v t q p) * (if (0 : Fin 3) = i then 1 else 0) +
          odeLagPartialU L t q (v t q p) * (if (1 : Fin 3) = i then 1 else 0)) := by
  set x : Fin 3 → ℝ := ![t, q, p]
  have hupd : Function.update x i (x i) = x := Function.update_eq_self i x
  have hvi := hasDerivAt_update_comp hv i
  have hLc := hasDerivAt_uncurry3_comp L (fun s ↦ Function.update x i s 0)
    (fun s ↦ Function.update x i s 1) (fun s ↦ uncurry3 v (Function.update x i s))
    (if (0 : Fin 3) = i then 1 else 0) (if (1 : Fin 3) = i then 1 else 0)
    (deriv (fun s ↦ uncurry3 v (Function.update x i s)) (x i)) (x i) (by rw [hupd]; exact hL)
    (hasDerivAt_update_coord x i 0) (hasDerivAt_update_coord x i 1) hvi
  have hH : HasDerivAt (fun s ↦ uncurry3 (odeLegendreHamiltonian L v) (Function.update x i s)) _
      (x i) := (((hasDerivAt_update_coord x i 2).fun_mul hvi).fun_sub hLc).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [odeLegendreHamiltonian_def])
  rw [hH.deriv, hupd]
  simp only [x, uncurry3_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← odeLagPartialT_def, ← odeLagPartialU_def, ← odeLagPartialDu_def, ← hp]; ring
/-- ODE Legendre partial derivative $\partial H / \partial p = v(t, q, p)$. -/
theorem odeHamPartialP_odeLegendreHamiltonian :
    odeHamPartialP (odeLegendreHamiltonian L v) t q p = v t q p := by
  rw [odeHamPartialP_def, ← show (fun s ↦ uncurry3 (odeLegendreHamiltonian L v)
    (Function.update ![t, q, p] 2 s)) = fun s ↦ odeLegendreHamiltonian L v t q s by ext s; simp]
  simpa using deriv_odeLegendre_update L v t q p hp hL hv 2
/-- ODE Legendre partial derivative $\partial H / \partial q = -\partial_q L$. -/
theorem odeHamPartialQ_odeLegendreHamiltonian :
    odeHamPartialQ (odeLegendreHamiltonian L v) t q p = - odeLagPartialU L t q (v t q p) := by
  rw [odeHamPartialQ_def, ← show (fun s ↦ uncurry3 (odeLegendreHamiltonian L v)
    (Function.update ![t, q, p] 1 s)) = fun s ↦ odeLegendreHamiltonian L v t s p by ext s; simp]
  simpa using deriv_odeLegendre_update L v t q p hp hL hv 1
/-- ODE Legendre partial derivative $\partial H / \partial t = -\partial_t L$. -/
theorem odeHamPartialT_odeLegendreHamiltonian :
    odeHamPartialT (odeLegendreHamiltonian L v) t q p = - odeLagPartialT L t q (v t q p) := by
  rw [odeHamPartialT_def, ← show (fun s ↦ uncurry3 (odeLegendreHamiltonian L v)
    (Function.update ![t, q, p] 0 s)) = fun s ↦ odeLegendreHamiltonian L v s q p by ext s; simp]
  simpa using deriv_odeLegendre_update L v t q p hp hL hv 0
end OdeLegendrePartials
/-- Equivalence of canonical Hamiltonian and Euler–Lagrange systems for Legendre $H$. -/
theorem odeHamVar_eq_zero_iff_eulerLagrange (L v : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ)
    (hv_inv : ∀ t dq ps, ps = odeLagPartialDu L t (q t) dq ↔ dq = v t (q t) ps)
    (hL : ∀ t, DifferentiableAt ℝ (uncurry3 L) ![t, q t, v t (q t) (p t)])
    (hv : ∀ t, DifferentiableAt ℝ (uncurry3 v) ![t, q t, p t]) :
    (∀ t, odeHamVarP (odeLegendreHamiltonian L v) q p t = 0 ∧
        odeHamVarQ (odeLegendreHamiltonian L v) q p t = 0) ↔
      (∀ t, deriv q t = v t (q t) (p t) ∧ odeEulerLagrange L q t = 0) := by
  have hpv (s) : p s = odeLagPartialDu L s (q s) (v s (q s) (p s)) := (hv_inv s _ (p s)).mpr rfl
  have hHp (s) := odeHamPartialP_odeLegendreHamiltonian L v s (q s) (p s) (hpv s) (hL s) (hv s)
  have hHq (s) := odeHamPartialQ_odeLegendreHamiltonian L v s (q s) (p s) (hpv s) (hL s) (hv s)
  have hP (s) : odeHamVarP (odeLegendreHamiltonian L v) q p s = 0 ↔
      deriv q s = v s (q s) (p s) := by rw [odeHamVarP_def, hHp s, sub_eq_zero]
  rw [forall_and, forall_and, forall_congr' hP]
  refine and_congr_right fun hdq ↦ forall_congr' fun t ↦ ?_
  have hp_eq : p = fun s ↦ odeLagPartialDu L s (q s) (deriv q s) :=
    funext fun s ↦ (hv_inv s (deriv q s) (p s)).mpr (hdq s)
  rw [odeHamVarQ_def, hHq t, ← hdq t, hp_eq, odeEulerLagrange_def]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
/-- Phase-space generator $X(f) = \xi\,\partial_t f + \eta\,\partial_q f + \nu\,\partial_p f$. -/
noncomputable def phaseSpaceGenerator (ξ η ν f : ℝ → ℝ → ℝ → ℝ) (t q p : ℝ) : ℝ :=
  ξ t q p * odeHamPartialT f t q p + η t q p * odeHamPartialQ f t q p +
    ν t q p * odeHamPartialP f t q p
theorem phaseSpaceGenerator_def (ξ η ν f t q p) : phaseSpaceGenerator ξ η ν f t q p =
    ξ t q p * odeHamPartialT f t q p + η t q p * odeHamPartialQ f t q p +
      ν t q p * odeHamPartialP f t q p := by rfl
/-- Witness that $(t, q, \dot{q}) \mapsto \partial_{\dot{q}} L$ is not a point map on $(t, q)$. -/
theorem legendre_momentum_not_point_map :
    ∃ L : ℝ → ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry3 L) ∧
      ¬ ∃ Ψ : ℝ → ℝ → ℝ, ∀ t q dq : ℝ, odeLagPartialDu L t q dq = Ψ t q := by
  refine ⟨fun _ _ dq ↦ (1 / 2 : ℝ) * dq ^ 2,
    contDiff_const.mul ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).pow 2), fun ⟨Ψ, hΨ⟩ ↦ ?_⟩
  have hd (dq : ℝ) : odeLagPartialDu (fun _ _ s ↦ (1 / 2 : ℝ) * s ^ 2) 0 0 dq = dq := by
    rw [odeLagPartialDu_def, show (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) =
      fun s ↦ (1 / 2 : ℝ) * s ^ 2 + 0 * s + 0 by ext s; ring, deriv_quad_poly]; ring
  have h0 := hΨ 0 0 0; have h1 := hΨ 0 0 1; rw [hd 0] at h0; rw [hd 1] at h1; linarith

/-! ### Subsection 6.2: Variational Equations for Delay Functionals -/

section HamPartials
variable (H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
/-- Partial derivative $\partial H / \partial t$ of $H(t, t^-, q, q^-, p, p^-)$. -/
noncomputable def hamPartialT (t tm q qm p pm : ℝ) : ℝ := deriv (fun s ↦ H s tm q qm p pm) t
theorem hamPartialT_def (t tm q qm p pm) :
    hamPartialT H t tm q qm p pm = deriv (fun s ↦ H s tm q qm p pm) t := by rfl
/-- Partial derivative $\partial H / \partial t^-$ of $H(t, t^-, q, q^-, p, p^-)$. -/
noncomputable def hamPartialTMinus (t tm q qm p pm : ℝ) : ℝ := deriv (fun s ↦ H t s q qm p pm) tm
theorem hamPartialTMinus_def (t tm q qm p pm) :
    hamPartialTMinus H t tm q qm p pm = deriv (fun s ↦ H t s q qm p pm) tm := by rfl
/-- Partial derivative $\partial H / \partial q$ of $H(t, t^-, q, q^-, p, p^-)$. -/
noncomputable def hamPartialQ (t tm q qm p pm : ℝ) : ℝ := deriv (fun s ↦ H t tm s qm p pm) q
theorem hamPartialQ_def (t tm q qm p pm) :
    hamPartialQ H t tm q qm p pm = deriv (fun s ↦ H t tm s qm p pm) q := by rfl
/-- Partial derivative $\partial H / \partial q^-$ of $H(t, t^-, q, q^-, p, p^-)$. -/
noncomputable def hamPartialQMinus (t tm q qm p pm : ℝ) : ℝ := deriv (fun s ↦ H t tm q s p pm) qm
theorem hamPartialQMinus_def (t tm q qm p pm) :
    hamPartialQMinus H t tm q qm p pm = deriv (fun s ↦ H t tm q s p pm) qm := by rfl
/-- Partial derivative $\partial H / \partial p$ of $H(t, t^-, q, q^-, p, p^-)$. -/
noncomputable def hamPartialP (t tm q qm p pm : ℝ) : ℝ := deriv (fun s ↦ H t tm q qm s pm) p
theorem hamPartialP_def (t tm q qm p pm) :
    hamPartialP H t tm q qm p pm = deriv (fun s ↦ H t tm q qm s pm) p := by rfl
/-- Partial derivative $\partial H / \partial p^-$ of $H(t, t^-, q, q^-, p, p^-)$. -/
noncomputable def hamPartialPMinus (t tm q qm p pm : ℝ) : ℝ := deriv (fun s ↦ H t tm q qm p s) pm
theorem hamPartialPMinus_def (t tm q qm p pm) :
    hamPartialPMinus H t tm q qm p pm = deriv (fun s ↦ H t tm q qm p s) pm := by rfl
/-- Coordinate update derivatives of `uncurry6 H` expressed via `hamPartial*`. -/
theorem uncurry6_hamPartial_vec (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) :
    let x : Fin 6 → ℝ := ![a₀, a₁, a₂, a₃, a₄, a₅]
    deriv (fun s ↦ uncurry6 H (Function.update x 0 s)) (x 0) = hamPartialT H a₀ a₁ a₂ a₃ a₄ a₅ ∧
      deriv (fun s ↦ uncurry6 H (Function.update x 1 s)) (x 1) =
        hamPartialTMinus H a₀ a₁ a₂ a₃ a₄ a₅ ∧
      deriv (fun s ↦ uncurry6 H (Function.update x 2 s)) (x 2) = hamPartialQ H a₀ a₁ a₂ a₃ a₄ a₅ ∧
      deriv (fun s ↦ uncurry6 H (Function.update x 3 s)) (x 3) =
        hamPartialQMinus H a₀ a₁ a₂ a₃ a₄ a₅ ∧
      deriv (fun s ↦ uncurry6 H (Function.update x 4 s)) (x 4) = hamPartialP H a₀ a₁ a₂ a₃ a₄ a₅ ∧
      deriv (fun s ↦ uncurry6 H (Function.update x 5 s)) (x 5) =
        hamPartialPMinus H a₀ a₁ a₂ a₃ a₄ a₅ := by
  intro x; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    [rw [hamPartialT_def]; rw [hamPartialTMinus_def]; rw [hamPartialQ_def];
      rw [hamPartialQMinus_def]; rw [hamPartialP_def]; rw [hamPartialPMinus_def]] <;>
    exact congrArg₂ deriv (funext fun s ↦ by simp [x]) rfl
end HamPartials
/-- Evaluation $F(t, t - \tau, q(t), q(t - \tau), p(t), p(t - \tau))$ along $(q, p)$. -/
def evalHam (τ : ℝ) (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ) : ℝ :=
  F t (t - τ) (q t) (q (t - τ)) (p t) (p (t - τ))
theorem evalHam_def (τ F q p t) :
    evalHam τ F q p t = F t (t - τ) (q t) (q (t - τ)) (p t) (p (t - τ)) := by rfl
/-- Forward-shifted evaluation $(S_+ F)(t) = F(t + \tau, t, q^+, q, p^+, p)$. -/
@[simp, grind =] theorem evalHam_add_delay (τ F q p t) :
    evalHam τ F q p (t + τ) = F (t + τ) t (q (t + τ)) (q t) (p (t + τ)) (p t) := by
  rw [evalHam_def]; simp
section DelayHamiltonian
variable (τ α₁ α₂ α₃ α₄ : ℝ) (H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
/-- Delay Hamiltonian integrand $\tilde{H} = p^-(\alpha_1 \dot{q} + \alpha_2 \dot{q}^-) +
p(\alpha_3 \dot{q} + \alpha_4 \dot{q}^-) - H(t, t^-, q, q^-, p, p^-)$. -/
noncomputable def hamTilde (q p : ℝ → ℝ) (t : ℝ) : ℝ :=
  p (t - τ) * (α₁ * deriv q t + α₂ * deriv q (t - τ)) +
    p t * (α₃ * deriv q t + α₄ * deriv q (t - τ)) - evalHam τ H q p t
theorem hamTilde_def (q p t) : hamTilde τ α₁ α₂ α₃ α₄ H q p t =
    p (t - τ) * (α₁ * deriv q t + α₂ * deriv q (t - τ)) +
      p t * (α₃ * deriv q t + α₄ * deriv q (t - τ)) - evalHam τ H q p t := by rfl
/-- Constant-delay Hamiltonian action functional $\mathcal{H}[q, p] = \int_a^b \tilde{H}(t)\,dt$. -/
noncomputable def delayHamActionFunctional (a b : ℝ) (q p : ℝ → ℝ) : ℝ :=
  ∫ t in a..b, hamTilde τ α₁ α₂ α₃ α₄ H q p t
theorem delayHamActionFunctional_def (a b q p) :
    delayHamActionFunctional τ α₁ α₂ α₃ α₄ H a b q p =
      ∫ t in a..b, hamTilde τ α₁ α₂ α₃ α₄ H q p t := by rfl
@[simp, grind =] theorem delayHamActionFunctional_same (a q p) :
    delayHamActionFunctional τ α₁ α₂ α₃ α₄ H a a q p = 0 := intervalIntegral.integral_same
/-- Momentum variational operator $\delta \tilde{H} / \delta p = \alpha_1 \dot{q}^+ +
(\alpha_2 + \alpha_3)\dot{q} + \alpha_4 \dot{q}^- - (\partial_p H + \partial_{p^-} H^+)$. -/
noncomputable def hamVarP (q p : ℝ → ℝ) (t : ℝ) : ℝ :=
  α₁ * deriv q (t + τ) + (α₂ + α₃) * deriv q t + α₄ * deriv q (t - τ) -
    (evalHam τ (hamPartialP H) q p t + evalHam τ (hamPartialPMinus H) q p (t + τ))
theorem hamVarP_def (q p t) : hamVarP τ α₁ α₂ α₃ α₄ H q p t =
    α₁ * deriv q (t + τ) + (α₂ + α₃) * deriv q t + α₄ * deriv q (t - τ) -
      (evalHam τ (hamPartialP H) q p t + evalHam τ (hamPartialPMinus H) q p (t + τ)) := by rfl
/-- Coordinate variational operator $\delta \tilde{H} / \delta q = -(\alpha_4 \dot{p}^+ +
(\alpha_2 + \alpha_3)\dot{p} + \alpha_1 \dot{p}^- + \partial_q H + \partial_{q^-} H^+)$. -/
noncomputable def hamVarQ (q p : ℝ → ℝ) (t : ℝ) : ℝ :=
  - (α₄ * deriv p (t + τ) + (α₂ + α₃) * deriv p t + α₁ * deriv p (t - τ) +
      evalHam τ (hamPartialQ H) q p t + evalHam τ (hamPartialQMinus H) q p (t + τ))
theorem hamVarQ_def (q p t) : hamVarQ τ α₁ α₂ α₃ α₄ H q p t =
    - (α₄ * deriv p (t + τ) + (α₂ + α₃) * deriv p t + α₁ * deriv p (t - τ) +
        evalHam τ (hamPartialQ H) q p t + evalHam τ (hamPartialQMinus H) q p (t + τ)) := by rfl
/-- Horizontal variational operator $\delta \tilde{H} / \delta t = D[\alpha_2(p\dot{q} -
p^-\dot{q}^-) + \alpha_4(p^+\dot{q} - p\dot{q}^-)] + D(H) - (\partial_t H + \partial_{t^-} H^+)$. -/
noncomputable def hamVarT (q p : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ α₂ * (p s * deriv q s - p (s - τ) * deriv q (s - τ)) +
    α₄ * (p (s + τ) * deriv q s - p s * deriv q (s - τ))) t + deriv (evalHam τ H q p) t -
    (evalHam τ (hamPartialT H) q p t + evalHam τ (hamPartialTMinus H) q p (t + τ))
theorem hamVarT_def (q p t) : hamVarT τ α₂ α₄ H q p t =
    deriv (fun s ↦ α₂ * (p s * deriv q s - p (s - τ) * deriv q (s - τ)) +
      α₄ * (p (s + τ) * deriv q s - p s * deriv q (s - τ))) t + deriv (evalHam τ H q p) t -
      (evalHam τ (hamPartialT H) q p t + evalHam τ (hamPartialTMinus H) q p (t + τ)) := by rfl
/-- Local extremal $\xi\,(\delta \tilde{H} / \delta t) + \eta\,(\delta \tilde{H} / \delta q) +
\nu\,(\delta \tilde{H} / \delta p)$. -/
noncomputable def hamLocalExtremal (ξ η ν : ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ) (t : ℝ) : ℝ :=
  ξ t (q t) (p t) * hamVarT τ α₂ α₄ H q p t + η t (q t) (p t) * hamVarQ τ α₁ α₂ α₃ α₄ H q p t +
    ν t (q t) (p t) * hamVarP τ α₁ α₂ α₃ α₄ H q p t
theorem hamLocalExtremal_def (ξ η ν q p t) :
    hamLocalExtremal τ α₁ α₂ α₃ α₄ H ξ η ν q p t = ξ t (q t) (p t) * hamVarT τ α₂ α₄ H q p t +
      η t (q t) (p t) * hamVarQ τ α₁ α₂ α₃ α₄ H q p t +
      ν t (q t) (p t) * hamVarP τ α₁ α₂ α₃ α₄ H q p t := by rfl
@[simp, grind =] theorem hamLocalExtremal_zero_xi (η ν q p t) :
    hamLocalExtremal τ α₁ α₂ α₃ α₄ H (fun _ _ _ ↦ 0) η ν q p t =
      η t (q t) (p t) * hamVarQ τ α₁ α₂ α₃ α₄ H q p t +
        ν t (q t) (p t) * hamVarP τ α₁ α₂ α₃ α₄ H q p t := by rw [hamLocalExtremal_def]; simp
/-- Predicate: $(q,p)$ solves $\delta\tilde{H}/\delta p = 0$ and $\delta\tilde{H}/\delta q = 0$. -/
def IsDelayCanonicalHamSolution (q p : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, hamVarP τ α₁ α₂ α₃ α₄ H q p t = 0 ∧ hamVarQ τ α₁ α₂ α₃ α₄ H q p t = 0
@[simp, grind =] theorem isDelayCanonicalHamSolution_iff (q p) :
    IsDelayCanonicalHamSolution τ α₁ α₂ α₃ α₄ H q p ↔
      ∀ t : ℝ, hamVarP τ α₁ α₂ α₃ α₄ H q p t = 0 ∧ hamVarQ τ α₁ α₂ α₃ α₄ H q p t = 0 := by rfl
/-- Equivalence of `IsDelayCanonicalHamSolution` with the explicit two-delay canonical system. -/
theorem isDelayCanonicalHamSolution_iff_explicit (q p : ℝ → ℝ) :
    IsDelayCanonicalHamSolution τ α₁ α₂ α₃ α₄ H q p ↔ ∀ t : ℝ,
      (α₁ * deriv q (t + τ) + (α₂ + α₃) * deriv q t + α₄ * deriv q (t - τ) =
        evalHam τ (hamPartialP H) q p t + evalHam τ (hamPartialPMinus H) q p (t + τ)) ∧
      (α₄ * deriv p (t + τ) + (α₂ + α₃) * deriv p t + α₁ * deriv p (t - τ) =
        - (evalHam τ (hamPartialQ H) q p t + evalHam τ (hamPartialQMinus H) q p (t + τ))) := by
  simp only [isDelayCanonicalHamSolution_iff, hamVarP_def, hamVarQ_def]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
end DelayHamiltonian
/-- Delay canonical solutions need not satisfy $\delta \tilde{H} / \delta t = 0$. -/
theorem delay_canonical_not_implies_hamVarT_eq_zero :
    ∃ (τ α₁ α₂ α₃ α₄ : ℝ) (H : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (q p : ℝ → ℝ),
      0 < τ ∧ ContDiff ℝ ∞ (uncurry6 H) ∧ ContDiff ℝ ∞ q ∧ ContDiff ℝ ∞ p ∧
        IsDelayCanonicalHamSolution τ α₁ α₂ α₃ α₄ H q p ∧ hamVarT τ α₂ α₄ H q p 0 ≠ 0 := by
  let H₀ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ q qm p pm ↦ p * pm + q * qm
  refine ⟨Real.pi / 2, 1, 0, 0, 1, H₀, Real.sin, Real.cos, div_pos Real.pi_pos two_pos,
    ((contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 4).mul (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 5)).add
      ((contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 2).mul (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 3)),
    Real.contDiff_sin, Real.contDiff_cos, fun t ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [hamVarP_def, evalHam_add_delay, evalHam_def, hamPartialP_def, hamPartialPMinus_def]
    simp only [H₀, Real.deriv_sin, deriv_add_const', deriv_mul_const_field,
      deriv_const_mul_id', deriv_id'']; ring
  · rw [hamVarQ_def, evalHam_add_delay, evalHam_def, hamPartialQ_def, hamPartialQMinus_def]
    simp only [H₀, Real.deriv_cos', deriv_const_add', deriv_mul_const_field,
      deriv_const_mul_id', deriv_id'']; ring
  · rw [hamVarT_def, evalHam_add_delay, evalHam_def, hamPartialT_def, hamPartialTMinus_def]
    have hbr : (fun s ↦ 0 * (Real.cos s * deriv Real.sin s -
          Real.cos (s - Real.pi / 2) * deriv Real.sin (s - Real.pi / 2)) +
        1 * (Real.cos (s + Real.pi / 2) * deriv Real.sin s -
          Real.cos s * deriv Real.sin (s - Real.pi / 2))) = fun s ↦ (-2 * s.sin) * s.cos := by
      ext s; simp only [Real.deriv_sin, Real.cos_add, Real.cos_sub, Real.cos_pi_div_two,
        Real.sin_pi_div_two]; ring
    have hev : evalHam (Real.pi / 2) H₀ Real.sin Real.cos = fun _ ↦ 0 := by
      ext s; rw [evalHam_def]; dsimp only [H₀]
      simp only [Real.cos_sub, Real.sin_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]; ring
    rw [hbr, hev, (((Real.hasDerivAt_sin 0).const_mul (-2)).fun_mul (Real.hasDerivAt_cos 0)).deriv,
      Real.cos_zero, Real.sin_zero]; norm_num [H₀]
/-! ### Subsection 6.3: Compatibility of Hamiltonian Approach with Lagrangian Approach -/
/-- Delay Legendre transform $p^-(\alpha_1 v + \alpha_2 v_-) + p(\alpha_3 v + \alpha_4 v_-) - L$. -/
def delayLegendreHamiltonian (α₁ α₂ α₃ α₄ : ℝ)
    (L v vm : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t tm q qm p pm : ℝ) : ℝ :=
  pm * (α₁ * v t tm q qm p pm + α₂ * vm t tm q qm p pm) +
    p * (α₃ * v t tm q qm p pm + α₄ * vm t tm q qm p pm) -
    L t tm q qm (v t tm q qm p pm) (vm t tm q qm p pm)
theorem delayLegendreHamiltonian_def (α₁ α₂ α₃ α₄ L v vm t tm q qm p pm) :
    delayLegendreHamiltonian α₁ α₂ α₃ α₄ L v vm t tm q qm p pm =
      pm * (α₁ * v t tm q qm p pm + α₂ * vm t tm q qm p pm) +
        p * (α₃ * v t tm q qm p pm + α₄ * vm t tm q qm p pm) -
        L t tm q qm (v t tm q qm p pm) (vm t tm q qm p pm) := by rfl
section DelayLegendrePartials
variable (α₁ α₂ α₃ α₄ : ℝ) (L v vm : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t tm q qm p pm : ℝ)
  (hdu : α₁ * pm + α₃ * p = lagPartialDu L t tm q qm (v t tm q qm p pm) (vm t tm q qm p pm))
  (hdum : α₂ * pm + α₄ * p = lagPartialDuMinus L t tm q qm (v t tm q qm p pm) (vm t tm q qm p pm))
  (hL : DifferentiableAt ℝ (uncurry6 L) ![t, tm, q, qm, v t tm q qm p pm, vm t tm q qm p pm])
  (hv : DifferentiableAt ℝ (uncurry6 v) ![t, tm, q, qm, p, pm])
  (hvm : DifferentiableAt ℝ (uncurry6 vm) ![t, tm, q, qm, p, pm])
include hdu hdum hL hv hvm
private theorem deriv_delayLegendre_update (i : Fin 6) :
    let v₀ := v t tm q qm p pm; let vm₀ := vm t tm q qm p pm
    deriv (fun s ↦ uncurry6 (delayLegendreHamiltonian α₁ α₂ α₃ α₄ L v vm)
        (Function.update ![t, tm, q, qm, p, pm] i s)) (![t, tm, q, qm, p, pm] i) =
      (if (5 : Fin 6) = i then 1 else 0) * (α₁ * v₀ + α₂ * vm₀) +
        (if (4 : Fin 6) = i then 1 else 0) * (α₃ * v₀ + α₄ * vm₀) -
        (lagPartialT L t tm q qm v₀ vm₀ * (if (0 : Fin 6) = i then 1 else 0) +
          lagPartialTMinus L t tm q qm v₀ vm₀ * (if (1 : Fin 6) = i then 1 else 0) +
          lagPartialU L t tm q qm v₀ vm₀ * (if (2 : Fin 6) = i then 1 else 0) +
          lagPartialUMinus L t tm q qm v₀ vm₀ * (if (3 : Fin 6) = i then 1 else 0)) := by
  intro v₀ vm₀; set x : Fin 6 → ℝ := ![t, tm, q, qm, p, pm]
  have hupd : Function.update x i (x i) = x := Function.update_eq_self i x
  have hvi := hasDerivAt_update_comp hv i; have hvmi := hasDerivAt_update_comp hvm i
  let γ (j : Fin 6) (s : ℝ) : ℝ :=
    if j = 4 then uncurry6 v (Function.update x i s)
    else if j = 5 then uncurry6 vm (Function.update x i s) else Function.update x i s j
  let γ' (j : Fin 6) : ℝ :=
    if j = 4 then deriv (fun s ↦ uncurry6 v (Function.update x i s)) (x i)
    else if j = 5 then deriv (fun s ↦ uncurry6 vm (Function.update x i s)) (x i)
    else if j = i then 1 else 0
  have hx0 : (fun j ↦ γ j (x i)) = ![t, tm, q, qm, v₀, vm₀] := by
    ext j; fin_cases j <;> simp [γ, x, v₀, vm₀]
  have hγ : ∀ j : Fin 6, HasDerivAt (γ j) (γ' j) (x i) := fun j ↦ by
    fin_cases j <;> simp only [γ, γ'] <;>
      first | exact hasDerivAt_update_coord x i _ | exact hvi | exact hvmi
  have h1 := (hasDerivAt_update_coord x i 5).fun_mul
    ((hvi.const_mul α₁).fun_add (hvmi.const_mul α₂))
  have h2 := (hasDerivAt_update_coord x i 4).fun_mul
    ((hvi.const_mul α₃).fun_add (hvmi.const_mul α₄))
  have hH : HasDerivAt (fun s ↦ uncurry6 (delayLegendreHamiltonian α₁ α₂ α₃ α₄ L v vm)
      (Function.update x i s)) _ (x i) :=
    ((h1.fun_add h2).fun_sub (hasDerivAt_comp_fin (hx0.symm ▸ hL) hγ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [delayLegendreHamiltonian_def, γ])
  rw [hH.deriv, hupd]; have hx0' : ∀ j, γ j (x i) = ![t, tm, q, qm, v₀, vm₀] j := congr_fun hx0
  simp_rw [hx0, hx0']; obtain ⟨p0, p1, p2, p3, p4, p5⟩ := uncurry6_update_vec L t tm q qm v₀ vm₀
  rw [Fin.sum_univ_six, p0, p1, p2, p3, p4, p5]
  simp only [x, γ', uncurry6_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.reduceEq, ↓reduceIte]
  change _ = _; rw [← hdu, ← hdum]; ring
/-- Delay Legendre partial derivative $\partial H / \partial p = \alpha_3 v + \alpha_4 v_-$. -/
theorem hamPartialP_delayLegendreHamiltonian :
    hamPartialP (delayLegendreHamiltonian α₁ α₂ α₃ α₄ L v vm) t tm q qm p pm =
      α₃ * v t tm q qm p pm + α₄ * vm t tm q qm p pm := by
  rw [← (uncurry6_hamPartial_vec _ t tm q qm p pm).2.2.2.2.1,
    deriv_delayLegendre_update α₁ α₂ α₃ α₄ L v vm t tm q qm p pm hdu hdum hL hv hvm 4]; simp
/-- Delay Legendre partial derivative $\partial H / \partial p^- = \alpha_1 v + \alpha_2 v_-$. -/
theorem hamPartialPMinus_delayLegendreHamiltonian :
    hamPartialPMinus (delayLegendreHamiltonian α₁ α₂ α₃ α₄ L v vm) t tm q qm p pm =
      α₁ * v t tm q qm p pm + α₂ * vm t tm q qm p pm := by
  rw [← (uncurry6_hamPartial_vec _ t tm q qm p pm).2.2.2.2.2,
    deriv_delayLegendre_update α₁ α₂ α₃ α₄ L v vm t tm q qm p pm hdu hdum hL hv hvm 5]; simp
/-- Delay Legendre partial derivative $\partial H / \partial q = -\partial_q L$. -/
theorem hamPartialQ_delayLegendreHamiltonian :
    hamPartialQ (delayLegendreHamiltonian α₁ α₂ α₃ α₄ L v vm) t tm q qm p pm =
      - lagPartialU L t tm q qm (v t tm q qm p pm) (vm t tm q qm p pm) := by
  rw [← (uncurry6_hamPartial_vec _ t tm q qm p pm).2.2.1,
    deriv_delayLegendre_update α₁ α₂ α₃ α₄ L v vm t tm q qm p pm hdu hdum hL hv hvm 2]; simp
/-- Delay Legendre partial derivative $\partial H / \partial q^- = -\partial_{q^-} L$. -/
theorem hamPartialQMinus_delayLegendreHamiltonian :
    hamPartialQMinus (delayLegendreHamiltonian α₁ α₂ α₃ α₄ L v vm) t tm q qm p pm =
      - lagPartialUMinus L t tm q qm (v t tm q qm p pm) (vm t tm q qm p pm) := by
  rw [← (uncurry6_hamPartial_vec _ t tm q qm p pm).2.2.2.1,
    deriv_delayLegendre_update α₁ α₂ α₃ α₄ L v vm t tm q qm p pm hdu hdum hL hv hvm 3]; simp
/-- Delay Legendre partial derivative $\partial H / \partial t = -\partial_t L$. -/
theorem hamPartialT_delayLegendreHamiltonian :
    hamPartialT (delayLegendreHamiltonian α₁ α₂ α₃ α₄ L v vm) t tm q qm p pm =
      - lagPartialT L t tm q qm (v t tm q qm p pm) (vm t tm q qm p pm) := by
  rw [← (uncurry6_hamPartial_vec _ t tm q qm p pm).1,
    deriv_delayLegendre_update α₁ α₂ α₃ α₄ L v vm t tm q qm p pm hdu hdum hL hv hvm 0]; simp
/-- Delay Legendre partial derivative $\partial H / \partial t^- = -\partial_{t^-} L$. -/
theorem hamPartialTMinus_delayLegendreHamiltonian :
    hamPartialTMinus (delayLegendreHamiltonian α₁ α₂ α₃ α₄ L v vm) t tm q qm p pm =
      - lagPartialTMinus L t tm q qm (v t tm q qm p pm) (vm t tm q qm p pm) := by
  rw [← (uncurry6_hamPartial_vec _ t tm q qm p pm).2.1,
    deriv_delayLegendre_update α₁ α₂ α₃ α₄ L v vm t tm q qm p pm hdu hdum hL hv hvm 1]; simp
end DelayLegendrePartials
/-- Shift-compatibility condition $p = S_+(p^-)$, i.e., $p(t) = p^-(t + \tau)$ for all $t$. -/
def IsShiftCompatibleMomentum (τ : ℝ) (p pm : ℝ → ℝ) : Prop := ∀ t : ℝ, p t = pm (t + τ)
@[simp, grind =] theorem isShiftCompatibleMomentum_iff (τ p pm) :
    IsShiftCompatibleMomentum τ p pm ↔ ∀ t : ℝ, p t = pm (t + τ) := by rfl
/-- Characterization of `IsShiftCompatibleMomentum` via `shiftPlus` and `shiftMinus`. -/
theorem isShiftCompatibleMomentum_iff_shift (τ : ℝ) (p pm : ℝ → ℝ) :
    (IsShiftCompatibleMomentum τ p pm ↔ p = shiftPlus τ pm) ∧
      (IsShiftCompatibleMomentum τ p pm ↔ pm = shiftMinus τ p) := by
  have hp : IsShiftCompatibleMomentum τ p pm ↔ p = shiftPlus τ pm := by
    rw [isShiftCompatibleMomentum_iff, funext_iff]; simp only [shiftPlus_apply]
  exact ⟨hp, hp.trans ⟨fun h ↦ by rw [h, shiftMinus_shiftPlus],
    fun h ↦ by rw [h, shiftPlus_shiftMinus]⟩⟩
/-- Partial derivative $\partial \phi / \partial q$ of a potential $\phi(q, q^-)$. -/
noncomputable def phiPartialQ (φ : ℝ → ℝ → ℝ) (q qm : ℝ) : ℝ := deriv (fun s ↦ φ s qm) q
theorem phiPartialQ_def (φ q qm) : phiPartialQ φ q qm = deriv (fun s ↦ φ s qm) q := by rfl
/-- Partial derivative $\partial \phi / \partial q^-$ of a potential $\phi(q, q^-)$. -/
noncomputable def phiPartialQMinus (φ : ℝ → ℝ → ℝ) (q qm : ℝ) : ℝ := deriv (fun s ↦ φ q s) qm
theorem phiPartialQMinus_def (φ q qm) : phiPartialQMinus φ q qm = deriv (fun s ↦ φ q s) qm := by
  rfl
private theorem hasDerivAt_phi_fst {φ : ℝ → ℝ → ℝ} {q qm : ℝ}
    (hφ : DifferentiableAt ℝ (uncurry2 φ) ![q, qm]) :
    HasDerivAt (fun s ↦ φ s qm) (phiPartialQ φ q qm) q := by
  rw [phiPartialQ_def]; have h := hasDerivAt_update_comp hφ 0
  rwa [show (fun s ↦ uncurry2 φ (Function.update ![q, qm] 0 s)) = fun s ↦ φ s qm by ext s; simp]
    at h
private theorem hasDerivAt_phi_snd {φ : ℝ → ℝ → ℝ} {q qm : ℝ}
    (hφ : DifferentiableAt ℝ (uncurry2 φ) ![q, qm]) :
    HasDerivAt (fun s ↦ φ q s) (phiPartialQMinus φ q qm) qm := by
  rw [phiPartialQMinus_def]; have h := hasDerivAt_update_comp hφ 1
  rwa [show (fun s ↦ uncurry2 φ (Function.update ![q, qm] 1 s)) = fun s ↦ φ q s by ext s; simp]
    at h
section QuadDelay
variable (τ α β γ α₁ : ℝ) (φ : ℝ → ℝ → ℝ)
/-- Quadratic delay Lagrangian $\frac{\alpha}{2}\dot{q}^2 + \beta \dot{q}\dot{q}^- +
\frac{\gamma}{2}(\dot{q}^-)^2 - \phi(q, q^-)$. -/
noncomputable def quadDelayLagrangian : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun _ _ q qm dq dqm ↦ (α / 2) * dq ^ 2 + β * dq * dqm + (γ / 2) * dqm ^ 2 - φ q qm
theorem quadDelayLagrangian_def : quadDelayLagrangian α β γ φ =
    fun _ _ q qm dq dqm ↦ (α / 2) * dq ^ 2 + β * dq * dqm + (γ / 2) * dqm ^ 2 - φ q qm := by rfl
@[simp, grind =] theorem quadDelayLagrangian_apply (t tm q qm dq dqm) :
    quadDelayLagrangian α β γ φ t tm q qm dq dqm =
      (α / 2) * dq ^ 2 + β * dq * dqm + (γ / 2) * dqm ^ 2 - φ q qm := by rfl
@[simp, grind =] theorem lagPartialDu_quadDelayLagrangian (t tm q qm dq dqm : ℝ) :
    lagPartialDu (quadDelayLagrangian α β γ φ) t tm q qm dq dqm = α * dq + β * dqm := by
  rw [lagPartialDu_def, show (fun s ↦ quadDelayLagrangian α β γ φ t tm q qm s dqm) =
    fun s ↦ (α / 2) * s ^ 2 + (β * dqm) * s + ((γ / 2) * dqm ^ 2 - φ q qm) by
      ext s; simp only [quadDelayLagrangian_apply]; ring, deriv_quad_poly]; ring
@[simp, grind =] theorem lagPartialDuMinus_quadDelayLagrangian (t tm q qm dq dqm : ℝ) :
    lagPartialDuMinus (quadDelayLagrangian α β γ φ) t tm q qm dq dqm = β * dq + γ * dqm := by
  rw [lagPartialDuMinus_def, show (fun s ↦ quadDelayLagrangian α β γ φ t tm q qm dq s) =
    fun s ↦ (γ / 2) * s ^ 2 + (β * dq) * s + ((α / 2) * dq ^ 2 - φ q qm) by
      ext s; simp only [quadDelayLagrangian_apply]; ring, deriv_quad_poly]; ring
/-- Explicit second-order two-delay Elsgolts operator for `quadDelayLagrangian`. -/
theorem elsgoltsOperator_quadDelayLagrangian (q : ℝ → ℝ) (t : ℝ)
    (hφ : DifferentiableAt ℝ (uncurry2 φ) ![q t, q (t - τ)])
    (hφ_plus : DifferentiableAt ℝ (uncurry2 φ) ![q (t + τ), q t])
    (hdq_plus : DifferentiableAt ℝ (deriv q) (t + τ)) (hdq : DifferentiableAt ℝ (deriv q) t)
    (hdq_minus : DifferentiableAt ℝ (deriv q) (t - τ)) :
    elsgoltsOperator τ (quadDelayLagrangian α β γ φ) q t =
      - (β * deriv (deriv q) (t + τ) + (α + γ) * deriv (deriv q) t +
          β * deriv (deriv q) (t - τ) + phiPartialQ φ (q t) (q (t - τ)) +
          phiPartialQMinus φ (q (t + τ)) (q t)) := by
  have hp := hasDerivAt_comp_add_const t τ hdq_plus.hasDerivAt
  have hm := hasDerivAt_comp_sub_const t τ hdq_minus.hasDerivAt
  have hsum : HasDerivAt (fun s ↦ evalLag τ (lagPartialDu (quadDelayLagrangian α β γ φ)) q s +
      evalLag τ (lagPartialDuMinus (quadDelayLagrangian α β γ φ)) q (s + τ)) _ t :=
    (((hdq.hasDerivAt.const_mul α).fun_add (hm.const_mul β)).fun_add
      ((hp.const_mul β).fun_add (hdq.hasDerivAt.const_mul γ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by dsimp only; rw [evalLag_add_delay, evalLag_def]; simp)
  rw [elsgoltsOperator_def, hsum.deriv, evalLag_add_delay, evalLag_def, lagPartialU_def,
    lagPartialUMinus_def]; simp only [quadDelayLagrangian_apply]
  rw [((hasDerivAt_const (q t) _).fun_sub (hasDerivAt_phi_fst hφ)).deriv,
    ((hasDerivAt_const (q t) _).fun_sub (hasDerivAt_phi_snd hφ_plus)).deriv]; ring
/-- Compatible Legendre momentum relations for `quadDelayLagrangian` ($\alpha_1, \beta \neq 0$). -/
theorem quadDelay_legendre_momentum_relations (t tm q qm dq dqm : ℝ) (hα₁ : α₁ ≠ 0) (hβ : β ≠ 0) :
    α₁ * ((β / α₁) * dqm) + ((α / β) * α₁) * ((β / α₁) * dq) =
        lagPartialDu (quadDelayLagrangian α β γ φ) t tm q qm dq dqm ∧
      ((γ / β) * α₁) * ((β / α₁) * dqm) + α₁ * ((β / α₁) * dq) =
        lagPartialDuMinus (quadDelayLagrangian α β γ φ) t tm q qm dq dqm := by
  rw [lagPartialDu_quadDelayLagrangian, lagPartialDuMinus_quadDelayLagrangian]
  constructor <;> { field_simp; ring }
/-- Unique solvability of the Legendre momentum system when $\alpha \gamma - \beta^2 \neq 0$. -/
theorem quadDelay_legendre_momentum_iff (t tm q qm dq dqm p pm : ℝ)
    (hα₁ : α₁ ≠ 0) (hβ : β ≠ 0) (hdet : α * γ - β ^ 2 ≠ 0) :
    (α₁ * pm + ((α / β) * α₁) * p = lagPartialDu (quadDelayLagrangian α β γ φ) t tm q qm dq dqm ∧
      ((γ / β) * α₁) * pm + α₁ * p =
        lagPartialDuMinus (quadDelayLagrangian α β γ φ) t tm q qm dq dqm) ↔
      (p = (β / α₁) * dq ∧ pm = (β / α₁) * dqm) := by
  refine ⟨?_, fun ⟨hp, hpm⟩ ↦ by
    rw [hp, hpm]; exact quadDelay_legendre_momentum_relations α β γ α₁ φ t tm q qm dq dqm hα₁ hβ⟩
  rw [lagPartialDu_quadDelayLagrangian, lagPartialDuMinus_quadDelayLagrangian]; rintro ⟨h1, h2⟩
  have h1' : β * α₁ * pm + α * α₁ * p = β * (α * dq + β * dqm) := by field_simp at h1; linarith
  have h2' : γ * α₁ * pm + β * α₁ * p = β * (β * dq + γ * dqm) := by field_simp at h2; linarith
  have hp0 : α₁ * p - β * dq = 0 :=
    (mul_eq_zero.mp (by linear_combination γ * h1' - β * h2')).resolve_left hdet
  have hpm0 : α₁ * pm - β * dqm = 0 :=
    (mul_eq_zero.mp (by linear_combination -β * h1' + α * h2')).resolve_left hdet
  constructor <;> { field_simp; linarith }
/-- Shift-compatibility of $p = (\beta/\alpha_1)\dot{q}$ and $p^- = (\beta/\alpha_1)\dot{q}^-$. -/
theorem quadDelay_momentum_shift_compatibility (q : ℝ → ℝ) :
    IsShiftCompatibleMomentum τ
      (fun t ↦ (β / α₁) * deriv q t) (fun t ↦ (β / α₁) * deriv q (t - τ)) := by intro t; simp
/-- Quadratic delay Hamiltonian $\frac{\alpha_1^2}{\beta^2}\left(\frac{\alpha}{2}p^2 +
\beta p p^- + \frac{\gamma}{2}(p^-)^2\right) + \phi(q, q^-)$. -/
noncomputable def quadDelayHamiltonian : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun _ _ q qm p pm ↦
    (α₁ ^ 2 / β ^ 2) * ((α / 2) * p ^ 2 + β * p * pm + (γ / 2) * pm ^ 2) + φ q qm
theorem quadDelayHamiltonian_def : quadDelayHamiltonian α β γ α₁ φ = fun _ _ q qm p pm ↦
    (α₁ ^ 2 / β ^ 2) * ((α / 2) * p ^ 2 + β * p * pm + (γ / 2) * pm ^ 2) + φ q qm := by rfl
@[simp, grind =] theorem quadDelayHamiltonian_apply (t tm q qm p pm) :
    quadDelayHamiltonian α β γ α₁ φ t tm q qm p pm =
      (α₁ ^ 2 / β ^ 2) * ((α / 2) * p ^ 2 + β * p * pm + (γ / 2) * pm ^ 2) + φ q qm := by rfl
/-- Delay Legendre transform of `quadDelayLagrangian` equals `quadDelayHamiltonian`. -/
theorem quadDelayHamiltonian_eq_delayLegendreHamiltonian (t tm q qm p pm : ℝ) (hβ : β ≠ 0) :
    delayLegendreHamiltonian α₁ ((γ / β) * α₁) ((α / β) * α₁) α₁ (quadDelayLagrangian α β γ φ)
        (fun _ _ _ _ p' _ ↦ (α₁ / β) * p') (fun _ _ _ _ _ pm' ↦ (α₁ / β) * pm') t tm q qm p pm =
      quadDelayHamiltonian α β γ α₁ φ t tm q qm p pm := by
  rw [delayLegendreHamiltonian_def, quadDelayLagrangian_apply, quadDelayHamiltonian_apply]
  field_simp; ring
/-- Explicit form of `hamVarP` for `quadDelayHamiltonian` with compatible coefficients. -/
theorem hamVarP_quadDelayHamiltonian (q p : ℝ → ℝ) (t : ℝ) (hβ : β ≠ 0) :
    hamVarP τ α₁ ((γ / β) * α₁) ((α / β) * α₁) α₁ (quadDelayHamiltonian α β γ α₁ φ) q p t =
      α₁ * (deriv q (t + τ) + ((α + γ) / β) * deriv q t + deriv q (t - τ)) -
        (α₁ ^ 2 / β) * (p (t + τ) + ((α + γ) / β) * p t + p (t - τ)) := by
  let k := α₁ ^ 2 / β ^ 2
  rw [hamVarP_def, evalHam_add_delay, evalHam_def, hamPartialP_def, hamPartialPMinus_def,
    show (fun s ↦ quadDelayHamiltonian α β γ α₁ φ t (t - τ) (q t) (q (t - τ)) s (p (t - τ))) =
      fun s ↦ (k * (α / 2)) * s ^ 2 + (k * β * p (t - τ)) * s +
        (k * (γ / 2) * p (t - τ) ^ 2 + φ (q t) (q (t - τ))) by
      ext s; simp only [quadDelayHamiltonian_apply, k]; ring,
    show (fun s ↦ quadDelayHamiltonian α β γ α₁ φ (t + τ) t (q (t + τ)) (q t) (p (t + τ)) s) =
      fun s ↦ (k * (γ / 2)) * s ^ 2 + (k * β * p (t + τ)) * s +
        (k * (α / 2) * p (t + τ) ^ 2 + φ (q (t + τ)) (q t)) by
      ext s; simp only [quadDelayHamiltonian_apply, k]; ring,
    deriv_quad_poly, deriv_quad_poly]
  dsimp only [k]; field_simp; ring
/-- Explicit form of `hamVarQ` for `quadDelayHamiltonian` with compatible coefficients. -/
theorem hamVarQ_quadDelayHamiltonian (q p : ℝ → ℝ) (t : ℝ)
    (hφ : DifferentiableAt ℝ (uncurry2 φ) ![q t, q (t - τ)])
    (hφ_plus : DifferentiableAt ℝ (uncurry2 φ) ![q (t + τ), q t]) :
    hamVarQ τ α₁ ((γ / β) * α₁) ((α / β) * α₁) α₁ (quadDelayHamiltonian α β γ α₁ φ) q p t =
      - (α₁ * (deriv p (t + τ) + ((α + γ) / β) * deriv p t + deriv p (t - τ)) +
          phiPartialQ φ (q t) (q (t - τ)) + phiPartialQMinus φ (q (t + τ)) (q t)) := by
  rw [hamVarQ_def, evalHam_add_delay, evalHam_def, hamPartialQ_def, hamPartialQMinus_def]
  simp only [quadDelayHamiltonian_apply]
  rw [((hasDerivAt_const (q t) _).fun_add (hasDerivAt_phi_fst hφ)).deriv,
    ((hasDerivAt_const (q t) _).fun_add (hasDerivAt_phi_snd hφ_plus)).deriv]; ring
/-- Smooth canonical solutions for `quadDelayHamiltonian` solve the Elsgolts equation. -/
theorem elsgoltsOperator_eq_zero_of_quadDelay_canonical (q p : ℝ → ℝ) (t : ℝ)
    (hα₁ : α₁ ≠ 0) (hβ : β ≠ 0)
    (hSol : IsDelayCanonicalHamSolution τ α₁ ((γ / β) * α₁) ((α / β) * α₁) α₁
      (quadDelayHamiltonian α β γ α₁ φ) q p)
    (hφ : DifferentiableAt ℝ (uncurry2 φ) ![q t, q (t - τ)])
    (hφ_plus : DifferentiableAt ℝ (uncurry2 φ) ![q (t + τ), q t])
    (hdq_plus : DifferentiableAt ℝ (deriv q) (t + τ)) (hdq : DifferentiableAt ℝ (deriv q) t)
    (hdq_minus : DifferentiableAt ℝ (deriv q) (t - τ))
    (hp_plus : DifferentiableAt ℝ p (t + τ)) (hp : DifferentiableAt ℝ p t)
    (hp_minus : DifferentiableAt ℝ p (t - τ)) :
    elsgoltsOperator τ (quadDelayLagrangian α β γ φ) q t = 0 := by
  have hdq_sum := ((hasDerivAt_comp_add_const t τ hdq_plus.hasDerivAt).fun_add
    (hdq.hasDerivAt.const_mul ((α + γ) / β))).fun_add
      (hasDerivAt_comp_sub_const t τ hdq_minus.hasDerivAt)
  have hp_sum := ((hasDerivAt_comp_add_const t τ hp_plus.hasDerivAt).fun_add
    (hp.hasDerivAt.const_mul ((α + γ) / β))).fun_add
      (hasDerivAt_comp_sub_const t τ hp_minus.hasDerivAt)
  have hdVarP : HasDerivAt
      (hamVarP τ α₁ ((γ / β) * α₁) ((α / β) * α₁) α₁ (quadDelayHamiltonian α β γ α₁ φ) q p) _ t :=
    ((hdq_sum.const_mul α₁).fun_sub (hp_sum.const_mul (α₁ ^ 2 / β))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        dsimp only; exact hamVarP_quadDelayHamiltonian τ α β γ α₁ φ q p s hβ)
  have hP0 : deriv (hamVarP τ α₁ ((γ / β) * α₁) ((α / β) * α₁) α₁
      (quadDelayHamiltonian α β γ α₁ φ) q p) t = 0 := by
    rw [funext fun s ↦ (hSol s).1, deriv_const']
  rw [hdVarP.deriv] at hP0; have hQ0 := (hSol t).2
  rw [hamVarQ_quadDelayHamiltonian τ α β γ α₁ φ q p t hφ hφ_plus] at hQ0
  rw [elsgoltsOperator_quadDelayLagrangian τ α β γ φ q t hφ hφ_plus hdq_plus hdq hdq_minus]
  field_simp at hP0 hQ0
  exact (mul_eq_zero.mp (show α₁ * β * _ = 0 by linear_combination -hP0 + α₁ * hQ0)).resolve_left
    (mul_ne_zero hα₁ hβ)
/-- Pointwise equivalence of canonical delay Hamiltonian and Elsgolts equations under
$p = (\beta / \alpha_1)\dot{q}$. -/
theorem quadDelay_canonical_iff_elsgolts (q p : ℝ → ℝ) (t : ℝ)
    (hα₁ : α₁ ≠ 0) (hβ : β ≠ 0) (hp : ∀ s : ℝ, p s = (β / α₁) * deriv q s)
    (hφ : DifferentiableAt ℝ (uncurry2 φ) ![q t, q (t - τ)])
    (hφ_plus : DifferentiableAt ℝ (uncurry2 φ) ![q (t + τ), q t])
    (hdq_plus : DifferentiableAt ℝ (deriv q) (t + τ)) (hdq : DifferentiableAt ℝ (deriv q) t)
    (hdq_minus : DifferentiableAt ℝ (deriv q) (t - τ)) :
    (hamVarP τ α₁ ((γ / β) * α₁) ((α / β) * α₁) α₁ (quadDelayHamiltonian α β γ α₁ φ) q p t = 0 ∧
      hamVarQ τ α₁ ((γ / β) * α₁) ((α / β) * α₁) α₁
        (quadDelayHamiltonian α β γ α₁ φ) q p t = 0) ↔
      elsgoltsOperator τ (quadDelayLagrangian α β γ φ) q t = 0 := by
  have hdp (s) (hs : DifferentiableAt ℝ (deriv q) s) :
      deriv p s = (β / α₁) * deriv (deriv q) s := by
    rw [funext hp]; exact (hs.hasDerivAt.const_mul (β / α₁)).deriv
  have hP : hamVarP τ α₁ ((γ / β) * α₁) ((α / β) * α₁) α₁
      (quadDelayHamiltonian α β γ α₁ φ) q p t = 0 := by
    rw [hamVarP_quadDelayHamiltonian τ α β γ α₁ φ q p t hβ, hp (t + τ), hp t, hp (t - τ)]
    field_simp; ring
  rw [and_iff_right hP, hamVarQ_quadDelayHamiltonian τ α β γ α₁ φ q p t hφ hφ_plus,
    elsgoltsOperator_quadDelayLagrangian τ α β γ φ q t hφ hφ_plus hdq_plus hdq hdq_minus,
    hdp (t + τ) hdq_plus, hdp t hdq, hdp (t - τ) hdq_minus]
  exact ⟨fun h ↦ by field_simp at h ⊢; linarith, fun h ↦ by field_simp at h ⊢; linarith⟩
/-- Global equivalence between the canonical delay Hamiltonian system and the Elsgolts equation with
$p = (\beta / \alpha_1)\dot{q}$. -/
theorem isDelayCanonicalHamSolution_quadDelayHamiltonian_iff (q p : ℝ → ℝ)
    (hα₁ : α₁ ≠ 0) (hβ : β ≠ 0)
    (hφ : Differentiable ℝ (uncurry2 φ)) (hdq : Differentiable ℝ (deriv q)) :
    (IsDelayCanonicalHamSolution τ α₁ ((γ / β) * α₁) ((α / β) * α₁) α₁
        (quadDelayHamiltonian α β γ α₁ φ) q p ∧ ∀ t : ℝ, p t = (β / α₁) * deriv q t) ↔
      ((∀ t : ℝ, elsgoltsOperator τ (quadDelayLagrangian α β γ φ) q t = 0) ∧
        ∀ t : ℝ, p t = (β / α₁) * deriv q t) := by
  refine and_congr_left fun hp ↦ ?_; rw [isDelayCanonicalHamSolution_iff]
  exact forall_congr' fun t ↦ quadDelay_canonical_iff_elsgolts τ α β γ α₁ φ q p t hα₁ hβ hp
    (hφ _) (hφ _) (hdq (t + τ)) (hdq t) (hdq (t - τ))
end QuadDelay
end Papers.arxiv_2510_25391

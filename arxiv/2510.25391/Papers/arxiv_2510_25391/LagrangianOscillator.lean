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

public import Papers.arxiv_2510_25391.LagrangianNoether
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Example: The Delay Oscillator via Noether's Theorem and Algebraic Cauchy Recursion

Formalizes Subsection 5.5 of Dorodnitsyn, Kozlov, and Meleshko
(`arXiv:2510.25391v3`), under standard Lean axioms.

## Main declarations

* Oscillator Lagrangian, nondegeneracy, and Elsgolts equation `(5.25)`: `lagOscLagrangian`,
  `isNondegenerateDelayLagrangian_lagOscLagrangian`, `elsgoltsOperator_lagOscLagrangian`,
  `IsLagOscElsgoltsSolution`, `lagOscTwoDelayRHS`,
  `isLagOscElsgoltsSolution_iff_isTwoDelaySecondOrderSolution`.
* Symmetries $X_1, X_2, X_3, X_4$ and first integrals $I_1, I_2, I_3$: `lagOscXi1`–`lagOscEta4`,
  `lagOsc_X1_divergence_invariance`, `lagOscI1`, `lagOscI1_deriv_eq_zero_via_noether`,
  `lagOsc_X2_divergence_invariance`, `lagOscI2`, `lagOscI2_deriv_eq_zero_via_noether`,
  `lagrangianHorizontalVar_lagOscLagrangian`, `lagOsc_X3_invariance`, `lagOscI3`,
  `lagOscI3_deriv_eq_zero_via_noether`, `lagOsc_vertical_not_implies_horizontalVar`,
  `lagOsc_X4_scaling`, `lagOsc_two_mul_not_divergence`.
* Algebraic Cauchy recursion `(5.30)` and initial-data constants:
  `lagOsc_sum_eq_of_first_integrals`, `lagOsc_shifted_recursion`, `lagOsc_step_one_solution`,
  `lagOsc_step_two_solution`, `lagOsc_n_step_solution`, `lagOsc_constants_from_initial_data`,
  `lagOsc_cauchy_n_step_of_elsgolts`, `lagOsc_unrotated_initial_constants_counterexample`.

## Formalization Notes

* In Subsection 5.5 (`arXiv:2510.25391v1`, lines 1837–1840), the unrotated initial-data formulas
  $A = \dot{\varphi}(0) + \dot{\varphi}(-2\tau)$, $B = -\varphi(0) - \varphi(-2\tau)$ omit the
  $\tau$-rotation $(I_1(-\tau), I_2(-\tau)) = (\cos\tau\,A_0 - \sin\tau\,B_0,
  -\sin\tau\,A_0 - \cos\tau\,B_0)$ (`lagOsc_constants_from_initial_data`, disproved at
  $\tau = \pi, u = \varphi = \sin$ by `lagOsc_unrotated_initial_constants_counterexample`).
-/

public section
open scoped ContDiff Topology
namespace Papers.arxiv_2510_25391

private theorem hasDerivAt_sub_delay {g : ℝ → ℝ} {g' t τ : ℝ} (hg : HasDerivAt g g' (t - τ)) :
    HasDerivAt (fun s ↦ g (s - τ)) g' t :=
  (HasDerivAt.comp t hg ((hasDerivAt_id t).sub_const τ)).congr_deriv (mul_one g')
private theorem hasDerivAt_add_delay {g : ℝ → ℝ} {g' t τ : ℝ} (hg : HasDerivAt g g' (t + τ)) :
    HasDerivAt (fun s ↦ g (s + τ)) g' t :=
  (HasDerivAt.comp t hg ((hasDerivAt_id t).add_const τ)).congr_deriv (mul_one g')

/-! ### Delay Oscillator Lagrangian, Partial Derivatives, Nondegeneracy, and Generators -/

/-- Delay oscillator Lagrangian $L = \dot{u}\dot{u}^- - u u^-$. -/
def lagOscLagrangian : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ := fun _ _ u um du dum ↦ du * dum - u * um
theorem lagOscLagrangian_def : lagOscLagrangian = fun _ _ u um du dum ↦ du * dum - u * um := by rfl
@[simp, grind =] theorem lagOscLagrangian_apply (t tm u um du dum : ℝ) :
    lagOscLagrangian t tm u um du dum = du * dum - u * um := by rfl
@[simp, grind =] theorem evalLag_lagOscLagrangian (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    evalLag τ lagOscLagrangian u t = deriv u t * deriv u (t - τ) - u t * u (t - τ) := by
  rw [evalLag_def, lagOscLagrangian_apply]
theorem contDiff_uncurry6_lagOscLagrangian {n : WithTop ℕ∞} :
    ContDiff ℝ n (uncurry6 lagOscLagrangian) :=
  ((contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 4).mul (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 5)).sub
    ((contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 2).mul (contDiff_apply ℝ (fun _ : Fin 6 ↦ ℝ) 3))

@[simp] theorem lagPartialT_lagOscLagrangian (t tm u um du dum : ℝ) :
    lagPartialT lagOscLagrangian t tm u um du dum = 0 := by
  rw [lagPartialT_def]; exact deriv_const t (du * dum - u * um)
@[simp] theorem lagPartialTMinus_lagOscLagrangian (t tm u um du dum : ℝ) :
    lagPartialTMinus lagOscLagrangian t tm u um du dum = 0 := by
  rw [lagPartialTMinus_def]; exact deriv_const tm (du * dum - u * um)
@[simp] theorem lagPartialU_lagOscLagrangian (t tm u um du dum : ℝ) :
    lagPartialU lagOscLagrangian t tm u um du dum = -um := by
  have hd : HasDerivAt (fun s ↦ du * dum - s * um) (0 - 1 * um) u :=
    (hasDerivAt_const u (du * dum)).sub ((hasDerivAt_id u).mul_const um)
  rw [lagPartialU_def, lagOscLagrangian_def, hd.deriv]; ring
@[simp] theorem lagPartialUMinus_lagOscLagrangian (t tm u um du dum : ℝ) :
    lagPartialUMinus lagOscLagrangian t tm u um du dum = -u := by
  have hd : HasDerivAt (fun s ↦ du * dum - u * s) (0 - u * 1) um :=
    (hasDerivAt_const um (du * dum)).sub ((hasDerivAt_id um).const_mul u)
  rw [lagPartialUMinus_def, lagOscLagrangian_def, hd.deriv]; ring
@[simp] theorem lagPartialDu_lagOscLagrangian (t tm u um du dum : ℝ) :
    lagPartialDu lagOscLagrangian t tm u um du dum = dum := by
  have hd : HasDerivAt (fun s ↦ s * dum - u * um) (1 * dum - 0) du :=
    ((hasDerivAt_id du).mul_const dum).sub (hasDerivAt_const du (u * um))
  rw [lagPartialDu_def, lagOscLagrangian_def, hd.deriv]; ring
@[simp] theorem lagPartialDuMinus_lagOscLagrangian (t tm u um du dum : ℝ) :
    lagPartialDuMinus lagOscLagrangian t tm u um du dum = du := by
  have hd : HasDerivAt (fun s ↦ du * s - u * um) (du * 1 - 0) dum :=
    ((hasDerivAt_id dum).const_mul du).sub (hasDerivAt_const dum (u * um))
  rw [lagPartialDuMinus_def, lagOscLagrangian_def, hd.deriv]; ring

/-- Nondegeneracy of the delay oscillator Lagrangian $L = \dot{u}\dot{u}^- - u u^-$. -/
theorem isNondegenerateDelayLagrangian_lagOscLagrangian :
    IsNondegenerateDelayLagrangian lagOscLagrangian :=
  (isNondegenerateDelayLagrangian_iff _).mpr
    ⟨⟨0, 0, 0, 1, 0, 0, by simp⟩, ⟨0, 0, 1, 0, 0, 0, by simp⟩⟩

/-- Time-component $\xi_1 = 0$ of $X_1 = \cos t\,\partial_u$. -/
def lagOscXi1 : ℝ → ℝ → ℝ := fun _ _ ↦ 0
/-- State-component $\eta_1 = \cos t$ of $X_1 = \cos t\,\partial_u$. -/
noncomputable def lagOscEta1 : ℝ → ℝ → ℝ := fun t _ ↦ Real.cos t
/-- Time-component $\xi_2 = 0$ of $X_2 = \sin t\,\partial_u$. -/
def lagOscXi2 : ℝ → ℝ → ℝ := fun _ _ ↦ 0
/-- State-component $\eta_2 = \sin t$ of $X_2 = \sin t\,\partial_u$. -/
noncomputable def lagOscEta2 : ℝ → ℝ → ℝ := fun t _ ↦ Real.sin t
/-- Time-component $\xi_3 = 1$ of $X_3 = \partial_t$. -/
def lagOscXi3 : ℝ → ℝ → ℝ := fun _ _ ↦ 1
/-- State-component $\eta_3 = 0$ of $X_3 = \partial_t$. -/
def lagOscEta3 : ℝ → ℝ → ℝ := fun _ _ ↦ 0
/-- Time-component $\xi_4 = 0$ of $X_4 = u\,\partial_u$. -/
def lagOscXi4 : ℝ → ℝ → ℝ := fun _ _ ↦ 0
/-- State-component $\eta_4 = u$ of $X_4 = u\,\partial_u$. -/
def lagOscEta4 : ℝ → ℝ → ℝ := fun _ u ↦ u
@[simp] theorem lagOscXi1_apply (t u : ℝ) : lagOscXi1 t u = 0 := by rfl
@[simp] theorem lagOscEta1_apply (t u : ℝ) : lagOscEta1 t u = Real.cos t := by rfl
@[simp] theorem lagOscXi2_apply (t u : ℝ) : lagOscXi2 t u = 0 := by rfl
@[simp] theorem lagOscEta2_apply (t u : ℝ) : lagOscEta2 t u = Real.sin t := by rfl
@[simp] theorem lagOscXi3_apply (t u : ℝ) : lagOscXi3 t u = 1 := by rfl
@[simp] theorem lagOscEta3_apply (t u : ℝ) : lagOscEta3 t u = 0 := by rfl
@[simp] theorem lagOscXi4_apply (t u : ℝ) : lagOscXi4 t u = 0 := by rfl
@[simp] theorem lagOscEta4_apply (t u : ℝ) : lagOscEta4 t u = u := by rfl

private theorem diffAt_lagOsc_partialDu {τ t : ℝ} {u : ℝ → ℝ}
    (hdum : DifferentiableAt ℝ (deriv u) (t - τ)) :
    DifferentiableAt ℝ (evalLag τ (lagPartialDu lagOscLagrangian) u) t := by
  rw [show evalLag τ (lagPartialDu lagOscLagrangian) u = fun s ↦ deriv u (s - τ) from
    funext fun s ↦ by rw [evalLag_def]; simp]
  exact (hasDerivAt_sub_delay hdum.hasDerivAt).differentiableAt
private theorem diffAt_lagOsc_partialDuPlus {τ t : ℝ} {u : ℝ → ℝ}
    (hdup : DifferentiableAt ℝ (deriv u) (t + τ)) :
    DifferentiableAt ℝ (fun s ↦ evalLag τ (lagPartialDuMinus lagOscLagrangian) u (s + τ)) t := by
  rw [show (fun s ↦ evalLag τ (lagPartialDuMinus lagOscLagrangian) u (s + τ)) =
    fun s ↦ deriv u (s + τ) from funext fun s ↦ by rw [evalLag_add_delay]; simp]
  exact (hasDerivAt_add_delay hdup.hasDerivAt).differentiableAt

/-! ### Elsgolts Equation and Two-Delay DODE Bridge -/

/-- Elsgolts operator $\delta L / \delta u = -u^- - u^+ - \ddot{u}^- - \ddot{u}^+$ (`(5.25)`). -/
theorem elsgoltsOperator_lagOscLagrangian (τ : ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hdum : DifferentiableAt ℝ (deriv u) (t - τ)) (hdup : DifferentiableAt ℝ (deriv u) (t + τ)) :
    elsgoltsOperator τ lagOscLagrangian u t =
      - u (t - τ) - u (t + τ) - deriv (deriv u) (t - τ) - deriv (deriv u) (t + τ) := by
  have hm : (fun s ↦ evalLag τ (lagPartialDu lagOscLagrangian) u s +
      evalLag τ (lagPartialDuMinus lagOscLagrangian) u (s + τ)) =
      fun s ↦ deriv u (s - τ) + deriv u (s + τ) :=
    funext fun s ↦ by rw [evalLag_add_delay, evalLag_def]; simp
  have hd : HasDerivAt (fun s ↦ deriv u (s - τ) + deriv u (s + τ))
      (deriv (deriv u) (t - τ) + deriv (deriv u) (t + τ)) t :=
    (hasDerivAt_sub_delay hdum.hasDerivAt).add (hasDerivAt_add_delay hdup.hasDerivAt)
  rw [elsgoltsOperator_def, hm, hd.deriv, evalLag_add_delay, evalLag_def]; simp; ring

/-- Pointwise solution predicate $u^+ + u^- + \ddot{u}^+ + \ddot{u}^- = 0$ for `(5.25)`. -/
def IsLagOscElsgoltsSolution (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : Prop :=
  u (t + τ) + u (t - τ) + deriv (deriv u) (t + τ) + deriv (deriv u) (t - τ) = 0
@[simp, grind =] theorem isLagOscElsgoltsSolution_iff (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    IsLagOscElsgoltsSolution τ u t ↔
      u (t + τ) + u (t - τ) + deriv (deriv u) (t + τ) + deriv (deriv u) (t - τ) = 0 := by rfl
theorem elsgoltsOperator_eq_zero_iff_isLagOscElsgoltsSolution (τ : ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hdum : DifferentiableAt ℝ (deriv u) (t - τ)) (hdup : DifferentiableAt ℝ (deriv u) (t + τ)) :
    elsgoltsOperator τ lagOscLagrangian u t = 0 ↔ IsLagOscElsgoltsSolution τ u t := by
  rw [elsgoltsOperator_lagOscLagrangian τ u t hdum hdup, isLagOscElsgoltsSolution_iff]
  constructor <;> intro h <;> linarith

/-- Explicit two-delay second-order RHS $F = -(\ddot{u}^- + u^+ + u^-)$ for $\ddot{u}^+ = F$. -/
def lagOscTwoDelayRHS : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun _ _ _ up _ um _ _ _ _ ddum ↦ -(ddum + up + um)
@[simp, grind =] theorem lagOscTwoDelayRHS_apply (tp t tm up u um dup du dum ddu ddum : ℝ) :
    lagOscTwoDelayRHS tp t tm up u um dup du dum ddu ddum = -(ddum + up + um) := by rfl
theorem isNondegenerateTwoDelayRHS_lagOscTwoDelayRHS :
    IsNondegenerateTwoDelayRHS lagOscTwoDelayRHS := by
  rw [isNondegenerateTwoDelayRHS_iff]; refine ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, ?_⟩
  have hneg : HasDerivAt (fun s : ℝ ↦ -s) (-1) 0 := (hasDerivAt_id (0 : ℝ)).neg
  simp only [lagOscTwoDelayRHS_apply, zero_add, add_zero, hneg.deriv, deriv_const]; norm_num
theorem isLagOscElsgoltsSolution_iff_isTwoDelaySecondOrderSolution (τ : ℝ) (I : Set ℝ)
    (u : ℝ → ℝ) : (∀ t ∈ I, IsLagOscElsgoltsSolution τ u t) ↔
      IsTwoDelaySecondOrderSolution τ lagOscTwoDelayRHS I u := by
  rw [isTwoDelaySecondOrderSolution_iff]; refine forall₂_congr fun t _ ↦ ?_
  rw [isLagOscElsgoltsSolution_iff, lagOscTwoDelayRHS_apply]; constructor <;> intro h <;> linarith

/-! ### Private Harmonic-Mode Helpers for Symmetries $X_1$ and $X_2$ -/

private theorem harmonic_div_invariance {a b : ℝ → ℝ} (ha : ∀ s, HasDerivAt a (-b s) s)
    (hb : ∀ s, HasDerivAt b (a s) s) {τ t : ℝ} {u V : ℝ → ℝ}
    (hV : ∀ s, V s = -b (s - τ) * u s - b s * u (s - τ))
    (hu : DifferentiableAt ℝ u t) (hum : DifferentiableAt ℝ u (t - τ)) :
    lagInvarianceLHS τ lagOscLagrangian (fun _ _ ↦ 0) (fun s _ ↦ a s) u t = deriv V t := by
  have hdV : HasDerivAt (fun s ↦ -b (s - τ) * u s - b s * u (s - τ))
      ((-a (t - τ) * u t + -b (t - τ) * deriv u t) - (a t * u (t - τ) + b t * deriv u (t - τ))) t :=
    (((hasDerivAt_sub_delay (hb (t - τ))).neg).mul hu.hasDerivAt).sub
      ((hb t).mul (hasDerivAt_sub_delay hum.hasDerivAt))
  rw [funext hV, hdV.deriv, lagInvarianceLHS_def, lagProlongedX_def, lagZeta1_def, lagZeta1_def,
    show lagEta (fun s _ ↦ a s) u = a from funext fun _ ↦ by simp,
    show lagXi (fun _ _ ↦ (0 : ℝ)) u = fun _ ↦ 0 from funext fun _ ↦ by simp, deriv_const,
    (ha t).deriv, (ha (t - τ)).deriv, evalLag_def, evalLag_def, evalLag_def, evalLag_def,
    evalLag_def, evalLag_def, evalLag_def]; simp; ring

private theorem harmonic_diffTerm {a b : ℝ → ℝ} (ha : ∀ s, HasDerivAt a (-b s) s)
    (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagNoetherDiffTerm τ lagOscLagrangian (fun _ _ ↦ 0) (fun s _ ↦ a s) u t =
      -a (t - τ) * u t - b (t - τ) * deriv u t := by
  rw [lagNoetherDiffTerm_def, lagZeta1_def,
    show lagEta (fun s _ ↦ a s) u = a from funext fun _ ↦ by simp,
    show lagXi (fun _ _ ↦ (0 : ℝ)) u = fun _ ↦ 0 from funext fun _ ↦ by simp, deriv_const,
    (ha (t - τ)).deriv, evalLag_def, evalLag_def, evalLag_def]; simp; ring

private theorem harmonic_dd_relation {a b : ℝ → ℝ} (ha : ∀ s, HasDerivAt a (-b s) s)
    (hb : ∀ s, HasDerivAt b (a s) s) {τ t : ℝ} {u C : ℝ → ℝ}
    (hC : ∀ s, C s = a s * (deriv u (s + τ) + deriv u (s - τ)) + b (s - τ) * u s + b s * u (s - τ))
    (hu : DifferentiableAt ℝ u t) (hum : DifferentiableAt ℝ u (t - τ))
    (hdu : DifferentiableAt ℝ (deriv u) t) (hdum : DifferentiableAt ℝ (deriv u) (t - τ))
    (hdup : DifferentiableAt ℝ (deriv u) (t + τ)) (hSol : IsLagOscElsgoltsSolution τ u t) :
    deriv C t =
      shiftDiffOp τ (lagNoetherDiffTerm τ lagOscLagrangian (fun _ _ ↦ 0) (fun s _ ↦ a s) u) t := by
  let V : ℝ → ℝ := fun s ↦ -b (s - τ) * u s - b s * u (s - τ)
  have hV : DifferentiableAt ℝ V t :=
    ((hasDerivAt_sub_delay (hb (t - τ))).differentiableAt.neg.mul hu).sub
      ((hb t).differentiableAt.mul (hasDerivAt_sub_delay hum.hasDerivAt).differentiableAt)
  have hNoe := lagrangian_noether_divergence τ lagOscLagrangian (fun _ _ ↦ 0) (fun s _ ↦ a s) u
    V (fun _ ↦ 0) t hu hum hdu hdum
    ((contDiff_uncurry6_lagOscLagrangian (n := 1)).differentiable one_ne_zero _)
    (by rw [lagXi_def]; exact differentiableAt_const 0)
    (by rw [lagEta_def]; exact (ha t).differentiableAt)
    (diffAt_lagOsc_partialDu hdum) (diffAt_lagOsc_partialDuPlus hdup) hV
    (by rw [harmonic_div_invariance ha hb (fun _ ↦ rfl) hu hum]; ring)
    (by rw [lagrangianLocalExtremal_def,
      (elsgoltsOperator_eq_zero_iff_isLagOscElsgoltsSolution τ u t hdum hdup).mpr hSol]; simp)
  have hEq : (fun s ↦ lagNoetherCurrent τ lagOscLagrangian (fun _ _ ↦ 0) (fun s _ ↦ a s) u s -
      V s) = C := funext fun s ↦ by
    rw [hC, lagNoetherCurrent_def, evalLag_add_delay, evalLag_def, evalLag_def]; simp [V]; ring
  simpa only [hEq, sub_zero] using hNoe

private theorem harmonic_shiftDiffOp_P {a b : ℝ → ℝ} (ha : ∀ s, HasDerivAt a (-b s) s)
    (hb : ∀ s, HasDerivAt b (a s) s) {τ t : ℝ} {u Q : ℝ → ℝ}
    (hQ : ∀ s, Q s = -b s * u (s + τ) + b (s - τ) * u s)
    (hu : DifferentiableAt ℝ u t) (hup : DifferentiableAt ℝ u (t + τ)) :
    shiftDiffOp τ (lagNoetherDiffTerm τ lagOscLagrangian (fun _ _ ↦ 0) (fun s _ ↦ a s) u) t =
      deriv Q t := by
  have hd : HasDerivAt (fun s ↦ -b s * u (s + τ) + b (s - τ) * u s)
      ((-a t * u (t + τ) + -b t * deriv u (t + τ)) + (a (t - τ) * u t + b (t - τ) * deriv u t)) t :=
    (((hb t).neg).mul (hasDerivAt_add_delay hup.hasDerivAt)).add
      ((hasDerivAt_sub_delay (hb (t - τ))).mul hu.hasDerivAt)
  rw [funext hQ, hd.deriv, shiftDiffOp_apply, harmonic_diffTerm ha, harmonic_diffTerm ha,
    add_sub_cancel_right]; ring

private theorem harmonic_I_deriv_eq {a b : ℝ → ℝ} (ha : ∀ s, HasDerivAt a (-b s) s)
    (hb : ∀ s, HasDerivAt b (a s) s) {τ t : ℝ} {u J : ℝ → ℝ}
    (hJ : ∀ s, J s = a s * (deriv u (s + τ) + deriv u (s - τ)) + b s * (u (s + τ) + u (s - τ)))
    (hup : DifferentiableAt ℝ u (t + τ)) (hum : DifferentiableAt ℝ u (t - τ))
    (hdup : DifferentiableAt ℝ (deriv u) (t + τ)) (hdum : DifferentiableAt ℝ (deriv u) (t - τ)) :
    deriv J t =
      a t * (u (t + τ) + u (t - τ) + deriv (deriv u) (t + τ) + deriv (deriv u) (t - τ)) := by
  have hd : HasDerivAt
      (fun s ↦ a s * (deriv u (s + τ) + deriv u (s - τ)) + b s * (u (s + τ) + u (s - τ)))
      ((-b t * (deriv u (t + τ) + deriv u (t - τ)) +
          a t * (deriv (deriv u) (t + τ) + deriv (deriv u) (t - τ))) +
        (a t * (u (t + τ) + u (t - τ)) + b t * (deriv u (t + τ) + deriv u (t - τ)))) t :=
    ((ha t).mul ((hasDerivAt_add_delay hdup.hasDerivAt).add
      (hasDerivAt_sub_delay hdum.hasDerivAt))).add
      ((hb t).mul ((hasDerivAt_add_delay hup.hasDerivAt).add (hasDerivAt_sub_delay hum.hasDerivAt)))
  rw [funext hJ, hd.deriv]; ring

private theorem harmonic_I_via_noether {a b : ℝ → ℝ} (ha : ∀ s, HasDerivAt a (-b s) s)
    (hb : ∀ s, HasDerivAt b (a s) s) {τ t : ℝ} {u J : ℝ → ℝ}
    (hJ : ∀ s, J s = a s * (deriv u (s + τ) + deriv u (s - τ)) + b s * (u (s + τ) + u (s - τ)))
    (hu : DifferentiableAt ℝ u t) (hup : DifferentiableAt ℝ u (t + τ))
    (hum : DifferentiableAt ℝ u (t - τ)) (hdu : DifferentiableAt ℝ (deriv u) t)
    (hdum : DifferentiableAt ℝ (deriv u) (t - τ)) (hdup : DifferentiableAt ℝ (deriv u) (t + τ))
    (hSol : IsLagOscElsgoltsSolution τ u t) : deriv J t = 0 := by
  let C := fun s ↦ a s * (deriv u (s + τ) + deriv u (s - τ)) + b (s - τ) * u s + b s * u (s - τ)
  let Q := fun s ↦ -b s * u (s + τ) + b (s - τ) * u s
  have hC : DifferentiableAt ℝ C t :=
    (((ha t).differentiableAt.mul ((hasDerivAt_add_delay hdup.hasDerivAt).differentiableAt.add
      (hasDerivAt_sub_delay hdum.hasDerivAt).differentiableAt)).add
      ((hasDerivAt_sub_delay (hb (t - τ))).differentiableAt.mul hu)).add
      ((hb t).differentiableAt.mul (hasDerivAt_sub_delay hum.hasDerivAt).differentiableAt)
  have hQ : DifferentiableAt ℝ Q t :=
    ((hb t).differentiableAt.neg.mul (hasDerivAt_add_delay hup.hasDerivAt).differentiableAt).add
      ((hasDerivAt_sub_delay (hb (t - τ))).differentiableAt.mul hu)
  have hsub : HasDerivAt (fun s ↦ C s - Q s) (deriv C t - deriv Q t) t :=
    hC.hasDerivAt.sub hQ.hasDerivAt
  rw [show J = fun s ↦ C s - Q s from funext fun s ↦ by rw [hJ]; dsimp [C, Q]; ring, hsub.deriv,
    harmonic_dd_relation ha hb (fun _ ↦ rfl) hu hum hdu hdum hdup hSol,
    harmonic_shiftDiffOp_P ha hb (fun _ ↦ rfl) hu hup, sub_self]

private theorem deriv_affine1 (c d e x : ℝ) : deriv (fun s ↦ c + d * (s + e)) x = d := by
  have hd : HasDerivAt (fun s ↦ c + d * (s + e)) (0 + d * (1 + 0)) x :=
    (hasDerivAt_const x c).add (((hasDerivAt_id x).add (hasDerivAt_const x e)).const_mul d)
  rw [hd.deriv]; ring
private theorem deriv_affine2 (c d e x : ℝ) : deriv (fun s ↦ c + d * (e + s)) x = d := by
  rw [show (fun s ↦ c + d * (e + s)) = fun s ↦ c + d * (s + e) from funext fun _ ↦ by ring]
  exact deriv_affine1 c d e x

private theorem harmonic_isDifferentialFirstIntegral {a b : ℝ → ℝ}
    (ha : ∀ s, HasDerivAt a (-b s) s) (hb : ∀ s, HasDerivAt b (a s) s) (τ : ℝ) (I : Set ℝ)
    {J : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ}
    (hJ : J = fun _ t _ up _ um dup _ dum ↦ a t * (dup + dum) + b t * (up + um)) :
    IsDifferentialFirstIntegral τ lagOscTwoDelayRHS I J := by
  rw [hJ, isDifferentialFirstIntegral_iff]; intro u hSol t ht
  have hF := (isTwoDelaySecondOrderSolution_iff τ lagOscTwoDelayRHS I u).mp hSol t ht
  rw [lagOscTwoDelayRHS_apply] at hF
  have hp1 : deriv (fun s ↦ a s * (deriv u (t + τ) + deriv u (t - τ)) +
      b s * (u (t + τ) + u (t - τ))) t =
      -b t * (deriv u (t + τ) + deriv u (t - τ)) + a t * (u (t + τ) + u (t - τ)) :=
    (((ha t).mul_const _).add ((hb t).mul_const _)).deriv
  have hp6 : ∀ e x, deriv (fun s ↦ a t * (s + e) + b t * (u (t + τ) + u (t - τ))) x = a t :=
    fun e x ↦ by rw [funext fun s ↦ add_comm (a t * (s + e)) _]; exact deriv_affine1 _ _ _ _
  have hp8 : ∀ e x, deriv (fun s ↦ a t * (e + s) + b t * (u (t + τ) + u (t - τ))) x = a t :=
    fun e x ↦ by rw [funext fun s ↦ add_comm (a t * (e + s)) _]; exact deriv_affine2 _ _ _ _
  rw [evalTotalDerivFirstOrderJet_def, totalDerivFirstOrderJet_def]
  simp only [deriv_const, hp1, deriv_affine1, deriv_affine2, hp6, hp8, hF]; ring

private theorem hasDerivAt_sin_neg_neg_cos (s : ℝ) : HasDerivAt Real.sin (- -Real.cos s) s :=
  (Real.hasDerivAt_sin s).congr_deriv (neg_neg _).symm
private theorem hasDerivAt_neg_cos (s : ℝ) : HasDerivAt (fun r ↦ -Real.cos r) (Real.sin s) s :=
  ((Real.hasDerivAt_cos s).neg).congr_deriv (neg_neg _)

/-! ### Symmetry $X_1 = \cos t\,\partial_u$ and First Integral $I_1$ -/

/-- Divergence jet $V_1 = -\sin t^-\,u - \sin t\,u^-$ for $X_1 = \cos t\,\partial_u$. -/
noncomputable def lagOscDivJet1 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun _ t tm _ u um _ _ _ ↦ -Real.sin tm * u - Real.sin t * um
@[simp, grind =] theorem lagOscDivJet1_apply (tp t tm up u um dup du dum : ℝ) :
    lagOscDivJet1 tp t tm up u um dup du dum = -Real.sin tm * u - Real.sin t * um := by rfl
theorem lagOsc_X1_divergence_invariance (τ : ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hu : DifferentiableAt ℝ u t) (hum : DifferentiableAt ℝ u (t - τ)) :
    lagInvarianceLHS τ lagOscLagrangian lagOscXi1 lagOscEta1 u t =
      deriv (evalFirstOrderJet τ u lagOscDivJet1) t :=
  harmonic_div_invariance Real.hasDerivAt_cos Real.hasDerivAt_sin (fun _ ↦ by simp) hu hum
theorem isDivergenceInvariantDelayLagrangian_lagOsc_X1 (τ : ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hu : DifferentiableAt ℝ u t) (hum : DifferentiableAt ℝ u (t - τ)) :
    IsDivergenceInvariantDelayLagrangian τ lagOscLagrangian lagOscXi1 lagOscEta1 lagOscDivJet1
      (fun _ _ _ _ _ _ _ _ ↦ 0) u t := by
  rw [isDivergenceInvariantDelayLagrangian_iff, lagOsc_X1_divergence_invariance τ u t hu hum]; simp

/-- Continuous current $C_1 = \cos t(\dot{u}^+ + \dot{u}^-) + \sin t^-\,u + \sin t\,u^-$. -/
noncomputable def lagOscC1 (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.cos t * (deriv u (t + τ) + deriv u (t - τ)) + Real.sin (t - τ) * u t + Real.sin t * u (t - τ)
theorem lagOscC1_def (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : lagOscC1 τ u t = Real.cos t *
    (deriv u (t + τ) + deriv u (t - τ)) + Real.sin (t - τ) * u t + Real.sin t * u (t - τ) := by rfl
theorem lagOscC1_eq_noether_sub_div (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagOscC1 τ u t = lagNoetherCurrent τ lagOscLagrangian lagOscXi1 lagOscEta1 u t -
      evalFirstOrderJet τ u lagOscDivJet1 t := by
  rw [lagOscC1_def, lagNoetherCurrent_def, evalLag_add_delay, evalLag_def, evalLag_def]; simp; ring
theorem lagNoetherDiffTerm_lagOsc_X1 (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagNoetherDiffTerm τ lagOscLagrangian lagOscXi1 lagOscEta1 u t =
      -Real.cos (t - τ) * u t - Real.sin (t - τ) * deriv u t :=
  harmonic_diffTerm Real.hasDerivAt_cos τ u t
theorem lagOsc_X1_dd_relation (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) (hu : DifferentiableAt ℝ u t)
    (hum : DifferentiableAt ℝ u (t - τ)) (hdu : DifferentiableAt ℝ (deriv u) t)
    (hdum : DifferentiableAt ℝ (deriv u) (t - τ)) (hdup : DifferentiableAt ℝ (deriv u) (t + τ))
    (hSol : IsLagOscElsgoltsSolution τ u t) : deriv (lagOscC1 τ u) t =
      shiftDiffOp τ (lagNoetherDiffTerm τ lagOscLagrangian lagOscXi1 lagOscEta1 u) t :=
  harmonic_dd_relation Real.hasDerivAt_cos Real.hasDerivAt_sin (lagOscC1_def τ u)
    hu hum hdu hdum hdup hSol
theorem lagOsc_X1_shiftDiffOp_P1 (τ : ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hu : DifferentiableAt ℝ u t) (hup : DifferentiableAt ℝ u (t + τ)) :
    shiftDiffOp τ (lagNoetherDiffTerm τ lagOscLagrangian lagOscXi1 lagOscEta1 u) t =
      deriv (fun s ↦ -Real.sin s * u (s + τ) + Real.sin (s - τ) * u s) t :=
  harmonic_shiftDiffOp_P Real.hasDerivAt_cos Real.hasDerivAt_sin (fun _ ↦ rfl) hu hup

/-- First integral $I_1 = \cos t(\dot{u}^+ + \dot{u}^-) + \sin t(u^+ + u^-)$ along $u$. -/
noncomputable def lagOscI1 (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.cos t * (deriv u (t + τ) + deriv u (t - τ)) + Real.sin t * (u (t + τ) + u (t - τ))
theorem lagOscI1_def (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : lagOscI1 τ u t =
    Real.cos t * (deriv u (t + τ) + deriv u (t - τ)) + Real.sin t * (u (t + τ) + u (t - τ)) := by
  rfl
/-- Nine-argument first-order jet lift of $I_1$. -/
noncomputable def lagOscI1Jet : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun _ t _ up _ um dup _ dum ↦ Real.cos t * (dup + dum) + Real.sin t * (up + um)
@[simp, grind =] theorem lagOscI1Jet_apply (tp t tm up u um dup du dum : ℝ) :
    lagOscI1Jet tp t tm up u um dup du dum = Real.cos t * (dup + dum) + Real.sin t * (up + um) := by
  rfl
@[grind =] theorem evalFirstOrderJet_lagOscI1Jet (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    evalFirstOrderJet τ u lagOscI1Jet t = lagOscI1 τ u t := by
  rw [evalFirstOrderJet_def, lagOscI1Jet_apply, lagOscI1_def]
theorem differentiable_uncurry9_lagOscI1Jet : Differentiable ℝ (uncurry9 lagOscI1Jet) :=
  ((Real.differentiable_cos.comp (differentiable_apply 1)).mul
    ((differentiable_apply 6).add (differentiable_apply 8))).add
    ((Real.differentiable_sin.comp (differentiable_apply 1)).mul
      ((differentiable_apply 3).add (differentiable_apply 5)))
theorem lagOscI1_deriv_eq (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) (hup : DifferentiableAt ℝ u (t + τ))
    (hum : DifferentiableAt ℝ u (t - τ)) (hdup : DifferentiableAt ℝ (deriv u) (t + τ))
    (hdum : DifferentiableAt ℝ (deriv u) (t - τ)) : deriv (lagOscI1 τ u) t = Real.cos t *
      (u (t + τ) + u (t - τ) + deriv (deriv u) (t + τ) + deriv (deriv u) (t - τ)) :=
  harmonic_I_deriv_eq Real.hasDerivAt_cos Real.hasDerivAt_sin (lagOscI1_def τ u) hup hum hdup hdum
theorem lagOscI1_deriv_eq_zero (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) (hup : DifferentiableAt ℝ u (t + τ))
    (hum : DifferentiableAt ℝ u (t - τ)) (hdup : DifferentiableAt ℝ (deriv u) (t + τ))
    (hdum : DifferentiableAt ℝ (deriv u) (t - τ)) (hSol : IsLagOscElsgoltsSolution τ u t) :
    deriv (lagOscI1 τ u) t = 0 := by
  rw [lagOscI1_deriv_eq τ u t hup hum hdup hdum, (isLagOscElsgoltsSolution_iff τ u t).mp hSol,
    mul_zero]
theorem lagOscI1_deriv_eq_zero_via_noether (τ : ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hu : DifferentiableAt ℝ u t) (hup : DifferentiableAt ℝ u (t + τ))
    (hum : DifferentiableAt ℝ u (t - τ)) (hdu : DifferentiableAt ℝ (deriv u) t)
    (hdum : DifferentiableAt ℝ (deriv u) (t - τ)) (hdup : DifferentiableAt ℝ (deriv u) (t + τ))
    (hSol : IsLagOscElsgoltsSolution τ u t) : deriv (lagOscI1 τ u) t = 0 :=
  harmonic_I_via_noether Real.hasDerivAt_cos Real.hasDerivAt_sin (lagOscI1_def τ u)
    hu hup hum hdu hdum hdup hSol
theorem isDifferentialFirstIntegral_lagOscI1Jet (τ : ℝ) (I : Set ℝ) :
    IsDifferentialFirstIntegral τ lagOscTwoDelayRHS I lagOscI1Jet :=
  harmonic_isDifferentialFirstIntegral Real.hasDerivAt_cos Real.hasDerivAt_sin τ I rfl

/-! ### Symmetry $X_2 = \sin t\,\partial_u$ and First Integral $I_2$ -/

/-- Divergence jet $V_2 = \cos t^-\,u + \cos t\,u^-$ for $X_2 = \sin t\,\partial_u$. -/
noncomputable def lagOscDivJet2 : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun _ t tm _ u um _ _ _ ↦ Real.cos tm * u + Real.cos t * um
@[simp, grind =] theorem lagOscDivJet2_apply (tp t tm up u um dup du dum : ℝ) :
    lagOscDivJet2 tp t tm up u um dup du dum = Real.cos tm * u + Real.cos t * um := by rfl
theorem lagOsc_X2_divergence_invariance (τ : ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hu : DifferentiableAt ℝ u t) (hum : DifferentiableAt ℝ u (t - τ)) :
    lagInvarianceLHS τ lagOscLagrangian lagOscXi2 lagOscEta2 u t =
      deriv (evalFirstOrderJet τ u lagOscDivJet2) t :=
  harmonic_div_invariance hasDerivAt_sin_neg_neg_cos hasDerivAt_neg_cos (fun _ ↦ by simp) hu hum
theorem isDivergenceInvariantDelayLagrangian_lagOsc_X2 (τ : ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hu : DifferentiableAt ℝ u t) (hum : DifferentiableAt ℝ u (t - τ)) :
    IsDivergenceInvariantDelayLagrangian τ lagOscLagrangian lagOscXi2 lagOscEta2 lagOscDivJet2
      (fun _ _ _ _ _ _ _ _ ↦ 0) u t := by
  rw [isDivergenceInvariantDelayLagrangian_iff, lagOsc_X2_divergence_invariance τ u t hu hum]; simp

/-- Continuous current $C_2 = \sin t(\dot{u}^+ + \dot{u}^-) - \cos t^-\,u - \cos t\,u^-$. -/
noncomputable def lagOscC2 (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sin t * (deriv u (t + τ) + deriv u (t - τ)) - Real.cos (t - τ) * u t - Real.cos t * u (t - τ)
theorem lagOscC2_def (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : lagOscC2 τ u t = Real.sin t *
    (deriv u (t + τ) + deriv u (t - τ)) - Real.cos (t - τ) * u t - Real.cos t * u (t - τ) := by rfl
theorem lagOscC2_eq_noether_sub_div (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagOscC2 τ u t = lagNoetherCurrent τ lagOscLagrangian lagOscXi2 lagOscEta2 u t -
      evalFirstOrderJet τ u lagOscDivJet2 t := by
  rw [lagOscC2_def, lagNoetherCurrent_def, evalLag_add_delay, evalLag_def, evalLag_def]; simp; ring
theorem lagNoetherDiffTerm_lagOsc_X2 (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagNoetherDiffTerm τ lagOscLagrangian lagOscXi2 lagOscEta2 u t =
      -Real.sin (t - τ) * u t + Real.cos (t - τ) * deriv u t := by
  have h := harmonic_diffTerm hasDerivAt_sin_neg_neg_cos τ u t
  change lagNoetherDiffTerm τ lagOscLagrangian lagOscXi2 lagOscEta2 u t = _ at h; linarith
theorem lagOsc_X2_dd_relation (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) (hu : DifferentiableAt ℝ u t)
    (hum : DifferentiableAt ℝ u (t - τ)) (hdu : DifferentiableAt ℝ (deriv u) t)
    (hdum : DifferentiableAt ℝ (deriv u) (t - τ)) (hdup : DifferentiableAt ℝ (deriv u) (t + τ))
    (hSol : IsLagOscElsgoltsSolution τ u t) : deriv (lagOscC2 τ u) t =
      shiftDiffOp τ (lagNoetherDiffTerm τ lagOscLagrangian lagOscXi2 lagOscEta2 u) t :=
  harmonic_dd_relation hasDerivAt_sin_neg_neg_cos hasDerivAt_neg_cos
    (fun s ↦ by rw [lagOscC2_def]; ring) hu hum hdu hdum hdup hSol
theorem lagOsc_X2_shiftDiffOp_P2 (τ : ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hu : DifferentiableAt ℝ u t) (hup : DifferentiableAt ℝ u (t + τ)) :
    shiftDiffOp τ (lagNoetherDiffTerm τ lagOscLagrangian lagOscXi2 lagOscEta2 u) t =
      deriv (fun s ↦ Real.cos s * u (s + τ) - Real.cos (s - τ) * u s) t :=
  harmonic_shiftDiffOp_P hasDerivAt_sin_neg_neg_cos hasDerivAt_neg_cos (fun _ ↦ by ring) hu hup

/-- First integral $I_2 = \sin t(\dot{u}^+ + \dot{u}^-) - \cos t(u^+ + u^-)$ along $u$. -/
noncomputable def lagOscI2 (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sin t * (deriv u (t + τ) + deriv u (t - τ)) - Real.cos t * (u (t + τ) + u (t - τ))
theorem lagOscI2_def (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : lagOscI2 τ u t =
    Real.sin t * (deriv u (t + τ) + deriv u (t - τ)) - Real.cos t * (u (t + τ) + u (t - τ)) := by
  rfl
/-- Nine-argument first-order jet lift of $I_2$. -/
noncomputable def lagOscI2Jet : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun _ t _ up _ um dup _ dum ↦ Real.sin t * (dup + dum) - Real.cos t * (up + um)
@[simp, grind =] theorem lagOscI2Jet_apply (tp t tm up u um dup du dum : ℝ) :
    lagOscI2Jet tp t tm up u um dup du dum = Real.sin t * (dup + dum) - Real.cos t * (up + um) := by
  rfl
@[grind =] theorem evalFirstOrderJet_lagOscI2Jet (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    evalFirstOrderJet τ u lagOscI2Jet t = lagOscI2 τ u t := by
  rw [evalFirstOrderJet_def, lagOscI2Jet_apply, lagOscI2_def]
theorem differentiable_uncurry9_lagOscI2Jet : Differentiable ℝ (uncurry9 lagOscI2Jet) :=
  ((Real.differentiable_sin.comp (differentiable_apply 1)).mul
    ((differentiable_apply 6).add (differentiable_apply 8))).sub
    ((Real.differentiable_cos.comp (differentiable_apply 1)).mul
      ((differentiable_apply 3).add (differentiable_apply 5)))
theorem lagOscI2_deriv_eq (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) (hup : DifferentiableAt ℝ u (t + τ))
    (hum : DifferentiableAt ℝ u (t - τ)) (hdup : DifferentiableAt ℝ (deriv u) (t + τ))
    (hdum : DifferentiableAt ℝ (deriv u) (t - τ)) : deriv (lagOscI2 τ u) t = Real.sin t *
      (u (t + τ) + u (t - τ) + deriv (deriv u) (t + τ) + deriv (deriv u) (t - τ)) :=
  harmonic_I_deriv_eq hasDerivAt_sin_neg_neg_cos hasDerivAt_neg_cos
    (fun s ↦ by rw [lagOscI2_def]; ring) hup hum hdup hdum
theorem lagOscI2_deriv_eq_zero (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) (hup : DifferentiableAt ℝ u (t + τ))
    (hum : DifferentiableAt ℝ u (t - τ)) (hdup : DifferentiableAt ℝ (deriv u) (t + τ))
    (hdum : DifferentiableAt ℝ (deriv u) (t - τ)) (hSol : IsLagOscElsgoltsSolution τ u t) :
    deriv (lagOscI2 τ u) t = 0 := by
  rw [lagOscI2_deriv_eq τ u t hup hum hdup hdum, (isLagOscElsgoltsSolution_iff τ u t).mp hSol,
    mul_zero]
theorem lagOscI2_deriv_eq_zero_via_noether (τ : ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hu : DifferentiableAt ℝ u t) (hup : DifferentiableAt ℝ u (t + τ))
    (hum : DifferentiableAt ℝ u (t - τ)) (hdu : DifferentiableAt ℝ (deriv u) t)
    (hdum : DifferentiableAt ℝ (deriv u) (t - τ)) (hdup : DifferentiableAt ℝ (deriv u) (t + τ))
    (hSol : IsLagOscElsgoltsSolution τ u t) : deriv (lagOscI2 τ u) t = 0 :=
  harmonic_I_via_noether hasDerivAt_sin_neg_neg_cos hasDerivAt_neg_cos
    (fun s ↦ by rw [lagOscI2_def]; ring) hu hup hum hdu hdum hdup hSol
theorem isDifferentialFirstIntegral_lagOscI2Jet (τ : ℝ) (I : Set ℝ) :
    IsDifferentialFirstIntegral τ lagOscTwoDelayRHS I lagOscI2Jet :=
  harmonic_isDifferentialFirstIntegral hasDerivAt_sin_neg_neg_cos hasDerivAt_neg_cos τ I
    (by ext; rw [lagOscI2Jet_apply]; ring)

/-! ### Symmetry $X_3 = \partial_t$, Horizontal Variational Equation, and Remark 5.2 Witness -/

theorem lagrangianHorizontalVar_lagOscLagrangian_eq_deriv (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagrangianHorizontalVar τ lagOscLagrangian u t =
      deriv (fun s ↦ deriv u s * deriv u (s + τ) + u s * u (s - τ)) t := by
  have hm : (fun s ↦ deriv u s * (evalLag τ (lagPartialDu lagOscLagrangian) u s +
        evalLag τ (lagPartialDuMinus lagOscLagrangian) u (s + τ)) -
      evalLag τ lagOscLagrangian u s) = fun s ↦ deriv u s * deriv u (s + τ) + u s * u (s - τ) :=
    funext fun s ↦ by rw [evalLag_add_delay, evalLag_def, evalLag_def]; simp; ring
  rw [lagrangianHorizontalVar_def, hm, evalLag_add_delay, evalLag_def]; simp

/-- Expanded horizontal equation `(5.27)`. -/
theorem lagrangianHorizontalVar_lagOscLagrangian (τ : ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hu : DifferentiableAt ℝ u t) (hum : DifferentiableAt ℝ u (t - τ))
    (hdu : DifferentiableAt ℝ (deriv u) t) (hdup : DifferentiableAt ℝ (deriv u) (t + τ)) :
    lagrangianHorizontalVar τ lagOscLagrangian u t =
      deriv (deriv u) t * deriv u (t + τ) + deriv u t * deriv (deriv u) (t + τ) +
        deriv u t * u (t - τ) + u t * deriv u (t - τ) := by
  have hd : HasDerivAt (fun s ↦ deriv u s * deriv u (s + τ) + u s * u (s - τ))
      ((deriv (deriv u) t * deriv u (t + τ) + deriv u t * deriv (deriv u) (t + τ)) +
        (deriv u t * u (t - τ) + u t * deriv u (t - τ))) t :=
    (hdu.hasDerivAt.mul (hasDerivAt_add_delay hdup.hasDerivAt)).add
      (hu.hasDerivAt.mul (hasDerivAt_sub_delay hum.hasDerivAt))
  rw [lagrangianHorizontalVar_lagOscLagrangian_eq_deriv, hd.deriv]; ring

theorem lagOsc_X3_invariance (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagInvarianceLHS τ lagOscLagrangian lagOscXi3 lagOscEta3 u t = 0 := by
  rw [lagInvarianceLHS_def, lagProlongedX_def, lagZeta1_def, lagZeta1_def,
    show lagEta lagOscEta3 u = fun _ ↦ 0 from funext fun _ ↦ by simp,
    show lagXi lagOscXi3 u = fun _ ↦ 1 from funext fun _ ↦ by simp,
    deriv_const, deriv_const, evalLag_def, evalLag_def, evalLag_def, evalLag_def,
    evalLag_def, evalLag_def, evalLag_def]; simp

/-- Horizontal first integral $I_3 = C_3 = -\dot{u}\dot{u}^+ - u u^-$ along $u$. -/
noncomputable def lagOscI3 (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  -deriv u t * deriv u (t + τ) - u t * u (t - τ)
theorem lagOscI3_def (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagOscI3 τ u t = -deriv u t * deriv u (t + τ) - u t * u (t - τ) := by rfl
/-- Nine-argument first-order jet lift of $I_3$. -/
def lagOscI3Jet : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ :=
  fun _ _ _ _ u um dup du _ ↦ -du * dup - u * um
@[simp, grind =] theorem lagOscI3Jet_apply (tp t tm up u um dup du dum : ℝ) :
    lagOscI3Jet tp t tm up u um dup du dum = -du * dup - u * um := by rfl
@[grind =] theorem evalFirstOrderJet_lagOscI3Jet (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    evalFirstOrderJet τ u lagOscI3Jet t = lagOscI3 τ u t := by
  rw [evalFirstOrderJet_def, lagOscI3Jet_apply, lagOscI3_def]
@[simp] theorem lagNoetherCurrent_lagOsc_X3 (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagNoetherCurrent τ lagOscLagrangian lagOscXi3 lagOscEta3 u t = lagOscI3 τ u t := by
  rw [lagNoetherCurrent_def, lagOscI3_def, evalLag_add_delay, evalLag_def, evalLag_def]; simp; ring
@[simp] theorem lagNoetherDiffTerm_lagOsc_X3 (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagNoetherDiffTerm τ lagOscLagrangian lagOscXi3 lagOscEta3 u t = 0 := by
  rw [lagNoetherDiffTerm_def, lagZeta1_def,
    show lagEta lagOscEta3 u = fun _ ↦ 0 from funext fun _ ↦ by simp,
    show lagXi lagOscXi3 u = fun _ ↦ 1 from funext fun _ ↦ by simp, deriv_const,
    evalLag_def, evalLag_def, evalLag_def]; simp

theorem lagOscI3_deriv_eq_neg_horizontalVar (τ : ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hu : DifferentiableAt ℝ u t) (hum : DifferentiableAt ℝ u (t - τ))
    (hdu : DifferentiableAt ℝ (deriv u) t) (hdup : DifferentiableAt ℝ (deriv u) (t + τ)) :
    deriv (lagOscI3 τ u) t = -lagrangianHorizontalVar τ lagOscLagrangian u t := by
  have hd : HasDerivAt (lagOscI3 τ u)
      (-(deriv (deriv u) t * deriv u (t + τ) + deriv u t * deriv (deriv u) (t + τ)) -
        (deriv u t * u (t - τ) + u t * deriv u (t - τ))) t := by
    rw [show lagOscI3 τ u = fun s ↦ -(deriv u s * deriv u (s + τ)) - u s * u (s - τ) from
      funext fun s ↦ by rw [lagOscI3_def]; ring]
    exact ((hdu.hasDerivAt.mul (hasDerivAt_add_delay hdup.hasDerivAt)).neg).sub
      (hu.hasDerivAt.mul (hasDerivAt_sub_delay hum.hasDerivAt))
  rw [hd.deriv, lagrangianHorizontalVar_lagOscLagrangian τ u t hu hum hdu hdup]; ring

theorem lagOscI3_deriv_eq_zero_of_horizontalVar (τ : ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hu : DifferentiableAt ℝ u t) (hum : DifferentiableAt ℝ u (t - τ))
    (hdu : DifferentiableAt ℝ (deriv u) t) (hdup : DifferentiableAt ℝ (deriv u) (t + τ))
    (hHoriz : lagrangianHorizontalVar τ lagOscLagrangian u t = 0) : deriv (lagOscI3 τ u) t = 0 := by
  rw [lagOscI3_deriv_eq_neg_horizontalVar τ u t hu hum hdu hdup, hHoriz, neg_zero]

theorem lagOscI3_deriv_eq_zero_via_noether (τ : ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hu : DifferentiableAt ℝ u t) (hum : DifferentiableAt ℝ u (t - τ))
    (hdu : DifferentiableAt ℝ (deriv u) t) (hdum : DifferentiableAt ℝ (deriv u) (t - τ))
    (hdup : DifferentiableAt ℝ (deriv u) (t + τ))
    (hHoriz : lagrangianHorizontalVar τ lagOscLagrangian u t = 0) : deriv (lagOscI3 τ u) t = 0 := by
  have hNoe := lagrangian_noether_theorem τ lagOscLagrangian lagOscXi3 lagOscEta3 u t
    hu hum hdu hdum ((contDiff_uncurry6_lagOscLagrangian (n := 1)).differentiable one_ne_zero _)
    (by rw [lagXi_def]; exact differentiableAt_const 1)
    (by rw [lagEta_def]; exact differentiableAt_const 0)
    (diffAt_lagOsc_partialDu hdum) (diffAt_lagOsc_partialDuPlus hdup)
    (lagOsc_X3_invariance τ u t) (by rw [lagrangianLocalExtremal_def, hHoriz]; simp)
  simpa only [funext (lagNoetherCurrent_lagOsc_X3 τ u),
    funext (lagNoetherDiffTerm_lagOsc_X3 τ u), shiftDiffOp_apply, sub_self] using hNoe

private theorem deriv_deriv_sin (s : ℝ) : deriv (deriv Real.sin) s = -Real.sin s := by
  rw [Real.deriv_sin]; exact (Real.hasDerivAt_cos s).deriv
theorem isLagOscElsgoltsSolution_sin (τ t : ℝ) : IsLagOscElsgoltsSolution τ Real.sin t := by
  rw [isLagOscElsgoltsSolution_iff, deriv_deriv_sin, deriv_deriv_sin]; ring

/-- Witness separating `(5.25)` from `(5.27)` at $\tau = \pi / 2, u = \sin$. -/
theorem lagOsc_vertical_not_implies_horizontalVar :
    (∀ t : ℝ, IsLagOscElsgoltsSolution (Real.pi / 2) Real.sin t) ∧
      lagrangianHorizontalVar (Real.pi / 2) lagOscLagrangian Real.sin 0 = -2 ∧
      lagrangianHorizontalVar (Real.pi / 2) lagOscLagrangian Real.sin 0 ≠ 0 ∧
      deriv (lagOscI3 (Real.pi / 2) Real.sin) 0 = 2 ∧
      deriv (lagOscI3 (Real.pi / 2) Real.sin) 0 ≠ 0 := by
  have hd : ∀ x, DifferentiableAt ℝ (deriv Real.sin) x := fun x ↦ by
    rw [Real.deriv_sin]; exact Real.differentiableAt_cos
  have hH : lagrangianHorizontalVar (Real.pi / 2) lagOscLagrangian Real.sin 0 = -2 := by
    rw [lagrangianHorizontalVar_lagOscLagrangian _ _ 0 Real.differentiableAt_sin
      Real.differentiableAt_sin (hd 0) (hd _), deriv_deriv_sin, deriv_deriv_sin, Real.deriv_sin,
      zero_add, zero_sub, Real.sin_zero, Real.cos_zero, Real.cos_pi_div_two, Real.sin_pi_div_two,
      Real.sin_neg, Real.cos_neg]; norm_num
  have hI3 : deriv (lagOscI3 (Real.pi / 2) Real.sin) 0 = 2 := by
    rw [lagOscI3_deriv_eq_neg_horizontalVar _ _ 0 Real.differentiableAt_sin
      Real.differentiableAt_sin (hd 0) (hd _), hH]; norm_num
  exact ⟨isLagOscElsgoltsSolution_sin _, hH, by rw [hH]; norm_num, hI3, by rw [hI3]; norm_num⟩

/-! ### Symmetry $X_4 = u\,\partial_u$: Scaling Homogeneity and Non-Divergence of $2L$ -/

theorem lagOsc_X4_scaling (τ : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagInvarianceLHS τ lagOscLagrangian lagOscXi4 lagOscEta4 u t =
      2 * evalLag τ lagOscLagrangian u t := by
  rw [lagInvarianceLHS_def, lagProlongedX_def, lagZeta1_def, lagZeta1_def,
    show lagEta lagOscEta4 u = u from by rw [lagEta_def]; rfl,
    show lagXi lagOscXi4 u = fun _ ↦ 0 from by rw [lagXi_def]; rfl, deriv_const,
    evalLag_def, evalLag_def, evalLag_def, evalLag_def, evalLag_def, evalLag_def, evalLag_def]
  simp; ring

theorem isLagOscElsgoltsSolution_const_mul (τ c : ℝ) (u : ℝ → ℝ) (t : ℝ)
    (hSol : IsLagOscElsgoltsSolution τ u t) : IsLagOscElsgoltsSolution τ (fun s ↦ c * u s) t := by
  have hd1 : deriv (fun r ↦ c * u r) = fun r ↦ c * deriv u r := funext fun _ ↦
    deriv_const_mul_field c
  have hd2 : ∀ s, deriv (deriv (fun r ↦ c * u r)) s = c * deriv (deriv u) s := fun s ↦ by
    rw [hd1, deriv_const_mul_field]
  rw [isLagOscElsgoltsSolution_iff, hd2, hd2]
  have h0 := (isLagOscElsgoltsSolution_iff τ u t).mp hSol; linear_combination c * h0

theorem lagrangianHorizontalVar_lagOscLagrangian_const_mul (τ c : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    lagrangianHorizontalVar τ lagOscLagrangian (fun s ↦ c * u s) t =
      c ^ 2 * lagrangianHorizontalVar τ lagOscLagrangian u t := by
  have h1 : deriv (fun r ↦ c * u r) = fun r ↦ c * deriv u r :=
    funext fun _ ↦ deriv_const_mul_field c
  rw [lagrangianHorizontalVar_lagOscLagrangian_eq_deriv,
    lagrangianHorizontalVar_lagOscLagrangian_eq_deriv, h1,
    show (fun s ↦ c * deriv u s * (c * deriv u (s + τ)) + c * u s * (c * u (s - τ))) =
      fun s ↦ c ^ 2 * (deriv u s * deriv u (s + τ) + u s * u (s - τ)) from funext fun s ↦ by ring,
    deriv_const_mul_field]

private def posSq (x : ℝ) : ℝ := max 0 x ^ 2
private def posCube (x : ℝ) : ℝ := x * posSq x
private theorem posSq_eq_mul (x : ℝ) : posSq x = x * max 0 x := by
  unfold posSq; rcases le_total 0 x with hx | hx <;> [rw [max_eq_right hx]; rw [max_eq_left hx]]
    <;> ring
private theorem hasDerivAt_posSq (x : ℝ) : HasDerivAt posSq (2 * max 0 x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_left hx.le, mul_zero]; refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Iio.mem_nhds hx] with y hy using by simp [posSq, max_eq_left hy.le]
  · rw [max_self, mul_zero, ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
    exact HasDerivWithinAt.union
      ((hasDerivWithinAt_const 0 (Set.Iic 0) (0 : ℝ)).congr
        (fun y hy ↦ by simp [posSq, max_eq_left hy]) (by simp [posSq]))
      ((((hasDerivAt_pow 2 (0 : ℝ)).congr_deriv (by norm_num)).hasDerivWithinAt).congr
        (fun y hy ↦ by simp [posSq, max_eq_right hy]) (by simp [posSq]))
  · rw [max_eq_right hx.le]; refine ((hasDerivAt_pow 2 x).congr_deriv (by ring)
      ).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using by simp [posSq, max_eq_right hy.le]
private theorem hasDerivAt_posCube (x : ℝ) : HasDerivAt posCube (3 * posSq x) x :=
  ((hasDerivAt_id x).mul (hasDerivAt_posSq x)).congr_deriv (by
    dsimp only [id_eq]; rw [one_mul, ← mul_assoc, mul_comm x 2, mul_assoc, ← posSq_eq_mul]; ring)
private theorem contDiff_two_posCube : ContDiff ℝ 2 posCube := by
  have hc1 : ContDiff ℝ 1 posSq := (contDiff_succ_iff_deriv (n := (0 : ℕ))).mpr
    ⟨fun x ↦ (hasDerivAt_posSq x).differentiableAt, by simp, by
      rw [funext fun x ↦ (hasDerivAt_posSq x).deriv]
      exact contDiff_zero.mpr (continuous_const.mul (continuous_const.max continuous_id))⟩
  exact (contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr
    ⟨fun x ↦ (hasDerivAt_posCube x).differentiableAt, by simp, by
      rw [funext fun x ↦ (hasDerivAt_posCube x).deriv]; exact contDiff_const.mul hc1⟩

/-- **Non-divergence theorem for $2L$**: for $\tau > 0$, $2 L \neq D(V) + (1 - S_+) W$. -/
theorem lagOsc_two_mul_not_divergence {τ : ℝ} (hτ : 0 < τ) :
    ¬ ∃ (V : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
        (W : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ),
        ContDiff ℝ 1 (uncurry9 V) ∧ Continuous (uncurry8 W) ∧
        ∀ u : ℝ → ℝ, ContDiff ℝ 2 u → ∀ t : ℝ, 2 * evalLag τ lagOscLagrangian u t =
          deriv (evalFirstOrderJet τ u V) t +
            (evalSecondOrderLagJet τ u W t - evalSecondOrderLagJet τ u W (t + τ)) := by
  rintro ⟨V, W, hV, hW, hId⟩
  let p : ℝ → ℝ := fun t ↦ t * (2 * τ - t)
  let u₁ : ℝ → ℝ := fun t ↦ posCube (p t); let u₀ : ℝ → ℝ := fun _ ↦ 0
  have hu₁ : ContDiff ℝ 2 u₁ :=
    contDiff_two_posCube.comp (contDiff_id.mul (contDiff_const.sub contDiff_id))
  have hdu₁ : ∀ t, HasDerivAt u₁ (3 * posSq (p t) * (2 * τ - 2 * t)) t := fun t ↦
    (HasDerivAt.comp t (hasDerivAt_posCube (p t))
      ((hasDerivAt_id t).mul ((hasDerivAt_const t (2 * τ)).sub (hasDerivAt_id t)))).congr_deriv
      (by dsimp only [id_eq]; ring)
  have hu₁_out : ∀ t, (t ≤ 0 ∨ 2 * τ ≤ t) → u₁ t = 0 ∧ deriv u₁ t = 0 := fun t ht ↦ by
    have hp0 : p t ≤ 0 := ht.elim (fun h ↦ mul_nonpos_of_nonpos_of_nonneg h (by linarith))
      (fun h ↦ mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    have hsq : posSq (p t) = 0 := by simp [posSq, max_eq_left hp0]
    exact ⟨by simp [u₁, posCube, hsq], by rw [(hdu₁ t).deriv, hsq]; ring⟩
  have hdd_out : ∀ t, (t < 0 ∨ 2 * τ < t) → deriv (deriv u₁) t = 0 := fun t ht ↦
    ht.elim (fun hlt ↦ ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs using (hu₁_out s (Or.inl hs.le)).2
      )).deriv) (fun hgt ↦ ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs using (hu₁_out s (Or.inr hs.le)).2
      )).deriv)
  have hint : ∀ {u : ℝ → ℝ}, ContDiff ℝ 2 u →
      (∫ t in (-4 * τ)..(4 * τ), 2 * evalLag τ lagOscLagrangian u t) =
        (evalFirstOrderJet τ u V (4 * τ) - evalFirstOrderJet τ u V (-4 * τ)) +
          ((∫ s in (-4 * τ)..(-3 * τ), evalSecondOrderLagJet τ u W s) -
            ∫ s in (4 * τ)..(5 * τ), evalSecondOrderLagJet τ u W s) := fun {u} hu ↦ by
    have hdu := ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hu).2.2
    have hu1 := hu.of_le one_le_two
    have hadd : ContDiff ℝ 1 (fun s : ℝ ↦ s + τ) := contDiff_id.add contDiff_const
    have hsub : ContDiff ℝ 1 (fun s : ℝ ↦ s - τ) := contDiff_id.sub contDiff_const
    have hV_cd : ContDiff ℝ 1 (evalFirstOrderJet τ u V) := by
      rw [show evalFirstOrderJet τ u V = (uncurry9 V) ∘ (fun s ↦ (![s + τ, s, s - τ, u (s + τ),
          u s, u (s - τ), deriv u (s + τ), deriv u s, deriv u (s - τ)] : Fin 9 → ℝ)) from
          funext fun s ↦ evalFirstOrderJet_def τ u V s]
      exact hV.comp (contDiff_pi.mpr fun i ↦ by
        fin_cases i; exacts [hadd, contDiff_id, hsub, hu1.comp hadd, hu1, hu1.comp hsub,
          hdu.comp hadd, hdu, hdu.comp hsub])
    have hdV := ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hV_cd).2.2.continuous
    have hddu := ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hdu).2.2.continuous
    have hW_ct : Continuous (evalSecondOrderLagJet τ u W) := by
      rw [show evalSecondOrderLagJet τ u W = (uncurry8 W) ∘ (fun s ↦ (![s, s - τ, u s, u (s - τ),
          deriv u s, deriv u (s - τ), deriv (deriv u) s, deriv (deriv u) (s - τ)] : Fin 8 → ℝ)) from
          funext fun s ↦ evalSecondOrderLagJet_def τ u W s]
      exact hW.comp (continuous_pi fun i ↦ by
        fin_cases i; exacts [continuous_id, hsub.continuous, hu1.continuous,
          (hu1.comp hsub).continuous, hdu.continuous, (hdu.comp hsub).continuous,
          hddu, hddu.comp hsub.continuous])
    have hiV := hdV.intervalIntegrable (μ := MeasureTheory.volume) (-4 * τ) (4 * τ)
    have hiW := hW_ct.intervalIntegrable (μ := MeasureTheory.volume) (-4 * τ) (4 * τ)
    have hiWs : IntervalIntegrable (fun s ↦ evalSecondOrderLagJet τ u W (s + τ))
        MeasureTheory.volume (-4 * τ) (4 * τ) :=
      (hW_ct.comp hadd.continuous).intervalIntegrable (-4 * τ) (4 * τ)
    have hsh : (∫ s in (-4 * τ)..(4 * τ), evalSecondOrderLagJet τ u W (s + τ)) =
        ∫ s in (-3 * τ)..(5 * τ), evalSecondOrderLagJet τ u W s := by
      simpa only [show -4 * τ + τ = -3 * τ by ring, show 4 * τ + τ = 5 * τ by ring] using
        intervalIntegral.integral_comp_add_right (fun s ↦ evalSecondOrderLagJet τ u W s) τ
          (a := -4 * τ) (b := 4 * τ)
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hW_ct.intervalIntegrable (μ := MeasureTheory.volume) (-4 * τ) (-3 * τ))
      (hW_ct.intervalIntegrable (μ := MeasureTheory.volume) (-3 * τ) (4 * τ))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hW_ct.intervalIntegrable (μ := MeasureTheory.volume) (-3 * τ) (4 * τ))
      (hW_ct.intervalIntegrable (μ := MeasureTheory.volume) (4 * τ) (5 * τ))
    rw [intervalIntegral.integral_congr fun t _ ↦ hId u hu t,
      intervalIntegral.integral_add hiV (hiW.sub hiWs),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ (hV_cd.differentiable one_ne_zero t).hasDerivAt) hiV,
      intervalIntegral.integral_sub hiW hiWs, hsh]; linarith
  have hV_eq : ∀ s, (s ≤ -3 * τ ∨ 4 * τ ≤ s) →
      evalFirstOrderJet τ u₁ V s = evalFirstOrderJet τ u₀ V s := fun s hs ↦ by
    have h1 := hs.imp (fun h ↦ show s + τ ≤ 0 by linarith) (fun h ↦ show 2 * τ ≤ s + τ by linarith)
    have h2 := hs.imp (fun h ↦ show s ≤ 0 by linarith) (fun h ↦ show 2 * τ ≤ s by linarith)
    have h3 := hs.imp (fun h ↦ show s - τ ≤ 0 by linarith) (fun h ↦ show 2 * τ ≤ s - τ by linarith)
    simp [u₀, (hu₁_out _ h1).1, (hu₁_out _ h1).2, (hu₁_out _ h2).1, (hu₁_out _ h2).2,
      (hu₁_out _ h3).1, (hu₁_out _ h3).2]
  have hW_eq : ∀ s, (s ≤ -3 * τ ∨ 4 * τ ≤ s) →
      evalSecondOrderLagJet τ u₁ W s = evalSecondOrderLagJet τ u₀ W s := fun s hs ↦ by
    have h1 := hs.imp (fun h ↦ show s < 0 by linarith) (fun h ↦ show 2 * τ < s by linarith)
    have h2 := hs.imp (fun h ↦ show s - τ < 0 by linarith) (fun h ↦ show 2 * τ < s - τ by linarith)
    have h1' := h1.imp le_of_lt le_of_lt; have h2' := h2.imp le_of_lt le_of_lt
    simp [u₀, (hu₁_out _ h1').1, (hu₁_out _ h1').2, (hu₁_out _ h2').1, (hu₁_out _ h2').2,
      hdd_out _ h1, hdd_out _ h2]
  have hInt0 : (∫ t in (-4 * τ)..(4 * τ), 2 * evalLag τ lagOscLagrangian u₁ t) = 0 := by
    have hi1 := hint hu₁; have hi0 := hint (contDiff_const : ContDiff ℝ 2 u₀)
    have hL0 : (∫ t in (-4 * τ)..(4 * τ), 2 * evalLag τ lagOscLagrangian u₀ t) = 0 := by simp [u₀]
    have hWa : (∫ s in (-4 * τ)..(-3 * τ), evalSecondOrderLagJet τ u₁ W s) =
        ∫ s in (-4 * τ)..(-3 * τ), evalSecondOrderLagJet τ u₀ W s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hs; exact hW_eq s (Or.inl hs.2)
    have hWb : (∫ s in (4 * τ)..(5 * τ), evalSecondOrderLagJet τ u₁ W s) =
        ∫ s in (4 * τ)..(5 * τ), evalSecondOrderLagJet τ u₀ W s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hs; exact hW_eq s (Or.inr hs.1)
    rw [hL0] at hi0
    rw [hV_eq (4 * τ) (Or.inr le_rfl), hV_eq (-4 * τ) (Or.inl (by linarith)), hWa, hWb] at hi1
    linarith
  have hdu₁_ct := ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hu₁).2.2.continuous
  have hneg_ct : Continuous (fun t ↦ -(2 * evalLag τ lagOscLagrangian u₁ t)) := by
    rw [show (fun t ↦ -(2 * evalLag τ lagOscLagrangian u₁ t)) =
        fun t ↦ -(2 * (deriv u₁ t * deriv u₁ (t - τ) - u₁ t * u₁ (t - τ))) from
        funext fun t ↦ by rw [evalLag_lagOscLagrangian]]
    exact (continuous_const.mul ((hdu₁_ct.mul (hdu₁_ct.comp (continuous_id.sub continuous_const))
      ).sub (hu₁.continuous.mul (hu₁.continuous.comp (continuous_id.sub continuous_const))))).neg
  have hdu_np : ∀ t, τ < t → t < 2 * τ → deriv u₁ t * deriv u₁ (t - τ) ≤ 0 := fun t ht1 ht2 ↦ by
    rw [(hdu₁ t).deriv, (hdu₁ (t - τ)).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith))
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by linarith))
  have hnonneg : ∀ t, 0 ≤ -(2 * evalLag τ lagOscLagrangian u₁ t) := fun t ↦ by
    rw [evalLag_lagOscLagrangian]; by_cases ht : τ < t ∧ t < 2 * τ
    · have hu1_nn : 0 ≤ u₁ t := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
      have hu2_nn : 0 ≤ u₁ (t - τ) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
      have hnp := hdu_np t ht.1 ht.2; have hnn := mul_nonneg hu1_nn hu2_nn; linarith
    · rcases le_or_gt t τ with hle | hgt
      · have h0 := hu₁_out (t - τ) (Or.inl (by linarith)); rw [h0.1, h0.2]; norm_num
      · have h0 := hu₁_out t (Or.inr (le_of_not_gt fun hlt ↦ ht ⟨hgt, hlt⟩))
        rw [h0.1, h0.2]; norm_num
  have hmid_pos : 0 < -(2 * evalLag τ lagOscLagrangian u₁ (3 * τ / 2)) := by
    rw [evalLag_lagOscLagrangian]
    have hpos : 0 < 3 * τ ^ 2 / 4 := by positivity
    have hu_pos : ∀ s, p s = 3 * τ ^ 2 / 4 → 0 < u₁ s := fun s hs ↦ by
      dsimp only [u₁, posCube, posSq]; rw [hs, max_eq_right hpos.le]; positivity
    have hnp := hdu_np (3 * τ / 2) (by linarith) (by linarith)
    have hm := mul_pos (hu_pos (3 * τ / 2) (by dsimp [p]; ring))
      (hu_pos (3 * τ / 2 - τ) (by dsimp [p]; ring)); linarith
  have hIntPos : 0 < ∫ t in (-4 * τ)..(4 * τ), -(2 * evalLag τ lagOscLagrangian u₁ t) :=
    intervalIntegral.integral_pos (by linarith) hneg_ct.continuousOn (fun x _ ↦ hnonneg x)
      ⟨3 * τ / 2, ⟨by linarith, by linarith⟩, hmid_pos⟩
  rw [intervalIntegral.integral_neg, hInt0, neg_zero] at hIntPos; exact lt_irrefl 0 hIntPos

/-! ### Algebraic Cauchy Recursion and Initial-Data Erratum -/

theorem lagOsc_sum_eq_of_first_integrals (τ : ℝ) (u : ℝ → ℝ) (A B t : ℝ)
    (h1 : lagOscI1 τ u t = A) (h2 : lagOscI2 τ u t = B) :
    u (t + τ) + u (t - τ) = A * Real.sin t - B * Real.cos t := by
  rw [← one_mul (u (t + τ) + u (t - τ)), ← Real.sin_sq_add_cos_sq t, ← h1, ← h2,
    lagOscI1_def, lagOscI2_def]; ring

theorem lagOsc_shifted_recursion (τ : ℝ) (u : ℝ → ℝ) (A B t : ℝ)
    (h1 : lagOscI1 τ u (t - τ) = A) (h2 : lagOscI2 τ u (t - τ) = B) :
    u t + u (t - 2 * τ) = A * Real.sin (t - τ) - B * Real.cos (t - τ) := by
  have h := lagOsc_sum_eq_of_first_integrals τ u A B (t - τ) h1 h2
  rwa [sub_add_cancel, show t - τ - τ = t - 2 * τ by ring] at h

theorem lagOsc_step_one_solution {τ : ℝ} (u φ : ℝ → ℝ) (A B t : ℝ)
    (hInit : ∀ s ∈ Set.Icc (-2 * τ) 0, u s = φ s)
    (hRec : u t + u (t - 2 * τ) = A * Real.sin (t - τ) - B * Real.cos (t - τ))
    (ht : t ∈ Set.Icc 0 (2 * τ)) :
    u t = A * Real.sin (t - τ) - B * Real.cos (t - τ) - φ (t - 2 * τ) := by
  rw [hInit (t - 2 * τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩] at hRec; linarith

theorem lagOsc_step_two_solution {τ : ℝ} (u φ : ℝ → ℝ) (A B t : ℝ)
    (hInit : ∀ s ∈ Set.Icc (-2 * τ) 0, u s = φ s)
    (hRec1 : u t + u (t - 2 * τ) = A * Real.sin (t - τ) - B * Real.cos (t - τ))
    (hRec2 : u (t - 2 * τ) + u (t - 4 * τ) = A * Real.sin (t - 3 * τ) - B * Real.cos (t - 3 * τ))
    (ht : t ∈ Set.Icc (2 * τ) (4 * τ)) : u t = A * Real.sin (t - τ) - B * Real.cos (t - τ) -
      A * Real.sin (t - 3 * τ) + B * Real.cos (t - 3 * τ) + φ (t - 4 * τ) := by
  rw [hInit (t - 4 * τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩] at hRec2; linarith

private theorem lagOsc_telescoping_recursion (τ : ℝ) (u : ℝ → ℝ) (A B : ℝ)
    (hRec : ∀ s : ℝ, u s + u (s - 2 * τ) = A * Real.sin (s - τ) - B * Real.cos (s - τ)) :
    ∀ (m : ℕ) (t : ℝ), u t = (-1 : ℝ) ^ m * u (t - 2 * (m : ℝ) * τ) + ∑ k ∈ Finset.range m,
      (-1 : ℝ) ^ k * (A * Real.sin (t - (2 * (k : ℝ) + 1) * τ) -
        B * Real.cos (t - (2 * (k : ℝ) + 1) * τ))
  | 0, t => by simp
  | m + 1, t => by
    rw [lagOsc_telescoping_recursion τ u A B hRec m t, Finset.sum_range_succ, pow_succ]
    have h0 := hRec (t - 2 * (m : ℝ) * τ)
    rw [show t - 2 * (m : ℝ) * τ - 2 * τ = t - 2 * ((m : ℝ) + 1) * τ by ring,
      show t - 2 * (m : ℝ) * τ - τ = t - (2 * (m : ℝ) + 1) * τ by ring] at h0
    push_cast; linear_combination (-1 : ℝ) ^ m * h0

/-- **General $n$-step closed-form algebraic recursion** on $[2n\tau, 2(n + 1)\tau]$. -/
theorem lagOsc_n_step_solution {τ : ℝ} (u φ : ℝ → ℝ) (A B : ℝ)
    (hInit : ∀ s ∈ Set.Icc (-2 * τ) 0, u s = φ s)
    (hRec : ∀ s : ℝ, u s + u (s - 2 * τ) = A * Real.sin (s - τ) - B * Real.cos (s - τ))
    (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (2 * (n : ℝ) * τ) (2 * ((n : ℝ) + 1) * τ)) :
    u t = (-1 : ℝ) ^ (n + 1) * φ (t - 2 * ((n : ℝ) + 1) * τ) + ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * (A * Real.sin (t - (2 * (k : ℝ) + 1) * τ) -
        B * Real.cos (t - (2 * (k : ℝ) + 1) * τ)) := by
  have htel := lagOsc_telescoping_recursion τ u A B hRec (n + 1) t; push_cast at htel
  rw [htel, hInit (t - 2 * ((n : ℝ) + 1) * τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩]

/-- Exact rotated initial-data formulas for $(A, B) = (I_1(-\tau), I_2(-\tau))$. -/
theorem lagOsc_constants_from_initial_data (τ : ℝ) (u φ : ℝ → ℝ)
    (hu0 : u 0 = φ 0) (hu2 : u (-2 * τ) = φ (-2 * τ))
    (hdu0 : deriv u 0 = deriv φ 0) (hdu2 : deriv u (-2 * τ) = deriv φ (-2 * τ)) :
    lagOscI1 τ u (-τ) =
        Real.cos τ * (deriv φ 0 + deriv φ (-2 * τ)) - Real.sin τ * (φ 0 + φ (-2 * τ)) ∧
      lagOscI2 τ u (-τ) =
        -Real.sin τ * (deriv φ 0 + deriv φ (-2 * τ)) - Real.cos τ * (φ 0 + φ (-2 * τ)) := by
  rw [lagOscI1_def, lagOscI2_def, show -τ + τ = 0 by ring, show -τ - τ = -2 * τ by ring,
    hu0, hu2, hdu0, hdu2, Real.cos_neg, Real.sin_neg]; exact ⟨by ring, by ring⟩

/-- End-to-end Cauchy solution theorem for global $C^2$ solutions of Elsgolts `(5.25)`. -/
theorem lagOsc_cauchy_n_step_of_elsgolts {τ : ℝ} (hτ : 0 ≤ τ) (u φ : ℝ → ℝ)
    (hu : ContDiff ℝ 2 u) (hSol : ∀ t : ℝ, IsLagOscElsgoltsSolution τ u t)
    (hInit : MatchesTwoDelayInitialValue τ (-τ) φ u) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (2 * (n : ℝ) * τ) (2 * ((n : ℝ) + 1) * τ)) :
    let A := Real.cos τ * (deriv φ 0 + deriv φ (-2 * τ)) - Real.sin τ * (φ 0 + φ (-2 * τ))
    let B := -Real.sin τ * (deriv φ 0 + deriv φ (-2 * τ)) - Real.cos τ * (φ 0 + φ (-2 * τ))
    u t = (-1 : ℝ) ^ (n + 1) * φ (t - 2 * ((n : ℝ) + 1) * τ) + ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * (A * Real.sin (t - (2 * (k : ℝ) + 1) * τ) -
        B * Real.cos (t - (2 * (k : ℝ) + 1) * τ)) := by
  intro A B
  have hTwo := (isLagOscElsgoltsSolution_iff_isTwoDelaySecondOrderSolution τ Set.univ u).mp
    fun s _ ↦ hSol s
  have hu1 := (hu.of_le one_le_two).differentiable one_ne_zero
  have hdu1 := (((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hu).2.2).differentiable one_ne_zero
  have hI1 := fun s ↦ evalFirstOrderJet_eq_const_on_of_isDifferentialFirstIntegral convex_univ
    (isDifferentialFirstIntegral_lagOscI1Jet τ Set.univ) hTwo differentiable_uncurry9_lagOscI1Jet
    hu1 hdu1 s trivial (-τ) trivial
  have hI2 := fun s ↦ evalFirstOrderJet_eq_const_on_of_isDifferentialFirstIntegral convex_univ
    (isDifferentialFirstIntegral_lagOscI2Jet τ Set.univ) hTwo differentiable_uncurry9_lagOscI2Jet
    hu1 hdu1 s trivial (-τ) trivial
  simp only [evalFirstOrderJet_lagOscI1Jet] at hI1; simp only [evalFirstOrderJet_lagOscI2Jet] at hI2
  have hm0 := (matchesTwoDelayInitialValue_iff τ (-τ) φ u).mp hInit 0 ⟨by linarith, by linarith⟩
  have hm2 := (matchesTwoDelayInitialValue_iff τ (-τ) φ u).mp hInit (-2 * τ)
    ⟨by linarith, by linarith⟩
  obtain ⟨hA, hB⟩ := lagOsc_constants_from_initial_data τ u φ hm0.1 hm2.1 hm0.2.1 hm2.2.1
  refine lagOsc_n_step_solution u φ A B (fun s hs ↦ ?_) (fun s ↦ ?_) n ht
  · exact ((matchesTwoDelayInitialValue_iff τ (-τ) φ u).mp hInit s
      ⟨by linarith [hs.1], by linarith [hs.2]⟩).1
  · exact lagOsc_shifted_recursion τ u A B s ((hI1 (s - τ)).trans hA) ((hI2 (s - τ)).trans hB)

theorem lagOsc_constants_from_initial_data_two_pi_int (k : ℤ) (u φ : ℝ → ℝ) (hu0 : u 0 = φ 0)
    (hu2 : u (-2 * ((k : ℝ) * (2 * Real.pi))) = φ (-2 * ((k : ℝ) * (2 * Real.pi))))
    (hdu0 : deriv u 0 = deriv φ 0) (hdu2 : deriv u (-2 * ((k : ℝ) * (2 * Real.pi))) =
      deriv φ (-2 * ((k : ℝ) * (2 * Real.pi)))) :
    lagOscI1 ((k : ℝ) * (2 * Real.pi)) u (-((k : ℝ) * (2 * Real.pi))) =
        deriv φ 0 + deriv φ (-2 * ((k : ℝ) * (2 * Real.pi))) ∧
      lagOscI2 ((k : ℝ) * (2 * Real.pi)) u (-((k : ℝ) * (2 * Real.pi))) =
        -φ 0 - φ (-2 * ((k : ℝ) * (2 * Real.pi))) := by
  obtain ⟨hA, hB⟩ := lagOsc_constants_from_initial_data _ u φ hu0 hu2 hdu0 hdu2
  have hsin : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℤ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_int_mul_pi (2 * k)
  rw [hA, hB, Real.cos_int_mul_two_pi k, hsin]; exact ⟨by ring, by ring⟩

/-- **Subsection 5.5 initial-data erratum counterexample** at $\tau = \pi > 0$,
$u = \varphi = \sin$. -/
theorem lagOsc_unrotated_initial_constants_counterexample :
    0 < Real.pi ∧ ContDiff ℝ ∞ Real.sin ∧
      (∀ t : ℝ, IsLagOscElsgoltsSolution Real.pi Real.sin t) ∧
      MatchesTwoDelayInitialValue Real.pi (-Real.pi) Real.sin Real.sin ∧
      lagOscI1 Real.pi Real.sin (-Real.pi) = -2 ∧
      deriv Real.sin 0 + deriv Real.sin (-2 * Real.pi) = 2 ∧
      lagOscI1 Real.pi Real.sin (-Real.pi) ≠ deriv Real.sin 0 + deriv Real.sin (-2 * Real.pi) ∧
      (let Ap := deriv Real.sin 0 + deriv Real.sin (-2 * Real.pi)
       let Bp := -Real.sin 0 - Real.sin (-2 * Real.pi)
       Real.sin (Real.pi / 2) ≠
         Ap * Real.sin (Real.pi / 2 - Real.pi) - Bp * Real.cos (Real.pi / 2 - Real.pi) -
           Real.sin (Real.pi / 2 - 2 * Real.pi)) := by
  have hMatch : MatchesTwoDelayInitialValue Real.pi (-Real.pi) Real.sin Real.sin := by
    rw [matchesTwoDelayInitialValue_iff]; exact fun _ _ ↦ ⟨rfl, rfl, rfl⟩
  have hcos2pi : Real.cos (-2 * Real.pi) = 1 := by simp
  have hsin2pi : Real.sin (-2 * Real.pi) = 0 := by simp
  have hI1 : lagOscI1 Real.pi Real.sin (-Real.pi) = -2 := by
    obtain ⟨hA, -⟩ := lagOsc_constants_from_initial_data Real.pi Real.sin Real.sin rfl rfl rfl rfl
    rw [hA, Real.deriv_sin, Real.cos_pi, Real.sin_pi, Real.cos_zero, hcos2pi]; norm_num
  have hAp : deriv Real.sin 0 + deriv Real.sin (-2 * Real.pi) = 2 := by
    rw [Real.deriv_sin, Real.cos_zero, hcos2pi]; norm_num
  refine ⟨Real.pi_pos, Real.contDiff_sin, isLagOscElsgoltsSolution_sin Real.pi, hMatch, hI1, hAp,
    by rw [hI1, hAp]; norm_num, ?_⟩
  dsimp only; rw [hAp, Real.sin_zero, hsin2pi, Real.sin_pi_div_two,
    show Real.pi / 2 - Real.pi = -(Real.pi / 2) by ring, Real.sin_neg, Real.cos_neg,
    Real.sin_pi_div_two, Real.cos_pi_div_two,
    show Real.pi / 2 - 2 * Real.pi = -(Real.pi / 2) - Real.pi by ring,
    Real.sin_sub_pi, Real.sin_neg, Real.sin_pi_div_two]; norm_num

end Papers.arxiv_2510_25391
end

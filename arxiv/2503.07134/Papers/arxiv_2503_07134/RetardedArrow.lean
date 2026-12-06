module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2503_07134.RetardedDefs
public import Papers.arxiv_2503_07134.StandardArrow

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Retarded Optimal Control: Arrow Sufficiency, Counterexample, and Repairs

This module formalizes Section 4.4 (`4-4-Arrow.tex:1-115`) of Nico Tauchnitz's monograph *Optimal
control problems with free right end point* (`arXiv:2503.07134v1`) under standard Lean axioms.

## Main declarations

* `RetardedControlProblem.retardedHamiltonian`,
  `RetardedControlProblem.shiftedCoupledPontryagin`,
  `RetardedControlProblem.shiftedCoupledHamiltonian`, `RetardedControlProblem.IsGlobalMin`:
  maximized retarded Hamiltonian, shifted coupled functionals, and global optimality.
* `retarded_arrow_counterexample`: refutation of `4-4-Arrow.tex:14-25` on `[0, 2]` (`Δ = 1`,
  `u₀ = 1`, `φ = 10u`, `f = v²(1 - x²)`) at `(0, 0, 0)`.
* `retarded_arrow_sufficient_of_joint_max`: repaired retarded Arrow theorem with a.e. joint
  maximization `H^Z[t] = ℋ^Z[t]` and `BddAbove` on `U × U`.
* `retarded_arrow_sufficient_coupled_on`, `retarded_arrow_sufficient_coupled`: Arrow sufficiency
  for separable retarded systems (`f = f₁ + f₂`, `φ = φ₁ + φ₂`).

## Formalization notes

* The literal retarded Arrow theorem in `4-4-Arrow.tex:14-25` is false as stated
  (`retarded_arrow_counterexample`) because the coupled PMP maximum condition does not imply joint
  maximization in `(u, v)`. Repaired via `retarded_arrow_sufficient_of_joint_max`,
  `retarded_arrow_sufficient_coupled_on`, and `retarded_arrow_sufficient_coupled`.
* Because Lean's `sSup` on `ℝ` totalizes unbounded-above sets to `0`, the Arrow sufficiency
  theorems include explicit `BddAbove` hypotheses on the Pontryagin function so the supremum
  Hamiltonians agree with the finite real suprema assumed in `4-4-Arrow.tex`.
-/

public section

namespace Papers.arxiv_2503_07134

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Delayed Hamiltonians and Global Optimality -/

namespace RetardedControlProblem

section Hamiltonians

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (P : RetardedControlProblem E X)

/-- Maximized retarded Hamiltonian `ℋ^Z(t, x, y, p)`. -/
noncomputable def retardedHamiltonian (t : ℝ) (x y p : E) : ℝ :=
  sSup ((fun uv : X × X ↦ P.retardedPontryagin t x y uv.1 uv.2 p) '' (P.U ×ˢ P.U))

lemma retardedHamiltonian_def : P.retardedHamiltonian = fun t x y p ↦
    sSup ((fun uv : X × X ↦ P.retardedPontryagin t x y uv.1 uv.2 p) '' (P.U ×ˢ P.U)) := by rfl

@[simp, grind =] lemma retardedHamiltonian_apply (t : ℝ) (x y p : E) :
    P.retardedHamiltonian t x y p =
      sSup ((fun uv : X × X ↦ P.retardedPontryagin t x y uv.1 uv.2 p) '' (P.U ×ˢ P.U)) := by rfl

/-- Shifted coupled Pontryagin function along `(xStar, uStar, p)` evaluated at `(t, x, u)`. -/
noncomputable def shiftedCoupledPontryagin (xStar : ℝ → E) (uStar : ℝ → X) (p : ℝ → E)
    (t : ℝ) (x : E) (u : X) : ℝ :=
  P.retardedPontryagin t x (P.delayedState xStar (t - P.Δ)) u
      (P.delayedControl uStar (t - P.Δ)) (p t) +
    (Icc P.t₀ (P.t₁ - P.Δ)).indicator (fun s ↦ P.retardedPontryagin (s + P.Δ)
      (xStar (s + P.Δ)) x (uStar (s + P.Δ)) u (p (s + P.Δ))) t

lemma shiftedCoupledPontryagin_def (xStar : ℝ → E) (uStar : ℝ → X) (p : ℝ → E) :
    P.shiftedCoupledPontryagin xStar uStar p = fun t x u ↦
      P.retardedPontryagin t x (P.delayedState xStar (t - P.Δ)) u
          (P.delayedControl uStar (t - P.Δ)) (p t) +
        (Icc P.t₀ (P.t₁ - P.Δ)).indicator (fun s ↦ P.retardedPontryagin (s + P.Δ)
          (xStar (s + P.Δ)) x (uStar (s + P.Δ)) u (p (s + P.Δ))) t := by rfl

@[simp, grind =] lemma shiftedCoupledPontryagin_apply (xStar : ℝ → E) (uStar : ℝ → X)
    (p : ℝ → E) (t : ℝ) (x : E) (u : X) :
    P.shiftedCoupledPontryagin xStar uStar p t x u =
      P.retardedPontryagin t x (P.delayedState xStar (t - P.Δ)) u
          (P.delayedControl uStar (t - P.Δ)) (p t) +
        (Icc P.t₀ (P.t₁ - P.Δ)).indicator (fun s ↦ P.retardedPontryagin (s + P.Δ)
          (xStar (s + P.Δ)) x (uStar (s + P.Δ)) u (p (s + P.Δ))) t := by rfl

/-- Shifted coupled maximized Hamiltonian `ℋ_c(t, x, p)`. -/
noncomputable def shiftedCoupledHamiltonian (xStar : ℝ → E) (uStar : ℝ → X) (p : ℝ → E)
    (t : ℝ) (x : E) : ℝ :=
  sSup ((fun u ↦ P.shiftedCoupledPontryagin xStar uStar p t x u) '' P.U)

lemma shiftedCoupledHamiltonian_def (xStar : ℝ → E) (uStar : ℝ → X) (p : ℝ → E) :
    P.shiftedCoupledHamiltonian xStar uStar p = fun t x ↦
      sSup ((fun u ↦ P.shiftedCoupledPontryagin xStar uStar p t x u) '' P.U) := by rfl

@[simp, grind =] lemma shiftedCoupledHamiltonian_apply (xStar : ℝ → E) (uStar : ℝ → X)
    (p : ℝ → E) (t : ℝ) (x : E) : P.shiftedCoupledHamiltonian xStar uStar p t x =
      sSup ((fun u ↦ P.shiftedCoupledPontryagin xStar uStar p t x u) '' P.U) := by rfl

/-- Equivalence between `IsRetardedPMPMaximum` and maximization of `shiftedCoupledPontryagin`. -/
theorem isRetardedPMPMaximum_iff_shiftedCoupled {xStar : ℝ → E} {uStar : ℝ → X}
    {p : ℝ → E} {t : ℝ} :
    P.IsRetardedPMPMaximum xStar uStar p t ↔
      ∀ u ∈ P.U, P.shiftedCoupledPontryagin xStar uStar p t (xStar t) u ≤
        P.shiftedCoupledPontryagin xStar uStar p t (xStar t) (uStar t) := by
  simp only [isRetardedPMPMaximum_iff, shiftedCoupledPontryagin_apply]
  by_cases ht : t ∈ Icc P.t₀ (P.t₁ - P.Δ) <;> simp [ht]

end Hamiltonians

section GlobalOpt

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
  (P : RetardedControlProblem E X)

/-- Global optimality of an admissible process `(xStar, uStar)`. -/
def IsGlobalMin (xStar : ℝ → E) (uStar : ℝ → X) : Prop :=
  P.IsAdmissible xStar uStar ∧
    ∀ x : ℝ → E, ∀ u : ℝ → X, P.IsAdmissible x u → P.objective xStar uStar ≤ P.objective x u

lemma isGlobalMin_def (xStar : ℝ → E) (uStar : ℝ → X) :
    P.IsGlobalMin xStar uStar = (P.IsAdmissible xStar uStar ∧ ∀ x : ℝ → E, ∀ u : ℝ → X,
      P.IsAdmissible x u → P.objective xStar uStar ≤ P.objective x u) := by rfl

@[simp, grind =] lemma isGlobalMin_iff (xStar : ℝ → E) (uStar : ℝ → X) :
    P.IsGlobalMin xStar uStar ↔ P.IsAdmissible xStar uStar ∧ ∀ x : ℝ → E, ∀ u : ℝ → X,
      P.IsAdmissible x u → P.objective xStar uStar ≤ P.objective x u := by rfl

/-- Every global minimum is a strong local minimum. -/
theorem IsGlobalMin.isStrongLocalMin {xStar : ℝ → E} {uStar : ℝ → X}
    (h : P.IsGlobalMin xStar uStar) : P.IsStrongLocalMin xStar uStar := by
  rw [P.isGlobalMin_iff] at h
  exact (P.isStrongLocalMin_iff _ _).mpr ⟨h.1, 1, zero_lt_one, fun x u hadm _ ↦ h.2 x u hadm⟩

end GlobalOpt

end RetardedControlProblem

/-! ### Counterexample to the Literal Theorem in Section 4.4 (`4-4-Arrow.tex:14-25`) -/

section Counterexample

/-- Retarded control problem on `[0, 2]` with `Δ = 1`, `x₀ = 0`, `u₀ = 1`, `U = [0, 1]`,
`f(t, x, y, u, v) = v² (1 - x²)`, `φ(t, x, y, u, v) = 10 u`, and `S = 0`. -/
@[expose] def retardedArrowCounterProblem : RetardedControlProblem ℝ ℝ where
  t₀ := 0; t₁ := 2; Δ := 1; x₀ := 0; u₀ := 1; U := Icc 0 1
  f := fun _ x _ _ v ↦ v ^ 2 * (1 - x ^ 2); φ := fun _ _ _ u _ ↦ 10 * u; S := fun _ ↦ 0

@[simp] lemma retardedArrowCounterProblem_t₀ : retardedArrowCounterProblem.t₀ = 0 := rfl
@[simp] lemma retardedArrowCounterProblem_t₁ : retardedArrowCounterProblem.t₁ = 2 := rfl
@[simp] lemma retardedArrowCounterProblem_Δ : retardedArrowCounterProblem.Δ = 1 := rfl
@[simp] lemma retardedArrowCounterProblem_x₀ : retardedArrowCounterProblem.x₀ = 0 := rfl
@[simp] lemma retardedArrowCounterProblem_u₀ : retardedArrowCounterProblem.u₀ = 1 := rfl
@[simp] lemma retardedArrowCounterProblem_U : retardedArrowCounterProblem.U = Icc 0 1 := rfl
@[simp] lemma retardedArrowCounterProblem_f (t x y u v : ℝ) :
    retardedArrowCounterProblem.f t x y u v = v ^ 2 * (1 - x ^ 2) := rfl
@[simp] lemma retardedArrowCounterProblem_φ (t x y u v : ℝ) :
    retardedArrowCounterProblem.φ t x y u v = 10 * u := rfl
@[simp] lemma retardedArrowCounterProblem_S (x : ℝ) :
    retardedArrowCounterProblem.S x = 0 := rfl

/-- Perturbation control `u_ε(t) = ε` on `[0, 1)` and `0` on `[1, 2]`. -/
noncomputable def retardedArrowCounterControl (ε t : ℝ) : ℝ := if t < 1 then ε else 0

lemma retardedArrowCounterControl_def (ε : ℝ) :
    retardedArrowCounterControl ε = fun t ↦ if t < 1 then ε else 0 := by rfl

@[simp, grind =] lemma retardedArrowCounterControl_apply (ε t : ℝ) :
    retardedArrowCounterControl ε t = if t < 1 then ε else 0 := by rfl

/-- Corresponding state trajectory `x_ε(t) = 10 ε t` on `[0, 1)` and `10 ε` on `[1, 2]`. -/
noncomputable def retardedArrowCounterState (ε t : ℝ) : ℝ :=
  if t < 1 then 10 * ε * t else 10 * ε

lemma retardedArrowCounterState_def (ε : ℝ) :
    retardedArrowCounterState ε = fun t ↦ if t < 1 then 10 * ε * t else 10 * ε := by rfl

@[simp, grind =] lemma retardedArrowCounterState_apply (ε t : ℝ) :
    retardedArrowCounterState ε t = if t < 1 then 10 * ε * t else 10 * ε := by rfl

private lemma retardedArrowCounterState_admissible {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    retardedArrowCounterProblem.IsAdmissible
      (retardedArrowCounterState ε) (retardedArrowCounterControl ε) := by
  let P := retardedArrowCounterProblem
  have hx_pc1 : TauCeti.IsPiecewiseC1On (retardedArrowCounterState ε) 0 2 := by
    have h1 : TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ 10 * ε * t) 0 1 :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_const.mul contDiff_id).contDiffOn
    have h2 : TauCeti.IsPiecewiseC1On (fun _ : ℝ ↦ 10 * ε) 1 2 :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const
    refine (h1.if_le h2 (by norm_num) (by norm_num) (by ring)).congr fun t _ ↦ ?_
    dsimp only [retardedArrowCounterState]
    rcases lt_trichotomy t 1 with h | rfl | h
    · simp [h, h.le]
    · simp
    · simp [h.not_gt, h.not_ge]
  have hu_pc : IsPiecewiseContinuousOn (retardedArrowCounterControl ε) 0 2 :=
    (isPiecewiseContinuousOn_of_continuousOn continuousOn_const).piecewise_lt
      (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) ⟨zero_lt_one, one_lt_two⟩
  refine (P.isAdmissible_iff _ _).mpr ⟨hx_pc1, hu_pc, fun t _ ↦ ?_, by simp [P], by simp [P],
    ⟨{1}, by norm_num [P], fun t ht ↦ ?_⟩⟩
  · simp only [P, retardedArrowCounterProblem_U, retardedArrowCounterControl_apply]
    split_ifs <;> simp [hε0, hε1]
  · rcases lt_or_gt_of_ne (by simpa using ht.2 : t ≠ 1) with hlt | hgt
    · have hd : HasDerivAt (fun s : ℝ ↦ 10 * ε * s) (10 * ε) t := by
        simpa using (hasDerivAt_id' t).const_mul (10 * ε)
      exact (hd.congr_of_eventuallyEq (by
        filter_upwards [Iio_mem_nhds hlt] with s (hs : s < 1); simp [hs])
        ).congr_deriv (by simp [P, hlt])
    · exact ((hasDerivAt_const t (10 * ε)).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hgt] with s (hs : 1 < s)
        simp [hs.not_gt])).congr_deriv (by simp [P, hgt.not_gt])

private lemma retardedArrowCounterState_objective {ε : ℝ} :
    retardedArrowCounterProblem.objective
      (retardedArrowCounterState ε) (retardedArrowCounterControl ε) =
      1 - (97 / 3 : ℝ) * ε ^ 2 - 100 * ε ^ 4 := by
  let P := retardedArrowCounterProblem
  let g : ℝ → ℝ := fun t ↦ P.f t (retardedArrowCounterState ε t)
    (P.delayedState (retardedArrowCounterState ε) (t - P.Δ))
    (retardedArrowCounterControl ε t) (P.delayedControl (retardedArrowCounterControl ε) (t - P.Δ))
  have hg1 : IntervalIntegrable (fun t : ℝ ↦ 1 - 100 * ε ^ 2 * t ^ 2) volume 0 1 :=
    (continuous_const.sub (continuous_const.mul (continuous_pow 2))).intervalIntegrable 0 1
  have hg2 : IntervalIntegrable (fun _ : ℝ ↦ ε ^ 2 - 100 * ε ^ 4) volume 1 2 :=
    intervalIntegrable_const
  have hae1 : g =ᵐ[volume.restrict (uIoc 0 1)] fun t ↦ 1 - 100 * ε ^ 2 * t ^ 2 := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le zero_le_one]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with t ht1 htu
    have hlt1 : t < 1 := htu.2.lt_of_ne ht1
    simp only [g, P, retardedArrowCounterProblem_f, retardedArrowCounterProblem_Δ,
      P.delayedControl_of_lt (by linarith : t - 1 < 0), retardedArrowCounterProblem_u₀,
      retardedArrowCounterState_apply, ite_eq_left hlt1]; ring
  have hae2 : g =ᵐ[volume.restrict (uIoc 1 2)] fun _ ↦ ε ^ 2 - 100 * ε ^ 4 := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le one_le_two]
    filter_upwards [compl_mem_ae_iff.mpr ((Set.toFinite {(1 : ℝ), 2}).measure_zero volume)]
      with t ht12 htu
    have hlt2 : t < 2 := htu.2.lt_of_ne fun h ↦ ht12 (by simp [h])
    have hge : P.t₀ ≤ t - P.Δ := by
      simp only [P, retardedArrowCounterProblem_t₀, retardedArrowCounterProblem_Δ]; linarith [htu.1]
    dsimp only [g]
    rw [P.delayedControl_of_ge hge]
    simp only [P, retardedArrowCounterProblem_f, retardedArrowCounterProblem_Δ,
      retardedArrowCounterControl_apply, retardedArrowCounterState_apply,
      ite_eq_right htu.1.not_gt]
    split_ifs <;> [ring; linarith]
  have hi1 : ∫ t in (0 : ℝ)..1, g t = 1 - (100 / 3 : ℝ) * ε ^ 2 := by
    have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun s : ℝ ↦ s - (100 / 3 : ℝ) * ε ^ 2 * s ^ 3) (1 - 100 * ε ^ 2 * t ^ 2) t :=
      fun t _ ↦ by
        convert (hasDerivAt_id' t).sub
          ((hasDerivAt_pow 3 t).const_mul ((100 / 3 : ℝ) * ε ^ 2)) using 1; ring
    rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hder hg1]; norm_num
  have hi2 : ∫ t in (1 : ℝ)..2, g t = ε ^ 2 - 100 * ε ^ 4 := by
    rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae2),
      intervalIntegral.integral_const, smul_eq_mul]; norm_num
  rw [RetardedControlProblem.objective_apply, retardedArrowCounterProblem_t₀,
    retardedArrowCounterProblem_t₁, retardedArrowCounterProblem_S, add_zero,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hg1.congr_ae hae1.symm) (hg2.congr_ae hae2.symm)]
  change (∫ t in (0 : ℝ)..1, g t) + (∫ t in (1 : ℝ)..2, g t) = _
  rw [hi1, hi2]; ring

/-- **Refutation of the literal theorem in `4-4-Arrow.tex:14-25`**: on
`P = retardedArrowCounterProblem` with `x_* ≡ 0`, `u_* ≡ 0`, `p ≡ 0`, `γ = 1 / 2`, every
hypothesis of `4-4-Arrow.tex:14-25` holds, yet for `0 < ε < 1 / 20` the admissible perturbation
stays in the `γ`-tube and achieves strictly lower cost `1 - (97/3) ε² - 100 ε⁴ < 1`. -/
theorem retarded_arrow_counterexample :
    let P := retardedArrowCounterProblem
    let xStar : ℝ → ℝ := fun _ ↦ 0
    let uStar : ℝ → ℝ := fun _ ↦ 0
    let p : ℝ → ℝ := fun _ ↦ 0
    let γ : ℝ := 1 / 2
    P.t₀ < P.t₁ ∧ 0 < P.Δ ∧ P.IsAdmissible xStar uStar ∧ P.IsLipRegularWith xStar γ ∧
    TauCeti.IsPiecewiseC1On p P.t₀ P.t₁ ∧
    (∀ t ∈ Icc P.t₀ P.t₁, pwDeriv p P.t₁ t = P.retardedAdjointRHS xStar uStar p t) ∧
    p P.t₁ = -gradient P.S (xStar P.t₁) ∧
    (∀ t ∈ Icc P.t₀ P.t₁, P.IsRetardedPMPMaximum xStar uStar p t) ∧
    (∀ t ∈ Icc P.t₀ P.t₁, ∀ xy ∈ P.delayedBallProd xStar γ t,
      BddAbove ((fun uv : ℝ × ℝ ↦ P.retardedPontryagin t xy.1 xy.2 uv.1 uv.2 (p t)) ''
        (P.U ×ˢ P.U))) ∧
    (∀ t ∈ Icc P.t₀ P.t₁, ConcaveOn ℝ (P.delayedBallProd xStar γ t)
      (fun xy ↦ P.retardedHamiltonian t xy.1 xy.2 (p t))) ∧
    ConvexOn ℝ (Metric.ball (xStar P.t₁) γ) P.S ∧ P.objective xStar uStar = 1 ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 / 20 →
      P.IsAdmissible (retardedArrowCounterState ε) (retardedArrowCounterControl ε) ∧
      (∀ t ∈ Icc P.t₀ P.t₁, ‖retardedArrowCounterState ε t - xStar t‖ ≤ 10 * ε) ∧
      (∀ t ∈ Icc P.t₀ P.t₁, ‖retardedArrowCounterState ε t - xStar t‖ < γ) ∧
      P.objective (retardedArrowCounterState ε) (retardedArrowCounterControl ε) =
        1 - (97 / 3 : ℝ) * ε ^ 2 - 100 * ε ^ 4 ∧
      P.objective (retardedArrowCounterState ε) (retardedArrowCounterControl ε) <
        P.objective xStar uStar) ∧
    ¬ P.IsStrongLocalMin xStar uStar := by
  intro P xStar uStar p γ
  have hx_eq : xStar = retardedArrowCounterState 0 := funext fun t ↦ by simp [xStar]
  have hu_eq : uStar = retardedArrowCounterControl 0 := funext fun t ↦ by simp [uStar]
  have hadm0 : P.IsAdmissible xStar uStar := by
    rw [hx_eq, hu_eq]; exact retardedArrowCounterState_admissible le_rfl zero_le_one
  have hobj0 : P.objective xStar uStar = 1 := by
    rw [hx_eq, hu_eq, retardedArrowCounterState_objective]; norm_num
  have hreg0 : P.IsLipRegularWith xStar γ := by
    refine (P.isLipRegularWith_iff xStar γ).mpr ⟨by norm_num [γ], ?_, ?_,
      fun t _ x y _ _ u v ↦ ?_, ?_, ?_, ?_, ?_,
      by simp only [P]; exact differentiableAt_const _⟩
    · simp only [P, retardedArrowCounterProblem_f]; fun_prop
    · simp only [P, retardedArrowCounterProblem_φ]; fun_prop
    · simp only [P, retardedArrowCounterProblem_f, retardedArrowCounterProblem_φ]
      exact ⟨by fun_prop, differentiableAt_const _, differentiableAt_const _,
        differentiableAt_const _⟩
    · have hfx : (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
          fderiv ℝ (fun z ↦ P.f q.1 z q.2.2.1 q.2.2.2.1 q.2.2.2.2) q.2.1) =
          fun q ↦ (-(2 * q.2.2.2.2 ^ 2 * q.2.1)) • ContinuousLinearMap.id ℝ ℝ := by
        funext q; refine ContinuousLinearMap.ext fun v ↦ ?_
        have hd : HasDerivAt (fun z : ℝ ↦ q.2.2.2.2 ^ 2 * (1 - z ^ 2))
            (-(2 * q.2.2.2.2 ^ 2 * q.2.1)) q.2.1 := by
          convert ((hasDerivAt_const q.2.1 (1 : ℝ)).sub (hasDerivAt_pow 2 q.2.1)).const_mul
            (q.2.2.2.2 ^ 2) using 1; ring
        simp [P, hd.hasFDerivAt.fderiv]; ring
      rw [hfx]; fun_prop
    · rw [show (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ fderiv ℝ (fun z ↦ P.f q.1 q.2.1 z
        q.2.2.2.1 q.2.2.2.2) q.2.2.1) = fun _ ↦ 0 from by
        funext q; refine ContinuousLinearMap.ext fun v ↦ ?_; simp [P]]
      exact continuousOn_const
    · rw [show (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ fderiv ℝ (fun z ↦ P.φ q.1 z q.2.2.1
        q.2.2.2.1 q.2.2.2.2) q.2.1) = fun _ ↦ 0 from by
        funext q; refine ContinuousLinearMap.ext fun v ↦ ?_; simp [P]]
      exact continuousOn_const
    · rw [show (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦ fderiv ℝ (fun z ↦ P.φ q.1 q.2.1 z
        q.2.2.2.1 q.2.2.2.2) q.2.2.1) = fun _ ↦ 0 from by
        funext q; refine ContinuousLinearMap.ext fun v ↦ ?_; simp [P]]
      exact continuousOn_const
  have hadj : ∀ t ∈ Icc P.t₀ P.t₁, pwDeriv p P.t₁ t = P.retardedAdjointRHS xStar uStar p t := by
    intro t ht
    rw [pwDeriv_eq_deriv_of_differentiableAt (differentiableAt_const (0 : ℝ)) ht.2,
      RetardedControlProblem.retardedAdjointRHS_apply]
    simp only [p, xStar, uStar, P, RetardedControlProblem.retardedPontryagin_apply,
      retardedArrowCounterProblem_φ, retardedArrowCounterProblem_f, retardedArrowCounterProblem_t₀,
      retardedArrowCounterProblem_t₁, retardedArrowCounterProblem_Δ, inner_zero_left, zero_sub,
      deriv_const']
    have hdz : HasDerivAt (fun z : ℝ ↦
        -(retardedArrowCounterProblem.delayedControl (fun _ ↦ 0) (t - 1) ^ 2 * (1 - z ^ 2)))
        0 (0 : ℝ) := by
      convert (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_pow 2 (0 : ℝ))).const_mul
        (retardedArrowCounterProblem.delayedControl (fun _ ↦ 0) (t - 1) ^ 2)).neg using 1; ring
    have hg1 : gradient (fun z : ℝ ↦
        -(retardedArrowCounterProblem.delayedControl (fun _ ↦ 0) (t - 1) ^ 2 * (1 - z ^ 2)))
        (0 : ℝ) = 0 := by simpa using hdz.hasGradientAt.gradient
    have hg2 : gradient (fun _ : ℝ ↦ -(0 ^ 2 * (1 - 0 ^ 2) : ℝ)) (0 : ℝ) = 0 := by simp
    rw [hg1, hg2]; simp
  have hmax : ∀ t ∈ Icc P.t₀ P.t₁, P.IsRetardedPMPMaximum xStar uStar p t := fun t _ ↦
    (P.isRetardedPMPMaximum_iff _ _ _ _).mpr fun u hu ↦ by
      have hu0 : 0 ≤ u := hu.1
      simp only [RetardedControlProblem.retardedPontryagin_apply, xStar, uStar, p, P,
        retardedArrowCounterProblem_φ, retardedArrowCounterProblem_f,
        retardedArrowCounterProblem_t₀, retardedArrowCounterProblem_t₁,
        retardedArrowCounterProblem_Δ, inner_zero_left, zero_sub]
      by_cases ht : t ∈ Icc (0 : ℝ) (2 - 1)
      · rw [indicator_of_mem ht, indicator_of_mem ht]; norm_num; nlinarith [sq_nonneg u]
      · simp [ht]
  have hH_zero : ∀ t ∈ Icc P.t₀ P.t₁, ∀ xy ∈ P.delayedBallProd xStar γ t,
      BddAbove ((fun uv : ℝ × ℝ ↦ P.retardedPontryagin t xy.1 xy.2 uv.1 uv.2 (p t)) ''
        (P.U ×ˢ P.U)) ∧ P.retardedHamiltonian t xy.1 xy.2 (p t) = 0 := by
    intro t _ xy hxy
    have hx_bd : |xy.1| < 1 / 2 := by
      simpa [P, xStar, γ, Real.norm_eq_abs] using (P.mem_delayedBallProd_iff.mp hxy).1
    have hpos : 0 < 1 - xy.1 ^ 2 := by nlinarith [abs_lt.mp hx_bd]
    have hle0 : ∀ uv ∈ P.U ×ˢ P.U, P.retardedPontryagin t xy.1 xy.2 uv.1 uv.2 (p t) ≤ 0 := by
      intro uv _
      simp only [RetardedControlProblem.retardedPontryagin_apply, P, p,
        retardedArrowCounterProblem_φ, retardedArrowCounterProblem_f, inner_zero_left, zero_sub]
      nlinarith [sq_nonneg uv.2]
    have h0mem : (0 : ℝ) ∈ (fun uv : ℝ × ℝ ↦
        P.retardedPontryagin t xy.1 xy.2 uv.1 uv.2 (p t)) '' (P.U ×ˢ P.U) :=
      ⟨(0, 0), by simp [P], by simp [P, p]⟩
    refine ⟨⟨0, by rintro _ ⟨uv, huv, rfl⟩; exact hle0 uv huv⟩, ?_⟩
    rw [RetardedControlProblem.retardedHamiltonian_apply]
    exact csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨0, h0mem⟩
      (by rintro _ ⟨uv, huv, rfl⟩; exact hle0 uv huv) fun w hw ↦ ⟨0, h0mem, hw⟩
  have hconc : ∀ t ∈ Icc P.t₀ P.t₁, ConcaveOn ℝ (P.delayedBallProd xStar γ t)
      (fun xy ↦ P.retardedHamiltonian t xy.1 xy.2 (p t)) := fun t ht ↦ by
    have hcv : Convex ℝ (P.delayedBallProd xStar γ t) := by
      rw [P.delayedBallProd_def]; exact (convex_ball _ _).prod (convex_ball _ _)
    exact (concaveOn_const (0 : ℝ) hcv).congr fun xy hxy ↦ (hH_zero t ht xy hxy).2.symm
  have hpert : ∀ ε : ℝ, 0 < ε → ε < 1 / 20 →
      P.IsAdmissible (retardedArrowCounterState ε) (retardedArrowCounterControl ε) ∧
      (∀ t ∈ Icc P.t₀ P.t₁, ‖retardedArrowCounterState ε t - xStar t‖ ≤ 10 * ε) ∧
      (∀ t ∈ Icc P.t₀ P.t₁, ‖retardedArrowCounterState ε t - xStar t‖ < γ) ∧
      P.objective (retardedArrowCounterState ε) (retardedArrowCounterControl ε) =
        1 - (97 / 3 : ℝ) * ε ^ 2 - 100 * ε ^ 4 ∧
      P.objective (retardedArrowCounterState ε) (retardedArrowCounterControl ε) <
        P.objective xStar uStar := by
    intro ε hε0 hε20
    have hbd : ∀ t ∈ Icc P.t₀ P.t₁, ‖retardedArrowCounterState ε t - xStar t‖ ≤ 10 * ε := by
      intro t ht; have ht0 : 0 ≤ t := ht.1
      simp only [retardedArrowCounterState_apply, xStar, sub_zero, Real.norm_eq_abs]
      split_ifs <;> rw [abs_of_nonneg (by positivity)]
      nlinarith
    have hobj_eq := retardedArrowCounterState_objective (ε := ε)
    exact ⟨retardedArrowCounterState_admissible hε0.le (by linarith), hbd,
      fun t ht ↦ (hbd t ht).trans_lt (by dsimp [γ]; linarith), hobj_eq,
      by rw [hobj_eq, hobj0]; nlinarith [sq_pos_of_pos hε0, sq_nonneg (ε ^ 2)]⟩
  have hnot_min : ¬ P.IsStrongLocalMin xStar uStar := by
    intro hmin; obtain ⟨_, δ, hδ, hmin'⟩ := (P.isStrongLocalMin_iff _ _).mp hmin
    let ε := min (1 / 40) (δ / 20)
    obtain ⟨hadm_ε, hbd_ε, _, _, hobj_lt⟩ := hpert ε (lt_min (by norm_num) (by positivity))
      ((min_le_left _ _).trans_lt (by norm_num))
    linarith [hmin' _ _ hadm_ε fun t ht ↦ (hbd_ε t ht).trans_lt
      (by dsimp [ε]; linarith [min_le_right (1 / 40 : ℝ) (δ / 20)])]
  have hp_grad : p P.t₁ = -gradient P.S (xStar P.t₁) := by
    have hg : gradient P.S (xStar P.t₁) = 0 := by
      dsimp only [P]
      rw [show retardedArrowCounterProblem.S = fun _ ↦ 0 from funext retardedArrowCounterProblem_S]
      simp
    simp [p, hg]
  exact ⟨by norm_num [P], by norm_num [P], hadm0, hreg0,
    TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const, hadj, hp_grad, hmax,
    fun t ht xy hxy ↦ (hH_zero t ht xy hxy).1, hconc, convexOn_const (0 : ℝ) (convex_ball _ _),
    hobj0, hpert, hnot_min⟩

end Counterexample

/-! ### Repaired Retarded Arrow Sufficient Conditions -/

section RepairedArrow

private lemma eq_gradient_of_isLocalMax_sub_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → ℝ} {g₀ v x₀ : E}
    (hg : HasGradientAt g g₀ x₀) (hmax : IsLocalMax (fun x ↦ g x - ⟪v, x - x₀⟫_ℝ) x₀) :
    v = g₀ := by
  have hlin : HasFDerivAt (fun x ↦ ⟪v, x - x₀⟫_ℝ) (InnerProductSpace.toDual ℝ E v) x₀ := by
    rw [show (fun x ↦ ⟪v, x - x₀⟫_ℝ) = fun x ↦ InnerProductSpace.toDual ℝ E v x -
        InnerProductSpace.toDual ℝ E v x₀ from
      funext fun x ↦ by simp [InnerProductSpace.toDual_apply_apply, inner_sub_right]]
    exact (InnerProductSpace.toDual ℝ E v).hasFDerivAt.sub_const _
  have hfd := (hasGradientAt_iff_hasFDerivAt.mp hg).sub hlin
  rw [← map_sub] at hfd
  exact (sub_eq_zero.mp ((InnerProductSpace.toDual ℝ E).map_eq_zero_iff.mp
    (hmax.hasFDerivAt_eq_zero hfd))).symm

private lemma retarded_arrow_joint_subgradient {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : RetardedControlProblem E X} {xStar p : ℝ → E} {uStar : ℝ → X} {γ t : ℝ}
    (ht : t ∈ Icc P.t₀ P.t₁) (hreg : P.IsLipRegularWith xStar γ)
    (hu : uStar t ∈ P.U) (hv : P.delayedControl uStar (t - P.Δ) ∈ P.U)
    (hbdd : ∀ xy ∈ P.delayedBallProd xStar γ t, BddAbove
      ((fun uv : X × X ↦ P.retardedPontryagin t xy.1 xy.2 uv.1 uv.2 (p t)) '' (P.U ×ˢ P.U)))
    (hmax : P.retardedPontryagin t (xStar t) (P.delayedState xStar (t - P.Δ))
        (uStar t) (P.delayedControl uStar (t - P.Δ)) (p t) =
      P.retardedHamiltonian t (xStar t) (P.delayedState xStar (t - P.Δ)) (p t))
    (hconc : ConcaveOn ℝ (P.delayedBallProd xStar γ t)
      (fun xy ↦ P.retardedHamiltonian t xy.1 xy.2 (p t))) :
    ∀ x y : E, (x, y) ∈ P.delayedBallProd xStar γ t →
      P.retardedHamiltonian t x y (p t) -
          P.retardedHamiltonian t (xStar t) (P.delayedState xStar (t - P.Δ)) (p t) ≤
        ⟪gradient (fun z ↦ P.retardedPontryagin t z (P.delayedState xStar (t - P.Δ))
            (uStar t) (P.delayedControl uStar (t - P.Δ)) (p t)) (xStar t), x - xStar t⟫_ℝ +
          ⟪gradient (fun z ↦ P.retardedPontryagin t (xStar t) z (uStar t)
            (P.delayedControl uStar (t - P.Δ)) (p t)) (P.delayedState xStar (t - P.Δ)),
            y - P.delayedState xStar (t - P.Δ)⟫_ℝ := by
  have hreg' := (P.isLipRegularWith_iff _ _).mp hreg; have hγ := hreg'.1
  let y₀ := P.delayedState xStar (t - P.Δ); let u₀ := uStar t
  let v₀ := P.delayedControl uStar (t - P.Δ); let e := WithLp.prodContinuousLinearEquiv 2 ℝ E E
  let V : Set (WithLp 2 (E × E)) := e ⁻¹' P.delayedBallProd xStar γ t
  have hV_open : IsOpen V := by
    dsimp only [V]; rw [P.delayedBallProd_def]
    exact (Metric.isOpen_ball.prod Metric.isOpen_ball).preimage e.continuous
  let z₀ : WithLp 2 (E × E) := e.symm (xStar t, y₀)
  have hz₀_mem : z₀ ∈ V := P.mem_delayedBallProd_iff.mpr (by simp [z₀, y₀, hγ])
  let ℋ_lp : WithLp 2 (E × E) → ℝ := fun z ↦ P.retardedHamiltonian t (e z).1 (e z).2 (p t)
  let h_lp : WithLp 2 (E × E) → ℝ := fun z ↦ P.retardedPontryagin t (e z).1 (e z).2 u₀ v₀ (p t)
  have hh_cont : ContinuousOn h_lp V := by
    have hmap : ContinuousOn (fun z : WithLp 2 (E × E) ↦ (t, (e z).1, (e z).2, u₀, v₀)) V :=
      continuousOn_const.prodMk ((continuous_fst.comp e.continuous).continuousOn.prodMk
        ((continuous_snd.comp e.continuous).continuousOn.prodMk continuousOn_const))
    have hmaps : MapsTo (fun z : WithLp 2 (E × E) ↦ (t, (e z).1, (e z).2, u₀, v₀)) V
        (P.lipTube xStar γ) := fun z hz ↦
      P.mem_lipTube_iff.mpr ⟨ht, (P.mem_delayedBallProd_iff.mp hz).1,
        (P.mem_delayedBallProd_iff.mp hz).2⟩
    rw [show h_lp = fun z ↦ ⟪p t, P.φ t (e z).1 (e z).2 u₀ v₀⟫_ℝ -
        P.f t (e z).1 (e z).2 u₀ v₀ from funext fun z ↦ P.retardedPontryagin_apply _ _ _ _ _ _]
    exact (continuousOn_const.inner (hreg'.2.2.1.comp hmap hmaps)).sub (hreg'.2.1.comp hmap hmaps)
  have hh_le : ∀ z ∈ V, h_lp z ≤ ℋ_lp z := fun z hz ↦ by
    dsimp only [h_lp, ℋ_lp, RetardedControlProblem.retardedHamiltonian_apply]
    exact le_csSup (hbdd (e z) hz) ⟨(u₀, v₀), mk_mem_prod hu hv, rfl⟩
  obtain ⟨a, ha⟩ := concaveOn_exists_subgradient hV_open hz₀_mem
    (hconc.comp_linearMap (e : WithLp 2 (E × E) →ₗ[ℝ] E × E))
    ⟨V ∩ h_lp ⁻¹' Ioi (h_lp z₀ - 1), Filter.inter_mem (hV_open.mem_nhds hz₀_mem)
      ((hh_cont.continuousAt (hV_open.mem_nhds hz₀_mem)).preimage_mem_nhds
        (Ioi_mem_nhds (by linarith))),
      h_lp z₀ - 1, by rintro _ ⟨z, ⟨hzV, hzh⟩, rfl⟩; exact (le_of_lt hzh).trans (hh_le z hzV)⟩
  have h_eq0 : h_lp z₀ = ℋ_lp z₀ := by
    simpa [h_lp, ℋ_lp, z₀, e.apply_symm_apply, y₀, u₀, v₀] using hmax
  have hinner_lp (x y : E) :
      ⟪a, e.symm (x, y) - z₀⟫_ℝ = ⟪(e a).1, x - xStar t⟫_ℝ + ⟪(e a).2, y - y₀⟫_ℝ := by
    rw [WithLp.prod_inner_apply]
    have h1 : (WithLp.ofLp (e.symm (x, y) - z₀)).1 = x - xStar t := by
      change (e (e.symm (x, y) - z₀)).1 = _; simp [z₀]
    have h2 : (WithLp.ofLp (e.symm (x, y) - z₀)).2 = y - y₀ := by
      change (e (e.symm (x, y) - z₀)).2 = _; simp [z₀]
    rw [h1, h2]; rfl
  have hsub_pt (x y : E) (hx : ‖x - xStar t‖ < γ) (hy : ‖y - y₀‖ < γ) :
      h_lp (e.symm (x, y)) - ℋ_lp z₀ ≤ ⟪(e a).1, x - xStar t⟫_ℝ + ⟪(e a).2, y - y₀⟫_ℝ := by
    have hm : e.symm (x, y) ∈ V := by
      rw [Set.mem_preimage, e.apply_symm_apply, P.mem_delayedBallProd_iff]; exact ⟨hx, hy⟩
    have h1 := hh_le _ hm; have h2 := ha _ hm
    dsimp only [ℋ_lp, z₀] at h1
    change ℋ_lp (e.symm (x, y)) - ℋ_lp z₀ ≤ _ at h2
    simp only [ℋ_lp, z₀, e.apply_symm_apply] at h1 h2 ⊢
    rw [hinner_lp x y] at h2; linarith
  have hd := hreg'.2.2.2.1 t ht (xStar t) y₀ (by simp [hγ]) (by simp [y₀, hγ]) u₀ v₀
  have ha1_eq : (e a).1 =
      gradient (fun z ↦ P.retardedPontryagin t z y₀ u₀ v₀ (p t)) (xStar t) := by
    have hg1 := P.hasGradientAt_retardedPontryagin_x (p := p t) hd.1 hd.2.2.1
    refine hg1.gradient ▸ eq_gradient_of_isLocalMax_sub_inner hg1 ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hγ)] with x hx
    have hs := hsub_pt x y₀ (by simpa [Metric.mem_ball, dist_eq_norm] using hx) (by simp [hγ])
    simp only [sub_self, inner_zero_right, add_zero] at hs ⊢
    dsimp only [h_lp, ℋ_lp, z₀] at hs h_eq0; simp only [e.apply_symm_apply] at hs h_eq0; linarith
  have ha2_eq : (e a).2 =
      gradient (fun z ↦ P.retardedPontryagin t (xStar t) z u₀ v₀ (p t)) y₀ := by
    have hg2 := P.hasGradientAt_retardedPontryagin_y (p := p t) hd.2.1 hd.2.2.2
    refine hg2.gradient ▸ eq_gradient_of_isLocalMax_sub_inner hg2 ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hγ)] with y hy
    have hs := hsub_pt (xStar t) y (by simp [hγ])
      (by simpa [Metric.mem_ball, dist_eq_norm] using hy)
    simp only [sub_self, inner_zero_right, zero_add] at hs ⊢
    dsimp only [h_lp, ℋ_lp, z₀] at hs h_eq0; simp only [e.apply_symm_apply] at hs h_eq0; linarith
  intro x y hxy
  have h2 := ha (e.symm (x, y)) (by simpa [V, e.apply_symm_apply] using hxy)
  change ℋ_lp (e.symm (x, y)) - ℋ_lp z₀ ≤ _ at h2
  simp only [ℋ_lp, z₀, e.apply_symm_apply] at h2
  rw [hinner_lp x y, ha1_eq, ha2_eq] at h2; exact h2

private lemma retarded_delayed_ball {E X : Type*} [NormedAddCommGroup E]
    (P : RetardedControlProblem E X) {xStar x : ℝ → E} {γ : ℝ} (hγ : 0 < γ) (hΔ : 0 ≤ P.Δ)
    (hx_tube : ∀ t ∈ Icc P.t₀ P.t₁, ‖x t - xStar t‖ < γ) :
    ∀ t ∈ Icc P.t₀ P.t₁, ‖P.delayedState x (t - P.Δ) - P.delayedState xStar (t - P.Δ)‖ < γ := by
  intro t ht_m
  by_cases hlt : t - P.Δ ≤ P.t₀
  · rw [P.delayedState_of_le hlt, P.delayedState_of_le hlt, sub_self, norm_zero]; exact hγ
  · have hgt := lt_of_not_ge hlt
    rw [P.delayedState_of_gt hgt, P.delayedState_of_gt hgt]
    exact hx_tube (t - P.Δ) ⟨hgt.le, by linarith [ht_m.2]⟩

private lemma retarded_objective_int {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] {P : RetardedControlProblem E X}
    {xStar x : ℝ → E} {u : ℝ → X} {γ : ℝ} (ht : P.t₀ < P.t₁) (hΔ : 0 < P.Δ)
    (hreg : P.IsLipRegularWith xStar γ) (hadm_x : P.IsAdmissible x u)
    (hx_tube : ∀ t ∈ Icc P.t₀ P.t₁, ‖x t - xStar t‖ < γ) :
    IntervalIntegrable (fun t ↦ P.f t (x t) (P.delayedState x (t - P.Δ))
      (u t) (P.delayedControl u (t - P.Δ))) volume P.t₀ P.t₁ := by
  have hreg' := (P.isLipRegularWith_iff _ _).mp hreg
  have hadm_x' := (P.isAdmissible_iff _ _).mp hadm_x
  have hx_c : ContinuousOn x (Icc P.t₀ P.t₁) := uIcc_of_le ht.le ▸ hadm_x'.1.continuousOn
  have hy_c := P.continuousOn_delayedState_sub hx_c hadm_x'.2.2.2.2.1 hΔ.le
  have hw := (isAlmostPiecewiseContinuousOn_of_pc hadm_x'.2.1).prodMk
    (isAlmostPiecewiseContinuousOn_delayedControl P hadm_x'.2.1 ht hΔ)
  exact (isAlmostPiecewiseContinuousOn_lipTube_comp P hreg'.2.1 hx_c hy_c hw fun t ht_m ↦
    ⟨ht_m, hx_tube t ht_m, retarded_delayed_ball P hreg'.1 hΔ.le hx_tube t ht_m⟩
    ).intervalIntegrable ht.le

private lemma retarded_pontryagin_int {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace X] {P : RetardedControlProblem E X}
    {xStar x p : ℝ → E} {u : ℝ → X} {γ : ℝ} (ht : P.t₀ < P.t₁) (_hΔ : 0 < P.Δ)
    (hreg : P.IsLipRegularWith xStar γ) (hp : TauCeti.IsPiecewiseC1On p P.t₀ P.t₁)
    (hadm_x : P.IsAdmissible x u) (hx_tube : ∀ t ∈ Icc P.t₀ P.t₁, ‖x t - xStar t‖ < γ)
    {y : ℝ → E} {v : ℝ → X} (hy_c : ContinuousOn y (Icc P.t₀ P.t₁))
    (hy_tube : ∀ t ∈ Icc P.t₀ P.t₁, ‖y t - P.delayedState xStar (t - P.Δ)‖ < γ)
    (hv_apc : IsAlmostPiecewiseContinuousOn v P.t₀ P.t₁) :
    IntervalIntegrable (fun t ↦ P.retardedPontryagin t (x t) (y t) (u t) (v t) (p t))
      volume P.t₀ P.t₁ := by
  have hreg' := (P.isLipRegularWith_iff _ _).mp hreg
  have hadm_x' := (P.isAdmissible_iff _ _).mp hadm_x
  have hx_c : ContinuousOn x (Icc P.t₀ P.t₁) := uIcc_of_le ht.le ▸ hadm_x'.1.continuousOn
  have hp_apc := isAlmostPiecewiseContinuousOn_of_pc
    (isPiecewiseContinuousOn_of_continuousOn (uIcc_of_le ht.le ▸ hp.continuousOn))
  have hw_apc := (isAlmostPiecewiseContinuousOn_of_pc hadm_x'.2.1).prodMk hv_apc
  have hf := isAlmostPiecewiseContinuousOn_lipTube_comp P hreg'.2.1 hx_c hy_c hw_apc
    fun t ht_m ↦ ⟨ht_m, hx_tube t ht_m, hy_tube t ht_m⟩
  have hφ := isAlmostPiecewiseContinuousOn_lipTube_comp P hreg'.2.2.1 hx_c hy_c hw_apc
    fun t ht_m ↦ ⟨ht_m, hx_tube t ht_m, hy_tube t ht_m⟩
  obtain ⟨r, hr_pc, hr_eq⟩ := (isAlmostPiecewiseContinuousOn_iff _ _ _).mp
    (((hp_apc.prodMk hφ).comp_continuous continuous_inner).add
      (hf.comp_continuous continuous_neg))
  exact ((isAlmostPiecewiseContinuousOn_iff _ _ _).mpr ⟨r, hr_pc, fun t ht_m ↦ by
    rw [← hr_eq ht_m]; simp [RetardedControlProblem.retardedPontryagin_apply, sub_eq_add_neg]⟩
    ).intervalIntegrable ht.le

private lemma retarded_ibp_diff {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [TopologicalSpace X]
    {P : RetardedControlProblem E X} {xStar x p : ℝ → E} {uStar u : ℝ → X}
    (ht : P.t₀ < P.t₁) (hadm : P.IsAdmissible xStar uStar) (hadm_x : P.IsAdmissible x u)
    (hp : TauCeti.IsPiecewiseC1On p P.t₀ P.t₁) :
    IsAlmostPiecewiseContinuousOn (fun t ↦ ⟪pwDeriv p P.t₁ t, x t - xStar t⟫_ℝ) P.t₀ P.t₁ ∧
    ∫ t in P.t₀..P.t₁, (⟪pwDeriv p P.t₁ t, x t - xStar t⟫_ℝ +
      ⟪p t, P.φ t (x t) (P.delayedState x (t - P.Δ)) (u t) (P.delayedControl u (t - P.Δ)) -
        P.φ t (xStar t) (P.delayedState xStar (t - P.Δ))
          (uStar t) (P.delayedControl uStar (t - P.Δ))⟫_ℝ) =
      ⟪p P.t₁, x P.t₁ - xStar P.t₁⟫_ℝ := by
  have hadm' := (P.isAdmissible_iff _ _).mp hadm
  have hadm_x' := (P.isAdmissible_iff _ _).mp hadm_x
  have hdx_pc1 : TauCeti.IsPiecewiseC1On (fun t ↦ x t - xStar t) P.t₀ P.t₁ :=
    hadm_x'.1.sub hadm'.1
  have hpc1_ip :
      IsAlmostPiecewiseContinuousOn (fun t ↦ ⟪pwDeriv p P.t₁ t, x t - xStar t⟫_ℝ) P.t₀ P.t₁ :=
    ((isAlmostPiecewiseContinuousOn_of_pc (isPiecewiseContinuousOn_pwDeriv hp ht.le)).prodMk
      (isAlmostPiecewiseContinuousOn_of_pc (isPiecewiseContinuousOn_of_continuousOn
        ((uIcc_of_le ht.le ▸ hadm_x'.1.continuousOn).sub
          (uIcc_of_le ht.le ▸ hadm'.1.continuousOn))))).comp_continuous continuous_inner
  have hibp := intervalIntegral_inner_pwDeriv_eq_sub hp hdx_pc1 ht.le
  obtain ⟨Fs, _, hFs⟩ := hadm'.2.2.2.2.2; obtain ⟨Fx, _, hFx⟩ := hadm_x'.2.2.2.2.2
  have hcongr : ∫ t in P.t₀..P.t₁, (⟪pwDeriv p P.t₁ t, x t - xStar t⟫_ℝ +
      ⟪p t, pwDeriv (fun s ↦ x s - xStar s) P.t₁ t⟫_ℝ) =
      ∫ t in P.t₀..P.t₁, (⟪pwDeriv p P.t₁ t, x t - xStar t⟫_ℝ +
        ⟪p t, P.φ t (x t) (P.delayedState x (t - P.Δ)) (u t) (P.delayedControl u (t - P.Δ)) -
          P.φ t (xStar t) (P.delayedState xStar (t - P.Δ))
            (uStar t) (P.delayedControl uStar (t - P.Δ))⟫_ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr
      (((Fs ∪ Fx).finite_toSet.union (Set.toFinite {P.t₀, P.t₁})).measure_zero volume)]
      with t ht_not ht_u
    rw [uIoc_of_le ht.le] at ht_u
    have ht_oo : t ∈ Ioo P.t₀ P.t₁ :=
      ⟨ht_u.1, ht_u.2.lt_of_ne fun h ↦ ht_not (Or.inr (by simp [h]))⟩
    have hd_s := hFs t ⟨ht_oo, fun h ↦ ht_not (Or.inl (Finset.mem_coe.mpr
      (Finset.mem_union_left _ h)))⟩
    have hd_x := hFx t ⟨ht_oo, fun h ↦ ht_not (Or.inl (Finset.mem_coe.mpr
      (Finset.mem_union_right _ h)))⟩
    have hd_diff : HasDerivAt (fun s ↦ x s - xStar s) _ t := hd_x.sub hd_s
    rw [pwDeriv_eq_deriv_of_differentiableAt hd_diff.differentiableAt ht_oo.2.le, hd_diff.deriv]
  rw [hcongr, hadm_x'.2.2.2.2.1, hadm'.2.2.2.2.1, sub_self, inner_zero_right, sub_zero] at hibp
  exact ⟨hpc1_ip, hibp⟩

private lemma retarded_arrow_finish {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : RetardedControlProblem E X} {xStar x p : ℝ → E} {uStar u : ℝ → X}
    (ht : P.t₀ < P.t₁) (hadm : P.IsAdmissible xStar uStar) (hadm_x : P.IsAdmissible x u)
    (hp : TauCeti.IsPiecewiseC1On p P.t₀ P.t₁)
    (hfs_int : IntervalIntegrable (fun t ↦ P.f t (xStar t) (P.delayedState xStar (t - P.Δ))
      (uStar t) (P.delayedControl uStar (t - P.Δ))) volume P.t₀ P.t₁)
    (hfx_int : IntervalIntegrable (fun t ↦ P.f t (x t) (P.delayedState x (t - P.Δ))
      (u t) (P.delayedControl u (t - P.Δ))) volume P.t₀ P.t₁)
    (hHss_int : IntervalIntegrable (fun t ↦ P.retardedPontryagin t (xStar t)
      (P.delayedState xStar (t - P.Δ)) (uStar t) (P.delayedControl uStar (t - P.Δ)) (p t))
      volume P.t₀ P.t₁)
    (hHxx_int : IntervalIntegrable (fun t ↦ P.retardedPontryagin t (x t)
      (P.delayedState x (t - P.Δ)) (u t) (P.delayedControl u (t - P.Δ)) (p t))
      volume P.t₀ P.t₁)
    (htrans : p P.t₁ = -gradient P.S (xStar P.t₁))
    (hS_sub : ⟪gradient P.S (xStar P.t₁), x P.t₁ - xStar P.t₁⟫_ℝ ≤ P.S (x P.t₁) - P.S (xStar P.t₁))
    (hint_le : ∫ t in P.t₀..P.t₁, ⟪pwDeriv p P.t₁ t, x t - xStar t⟫_ℝ ≤
      (∫ t in P.t₀..P.t₁, P.retardedPontryagin t (xStar t) (P.delayedState xStar (t - P.Δ))
        (uStar t) (P.delayedControl uStar (t - P.Δ)) (p t)) -
      (∫ t in P.t₀..P.t₁, P.retardedPontryagin t (x t) (P.delayedState x (t - P.Δ))
        (u t) (P.delayedControl u (t - P.Δ)) (p t))) :
    P.objective xStar uStar ≤ P.objective x u := by
  obtain ⟨hpc1_ip, hibp⟩ := retarded_ibp_diff ht hadm hadm_x hp
  let dφ : ℝ → ℝ := fun t ↦ ⟪p t, P.φ t (x t) (P.delayedState x (t - P.Δ))
    (u t) (P.delayedControl u (t - P.Δ)) - P.φ t (xStar t) (P.delayedState xStar (t - P.Δ))
    (uStar t) (P.delayedControl uStar (t - P.Δ))⟫_ℝ
  have hphi_int : IntervalIntegrable dφ volume P.t₀ P.t₁ := by
    rw [show dφ = fun t ↦ (P.retardedPontryagin t (x t) (P.delayedState x (t - P.Δ))
        (u t) (P.delayedControl u (t - P.Δ)) (p t) + P.f t (x t) (P.delayedState x (t - P.Δ))
        (u t) (P.delayedControl u (t - P.Δ))) - (P.retardedPontryagin t (xStar t)
        (P.delayedState xStar (t - P.Δ)) (uStar t) (P.delayedControl uStar (t - P.Δ)) (p t) +
        P.f t (xStar t) (P.delayedState xStar (t - P.Δ)) (uStar t)
        (P.delayedControl uStar (t - P.Δ))) from by
      ext t; simp only [dφ, RetardedControlProblem.retardedPontryagin_apply, inner_sub_right]; ring]
    exact (hHxx_int.add hfx_int).sub (hHss_int.add hfs_int)
  have h_id : (fun t ↦ P.retardedPontryagin t (xStar t) (P.delayedState xStar (t - P.Δ))
        (uStar t) (P.delayedControl uStar (t - P.Δ)) (p t) -
      P.retardedPontryagin t (x t) (P.delayedState x (t - P.Δ))
        (u t) (P.delayedControl u (t - P.Δ)) (p t)) =
      fun t ↦ (P.f t (x t) (P.delayedState x (t - P.Δ)) (u t) (P.delayedControl u (t - P.Δ)) -
        P.f t (xStar t) (P.delayedState xStar (t - P.Δ))
          (uStar t) (P.delayedControl uStar (t - P.Δ))) - dφ t := by
    ext t; simp only [dφ, RetardedControlProblem.retardedPontryagin_apply, inner_sub_right]; ring
  rw [← intervalIntegral.integral_sub hHss_int hHxx_int, h_id,
    intervalIntegral.integral_sub (hfx_int.sub hfs_int) hphi_int,
    intervalIntegral.integral_sub hfx_int hfs_int] at hint_le
  have hcomb : ∫ t in P.t₀..P.t₁, (⟪pwDeriv p P.t₁ t, x t - xStar t⟫_ℝ + dφ t) ≤
      (∫ t in P.t₀..P.t₁, P.f t (x t) (P.delayedState x (t - P.Δ)) (u t)
        (P.delayedControl u (t - P.Δ))) - (∫ t in P.t₀..P.t₁, P.f t (xStar t)
        (P.delayedState xStar (t - P.Δ)) (uStar t) (P.delayedControl uStar (t - P.Δ))) := by
    rw [intervalIntegral.integral_add (hpc1_ip.intervalIntegrable ht.le) hphi_int]; linarith
  change ∫ t in P.t₀..P.t₁, (⟪pwDeriv p P.t₁ t, x t - xStar t⟫_ℝ + dφ t) = _ at hibp
  rw [hibp, htrans, inner_neg_left] at hcomb
  simp only [RetardedControlProblem.objective_apply]; linarith

/-- **Repaired delayed Arrow sufficient condition (with a.e. joint maximization)**:
adding the missing joint maximization hypothesis `H^Z[t] = ℋ^Z[t]` a.e. on `[t₀, t₁]` (together
with boundedness of `H^Z` on `U × U`) repairs `4-4-Arrow.tex:14-25` and yields both `γ`-tube
optimality and `P.IsStrongLocalMin xStar uStar`. -/
theorem retarded_arrow_sufficient_of_joint_max {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : RetardedControlProblem E X} {xStar p : ℝ → E} {uStar : ℝ → X} {γ : ℝ}
    (ht : P.t₀ < P.t₁) (hΔ : 0 < P.Δ)
    (hadm : P.IsAdmissible xStar uStar) (hreg : P.IsLipRegularWith xStar γ)
    (hp : TauCeti.IsPiecewiseC1On p P.t₀ P.t₁)
    (hbdd : ∀ t ∈ Icc P.t₀ P.t₁, ∀ xy ∈ P.delayedBallProd xStar γ t, BddAbove
      ((fun uv : X × X ↦ P.retardedPontryagin t xy.1 xy.2 uv.1 uv.2 (p t)) '' (P.U ×ˢ P.U)))
    (hadj : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
      pwDeriv p P.t₁ t = P.retardedAdjointRHS xStar uStar p t)
    (htrans : p P.t₁ = -gradient P.S (xStar P.t₁))
    (hmax : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
      P.retardedPontryagin t (xStar t) (P.delayedState xStar (t - P.Δ))
          (uStar t) (P.delayedControl uStar (t - P.Δ)) (p t) =
        P.retardedHamiltonian t (xStar t) (P.delayedState xStar (t - P.Δ)) (p t))
    (hconc : ∀ t ∈ Icc P.t₀ P.t₁, ConcaveOn ℝ (P.delayedBallProd xStar γ t)
      (fun xy ↦ P.retardedHamiltonian t xy.1 xy.2 (p t)))
    (hconvS : ConvexOn ℝ (Metric.ball (xStar P.t₁) γ) P.S) :
    (∀ x u, P.IsAdmissible x u → (∀ t ∈ Icc P.t₀ P.t₁, ‖x t - xStar t‖ < γ) →
      P.objective xStar uStar ≤ P.objective x u) ∧ P.IsStrongLocalMin xStar uStar := by
  have hreg' := (P.isLipRegularWith_iff _ _).mp hreg
  have hadm' := (P.isAdmissible_iff _ _).mp hadm; have hγ := hreg'.1
  have hxs_c : ContinuousOn xStar (Icc P.t₀ P.t₁) := uIcc_of_le ht.le ▸ hadm'.1.continuousOn
  have hys_c := P.continuousOn_delayedState_sub hxs_c hadm'.2.2.2.2.1 hΔ.le
  have hp_apc := isAlmostPiecewiseContinuousOn_of_pc
    (isPiecewiseContinuousOn_of_continuousOn (uIcc_of_le ht.le ▸ hp.continuousOn))
  have hvS_apc := isAlmostPiecewiseContinuousOn_delayedControl P hadm'.2.1 ht hΔ
  have hwS_apc := (isAlmostPiecewiseContinuousOn_of_pc hadm'.2.1).prodMk hvS_apc
  let g₁ : ℝ → E := fun t ↦ gradient (fun z ↦ P.retardedPontryagin t z
    (P.delayedState xStar (t - P.Δ)) (uStar t) (P.delayedControl uStar (t - P.Δ)) (p t)) (xStar t)
  let g₂ : ℝ → E := fun t ↦ gradient (fun z ↦ P.retardedPontryagin t (xStar t) z
    (uStar t) (P.delayedControl uStar (t - P.Δ)) (p t)) (P.delayedState xStar (t - P.Δ))
  have hg_apc (F : ℝ × E × E × X × X → (E →L[ℝ] E)) (hF : ContinuousOn F (P.lipTube xStar γ))
      (G : ℝ × E × E × X × X → (E →L[ℝ] ℝ)) (hG : ContinuousOn G (P.lipTube xStar γ))
      (h : ℝ → E) (heq : EqOn (fun t ↦ ContinuousLinearMap.adjoint (F (t, xStar t,
        P.delayedState xStar (t - P.Δ), uStar t, P.delayedControl uStar (t - P.Δ))) (p t) -
        (InnerProductSpace.toDual ℝ E).symm (G (t, xStar t, P.delayedState xStar (t - P.Δ),
          uStar t, P.delayedControl uStar (t - P.Δ)))) h (Icc P.t₀ P.t₁)) :
      IsAlmostPiecewiseContinuousOn h P.t₀ P.t₁ := by
    let φA := (isAlmostPiecewiseContinuousOn_lipTube_comp P hF hxs_c hys_c hwS_apc
      fun _ ht_m ↦ ⟨ht_m, by simp [hγ], by simp [hγ]⟩).comp_continuous
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E) (F := E)).continuous
    let fA := (isAlmostPiecewiseContinuousOn_lipTube_comp P hG hxs_c hys_c hwS_apc
      fun _ ht_m ↦ ⟨ht_m, by simp [hγ], by simp [hγ]⟩).comp_continuous
      (InnerProductSpace.toDual ℝ E).symm.continuous
    obtain ⟨gRep, hgRep, heq_g⟩ := (isAlmostPiecewiseContinuousOn_iff _ _ _).mp
      ((φA.clm_apply hp_apc).add (fA.comp_continuous continuous_neg))
    exact (isAlmostPiecewiseContinuousOn_iff _ _ _).mpr ⟨gRep, hgRep, fun t ht_m ↦ by
      rw [← heq (Ico_subset_Icc_self ht_m)]; dsimp only; rw [sub_eq_add_neg]; exact heq_g ht_m⟩
  have hg₁_apc : IsAlmostPiecewiseContinuousOn g₁ P.t₀ P.t₁ :=
    hg_apc _ hreg'.2.2.2.2.2.2.1 _ hreg'.2.2.2.2.1 g₁ fun t ht_m ↦ by
      have hd := hreg'.2.2.2.1 t ht_m (xStar t) (P.delayedState xStar (t - P.Δ))
        (by simp [hγ]) (by simp [hγ]) (uStar t) (P.delayedControl uStar (t - P.Δ))
      exact (P.hasGradientAt_retardedPontryagin_x hd.1 hd.2.2.1).gradient.symm
  have hg₂_apc : IsAlmostPiecewiseContinuousOn g₂ P.t₀ P.t₁ :=
    hg_apc _ hreg'.2.2.2.2.2.2.2.1 _ hreg'.2.2.2.2.2.1 g₂ fun t ht_m ↦ by
      have hd := hreg'.2.2.2.1 t ht_m (xStar t) (P.delayedState xStar (t - P.Δ))
        (by simp [hγ]) (by simp [hγ]) (uStar t) (P.delayedControl uStar (t - P.Δ))
      exact (P.hasGradientAt_retardedPontryagin_y hd.2.1 hd.2.2.2).gradient.symm
  have hfs_int := retarded_objective_int ht hΔ hreg hadm fun _ _ ↦ by simp [hγ]
  have hHss_int := retarded_pontryagin_int ht hΔ hreg hp hadm (fun _ _ ↦ by simp [hγ]) hys_c
    (fun _ _ ↦ by simp [hγ]) hvS_apc
  have htube_opt (x : ℝ → E) (u : ℝ → X) (hadm_x : P.IsAdmissible x u)
      (hx_tube : ∀ t ∈ Icc P.t₀ P.t₁, ‖x t - xStar t‖ < γ) :
      P.objective xStar uStar ≤ P.objective x u := by
    have hadm_x' := (P.isAdmissible_iff _ _).mp hadm_x
    have hx_c : ContinuousOn x (Icc P.t₀ P.t₁) := uIcc_of_le ht.le ▸ hadm_x'.1.continuousOn
    have hy_c := P.continuousOn_delayedState_sub hx_c hadm_x'.2.2.2.2.1 hΔ.le
    have hy_tube := retarded_delayed_ball P hγ hΔ.le hx_tube
    have hfx_int := retarded_objective_int ht hΔ hreg hadm_x hx_tube
    have hHxx_int := retarded_pontryagin_int ht hΔ hreg hp hadm_x hx_tube hy_c hy_tube
      (isAlmostPiecewiseContinuousOn_delayedControl P hadm_x'.2.1 ht hΔ)
    let dx : ℝ → E := fun t ↦ x t - xStar t
    let dy : ℝ → E := fun t ↦ P.delayedState x (t - P.Δ) - P.delayedState xStar (t - P.Δ)
    have hterm1_int : IntervalIntegrable (fun t ↦ ⟪-g₁ t, dx t⟫_ℝ) volume P.t₀ P.t₁ :=
      (((hg₁_apc.comp_continuous continuous_neg).prodMk (isAlmostPiecewiseContinuousOn_of_pc
        (isPiecewiseContinuousOn_of_continuousOn (hx_c.sub hxs_c)))).comp_continuous
        continuous_inner).intervalIntegrable ht.le
    have hterm2_int : IntervalIntegrable (fun t ↦ ⟪-g₂ t, dy t⟫_ℝ) volume P.t₀ P.t₁ :=
      (((hg₂_apc.comp_continuous continuous_neg).prodMk (isAlmostPiecewiseContinuousOn_of_pc
        (isPiecewiseContinuousOn_of_continuousOn (hy_c.sub hys_c)))).comp_continuous
        continuous_inner).intervalIntegrable ht.le
    have hdy_ind : EqOn (fun t ↦ ⟪-g₂ t, dy t⟫_ℝ)
        ((Icc (P.t₀ + P.Δ) P.t₁).indicator (fun s ↦ ⟪-g₂ s, dx (s - P.Δ)⟫_ℝ)) (Icc P.t₀ P.t₁) := by
      intro t ht_m
      by_cases hlt : t - P.Δ ≤ P.t₀
      · simp only [dy, P.delayedState_of_le hlt, sub_self, inner_zero_right]
        by_cases hm : t ∈ Icc (P.t₀ + P.Δ) P.t₁
        · rw [indicator_of_mem hm]
          have heq0 : t - P.Δ = P.t₀ := by linarith [hm.1]
          simp [dx, heq0, hadm_x'.2.2.2.2.1, hadm'.2.2.2.2.1]
        · rw [indicator_of_notMem hm]
      · have hgt := lt_of_not_ge hlt
        rw [indicator_of_mem (⟨by linarith, ht_m.2⟩ : t ∈ Icc (P.t₀ + P.Δ) P.t₁)]
        dsimp only [dy, dx]; rw [P.delayedState_of_gt hgt, P.delayedState_of_gt hgt]
    have hshift : ∫ t in P.t₀..P.t₁, ⟪-g₂ t, dy t⟫_ℝ = ∫ t in P.t₀..P.t₁,
        (Icc P.t₀ (P.t₁ - P.Δ)).indicator (fun s ↦ ⟪-g₂ (s + P.Δ), dx s⟫_ℝ) t := by
      rw [intervalIntegral.integral_congr fun t ht_u ↦ hdy_ind (uIcc_of_le ht.le ▸ ht_u)]
      exact intervalIntegral_indicator_shift_inner ht.le
        (fun _ hm ↦ ⟨by linarith [hm.1], hm.2⟩) (fun _ hm ↦ ⟨hm.1, by linarith [hm.2]⟩)
        (fun s ↦ -g₂ s) dx
    have hae_adj :
        (fun t ↦ (Icc P.t₀ (P.t₁ - P.Δ)).indicator (fun s ↦ ⟪-g₂ (s + P.Δ), dx s⟫_ℝ) t) =ᵐ[
          volume.restrict (Ioc P.t₀ P.t₁)]
        fun t ↦ ⟪pwDeriv p P.t₁ t, dx t⟫_ℝ - ⟪-g₁ t, dx t⟫_ℝ := by
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Icc, hadj] with t _ hadj_t
      rw [hadj_t, RetardedControlProblem.retardedAdjointRHS_apply]
      by_cases hmem : t ∈ Icc P.t₀ (P.t₁ - P.Δ)
      · have hg₂_sh : g₂ (t + P.Δ) = gradient (fun y ↦ P.retardedPontryagin (t + P.Δ)
            (xStar (t + P.Δ)) y (uStar (t + P.Δ)) (uStar t) (p (t + P.Δ))) (xStar t) := by
          simp only [g₂, add_sub_cancel_right, P.delayedState_eq_of_ge hadm'.2.2.2.2.1 hmem.1,
            P.delayedControl_of_ge hmem.1]
        rw [indicator_of_mem hmem, indicator_of_mem hmem, ← hg₂_sh]
        simp only [inner_sub_left, inner_neg_left]; ring
      · rw [indicator_of_notMem hmem, indicator_of_notMem hmem, sub_zero, inner_neg_left]; ring
    have hshift_int : IntervalIntegrable (fun t ↦ (Icc P.t₀ (P.t₁ - P.Δ)).indicator
        (fun s ↦ ⟪-g₂ (s + P.Δ), dx s⟫_ℝ) t) volume P.t₀ P.t₁ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mp
        (((retarded_ibp_diff ht hadm hadm_x hp).1.intervalIntegrable ht.le).sub hterm1_int)
        ).congr_fun_ae hae_adj.symm
    have hpw_int : ∫ t in P.t₀..P.t₁, ⟪pwDeriv p P.t₁ t, dx t⟫_ℝ =
        ∫ t in P.t₀..P.t₁, (⟪-g₁ t, dx t⟫_ℝ + ⟪-g₂ t, dy t⟫_ℝ) := by
      rw [intervalIntegral.integral_add hterm1_int hterm2_int, hshift,
        ← intervalIntegral.integral_add hterm1_int hshift_int]
      refine intervalIntegral.integral_congr_ae ?_
      rw [← ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht.le]
      filter_upwards [hae_adj] with t ht_eq; linarith
    have hae_le : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)), ⟪-g₁ t, dx t⟫_ℝ + ⟪-g₂ t, dy t⟫_ℝ ≤
        P.retardedPontryagin t (xStar t) (P.delayedState xStar (t - P.Δ))
          (uStar t) (P.delayedControl uStar (t - P.Δ)) (p t) -
        P.retardedPontryagin t (x t) (P.delayedState x (t - P.Δ))
          (u t) (P.delayedControl u (t - P.Δ)) (p t) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hmax] with t ht_m hmax_t
      have hxy_mem : (x t, P.delayedState x (t - P.Δ)) ∈ P.delayedBallProd xStar γ t :=
        P.mem_delayedBallProd_iff.mpr ⟨hx_tube t ht_m, hy_tube t ht_m⟩
      have hsub := retarded_arrow_joint_subgradient ht_m hreg (hadm'.2.2.1 ht_m)
        (P.delayedControl_mem_U hadm'.2.2.1 hadm'.2.2.2.1 hΔ.le ht_m) (hbdd t ht_m)
        hmax_t (hconc t ht_m) (x t) (P.delayedState x (t - P.Δ)) hxy_mem
      have hle_xt : P.retardedPontryagin t (x t) (P.delayedState x (t - P.Δ))
          (u t) (P.delayedControl u (t - P.Δ)) (p t) ≤
          P.retardedHamiltonian t (x t) (P.delayedState x (t - P.Δ)) (p t) := by
        rw [RetardedControlProblem.retardedHamiltonian_apply]
        exact le_csSup (hbdd t ht_m _ hxy_mem) ⟨(u t, P.delayedControl u (t - P.Δ)),
          mk_mem_prod (hadm_x'.2.2.1 ht_m)
            (P.delayedControl_mem_U hadm_x'.2.2.1 hadm_x'.2.2.2.1 hΔ.le ht_m), rfl⟩
      rw [inner_neg_left, inner_neg_left]; dsimp only [g₁, g₂, dx, dy] at *; linarith
    have hint_le := intervalIntegral.integral_mono_ae_restrict ht.le
      (hterm1_int.add hterm2_int) (hHss_int.sub hHxx_int) hae_le
    rw [← hpw_int, intervalIntegral.integral_sub hHss_int hHxx_int] at hint_le
    have hS_sub := convexOn_subgradient_of_hasGradientAt Metric.isOpen_ball
      (Metric.mem_ball_self hγ) hconvS hreg'.2.2.2.2.2.2.2.2.hasGradientAt (x P.t₁)
      (by rw [Metric.mem_ball, dist_eq_norm]; exact hx_tube P.t₁ (right_mem_Icc.mpr ht.le))
    exact retarded_arrow_finish ht hadm hadm_x hp hfs_int hfx_int hHss_int hHxx_int htrans
      hS_sub hint_le
  exact ⟨htube_opt, (P.isStrongLocalMin_iff _ _).mpr ⟨hadm, γ, hγ, htube_opt⟩⟩

private lemma retarded_shift_indicator_int {a b Δ : ℝ} (_hab : a ≤ b) (hΔ : 0 < Δ)
    {B B_raw : ℝ → ℝ} (hB_int : IntervalIntegrable B volume a b)
    (hB_ind : EqOn B ((Icc (a + Δ) b).indicator B_raw) (Icc a b)) :
    IntervalIntegrable ((Icc a (b - Δ)).indicator (fun s ↦ B_raw (s + Δ))) volume a b := by
  rcases lt_or_ge b (a + Δ) with hshort | hlong
  · simp [Icc_eq_empty (by linarith : ¬ a ≤ b - Δ)]
  · have hB_raw_int : IntervalIntegrable B_raw volume (a + Δ) b := by
      refine (hB_int.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (.inl ⟨by linarith [hΔ.le], hlong⟩))
        right_mem_uIcc)).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [uIoc_of_le hlong] at hs
      have hEq := hB_ind ⟨by linarith [hs.1, hΔ.le], hs.2⟩
      rw [indicator_of_mem (⟨hs.1.le, hs.2⟩ : s ∈ Icc (a + Δ) b)] at hEq; exact hEq
    have hB_add := hB_raw_int.comp_add_right Δ; simp only [add_sub_cancel_right] at hB_add
    have h_ind_Ioc : IntervalIntegrable ((Ioc a (b - Δ)).indicator
        (fun s ↦ B_raw (s + Δ))) volume a b :=
      ((integrable_indicator_iff measurableSet_Ioc).mpr
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp
          hB_add)).intervalIntegrable
    refine h_ind_Ioc.congr_ae ?_
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton a))] with s hs
    by_cases hs_m : s ∈ Icc a (b - Δ)
    · rw [indicator_of_mem hs_m,
        indicator_of_mem (⟨hs_m.1.lt_of_ne' hs, hs_m.2⟩ : s ∈ Ioc a (b - Δ))]
    · rw [indicator_of_notMem hs_m, indicator_of_notMem fun h ↦ hs_m (Ioc_subset_Icc_self h)]

/-- **Coupled Arrow sufficiency on open domains** for separable retarded systems
(`f = f₁ + f₂`, `φ = φ₁ + φ₂`). -/
theorem retarded_arrow_sufficient_coupled_on {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : RetardedControlProblem E X} {xStar p : ℝ → E} {uStar : ℝ → X} {γ : ℝ} {V : ℝ → Set E}
    (ht : P.t₀ < P.t₁) (hΔ : 0 < P.Δ)
    (hsep_f : ∃ f₁ f₂ : ℝ → E → X → ℝ, ∀ t x y u v, P.f t x y u v = f₁ t x u + f₂ t y v)
    (hsep_φ : ∃ φ₁ φ₂ : ℝ → E → X → E, ∀ t x y u v, P.φ t x y u v = φ₁ t x u + φ₂ t y v)
    (hadm : P.IsAdmissible xStar uStar) (hreg : P.IsLipRegularWith xStar γ)
    (hp : TauCeti.IsPiecewiseC1On p P.t₀ P.t₁)
    (hV_open : ∀ t ∈ Icc P.t₀ P.t₁, IsOpen (V t)) (hV_mem : ∀ t ∈ Icc P.t₀ P.t₁, xStar t ∈ V t)
    (hbdd : ∀ t ∈ Icc P.t₀ P.t₁, ∀ x ∈ V t,
      BddAbove ((fun u ↦ P.shiftedCoupledPontryagin xStar uStar p t x u) '' P.U))
    (hadj : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
      pwDeriv p P.t₁ t = P.retardedAdjointRHS xStar uStar p t)
    (htrans : p P.t₁ = -gradient P.S (xStar P.t₁))
    (hmax : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)), P.IsRetardedPMPMaximum xStar uStar p t)
    (hconc : ∀ t ∈ Icc P.t₀ P.t₁,
      ConcaveOn ℝ (V t) (fun x ↦ P.shiftedCoupledHamiltonian xStar uStar p t x))
    (hconvS : ConvexOn ℝ (V P.t₁) P.S) :
    ∀ x u, P.IsAdmissible x u → (∀ t ∈ Icc P.t₀ P.t₁, x t ∈ V t ∧ ‖x t - xStar t‖ < γ) →
      P.objective xStar uStar ≤ P.objective x u := by
  obtain ⟨f₁, f₂, hf_sep⟩ := hsep_f; obtain ⟨φ₁, φ₂, hφ_sep⟩ := hsep_φ
  have hreg' := (P.isLipRegularWith_iff _ _).mp hreg
  have hadm' := (P.isAdmissible_iff _ _).mp hadm; have hγ := hreg'.1
  have hxs_c : ContinuousOn xStar (Icc P.t₀ P.t₁) := uIcc_of_le ht.le ▸ hadm'.1.continuousOn
  have hys_c := P.continuousOn_delayedState_sub hxs_c hadm'.2.2.2.2.1 hΔ.le
  have hfs_int := retarded_objective_int ht hΔ hreg hadm fun _ _ ↦ by simp [hγ]
  intro x u hadm_x hx_in
  have hadm_x' := (P.isAdmissible_iff _ _).mp hadm_x
  have hx_tube : ∀ t ∈ Icc P.t₀ P.t₁, ‖x t - xStar t‖ < γ := fun t ht_m ↦ (hx_in t ht_m).2
  have hx_c : ContinuousOn x (Icc P.t₀ P.t₁) := uIcc_of_le ht.le ▸ hadm_x'.1.continuousOn
  have hy_c := P.continuousOn_delayedState_sub hx_c hadm_x'.2.2.2.2.1 hΔ.le
  have hy_tube := retarded_delayed_ball P hγ hΔ.le hx_tube
  have hfx_int := retarded_objective_int ht hΔ hreg hadm_x hx_tube
  let yS := fun t ↦ P.delayedState xStar (t - P.Δ)
  let vS := fun t ↦ P.delayedControl uStar (t - P.Δ)
  let yC := fun t ↦ P.delayedState x (t - P.Δ)
  let vC := fun t ↦ P.delayedControl u (t - P.Δ)
  let A : ℝ → ℝ := fun t ↦ P.retardedPontryagin t (xStar t) (yS t) (uStar t) (vS t) (p t) -
    P.retardedPontryagin t (x t) (yS t) (u t) (vS t) (p t)
  let B : ℝ → ℝ := fun t ↦ P.retardedPontryagin t (xStar t) (yS t) (uStar t) (vS t) (p t) -
    P.retardedPontryagin t (xStar t) (yC t) (uStar t) (vC t) (p t)
  let B_raw : ℝ → ℝ := fun s ↦
    P.retardedPontryagin s (xStar s) (xStar (s - P.Δ)) (uStar s) (uStar (s - P.Δ)) (p s) -
      P.retardedPontryagin s (xStar s) (x (s - P.Δ)) (uStar s) (u (s - P.Δ)) (p s)
  have hvS := isAlmostPiecewiseContinuousOn_delayedControl P hadm'.2.1 ht hΔ
  have hvC := isAlmostPiecewiseContinuousOn_delayedControl P hadm_x'.2.1 ht hΔ
  have hHss := retarded_pontryagin_int ht hΔ hreg hp hadm (fun _ _ ↦ by simp [hγ]) hys_c
    (fun _ _ ↦ by simp [hγ]) hvS
  have hHxs := retarded_pontryagin_int ht hΔ hreg hp hadm_x hx_tube hys_c
    (fun _ _ ↦ by simp [hγ]) hvS
  have hHsx := retarded_pontryagin_int ht hΔ hreg hp hadm (fun _ _ ↦ by simp [hγ]) hy_c hy_tube hvC
  have hHxx := retarded_pontryagin_int ht hΔ hreg hp hadm_x hx_tube hy_c hy_tube hvC
  have hA_int := hHss.sub hHxs; have hB_int := hHss.sub hHsx
  have hB_ind : EqOn B ((Icc (P.t₀ + P.Δ) P.t₁).indicator B_raw) (Icc P.t₀ P.t₁) := by
    intro t ht_m
    by_cases hlt : t - P.Δ < P.t₀
    · rw [indicator_of_notMem (fun hm ↦ by linarith [hm.1])]
      simp only [B, yS, yC, vS, vC, P.delayedState_of_le hlt.le, P.delayedControl_of_lt hlt,
        sub_self]
    · have hge : P.t₀ ≤ t - P.Δ := le_of_not_gt hlt
      rw [indicator_of_mem (⟨by linarith, ht_m.2⟩ : t ∈ Icc (P.t₀ + P.Δ) P.t₁)]
      simp only [B, B_raw, yS, yC, vS, vC, P.delayedState_eq_of_ge hadm'.2.2.2.2.1 hge,
        P.delayedState_eq_of_ge hadm_x'.2.2.2.2.1 hge, P.delayedControl_of_ge hge]
  have hB_sh := retarded_shift_indicator_int ht.le hΔ hB_int hB_ind
  have hshift_eq : (∫ t in P.t₀..P.t₁, P.retardedPontryagin t (xStar t) (yS t) (uStar t)
        (vS t) (p t)) -
      (∫ t in P.t₀..P.t₁, P.retardedPontryagin t (x t) (yC t) (u t) (vC t) (p t)) =
      ∫ t in P.t₀..P.t₁, (P.shiftedCoupledPontryagin xStar uStar p t (xStar t) (uStar t) -
        P.shiftedCoupledPontryagin xStar uStar p t (x t) (u t)) := by
    have hsep : (fun t ↦ P.retardedPontryagin t (xStar t) (yS t) (uStar t) (vS t) (p t) -
        P.retardedPontryagin t (x t) (yC t) (u t) (vC t) (p t)) = fun t ↦ A t + B t := by
      ext t; dsimp only [A, B]
      simp only [RetardedControlProblem.retardedPontryagin_apply, hf_sep, hφ_sep, inner_add_right]
      ring
    have h2 : ∫ t in P.t₀..P.t₁, B t = ∫ t in P.t₀..P.t₁,
        (Icc P.t₀ (P.t₁ - P.Δ)).indicator (fun s ↦ B_raw (s + P.Δ)) t := by
      rw [intervalIntegral.integral_congr fun t ht_u ↦ hB_ind (uIcc_of_le ht.le ▸ ht_u)]
      exact intervalIntegral_indicator_shift_eq ht.le
        (fun _ hm ↦ ⟨by linarith [hm.1], hm.2⟩) (fun _ hm ↦ ⟨hm.1, by linarith [hm.2]⟩) B_raw
    rw [← intervalIntegral.integral_sub hHss hHxx, hsep,
      intervalIntegral.integral_add hA_int hB_int, h2, ← intervalIntegral.integral_add hA_int hB_sh]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    by_cases hm : t ∈ Icc P.t₀ (P.t₁ - P.Δ)
    · simp only [B_raw, RetardedControlProblem.shiftedCoupledPontryagin_apply,
        indicator_of_mem hm, add_sub_cancel_right]; ring
    · simp only [RetardedControlProblem.shiftedCoupledPontryagin_apply,
        indicator_of_notMem hm, add_zero]
  have hHc_int : IntervalIntegrable
      (fun t ↦ P.shiftedCoupledPontryagin xStar uStar p t (xStar t) (uStar t) -
        P.shiftedCoupledPontryagin xStar uStar p t (x t) (u t)) volume P.t₀ P.t₁ := by
    refine (hA_int.add hB_sh).congr fun t _ ↦ ?_
    by_cases hm : t ∈ Icc P.t₀ (P.t₁ - P.Δ)
    · simp [B_raw, RetardedControlProblem.shiftedCoupledPontryagin_apply, hm]; ring
    · simp [RetardedControlProblem.shiftedCoupledPontryagin_apply, hm]
  have hae_sub : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)), ⟪pwDeriv p P.t₁ t, x t - xStar t⟫_ℝ ≤
      P.shiftedCoupledPontryagin xStar uStar p t (xStar t) (uStar t) -
        P.shiftedCoupledPontryagin xStar uStar p t (x t) (u t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hadj, hmax] with t ht_m hadj_t hmax_t
    have hd_x := hreg'.2.2.2.1 t ht_m (xStar t) (yS t) (by simp [hγ]) (by simp [yS, hγ])
      (uStar t) (vS t)
    have hg_x := P.hasGradientAt_retardedPontryagin_x (p := p t) hd_x.1 hd_x.2.2.1
    have hgrad_c : HasGradientAt (fun z ↦ P.shiftedCoupledPontryagin xStar uStar p t z (uStar t))
        (-P.retardedAdjointRHS xStar uStar p t) (xStar t) := by
      by_cases hm : t ∈ Icc P.t₀ (P.t₁ - P.Δ)
      · have hd_y := hreg'.2.2.2.1 (t + P.Δ) ⟨by linarith [hm.1], by linarith [hm.2]⟩
          (xStar (t + P.Δ)) (xStar t) (by simp [hγ])
          (by rw [add_sub_cancel_right, P.delayedState_eq_of_ge hadm'.2.2.2.2.1 hm.1]; simp [hγ])
          (uStar (t + P.Δ)) (uStar t)
        have hg_y := P.hasGradientAt_retardedPontryagin_y (p := p (t + P.Δ)) hd_y.2.1 hd_y.2.2.2
        have heq_fn : (fun z ↦ P.shiftedCoupledPontryagin xStar uStar p t z (uStar t)) =
            fun z ↦ P.retardedPontryagin t z (yS t) (uStar t) (vS t) (p t) +
              P.retardedPontryagin (t + P.Δ) (xStar (t + P.Δ)) z (uStar (t + P.Δ)) (uStar t)
                (p (t + P.Δ)) := by
          ext z; simp [RetardedControlProblem.shiftedCoupledPontryagin_apply, hm, yS, vS]
        have hgrad_sum :
            ((fderiv ℝ (fun z ↦ P.φ t z (yS t) (uStar t) (vS t)) (xStar t)).adjoint (p t) -
              (InnerProductSpace.toDual ℝ E).symm
                (fderiv ℝ (fun z ↦ P.f t z (yS t) (uStar t) (vS t)) (xStar t))) +
            ((fderiv ℝ (fun y ↦ P.φ (t + P.Δ) (xStar (t + P.Δ)) y (uStar (t + P.Δ)) (uStar t))
                (xStar t)).adjoint (p (t + P.Δ)) -
              (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y ↦ P.f (t + P.Δ)
                (xStar (t + P.Δ)) y (uStar (t + P.Δ)) (uStar t)) (xStar t))) =
            -P.retardedAdjointRHS xStar uStar p t := by
          rw [← hg_x.gradient, ← hg_y.gradient, RetardedControlProblem.retardedAdjointRHS_apply,
            indicator_of_mem hm]; dsimp only [yS, vS]; abel
        rw [heq_fn, ← hgrad_sum, hasGradientAt_iff_hasFDerivAt, map_add]
        exact (hasGradientAt_iff_hasFDerivAt.mp hg_x).add (hasGradientAt_iff_hasFDerivAt.mp hg_y)
      · have heq_fn : (fun z ↦ P.shiftedCoupledPontryagin xStar uStar p t z (uStar t)) =
            fun z ↦ P.retardedPontryagin t z (yS t) (uStar t) (vS t) (p t) := by
          ext z; simp [RetardedControlProblem.shiftedCoupledPontryagin_apply, hm, yS, vS]
        have hgrad_only :
            ((fderiv ℝ (fun z ↦ P.φ t z (yS t) (uStar t) (vS t)) (xStar t)).adjoint (p t) -
              (InnerProductSpace.toDual ℝ E).symm
                (fderiv ℝ (fun z ↦ P.f t z (yS t) (uStar t) (vS t)) (xStar t))) =
            -P.retardedAdjointRHS xStar uStar p t := by
          rw [← hg_x.gradient, RetardedControlProblem.retardedAdjointRHS_apply,
            indicator_of_notMem hm, sub_zero, neg_neg]
        rw [heq_fn, ← hgrad_only]; exact hg_x
    have hu_star : uStar t ∈ P.U := hadm'.2.2.1 ht_m
    have hmax_c := P.isRetardedPMPMaximum_iff_shiftedCoupled.mp hmax_t
    have heq_sup : P.shiftedCoupledPontryagin xStar uStar p t (xStar t) (uStar t) =
        P.shiftedCoupledHamiltonian xStar uStar p t (xStar t) := by
      rw [RetardedControlProblem.shiftedCoupledHamiltonian_apply]
      exact (csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, mem_image_of_mem _ hu_star⟩
        (by rintro _ ⟨w, hw, rfl⟩; exact hmax_c w hw)
        fun w hw ↦ ⟨_, mem_image_of_mem _ hu_star, hw⟩).symm
    have harrow := arrow_subgradient_of_concaveOn (hV_open t ht_m) (hV_mem t ht_m)
      (hconc t ht_m) hgrad_c (fun z hz ↦ by
        rw [RetardedControlProblem.shiftedCoupledHamiltonian_apply]
        exact le_csSup (hbdd t ht_m z hz) ⟨uStar t, hu_star, rfl⟩) heq_sup
    have hle_xt : P.shiftedCoupledPontryagin xStar uStar p t (x t) (u t) ≤
        P.shiftedCoupledHamiltonian xStar uStar p t (x t) := by
      rw [RetardedControlProblem.shiftedCoupledHamiltonian_apply]
      exact le_csSup (hbdd t ht_m (x t) (hx_in t ht_m).1) ⟨u t, hadm_x'.2.2.1 ht_m, rfl⟩
    have hineq := harrow (x t) (hx_in t ht_m).1
    rw [inner_neg_left] at hineq; rw [hadj_t]; linarith
  have hint_c := intervalIntegral.integral_mono_ae_restrict ht.le
    ((retarded_ibp_diff ht hadm hadm_x hp).1.intervalIntegrable ht.le) hHc_int hae_sub
  rw [← hshift_eq] at hint_c
  have hS_sub := convexOn_subgradient_of_hasGradientAt (hV_open P.t₁ (right_mem_Icc.mpr ht.le))
    (hV_mem P.t₁ (right_mem_Icc.mpr ht.le)) hconvS hreg'.2.2.2.2.2.2.2.2.hasGradientAt (x P.t₁)
    (hx_in P.t₁ (right_mem_Icc.mpr ht.le)).1
  exact retarded_arrow_finish ht hadm hadm_x hp hfs_int hfx_int hHss hHxx htrans hS_sub hint_c

/-- **Coupled Arrow sufficient optimality theorem for separable retarded systems**. -/
theorem retarded_arrow_sufficient_coupled {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : RetardedControlProblem E X} {xStar p : ℝ → E} {uStar : ℝ → X} {γ : ℝ}
    (ht : P.t₀ < P.t₁) (hΔ : 0 < P.Δ)
    (hsep_f : ∃ f₁ f₂ : ℝ → E → X → ℝ, ∀ t x y u v, P.f t x y u v = f₁ t x u + f₂ t y v)
    (hsep_φ : ∃ φ₁ φ₂ : ℝ → E → X → E, ∀ t x y u v, P.φ t x y u v = φ₁ t x u + φ₂ t y v)
    (hadm : P.IsAdmissible xStar uStar) (hreg : P.IsLipRegularWith xStar γ)
    (hp : TauCeti.IsPiecewiseC1On p P.t₀ P.t₁)
    (hbdd : ∀ t ∈ Icc P.t₀ P.t₁, ∀ x ∈ Metric.ball (xStar t) γ,
      BddAbove ((fun u ↦ P.shiftedCoupledPontryagin xStar uStar p t x u) '' P.U))
    (hadj : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
      pwDeriv p P.t₁ t = P.retardedAdjointRHS xStar uStar p t)
    (htrans : p P.t₁ = -gradient P.S (xStar P.t₁))
    (hmax : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)), P.IsRetardedPMPMaximum xStar uStar p t)
    (hconc : ∀ t ∈ Icc P.t₀ P.t₁, ConcaveOn ℝ (Metric.ball (xStar t) γ)
      (fun x ↦ P.shiftedCoupledHamiltonian xStar uStar p t x))
    (hconvS : ConvexOn ℝ (Metric.ball (xStar P.t₁) γ) P.S) :
    (∀ x u, P.IsAdmissible x u → (∀ t ∈ Icc P.t₀ P.t₁, ‖x t - xStar t‖ < γ) →
      P.objective xStar uStar ≤ P.objective x u) ∧ P.IsStrongLocalMin xStar uStar := by
  have hγ : 0 < γ := ((P.isLipRegularWith_iff _ _).mp hreg).1
  have htube := retarded_arrow_sufficient_coupled_on (V := fun t ↦ Metric.ball (xStar t) γ)
    ht hΔ hsep_f hsep_φ hadm hreg hp (fun _ _ ↦ Metric.isOpen_ball)
    (fun _ _ ↦ Metric.mem_ball_self hγ) hbdd hadj htrans hmax hconc hconvS
  have hopt : ∀ x u, P.IsAdmissible x u → (∀ t ∈ Icc P.t₀ P.t₁, ‖x t - xStar t‖ < γ) →
      P.objective xStar uStar ≤ P.objective x u := fun x u hadm_x hx_t ↦ htube x u hadm_x
    fun t ht_m ↦ ⟨by simpa [Metric.mem_ball, dist_eq_norm] using hx_t t ht_m, hx_t t ht_m⟩
  exact ⟨hopt, (P.isStrongLocalMin_iff _ _).mpr ⟨hadm, γ, hγ, hopt⟩⟩

end RepairedArrow

section RetardedArrowValidation

/-- Unconditional non-degenerate joint-hypothesis witness for
`retarded_arrow_sufficient_of_joint_max` on `[0, 2]` with `Δ = 1`, `x₀ = 1`, `u₀ = 0`,
`U = [0, 1]`, `f(t, x, y, u, v) = (x - 1)² + (y - 1)² + u + v`, `φ(t, x, y, u, v) = u + v`,
`S(x) = x²`, `(x_*, u_*, p) = (1, 0, -2)`, and `γ = 1`. -/
theorem retardedArrowJointMax_nonvacuity :
    let P : RetardedControlProblem ℝ ℝ :=
      { t₀ := 0, t₁ := 2, Δ := 1, x₀ := 1, u₀ := 0, U := Icc 0 1,
        f := fun _ x y u v ↦ (x - 1) ^ 2 + (y - 1) ^ 2 + u + v,
        φ := fun _ _ _ u v ↦ u + v, S := fun x ↦ x ^ 2 }
    let xStar : ℝ → ℝ := fun _ ↦ 1
    let uStar : ℝ → ℝ := fun _ ↦ 0
    let p : ℝ → ℝ := fun _ ↦ -2
    P.IsAdmissible xStar uStar ∧ P.IsLipRegularWith xStar 1 ∧
      (∀ t ∈ Icc P.t₀ P.t₁, ∀ xy ∈ P.delayedBallProd xStar 1 t, BddAbove
        ((fun uv : ℝ × ℝ ↦ P.retardedPontryagin t xy.1 xy.2 uv.1 uv.2 (p t)) '' (P.U ×ˢ P.U))) ∧
      (∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
        pwDeriv p P.t₁ t = P.retardedAdjointRHS xStar uStar p t) ∧
      p P.t₁ = -gradient P.S (xStar P.t₁) ∧
      (∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
        P.retardedPontryagin t (xStar t) (P.delayedState xStar (t - P.Δ))
            (uStar t) (P.delayedControl uStar (t - P.Δ)) (p t) =
          P.retardedHamiltonian t (xStar t) (P.delayedState xStar (t - P.Δ)) (p t)) ∧
      (∀ t ∈ Icc P.t₀ P.t₁, ConcaveOn ℝ (P.delayedBallProd xStar 1 t)
        (fun xy ↦ P.retardedHamiltonian t xy.1 xy.2 (p t))) ∧
      ConvexOn ℝ (Metric.ball (xStar P.t₁) 1) P.S ∧
      P.IsStrongLocalMin xStar uStar := by
  let P : RetardedControlProblem ℝ ℝ :=
    { t₀ := 0, t₁ := 2, Δ := 1, x₀ := 1, u₀ := 0, U := Icc 0 1,
      f := fun _ x y u v ↦ (x - 1) ^ 2 + (y - 1) ^ 2 + u + v,
      φ := fun _ _ _ u v ↦ u + v, S := fun x ↦ x ^ 2 }
  let xStar : ℝ → ℝ := fun _ ↦ 1
  let uStar : ℝ → ℝ := fun _ ↦ 0
  let p : ℝ → ℝ := fun _ ↦ -2
  have hadm : P.IsAdmissible xStar uStar :=
    (P.isAdmissible_iff _ _).mpr ⟨TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const,
      isPiecewiseContinuousOn_of_continuousOn continuousOn_const,
      fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, rfl, ∅, by simp, fun t _ ↦ by
        simpa [P, xStar, uStar] using hasDerivAt_const t (1 : ℝ)⟩
  have hspan (d : ℝ) :
      ContinuousLinearMap.toSpanSingleton ℝ d = d • ContinuousLinearMap.id ℝ ℝ :=
    ContinuousLinearMap.ext fun y ↦ by simp [mul_comm]
  have hd_fx : ∀ t x y u v : ℝ, HasDerivAt (fun z ↦ P.f t z y u v) (2 * (x - 1)) x := by
    intro t x y u v
    have h1 : HasDerivAt (fun z : ℝ ↦ z - 1) 1 x := (hasDerivAt_id x).sub_const 1
    exact (((((h1.mul h1).add_const ((y - 1) ^ 2)).add_const u).add_const v).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by dsimp [P]; ring)).congr_deriv (by ring)
  have hd_fy : ∀ t x y u v : ℝ, HasDerivAt (fun z ↦ P.f t x z u v) (2 * (y - 1)) y := by
    intro t x y u v
    have h1 : HasDerivAt (fun z : ℝ ↦ z - 1) 1 y := (hasDerivAt_id y).sub_const 1
    exact (((((h1.mul h1).const_add ((x - 1) ^ 2)).add_const u).add_const v).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by dsimp [P]; ring)).congr_deriv (by ring)
  have hreg : P.IsLipRegularWith xStar 1 := by
    rw [P.isLipRegularWith_iff]
    refine ⟨zero_lt_one, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (((((continuous_snd.fst.sub continuous_const).pow 2).add
        ((continuous_snd.snd.fst.sub continuous_const).pow 2)).add
        continuous_snd.snd.snd.fst).add continuous_snd.snd.snd.snd).continuousOn
    · exact (continuous_snd.snd.snd.fst.add continuous_snd.snd.snd.snd).continuousOn
    · intro t _ x' y' _ _ u' v'
      exact ⟨(hd_fx t x' y' u' v').differentiableAt, (hd_fy t x' y' u' v').differentiableAt,
        differentiableAt_const _, differentiableAt_const _⟩
    · refine Continuous.continuousOn ?_
      have hmap : (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
          fderiv ℝ (fun z ↦ P.f q.1 z q.2.2.1 q.2.2.2.1 q.2.2.2.2) q.2.1) =
          fun q ↦ (2 * (q.2.1 - 1)) • ContinuousLinearMap.id ℝ ℝ := by
        funext q; rw [(hd_fx q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2).hasFDerivAt.fderiv, hspan]
      rw [hmap]
      exact (continuous_const.mul (continuous_snd.fst.sub continuous_const)).smul continuous_const
    · refine Continuous.continuousOn ?_
      have hmap : (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
          fderiv ℝ (fun z ↦ P.f q.1 q.2.1 z q.2.2.2.1 q.2.2.2.2) q.2.2.1) =
          fun q ↦ (2 * (q.2.2.1 - 1)) • ContinuousLinearMap.id ℝ ℝ := by
        funext q; rw [(hd_fy q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2).hasFDerivAt.fderiv, hspan]
      rw [hmap]
      exact (continuous_const.mul (continuous_snd.snd.fst.sub continuous_const)).smul
        continuous_const
    · have hmap : (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
          fderiv ℝ (fun z ↦ P.φ q.1 z q.2.2.1 q.2.2.2.1 q.2.2.2.2) q.2.1) =
          fun _ ↦ (0 : ℝ →L[ℝ] ℝ) := by
        funext q; simp [P]
      rw [hmap]; exact continuousOn_const
    · have hmap : (fun q : ℝ × ℝ × ℝ × ℝ × ℝ ↦
          fderiv ℝ (fun z ↦ P.φ q.1 q.2.1 z q.2.2.2.1 q.2.2.2.2) q.2.2.1) =
          fun _ ↦ (0 : ℝ →L[ℝ] ℝ) := by
        funext q; simp [P]
      rw [hmap]; exact continuousOn_const
    · exact differentiableAt_id.pow 2
  have hH_formula : ∀ t x y : ℝ,
      BddAbove ((fun uv : ℝ × ℝ ↦ P.retardedPontryagin t x y uv.1 uv.2 (p t)) '' (P.U ×ˢ P.U)) ∧
      P.retardedHamiltonian t x y (p t) = -((x - 1) ^ 2 + (y - 1) ^ 2) := by
    intro t x y
    have hle : ∀ uv ∈ P.U ×ˢ P.U,
        P.retardedPontryagin t x y uv.1 uv.2 (p t) ≤ -((x - 1) ^ 2 + (y - 1) ^ 2) := by
      rintro ⟨u, v⟩ ⟨hu, hv⟩
      simp only [RetardedControlProblem.retardedPontryagin_apply, P, p, RCLike.inner_apply,
        conj_trivial]
      have hu0 : 0 ≤ u := hu.1
      have hv0 : 0 ≤ v := hv.1
      linarith
    have hmem : -((x - 1) ^ 2 + (y - 1) ^ 2) ∈
        (fun uv : ℝ × ℝ ↦ P.retardedPontryagin t x y uv.1 uv.2 (p t)) '' (P.U ×ˢ P.U) :=
      ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, by
        simp [RetardedControlProblem.retardedPontryagin_apply, P, p]⟩
    refine ⟨⟨-((x - 1) ^ 2 + (y - 1) ^ 2), by rintro _ ⟨uv, huv, rfl⟩; exact hle uv huv⟩, ?_⟩
    rw [RetardedControlProblem.retardedHamiltonian_apply]
    exact csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_, hmem⟩
      (by rintro _ ⟨uv, huv, rfl⟩; exact hle uv huv) fun w hw ↦ ⟨_, hmem, hw⟩
  have hbdd : ∀ t ∈ Icc P.t₀ P.t₁, ∀ xy ∈ P.delayedBallProd xStar 1 t, BddAbove
      ((fun uv : ℝ × ℝ ↦ P.retardedPontryagin t xy.1 xy.2 uv.1 uv.2 (p t)) '' (P.U ×ˢ P.U)) :=
    fun t _ xy _ ↦ (hH_formula t xy.1 xy.2).1
  have hadj : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
      pwDeriv p P.t₁ t = P.retardedAdjointRHS xStar uStar p t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hpw : pwDeriv p P.t₁ t = 0 := by
      have hd : HasDerivAt p 0 t := hasDerivAt_const t (-2 : ℝ)
      rw [pwDeriv_eq_deriv_of_differentiableAt hd.differentiableAt ht.2, hd.deriv]
    have hg1 : gradient (fun z ↦ P.retardedPontryagin t z (P.delayedState xStar (t - P.Δ))
        (uStar t) (P.delayedControl uStar (t - P.Δ)) (p t)) (xStar t) = 0 := by
      have hd : HasDerivAt (fun z ↦ P.retardedPontryagin t z (P.delayedState xStar (t - P.Δ))
          (uStar t) (P.delayedControl uStar (t - P.Δ)) (p t)) 0 (xStar t) := by
        have h' := (hd_fx t (xStar t) (P.delayedState xStar (t - P.Δ))
          (uStar t) (P.delayedControl uStar (t - P.Δ))).neg.const_add
            ⟪p t, uStar t + P.delayedControl uStar (t - P.Δ)⟫_ℝ
        refine (h'.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)).congr_deriv ?_
        · simp [RetardedControlProblem.retardedPontryagin_apply, P]; ring
        · simp [xStar]
      exact hd.hasGradientAt.gradient
    have hg2 : ∀ s : ℝ, gradient (fun y ↦ P.retardedPontryagin (s + P.Δ) (xStar (s + P.Δ)) y
        (uStar (s + P.Δ)) (uStar s) (p (s + P.Δ))) (xStar s) = 0 := fun s ↦ by
      have hd : HasDerivAt (fun y ↦ P.retardedPontryagin (s + P.Δ) (xStar (s + P.Δ)) y
          (uStar (s + P.Δ)) (uStar s) (p (s + P.Δ))) 0 (xStar s) := by
        have h' := (hd_fy (s + P.Δ) (xStar (s + P.Δ)) (xStar s)
          (uStar (s + P.Δ)) (uStar s)).neg.const_add
            ⟪p (s + P.Δ), uStar (s + P.Δ) + uStar s⟫_ℝ
        refine (h'.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
        · simp [RetardedControlProblem.retardedPontryagin_apply, P]; ring
        · simp [xStar]
      exact hd.hasGradientAt.gradient
    rw [hpw, RetardedControlProblem.retardedAdjointRHS_apply, hg1, neg_zero]
    by_cases ht_ind : t ∈ Icc P.t₀ (P.t₁ - P.Δ)
    · rw [indicator_of_mem ht_ind, hg2 t, sub_zero]
    · simp [indicator_of_notMem ht_ind]
  have htrans : p P.t₁ = -gradient P.S (xStar P.t₁) := by
    have hg : HasDerivAt P.S (2 * xStar P.t₁) (xStar P.t₁) := by
      simpa [P] using hasDerivAt_pow 2 (xStar P.t₁)
    rw [hg.hasGradientAt.gradient]
    simp [p, xStar]
  have hmax : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
      P.retardedPontryagin t (xStar t) (P.delayedState xStar (t - P.Δ))
          (uStar t) (P.delayedControl uStar (t - P.Δ)) (p t) =
        P.retardedHamiltonian t (xStar t) (P.delayedState xStar (t - P.Δ)) (p t) := by
    refine ae_of_all _ fun t ↦ ?_
    rw [(hH_formula t (xStar t) (P.delayedState xStar (t - P.Δ))).2]
    have hdel_x : P.delayedState xStar (t - P.Δ) = 1 := by
      rw [P.delayedState_apply]; split_ifs <;> rfl
    have hdel_u : P.delayedControl uStar (t - P.Δ) = 0 := by
      rw [P.delayedControl_apply]; split_ifs <;> rfl
    rw [RetardedControlProblem.retardedPontryagin_apply, hdel_x, hdel_u]
    simp [P, xStar, uStar, p]
  have hconc : ∀ t ∈ Icc P.t₀ P.t₁, ConcaveOn ℝ (P.delayedBallProd xStar 1 t)
      (fun xy ↦ P.retardedHamiltonian t xy.1 xy.2 (p t)) := fun t _ ↦ by
    have hcv : Convex ℝ (P.delayedBallProd xStar 1 t) := by
      rw [P.delayedBallProd_def]; exact (convex_ball _ _).prod (convex_ball _ _)
    have hbase : ConcaveOn ℝ (P.delayedBallProd xStar 1 t)
        (fun xy ↦ -((xy.1 - 1) ^ 2 + (xy.2 - 1) ^ 2)) := by
      refine ⟨hcv, fun xy₁ _ xy₂ _ a b ha hb hab ↦ ?_⟩
      dsimp only [smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
      have hb_eq : b = 1 - a := by linarith
      have hid : ∀ u v : ℝ,
          a * (u - 1) ^ 2 + b * (v - 1) ^ 2 - (a * u + b * v - 1) ^ 2 =
            a * b * (u - v) ^ 2 := fun u v ↦ by rw [hb_eq]; ring
      have h1 : 0 ≤ a * b * (xy₁.1 - xy₂.1) ^ 2 := by positivity
      have h2 : 0 ≤ a * b * (xy₁.2 - xy₂.2) ^ 2 := by positivity
      linarith [hid xy₁.1 xy₂.1, hid xy₁.2 xy₂.2]
    exact hbase.congr fun xy _ ↦ (hH_formula t xy.1 xy.2).2.symm
  have hconvS : ConvexOn ℝ (Metric.ball (xStar P.t₁) 1) P.S := by
    refine ⟨convex_ball _ _, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    dsimp only [P, smul_eq_mul]
    have hb_eq : b = 1 - a := by linarith
    have hid : (a * x₁ + b * x₂) ^ 2 + a * b * (x₁ - x₂) ^ 2 = a * x₁ ^ 2 + b * x₂ ^ 2 := by
      rw [hb_eq]; ring
    have h1 : 0 ≤ a * b * (x₁ - x₂) ^ 2 := by positivity
    linarith
  have hmin : P.IsStrongLocalMin xStar uStar :=
    (retarded_arrow_sufficient_of_joint_max (by norm_num : P.t₀ < P.t₁)
      (by norm_num : (0 : ℝ) < P.Δ) hadm hreg
      (TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const) hbdd hadj htrans hmax hconc
      hconvS).2
  exact ⟨hadm, hreg, hbdd, hadj, htrans, hmax, hconc, hconvS, hmin⟩

end RetardedArrowValidation

end Papers.arxiv_2503_07134

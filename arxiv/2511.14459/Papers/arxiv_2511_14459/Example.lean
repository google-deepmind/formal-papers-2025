module

/- Source paper attribution (adapted work):
Alberto Domínguez Corella and Vladimir M. Veliov, "Hölder Regularity in Bang-Bang Type Affine
Optimal Control Problems", arXiv:2511.14459v1 (2025-11-18; LNCS 13127, 2022, pp. 306-313,
DOI: 10.1007/978-3-030-97549-4_35), https://arxiv.org/abs/2511.14459v1.
Copyright © 2022–2025 Alberto Domínguez Corella and Vladimir M. Veliov.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. See README.md. -/

public import Papers.arxiv_2511_14459.MainTheorem
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Section 4 Example and Intended-Domain Non-Vacuity (`arXiv:2511.14459`)

This module formalizes the Section 4 example (Eqs. `(13)`–`(17)`, lines 507–540) of Alberto
Domínguez Corella and Vladimir M. Veliov, *Hölder Regularity in Bang-Bang Type Affine Optimal
Control Problems* (`arXiv:2511.14459`, `Sozopol_rev1.tex`), and constructs concrete witnesses
proving joint non-vacuity of Theorem 2.1 (`holder_subregularity_of_l1_bound` and
`isHolderStronglyMetricallySubregularAt_optimalityMap`):

1. **General Section 4 problem (`section4Problem`)**: $n = m = 1$, $T > 0$, $U = [0, 1]$,
   $\dot x = u$ with $x(0) = 0$, running cost $\alpha(x(t)) + \beta(t) u(t)$, and $l = 0$.
   $(\hat x, \hat p, \hat u) = (0, 0, 0)$ satisfies $0 \in \Phi(0, 0, 0)$ with
   $\hat\sigma = \beta$, $\hat Z = \{0\}$, uniqueness of $(0, 0, 0)$, Eq. `(10)`, and
   Assumption 3 (at $\nu$) / failure (at $\nu - 1$) for arbitrary $\nu$-times differentiable
   $\beta : [0, T] \to \mathbb{R}$ ($\nu \ge 1$) with $\beta(0) = \dots = \beta^{(\nu-1)}(0) = 0$,
   $\beta^{(\nu)}(0) \neq 0$ (and specialized to $\beta(t) = t^\nu$), yielding Assumption 2.
2. **Concrete globally Lipschitz non-quadratic witness (`gaussianExampleProblem`,
   `gaussianExample_satisfiesAssumption1`, `gaussianExample_joint_theorem1_witness`)**: for
   $\alpha(x) = 1 - e^{-x^2}$, $T = 1$, $\beta(t) = t^2$ ($\nu = 2$), all hypotheses of
   Theorem 2.1 hold jointly, instantiating `IsHolderStronglyMetricallySubregularAt` at $1/4$.

## Main declarations

- `Papers.arxiv_2511_14459.Example.unitControlSet`, `section4Problem`: Section 4 problem.
- `section4_zero_mem_optimalityMap`, `section4_unique_zero_minimizer`: optimality and
  uniqueness of $(0, 0, 0)$.
- `section4_assumption3_of_iteratedDerivWithin`,
  `section4_not_assumption3_pred_of_iteratedDerivWithin`,
  `section4_assumption3_of_contDiffOn`, `section4_not_assumption3_pred_of_contDiffOn`:
  Assumption 3 at $\nu$ and failure at $\nu - 1$ for general $\nu$-times differentiable $\beta$.
- `section4_perturbation_inner_nonneg`, `section4_assumption2_of_assumption3`,
  `section4_assumption2_of_iteratedDerivWithin`: Eq. `(10)` and Assumption 2.
- `section4_polyBeta_assumption3`, `section4_polyBeta_not_assumption3_pred`: $\beta(t) = t^\nu$.
- `gaussianExample_satisfiesAssumption1`, `gaussianExample_joint_theorem1_witness`: joint
  witness for $\alpha(x) = 1 - e^{-x^2}$, $\beta(t) = t^2$, $\nu = 2$, $T = 1$.

## Source correspondence & Formalization notes

- `Sozopol_rev1.tex` (`arXiv:2511.14459`), Section 4 (Eqs. `(13)`–`(17)`, lines 507–540).
- See `README.md#formalization-notes` for global Lipschitzness of $\alpha(x) = 1 - e^{-x^2}$
  vs. $x^2$ (line 511) and $\alpha'(0) = 0$ (line 510).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2511_14459

namespace Example

/-- Scalar coordinate coercion `ℝ → EuclideanSpace ℝ (Fin 1)`. -/
@[expose, nolint defsWithUnderscore] def toE1 (r : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ r

@[simp]
theorem toE1_apply (r : ℝ) (i : Fin 1) : toE1 r i = r := rfl

@[simp]
theorem toE1_zero : toE1 0 = 0 := by
  ext i; rfl

@[simp]
theorem toE1_add (a b : ℝ) : toE1 (a + b) = toE1 a + toE1 b := by
  ext i; simp

@[simp]
theorem toE1_sub (a b : ℝ) : toE1 (a - b) = toE1 a - toE1 b := by
  ext i; simp

@[simp]
theorem toE1_neg (a : ℝ) : toE1 (-a) = -toE1 a := by
  ext i; simp

@[simp]
theorem toE1_smul (c a : ℝ) : toE1 (c * a) = c • toE1 a := by
  ext i; simp

@[simp]
theorem inner_toE1 (a b : ℝ) : ⟪toE1 a, toE1 b⟫ = a * b := by
  simp [PiLp.inner_apply, mul_comm]

@[simp]
theorem norm_toE1 (a : ℝ) : ‖toE1 a‖ = |a| := by
  have h1 : ‖toE1 a‖ ^ 2 = |a| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toE1, sq_abs, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp h1

/-- Linear isometry equivalence between `EuclideanSpace ℝ (Fin 1)` and `ℝ` via coordinate `0`. -/
@[expose, nolint defsWithUnderscore] def e1Iso : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun := toE1
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    have h1 : x = toE1 (x 0) := by ext i; fin_cases i; rfl
    nth_rw 2 [h1]
    rw [norm_toE1, Real.norm_eq_abs]

@[simp]
theorem e1Iso_apply (x : EuclideanSpace ℝ (Fin 1)) : e1Iso x = x 0 := rfl

@[simp]
theorem e1Iso_symm_apply (r : ℝ) : e1Iso.symm r = toE1 r := rfl

/-- Control constraint set $U = [0, 1] \subset \mathbb{R}^1$ in Section 4 (Eq. `(14)`). -/
@[expose, nolint defsWithUnderscore] def unitControlSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {u | u 0 ∈ Icc (0 : ℝ) 1}

theorem unitControlSet_eq_segment :
    unitControlSet = segment ℝ (toE1 0) (toE1 1) := by
  ext u
  rw [segment_eq_image, unitControlSet, mem_ofPred_eq, mem_image]
  constructor
  · intro hu
    refine ⟨u 0, hu, ?_⟩
    ext i; fin_cases i
    simp
  · rintro ⟨t, ht, rfl⟩
    simpa using ht

theorem isPolytope_unitControlSet : Convex.IsPolytope unitControlSet := by
  rw [unitControlSet_eq_segment]
  exact Convex.isPolytope_segment (toE1 0) (toE1 1)

theorem nonempty_unitControlSet : unitControlSet.Nonempty :=
  ⟨0, by simp [unitControlSet]⟩

theorem extremePoints_unitControlSet :
    unitControlSet.extremePoints ℝ = {toE1 0, toE1 1} := by
  ext u
  rw [mem_extremePoints_iff_forall_segment, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hu, hseg⟩
    by_contra hne
    push Not at hne
    have h0 : u 0 ≠ 0 := fun h0 ↦ hne.1 (by ext i; fin_cases i; exact h0)
    have h1 : u 0 ≠ 1 := fun h1 ↦ hne.2 (by ext i; fin_cases i; exact h1)
    have hgt : 0 < u 0 := lt_of_le_of_ne hu.1 h0.symm
    have hlt : u 0 < 1 := lt_of_le_of_ne hu.2 h1
    have hmem : u ∈ segment ℝ (toE1 0) (toE1 1) := by
      rw [← unitControlSet_eq_segment]
      exact hu
    rcases hseg (toE1 0) (by simp [unitControlSet]) (toE1 1) (by simp [unitControlSet]) hmem with
      hleft | hright
    · exact h0 (congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hleft.symm)
    · exact h1 (congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) hright.symm)
  · rintro (rfl | rfl)
    · refine ⟨by simp [unitControlSet], fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
      have hcomb0 : a * x₁ 0 + b * x₂ 0 = 0 := by
        have h := congrArg (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) hcomb
        simpa using h
      have hle : (a = 0 ∨ x₁ 0 = 0) ∧ (b = 0 ∨ x₂ 0 = 0) := by
        have hx1_nn : 0 ≤ x₁ 0 := hx₁.1
        have hx2_nn : 0 ≤ x₂ 0 := hx₂.1
        have ha_x1 : 0 ≤ a * x₁ 0 := mul_nonneg ha hx1_nn
        have hb_x2 : 0 ≤ b * x₂ 0 := mul_nonneg hb hx2_nn
        have h1 : a * x₁ 0 = 0 := by linarith
        have h2 : b * x₂ 0 = 0 := by linarith
        exact ⟨mul_eq_zero.mp h1, mul_eq_zero.mp h2⟩
      rcases hle.1 with rfl | hx10
      · have hb1 : b = 1 := by linarith
        subst hb1
        rcases hle.2 with h0 | hx20
        · linarith
        · right; ext i; fin_cases i; exact hx20
      · left; ext i; fin_cases i; exact hx10
    · refine ⟨by simp [unitControlSet], fun x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
      have hcomb0 : a * x₁ 0 + b * x₂ 0 = 1 := by
        have h := congrArg (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) hcomb
        simpa using h
      have hsub : a * (1 - x₁ 0) + b * (1 - x₂ 0) = 0 := by linarith
      have hle : (a = 0 ∨ x₁ 0 = 1) ∧ (b = 0 ∨ x₂ 0 = 1) := by
        have hx1_nn : 0 ≤ 1 - x₁ 0 := sub_nonneg.mpr hx₁.2
        have hx2_nn : 0 ≤ 1 - x₂ 0 := sub_nonneg.mpr hx₂.2
        have ha_x1 : 0 ≤ a * (1 - x₁ 0) := mul_nonneg ha hx1_nn
        have hb_x2 : 0 ≤ b * (1 - x₂ 0) := mul_nonneg hb hx2_nn
        have h1 : a * (1 - x₁ 0) = 0 := by linarith
        have h2 : b * (1 - x₂ 0) = 0 := by linarith
        exact ⟨(mul_eq_zero.mp h1).imp_right sub_eq_zero.mp |>.imp_right Eq.symm,
          (mul_eq_zero.mp h2).imp_right sub_eq_zero.mp |>.imp_right Eq.symm⟩
      rcases hle.1 with rfl | hx11
      · have hb1 : b = 1 := by linarith
        subst hb1
        rcases hle.2 with h0 | hx21
        · linarith
        · right; ext i; fin_cases i; exact hx21
      · left; ext i; fin_cases i; exact hx11

theorem convexNormalCone_unitControlSet_zero (σ : EuclideanSpace ℝ (Fin 1)) :
    σ ∈ VariationalAnalysis.convexNormalCone unitControlSet 0 ↔ σ 0 ≤ 0 := by
  rw [VariationalAnalysis.convexNormalCone_def]
  simp only [mem_ofPred_eq, unitControlSet, PiLp.zero_apply, left_mem_Icc, zero_le_one, true_and]
  constructor
  · intro h
    have h1 := h (toE1 1) (by simp)
    rw [sub_zero, PiLp.inner_apply, Fintype.sum_unique] at h1
    simpa [RCLike.inner_apply, mul_comm] using h1
  · intro hσ y hy
    rw [sub_zero, PiLp.inner_apply, Fintype.sum_unique]
    have h0 : 0 ≤ y 0 := hy.1
    have hprod : σ 0 * y 0 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hσ h0
    simpa [RCLike.inner_apply, mul_comm] using hprod

theorem polytopeEdgeDirs_unitControlSet :
    Convex.polytopeEdgeDirs unitControlSet = {toE1 1, toE1 (-1)} := by
  have hface : Convex.IsFace unitControlSet (segment ℝ (toE1 0) (toE1 1)) := by
    rw [unitControlSet_eq_segment]
    exact Convex.isFace_self _
  have h0ext : toE1 0 ∈ unitControlSet.extremePoints ℝ := by
    rw [extremePoints_unitControlSet]; exact Or.inl rfl
  have h1ext : toE1 1 ∈ unitControlSet.extremePoints ℝ := by
    rw [extremePoints_unitControlSet]; exact Or.inr rfl
  have h01ne : toE1 0 ≠ toE1 1 := fun h ↦
    zero_ne_one (congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h)
  have hadj01 : Convex.AreAdjacentVertices unitControlSet (toE1 0) (toE1 1) :=
    ⟨h0ext, h1ext, h01ne, hface⟩
  have hadj10 : Convex.AreAdjacentVertices unitControlSet (toE1 1) (toE1 0) :=
    hadj01.symm
  ext v
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hne, _⟩, rfl⟩
    rw [extremePoints_unitControlSet, mem_insert_iff, mem_singleton_iff] at ha hb
    rw [mem_insert_iff, mem_singleton_iff]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hne
    · left
      rw [← toE1_sub, sub_zero, norm_toE1, abs_one, inv_one, one_smul]
    · right
      rw [← toE1_sub, zero_sub, norm_toE1, abs_neg, abs_one, inv_one, one_smul]
    · exact absurd rfl hne
  · intro hv
    rw [mem_insert_iff, mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · refine ⟨toE1 0, toE1 1, hadj01, ?_⟩
      rw [← toE1_sub, sub_zero, norm_toE1, abs_one, inv_one, one_smul]
    · refine ⟨toE1 1, toE1 0, hadj10, ?_⟩
      rw [← toE1_sub, zero_sub, norm_toE1, abs_neg, abs_one, inv_one, one_smul]

/-- **Section 4 affine optimal control problem** (Eqs. `(13)`–`(14)`, lines 514–522):
$n = m = 1$, $T > 0$, $x_0 = 0$, $U = [0, 1]$, $a = 0$, $B = \mathrm{id}$,
$w(t, x) = \alpha(x_0)$, $s(t, x) = \beta(t)$, $l = 0$. -/
@[expose, nolint defsWithUnderscore]
def section4Problem (T : ℝ) (hT : 0 < T) (α β : ℝ → ℝ) : AffineControlProblem 1 1 where
  T := T
  hT := hT
  x0 := 0
  U := unitControlSet
  a _ _ := 0
  B _ _ := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  w _ x := α (x 0)
  s t _ := toE1 (β t)
  l _ := 0

section GeneralSection4

variable {T : ℝ} (hT : 0 < T) (α β : ℝ → ℝ)

@[simp]
theorem section4Problem_switchingFun (x p : ℝ → EuclideanSpace ℝ (Fin 1)) (t : ℝ) :
    (section4Problem T hT α β).switchingFunOfPair x p t = toE1 (p t 0 + β t) := by
  rw [AffineControlProblem.switchingFunOfPair_def, AffineControlProblem.gradUHamiltonian_def]
  ext i; fin_cases i
  simp [section4Problem, ContinuousLinearMap.adjoint_id]

/-- State gradient of the Hamiltonian for `section4Problem`. -/
theorem section4Problem_gradXHamiltonian (t : ℝ) (x p : EuclideanSpace ℝ (Fin 1))
    (u : EuclideanSpace ℝ (Fin 1)) (hα : DifferentiableAt ℝ α (x 0)) :
    (section4Problem T hT α β).gradXHamiltonian t x u p = toE1 (deriv α (x 0)) := by
  rw [AffineControlProblem.gradXHamiltonian_def]
  have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦
      (section4Problem T hT α β).hamiltonian t y u p) (toE1 (deriv α (x 0))) x := by
    have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦
        (section4Problem T hT α β).hamiltonian t y u p) =
        fun y ↦ α (y 0) + (⟪toE1 (β t), u⟫ + ⟪p, u⟫) := by
      ext y
      simp only [AffineControlProblem.hamiltonian_def, AffineControlProblem.runningCost_def,
        AffineControlProblem.dynamics_def, section4Problem, zero_add,
        ContinuousLinearMap.id_apply]
      ring
    rw [heq]
    have hcomp : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ α (y 0))
        (toE1 (deriv α (x 0))) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
          (e1Iso : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) x :=
        (e1Iso : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
      have hfd := hα.hasDerivAt.hasFDerivAt.comp x hproj
      refine hfd.congr_fderiv ?_
      ext y
      rw [InnerProductSpace.toDual_apply_apply]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul]
      rw [show y = toE1 (y 0) from by ext i; fin_cases i; rfl, inner_toE1]
      exact mul_comm _ _
    exact hcomp.add_const (⟪toE1 (β t), u⟫ + ⟪p, u⟫)
  exact hgrad.gradient

theorem section4_switchingZeroSet_of_pos_on_Ioc
    (hβ0 : β 0 = 0) (hβpos : ∀ t ∈ Ioc (0 : ℝ) T, 0 < β t) :
    (section4Problem T hT α β).switchingZeroSet
      ((section4Problem T hT α β).switchingFunOfPair 0 0) = {0} := by
  ext t
  simp only [AffineControlProblem.mem_switchingZeroSet_iff, section4Problem_switchingFun,
    mem_singleton_iff]
  have hz0 : ∀ s : ℝ, ((0 : W11Interval T 1) s) 0 + β s = β s := fun s ↦ by
    rw [W11Interval.zero_apply, PiLp.zero_apply, zero_add]
  change (t ∈ Icc (0 : ℝ) T ∧ ∃ e ∈ Convex.polytopeEdgeDirs unitControlSet,
      ⟪toE1 (((0 : W11Interval T 1) t) 0 + β t), e⟫ = 0) ↔ t = 0
  rw [hz0 t, polytopeEdgeDirs_unitControlSet]
  constructor
  · rintro ⟨ht, e, he, h0⟩
    rw [mem_insert_iff, mem_singleton_iff] at he
    rcases he with rfl | rfl
    · rw [inner_toE1, mul_one] at h0
      by_contra hne
      linarith [hβpos t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne), ht.2⟩]
    · rw [inner_toE1, mul_neg, mul_one, neg_eq_zero] at h0
      by_contra hne
      linarith [hβpos t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne), ht.2⟩]
  · rintro rfl
    refine ⟨left_mem_Icc.mpr hT.le, toE1 1, Or.inl rfl, ?_⟩
    rw [inner_toE1, mul_one, hβ0]

/-- Reference triple `(0, 0, 0)` satisfies `0 ∈ Φ(0, 0, 0)` whenever `α'(0) = 0` and
`β(t) ≥ 0` on `[0, T]` (Eqs. `(15)`–`(17)`, lines 524–532). -/
theorem section4_zero_mem_optimalityMap
    (hα_diff0 : DifferentiableAt ℝ α 0) (hα_deriv0 : deriv α 0 = 0)
    (hβ_nn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ β t) :
    let σHat := (section4Problem T hT α β).switchingFunOfPair 0 0
    let uHat : AdmissibleControl T unitControlSet
        ((section4Problem T hT α β).switchingZeroSet σHat) :=
      AdmissibleControl.const T ((section4Problem T hT α β).switchingZeroSet σHat)
        (v := (0 : EuclideanSpace ℝ (Fin 1))) (by simp [unitControlSet])
    (0 : ResidualSpace T 1 1) ∈ (section4Problem T hT α β).optimalityMap ⟨0, 0, uHat⟩ := by
  intro σHat uHat
  have hu_ae : uHat.rep =ᵐ[volume.restrict (Icc (0 : ℝ) T)] 0 :=
    AdmissibleControl.rep_mkOfFun_ae (T := T) (U := unitControlSet)
      (Z := (section4Problem T hT α β).switchingZeroSet σHat)
      (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) aestronglyMeasurable_const
      (Eventually.of_forall fun _ ↦ by simp [unitControlSet])
  have hxi0 : (0 : ResidualSpace T 1 1).xi =ᵐ[volume.restrict (Icc (0 : ℝ) T)] 0 :=
    Lp.coeFn_zero _ _ _
  have hpi0 : (0 : ResidualSpace T 1 1).pi =ᵐ[volume.restrict (Icc (0 : ℝ) T)] 0 :=
    Lp.coeFn_zero _ _ _
  have hρ0 : (0 : ResidualSpace T 1 1).rho =ᵐ[volume.restrict (Icc (0 : ℝ) T)] 0 :=
    Lp.coeFn_zero _ _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hxi0, hu_ae] with t h0t hut
    have h0' : (0 : ResidualSpace T 1 1).xi t = 0 := h0t
    have hu' : uHat.rep t = 0 := hut
    change (0 : ResidualSpace T 1 1).xi t =
      -deriv ((0 : W11Interval T 1) : ℝ → EuclideanSpace ℝ (Fin 1)) t +
      (section4Problem T hT α β).dynamics t ((0 : W11Interval T 1) t) (uHat.rep t)
    rw [h0', hu', W11Interval.zero_apply]
    change 0 = -deriv (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) t +
      (section4Problem T hT α β).dynamics t 0 0
    simp [AffineControlProblem.dynamics_def, section4Problem]
  · change (0 : ResidualSpace T 1 1).eta = (0 : W11Interval T 1) 0 - (section4Problem T hT α β).x0
    change (0 : EuclideanSpace ℝ (Fin 1)) = 0 - 0
    simp
  · filter_upwards [hpi0, hu_ae] with t h0t hut
    have h0' : (0 : ResidualSpace T 1 1).pi t = 0 := h0t
    have hu' : uHat.rep t = 0 := hut
    change (0 : ResidualSpace T 1 1).pi t =
      deriv ((0 : W11Interval T 1) : ℝ → EuclideanSpace ℝ (Fin 1)) t +
      (section4Problem T hT α β).gradXHamiltonian t ((0 : W11Interval T 1) t) (uHat.rep t)
        ((0 : W11Interval T 1) t)
    rw [h0', hu', W11Interval.zero_apply]
    change 0 = deriv (fun _ : ℝ ↦ (0 : EuclideanSpace ℝ (Fin 1))) t +
      (section4Problem T hT α β).gradXHamiltonian t 0 0 0
    rw [deriv_const, section4Problem_gradXHamiltonian hT α β t 0 0 0 hα_diff0,
      zero_add, PiLp.zero_apply, hα_deriv0, toE1_zero]
  · change (0 : ResidualSpace T 1 1).zeta =
      (0 : W11Interval T 1) (section4Problem T hT α β).T -
      (section4Problem T hT α β).gradL ((0 : W11Interval T 1) (section4Problem T hT α β).T)
    change (0 : EuclideanSpace ℝ (Fin 1)) = 0 - gradient (fun _ ↦ (0 : ℝ)) 0
    rw [gradient_fun_const, sub_zero]
  · filter_upwards [hρ0, hu_ae, ae_restrict_mem measurableSet_Icc] with t h0t hut ht
    have h0' : (0 : ResidualSpace T 1 1).rho t = 0 := h0t
    have hu' : uHat.rep t = 0 := hut
    change (0 : ResidualSpace T 1 1).rho t -
      (section4Problem T hT α β).gradUHamiltonian t ((0 : W11Interval T 1) t)
        ((0 : W11Interval T 1) t) ∈
      VariationalAnalysis.convexNormalCone unitControlSet (uHat.rep t)
    rw [h0', hu', W11Interval.zero_apply, zero_sub]
    rw [convexNormalCone_unitControlSet_zero]
    simp only [AffineControlProblem.gradUHamiltonian_def, section4Problem,
      ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, zero_add]
    have hneg : (-toE1 (β t)) 0 = -β t := rfl
    rw [hneg]
    linarith [hβ_nn t ht]

/-- **Uniqueness of the zero optimal control** in Section 4 (Eqs. `(13)`–`(14)`,
lines 531–532): if $\alpha(x) \ge \alpha(0)$ for $x \ge 0$ and $\beta(t) > 0$ on $(0, T]$,
then $\hat u = 0$ is the strict unique global minimizer among all admissible controls
$u \in \mathcal{U}$. -/
theorem section4_unique_zero_minimizer
    (hα_min : ∀ x : ℝ, 0 ≤ x → α 0 ≤ α x)
    (hβpos : ∀ t ∈ Ioc (0 : ℝ) T, 0 < β t) (hβ_cont : ContinuousOn β (Icc (0 : ℝ) T))
    {Z : Set ℝ} (u : AdmissibleControl T unitControlSet Z)
    (hx_int : IntegrableOn (fun t ↦ α (∫ s in (0 : ℝ)..t, u.rep s 0)) (Icc (0 : ℝ) T)) :
    (∫ _ in Icc (0 : ℝ) T, α 0) ≤
      (∫ t in Icc (0 : ℝ) T,
        (α (∫ s in (0 : ℝ)..t, u.rep s 0) + β t * u.rep t 0)) ∧
    ((∫ t in Icc (0 : ℝ) T,
        (α (∫ s in (0 : ℝ)..t, u.rep s 0) + β t * u.rep t 0)) =
      (∫ _ in Icc (0 : ℝ) T, α 0) →
      u = AdmissibleControl.const T Z (v := (0 : EuclideanSpace ℝ (Fin 1)))
        (by simp [unitControlSet])) := by
  have hu_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), 0 ≤ u.rep t 0 ∧ u.rep t 0 ≤ 1 := by
    filter_upwards [u.ae_mem_rep] with t ht
    exact ht
  have hβ_int : IntegrableOn (fun t ↦ β t * u.rep t 0) (Icc (0 : ℝ) T) := by
    obtain ⟨Mβ, hMβ⟩ := isCompact_Icc.exists_bound_of_continuousOn hβ_cont
    have hmeas : AEStronglyMeasurable (fun t ↦ β t * u.rep t 0)
        (volume.restrict (Icc (0 : ℝ) T)) :=
      (hβ_cont.aestronglyMeasurable measurableSet_Icc).mul
        (e1Iso.continuous.comp_aestronglyMeasurable u.aestronglyMeasurable_rep)
    refine (integrableOn_const (C := max Mβ 0) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hu_ae] with t ht htu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg htu.1]
    calc |β t| * u.rep t 0 ≤ max Mβ 0 * 1 :=
          mul_le_mul ((hMβ t ht).trans (le_max_left Mβ 0)) htu.2 htu.1 (le_max_right Mβ 0)
      _ = max Mβ 0 := mul_one _
  have hx_nn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ ∫ s in (0 : ℝ)..t, u.rep s 0 := fun t ht ↦ by
    rw [intervalIntegral.integral_of_le ht.1]
    have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub hu_ae
    exact integral_nonneg_of_ae (h1.mono fun _ hs ↦ hs.1)
  have hα_ge : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      α 0 ≤ α (∫ s in (0 : ℝ)..t, u.rep s 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact hα_min _ (hx_nn t ht)
  have hIoc_ae : (Ioc (0 : ℝ) T : Set ℝ) =ᵐ[volume] Icc (0 : ℝ) T := Ioc_ae_eq_Icc
  have hgt0_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), 0 < t := by
    rw [← Measure.restrict_congr_set hIoc_ae]
    exact (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ ht.1
  have hβu_nn : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), 0 ≤ β t * u.rep t 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hgt0_ae, hu_ae] with t ht ht0 htu
    exact mul_nonneg (hβpos t ⟨ht0, ht.2⟩).le htu.1
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ α 0) (Icc (0 : ℝ) T) :=
    integrableOn_const (hs := measure_Icc_lt_top.ne)
  have h1_le : (∫ _ in Icc (0 : ℝ) T, α 0) ≤
      ∫ t in Icc (0 : ℝ) T, α (∫ s in (0 : ℝ)..t, u.rep s 0) :=
    integral_mono_ae hconst_int hx_int hα_ge
  have h2_nn : 0 ≤ ∫ t in Icc (0 : ℝ) T, β t * u.rep t 0 :=
    integral_nonneg_of_ae hβu_nn
  refine ⟨?_, ?_⟩
  · rw [integral_add hx_int hβ_int]
    linarith
  · intro heq
    rw [integral_add hx_int hβ_int] at heq
    have hβu_int0 : (∫ t in Icc (0 : ℝ) T, β t * u.rep t 0) = 0 := by linarith
    have hβu_ae0 : (fun t ↦ β t * u.rep t 0) =ᵐ[volume.restrict (Icc (0 : ℝ) T)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hβu_nn hβ_int).mp hβu_int0
    have hu_zero_ae : u.rep =ᵐ[volume.restrict (Icc (0 : ℝ) T)] 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hgt0_ae, hβu_ae0] with t ht ht0 h0
      have hβt : 0 < β t := hβpos t ⟨ht0, ht.2⟩
      have hu0 : u.rep t 0 = 0 := (mul_eq_zero.mp h0).resolve_left hβt.ne'
      ext i; fin_cases i; exact hu0
    apply AdmissibleControl.eq_iff_ae_eq.mpr
    have hconst_ae := AdmissibleControl.rep_mkOfFun_ae (T := T) (U := unitControlSet) (Z := Z)
      (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) aestronglyMeasurable_const
      (Eventually.of_forall fun _ ↦ by simp [unitControlSet])
    exact hu_zero_ae.trans hconst_ae.symm

/-- Explicit state trajectory $x[u](t) = \int_0^t u(s)\,ds$ in Section 4 (line 531). -/
@[expose, nolint defsWithUnderscore]
def section4StateFun (u : ℝ → EuclideanSpace ℝ (Fin 1)) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  toE1 (∫ s in (0 : ℝ)..t, u s 0)

/-- Construct `W11Interval T 1` for the state trajectory $x[u](t) = \int_0^t u(s)\,ds$. -/
@[expose, nolint defsWithUnderscore]
def section4State {Z : Set ℝ} (u : AdmissibleControl T unitControlSet Z) : W11Interval T 1 :=
  W11Interval.ofAC hT.le (section4StateFun u.rep) <| by
    have hu_int : IntervalIntegrable (fun s ↦ u.rep s 0) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
        (e1Iso.continuous.comp_aestronglyMeasurable u.aestronglyMeasurable_rep) ?_
      filter_upwards [u.ae_mem_rep] with s hs
      rw [Real.norm_of_nonneg hs.1]
      exact hs.2
    have hac_scalar :
        AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in (0 : ℝ)..t, u.rep s 0) 0 T :=
      hu_int.absolutelyContinuousOnInterval_intervalIntegral (left_mem_uIcc)
    have heq : section4StateFun u.rep =
        fun t ↦ e1Iso.symm (∫ s in (0 : ℝ)..t, u.rep s 0) := rfl
    rw [heq]
    exact e1Iso.symm.lipschitzWith.comp_absolutelyContinuousOnInterval hac_scalar

/-- Under `α'(x) ≥ 0` for `x ≥ 0` and `u ∈ 𝒰` (`0 ≤ u ≤ 1`), the integral in Eq. `(10)` /
Section 4 (lines 535–539) satisfies
$\int_0^T \langle p[u](t), u(t) \rangle\,dt \ge 0$ because both $p[u](t) \ge 0$ and
$u(t) \ge 0$ pointwise a.e. -/
theorem section4_perturbation_inner_nonneg
    (hT : 0 < T) (hα'_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ deriv α x)
    (hα'_cont : Continuous (deriv α))
    (u : ℝ → EuclideanSpace ℝ (Fin 1))
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc (0 : ℝ) T)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T), u t ∈ unitControlSet) :
    let x : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, u s 0
    let p : ℝ → ℝ := fun t ↦ ∫ s in t..T, deriv α (x s)
    IntegrableOn (fun t ↦ p t * u t 0) (Icc (0 : ℝ) T) ∧
    0 ≤ ∫ t in Icc (0 : ℝ) T, p t * u t 0 := by
  intro x p
  have hu0_int : IntegrableOn (fun t ↦ u t 0) (Icc (0 : ℝ) T) := by
    refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
      (e1Iso.continuous.comp_aestronglyMeasurable hu_meas) ?_
    filter_upwards [hu_mem] with t ht
    rw [Real.norm_of_nonneg ht.1]
    exact ht.2
  have hx_cont : ContinuousOn x (Icc (0 : ℝ) T) := by
    have hii : IntervalIntegrable (fun s ↦ u s 0) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hu0_int
    have hac := hii.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    simpa [uIcc_of_le hT.le] using hac.continuousOn
  have hα'x_cont : ContinuousOn (fun s ↦ deriv α (x s)) (Icc (0 : ℝ) T) :=
    hα'_cont.comp_continuousOn hx_cont
  have hp_cont : ContinuousOn p (Icc (0 : ℝ) T) := by
    have hii : IntervalIntegrable (fun s ↦ deriv α (x s)) volume 0 T :=
      hα'x_cont.intervalIntegrable_of_Icc hT.le
    have hcont1 : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, deriv α (x s)) (Icc (0 : ℝ) T) := by
      have hac := hii.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
      simpa [uIcc_of_le hT.le] using hac.continuousOn
    have hp_eq : ∀ t ∈ Icc (0 : ℝ) T,
        p t = (∫ s in (0 : ℝ)..T, deriv α (x s)) - ∫ s in (0 : ℝ)..t, deriv α (x s) := by
      intro t ht
      have h1 := hii.mono_set (uIcc_of_le hT.le ▸
        uIcc_subset_Icc (left_mem_Icc.mpr hT.le) ht)
      have h2 := hii.mono_set (uIcc_of_le hT.le ▸
        uIcc_subset_Icc ht (right_mem_Icc.mpr hT.le))
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      dsimp only [p]
      linarith
    exact (continuousOn_const.sub hcont1).congr hp_eq
  obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
  have hint_prod : IntegrableOn (fun t ↦ p t * u t 0) (Icc (0 : ℝ) T) := by
    have hmeas : AEStronglyMeasurable (fun t ↦ p t * u t 0) (volume.restrict (Icc (0 : ℝ) T)) :=
      (hp_cont.aestronglyMeasurable measurableSet_Icc).mul
        (e1Iso.continuous.comp_aestronglyMeasurable hu_meas)
    refine (integrableOn_const (C := max Mp 0) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hu_mem] with t ht htu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg htu.1]
    calc |p t| * u t 0 ≤ max Mp 0 * 1 :=
          mul_le_mul ((hMp t ht).trans (le_max_left Mp 0)) htu.2 htu.1 (le_max_right Mp 0)
      _ = max Mp 0 := mul_one _
  have hx_nn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ x t := fun t ht ↦ by
    dsimp only [x]
    rw [intervalIntegral.integral_of_le ht.1]
    have hsub : Ioc (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
      Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    exact integral_nonneg_of_ae ((ae_restrict_of_ae_restrict_of_subset hsub hu_mem).mono
      fun _ hs ↦ hs.1)
  have hp_nn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ p t := fun t ht ↦ by
    dsimp only [p]
    rw [intervalIntegral.integral_of_le ht.2]
    refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
    have hs0T : s ∈ Icc (0 : ℝ) T := ⟨ht.1.trans hs.1.le, hs.2⟩
    exact hα'_nn (x s) (hx_nn s hs0T)
  refine ⟨hint_prod, integral_nonneg_of_ae ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hu_mem] with t ht htu
  exact mul_nonneg (hp_nn t ht) htu.1

/-- For $\beta(t) = t^\nu$ with $\nu \ge 1$, `section4Problem` satisfies Assumption 3 with
exponent $\nu$ and $(\tau, \mu) = (T, 1)$. -/
theorem section4_polyBeta_assumption3 {ν : ℝ} (hν : 1 ≤ ν) (α : ℝ → ℝ) :
    (section4Problem T hT α (fun t ↦ t ^ ν)).SatisfiesAssumption3
      ((section4Problem T hT α (fun t ↦ t ^ ν)).switchingFunOfPair 0 0) ν := by
  have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  have hZ : (section4Problem T hT α (fun t ↦ t ^ ν)).switchingZeroSet
      ((section4Problem T hT α (fun t ↦ t ^ ν)).switchingFunOfPair 0 0) = {0} := by
    refine section4_switchingZeroSet_of_pos_on_Ioc hT α (fun t ↦ t ^ ν)
      (Real.zero_rpow hν_pos.ne') fun t ht ↦ Real.rpow_pos_of_pos ht.1 ν
  refine ⟨T, hT, 1, zero_lt_one, ?_⟩
  intro s hs e he hs0 t ht _
  have hs_mem_Z : s ∈ (section4Problem T hT α (fun t ↦ t ^ ν)).switchingZeroSet
      ((section4Problem T hT α (fun t ↦ t ^ ν)).switchingFunOfPair 0 0) := ⟨hs, e, he, hs0⟩
  rw [hZ, mem_singleton_iff] at hs_mem_Z
  subst hs_mem_Z
  rw [section4Problem, polytopeEdgeDirs_unitControlSet, mem_insert_iff, mem_singleton_iff] at he
  simp only [section4Problem_switchingFun]
  rcases he with rfl | rfl
  · change 1 * |t - 0| ^ ν ≤ |⟪toE1 (((0 : W11Interval T 1) t) 0 + t ^ ν), toE1 1⟫|
    rw [W11Interval.zero_apply, PiLp.zero_apply, zero_add, inner_toE1, mul_one, sub_zero,
      abs_of_nonneg ht.1, abs_of_nonneg (Real.rpow_nonneg ht.1 ν), one_mul]
  · change 1 * |t - 0| ^ ν ≤ |⟪toE1 (((0 : W11Interval T 1) t) 0 + t ^ ν), toE1 (-1)⟫|
    rw [W11Interval.zero_apply, PiLp.zero_apply, zero_add, inner_toE1, mul_neg, mul_one,
      abs_neg, sub_zero, abs_of_nonneg ht.1, abs_of_nonneg (Real.rpow_nonneg ht.1 ν), one_mul]

/-- For $\beta(t) = t^\nu$ with $\nu > 1$, `section4Problem` does **not** satisfy Assumption 3
with exponent $\nu - 1$ (Section 4, lines 533–535). -/
theorem section4_polyBeta_not_assumption3_pred {ν : ℝ} (hν : 1 < ν) (α : ℝ → ℝ) :
    ¬ (section4Problem T hT α (fun t ↦ t ^ ν)).SatisfiesAssumption3
      ((section4Problem T hT α (fun t ↦ t ^ ν)).switchingFunOfPair 0 0) (ν - 1) := by
  rintro ⟨τ, hτ, μ, hμ, hA3⟩
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.mpr hT.le
  have he_mem : toE1 1 ∈ Convex.polytopeEdgeDirs (section4Problem T hT α (fun t ↦ t ^ ν)).U := by
    rw [section4Problem, polytopeEdgeDirs_unitControlSet]; exact Or.inl rfl
  have h0_eq : ⟪(section4Problem T hT α (fun t ↦ t ^ ν)).switchingFunOfPair 0 0 0, toE1 1⟫ = 0 := by
    have hν0 : ν ≠ 0 := by linarith
    simp [section4Problem_switchingFun, Real.zero_rpow hν0]
  let t : ℝ := min (min T τ) (μ / 2)
  have ht_pos : 0 < t := lt_min (lt_min hT hτ) (half_pos hμ)
  have ht_le_T : t ≤ T := (min_le_left _ _).trans (min_le_left _ _)
  have ht_le_tau : t ≤ τ := (min_le_left _ _).trans (min_le_right _ _)
  have ht_le_mu : t ≤ μ / 2 := min_le_right _ _
  have hineq := hA3 0 h0_mem (toE1 1) he_mem h0_eq t ⟨ht_pos.le, ht_le_T⟩
    (by rw [sub_zero, abs_of_nonneg ht_pos.le]; exact ht_le_tau)
  simp only [section4Problem_switchingFun, inner_toE1, mul_one, sub_zero] at hineq
  have h00 : ((0 : W11Interval T 1) t) 0 = 0 := rfl
  change μ * |t| ^ (ν - 1) ≤ |((0 : W11Interval T 1) t) 0 + t ^ ν| at hineq
  rw [h00, zero_add, abs_of_nonneg ht_pos.le,
    abs_of_nonneg (Real.rpow_nonneg ht_pos.le ν)] at hineq
  have hpow : t ^ ν = t * t ^ (ν - 1) := by
    calc t ^ ν = t ^ (1 + (ν - 1)) := by ring_nf
      _ = t ^ (1 : ℝ) * t ^ (ν - 1) := Real.rpow_add ht_pos 1 (ν - 1)
      _ = t * t ^ (ν - 1) := by rw [Real.rpow_one]
  rw [hpow] at hineq
  have hrpow_pos : 0 < t ^ (ν - 1) := Real.rpow_pos_of_pos ht_pos (ν - 1)
  have hle : μ ≤ t := le_of_mul_le_mul_right hineq hrpow_pos
  linarith

/-- Peano Taylor limit at `0⁺`: if `β` is `ν`-times differentiable on `[0, T]` (`1 ≤ ν`) and
`β(0) = β'(0) = … = β^{(ν - 1)}(0) = 0`, then for every `1 ≤ j ≤ ν`,
`β^{(ν - j)}(t) / t^j → β^{(ν)}(0) / j!` as `t → 0⁺`. -/
private lemma tendsto_iteratedDerivWithin_div_pow {T : ℝ} (hT : 0 < T) (β : ℝ → ℝ)
    {ν : ℕ} (hν : 1 ≤ ν)
    (hβ_diff : ∀ k < ν,
      DifferentiableOn ℝ (iteratedDerivWithin k β (Icc (0 : ℝ) T)) (Icc (0 : ℝ) T))
    (hβ_zero : ∀ k < ν, iteratedDerivWithin k β (Icc (0 : ℝ) T) 0 = 0)
    {j : ℕ} (hj1 : 1 ≤ j) (hjν : j ≤ ν) :
    Tendsto (fun t ↦ iteratedDerivWithin (ν - j) β (Icc (0 : ℝ) T) t / t ^ j)
      (𝓝[>] 0)
      (𝓝 (iteratedDerivWithin ν β (Icc (0 : ℝ) T) 0 / (Nat.factorial j : ℝ))) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hj0 : j = 0
    · subst hj0
      have hk_lt : ν - 1 < ν := by omega
      let f : ℝ → ℝ := iteratedDerivWithin (ν - 1) β (Icc (0 : ℝ) T)
      have hf_diff : DifferentiableWithinAt ℝ f (Icc (0 : ℝ) T) 0 :=
        hβ_diff (ν - 1) hk_lt 0 (left_mem_Icc.mpr hT.le)
      have hf_has : HasDerivWithinAt f (derivWithin f (Icc (0 : ℝ) T) 0) (Icc (0 : ℝ) T) 0 :=
        hf_diff.hasDerivWithinAt
      have hderiv_eq : derivWithin f (Icc (0 : ℝ) T) 0 =
          iteratedDerivWithin ν β (Icc (0 : ℝ) T) 0 := by
        have hsucc : derivWithin f (Icc (0 : ℝ) T) 0 =
            iteratedDerivWithin (ν - 1 + 1) β (Icc (0 : ℝ) T) 0 := by
          rw [iteratedDerivWithin_succ]
        rw [hsucc, Nat.sub_add_cancel hν]
      have hf0 : f 0 = 0 := hβ_zero (ν - 1) hk_lt
      have htend : Tendsto (slope f 0) (𝓝[Icc (0 : ℝ) T \ {0}] 0)
          (𝓝 (iteratedDerivWithin ν β (Icc (0 : ℝ) T) 0)) := by
        rw [← hderiv_eq]
        exact hasDerivWithinAt_iff_tendsto_slope.mp hf_has
      have hsub_mem : Ioo (0 : ℝ) T ⊆ Icc (0 : ℝ) T \ {0} := fun t ht ↦
        ⟨⟨ht.1.le, ht.2.le⟩, ne_of_gt ht.1⟩
      have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) T \ {0}] 0 :=
        nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsGT hT) hsub_mem)
      have htend' := htend.mono_left hle_nhds
      have heq_ev : (fun t : ℝ ↦ f t / t ^ (0 + 1)) =ᶠ[𝓝[>] 0] slope f 0 := by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [slope_def_field, hf0, sub_zero, sub_zero, zero_add, pow_one]
      have hlim_eq : iteratedDerivWithin ν β (Icc (0 : ℝ) T) 0 / (Nat.factorial (0 + 1) : ℝ) =
          iteratedDerivWithin ν β (Icc (0 : ℝ) T) 0 := by
        norm_num
      rw [hlim_eq]
      exact htend'.congr' heq_ev.symm
    · have hj_ge1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
      have hj_le : j ≤ ν := by omega
      have hih := ih hj_ge1 hj_le
      let k : ℕ := ν - (j + 1)
      have hk_lt : k < ν := by omega
      have hk1 : k + 1 = ν - j := by omega
      let f : ℝ → ℝ := iteratedDerivWithin k β (Icc (0 : ℝ) T)
      let f₁ : ℝ → ℝ := iteratedDerivWithin (k + 1) β (Icc (0 : ℝ) T)
      have hf₁_eq : f₁ = derivWithin f (Icc (0 : ℝ) T) := iteratedDerivWithin_succ
      have hf_diff : DifferentiableOn ℝ f (Icc (0 : ℝ) T) := hβ_diff k hk_lt
      have hf0 : f 0 = 0 := hβ_zero k hk_lt
      let L : ℝ := iteratedDerivWithin ν β (Icc (0 : ℝ) T) 0 / (Nat.factorial j : ℝ)
      have hL_eq : iteratedDerivWithin ν β (Icc (0 : ℝ) T) 0 / (Nat.factorial (j + 1) : ℝ) =
          L / ((j : ℝ) + 1) := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        dsimp only [L]
        have hfac : (Nat.factorial j : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
        have hj1_ne : (j : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hfac, hj1_ne]
      rw [hL_eq]
      rw [← hk1] at hih
      rw [Metric.tendsto_nhdsWithin_nhds] at hih ⊢
      intro ε hε
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hih ε hε
      refine ⟨min δ₀ T, lt_min hδ₀_pos hT, fun t ht_mem hdist_t ↦ ?_⟩
      have ht_pos : 0 < t := ht_mem
      have ht_lt_δ₀ : t < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at hdist_t
        exact lt_of_lt_of_le hdist_t (min_le_left _ _)
      have ht_lt_T : t < T := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos] at hdist_t
        exact lt_of_lt_of_le hdist_t (min_le_right _ _)
      have hbounds : ∀ s ∈ Ioo (0 : ℝ) t, (L - ε) * s ^ j < f₁ s ∧ f₁ s < (L + ε) * s ^ j := by
        intro s hs
        have hs_dist : dist s 0 < δ₀ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
          exact hs.2.trans ht_lt_δ₀
        have hs_err := hδ₀ hs.1 hs_dist
        change dist (f₁ s / s ^ j) L < ε at hs_err
        rw [Real.dist_eq, abs_sub_lt_iff] at hs_err
        have hsj_pos : 0 < s ^ j := pow_pos hs.1 j
        constructor
        · have : L - ε < f₁ s / s ^ j := by linarith [hs_err.2]
          exact (lt_div_iff₀ hsj_pos).mp this
        · have : f₁ s / s ^ j < L + ε := by linarith [hs_err.1]
          exact (div_lt_iff₀ hsj_pos).mp this
      have hIcc_sub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_right ht_lt_T.le
      have hcont_f : ContinuousOn f (Icc (0 : ℝ) t) := hf_diff.continuousOn.mono hIcc_sub
      have hderiv_f : ∀ s ∈ Ioo (0 : ℝ) t, HasDerivAt f (f₁ s) s := by
        intro s hs
        have hs_nhds : Icc (0 : ℝ) T ∈ 𝓝 s :=
          Icc_mem_nhds hs.1 (hs.2.trans ht_lt_T)
        have hda : DifferentiableAt ℝ f s :=
          (hf_diff s (hIcc_sub (Ioo_subset_Icc_self hs))).differentiableAt hs_nhds
        rw [hf₁_eq, derivWithin_of_mem_nhds hs_nhds]
        exact hda.hasDerivAt
      have hjp1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      -- Lower bound via MVT on `h₁(s) = f(s) - ((L - ε) / (j + 1)) * s^(j + 1)`
      let h₁ : ℝ → ℝ := fun s ↦ f s - (L - ε) / ((j : ℝ) + 1) * s ^ (j + 1)
      have hh₁_cont : ContinuousOn h₁ (Icc (0 : ℝ) t) :=
        hcont_f.sub (continuousOn_const.mul ((continuous_pow (j + 1)).continuousOn))
      have hh₁_deriv : ∀ s ∈ Ioo (0 : ℝ) t,
          HasDerivAt h₁ (f₁ s - (L - ε) * s ^ j) s := fun s hs ↦ by
        have hpow : HasDerivAt (fun r : ℝ ↦ (L - ε) / ((j : ℝ) + 1) * r ^ (j + 1))
            ((L - ε) * s ^ j) s := by
          have hd := (hasDerivAt_pow (j + 1) s).const_mul ((L - ε) / ((j : ℝ) + 1))
          refine hd.congr_deriv ?_
          have hne : (j : ℝ) + 1 ≠ 0 := hjp1_pos.ne'
          push_cast
          field_simp [hne]
        exact (hderiv_f s hs).sub hpow
      obtain ⟨c₁, hc₁, hslope₁⟩ := exists_hasDerivAt_eq_slope h₁
        (fun s ↦ f₁ s - (L - ε) * s ^ j) ht_pos hh₁_cont hh₁_deriv
      have h₁_pos : 0 < f₁ c₁ - (L - ε) * c₁ ^ j := by
        linarith [(hbounds c₁ hc₁).1]
      have hh₁0 : h₁ 0 = 0 := by simp [h₁, hf0]
      have hh₁t_pos : 0 < h₁ t := by
        have hdiv : 0 < (h₁ t - h₁ 0) / (t - 0) := hslope₁ ▸ h₁_pos
        have := (div_pos_iff_of_pos_right (sub_pos.mpr ht_pos)).mp hdiv
        linarith [hh₁0]
      -- Upper bound via MVT on `h₂(s) = ((L + ε) / (j + 1)) * s^(j + 1) - f(s)`
      let h₂ : ℝ → ℝ := fun s ↦ (L + ε) / ((j : ℝ) + 1) * s ^ (j + 1) - f s
      have hh₂_cont : ContinuousOn h₂ (Icc (0 : ℝ) t) :=
        (continuousOn_const.mul ((continuous_pow (j + 1)).continuousOn)).sub hcont_f
      have hh₂_deriv : ∀ s ∈ Ioo (0 : ℝ) t,
          HasDerivAt h₂ ((L + ε) * s ^ j - f₁ s) s := fun s hs ↦ by
        have hpow : HasDerivAt (fun r : ℝ ↦ (L + ε) / ((j : ℝ) + 1) * r ^ (j + 1))
            ((L + ε) * s ^ j) s := by
          have hd := (hasDerivAt_pow (j + 1) s).const_mul ((L + ε) / ((j : ℝ) + 1))
          refine hd.congr_deriv ?_
          have hne : (j : ℝ) + 1 ≠ 0 := hjp1_pos.ne'
          push_cast
          field_simp [hne]
        exact hpow.sub (hderiv_f s hs)
      obtain ⟨c₂, hc₂, hslope₂⟩ := exists_hasDerivAt_eq_slope h₂
        (fun s ↦ (L + ε) * s ^ j - f₁ s) ht_pos hh₂_cont hh₂_deriv
      have h₂_pos : 0 < (L + ε) * c₂ ^ j - f₁ c₂ := by
        linarith [(hbounds c₂ hc₂).2]
      have hh₂0 : h₂ 0 = 0 := by simp [h₂, hf0]
      have hh₂t_pos : 0 < h₂ t := by
        have hdiv : 0 < (h₂ t - h₂ 0) / (t - 0) := hslope₂ ▸ h₂_pos
        have := (div_pos_iff_of_pos_right (sub_pos.mpr ht_pos)).mp hdiv
        linarith [hh₂0]
      have ht_pow_pos : 0 < t ^ (j + 1) := pow_pos ht_pos (j + 1)
      have hlow : L / ((j : ℝ) + 1) - ε / ((j : ℝ) + 1) < f t / t ^ (j + 1) := by
        have h1 : (L - ε) / ((j : ℝ) + 1) * t ^ (j + 1) < f t := by
          dsimp only [h₁] at hh₁t_pos; linarith
        have h2 : (L - ε) / ((j : ℝ) + 1) < f t / t ^ (j + 1) := (lt_div_iff₀ ht_pow_pos).mpr h1
        linarith [show (L - ε) / ((j : ℝ) + 1) = L / ((j : ℝ) + 1) - ε / ((j : ℝ) + 1) by ring]
      have hup : f t / t ^ (j + 1) < L / ((j : ℝ) + 1) + ε / ((j : ℝ) + 1) := by
        have h1 : f t < (L + ε) / ((j : ℝ) + 1) * t ^ (j + 1) := by
          dsimp only [h₂] at hh₂t_pos; linarith
        have h2 : f t / t ^ (j + 1) < (L + ε) / ((j : ℝ) + 1) := (div_lt_iff₀ ht_pow_pos).mpr h1
        linarith [show (L + ε) / ((j : ℝ) + 1) = L / ((j : ℝ) + 1) + ε / ((j : ℝ) + 1) by ring]
      have heps_le : ε / ((j : ℝ) + 1) ≤ ε :=
        div_le_self hε.le (by linarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j])
      change |f t / t ^ (j + 1) - L / ((j : ℝ) + 1)| < ε
      rw [abs_sub_lt_iff]
      constructor <;> linarith

/-- **General Section 4 Assumption 3 verification** (Section 4, lines 511–535):
for **any** $\nu$-times differentiable function $\beta : [0, T] \to \mathbb{R}$ ($\nu \ge 1$) with
$\beta(t) > 0$ for $t \in (0, T]$, $\beta(0) = \dots = \beta^{(\nu - 1)}(0) = 0$, and
$\beta^{(\nu)}(0) \neq 0$, the Section 4 problem satisfies Assumption 3 with exponent $\nu$. -/
theorem section4_assumption3_of_iteratedDerivWithin {ν : ℕ} (hν : 1 ≤ ν)
    (hβ_diff : ∀ k < ν,
      DifferentiableOn ℝ (iteratedDerivWithin k β (Icc (0 : ℝ) T)) (Icc (0 : ℝ) T))
    (hβ_pos : ∀ t ∈ Ioc (0 : ℝ) T, 0 < β t)
    (hβ_zero : ∀ k < ν, iteratedDerivWithin k β (Icc (0 : ℝ) T) 0 = 0)
    (hβ_top : iteratedDerivWithin ν β (Icc (0 : ℝ) T) 0 ≠ 0) :
    (section4Problem T hT α β).SatisfiesAssumption3
      ((section4Problem T hT α β).switchingFunOfPair 0 0) (ν : ℝ) := by
  have hβ0 : β 0 = 0 := by simpa [iteratedDerivWithin_zero] using hβ_zero 0 hν
  have hZ : (section4Problem T hT α β).switchingZeroSet
      ((section4Problem T hT α β).switchingFunOfPair 0 0) = {0} :=
    section4_switchingZeroSet_of_pos_on_Ioc hT α β hβ0 hβ_pos
  have htend := tendsto_iteratedDerivWithin_div_pow hT β hν hβ_diff hβ_zero hν le_rfl
  rw [Nat.sub_self, iteratedDerivWithin_zero] at htend
  let L : ℝ := iteratedDerivWithin ν β (Icc (0 : ℝ) T) 0 / (Nat.factorial ν : ℝ)
  have hL_ne : L ≠ 0 := div_ne_zero hβ_top (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ν))
  have hL_abs_pos : 0 < |L| := abs_pos.mpr hL_ne
  let μ : ℝ := |L| / 2
  have hμ_pos : 0 < μ := half_pos hL_abs_pos
  have htend_abs : Tendsto (fun t ↦ |β t / t ^ ν|) (𝓝[>] 0) (𝓝 |L|) := htend.abs
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend_abs μ hμ_pos
  let τ : ℝ := min T (δ / 2)
  have hτ_pos : 0 < τ := lt_min hT (half_pos hδ_pos)
  refine ⟨τ, hτ_pos, μ, hμ_pos, ?_⟩
  intro s hs e he hs0 t ht hts
  have hs_mem_Z : s ∈ (section4Problem T hT α β).switchingZeroSet
      ((section4Problem T hT α β).switchingFunOfPair 0 0) := ⟨hs, e, he, hs0⟩
  rw [hZ, mem_singleton_iff] at hs_mem_Z
  subst hs_mem_Z
  rw [section4Problem, polytopeEdgeDirs_unitControlSet, mem_insert_iff, mem_singleton_iff] at he
  simp only [section4Problem_switchingFun]
  have he_abs : ∀ r : ℝ, |⟪toE1 (0 + β t), e⟫| = |β t| := fun _ ↦ by
    rcases he with rfl | rfl
    · rw [zero_add, inner_toE1, mul_one]
    · rw [zero_add, inner_toE1, mul_neg, mul_one, abs_neg]
  change μ * |t - 0| ^ (ν : ℝ) ≤ |⟪toE1 (0 + β t), e⟫|
  rw [he_abs 0, sub_zero, abs_of_nonneg ht.1]
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · rw [Real.zero_rpow (Nat.cast_ne_zero.mpr (by omega)), mul_zero]
    exact abs_nonneg _
  · have ht_lt_δ : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      have ht_le_τ : t ≤ τ := by simpa [abs_of_pos ht_pos] using hts
      exact lt_of_le_of_lt (ht_le_τ.trans (min_le_right _ _)) (half_lt_self hδ_pos)
    have hdist_lt := hδ ht_pos ht_lt_δ
    change dist |β t / t ^ ν| |L| < μ at hdist_lt
    rw [Real.dist_eq, abs_sub_lt_iff] at hdist_lt
    have hμ_lt : μ < |β t / t ^ ν| := by dsimp only [μ] at hdist_lt ⊢; linarith [hdist_lt.2]
    rw [abs_div, abs_of_pos (pow_pos ht_pos ν)] at hμ_lt
    have hle : μ * t ^ ν ≤ |β t| := ((lt_div_iff₀ (pow_pos ht_pos ν)).mp hμ_lt).le
    simpa [Real.rpow_natCast] using hle

/-- **General Section 4 failure of Assumption 3 at exponent $\nu - 1$** (Section 4, lines
533–535): under the same hypotheses, Assumption 3 does **not** hold with exponent $\nu - 1$. -/
theorem section4_not_assumption3_pred_of_iteratedDerivWithin {ν : ℕ} (hν : 1 ≤ ν)
    (hβ_diff : ∀ k < ν,
      DifferentiableOn ℝ (iteratedDerivWithin k β (Icc (0 : ℝ) T)) (Icc (0 : ℝ) T))
    (hβ_pos : ∀ t ∈ Ioc (0 : ℝ) T, 0 < β t)
    (hβ_zero : ∀ k < ν, iteratedDerivWithin k β (Icc (0 : ℝ) T) 0 = 0) :
    ¬ (section4Problem T hT α β).SatisfiesAssumption3
      ((section4Problem T hT α β).switchingFunOfPair 0 0) ((ν : ℝ) - 1) := by
  rintro ⟨τ, hτ, μ, hμ, hA3⟩
  have hβ0 : β 0 = 0 := by simpa [iteratedDerivWithin_zero] using hβ_zero 0 hν
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.mpr hT.le
  have he_mem : toE1 1 ∈ Convex.polytopeEdgeDirs (section4Problem T hT α β).U := by
    rw [section4Problem, polytopeEdgeDirs_unitControlSet]; exact Or.inl rfl
  have h0_eq : ⟪(section4Problem T hT α β).switchingFunOfPair 0 0 0, toE1 1⟫ = 0 := by
    simp [section4Problem_switchingFun, hβ0]
  have htend := tendsto_iteratedDerivWithin_div_pow hT β hν hβ_diff hβ_zero hν le_rfl
  rw [Nat.sub_self, iteratedDerivWithin_zero] at htend
  have htend_mul : Tendsto (fun t : ℝ ↦ t * (β t / t ^ ν)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using h0.mul htend
  have hev_le : ∀ᶠ t in 𝓝[>] (0 : ℝ), μ ≤ t * (β t / t ^ ν) := by
    have hmem : Ioo (0 : ℝ) (min T τ) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (lt_min hT hτ)
    filter_upwards [hmem] with t ht
    have ht_pos : 0 < t := ht.1
    have ht_le_T : t ≤ T := (ht.2.le).trans (min_le_left _ _)
    have ht_le_τ : t ≤ τ := (ht.2.le).trans (min_le_right _ _)
    have hineq := hA3 0 h0_mem (toE1 1) he_mem h0_eq t ⟨ht_pos.le, ht_le_T⟩
      (by rw [sub_zero, abs_of_nonneg ht_pos.le]; exact ht_le_τ)
    simp only [section4Problem_switchingFun, inner_toE1, mul_one, sub_zero] at hineq
    have h00 : ((0 : W11Interval T 1) t) 0 = 0 := rfl
    change μ * |t| ^ ((ν : ℝ) - 1) ≤ |((0 : W11Interval T 1) t) 0 + β t| at hineq
    rw [h00, zero_add, abs_of_nonneg ht_pos.le,
      abs_of_pos (hβ_pos t ⟨ht_pos, ht_le_T⟩)] at hineq
    have hrpow : t ^ ((ν : ℝ) - 1) = (t : ℝ) ^ ν / t := by
      rw [← Real.rpow_natCast t ν, Real.rpow_sub ht_pos, Real.rpow_one]
    rw [hrpow] at hineq
    have hpow_pos : 0 < t ^ ν := pow_pos ht_pos ν
    have heq : t * (β t / t ^ ν) = β t / (t ^ ν / t) := by
      field_simp [ht_pos.ne', hpow_pos.ne']
    rw [heq]
    exact (le_div_iff₀ (div_pos hpow_pos ht_pos)).mpr (by linarith)
  exact (not_lt.mpr (ge_of_tendsto htend_mul hev_le)) hμ

/-- Convenience `ContDiffOn` version of `section4_assumption3_of_iteratedDerivWithin`. -/
theorem section4_assumption3_of_contDiffOn {ν : ℕ} (hν : 1 ≤ ν)
    (hβ_cd : ContDiffOn ℝ ν β (Icc (0 : ℝ) T))
    (hβ_pos : ∀ t ∈ Ioc (0 : ℝ) T, 0 < β t)
    (hβ_zero : ∀ k < ν, iteratedDerivWithin k β (Icc (0 : ℝ) T) 0 = 0)
    (hβ_top : iteratedDerivWithin ν β (Icc (0 : ℝ) T) 0 ≠ 0) :
    (section4Problem T hT α β).SatisfiesAssumption3
      ((section4Problem T hT α β).switchingFunOfPair 0 0) (ν : ℝ) :=
  section4_assumption3_of_iteratedDerivWithin hT α β hν
    (fun k hk ↦ hβ_cd.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk)
      (uniqueDiffOn_Icc hT))
    hβ_pos hβ_zero hβ_top

/-- Convenience `ContDiffOn` version of `section4_not_assumption3_pred_of_iteratedDerivWithin`. -/
theorem section4_not_assumption3_pred_of_contDiffOn {ν : ℕ} (hν : 1 ≤ ν)
    (hβ_cd : ContDiffOn ℝ ν β (Icc (0 : ℝ) T))
    (hβ_pos : ∀ t ∈ Ioc (0 : ℝ) T, 0 < β t)
    (hβ_zero : ∀ k < ν, iteratedDerivWithin k β (Icc (0 : ℝ) T) 0 = 0) :
    ¬ (section4Problem T hT α β).SatisfiesAssumption3
      ((section4Problem T hT α β).switchingFunOfPair 0 0) ((ν : ℝ) - 1) :=
  section4_not_assumption3_pred_of_iteratedDerivWithin hT α β hν
    (fun k hk ↦ hβ_cd.differentiableOn_iteratedDerivWithin (by exact_mod_cast hk)
      (uniqueDiffOn_Icc hT))
    hβ_pos hβ_zero

/-- Whenever `α` is differentiable on `ℝ` with continuous derivative satisfying `α'(x) ≥ 0` on
`[0, ∞)`, `β` is continuous and nonnegative on `[0, T]`, and `(0, 0, 0)` satisfies
Assumption 3 with `ν ≥ 1`, the Section 4 problem satisfies Assumption 2 with exponent `ν`
(Eq. `(10)` + Lemma 1, lines 535–539). -/
theorem section4_assumption2_of_assumption3
    (hα_diff : Differentiable ℝ α) (hα'_cont : Continuous (deriv α))
    (hα'_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ deriv α x)
    (hβ_cont : ContinuousOn β (Icc (0 : ℝ) T)) (hβ_nn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ β t)
    {ν : ℝ} (hν : 1 ≤ ν)
    (hA3 : (section4Problem T hT α β).SatisfiesAssumption3
      ((section4Problem T hT α β).switchingFunOfPair 0 0) ν) :
    let P := section4Problem T hT α β
    let σHat := P.switchingFunOfPair 0 0
    let uHat : AdmissibleControl T unitControlSet (P.switchingZeroSet σHat) :=
      AdmissibleControl.const T (P.switchingZeroSet σHat)
        (v := (0 : EuclideanSpace ℝ (Fin 1))) (by simp [unitControlSet])
    P.SatisfiesAssumption2 uHat ν := by
  intro P σHat uHat
  have hν_pos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  have hσCont : ContinuousOn σHat (Icc (0 : ℝ) T) := by
    have heq : ∀ t ∈ Icc (0 : ℝ) T, σHat t = toE1 (β t) := fun t _ ↦ by
      simp [σHat, P, section4Problem_switchingFun]
    have hcont : ContinuousOn (fun t ↦ toE1 (β t)) (Icc (0 : ℝ) T) :=
      e1Iso.symm.continuous.comp_continuousOn hβ_cont
    exact hcont.congr heq
  have hu_ae : uHat.rep =ᵐ[volume.restrict (Icc (0 : ℝ) T)] 0 :=
    AdmissibleControl.rep_mkOfFun_ae (T := T) (U := unitControlSet)
      (Z := P.switchingZeroSet σHat)
      (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) aestronglyMeasurable_const
      (Eventually.of_forall fun _ ↦ by simp [unitControlSet])
  have hopt : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      -σHat t ∈ VariationalAnalysis.convexNormalCone P.U (uHat.rep t) := by
    filter_upwards [hu_ae, ae_restrict_mem measurableSet_Icc] with t hut ht
    rw [hut, show P.U = unitControlSet from rfl]
    change -σHat t ∈ VariationalAnalysis.convexNormalCone unitControlSet 0
    rw [convexNormalCone_unitControlSet_zero]
    simp only [σHat, P, section4Problem_switchingFun]
    have h00 : ((0 : W11Interval T 1) t) 0 = 0 := rfl
    change (-toE1 (((0 : W11Interval T 1) t) 0 + β t)) 0 ≤ 0
    rw [h00, zero_add, ← toE1_neg, toE1_apply]
    linarith [hβ_nn t ht]
  obtain ⟨γ, hγ, hLbb⟩ := P.exists_pos_integral_switching_ge_l1_rpow
    isPolytope_unitControlSet nonempty_unitControlSet hν_pos hσCont hA3 uHat hopt
  refine ⟨hν, γ, hγ, 1, zero_lt_one, fun u _ ↦ ?_⟩
  let xu : W11Interval T 1 := section4State hT u
  have hxu_eq : ∀ t ∈ Icc (0 : ℝ) T, xu t = section4StateFun u.rep t := fun t ht ↦
    W11Interval.ofAC_apply_of_mem hT.le _ ht
  have hx0_cont : ContinuousOn (fun t ↦ xu t 0) (Icc (0 : ℝ) T) :=
    e1Iso.continuous.continuousOn.comp (xu.continuousOn hT.le) fun _ _ ↦ mem_univ _
  have hα'_int : IntervalIntegrable (fun s ↦ deriv α (xu s 0)) volume 0 T :=
    (hα'_cont.comp_continuousOn hx0_cont).intervalIntegrable_of_Icc hT.le
  let pFun : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ toE1 (∫ s in t..T, deriv α (xu s 0))
  have hp_ac : AbsolutelyContinuousOnInterval pFun 0 T := by
    have hac1 := hα'_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hsub_ac : AbsolutelyContinuousOnInterval
        (fun t ↦ (∫ s in (0 : ℝ)..T, deriv α (xu s 0)) -
          ∫ s in (0 : ℝ)..t, deriv α (xu s 0)) 0 T :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval.sub hac1
    have hp_congr : ∀ t ∈ uIcc (0 : ℝ) T,
        e1Iso.symm ((∫ s in (0 : ℝ)..T, deriv α (xu s 0)) -
          ∫ s in (0 : ℝ)..t, deriv α (xu s 0)) = pFun t := by
      intro t ht
      rw [uIcc_of_le hT.le] at ht
      have h1 := hα'_int.mono_set (uIcc_of_le hT.le ▸
        uIcc_subset_Icc (left_mem_Icc.mpr hT.le) ht)
      have h2 := hα'_int.mono_set (uIcc_of_le hT.le ▸
        uIcc_subset_Icc ht (right_mem_Icc.mpr hT.le))
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      change toE1 ((∫ s in (0 : ℝ)..T, deriv α (xu s 0)) -
        ∫ s in (0 : ℝ)..t, deriv α (xu s 0)) = toE1 (∫ s in t..T, deriv α (xu s 0))
      congr 1; linarith
    have hcomp := e1Iso.symm.lipschitzWith.comp_absolutelyContinuousOnInterval hsub_ac
    exact hcomp.congr fun t ht ↦ hp_congr t ht
  let pu : W11Interval T 1 := W11Interval.ofAC hT.le pFun hp_ac
  have hpu_eq : ∀ t ∈ Icc (0 : ℝ) T, pu t = pFun t :=
    fun t ht ↦ W11Interval.ofAC_apply_of_mem hT.le hp_ac ht
  have hIoo_sub : Ioo (0 : ℝ) T ⊆ Icc (0 : ℝ) T := Ioo_subset_Icc_self
  have hIoo_ae : (Ioo (0 : ℝ) T : Set ℝ) =ᵐ[volume] Icc (0 : ℝ) T := Ioo_ae_eq_Icc
  have hxu_ode : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      deriv xu t = P.dynamics t (xu t) (u.rep t) := by
    have hu_int_I : IntervalIntegrable (fun s ↦ u.rep s 0) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
      refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
        (e1Iso.continuous.comp_aestronglyMeasurable u.aestronglyMeasurable_rep) ?_
      filter_upwards [u.ae_mem_rep] with s hs
      rw [Real.norm_of_nonneg hs.1]
      exact hs.2
    have hFTC := IntervalIntegrable.ae_hasDerivAt_integral hu_int_I
    rw [← Measure.restrict_congr_set hIoo_ae]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      (ae_restrict_iff' measurableSet_Ioo).mpr (by
        filter_upwards [hFTC] with t hdt htIoo
        exact hdt (uIcc_of_le hT.le ▸ hIoo_sub htIoo) 0
          (uIcc_of_le hT.le ▸ left_mem_Icc.mpr hT.le))]
      with t ht hdt
    have heq_nhds : xu =ᶠ[𝓝 t] section4StateFun u.rep := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hxu_eq s (hIoo_sub hs)
    have hx_deriv : HasDerivAt (section4StateFun u.rep) (u.rep t) t := by
      have h1 : HasDerivAt (fun s ↦ toE1 (∫ r in (0 : ℝ)..s, u.rep r 0))
          (toE1 (u.rep t 0)) t :=
        e1Iso.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hdt
      refine h1.congr_deriv ?_
      ext i; fin_cases i; rfl
    rw [heq_nhds.deriv_eq, hx_deriv.deriv]
    simp [P, AffineControlProblem.dynamics_def, section4Problem]
  have hpu_ode : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) T),
      deriv pu t = -P.gradXHamiltonian t (xu t) (u.rep t) (pu t) := by
    rw [← Measure.restrict_congr_set hIoo_ae]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have heq_nhds : pu =ᶠ[𝓝 t]
        fun r ↦ toE1 ((∫ s in (0 : ℝ)..T, deriv α (xu s 0)) -
          ∫ s in (0 : ℝ)..r, deriv α (xu s 0)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
      have hr0T := hIoo_sub hr
      rw [hpu_eq r hr0T]
      have h1 := hα'_int.mono_set (uIcc_of_le hT.le ▸
        uIcc_subset_Icc (left_mem_Icc.mpr hT.le) hr0T)
      have h2 := hα'_int.mono_set (uIcc_of_le hT.le ▸
        uIcc_subset_Icc hr0T (right_mem_Icc.mpr hT.le))
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      change toE1 (∫ s in r..T, deriv α (xu s 0)) =
        toE1 ((∫ s in (0 : ℝ)..T, deriv α (xu s 0)) - ∫ s in (0 : ℝ)..r, deriv α (xu s 0))
      have hsub : (∫ s in r..T, deriv α (xu s 0)) =
          (∫ s in (0 : ℝ)..T, deriv α (xu s 0)) - ∫ s in (0 : ℝ)..r, deriv α (xu s 0) :=
        eq_sub_of_add_eq' hadd
      rw [hsub]
    have hcont_Ioo : ContinuousOn (fun s ↦ deriv α (xu s 0)) (Ioo (0 : ℝ) T) :=
      (hα'_cont.continuousOn.comp hx0_cont (fun _ _ ↦ mem_univ _)).mono hIoo_sub
    have hcont_at : ContinuousAt (fun s ↦ deriv α (xu s 0)) t :=
      hcont_Ioo.continuousAt (isOpen_Ioo.mem_nhds ht)
    have hmeas_at : StronglyMeasurableAtFilter (fun s ↦ deriv α (xu s 0)) (𝓝 t) volume :=
      ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hcont_Ioo t ht
    have hftc_p := intervalIntegral.integral_hasDerivAt_right
      (hα'_int.mono_set (uIcc_of_le hT.le ▸
        uIcc_subset_Icc (left_mem_Icc.mpr hT.le) (hIoo_sub ht)))
      hmeas_at hcont_at
    have hder_r : HasDerivAt
        (fun r ↦ toE1 ((∫ s in (0 : ℝ)..T, deriv α (xu s 0)) -
          ∫ s in (0 : ℝ)..r, deriv α (xu s 0))) (-toE1 (deriv α (xu t 0))) t := by
      have hsub := (hasDerivAt_const t (∫ s in (0 : ℝ)..T, deriv α (xu s 0))).sub hftc_p
      refine (e1Iso.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hsub).congr_deriv ?_
      ext i; fin_cases i; simp
    rw [heq_nhds.deriv_eq, hder_r.deriv,
      section4Problem_gradXHamiltonian hT α β t (xu t) (pu t) (u.rep t) (hα_diff _)]
  have hsol : P.IsStateAdjointSolution u xu pu := by
    refine ⟨hxu_ode, ?_, hpu_ode, ?_⟩
    · rw [hxu_eq 0 (left_mem_Icc.mpr hT.le)]
      simp [section4StateFun, P, section4Problem]
    · change pu T = P.gradL (xu T)
      rw [hpu_eq T (right_mem_Icc.mpr hT.le)]
      simp [pFun, AffineControlProblem.gradL_def, P, section4Problem]
  refine ⟨xu, pu, hsol, ?_⟩
  have hpos := section4_perturbation_inner_nonneg α hT hα'_nn hα'_cont u.rep
    u.aestronglyMeasurable_rep u.ae_mem_rep
  have hσu_ae : (fun t ↦ ⟪P.switchingFunOfPair xu pu t, u.rep t - uHat.rep t⟫) =ᵐ[
      volume.restrict (Icc (0 : ℝ) T)]
      fun t ↦ (∫ s in t..T, deriv α (∫ r in (0 : ℝ)..s, u.rep r 0)) * u.rep t 0 +
        ⟪σHat t, u.rep t - uHat.rep t⟫ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hu_ae] with t ht hut
    rw [section4Problem_switchingFun hT α β xu pu t, hpu_eq t ht]
    change ⟪toE1 (pFun t 0 + β t), u.rep t - uHat.rep t⟫ =
      (∫ s in t..T, deriv α (∫ r in (0 : ℝ)..s, u.rep r 0)) * u.rep t 0 +
        ⟪(section4Problem T hT α β).switchingFunOfPair 0 0 t, u.rep t - uHat.rep t⟫
    rw [section4Problem_switchingFun hT α β 0 0 t]
    have h00 : ((0 : W11Interval T 1) t) 0 = 0 := rfl
    change ⟪toE1 ((∫ s in t..T, deriv α (xu s 0)) + β t), u.rep t - uHat.rep t⟫ =
      (∫ s in t..T, deriv α (∫ r in (0 : ℝ)..s, u.rep r 0)) * u.rep t 0 +
        ⟪toE1 (((0 : W11Interval T 1) t) 0 + β t), u.rep t - uHat.rep t⟫
    rw [h00, zero_add]
    have hx_eq_rep : ∀ s ∈ Icc (0 : ℝ) T, xu s 0 = ∫ r in (0 : ℝ)..s, u.rep r 0 := fun s hs ↦ by
      rw [hxu_eq s hs]; rfl
    have hint_eq : (∫ s in t..T, deriv α (xu s 0)) =
        ∫ s in t..T, deriv α (∫ r in (0 : ℝ)..s, u.rep r 0) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le ht.2] at hs
        rw [hx_eq_rep s ⟨ht.1.trans hs.1, hs.2⟩]
    have hu0' : uHat.rep t = 0 := hut
    rw [hint_eq, hu0', sub_zero, PiLp.inner_apply, PiLp.inner_apply]
    simp only [toE1_apply, RCLike.inner_apply, conj_trivial, Fintype.sum_unique,
      Fin.default_eq_zero]
    ring
  have hσHat_int : IntegrableOn (fun t ↦ ⟪σHat t, u.rep t - uHat.rep t⟫) (Icc (0 : ℝ) T) := by
    obtain ⟨Mσ, hMσ⟩ := isCompact_Icc.exists_bound_of_continuousOn hσCont
    have hmeas : AEStronglyMeasurable (fun t ↦ ⟪σHat t, u.rep t - uHat.rep t⟫)
        (volume.restrict (Icc (0 : ℝ) T)) :=
      (continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 1))).comp_aestronglyMeasurable
        ((hσCont.aestronglyMeasurable measurableSet_Icc).prodMk
          (u.aestronglyMeasurable_rep.sub uHat.aestronglyMeasurable_rep))
    refine (integrableOn_const (C := max Mσ 0) (hs := measure_Icc_lt_top.ne)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, u.ae_mem_rep, hu_ae] with t ht htu hu0
    have hu0' : uHat.rep t = 0 := hu0
    rw [Real.norm_eq_abs, hu0', sub_zero]
    calc |⟪σHat t, u.rep t⟫| ≤ ‖σHat t‖ * ‖u.rep t‖ := abs_real_inner_le_norm _ _
      _ ≤ max Mσ 0 * 1 := by
          have hun : ‖u.rep t‖ ≤ 1 := by
            have heq : u.rep t = toE1 (u.rep t 0) := by ext i; fin_cases i; rfl
            rw [heq, norm_toE1, abs_of_nonneg htu.1]
            exact htu.2
          exact mul_le_mul ((hMσ t ht).trans (le_max_left Mσ 0)) hun (norm_nonneg _)
            (le_max_right Mσ 0)
      _ = max Mσ 0 := mul_one _
  change γ * l1Dist T u.rep uHat.rep ^ (ν + 1) ≤
    ∫ t in Icc (0 : ℝ) T, ⟪P.switchingFunOfPair xu pu t, u.rep t - uHat.rep t⟫
  have hint_rew :
      (∫ t in Icc (0 : ℝ) T, ⟪P.switchingFunOfPair xu pu t, u.rep t - uHat.rep t⟫) =
      (∫ t in Icc (0 : ℝ) T,
        (∫ s in t..T, deriv α (∫ r in (0 : ℝ)..s, u.rep r 0)) * u.rep t 0) +
      ∫ t in Icc (0 : ℝ) T, ⟪σHat t, u.rep t - uHat.rep t⟫ := by
    rw [integral_congr_ae hσu_ae, integral_add hpos.1 hσHat_int]
  rw [hint_rew]
  have h1 : γ * l1Dist T u.rep uHat.rep ^ (ν + 1) ≤
      ∫ t in Icc (0 : ℝ) T, ⟪σHat t, u.rep t - uHat.rep t⟫ := hLbb u
  have h2 : 0 ≤ ∫ t in Icc (0 : ℝ) T,
      (∫ s in t..T, deriv α (∫ r in (0 : ℝ)..s, u.rep r 0)) * u.rep t 0 := hpos.2
  linarith

/-- Full general Section 4 verification of Assumption 2 (lines 509–539) for any
$\nu$-times differentiable $\beta : [0, T] \to \mathbb{R}$ ($\nu \ge 1$) with $\beta(t) > 0$ on
$(0, T]$, $\beta(0) = \dots = \beta^{(\nu - 1)}(0) = 0$, and $\beta^{(\nu)}(0) \neq 0$. -/
theorem section4_assumption2_of_iteratedDerivWithin
    (hα_diff : Differentiable ℝ α) (hα'_cont : Continuous (deriv α))
    (hα'_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ deriv α x)
    {ν : ℕ} (hν : 1 ≤ ν)
    (hβ_diff : ∀ k < ν,
      DifferentiableOn ℝ (iteratedDerivWithin k β (Icc (0 : ℝ) T)) (Icc (0 : ℝ) T))
    (hβ_pos : ∀ t ∈ Ioc (0 : ℝ) T, 0 < β t)
    (hβ_zero : ∀ k < ν, iteratedDerivWithin k β (Icc (0 : ℝ) T) 0 = 0)
    (hβ_top : iteratedDerivWithin ν β (Icc (0 : ℝ) T) 0 ≠ 0) :
    let P := section4Problem T hT α β
    let σHat := P.switchingFunOfPair 0 0
    let uHat : AdmissibleControl T unitControlSet (P.switchingZeroSet σHat) :=
      AdmissibleControl.const T (P.switchingZeroSet σHat)
        (v := (0 : EuclideanSpace ℝ (Fin 1))) (by simp [unitControlSet])
    P.SatisfiesAssumption2 uHat (ν : ℝ) := by
  have hβ0 : β 0 = 0 := by simpa [iteratedDerivWithin_zero] using hβ_zero 0 hν
  have hβ_cont : ContinuousOn β (Icc (0 : ℝ) T) := by
    simpa [iteratedDerivWithin_zero] using (hβ_diff 0 hν).continuousOn
  have hβ_nn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ β t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · rw [hβ0]
    · exact (hβ_pos t ⟨ht0, ht.2⟩).le
  have hA3 := section4_assumption3_of_iteratedDerivWithin hT α β hν hβ_diff hβ_pos hβ_zero hβ_top
  exact section4_assumption2_of_assumption3 hT α β hα_diff hα'_cont hα'_nn hβ_cont hβ_nn
    (by exact_mod_cast hν) hA3

end GeneralSection4

section GaussianWitness

/-- Non-quadratic cost $\alpha(x) = 1 - e^{-x^2}$ from Section 4 (line 511), which is $C^\infty$
with globally Lipschitz derivative on all of $\mathbb{R}$. -/
@[nolint defsWithUnderscore]
def gaussianAlpha (x : ℝ) : ℝ := 1 - Real.exp (-(x ^ 2))

theorem gaussianAlpha_def (x : ℝ) : gaussianAlpha x = 1 - Real.exp (-(x ^ 2)) := by
  unfold gaussianAlpha; rfl

theorem gaussianAlpha_deriv (x : ℝ) :
    HasDerivAt gaussianAlpha (2 * x * Real.exp (-(x ^ 2))) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ -(y ^ 2)) (-(2 * x)) x :=
    ((hasDerivAt_pow 2 x).neg).congr_deriv (by ring)
  exact ((hasDerivAt_const x (1 : ℝ)).sub h1.exp).congr_deriv (by ring)

theorem gaussianAlpha_differentiable : Differentiable ℝ gaussianAlpha := fun x ↦
  (gaussianAlpha_deriv x).differentiableAt

theorem gaussianAlpha_deriv_eq (x : ℝ) :
    deriv gaussianAlpha x = 2 * x * Real.exp (-(x ^ 2)) :=
  (gaussianAlpha_deriv x).deriv

theorem gaussianAlpha_deriv2 (x : ℝ) :
    HasDerivAt (deriv gaussianAlpha) ((2 - 4 * x ^ 2) * Real.exp (-(x ^ 2))) x := by
  have heq : deriv gaussianAlpha = fun y ↦ 2 * y * Real.exp (-(y ^ 2)) :=
    funext gaussianAlpha_deriv_eq
  rw [heq]
  have h1 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by simpa using (hasDerivAt_id x).const_mul 2
  have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-(y ^ 2))) (-(2 * x) * Real.exp (-(x ^ 2))) x := by
    have hsq : HasDerivAt (fun y : ℝ ↦ -(y ^ 2)) (-(2 * x)) x := by
      have hsq0 := (hasDerivAt_pow 2 x).neg
      refine hsq0.congr_deriv ?_
      ring
    simpa only [mul_comm] using hsq.exp
  convert h1.mul h2 using 1
  ring

/-- Global bound `|deriv gaussianAlpha x| ≤ 2` on `ℝ`. -/
theorem abs_deriv_gaussianAlpha_le (x : ℝ) : |deriv gaussianAlpha x| ≤ 2 := by
  rw [gaussianAlpha_deriv_eq, abs_mul, abs_mul, abs_of_pos two_pos,
    abs_of_pos (Real.exp_pos _)]
  have hexp_le1 : Real.exp (-(x ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [sq_nonneg x])
  rcases le_or_gt |x| 1 with hx1 | hx1
  · nlinarith [Real.exp_pos (-(x ^ 2)), abs_nonneg x]
  · have hx_lt_sq : |x| ≤ x ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg x]
    have h1x2 : 1 + x ^ 2 ≤ Real.exp (x ^ 2) := by linarith [Real.add_one_le_exp (x ^ 2)]
    have hexp_inv : Real.exp (-(x ^ 2)) = (Real.exp (x ^ 2))⁻¹ := Real.exp_neg _
    have hexp_pos : 0 < Real.exp (x ^ 2) := Real.exp_pos _
    rw [hexp_inv, mul_inv_le_iff₀ hexp_pos]
    nlinarith [sq_nonneg x]

/-- Global second-derivative bound `|(2 - 4x²) exp(-x²)| ≤ 4` on `ℝ`. -/
theorem abs_deriv2_gaussianAlpha_le (x : ℝ) :
    |(2 - 4 * x ^ 2) * Real.exp (-(x ^ 2))| ≤ 4 := by
  rw [abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]
  have h1 : |2 - 4 * x ^ 2| ≤ 4 + 4 * x ^ 2 := by
    rw [abs_le]; constructor <;> linarith [sq_nonneg x]
  have h2 : 1 + x ^ 2 ≤ Real.exp (x ^ 2) := by linarith [Real.add_one_le_exp (x ^ 2)]
  nlinarith

/-- Concrete Section 4 example with $T = 1$, $\alpha(x) = 1 - e^{-x^2}$, and $\beta(t) = t^2$
($\nu = 2$). -/
@[nolint defsWithUnderscore]
def gaussianExampleProblem : AffineControlProblem 1 1 :=
  section4Problem 1 zero_lt_one gaussianAlpha (fun t ↦ t ^ 2)

theorem gaussianExampleProblem_def :
    gaussianExampleProblem = section4Problem 1 zero_lt_one gaussianAlpha (fun t ↦ t ^ 2) := by
  unfold gaussianExampleProblem; rfl

/-- `gaussianExampleProblem` satisfies **all of Assumption 1 globally** with constant `L = 4`,
`M = 1` (Section 4, line 511; Theorem 2.1 hypothesis). -/
theorem gaussianExample_satisfiesAssumption1 : gaussianExampleProblem.SatisfiesAssumption1 := by
  refine ⟨isPolytope_unitControlSet, nonempty_unitControlSet, 4, by norm_num, 1, by norm_num, ?_⟩
  have hα_lip : ∀ x₁ x₂ : ℝ, |gaussianAlpha x₁ - gaussianAlpha x₂| ≤ 4 * |x₁ - x₂| := by
    intro x₁ x₂
    have hlip := convex_univ.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (C := (4 : ℝ≥0))
      (fun x _ ↦ (gaussianAlpha_deriv x).hasDerivWithinAt)
      (fun x _ ↦ by
        change ‖2 * x * Real.exp (-(x ^ 2))‖₊ ≤ (4 : ℝ≥0)
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, ← gaussianAlpha_deriv_eq]
        exact (abs_deriv_gaussianAlpha_le x).trans (by norm_num))
    simpa [Real.dist_eq] using
      (lipschitzOnWith_iff_dist_le_mul.mp hlip) x₁ (mem_univ _) x₂ (mem_univ _)
  have hα'_lip : ∀ x₁ x₂ : ℝ,
      |deriv gaussianAlpha x₁ - deriv gaussianAlpha x₂| ≤ 4 * |x₁ - x₂| := by
    intro x₁ x₂
    have hlip := convex_univ.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (C := (4 : ℝ≥0))
      (fun x _ ↦ (gaussianAlpha_deriv2 x).hasDerivWithinAt)
      (fun x _ ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
        exact abs_deriv2_gaussianAlpha_le x)
    simpa [Real.dist_eq] using
      (lipschitzOnWith_iff_dist_le_mul.mp hlip) x₁ (mem_univ _) x₂ (mem_univ _)
  have hβ_cont : Continuous (fun t : ℝ ↦ toE1 (t ^ 2)) :=
    e1Iso.symm.continuous.comp (continuous_pow 2)
  have hw_diff : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ gaussianAlpha (y 0)) :=
    gaussianAlpha_differentiable.comp (e1Iso : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).differentiable
  have hw_grad_eq : ∀ y : EuclideanSpace ℝ (Fin 1),
      gradient (fun z : EuclideanSpace ℝ (Fin 1) ↦ gaussianAlpha (z 0)) y =
        toE1 (deriv gaussianAlpha (y 0)) := by
    intro y
    have hproj : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0)
        (e1Iso : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) y :=
      (e1Iso : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
    have hfd := (gaussianAlpha_differentiable (y 0)).hasDerivAt.hasFDerivAt.comp y hproj
    have hg : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ gaussianAlpha (z 0))
        (toE1 (deriv gaussianAlpha (y 0))) y := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine hfd.congr_fderiv ?_
      ext z
      rw [InnerProductSpace.toDual_apply_apply]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        smul_eq_mul]
      rw [show z = toE1 (z 0) from by ext i; fin_cases i; rfl, inner_toE1]
      exact mul_comm _ _
    exact hg.gradient
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact aestronglyMeasurable_const
  · intro _; exact aestronglyMeasurable_const
  · intro _; exact aestronglyMeasurable_const
  · intro _; exact hβ_cont.aestronglyMeasurable
  · intro t ht
    refine ⟨by simp [gaussianExampleProblem, section4Problem],
      by simp [gaussianExampleProblem, section4Problem],
      by simp [gaussianExampleProblem, section4Problem, gaussianAlpha], ?_⟩
    change ‖toE1 (t ^ 2)‖ ≤ 1
    rw [norm_toE1, abs_of_nonneg (sq_nonneg t)]
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t ≤ 1 := ht.2
    nlinarith
  · intro _ _
    refine ⟨differentiable_const _, differentiable_const _, hw_diff, differentiable_const _⟩
  · exact differentiable_const _
  · intro _ _ x₁ x₂
    have hx0 : |x₁ 0 - x₂ 0| ≤ ‖x₁ - x₂‖ := by
      have heq : x₁ - x₂ = toE1 (x₁ 0 - x₂ 0) := by ext i; fin_cases i; simp
      conv_rhs => rw [heq, norm_toE1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [gaussianExampleProblem, section4Problem, sub_self, norm_zero]
      positivity
    · simp only [gaussianExampleProblem, section4Problem, sub_self, norm_zero]
      positivity
    · change |gaussianAlpha (x₁ 0) - gaussianAlpha (x₂ 0)| ≤ 4 * ‖x₁ - x₂‖
      exact (hα_lip _ _).trans (mul_le_mul_of_nonneg_left hx0 (by norm_num))
    · simp only [gaussianExampleProblem, section4Problem, sub_self, norm_zero]
      positivity
    · change ‖fderiv ℝ (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) x₁ -
          fderiv ℝ (fun _ ↦ (0 : EuclideanSpace ℝ (Fin 1))) x₂‖ ≤ 4 * ‖x₁ - x₂‖
      simp only [fderiv_fun_const, Pi.zero_apply, sub_self, norm_zero]; positivity
    · change ‖fderiv ℝ (fun _ ↦
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x₁ -
          fderiv ℝ (fun _ ↦
            ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x₂‖ ≤ 4 * ‖x₁ - x₂‖
      simp only [fderiv_fun_const, Pi.zero_apply, sub_self, norm_zero]; positivity
    · change ‖gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ gaussianAlpha (y 0)) x₁ -
          gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ gaussianAlpha (y 0)) x₂‖ ≤ 4 * ‖x₁ - x₂‖
      rw [hw_grad_eq x₁, hw_grad_eq x₂, ← toE1_sub, norm_toE1]
      exact (hα'_lip _ _).trans (mul_le_mul_of_nonneg_left hx0 (by norm_num))
    · change ‖fderiv ℝ (fun _ ↦ toE1 (_ ^ 2)) x₁ - fderiv ℝ (fun _ ↦ toE1 (_ ^ 2)) x₂‖ ≤
          4 * ‖x₁ - x₂‖
      simp only [fderiv_fun_const, Pi.zero_apply, sub_self, norm_zero]
      exact mul_nonneg (by norm_num) (norm_nonneg _)
  · intro _ _
    simp only [gaussianExampleProblem, section4Problem, sub_self, abs_zero,
      AffineControlProblem.gradL_def]
    change 0 ≤ 4 * ‖_ - _‖ ∧ ‖gradient (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) _ -
      gradient (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) _‖ ≤ 4 * ‖_ - _‖
    simp only [gradient_fun_const', sub_self, norm_zero]
    exact ⟨mul_nonneg (by norm_num) (norm_nonneg _), mul_nonneg (by norm_num) (norm_nonneg _)⟩

/-- **Joint intended-domain non-vacuity witness for Theorem 2.1**:
for `gaussianExampleProblem` ($T = 1$, $U = [0, 1]$, $\alpha(x) = 1 - e^{-x^2}$, $\beta(t) = t^2$),
the reference solution $(\hat x, \hat p, \hat u) = (0, 0, 0)$ satisfies **all** hypotheses of
Theorem 2.1 jointly with $\nu = 2$:
1. `SatisfiesAssumption1` (globally on $\mathbb{R}$),
2. `0 ∈ optimalityMap (0, 0, 0)`,
3. continuity of $\hat\sigma$ on $[0, 1]$,
4. `SatisfiesAssumption2 uHat 2`,
5. `SatisfiesAssumption3 σHat 2` (and failure at exponent $\nu - 1 = 1$),

and Theorem 2.1 yields `VariationalAnalysis.IsHolderStronglyMetricallySubregularAt` at exponent
$1 / 4 = 1 / 2^2$. -/
theorem gaussianExample_joint_theorem1_witness :
    let P := gaussianExampleProblem
    let σHat := P.switchingFunOfPair 0 0
    let hZfin := P.finite_switchingZeroSet (ν := (2 : ℝ))
      gaussianExample_satisfiesAssumption1.polytope_U
      (by
        have hA3_rpow :
            (section4Problem 1 zero_lt_one gaussianAlpha
              (fun t : ℝ ↦ t ^ (2 : ℝ))).SatisfiesAssumption3
              ((section4Problem 1 zero_lt_one gaussianAlpha
                (fun t : ℝ ↦ t ^ (2 : ℝ))).switchingFunOfPair 0 0) (2 : ℝ) :=
          section4_polyBeta_assumption3 zero_lt_one (by norm_num) gaussianAlpha
        have heq_fn : (fun t : ℝ ↦ t ^ (2 : ℝ)) = fun t : ℝ ↦ t ^ 2 := funext Real.rpow_two
        change
          (section4Problem 1 zero_lt_one gaussianAlpha (fun t : ℝ ↦ t ^ 2)).SatisfiesAssumption3
            ((section4Problem 1 zero_lt_one gaussianAlpha
              (fun t : ℝ ↦ t ^ 2)).switchingFunOfPair 0 0) 2
        rwa [← heq_fn])
    let _ : MetricSpace (StateAdjointControl P.T 1 1 P.U (P.switchingZeroSet σHat)) :=
      metricSpaceStateAdjointControl P.hT hZfin.isCompact (P.switchingZeroSet_subset_Icc σHat)
        (hZfin.measure_zero volume)
    let uHat : AdmissibleControl P.T P.U (P.switchingZeroSet σHat) :=
      AdmissibleControl.const P.T (P.switchingZeroSet σHat)
        (v := (0 : EuclideanSpace ℝ (Fin 1)))
        (by simp [P, gaussianExampleProblem, section4Problem, unitControlSet])
    (P.SatisfiesAssumption1 ∧
      (0 : ResidualSpace P.T 1 1) ∈ P.optimalityMap ⟨0, 0, uHat⟩ ∧
      ContinuousOn σHat (Icc (0 : ℝ) P.T) ∧
      P.SatisfiesAssumption2 uHat 2 ∧
      P.SatisfiesAssumption3 σHat 2 ∧
      ¬ P.SatisfiesAssumption3 σHat 1 ∧
      VariationalAnalysis.IsHolderStronglyMetricallySubregularAt
        P.optimalityMap ⟨0, 0, uHat⟩ (0 : ResidualSpace P.T 1 1) (1 / (2 : ℝ) ^ 2)) := by
  intro P σHat hZfin _ uHat
  have hA1 : P.SatisfiesAssumption1 := gaussianExample_satisfiesAssumption1
  have hβ_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ t ^ 2 := fun _ _ ↦ sq_nonneg _
  have hα_diff0 : DifferentiableAt ℝ gaussianAlpha 0 := gaussianAlpha_differentiable 0
  have hα_deriv0 : deriv gaussianAlpha 0 = 0 := by simp [gaussianAlpha_deriv_eq]
  have hRef : (0 : ResidualSpace P.T 1 1) ∈ P.optimalityMap ⟨0, 0, uHat⟩ :=
    section4_zero_mem_optimalityMap zero_lt_one gaussianAlpha (fun t ↦ t ^ 2)
      hα_diff0 hα_deriv0 hβ_nn
  have hσCont : ContinuousOn σHat (Icc (0 : ℝ) P.T) := by
    have heq : ∀ t ∈ Icc (0 : ℝ) 1, σHat t = toE1 (t ^ 2) := fun t _ ↦ by
      simp [σHat, P, gaussianExampleProblem, section4Problem_switchingFun]
    exact (e1Iso.symm.continuous.comp (continuous_pow 2)).continuousOn.congr heq
  have hα'_cont : Continuous (deriv gaussianAlpha) := by
    have heq : deriv gaussianAlpha = fun x ↦ 2 * x * Real.exp (-(x ^ 2)) :=
      funext gaussianAlpha_deriv_eq
    rw [heq]
    fun_prop
  have hα'_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ deriv gaussianAlpha x := fun x hx ↦ by
    rw [gaussianAlpha_deriv_eq]
    exact mul_nonneg (mul_nonneg two_pos.le hx) (Real.exp_pos _).le
  have hA3 : P.SatisfiesAssumption3 σHat 2 := by
    have hA3_rpow :
        (section4Problem 1 zero_lt_one gaussianAlpha
          (fun t : ℝ ↦ t ^ (2 : ℝ))).SatisfiesAssumption3
          ((section4Problem 1 zero_lt_one gaussianAlpha
            (fun t : ℝ ↦ t ^ (2 : ℝ))).switchingFunOfPair 0 0) (2 : ℝ) :=
      section4_polyBeta_assumption3 zero_lt_one (by norm_num) gaussianAlpha
    have heq_fn : (fun t : ℝ ↦ t ^ (2 : ℝ)) = fun t : ℝ ↦ t ^ 2 := funext Real.rpow_two
    change
      (section4Problem 1 zero_lt_one gaussianAlpha (fun t : ℝ ↦ t ^ 2)).SatisfiesAssumption3
        ((section4Problem 1 zero_lt_one gaussianAlpha
          (fun t : ℝ ↦ t ^ 2)).switchingFunOfPair 0 0) 2
    rwa [← heq_fn]
  have hNotA3 : ¬ P.SatisfiesAssumption3 σHat 1 := by
    have hNotA3_rpow := section4_polyBeta_not_assumption3_pred zero_lt_one
      (ν := (2 : ℝ)) (by norm_num) gaussianAlpha
    have heq_fn : (fun t : ℝ ↦ t ^ (2 : ℝ)) = fun t : ℝ ↦ t ^ 2 := funext Real.rpow_two
    change
      ¬ (section4Problem 1 zero_lt_one gaussianAlpha (fun t : ℝ ↦ t ^ 2)).SatisfiesAssumption3
        ((section4Problem 1 zero_lt_one gaussianAlpha
          (fun t : ℝ ↦ t ^ 2)).switchingFunOfPair 0 0) 1
    rw [← heq_fn]
    convert hNotA3_rpow using 1
    norm_num
  have hA2 : P.SatisfiesAssumption2 uHat 2 :=
    section4_assumption2_of_assumption3 zero_lt_one gaussianAlpha (fun t ↦ t ^ 2)
      gaussianAlpha_differentiable hα'_cont hα'_nn (continuous_pow 2).continuousOn hβ_nn
      (ν := (2 : ℝ)) (by norm_num) (by
        have hA3_rpow :
            (section4Problem 1 zero_lt_one gaussianAlpha
              (fun t : ℝ ↦ t ^ (2 : ℝ))).SatisfiesAssumption3
              ((section4Problem 1 zero_lt_one gaussianAlpha
                (fun t : ℝ ↦ t ^ (2 : ℝ))).switchingFunOfPair 0 0) (2 : ℝ) :=
          section4_polyBeta_assumption3 zero_lt_one (by norm_num) gaussianAlpha
        have heq_fn : (fun t : ℝ ↦ t ^ (2 : ℝ)) = fun t : ℝ ↦ t ^ 2 := funext Real.rpow_two
        rwa [← heq_fn])
  have hT1 := P.isHolderStronglyMetricallySubregularAt_optimalityMap hA1 hRef hσCont hA2 hA3
  exact ⟨hA1, hRef, hσCont, hA2, hA3, hNotA3, hT1⟩

end GaussianWitness

end Example

end Papers.arxiv_2511_14459

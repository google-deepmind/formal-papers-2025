module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2503_07134.HybridMultiprocessSetup
public import Papers.arxiv_2503_07134.MultiprocessDefs
public import Papers.arxiv_2503_07134.Partitions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import Papers.arxiv_2503_07134.MultiprocessArrow
import Papers.arxiv_2503_07134.Multiprocesses

/-!
# Hybrid Investment Multiprocess: Cases (a) and (b)

This module formalizes Cases `(a)` (`x₀ ≥ 1`) and `(b)` (`0 < x₀ < 1`, `T < T_crit`) — as well as
the PMP and admissibility statements for `(y_*, v_*, B_*)` across `T ≤ T_crit` — of the hybrid
investment multiprocess example (`AbschnittBeispielhybrid`, `2-2-PMP.tex:117-138`, and
`AbschnittBeispielhybrid1`, `2-4-Arrow.tex:63-68`) of Nico Tauchnitz's monograph *Optimal control
problems with free right end point* (`arXiv:2503.07134v1`) under standard Lean axioms.

## Main declarations

* `hybridStateA`, `hybridCtrlA`, `hybridAdjointA`, `hybridCaseA_admissible`,
  `hybridCaseA_objective`, `hybridCaseA_pmp`, `hybridCaseA_arrow_sufficient`,
  `hybridCaseA_arrow_fails_at_one`: Case `(a)` admissibility, objective value, PMP verification,
  Arrow sufficiency for `x₀ > 1`, and Arrow failure for `x₀ = 1`.
* `hybridStateB`, `hybridCtrlB`, `hybridAdjointB`, `hybridCaseBD_admissible`,
  `hybridCaseBD_objective`, `hybridCaseBD_pmp`, `hybridCaseB_arrow_sufficient`: candidate
  `(y_*, v_*, B_*)`, objective identity, PMP verification for `T ≤ T_crit`, and Arrow sufficiency in
  Case `(b)`.

## Source correspondence

* `2-2-PMP.tex` (`AbschnittBeispielhybrid`, lines 117–138).
* `2-4-Arrow.tex` (`AbschnittBeispielhybrid1`, lines 63–68).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2503_07134

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

/-! ### Case (a): `x₀ ≥ 1` -/

section CaseA

/-- Case `(a)` candidate trajectory `x_*(t)` (`2-2-PMP.tex:120-121`). -/
noncomputable def hybridStateA (T x₀ t : ℝ) : ℝ :=
  if t < hybridTau1 T then x₀ * Real.exp t else x₀ * Real.exp (hybridTau1 T)

/-- Case `(a)` candidate control `u_*(t)` (`2-2-PMP.tex:122-123`). -/
noncomputable def hybridCtrlA (T t : ℝ) : ℝ :=
  if t < hybridTau1 T then 1 else 0

/-- Case `(a)` adjoint trajectory `p(t)` solving `ṗ = -((p-1)u_* + 1)` with `p(T) = 0`. -/
noncomputable def hybridAdjointA (T t : ℝ) : ℝ :=
  if t < hybridTau1 T then Real.exp (hybridTau1 T - t) else T - t

theorem hybridCaseA_admissible {α T x₀ : ℝ} (h1T : 1 < T) (_hx₀ : 0 < x₀) :
    (hybridInvestmentProblem α T x₀).IsAdmissible (hybridStateA T x₀)
      (fun _ ↦ hybridCtrlA T) (constMode0Partition T (zero_lt_one.trans h1T)) := by
  have h0τ : 0 < hybridTau1 T := by rw [hybridTau1_apply]; linarith
  have hτT : hybridTau1 T < T := by rw [hybridTau1_apply]; linarith
  have hT : 0 < T := zero_lt_one.trans h1T
  erw [MultiprocessProblem.isAdmissible_iff]
  refine ⟨hT, ?_, fun s ↦ ⟨?_, fun t _ ↦ ?_⟩, ?_, fun t ht ↦ ?_⟩
  · refine hybridIsPiecewiseC1On_splice2 h0τ hτT
      (continuous_const.mul Real.continuous_exp).continuousOn
      continuousOn_const ((contDiff_const.mul Real.contDiff_exp).contDiffOn)
      contDiffOn_const (by simp)
  · exact hybridIsPiecewiseContinuousOn_step2 h0τ hτT
  · rw [hybridInvestmentProblem_U]
    dsimp only [hybridCtrlA]
    split_ifs <;> simp [zero_le_one]
  · simp [hybridStateA, hybridInvestmentProblem_x₀, hybridInvestmentProblem_t₀, ite_eq_left h0τ]
  · have hd1 : ∀ u ∈ Icc 0 (hybridTau1 T),
        HasDerivAt (fun s : ℝ ↦ x₀ * Real.exp s) (x₀ * Real.exp u) u := fun u _ ↦
      (Real.hasDerivAt_exp u).const_mul x₀
    have hd2 : ∀ u ∈ Icc (hybridTau1 T) T,
        HasDerivAt (fun _ : ℝ ↦ x₀ * Real.exp (hybridTau1 T)) 0 u := fun u _ ↦
      hasDerivAt_const u _
    have hpw : pwDeriv (hybridStateA T x₀) T t =
        if t < hybridTau1 T then x₀ * Real.exp t else 0 :=
      hybridPwDeriv_splice2 h0τ hτT hd1 hd2 ht
    erw [partitionCompose_apply_of_mem _ _
      (show t ∈ (constMode0Partition T hT).part 0 from ht)]
    rw [hybridInvestmentProblem_φ]
    dsimp [hybridStateA, hybridCtrlA] at hpw ⊢
    rw [hybridInvestmentProblem_t₁, hpw]
    split_ifs <;> ring

theorem hybridCaseA_objective {α T x₀ : ℝ} (h1T : 1 < T) :
    (hybridInvestmentProblem α T x₀).objective (hybridStateA T x₀)
      (fun _ ↦ hybridCtrlA T) (constMode0Partition T (zero_lt_one.trans h1T)) =
        -(x₀ * Real.exp (hybridTau1 T)) := by
  have h0τ : 0 < hybridTau1 T := by rw [hybridTau1_apply]; linarith
  have hτT : hybridTau1 T < T := by rw [hybridTau1_apply]; linarith
  have hT : 0 < T := zero_lt_one.trans h1T
  erw [MultiprocessProblem.objective_apply]
  change (∫ t in (0 : ℝ)..T, partitionCompose (constMode0Partition T hT)
    (hybridInvestmentProblem α T x₀).f t (hybridStateA T x₀ t) (fun _ ↦ hybridCtrlA T t)) =
      -(x₀ * Real.exp (hybridTau1 T))
  have heq : EqOn
      (fun t ↦ partitionCompose (constMode0Partition T hT) (hybridInvestmentProblem α T x₀).f
        t (hybridStateA T x₀ t) (fun _ ↦ hybridCtrlA T t))
      (fun t ↦ if t < hybridTau1 T then 0 else -(x₀ * Real.exp (hybridTau1 T)))
      (Icc 0 T) := by
    intro t ht
    dsimp only
    rw [partitionCompose_apply_of_mem _ _
      (show t ∈ (constMode0Partition T hT).part 0 from ht), hybridInvestmentProblem_f]
    dsimp [hybridStateA, hybridCtrlA]
    split_ifs <;> ring
  rw [intervalIntegral.integral_congr (heq.mono (uIcc_of_le hT.le).le)]
  have hi1 : IntervalIntegrable (fun t ↦ if t < hybridTau1 T then (0 : ℝ) else
      -(x₀ * Real.exp (hybridTau1 T))) volume 0 (hybridTau1 T) :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae <| by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards [show ∀ᵐ t ∂volume, t ≠ hybridTau1 T by simp [ae_iff, measure_singleton]]
        with t hne ht
      rw [uIoc_of_le h0τ.le] at ht
      simp [lt_of_le_of_ne ht.2 hne]
  have hi2 : IntervalIntegrable (fun t ↦ if t < hybridTau1 T then (0 : ℝ) else
      -(x₀ * Real.exp (hybridTau1 T))) volume (hybridTau1 T) T :=
    (intervalIntegrable_const (c := -(x₀ * Real.exp (hybridTau1 T)))).congr fun t ht ↦ by
      rw [uIoc_of_le hτT.le] at ht; simp [not_lt.mpr ht.1.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hI1 : ∫ t in (0 : ℝ)..hybridTau1 T,
      (if t < hybridTau1 T then (0 : ℝ) else -(x₀ * Real.exp (hybridTau1 T))) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ))]
    · simp
    · filter_upwards [show ∀ᵐ t ∂volume, t ≠ hybridTau1 T by simp [ae_iff, measure_singleton]]
        with t hne ht
      rw [uIoc_of_le h0τ.le] at ht
      simp [lt_of_le_of_ne ht.2 hne]
  have hI2 : ∫ t in hybridTau1 T..T,
      (if t < hybridTau1 T then (0 : ℝ) else -(x₀ * Real.exp (hybridTau1 T))) =
        -(x₀ * Real.exp (hybridTau1 T)) := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ -(x₀ * Real.exp (hybridTau1 T)))]
    · rw [intervalIntegral.integral_const, smul_eq_mul,
        show T - hybridTau1 T = 1 by rw [hybridTau1_apply]; ring, one_mul]
    · intro t ht; rw [uIcc_of_le hτT.le] at ht; simp [not_lt.mpr ht.1]
  rw [hI1, hI2, zero_add]

theorem hybridCaseA_pmp {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (h1T : 1 < T) (hx₀ : 1 ≤ x₀) :
    let P := hybridInvestmentProblem α T x₀
    let A := constMode0Partition T (zero_lt_one.trans h1T)
    let p := hybridAdjointA T
    TauCeti.IsPiecewiseC1On p 0 T ∧
    (∀ t ∈ Icc 0 T, pwDeriv p T t =
      -gradient (fun x ↦ multiprocessPontryagin P A t x (fun _ ↦ hybridCtrlA T t) (p t))
        (hybridStateA T x₀ t)) ∧
    p T = 0 ∧
    (∀ t ∈ Icc 0 T,
      (∀ s : Fin 2, ∀ v ∈ P.U s,
        multiprocessModePontryagin P s t (hybridStateA T x₀ t) v (p t) ≤
          multiprocessPontryagin P A t (hybridStateA T x₀ t) (fun _ ↦ hybridCtrlA T t) (p t)) ∧
      multiprocessPontryagin P A t (hybridStateA T x₀ t) (fun _ ↦ hybridCtrlA T t) (p t) =
        multiprocessHamiltonian P t (hybridStateA T x₀ t) (p t)) := by
  have h0τ : 0 < hybridTau1 T := by rw [hybridTau1_apply]; linarith
  have hτT : hybridTau1 T < T := by rw [hybridTau1_apply]; linarith
  have hT : 0 < T := zero_lt_one.trans h1T
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine hybridIsPiecewiseC1On_splice2 h0τ hτT
      ((Real.continuous_exp.comp (continuous_const.sub continuous_id)).continuousOn)
      ((continuous_const.sub continuous_id).continuousOn)
      ((Real.contDiff_exp.comp (contDiff_const.sub contDiff_id)).contDiffOn)
      (contDiff_const.sub contDiff_id).contDiffOn ?_
    simp [hybridTau1_apply]
  · intro t ht
    have hd1 : ∀ u ∈ Icc 0 (hybridTau1 T),
        HasDerivAt (fun s : ℝ ↦ Real.exp (hybridTau1 T - s)) (-Real.exp (hybridTau1 T - u)) u :=
      fun u _ ↦ ((Real.hasDerivAt_exp (hybridTau1 T - u)).comp u
        ((hasDerivAt_id u).const_sub (hybridTau1 T))).congr_deriv (by ring)
    have hd2 : ∀ u ∈ Icc (hybridTau1 T) T, HasDerivAt (fun s : ℝ ↦ T - s) (-1) u :=
      fun u _ ↦ (hasDerivAt_id u).const_sub T
    have hpw : pwDeriv (hybridAdjointA T) T t =
        if t < hybridTau1 T then -Real.exp (hybridTau1 T - t) else -1 :=
      hybridPwDeriv_splice2 h0τ hτT hd1 hd2 ht
    have hgrad : gradient (fun x ↦ multiprocessPontryagin (hybridInvestmentProblem α T x₀)
          (constMode0Partition T hT) t x (fun _ ↦ hybridCtrlA T t) (hybridAdjointA T t))
          (hybridStateA T x₀ t) =
        ((hybridAdjointA T t - 1) * hybridCtrlA T t + 1) := by
      have heq : (fun x ↦ multiprocessPontryagin (hybridInvestmentProblem α T x₀)
            (constMode0Partition T hT) t x (fun _ ↦ hybridCtrlA T t) (hybridAdjointA T t)) =
          fun x ↦ ((hybridAdjointA T t - 1) * hybridCtrlA T t + 1) * x := by
        ext x
        rw [multiprocessPontryagin_apply_of_mem _ _
          (show t ∈ (constMode0Partition T hT).part 0 from ht), hybridModePontryagin_zero]
      rw [heq, hybridGradient_mul_const_id]
    rw [hpw, hgrad]
    dsimp [hybridAdjointA, hybridCtrlA]
    split_ifs <;> ring
  · simp [hybridAdjointA, not_lt.mpr hτT.le]
  · intro t ht
    have hx_ge1 : 1 ≤ hybridStateA T x₀ t := by
      dsimp [hybridStateA]
      split_ifs
      · exact one_le_mul_of_one_le_of_one_le hx₀ (Real.one_le_exp ht.1)
      · exact one_le_mul_of_one_le_of_one_le hx₀ (Real.one_le_exp h0τ.le)
    have hx_pos : 0 < hybridStateA T x₀ t := lt_of_lt_of_le zero_lt_one hx_ge1
    have hmax_x : max (hybridStateA T x₀ t) ((hybridStateA T x₀ t) ^ α) = hybridStateA T x₀ t := by
      rw [hybridMaxState_eq_ite hα₀ hα₁ hx_pos, ite_eq_right (not_lt.mpr hx_ge1)]
    have h_eq : multiprocessPontryagin (hybridInvestmentProblem α T x₀)
          (constMode0Partition T hT) t (hybridStateA T x₀ t) (fun _ ↦ hybridCtrlA T t)
          (hybridAdjointA T t) =
        max (hybridAdjointA T t) 1 * max (hybridStateA T x₀ t) ((hybridStateA T x₀ t) ^ α) := by
      rw [multiprocessPontryagin_apply_of_mem _ _
        (show t ∈ (constMode0Partition T hT).part 0 from ht), hybridModePontryagin_zero, hmax_x]
      dsimp [hybridAdjointA, hybridCtrlA]
      split_ifs with hlt
      · rw [max_eq_left (Real.one_le_exp (sub_pos.mpr hlt).le)]; ring
      · have hle : T - t ≤ 1 := by rw [hybridTau1_apply] at hlt; linarith
        rw [max_eq_right hle]; ring
    rw [hybridHamiltonian_eq _ _ _ _ _ _ hx_pos, h_eq]
    refine ⟨fun s v hv ↦ (hybridPontryagin_le_max_mul hx_pos hv s), rfl⟩

/-- **Arrow sufficiency in Case `(a)`** (`2-4-Arrow.tex:65-66`): when `1 < x₀`, `(x_*, u_*, A_*)`
is a strong local minimum and minimizes `P.objective` on the `(x₀ - 1)`-tube around `x_*`. -/
theorem hybridCaseA_arrow_sufficient {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (h1T : 1 < T)
    (hx₀ : 1 < x₀) :
    let P := hybridInvestmentProblem α T x₀
    let A := constMode0Partition T (zero_lt_one.trans h1T)
    (∀ (x : ℝ → ℝ) (u : ∀ _ : Fin 2, ℝ → ℝ) (B : PartitionK 2 (Icc 0 T)),
      P.IsAdmissible x u B → (∀ t ∈ Icc 0 T, ‖x t - hybridStateA T x₀ t‖ < x₀ - 1) →
      P.objective (hybridStateA T x₀) (fun _ ↦ hybridCtrlA T) A ≤ P.objective x u B) ∧
    P.IsStrongLocalMin (hybridStateA T x₀) (fun _ ↦ hybridCtrlA T) A := by
  have hT : 0 < T := zero_lt_one.trans h1T
  have h0τ : 0 < hybridTau1 T := by rw [hybridTau1_apply]; linarith
  have hγ : 0 < x₀ - 1 := sub_pos.mpr hx₀
  have hgt_all : ∀ t ∈ Icc 0 T, 1 + (x₀ - 1) ≤ hybridStateA T x₀ t := fun t ht ↦ by
    dsimp [hybridStateA]
    split_ifs
    · linarith [le_mul_of_one_le_right (zero_le_one.trans hx₀.le) (Real.one_le_exp ht.1)]
    · linarith [le_mul_of_one_le_right (zero_le_one.trans hx₀.le) (Real.one_le_exp h0τ.le)]
  have hpos_all : ∀ t ∈ Icc 0 T, x₀ - 1 < hybridStateA T x₀ t := fun t ht ↦ by
    linarith [hgt_all t ht]
  have hAdm := hybridCaseA_admissible (α := α) h1T (zero_lt_one.trans hx₀)
  have hLip := hybridIsLipRegularWith_of_pos (α := α) (x₀ := x₀) hT hγ hpos_all
  obtain ⟨hp_pc1, hp_ode, hp_term, hp_max⟩ := hybridCaseA_pmp hα₀ hα₁ h1T hx₀.le
  refine multiprocess_arrow_sufficient_condition _ hAdm hLip hp_pc1
    (ae_of_all _ hp_ode) hp_term (ae_of_all _ fun t ht ↦ (hp_max t ht).2) ?_ ?_
  · intro t ht x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hx
    exact hybridHamiltonian_bddAbove _ _ _ _ _ _ (by linarith [hpos_all t ht])
  · intro t ht
    exact hybridHamiltonian_concaveOn_ball_gt_one hα₀ hα₁ hγ (hgt_all t ht)

/-- When `x₀ = 1`, `x_*(0) = 1`, so Arrow concavity fails at `t = 0` (`2-4-Arrow.tex:65`). -/
theorem hybridCaseA_arrow_fails_at_one {α T : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (h1T : 1 < T)
    (p : ℝ → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ¬ ConcaveOn ℝ (Metric.ball (hybridStateA T 1 0) γ)
      (fun x ↦ multiprocessHamiltonian (hybridInvestmentProblem α T 1) 0 x (p 0)) := by
  have h0τ : 0 < hybridTau1 T := by rw [hybridTau1_apply]; linarith
  simpa [hybridStateA, h0τ] using
    hybridHamiltonian_not_concaveOn_at_one (α := α) (T := T) (x₀ := 1) (t := 0) (p := p 0)
      hα₀ hα₁ hγ

end CaseA

/-! ### Cases (b) and (d) Candidate `(y_*, v_*, B_*)` -/

section CaseBD

/-- Case `(b)` / `(d)` candidate trajectory `y_*(t)` (`2-2-PMP.tex:129-132`). -/
noncomputable def hybridStateB (α T x₀ t : ℝ) : ℝ :=
  if t < hybridTau2 α T x₀ then
    (hybridW α x₀ t) ^ (1 / (1 - α))
  else
    (hybridW α x₀ (hybridTau2 α T x₀)) ^ (1 / (1 - α))

/-- Case `(b)` / `(d)` candidate control `v_*(t)` (`2-2-PMP.tex:133-134`). -/
noncomputable def hybridCtrlB (α T x₀ t : ℝ) : ℝ :=
  if t < hybridTau2 α T x₀ then 1 else 0

/-- Case `(b)` / `(d)` adjoint trajectory `p_b(t)`. -/
noncomputable def hybridAdjointB (α T x₀ t : ℝ) : ℝ :=
  if t < hybridTau2 α T x₀ then
    (hybridW α x₀ (hybridTau2 α T x₀) / hybridW α x₀ t) ^ (α / (1 - α))
  else
    (T - t) / (T - hybridTau2 α T x₀)

lemma hybridStateB_apply (α T x₀ t : ℝ) :
    hybridStateB α T x₀ t =
      if t < hybridTau2 α T x₀ then (hybridW α x₀ t) ^ (1 / (1 - α))
      else (hybridW α x₀ (hybridTau2 α T x₀)) ^ (1 / (1 - α)) := by rfl

lemma hybridCtrlB_apply (α T x₀ t : ℝ) :
    hybridCtrlB α T x₀ t = if t < hybridTau2 α T x₀ then 1 else 0 := by rfl

private lemma hybridBD_params {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hx₀ : 0 < x₀)
    (hT : max 1 (x₀ ^ (1 - α) / α) < T) :
    0 < hybridTau2 α T x₀ ∧ hybridTau2 α T x₀ < T ∧ 0 < T ∧ 0 < 1 - α :=
  let hp := hybridParameters_pos hα₀ hα₁ hx₀ hT
  ⟨hp.2.2.1, hp.2.2.2, (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) _)).trans hT,
    sub_pos.mpr hα₁⟩

private lemma hybridCaseBD_pos_le_one {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hx₀ : 0 < x₀)
    (hT : max 1 (x₀ ^ (1 - α) / α) < T) (hT_crit : T ≤ hybridTCrit α x₀)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    x₀ ≤ hybridStateB α T x₀ t ∧ hybridStateB α T x₀ t ≤ 1 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα₁
  have hτ2_le_σ : hybridTau2 α T x₀ ≤ hybridSigma α x₀ := by
    rcases hT_crit.eq_or_lt with h_eq | h_lt
    · exact ((hybridTau2_eq_sigma_iff hα₀ hα₁).mpr h_eq).le
    · exact ((hybridTau2_lt_sigma_iff hα₀ hα₁).mpr h_lt).le
  have hWτ2_le : hybridW α x₀ (hybridTau2 α T x₀) ≤ 1 := by
    calc hybridW α x₀ (hybridTau2 α T x₀)
        ≤ hybridW α x₀ (hybridSigma α x₀) := by
          rw [hybridW_apply, hybridW_apply]; nlinarith
      _ = 1 := hybridW_sigma hα₁
  have hx₀_eq : (hybridW α x₀ 0) ^ (1 / (1 - α)) = x₀ := by
    rw [hybridW_apply, mul_zero, zero_add, ← Real.rpow_mul hx₀.le,
      mul_one_div_cancel h1α.ne', Real.rpow_one]
  dsimp [hybridStateB]
  split_ifs with hlt
  · have hW0_le : hybridW α x₀ 0 ≤ hybridW α x₀ t := by
      rw [hybridW_apply, hybridW_apply]; nlinarith [ht.1]
    have hWt_le : hybridW α x₀ t ≤ hybridW α x₀ (hybridTau2 α T x₀) := by
      rw [hybridW_apply, hybridW_apply]; nlinarith
    exact ⟨by calc x₀ = (hybridW α x₀ 0) ^ (1 / (1 - α)) := hx₀_eq.symm
        _ ≤ (hybridW α x₀ t) ^ (1 / (1 - α)) :=
          Real.rpow_le_rpow (hybridW_pos hα₁ hx₀ le_rfl).le hW0_le (div_pos zero_lt_one h1α).le,
      Real.rpow_le_one (hybridW_pos hα₁ hx₀ ht.1).le (hWt_le.trans hWτ2_le)
        (div_pos zero_lt_one h1α).le⟩
  · have h0τ : 0 < hybridTau2 α T x₀ := (hybridParameters_pos hα₀ hα₁ hx₀ hT).2.2.1
    have hW0_le : hybridW α x₀ 0 ≤ hybridW α x₀ (hybridTau2 α T x₀) := by
      rw [hybridW_apply, hybridW_apply]; nlinarith
    exact ⟨by calc x₀ = (hybridW α x₀ 0) ^ (1 / (1 - α)) := hx₀_eq.symm
        _ ≤ (hybridW α x₀ (hybridTau2 α T x₀)) ^ (1 / (1 - α)) :=
          Real.rpow_le_rpow (hybridW_pos hα₁ hx₀ le_rfl).le hW0_le (div_pos zero_lt_one h1α).le,
      Real.rpow_le_one (hybridW_pos hα₁ hx₀ h0τ.le).le hWτ2_le (div_pos zero_lt_one h1α).le⟩

theorem hybridCaseBD_admissible {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hx₀ : 0 < x₀)
    (hT : max 1 (x₀ ^ (1 - α) / α) < T) :
    let hT_pos : 0 < T := (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) _)).trans hT
    (hybridInvestmentProblem α T x₀).IsAdmissible (hybridStateB α T x₀)
      (fun _ ↦ hybridCtrlB α T x₀) (constMode1Partition T hT_pos) := by
  intro hT_pos'
  obtain ⟨h0τ, hτT, hT_pos, h1α⟩ := hybridBD_params hα₀ hα₁ hx₀ hT
  have hW_pos0 : ∀ t ∈ Icc 0 (hybridTau2 α T x₀), 0 < hybridW α x₀ t :=
    fun _ ht ↦ hybridW_pos hα₁ hx₀ ht.1
  erw [MultiprocessProblem.isAdmissible_iff]
  refine ⟨hT_pos, ?_, fun s ↦ ⟨?_, fun t _ ↦ ?_⟩, ?_, fun t ht ↦ ?_⟩
  · have hcont1 : ContinuousOn (fun t ↦ (hybridW α x₀ t) ^ (1 / (1 - α)))
        (Icc 0 (hybridTau2 α T x₀)) := by
      simp_rw [hybridW_apply]
      exact ((continuous_const.mul continuous_id).add continuous_const).continuousOn.rpow_const
        fun t ht ↦ Or.inl (hybridW_apply α x₀ t ▸ hW_pos0 t ht).ne'
    have hc11 : ContDiffOn ℝ 1 (fun t ↦ (hybridW α x₀ t) ^ (1 / (1 - α)))
        (Icc 0 (hybridTau2 α T x₀)) := by
      simp_rw [hybridW_apply]
      exact hybridContDiffOn_rpow_linear_pos fun t ht ↦ hybridW_apply α x₀ t ▸ hW_pos0 t ht
    exact hybridIsPiecewiseC1On_splice2 h0τ hτT hcont1 continuousOn_const
      hc11 contDiffOn_const rfl
  · exact hybridIsPiecewiseContinuousOn_step2 h0τ hτT
  · rw [hybridInvestmentProblem_U]
    dsimp only [hybridCtrlB]
    split_ifs <;> simp [zero_le_one]
  · simp only [hybridStateB, hybridInvestmentProblem_x₀, hybridInvestmentProblem_t₀,
      ite_eq_left h0τ, hybridW_apply, mul_zero, zero_add, ← Real.rpow_mul hx₀.le]
    rw [mul_one_div_cancel h1α.ne', Real.rpow_one]
  · have hpow_deriv : ∀ u ∈ Icc 0 (hybridTau2 α T x₀),
        HasDerivAt (fun s ↦ (hybridW α x₀ s) ^ (1 / (1 - α)))
          ((hybridW α x₀ u) ^ (α / (1 - α))) u := fun u hu ↦ by
      have h := hybridHasDerivAt_const_mul_rpow_linear (A := 1) (c := 1 - α)
        (d := x₀ ^ (1 - α)) (p := 1 / (1 - α)) (t := u) (hybridW_apply α x₀ u ▸ hW_pos0 u hu)
      convert h using 1
      · ext s; simp [hybridW_apply]
      · have hexp : 1 / (1 - α) - 1 = α / (1 - α) := by field_simp [h1α.ne']; ring
        rw [hybridW_apply, hexp]; field_simp [h1α.ne']
    have hpw := hybridPwDeriv_splice2 h0τ hτT hpow_deriv
      (fun u _ ↦ hasDerivAt_const u ((hybridW α x₀ (hybridTau2 α T x₀)) ^ (1 / (1 - α)))) ht
    erw [partitionCompose_apply_of_mem _ _
      (show t ∈ (constMode1Partition T hT_pos).part 1 from ht)]
    rw [hybridInvestmentProblem_φ]
    dsimp only [hybridStateB, hybridCtrlB] at hpw ⊢
    rw [hybridInvestmentProblem_t₀, hybridInvestmentProblem_t₁] at ht
    rw [hybridInvestmentProblem_t₁]
    change pwDeriv (fun u ↦ if u < hybridTau2 α T x₀ then (hybridW α x₀ u) ^ (1 / (1 - α))
      else (hybridW α x₀ (hybridTau2 α T x₀)) ^ (1 / (1 - α))) T t = _
    rw [hpw, ite_eq_right (by decide : ¬ (1 : Fin 2) = 0)]
    split_ifs
    · have hW_pos_t : 0 < hybridW α x₀ t := hybridW_pos hα₁ hx₀ ht.1
      rw [one_mul, ← Real.rpow_mul hW_pos_t.le,
        show (1 / (1 - α)) * α = α / (1 - α) by ring]
    · ring

theorem hybridCaseBD_objective {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hx₀ : 0 < x₀)
    (hT : max 1 (x₀ ^ (1 - α) / α) < T) :
    let hT_pos : 0 < T := (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) _)).trans hT
    (hybridInvestmentProblem α T x₀).objective (hybridStateB α T x₀)
      (fun _ ↦ hybridCtrlB α T x₀) (constMode1Partition T hT_pos) =
        -(α ^ (α / (1 - α)) * (hybridW α x₀ T) ^ (1 / (1 - α))) := by
  intro hT_pos'
  obtain ⟨h0τ, hτT, hT_pos, h1α⟩ := hybridBD_params hα₀ hα₁ hx₀ hT
  have hWT_pos : 0 < hybridW α x₀ T := hybridW_pos hα₁ hx₀ hT_pos.le
  let c_val : ℝ := (hybridW α x₀ (hybridTau2 α T x₀)) ^ (α / (1 - α))
  have heq : EqOn
      (fun t ↦ partitionCompose (constMode1Partition T hT_pos)
        (hybridInvestmentProblem α T x₀).f t (hybridStateB α T x₀ t)
        (fun _ ↦ hybridCtrlB α T x₀ t))
      (fun t ↦ if t < hybridTau2 α T x₀ then 0 else -c_val) (Icc 0 T) := fun t ht ↦ by
    dsimp only
    rw [partitionCompose_apply_of_mem _ _
      (show t ∈ (constMode1Partition T hT_pos).part 1 from ht), hybridInvestmentProblem_f]
    dsimp [hybridStateB, hybridCtrlB, c_val]
    split_ifs
    · ring
    · have hWτ_pos : 0 < hybridW α x₀ (hybridTau2 α T x₀) := hybridW_pos hα₁ hx₀ h0τ.le
      rw [sub_zero, neg_one_mul, ← Real.rpow_mul hWτ_pos.le,
        show (1 / (1 - α)) * α = α / (1 - α) by ring]
  erw [MultiprocessProblem.objective_apply]
  change (∫ t in (0 : ℝ)..T, partitionCompose (constMode1Partition T hT_pos)
    (hybridInvestmentProblem α T x₀).f t (hybridStateB α T x₀ t)
    (fun _ ↦ hybridCtrlB α T x₀ t)) =
      -(α ^ (α / (1 - α)) * (hybridW α x₀ T) ^ (1 / (1 - α)))
  rw [intervalIntegral.integral_congr (heq.mono (uIcc_of_le hT_pos.le).le)]
  have hi1 : IntervalIntegrable (fun t ↦ if t < hybridTau2 α T x₀ then (0 : ℝ) else -c_val)
      volume 0 (hybridTau2 α T x₀) :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae <| by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      filter_upwards
        [show ∀ᵐ t ∂volume, t ≠ hybridTau2 α T x₀ by simp [ae_iff, measure_singleton]]
        with t hne ht
      rw [uIoc_of_le h0τ.le] at ht
      simp [lt_of_le_of_ne ht.2 hne]
  have hi2 : IntervalIntegrable (fun t ↦ if t < hybridTau2 α T x₀ then (0 : ℝ) else -c_val)
      volume (hybridTau2 α T x₀) T :=
    (intervalIntegrable_const (c := -c_val)).congr fun t ht ↦ by
      rw [uIoc_of_le hτT.le] at ht; simp [not_lt.mpr ht.1.le]
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hI1 : ∫ t in (0 : ℝ)..hybridTau2 α T x₀,
      (if t < hybridTau2 α T x₀ then (0 : ℝ) else -c_val) = 0 := by
    rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ))]
    · simp
    · filter_upwards
        [show ∀ᵐ t ∂volume, t ≠ hybridTau2 α T x₀ by simp [ae_iff, measure_singleton]]
        with t hne ht
      rw [uIoc_of_le h0τ.le] at ht
      simp [lt_of_le_of_ne ht.2 hne]
  have hI2 : ∫ t in hybridTau2 α T x₀..T,
      (if t < hybridTau2 α T x₀ then (0 : ℝ) else -c_val) =
        -(T - hybridTau2 α T x₀) * c_val := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ -c_val)]
    · rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    · intro t ht; rw [uIcc_of_le hτT.le] at ht; simp [not_lt.mpr ht.1]
  rw [hI1, hI2, zero_add]
  dsimp only [c_val]
  rw [hybridW_tau2, ← hybridW_T_eq_T_sub_tau2, Real.mul_rpow hα₀.le hWT_pos.le]
  have hsum : (1 : ℝ) + α / (1 - α) = 1 / (1 - α) := by field_simp [h1α.ne']; ring
  calc -hybridW α x₀ T * (α ^ (α / (1 - α)) * hybridW α x₀ T ^ (α / (1 - α)))
      = -(α ^ (α / (1 - α)) *
          (hybridW α x₀ T ^ (1 : ℝ) * hybridW α x₀ T ^ (α / (1 - α)))) := by
          rw [Real.rpow_one]; ring
    _ = -(α ^ (α / (1 - α)) * hybridW α x₀ T ^ ((1 : ℝ) + α / (1 - α))) := by
          rw [← Real.rpow_add hWT_pos]
    _ = -(α ^ (α / (1 - α)) * hybridW α x₀ T ^ (1 / (1 - α))) := by rw [hsum]

theorem hybridCaseBD_pmp {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hx₀ : 0 < x₀)
    (hT : max 1 (x₀ ^ (1 - α) / α) < T) (hT_crit : T ≤ hybridTCrit α x₀) :
    let P := hybridInvestmentProblem α T x₀
    let A := constMode1Partition T
      ((lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) _)).trans hT)
    let p := hybridAdjointB α T x₀
    TauCeti.IsPiecewiseC1On p 0 T ∧
    (∀ t ∈ Icc 0 T, pwDeriv p T t =
      -gradient (fun x ↦ multiprocessPontryagin P A t x (fun _ ↦ hybridCtrlB α T x₀ t) (p t))
        (hybridStateB α T x₀ t)) ∧
    p T = 0 ∧
    (∀ t ∈ Icc 0 T,
      (∀ s : Fin 2, ∀ v ∈ P.U s,
        multiprocessModePontryagin P s t (hybridStateB α T x₀ t) v (p t) ≤
          multiprocessPontryagin P A t (hybridStateB α T x₀ t) (fun _ ↦ hybridCtrlB α T x₀ t)
            (p t)) ∧
      multiprocessPontryagin P A t (hybridStateB α T x₀ t) (fun _ ↦ hybridCtrlB α T x₀ t) (p t) =
        multiprocessHamiltonian P t (hybridStateB α T x₀ t) (p t)) := by
  obtain ⟨h0τ, hτT, hT_pos, h1α⟩ := hybridBD_params hα₀ hα₁ hx₀ hT
  have hWτ_pos : 0 < hybridW α x₀ (hybridTau2 α T x₀) := hybridW_pos hα₁ hx₀ h0τ.le
  let Wτ : ℝ := hybridW α x₀ (hybridTau2 α T x₀)
  let g₁ : ℝ → ℝ := fun t ↦ (Wτ ^ (α / (1 - α))) * (hybridW α x₀ t) ^ (-α / (1 - α))
  let g₂ : ℝ → ℝ := fun t ↦ (T - t) / (T - hybridTau2 α T x₀)
  have hW_pos0 : ∀ t ∈ Icc 0 (hybridTau2 α T x₀), 0 < hybridW α x₀ t :=
    fun _ ht ↦ hybridW_pos hα₁ hx₀ ht.1
  have hp_eqOn : EqOn (hybridAdjointB α T x₀)
      (fun t ↦ if t < hybridTau2 α T x₀ then g₁ t else g₂ t) (Icc 0 T) := by
    intro t ht
    dsimp only [hybridAdjointB, g₁, g₂, Wτ]
    split_ifs
    · have hWt_pos : 0 < hybridW α x₀ t := hybridW_pos hα₁ hx₀ ht.1
      rw [Real.div_rpow hWτ_pos.le hWt_pos.le, div_eq_mul_inv,
        ← Real.rpow_neg hWt_pos.le, neg_div]
    · rfl
  have hmatch : g₁ (hybridTau2 α T x₀) = g₂ (hybridTau2 α T x₀) := by
    dsimp only [g₁, g₂, Wτ]
    rw [← Real.rpow_add hWτ_pos, show α / (1 - α) + -α / (1 - α) = 0 by ring, Real.rpow_zero,
      div_self (sub_pos.mpr hτT).ne']
  have hpc1_aux : TauCeti.IsPiecewiseC1On
      (fun t ↦ if t < hybridTau2 α T x₀ then g₁ t else g₂ t) 0 T := by
    have hcont1 : ContinuousOn g₁ (Icc 0 (hybridTau2 α T x₀)) := by
      dsimp only [g₁]; simp_rw [hybridW_apply]
      exact continuousOn_const.mul
        (((continuous_const.mul continuous_id).add continuous_const).continuousOn.rpow_const
          fun t ht ↦ Or.inl (hybridW_apply α x₀ t ▸ hW_pos0 t ht).ne')
    have hcont2 : ContinuousOn g₂ (Icc (hybridTau2 α T x₀) T) :=
      ((continuous_const.sub continuous_id).div_const _).continuousOn
    have hc11 : ContDiffOn ℝ 1 g₁ (Icc 0 (hybridTau2 α T x₀)) := by
      dsimp only [g₁]; simp_rw [hybridW_apply]
      exact contDiffOn_const.mul
        (hybridContDiffOn_rpow_linear_pos fun t ht ↦ hybridW_apply α x₀ t ▸ hW_pos0 t ht)
    have hc12 : ContDiffOn ℝ 1 g₂ (Icc (hybridTau2 α T x₀) T) :=
      ((contDiff_const.sub contDiff_id).div_const _).contDiffOn
    exact hybridIsPiecewiseC1On_splice2 h0τ hτT hcont1 hcont2 hc11 hc12 hmatch
  have hpc1 : TauCeti.IsPiecewiseC1On (hybridAdjointB α T x₀) 0 T :=
    hpc1_aux.congr (uIcc_of_le hT_pos.le ▸ hp_eqOn)
  refine ⟨hpc1, ?_, ?_, ?_⟩
  · intro t ht
    have hd1 : ∀ u ∈ Icc 0 (hybridTau2 α T x₀),
        HasDerivAt g₁ (-α * (g₁ u) * (hybridW α x₀ u) ^ (-1 : ℝ)) u := fun u hu ↦ by
      have h := hybridHasDerivAt_const_mul_rpow_linear (A := Wτ ^ (α / (1 - α)))
        (c := 1 - α) (d := x₀ ^ (1 - α)) (p := -α / (1 - α)) (t := u)
        (hybridW_apply α x₀ u ▸ hW_pos0 u hu)
      rw [← hybridW_apply α x₀ u] at h
      convert h using 1
      · ext s; simp [g₁, hybridW_apply]
      · have hexp : -α / (1 - α) - 1 = -α / (1 - α) + (-1 : ℝ) := by ring
        rw [hexp, Real.rpow_add (hW_pos0 u hu)]
        have hc : (-α / (1 - α)) * (1 - α) = -α := by field_simp [h1α.ne']
        dsimp only [g₁]
        exact (calc Wτ ^ (α / (1 - α)) * (-α / (1 - α)) * (1 - α) *
              (hybridW α x₀ u ^ (-α / (1 - α)) * hybridW α x₀ u ^ (-1 : ℝ))
            = Wτ ^ (α / (1 - α)) * ((-α / (1 - α)) * (1 - α)) *
                (hybridW α x₀ u ^ (-α / (1 - α)) * hybridW α x₀ u ^ (-1 : ℝ)) := by ring
          _ = -α * (Wτ ^ (α / (1 - α)) * hybridW α x₀ u ^ (-α / (1 - α))) *
                hybridW α x₀ u ^ (-1 : ℝ) := by rw [hc]; ring).symm
    have hd2 : ∀ u ∈ Icc (hybridTau2 α T x₀) T,
        HasDerivAt g₂ (-1 / (T - hybridTau2 α T x₀)) u := fun u _ ↦
      (((hasDerivAt_id u).const_sub T).div_const (T - hybridTau2 α T x₀)).congr_deriv (by ring)
    have hpw_eq : pwDeriv (hybridAdjointB α T x₀) T t =
        pwDeriv (fun u ↦ if u < hybridTau2 α T x₀ then g₁ u else g₂ u) T t :=
      pwDeriv_congr hT_pos (fun u hu ↦ hp_eqOn hu) ht
    rw [hpw_eq, hybridPwDeriv_splice2 h0τ hτT hd1 hd2 ht]
    have hgrad : gradient (fun x ↦ multiprocessPontryagin (hybridInvestmentProblem α T x₀)
          (constMode1Partition T hT_pos) t x (fun _ ↦ hybridCtrlB α T x₀ t)
          (hybridAdjointB α T x₀ t)) (hybridStateB α T x₀ t) =
        ((hybridAdjointB α T x₀ t - 1) * hybridCtrlB α T x₀ t + 1) *
          (α * (hybridStateB α T x₀ t) ^ (α - 1)) := by
      have heq : (fun x ↦ multiprocessPontryagin (hybridInvestmentProblem α T x₀)
            (constMode1Partition T hT_pos) t x (fun _ ↦ hybridCtrlB α T x₀ t)
            (hybridAdjointB α T x₀ t)) =
          fun x ↦ ((hybridAdjointB α T x₀ t - 1) * hybridCtrlB α T x₀ t + 1) * (x ^ α) := by
        ext x
        rw [multiprocessPontryagin_apply_of_mem _ _
          (show t ∈ (constMode1Partition T hT_pos).part 1 from ht), hybridModePontryagin_one]
      rw [heq]
      exact hybridGradient_mul_rpow
        (hx₀.trans_le (hybridCaseBD_pos_le_one hα₀ hα₁ hx₀ hT hT_crit ht).1)
    rw [hgrad, hp_eqOn ht]
    dsimp [hybridStateB, hybridCtrlB]
    split_ifs
    · have hWt_pos : 0 < hybridW α x₀ t := hybridW_pos hα₁ hx₀ ht.1
      rw [← Real.rpow_mul hWt_pos.le,
        show (1 / (1 - α)) * (α - 1) = -1 by field_simp [h1α.ne']; ring]
      ring
    · rw [← Real.rpow_mul hWτ_pos.le,
        show (1 / (1 - α)) * (α - 1) = -1 by field_simp [h1α.ne']; ring]
      rw [hybridW_tau2, Real.rpow_neg_one, mul_inv]
      have hne1 : (T - hybridTau2 α T x₀) ≠ 0 := (sub_pos.mpr hτT).ne'
      have hne2 : α ≠ 0 := hα₀.ne'
      field_simp [hne1, hne2]; ring
  · simp [hybridAdjointB, not_lt.mpr hτT.le]
  · intro t ht
    have hbd := hybridCaseBD_pos_le_one hα₀ hα₁ hx₀ hT hT_crit ht
    have hx_pos : 0 < hybridStateB α T x₀ t := hx₀.trans_le hbd.1
    have hmax_x : max (hybridStateB α T x₀ t) ((hybridStateB α T x₀ t) ^ α) =
        (hybridStateB α T x₀ t) ^ α := by
      rw [hybridMaxState_eq_ite hα₀ hα₁ hx_pos]
      split_ifs
      · rfl
      · have h1 : hybridStateB α T x₀ t = 1 := le_antisymm hbd.2 (not_lt.mp ‹_›)
        simp [h1]
    have hp_cmp : (hybridAdjointB α T x₀ t - 1) * hybridCtrlB α T x₀ t + 1 =
        max (hybridAdjointB α T x₀ t) 1 := by
      rw [hp_eqOn ht]
      dsimp [hybridCtrlB]
      split_ifs with hlt
      · have hWt_pos : 0 < hybridW α x₀ t := hybridW_pos hα₁ hx₀ ht.1
        have hWt_le : hybridW α x₀ t ≤ Wτ := by
          dsimp [Wτ]; rw [hybridW_apply, hybridW_apply]; nlinarith
        have hinv : Wτ ^ (-α / (1 - α)) ≤ (hybridW α x₀ t) ^ (-α / (1 - α)) :=
          Real.rpow_le_rpow_of_nonpos hWt_pos hWt_le
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα₀.le) h1α.le)
        have hg1_ge : 1 ≤ g₁ t := by
          have h1 : Wτ ^ (α / (1 - α)) * Wτ ^ (-α / (1 - α)) = 1 := by
            rw [← Real.rpow_add hWτ_pos, show α / (1 - α) + -α / (1 - α) = 0 by ring,
              Real.rpow_zero]
          calc (1 : ℝ) = Wτ ^ (α / (1 - α)) * Wτ ^ (-α / (1 - α)) := h1.symm
            _ ≤ Wτ ^ (α / (1 - α)) * (hybridW α x₀ t) ^ (-α / (1 - α)) :=
                mul_le_mul_of_nonneg_left hinv (Real.rpow_pos_of_pos hWτ_pos _).le
        rw [max_eq_left hg1_ge]; ring
      · have hle : g₂ t ≤ 1 := by
          dsimp [g₂]
          rw [div_le_one (sub_pos.mpr hτT)]
          linarith [not_lt.mp hlt]
        rw [max_eq_right hle]; ring
    have h_eq : multiprocessPontryagin (hybridInvestmentProblem α T x₀)
          (constMode1Partition T hT_pos) t (hybridStateB α T x₀ t) (fun _ ↦ hybridCtrlB α T x₀ t)
          (hybridAdjointB α T x₀ t) =
        max (hybridAdjointB α T x₀ t) 1 *
          max (hybridStateB α T x₀ t) ((hybridStateB α T x₀ t) ^ α) := by
      rw [multiprocessPontryagin_apply_of_mem _ _
        (show t ∈ (constMode1Partition T hT_pos).part 1 from ht),
        hybridModePontryagin_one, hmax_x, hp_cmp]
    rw [hybridHamiltonian_eq _ _ _ _ _ _ hx_pos, h_eq]
    exact ⟨fun s v hv ↦ hybridPontryagin_le_max_mul hx_pos hv s, rfl⟩

/-- **Arrow sufficiency in Case `(b)`** (`2-4-Arrow.tex:67-68`): when `0 < x₀ < 1` and
`T < T_crit`, we have `x₀ ≤ y_*(t) < 1` on `[0, T]`, so `(y_*, v_*, B_*)` is a strong local
minimum. -/
theorem hybridCaseB_arrow_sufficient {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hx₀ : 0 < x₀)
    (hT : max 1 (x₀ ^ (1 - α) / α) < T) (hT_lt : T < hybridTCrit α x₀) :
    let P := hybridInvestmentProblem α T x₀
    let A := constMode1Partition T
      ((lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) _)).trans hT)
    (∀ t ∈ Icc 0 T, x₀ ≤ hybridStateB α T x₀ t ∧ hybridStateB α T x₀ t < 1) ∧
    P.IsStrongLocalMin (hybridStateB α T x₀) (fun _ ↦ hybridCtrlB α T x₀) A := by
  obtain ⟨h0τ, _, hT_pos, h1α⟩ := hybridBD_params hα₀ hα₁ hx₀ hT
  have hp := hybridParameters_pos hα₀ hα₁ hx₀ hT
  have hτ2_lt_σ : hybridTau2 α T x₀ < hybridSigma α x₀ :=
    (hybridTau2_lt_sigma_iff hα₀ hα₁).mpr hT_lt
  have hWτ_lt : hybridW α x₀ (hybridTau2 α T x₀) < 1 := by
    calc hybridW α x₀ (hybridTau2 α T x₀)
        < hybridW α x₀ (hybridSigma α x₀) := by
          rw [hybridW_apply, hybridW_apply]; nlinarith
      _ = 1 := hybridW_sigma hα₁
  have hyT_lt : hybridStateB α T x₀ T < 1 := by
    dsimp [hybridStateB]
    rw [ite_eq_right (not_lt.mpr hp.2.2.2.le)]
    exact Real.rpow_lt_one (hybridW_pos hα₁ hx₀ h0τ.le).le hWτ_lt (div_pos zero_lt_one h1α)
  have hle_yT : ∀ t ∈ Icc 0 T, hybridStateB α T x₀ t ≤ hybridStateB α T x₀ T := fun t ht ↦ by
    dsimp [hybridStateB]
    rw [ite_eq_right (not_lt.mpr hp.2.2.2.le)]
    split_ifs
    · exact Real.rpow_le_rpow (hybridW_pos hα₁ hx₀ ht.1).le
        (by rw [hybridW_apply, hybridW_apply]; nlinarith) (div_pos zero_lt_one h1α).le
    · exact le_rfl
  have hbounds : ∀ t ∈ Icc 0 T, x₀ ≤ hybridStateB α T x₀ t ∧ hybridStateB α T x₀ t < 1 :=
    fun t ht ↦ ⟨(hybridCaseBD_pos_le_one hα₀ hα₁ hx₀ hT hT_lt.le ht).1,
      (hle_yT t ht).trans_lt hyT_lt⟩
  let γ : ℝ := min (x₀ / 2) ((1 - hybridStateB α T x₀ T) / 2)
  have hγ : 0 < γ := lt_min (half_pos hx₀) (half_pos (sub_pos.mpr hyT_lt))
  have hγ_lt : ∀ t ∈ Icc 0 T, γ < hybridStateB α T x₀ t := fun t ht ↦
    ((min_le_left _ _).trans_lt (half_lt_self hx₀)).trans_le (hbounds t ht).1
  have hγ_top : ∀ t ∈ Icc 0 T, hybridStateB α T x₀ t + γ ≤ 1 := fun t ht ↦ by
    have h1 : γ ≤ (1 - hybridStateB α T x₀ T) / 2 := min_le_right _ _
    linarith [hle_yT t ht, hyT_lt]
  have hAdm := hybridCaseBD_admissible (α := α) hα₀ hα₁ hx₀ hT
  have hLip := hybridIsLipRegularWith_of_pos (α := α) (x₀ := x₀) hT_pos hγ hγ_lt
  obtain ⟨hp_pc1, hp_ode, hp_term, hp_max⟩ := hybridCaseBD_pmp hα₀ hα₁ hx₀ hT hT_lt.le
  refine ⟨hbounds, (multiprocess_arrow_sufficient_condition _ hAdm hLip hp_pc1
    (ae_of_all _ hp_ode) hp_term (ae_of_all _ fun t ht ↦ (hp_max t ht).2) ?_ ?_).2⟩
  · intro t ht x hx
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff] at hx
    exact hybridHamiltonian_bddAbove _ _ _ _ _ _ (by linarith [hγ_lt t ht])
  · intro t ht
    exact hybridHamiltonian_concaveOn_ball_Ioo hα₀ hα₁ hγ (hγ_lt t ht).le (hγ_top t ht)

/-- Direct instantiation of `multiprocess_pontryagin_maximum_principle` on Case `(a)` of the
hybrid investment multiprocess (`x₀ > 1`), witnessing non-vacuity of the multiprocess PMP. -/
theorem hybridCaseA_pmp_witness {α T x₀ : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (h1T : 1 < T)
    (hx₀ : 1 < x₀) :
    let P := hybridInvestmentProblem α T x₀
    let xStar := hybridStateA T x₀
    let uStar : ∀ _ : Fin 2, ℝ → ℝ := fun _ ↦ hybridCtrlA T
    let A := constMode0Partition T (zero_lt_one.trans h1T)
    ∃ p : ℝ → ℝ,
      TauCeti.IsPiecewiseC1On p P.t₀ P.t₁ ∧
      (∀ t ∈ Icc P.t₀ P.t₁, pwDeriv p P.t₁ t =
        -gradient (fun x ↦ multiprocessPontryagin P A t x (fun s ↦ uStar s t) (p t))
          (xStar t)) ∧
      p P.t₁ = 0 := by
  have hLip : (hybridInvestmentProblem α T x₀).IsLipRegular (hybridStateA T x₀) := by
    rw [MultiprocessProblem.isLipRegular_iff]
    refine ⟨1, hybridIsLipRegularWith_of_pos (zero_lt_one.trans h1T) zero_lt_one fun t ht ↦ ?_⟩
    dsimp [hybridStateA]
    split_ifs with hlt
    · have : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht.1
      nlinarith
    · have : (1 : ℝ) ≤ Real.exp (hybridTau1 T) :=
        Real.one_le_exp (by rw [hybridTau1_apply]; linarith)
      nlinarith
  obtain ⟨p, hp_pc1, hp_ode, hp_T, _⟩ := multiprocess_pontryagin_maximum_principle
    (hybridInvestmentProblem α T x₀) hLip
    (hybridCaseA_arrow_sufficient hα₀ hα₁ h1T hx₀).2
  exact ⟨p, hp_pc1, hp_ode, hp_T⟩

end CaseBD

end Papers.arxiv_2503_07134

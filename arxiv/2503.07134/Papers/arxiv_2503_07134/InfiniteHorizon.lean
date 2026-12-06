module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Papers.arxiv_2503_07134.HalfLineSpaces
public import Papers.arxiv_2503_07134.StandardProblemCore

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_07134.LinearHalfLineODE
import Papers.arxiv_2503_07134.NonlinearIntegralEquations
import Papers.arxiv_2503_07134.PiecewiseSpaces
import TauCeti.Order.Interval.Finite

/-!
# Infinite-Horizon Optimal Control: Setup, Adjoint Existence, and `SatzPMPUHA` Counterexample

This module formalizes Section 3.0 (`3-0-UnendlicherHorizont.tex`) and the problem setup,
adjoint existence/uniqueness, and counterexample to literal `SatzPMPUHA` in Section 3.2
(`3-2-PMP.tex:1-69`) of Nico Tauchnitz's monograph *Optimal control problems with free right end
point* (`arXiv:2503.07134v1`) under standard Lean axioms. The repaired maximum principles and Arrow
sufficiency conditions are in `InfiniteHorizonPMP`.

## Main declarations

* `InfiniteHorizonControlProblem`, `InfiniteHorizonControlProblem.HasObjective`,
  `InfiniteHorizonControlProblem.objective`, `InfiniteHorizonControlProblem.IsAdmissible`,
  `InfiniteHorizonControlProblem.IsStrongLocalMin`,
  `InfiniteHorizonControlProblem.IsLipRegularWith`, `InfiniteHorizonControlProblem.IsLipRegular`,
  `InfiniteHorizonControlProblem.IsLimRegular`: infinite-horizon discounted control problem setup,
  convergence-explicit objectives, admissibility, and strip/limit regularity.
* `infiniteHorizonPontryagin`, `infiniteHorizonHamiltonian`,
  `gradient_infiniteHorizonPontryagin`, `existsUnique_infiniteHorizon_adjoint`: discounted
  Pontryagin function, maximized Hamiltonian, and unique vanishing adjoint trajectory in
  `PC₁([0, ∞), E)`.
* `satzPMPUHA_counterexample`: refutation of the literal infinite-horizon maximum principle
  `SatzPMPUHA` on `φ(t, x, u) = u + x^2 / (1 + x^2)`, `f(t, x, u) = u - 2x`, `U = [0, 1]`, `ϱ = 1`.

## Source correspondence

* `3-0-UnendlicherHorizont.tex`: `InfiniteHorizonControlProblem` and infinite-horizon framing.
* `3-2-PMP.tex` (lines 1–45, 79–89): setup, regularity, `existsUnique_infiniteHorizon_adjoint`.
* `3-2-PMP.tex` (`SatzPMPUHA`, lines 46–69): `satzPMPUHA_counterexample`.

## Formalization notes

* `3-2-PMP.tex:46-69` (`SatzPMPUHA`): the literal theorem is false because
  `IsAdmissible ∩ IsLipRegular ∩ IsLimRegular` neither guarantees global existence nor uniform
  convergence of needle-varied trajectories on `[0, ∞)` (counterexample in
  `satzPMPUHA_counterexample`). Repaired in `InfiniteHorizonPMP`.
* Because Mathlib's `limUnder atTop` on `ℝ` totalizes non-convergent limits to `0`,
  `InfiniteHorizonControlProblem.IsStrongLocalMin` and `infinite_horizon_arrow_sufficient` use
  `InfiniteHorizonControlProblem.HasObjective` to explicitly require convergence of the improper
  objective integral.
-/

public section

namespace Papers.arxiv_2503_07134

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Auxiliary Half-Line, Calculus, Integrability, and `IntegrableOn` Gronwall Helpers -/

section AuxHelpers

private lemma isPiecewiseContinuousOn_comp_halfLine_tube {E X Z : Type*} [NormedAddCommGroup E]
    [TopologicalSpace X] [TopologicalSpace Z] {G : ℝ × E × X → Z} {x xStar : ℝ → E}
    {u : ℝ → X} {U₁ : Set X} {T γ : ℝ} (hU₁ : IsClosed U₁)
    (hG : ContinuousOn G {q | 0 ≤ q.1 ∧ ‖q.2.1 - xStar q.1‖ < γ ∧ q.2.2 ∈ U₁})
    (hx : ContinuousOn x (Ici 0)) (hx_mem : ∀ t ≥ 0, ‖x t - xStar t‖ < γ)
    (hu : IsPiecewiseContinuousOn u 0 T) (hu_mem : ∀ t ∈ Icc 0 T, u t ∈ U₁) :
    IsPiecewiseContinuousOn (fun t ↦ G (t, x t, u t)) 0 T := by
  obtain ⟨S, hS, hw_c, hw_j⟩ := hu
  refine ⟨S, hS, fun t ht ↦ ContinuousWithinAt.comp (g := G) (f := fun s ↦ (s, x s, u s))
    (hG _ ⟨ht.1.1, hx_mem t ht.1.1, hu_mem t ht.1⟩)
    (continuousWithinAt_id.prodMk (((hx t ht.1.1).mono Icc_subset_Ici_self).prodMk (hw_c t ht)))
    (fun s hs ↦ ⟨hs.1, hx_mem s hs.1, hu_mem s hs⟩), fun r hr ↦ ?_⟩
  have hr_oo := hS hr
  obtain ⟨hw_R, l, hw_L⟩ := hw_j r hr
  have hx_at : ContinuousAt x r := (hx r hr_oo.1.le).continuousAt (Ici_mem_nhds hr_oo.1)
  have hl_mem : l ∈ U₁ := hU₁.mem_of_tendsto hw_L <| by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hr_oo.1), self_mem_nhdsWithin] with s h1 h2
    exact hu_mem s ⟨h1.le, h2.le.trans hr_oo.2.le⟩
  refine ⟨(hG _ ⟨hr_oo.1.le, hx_mem r hr_oo.1.le, hu_mem r (Ioo_subset_Icc_self hr_oo)⟩).tendsto
    |>.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (continuousWithinAt_id.prodMk (hx_at.continuousWithinAt.prodMk hw_R)) (by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr_oo.2), self_mem_nhdsWithin] with s h1
          h2
        exact ⟨hr_oo.1.le.trans h2, hx_mem s (hr_oo.1.le.trans h2),
          hu_mem s ⟨hr_oo.1.le.trans h2, h1.le⟩⟩)),
    G (r, x r, l), (hG _ ⟨hr_oo.1.le, hx_mem r hr_oo.1.le, hl_mem⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds
          ((hx_at.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds hw_L)) (by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hr_oo.1), self_mem_nhdsWithin] with s
            h1 h2
          exact ⟨h1.le, hx_mem s h1.le, hu_mem s ⟨h1.le, h2.le.trans hr_oo.2.le⟩⟩))⟩

/-- Composition along a continuous trajectory inside the `γ`-tube and a locally piecewise-continuous
control taking values in a closed set `U₁` preserves local piecewise continuity on `[0, ∞)`. -/
lemma isLocallyPiecewiseContinuousHalfLine_comp_tube {E X Z : Type*} [NormedAddCommGroup E]
    [TopologicalSpace X] [TopologicalSpace Z] {G : ℝ × E × X → Z} {x xStar : ℝ → E}
    {u : ℝ → X} {U₁ : Set X} {γ : ℝ} (hU₁ : IsClosed U₁)
    (hG : ContinuousOn G {q | 0 ≤ q.1 ∧ ‖q.2.1 - xStar q.1‖ < γ ∧ q.2.2 ∈ U₁})
    (hx : ContinuousOn x (Ici 0)) (hx_mem : ∀ t ≥ 0, ‖x t - xStar t‖ < γ)
    (hu : IsLocallyPiecewiseContinuousHalfLine u) (hu_mem : ∀ t ≥ 0, u t ∈ U₁) :
    IsLocallyPiecewiseContinuousHalfLine (fun t ↦ G (t, x t, u t)) :=
  isLocallyPiecewiseContinuousHalfLine_iff_exists_gt.mpr fun _ hT₀ ↦
    let ⟨T, hT_gt, hu_T⟩ := hu.exists_isPiecewiseContinuousOn_gt hT₀
    ⟨T, hT_gt, isPiecewiseContinuousOn_comp_halfLine_tube hU₁ hG hx hx_mem hu_T
      fun t ht ↦ hu_mem t ht.1⟩

/-- Pointwise combination of two locally piecewise-continuous half-line functions by a jointly
continuous map `φ` is locally piecewise continuous on `[0, ∞)`. -/
lemma isLocallyPiecewiseContinuousHalfLine_map₂ {E₁ E₂ E₃ : Type*} [TopologicalSpace E₁]
    [TopologicalSpace E₂] [TopologicalSpace E₃] {φ : E₁ → E₂ → E₃}
    (hφ : Continuous (fun p : E₁ × E₂ ↦ φ p.1 p.2)) {f₁ : ℝ → E₁} {f₂ : ℝ → E₂}
    (h₁ : IsLocallyPiecewiseContinuousHalfLine f₁)
    (h₂ : IsLocallyPiecewiseContinuousHalfLine f₂) :
    IsLocallyPiecewiseContinuousHalfLine (fun t ↦ φ (f₁ t) (f₂ t)) := by
  classical
  refine ⟨fun t ht ↦ hφ.continuousAt.comp_continuousWithinAt ((h₁.1 t ht).prodMk (h₂.1 t ht)),
    fun t ht ↦ ?_, fun T hT ↦ ?_⟩
  · obtain ⟨l₁, hl₁⟩ := h₁.2.1 t ht; obtain ⟨l₂, hl₂⟩ := h₂.2.1 t ht
    exact ⟨φ l₁ l₂, (hφ.tendsto (l₁, l₂)).comp (hl₁.prodMk_nhds hl₂)⟩
  · obtain ⟨S₁, hS₁⟩ := h₁.2.2 T hT; obtain ⟨S₂, hS₂⟩ := h₂.2.2 T hT
    refine ⟨S₁ ∪ S₂, fun t ht ↦ ?_⟩
    simp only [Finset.coe_union, Set.mem_sdiff, mem_union, not_or] at ht
    exact ContinuousWithinAt.comp (g := fun p : E₁ × E₂ ↦ φ p.1 p.2)
      (f := fun s ↦ (f₁ s, f₂ s)) hφ.continuousAt.continuousWithinAt
      ((hS₁ t ⟨ht.1, ht.2.1⟩).prodMk (hS₂ t ⟨ht.1, ht.2.2⟩)) (mapsTo_univ _ _)

/-- Locally piecewise-continuous half-line functions are strongly measurable on `[0, ∞)`. -/
lemma aestronglyMeasurable_Ici_of_halfLine {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : IsLocallyPiecewiseContinuousHalfLine f) :
    AEStronglyMeasurable f (volume.restrict (Ici (0 : ℝ))) := by
  choose T hT_gt hT_pc using fun n : ℕ ↦ hf.exists_isPiecewiseContinuousOn_gt (Nat.cast_nonneg n)
  have hcov : Ici (0 : ℝ) = ⋃ n : ℕ, Icc 0 (T n) := by
    ext t; simp only [mem_Ici, mem_iUnion, mem_Icc]
    exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_gt t; ⟨n, ht, hn.le.trans (hT_gt n).le⟩,
      fun ⟨_, hn⟩ ↦ hn.1⟩
  rw [hcov, aestronglyMeasurable_iUnion_iff]; exact fun n ↦ (hT_pc n).aestronglyMeasurable

/-- Exponential decay `‖g(t)‖ ≤ C e^{-ϱ t}` (`ϱ > 0`) for a strongly measurable function on
`[0, ∞)` implies Bochner integrability on `[0, ∞)`. -/
lemma integrableOn_exp_mul_of_bdd {E : Type*} [NormedAddCommGroup E] {g : ℝ → E}
    {ϱ : ℝ} (C : ℝ) (hϱ : 0 < ϱ)
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ici 0)))
    (hg_bdd : ∀ t ≥ 0, ‖g t‖ ≤ C * Real.exp (-ϱ * t)) : IntegrableOn g (Ici 0) :=
  Integrable.mono' (IntegrableOn.congr_set_ae
    ((integrableOn_exp_mul_Ioi (by linarith : -ϱ < 0) 0).const_mul C) Ioi_ae_eq_Ici.symm)
    hg_meas (by filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht; exact hg_bdd t ht)

private lemma intervalIntegral_deriv_eq_sub_pc1_hl {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g : ℝ → E} {a b u v : ℝ}
    (hg : TauCeti.IsPiecewiseC1On g a b) (hab : a ≤ b) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    ∫ s in u..v, deriv g s = g v - g u := by
  wlog huv : u ≤ v generalizing u v
  · rw [intervalIntegral.integral_symm, this hv hu (le_of_not_ge huv), neg_sub]
  obtain ⟨pg, _, hgC1⟩ := hg.exists_breakpoints; rw [uIcc_of_le hab] at hgC1
  refine TauCeti.Icc_induction_of_disjoint_Ioo (p := pg) (s := Icc a b)
    (Q := fun c d ↦ ∫ s in c..d, deriv g s = g d - g c) (fun c d hcd hsub hdisj ↦ ?_)
    (fun c m d hcm hmd hsub h1 h2 ↦ ?_) huv (Icc_subset_Icc hu.1 hv.2)
  · have hC1 := hgC1 c d hsub hdisj
    refine intervalIntegral.integral_deriv_eq_sub_uIoo (uIcc_of_le hcd ▸ hC1.continuousOn)
      (fun s hs ↦ by
        rw [uIoo_of_le hcd] at hs
        exact (hC1.differentiableOn one_ne_zero).differentiableAt (Icc_mem_nhds hs.1 hs.2))
      (hg.intervalIntegrable_deriv.mono_set (uIcc_subset_uIcc
        (uIcc_of_le hab ▸ hsub (left_mem_Icc.mpr hcd))
        (uIcc_of_le hab ▸ hsub (right_mem_Icc.mpr hcd))))
  · have hs1 := hg.intervalIntegrable_deriv.mono_set (uIcc_subset_uIcc
      (uIcc_of_le hab ▸ hsub (left_mem_Icc.mpr (hcm.trans hmd))) (uIcc_of_le hab ▸ hsub ⟨hcm, hmd⟩))
    have hs2 := hg.intervalIntegrable_deriv.mono_set (uIcc_subset_uIcc
      (uIcc_of_le hab ▸ hsub ⟨hcm, hmd⟩)
      (uIcc_of_le hab ▸ hsub (right_mem_Icc.mpr (hcm.trans hmd))))
    rw [← intervalIntegral.integral_add_adjacent_intervals hs1 hs2, h1, h2]; abel

/-- Fundamental theorem of calculus on `[u, v] ⊆ [a, b]` for piecewise-`C¹` functions with
derivative `g` outside a finite set. -/
lemma intervalIntegral_eq_sub_of_pc1_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {y g : ℝ → E} {a b u v : ℝ}
    (hy : TauCeti.IsPiecewiseC1On y a b) (hab : a ≤ b)
    {F : Finset ℝ} (hF : ∀ t ∈ Ioo a b \ (F : Set ℝ), HasDerivAt y (g t) t)
    (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) : ∫ s in u..v, g s = y v - y u := by
  rw [← intervalIntegral_deriv_eq_sub_pc1_hl hy hab hu hv]
  refine intervalIntegral.integral_congr_ae ?_
  have hae : ∀ᵐ s ∂volume, s ∉ ((F : Set ℝ) ∪ {a, b}) :=
    compl_mem_ae_iff.mpr (by simpa using
      (F.finite_toSet.union (Set.toFinite {a, b})).measure_zero volume)
  filter_upwards [hae] with s hs_not hs_mem
  have hs_Icc : s ∈ Icc a b :=
    (uIcc_of_le hab ▸ uIcc_subset_uIcc (uIcc_of_le hab ▸ hu) (uIcc_of_le hab ▸ hv))
      (uIoc_subset_uIcc hs_mem)
  exact ((hF s ⟨⟨hs_Icc.1.lt_of_ne' (fun h ↦ hs_not (Or.inr (Or.inl h))),
    hs_Icc.2.lt_of_ne (fun h ↦ hs_not (Or.inr (Or.inr h)))⟩,
    fun h ↦ hs_not (Or.inl h)⟩).deriv).symm

/-- Gronwall inequality for a nonnegative `IntegrableOn` kernel `L_fn` on `[τ, d]`. -/
theorem gronwall_integrableOn_nonneg_right {u L_fn : ℝ → ℝ} {τ d δ : ℝ}
    (hτd : τ ≤ d) (hu : ContinuousOn u (Icc τ d)) (hu0 : ∀ t ∈ Icc τ d, 0 ≤ u t)
    (hL_int : IntegrableOn L_fn (Icc τ d)) (hL0 : ∀ t ∈ Icc τ d, 0 ≤ L_fn t)
    (hδ : 0 ≤ δ) (hbound : ∀ t ∈ Icc τ d, u t ≤ δ + ∫ s in τ..t, L_fn s * u s) :
    ∀ t ∈ Icc τ d, u t ≤ δ * Real.exp (∫ s in τ..t, L_fn s) := by
  obtain ⟨U₀, hU₀⟩ := isCompact_Icc.bddAbove_image hu
  let U : ℝ := max U₀ 1
  have hu_U : ∀ s ∈ Icc τ d, u s ≤ U :=
    fun s hs ↦ (hU₀ (mem_image_of_mem u hs)).trans (le_max_left _ _)
  have hstep : ∀ t ∈ Icc τ d, ∀ η > 0,
      u t ≤ (δ + U * η) * Real.exp ((∫ s in τ..t, L_fn s) + η) := by
    intro t ht η hη
    obtain ⟨g₀, hg₀_int, hg₀_i⟩ :=
      (hL_int.integrable_indicator measurableSet_Icc).exists_boundedContinuous_integral_sub_le hη
    let g : ℝ → ℝ := fun s ↦ max (g₀ s) 0
    have hg_cont : Continuous g := g₀.continuous.max continuous_const
    have hdiff_int : IntegrableOn (fun s ↦ |L_fn s - g s|) (Icc τ d) :=
      (hL_int.sub hg_cont.continuousOn.integrableOn_Icc).norm
    have hdiff_err : ∫ s in Icc τ d, |L_fn s - g s| ≤ η := by
      have h1 : ∫ s in Icc τ d, |L_fn s - g s| ≤
          ∫ s in Icc τ d, |(Icc τ d).indicator L_fn s - g₀ s| := by
        refine setIntegral_mono_on hdiff_int
          ((hL_int.integrable_indicator measurableSet_Icc).sub hg₀_i).norm.integrableOn
          measurableSet_Icc fun s hs ↦ ?_
        rw [indicator_of_mem hs]
        rcases le_total 0 (g₀ s) with h | h
        · simp [g, max_eq_left h]
        · simp only [g, max_eq_right h, sub_zero, abs_of_nonneg (hL0 s hs)]
          rw [abs_of_nonneg (sub_nonneg.mpr (h.trans (hL0 s hs)))]; linarith
      exact h1.trans ((setIntegral_le_integral
        ((hL_int.integrable_indicator measurableSet_Icc).sub hg₀_i).norm
        (Eventually.of_forall fun _ ↦ abs_nonneg _)).trans hg₀_int)
    have hsub_err {s : ℝ} (hs : s ∈ Icc τ d) : ∫ r in τ..s, |L_fn r - g r| ≤ η := by
      rw [intervalIntegral.integral_of_le hs.1]
      exact (setIntegral_mono_set hdiff_int (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Eventually.of_forall (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)))).trans
        hdiff_err
    have hL_ii := (intervalIntegrable_iff_integrableOn_Icc_of_le hτd).mpr hL_int
    have hg_ii : IntervalIntegrable g volume τ d := hg_cont.intervalIntegrable τ d
    have hLu_d : IntervalIntegrable (fun r ↦ L_fn r * u r) volume τ d := by
      rw [show (fun r ↦ L_fn r * u r) = fun r ↦ u r * L_fn r from funext fun _ ↦ mul_comm _ _]
      exact hL_ii.continuousOn_mul (uIcc_of_le hτd ▸ hu)
    have hgu_d : IntervalIntegrable (fun r ↦ g r * u r) volume τ d :=
      ((hg_cont.continuousOn.mono (subset_univ _)).mul hu).intervalIntegrable_of_Icc hτd
    have hsub_u {s : ℝ} (hs : s ∈ Icc τ d) :=
      uIcc_subset_uIcc left_mem_uIcc (uIcc_of_le hτd ▸ hs)
    have hu_g (s : ℝ) (hs : s ∈ Icc τ d) : u s ≤ (δ + U * η) + ∫ r in τ..s, g r * u r := by
      have hdiff_u : ∫ r in τ..s, (L_fn r * u r - g r * u r) ≤ ∫ r in τ..s, |L_fn r - g r| * U := by
        refine intervalIntegral.integral_mono_on hs.1
          ((hLu_d.mono_set (hsub_u hs)).sub (hgu_d.mono_set (hsub_u hs)))
          (((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
            (hdiff_int.mono_set (Icc_subset_Icc_right hs.2))).mul_const U) fun r hr ↦ ?_
        calc L_fn r * u r - g r * u r = (L_fn r - g r) * u r := by ring
          _ ≤ |L_fn r - g r| * u r :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (hu0 r ⟨hr.1, hr.2.trans hs.2⟩)
          _ ≤ |L_fn r - g r| * U :=
              mul_le_mul_of_nonneg_left (hu_U r ⟨hr.1, hr.2.trans hs.2⟩) (abs_nonneg _)
      rw [intervalIntegral.integral_sub (hLu_d.mono_set (hsub_u hs))
        (hgu_d.mono_set (hsub_u hs))] at hdiff_u
      have h_err : ∫ r in τ..s, |L_fn r - g r| * U ≤ U * η := by
        rw [intervalIntegral.integral_mul_const, mul_comm _ U]
        exact mul_le_mul_of_nonneg_left (hsub_err hs) (by positivity)
      linarith [hbound s hs]
    let H : ℝ → ℝ := fun s ↦ (δ + U * η) + ∫ r in τ..s, g r * u r
    let G : ℝ → ℝ := fun s ↦ ∫ r in τ..s, g r
    let Φ : ℝ → ℝ := fun s ↦ H s * Real.exp (-G s)
    have hH_c : ContinuousOn H (Icc τ d) := continuousOn_const.add
      ((intervalIntegral.continuousOn_primitive_interval' hgu_d left_mem_uIcc).mono
        (uIcc_of_le hτd).superset)
    have hG_c : ContinuousOn G (Icc τ d) :=
      (intervalIntegral.continuousOn_primitive_interval' hg_ii left_mem_uIcc).mono
        (uIcc_of_le hτd).superset
    have hΦ_d : ∀ s ∈ interior (Icc τ d), HasDerivAt Φ
        (g s * Real.exp (-G s) * (u s - H s)) s := fun s hs ↦ by
      rw [interior_Icc] at hs
      have hH_d : HasDerivAt H (g s * u s) s :=
        (intervalIntegral.integral_hasDerivAt_right
          (hgu_d.mono_set (hsub_u (Ioo_subset_Icc_self hs)))
          ⟨Icc τ d, Icc_mem_nhds hs.1 hs.2,
            (hg_cont.continuousOn.mul hu).aestronglyMeasurable measurableSet_Icc⟩
          ((hg_cont.continuousOn.mul hu).continuousAt (Icc_mem_nhds hs.1 hs.2))).const_add _
      have hG_d : HasDerivAt G (g s) s :=
        intervalIntegral.integral_hasDerivAt_right
          (hg_ii.mono_set (hsub_u (Ioo_subset_Icc_self hs)))
          ⟨univ, univ_mem, hg_cont.aestronglyMeasurable⟩ hg_cont.continuousAt
      refine (hH_d.mul hG_d.neg.exp).congr_deriv ?_; simp only [Pi.neg_apply]; ring
    have hΦ_anti : AntitoneOn Φ (Icc τ d) :=
      antitoneOn_of_deriv_nonpos (convex_Icc τ d)
        (hH_c.mul (Real.continuous_exp.comp_continuousOn hG_c.neg))
        (fun s hs ↦ (hΦ_d s hs).differentiableAt.differentiableWithinAt) fun s hs ↦ by
          rw [(hΦ_d s hs).deriv]
          have hs' : s ∈ Ioo τ d := by rwa [interior_Icc] at hs
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
            (sub_nonpos.mpr (hu_g s (Ioo_subset_Icc_self hs')))
    have hΦ_le := hΦ_anti (left_mem_Icc.mpr hτd) ht ht.1
    simp only [Φ, H, G, intervalIntegral.integral_same, add_zero, neg_zero, Real.exp_zero,
      mul_one] at hΦ_le
    have hH_le : H t ≤ (δ + U * η) * Real.exp (G t) := by
      have h1 : H t = Φ t * Real.exp (G t) := by
        dsimp [Φ]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      rw [h1]; exact mul_le_mul_of_nonneg_right hΦ_le (Real.exp_pos _).le
    have hG_le : G t ≤ (∫ s in τ..t, L_fn s) + η := by
      have h1 : G t - ∫ s in τ..t, L_fn s ≤ ∫ s in τ..t, |L_fn s - g s| := by
        rw [← intervalIntegral.integral_sub (hg_ii.mono_set (hsub_u ht))
          (hL_ii.mono_set (hsub_u ht))]
        refine intervalIntegral.integral_mono_on ht.1
          ((hg_ii.mono_set (hsub_u ht)).sub (hL_ii.mono_set (hsub_u ht)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            (hdiff_int.mono_set (Icc_subset_Icc_right ht.2))) fun s _ ↦ ?_
        rw [abs_sub_comm]; exact le_abs_self _
      linarith [hsub_err ht]
    calc u t ≤ H t := hu_g t ht
      _ ≤ (δ + U * η) * Real.exp (G t) := hH_le
      _ ≤ (δ + U * η) * Real.exp ((∫ s in τ..t, L_fn s) + η) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hG_le) (by positivity)
  intro t ht
  have hcont : Continuous fun η : ℝ ↦ (δ + U * η) * Real.exp ((∫ s in τ..t, L_fn s) + η) := by
    fun_prop
  have hlim : Tendsto (fun η : ℝ ↦ (δ + U * η) * Real.exp ((∫ s in τ..t, L_fn s) + η))
      (𝓝[>] 0) (𝓝 (δ * Real.exp (∫ s in τ..t, L_fn s))) := by
    simpa [mul_zero, add_zero] using
      (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) ↦ hstep t ht η hη)

end AuxHelpers

/-! ### Infinite-Horizon Control Problem Setup, Regularity, and Adjoint Trajectory -/

section ProblemSetup

/-- Data of an infinite-horizon discounted optimal control problem (`UHA1`–`UHA3`) with
exponential discount rate `ϱ > 0`, running cost `f(t, x, u)`, dynamics `φ(t, x, u)`, initial
state `x₀`, and control constraint set `U`. -/
structure InfiniteHorizonControlProblem (E X : Type*) where
  /-- Prescribed initial state `x(0) = x₀`. -/ x₀ : E
  /-- Control constraint set `U ⊆ X`. -/ U : Set X
  /-- Discount rate `ϱ > 0`. -/ ϱ : ℝ
  /-- Undiscounted running cost `f(t, x, u)`. -/ f : ℝ → E → X → ℝ
  /-- State dynamics `φ(t, x, u)`. -/ φ : ℝ → E → X → E

/-- Convergence predicate stating that the improper discounted objective integral of `(x, u)`
converges to `val` as `T → ∞`. -/
def InfiniteHorizonControlProblem.HasObjective {E X : Type*}
    (P : InfiniteHorizonControlProblem E X) (x : ℝ → E) (u : ℝ → X) (val : ℝ) : Prop :=
  Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Real.exp (-P.ϱ * t) * P.f t (x t) (u t))
    atTop (𝓝 val)

/-- Unapplied definitional unfolding of `InfiniteHorizonControlProblem.HasObjective`. -/
lemma InfiniteHorizonControlProblem.hasObjective_def {E X : Type*}
    (P : InfiniteHorizonControlProblem E X) (x : ℝ → E) (u : ℝ → X) :
    P.HasObjective x u = fun val ↦
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Real.exp (-P.ϱ * t) * P.f t (x t) (u t))
        atTop (𝓝 val) := by rfl

/-- Equivalence characterization of `InfiniteHorizonControlProblem.HasObjective`. -/
@[simp, grind =] lemma InfiniteHorizonControlProblem.hasObjective_iff {E X : Type*}
    (P : InfiniteHorizonControlProblem E X) (x : ℝ → E) (u : ℝ → X) (val : ℝ) :
    P.HasObjective x u val ↔
      Tendsto (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Real.exp (-P.ϱ * t) * P.f t (x t) (u t))
        atTop (𝓝 val) := Iff.rfl

/-- Infinite-horizon objective functional `J(x, u) = lim_{T → ∞} ∫_0^T e^{-ϱ t} f(t, x, u) dt`. -/
noncomputable def InfiniteHorizonControlProblem.objective {E X : Type*}
    (P : InfiniteHorizonControlProblem E X) (x : ℝ → E) (u : ℝ → X) : ℝ :=
  limUnder atTop (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Real.exp (-P.ϱ * t) * P.f t (x t) (u t))

/-- Unapplied definitional unfolding of `InfiniteHorizonControlProblem.objective`. -/
lemma InfiniteHorizonControlProblem.objective_def {E X : Type*}
    (P : InfiniteHorizonControlProblem E X) :
    P.objective = fun x u ↦
      limUnder atTop (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Real.exp (-P.ϱ * t) * P.f t (x t) (u t)) := by
  rfl

/-- Evaluation formula for `InfiniteHorizonControlProblem.objective`. -/
@[simp, grind =] lemma InfiniteHorizonControlProblem.objective_apply {E X : Type*}
    (P : InfiniteHorizonControlProblem E X) (x : ℝ → E) (u : ℝ → X) :
    P.objective x u =
      limUnder atTop (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Real.exp (-P.ϱ * t) * P.f t (x t) (u t)) := by
  rfl

/-- If `P.HasObjective x u val`, then `P.objective x u = val`. -/
theorem InfiniteHorizonControlProblem.HasObjective.objective_eq {E X : Type*}
    {P : InfiniteHorizonControlProblem E X} {x : ℝ → E} {u : ℝ → X} {val : ℝ}
    (h : P.HasObjective x u val) : P.objective x u = val :=
  h.limUnder_eq

/-- If the discounted integrand is Bochner integrable on `[0, ∞)`, then the objective converges to
its improper integral over `(0, ∞)`. -/
theorem InfiniteHorizonControlProblem.hasObjective_of_integrableOn {E X : Type*}
    (P : InfiniteHorizonControlProblem E X) {x : ℝ → E} {u : ℝ → X}
    (h : IntegrableOn (fun t ↦ Real.exp (-P.ϱ * t) * P.f t (x t) (u t)) (Ici 0)) :
    P.HasObjective x u (∫ t in Ioi (0 : ℝ), Real.exp (-P.ϱ * t) * P.f t (x t) (u t)) :=
  intervalIntegral_tendsto_integral_Ioi 0 (h.mono_set Ioi_subset_Ici_self) tendsto_id

/-- Admissibility class `𝒜^𝒰_adm`: `(x, u) ∈ PC₁([0, ∞), E) × PC([0, ∞), U)` with `x 0 = P.x₀`
solving `x'(t) = φ(t, x(t), u(t))` outside finitely many points on every bounded `(0, T)`. -/
def InfiniteHorizonControlProblem.IsAdmissible {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup X] (P : InfiniteHorizonControlProblem E X)
    (x : ℝ → E) (u : ℝ → X) : Prop :=
  IsPiecewiseC1HalfLine x ∧ IsPiecewiseContinuousHalfLine u ∧ MapsTo u (Ici 0) P.U ∧
  x 0 = P.x₀ ∧ ∀ T > 0, ∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo 0 T ∧
    ∀ t ∈ Ioo 0 T \ (F : Set ℝ), HasDerivAt x (P.φ t (x t) (u t)) t

/-- Unapplied definitional unfolding of `InfiniteHorizonControlProblem.IsAdmissible`. -/
lemma InfiniteHorizonControlProblem.isAdmissible_def {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup X] (P : InfiniteHorizonControlProblem E X) :
    P.IsAdmissible = fun x u ↦
      IsPiecewiseC1HalfLine x ∧ IsPiecewiseContinuousHalfLine u ∧ MapsTo u (Ici 0) P.U ∧
      x 0 = P.x₀ ∧ ∀ T > 0, ∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo 0 T ∧
        ∀ t ∈ Ioo 0 T \ (F : Set ℝ), HasDerivAt x (P.φ t (x t) (u t)) t := by rfl

/-- Equivalence characterization of `InfiniteHorizonControlProblem.IsAdmissible`. -/
@[simp, grind =] lemma InfiniteHorizonControlProblem.isAdmissible_iff {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
    (P : InfiniteHorizonControlProblem E X) (x : ℝ → E) (u : ℝ → X) :
    P.IsAdmissible x u ↔
      IsPiecewiseC1HalfLine x ∧ IsPiecewiseContinuousHalfLine u ∧ MapsTo u (Ici 0) P.U ∧
      x 0 = P.x₀ ∧ ∀ T > 0, ∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo 0 T ∧
        ∀ t ∈ Ioo 0 T \ (F : Set ℝ), HasDerivAt x (P.φ t (x t) (u t)) t := Iff.rfl

/-- Any admissible process `(x, u)` satisfies the Volterra integral equation
`x(t) = P.x₀ + ∫_0^t φ(s, x(s), u(s)) ds` for all `t ≥ 0`. -/
theorem InfiniteHorizonControlProblem.IsAdmissible.integral_eq {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup X]
    {P : InfiniteHorizonControlProblem E X} {x : ℝ → E} {u : ℝ → X}
    (hadm : P.IsAdmissible x u) {t : ℝ} (ht : 0 ≤ t) :
    x t = P.x₀ + ∫ s in (0 : ℝ)..t, P.φ s (x s) (u s) := by
  obtain ⟨hx_pc1, _, _, hx₀, hode⟩ := (P.isAdmissible_iff _ _).mp hadm
  obtain ⟨F, _, hF⟩ := hode (t + 1) (by linarith)
  rw [intervalIntegral_eq_sub_of_pc1_hasDerivAt (hx_pc1.2 (t + 1) (by linarith)) (by linarith) hF
    (left_mem_Icc.mpr (by linarith)) ⟨ht, by linarith⟩, hx₀]; abel

/-- Bounded integral solutions with locally piecewise-continuous right-hand side `φ(·, x ·, u ·)`
are admissible. -/
theorem InfiniteHorizonControlProblem.isAdmissible_of_integral_eq {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup X]
    (P : InfiniteHorizonControlProblem E X) {x : ℝ → E} {u : ℝ → X}
    (hx_bdd : ∃ C : ℝ, ∀ t ≥ 0, ‖x t‖ ≤ C) (hu : IsPiecewiseContinuousHalfLine u)
    (hu_mem : MapsTo u (Ici 0) P.U)
    (hφ : IsLocallyPiecewiseContinuousHalfLine (fun t ↦ P.φ t (x t) (u t)))
    (hint : ∀ t ≥ 0, x t = P.x₀ + ∫ s in (0 : ℝ)..t, P.φ s (x s) (u s)) :
    P.IsAdmissible x u := by
  have hx_pc1 : IsPiecewiseC1HalfLine x := ⟨hx_bdd, fun T hT ↦ by
    obtain ⟨T', hTT', hφ_pc⟩ := hφ.exists_isPiecewiseContinuousOn_gt hT
    exact (((TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const).add
      (intervalIntegral_isPiecewiseContinuousOn_isPiecewiseC1On hφ_pc (hT.trans hTT'.le))).congr
      (fun t ht' ↦ by rw [uIcc_of_le (hT.trans hTT'.le)] at ht'; exact hint t ht'.1)).mono
      (uIcc_of_le (hT.trans hTT'.le) ▸ uIcc_of_le hT ▸ Icc_subset_Icc_right hTT'.le)⟩
  refine (P.isAdmissible_iff _ _).mpr ⟨hx_pc1, hu, hu_mem, by simpa using hint 0 le_rfl,
    fun T hT ↦ ?_⟩
  obtain ⟨T', hTT', hφ_pc⟩ := hφ.exists_isPiecewiseContinuousOn_gt hT.le
  have hT' : 0 < T' := hT.trans hTT'
  obtain ⟨F, _, hF⟩ := exists_finset_pwDeriv_eq_deriv (hx_pc1.2 T' hT'.le) hT'.le
  refine ⟨F.filter (· ∈ Ioo 0 T), fun t ht ↦ (Finset.mem_filter.mp ht).2, fun t ht ↦ ?_⟩
  have ht_oo : t ∈ Ioo 0 T' := ⟨ht.1.1, ht.1.2.trans hTT'⟩
  obtain ⟨hd, heq⟩ := hF t ⟨ht_oo, fun hm ↦ ht.2 (Finset.mem_filter.mpr ⟨hm, ht.1⟩)⟩
  have hrepr : pwDeriv x T' t = P.φ t (x t) (u t) := by
    rw [pwDeriv_congr hT' (fun s hs ↦ hint s hs.1) (Ioo_subset_Icc_self ht_oo),
      pwDeriv_of_lt ht_oo.2, derivWithin_const_add P.x₀, ← pwDeriv_of_lt ht_oo.2,
      pwDeriv_intervalIntegral_eq_of_mem_Icc hφ_pc hT' (Ioo_subset_Icc_self ht_oo)]
  exact (hrepr ▸ heq) ▸ hd.hasDerivAt

/-- Strong local minimum on `[0, ∞)` with explicit objective convergence. -/
def InfiniteHorizonControlProblem.IsStrongLocalMin {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup X] (P : InfiniteHorizonControlProblem E X)
    (xStar : ℝ → E) (uStar : ℝ → X) : Prop :=
  P.IsAdmissible xStar uStar ∧ (∃ v : ℝ, P.HasObjective xStar uStar v) ∧
  ∃ ε > 0, ∀ x u, P.IsAdmissible x u → (∀ t ≥ 0, ‖x t - xStar t‖ < ε) →
    ∃ v : ℝ, P.HasObjective x u v ∧ P.objective xStar uStar ≤ v

/-- Equivalence characterization of `InfiniteHorizonControlProblem.IsStrongLocalMin`. -/
@[simp, grind =] lemma InfiniteHorizonControlProblem.isStrongLocalMin_iff {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
    (P : InfiniteHorizonControlProblem E X) (xStar : ℝ → E) (uStar : ℝ → X) :
    P.IsStrongLocalMin xStar uStar ↔
      P.IsAdmissible xStar uStar ∧ (∃ v : ℝ, P.HasObjective xStar uStar v) ∧
      ∃ ε > 0, ∀ x u, P.IsAdmissible x u → (∀ t ≥ 0, ‖x t - xStar t‖ < ε) →
        ∃ v : ℝ, P.HasObjective x u v ∧ P.objective xStar uStar ≤ v := Iff.rfl

/-- Half-line tube regularity `𝒜^𝒰_Lip` of radius `γ > 0`: for every compact set `U₁ ⊆ X`, `f`,
`φ`, `f_x`, and `φ_x` are bounded and jointly continuous on
`{(t, x, u) | 0 ≤ t ∧ ‖x - x*(t)‖ < γ ∧ u ∈ U₁}`, with `f` and `φ` Fréchet differentiable in
`x`. -/
def InfiniteHorizonControlProblem.IsLipRegularWith {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] (P : InfiniteHorizonControlProblem E X)
    (xStar : ℝ → E) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ U₁ : Set X, IsCompact U₁ →
    let S : Set (ℝ × E × X) := {q | 0 ≤ q.1 ∧ ‖q.2.1 - xStar q.1‖ < γ ∧ q.2.2 ∈ U₁}
    ContinuousOn (fun q : ℝ × E × X ↦ P.f q.1 q.2.1 q.2.2) S ∧
    ContinuousOn (fun q : ℝ × E × X ↦ P.φ q.1 q.2.1 q.2.2) S ∧
    (∃ C : ℝ, ∀ q ∈ S, |P.f q.1 q.2.1 q.2.2| ≤ C ∧ ‖P.φ q.1 q.2.1 q.2.2‖ ≤ C) ∧
    (∀ t ≥ 0, ∀ x' : E, ‖x' - xStar t‖ < γ → ∀ u ∈ U₁,
      DifferentiableAt ℝ (fun y ↦ P.f t y u) x' ∧ DifferentiableAt ℝ (fun y ↦ P.φ t y u) x') ∧
    ContinuousOn (fun q : ℝ × E × X ↦ fderiv ℝ (fun y ↦ P.f q.1 y q.2.2) q.2.1) S ∧
    ContinuousOn (fun q : ℝ × E × X ↦ fderiv ℝ (fun y ↦ P.φ q.1 y q.2.2) q.2.1) S ∧
    (∃ C : ℝ, ∀ q ∈ S,
      ‖fderiv ℝ (fun y ↦ P.f q.1 y q.2.2) q.2.1‖ ≤ C ∧
      ‖fderiv ℝ (fun y ↦ P.φ q.1 y q.2.2) q.2.1‖ ≤ C)

/-- Equivalence characterization of `InfiniteHorizonControlProblem.IsLipRegularWith`. -/
@[simp, grind =] lemma InfiniteHorizonControlProblem.isLipRegularWith_iff {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    (P : InfiniteHorizonControlProblem E X) (xStar : ℝ → E) (γ : ℝ) :
    P.IsLipRegularWith xStar γ ↔
      0 < γ ∧ ∀ U₁ : Set X, IsCompact U₁ →
        let S : Set (ℝ × E × X) := {q | 0 ≤ q.1 ∧ ‖q.2.1 - xStar q.1‖ < γ ∧ q.2.2 ∈ U₁}
        ContinuousOn (fun q : ℝ × E × X ↦ P.f q.1 q.2.1 q.2.2) S ∧
        ContinuousOn (fun q : ℝ × E × X ↦ P.φ q.1 q.2.1 q.2.2) S ∧
        (∃ C : ℝ, ∀ q ∈ S, |P.f q.1 q.2.1 q.2.2| ≤ C ∧ ‖P.φ q.1 q.2.1 q.2.2‖ ≤ C) ∧
        (∀ t ≥ 0, ∀ x' : E, ‖x' - xStar t‖ < γ → ∀ u ∈ U₁,
          DifferentiableAt ℝ (fun y ↦ P.f t y u) x' ∧ DifferentiableAt ℝ (fun y ↦ P.φ t y u) x') ∧
        ContinuousOn (fun q : ℝ × E × X ↦ fderiv ℝ (fun y ↦ P.f q.1 y q.2.2) q.2.1) S ∧
        ContinuousOn (fun q : ℝ × E × X ↦ fderiv ℝ (fun y ↦ P.φ q.1 y q.2.2) q.2.1) S ∧
        (∃ C : ℝ, ∀ q ∈ S,
          ‖fderiv ℝ (fun y ↦ P.f q.1 y q.2.2) q.2.1‖ ≤ C ∧
          ‖fderiv ℝ (fun y ↦ P.φ q.1 y q.2.2) q.2.1‖ ≤ C) := Iff.rfl

/-- Half-line tube regularity `𝒜^𝒰_Lip` around `x_*` for some radius `γ > 0`. -/
def InfiniteHorizonControlProblem.IsLipRegular {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] (P : InfiniteHorizonControlProblem E X)
    (xStar : ℝ → E) : Prop :=
  ∃ γ : ℝ, P.IsLipRegularWith xStar γ

/-- Equivalence characterization of `InfiniteHorizonControlProblem.IsLipRegular`. -/
@[simp, grind =] lemma InfiniteHorizonControlProblem.isLipRegular_iff {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    (P : InfiniteHorizonControlProblem E X) (xStar : ℝ → E) :
    P.IsLipRegular xStar ↔ ∃ γ : ℝ, P.IsLipRegularWith xStar γ := Iff.rfl

/-- Infinite-horizon integrability condition `𝒜^𝒰_lim`: `∫_0^∞ ‖φ_x(t, x(t), u(t))‖ dt < ∞`. -/
def InfiniteHorizonControlProblem.IsLimRegular {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (P : InfiniteHorizonControlProblem E X) (x : ℝ → E) (u : ℝ → X) : Prop :=
  IntegrableOn (fun t ↦ ‖fderiv ℝ (fun y ↦ P.φ t y (u t)) (x t)‖) (Ici 0)

/-- Equivalence characterization of `InfiniteHorizonControlProblem.IsLimRegular`. -/
@[simp, grind =] lemma InfiniteHorizonControlProblem.isLimRegular_iff {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (P : InfiniteHorizonControlProblem E X)
    (x : ℝ → E) (u : ℝ → X) :
    P.IsLimRegular x u ↔ IntegrableOn (fun t ↦ ‖fderiv ℝ (fun y ↦ P.φ t y (u t)) (x t)‖) (Ici 0) :=
  Iff.rfl

/-- Discounted infinite-horizon Pontryagin function
`H^𝒰(t, x, u, p) = ⟪p, φ(t, x, u)⟫_ℝ - e^{-ϱ t} f(t, x, u)`. -/
noncomputable def infiniteHorizonPontryagin {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : InfiniteHorizonControlProblem E X) (t : ℝ) (x : E) (u : X)
    (p : E) : ℝ :=
  ⟪p, P.φ t x u⟫_ℝ - Real.exp (-P.ϱ * t) * P.f t x u

/-- Unapplied definitional unfolding of `infiniteHorizonPontryagin`. -/
lemma infiniteHorizonPontryagin_def {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : InfiniteHorizonControlProblem E X) :
    infiniteHorizonPontryagin P = fun t x u p ↦
      ⟪p, P.φ t x u⟫_ℝ - Real.exp (-P.ϱ * t) * P.f t x u := by rfl

/-- Evaluation formula for `infiniteHorizonPontryagin`. -/
@[simp, grind =] lemma infiniteHorizonPontryagin_apply {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : InfiniteHorizonControlProblem E X) (t : ℝ) (x : E) (u : X)
    (p : E) :
    infiniteHorizonPontryagin P t x u p = ⟪p, P.φ t x u⟫_ℝ - Real.exp (-P.ϱ * t) * P.f t x u := by
  rfl

/-- Maximized infinite-horizon Hamiltonian `ℋ^𝒰(t, x, p) = sup_{u ∈ U} H^𝒰(t, x, u, p)`. -/
noncomputable def infiniteHorizonHamiltonian {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : InfiniteHorizonControlProblem E X) (t : ℝ) (x p : E) : ℝ :=
  sSup ((fun u ↦ infiniteHorizonPontryagin P t x u p) '' P.U)

/-- Unapplied definitional unfolding of `infiniteHorizonHamiltonian`. -/
lemma infiniteHorizonHamiltonian_def {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : InfiniteHorizonControlProblem E X) :
    infiniteHorizonHamiltonian P = fun t x p ↦
      sSup ((fun u ↦ infiniteHorizonPontryagin P t x u p) '' P.U) := by rfl

/-- Evaluation formula for `infiniteHorizonHamiltonian`. -/
@[simp, grind =] lemma infiniteHorizonHamiltonian_apply {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : InfiniteHorizonControlProblem E X) (t : ℝ) (x p : E) :
    infiniteHorizonHamiltonian P t x p =
      sSup ((fun u ↦ infiniteHorizonPontryagin P t x u p) '' P.U) := by rfl

/-- State gradient of `infiniteHorizonPontryagin P t · u q` at a differentiable point `x`. -/
theorem gradient_infiniteHorizonPontryagin {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (P : InfiniteHorizonControlProblem E X)
    {t : ℝ} {x : E} {u : X} (q : E) (hφ : DifferentiableAt ℝ (fun y ↦ P.φ t y u) x)
    (hf : DifferentiableAt ℝ (fun y ↦ P.f t y u) x) :
    gradient (fun y ↦ infiniteHorizonPontryagin P t y u q) x =
      clmAdjoint (fderiv ℝ (fun y ↦ P.φ t y u) x) q -
        Real.exp (-P.ϱ * t) • gradient (fun y ↦ P.f t y u) x := by
  have h1 : (fun y ↦ infiniteHorizonPontryagin P t y u q) =
      fun y ↦ standardPontryagin P.φ (fun s z w ↦ Real.exp (-P.ϱ * s) * P.f s z w) t y u q := by
    ext y; simp [infiniteHorizonPontryagin_apply, standardPontryagin_apply]
  have h_smul : (fun y ↦ Real.exp (-P.ϱ * t) * P.f t y u) =
      Real.exp (-P.ϱ * t) • fun y ↦ P.f t y u := funext fun _ ↦ rfl
  have hfd : HasFDerivAt (fun y ↦ Real.exp (-P.ϱ * t) * P.f t y u)
      (Real.exp (-P.ϱ * t) • fderiv ℝ (fun y ↦ P.f t y u) x) x :=
    h_smul ▸ hf.hasFDerivAt.const_smul (Real.exp (-P.ϱ * t))
  have hg : gradient (fun y ↦ Real.exp (-P.ϱ * t) * P.f t y u) x =
      Real.exp (-P.ϱ * t) • gradient (fun y ↦ P.f t y u) x := by
    rw [hfd.hasGradientAt.gradient, map_smul, ← hf.hasFDerivAt.hasGradientAt.gradient]
  rw [h1, gradient_standardPontryagin q hφ hfd.differentiableAt, hg]

/-- **Existence and uniqueness of the infinite-horizon adjoint trajectory**: under `0 < P.ϱ`,
`IsAdmissible`, `IsLipRegularWith`, and `IsLimRegular`, there exists a unique `p ∈ PC₁([0, ∞), E)`
satisfying the adjoint equation `p'(t) = -∇_x H^𝒰(t, x*(t), u*(t), p(t))` and transversality
`lim_{t → ∞} p(t) = 0`. -/
theorem existsUnique_infiniteHorizon_adjoint {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup X] [ProperSpace X]
    {P : InfiniteHorizonControlProblem E X} {xStar : ℝ → E} {uStar : ℝ → X} {γ : ℝ}
    (hϱ : 0 < P.ϱ) (hadm : P.IsAdmissible xStar uStar)
    (hreg : P.IsLipRegularWith xStar γ) (hlim : P.IsLimRegular xStar uStar) :
    ∃ p : ℝ → E,
      IsPiecewiseC1HalfLine p ∧
      Tendsto p atTop (𝓝 0) ∧
      (∀ t ≥ 0, derivWithin p (Ici t) t =
        -gradient (fun y ↦ infiniteHorizonPontryagin P t y (uStar t) (p t)) (xStar t)) ∧
      (∀ T > 0, ∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo 0 T ∧ ∀ t ∈ Ioo 0 T \ (F : Set ℝ),
        HasDerivAt p
          (-gradient (fun y ↦ infiniteHorizonPontryagin P t y (uStar t) (p t)) (xStar t)) t) ∧
      (∀ q : ℝ → E, IsPiecewiseC1HalfLine q → Tendsto q atTop (𝓝 0) →
        (∀ T > 0, ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 T \ (F : Set ℝ),
          HasDerivAt q
            (-gradient (fun y ↦ infiniteHorizonPontryagin P t y (uStar t) (q t)) (xStar t)) t) →
        EqOn q p (Ici 0)) := by
  obtain ⟨hx_pc1, hu_pc, _, _, _⟩ := (P.isAdmissible_iff _ _).mp hadm
  obtain ⟨Cu, hCu⟩ := hu_pc.1
  let U₁ : Set X := Metric.closedBall 0 Cu
  obtain ⟨hγ, hreg_U₁⟩ := (P.isLipRegularWith_iff _ _).mp hreg
  obtain ⟨_, _, _, hdiff, hfx_c, hφx_c, ⟨Cf, hCf⟩⟩ := hreg_U₁ U₁ (isCompact_closedBall 0 Cu)
  have hu_U₁ : ∀ t ≥ 0, uStar t ∈ U₁ := fun t ht ↦ mem_closedBall_zero_iff.mpr (hCu t ht)
  have hφx_loc := isLocallyPiecewiseContinuousHalfLine_comp_tube isClosed_closedBall hφx_c
    hx_pc1.continuousOn (fun _ _ ↦ by simp [hγ]) hu_pc.locally hu_U₁
  have hfx_loc := isLocallyPiecewiseContinuousHalfLine_comp_tube isClosed_closedBall hfx_c
    hx_pc1.continuousOn (fun _ _ ↦ by simp [hγ]) hu_pc.locally hu_U₁
  let A : ℝ → E →L[ℝ] E :=
    fun t ↦ -clmAdjoint (fderiv ℝ (fun y ↦ P.φ t y (uStar t)) (xStar t))
  let a : ℝ → E :=
    fun t ↦ Real.exp (-P.ϱ * t) • gradient (fun y ↦ P.f t y (uStar t)) (xStar t)
  have ha_eq : EqOn a (fun t ↦ Real.exp (-P.ϱ * t) •
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun y ↦ P.f t y (uStar t)) (xStar t)))
      (Ici 0) := fun t ht ↦ by
    have hdf := (hdiff t ht (xStar t) (by simp [hγ]) (uStar t) (hu_U₁ t ht)).1
    dsimp only [a]; rw [hdf.hasFDerivAt.hasGradientAt.gradient]
  have ha_loc : IsLocallyPiecewiseContinuousHalfLine a :=
    (isLocallyPiecewiseContinuousHalfLine_map₂ continuous_smul
      (isLocallyPiecewiseContinuousHalfLine_of_continuousOn
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
      (hfx_loc.comp_continuous (InnerProductSpace.toDual ℝ E).symm.continuous)).congr ha_eq.symm
  have hA_int : IntegrableOn (fun t ↦ ‖A t‖) (Ici 0) := by
    simpa [A, norm_neg, norm_clmAdjoint] using hlim
  have ha_int : IntegrableOn (fun t ↦ ‖a t‖) (Ici 0) := by
    refine integrableOn_exp_mul_of_bdd Cf hϱ
      (aestronglyMeasurable_Ici_of_halfLine ha_loc).norm fun t ht ↦ ?_
    have hdf := (hdiff t ht (xStar t) (by simp [hγ]) (uStar t) (hu_U₁ t ht)).1
    have hgn : ‖gradient (fun y ↦ P.f t y (uStar t)) (xStar t)‖ ≤ Cf := by
      rw [← LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ E),
        ← (hasGradientAt_iff_hasFDerivAt.mp hdf.hasGradientAt).fderiv]
      exact (hCf (t, xStar t, uStar t) ⟨ht, by simp [hγ], hu_U₁ t ht⟩).1
    rw [norm_norm, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left hgn (Real.exp_pos _).le).trans_eq (mul_comm _ _)
  have hrhs (t : ℝ) (ht : 0 ≤ t) (q : E) :
      A t q + a t = -gradient (fun y ↦ infiniteHorizonPontryagin P t y (uStar t) q) (xStar t) := by
    have hd := hdiff t ht (xStar t) (by simp [hγ]) (uStar t) (hu_U₁ t ht)
    rw [gradient_infiniteHorizonPontryagin P q hd.2 hd.1]
    dsimp only [A, a]
    rw [show (-clmAdjoint (fderiv ℝ (fun y ↦ P.φ t y (uStar t)) (xStar t))) q =
      -(clmAdjoint (fderiv ℝ (fun y ↦ P.φ t y (uStar t)) (xStar t)) q) from rfl]
    abel
  obtain ⟨p, hp_pc1, hp_lim, hp_dw, hp_uniq⟩ := existsUnique_isPiecewiseC1HalfLine_linearODE_top
    (hφx_loc.comp_continuous clmAdjoint.continuous).neg ha_loc hA_int ha_int 0
  refine ⟨p, hp_pc1, hp_lim, fun t ht ↦ (hp_dw t ht).trans (hrhs t ht (p t)), fun T hT ↦ ?_,
    fun q hq_pc1 hq_lim hq_hd ↦ ?_⟩
  · obtain ⟨F, hF_sub, hF⟩ := exists_finset_pwDeriv_eq_deriv (hp_pc1.2 T hT.le) hT.le
    refine ⟨F, hF_sub, fun t ht ↦ ?_⟩
    obtain ⟨hd, heq⟩ := hF t ht; rw [pwDeriv_of_lt ht.1.2] at heq
    exact (heq.symm.trans ((hp_dw t ht.1.1.le).trans (hrhs t ht.1.1.le (p t)))) ▸ hd.hasDerivAt
  · refine hp_uniq q hq_pc1 hq_lim fun T hT ↦ ?_
    obtain ⟨F, hF⟩ := hq_hd T hT
    exact ⟨F, fun t ht ↦ (hrhs t ht.1.1.le (q t)).symm ▸ hF t ht⟩

end ProblemSetup

/-! ### Counterexample to Literal `SatzPMPUHA` (`3-2-PMP.tex:46-69`) -/

section Counterexample

/-- **Counterexample to literal `SatzPMPUHA`**: on `E = ℝ`, `X = ℝ`, `x₀ = 0`, `U = [0, 1]`,
`ϱ = 1`, `φ(t, x, u) = u + x^2 / (1 + x^2)`, `f(t, x, u) = u - 2x`, the reference process
`(x_* ≡ 0, u_* ≡ 0)` satisfies `0 < ϱ`, `IsAdmissible`, `IsLipRegularWith 1`, `IsLimRegular`, and
`IsStrongLocalMin`, yet any `p ∈ PC₁([0, ∞), ℝ)` solving the adjoint ODE with `p(t) → 0` equals
`p(t) = 2 e^{-t}` and violates the Pontryagin maximum condition at every `t ≥ 0`. -/
theorem satzPMPUHA_counterexample :
    let P : InfiniteHorizonControlProblem ℝ ℝ :=
      ⟨0, Icc 0 1, 1, (fun _ x u ↦ u - 2 * x), (fun _ x u ↦ u + x ^ 2 / (1 + x ^ 2))⟩
    let xStar : ℝ → ℝ := fun _ ↦ 0
    let uStar : ℝ → ℝ := fun _ ↦ 0
    0 < P.ϱ ∧
    P.IsAdmissible xStar uStar ∧
    P.IsLipRegularWith xStar 1 ∧
    P.IsLimRegular xStar uStar ∧
    P.IsStrongLocalMin xStar uStar ∧
    ¬ ∃ p : ℝ → ℝ,
      IsPiecewiseC1HalfLine p ∧
      Tendsto p atTop (𝓝 0) ∧
      (∀ᵐ t ∂(volume.restrict (Ici 0)), HasDerivAt p
        (-gradient (fun y ↦ infiniteHorizonPontryagin P t y (uStar t) (p t)) (xStar t)) t) ∧
      (∀ᵐ t ∂(volume.restrict (Ici 0)), ∀ v ∈ P.U,
        infiniteHorizonPontryagin P t (xStar t) v (p t) ≤
          infiniteHorizonPontryagin P t (xStar t) (uStar t) (p t)) := by
  intro P xStar uStar
  have hϱ : 0 < P.ϱ := zero_lt_one
  have hadm_star : P.IsAdmissible xStar uStar := (P.isAdmissible_iff _ _).mpr
    ⟨⟨⟨0, fun _ _ ↦ by simp [xStar]⟩,
      fun _ _ ↦ TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const⟩,
     ⟨⟨0, fun _ _ ↦ by simp [uStar]⟩,
      isLocallyPiecewiseContinuousHalfLine_of_continuousOn continuousOn_const⟩,
     fun _ _ ↦ left_mem_Icc.mpr zero_le_one, rfl, fun _ _ ↦ ⟨∅, by simp, fun t _ ↦ by
       simpa [P, xStar, uStar] using hasDerivAt_const t (0 : ℝ)⟩⟩
  have hreg : P.IsLipRegularWith xStar 1 := by
    refine (P.isLipRegularWith_iff _ _).mpr ⟨zero_lt_one, fun U₁ hU₁ ↦ ?_⟩
    obtain ⟨Ru, hRu⟩ := hU₁.isBounded.exists_norm_le
    let C : ℝ := max Ru 0 + 2
    have hden_ne : ∀ x : ℝ, (1 : ℝ) + x ^ 2 ≠ 0 := fun x ↦ by positivity
    have hf_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ P.f q.1 q.2.1 q.2.2) := by
      dsimp [P]; fun_prop
    have hφ_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ P.φ q.1 q.2.1 q.2.2) := by
      dsimp [P]; refine continuous_snd.snd.add ((continuous_snd.fst.pow 2).div
        (continuous_const.add (continuous_snd.fst.pow 2)) fun q ↦ hden_ne q.2.1)
    have hdf_eq (t x u : ℝ) : HasDerivAt (fun y : ℝ ↦ P.f t y u) (-2) x := by
      simpa [P] using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub u
    have hdφ_eq (t x u : ℝ) :
        HasDerivAt (fun y : ℝ ↦ P.φ t y u) (2 * x / (1 + x ^ 2) ^ 2) x := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
      simpa [P] using ((hsq.div (hsq.const_add 1) (hden_ne x)).const_add u).congr_deriv
        (by field_simp [hden_ne x]; ring)
    have hspan (d : ℝ) : ContinuousLinearMap.toSpanSingleton ℝ d = d • ContinuousLinearMap.id ℝ ℝ :=
      ContinuousLinearMap.ext fun y ↦ by simp [mul_comm]
    have hfx_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun y ↦ P.f q.1 y q.2.2) q.2.1) := by
      simp_rw [fun q : ℝ × ℝ × ℝ ↦ (hdf_eq q.1 q.2.1 q.2.2).hasFDerivAt.fderiv]
      exact continuous_const
    have hφx_cont : Continuous (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun y ↦ P.φ q.1 y q.2.2) q.2.1) := by
      simp_rw [fun q : ℝ × ℝ × ℝ ↦ (hdφ_eq q.1 q.2.1 q.2.2).hasFDerivAt.fderiv, hspan]
      exact ((continuous_const.mul continuous_snd.fst).div
        ((continuous_const.add (continuous_snd.fst.pow 2)).pow 2)
        fun q ↦ pow_ne_zero 2 (hden_ne q.2.1)).smul continuous_const
    refine ⟨hf_cont.continuousOn, hφ_cont.continuousOn, ⟨C, fun q hq ↦ ?_⟩,
      fun t _ x' _ u _ ↦ ⟨(hdf_eq t x' u).differentiableAt, (hdφ_eq t x' u).differentiableAt⟩,
      hfx_cont.continuousOn, hφx_cont.continuousOn, ⟨2, fun q hq ↦ ?_⟩⟩
    · have hq_x : |q.2.1| < 1 := by simpa [xStar, Real.norm_eq_abs] using hq.2.1
      have hq_u : |q.2.2| ≤ Ru := by simpa [Real.norm_eq_abs] using hRu q.2.2 hq.2.2
      have hsq0 : 0 ≤ q.2.1 ^ 2 / (1 + q.2.1 ^ 2) := div_nonneg (sq_nonneg _) (by positivity)
      have hsq1 : q.2.1 ^ 2 / (1 + q.2.1 ^ 2) ≤ 1 :=
        (div_le_one (by positivity : 0 < 1 + q.2.1 ^ 2)).mpr (by linarith)
      refine ⟨?_, ?_⟩
      · change |q.2.2 - 2 * q.2.1| ≤ C
        have h1 : |q.2.2 - 2 * q.2.1| ≤ |q.2.2| + 2 * |q.2.1| := by
          calc |q.2.2 - 2 * q.2.1| ≤ |q.2.2| + |2 * q.2.1| := abs_sub _ _
            _ = |q.2.2| + 2 * |q.2.1| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [le_max_left Ru 0]
      · change ‖q.2.2 + q.2.1 ^ 2 / (1 + q.2.1 ^ 2)‖ ≤ C
        rw [Real.norm_eq_abs]
        calc |q.2.2 + q.2.1 ^ 2 / (1 + q.2.1 ^ 2)|
            ≤ |q.2.2| + |q.2.1 ^ 2 / (1 + q.2.1 ^ 2)| := abs_add_le _ _
          _ = |q.2.2| + q.2.1 ^ 2 / (1 + q.2.1 ^ 2) := by rw [abs_of_nonneg hsq0]
          _ ≤ Ru + 1 := add_le_add hq_u hsq1
          _ ≤ C := by dsimp [C]; linarith [le_max_left Ru 0]
    · have hq_x : |q.2.1| < 1 := by simpa [xStar, Real.norm_eq_abs] using hq.2.1
      rw [(hdf_eq q.1 q.2.1 q.2.2).hasFDerivAt.fderiv,
        (hdφ_eq q.1 q.2.1 q.2.2).hasFDerivAt.fderiv, ContinuousLinearMap.norm_toSpanSingleton,
        ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      refine ⟨le_rfl, ?_⟩
      have hden1 : 1 ≤ (1 + q.2.1 ^ 2) ^ 2 := by nlinarith [sq_nonneg q.2.1]
      rw [abs_div, abs_of_pos (by positivity : 0 < (1 + q.2.1 ^ 2) ^ 2), abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |q.2.1| / (1 + q.2.1 ^ 2) ^ 2 ≤ 2 * |q.2.1| / 1 :=
            div_le_div_of_nonneg_left (by positivity) one_pos hden1
        _ ≤ 2 := by linarith
  have hlim : P.IsLimRegular xStar uStar := by
    have h0 : (fun t : ℝ ↦ ‖fderiv ℝ (fun y ↦ P.φ t y (uStar t)) (xStar t)‖) = fun _ ↦ 0 := by
      ext t
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
      have h1 : HasDerivAt (fun y : ℝ ↦ P.φ t y (uStar t)) 0 0 := by
        simpa [P, uStar] using (hsq.div (hsq.const_add 1) (by positivity)).const_add (0 : ℝ)
      rw [show xStar t = 0 from rfl, h1.hasFDerivAt.fderiv]; simp
    rw [InfiniteHorizonControlProblem.isLimRegular_iff, h0]; exact integrableOn_zero
  have hmin : P.IsStrongLocalMin xStar uStar := by
    have huniq : ∀ x u, P.IsAdmissible x u → ∀ t ≥ 0, x t = 0 ∧ u t = 0 := by
      intro x u hadm
      obtain ⟨hx_pc1, hu_pc, hu_mem, hx₀, _⟩ := (P.isAdmissible_iff _ _).mp hadm
      obtain ⟨C₀, hC₀⟩ := hx_pc1.1
      let C : ℝ := max C₀ 0
      have hx_le_C : ∀ t ≥ 0, |x t| ≤ C := fun t ht ↦ (hC₀ t ht).trans (le_max_left _ _)
      have hint_x : ∀ t ≥ 0, x t = ∫ s in (0 : ℝ)..t, (u s + (x s) ^ 2 / (1 + (x s) ^ 2)) :=
        fun t ht ↦ by simpa [P, hx₀] using hadm.integral_eq ht
      have hφ_loc : IsLocallyPiecewiseContinuousHalfLine
          (fun s ↦ u s + (x s) ^ 2 / (1 + (x s) ^ 2)) :=
        hu_pc.locally.add (isLocallyPiecewiseContinuousHalfLine_of_continuousOn
          ((hx_pc1.continuousOn.pow 2).div
            (continuousOn_const.add (hx_pc1.continuousOn.pow 2)) fun _ _ ↦ by positivity))
      have hinc : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ∀ m : ℝ,
          (∀ s ∈ Icc a b, m ≤ u s + (x s) ^ 2 / (1 + (x s) ^ 2)) → m * (b - a) ≤ x b - x a := by
        intro a b ha hab m hm
        have hsub : x b - x a = ∫ s in a..b, (u s + (x s) ^ 2 / (1 + (x s) ^ 2)) := by
          rw [hint_x b (ha.trans hab), hint_x a ha,
            ← intervalIntegral.integral_add_adjacent_intervals
              (hφ_loc.intervalIntegrable le_rfl ha) (hφ_loc.intervalIntegrable ha (ha.trans hab))]
          ring
        have hmono := intervalIntegral.integral_mono_on hab intervalIntegrable_const
          (hφ_loc.intervalIntegrable ha (ha.trans hab)) hm
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a)] at hmono; linarith
      have hx_mono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → x a ≤ x b := fun a b ha hab ↦ by
        linarith [hinc a b ha hab 0 fun s hs ↦
          add_nonneg (hu_mem (ha.trans hs.1)).1 (div_nonneg (sq_nonneg _) (by positivity))]
      have hx_nn : ∀ t ≥ 0, 0 ≤ x t := fun t ht ↦ by simpa [hx₀] using hx_mono 0 t le_rfl ht
      have hu_zero : ∀ t ≥ 0, u t = 0 := by
        intro t₀ ht₀; by_contra hne
        have hu_pos : 0 < u t₀ := (hu_mem ht₀).1.lt_of_ne' hne
        obtain ⟨δ, hδ, hδ_u⟩ := Metric.mem_nhdsWithin_iff.mp
          ((hu_pc.locally.1 t₀ ht₀).tendsto (Ioi_mem_nhds (by linarith : u t₀ / 2 < u t₀)))
        let t₁ : ℝ := t₀ + δ / 2
        have ht₀₁ : t₀ < t₁ := by dsimp [t₁]; linarith
        have hstep1 := hinc t₀ t₁ ht₀ ht₀₁.le (u t₀ / 2) fun s hs ↦ by
          have hs_ball : s ∈ Metric.ball t₀ δ ∩ Ici t₀ := ⟨by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
            dsimp [t₁] at hs; linarith [hs.2], hs.1⟩
          have hu_gt : u t₀ / 2 < u s := mem_Ioi.mp (mem_preimage.mp (hδ_u hs_ball))
          have hsq : 0 ≤ (x s) ^ 2 / (1 + (x s) ^ 2) := div_nonneg (sq_nonneg _) (by positivity)
          linarith
        have hxt₁_pos : 0 < x t₁ := by
          have := mul_pos (half_pos hu_pos) (sub_pos.mpr ht₀₁); linarith [hx_nn t₀ ht₀]
        let α : ℝ := (x t₁) ^ 2 / (1 + C ^ 2)
        have hα_pos : 0 < α := div_pos (sq_pos_of_pos hxt₁_pos) (by positivity)
        let T : ℝ := t₁ + (C + 1) / α
        have ht₁T : t₁ ≤ T := by
          dsimp [T]; linarith [div_pos (by linarith [le_max_right C₀ 0] : 0 < C + 1) hα_pos]
        have hstep2 := hinc t₁ T (ht₀.trans ht₀₁.le) ht₁T α fun s hs ↦ by
          have hs_nn : 0 ≤ s := (ht₀.trans ht₀₁.le).trans hs.1
          have hxs_le : x s ≤ C := (abs_le.mp (hx_le_C s hs_nn)).2
          have hdiv : α ≤ (x s) ^ 2 / (1 + (x s) ^ 2) :=
            div_le_div₀ (sq_nonneg _)
              (sq_le_sq' (by linarith [hx_nn t₁ (ht₀.trans ht₀₁.le), hx_nn s hs_nn])
                (hx_mono t₁ s (ht₀.trans ht₀₁.le) hs.1)) (by positivity)
              (by nlinarith [sq_nonneg C, sq_nonneg (x s), hxs_le, hx_nn s hs_nn])
          linarith [(hu_mem hs_nn).1]
        have hCT : C + 1 = α * (T - t₁) := by dsimp [T]; field_simp [hα_pos.ne']; ring
        linarith [(le_abs_self _).trans (hx_le_C T ((ht₀.trans ht₀₁.le).trans ht₁T))]
      intro t ht
      have hx_gron : ∀ s ∈ Icc (0 : ℝ) t, x s ≤ 0 + 1 * ∫ r in (0 : ℝ)..s, x r := fun s hs ↦ by
        have hcongr : ∫ r in (0 : ℝ)..s, (u r + (x r) ^ 2 / (1 + (x r) ^ 2)) =
            ∫ r in (0 : ℝ)..s, (x r) ^ 2 / (1 + (x r) ^ 2) :=
          intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ by
            rw [hu_zero r ((uIoc_subset_uIcc hr).1.trans' (by simp [hs.1])), zero_add])
        have hxc : ContinuousOn x (Icc 0 s) := hx_pc1.continuousOn.mono Icc_subset_Ici_self
        have hmono : ∫ r in (0 : ℝ)..s, (x r) ^ 2 / (1 + (x r) ^ 2) ≤ ∫ r in (0 : ℝ)..s, x r := by
          refine intervalIntegral.integral_mono_on hs.1 ?_ (hxc.intervalIntegrable_of_Icc hs.1) ?_
          · exact ((hxc.pow 2).div (continuousOn_const.add (hxc.pow 2))
              (fun r _ ↦ ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one
                (sq_nonneg (x r))))).intervalIntegrable_of_Icc hs.1
          · intro r hr
            have hxr0 : 0 ≤ x r := hx_nn r hr.1
            rw [div_le_iff₀ (by positivity : 0 < 1 + (x r) ^ 2)]
            nlinarith [sq_nonneg (x r - 1 / 2)]
        rw [hint_x s hs.1, hcongr, zero_add, one_mul]; exact hmono
      have hx_le0 := gronwall_integral_nonneg_right ht
        (hx_pc1.continuousOn.mono Icc_subset_Ici_self) (fun s hs ↦ hx_nn s hs.1) le_rfl zero_le_one
        hx_gron t (right_mem_Icc.mpr ht)
      rw [zero_mul] at hx_le0; exact ⟨le_antisymm hx_le0 (hx_nn t ht), hu_zero t ht⟩
    have hobj0 : ∀ x u, P.IsAdmissible x u → P.HasObjective x u 0 := fun x u hadm ↦
      tendsto_const_nhds.congr' (eventually_ge_atTop (0 : ℝ) |>.mono fun T hT ↦
        ((intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht ↦ by
          obtain ⟨hx0, hu0⟩ := huniq x u hadm t ((uIoc_of_le hT ▸ ht).1.le)
          simp [P, hx0, hu0])).trans intervalIntegral.integral_zero).symm)
    refine (P.isStrongLocalMin_iff _ _).mpr ⟨hadm_star, ⟨0, hobj0 xStar uStar hadm_star⟩,
      1, zero_lt_one, fun x u hadm _ ↦ ⟨0, hobj0 x u hadm, ?_⟩⟩
    exact (hobj0 xStar uStar hadm_star).objective_eq.le
  refine ⟨hϱ, hadm_star, hreg, hlim, hmin, ?_⟩
  rintro ⟨p, hp_pc1, hp_lim, hp_ode, hp_max⟩
  have hgrad_val : ∀ s ≥ 0,
      -gradient (fun y ↦ infiniteHorizonPontryagin P s y (uStar s) (p s)) (xStar s) =
        -2 * Real.exp (-s) := fun s _ ↦ by
    have hfn : (fun y : ℝ ↦ infiniteHorizonPontryagin P s y (uStar s) (p s)) =
        fun y ↦ p s * (y ^ 2 / (1 + y ^ 2)) + 2 * Real.exp (-s) * y := by
      ext y; simp [P, uStar, infiniteHorizonPontryagin]; ring
    have hderiv : HasDerivAt (fun y : ℝ ↦ p s * (y ^ 2 / (1 + y ^ 2)) + 2 * Real.exp (-s) * y)
        (2 * Real.exp (-s)) 0 := by
      have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
      have h1 : HasDerivAt (fun y : ℝ ↦ p s * (y ^ 2 / (1 + y ^ 2))) 0 0 := by
        simpa using (hsq.div (hsq.const_add 1) (by positivity)).const_mul (p s)
      have h2 : HasDerivAt (fun y : ℝ ↦ 2 * Real.exp (-s) * y) (2 * Real.exp (-s)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * Real.exp (-s))
      convert h1.add h2 using 1; simp
    rw [hfn]; simp only [xStar]; rw [hderiv.hasGradientAt.gradient]; simp
  have hp_sub : ∀ t T : ℝ, 0 ≤ t → t ≤ T →
      p T - p t = 2 * Real.exp (-T) - 2 * Real.exp (-t) := fun t T ht hT ↦ by
    have hint_d : ∫ s in t..T, deriv p s = p T - p t :=
      intervalIntegral_deriv_eq_sub_pc1_hl (hp_pc1.2 T (ht.trans hT)) (ht.trans hT)
        ⟨ht, hT⟩ ⟨ht.trans hT, le_rfl⟩
    have hcongr_d : ∫ s in t..T, deriv p s = ∫ s in t..T, (-2 * Real.exp (-s)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hp_ode] with s hs_ode hs_u
      rw [uIoc_of_le hT] at hs_u
      rw [(hs_ode (ht.trans hs_u.1.le)).deriv, hgrad_val s (ht.trans hs_u.1.le)]
    have hint_exp : ∫ s in t..T, (-2 * Real.exp (-s)) =
        2 * Real.exp (-T) - 2 * Real.exp (-t) := by
      have hhd : ∀ s ∈ uIcc t T,
          HasDerivAt (fun r : ℝ ↦ 2 * Real.exp (-r)) (-2 * Real.exp (-s)) s := fun s _ ↦
        ((hasDerivAt_id s).neg.exp.const_mul (2 : ℝ)).congr_deriv (by simp)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hhd
        ((Real.continuous_exp.comp continuous_neg).const_mul (-2) |>.intervalIntegrable t T)
    linarith
  have hp_eq : ∀ t ≥ 0, p t = 2 * Real.exp (-t) := fun t ht ↦ by
    have hlim_rhs : Tendsto (fun T : ℝ ↦ p T - 2 * Real.exp (-T)) atTop (𝓝 0) := by
      simpa using hp_lim.sub ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul 2)
    have hconst : Tendsto (fun T : ℝ ↦ p T - 2 * Real.exp (-T)) atTop
        (𝓝 (p t - 2 * Real.exp (-t))) :=
      tendsto_const_nhds.congr' (eventually_ge_atTop t |>.mono fun T hT ↦ by
        linarith [hp_sub t T ht hT])
    linarith [tendsto_nhds_unique hconst hlim_rhs]
  have hmeas_pos : (0 : ENNReal) < (volume.restrict (Ici (0 : ℝ))) (Ioo 0 1) := by
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (fun _ (h : _ ∈ Ioo 0 1) ↦ h.1.le), Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr zero_lt_one)
  have hsub_null : Ioo (0 : ℝ) 1 ⊆ {t | ¬ ∀ v ∈ P.U,
      infiniteHorizonPontryagin P t (xStar t) v (p t) ≤
        infiniteHorizonPontryagin P t (xStar t) (uStar t) (p t)} := fun t ht hfor ↦ by
    have h1 := hfor 1 (right_mem_Icc.mpr zero_le_one)
    simp only [P, xStar, uStar, infiniteHorizonPontryagin_apply, RCLike.inner_apply, conj_trivial,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero, mul_one,
      mul_zero, sub_zero, neg_mul, one_mul] at h1
    rw [hp_eq t ht.1.le] at h1; linarith [Real.exp_pos (-t)]
  exact hmeas_pos.ne' (measure_mono_null hsub_null (ae_iff.mp hp_max))

end Counterexample

end Papers.arxiv_2503_07134

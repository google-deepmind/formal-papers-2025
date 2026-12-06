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
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Papers.arxiv_2503_07134.HalfLineSpaces
public import Papers.arxiv_2503_07134.PiecewiseSpaces
public import Papers.arxiv_2503_07134.VolterraControlDefs
public import Papers.arxiv_2503_07134.VolterraControlGradients

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import Papers.arxiv_2503_07134.LinearIntegralEquations
import Papers.arxiv_2503_07134.StandardProblemCore
import Papers.arxiv_2503_07134.VolterraAdjoint
import Papers.arxiv_2503_07134.VolterraControl
import Papers.arxiv_2503_07134.VolterraStieltjes

/-!
# Volterra Integral Optimal Control: Fubini Shadow Identity and Maximum Principles

This module completes Section 5 (`5-2-PMP.tex`, `5-4-Beweis.tex`) of Nico Tauchnitz's monograph
*Optimal control problems with free right end point* (`arXiv:2503.07134v1`) under standard Lean
axioms, building on `VolterraAdjoint` and `VolterraControl`.

## Main declarations

* `volterra_shadow_price_identity`: Fubini shadow-price identity (`BeweisPMPeinfachIGL3`,
  `5-4-Beweis.tex:43-79`) reducing the tail sensitivity integral and terminal cost inner product
  to the forcing term `y₀(t) = y(τ; t)` paired with `q = ṗ`.
* `volterra_marginal_objective_pontryagin_diff`: needle-variation marginal objective formula
  expressing `lim_{λ → 0⁺} (J(x_λ, u_λ) - J(x_*, u_*)) / λ` as
  `H^ℐ(τ, x_*(τ), u_*(τ), p) - H^ℐ(τ, x_*(τ), v, p)` (`5-4-Beweis.tex:80-108`).
* `volterra_pontryagin_maximum_principle_stieltjes`: Stieltjes Pontryagin Maximum Principle
  (`SatzPMPeinfachIGL2`, `5-2-PMP.tex:33-55`) with half-open multiplier `p ∈ PC₁([t₀, t₁), E)`
  and jump transversality `p(t₁⁻) = -∇S(x_*(t₁))`, `p(t₁) = 0`.
* `volterra_pontryagin_maximum_principle`: continuous-adjoint Pontryagin Maximum Principle
  (`SatzPMPeinfachIGL`, `5-2-PMP.tex:71-92`) with `p₀ ∈ PC₁([t₀, t₁], E)` deduced from
  `volterra_pontryagin_maximum_principle_stieltjes`.
* `volterra_pc1_admissibility_counterexample`: explicit non-autonomous Volterra counterexample
  refuting literal `PC₁([t₀, t₁], ℝ)` admissibility under `𝒜^ℐ_Lip` (`5-2-PMP.tex:8, 14`).
* `volterra_pc1_pmp_counterexample`: explicit non-autonomous Volterra counterexample showing that
  even for `(x_*, u_*) ∈ PC₁([t₀, t₁], ℝ) × PC([t₀, t₁], U)` that is globally (hence strongly
  locally) optimal among `PC₁`-admissible processes under `𝒜^ℐ_Lip`, both literal
  `SatzPMPeinfachIGL2` and `SatzPMPeinfachIGL` fail if admissibility is restricted to `PC₁`.
* `volterraControlPMP_nonvacuity`: unconditional non-degenerate joint-hypothesis witness
  instantiating `IsStrongLocalMin`, `IsLipRegular`, `volterra_pontryagin_maximum_principle`,
  and `volterra_pontryagin_maximum_principle_stieltjes`.

## Source correspondence

* `5-2-PMP.tex` (`SatzPMPeinfachIGL2`, `SatzPMPeinfachIGL`, lines 33–92):
  `volterra_pontryagin_maximum_principle_stieltjes`, `volterra_pontryagin_maximum_principle`,
  `volterra_pc1_admissibility_counterexample`, `volterra_pc1_pmp_counterexample`,
  `volterraControlPMP_nonvacuity`.
* `5-4-Beweis.tex` (lines 43–108): `volterra_shadow_price_identity`,
  `volterra_marginal_objective_pontryagin_diff`, `volterra_pontryagin_maximum_principle_stieltjes`.

## Formalization notes

* `5-2-PMP.tex` (lines 8, 14) specifies `x ∈ PC₁([t₀, t₁], ℝⁿ)` for admissible trajectories of
  the Volterra integral equation while `𝒜^ℐ_Lip` assumes only joint continuity of `φ(t, s, x, u)`
  without `∂_t φ`. Refuted under all standing hypotheses in
  `volterra_pc1_admissibility_counterexample` (`x(t) = t √|t - 1/2| ∉ PC₁([0, 1], ℝ)`) and
  `volterra_pc1_pmp_counterexample` (literal `SatzPMPeinfachIGL2`/`SatzPMPeinfachIGL` fail over
  `PC₁`-admissible trajectories even when `(x_*, u_*) ∈ PC₁ × PC`), and repaired via
  `ContinuousOn x (Icc t₀ t₁)` in `VolterraControlProblem.IsAdmissible`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2503_07134

section VolterraPMPHelpers

private lemma exists_mem_Ico_of_sorted_pmp {a b : ℝ} {N : ℕ} {s : Fin (N + 2) → ℝ}
    (hs0 : s 0 = a) (hslast : s (Fin.last (N + 1)) = b) {t : ℝ} (ht : t ∈ Ico a b) :
    ∃ i : Fin (N + 1), t ∈ Ico (s i.castSucc) (s i.succ) := by
  classical
  let S : Finset (Fin (N + 2)) := Finset.univ.filter fun j ↦ s j ≤ t
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs0 ▸ ht.1⟩⟩
  set j := S.max' hS
  have hj : s j ≤ t := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hjlast : j ≠ Fin.last (N + 1) := fun h ↦ by rw [h, hslast] at hj; exact hj.not_gt ht.2
  refine ⟨j.castPred hjlast, by simpa only [Fin.castSucc_castPred] using hj, ?_⟩
  by_contra! hle
  have hlt : j < (j.castPred hjlast).succ := by
    simpa only [Fin.castSucc_castPred] using @Fin.castSucc_lt_succ (N + 1) (j.castPred hjlast)
  exact (S.le_max' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)).not_gt hlt

private lemma exists_norm_bound_fderiv_phi {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] {P : VolterraControlProblem E X}
    {x_star : ℝ → E} {u_star : ℝ → X} {γ : ℝ} (ht01 : P.t₀ < P.t₁)
    (hreg : P.IsLipRegularWith x_star γ) (hx_cont : ContinuousOn x_star (Icc P.t₀ P.t₁))
    (hu_pc : IsPiecewiseContinuousOn u_star P.t₀ P.t₁) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc P.t₀ P.t₁, ∀ s ∈ Icc P.t₀ P.t₁,
      ‖fderiv ℝ (fun z ↦ P.φ t s z (u_star s)) (x_star s)‖ ≤ M := by
  obtain ⟨hγ, _, _, _, _, hφx_cont, _⟩ := (P.isLipRegularWith_iff _ _).mp hreg
  obtain ⟨N, s, g, hs_mono, hs0, hslast, hg_cont, hg_eq, _⟩ :=
    hu_pc.exists_continuousExtension_pieces ht01
  have hs_sub : ∀ i : Fin (N + 1), Icc (s i.castSucc) (s i.succ) ⊆ Icc P.t₀ P.t₁ :=
    fun i _ hr ↦ ⟨hs0 ▸ (hs_mono.monotone (Fin.zero_le _) |>.trans hr.1),
      hr.2.trans (hslast ▸ hs_mono.monotone (Fin.le_last _))⟩
  have hpiece : ∀ i : Fin (N + 1), ∃ B : ℝ, ∀ q ∈ Icc P.t₀ P.t₁ ×ˢ Icc (s i.castSucc) (s i.succ),
      ‖fderiv ℝ (fun z ↦ P.φ q.1 q.2 z (g i q.2)) (x_star q.2)‖ ≤ B := fun i ↦ by
    have hK : IsCompact (Icc P.t₀ P.t₁ ×ˢ Icc (s i.castSucc) (s i.succ)) :=
      isCompact_Icc.prod isCompact_Icc
    have hx_snd : ContinuousOn (fun q : ℝ × ℝ ↦ x_star q.2)
        (Icc P.t₀ P.t₁ ×ˢ Icc (s i.castSucc) (s i.succ)) :=
      hx_cont.comp continuous_snd.continuousOn fun _ hq ↦ hs_sub i hq.2
    have hg_snd : ContinuousOn (fun q : ℝ × ℝ ↦ g i q.2)
        (Icc P.t₀ P.t₁ ×ˢ Icc (s i.castSucc) (s i.succ)) :=
      (hg_cont i).comp continuous_snd.continuousOn fun _ hq ↦ hq.2
    have hc : ContinuousOn
        (fun q : ℝ × ℝ ↦ fderiv ℝ (fun z ↦ P.φ q.1 q.2 z (g i q.2)) (x_star q.2))
        (Icc P.t₀ P.t₁ ×ˢ Icc (s i.castSucc) (s i.succ)) :=
      hφx_cont.comp (continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.prodMk
        (hx_snd.prodMk hg_snd)))
        fun q hq ↦ ⟨hq.1, hs_sub i hq.2, by simpa using hγ⟩
    obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hc).isBounded.exists_norm_le
    exact ⟨B, fun q hq ↦ hB _ (mem_image_of_mem _ hq)⟩
  choose B hB using hpiece
  have hc_end : ContinuousOn
      (fun t : ℝ ↦ fderiv ℝ (fun z ↦ P.φ t P.t₁ z (u_star P.t₁)) (x_star P.t₁))
      (Icc P.t₀ P.t₁) :=
    hφx_cont.comp (continuous_id.continuousOn.prodMk
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (P.t₁, x_star P.t₁, u_star P.t₁)) _))
      fun t ht ↦ ⟨ht, right_mem_Icc.mpr ht01.le, by simpa using hγ⟩
  obtain ⟨B_end, hB_end⟩ := (isCompact_Icc.image_of_continuousOn hc_end).isBounded.exists_norm_le
  refine ⟨max 0 (max B_end (Finset.univ.sup' Finset.univ_nonempty B)), le_max_left _ _, ?_⟩
  intro t ht s_var hs_var
  rcases hs_var.2.eq_or_lt with rfl | hlt
  · exact (hB_end _ (mem_image_of_mem _ ht)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · obtain ⟨i, hi⟩ := exists_mem_Ico_of_sorted_pmp hs0 hslast ⟨hs_var.1, hlt⟩
    rw [← hg_eq i hi]
    exact (hB i (t, s_var) ⟨ht, Ico_subset_Icc_self hi⟩).trans
      (((Finset.le_sup' B (Finset.mem_univ i)).trans (le_max_right _ _)).trans (le_max_right _ _))

end VolterraPMPHelpers

section VolterraControlPMPTheorems

/-- **Volterra Fubini shadow-price identity** (`BeweisPMPeinfachIGL3`, `5-4-Beweis.tex:43-79`):
for `q ∈ PC([t₀, t₁], E)` solving the backward Volterra adjoint integral equation and `y` solving
the linearized forward Volterra equation `y(t) = y₀(t) + ∫_τ^t φ_x[t, s] y(s) ds` on `[τ, t₁]`,
`∫_τ^{t₁} ⟨f_x[t], y(t)⟩ dt + ⟨∇S(x_*(t₁)), y(t₁)⟩ = ∫_τ^{t₁} ⟨q(t), y₀(t)⟩ dt +
⟨∇S(x_*(t₁)), y₀(t₁)⟩`. -/
theorem volterra_shadow_price_identity {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : VolterraControlProblem E X} {x_star q y₀ y : ℝ → E} {u_star : ℝ → X} {γ τ : ℝ}
    (ht01 : P.t₀ < P.t₁) (hτ : τ ∈ Icc P.t₀ P.t₁)
    (hx_cont : ContinuousOn x_star (Icc P.t₀ P.t₁))
    (hu_pc : IsPiecewiseContinuousOn u_star P.t₀ P.t₁) (hreg : P.IsLipRegularWith x_star γ)
    (hq_pc : IsPiecewiseContinuousOn q P.t₀ P.t₁)
    (hq_eq : ∀ t ∈ Icc P.t₀ P.t₁, q t =
      (∫ s in t..P.t₁,
        ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ P.φ s t z (u_star t)) (x_star t)) (q s)) +
        ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ P.φ P.t₁ t z (u_star t)) (x_star t))
          (gradient P.S (x_star P.t₁)) +
        gradient (fun z ↦ P.f t z (u_star t)) (x_star t))
    (hy_cont : ContinuousOn y (Icc τ P.t₁))
    (hy_eq : ∀ t ∈ Icc τ P.t₁, y t = y₀ t +
      ∫ s in τ..t, fderiv ℝ (fun z ↦ P.φ t s z (u_star s)) (x_star s) (y s)) :
    (∫ t in τ..P.t₁, ⟪gradient (fun z ↦ P.f t z (u_star t)) (x_star t), y t⟫_ℝ) +
      ⟪gradient P.S (x_star P.t₁), y P.t₁⟫_ℝ =
    (∫ t in τ..P.t₁, ⟪q t, y₀ t⟫_ℝ) + ⟪gradient P.S (x_star P.t₁), y₀ P.t₁⟫_ℝ := by
  rcases hτ.2.eq_or_lt with rfl | hτ_lt
  · have hy_same := hy_eq P.t₁ (right_mem_Icc.mpr le_rfl)
    rw [intervalIntegral.integral_same, add_zero] at hy_same
    simp [intervalIntegral.integral_same, hy_same]
  obtain ⟨hγ, _, _, hdiff, hfx_cont, hφx_cont, _⟩ := (P.isLipRegularWith_iff _ _).mp hreg
  have hsub_τ : Icc τ P.t₁ ⊆ Icc P.t₀ P.t₁ := Icc_subset_Icc_left hτ.1
  let μ_τ : Measure ℝ := volume.restrict (Ioc τ P.t₁)
  have hfin_τ : IsFiniteMeasure μ_τ :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  let φ_x (t s : ℝ) : E →L[ℝ] E := fderiv ℝ (fun z ↦ P.φ t s z (u_star s)) (x_star s)
  let ψ₀ (t s : ℝ) : E := φ_x t s (y s)
  have hφx_pc : ∀ t ∈ Icc τ P.t₁, IsPiecewiseContinuousOn (φ_x t) τ P.t₁ := fun t ht ↦ by
    have hG : ContinuousOn (fun p : ℝ × E × X ↦ fderiv ℝ (fun z ↦ P.φ t p.1 z p.2.2) p.2.1)
        {p | p.1 ∈ Icc P.t₀ P.t₁ ∧ ‖p.2.1 - x_star p.1‖ < γ} :=
      hφx_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun p hp ↦ ⟨hsub_τ ht, hp.1, hp.2⟩
    exact (isPiecewiseContinuousOn_comp_strip ht01.le hG hx_cont
      (fun _ _ ↦ by simpa using hγ) hu_pc).mono_left hτ.1
  have hψ₀_pc : ∀ t ∈ Icc τ P.t₁, IsPiecewiseContinuousOn (ψ₀ t) τ P.t₁ := fun t ht ↦
    IsPiecewiseContinuousOn.clm_apply (hφx_pc t ht)
      (isPiecewiseContinuousOn_of_continuousOn hy_cont)
  have hslice : ∀ t ∈ Ioc τ P.t₁, AEStronglyMeasurable (ψ₀ t) μ_τ := fun t ht ↦
    (hψ₀_pc t (Ioc_subset_Icc_self ht)).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hψ₀_cont : ∀ᵐ s ∂μ_τ, ContinuousOn (fun t ↦ ψ₀ t s) (Icc τ P.t₁) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs_cc : s ∈ Icc P.t₀ P.t₁ := hsub_τ (Ioc_subset_Icc_self hs)
    have hmap : ContinuousOn (fun t : ℝ ↦ (t, s, x_star s, u_star s)) (Icc τ P.t₁) :=
      continuous_id.continuousOn.prodMk
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (s, x_star s, u_star s)) _)
    have hφx_s : ContinuousOn (fun t ↦ φ_x t s) (Icc τ P.t₁) :=
      hφx_cont.comp hmap fun t ht ↦ ⟨hsub_τ ht, hs_cc, by simpa using hγ⟩
    exact hφx_s.clm_apply continuousOn_const
  have hψ₀_meas : AEStronglyMeasurable (Function.uncurry ψ₀) (μ_τ.prod μ_τ) :=
    aestronglyMeasurable_prod_of_caratheodory hτ_lt hslice hψ₀_cont
  have hq_int : Integrable q μ_τ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ_lt.le).mp
      ((hq_pc.mono_left hτ.1).intervalIntegrable hτ_lt.le)
  let Ψ (t s : ℝ) : ℝ := ⟪q t, ψ₀ t s⟫_ℝ
  have hΨ_meas : AEStronglyMeasurable (Function.uncurry Ψ) (μ_τ.prod μ_τ) :=
    (innerSL ℝ).aestronglyMeasurable_comp₂ hq_int.aestronglyMeasurable.comp_fst hψ₀_meas
  obtain ⟨Mq₀, hMq₀⟩ := hq_pc.bddAbove_norm
  let Mq : ℝ := max Mq₀ 0
  have hMq0 : 0 ≤ Mq := le_max_right _ _
  have hMq_bd : ∀ t ∈ Icc P.t₀ P.t₁, ‖q t‖ ≤ Mq := fun t ht ↦
    (hMq₀ ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  obtain ⟨Mφ, hMφ0, hMφ⟩ := exists_norm_bound_fderiv_phi ht01 hreg hx_cont hu_pc
  obtain ⟨My₀, hMy₀⟩ :=
    (isCompact_Icc.image_of_continuousOn (continuous_norm.comp_continuousOn hy_cont)).bddAbove
  let My : ℝ := max My₀ 0
  have hMy0 : 0 ≤ My := le_max_right _ _
  have hMy_bd : ∀ s ∈ Icc τ P.t₁, ‖y s‖ ≤ My := fun s hs ↦
    (hMy₀ ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  let K (t s : ℝ) : ℝ := if s ≤ t then Ψ t s else 0
  have htri_meas : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    (isClosed_le continuous_snd continuous_fst).measurableSet
  have hprod_mem : ∀ᵐ p : ℝ × ℝ ∂(μ_τ.prod μ_τ), p.1 ∈ Ioc τ P.t₁ ∧ p.2 ∈ Ioc τ P.t₁ := by
    dsimp [μ_τ]; rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hK_int : Integrable (Function.uncurry K) (μ_τ.prod μ_τ) := by
    have hK_eq : Function.uncurry K = Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} (Function.uncurry Ψ) :=
      by ext ⟨t, s⟩; simp [K, Set.indicator]
    rw [hK_eq]
    refine Integrable.of_bound (hΨ_meas.indicator htri_meas) (Mq * Mφ * My) ?_
    filter_upwards [hprod_mem] with p hp
    simp only [Set.indicator, mem_ofPred_eq]
    split_ifs
    · have hp1_cc : p.1 ∈ Icc P.t₀ P.t₁ := hsub_τ (Ioc_subset_Icc_self hp.1)
      have hp2_τ : p.2 ∈ Icc τ P.t₁ := Ioc_subset_Icc_self hp.2
      have hp2_cc : p.2 ∈ Icc P.t₀ P.t₁ := hsub_τ hp2_τ
      calc ‖Ψ p.1 p.2‖ = |⟪q p.1, φ_x p.1 p.2 (y p.2)⟫_ℝ| := Real.norm_eq_abs _
        _ ≤ ‖q p.1‖ * ‖φ_x p.1 p.2 (y p.2)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖q p.1‖ * (‖φ_x p.1 p.2‖ * ‖y p.2‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ Mq * (Mφ * My) := mul_le_mul (hMq_bd p.1 hp1_cc)
            (mul_le_mul (hMφ p.1 hp1_cc p.2 hp2_cc) (hMy_bd p.2 hp2_τ) (norm_nonneg _) hMφ0)
            (by positivity) hMq0
        _ = Mq * Mφ * My := by ring
    · rw [norm_zero]; positivity
  have hswap := MeasureTheory.integral_integral_swap hK_int
  have hy₀_cont : ContinuousOn y₀ (Icc τ P.t₁) := by
    have hI_cont : ContinuousOn (fun t ↦ ∫ s in τ..t, ψ₀ t s) (Icc τ P.t₁) := by
      rw [Metric.continuousOn_iff]
      intro t ht ε hε
      have hlen : 0 < P.t₁ - τ := sub_pos.mpr hτ_lt
      let ε₁ : ℝ := ε / (2 * (P.t₁ - τ))
      have hε₁ : 0 < ε₁ := by positivity
      obtain ⟨N, s_br, g, hs_mono, hs0, hslast, hg_cont, hg_eq, _⟩ :=
        hu_pc.exists_continuousExtension_pieces ht01
      have hs_sub : ∀ i : Fin (N + 1), Icc (s_br i.castSucc) (s_br i.succ) ⊆ Icc P.t₀ P.t₁ :=
        fun i _ hr ↦ ⟨hs0 ▸ (hs_mono.monotone (Fin.zero_le _) |>.trans hr.1),
          hr.2.trans (hslast ▸ hs_mono.monotone (Fin.le_last _))⟩
      have hδ_i : ∀ i : Fin (N + 1), ∃ δ > 0, ∀ t' ∈ Icc τ P.t₁, |t' - t| < δ →
          ∀ s ∈ Ico (s_br i.castSucc) (s_br i.succ) ∩ Icc τ P.t₁,
            ‖φ_x t' s (y s) - φ_x t s (y s)‖ ≤ ε₁ := fun i ↦ by
        let Ki : Set (ℝ × ℝ) := Icc τ P.t₁ ×ˢ Icc (s_br i.castSucc) (s_br i.succ)
        have hKi_c : IsCompact Ki := isCompact_Icc.prod isCompact_Icc
        have hx_ki : ContinuousOn (fun p : ℝ × ℝ ↦ x_star p.2) Ki :=
          hx_cont.comp continuous_snd.continuousOn fun _ hp ↦ hs_sub i hp.2
        have hg_ki : ContinuousOn (fun p : ℝ × ℝ ↦ g i p.2) Ki :=
          (hg_cont i).comp continuous_snd.continuousOn fun _ hp ↦ hp.2
        have hΦ_c : ContinuousOn (fun p : ℝ × ℝ ↦
            fderiv ℝ (fun z ↦ P.φ p.1 p.2 z (g i p.2)) (x_star p.2)) Ki :=
          hφx_cont.comp
            (continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.prodMk
              (hx_ki.prodMk hg_ki)))
            fun p hp ↦ ⟨hsub_τ hp.1, hs_sub i hp.2, by simpa using hγ⟩
        obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp
          (hKi_c.uniformContinuousOn_of_continuous hΦ_c) (ε₁ / (My + 1)) (by positivity)
        refine ⟨δ, hδ, fun t' ht' hdt s hs ↦ ?_⟩
        have hdp : dist (t', s) (t, s) < δ := by simpa [Prod.dist_eq, Real.dist_eq, hδ] using hdt
        have ho := hosc (t', s) ⟨ht', Ico_subset_Icc_self hs.1⟩
          (t, s) ⟨ht, Ico_subset_Icc_self hs.1⟩ hdp
        rw [dist_eq_norm] at ho
        dsimp only [φ_x]
        rw [← hg_eq i hs.1]
        have hys : ‖fderiv ℝ (fun z ↦ P.φ t' s z (g i s)) (x_star s) (y s) -
              fderiv ℝ (fun z ↦ P.φ t s z (g i s)) (x_star s) (y s)‖ ≤
            ‖fderiv ℝ (fun z ↦ P.φ t' s z (g i s)) (x_star s) -
              fderiv ℝ (fun z ↦ P.φ t s z (g i s)) (x_star s)‖ * ‖y s‖ := by
          rw [← sub_apply]
          exact ContinuousLinearMap.le_opNorm _ _
        calc ‖fderiv ℝ (fun z ↦ P.φ t' s z (g i s)) (x_star s) (y s) -
              fderiv ℝ (fun z ↦ P.φ t s z (g i s)) (x_star s) (y s)‖
            ≤ ‖fderiv ℝ (fun z ↦ P.φ t' s z (g i s)) (x_star s) -
                fderiv ℝ (fun z ↦ P.φ t s z (g i s)) (x_star s)‖ * ‖y s‖ := hys
          _ ≤ (ε₁ / (My + 1)) * My :=
              mul_le_mul ho.le (hMy_bd s hs.2) (norm_nonneg _) (by positivity)
          _ ≤ (ε₁ / (My + 1)) * (My + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ε₁ := div_mul_cancel₀ _ (by positivity)
      choose δ_i hδ_i0 hδ_i_bd using hδ_i
      let δ₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ_i
      have hδ₁ : 0 < δ₁ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ_i0 i
      have hδ_end : ∃ δ > 0, ∀ t' ∈ Icc τ P.t₁, |t' - t| < δ →
          ‖φ_x t' P.t₁ (y P.t₁) - φ_x t P.t₁ (y P.t₁)‖ ≤ ε₁ := by
        have hΦ_end : ContinuousOn
            (fun p : ℝ ↦ fderiv ℝ (fun z ↦ P.φ p P.t₁ z (u_star P.t₁)) (x_star P.t₁))
            (Icc τ P.t₁) :=
          hφx_cont.comp (continuous_id.continuousOn.prodMk
            (continuousOn_const (c := (P.t₁, x_star P.t₁, u_star P.t₁))))
            fun p hp ↦ ⟨hsub_τ hp, right_mem_Icc.mpr ht01.le, by simpa using hγ⟩
        obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp
          (isCompact_Icc.uniformContinuousOn_of_continuous hΦ_end) (ε₁ / (My + 1)) (by positivity)
        refine ⟨δ, hδ, fun t' ht' hdt ↦ ?_⟩
        have hdp : dist t' t < δ := by simpa [Real.dist_eq] using hdt
        have ho := hosc t' ht' t ht hdp
        rw [dist_eq_norm] at ho
        have hys : ‖φ_x t' P.t₁ (y P.t₁) - φ_x t P.t₁ (y P.t₁)‖ ≤
            ‖φ_x t' P.t₁ - φ_x t P.t₁‖ * ‖y P.t₁‖ := by
          rw [← sub_apply]
          exact ContinuousLinearMap.le_opNorm _ _
        calc ‖φ_x t' P.t₁ (y P.t₁) - φ_x t P.t₁ (y P.t₁)‖
            ≤ ‖φ_x t' P.t₁ - φ_x t P.t₁‖ * ‖y P.t₁‖ := hys
          _ ≤ (ε₁ / (My + 1)) * My := mul_le_mul ho.le
              (hMy_bd P.t₁ (right_mem_Icc.mpr hτ_lt.le)) (norm_nonneg _) (by positivity)
          _ ≤ (ε₁ / (My + 1)) * (My + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = ε₁ := div_mul_cancel₀ _ (by positivity)
      obtain ⟨δ_end, hδ_end0, hδ_end_bd⟩ := hδ_end
      let δ₂ : ℝ := ε / (2 * (Mφ * My + 1))
      have hδ₂ : 0 < δ₂ := by positivity
      refine ⟨min δ₁ (min δ_end δ₂), lt_min hδ₁ (lt_min hδ_end0 hδ₂), fun t' ht' hdt ↦ ?_⟩
      rw [Real.dist_eq] at hdt
      have hi_t := (hψ₀_pc t ht).intervalIntegrable hτ_lt.le
      have hi_t' := (hψ₀_pc t' ht').intervalIntegrable hτ_lt.le
      have h1 := hi_t'.mono_set (uIcc_subset_uIcc (uIcc_of_le hτ_lt.le ▸ left_mem_Icc.mpr hτ_lt.le)
        (uIcc_of_le hτ_lt.le ▸ ht'))
      have h2 := hi_t.mono_set (uIcc_subset_uIcc (uIcc_of_le hτ_lt.le ▸ left_mem_Icc.mpr hτ_lt.le)
        (uIcc_of_le hτ_lt.le ▸ ht'))
      have h3 := hi_t.mono_set (uIcc_subset_uIcc (uIcc_of_le hτ_lt.le ▸ left_mem_Icc.mpr hτ_lt.le)
        (uIcc_of_le hτ_lt.le ▸ ht))
      have h4 := hi_t.mono_set (uIcc_subset_uIcc (uIcc_of_le hτ_lt.le ▸ ht)
        (uIcc_of_le hτ_lt.le ▸ ht'))
      have hsub_int : (∫ s in τ..t', ψ₀ t' s) - ∫ s in τ..t, ψ₀ t s =
          (∫ s in τ..t', (ψ₀ t' s - ψ₀ t s)) + ∫ s in t..t', ψ₀ t s := by
        have h34 := intervalIntegral.integral_add_adjacent_intervals h3 h4
        rw [intervalIntegral.integral_sub h1 h2, eq_sub_of_add_eq' h34, sub_add_sub_cancel]
      have hbd1 : ‖∫ s in τ..t', (ψ₀ t' s - ψ₀ t s)‖ ≤ ε / 2 := by
        have hb : ‖∫ s in τ..t', (ψ₀ t' s - ψ₀ t s)‖ ≤ ε₁ * |t' - τ| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
          rw [uIoc_of_le ht'.1] at hs
          have hs_τ : s ∈ Icc τ P.t₁ := ⟨hs.1.le, hs.2.trans ht'.2⟩
          have hs_cc : s ∈ Icc P.t₀ P.t₁ := hsub_τ hs_τ
          rcases hs_cc.2.eq_or_lt with h_eq | hsb
          · have heq' : s = P.t₁ := h_eq
            subst heq'
            exact hδ_end_bd t' ht' (hdt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
          · obtain ⟨i, hi⟩ := exists_mem_Ico_of_sorted_pmp hs0 hslast ⟨hs_cc.1, hsb⟩
            exact hδ_i_bd i t' ht' (hdt.trans_le ((min_le_left _ _).trans
              (Finset.inf'_le δ_i (Finset.mem_univ i)))) s ⟨hi, hs_τ⟩
        have hlen_t' : |t' - τ| ≤ P.t₁ - τ := by
          rw [abs_of_nonneg (sub_nonneg.mpr ht'.1)]; linarith [ht'.2]
        calc ‖∫ s in τ..t', (ψ₀ t' s - ψ₀ t s)‖ ≤ ε₁ * |t' - τ| := hb
          _ ≤ ε₁ * (P.t₁ - τ) := mul_le_mul_of_nonneg_left hlen_t' hε₁.le
          _ = ε / 2 := by dsimp [ε₁]; field_simp [hlen.ne']
      have hbd2 : ‖∫ s in t..t', ψ₀ t s‖ < ε / 2 := by
        have hb : ‖∫ s in t..t', ψ₀ t s‖ ≤ (Mφ * My) * |t' - t| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
          have hs_τ : s ∈ Icc τ P.t₁ :=
            (uIcc_of_le hτ_lt.le ▸ uIcc_subset_uIcc (uIcc_of_le hτ_lt.le ▸ ht)
              (uIcc_of_le hτ_lt.le ▸ ht')) (uIoc_subset_uIcc hs)
          calc ‖φ_x t s (y s)‖ ≤ ‖φ_x t s‖ * ‖y s‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ Mφ * My := mul_le_mul (hMφ t (hsub_τ ht) s (hsub_τ hs_τ))
                (hMy_bd s hs_τ) (norm_nonneg _) hMφ0
        calc ‖∫ s in t..t', ψ₀ t s‖ ≤ (Mφ * My) * |t' - t| := hb
          _ ≤ (Mφ * My + 1) * |t' - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < (Mφ * My + 1) * δ₂ := mul_lt_mul_of_pos_left
              (hdt.trans_le ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)
          _ = ε / 2 := by dsimp [δ₂]; field_simp [(by positivity : Mφ * My + 1 ≠ 0)]
      rw [dist_eq_norm, hsub_int]
      exact (norm_add_le _ _).trans_lt (by linarith)
    exact (hy_cont.sub hI_cont).congr fun t ht ↦ by
      dsimp only [Pi.sub_apply]; rw [hy_eq t ht]; abel
  have hLHS_swap : ∫ t in Ioc τ P.t₁, (∫ s in Ioc τ P.t₁, K t s) =
      (∫ t in τ..P.t₁, ⟪q t, y t⟫_ℝ) - ∫ t in τ..P.t₁, ⟪q t, y₀ t⟫_ℝ := by
    have hcongr_t : ∀ t ∈ Ioc τ P.t₁, ∫ s in Ioc τ P.t₁, K t s = ⟪q t, y t⟫_ℝ - ⟪q t, y₀ t⟫_ℝ := by
      intro t ht
      have ht_τ : t ∈ Icc τ P.t₁ := Ioc_subset_Icc_self ht
      have hK_ind : (fun s ↦ K t s) = Set.indicator (Iic t) (fun s ↦ Ψ t s) := by
        ext s; simp [K, Set.indicator]
      have hset : Ioc τ P.t₁ ∩ Iic t = Ioc τ t := by
        ext s
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans ht.2⟩, h2⟩⟩
      have hi_ψ : IntervalIntegrable (ψ₀ t) volume τ t :=
        (hψ₀_pc t ht_τ).intervalIntegrable hτ_lt.le |>.mono_set
          (uIcc_subset_uIcc (uIcc_of_le hτ_lt.le ▸ left_mem_Icc.mpr hτ_lt.le)
            (uIcc_of_le hτ_lt.le ▸ ht_τ))
      have hlin := (InnerProductSpace.toDual ℝ E (q t)).intervalIntegral_comp_comm hi_ψ
      have hy_diff : (∫ s in τ..t, ψ₀ t s) = y t - y₀ t := by
        rw [hy_eq t ht_τ]; abel
      rw [hK_ind, setIntegral_indicator measurableSet_Iic, hset,
        ← intervalIntegral.integral_of_le ht.1.le]
      simpa only [Ψ, InnerProductSpace.toDual_apply_apply, hy_diff, inner_sub_right] using hlin
    have hi1 : IntervalIntegrable (fun t ↦ ⟪q t, y t⟫_ℝ) volume τ P.t₁ :=
      (((hq_pc.mono_left hτ.1).prodMk
        (isPiecewiseContinuousOn_of_continuousOn hy_cont)).comp_continuous
        continuous_inner).intervalIntegrable hτ_lt.le
    have hi2 : IntervalIntegrable (fun t ↦ ⟪q t, y₀ t⟫_ℝ) volume τ P.t₁ :=
      (((hq_pc.mono_left hτ.1).prodMk
        (isPiecewiseContinuousOn_of_continuousOn hy₀_cont)).comp_continuous
        continuous_inner).intervalIntegrable hτ_lt.le
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr_t,
      ← intervalIntegral.integral_of_le hτ_lt.le, intervalIntegral.integral_sub hi1 hi2]
  have hcongr_s : ∀ s ∈ Ioc τ P.t₁, ∫ t in Ioc τ P.t₁, K t s =
      ⟪∫ t in s..P.t₁, ContinuousLinearMap.adjoint (φ_x t s) (q t), y s⟫_ℝ := by
    intro s hs
    have hs_τ : s ∈ Icc τ P.t₁ := Ioc_subset_Icc_self hs
    have hs_cc : s ∈ Icc P.t₀ P.t₁ := hsub_τ hs_τ
    have hK_ind : (fun t ↦ K t s) = Set.indicator (Ici s) (fun t ↦ Ψ t s) := by
      ext t; simp [K, Set.indicator]
    have hset : Ioc τ P.t₁ ∩ Ici s = Icc s P.t₁ := by
      ext t
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨hs.1.trans_le h1, h2⟩, h1⟩⟩
    have hφx_adj_c : ContinuousOn (fun t ↦ ContinuousLinearMap.adjoint (φ_x t s))
        (Icc P.t₀ P.t₁) := by
      have hmap : ContinuousOn (fun t : ℝ ↦ (t, s, x_star s, u_star s)) (Icc P.t₀ P.t₁) :=
        continuous_id.continuousOn.prodMk
          (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (s, x_star s, u_star s)) _)
      exact ContinuousLinearMap.adjoint.continuous.comp_continuousOn
        (hφx_cont.comp hmap fun t ht ↦ ⟨ht, hs_cc, by simpa using hγ⟩)
    have hi_adj : IntervalIntegrable (fun t ↦ ContinuousLinearMap.adjoint (φ_x t s) (q t))
        volume s P.t₁ :=
      (IsPiecewiseContinuousOn.clm_apply (isPiecewiseContinuousOn_of_continuousOn hφx_adj_c)
        hq_pc).intervalIntegrable ht01.le |>.mono_set
        (uIcc_subset_uIcc (uIcc_of_le ht01.le ▸ hs_cc)
          (uIcc_of_le ht01.le ▸ right_mem_Icc.mpr ht01.le))
    have hlin := (InnerProductSpace.toDual ℝ E (y s)).intervalIntegral_comp_comm hi_adj
    rw [hK_ind, setIntegral_indicator measurableSet_Ici, hset,
      ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hs.2]
    rw [InnerProductSpace.toDual_apply_apply] at hlin
    rw [real_inner_comm, ← hlin]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [Ψ, ψ₀]
    rw [InnerProductSpace.toDual_apply_apply, ContinuousLinearMap.adjoint_inner_right,
      real_inner_comm]
  have hRHS_swap : ∫ s in Ioc τ P.t₁, (∫ t in Ioc τ P.t₁, K t s) =
      ∫ s in τ..P.t₁, ⟪∫ t in s..P.t₁, ContinuousLinearMap.adjoint (φ_x t s) (q t), y s⟫_ℝ := by
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr_s,
      ← intervalIntegral.integral_of_le hτ_lt.le]
  have hFub :
      (∫ s in τ..P.t₁, ⟪∫ t in s..P.t₁, ContinuousLinearMap.adjoint (φ_x t s) (q t), y s⟫_ℝ) =
      (∫ t in τ..P.t₁, ⟪q t, y t⟫_ℝ) - ∫ t in τ..P.t₁, ⟪q t, y₀ t⟫_ℝ := by
    rw [← hRHS_swap, ← hswap, hLHS_swap]
  have hterm3 : (∫ s in τ..P.t₁, ⟪ContinuousLinearMap.adjoint (φ_x P.t₁ s)
      (gradient P.S (x_star P.t₁)), y s⟫_ℝ) =
      ⟪gradient P.S (x_star P.t₁), y P.t₁⟫_ℝ - ⟪gradient P.S (x_star P.t₁), y₀ P.t₁⟫_ℝ := by
    have hi_end : IntervalIntegrable (fun s ↦ ψ₀ P.t₁ s) volume τ P.t₁ :=
      (hψ₀_pc P.t₁ (right_mem_Icc.mpr hτ_lt.le)).intervalIntegrable hτ_lt.le
    have hlin :=
      (InnerProductSpace.toDual ℝ E (gradient P.S (x_star P.t₁))).intervalIntegral_comp_comm hi_end
    have hy_t1 : (∫ s in τ..P.t₁, ψ₀ P.t₁ s) = y P.t₁ - y₀ P.t₁ := by
      rw [hy_eq P.t₁ (right_mem_Icc.mpr hτ_lt.le)]; abel
    have hcongr_adj : ∫ s in τ..P.t₁, ⟪ContinuousLinearMap.adjoint (φ_x P.t₁ s)
        (gradient P.S (x_star P.t₁)), y s⟫_ℝ =
        ∫ s in τ..P.t₁, ⟪gradient P.S (x_star P.t₁), ψ₀ P.t₁ s⟫_ℝ := by
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      exact ContinuousLinearMap.adjoint_inner_left _ _ _
    rw [hcongr_adj]
    simpa only [InnerProductSpace.toDual_apply_apply, hy_t1, inner_sub_right] using hlin
  have hi_qy : IntervalIntegrable (fun s ↦ ⟪q s, y s⟫_ℝ) volume τ P.t₁ :=
    (((hq_pc.mono_left hτ.1).prodMk
      (isPiecewiseContinuousOn_of_continuousOn hy_cont)).comp_continuous
      continuous_inner).intervalIntegrable hτ_lt.le
  have hi_adj_int : IntervalIntegrable
      (fun s ↦ ⟪∫ t in s..P.t₁, ContinuousLinearMap.adjoint (φ_x t s) (q t), y s⟫_ℝ)
      volume τ P.t₁ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hτ_lt.le]
    refine hK_int.integral_prod_right.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact hcongr_s s hs
  have hi_end_adj : IntervalIntegrable
      (fun s ↦ ⟪ContinuousLinearMap.adjoint (φ_x P.t₁ s) (gradient P.S (x_star P.t₁)), y s⟫_ℝ)
      volume τ P.t₁ := by
    have hpc : IsPiecewiseContinuousOn
        (fun s ↦ ⟪gradient P.S (x_star P.t₁), ψ₀ P.t₁ s⟫_ℝ) τ P.t₁ :=
      ((isPiecewiseContinuousOn_of_continuousOn continuousOn_const).prodMk
        (hψ₀_pc P.t₁ (right_mem_Icc.mpr hτ_lt.le))).comp_continuous continuous_inner
    exact (hpc.congr fun s _ ↦
      ContinuousLinearMap.adjoint_inner_left _ _ _).intervalIntegrable hτ_lt.le
  have hcongr_fx : ∫ s in τ..P.t₁, ⟪gradient (fun z ↦ P.f s z (u_star s)) (x_star s), y s⟫_ℝ =
      ∫ s in τ..P.t₁, (⟪q s, y s⟫_ℝ -
        ⟪∫ t in s..P.t₁, ContinuousLinearMap.adjoint (φ_x t s) (q t), y s⟫_ℝ -
        ⟪ContinuousLinearMap.adjoint (φ_x P.t₁ s) (gradient P.S (x_star P.t₁)), y s⟫_ℝ) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hs_cc : s ∈ Icc P.t₀ P.t₁ := hsub_τ (uIcc_of_le hτ_lt.le ▸ hs)
    have hfx_s : gradient (fun z ↦ P.f s z (u_star s)) (x_star s) =
        q s - (∫ t in s..P.t₁, ContinuousLinearMap.adjoint (φ_x t s) (q t)) -
          ContinuousLinearMap.adjoint (φ_x P.t₁ s) (gradient P.S (x_star P.t₁)) := by
      rw [hq_eq s hs_cc]; abel
    rw [hfx_s, inner_sub_left, inner_sub_left]
  rw [hcongr_fx, intervalIntegral.integral_sub (hi_qy.sub hi_adj_int) hi_end_adj,
    intervalIntegral.integral_sub hi_qy hi_adj_int, hFub, hterm3]
  abel

/-- **Marginal objective sensitivity for Volterra control (`5-4-Beweis.tex:80-108`)**:
outside a finite set `F ⊆ (t₀, t₁)` of jump points of `u_*`, for every `τ ∈ (t₀, t₁) \ F` and
`v ∈ P.U`, the normalized objective variation along the needle trajectory converges as `λ → 0⁺` to
`volterraPontryagin P τ (x_star τ) (u_star τ) p - volterraPontryagin P τ (x_star τ) v p`. -/
theorem volterra_marginal_objective_pontryagin_diff {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [TopologicalSpace X]
    {P : VolterraControlProblem E X} {x_star p p₀ q : ℝ → E} {u_star : ℝ → X} {γ : ℝ}
    (hadm : P.IsAdmissible x_star u_star) (hreg : P.IsLipRegularWith x_star γ)
    (hq_pc : IsPiecewiseContinuousOn q P.t₀ P.t₁)
    (hp₀_pc1 : TauCeti.IsPiecewiseC1On p₀ P.t₀ P.t₁) (heq_p : EqOn p p₀ (Ico P.t₀ P.t₁))
    (hp_end : p P.t₁ = 0) (hp_lim : Function.leftLim p P.t₁ = -gradient P.S (x_star P.t₁))
    (hp₀_pw : ∀ t ∈ Icc P.t₀ P.t₁, pwDeriv p₀ P.t₁ t = q t)
    (hq_eq : ∀ t ∈ Icc P.t₀ P.t₁, q t =
      (∫ s in t..P.t₁,
        ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ P.φ s t z (u_star t)) (x_star t)) (q s)) +
        ContinuousLinearMap.adjoint (fderiv ℝ (fun z ↦ P.φ P.t₁ t z (u_star t)) (x_star t))
          (gradient P.S (x_star P.t₁)) +
        gradient (fun z ↦ P.f t z (u_star t)) (x_star t)) :
    ∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo P.t₀ P.t₁ ∧
      ∀ τ ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ), ∀ v ∈ P.U,
        ∃ (lam₀ : ℝ) (x_lam : ℝ → ℝ → E),
          0 < lam₀ ∧
          (∀ lam ∈ Ioo 0 lam₀, P.IsAdmissible (x_lam lam) (volterraNeedleControl u_star τ v lam)) ∧
          TendstoUniformlyOn x_lam x_star (𝓝[>] 0) (Icc P.t₀ P.t₁) ∧
          Tendsto (fun lam ↦ (P.objective (x_lam lam) (volterraNeedleControl u_star τ v lam) -
              P.objective x_star u_star) / lam) (𝓝[>] 0)
            (𝓝 (volterraPontryagin P τ (x_star τ) (u_star τ) p -
              volterraPontryagin P τ (x_star τ) v p)) := by
  obtain ⟨ht01, hx_cont, hu_pc, _, _⟩ := (P.isAdmissible_iff _ _).mp hadm
  obtain ⟨hγ, _, hφ_cont, _, _, _, _⟩ := (P.isLipRegularWith_iff _ _).mp hreg
  obtain ⟨F, hF_sub, hneedle⟩ := exists_volterra_needle_variation hadm hreg
  have hp₀_end : p₀ P.t₁ = -gradient P.S (x_star P.t₁) := by
    rw [← IsPiecewiseC1HalfOpen.leftLim_eq_of_witness ht01 hp₀_pc1 heq_p, hp_lim]
  refine ⟨F, hF_sub, fun τ hτ v hv ↦ ?_⟩
  obtain ⟨lam₀, x_lam, y, hlam₀, hy_cont, hy_eq, hx_props, hunif_x, _, hJ_lim⟩ := hneedle τ hτ v hv
  let y₀ : ℝ → E := fun t ↦ P.φ t τ (x_star τ) v - P.φ t τ (x_star τ) (u_star τ)
  have hshad := volterra_shadow_price_identity ht01 (Ioo_subset_Icc_self hτ.1) hx_cont hu_pc hreg
    hq_pc hq_eq hy_cont hy_eq (y₀ := y₀)
  have hH_val : ∀ w : X, volterraPontryagin P τ (x_star τ) w p =
      -(∫ t in τ..P.t₁, ⟪q t, P.φ t τ (x_star τ) w⟫_ℝ) -
        ⟪gradient P.S (x_star P.t₁), P.φ P.t₁ τ (x_star τ) w⟫_ℝ - P.f τ (x_star τ) w := by
    intro w
    have hφ_c : ContinuousOn (fun t ↦ P.φ t τ (x_star τ) w) (Icc P.t₀ P.t₁) :=
      hφ_cont.comp (continuous_id.continuousOn.prodMk
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (τ, x_star τ, w)) _))
        fun t ht ↦ ⟨ht, Ioo_subset_Icc_self hτ.1, by simpa using hγ⟩
    rw [volterraPontryagin_eq_volterraContinuousPontryagin ht01 hp₀_pc1 heq_p hp_end
      (Ioo_subset_Ico_self hτ.1) hφ_c, volterraContinuousPontryagin_apply, hp₀_end,
      inner_neg_right, real_inner_comm (gradient P.S (x_star P.t₁))]
    have hint_eq : ∫ t in τ..P.t₁, ⟪P.φ t τ (x_star τ) w, pwDeriv p₀ P.t₁ t⟫_ℝ =
        ∫ t in τ..P.t₁, ⟪q t, P.φ t τ (x_star τ) w⟫_ℝ := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have ht_cc : t ∈ Icc P.t₀ P.t₁ :=
        (uIcc_of_le ht01.le ▸ uIcc_subset_uIcc (uIcc_of_le ht01.le ▸ Ioo_subset_Icc_self hτ.1)
          (uIcc_of_le ht01.le ▸ right_mem_Icc.mpr ht01.le)) ht
      rw [hp₀_pw t ht_cc, real_inner_comm]
    rw [hint_eq]; ring
  have hφ_sub_pc (w : X) : IsPiecewiseContinuousOn (fun t ↦ P.φ t τ (x_star τ) w) τ P.t₁ :=
    isPiecewiseContinuousOn_of_continuousOn (hφ_cont.comp (continuous_id.continuousOn.prodMk
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (τ, x_star τ, w)) _))
      fun t ht ↦ ⟨Icc_subset_Icc_left hτ.1.1.le ht, Ioo_subset_Icc_self hτ.1, by simpa using hγ⟩)
  have hi_inner (w : X) : IntervalIntegrable (fun t ↦ ⟪q t, P.φ t τ (x_star τ) w⟫_ℝ)
      volume τ P.t₁ :=
    (((hq_pc.mono_left hτ.1.1.le).prodMk (hφ_sub_pc w)).comp_continuous
      continuous_inner).intervalIntegrable hτ.1.2.le
  have hlim_eq : P.f τ (x_star τ) v - P.f τ (x_star τ) (u_star τ) +
      (∫ t in τ..P.t₁, ⟪gradient (fun z ↦ P.f t z (u_star t)) (x_star t), y t⟫_ℝ) +
      ⟪gradient P.S (x_star P.t₁), y P.t₁⟫_ℝ =
      volterraPontryagin P τ (x_star τ) (u_star τ) p - volterraPontryagin P τ (x_star τ) v p := by
    rw [add_assoc, hshad, hH_val (u_star τ), hH_val v]
    have hcongr_y₀ : (∫ t in τ..P.t₁, ⟪q t, y₀ t⟫_ℝ) =
        (∫ t in τ..P.t₁, ⟪q t, P.φ t τ (x_star τ) v⟫_ℝ) -
          ∫ t in τ..P.t₁, ⟪q t, P.φ t τ (x_star τ) (u_star τ)⟫_ℝ := by
      rw [← intervalIntegral.integral_sub (hi_inner v) (hi_inner (u_star τ))]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [y₀]; exact inner_sub_right _ _ _
    dsimp only [y₀] at hcongr_y₀ ⊢
    rw [hcongr_y₀, inner_sub_right]
    ring
  rw [hlim_eq] at hJ_lim
  exact ⟨lam₀, x_lam, hlam₀, fun lam hlam ↦ (hx_props lam hlam).1, hunif_x, hJ_lim⟩

/-- **Stieltjes Pontryagin Maximum Principle (`SatzPMPeinfachIGL2`, `5-2-PMP.tex:33-55`)**:
if `(x_*, u_*)` is a strong local minimum of `P` and satisfies strip regularity `𝒜^ℐ_Lip`,
there exists a half-open piecewise-`C¹` multiplier `p ∈ PC₁([t₀, t₁), E)` satisfying:
- `(a)` the Stieltjes adjoint equation on `[t₀, t₁)`,
- `(b)` the jump transversality conditions `p(t₁⁻) = -∇S(x_*(t₁))` and `p(t₁) = 0`, and
- `(c)` the Pontryagin maximum condition for `H^ℐ` outside a finite subset `F ⊆ (t₀, t₁)` and
  almost everywhere on `[t₀, t₁]`. -/
theorem volterra_pontryagin_maximum_principle_stieltjes {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [TopologicalSpace X]
    {P : VolterraControlProblem E X} {x_star : ℝ → E} {u_star : ℝ → X}
    (hmin : P.IsStrongLocalMin x_star u_star) (hreg : P.IsLipRegular x_star) :
    ∃ p : ℝ → E,
      IsPiecewiseC1HalfOpen p P.t₀ P.t₁ ∧
      (∀ t ∈ Ico P.t₀ P.t₁,
        pwDeriv p P.t₁ t = -gradient (fun y ↦ volterraPontryagin P t y (u_star t) p) (x_star t) ∧
        pwDeriv p P.t₁ t =
          (∫ᵛ τ in Ioc t P.t₁,
            ContinuousLinearMap.adjoint
              (fderiv ℝ (fun y ↦ P.φ τ t y (u_star t)) (x_star t))
              ∂[ContinuousLinearMap.id ℝ (E →L[ℝ] E); volterraStieltjesMeasure p P.t₀ P.t₁]) +
            gradient (fun y ↦ P.f t y (u_star t)) (x_star t)) ∧
      Function.leftLim p P.t₁ = -gradient P.S (x_star P.t₁) ∧
      p P.t₁ = 0 ∧
      (∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo P.t₀ P.t₁ ∧
        ∀ t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ),
          (∀ v ∈ P.U, volterraPontryagin P t (x_star t) v p ≤
            volterraPontryagin P t (x_star t) (u_star t) p) ∧
          volterraPontryagin P t (x_star t) (u_star t) p =
            volterraHamiltonian P t (x_star t) p) ∧
      (∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
        (∀ v ∈ P.U, volterraPontryagin P t (x_star t) v p ≤
          volterraPontryagin P t (x_star t) (u_star t) p) ∧
        volterraPontryagin P t (x_star t) (u_star t) p =
          volterraHamiltonian P t (x_star t) p) := by
  obtain ⟨hadm, ε_min, hε_min, hloc⟩ := (P.isStrongLocalMin_iff _ _).mp hmin
  obtain ⟨ht01, hx_cont, hu_pc, hu_mem, _⟩ := (P.isAdmissible_iff _ _).mp hadm
  obtain ⟨γ, hreg_γ⟩ := (P.isLipRegular_iff _).mp hreg
  have hγ : 0 < γ := ((P.isLipRegularWith_iff _ _).mp hreg_γ).1
  obtain ⟨p, p₀, q, hq_pc, hp₀_pc1, hp_ho, heq_p, hp₀_pw, _, hp₀_end, hp_end, hp_lim,
    hp_adj, hp₀_adj, _⟩ := existsUnique_volterra_adjoint ht01 hx_cont hu_pc hreg_γ
  have hq_eq : ∀ t ∈ Icc P.t₀ P.t₁, q t =
      (∫ τ in t..P.t₁,
        ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ τ t y (u_star t)) (x_star t)) (q τ)) +
        ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ P.t₁ t y (u_star t)) (x_star t))
          (gradient P.S (x_star P.t₁)) +
        gradient (fun y ↦ P.f t y (u_star t)) (x_star t) := by
    intro t ht
    have hgrad := gradient_volterraContinuousPontryagin (x₀ := x_star t) (u := u_star t)
      ht01 hreg_γ hp₀_pc1 ht (by simpa using hγ)
    have hpw_int : ∫ τ in t..P.t₁,
        ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ τ t y (u_star t)) (x_star t))
          (pwDeriv p₀ P.t₁ τ) =
        ∫ τ in t..P.t₁,
          ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ τ t y (u_star t)) (x_star t))
            (q τ) := by
      refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
      have hτ_cc : τ ∈ Icc P.t₀ P.t₁ :=
        (uIcc_of_le ht01.le ▸ uIcc_subset_uIcc (uIcc_of_le ht01.le ▸ ht)
          (uIcc_of_le ht01.le ▸ right_mem_Icc.mpr ht01.le)) hτ
      rw [hp₀_pw τ hτ_cc]
    have h1 := hp₀_adj t ht
    rw [hp₀_pw t ht, hgrad, hp₀_end, hpw_int, map_neg] at h1
    rw [h1]; abel
  obtain ⟨F, hF_sub, hmarg⟩ := volterra_marginal_objective_pontryagin_diff hadm hreg_γ hq_pc
    hp₀_pc1 heq_p hp_end hp_lim hp₀_pw hq_eq
  have hmax_Ioo : ∀ t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ),
      (∀ v ∈ P.U, volterraPontryagin P t (x_star t) v p ≤
        volterraPontryagin P t (x_star t) (u_star t) p) ∧
      volterraPontryagin P t (x_star t) (u_star t) p =
        volterraHamiltonian P t (x_star t) p := by
    intro t ht
    have hineq (v : X) (hv : v ∈ P.U) : volterraPontryagin P t (x_star t) v p ≤
        volterraPontryagin P t (x_star t) (u_star t) p := by
      obtain ⟨lam₀, x_lam, hlam₀, hadm_l, hunif_x, htend⟩ := hmarg t ht v hv
      have hev : ∀ᶠ lam in 𝓝[>] (0 : ℝ), 0 ≤
          (P.objective (x_lam lam) (volterraNeedleControl u_star t v lam) -
            P.objective x_star u_star) / lam := by
        filter_upwards [Ioo_mem_nhdsGT hlam₀,
          (Metric.tendstoUniformlyOn_iff.mp hunif_x) ε_min hε_min] with lam hlam hnear
        refine div_nonneg (sub_nonneg.mpr (hloc _ _ (hadm_l lam hlam) fun s hs ↦ ?_)) hlam.1.le
        rw [← dist_eq_norm, dist_comm]; exact hnear s hs
      linarith [ge_of_tendsto htend hev]
    refine ⟨hineq, ?_⟩
    rw [volterraHamiltonian_apply]
    refine (csSup_eq_of_forall_le_of_forall_lt_exists_gt
      ⟨_, mem_image_of_mem _ (hu_mem (Ioo_subset_Icc_self ht.1))⟩ ?_ ?_).symm
    · rintro _ ⟨v, hv, rfl⟩; exact hineq v hv
    · intro w hw; exact ⟨_, mem_image_of_mem _ (hu_mem (Ioo_subset_Icc_self ht.1)), hw⟩
  have hae : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
      (∀ v ∈ P.U, volterraPontryagin P t (x_star t) v p ≤
        volterraPontryagin P t (x_star t) (u_star t) p) ∧
      volterraPontryagin P t (x_star t) (u_star t) p =
        volterraHamiltonian P t (x_star t) p := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have hnotF : ∀ᵐ t ∂(volume.restrict (Ioo P.t₀ P.t₁)), t ∉ (F : Set ℝ) :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (by simpa using F.finite_toSet.measure_zero volume))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hnotF] with t ht_oo ht_nf
    exact hmax_Ioo t ⟨ht_oo, ht_nf⟩
  exact ⟨p, hp_ho, hp_adj, hp_lim, hp_end, ⟨F, hF_sub, hmax_Ioo⟩, hae⟩

/-- **Continuous-adjoint Pontryagin Maximum Principle (`SatzPMPeinfachIGL`, `5-2-PMP.tex:71-92`)**:
deduced directly from `volterra_pontryagin_maximum_principle_stieltjes`. Under the hypotheses of
`SatzPMPeinfachIGL2`, there exists a continuous piecewise-`C¹` multiplier `p₀ ∈ PC₁([t₀, t₁], E)`
satisfying:
- `(a)` `pwDeriv p₀ P.t₁ t = -∇_x H₀^ℐ(t, x_*(t), u_*(t), p₀)` for all `t ∈ [t₀, t₁]`,
- `(b)` `p₀(t₁) = -∇S(x_*(t₁))`, and
- `(c)` the Pontryagin maximum condition for `H₀^ℐ` outside a finite subset `F ⊆ (t₀, t₁)` and
  almost everywhere on `[t₀, t₁]`. -/
theorem volterra_pontryagin_maximum_principle {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [TopologicalSpace X]
    {P : VolterraControlProblem E X} {x_star : ℝ → E} {u_star : ℝ → X}
    (hmin : P.IsStrongLocalMin x_star u_star) (hreg : P.IsLipRegular x_star) :
    ∃ p₀ : ℝ → E,
      TauCeti.IsPiecewiseC1On p₀ P.t₀ P.t₁ ∧
      (∀ t ∈ Icc P.t₀ P.t₁, pwDeriv p₀ P.t₁ t =
        -gradient (fun y ↦ volterraContinuousPontryagin P t y (u_star t) p₀) (x_star t)) ∧
      p₀ P.t₁ = -gradient P.S (x_star P.t₁) ∧
      (∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo P.t₀ P.t₁ ∧
        ∀ t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ),
          (∀ v ∈ P.U, volterraContinuousPontryagin P t (x_star t) v p₀ ≤
            volterraContinuousPontryagin P t (x_star t) (u_star t) p₀) ∧
          volterraContinuousPontryagin P t (x_star t) (u_star t) p₀ =
            volterraContinuousHamiltonian P t (x_star t) p₀) ∧
      (∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
        (∀ v ∈ P.U, volterraContinuousPontryagin P t (x_star t) v p₀ ≤
          volterraContinuousPontryagin P t (x_star t) (u_star t) p₀) ∧
        volterraContinuousPontryagin P t (x_star t) (u_star t) p₀ =
          volterraContinuousHamiltonian P t (x_star t) p₀) := by
  obtain ⟨hadm, _, _, _⟩ := (P.isStrongLocalMin_iff _ _).mp hmin
  obtain ⟨ht01, hx_cont, hu_pc, hu_mem, _⟩ := (P.isAdmissible_iff _ _).mp hadm
  obtain ⟨γ, hreg_γ⟩ := (P.isLipRegular_iff _).mp hreg
  obtain ⟨hγ, _, hφ_cont, _, hfx_cont, hφx_cont, _⟩ := (P.isLipRegularWith_iff _ _).mp hreg_γ
  obtain ⟨p, hp_ho, hp_adj, hp_lim, hp_end, ⟨F, hF_sub, hmax_Ioo⟩, _⟩ :=
    volterra_pontryagin_maximum_principle_stieltjes hmin hreg
  obtain ⟨p₀, hp₀_pc1, heq_p⟩ := hp_ho
  have hp₀_end : p₀ P.t₁ = -gradient P.S (x_star P.t₁) := by
    rw [← IsPiecewiseC1HalfOpen.leftLim_eq_of_witness ht01 hp₀_pc1 heq_p, hp_lim]
  have hH_eq : ∀ t ∈ Ico P.t₀ P.t₁, ∀ x : E, ‖x - x_star t‖ < γ → ∀ u : X,
      volterraPontryagin P t x u p = volterraContinuousPontryagin P t x u p₀ := by
    intro t ht x hx u
    have hφ_c : ContinuousOn (fun τ ↦ P.φ τ t x u) (Icc P.t₀ P.t₁) :=
      hφ_cont.comp (continuous_id.continuousOn.prodMk
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (t, x, u)) _))
        fun τ hτ ↦ ⟨hτ, Ico_subset_Icc_self ht, hx⟩
    exact volterraPontryagin_eq_volterraContinuousPontryagin ht01 hp₀_pc1 heq_p hp_end ht hφ_c
  have hp₀_adj_Ico : ∀ t ∈ Ico P.t₀ P.t₁, pwDeriv p₀ P.t₁ t =
      -gradient (fun y ↦ volterraContinuousPontryagin P t y (u_star t) p₀) (x_star t) := by
    intro t ht
    have hev : (fun y ↦ volterraPontryagin P t y (u_star t) p) =ᶠ[𝓝 (x_star t)]
        fun y ↦ volterraContinuousPontryagin P t y (u_star t) p₀ := by
      filter_upwards [Metric.ball_mem_nhds (x_star t) hγ] with y hy
      exact hH_eq t ht y (by simpa [Metric.mem_ball, dist_eq_norm] using hy) (u_star t)
    have hgrad_eq : gradient (fun y ↦ volterraPontryagin P t y (u_star t) p) (x_star t) =
        gradient (fun y ↦ volterraContinuousPontryagin P t y (u_star t) p₀) (x_star t) := by
      simp only [gradient, hev.fderiv_eq]
    rw [← IsPiecewiseC1HalfOpen.pwDeriv_eqOn_Ico heq_p ht, (hp_adj t ht).1, hgrad_eq]
  have hp₀_adj_end : pwDeriv p₀ P.t₁ P.t₁ =
      -gradient (fun y ↦ volterraContinuousPontryagin P P.t₁ y (u_star P.t₁) p₀)
        (x_star P.t₁) := by
    let lhs := pwDeriv p₀ P.t₁
    let rhs : ℝ → E := fun t ↦
      -gradient (fun y ↦ volterraContinuousPontryagin P t y (u_star t) p₀) (x_star t)
    have hlhs_c : ContinuousWithinAt lhs (Icc P.t₀ P.t₁) P.t₁ := by
      obtain ⟨Sp, hSp, hc_p, _⟩ := isPiecewiseContinuousOn_pwDeriv hp₀_pc1 ht01.le
      exact hc_p P.t₁ ⟨right_mem_Icc.mpr ht01.le, fun h ↦ (hSp h).2.ne rfl⟩
    have hu_c_end : ContinuousWithinAt u_star (Icc P.t₀ P.t₁) P.t₁ := by
      obtain ⟨Su, hSu, hc_u, _⟩ := hu_pc
      exact hc_u P.t₁ ⟨right_mem_Icc.mpr ht01.le, fun h ↦ (hSu h).2.ne rfl⟩
    have hrhs_c : ContinuousWithinAt rhs (Icc P.t₀ P.t₁) P.t₁ := by
      let rhs₁ (t : ℝ) : E :=
        ∫ τ in t..P.t₁,
          ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ τ t y (u_star t)) (x_star t))
            (pwDeriv p₀ P.t₁ τ)
      let rhs₂ (t : ℝ) : E :=
        -ContinuousLinearMap.adjoint (fderiv ℝ (fun y ↦ P.φ P.t₁ t y (u_star t)) (x_star t))
          (p₀ P.t₁) +
          gradient (fun y ↦ P.f t y (u_star t)) (x_star t)
      have hrhs_eq : EqOn rhs (fun t ↦ rhs₁ t + rhs₂ t) (Icc P.t₀ P.t₁) := fun t ht ↦ by
        dsimp only [rhs, rhs₁, rhs₂]
        rw [gradient_volterraContinuousPontryagin ht01 hreg_γ hp₀_pc1 ht (by simpa using hγ)]
        abel
      have hrhs₂_c : ContinuousWithinAt rhs₂ (Icc P.t₀ P.t₁) P.t₁ := by
        have hmap_end : ContinuousWithinAt (fun t ↦ (P.t₁, t, x_star t, u_star t))
            (Icc P.t₀ P.t₁) P.t₁ :=
          continuousWithinAt_const.prodMk (continuousWithinAt_id.prodMk
            ((hx_cont P.t₁ (right_mem_Icc.mpr ht01.le)).prodMk hu_c_end))
        have hφx_end : ContinuousWithinAt
            (fun t ↦ fderiv ℝ (fun y ↦ P.φ P.t₁ t y (u_star t)) (x_star t))
            (Icc P.t₀ P.t₁) P.t₁ :=
          ContinuousWithinAt.comp (f := fun t ↦ (P.t₁, t, x_star t, u_star t))
            (g := fun q : ℝ × ℝ × E × X ↦
              fderiv ℝ (fun y ↦ P.φ q.1 q.2.1 y q.2.2.2) q.2.2.1)
            (hφx_cont (P.t₁, P.t₁, x_star P.t₁, u_star P.t₁)
              ⟨right_mem_Icc.mpr ht01.le, right_mem_Icc.mpr ht01.le, by simpa using hγ⟩)
            hmap_end fun t ht ↦ ⟨right_mem_Icc.mpr ht01.le, ht, by simpa using hγ⟩
        have hadj_end : ContinuousWithinAt
            (fun t ↦ ContinuousLinearMap.adjoint
              (fderiv ℝ (fun y ↦ P.φ P.t₁ t y (u_star t)) (x_star t)) (p₀ P.t₁))
            (Icc P.t₀ P.t₁) P.t₁ :=
          (ContinuousLinearMap.adjoint.continuous.continuousAt.comp_continuousWithinAt
            hφx_end).clm_apply continuousWithinAt_const
        have hmap_f : ContinuousWithinAt (fun t ↦ (t, x_star t, u_star t)) (Icc P.t₀ P.t₁) P.t₁ :=
          continuousWithinAt_id.prodMk
            ((hx_cont P.t₁ (right_mem_Icc.mpr ht01.le)).prodMk hu_c_end)
        have hfx_end : ContinuousWithinAt
            (fun t ↦ fderiv ℝ (fun y ↦ P.f t y (u_star t)) (x_star t)) (Icc P.t₀ P.t₁) P.t₁ :=
          ContinuousWithinAt.comp (f := fun t ↦ (t, x_star t, u_star t))
            (g := fun q : ℝ × E × X ↦ fderiv ℝ (fun y ↦ P.f q.1 y q.2.2) q.2.1)
            (hfx_cont (P.t₁, x_star P.t₁, u_star P.t₁)
              ⟨right_mem_Icc.mpr ht01.le, by simpa using hγ⟩)
            hmap_f fun t ht ↦ ⟨ht, by simpa using hγ⟩
        have hgrad_end : ContinuousWithinAt
            (fun t ↦ gradient (fun y ↦ P.f t y (u_star t)) (x_star t))
            (Icc P.t₀ P.t₁) P.t₁ := by
          refine ContinuousWithinAt.congr
            (((InnerProductSpace.toDual ℝ E).symm.continuous.tendsto _).comp hfx_end)
            (fun t ht ↦ ?_) ?_
          · apply (InnerProductSpace.toDual ℝ E).injective
            rw [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
            have hd := ((P.isLipRegularWith_iff _ _).mp hreg_γ).2.2.2.1 t ht (x_star t)
              (by simpa using hγ) (u_star t) |>.1
            exact (hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt).fderiv.symm
          · apply (InnerProductSpace.toDual ℝ E).injective
            rw [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
            have hd := ((P.isLipRegularWith_iff _ _).mp hreg_γ).2.2.2.1 P.t₁
              (right_mem_Icc.mpr ht01.le) (x_star P.t₁) (by simpa using hγ) (u_star P.t₁) |>.1
            exact (hasGradientAt_iff_hasFDerivAt.mp hd.hasGradientAt).fderiv.symm
        exact hadj_end.neg.add hgrad_end
      have hrhs₁_c : ContinuousWithinAt rhs₁ (Icc P.t₀ P.t₁) P.t₁ := by
        rw [ContinuousWithinAt, show rhs₁ P.t₁ = 0 by simp [rhs₁], Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨Mq₀, hMq₀⟩ := (isPiecewiseContinuousOn_pwDeriv hp₀_pc1 ht01.le).bddAbove_norm
        let Mq : ℝ := max Mq₀ 0
        have hMq0 : 0 ≤ Mq := le_max_right _ _
        have hMq_bd : ∀ τ ∈ Icc P.t₀ P.t₁, ‖pwDeriv p₀ P.t₁ τ‖ ≤ Mq := fun τ hτ ↦
          (hMq₀ ⟨τ, hτ, rfl⟩).trans (le_max_left _ _)
        obtain ⟨Mφ, hMφ0, hMφ⟩ := exists_norm_bound_fderiv_phi ht01 hreg_γ hx_cont hu_pc
        let C : ℝ := Mφ * Mq + 1
        have hC_pos : 0 < C := by positivity
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds P.t₁ (div_pos hε hC_pos)),
          self_mem_nhdsWithin] with t ht_d ht_cc
        rw [dist_zero_right]
        have hbd : ‖rhs₁ t‖ ≤ (Mφ * Mq) * |P.t₁ - t| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
          have hτ_cc : τ ∈ Icc P.t₀ P.t₁ :=
            (uIcc_of_le ht01.le ▸ uIcc_subset_uIcc (uIcc_of_le ht01.le ▸ ht_cc)
              (uIcc_of_le ht01.le ▸ right_mem_Icc.mpr ht01.le)) (uIoc_subset_uIcc hτ)
          calc ‖ContinuousLinearMap.adjoint
                  (fderiv ℝ (fun y ↦ P.φ τ t y (u_star t)) (x_star t))
                  (pwDeriv p₀ P.t₁ τ)‖
              ≤ ‖ContinuousLinearMap.adjoint
                  (fderiv ℝ (fun y ↦ P.φ τ t y (u_star t)) (x_star t))‖ *
                  ‖pwDeriv p₀ P.t₁ τ‖ := ContinuousLinearMap.le_opNorm _ _
            _ = ‖fderiv ℝ (fun y ↦ P.φ τ t y (u_star t)) (x_star t)‖ *
                  ‖pwDeriv p₀ P.t₁ τ‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
            _ ≤ Mφ * Mq := mul_le_mul (hMφ τ hτ_cc t ht_cc) (hMq_bd τ hτ_cc)
                (norm_nonneg _) hMφ0
        have hdt : |P.t₁ - t| < ε / C := by
          rw [abs_sub_comm, ← Real.dist_eq]
          exact Metric.mem_ball.mp ht_d
        calc ‖rhs₁ t‖ ≤ (Mφ * Mq) * |P.t₁ - t| := hbd
          _ ≤ C * |P.t₁ - t| := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (abs_nonneg _)
          _ < C * (ε / C) := mul_lt_mul_of_pos_left hdt hC_pos
          _ = ε := mul_div_cancel₀ _ hC_pos.ne'
      exact (hrhs₁_c.add hrhs₂_c).congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun t ht ↦ hrhs_eq ht)
        (hrhs_eq (right_mem_Icc.mpr ht01.le))
    have hne : (𝓝[Ioo P.t₀ P.t₁] P.t₁).NeBot := right_nhdsWithin_Ioo_neBot ht01
    have hle : 𝓝[Ioo P.t₀ P.t₁] P.t₁ ≤ 𝓝[Icc P.t₀ P.t₁] P.t₁ :=
      nhdsWithin_mono _ Ioo_subset_Icc_self
    have hev : ∀ᶠ t in 𝓝[Ioo P.t₀ P.t₁] P.t₁, lhs t = rhs t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact hp₀_adj_Ico t (Ioo_subset_Ico_self ht)
    exact tendsto_nhds_unique_of_eventuallyEq (hlhs_c.tendsto.mono_left hle)
      (hrhs_c.tendsto.mono_left hle) hev
  have hp₀_adj : ∀ t ∈ Icc P.t₀ P.t₁, pwDeriv p₀ P.t₁ t =
      -gradient (fun y ↦ volterraContinuousPontryagin P t y (u_star t) p₀) (x_star t) :=
    fun t ht ↦ by
    rcases ht.2.eq_or_lt with rfl | htb
    · exact hp₀_adj_end
    · exact hp₀_adj_Ico t ⟨ht.1, htb⟩
  have hmax_Ioo' : ∀ t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ),
      (∀ v ∈ P.U, volterraContinuousPontryagin P t (x_star t) v p₀ ≤
        volterraContinuousPontryagin P t (x_star t) (u_star t) p₀) ∧
      volterraContinuousPontryagin P t (x_star t) (u_star t) p₀ =
        volterraContinuousHamiltonian P t (x_star t) p₀ := by
    intro t ht
    have h_eq : ∀ w : X, volterraPontryagin P t (x_star t) w p =
        volterraContinuousPontryagin P t (x_star t) w p₀ := fun w ↦
      hH_eq t (Ioo_subset_Ico_self ht.1) (x_star t) (by simpa using hγ) w
    obtain ⟨hm1, _⟩ := hmax_Ioo t ht
    have hm1' : ∀ v ∈ P.U, volterraContinuousPontryagin P t (x_star t) v p₀ ≤
        volterraContinuousPontryagin P t (x_star t) (u_star t) p₀ := fun v hv ↦ by
      rw [← h_eq v, ← h_eq (u_star t)]; exact hm1 v hv
    refine ⟨hm1', ?_⟩
    rw [volterraContinuousHamiltonian_apply]
    refine (csSup_eq_of_forall_le_of_forall_lt_exists_gt
      ⟨_, mem_image_of_mem _ (hu_mem (Ioo_subset_Icc_self ht.1))⟩ ?_ ?_).symm
    · rintro _ ⟨v, hv, rfl⟩; exact hm1' v hv
    · intro w hw; exact ⟨_, mem_image_of_mem _ (hu_mem (Ioo_subset_Icc_self ht.1)), hw⟩
  have hae' : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
      (∀ v ∈ P.U, volterraContinuousPontryagin P t (x_star t) v p₀ ≤
        volterraContinuousPontryagin P t (x_star t) (u_star t) p₀) ∧
      volterraContinuousPontryagin P t (x_star t) (u_star t) p₀ =
        volterraContinuousHamiltonian P t (x_star t) p₀ := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    have hnotF : ∀ᵐ t ∂(volume.restrict (Ioo P.t₀ P.t₁)), t ∉ (F : Set ℝ) :=
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (by simpa using F.finite_toSet.measure_zero volume))
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hnotF] with t ht_oo ht_nf
    exact hmax_Ioo' t ⟨ht_oo, ht_nf⟩
  exact ⟨p₀, hp₀_pc1, hp₀_adj, hp₀_end, ⟨F, hF_sub, hmax_Ioo'⟩, hae'⟩

end VolterraControlPMPTheorems

section VolterraPMPValidation

private lemma not_isPiecewiseC1On_mul_sqrt_abs :
    ¬ TauCeti.IsPiecewiseC1On (fun t : ℝ ↦ t * Real.sqrt |t - 1 / 2|) 0 1 := by
  intro hx
  obtain ⟨K, hK⟩ := hx.exists_lipschitzOnWith
  rw [uIcc_of_le zero_le_one] at hK
  let M : ℝ := (K : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  let ε : ℝ := min (1 / 2 : ℝ) (1 / (8 * M ^ 2))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε_le_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_le_bound : ε ≤ 1 / (8 * M ^ 2) := min_le_right _ _
  have ha_mem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hb_mem : (1 / 2 + ε : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hdist := LipschitzOnWith.le_add_mul hK hb_mem ha_mem
  rw [Real.dist_eq] at hdist
  have hxa : (1 / 2 : ℝ) * Real.sqrt |(1 / 2 : ℝ) - 1 / 2| = 0 := by norm_num
  have habs_b : |(1 / 2 + ε : ℝ) - 1 / 2| = ε := by
    rw [show (1 / 2 + ε : ℝ) - 1 / 2 = ε by ring, abs_of_pos hε_pos]
  rw [hxa, habs_b, zero_add] at hdist
  have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  have hsqrt_sq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_pos.le
  have h8 : 8 * M ^ 2 * ε ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact hε_le_bound
  have hprod : (M * Real.sqrt ε - 1 / 2) * (M * Real.sqrt ε + 1 / 2) < 0 := by
    calc (M * Real.sqrt ε - 1 / 2) * (M * Real.sqrt ε + 1 / 2)
        = M ^ 2 * (Real.sqrt ε * Real.sqrt ε) - 1 / 4 := by ring
      _ = (8 * M ^ 2 * ε - 2) / 8 := by rw [hsqrt_sq]; ring
      _ < 0 := by linarith
  have hMsqrt : M * Real.sqrt ε < 1 / 2 := by nlinarith
  have hlt : (K : ℝ) * ε < (1 / 2 + ε) * Real.sqrt ε := by
    have hmul : (K : ℝ) * ε = ((K : ℝ) * Real.sqrt ε) * Real.sqrt ε := by
      rw [mul_assoc, hsqrt_sq]
    calc (K : ℝ) * ε = ((K : ℝ) * Real.sqrt ε) * Real.sqrt ε := hmul
      _ ≤ (M * Real.sqrt ε) * Real.sqrt ε := by gcongr; linarith
      _ < (1 / 2) * Real.sqrt ε := by gcongr
      _ < (1 / 2 + ε) * Real.sqrt ε := by gcongr; linarith
  exact hlt.not_ge hdist

/-- **Refutation of literal `PC₁` trajectory admissibility (`5-2-PMP.tex:8, 14`)**:
on `[0, 1]` with control set `U = [0, 1]`, `f(t, x, u) = u`, `S(x) = x`, and jointly continuous,
`x`-smooth Volterra kernel `φ(t, s, x, u) = √|t - 1/2| + (1 + x²) u`, the pair
`(x(t), u(t)) = (t √|t - 1/2|, 0)` is admissible, strip-regular (`IsLipRegularWith 1` and
`IsLipRegular`), and globally (hence strongly locally) optimal, yet `x ∉ PC₁([0, 1], ℝ)`. -/
theorem volterra_pc1_admissibility_counterexample :
    ∃ (P : VolterraControlProblem ℝ ℝ) (x u : ℝ → ℝ),
      P.t₀ = 0 ∧ P.t₁ = 1 ∧ P.U.Nonempty ∧ P.U = Icc 0 1 ∧
      P.IsAdmissible x u ∧ P.IsLipRegularWith x 1 ∧ P.IsLipRegular x ∧
      P.IsStrongLocalMin x u ∧ P.IsGlobalMin x u ∧
      ¬ TauCeti.IsPiecewiseC1On x 0 1 := by
  let P : VolterraControlProblem ℝ ℝ :=
    { t₀ := 0
      t₁ := 1
      x₀ := 0
      U := Icc 0 1
      f := fun _ _ u ↦ u
      φ := fun t _ x u ↦ Real.sqrt |t - 1 / 2| + (1 + x ^ 2) * u
      S := fun x ↦ x }
  let x : ℝ → ℝ := fun t ↦ t * Real.sqrt |t - 1 / 2|
  let u : ℝ → ℝ := fun _ ↦ 0
  have hx_cont : Continuous x :=
    continuous_id.mul (Real.continuous_sqrt.comp (continuous_id.sub continuous_const).abs)
  have hadm : P.IsAdmissible x u := by
    refine (P.isAdmissible_iff _ _).mpr ⟨zero_lt_one, hx_cont.continuousOn,
      isPiecewiseContinuousOn_of_continuousOn continuousOn_const,
      fun _ _ ↦ left_mem_Icc.mpr zero_le_one, fun t _ ↦ ?_⟩
    simp only [P, x, u, mul_zero, add_zero, zero_add, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero]
  have hreg1 : P.IsLipRegularWith x 1 := by
    refine (P.isLipRegularWith_iff _ _).mpr ⟨zero_lt_one, ?_, ?_, fun s _ y _ v ↦ ?_, ?_, ?_,
      contDiffAt_id⟩
    · dsimp only [P]; exact continuous_snd.snd.continuousOn
    · dsimp only [P]
      exact ((Real.continuous_sqrt.comp (continuous_fst.sub continuous_const).abs).add
        ((continuous_const.add (continuous_snd.snd.fst.pow 2)).mul
          continuous_snd.snd.snd)).continuousOn
    · refine ⟨differentiableAt_const v, fun t _ ↦ ?_⟩
      dsimp only [P]; fun_prop
    · have hfx : (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun z ↦ P.f q.1 z q.2.2) q.2.1) = 0 := by
        funext q; exact fderiv_const_apply q.2.2
      rw [hfx]; exact continuousOn_const
    · have hφx : (fun q : ℝ × ℝ × ℝ × ℝ ↦ fderiv ℝ (fun z ↦ P.φ q.1 q.2.1 z q.2.2.2) q.2.2.1) =
          fun q ↦ (2 * q.2.2.1 * q.2.2.2) • ContinuousLinearMap.id ℝ ℝ := by
        funext q
        have hd : HasDerivAt (fun z : ℝ ↦ Real.sqrt |q.1 - 1 / 2| + (1 + z ^ 2) * q.2.2.2)
            (2 * q.2.2.1 * q.2.2.2) q.2.2.1 := by
          simpa using
            ((((_root_.hasDerivAt_pow 2 q.2.2.1).const_add 1).mul_const q.2.2.2).const_add
              (Real.sqrt |q.1 - 1 / 2|))
        rw [show (fun z : ℝ ↦ P.φ q.1 q.2.1 z q.2.2.2) =
            fun z : ℝ ↦ Real.sqrt |q.1 - 1 / 2| + (1 + z ^ 2) * q.2.2.2 from rfl,
          hd.hasFDerivAt.fderiv]
        exact ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul, mul_comm]
      rw [hφx]; fun_prop
  have hglob : P.IsGlobalMin x u := by
    refine (P.isGlobalMin_iff _ _).mpr ⟨hadm, fun y v hy_adm ↦ ?_⟩
    obtain ⟨_, hy_cont, hv_pc, hv_mem, hy_eq⟩ := (P.isAdmissible_iff _ _).mp hy_adm
    have hx1 : x 1 =
        0 + ∫ s in (0 : ℝ)..1, (Real.sqrt |(1 : ℝ) - 1 / 2| + (1 + (x s) ^ 2) * 0) :=
      ((P.isAdmissible_iff _ _).mp hadm).2.2.2.2 1 (right_mem_Icc.mpr zero_le_one)
    have hy1 : y 1 =
        0 + ∫ s in (0 : ℝ)..1, (Real.sqrt |(1 : ℝ) - 1 / 2| + (1 + (y s) ^ 2) * v s) :=
      hy_eq 1 (right_mem_Icc.mpr zero_le_one)
    have hv_int : IntervalIntegrable v volume 0 1 := hv_pc.intervalIntegrable zero_le_one
    have hf_le :
        (∫ t in (0 : ℝ)..1, P.f t (x t) (u t)) ≤ ∫ t in (0 : ℝ)..1, P.f t (y t) (v t) :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hv_int
        fun t ht ↦ (hv_mem ht).1
    have hquad_pc : IsPiecewiseContinuousOn (fun s ↦ 1 + (y s) ^ 2) 0 1 :=
      isPiecewiseContinuousOn_of_continuousOn (continuousOn_const.add (hy_cont.pow 2))
    have hφ_int : IntervalIntegrable
        (fun s ↦ Real.sqrt |(1 : ℝ) - 1 / 2| + (1 + (y s) ^ 2) * v s) volume 0 1 :=
      (isPiecewiseContinuousOn_of_continuousOn continuousOn_const |>.add
        (hquad_pc.smul hv_pc)).intervalIntegrable zero_le_one
    have hφ_le : (∫ s in (0 : ℝ)..1, Real.sqrt |(1 : ℝ) - 1 / 2| + (1 + (x s) ^ 2) * 0) ≤
        ∫ s in (0 : ℝ)..1, Real.sqrt |(1 : ℝ) - 1 / 2| + (1 + (y s) ^ 2) * v s := by
      have hφx_int : IntervalIntegrable
          (fun s ↦ Real.sqrt |(1 : ℝ) - 1 / 2| + (1 + (x s) ^ 2) * 0) volume 0 1 := by
        simpa only [mul_zero, add_zero] using
          (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ Real.sqrt |1 - 1 / 2|)
            volume 0 1)
      refine intervalIntegral.integral_mono_on zero_le_one hφx_int hφ_int fun s hs ↦ ?_
      have h0 : 0 ≤ (1 + (y s) ^ 2) * v s := mul_nonneg (by positivity) (hv_mem hs).1
      linarith
    simp only [P.objective_apply]
    change (∫ t in (0 : ℝ)..1, P.f t (x t) (u t)) + x 1 ≤
      (∫ t in (0 : ℝ)..1, P.f t (y t) (v t)) + y 1
    linarith
  exact ⟨P, x, u, rfl, rfl, ⟨0, left_mem_Icc.mpr zero_le_one⟩, rfl, hadm, hreg1,
    (P.isLipRegular_iff _).mpr ⟨1, hreg1⟩, hglob.isStrongLocalMin, hglob,
    not_isPiecewiseC1On_mul_sqrt_abs⟩

/-- **Refutation of literal `PC₁`-restricted Volterra PMP (`5-2-PMP.tex:8, 14, 33-55, 71-92`)**:
even when `(x_*, u_*) ∈ PC₁([t₀, t₁], ℝ) × PC([t₀, t₁], U)` is globally (hence strongly locally)
optimal among `PC₁`-admissible processes under `𝒜^ℐ_Lip`, both literal `SatzPMPeinfachIGL2` and
`SatzPMPeinfachIGL` fail if admissibility is restricted to `PC₁([t₀, t₁], ℝ)`. On `[0, 1]` with
`x₀ = 0`, `U = [0, 1]`, `f(t, x, u) = (t - 1/2) u`, `φ(t, s, x, u) = √|t - 1/2| · u`, `S = 0`,
every `PC₁`-admissible `(x, u)` satisfies `∫_0^{1/2} u(s) ds = 0` and hence
`J(x_*, u_*) ≤ J(x, u)` for `(x_*, u_*) = (0, 0)`, yet no Stieltjes (`p ∈ PC₁([0, 1), ℝ)`) or
continuous (`p₀ ∈ PC₁([0, 1], ℝ)`) adjoint satisfies the adjoint equation, transversality, and
maximum condition a.e. on `[0, 1]`. -/
theorem volterra_pc1_pmp_counterexample :
    let P : VolterraControlProblem ℝ ℝ :=
      { t₀ := 0
        t₁ := 1
        x₀ := 0
        U := Icc 0 1
        f := fun t _ u ↦ (t - 1 / 2) * u
        φ := fun t _ _ u ↦ Real.sqrt |t - 1 / 2| * u
        S := fun _ ↦ 0 }
    let x_star : ℝ → ℝ := fun _ ↦ 0
    let u_star : ℝ → ℝ := fun _ ↦ 0
    P.t₀ < P.t₁ ∧ P.U.Nonempty ∧
    TauCeti.IsPiecewiseC1On x_star P.t₀ P.t₁ ∧
    P.IsAdmissible x_star u_star ∧
    P.IsLipRegularWith x_star 1 ∧ P.IsLipRegular x_star ∧
    (∀ x u : ℝ → ℝ, TauCeti.IsPiecewiseC1On x P.t₀ P.t₁ →
      P.IsAdmissible x u → P.objective x_star u_star ≤ P.objective x u) ∧
    (¬ ∃ p : ℝ → ℝ, IsPiecewiseC1HalfOpen p P.t₀ P.t₁ ∧
      (∀ t ∈ Ico P.t₀ P.t₁, pwDeriv p P.t₁ t =
        -gradient (fun y ↦ volterraPontryagin P t y (u_star t) p) (x_star t)) ∧
      Function.leftLim p P.t₁ = -gradient P.S (x_star P.t₁) ∧ p P.t₁ = 0 ∧
      (∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
        ∀ v ∈ P.U, volterraPontryagin P t (x_star t) v p ≤
          volterraPontryagin P t (x_star t) (u_star t) p)) ∧
    (¬ ∃ p₀ : ℝ → ℝ, TauCeti.IsPiecewiseC1On p₀ P.t₀ P.t₁ ∧
      (∀ t ∈ Icc P.t₀ P.t₁, pwDeriv p₀ P.t₁ t =
        -gradient (fun y ↦ volterraContinuousPontryagin P t y (u_star t) p₀) (x_star t)) ∧
      p₀ P.t₁ = -gradient P.S (x_star P.t₁) ∧
      (∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
        ∀ v ∈ P.U, volterraContinuousPontryagin P t (x_star t) v p₀ ≤
          volterraContinuousPontryagin P t (x_star t) (u_star t) p₀)) := by
  let P : VolterraControlProblem ℝ ℝ :=
    { t₀ := 0
      t₁ := 1
      x₀ := 0
      U := Icc 0 1
      f := fun t _ u ↦ (t - 1 / 2) * u
      φ := fun t _ _ u ↦ Real.sqrt |t - 1 / 2| * u
      S := fun _ ↦ 0 }
  let x_star : ℝ → ℝ := fun _ ↦ 0
  let u_star : ℝ → ℝ := fun _ ↦ 0
  have hx_pc1_star : TauCeti.IsPiecewiseC1On x_star P.t₀ P.t₁ :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const
  have hadm_star : P.IsAdmissible x_star u_star := by
    refine (P.isAdmissible_iff _ _).mpr ⟨zero_lt_one, continuousOn_const,
      isPiecewiseContinuousOn_of_continuousOn continuousOn_const,
      fun _ _ ↦ left_mem_Icc.mpr zero_le_one, fun t _ ↦ ?_⟩
    simp [P, x_star, u_star]
  have hreg1 : P.IsLipRegularWith x_star 1 := by
    refine (P.isLipRegularWith_iff _ _).mpr ⟨zero_lt_one, ?_, ?_, fun s _ y _ v ↦ ?_, ?_, ?_,
      contDiffAt_const⟩
    · dsimp only [P]; fun_prop
    · dsimp only [P]
      exact ((Real.continuous_sqrt.comp (continuous_fst.sub continuous_const).abs).mul
        continuous_snd.snd.snd).continuousOn
    · exact ⟨differentiableAt_const _, fun t _ ↦ differentiableAt_const _⟩
    · have hfx : (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun z ↦ P.f q.1 z q.2.2) q.2.1) = 0 := by
        funext q; exact fderiv_const_apply _
      rw [hfx]; exact continuousOn_const
    · have hφx : (fun q : ℝ × ℝ × ℝ × ℝ ↦ fderiv ℝ (fun z ↦ P.φ q.1 q.2.1 z q.2.2.2) q.2.2.1) =
          0 := by
        funext q; exact fderiv_const_apply _
      rw [hφx]; exact continuousOn_const
  have hpc1_opt : ∀ x u : ℝ → ℝ, TauCeti.IsPiecewiseC1On x P.t₀ P.t₁ →
      P.IsAdmissible x u → P.objective x_star u_star ≤ P.objective x u := by
    intro x u hx_pc1 hx_adm
    obtain ⟨_, _, hu_pc, hu_mem, hx_eq⟩ := (P.isAdmissible_iff _ _).mp hx_adm
    have hu_int01 : IntervalIntegrable u volume 0 1 := hu_pc.intervalIntegrable zero_le_one
    have hu_int0h : IntervalIntegrable u volume 0 (1 / 2) :=
      hu_int01.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num))
    have hu_inth1 : IntervalIntegrable u volume (1 / 2) 1 :=
      hu_int01.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num))
    let c : ℝ := ∫ s in (0 : ℝ)..(1 / 2), u s
    have hc_nn : 0 ≤ c := intervalIntegral.integral_nonneg (by norm_num) fun s hs ↦
      (hu_mem ⟨hs.1, hs.2.trans (by norm_num)⟩).1
    have hc_zero : c = 0 := by
      by_contra hne
      have hc_pos : 0 < c := hc_nn.lt_of_ne' hne
      obtain ⟨K, hK⟩ := hx_pc1.exists_lipschitzOnWith
      rw [uIcc_of_le zero_le_one] at hK
      let M : ℝ := (K : ℝ) + 1
      have hM_pos : 0 < M := by positivity
      let ε : ℝ := min (1 / 2 : ℝ) (c ^ 2 / (2 * M ^ 2))
      have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
      have hε_half : ε ≤ 1 / 2 := min_le_left _ _
      have hε_bd : ε ≤ c ^ 2 / (2 * M ^ 2) := min_le_right _ _
      have hxh : x (1 / 2) = 0 := by
        have h := hx_eq (1 / 2) ⟨by norm_num, by norm_num⟩
        simpa [P] using h
      have hx_eps : x (1 / 2 + ε) = Real.sqrt ε * ∫ s in (0 : ℝ)..(1 / 2 + ε), u s := by
        have h := hx_eq (1 / 2 + ε) ⟨by linarith, by linarith⟩
        rw [show (P.φ (1 / 2 + ε) : ℝ → ℝ → ℝ → ℝ) = fun _ _ u ↦ Real.sqrt ε * u from by
          ext s y v
          simp [P, abs_of_pos hε_pos]] at h
        simpa [P, intervalIntegral.integral_const_mul] using h
      have hu_int0e : IntervalIntegrable u volume 0 (1 / 2 + ε) := by
        refine hu_int01.mono_set ?_
        rw [uIcc_of_le (by linarith), uIcc_of_le zero_le_one]
        exact Icc_subset_Icc le_rfl (by linarith)
      have hu_inthe : IntervalIntegrable u volume (1 / 2) (1 / 2 + ε) := by
        refine hu_int01.mono_set ?_
        rw [uIcc_of_le (by linarith), uIcc_of_le zero_le_one]
        exact Icc_subset_Icc (by norm_num) (by linarith)
      have hsplit : (∫ s in (0 : ℝ)..(1 / 2 + ε), u s) =
          c + ∫ s in (1 / 2 : ℝ)..(1 / 2 + ε), u s :=
        (intervalIntegral.integral_add_adjacent_intervals hu_int0h hu_inthe).symm
      have htail_nn : 0 ≤ ∫ s in (1 / 2 : ℝ)..(1 / 2 + ε), u s :=
        intervalIntegral.integral_nonneg (by linarith) fun s hs ↦
          (hu_mem ⟨by linarith [hs.1], by linarith [hs.2]⟩).1
      have hc_le : c ≤ ∫ s in (0 : ℝ)..(1 / 2 + ε), u s := by linarith
      have hdist := LipschitzOnWith.le_add_mul hK
        (⟨by linarith, by linarith⟩ : (1 / 2 + ε : ℝ) ∈ Icc 0 1)
        (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Icc 0 1)
      rw [Real.dist_eq, hxh, zero_add, show (1 / 2 + ε : ℝ) - 1 / 2 = ε by ring,
        abs_of_pos hε_pos, hx_eps] at hdist
      have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
      have hsqrt_sq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε_pos.le
      have hM_lt : Real.sqrt ε * c < M * ε := by
        have h1 : Real.sqrt ε * c ≤ (K : ℝ) * ε :=
          (mul_le_mul_of_nonneg_left hc_le hsqrt_pos.le).trans hdist
        have h2 : (K : ℝ) * ε < M * ε := mul_lt_mul_of_pos_right (by dsimp [M]; linarith) hε_pos
        exact h1.trans_lt h2
      have hcm : c < M * Real.sqrt ε := by
        have hmul : M * ε = (M * Real.sqrt ε) * Real.sqrt ε := by rw [mul_assoc, hsqrt_sq]
        rw [hmul, mul_comm (Real.sqrt ε) c] at hM_lt
        exact lt_of_mul_lt_mul_right hM_lt hsqrt_pos.le
      have hsq_lt : c ^ 2 < M ^ 2 * ε := by
        have h := mul_self_lt_mul_self hc_nn hcm
        nlinarith [hsqrt_sq]
      have hbd2 : M ^ 2 * ε ≤ c ^ 2 / 2 := by
        calc M ^ 2 * ε ≤ M ^ 2 * (c ^ 2 / (2 * M ^ 2)) :=
              mul_le_mul_of_nonneg_left hε_bd (sq_nonneg M)
          _ = c ^ 2 / 2 := by field_simp [hM_pos.ne']
      linarith [sq_pos_of_pos hc_pos]
    have hobj_star : P.objective x_star u_star = 0 := by simp [P, x_star, u_star]
    have hlin_pc : IsPiecewiseContinuousOn (fun t : ℝ ↦ t - 1 / 2) 0 1 :=
      isPiecewiseContinuousOn_of_continuousOn (continuousOn_id.sub continuousOn_const)
    have hf_int01 : IntervalIntegrable (fun t : ℝ ↦ (t - 1 / 2) * u t) volume 0 1 :=
      (hlin_pc.smul hu_pc).intervalIntegrable zero_le_one
    have hf_int0h : IntervalIntegrable (fun t : ℝ ↦ (t - 1 / 2) * u t) volume 0 (1 / 2) :=
      hf_int01.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num))
    have hf_inth1 : IntervalIntegrable (fun t : ℝ ↦ (t - 1 / 2) * u t) volume (1 / 2) 1 :=
      hf_int01.mono_set (uIcc_subset_uIcc (by norm_num) (by norm_num))
    have hlow_0h : (0 : ℝ) ≤ ∫ t in (0 : ℝ)..(1 / 2), (t - 1 / 2) * u t := by
      have hneg_int : IntervalIntegrable (fun t : ℝ ↦ -(1 / 2 : ℝ) * u t) volume 0 (1 / 2) :=
        hu_int0h.const_mul (-(1 / 2))
      have hmono := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1 / 2) hneg_int
        hf_int0h fun t ht ↦ by
          have hu_nn : 0 ≤ u t := (hu_mem ⟨ht.1, ht.2.trans (by norm_num)⟩).1
          nlinarith [ht.1]
      rw [intervalIntegral.integral_const_mul] at hmono
      have hzero : -(1 / 2 : ℝ) * ∫ t in (0 : ℝ)..(1 / 2), u t = 0 := by
        change -(1 / 2 : ℝ) * c = 0; rw [hc_zero, mul_zero]
      linarith
    have hlow_h1 : (0 : ℝ) ≤ ∫ t in (1 / 2 : ℝ)..1, (t - 1 / 2) * u t :=
      intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦
        mul_nonneg (by linarith [ht.1]) (hu_mem ⟨by linarith [ht.1], ht.2⟩).1
    have hsplit_obj : (∫ t in (0 : ℝ)..1, (t - 1 / 2) * u t) =
        (∫ t in (0 : ℝ)..(1 / 2), (t - 1 / 2) * u t) +
        ∫ t in (1 / 2 : ℝ)..1, (t - 1 / 2) * u t :=
      (intervalIntegral.integral_add_adjacent_intervals hf_int0h hf_inth1).symm
    rw [hobj_star, VolterraControlProblem.objective_apply]
    change 0 ≤ (∫ t in (0 : ℝ)..1, (t - 1 / 2) * u t) + 0
    linarith
  have hmeas_pos : (0 : ENNReal) < (volume.restrict (Icc (0 : ℝ) 1)) (Ioo 0 (1 / 2)) := by
    rw [Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right (by norm_num))),
      Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  have hno_stieltjes : ¬ ∃ p : ℝ → ℝ, IsPiecewiseC1HalfOpen p P.t₀ P.t₁ ∧
      (∀ t ∈ Ico P.t₀ P.t₁, pwDeriv p P.t₁ t =
        -gradient (fun y ↦ volterraPontryagin P t y (u_star t) p) (x_star t)) ∧
      Function.leftLim p P.t₁ = -gradient P.S (x_star P.t₁) ∧ p P.t₁ = 0 ∧
      (∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
        ∀ v ∈ P.U, volterraPontryagin P t (x_star t) v p ≤
          volterraPontryagin P t (x_star t) (u_star t) p) := by
    rintro ⟨p, hp, hp_adj, hp_left, hp_end, hp_max⟩
    have hp_pw0 : ∀ t ∈ Ico (0 : ℝ) 1, pwDeriv p 1 t = 0 := fun t ht ↦ by
      have hconst : (fun y : ℝ ↦ volterraPontryagin P t y (u_star t) p) =
          fun _ ↦ volterraPontryagin P t 0 (u_star t) p := funext fun y ↦ by
        simp only [volterraPontryagin_apply, P]
      simpa [P, hconst] using hp_adj t ht
    have hp_left0 : Function.leftLim p 1 = 0 := by
      have hS0 : (P.S : ℝ → ℝ) = fun _ ↦ 0 := rfl
      simpa [P, hS0] using hp_left
    have hH_val : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∀ v : ℝ,
        volterraPontryagin P t (x_star t) v p = -(t - 1 / 2) * v := fun t ht v ↦ by
      have ht_Ico : t ∈ Ico P.t₀ P.t₁ := ⟨ht.1.le, ht.2.trans (by norm_num)⟩
      have hφ_cont : ContinuousOn (fun τ ↦ P.φ τ t (x_star t) v) (Icc P.t₀ P.t₁) := by
        dsimp only [P]; fun_prop
      rw [volterraPontryagin_eq_integral_pwDeriv zero_lt_one hp
          (Ico_subset_Icc_self ht_Ico) hφ_cont,
        ite_eq_left ht_Ico.2]
      have hint0 : ∫ τ in t..1, ⟪P.φ τ t (x_star t) v, pwDeriv p 1 τ⟫_ℝ = 0 := by
        have hae : (fun τ ↦ ⟪P.φ τ t (x_star t) v, pwDeriv p 1 τ⟫_ℝ) =ᵐ[volume.restrict (uIoc t 1)]
            fun _ ↦ 0 := by
          rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht_Ico.2.le]
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (1 : ℝ))] with τ hτ1 hτ
          have hτ_Ico : τ ∈ Ico (0 : ℝ) 1 := ⟨ht.1.le.trans hτ.1.le, hτ.2.lt_of_ne hτ1⟩
          rw [hp_pw0 τ hτ_Ico, inner_zero_right]
        rw [intervalIntegral.integral_congr_ae ((ae_restrict_iff' measurableSet_uIoc).mp hae),
          intervalIntegral.integral_zero]
      have hpend0 : p 1 = 0 := hp_end
      rw [hint0, hpend0, hp_left0, sub_zero, inner_zero_right, neg_zero, sub_zero]
      dsimp only [P]; ring
    have hsub : Ioo (0 : ℝ) (1 / 2) ⊆ {t | ¬ ∀ v ∈ P.U,
        volterraPontryagin P t (x_star t) v p ≤
          volterraPontryagin P t (x_star t) (u_star t) p} := fun t ht hfor ↦ by
      have h1 := hfor 1 (right_mem_Icc.mpr zero_le_one)
      rw [hH_val t ht 1, hH_val t ht (u_star t)] at h1
      simp only [u_star, mul_zero, mul_one] at h1
      linarith [ht.2]
    exact hmeas_pos.ne' (measure_mono_null hsub (ae_iff.mp hp_max))
  have hno_cont : ¬ ∃ p₀ : ℝ → ℝ, TauCeti.IsPiecewiseC1On p₀ P.t₀ P.t₁ ∧
      (∀ t ∈ Icc P.t₀ P.t₁, pwDeriv p₀ P.t₁ t =
        -gradient (fun y ↦ volterraContinuousPontryagin P t y (u_star t) p₀) (x_star t)) ∧
      p₀ P.t₁ = -gradient P.S (x_star P.t₁) ∧
      (∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
        ∀ v ∈ P.U, volterraContinuousPontryagin P t (x_star t) v p₀ ≤
          volterraContinuousPontryagin P t (x_star t) (u_star t) p₀) := by
    rintro ⟨p₀, _, hp₀_adj, hp₀_end, hp₀_max⟩
    have hp₀_pw0 : ∀ t ∈ Icc (0 : ℝ) 1, pwDeriv p₀ 1 t = 0 := fun t ht ↦ by
      have hconst : (fun y : ℝ ↦ volterraContinuousPontryagin P t y (u_star t) p₀) =
          fun _ ↦ volterraContinuousPontryagin P t 0 (u_star t) p₀ := funext fun y ↦ by
        simp only [volterraContinuousPontryagin_apply, P]
      simpa [P, hconst] using hp₀_adj t ht
    have hp₀_end0 : p₀ 1 = 0 := by
      have hS0 : (P.S : ℝ → ℝ) = fun _ ↦ 0 := rfl
      simpa [P, hS0] using hp₀_end
    have hH_val : ∀ t ∈ Ioo (0 : ℝ) (1 / 2), ∀ v : ℝ,
        volterraContinuousPontryagin P t (x_star t) v p₀ = -(t - 1 / 2) * v := fun t ht v ↦ by
      rw [volterraContinuousPontryagin_apply]
      have hint0 : ∫ τ in t..1, ⟪P.φ τ t (x_star t) v, pwDeriv p₀ 1 τ⟫_ℝ = 0 := by
        have hcongr : EqOn (fun τ ↦ ⟪P.φ τ t (x_star t) v, pwDeriv p₀ 1 τ⟫_ℝ) (fun _ ↦ 0)
            (uIcc t 1) := fun τ hτ ↦ by
          rw [uIcc_of_le (by linarith [ht.2])] at hτ
          dsimp only
          rw [hp₀_pw0 τ ⟨by linarith [ht.1, hτ.1], hτ.2⟩, inner_zero_right]
        rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
      rw [hint0, hp₀_end0, inner_zero_right, neg_zero, add_zero, zero_sub]
      dsimp only [P]; ring
    have hsub : Ioo (0 : ℝ) (1 / 2) ⊆ {t | ¬ ∀ v ∈ P.U,
        volterraContinuousPontryagin P t (x_star t) v p₀ ≤
          volterraContinuousPontryagin P t (x_star t) (u_star t) p₀} := fun t ht hfor ↦ by
      have h1 := hfor 1 (right_mem_Icc.mpr zero_le_one)
      rw [hH_val t ht 1, hH_val t ht (u_star t)] at h1
      simp only [u_star, mul_zero, mul_one] at h1
      linarith [ht.2]
    exact hmeas_pos.ne' (measure_mono_null hsub (ae_iff.mp hp₀_max))
  exact ⟨zero_lt_one, ⟨0, left_mem_Icc.mpr zero_le_one⟩, hx_pc1_star, hadm_star, hreg1,
    (P.isLipRegular_iff _).mpr ⟨1, hreg1⟩, hpc1_opt, hno_stieltjes, hno_cont⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `VolterraControlProblem`,
`IsStrongLocalMin`, `IsLipRegular`, `volterra_pontryagin_maximum_principle`,
and `volterra_pontryagin_maximum_principle_stieltjes` on `[0, 1]` with `U = [0, 1]`,
`f(t, x, u) = u + x`, `φ(t, s, x, u) = (t + s + 1) x u`, `S(x) = x²`, and `(x_*, u_*) = (1, 0)`. -/
theorem volterraControlPMP_nonvacuity :
    let P : VolterraControlProblem ℝ ℝ :=
      { t₀ := 0
        t₁ := 1
        x₀ := 1
        U := Icc 0 1
        f := fun _ x u ↦ u + x
        φ := fun t s x u ↦ (t + s + 1) * x * u
        S := fun x ↦ x ^ 2 }
    let x_star : ℝ → ℝ := fun _ ↦ 1
    let u_star : ℝ → ℝ := fun _ ↦ 0
    P.t₀ < P.t₁ ∧ P.U.Nonempty ∧
    P.IsAdmissible x_star u_star ∧
    P.IsLipRegularWith x_star (1 / 2) ∧
    P.IsLipRegular x_star ∧
    P.IsStrongLocalMin x_star u_star ∧
    (∃ p : ℝ → ℝ,
      IsPiecewiseC1HalfOpen p P.t₀ P.t₁ ∧
      (∀ t ∈ Ico P.t₀ P.t₁,
        pwDeriv p P.t₁ t =
          -gradient (fun y ↦ volterraPontryagin P t y (u_star t) p) (x_star t) ∧
        pwDeriv p P.t₁ t =
          (∫ᵛ τ in Ioc t P.t₁,
            ContinuousLinearMap.adjoint
              (fderiv ℝ (fun y ↦ P.φ τ t y (u_star t)) (x_star t))
              ∂[ContinuousLinearMap.id ℝ (ℝ →L[ℝ] ℝ);
                volterraStieltjesMeasure p P.t₀ P.t₁]) +
            gradient (fun y ↦ P.f t y (u_star t)) (x_star t)) ∧
      Function.leftLim p P.t₁ = -gradient P.S (x_star P.t₁) ∧
      p P.t₁ = 0 ∧
      (∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo P.t₀ P.t₁ ∧
        ∀ t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ),
          (∀ v ∈ P.U, volterraPontryagin P t (x_star t) v p ≤
            volterraPontryagin P t (x_star t) (u_star t) p) ∧
          volterraPontryagin P t (x_star t) (u_star t) p =
            volterraHamiltonian P t (x_star t) p) ∧
      (∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
        (∀ v ∈ P.U, volterraPontryagin P t (x_star t) v p ≤
          volterraPontryagin P t (x_star t) (u_star t) p) ∧
        volterraPontryagin P t (x_star t) (u_star t) p =
          volterraHamiltonian P t (x_star t) p)) ∧
    (∃ p₀ : ℝ → ℝ,
      TauCeti.IsPiecewiseC1On p₀ P.t₀ P.t₁ ∧
      (∀ t ∈ Icc P.t₀ P.t₁, pwDeriv p₀ P.t₁ t =
        -gradient (fun y ↦ volterraContinuousPontryagin P t y (u_star t) p₀) (x_star t)) ∧
      p₀ P.t₁ = -gradient P.S (x_star P.t₁) ∧
      (∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo P.t₀ P.t₁ ∧
        ∀ t ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ),
          (∀ v ∈ P.U, volterraContinuousPontryagin P t (x_star t) v p₀ ≤
            volterraContinuousPontryagin P t (x_star t) (u_star t) p₀) ∧
          volterraContinuousPontryagin P t (x_star t) (u_star t) p₀ =
            volterraContinuousHamiltonian P t (x_star t) p₀) ∧
      (∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
        (∀ v ∈ P.U, volterraContinuousPontryagin P t (x_star t) v p₀ ≤
          volterraContinuousPontryagin P t (x_star t) (u_star t) p₀) ∧
        volterraContinuousPontryagin P t (x_star t) (u_star t) p₀ =
          volterraContinuousHamiltonian P t (x_star t) p₀)) := by
  intro P x_star u_star
  have hadm : P.IsAdmissible x_star u_star := by
    refine (P.isAdmissible_iff _ _).mpr ⟨zero_lt_one, continuousOn_const,
      isPiecewiseContinuousOn_of_continuousOn continuousOn_const,
      fun _ _ ↦ left_mem_Icc.mpr zero_le_one, fun t _ ↦ ?_⟩
    simp [P, x_star, u_star]
  have hS_c1 : ContDiffAt ℝ 1 P.S (x_star P.t₁) :=
    (contDiff_id.pow 2).contDiffAt
  have hreg_half : P.IsLipRegularWith x_star (1 / 2) := by
    refine (P.isLipRegularWith_iff _ _).mpr ⟨by norm_num, ?_, ?_, fun s _ x _ u ↦ ?_, ?_, ?_,
      hS_c1⟩
    · dsimp only [P]; fun_prop
    · dsimp only [P]; fun_prop
    · exact ⟨by dsimp only [P]; fun_prop, fun t _ ↦ by dsimp only [P]; fun_prop⟩
    · have hfx : (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun y ↦ P.f q.1 y q.2.2) q.2.1) =
          fun _ ↦ ContinuousLinearMap.id ℝ ℝ := by
        funext q
        have hd : HasDerivAt (fun y : ℝ ↦ q.2.2 + y) 1 q.2.1 :=
          (hasDerivAt_id q.2.1).const_add q.2.2
        rw [show (fun y : ℝ ↦ P.f q.1 y q.2.2) = fun y : ℝ ↦ q.2.2 + y from rfl,
          hd.hasFDerivAt.fderiv]
        exact ContinuousLinearMap.ext fun v ↦ by simp
      rw [hfx]; exact continuousOn_const
    · have hφx : (fun q : ℝ × ℝ × ℝ × ℝ ↦ fderiv ℝ (fun y ↦ P.φ q.1 q.2.1 y q.2.2.2) q.2.2.1) =
          fun q ↦ ((q.1 + q.2.1 + 1) * q.2.2.2) • ContinuousLinearMap.id ℝ ℝ := by
        funext q
        have hd : HasDerivAt (fun y : ℝ ↦ (q.1 + q.2.1 + 1) * y * q.2.2.2)
            ((q.1 + q.2.1 + 1) * q.2.2.2) q.2.2.1 := by
          simpa [mul_assoc, mul_comm] using
            ((hasDerivAt_id q.2.2.1).const_mul (q.1 + q.2.1 + 1)).mul_const q.2.2.2
        rw [show (fun y : ℝ ↦ P.φ q.1 q.2.1 y q.2.2.2) =
            fun y : ℝ ↦ (q.1 + q.2.1 + 1) * y * q.2.2.2 from rfl, hd.hasFDerivAt.fderiv]
        exact ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul, mul_comm]
      rw [hφx]; fun_prop
  have hreg : P.IsLipRegular x_star := (P.isLipRegular_iff _).mpr ⟨1 / 2, hreg_half⟩
  have hmin : P.IsStrongLocalMin x_star u_star := by
    refine (P.isStrongLocalMin_iff _ _).mpr ⟨hadm, 1 / 2, by norm_num, fun x u hx_adm hnear ↦ ?_⟩
    obtain ⟨_, hx_cont, hu_pc, hu_mem, hx_eq⟩ := (P.isAdmissible_iff _ _).mp hx_adm
    have hx_ge : ∀ t ∈ Icc (0 : ℝ) 1, 1 ≤ x t := by
      intro t ht
      rw [hx_eq t ht]
      have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, (t + s + 1) * x s * u s := by
        refine intervalIntegral.integral_nonneg ht.1 fun s hs ↦ ?_
        have hs_cc : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans ht.2⟩
        have hxs : 1 / 2 < x s := by
          have hns := hnear s hs_cc
          rw [Real.norm_eq_abs, abs_sub_lt_iff] at hns
          linarith
        exact mul_nonneg (mul_nonneg (by linarith [ht.1, hs.1]) (by linarith)) (hu_mem hs_cc).1
      linarith
    have hf_int : IntervalIntegrable (fun t ↦ u t + x t) volume 0 1 :=
      (hu_pc.add (isPiecewiseContinuousOn_of_continuousOn hx_cont)).intervalIntegrable zero_le_one
    have hf_le : (∫ t in (0 : ℝ)..1, (0 + 1 : ℝ)) ≤ ∫ t in (0 : ℝ)..1, (u t + x t) :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hf_int
        fun t ht ↦ by linarith [hx_ge t ht, (hu_mem ht).1]
    have hx1_ge : 1 ≤ x 1 := hx_ge 1 (right_mem_Icc.mpr zero_le_one)
    have hS_le : (1 : ℝ) ^ 2 ≤ (x 1) ^ 2 := by nlinarith
    simp only [P.objective_apply]
    change (∫ t in (0 : ℝ)..1, (0 + 1 : ℝ)) + (1 : ℝ) ^ 2 ≤
      (∫ t in (0 : ℝ)..1, (u t + x t)) + (x 1) ^ 2
    linarith
  exact ⟨zero_lt_one, ⟨0, left_mem_Icc.mpr zero_le_one⟩, hadm, hreg_half, hreg, hmin,
    volterra_pontryagin_maximum_principle_stieltjes hmin hreg,
    volterra_pontryagin_maximum_principle hmin hreg⟩

end VolterraPMPValidation

end Papers.arxiv_2503_07134

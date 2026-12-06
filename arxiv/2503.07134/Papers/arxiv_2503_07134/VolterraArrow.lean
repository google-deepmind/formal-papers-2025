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
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Papers.arxiv_2503_07134.HalfLineSpaces
public import Papers.arxiv_2503_07134.PiecewiseSpaces
public import Papers.arxiv_2503_07134.VolterraControlDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_07134.StandardArrow
import Papers.arxiv_2503_07134.VolterraControlGradients
import Papers.arxiv_2503_07134.VolterraStieltjes

/-!
# Volterra Integral Optimal Control: Arrow Sufficient Optimality Conditions

This module formalizes Section 5.6 (`SatzHBPMPIG2` and `SatzHBPMPIG1`, `5-6-Arrow.tex:1-128`) of
Nico Tauchnitz's monograph *Optimal control problems with free right end point*
(`arXiv:2503.07134v1`) under standard Lean axioms.

## Main declarations

* `volterra_arrow_sufficient_stieltjes`: Stieltjes Arrow sufficient optimality condition
  (`SatzHBPMPIG2`) for `VolterraControlProblem` with half-open multiplier `p ∈ PC₁([t₀, t₁), E)`,
  jump transversality `p(t₁) = 0`, `p(t₁⁻) = -∇S(x_*(t₁))`, concave Stieltjes Hamiltonian
  `ℋ^ℐ`, and convex salvage `S`.
* `volterra_arrow_sufficient`: continuous-adjoint Arrow sufficient optimality condition
  (`SatzHBPMPIG1`) with `p₀ ∈ PC₁([t₀, t₁], E)`, derived from `volterra_arrow_sufficient_stieltjes`
  via step extension at `t₁` and `volterraPontryagin_eq_volterraContinuousPontryagin`.
* `volterra_arrow_sufficient_global`: global Arrow sufficiency on `E` when the problem data are
  globally regular on `[t₀, t₁] × E × X` and `ℋ₀^ℐ(t, ·, p₀)` and `S` are globally concave/convex.
* `isPiecewiseC1HalfOpen_jump_witness`: unconditional non-degenerate witness for
  `IsPiecewiseC1HalfOpen`, genuine terminal jump `g 1 ≠ Function.leftLim g 1`, `stieltjesIGL`,
  tagged Riemann–Stieltjes sum convergence, and
  `stieltjes_integral_fubini_triangle_of_continuousOn`.
* `volterraArrow_nonvacuity`: unconditional non-degenerate joint-hypothesis witness instantiating
  `IsAdmissible`, `IsLipRegularWith`, `IsLipRegular`, `IsPiecewiseC1HalfOpen`,
  `volterra_arrow_sufficient_stieltjes`, `volterra_arrow_sufficient`, and
  `volterra_arrow_sufficient_global`.

## Source correspondence

* `5-6-Arrow.tex` (`SatzHBPMPIG2` and proof, lines 14–25, 53–128):
  `volterra_arrow_sufficient_stieltjes`.
* `5-6-Arrow.tex` (`SatzHBPMPIG1`, lines 36–52): `volterra_arrow_sufficient`,
  `volterra_arrow_sufficient_global`, `volterraArrow_nonvacuity`.

## Formalization notes

* In `5-6-Arrow.tex:21,43`, the display argument `p(t)` in `ℋ^ℐ(t, x, p(t))` and
  `ℋ₀^ℐ(t, x, p(t))` is a minor notation slip for the multiplier trajectory `p(·)` defined in
  `5-6-Arrow.tex:11,32`.
* Because Lean's `sSup` on `ℝ` totalizes unbounded-above sets to `0`,
  `volterra_arrow_sufficient_stieltjes`, `volterra_arrow_sufficient`, and
  `volterra_arrow_sufficient_global` include explicit `BddAbove` hypotheses on the Pontryagin
  function over `P.U` so `volterraHamiltonian` and `volterraContinuousHamiltonian` agree with the
  finite real suprema assumed in `5-6-Arrow.tex`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2503_07134

section ArrowHelpers

private lemma exists_mem_Ico_of_sorted {a b : ℝ} {N : ℕ} {s : Fin (N + 2) → ℝ}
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

private lemma exists_norm_bound_phi_on_tube {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace X] {P : VolterraControlProblem E X}
    {x_star x : ℝ → E} {u : ℝ → X} {γ : ℝ} (ht01 : P.t₀ < P.t₁)
    (hreg : P.IsLipRegularWith x_star γ) (hx_c : ContinuousOn x (Icc P.t₀ P.t₁))
    (hx_tube : ∀ t ∈ Icc P.t₀ P.t₁, ‖x t - x_star t‖ < γ)
    (hu_pc : IsPiecewiseContinuousOn u P.t₀ P.t₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ ∈ Icc P.t₀ P.t₁, ∀ t ∈ Icc P.t₀ P.t₁, ‖P.φ τ t (x t) (u t)‖ ≤ C := by
  obtain ⟨_, _, hφ_cont, _, _, _, _⟩ := (P.isLipRegularWith_iff x_star γ).mp hreg
  obtain ⟨N, s, g, hs_mono, hs0, hslast, hg_cont, hg_eq, _⟩ :=
    hu_pc.exists_continuousExtension_pieces ht01
  have hs_sub : ∀ i : Fin (N + 1), Icc (s i.castSucc) (s i.succ) ⊆ Icc P.t₀ P.t₁ :=
    fun i _ hr ↦ ⟨hs0 ▸ (hs_mono.monotone (Fin.zero_le _) |>.trans hr.1),
      hr.2.trans (hslast ▸ hs_mono.monotone (Fin.le_last _))⟩
  have hpiece_bd : ∀ i : Fin (N + 1), ∃ B : ℝ, ∀ q ∈ Icc P.t₀ P.t₁ ×ˢ Icc (s i.castSucc) (s i.succ),
      ‖P.φ q.1 q.2 (x q.2) (g i q.2)‖ ≤ B := fun i ↦ by
    have hK : IsCompact (Icc P.t₀ P.t₁ ×ˢ Icc (s i.castSucc) (s i.succ)) :=
      isCompact_Icc.prod isCompact_Icc
    have hx_snd : ContinuousOn (fun q : ℝ × ℝ ↦ x q.2)
        (Icc P.t₀ P.t₁ ×ˢ Icc (s i.castSucc) (s i.succ)) :=
      hx_c.comp continuous_snd.continuousOn fun _ hq ↦ hs_sub i hq.2
    have hg_snd : ContinuousOn (fun q : ℝ × ℝ ↦ g i q.2)
        (Icc P.t₀ P.t₁ ×ˢ Icc (s i.castSucc) (s i.succ)) :=
      (hg_cont i).comp continuous_snd.continuousOn fun _ hq ↦ hq.2
    have hc : ContinuousOn (fun q : ℝ × ℝ ↦ P.φ q.1 q.2 (x q.2) (g i q.2))
        (Icc P.t₀ P.t₁ ×ˢ Icc (s i.castSucc) (s i.succ)) :=
      hφ_cont.comp (continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.prodMk
        (hx_snd.prodMk hg_snd)))
        fun q hq ↦ ⟨hq.1, hs_sub i hq.2, hx_tube q.2 (hs_sub i hq.2)⟩
    obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hc).isBounded.exists_norm_le
    exact ⟨B, fun q hq ↦ hB _ (mem_image_of_mem _ hq)⟩
  choose B hB using hpiece_bd
  have hc_end : ContinuousOn (fun τ : ℝ ↦ P.φ τ P.t₁ (x P.t₁) (u P.t₁)) (Icc P.t₀ P.t₁) :=
    hφ_cont.comp
      (continuous_id.continuousOn.prodMk
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (P.t₁, x P.t₁, u P.t₁)) _))
      fun τ hτ ↦ ⟨hτ, right_mem_Icc.mpr ht01.le, hx_tube P.t₁ (right_mem_Icc.mpr ht01.le)⟩
  obtain ⟨B_end, hB_end⟩ := (isCompact_Icc.image_of_continuousOn hc_end).isBounded.exists_norm_le
  refine ⟨max 0 (max B_end (Finset.univ.sup' Finset.univ_nonempty B)), le_max_left _ _, ?_⟩
  intro τ hτ t ht
  rcases ht.2.eq_or_lt with rfl | hlt
  · exact (hB_end _ (mem_image_of_mem _ hτ)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · obtain ⟨i, hi⟩ := exists_mem_Ico_of_sorted hs0 hslast ⟨ht.1, hlt⟩
    rw [← hg_eq i hi]
    exact (hB i (τ, t) ⟨hτ, Ico_subset_Icc_self hi⟩).trans
      (((Finset.le_sup' B (Finset.mem_univ i)).trans (le_max_right _ _)).trans (le_max_right _ _))

private lemma phi_slice_pc_of_tube {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] {P : VolterraControlProblem E X} {x_star x : ℝ → E} {u : ℝ → X} {γ τ : ℝ}
    (ht01 : P.t₀ < P.t₁) (hreg : P.IsLipRegularWith x_star γ)
    (hx_c : ContinuousOn x (Icc P.t₀ P.t₁))
    (hx_tube : ∀ t ∈ Icc P.t₀ P.t₁, ‖x t - x_star t‖ < γ)
    (hu_pc : IsPiecewiseContinuousOn u P.t₀ P.t₁) (hτ : τ ∈ Icc P.t₀ P.t₁) :
    IsPiecewiseContinuousOn (fun t ↦ P.φ τ t (x t) (u t)) P.t₀ P.t₁ := by
  obtain ⟨_, _, hφ_cont, _, _, _, _⟩ := (P.isLipRegularWith_iff x_star γ).mp hreg
  have hG : ContinuousOn (fun q : ℝ × E × X ↦ P.φ τ q.1 q.2.1 q.2.2)
      {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} :=
    hφ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun q hq ↦ ⟨hτ, hq.1, hq.2⟩
  exact isPiecewiseContinuousOn_comp_strip ht01.le hG hx_c hx_tube hu_pc


private lemma intervalIntegrable_stieltjes_triangle_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {p : ℝ → E} {ψ : ℝ → ℝ → E}
    {a b C : ℝ} (hab : a < b) (hp : IsPiecewiseC1HalfOpen p a b)
    (hψ_pc : ∀ τ ∈ Ioc a b, IsPiecewiseContinuousOn (ψ τ) a b)
    (hψ_cont : ∀ᵐ t ∂(volume.restrict (Ioc a b)), ContinuousOn (fun τ ↦ ψ τ t) (Icc a b))
    (hψ_bdd : ∀ τ ∈ Ioc a b, ∀ t ∈ Ioc a b, ‖ψ τ t‖ ≤ C)
    (hψ_b_pc : IsPiecewiseContinuousOn (ψ b) a b) (hC : 0 ≤ C) :
    IntervalIntegrable
      (fun t ↦ ∫ᵛ τ in Ioc t b, ψ τ t ∂[innerSL ℝ;
        (hp.boundedVariationOn hab.le).vectorMeasureIcc hab.le])
      volume a b := by
  obtain ⟨p₀, hp₀, heq_p⟩ := id hp
  let μ_vol : Measure ℝ := volume.restrict (Ioc a b)
  have : IsFiniteMeasure μ_vol :=
    isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have hslice : ∀ τ ∈ Ioc a b, AEStronglyMeasurable (ψ τ) μ_vol := fun τ hτ ↦
    (hψ_pc τ hτ).aestronglyMeasurable.mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hψ_meas : AEStronglyMeasurable (Function.uncurry ψ) (μ_vol.prod μ_vol) :=
    aestronglyMeasurable_prod_of_caratheodory hab hslice hψ_cont
  have hpw_pc := isPiecewiseContinuousOn_pwDeriv hp₀ hab.le
  obtain ⟨L₀, hL₀⟩ := hpw_pc.bddAbove_norm
  let L : ℝ := max L₀ 0
  have hL : 0 ≤ L := le_max_right _ _
  have hpw_bdd : ∀ τ ∈ Ioc a b, ‖pwDeriv p₀ b τ‖ ≤ L := fun τ hτ ↦
    (hL₀ ⟨τ, Ioc_subset_Icc_self hτ, rfl⟩).trans (le_max_left _ _)
  have hpw_int : Integrable (pwDeriv p₀ b) μ_vol :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp (hpw_pc.intervalIntegrable hab.le)
  let Φ : ℝ → ℝ → ℝ := fun τ t ↦ ⟪ψ τ t, pwDeriv p₀ b τ⟫_ℝ
  have hΦ_meas : AEStronglyMeasurable (Function.uncurry Φ) (μ_vol.prod μ_vol) :=
    (innerSL ℝ).aestronglyMeasurable_comp₂ hψ_meas hpw_int.aestronglyMeasurable.comp_fst
  let K : ℝ → ℝ → ℝ := fun τ t ↦ if t ≤ τ then Φ τ t else 0
  have htri_meas : MeasurableSet {q : ℝ × ℝ | q.2 ≤ q.1} :=
    (isClosed_le continuous_snd continuous_fst).measurableSet
  have hprod_mem : ∀ᵐ q : ℝ × ℝ ∂(μ_vol.prod μ_vol), q.1 ∈ Ioc a b ∧ q.2 ∈ Ioc a b := by
    dsimp [μ_vol]; rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hK_int : Integrable (Function.uncurry K) (μ_vol.prod μ_vol) := by
    have hK_eq : Function.uncurry K = Set.indicator {q : ℝ × ℝ | q.2 ≤ q.1} (Function.uncurry Φ) :=
      by ext ⟨τ, t⟩; simp [K, Set.indicator]
    rw [hK_eq]
    refine Integrable.of_bound (hΦ_meas.indicator htri_meas) (‖innerSL ℝ (E := E)‖ * C * L) ?_
    filter_upwards [hprod_mem] with q hq
    simp only [Set.indicator, mem_ofPred_eq]
    split_ifs
    · calc ‖Φ q.1 q.2‖ ≤ ‖innerSL ℝ (E := E)‖ * ‖ψ q.1 q.2‖ * ‖pwDeriv p₀ b q.1‖ :=
            (innerSL ℝ).le_opNorm₂ _ _
        _ ≤ ‖innerSL ℝ (E := E)‖ * C * L := by
            gcongr; exacts [hψ_bdd q.1 hq.1 q.2 hq.2, hpw_bdd q.1 hq.1]
    · rw [norm_zero]; positivity
  have hK_right : Integrable (fun t ↦ ∫ τ in Ioc a b, K τ t) μ_vol := hK_int.integral_prod_right
  have hjump_int : Integrable (fun t ↦ ⟪ψ b t, p b - Function.leftLim p b⟫_ℝ) μ_vol :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
      (((hψ_b_pc.prodMk
          (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)).comp_continuous
        continuous_inner).intervalIntegrable hab.le)
  have h_ae : (fun t ↦ (∫ τ in Ioc a b, K τ t) + ⟪ψ b t, p b - Function.leftLim p b⟫_ℝ) =ᵐ[μ_vol]
      fun t ↦ ∫ᵛ τ in Ioc t b, ψ τ t ∂[innerSL ℝ;
        (hp.boundedVariationOn hab.le).vectorMeasureIcc hab.le] := by
    have ht_lt : ∀ᵐ t ∂μ_vol, t < b := by
      dsimp only [μ_vol]; rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht using ht.2
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ht_lt, hψ_cont] with t ht htb ht_cont
    have hset1 : Ioc a b ∩ Ici t = Icc t b := by
      ext τ
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨ht.1.trans_le h1, h2⟩, h1⟩⟩
    have hint_k : ∫ τ in Ioc a b, K τ t = ∫ τ in t..b, ⟪ψ τ t, pwDeriv p b τ⟫_ℝ := by
      have hK_ind : (fun τ ↦ K τ t) = Set.indicator (Ici t) (fun τ ↦ Φ τ t) := by
        ext τ; simp [K, Set.indicator]
      rw [hK_ind, setIntegral_indicator measurableSet_Ici, hset1,
        ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le htb.le]
      refine intervalIntegral.integral_congr_ae ?_
      have hae_pw := IsPiecewiseC1HalfOpen.pwDeriv_ae_eq heq_p
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae_pw
      filter_upwards [hae_pw] with τ hτ hmem
      rw [uIoc_of_le htb.le] at hmem
      rw [hτ ⟨ht.1.le.trans_lt hmem.1, hmem.2⟩]
    rw [hint_k, ← stieltjes_inner_Ioc_eq (isPiecewiseContinuousOn_of_continuousOn ht_cont) hp hab
      ⟨ht.1.le, htb⟩]
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
    ((hK_right.add hjump_int).congr h_ae)

end ArrowHelpers

/-! ### Arrow Sufficient Optimality Conditions (`SatzHBPMPIG2`, `SatzHBPMPIG1`) -/

section VolterraArrowConditions

/-- **Stieltjes Arrow sufficient optimality condition (`SatzHBPMPIG2`)**: if `(x_*, u_*)` is
admissible and `IsLipRegularWith` of radius `γ > 0`, `p ∈ PC₁([t₀, t₁), E)` satisfies the
Stieltjes adjoint differential equation, jump transversality `p(t₁⁻) = -∇S(x_*(t₁))` and
`p(t₁) = 0`, and Pontryagin maximum condition a.e. on `[t₀, t₁)`, `u ↦ H^ℐ(t, x, u, p)` is bounded
above on `U` and `x ↦ ℋ^ℐ(t, x, p)` is concave on `ball (x_*(t)) γ` for every `t ∈ [t₀, t₁)`, and
`S` is convex on `ball (x_*(t₁)) γ`, then `(x_*, u_*)` minimizes `P.objective` among all admissible
`(x, u)` in the `γ`-tube around `x_*` and is therefore a strong local minimum. -/
theorem volterra_arrow_sufficient_stieltjes {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : VolterraControlProblem E X} {x_star p : ℝ → E} {u_star : ℝ → X} {γ : ℝ}
    (hadm : P.IsAdmissible x_star u_star) (hreg : P.IsLipRegularWith x_star γ)
    (hp : IsPiecewiseC1HalfOpen p P.t₀ P.t₁)
    (hbdd : ∀ t ∈ Ico P.t₀ P.t₁, ∀ x ∈ Metric.ball (x_star t) γ,
      BddAbove ((fun u ↦ volterraPontryagin P t x u p) '' P.U))
    (hadj : ∀ᵐ t ∂(volume.restrict (Ico P.t₀ P.t₁)),
      pwDeriv p P.t₁ t =
        -gradient (fun z ↦ volterraPontryagin P t z (u_star t) p) (x_star t))
    (hleft : Function.leftLim p P.t₁ = -gradient P.S (x_star P.t₁)) (hpend : p P.t₁ = 0)
    (hmax : ∀ᵐ t ∂(volume.restrict (Ico P.t₀ P.t₁)),
      ∀ v ∈ P.U, volterraPontryagin P t (x_star t) v p ≤
        volterraPontryagin P t (x_star t) (u_star t) p)
    (hconc : ∀ t ∈ Ico P.t₀ P.t₁,
      ConcaveOn ℝ (Metric.ball (x_star t) γ) (fun x ↦ volterraHamiltonian P t x p))
    (hconvS : ConvexOn ℝ (Metric.ball (x_star P.t₁) γ) P.S) :
    (∀ x u, P.IsAdmissible x u → (∀ t ∈ Icc P.t₀ P.t₁, ‖x t - x_star t‖ < γ) →
      P.objective x_star u_star ≤ P.objective x u) ∧
    P.IsStrongLocalMin x_star u_star := by
  have hadm' := (P.isAdmissible_iff _ _).mp hadm
  have hreg' := (P.isLipRegularWith_iff _ _).mp hreg
  have ht01 : P.t₀ < P.t₁ := hadm'.1
  have hγ : 0 < γ := hreg'.1
  have htube_opt (x : ℝ → E) (u : ℝ → X) (hadm_x : P.IsAdmissible x u)
      (hx_tube : ∀ t ∈ Icc P.t₀ P.t₁, ‖x t - x_star t‖ < γ) :
      P.objective x_star u_star ≤ P.objective x u := by
    have hadm_x' := (P.isAdmissible_iff _ _).mp hadm_x
    have hx_c : ContinuousOn x (Icc P.t₀ P.t₁) := hadm_x'.2.1
    have hxs_c : ContinuousOn x_star (Icc P.t₀ P.t₁) := hadm'.2.1
    have hu_pc : IsPiecewiseContinuousOn u P.t₀ P.t₁ := hadm_x'.2.2.1
    have hus_pc : IsPiecewiseContinuousOn u_star P.t₀ P.t₁ := hadm'.2.2.1
    have hfx_pc : IsPiecewiseContinuousOn (fun t ↦ P.f t (x t) (u t)) P.t₀ P.t₁ :=
      isPiecewiseContinuousOn_comp_strip ht01.le hreg'.2.1 hx_c hx_tube hu_pc
    have hfxs_pc : IsPiecewiseContinuousOn (fun t ↦ P.f t (x_star t) (u_star t)) P.t₀ P.t₁ :=
      isPiecewiseContinuousOn_comp_strip ht01.le hreg'.2.1 hxs_c (fun _ _ ↦ by simpa using hγ)
        hus_pc
    let ψ : ℝ → ℝ → E := fun τ t ↦ P.φ τ t (x t) (u t)
    let ψs : ℝ → ℝ → E := fun τ t ↦ P.φ τ t (x_star t) (u_star t)
    have hψ_pc : ∀ τ ∈ Ioc P.t₀ P.t₁, IsPiecewiseContinuousOn (ψ τ) P.t₀ P.t₁ := fun τ hτ ↦
      phi_slice_pc_of_tube ht01 hreg hx_c hx_tube hu_pc (Ioc_subset_Icc_self hτ)
    have hψs_pc : ∀ τ ∈ Ioc P.t₀ P.t₁, IsPiecewiseContinuousOn (ψs τ) P.t₀ P.t₁ := fun τ hτ ↦
      phi_slice_pc_of_tube ht01 hreg hxs_c (fun _ _ ↦ by simpa using hγ) hus_pc
        (Ioc_subset_Icc_self hτ)
    have hψ_cont : ∀ᵐ t ∂(volume.restrict (Ioc P.t₀ P.t₁)),
        ContinuousOn (fun τ ↦ ψ τ t) (Icc P.t₀ P.t₁) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hreg'.2.2.1.comp
        (continuous_id.continuousOn.prodMk
          (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (t, x t, u t)) _))
        fun τ hτ ↦ ⟨hτ, Ioc_subset_Icc_self ht, hx_tube t (Ioc_subset_Icc_self ht)⟩
    have hψs_cont : ∀ᵐ t ∂(volume.restrict (Ioc P.t₀ P.t₁)),
        ContinuousOn (fun τ ↦ ψs τ t) (Icc P.t₀ P.t₁) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact hreg'.2.2.1.comp
        (continuous_id.continuousOn.prodMk
          (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (t, x_star t, u_star t)) _))
        fun τ hτ ↦ ⟨hτ, Ioc_subset_Icc_self ht, by simpa using hγ⟩
    obtain ⟨C, hC0, hC⟩ := exists_norm_bound_phi_on_tube ht01 hreg hx_c hx_tube hu_pc
    obtain ⟨Cs, hCs0, hCs⟩ :=
      exists_norm_bound_phi_on_tube ht01 hreg hxs_c (fun _ _ ↦ by simpa using hγ) hus_pc
    let μ_p := (hp.boundedVariationOn ht01.le).vectorMeasureIcc ht01.le
    have hμ_eq : volterraStieltjesMeasure p P.t₀ P.t₁ = μ_p :=
      volterraStieltjesMeasure_eq_of_isPiecewiseC1HalfOpen hp ht01.le
    let Ix : ℝ → ℝ := fun t ↦ ∫ᵛ τ in Ioc t P.t₁, ψ τ t ∂[innerSL ℝ; μ_p]
    let Is : ℝ → ℝ := fun t ↦ ∫ᵛ τ in Ioc t P.t₁, ψs τ t ∂[innerSL ℝ; μ_p]
    have hIx_int : IntervalIntegrable Ix volume P.t₀ P.t₁ :=
      intervalIntegrable_stieltjes_triangle_inner ht01 hp hψ_pc hψ_cont
        (fun τ hτ t ht ↦ hC τ (Ioc_subset_Icc_self hτ) t (Ioc_subset_Icc_self ht))
        (hψ_pc P.t₁ (right_mem_Ioc.mpr ht01)) hC0
    have hIs_int : IntervalIntegrable Is volume P.t₀ P.t₁ :=
      intervalIntegrable_stieltjes_triangle_inner ht01 hp hψs_pc hψs_cont
        (fun τ hτ t ht ↦ hCs τ (Ioc_subset_Icc_self hτ) t (Ioc_subset_Icc_self ht))
        (hψs_pc P.t₁ (right_mem_Ioc.mpr ht01)) hCs0
    have hlhs_int : IntervalIntegrable (fun t ↦ ⟪x t - x_star t, pwDeriv p P.t₁ t⟫_ℝ)
        volume P.t₀ P.t₁ :=
      (isPiecewiseContinuousOn_of_continuousOn (hx_c.sub hxs_c)).intervalIntegrable_bilin_pwDeriv
        (innerSL ℝ) hp ht01 (left_mem_Icc.mpr ht01.le) (right_mem_Icc.mpr ht01.le)
    have hrhs_int : IntervalIntegrable
        (fun t ↦ (P.f t (x t) (u t) - P.f t (x_star t) (u_star t)) + (Ix t - Is t))
        volume P.t₀ P.t₁ :=
      ((hfx_pc.sub hfxs_pc).intervalIntegrable ht01.le).add (hIx_int.sub hIs_int)
    have hae_ineq : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
        ⟪x t - x_star t, pwDeriv p P.t₁ t⟫_ℝ ≤
          (P.f t (x t) (u t) - P.f t (x_star t) (u_star t)) + (Ix t - Is t) := by
      rw [← Measure.restrict_congr_set Ico_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ico, hadj, hmax] with t ht_co hadj_t hmax_t
      have ht_cc : t ∈ Icc P.t₀ P.t₁ := Ico_subset_Icc_self ht_co
      have hxt_ball : x t ∈ Metric.ball (x_star t) γ := by
        rw [Metric.mem_ball, dist_eq_norm]; exact hx_tube t ht_cc
      have hH_eq : volterraPontryagin P t (x_star t) (u_star t) p =
          volterraHamiltonian P t (x_star t) p := by
        rw [volterraHamiltonian_apply]
        exact (csSup_eq_of_forall_le_of_forall_lt_exists_gt
          ⟨_, mem_image_of_mem _ (hadm'.2.2.2.1 ht_cc)⟩
          (by rintro _ ⟨v, hv, rfl⟩; exact hmax_t v hv)
          (fun w hw ↦ ⟨_, mem_image_of_mem _ (hadm'.2.2.2.1 ht_cc), hw⟩)).symm
      have hgrad_H : HasGradientAt (fun z ↦ volterraPontryagin P t z (u_star t) p)
          (gradient (fun z ↦ volterraPontryagin P t z (u_star t) p) (x_star t)) (x_star t) := by
        have hg := hasGradientAt_volterraPontryagin (x₀ := x_star t) (u := u_star t) ht01 hreg hp
          ht_co (by simpa using hγ)
        rwa [hg.gradient]
      have harrow := arrow_subgradient_of_concaveOn Metric.isOpen_ball
        (Metric.mem_ball_self hγ) (hconc t ht_co) hgrad_H
        (fun z hz ↦ by
          rw [volterraHamiltonian_apply]
          exact le_csSup (hbdd t ht_co z hz) (mem_image_of_mem _ (hadm'.2.2.2.1 ht_cc)))
        hH_eq
      have hle_xt : volterraPontryagin P t (x t) (u t) p ≤ volterraHamiltonian P t (x t) p := by
        rw [volterraHamiltonian_apply]
        exact le_csSup (hbdd t ht_co (x t) hxt_ball) (mem_image_of_mem _ (hadm_x'.2.2.2.1 ht_cc))
      have hineq1 : ⟪pwDeriv p P.t₁ t, x t - x_star t⟫_ℝ ≤
          volterraPontryagin P t (x_star t) (u_star t) p -
            volterraPontryagin P t (x t) (u t) p := by
        rw [hadj_t, inner_neg_left]
        linarith [harrow (x t) hxt_ball, hH_eq, hle_xt]
      rw [real_inner_comm] at hineq1
      simp only [volterraPontryagin_apply, hμ_eq] at hineq1
      change ⟪x t - x_star t, pwDeriv p P.t₁ t⟫_ℝ ≤
        (-Is t - P.f t (x_star t) (u_star t)) - (-Ix t - P.f t (x t) (u t)) at hineq1
      linarith
    have hint_le := intervalIntegral.integral_mono_ae_restrict ht01.le hlhs_int hrhs_int hae_ineq
    rw [intervalIntegral.integral_add ((hfx_pc.sub hfxs_pc).intervalIntegrable ht01.le)
        (hIx_int.sub hIs_int),
      intervalIntegral.integral_sub (hfx_pc.intervalIntegrable ht01.le)
        (hfxs_pc.intervalIntegrable ht01.le),
      intervalIntegral.integral_sub hIx_int hIs_int] at hint_le
    have hfub_x : (∫ t in P.t₀..P.t₁, Ix t) =
        ∫ᵛ τ in Ioc P.t₀ P.t₁, (∫ s in P.t₀..τ, ψ τ s) ∂[innerSL ℝ; μ_p] :=
      stieltjes_inner_fubini_triangle_of_isPiecewiseContinuousOn ht01 hp hψ_pc hψ_cont
        ⟨C, fun τ hτ t ht ↦ hC τ (Ioc_subset_Icc_self hτ) t (Ioc_subset_Icc_self ht)⟩
    have hfub_xs : (∫ t in P.t₀..P.t₁, Is t) =
        ∫ᵛ τ in Ioc P.t₀ P.t₁, (∫ s in P.t₀..τ, ψs τ s) ∂[innerSL ℝ; μ_p] :=
      stieltjes_inner_fubini_triangle_of_isPiecewiseContinuousOn ht01 hp hψs_pc hψs_cont
        ⟨Cs, fun τ hτ t ht ↦ hCs τ (Ioc_subset_Icc_self hτ) t (Ioc_subset_Icc_self ht)⟩
    let Fx : ℝ → E := fun τ ↦ ∫ s in P.t₀..τ, ψ τ s
    let Fxs : ℝ → E := fun τ ↦ ∫ s in P.t₀..τ, ψs τ s
    have hFx_pc : IsPiecewiseContinuousOn Fx P.t₀ P.t₁ :=
      (isPiecewiseContinuousOn_of_continuousOn hx_c).sub
        (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) |>.congr fun τ hτ ↦ by
        dsimp only [Fx, ψ]; rw [hadm_x'.2.2.2.2 τ hτ]; abel
    have hFxs_pc : IsPiecewiseContinuousOn Fxs P.t₀ P.t₁ :=
      (isPiecewiseContinuousOn_of_continuousOn hxs_c).sub
        (isPiecewiseContinuousOn_of_continuousOn continuousOn_const) |>.congr fun τ hτ ↦ by
        dsimp only [Fxs, ψs]; rw [hadm'.2.2.2.2 τ hτ]; abel
    have hI_diff : (∫ t in P.t₀..P.t₁, Ix t) - (∫ t in P.t₀..P.t₁, Is t) =
        ∫ᵛ τ in Ioc P.t₀ P.t₁, (x τ - x_star τ) ∂[innerSL ℝ; μ_p] := by
      rw [hfub_x, hfub_xs, ← stieltjes_integral_Ioc_sub hp ht01 hFx_pc hFxs_pc]
      refine stieltjes_integral_Ioc_congr hp ht01.le fun τ hτ ↦ ?_
      have hτ_cc : τ ∈ Icc P.t₀ P.t₁ := Ioc_subset_Icc_self hτ
      dsimp only [Fx, Fxs, ψ, ψs]
      have h1 : x τ - P.x₀ = ∫ s in P.t₀..τ, P.φ τ s (x s) (u s) := by
        rw [hadm_x'.2.2.2.2 τ hτ_cc]; abel
      have h2 : x_star τ - P.x₀ = ∫ s in P.t₀..τ, P.φ τ s (x_star s) (u_star s) := by
        rw [hadm'.2.2.2.2 τ hτ_cc]; abel
      rw [← h1, ← h2]
      abel
    have hI_eval : ∫ᵛ τ in Ioc P.t₀ P.t₁, (x τ - x_star τ) ∂[innerSL ℝ; μ_p] =
        (∫ τ in P.t₀..P.t₁, ⟪x τ - x_star τ, pwDeriv p P.t₁ τ⟫_ℝ) +
          ⟪x P.t₁ - x_star P.t₁, gradient P.S (x_star P.t₁)⟫_ℝ := by
      have hsub_c : ContinuousOn (fun τ ↦ x τ - x_star τ) (Icc P.t₀ P.t₁) := hx_c.sub hxs_c
      rw [stieltjes_inner_Ioc_eq (isPiecewiseContinuousOn_of_continuousOn hsub_c) hp
        ht01 (left_mem_Ico.mpr ht01), hpend, hleft, zero_sub, neg_neg]
    rw [hI_diff, hI_eval] at hint_le
    have hS_sub := convexOn_subgradient_of_hasGradientAt Metric.isOpen_ball
      (Metric.mem_ball_self hγ) hconvS
      (hreg'.2.2.2.2.2.2.differentiableAt one_ne_zero).hasGradientAt (x P.t₁)
      (by rw [Metric.mem_ball, dist_eq_norm]; exact hx_tube P.t₁ (right_mem_Icc.mpr ht01.le))
    rw [real_inner_comm] at hS_sub
    simp only [VolterraControlProblem.objective_apply]
    linarith
  exact ⟨htube_opt, (P.isStrongLocalMin_iff _ _).mpr ⟨hadm, γ, hγ, htube_opt⟩⟩

/-- **Continuous-adjoint Arrow sufficient optimality condition (`SatzHBPMPIG1`)**: if `(x_*, u_*)`
is admissible and `IsLipRegularWith` of radius `γ > 0`, `p₀ ∈ PC₁([t₀, t₁], E)` satisfies the
continuous Volterra adjoint equation, terminal transversality `p₀(t₁) = -∇S(x_*(t₁))`, and
Pontryagin maximum condition for `H₀^ℐ` a.e. on `[t₀, t₁]`, `u ↦ H₀^ℐ(t, x, u, p₀)` is bounded
above on `U` and `x ↦ ℋ₀^ℐ(t, x, p₀)` is concave on `ball (x_*(t)) γ` for every `t ∈ [t₀, t₁]`,
and `S` is convex on `ball (x_*(t₁)) γ`, then `(x_*, u_*)` minimizes `P.objective` among all
admissible `(x, u)` in the `γ`-tube around `x_*` and is therefore a strong local minimum. -/
theorem volterra_arrow_sufficient {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : VolterraControlProblem E X} {x_star p₀ : ℝ → E} {u_star : ℝ → X} {γ : ℝ}
    (hadm : P.IsAdmissible x_star u_star) (hreg : P.IsLipRegularWith x_star γ)
    (hp₀ : TauCeti.IsPiecewiseC1On p₀ P.t₀ P.t₁)
    (hbdd : ∀ t ∈ Icc P.t₀ P.t₁, ∀ x ∈ Metric.ball (x_star t) γ,
      BddAbove ((fun u ↦ volterraContinuousPontryagin P t x u p₀) '' P.U))
    (hadj : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
      pwDeriv p₀ P.t₁ t =
        -gradient (fun z ↦ volterraContinuousPontryagin P t z (u_star t) p₀) (x_star t))
    (htrans : p₀ P.t₁ = -gradient P.S (x_star P.t₁))
    (hmax : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
      ∀ v ∈ P.U, volterraContinuousPontryagin P t (x_star t) v p₀ ≤
        volterraContinuousPontryagin P t (x_star t) (u_star t) p₀)
    (hconc : ∀ t ∈ Icc P.t₀ P.t₁,
      ConcaveOn ℝ (Metric.ball (x_star t) γ) (fun x ↦ volterraContinuousHamiltonian P t x p₀))
    (hconvS : ConvexOn ℝ (Metric.ball (x_star P.t₁) γ) P.S) :
    (∀ x u, P.IsAdmissible x u → (∀ t ∈ Icc P.t₀ P.t₁, ‖x t - x_star t‖ < γ) →
      P.objective x_star u_star ≤ P.objective x u) ∧
    P.IsStrongLocalMin x_star u_star := by
  have hadm' := (P.isAdmissible_iff _ _).mp hadm
  have hreg' := (P.isLipRegularWith_iff _ _).mp hreg
  have ht01 : P.t₀ < P.t₁ := hadm'.1
  have hγ : 0 < γ := hreg'.1
  let p : ℝ → E := fun t ↦ if t < P.t₁ then p₀ t else 0
  have heq_p : EqOn p p₀ (Ico P.t₀ P.t₁) := fun t ht ↦ ite_eq_left ht.2
  have hp : IsPiecewiseC1HalfOpen p P.t₀ P.t₁ := ⟨p₀, hp₀, heq_p⟩
  have hpend : p P.t₁ = 0 := ite_eq_right (lt_irrefl P.t₁)
  have hleft : Function.leftLim p P.t₁ = -gradient P.S (x_star P.t₁) := by
    rw [IsPiecewiseC1HalfOpen.leftLim_eq_of_witness ht01 hp₀ heq_p, htrans]
  have hH_eq : ∀ t ∈ Ico P.t₀ P.t₁, ∀ x ∈ Metric.ball (x_star t) γ, ∀ u : X,
      volterraPontryagin P t x u p = volterraContinuousPontryagin P t x u p₀ := by
    intro t ht x hx u
    have hx' : ‖x - x_star t‖ < γ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    exact volterraPontryagin_eq_volterraContinuousPontryagin ht01 hp₀ heq_p hpend ht
      (hreg'.2.2.1.comp
        (continuous_id.continuousOn.prodMk
          (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (t, x, u)) _))
        fun τ hτ ↦ ⟨hτ, Ico_subset_Icc_self ht, hx'⟩)
  have hbdd' : ∀ t ∈ Ico P.t₀ P.t₁, ∀ x ∈ Metric.ball (x_star t) γ,
      BddAbove ((fun u ↦ volterraPontryagin P t x u p) '' P.U) := by
    intro t ht x hx
    have hfun : (fun u ↦ volterraPontryagin P t x u p) =
        fun u ↦ volterraContinuousPontryagin P t x u p₀ := funext fun u ↦ hH_eq t ht x hx u
    rw [hfun]
    exact hbdd t (Ico_subset_Icc_self ht) x hx
  have hadj' : ∀ᵐ t ∂(volume.restrict (Ico P.t₀ P.t₁)),
      pwDeriv p P.t₁ t =
        -gradient (fun z ↦ volterraPontryagin P t z (u_star t) p) (x_star t) := by
    rw [ae_restrict_iff' measurableSet_Ico]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hadj] with t hadj_cc ht
    have hadj_t := hadj_cc (Ico_subset_Icc_self ht)
    have hpw_eq : pwDeriv p P.t₁ t = pwDeriv p₀ P.t₁ t :=
      IsPiecewiseC1HalfOpen.pwDeriv_eqOn_Ico heq_p ht
    have hev : (fun z ↦ volterraPontryagin P t z (u_star t) p) =ᶠ[𝓝 (x_star t)]
        fun z ↦ volterraContinuousPontryagin P t z (u_star t) p₀ := by
      filter_upwards [Metric.ball_mem_nhds (x_star t) hγ] with z hz
      exact hH_eq t ht z hz (u_star t)
    have hgrad_eq : gradient (fun z ↦ volterraPontryagin P t z (u_star t) p) (x_star t) =
        gradient (fun z ↦ volterraContinuousPontryagin P t z (u_star t) p₀) (x_star t) := by
      simp only [gradient, hev.fderiv_eq]
    rw [hpw_eq, hgrad_eq, hadj_t]
  have hmax' : ∀ᵐ t ∂(volume.restrict (Ico P.t₀ P.t₁)),
      ∀ v ∈ P.U, volterraPontryagin P t (x_star t) v p ≤
        volterraPontryagin P t (x_star t) (u_star t) p := by
    rw [ae_restrict_iff' measurableSet_Ico]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hmax] with t hmax_cc ht v hv
    have hmax_t := hmax_cc (Ico_subset_Icc_self ht)
    rw [hH_eq t ht (x_star t) (Metric.mem_ball_self hγ) v,
      hH_eq t ht (x_star t) (Metric.mem_ball_self hγ) (u_star t)]
    exact hmax_t v hv
  have hconc' : ∀ t ∈ Ico P.t₀ P.t₁,
      ConcaveOn ℝ (Metric.ball (x_star t) γ) (fun x ↦ volterraHamiltonian P t x p) := by
    intro t ht
    refine (hconc t (Ico_subset_Icc_self ht)).congr fun x hx ↦ ?_
    simp only [volterraContinuousHamiltonian_apply, volterraHamiltonian_apply]
    have hfun : (fun u ↦ volterraContinuousPontryagin P t x u p₀) =
        fun u ↦ volterraPontryagin P t x u p := funext fun u ↦ (hH_eq t ht x hx u).symm
    rw [hfun]
  exact volterra_arrow_sufficient_stieltjes hadm hreg hp hbdd' hadj' hleft hpend hmax' hconc' hconvS

/-- **Global continuous-adjoint Arrow sufficient optimality theorem**: when `f`, `φ`, `f_x`, and
`φ_x` are continuous across the entire state space `E` for `t, s ∈ [t₀, t₁]`, `S` is `C¹` at
`x_*(t₁)` and convex on `E`, `u ↦ H₀^ℐ(t, x, u, p₀)` is bounded above on `U` and
`x ↦ ℋ₀^ℐ(t, x, p₀)` is concave on `E` for every `t ∈ [t₀, t₁]`, the continuous-adjoint Pontryagin
conditions are sufficient for global optimality (`P.IsGlobalMin x_* u_*`). -/
theorem volterra_arrow_sufficient_global {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace X]
    {P : VolterraControlProblem E X} {x_star p₀ : ℝ → E} {u_star : ℝ → X}
    (hadm : P.IsAdmissible x_star u_star)
    (hf : ContinuousOn (fun q : ℝ × E × X ↦ P.f q.1 q.2.1 q.2.2) {q | q.1 ∈ Icc P.t₀ P.t₁})
    (hφ : ContinuousOn (fun q : ℝ × ℝ × E × X ↦ P.φ q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ q.2.1 ∈ Icc P.t₀ P.t₁})
    (hdiff : ∀ s ∈ Icc P.t₀ P.t₁, ∀ x : E, ∀ u : X,
      DifferentiableAt ℝ (fun y ↦ P.f s y u) x ∧
      ∀ t ∈ Icc P.t₀ P.t₁, DifferentiableAt ℝ (fun y ↦ P.φ t s y u) x)
    (hfx : ContinuousOn (fun q : ℝ × E × X ↦ fderiv ℝ (fun y ↦ P.f q.1 y q.2.2) q.2.1)
      {q | q.1 ∈ Icc P.t₀ P.t₁})
    (hφx : ContinuousOn (fun q : ℝ × ℝ × E × X ↦ fderiv ℝ (fun y ↦ P.φ q.1 q.2.1 y q.2.2.2) q.2.2.1)
      {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ q.2.1 ∈ Icc P.t₀ P.t₁})
    (hS_c1 : ContDiffAt ℝ 1 P.S (x_star P.t₁))
    (hp₀ : TauCeti.IsPiecewiseC1On p₀ P.t₀ P.t₁)
    (hbdd : ∀ t ∈ Icc P.t₀ P.t₁, ∀ x : E,
      BddAbove ((fun u ↦ volterraContinuousPontryagin P t x u p₀) '' P.U))
    (hadj : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
      pwDeriv p₀ P.t₁ t =
        -gradient (fun z ↦ volterraContinuousPontryagin P t z (u_star t) p₀) (x_star t))
    (htrans : p₀ P.t₁ = -gradient P.S (x_star P.t₁))
    (hmax : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
      ∀ v ∈ P.U, volterraContinuousPontryagin P t (x_star t) v p₀ ≤
        volterraContinuousPontryagin P t (x_star t) (u_star t) p₀)
    (hconc : ∀ t ∈ Icc P.t₀ P.t₁,
      ConcaveOn ℝ Set.univ (fun x ↦ volterraContinuousHamiltonian P t x p₀))
    (hconvS : ConvexOn ℝ Set.univ P.S) :
    P.IsGlobalMin x_star u_star := by
  rw [P.isGlobalMin_iff]
  refine ⟨hadm, fun x u hadm_x ↦ ?_⟩
  have hadm' := (P.isAdmissible_iff _ _).mp hadm
  have hadm_x' := (P.isAdmissible_iff _ _).mp hadm_x
  have hnorm_c : ContinuousOn (fun t ↦ ‖x t - x_star t‖) (Icc P.t₀ P.t₁) :=
    (hadm_x'.2.1.sub hadm'.2.1).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hnorm_c
  let R : ℝ := max M 0 + 1
  have hR : 0 < R := by positivity
  have htube : ∀ t ∈ Icc P.t₀ P.t₁, ‖x t - x_star t‖ < R := fun t ht_m ↦
    (hM (mem_image_of_mem _ ht_m)).trans_lt (by dsimp [R]; linarith [le_max_left M 0])
  have hreg_R : P.IsLipRegularWith x_star R := (P.isLipRegularWith_iff _ _).mpr
    ⟨hR, hf.mono fun _ hq ↦ hq.1, hφ.mono fun _ hq ↦ ⟨hq.1, hq.2.1⟩,
      fun s hs y _ u' ↦ hdiff s hs y u',
      hfx.mono fun _ hq ↦ hq.1, hφx.mono fun _ hq ↦ ⟨hq.1, hq.2.1⟩, hS_c1⟩
  exact (volterra_arrow_sufficient hadm hreg_R hp₀ (fun t ht' y _ ↦ hbdd t ht' y) hadj htrans
    hmax (fun t ht' ↦ (hconc t ht').subset (subset_univ _) (convex_ball _ _))
    (hconvS.subset (subset_univ _) (convex_ball _ _))).1 x u hadm_x htube

end VolterraArrowConditions

section VolterraArrowValidation

/-- Unconditional non-degenerate witness for `IsPiecewiseC1HalfOpen` on `[0, 1)` with a genuine
terminal jump `g 1 = 2 ≠ 1 = Function.leftLim g 1`, explicit `stieltjesIGL` evaluation, tagged
Riemann–Stieltjes sum convergence, and `stieltjes_integral_fubini_triangle_of_continuousOn` for the
bilinear kernel `ψ τ t = τ + t` and `ContinuousLinearMap.mul ℝ ℝ`. -/
theorem isPiecewiseC1HalfOpen_jump_witness :
    let g : ℝ → ℝ := fun t ↦ if t < 1 then t else 2
    ∃ hg : IsPiecewiseC1HalfOpen g 0 1,
      Function.leftLim g 1 = 1 ∧ g 1 = 2 ∧ g 1 ≠ Function.leftLim g 1 ∧
      (∫ᵛ t in Ioc 0 1, (t + 1) ∂[ContinuousLinearMap.mul ℝ ℝ;
        (hg.boundedVariationOn zero_le_one).vectorMeasureIcc zero_le_one]) = 7 / 2 ∧
      Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range (k + 1),
        (((i : ℝ) / ((k : ℝ) + 1)) + 1) *
          (g (((i + 1 : ℕ) : ℝ) / ((k : ℝ) + 1)) - g ((i : ℝ) / ((k : ℝ) + 1))))
        atTop (𝓝 (7 / 2)) ∧
      (∫ t in (0 : ℝ)..1, ∫ᵛ τ in Ioc t 1, (τ + t) ∂[ContinuousLinearMap.mul ℝ ℝ;
        (hg.boundedVariationOn zero_le_one).vectorMeasureIcc zero_le_one]) =
      (∫ᵛ τ in Ioc 0 1, (∫ s in (0 : ℝ)..τ, (τ + s)) ∂[ContinuousLinearMap.mul ℝ ℝ;
        (hg.boundedVariationOn zero_le_one).vectorMeasureIcc zero_le_one]) ∧
      (∫ᵛ τ in Ioc 0 1, (∫ s in (0 : ℝ)..τ, (τ + s)) ∂[ContinuousLinearMap.mul ℝ ℝ;
        (hg.boundedVariationOn zero_le_one).vectorMeasureIcc zero_le_one]) = 2 := by
  intro g
  let g₀ : ℝ → ℝ := fun t ↦ t
  have hg₀ : TauCeti.IsPiecewiseC1On g₀ 0 1 :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn contDiff_id.contDiffOn
  have heq : EqOn g g₀ (Ico 0 1) := fun _ ht ↦ ite_eq_left ht.2
  have hg : IsPiecewiseC1HalfOpen g 0 1 := ⟨g₀, hg₀, heq⟩
  refine ⟨hg, ?_⟩
  have hleft : Function.leftLim g 1 = 1 :=
    IsPiecewiseC1HalfOpen.leftLim_eq_of_witness zero_lt_one hg₀ heq
  have hg1 : g 1 = 2 := ite_eq_right (lt_irrefl 1)
  have hne : g 1 ≠ Function.leftLim g 1 := by rw [hg1, hleft]; norm_num
  have hpw : ∀ t ∈ Ioo (0 : ℝ) 1, pwDeriv g 1 t = 1 := fun t ht ↦ by
    rw [IsPiecewiseC1HalfOpen.pwDeriv_eqOn_Ico heq (Ioo_subset_Ico_self ht),
      pwDeriv_of_lt ht.2]
    exact (hasDerivAt_id t).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t)
  have hae_ne : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by simp [ae_iff, measure_singleton]
  have hf_pc : IsPiecewiseContinuousOn (fun t : ℝ ↦ t + 1) 0 1 :=
    isPiecewiseContinuousOn_of_continuousOn (continuous_id.add continuous_const).continuousOn
  have higl :
      (∫ᵛ t in Ioc 0 1, (t + 1) ∂[ContinuousLinearMap.mul ℝ ℝ;
        (hg.boundedVariationOn zero_le_one).vectorMeasureIcc zero_le_one]) = 7 / 2 := by
    rw [stieltjesIGL hf_pc hg zero_lt_one]
    have hint_eq : (∫ t in (0 : ℝ)..1, (t + 1) * pwDeriv g 1 t) = ∫ t in (0 : ℝ)..1, (t + 1) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_ne] with t ht hmem
      rw [uIoc_of_le zero_le_one] at hmem
      rw [hpw t ⟨hmem.1, hmem.2.lt_of_ne ht⟩, mul_one]
    have hder : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 + s) (↑2 * t ^ (2 - 1) / 2 + 1) t :=
      fun t ↦ ((hasDerivAt_pow 2 t).div_const 2).add (hasDerivAt_id t)
    have hint_val : (∫ t in (0 : ℝ)..1, (t + 1)) = 3 / 2 := by
      rw [show (fun t : ℝ ↦ t + 1) = fun t : ℝ ↦ ↑2 * t ^ (2 - 1) / 2 + 1 from
        funext fun t ↦ by ring]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hder t)
        ((by fun_prop : Continuous fun t : ℝ ↦ ↑2 * t ^ (2 - 1) / 2 + 1).intervalIntegrable 0 1)]
      norm_num
    rw [hint_eq, hint_val, hg1, hleft]
    norm_num
  have hsum :
      Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.range (k + 1),
        (((i : ℝ) / ((k : ℝ) + 1)) + 1) *
          (g (((i + 1 : ℕ) : ℝ) / ((k : ℝ) + 1)) - g ((i : ℝ) / ((k : ℝ) + 1))))
        atTop (𝓝 (7 / 2)) := by
    let n : ℕ → ℕ := fun k ↦ k + 1
    let τ : ℕ → ℕ → ℝ := fun k i ↦ (i : ℝ) / ((k : ℝ) + 1)
    let ξ : ℕ → ℕ → ℝ := fun k i ↦ (i : ℝ) / ((k : ℝ) + 1)
    let δ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hτ : ∀ k, Monotone (τ k) := fun k i j hij ↦
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (by positivity)
    have h₀ : ∀ k, τ k 0 = 0 := fun k ↦ by simp [τ]
    have hn : ∀ k, τ k (n k) = 1 := fun k ↦ by
      dsimp only [τ, n]
      push_cast
      exact div_self (by positivity)
    have hξ : ∀ k i, i < n k → ξ k i ∈ Icc (τ k i) (τ k (i + 1)) := fun k i _ ↦
      ⟨le_rfl, div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) (by positivity)⟩
    have hmesh : ∀ k i, i < n k → τ k (i + 1) - τ k i ≤ δ k := fun k i _ ↦ by
      dsimp only [τ, δ]
      push_cast
      rw [← sub_div, add_sub_cancel_left]
    have hδ : Tendsto δ atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      refine ⟨K, fun k hk ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      exact (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hk 1)).trans_lt hK
    have htend := hg.tendsto_sum_tagged_sub_mul_of_isPiecewiseContinuousOn hf_pc zero_lt_one
      hτ h₀ hn hξ hmesh hδ
    have hlim_eq :
        (∫ t in (0 : ℝ)..1, (t + 1) * pwDeriv g 1 t) + (1 + 1) * (g 1 - Function.leftLim g 1) =
          7 / 2 := by
      rw [← stieltjesIGL hf_pc hg zero_lt_one, higl]
    rw [hlim_eq] at htend
    exact htend
  have hfub :
      (∫ t in (0 : ℝ)..1, ∫ᵛ τ in Ioc t 1, (τ + t) ∂[ContinuousLinearMap.mul ℝ ℝ;
        (hg.boundedVariationOn zero_le_one).vectorMeasureIcc zero_le_one]) =
      (∫ᵛ τ in Ioc 0 1, (∫ s in (0 : ℝ)..τ, (τ + s)) ∂[ContinuousLinearMap.mul ℝ ℝ;
        (hg.boundedVariationOn zero_le_one).vectorMeasureIcc zero_le_one]) :=
    stieltjes_integral_fubini_triangle_of_continuousOn zero_lt_one hg (ContinuousLinearMap.mul ℝ ℝ)
      (continuous_fst.add continuous_snd).continuousOn
  have hrhs_val :
      (∫ᵛ τ in Ioc 0 1, (∫ s in (0 : ℝ)..τ, (τ + s)) ∂[ContinuousLinearMap.mul ℝ ℝ;
        (hg.boundedVariationOn zero_le_one).vectorMeasureIcc zero_le_one]) = 2 := by
    have hinner : (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..τ, (τ + s)) = fun τ : ℝ ↦ (3 / 2) * τ ^ 2 := by
      funext τ
      have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ τ * r + r ^ 2 / 2)
          (τ * 1 + ↑2 * s ^ (2 - 1) / 2) s := fun s ↦
        ((hasDerivAt_id s).const_mul τ).add ((hasDerivAt_pow 2 s).div_const 2)
      rw [show (fun s : ℝ ↦ τ + s) = fun s : ℝ ↦ τ * 1 + ↑2 * s ^ (2 - 1) / 2 from
        funext fun s ↦ by ring]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        ((by fun_prop : Continuous fun s : ℝ ↦ τ * 1 + ↑2 * s ^ (2 - 1) / 2).intervalIntegrable
          0 τ)]
      ring
    rw [hinner]
    have hq_pc : IsPiecewiseContinuousOn (fun τ : ℝ ↦ (3 / 2) * τ ^ 2) 0 1 :=
      isPiecewiseContinuousOn_of_continuousOn (continuous_const.mul (continuous_pow 2)).continuousOn
    rw [stieltjesIGL hq_pc hg zero_lt_one]
    have hint_eq :
        (∫ τ in (0 : ℝ)..1, ((3 / 2) * τ ^ 2) * pwDeriv g 1 τ) =
          ∫ τ in (0 : ℝ)..1, (3 / 2) * τ ^ 2 := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_ne] with τ hτ hmem
      rw [uIoc_of_le zero_le_one] at hmem
      rw [hpw τ ⟨hmem.1, hmem.2.lt_of_ne hτ⟩, mul_one]
    have hd3 : ∀ τ : ℝ, HasDerivAt (fun r : ℝ ↦ r ^ 3 / 2) (↑3 * τ ^ (3 - 1) / 2) τ := fun τ ↦
      (hasDerivAt_pow 3 τ).div_const 2
    have hint_val : (∫ τ in (0 : ℝ)..1, (3 / 2) * τ ^ 2) = 1 / 2 := by
      rw [show (fun τ : ℝ ↦ (3 / 2 : ℝ) * τ ^ 2) = fun τ : ℝ ↦ ↑3 * τ ^ (3 - 1) / 2 from
        funext fun τ ↦ by ring]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd3 τ)
        ((by fun_prop : Continuous fun τ : ℝ ↦ ↑3 * τ ^ (3 - 1) / 2).intervalIntegrable 0 1)]
      norm_num
    rw [hint_eq, hint_val, hg1, hleft]
    norm_num
  exact ⟨hleft, hg1, hne, higl, hsum, hfub, hrhs_val⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `VolterraControlProblem`,
`IsAdmissible`, `IsLipRegularWith`, `IsLipRegular`, `IsPiecewiseC1HalfOpen`,
`volterra_arrow_sufficient_stieltjes`, `volterra_arrow_sufficient`, and
`volterra_arrow_sufficient_global` on a non-autonomous Volterra problem on `[0, 1]` with
`U = [0, 1]`, `f(t, x, u) = x² + ((3 t² - 2 t - 5) / 2) x + u`,
`φ(t, s, x, u) = (t + s + 1) x + (t + s + 1) u`, and `S(x) = x² + x`. -/
theorem volterraArrow_nonvacuity :
    let P : VolterraControlProblem ℝ ℝ :=
      { t₀ := 0
        t₁ := 1
        x₀ := 0
        U := Icc 0 1
        f := fun t x u ↦ x ^ 2 + ((3 * t ^ 2 - 2 * t - 5) / 2) * x + u
        φ := fun t s x u ↦ (t + s + 1) * x + (t + s + 1) * u
        S := fun x ↦ x ^ 2 + x }
    let x_star : ℝ → ℝ := fun _ ↦ 0
    let u_star : ℝ → ℝ := fun _ ↦ 0
    let p₀ : ℝ → ℝ := fun t ↦ t - 2
    let p : ℝ → ℝ := fun t ↦ if t < 1 then p₀ t else 0
    P.t₀ < P.t₁ ∧ P.U.Nonempty ∧
    P.IsAdmissible x_star u_star ∧
    P.IsLipRegularWith x_star 1 ∧
    P.IsLipRegular x_star ∧
    TauCeti.IsPiecewiseC1On p₀ P.t₀ P.t₁ ∧
    IsPiecewiseC1HalfOpen p P.t₀ P.t₁ ∧
    p P.t₁ = 0 ∧ Function.leftLim p P.t₁ = -1 ∧ p P.t₁ ≠ Function.leftLim p P.t₁ ∧
    (∀ t ∈ Ico P.t₀ P.t₁, ∀ x ∈ Metric.ball (x_star t) 1,
      BddAbove ((fun u ↦ volterraPontryagin P t x u p) '' P.U)) ∧
    (∀ᵐ t ∂(volume.restrict (Ico P.t₀ P.t₁)),
      pwDeriv p P.t₁ t =
        -gradient (fun z ↦ volterraPontryagin P t z (u_star t) p) (x_star t)) ∧
    Function.leftLim p P.t₁ = -gradient P.S (x_star P.t₁) ∧
    (∀ᵐ t ∂(volume.restrict (Ico P.t₀ P.t₁)),
      ∀ v ∈ P.U, volterraPontryagin P t (x_star t) v p ≤
        volterraPontryagin P t (x_star t) (u_star t) p) ∧
    (∀ t ∈ Ico P.t₀ P.t₁,
      ConcaveOn ℝ (Metric.ball (x_star t) 1) (fun x ↦ volterraHamiltonian P t x p)) ∧
    (∀ t ∈ Icc P.t₀ P.t₁, ∀ x : ℝ,
      BddAbove ((fun u ↦ volterraContinuousPontryagin P t x u p₀) '' P.U)) ∧
    (∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
      pwDeriv p₀ P.t₁ t =
        -gradient (fun z ↦ volterraContinuousPontryagin P t z (u_star t) p₀) (x_star t)) ∧
    p₀ P.t₁ = -gradient P.S (x_star P.t₁) ∧
    (∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
      ∀ v ∈ P.U, volterraContinuousPontryagin P t (x_star t) v p₀ ≤
        volterraContinuousPontryagin P t (x_star t) (u_star t) p₀) ∧
    (∀ t ∈ Icc P.t₀ P.t₁,
      ConcaveOn ℝ Set.univ (fun x ↦ volterraContinuousHamiltonian P t x p₀)) ∧
    ConvexOn ℝ Set.univ P.S ∧
    P.IsStrongLocalMin x_star u_star ∧
    P.IsStrongLocalMin x_star u_star ∧
    P.IsGlobalMin x_star u_star := by
  intro P x_star u_star p₀ p
  have hadm : P.IsAdmissible x_star u_star := by
    refine (P.isAdmissible_iff _ _).mpr ⟨zero_lt_one, continuousOn_const,
      isPiecewiseContinuousOn_of_continuousOn continuousOn_const,
      fun _ _ ↦ left_mem_Icc.mpr zero_le_one, fun t _ ↦ ?_⟩
    simp [P, x_star, u_star]
  have hf_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ P.f q.1 q.2.1 q.2.2)
      {q | q.1 ∈ Icc P.t₀ P.t₁} := by
    dsimp only [P]; fun_prop
  have hφ_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ × ℝ ↦ P.φ q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ q.2.1 ∈ Icc P.t₀ P.t₁} := by
    dsimp only [P]; fun_prop
  have hdiff : ∀ s ∈ Icc P.t₀ P.t₁, ∀ x : ℝ, ∀ u : ℝ,
      DifferentiableAt ℝ (fun y ↦ P.f s y u) x ∧
      ∀ t ∈ Icc P.t₀ P.t₁, DifferentiableAt ℝ (fun y ↦ P.φ t s y u) x := fun s _ x u ↦
    ⟨by dsimp only [P]; fun_prop, fun t _ ↦ by dsimp only [P]; fun_prop⟩
  have h_toSpan : ∀ c : ℝ,
      ContinuousLinearMap.toSpanSingleton ℝ c = c • ContinuousLinearMap.id ℝ ℝ := fun c ↦ by
    ext
    simp [mul_comm]
  have hfx_cont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun y ↦ P.f q.1 y q.2.2) q.2.1)
      {q | q.1 ∈ Icc P.t₀ P.t₁} := by
    have hfx : (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun y ↦ P.f q.1 y q.2.2) q.2.1) =
        fun q ↦ (↑2 * q.2.1 ^ (2 - 1) + (3 * q.1 ^ 2 - 2 * q.1 - 5) / 2 * 1) •
          ContinuousLinearMap.id ℝ ℝ := by
      funext q
      have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 + ((3 * q.1 ^ 2 - 2 * q.1 - 5) / 2) * y + q.2.2)
          (↑2 * q.2.1 ^ (2 - 1) + (3 * q.1 ^ 2 - 2 * q.1 - 5) / 2 * 1) q.2.1 :=
        ((hasDerivAt_pow 2 q.2.1).add
          ((hasDerivAt_id q.2.1).const_mul ((3 * q.1 ^ 2 - 2 * q.1 - 5) / 2))).add_const q.2.2
      exact hd.hasFDerivAt.fderiv.trans (h_toSpan _)
    rw [hfx]; fun_prop
  have hφx_cont : ContinuousOn
      (fun q : ℝ × ℝ × ℝ × ℝ ↦ fderiv ℝ (fun y ↦ P.φ q.1 q.2.1 y q.2.2.2) q.2.2.1)
      {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ q.2.1 ∈ Icc P.t₀ P.t₁} := by
    have hφx :
        (fun q : ℝ × ℝ × ℝ × ℝ ↦ fderiv ℝ (fun y ↦ P.φ q.1 q.2.1 y q.2.2.2) q.2.2.1) =
          fun q ↦ ((q.1 + q.2.1 + 1) * 1) • ContinuousLinearMap.id ℝ ℝ := by
      funext q
      have hd : HasDerivAt (fun y : ℝ ↦ (q.1 + q.2.1 + 1) * y + (q.1 + q.2.1 + 1) * q.2.2.2)
          ((q.1 + q.2.1 + 1) * 1) q.2.2.1 :=
        ((hasDerivAt_id q.2.2.1).const_mul (q.1 + q.2.1 + 1)).add_const
          ((q.1 + q.2.1 + 1) * q.2.2.2)
      exact hd.hasFDerivAt.fderiv.trans (h_toSpan _)
    rw [hφx]; fun_prop
  have hS_c1 : ContDiffAt ℝ 1 P.S (x_star P.t₁) :=
    ((contDiff_id.pow 2).add contDiff_id).contDiffAt
  have hreg1 : P.IsLipRegularWith x_star 1 := (P.isLipRegularWith_iff _ _).mpr
    ⟨zero_lt_one, hf_cont.mono fun _ hq ↦ hq.1, hφ_cont.mono fun _ hq ↦ ⟨hq.1, hq.2.1⟩,
      fun s hs y _ u' ↦ hdiff s hs y u',
      hfx_cont.mono fun _ hq ↦ hq.1, hφx_cont.mono fun _ hq ↦ ⟨hq.1, hq.2.1⟩, hS_c1⟩
  have hp₀ : TauCeti.IsPiecewiseC1On p₀ P.t₀ P.t₁ :=
    TauCeti.IsPiecewiseC1On.of_contDiffOn (contDiff_id.sub contDiff_const).contDiffOn
  have heq_p : EqOn p p₀ (Ico P.t₀ P.t₁) := fun _ ht ↦ ite_eq_left ht.2
  have hp : IsPiecewiseC1HalfOpen p P.t₀ P.t₁ := ⟨p₀, hp₀, heq_p⟩
  have hpend : p P.t₁ = 0 := ite_eq_right (lt_irrefl 1)
  have hleft_val : Function.leftLim p P.t₁ = -1 :=
    (IsPiecewiseC1HalfOpen.leftLim_eq_of_witness zero_lt_one hp₀ heq_p).trans (by norm_num [p₀])
  have hp_jump : p P.t₁ ≠ Function.leftLim p P.t₁ := by rw [hpend, hleft_val]; norm_num
  have hp₀_pw : ∀ τ : ℝ, pwDeriv p₀ P.t₁ τ = 1 := fun τ ↦ by
    have hd : ∀ r : ℝ, HasDerivAt (fun t : ℝ ↦ t - 2) 1 r :=
      fun r ↦ (hasDerivAt_id r).sub_const 2
    rcases le_or_gt (1 : ℝ) τ with hle | hlt
    · rw [pwDeriv_of_ge hle]
      exact (hd 1).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 1)
    · rw [pwDeriv_of_lt hlt]
      exact (hd τ).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici τ)
  have hH₀_eq : ∀ t x u : ℝ,
      volterraContinuousPontryagin P t x u p₀ =
        -x ^ 2 - x + ((3 * t ^ 2 - 2 * t - 9) / 2) * u := fun t x u ↦ by
    rw [volterraContinuousPontryagin_apply]
    have hint_eq :
        (∫ τ in t..P.t₁, ⟪P.φ τ t x u, pwDeriv p₀ P.t₁ τ⟫_ℝ) =
          ∫ τ in t..1, ((τ + t + 1) * x + (τ + t + 1) * u) := by
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simp only [P, hp₀_pw τ, RCLike.inner_apply, conj_trivial, one_mul]
    have h1 : ∀ τ : ℝ, HasDerivAt (fun r : ℝ ↦ r + t + 1) 1 τ := fun τ ↦
      ((hasDerivAt_id τ).add_const t).add_const 1
    have hdF : ∀ τ : ℝ,
        HasDerivAt (fun r : ℝ ↦ ((r + t + 1) ^ 2 / 2) * (x + u))
          ((↑2 * (τ + t + 1) ^ (2 - 1) * 1 / 2) * (x + u)) τ := fun τ ↦
      (((h1 τ).pow 2).div_const 2).mul_const (x + u)
    have hint_val :
        (∫ τ in t..1, ((τ + t + 1) * x + (τ + t + 1) * u)) =
          ((1 + t + 1) ^ 2 / 2) * (x + u) - ((t + t + 1) ^ 2 / 2) * (x + u) := by
      rw [show (fun τ : ℝ ↦ (τ + t + 1) * x + (τ + t + 1) * u) =
          fun τ : ℝ ↦ (↑2 * (τ + t + 1) ^ (2 - 1) * 1 / 2) * (x + u) from
        funext fun τ ↦ by ring]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hdF τ)
        ((by fun_prop : Continuous fun τ : ℝ ↦
          (↑2 * (τ + t + 1) ^ (2 - 1) * 1 / 2) * (x + u)).intervalIntegrable t 1)
    rw [hint_eq, hint_val]
    simp only [P, p₀, RCLike.inner_apply, conj_trivial]
    ring
  have hle_u : ∀ t ∈ Icc P.t₀ P.t₁, ∀ x : ℝ, ∀ v ∈ P.U,
      volterraContinuousPontryagin P t x v p₀ ≤
        volterraContinuousPontryagin P t x 0 p₀ := fun t ht x v hv ↦ by
    rw [hH₀_eq, hH₀_eq, mul_zero, add_zero]
    have hcoeff : (3 * t ^ 2 - 2 * t - 9) / 2 ≤ -3 := by nlinarith [ht.1, ht.2]
    have hmul : ((3 * t ^ 2 - 2 * t - 9) / 2) * v ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hv.1
    linarith
  have hbdd₀ : ∀ t ∈ Icc P.t₀ P.t₁, ∀ x : ℝ,
      BddAbove ((fun u ↦ volterraContinuousPontryagin P t x u p₀) '' P.U) :=
    fun t ht x ↦ ⟨volterraContinuousPontryagin P t x 0 p₀, by
      rintro _ ⟨v, hv, rfl⟩; exact hle_u t ht x v hv⟩
  have hmax₀_all : ∀ t ∈ Icc P.t₀ P.t₁, ∀ v ∈ P.U,
      volterraContinuousPontryagin P t (x_star t) v p₀ ≤
        volterraContinuousPontryagin P t (x_star t) (u_star t) p₀ :=
    fun t ht v hv ↦ hle_u t ht (x_star t) v hv
  have hmax₀ : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
      ∀ v ∈ P.U, volterraContinuousPontryagin P t (x_star t) v p₀ ≤
        volterraContinuousPontryagin P t (x_star t) (u_star t) p₀ := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact ae_of_all _ hmax₀_all
  have hadj₀_all : ∀ t ∈ Icc P.t₀ P.t₁,
      pwDeriv p₀ P.t₁ t =
        -gradient (fun z ↦ volterraContinuousPontryagin P t z (u_star t) p₀) (x_star t) :=
    fun t _ ↦ by
      have hfun : (fun z : ℝ ↦ volterraContinuousPontryagin P t z (u_star t) p₀) =
          fun z : ℝ ↦ -z ^ 2 - z := funext fun z ↦ by
        rw [hH₀_eq]
        simp [u_star]
      have hd : HasDerivAt (fun z : ℝ ↦ -z ^ 2 - z) (-(2 * (0 : ℝ) ^ (2 - 1)) - 1) 0 :=
        (hasDerivAt_pow 2 (0 : ℝ)).neg.sub (hasDerivAt_id (0 : ℝ))
      rw [show (-(2 * (0 : ℝ) ^ (2 - 1)) - 1 : ℝ) = -1 by norm_num] at hd
      rw [hp₀_pw t, hfun]
      simp only [x_star, hd.hasGradientAt.gradient, RCLike.conj_to_real]
      norm_num
  have hadj₀ : ∀ᵐ t ∂(volume.restrict (Icc P.t₀ P.t₁)),
      pwDeriv p₀ P.t₁ t =
        -gradient (fun z ↦ volterraContinuousPontryagin P t z (u_star t) p₀) (x_star t) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    exact ae_of_all _ hadj₀_all
  have htrans : p₀ P.t₁ = -gradient P.S (x_star P.t₁) := by
    have hd0 : HasDerivAt P.S (2 * (0 : ℝ) ^ (2 - 1) + 1) 0 :=
      (hasDerivAt_pow 2 (0 : ℝ)).add (hasDerivAt_id (0 : ℝ))
    rw [show (2 * (0 : ℝ) ^ (2 - 1) + 1 : ℝ) = 1 by norm_num] at hd0
    simp only [P, p₀, x_star]
    rw [hd0.hasGradientAt.gradient]
    norm_num
  have hleft : Function.leftLim p P.t₁ = -gradient P.S (x_star P.t₁) := by
    rw [hleft_val, ← htrans]
    norm_num [p₀]
  have hHam₀_eq : ∀ t ∈ Icc P.t₀ P.t₁, ∀ x : ℝ,
      volterraContinuousHamiltonian P t x p₀ = -x ^ 2 - x := fun t ht x ↦ by
    have h0 : volterraContinuousPontryagin P t x 0 p₀ = -x ^ 2 - x := by rw [hH₀_eq]; ring
    rw [volterraContinuousHamiltonian_apply, ← h0]
    exact csSup_eq_of_forall_le_of_forall_lt_exists_gt
      ⟨_, mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)⟩
      (by rintro _ ⟨v, hv, rfl⟩; exact hle_u t ht x v hv)
      (fun w hw ↦ ⟨_, mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one), hw⟩)
  have hconc₀ : ∀ t ∈ Icc P.t₀ P.t₁,
      ConcaveOn ℝ Set.univ (fun x ↦ volterraContinuousHamiltonian P t x p₀) := by
    intro t ht
    refine ConcaveOn.congr ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      fun x _ ↦ (hHam₀_eq t ht x).symm
    simp only [smul_eq_mul]
    have ha_eq : a = 1 - b := by linarith
    have hsq : 0 ≤ (1 - b) * b * (x - y) ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) hb) (sq_nonneg _)
    have hid : (1 - b) * (-x ^ 2 - x) + b * (-y ^ 2 - y) =
        -((1 - b) * x + b * y) ^ 2 - ((1 - b) * x + b * y) - (1 - b) * b * (x - y) ^ 2 := by
      ring
    rw [ha_eq]
    linarith
  have hconvS : ConvexOn ℝ Set.univ P.S := ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
    simp only [P, smul_eq_mul]
    have ha_eq : a = 1 - b := by linarith
    have hsq : 0 ≤ (1 - b) * b * (x - y) ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith) hb) (sq_nonneg _)
    have hid : ((1 - b) * x + b * y) ^ 2 + ((1 - b) * x + b * y) =
        (1 - b) * (x ^ 2 + x) + b * (y ^ 2 + y) - (1 - b) * b * (x - y) ^ 2 := by
      ring
    rw [ha_eq]
    linarith⟩
  have hH_eq : ∀ t ∈ Ico P.t₀ P.t₁, ∀ x u : ℝ,
      volterraPontryagin P t x u p = volterraContinuousPontryagin P t x u p₀ := fun t ht x u ↦
    volterraPontryagin_eq_volterraContinuousPontryagin zero_lt_one hp₀ heq_p hpend ht
      (by dsimp only [P]; fun_prop)
  have hbdd_st : ∀ t ∈ Ico P.t₀ P.t₁, ∀ x ∈ Metric.ball (x_star t) 1,
      BddAbove ((fun u ↦ volterraPontryagin P t x u p) '' P.U) := fun t ht x _ ↦ by
    simp_rw [hH_eq t ht x]
    exact hbdd₀ t (Ico_subset_Icc_self ht) x
  have hadj_st : ∀ᵐ t ∂(volume.restrict (Ico P.t₀ P.t₁)),
      pwDeriv p P.t₁ t =
        -gradient (fun z ↦ volterraPontryagin P t z (u_star t) p) (x_star t) := by
    rw [ae_restrict_iff' measurableSet_Ico]
    refine ae_of_all _ fun t ht ↦ ?_
    have hfun : (fun z ↦ volterraPontryagin P t z (u_star t) p) =
        fun z ↦ volterraContinuousPontryagin P t z (u_star t) p₀ :=
      funext fun z ↦ hH_eq t ht z (u_star t)
    rw [IsPiecewiseC1HalfOpen.pwDeriv_eqOn_Ico heq_p ht, hfun]
    exact hadj₀_all t (Ico_subset_Icc_self ht)
  have hmax_st : ∀ᵐ t ∂(volume.restrict (Ico P.t₀ P.t₁)),
      ∀ v ∈ P.U, volterraPontryagin P t (x_star t) v p ≤
        volterraPontryagin P t (x_star t) (u_star t) p := by
    rw [ae_restrict_iff' measurableSet_Ico]
    refine ae_of_all _ fun t ht v hv ↦ ?_
    rw [hH_eq t ht (x_star t) v, hH_eq t ht (x_star t) (u_star t)]
    exact hmax₀_all t (Ico_subset_Icc_self ht) v hv
  have hconc_st : ∀ t ∈ Ico P.t₀ P.t₁,
      ConcaveOn ℝ (Metric.ball (x_star t) 1) (fun x ↦ volterraHamiltonian P t x p) := by
    intro t ht
    refine ((hconc₀ t (Ico_subset_Icc_self ht)).subset (subset_univ _)
      (convex_ball _ _)).congr fun x _ ↦ ?_
    simp only [volterraContinuousHamiltonian_apply, volterraHamiltonian_apply, hH_eq t ht x]
  have hmin_st := (volterra_arrow_sufficient_stieltjes hadm hreg1 hp hbdd_st hadj_st hleft hpend
    hmax_st hconc_st (hconvS.subset (subset_univ _) (convex_ball _ _))).2
  have hmin_cont := (volterra_arrow_sufficient hadm hreg1 hp₀
    (fun t ht x _ ↦ hbdd₀ t ht x) hadj₀ htrans hmax₀
    (fun t ht ↦ (hconc₀ t ht).subset (subset_univ _) (convex_ball _ _))
    (hconvS.subset (subset_univ _) (convex_ball _ _))).2
  have hglob := volterra_arrow_sufficient_global hadm hf_cont hφ_cont hdiff hfx_cont hφx_cont
    hS_c1 hp₀ hbdd₀ hadj₀ htrans hmax₀ hconc₀ hconvS
  exact ⟨zero_lt_one, ⟨0, left_mem_Icc.mpr zero_le_one⟩, hadm, hreg1,
    (P.isLipRegular_iff x_star).mpr ⟨1, hreg1⟩, hp₀, hp, hpend, hleft_val, hp_jump, hbdd_st,
    hadj_st, hleft, hmax_st, hconc_st, hbdd₀, hadj₀, htrans, hmax₀, hconc₀, hconvS, hmin_st,
    hmin_cont, hglob⟩

end VolterraArrowValidation

end Papers.arxiv_2503_07134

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
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
public import Papers.arxiv_2503_07134.HalfLineSpaces
public import Papers.arxiv_2503_07134.VolterraControlDefs
public import Papers.arxiv_2503_07134.VolterraControlGradients

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Papers.arxiv_2503_07134.PiecewiseSpaces
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Algebra
import Papers.arxiv_2503_07134.LinearIntegralEquations
import Papers.arxiv_2503_07134.NonlinearIntegralEquations
import Papers.arxiv_2503_07134.Spaces
import Papers.arxiv_2503_07134.StandardProblemCore
import Papers.arxiv_2503_07134.VolterraAdjoint
import Papers.arxiv_2503_07134.VolterraDifferentiability
import Papers.arxiv_2503_07134.VolterraExistence
import Papers.arxiv_2503_07134.VolterraStieltjes

/-!
# Volterra Integral Optimal Control: Needle Variation and Linearized Sensitivity

This module formalizes needle-variation trajectory existence and linearized sensitivity for
Volterra integral optimal control (`5-4-Beweis.tex:25-92`) of Nico Tauchnitz's monograph *Optimal
control problems with free right end point* (`arXiv:2503.07134v1`) under standard Lean axioms.
The Fubini shadow-price identity and Pontryagin Maximum Principles (`SatzPMPeinfachIGL2` and
`SatzPMPeinfachIGL`) live in `Papers.«arxiv-2503.07134».VolterraControlPMP`.

## Main declarations

* `exists_volterra_needle_variation`: needle-variation trajectory construction on `[t₀, τ - λ]`,
  `[τ - λ, τ]` (via `volterra_contraction_on_subinterval`), and `[τ, t₁]` (via `C¹` forcing
  sensitivity `contDiffAt_volterra_forcing_solution_of_interior`), together with uniform trajectory
  convergence, uniform difference-quotient convergence on `[τ, t₁]`, and the marginal objective
  rate limit.

## Source correspondence

* `5-4-Beweis.tex` (lines 25–85): `exists_volterra_needle_variation`.

## Formalization notes

None (as noted in `VolterraControlDefs`, admissibility uses `ContinuousOn x (Icc t₀ t₁)` rather
than `PC₁`).
-/

public section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2503_07134

section VolterraNeedleHelpers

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

private lemma continuousOn_paste_Icc {E : Type*} [TopologicalSpace E] {g₁ g₂ : ℝ → E}
    {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b) (h₁ : ContinuousOn g₁ (Icc a m))
    (h₂ : ContinuousOn g₂ (Icc m b)) (hm : g₁ m = g₂ m) :
    ContinuousOn (fun t ↦ if t < m then g₁ t else g₂ t) (Icc a b) := fun t ht ↦ by
  rcases lt_trichotomy t m with hlt | rfl | hgt
  · refine ((h₁ t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_
      (ite_eq_left_iff.mpr fun h ↦ (h hlt).elim)
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with u hu₁ hu₂
      exact ⟨hu₂.1, hu₁.le⟩
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with u hu
      exact ite_eq_left_iff.mpr fun h ↦ (h hu).elim
  · have hL : ContinuousWithinAt (fun u ↦ if u < t then g₁ u else g₂ u) (Icc a t) t :=
      (h₁ t ⟨ham, le_rfl⟩).congr (fun u hu ↦ by
        rcases hu.2.eq_or_lt with rfl | h; · simp [hm]
        · exact ite_eq_left_iff.mpr fun hc ↦ (hc h).elim) (by simp [hm])
    have hR : ContinuousWithinAt (fun u ↦ if u < t then g₁ u else g₂ u) (Icc t b) t :=
      (h₂ t ⟨le_rfl, hmb⟩).congr (fun u hu ↦ ite_eq_right_iff.mpr fun h ↦ (h.not_ge hu.1).elim)
        (by simp)
    rw [ContinuousWithinAt, ← Icc_union_Icc_eq_Icc ham hmb, nhdsWithin_union, tendsto_sup]
    exact ⟨hL, hR⟩
  · refine ((h₂ t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq ?_
      (ite_eq_right_iff.mpr fun h ↦ (h.not_gt hgt).elim)
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt), self_mem_nhdsWithin] with u hu₁ hu₂
      exact ⟨hu₁.le, hu₂.2⟩
    · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with u hu
      exact ite_eq_right_iff.mpr fun h ↦ (h.not_gt hu).elim

private lemma volterra_lip_uniformC1 {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [TopologicalSpace X] {P : VolterraControlProblem E X}
    {x_star : ℝ → E} {u : ℝ → X} {γ₀ γ : ℝ} (ht : P.t₀ < P.t₁) (hγ₀ : 0 < γ₀) (hγ : γ₀ < γ)
    (hx_star : ContinuousOn x_star (Icc P.t₀ P.t₁))
    (hreg : P.IsLipRegularWith x_star γ) (hu : IsPiecewiseContinuousOn u P.t₀ P.t₁) :
    ∃ L > 0, ∃ M > 0, IsVolterraUniformC1On (fun t s x ↦ P.φ t s x (u s))
      (fun t s x ↦ fderiv ℝ (fun y ↦ P.φ t s y (u s)) x)
      (volterraStripS x_star P.t₀ P.t₁ γ₀) P.t₀ P.t₁ L M := by
  obtain ⟨_, _, hφ_cont, hdiff, _, hφx_cont, _⟩ := (P.isLipRegularWith_iff _ _).mp hreg
  exact isVolterraUniformC1On_comp_of_proper ht hγ₀ hγ hx_star hu hφ_cont hφx_cont
    fun t ht' s hs x hx v ↦ (hdiff s hs x hx v).2 t ht' |>.hasFDerivAt

private lemma volterra_lip_uniformC1_ext {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] [TopologicalSpace X] {P : VolterraControlProblem E X}
    {x_star : ℝ → E} {u_star : ℝ → X} {γ₀ γ : ℝ} (ht : P.t₀ < P.t₁) (hγ₀ : 0 < γ₀)
    (hγ : γ₀ < γ) (hx_star : ContinuousOn x_star (Icc P.t₀ P.t₁))
    (hreg : P.IsLipRegularWith x_star γ) (hu : IsPiecewiseContinuousOn u_star P.t₀ P.t₁) :
    let π : ℝ → ℝ := fun s ↦ (Set.projIcc P.t₀ P.t₁ ht.le s : ℝ)
    let x_ext : ℝ → E := fun s ↦ x_star (π s)
    let u_ext : ℝ → X := fun s ↦ if s < P.t₁ then u_star s else u_star P.t₁
    ∃ L > 0, ∃ M > 0, IsVolterraUniformC1On (fun t s x ↦ P.φ (π t) (π s) x (u_ext s))
      (fun t s x ↦ fderiv ℝ (fun y ↦ P.φ (π t) (π s) y (u_ext s)) x)
      (volterraStripS x_ext P.t₀ (P.t₁ + 1) γ₀) P.t₀ (P.t₁ + 1) L M := by
  intro π x_ext u_ext
  obtain ⟨_, _, hφ_cont, hdiff, _, hφx_cont, _⟩ := (P.isLipRegularWith_iff _ _).mp hreg
  have hπ_cont : Continuous π := continuous_subtype_val.comp continuous_projIcc
  have hπ_mem : ∀ s : ℝ, π s ∈ Icc P.t₀ P.t₁ := fun s ↦ (Set.projIcc P.t₀ P.t₁ ht.le s).2
  have hx_ext_cont : ContinuousOn x_ext (Icc P.t₀ (P.t₁ + 1)) :=
    (hx_star.comp_continuous hπ_cont hπ_mem).continuousOn
  have hu_ext_pc : IsPiecewiseContinuousOn u_ext P.t₀ (P.t₁ + 1) :=
    hu.piecewise_lt_split (isPiecewiseContinuousOn_of_continuousOn continuousOn_const)
      ⟨ht, lt_add_one P.t₁⟩
  have hmap_cont : ContinuousOn
      (fun q : ℝ × ℝ × E × X ↦ (π q.1, π q.2.1, q.2.2.1, q.2.2.2))
      {q | q.1 ∈ Icc P.t₀ (P.t₁ + 1) ∧ q.2.1 ∈ Icc P.t₀ (P.t₁ + 1) ∧
        ‖q.2.2.1 - x_ext q.2.1‖ < γ} :=
    (hπ_cont.comp continuous_fst).continuousOn.prodMk
      ((hπ_cont.comp continuous_snd.fst).continuousOn.prodMk
        (continuous_snd.snd.fst.continuousOn.prodMk continuous_snd.snd.snd.continuousOn))
  have hF : ContinuousOn (fun q : ℝ × ℝ × E × X ↦ P.φ (π q.1) (π q.2.1) q.2.2.1 q.2.2.2)
      {q | q.1 ∈ Icc P.t₀ (P.t₁ + 1) ∧ q.2.1 ∈ Icc P.t₀ (P.t₁ + 1) ∧
        ‖q.2.2.1 - x_ext q.2.1‖ < γ} :=
    hφ_cont.comp hmap_cont fun q hq ↦ ⟨hπ_mem q.1, hπ_mem q.2.1, hq.2.2⟩
  have hFx : ContinuousOn
      (fun q : ℝ × ℝ × E × X ↦ fderiv ℝ (fun y ↦ P.φ (π q.1) (π q.2.1) y q.2.2.2) q.2.2.1)
      {q | q.1 ∈ Icc P.t₀ (P.t₁ + 1) ∧ q.2.1 ∈ Icc P.t₀ (P.t₁ + 1) ∧
        ‖q.2.2.1 - x_ext q.2.1‖ < γ} :=
    hφx_cont.comp hmap_cont fun q hq ↦ ⟨hπ_mem q.1, hπ_mem q.2.1, hq.2.2⟩
  exact isVolterraUniformC1On_comp_of_proper (by linarith : P.t₀ < P.t₁ + 1) hγ₀ hγ
    hx_ext_cont hu_ext_pc hF hFx fun t _ s _ x hx v ↦
      ((hdiff (π s) (hπ_mem s) x hx v).2 (π t) (hπ_mem t)).hasFDerivAt

private lemma volterra_spike_avg_tendsto {E X Z : Type*} [NormedAddCommGroup E]
    [ProperSpace E] [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    [TopologicalSpace X] {t₀ t₁ τ : ℝ} {x_star : ℝ → E} {u_star : ℝ → X} {v : X}
    {g : ℝ → ℝ → E → X → Z} {w_sel : ℝ → ℝ → E} {ζ_lam : ℝ → C(Icc τ t₁, Z)}
    {ζ₀ y₀ : C(Icc τ t₁, Z)} {η₀ γ₀ γ K lam₀ : ℝ}
    (hτ_oo : τ ∈ Ioo t₀ t₁) (hη₀ : 0 < η₀)
    (hsub_η : Icc (τ - η₀) τ ⊆ Icc t₀ t₁) (hγ₀ : 0 < γ₀) (hγ : γ₀ < γ) (hK : 0 < K)
    (hlam₀ : 0 < lam₀) (hlam_η : lam₀ ≤ η₀) (hlam_γ : K * lam₀ ≤ γ₀)
    (hg_cont : ContinuousOn (fun q : ℝ × ℝ × E × X ↦ g q.1 q.2.1 q.2.2.1 q.2.2.2)
      {q | q.1 ∈ Icc t₀ t₁ ∧ q.2.1 ∈ Icc t₀ t₁ ∧ ‖q.2.2.1 - x_star q.2.1‖ < γ})
    (hx_cont : ContinuousOn x_star (Icc t₀ t₁))
    (hu_cont_η : ContinuousOn u_star (Icc (τ - η₀) τ))
    (hw_c : ∀ lam ∈ Ioo 0 lam₀, ContinuousOn (w_sel lam) (Icc (τ - lam) τ))
    (hw_bd : ∀ lam ∈ Ioo 0 lam₀, ∀ s ∈ Icc (τ - lam) τ, ‖w_sel lam s - x_star s‖ ≤ K * lam)
    (hy₀_eq : ∀ t : Icc τ t₁,
      y₀ t = g t.1 τ (x_star τ) v - g t.1 τ (x_star τ) (u_star τ))
    (hζ_diff : ∀ lam ∈ Ioo 0 lam₀, ∀ t : Icc τ t₁,
      ζ_lam lam t - ζ₀ t =
        ∫ s in (τ - lam)..τ, (g t.1 s (w_sel lam s) v - g t.1 s (x_star s) (u_star s))) :
    Tendsto (fun lam ↦ lam⁻¹ • (ζ_lam lam - ζ₀)) (𝓝[>] 0) (𝓝 y₀) := by
  let K₁ : Set (ℝ × ℝ × E) := Icc τ t₁ ×ˢ (Icc (τ - η₀) τ ×ˢ Metric.closedBall (0 : E) γ₀)
  have hK₁_c : IsCompact K₁ :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall (0 : E) γ₀))
  have hmap₁ : ContinuousOn (fun p : ℝ × ℝ × E ↦ (p.1, p.2.1, x_star p.2.1 + p.2.2, v)) K₁ :=
    continuous_fst.continuousOn.prodMk (continuous_snd.fst.continuousOn.prodMk
      (((hx_cont.comp (continuous_snd.fst.continuousOn (s := K₁)) fun _ hp ↦ hsub_η hp.2.1).add
        continuous_snd.snd.continuousOn).prodMk continuousOn_const))
  have hF₁ : ContinuousOn (fun p : ℝ × ℝ × E ↦ g p.1 p.2.1 (x_star p.2.1 + p.2.2) v) K₁ :=
    hg_cont.comp hmap₁ fun p hp ↦ ⟨⟨hτ_oo.1.le.trans hp.1.1, hp.1.2⟩, hsub_η hp.2.1, by
      rw [add_sub_cancel_left]
      exact (mem_closedBall_zero_iff.mp hp.2.2).trans_lt hγ⟩
  let K₂ : Set (ℝ × ℝ) := Icc τ t₁ ×ˢ Icc (τ - η₀) τ
  have hK₂_c : IsCompact K₂ := isCompact_Icc.prod isCompact_Icc
  have hmap₂ : ContinuousOn (fun p : ℝ × ℝ ↦ (p.1, p.2, x_star p.2, u_star p.2)) K₂ :=
    continuous_fst.continuousOn.prodMk (continuous_snd.continuousOn.prodMk
      ((hx_cont.comp (continuous_snd.continuousOn (s := K₂)) fun _ hp ↦ hsub_η hp.2).prodMk
        (hu_cont_η.comp (continuous_snd.continuousOn (s := K₂)) fun _ hp ↦ hp.2)))
  have hF₂ : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2 (x_star p.2) (u_star p.2)) K₂ :=
    hg_cont.comp hmap₂ fun p hp ↦
      ⟨⟨hτ_oo.1.le.trans hp.1.1, hp.1.2⟩, hsub_η hp.2, by simpa using hγ₀.trans hγ⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hosc₁⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK₁_c.uniformContinuousOn_of_continuous hF₁) (ε / 3)
      (by positivity)
  obtain ⟨δ₂, hδ₂, hosc₂⟩ :=
    Metric.uniformContinuousOn_iff.mp (hK₂_c.uniformContinuousOn_of_continuous hF₂) (ε / 3)
      (by positivity)
  let μ₀ : ℝ := min lam₀ (min δ₁ (min δ₂ (δ₁ / K)))
  have hμ₀ : 0 < μ₀ := lt_min hlam₀ (lt_min hδ₁ (lt_min hδ₂ (div_pos hδ₁ hK)))
  filter_upwards [Ioo_mem_nhdsGT hμ₀] with lam hlam
  have hlam' : lam ∈ Ioo 0 lam₀ := ⟨hlam.1, hlam.2.trans_le (min_le_left _ _)⟩
  have hlam_δ₁ : lam < δ₁ := hlam.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hlam_δ₂ : lam < δ₂ :=
    hlam.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hlam_δ₁K : lam < δ₁ / K :=
    hlam.2.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  rw [dist_eq_norm]
  have hnorm_le : ‖lam⁻¹ • (ζ_lam lam - ζ₀) - y₀‖ ≤ 2 * ε / 3 := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    have hconst : y₀ t = lam⁻¹ • ∫ _ in (τ - lam)..τ, y₀ t := by
      rw [intervalIntegral.integral_const, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hlam.1.ne',
        one_smul]
    have hhi₁ : IntervalIntegrable (fun s ↦ g t.1 s (w_sel lam s) v) volume (τ - lam) τ := by
      have hsub_l : Icc (τ - lam) τ ⊆ Icc (τ - η₀) τ :=
        Icc_subset_Icc_left (by linarith [hlam'.2, hlam_η])
      have hcont : ContinuousOn (fun s ↦ g t.1 s (w_sel lam s) v) (Icc (τ - lam) τ) := by
        have hcomp : ContinuousOn (fun s ↦ (t.1, s, w_sel lam s - x_star s)) (Icc (τ - lam) τ) :=
          continuousOn_const.prodMk (continuous_id.continuousOn.prodMk
            ((hw_c lam hlam').sub (hx_cont.mono (hsub_l.trans hsub_η))))
        refine (hF₁.comp hcomp fun s hs ↦ ⟨t.2, hsub_l hs, ?_⟩).congr fun s _ ↦ ?_
        · rw [Metric.mem_closedBall, dist_zero_right]
          exact (hw_bd lam hlam' s hs).trans ((mul_le_mul_of_nonneg_left hlam'.2.le hK.le).trans
            hlam_γ)
        · dsimp only [Function.comp_apply]; rw [add_sub_cancel]
      exact hcont.intervalIntegrable_of_Icc (by linarith [hlam.1])
    have hhi₂ : IntervalIntegrable (fun s ↦ g t.1 s (x_star s) (u_star s)) volume (τ - lam) τ := by
      have hsub_l : Icc (τ - lam) τ ⊆ Icc (τ - η₀) τ :=
        Icc_subset_Icc_left (by linarith [hlam'.2, hlam_η])
      have hcont : ContinuousOn (fun s ↦ g t.1 s (x_star s) (u_star s)) (Icc (τ - lam) τ) :=
        hF₂.comp (continuousOn_const.prodMk continuous_id.continuousOn) fun s hs ↦ ⟨t.2, hsub_l hs⟩
      exact hcont.intervalIntegrable_of_Icc (by linarith [hlam.1])
    have hval : (lam⁻¹ • (ζ_lam lam - ζ₀) - y₀) t =
        lam⁻¹ • ∫ s in (τ - lam)..τ,
          ((g t.1 s (w_sel lam s) v - g t.1 s (x_star s) (u_star s)) - y₀ t) := by
      calc (lam⁻¹ • (ζ_lam lam - ζ₀) - y₀) t
          = lam⁻¹ • (ζ_lam lam t - ζ₀ t) - y₀ t := rfl
        _ = lam⁻¹ • (∫ s in (τ - lam)..τ,
              (g t.1 s (w_sel lam s) v - g t.1 s (x_star s) (u_star s))) -
              lam⁻¹ • ∫ _ in (τ - lam)..τ, y₀ t := by rw [hζ_diff lam hlam' t, ← hconst]
        _ = lam⁻¹ • ((∫ s in (τ - lam)..τ,
              (g t.1 s (w_sel lam s) v - g t.1 s (x_star s) (u_star s))) -
              ∫ _ in (τ - lam)..τ, y₀ t) := by rw [← smul_sub]
        _ = lam⁻¹ • ∫ s in (τ - lam)..τ,
              ((g t.1 s (w_sel lam s) v - g t.1 s (x_star s) (u_star s)) - y₀ t) := by
            rw [← intervalIntegral.integral_sub (hhi₁.sub hhi₂) intervalIntegrable_const]
    rw [hval, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam.1)]
    have hint_bd : ‖∫ s in (τ - lam)..τ,
        ((g t.1 s (w_sel lam s) v - g t.1 s (x_star s) (u_star s)) - y₀ t)‖ ≤
        (2 * ε / 3) * |τ - (τ - lam)| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      have hs_l : s ∈ Icc (τ - lam) τ :=
        uIcc_of_le (by linarith [hlam.1] : τ - lam ≤ τ) ▸ uIoc_subset_uIcc hs
      have hs_η : s ∈ Icc (τ - η₀) τ := ⟨by linarith [hs_l.1, hlam'.2, hlam_η], hs_l.2⟩
      have hτ_η : τ ∈ Icc (τ - η₀) τ := ⟨by linarith [hη₀], le_rfl⟩
      have hw_s : w_sel lam s - x_star s ∈ Metric.closedBall (0 : E) γ₀ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hw_bd lam hlam' s hs_l).trans ((mul_le_mul_of_nonneg_left hlam'.2.le hK.le).trans
          hlam_γ)
      have h0_cb : (0 : E) ∈ Metric.closedBall (0 : E) γ₀ := Metric.mem_closedBall_self hγ₀.le
      have hdist_s : dist s τ < min δ₁ δ₂ := by
        rw [Real.dist_eq, abs_of_nonpos (by linarith [hs_l.2])]
        exact lt_min (by linarith [hs_l.1]) (by linarith [hs_l.1])
      have hdist_w : ‖w_sel lam s - x_star s‖ < δ₁ :=
        (hw_bd lam hlam' s hs_l).trans_lt
          ((mul_lt_mul_of_pos_left hlam_δ₁K hK).trans_eq (mul_div_cancel₀ _ hK.ne'))
      have hd₁ : ‖g t.1 s (w_sel lam s) v - g t.1 τ (x_star τ) v‖ < ε / 3 := by
        have hp₁ : (t.1, s, w_sel lam s - x_star s) ∈ K₁ := ⟨t.2, hs_η, hw_s⟩
        have hp₂ : (t.1, τ, (0 : E)) ∈ K₁ := ⟨t.2, hτ_η, h0_cb⟩
        have hdp : dist (t.1, s, w_sel lam s - x_star s) (t.1, τ, (0 : E)) < δ₁ := by
          rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
          exact ⟨by simpa using hδ₁, hdist_s.trans_le (min_le_left _ _),
            by simpa [dist_zero_right] using hdist_w⟩
        have ho := hosc₁ _ hp₁ _ hp₂ hdp
        rw [dist_eq_norm, add_sub_cancel, add_zero] at ho
        exact ho
      have hd₂ : ‖g t.1 s (x_star s) (u_star s) - g t.1 τ (x_star τ) (u_star τ)‖ < ε / 3 := by
        have hdp : dist (t.1, s) (t.1, τ) < δ₂ := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa using hδ₂, hdist_s.trans_le (min_le_right _ _)⟩
        rw [← dist_eq_norm]
        exact hosc₂ (t.1, s) ⟨t.2, hs_η⟩ (t.1, τ) ⟨t.2, hτ_η⟩ hdp
      have hrew : (g t.1 s (w_sel lam s) v - g t.1 s (x_star s) (u_star s)) - y₀ t =
          (g t.1 s (w_sel lam s) v - g t.1 τ (x_star τ) v) -
            (g t.1 s (x_star s) (u_star s) - g t.1 τ (x_star τ) (u_star τ)) := by
        rw [hy₀_eq t]; abel
      rw [hrew]
      exact (norm_sub_le _ _).trans (by linarith)
    calc lam⁻¹ * ‖∫ s in (τ - lam)..τ,
            ((g t.1 s (w_sel lam s) v - g t.1 s (x_star s) (u_star s)) - y₀ t)‖
        ≤ lam⁻¹ * ((2 * ε / 3) * |τ - (τ - lam)|) :=
          mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr hlam.1.le)
      _ = 2 * ε / 3 := by
          rw [sub_sub_cancel, abs_of_pos hlam.1, ← mul_assoc, mul_comm lam⁻¹, mul_assoc,
            inv_mul_cancel₀ hlam.1.ne', mul_one]
  exact hnorm_le.trans_lt (by linarith)

private lemma tendsto_inv_smul_sub_of_hasFDerivAt {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : X → Y} {F' : X →L[ℝ] Y} {x₀ y₀ : X} {g : ℝ → X}
    (hF : HasFDerivAt F F' x₀)
    (hg : Tendsto (fun lam ↦ lam⁻¹ • (g lam - x₀)) (𝓝[>] 0) (𝓝 y₀)) :
    Tendsto (fun lam ↦ lam⁻¹ • (F (g lam) - F x₀)) (𝓝[>] 0) (𝓝 (F' y₀)) := by
  have hg₀ : Tendsto g (𝓝[>] 0) (𝓝 x₀) := by
    have hmul : Tendsto (fun lam : ℝ ↦ lam • (lam⁻¹ • (g lam - x₀))) (𝓝[>] 0) (𝓝 ((0 : ℝ) • y₀)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).smul hg
    rw [zero_smul] at hmul
    have hsub : Tendsto (fun lam ↦ g lam - x₀) (𝓝[>] 0) (𝓝 0) := by
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hlam), one_smul]
    simpa using hsub.add_const x₀
  have hlin : Tendsto (fun lam ↦ F' (lam⁻¹ • (g lam - x₀))) (𝓝[>] 0) (𝓝 (F' y₀)) :=
    F'.continuous.tendsto _ |>.comp hg
  have hrem : Tendsto (fun lam ↦ lam⁻¹ • (F (g lam) - F x₀ - F' (g lam - x₀)))
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let C : ℝ := ‖y₀‖ + 1
    have hC : 0 < C := by positivity
    have hlit := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hF)
      (c := (ε / 2) / C) (by positivity)
    have hlit_g : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
        ‖F (g lam) - F x₀ - F' (g lam - x₀)‖ ≤ ((ε / 2) / C) * ‖g lam - x₀‖ := by
      have hsub : Tendsto (fun lam ↦ g lam - x₀) (𝓝[>] 0) (𝓝 0) := by
        simpa using hg₀.sub_const x₀
      filter_upwards [hsub.eventually hlit] with lam hlam
      simpa [add_sub_cancel] using hlam
    have hbd_q : ∀ᶠ lam in 𝓝[>] (0 : ℝ), ‖lam⁻¹ • (g lam - x₀)‖ ≤ C := by
      filter_upwards [hg.eventually (Metric.ball_mem_nhds y₀ one_pos)] with lam hlam
      have h1 : ‖lam⁻¹ • (g lam - x₀) - y₀‖ < 1 := by simpa [dist_eq_norm] using hlam
      calc ‖lam⁻¹ • (g lam - x₀)‖
          ≤ ‖lam⁻¹ • (g lam - x₀) - y₀‖ + ‖y₀‖ := norm_le_norm_sub_add _ _
        _ ≤ 1 + ‖y₀‖ := by linarith
        _ = C := add_comm _ _
    filter_upwards [self_mem_nhdsWithin, hlit_g, hbd_q] with lam hlam hl_f hl_q
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam)]
    calc lam⁻¹ * ‖F (g lam) - F x₀ - F' (g lam - x₀)‖
        ≤ lam⁻¹ * (((ε / 2) / C) * ‖g lam - x₀‖) :=
          mul_le_mul_of_nonneg_left hl_f (inv_nonneg.mpr hlam.le)
      _ = ((ε / 2) / C) * ‖lam⁻¹ • (g lam - x₀)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam)]; ring
      _ ≤ ((ε / 2) / C) * C := mul_le_mul_of_nonneg_left hl_q (by positivity)
      _ = ε / 2 := div_mul_cancel₀ _ hC.ne'
      _ < ε := half_lt_self hε
  have hcomb := hrem.add hlin
  rw [zero_add] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam _
  rw [map_smul, smul_sub, sub_add_cancel]

private lemma volterra_f_tail_deriv_tendsto {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [TopologicalSpace X] {P : VolterraControlProblem E X}
    {x_star y : ℝ → E} {x_lam : ℝ → ℝ → E} {u_star : ℝ → X} {τ γ₀ γ lam₀ : ℝ}
    (ht01 : P.t₀ < P.t₁) (hτ_oo : τ ∈ Ioo P.t₀ P.t₁) (hγ₀ : 0 < γ₀) (hγ : γ₀ < γ)
    (hlam₀ : 0 < lam₀) (hreg : P.IsLipRegularWith x_star γ)
    (hx_cont : ContinuousOn x_star (Icc P.t₀ P.t₁))
    (hu_pc : IsPiecewiseContinuousOn u_star P.t₀ P.t₁)
    (hy_cont : ContinuousOn y (Icc τ P.t₁))
    (hx_lam_c : ∀ lam ∈ Ioo 0 lam₀, ContinuousOn (x_lam lam) (Icc P.t₀ P.t₁))
    (hx_lam_bd : ∀ lam ∈ Ioo 0 lam₀, ∀ t ∈ Icc P.t₀ P.t₁, ‖x_lam lam t - x_star t‖ ≤ γ₀)
    (hunif_x : TendstoUniformlyOn x_lam x_star (𝓝[>] 0) (Icc P.t₀ P.t₁))
    (hunif_y : TendstoUniformlyOn (fun lam t ↦ lam⁻¹ • (x_lam lam t - x_star t)) y
      (𝓝[>] 0) (Icc τ P.t₁)) :
    Tendsto (fun lam ↦ lam⁻¹ * ∫ t in τ..P.t₁,
        (P.f t (x_lam lam t) (u_star t) - P.f t (x_star t) (u_star t))) (𝓝[>] 0)
      (𝓝 (∫ t in τ..P.t₁, ⟪gradient (fun z ↦ P.f t z (u_star t)) (x_star t), y t⟫_ℝ)) := by
  obtain ⟨hγ_pos, hf_cont, _, hdiff, hfx_cont, _, _⟩ := (P.isLipRegularWith_iff _ _).mp hreg
  obtain ⟨N, s, g, hs_mono, hs0, hslast, hg_cont, hg_eq, hgb⟩ :=
    hu_pc.exists_continuousExtension_pieces ht01
  have hs_sub : ∀ i : Fin (N + 1), Icc (s i.castSucc) (s i.succ) ⊆ Icc P.t₀ P.t₁ :=
    fun i _ hr ↦ ⟨hs0 ▸ (hs_mono.monotone (Fin.zero_le _) |>.trans hr.1),
      hr.2.trans (hslast ▸ hs_mono.monotone (Fin.le_last _))⟩
  let K_i (i : Fin (N + 1)) : Set (ℝ × E) :=
    Icc (s i.castSucc) (s i.succ) ×ˢ Metric.closedBall (0 : E) γ₀
  have hK_i_c : ∀ i, IsCompact (K_i i) :=
    fun _ ↦ isCompact_Icc.prod (isCompact_closedBall 0 γ₀)
  let Φ_i (i : Fin (N + 1)) (p : ℝ × E) : E →L[ℝ] ℝ :=
    fderiv ℝ (fun z ↦ P.f p.1 z (g i p.1)) (x_star p.1 + p.2)
  have hΦ_i_c : ∀ i, ContinuousOn (Φ_i i) (K_i i) := fun i ↦ by
    have hmap : ContinuousOn (fun p : ℝ × E ↦ (p.1, x_star p.1 + p.2, g i p.1)) (K_i i) :=
      continuous_fst.continuousOn.prodMk
        (((hx_cont.comp (continuous_fst.continuousOn (s := K_i i))
            fun _ hp ↦ hs_sub i hp.1).add continuous_snd.continuousOn).prodMk
          ((hg_cont i).comp (continuous_fst.continuousOn (s := K_i i)) fun _ hp ↦ hp.1))
    exact hfx_cont.comp hmap fun p hp ↦ ⟨hs_sub i hp.1, by
      rw [add_sub_cancel_left]
      exact (mem_closedBall_zero_iff.mp hp.2).trans_lt hγ⟩
  have hM_i : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K_i i, ‖Φ_i i p‖ ≤ M := fun i ↦ by
    obtain ⟨B, hB⟩ := ((hK_i_c i).image_of_continuousOn
      (continuous_norm.comp_continuousOn (hΦ_i_c i))).bddAbove
    exact ⟨max 0 B, le_max_left _ _, fun p hp ↦ (hB ⟨p, hp, rfl⟩).trans (le_max_right _ _)⟩
  choose M_i hM_i0 hM_i_bd using hM_i
  let M_fx : ℝ := Finset.univ.sup' Finset.univ_nonempty M_i
  have hM_fx0 : 0 ≤ M_fx := (hM_i0 0).trans (Finset.le_sup' M_i (Finset.mem_univ 0))
  have hfx_bd : ∀ t ∈ Icc P.t₀ P.t₁,
      ‖fderiv ℝ (fun z ↦ P.f t z (u_star t)) (x_star t)‖ ≤ M_fx := by
    intro t ht
    rcases ht.2.eq_or_lt with rfl | htb
    · have hm : (P.t₁, (0 : E)) ∈ K_i (Fin.last N) :=
        ⟨by simpa [Fin.succ_last, hslast] using
          right_mem_Icc.mpr (hs_mono (Fin.castSucc_lt_succ (i := Fin.last N))).le,
          Metric.mem_closedBall_self hγ₀.le⟩
      have h1 := (hM_i_bd (Fin.last N) _ hm).trans (Finset.le_sup' M_i (Finset.mem_univ _))
      dsimp only [Φ_i] at h1
      rwa [add_zero, hgb] at h1
    · obtain ⟨i, hi⟩ := exists_mem_Ico_of_sorted hs0 hslast ⟨ht.1, htb⟩
      have hm : (t, (0 : E)) ∈ K_i i := ⟨Ico_subset_Icc_self hi, Metric.mem_closedBall_self hγ₀.le⟩
      have h1 := (hM_i_bd i _ hm).trans (Finset.le_sup' M_i (Finset.mem_univ i))
      dsimp only [Φ_i] at h1
      rwa [add_zero, hg_eq i hi] at h1
  obtain ⟨My₀, hMy₀⟩ :=
    (isCompact_Icc.image_of_continuousOn (continuous_norm.comp_continuousOn hy_cont)).bddAbove
  let My : ℝ := max 0 My₀
  have hMy0 : 0 ≤ My := le_max_left _ _
  have hy_bd : ∀ t ∈ Icc τ P.t₁, ‖y t‖ ≤ My :=
    fun t ht ↦ (hMy₀ ⟨t, ht, rfl⟩).trans (le_max_right _ _)
  have hlen : 0 < P.t₁ - τ := sub_pos.mpr hτ_oo.2
  have hpc_grad : IsPiecewiseContinuousOn
      (fun t ↦ ⟪gradient (fun z ↦ P.f t z (u_star t)) (x_star t), y t⟫_ℝ) τ P.t₁ := by
    have hfx_pc : IsPiecewiseContinuousOn
        (fun t ↦ fderiv ℝ (fun z ↦ P.f t z (u_star t)) (x_star t)) P.t₀ P.t₁ :=
      isPiecewiseContinuousOn_comp_strip ht01.le hfx_cont hx_cont
        (fun _ _ ↦ by simpa using hγ_pos) hu_pc
    have hgrad_pc : IsPiecewiseContinuousOn
        (fun t ↦ gradient (fun z ↦ P.f t z (u_star t)) (x_star t)) P.t₀ P.t₁ := by
      refine (hfx_pc.comp_continuous (InnerProductSpace.toDual ℝ E).symm.continuous).congr
        fun t ht ↦ ?_
      have hdf := (hdiff t ht (x_star t) (by simpa using hγ_pos) (u_star t)).1
      apply (InnerProductSpace.toDual ℝ E).injective
      rw [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
      exact (hasGradientAt_iff_hasFDerivAt.mp hdf.hasGradientAt).fderiv.symm
    exact ((hgrad_pc.mono_left hτ_oo.1.le).prodMk
      (isPiecewiseContinuousOn_of_continuousOn hy_cont)).comp_continuous continuous_inner
  have hint_rhs : IntervalIntegrable
      (fun t ↦ ⟪gradient (fun z ↦ P.f t z (u_star t)) (x_star t), y t⟫_ℝ) volume τ P.t₁ :=
    hpc_grad.intervalIntegrable hτ_oo.2.le
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ε₁ : ℝ := (ε / 3) / ((My + 1) * (P.t₁ - τ))
  let ε₂ : ℝ := (ε / 3) / ((M_fx + 1) * (P.t₁ - τ))
  have hε₁ : 0 < ε₁ := by positivity
  have hε₂ : 0 < ε₂ := by positivity
  have hδ_i : ∀ i : Fin (N + 1), ∃ δ > 0,
      ∀ p ∈ K_i i, ∀ q ∈ K_i i, dist p q < δ → ‖Φ_i i p - Φ_i i q‖ < ε₁ := fun i ↦ by
    obtain ⟨δ, hδ, hosc⟩ := Metric.uniformContinuousOn_iff.mp
      ((hK_i_c i).uniformContinuousOn_of_continuous (hΦ_i_c i)) ε₁ hε₁
    exact ⟨δ, hδ, fun p hp q hq hd ↦ by rw [← dist_eq_norm]; exact hosc p hp q hq hd⟩
  choose δ_i hδ_i0 hδ_i_bd using hδ_i
  let δ : ℝ := min γ₀ (Finset.univ.inf' Finset.univ_nonempty δ_i)
  have hδ : 0 < δ := lt_min hγ₀ ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hδ_i0 i)
  filter_upwards [Ioo_mem_nhdsGT hlam₀,
    (Metric.tendstoUniformlyOn_iff.mp hunif_x) δ hδ,
    (Metric.tendstoUniformlyOn_iff.mp hunif_y) (min 1 ε₂) (lt_min one_pos hε₂)] with
    lam hlam hnear_x hnear_y
  have hx_lam_sub : ∀ t ∈ Icc τ P.t₁, Icc τ P.t₁ ⊆ Icc P.t₀ P.t₁ :=
    fun _ _ _ hr ↦ ⟨hτ_oo.1.le.trans hr.1, hr.2⟩
  have hsub_τ : Icc τ P.t₁ ⊆ Icc P.t₀ P.t₁ := fun _ hr ↦ ⟨hτ_oo.1.le.trans hr.1, hr.2⟩
  have hfl_int : IntervalIntegrable (fun t ↦ P.f t (x_lam lam t) (u_star t)) volume τ P.t₁ := by
    have hpc := isPiecewiseContinuousOn_comp_strip ht01.le hf_cont (hx_lam_c lam hlam)
      (fun t ht ↦ (hx_lam_bd lam hlam t ht).trans_lt hγ) hu_pc
    exact (hpc.mono_left hτ_oo.1.le).intervalIntegrable hτ_oo.2.le
  have hfs_int : IntervalIntegrable (fun t ↦ P.f t (x_star t) (u_star t)) volume τ P.t₁ := by
    have hpc := isPiecewiseContinuousOn_comp_strip ht01.le hf_cont hx_cont
      (fun _ _ ↦ by simpa using hγ_pos) hu_pc
    exact (hpc.mono_left hτ_oo.1.le).intervalIntegrable hτ_oo.2.le
  have hsmul_int : IntervalIntegrable
      (fun t ↦ lam⁻¹ • (P.f t (x_lam lam t) (u_star t) - P.f t (x_star t) (u_star t)))
      volume τ P.t₁ :=
    (hfl_int.sub hfs_int).smul lam⁻¹
  have hrew_int :
      (lam⁻¹ * ∫ t in τ..P.t₁, (P.f t (x_lam lam t) (u_star t) - P.f t (x_star t) (u_star t))) -
        ∫ t in τ..P.t₁, ⟪gradient (fun z ↦ P.f t z (u_star t)) (x_star t), y t⟫_ℝ =
      ∫ t in τ..P.t₁,
        (lam⁻¹ • (P.f t (x_lam lam t) (u_star t) - P.f t (x_star t) (u_star t)) -
          ⟪gradient (fun z ↦ P.f t z (u_star t)) (x_star t), y t⟫_ℝ) := by
    rw [← smul_eq_mul,
      ← intervalIntegral.integral_smul (r := lam⁻¹)
        (f := fun t ↦ P.f t (x_lam lam t) (u_star t) - P.f t (x_star t) (u_star t)),
      ← intervalIntegral.integral_sub hsmul_int hint_rhs]
  rw [dist_eq_norm, Real.norm_eq_abs, hrew_int]
  have hbound : ‖∫ t in τ..P.t₁,
      (lam⁻¹ • (P.f t (x_lam lam t) (u_star t) - P.f t (x_star t) (u_star t)) -
        ⟪gradient (fun z ↦ P.f t z (u_star t)) (x_star t), y t⟫_ℝ)‖ ≤
      (ε₁ * (My + 1) + M_fx * ε₂) * |P.t₁ - τ| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [uIoc_of_le hτ_oo.2.le] at ht
    have ht_τ : t ∈ Icc τ P.t₁ := Ioc_subset_Icc_self ht
    have ht_cc : t ∈ Icc P.t₀ P.t₁ := hsub_τ ht_τ
    have hnx : ‖x_lam lam t - x_star t‖ < δ := by
      rw [← dist_eq_norm, dist_comm]; exact hnear_x t ht_cc
    have hny : ‖lam⁻¹ • (x_lam lam t - x_star t) - y t‖ < min 1 ε₂ := by
      rw [← dist_eq_norm, dist_comm]; exact hnear_y t ht_τ
    have hny_bd : ‖lam⁻¹ • (x_lam lam t - x_star t)‖ ≤ My + 1 := by
      calc ‖lam⁻¹ • (x_lam lam t - x_star t)‖
          ≤ ‖lam⁻¹ • (x_lam lam t - x_star t) - y t‖ + ‖y t‖ := norm_le_norm_sub_add _ _
        _ ≤ 1 + My := add_le_add (hny.le.trans (min_le_left _ _)) (hy_bd t ht_τ)
        _ = My + 1 := add_comm _ _
    have hmvt : ‖P.f t (x_lam lam t) (u_star t) - P.f t (x_star t) (u_star t) -
        fderiv ℝ (fun z ↦ P.f t z (u_star t)) (x_star t) (x_lam lam t - x_star t)‖ ≤
        ε₁ * ‖x_lam lam t - x_star t‖ := by
      refine (convex_closedBall (x_star t)
          ‖x_lam lam t - x_star t‖).norm_image_sub_le_of_norm_fderiv_le'
        (f := fun z ↦ P.f t z (u_star t))
        (φ := fderiv ℝ (fun z ↦ P.f t z (u_star t)) (x_star t)) (C := ε₁)
        (fun z hz ↦ (hdiff t ht_cc z
          (((by simpa [Metric.mem_closedBall, dist_eq_norm] using hz :
              ‖z - x_star t‖ ≤ _).trans_lt (hnx.trans_le (min_le_left _ _))).trans hγ)
          (u_star t)).1)
        (fun z hz ↦ ?_) (Metric.mem_closedBall_self (norm_nonneg _))
        (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]))
      have hhz : ‖z - x_star t‖ < δ :=
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz : ‖z - x_star t‖ ≤ _).trans_lt hnx
      have hhz_γ₀ : z - x_star t ∈ Metric.closedBall (0 : E) γ₀ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (hhz.trans_le (min_le_left _ _)).le
      have h0_cb : (0 : E) ∈ Metric.closedBall (0 : E) γ₀ := Metric.mem_closedBall_self hγ₀.le
      rcases ht_cc.2.eq_or_lt with hteq | htb
      · have hp1 : (t, z - x_star t) ∈ K_i (Fin.last N) :=
          ⟨by simpa [Fin.succ_last, hslast, hteq] using
            right_mem_Icc.mpr (hs_mono (Fin.castSucc_lt_succ (i := Fin.last N))).le, hhz_γ₀⟩
        have hp2 : (t, (0 : E)) ∈ K_i (Fin.last N) := ⟨hp1.1, h0_cb⟩
        have hdp : dist (t, z - x_star t) (t, (0 : E)) < δ_i (Fin.last N) := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa using hδ_i0 _,
            by simpa [dist_zero_right] using hhz.trans_le ((min_le_right _ _).trans
              (Finset.inf'_le δ_i (Finset.mem_univ _)))⟩
        have hosc := hδ_i_bd (Fin.last N) _ hp1 _ hp2 hdp
        dsimp only [Φ_i] at hosc
        rw [hteq, hgb, add_sub_cancel, add_zero] at hosc
        exact (hteq ▸ hosc).le
      · obtain ⟨i, hi⟩ := exists_mem_Ico_of_sorted hs0 hslast ⟨ht_cc.1, htb⟩
        have hp1 : (t, z - x_star t) ∈ K_i i := ⟨Ico_subset_Icc_self hi, hhz_γ₀⟩
        have hp2 : (t, (0 : E)) ∈ K_i i := ⟨Ico_subset_Icc_self hi, h0_cb⟩
        have hdp : dist (t, z - x_star t) (t, (0 : E)) < δ_i i := by
          rw [Prod.dist_eq, max_lt_iff]
          exact ⟨by simpa using hδ_i0 i,
            by simpa [dist_zero_right] using hhz.trans_le ((min_le_right _ _).trans
              (Finset.inf'_le δ_i (Finset.mem_univ i)))⟩
        have hosc := hδ_i_bd i _ hp1 _ hp2 hdp
        dsimp only [Φ_i] at hosc
        rw [hg_eq i hi, add_sub_cancel, add_zero] at hosc
        exact hosc.le
    have hdf_eq : ⟪gradient (fun z ↦ P.f t z (u_star t)) (x_star t), y t⟫_ℝ =
        fderiv ℝ (fun z ↦ P.f t z (u_star t)) (x_star t) (y t) := by
      have hdf := (hdiff t ht_cc (x_star t) (by simpa using hγ_pos) (u_star t)).1
      rw [← InnerProductSpace.toDual_apply_apply]
      congr 1
      exact (hasGradientAt_iff_hasFDerivAt.mp hdf.hasGradientAt).unique hdf.hasFDerivAt
    rw [hdf_eq, smul_eq_mul]
    have hsplit : lam⁻¹ * (P.f t (x_lam lam t) (u_star t) - P.f t (x_star t) (u_star t)) -
        fderiv ℝ (fun z ↦ P.f t z (u_star t)) (x_star t) (y t) =
        lam⁻¹ * ((P.f t (x_lam lam t) (u_star t) - P.f t (x_star t) (u_star t)) -
          fderiv ℝ (fun z ↦ P.f t z (u_star t)) (x_star t) (x_lam lam t - x_star t)) +
          fderiv ℝ (fun z ↦ P.f t z (u_star t)) (x_star t)
            (lam⁻¹ • (x_lam lam t - x_star t) - y t) := by
      have h_lin : fderiv ℝ (fun z ↦ P.f t z (u_star t)) (x_star t)
            (lam⁻¹ • (x_lam lam t - x_star t) - y t) =
          lam⁻¹ * fderiv ℝ (fun z ↦ P.f t z (u_star t)) (x_star t) (x_lam lam t - x_star t) -
            fderiv ℝ (fun z ↦ P.f t z (u_star t)) (x_star t) (y t) := by
        rw [map_sub, map_smul, smul_eq_mul]
      rw [h_lin]; ring
    rw [hsplit]
    have hterm1 : ‖lam⁻¹ * ((P.f t (x_lam lam t) (u_star t) - P.f t (x_star t) (u_star t)) -
        fderiv ℝ (fun z ↦ P.f t z (u_star t)) (x_star t) (x_lam lam t - x_star t))‖ ≤
        ε₁ * (My + 1) := by
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam.1)]
      calc lam⁻¹ * ‖P.f t (x_lam lam t) (u_star t) - P.f t (x_star t) (u_star t) -
            fderiv ℝ (fun z ↦ P.f t z (u_star t)) (x_star t) (x_lam lam t - x_star t)‖
          ≤ lam⁻¹ * (ε₁ * ‖x_lam lam t - x_star t‖) :=
            mul_le_mul_of_nonneg_left hmvt (inv_nonneg.mpr hlam.1.le)
        _ = ε₁ * ‖lam⁻¹ • (x_lam lam t - x_star t)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam.1)]; ring
        _ ≤ ε₁ * (My + 1) := mul_le_mul_of_nonneg_left hny_bd hε₁.le
    have hterm2 : ‖fderiv ℝ (fun z ↦ P.f t z (u_star t)) (x_star t)
        (lam⁻¹ • (x_lam lam t - x_star t) - y t)‖ ≤ M_fx * ε₂ := by
      calc ‖fderiv ℝ (fun z ↦ P.f t z (u_star t)) (x_star t)
            (lam⁻¹ • (x_lam lam t - x_star t) - y t)‖
          ≤ ‖fderiv ℝ (fun z ↦ P.f t z (u_star t)) (x_star t)‖ *
              ‖lam⁻¹ • (x_lam lam t - x_star t) - y t‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ M_fx * ε₂ :=
            mul_le_mul (hfx_bd t ht_cc) (hny.le.trans (min_le_right _ _)) (norm_nonneg _) hM_fx0
    exact (norm_add_le _ _).trans (add_le_add hterm1 hterm2)
  rw [← Real.norm_eq_abs]
  refine hbound.trans_lt ?_
  rw [abs_of_pos hlen]
  calc (ε₁ * (My + 1) + M_fx * ε₂) * (P.t₁ - τ)
      = (ε / 3) + (M_fx / (M_fx + 1)) * (ε / 3) := by
        dsimp [ε₁, ε₂]; field_simp [hlen.ne', (by positivity : My + 1 ≠ 0),
          (by positivity : M_fx + 1 ≠ 0)]
    _ ≤ (ε / 3) + 1 * (ε / 3) := by
        gcongr
        exact (div_le_one (by positivity)).mpr (by linarith)
    _ < ε := by linarith

end VolterraNeedleHelpers

section VolterraNeedleAndPMP

/-- **Needle variation existence and linearized sensitivity for Volterra integral control**
(`5-4-Beweis.tex:25-92`): outside a finite set `F ⊆ (t₀, t₁)` of control jump points, for every
`τ ∈ (t₀, t₁) \ F` and `v ∈ P.U`, the needle control `volterraNeedleControl u_* τ v λ` generates
for small `λ > 0` an admissible trajectory `x_λ` converging uniformly to `x_*` on `[t₀, t₁]`,
whose difference quotient `(x_λ - x_*) / λ` converges uniformly on `[τ, t₁]` to the continuous
solution `y` of the linearized Volterra equation
`y(t) = (φ(t, τ, x_*(τ), v) - φ(t, τ, x_*(τ), u_*(τ))) + ∫_τ^t φ_x(t, s, x_*(s), u_*(s)) y(s) ds`,
together with the marginal objective limit. -/
theorem exists_volterra_needle_variation {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [ProperSpace E] [TopologicalSpace X]
    {P : VolterraControlProblem E X} {x_star : ℝ → E} {u_star : ℝ → X} {γ : ℝ}
    (hadm : P.IsAdmissible x_star u_star) (hreg : P.IsLipRegularWith x_star γ) :
    ∃ F : Finset ℝ, (F : Set ℝ) ⊆ Ioo P.t₀ P.t₁ ∧
      ∀ τ ∈ Ioo P.t₀ P.t₁ \ (F : Set ℝ), ∀ v ∈ P.U,
        ∃ (lam₀ : ℝ) (x_lam : ℝ → ℝ → E) (y : ℝ → E),
          0 < lam₀ ∧ ContinuousOn y (Icc τ P.t₁) ∧
          (∀ t ∈ Icc τ P.t₁, y t =
            (P.φ t τ (x_star τ) v - P.φ t τ (x_star τ) (u_star τ)) +
            ∫ s in τ..t, fderiv ℝ (fun z ↦ P.φ t s z (u_star s)) (x_star s) (y s)) ∧
          (∀ lam ∈ Ioo 0 lam₀,
            P.IsAdmissible (x_lam lam) (volterraNeedleControl u_star τ v lam) ∧
            (∀ t ∈ Icc P.t₀ (τ - lam), x_lam lam t = x_star t) ∧
            (∀ t ∈ Icc P.t₀ P.t₁, ‖x_lam lam t - x_star t‖ < γ)) ∧
          TendstoUniformlyOn x_lam x_star (𝓝[>] 0) (Icc P.t₀ P.t₁) ∧
          TendstoUniformlyOn (fun lam t ↦ lam⁻¹ • (x_lam lam t - x_star t)) y
            (𝓝[>] 0) (Icc τ P.t₁) ∧
          Tendsto (fun lam ↦ (P.objective (x_lam lam) (volterraNeedleControl u_star τ v lam) -
              P.objective x_star u_star) / lam) (𝓝[>] 0)
            (𝓝 (P.f τ (x_star τ) v - P.f τ (x_star τ) (u_star τ) +
              (∫ t in τ..P.t₁, ⟪gradient (fun z ↦ P.f t z (u_star t)) (x_star t), y t⟫_ℝ) +
              ⟪gradient P.S (x_star P.t₁), y P.t₁⟫_ℝ)) := by
  obtain ⟨ht, hx_cont, hu_pc, hu_mem, hx_int⟩ := (P.isAdmissible_iff _ _).mp hadm
  obtain ⟨hγ, hf_cont, hφ_cont, hdiff, _, _, hS_c1⟩ := (P.isLipRegularWith_iff _ _).mp hreg
  let γ₀ : ℝ := γ / 2
  have hγ₀ : 0 < γ₀ := half_pos hγ
  have hγ_lt : γ₀ < γ := half_lt_self hγ
  obtain ⟨S_u, hS_u, hc_u, _⟩ := id hu_pc
  refine ⟨S_u, hS_u, fun τ hτ v hv ↦ ?_⟩
  have hτ_oo : τ ∈ Ioo P.t₀ P.t₁ := hτ.1
  have hτ_cc : τ ∈ Icc P.t₀ P.t₁ := Ioo_subset_Icc_self hτ_oo
  obtain ⟨η₁, hη₁, hball_free⟩ := Metric.isOpen_iff.mp
    (isOpen_Ioo.sdiff S_u.finite_toSet.isClosed) τ hτ
  let η₀ : ℝ := η₁ / 2
  have hη₀ : 0 < η₀ := half_pos hη₁
  have hfree_η (s : ℝ) (hs : s ∈ Icc (τ - η₀) τ) :
      s ∈ Ioo P.t₀ P.t₁ \ (S_u : Set ℝ) := by
    have hd : dist s τ < η₁ := by
      rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]
      have hη₀_lt : η₀ < η₁ := by dsimp [η₀]; linarith
      linarith [hs.1]
    exact hball_free hd
  have hsub_η : Icc (τ - η₀) τ ⊆ Icc P.t₀ P.t₁ :=
    fun s hs ↦ Ioo_subset_Icc_self (hfree_η s hs).1
  have hu_cont_η : ContinuousOn u_star (Icc (τ - η₀) τ) := fun s hs ↦ by
    have hsf := hfree_η s hs
    exact ((hc_u s ⟨Ioo_subset_Icc_self hsf.1, hsf.2⟩).continuousAt
      (Icc_mem_nhds hsf.1.1 hsf.1.2)).continuousWithinAt
  obtain ⟨L_v, hLv, M_v, hMv, hVol_v⟩ := volterra_lip_uniformC1 ht hγ₀ hγ_lt hx_cont hreg
    (isPiecewiseContinuousOn_of_continuousOn (f := fun _ ↦ v) continuousOn_const)
  obtain ⟨L_s, _, M_s, hMs, hVol_s⟩ := volterra_lip_uniformC1 ht hγ₀ hγ_lt hx_cont hreg hu_pc
  let π : ℝ → ℝ := fun s ↦ (Set.projIcc P.t₀ P.t₁ ht.le s : ℝ)
  let x_ext : ℝ → E := fun s ↦ x_star (π s)
  let u_ext : ℝ → X := fun s ↦ if s < P.t₁ then u_star s else u_star P.t₁
  obtain ⟨_, _, _, _, hVol_ext⟩ := volterra_lip_uniformC1_ext ht hγ₀ hγ_lt hx_cont hreg hu_pc
  have hπ_eq : ∀ s ∈ Icc P.t₀ P.t₁, π s = s := fun s hs ↦
    congrArg Subtype.val (Set.projIcc_of_mem ht.le hs)
  have hu_ext_eq : ∀ s ∈ Icc P.t₀ P.t₁, u_ext s = u_star s := fun s hs ↦ by
    rcases hs.2.eq_or_lt with rfl | hlt
    · simp [u_ext]
    · simp [u_ext, hlt]
  have hx_ext_eq : ∀ s ∈ Icc P.t₀ P.t₁, x_ext s = x_star s := fun s hs ↦ by
    dsimp [x_ext]; rw [hπ_eq s hs]
  let ζ₀_fun : ℝ → E := fun t ↦ P.x₀ + ∫ s in P.t₀..τ, P.φ t s (x_star s) (u_star s)
  have hζ₀_cont : ContinuousOn ζ₀_fun (Icc τ P.t₁) :=
    continuousOn_const.add (hVol_s.1.continuousOn_fixedIntegral hτ_oo.1.le
      (Icc_subset_Icc_right hτ_oo.2.le) (hx_cont.mono (Icc_subset_Icc_right hτ_oo.2.le))
      fun t ht' s hs' ↦ ⟨⟨hτ_oo.1.le.trans ht'.1, ht'.2⟩, ⟨hs'.1, hs'.2.trans hτ_oo.2.le⟩,
        by simp [hγ₀.le]⟩)
  let ζ₀ : C(Icc τ P.t₁, E) :=
    ⟨fun t ↦ ζ₀_fun t.1, continuousOn_iff_continuous_domRestrict.mp hζ₀_cont⟩
  have hsol₀_ext : ∀ t : Icc τ P.t₁, x_star t.1 = ζ₀ t +
      ∫ s in τ..t.1, P.φ (π t.1) (π s) (x_star s) (u_ext s) := by
    intro t
    have hcongr : ∫ s in τ..t.1, P.φ (π t.1) (π s) (x_star s) (u_ext s) =
        ∫ s in τ..t.1, P.φ t.1 s (x_star s) (u_star s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_τ : s ∈ Icc τ P.t₁ := uIcc_subset_Icc (left_mem_Icc.mpr hτ_oo.2.le) t.2 hs
      have hs_cc : s ∈ Icc P.t₀ P.t₁ := ⟨hτ_oo.1.le.trans hs_τ.1, hs_τ.2⟩
      have ht_cc : t.1 ∈ Icc P.t₀ P.t₁ := ⟨hτ_oo.1.le.trans t.2.1, t.2.2⟩
      rw [hπ_eq t.1 ht_cc, hπ_eq s hs_cc, hu_ext_eq s hs_cc]
    rw [hcongr]
    have h1 := hVol_s.1.intervalIntegrable_comp_of_prod hτ_oo.1.le
      (Icc_subset_Icc_right hτ_oo.2.le) (hx_cont.mono (Icc_subset_Icc_right hτ_oo.2.le))
      (fun r hr s hs ↦ ⟨⟨hτ_oo.1.le.trans hr.1, hr.2⟩, ⟨hs.1, hs.2.trans hτ_oo.2.le⟩,
        by simp [hγ₀.le]⟩) t.2
    have h2 : IntervalIntegrable (fun s ↦ P.φ t.1 s (x_star s) (u_star s)) volume τ t.1 := by
      have hsub_t : Icc τ t.1 ⊆ Icc P.t₀ P.t₁ :=
        fun _ hs ↦ ⟨hτ_oo.1.le.trans hs.1, hs.2.trans t.2.2⟩
      exact hVol_s.1.intervalIntegrable_comp_of_prod t.2.1 hsub_t (hx_cont.mono hsub_t)
        (fun r hr s hs ↦ ⟨⟨hτ_oo.1.le.trans hr.1, hr.2⟩, hsub_t hs, by simp [hγ₀.le]⟩) t.2
    rw [hx_int t.1 ⟨hτ_oo.1.le.trans t.2.1, t.2.2⟩,
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
    change P.x₀ + _ = ζ₀_fun t.1 + _
    dsimp [ζ₀_fun]; abel
  have hx_ext_oo : ContinuousOn x_ext (Ioo P.t₀ (P.t₁ + 1)) :=
    (hx_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun s ↦ (Set.projIcc P.t₀ P.t₁ ht.le s).2).continuousOn
  have hx₀_int : ∀ t ∈ Icc τ P.t₁, ∀ s ∈ Icc τ P.t₁,
      (t, s, x_star s) ∈ interior (volterraStripS x_ext P.t₀ (P.t₁ + 1) γ₀) := by
    intro t ht_m s hs_m
    refine volterraOpenStripS_subset_interior hx_ext_oo ?_
    have ht_oo : t ∈ Ioo P.t₀ (P.t₁ + 1) :=
      ⟨hτ_oo.1.trans_le ht_m.1, ht_m.2.trans_lt (lt_add_one _)⟩
    have hs_oo : s ∈ Ioo P.t₀ (P.t₁ + 1) :=
      ⟨hτ_oo.1.trans_le hs_m.1, hs_m.2.trans_lt (lt_add_one _)⟩
    rw [mem_volterraOpenStripS_iff, hx_ext_eq s ⟨hτ_oo.1.le.trans hs_m.1, hs_m.2⟩]
    exact ⟨ht_oo, hs_oo, by simp [hγ₀]⟩
  obtain ⟨W, Ψ, hW_open, hζ₀W, hΨ_c1, hΨ₀, hΨ_R, hΨ_sol, _, hΨ_var⟩ :=
    contDiffAt_volterra_forcing_solution_of_interior hVol_ext hτ_oo.2
      (Icc_subset_Icc hτ_oo.1.le (by linarith))
      (hx_cont.mono (Icc_subset_Icc_left hτ_oo.1.le)) hx₀_int hsol₀_ext
  have hy₀_cont : ContinuousOn
      (fun t ↦ P.φ t τ (x_star τ) v - P.φ t τ (x_star τ) (u_star τ)) (Icc τ P.t₁) := by
    have hc₁ : ContinuousOn (fun t ↦ P.φ t τ (x_star τ) v) (Icc τ P.t₁) :=
      hφ_cont.comp (continuous_id.continuousOn.prodMk
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (τ, x_star τ, v)) _))
        fun t ht_m ↦ ⟨⟨hτ_oo.1.le.trans ht_m.1, ht_m.2⟩, hτ_cc, by simpa using hγ⟩
    have hc₂ : ContinuousOn (fun t ↦ P.φ t τ (x_star τ) (u_star τ)) (Icc τ P.t₁) :=
      hφ_cont.comp (continuous_id.continuousOn.prodMk
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (τ, x_star τ, u_star τ)) _))
        fun t ht_m ↦ ⟨⟨hτ_oo.1.le.trans ht_m.1, ht_m.2⟩, hτ_cc, by simpa using hγ⟩
    exact hc₁.sub hc₂
  let y₀ : C(Icc τ P.t₁, E) :=
    ⟨fun t ↦ P.φ t.1 τ (x_star τ) v - P.φ t.1 τ (x_star τ) (u_star τ),
      continuousOn_iff_continuous_domRestrict.mp hy₀_cont⟩
  let y_C : C(Icc τ P.t₁, E) := fderiv ℝ Ψ ζ₀ y₀
  let y : ℝ → E := Set.IccExtend hτ_oo.2.le y_C
  have hy_cont : ContinuousOn y (Icc τ P.t₁) := y_C.continuous.Icc_extend'.continuousOn
  have hy_eq : ∀ t ∈ Icc τ P.t₁, y t =
      (P.φ t τ (x_star τ) v - P.φ t τ (x_star τ) (u_star τ)) +
      ∫ s in τ..t, fderiv ℝ (fun z ↦ P.φ t s z (u_star s)) (x_star s) (y s) := by
    intro t ht_m
    have hvar := (hΨ_var y₀).2.1 ⟨t, ht_m⟩
    have hy_t : y t = y_C ⟨t, ht_m⟩ := Set.IccExtend_of_mem hτ_oo.2.le y_C ht_m
    have ht_cc : t ∈ Icc P.t₀ P.t₁ := ⟨hτ_oo.1.le.trans ht_m.1, ht_m.2⟩
    have hcongr : ∫ s in τ..t,
        fderiv ℝ (fun z ↦ P.φ (π t) (π s) z (u_ext s)) (x_star s)
          (Set.IccExtend hτ_oo.2.le y_C s) =
        ∫ s in τ..t, fderiv ℝ (fun z ↦ P.φ t s z (u_star s)) (x_star s) (y s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs_τ : s ∈ Icc τ P.t₁ := uIcc_subset_Icc (left_mem_Icc.mpr hτ_oo.2.le) ht_m hs
      have hs_cc : s ∈ Icc P.t₀ P.t₁ := ⟨hτ_oo.1.le.trans hs_τ.1, hs_τ.2⟩
      rw [hπ_eq t ht_cc, hπ_eq s hs_cc, hu_ext_eq s hs_cc]
    rw [hy_t, hvar, hcongr]
    rfl
  let K : ℝ := M_s + M_v
  have hK : 0 < K := add_pos hMs hMv
  obtain ⟨rW, hrW, hW_ball⟩ := Metric.isOpen_iff.mp hW_open ζ₀ hζ₀W
  let lam₀ : ℝ := min (min η₀ (1 / (2 * L_v))) (min (γ₀ / (2 * K)) (rW / (2 * K)))
  have hlam₀ : 0 < lam₀ := lt_min (lt_min hη₀ (by positivity))
    (lt_min (div_pos hγ₀ (by positivity)) (div_pos hrW (by positivity)))
  classical
  have hex_w (lam : ℝ) (hlam : lam ∈ Ioo 0 lam₀) :
      ∃ w : ℝ → E, ContinuousOn w (Icc (τ - lam) τ) ∧
        (∀ t ∈ Icc (τ - lam) τ, ‖w t - x_star t‖ ≤ K * lam) ∧
        (∀ t ∈ Icc (τ - lam) τ,
          w t = (P.x₀ + ∫ s in P.t₀..(τ - lam), P.φ t s (x_star s) (u_star s)) +
            ∫ s in (τ - lam)..t, P.φ t s (w s) v) := by
    have hlam_η : lam < η₀ := hlam.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hlo_t₀ : P.t₀ < τ - lam := (hfree_η (τ - lam) ⟨by linarith, by linarith [hlam.1]⟩).1.1
    have hsub : Icc (τ - lam) τ ⊆ Icc P.t₀ P.t₁ :=
      fun s hs ↦ ⟨hlo_t₀.le.trans hs.1, hs.2.trans hτ_oo.2.le⟩
    have hsub_l : Icc P.t₀ (τ - lam) ⊆ Icc P.t₀ P.t₁ :=
      Icc_subset_Icc_right (by linarith [hlam.1, hτ_oo.2])
    let ξ : ℝ → E := fun t ↦ P.x₀ + ∫ s in P.t₀..(τ - lam), P.φ t s (x_star s) (u_star s)
    have hξ_cont : ContinuousOn ξ (Icc (τ - lam) τ) :=
      continuousOn_const.add (hVol_s.1.continuousOn_fixedIntegral hlo_t₀.le hsub_l
        (hx_cont.mono hsub_l) fun t ht' s hs' ↦
          ⟨hsub ht', hsub_l hs', by simp [hγ₀.le]⟩)
    have hrad : max ((τ - lam) - (τ - lam)) (τ - (τ - lam)) = lam := by simp [hlam.1.le]
    have hKL : K * lam < γ₀ := by
      have h1 : lam < γ₀ / (2 * K) := hlam.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      calc K * lam < K * (γ₀ / (2 * K)) := mul_lt_mul_of_pos_left h1 hK
        _ = γ₀ / 2 := by field_simp [hK.ne']
        _ < γ₀ := half_lt_self hγ₀
    have hq : max ((τ - lam) - (τ - lam)) (τ - (τ - lam)) * L_v < 1 := by
      rw [hrad]
      have h1 : lam < 1 / (2 * L_v) := hlam.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      calc lam * L_v < (1 / (2 * L_v)) * L_v := mul_lt_mul_of_pos_right h1 hLv
        _ = 1 / 2 := by field_simp [hLv.ne']
        _ < 1 := by norm_num
    have hmap (t : ℝ) (ht_m : t ∈ Icc (τ - lam) τ) :
        ‖ξ t - x_star t‖ + max ((τ - lam) - (τ - lam)) (τ - (τ - lam)) * M_v ≤ K * lam := by
      rw [hrad]
      have ht_cc : t ∈ Icc P.t₀ P.t₁ := hsub ht_m
      have hsub_m : Icc (τ - lam) t ⊆ Icc P.t₀ P.t₁ := fun _ hs ↦ hsub ⟨hs.1, hs.2.trans ht_m.2⟩
      have h1 := hVol_s.1.intervalIntegrable_comp_of_prod hlo_t₀.le hsub_l
        (hx_cont.mono hsub_l) (fun r hr s hs ↦ ⟨hsub hr, hsub_l hs, by simp [hγ₀.le]⟩) ht_m
      have h2 := hVol_s.1.intervalIntegrable_comp_of_prod ht_m.1 hsub_m
        (hx_cont.mono hsub_m) (fun r hr s hs ↦ ⟨hsub hr, hsub_m hs, by simp [hγ₀.le]⟩) ht_m
      have hx_star_t := hx_int t ht_cc
      rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2] at hx_star_t
      have hdiff : ξ t - x_star t = -∫ s in (τ - lam)..t, P.φ t s (x_star s) (u_star s) := by
        dsimp [ξ]; rw [hx_star_t]; abel
      have hbd : ‖ξ t - x_star t‖ ≤ M_s * |t - (τ - lam)| := by
        rw [hdiff, norm_neg]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        have hs_m : s ∈ Icc (τ - lam) t := uIcc_of_le ht_m.1 ▸ uIoc_subset_uIcc hs
        exact hVol_s.1.norm_le ⟨ht_cc, hsub_m hs_m, by simp [hγ₀.le]⟩
      have hlen : |t - (τ - lam)| ≤ lam := by
        rw [abs_of_nonneg (sub_nonneg.mpr ht_m.1)]; linarith [ht_m.2]
      calc ‖ξ t - x_star t‖ + lam * M_v
          ≤ M_s * |t - (τ - lam)| + lam * M_v := add_le_add hbd le_rfl
        _ ≤ M_s * lam + lam * M_v := add_le_add (mul_le_mul_of_nonneg_left hlen hMs.le) le_rfl
        _ = K * lam := by dsimp [K]; ring
    have hR_w : ∀ t ∈ Icc (τ - lam) τ, ∀ s ∈ Icc (τ - lam) τ, ∀ z : E,
        ‖z - x_star s‖ ≤ K * lam → (t, s, z) ∈ volterraStripS x_star P.t₀ P.t₁ γ₀ :=
      fun t ht' s hs' z hz ↦ ⟨hsub ht', hsub hs', hz.trans hKL.le⟩
    obtain ⟨w, hw_c, hw_bd, hw_eq, _⟩ := volterra_contraction_on_subinterval hVol_v.1
      (by linarith [hlam.1] : τ - lam ≤ τ) hsub (left_mem_Icc.mpr (by linarith [hlam.1]))
      (hx_cont.mono hsub) hξ_cont (mul_pos hK hlam.1) hR_w hq hmap
    exact ⟨w, hw_c, hw_bd, hw_eq⟩
  let w_sel : ℝ → ℝ → E := fun lam ↦ if h : lam ∈ Ioo 0 lam₀ then (hex_w lam h).choose else x_star
  have hw_c (lam : ℝ) (hlam : lam ∈ Ioo 0 lam₀) : ContinuousOn (w_sel lam) (Icc (τ - lam) τ) := by
    dsimp only [w_sel]; rw [dite_eq_left hlam]; exact (hex_w lam hlam).choose_spec.1
  have hw_bd (lam : ℝ) (hlam : lam ∈ Ioo 0 lam₀) :
      ∀ t ∈ Icc (τ - lam) τ, ‖w_sel lam t - x_star t‖ ≤ K * lam := by
    dsimp only [w_sel]; rw [dite_eq_left hlam]; exact (hex_w lam hlam).choose_spec.2.1
  have hw_eq (lam : ℝ) (hlam : lam ∈ Ioo 0 lam₀) : ∀ t ∈ Icc (τ - lam) τ,
      w_sel lam t = (P.x₀ + ∫ s in P.t₀..(τ - lam), P.φ t s (x_star s) (u_star s)) +
        ∫ s in (τ - lam)..t, P.φ t s (w_sel lam s) v := by
    dsimp only [w_sel]; rw [dite_eq_left hlam]; exact (hex_w lam hlam).choose_spec.2.2
  have hlam_η : lam₀ ≤ η₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hlam_γ : K * lam₀ ≤ γ₀ := by
    have h1 : lam₀ ≤ γ₀ / (2 * K) := (min_le_right _ _).trans (min_le_left _ _)
    calc K * lam₀ ≤ K * (γ₀ / (2 * K)) := mul_le_mul_of_nonneg_left h1 hK.le
      _ = γ₀ / 2 := by field_simp [hK.ne']
      _ ≤ γ₀ := half_le_self hγ₀.le
  have hlam_rW : K * lam₀ < rW := by
    have h1 : lam₀ ≤ rW / (2 * K) := (min_le_right _ _).trans (min_le_right _ _)
    calc K * lam₀ ≤ K * (rW / (2 * K)) := mul_le_mul_of_nonneg_left h1 hK.le
      _ = rW / 2 := by field_simp [hK.ne']
      _ < rW := half_lt_self hrW
  have hKL_lt (lam : ℝ) (hlam : lam ∈ Ioo 0 lam₀) : K * lam < γ₀ :=
    (mul_lt_mul_of_pos_left hlam.2 hK).trans_le hlam_γ
  let ζ_lam_fun (lam t : ℝ) : E :=
    P.x₀ + (∫ s in P.t₀..(τ - lam), P.φ t s (x_star s) (u_star s)) +
      ∫ s in (τ - lam)..τ, P.φ t s (w_sel lam s) v
  have hζ_lam_cont (lam : ℝ) (hlam : lam ∈ Ioo 0 lam₀) :
      ContinuousOn (ζ_lam_fun lam) (Icc τ P.t₁) := by
    have hlo_t₀ : P.t₀ < τ - lam :=
      (hfree_η (τ - lam) ⟨by linarith [hlam.2, hlam_η], by linarith [hlam.1]⟩).1.1
    have hsub : Icc (τ - lam) τ ⊆ Icc P.t₀ P.t₁ :=
      fun s hs ↦ ⟨hlo_t₀.le.trans hs.1, hs.2.trans hτ_oo.2.le⟩
    have hsub_l : Icc P.t₀ (τ - lam) ⊆ Icc P.t₀ P.t₁ :=
      Icc_subset_Icc_right (by linarith [hlam.1, hτ_oo.2])
    have hc1 := hVol_s.1.continuousOn_fixedIntegral hlo_t₀.le hsub_l
      (hx_cont.mono hsub_l) fun t ht' s hs' ↦
        ⟨⟨hτ_oo.1.le.trans ht'.1, ht'.2⟩, hsub_l hs', by simp [hγ₀.le]⟩
    have hc2 := hVol_v.1.continuousOn_fixedIntegral (by linarith [hlam.1] : τ - lam ≤ τ) hsub
      (hw_c lam hlam) fun t ht' s hs' ↦
        ⟨⟨hτ_oo.1.le.trans ht'.1, ht'.2⟩, hsub hs',
          (hw_bd lam hlam s hs').trans (hKL_lt lam hlam).le⟩
    exact (continuousOn_const.add hc1).add hc2
  let ζ_lam (lam : ℝ) : C(Icc τ P.t₁, E) :=
    if h : lam ∈ Ioo 0 lam₀ then
      ⟨fun t ↦ ζ_lam_fun lam t.1, continuousOn_iff_continuous_domRestrict.mp (hζ_lam_cont lam h)⟩
    else ζ₀
  have hζ_diff (lam : ℝ) (hlam : lam ∈ Ioo 0 lam₀) (t : Icc τ P.t₁) :
      ζ_lam lam t - ζ₀ t =
        ∫ s in (τ - lam)..τ, (P.φ t.1 s (w_sel lam s) v - P.φ t.1 s (x_star s) (u_star s)) := by
    have hlo_t₀ : P.t₀ < τ - lam :=
      (hfree_η (τ - lam) ⟨by linarith [hlam.2, hlam_η], by linarith [hlam.1]⟩).1.1
    have hsub : Icc (τ - lam) τ ⊆ Icc P.t₀ P.t₁ :=
      fun s hs ↦ ⟨hlo_t₀.le.trans hs.1, hs.2.trans hτ_oo.2.le⟩
    have hsub_l : Icc P.t₀ (τ - lam) ⊆ Icc P.t₀ P.t₁ :=
      Icc_subset_Icc_right (by linarith [hlam.1, hτ_oo.2])
    have ht_cc : t.1 ∈ Icc P.t₀ P.t₁ := ⟨hτ_oo.1.le.trans t.2.1, t.2.2⟩
    have h1 := hVol_s.1.intervalIntegrable_comp_of_prod hlo_t₀.le hsub_l (hx_cont.mono hsub_l)
      (fun r hr s hs ↦ ⟨⟨hτ_oo.1.le.trans hr.1, hr.2⟩, hsub_l hs, by simp [hγ₀.le]⟩) t.2
    have h2 := hVol_s.1.intervalIntegrable_comp_of_prod (by linarith [hlam.1] : τ - lam ≤ τ) hsub
      (hx_cont.mono hsub)
      (fun r hr s hs ↦ ⟨⟨hτ_oo.1.le.trans hr.1, hr.2⟩, hsub hs, by simp [hγ₀.le]⟩) t.2
    have hw_int := hVol_v.1.intervalIntegrable_comp_of_prod (by linarith [hlam.1] : τ - lam ≤ τ)
      hsub (hw_c lam hlam)
      (fun r hr s hs ↦ ⟨⟨hτ_oo.1.le.trans hr.1, hr.2⟩, hsub hs,
        (hw_bd lam hlam s hs).trans (hKL_lt lam hlam).le⟩) t.2
    have hsplit : ζ_lam lam t = ζ_lam_fun lam t.1 := by
      dsimp only [ζ_lam]; rw [dite_eq_left hlam]; rfl
    have hζ₀_t : ζ₀ t = ζ₀_fun t.1 := rfl
    rw [hsplit, hζ₀_t]
    dsimp only [ζ_lam_fun, ζ₀_fun]
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
      intervalIntegral.integral_sub hw_int h2]
    abel
  have hζ_memW (lam : ℝ) (hlam : lam ∈ Ioo 0 lam₀) : ζ_lam lam ∈ W := by
    refine hW_ball ?_
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm_le : ‖ζ_lam lam - ζ₀‖ ≤ K * lam := by
      rw [ContinuousMap.norm_le _ (mul_nonneg hK.le hlam.1.le)]
      intro t
      change ‖ζ_lam lam t - ζ₀ t‖ ≤ K * lam
      rw [hζ_diff lam hlam t]
      have hlo_t₀ : P.t₀ < τ - lam :=
        (hfree_η (τ - lam) ⟨by linarith [hlam.2, hlam_η], by linarith [hlam.1]⟩).1.1
      have hsub : Icc (τ - lam) τ ⊆ Icc P.t₀ P.t₁ :=
        fun s hs ↦ ⟨hlo_t₀.le.trans hs.1, hs.2.trans hτ_oo.2.le⟩
      have hbd : ‖∫ s in (τ - lam)..τ,
          (P.φ t.1 s (w_sel lam s) v - P.φ t.1 s (x_star s) (u_star s))‖ ≤
          K * |τ - (τ - lam)| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
        have hs_m : s ∈ Icc (τ - lam) τ :=
          uIcc_of_le (by linarith [hlam.1] : τ - lam ≤ τ) ▸ uIoc_subset_uIcc hs
        have ht_cc : t.1 ∈ Icc P.t₀ P.t₁ := ⟨hτ_oo.1.le.trans t.2.1, t.2.2⟩
        have h1 : ‖P.φ t.1 s (w_sel lam s) v‖ ≤ M_v :=
          hVol_v.1.norm_le ⟨ht_cc, hsub hs_m, (hw_bd lam hlam s hs_m).trans (hKL_lt lam hlam).le⟩
        have h2 : ‖P.φ t.1 s (x_star s) (u_star s)‖ ≤ M_s :=
          hVol_s.1.norm_le ⟨ht_cc, hsub hs_m, by simp [hγ₀.le]⟩
        calc ‖P.φ t.1 s (w_sel lam s) v - P.φ t.1 s (x_star s) (u_star s)‖
            ≤ ‖P.φ t.1 s (w_sel lam s) v‖ + ‖P.φ t.1 s (x_star s) (u_star s)‖ := norm_sub_le _ _
          _ ≤ M_v + M_s := add_le_add h1 h2
          _ = K := by dsimp [K]; ring
      simpa [sub_sub_cancel, abs_of_pos hlam.1] using hbd
    exact hnorm_le.trans_lt ((mul_lt_mul_of_pos_left hlam.2 hK).trans hlam_rW)
  let x_lam : ℝ → ℝ → E := fun lam t ↦
    if t < τ - lam then x_star t
    else if t < τ then w_sel lam t
    else Set.IccExtend hτ_oo.2.le (Ψ (ζ_lam lam)) t
  have hx_lam_props (lam : ℝ) (hlam : lam ∈ Ioo 0 lam₀) :
      P.IsAdmissible (x_lam lam) (volterraNeedleControl u_star τ v lam) ∧
      (∀ t ∈ Icc P.t₀ (τ - lam), x_lam lam t = x_star t) ∧
      (∀ t ∈ Icc P.t₀ P.t₁, ‖x_lam lam t - x_star t‖ ≤ γ₀) ∧
      (∀ t (ht_r : t ∈ Icc τ P.t₁), x_lam lam t = Ψ (ζ_lam lam) ⟨t, ht_r⟩) := by
    have hlo_t₀ : P.t₀ < τ - lam :=
      (hfree_η (τ - lam) ⟨by linarith [hlam.2, hlam_η], by linarith [hlam.1]⟩).1.1
    have hsub : Icc (τ - lam) τ ⊆ Icc P.t₀ P.t₁ :=
      fun s hs ↦ ⟨hlo_t₀.le.trans hs.1, hs.2.trans hτ_oo.2.le⟩
    have hw_at_lo : x_star (τ - lam) = w_sel lam (τ - lam) := by
      have h1 := hw_eq lam hlam (τ - lam) (left_mem_Icc.mpr (by linarith [hlam.1]))
      have h2 := hx_int (τ - lam) ⟨hlo_t₀.le, by linarith [hlam.1, hτ_oo.2]⟩
      rw [intervalIntegral.integral_same, add_zero] at h1
      rw [h1, h2]
    have hΨ_at_τ : w_sel lam τ = Set.IccExtend hτ_oo.2.le (Ψ (ζ_lam lam)) τ := by
      have hτ_right : τ ∈ Icc τ P.t₁ := left_mem_Icc.mpr hτ_oo.2.le
      rw [Set.IccExtend_of_mem hτ_oo.2.le _ hτ_right,
        hΨ_sol (ζ_lam lam) (hζ_memW lam hlam) ⟨τ, hτ_right⟩, intervalIntegral.integral_same,
        add_zero]
      have hζ_t : ζ_lam lam ⟨τ, hτ_right⟩ = ζ_lam_fun lam τ := by
        dsimp only [ζ_lam]; rw [dite_eq_left hlam]; rfl
      rw [hζ_t]
      exact hw_eq lam hlam τ (right_mem_Icc.mpr (by linarith [hlam.1]))
    have hx_right_cont : ContinuousOn (Set.IccExtend hτ_oo.2.le (Ψ (ζ_lam lam))) (Icc τ P.t₁) :=
      (Ψ (ζ_lam lam)).continuous.Icc_extend'.continuousOn
    have hx_tail_cont : ContinuousOn
        (fun t ↦ if t < τ then w_sel lam t else Set.IccExtend hτ_oo.2.le (Ψ (ζ_lam lam)) t)
        (Icc (τ - lam) P.t₁) :=
      continuousOn_paste_Icc (by linarith [hlam.1]) hτ_oo.2.le (hw_c lam hlam) hx_right_cont
        hΨ_at_τ
    have hx_all_cont : ContinuousOn (x_lam lam) (Icc P.t₀ P.t₁) :=
      continuousOn_paste_Icc hlo_t₀.le (by linarith [hlam.1, hτ_oo.2])
        (hx_cont.mono (Icc_subset_Icc_right (by linarith [hlam.1, hτ_oo.2])))
        hx_tail_cont (by rw [ite_eq_left (sub_lt_self τ hlam.1)]; exact hw_at_lo)
    have hx_left_eq : ∀ t ∈ Icc P.t₀ (τ - lam), x_lam lam t = x_star t := fun t ht_m ↦ by
      rcases ht_m.2.eq_or_lt with rfl | hlt
      · simp [x_lam, hlam.1, hw_at_lo.symm]
      · simp [x_lam, hlt]
    have hx_norm_bd : ∀ t ∈ Icc P.t₀ P.t₁, ‖x_lam lam t - x_star t‖ ≤ γ₀ := fun t ht_m ↦ by
      by_cases h1 : t < τ - lam
      · simpa [x_lam, h1] using hγ₀.le
      · by_cases h2 : t < τ
        · have ht_l : t ∈ Icc (τ - lam) τ := ⟨not_lt.mp h1, h2.le⟩
          have heq : x_lam lam t = w_sel lam t := by simp [x_lam, h1, h2]
          rw [heq]
          exact (hw_bd lam hlam t ht_l).trans (hKL_lt lam hlam).le
        · have ht_r : t ∈ Icc τ P.t₁ := ⟨not_lt.mp h2, ht_m.2⟩
          have heq : x_lam lam t = Ψ (ζ_lam lam) ⟨t, ht_r⟩ := by
            simp [x_lam, h1, h2, Set.IccExtend_of_mem hτ_oo.2.le _ ht_r]
          rw [heq]
          have hmem := (mem_volterraStripS_iff.mp
            (hΨ_R (ζ_lam lam) (hζ_memW lam hlam) t ht_r t ht_r)).2.2
          rw [Set.IccExtend_of_mem hτ_oo.2.le _ ht_r] at hmem
          change ‖Ψ (ζ_lam lam) ⟨t, ht_r⟩ - x_ext t‖ ≤ γ₀ at hmem
          rwa [hx_ext_eq t ht_m] at hmem
    have hu_lam_pc : IsPiecewiseContinuousOn (volterraNeedleControl u_star τ v lam) P.t₀ P.t₁ :=
      isPiecewiseContinuousOn_volterraNeedleControl v hu_pc hlam.1 hlo_t₀ hτ_oo.2
    have hu_lam_mem : MapsTo (volterraNeedleControl u_star τ v lam) (Icc P.t₀ P.t₁) P.U :=
      mapsTo_volterraNeedleControl τ lam hu_mem hv
    have hx_lam_eq : ∀ t ∈ Icc P.t₀ P.t₁, x_lam lam t =
        P.x₀ + ∫ s in P.t₀..t, P.φ t s (x_lam lam s) (volterraNeedleControl u_star τ v lam s) := by
      intro t ht_m
      have hint_all : IntervalIntegrable
          (fun s ↦ P.φ t s (x_lam lam s) (volterraNeedleControl u_star τ v lam s))
          volume P.t₀ P.t₁ := by
        have hG : ContinuousOn (fun q : ℝ × E × X ↦ P.φ t q.1 q.2.1 q.2.2)
            {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.1 - x_star q.1‖ < γ} :=
          hφ_cont.comp (continuousOn_const.prodMk continuousOn_id) fun q hq ↦ ⟨ht_m, hq.1, hq.2⟩
        exact (isPiecewiseContinuousOn_comp_strip ht.le hG hx_all_cont
          (fun s hs ↦ (hx_norm_bd s hs).trans_lt hγ_lt) hu_lam_pc).intervalIntegrable ht.le
      have hint_sub {c d : ℝ} (hc : c ∈ Icc P.t₀ P.t₁) (hd : d ∈ Icc P.t₀ P.t₁) :
          IntervalIntegrable
            (fun s ↦ P.φ t s (x_lam lam s) (volterraNeedleControl u_star τ v lam s))
            volume c d :=
        hint_all.mono_set (uIcc_subset_uIcc (uIcc_of_le ht.le ▸ hc) (uIcc_of_le ht.le ▸ hd))
      have hcongr1 {b : ℝ} (hb : b ∈ Icc P.t₀ (τ - lam)) :
          ∫ s in P.t₀..b, P.φ t s (x_lam lam s) (volterraNeedleControl u_star τ v lam s) =
          ∫ s in P.t₀..b, P.φ t s (x_star s) (u_star s) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({τ - lam} : Set ℝ) = 0)] with
          s hs_ne hs_u
        rw [uIoc_of_le hb.1] at hs_u
        have hs_lt : s < τ - lam := (hs_u.2.trans hb.2).lt_of_ne hs_ne
        have hs_nmem : s ∉ Ico (τ - lam) τ := fun h ↦ hs_lt.not_ge h.1
        rw [hx_left_eq s ⟨hs_u.1.le, hs_lt.le⟩, volterraNeedleControl_of_notMem _ _ _ _ _ hs_nmem]
      have hcongr2 {b : ℝ} (hb1 : τ - lam ≤ b) (hb2 : b ≤ τ) :
          ∫ s in (τ - lam)..b, P.φ t s (x_lam lam s) (volterraNeedleControl u_star τ v lam s) =
          ∫ s in (τ - lam)..b, P.φ t s (w_sel lam s) v := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({τ} : Set ℝ) = 0)] with
          s hs_ne hs_u
        rw [uIoc_of_le hb1] at hs_u
        have hs_lt : s < τ := (hs_u.2.trans hb2).lt_of_ne hs_ne
        have hs_not1 : ¬ s < τ - lam := not_lt.mpr hs_u.1.le
        have hs_mem : s ∈ Ico (τ - lam) τ := ⟨hs_u.1.le, hs_lt⟩
        have hxl : x_lam lam s = w_sel lam s := by simp [x_lam, hs_not1, hs_lt]
        rw [hxl, volterraNeedleControl_of_mem _ _ _ _ _ hs_mem]
      by_cases h1 : t ≤ τ - lam
      · rw [hx_left_eq t ⟨ht_m.1, h1⟩, hcongr1 ⟨ht_m.1, h1⟩, hx_int t ht_m]
      · have ht_gt1 : τ - lam < t := lt_of_not_ge h1
        have hlo_cc : τ - lam ∈ Icc P.t₀ P.t₁ := ⟨hlo_t₀.le, by linarith [hlam.1, hτ_oo.2]⟩
        by_cases h2 : t ≤ τ
        · have hxl : x_lam lam t = w_sel lam t := by
            rcases h2.eq_or_lt with rfl | hlt
            · dsimp only [x_lam]
              rw [ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith [h, hlam.1]),
                ite_eq_right_iff.mpr fun h ↦ (lt_irrefl t h).elim, hΨ_at_τ]
            · simp [x_lam, not_lt.mpr ht_gt1.le, hlt]
          rw [hxl, hw_eq lam hlam t ⟨ht_gt1.le, h2⟩,
            ← intervalIntegral.integral_add_adjacent_intervals
              (hint_sub (left_mem_Icc.mpr ht.le) hlo_cc) (hint_sub hlo_cc ht_m),
            hcongr1 (right_mem_Icc.mpr hlo_t₀.le), hcongr2 ht_gt1.le h2]
          abel
        · have ht_gt2 : τ < t := lt_of_not_ge h2
          have ht_r : t ∈ Icc τ P.t₁ := ⟨ht_gt2.le, ht_m.2⟩
          have hxl : x_lam lam t = Ψ (ζ_lam lam) ⟨t, ht_r⟩ := by
            dsimp only [x_lam]
            rw [ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith [h, hlam.1, ht_gt2]),
              ite_eq_right_iff.mpr fun h ↦ (ht_gt2.not_gt h).elim,
              Set.IccExtend_of_mem hτ_oo.2.le _ ht_r]
          have hcongr3 :
              ∫ s in τ..t, P.φ t s (x_lam lam s) (volterraNeedleControl u_star τ v lam s) =
              ∫ s in τ..t, P.φ (π t) (π s) (Set.IccExtend hτ_oo.2.le (Ψ (ζ_lam lam)) s)
                (u_ext s) := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({τ} : Set ℝ) = 0)] with
              s _ hs_u
            rw [uIoc_of_le ht_gt2.le] at hs_u
            have hs_cc : s ∈ Icc P.t₀ P.t₁ := ⟨hτ_oo.1.le.trans hs_u.1.le, hs_u.2.trans ht_m.2⟩
            have hs_nmem : s ∉ Ico (τ - lam) τ := fun h ↦ hs_u.1.not_gt h.2
            have hs_xl : x_lam lam s = Set.IccExtend hτ_oo.2.le (Ψ (ζ_lam lam)) s := by
              dsimp only [x_lam]
              rw [ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith [h, hlam.1, hs_u.1]),
                ite_eq_right_iff.mpr fun h ↦ (hs_u.1.not_gt h).elim]
            rw [hs_xl, volterraNeedleControl_of_notMem _ _ _ _ _ hs_nmem, hπ_eq t ht_m,
              hπ_eq s hs_cc, hu_ext_eq s hs_cc]
          have hζ_t : ζ_lam lam ⟨t, ht_r⟩ = ζ_lam_fun lam t := by
            dsimp only [ζ_lam]; rw [dite_eq_left hlam]; rfl
          rw [hxl, hΨ_sol (ζ_lam lam) (hζ_memW lam hlam) ⟨t, ht_r⟩, hζ_t,
            ← intervalIntegral.integral_add_adjacent_intervals
              (hint_sub (left_mem_Icc.mpr ht.le) hlo_cc) (hint_sub hlo_cc ht_m),
            ← intervalIntegral.integral_add_adjacent_intervals
              (hint_sub hlo_cc hτ_cc) (hint_sub hτ_cc ht_m),
            hcongr1 (right_mem_Icc.mpr hlo_t₀.le), hcongr2 (by linarith [hlam.1]) le_rfl,
            hcongr3]
          dsimp [ζ_lam_fun]
          abel
    exact ⟨(P.isAdmissible_iff _ _).mpr ⟨ht, hx_all_cont, hu_lam_pc, hu_lam_mem, hx_lam_eq⟩,
      hx_left_eq, hx_norm_bd,
      fun t ht_r ↦ by
        dsimp only [x_lam]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (by linarith [h, hlam.1, ht_r.1]),
          ite_eq_right_iff.mpr fun h ↦ (ht_r.1.not_gt h).elim,
          Set.IccExtend_of_mem hτ_oo.2.le _ ht_r]⟩
  have htend_ζ : Tendsto (fun lam ↦ lam⁻¹ • (ζ_lam lam - ζ₀)) (𝓝[>] 0) (𝓝 y₀) :=
    volterra_spike_avg_tendsto hτ_oo hη₀ hsub_η hγ₀ hγ_lt hK hlam₀ hlam_η hlam_γ hφ_cont
      hx_cont hu_cont_η hw_c hw_bd (fun _ ↦ rfl) hζ_diff
  have hΨ_fd : HasFDerivAt Ψ (fderiv ℝ Ψ ζ₀) ζ₀ :=
    (((contDiffOn_one_iff_hasFDerivAt hW_open).mp hΨ_c1).1 ζ₀ hζ₀W).hasFDerivAt
  have htend_Ψ : Tendsto (fun lam ↦ lam⁻¹ • (Ψ (ζ_lam lam) - Ψ ζ₀)) (𝓝[>] 0) (𝓝 y_C) :=
    tendsto_inv_smul_sub_of_hasFDerivAt hΨ_fd htend_ζ
  have hunif_y : TendstoUniformlyOn (fun lam t ↦ lam⁻¹ • (x_lam lam t - x_star t)) y
      (𝓝[>] 0) (Icc τ P.t₁) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Ioo_mem_nhdsGT hlam₀, htend_Ψ.eventually (Metric.ball_mem_nhds y_C hε)]
      with lam hlam hnear t ht_m
    have hxt : x_lam lam t = Ψ (ζ_lam lam) ⟨t, ht_m⟩ := (hx_lam_props lam hlam).2.2.2 t ht_m
    have hxs : x_star t = Ψ ζ₀ ⟨t, ht_m⟩ := (hΨ₀ ⟨t, ht_m⟩).symm
    have hyt : y t = y_C ⟨t, ht_m⟩ := Set.IccExtend_of_mem hτ_oo.2.le y_C ht_m
    rw [dist_comm, hxt, hxs, hyt]
    change dist ((lam⁻¹ • (Ψ (ζ_lam lam) - Ψ ζ₀)) ⟨t, ht_m⟩) (y_C ⟨t, ht_m⟩) < ε
    exact (ContinuousMap.dist_apply_le_dist ⟨t, ht_m⟩).trans_lt hnear
  have htend_Ψ0 : Tendsto (fun lam ↦ Ψ (ζ_lam lam)) (𝓝[>] 0) (𝓝 (Ψ ζ₀)) := by
    have hmul : Tendsto (fun lam : ℝ ↦ lam • (lam⁻¹ • (Ψ (ζ_lam lam) - Ψ ζ₀)))
        (𝓝[>] 0) (𝓝 ((0 : ℝ) • y_C)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).smul htend_Ψ
    rw [zero_smul] at hmul
    have hsub : Tendsto (fun lam ↦ Ψ (ζ_lam lam) - Ψ ζ₀) (𝓝[>] 0) (𝓝 0) := by
      refine hmul.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with lam hlam
      rw [smul_smul, mul_inv_cancel₀ hlam.ne', one_smul]
    simpa using hsub.add_const (Ψ ζ₀)
  have hunif_x : TendstoUniformlyOn x_lam x_star (𝓝[>] 0) (Icc P.t₀ P.t₁) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Ioo_mem_nhdsGT hlam₀, Ioo_mem_nhdsGT (div_pos hε hK),
      htend_Ψ0.eventually (Metric.ball_mem_nhds (Ψ ζ₀) hε)] with lam hlam hεK hnear t ht_m
    rw [dist_comm, dist_eq_norm]
    by_cases h1 : t < τ - lam
    · simpa [x_lam, h1] using hε
    · by_cases h2 : t < τ
      · have ht_l : t ∈ Icc (τ - lam) τ := ⟨not_lt.mp h1, h2.le⟩
        have hxl : x_lam lam t = w_sel lam t := by simp [x_lam, h1, h2]
        rw [hxl]
        calc ‖w_sel lam t - x_star t‖ ≤ K * lam := hw_bd lam hlam t ht_l
          _ < K * (ε / K) := mul_lt_mul_of_pos_left hεK.2 hK
          _ = ε := mul_div_cancel₀ _ hK.ne'
      · have ht_r : t ∈ Icc τ P.t₁ := ⟨not_lt.mp h2, ht_m.2⟩
        have hxl : x_lam lam t = Ψ (ζ_lam lam) ⟨t, ht_r⟩ := (hx_lam_props lam hlam).2.2.2 t ht_r
        have hxs : x_star t = Ψ ζ₀ ⟨t, ht_r⟩ := (hΨ₀ ⟨t, ht_r⟩).symm
        rw [hxl, hxs, ← dist_eq_norm]
        exact (ContinuousMap.dist_apply_le_dist ⟨t, ht_r⟩).trans_lt hnear
  have hS_lim : Tendsto (fun lam ↦ lam⁻¹ * (P.S (x_lam lam P.t₁) - P.S (x_star P.t₁)))
      (𝓝[>] 0) (𝓝 ⟪gradient P.S (x_star P.t₁), y P.t₁⟫_ℝ) := by
    have hS_grad : HasGradientAt P.S (gradient P.S (x_star P.t₁)) (x_star P.t₁) :=
      (hS_c1.differentiableAt one_ne_zero).hasGradientAt
    have hy_t₁ : Tendsto (fun lam ↦ lam⁻¹ • (x_lam lam P.t₁ - x_star P.t₁))
        (𝓝[>] 0) (𝓝 (y P.t₁)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif_y) ε hε] with lam hlam
      rw [dist_comm]
      exact hlam P.t₁ (right_mem_Icc.mpr hτ_oo.2.le)
    have hlim := tendsto_inv_smul_sub_of_hasFDerivAt
      (hasGradientAt_iff_hasFDerivAt.mp hS_grad) hy_t₁
    simpa [smul_eq_mul, InnerProductSpace.toDual_apply_apply] using hlim
  have hf_tail : Tendsto (fun lam ↦ lam⁻¹ * ∫ t in τ..P.t₁,
      (P.f t (x_lam lam t) (u_star t) - P.f t (x_star t) (u_star t))) (𝓝[>] 0)
      (𝓝 (∫ t in τ..P.t₁, ⟪gradient (fun z ↦ P.f t z (u_star t)) (x_star t), y t⟫_ℝ)) :=
    volterra_f_tail_deriv_tendsto ht hτ_oo hγ₀ hγ_lt hlam₀ hreg hx_cont hu_pc hy_cont
      (fun lam hlam ↦ (P.isAdmissible_iff _ _).mp (hx_lam_props lam hlam).1 |>.2.1)
      (fun lam hlam t ht_m ↦ (hx_lam_props lam hlam).2.2.1 t ht_m)
      hunif_x hunif_y
  have hf_spike : Tendsto (fun lam ↦ lam⁻¹ * ∫ s in (τ - lam)..τ,
      (P.f s (w_sel lam s) v - P.f s (x_star s) (u_star s))) (𝓝[>] 0)
      (𝓝 (P.f τ (x_star τ) v - P.f τ (x_star τ) (u_star τ))) := by
    let g_f : ℝ → ℝ → E → X → ℝ := fun _ s x u ↦ P.f s x u
    let F_lam (lam : ℝ) : C(Icc τ P.t₁, ℝ) :=
      ContinuousMap.const (Icc τ P.t₁)
        (∫ s in (τ - lam)..τ, (P.f s (w_sel lam s) v - P.f s (x_star s) (u_star s)))
    let F₀ : C(Icc τ P.t₁, ℝ) := 0
    let y₀_f : C(Icc τ P.t₁, ℝ) :=
      ContinuousMap.const (Icc τ P.t₁) (P.f τ (x_star τ) v - P.f τ (x_star τ) (u_star τ))
    have hgf_cont : ContinuousOn (fun q : ℝ × ℝ × E × X ↦ g_f q.1 q.2.1 q.2.2.1 q.2.2.2)
        {q | q.1 ∈ Icc P.t₀ P.t₁ ∧ q.2.1 ∈ Icc P.t₀ P.t₁ ∧ ‖q.2.2.1 - x_star q.2.1‖ < γ} :=
      hf_cont.comp (continuous_snd.fst.prodMk continuous_snd.snd).continuousOn
        fun q hq ↦ ⟨hq.2.1, hq.2.2⟩
    have htend := volterra_spike_avg_tendsto (g := g_f) (ζ_lam := F_lam) (ζ₀ := F₀) (y₀ := y₀_f)
      hτ_oo hη₀ hsub_η hγ₀ hγ_lt hK hlam₀ hlam_η hlam_γ hgf_cont hx_cont hu_cont_η hw_c hw_bd
      (fun _ ↦ rfl) (fun lam _ _ ↦ by simp [F_lam, F₀, g_f])
    have hev : Tendsto (fun lam ↦ (lam⁻¹ • (F_lam lam - F₀)) ⟨τ, left_mem_Icc.mpr hτ_oo.2.le⟩)
        (𝓝[>] 0) (𝓝 (y₀_f ⟨τ, left_mem_Icc.mpr hτ_oo.2.le⟩)) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [(Metric.tendsto_nhds.mp htend) ε hε] with lam hlam
      exact (ContinuousMap.dist_apply_le_dist _).trans_lt hlam
    simpa [F_lam, F₀, y₀_f, smul_eq_mul] using hev
  have hJ_lim : Tendsto (fun lam ↦ (P.objective (x_lam lam) (volterraNeedleControl u_star τ v lam) -
      P.objective x_star u_star) / lam) (𝓝[>] 0)
      (𝓝 (P.f τ (x_star τ) v - P.f τ (x_star τ) (u_star τ) +
        (∫ t in τ..P.t₁, ⟪gradient (fun z ↦ P.f t z (u_star t)) (x_star t), y t⟫_ℝ) +
        ⟪gradient P.S (x_star P.t₁), y P.t₁⟫_ℝ)) := by
    refine ((hf_spike.add hf_tail).add hS_lim).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hlam₀] with lam hlam
    have hlo_t₀ : P.t₀ < τ - lam :=
      (hfree_η (τ - lam) ⟨by linarith [hlam.2, hlam_η], by linarith [hlam.1]⟩).1.1
    obtain ⟨hadm_l, hx_l, hx_γ, _⟩ := hx_lam_props lam hlam
    have hadm_l' := (P.isAdmissible_iff _ _).mp hadm_l
    have hfl_pc : IsPiecewiseContinuousOn
        (fun t ↦ P.f t (x_lam lam t) (volterraNeedleControl u_star τ v lam t)) P.t₀ P.t₁ :=
      isPiecewiseContinuousOn_comp_strip ht.le hf_cont hadm_l'.2.1
        (fun t ht_m ↦ (hx_γ t ht_m).trans_lt hγ_lt) hadm_l'.2.2.1
    have hfs_pc : IsPiecewiseContinuousOn
        (fun t ↦ P.f t (x_star t) (u_star t)) P.t₀ P.t₁ :=
      isPiecewiseContinuousOn_comp_strip ht.le hf_cont hx_cont (fun _ _ ↦ by simpa using hγ) hu_pc
    have hi_d := (hfl_pc.sub hfs_pc).intervalIntegrable ht.le
    have hsub_u (a b : ℝ) (ha : a ∈ Icc P.t₀ P.t₁) (hb : b ∈ Icc P.t₀ P.t₁) :
        uIcc a b ⊆ uIcc P.t₀ P.t₁ :=
      uIcc_subset_uIcc (uIcc_of_le ht.le ▸ ha) (uIcc_of_le ht.le ▸ hb)
    have hm1 : τ - lam ∈ Icc P.t₀ P.t₁ := ⟨hlo_t₀.le, by linarith [hlam.1, hτ_oo.2]⟩
    have hadj1 := intervalIntegral.integral_add_adjacent_intervals
      (hi_d.mono_set (hsub_u P.t₀ (τ - lam) (left_mem_Icc.mpr ht.le) hm1))
      (hi_d.mono_set (hsub_u (τ - lam) P.t₁ hm1 (right_mem_Icc.mpr ht.le)))
    have hadj2 := intervalIntegral.integral_add_adjacent_intervals
      (hi_d.mono_set (hsub_u (τ - lam) τ hm1 hτ_cc))
      (hi_d.mono_set (hsub_u τ P.t₁ hτ_cc (right_mem_Icc.mpr ht.le)))
    have h_int_sub :
        (∫ t in P.t₀..P.t₁, P.f t (x_lam lam t) (volterraNeedleControl u_star τ v lam t)) -
        (∫ t in P.t₀..P.t₁, P.f t (x_star t) (u_star t)) =
        ∫ t in P.t₀..P.t₁,
          (P.f t (x_lam lam t) (volterraNeedleControl u_star τ v lam t) -
            P.f t (x_star t) (u_star t)) :=
      (intervalIntegral.integral_sub (hfl_pc.intervalIntegrable ht.le)
        (hfs_pc.intervalIntegrable ht.le)).symm
    have h_z1 : ∫ t in P.t₀..(τ - lam),
        (P.f t (x_lam lam t) (volterraNeedleControl u_star τ v lam t) -
          P.f t (x_star t) (u_star t)) = 0 := by
      refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
      filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({τ - lam} : Set ℝ) = 0)] with
        s hs_ne hs_u
      have hs_cc : s ∈ Icc P.t₀ (τ - lam) := uIcc_of_le hlo_t₀.le ▸ uIoc_subset_uIcc hs_u
      have hslt : s < τ - lam := hs_cc.2.lt_of_ne hs_ne
      rw [hx_l s hs_cc, volterraNeedleControl_of_notMem _ _ _ _ _ (fun h ↦ hslt.not_ge h.1),
        sub_self]
    have h_z2 : ∫ t in (τ - lam)..τ,
        (P.f t (x_lam lam t) (volterraNeedleControl u_star τ v lam t) -
          P.f t (x_star t) (u_star t)) =
        ∫ t in (τ - lam)..τ, (P.f t (w_sel lam t) v - P.f t (x_star t) (u_star t)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (by simp : volume ({τ} : Set ℝ) = 0)] with s hs_ne hs_u
      have hs_cc : s ∈ Icc (τ - lam) τ :=
        uIcc_of_le (by linarith [hlam.1] : τ - lam ≤ τ) ▸ uIoc_subset_uIcc hs_u
      have hnot1 : ¬ s < τ - lam := not_lt.mpr hs_cc.1
      have hlt2 : s < τ := hs_cc.2.lt_of_ne hs_ne
      have hxm : x_lam lam s = w_sel lam s := by simp [x_lam, hnot1, hlt2]
      rw [hxm, volterraNeedleControl_of_mem _ _ _ _ _ ⟨hs_cc.1, hlt2⟩]
    have h_z3 : ∫ t in τ..P.t₁,
        (P.f t (x_lam lam t) (volterraNeedleControl u_star τ v lam t) -
          P.f t (x_star t) (u_star t)) =
        ∫ t in τ..P.t₁, (P.f t (x_lam lam t) (u_star t) - P.f t (x_star t) (u_star t)) := by
      refine intervalIntegral.integral_congr fun s hs_u ↦ ?_
      have hs_cc : s ∈ Icc τ P.t₁ := by rwa [uIcc_of_le hτ_oo.2.le] at hs_u
      have hs_n : ¬ (s ∈ Ico (τ - lam) τ) := fun h ↦ hs_cc.1.not_gt h.2
      rw [volterraNeedleControl_of_notMem u_star τ v lam s hs_n]
    simp only [VolterraControlProblem.objective_apply]
    have htot :
        ((∫ t in P.t₀..P.t₁, P.f t (x_lam lam t) (volterraNeedleControl u_star τ v lam t)) +
          P.S (x_lam lam P.t₁) -
          ((∫ t in P.t₀..P.t₁, P.f t (x_star t) (u_star t)) + P.S (x_star P.t₁))) / lam =
        lam⁻¹ *
          ((∫ t in P.t₀..P.t₁, P.f t (x_lam lam t) (volterraNeedleControl u_star τ v lam t)) -
            (∫ t in P.t₀..P.t₁, P.f t (x_star t) (u_star t))) +
        lam⁻¹ * (P.S (x_lam lam P.t₁) - P.S (x_star P.t₁)) := by ring
    rw [htot, h_int_sub, ← hadj1, ← hadj2, h_z1, h_z2, h_z3]; ring
  exact ⟨lam₀, x_lam, y, hlam₀, hy_cont, hy_eq,
    fun lam hlam ↦ ⟨(hx_lam_props lam hlam).1, (hx_lam_props lam hlam).2.1,
      fun t ht_m ↦ ((hx_lam_props lam hlam).2.2.1 t ht_m).trans_lt hγ_lt⟩,
    hunif_x, hunif_y, hJ_lim⟩

end VolterraNeedleAndPMP

end Papers.arxiv_2503_07134

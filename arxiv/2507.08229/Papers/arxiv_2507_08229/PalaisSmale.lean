module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emer Lopera, Nsoki Mavinga, Diana Sanchez,
   "Nonresonance for problems involving $(p,q)$-Laplacian equations with nonlinear
   perturbations", arXiv:2507.08229 (v1), https://arxiv.org/abs/2507.08229. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08229.NonlinearFunctional

import PaperLib.Analysis.Sobolev.WkpReflexive
import PaperLib.Analysis.Variational.DirectMethod
import PaperLib.Analysis.Variational.Ekeland
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Palais–Smale Compactness and Coercive Critical-Point Existence (`arxiv-2507.08229`)

In Lean with standard Lean axioms, this module formalizes Proposition 14 (`Manuscript.tex:782`)
and the coercive Palais–Smale / Ekeland critical-point existence bridge of Section 4 of
`arXiv:2507.08229v1`:
* Proposition 14 (`exists_subseq_tendsto_of_bddAbove_of_fderiv_tendsto`, `Manuscript.tex:782`): any
  norm-bounded sequence $(u_n)$ in $W = W^{1,\max\{p,q\}}(\Omega)$ with $J'(u_n) \to 0$ admits a
  strongly convergent subsequence in $W$, proved via reflexivity of $W^{1,\max\{p,q\}}(\Omega)$,
  compactness of the subcritical interior and boundary trace embeddings, and $(S_+)$-type gradient
  convergence of the $(p,q)$-Laplacian pairing.
* `UniformAsymptoticRpowBound` and `exists_primitive_le_of_uniformAsymptoticRpowBound_ae`: uniform
  asymptotic upper bounds $\limsup_{|u|\to\infty} q H(x,u)/|u|^q \le L(x)$ on $\overline{\Omega}$
  and the resulting global primitive upper bound $H(x,u) \le \frac{1}{q}(L(x) + \varepsilon)|u|^q
  + M_\varepsilon$.
* `exists_weakSolution_of_energy_coercive`: when $J(u) \ge \delta \bigl(\frac{1}{p} E_1(u) +
  \frac{1}{q} E_2(u)\bigr) - C$ for $\delta > 0$, $J$ is bounded below and satisfies the
  Palais–Smale condition on $W$, yielding a global minimizer and critical point (weak solution of
  `(1)`) via Ekeland's variational principle.

## Main declarations

* `exists_subseq_tendsto_of_bddAbove_of_fderiv_tendsto`: Proposition 14 (`Manuscript.tex:782`).
* `UniformAsymptoticRpowBound`, `uniformAsymptoticRpowBound_def`, `uniformAsymptoticRpowBound_iff`,
  `exists_primitive_le_of_uniformAsymptoticRpowBound_ae`.
* `exists_weakSolution_of_energy_coercive`.

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2507.08229v1`), lines
782–948 (Proposition 14 and coercive Palais–Smale minimization step).
-/

public section

noncomputable section

open Bornology ContinuousLinearMap Filter MeasureTheory Metric Set TauCeti TauCeti.PDE
  TopologicalSpace Topology
open scoped ContDiff ENNReal NNReal

namespace Papers.arxiv_2507_08229

/-! ### 1. Palais–Smale Compactness (Proposition 14, `Manuscript.tex:782`) -/

section PalaisSmaleCompactness

private lemma tendsto_pairing_of_compact_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) (hT_comp : IsCompactOperator T)
    (L : F → F →L[ℝ] ℝ) (hL_cont : Continuous L)
    {w : ℕ → E} {u_star : E} {R : ℝ} (hbdd : ∀ k, ‖w k‖ ≤ R)
    (hw_weak : Tendsto (fun k ↦ toWeakSpace ℝ E (w k)) atTop (𝓝 (toWeakSpace ℝ E u_star))) :
    Tendsto (fun k ↦ T (w k - u_star)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ L (T (w k)) (T (w k - u_star))) atTop (𝓝 0) := by
  have hbnd_w : IsBounded (range w) :=
    isBounded_iff_forall_norm_le.mpr ⟨R, forall_mem_range.mpr hbdd⟩
  have hK := hT_comp.isCompact_closure_image_of_bounded hbnd_w
  have hweak_T : Tendsto (fun k ↦ toWeakSpace ℝ F (T (w k))) atTop
      (𝓝 (toWeakSpace ℝ F (T u_star))) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro φ
    exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_weak) (φ.comp T)
  have hT_lim : Tendsto (fun k ↦ T (w k)) atTop (𝓝 (T u_star)) :=
    TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact hK
      (Eventually.of_forall fun k ↦ subset_closure (mem_image_of_mem T (mem_range_self k)))
      hweak_T
  have hdiff_lim : Tendsto (fun k ↦ T (w k - u_star)) atTop (𝓝 0) := by
    simpa only [map_sub, sub_self] using hT_lim.sub_const (T u_star)
  refine ⟨hdiff_lim, ?_⟩
  have hL_lim : Tendsto (fun k ↦ ‖L (T (w k))‖) atTop (𝓝 ‖L (T u_star)‖) :=
    ((hL_cont.tendsto (T u_star)).comp hT_lim).norm
  have hprod_lim : Tendsto (fun k ↦ ‖L (T (w k))‖ * ‖T (w k - u_star)‖) atTop (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using hL_lim.mul hdiff_lim.norm
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ ContinuousLinearMap.le_opNorm (L (T (w k))) (T (w k - u_star))) hprod_lim

private lemma tendsto_interior_nemytskii_diff {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hc3 : CondC3 Ω f g)
    {p q : ℝ≥0∞} [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤)
    {a₁ a₂ s₁ : ℝ} (hc4 : CondC4 Ω (max p q) a₁ a₂ s₁ f)
    {w : ℕ → W1p volume Ω (max p q)} {u_star : W1p volume Ω (max p q)}
    {R : ℝ} (hbdd : ∀ k, ‖w k‖ ≤ R)
    (hw_weak : Tendsto (fun k ↦ toWeakSpace ℝ (W1p volume Ω (max p q)) (w k)) atTop
      (𝓝 (toWeakSpace ℝ (W1p volume Ω (max p q)) u_star))) :
    Tendsto (fun k ↦
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        f x (W1p.value (w k) x) * W1p.value (w k - u_star) x) atTop (𝓝 0) := by
  rcases condC4_iff Ω (max p q) a₁ a₂ s₁ f |>.mp hc4 with ⟨_, ha₂_pos, hs₁, hf_bd⟩
  have hs₁_nn : 0 ≤ s₁ := (subcriticalInteriorExponent_iff N (max p q) s₁).mp hs₁ |>.1
  have hf_c := (condC3_iff Ω f g).mp hc3 |>.1
  have hmax1 : 1 < max p q := lt_max_of_lt_left hp1
  have hmax_top : max p q ≠ ⊤ := max_ne_top hp_top hq_top
  have hΩ_bdd := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have _ : IsFiniteMeasure (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    isFiniteMeasure_restrict.mpr hΩ_bdd.measure_lt_top.ne
  obtain ⟨m₁, hm₁_gt, hm₁_top, hexp_ge, hsub₁⟩ :=
    exists_strict_subcritical_interior_exp hN hmax1 hmax_top hs₁
  let _ : Fact (1 ≤ m₁) := ⟨hm₁_gt.le⟩
  have hf_meas : ∀ s : ℝ, AEStronglyMeasurable (fun x ↦ f x s)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := fun s ↦
    (hf_c.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨subset_closure hx, mem_univ s⟩).aestronglyMeasurable Ω.isOpen.measurableSet
  have hf_cont : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      Continuous (f x) :=
    ae_restrict_of_forall_mem Ω.isOpen.measurableSet fun x hx ↦
      hf_c.comp_continuous (continuous_const.prodMk continuous_id)
        fun s ↦ ⟨subset_closure hx, mem_univ s⟩
  have hbd_m1 : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ s : ℝ, |f x s| ≤ (a₁ + a₂) + a₂ * |s| ^ (m₁.toReal - 1) :=
    hf_bd.mono fun x hx s ↦ by
      have h1 := hx s
      rcases le_total |s| 1 with hs_le1 | hs_ge1
      · have hpow_le : |s| ^ s₁ ≤ 1 := Real.rpow_le_one (abs_nonneg s) hs_le1 hs₁_nn
        nlinarith [Real.rpow_nonneg (abs_nonneg s) (m₁.toReal - 1)]
      · have hpow_le : |s| ^ s₁ ≤ |s| ^ (m₁.toReal - 1) :=
          Real.rpow_le_rpow_of_exponent_le hs_ge1 hexp_ge
        nlinarith
  obtain ⟨_, hpair_lim⟩ := tendsto_pairing_of_compact_clm
    (euclideanSubcriticalValueL hΩ hmax_top hm₁_top hsub₁)
    (isCompactOperator_euclideanSubcriticalValueL hΩ hmax_top hm₁_top hsub₁)
    (integralNemytskiiFDeriv hm₁_gt hm₁_top f hf_meas hf_cont
      (memLp_const (a₁ + a₂)) ha₂_pos.le hbd_m1)
    (continuous_integralNemytskiiFDeriv hm₁_gt hm₁_top f hf_meas hf_cont
      (memLp_const (a₁ + a₂)) ha₂_pos.le hbd_m1)
    hbdd hw_weak
  refine hpair_lim.congr fun k ↦ ?_
  rw [integralNemytskiiFDeriv_apply]
  refine integral_congr_ae ?_
  filter_upwards [euclideanSubcriticalValueL_ae_eq hΩ hmax_top hm₁_top hsub₁ (w k),
    euclideanSubcriticalValueL_ae_eq hΩ hmax_top hm₁_top hsub₁ (w k - u_star)] with x h1 h2
  rw [h1, h2]

private lemma tendsto_boundary_nemytskii_diff {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} (hc3 : CondC3 Ω f g)
    {p q : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq_top : q ≠ ⊤)
    {b₁ b₂ s₂ : ℝ} (hc5 : CondC5 Ω (max p q) b₁ b₂ s₂ g)
    {w : ℕ → W1p volume Ω (max p q)} {u_star : W1p volume Ω (max p q)}
    {R : ℝ} (hbdd : ∀ k, ‖w k‖ ≤ R)
    (hw_weak : Tendsto (fun k ↦ toWeakSpace ℝ (W1p volume Ω (max p q)) (w k)) atTop
      (𝓝 (toWeakSpace ℝ (W1p volume Ω (max p q)) u_star))) :
    Tendsto (fun k ↦
      ∫ x, g x (traceLq hΩ p q hq_top (w k) x) * traceLq hΩ p q hq_top (w k - u_star) x
        ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) atTop (𝓝 0) := by
  rcases condC5_iff Ω (max p q) b₁ b₂ s₂ g |>.mp hc5 with ⟨_, hb₂_pos, hs₂, _⟩
  have hs₂_nn : 0 ≤ s₂ := (subcriticalBoundaryExponent_iff N (max p q) s₂).mp hs₂ |>.1
  have hg_c := (condC3_iff Ω f g).mp hc3 |>.2
  have hg_bd := ae_abs_g_le_surface_of_condC3_condC5 hc3 hc5
  have hmax1 : 1 < max p q := lt_max_of_lt_left hp1
  have hmax_top : max p q ≠ ⊤ := max_ne_top hp_top hq_top
  have _ : IsFiniteMeasure (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
    refine ⟨?_⟩
    have hlt := euclideanSurfaceMeasure_frontier_lt_top_of_isBoundedLipschitzDomain hΩ
    rw [euclideanSurfaceMeasure_apply _ isClosed_frontier.measurableSet, inter_self] at hlt
    rwa [euclideanSurfaceMeasure_univ]
  obtain ⟨m₂, hm₂_gt, hm₂_top, hexp_ge, hsub₂⟩ :=
    exists_strict_subcritical_boundary_exp hN hmax1 hmax_top hs₂
  let _ : Fact (1 ≤ m₂) := ⟨hm₂_gt.le⟩
  have hg_meas : ∀ s : ℝ, AEStronglyMeasurable (fun x ↦ g x s)
      (euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) := fun s ↦ by
    rw [euclideanSurfaceMeasure_def]
    exact (hg_c.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨frontier_subset_closure hx, mem_univ s⟩).aestronglyMeasurable
      isClosed_frontier.measurableSet
  have hg_cont : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))),
      Continuous (g x) := by
    rw [euclideanSurfaceMeasure_def]
    exact ae_restrict_of_forall_mem isClosed_frontier.measurableSet fun x hx ↦
      hg_c.comp_continuous (continuous_const.prodMk continuous_id)
        fun s ↦ ⟨frontier_subset_closure hx, mem_univ s⟩
  have hbd_m2 : ∀ᵐ x ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N))),
      ∀ s : ℝ, |g x s| ≤ (b₁ + b₂) + b₂ * |s| ^ (m₂.toReal - 1) :=
    hg_bd.mono fun x hx s ↦ by
      have h1 := hx s
      rcases le_total |s| 1 with hs_le1 | hs_ge1
      · have hpow_le : |s| ^ s₂ ≤ 1 := Real.rpow_le_one (abs_nonneg s) hs_le1 hs₂_nn
        nlinarith [Real.rpow_nonneg (abs_nonneg s) (m₂.toReal - 1)]
      · have hpow_le : |s| ^ s₂ ≤ |s| ^ (m₂.toReal - 1) :=
          Real.rpow_le_rpow_of_exponent_le hs_ge1 hexp_ge
        nlinarith
  obtain ⟨_, hpair_lim⟩ := tendsto_pairing_of_compact_clm
    (euclideanSubcriticalFrontierTraceL hΩ hmax1 hmax_top hm₂_top hsub₂)
    (isCompactOperator_euclideanSubcriticalFrontierTraceL hΩ hmax1 hmax_top hm₂_top hsub₂)
    (integralNemytskiiFDeriv hm₂_gt hm₂_top g hg_meas hg_cont
      (memLp_const (b₁ + b₂)) hb₂_pos.le hbd_m2)
    (continuous_integralNemytskiiFDeriv hm₂_gt hm₂_top g hg_meas hg_cont
      (memLp_const (b₁ + b₂)) hb₂_pos.le hbd_m2)
    hbdd hw_weak
  refine hpair_lim.congr fun k ↦ ?_
  rw [integralNemytskiiFDeriv_apply]
  refine integral_congr_ae ?_
  have hae : ∀ z : W1p volume Ω (max p q),
      euclideanSubcriticalFrontierTraceL hΩ hmax1 hmax_top hm₂_top hsub₂ z =ᵐ[
        euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))]
        traceLq hΩ p q hq_top z := fun z ↦
    (euclideanSubcriticalFrontierTraceL_ae_eq_frontierTraceLp hΩ hmax1 hmax_top hm₂_top hsub₂
      z).trans (traceLq_ae_eq_frontierTraceLp hΩ hp_top hq_top z).symm
  filter_upwards [hae (w k), hae (w k - u_star)] with x h1 h2
  rw [h1, h2]

private lemma tendsto_weighted_power_diff {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {c : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc_mem : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {r p q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ max p q)]
    (hr1 : 1 < r) (hr_top : r ≠ ⊤)
    (T_r : W1p volume Ω (max p q) →L[ℝ] Lp ℝ r (volume.restrict (Ω : Set _)))
    (hT_comp : IsCompactOperator T_r)
    (hae : ∀ z : W1p volume Ω (max p q),
      (T_r z : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict (Ω : Set _)] W1p.value z)
    {w : ℕ → W1p volume Ω (max p q)} {u_star : W1p volume Ω (max p q)}
    {R : ℝ} (hbdd : ∀ k, ‖w k‖ ≤ R)
    (hw_weak : Tendsto (fun k ↦ toWeakSpace ℝ (W1p volume Ω (max p q)) (w k)) atTop
      (𝓝 (toWeakSpace ℝ (W1p volume Ω (max p q)) u_star))) :
    Tendsto (fun k ↦ T_r (w k - u_star)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        c x * (|W1p.value (w k) x| ^ (r.toReal - 2) * W1p.value (w k) x) *
          W1p.value (w k - u_star) x) atTop (𝓝 0) := by
  obtain ⟨hTr_lim, hpair_lim⟩ := tendsto_pairing_of_compact_clm T_r hT_comp
    (weightedLpPowerFDeriv hr1 hr_top hc_mem.aestronglyMeasurable (memLp_top_ae_abs_le hc_mem))
    (continuous_weightedLpPowerFDeriv hr1 hr_top hc_mem.aestronglyMeasurable
      (memLp_top_ae_abs_le hc_mem))
    hbdd hw_weak
  refine ⟨hTr_lim, hpair_lim.congr fun k ↦ ?_⟩
  rw [weightedLpPowerFDeriv_apply]
  refine integral_congr_ae ?_
  filter_upwards [hae (w k), hae (w k - u_star)] with x h1 h2
  rw [h1, h2]

private lemma pLaplace_sum_eq_fderiv_decomp {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc3 : CondC3 Ω f g)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {a₁ a₂ s₁ b₁ b₂ s₂ : ℝ}
    (hc4 : CondC4 Ω (max p q) a₁ a₂ s₁ f) (hc5 : CondC5 Ω (max p q) b₁ b₂ s₂ g)
    (v φ : W1p volume Ω (max p q)) :
    pLaplacePairing (toW1p hΩ p q v) (toW1p hΩ p q φ) +
        pLaplacePairing (toW1q hΩ p q v) (toW1q hΩ p q φ) =
      fderiv ℝ (nonlinearFunctional hΩ c₁ c₂ f g p q hq_top) v φ +
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          f x (W1p.value v x) * W1p.value φ x) +
        (∫ x, g x (traceLq hΩ p q hq_top v x) * traceLq hΩ p q hq_top φ x
          ∂euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))) -
        (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          c₁ x * (|W1p.value v x| ^ (p.toReal - 2) * W1p.value v x) * W1p.value φ x) -
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
          c₂ x * (|W1p.value v x| ^ (q.toReal - 2) * W1p.value v x) * W1p.value φ x := by
  have hf :=
    (hasFDerivAt_nonlinearFunctional hN hΩ hc1 hc3 hp1 hp_top hq1 hq_top hc4 hc5 v).fderiv
  have h1 := congrArg (fun L : W1p volume Ω (max p q) →L[ℝ] ℝ ↦ L φ) hf
  rw [nonlinearFunctionalFDeriv_apply hN hΩ hc1 hc3 hp1 hp_top hq1 hq_top hc4 hc5 v φ,
    weakFormB_def] at h1
  linarith only [h1]

private lemma tendsto_pLaplacePairing_star_sub {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {r p q : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ max p q)]
    (hr1 : 1 < r) (hr_top : r ≠ ⊤)
    (T_r : W1p volume Ω (max p q) →L[ℝ] W1p volume Ω r)
    {w : ℕ → W1p volume Ω (max p q)} {u_star : W1p volume Ω (max p q)}
    (hw_weak : Tendsto (fun k ↦ toWeakSpace ℝ (W1p volume Ω (max p q)) (w k)) atTop
      (𝓝 (toWeakSpace ℝ (W1p volume Ω (max p q)) u_star))) :
    Tendsto (fun k ↦ pLaplacePairing (T_r u_star) (T_r (w k) - T_r u_star)) atTop (𝓝 0) := by
  have _ := hΩ
  have h1 := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_weak)
    ((pLaplacePairingL hr1 hr_top (T_r u_star)).comp T_r)
  have h2 : Tendsto (fun k ↦
      pLaplacePairingL hr1 hr_top (T_r u_star) (T_r (w k)) -
        pLaplacePairingL hr1 hr_top (T_r u_star) (T_r u_star)) atTop (𝓝 0) := by
    simpa only [ContinuousLinearMap.comp_apply, sub_self] using
      h1.sub_const (((pLaplacePairingL hr1 hr_top (T_r u_star)).comp T_r) u_star)
  refine h2.congr fun k ↦ ?_
  rw [← map_sub (pLaplacePairingL hr1 hr_top (T_r u_star)), pLaplacePairingL_apply]

private lemma pLaplacePairing_map_sub_right {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)]
    (T : W1p volume Ω s →L[ℝ] W1p volume Ω r)
    (x y z : W1p volume Ω s) :
    pLaplacePairing (T x) (T (y - z)) = pLaplacePairing (T x) (T y - T z) :=
  congrArg (pLaplacePairing (T x)) (T.map_sub y z)

private lemma tendsto_gradients_of_pLaplacePairing_sum {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {w : ℕ → W1p volume Ω (max p q)} {u_star : W1p volume Ω (max p q)}
    {R : ℝ} (hw_bdd : ∀ k, ‖w k‖ ≤ R)
    (hw_weak : Tendsto (fun k ↦ toWeakSpace ℝ (W1p volume Ω (max p q)) (w k)) atTop
      (𝓝 (toWeakSpace ℝ (W1p volume Ω (max p q)) u_star)))
    (hpair_sum_lim : Tendsto (fun k ↦
      pLaplacePairing (toW1p hΩ p q (w k)) (toW1p hΩ p q (w k - u_star)) +
        pLaplacePairing (toW1q hΩ p q (w k)) (toW1q hΩ p q (w k - u_star)))
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ W1p.gradient (toW1p hΩ p q (w k)))
      atTop (𝓝 (W1p.gradient (toW1p hΩ p q u_star))) ∧
    Tendsto (fun k ↦ W1p.gradient (toW1q hΩ p q (w k)))
      atTop (𝓝 (W1p.gradient (toW1q hΩ p q u_star))) := by
  have hstar_p_lim := tendsto_pLaplacePairing_star_sub hΩ hp1 hp_top (toW1p hΩ p q) hw_weak
  have hstar_q_lim := tendsto_pLaplacePairing_star_sub hΩ hq1 hq_top (toW1q hΩ p q) hw_weak
  have hdiff_sum_lim : Tendsto (fun k ↦
      (pLaplacePairing (toW1p hΩ p q (w k))
        (toW1p hΩ p q (w k) - toW1p hΩ p q u_star) -
        pLaplacePairing (toW1p hΩ p q u_star)
          (toW1p hΩ p q (w k) - toW1p hΩ p q u_star)) +
      (pLaplacePairing (toW1q hΩ p q (w k))
        (toW1q hΩ p q (w k) - toW1q hΩ p q u_star) -
        pLaplacePairing (toW1q hΩ p q u_star)
          (toW1q hΩ p q (w k) - toW1q hΩ p q u_star))) atTop (𝓝 0) := by
    have hcomb := (hpair_sum_lim.sub hstar_p_lim).sub hstar_q_lim
    simp only [sub_zero] at hcomb
    refine hcomb.congr fun k ↦ ?_
    have hp_eq := pLaplacePairing_map_sub_right (toW1p hΩ p q) (w k) (w k) u_star
    have hq_eq := pLaplacePairing_map_sub_right (toW1q hΩ p q) (w k) (w k) u_star
    linarith only [hp_eq, hq_eq]
  have hdiff_p_lim : Tendsto (fun k ↦
      pLaplacePairing (toW1p hΩ p q (w k)) (toW1p hΩ p q (w k) - toW1p hΩ p q u_star) -
        pLaplacePairing (toW1p hΩ p q u_star) (toW1p hΩ p q (w k) - toW1p hΩ p q u_star))
      atTop (𝓝 0) :=
    squeeze_zero
      (fun _ ↦ pLaplacePairing_sub_nonneg hp1 hp_top _ _)
      (fun _ ↦ le_add_of_nonneg_right (pLaplacePairing_sub_nonneg hq1 hq_top _ _))
      hdiff_sum_lim
  have hdiff_q_lim : Tendsto (fun k ↦
      pLaplacePairing (toW1q hΩ p q (w k)) (toW1q hΩ p q (w k) - toW1q hΩ p q u_star) -
        pLaplacePairing (toW1q hΩ p q u_star) (toW1q hΩ p q (w k) - toW1q hΩ p q u_star))
      atTop (𝓝 0) :=
    squeeze_zero
      (fun _ ↦ pLaplacePairing_sub_nonneg hq1 hq_top _ _)
      (fun _ ↦ le_add_of_nonneg_left (pLaplacePairing_sub_nonneg hp1 hp_top _ _))
      hdiff_sum_lim
  exact ⟨tendsto_gradient_of_pLaplacePairing_sub_tendsto hp1 hp_top
      (fun k ↦ (W1p.norm_gradient_le _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left ((hw_bdd k).trans (le_max_left R 0)) (norm_nonneg _))))
      hdiff_p_lim,
    tendsto_gradient_of_pLaplacePairing_sub_tendsto hq1 hq_top
      (fun k ↦ (W1p.norm_gradient_le _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left ((hw_bdd k).trans (le_max_left R 0)) (norm_nonneg _))))
      hdiff_q_lim⟩

private lemma norm_lp_eq_of_exp_eq_of_ae_eq {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {r s : ℝ≥0∞} (hrs : r = s)
    {f : Lp E r μ} {g : Lp E s μ} (hae : (f : α → E) =ᵐ[μ] g) :
    ‖f‖ = ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hae, hrs]

private lemma tendsto_w1p_of_value_and_gradient {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {r s : ℝ≥0∞} [Fact (1 ≤ r)] [Fact (1 ≤ s)] (hrs : r = s)
    (T : W1p volume Ω s →L[ℝ] W1p volume Ω r)
    (hval_ae : ∀ z : W1p volume Ω s,
      (W1p.value (T z) : EuclideanSpace ℝ (Fin N) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
        W1p.value z)
    (hgrad_ae : ∀ z : W1p volume Ω s,
      (W1p.gradient (T z) : EuclideanSpace ℝ (Fin N) → _) =ᵐ[volume.restrict (Ω : Set _)]
        W1p.gradient z)
    {w : ℕ → W1p volume Ω s} {u_star : W1p volume Ω s}
    (hval_T : Tendsto (fun k ↦ ((W1p.valueL).comp T) (w k - u_star)) atTop (𝓝 0))
    (hgrad_T : Tendsto (fun k ↦ W1p.gradient (T (w k))) atTop (𝓝 (W1p.gradient (T u_star)))) :
    Tendsto w atTop (𝓝 u_star) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hval_lim : Tendsto (fun k ↦ ‖W1p.value (w k - u_star)‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ‖((W1p.valueL).comp T) (w k - u_star)‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using hval_T.norm
    refine h1.congr fun k ↦ ?_
    rw [ContinuousLinearMap.comp_apply, W1p.valueL_apply]
    exact norm_lp_eq_of_exp_eq_of_ae_eq hrs (hval_ae (w k - u_star))
  have hgrad_lim : Tendsto (fun k ↦ ‖W1p.gradient (w k - u_star)‖) atTop (𝓝 0) := by
    refine (tendsto_iff_norm_sub_tendsto_zero.mp hgrad_T).congr fun k ↦ ?_
    rw [← W1p.gradientL_apply (w k - u_star), map_sub, W1p.gradientL_apply, W1p.gradientL_apply]
    refine norm_lp_eq_of_exp_eq_of_ae_eq hrs ?_
    filter_upwards [Lp.coeFn_sub (W1p.gradient (T (w k))) (W1p.gradient (T u_star)),
      Lp.coeFn_sub (W1p.gradient (w k)) (W1p.gradient u_star),
      hgrad_ae (w k), hgrad_ae u_star] with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ W1p.norm_le_norm_value_add_norm_gradient (w k - u_star))
    (by simpa only [add_zero] using hval_lim.add hgrad_lim)

/-- Proposition 14 (`Manuscript.tex:782`): if `(u_n)` is a bounded sequence in `W = W^{1,r}(\Omega)`
such that `J'(u_n) \to 0` as `n \to \infty`, then `(u_n)` has a strongly convergent subsequence
in `W`. -/
theorem exists_subseq_tendsto_of_bddAbove_of_fderiv_tendsto {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc3 : CondC3 Ω f g)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {a₁ a₂ s₁ b₁ b₂ s₂ : ℝ}
    (hc4 : CondC4 Ω (max p q) a₁ a₂ s₁ f) (hc5 : CondC5 Ω (max p q) b₁ b₂ s₂ g)
    {u : ℕ → W1p volume Ω (max p q)} {R : ℝ} (hbdd : ∀ n, ‖u n‖ ≤ R)
    (hderiv : Tendsto (fun n ↦ ‖fderiv ℝ (nonlinearFunctional hΩ c₁ c₂ f g p q hq_top) (u n)‖)
      atTop (𝓝 0)) :
    ∃ u_star : W1p volume Ω (max p q), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (u ∘ φ) atTop (𝓝 u_star) := by
  rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨hc₁_mem, hc₂_mem, _, _, _, _⟩
  have hmax1 : 1 < max p q := lt_max_of_lt_left hp1
  have hmax_top : max p q ≠ ⊤ := max_ne_top hp_top hq_top
  have hu_bdd_range : IsBounded (range u) :=
    isBounded_iff_forall_norm_le.mpr ⟨R, forall_mem_range.mpr hbdd⟩
  obtain ⟨u_star, φ, hφ_strict, hw_weak⟩ :
      ∃ x : W1p volume Ω (max p q), ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun k ↦ toWeakSpace ℝ (W1p volume Ω (max p q)) (u (φ k))) atTop
          (𝓝 (toWeakSpace ℝ (W1p volume Ω (max p q)) x)) :=
    TauCeti.Wkp.exists_subseq_tendsto_toWeakSpace hmax1 hmax_top 1 hu_bdd_range
  obtain ⟨w, hw_def⟩ : ∃ w : ℕ → W1p volume Ω (max p q), ∀ k, w k = u (φ k) :=
    ⟨fun k ↦ u (φ k), fun _ ↦ rfl⟩
  have hw_bdd : ∀ k, ‖w k‖ ≤ R := fun k ↦ by rw [hw_def k]; exact hbdd (φ k)
  have hw_weak' : Tendsto (fun k ↦ toWeakSpace ℝ (W1p volume Ω (max p q)) (w k)) atTop
      (𝓝 (toWeakSpace ℝ (W1p volume Ω (max p q)) u_star)) :=
    hw_weak.congr fun k ↦ by rw [hw_def k]
  have hf_int_lim := tendsto_interior_nemytskii_diff hN hΩ hc3 hp1 hp_top hq_top hc4 hw_bdd
    hw_weak'
  have hg_int_lim := tendsto_boundary_nemytskii_diff hN hΩ hc3 hp1 hp_top hq_top hc5 hw_bdd
    hw_weak'
  obtain ⟨hTp_lim, hc1_int_lim⟩ := tendsto_weighted_power_diff hc₁_mem hp1 hp_top
    ((W1p.valueL (mu := volume) (Omega := Ω) (p := p)).comp (toW1p hΩ p q))
    (isCompactOperator_valueLp_W hΩ p q)
    (fun z ↦ by
      filter_upwards [value_toW1p_ae hΩ p q z] with x hx
      rw [ContinuousLinearMap.comp_apply, W1p.valueL_apply, hx])
    hw_bdd hw_weak'
  obtain ⟨hTq_lim, hc2_int_lim⟩ := tendsto_weighted_power_diff hc₂_mem hq1 hq_top
    ((W1p.valueL (mu := volume) (Omega := Ω) (p := q)).comp (toW1q hΩ p q))
    (isCompactOperator_valueLq_W hΩ p q)
    (fun z ↦ by
      filter_upwards [value_toW1q_ae hΩ p q z] with x hx
      rw [ContinuousLinearMap.comp_apply, W1p.valueL_apply, hx])
    hw_bdd hw_weak'
  have hJ'_eval_lim : Tendsto (fun k ↦
      fderiv ℝ (nonlinearFunctional hΩ c₁ c₂ f g p q hq_top) (w k) (w k - u_star))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hderiv_w : Tendsto
        (fun k ↦ ‖fderiv ℝ (nonlinearFunctional hΩ c₁ c₂ f g p q hq_top) (w k)‖)
        atTop (𝓝 0) :=
      (hderiv.comp hφ_strict.tendsto_atTop).congr fun k ↦ by
        dsimp only [Function.comp_apply]; rw [hw_def k]
    have hmul_lim : Tendsto
        (fun k ↦ ‖fderiv ℝ (nonlinearFunctional hΩ c₁ c₂ f g p q hq_top) (w k)‖ *
          (max R 0 + ‖u_star‖))
        atTop (𝓝 0) := by
      simpa only [zero_mul] using hderiv_w.mul_const (max R 0 + ‖u_star‖)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hmul_lim
    refine (ContinuousLinearMap.le_opNorm _ (w k - u_star)).trans ?_
    refine mul_le_mul_of_nonneg_left ((norm_sub_le (w k) u_star).trans ?_) (norm_nonneg _)
    exact add_le_add_left ((hw_bdd k).trans (le_max_left R 0)) _
  have hpair_sum_lim : Tendsto (fun k ↦
      pLaplacePairing (toW1p hΩ p q (w k)) (toW1p hΩ p q (w k - u_star)) +
        pLaplacePairing (toW1q hΩ p q (w k)) (toW1q hΩ p q (w k - u_star)))
      atTop (𝓝 0) := by
    have hcomb :=
      (((hJ'_eval_lim.add hf_int_lim).add hg_int_lim).sub hc1_int_lim).sub hc2_int_lim
    simp only [add_zero, sub_zero] at hcomb
    exact hcomb.congr fun k ↦
      (pLaplace_sum_eq_fderiv_decomp hN hΩ hc1 hc3 hp1 hp_top hq1 hq_top hc4 hc5
        (w k) (w k - u_star)).symm
  obtain ⟨hgrad_p_lim, hgrad_q_lim⟩ :=
    tendsto_gradients_of_pLaplacePairing_sum hΩ hp1 hp_top hq1 hq_top hw_bdd hw_weak' hpair_sum_lim
  refine ⟨u_star, φ, hφ_strict, ?_⟩
  have hw_lim : Tendsto w atTop (𝓝 u_star) := by
    rcases le_total p q with hpq | hqp
    · exact tendsto_w1p_of_value_and_gradient (max_eq_right hpq).symm (toW1q hΩ p q)
        (fun z ↦ value_toW1q_ae hΩ p q z)
        (fun z ↦ gradient_toW1q_ae hΩ p q z) hTq_lim hgrad_q_lim
    · exact tendsto_w1p_of_value_and_gradient (max_eq_left hqp).symm (toW1p hΩ p q)
        (fun z ↦ value_toW1p_ae hΩ p q z)
        (fun z ↦ gradient_toW1p_ae hΩ p q z) hTp_lim hgrad_p_lim
  exact hw_lim.congr fun k ↦ hw_def k

end PalaisSmaleCompactness

/-! ### 2. Asymptotic Growth Bounds and Coercive Critical-Point Existence -/

section CoerciveCriticalPoint

/-- Uniform asymptotic upper bound `\limsup_{|u|\to\infty} \frac{q H(x,u)}{|u|^q} \le L(x)`
on `\overline{\Omega}`. -/
@[nolint defsWithUnderscore]
def UniformAsymptoticRpowBound {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (q : ℝ) (H : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) (L : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin N))), ∀ u : ℝ,
      R ≤ |u| → q * H x u / |u| ^ q ≤ L x + ε

/-- Definitional unfolding of `UniformAsymptoticRpowBound`. -/
theorem uniformAsymptoticRpowBound_def {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    (q : ℝ) (H : EuclideanSpace ℝ (Fin N) → ℝ → ℝ) (L : EuclideanSpace ℝ (Fin N) → ℝ) :
    UniformAsymptoticRpowBound Ω q H L ↔
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
        ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin N))), ∀ u : ℝ,
          R ≤ |u| → q * H x u / |u| ^ q ≤ L x + ε := by rfl

/-- Characterization of `UniformAsymptoticRpowBound`. -/
@[simp]
theorem uniformAsymptoticRpowBound_iff {N : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    {q : ℝ} {H : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {L : EuclideanSpace ℝ (Fin N) → ℝ} :
    UniformAsymptoticRpowBound Ω q H L ↔
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
        ∀ x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin N))), ∀ u : ℝ,
          R ≤ |u| → q * H x u / |u| ^ q ≤ L x + ε := by rfl

/-- Pointwise a.e. global upper bound
`H(x,u) \le \frac{1}{q}(L(x) + \varepsilon)|u|^q + M_\varepsilon` deduced from
`UniformAsymptoticRpowBound` and continuity on `\overline{\Omega} \times \mathbb{R}`. -/
theorem exists_primitive_le_of_uniformAsymptoticRpowBound_ae {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {μ : Measure (EuclideanSpace ℝ (Fin N))}
    (hμ_supp : ∀ᵐ x ∂μ, x ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {q : ℝ} (hq_pos : 0 < q)
    {H : EuclideanSpace ℝ (Fin N) → ℝ → ℝ} {L : EuclideanSpace ℝ (Fin N) → ℝ}
    (hH_cont : ContinuousOn (Function.uncurry H)
      (closure (Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ univ))
    {M_L : ℝ} (hM_L : ∀ᵐ x ∂μ, |L x| ≤ M_L)
    (hasymp : UniformAsymptoticRpowBound Ω q H L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M_ε : ℝ, 0 < M_ε ∧ ∀ᵐ x ∂μ, ∀ u : ℝ,
      H x u ≤ (1 / q) * (L x + ε) * |u| ^ q + M_ε := by
  obtain ⟨R, hR_pos, hR⟩ := (uniformAsymptoticRpowBound_iff.mp hasymp) ε hε
  have hΩ_bdd := (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hcomp : IsCompact (closure (Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Icc (-R) R) :=
    hΩ_bdd.isCompact_closure.prod isCompact_Icc
  rcases Set.eq_empty_or_nonempty (closure (Ω : Set (EuclideanSpace ℝ (Fin N)))) with hempty | _
  · refine ⟨1, zero_lt_one, ?_⟩
    filter_upwards [hμ_supp] with x hx
    simp [hempty] at hx
  · obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn
      (hH_cont.mono (prod_mono_right fun _ _ ↦ mem_univ _))
    let M_ε : ℝ := max 1 (|B| + (1 / q) * (|M_L| + ε) * R ^ q + 1)
    refine ⟨M_ε, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    filter_upwards [hμ_supp, hM_L] with x hx hLx u
    rcases le_total |u| R with hle | hge
    · have hu_mem : (x, u) ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin N))) ×ˢ Icc (-R) R :=
        ⟨hx, abs_le.mp hle⟩
      have hH_le : H x u ≤ |B| :=
        (le_abs_self _).trans ((hB (x, u) hu_mem).trans (le_abs_self _))
      have hL_ge : -(|M_L| + ε) ≤ L x + ε := by
        have hLx' : |L x| ≤ |M_L| := hLx.trans (le_abs_self M_L)
        linarith [(abs_le.mp hLx').1]
      have hu_pow : |u| ^ q ≤ R ^ q := Real.rpow_le_rpow (abs_nonneg u) hle hq_pos.le
      have hterm_ge : -((1 / q) * (|M_L| + ε) * R ^ q) ≤ (1 / q) * (L x + ε) * |u| ^ q := by
        have h1 : (1 / q) * (|M_L| + ε) * |u| ^ q ≤ (1 / q) * (|M_L| + ε) * R ^ q :=
          mul_le_mul_of_nonneg_left hu_pow (by positivity)
        have h2 : (1 / q) * (-(|M_L| + ε)) * |u| ^ q ≤ (1 / q) * (L x + ε) * |u| ^ q :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hL_ge (by positivity))
            (Real.rpow_nonneg (abs_nonneg u) _)
        linarith
      have hM_ge : |B| + (1 / q) * (|M_L| + ε) * R ^ q + 1 ≤ M_ε := le_max_right _ _
      linarith
    · have hu_pos : 0 < |u| := lt_of_lt_of_le hR_pos hge
      have hpow_pos : 0 < |u| ^ q := Real.rpow_pos_of_pos hu_pos q
      have h1 := (div_le_iff₀ hpow_pos).mp (hR x hx u hge)
      have h2 : H x u ≤ (1 / q) * (L x + ε) * |u| ^ q := by
        calc H x u = (1 / q) * (q * H x u) := by field_simp [hq_pos.ne']
          _ ≤ (1 / q) * ((L x + ε) * |u| ^ q) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (1 / q) * (L x + ε) * |u| ^ q := by ring
      linarith [lt_of_lt_of_le zero_lt_one (le_max_left 1
        (|B| + (1 / q) * (|M_L| + ε) * R ^ q + 1))]

private lemma sublevel_bdd_of_energy_coercive {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hc1 : CondC1 Ω c₁ c₂)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {δ C : ℝ} (hδ : 0 < δ)
    (hlow : ∀ u : W1p volume Ω (max p q),
      δ * ((1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q u) +
        (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q u)) - C ≤
        nonlinearFunctional hΩ c₁ c₂ f g p q hq_top u)
    (M : ℝ) :
    ∃ R : ℝ, ∀ u : W1p volume Ω (max p q),
      nonlinearFunctional hΩ c₁ c₂ f g p q hq_top u ≤ M → ‖u‖ ≤ R := by
  rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨hc₁_mem, hc₂_mem, hc₁_nn, hc₂_nn, hc₁_pos, hc₂_pos⟩
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  obtain ⟨α_p, hα_p_pos, hα_p_le⟩ :=
    exists_pos_mul_norm_rpow_le_weightedEnergy hΩ hconn hp_top hc₁_mem hc₁_nn hc₁_pos
  obtain ⟨α_q, hα_q_pos, hα_q_le⟩ :=
    exists_pos_mul_norm_rpow_le_weightedEnergy hΩ hconn hq_top hc₂_mem hc₂_nn hc₂_pos
  let B : ℝ := max (M + C) 0 / δ
  have hB_nn : 0 ≤ B := div_nonneg (le_max_right _ _) hδ.le
  rcases le_total p q with hpq | hqp
  · have hmax_le_q : max p q ≤ q := by rw [max_eq_right hpq]
    have hinv_apply : ∀ u : W1p volume Ω (max p q),
        w1pToW1pOfLe (isBoundedLipschitzDomain_iff.mp hΩ).1 hmax_le_q (toW1q hΩ p q u) = u :=
      fun u ↦ by
        apply W1p.ext_value; apply Lp.ext
        filter_upwards [value_w1pToW1pOfLe_ae (isBoundedLipschitzDomain_iff.mp hΩ).1
          hmax_le_q (toW1q hΩ p q u), value_toW1q_ae hΩ p q u] with x h1 h2
        exact h1.trans h2
    refine ⟨(‖w1pToW1pOfLe (isBoundedLipschitzDomain_iff.mp hΩ).1 hmax_le_q‖ + 1) *
      (q.toReal * B / α_q) ^ (1 / q.toReal), fun u hu ↦ ?_⟩
    have hE_le : (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q u) ≤ B := by
      have h1 := (hlow u).trans hu
      have h2 := mul_nonneg (by positivity : 0 ≤ 1 / p.toReal)
        (weightedEnergy_nonneg hc₁_nn (toW1p hΩ p q u))
      have h3 : δ * ((1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q u)) ≤
          max (M + C) 0 := by nlinarith [le_max_left (M + C) 0]
      exact (le_div_iff₀' hδ).mpr h3
    have hnorm_q : ‖toW1q hΩ p q u‖ ^ q.toReal ≤ q.toReal * B / α_q := by
      have h1 : α_q * ‖toW1q hΩ p q u‖ ^ q.toReal ≤ q.toReal * B := by
        have h2 : weightedEnergy Ω c₂ q (toW1q hΩ p q u) ≤ q.toReal * B := by
          calc weightedEnergy Ω c₂ q (toW1q hΩ p q u)
              = q.toReal * ((1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q u)) := by
                field_simp [hq_pos.ne']
            _ ≤ q.toReal * B := mul_le_mul_of_nonneg_left hE_le hq_pos.le
        exact (hα_q_le _).trans h2
      exact (le_div_iff₀' hα_q_pos).mpr h1
    have hnorm_q1 : ‖toW1q hΩ p q u‖ ≤ (q.toReal * B / α_q) ^ (1 / q.toReal) := by
      calc ‖toW1q hΩ p q u‖
          = (‖toW1q hΩ p q u‖ ^ q.toReal) ^ (1 / q.toReal) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq_pos.ne', Real.rpow_one]
        _ ≤ (q.toReal * B / α_q) ^ (1 / q.toReal) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hnorm_q
              (one_div_pos.mpr hq_pos).le
    calc ‖u‖ = ‖w1pToW1pOfLe (isBoundedLipschitzDomain_iff.mp hΩ).1 hmax_le_q (toW1q hΩ p q u)‖ :=
          by rw [hinv_apply]
      _ ≤ ‖w1pToW1pOfLe (isBoundedLipschitzDomain_iff.mp hΩ).1 hmax_le_q‖ *
            ‖toW1q hΩ p q u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖w1pToW1pOfLe (isBoundedLipschitzDomain_iff.mp hΩ).1 hmax_le_q‖ + 1) *
            (q.toReal * B / α_q) ^ (1 / q.toReal) :=
          mul_le_mul (by linarith) hnorm_q1 (norm_nonneg _) (by positivity)
  · have hmax_le_p : max p q ≤ p := by rw [max_eq_left hqp]
    have hinv_apply : ∀ u : W1p volume Ω (max p q),
        w1pToW1pOfLe (isBoundedLipschitzDomain_iff.mp hΩ).1 hmax_le_p (toW1p hΩ p q u) = u :=
      fun u ↦ by
        apply W1p.ext_value; apply Lp.ext
        filter_upwards [value_w1pToW1pOfLe_ae (isBoundedLipschitzDomain_iff.mp hΩ).1
          hmax_le_p (toW1p hΩ p q u), value_toW1p_ae hΩ p q u] with x h1 h2
        exact h1.trans h2
    refine ⟨(‖w1pToW1pOfLe (isBoundedLipschitzDomain_iff.mp hΩ).1 hmax_le_p‖ + 1) *
      (p.toReal * B / α_p) ^ (1 / p.toReal), fun u hu ↦ ?_⟩
    have hE_le : (1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q u) ≤ B := by
      have h1 := (hlow u).trans hu
      have h2 := mul_nonneg (by positivity : 0 ≤ 1 / q.toReal)
        (weightedEnergy_nonneg hc₂_nn (toW1q hΩ p q u))
      have h3 : δ * ((1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q u)) ≤
          max (M + C) 0 := by nlinarith [le_max_left (M + C) 0]
      exact (le_div_iff₀' hδ).mpr h3
    have hnorm_p : ‖toW1p hΩ p q u‖ ^ p.toReal ≤ p.toReal * B / α_p := by
      have h1 : α_p * ‖toW1p hΩ p q u‖ ^ p.toReal ≤ p.toReal * B := by
        have h2 : weightedEnergy Ω c₁ p (toW1p hΩ p q u) ≤ p.toReal * B := by
          calc weightedEnergy Ω c₁ p (toW1p hΩ p q u)
              = p.toReal * ((1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q u)) := by
                field_simp [hp_pos.ne']
            _ ≤ p.toReal * B := mul_le_mul_of_nonneg_left hE_le hp_pos.le
        exact (hα_p_le _).trans h2
      exact (le_div_iff₀' hα_p_pos).mpr h1
    have hnorm_p1 : ‖toW1p hΩ p q u‖ ≤ (p.toReal * B / α_p) ^ (1 / p.toReal) := by
      calc ‖toW1p hΩ p q u‖
          = (‖toW1p hΩ p q u‖ ^ p.toReal) ^ (1 / p.toReal) := by
            rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        _ ≤ (p.toReal * B / α_p) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hnorm_p
              (one_div_pos.mpr hp_pos).le
    calc ‖u‖ = ‖w1pToW1pOfLe (isBoundedLipschitzDomain_iff.mp hΩ).1 hmax_le_p (toW1p hΩ p q u)‖ :=
          by rw [hinv_apply]
      _ ≤ ‖w1pToW1pOfLe (isBoundedLipschitzDomain_iff.mp hΩ).1 hmax_le_p‖ *
            ‖toW1p hΩ p q u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖w1pToW1pOfLe (isBoundedLipschitzDomain_iff.mp hΩ).1 hmax_le_p‖ + 1) *
            (p.toReal * B / α_p) ^ (1 / p.toReal) :=
          mul_le_mul (by linarith) hnorm_p1 (norm_nonneg _) (by positivity)

/-- Existence of a weak solution to `(1)` when `nonlinearFunctional` satisfies the uniform energy
coercivity bound `J(u) \ge \delta (\frac{1}{p} E_1(u) + \frac{1}{q} E_2(u)) - C` with `\delta > 0`
(combining Proposition 14, `Manuscript.tex:782`, with Ekeland's variational principle). -/
theorem exists_weakSolution_of_energy_coercive {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ : EuclideanSpace ℝ (Fin N) → ℝ}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc3 : CondC3 Ω f g)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {a₁ a₂ s₁ b₁ b₂ s₂ : ℝ}
    (hc4 : CondC4 Ω (max p q) a₁ a₂ s₁ f) (hc5 : CondC5 Ω (max p q) b₁ b₂ s₂ g)
    {δ C : ℝ} (hδ : 0 < δ)
    (hlow : ∀ u : W1p volume Ω (max p q),
      δ * ((1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q u) +
        (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q u)) - C ≤
        nonlinearFunctional hΩ c₁ c₂ f g p q hq_top u) :
    ∃ u : W1p volume Ω (max p q), IsWeakSolution hΩ c₁ c₂ f g p q hq_top u := by
  rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨_, _, hc₁_nn, hc₂_nn, _, _⟩
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  have hbdd_below : BddBelow (range (nonlinearFunctional hΩ c₁ c₂ f g p q hq_top)) := by
    refine ⟨-C, forall_mem_range.mpr fun u ↦ ?_⟩
    have h1 := mul_nonneg (by positivity : 0 ≤ 1 / p.toReal)
      (weightedEnergy_nonneg hc₁_nn (toW1p hΩ p q u))
    have h2 := mul_nonneg (by positivity : 0 ≤ 1 / q.toReal)
      (weightedEnergy_nonneg hc₂_nn (toW1q hΩ p q u))
    linarith [hlow u, mul_nonneg hδ.le (add_nonneg h1 h2)]
  have hps : IsPalaisSmale (nonlinearFunctional hΩ c₁ c₂ f g p q hq_top) := by
    intro c u hu
    rw [isPalaisSmaleSeqAt_iff] at hu
    obtain ⟨R, hR⟩ :=
      sublevel_bdd_of_energy_coercive hΩ hconn hc1 hp1 hp_top hq1 hq_top hδ hlow (c + 1)
    have hev : ∀ᶠ n in atTop, ‖u n‖ ≤ R := by
      filter_upwards [hu.1.eventually (gt_mem_nhds (lt_add_one c))] with n hn
      exact hR (u n) hn.le
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev
    obtain ⟨v, hv_def⟩ : ∃ v : ℕ → W1p volume Ω (max p q), ∀ n, v n = u (n + N₀) :=
      ⟨fun n ↦ u (n + N₀), fun _ ↦ rfl⟩
    have hv_bdd : ∀ n, ‖v n‖ ≤ R := fun n ↦ by
      rw [hv_def n]; exact hN₀ (n + N₀) (Nat.le_add_left N₀ n)
    have hv_deriv : Tendsto
        (fun n ↦ ‖fderiv ℝ (nonlinearFunctional hΩ c₁ c₂ f g p q hq_top) (v n)‖)
        atTop (𝓝 0) :=
      (hu.2.comp (tendsto_add_atTop_nat N₀)).congr fun n ↦ by
        dsimp only [Function.comp_apply]; rw [hv_def n]
    obtain ⟨u_star, φ, hφ_strict, hlim⟩ :=
      exists_subseq_tendsto_of_bddAbove_of_fderiv_tendsto hN hΩ hc1 hc3 hp1 hp_top hq1 hq_top
        hc4 hc5 hv_bdd hv_deriv
    refine ⟨u_star, fun n ↦ φ n + N₀, fun m n hmn ↦ Nat.add_lt_add_right (hφ_strict hmn) N₀,
      hlim.congr fun n ↦ ?_⟩
    dsimp only [Function.comp_apply]
    exact hv_def (φ n)
  have hdiff : Differentiable ℝ (nonlinearFunctional hΩ c₁ c₂ f g p q hq_top) :=
    (contDiff_nonlinearFunctional hN hΩ hc1 hc3 hp1 hp_top hq1 hq_top hc4 hc5).differentiable
      one_ne_zero
  obtain ⟨u₀, _, _, hf0⟩ := hps.exists_isMinOn_and_fderiv_eq_zero hdiff hbdd_below
  exact ⟨u₀, (isWeakSolution_iff_fderiv_eq_zero hN hΩ hc1 hc3 hp1 hp_top hq1 hq_top hc4 hc5
    u₀).mpr hf0⟩

end CoerciveCriticalPoint

end Papers.arxiv_2507_08229

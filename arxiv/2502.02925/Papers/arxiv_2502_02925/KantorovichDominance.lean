module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Zoen-Git Hiew, Tongseok Lim, Brendan
   Pass, Marcelo Cruz de Souza, "Data denoising with self consistency, variance maximization,
   and the Kantorovich dominance", arXiv:2502.02925 (v2), https://arxiv.org/abs/2502.02925.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02925.Defs
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# The Kantorovich Dominance Relation (`arxiv:2502.02925`, Section 3)

Formalization of Section 3 of Joshua Zoen-Git Hiew, Tongseok Lim, Brendan Pass, and
Marcelo Cruz de Souza, *"Data denoising with self consistency, variance maximization, and the
Kantorovich dominance"* (`arXiv:2502.02925v2`), proved under standard Lean axioms.

## Main results

* `Papers.arxiv_2502_02925.kdr_iff_translate_neg_mean`,
  `Papers.arxiv_2502_02925.kdr_translate`: translation reformulation and translation invariance
  of the Kantorovich dominance relation (KDR).
* `Papers.arxiv_2502_02925.kdr_of_convexOrder`: convex order implies KDR via martingale
  couplings and disintegration.
* `Papers.arxiv_2502_02925.kdrDiscrepancy_eq_of_centered`,
  `Papers.arxiv_2502_02925.kdr_iff_discrepancy_nonneg`,
  `Papers.arxiv_2502_02925.kdr_iff_w2Sq_le`,
  `Papers.arxiv_2502_02925.kdr_iff_wiesel_at_self`: exact discrepancy formula, nonnegativity
  criterion `(weakconvexorder3)`, $\mathcal{W}_2^2$ inequality `(eqn: weak convex order with Wass)`,
  and comparison with `(Wiesel)` at $\rho = \mu$.
* `Papers.arxiv_2502_02925.measure_norm_sq_ge_le_of_kdr`,
  `Papers.arxiv_2502_02925.isCompact_closure_w2Proba_kdrSublevel`,
  `Papers.arxiv_2502_02925.isCompact_kdrSublevelOn`,
  `Papers.arxiv_2502_02925.isCompact_w2Proba_kdrSublevelOn`: tail bound (`lemma:moment_bound`),
  weak precompactness of $\mathcal{M}_\nu^K$, and weak and $\mathcal{W}_2$ compactness of
  $\mathcal{M}_{\nu,\Omega}^K$ for compact $\Omega$ (`cor:Kan_order_compact`).
* `Papers.arxiv_2502_02925.kdr_sphereConvexComb_sphereMeasure_one`,
  `Papers.arxiv_2502_02925.not_convexOrder_sphereConvexComb_sphereMeasure_one`,
  `Papers.arxiv_2502_02925.not_isCompact_kdrSublevel_sphereMeasure_one`: spherical shell
  example separating KDR from convex order and showing $\mathcal{M}_\nu^K$ is not
  $\mathcal{W}_2$-compact.
* `Papers.arxiv_2502_02925.kdr_not_transitive_dim_one`,
  `Papers.arxiv_2502_02925.kdr_not_transitive_dim_two`: 1D and 2D counterexamples showing KDR
  is not transitive.

## Source correspondence

`KantorovichOrder-SIMODS-ver3.tex`, lines 677–813
(`arXiv:2502.02925v2`).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open scoped Papers.arxiv_2502_02925

namespace Papers.arxiv_2502_02925

section Translation

theorem continuous_w2Proba {d : ℕ} : Continuous (w2Proba (d := d)) := by
  have h : w2Proba (d := d) = TauCeti.WassersteinSpace.toProbabilityMeasure :=
    funext w2Proba_def
  rw [h]
  exact TauCeti.WassersteinSpace.continuous_toProbabilityMeasure

theorem w2Mean_translate {d : ℕ} (k : Euc d) (μ : W2Space d) :
    w2Mean (translate k μ) = w2Mean μ + k := by
  rw [w2Mean_def, w2Measure_translate,
    ProbabilityTheory.measureMean_map_add_const (w2Measure_integrable_id μ) k, ← w2Mean_def]

theorem isCentered_translate_neg_mean {d : ℕ} (μ : W2Space d) :
    isCentered (translate (-w2Mean μ) μ) := by
  rw [isCentered_iff, w2Mean_translate, add_neg_cancel]

theorem continuous_translate {d : ℕ} (k : Euc d) : Continuous (translate (d := d) k) := by
  have h : (translate (d := d) k) =
      TauCeti.WassersteinSpace.map (fun x : Euc d ↦ x + k) (fun _ ↦ measurable_edist_right)
        (continuous_add_const k).measurable (isometry_add_right k).lipschitzWith := by
    ext μ : 1
    exact translate_def k μ
  rw [h]
  exact (TauCeti.WassersteinSpace.lipschitzWith_map
    (continuous_add_const k).measurable (isometry_add_right k).lipschitzWith).continuous

private lemma translate_neg_add_self {d : ℕ} (a : Euc d) (μ : W2Space d) :
    translate (-a) (translate a μ) = μ := by
  apply w2_ext
  rw [w2Measure_translate, w2Measure_translate,
    Measure.map_map (continuous_add_const (-a)).measurable (continuous_add_const a).measurable]
  have hid : (fun x : Euc d ↦ x + -a) ∘ (fun x : Euc d ↦ x + a) = id := by
    ext x; simp
  rw [hid, Measure.map_id]

private lemma integrable_inner_shift {d : ℕ} {π : Measure (Euc d × Euc d)} {μ ν : W2Space d}
    (hπ : isCoupling π μ ν) (v : Euc d) :
    Integrable (fun z : Euc d × Euc d ↦ ⟪z.1 - v, z.2 - z.1⟫) π := by
  have hcp := isCoupling_iff.mp hπ
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have h1 : MemLp (fun z : Euc d × Euc d ↦ z.1 - v) 2 π :=
    ((w2Measure_memLp_id μ).comp_measurePreserving hcp.measurePreserving_fst).sub
      (memLp_const v)
  have h2 : MemLp (fun z : Euc d × Euc d ↦ z.2 - z.1) 2 π :=
    ((w2Measure_memLp_id ν).comp_measurePreserving hcp.measurePreserving_snd).sub
      ((w2Measure_memLp_id μ).comp_measurePreserving hcp.measurePreserving_fst)
  exact h1.integrable_inner h2

private lemma integral_translate_coupling {d : ℕ} {π : Measure (Euc d × Euc d)}
    {μ ν : W2Space d} (a : Euc d) (hπ : isCoupling π μ ν) :
    isCoupling (π.map (Prod.map (fun x ↦ x + a) (fun y ↦ y + a)))
      (translate a μ) (translate a ν) ∧
      ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean (translate a ν), z.2 - z.1⟫
        ∂(π.map (Prod.map (fun x ↦ x + a) (fun y ↦ y + a))) =
      ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫ ∂π := by
  have hf : Measurable (fun x : Euc d ↦ x + a) := (continuous_add_const a).measurable
  have hcp : isCoupling (π.map (Prod.map (fun x ↦ x + a) (fun y ↦ y + a)))
      (translate a μ) (translate a ν) := by
    rw [isCoupling_iff, w2Measure_translate, w2Measure_translate]
    exact (isCoupling_iff.mp hπ).map hf hf
  refine ⟨hcp, ?_⟩
  have hcont : Continuous fun z : Euc d × Euc d ↦ ⟪z.1 - w2Mean (translate a ν), z.2 - z.1⟫ :=
    (continuous_fst.sub continuous_const).inner (continuous_snd.sub continuous_fst)
  rw [integral_map (hf.prodMap hf).aemeasurable hcont.aestronglyMeasurable]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only [Prod.map]
  simp only [w2Mean_translate]
  congr 1 <;> exact add_sub_add_right_eq_sub _ _ _

theorem kdr_translate_iff {d : ℕ} (a : Euc d) (μ ν : W2Space d) :
    kdr (translate a μ) (translate a ν) ↔ kdr μ ν := by
  constructor
  · intro h
    obtain ⟨π', hπ', hint'⟩ := kdr_iff.mp h
    have ⟨hcp, heq⟩ := integral_translate_coupling (-a) hπ'
    simp_rw [translate_neg_add_self] at hcp heq
    exact kdr_iff.mpr ⟨_, hcp, heq.trans hint'⟩
  · intro h
    obtain ⟨π, hπ, hint⟩ := kdr_iff.mp h
    have ⟨hcp, heq⟩ := integral_translate_coupling a hπ
    exact kdr_iff.mpr ⟨_, hcp, heq.trans hint⟩

theorem kdr_translate {d : ℕ} (a : Euc d) {μ ν : W2Space d} (h : kdr μ ν) :
    kdr (translate a μ) (translate a ν) :=
  (kdr_translate_iff a μ ν).mpr h

theorem kdr_iff_translate_neg_mean {d : ℕ} (μ ν : W2Space d) :
    kdr μ ν ↔ ∃ π' : Measure (Euc d × Euc d),
      isCoupling π' (translate (-w2Mean ν) μ) (translate (-w2Mean ν) ν) ∧
        ∫ z : Euc d × Euc d, ⟪z.1, z.2 - z.1⟫ ∂π' = 0 := by
  rw [← kdr_translate_iff (-w2Mean ν) μ ν,
    kdr_iff_centered (isCentered_translate_neg_mean ν)]

theorem kdrDiscrepancy_translate {d : ℕ} (a : Euc d) (μ ν : W2Space d) :
    kdrDiscrepancy (translate a μ) (translate a ν) = kdrDiscrepancy μ ν := by
  rw [kdrDiscrepancy_def, kdrDiscrepancy_def]
  congr 1
  ext r
  constructor
  · rintro ⟨π', hπ', rfl⟩
    have ⟨hcp, heq⟩ := integral_translate_coupling (-a) hπ'
    simp_rw [translate_neg_add_self] at hcp heq
    exact ⟨_, hcp, heq.symm⟩
  · rintro ⟨π, hπ, rfl⟩
    have ⟨hcp, heq⟩ := integral_translate_coupling a hπ
    exact ⟨_, hcp, heq.symm⟩

end Translation

section ConvexOrderToKDR

theorem integrable_inner_sub_coupling {d : ℕ} {π : Measure (Euc d × Euc d)} {μ ν : W2Space d}
    (hπ : isCoupling π μ ν) (v : Euc d) :
    Integrable (fun z : Euc d × Euc d ↦ ⟪z.1 - v, z.2 - z.1⟫) π :=
  integrable_inner_shift hπ v

theorem integral_inner_sub_eq_zero_of_isMartingaleCoupling {d : ℕ}
    {π : Measure (Euc d × Euc d)} {μ ν : W2Space d} (hπ : isMartingaleCoupling π μ ν)
    (v : Euc d) :
    ∫ z : Euc d × Euc d, ⟪z.1 - v, z.2 - z.1⟫ ∂π = 0 := by
  have hm : ProbabilityTheory.IsMartingaleCouplingMeasure π (w2Measure μ) (w2Measure ν) :=
    isMartingaleCoupling_iff.mp hπ
  have hcp : isCoupling π μ ν := isCoupling_iff.mpr hm.isCoupling
  have htc : TauCeti.IsCoupling π (w2Measure μ) (w2Measure ν) := hm.isCoupling
  have : IsProbabilityMeasure π := hcp.isProbabilityMeasure
  have hint : Integrable (fun z : Euc d × Euc d ↦ ⟪z.1 - v, z.2 - z.1⟫) π :=
    integrable_inner_sub_coupling hcp v
  rw [← Measure.integral_condKernel hint]
  have hsnd_ae : ∀ᵐ x ∂π.fst, Integrable (fun y : Euc d ↦ y) (π.condKernel x) :=
    (htc.integrable_comp_snd (w2Measure_integrable_id ν)).condKernel_ae
  have hmart_ae : ∀ᵐ x ∂π.fst, ∫ y : Euc d, y ∂(π.condKernel x) = x := by
    rw [htc.fst_eq]
    exact hm.ae_integral_condKernel_eq
  have hzero : ∀ᵐ x ∂π.fst,
      ∫ y : Euc d, ⟪x - v, y - x⟫ ∂(π.condKernel x) = 0 := by
    filter_upwards [hsnd_ae, hmart_ae] with x hxi hxm
    have hdiff_int : Integrable (fun y : Euc d ↦ y - x) (π.condKernel x) :=
      hxi.sub (integrable_const x)
    rw [integral_inner hdiff_int (x - v), integral_sub hxi (integrable_const x),
      integral_const, probReal_univ, one_smul, hxm, sub_self, inner_zero_right]
  rw [integral_congr_ae hzero, integral_zero]

theorem kdr_of_isMartingaleCoupling {d : ℕ} {π : Measure (Euc d × Euc d)} {μ ν : W2Space d}
    (hπ : isMartingaleCoupling π μ ν) : kdr μ ν :=
  kdr_iff.mpr ⟨π, isCoupling_iff.mpr (isMartingaleCoupling_iff.mp hπ).isCoupling,
    integral_inner_sub_eq_zero_of_isMartingaleCoupling hπ (w2Mean ν)⟩

theorem kdr_of_convexOrder {d : ℕ} {μ ν : W2Space d} (h : convexOrder μ ν) : kdr μ ν := by
  obtain ⟨π, hπ⟩ := ProbabilityTheory.exists_isMartingaleCouplingMeasure_of_convexOrder
    (convexOrder_iff.mp h)
  exact kdr_of_isMartingaleCoupling (isMartingaleCoupling_iff.mpr hπ)

theorem convexOrderSublevel_subset_kdrSublevel {d : ℕ} (ν : W2Space d) :
    convexOrderSublevel ν ⊆ kdrSublevel ν :=
  fun _ h ↦ mem_kdrSublevel_iff.mpr (kdr_of_convexOrder (mem_convexOrderSublevel_iff.mp h))

end ConvexOrderToKDR

section DiscrepancyAndWasserstein

theorem isCoupling_prod {d : ℕ} (μ ν : W2Space d) :
    isCoupling ((w2Measure μ).prod (w2Measure ν)) μ ν :=
  isCoupling_iff.mpr (TauCeti.isCoupling_prod (w2Measure μ) (w2Measure ν))

theorem integral_inner_sub_prod {d : ℕ} (μ ν : W2Space d) :
    ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫ ∂((w2Measure μ).prod (w2Measure ν)) =
      -(w2Variance μ + ‖w2Mean μ - w2Mean ν‖ ^ 2) := by
  have hcp := isCoupling_prod μ ν
  have hint := integrable_inner_sub_coupling hcp (w2Mean ν)
  rw [integral_prod _ hint]
  have hinner_fn : ∀ x : Euc d,
      (∫ y : Euc d, ⟪x - w2Mean ν, y - x⟫ ∂(w2Measure ν)) =
        ⟪x - w2Mean ν, w2Mean ν - x⟫ := by
    intro x
    have hsub : Integrable (fun y : Euc d ↦ y - x) (w2Measure ν) :=
      (w2Measure_integrable_id ν).sub (integrable_const x)
    rw [integral_inner hsub (x - w2Mean ν),
      integral_sub (f := fun y : Euc d ↦ y) (w2Measure_integrable_id ν) (integrable_const x),
      integral_const, probReal_univ, one_smul]
    congr 2
    exact (w2Mean_apply ν).symm
  simp_rw [hinner_fn]
  have hpt : ∀ x : Euc d,
      ⟪x - w2Mean ν, w2Mean ν - x⟫ = -‖x - w2Mean ν‖ ^ 2 := fun x ↦ by
    have : w2Mean ν - x = -(x - w2Mean ν) := by abel
    rw [this, inner_neg_right, real_inner_self_eq_norm_sq]
  simp_rw [hpt]
  rw [integral_neg]
  have hvar_int : Integrable (fun x : Euc d ↦ ‖x - w2Mean μ‖ ^ 2) (w2Measure μ) :=
    ((w2Measure_memLp_id μ).sub (memLp_const _)).integrable_norm_pow two_ne_zero
  have hcross_int : Integrable (fun x : Euc d ↦ 2 * ⟪w2Mean μ - w2Mean ν, x - w2Mean μ⟫)
      (w2Measure μ) :=
    (((w2Measure_integrable_id μ).sub (integrable_const _)).const_inner
      (w2Mean μ - w2Mean ν)).const_mul 2
  have hsub_int : Integrable (fun x : Euc d ↦ x - w2Mean μ) (w2Measure μ) :=
    (w2Measure_integrable_id μ).sub (integrable_const _)
  have hzero : ∫ x : Euc d, 2 * ⟪w2Mean μ - w2Mean ν, x - w2Mean μ⟫ ∂(w2Measure μ) = 0 := by
    rw [integral_const_mul, integral_inner hsub_int (w2Mean μ - w2Mean ν),
      integral_sub (f := fun x : Euc d ↦ x) (w2Measure_integrable_id μ) (integrable_const _),
      integral_const, probReal_univ, one_smul]
    have hm : ∫ x : Euc d, x ∂(w2Measure μ) = w2Mean μ := (w2Mean_apply μ).symm
    rw [hm, sub_self, inner_zero_right, mul_zero]
  have hint_eq : ∫ x : Euc d, ‖x - w2Mean ν‖ ^ 2 ∂(w2Measure μ) =
      ∫ x : Euc d, ((‖x - w2Mean μ‖ ^ 2 +
        2 * ⟪w2Mean μ - w2Mean ν, x - w2Mean μ⟫) + ‖w2Mean μ - w2Mean ν‖ ^ 2)
        ∂(w2Measure μ) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    calc ‖x - w2Mean ν‖ ^ 2
        = ‖(x - w2Mean μ) + (w2Mean μ - w2Mean ν)‖ ^ 2 := by congr 1; abel_nf
      _ = (‖x - w2Mean μ‖ ^ 2 + 2 * ⟪w2Mean μ - w2Mean ν, x - w2Mean μ⟫) +
          ‖w2Mean μ - w2Mean ν‖ ^ 2 := by
        rw [norm_add_sq_real, real_inner_comm (x - w2Mean μ)]
  rw [hint_eq,
    integral_add (f := fun x ↦ ‖x - w2Mean μ‖ ^ 2 + 2 * ⟪w2Mean μ - w2Mean ν, x - w2Mean μ⟫)
      (g := fun _ ↦ ‖w2Mean μ - w2Mean ν‖ ^ 2) (hvar_int.add hcross_int) (integrable_const _),
    integral_add (f := fun x ↦ ‖x - w2Mean μ‖ ^ 2)
      (g := fun x ↦ 2 * ⟪w2Mean μ - w2Mean ν, x - w2Mean μ⟫) hvar_int hcross_int,
    hzero, add_zero, integral_const, probReal_univ, one_smul, ← w2Variance_apply]

theorem integral_inner_sub_prod_of_centered {d : ℕ} (μ : W2Space d) {ν : W2Space d}
    (hν : isCentered ν) :
    ∫ z : Euc d × Euc d, ⟪z.1, z.2 - z.1⟫ ∂((w2Measure μ).prod (w2Measure ν)) =
      -w2SecondMoment μ := by
  have hm : w2Mean ν = 0 := isCentered_iff.mp hν
  have h := integral_inner_sub_prod μ ν
  rw [hm] at h
  simp only [sub_zero] at h
  rw [h, w2Variance_eq_secondMoment_sub_norm_mean_sq]
  ring

theorem integral_inner_sub_eq_of_isCoupling_of_centered {d : ℕ}
    {π : Measure (Euc d × Euc d)} {μ ν : W2Space d} (_hν : isCentered ν)
    (hπ : isCoupling π μ ν) :
    ∫ z : Euc d × Euc d, ⟪z.1, z.2 - z.1⟫ ∂π =
      (w2SecondMoment ν - w2SecondMoment μ - ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2 ∂π) / 2 := by
  have htc := isCoupling_iff.mp hπ
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hcross : Integrable (fun z : Euc d × Euc d ↦ ⟪z.1, z.2⟫) π :=
    integrable_inner_coupling hπ
  have h1sq : Integrable (fun z : Euc d × Euc d ↦ ‖z.1‖ ^ 2) π :=
    htc.integrable_comp_fst (w2Measure_integrable_norm_sq μ)
  have hsplit : (fun z : Euc d × Euc d ↦ ⟪z.1, z.2 - z.1⟫) =
      fun z ↦ ⟪z.1, z.2⟫ - ‖z.1‖ ^ 2 := by
    ext z
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  rw [hsplit, integral_sub hcross h1sq,
    htc.integral_comp_fst (w2Measure_integrable_norm_sq μ).aestronglyMeasurable,
    ← w2SecondMoment_def, ← couplingInnerIntegral_def,
    integral_norm_sub_sq_eq_secondMoment_sub_two_inner hπ]
  ring

private lemma kdrDiscrepancy_nonempty {d : ℕ} (μ ν : W2Space d) :
    {r : ℝ | ∃ π : Measure (Euc d × Euc d), isCoupling π μ ν ∧
      r = ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫ ∂π}.Nonempty :=
  ⟨_, (w2Measure μ).prod (w2Measure ν), isCoupling_prod μ ν, rfl⟩

private lemma integral_inner_sub_eq_general {d : ℕ} {π : Measure (Euc d × Euc d)}
    {μ ν : W2Space d} (hπ : isCoupling π μ ν) :
    ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫ ∂π =
      (w2SecondMoment (translate (-w2Mean ν) ν) - w2SecondMoment (translate (-w2Mean ν) μ) -
        ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2 ∂π) / 2 := by
  have ⟨hcp, heq⟩ := integral_translate_coupling (-w2Mean ν) hπ
  have hcent := isCentered_translate_neg_mean ν
  rw [isCentered_iff.mp hcent] at heq
  simp only [sub_zero] at heq
  rw [← heq, integral_inner_sub_eq_of_isCoupling_of_centered hcent hcp]
  have hf : Measurable (fun x : Euc d ↦ x + -w2Mean ν) :=
    (continuous_add_const (-w2Mean ν)).measurable
  have hcont : Continuous fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ 2 :=
    (continuous_fst.sub continuous_snd).norm.pow 2
  have hmap : ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2
      ∂(π.map (Prod.map (fun x ↦ x + -w2Mean ν) (fun y ↦ y + -w2Mean ν))) =
      ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2 ∂π := by
    rw [integral_map (hf.prodMap hf).aemeasurable hcont.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [Prod.map]
    congr 2
    abel
  rw [hmap]

private lemma kdrDiscrepancy_bddAbove {d : ℕ} (μ ν : W2Space d) :
    BddAbove {r : ℝ | ∃ π : Measure (Euc d × Euc d), isCoupling π μ ν ∧
      r = ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫ ∂π} := by
  refine ⟨(w2SecondMoment (translate (-w2Mean ν) ν) -
    w2SecondMoment (translate (-w2Mean ν) μ) - w2Sq μ ν) / 2, ?_⟩
  rintro r ⟨π, hπ, rfl⟩
  rw [integral_inner_sub_eq_general hπ]
  linarith [w2Sq_le_integral hπ]

theorem kdrDiscrepancy_eq_of_centered {d : ℕ} {μ ν : W2Space d} (hν : isCentered ν) :
    kdrDiscrepancy μ ν = (w2SecondMoment ν - w2SecondMoment μ - w2Sq μ ν) / 2 := by
  rw [kdrDiscrepancy_def]
  have hmem : (w2SecondMoment ν - w2SecondMoment μ - w2Sq μ ν) / 2 ∈
      {r : ℝ | ∃ π : Measure (Euc d × Euc d), isCoupling π μ ν ∧
        r = ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫ ∂π} := by
    obtain ⟨π, hπ, hw⟩ := exists_optimal_coupling_w2Sq μ ν
    refine ⟨π, hπ, ?_⟩
    rw [isCentered_iff.mp hν]
    simp only [sub_zero]
    rw [integral_inner_sub_eq_of_isCoupling_of_centered hν hπ, ← hw]
  refine le_antisymm ?_ (le_csSup (kdrDiscrepancy_bddAbove μ ν) hmem)
  refine csSup_le (kdrDiscrepancy_nonempty μ ν) ?_
  rintro r ⟨π, hπ, rfl⟩
  rw [isCentered_iff.mp hν]
  simp only [sub_zero]
  rw [integral_inner_sub_eq_of_isCoupling_of_centered hν hπ]
  linarith [w2Sq_le_integral hπ]

private lemma kdrDiscrepancy_attained {d : ℕ} (μ ν : W2Space d) :
    ∃ π : Measure (Euc d × Euc d), isCoupling π μ ν ∧
      ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫ ∂π = kdrDiscrepancy μ ν := by
  rw [← kdrDiscrepancy_translate (-w2Mean ν) μ ν,
    kdrDiscrepancy_eq_of_centered (isCentered_translate_neg_mean ν)]
  obtain ⟨π, hπ, hw⟩ := exists_optimal_coupling_w2Sq (translate (-w2Mean ν) μ)
    (translate (-w2Mean ν) ν)
  obtain ⟨hcp, heq⟩ := integral_translate_coupling (w2Mean ν) hπ
  have htrans : ∀ ξ : W2Space d, translate (w2Mean ν) (translate (-w2Mean ν) ξ) = ξ := fun ξ ↦ by
    simpa only [neg_neg] using translate_neg_add_self (-w2Mean ν) ξ
  simp_rw [htrans] at hcp heq
  refine ⟨_, hcp, ?_⟩
  rw [heq]
  have hcent := isCentered_translate_neg_mean ν
  rw [isCentered_iff.mp hcent]
  simp only [sub_zero]
  rw [integral_inner_sub_eq_of_isCoupling_of_centered hcent hπ, ← hw]

theorem kdr_iff_discrepancy_nonneg {d : ℕ} {μ ν : W2Space d} :
    kdr μ ν ↔ 0 ≤ kdrDiscrepancy μ ν := by
  constructor
  · intro h
    obtain ⟨π, hπ, hint⟩ := kdr_iff.mp h
    rw [kdrDiscrepancy_def]
    exact le_csSup (kdrDiscrepancy_bddAbove μ ν) ⟨π, hπ, hint.symm⟩
  · intro hD
    obtain ⟨π_opt, hπ_opt, hI_opt⟩ := kdrDiscrepancy_attained μ ν
    let π_prod := (w2Measure μ).prod (w2Measure ν)
    have hπ_prod : isCoupling π_prod μ ν := isCoupling_prod μ ν
    set I_prod : ℝ := ∫ z : Euc d × Euc d, ⟪z.1 - w2Mean ν, z.2 - z.1⟫ ∂π_prod
    have hI_prod_le : I_prod ≤ 0 := by
      dsimp only [I_prod, π_prod]
      rw [integral_inner_sub_prod]
      linarith [w2Variance_nonneg μ, sq_nonneg ‖w2Mean μ - w2Mean ν‖]
    rcases eq_or_lt_of_le hD with hD0 | hDpos
    · exact kdr_iff.mpr ⟨π_opt, hπ_opt, hI_opt.trans hD0.symm⟩
    rcases eq_or_lt_of_le hI_prod_le with hP0 | hPneg
    · exact kdr_iff.mpr ⟨π_prod, hπ_prod, hP0⟩
    set D : ℝ := kdrDiscrepancy μ ν
    have hdenom : 0 < D - I_prod := sub_pos.mpr (hPneg.trans hDpos)
    let a : ℝ≥0 := ⟨D / (D - I_prod), div_nonneg hDpos.le hdenom.le⟩
    let b : ℝ≥0 := ⟨(-I_prod) / (D - I_prod), div_nonneg (neg_nonneg.mpr hPneg.le) hdenom.le⟩
    have hab : a + b = 1 := by
      ext
      rw [NNReal.coe_add, NNReal.coe_one]
      change D / (D - I_prod) + (-I_prod) / (D - I_prod) = 1
      field_simp [hdenom.ne']
      ring
    refine kdr_iff.mpr ⟨(a : ℝ≥0) • π_prod + (b : ℝ≥0) • π_opt, ?_, ?_⟩
    · exact isCoupling_iff.mpr
        (TauCeti.IsCoupling.smul_add_smul
          (isCoupling_iff.mp hπ_prod) (isCoupling_iff.mp hπ_opt) hab)
    · have : IsProbabilityMeasure π_prod := hπ_prod.isProbabilityMeasure
      have : IsProbabilityMeasure π_opt := hπ_opt.isProbabilityMeasure
      have hint1 : Integrable (fun z : Euc d × Euc d ↦ ⟪z.1 - w2Mean ν, z.2 - z.1⟫)
          ((a : ℝ≥0) • π_prod) :=
        (integrable_inner_sub_coupling hπ_prod (w2Mean ν)).smul_measure ENNReal.coe_ne_top
      have hint2 : Integrable (fun z : Euc d × Euc d ↦ ⟪z.1 - w2Mean ν, z.2 - z.1⟫)
          ((b : ℝ≥0) • π_opt) :=
        (integrable_inner_sub_coupling hπ_opt (w2Mean ν)).smul_measure ENNReal.coe_ne_top
      rw [integral_add_measure hint1 hint2, integral_smul_nnreal_measure,
        integral_smul_nnreal_measure, NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul,
        hI_opt]
      change (a : ℝ) * I_prod + (b : ℝ) * D = 0
      change (D / (D - I_prod)) * I_prod + ((-I_prod) / (D - I_prod)) * D = 0
      field_simp [hdenom.ne']
      ring

theorem kdr_iff_w2Sq_le {d : ℕ} {μ ν : W2Space d} (hν : isCentered ν) :
    kdr μ ν ↔ w2Sq μ ν ≤ w2SecondMoment ν - w2SecondMoment μ := by
  rw [kdr_iff_discrepancy_nonneg, kdrDiscrepancy_eq_of_centered hν]
  constructor <;> intro h <;> linarith

theorem kdr_iff_wiesel_at_self {d : ℕ} {μ ν : W2Space d} (hν : isCentered ν) :
    kdr μ ν ↔ w2Sq ν μ - w2Sq μ μ ≤ w2SecondMoment ν - w2SecondMoment μ := by
  rw [kdr_iff_w2Sq_le hν, w2Sq_self, sub_zero, w2Sq_comm]

end DiscrepancyAndWasserstein

section MomentBoundAndCompactness

theorem secondMoment_le_of_kdr {d : ℕ} {μ ν : W2Space d} (hν : isCentered ν) (h : kdr μ ν) :
    w2SecondMoment μ ≤ w2SecondMoment ν := by
  have hle := (kdr_iff_w2Sq_le hν).mp h
  linarith [w2Sq_nonneg μ ν]

theorem measure_norm_sq_ge_le_of_kdr {d : ℕ} {μ ν : W2Space d} (hν : isCentered ν)
    (h : kdr μ ν) {α : ℝ} (hα : 0 < α) :
    (w2Measure μ {x : Euc d | α ≤ ‖x‖ ^ 2}).toReal ≤ w2SecondMoment ν / α := by
  have hmarkov : α * (w2Measure μ {x : Euc d | α ≤ ‖x‖ ^ 2}).toReal ≤
      ∫ x : Euc d, ‖x‖ ^ 2 ∂(w2Measure μ) :=
    mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
      (w2Measure_integrable_norm_sq μ) α
  rw [← w2SecondMoment_def] at hmarkov
  have hle : α * (w2Measure μ {x : Euc d | α ≤ ‖x‖ ^ 2}).toReal ≤ w2SecondMoment ν :=
    hmarkov.trans (secondMoment_le_of_kdr hν h)
  exact (le_div_iff₀ hα).mpr (by linarith)

theorem ofReal_mul_measure_norm_sq_ge_le_of_kdr {d : ℕ} {μ ν : W2Space d} (hν : isCentered ν)
    (h : kdr μ ν) {α : ℝ} (hα : 0 < α) :
    ENNReal.ofReal α * w2Measure μ {x : Euc d | α ≤ ‖x‖ ^ 2} ≤
      ENNReal.ofReal (w2SecondMoment ν) := by
  have hle := measure_norm_sq_ge_le_of_kdr hν h hα
  have hfin : w2Measure μ {x : Euc d | α ≤ ‖x‖ ^ 2} ≠ ∞ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul hα.le]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀' hα).mp hle)

theorem isClosed_kdrSublevel {d : ℕ} (ν : W2Space d) : IsClosed (kdrSublevel ν) := by
  let ν₀ : W2Space d := translate (-w2Mean ν) ν
  have hν₀ : isCentered ν₀ := isCentered_translate_neg_mean ν
  have heq : kdrSublevel ν =
      (fun μ : W2Space d ↦
        w2Sq (translate (-w2Mean ν) μ) ν₀ + w2SecondMoment (translate (-w2Mean ν) μ)) ⁻¹'
        Set.Iic (w2SecondMoment ν₀) := by
    ext μ
    rw [mem_kdrSublevel_iff, ← kdr_translate_iff (-w2Mean ν) μ ν]
    change kdr (translate (-w2Mean ν) μ) ν₀ ↔ _
    rw [kdr_iff_w2Sq_le hν₀]
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor <;> intro h <;> linarith
  rw [heq]
  have hcont_trans : Continuous (translate (-w2Mean ν)) := continuous_translate (-w2Mean ν)
  have hcont_dist : Continuous (fun μ : W2Space d ↦ w2Sq (translate (-w2Mean ν) μ) ν₀) := by
    simp_rw [w2Sq_apply]
    exact (hcont_trans.dist continuous_const).pow 2
  have hcont_mom : Continuous (fun μ : W2Space d ↦ w2SecondMoment (translate (-w2Mean ν) μ)) :=
    continuous_w2SecondMoment.comp hcont_trans
  exact isClosed_Iic.preimage (hcont_dist.add hcont_mom)

theorem isClosed_isSupportedIn {d : ℕ} {Ω : Set (Euc d)} (hΩ : IsClosed Ω) :
    IsClosed {μ : W2Space d | isSupportedIn Ω μ} := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩne
  · have hempty : {μ : W2Space d | isSupportedIn (∅ : Set (Euc d)) μ} = ∅ := by
      ext μ; simp [isSupportedIn_iff]
    rw [hempty]
    exact isClosed_empty
  let gFun : Euc d → ℝ≥0 := fun x ↦ min 1 (Metric.infNndist x Ω)
  have hg_cont : Continuous gFun :=
    continuous_const.min (Metric.continuous_infNndist_pt Ω)
  have hg_bdd : ∀ x y : Euc d, dist (gFun x) (gFun y) ≤ 1 := fun x y ↦ by
    have hle1 : (gFun x : ℝ) ≤ 1 := by exact_mod_cast min_le_left (1 : ℝ≥0) _
    have hle2 : (gFun y : ℝ) ≤ 1 := by exact_mod_cast min_le_left (1 : ℝ≥0) _
    rw [NNReal.dist_eq, abs_le]
    constructor <;> linarith [(gFun x).coe_nonneg, (gFun y).coe_nonneg]
  let g : BoundedContinuousFunction (Euc d) ℝ≥0 := ⟨⟨gFun, hg_cont⟩, 1, hg_bdd⟩
  let S_prob : Set (ProbabilityMeasure (Euc d)) :=
    {μ | ∫⁻ x, (g x : ℝ≥0∞) ∂(μ : Measure (Euc d)) = 0}
  have hS_prob_closed : IsClosed S_prob :=
    isClosed_singleton.preimage
      (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction g)
  have heq : {μ : W2Space d | isSupportedIn Ω μ} = w2Proba ⁻¹' S_prob := by
    ext μ
    rw [Set.mem_ofPred_eq, isSupportedIn_iff_compl_eq_zero hΩ.measurableSet, Set.mem_preimage,
      Set.mem_ofPred_eq, w2Proba_toMeasure]
    have hm : AEMeasurable (fun x : Euc d ↦ (g x : ℝ≥0∞)) (w2Measure μ) :=
      (ENNReal.continuous_coe.comp hg_cont).measurable.aemeasurable
    rw [lintegral_eq_zero_iff' hm]
    have hae_iff : (∀ᵐ x ∂w2Measure μ, (g x : ℝ≥0∞) = 0) ↔ w2Measure μ Ωᶜ = 0 := by
      have hpt : ∀ x : Euc d, (g x : ℝ≥0∞) = 0 ↔ x ∈ Ω := fun x ↦ by
        change (min (1 : ℝ≥0) (Metric.infNndist x Ω) : ℝ≥0∞) = 0 ↔ x ∈ Ω
        rw [min_eq_iff]
        simp only [ENNReal.coe_eq_zero, one_ne_zero, false_and, false_or, ← NNReal.coe_eq_zero,
          Metric.coe_infNndist, ← hΩ.mem_iff_infDist_zero hΩne]
        refine ⟨And.left, fun h ↦ ⟨h, ?_⟩⟩
        exact ENNReal.coe_le_coe.mpr (NNReal.coe_le_coe.mp
          (by rw [Metric.coe_infNndist, (hΩ.mem_iff_infDist_zero hΩne).mp h]; norm_num))
      simp only [ae_iff, hpt]
      rfl
    exact hae_iff.symm
  rw [heq]
  exact hS_prob_closed.preimage continuous_w2Proba

theorem isClosed_kdrSublevelOn {d : ℕ} (ν : W2Space d) {Ω : Set (Euc d)} (hΩ : IsClosed Ω) :
    IsClosed (kdrSublevelOn ν Ω) := by
  have heq : kdrSublevelOn ν Ω = {μ : W2Space d | isSupportedIn Ω μ} ∩ kdrSublevel ν := by
    ext μ; simp [mem_kdrSublevelOn_iff, mem_kdrSublevel_iff]
  rw [heq]
  exact (isClosed_isSupportedIn hΩ).inter (isClosed_kdrSublevel ν)

theorem isTightMeasureSet_kdrSublevel {d : ℕ} {ν : W2Space d} (hν : isCentered ν) :
    IsTightMeasureSet {w2Measure μ | μ ∈ kdrSublevel ν} := by
  refine MeasureTheory.isTightMeasureSet_of_tendsto_measure_norm_gt ?_
  have hlim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (w2SecondMoment ν) / ENNReal.ofReal (r ^ 2))
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have hof : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2)) atTop (𝓝 ∞) :=
      ENNReal.tendsto_ofReal_atTop.comp hsq
    simpa using ENNReal.Tendsto.const_div hof (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ bot_le) ((eventually_gt_atTop (0 : ℝ)).mono fun r hr ↦ ?_)
  refine iSup₂_le fun m ⟨μ, hμ, hm⟩ ↦ hm ▸ ?_
  have hsub : {x : Euc d | r < ‖x‖} ⊆ {x : Euc d | r ^ 2 ≤ ‖x‖ ^ 2} := fun x hx ↦
    pow_le_pow_left₀ hr.le (le_of_lt hx) 2
  have hbound := ofReal_mul_measure_norm_sq_ge_le_of_kdr hν (mem_kdrSublevel_iff.mp hμ)
    (sq_pos_of_pos hr)
  refine (measure_mono hsub).trans ?_
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hr)).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact hbound

theorem isCompact_closure_w2Proba_kdrSublevel {d : ℕ} {ν : W2Space d} (hν : isCentered ν) :
    IsCompact (closure (w2Proba '' kdrSublevel ν)) := by
  refine _root_.isCompact_closure_of_isTightMeasureSet ?_
  have heq : {((m : ProbabilityMeasure (Euc d)) : Measure (Euc d)) |
      m ∈ w2Proba '' kdrSublevel ν} = {w2Measure μ | μ ∈ kdrSublevel ν} := by
    ext m; simp [w2Proba_toMeasure]
  rw [heq]
  exact isTightMeasureSet_kdrSublevel hν

private lemma exists_tail_lintegral_eq_zero_of_isCompact {d : ℕ} (ν : W2Space d)
    {Ω : Set (Euc d)} (hΩ : IsCompact Ω) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ≥0, ∀ μ ∈ kdrSublevelOn ν Ω,
      ∫⁻ y in {y | R ≤ nndist (0 : Euc d) y}, edist (0 : Euc d) y ^ (2 : ℝ≥0∞).toReal
        ∂((μ : ProbabilityMeasure (Euc d)) : Measure (Euc d)) ≤ ε := by
  intro ε _
  obtain ⟨r, hr⟩ := hΩ.isBounded.subset_ball (0 : Euc d)
  let R : ℝ≥0 := ⟨max r 0 + 1, by positivity⟩
  refine ⟨R, fun μ hμ ↦ ?_⟩
  have hsup : isSupportedIn Ω μ := (mem_kdrSublevelOn_iff.mp hμ).1
  have hnull : ((μ : ProbabilityMeasure (Euc d)) : Measure (Euc d)) Ωᶜ = 0 := by
    rw [← w2Measure_def]
    exact (isSupportedIn_iff_compl_eq_zero hΩ.isClosed.measurableSet).mp hsup
  have hsub : {y : Euc d | R ≤ nndist (0 : Euc d) y} ⊆ Ωᶜ := fun y hy hyΩ ↦ by
    have hball : dist y 0 < r := hr hyΩ
    have hR : (R : ℝ) ≤ dist (0 : Euc d) y := by
      have : ((R : ℝ≥0) : ℝ) ≤ (nndist (0 : Euc d) y : ℝ) := NNReal.coe_le_coe.mpr hy
      simpa only [coe_nndist] using this
    rw [dist_comm] at hR
    have hRval : (R : ℝ) = max r 0 + 1 := rfl
    linarith [le_max_left r 0]
  have hset0 : ((μ : ProbabilityMeasure (Euc d)) : Measure (Euc d))
      {y | R ≤ nndist (0 : Euc d) y} = 0 :=
    measure_mono_null hsub hnull
  rw [setLIntegral_measure_zero _ _ hset0]
  exact bot_le

open TauCeti.WassersteinSpace in
theorem isCompact_kdrSublevelOn {d : ℕ} (ν : W2Space d) {Ω : Set (Euc d)} (hΩ : IsCompact Ω) :
    IsCompact (kdrSublevelOn ν Ω) := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨one_le_two⟩
  rw [isCompact_iff_isClosed_isTightMeasureSet_and_exists_setLIntegral_edist_rpow_le
    ENNReal.ofNat_ne_top (0 : Euc d)]
  have htail := exists_tail_lintegral_eq_zero_of_isCompact ν hΩ
  exact ⟨isClosed_kdrSublevelOn ν hΩ.isClosed,
    isTightMeasureSet_of_exists_setLIntegral_edist_rpow_le 0 htail, htail⟩

theorem isCompact_w2Proba_kdrSublevelOn {d : ℕ} (ν : W2Space d) {Ω : Set (Euc d)}
    (hΩ : IsCompact Ω) :
    IsCompact (w2Proba '' kdrSublevelOn ν Ω) :=
  (isCompact_kdrSublevelOn ν hΩ).image continuous_w2Proba

theorem cor_Kan_order_compact {d : ℕ} {ν : W2Space d} (hν : isCentered ν) :
    IsCompact (closure (w2Proba '' kdrSublevel ν)) ∧
      ∀ {Ω : Set (Euc d)}, IsCompact Ω →
        IsCompact (w2Proba '' kdrSublevelOn ν Ω) ∧ IsCompact (kdrSublevelOn ν Ω) :=
  ⟨isCompact_closure_w2Proba_kdrSublevel hν,
    fun hΩ ↦ ⟨isCompact_w2Proba_kdrSublevelOn ν hΩ, isCompact_kdrSublevelOn ν hΩ⟩⟩

end MomentBoundAndCompactness

section SphereExample

private lemma nontrivial_euc_of_neZero (d : ℕ) [NeZero d] : Nontrivial (Euc d) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, 0, ?_⟩⟩
  intro h
  have h0 := congrArg (fun v : Euc d ↦ v ⟨0, NeZero.pos d⟩) h
  simp at h0

/-- Uniform probability measure on the sphere of radius `c` centered at the origin in $\R^d$
($d \ge 1$). -/
def sphereMeasure (d : ℕ) [NeZero d] (c : ℝ) : W2Space d :=
  have : Nontrivial (Euc d) := nontrivial_euc_of_neZero d
  let f : Metric.sphere (0 : Euc d) 1 → Euc d := fun x ↦ c • (x : Euc d)
  have hf : Measurable f := ((continuous_const_smul c).comp continuous_subtype_val).measurable
  let m : Measure (Euc d) := (TauCeti.Probability.uniformSphereMeasure (Euc d)).map f
  have : IsProbabilityMeasure m :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hm : TauCeti.HasFiniteMoment 2 m := by
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero
      ENNReal.ofNat_ne_top (0 : Euc d)]
    rw [lintegral_map (measurable_edist_right.pow_const _) hf]
    have hpt : (fun x : Metric.sphere (0 : Euc d) 1 ↦
        edist (0 : Euc d) (f x) ^ (2 : ℝ≥0∞).toReal) = fun _ ↦ ENNReal.ofReal (c ^ 2) := by
      ext x
      have hx : ‖(x : Euc d)‖ = 1 := by simp
      dsimp only [f]
      rw [edist_dist, dist_zero_left, norm_smul, Real.norm_eq_abs, hx, mul_one,
        ENNReal.toReal_ofNat, ENNReal.rpow_two]
      exact (ENNReal.ofReal_pow (abs_nonneg c) 2).symm.trans (congrArg ENNReal.ofReal (sq_abs c))
    rw [hpt, lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_ne_top
  mkW2 m hm

theorem w2Measure_sphereMeasure (d : ℕ) [NeZero d] (c : ℝ) :
    w2Measure (sphereMeasure d c) =
      (TauCeti.Probability.uniformSphereMeasure (Euc d)).map
        (fun x : Metric.sphere (0 : Euc d) 1 ↦ c • (x : Euc d)) := by
  rw [sphereMeasure, w2Measure_mkW2]

theorem w2Mean_sphereMeasure (d : ℕ) [NeZero d] (c : ℝ) :
    w2Mean (sphereMeasure d c) = 0 := by
  have : Nontrivial (Euc d) := nontrivial_euc_of_neZero d
  have hf : Measurable (fun x : Metric.sphere (0 : Euc d) 1 ↦ c • (x : Euc d)) :=
    ((continuous_const_smul c).comp continuous_subtype_val).measurable
  rw [w2Mean_apply, w2Measure_sphereMeasure]
  change ∫ x : Euc d, id x ∂_ = 0
  rw [integral_map hf.aemeasurable continuous_id.aestronglyMeasurable]
  simp only [id_eq]
  simp_rw [integral_smul, TauCeti.Probability.integral_coe_uniformSphereMeasure, smul_zero]

theorem isCentered_sphereMeasure (d : ℕ) [NeZero d] (c : ℝ) :
    isCentered (sphereMeasure d c) := by
  rw [isCentered_iff]
  exact w2Mean_sphereMeasure d c

theorem w2SecondMoment_sphereMeasure (d : ℕ) [NeZero d] (c : ℝ) :
    w2SecondMoment (sphereMeasure d c) = c ^ 2 := by
  have : Nontrivial (Euc d) := nontrivial_euc_of_neZero d
  have hf : Measurable (fun x : Metric.sphere (0 : Euc d) 1 ↦ c • (x : Euc d)) :=
    ((continuous_const_smul c).comp continuous_subtype_val).measurable
  have hnorm2 : AEStronglyMeasurable (fun x : Euc d ↦ ‖x‖ ^ 2)
      ((TauCeti.Probability.uniformSphereMeasure (Euc d)).map
        (fun x : Metric.sphere (0 : Euc d) 1 ↦ c • (x : Euc d))) :=
    (by fun_prop : Continuous fun x : Euc d ↦ ‖x‖ ^ 2).aestronglyMeasurable
  rw [w2SecondMoment_apply, w2Measure_sphereMeasure, integral_map hf.aemeasurable hnorm2]
  have hpt : (fun x : Metric.sphere (0 : Euc d) 1 ↦ ‖c • (x : Euc d)‖ ^ 2) = fun _ ↦ c ^ 2 := by
    ext x
    have hx : ‖(x : Euc d)‖ = 1 := by simp
    rw [norm_smul, Real.norm_eq_abs, hx, mul_one, sq_abs]
  rw [hpt, integral_const, probReal_univ, one_smul]

theorem integral_sphereMeasure {d : ℕ} [NeZero d] (c : ℝ) {f : Euc d → ℝ}
    (hf : Continuous f) :
    ∫ x : Euc d, f x ∂(w2Measure (sphereMeasure d c)) =
      ∫ u : Metric.sphere (0 : Euc d) 1, f (c • (u : Euc d))
        ∂(TauCeti.Probability.uniformSphereMeasure (Euc d)) := by
  have hmap : Measurable (fun x : Metric.sphere (0 : Euc d) 1 ↦ c • (x : Euc d)) :=
    ((continuous_const_smul c).comp continuous_subtype_val).measurable
  rw [w2Measure_sphereMeasure, integral_map hmap.aemeasurable hf.aestronglyMeasurable]

/-- Convex combination $(1 - t)\mu + t\nu$ in $\mathcal{P}_2(\mathbb{R}^d)$ for
$t \in [0, 1]$. -/
def convexCombW2 {d : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (μ ν : W2Space d) : W2Space d :=
  let a : ℝ≥0∞ := ENNReal.ofReal (1 - t)
  let b : ℝ≥0∞ := ENNReal.ofReal t
  have hab : a + b = 1 := by
    dsimp only [a, b]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0, sub_add_cancel, ENNReal.ofReal_one]
  have : IsProbabilityMeasure (a • w2Measure μ + b • w2Measure ν) :=
    TauCeti.MeasureTheory.isProbabilityMeasure_smul_add_smul hab (w2Measure μ) (w2Measure ν)
  have hm : TauCeti.HasFiniteMoment 2 (a • w2Measure μ + b • w2Measure ν) := by
    rw [TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero
      ENNReal.ofNat_ne_top (0 : Euc d)]
    have hμ := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero
      ENNReal.ofNat_ne_top (0 : Euc d) _).mp (w2Measure_hasFiniteMoment μ)
    have hν := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero
      ENNReal.ofNat_ne_top (0 : Euc d) _).mp (w2Measure_hasFiniteMoment ν)
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    exact (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμ.lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hν.lt_top⟩).ne
  mkW2 (a • w2Measure μ + b • w2Measure ν) hm

theorem w2Measure_convexCombW2 {d : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (μ ν : W2Space d) :
    w2Measure (convexCombW2 ht0 ht1 μ ν) =
      ENNReal.ofReal (1 - t) • w2Measure μ + ENNReal.ofReal t • w2Measure ν := by
  rw [convexCombW2, w2Measure_mkW2]

theorem integral_convexCombW2 {d : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (μ ν : W2Space d)
    {f : Euc d → ℝ} (hfμ : Integrable f (w2Measure μ)) (hfν : Integrable f (w2Measure ν)) :
    ∫ x : Euc d, f x ∂(w2Measure (convexCombW2 ht0 ht1 μ ν)) =
      (1 - t) * ∫ x : Euc d, f x ∂(w2Measure μ) + t * ∫ x : Euc d, f x ∂(w2Measure ν) := by
  rw [w2Measure_convexCombW2, integral_add_measure (hfμ.smul_measure ENNReal.ofReal_ne_top)
    (hfν.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr ht1),
    ENNReal.toReal_ofReal ht0]

theorem w2SecondMoment_convexCombW2 {d : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (μ ν : W2Space d) :
    w2SecondMoment (convexCombW2 ht0 ht1 μ ν) =
      (1 - t) * w2SecondMoment μ + t * w2SecondMoment ν := by
  rw [w2SecondMoment_apply, integral_convexCombW2 ht0 ht1 μ ν (w2Measure_integrable_norm_sq μ)
    (w2Measure_integrable_norm_sq ν), ← w2SecondMoment_def, ← w2SecondMoment_def]

/-- Two-shell spherical mixture $(1 - \lambda)\sigma_r + \lambda\sigma_R$ in
$\mathcal{P}_2(\mathbb{R}^d)$. -/
def sphereConvexComb (d : ℕ) [NeZero d] (r R lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    W2Space d :=
  convexCombW2 h0 h1 (sphereMeasure d r) (sphereMeasure d R)

theorem sphereConvexComb_def (d : ℕ) [NeZero d] (r R lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    sphereConvexComb d r R lam h0 h1 = convexCombW2 h0 h1 (sphereMeasure d r) (sphereMeasure d R) :=
  by rw [sphereConvexComb]

/-- Outer radius $R = \frac{1 + \sqrt{1 + 4(r - r^2)(\lambda^{-1} - 1)}}{2}$ for the
two-shell KDR sphere example. -/
def sphereExampleRadius (r lam : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * (r - r ^ 2) * (1 / lam - 1))) / 2

theorem sphereExampleRadius_def (r lam : ℝ) :
    sphereExampleRadius r lam = (1 + Real.sqrt (1 + 4 * (r - r ^ 2) * (1 / lam - 1))) / 2 := by
  rw [sphereExampleRadius]

theorem one_lt_sphereExampleRadius {r lam : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (h0 : 0 < lam)
    (h1 : lam < 1) :
    1 < sphereExampleRadius r lam := by
  rw [sphereExampleRadius_def]
  have hrr : 0 < r - r ^ 2 := by nlinarith
  have hlam : 0 < 1 / lam - 1 := by
    rw [sub_pos, one_div]
    exact (one_lt_inv₀ h0).mpr h1
  have hsqrt : 1 < Real.sqrt (1 + 4 * (r - r ^ 2) * (1 / lam - 1)) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  linarith

theorem sphereExampleRadius_quadratic {r lam : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (h0 : 0 < lam)
    (h1 : lam < 1) :
    lam * (sphereExampleRadius r lam ^ 2 - sphereExampleRadius r lam) =
      (1 - lam) * (r - r ^ 2) := by
  have hrr : 0 < r - r ^ 2 := by nlinarith
  have hlam : 0 < 1 / lam - 1 := by
    rw [sub_pos, one_div]
    exact (one_lt_inv₀ h0).mpr h1
  have harg : 0 ≤ 1 + 4 * (r - r ^ 2) * (1 / lam - 1) := by positivity
  have hsq : (2 * sphereExampleRadius r lam - 1) ^ 2 = 1 + 4 * (r - r ^ 2) * (1 / lam - 1) := by
    rw [sphereExampleRadius_def]
    have : 2 * ((1 + Real.sqrt (1 + 4 * (r - r ^ 2) * (1 / lam - 1))) / 2) - 1 =
        Real.sqrt (1 + 4 * (r - r ^ 2) * (1 / lam - 1)) := by ring
    rw [this, Real.sq_sqrt harg]
  field_simp [h0.ne'] at hsq ⊢
  nlinarith

theorem w2Sq_sphereConvexComb_sphereMeasure_one (d : ℕ) [NeZero d] {r R lam : ℝ}
    (hr : 0 ≤ r) (hR : 0 ≤ R) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    w2Sq (sphereConvexComb d r R lam h0 h1) (sphereMeasure d 1) =
      (1 - lam) * (r - 1) ^ 2 + lam * (R - 1) ^ 2 := by
  have : Nontrivial (Euc d) := nontrivial_euc_of_neZero d
  let σ := TauCeti.Probability.uniformSphereMeasure (Euc d)
  let gr : Metric.sphere (0 : Euc d) 1 → Euc d × Euc d := fun u ↦ (r • (u : Euc d), (u : Euc d))
  let gR : Metric.sphere (0 : Euc d) 1 → Euc d × Euc d := fun u ↦ (R • (u : Euc d), (u : Euc d))
  have hgr : Measurable gr :=
    (((continuous_const_smul r).comp continuous_subtype_val).prodMk
      continuous_subtype_val).measurable
  have hgR : Measurable gR :=
    (((continuous_const_smul R).comp continuous_subtype_val).prodMk
      continuous_subtype_val).measurable
  let π_r := σ.map gr
  let π_R := σ.map gR
  have hπ_r : isCoupling π_r (sphereMeasure d r) (sphereMeasure d 1) := by
    rw [isCoupling_iff, w2Measure_sphereMeasure, w2Measure_sphereMeasure]
    refine ⟨by rw [Measure.fst, Measure.map_map measurable_fst hgr]; rfl, ?_⟩
    rw [Measure.snd, Measure.map_map measurable_snd hgr]
    congr 1; ext u; simp [gr]
  have hπ_R : isCoupling π_R (sphereMeasure d R) (sphereMeasure d 1) := by
    rw [isCoupling_iff, w2Measure_sphereMeasure, w2Measure_sphereMeasure]
    refine ⟨by rw [Measure.fst, Measure.map_map measurable_fst hgR]; rfl, ?_⟩
    rw [Measure.snd, Measure.map_map measurable_snd hgR]
    congr 1; ext u; simp [gR]
  let π_rad := ENNReal.ofReal (1 - lam) • π_r + ENNReal.ofReal lam • π_R
  have hπ_rad : isCoupling π_rad (sphereConvexComb d r R lam h0 h1) (sphereMeasure d 1) := by
    rw [isCoupling_iff, sphereConvexComb_def, w2Measure_convexCombW2]
    have hsm : ENNReal.ofReal (1 - lam) • w2Measure (sphereMeasure d 1) +
        ENNReal.ofReal lam • w2Measure (sphereMeasure d 1) = w2Measure (sphereMeasure d 1) := by
      rw [← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr h1) h0, sub_add_cancel,
        ENNReal.ofReal_one, one_smul]
    rw [← hsm]
    exact ((isCoupling_iff.mp hπ_r).smul (ENNReal.ofReal (1 - lam))).add
      ((isCoupling_iff.mp hπ_R).smul (ENNReal.ofReal lam))
  have : IsProbabilityMeasure π_r := hπ_r.isProbabilityMeasure
  have : IsProbabilityMeasure π_R := hπ_R.isProbabilityMeasure
  have hcost_r : ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2 ∂π_r = (r - 1) ^ 2 := by
    have hcont : Continuous fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ 2 :=
      (continuous_fst.sub continuous_snd).norm.pow 2
    rw [integral_map hgr.aemeasurable hcont.aestronglyMeasurable]
    have hpt : (fun u : Metric.sphere (0 : Euc d) 1 ↦ ‖r • (u : Euc d) - (u : Euc d)‖ ^ 2) =
        fun _ ↦ (r - 1) ^ 2 := by
      ext u
      have hu : ‖(u : Euc d)‖ = 1 := by simp
      have : r • (u : Euc d) - (u : Euc d) = (r - 1) • (u : Euc d) := by rw [sub_smul, one_smul]
      rw [this, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
    rw [hpt, integral_const, probReal_univ, one_smul]
  have hcost_R : ∫ z : Euc d × Euc d, ‖z.1 - z.2‖ ^ 2 ∂π_R = (R - 1) ^ 2 := by
    have hcont : Continuous fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ 2 :=
      (continuous_fst.sub continuous_snd).norm.pow 2
    rw [integral_map hgR.aemeasurable hcont.aestronglyMeasurable]
    have hpt : (fun u : Metric.sphere (0 : Euc d) 1 ↦ ‖R • (u : Euc d) - (u : Euc d)‖ ^ 2) =
        fun _ ↦ (R - 1) ^ 2 := by
      ext u
      have hu : ‖(u : Euc d)‖ = 1 := by simp
      have : R • (u : Euc d) - (u : Euc d) = (R - 1) • (u : Euc d) := by rw [sub_smul, one_smul]
      rw [this, norm_smul, Real.norm_eq_abs, hu, mul_one, sq_abs]
    rw [hpt, integral_const, probReal_univ, one_smul]
  have hupper : w2Sq (sphereConvexComb d r R lam h0 h1) (sphereMeasure d 1) ≤
      (1 - lam) * (r - 1) ^ 2 + lam * (R - 1) ^ 2 := by
    refine (w2Sq_le_integral hπ_rad).trans_eq ?_
    have hi1 : Integrable (fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ 2)
        (ENNReal.ofReal (1 - lam) • π_r) :=
      (integrable_norm_sq_coupling hπ_r).smul_measure ENNReal.ofReal_ne_top
    have hi2 : Integrable (fun z : Euc d × Euc d ↦ ‖z.1 - z.2‖ ^ 2)
        (ENNReal.ofReal lam • π_R) :=
      (integrable_norm_sq_coupling hπ_R).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr h1),
      ENNReal.toReal_ofReal h0, hcost_r, hcost_R]
  obtain ⟨π_opt, hπ_opt, hopt_eq⟩ :=
    exists_optimal_coupling_w2Sq (sphereConvexComb d r R lam h0 h1) (sphereMeasure d 1)
  have htc := isCoupling_iff.mp hπ_opt
  have hlower : (1 - lam) * (r - 1) ^ 2 + lam * (R - 1) ^ 2 ≤
      w2Sq (sphereConvexComb d r R lam h0 h1) (sphereMeasure d 1) := by
    rw [hopt_eq]
    have : IsProbabilityMeasure π_opt := hπ_opt.isProbabilityMeasure
    have hae_y : ∀ᵐ z ∂π_opt, ‖z.2‖ = 1 := by
      have hm_set : MeasurableSet ({y : Euc d | ‖y‖ = 1} : Set (Euc d)) :=
        measurableSet_eq_fun measurable_norm measurable_const
      have hy : ∀ᵐ y ∂w2Measure (sphereMeasure d 1), ‖y‖ = 1 := by
        rw [w2Measure_sphereMeasure, ae_map_iff (by fun_prop) hm_set]
        exact .of_forall fun u ↦ by simp
      exact htc.measurePreserving_snd.quasiMeasurePreserving.ae hy
    have hae_le : ∀ᵐ z ∂π_opt, (‖z.1‖ - 1) ^ 2 ≤ ‖z.1 - z.2‖ ^ 2 := by
      filter_upwards [hae_y] with z hz
      rw [norm_sub_sq_real, hz, one_pow]
      have hcs : ⟪z.1, z.2⟫ ≤ ‖z.1‖ := by simpa [hz] using real_inner_le_norm z.1 z.2
      nlinarith
    have hint_rad : Integrable (fun z : Euc d × Euc d ↦ (‖z.1‖ - 1) ^ 2) π_opt := by
      have hsub : Integrable (fun x : Euc d ↦ (‖x‖ - 1) ^ 2)
          (w2Measure (sphereConvexComb d r R lam h0 h1)) := by
        have hm1 : MemLp (fun x : Euc d ↦ ‖x‖ - 1) 2
            (w2Measure (sphereConvexComb d r R lam h0 h1)) :=
          (w2Measure_memLp_id _).norm.sub (memLp_const 1)
        simpa only [Real.norm_eq_abs, sq_abs] using hm1.integrable_norm_pow two_ne_zero
      exact htc.integrable_comp_fst hsub
    have heval : ∫ z : Euc d × Euc d, (‖z.1‖ - 1) ^ 2 ∂π_opt =
        (1 - lam) * (r - 1) ^ 2 + lam * (R - 1) ^ 2 := by
      have hmeas : AEStronglyMeasurable (fun x : Euc d ↦ (‖x‖ - 1) ^ 2)
          (w2Measure (sphereConvexComb d r R lam h0 h1)) :=
        ((continuous_norm.sub continuous_const).pow 2).aestronglyMeasurable
      rw [htc.integral_comp_fst hmeas, sphereConvexComb_def]
      have hint_sph : ∀ c : ℝ,
          Integrable (fun x : Euc d ↦ (‖x‖ - 1) ^ 2) (w2Measure (sphereMeasure d c)) := by
        intro c
        have hm : MemLp (fun x : Euc d ↦ ‖x‖ - 1) 2 (w2Measure (sphereMeasure d c)) :=
          (w2Measure_memLp_id _).norm.sub (memLp_const 1)
        simpa only [Real.norm_eq_abs, sq_abs] using hm.integrable_norm_pow two_ne_zero
      have heval_sph : ∀ c : ℝ, 0 ≤ c →
          ∫ x : Euc d, (‖x‖ - 1) ^ 2 ∂(w2Measure (sphereMeasure d c)) = (c - 1) ^ 2 := by
        intro c hc
        rw [integral_sphereMeasure c (f := fun x : Euc d ↦ (‖x‖ - 1) ^ 2)
          ((continuous_norm.sub continuous_const).pow 2)]
        have hpt : (fun u : Metric.sphere (0 : Euc d) 1 ↦ (‖c • (u : Euc d)‖ - 1) ^ 2) =
            fun _ ↦ (c - 1) ^ 2 := by
          ext u
          have hu : ‖(u : Euc d)‖ = 1 := by simp
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, hu, mul_one]
        rw [hpt, integral_const, probReal_univ, one_smul]
      rw [integral_convexCombW2 h0 h1 _ _ (hint_sph r) (hint_sph R), heval_sph r hr,
        heval_sph R hR]
    rw [← heval]
    exact integral_mono_ae hint_rad (integrable_norm_sq_coupling hπ_opt) hae_le
  exact le_antisymm hupper hlower

theorem kdr_sphereConvexComb_sphereMeasure_one (d : ℕ) [NeZero d] {r lam : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (h0 : 0 < lam) (h1 : lam < 1) :
    kdr (sphereConvexComb d r (sphereExampleRadius r lam) lam h0.le h1.le) (sphereMeasure d 1) := by
  have hcent : isCentered (sphereMeasure d 1) := isCentered_sphereMeasure d 1
  rw [kdr_iff_w2Sq_le hcent]
  have hR_pos : 0 ≤ sphereExampleRadius r lam :=
    (zero_lt_one.trans (one_lt_sphereExampleRadius hr0 hr1 h0 h1)).le
  rw [w2Sq_sphereConvexComb_sphereMeasure_one d hr0.le hR_pos h0.le h1.le,
    w2SecondMoment_sphereMeasure, sphereConvexComb_def, w2SecondMoment_convexCombW2,
    w2SecondMoment_sphereMeasure, w2SecondMoment_sphereMeasure]
  have hquad := sphereExampleRadius_quadratic hr0 hr1 h0 h1
  linarith

theorem not_convexOrder_sphereConvexComb_sphereMeasure_one (d : ℕ) [NeZero d] {r lam : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (h0 : 0 < lam) (h1 : lam < 1) :
    ¬ convexOrder (sphereConvexComb d r (sphereExampleRadius r lam) lam h0.le h1.le)
      (sphereMeasure d 1) := by
  intro hcx
  set R := sphereExampleRadius r lam
  have hR1 : 1 < R := one_lt_sphereExampleRadius hr0 hr1 h0 h1
  let f : Euc d → ℝ := fun x ↦ max (‖x‖ - 1) 0
  have hf_cont : Continuous f := (continuous_norm.sub continuous_const).max continuous_const
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
      (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb])
    have h1 : ‖a • x + b • y‖ - 1 ≤ a * max (‖x‖ - 1) 0 + b * max (‖y‖ - 1) 0 := by
      have hx : ‖x‖ - 1 ≤ max (‖x‖ - 1) 0 := le_max_left _ _
      have hy : ‖y‖ - 1 ≤ max (‖y‖ - 1) 0 := le_max_left _ _
      nlinarith
    have h2 : (0 : ℝ) ≤ a * max (‖x‖ - 1) 0 + b * max (‖y‖ - 1) 0 := by
      have hx : (0 : ℝ) ≤ max (‖x‖ - 1) 0 := le_max_right _ _
      have hy : (0 : ℝ) ≤ max (‖y‖ - 1) 0 := le_max_right _ _
      positivity
    exact max_le h1 h2
  have hint_f : ∀ μ : W2Space d, Integrable f (w2Measure μ) := by
    intro μ
    have hnorm : Integrable (fun x : Euc d ↦ ‖x‖ + 1) (w2Measure μ) :=
      (w2Measure_integrable_id μ).norm.add (integrable_const 1)
    refine hnorm.mono' hf_cont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [norm_nonneg x]) (by linarith [norm_nonneg x])
  have hle := (convexOrder_iff.mp hcx).integral_le hf_conv hf_cont (hint_f _) (hint_f _)
  have hν_int : ∫ y : Euc d, f y ∂(w2Measure (sphereMeasure d 1)) = 0 := by
    rw [integral_sphereMeasure 1 hf_cont]
    have hpt : (fun u : Metric.sphere (0 : Euc d) 1 ↦ f ((1 : ℝ) • (u : Euc d))) =
        fun _ ↦ 0 := by
      ext u
      have hu : ‖(u : Euc d)‖ = 1 := by simp
      simp [f, hu]
    rw [hpt, integral_zero]
  have hμ_int : ∫ x : Euc d, f x ∂(w2Measure (sphereConvexComb d r R lam h0.le h1.le)) =
      lam * (R - 1) := by
    rw [sphereConvexComb_def, integral_convexCombW2 h0.le h1.le _ _ (hint_f _) (hint_f _),
      integral_sphereMeasure r hf_cont, integral_sphereMeasure R hf_cont]
    have hptr : (fun u : Metric.sphere (0 : Euc d) 1 ↦ f (r • (u : Euc d))) = fun _ ↦ 0 := by
      ext u
      have hu : ‖(u : Euc d)‖ = 1 := by simp
      simp [f, norm_smul, abs_of_pos hr0, hu, hr1.le]
    have hptR : (fun u : Metric.sphere (0 : Euc d) 1 ↦ f (R • (u : Euc d))) =
        fun _ ↦ R - 1 := by
      ext u
      have hu : ‖(u : Euc d)‖ = 1 := by simp
      have hR0 : 0 ≤ R := (zero_lt_one.trans hR1).le
      simp [f, norm_smul, abs_of_nonneg hR0, hu, hR1.le]
    rw [hptr, integral_zero, mul_zero, zero_add, hptR, integral_const, probReal_univ, one_smul]
  rw [hν_int, hμ_int] at hle
  have hpos : 0 < lam * (R - 1) := mul_pos h0 (sub_pos.mpr hR1)
  linarith

/-- Sequence $\mu_k = (1 - \lambda_k)\sigma_{1/2} + \lambda_k\sigma_{R_k}$ with
$\lambda_k = \frac{1}{k+2}$ in $\mathcal{M}_{\sigma_1}^K$. -/
def sphereCounterexampleSeq (d : ℕ) [NeZero d] (k : ℕ) : W2Space d :=
  let lam : ℝ := 1 / ((k : ℝ) + 2)
  have h0 : 0 ≤ lam := by positivity
  have h1 : lam ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  sphereConvexComb d (1 / 2) (sphereExampleRadius (1 / 2) lam) lam h0 h1

theorem sphereCounterexampleSeq_mem_kdrSublevel (d : ℕ) [NeZero d] (k : ℕ) :
    sphereCounterexampleSeq d k ∈ kdrSublevel (sphereMeasure d 1) := by
  rw [sphereCounterexampleSeq, mem_kdrSublevel_iff]
  have h0 : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
  have h1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  exact kdr_sphereConvexComb_sphereMeasure_one d (by norm_num) (by norm_num) h0 h1

private lemma tendsto_inv_add_two :
    Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
  convert h using 1
  ext k
  dsimp only [Function.comp_apply]
  field_simp
  rw [Nat.cast_add, Nat.cast_one]
  ring

theorem tendsto_w2Proba_sphereCounterexampleSeq (d : ℕ) [NeZero d] :
    Tendsto (fun k ↦ w2Proba (sphereCounterexampleSeq d k)) atTop
      (𝓝 (w2Proba (sphereMeasure d (1 / 2)))) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hf_bound : ∀ k : ℕ, ‖∫ x : Euc d, f x ∂(w2Measure
      (sphereMeasure d (sphereExampleRadius (1 / 2) (1 / ((k : ℝ) + 2)))))‖ ≤ ‖f‖ := fun k ↦ by
    calc ‖∫ x : Euc d, f x ∂(w2Measure _)‖
        ≤ ∫ x : Euc d, ‖f x‖ ∂(w2Measure _) := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : Euc d, ‖f‖ ∂(w2Measure _) :=
          integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const _)
            (.of_forall fun x ↦ f.norm_coe_le_norm x)
      _ = ‖f‖ := by rw [integral_const, probReal_univ, one_smul]
  have hlam := tendsto_inv_add_two
  have hterm1 : Tendsto (fun k : ℕ ↦ (1 - (1 : ℝ) / ((k : ℝ) + 2)) *
      ∫ x : Euc d, f x ∂(w2Measure (sphereMeasure d (1 / 2)))) atTop
      (𝓝 ((1 - 0) * ∫ x : Euc d, f x ∂(w2Measure (sphereMeasure d (1 / 2))))) :=
    (tendsto_const_nhds.sub hlam).mul tendsto_const_nhds
  rw [sub_zero, one_mul] at hterm1
  have hterm2 : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 2)) *
      ∫ x : Euc d, f x ∂(w2Measure
        (sphereMeasure d (sphereExampleRadius (1 / 2) (1 / ((k : ℝ) + 2)))))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun k : ℕ ↦ ((1 : ℝ) / ((k : ℝ) + 2)) * ‖f‖) atTop (𝓝 0) := by
      simpa using hlam.mul_const ‖f‖
    refine squeeze_zero_norm (fun k ↦ ?_) hmul
    rw [norm_mul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hf_bound k) (by positivity)
  have heval : ∀ k : ℕ,
      ∫ x : Euc d, f x ∂(w2Proba (sphereCounterexampleSeq d k) : Measure (Euc d)) =
        (1 - (1 : ℝ) / ((k : ℝ) + 2)) * ∫ x : Euc d, f x ∂(w2Measure (sphereMeasure d (1 / 2))) +
          ((1 : ℝ) / ((k : ℝ) + 2)) * ∫ x : Euc d, f x ∂(w2Measure
            (sphereMeasure d (sphereExampleRadius (1 / 2) (1 / ((k : ℝ) + 2))))) := by
    intro k
    rw [w2Proba_toMeasure, sphereCounterexampleSeq, sphereConvexComb_def]
    exact integral_convexCombW2 _ _ _ _ (f.integrable _) (f.integrable _)
  simp_rw [heval]
  simpa only [w2Proba_toMeasure, add_zero] using hterm1.add hterm2

theorem tendsto_w2SecondMoment_sphereCounterexampleSeq (d : ℕ) [NeZero d] :
    Tendsto (fun k ↦ w2SecondMoment (sphereCounterexampleSeq d k)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hlam := tendsto_inv_add_two
  have heval : ∀ k : ℕ, w2SecondMoment (sphereCounterexampleSeq d k) =
      (1 - (1 : ℝ) / ((k : ℝ) + 2)) / 2 +
        ((1 : ℝ) / ((k : ℝ) + 2) + Real.sqrt ((1 : ℝ) / ((k : ℝ) + 2))) / 2 := by
    intro k
    set lam : ℝ := 1 / ((k : ℝ) + 2)
    have h0 : 0 < lam := by positivity
    have h1 : lam < 1 := by
      rw [div_lt_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [sphereCounterexampleSeq, sphereConvexComb_def, w2SecondMoment_convexCombW2,
      w2SecondMoment_sphereMeasure, w2SecondMoment_sphereMeasure]
    have hquad := sphereExampleRadius_quadratic (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) h0 h1
    have hlamR : lam * sphereExampleRadius (1 / 2) lam = (lam + Real.sqrt lam) / 2 := by
      rw [sphereExampleRadius_def]
      have hsub : (1 / 2 : ℝ) - (1 / 2) ^ 2 = 1 / 4 := by norm_num
      rw [hsub]
      have : lam * Real.sqrt (1 + 4 * (1 / 4 : ℝ) * (1 / lam - 1)) = Real.sqrt lam := by
        have h1eq : 1 + 4 * (1 / 4 : ℝ) * (1 / lam - 1) = 1 / lam := by ring
        rw [h1eq, ← Real.sqrt_sq h0.le, ← Real.sqrt_mul (sq_nonneg lam)]
        congr 1
        field_simp [h0.ne']
        exact (Real.sq_sqrt (sq_nonneg lam)).symm
      linarith
    have hlamR2 : lam * sphereExampleRadius (1 / 2) lam ^ 2 =
        (lam + Real.sqrt lam) / 2 + (1 - lam) * (1 / 4) := by linarith
    linarith
  simp_rw [heval]
  have h1 : Tendsto (fun k : ℕ ↦ (1 - (1 : ℝ) / ((k : ℝ) + 2)) / 2) atTop (𝓝 ((1 - 0) / 2)) :=
    (tendsto_const_nhds.sub hlam).div_const 2
  have h2 : Tendsto (fun k : ℕ ↦
      ((1 : ℝ) / ((k : ℝ) + 2) + Real.sqrt ((1 : ℝ) / ((k : ℝ) + 2))) / 2)
      atTop (𝓝 ((0 + Real.sqrt 0) / 2)) :=
    (hlam.add (Real.continuous_sqrt.tendsto 0 |>.comp hlam)).div_const 2
  simpa using h1.add h2

theorem not_tendsto_sphereCounterexampleSeq (d : ℕ) [NeZero d] :
    ¬ Tendsto (sphereCounterexampleSeq d) atTop (𝓝 (sphereMeasure d (1 / 2))) := by
  intro hlim
  have hm := continuous_w2SecondMoment.continuousAt.tendsto.comp hlim
  have heq := tendsto_nhds_unique hm (tendsto_w2SecondMoment_sphereCounterexampleSeq d)
  rw [w2SecondMoment_sphereMeasure] at heq; norm_num at heq

theorem not_isCompact_kdrSublevel_sphereMeasure_one (d : ℕ) [NeZero d] :
    ¬ IsCompact (kdrSublevel (sphereMeasure d 1)) := by
  intro hcomp
  obtain ⟨η, -, ψ, hψ, hlim⟩ :=
    hcomp.tendsto_subseq (fun k ↦ sphereCounterexampleSeq_mem_kdrSublevel d k)
  have hw_sub : Tendsto (fun k ↦ w2Proba (sphereCounterexampleSeq d (ψ k))) atTop
      (𝓝 (w2Proba η)) :=
    continuous_w2Proba.continuousAt.tendsto.comp hlim
  have hw_orig : Tendsto (fun k ↦ w2Proba (sphereCounterexampleSeq d (ψ k))) atTop
      (𝓝 (w2Proba (sphereMeasure d (1 / 2)))) :=
    (tendsto_w2Proba_sphereCounterexampleSeq d).comp hψ.tendsto_atTop
  have hproba_eq : w2Proba η = w2Proba (sphereMeasure d (1 / 2)) :=
    tendsto_nhds_unique hw_sub hw_orig
  have hη : η = sphereMeasure d (1 / 2) := by
    apply w2_ext; simpa [w2Proba_toMeasure] using congrArg ProbabilityMeasure.toMeasure hproba_eq
  have hm_sub : Tendsto (fun k ↦ w2SecondMoment (sphereCounterexampleSeq d (ψ k))) atTop
      (𝓝 (w2SecondMoment η)) :=
    continuous_w2SecondMoment.continuousAt.tendsto.comp hlim
  have hm_orig : Tendsto (fun k ↦ w2SecondMoment (sphereCounterexampleSeq d (ψ k))) atTop
      (𝓝 (1 / 2 : ℝ)) :=
    (tendsto_w2SecondMoment_sphereCounterexampleSeq d).comp hψ.tendsto_atTop
  have heq := tendsto_nhds_unique hm_sub hm_orig
  rw [hη, w2SecondMoment_sphereMeasure] at heq; norm_num at heq

end SphereExample

section TransitivityCounterexamples

private def twoPointW2 {d : ℕ} (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (x y : Euc d) : W2Space d :=
  convexCombW2 hb (by linarith) (diracW2 x) (diracW2 y)

private lemma w2Measure_twoPointW2 {d : ℕ} (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (x y : Euc d) :
    w2Measure (twoPointW2 a b ha hb hab x y) =
      ENNReal.ofReal a • Measure.dirac x + ENNReal.ofReal b • Measure.dirac y := by
  have h1b : 1 - b = a := by linarith
  rw [twoPointW2, w2Measure_convexCombW2, h1b, w2Measure_diracW2, w2Measure_diracW2]

private lemma integrable_twoPointW2 {d : ℕ} (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (x y : Euc d) (f : Euc d → ℝ) :
    Integrable f (w2Measure (twoPointW2 a b ha hb hab x y)) := by
  have hfx : Integrable f (Measure.dirac x) := integrable_dirac (by simp)
  have hfy : Integrable f (Measure.dirac y) := integrable_dirac (by simp)
  rw [w2Measure_twoPointW2]
  exact (hfx.smul_measure ENNReal.ofReal_ne_top).add_measure
    (hfy.smul_measure ENNReal.ofReal_ne_top)

private lemma integral_twoPointW2 {d : ℕ} (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (x y : Euc d) (f : Euc d → ℝ) :
    ∫ z : Euc d, f z ∂(w2Measure (twoPointW2 a b ha hb hab x y)) = a * f x + b * f y := by
  have h1b : 1 - b = a := by linarith
  rw [twoPointW2, integral_convexCombW2 (f := f) hb (by linarith) _ _
    (by rw [w2Measure_diracW2]; exact integrable_dirac eNorm_lt_top)
    (by rw [w2Measure_diracW2]; exact integrable_dirac eNorm_lt_top),
    h1b, w2Measure_diracW2, w2Measure_diracW2, integral_dirac, integral_dirac]

private lemma ae_mem_twoPointW2 {d : ℕ} (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (x y : Euc d) :
    ∀ᵐ z ∂(w2Measure (twoPointW2 a b ha hb hab x y)), z = x ∨ z = y := by
  rw [ae_iff, w2Measure_twoPointW2]
  simp

private def equalThirdsW2 {d : ℕ} (x y z : Euc d) : W2Space d :=
  convexCombW2 (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
    (twoPointW2 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) x y) (diracW2 z)

private lemma w2Measure_equalThirdsW2 {d : ℕ} (x y z : Euc d) :
    w2Measure (equalThirdsW2 x y z) =
      ENNReal.ofReal (1 / 3) • Measure.dirac x +
        ENNReal.ofReal (1 / 3) • Measure.dirac y +
        ENNReal.ofReal (1 / 3) • Measure.dirac z := by
  have h13 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  have h23 : ENNReal.ofReal (2 / 3) * ENNReal.ofReal (1 / 2) = ENNReal.ofReal (1 / 3) := by
    rw [← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [equalThirdsW2, w2Measure_convexCombW2, h13, w2Measure_twoPointW2, w2Measure_diracW2,
    smul_add, smul_smul, smul_smul, h23]

private lemma integral_equalThirdsW2 {d : ℕ} (x y z : Euc d) (f : Euc d → ℝ) :
    ∫ w : Euc d, f w ∂(w2Measure (equalThirdsW2 x y z)) =
      (1 / 3) * f x + (1 / 3) * f y + (1 / 3) * f z := by
  have h13 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
  have hi1 : Integrable f (w2Measure (diracW2 z)) := by
    rw [w2Measure_diracW2]
    exact integrable_dirac eNorm_lt_top
  rw [equalThirdsW2, integral_convexCombW2 (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num) _ _
    (integrable_twoPointW2 _ _ _ _ _ x y f) hi1, h13, integral_twoPointW2,
    w2Measure_diracW2, integral_dirac]
  ring

private def twoPointCoupling {d : ℕ} (a b : ℝ) (z₁ z₂ : Euc d × Euc d) :
    Measure (Euc d × Euc d) :=
  ENNReal.ofReal a • Measure.dirac z₁ + ENNReal.ofReal b • Measure.dirac z₂

private lemma fst_twoPointCoupling {d : ℕ} (a b : ℝ) (z₁ z₂ : Euc d × Euc d) :
    (twoPointCoupling a b z₁ z₂).fst =
      ENNReal.ofReal a • Measure.dirac z₁.1 + ENNReal.ofReal b • Measure.dirac z₂.1 := by
  rw [twoPointCoupling, Measure.fst, Measure.map_add _ _ measurable_fst,
    Measure.map_smul, Measure.map_smul, Measure.map_dirac z₁, Measure.map_dirac z₂] <;>
    exact measurable_fst.aemeasurable

private lemma snd_twoPointCoupling {d : ℕ} (a b : ℝ) (z₁ z₂ : Euc d × Euc d) :
    (twoPointCoupling a b z₁ z₂).snd =
      ENNReal.ofReal a • Measure.dirac z₁.2 + ENNReal.ofReal b • Measure.dirac z₂.2 := by
  rw [twoPointCoupling, Measure.snd, Measure.map_add _ _ measurable_snd,
    Measure.map_smul, Measure.map_smul, Measure.map_dirac z₁, Measure.map_dirac z₂] <;>
    exact measurable_snd.aemeasurable

private lemma integral_twoPointCoupling {d : ℕ} (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (z₁ z₂ : Euc d × Euc d) (f : Euc d × Euc d → ℝ) :
    ∫ q : Euc d × Euc d, f q ∂(twoPointCoupling a b z₁ z₂) = a * f z₁ + b * f z₂ := by
  rw [twoPointCoupling, integral_add_measure
    ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

private def equalThirdsCoupling {d : ℕ} (z₁ z₂ z₃ : Euc d × Euc d) :
    Measure (Euc d × Euc d) :=
  ENNReal.ofReal (1 / 3) • Measure.dirac z₁ +
    ENNReal.ofReal (1 / 3) • Measure.dirac z₂ +
    ENNReal.ofReal (1 / 3) • Measure.dirac z₃

private lemma fst_equalThirdsCoupling {d : ℕ} (z₁ z₂ z₃ : Euc d × Euc d) :
    (equalThirdsCoupling z₁ z₂ z₃).fst =
      ENNReal.ofReal (1 / 3) • Measure.dirac z₁.1 +
        ENNReal.ofReal (1 / 3) • Measure.dirac z₂.1 +
        ENNReal.ofReal (1 / 3) • Measure.dirac z₃.1 := by
  rw [equalThirdsCoupling, Measure.fst, Measure.map_add _ _ measurable_fst,
    Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul,
    Measure.map_smul, Measure.map_dirac z₁, Measure.map_dirac z₂, Measure.map_dirac z₃] <;>
    exact measurable_fst.aemeasurable

private lemma snd_equalThirdsCoupling {d : ℕ} (z₁ z₂ z₃ : Euc d × Euc d) :
    (equalThirdsCoupling z₁ z₂ z₃).snd =
      ENNReal.ofReal (1 / 3) • Measure.dirac z₁.2 +
        ENNReal.ofReal (1 / 3) • Measure.dirac z₂.2 +
        ENNReal.ofReal (1 / 3) • Measure.dirac z₃.2 := by
  rw [equalThirdsCoupling, Measure.snd, Measure.map_add _ _ measurable_snd,
    Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul,
    Measure.map_smul, Measure.map_dirac z₁, Measure.map_dirac z₂, Measure.map_dirac z₃] <;>
    exact measurable_snd.aemeasurable

private lemma integral_equalThirdsCoupling {d : ℕ} (z₁ z₂ z₃ : Euc d × Euc d)
    (f : Euc d × Euc d → ℝ) :
    ∫ q : Euc d × Euc d, f q ∂(equalThirdsCoupling z₁ z₂ z₃) =
      (1 / 3) * f z₁ + (1 / 3) * f z₂ + (1 / 3) * f z₃ := by
  have hi1 : Integrable f (ENNReal.ofReal (1 / 3) • Measure.dirac z₁) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hi2 : Integrable f (ENNReal.ofReal (1 / 3) • Measure.dirac z₂) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hi3 : Integrable f (ENNReal.ofReal (1 / 3) • Measure.dirac z₃) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [equalThirdsCoupling, integral_add_measure (hi1.add_measure hi2) hi3,
    integral_add_measure hi1 hi2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (by norm_num)]

private lemma isCentered_of_forall_coord {d : ℕ} (μ : W2Space d)
    (h : ∀ i : Fin d, ∫ x : Euc d, x i ∂(w2Measure μ) = 0) :
    isCentered μ := by
  rw [isCentered_iff, w2Mean_apply]
  ext i
  exact (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj (𝕜 := ℝ) i)
    (w2Measure_integrable_id μ)).symm.trans (h i)

private def vec1 (t : ℝ) : Euc 1 := EuclideanSpace.single 0 t

private lemma norm_sq_vec1 (t : ℝ) : ‖vec1 t‖ ^ 2 = t ^ 2 := by
  rw [vec1, PiLp.norm_single, Real.norm_eq_abs, sq_abs]

private lemma norm_sq_sub_vec1 (s t : ℝ) : ‖vec1 s - vec1 t‖ ^ 2 = (s - t) ^ 2 := by
  have h : vec1 s - vec1 t = vec1 (s - t) := by
    ext i
    fin_cases i
    simp [vec1]
  rw [h, norm_sq_vec1]

private def vec2 (x y : ℝ) : Euc 2 := WithLp.toLp 2 ![x, y]

private lemma norm_sq_vec2 (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [vec2, EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private lemma norm_sq_sub_vec2 (x₁ y₁ x₂ y₂ : ℝ) :
    ‖vec2 x₁ y₁ - vec2 x₂ y₂‖ ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  have h : vec2 x₁ y₁ - vec2 x₂ y₂ = vec2 (x₁ - x₂) (y₁ - y₂) := by
    ext i
    fin_cases i <;> simp [vec2]
  rw [h, norm_sq_vec2]

private lemma one_third_add_one_third :
    ENNReal.ofReal (1 / 3 : ℝ) + ENNReal.ofReal (1 / 3 : ℝ) = ENNReal.ofReal (2 / 3 : ℝ) := by
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- 1D counterexample measure $\mu = \frac{1}{3}\delta_{-4} + \frac{2}{3}\delta_2$. -/
def ex1D_mu : W2Space 1 :=
  twoPointW2 (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num) (vec1 (-4)) (vec1 2)

/-- 1D counterexample measure $\nu = \frac{1}{3}\delta_{-4} + \frac{1}{3}\delta_0 +
\frac{1}{3}\delta_4$. -/
def ex1D_nu : W2Space 1 :=
  equalThirdsW2 (vec1 (-4)) (vec1 0) (vec1 4)

/-- 1D counterexample measure $\theta = \frac{2}{3}\delta_{-3} + \frac{1}{3}\delta_6$. -/
def ex1D_theta : W2Space 1 :=
  twoPointW2 (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (vec1 (-3)) (vec1 6)

theorem kdr_not_transitive_dim_one :
    ∃ μ ν θ : W2Space 1,
      isCentered μ ∧ isCentered ν ∧ isCentered θ ∧ kdr μ ν ∧ kdr ν θ ∧ ¬ kdr μ θ := by
  have hc_mu : isCentered ex1D_mu := isCentered_of_forall_coord ex1D_mu fun i ↦ by
    fin_cases i; rw [ex1D_mu, integral_twoPointW2]; simp [vec1]; norm_num
  have hc_nu : isCentered ex1D_nu := isCentered_of_forall_coord ex1D_nu fun i ↦ by
    fin_cases i; rw [ex1D_nu, integral_equalThirdsW2]; simp [vec1]
  have hc_th : isCentered ex1D_theta := isCentered_of_forall_coord ex1D_theta fun i ↦ by
    fin_cases i; rw [ex1D_theta, integral_twoPointW2]; simp [vec1]; norm_num
  have hm_mu : w2SecondMoment ex1D_mu = 8 := by
    rw [w2SecondMoment_apply, ex1D_mu, integral_twoPointW2, norm_sq_vec1, norm_sq_vec1]; norm_num
  have hm_nu : w2SecondMoment ex1D_nu = 32 / 3 := by
    rw [w2SecondMoment_apply, ex1D_nu, integral_equalThirdsW2, norm_sq_vec1, norm_sq_vec1,
      norm_sq_vec1]; norm_num
  have hm_th : w2SecondMoment ex1D_theta = 18 := by
    rw [w2SecondMoment_apply, ex1D_theta, integral_twoPointW2, norm_sq_vec1, norm_sq_vec1]; norm_num
  have hk12 : kdr ex1D_mu ex1D_nu := by
    rw [kdr_iff_w2Sq_le hc_nu, hm_nu, hm_mu]
    let π := equalThirdsCoupling (vec1 (-4), vec1 (-4)) (vec1 2, vec1 0) (vec1 2, vec1 4)
    have hcp : isCoupling π ex1D_mu ex1D_nu := by
      rw [isCoupling_iff]
      exact ⟨by rw [fst_equalThirdsCoupling, ex1D_mu, w2Measure_twoPointW2, add_assoc, ← add_smul,
        one_third_add_one_third],
        by rw [snd_equalThirdsCoupling, ex1D_nu, w2Measure_equalThirdsW2]⟩
    have hw : w2Sq ex1D_mu ex1D_nu ≤ 8 / 3 := (w2Sq_le_integral hcp).trans_eq <| by
      rw [integral_equalThirdsCoupling, norm_sq_sub_vec1, norm_sq_sub_vec1, norm_sq_sub_vec1]
      norm_num
    linarith
  have hk23 : kdr ex1D_nu ex1D_theta := by
    rw [kdr_iff_w2Sq_le hc_th, hm_th, hm_nu]
    let π := equalThirdsCoupling (vec1 (-4), vec1 (-3)) (vec1 0, vec1 (-3)) (vec1 4, vec1 6)
    have hcp : isCoupling π ex1D_nu ex1D_theta := by
      rw [isCoupling_iff]
      exact ⟨by rw [fst_equalThirdsCoupling, ex1D_nu, w2Measure_equalThirdsW2],
        by rw [snd_equalThirdsCoupling, ex1D_theta, w2Measure_twoPointW2, ← add_smul,
          one_third_add_one_third]⟩
    have hw : w2Sq ex1D_nu ex1D_theta ≤ 14 / 3 := (w2Sq_le_integral hcp).trans_eq <| by
      rw [integral_equalThirdsCoupling, norm_sq_sub_vec1, norm_sq_sub_vec1, norm_sq_sub_vec1]
      norm_num
    linarith
  have hnk13 : ¬ kdr ex1D_mu ex1D_theta := by
    rw [kdr_iff_w2Sq_le hc_th, hm_th, hm_mu]
    obtain ⟨π, hπ, hw⟩ := exists_optimal_coupling_w2Sq ex1D_mu ex1D_theta
    have htc := isCoupling_iff.mp hπ
    have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    let φ : Euc 1 → ℝ := fun x ↦ if x 0 < 0 then 0 else 24
    let ψ : Euc 1 → ℝ := fun y ↦ if y 0 < 0 then 1 else -8
    have hφ_int : Integrable φ (w2Measure ex1D_mu) := integrable_twoPointW2 _ _ _ _ _ _ _ φ
    have hψ_int : Integrable ψ (w2Measure ex1D_theta) := integrable_twoPointW2 _ _ _ _ _ _ _ ψ
    have hae_x : ∀ᵐ z ∂π, z.1 = vec1 (-4) ∨ z.1 = vec1 2 :=
      htc.measurePreserving_fst.quasiMeasurePreserving.ae (ae_mem_twoPointW2 _ _ _ _ _ _ _)
    have hae_y : ∀ᵐ z ∂π, z.2 = vec1 (-3) ∨ z.2 = vec1 6 :=
      htc.measurePreserving_snd.quasiMeasurePreserving.ae (ae_mem_twoPointW2 _ _ _ _ _ _ _)
    have hae_le : ∀ᵐ z ∂π, φ z.1 + ψ z.2 ≤ ‖z.1 - z.2‖ ^ 2 := by
      filter_upwards [hae_x, hae_y] with z hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy <;>
        (rw [hx, hy, norm_sq_sub_vec1]; simp [φ, ψ, vec1]; norm_num)
    have hsum_int : ∫ z : Euc 1 × Euc 1, (φ z.1 + ψ z.2) ∂π = 14 := by
      rw [integral_add (htc.integrable_comp_fst hφ_int) (htc.integrable_comp_snd hψ_int),
        htc.integral_comp_fst hφ_int.aestronglyMeasurable,
        htc.integral_comp_snd hψ_int.aestronglyMeasurable,
        ex1D_mu, integral_twoPointW2, ex1D_theta, integral_twoPointW2]
      simp [φ, ψ, vec1]; norm_num
    have h14 : (14 : ℝ) ≤ w2Sq ex1D_mu ex1D_theta := by
      rw [hw, ← hsum_int]
      exact integral_mono_ae ((htc.integrable_comp_fst hφ_int).add (htc.integrable_comp_snd hψ_int))
        (integrable_norm_sq_coupling hπ) hae_le
    linarith
  exact ⟨ex1D_mu, ex1D_nu, ex1D_theta, hc_mu, hc_nu, hc_th, hk12, hk23, hnk13⟩

/-- 2D counterexample measure $\mu = \frac{1}{2}\delta_{(0,-1)} + \frac{1}{2}\delta_{(0,1)}$. -/
def ex2D_mu : W2Space 2 :=
  twoPointW2 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (vec2 0 (-1)) (vec2 0 1)

/-- 2D counterexample measure $\nu = \frac{1}{2}\delta_{(-1,-1)} + \frac{1}{2}\delta_{(1,1)}$. -/
def ex2D_nu : W2Space 2 :=
  twoPointW2 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (vec2 (-1) (-1)) (vec2 1 1)

/-- 2D counterexample measure $\theta = \frac{1}{2}\delta_{(-2,0)} + \frac{1}{2}\delta_{(2,0)}$. -/
def ex2D_theta : W2Space 2 :=
  twoPointW2 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (vec2 (-2) 0) (vec2 2 0)

theorem kdr_not_transitive_dim_two :
    ∃ μ ν θ : W2Space 2,
      isCentered μ ∧ isCentered ν ∧ isCentered θ ∧ kdr μ ν ∧ kdr ν θ ∧ ¬ kdr μ θ := by
  have hc_mu : isCentered ex2D_mu := isCentered_of_forall_coord ex2D_mu fun i ↦ by
    rw [ex2D_mu, integral_twoPointW2]; fin_cases i <;> simp [vec2]
  have hc_nu : isCentered ex2D_nu := isCentered_of_forall_coord ex2D_nu fun i ↦ by
    rw [ex2D_nu, integral_twoPointW2]; fin_cases i <;> simp [vec2]
  have hc_th : isCentered ex2D_theta := isCentered_of_forall_coord ex2D_theta fun i ↦ by
    rw [ex2D_theta, integral_twoPointW2]; fin_cases i <;> simp [vec2]
  have hm_mu : w2SecondMoment ex2D_mu = 1 := by
    rw [w2SecondMoment_apply, ex2D_mu, integral_twoPointW2, norm_sq_vec2, norm_sq_vec2]; norm_num
  have hm_nu : w2SecondMoment ex2D_nu = 2 := by
    rw [w2SecondMoment_apply, ex2D_nu, integral_twoPointW2, norm_sq_vec2, norm_sq_vec2]; norm_num
  have hm_th : w2SecondMoment ex2D_theta = 4 := by
    rw [w2SecondMoment_apply, ex2D_theta, integral_twoPointW2, norm_sq_vec2, norm_sq_vec2]; norm_num
  have hk12 : kdr ex2D_mu ex2D_nu := by
    rw [kdr_iff_w2Sq_le hc_nu, hm_nu, hm_mu]
    let π := twoPointCoupling (1 / 2) (1 / 2) (vec2 0 (-1), vec2 (-1) (-1)) (vec2 0 1, vec2 1 1)
    have hcp : isCoupling π ex2D_mu ex2D_nu := by
      rw [isCoupling_iff]
      exact ⟨by rw [fst_twoPointCoupling, ex2D_mu, w2Measure_twoPointW2],
        by rw [snd_twoPointCoupling, ex2D_nu, w2Measure_twoPointW2]⟩
    have hw : w2Sq ex2D_mu ex2D_nu ≤ 1 := (w2Sq_le_integral hcp).trans_eq <| by
      rw [integral_twoPointCoupling _ _ (by norm_num) (by norm_num), norm_sq_sub_vec2,
        norm_sq_sub_vec2]; norm_num
    linarith
  have hk23 : kdr ex2D_nu ex2D_theta := by
    rw [kdr_iff_w2Sq_le hc_th, hm_th, hm_nu]
    let π := twoPointCoupling (1 / 2) (1 / 2) (vec2 (-1) (-1), vec2 (-2) 0) (vec2 1 1, vec2 2 0)
    have hcp : isCoupling π ex2D_nu ex2D_theta := by
      rw [isCoupling_iff]
      exact ⟨by rw [fst_twoPointCoupling, ex2D_nu, w2Measure_twoPointW2],
        by rw [snd_twoPointCoupling, ex2D_theta, w2Measure_twoPointW2]⟩
    have hw : w2Sq ex2D_nu ex2D_theta ≤ 2 := (w2Sq_le_integral hcp).trans_eq <| by
      rw [integral_twoPointCoupling _ _ (by norm_num) (by norm_num), norm_sq_sub_vec2,
        norm_sq_sub_vec2]; norm_num
    linarith
  have hnk13 : ¬ kdr ex2D_mu ex2D_theta := by
    rw [kdr_iff_w2Sq_le hc_th, hm_th, hm_mu]
    obtain ⟨π_opt, hπ_opt, hw⟩ := exists_optimal_coupling_w2Sq ex2D_mu ex2D_theta
    have htc := isCoupling_iff.mp hπ_opt
    have : IsProbabilityMeasure π_opt := hπ_opt.isProbabilityMeasure
    have hae_x : ∀ᵐ q ∂π_opt, q.1 = vec2 0 (-1) ∨ q.1 = vec2 0 1 :=
      htc.measurePreserving_fst.quasiMeasurePreserving.ae (ae_mem_twoPointW2 _ _ _ _ _ _ _)
    have hae_y : ∀ᵐ q ∂π_opt, q.2 = vec2 (-2) 0 ∨ q.2 = vec2 2 0 :=
      htc.measurePreserving_snd.quasiMeasurePreserving.ae (ae_mem_twoPointW2 _ _ _ _ _ _ _)
    have hae_eq : ∀ᵐ q ∂π_opt, ‖q.1 - q.2‖ ^ 2 = (5 : ℝ) := by
      filter_upwards [hae_x, hae_y] with q hx hy
      rcases hx with hx | hx <;> rcases hy with hy | hy <;>
        (rw [hx, hy]; simp [norm_sq_sub_vec2]; norm_num)
    have h5 : w2Sq ex2D_mu ex2D_theta = 5 := by
      rw [hw, integral_congr_ae hae_eq, integral_const, probReal_univ, one_smul]
    linarith
  exact ⟨ex2D_mu, ex2D_nu, ex2D_theta, hc_mu, hc_nu, hc_th, hk12, hk23, hnk13⟩

end TransitivityCounterexamples

end Papers.arxiv_2502_02925

end

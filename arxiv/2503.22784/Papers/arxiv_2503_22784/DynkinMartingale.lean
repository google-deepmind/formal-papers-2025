module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Lambert, Emmanuel Schertzer, Yannic
   Wenzel, "Geometry and stability of species complexes: larger species speciate less often",
   arXiv:2503.22784 (v3), https://arxiv.org/abs/2503.22784. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2503_22784.UniformizedCtmc

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.MeasurableSpace.Eval
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Renewal.History
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Canonical CTMC Filtration, Semigroup Identity, and Dynkin Martingale

Constructs the uniformized filtration `ctmcFiltration` on `CtmcSample d`, proves the Markov
semigroup transition identity `setIntegral_ctmcPath_add_eq_jumpSemigroup`, and establishes that
`dynkinMartingale q g` and `(dynkinMartingale q g)^2 - dynkinQuadVar q g` are martingales along
with the second-moment quadratic-variation identity
`integral_sq_dynkinMartingale_eq_integral_dynkinQuadVar`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2503_22784

/-! ### 1. Canonical Filtration and Path Measurability -/
section Filtration
/-- Sufficient statistic `(N_t(ω), (Y_0, …, Y_{N_t(ω)}), (N_s(ω))_{s ≤ t})` generating the
canonical uniformized filtration on `CtmcSample d` up to time `t : ℝ≥0`. -/
noncomputable def ctmcHistoryMap (d : ℕ) (t : ℝ≥0) (ω : CtmcSample d) :
    ℕ × (ℕ → Fin d) × (Iic t → ℕ) :=
  (ctmcCount t ω, fun k ↦ ω.1 (min k (ctmcCount t ω)), fun s : Iic t ↦ ctmcCount s.1 ω)

/-- Definitional expansion of `ctmcHistoryMap`. -/
theorem ctmcHistoryMap_def (d : ℕ) (t : ℝ≥0) (ω : CtmcSample d) :
    ctmcHistoryMap d t ω =
      (ctmcCount t ω, fun k ↦ ω.1 (min k (ctmcCount t ω)), fun s : Iic t ↦ ctmcCount s.1 ω) := rfl

/-- Measurability of the sufficient history map `ctmcHistoryMap d t`. -/
theorem measurable_ctmcHistoryMap (d : ℕ) (t : ℝ≥0) : Measurable (ctmcHistoryMap d t) :=
  (measurable_ctmcCount t).prodMk ((measurable_pi_iff.mpr fun _ ↦
    (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).comp measurable_fst).eval_index
      (measurable_const.min (measurable_ctmcCount t))).prodMk
    (measurable_pi_iff.mpr fun s ↦ measurable_ctmcCount s.1))

/-- Natural uniformized filtration `(ℱ_t)_{t ≥ 0}` on `CtmcSample d`. -/
noncomputable def ctmcFiltration (d : ℕ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (CtmcSample d)) where
  seq t := MeasurableSpace.comap (ctmcHistoryMap d t) inferInstance
  mono' s t hst := by
    let idx_s : Iic t := ⟨s, hst⟩
    let proj : ℕ × (ℕ → Fin d) × (Iic t → ℕ) → ℕ × (ℕ → Fin d) × (Iic s → ℕ) :=
      fun p ↦ (p.2.2 idx_s, fun k ↦ p.2.1 (min k (p.2.2 idx_s)),
        fun u : Iic s ↦ p.2.2 ⟨u.1, u.2.trans hst⟩)
    have hs : Measurable (fun p : ℕ × (ℕ → Fin d) × (Iic t → ℕ) ↦ p.2.2 idx_s) :=
      (measurable_pi_apply idx_s).comp (measurable_snd.comp measurable_snd)
    have hproj : Measurable proj := hs.prodMk ((measurable_pi_iff.mpr fun _ ↦
      (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).comp
        (measurable_fst.comp measurable_snd)).eval_index (measurable_const.min hs)).prodMk
      (measurable_pi_iff.mpr fun u ↦ (measurable_pi_apply (⟨u.1, u.2.trans hst⟩ : Iic t)).comp
        (measurable_snd.comp measurable_snd)))
    have hcomp : ctmcHistoryMap d s = proj ∘ ctmcHistoryMap d t := by
      ext ω; · rfl
      · simp [ctmcHistoryMap, proj, idx_s, min_assoc, min_eq_left (monotone_ctmcCount ω hst)]
      · rfl
    dsimp only; rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hproj.comap_le
  le' t := (measurable_ctmcHistoryMap d t).comap_le

private lemma integrable_of_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} {C : ℝ} (hsm : StronglyMeasurable f) (hb : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  (integrable_const C).mono' hsm.aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hb ω)

/-- Any real observable of `ctmcPath S t` is `ℱ_t`-strongly measurable. -/
theorem stronglyMeasurable_ctmcPath_comp {S : Type*} [Fintype S] (g : S → ℝ) (t : ℝ≥0) :
    StronglyMeasurable[ctmcFiltration (Fintype.card S) t] (fun ω ↦ g (ctmcPath S t ω)) := by
  let d := Fintype.card S
  let evalG : ℕ × (ℕ → Fin d) × (Iic t → ℕ) → ℝ := fun p ↦ g ((Fintype.equivFin S).symm (p.2.1 p.1))
  have heval : Measurable evalG :=
    (measurable_of_countable fun a : Fin d ↦ g ((Fintype.equivFin S).symm a)).comp
      ((measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).comp
        (measurable_fst.comp measurable_snd)).eval_index measurable_fst)
  rw [show (fun ω ↦ g (ctmcPath S t ω)) = evalG ∘ ctmcHistoryMap d t by
    ext ω; simp [evalG, ctmcHistoryMap, ctmcPath_def]]
  exact (heval.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable

private lemma measurableSet_ctmcPath_eq {S : Type*} [Fintype S] (t : ℝ≥0) (y : S) :
    MeasurableSet {ω : CtmcSample (Fintype.card S) | ctmcPath S t ω = y} := by
  rw [show {ω : CtmcSample (Fintype.card S) | ctmcPath S t ω = y} =
      {ω : CtmcSample (Fintype.card S) | ω.1 (ctmcCount t ω) = Fintype.equivFin S y} by
    ext ω; simp only [mem_ofPred_eq, ctmcPath_def]
    exact ⟨fun h ↦ by rw [← h, Equiv.apply_symm_apply], fun h ↦ by rw [h, Equiv.symm_apply_apply]⟩]
  exact ((measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).comp measurable_fst).eval_index
    (measurable_ctmcCount t)) (measurableSet_singleton _)

private lemma abs_comp_ctmcPath_le {S : Type*} [Fintype S] (f : S → ℝ) (t : ℝ≥0)
    (ω : CtmcSample (Fintype.card S)) : |f (ctmcPath S t ω)| ≤ ∑ x : S, |f x| :=
  Finset.single_le_sum (fun x _ ↦ abs_nonneg (f x)) (Finset.mem_univ _)
private lemma integrable_comp_ctmcPath {S : Type*} [Fintype S]
    {μ : Measure (CtmcSample (Fintype.card S))} [IsFiniteMeasure μ] (f : S → ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ f (ctmcPath S t ω)) μ :=
  integrable_of_abs_le ((stronglyMeasurable_ctmcPath_comp f t).mono
    ((ctmcFiltration (Fintype.card S)).le t)) (abs_comp_ctmcPath_le f t)
private noncomputable def dyadicRightNNReal (T : ℝ≥0) (m : ℕ) (u : ℝ) : ℝ≥0 :=
  min T (Real.toNNReal (((⌊(2 : ℝ) ^ m * u⌋₊ : ℝ) + 1) / (2 : ℝ) ^ m))

private lemma tendsto_dyadicRightNNReal {T : ℝ≥0} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) T) :
    Tendsto (fun m : ℕ ↦ dyadicRightNNReal T m u) atTop (𝓝[≥] u.toNNReal) := by
  have hge (m : ℕ) : u.toNNReal ≤ dyadicRightNNReal T m u :=
    le_min (Real.toNNReal_le_iff_le_coe.mpr hu.2) (Real.toNNReal_mono
      ((le_div_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact (Nat.lt_floor_add_one _).le)))
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ (Eventually.of_forall hge)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [eventually_ge_atTop M] with m hm
  have hle : (dyadicRightNNReal T m u : ℝ) ≤ u + (1 / 2 : ℝ) ^ m := by
    refine (NNReal.coe_le_coe.mpr (min_le_right _ _)).trans ?_
    rw [Real.coe_toNNReal _ (by positivity), add_div, one_div_pow]; gcongr
    have hu0 : 0 ≤ u := hu.1; rw [div_le_iff₀ (by positivity), mul_comm]
    exact Nat.floor_le (by positivity)
  rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hge m))),
    Real.coe_toNNReal _ hu.1]
  linarith [pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hm]

private lemma stronglyMeasurable_prod_ctmcPath_comp_Icc {S : Type*} [Fintype S]
    (g : S → ℝ) (T : ℝ≥0) :
    StronglyMeasurable[(inferInstance : MeasurableSpace (Icc (0 : ℝ) T)).prod
      (ctmcFiltration (Fintype.card S) T)]
      (fun p : Icc (0 : ℝ) T × CtmcSample (Fintype.card S) ↦
        g (ctmcPath S p.1.1.toNNReal p.2)) := by
  let d := Fintype.card S; let _ : MeasurableSpace (CtmcSample d) := ctmcFiltration d T
  let _ : MeasurableSpace (Icc (0 : ℝ) T × CtmcSample d) :=
    (inferInstance : MeasurableSpace (Icc (0 : ℝ) T)).prod (ctmcFiltration d T)
  have hhist : Measurable (ctmcHistoryMap d T) := Measurable.of_comap_le le_rfl
  have hcount_meas : Measurable (fun p : Icc (0 : ℝ) T × CtmcSample d ↦
      ctmcCount p.1.1.toNNReal p.2) :=
    measurable_of_tendsto_metrizable (f := fun m p ↦ ctmcCount (dyadicRightNNReal T m p.1.1) p.2)
      (fun m ↦ (measurable_pi_iff.mpr fun (k : ℕ) ↦
        (((measurable_pi_apply (⟨min T (Real.toNNReal (((k : ℝ) + 1) / (2 : ℝ) ^ m)),
          min_le_left _ _⟩ : Iic T)).comp (measurable_snd.comp measurable_snd)).comp hhist).comp
          measurable_snd).eval_index ((Nat.measurable_floor.comp
            (measurable_const.mul measurable_subtype_coe)).comp measurable_fst))
      (tendsto_pi_nhds.mpr fun ⟨u, ω⟩ ↦ tendsto_const_nhds.congr'
        (((tendsto_dyadicRightNNReal u.2).eventually
          (eventually_ctmcCount_eq_nhdsGE u.1.toNNReal ω)).mono fun _ h ↦ h.symm))
  have hidx_meas : Measurable (fun p : Icc (0 : ℝ) T × CtmcSample d ↦
      (ctmcHistoryMap d T p.2).2.1 (ctmcCount p.1.1.toNNReal p.2)) :=
    (measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).comp
      ((measurable_fst.comp measurable_snd).comp (hhist.comp measurable_snd))).eval_index
      hcount_meas
  rw [show (fun p : Icc (0 : ℝ) T × CtmcSample d ↦ g (ctmcPath S p.1.1.toNNReal p.2)) =
      fun p ↦ g ((Fintype.equivFin S).symm
        ((ctmcHistoryMap d T p.2).2.1 (ctmcCount p.1.1.toNNReal p.2))) by
    ext ⟨u, ω⟩; simp [ctmcPath_def, ctmcHistoryMap,
      min_eq_left (monotone_ctmcCount ω (Real.toNNReal_le_iff_le_coe.mpr u.2.2))]]
  exact ((measurable_of_countable fun a : Fin d ↦ g ((Fintype.equivFin S).symm a)).comp
    hidx_meas).stronglyMeasurable

/-- Pathwise interval integrability of `u ↦ f (ctmcPath S u.toNNReal ω)`. -/
theorem intervalIntegrable_comp_ctmcPath {S : Type*} [Fintype S] (f : S → ℝ) (a b : ℝ)
    (ω : CtmcSample (Fintype.card S)) :
    IntervalIntegrable (fun u : ℝ ↦ f (ctmcPath S u.toNNReal ω)) volume a b :=
  IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := ∑ x : S, |f x|))
    ((stronglyMeasurable_of_isRightContinuous
      (isCadlag_comp_ctmcPath f ω).isRightContinuous).measurable.comp
        continuous_real_toNNReal.measurable).aestronglyMeasurable
    (Eventually.of_forall fun u ↦ by
      dsimp only; rw [Real.norm_eq_abs]; exact abs_comp_ctmcPath_le f _ ω)

/-- The time integral `ω ↦ ∫ u in 0..T, f (ctmcPath S u.toNNReal ω)` is `ℱ_T`-strongly
measurable. -/
theorem stronglyMeasurable_integral_comp_ctmcPath {S : Type*} [Fintype S]
    (f : S → ℝ) (T : ℝ≥0) :
    StronglyMeasurable[ctmcFiltration (Fintype.card S) T]
      (fun ω ↦ ∫ u in (0 : ℝ)..(T : ℝ), f (ctmcPath S u.toNNReal ω)) := by
  let d := Fintype.card S; let mIoc : MeasurableSpace (Ioc (0 : ℝ) T) := inferInstance
  let mF : MeasurableSpace (CtmcSample d) := ctmcFiltration d T
  have hjoint_Ioc : @StronglyMeasurable (Ioc (0 : ℝ) T × CtmcSample d) ℝ _ (mIoc.prod mF)
      (fun p ↦ f (ctmcPath S p.1.1.toNNReal p.2)) :=
    (stronglyMeasurable_prod_ctmcPath_comp_Icc f T).comp_measurable
      ((continuous_inclusion Ioc_subset_Icc_self).measurable.prodMap measurable_id)
  let μ_ioc : Measure (Ioc (0 : ℝ) T) := volume.comap Subtype.val
  have : IsFiniteMeasure μ_ioc := ⟨by
    rw [Measure.comap_apply Subtype.val Subtype.val_injective
      (fun _ hs ↦ (MeasurableEmbedding.subtype_coe measurableSet_Ioc).measurableSet_image.mpr hs)
      volume MeasurableSet.univ, Set.image_univ, Subtype.range_coe]; simp⟩
  rw [show (fun ω : CtmcSample d ↦ ∫ u in (0 : ℝ)..(T : ℝ), f (ctmcPath S u.toNNReal ω)) =
      fun ω ↦ ∫ u : Ioc (0 : ℝ) T, f (ctmcPath S u.1.toNNReal ω) ∂μ_ioc by
    ext ω; rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg T),
      ← MeasureTheory.integral_subtype_comap measurableSet_Ioc]]
  exact hjoint_Ioc.integral_prod_left'

/-- Pathwise bound on `∫ u in a..b, f (ctmcPath S u.toNNReal ω)` for `a ≤ b`. -/
theorem abs_integral_comp_ctmcPath_le {S : Type*} [Fintype S] (f : S → ℝ)
    {a b : ℝ} (hab : a ≤ b) (ω : CtmcSample (Fintype.card S)) :
    |∫ u in a..b, f (ctmcPath S u.toNNReal ω)| ≤ (b - a) * ∑ x : S, |f x| := by
  rw [intervalIntegral.integral_of_le hab]
  have : IsFiniteMeasure (volume.restrict (Ioc a b)) := ⟨by simp⟩
  exact (norm_integral_le_of_norm_le_const (μ := volume.restrict (Ioc a b))
    (f := fun u : ℝ ↦ f (ctmcPath S u.toNNReal ω)) (C := ∑ x : S, |f x|)
    (Eventually.of_forall fun u ↦ by rw [Real.norm_eq_abs]; exact abs_comp_ctmcPath_le f _ ω))
    |>.trans_eq (by simp [Real.volume_real_Ioc_of_le hab, mul_comm])

private lemma integrable_intervalIntegral_comp_ctmcPath {S : Type*} [Fintype S]
    {μ : Measure (CtmcSample (Fintype.card S))} [IsFiniteMeasure μ] (f : S → ℝ)
    {s t : ℝ≥0} (hst : s ≤ t) :
    Integrable (fun ω ↦ ∫ u in (s : ℝ)..(t : ℝ), f (ctmcPath S u.toNNReal ω)) μ := by
  refine integrable_of_abs_le (C := ((t : ℝ) - (s : ℝ)) * ∑ x : S, |f x|) ?_
    (abs_integral_comp_ctmcPath_le f (NNReal.coe_le_coe.mpr hst))
  rw [show (fun ω : CtmcSample (Fintype.card S) ↦
        ∫ u in (s : ℝ)..(t : ℝ), f (ctmcPath S u.toNNReal ω)) =
      fun ω ↦ (∫ u in (0 : ℝ)..(t : ℝ), f (ctmcPath S u.toNNReal ω)) -
        (∫ u in (0 : ℝ)..(s : ℝ), f (ctmcPath S u.toNNReal ω)) by
    ext ω; linarith [intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_comp_ctmcPath f 0 s ω) (intervalIntegrable_comp_ctmcPath f s t ω)]]
  exact ((stronglyMeasurable_integral_comp_ctmcPath f t).sub
    ((stronglyMeasurable_integral_comp_ctmcPath f s).mono
      ((ctmcFiltration (Fintype.card S)).mono hst))).mono ((ctmcFiltration (Fintype.card S)).le t)

private lemma setIntegral_intervalIntegral_swap {d : ℕ} {μ : Measure (CtmcSample d)}
    [IsFiniteMeasure μ] {s t : ℝ≥0} (hst : s ≤ t) {E : Set (CtmcSample d)} (hE : MeasurableSet E)
    {F : Icc (0 : ℝ) t × CtmcSample d → ℝ} {f : CtmcSample d → ℝ → ℝ} {C : ℝ}
    (hF_sm : StronglyMeasurable[(inferInstance : MeasurableSpace (Icc (0 : ℝ) t)).prod
      (ctmcFiltration d t)] F) (hF_bdd : ∀ p, |F p| ≤ C)
    (hF_eq : ∀ ω u (hu : u ∈ Ioc (s : ℝ) (t : ℝ)),
      F (⟨u, (NNReal.coe_nonneg s).trans hu.1.le, hu.2⟩, ω) = f ω u) :
    IntegrableOn (fun ω ↦ ∫ u in (s : ℝ)..(t : ℝ), f ω u) E μ ∧
      ∫ ω in E, (∫ u in (s : ℝ)..(t : ℝ), f ω u) ∂μ =
        ∫ u in (s : ℝ)..(t : ℝ), ∫ ω in E, f ω u ∂μ := by
  let G_ext : CtmcSample d × ℝ → ℝ := fun p ↦
    (Icc (0 : ℝ) (t : ℝ)).indicator (fun _ ↦ (1 : ℝ)) p.2 *
      F (Set.projIcc (0 : ℝ) (t : ℝ) (NNReal.coe_nonneg t) p.2, p.1)
  have hG_sm : StronglyMeasurable G_ext :=
    (((measurable_const.indicator measurableSet_Icc).comp measurable_snd).stronglyMeasurable).mul
      ((hF_sm.mono (MeasurableSpace.prod_mono le_rfl ((ctmcFiltration d).le t))).comp_measurable
        ((continuous_projIcc.measurable.comp measurable_snd).prodMk measurable_fst))
  have : IsFiniteMeasure (volume.restrict (Ioc (s : ℝ) (t : ℝ))) := ⟨by simp⟩
  have hG_int : Integrable G_ext ((μ.restrict E).prod (volume.restrict (Ioc (s : ℝ) (t : ℝ)))) :=
    integrable_of_abs_le hG_sm (C := max C 0) fun ⟨ω, u⟩ ↦ by
      dsimp only [G_ext]; rw [abs_mul]
      exact (mul_le_mul (by by_cases hu : u ∈ Icc (0 : ℝ) (t : ℝ) <;> simp [hu])
        ((hF_bdd _).trans (le_max_left _ _)) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hG_eq (ω) {u : ℝ} (hu : u ∈ Ioc (s : ℝ) (t : ℝ)) : G_ext (ω, u) = f ω u := by
    have hu_icc : u ∈ Icc (0 : ℝ) (t : ℝ) := ⟨(NNReal.coe_nonneg s).trans hu.1.le, hu.2⟩
    simp only [G_ext, Set.indicator_of_mem hu_icc, one_mul,
      Set.projIcc_of_mem (NNReal.coe_nonneg t) hu_icc]; exact hF_eq ω u hu
  have he1 : (fun ω : CtmcSample d ↦ ∫ u in (s : ℝ)..(t : ℝ), f ω u) =
      fun ω ↦ ∫ u in Ioc (s : ℝ) (t : ℝ), G_ext (ω, u) := by
    ext ω; rw [intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ (hG_eq ω hu).symm
  have he2 : (fun u : ℝ ↦ ∫ ω in E, G_ext (ω, u) ∂μ) =ᵐ[volume.restrict (Ioc (s : ℝ) (t : ℝ))]
      fun u ↦ ∫ ω in E, f ω u ∂μ :=
    (ae_restrict_iff' measurableSet_Ioc).mpr <|
      Eventually.of_forall fun u hu ↦ setIntegral_congr_fun hE fun ω _ ↦ hG_eq ω hu
  refine ⟨he1 ▸ hG_int.integral_prod_left, ?_⟩
  rw [he1, MeasureTheory.integral_integral_swap hG_int, integral_congr_ae he2,
    ← intervalIntegral.integral_of_le (NNReal.coe_le_coe.mpr hst)]

/-- Pathwise continuity of `t ↦ ∫ u in 0..t, f (ctmcPath S u.toNNReal ω)`. -/
theorem continuous_integral_comp_ctmcPath {S : Type*} [Fintype S] (f : S → ℝ)
    (ω : CtmcSample (Fintype.card S)) :
    Continuous (fun t : ℝ≥0 ↦ ∫ u in (0 : ℝ)..(t : ℝ), f (ctmcPath S u.toNNReal ω)) := by
  let B : ℝ := ∑ x : S, |f x|
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal B) fun s t ↦ ?_).continuous
  rw [Real.dist_eq, NNReal.dist_eq, Real.coe_toNNReal B (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)]
  have hsub {a b : ℝ≥0} (hab : a ≤ b) :
      |(∫ u in (0 : ℝ)..(b : ℝ), f (ctmcPath S u.toNNReal ω)) -
        (∫ u in (0 : ℝ)..(a : ℝ), f (ctmcPath S u.toNNReal ω))| ≤ B * ((b : ℝ) - (a : ℝ)) := by
    rw [show (∫ u in (0 : ℝ)..(b : ℝ), f (ctmcPath S u.toNNReal ω)) -
        (∫ u in (0 : ℝ)..(a : ℝ), f (ctmcPath S u.toNNReal ω)) =
        ∫ u in (a : ℝ)..(b : ℝ), f (ctmcPath S u.toNNReal ω) by
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_comp_ctmcPath f 0 a ω) (intervalIntegrable_comp_ctmcPath f a b ω)],
      mul_comm]
    exact abs_integral_comp_ctmcPath_le f (NNReal.coe_le_coe.mpr hab) ω
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm, abs_sub_comm (s : ℝ),
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst))]; exact hsub hst
  · rw [abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hts))]; exact hsub hts

private lemma stronglyMeasurable_prod_integral_comp_ctmcPath_Icc {S : Type*} [Fintype S]
    (f : S → ℝ) (T : ℝ≥0) :
    StronglyMeasurable[(inferInstance : MeasurableSpace (Icc (0 : ℝ) T)).prod
      (ctmcFiltration (Fintype.card S) T)]
      (fun p : Icc (0 : ℝ) T × CtmcSample (Fintype.card S) ↦
        ∫ v in (0 : ℝ)..p.1.1, f (ctmcPath S v.toNNReal p.2)) := by
  let d := Fintype.card S
  let _ : MeasurableSpace (Icc (0 : ℝ) T × CtmcSample d) :=
    (inferInstance : MeasurableSpace (Icc (0 : ℝ) T)).prod (ctmcFiltration d T)
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun m p ↦ ∫ v in (0 : ℝ)..(dyadicRightNNReal T m p.1.1 : ℝ),
      f (ctmcPath S v.toNNReal p.2)) (fun m ↦ ?_) (tendsto_pi_nhds.mpr fun ⟨u, ω⟩ ↦ by
      simpa only [Function.comp_def, Real.coe_toNNReal _ u.2.1] using
        ((continuous_integral_comp_ctmcPath f ω).continuousAt.tendsto).comp
          (tendsto_nhds_of_tendsto_nhdsWithin (tendsto_dyadicRightNNReal u.2)))
  exact ((measurable_pi_iff.mpr fun (k : ℕ) ↦ (((stronglyMeasurable_integral_comp_ctmcPath f
      (min T (Real.toNNReal (((k : ℝ) + 1) / (2 : ℝ) ^ m)))).mono
        ((ctmcFiltration d).mono (min_le_left _ _))).measurable).comp
    measurable_snd).eval_index ((Nat.measurable_floor.comp
      (measurable_const.mul measurable_subtype_coe)).comp measurable_fst)).stronglyMeasurable

end Filtration

/-! ### 2. Markov Semigroup Transition Identity and Dynkin Martingale -/
section SemigroupAndDynkin
private noncomputable abbrev poisMeasure (Λ : ℝ) : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.expMeasure Λ
private noncomputable def poisClock (k : ℕ) (w : ℕ → ℝ) : ℝ≥0 := Real.toNNReal (w k)
private def joinClock : ℝ≥0 × (ℕ → ℝ≥0) → ℕ → ℝ≥0
  | p, 0 => p.1
  | p, k + 1 => p.2 k
private noncomputable abbrev poisJoinMeasure (Λ : ℝ) : Measure (ℕ → ℝ≥0) :=
  (((ProbabilityTheory.expMeasure Λ).map Real.toNNReal).prod
    (Measure.infinitePi fun _ : ℕ ↦ (poisMeasure Λ).map (poisClock 0))).map joinClock
private lemma measurable_joinClock : Measurable joinClock :=
  measurable_pi_iff.mpr fun
    | 0 => measurable_fst | k + 1 => (measurable_pi_apply k).comp measurable_snd
private lemma poisClock_props {Λ : ℝ} (hΛ : 0 < Λ) :
    (∀ k, Measurable (poisClock k)) ∧ iIndepFun poisClock (poisMeasure Λ) ∧
      (∀ k : ℕ, HasLaw (fun w ↦ (poisClock k w : ℝ))
        (ProbabilityTheory.expMeasure (⟨Λ, hΛ.le⟩ : ℝ≥0)) (poisMeasure Λ)) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hΛ
  refine ⟨fun k ↦ measurable_real_toNNReal.comp (measurable_pi_apply k),
    iIndepFun_infinitePi (X := fun _ x ↦ Real.toNNReal x) (fun _ ↦ measurable_real_toNNReal),
    fun k ↦ ?_⟩
  have hev : HasLaw (fun w : ℕ → ℝ ↦ w k)
      (ProbabilityTheory.expMeasure (⟨Λ, hΛ.le⟩ : ℝ≥0)) (poisMeasure Λ) :=
    ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
  exact hev.congr ((ae_pos_of_hasLaw_expMeasure hev).mono fun w hw ↦ Real.coe_toNNReal (w k) hw.le)
private lemma ctmcCount_eq_renewalCountNat {d : ℕ} (t : ℝ≥0) (x : ℕ → Fin d) (w : ℕ → ℝ) :
    ctmcCount t (x, w) = renewalCountNat poisClock t w := by
  rw [ctmcCount_def]; exact renewalCountNat_comp poisClock Prod.snd t (x, w)
private lemma map_renewalRestart_restrict_prefix_count {Λ : ℝ} (hΛ : 0 < Λ) (t : ℝ≥0)
    (n : ℕ) {B₂ : Set (Fin n → ℝ≥0)} (hB₂ : MeasurableSet B₂) :
    let E_slice : Set (ℕ → ℝ) :=
      {w | (fun i : Fin n ↦ poisClock i w) ∈ B₂ ∧ renewalCountNat poisClock t w = n}
    ((poisMeasure Λ).restrict E_slice).map (fun w k ↦ renewalRestart poisClock t k w) =
      poisMeasure Λ E_slice • poisJoinMeasure Λ := by
  intro E_slice; let N := renewalCountNat poisClock; let μp := poisMeasure Λ
  let Q_head : Measure ℝ≥0 := (ProbabilityTheory.expMeasure Λ).map Real.toNNReal
  let Q_tail : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ μp.map (poisClock 0)
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hΛ
  obtain ⟨hT_meas, hT_indep, hT_law⟩ := poisClock_props hΛ
  have hid (k : ℕ) : IdentDistrib (poisClock k) (poisClock 0) μp μp := by
    simpa only [Function.comp_def, Real.toNNReal_coe] using
      ((hT_law k).identDistrib (hT_law 0)).comp measurable_real_toNNReal
  have hzero : μp {w | poisClock 0 w = 0} < 1 :=
    (measure_mono_null (fun w hw ↦ by
      change ¬ (0 : ℝ) < (poisClock 0 w : ℝ); rw [mem_ofPred_eq.mp hw]; simp)
      (ae_iff.1 (ae_pos_of_hasLaw_expMeasure (hT_law 0)))).trans_lt zero_lt_one
  have : IsProbabilityMeasure Q_head := inferInstance
  have : IsProbabilityMeasure (μp.map (poisClock 0)) := inferInstance
  have : IsProbabilityMeasure Q_tail := by dsimp only [Q_tail]; infer_instance
  have hE' := measurable_renewalExcess hT_meas t; have hU' := measurable_renewalUnusedTail hT_meas t
  have hpair_eq : (μp.restrict E_slice).map
      (fun w ↦ (renewalExcess poisClock t w, renewalUnusedTail poisClock t w)) =
      μp E_slice • (Q_head.prod Q_tail) := by
    have : IsFiniteMeasure (μp.restrict E_slice) := inferInstance
    refine Measure.ext_prod fun {C₁ C₂} hC₁ hC₂ ↦ ?_
    rw [Measure.map_apply (hE'.prodMk hU') (hC₁.prod hC₂),
      Measure.restrict_apply ((hE'.prodMk hU') (hC₁.prod hC₂)),
      smul_apply, smul_eq_mul, Measure.prod_prod]
    let A'' : Set (ℕ → ℝ) :=
      {w | (fun i : Fin n ↦ poisClock i w) ∈ B₂ ∧ arrival poisClock (n + 1) w - t ∈ C₁}
    have hA'' : MeasurableSet[blockSigma poisClock (Iio (n + 1))] A'' := by
      let _ : MeasurableSpace (ℕ → ℝ) := blockSigma poisClock (Iio (n + 1))
      exact ((measurable_pi_iff.mpr fun i : Fin n ↦
        measurable_blockSigma_of_mem (Z := poisClock) (Nat.lt_succ_of_lt i.2)) hB₂).inter
        (((measurable_arrival_of_lt fun _ hi ↦
          measurable_blockSigma_of_mem (Z := poisClock) hi).sub_const t) hC₁)
    have hslice_eq : (fun w ↦ (renewalExcess poisClock t w, renewalUnusedTail poisClock t w)) ⁻¹'
        (C₁ ×ˢ C₂) ∩ E_slice =
        (renewalUnusedTail poisClock t ⁻¹' C₂) ∩ (A'' ∩ {w | N t w = n}) := by
      ext w; simp only [mem_inter_iff, mem_preimage, mem_prod, E_slice, A'', N, mem_ofPred_eq]
      exact ⟨fun ⟨⟨h1, h2⟩, h3, h4⟩ ↦ ⟨h2, ⟨h3, by simpa [renewalExcess_def, h4] using h1⟩, h4⟩,
        fun ⟨h2, ⟨h3, h1⟩, h4⟩ ↦ ⟨⟨by simpa [renewalExcess_def, h4] using h1, h2⟩, h3, h4⟩⟩
    have htail_eval : μp ((renewalUnusedTail poisClock t ⁻¹' C₂) ∩ (A'' ∩ {w | N t w = n})) =
        μp (A'' ∩ {w | N t w = n}) * Q_tail C₂ := by
      simpa only [Measure.map_apply hU' hC₂, Measure.restrict_apply (hU' hC₂), smul_apply,
        smul_eq_mul, Q_tail] using congrArg (fun ν : Measure (ℕ → ℝ≥0) ↦ ν C₂)
        (map_renewalUnusedTail_restrict_renewalCountNat hT_meas hT_indep hid hzero t n hA'')
    have hhead_nn :
        (μp.restrict E_slice).map (renewalExcess poisClock t) = μp E_slice • Q_head := by
      rw [show renewalExcess poisClock t =
            Real.toNNReal ∘ (fun w ↦ (renewalExcess poisClock t w : ℝ)) by
          ext w; simp [Real.toNNReal_coe],
        ← Measure.map_map measurable_real_toNNReal hE'.coe_nnreal_real,
        map_renewalExcess_restrict_prefix_count_of_expMeasure hT_meas hT_indep hT_law n hB₂ t,
        Measure.map_smul]
      · rfl
      · exact measurable_real_toNNReal.aemeasurable
    have hhead_eval : μp (A'' ∩ {w | N t w = n}) = μp E_slice * Q_head C₁ := by
      rw [show A'' ∩ {w | N t w = n} = renewalExcess poisClock t ⁻¹' C₁ ∩ E_slice by
        ext w; simp only [mem_inter_iff, mem_preimage, E_slice, A'', N, mem_ofPred_eq]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨by simpa [renewalExcess_def, h3] using h2, h1, h3⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h2, by simpa [renewalExcess_def, h3] using h1⟩, h3⟩⟩]
      simpa only [Measure.map_apply hE' hC₁, Measure.restrict_apply (hE' hC₁),
        smul_apply, smul_eq_mul] using congrArg (fun ν : Measure ℝ≥0 ↦ ν C₁) hhead_nn
    rw [hslice_eq, htail_eval, hhead_eval, mul_assoc]
  rw [show (fun w k ↦ renewalRestart poisClock t k w) =
      joinClock ∘ (fun w ↦ (renewalExcess poisClock t w, renewalUnusedTail poisClock t w)) by
    funext w k; cases k <;> simp [joinClock, renewalRestart_zero, renewalRestart_succ,
      renewalUnusedTail_apply, Nat.add_right_comm],
    ← Measure.map_map measurable_joinClock (hE'.prodMk hU'), hpair_eq, Measure.map_smul]
  exact measurable_joinClock.aemeasurable

private lemma renewalRestart_slice_factorization {Λ : ℝ} (hΛ : 0 < Λ) (t s : ℝ≥0) (n m : ℕ)
    {B₂ : Set (Fin n → ℝ≥0)} (hB₂ : MeasurableSet B₂) :
    poisMeasure Λ ({w | (fun i : Fin n ↦ poisClock i w) ∈ B₂ ∧ renewalCountNat poisClock t w = n} ∩
      {w | renewalCountNat (renewalRestart poisClock t) s w = m}) =
      poisMeasure Λ {w | (fun i : Fin n ↦ poisClock i w) ∈ B₂ ∧ renewalCountNat poisClock t w = n} *
        ProbabilityTheory.poissonMeasure (⟨Λ, hΛ.le⟩ * s) {m} := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hΛ
  obtain ⟨hT_meas, hT_indep, hT_law⟩ := poisClock_props hΛ
  let μp := poisMeasure Λ; let N := renewalCountNat poisClock
  let restartFn : (ℕ → ℝ) → (ℕ → ℝ≥0) := fun w k ↦ renewalRestart poisClock t k w
  have hrestart_meas : Measurable restartFn :=
    measurable_pi_iff.mpr fun k ↦ measurable_renewalRestart hT_meas t k
  have hlaw_join : poisJoinMeasure Λ = μp.map (fun w k ↦ poisClock k w) := by
    have hpart : μp = Measure.sum (fun n' : ℕ ↦ μp.restrict {w | N t w = n'}) := by
      have hru := Measure.restrict_iUnion (μ := μp) (s := fun n' : ℕ ↦ N t ⁻¹' {n'})
        (fun _ _ hij ↦ disjoint_left.mpr fun _ hi hj ↦ hij (hi.symm.trans hj))
        (fun n' ↦ (measurable_renewalCountNat hT_meas t) (measurableSet_singleton n'))
      rwa [show (⋃ n' : ℕ, N t ⁻¹' {n'}) = Set.univ by ext w; simp, Measure.restrict_univ] at hru
    have hmass : (∑' n' : ℕ, μp {w | N t w = n'}) = 1 := by
      simpa [Measure.sum_apply, Measure.restrict_apply_univ] using
        (congrArg (fun ν : Measure (ℕ → ℝ) ↦ ν Set.univ) hpart).symm
    have hsum_eq : μp.map restartFn = poisJoinMeasure Λ := by
      conv_lhs => rw [hpart]
      rw [Measure.map_sum hrestart_meas.aemeasurable,
        show (fun n' : ℕ ↦ (μp.restrict {w | N t w = n'}).map restartFn) =
          fun n' ↦ μp {w | N t w = n'} • poisJoinMeasure Λ from funext fun n' ↦ by
            simpa [restartFn, N, μp] using
              map_renewalRestart_restrict_prefix_count hΛ t n' MeasurableSet.univ]
      ext B hB; simp only [Measure.sum_apply _ hB, smul_apply, smul_eq_mul, ENNReal.tsum_mul_right,
        hmass, one_mul]
    exact hsum_eq.symm.trans
      (identDistrib_renewalRestart_of_expMeasure hT_meas hT_indep hT_law t).map_eq
  let cnt_map : (ℕ → ℝ≥0) → ℕ := fun u ↦ renewalCountNat (fun k u ↦ u k) s u
  have hcnt_meas : Measurable cnt_map :=
    measurable_renewalCountNat (fun k ↦ measurable_pi_apply k) s
  have hpois_law : (μp.map (fun w k ↦ poisClock k w)).map cnt_map =
      ProbabilityTheory.poissonMeasure (⟨Λ, hΛ.le⟩ * s) := by
    rw [Measure.map_map hcnt_meas (measurable_pi_iff.mpr hT_meas),
      show cnt_map ∘ (fun w k ↦ poisClock k w) = N s from funext fun w ↦
        (renewalCountNat_comp (fun k (u : ℕ → ℝ≥0) ↦ u k) (fun w k ↦ poisClock k w) s w).symm]
    exact (hasLaw_renewalCountNat_poissonMeasure hT_indep hT_law s).map_eq
  have hcomp_rest : cnt_map ∘ restartFn = renewalCountNat (renewalRestart poisClock t) s :=
    funext fun w ↦ (renewalCountNat_comp (fun k (u : ℕ → ℝ≥0) ↦ u k) restartFn s w).symm
  have hcnt_rest_meas : Measurable (renewalCountNat (renewalRestart poisClock t) s) :=
    hcomp_rest ▸ hcnt_meas.comp hrestart_meas
  have hpush := congrArg (fun ν : Measure (ℕ → ℝ≥0) ↦ ν.map cnt_map {m})
    (map_renewalRestart_restrict_prefix_count hΛ t n hB₂)
  change ((μp.restrict _).map restartFn).map cnt_map {m} = _ at hpush
  rw [Measure.map_map hcnt_meas hrestart_meas, hcomp_rest, Measure.map_smul, hlaw_join, hpois_law,
    Measure.map_apply hcnt_rest_meas (measurableSet_singleton m),
    Measure.restrict_apply (hcnt_rest_meas (measurableSet_singleton m)),
    smul_apply, smul_eq_mul, Set.inter_comm] at hpush
  · exact hpush
  · exact hcnt_meas.aemeasurable
section CtmcParams
variable {S : Type*} [Fintype S] [DecidableEq S]
  (ν : S → ℝ) (hν_nn : ∀ x, 0 ≤ ν x) (hν_sum : ∑ x, ν x = 1)
  (q : S → S → ℝ) (hq : ProbabilityTheory.HasNonnegOffDiag q)
  {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ x : S, ∑ y ∈ Finset.univ.erase x, q x y ≤ Λ)
private lemma markovChain_shift_slice_eval (n m : ℕ) (v : Fin (n + 1) → Fin (Fintype.card S))
    (y : S) :
    let d := Fintype.card S; let e := Fintype.equivFin S
    let μ_chain : Measure (ℕ → Fin d) :=
      markovChainLaw (finInitMeasure ν hν_nn hν_sum) (unifFinKernel q hq hΛ hbound)
    let U₁ : Set (ℕ → Fin d) := {x | (fun i : Fin (n + 1) ↦ x i.1) = v}
    μ_chain (U₁ ∩ {x | (shift (Fin d))^[n] x m = e y}) =
      μ_chain U₁ * ENNReal.ofReal ((Matrix.uniformizedChain (ProbabilityTheory.jumpRateMatrix q) Λ
        ^ m) (e.symm (v (Fin.last n))) y) := by
  intro d e μ_chain U₁; let κ := unifFinKernel q hq hΛ hbound; let a := v (Fin.last n)
  have hrest := Measure.markovChainLaw_restrict_map_shift_iterate
    (finInitMeasure ν hν_nn hν_sum) κ n (measurableSet_singleton v)
  change (μ_chain.restrict U₁).map (shift (Fin d))^[n] = _ at hrest
  have h_init_rest : (μ_chain.restrict U₁).map (fun x ↦ x n) = μ_chain U₁ • Measure.dirac a := by
    ext D hD
    rw [Measure.map_apply (measurable_pi_apply n) hD,
      Measure.restrict_apply ((measurable_pi_apply n) hD),
      smul_apply, smul_eq_mul, Measure.dirac_apply' a hD]
    by_cases haD : a ∈ D
    · rw [indicator_of_mem haD, Pi.one_apply, mul_one]; congr 1; ext x
      simp only [mem_inter_iff, mem_preimage, U₁, mem_ofPred_eq, and_iff_right_iff_imp]
      intro hx; exact (congrFun hx (Fin.last n)).symm ▸ haD
    · rw [indicator_of_notMem haD, mul_zero, show (fun x : ℕ → Fin d ↦ x n) ⁻¹' D ∩ U₁ = ∅ by
        ext x; simp only [mem_inter_iff, mem_preimage, U₁, mem_ofPred_eq, mem_empty_iff_false,
          iff_false]
        rintro ⟨hxD, hxU⟩
        have hxa : x n = a := congrFun hxU (Fin.last n)
        exact haD (hxa ▸ hxD), measure_empty]
  have h_mcl_smul : markovChainLaw (μ_chain U₁ • Measure.dirac a) κ =
      μ_chain U₁ • markovChainLaw (Measure.dirac a) κ := by
    rw [Measure.markovChainLaw_eq_comp, Measure.markovChainLaw_eq_comp, Measure.bind_smul]
    exact κ.markovChainKernel.measurable.aemeasurable
  have h_eval_m := congrArg (fun m_law : Measure (ℕ → Fin d) ↦ (m_law.map (fun w ↦ w m)) {e y})
    (hrest.trans (h_init_rest ▸ h_mcl_smul))
  rw [Measure.map_map (measurable_pi_apply m) (measurable_shift_iterate n),
    Measure.map_apply ((measurable_pi_apply m).comp (measurable_shift_iterate n))
      (measurableSet_singleton (e y)),
    Measure.restrict_apply (((measurable_pi_apply m).comp (measurable_shift_iterate n))
      (measurableSet_singleton (e y))),
    Measure.map_smul, smul_apply, smul_eq_mul,
    ← ProbabilityTheory.Kernel.markovChainKernel_apply] at h_eval_m
  · have hmap_eval : (ProbabilityTheory.Kernel.markovChainKernel κ a).map (fun w ↦ w m) {e y} =
        (κ ^ m) a {e y} := by
      simpa only [ProbabilityTheory.Kernel.map_apply _ (measurable_pi_apply m)] using
        congrArg (fun k : Kernel (Fin d) (Fin d) ↦ k a {e y})
          (ProbabilityTheory.Kernel.markovChainKernel_map_eval κ m)
    have hker_m : (κ ^ m) a {e y} = ENNReal.ofReal
        ((Matrix.uniformizedChain (ProbabilityTheory.jumpRateMatrix q) Λ ^ m) (e.symm a) y) := by
      change (Matrix.rowStochastic.toKernel (unifRowStochastic q hq hΛ hbound) ^ m) a {e y} = _
      rw [← Matrix.rowStochastic.toKernel_pow, Matrix.rowStochastic.toKernel_apply_singleton,
        ← ENNReal.ofReal_coe_nnreal]
      congr 1; simpa [e] using unifRowStochastic_pow_val q hq hΛ hbound m a (e y)
    rw [hmap_eval, hker_m] at h_eval_m; rwa [Set.inter_comm]
  · exact (measurable_pi_apply m).aemeasurable

/-- Markov semigroup transition identity for `ctmcPath` with respect to `ctmcFiltration`. -/
theorem setIntegral_ctmcPath_add_eq_jumpSemigroup
    (g : S → ℝ) (t s : ℝ≥0) {A : Set (CtmcSample (Fintype.card S))}
    (hA : MeasurableSet[ctmcFiltration (Fintype.card S) t] A) :
    ∫ ω in A, g (ctmcPath S (t + s) ω) ∂(ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound) =
      ∫ ω in A, ProbabilityTheory.jumpSemigroup q s g (ctmcPath S t ω)
        ∂(ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound) := by
  let d := Fintype.card S; let e := Fintype.equivFin S; let μp := poisMeasure Λ
  let μ := ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound; let P := ctmcPath S
  let μ_chain : Measure (ℕ → Fin d) :=
    markovChainLaw (finInitMeasure ν hν_nn hν_sum) (unifFinKernel q hq hΛ hbound)
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hΛ
  have := isProbabilityMeasure_ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound
  have : IsProbabilityMeasure μ_chain := by dsimp only [μ_chain]; infer_instance
  have : IsProbabilityMeasure μp := by dsimp only [μp, poisMeasure]; infer_instance
  obtain ⟨hT_meas, hT_indep, hT_law⟩ := poisClock_props hΛ
  have hA_top : MeasurableSet A := (ctmcFiltration d).le t A hA
  have h_ind (y : S) :
      ∫ ω in A, ({y} : Set S).indicator (fun _ ↦ (1 : ℝ)) (P (t + s) ω) ∂μ =
        ∫ ω in A, ProbabilityTheory.jumpSemigroup q s
          (({y} : Set S).indicator (fun _ ↦ (1 : ℝ))) (P t ω) ∂μ := by
    let Q := ProbabilityTheory.jumpRateMatrix q
    have hQ : Q.IsMarkovGenerator := (Matrix.isMarkovGenerator_jumpRateMatrix_iff q).mpr hq
    have hdep (x : S) : Matrix.departureRate Q x ≤ Λ := by
      rw [Matrix.departureRate_def]
      exact (Finset.sum_congr rfl fun _ hz ↦ ProbabilityTheory.jumpRateMatrix_of_ne q
        (Finset.ne_of_mem_erase hz).symm).trans_le (hbound x)
    let ψ : S → ℝ := fun x ↦ NormedSpace.exp ((s : ℝ) • Q) x y
    let Py : Set (CtmcSample d) := {ω | P (t + s) ω = y}
    rw [show ProbabilityTheory.jumpSemigroup q s (({y} : Set S).indicator (fun _ ↦ (1 : ℝ))) = ψ by
      rw [← Matrix.exp_smul_jumpRateMatrix_mulVec]
      ext x; simp [ψ, Q, Matrix.mulVec, dotProduct, Set.indicator]]
    have h_lhs_eq : ∫ ω in A, ({y} : Set S).indicator (fun _ ↦ (1 : ℝ)) (P (t + s) ω) ∂μ =
        μ.real (A ∩ Py) := by
      rw [show (fun ω : CtmcSample d ↦ ({y} : Set S).indicator (fun _ ↦ (1 : ℝ))
            (P (t + s) ω)) = Py.indicator (fun _ ↦ (1 : ℝ)) by
          ext ω; by_cases hω : P (t + s) ω = y <;> simp [Py, hω],
        setIntegral_indicator (measurableSet_ctmcPath_eq (t + s) y), setIntegral_const, smul_eq_mul,
        mul_one]
    let E : ℕ → Fin d → Set (CtmcSample d) := fun n a ↦ {ω | ctmcCount t ω = n ∧ ω.1 n = a}
    have hE_meas (n : ℕ) (a : Fin d) : MeasurableSet (E n a) :=
      ((measurable_ctmcCount t) (measurableSet_singleton n)).inter
        (((measurable_pi_apply n).comp measurable_fst) (measurableSet_singleton a))
    have h_rhs_eq : ∫ ω in A, ψ (P t ω) ∂μ =
        ∑' n : ℕ, ∑ a : Fin d, μ.real (A ∩ E n a) * ψ (e.symm a) := by
      have hA_eq : A = ⋃ n : ℕ, (A ∩ ⋃ a : Fin d, E n a) := by
        ext ω; simp only [mem_iUnion, mem_inter_iff, E]
        exact ⟨fun h ↦ ⟨ctmcCount t ω, h, ω.1 (ctmcCount t ω), rfl, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩
      conv_lhs => rw [hA_eq]
      rw [MeasureTheory.integral_iUnion (fun n ↦ hA_top.inter (MeasurableSet.iUnion (hE_meas n)))
        (fun _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦ by
          rcases mem_iUnion.mp h1.2 with ⟨_, h1'⟩; rcases mem_iUnion.mp h2.2 with ⟨_, h2'⟩
          exact hne (h1'.1.symm.trans h2'.1)) (hA_eq ▸ (integrable_comp_ctmcPath ψ t).integrableOn)]
      refine tsum_congr fun n ↦ ?_
      rw [inter_iUnion, MeasureTheory.integral_iUnion_fintype (fun a ↦ hA_top.inter (hE_meas n a))
        (fun _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.2.2.symm.trans h2.2.2))
        (fun _ ↦ (integrable_comp_ctmcPath ψ t).integrableOn)]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [setIntegral_congr_fun (g := fun _ ↦ ψ (e.symm a)) (hA_top.inter (hE_meas n a))
          (by rintro ω ⟨_, hn, ha⟩; simp [ctmcPath_def, hn, ha]; rfl),
          setIntegral_const, smul_eq_mul]
    rw [h_lhs_eq, h_rhs_eq]
    obtain ⟨C, hC_meas, hC_eq⟩ := MeasurableSpace.measurableSet_comap.mp hA
    let Gp : Set (ℕ → ℝ) := {w | Tendsto (fun k ↦ arrival poisClock k w) atTop atTop}
    have hGp_meas : MeasurableSet Gp := measurableSet_tendsto atTop (measurable_arrival hT_meas)
    have hGp_ae : ∀ᵐ w ∂μp, w ∈ Gp :=
      ae_tendsto_arrival_atTop_of_expMeasure (r := ⟨Λ, hΛ.le⟩) hT_indep hT_law
    have h_ae_G : A ∩ Py =ᵐ[μ] (A ∩ Py) ∩ (Prod.snd ⁻¹' Gp) := by
      have hsnd : ∀ᵐ ω : CtmcSample d ∂μ, ω.2 ∈ Gp := by
        rw [ae_iff]; change (μ_chain.prod μp) _ = 0
        rw [show {ω : CtmcSample d | ω.2 ∉ Gp} = univ ×ˢ Gpᶜ by ext ⟨_, _⟩; simp,
          Measure.prod_prod, measure_univ, one_mul]; exact ae_iff.mp hGp_ae
      filter_upwards [hsnd] with ω hω; exact ⟨fun h ↦ ⟨h, hω⟩, fun h ↦ h.1⟩
    rw [MeasureTheory.measureReal_congr h_ae_G]
    let S_na (n : ℕ) (a : Fin d) : Set (CtmcSample d) := (A ∩ E n a) ∩ Py ∩ (Prod.snd ⁻¹' Gp)
    have hS_na_meas (n : ℕ) (a : Fin d) : MeasurableSet (S_na n a) :=
      (((hA_top.inter (hE_meas n a)).inter (measurableSet_ctmcPath_eq (t + s) y)).inter
        (hGp_meas.preimage measurable_snd))
    have hpart_lhs : μ ((A ∩ Py) ∩ (Prod.snd ⁻¹' Gp)) = ∑' n : ℕ, ∑ a : Fin d, μ (S_na n a) := by
      rw [show (A ∩ Py) ∩ (Prod.snd ⁻¹' Gp) = ⋃ n : ℕ, ⋃ a : Fin d, S_na n a by
          ext ω; simp only [mem_inter_iff, mem_iUnion, S_na, E]
          exact ⟨fun ⟨⟨hA', hy⟩, hG⟩ ↦
              ⟨ctmcCount t ω, ω.1 (ctmcCount t ω), ⟨⟨hA', rfl, rfl⟩, hy⟩, hG⟩,
            fun ⟨_, _, ⟨⟨hA', _⟩, hy⟩, hG⟩ ↦ ⟨⟨hA', hy⟩, hG⟩⟩,
        measure_iUnion (fun _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦ by
          rcases mem_iUnion.mp h1 with ⟨_, h1'⟩; rcases mem_iUnion.mp h2 with ⟨_, h2'⟩
          exact hne (h1'.1.1.2.1.symm.trans h2'.1.1.2.1))
          (fun n ↦ MeasurableSet.iUnion (hS_na_meas n))]
      exact tsum_congr fun n ↦ by
        rw [measure_iUnion (f := S_na n) (fun _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦
          hne (h1.1.1.2.2.symm.trans h2.1.1.2.2)) (hS_na_meas n), tsum_fintype]
    have h_slice_val (n : ℕ) (a : Fin d) :
        μ (S_na n a) = μ (A ∩ E n a) * ENNReal.ofReal (ψ (e.symm a)) := by
      let extV (v : Fin (n + 1) → Fin d) (k : ℕ) : Fin d :=
        v ⟨min k n, Nat.lt_succ_of_le (min_le_right k n)⟩
      choose B_hist hB_hist hrepr using fun v : Fin (n + 1) → Fin d ↦
        exists_measurableSet_prefix_renewalCountNat_history (T := ctmcClock (d := d)) t n
          (hC_meas.preimage (measurable_const.prodMk (measurable_const.prodMk measurable_id)) :
            MeasurableSet {h : Iic t → ℕ | (n, extV v, h) ∈ C})
      let U₁ (v : Fin (n + 1) → Fin d) : Set (ℕ → Fin d) := {x | (fun i : Fin (n + 1) ↦ x i.1) = v}
      let U₂ (v : Fin (n + 1) → Fin d) : Set (ℕ → ℝ) :=
        {w | (fun i : Fin n ↦ poisClock i w) ∈ B_hist v ∧ renewalCountNat poisClock t w = n}
      have hU₁_meas (v) : MeasurableSet (U₁ v) :=
        (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) (measurableSet_singleton v)
      have hU₂_meas (v) : MeasurableSet (U₂ v) :=
        ((measurable_pi_iff.mpr fun i : Fin n ↦ hT_meas i.1) (hB_hist v)).inter
          ((measurable_renewalCountNat hT_meas t) (measurableSet_singleton n))
      let F_a : Finset (Fin (n + 1) → Fin d) := Finset.univ.filter fun v ↦ v (Fin.last n) = a
      have hdecomp_AE : A ∩ E n a = ⋃ v ∈ F_a, (U₁ v ×ˢ U₂ v) := by
        ext ⟨x, w⟩
        simp only [mem_inter_iff, ← hC_eq, mem_preimage, E, mem_ofPred_eq, mem_iUnion, mem_prod,
          U₁, U₂, F_a]
        constructor
        · rintro ⟨hC_mem, hn_eq, ha_eq⟩; let v : Fin (n + 1) → Fin d := fun i ↦ x i.1
          have hv_ext : extV v = fun k ↦ x (min k (ctmcCount t (x, w))) := by
            ext k; simp [extV, v, hn_eq]
          have h_hist_mem : (fun u : Iic t ↦ renewalCountNat ctmcClock u.1 (x, w)) ∈
              {h : Iic t → ℕ | (n, extV v, h) ∈ C} := by
            change (n, extV v, fun u : Iic t ↦ ctmcCount u.1 (x, w)) ∈ C
            rw [← hn_eq, hv_ext]; exact hC_mem
          exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ha_eq⟩, rfl,
            (hrepr v (x, w) (ctmcCount_def t (x, w) ▸ hn_eq)).1 h_hist_mem,
            (ctmcCount_eq_renewalCountNat t x w).symm.trans hn_eq⟩
        · rintro ⟨v, hv_mem, hv_eq, h_pref_mem, hn_eq⟩
          have hcnt : ctmcCount t (x, w) = n := (ctmcCount_eq_renewalCountNat t x w).trans hn_eq
          have hv_ext : extV v = fun k ↦ x (min k (ctmcCount t (x, w))) := by
            ext k; dsimp only [extV]; rw [← hv_eq, hcnt]
          refine ⟨?_, hcnt, by simpa [Fin.last] using
            (congrFun hv_eq (Fin.last n)).trans (Finset.mem_filter.mp hv_mem).2⟩
          change (ctmcCount t (x, w), fun k ↦ x (min k (ctmcCount t (x, w))),
            fun u : Iic t ↦ ctmcCount u.1 (x, w)) ∈ C
          rw [← hv_ext, hcnt]; exact (hrepr v (x, w) (ctmcCount_def t (x, w) ▸ hcnt)).2 h_pref_mem
      have h_v_disj : PairwiseDisjoint (↑F_a : Set (Fin (n + 1) → Fin d))
          (fun v ↦ U₁ v ×ˢ U₂ v) := fun _ _ _ _ hne ↦
        disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ hne (h1.1.symm.trans h2.1)
      have hμ_AE : μ (A ∩ E n a) = ∑ v ∈ F_a, μ (U₁ v ×ˢ U₂ v) := by
        rw [hdecomp_AE, measure_biUnion_finset h_v_disj fun v _ ↦ (hU₁_meas v).prod (hU₂_meas v)]
      have hμ_lhs_v : μ (S_na n a) = ∑ v ∈ F_a, μ ((U₁ v ×ˢ U₂ v) ∩ Py ∩ (Prod.snd ⁻¹' Gp)) := by
        rw [show S_na n a = ⋃ v ∈ F_a, ((U₁ v ×ˢ U₂ v) ∩ Py ∩ (Prod.snd ⁻¹' Gp)) by
            dsimp only [S_na]; rw [hdecomp_AE]; ext ω; simp only [mem_inter_iff, mem_iUnion]
            exact ⟨fun ⟨⟨⟨v, hv, hm⟩, hy⟩, hG⟩ ↦ ⟨v, hv, ⟨hm, hy⟩, hG⟩,
              fun ⟨v, hv, ⟨hm, hy⟩, hG⟩ ↦ ⟨⟨⟨v, hv, hm⟩, hy⟩, hG⟩⟩,
          measure_biUnion_finset (fun _ hv₁ _ hv₂ hne ↦ (h_v_disj hv₁ hv₂ hne).mono
            (inter_subset_left.trans inter_subset_left) (inter_subset_left.trans inter_subset_left))
            (fun v _ ↦ (((hU₁_meas v).prod (hU₂_meas v)).inter
              (measurableSet_ctmcPath_eq (t + s) y)).inter (hGp_meas.preimage measurable_snd))]
      rw [hμ_lhs_v, hμ_AE, Finset.sum_mul]; refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv_last : v (Fin.last n) = a := (Finset.mem_filter.mp hv).2
      let R (m : ℕ) : Set (ℕ → ℝ) := {w | renewalCountNat (renewalRestart poisClock t) s w = m}
      let Sh (m : ℕ) : Set (ℕ → Fin d) := {x | (shift (Fin d))^[n] x m = e y}
      have h_m_union : (U₁ v ×ˢ U₂ v) ∩ Py ∩ (Prod.snd ⁻¹' Gp) =
          ⋃ m : ℕ, ((U₁ v ∩ Sh m) ×ˢ (U₂ v ∩ Gp ∩ R m)) := by
        ext ⟨x, w⟩
        simp only [mem_inter_iff, mem_prod, mem_ofPred_eq, mem_preimage, mem_iUnion, Py, R, Sh]
        constructor
        · rintro ⟨⟨⟨hx1, hw2⟩, hy_eq⟩, hwG⟩
          refine ⟨renewalCountNat (renewalRestart poisClock t) s w, ⟨hx1, ?_⟩, ⟨hw2, hwG⟩, rfl⟩
          have hcnt_add : ctmcCount (t + s) (x, w) =
              n + renewalCountNat (renewalRestart poisClock t) s w := by
            rw [ctmcCount_eq_renewalCountNat, renewalCountNat_renewalRestart hwG t s, hw2.2,
              Nat.add_sub_of_le (hw2.2 ▸ monotone_renewalCountNat poisClock w le_self_add)]
          have he_eq : x (ctmcCount (t + s) (x, w)) = e y :=
            e.symm.injective (by simpa [P, ctmcPath_def, e] using hy_eq)
          simpa [shift_iterate_apply, hcnt_add, Nat.add_comm] using he_eq
        · rintro ⟨m, ⟨hx1, hxm⟩, ⟨hw2, hwG⟩, hm_eq⟩; refine ⟨⟨⟨hx1, hw2⟩, ?_⟩, hwG⟩
          have hcnt_add : ctmcCount (t + s) (x, w) = n + m := by
            rw [ctmcCount_eq_renewalCountNat, ← hm_eq, renewalCountNat_renewalRestart hwG t s,
              hw2.2, Nat.add_sub_of_le (hw2.2 ▸ monotone_renewalCountNat poisClock w le_self_add)]
          rw [show P (t + s) (x, w) = e.symm (x (n + m)) by simp [P, ctmcPath_def, hcnt_add, e],
            show x (n + m) = e y by simpa [shift_iterate_apply, Nat.add_comm] using hxm,
            Equiv.symm_apply_apply]
      have hcnt_rest_meas : Measurable (renewalCountNat (renewalRestart poisClock t) s) := by
        have hcomp : (fun u ↦ renewalCountNat (fun k (z : ℕ → ℝ≥0) ↦ z k) s u) ∘
            (fun w k ↦ renewalRestart poisClock t k w) =
            renewalCountNat (renewalRestart poisClock t) s :=
          funext fun w ↦ (renewalCountNat_comp (fun k (u : ℕ → ℝ≥0) ↦ u k)
            (fun w k ↦ renewalRestart poisClock t k w) s w).symm
        exact hcomp ▸ (measurable_renewalCountNat (fun k ↦ measurable_pi_apply k) s).comp
          (measurable_pi_iff.mpr fun k ↦ measurable_renewalRestart hT_meas t k)
      have h_slice_m_meas (m : ℕ) : MeasurableSet ((U₁ v ∩ Sh m) ×ˢ (U₂ v ∩ Gp ∩ R m)) :=
        ((hU₁_meas v).inter (((measurable_pi_apply m).comp (measurable_shift_iterate n))
          (measurableSet_singleton (e y)))).prod
          (((hU₂_meas v).inter hGp_meas).inter (hcnt_rest_meas (measurableSet_singleton m)))
      rw [h_m_union, measure_iUnion
        (fun _ _ hne ↦ disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ hne (h1.2.2.symm.trans h2.2.2))
        h_slice_m_meas]
      have h_term_m (m : ℕ) : μ ((U₁ v ∩ Sh m) ×ˢ (U₂ v ∩ Gp ∩ R m)) = μ (U₁ v ×ˢ U₂ v) *
          ENNReal.ofReal (Real.exp (-(Λ * (s : ℝ))) * ((Λ * (s : ℝ)) ^ m / (m.factorial : ℝ)) *
            (Matrix.uniformizedChain Q Λ ^ m) (e.symm a) y) := by
        change (μ_chain.prod μp) _ = (μ_chain.prod μp) _ * _
        rw [Measure.prod_prod, Measure.prod_prod]
        have h_chain_m := hv_last ▸ markovChain_shift_slice_eval ν hν_nn hν_sum q hq hΛ hbound
          n m v y
        have h_pois_m : μp (U₂ v ∩ Gp ∩ R m) = μp (U₂ v) * ENNReal.ofReal
            (Real.exp (-(Λ * (s : ℝ))) * ((Λ * (s : ℝ)) ^ m / (m.factorial : ℝ))) := by
          rw [measure_congr (show U₂ v ∩ Gp ∩ R m =ᵐ[μp] U₂ v ∩ R m by
            filter_upwards [hGp_ae] with w hw; simp [hw]),
            renewalRestart_slice_factorization hΛ t s n m (hB_hist v),
            ProbabilityTheory.poissonMeasure_singleton]; simp only [mul_div_assoc]; rfl
        rw [h_chain_m, h_pois_m, mul_mul_mul_comm,
          mul_comm (ENNReal.ofReal ((Matrix.uniformizedChain Q Λ ^ m) _ _)),
          ← ENNReal.ofReal_mul (by positivity)]
      simp_rw [h_term_m, ENNReal.tsum_mul_left]; congr 1
      have hsum_mat := Matrix.hasSum_exp_smul_uniformizedChain_apply Q hΛ.ne' (s : ℝ) (e.symm a) y
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (by positivity)
        ((Matrix.isStochasticMatrix_uniformizedChain_pow hQ hΛ hdep m).nonneg _ _))
        hsum_mat.summable, hsum_mat.tsum_eq]
    have h_toReal := congrArg ENNReal.toReal hpart_lhs; rw [← Measure.real] at h_toReal
    rw [h_toReal, ENNReal.tsum_toReal_eq (fun n ↦ (ENNReal.sum_lt_top.mpr fun a _ ↦ by
      rw [h_slice_val n a]
      exact ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top).ne)]
    refine tsum_congr fun n ↦ ?_; simp_rw [h_slice_val n]
    rw [ENNReal.toReal_sum
      (fun a _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hnn : 0 ≤ ψ (e.symm a) := (Matrix.isStochasticMatrix_exp_smul hQ s.2).nonneg _ _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn, Measure.real]
  have hg_pi : g = ∑ y : S, g y • ({y} : Set S).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; rw [Finset.sum_apply, Finset.sum_eq_single x] <;> simp (contextual := true) [ne_comm]
  have hsum_int (r : ℝ≥0) (F : S → S → ℝ) :
      ∫ ω in A, (∑ y : S, g y * F y (P r ω)) ∂μ = ∑ y : S, g y * ∫ ω in A, F y (P r ω) ∂μ := by
    rw [MeasureTheory.integral_finsetSum Finset.univ fun y _ ↦
      (integrable_comp_ctmcPath (fun x ↦ g y * F y x) r).integrableOn]
    exact Finset.sum_congr rfl fun y _ ↦ MeasureTheory.integral_const_mul _ _
  have h1 : (fun ω ↦ g (P (t + s) ω)) = fun ω ↦ ∑ y : S, g y *
      ({y} : Set S).indicator (fun _ ↦ (1 : ℝ)) (P (t + s) ω) := by
    ext ω; (conv_lhs => rw [hg_pi]); simp [Finset.sum_apply]
  have h2 : (fun ω ↦ ProbabilityTheory.jumpSemigroup q s g (P t ω)) = fun ω ↦
      ∑ y : S, g y * ProbabilityTheory.jumpSemigroup q s
        (({y} : Set S).indicator (fun _ ↦ (1 : ℝ))) (P t ω) := by
    ext ω; (conv_lhs => rw [hg_pi]); rw [map_sum]; simp [Finset.sum_apply]
  rw [h1, h2, hsum_int, hsum_int]; exact Finset.sum_congr rfl fun y _ ↦ by rw [h_ind y]

end CtmcParams

/-- Dynkin's compensated jump martingale
`M_t^g(ω) = g(Z_t(ω)) - g(Z_0(ω)) - ∫_0^t (L_q g)(Z_u(ω)) du`. -/
noncomputable def dynkinMartingale {S : Type*} [Fintype S] (q : S → S → ℝ) (g : S → ℝ)
    (t : ℝ≥0) (ω : CtmcSample (Fintype.card S)) : ℝ :=
  g (ctmcPath S t ω) - g (ctmcPath S 0 ω) -
    ∫ u in (0 : ℝ)..(t : ℝ), ProbabilityTheory.jumpGenerator q g (ctmcPath S u.toNNReal ω)

/-- Definitional expansion of `dynkinMartingale`. -/
theorem dynkinMartingale_def {S : Type*} [Fintype S] (q : S → S → ℝ) (g : S → ℝ) (t : ℝ≥0)
    (ω : CtmcSample (Fintype.card S)) :
    dynkinMartingale q g t ω = g (ctmcPath S t ω) - g (ctmcPath S 0 ω) -
      ∫ u in (0 : ℝ)..(t : ℝ), ProbabilityTheory.jumpGenerator q g (ctmcPath S u.toNNReal ω) := rfl

@[simp, grind =] theorem dynkinMartingale_zero {S : Type*} [Fintype S] (q : S → S → ℝ) (g : S → ℝ)
    (ω : CtmcSample (Fintype.card S)) : dynkinMartingale q g 0 ω = 0 := by
  simp [dynkinMartingale_def]

/-- Predictable quadratic variation (carré du champ integral) of `dynkinMartingale q g`:
`⟨M^g⟩_t(ω) = ∫_0^t ∑_{y ∈ S} q(Z_u(ω), y) (g(y) - g(Z_u(ω)))^2 du`. -/
noncomputable def dynkinQuadVar {S : Type*} [Fintype S] (q : S → S → ℝ) (g : S → ℝ)
    (t : ℝ≥0) (ω : CtmcSample (Fintype.card S)) : ℝ :=
  ∫ u in (0 : ℝ)..(t : ℝ),
    ∑ y : S, q (ctmcPath S u.toNNReal ω) y * (g y - g (ctmcPath S u.toNNReal ω)) ^ 2

/-- Definitional expansion of `dynkinQuadVar`. -/
theorem dynkinQuadVar_def {S : Type*} [Fintype S] (q : S → S → ℝ) (g : S → ℝ) (t : ℝ≥0)
    (ω : CtmcSample (Fintype.card S)) :
    dynkinQuadVar q g t ω = ∫ u in (0 : ℝ)..(t : ℝ),
      ∑ y : S, q (ctmcPath S u.toNNReal ω) y * (g y - g (ctmcPath S u.toNNReal ω)) ^ 2 := rfl

@[simp, grind =] theorem dynkinQuadVar_zero {S : Type*} [Fintype S] (q : S → S → ℝ) (g : S → ℝ)
    (ω : CtmcSample (Fintype.card S)) : dynkinQuadVar q g 0 ω = 0 := by simp [dynkinQuadVar_def]

/-- Pathwise increment identity for `dynkinMartingale`. -/
theorem dynkinMartingale_sub {S : Type*} [Fintype S] (q : S → S → ℝ) (g : S → ℝ)
    (s t : ℝ≥0) (ω : CtmcSample (Fintype.card S)) :
    dynkinMartingale q g t ω - dynkinMartingale q g s ω = g (ctmcPath S t ω) - g (ctmcPath S s ω) -
      ∫ u in (s : ℝ)..(t : ℝ), ProbabilityTheory.jumpGenerator q g (ctmcPath S u.toNNReal ω) := by
  simp only [dynkinMartingale_def]; linarith [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_comp_ctmcPath (ProbabilityTheory.jumpGenerator q g) 0 s ω)
    (intervalIntegrable_comp_ctmcPath (ProbabilityTheory.jumpGenerator q g) s t ω)]

/-- Pathwise increment identity for `dynkinQuadVar`. -/
theorem dynkinQuadVar_sub {S : Type*} [Fintype S] (q : S → S → ℝ) (g : S → ℝ)
    (s t : ℝ≥0) (ω : CtmcSample (Fintype.card S)) :
    dynkinQuadVar q g t ω - dynkinQuadVar q g s ω = ∫ u in (s : ℝ)..(t : ℝ),
      ∑ y : S, q (ctmcPath S u.toNNReal ω) y * (g y - g (ctmcPath S u.toNNReal ω)) ^ 2 := by
  simp only [dynkinQuadVar_def]; linarith [intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_comp_ctmcPath (fun x ↦ ∑ y, q x y * (g y - g x) ^ 2) 0 s ω)
    (intervalIntegrable_comp_ctmcPath (fun x ↦ ∑ y, q x y * (g y - g x) ^ 2) s t ω)]

/-- Pathwise deterministic bound on `|dynkinMartingale q g t ω|`. -/
theorem abs_dynkinMartingale_le {S : Type*} [Fintype S] (q : S → S → ℝ) (g : S → ℝ)
    (t : ℝ≥0) (ω : CtmcSample (Fintype.card S)) :
    |dynkinMartingale q g t ω| ≤
      2 * (∑ x : S, |g x|) + (t : ℝ) * ∑ x : S, |ProbabilityTheory.jumpGenerator q g x| := by
  rw [dynkinMartingale_def]
  have hint := abs_integral_comp_ctmcPath_le (ProbabilityTheory.jumpGenerator q g)
    (NNReal.coe_nonneg t) ω; rw [sub_zero] at hint
  linarith [abs_sub (g (ctmcPath S t ω) - g (ctmcPath S 0 ω))
    (∫ u in (0 : ℝ)..(t : ℝ), ProbabilityTheory.jumpGenerator q g (ctmcPath S u.toNNReal ω)),
    abs_sub (g (ctmcPath S t ω)) (g (ctmcPath S 0 ω)),
    abs_comp_ctmcPath_le g t ω, abs_comp_ctmcPath_le g 0 ω]

/-- Strong adaptedness of `dynkinMartingale q g` with respect to `ctmcFiltration`. -/
theorem stronglyAdapted_dynkinMartingale {S : Type*} [Fintype S]
    (q : S → S → ℝ) (g : S → ℝ) :
    StronglyAdapted (ctmcFiltration (Fintype.card S)) (dynkinMartingale q g) := fun t ↦
  ((stronglyMeasurable_ctmcPath_comp g t).sub
    ((stronglyMeasurable_ctmcPath_comp g 0).mono ((ctmcFiltration _).mono zero_le))).sub
    (stronglyMeasurable_integral_comp_ctmcPath (ProbabilityTheory.jumpGenerator q g) t)

/-- Strong adaptedness of `dynkinQuadVar q g` with respect to `ctmcFiltration`. -/
theorem stronglyAdapted_dynkinQuadVar {S : Type*} [Fintype S]
    (q : S → S → ℝ) (g : S → ℝ) :
    StronglyAdapted (ctmcFiltration (Fintype.card S)) (dynkinQuadVar q g) := fun t ↦
  stronglyMeasurable_integral_comp_ctmcPath (fun x ↦ ∑ y, q x y * (g y - g x) ^ 2) t

/-- Right-continuity of sample paths `t ↦ dynkinMartingale q g t ω`. -/
theorem isRightContinuous_dynkinMartingale {S : Type*} [Fintype S] (q : S → S → ℝ) (g : S → ℝ)
    (ω : CtmcSample (Fintype.card S)) :
    IsRightContinuous (fun t : ℝ≥0 ↦ dynkinMartingale q g t ω) := fun t ↦
  (((isCadlag_comp_ctmcPath g ω).isRightContinuous t).sub continuousWithinAt_const).sub
    (continuous_integral_comp_ctmcPath (ProbabilityTheory.jumpGenerator q g) ω).continuousWithinAt

/-- Continuity of sample paths `t ↦ dynkinQuadVar q g t ω`. -/
theorem continuous_dynkinQuadVar {S : Type*} [Fintype S] (q : S → S → ℝ) (g : S → ℝ)
    (ω : CtmcSample (Fintype.card S)) : Continuous (fun t : ℝ≥0 ↦ dynkinQuadVar q g t ω) :=
  continuous_integral_comp_ctmcPath (fun x : S ↦ ∑ y : S, q x y * (g y - g x) ^ 2) ω

/-- Dynkin's compensated process `dynkinMartingale q g` is a martingale with respect to
`ctmcFiltration`. -/
theorem martingale_dynkinMartingale {S : Type*} [Fintype S] [DecidableEq S]
    (ν : S → ℝ) (hν_nn : ∀ x, 0 ≤ ν x) (hν_sum : ∑ x, ν x = 1)
    (q : S → S → ℝ) (hq : ProbabilityTheory.HasNonnegOffDiag q)
    {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ x : S, ∑ y ∈ Finset.univ.erase x, q x y ≤ Λ) (g : S → ℝ) :
    Martingale (dynkinMartingale q g) (ctmcFiltration (Fintype.card S))
      (ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound) := by
  let d := Fintype.card S; let μ := ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound
  let ℱ := ctmcFiltration d; let Qg := ProbabilityTheory.jumpGenerator q g
  let J := ProbabilityTheory.jumpSemigroup q
  have := isProbabilityMeasure_ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound
  have hsa := stronglyAdapted_dynkinMartingale q g
  have hint_all (t : ℝ≥0) : Integrable (dynkinMartingale q g t) μ :=
    integrable_of_abs_le ((hsa t).mono (ℱ.le t)) (abs_dynkinMartingale_le q g t)
  refine (hsa.martingale_iff_setIntegral_eq hint_all).mpr fun s t hst A hA ↦ ?_
  have hA_top : MeasurableSet A := ℱ.le s A hA
  suffices hdiff : ∫ ω in A, (dynkinMartingale q g t ω - dynkinMartingale q g s ω) ∂μ = 0 by
    rw [integral_sub (hint_all t).integrableOn (hint_all s).integrableOn] at hdiff; linarith
  simp_rw [dynkinMartingale_sub]
  have h_ig : IntegrableOn (fun ω ↦ g (ctmcPath S t ω) - g (ctmcPath S s ω)) A μ :=
    ((integrable_comp_ctmcPath g t).sub (integrable_comp_ctmcPath g s)).integrableOn
  rw [integral_sub h_ig (integrable_intervalIntegral_comp_ctmcPath Qg hst).integrableOn,
    (setIntegral_intervalIntegral_swap (μ := μ) hst hA_top
      (f := fun ω u ↦ Qg (ctmcPath S u.toNNReal ω)) (stronglyMeasurable_prod_ctmcPath_comp_Icc Qg t)
      (fun p ↦ abs_comp_ctmcPath_le Qg p.1.1.toNNReal p.2) (fun _ _ _ ↦ rfl)).2]
  have h_semi_step : ∫ u in (s : ℝ)..(t : ℝ), ∫ ω in A, Qg (ctmcPath S u.toNNReal ω) ∂μ =
      ∫ u in (s : ℝ)..(t : ℝ), ∫ ω in A, J (u - (s : ℝ)) Qg (ctmcPath S s ω) ∂μ := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hst)] at hu
    let r : ℝ≥0 := Real.toNNReal (u - (s : ℝ))
    have hr_coe : (r : ℝ) = u - (s : ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr hu.1)
    have hsr : s + r = u.toNNReal := NNReal.coe_injective (by
      rw [NNReal.coe_add, hr_coe, Real.coe_toNNReal _ ((NNReal.coe_nonneg s).trans hu.1)]; ring)
    simpa only [hsr, hr_coe] using
      setIntegral_ctmcPath_add_eq_jumpSemigroup ν hν_nn hν_sum q hq hΛ hbound Qg s r hA
  have h_fub2 : ∫ u in (s : ℝ)..(t : ℝ), ∫ ω in A, J (u - (s : ℝ)) Qg (ctmcPath S s ω) ∂μ =
      ∫ ω in A, (∫ u in (s : ℝ)..(t : ℝ), J (u - (s : ℝ)) Qg (ctmcPath S s ω)) ∂μ := by
    obtain ⟨M_semi, hM_semi⟩ :=
      (isCompact_Icc : IsCompact (Icc (0 : ℝ) (t : ℝ))).exists_bound_of_continuousOn
        ((ProbabilityTheory.continuous_jumpSemigroup q).comp
          (continuous_id.sub continuous_const)).continuousOn
    let F_semi : Icc (0 : ℝ) t × CtmcSample d → ℝ := fun p ↦
      J (p.1.1 - (s : ℝ)) Qg (ctmcPath S s p.2)
    have hF_sm : StronglyMeasurable[(inferInstance : MeasurableSpace (Icc (0 : ℝ) t)).prod
        (ℱ t)] F_semi := by
      let _ : MeasurableSpace (Icc (0 : ℝ) t × CtmcSample d) :=
        (inferInstance : MeasurableSpace (Icc (0 : ℝ) t)).prod (ℱ t)
      rw [show F_semi = ∑ x : S, fun p : Icc (0 : ℝ) t × CtmcSample d ↦
          (if ctmcPath S s p.2 = x then (1 : ℝ) else 0) * J (p.1.1 - (s : ℝ)) Qg x by
        ext ⟨u, ω⟩; rw [Finset.sum_apply, Finset.sum_eq_single (ctmcPath S s ω)] <;>
          simp (contextual := true) [F_semi, ne_comm]]
      refine Finset.stronglyMeasurable_sum Finset.univ fun x _ ↦ StronglyMeasurable.mul
        (((stronglyMeasurable_ctmcPath_comp (fun z : S ↦ if z = x then (1 : ℝ) else 0) s).mono
          (ℱ.mono hst)).comp_measurable measurable_snd)
        (((ProbabilityTheory.continuous_jumpSemigroup_eval q Qg x).comp
          (continuous_subtype_val.sub continuous_const)).stronglyMeasurable.comp_measurable
            measurable_fst)
    exact (setIntegral_intervalIntegral_swap (μ := μ) hst hA_top
      (f := fun ω u ↦ J (u - (s : ℝ)) Qg (ctmcPath S s ω)) hF_sm (C := max M_semi 0 * ‖Qg‖)
      (fun ⟨u, ω⟩ ↦ (norm_le_pi_norm _ (ctmcPath S s ω)).trans
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ((hM_semi u.1 u.2).trans (le_max_left _ _)) (norm_nonneg _))))
      (fun _ _ _ ↦ rfl)).2.symm
  have h_ftc : ∫ ω in A, (∫ u in (s : ℝ)..(t : ℝ), J (u - (s : ℝ)) Qg (ctmcPath S s ω)) ∂μ =
      ∫ ω in A, (g (ctmcPath S t ω) - g (ctmcPath S s ω)) ∂μ := by
    have h_pt (ω : CtmcSample d) : (∫ u in (s : ℝ)..(t : ℝ),
          J (u - (s : ℝ)) Qg (ctmcPath S s ω)) =
        J ((t : ℝ) - (s : ℝ)) g (ctmcPath S s ω) - g (ctmcPath S s ω) := by
      let x := ctmcPath S s ω
      have hderiv : ∀ u ∈ Set.uIcc (s : ℝ) (t : ℝ),
          HasDerivAt (fun r : ℝ ↦ J (r - (s : ℝ)) g x) (J (u - (s : ℝ)) Qg x) u := fun u _ ↦ by
        simpa [J, Qg, Function.comp_def] using
          (ProbabilityTheory.hasDerivAt_jumpSemigroup_backward q g x (u - (s : ℝ))).comp u
            ((hasDerivAt_id u).sub_const (s : ℝ))
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (((ProbabilityTheory.continuous_jumpSemigroup_eval q Qg x).comp
          (continuous_id.sub continuous_const)).intervalIntegrable _ _)]; simp [J, x]
    simp_rw [h_pt]
    rw [integral_sub (integrable_comp_ctmcPath _ s).integrableOn
        (integrable_comp_ctmcPath g s).integrableOn,
      integral_sub (integrable_comp_ctmcPath g t).integrableOn
        (integrable_comp_ctmcPath g s).integrableOn]
    congr 1; simpa only [NNReal.coe_sub hst, add_tsub_cancel_of_le hst] using
      (setIntegral_ctmcPath_add_eq_jumpSemigroup ν hν_nn hν_sum q hq hΛ hbound g s (t - s) hA).symm
  rw [h_semi_step, h_fub2, h_ftc, sub_self]
end SemigroupAndDynkin

/-! ### 3. Quadratic Variation Martingale, Doob $L^2$, and Bounded Optional Stopping -/
section QuadVarDoobStopping
private lemma jumpGenerator_sq_sub_two_mul {S : Type*} [Fintype S] (q : S → S → ℝ)
    (g : S → ℝ) (x : S) :
    ProbabilityTheory.jumpGenerator q (fun y ↦ g y ^ 2) x -
        2 * g x * ProbabilityTheory.jumpGenerator q g x = ∑ y : S, q x y * (g y - g x) ^ 2 := by
  simp only [ProbabilityTheory.jumpGenerator_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

private lemma setIntegral_mul_eq_of_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ μ) {s t : ℝ≥0} (hst : s ≤ t) {E : Set Ω} (hE : MeasurableSet[ℱ s] E)
    {a : Ω → ℝ} (ha : StronglyMeasurable[ℱ s] a) (ha_bdd : ∃ C : ℝ, ∀ ω, |a ω| ≤ C) :
    ∫ ω in E, a ω * M t ω ∂μ = ∫ ω in E, a ω * M s ω ∂μ := by
  let b : Ω → ℝ := E.indicator a; have hb : StronglyMeasurable[ℱ s] b := ha.indicator hE
  obtain ⟨C, hC⟩ := ha_bdd
  have h_int (r : ℝ≥0) : Integrable (b * M r) μ :=
    ((hM.integrable r).norm.const_mul (max C 0)).mono'
      ((hb.mono (ℱ.le s)).mul ((hM.stronglyAdapted r).mono (ℱ.le r))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (by by_cases hω : ω ∈ E <;> simp [b, hω, hC ω])
          (abs_nonneg _))
  have h_ind (r : ℝ≥0) : ∫ ω in E, a ω * M r ω ∂μ = ∫ ω, (b * M r) ω ∂μ := by
    rw [← integral_indicator (ℱ.le s E hE)]; congr 1; ext ω; by_cases hω : ω ∈ E <;> simp [b, hω]
  rw [h_ind t, h_ind s, ← integral_condExp (ℱ.le s)]
  exact integral_congr_ae <| (condExp_mul_of_stronglyMeasurable_left hb (h_int t)
    (hM.integrable t)).trans ((EventuallyEq.refl _ _).mul (hM.condExp_ae_eq hst))

private lemma sq_intervalIntegral_eq_two_mul_integral {φ : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hφ : IntervalIntegrable φ volume s t) :
    (∫ u in s..t, φ u) ^ 2 = 2 * ∫ u in s..t, φ u * (∫ v in u..t, φ v) := by
  let R : ℝ → ℝ := fun u ↦ (∫ v in s..t, φ v) - ∫ v in s..u, φ v
  have hR_eq (u : ℝ) (hu : u ∈ Icc s t) : R u = ∫ v in u..t, φ v := by
    have h1 := hφ.mono_set (by
      rw [uIcc_of_le hu.1, uIcc_of_le hst]; exact Icc_subset_Icc_right hu.2)
    have h2 := hφ.mono_set (by
      rw [uIcc_of_le hu.2, uIcc_of_le hst]; exact Icc_subset_Icc_left hu.1)
    linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hR_ac : AbsolutelyContinuousOnInterval R s t :=
    (LipschitzWith.const (∫ v in s..t, φ v)).lipschitzOnWith.absolutelyContinuousOnInterval.sub
      (hφ.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc)
  have hR_deriv : ∀ᵐ u, u ∈ uIoc s t → HasDerivAt R (-φ u) u := by
    filter_upwards [hφ.ae_hasDerivAt_integral] with u hu hmem
    simpa only [zero_sub] using
      (hasDerivAt_const u (∫ v in s..t, φ v)).fun_sub (hu (uIoc_subset_uIcc hmem) s left_mem_uIcc)
  have hibp := hR_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hR_ac hR_deriv hR_deriv
  have h1 : (∫ u in s..t, R u * -φ u) = -(∫ u in s..t, φ u * R u) := by
    simp_rw [show ∀ u, R u * -φ u = -(φ u * R u) from fun _ ↦ by ring]
    exact intervalIntegral.integral_neg
  have h2 : (∫ u in s..t, -φ u * R u) = -(∫ u in s..t, φ u * R u) := by
    simp_rw [show ∀ u, -φ u * R u = -(φ u * R u) from fun _ ↦ by ring]
    exact intervalIntegral.integral_neg
  rw [show R t = 0 from sub_self _, show R s = ∫ v in s..t, φ v by simp [R], h1, h2,
    intervalIntegral.integral_congr fun u hu ↦ by rw [hR_eq u (uIcc_of_le hst ▸ hu)]] at hibp
  nlinarith

section QuadVarTheorems
variable {S : Type*} [Fintype S] [DecidableEq S]
  (ν : S → ℝ) (hν_nn : ∀ x, 0 ≤ ν x) (hν_sum : ∑ x, ν x = 1)
  (q : S → S → ℝ) (hq : ProbabilityTheory.HasNonnegOffDiag q)
  {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ x : S, ∑ y ∈ Finset.univ.erase x, q x y ≤ Λ)

/-- The compensated squared Dynkin martingale `(dynkinMartingale q g)^2 - dynkinQuadVar q g` is a
martingale with respect to `ctmcFiltration`. -/
theorem martingale_dynkinMartingale_sq_sub_dynkinQuadVar (g : S → ℝ) :
    Martingale (fun t ω ↦ (dynkinMartingale q g t ω) ^ 2 - dynkinQuadVar q g t ω)
      (ctmcFiltration (Fintype.card S)) (ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound) := by
  let d := Fintype.card S; let μ := ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound
  let ℱ := ctmcFiltration d; let P := ctmcPath S; let M := dynkinMartingale q g
  let A := dynkinQuadVar q g; let Qg := ProbabilityTheory.jumpGenerator q g
  let Qg2 := ProbabilityTheory.jumpGenerator q (fun y ↦ g y ^ 2)
  let V : S → ℝ := fun x ↦ ∑ y : S, q x y * (g y - g x) ^ 2
  have := isProbabilityMeasure_ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound
  have hM := martingale_dynkinMartingale ν hν_nn hν_sum q hq hΛ hbound g
  have hM2 := martingale_dynkinMartingale ν hν_nn hν_sum q hq hΛ hbound (fun y ↦ g y ^ 2)
  have hA_sa := stronglyAdapted_dynkinQuadVar q g
  have hsa : StronglyAdapted ℱ (fun t ω ↦ (M t ω) ^ 2 - A t ω) := fun t ↦
    ((hM.stronglyAdapted t).pow 2).sub (hA_sa t)
  let BM (t : ℝ≥0) : ℝ := 2 * (∑ x : S, |g x|) + (t : ℝ) * ∑ x : S, |Qg x|
  have hBM_le (t : ℝ≥0) (ω : CtmcSample d) : |M t ω| ≤ BM t := abs_dynkinMartingale_le q g t ω
  have hMsq_int (t : ℝ≥0) : Integrable (fun ω ↦ (M t ω) ^ 2) μ :=
    integrable_of_abs_le (((hM.stronglyAdapted t).pow 2).mono (ℱ.le t)) (C := BM t ^ 2) fun ω ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBM_le t ω) 2
  have hA_int (t : ℝ≥0) : Integrable (A t) μ :=
    integrable_of_abs_le ((hA_sa t).mono (ℱ.le t)) (C := (t : ℝ) * ∑ x : S, |V x|) fun ω ↦ by
      simpa [A, dynkinQuadVar_def] using abs_integral_comp_ctmcPath_le V (NNReal.coe_nonneg t) ω
  refine (hsa.martingale_iff_setIntegral_eq fun t ↦ (hMsq_int t).sub (hA_int t)).mpr
    fun s t hst E hE ↦ ?_
  have hE_top : MeasurableSet E := ℱ.le s E hE
  suffices hgoal : ∫ ω in E, ((M t ω) ^ 2 - (M s ω) ^ 2) ∂μ = ∫ ω in E, (A t ω - A s ω) ∂μ by
    rw [integral_sub (hMsq_int s).integrableOn (hA_int s).integrableOn,
      integral_sub (hMsq_int t).integrableOn (hA_int t).integrableOn]
    rw [integral_sub (hMsq_int t).integrableOn (hMsq_int s).integrableOn,
      integral_sub (hA_int t).integrableOn (hA_int s).integrableOn] at hgoal; linarith
  have hmul_int {a : CtmcSample d → ℝ} {u : ℝ≥0} (ha : StronglyMeasurable[ℱ u] a) {C : ℝ}
      (hC : ∀ ω, |a ω| ≤ C) : IntegrableOn (fun ω ↦ a ω * (M t ω - M u ω)) E μ :=
    (integrable_of_abs_le (f := fun ω ↦ a ω * (M t ω - M u ω))
      ((ha.mono (ℱ.le u)).mul (((hM.stronglyAdapted t).mono (ℱ.le t)).sub
        ((hM.stronglyAdapted u).mono (ℱ.le u)))) (C := max C 0 * (BM t + BM u)) fun ω ↦ by
        rw [abs_mul]; exact mul_le_mul ((hC ω).trans (le_max_left _ _))
          ((abs_sub _ _).trans (add_le_add (hBM_le t ω) (hBM_le u ω)))
          (abs_nonneg _) (le_max_right _ _)).integrableOn
  have hmul_zero {a : CtmcSample d → ℝ} {u : ℝ≥0} (hsu : s ≤ u) (hut : u ≤ t)
      (ha : StronglyMeasurable[ℱ u] a) {C : ℝ} (hC : ∀ ω, |a ω| ≤ C) :
      ∫ ω in E, a ω * (M t ω - M u ω) ∂μ = 0 := by
    have hp (r : ℝ≥0) : IntegrableOn (fun ω ↦ a ω * M r ω) E μ :=
      (integrable_of_abs_le (f := fun ω ↦ a ω * M r ω) (C := max C 0 * BM r)
        ((ha.mono (ℱ.le u)).mul ((hM.stronglyAdapted r).mono (ℱ.le r))) fun ω ↦ by
          rw [abs_mul]
          exact mul_le_mul ((hC ω).trans (le_max_left _ _)) (hBM_le r ω)
            (abs_nonneg _) (le_max_right _ _)).integrableOn
    simp_rw [mul_sub]; rw [integral_sub (hp t) (hp u),
      setIntegral_mul_eq_of_martingale hM hut (ℱ.mono hsu E hE) ha ⟨C, hC⟩, sub_self]
  have hsq_eq_inc : ∫ ω in E, ((M t ω) ^ 2 - (M s ω) ^ 2) ∂μ =
      ∫ ω in E, (M t ω - M s ω) ^ 2 ∂μ := by
    simp_rw [show ∀ ω, (M t ω) ^ 2 - (M s ω) ^ 2 =
      (M t ω - M s ω) ^ 2 + 2 * (M s ω * (M t ω - M s ω)) from fun _ ↦ by ring]
    have hinc_int : IntegrableOn (fun ω ↦ (M t ω - M s ω) ^ 2) E μ :=
      (integrable_of_abs_le (f := fun ω ↦ (M t ω - M s ω) ^ 2)
        ((((hM.stronglyAdapted t).mono (ℱ.le t)).sub
          ((hM.stronglyAdapted s).mono (ℱ.le s))).pow 2) (C := (BM t + BM s) ^ 2) fun ω ↦ by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
            ((abs_sub _ _).trans (add_le_add (hBM_le t ω) (hBM_le s ω))) 2).integrableOn
    rw [integral_add hinc_int ((hmul_int (hM.stronglyAdapted s) (hBM_le s)).const_mul 2),
      integral_const_mul, hmul_zero le_rfl hst (hM.stronglyAdapted s) (hBM_le s),
      mul_zero, add_zero]
  rw [hsq_eq_inc]
  have h_decomp_pt (ω : CtmcSample d) :
      (M t ω - M s ω) ^ 2 = (g (P t ω) ^ 2 - g (P s ω) ^ 2) - 2 * (g (P s ω) * (M t ω - M s ω)) -
        2 * ∫ u in (s : ℝ)..(t : ℝ), Qg (P u.toNNReal ω) *
          (g (P u.toNNReal ω) + (M t ω - M u.toNNReal ω)) := by
    let I_ω : ℝ := ∫ u in (s : ℝ)..(t : ℝ), Qg (P u.toNNReal ω)
    have hMt_s := dynkinMartingale_sub q g s t ω
    have hI_sq := sq_intervalIntegral_eq_two_mul_integral (NNReal.coe_le_coe.mpr hst)
      (intervalIntegrable_comp_ctmcPath Qg (s : ℝ) (t : ℝ) ω)
    have hint_gI : g (P t ω) * I_ω = ∫ u in (s : ℝ)..(t : ℝ), Qg (P u.toNNReal ω) * g (P t ω) := by
      simp_rw [mul_comm (Qg _)]; exact (intervalIntegral.integral_const_mul _ _).symm
    have h_inner_eq : ∀ u ∈ Set.uIcc (s : ℝ) (t : ℝ),
        Qg (P u.toNNReal ω) * g (P t ω) -
          Qg (P u.toNNReal ω) * (∫ v in u..(t : ℝ), Qg (P v.toNNReal ω)) =
        Qg (P u.toNNReal ω) * (g (P u.toNNReal ω) + (M t ω - M u.toNNReal ω)) := fun u hu ↦ by
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hst)] at hu
      have hMt_u := dynkinMartingale_sub q g u.toNNReal t ω
      rw [Real.coe_toNNReal _ ((NNReal.coe_nonneg s).trans hu.1)] at hMt_u; rw [hMt_u]; ring
    have h_ii2 : IntervalIntegrable (fun u : ℝ ↦ Qg (P u.toNNReal ω) *
        ∫ v in u..(t : ℝ), Qg (P v.toNNReal ω)) volume (s : ℝ) (t : ℝ) := by
      refine (intervalIntegrable_comp_ctmcPath Qg (s : ℝ) (t : ℝ) ω).mul_continuousOn <|
        (continuous_const (y := ∫ v in (0 : ℝ)..(t : ℝ), Qg (P v.toNNReal ω)).sub
          ((continuous_integral_comp_ctmcPath Qg ω).comp
            continuous_real_toNNReal)).continuousOn.congr fun u hu ↦ ?_
      rw [uIcc_of_le (NNReal.coe_le_coe.mpr hst)] at hu
      dsimp only [Function.comp_def, Pi.sub_apply]
      rw [Real.coe_toNNReal _ ((NNReal.coe_nonneg s).trans hu.1)]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_comp_ctmcPath Qg 0 u ω) (intervalIntegrable_comp_ctmcPath Qg u t ω)]
    have hcomb : -2 * (g (P t ω) * I_ω) + I_ω ^ 2 = -2 * ∫ u in (s : ℝ)..(t : ℝ),
        Qg (P u.toNNReal ω) * (g (P u.toNNReal ω) + (M t ω - M u.toNNReal ω)) := by
      rw [hint_gI, hI_sq, ← intervalIntegral.integral_congr h_inner_eq,
        intervalIntegral.integral_sub
          ((intervalIntegrable_comp_ctmcPath Qg (s : ℝ) (t : ℝ) ω).mul_const _) h_ii2]; ring
    have hbase : (M t ω - M s ω) ^ 2 = (g (P t ω) ^ 2 - g (P s ω) ^ 2) -
        2 * (g (P s ω) * (M t ω - M s ω)) + (-2 * (g (P t ω) * I_ω) + I_ω ^ 2) := by
      dsimp only [M, Qg, I_ω, P] at hMt_s ⊢; rw [hMt_s]; ring
    rw [hbase, hcomb]; ring
  have hint_t1 : IntegrableOn (fun ω ↦ g (P t ω) ^ 2 - g (P s ω) ^ 2) E μ :=
    ((integrable_comp_ctmcPath (fun y ↦ g y ^ 2) t).sub
      (integrable_comp_ctmcPath (fun y ↦ g y ^ 2) s)).integrableOn
  have hterm1 : ∫ ω in E, (g (P t ω) ^ 2 - g (P s ω) ^ 2) ∂μ =
      ∫ ω in E, (∫ u in (s : ℝ)..(t : ℝ), Qg2 (P u.toNNReal ω)) ∂μ := by
    have hzero : ∫ ω in E, (dynkinMartingale q (fun y ↦ g y ^ 2) t ω -
        dynkinMartingale q (fun y ↦ g y ^ 2) s ω) ∂μ = 0 := by
      rw [integral_sub (hM2.integrable t).integrableOn (hM2.integrable s).integrableOn,
        ← hM2.setIntegral_eq hst hE, sub_self]
    simp_rw [dynkinMartingale_sub] at hzero
    rw [integral_sub hint_t1
      ((integrable_intervalIntegral_comp_ctmcPath (μ := μ) Qg2 hst).integrableOn (s := E))] at hzero
    linarith
  let F_cross : Icc (0 : ℝ) t × CtmcSample d → ℝ := fun p ↦ Qg (P p.1.1.toNNReal p.2) *
    (g (P t p.2) - (∫ v in (0 : ℝ)..(t : ℝ), Qg (P v.toNNReal p.2)) +
      ∫ v in (0 : ℝ)..p.1.1, Qg (P v.toNNReal p.2))
  have hF_cross_sm : StronglyMeasurable[(inferInstance : MeasurableSpace (Icc (0 : ℝ) t)).prod
      (ℱ t)] F_cross := by
    let _ : MeasurableSpace (Icc (0 : ℝ) t × CtmcSample d) :=
      (inferInstance : MeasurableSpace (Icc (0 : ℝ) t)).prod (ℱ t)
    exact (stronglyMeasurable_prod_ctmcPath_comp_Icc Qg t).mul
      ((((stronglyMeasurable_ctmcPath_comp g t).sub
        (stronglyMeasurable_integral_comp_ctmcPath Qg t)).comp_measurable measurable_snd).add
        (stronglyMeasurable_prod_integral_comp_ctmcPath_Icc Qg t))
  have h_sw_pair := setIntegral_intervalIntegral_swap (μ := μ) hst hE_top hF_cross_sm
    (C := (∑ x : S, |Qg x|) * ((∑ x : S, |g x|) + 2 * ((t : ℝ) * ∑ x : S, |Qg x|)))
    (fun p ↦ by
      dsimp only [F_cross]; rw [abs_mul]
      have h_it := abs_integral_comp_ctmcPath_le Qg (NNReal.coe_nonneg t) p.2
      have h_iu := abs_integral_comp_ctmcPath_le Qg p.1.2.1 p.2; rw [sub_zero] at h_it h_iu
      have h_iu' := h_iu.trans (mul_le_mul_of_nonneg_right p.1.2.2
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      exact mul_le_mul (abs_comp_ctmcPath_le Qg _ p.2) (by
        linarith [abs_add_le (g (P t p.2) - ∫ v in (0 : ℝ)..(t : ℝ), Qg (P v.toNNReal p.2))
          (∫ v in (0 : ℝ)..p.1.1, Qg (P v.toNNReal p.2)),
          abs_sub (g (P t p.2)) (∫ v in (0 : ℝ)..(t : ℝ), Qg (P v.toNNReal p.2)),
          abs_comp_ctmcPath_le g t p.2]) (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    (f := fun ω u ↦ Qg (P u.toNNReal ω) * (g (P u.toNNReal ω) + (M t ω - M u.toNNReal ω)))
    fun ω u hu ↦ by
      simp only [F_cross, M, P, dynkinMartingale_def,
        Real.coe_toNNReal _ ((NNReal.coe_nonneg s).trans hu.1.le)]; ring
  have hterm3 : ∫ ω in E, (∫ u in (s : ℝ)..(t : ℝ), Qg (P u.toNNReal ω) *
        (g (P u.toNNReal ω) + (M t ω - M u.toNNReal ω))) ∂μ =
      ∫ ω in E, (∫ u in (s : ℝ)..(t : ℝ), g (P u.toNNReal ω) * Qg (P u.toNNReal ω)) ∂μ :=
    h_sw_pair.2.trans ((intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.mpr hst)] at hu
      have hsu := (Real.le_toNNReal_iff_coe_le ((NNReal.coe_nonneg s).trans hu.1)).mpr hu.1
      have hut := Real.toNNReal_le_iff_le_coe.mpr hu.2
      rw [show (fun ω ↦ Qg (P u.toNNReal ω) * (g (P u.toNNReal ω) + (M t ω - M u.toNNReal ω))) =
          fun ω ↦ g (P u.toNNReal ω) * Qg (P u.toNNReal ω) +
            Qg (P u.toNNReal ω) * (M t ω - M u.toNNReal ω) by ext ω; ring,
        integral_add (integrable_comp_ctmcPath (fun x ↦ g x * Qg x) _).integrableOn
          (hmul_int (stronglyMeasurable_ctmcPath_comp Qg u.toNNReal)
            (abs_comp_ctmcPath_le Qg u.toNNReal)),
        hmul_zero hsu hut (stronglyMeasurable_ctmcPath_comp Qg u.toNNReal)
          (abs_comp_ctmcPath_le Qg u.toNNReal), add_zero]).trans
      (setIntegral_intervalIntegral_swap (μ := μ) hst hE_top
        (f := fun ω u ↦ g (P u.toNNReal ω) * Qg (P u.toNNReal ω))
        (stronglyMeasurable_prod_ctmcPath_comp_Icc (fun x ↦ g x * Qg x) t)
        (fun p ↦ abs_comp_ctmcPath_le (fun x ↦ g x * Qg x) p.1.1.toNNReal p.2)
        (fun _ _ _ ↦ rfl)).2.symm)
  have hint_t2 : IntegrableOn (fun ω ↦ 2 * (g (P s ω) * (M t ω - M s ω))) E μ :=
    (hmul_int (stronglyMeasurable_ctmcPath_comp g s) (abs_comp_ctmcPath_le g s)).const_mul 2
  have h12 : IntegrableOn (fun ω ↦ (g (P t ω) ^ 2 - g (P s ω) ^ 2) -
      2 * (g (P s ω) * (M t ω - M s ω))) E μ := hint_t1.sub hint_t2
  simp_rw [h_decomp_pt]
  rw [integral_sub h12 (h_sw_pair.1.const_mul 2), integral_sub hint_t1 hint_t2,
    integral_const_mul, integral_const_mul, hterm1,
    hmul_zero le_rfl hst (stronglyMeasurable_ctmcPath_comp g s) (abs_comp_ctmcPath_le g s),
    hterm3, mul_zero, sub_zero, ← integral_const_mul,
    ← integral_sub (integrable_intervalIntegral_comp_ctmcPath Qg2 hst).integrableOn
      ((integrable_intervalIntegral_comp_ctmcPath (fun x ↦ g x * Qg x) hst).const_mul
        2).integrableOn]
  refine setIntegral_congr_fun hE_top fun ω _ ↦ ?_
  rw [dynkinQuadVar_sub, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (intervalIntegrable_comp_ctmcPath Qg2 (s : ℝ) (t : ℝ) ω)
      ((intervalIntegrable_comp_ctmcPath (fun x ↦ g x * Qg x) (s : ℝ) (t : ℝ) ω).const_mul 2)]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have hcc := jumpGenerator_sq_sub_two_mul q g (P u.toNNReal ω)
  dsimp only [Qg2, Qg, P] at hcc ⊢; linarith

/-- Second-moment identity `𝔼[(M_t^g)^2] = 𝔼[⟨M^g⟩_t]` for Dynkin's martingale. -/
theorem integral_sq_dynkinMartingale_eq_integral_dynkinQuadVar (g : S → ℝ) (t : ℝ≥0) :
    ∫ ω, (dynkinMartingale q g t ω) ^ 2 ∂(ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound) =
      ∫ ω, dynkinQuadVar q g t ω ∂(ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound) := by
  let μ := ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound
  have := isProbabilityMeasure_ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound
  have hN := martingale_dynkinMartingale_sq_sub_dynkinQuadVar ν hν_nn hν_sum q hq hΛ hbound g
  have h0 := hN.setIntegral_eq (zero_le (a := t)) MeasurableSet.univ
  simp only [Measure.restrict_univ, dynkinMartingale_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, dynkinQuadVar_zero, sub_self, integral_zero] at h0
  have hA_int : Integrable (dynkinQuadVar q g t) μ :=
    integrable_intervalIntegral_comp_ctmcPath (fun x ↦ ∑ y, q x y * (g y - g x) ^ 2) zero_le
  have hM_int : Integrable (fun ω ↦ (dynkinMartingale q g t ω) ^ 2) μ :=
    ((hN.integrable t).add hA_int).congr (Eventually.of_forall fun ω ↦ by simp [sub_add_cancel])
  rw [integral_sub hM_int hA_int] at h0; linarith

end QuadVarTheorems

end QuadVarDoobStopping

end Papers.arxiv_2503_22784

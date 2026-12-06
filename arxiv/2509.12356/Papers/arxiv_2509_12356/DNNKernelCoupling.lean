module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob R. Juergens, "Jackknife Variance
   Estimation for Hájek-Dominated Generalized U-Statistics", arXiv:2509.12356,
   https://arxiv.org/abs/2509.12356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12356.TDNNDefs
public import PaperLib.Probability.Copula.Measure
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Cdf

/-!
# DNN Kernel Lemmas, Coupled Embeddings, and Radial PIT

Coupled sample embeddings $(D_{[s]}, D'_{[s]})$ sharing $c$ observations, radial probability
integral transform (PIT), Demirkaya Lemma 12 (`lem:dem12`), and Demirkaya Lemma 13 (`lem:dem13`).

## Main declarations

- `sharedLeftEmb`, `sharedRightEmb`, `coupledLeftSample`, `coupledRightSample`: coupled
  embeddings for $(D_{[s]}, D'_{[s]})$ sharing their first $c$ observations.
- `IsNprModel.map_measureReal_closedBall_dist`, `IsNprModel.prod_measure_dist_eq_zero`,
  `IsNprModel.ae_dist_le_iff_measureReal_closedBall_le`: radial PIT, a.s. distinct distances, and
  plateau-null characterization.
- `ae_dnnSelector_mul_eq_zero`, `ae_sum_dnnSelector_eq_one`, `integral_dnnSelector_eq_inv`,
  `integral_mul_dnnSelector_eq_profile`, `condExp_dnnSelector_ae_eq_profile`: Demirkaya Lemma 12.
- `tendsto_integral_mul_nat_mul_dnnSelectorProfile`,
  `tendsto_integral_mul_dnnSelector_of_tendsto`: Demirkaya Lemma 13.

## Source correspondence

From `arXiv:2509.12356` (`Parts/Supp_TDNN_KernelResults.tex`):

- Lemma 6: `ae_dnnSelector_mul_eq_zero`, `ae_sum_dnnSelector_eq_one`,
  `integral_dnnSelector_eq_inv`, `integral_mul_dnnSelector_eq_profile`,
  `condExp_dnnSelector_ae_eq_profile`, `condExp_dnnSelector_ae_eq_profile_pair`.
- Lemma 7: `tendsto_integral_mul_nat_mul_dnnSelectorProfile`,
  `tendsto_integral_mul_dnnSelector_of_tendsto`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval Topology

namespace Papers.arxiv_2509_12356

/-! ### 1. Coupled Sample Embeddings and Radial PIT -/

section CouplingAndPit

/-- Left subsample embedding `Fin s ↪ Fin (2 * s - c)` selecting the first `s` slots of a
coupled array of size `2 * s - c` (with `c ≤ s`). -/
def sharedLeftEmb (c s : ℕ) (hcs : c ≤ s) : Fin s ↪ Fin (2 * s - c) where
  toFun i := ⟨i.1, by omega⟩
  inj' i j h := Fin.ext (Fin.mk.inj h)

lemma sharedLeftEmb_def (c s : ℕ) (hcs : c ≤ s) :
    (sharedLeftEmb c s hcs : Fin s → Fin (2 * s - c)) = fun i ↦ ⟨i.1, by omega⟩ := (rfl)

@[simp]
lemma sharedLeftEmb_apply (c s : ℕ) (hcs : c ≤ s) (i : Fin s) :
    sharedLeftEmb c s hcs i = ⟨i.1, by omega⟩ := (rfl)

/-- Right subsample embedding `Fin s ↪ Fin (2 * s - c)` sharing the first `c` slots and shifting
indices `i ≥ c` to `{s, ..., 2 * s - c - 1}`. -/
def sharedRightEmb (c s : ℕ) (hcs : c ≤ s) : Fin s ↪ Fin (2 * s - c) where
  toFun i := if i.1 < c then ⟨i.1, by omega⟩ else ⟨i.1 + (s - c), by omega⟩
  inj' i j h := by
    dsimp only at h
    split_ifs at h with hi hj hj
    · exact Fin.ext (Fin.mk.inj h)
    · have hij : i.1 = j.1 + (s - c) := Fin.mk.inj h; omega
    · have hij : i.1 + (s - c) = j.1 := Fin.mk.inj h; omega
    · have hij : i.1 + (s - c) = j.1 + (s - c) := Fin.mk.inj h; exact Fin.ext (by omega)

lemma sharedRightEmb_def (c s : ℕ) (hcs : c ≤ s) :
    (sharedRightEmb c s hcs : Fin s → Fin (2 * s - c)) =
      fun i ↦ if i.1 < c then ⟨i.1, by omega⟩ else ⟨i.1 + (s - c), by omega⟩ := (rfl)

@[simp]
lemma sharedRightEmb_apply (c s : ℕ) (hcs : c ≤ s) (i : Fin s) :
    sharedRightEmb c s hcs i =
      if i.1 < c then ⟨i.1, by omega⟩ else ⟨i.1 + (s - c), by omega⟩ := (rfl)

lemma sharedRightEmb_of_lt {c s : ℕ} (hcs : c ≤ s) {i : Fin s} (hi : i.1 < c) :
    sharedRightEmb c s hcs i = sharedLeftEmb c s hcs i := by
  simp [hi]

lemma sharedRightEmb_of_le {c s : ℕ} (hcs : c ≤ s) {i : Fin s} (hi : c ≤ i.1) :
    sharedRightEmb c s hcs i = ⟨i.1 + (s - c), by omega⟩ := by
  simp [not_lt.mpr hi]

lemma sharedLeftEmb_ne_sharedRightEmb_of_le {c s : ℕ} (hcs : c ≤ s) {i j : Fin s}
    (hj : c ≤ j.1) : sharedLeftEmb c s hcs i ≠ sharedRightEmb c s hcs j := by
  intro h
  rw [sharedLeftEmb_apply, sharedRightEmb_of_le hcs hj] at h
  have := Fin.mk.inj h
  omega

/-- Left coupled subsample $D_{[s]}$ extracted from $2s - c$ independent observations. -/
def coupledLeftSample {α : Type*} {c s : ℕ} (hcs : c ≤ s) (W : Fin (2 * s - c) → α) :
    Fin s → α :=
  W ∘ sharedLeftEmb c s hcs

lemma coupledLeftSample_def {α : Type*} {c s : ℕ} (hcs : c ≤ s) (W : Fin (2 * s - c) → α) :
    coupledLeftSample hcs W = W ∘ sharedLeftEmb c s hcs := (rfl)

@[simp, grind =]
lemma coupledLeftSample_apply {α : Type*} {c s : ℕ} (hcs : c ≤ s) (W : Fin (2 * s - c) → α)
    (i : Fin s) : coupledLeftSample hcs W i = W (sharedLeftEmb c s hcs i) := (rfl)

/-- Right coupled subsample $D'_{[s]}$ sharing the first $c$ observations with $D_{[s]}$. -/
def coupledRightSample {α : Type*} {c s : ℕ} (hcs : c ≤ s) (W : Fin (2 * s - c) → α) :
    Fin s → α :=
  W ∘ sharedRightEmb c s hcs

lemma coupledRightSample_def {α : Type*} {c s : ℕ} (hcs : c ≤ s) (W : Fin (2 * s - c) → α) :
    coupledRightSample hcs W = W ∘ sharedRightEmb c s hcs := (rfl)

@[simp, grind =]
lemma coupledRightSample_apply {α : Type*} {c s : ℕ} (hcs : c ≤ s) (W : Fin (2 * s - c) → α)
    (i : Fin s) : coupledRightSample hcs W i = W (sharedRightEmb c s hcs i) := (rfl)

lemma coupledLeftSample_shared {α : Type*} {c s : ℕ} (hcs : c ≤ s) (W : Fin (2 * s - c) → α)
    {i : Fin s} (hi : i.1 < c) :
    coupledLeftSample hcs W i = W ⟨i.1, by omega⟩ := (rfl)

lemma coupledRightSample_shared {α : Type*} {c s : ℕ} (hcs : c ≤ s) (W : Fin (2 * s - c) → α)
    {i : Fin s} (hi : i.1 < c) :
    coupledRightSample hcs W i = W ⟨i.1, by omega⟩ := by
  simp [hi]

lemma coupledRightSample_eq_left_of_lt {α : Type*} {c s : ℕ} (hcs : c ≤ s)
    (W : Fin (2 * s - c) → α) {i : Fin s} (hi : i.1 < c) :
    coupledRightSample hcs W i = coupledLeftSample hcs W i := by
  simp [hi]

theorem measurable_coupledLeftSample {α : Type*} [MeasurableSpace α] {c s : ℕ} (hcs : c ≤ s) :
    Measurable (coupledLeftSample (α := α) hcs) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (sharedLeftEmb c s hcs i)

theorem measurable_coupledRightSample {α : Type*} [MeasurableSpace α] {c s : ℕ} (hcs : c ≤ s) :
    Measurable (coupledRightSample (α := α) hcs) :=
  Measurable.of_eval fun i ↦ measurable_pi_apply (sharedRightEmb c s hcs i)

theorem measurePreserving_coupledLeftSample {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {c s : ℕ} (hcs : c ≤ s) :
    MeasurePreserving (coupledLeftSample (α := α) hcs)
      (Measure.pi fun _ : Fin (2 * s - c) ↦ ν) (Measure.pi fun _ : Fin s ↦ ν) :=
  TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ ν) (sharedLeftEmb c s hcs)

theorem measurePreserving_coupledRightSample {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {c s : ℕ} (hcs : c ≤ s) :
    MeasurePreserving (coupledRightSample (α := α) hcs)
      (Measure.pi fun _ : Fin (2 * s - c) ↦ ν) (Measure.pi fun _ : Fin s ↦ ν) :=
  TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ ν) (sharedRightEmb c s hcs)

section RadialPit

variable {k : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
  {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}

lemma IsNprModel.nontrivial (hM : IsNprModel φ f μ σSq P_XY) :
    Nontrivial (EuclideanSpace ℝ (Fin k)) := by
  refine ⟨⟨0, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), fun h ↦ ?_⟩⟩
  have h0 := congrFun (congrArg WithLp.ofLp h) ⟨0, hM.hk⟩
  simp at h0

theorem IsNprModel.absolutelyContinuous_volume (hM : IsNprModel φ f μ σSq P_XY) :
    φ ≪ volume :=
  hM.eq_withDensity ▸ withDensity_absolutelyContinuous _ _

theorem IsNprModel.measure_sphere_eq_zero (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) (r : ℝ) : φ (Metric.sphere x r) = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) := hM.nontrivial
  exact hM.absolutelyContinuous_volume (Measure.addHaar_sphere volume x r)

theorem IsNprModel.nullSingletonClass_map_dist (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) : NullSingletonClass (φ.map (dist x)) := by
  refine ⟨fun r ↦ ?_⟩
  have hdist : Measurable (dist x) := (continuous_const.dist continuous_id).measurable
  rw [Measure.map_apply hdist (measurableSet_singleton r)]
  have hpre : dist x ⁻¹' {r} = Metric.sphere x r := by
    ext u
    simp only [mem_preimage, mem_singleton_iff, Metric.mem_sphere, dist_comm]
  rw [hpre]
  exact hM.measure_sphere_eq_zero x r

theorem IsNprModel.cdf_map_dist (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) (r : ℝ) :
    cdf (φ.map (dist x)) r = φ.real (Metric.closedBall x r) := by
  have := hM.prob_φ
  have hdist : Measurable (dist x) := (continuous_const.dist continuous_id).measurable
  rw [Measure.cdf_map φ (dist x) hdist.aemeasurable r]
  congr 1
  ext u
  simp [Metric.mem_closedBall, dist_comm]

lemma measurable_measureReal_closedBall_dist (φ : Measure (EuclideanSpace ℝ (Fin k)))
    (x : EuclideanSpace ℝ (Fin k)) :
    Measurable (fun u ↦ φ.real (Metric.closedBall x (dist x u))) := by
  have hmono : Monotone (fun r : ℝ ↦ φ (Metric.closedBall x r)) :=
    fun _ _ h ↦ measure_mono (Metric.closedBall_subset_closedBall h)
  exact (ENNReal.measurable_toReal.comp hmono.measurable).comp
    (continuous_const.dist continuous_id).measurable

theorem IsNprModel.map_measureReal_closedBall_dist (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) :
    φ.map (fun u ↦ φ.real (Metric.closedBall x (dist x u))) = unitUniformMeasure := by
  have := hM.prob_φ
  have hdist : Measurable (dist x) := (continuous_const.dist continuous_id).measurable
  let ν : Measure ℝ := φ.map (dist x)
  have : IsProbabilityMeasure ν := inferInstance
  have : NullSingletonClass ν := hM.nullSingletonClass_map_dist x
  have hfun : (fun u ↦ φ.real (Metric.closedBall x (dist x u))) = (cdf ν) ∘ (dist x) := by
    ext u
    exact (hM.cdf_map_dist x (dist x u)).symm
  rw [hfun, ← Measure.map_map (monotone_cdf ν).measurable hdist]
  change ν.map (cdf ν) = unitUniformMeasure
  have : IsProbabilityMeasure (ν.map (cdf ν)) := inferInstance
  rw [← Measure.cdf_eq_iff]
  ext y
  rw [cdf_unitUniformMeasure,
    Measure.cdf_map ν (cdf ν) (monotone_cdf ν).measurable.aemeasurable y]
  rcases lt_or_ge y 1 with hy1 | hy1
  · rw [measureReal_def, show (cdf ν ⁻¹' Set.Iic y) = {r | cdf ν r ≤ y} from rfl,
      Measure.cdf_sublevel_measure ν y hy1, min_eq_left hy1.le]
    rcases le_total 0 y with hy0 | hy0
    · rw [ENNReal.toReal_ofReal hy0, max_eq_right hy0]
    · rw [ENNReal.ofReal_eq_zero.mpr hy0, ENNReal.toReal_zero, max_eq_left hy0]
  · have huniv : cdf ν ⁻¹' Set.Iic y = Set.univ :=
      Set.eq_univ_of_forall fun r ↦ (cdf_le_one ν r).trans hy1
    rw [huniv, probReal_univ, min_eq_right hy1, max_eq_right zero_le_one]

theorem IsNprModel.prod_map_measureReal_closedBall_dist (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) :
    (φ.prod φ).map (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      (φ.real (Metric.closedBall x (dist x p.1)),
       φ.real (Metric.closedBall x (dist x p.2)))) =
      unitUniformMeasure.prod unitUniformMeasure := by
  have := hM.prob_φ
  have hm := measurable_measureReal_closedBall_dist φ x
  rw [show (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      (φ.real (Metric.closedBall x (dist x p.1)),
       φ.real (Metric.closedBall x (dist x p.2)))) =
      Prod.map (fun u ↦ φ.real (Metric.closedBall x (dist x u)))
        (fun u ↦ φ.real (Metric.closedBall x (dist x u))) from rfl,
    ← Measure.map_prod_map φ φ hm hm, hM.map_measureReal_closedBall_dist x]

theorem IsNprModel.prod_measure_dist_eq_zero (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) :
    (φ.prod φ) {p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) |
      dist x p.1 = dist x p.2} = 0 := by
  have := hM.prob_φ
  have hdist : Measurable (dist x) := (continuous_const.dist continuous_id).measurable
  have hmeas : MeasurableSet {p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) |
      dist x p.1 = dist x p.2} :=
    measurableSet_eq_fun (hdist.comp measurable_fst) (hdist.comp measurable_snd)
  rw [Measure.prod_apply hmeas]
  refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hmeas).aemeasurable).mpr
    (Eventually.of_forall fun u ↦ ?_)
  have hsec : Prod.mk u ⁻¹' {p | dist x p.1 = dist x p.2} = Metric.sphere x (dist x u) := by
    ext v; simp only [mem_preimage, mem_ofPred_eq, Metric.mem_sphere, dist_comm v x]; exact eq_comm
  dsimp only
  simp only [Pi.zero_apply]
  rw [hsec, hM.measure_sphere_eq_zero x (dist x u)]

theorem IsNprModel.ae_dist_le_iff_measureReal_closedBall_le (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) :
    ∀ᵐ p ∂(φ.prod φ),
      (dist x p.2 ≤ dist x p.1 ↔
        φ.real (Metric.closedBall x (dist x p.2)) ≤ φ.real (Metric.closedBall x (dist x p.1))) := by
  have := hM.prob_φ
  have hdist : Measurable (dist x) := (continuous_const.dist continuous_id).measurable
  have hbad : (φ.prod φ) {p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) |
      dist x p.1 < dist x p.2 ∧
        φ.real (Metric.closedBall x (dist x p.1)) =
          φ.real (Metric.closedBall x (dist x p.2))} = 0 := by
    have hmeas : MeasurableSet {p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) |
        dist x p.1 < dist x p.2 ∧
          φ.real (Metric.closedBall x (dist x p.1)) =
            φ.real (Metric.closedBall x (dist x p.2))} :=
      (measurableSet_lt (hdist.comp measurable_fst) (hdist.comp measurable_snd)).inter
        (measurableSet_eq_fun ((measurable_measureReal_closedBall_dist φ x).comp measurable_fst)
          ((measurable_measureReal_closedBall_dist φ x).comp measurable_snd))
    rw [Measure.prod_apply hmeas]
    refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hmeas).aemeasurable).mpr
      (Eventually.of_forall fun u ↦ ?_)
    have hae_ν : ∀ᵐ r ∂(φ.map (dist x)),
        ¬ (dist x u < r ∧ cdf (φ.map (dist x)) (dist x u) = cdf (φ.map (dist x)) r) :=
      Measure.ae_not_of_lt_of_cdf_eq (φ.map (dist x)) (dist x u)
    have hae_φ : ∀ᵐ v ∂φ, ¬ (dist x u < dist x v ∧
        φ.real (Metric.closedBall x (dist x u)) = φ.real (Metric.closedBall x (dist x v))) := by
      filter_upwards [ae_of_ae_map hdist.aemeasurable hae_ν] with v hv
      simpa only [hM.cdf_map_dist] using hv
    simp only [Pi.zero_apply]
    change φ {v | dist x u < dist x v ∧
      φ.real (Metric.closedBall x (dist x u)) = φ.real (Metric.closedBall x (dist x v))} = 0
    simpa only [not_not] using ae_iff.mp hae_φ
  rw [ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_) hbad
  simp only [mem_ofPred_eq] at hp
  by_contra hnot
  have hlt : dist x p.1 < dist x p.2 := by
    rcases le_or_gt (dist x p.2) (dist x p.1) with hle | hlt
    · exact absurd (iff_of_true hle (measureReal_mono (Metric.closedBall_subset_closedBall hle))) hp
    · exact hlt
  have hle_ball : φ.real (Metric.closedBall x (dist x p.2)) ≤
      φ.real (Metric.closedBall x (dist x p.1)) := by
    by_contra hgt; exact hp (iff_of_false hlt.not_ge hgt)
  exact hnot ⟨hlt, le_antisymm (measureReal_mono (Metric.closedBall_subset_closedBall hlt.le))
    hle_ball⟩

end RadialPit

end CouplingAndPit

lemma condExp_eq_of_pullback {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure β} [IsFiniteMeasure μ]
    {T : Ω → β} (hT_meas : Measurable T) (hT_law : HasLaw T μ P)
    {f : Ω → ℝ} (hf_int : Integrable f P)
    {K : β → ℝ} (hK_meas : Measurable K) (hK_int : Integrable (fun ω ↦ K (T ω)) P)
    (hpull : ∀ {G : β → ℝ}, Measurable G → Integrable G μ →
      ∫ ω, G (T ω) * f ω ∂P = ∫ y, G y * K y ∂μ) :
    P[f | MeasurableSpace.comap T inferInstance] =ᵐ[P] fun ω ↦ K (T ω) := by
  have hmSub : MeasurableSpace.comap T inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hT_meas.comap_le
  have hK_sm : StronglyMeasurable[MeasurableSpace.comap T inferInstance] (fun ω ↦ K (T ω)) :=
    (hK_meas.comp (comap_measurable _)).stronglyMeasurable
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hmSub hf_int
    (fun _ _ _ ↦ hK_int.integrableOn) (fun A hA _ ↦ ?_) hK_sm.aestronglyMeasurable
  rcases hA with ⟨S, hS, rfl⟩
  let G : β → ℝ := S.indicator (fun _ ↦ 1)
  have hG_meas : Measurable G := measurable_const.indicator hS
  have hG_int : Integrable G μ := (integrable_const (1 : ℝ)).indicator hS
  have hlhs : ∫ ω in T ⁻¹' S, K (T ω) ∂P = ∫ y, G y * K y ∂μ := by
    rw [← integral_indicator (hT_meas hS)]
    have hcongr : ∫ ω, (T ⁻¹' S).indicator (fun ω ↦ K (T ω)) ω ∂P =
        ∫ ω, (fun y ↦ G y * K y) (T ω) ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by by_cases hω : T ω ∈ S <;> simp [G, hω])
    rw [hcongr, ← Function.comp_def (fun y ↦ G y * K y)]
    exact hT_law.integral_comp (hG_meas.mul hK_meas).aestronglyMeasurable
  have hrhs : ∫ ω in T ⁻¹' S, f ω ∂P = ∫ ω, G (T ω) * f ω ∂P := by
    rw [← integral_indicator (hT_meas hS)]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by by_cases hω : T ω ∈ S <;> simp [G, hω])
  rw [hlhs, hrhs, hpull hG_meas hG_int]

/-! ### 2. Demirkaya Lemma 12 (`lem:dem12`) -/

section Dem12

variable {k s : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
  {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Fin s → Ω → EuclideanSpace ℝ (Fin k) × ℝ}

lemma hasLaw_pi_Z (hZ_indep : iIndepFun Z P) (hZ_law : ∀ i, HasLaw (Z i) P_XY P) :
    HasLaw (fun ω r ↦ Z r ω) (Measure.pi fun _ : Fin s ↦ P_XY) P := by
  refine ⟨AEMeasurable.of_eval fun r ↦ (hZ_law r).aemeasurable, ?_⟩
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun r ↦ (hZ_law r).aemeasurable).mp hZ_indep]
  congr 1; funext r; exact (hZ_law r).map_eq

omit [IsProbabilityMeasure P] in
lemma hasLaw_fst_Z (hM : IsNprModel φ f μ σSq P_XY)
    (hZ_law : ∀ i, HasLaw (Z i) P_XY P) (i : Fin s) :
    HasLaw (fun ω ↦ (Z i ω).1) φ P := by
  have h := hM.measurePreserving_fst.hasLaw.comp (hZ_law i)
  simpa only [Function.comp_def, hM.fst_eq] using h

lemma hasLaw_pi_fst (hM : IsNprModel φ f μ σSq P_XY)
    (hZ_indep : iIndepFun Z P) (hZ_law : ∀ i, HasLaw (Z i) P_XY P) :
    HasLaw (fun ω r ↦ (Z r ω).1) (Measure.pi fun _ : Fin s ↦ φ) P := by
  have := hM.prob_φ; have := hM.prob_P_XY
  have hind : iIndepFun (fun r ω ↦ (Z r ω).1) P :=
    hZ_indep.comp (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
  refine ⟨AEMeasurable.of_eval fun r ↦ (hasLaw_fst_Z hM hZ_law r).aemeasurable, ?_⟩
  rw [(iIndepFun_iff_map_fun_eq_pi_map
    fun r ↦ (hasLaw_fst_Z hM hZ_law r).aemeasurable).mp hind]
  congr 1; funext r; exact (hasLaw_fst_Z hM hZ_law r).map_eq

omit [IsProbabilityMeasure P] in
theorem ae_dnnSelector_mul_eq_zero (x : EuclideanSpace ℝ (Fin k))
    (Z : Fin s → Ω → EuclideanSpace ℝ (Fin k) × ℝ) {i j : Fin s} (hij : i ≠ j) :
    ∀ᵐ ω ∂P, dnnSelector x (fun r ↦ Z r ω) i * dnnSelector x (fun r ↦ Z r ω) j = 0 :=
  Eventually.of_forall fun ω ↦ dnnSelector_mul_eq_zero_of_ne x (fun r ↦ Z r ω) hij

theorem ae_injective_dist_of_isNprModel (hM : IsNprModel φ f μ σSq P_XY)
    (hZ_indep : iIndepFun Z P) (hZ_law : ∀ i, HasLaw (Z i) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) :
    ∀ᵐ ω ∂P, Function.Injective (fun j ↦ dist x (Z j ω).1) := by
  have := hM.prob_φ; have := hM.prob_P_XY
  have hX_pi := hasLaw_pi_fst hM hZ_indep hZ_law
  have hpair_null : ∀ {a b : Fin s}, a ≠ b →
      P {ω | dist x (Z a ω).1 = dist x (Z b ω).1} = 0 := by
    intro a b hab
    have hpair : HasLaw (fun ω ↦ ((Z a ω).1, (Z b ω).1)) (φ.prod φ) P :=
      (TauCeti.measurePreserving_eval_pair (fun _ : Fin s ↦ φ) hab).hasLaw.comp hX_pi
    have hdist : Measurable (dist x) := (continuous_const.dist continuous_id).measurable
    have hset : MeasurableSet {p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) |
        dist x p.1 = dist x p.2} :=
      measurableSet_eq_fun (hdist.comp measurable_fst) (hdist.comp measurable_snd)
    have hpre : (fun ω ↦ ((Z a ω).1, (Z b ω).1)) ⁻¹'
        {p | dist x p.1 = dist x p.2} = {ω | dist x (Z a ω).1 = dist x (Z b ω).1} := rfl
    rw [← hpre, ← Measure.map_apply₀ hpair.aemeasurable hset.nullMeasurableSet, hpair.map_eq]
    exact hM.prod_measure_dist_eq_zero x
  have hfin : ∀ a b : Fin s, ∀ᵐ ω ∂P, a ≠ b → dist x (Z a ω).1 ≠ dist x (Z b ω).1 := by
    intro a b
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ h ↦ absurd hab h
    · rw [ae_iff]
      refine measure_mono_null (fun ω hω ↦ ?_) (hpair_null hab)
      simp only [mem_ofPred_eq, not_forall, not_not] at hω
      exact hω.2
  have hfin' : ∀ a : Fin s, ∀ᵐ ω ∂P, ∀ b : Fin s, a ≠ b → dist x (Z a ω).1 ≠ dist x (Z b ω).1 :=
    fun a ↦ ae_all_iff.mpr (hfin a)
  filter_upwards [ae_all_iff.mpr hfin'] with ω hω a b heq
  by_contra hab
  exact hω a b hab heq

theorem ae_sum_dnnSelector_eq_one (hM : IsNprModel φ f μ σSq P_XY) (hs : 1 ≤ s)
    (hZ_indep : iIndepFun Z P) (hZ_law : ∀ i, HasLaw (Z i) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) :
    ∀ᵐ ω ∂P, ∑ i : Fin s, dnnSelector x (fun r ↦ Z r ω) i = 1 := by
  filter_upwards [ae_injective_dist_of_isNprModel hM hZ_indep hZ_law x] with ω hω
  exact sum_dnnSelector_eq_one_of_injective hs x (fun r ↦ Z r ω) hω

lemma integrable_dnnSelector (x : EuclideanSpace ℝ (Fin k))
    (hZ_law : ∀ i, HasLaw (Z i) P_XY P) (i : Fin s) :
    Integrable (fun ω ↦ dnnSelector x (fun r ↦ Z r ω) i) P := by
  have hm : AEMeasurable (fun ω r ↦ Z r ω) P :=
    AEMeasurable.of_eval fun r ↦ (hZ_law r).aemeasurable
  have hsm : AEStronglyMeasurable (fun ω ↦ dnnSelector x (fun r ↦ Z r ω) i) P :=
    ((measurable_dnnSelector x i).comp_aemeasurable hm).aestronglyMeasurable
  refine Integrable.of_bound hsm 1 (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (dnnSelector_nonneg x _ i)]
  exact dnnSelector_le_one x _ i

theorem integral_dnnSelector_eq_inv (hM : IsNprModel φ f μ σSq P_XY) (hs : 1 ≤ s)
    (hZ_indep : iIndepFun Z P) (hZ_law : ∀ i, HasLaw (Z i) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) (i : Fin s) :
    ∫ ω, dnnSelector x (fun r ↦ Z r ω) i ∂P = (s : ℝ)⁻¹ := by
  have := hM.prob_P_XY
  have hjoint := hasLaw_pi_Z hZ_indep hZ_law
  have heq : ∀ j : Fin s,
      ∫ ω, dnnSelector x (fun r ↦ Z r ω) j ∂P =
        ∫ ω, dnnSelector x (fun r ↦ Z r ω) i ∂P := by
    intro j
    rw [← Function.comp_def (fun d ↦ dnnSelector x d j),
      hjoint.integral_comp (measurable_dnnSelector x j).aestronglyMeasurable,
      ← Function.comp_def (fun d ↦ dnnSelector x d i),
      hjoint.integral_comp (measurable_dnnSelector x i).aestronglyMeasurable]
    let e := Equiv.swap i j
    have hmp : MeasurePreserving (fun d : Fin s → EuclideanSpace ℝ (Fin k) × ℝ ↦ d ∘ e)
        (Measure.pi fun _ ↦ P_XY) (Measure.pi fun _ ↦ P_XY) :=
      TauCeti.measurePreserving_pi_comp_embedding (fun _ ↦ P_XY) e.toEmbedding
    rw [← hmp.hasLaw.integral_comp (measurable_dnnSelector x i).aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun d ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [dnnSelector_apply, dnnSelector_apply]
    symm
    exact (knnWeight_comp_equiv e 1 (fun r ↦ (d r).1) x i).trans (by simp [e])
  have hsum : ∑ j : Fin s, ∫ ω, dnnSelector x (fun r ↦ Z r ω) j ∂P = 1 := by
    rw [← integral_finsetSum _ fun j _ ↦ integrable_dnnSelector x hZ_law j]
    rw [integral_congr_ae (ae_sum_dnnSelector_eq_one hM hs hZ_indep hZ_law x)]
    simp
  simp_rw [heq] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact eq_inv_of_mul_eq_one_right hsum

private lemma dnnSelector_eq_prod_ite (x : EuclideanSpace ℝ (Fin k))
    (D : Fin s → EuclideanSpace ℝ (Fin k) × ℝ) (i : Fin s) :
    dnnSelector x D i =
      ∏ r : {r : Fin s // r ≠ i}, if dist x (D i).1 < dist x (D r.1).1 then (1 : ℝ) else 0 := by
  classical
  rw [dnnSelector_eq_ite_lt]
  split_ifs with h
  · exact (Finset.prod_eq_one fun r _ ↦ by simp [h r.1 r.2]).symm
  · push Not at h
    rcases h with ⟨j, hj, hle⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj⟩ : {r : Fin s // r ≠ i}))
      (by simp [not_lt.mpr hle])).symm

private lemma integral_mul_pair_dnnSelector_eq_profile (hM : IsNprModel φ f μ σSq P_XY)
    (hZ_indep : iIndepFun Z P) (hZ_law : ∀ i, HasLaw (Z i) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) (i : Fin s)
    {h : EuclideanSpace ℝ (Fin k) × ℝ → ℝ} (hh_int : Integrable h P_XY) :
    ∫ ω, h (Z i ω) * dnnSelector x (fun r ↦ Z r ω) i ∂P =
      ∫ z, h z * dnnSelectorProfile φ s x z.1 ∂P_XY := by
  have := hM.prob_φ; have := hM.prob_P_XY
  let h₀ := hh_int.aestronglyMeasurable.mk h
  have hh₀_meas : Measurable h₀ := hh_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hh₀_ae : h =ᵐ[P_XY] h₀ := hh_int.aestronglyMeasurable.ae_eq_mk
  have hh₀_int : Integrable h₀ P_XY := hh_int.congr hh₀_ae
  have hae_P : (fun ω ↦ h (Z i ω) * dnnSelector x (fun r ↦ Z r ω) i) =ᵐ[P]
      (fun ω ↦ h₀ (Z i ω) * dnnSelector x (fun r ↦ Z r ω) i) := by
    filter_upwards [ae_of_ae_map (hZ_law i).aemeasurable ((hZ_law i).map_eq.symm ▸ hh₀_ae)] with
      ω hω
    rw [hω]
  have hae_PXY : (fun z ↦ h z * dnnSelectorProfile φ s x z.1) =ᵐ[P_XY]
      (fun z ↦ h₀ z * dnnSelectorProfile φ s x z.1) := by
    filter_upwards [hh₀_ae] with z hz; rw [hz]
  rw [integral_congr_ae hae_P, integral_congr_ae hae_PXY]
  have hjoint := hasLaw_pi_Z hZ_indep hZ_law
  have hdist : Measurable (dist x) := (continuous_const.dist continuous_id).measurable
  let F : (Fin s → EuclideanSpace ℝ (Fin k) × ℝ) → ℝ :=
    fun D ↦ h₀ (D i) * ∏ r : {r : Fin s // r ≠ i},
      if dist x (D i).1 < dist x (D r.1).1 then (1 : ℝ) else 0
  have hF_meas : Measurable F := by
    refine (hh₀_meas.comp (measurable_pi_apply i)).mul (Finset.measurable_prod _ fun r _ ↦ ?_)
    exact Measurable.ite
      (measurableSet_lt (hdist.comp (measurable_fst.comp (measurable_pi_apply i)))
        (hdist.comp (measurable_fst.comp (measurable_pi_apply r.1))))
      measurable_const measurable_const
  have hLHS : ∫ ω, h₀ (Z i ω) * dnnSelector x (fun r ↦ Z r ω) i ∂P =
      ∫ D, F D ∂(Measure.pi fun _ ↦ P_XY) := by
    have hrew : (fun ω ↦ h₀ (Z i ω) * dnnSelector x (fun r ↦ Z r ω) i) = F ∘ fun ω r ↦ Z r ω := by
      ext ω; dsimp only [Function.comp_apply, F]; rw [dnnSelector_eq_prod_ite x _ i]
    rw [hrew, hjoint.integral_comp hF_meas.aestronglyMeasurable]
  rw [hLHS]
  let π_rest : Measure ({r : Fin s // r ≠ i} → EuclideanSpace ℝ (Fin k) × ℝ) :=
    Measure.pi fun _ ↦ P_XY
  let eSplit := Equiv.piSplitAt i (fun _ : Fin s ↦ EuclideanSpace ℝ (Fin k) × ℝ)
  have hmp : MeasurePreserving eSplit (Measure.pi fun _ : Fin s ↦ P_XY) (P_XY.prod π_rest) :=
    TauCeti.measurePreserving_piSplitAt (fun _ ↦ P_XY) i
  let G : (EuclideanSpace ℝ (Fin k) × ℝ) ×
      ({r : Fin s // r ≠ i} → EuclideanSpace ℝ (Fin k) × ℝ) → ℝ :=
    fun q ↦ h₀ q.1 * ∏ r : {r : Fin s // r ≠ i},
      if dist x q.1.1 < dist x (q.2 r).1 then (1 : ℝ) else 0
  have hG_meas : Measurable G := by
    refine (hh₀_meas.comp measurable_fst).mul (Finset.measurable_prod _ fun r _ ↦ ?_)
    exact Measurable.ite (measurableSet_lt (hdist.comp (measurable_fst.comp measurable_fst))
      (hdist.comp (measurable_fst.comp ((measurable_pi_apply r).comp measurable_snd))))
      measurable_const measurable_const
  have hG_int : Integrable G (P_XY.prod π_rest) := by
    refine (hh₀_int.abs.comp_fst π_rest).mono hG_meas.aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_abs]
    have hnn : 0 ≤ ∏ r : {r : Fin s // r ≠ i},
        if dist x q.1.1 < dist x (q.2 r).1 then (1 : ℝ) else 0 :=
      Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    have hle : ∏ r : {r : Fin s // r ≠ i},
        (if dist x q.1.1 < dist x (q.2 r).1 then (1 : ℝ) else 0) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ ↦ by split_ifs <;> norm_num)
        (fun _ _ ↦ by split_ifs <;> norm_num)
    exact mul_le_of_le_one_right (abs_nonneg _) ((abs_of_nonneg hnn).symm ▸ hle)
  have hF_G : ∫ D, F D ∂(Measure.pi fun _ ↦ P_XY) = ∫ q, G q ∂(P_XY.prod π_rest) := by
    rw [← hmp.hasLaw.integral_comp hG_meas.aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun D ↦ by simp [F, G, eSplit, Equiv.piSplitAt])
  rw [hF_G, integral_prod _ hG_int]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [G]
  rw [integral_const_mul]
  congr 1
  rw [integral_fintype_prod_eq_pow
    (fun y : EuclideanSpace ℝ (Fin k) × ℝ ↦ if dist x z.1 < dist x y.1 then (1 : ℝ) else 0)]
  have hsingle : (∫ y : EuclideanSpace ℝ (Fin k) × ℝ,
      if dist x z.1 < dist x y.1 then (1 : ℝ) else 0 ∂P_XY) =
      1 - φ.real (Metric.closedBall x (dist x z.1)) := by
    have hm_ind : Measurable (fun u : EuclideanSpace ℝ (Fin k) ↦
        if dist x z.1 < dist x u then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_lt measurable_const hdist) measurable_const measurable_const
    rw [← Function.comp_def (fun u ↦ if dist x z.1 < dist x u then (1 : ℝ) else 0) Prod.fst,
      hM.measurePreserving_fst.hasLaw.integral_comp hm_ind.aestronglyMeasurable]
    have hind : (fun u : EuclideanSpace ℝ (Fin k) ↦
        if dist x z.1 < dist x u then (1 : ℝ) else 0) =
        (Metric.closedBall x (dist x z.1))ᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
      ext u; by_cases hu : dist x z.1 < dist x u
      · have hmem : u ∈ (Metric.closedBall x (dist x z.1))ᶜ := by
          simp [Metric.mem_closedBall, dist_comm, hu]
        simp [hu, hmem]
      · have hmem : u ∉ (Metric.closedBall x (dist x z.1))ᶜ := by
          simp [Metric.mem_closedBall, dist_comm, not_lt.mp hu]
        simp [hu, hmem]
    rw [hind, integral_indicator measurableSet_closedBall.compl, setIntegral_const, smul_eq_mul,
      mul_one, probReal_compl_eq_one_sub measurableSet_closedBall]
  rw [hsingle, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  simp only [dnnSelectorProfile_apply]

theorem integral_mul_dnnSelector_eq_profile (hM : IsNprModel φ f μ σSq P_XY)
    (hZ_indep : iIndepFun Z P) (hZ_law : ∀ i, HasLaw (Z i) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) (i : Fin s)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_int : Integrable g φ) :
    ∫ ω, g (Z i ω).1 * dnnSelector x (fun r ↦ Z r ω) i ∂P =
      ∫ u, g u * dnnSelectorProfile φ s x u ∂φ := by
  have := hM.prob_φ; have := hM.prob_P_XY
  have hg_PXY : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ g z.1) P_XY :=
    hM.measurePreserving_fst.integrable_comp_of_integrable hg_int
  rw [integral_mul_pair_dnnSelector_eq_profile hM hZ_indep hZ_law x i hg_PXY]
  let g₀ := hg_int.aestronglyMeasurable.mk g
  have hg₀_meas : Measurable g₀ := hg_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg₀_ae : g =ᵐ[φ] g₀ := hg_int.aestronglyMeasurable.ae_eq_mk
  have hae_PXY : (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      g z.1 * dnnSelectorProfile φ s x z.1) =ᵐ[P_XY]
      (fun z ↦ g₀ z.1 * dnnSelectorProfile φ s x z.1) := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (hM.fst_eq.symm ▸ hg₀_ae)] with z hz
    rw [hz]
  have hae_φ : (fun u ↦ g u * dnnSelectorProfile φ s x u) =ᵐ[φ]
      (fun u ↦ g₀ u * dnnSelectorProfile φ s x u) := by
    filter_upwards [hg₀_ae] with u hu; rw [hu]
  rw [integral_congr_ae hae_PXY, integral_congr_ae hae_φ]
  exact hM.measurePreserving_fst.hasLaw.integral_comp
    (hg₀_meas.mul (measurable_dnnSelectorProfile φ s x)).aestronglyMeasurable

omit [IsProbabilityMeasure P] in
lemma dnnSelectorProfile_nonneg_le_one (φ : Measure (EuclideanSpace ℝ (Fin k)))
    [IsProbabilityMeasure φ] (s : ℕ) (x u : EuclideanSpace ℝ (Fin k)) :
    0 ≤ dnnSelectorProfile φ s x u ∧ dnnSelectorProfile φ s x u ≤ 1 := by
  have h0 : 0 ≤ φ.real (Metric.closedBall x (dist x u)) := measureReal_nonneg
  have h1 : φ.real (Metric.closedBall x (dist x u)) ≤ 1 := measureReal_le_one
  rw [dnnSelectorProfile_apply]
  exact ⟨pow_nonneg (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩

theorem condExp_dnnSelector_ae_eq_profile (hM : IsNprModel φ f μ σSq P_XY)
    (hZ_indep : iIndepFun Z P) (hZ_law : ∀ i, HasLaw (Z i) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) (i : Fin s)
    (hX_meas : Measurable (fun ω ↦ (Z i ω).1)) :
    P[(fun ω ↦ dnnSelector x (fun r ↦ Z r ω) i) |
      MeasurableSpace.comap (fun ω ↦ (Z i ω).1) inferInstance] =ᵐ[P]
      fun ω ↦ dnnSelectorProfile φ s x (Z i ω).1 := by
  have := hM.prob_φ; have := hM.prob_P_XY
  have hprof_int : Integrable (fun ω ↦ dnnSelectorProfile φ s x (Z i ω).1) P := by
    refine Integrable.of_bound
      ((measurable_dnnSelectorProfile φ s x).comp hX_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    have hbd := dnnSelectorProfile_nonneg_le_one φ s x (Z i ω).1
    rw [Real.norm_of_nonneg hbd.1]; exact hbd.2
  exact condExp_eq_of_pullback hX_meas (hasLaw_fst_Z hM hZ_law i)
    (integrable_dnnSelector x hZ_law i) (measurable_dnnSelectorProfile φ s x) hprof_int
    fun _ hg_int ↦ integral_mul_dnnSelector_eq_profile hM hZ_indep hZ_law x i hg_int

theorem condExp_dnnSelector_ae_eq_profile_pair (hM : IsNprModel φ f μ σSq P_XY)
    (hZ_indep : iIndepFun Z P) (hZ_law : ∀ i, HasLaw (Z i) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) (i : Fin s) (hZ_meas : Measurable (Z i)) :
    P[(fun ω ↦ dnnSelector x (fun r ↦ Z r ω) i) |
      MeasurableSpace.comap (Z i) inferInstance] =ᵐ[P]
      fun ω ↦ dnnSelectorProfile φ s x (Z i ω).1 := by
  have := hM.prob_φ; have := hM.prob_P_XY
  have hK_meas : Measurable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      dnnSelectorProfile φ s x z.1) :=
    (measurable_dnnSelectorProfile φ s x).comp measurable_fst
  have hprof_int : Integrable (fun ω ↦ dnnSelectorProfile φ s x (Z i ω).1) P := by
    refine Integrable.of_bound (hK_meas.comp hZ_meas).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    have hbd := dnnSelectorProfile_nonneg_le_one φ s x (Z i ω).1
    rw [Real.norm_of_nonneg hbd.1]; exact hbd.2
  exact condExp_eq_of_pullback hZ_meas (hZ_law i) (integrable_dnnSelector x hZ_law i)
    hK_meas hprof_int fun _ hh_int ↦
    integral_mul_pair_dnnSelector_eq_profile hM hZ_indep hZ_law x i hh_int

end Dem12

/-! ### 3. Demirkaya Lemma 13 (`lem:dem13`) -/

section Dem13

variable {k : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
  {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}

lemma tendsto_natCast_pow_mul_pow_atTop_zero (d : ℕ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) : Tendsto (fun s : ℕ ↦ (s : ℝ) ^ d * r ^ (s - 1)) atTop (𝓝 0) := by
  by_cases hr : r = 0
  · subst hr
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨2, fun s hs ↦ ?_⟩)
    simp [zero_pow (by omega : s - 1 ≠ 0)]
  · have hpow := tendsto_pow_const_mul_const_pow_of_abs_lt_one d (r := r)
      (by rwa [abs_of_nonneg hr0])
    have hmul := hpow.const_mul r⁻¹
    simp only [mul_zero] at hmul
    refine hmul.congr' (eventually_atTop.mpr ⟨1, fun s hs ↦ ?_⟩)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    simp only [Nat.succ_sub_one, pow_succ]
    field_simp [hr]

theorem integral_nat_mul_dnnSelectorProfile_eq_one (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) {s : ℕ} (hs : 1 ≤ s) :
    ∫ u, (s : ℝ) * dnnSelectorProfile φ s x u ∂φ = 1 := by
  have := hM.prob_φ
  have hlaw : HasLaw (fun u ↦ φ.real (Metric.closedBall x (dist x u))) unitUniformMeasure φ :=
    ⟨(measurable_measureReal_closedBall_dist φ x).aemeasurable,
      hM.map_measureReal_closedBall_dist x⟩
  have hg_meas : Measurable (fun t : ℝ ↦ (s : ℝ) * (1 - t) ^ (s - 1)) :=
    measurable_const.mul ((continuous_const.sub continuous_id).pow (s - 1)).measurable
  have hcomp : ∫ u, (s : ℝ) * dnnSelectorProfile φ s x u ∂φ =
      ∫ t, (s : ℝ) * (1 - t) ^ (s - 1) ∂unitUniformMeasure := by
    rw [← hlaw.integral_comp hg_meas.aestronglyMeasurable]
    simp_rw [Function.comp_def, dnnSelectorProfile_apply]
  rw [hcomp, integral_unitUniformMeasure, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun t ↦ t ^ (s - 1)) (1 : ℝ)]
  simp only [sub_zero, sub_self, integral_pow, zero_pow (Nat.succ_ne_zero _), one_pow]
  have hs_sub : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hs
  rw [hs_sub]
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hs0]

lemma integrable_mul_dnnSelectorProfile (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) (s : ℕ) {g : EuclideanSpace ℝ (Fin k) → ℝ}
    (hg_int : Integrable g φ) :
    Integrable (fun u ↦ g u * ((s : ℝ) * dnnSelectorProfile φ s x u)) φ := by
  have := hM.prob_φ
  have hsm : AEStronglyMeasurable (fun u ↦ (s : ℝ) * dnnSelectorProfile φ s x u) φ :=
    (measurable_const.mul (measurable_dnnSelectorProfile φ s x)).aestronglyMeasurable
  refine (hg_int.bdd_mul (c := (s : ℝ)) hsm (Eventually.of_forall fun u ↦ ?_)).congr
    (Eventually.of_forall fun u ↦ mul_comm _ _)
  have h0 : 0 ≤ φ.real (Metric.closedBall x (dist x u)) := measureReal_nonneg
  have h1 : φ.real (Metric.closedBall x (dist x u)) ≤ 1 := measureReal_le_one
  have hp0 : 0 ≤ (1 - φ.real (Metric.closedBall x (dist x u))) ^ (s - 1) :=
    pow_nonneg (by linarith) _
  have hp1 : (1 - φ.real (Metric.closedBall x (dist x u))) ^ (s - 1) ≤ 1 :=
    pow_le_one₀ (by linarith) (by linarith)
  rw [dnnSelectorProfile_apply, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg s) hp0)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg s) hp1

private lemma abs_integral_mul_dnnSelectorProfile_sub_le
    (hM : IsNprModel φ f μ σSq P_XY) {x : EuclideanSpace ℝ (Fin k)} {δ ε : ℝ}
    (hε_nonneg : 0 ≤ ε)
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh_int : Integrable h φ)
    (hδ : ∀ ⦃u⦄, u ∈ Measure.support φ → dist u x < δ → |h u - h x| ≤ ε)
    {n : ℕ} (hn : 1 ≤ n) :
    |∫ u, h u * ((n : ℝ) * dnnSelectorProfile φ n x u) ∂φ - h x| ≤
      ε + (n : ℝ) * (1 - φ.real (Metric.ball x δ)) ^ (n - 1) * ∫ u, |h u - h x| ∂φ := by
  have := hM.prob_φ
  let p₀ : ℝ := φ.real (Metric.ball x δ)
  have hr_nonneg : 0 ≤ 1 - p₀ := sub_nonneg.mpr measureReal_le_one
  have hint1 := integrable_mul_dnnSelectorProfile hM x n hh_int
  have hint2 := integrable_mul_dnnSelectorProfile hM x n (integrable_const (h x))
  have hint_diff : Integrable (fun u ↦ (h u - h x) * ((n : ℝ) * dnnSelectorProfile φ n x u)) φ :=
    (hint1.sub hint2).congr (Eventually.of_forall fun u ↦ by rw [Pi.sub_apply]; ring)
  have hgx_eq : h x = ∫ u, h x * ((n : ℝ) * dnnSelectorProfile φ n x u) ∂φ := by
    rw [integral_const_mul, integral_nat_mul_dnnSelectorProfile_eq_one hM x hn, mul_one]
  have hsub_eq : ∫ u, h u * ((n : ℝ) * dnnSelectorProfile φ n x u) ∂φ - h x =
      ∫ u, (h u - h x) * ((n : ℝ) * dnnSelectorProfile φ n x u) ∂φ := by
    conv_lhs => rw [hgx_eq]
    rw [← integral_sub hint1 hint2]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ by ring)
  let w : EuclideanSpace ℝ (Fin k) → ℝ := fun u ↦ (n : ℝ) * dnnSelectorProfile φ n x u
  have hw_nonneg : ∀ u, 0 ≤ w u := fun u ↦
    mul_nonneg (Nat.cast_nonneg n) (dnnSelectorProfile_nonneg_le_one φ n x u).1
  have hpoint : ∀ᵐ u ∂φ, |(h u - h x) * w u| ≤
      ε * w u + (n : ℝ) * (1 - p₀) ^ (n - 1) * |h u - h x| := by
    filter_upwards [Measure.support_mem_ae (μ := φ)] with u hu_supp
    rw [abs_mul, abs_of_nonneg (hw_nonneg u)]
    by_cases hu : dist u x < δ
    · have h1 := mul_le_mul_of_nonneg_right (hδ hu_supp hu) (hw_nonneg u)
      have h2 : 0 ≤ (n : ℝ) * (1 - p₀) ^ (n - 1) * |h u - h x| :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr_nonneg _)) (abs_nonneg _)
      linarith
    · rw [not_lt] at hu
      have hsub : Metric.ball x δ ⊆ Metric.closedBall x (dist x u) := fun y hy ↦ by
        rw [Metric.mem_closedBall]
        exact (Metric.mem_ball.mp hy).le.trans (by rwa [dist_comm])
      have hp_le : p₀ ≤ φ.real (Metric.closedBall x (dist x u)) := measureReal_mono hsub
      have h0_le : 0 ≤ 1 - φ.real (Metric.closedBall x (dist x u)) :=
        sub_nonneg.mpr measureReal_le_one
      have hpow : dnnSelectorProfile φ n x u ≤ (1 - p₀) ^ (n - 1) := by
        rw [dnnSelectorProfile_apply]; exact pow_le_pow_left₀ h0_le (by linarith) (n - 1)
      have hw_le : w u ≤ (n : ℝ) * (1 - p₀) ^ (n - 1) :=
        mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg n)
      have h1 : |h u - h x| * w u ≤ (n : ℝ) * (1 - p₀) ^ (n - 1) * |h u - h x| := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hw_le (abs_nonneg _)
      have h2 : 0 ≤ ε * w u := mul_nonneg hε_nonneg (hw_nonneg u)
      linarith
  have hw_int : Integrable (fun u ↦ ε * w u) φ :=
    (integrable_mul_dnnSelectorProfile hM x n (integrable_const ε)).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have htail_int : Integrable (fun u ↦ (n : ℝ) * (1 - p₀) ^ (n - 1) * |h u - h x|) φ :=
    (hh_int.sub (integrable_const _)).abs.const_mul _
  rw [hsub_eq]
  calc |∫ u, (h u - h x) * w u ∂φ|
      ≤ ∫ u, |(h u - h x) * w u| ∂φ := abs_integral_le_integral_abs
    _ ≤ ∫ u, (ε * w u + (n : ℝ) * (1 - p₀) ^ (n - 1) * |h u - h x|) ∂φ :=
        integral_mono_ae hint_diff.abs (hw_int.add htail_int) hpoint
    _ = ε * ∫ u, w u ∂φ + (n : ℝ) * (1 - p₀) ^ (n - 1) * ∫ u, |h u - h x| ∂φ := by
        rw [integral_add hw_int htail_int, integral_const_mul ε w,
          integral_const_mul ((n : ℝ) * (1 - p₀) ^ (n - 1)) (fun u ↦ |h u - h x|)]
    _ = ε + (n : ℝ) * (1 - p₀) ^ (n - 1) * ∫ u, |h u - h x| ∂φ := by
        dsimp only [w]; rw [integral_nat_mul_dnnSelectorProfile_eq_one hM x hn, mul_one]

theorem tendsto_integral_mul_nat_mul_dnnSelectorProfile (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_int : Integrable g φ)
    (hg_cont : ContinuousWithinAt g (Measure.support φ) x) :
    Tendsto (fun s : ℕ ↦ ∫ u, g u * ((s : ℝ) * dnnSelectorProfile φ s x u) ∂φ)
      atTop (𝓝 (g x)) := by
  have := hM.prob_φ
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hg_cont (ε / 2) (half_pos hε)
  let p₀ : ℝ := φ.real (Metric.ball x δ)
  have hp₀_pos : 0 < p₀ := by
    dsimp only [p₀]; rw [measureReal_def]
    exact ENNReal.toReal_pos ((Measure.mem_support_iff_forall x).mp hx (Metric.ball x δ)
      (Metric.ball_mem_nhds x hδ_pos)).ne' (measure_ne_top φ _)
  have hr_nonneg : 0 ≤ 1 - p₀ := sub_nonneg.mpr measureReal_le_one
  have hr_lt : 1 - p₀ < 1 := sub_lt_self 1 hp₀_pos
  let M : ℝ := ∫ u, |g u - g x| ∂φ
  have hM_nonneg : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  have hlim : Tendsto (fun s : ℕ ↦ (s : ℝ) * (1 - p₀) ^ (s - 1) * M) atTop (𝓝 0) := by
    simpa [pow_one] using (tendsto_natCast_pow_mul_pow_atTop_zero 1 hr_nonneg hr_lt).mul_const M
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  refine ⟨max 1 S₀, fun s hs ↦ ?_⟩
  have hS_bound : (s : ℝ) * (1 - p₀) ^ (s - 1) * M < ε / 2 := by
    have h0 := hS₀ s (le_trans (le_max_right _ _) hs)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg s)
      (pow_nonneg hr_nonneg _)) hM_nonneg)] at h0
    exact h0
  rw [Real.dist_eq]
  have hbd := abs_integral_mul_dnnSelectorProfile_sub_le hM (half_pos hε).le hg_int
    (fun u hu_supp hu_ball ↦ by simpa [Real.dist_eq] using (hδ hu_supp hu_ball).le)
    (le_trans (le_max_left _ _) hs)
  linarith

theorem tendsto_integral_mul_dnnSelector_of_tendsto (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    {s : ℕ → ℕ} (hs_top : Tendsto s atTop atTop)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : ∀ n, Fin (s n) → Ω n → EuclideanSpace ℝ (Fin k) × ℝ}
    (hZ_indep : ∀ n, iIndepFun (Z n) (P n))
    (hZ_law : ∀ n r, HasLaw (Z n r) P_XY (P n))
    (i : ∀ n, Fin (s n))
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_int : Integrable g φ)
    (hg_cont : ContinuousWithinAt g (Measure.support φ) x) :
    Tendsto (fun n ↦ ∫ ω, g (Z n (i n) ω).1 *
        ((s n : ℝ) * dnnSelector x (fun r ↦ Z n r ω) (i n)) ∂(P n))
      atTop (𝓝 (g x)) := by
  refine ((tendsto_integral_mul_nat_mul_dnnSelectorProfile hM hx hg_int hg_cont).comp
    hs_top).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  let g' : EuclideanSpace ℝ (Fin k) → ℝ := fun u ↦ (s n : ℝ) * g u
  have heq1 : ∫ ω, g (Z n (i n) ω).1 *
      ((s n : ℝ) * dnnSelector x (fun r ↦ Z n r ω) (i n)) ∂(P n) =
      ∫ ω, g' (Z n (i n) ω).1 * dnnSelector x (fun r ↦ Z n r ω) (i n) ∂(P n) :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only [g']; ring)
  have heq2 : ∫ u, g u * ((s n : ℝ) * dnnSelectorProfile φ (s n) x u) ∂φ =
      ∫ u, g' u * dnnSelectorProfile φ (s n) x u ∂φ :=
    integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp only [g']; ring)
  rw [heq1, heq2]
  exact (integral_mul_dnnSelector_eq_profile hM (hZ_indep n) (hZ_law n) x (i n)
    (hg_int.const_mul _)).symm

theorem tendsto_integral_mul_condExp_dnnSelector_of_tendsto (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    {s : ℕ → ℕ} (hs_top : Tendsto s atTop atTop)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Z : ∀ n, Fin (s n) → Ω n → EuclideanSpace ℝ (Fin k) × ℝ}
    (hZ_indep : ∀ n, iIndepFun (Z n) (P n))
    (hZ_law : ∀ n r, HasLaw (Z n r) P_XY (P n))
    (i : ∀ n, Fin (s n))
    (hX_meas : ∀ n, Measurable (fun ω ↦ (Z n (i n) ω).1))
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_int : Integrable g φ)
    (hg_cont : ContinuousWithinAt g (Measure.support φ) x) :
    Tendsto (fun n ↦ ∫ ω, g (Z n (i n) ω).1 *
        ((s n : ℝ) * (P n)[fun ω' ↦ dnnSelector x (fun r ↦ Z n r ω') (i n) |
          MeasurableSpace.comap (fun ω' ↦ (Z n (i n) ω').1) inferInstance] ω) ∂(P n))
      atTop (𝓝 (g x)) := by
  refine ((tendsto_integral_mul_nat_mul_dnnSelectorProfile hM hx hg_int hg_cont).comp
    hs_top).congr fun n ↦ ?_
  dsimp only [Function.comp_apply]
  have hce := condExp_dnnSelector_ae_eq_profile hM (hZ_indep n) (hZ_law n) x (i n) (hX_meas n)
  have hXi := hasLaw_fst_Z hM (hZ_law n) (i n)
  have hgs_int := integrable_mul_dnnSelectorProfile hM x (s n) hg_int
  have heq_ce : ∫ ω, g (Z n (i n) ω).1 *
      ((s n : ℝ) * (P n)[fun ω' ↦ dnnSelector x (fun r ↦ Z n r ω') (i n) |
        MeasurableSpace.comap (fun ω' ↦ (Z n (i n) ω').1) inferInstance] ω) ∂(P n) =
      ∫ ω, g (Z n (i n) ω).1 *
        ((s n : ℝ) * dnnSelectorProfile φ (s n) x (Z n (i n) ω).1) ∂(P n) := by
    refine integral_congr_ae ?_
    filter_upwards [hce] with ω hω
    rw [hω]
  rw [heq_ce]
  exact (hXi.integral_comp hgs_int.aestronglyMeasurable).symm

end Dem13

end Papers.arxiv_2509_12356

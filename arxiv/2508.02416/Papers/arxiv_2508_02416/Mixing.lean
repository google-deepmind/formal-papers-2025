module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Guyon, Thibault Jeannin, Benjamin
   Jourdain, "On the surjectivity of the conditional expectation given a real random variable",
   arXiv:2508.02416 (v2), https://arxiv.org/abs/2508.02416v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02416.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import PaperLib.Probability.Control.MeanFieldControl.RichSampling
import TauCeti.Probability.Quantile
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.Probability.Kernel.RadonNikodym

/-!
# Mixing Sequences, Conditional Mass Reduction, and Integral-Reduction Counterexample

Construction of mixing sequences for diffuse probability measures on `ℝ`, strict integral
reduction for integrable non-negative measurable kernels (together with a counterexample showing
that `ν`-a.e. integrability is essential), and the strictly-monotone-CDF and
absolutely-continuous conditional mass reduction propositions.

## Main declarations

* `Papers.arxiv_2508_02416.exists_subset_condY_lt_one_of_strictMonoOn_cdf`: conditional mass
  reduction when `cdf (condY π y)` is strictly increasing on some non-degenerate interval for
  `π.snd`-a.e. `y ∈ B`.
* `Papers.arxiv_2508_02416.exists_mixing_sequence`: existence of a pairwise-independent mixing
  sequence of Borel sets of constant mass `a ∈ (0, 1)` for any diffuse probability measure on `ℝ`.
* `Papers.arxiv_2508_02416.exists_subset_integral_lt`: strict integral reduction on a subset of
  positive measure for a jointly measurable non-negative kernel that is `ν`-a.e. integrable with
  positive integral.
* `Papers.arxiv_2508_02416.lemma_final_counterexample`: counterexample showing that strict
  integral reduction fails without `ν`-a.e. integrability (`f_y(x) = 1_{x ≠ y} |x - y|⁻¹` on
  `[0, 1]` with Lebesgue measure).
* `Papers.arxiv_2508_02416.exists_subset_condY_lt_one_of_ac`: conditional mass reduction when
  `condY π y` shares an absolutely continuous probability measure with a fixed diffuse measure `η`
  for `π.snd`-a.e. `y ∈ B`.

## Source correspondence

Corresponds to Propositions `\label{croisssur}` and `\label{singlar}`, Lemmas
`\label{independetsequence_0}` and `\label{final}`, and Section `\ref{sec:singlar}` of
`arXiv:2508.02416v2`.

## Formalization Notes

Lemma `\label{final}` in `arXiv:2508.02416v2` omits the hypothesis that `f_y` is `η`-integrable
for `ν`-a.e. `y`; `lemma_final_counterexample` exhibits a counterexample without integrability,
and `exists_subset_integral_lt` formalizes the repaired statement.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace Papers.arxiv_2508_02416

section StrictMonoCDFReduction

variable {𝒴 : Type*} [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]

/-- If `cdf (condY π y)` is strictly increasing on a non-degenerate compact interval for
`π.snd`-a.e. `y ∈ B`, then there exists a measurable subset `A ⊆ Atilde` of positive
`π.fst`-measure such that `condY π y A < 1` `π.snd`-a.e. on `B`. Strictly generalizes
Proposition `\label{croisssur}` by dropping the unused measurability and subset hypotheses
on `B`. -/
theorem exists_subset_condY_lt_one_of_strictMonoOn_cdf
    (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    {Atilde : Set ℝ} (hAtilde_sub : Atilde ⊆ nonAtomicZeroDiracSet π)
    (hAtilde_meas : MeasurableSet Atilde) (hAtilde_pos : 0 < π.fst Atilde)
    {B : Set 𝒴}
    (hB_mono : ∀ᵐ y ∂π.snd, y ∈ B →
      ∃ a b : ℝ, a < b ∧ StrictMonoOn (ProbabilityTheory.cdf (condY π y)) (Icc a b)) :
    ∃ A ⊆ Atilde, MeasurableSet A ∧ 0 < π.fst A ∧ ∀ᵐ y ∂π.snd, y ∈ B → condY π y A < 1 := by
  set μA : Measure ℝ := (π.fst Atilde)⁻¹ • π.fst.restrict Atilde
  have hAtilde_ne_top : π.fst Atilde ≠ ⊤ := measure_ne_top _ _
  have hμA_prob : IsProbabilityMeasure μA := by
    refine ⟨?_⟩
    simp only [μA, smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hAtilde_pos.ne' hAtilde_ne_top
  have hμA_noAtoms : NullSingletonClass μA := by
    refine ⟨fun x ↦ ?_⟩
    simp only [μA, smul_apply, smul_eq_mul,
      Measure.restrict_apply (measurableSet_singleton x)]
    by_cases hx : x ∈ Atilde
    · have h0 : π.fst {x} = 0 := ((mem_nonAtomicZeroDiracSet_iff π).mp (hAtilde_sub hx)).1
      have : π.fst ({x} ∩ Atilde) = 0 :=
        le_antisymm ((measure_mono inter_subset_left).trans h0.le) zero_le
      rw [this, mul_zero]
    · have hemp : ({x} : Set ℝ) ∩ Atilde = ∅ := by
        ext z; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
        rintro rfl; exact hx
      rw [hemp, measure_empty, mul_zero]
  obtain ⟨q, hq_surj⟩ := exists_surjective_nat ℚ
  have hε_ex : ∀ n : ℕ, ∃ ε : ℝ, 0 < ε ∧
      μA (Ioo ((q n : ℝ) - ε) ((q n : ℝ) + ε)) ≤ ((2 : ℝ≥0∞)⁻¹) ^ (n + 2) := by
    intro n
    have ht : Tendsto (fun δ : ℝ ↦ μA (Icc ((q n : ℝ) - δ) ((q n : ℝ) + δ))) (𝓝 0) (𝓝 0) :=
      tendsto_measure_Icc (μ := μA) (q n : ℝ)
    have hpos_rhs : (0 : ℝ≥0∞) < ((2 : ℝ≥0∞)⁻¹) ^ (n + 2) :=
      ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _
    have hev : ∀ᶠ δ : ℝ in 𝓝 0,
        μA (Icc ((q n : ℝ) - δ) ((q n : ℝ) + δ)) < ((2 : ℝ≥0∞)⁻¹) ^ (n + 2) :=
      ht.eventually (gt_mem_nhds hpos_rhs)
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ / 2, half_pos hδ_pos, ?_⟩
    have hmem : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ_pos)]; linarith
    exact (measure_mono Ioo_subset_Icc_self).trans (hδ_ball hmem).le
  choose ε hε_pos hε_le using hε_ex
  set U : Set ℝ := ⋃ n : ℕ, Ioo ((q n : ℝ) - ε n) ((q n : ℝ) + ε n)
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo
  set A : Set ℝ := Atilde \ U
  have hA_sub : A ⊆ Atilde := sdiff_subset
  have hA_meas : MeasurableSet A := hAtilde_meas.diff hU_meas
  have hU_le : μA U ≤ (2 : ℝ≥0∞)⁻¹ := by
    calc μA U ≤ ∑' n : ℕ, μA (Ioo ((q n : ℝ) - ε n) ((q n : ℝ) + ε n)) := measure_iUnion_le _
      _ ≤ ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ (n + 2) := tsum_le_tsum hε_le
      _ = ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ 2 * ((2 : ℝ≥0∞)⁻¹) ^ n := by
          congr 1; ext n; rw [pow_add, mul_comm]
      _ = ((2 : ℝ≥0∞)⁻¹) ^ 2 * ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n := ENNReal.tsum_mul_left
      _ = ((2 : ℝ≥0∞)⁻¹) ^ 2 * (1 - (2 : ℝ≥0∞)⁻¹)⁻¹ := by rw [ENNReal.tsum_geometric]
      _ = (2 : ℝ≥0∞)⁻¹ := by
          have hsub : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2,
              ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
              ← ENNReal.ofReal_sub _ (by positivity)]
            norm_num
          rw [hsub, sq, mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
  have hA_pos : 0 < π.fst A := by
    have hμA_U_lt : μA U < 1 := lt_of_le_of_lt hU_le (by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num))
    have hμA_Uc : 0 < μA Uᶜ := by
      rw [prob_compl_eq_one_sub hU_meas]
      exact tsub_pos_of_lt hμA_U_lt
    have hμA_A : μA A = μA Uᶜ := by
      simp only [μA, smul_apply, smul_eq_mul,
        Measure.restrict_apply hA_meas, Measure.restrict_apply hU_meas.compl]
      congr 2
      ext x; simp [A, and_comm]
    rw [← hμA_A] at hμA_Uc
    simp only [μA, smul_apply, smul_eq_mul, Measure.restrict_apply hA_meas,
      inter_eq_left.mpr hA_sub] at hμA_Uc
    exact pos_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hμA_Uc
  refine ⟨A, hA_sub, hA_meas, hA_pos, ?_⟩
  filter_upwards [hB_mono] with y hy hyB
  obtain ⟨a, b, hab, hmono⟩ := hy hyB
  obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
  obtain ⟨n, hqn⟩ := hq_surj r
  set c : ℝ := (q n : ℝ)
  set d : ℝ := min (c + ε n / 2) b
  have hc_eq : c = (r : ℝ) := by simp [c, hqn]
  have hcd : c < d := lt_min (by linarith [hε_pos n]) (hc_eq ▸ hrb)
  have hc_mem : c ∈ Icc a b := ⟨(hc_eq ▸ har).le, (hc_eq ▸ hrb).le⟩
  have hd_mem : d ∈ Icc a b := ⟨(hc_eq ▸ har).le.trans hcd.le, min_le_right _ _⟩
  have hcdf_lt : ProbabilityTheory.cdf (condY π y) c < ProbabilityTheory.cdf (condY π y) d :=
    hmono hc_mem hd_mem hcd
  have hIic_lt : condY π y (Iic c) < condY π y (Iic d) := by
    rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real, Measure.real, Measure.real]
      at hcdf_lt
    exact (ENNReal.toReal_lt_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hcdf_lt
  have hIoc_pos : 0 < condY π y (Ioc c d) := by
    have hdiff : Iic d \ Iic c = Ioc c d := by ext z; simp
    rw [← hdiff, measure_sdiff (Iic_subset_Iic.mpr hcd.le) measurableSet_Iic.nullMeasurableSet
      (measure_ne_top _ _)]
    exact tsub_pos_of_lt hIic_lt
  have hIoc_sub : Ioc c d ⊆ U := by
    intro z ⟨hcz, hzd⟩
    refine mem_iUnion.mpr ⟨n, ?_, ?_⟩
    · linarith [hε_pos n]
    · have hzd' : z ≤ c + ε n / 2 := hzd.trans (min_le_left _ _)
      linarith [hε_pos n]
  have hU_pos : 0 < condY π y U := lt_of_lt_of_le hIoc_pos (measure_mono hIoc_sub)
  have hUc_lt : condY π y Uᶜ < 1 := by
    rw [prob_compl_eq_one_sub hU_meas]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hU_pos.ne'
  exact lt_of_le_of_lt (measure_mono (fun x hx ↦ hx.2)) hUc_lt

end StrictMonoCDFReduction

section MixingSequence

private lemma integral_indicator_one_real {η : Measure ℝ}
    {S : Set ℝ} (hS : MeasurableSet S) :
    ∫ x, S.indicator (1 : ℝ → ℝ) x ∂η = (η S).toReal := by
  rw [integral_indicator_one hS, Measure.real]

private lemma integrable_mul_of_bdd_ind {η : Measure ℝ} [IsProbabilityMeasure η]
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T) (c d : ℝ) :
    Integrable (fun x ↦ (S.indicator (1 : ℝ → ℝ) x - c) * (T.indicator (1 : ℝ → ℝ) x - d)) η := by
  have h1 : Measurable (fun x ↦ S.indicator (1 : ℝ → ℝ) x - c) :=
    (measurable_const.indicator hS).sub measurable_const
  have h2 : Measurable (fun x ↦ T.indicator (1 : ℝ → ℝ) x - d) :=
    (measurable_const.indicator hT).sub measurable_const
  refine Integrable.of_bound (h1.mul h2).aestronglyMeasurable ((1 + |c|) * (1 + |d|)) ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  have hb : ∀ (E : Set ℝ) (r : ℝ), |E.indicator (1 : ℝ → ℝ) x - r| ≤ 1 + |r| := by
    intro E r
    by_cases hx : x ∈ E
    · rw [indicator_of_mem hx, Pi.one_apply]
      calc |1 - r| ≤ |1| + |r| := abs_sub 1 r
        _ = 1 + |r| := by norm_num
    · rw [indicator_of_notMem hx, zero_sub, abs_neg]
      linarith
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hb S c) (hb T d) (abs_nonneg _) (by positivity)

private lemma integral_centered_ind_mul {η : Measure ℝ} [IsProbabilityMeasure η]
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T) (c d : ℝ) :
    ∫ x, (S.indicator (1 : ℝ → ℝ) x - c) * (T.indicator (1 : ℝ → ℝ) x - d) ∂η =
      (η (S ∩ T)).toReal - d * (η S).toReal - c * (η T).toReal + c * d := by
  have hmul : ∀ x, S.indicator (1 : ℝ → ℝ) x * T.indicator (1 : ℝ → ℝ) x =
      (S ∩ T).indicator (1 : ℝ → ℝ) x := by
    intro x
    by_cases h1 : x ∈ S <;> by_cases h2 : x ∈ T <;> simp [h1, h2]
  have hrew : (fun x ↦ (S.indicator (1 : ℝ → ℝ) x - c) * (T.indicator (1 : ℝ → ℝ) x - d)) =
      fun x ↦ ((S ∩ T).indicator (1 : ℝ → ℝ) x - d * S.indicator (1 : ℝ → ℝ) x) -
        c * T.indicator (1 : ℝ → ℝ) x + c * d := by
    ext x
    have := hmul x
    linarith
  rw [hrew]
  have iST : Integrable ((S ∩ T).indicator (1 : ℝ → ℝ)) η :=
    (integrable_const (1 : ℝ)).indicator (hS.inter hT)
  have iS : Integrable (fun x ↦ d * S.indicator (1 : ℝ → ℝ) x) η :=
    ((integrable_const (1 : ℝ)).indicator hS).const_mul d
  have iT : Integrable (fun x ↦ c * T.indicator (1 : ℝ → ℝ) x) η :=
    ((integrable_const (1 : ℝ)).indicator hT).const_mul c
  have i12 : Integrable (fun x ↦
      (S ∩ T).indicator (1 : ℝ → ℝ) x - d * S.indicator (1 : ℝ → ℝ) x) η := iST.sub iS
  have i123 : Integrable (fun x ↦
      ((S ∩ T).indicator (1 : ℝ → ℝ) x - d * S.indicator (1 : ℝ → ℝ) x) -
        c * T.indicator (1 : ℝ → ℝ) x) η := i12.sub iT
  rw [integral_add i123 (integrable_const _), integral_sub i12 iT, integral_sub iST iS,
    integral_const_mul, integral_const_mul,
    integral_indicator_one_real (hS.inter hT), integral_indicator_one_real hS,
    integral_indicator_one_real hT, integral_const]
  simp [Measure.real]

private lemma integrable_sum_range {η : Measure ℝ} (f : ℕ → ℝ → ℝ) (N : ℕ)
    (hf : ∀ m < N, Integrable (f m) η) :
    Integrable (fun x ↦ ∑ m ∈ Finset.range N, f m x) η := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hfun : (fun x ↦ ∑ m ∈ Finset.range (k + 1), f m x) =
        fun x ↦ (∑ m ∈ Finset.range k, f m x) + f k x := by
      ext x; rw [Finset.sum_range_succ]
    rw [hfun]
    exact (ih fun m hm ↦ hf m (Nat.lt_succ_of_lt hm)).add (hf k (Nat.lt_succ_self k))

private lemma integral_sum_range {η : Measure ℝ} (f : ℕ → ℝ → ℝ) (N : ℕ)
    (hf : ∀ m < N, Integrable (f m) η) :
    ∫ x, (∑ m ∈ Finset.range N, f m x) ∂η = ∑ m ∈ Finset.range N, ∫ x, f m x ∂η := by
  induction N with
  | zero => simp
  | succ k ih =>
    have hfun : (fun x ↦ ∑ m ∈ Finset.range (k + 1), f m x) =
        fun x ↦ (∑ m ∈ Finset.range k, f m x) + f k x := by
      ext x; rw [Finset.sum_range_succ]
    rw [hfun, integral_add (integrable_sum_range f k fun m hm ↦ hf m (Nat.lt_succ_of_lt hm))
      (hf k (Nat.lt_succ_self k)), ih fun m hm ↦ hf m (Nat.lt_succ_of_lt hm), Finset.sum_range_succ]

/-- For any diffuse probability measure `η` on `ℝ` and any `a ∈ (0, 1)`, there exists a
pairwise-independent mixing sequence of Borel sets `(A_m)` of constant mass `a`. -/
theorem exists_mixing_sequence (η : Measure ℝ) [IsProbabilityMeasure η] [NullSingletonClass η]
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ A : ℕ → Set ℝ, (∀ m, MeasurableSet (A m)) ∧
      (∀ m, η (A m) = ENNReal.ofReal a) ∧
      (∀ m m', m ≠ m' → η (A m ∩ A m') = ENNReal.ofReal (a ^ 2)) ∧
      ∀ Ahat : Set ℝ, MeasurableSet Ahat →
        Tendsto (fun m ↦ η (Ahat ∩ A m)) atTop (𝓝 (ENNReal.ofReal a * η Ahat)) := by
  set lam0 : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  obtain ⟨U, hU_meas, hU_law, hU_indep⟩ :=
    PaperLib.ProbabilityTheory.exists_iIndepFun_uniform_Icc
  have hcdf_meas : Measurable (ProbabilityTheory.cdf η) :=
    (ProbabilityTheory.monotone_cdf η).measurable
  have hcdf_map : η.map (ProbabilityTheory.cdf η) = lam0 :=
    MeasureTheory.Measure.cdf_map_eq_volume_restrict η
  have hlam0_Iic : lam0 (Iic a) = ENNReal.ofReal a := by
    rw [Measure.restrict_apply measurableSet_Iic]
    have hinter : Iic a ∩ Icc (0 : ℝ) 1 = Icc 0 a := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans ha1.le⟩⟩
    rw [hinter, Real.volume_Icc, sub_zero]
  set A : ℕ → Set ℝ := fun m ↦ ProbabilityTheory.cdf η ⁻¹' (U m ⁻¹' Iic a)
  have hA_meas : ∀ m, MeasurableSet (A m) := fun m ↦
    hcdf_meas (hU_meas m measurableSet_Iic)
  have hA_mass : ∀ m, η (A m) = ENNReal.ofReal a := by
    intro m
    have h1 : η (A m) = lam0 (U m ⁻¹' Iic a) := by
      rw [← hcdf_map, Measure.map_apply hcdf_meas (hU_meas m measurableSet_Iic)]
    rw [h1, ← Measure.map_apply (hU_meas m) measurableSet_Iic, show lam0.map (U m) = lam0 from
      hU_law m, hlam0_Iic]
  have hA_pair : ∀ m m', m ≠ m' → η (A m ∩ A m') = ENNReal.ofReal (a ^ 2) := by
    intro m m' hne
    have hpre : A m ∩ A m' = ProbabilityTheory.cdf η ⁻¹' (U m ⁻¹' Iic a ∩ U m' ⁻¹' Iic a) := rfl
    have h1 : η (A m ∩ A m') = lam0 (U m ⁻¹' Iic a ∩ U m' ⁻¹' Iic a) := by
      rw [hpre, ← hcdf_map,
        Measure.map_apply hcdf_meas ((hU_meas m measurableSet_Iic).inter
          (hU_meas m' measurableSet_Iic))]
    have hind : IndepFun (U m) (U m') lam0 := hU_indep.indepFun hne
    have h2 : lam0 (U m ⁻¹' Iic a ∩ U m' ⁻¹' Iic a) =
        lam0 (U m ⁻¹' Iic a) * lam0 (U m' ⁻¹' Iic a) :=
      indepFun_iff_measure_inter_preimage_eq_mul.mp hind (Iic a) (Iic a)
        measurableSet_Iic measurableSet_Iic
    have hUm : ∀ k, lam0 (U k ⁻¹' Iic a) = ENNReal.ofReal a := fun k ↦ by
      rw [← Measure.map_apply (hU_meas k) measurableSet_Iic, hU_law k, hlam0_Iic]
    rw [h1, h2, hUm m, hUm m', sq, ← ENNReal.ofReal_mul ha0.le]
  refine ⟨A, hA_meas, hA_mass, hA_pair, ?_⟩
  intro Ahat hAhat
  set p : ℝ := (η Ahat).toReal
  set v : ℝ := a * (1 - a)
  have hv_pos : 0 < v := mul_pos ha0 (sub_pos.mpr ha1)
  set c : ℕ → ℝ := fun m ↦ (η (Ahat ∩ A m)).toReal - a * p
  set f₀ : ℝ → ℝ := fun x ↦ Ahat.indicator (1 : ℝ → ℝ) x - p
  set e : ℕ → ℝ → ℝ := fun m x ↦ (A m).indicator (1 : ℝ → ℝ) x - a
  have hfe : ∀ m, ∫ x, f₀ x * e m x ∂η = c m := by
    intro m
    rw [integral_centered_ind_mul hAhat (hA_meas m) p a, hA_mass m,
      ENNReal.toReal_ofReal ha0.le]
    simp only [c, p]; ring
  have hee : ∀ m m', ∫ x, e m x * e m' x ∂η = if m = m' then v else 0 := by
    intro m m'
    rw [integral_centered_ind_mul (hA_meas m) (hA_meas m') a a, hA_mass m, hA_mass m',
      ENNReal.toReal_ofReal ha0.le]
    split_ifs with h
    · subst h
      rw [inter_self, hA_mass m, ENNReal.toReal_ofReal ha0.le]
      simp only [v]; ring
    · rw [hA_pair m m' h, ENNReal.toReal_ofReal (sq_nonneg a)]
      ring
  have hbessel : ∀ N : ℕ, ∑ m ∈ Finset.range N, (c m) ^ 2 ≤ v * ∫ x, f₀ x * f₀ x ∂η := by
    intro N
    set s : ℝ → ℝ := fun x ↦ ∑ m ∈ Finset.range N, (c m / v) * e m x
    have hf₀_sq : Integrable (fun x ↦ f₀ x * f₀ x) η :=
      integrable_mul_of_bdd_ind hAhat hAhat p p
    have hfs : Integrable (fun x ↦ f₀ x * s x) η := by
      have heq : (fun x ↦ f₀ x * s x) =
          fun x ↦ ∑ m ∈ Finset.range N, (c m / v) * (f₀ x * e m x) := by
        ext x; simp only [s, Finset.mul_sum]; congr 1; ext m; ring
      rw [heq]
      exact integrable_sum_range _ N fun m _ ↦
        (integrable_mul_of_bdd_ind hAhat (hA_meas m) p a).const_mul _
    have hss : Integrable (fun x ↦ s x * s x) η := by
      have heq : (fun x ↦ s x * s x) =
          fun x ↦ ∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N,
            ((c m / v) * (c m' / v)) * (e m x * e m' x) := by
        ext x
        simp only [s, Finset.sum_mul, Finset.mul_sum]
        congr 1; ext m; congr 1; ext m'; ring
      rw [heq]
      refine integrable_sum_range _ N fun m _ ↦ integrable_sum_range _ N fun m' _ ↦ ?_
      exact (integrable_mul_of_bdd_ind (hA_meas m) (hA_meas m') a a).const_mul _
    have hnonneg : 0 ≤ ∫ x, (f₀ x - s x) * (f₀ x - s x) ∂η :=
      integral_nonneg fun x ↦ mul_self_nonneg _
    have hexpand : ∫ x, (f₀ x - s x) * (f₀ x - s x) ∂η =
        (∫ x, f₀ x * f₀ x ∂η) - 2 * (∫ x, f₀ x * s x ∂η) + (∫ x, s x * s x ∂η) := by
      have heq : (fun x ↦ (f₀ x - s x) * (f₀ x - s x)) =
          fun x ↦ (f₀ x * f₀ x - 2 * (f₀ x * s x)) + s x * s x := by ext x; ring
      have h2fs : Integrable (fun x ↦ 2 * (f₀ x * s x)) η := hfs.const_mul 2
      have hsub_int : Integrable (fun x ↦ f₀ x * f₀ x - 2 * (f₀ x * s x)) η := hf₀_sq.sub h2fs
      rw [heq, integral_add hsub_int hss, integral_sub hf₀_sq h2fs, integral_const_mul]
    have hfs_val : ∫ x, f₀ x * s x ∂η = ∑ m ∈ Finset.range N, (c m) ^ 2 / v := by
      have heq : (fun x ↦ f₀ x * s x) =
          fun x ↦ ∑ m ∈ Finset.range N, (c m / v) * (f₀ x * e m x) := by
        ext x; simp only [s, Finset.mul_sum]; congr 1; ext m; ring
      rw [heq, integral_sum_range _ N fun m _ ↦
        (integrable_mul_of_bdd_ind hAhat (hA_meas m) p a).const_mul _]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [integral_const_mul, hfe m]; ring
    have hss_val : ∫ x, s x * s x ∂η = ∑ m ∈ Finset.range N, (c m) ^ 2 / v := by
      have heq : (fun x ↦ s x * s x) =
          fun x ↦ ∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N,
            ((c m / v) * (c m' / v)) * (e m x * e m' x) := by
        ext x; simp only [s, Finset.sum_mul, Finset.mul_sum]
        congr 1; ext m; congr 1; ext m'; ring
      rw [heq, integral_sum_range _ N fun m _ ↦ integrable_sum_range _ N fun m' _ ↦
        (integrable_mul_of_bdd_ind (hA_meas m) (hA_meas m') a a).const_mul _]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [integral_sum_range _ N fun m' _ ↦
        (integrable_mul_of_bdd_ind (hA_meas m) (hA_meas m') a a).const_mul _]
      have hinner : (∑ m' ∈ Finset.range N,
          ∫ x, ((c m / v) * (c m' / v)) * (e m x * e m' x) ∂η) =
          ∑ m' ∈ Finset.range N, if m = m' then (c m) ^ 2 / v else 0 := by
        refine Finset.sum_congr rfl fun m' _ ↦ ?_
        rw [integral_const_mul, hee m m']
        split_ifs with h
        · subst h; field_simp [hv_pos.ne']
        · ring
      rw [hinner, Finset.sum_ite_eq (Finset.range N) m]
      simp [hm]
    rw [hexpand, hfs_val, hss_val] at hnonneg
    have hdiv : (∑ m ∈ Finset.range N, (c m) ^ 2) / v ≤ ∫ x, f₀ x * f₀ x ∂η := by
      rw [Finset.sum_div]
      linarith
    exact (div_le_iff₀ hv_pos).mp hdiv |>.trans_eq (mul_comm _ _)
  have hsum : Summable (fun m ↦ (c m) ^ 2) :=
    summable_of_sum_range_le (fun m ↦ sq_nonneg (c m)) hbessel
  have hsq_tendsto : Tendsto (fun m ↦ (c m) ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hc_tendsto : Tendsto c atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hsq_tendsto ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsq_tendsto (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun m hm ↦ ?_⟩
    have hlt := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hlt
    rw [Real.dist_eq, sub_zero]
    nlinarith [sq_abs (c m), abs_nonneg (c m)]
  have hreal_tendsto : Tendsto (fun m ↦ (η (Ahat ∩ A m)).toReal) atTop (𝓝 (a * p)) := by
    have h := hc_tendsto.add (tendsto_const_nhds (x := a * p))
    simpa [c] using h
  have henn_tendsto := (ENNReal.continuous_ofReal.tendsto (a * p)).comp hreal_tendsto
  have hfn : (fun m ↦ ENNReal.ofReal (η (Ahat ∩ A m)).toReal) = fun m ↦ η (Ahat ∩ A m) := by
    ext m; exact ENNReal.ofReal_toReal (measure_ne_top η _)
  have hlim : ENNReal.ofReal (a * p) = ENNReal.ofReal a * η Ahat := by
    rw [ENNReal.ofReal_mul ha0.le, ENNReal.ofReal_toReal (measure_ne_top η Ahat)]
  simpa [Function.comp_def, hfn, hlim] using henn_tendsto

end MixingSequence

section IntegralReductionAndCounterexample

/-- Strict integral reduction: given a diffuse probability measure `η` on `ℝ`, a probability
measure `ν` on `𝒴`, and a jointly measurable non-negative kernel `f : 𝒴 → ℝ → ℝ` that is `ν`-a.e.
`η`-integrable with strictly positive integral, every Borel set `Ahat` of positive `η`-measure
contains a Borel subset `A ⊆ Ahat` of positive `η`-measure on which `∫_{A} f_y dη < ∫ f_y dη`
for `ν`-a.e. `y`. -/
theorem exists_subset_integral_lt {𝒴 : Type*} [MeasurableSpace 𝒴]
    (ν : Measure 𝒴) [IsProbabilityMeasure ν]
    (η : Measure ℝ) [IsProbabilityMeasure η] [NullSingletonClass η]
    (f : 𝒴 → ℝ → ℝ) (hf_meas : Measurable (Function.uncurry f))
    (hf_nn : ∀ y x, 0 ≤ f y x) (hf_int : ∀ᵐ y ∂ν, Integrable (f y) η)
    (hf_pos : ∀ᵐ y ∂ν, 0 < ∫ x, f y x ∂η)
    {Ahat : Set ℝ} (hAhat_meas : MeasurableSet Ahat) (hAhat_pos : 0 < η Ahat) :
    ∃ A ⊆ Ahat, MeasurableSet A ∧ 0 < η A ∧
      ∀ᵐ y ∂ν, ∫ x in A, f y x ∂η < ∫ x, f y x ∂η := by
  set r : ℝ := (η Ahat).toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos hAhat_pos.ne' (measure_ne_top η Ahat)
  set q : ℝ := r / (2 + r)
  have hq0 : 0 < q := div_pos hr_pos (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hq_sum : ∑' n : ℕ, q ^ (n + 1) = r / 2 := by
    have hpow : (fun n : ℕ ↦ q ^ (n + 1)) = fun n ↦ q * q ^ n := by
      ext n; rw [pow_succ, mul_comm]
    rw [hpow, tsum_mul_left, tsum_geometric_of_lt_one hq0.le hq1]
    have h1q : 1 - q = 2 / (2 + r) := by
      simp only [q]; field_simp [show (2 : ℝ) + r ≠ 0 by linarith]; ring
    rw [h1q]
    simp only [q]
    field_simp [show (2 : ℝ) + r ≠ 0 by linarith]
  have ha_ex : ∀ n : ℕ, ∃ Aseq : ℕ → Set ℝ,
      (∀ m, MeasurableSet (Aseq m)) ∧
      (∀ m, η (Aseq m) = ENNReal.ofReal (1 - q ^ (n + 1))) ∧
      ∀ S : Set ℝ, MeasurableSet S →
        Tendsto (fun m ↦ η (S ∩ Aseq m)) atTop (𝓝 (ENNReal.ofReal (1 - q ^ (n + 1)) * η S)) := by
    intro n
    have hqn_pos : 0 < q ^ (n + 1) := pow_pos hq0 (n + 1)
    have hqn_lt : q ^ (n + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n)
    obtain ⟨Aseq, hmeas, hmass, _, hmix⟩ :=
      exists_mixing_sequence η (sub_pos.mpr hqn_lt) (by linarith)
    exact ⟨Aseq, hmeas, hmass, hmix⟩
  choose Aseq hAseq_meas hAseq_mass hAseq_mix using ha_ex
  have hmeas_full : Measurable (fun y ↦ ∫ x, f y x ∂η) :=
    hf_meas.stronglyMeasurable.integral_prod_right'.measurable
  have hmeas_set : ∀ {S : Set ℝ}, Measurable (fun y ↦ ∫ x in S, f y x ∂η) := fun {S} ↦
    hf_meas.stronglyMeasurable.integral_prod_right' (ν := η.restrict S) |>.measurable
  set E : ℕ → ℕ → Set 𝒴 := fun n m ↦
    {y : 𝒴 | ∫ x in Aseq n m, f y x ∂η = ∫ x, f y x ∂η}
  have hE_meas : ∀ n m, MeasurableSet (E n m) := fun n m ↦
    measurableSet_eq_fun hmeas_set hmeas_full
  have hE_tendsto : ∀ n : ℕ, Tendsto (fun m ↦ ν (E n m)) atTop (𝓝 0) := by
    intro n
    have h_ae_zero : ∀ᵐ y ∂ν,
        Tendsto (fun m ↦ (E n m).indicator (1 : 𝒴 → ℝ≥0∞) y) atTop (𝓝 0) := by
      filter_upwards [hf_int, hf_pos] with y hy_int hy_pos
      set P : Set ℝ := {x : ℝ | 0 < f y x}
      have hf_y_meas : Measurable (f y) := hf_meas.comp (measurable_const.prodMk measurable_id)
      have hP_meas : MeasurableSet P := measurableSet_lt measurable_const hf_y_meas
      have hP_pos : 0 < η P := by
        by_contra hle; push Not at hle
        have hP0 : η P = 0 := le_antisymm hle zero_le
        have hzero : ∀ᵐ x ∂η, f y x = 0 := by
          filter_upwards [compl_mem_ae_iff.mpr hP0] with x hx
          simp only [P, mem_compl_iff, mem_ofPred_eq, not_lt] at hx
          exact le_antisymm hx (hf_nn y x)
        rw [integral_congr_ae hzero, integral_zero] at hy_pos
        exact lt_irrefl 0 hy_pos
      have hmix := hAseq_mix n P hP_meas
      have hlt_lim : ENNReal.ofReal (1 - q ^ (n + 1)) * η P < η P := by
        have hlt1 : ENNReal.ofReal (1 - q ^ (n + 1)) < 1 := by
          rw [← ENNReal.ofReal_one]
          exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
            (sub_lt_self 1 (pow_pos hq0 (n + 1)))
        have hmul := ENNReal.mul_lt_mul_right hP_pos.ne' (measure_ne_top η P) hlt1
        simpa [mul_comm] using hmul
      have hev : ∀ᶠ m in atTop, η (P ∩ Aseq n m) < η P :=
        hmix.eventually (gt_mem_nhds hlt_lim)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev] with m hm
      have hnotmem : y ∉ E n m := by
        intro hmem
        simp only [E, mem_ofPred_eq] at hmem
        have hcompl_zero : ∫ x in (Aseq n m)ᶜ, f y x ∂η = 0 := by
          have hadd := integral_add_compl (hAseq_meas n m) hy_int
          linarith
        have hae_compl : ∀ᵐ x ∂η.restrict (Aseq n m)ᶜ, f y x = 0 :=
          (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x ↦ hf_nn y x)
            hy_int.integrableOn).mp hcompl_zero
        have hnull : η (P ∩ (Aseq n m)ᶜ) = 0 := by
          rw [ae_iff] at hae_compl
          have hneq_meas : MeasurableSet {x : ℝ | ¬ f y x = 0} :=
            (measurableSet_eq_fun hf_y_meas measurable_const).compl
          rw [Measure.restrict_apply hneq_meas] at hae_compl
          have hsub : P ∩ (Aseq n m)ᶜ ⊆ {x : ℝ | ¬ f y x = 0} ∩ (Aseq n m)ᶜ := by
            intro x ⟨hxP, hxC⟩; exact ⟨ne_of_gt hxP, hxC⟩
          exact le_antisymm ((measure_mono hsub).trans hae_compl.le) zero_le
        have hP_eq : η P = η (P ∩ Aseq n m) := by
          have hunion : P = (P ∩ Aseq n m) ∪ (P ∩ (Aseq n m)ᶜ) := (inter_union_compl P _).symm
          conv_lhs => rw [hunion]
          have hdisj : Disjoint (P ∩ Aseq n m) (P ∩ (Aseq n m)ᶜ) :=
            Disjoint.mono inter_subset_right inter_subset_right disjoint_compl_right
          rw [measure_union hdisj (hP_meas.inter (hAseq_meas n m).compl), hnull, add_zero]
        exact hm.ne hP_eq.symm
      simp [indicator_of_notMem hnotmem]
    have hdom := MeasureTheory.tendsto_lintegral_of_dominated_convergence
      (μ := ν) (F := fun m y ↦ (E n m).indicator (1 : 𝒴 → ℝ≥0∞) y) (f := fun _ ↦ 0)
      (bound := fun _ ↦ 1)
      (fun m ↦ measurable_const.indicator (hE_meas n m))
      (fun m ↦ Filter.Eventually.of_forall fun y ↦ by
        by_cases hy : y ∈ E n m <;> simp [hy])
      (by simp)
      h_ae_zero
    have heq : (fun m ↦ ∫⁻ y, (E n m).indicator (1 : 𝒴 → ℝ≥0∞) y ∂ν) = fun m ↦ ν (E n m) := by
      ext m; exact lintegral_indicator_one (hE_meas n m)
    simpa [heq] using hdom
  have hm_ex : ∀ n : ℕ, ∃ m : ℕ, ν (E n m) < ((n : ℝ≥0∞) + 1)⁻¹ := by
    intro n
    have hpos : (0 : ℝ≥0∞) < ((n : ℝ≥0∞) + 1)⁻¹ :=
      ENNReal.inv_pos.mpr (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top n, ENNReal.one_ne_top⟩)
    exact ((hE_tendsto n).eventually (gt_mem_nhds hpos)).exists
  choose mn hmn using hm_ex
  set A : Set ℝ := Ahat ∩ ⋂ n : ℕ, Aseq n (mn n)
  have hA_sub : A ⊆ Ahat := inter_subset_left
  have hA_meas : MeasurableSet A :=
    hAhat_meas.inter (MeasurableSet.iInter fun n ↦ hAseq_meas n (mn n))
  have hA_pos : 0 < η A := by
    have hAc_eq : Aᶜ = Ahatᶜ ∪ ⋃ n : ℕ, (Aseq n (mn n))ᶜ := by
      simp [A, compl_iInter]
    have hcompl_piece : ∀ n : ℕ, η (Aseq n (mn n))ᶜ = ENNReal.ofReal (q ^ (n + 1)) := by
      intro n
      have hqn_lt : q ^ (n + 1) < 1 := pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n)
      rw [prob_compl_eq_one_sub (hAseq_meas n (mn n)), hAseq_mass n (mn n),
        ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hqn_lt.le)]
      congr 1; ring
    have htsum_compl : ∑' n : ℕ, η (Aseq n (mn n))ᶜ = ENNReal.ofReal (r / 2) := by
      simp_rw [hcompl_piece]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ pow_nonneg hq0.le (n + 1))
        ((summable_geometric_of_lt_one hq0.le hq1).mul_left q |>.congr fun n ↦ by
          rw [pow_succ, mul_comm]), hq_sum]
    have hAc_le : η Aᶜ ≤ η Ahatᶜ + ENNReal.ofReal (r / 2) := by
      rw [hAc_eq]
      calc η (Ahatᶜ ∪ ⋃ n : ℕ, (Aseq n (mn n))ᶜ)
          ≤ η Ahatᶜ + η (⋃ n : ℕ, (Aseq n (mn n))ᶜ) := measure_union_le _ _
        _ ≤ η Ahatᶜ + ∑' n : ℕ, η (Aseq n (mn n))ᶜ := by gcongr; exact measure_iUnion_le _
        _ = η Ahatᶜ + ENNReal.ofReal (r / 2) := by rw [htsum_compl]
    have hAc_lt : η Aᶜ < 1 := by
      have h1 : η Ahatᶜ + ENNReal.ofReal (r / 2) = ENNReal.ofReal (1 - r / 2) := by
        rw [prob_compl_eq_one_sub hAhat_meas]
        have hr_le : r ≤ 1 := by
          have : η Ahat ≤ 1 := prob_le_one
          exact (ENNReal.toReal_le_toReal (measure_ne_top η _) ENNReal.one_ne_top).mpr this
        have hAhat_ofReal : η Ahat = ENNReal.ofReal r :=
          (ENNReal.ofReal_toReal (measure_ne_top η _)).symm
        rw [hAhat_ofReal, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr_pos.le,
          ← ENNReal.ofReal_add (by linarith) (by linarith)]
        congr 1; ring
      refine lt_of_le_of_lt (hAc_le.trans_eq h1) ?_
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith)
    have hA_eq : η A = 1 - η Aᶜ := by
      have h := prob_compl_eq_one_sub (μ := η) hA_meas.compl
      simpa using h
    rw [hA_eq]
    exact tsub_pos_of_lt hAc_lt
  refine ⟨A, hA_sub, hA_meas, hA_pos, ?_⟩
  set B : Set 𝒴 := ⋂ n : ℕ, E n (mn n)
  have hB_zero : ν B = 0 := by
    by_contra hne
    have hB_pos : 0 < (ν B).toReal := ENNReal.toReal_pos hne (measure_ne_top ν B)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hB_pos
    have hle : ν B ≤ ((n : ℝ≥0∞) + 1)⁻¹ :=
      (measure_mono (iInter_subset (fun k ↦ E k (mn k)) n)).trans (hmn n).le
    have hlt : ((n : ℝ≥0∞) + 1)⁻¹ < ν B := by
      have h1 : ((n : ℝ≥0∞) + 1)⁻¹ = ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by positivity),
          ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
          ENNReal.ofReal_one]
      rw [h1, ← ENNReal.ofReal_toReal (measure_ne_top ν B)]
      exact (ENNReal.ofReal_lt_ofReal_iff hB_pos).mpr hn
    exact not_le_of_gt hlt hle
  filter_upwards [compl_mem_ae_iff.mpr hB_zero, hf_int] with y hyB hy_int
  simp only [B, mem_compl_iff, mem_iInter, not_forall] at hyB
  obtain ⟨n, hn⟩ := hyB
  have hle1 : ∫ x in A, f y x ∂η ≤ ∫ x in Aseq n (mn n), f y x ∂η :=
    setIntegral_mono_set hy_int.integrableOn
      (Filter.Eventually.of_forall fun x ↦ hf_nn y x)
      (Filter.Eventually.of_forall fun x hx ↦ mem_iInter.mp hx.2 n)
  have hle2 : ∫ x in Aseq n (mn n), f y x ∂η ≤ ∫ x, f y x ∂η :=
    setIntegral_le_integral hy_int (Filter.Eventually.of_forall fun x ↦ hf_nn y x)
  exact lt_of_le_of_lt hle1 (lt_of_le_of_ne hle2 hn)

private lemma lintegral_inv_abs_eq_top_of_density {A : Set ℝ} (hA_meas : MeasurableSet A)
    {y : ℝ}
    (hdens : Tendsto (fun r : ℝ ↦ volume (A ∩ closedBall y r) / volume (closedBall y r))
      (𝓝[>] 0) (𝓝 1)) :
    ∫⁻ x in A, ENNReal.ofReal (if x = y then 0 else |x - y|⁻¹) ∂volume = ⊤ := by
  have h34_eq : (3 / 4 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 4)]
    simp
  have hlt34 : (3 / 4 : ℝ≥0∞) < 1 := by
    rw [h34_eq, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (3 / 4 : ℝ≥0∞) < volume (A ∩ closedBall y r) / volume (closedBall y r) :=
    hdens.eventually (lt_mem_nhds hlt34)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := hev
  set r₀ : ℝ := r₁ / 2
  have hr₀_pos : 0 < r₀ := half_pos hr₁_pos
  have hball_vol : ∀ r : ℝ, 0 < r → volume (closedBall y r) = ENNReal.ofReal (2 * r) := by
    intro r _
    exact Real.volume_closedBall y r
  have hmeas_ge : ∀ k : ℕ,
      ENNReal.ofReal (3 / 2 * (r₀ / 2 ^ k)) ≤ volume (A ∩ closedBall y (r₀ / 2 ^ k)) := by
    intro k
    set rk : ℝ := r₀ / 2 ^ k
    have hrk_pos : 0 < rk := div_pos hr₀_pos (by positivity)
    have hrk_le : rk ≤ r₀ := div_le_self hr₀_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
    have hdist : dist rk 0 < r₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hrk_pos]
      have : r₀ < r₁ := half_lt_self hr₁_pos
      linarith
    have hgt : (3 / 4 : ℝ≥0∞) < volume (A ∩ closedBall y rk) / volume (closedBall y rk) :=
      hr₁ hdist hrk_pos
    have hvol_ne0 : volume (closedBall y rk) ≠ 0 := by
      rw [hball_vol rk hrk_pos]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hvol_ne_top : volume (closedBall y rk) ≠ ⊤ := by
      rw [hball_vol rk hrk_pos]; exact ENNReal.ofReal_ne_top
    have hmul := (ENNReal.lt_div_iff_mul_lt (Or.inl hvol_ne0) (Or.inl hvol_ne_top)).mp hgt
    refine le_trans ?_ hmul.le
    rw [hball_vol rk hrk_pos, h34_eq, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  set S : ℕ → Set ℝ := fun k ↦
    A ∩ (closedBall y (r₀ / 2 ^ k) \ closedBall y (r₀ / 2 ^ (k + 1)))
  have hS_meas : ∀ k, MeasurableSet (S k) := fun k ↦
    hA_meas.inter (measurableSet_closedBall.diff measurableSet_closedBall)
  have hS_disj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hpow : (2 : ℝ) ^ (i + 1) ≤ (2 : ℝ) ^ j :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hlt
      have hle : r₀ / 2 ^ j ≤ r₀ / 2 ^ (i + 1) :=
        div_le_div_of_nonneg_left hr₀_pos.le (by positivity) hpow
      exact hxi.2.2 (Metric.closedBall_subset_closedBall hle hxj.2.1)
    · have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ i :=
        pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hgt
      have hle : r₀ / 2 ^ i ≤ r₀ / 2 ^ (j + 1) :=
        div_le_div_of_nonneg_left hr₀_pos.le (by positivity) hpow
      exact hxj.2.2 (Metric.closedBall_subset_closedBall hle hxi.2.1)
  have hS_sub : (⋃ k : ℕ, S k) ⊆ A := iUnion_subset fun _ ↦ inter_subset_left
  have hS_vol : ∀ k : ℕ, ENNReal.ofReal (1 / 2 * (r₀ / 2 ^ k)) ≤ volume (S k) := by
    intro k
    set rk : ℝ := r₀ / 2 ^ k
    have hrk_pos : 0 < rk := div_pos hr₀_pos (by positivity)
    have hsub : A ∩ closedBall y (r₀ / 2 ^ (k + 1)) ⊆ A ∩ closedBall y rk := by
      refine inter_subset_inter_right A (Metric.closedBall_subset_closedBall ?_)
      exact div_le_div_of_nonneg_left hr₀_pos.le (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ k))
    have hdiff : (A ∩ closedBall y rk) \ (A ∩ closedBall y (r₀ / 2 ^ (k + 1))) = S k := by
      ext x; simp only [S, Set.mem_sdiff, mem_inter_iff]; tauto
    have hupper : volume (A ∩ closedBall y (r₀ / 2 ^ (k + 1))) ≤ ENNReal.ofReal rk := by
      calc volume (A ∩ closedBall y (r₀ / 2 ^ (k + 1)))
          ≤ volume (closedBall y (r₀ / 2 ^ (k + 1))) := measure_mono inter_subset_right
        _ = ENNReal.ofReal (2 * (r₀ / 2 ^ (k + 1))) := hball_vol _ (by positivity)
        _ = ENNReal.ofReal rk := by congr 1; simp only [rk, pow_succ]; ring
    rw [← hdiff, measure_sdiff hsub (hA_meas.inter measurableSet_closedBall).nullMeasurableSet
      (lt_of_le_of_lt hupper ENNReal.ofReal_lt_top).ne]
    calc ENNReal.ofReal (1 / 2 * rk)
        = ENNReal.ofReal (3 / 2 * rk - rk) := by congr 1; ring
      _ = ENNReal.ofReal (3 / 2 * rk) - ENNReal.ofReal rk :=
          ENNReal.ofReal_sub _ hrk_pos.le
      _ ≤ volume (A ∩ closedBall y rk) - volume (A ∩ closedBall y (r₀ / 2 ^ (k + 1))) :=
          tsub_le_tsub (hmeas_ge k) hupper
  have hS_int : ∀ k : ℕ,
      (1 / 2 : ℝ≥0∞) ≤ ∫⁻ x in S k, ENNReal.ofReal (if x = y then 0 else |x - y|⁻¹) ∂volume := by
    intro k
    set rk : ℝ := r₀ / 2 ^ k
    have hrk_pos : 0 < rk := div_pos hr₀_pos (by positivity)
    have hpt : ∀ x ∈ S k,
        ENNReal.ofReal rk⁻¹ ≤ ENNReal.ofReal (if x = y then 0 else |x - y|⁻¹) := by
      intro x hx
      have hne : x ≠ y := by
        rintro rfl
        exact hx.2.2 (Metric.mem_closedBall_self (by positivity))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      have hdist_le : |x - y| ≤ rk := by simpa [Real.dist_eq] using hx.2.1
      have hdist_pos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hne)
      exact ENNReal.ofReal_le_ofReal (inv_anti₀ hdist_pos hdist_le)
    have hhalf_eq : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]
      simp
    calc (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (rk⁻¹ * (1 / 2 * rk)) := by
            rw [show rk⁻¹ * (1 / 2 * rk) = 1 / 2 by field_simp [hrk_pos.ne'], hhalf_eq]
      _ = ENNReal.ofReal rk⁻¹ * ENNReal.ofReal (1 / 2 * rk) :=
            ENNReal.ofReal_mul (inv_nonneg.mpr hrk_pos.le)
      _ ≤ ENNReal.ofReal rk⁻¹ * volume (S k) := by gcongr; exact hS_vol k
      _ = ∫⁻ _ in S k, ENNReal.ofReal rk⁻¹ ∂volume := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in S k, ENNReal.ofReal (if x = y then 0 else |x - y|⁻¹) ∂volume :=
            setLIntegral_mono' (hS_meas k) hpt
  refine eq_top_iff.mpr ?_
  calc (⊤ : ℝ≥0∞) = ∑' _ : ℕ, (1 / 2 : ℝ≥0∞) :=
        (ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)).symm
    _ ≤ ∑' k : ℕ, ∫⁻ x in S k, ENNReal.ofReal (if x = y then 0 else |x - y|⁻¹) ∂volume :=
        tsum_le_tsum hS_int
    _ = ∫⁻ x in ⋃ k : ℕ, S k, ENNReal.ofReal (if x = y then 0 else |x - y|⁻¹) ∂volume :=
        (lintegral_iUnion hS_meas hS_disj _).symm
    _ ≤ ∫⁻ x in A, ENNReal.ofReal (if x = y then 0 else |x - y|⁻¹) ∂volume :=
        lintegral_mono_set hS_sub

/-- Counterexample showing that strict integral reduction fails without `ν`-a.e. integrability:
with `η = ν = volume.restrict [0, 1]` and `f y x = if x = y then 0 else |x - y|⁻¹`, the kernel
is jointly measurable, non-negative, and has positive (infinite) integral for every `y ∈ [0, 1]`,
yet for every Borel `A ⊆ [0, 1]` of positive measure, `∫⁻ x in A, f y x dη = ⊤` on `A` and
therefore fails to be strictly smaller than `∫⁻ x, f y x dη` on a set of positive measure. -/
theorem lemma_final_counterexample :
    let η : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let f : ℝ → ℝ → ℝ := fun y x ↦ if x = y then 0 else |x - y|⁻¹
    IsProbabilityMeasure η ∧ NullSingletonClass η ∧
    Measurable (Function.uncurry f) ∧
    (∀ y x, 0 ≤ f y x) ∧
    (∀ y ∈ Icc (0 : ℝ) 1, 0 < ∫⁻ x, ENNReal.ofReal (f y x) ∂η) ∧
    ∀ A ⊆ Icc (0 : ℝ) 1, MeasurableSet A → 0 < η A →
      ¬ (∀ᵐ y ∂η, ∫⁻ x in A, ENNReal.ofReal (f y x) ∂η <
        ∫⁻ x, ENNReal.ofReal (f y x) ∂η) := by
  intro η f
  have hη_prob : IsProbabilityMeasure η := by
    refine ⟨?_⟩
    simp only [η, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  have hη_noAtoms : NullSingletonClass η := by
    refine ⟨fun x ↦ ?_⟩
    exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by simp)) zero_le
  have hf_meas : Measurable (Function.uncurry f) := by
    change Measurable (fun p : ℝ × ℝ ↦ if p.2 = p.1 then (0 : ℝ) else |p.2 - p.1|⁻¹)
    exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_fst)
      measurable_const ((continuous_abs.measurable.comp (measurable_snd.sub measurable_fst)).inv)
  have hf_nn : ∀ y x, 0 ≤ f y x := by
    intro y x; dsimp only [f]; split_ifs <;> positivity
  have hf_pos : ∀ y ∈ Icc (0 : ℝ) 1, 0 < ∫⁻ x, ENNReal.ofReal (f y x) ∂η := by
    intro y hy
    have hpt : ∀ x ∈ Icc (0 : ℝ) 1 \ {y}, (1 : ℝ≥0∞) ≤ ENNReal.ofReal (f y x) := by
      intro x ⟨hx, hne⟩
      have hne' : x ≠ y := hne
      simp only [f, ite_eq_right_iff.mpr fun h ↦ absurd h hne']
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have hle1 : |x - y| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      exact one_le_inv₀ (abs_pos.mpr (sub_ne_zero.mpr hne')) |>.mpr hle1
    have hvol : η (Icc (0 : ℝ) 1 \ {y}) = 1 := by
      rw [measure_sdiff (singleton_subset_iff.mpr hy) (measurableSet_singleton y).nullMeasurableSet
        (measure_ne_top η _)]
      have h0 : η {y} = 0 := measure_singleton y
      have h1 : η (Icc (0 : ℝ) 1) = 1 := by
        rw [Measure.restrict_apply measurableSet_Icc, inter_self, Real.volume_Icc, sub_zero,
          ENNReal.ofReal_one]
      rw [h1, h0, tsub_zero]
    calc (0 : ℝ≥0∞) < 1 := zero_lt_one
      _ = ∫⁻ _ in Icc (0 : ℝ) 1 \ {y}, (1 : ℝ≥0∞) ∂η := by rw [setLIntegral_const, one_mul, hvol]
      _ ≤ ∫⁻ x in Icc (0 : ℝ) 1 \ {y}, ENNReal.ofReal (f y x) ∂η :=
          setLIntegral_mono' (measurableSet_Icc.diff (measurableSet_singleton y)) hpt
      _ ≤ ∫⁻ x, ENNReal.ofReal (f y x) ∂η := setLIntegral_le_lintegral _ _
  refine ⟨hη_prob, hη_noAtoms, hf_meas, hf_nn, hf_pos, ?_⟩
  intro A hA_sub hA_meas hA_pos hlt_ae
  have hdens : ∀ᵐ y ∂volume.restrict A,
      Tendsto (fun r : ℝ ↦ volume (A ∩ closedBall y r) / volume (closedBall y r))
        (𝓝[>] 0) (𝓝 1) :=
    Besicovitch.ae_tendsto_measure_inter_div volume A
  have hrestrict_eq : η.restrict A = volume.restrict A := by
    simp only [η, Measure.restrict_restrict hA_meas, inter_eq_left.mpr hA_sub]
  have hlt_restrict : ∀ᵐ y ∂volume.restrict A,
      ∫⁻ x in A, ENNReal.ofReal (f y x) ∂η < ∫⁻ x, ENNReal.ofReal (f y x) ∂η := by
    rw [← hrestrict_eq]
    exact ae_restrict_of_ae hlt_ae
  have hfalse : ∀ᵐ y ∂volume.restrict A, False := by
    filter_upwards [hdens, hlt_restrict] with y hy_dens hy_lt
    have htop : ∫⁻ x in A, ENNReal.ofReal (f y x) ∂η = ⊤ := by
      rw [Measure.restrict_restrict hA_meas, inter_eq_left.mpr hA_sub]
      exact lintegral_inv_abs_eq_top_of_density hA_meas hy_dens
    rw [htop] at hy_lt
    exact not_top_lt hy_lt
  have hzero : volume.restrict A univ = 0 := by
    simpa [ae_iff] using hfalse
  rw [← hrestrict_eq, Measure.restrict_apply_univ] at hzero
  exact hA_pos.ne' hzero

end IntegralReductionAndCounterexample

section AbsolutelyContinuousReduction

variable {𝒴 : Type*} [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]

/-- If for `π.snd`-a.e. `y ∈ B` there exists a probability measure `γ y` that is absolutely
continuous with respect to both `condY π y` and a fixed diffuse probability measure `η`, then
there exists a measurable subset `A ⊆ Atilde` of positive `π.fst`-measure such that
`condY π y A < 1` `π.snd`-a.e. on `B`. Strictly generalizes Proposition `\label{singlar}` by
dropping the unused subset hypothesis on `B`. -/
theorem exists_subset_condY_lt_one_of_ac
    (π : Measure (ℝ × 𝒴)) [IsProbabilityMeasure π]
    (η : Measure ℝ) [IsProbabilityMeasure η] [NullSingletonClass η]
    (γ : 𝒴 → Measure ℝ) [∀ y, IsProbabilityMeasure (γ y)]
    {Atilde : Set ℝ} (hAtilde_sub : Atilde ⊆ nonAtomicZeroDiracSet π)
    (hAtilde_meas : MeasurableSet Atilde) (hAtilde_pos : 0 < π.fst Atilde)
    {B : Set 𝒴} (hB_meas : MeasurableSet B)
    (hB_ac : ∀ᵐ y ∂π.snd, y ∈ B → γ y ≪ condY π y ∧ γ y ≪ η) :
    ∃ A ⊆ Atilde, MeasurableSet A ∧ 0 < π.fst A ∧ ∀ᵐ y ∂π.snd, y ∈ B → condY π y A < 1 := by
  classical
  set C : Set ℝ := nonAtomicZeroDiracSet π
  have hC_meas : MeasurableSet C := measurableSet_nonAtomicZeroDiracSet π
  set μC : Measure ℝ := π.fst.restrict C
  set c : ℝ≥0∞ := (1 + π.fst C)⁻¹
  have hdenom_ne0 : 1 + π.fst C ≠ 0 := by simp
  have hdenom_ne_top : 1 + π.fst C ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, measure_ne_top _ _⟩
  have hc_ne0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr hdenom_ne_top
  set η' : Measure ℝ := c • (η + μC)
  have hη'_prob : IsProbabilityMeasure η' := by
    refine ⟨?_⟩
    simp only [η', μC, smul_apply, smul_eq_mul, add_apply,
      measure_univ, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hdenom_ne0 hdenom_ne_top
  have hη'_noAtoms : NullSingletonClass η' := by
    refine ⟨fun x ↦ ?_⟩
    simp only [η', μC, smul_apply, smul_eq_mul, add_apply,
      Measure.restrict_apply (measurableSet_singleton x), measure_singleton, zero_add]
    by_cases hx : x ∈ C
    · have h0 : π.fst {x} = 0 := ((mem_nonAtomicZeroDiracSet_iff π).mp hx).1
      have : π.fst ({x} ∩ C) = 0 :=
        le_antisymm ((measure_mono inter_subset_left).trans h0.le) zero_le
      rw [this, mul_zero]
    · have hemp : ({x} : Set ℝ) ∩ C = ∅ := by
        ext z; simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
        rintro rfl; exact hx
      rw [hemp, measure_empty, mul_zero]
  have hη_ac : η ≪ η' := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    simp only [η', smul_apply, smul_eq_mul, add_apply, mul_eq_zero,
      hc_ne0, false_or, add_eq_zero] at hs
    exact hs.1
  have hμC_ac : μC ≪ η' := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs ↦ ?_
    simp only [η', smul_apply, smul_eq_mul, add_apply, mul_eq_zero,
      hc_ne0, false_or, add_eq_zero] at hs
    exact hs.2
  set fμ : ℝ → ℝ≥0∞ := μC.rnDeriv η'
  have hfμ_meas : Measurable fμ := Measure.measurable_rnDeriv μC η'
  set Ahat : Set ℝ := {x ∈ Atilde | 0 < fμ x}
  have hAhat_sub : Ahat ⊆ Atilde := sep_subset _ _
  have hAhat_meas : MeasurableSet Ahat :=
    hAtilde_meas.inter (measurableSet_lt measurable_const hfμ_meas)
  have hAhat_pos : 0 < η' Ahat := by
    by_contra hle; push Not at hle
    have h0 : η' Ahat = 0 := le_antisymm hle zero_le
    have hμC_Atilde : μC Atilde = ∫⁻ x in Atilde, fμ x ∂η' :=
      (Measure.setLIntegral_rnDeriv hμC_ac Atilde).symm
    have hAtilde_eq : μC Atilde = π.fst Atilde := by
      simp only [μC, Measure.restrict_apply hAtilde_meas, inter_eq_left.mpr hAtilde_sub]
    have hzero_int : ∫⁻ x in Atilde, fμ x ∂η' = 0 := by
      have hunion : Atilde = Ahat ∪ (Atilde \ Ahat) := (union_sdiff_cancel hAhat_sub).symm
      rw [hunion, lintegral_union (hAtilde_meas.diff hAhat_meas) disjoint_sdiff_self_right,
        setLIntegral_measure_zero Ahat fμ h0, zero_add]
      refine setLIntegral_eq_zero (hAtilde_meas.diff hAhat_meas) ?_
      intro x ⟨hxA, hxnot⟩
      simp only [Ahat, mem_ofPred_eq, not_and, not_lt] at hxnot
      exact le_antisymm (hxnot hxA) zero_le
    rw [hAtilde_eq, hzero_int] at hμC_Atilde
    exact hAtilde_pos.ne' hμC_Atilde
  set κ : Kernel 𝒴 ℝ := condY π
  set κ' : Kernel 𝒴 ℝ := Kernel.const 𝒴 η'
  set g : 𝒴 → ℝ → ℝ≥0∞ := κ.rnDeriv κ'
  have hg_meas : Measurable (Function.uncurry g) := Kernel.measurable_rnDeriv κ κ'
  set f : 𝒴 → ℝ → ℝ := fun y x ↦ if y ∈ B then (g y x).toReal else 1
  have hf_meas : Measurable (Function.uncurry f) := by
    change Measurable (fun p : 𝒴 × ℝ ↦ if p.1 ∈ B then (g p.1 p.2).toReal else 1)
    exact Measurable.ite (measurable_fst hB_meas) hg_meas.ennreal_toReal measurable_const
  have hf_nn : ∀ y x, 0 ≤ f y x := by
    intro y x; dsimp only [f]; split_ifs
    · exact ENNReal.toReal_nonneg
    · exact zero_le_one
  have hg_le : ∀ y, ∀ S : Set ℝ, MeasurableSet S → ∫⁻ x in S, g y x ∂η' ≤ κ y S := by
    intro y S hS
    have hwd : (κ'.withDensity g y) S = ∫⁻ x in S, g y x ∂η' := by
      rw [Kernel.withDensity_apply' κ' hg_meas y S]
      rfl
    have hsum := congrFun (congrArg DFunLike.coe (Kernel.rnDeriv_add_singularPart κ κ')) y
    have hadd : (κ'.withDensity g y) S + (κ.singularPart κ' y) S = κ y S := by
      simpa [add_apply] using congrArg (fun m : Measure ℝ ↦ m S) hsum
    rw [← hwd]
    exact le_self_add.trans_eq hadd
  have hg_lt_top : ∀ y, ∫⁻ x, g y x ∂η' < ⊤ := by
    intro y
    have hle := hg_le y univ MeasurableSet.univ
    rw [Measure.restrict_univ] at hle
    exact lt_of_le_of_lt hle (measure_lt_top _ _)
  have hf_int_eq : ∀ y, y ∈ B → ∀ S : Set ℝ, MeasurableSet S →
      ∫ x in S, f y x ∂η' = (∫⁻ x in S, g y x ∂η').toReal := by
    intro y hyB S hS
    have hfeq : f y = fun x ↦ (g y x).toReal := by ext x; simp [f, hyB]
    rw [hfeq]
    have hae_lt : ∀ᵐ x ∂η', g y x < ⊤ := ae_lt_top (Kernel.measurable_rnDeriv_right κ κ' y)
      (hg_lt_top y).ne
    have hnn : ∀ᵐ x ∂η'.restrict S, 0 ≤ (g y x).toReal :=
      Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
    rw [integral_eq_lintegral_of_nonneg_ae hnn
      ((Kernel.measurable_rnDeriv_right κ κ' y).ennreal_toReal.aestronglyMeasurable)]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hae_lt] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  have hf_int : ∀ᵐ y ∂π.snd, Integrable (f y) η' := by
    refine Filter.Eventually.of_forall fun y ↦ ?_
    by_cases hyB : y ∈ B
    · have hfeq : f y = fun x ↦ (g y x).toReal := by ext x; simp [f, hyB]
      rw [hfeq]
      refine ⟨(Kernel.measurable_rnDeriv_right κ κ' y).ennreal_toReal.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      refine lt_of_le_of_lt ?_ (hg_lt_top y)
      refine lintegral_mono fun x ↦ ?_
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    · have hfeq : f y = fun _ ↦ (1 : ℝ) := by ext x; simp [f, hyB]
      rw [hfeq]
      exact integrable_const 1
  have hf_pos : ∀ᵐ y ∂π.snd, 0 < ∫ x, f y x ∂η' := by
    filter_upwards [hB_ac] with y hy
    by_cases hyB : y ∈ B
    · obtain ⟨hγ_κ, hγ_η⟩ := hy hyB
      have hγ_η' : γ y ≪ η' := hγ_η.trans hη_ac
      have hnot_sing : ¬ (κ y ⟂ₘ κ' y) := by
        intro hsing
        obtain ⟨S, hS_meas, hκ0, hη0⟩ := hsing
        have h1 : γ y S = 0 := hγ_κ hκ0
        have h2 : γ y Sᶜ = 0 := hγ_η' (by simpa [κ'] using hη0)
        have htot : γ y univ = 0 := by
          rw [← union_compl_self S, measure_union disjoint_compl_right hS_meas.compl, h1, h2,
            add_zero]
        simp at htot
      have hwd_ne0 : κ'.withDensity g y ≠ 0 :=
        mt (Kernel.withDensity_rnDeriv_eq_zero_iff_mutuallySingular κ κ' y).mp hnot_sing
      have hlint_pos : 0 < ∫⁻ x, g y x ∂η' := by
        have huniv_ne0 : (κ'.withDensity g y) univ ≠ 0 :=
          fun h0 ↦ hwd_ne0 (Measure.measure_univ_eq_zero.mp h0)
        have hwd_eq : (κ'.withDensity g y) univ = ∫⁻ x, g y x ∂η' := by
          rw [Kernel.withDensity_apply' κ' hg_meas y univ, Measure.restrict_univ]
          rfl
        exact pos_iff_ne_zero.mpr (hwd_eq ▸ huniv_ne0)
      have hEq := hf_int_eq y hyB univ MeasurableSet.univ
      rw [Measure.restrict_univ] at hEq
      rw [hEq]
      exact ENNReal.toReal_pos hlint_pos.ne' (hg_lt_top y).ne
    · have hfeq : f y = fun _ ↦ (1 : ℝ) := by ext x; simp [f, hyB]
      rw [hfeq, integral_const]
      simp [Measure.real]
  obtain ⟨A, hA_sub_hat, hA_meas, hA_pos_η', hA_lt⟩ :=
    exists_subset_integral_lt π.snd η' f hf_meas hf_nn hf_int hf_pos hAhat_meas hAhat_pos
  have hA_sub : A ⊆ Atilde := hA_sub_hat.trans hAhat_sub
  have hA_pos : 0 < π.fst A := by
    have hμC_A : μC A = ∫⁻ x in A, fμ x ∂η' := (Measure.setLIntegral_rnDeriv hμC_ac A).symm
    have hA_eq : μC A = π.fst A := by
      simp only [μC, Measure.restrict_apply hA_meas, inter_eq_left.mpr (hA_sub.trans hAtilde_sub)]
    rw [← hA_eq, hμC_A]
    have hpos_on : ∀ x ∈ A, fμ x ≠ 0 := fun x hx ↦ (hA_sub_hat hx).2.ne'
    exact pos_iff_ne_zero.mpr fun h0 ↦ by
      have hae0 := (setLIntegral_eq_zero_iff' hA_meas hfμ_meas.aemeasurable).mp h0
      rw [ae_iff] at hae0
      have hsub : A ⊆ {x : ℝ | ¬ (x ∈ A → fμ x = 0)} := fun x hx h ↦ hpos_on x hx (h hx)
      have hnull : η' A = 0 := le_antisymm ((measure_mono hsub).trans hae0.le) zero_le
      exact hA_pos_η'.ne' hnull
  refine ⟨A, hA_sub, hA_meas, hA_pos, ?_⟩
  filter_upwards [hA_lt] with y hy hyB
  have h1 := hf_int_eq y hyB A hA_meas
  have h2 := hf_int_eq y hyB univ MeasurableSet.univ
  rw [Measure.restrict_univ] at h2
  rw [h1, h2] at hy
  have hlt_lint : ∫⁻ x in A, g y x ∂η' < ∫⁻ x, g y x ∂η' :=
    (ENNReal.toReal_lt_toReal (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) (hg_lt_top y)).ne
      (hg_lt_top y).ne).mp hy
  have hAc_pos_lint : 0 < ∫⁻ x in Aᶜ, g y x ∂η' := by
    have hadd : (∫⁻ x in A, g y x ∂η') + (∫⁻ x in Aᶜ, g y x ∂η') = ∫⁻ x, g y x ∂η' := by
      rw [← lintegral_union hA_meas.compl disjoint_compl_right, union_compl_self,
        Measure.restrict_univ]
    by_contra hle; push Not at hle
    have h0 : ∫⁻ x in Aᶜ, g y x ∂η' = 0 := le_antisymm hle zero_le
    rw [h0, add_zero] at hadd
    exact hlt_lint.ne hadd
  have hκ_Ac_pos : 0 < κ y Aᶜ := lt_of_lt_of_le hAc_pos_lint (hg_le y Aᶜ hA_meas.compl)
  have hκ_A_lt : κ y A < 1 := by
    have h1 : κ y A = 1 - κ y Aᶜ := by
      have h := prob_compl_eq_one_sub (μ := κ y) hA_meas.compl
      simpa using h
    rw [h1]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hκ_Ac_pos.ne'
  exact hκ_A_lt

end AbsolutelyContinuousReduction

end Papers.arxiv_2508_02416

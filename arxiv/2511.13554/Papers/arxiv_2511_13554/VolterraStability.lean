module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Elie Attal, Dimitri
   Sotnikov, "Efficient Simulation of Hawkes Processes using their Affine Volterra Structure",
   arXiv:2511.13554, https://arxiv.org/abs/2511.13554. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13554.SchemeBase
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Papers.arxiv_2511_13554.DeterministicLemmas
import Mathlib.Analysis.BoundedVariation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
import Mathlib.Topology.EMetricSpace.VariationOnFromTo

/-!
# Deterministic Measure-Kernel Volterra Stability (Lemma 5.10)

This module proves Lemma 5.10 (`main.tex` L1328–1378) from
Abi Jaber, Attal, and Sotnikov (`arXiv:2511.13554`) under standard Lean axioms: if càdlàg
functions `f_k` on `[0, T]` converge in `L¹([0, T])` to a right-continuous bounded-variation
function `f`, and if `F_k(t) = ∫_{[0, t]} f_k(t - s) K^{n_k}(ds)` converges in `L¹([0, T])`
to a continuous function `F` on `[0, T]`, then `F(t) = ∫_0^t K(t - s) f(s) ds` everywhere on
`[0, T]`.

## Main declarations

* `Papers.«arxiv-2511.13554».discreteVolterraConv`
* `Papers.«arxiv-2511.13554».volterra_stability_subseq`
* `Papers.«arxiv-2511.13554».volterra_stability_equation`

## Source correspondence

* Lemma 5.10 (`main.tex` L1328–1378):
  `discreteVolterraConv`, `volterra_stability_subseq`, `volterra_stability_equation`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators unitInterval

namespace Papers.arxiv_2511_13554

/-! ### 1. Discrete Volterra Convolution and Helper Lemmas -/

/-- Discrete measure convolution `∫_{[0, t]} f(t - s) K^n(ds)` from Lemma 5.3. -/
@[nolint defsWithUnderscore]
def discreteVolterraConv (K : ℝ → ℝ) (T : ℝ) (n : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Icc 0 t, f (t - s) ∂(discreteKernelMeasure K T n)

theorem discreteVolterraConv_def (K : ℝ → ℝ) (T : ℝ) (n : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    discreteVolterraConv K T n f t =
      ∫ s in Icc 0 t, f (t - s) ∂(discreteKernelMeasure K T n) := by
  unfold discreteVolterraConv; rfl

private lemma measurable_indicator_Icc_of_domRestrict {T : ℝ} {f : ℝ → ℝ}
    (hf_meas : Measurable ((Icc 0 T).domRestrict f)) :
    Measurable ((Icc 0 T).indicator fun s ↦ if _ : s ∈ Icc 0 T then f s else 0) := by
  classical
  have hf' : Measurable (fun s ↦ if _ : s ∈ Icc 0 T then f s else 0) := fun E hE ↦ by
    have hpre : (fun s ↦ if _ : s ∈ Icc 0 T then f s else 0) ⁻¹' E =
        Subtype.val '' ((Icc 0 T).domRestrict f ⁻¹' E) ∪ (if 0 ∈ E then (Icc 0 T)ᶜ else ∅) := by
      ext s
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_image, Subtype.exists, Set.mem_Icc]
      by_cases hs : s ∈ Icc 0 T
      · by_cases h0 : 0 ∈ E <;> simp [hs, hs.1, hs.2, h0]
      · have hns : ¬(0 ≤ s ∧ s ≤ T) := hs
        by_cases h0 : 0 ∈ E <;> simp [hs, hns, h0]
    rw [hpre]
    exact ((MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.mpr
      (hf_meas hE)).union (by split_ifs <;> simp [measurableSet_Icc.compl])
  exact hf'.indicator measurableSet_Icc

private lemma cadlag_bounded_and_measurable_Icc {T : ℝ} (hT : 0 < T) {g : ℝ → ℝ}
    (hg_cadlag : IsCadlagOnIcc (fun u : I ↦ g ((u : ℝ) * T))) :
    (∃ C : ℝ, ∀ s ∈ Icc 0 T, |g s| ≤ C) ∧ Measurable ((Icc 0 T).domRestrict g) := by
  obtain ⟨B, hB⟩ := hg_cadlag.exists_abs_le
  have h_bdd : ∀ s ∈ Icc 0 T, |g s| ≤ B := fun s hs ↦ by
    let u : I := ⟨s / T, div_nonneg hs.1 hT.le, (div_le_one hT).mpr hs.2⟩
    have hu : g ((u : ℝ) * T) = g s := by
      dsimp only [u]; rw [div_mul_cancel₀ s hT.ne']
    simpa [hu] using hB u
  have h_meas : Measurable ((Icc 0 T).domRestrict g) := by
    let φ : I → ℝ := fun u ↦ g ((u : ℝ) * T)
    let rGrid : ℕ → ℕ → I := fun k j ↦
      ⟨min 1 (((j : ℝ) + 1) / ((k : ℝ) + 1)), le_min zero_le_one (by positivity), min_le_left _ _⟩
    let approx : ℕ → I → ℝ := fun k u ↦ φ (rGrid k ⌊((k + 1 : ℕ) : ℝ) * (u : ℝ)⌋₊)
    have h_approx_meas : ∀ k : ℕ, Measurable (approx k) := fun k ↦ by
      have hm_floor : Measurable (fun u : I ↦ ⌊((k + 1 : ℕ) : ℝ) * (u : ℝ)⌋₊) :=
        Nat.floor_mono.measurable.comp (measurable_const.mul measurable_subtype_coe)
      have heq : approx k = (fun j : ℕ ↦ φ (rGrid k j)) ∘
          (fun u : I ↦ ⌊((k + 1 : ℕ) : ℝ) * (u : ℝ)⌋₊) := rfl
      rw [heq]
      exact measurable_from_top.comp hm_floor
    have h_approx_lim : ∀ u : I, Tendsto (fun k ↦ approx k u) atTop (𝓝 (φ u)) := by
      intro u
      rcases eq_or_lt_of_le (unitInterval.le_one' (t := u)) with rfl | hu1
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
        have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hfl : ⌊((k + 1 : ℕ) : ℝ) * ((1 : I) : ℝ)⌋₊ = k + 1 := by
          have h1 : ((1 : I) : ℝ) = 1 := rfl
          rw [h1, mul_one, Nat.floor_natCast]
        have hgrid1 : rGrid k (k + 1) = 1 := by
          apply Subtype.ext
          dsimp only [rGrid]
          change min 1 ((((k + 1 : ℕ) : ℝ) + 1) / ((k : ℝ) + 1)) = 1
          rw [min_eq_left]
          rw [one_le_div hk, Nat.cast_add, Nat.cast_one]
          linarith
        dsimp only [approx]
        rw [hfl, hgrid1]
      · refine (hg_cadlag.tendsto_nhdsGT hu1).comp ?_
        have hu1' : (u : ℝ) < 1 := hu1
        have h_gt_event :
            ∀ᶠ k in atTop, u < rGrid k ⌊((k + 1 : ℕ) : ℝ) * (u : ℝ)⌋₊ := by
          refine Eventually.of_forall fun k ↦ ?_
          have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
          have h_lt_fl :
              ((k + 1 : ℕ) : ℝ) * (u : ℝ) < (⌊((k + 1 : ℕ) : ℝ) * (u : ℝ)⌋₊ : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have hu_lt_div : (u : ℝ) <
              ((⌊((k + 1 : ℕ) : ℝ) * (u : ℝ)⌋₊ : ℝ) + 1) / ((k : ℝ) + 1) := by
            rw [lt_div_iff₀ hk_pos]
            simpa [Nat.cast_add, Nat.cast_one, mul_comm] using h_lt_fl
          rw [← Subtype.coe_lt_coe]
          exact lt_min hu1' hu_lt_div
        have h_tendsto_top :
            Tendsto (fun k : ℕ ↦ rGrid k ⌊((k + 1 : ℕ) : ℝ) * (u : ℝ)⌋₊) atTop (𝓝 u) := by
          rw [tendsto_subtype_rng]
          have h_upper :
              Tendsto (fun k : ℕ ↦ (u : ℝ) + 1 / ((k : ℝ) + 1)) atTop (𝓝 (u : ℝ)) := by
            have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
              tendsto_one_div_add_atTop_nhds_zero_nat
            simpa only [add_zero] using (tendsto_const_nhds (x := (u : ℝ))).add h0
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper ?_ ?_
          · filter_upwards [h_gt_event] with k hk
            exact (Subtype.coe_lt_coe.mpr hk).le
          · filter_upwards with k
            have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            have hfl_le : (⌊((k + 1 : ℕ) : ℝ) * (u : ℝ)⌋₊ : ℝ) ≤
                ((k + 1 : ℕ) : ℝ) * (u : ℝ) :=
              Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) u.2.1)
            have hdiv_le : ((⌊((k + 1 : ℕ) : ℝ) * (u : ℝ)⌋₊ : ℝ) + 1) / ((k : ℝ) + 1) ≤
                (u : ℝ) + 1 / ((k : ℝ) + 1) := by
              rw [add_div, add_le_add_iff_right, div_le_iff₀ hk_pos]
              simpa [Nat.cast_add, Nat.cast_one, mul_comm] using hfl_le
            exact (min_le_right _ _).trans hdiv_le
        exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_tendsto_top h_gt_event
    have hφ_meas : Measurable φ := measurable_of_tendsto_metrizable h_approx_meas
      (tendsto_pi_nhds.mpr h_approx_lim)
    let ψ : Icc 0 T → I :=
      fun t ↦ ⟨t.1 / T, div_nonneg t.2.1 hT.le, (div_le_one hT).mpr t.2.2⟩
    have hψ_meas : Measurable ψ := Measurable.subtype_mk (measurable_subtype_coe.div_const T)
    have h_comp : (Icc 0 T).domRestrict g = φ ∘ ψ := by
      ext t
      dsimp only [Set.domRestrict, Function.comp_apply, φ, ψ]
      rw [div_mul_cancel₀ t.1 hT.ne']
    rw [h_comp]
    exact hφ_meas.comp hψ_meas
  exact ⟨⟨B, h_bdd⟩, h_meas⟩

private lemma discreteKernelMeasure_Icc_le_integral {K : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T))
    {n : ℕ} (hn : 0 < n) (t : ℝ) :
    (discreteKernelMeasure K T n).real (Icc 0 t) ≤ ∫ s in (0 : ℝ)..T, K s := by
  have h1 := setIntegral_Icc_discreteKernelMeasure hT hK_nonneg hn t (fun _ ↦ 1)
  simp only [mul_one, setIntegral_const, smul_eq_mul] at h1
  have h2 := (sum_kernelWeight_eq_integral hT hK_int hn le_rfl).symm
  rw [gridPt_self T hn.ne'] at h2
  rw [h1, h2]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j hj _ ↦
    kernelWeight_nonneg hT hK_nonneg hn (Finset.mem_range.mp hj)

private lemma discreteKernelMeasure_Icc_tendsto {K : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T))
    {n : ℕ → ℕ} (hn_pos : ∀ k, 0 < n k) (hn_atTop : Tendsto n atTop atTop)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    Tendsto (fun k ↦ (discreteKernelMeasure K T (n k)).real (Icc 0 t))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, K s)) := by
  have h_eq : ∀ k, (discreteKernelMeasure K T (n k)).real (Icc 0 t) =
      ∫ s in (0 : ℝ)..gridPt T (n k) (min (n k) (⌊(n k : ℝ) * t / T⌋₊ + 1)), K s := by
    intro k
    have h1 := setIntegral_Icc_discreteKernelMeasure hT.le hK_nonneg (hn_pos k) t (fun _ ↦ 1)
    simp only [mul_one, setIntegral_const, smul_eq_mul] at h1
    have hfilt : (Finset.range (n k)).filter (fun i ↦ gridPt T (n k) i ≤ t) =
        Finset.range (min (n k) (⌊(n k : ℝ) * t / T⌋₊ + 1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff,
        gridPt_le_iff_le_floor hT (hn_pos k) ht0]
      omega
    rw [h1, hfilt, sum_kernelWeight_eq_integral hT.le hK_int (hn_pos k) (min_le_left _ _)]
  simp_rw [h_eq]
  let b : ℕ → ℝ := fun k ↦ gridPt T (n k) (min (n k) (⌊(n k : ℝ) * t / T⌋₊ + 1))
  have hb_ge : ∀ k, t ≤ b k := by
    intro k
    dsimp only [b]
    rcases le_or_gt (n k) (⌊(n k : ℝ) * t / T⌋₊ + 1) with hle | hgt
    · rw [min_eq_left hle, gridPt_self T (hn_pos k).ne']; exact htT
    · rw [min_eq_right hgt.le, gridPt_def]
      have h1 : (n k : ℝ) * t / T < (⌊(n k : ℝ) * t / T⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 := mul_lt_mul_of_pos_right h1 hT
      have h3 : t < ((⌊(n k : ℝ) * t / T⌋₊ + 1 : ℕ) : ℝ) * T / (n k : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one, lt_div_iff₀ (Nat.cast_pos.mpr (hn_pos k))]
        nlinarith [div_mul_cancel₀ ((n k : ℝ) * t) hT.ne']
      exact h3.le
  have hb_le : ∀ k, b k ≤ min T (t + T / (n k : ℝ)) := by
    intro k
    refine le_min (gridPt_le_T hT.le (hn_pos k) (min_le_left _ _)) ?_
    dsimp only [b]
    calc gridPt T (n k) (min (n k) (⌊(n k : ℝ) * t / T⌋₊ + 1))
        ≤ gridPt T (n k) (⌊(n k : ℝ) * t / T⌋₊ + 1) :=
          gridPt_mono hT.le (n k) (min_le_right _ _)
      _ = (⌊(n k : ℝ) * t / T⌋₊ : ℝ) * T / (n k : ℝ) + T / (n k : ℝ) := by
          simp only [gridPt_def, Nat.cast_add, Nat.cast_one]; ring
      _ ≤ t + T / (n k : ℝ) := by
          gcongr
          rw [div_le_iff₀ (Nat.cast_pos.mpr (hn_pos k)), mul_comm]
          have hfl : (⌊(n k : ℝ) * t / T⌋₊ : ℝ) ≤ (n k : ℝ) * t / T :=
            Nat.floor_le (by positivity)
          nlinarith [mul_le_mul_of_nonneg_left hfl hT.le, div_mul_cancel₀ ((n k : ℝ) * t) hT.ne']
  have hb_lim : Tendsto b atTop (𝓝 t) := by
    have h_upper : Tendsto (fun k ↦ t + T / (n k : ℝ)) atTop (𝓝 t) := by
      have hdiv : Tendsto (fun k ↦ T / (n k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn_atTop)
      simpa using tendsto_const_nhds.add hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper hb_ge fun k ↦
      (hb_le k).trans (min_le_right _ _)
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  let G : ℕ → ℝ → ℝ := fun k s ↦ (Ioc 0 (b k)).indicator K s
  have hG_meas : ∀ k, AEStronglyMeasurable (G k) μ := fun k ↦
    hK_int.aestronglyMeasurable.indicator measurableSet_Ioc
  have hG_bound : ∀ k, ∀ᵐ s ∂μ, ‖G k s‖ ≤ ‖K s‖ := fun k ↦
    ae_of_all _ fun s ↦ norm_indicator_le_norm_self K s
  have hae_ne : ∀ᵐ s ∂μ, s ≠ t :=
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton t))
  have hG_lim : ∀ᵐ s ∂μ, Tendsto (fun k ↦ G k s) atTop (𝓝 ((Ioc 0 t).indicator K s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_ne] with s hs hst_ne
    by_cases hs0 : 0 < s
    · rcases lt_or_gt_of_ne hst_ne with hlt | hgt
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
        have hmem1 : s ∈ Ioc 0 (b k) := ⟨hs0, hlt.le.trans (hb_ge k)⟩
        have hmem2 : s ∈ Ioc 0 t := ⟨hs0, hlt.le⟩
        simp [G, hmem1, hmem2]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [hb_lim.eventually (gt_mem_nhds hgt)] with k hk
        have hnot1 : s ∉ Ioc 0 (b k) := fun h ↦ (h.2.trans_lt hk).false
        have hnot2 : s ∉ Ioc 0 t := fun h ↦ (h.2.trans_lt hgt).false
        simp [G, hnot1, hnot2]
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
      have hnot1 : s ∉ Ioc 0 (b k) := fun h ↦ hs0 h.1
      have hnot2 : s ∉ Ioc 0 t := fun h ↦ hs0 h.1
      simp [G, hnot1, hnot2]
  have hdct := tendsto_integral_of_dominated_convergence (fun s ↦ ‖K s‖)
    hG_meas hK_int.norm hG_bound hG_lim
  refine hdct.congr' (Eventually.of_forall fun k ↦ ?_) |>.trans_eq ?_
  · have hb_mem : b k ∈ Icc 0 T :=
      ⟨ht0.trans (hb_ge k), (hb_le k).trans (min_le_left _ _)⟩
    have hsub : Ioc 0 (b k) ⊆ Icc 0 T := fun s hs ↦ ⟨hs.1.le, hs.2.trans hb_mem.2⟩
    dsimp only [μ, G]
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left hsub, intervalIntegral.integral_of_le hb_mem.1]
  · have hsub : Ioc 0 t ⊆ Icc 0 T := fun s hs ↦ ⟨hs.1.le, hs.2.trans htT⟩
    dsimp only [μ]
    rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left hsub, intervalIntegral.integral_of_le ht0]

private lemma integrableOn_sub_mul_Ioc {T C : ℝ} {K f : ℝ → ℝ}
    (hK : IntegrableOn K (Ioc 0 T))
    (hf_meas : Measurable ((Icc 0 T).domRestrict f)) (hf_bdd : ∀ s ∈ Icc 0 T, |f s| ≤ C)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    IntegrableOn (fun s ↦ K (t - s)) (Ioc 0 t) ∧
      IntegrableOn (fun s ↦ K (t - s) * f s) (Ioc 0 t) := by
  have hsub_int : IntegrableOn (fun s ↦ K (t - s)) (Ioc 0 t) := by
    have hcomp := ((Measure.measurePreserving_sub_left volume t).integrable_comp_emb
      (MeasurableEquiv.subLeft t).measurableEmbedding).mpr
      ((integrable_indicator_iff measurableSet_Ioc).mpr (hK.mono_set (Ioc_subset_Ioc_right ht.2)))
    refine (integrable_indicator_iff measurableSet_Ioc).mp (hcomp.congr ?_)
    have h0 : ({0, t} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact (Set.toFinite ({0, t} : Set ℝ)).measure_zero volume
    filter_upwards [h0] with s hs
    have hst : s ≠ t := fun h ↦ hs (by simp [h])
    have hs0 : s ≠ 0 := fun h ↦ hs (by simp [h])
    by_cases h1 : s ∈ Ioc 0 t
    · have h2 : t - s ∈ Ioc 0 t := ⟨sub_pos.mpr (lt_of_le_of_ne h1.2 hst), sub_le_self t h1.1.le⟩
      simp [indicator_of_mem h1, indicator_of_mem h2]
    · have h2 : t - s ∉ Ioc 0 t := fun h2 ↦
        h1 ⟨lt_of_le_of_ne (by linarith [h2.2]) hs0.symm, by linarith [h2.1]⟩
      simp [indicator_of_notMem h1, indicator_of_notMem h2]
  let fm : ℝ → ℝ := (Icc 0 T).indicator fun s ↦ if _ : s ∈ Icc 0 T then f s else 0
  have hfm_meas : Measurable fm := measurable_indicator_Icc_of_domRestrict hf_meas
  have hfm_bdd : ∀ᵐ s ∂volume.restrict (Ioc 0 t), ‖fm s‖ ≤ max C 0 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      have hm : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
      simp only [fm, indicator_of_mem hm, hm, ↓reduceDIte, Real.norm_eq_abs]
      exact (hf_bdd s hm).trans (le_max_left C 0)
  have hmul' : IntegrableOn (fun s ↦ fm s * K (t - s)) (Ioc 0 t) :=
    hsub_int.bdd_mul hfm_meas.aestronglyMeasurable hfm_bdd
  refine ⟨hsub_int, hmul'.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc⟩
  have hm : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
  simp only [fm, indicator_of_mem hm, hm, ↓reduceDIte]; ring

private lemma integrable_kernelConv_of_bounded {K f : ℝ → ℝ} {T Cf : ℝ}
    (hK_int : IntegrableOn K (Icc 0 T)) (hf_meas : Measurable ((Icc 0 T).domRestrict f))
    (hf_bdd : ∀ s ∈ Icc 0 T, |f s| ≤ Cf) :
    IntegrableOn (fun t ↦ ∫ s in (0 : ℝ)..t, K (t - s) * f s) (Icc 0 T) := by
  let K₀ : ℝ → ℝ := (Icc 0 T).indicator K
  let f₀ : ℝ → ℝ := (Icc 0 T).indicator fun s ↦ if _ : s ∈ Icc 0 T then f s else 0
  have hK₀ : Integrable K₀ volume := (integrable_indicator_iff measurableSet_Icc).mpr hK_int
  have hf₀_meas : Measurable f₀ := measurable_indicator_Icc_of_domRestrict hf_meas
  have hf₀_int : Integrable f₀ volume := by
    refine (integrable_indicator_iff measurableSet_Icc).mpr ?_
    refine (IntegrableOn.of_bound measure_Icc_lt_top hf₀_meas.aestronglyMeasurable
      (max Cf 0) ?_).congr_fun (fun s hs ↦ ?_) measurableSet_Icc
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      simp only [f₀, indicator_of_mem hs, hs, ↓reduceDIte, Real.norm_eq_abs]
      exact (hf_bdd s hs).trans (le_max_left _ _)
    · simp only [f₀, indicator_of_mem hs]
  have hprod : Integrable (fun p : ℝ × ℝ ↦ K₀ p.1 * f₀ p.2) (volume.prod volume) :=
    hK₀.mul_prod hf₀_int
  let Δ : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 < p.2 ∧ p.1 + p.2 ≤ T}
  have hΔm : MeasurableSet Δ :=
    (measurableSet_le measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
  let F : ℝ × ℝ → ℝ := Δ.indicator fun q ↦ K₀ q.1 * f₀ q.2
  have hF : Integrable F (volume.prod volume) := hprod.indicator hΔm
  let Φ : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    { toFun := fun p ↦ (p.1 + p.2, p.2), invFun := fun q ↦ (q.1 - q.2, q.2)
      left_inv := fun p ↦ by ext <;> simp, right_inv := fun q ↦ by ext <;> simp
      measurable_toFun := (measurable_fst.add measurable_snd).prodMk measurable_snd
      measurable_invFun := (measurable_fst.sub measurable_snd).prodMk measurable_snd }
  have hmp : MeasurePreserving Φ (volume.prod volume) (volume.prod volume) := by
    refine ⟨Φ.measurable, Measure.ext_of_lintegral _ fun g hg ↦ ?_⟩
    rw [lintegral_map hg Φ.measurable]
    change ∫⁻ p : ℝ × ℝ, (g ∘ Φ) p ∂volume.prod volume = ∫⁻ q : ℝ × ℝ, g q ∂volume.prod volume
    rw [lintegral_prod_symm _ (hg.comp Φ.measurable).aemeasurable,
      lintegral_prod_symm _ hg.aemeasurable]
    exact lintegral_congr fun y ↦ by
      simpa [Φ] using MeasureTheory.lintegral_add_right_eq_self (μ := volume) (fun x ↦ g (x, y)) y
  let G : ℝ × ℝ → ℝ := fun q ↦ F (q.1 - q.2, q.2)
  have hG : Integrable G (volume.prod volume) :=
    (hmp.symm.integrable_comp_emb Φ.symm.measurableEmbedding).mpr hF
  have hG_eq : ∀ q : ℝ × ℝ, G q = (Icc 0 T).indicator
      (fun t ↦ (Ioc 0 t).indicator (fun s ↦ K (t - s) * f s) q.2) q.1 := by
    rintro ⟨t, s⟩
    dsimp only [G, F, Δ, K₀, f₀]
    by_cases ht : t ∈ Icc 0 T
    · rw [indicator_of_mem ht]
      by_cases hs : s ∈ Ioc 0 t
      · have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
        have htsT : t - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1.le).trans ht.2⟩
        have hmem : (t - s, s) ∈ Δ := ⟨sub_nonneg.mpr hs.2, hs.1, by linarith [ht.2]⟩
        rw [indicator_of_mem hs, indicator_of_mem hmem, indicator_of_mem htsT,
          indicator_of_mem hsT]
        simp [hsT]
      · have hnot : (t - s, s) ∉ Δ := fun ⟨h1, h2, h3⟩ ↦ hs ⟨h2, by linarith⟩
        rw [indicator_of_notMem hs, indicator_of_notMem hnot]
    · have hnot : (t - s, s) ∉ Δ := fun ⟨h1, h2, h3⟩ ↦ ht ⟨by linarith, by linarith⟩
      rw [indicator_of_notMem ht, indicator_of_notMem hnot]
  have hG_swap : Integrable (fun q : ℝ × ℝ ↦ (Icc 0 T).indicator
      (fun t ↦ (Ioc 0 t).indicator (fun s ↦ K (t - s) * f s) q.2) q.1) (volume.prod volume) :=
    hG.congr (ae_of_all _ hG_eq)
  have h_prod_int := hG_swap.integral_prod_left
  refine (integrable_indicator_iff measurableSet_Icc).mp ?_
  refine h_prod_int.congr (ae_of_all _ fun t ↦ ?_)
  by_cases ht : t ∈ Icc 0 T
  · simp only [indicator_of_mem ht, integral_indicator measurableSet_Ioc,
      intervalIntegral.integral_of_le ht.1]
  · simp [indicator_of_notMem ht]

private lemma continuousOn_kernelConv_of_bounded {K f : ℝ → ℝ} {T Cf : ℝ} (hT : 0 ≤ T)
    (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T))
    (hf_meas : Measurable ((Icc 0 T).domRestrict f)) (hf_bdd : ∀ s ∈ Icc 0 T, |f s| ≤ Cf) :
    ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, K (t - s) * f s) (Icc 0 T) := by
  let I_cont : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, K (t - s) * f s
  have h_diff_le : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T →
      |I_cont t - I_cont s| ≤ max Cf 0 *
        ((∫ r in (0 : ℝ)..(T - (t - s)), |K (r + (t - s)) - K r|) +
          ∫ r in (0 : ℝ)..(t - s), K r) := by
    intro s t hs0 hst htT
    have ht0 : 0 ≤ t := hs0.trans hst
    have ht_ii : IntervalIntegrable (fun r ↦ K (t - r) * f r) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mpr
        (integrableOn_sub_mul_Ioc (hK_int.mono_set Ioc_subset_Icc_self) hf_meas hf_bdd
          ⟨ht0, htT⟩).2
    have hs_ii : IntervalIntegrable (fun r ↦ K (s - r) * f r) volume 0 s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hs0).mpr
        (integrableOn_sub_mul_Ioc (hK_int.mono_set Ioc_subset_Icc_self) hf_meas hf_bdd
          ⟨hs0, hst.trans htT⟩).2
    have hts_ii : IntervalIntegrable (fun r ↦ K (t - r) * f r) volume 0 s :=
      ht_ii.mono_set (by rw [uIcc_of_le hs0, uIcc_of_le ht0]; exact Icc_subset_Icc_right hst)
    have hst_ii : IntervalIntegrable (fun r ↦ K (t - r) * f r) volume s t :=
      ht_ii.mono_set (by rw [uIcc_of_le hst, uIcc_of_le ht0]; exact Icc_subset_Icc_left hs0)
    have h_split : I_cont t - I_cont s =
        (∫ r in (0 : ℝ)..s, (K (t - r) - K (s - r)) * f r) +
          ∫ r in s..t, K (t - r) * f r := by
      dsimp only [I_cont]
      rw [← intervalIntegral.integral_add_adjacent_intervals hts_ii hst_ii]
      have hsub : (∫ r in (0 : ℝ)..s, K (t - r) * f r) - ∫ r in (0 : ℝ)..s, K (s - r) * f r =
          ∫ r in (0 : ℝ)..s, (K (t - r) - K (s - r)) * f r := by
        rw [← intervalIntegral.integral_sub hts_ii hs_ii]
        refine intervalIntegral.integral_congr fun r _ ↦ by ring
      linarith
    have h_part1 : |∫ r in (0 : ℝ)..s, (K (t - r) - K (s - r)) * f r| ≤
        max Cf 0 * ∫ r in (0 : ℝ)..(T - (t - s)), |K (r + (t - s)) - K r| := by
      have hle_abs : |∫ r in (0 : ℝ)..s, (K (t - r) - K (s - r)) * f r| ≤
          ∫ r in (0 : ℝ)..s, |(K (t - r) - K (s - r)) * f r| :=
        intervalIntegral.abs_integral_le_integral_abs hs0
      have h_pt : ∀ r ∈ Icc 0 s, |(K (t - r) - K (s - r)) * f r| ≤
          max Cf 0 * |K (t - r) - K (s - r)| := fun r hr ↦ by
        have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans (hst.trans htT)⟩
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hf_bdd r hrT).trans (le_max_left _ _)) (abs_nonneg _)
      have h_sub_K : IntervalIntegrable (fun r ↦ |K (t - r) - K (s - r)|) volume 0 s := by
        have hKt : IntervalIntegrable (fun r ↦ K (t - r)) volume 0 s :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hs0).mpr
            ((integrableOn_sub_mul_Ioc (hK_int.mono_set Ioc_subset_Icc_self) hf_meas hf_bdd
              ⟨ht0, htT⟩).1.mono_set (Ioc_subset_Ioc_right hst))
        have hKs : IntervalIntegrable (fun r ↦ K (s - r)) volume 0 s :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hs0).mpr
            (integrableOn_sub_mul_Ioc (hK_int.mono_set Ioc_subset_Icc_self) hf_meas hf_bdd
              ⟨hs0, hst.trans htT⟩).1
        exact (hKt.sub hKs).norm
      have h_int_mono : ∫ r in (0 : ℝ)..s, |(K (t - r) - K (s - r)) * f r| ≤
          max Cf 0 * ∫ r in (0 : ℝ)..s, |K (t - r) - K (s - r)| := by
        rw [← intervalIntegral.integral_const_mul]
        have hprod_ii : IntervalIntegrable (fun r ↦ (K (t - r) - K (s - r)) * f r) volume 0 s :=
          (hts_ii.sub hs_ii).congr (fun r _ ↦ by simp [sub_mul])
        exact intervalIntegral.integral_mono_on hs0 hprod_ii.norm (h_sub_K.const_mul _) h_pt
      have h_cov : ∫ r in (0 : ℝ)..s, |K (t - r) - K (s - r)| =
          ∫ u in (0 : ℝ)..s, |K (u + (t - s)) - K u| := by
        have h := intervalIntegral.integral_comp_sub_left
          (fun u ↦ |K (u + (t - s)) - K u|) s (a := 0) (b := s)
        have h_rw : (fun u : ℝ ↦ |K (s - u + (t - s)) - K (s - u)|) =
            fun u ↦ |K (t - u) - K (s - u)| := by
          ext u; congr 3; ring
        rw [h_rw] at h
        simpa [sub_self, sub_zero] using h
      have h_ext : ∫ u in (0 : ℝ)..s, |K (u + (t - s)) - K u| ≤
          ∫ u in (0 : ℝ)..(T - (t - s)), |K (u + (t - s)) - K u| := by
        rw [intervalIntegral.integral_of_le hs0,
          intervalIntegral.integral_of_le (sub_nonneg.mpr (by linarith))]
        have h_diff_ii :
            IntegrableOn (fun u ↦ |K (u + (t - s)) - K u|) (Ioc 0 (T - (t - s))) := by
          have hsh := ((measurePreserving_add_right volume (t - s)).integrable_comp_emb
            (MeasurableEquiv.addRight (t - s)).measurableEmbedding).mpr
            ((integrable_indicator_iff measurableSet_Ioc).mpr
              (hK_int.mono_set Ioc_subset_Icc_self))
          have hsh_norm : Integrable (fun x : ℝ ↦
              ‖(Ioc 0 T).indicator K (x + (t - s))‖) volume := hsh.norm
          have hsh' : IntegrableOn (fun u ↦ K (u + (t - s))) (Ioc 0 (T - (t - s))) := by
            refine (integrable_indicator_iff measurableSet_Ioc).mp ?_
            refine Integrable.mono' hsh_norm ?_ ?_
            · have hm1 : AEStronglyMeasurable
                  (fun u : ℝ ↦ (Ioc 0 T).indicator K (u + (t - s))) volume :=
                (((integrable_indicator_iff measurableSet_Ioc).mpr
                  (hK_int.mono_set Ioc_subset_Icc_self)).comp_add_right
                    (t - s)).aestronglyMeasurable
              refine (hm1.indicator (measurableSet_Ioc (a := 0) (b := T - (t - s)))).congr ?_
              filter_upwards with u
              by_cases hu : u ∈ Ioc 0 (T - (t - s))
              · have hu' : u + (t - s) ∈ Ioc 0 T := ⟨by linarith [hu.1], by linarith [hu.2]⟩
                simp [indicator_of_mem hu, indicator_of_mem hu']
              · simp [indicator_of_notMem hu]
            · filter_upwards with u
              by_cases hu : u ∈ Ioc 0 (T - (t - s))
              · have hu' : u + (t - s) ∈ Ioc 0 T := ⟨by linarith [hu.1], by linarith [hu.2]⟩
                simp [indicator_of_mem hu, indicator_of_mem hu']
              · simp [indicator_of_notMem hu]
          exact (hsh'.sub (hK_int.mono_set (Ioc_subset_Icc_self.trans'
            (Ioc_subset_Ioc_right (sub_le_self T (sub_nonneg.mpr hst)))))).norm
        exact setIntegral_mono_set h_diff_ii (ae_of_all _ fun _ ↦ abs_nonneg _)
          (Ioc_subset_Ioc_right (by linarith)).eventuallySubset
      exact hle_abs.trans (h_int_mono.trans
        (mul_le_mul_of_nonneg_left (h_cov.symm ▸ h_ext) (le_max_right _ _)))
    have h_part2 : |∫ r in s..t, K (t - r) * f r| ≤
        max Cf 0 * ∫ r in (0 : ℝ)..(t - s), K r := by
      have hle_abs : |∫ r in s..t, K (t - r) * f r| ≤
          ∫ r in s..t, |K (t - r) * f r| :=
        intervalIntegral.abs_integral_le_integral_abs hst
      have h_int_mono : ∫ r in s..t, |K (t - r) * f r| ≤
          max Cf 0 * ∫ r in s..t, K (t - r) := by
        rw [← intervalIntegral.integral_const_mul]
        have hKt_st : IntervalIntegrable (fun r ↦ K (t - r)) volume s t :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
            ((integrableOn_sub_mul_Ioc (hK_int.mono_set Ioc_subset_Icc_self) hf_meas hf_bdd
              ⟨ht0, htT⟩).1.mono_set (Ioc_subset_Ioc_left hs0))
        refine intervalIntegral.integral_mono_on hst hst_ii.norm (hKt_st.const_mul _)
          fun r hr ↦ ?_
        have hrT : r ∈ Icc 0 T := ⟨hs0.trans hr.1, hr.2.trans htT⟩
        have htrT : t - r ∈ Icc 0 T :=
          ⟨sub_nonneg.mpr hr.2, (sub_le_self t (hs0.trans hr.1)).trans htT⟩
        rw [abs_mul, abs_of_nonneg (hK_nonneg (t - r) htrT), mul_comm]
        exact mul_le_mul_of_nonneg_right ((hf_bdd r hrT).trans (le_max_left _ _))
          (hK_nonneg (t - r) htrT)
      have h_cov : ∫ r in s..t, K (t - r) = ∫ u in (0 : ℝ)..(t - s), K u := by
        have h := intervalIntegral.integral_comp_sub_left K t (a := s) (b := t)
        simp only [sub_self] at h
        exact h
      rw [h_cov] at h_int_mono
      exact hle_abs.trans h_int_mono
    have h_comb : |I_cont t - I_cont s| ≤
        max Cf 0 * (∫ r in (0 : ℝ)..(T - (t - s)), |K (r + (t - s)) - K r|) +
          max Cf 0 * ∫ r in (0 : ℝ)..(t - s), K r := by
      rw [h_split]
      exact (abs_add_le _ _).trans (add_le_add h_part1 h_part2)
    have h_eq :
        max Cf 0 * (∫ r in (0 : ℝ)..(T - (t - s)), |K (r + (t - s)) - K r|) +
          max Cf 0 * ∫ r in (0 : ℝ)..(t - s), K r =
        max Cf 0 * ((∫ r in (0 : ℝ)..(T - (t - s)), |K (r + (t - s)) - K r|) +
          ∫ r in (0 : ℝ)..(t - s), K r) := by ring
    exact h_comb.trans_eq h_eq
  let Φ : ℝ → ℝ := fun δ ↦ max Cf 0 *
    (l1TranslationModulus K T δ + ∫ r in (0 : ℝ)..min T (max 0 δ), K r)
  have hΦ_lim : Tendsto Φ (𝓝[>] 0) (𝓝 0) := by
    have h_int_lim :
        Tendsto (fun δ : ℝ ↦ ∫ r in (0 : ℝ)..min T (max 0 δ), K r) (𝓝[>] 0) (𝓝 0) := by
      have h_eq : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          ∫ r in (0 : ℝ)..min T (max 0 δ), K r =
            ∫ r in Ioc 0 (min T δ), K r := by
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        have hδ0 : 0 ≤ δ := hδ.le
        rw [max_eq_right hδ0, intervalIntegral.integral_of_le (le_min hT hδ0)]
      refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
      let μ : Measure ℝ := volume.restrict (Icc 0 T)
      let G : ℝ → ℝ → ℝ := fun δ r ↦ (Ioc 0 (min T δ)).indicator K r
      have h_tend : Tendsto (fun δ : ℝ ↦ ∫ r, G δ r ∂μ) (𝓝[>] 0) (𝓝 (∫ r, (0 : ℝ) ∂μ)) := by
        refine tendsto_integral_filter_of_dominated_convergence (fun r ↦ ‖K r‖)
          (Eventually.of_forall fun δ ↦ hK_int.aestronglyMeasurable.indicator measurableSet_Ioc)
          (Eventually.of_forall fun δ ↦ ae_of_all _ fun r ↦ norm_indicator_le_norm_self K r)
          hK_int.norm ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        by_cases hr0 : 0 < r
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hr0)] with δ hδ
          have hnot : r ∉ Ioc 0 (min T δ) := fun h ↦ not_le_of_gt hδ (h.2.trans (min_le_right _ _))
          simp [G, hnot]
        · refine tendsto_const_nhds.congr' (Eventually.of_forall fun δ ↦ ?_)
          have hnot : r ∉ Ioc 0 (min T δ) := fun h ↦ hr0 h.1
          simp [G, hnot]
      rw [integral_zero] at h_tend
      refine h_tend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hsub : Ioc 0 (min T δ) ⊆ Icc 0 T := fun r hr ↦ ⟨hr.1.le, hr.2.trans (min_le_left _ _)⟩
      dsimp only [μ, G]
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_self_of_subset_left hsub]
    have h_sum := (tendsto_l1TranslationModulus_nhdsGT_zero hK_int).add h_int_lim
    simpa [Φ] using tendsto_const_nhds.mul h_sum
  rw [Metric.continuousOn_iff]
  intro t ht ε hε
  rcases Metric.tendsto_nhdsWithin_nhds.mp hΦ_lim ε hε with ⟨δ, hδ, hδ_lt⟩
  refine ⟨δ / 2, half_pos hδ, fun s hs hst ↦ ?_⟩
  have hΦ_val : Φ (δ / 2) < ε := by
    have h1 := hδ_lt (half_pos hδ) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)
    have hnn : 0 ≤ Φ (δ / 2) := by
      refine mul_nonneg (le_max_right _ _) (add_nonneg
        (l1TranslationModulus_nonneg hK_int (half_pos hδ).le) ?_)
      exact intervalIntegral.integral_nonneg (le_min hT (le_max_left _ _)) fun r hr ↦
        hK_nonneg r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
  have hst_abs : |t - s| < δ / 2 := by simpa [Real.dist_eq, abs_sub_comm] using hst
  rcases le_total s t with hle | hle
  · have hdiff := h_diff_le hs.1 hle ht.2
    have h_mod : ∫ r in (0 : ℝ)..(T - (t - s)), |K (r + (t - s)) - K r| ≤
        l1TranslationModulus K T (δ / 2) :=
      le_l1TranslationModulus hK_int (sub_nonneg.mpr hle)
        (by linarith [(abs_lt.mp hst_abs).2])
    have h_tail : ∫ r in (0 : ℝ)..(t - s), K r ≤
        ∫ r in (0 : ℝ)..min T (max 0 (δ / 2)), K r := by
      have hts_le_min : t - s ≤ min T (max 0 (δ / 2)) :=
        le_min (by linarith [hs.1, ht.2]) (le_max_of_le_right (by linarith [(abs_lt.mp hst_abs).2]))
      rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hle),
        intervalIntegral.integral_of_le (le_min hT (le_max_left _ _))]
      refine setIntegral_mono_set (hK_int.mono_set (Ioc_subset_Icc_self.trans'
        (Ioc_subset_Ioc_right (min_le_left _ _)))) ?_
        (Ioc_subset_Ioc_right hts_le_min).eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hK_nonneg r ⟨hr.1.le, hr.2.trans (min_le_left _ _)⟩
    have h_bound : |I_cont t - I_cont s| ≤ Φ (δ / 2) :=
      hdiff.trans (mul_le_mul_of_nonneg_left (add_le_add h_mod h_tail) (le_max_right _ _))
    rw [Real.dist_eq, abs_sub_comm]
    exact h_bound.trans_lt hΦ_val
  · have hdiff := h_diff_le ht.1 hle hs.2
    have h_mod : ∫ r in (0 : ℝ)..(T - (s - t)), |K (r + (s - t)) - K r| ≤
        l1TranslationModulus K T (δ / 2) :=
      le_l1TranslationModulus hK_int (sub_nonneg.mpr hle)
        (by linarith [(abs_lt.mp hst_abs).1])
    have h_tail : ∫ r in (0 : ℝ)..(s - t), K r ≤
        ∫ r in (0 : ℝ)..min T (max 0 (δ / 2)), K r := by
      have hst_le_min : s - t ≤ min T (max 0 (δ / 2)) :=
        le_min (by linarith [ht.1, hs.2]) (le_max_of_le_right (by linarith [(abs_lt.mp hst_abs).1]))
      rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hle),
        intervalIntegral.integral_of_le (le_min hT (le_max_left _ _))]
      refine setIntegral_mono_set (hK_int.mono_set (Ioc_subset_Icc_self.trans'
        (Ioc_subset_Ioc_right (min_le_left _ _)))) ?_
        (Ioc_subset_Ioc_right hst_le_min).eventuallySubset
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hK_nonneg r ⟨hr.1.le, hr.2.trans (min_le_left _ _)⟩
    have h_bound : |I_cont s - I_cont t| ≤ Φ (δ / 2) :=
      hdiff.trans (mul_le_mul_of_nonneg_left (add_le_add h_mod h_tail) (le_max_right _ _))
    rw [Real.dist_eq]
    exact h_bound.trans_lt hΦ_val

private lemma boundedVariationOn_ext_Icc {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf_bv : BoundedVariationOn f (Icc 0 T)) :
    BoundedVariationOn (fun s ↦ if s < 0 then f 0 else if s ≤ T then f s else f T) univ := by
  let f₀ : ℝ → ℝ := fun s ↦ if s < 0 then f 0 else if s ≤ T then f s else f T
  have h_l : BoundedVariationOn f₀ (Iic 0) := by
    have h0 : eVariationOn f₀ (Iic 0) = 0 :=
        eVariationOn.constant_on fun y ⟨s, hs, hy⟩ z ⟨u, hu, hz⟩ ↦ by
      have hs0 : f₀ s = f 0 := by
        rcases eq_or_lt_of_le hs with rfl | hlt
        · simp [f₀, hT]
        · simp [f₀, hlt]
      have hu0 : f₀ u = f 0 := by
        rcases eq_or_lt_of_le hu with rfl | hlt
        · simp [f₀, hT]
        · simp [f₀, hlt]
      rw [← hy, ← hz, hs0, hu0]
    change eVariationOn f₀ (Iic 0) ≠ ⊤
    simp [h0]
  have h_m : BoundedVariationOn f₀ (Icc 0 T) := by
    rw [BoundedVariationOn, eVariationOn.eq_of_eqOn (f := f₀) (f' := f)
      fun s hs ↦ by simp [f₀, hs.1.not_gt, hs.2]]
    exact hf_bv
  have h_r : BoundedVariationOn f₀ (Ici T) := by
    have h0 : eVariationOn f₀ (Ici T) = 0 :=
        eVariationOn.constant_on fun y ⟨s, hs, hy⟩ z ⟨u, hu, hz⟩ ↦ by
      have hsT : f₀ s = f T := by
        rcases eq_or_lt_of_le hs with rfl | hgt
        · simp [f₀, hT.not_gt]
        · simp [f₀, (hT.trans_lt hgt).not_gt, hgt.not_ge]
      have huT : f₀ u = f T := by
        rcases eq_or_lt_of_le hu with rfl | hgt
        · simp [f₀, hT.not_gt]
        · simp [f₀, (hT.trans_lt hgt).not_gt, hgt.not_ge]
      rw [← hy, ← hz, hsT, huT]
    change eVariationOn f₀ (Ici T) ≠ ⊤
    simp [h0]
  have h_le : BoundedVariationOn f₀ (Iic T) := by
    rw [BoundedVariationOn, ← Iic_union_Icc_eq_Iic hT,
      eVariationOn.union f₀ isGreatest_Iic (isLeast_Icc hT)]
    exact ENNReal.add_ne_top.mpr ⟨h_l, h_m⟩
  rw [BoundedVariationOn, ← Iic_union_Ici, eVariationOn.union f₀ isGreatest_Iic isLeast_Ici]
  exact ENNReal.add_ne_top.mpr ⟨h_le, h_r⟩

private lemma measurable_domRestrict_of_bv {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf_bv : BoundedVariationOn f (Icc 0 T)) :
    Measurable ((Icc 0 T).domRestrict f) := by
  let f₀ : ℝ → ℝ := fun s ↦ if s < 0 then f 0 else if s ≤ T then f s else f T
  have hf₀_bv : BoundedVariationOn f₀ univ := boundedVariationOn_ext_Icc hT hf_bv
  have h_eq : (Icc 0 T).domRestrict f = f₀ ∘ (Subtype.val : Icc 0 T → ℝ) := by
    ext ⟨s, hs⟩
    simp [Set.domRestrict, f₀, hs.1.not_gt, hs.2]
  rw [h_eq]
  exact hf₀_bv.measurable.comp measurable_subtype_coe

private lemma setIntegral_discreteKernelMeasure_bv_sub_tendsto {K : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T))
    {f : ℝ → ℝ} (hf_rc : ∀ t ∈ Ico 0 T, ContinuousWithinAt f (Ici t) t)
    (hf_bv : BoundedVariationOn f (Icc 0 T))
    {n : ℕ → ℕ} (hn_pos : ∀ k, 0 < n k) (hn_atTop : Tendsto n atTop atTop)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    Tendsto (fun k ↦ ∫ s in Icc 0 t, f (t - s) ∂(discreteKernelMeasure K T (n k)))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, K s * f (t - s))) := by
  let f₀ : ℝ → ℝ := fun s ↦ if s < 0 then f 0 else if s ≤ T then f s else f T
  have hf₀_bv : BoundedVariationOn f₀ univ := boundedVariationOn_ext_Icc hT.le hf_bv
  have hf₀_rc : ∀ x : ℝ, ContinuousWithinAt f₀ (Ici x) x := by
    intro x
    rcases lt_trichotomy x 0 with hx0 | rfl | hx0
    · have hev : f₀ =ᶠ[𝓝[Ici x] x] fun _ ↦ f 0 := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx0)] with y hy
        simp [f₀, mem_Iio.mp hy]
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [f₀, hx0])
    · refine ((hf_rc 0 ⟨le_rfl, hT⟩).congr_of_eventuallyEq ?_
        (by simp [f₀, hT.le])).mono_left le_rfl
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hT)] with y hy0 hyT
      simp [f₀, (mem_Ici.mp hy0).not_gt, (mem_Iio.mp hyT).le]
    · rcases lt_trichotomy x T with hxT | hx_eq | hxT
      · refine ((hf_rc x ⟨hx0.le, hxT⟩).congr_of_eventuallyEq ?_
          (by simp [f₀, hx0.not_gt, hxT.le])).mono_left le_rfl
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hxT)] with y hyx hyT
        have hy0 : 0 ≤ y := hx0.le.trans (mem_Ici.mp hyx)
        simp [f₀, hy0.not_gt, (mem_Iio.mp hyT).le]
      · subst hx_eq
        have hev : f₀ =ᶠ[𝓝[Ici x] x] fun _ ↦ f x := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          rcases eq_or_lt_of_le (mem_Ici.mp hy) with rfl | hgt
          · simp [f₀, hT.not_gt]
          · simp [f₀, (hT.trans hgt).not_gt, hgt.not_ge]
        exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [f₀, hT.not_gt])
      · have hev : f₀ =ᶠ[𝓝[Ici x] x] fun _ ↦ f T := by
          filter_upwards [self_mem_nhdsWithin] with y hy
          have hTy : T < y := hxT.trans_le (mem_Ici.mp hy)
          simp [f₀, (hT.trans hTy).not_gt, hTy.not_ge]
        exact continuousWithinAt_const.congr_of_eventuallyEq hev
          (by simp [f₀, (hT.trans hxT).not_gt, hxT.not_ge])
  let V : ℝ → ℝ := variationOnFromTo f₀ univ 0
  have hV_rc : ∀ x : ℝ, ContinuousWithinAt V (Ici x) x :=
    fun x ↦ hf₀_bv.continuousWithinAt_variationOnFromTo_Ici (hf₀_rc x)
  have hp_mono : Monotone (fun x ↦ (V x + f₀ x) / 2) := fun x y hxy ↦ by
    have h1 := variationOnFromTo.add_self_monotoneOn hf₀_bv.locallyBoundedVariationOn
      (mem_univ 0) (mem_univ x) (mem_univ y) hxy
    dsimp only [Pi.add_apply] at h1
    dsimp only [V]
    linarith
  have hq_mono : Monotone (fun x ↦ (V x - f₀ x) / 2) := fun x y hxy ↦ by
    have h1 := variationOnFromTo.sub_self_monotoneOn hf₀_bv.locallyBoundedVariationOn
      (mem_univ 0) (mem_univ x) (mem_univ y) hxy
    dsimp only [Pi.sub_apply] at h1
    dsimp only [V]
    linarith
  let Sv : StieltjesFunction ℝ :=
    { toFun := fun x ↦ (V x + f₀ x) / 2
      mono' := hp_mono
      right_continuous' := fun x ↦ ((hV_rc x).add (hf₀_rc x)).div_const 2 }
  let Sg : StieltjesFunction ℝ :=
    { toFun := fun x ↦ (V x - f₀ x) / 2
      mono' := hq_mono
      right_continuous' := fun x ↦ ((hV_rc x).sub (hf₀_rc x)).div_const 2 }
  let C_bv : ℝ := (eVariationOn f₀ univ).toReal
  have hf₀_bdd : ∀ x : ℝ, |f₀ x| ≤ |f₀ 0| + C_bv := fun x ↦ by
    have hd := hf₀_bv.dist_le (mem_univ x) (mem_univ 0)
    rw [Real.dist_eq] at hd
    linarith [abs_sub_abs_le_abs_sub (f₀ x) (f₀ 0)]
  have hV_bdd : ∀ x : ℝ, |V x| ≤ C_bv := fun x ↦ variationOnFromTo.abs_le_eVariationOn hf₀_bv
  have hSv_fin : IsFiniteMeasure Sv.measure :=
    Sv.isFiniteMeasure_of_forall_abs_le (C := (C_bv + (|f₀ 0| + C_bv)) / 2) fun x ↦ by
      change |(V x + f₀ x) / 2| ≤ _
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add (hV_bdd x) (hf₀_bdd x)))
        (by norm_num)
  have hSg_fin : IsFiniteMeasure Sg.measure :=
    Sg.isFiniteMeasure_of_forall_abs_le (C := (C_bv + (|f₀ 0| + C_bv)) / 2) fun x ↦ by
      change |(V x - f₀ x) / 2| ≤ _
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hV_bdd x) (hf₀_bdd x)))
        (by norm_num)
  have h_lebesgue_stieltjes : ∀ (S_st : StieltjesFunction ℝ) [IsFiniteMeasure S_st.measure],
      ∫ s in (0 : ℝ)..t, K s * S_st (t - s) =
        S_st 0 * (∫ s in (0 : ℝ)..t, K s) +
          ∫ u in Ioc 0 t, (∫ s in (0 : ℝ)..(t - u), K s) ∂S_st.measure := by
    intro S_st _
    let K₀ : ℝ → ℝ := (Icc 0 T).indicator K
    have hK₀ : Integrable K₀ volume := (integrable_indicator_iff measurableSet_Icc).mpr hK_int
    let E : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ 0 < q.1 ∧ q.1 + q.2 ≤ t}
    have hEm : MeasurableSet E :=
      (measurableSet_lt measurable_const measurable_snd).inter
        ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_le (measurable_fst.add measurable_snd) measurable_const))
    have hE_int : Integrable (E.indicator fun q ↦ K₀ q.1) (volume.prod S_st.measure) :=
      (hK₀.comp_fst S_st.measure).indicator hEm
    have h_split : EqOn (fun s ↦ K s * S_st (t - s))
        (fun s ↦ S_st 0 * K s + K s * (S_st.measure).real (Ioc 0 (t - s))) (Ioc 0 t) := by
      intro s hs
      dsimp only
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      have h_ioc : (S_st.measure).real (Ioc 0 (t - s)) = S_st (t - s) - S_st 0 := by
        rw [measureReal_def, S_st.measure_Ioc 0 (t - s),
          ENNReal.toReal_ofReal (sub_nonneg.mpr (S_st.mono hts))]
      rw [h_ioc]; ring
    have h_ii1 : IntervalIntegrable (fun s ↦ S_st 0 * K s) volume 0 t :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mpr
        (hK_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right htT)))).const_mul _
    have h_ii2 :
        IntervalIntegrable (fun s ↦ K s * (S_st.measure).real (Ioc 0 (t - s))) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht0]
      have hm_sub : Measurable (fun s : ℝ ↦ (S_st.measure).real (Ioc 0 (t - s))) := by
        have h_eq : (fun s : ℝ ↦ (S_st.measure).real (Ioc 0 (t - s))) =
            fun s ↦ if 0 ≤ t - s then S_st (t - s) - S_st 0 else 0 := by
          ext s
          by_cases h : 0 ≤ t - s
          · simp only [h, ↓reduceIte, measureReal_def, S_st.measure_Ioc 0 (t - s),
              ENNReal.toReal_ofReal (sub_nonneg.mpr (S_st.mono h))]
          · simp only [h, ↓reduceIte, measureReal_def]
            have hem : Ioc 0 (t - s) = ∅ := Ioc_eq_empty (by linarith)
            simp [hem]
        rw [h_eq]
        refine Measurable.ite
          (measurableSet_le measurable_const (measurable_const.sub measurable_id))
          ?_ measurable_const
        have h_ant : Antitone (fun s : ℝ ↦ S_st (t - s)) :=
          S_st.mono.comp_antitone fun _ _ h ↦ sub_le_sub_left h t
        exact h_ant.measurable.sub measurable_const
      have hmul : IntegrableOn (fun s ↦ (S_st.measure).real (Ioc 0 (t - s)) * K s) (Ioc 0 t) :=
        (hK_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right htT))).bdd_mul
          hm_sub.aestronglyMeasurable (c := S_st.measure.real (Ioc 0 t)) <|
          (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            rw [Real.norm_of_nonneg measureReal_nonneg]
            exact measureReal_mono (Ioc_subset_Ioc_right (sub_le_self t hs.1.le))
      exact hmul.congr_fun (fun s _ ↦ mul_comm _ _) measurableSet_Ioc
    have h_split_int : ∫ s in (0 : ℝ)..t, K s * S_st (t - s) =
        S_st 0 * (∫ s in (0 : ℝ)..t, K s) +
          ∫ s in (0 : ℝ)..t, K s * (S_st.measure).real (Ioc 0 (t - s)) := by
      rw [intervalIntegral.integral_of_le ht0, setIntegral_congr_fun measurableSet_Ioc h_split,
        integral_add ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp h_ii1)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht0).mp h_ii2)]
      congr 1
      · rw [← intervalIntegral.integral_of_le ht0, intervalIntegral.integral_const_mul]
      · rw [← intervalIntegral.integral_of_le ht0]
    have h_fub : ∫ s in (0 : ℝ)..t, K s * (S_st.measure).real (Ioc 0 (t - s)) =
        ∫ u in Ioc 0 t, (∫ s in (0 : ℝ)..(t - u), K s) ∂S_st.measure := by
      have hL : (∫ q, E.indicator (fun q ↦ K₀ q.1) q ∂(volume.prod S_st.measure)) =
          ∫ s in (0 : ℝ)..t, K s * (S_st.measure).real (Ioc 0 (t - s)) := by
        rw [integral_prod _ hE_int, intervalIntegral.integral_of_le ht0,
          ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        by_cases hs : s ∈ Ioc 0 t
        · have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans htT⟩
          rw [indicator_of_mem hs]
          have hsec : (fun u ↦ E.indicator (fun q ↦ K₀ q.1) (s, u)) =
              (Ioc 0 (t - s)).indicator (fun _ ↦ K s) := by
            ext u; by_cases hu : u ∈ Ioc 0 (t - s)
            · have hm : (s, u) ∈ E := ⟨hu.1, hs.1, by linarith [hu.2]⟩
              simp [K₀, indicator_of_mem hm, indicator_of_mem hsT, indicator_of_mem hu]
            · have hn : (s, u) ∉ E := fun h ↦ hu ⟨h.1, by linarith [h.2.2]⟩
              simp [indicator_of_notMem hn, indicator_of_notMem hu]
          change (∫ u, E.indicator (fun q ↦ K₀ q.1) (s, u) ∂S_st.measure) = _
          rw [hsec, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_comm]
        · rw [indicator_of_notMem hs]
          dsimp only
          refine integral_eq_zero_of_ae (ae_of_all _ fun u ↦ ?_)
          have hn : (s, u) ∉ E := fun h ↦ hs ⟨h.2.1, by linarith [h.1, h.2.2]⟩
          simp [indicator_of_notMem hn]
      have hR : (∫ q, E.indicator (fun q ↦ K₀ q.1) q ∂(volume.prod S_st.measure)) =
          ∫ u in Ioc 0 t, (∫ s in (0 : ℝ)..(t - u), K s) ∂S_st.measure := by
        rw [integral_prod_symm _ hE_int, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        by_cases hu : u ∈ Ioc 0 t
        · rw [indicator_of_mem hu, intervalIntegral.integral_of_le (sub_nonneg.mpr hu.2),
            ← integral_indicator measurableSet_Ioc]
          change (∫ s, E.indicator (fun q ↦ K₀ q.1) (s, u)) = _
          refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
          by_cases hs : s ∈ Ioc 0 (t - u)
          · have hsT : s ∈ Icc 0 T := ⟨hs.1.le, (hs.2.trans (sub_le_self t hu.1.le)).trans htT⟩
            have hm : (s, u) ∈ E := ⟨hu.1, hs.1, by linarith [hs.2]⟩
            simp [K₀, indicator_of_mem hm, indicator_of_mem hsT, indicator_of_mem hs]
          · have hn : (s, u) ∉ E := fun h ↦ hs ⟨h.2.1, by linarith [h.2.2]⟩
            simp [indicator_of_notMem hn, indicator_of_notMem hs]
        · rw [indicator_of_notMem hu]
          dsimp only
          refine integral_eq_zero_of_ae (ae_of_all _ fun s ↦ ?_)
          have hn : (s, u) ∉ E := fun h ↦ hu ⟨h.1, by linarith [h.2.1, h.2.2]⟩
          simp [indicator_of_notMem hn]
      exact hL.symm.trans hR
    linarith [h_split_int, h_fub]
  have h_stieltjes_id : ∀ (S_st : StieltjesFunction ℝ) [IsFiniteMeasure S_st.measure]
      (m : ℕ) (hm : 0 < m),
      ∫ s in Icc 0 t, S_st (t - s) ∂(discreteKernelMeasure K T m) =
        S_st 0 * (discreteKernelMeasure K T m).real (Icc 0 t) +
          ∫ u in Ioc 0 t, (discreteKernelMeasure K T m).real (Icc 0 (t - u)) ∂S_st.measure := by
    intro S_st _ m hm
    let μ := discreteKernelMeasure K T m
    have h_l : ∫ s in Icc 0 t, S_st (t - s) ∂μ =
        ∑ j ∈ (Finset.range m).filter (fun j ↦ gridPt T m j ≤ t),
          kernelWeight K T m j * S_st (t - gridPt T m j) :=
      setIntegral_Icc_discreteKernelMeasure hT.le hK_nonneg hm t (fun s ↦ S_st (t - s))
    have h_m : μ.real (Icc 0 t) =
        ∑ j ∈ (Finset.range m).filter (fun j ↦ gridPt T m j ≤ t), kernelWeight K T m j := by
      have h1 := setIntegral_Icc_discreteKernelMeasure hT.le hK_nonneg hm t (fun _ ↦ 1)
      simp only [mul_one, setIntegral_const, smul_eq_mul] at h1
      exact h1
    have h_term : ∀ j ∈ (Finset.range m).filter (fun j ↦ gridPt T m j ≤ t),
        S_st (t - gridPt T m j) = S_st 0 + S_st.measure.real (Ioc 0 (t - gridPt T m j)) := by
      intro j hj
      have hj_le := (Finset.mem_filter.mp hj).2
      rw [measureReal_def, S_st.measure_Ioc 0 (t - gridPt T m j),
        ENNReal.toReal_ofReal (sub_nonneg.mpr (S_st.mono (sub_nonneg.mpr hj_le)))]
      ring
    have h_sum_split : ∑ j ∈ (Finset.range m).filter (fun j ↦ gridPt T m j ≤ t),
          kernelWeight K T m j * S_st (t - gridPt T m j) =
        S_st 0 * μ.real (Icc 0 t) +
          ∑ j ∈ (Finset.range m).filter (fun j ↦ gridPt T m j ≤ t),
            kernelWeight K T m j * S_st.measure.real (Ioc 0 (t - gridPt T m j)) := by
      rw [h_m, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [h_term j hj]; ring
    have h_fub : ∫ u in Ioc 0 t, μ.real (Icc 0 (t - u)) ∂S_st.measure =
        ∑ j ∈ (Finset.range m).filter (fun j ↦ gridPt T m j ≤ t),
          kernelWeight K T m j * S_st.measure.real (Ioc 0 (t - gridPt T m j)) := by
      let w : ℕ → ℝ := fun j ↦ if gridPt T m j ≤ t then kernelWeight K T m j else 0
      let ind : ℕ → ℝ → ℝ := fun j u ↦
        (Ioc 0 (t - gridPt T m j)).indicator (fun _ ↦ w j) u
      have h_eq : ∀ u ∈ Ioc 0 t, μ.real (Icc 0 (t - u)) = ∑ j ∈ Finset.range m, ind j u := by
        intro u hu
        have h_mu : μ.real (Icc 0 (t - u)) =
            ∑ j ∈ (Finset.range m).filter (fun j ↦ gridPt T m j ≤ t - u),
              kernelWeight K T m j := by
          have h1 := setIntegral_Icc_discreteKernelMeasure hT.le hK_nonneg hm (t - u) (fun _ ↦ 1)
          simp only [mul_one, setIntegral_const, smul_eq_mul] at h1
          exact h1
        rw [h_mu, Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hju : gridPt T m j ≤ t - u
        · have hjt : gridPt T m j ≤ t := by linarith [hu.1]
          have humem : u ∈ Ioc 0 (t - gridPt T m j) := ⟨hu.1, by linarith⟩
          simp [ind, w, hju, hjt, indicator_of_mem humem]
        · have hunot : u ∉ Ioc 0 (t - gridPt T m j) := fun h ↦ hju (by linarith [h.2])
          simp [ind, w, hju, indicator_of_notMem hunot]
      have h_int_ind : ∀ j ∈ Finset.range m, IntegrableOn (ind j) (Ioc 0 t) S_st.measure := by
        intro j _
        exact ((integrableOn_const (measure_lt_top _ _).ne).indicator measurableSet_Ioc).mono_set
          (subset_univ _)
      have h_sum_eq : ∫ u in Ioc 0 t, μ.real (Icc 0 (t - u)) ∂S_st.measure =
          ∫ u in Ioc 0 t, ∑ j ∈ Finset.range m, ind j u ∂S_st.measure :=
        setIntegral_congr_fun measurableSet_Ioc h_eq
      rw [h_sum_eq, integral_finsetSum (Finset.range m) h_int_ind, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [ind, w]
      rw [setIntegral_indicator measurableSet_Ioc]
      by_cases hjt : gridPt T m j ≤ t
      · have h_sub_ioc : Ioc 0 t ∩ Ioc 0 (t - gridPt T m j) = Ioc 0 (t - gridPt T m j) :=
          inter_eq_right.mpr (Ioc_subset_Ioc_right (sub_le_self t (gridPt_nonneg hT.le m j)))
        rw [h_sub_ioc, setIntegral_const, smul_eq_mul, mul_comm]
        simp only [hjt, ↓reduceIte]
      · have h_empty : Ioc 0 t ∩ Ioc 0 (t - gridPt T m j) = ∅ := by
          ext u; simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false, not_and]
          intro _ hu0 hu2
          linarith [not_le.mp hjt]
        rw [h_empty, setIntegral_empty]
        simp only [hjt, ↓reduceIte]
    rw [h_l, h_sum_split, h_fub]
  have h_stieltjes_tendsto : ∀ (S_st : StieltjesFunction ℝ) [IsFiniteMeasure S_st.measure],
      Tendsto (fun k ↦ ∫ s in Icc 0 t, S_st (t - s) ∂(discreteKernelMeasure K T (n k)))
        atTop (𝓝 (∫ s in (0 : ℝ)..t, K s * S_st (t - s))) := by
    intro S_st _
    have h_const : Tendsto (fun k ↦ S_st 0 * (discreteKernelMeasure K T (n k)).real (Icc 0 t))
        atTop (𝓝 (S_st 0 * ∫ s in (0 : ℝ)..t, K s)) :=
      tendsto_const_nhds.mul
        (discreteKernelMeasure_Icc_tendsto hT hK_nonneg hK_int hn_pos hn_atTop ht0 htT)
    let C_K : ℝ := ∫ s in (0 : ℝ)..T, K s
    have h_dct : Tendsto (fun k ↦ ∫ u in Ioc 0 t,
          (discreteKernelMeasure K T (n k)).real (Icc 0 (t - u)) ∂S_st.measure)
        atTop (𝓝 (∫ u in Ioc 0 t, (∫ s in (0 : ℝ)..(t - u), K s) ∂S_st.measure)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ C_K) ?_ (integrable_const C_K)
        ?_ ?_
      · intro k
        refine Measurable.aestronglyMeasurable ?_
        have h_eq : (fun u : ℝ ↦ (discreteKernelMeasure K T (n k)).real (Icc 0 (t - u))) =
            fun u ↦ ∑ j ∈ Finset.range (n k), kernelWeight K T (n k) j *
              (Ici (gridPt T (n k) j)).indicator (fun _ ↦ (1 : ℝ)) (t - u) := by
          ext u
          have h1 := setIntegral_Icc_discreteKernelMeasure hT.le hK_nonneg (hn_pos k) (t - u)
            (fun _ ↦ 1)
          simp only [mul_one, setIntegral_const, smul_eq_mul] at h1
          rw [h1, Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : gridPt T (n k) j ≤ t - u <;> simp [hj]
        rw [h_eq]
        refine Finset.measurable_sum _ fun j _ ↦ Measurable.const_mul ?_ _
        exact (measurable_const.indicator measurableSet_Ici).comp
          (measurable_const.sub measurable_id)
      · intro k
        filter_upwards with u
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact discreteKernelMeasure_Icc_le_integral hT.le hK_nonneg hK_int (hn_pos k) (t - u)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have htu0 : 0 ≤ t - u := sub_nonneg.mpr hu.2
        have htuT : t - u ≤ T := (sub_le_self t hu.1.le).trans htT
        exact discreteKernelMeasure_Icc_tendsto hT hK_nonneg hK_int hn_pos hn_atTop htu0 htuT
    have h_sum := h_const.add h_dct
    have h_id_eq : (fun k ↦ S_st 0 * (discreteKernelMeasure K T (n k)).real (Icc 0 t) +
        ∫ u in Ioc 0 t, (discreteKernelMeasure K T (n k)).real (Icc 0 (t - u)) ∂S_st.measure) =
        fun k ↦ ∫ s in Icc 0 t, S_st (t - s) ∂(discreteKernelMeasure K T (n k)) :=
      funext fun k ↦ (h_stieltjes_id S_st (n k) (hn_pos k)).symm
    rw [h_id_eq, ← h_lebesgue_stieltjes S_st] at h_sum
    exact h_sum
  have h_f0_eq : ∀ s ∈ Icc 0 t, f (t - s) = Sv (t - s) - Sg (t - s) := fun s hs ↦ by
    have hts : t - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, (sub_le_self t hs.1).trans htT⟩
    have hf0 : f₀ (t - s) = f (t - s) := by simp [f₀, hts.1.not_gt, hts.2]
    change f (t - s) = (V (t - s) + f₀ (t - s)) / 2 - (V (t - s) - f₀ (t - s)) / 2
    rw [hf0]; ring
  have h_sub_k : ∀ k,
      (∫ s in Icc 0 t, f (t - s) ∂(discreteKernelMeasure K T (n k))) =
        (∫ s in Icc 0 t, Sv (t - s) ∂(discreteKernelMeasure K T (n k))) -
          ∫ s in Icc 0 t, Sg (t - s) ∂(discreteKernelMeasure K T (n k)) := fun k ↦ by
    let μ := discreteKernelMeasure K T (n k)
    have hSv_ant : Antitone (fun s : ℝ ↦ Sv (t - s)) :=
      Sv.mono.comp_antitone fun _ _ h ↦ sub_le_sub_left h t
    have hSg_ant : Antitone (fun s : ℝ ↦ Sg (t - s)) :=
      Sg.mono.comp_antitone fun _ _ h ↦ sub_le_sub_left h t
    have hSv_int : IntegrableOn (fun s ↦ Sv (t - s)) (Icc 0 t) μ :=
      IntegrableOn.of_bound (measure_lt_top _ _) hSv_ant.measurable.aestronglyMeasurable
        (|Sv 0| + |Sv t|) ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_le]
          have h1 : Sv 0 ≤ Sv (t - s) := Sv.mono (sub_nonneg.mpr hs.2)
          have h2 : Sv (t - s) ≤ Sv t := Sv.mono (sub_le_self t hs.1)
          constructor <;> linarith [abs_nonneg (Sv 0), abs_nonneg (Sv t), neg_abs_le (Sv 0),
            le_abs_self (Sv t)])
    have hSg_int : IntegrableOn (fun s ↦ Sg (t - s)) (Icc 0 t) μ :=
      IntegrableOn.of_bound (measure_lt_top _ _) hSg_ant.measurable.aestronglyMeasurable
        (|Sg 0| + |Sg t|) ((ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ by
          rw [Real.norm_eq_abs, abs_le]
          have h1 : Sg 0 ≤ Sg (t - s) := Sg.mono (sub_nonneg.mpr hs.2)
          have h2 : Sg (t - s) ≤ Sg t := Sg.mono (sub_le_self t hs.1)
          constructor <;> linarith [abs_nonneg (Sg 0), abs_nonneg (Sg t), neg_abs_le (Sg 0),
            le_abs_self (Sg t)])
    rw [setIntegral_congr_fun measurableSet_Icc h_f0_eq, integral_sub hSv_int hSg_int]
  have h_sub_lim :
      (∫ s in (0 : ℝ)..t, K s * f (t - s)) =
        (∫ s in (0 : ℝ)..t, K s * Sv (t - s)) - ∫ s in (0 : ℝ)..t, K s * Sg (t - s) := by
    have h_congr : EqOn (fun s ↦ K s * f (t - s)) (fun s ↦ K s * Sv (t - s) - K s * Sg (t - s))
        (Ioc 0 t) := fun s hs ↦ by
      dsimp only; rw [h_f0_eq s ⟨hs.1.le, hs.2⟩]; ring
    have hSv_ant : Antitone (fun s : ℝ ↦ Sv (t - s)) :=
      Sv.mono.comp_antitone fun _ _ h ↦ sub_le_sub_left h t
    have hSg_ant : Antitone (fun s : ℝ ↦ Sg (t - s)) :=
      Sg.mono.comp_antitone fun _ _ h ↦ sub_le_sub_left h t
    have hSv_ii : IntegrableOn (fun s ↦ K s * Sv (t - s)) (Ioc 0 t) := by
      have hm : IntegrableOn (fun s ↦ Sv (t - s) * K s) (Ioc 0 t) :=
        (hK_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right htT))).bdd_mul
          hSv_ant.measurable.aestronglyMeasurable (c := |Sv 0| + |Sv t|) <| by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_eq_abs, abs_le]
          have h1 : Sv 0 ≤ Sv (t - s) := Sv.mono (sub_nonneg.mpr hs.2)
          have h2 : Sv (t - s) ≤ Sv t := Sv.mono (sub_le_self t hs.1.le)
          constructor <;> linarith [abs_nonneg (Sv 0), abs_nonneg (Sv t), neg_abs_le (Sv 0),
            le_abs_self (Sv t)]
      exact hm.congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioc
    have hSg_ii : IntegrableOn (fun s ↦ K s * Sg (t - s)) (Ioc 0 t) := by
      have hm : IntegrableOn (fun s ↦ Sg (t - s) * K s) (Ioc 0 t) :=
        (hK_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right htT))).bdd_mul
          hSg_ant.measurable.aestronglyMeasurable (c := |Sg 0| + |Sg t|) <| by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_eq_abs, abs_le]
          have h1 : Sg 0 ≤ Sg (t - s) := Sg.mono (sub_nonneg.mpr hs.2)
          have h2 : Sg (t - s) ≤ Sg t := Sg.mono (sub_le_self t hs.1.le)
          constructor <;> linarith [abs_nonneg (Sg 0), abs_nonneg (Sg t), neg_abs_le (Sg 0),
            le_abs_self (Sg t)]
      exact hm.congr_fun (fun _ _ ↦ mul_comm _ _) measurableSet_Ioc
    rw [intervalIntegral.integral_of_le ht0, intervalIntegral.integral_of_le ht0,
      intervalIntegral.integral_of_le ht0, setIntegral_congr_fun measurableSet_Ioc h_congr]
    exact integral_sub hSv_ii hSg_ii
  simp_rw [h_sub_k, h_sub_lim]
  exact (h_stieltjes_tendsto Sv).sub (h_stieltjes_tendsto Sg)

/-! ### 3. Deterministic Volterra Stability (Lemma 5.10) -/

private lemma integrableOn_discreteVolterraConv_Ioc {T : ℝ} (hT : 0 < T) {K : ℝ → ℝ}
    (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T))
    {n : ℕ} (hn : 0 < n) {g : ℝ → ℝ} (hg_meas : Measurable ((Icc 0 T).domRestrict g))
    {Cg : ℝ} (hg_bdd : ∀ s ∈ Icc 0 T, |g s| ≤ Cg) :
    IntegrableOn (fun r ↦ discreteVolterraConv K T n g r) (Ioc 0 T) := by
  let KT : ℝ := ∫ s in (0 : ℝ)..T, K s
  have h_eq : ∀ r ∈ Ioc 0 T, discreteVolterraConv K T n g r = ∑ j ∈ Finset.range n,
      if gridPt T n j ≤ r then
        kernelWeight K T n j *
          ((Icc 0 T).indicator (fun x ↦ if _ : x ∈ Icc 0 T then g x else 0))
            (r - gridPt T n j) else 0 := fun r hr ↦ by
    dsimp only [discreteVolterraConv]
    rw [setIntegral_Icc_discreteKernelMeasure hT.le hK_nonneg hn r (fun s ↦ g (r - s)),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : gridPt T n j ≤ r
    · have hmem : r - gridPt T n j ∈ Icc 0 T :=
        ⟨sub_nonneg.mpr hj, (sub_le_self r (gridPt_nonneg hT.le n j)).trans hr.2⟩
      simp only [hj, ↓reduceIte, indicator_of_mem hmem, hmem, ↓reduceDIte]
    · simp only [hj, ↓reduceIte]
  have hm_sum : Measurable (fun r : ℝ ↦ ∑ j ∈ Finset.range n,
      if gridPt T n j ≤ r then
        kernelWeight K T n j *
          ((Icc 0 T).indicator (fun x ↦ if _ : x ∈ Icc 0 T then g x else 0))
            (r - gridPt T n j) else 0) :=
    Finset.measurable_sum _ fun j _ ↦ Measurable.ite
      (measurableSet_le measurable_const measurable_id)
      (Measurable.const_mul ((measurable_indicator_Icc_of_domRestrict hg_meas).comp
        (measurable_id.sub measurable_const)) _) measurable_const
  refine (IntegrableOn.of_bound measure_Ioc_lt_top hm_sum.aestronglyMeasurable
    (Cg * KT) ?_).congr_fun (fun r hr ↦ (h_eq r hr).symm) measurableSet_Ioc
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  rw [Real.norm_eq_abs, ← h_eq r hr]
  dsimp only [discreteVolterraConv]
  rw [setIntegral_Icc_discreteKernelMeasure hT.le hK_nonneg hn r (fun s ↦ g (r - s))]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ (Finset.range n).filter (fun j ↦ gridPt T n j ≤ r),
      |kernelWeight K T n j * g (r - gridPt T n j)| ≤ kernelWeight K T n j * Cg := fun j hj ↦ by
    have hj_lt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hj_le := (Finset.mem_filter.mp hj).2
    have hkw := kernelWeight_nonneg hT.le hK_nonneg hn hj_lt
    have hsub_mem : r - gridPt T n j ∈ Icc 0 T :=
      ⟨sub_nonneg.mpr hj_le, (sub_le_self r (gridPt_nonneg hT.le n j)).trans hr.2⟩
    rw [abs_mul, abs_of_nonneg hkw]
    exact mul_le_mul_of_nonneg_left (hg_bdd _ hsub_mem) hkw
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, mul_comm]
  have hsum_le : ∑ j ∈ (Finset.range n).filter (fun j ↦ gridPt T n j ≤ r),
      kernelWeight K T n j ≤ KT := by
    have h_kt : ∑ j ∈ Finset.range n, kernelWeight K T n j = KT := by
      have h := sum_kernelWeight_eq_integral hT.le hK_int hn le_rfl
      rwa [gridPt_self T hn.ne'] at h
    rw [← h_kt]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j hj _ ↦
      kernelWeight_nonneg hT.le hK_nonneg hn (Finset.mem_range.mp hj)
  have hCg_nn : 0 ≤ Cg := (abs_nonneg (g 0)).trans (hg_bdd 0 ⟨le_rfl, hT.le⟩)
  exact mul_le_mul_of_nonneg_left hsum_le hCg_nn

/-- Subsequential version of Lemma 5.10 (`main.tex` L1328–1378):
if càdlàg `f_k` converge in `L¹([0, T])` to right-continuous bounded-variation `f`, and
`F_k(t) = ∫_{[0, t]} f_k(t - s) K^{n_k}(ds)` converges in `L¹([0, T])` to continuous `F` on
`[0, T]` with `n_k → ∞`, then `F(t) = ∫_0^t K(t - s) f(s) ds` for every `t ∈ [0, T]`. -/
theorem volterra_stability_subseq {T : ℝ} (hT : 0 < T) {K : ℝ → ℝ}
    (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T))
    {n : ℕ → ℕ} (hn_pos : ∀ k, 0 < n k) (hn_atTop : Tendsto n atTop atTop)
    {f_seq : ℕ → ℝ → ℝ}
    (hf_seq_cadlag : ∀ k, IsCadlagOnIcc (fun u : I ↦ f_seq k ((u : ℝ) * T)))
    {f : ℝ → ℝ}
    (hf_rc : ∀ t ∈ Ico 0 T, ContinuousWithinAt f (Ici t) t)
    (hf_bv : BoundedVariationOn f (Icc 0 T))
    (hf_L1 : Tendsto (fun k ↦ ∫ t in (0 : ℝ)..T, |f_seq k t - f t|) atTop (𝓝 0))
    {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Icc 0 T))
    (hF_L1 : Tendsto (fun k ↦
      ∫ t in (0 : ℝ)..T, |discreteVolterraConv K T (n k) (f_seq k) t - F t|) atTop (𝓝 0))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    F t = ∫ s in (0 : ℝ)..t, K (t - s) * f s := by
  have hf_meas : Measurable ((Icc 0 T).domRestrict f) := measurable_domRestrict_of_bv hT.le hf_bv
  have hf_bdd_ex : ∃ Cf : ℝ, ∀ s ∈ Icc 0 T, |f s| ≤ Cf := by
    refine ⟨|f 0| + (eVariationOn f (Icc 0 T)).toReal, fun s hs ↦ ?_⟩
    have hd := hf_bv.dist_le hs ⟨le_rfl, hT.le⟩
    rw [Real.dist_eq] at hd
    linarith [abs_sub_abs_le_abs_sub (f s) (f 0)]
  obtain ⟨Cf, hf_bdd⟩ := hf_bdd_ex
  let I_lim : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, K (r - s) * f s
  have hI_lim_cont : ContinuousOn I_lim (Icc 0 T) :=
    continuousOn_kernelConv_of_bounded hT.le hK_nonneg hK_int hf_meas hf_bdd
  have hI_lim_eq : ∀ r ∈ Icc 0 T, I_lim r = ∫ s in (0 : ℝ)..r, K s * f (r - s) := fun r _ ↦ by
    have h := intervalIntegral.integral_comp_sub_left (fun s ↦ K s * f (r - s)) r (a := 0) (b := r)
    simpa [sub_self, sub_zero, sub_sub_cancel] using h
  let I_seq : ℕ → ℝ → ℝ := fun k r ↦ discreteVolterraConv K T (n k) f r
  let F_seq : ℕ → ℝ → ℝ := fun k r ↦ discreteVolterraConv K T (n k) (f_seq k) r
  have hfk_info : ∀ k, (∃ Ck : ℝ, ∀ s ∈ Icc 0 T, |f_seq k s| ≤ Ck) ∧
      Measurable ((Icc 0 T).domRestrict (f_seq k)) :=
    fun k ↦ cadlag_bounded_and_measurable_Icc hT (hf_seq_cadlag k)
  let KT : ℝ := ∫ s in (0 : ℝ)..T, K s
  have hI2_bound : ∀ k : ℕ,
      (∫ r in (0 : ℝ)..T, |F_seq k r - I_seq k r|) ≤
        KT * ∫ r in (0 : ℝ)..T, |f_seq k r - f r| := by
    intro k
    have hn_k := hn_pos k
    obtain ⟨Ck, hfk_bdd⟩ := (hfk_info k).1
    let g_k : ℝ → ℝ := fun r ↦ (Icc 0 T).indicator
      (fun x ↦ if _ : x ∈ Icc 0 T then |f_seq k x - f x| else 0) r
    have hg_k_meas : Measurable g_k := by
      have hdm : Measurable ((Icc 0 T).domRestrict (fun x ↦ f_seq k x - f x)) :=
        (hfk_info k).2.sub hf_meas
      exact measurable_indicator_Icc_of_domRestrict (continuous_abs.measurable.comp hdm)
    have hg_k_int : IntegrableOn g_k (Icc 0 T) := by
      refine IntegrableOn.of_bound measure_Icc_lt_top hg_k_meas.aestronglyMeasurable
        (Ck + Cf) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      simp only [g_k, indicator_of_mem hr, hr, ↓reduceDIte, Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hfk_bdd r hr) (hf_bdd r hr))
    have hg_k_int_all : Integrable g_k volume :=
      (integrable_indicator_iff measurableSet_Icc).mpr (hg_k_int.congr_fun
        (fun r hr ↦ by dsimp only [g_k]; simp only [indicator_of_mem hr, hr, ↓reduceDIte])
        measurableSet_Icc)
    have h_diff_ii : IntervalIntegrable (fun r ↦ F_seq k r - I_seq k r) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact (integrableOn_discreteVolterraConv_Ioc hT hK_nonneg hK_int hn_k
        (hfk_info k).2 hfk_bdd).sub
        (integrableOn_discreteVolterraConv_Ioc hT hK_nonneg hK_int hn_k hf_meas hf_bdd)
    have h_each_ii : ∀ j ∈ Finset.range (n k),
        IntervalIntegrable (fun r ↦ if gridPt T (n k) j ≤ r then
          kernelWeight K T (n k) j * |f_seq k (r - gridPt T (n k) j) - f (r - gridPt T (n k) j)|
          else 0) volume 0 T := by
      intro j _
      let tj := gridPt T (n k) j
      have htj0 : 0 ≤ tj := gridPt_nonneg hT.le (n k) j
      have h_shift := (hg_k_int_all.comp_sub_right tj).const_mul (kernelWeight K T (n k) j)
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
      refine h_shift.integrableOn.congr_fun (fun r hr ↦ ?_) measurableSet_Icc
      by_cases htr : tj ≤ r
      · have hmem : r - tj ∈ Icc 0 T := ⟨sub_nonneg.mpr htr, (sub_le_self r htj0).trans hr.2⟩
        dsimp only [tj] at hmem htr ⊢
        simp only [htr, ↓reduceIte, g_k, indicator_of_mem hmem, hmem, ↓reduceDIte]
      · have hnot : r - tj ∉ Icc 0 T := fun h ↦ htr (by linarith [h.1])
        dsimp only [tj] at htr hnot ⊢
        simp only [htr, ↓reduceIte, g_k, indicator_of_notMem hnot, mul_zero]
    have h_rhs_ii : IntervalIntegrable (fun r ↦ ∑ j ∈ Finset.range (n k),
        if gridPt T (n k) j ≤ r then
          kernelWeight K T (n k) j * |f_seq k (r - gridPt T (n k) j) - f (r - gridPt T (n k) j)|
        else 0) volume 0 T :=
      (IntervalIntegrable.sum (Finset.range (n k)) h_each_ii).congr
        (fun r _ ↦ by simp only [Finset.sum_apply])
    have h_abs_le_sum : ∫ r in (0 : ℝ)..T, |F_seq k r - I_seq k r| ≤
        ∫ r in (0 : ℝ)..T, ∑ j ∈ Finset.range (n k),
          if gridPt T (n k) j ≤ r then
            kernelWeight K T (n k) j * |f_seq k (r - gridPt T (n k) j) - f (r - gridPt T (n k) j)|
          else 0 := by
      refine intervalIntegral.integral_mono_on hT.le h_diff_ii.norm h_rhs_ii fun r _ ↦ ?_
      dsimp only [F_seq, I_seq, discreteVolterraConv]
      have hF := setIntegral_Icc_discreteKernelMeasure hT.le hK_nonneg hn_k r
        (fun s ↦ f_seq k (r - s))
      have hI := setIntegral_Icc_discreteKernelMeasure hT.le hK_nonneg hn_k r
        (fun s ↦ f (r - s))
      rw [hF, hI, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      by_cases htr : gridPt T (n k) j ≤ r
      · have hkw := kernelWeight_nonneg hT.le hK_nonneg hn_k (Finset.mem_range.mp hj)
        simp only [htr, ↓reduceIte, ← mul_sub, abs_mul, abs_of_nonneg hkw, le_refl]
      · simp [htr]
    have h_sum_int : ∫ r in (0 : ℝ)..T, ∑ j ∈ Finset.range (n k),
          (if gridPt T (n k) j ≤ r then
            kernelWeight K T (n k) j * |f_seq k (r - gridPt T (n k) j) - f (r - gridPt T (n k) j)|
          else 0) =
        ∑ j ∈ Finset.range (n k),
          kernelWeight K T (n k) j *
            ∫ r in (0 : ℝ)..(T - gridPt T (n k) j), |f_seq k r - f r| := by
      rw [intervalIntegral.integral_finsetSum h_each_ii]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      let tj := gridPt T (n k) j
      have htj0 : 0 ≤ tj := gridPt_nonneg hT.le (n k) j
      have htjT : tj ≤ T := gridPt_le_T hT.le hn_k (Finset.mem_range.mp hj).le
      have h0tj : IntervalIntegrable (fun r ↦ if tj ≤ r then
          kernelWeight K T (n k) j * |f_seq k (r - tj) - f (r - tj)| else 0) volume 0 tj :=
        (h_each_ii j hj).mono_set
          (by rw [uIcc_of_le htj0, uIcc_of_le hT.le]; exact Icc_subset_Icc_right htjT)
      have htjT_ii : IntervalIntegrable (fun r ↦ if tj ≤ r then
          kernelWeight K T (n k) j * |f_seq k (r - tj) - f (r - tj)| else 0) volume tj T :=
        (h_each_ii j hj).mono_set
          (by rw [uIcc_of_le htjT, uIcc_of_le hT.le]; exact Icc_subset_Icc_left htj0)
      rw [← intervalIntegral.integral_add_adjacent_intervals h0tj htjT_ii]
      have h_zero : ∫ r in (0 : ℝ)..tj, (if tj ≤ r then
          kernelWeight K T (n k) j * |f_seq k (r - tj) - f (r - tj)| else 0) = 0 := by
        rw [intervalIntegral.integral_of_le htj0, ← setIntegral_congr_set Ioo_ae_eq_Ioc]
        refine setIntegral_eq_zero_of_forall_eq_zero fun r hr ↦ ?_
        have hnr : ¬ tj ≤ r := not_le.mpr hr.2
        simp only [hnr, ↓reduceIte]
      have h_tail : ∫ r in tj..T, (if tj ≤ r then
          kernelWeight K T (n k) j * |f_seq k (r - tj) - f (r - tj)| else 0) =
          kernelWeight K T (n k) j * ∫ r in (0 : ℝ)..(T - tj), |f_seq k r - f r| := by
        rw [intervalIntegral.integral_of_le htjT,
          setIntegral_congr_fun measurableSet_Ioc
            (g := fun r ↦ kernelWeight K T (n k) j * |f_seq k (r - tj) - f (r - tj)|)
            (fun r hr ↦ by simp only [hr.1.le, ↓reduceIte]),
          ← intervalIntegral.integral_of_le htjT, intervalIntegral.integral_const_mul]
        congr 1
        have h := intervalIntegral.integral_comp_sub_right
          (fun r ↦ |f_seq k r - f r|) tj (a := tj) (b := T)
        simpa [sub_self] using h
      rw [h_zero, zero_add, h_tail]
    have h_mono_tail : ∀ j ∈ Finset.range (n k),
        ∫ r in (0 : ℝ)..(T - gridPt T (n k) j), |f_seq k r - f r| ≤
          ∫ r in (0 : ℝ)..T, |f_seq k r - f r| := fun j hj ↦ by
      let tj := gridPt T (n k) j
      have htj0 : 0 ≤ tj := gridPt_nonneg hT.le (n k) j
      have htjT : tj ≤ T := gridPt_le_T hT.le hn_k (Finset.mem_range.mp hj).le
      rw [intervalIntegral.integral_of_le (sub_nonneg.mpr htjT),
        intervalIntegral.integral_of_le hT.le]
      refine setIntegral_mono_set (hg_k_int.mono_set Ioc_subset_Icc_self |>.congr_fun
        (fun r hr ↦ by
          have hr_mem : r ∈ Icc 0 T := ⟨hr.1.le, hr.2⟩
          dsimp only [g_k]; simp only [indicator_of_mem hr_mem, hr_mem, ↓reduceDIte])
        measurableSet_Ioc)
        (ae_of_all _ fun _ ↦ abs_nonneg _)
        (Ioc_subset_Ioc_right (sub_le_self T htj0)).eventuallySubset
    have h_kt_eq : ∑ j ∈ Finset.range (n k), kernelWeight K T (n k) j = KT := by
      have h := sum_kernelWeight_eq_integral hT.le hK_int hn_k le_rfl
      rwa [gridPt_self T hn_k.ne'] at h
    calc ∫ r in (0 : ℝ)..T, |F_seq k r - I_seq k r|
        ≤ ∑ j ∈ Finset.range (n k), kernelWeight K T (n k) j *
            ∫ r in (0 : ℝ)..(T - gridPt T (n k) j), |f_seq k r - f r| :=
          h_abs_le_sum.trans_eq h_sum_int
      _ ≤ ∑ j ∈ Finset.range (n k), kernelWeight K T (n k) j *
            ∫ r in (0 : ℝ)..T, |f_seq k r - f r| :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (h_mono_tail j hj)
            (kernelWeight_nonneg hT.le hK_nonneg hn_k (Finset.mem_range.mp hj))
      _ = KT * ∫ r in (0 : ℝ)..T, |f_seq k r - f r| := by
          rw [← Finset.sum_mul, h_kt_eq]
  have hI3_tendsto :
      Tendsto (fun k ↦ ∫ r in (0 : ℝ)..T, |I_seq k r - I_lim r|) atTop (𝓝 0) := by
    have h_pw : ∀ r ∈ Icc 0 T, Tendsto (fun k ↦ |I_seq k r - I_lim r|) atTop (𝓝 0) := by
      intro r hr
      have h_lim_k := setIntegral_discreteKernelMeasure_bv_sub_tendsto hT hK_nonneg hK_int
        hf_rc hf_bv hn_pos hn_atTop hr.1 hr.2
      rw [← hI_lim_eq r hr] at h_lim_k
      have h_sub := (h_lim_k.sub_const (I_lim r)).abs
      simpa only [I_seq, discreteVolterraConv, sub_self, abs_zero] using h_sub
    have h_bound : ∀ k, ∀ᵐ r ∂volume.restrict (Ioc 0 T),
        ‖|I_seq k r - I_lim r|‖ ≤ 2 * (Cf * KT) := by
      intro k
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hr_icc : r ∈ Icc 0 T := ⟨hr.1.le, hr.2⟩
      have hI_seq_le : |I_seq k r| ≤ Cf * KT := by
        dsimp only [I_seq, discreteVolterraConv]
        rw [setIntegral_Icc_discreteKernelMeasure hT.le hK_nonneg (hn_pos k) r
          (fun s ↦ f (r - s))]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ j ∈ (Finset.range (n k)).filter (fun j ↦ gridPt T (n k) j ≤ r),
            |kernelWeight K T (n k) j * f (r - gridPt T (n k) j)| ≤
              kernelWeight K T (n k) j * Cf := fun j hj ↦ by
          have hj_lt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
          have hj_le := (Finset.mem_filter.mp hj).2
          have hkw := kernelWeight_nonneg hT.le hK_nonneg (hn_pos k) hj_lt
          have hsub_mem : r - gridPt T (n k) j ∈ Icc 0 T :=
            ⟨sub_nonneg.mpr hj_le, (sub_le_self r (gridPt_nonneg hT.le (n k) j)).trans hr.2⟩
          rw [abs_mul, abs_of_nonneg hkw]
          exact mul_le_mul_of_nonneg_left (hf_bdd _ hsub_mem) hkw
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.sum_mul, mul_comm]
        have hsum_le : ∑ j ∈ (Finset.range (n k)).filter (fun j ↦ gridPt T (n k) j ≤ r),
            kernelWeight K T (n k) j ≤ KT := by
          have h_kt : ∑ j ∈ Finset.range (n k), kernelWeight K T (n k) j = KT := by
            have h := sum_kernelWeight_eq_integral hT.le hK_int (hn_pos k) le_rfl
            rwa [gridPt_self T (hn_pos k).ne'] at h
          rw [← h_kt]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j hj _ ↦
            kernelWeight_nonneg hT.le hK_nonneg (hn_pos k) (Finset.mem_range.mp hj)
        have hCf_nn : 0 ≤ Cf := (abs_nonneg (f 0)).trans (hf_bdd 0 ⟨le_rfl, hT.le⟩)
        exact mul_le_mul_of_nonneg_left hsum_le hCf_nn
      have hI_lim_le : |I_lim r| ≤ Cf * KT := by
        dsimp only [I_lim]
        have hle : |∫ s in (0 : ℝ)..r, K (r - s) * f s| ≤
            ∫ s in (0 : ℝ)..r, |K (r - s) * f s| :=
          intervalIntegral.abs_integral_le_integral_abs hr.1.le
        have hpt : ∀ s ∈ Icc 0 r, |K (r - s) * f s| ≤ Cf * K (r - s) := fun s hs ↦ by
          have hrsT : r - s ∈ Icc 0 T := ⟨sub_nonneg.mpr hs.2, (sub_le_self r hs.1).trans hr.2⟩
          have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hr.2⟩
          rw [abs_mul, abs_of_nonneg (hK_nonneg _ hrsT), mul_comm]
          exact mul_le_mul_of_nonneg_right (hf_bdd s hsT) (hK_nonneg _ hrsT)
        have hii_l : IntervalIntegrable (fun s ↦ |K (r - s) * f s|) volume 0 r :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).mpr
            (integrableOn_sub_mul_Ioc (hK_int.mono_set Ioc_subset_Icc_self) hf_meas hf_bdd
              hr_icc).2).norm
        have hii_r : IntervalIntegrable (fun s ↦ Cf * K (r - s)) volume 0 r :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1.le).mpr
            (integrableOn_sub_mul_Ioc (hK_int.mono_set Ioc_subset_Icc_self) hf_meas hf_bdd
              hr_icc).1).const_mul Cf
        have hm := intervalIntegral.integral_mono_on hr.1.le hii_l hii_r hpt
        have hcov : ∫ s in (0 : ℝ)..r, Cf * K (r - s) = Cf * ∫ s in (0 : ℝ)..r, K s := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_sub_left K r (a := 0) (b := r), sub_self, sub_zero]
        have hint_le : ∫ s in (0 : ℝ)..r, K s ≤ KT := by
          dsimp only [KT]
          rw [intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_of_le hT.le]
          refine setIntegral_mono_set (hK_int.mono_set Ioc_subset_Icc_self)
            ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hK_nonneg s ⟨hs.1.le, hs.2⟩)
            (Ioc_subset_Ioc_right hr.2).eventuallySubset
        have hCf_nn : 0 ≤ Cf := (abs_nonneg (f 0)).trans (hf_bdd 0 ⟨le_rfl, hT.le⟩)
        exact hle.trans (hm.trans (hcov.symm ▸ mul_le_mul_of_nonneg_left hint_le hCf_nn))
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      exact (abs_sub _ _).trans (by linarith)
    have h_meas_k : ∀ k, AEStronglyMeasurable (fun r ↦ |I_seq k r - I_lim r|)
        (volume.restrict (Ioc 0 T)) := fun k ↦
      ((integrableOn_discreteVolterraConv_Ioc hT hK_nonneg hK_int (hn_pos k) hf_meas
        hf_bdd).aestronglyMeasurable.sub
        ((hI_lim_cont.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).norm
    have hdct := tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * (Cf * KT))
      h_meas_k (integrableOn_const measure_Ioc_lt_top.ne) h_bound
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ h_pw r ⟨hr.1.le, hr.2⟩)
    rw [integral_zero] at hdct
    simpa only [intervalIntegral.integral_of_le hT.le] using hdct
  have hI123_tendsto :
      Tendsto (fun k ↦
        (∫ r in (0 : ℝ)..T, |F r - F_seq k r|) +
          (∫ r in (0 : ℝ)..T, |F_seq k r - I_seq k r|) +
          (∫ r in (0 : ℝ)..T, |I_seq k r - I_lim r|)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ ∫ r in (0 : ℝ)..T, |F r - F_seq k r|) atTop (𝓝 0) :=
      hF_L1.congr fun k ↦ intervalIntegral.integral_congr fun r _ ↦ abs_sub_comm _ _
    have h2 : Tendsto (fun k ↦ ∫ r in (0 : ℝ)..T, |F_seq k r - I_seq k r|) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ intervalIntegral.integral_nonneg hT.le fun _ _ ↦ abs_nonneg _)
        hI2_bound (by simpa using tendsto_const_nhds.mul hf_L1)
    simpa only [add_zero] using (h1.add h2).add hI3_tendsto
  have h_diff_ii : IntervalIntegrable (fun r ↦ |F r - I_lim r|) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
    exact ((hF_cont.sub hI_lim_cont).abs.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have h_le_all : ∀ k, ∫ r in (0 : ℝ)..T, |F r - I_lim r| ≤
      (∫ r in (0 : ℝ)..T, |F r - F_seq k r|) +
        (∫ r in (0 : ℝ)..T, |F_seq k r - I_seq k r|) +
        (∫ r in (0 : ℝ)..T, |I_seq k r - I_lim r|) := by
    intro k
    obtain ⟨Ck, hfk_bdd⟩ := (hfk_info k).1
    have hF_seq_int : IntegrableOn (F_seq k) (Ioc 0 T) :=
      integrableOn_discreteVolterraConv_Ioc hT hK_nonneg hK_int (hn_pos k)
        (hfk_info k).2 hfk_bdd
    have hI_seq_int : IntegrableOn (I_seq k) (Ioc 0 T) :=
      integrableOn_discreteVolterraConv_Ioc hT hK_nonneg hK_int (hn_pos k) hf_meas hf_bdd
    have h_ii_1 : IntervalIntegrable (fun r ↦ |F r - F_seq k r|) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact ((hF_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).sub hF_seq_int).norm
    have h_ii_2 : IntervalIntegrable (fun r ↦ |F_seq k r - I_seq k r|) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact (hF_seq_int.sub hI_seq_int).norm
    have h_ii_3 : IntervalIntegrable (fun r ↦ |I_seq k r - I_lim r|) volume 0 T := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
      exact (hI_seq_int.sub (hI_lim_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)).norm
    have h_mono :=
      intervalIntegral.integral_mono_on hT.le h_diff_ii ((h_ii_1.add h_ii_2).add h_ii_3)
      fun r _ ↦ show |F r - I_lim r| ≤
        |F r - F_seq k r| + |F_seq k r - I_seq k r| + |I_seq k r - I_lim r| by
      calc |F r - I_lim r|
          = |(F r - F_seq k r) + (F_seq k r - I_seq k r) + (I_seq k r - I_lim r)| := by
            congr 1; ring
        _ ≤ |(F r - F_seq k r) + (F_seq k r - I_seq k r)| + |I_seq k r - I_lim r| := abs_add_le _ _
        _ ≤ |F r - F_seq k r| + |F_seq k r - I_seq k r| + |I_seq k r - I_lim r| :=
            add_le_add (abs_add_le _ _) le_rfl
    have h_split_1 := intervalIntegral.integral_add (h_ii_1.add h_ii_2) h_ii_3
    have h_split_2 := intervalIntegral.integral_add h_ii_1 h_ii_2
    linarith [h_mono, h_split_1, h_split_2]
  have h_int_zero : ∫ r in (0 : ℝ)..T, |F r - I_lim r| = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hI123_tendsto
      (Eventually.of_forall h_le_all))
      (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ abs_nonneg _)
  have hae_zero : (fun r ↦ |F r - I_lim r|) =ᵐ[volume.restrict (Ioc 0 T)] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hT.le
      (ae_of_all _ fun _ ↦ abs_nonneg _) h_diff_ii).mp h_int_zero
  have hae_eq : ∀ᵐ r ∂volume.restrict (Icc 0 T), F r = I_lim r := by
    have h_sub_ae : (volume.restrict (Icc 0 T)) = (volume.restrict (Ioc 0 T)) :=
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm
    rw [h_sub_ae]
    filter_upwards [hae_zero] with r hr
    exact sub_eq_zero.mp (abs_eq_zero.mp hr)
  have h_cont_diff : ContinuousOn (fun r ↦ F r - I_lim r) (Icc 0 T) := hF_cont.sub hI_lim_cont
  have h_eq_on : ∀ r ∈ Icc 0 T, F r - I_lim r = 0 := by
    intro r hr
    by_contra hne
    have h_pos : 0 < |F r - I_lim r| := abs_pos.mpr hne
    have h_open := (h_cont_diff.continuousWithinAt hr).preimage_mem_nhdsWithin
      (Metric.ball_mem_nhds (F r - I_lim r) (half_pos h_pos))
    rcases Metric.nhdsWithin_basis_ball.mem_iff.mp h_open with ⟨δ, hδ, hball⟩
    let a := max 0 (r - δ / 2)
    let b := min T (r + δ / 2)
    have hab : a < b := by
      simp only [a, b, lt_min_iff, max_lt_iff]
      refine ⟨⟨hT, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hr.1, hr.2, hδ]
    have hsub_icc : Ioo a b ⊆ Metric.ball r δ ∩ Icc 0 T := fun x hx ↦ by
      refine ⟨?_, ⟨(le_max_left _ _).trans hx.1.le, hx.2.le.trans (min_le_left _ _)⟩⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [le_max_right (0 : ℝ) (r - δ / 2), min_le_right T (r + δ / 2),
        hx.1, hx.2]
    have hpos_meas : 0 < (volume.restrict (Icc 0 T)) (Ioo a b) := by
      have h_sub_0T : Ioo a b ⊆ Icc 0 T := fun x hx ↦ (hsub_icc hx).2
      rw [Measure.restrict_apply measurableSet_Ioo,
        inter_eq_self_of_subset_left h_sub_0T, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    have h_nonempty : (Ioo a b ∩ {x | F x = I_lim x}).Nonempty := by
      have h_compl_null : (volume.restrict (Icc 0 T)) {x | F x ≠ I_lim x} = 0 := ae_iff.mp hae_eq
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      have h_sub_compl : Ioo a b ⊆ {x | F x ≠ I_lim x} := fun x hx heq ↦
        Set.eq_empty_iff_forall_notMem.mp hem x ⟨hx, heq⟩
      exact hpos_meas.ne' (measure_mono_null h_sub_compl h_compl_null)
    obtain ⟨x, hx_ioo, hx_eq⟩ := h_nonempty
    have hx_mem : x ∈ Metric.ball r δ ∩ Icc 0 T := hsub_icc hx_ioo
    have hx_dist : dist (F x - I_lim x) (F r - I_lim r) < |F r - I_lim r| / 2 := hball hx_mem
    rw [hx_eq, sub_self, dist_zero_left, Real.norm_eq_abs] at hx_dist
    linarith
  exact sub_eq_zero.mp (h_eq_on t ⟨ht0, htT⟩)

/-- Lemma 5.10 (`main.tex` L1328–1378) indexed by `n ≥ 1`. -/
theorem volterra_stability_equation {T : ℝ} (hT : 0 < T) {K : ℝ → ℝ}
    (hK_nonneg : ∀ s ∈ Icc 0 T, 0 ≤ K s) (hK_int : IntegrableOn K (Icc 0 T))
    {f_seq : ℕ → ℝ → ℝ}
    (hf_seq_cadlag : ∀ n, IsCadlagOnIcc (fun u : I ↦ f_seq n ((u : ℝ) * T)))
    {f : ℝ → ℝ}
    (hf_rc : ∀ t ∈ Ico 0 T, ContinuousWithinAt f (Ici t) t)
    (hf_bv : BoundedVariationOn f (Icc 0 T))
    (hf_L1 : Tendsto (fun n ↦ ∫ t in (0 : ℝ)..T, |f_seq n t - f t|) atTop (𝓝 0))
    {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Icc 0 T))
    (hF_L1 : Tendsto (fun n ↦
      ∫ t in (0 : ℝ)..T, |discreteVolterraConv K T n (f_seq n) t - F t|) atTop (𝓝 0))
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    F t = ∫ s in (0 : ℝ)..t, K (t - s) * f s :=
  volterra_stability_subseq hT hK_nonneg hK_int (fun _ ↦ Nat.succ_pos _)
    (tendsto_add_atTop_nat 1) (fun n ↦ hf_seq_cadlag (n + 1)) hf_rc hf_bv
    (hf_L1.comp (tendsto_add_atTop_nat 1)) hF_cont
    (hF_L1.comp (tendsto_add_atTop_nat 1)) ht0 htT

end Papers.arxiv_2511_13554



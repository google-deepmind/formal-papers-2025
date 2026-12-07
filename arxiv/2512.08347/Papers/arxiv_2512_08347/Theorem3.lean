module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biagio Ricceri, "A constrained
   approximation theorem for integral functionals on $L^p$", arXiv:2512.08347,
   https://arxiv.org/abs/2512.08347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Papers.arxiv_2512_08347.Theorem1

import PaperLib.MeasureTheory.Constructions.FilippovSelection
import PaperLib.MeasureTheory.Constructions.MeasurableProjection
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Boundary-Constrained Approximation in $AC([a, b], E)$ (Theorem 3) and Non-RNP Counterexample

This module formalizes **Theorem 3** of Biagio Ricceri's *A constrained approximation theorem for
integral functionals on $L^p$* (`arXiv:2512.08347`, `arXiv:2512.08347v2`) together with its
finite-dimensional specialization and a genuine separable Banach counterexample on
$C_0(\mathbb{N}, \mathbb{R})$:

1. **Constrained approximation on $L^p(T, E)$ without Carathéodory limit regularity**
   (`Papers.«arxiv-2512.08347».constrained_approximation_lp_of_pointwise_limit`):
   using Sainte-Beuve–Aumann measurable selection on Polish Banach spaces, Theorem 1 remains valid
   when the pointwise limit $f$ of Carathéodory integrands $\{f_n\}$ is merely product-measurable
   rather than Carathéodory.
2. **Norm properties of $AC([a, b], E)$**
   (`Papers.«arxiv-2512.08347».isAbsolutelyContinuousOn_imp_absolutelyContinuousOnInterval`,
   `Papers.«arxiv-2512.08347».acNorm_eq_zero_iff`):
   Bochner-absolutely-continuous curves are interval-absolutely-continuous and `acNorm a b u = 0`
   characterizes vanishing on $[a, b]$.
3. **Theorem 3 on Bochner-absolutely-continuous curves and finite-dimensional spaces**
   (`Papers.«arxiv-2512.08347».constrained_approximation_bochner_ac`,
   `Papers.«arxiv-2512.08347».constrained_approximation_ac_of_finiteDimensional`):
   boundary-value and derivative-integral constrained approximation in $AC([a, b], E)$ under
   standard Lean axioms.
4. **Separable non-RNP counterexample on $C_0(\mathbb{N}, \mathbb{R})$**
   (`Papers.«arxiv-2512.08347».rnpCounterexampleCurve`,
   `Papers.«arxiv-2512.08347».le_eVariationOn_sub_rnpCounterexampleCurve`):
   an explicit $1$-Lipschitz (hence `AbsolutelyContinuousOnInterval`) curve into the separable
   real Banach space $C_0(\mathbb{N}, \mathbb{R})$ that is nowhere Fréchet differentiable on
   $\mathbb{R}$ and lies at total-variation distance at least $2 / \pi$ from every Bochner
   absolutely continuous curve on $[0, 1]$.

## Source correspondence

- `approx.tex` (lines 160–203):
  - Theorem 3 (Bochner $AC([a, b], E)$):
    `Papers.«arxiv-2512.08347».constrained_approximation_bochner_ac`
  - Theorem 3 (finite-dimensional $AC([a, b], E)$):
    `Papers.«arxiv-2512.08347».constrained_approximation_ac_of_finiteDimensional`

## Formalization notes

See `Papers/arxiv-2512.08347/README.md` (`## Formalization Notes`) for
`Papers.«arxiv-2512.08347».rnpCounterexampleCurve` and
`Papers.«arxiv-2512.08347».le_eVariationOn_sub_rnpCounterexampleCurve`.
-/

public section

namespace Papers.arxiv_2512_08347

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology ZeroAtInfty

/-! ### 1. Constrained Approximation on $L^p(T, E)$ for Pointwise Limits -/

section PointwiseLimitLp

private noncomputable def lpPiece {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] {p : ℝ} (B : Set T) (hB : MeasurableSet B)
    (z : Lp E (ENNReal.ofReal p) μ) : Lp E (ENNReal.ofReal p) μ :=
  ((Lp.memLp z).indicator hB.nullMeasurableSet).toLp (B.indicator z)

private lemma lpPiece_coeFn {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] {p : ℝ} (B : Set T) (hB : MeasurableSet B)
    (z : Lp E (ENNReal.ofReal p) μ) :
    (lpPiece B hB z : T → E) =ᵐ[μ] B.indicator z :=
  MemLp.coeFn_toLp _

private lemma one_le_real_of_fact {p : ℝ} [hp : Fact (1 ≤ ENNReal.ofReal p)] : 1 ≤ p := by
  by_contra hlt
  have hlt1 : p < 1 := lt_of_not_ge hlt
  have hlt_enn : ENNReal.ofReal p < 1 := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hlt1
  exact hlt_enn.not_ge hp.out

private lemma ennreal_ofReal_ne_zero {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    ENNReal.ofReal p ≠ 0 :=
  (ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le one_le_real_of_fact)).ne'

private lemma toReal_ennreal_ofReal {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] :
    (ENNReal.ofReal p).toReal = p :=
  ENNReal.toReal_ofReal (zero_le_one.trans one_le_real_of_fact)

private lemma integrable_norm_rpow_of_lp {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (u : Lp E (ENNReal.ofReal p) μ) :
    Integrable (fun t ↦ ‖u t‖ ^ p) μ := by
  have h1 := (Lp.memLp u).norm_rpow ennreal_ofReal_ne_zero ENNReal.ofReal_ne_top
  rw [toReal_ennreal_ofReal, memLp_one_iff_integrable] at h1
  exact h1

private lemma integrable_comp_of_pointwise_limit {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {f_seq : ℕ → T → E → ℝ} (hf_seq : ∀ n, IsCaratheodoryIntegrand (f_seq n))
    {f : T → E → ℝ} (hlim : ∀ t : T, ∀ x : E, Tendsto (fun n ↦ f_seq n t x) atTop (𝓝 (f t x)))
    {M : T → ℝ} (hM : Integrable M μ) {c : ℝ} (hc : 0 ≤ c)
    (hbound_lim : ∀ᵐ t ∂μ, ∀ x : E, |f t x| ≤ M t)
    (z : Lp E (ENNReal.ofReal p) μ) :
    Integrable (fun t ↦ f t (z t)) μ := by
  have haesm : AEStronglyMeasurable (fun t ↦ f t (z t)) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (hf_seq n).aestronglyMeasurable_comp_of_forall (Lp.aestronglyMeasurable z))
      (Filter.Eventually.of_forall fun t ↦ hlim t (z t))
  have hdom : Integrable (fun t ↦ M t + c * ‖z t‖ ^ p) μ :=
    hM.add ((integrable_norm_rpow_of_lp z).const_mul c)
  refine hdom.mono' haesm ?_
  filter_upwards [hbound_lim] with t ht
  rw [Real.norm_eq_abs]
  exact (ht (z t)).trans
    (le_add_of_nonneg_right (mul_nonneg hc (Real.rpow_nonneg (norm_nonneg (z t)) p)))

private lemma hasNoGlobalExtrema_integralFunctional_of_pointwise_limit {T E : Type*}
    [MeasurableSpace T] {μ : Measure T} [SigmaFinite μ]
    [NormedAddCommGroup E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    {f_seq : ℕ → T → E → ℝ} (hf_seq : ∀ n, IsCaratheodoryIntegrand (f_seq n))
    {f : T → E → ℝ} (hlim : ∀ t : T, ∀ x : E, Tendsto (fun n ↦ f_seq n t x) atTop (𝓝 (f t x)))
    {M : T → ℝ} (hM : Integrable M μ)
    (hbound_lim : ∀ᵐ t ∂μ, ∀ x : E, |f t x| ≤ M t)
    (hD : 0 < μ (noGlobalExtremaSet f)) :
    HasNoGlobalExtrema (integralFunctional μ p f) := by
  classical
  have hf_int : ∀ z : Lp E (ENNReal.ofReal p) μ, Integrable (fun t ↦ f t (z t)) μ :=
    fun z ↦ integrable_comp_of_pointwise_limit hf_seq hlim hM le_rfl hbound_lim z
  borelize E
  rw [hasNoGlobalExtrema_iff_forall_exists_lt_and_gt]
  intro v
  have hf_unc : Measurable (uncurry f) :=
    measurable_of_tendsto_metrizable (fun n ↦ (hf_seq n).measurable_uncurry)
      (tendsto_pi_nhds.mpr fun q ↦ hlim q.1 q.2)
  let v₀ : T → E := (Lp.aestronglyMeasurable v).mk v
  have hv₀_meas : Measurable v₀ := (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable
  have hv₀_ae : v₀ =ᵐ[μ] v := (Lp.aestronglyMeasurable v).ae_eq_mk.symm
  have hfv₀_meas : Measurable (fun t ↦ f t (v₀ t)) :=
    hf_unc.comp (measurable_id.prodMk hv₀_meas)
  let Φ₁ : T → Set E := fun t ↦ {x : E | f t x < f t (v₀ t)}
  let Φ₂ : T → Set E := fun t ↦ {x : E | f t (v₀ t) < f t x}
  have hG₁ : MeasurableSet (SetValuedMap.graph Φ₁) := by
    have heq : SetValuedMap.graph Φ₁ = {q : T × E | uncurry f q < f q.1 (v₀ q.1)} := by
      ext q
      simp [SetValuedMap.mem_graph_iff, Φ₁, uncurry]
    rw [heq]
    exact measurableSet_lt hf_unc (hfv₀_meas.comp measurable_fst)
  have hG₂ : MeasurableSet (SetValuedMap.graph Φ₂) := by
    have heq : SetValuedMap.graph Φ₂ = {q : T × E | f q.1 (v₀ q.1) < uncurry f q} := by
      ext q
      simp [SetValuedMap.mem_graph_iff, Φ₂, uncurry]
    rw [heq]
    exact measurableSet_lt (hfv₀_meas.comp measurable_fst) hf_unc
  obtain ⟨g₁, hg₁_meas, hg₁_ae⟩ :=
    MeasureTheory.exists_measurable_ae_mem_dom_of_measurableSet_graph μ hG₁
  obtain ⟨g₂, hg₂_meas, hg₂_ae⟩ :=
    MeasureTheory.exists_measurable_ae_mem_dom_of_measurableSet_graph μ hG₂
  let D_dom : Set T := SetValuedMap.dom Φ₁ ∩ SetValuedMap.dom Φ₂
  have hD_dom_nm : NullMeasurableSet D_dom μ :=
    (MeasureTheory.nullMeasurableSet_dom_of_measurableSet_graph μ hG₁).inter
      (MeasureTheory.nullMeasurableSet_dom_of_measurableSet_graph μ hG₂)
  have hD_sub : noGlobalExtremaSet f ⊆ D_dom := by
    intro t ht
    rw [mem_noGlobalExtremaSet_iff, hasNoGlobalExtrema_iff_forall_exists_lt_and_gt] at ht
    obtain ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩ := ht (v₀ t)
    exact ⟨SetValuedMap.mem_dom_iff.mpr ⟨x₀, hx₀⟩, SetValuedMap.mem_dom_iff.mpr ⟨x₁, hx₁⟩⟩
  obtain ⟨D₀, hD₀_sub, hD₀_meas, hD₀_ae⟩ := hD_dom_nm.exists_measurable_subset_ae_eq
  have hD₀_pos : 0 < μ D₀ := by
    rw [measure_congr hD₀_ae]
    exact hD.trans_le (measure_mono hD_sub)
  let T_seq : ℕ → Set T := MeasureTheory.spanningSets μ
  let A_pair : ℕ × ℕ → Set T := fun ⟨m, k⟩ ↦
    D₀ ∩ T_seq m ∩ {t : T | ‖g₁ t‖ ≤ (k : ℝ)} ∩ {t : T | ‖g₂ t‖ ≤ (k : ℝ)}
  have hD₀_union : D₀ = ⋃ q : ℕ × ℕ, A_pair q := by
    ext t
    simp only [A_pair, mem_iUnion, mem_inter_iff, mem_ofPred_eq, Prod.exists]
    constructor
    · intro htD₀
      have htU : t ∈ ⋃ m, T_seq m := by rw [iUnion_spanningSets μ]; trivial
      obtain ⟨m, hm⟩ := mem_iUnion.mp htU
      refine ⟨m, Nat.ceil (max ‖g₁ t‖ ‖g₂ t‖), ⟨⟨⟨htD₀, hm⟩, ?_⟩, ?_⟩⟩
      · exact (le_max_left _ _).trans (Nat.le_ceil _)
      · exact (le_max_right _ _).trans (Nat.le_ceil _)
    · rintro ⟨_, _, ⟨⟨⟨htD₀, _⟩, _⟩, _⟩⟩
      exact htD₀
  have hex_pair : ∃ q : ℕ × ℕ, 0 < μ (A_pair q) := by
    by_contra hno
    push Not at hno
    have h0 : μ D₀ = 0 := by
      rw [hD₀_union]
      exact measure_iUnion_null fun q ↦ nonpos_iff_eq_zero.mp (hno q)
    exact hD₀_pos.ne' h0
  obtain ⟨⟨m₀, k₀⟩, hA_pos⟩ := hex_pair
  let A : Set T := A_pair (m₀, k₀)
  have hA_meas : MeasurableSet A :=
    (((hD₀_meas.inter (measurableSet_spanningSets μ m₀)).inter
      (measurableSet_le (continuous_norm.measurable.comp hg₁_meas) measurable_const)).inter
      (measurableSet_le (continuous_norm.measurable.comp hg₂_meas) measurable_const))
  have hA_fin : μ A < ⊤ :=
    (measure_mono (inter_subset_left.trans (inter_subset_left.trans inter_subset_right))).trans_lt
      (measure_spanningSets_lt_top μ m₀)
  have h_const_memLp : MemLp (A.indicator fun _ : T ↦ (k₀ : ℝ)) (ENNReal.ofReal p) μ :=
    memLp_indicator_const (ENNReal.ofReal p) hA_meas.nullMeasurableSet (k₀ : ℝ) (Or.inr hA_fin.ne)
  have hg₁_ind_memLp : MemLp (A.indicator g₁) (ENNReal.ofReal p) μ := by
    refine h_const_memLp.mono'
      (hg₁_meas.stronglyMeasurable.aestronglyMeasurable.indicator hA_meas)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases htA : t ∈ A
    · rw [indicator_of_mem htA, indicator_of_mem htA]
      exact htA.1.2
    · simp [htA]
  have hg₂_ind_memLp : MemLp (A.indicator g₂) (ENNReal.ofReal p) μ := by
    refine h_const_memLp.mono'
      (hg₂_meas.stronglyMeasurable.aestronglyMeasurable.indicator hA_meas)
      (Filter.Eventually.of_forall fun t ↦ ?_)
    by_cases htA : t ∈ A
    · rw [indicator_of_mem htA, indicator_of_mem htA]
      exact htA.2
    · simp [htA]
  let w₁ : Lp E (ENNReal.ofReal p) μ :=
    lpPiece Aᶜ hA_meas.compl v + hg₁_ind_memLp.toLp (A.indicator g₁)
  let w₂ : Lp E (ENNReal.ofReal p) μ :=
    lpPiece Aᶜ hA_meas.compl v + hg₂_ind_memLp.toLp (A.indicator g₂)
  have hw₁_ae : ∀ᵐ t ∂μ, w₁ t = if t ∈ A then g₁ t else v₀ t := by
    filter_upwards [Lp.coeFn_add (lpPiece Aᶜ hA_meas.compl v)
        (hg₁_ind_memLp.toLp (A.indicator g₁)),
      lpPiece_coeFn Aᶜ hA_meas.compl v, hg₁_ind_memLp.coeFn_toLp, hv₀_ae]
      with t hadd hAc hg₁_coe hv_eq
    rw [hadd, Pi.add_apply, hAc, hg₁_coe]
    by_cases htA : t ∈ A
    · have htAc : t ∉ Aᶜ := notMem_compl_iff.mpr htA
      simp [htA, htAc]
    · have htAc : t ∈ Aᶜ := htA
      simp [htA, htAc, hv_eq]
  have hw₂_ae : ∀ᵐ t ∂μ, w₂ t = if t ∈ A then g₂ t else v₀ t := by
    filter_upwards [Lp.coeFn_add (lpPiece Aᶜ hA_meas.compl v)
        (hg₂_ind_memLp.toLp (A.indicator g₂)),
      lpPiece_coeFn Aᶜ hA_meas.compl v, hg₂_ind_memLp.coeFn_toLp, hv₀_ae]
      with t hadd hAc hg₂_coe hv_eq
    rw [hadd, Pi.add_apply, hAc, hg₂_coe]
    by_cases htA : t ∈ A
    · have htAc : t ∉ Aᶜ := notMem_compl_iff.mpr htA
      simp [htA, htAc]
    · have htAc : t ∈ Aᶜ := htA
      simp [htA, htAc, hv_eq]
  refine ⟨⟨w₁, ?_⟩, ⟨w₂, ?_⟩⟩
  · have h_le_ae : (fun t ↦ f t (w₁ t)) ≤ᵐ[μ] fun t ↦ f t (v t) := by
      filter_upwards [hw₁_ae, hv₀_ae, hg₁_ae] with t hw1 hv0 hg1
      rw [hw1, ← hv0]
      split_ifs with htA
      · exact (hg1 (hD₀_sub htA.1.1.1).1).le
      · exact le_rfl
    have h_ne_ae : ¬ ((fun t ↦ f t (w₁ t)) =ᵐ[μ] fun t ↦ f t (v t)) := by
      intro hae
      have h_zero : ∀ᵐ t ∂μ, t ∉ A := by
        filter_upwards [hae, hw₁_ae, hv₀_ae, hg₁_ae] with t heq hw1 hv0 hg1 htA
        have hlt : f t (g₁ t) < f t (v₀ t) := hg1 (hD₀_sub htA.1.1.1).1
        rw [hw1, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot htA), ← hv0] at heq
        exact hlt.ne heq
      have hμA0 : μ A = 0 := by
        simpa only [Classical.not_not, ofPred_mem_eq] using ae_iff.mp h_zero
      exact hA_pos.ne' hμA0
    rw [integralFunctional_apply, integralFunctional_apply]
    refine lt_of_le_of_ne (integral_mono_ae (hf_int w₁) (hf_int v) h_le_ae) fun heq ↦
      h_ne_ae ?_
    have h0 : ∫ t, (f t (v t) - f t (w₁ t)) ∂μ = 0 := by
      rw [integral_sub (hf_int v) (hf_int w₁), heq, sub_self]
    have hae0 : (fun t ↦ f t (v t) - f t (w₁ t)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (h_le_ae.mono fun _ ht ↦ sub_nonneg.mpr ht)
        ((hf_int v).sub (hf_int w₁))).mp h0
    exact hae0.mono fun _ ht ↦ (sub_eq_zero.mp ht).symm
  · have h_le_ae : (fun t ↦ f t (v t)) ≤ᵐ[μ] fun t ↦ f t (w₂ t) := by
      filter_upwards [hw₂_ae, hv₀_ae, hg₂_ae] with t hw2 hv0 hg2
      rw [hw2, ← hv0]
      split_ifs with htA
      · exact (hg2 (hD₀_sub htA.1.1.1).2).le
      · exact le_rfl
    have h_ne_ae : ¬ ((fun t ↦ f t (v t)) =ᵐ[μ] fun t ↦ f t (w₂ t)) := by
      intro hae
      have h_zero : ∀ᵐ t ∂μ, t ∉ A := by
        filter_upwards [hae, hw₂_ae, hv₀_ae, hg₂_ae] with t heq hw2 hv0 hg2 htA
        have hlt : f t (v₀ t) < f t (g₂ t) := hg2 (hD₀_sub htA.1.1.1).2
        rw [hw2, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot htA), ← hv0] at heq
        exact hlt.ne heq
      have hμA0 : μ A = 0 := by
        simpa only [Classical.not_not, ofPred_mem_eq] using ae_iff.mp h_zero
      exact hA_pos.ne' hμA0
    rw [integralFunctional_apply, integralFunctional_apply]
    refine lt_of_le_of_ne (integral_mono_ae (hf_int v) (hf_int w₂) h_le_ae) fun heq ↦
      h_ne_ae ?_
    have h0 : ∫ t, (f t (w₂ t) - f t (v t)) ∂μ = 0 := by
      rw [integral_sub (hf_int w₂) (hf_int v), heq, sub_self]
    have hae0 : (fun t ↦ f t (w₂ t) - f t (v t)) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (h_le_ae.mono fun _ ht ↦ sub_nonneg.mpr ht)
        ((hf_int w₂).sub (hf_int v))).mp h0
    exact hae0.mono fun _ ht ↦ (sub_eq_zero.mp ht).symm

/-- **Constrained approximation on $L^p(T, E)$ without Carathéodory limit regularity**:
on a Polish Banach space $E$ and a $\sigma$-finite atomless measure space $(T, \mu)$, if $\{f_n\}$
is a sequence of Carathéodory integrands dominated by $M(t) + c\lVert x \rVert^p$ and converging
pointwise on $T \times E$ to a function $f$ satisfying $|f(t, x)| \le M(t)$ a.e. and
$\mu(D_f) > 0$, then for every $V \in \mathcal{V}(L^p(T, E))$, $u \in V$, and $\lambda_n \to
J_f(u)$, there exist $u_n \in V$ converging to $u$ in $L^p(T, E)$ and $N \in \mathbb{N}$ such that
$J_{f_n}(u_n) = \lambda_n$ for all $n \ge N$. -/
theorem constrained_approximation_lp_of_pointwise_limit {T E : Type*} [MeasurableSpace T]
    {μ : Measure T} [SigmaFinite μ] [IsAtomless μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {p : ℝ} (hp : 1 ≤ p)
    {f_seq : ℕ → T → E → ℝ} (hf_seq : ∀ n, IsCaratheodoryIntegrand (f_seq n))
    {M : T → ℝ} (hM : Integrable M μ) {c : ℝ} (hc : 0 ≤ c)
    (hbound_seq : ∀ n, ∀ᵐ t ∂μ, ∀ x : E, |f_seq n t x| ≤ M t + c * ‖x‖ ^ p)
    {f : T → E → ℝ}
    (hlim : ∀ t : T, ∀ x : E, Tendsto (fun n ↦ f_seq n t x) atTop (𝓝 (f t x)))
    (hbound_lim : ∀ᵐ t ∂μ, ∀ x : E, |f t x| ≤ M t)
    (hD : 0 < μ (noGlobalExtremaSet f))
    {V : Set (Lp E (ENNReal.ofReal p) μ)} (hV : V ∈ subLipschitzLevelFamily μ p hp E)
    {u : Lp E (ENNReal.ofReal p) μ} (hu : u ∈ V)
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop (𝓝 (integralFunctional μ p f u))) :
    let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
    ∃ (u_seq : ℕ → Lp E (ENNReal.ofReal p) μ) (N : ℕ),
      (∀ n, u_seq n ∈ V) ∧
      Tendsto u_seq atTop (𝓝 u) ∧
      ∀ n ≥ N, integralFunctional μ p (f_seq n) (u_seq n) = lam n := by
  classical
  let _ : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ennreal_ofReal hp
  obtain ⟨R, C_R, hCR_pos, hR_cont, hR_mem, hR_fix, hR_lip⟩ :=
    exists_lipschitz_retraction_onto_subLipschitzLevelFamily hp hV
  rw [mem_subLipschitzLevelFamily_iff hp] at hV
  obtain ⟨Ψ, g, L, hg_mem, hLΨ, hLip, rfl⟩ := hV
  have hf_int : ∀ z : Lp E (ENNReal.ofReal p) μ, Integrable (fun t ↦ f t (z t)) μ :=
    fun z ↦ integrable_comp_of_pointwise_limit hf_seq hlim hM hc hbound_lim z
  have hV_mem : {v : Lp E (ENNReal.ofReal p) μ | Ψ v = integralFunctional μ p g v} ∈
      subLipschitzLevelFamily μ p hp E :=
    (mem_subLipschitzLevelFamily_iff hp).mpr ⟨Ψ, g, L, hg_mem, hLΨ, hLip, rfl⟩
  have h_noext :=
    hasNoGlobalExtrema_integralFunctional_of_pointwise_limit (p := p) hf_seq hlim hM hbound_lim hD
  obtain ⟨⟨w_lo, hw_lo⟩, ⟨w_hi, hw_hi⟩⟩ :=
    (hasNoGlobalExtrema_iff_forall_exists_lt_and_gt (integralFunctional μ p f)).mp h_noext u
  let η_lo : ℝ := (integralFunctional μ p f u - integralFunctional μ p f w_lo) / 2
  let η_hi : ℝ := (integralFunctional μ p f w_hi - integralFunctional μ p f u) / 2
  obtain ⟨w_loV, hw_loV, h_abs_lo⟩ :=
    exists_mem_subLipschitzLevelFamily_abs_integral_sub_lt hp hV_mem hf_int hM hbound_lim w_lo
      (by positivity : 0 < η_lo)
  obtain ⟨w_hiV, hw_hiV, h_abs_hi⟩ :=
    exists_mem_subLipschitzLevelFamily_abs_integral_sub_lt hp hV_mem hf_int hM hbound_lim w_hi
      (by positivity : 0 < η_hi)
  have hJ_loV : integralFunctional μ p f w_loV < integralFunctional μ p f u := by
    dsimp only [η_lo] at h_abs_lo
    linarith [(abs_lt.mp h_abs_lo).2]
  have hJ_hiV : integralFunctional μ p f u < integralFunctional μ p f w_hiV := by
    dsimp only [η_hi] at h_abs_hi
    linarith [(abs_lt.mp h_abs_hi).1]
  have h_stage : ∀ k : ℕ, ∃ N_k : ℕ,
      ∀ n ≥ N_k, ∃ v : Lp E (ENNReal.ofReal p) μ,
        Ψ v = integralFunctional μ p g v ∧
        ‖v - u‖ < (1 : ℝ) / (k + 1) ∧
        integralFunctional μ p (f_seq n) v = lam n := by
    intro k
    let δ_k : ℝ := (1 : ℝ) / ((k + 1 : ℕ) * C_R)
    have hδ_k : 0 < δ_k := by positivity
    obtain ⟨v_lo, hv_lo_mem, hv_lo_norm, hv_lo_J⟩ :=
      exists_mem_subLipschitzLevelFamily_norm_sub_lt_and_integral_lt hp
        Ψ g hg_mem hf_int hu hw_loV hJ_loV hδ_k
    obtain ⟨v_hi, hv_hi_mem, hv_hi_norm, hv_hi_J⟩ :=
      exists_mem_subLipschitzLevelFamily_norm_sub_lt_and_integral_gt hp
        Ψ g hg_mem hf_int hu hw_hiV hJ_hiV hδ_k
    have htend_lo : Tendsto (fun n ↦ integralFunctional μ p (f_seq n) v_lo)
        atTop (𝓝 (integralFunctional μ p f v_lo)) :=
      tendsto_integralFunctional_of_pointwise hp hf_seq hM hbound_seq hlim v_lo
    have htend_hi : Tendsto (fun n ↦ integralFunctional μ p (f_seq n) v_hi)
        atTop (𝓝 (integralFunctional μ p f v_hi)) :=
      tendsto_integralFunctional_of_pointwise hp hf_seq hM hbound_seq hlim v_hi
    have hev_lo : ∀ᶠ n in atTop, integralFunctional μ p (f_seq n) v_lo ≤ lam n :=
      (htend_lo.eventually_lt hlam hv_lo_J).mono fun _ h ↦ h.le
    have hev_hi : ∀ᶠ n in atTop, lam n ≤ integralFunctional μ p (f_seq n) v_hi :=
      (hlam.eventually_lt htend_hi hv_hi_J).mono fun _ h ↦ h.le
    obtain ⟨N_k, hN_k⟩ := eventually_atTop.mp (hev_lo.and hev_hi)
    refine ⟨N_k, fun n hn ↦ ?_⟩
    obtain ⟨h_lo_le, h_hi_ge⟩ := hN_k n hn
    let γ : ℝ → Lp E (ENNReal.ofReal p) μ :=
      fun s ↦ R ((1 - s) • v_lo + s • v_hi)
    have hγ_cont : Continuous γ :=
      hR_cont.comp (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    have hfn_cont : Continuous (integralFunctional μ p (f_seq n)) :=
      continuous_integralFunctional_of_bound hp (hf_seq n) hM (hbound_seq n)
    have h_comp_cont : Continuous (fun s ↦ integralFunctional μ p (f_seq n) (γ s)) :=
      hfn_cont.comp hγ_cont
    have hγ0 : γ 0 = v_lo := by
      dsimp only [γ]
      rw [sub_zero, one_smul, zero_smul, add_zero]
      exact hR_fix v_lo hv_lo_mem
    have hγ1 : γ 1 = v_hi := by
      dsimp only [γ]
      rw [sub_self, zero_smul, one_smul, zero_add]
      exact hR_fix v_hi hv_hi_mem
    have hiv : lam n ∈ (fun s ↦ integralFunctional μ p (f_seq n) (γ s)) '' Icc (0 : ℝ) 1 :=
      intermediate_value_Icc zero_le_one (h_comp_cont.continuousOn.mono (subset_univ _))
        ⟨by rw [hγ0]; exact h_lo_le, by rw [hγ1]; exact h_hi_ge⟩
    obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := hiv
    refine ⟨γ s₀, hR_mem _, ?_, hs₀_eq⟩
    have hu_fix : R u = u := hR_fix u hu
    have h_seg_norm : ‖((1 - s₀) • v_lo + s₀ • v_hi) - u‖ < δ_k := by
      have hs0 : 0 ≤ s₀ := hs₀_mem.1
      have hs1 : 0 ≤ 1 - s₀ := sub_nonneg.mpr hs₀_mem.2
      have h_eq : ((1 - s₀) • v_lo + s₀ • v_hi) - u =
          (1 - s₀) • (v_lo - u) + s₀ • (v_hi - u) := by
        module
      rw [h_eq]
      calc ‖(1 - s₀) • (v_lo - u) + s₀ • (v_hi - u)‖
          ≤ ‖(1 - s₀) • (v_lo - u)‖ + ‖s₀ • (v_hi - u)‖ := norm_add_le _ _
        _ = (1 - s₀) * ‖v_lo - u‖ + s₀ * ‖v_hi - u‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg hs1, abs_of_nonneg hs0]
        _ < (1 - s₀) * δ_k + s₀ * δ_k := by
            rcases eq_or_lt_of_le hs0 with rfl | hs0_pos
            · simp [hv_lo_norm]
            · rcases eq_or_lt_of_le hs₀_mem.2 with rfl | hs1_lt
              · simp [hv_hi_norm]
              · exact add_lt_add (mul_lt_mul_of_pos_left hv_lo_norm (sub_pos.mpr hs1_lt))
                  (mul_lt_mul_of_pos_left hv_hi_norm hs0_pos)
        _ = δ_k := by ring
    calc ‖γ s₀ - u‖ = ‖R ((1 - s₀) • v_lo + s₀ • v_hi) - R u‖ := by rw [hu_fix]
      _ ≤ C_R * ‖((1 - s₀) • v_lo + s₀ • v_hi) - u‖ := hR_lip _ _
      _ < C_R * δ_k := mul_lt_mul_of_pos_left h_seg_norm hCR_pos
      _ = (1 : ℝ) / (k + 1) := by
          dsimp only [δ_k]
          push_cast
          field_simp [hCR_pos.ne']
  choose N_raw hN_raw using h_stage
  let M_seq : ℕ → ℕ := Nat.rec (N_raw 0) (fun k prev ↦ max (prev + 1) (N_raw (k + 1)))
  have hM_strict : StrictMono M_seq := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp only [M_seq]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hM_ge : ∀ k, N_raw k ≤ M_seq k := fun k ↦ by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  let choice_fn : ℕ → ℕ → Lp E (ENNReal.ofReal p) μ := fun k n ↦
    @dite _ (M_seq k ≤ n) (Nat.decLe _ _)
      (fun hn ↦ Classical.choose (hN_raw k n ((hM_ge k).trans hn))) (fun _ ↦ u)
  have hchoice_spec : ∀ k n, M_seq k ≤ n →
      Ψ (choice_fn k n) = integralFunctional μ p g (choice_fn k n) ∧
      ‖choice_fn k n - u‖ < (1 : ℝ) / (k + 1) ∧
      integralFunctional μ p (f_seq n) (choice_fn k n) = lam n := fun k n hn ↦ by
    dsimp only [choice_fn]
    rw [dite_eq_left hn]
    exact Classical.choose_spec (hN_raw k n ((hM_ge k).trans hn))
  let stage : ℕ → ℕ := fun n ↦ sSup {k : ℕ | M_seq k ≤ n}
  have h_stage_le : ∀ n, M_seq 0 ≤ n →
      M_seq (stage n) ≤ n ∧ ∀ k, M_seq k ≤ n → k ≤ stage n := by
    intro n hn0
    let S : Set ℕ := {k : ℕ | M_seq k ≤ n}
    have hS_ne : S.Nonempty := ⟨0, hn0⟩
    have hS_bdd : BddAbove S := ⟨n, fun k (hk : M_seq k ≤ n) ↦
      (hM_strict.id_le k).trans hk⟩
    exact ⟨Nat.sSup_mem hS_ne hS_bdd, fun k hk ↦ le_csSup hS_bdd hk⟩
  let u_seq : ℕ → Lp E (ENNReal.ofReal p) μ := fun n ↦
    @dite _ (M_seq 0 ≤ n) (Nat.decLe _ _) (fun _ ↦ choice_fn (stage n) n) (fun _ ↦ u)
  refine ⟨u_seq, M_seq 0, fun n ↦ ?_, ?_, fun n hn ↦ ?_⟩
  · dsimp only [u_seq]
    rcases le_or_gt (M_seq 0) n with hn0 | hn0
    · rw [dite_eq_left hn0]
      exact (hchoice_spec (stage n) n (h_stage_le n hn0).1).1
    · rw [dite_eq_right hn0.not_ge]
      exact hu
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have htend0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Metric.tendsto_atTop] at htend0 ⊢
    intro ε hε
    obtain ⟨K, hK⟩ := htend0 ε hε
    refine ⟨M_seq K, fun n hn ↦ ?_⟩
    have hn0 : M_seq 0 ≤ n := (hM_strict.monotone (Nat.zero_le K)).trans hn
    have hst := h_stage_le n hn0
    have hK_le : K ≤ stage n := hst.2 K hn
    have h_norm : ‖u_seq n - u‖ < (1 : ℝ) / (stage n + 1) := by
      dsimp only [u_seq]
      rw [dite_eq_left hn0]
      exact (hchoice_spec (stage n) n hst.1).2.1
    have h_small : (1 : ℝ) / (stage n + 1) < ε := by
      have hK_dist := hK (stage n) hK_le
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hK_dist
      exact hK_dist
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact h_norm.trans h_small
  · dsimp only [u_seq]
    rw [dite_eq_left hn]
    exact (hchoice_spec (stage n) n (h_stage_le n hn).1).2.2

end PointwiseLimitLp

/-! ### 2. Norm Properties of $AC([a, b], E)$ -/

section ACNormProperties

/-- Every Bochner-absolutely-continuous curve `ODE.IsAbsolutelyContinuousOn u a b` (`a ≤ b`) is
interval-absolutely-continuous (`AbsolutelyContinuousOnInterval u a b`). -/
theorem isAbsolutelyContinuousOn_imp_absolutelyContinuousOnInterval {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hu : ODE.IsAbsolutelyContinuousOn u a b) :
    AbsolutelyContinuousOnInterval u a b := by
  obtain ⟨v, hv, hrep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hu
  have hconst : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ u a) a b :=
    (LipschitzWith.const (u a)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hint : AbsolutelyContinuousOnInterval (fun t ↦ ∫ s in a..t, v s) a b :=
    hv.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  exact (hconst.add hint).congr fun t ht ↦ (hrep t (uIcc_of_le hab ▸ ht)).symm

/-- On a Banach space $E$, `acNorm a b u = 0` for a Bochner-absolutely-continuous curve $u$ on
$[a, b]$ ($a \le b$) holds if and only if $u(t) = 0$ for every $t \in [a, b]$. -/
theorem acNorm_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) {u : ℝ → E} (hu : ODE.IsAbsolutelyContinuousOn u a b) :
    acNorm a b u = 0 ↔ ∀ t ∈ Icc a b, u t = 0 := by
  rw [acNorm_def]
  constructor
  · intro h0
    have hint_nn : 0 ≤ ∫ t in a..b, ‖deriv u t‖ :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _
    have hua0 : ‖u a‖ = 0 := by linarith [norm_nonneg (u a)]
    have hua : u a = 0 := norm_eq_zero.mp hua0
    have hint0 : ∫ t in a..b, ‖deriv u t‖ = 0 := by linarith [norm_nonneg (u a)]
    obtain ⟨v, hv, hrep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hu
    have hae_Icc : ∀ᵐ t ∂(volume.restrict (Icc a b)), deriv u t = v t :=
      (ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab hv hrep).mono fun _ ht ↦ ht.deriv
    have hae_Ioc : ∀ᵐ t ∂(volume.restrict (Ioc a b)), ‖deriv u t‖ = ‖v t‖ :=
      Filter.Eventually.mono (ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hae_Icc)
        fun _ ht ↦ congrArg norm ht
    rw [intervalIntegral.integral_of_le hab] at hint0
    have hv_norm0 : ∫ t in Ioc a b, ‖v t‖ = 0 := by
      rw [← integral_congr_ae hae_Ioc]
      exact hint0
    have hv_int_Ioc : IntegrableOn (fun t ↦ ‖v t‖) (Ioc a b) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hv).norm
    have hv_ae0 : (fun t ↦ ‖v t‖) =ᵐ[volume.restrict (Ioc a b)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hv_int_Ioc).mp hv_norm0
    intro t ht
    rw [hrep t ht, hua, zero_add, intervalIntegral.integral_of_le ht.1]
    have hv_sub0 : v =ᵐ[volume.restrict (Ioc a t)] 0 := by
      have hsub : ∀ᵐ s ∂(volume.restrict (Ioc a t)), ‖v s‖ = 0 :=
        ae_mono (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl) hv_ae0
      exact Filter.Eventually.mono hsub fun _ hs ↦ norm_eq_zero.mp hs
    rw [integral_congr_ae hv_sub0]
    simp
  · intro hu0
    have hua : u a = 0 := hu0 a ⟨le_rfl, hab⟩
    rw [hua, norm_zero, zero_add]
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact intervalIntegral.integral_same
    · rw [intervalIntegral.integral_of_le hab]
      have hae_Ioo : ∀ t ∈ Ioo a b, ‖deriv u t‖ = 0 := by
        intro t ht
        have hev : u =ᶠ[𝓝 t] 0 :=
          Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) fun s hs ↦ hu0 s hs
        have hd : HasDerivAt u 0 t := (hasDerivAt_const t (0 : E)).congr_of_eventuallyEq hev
        rw [hd.deriv, norm_zero]
      rw [← setIntegral_congr_set Ioo_ae_eq_Ioc]
      have hcongr : EqOn (fun t ↦ ‖deriv u t‖) (fun _ ↦ (0 : ℝ)) (Ioo a b) :=
        fun t ht ↦ hae_Ioo t ht
      rw [setIntegral_congr_fun measurableSet_Ioo hcongr]
      simp

end ACNormProperties

/-! ### 3. Theorem 3: Boundary-Constrained Approximation in $AC([a, b], E)$ -/

section Theorem3

private lemma integral_norm_lp_one_eq_norm {T E : Type*} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] (z : Lp E (ENNReal.ofReal 1) μ) :
    ∫ t, ‖z t‖ ∂μ = ‖z‖ := by
  have h0 : ENNReal.ofReal (1 : ℝ) ≠ 0 := by simp
  rw [Lp.norm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal h0 ENNReal.ofReal_ne_top (Lp.aestronglyMeasurable z)]
  simp only [ENNReal.ofReal_one, ENNReal.toReal_one, ENNReal.rpow_one, one_div_one]
  rw [← integral_toReal]
  · simp
  · simp_rw [← ofReal_norm]
    exact (Lp.aestronglyMeasurable z).norm.aemeasurable.ennreal_ofReal
  · exact Filter.Eventually.of_forall fun _ ↦ eNorm_lt_top

/-- **Boundary-constrained approximation in Bochner $AC([a, b], E)$**:
let $E$ be a separable real Banach space and $[a, b]$ a compact real interval. Let $\{f_n\}$ be a
sequence of Carathéodory functions on $\mathbb{R} \times E$ satisfying $|f_n(t, x)| \le M(t) +
c\lVert x \rVert$ for a.e. $t \in [a, b]$ and all $x \in E$, with $M \in L^1([a, b])$ and
$c \ge 0$, converging pointwise on $[a, b] \times E$ to a function $f$ satisfying
$|f(t, x)| \le M(t)$ for a.e. $t \in [a, b]$ and all $x \in E$, such that
$D = \{t \in [a, b] : f(t, \cdot) \text{ has no global extrema}\}$ has positive Lebesgue measure.
Then for every $r_0, r_1 \in \mathbb{R}$, every $\eta \in E^* \setminus \{0\}$, every Bochner
absolutely continuous curve $u \in AC([a, b], E)$ with $\eta(u(a)) = r_0$ and $\eta(u(b)) = r_1$,
and every sequence $\{\lambda_n\}$ converging to $\int_a^b f(t, u'(t))\,\mathrm{d}t$, there exist
a sequence $\{u_n\}$ converging to $u$ in $AC([a, b], E)$ (`TendstoInAC a b u_seq u`) and
$N \in \mathbb{N}$ such that $\eta(u_n(a)) = r_0$, $\eta(u_n(b)) = r_1$, and
$\int_a^b f_n(t, u_n'(t))\,\mathrm{d}t = \lambda_n$ for all $n \ge N$. -/
theorem constrained_approximation_bochner_ac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {a b : ℝ} (hab : a ≤ b)
    {f_seq : ℕ → ℝ → E → ℝ} (hf_seq : ∀ n, IsCaratheodoryIntegrand (f_seq n))
    {M : ℝ → ℝ} (hM : IntegrableOn M (Icc a b) volume) {c : ℝ} (hc : 0 ≤ c)
    (hbound_seq : ∀ n, ∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ x : E,
      |f_seq n t x| ≤ M t + c * ‖x‖)
    {f : ℝ → E → ℝ}
    (hlim : ∀ t ∈ Icc a b, ∀ x : E, Tendsto (fun n ↦ f_seq n t x) atTop (𝓝 (f t x)))
    (hbound_lim : ∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ x : E, |f t x| ≤ M t)
    (hD : 0 < volume (Icc a b ∩ noGlobalExtremaSet f))
    (r₀ r₁ : ℝ) {η : StrongDual ℝ E} (hη : η ≠ 0)
    {u : ℝ → E} (hu : ODE.IsAbsolutelyContinuousOn u a b)
    (hua : η (u a) = r₀) (hub : η (u b) = r₁)
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop (𝓝 (∫ t in a..b, f t (deriv u t)))) :
    ∃ (u_seq : ℕ → ℝ → E) (N : ℕ),
      TendstoInAC a b u_seq u ∧
      (∀ n, AbsolutelyContinuousOnInterval (u_seq n) a b) ∧
      (∀ n, η (u_seq n a) = r₀) ∧
      (∀ n, η (u_seq n b) = r₁) ∧
      ∀ n ≥ N, ∫ t in a..b, f_seq n t (deriv (u_seq n) t) = lam n := by
  classical
  have hab_lt : a < b := by
    rcases eq_or_lt_of_le hab with rfl | hlt
    · have h0 : volume (Icc a a ∩ noGlobalExtremaSet f) = 0 := by
        refine measure_mono_null inter_subset_left ?_
        rw [Icc_self, Real.volume_singleton]
      exact False.elim (hD.ne' h0)
    · exact hlt
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have hIcc_fin : Fact (volume (Icc a b) < ⊤) := ⟨measure_Icc_lt_top⟩
  have hμ_fin : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hIcc_fin.out.ne
  have hμ_atom : IsAtomless μ := IsAtomless.restrict measurableSet_Icc
  have hp1 : Fact (1 ≤ ENNReal.ofReal (1 : ℝ)) := fact_one_le_ennreal_ofReal le_rfl
  let f_seq' : ℕ → ℝ → E → ℝ := fun n t x ↦ (Icc a b).indicator (fun s ↦ f_seq n s x) t
  let f' : ℝ → E → ℝ := fun t x ↦ (Icc a b).indicator (fun s ↦ f s x) t
  have hf_seq' : ∀ n, IsCaratheodoryIntegrand (f_seq' n) := fun n ↦ by
    rw [isCaratheodoryIntegrand_iff]
    refine ⟨fun x ↦ ((hf_seq n).measurable_fst x).indicator measurableSet_Icc, fun t ↦ ?_⟩
    by_cases ht : t ∈ Icc a b
    · have heq : f_seq' n t = f_seq n t := funext fun x ↦ indicator_of_mem ht _
      rw [heq]
      exact (hf_seq n).continuous_snd t
    · have heq : f_seq' n t = fun _ ↦ 0 := funext fun x ↦ indicator_of_notMem ht _
      rw [heq]
      exact continuous_const
  have hlim' : ∀ t : ℝ, ∀ x : E, Tendsto (fun n ↦ f_seq' n t x) atTop (𝓝 (f' t x)) := by
    intro t x
    by_cases ht : t ∈ Icc a b
    · simp only [f_seq', f', indicator_of_mem ht]
      exact hlim t ht x
    · simp only [f_seq', f', indicator_of_notMem ht]
      exact tendsto_const_nhds
  have hbound_seq' : ∀ n, ∀ᵐ t ∂μ, ∀ x : E, |f_seq' n t x| ≤ M t + c * ‖x‖ ^ (1 : ℝ) := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Icc, hbound_seq n] with t ht hbt x
    simp only [f_seq', indicator_of_mem ht, Real.rpow_one]
    exact hbt x
  have hbound_lim' : ∀ᵐ t ∂μ, ∀ x : E, |f' t x| ≤ M t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hbound_lim] with t ht hbt x
    simp only [f', indicator_of_mem ht]
    exact hbt x
  have hD' : 0 < μ (noGlobalExtremaSet f') := by
    rw [Measure.restrict_apply' measurableSet_Icc]
    refine hD.trans_le (measure_mono ?_)
    intro t ⟨htIcc, htD⟩
    refine ⟨?_, htIcc⟩
    rw [mem_noGlobalExtremaSet_iff] at htD ⊢
    have heq : f' t = f t := funext fun x ↦ indicator_of_mem htIcc _
    rwa [heq]
  have h_lp1_int : ∀ z : Lp E (ENNReal.ofReal 1) μ, Integrable z μ := fun z ↦ by
    let z_fn : ℝ → E := z
    have hm : MemLp z_fn (ENNReal.ofReal 1) μ := Lp.memLp z
    rwa [ENNReal.ofReal_one, memLp_one_iff_integrable] at hm
  let Ψ_lin : Lp E (ENNReal.ofReal 1) μ →ₗ[ℝ] ℝ :=
    { toFun := fun z ↦ ∫ t, η (z t) ∂μ
      map_add' := fun z₁ z₂ ↦ by
        have hcongr : (fun t ↦ η ((z₁ + z₂) t)) =ᵐ[μ] fun t ↦ η (z₁ t) + η (z₂ t) := by
          filter_upwards [Lp.coeFn_add z₁ z₂] with t ht
          rw [ht, Pi.add_apply, map_add]
        rw [integral_congr_ae hcongr,
          integral_add (η.integrable_comp (h_lp1_int z₁)) (η.integrable_comp (h_lp1_int z₂))]
      map_smul' := fun r z ↦ by
        have hcongr : (fun t ↦ η ((r • z) t)) =ᵐ[μ] fun t ↦ r * η (z t) := by
          filter_upwards [Lp.coeFn_smul r z] with t ht
          rw [ht, Pi.smul_apply, map_smul, smul_eq_mul]
        rw [integral_congr_ae hcongr, integral_const_mul, RingHom.id_apply, smul_eq_mul] }
  let Ψ : StrongDual ℝ (Lp E (ENNReal.ofReal 1) μ) :=
    Ψ_lin.mkContinuous ‖η‖ fun z ↦ by
      rw [Real.norm_eq_abs]
      calc |∫ t, η (z t) ∂μ|
          ≤ ∫ t, |η (z t)| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ t, (‖η‖ * ‖z t‖) ∂μ := by
            refine integral_mono (η.integrable_comp (h_lp1_int z)).abs
              ((h_lp1_int z).norm.const_mul ‖η‖) fun t ↦ ?_
            simpa only [Real.norm_eq_abs] using η.le_opNorm (z t)
        _ = ‖η‖ * ∫ t, ‖z t‖ ∂μ := integral_const_mul ‖η‖ _
        _ = ‖η‖ * ‖z‖ := by rw [integral_norm_lp_one_eq_norm z]
  have hΨ_apply : ∀ z : Lp E (ENNReal.ofReal 1) μ, Ψ z = ∫ t, η (z t) ∂μ := fun _ ↦ rfl
  have hμ_univ : μ univ = ENNReal.ofReal (b - a) := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
  have hμ_univ_pos : 0 < μ univ := by
    rw [hμ_univ]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab_lt)
  have hΨ_ne : Ψ ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := DFunLike.ne_iff.mp hη
    change η x₀ ≠ 0 at hx₀
    let z₀ : Lp E (ENNReal.ofReal 1) μ :=
      indicatorConstLp (ENNReal.ofReal 1) MeasurableSet.univ (measure_ne_top μ univ) x₀
    intro hΨ0
    have hz₀ : Ψ z₀ = 0 := by rw [hΨ0]; rfl
    rw [hΨ_apply] at hz₀
    have hcongr : (fun t ↦ η (z₀ t)) =ᵐ[μ] fun _ ↦ η x₀ := by
      filter_upwards [indicatorConstLp_coeFn (p := ENNReal.ofReal 1) (hs := MeasurableSet.univ)
        (hμs := measure_ne_top μ univ) (c := x₀)] with t ht
      rw [ht, indicator_univ]
    rw [integral_congr_ae hcongr, integral_const, smul_eq_mul, Measure.real, hμ_univ,
      ENNReal.toReal_ofReal (sub_pos.mpr hab_lt).le] at hz₀
    exact mul_ne_zero (sub_pos.mpr hab_lt).ne' hx₀ hz₀
  let V : Set (Lp E (ENNReal.ofReal 1) μ) := {z | Ψ z = r₁ - r₀}
  have hV_mem : V ∈ subLipschitzLevelFamily μ 1 le_rfl E :=
    hyperplane_mem_subLipschitzLevelFamily le_rfl Ψ hΨ_ne (r₁ - r₀)
      MeasurableSet.univ hμ_univ_pos (measure_ne_top μ univ)
  obtain ⟨v₀, hv₀_ii, hu_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hu
  have h_hasDeriv_u : ∀ᵐ t ∂μ, HasDerivAt u (v₀ t) t :=
    ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab hv₀_ii hu_rep
  have h_deriv_u : deriv u =ᵐ[μ] v₀ := h_hasDeriv_u.mono fun _ ht ↦ ht.deriv
  have hv₀_int_μ : Integrable v₀ μ := by
    have hIoc := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hv₀_ii
    exact (integrableOn_congr_set_ae Ioc_ae_eq_Icc).mp hIoc
  have hu'_memLp : MemLp (deriv u) (ENNReal.ofReal 1) μ := by
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
    exact hv₀_int_μ.congr h_deriv_u.symm
  let u'_lp : Lp E (ENNReal.ofReal 1) μ := hu'_memLp.toLp (deriv u)
  have hu'_ae_deriv : (u'_lp : ℝ → E) =ᵐ[μ] deriv u := hu'_memLp.coeFn_toLp
  have hu'_ae_v₀ : (u'_lp : ℝ → E) =ᵐ[μ] v₀ := hu'_ae_deriv.trans h_deriv_u
  have hu'_in_V : u'_lp ∈ V := by
    change Ψ u'_lp = r₁ - r₀
    rw [hΨ_apply]
    have hcongr : (fun t ↦ η (u'_lp t)) =ᵐ[μ] fun t ↦ η (v₀ t) :=
      hu'_ae_v₀.mono fun _ ht ↦ congrArg η ht
    rw [integral_congr_ae hcongr, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le hab, η.intervalIntegral_comp_comm hv₀_ii]
    have hub_eq : ∫ s in a..b, v₀ s = u b - u a := by
      have h := hu_rep b ⟨hab, le_rfl⟩
      exact eq_sub_iff_add_eq'.mpr h.symm
    rw [hub_eq, map_sub, hub, hua]
  have hJ_u' : integralFunctional μ 1 f' u'_lp = ∫ t in a..b, f t (deriv u t) := by
    rw [integralFunctional_apply]
    have hcongr : (fun t ↦ f' t (u'_lp t)) =ᵐ[μ] fun t ↦ f t (deriv u t) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hu'_ae_deriv] with t htIcc hdu
      simp only [f', indicator_of_mem htIcc, hdu]
    rw [integral_congr_ae hcongr, ← setIntegral_congr_set Ioc_ae_eq_Icc,
      ← intervalIntegral.integral_of_le hab]
  have hlam' : Tendsto lam atTop (𝓝 (integralFunctional μ 1 f' u'_lp)) := by
    rwa [hJ_u']
  obtain ⟨v_seq, N, hv_mem, hv_tend, hv_int⟩ :=
    constrained_approximation_lp_of_pointwise_limit le_rfl hf_seq' hM hc hbound_seq' hlim'
      hbound_lim' hD' hV_mem hu'_in_V hlam'
  have hv_ii : ∀ n, IntervalIntegrable (v_seq n) volume a b := fun n ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (IntegrableOn.mono_set (h_lp1_int (v_seq n)) Ioc_subset_Icc_self)
  let u_seq : ℕ → ℝ → E := fun n t ↦ u a + ∫ s in a..t, (v_seq n : ℝ → E) s
  have hu_seq_a : ∀ n, u_seq n a = u a := fun n ↦ by
    dsimp only [u_seq]
    rw [intervalIntegral.integral_same, add_zero]
  have hu_seq_ac : ∀ n, ODE.IsAbsolutelyContinuousOn (u_seq n) a b := fun n ↦
    ODE.isAbsolutelyContinuousOn_iff.mpr ⟨v_seq n, hv_ii n, fun t _ ↦ by rw [hu_seq_a n]⟩
  have h_hasDeriv_un : ∀ n, ∀ᵐ t ∂μ, HasDerivAt (u_seq n) (v_seq n t) t := fun n ↦
    ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hab (hv_ii n) (fun t _ ↦ by rw [hu_seq_a n])
  refine ⟨u_seq, N, ?_,
    fun n ↦ isAbsolutelyContinuousOn_imp_absolutelyContinuousOnInterval hab (hu_seq_ac n),
    fun n ↦ ?_, fun n ↦ ?_, fun n hn ↦ ?_⟩
  · rw [tendstoInAC_iff]
    refine ⟨hu, hu_seq_ac, ?_⟩
    have hac_eq : ∀ n, acNorm a b (fun t ↦ u_seq n t - u t) = ‖v_seq n - u'_lp‖ := by
      intro n
      rw [acNorm_def, hu_seq_a n, sub_self, norm_zero, zero_add,
        intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc,
        ← integral_norm_lp_one_eq_norm (v_seq n - u'_lp)]
      refine integral_congr_ae ?_
      filter_upwards [h_hasDeriv_un n, h_hasDeriv_u, hu'_ae_v₀, Lp.coeFn_sub (v_seq n) u'_lp]
        with t hd_un hd_u hu'_v hsub
      have hd_sub : deriv (fun s ↦ u_seq n s - u s) t = v_seq n t - v₀ t := (hd_un.sub hd_u).deriv
      rw [hd_sub, hsub, Pi.sub_apply, hu'_v]
    simp_rw [hac_eq]
    exact tendsto_iff_norm_sub_tendsto_zero.mp hv_tend
  · rw [hu_seq_a n, hua]
  · dsimp only [u_seq]
    rw [map_add, hua, ← η.intervalIntegral_comp_comm (hv_ii n),
      intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
    have hΨn : Ψ (v_seq n) = r₁ - r₀ := hv_mem n
    rw [hΨ_apply] at hΨn
    change r₀ + ∫ s, η (v_seq n s) ∂μ = r₁
    linarith
  · rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
    have hcongr : (fun t ↦ f_seq n t (deriv (u_seq n) t)) =ᵐ[μ]
        fun t ↦ f_seq' n t (v_seq n t) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, h_hasDeriv_un n] with t htIcc hd_un
      simp only [f_seq', indicator_of_mem htIcc, hd_un.deriv]
    change ∫ t, f_seq n t (deriv (u_seq n) t) ∂μ = lam n
    rw [integral_congr_ae hcongr, ← integralFunctional_apply]
    exact hv_int n hn

/-- **Boundary-constrained approximation in $AC([a, b], E)$ on finite-dimensional Banach spaces**:
when $E$ is finite-dimensional over $\mathbb{R}$, classical interval absolute continuity
(`AbsolutelyContinuousOnInterval u a b`) coincides with Bochner absolute continuity, so boundary-
and derivative-integral-constrained approximation in $AC([a, b], E)$ holds directly for every $u$
satisfying `AbsolutelyContinuousOnInterval u a b`. -/
theorem constrained_approximation_ac_of_finiteDimensional {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {a b : ℝ} (hab : a ≤ b)
    {f_seq : ℕ → ℝ → E → ℝ} (hf_seq : ∀ n, IsCaratheodoryIntegrand (f_seq n))
    {M : ℝ → ℝ} (hM : IntegrableOn M (Icc a b) volume) {c : ℝ} (hc : 0 ≤ c)
    (hbound_seq : ∀ n, ∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ x : E,
      |f_seq n t x| ≤ M t + c * ‖x‖)
    {f : ℝ → E → ℝ}
    (hlim : ∀ t ∈ Icc a b, ∀ x : E, Tendsto (fun n ↦ f_seq n t x) atTop (𝓝 (f t x)))
    (hbound_lim : ∀ᵐ t ∂(volume.restrict (Icc a b)), ∀ x : E, |f t x| ≤ M t)
    (hD : 0 < volume (Icc a b ∩ noGlobalExtremaSet f))
    (r₀ r₁ : ℝ) {η : StrongDual ℝ E} (hη : η ≠ 0)
    {u : ℝ → E} (hu : AbsolutelyContinuousOnInterval u a b)
    (hua : η (u a) = r₀) (hub : η (u b) = r₁)
    {lam : ℕ → ℝ} (hlam : Tendsto lam atTop (𝓝 (∫ t in a..b, f t (deriv u t)))) :
    ∃ (u_seq : ℕ → ℝ → E) (N : ℕ),
      (∀ n, AbsolutelyContinuousOnInterval (u_seq n) a b) ∧
      Tendsto (fun n ↦ acNorm a b (fun t ↦ u_seq n t - u t)) atTop (𝓝 0) ∧
      (∀ n, η (u_seq n a) = r₀) ∧
      (∀ n, η (u_seq n b) = r₁) ∧
      ∀ n ≥ N, ∫ t in a..b, f_seq n t (deriv (u_seq n) t) = lam n := by
  have hu_bochner : ODE.IsAbsolutelyContinuousOn u a b := by
    refine ODE.isAbsolutelyContinuousOn_iff.mpr
      ⟨deriv u, hu.intervalIntegrable_deriv_of_finiteDimensional, fun t ht ↦ ?_⟩
    have hsub : uIcc a t ⊆ uIcc a b := by
      rw [uIcc_of_le ht.1, uIcc_of_le hab]
      exact Icc_subset_Icc_right ht.2
    have hftc := (hu.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
    rw [hftc, add_sub_cancel]
  obtain ⟨u_seq, N, h_tend_ac, hu_seq_ac, hua_seq, hub_seq, hint_seq⟩ :=
    constrained_approximation_bochner_ac hab hf_seq hM hc hbound_seq hlim hbound_lim hD
      r₀ r₁ hη hu_bochner hua hub hlam
  rw [tendstoInAC_iff] at h_tend_ac
  exact ⟨u_seq, N, hu_seq_ac, h_tend_ac.2.2, hua_seq, hub_seq, hint_seq⟩

end Theorem3

/-! ### 4. Separable Non-RNP Counterexample on $C_0(\mathbb{N}, \mathbb{R})$ -/

section NonRNPCounterexample

private lemma cocompact_nat_eq : cocompact ℕ = atTop := by
  ext s
  rw [mem_cocompact, mem_atTop_sets]
  constructor
  · rintro ⟨K, hK, hKs⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun n : ℕ ↦ ({n} : Set ℕ))
      (fun _ ↦ isOpen_discrete _) (fun n _ ↦ mem_iUnion.mpr ⟨n, rfl⟩)
    refine ⟨t.sup id + 1, fun k hk ↦ hKs fun hkK ↦ ?_⟩
    obtain ⟨n, hnt, hkn⟩ := mem_iUnion₂.mp (ht hkK)
    rw [mem_singleton_iff] at hkn
    have hk_le : k ≤ t.sup id := hkn ▸ Finset.le_sup (f := id) hnt
    omega
  · rintro ⟨N, hN⟩
    refine ⟨(Finset.range N : Set ℕ), (Finset.finite_toSet _).isCompact, fun k hk ↦ ?_⟩
    have hge : N ≤ k := by
      simp only [mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt] at hk
      exact hk
    exact hN k hge

/-- Completeness of the Banach space $C_0(\mathbb{N}, \mathbb{R})$ of real sequences vanishing at
infinity. -/
theorem completeSpace_zeroAtInfty_nat_real : CompleteSpace C₀(ℕ, ℝ) :=
  inferInstance

/-- Separability of the Banach space $C_0(\mathbb{N}, \mathbb{R})$ of real sequences vanishing at
infinity, witnessed by finitely supported rational sequences. -/
theorem separableSpace_zeroAtInfty_nat_real : TopologicalSpace.SeparableSpace C₀(ℕ, ℝ) := by
  classical
  have h_cnt_list : Countable (List ℚ) := Encodable.countable
  let g : List ℚ → C₀(ℕ, ℝ) := fun l ↦
    { toFun := fun k ↦ ((l[k]?.getD 0 : ℚ) : ℝ)
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [cocompact_nat_eq]
        refine tendsto_const_nhds.congr' ?_
        refine eventually_atTop.mpr ⟨l.length, fun k hk ↦ ?_⟩
        simp [List.getElem?_eq_none hk] }
  refine ⟨⟨range g, countable_range g, Metric.denseRange_iff.mpr fun f ε hε ↦ ?_⟩⟩
  have hf0 : Tendsto f atTop (𝓝 0) := by
    have h := f.zero_at_infty'
    rwa [cocompact_nat_eq] at h
  obtain ⟨K, hK⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hf0 (ε / 2) (half_pos hε))
  have hr_ex : ∀ k : ℕ, ∃ r : ℚ, |f k - (r : ℝ)| ≤ ε / 2 := fun k ↦ by
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (sub_lt_self (f k) (half_pos hε))
    exact ⟨r, abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩
  choose r hr using hr_ex
  let l : List ℚ := List.ofFn fun i : Fin K ↦ r i
  refine ⟨l, ?_⟩
  rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist, dist_eq_norm]
  refine lt_of_le_of_lt
    ((BoundedContinuousFunction.norm_le (half_pos hε).le).mpr fun k ↦ ?_) (half_lt_self hε)
  rw [sub_apply, Real.norm_eq_abs, ZeroAtInftyContinuousMap.toBCF_apply,
    ZeroAtInftyContinuousMap.toBCF_apply]
  dsimp only [g]
  change |f k - ((l[k]?.getD 0 : ℚ) : ℝ)| ≤ ε / 2
  by_cases hk : k < K
  · have hlen : k < l.length := by simpa [l] using hk
    have hl_eq : l[k]?.getD 0 = r k := by
      rw [List.getElem?_eq_getElem hlen]
      simp [l]
    rw [hl_eq]
    exact hr k
  · have hlen : l.length ≤ k := by simpa [l] using le_of_not_gt hk
    rw [List.getElem?_eq_none hlen, Option.getD_none, Rat.cast_zero, sub_zero]
    have hfk := hK k (le_of_not_gt hk)
    rw [Real.dist_eq, sub_zero] at hfk
    exact hfk.le

/-- The oscillatory curve $u : \mathbb{R} \to C_0(\mathbb{N}, \mathbb{R})$ with $k$-th coordinate
$u(t)_k = \sin(2^k \pi t) / (2^k \pi)$, witnessing the failure of Radon–Nikodym differentiability
for classical `AbsolutelyContinuousOnInterval` curves into $C_0(\mathbb{N}, \mathbb{R})$. -/
noncomputable def rnpCounterexampleCurve (t : ℝ) : C₀(ℕ, ℝ) where
  toFun k := Real.sin ((2 : ℝ) ^ k * Real.pi * t) / ((2 : ℝ) ^ k * Real.pi)
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_nat_eq]
    have h0 : Tendsto (fun k : ℕ ↦ Real.pi⁻¹ * ((1 / 2 : ℝ) ^ k)) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
        Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0)).const_mul Real.pi⁻¹
    refine squeeze_zero_norm (fun k ↦ ?_) h0
    have hdenom : 0 < (2 : ℝ) ^ k * Real.pi := mul_pos (by positivity) Real.pi_pos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hdenom]
    calc |Real.sin ((2 : ℝ) ^ k * Real.pi * t)| / ((2 : ℝ) ^ k * Real.pi)
        ≤ 1 / ((2 : ℝ) ^ k * Real.pi) :=
          div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hdenom.le
      _ = Real.pi⁻¹ * ((1 / 2 : ℝ) ^ k) := by
          rw [one_div_pow]
          field_simp [Real.pi_pos.ne']

/-- Unapplied coordinate formula for `rnpCounterexampleCurve`. -/
theorem rnpCounterexampleCurve_def (t : ℝ) :
    (rnpCounterexampleCurve t : ℕ → ℝ) =
      fun k ↦ Real.sin ((2 : ℝ) ^ k * Real.pi * t) / ((2 : ℝ) ^ k * Real.pi) := by
  rfl

/-- Coordinate evaluation formula for `rnpCounterexampleCurve`. -/
@[simp, grind =]
theorem rnpCounterexampleCurve_apply (t : ℝ) (k : ℕ) :
    rnpCounterexampleCurve t k =
      Real.sin ((2 : ℝ) ^ k * Real.pi * t) / ((2 : ℝ) ^ k * Real.pi) := by
  rfl

private noncomputable def evalCoordCLM (k : ℕ) : C₀(ℕ, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f k
      map_add' := fun f g ↦ rfl
      map_smul' := fun c f ↦ rfl }
    1
    fun f ↦ by
      rw [one_mul]
      exact BoundedContinuousFunction.norm_coe_le_norm f.toBCF k

private lemma evalCoordCLM_apply (k : ℕ) (f : C₀(ℕ, ℝ)) : evalCoordCLM k f = f k :=
  rfl

/-- `rnpCounterexampleCurve` is $1$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_rnpCounterexampleCurve : LipschitzWith 1 rnpCounterexampleCurve := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  rw [NNReal.coe_one, one_mul, ← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist, dist_eq_norm]
  refine (BoundedContinuousFunction.norm_le dist_nonneg).mpr fun k ↦ ?_
  change |rnpCounterexampleCurve s k - rnpCounterexampleCurve t k| ≤ dist s t
  rw [rnpCounterexampleCurve_apply, rnpCounterexampleCurve_apply, ← sub_div, abs_div]
  have hω : 0 < (2 : ℝ) ^ k * Real.pi := mul_pos (by positivity) Real.pi_pos
  rw [abs_of_pos hω, div_le_iff₀ hω, Real.dist_eq]
  calc |Real.sin ((2 : ℝ) ^ k * Real.pi * s) - Real.sin ((2 : ℝ) ^ k * Real.pi * t)|
      ≤ |(2 : ℝ) ^ k * Real.pi * s - (2 : ℝ) ^ k * Real.pi * t| := Real.abs_sin_sub_sin_le _ _
    _ = |s - t| * ((2 : ℝ) ^ k * Real.pi) := by
        rw [← mul_sub, abs_mul, abs_of_pos hω, mul_comm]

/-- `rnpCounterexampleCurve` satisfies classical interval absolute continuity on $[0, 1]$. -/
theorem absolutelyContinuousOnInterval_rnpCounterexampleCurve :
    AbsolutelyContinuousOnInterval rnpCounterexampleCurve 0 1 :=
  lipschitzWith_rnpCounterexampleCurve.lipschitzOnWith.absolutelyContinuousOnInterval

/-- `rnpCounterexampleCurve` is nowhere Fréchet differentiable on $\mathbb{R}$. -/
theorem not_differentiableAt_rnpCounterexampleCurve (t : ℝ) :
    ¬ DifferentiableAt ℝ rnpCounterexampleCurve t := by
  intro hd
  have hw : HasDerivAt rnpCounterexampleCurve (deriv rnpCounterexampleCurve t) t := hd.hasDerivAt
  let w : C₀(ℕ, ℝ) := deriv rnpCounterexampleCurve t
  have hw_coord : ∀ k : ℕ, w k = Real.cos ((2 : ℝ) ^ k * Real.pi * t) := by
    intro k
    have hd1 : HasDerivAt (fun s ↦ rnpCounterexampleCurve s k) (w k) t :=
      (evalCoordCLM k).hasFDerivAt.comp_hasDerivAt t hw
    let ω : ℝ := (2 : ℝ) ^ k * Real.pi
    have hω : ω ≠ 0 := (mul_pos (by positivity) Real.pi_pos).ne'
    have hd_lin : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      have h0 : HasDerivAt (fun s : ℝ ↦ ω • s) (ω • (1 : ℝ)) t := (hasDerivAt_id t).const_smul ω
      simpa only [smul_eq_mul, mul_one] using h0
    have hd_sin : HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s) / ω) (Real.cos (ω * t)) t := by
      have h1 := ((Real.hasDerivAt_sin (ω * t)).comp t hd_lin).div_const ω
      rwa [mul_div_cancel_right₀ _ hω] at h1
    exact hd1.unique hd_sin
  have hw_rec : ∀ k : ℕ, w (k + 1) = 2 * (w k) ^ 2 - 1 := fun k ↦ by
    rw [hw_coord (k + 1), hw_coord k]
    have htwo : (2 : ℝ) ^ (k + 1) * Real.pi * t = 2 * ((2 : ℝ) ^ k * Real.pi * t) := by
      rw [pow_succ']
      ring
    rw [htwo, Real.cos_two_mul]
  have hw_lim : Tendsto w atTop (𝓝 0) := by
    have h := w.zero_at_infty'
    rwa [cocompact_nat_eq] at h
  have hlim_zero : Tendsto (fun k : ℕ ↦ w (k + 1)) atTop (𝓝 0) :=
    hw_lim.comp (tendsto_add_atTop_nat 1)
  have hlim_neg_one : Tendsto (fun k : ℕ ↦ w (k + 1)) atTop (𝓝 (-1)) := by
    simp_rw [hw_rec]
    have hsq : Tendsto (fun k : ℕ ↦ 2 * (w k) ^ 2 - 1) atTop (𝓝 (2 * (0 : ℝ) ^ 2 - 1)) :=
      ((hw_lim.pow 2).const_mul 2).sub tendsto_const_nhds
    simpa using hsq
  have h01 : (0 : ℝ) = -1 := tendsto_nhds_unique hlim_zero hlim_neg_one
  norm_num at h01

/-- `rnpCounterexampleCurve` is not Bochner absolutely continuous (`ODE.IsAbsolutelyContinuousOn`)
on $[0, 1]$. -/
theorem not_isAbsolutelyContinuousOn_rnpCounterexampleCurve :
    ¬ ODE.IsAbsolutelyContinuousOn rnpCounterexampleCurve 0 1 := by
  intro hac
  obtain ⟨v, hv, hrep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hac
  have hae := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt zero_le_one hv hrep
  have hpos : (volume.restrict (Icc (0 : ℝ) 1)) univ ≠ 0 := by
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Icc]
    norm_num
  have hne : NeZero (volume.restrict (Icc (0 : ℝ) 1)) := ⟨fun h0 ↦ hpos (by simp [h0])⟩
  obtain ⟨t, ht⟩ := hae.exists
  exact not_differentiableAt_rnpCounterexampleCurve t ht.differentiableAt

/-- **Uniform total-variation gap from Bochner-absolutely-continuous curves**:
for every Bochner-absolutely-continuous curve $w : \mathbb{R} \to C_0(\mathbb{N}, \mathbb{R})$ on
$[0, 1]$, the total variation of $w - \text{rnpCounterexampleCurve}$ on $[0, 1]$ is at least
$2 / \pi > 0$. In particular, `rnpCounterexampleCurve` lies outside the total-variation (and
$AC$-norm) closure of Bochner-absolutely-continuous curves on $[0, 1]$. -/
theorem le_eVariationOn_sub_rnpCounterexampleCurve {w : ℝ → C₀(ℕ, ℝ)}
    (hw : ODE.IsAbsolutelyContinuousOn w 0 1) :
    ENNReal.ofReal (2 / Real.pi) ≤
      eVariationOn (fun t ↦ w t - rnpCounterexampleCurve t) (Icc 0 1) := by
  obtain ⟨v, hv, hw_rep⟩ := ODE.isAbsolutelyContinuousOn_iff.mp hw
  let g : ℝ → C₀(ℕ, ℝ) := fun t ↦ w t - rnpCounterexampleCurve t
  have hv_Ioc : IntegrableOn v (Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hv
  have h_step : ∀ k : ℕ,
      ENNReal.ofReal
        (((2 ^ (k + 1) - 1 : ℕ) : ℝ) * (2 / ((2 : ℝ) ^ (k + 1) * Real.pi)) -
          ∫ s in (0 : ℝ)..1, |v s (k + 1)|) ≤
      eVariationOn g (Icc 0 1) := by
    intro k
    let m : ℕ := k + 1
    let N : ℕ := 2 ^ m - 1
    let pt : ℕ → ℝ := fun i ↦ (2 * (i : ℝ) + 1) / (2 : ℝ) ^ (m + 1)
    have hpt_mono : Monotone pt := fun i j hij ↦ by
      dsimp only [pt]
      gcongr
    have h2m_ge : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (Nat.succ_pos k)
    have hN_pos : 1 ≤ N := by
      dsimp only [N]
      omega
    have hpt_mem : ∀ i ≤ N, pt i ∈ Icc (0 : ℝ) 1 := by
      intro i hi
      refine ⟨by dsimp only [pt]; positivity, ?_⟩
      dsimp only [pt]
      rw [div_le_one (by positivity)]
      have hi_lt : i < 2 ^ m := by
        dsimp only [N] at hi
        omega
      have hi_le : (i : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast hi_lt
      have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by
        rw [pow_succ']
      linarith
    have hu_val : ∀ i : ℕ,
        rnpCounterexampleCurve (pt i) m = (-1 : ℝ) ^ i / ((2 : ℝ) ^ m * Real.pi) := by
      intro i
      rw [rnpCounterexampleCurve_apply]
      congr 1
      have hang : (2 : ℝ) ^ m * Real.pi * pt i = (i : ℝ) * Real.pi + Real.pi / 2 := by
        dsimp only [pt]
        rw [pow_succ]
        field_simp
        ring
      rw [hang, Real.sin_add_pi_div_two, Real.cos_nat_mul_pi]
    have hu_diff : ∀ i : ℕ,
        |rnpCounterexampleCurve (pt (i + 1)) m - rnpCounterexampleCurve (pt i) m| =
          2 / ((2 : ℝ) ^ m * Real.pi) := by
      intro i
      rw [hu_val (i + 1), hu_val i, ← sub_div, abs_div]
      have hdenom : 0 < (2 : ℝ) ^ m * Real.pi := mul_pos (by positivity) Real.pi_pos
      rw [abs_of_pos hdenom]
      congr 1
      have hpow : (-1 : ℝ) ^ (i + 1) - (-1 : ℝ) ^ i = (-1 : ℝ) ^ i * (-2) := by
        rw [pow_succ]
        ring
      rw [hpow, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      norm_num
    have hvm_ii : IntervalIntegrable (fun s ↦ |v s m|) volume 0 1 := by
      have hm_ii : IntervalIntegrable (fun s ↦ evalCoordCLM m (v s)) volume 0 1 :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
          ((evalCoordCLM m).integrable_comp hv_Ioc)
      exact hm_ii.norm
    have hw_diff : ∀ i < N,
        |(w (pt (i + 1)) - w (pt i)) m| ≤ ∫ s in pt i..pt (i + 1), |v s m| := by
      intro i hi
      have hi0 : pt i ∈ Icc (0 : ℝ) 1 := hpt_mem i hi.le
      have hi1 : pt (i + 1) ∈ Icc (0 : ℝ) 1 := hpt_mem (i + 1) hi
      have h0i : IntervalIntegrable v volume 0 (pt i) :=
        hv.mono_set
          (by rw [uIcc_of_le hi0.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hi0.2)
      have hii1 : IntervalIntegrable v volume (pt i) (pt (i + 1)) :=
        hv.mono_set (by
          rw [uIcc_of_le (hpt_mono (Nat.le_succ i)), uIcc_of_le zero_le_one]
          exact Icc_subset_Icc hi0.1 hi1.2)
      have hw_sub : w (pt (i + 1)) - w (pt i) = ∫ s in pt i..pt (i + 1), v s := by
        rw [hw_rep (pt (i + 1)) hi1, hw_rep (pt i) hi0,
          ← intervalIntegral.integral_add_adjacent_intervals h0i hii1]
        abel
      have hm_eq : (w (pt (i + 1)) - w (pt i)) m = ∫ s in pt i..pt (i + 1), v s m := by
        rw [hw_sub]
        exact ((evalCoordCLM m).intervalIntegral_comp_comm hii1).symm
      rw [hm_eq]
      exact intervalIntegral.abs_integral_le_integral_abs (hpt_mono (Nat.le_succ i))
    have h_term : ∀ i ∈ Finset.range N,
        2 / ((2 : ℝ) ^ m * Real.pi) - ∫ s in pt i..pt (i + 1), |v s m| ≤
          dist (g (pt (i + 1))) (g (pt i)) := by
      intro i hi
      have hi_lt : i < N := Finset.mem_range.mp hi
      have h_tri : |rnpCounterexampleCurve (pt (i + 1)) m - rnpCounterexampleCurve (pt i) m| ≤
          |(g (pt (i + 1)) - g (pt i)) m| + |(w (pt (i + 1)) - w (pt i)) m| := by
        have hid : rnpCounterexampleCurve (pt (i + 1)) m - rnpCounterexampleCurve (pt i) m =
            (w (pt (i + 1)) - w (pt i)) m - (g (pt (i + 1)) - g (pt i)) m := by
          simp only [g, sub_apply]
          ring
        rw [hid]
        linarith [abs_sub ((w (pt (i + 1)) - w (pt i)) m) ((g (pt (i + 1)) - g (pt i)) m)]
      have hg_le : |(g (pt (i + 1)) - g (pt i)) m| ≤ dist (g (pt (i + 1))) (g (pt i)) := by
        rw [dist_eq_norm]
        exact BoundedContinuousFunction.norm_coe_le_norm (g (pt (i + 1)) - g (pt i)).toBCF m
      linarith [hu_diff i, hw_diff i hi_lt]
    have h_adj_sum : (∑ i ∈ Finset.range N, ∫ s in pt i..pt (i + 1), |v s m|) ≤
        ∫ s in (0 : ℝ)..1, |v s m| := by
      have hint_sub : ∀ i < N, IntervalIntegrable (fun s ↦ |v s m|) volume (pt i) (pt (i + 1)) :=
        fun i hi ↦ hvm_ii.mono_set (by
          rw [uIcc_of_le (hpt_mono (Nat.le_succ i)), uIcc_of_le zero_le_one]
          exact Icc_subset_Icc (hpt_mem i hi.le).1 (hpt_mem (i + 1) hi).2)
      rw [intervalIntegral.sum_integral_adjacent_intervals hint_sub,
        intervalIntegral.integral_of_le (hpt_mono (Nat.zero_le N)),
        intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_mono_set hvm_ii.1
        (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall fun _ hx ↦
          Ioc_subset_Ioc (hpt_mem 0 (Nat.zero_le N)).1 (hpt_mem N le_rfl).2 hx)
    have h_real_sum :
        (N : ℝ) * (2 / ((2 : ℝ) ^ m * Real.pi)) - ∫ s in (0 : ℝ)..1, |v s m| ≤
          ∑ i ∈ Finset.range N, dist (g (pt (i + 1))) (g (pt i)) := by
      have h1 : (∑ i ∈ Finset.range N,
          (2 / ((2 : ℝ) ^ m * Real.pi) - ∫ s in pt i..pt (i + 1), |v s m|)) ≤
          ∑ i ∈ Finset.range N, dist (g (pt (i + 1))) (g (pt i)) :=
        Finset.sum_le_sum h_term
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      linarith
    calc ENNReal.ofReal
          ((N : ℝ) * (2 / ((2 : ℝ) ^ m * Real.pi)) - ∫ s in (0 : ℝ)..1, |v s m|)
        ≤ ENNReal.ofReal (∑ i ∈ Finset.range N, dist (g (pt (i + 1))) (g (pt i))) :=
          ENNReal.ofReal_le_ofReal h_real_sum
      _ = ∑ i ∈ Finset.range N, edist (g (pt (i + 1))) (g (pt i)) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg]
          exact Finset.sum_congr rfl fun _ _ ↦ (edist_dist _ _).symm
      _ ≤ eVariationOn g (Icc 0 1) :=
          eVariationOn.sum_le_of_monotoneOn_Iic (hpt_mono.monotoneOn _) hpt_mem
  have h_int_zero : Tendsto (fun k : ℕ ↦ ∫ s in (0 : ℝ)..1, |v s (k + 1)|) atTop (𝓝 0) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    have haesm : ∀ k : ℕ,
        AEStronglyMeasurable (fun s ↦ |v s (k + 1)|) (volume.restrict (Ioc (0 : ℝ) 1)) := by
      intro k
      simpa only [Real.norm_eq_abs, evalCoordCLM_apply] using
        ((evalCoordCLM (k + 1)).continuous.comp_aestronglyMeasurable
          hv_Ioc.aestronglyMeasurable).norm
    have h_dct : Tendsto (fun k : ℕ ↦ ∫ s in Ioc (0 : ℝ) 1, |v s (k + 1)|) atTop
        (𝓝 (∫ _s in Ioc (0 : ℝ) 1, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun s ↦ ‖v s‖) haesm hv_Ioc.norm
        (fun k ↦ Filter.Eventually.of_forall fun s ↦ by
          rw [Real.norm_eq_abs, abs_abs]
          exact BoundedContinuousFunction.norm_coe_le_norm (v s).toBCF (k + 1))
        (Filter.Eventually.of_forall fun s ↦ ?_)
      have hvs : Tendsto (v s) atTop (𝓝 0) := by
        have h := (v s).zero_at_infty'
        rwa [cocompact_nat_eq] at h
      simpa only [Function.comp_apply, abs_zero] using (hvs.comp (tendsto_add_atTop_nat 1)).abs
    simpa using h_dct
  have h_main_lim : Tendsto
      (fun k : ℕ ↦ ((2 ^ (k + 1) - 1 : ℕ) : ℝ) * (2 / ((2 : ℝ) ^ (k + 1) * Real.pi)) -
        ∫ s in (0 : ℝ)..1, |v s (k + 1)|)
      atTop (𝓝 (2 / Real.pi)) := by
    have h_alg : ∀ k : ℕ,
        ((2 ^ (k + 1) - 1 : ℕ) : ℝ) * (2 / ((2 : ℝ) ^ (k + 1) * Real.pi)) =
          (1 - (1 / 2 : ℝ) ^ (k + 1)) * (2 / Real.pi) := by
      intro k
      have h1le : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow (k + 1) 2 (by decide)
      rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, one_div_pow]
      have hpow_ne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      field_simp [hpow_ne, Real.pi_pos.ne']
    simp_rw [h_alg]
    have hpow0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) :
        Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0)).comp (tendsto_add_atTop_nat 1)
    have h1 : Tendsto (fun k : ℕ ↦ (1 - (1 / 2 : ℝ) ^ (k + 1)) * (2 / Real.pi))
        atTop (𝓝 ((1 - 0) * (2 / Real.pi))) :=
      (tendsto_const_nhds.sub hpow0).mul_const (2 / Real.pi)
    simpa using h1.sub h_int_zero
  exact le_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h_main_lim) h_step

end NonRNPCounterexample

end Papers.arxiv_2512_08347

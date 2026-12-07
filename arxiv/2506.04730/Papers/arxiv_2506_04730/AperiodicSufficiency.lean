module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Imanzadeh Fard, M. R. Azimi, I.
   Akbarbaglu, "$J$-class weighted translations on locally compact groups", arXiv:2506.04730
   (v2), https://arxiv.org/abs/2506.04730. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Chaos.JClass
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Papers.arxiv_2506_04730.WeightedTranslation

import Papers.arxiv_2506_04730.AperiodicCriteria

/-!
# Sufficient Conditions and Zero-Vector Criteria for $J$-Class Weighted Translations

This module formalizes the sufficient conditions for $J$-class weighted translation operators and
the characterizations of $J_{T_{a,\omega}}(0) = L^p(G, \mu)$ when $a \in G$ passes through
compact subsets, corresponding to Theorem 2.3, Theorem 2.6, and Theorem 2.8 of Imanzadeh Fard,
Azimi, and Akbarbaglu, *"$J$-class weighted translations on locally compact groups"*,
`arXiv:2506.04730v2`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2506.04730».isJVector_indicator_of_weight_conditions` and
  `Papers.«arxiv-2506.04730».isJClass_of_weight_conditions`: Theorem 2.3,
  sufficiency of the inverse-backward and forward weight product conditions for $\chi_K$ to be a
  $J$-vector and $T_{a,\omega}$ to be $J$-class.
- `Papers.«arxiv-2506.04730».extendedLimitSet_zero_eq_univ_iff_of_passesThroughCompacts`:
  Theorem 2.6, equivalence between $J_{T_{a,\omega}}(0) = L^p(G)$ and the inverse
  backward weight-product exhaustion condition when $a$ passes through compact subsets.
- `Papers.«arxiv-2506.04730».zero_mem_interior_extendedLimitSet_zero_iff`: Theorem 2.8,
  equivalence between $0 \in \mathrm{int}(J_{T_{a,\omega}}(0))$ and
  $J_{T_{a,\omega}}(0) = L^p(G)$ when $a$ passes through compact subsets.

## Source correspondence

- `isJVector_indicator_of_weight_conditions` and `isJClass_of_weight_conditions`: Section 2,
  Theorem 2.3 (`jvectoronLCG-77-arxiv.tex`).
- `extendedLimitSet_zero_eq_univ_iff_of_passesThroughCompacts`: Section 2, Theorem 2.6
  (`jvectoronLCG-77-arxiv.tex`).
- `zero_mem_interior_extendedLimitSet_zero_iff`: Section 2, Theorem 2.8
  (`jvectoronLCG-77-arxiv.tex`).
-/

public section

open Filter MeasureTheory Set PaperLib
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2506_04730

/-! ### Theorem 2.3: Sufficient condition for $J$-class weighted translations -/

section Theorem22

private lemma exists_approx_of_weight_conditions {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) (a : G) (ω : G → ℝ)
    (hω_meas : Measurable ω) (hω_pos : ∀ x, 0 < ω x) (hω_bdd : MemLp ω ∞ μ)
    {K : Set G} (hK : IsCompact K) (hK_pos : 0 < μ K)
    (h_cond : ∀ Δ : Set G, IsCompact Δ → 0 < μ Δ →
      ∃ (E : ℕ → Set G) (n : ℕ → ℕ),
        StrictMono n ∧ (∀ k, E k ⊆ Δ) ∧ (∀ k, MeasurableSet (E k)) ∧
        Filter.Tendsto (fun k ↦ μ (E k)) Filter.atTop (nhds (μ Δ)) ∧
        Filter.Tendsto
          (fun k ↦ essSup (fun x ↦ ENNReal.ofReal (invBackwardWeightProd a ω (n k) x))
            (μ.restrict (E k)))
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto
          (fun k ↦ essSup (fun x ↦ ENNReal.ofReal (forwardWeightProd a ω (n k) x))
            (μ.restrict K))
          Filter.atTop (nhds 0))
    (f : Lp ℂ p μ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (g : Lp ℂ p μ),
      N < m ∧
      ‖g - MeasureTheory.indicatorConstLp p hK.measurableSet
        (IsCompact.measure_lt_top hK).ne (1 : ℂ)‖ < ε ∧
      ‖(weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd ^ m) g - f‖ < ε := by
  let T := weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_top
  let hK_fin : μ K ≠ ∞ := (IsCompact.measure_lt_top hK).ne
  let χ_K : Lp ℂ p μ := MeasureTheory.indicatorConstLp p hK.measurableSet hK_fin (1 : ℂ)
  obtain ⟨s, c, F, f₀, hF_comp, hF_closed, hff₀, hf₀_ae⟩ :=
    exists_compact_simple_approx_Lp μ hp_top f (half_pos hε)
  let φ : G → ℂ := fun x ↦ ∑ i : Fin s, c i * (F i).indicator 1 x
  let M : ℝ := ∑ i : Fin s, ‖c i‖
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hφ_meas : Measurable φ :=
    Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul (measurable_const.indicator (hF_closed i).measurableSet)
  have hφ_bound : ∀ x, ‖φ x‖ ≤ M := fun x ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [norm_mul]
      by_cases hx : x ∈ F i <;> simp [hx])
  let Δ : Set G := K ∪ ⋃ i : Fin s, F i
  have hΔ_comp : IsCompact Δ := hK.union (isCompact_iUnion hF_comp)
  have hΔ_pos : 0 < μ Δ := lt_of_lt_of_le hK_pos (measure_mono Set.subset_union_left)
  have hΔ_fin : μ Δ ≠ ∞ := (IsCompact.measure_lt_top hΔ_comp).ne
  have hφ_zero_outside : ∀ x ∉ Δ, φ x = 0 := fun x hxΔ ↦ Finset.sum_eq_zero fun i _ ↦ by
    simp [Set.indicator_of_notMem (fun h ↦ hxΔ (Or.inr (Set.mem_iUnion.mpr ⟨i, h⟩)))]
  obtain ⟨E, n, hn_mono, hE_sub, hE_meas, hE_tendsto, hinv_tendsto, hfw_tendsto⟩ :=
    h_cond Δ hΔ_comp hΔ_pos
  have hsdiff_tendsto : Filter.Tendsto (fun k ↦ μ (Δ \ E k)) Filter.atTop (nhds 0) :=
    tendsto_sdiff_of_tendsto_measure μ hΔ_fin hE_sub hE_meas hE_tendsto
  let α : ℕ → ℝ≥0∞ := fun k ↦
    essSup (fun x ↦ ENNReal.ofReal (invBackwardWeightProd a ω (n k) x)) (μ.restrict (E k))
  let β : ℕ → ℝ≥0∞ := fun k ↦
    essSup (fun x ↦ ENNReal.ofReal (forwardWeightProd a ω (n k) x)) (μ.restrict K)
  have hev_N : ∀ᶠ k in Filter.atTop, N < n k :=
    hn_mono.tendsto_atTop.eventually (Filter.eventually_gt_atTop N)
  have hev_α : ∀ᶠ k in Filter.atTop, α k * ENNReal.ofReal (‖f₀‖ + 1) < ENNReal.ofReal ε := by
    have hmul : Filter.Tendsto (fun k ↦ α k * ENNReal.ofReal (‖f₀‖ + 1)) Filter.atTop
        (nhds (0 : ℝ≥0∞)) := by
      simpa only [zero_mul] using
        ENNReal.Tendsto.mul_const hinv_tendsto (Or.inr ENNReal.ofReal_ne_top)
    exact hmul.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)
  have hev_sdiff : ∀ᶠ k in Filter.atTop,
      ENNReal.ofReal (M + 1) * μ (Δ \ E k) ^ (1 / p.toReal) < ENNReal.ofReal (ε / 4) := by
    have hrpow : Filter.Tendsto (fun k ↦ μ (Δ \ E k) ^ (1 / p.toReal)) Filter.atTop
        (nhds (0 : ℝ≥0∞)) :=
      (ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos)) ▸
        ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp hsdiff_tendsto
    have hmul : Filter.Tendsto (fun k ↦ ENNReal.ofReal (M + 1) * μ (Δ \ E k) ^ (1 / p.toReal))
        Filter.atTop (nhds (0 : ℝ≥0∞)) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul hrpow (Or.inr ENNReal.ofReal_ne_top)
    exact hmul.eventually_lt_const (ENNReal.ofReal_pos.mpr (by positivity))
  have hev_β : ∀ᶠ k in Filter.atTop,
      β k * (μ K) ^ (1 / p.toReal) < ENNReal.ofReal (ε / 4) := by
    have hKrpow_top : (μ K) ^ (1 / p.toReal) ≠ ∞ :=
      ENNReal.rpow_ne_top_of_nonneg (by positivity) hK_fin
    have hmul : Filter.Tendsto (fun k ↦ β k * (μ K) ^ (1 / p.toReal)) Filter.atTop
        (nhds (0 : ℝ≥0∞)) := by
      simpa only [zero_mul] using ENNReal.Tendsto.mul_const hfw_tendsto (Or.inr hKrpow_top)
    have hle := ENNReal.tendsto_nhds_zero.mp hmul (ENNReal.ofReal (ε / 8))
      (ENNReal.ofReal_pos.mpr (div_pos hε (by norm_num)))
    have hε4 : 0 < ε / 4 := div_pos hε (by norm_num)
    have hε8_lt : ε / 8 < ε / 4 := by
      calc
        ε / 8 = (ε / 4) / 2 := by ring
        _ < ε / 4 := half_lt_self hε4
    exact hle.mono fun k hk ↦ lt_of_le_of_lt hk ((ENNReal.ofReal_lt_ofReal_iff hε4).mpr hε8_lt)
  obtain ⟨k, ⟨hkN, hkα⟩, ⟨hksdiff, hkβ⟩⟩ := ((hev_N.and hev_α).and (hev_sdiff.and hev_β)).exists
  let m : ℕ := n k
  have hmp_pos : MeasurePreserving (fun x : G ↦ x * a ^ m) μ μ :=
    measurePreserving_mul_right μ (a ^ m)
  have hmp_neg : MeasurePreserving (fun x : G ↦ x * a ^ (-(m : ℤ))) μ μ :=
    measurePreserving_mul_zpow_neg μ a m
  let ψ : G → ℂ := fun x ↦ (invBackwardWeightProd a ω m x : ℂ) * φ x * (E k).indicator 1 x
  have hψ_meas : Measurable ψ :=
    ((Complex.continuous_ofReal.measurable.comp
      (measurable_invBackwardWeightProd a hω_meas m)).mul hφ_meas).mul
        (measurable_const.indicator (hE_meas k))
  obtain ⟨hψ_memLp, hψ_eLpNorm⟩ :=
    memLp_and_eLpNorm_invBackward_mul_indicator_lt μ a ω hω_meas hω_pos m (hE_meas k) f₀ hφ_meas
      hf₀_ae hkα
  have hψ_shift_memLp : MemLp (fun x ↦ ψ (x * a ^ m)) p μ :=
    hψ_memLp.comp_measurePreserving hmp_pos
  let u : Lp ℂ p μ := hψ_shift_memLp.toLp _
  let g : Lp ℂ p μ := u + χ_K
  have hg_sub_norm : ‖g - χ_K‖ < ε := by
    rw [add_sub_cancel_right u χ_K, Lp.norm_def]
    have hae : (u : G → ℂ) =ᵐ[μ] ψ ∘ (fun x ↦ x * a ^ m) := MemLp.coeFn_toLp hψ_shift_memLp
    rw [eLpNorm_congr_ae hae, eLpNorm_comp_measurePreserving hψ_meas.aestronglyMeasurable hmp_pos]
    have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hψ_eLpNorm
    rwa [ENNReal.toReal_ofReal hε.le] at hlt
  have hg_ae : (g : G → ℂ) =ᵐ[μ] fun x ↦ ψ (x * a ^ m) + K.indicator 1 x := by
    filter_upwards [Lp.coeFn_add u χ_K, MemLp.coeFn_toLp hψ_shift_memLp,
      indicatorConstLp_coeFn (p := p) (hs := hK.measurableSet) (hμs := hK_fin) (c := (1 : ℂ))]
      with x hadd hu hχ
    rw [hadd, Pi.add_apply, hu, hχ]
    rfl
  let term₁ : G → ℂ := fun x ↦ φ x * (E k).indicator 1 x - φ x
  let term₂ : G → ℂ := fun x ↦
    (forwardWeightProd a ω m (x * a ^ (-(m : ℤ))) : ℂ) * K.indicator 1 (x * a ^ (-(m : ℤ)))
  have hTg_ae : (((T ^ m) g - f₀ : Lp ℂ p μ) : G → ℂ) =ᵐ[μ] fun x ↦ term₁ x + term₂ x := by
    have hg_shift_ae : ∀ᵐ x ∂μ, g (x * a ^ (-(m : ℤ))) =
        ψ (x * a ^ (-(m : ℤ)) * a ^ m) + K.indicator 1 (x * a ^ (-(m : ℤ))) :=
      hmp_neg.quasiMeasurePreserving.ae hg_ae
    filter_upwards [Lp.coeFn_sub ((T ^ m) g) f₀,
      weightedTranslation_pow_ae μ (p := p) a ω hω_meas hω_pos hω_bdd m g, hg_shift_ae, hf₀_ae]
      with x hsub hxT hxg hxf₀
    have hx_cancel : x * a ^ (-(m : ℤ)) * a ^ m = x := by
      rw [mul_assoc, ← zpow_natCast a m, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    have hw_cancel :
        ((invBackwardWeightProd a ω m x)⁻¹ : ℂ) * (invBackwardWeightProd a ω m x : ℂ) = 1 := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul,
        inv_mul_cancel₀ (invBackwardWeightProd_ne_zero a hω_pos m x), Complex.ofReal_one]
    rw [hsub, Pi.sub_apply, hxT, hxg, hx_cancel, mul_add]
    simp only [ψ, term₁, term₂]
    rw [← mul_assoc, ← mul_assoc, hw_cancel, one_mul, hxf₀,
      ← Complex.ofReal_inv, inv_invBackwardWeightProd_eq_forwardWeightProd_mul_zpow]
    ring
  have hterm₁_eLp : eLpNorm term₁ p μ < ENNReal.ofReal (ε / 4) :=
    eLpNorm_simple_sdiff_lt μ hp_top hΔ_comp.measurableSet (hE_meas k) hφ_meas hM_nonneg
      hφ_bound hφ_zero_outside hksdiff
  have hterm₂_raw_meas : Measurable (fun y : G ↦
      (forwardWeightProd a ω m y : ℂ) * K.indicator 1 y) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_forwardWeightProd a hω_meas m)).mul
      (measurable_const.indicator hK.measurableSet)
  have hterm₂_eLp : eLpNorm term₂ p μ < ENNReal.ofReal (ε / 4) := by
    have hcomp : term₂ = (fun y : G ↦ (forwardWeightProd a ω m y : ℂ) * K.indicator 1 y) ∘
        (fun x ↦ x * a ^ (-(m : ℤ))) := rfl
    rw [hcomp, eLpNorm_comp_measurePreserving hterm₂_raw_meas.aestronglyMeasurable hmp_neg]
    have hKrpow_pos : (0 : ℝ≥0∞) < (μ K) ^ (1 / p.toReal) :=
      ENNReal.rpow_pos hK_pos hK_fin
    have hβ_ne_top : β k ≠ ∞ := by
      intro htop
      rw [htop, ENNReal.top_mul hKrpow_pos.ne'] at hkβ
      exact not_top_lt hkβ
    have hae_K : ∀ᵐ y ∂μ, y ∈ K → ENNReal.ofReal (forwardWeightProd a ω m y) ≤ β k :=
      (ae_restrict_iff' hK.measurableSet).mp ae_le_essSup
    have hbound : ∀ᵐ y ∂μ,
        ‖(forwardWeightProd a ω m y : ℂ) * K.indicator 1 y‖ ≤
          (β k).toReal * ‖K.indicator (fun _ ↦ (1 : ℂ)) y‖ := by
      filter_upwards [hae_K] with y hyK
      by_cases hy : y ∈ K
      · have hw_le : forwardWeightProd a ω m y ≤ (β k).toReal := by
          have := ENNReal.toReal_mono hβ_ne_top (hyK hy)
          rwa [ENNReal.toReal_ofReal (forwardWeightProd_pos a hω_pos m y).le] at this
        simp only [Set.indicator_of_mem hy, Pi.one_apply, Complex.norm_real,
          Real.norm_of_nonneg (forwardWeightProd_pos a hω_pos m y).le, norm_one, mul_one]
        exact hw_le
      · simp only [Set.indicator_of_notMem hy, mul_zero, norm_zero]
        exact le_rfl
    calc
      eLpNorm (fun y : G ↦ (forwardWeightProd a ω m y : ℂ) * K.indicator 1 y) p μ
        ≤ ENNReal.ofReal (β k).toReal * eLpNorm (K.indicator (fun _ ↦ (1 : ℂ))) p μ :=
          eLpNorm_le_mul_eLpNorm_of_ae_le_mul hterm₂_raw_meas.aestronglyMeasurable hbound p
      _ = β k * (μ K) ^ (1 / p.toReal) := by
          rw [ENNReal.ofReal_toReal hβ_ne_top,
            eLpNorm_indicator_const hK.measurableSet.nullMeasurableSet hp_ne_zero hp_top]
          simp
      _ < ENNReal.ofReal (ε / 4) := hkβ
  have hTgf₀_norm : ‖(T ^ m) g - f₀‖ < ε / 2 := by
    rw [Lp.norm_def, eLpNorm_congr_ae hTg_ae]
    have hsum_lt : eLpNorm (fun x ↦ term₁ x + term₂ x) p μ < ENNReal.ofReal (ε / 2) := by
      calc
        eLpNorm (fun x ↦ term₁ x + term₂ x) p μ ≤ eLpNorm term₁ p μ + eLpNorm term₂ p μ :=
          eLpNorm_add_le hp.out
        _ < ENNReal.ofReal (ε / 4) + ENNReal.ofReal (ε / 4) :=
          ENNReal.add_lt_add hterm₁_eLp hterm₂_eLp
        _ = ENNReal.ofReal (ε / 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hsum_lt
    rwa [ENNReal.toReal_ofReal (half_pos hε).le] at hlt
  have hTgf_norm : ‖(T ^ m) g - f‖ < ε := by
    calc
      ‖(T ^ m) g - f‖ ≤ ‖(T ^ m) g - f₀‖ + ‖f₀ - f‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ = ‖(T ^ m) g - f₀‖ + ‖f - f₀‖ := by rw [norm_sub_rev f₀ f]
      _ < ε / 2 + ε / 2 := add_lt_add hTgf₀_norm hff₀
      _ = ε := add_halves ε
  exact ⟨m, g, hkN, hg_sub_norm, hTgf_norm⟩

/-- **Theorem 2.3 (part 1)** (`jvectoronLCG-77-arxiv.tex`, Section 2):
If $a \in G$ passes through compact subsets, for every compact $\Delta \subseteq G$ of positive
measure there exist measurable subsets $E_k \subseteq \Delta$ and a strictly increasing sequence
$(n_k)$ with $\mu(E_k) \to \mu(\Delta)$ and
$\mathrm{ess\,sup}_{x \in E_k} \tilde{\omega}_{n_k}(x) \to 0$, and for a compact set
$K \subseteq G$ of positive measure we have $\mathrm{ess\,sup}_{x \in K} \omega_n(x) \to 0$ as
$n \to \infty$, then the indicator $\chi_K \in L^p(G, \mu)$ is a $J$-vector for $T_{a,\omega}$.
-/
theorem isJVector_indicator_of_weight_conditions {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) (a : G)
    (_ha : PassesThroughCompacts a) (ω : G → ℝ) (hω_meas : Measurable ω)
    (hω_pos : ∀ x, 0 < ω x) (hω_bdd : MemLp ω ∞ μ) {K : Set G} (hK : IsCompact K)
    (hK_pos : 0 < μ K)
    (hi : ∀ Δ : Set G, IsCompact Δ → 0 < μ Δ →
      ∃ (E : ℕ → Set G) (n : ℕ → ℕ),
        StrictMono n ∧ (∀ k, E k ⊆ Δ) ∧ (∀ k, MeasurableSet (E k)) ∧
        Filter.Tendsto (fun k ↦ μ (E k)) Filter.atTop (nhds (μ Δ)) ∧
        Filter.Tendsto
          (fun k ↦ essSup (fun x ↦ ENNReal.ofReal (invBackwardWeightProd a ω (n k) x))
            (μ.restrict (E k)))
          Filter.atTop (nhds 0))
    (hii : Filter.Tendsto
      (fun n ↦ essSup (fun x ↦ ENNReal.ofReal (forwardWeightProd a ω n x)) (μ.restrict K))
      Filter.atTop (nhds 0)) :
    Dynamics.IsJVector (weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd)
      (MeasureTheory.indicatorConstLp p hK.measurableSet
        (IsCompact.measure_lt_top hK).ne (1 : ℂ)) := by
  let T := weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd
  have h_cond : ∀ Δ : Set G, IsCompact Δ → 0 < μ Δ →
      ∃ (E : ℕ → Set G) (n : ℕ → ℕ),
        StrictMono n ∧ (∀ k, E k ⊆ Δ) ∧ (∀ k, MeasurableSet (E k)) ∧
        Filter.Tendsto (fun k ↦ μ (E k)) Filter.atTop (nhds (μ Δ)) ∧
        Filter.Tendsto
          (fun k ↦ essSup (fun x ↦ ENNReal.ofReal (invBackwardWeightProd a ω (n k) x))
            (μ.restrict (E k)))
          Filter.atTop (nhds 0) ∧
        Filter.Tendsto
          (fun k ↦ essSup (fun x ↦ ENNReal.ofReal (forwardWeightProd a ω (n k) x))
            (μ.restrict K))
          Filter.atTop (nhds 0) := fun Δ hΔ hΔ_pos ↦ by
    obtain ⟨E, n, hn_mono, hE_sub, hE_meas, hE_tend, hω_tend⟩ := hi Δ hΔ hΔ_pos
    exact ⟨E, n, hn_mono, hE_sub, hE_meas, hE_tend, hω_tend, hii.comp hn_mono.tendsto_atTop⟩
  rw [Dynamics.isJVector_iff_nhds]
  intro f U hU V hV N
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨m, g, hmN, hgU, hgV⟩ := exists_approx_of_weight_conditions μ hp_top a ω hω_meas hω_pos
    hω_bdd hK hK_pos h_cond f N (lt_min hr₁_pos hr₂_pos)
  refine ⟨m, hmN, (T ^ m) g, ?_, ?_⟩
  · refine ⟨g, hr₁ ?_, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm]
    exact hgU.trans_le (min_le_left _ _)
  · refine hr₂ ?_
    rw [Metric.mem_ball, dist_eq_norm]
    exact hgV.trans_le (min_le_right _ _)

/-- **Theorem 2.3 (part 2)** (`jvectoronLCG-77-arxiv.tex`, Section 2):
Under the hypotheses of `isJVector_indicator_of_weight_conditions`, the weighted translation
operator $T_{a,\omega}$ is $J$-class. -/
theorem isJClass_of_weight_conditions {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) (a : G)
    (ha : PassesThroughCompacts a) (ω : G → ℝ) (hω_meas : Measurable ω)
    (hω_pos : ∀ x, 0 < ω x) (hω_bdd : MemLp ω ∞ μ) {K : Set G} (hK : IsCompact K)
    (hK_pos : 0 < μ K)
    (hi : ∀ Δ : Set G, IsCompact Δ → 0 < μ Δ →
      ∃ (E : ℕ → Set G) (n : ℕ → ℕ),
        StrictMono n ∧ (∀ k, E k ⊆ Δ) ∧ (∀ k, MeasurableSet (E k)) ∧
        Filter.Tendsto (fun k ↦ μ (E k)) Filter.atTop (nhds (μ Δ)) ∧
        Filter.Tendsto
          (fun k ↦ essSup (fun x ↦ ENNReal.ofReal (invBackwardWeightProd a ω (n k) x))
            (μ.restrict (E k)))
          Filter.atTop (nhds 0))
    (hii : Filter.Tendsto
      (fun n ↦ essSup (fun x ↦ ENNReal.ofReal (forwardWeightProd a ω n x)) (μ.restrict K))
      Filter.atTop (nhds 0)) :
    Dynamics.IsJClass (weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd) :=
  (isJVector_indicator_of_weight_conditions μ hp_top a ha ω hω_meas hω_pos hω_bdd hK hK_pos
    hi hii).isJClass (by
      intro h0
      have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
      have hnorm : ‖(MeasureTheory.indicatorConstLp p hK.measurableSet
          (IsCompact.measure_lt_top (μ := μ) hK).ne (1 : ℂ) : Lp ℂ p μ)‖ = 0 := by
        rw [h0, norm_zero]
      rw [norm_indicatorConstLp hp_ne_zero hp_top, norm_one, one_mul] at hnorm
      have hpos : 0 < (μ.real K) ^ (1 / p.toReal) :=
        Real.rpow_pos_of_pos
          (ENNReal.toReal_pos hK_pos.ne' (IsCompact.measure_lt_top hK).ne) _
      linarith)

end Theorem22

/-! ### Theorem 2.6: Characterization of $J_{T_{a,\omega}}(0) = L^p(G)$ -/

section Theorem24

private lemma exists_zero_approx_of_invBackwardWeightProd {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]
    [μ.InnerRegularCompactLTTop] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) (a : G)
    (ω : G → ℝ) (hω_meas : Measurable ω) (hω_pos : ∀ x, 0 < ω x)
    (hω_bdd : MemLp ω ∞ μ)
    (h_cond : ∀ Δ : Set G, IsCompact Δ → 0 < μ Δ →
      ∃ (E : ℕ → Set G) (n : ℕ → ℕ),
        StrictMono n ∧ (∀ k, E k ⊆ Δ) ∧ (∀ k, MeasurableSet (E k)) ∧
        Filter.Tendsto (fun k ↦ μ (E k)) Filter.atTop (nhds (μ Δ)) ∧
        Filter.Tendsto
          (fun k ↦ essSup (fun x ↦ ENNReal.ofReal (invBackwardWeightProd a ω (n k) x))
            (μ.restrict (E k)))
          Filter.atTop (nhds 0))
    (f : Lp ℂ p μ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (g : Lp ℂ p μ),
      N < m ∧ ‖g‖ < ε ∧
      ‖(weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd ^ m) g - f‖ < ε := by
  let T := weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_top
  obtain ⟨s, c, F, f₀, hF_comp, hF_closed, hff₀, hf₀_ae⟩ :=
    exists_compact_simple_approx_Lp μ hp_top f (half_pos hε)
  let φ : G → ℂ := fun x ↦ ∑ i : Fin s, c i * (F i).indicator 1 x
  let M : ℝ := ∑ i : Fin s, ‖c i‖
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hφ_meas : Measurable φ :=
    Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul (measurable_const.indicator (hF_closed i).measurableSet)
  have hφ_bound : ∀ x, ‖φ x‖ ≤ M := fun x ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [norm_mul]
      by_cases hx : x ∈ F i <;> simp [hx])
  let Δ : Set G := ⋃ i : Fin s, F i
  have hΔ_comp : IsCompact Δ := isCompact_iUnion hF_comp
  have hΔ_fin : μ Δ ≠ ∞ := (IsCompact.measure_lt_top (μ := μ) hΔ_comp).ne
  have hφ_zero_outside : ∀ x ∉ Δ, φ x = 0 := fun x hxΔ ↦ Finset.sum_eq_zero fun i _ ↦ by
    simp [Set.indicator_of_notMem (fun h ↦ hxΔ (Set.mem_iUnion.mpr ⟨i, h⟩))]
  by_cases hΔ_pos : 0 < μ Δ
  · obtain ⟨E, n, hn_mono, hE_sub, hE_meas, hE_tendsto, hinv_tendsto⟩ :=
      h_cond Δ hΔ_comp hΔ_pos
    have hsdiff_tendsto : Filter.Tendsto (fun k ↦ μ (Δ \ E k)) Filter.atTop (nhds 0) :=
      tendsto_sdiff_of_tendsto_measure μ hΔ_fin hE_sub hE_meas hE_tendsto
    let α : ℕ → ℝ≥0∞ := fun k ↦
      essSup (fun x ↦ ENNReal.ofReal (invBackwardWeightProd a ω (n k) x)) (μ.restrict (E k))
    have hev_N : ∀ᶠ k in Filter.atTop, N < n k :=
      hn_mono.tendsto_atTop.eventually (Filter.eventually_gt_atTop N)
    have hev_α : ∀ᶠ k in Filter.atTop, α k * ENNReal.ofReal (‖f₀‖ + 1) < ENNReal.ofReal ε := by
      have hmul : Filter.Tendsto (fun k ↦ α k * ENNReal.ofReal (‖f₀‖ + 1)) Filter.atTop
          (nhds (0 : ℝ≥0∞)) := by
        simpa only [zero_mul] using
          ENNReal.Tendsto.mul_const hinv_tendsto (Or.inr ENNReal.ofReal_ne_top)
      exact hmul.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)
    have hev_sdiff : ∀ᶠ k in Filter.atTop,
        ENNReal.ofReal (M + 1) * μ (Δ \ E k) ^ (1 / p.toReal) < ENNReal.ofReal (ε / 2) := by
      have hrpow : Filter.Tendsto (fun k ↦ μ (Δ \ E k) ^ (1 / p.toReal)) Filter.atTop
          (nhds (0 : ℝ≥0∞)) :=
        (ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos)) ▸
          ((ENNReal.continuous_rpow_const (y := 1 / p.toReal)).tendsto 0).comp hsdiff_tendsto
      have hmul : Filter.Tendsto (fun k ↦ ENNReal.ofReal (M + 1) * μ (Δ \ E k) ^ (1 / p.toReal))
          Filter.atTop (nhds (0 : ℝ≥0∞)) := by
        simpa only [mul_zero] using
          ENNReal.Tendsto.const_mul hrpow (Or.inr ENNReal.ofReal_ne_top)
      exact hmul.eventually_lt_const (ENNReal.ofReal_pos.mpr (half_pos hε))
    obtain ⟨k, hkN, hkα, hksdiff⟩ := (hev_N.and (hev_α.and hev_sdiff)).exists
    let m : ℕ := n k
    have hmp_pos : MeasurePreserving (fun x : G ↦ x * a ^ m) μ μ :=
      measurePreserving_mul_right μ (a ^ m)
    have hmp_neg : MeasurePreserving (fun x : G ↦ x * a ^ (-(m : ℤ))) μ μ :=
      measurePreserving_mul_zpow_neg μ a m
    let ψ : G → ℂ := fun x ↦ (invBackwardWeightProd a ω m x : ℂ) * φ x * (E k).indicator 1 x
    have hψ_meas : Measurable ψ :=
      ((Complex.continuous_ofReal.measurable.comp
        (measurable_invBackwardWeightProd a hω_meas m)).mul hφ_meas).mul
          (measurable_const.indicator (hE_meas k))
    obtain ⟨hψ_memLp, hψ_eLpNorm⟩ :=
      memLp_and_eLpNorm_invBackward_mul_indicator_lt μ a ω hω_meas hω_pos m (hE_meas k) f₀ hφ_meas
        hf₀_ae hkα
    have hψ_shift_memLp : MemLp (fun x ↦ ψ (x * a ^ m)) p μ :=
      hψ_memLp.comp_measurePreserving hmp_pos
    let g : Lp ℂ p μ := hψ_shift_memLp.toLp _
    have hg_norm : ‖g‖ < ε := by
      rw [Lp.norm_def]
      have hae : (g : G → ℂ) =ᵐ[μ] ψ ∘ (fun x ↦ x * a ^ m) := MemLp.coeFn_toLp hψ_shift_memLp
      rw [eLpNorm_congr_ae hae, eLpNorm_comp_measurePreserving hψ_meas.aestronglyMeasurable hmp_pos]
      have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hψ_eLpNorm
      rwa [ENNReal.toReal_ofReal hε.le] at hlt
    have hg_ae : (g : G → ℂ) =ᵐ[μ] fun x ↦ ψ (x * a ^ m) := MemLp.coeFn_toLp hψ_shift_memLp
    have hTg_ae : (((T ^ m) g - f₀ : Lp ℂ p μ) : G → ℂ) =ᵐ[μ]
        fun x ↦ φ x * (E k).indicator 1 x - φ x := by
      have hg_shift_ae : ∀ᵐ x ∂μ, g (x * a ^ (-(m : ℤ))) = ψ (x * a ^ (-(m : ℤ)) * a ^ m) :=
        hmp_neg.quasiMeasurePreserving.ae hg_ae
      filter_upwards [Lp.coeFn_sub ((T ^ m) g) f₀,
        weightedTranslation_pow_ae μ (p := p) a ω hω_meas hω_pos hω_bdd m g, hg_shift_ae, hf₀_ae]
        with x hsub hxT hxg hxf₀
      have hx_cancel : x * a ^ (-(m : ℤ)) * a ^ m = x := by
        rw [mul_assoc, ← zpow_natCast a m, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
      have hw_cancel :
          ((invBackwardWeightProd a ω m x)⁻¹ : ℂ) * (invBackwardWeightProd a ω m x : ℂ) = 1 := by
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul,
          inv_mul_cancel₀ (invBackwardWeightProd_ne_zero a hω_pos m x), Complex.ofReal_one]
      rw [hsub, Pi.sub_apply, hxT, hxg, hx_cancel]
      simp only [ψ]
      rw [← mul_assoc, ← mul_assoc, hw_cancel, one_mul, hxf₀]
    have hTgf₀_norm : ‖(T ^ m) g - f₀‖ < ε / 2 := by
      rw [Lp.norm_def, eLpNorm_congr_ae hTg_ae]
      have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top
        (eLpNorm_simple_sdiff_lt μ hp_top hΔ_comp.measurableSet (hE_meas k) hφ_meas hM_nonneg
          hφ_bound hφ_zero_outside hksdiff)
      rwa [ENNReal.toReal_ofReal (half_pos hε).le] at hlt
    have hTgf_norm : ‖(T ^ m) g - f‖ < ε := by
      calc
        ‖(T ^ m) g - f‖ ≤ ‖(T ^ m) g - f₀‖ + ‖f₀ - f‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = ‖(T ^ m) g - f₀‖ + ‖f - f₀‖ := by rw [norm_sub_rev f₀ f]
        _ < ε / 2 + ε / 2 := add_lt_add hTgf₀_norm hff₀
        _ = ε := add_halves ε
    exact ⟨m, g, hkN, hg_norm, hTgf_norm⟩
  · have hΔ_zero : μ Δ = 0 := le_antisymm (le_of_not_gt hΔ_pos) zero_le
    have hf₀_zero : f₀ = 0 := by
      rw [Lp.ext_iff]
      have hae_outside : ∀ᵐ x ∂μ, x ∉ Δ := ae_iff.mpr (by simpa [not_not] using hΔ_zero)
      filter_upwards [hf₀_ae, hae_outside, Lp.coeFn_zero (E := ℂ) (p := p) (μ := μ)]
        with x hxf₀ hxΔ hx0
      have hzero : φ x = 0 := hφ_zero_outside x hxΔ
      rw [hxf₀, hx0, Pi.zero_apply]
      exact hzero
    refine ⟨N + 1, 0, Nat.lt_succ_self N, by simpa using hε, ?_⟩
    rw [map_zero, zero_sub, norm_neg]
    have hf_lt : ‖f‖ < ε / 2 := by simpa [hf₀_zero] using hff₀
    exact hf_lt.trans (half_lt_self hε)

/-- **Theorem 2.6** (`jvectoronLCG-77-arxiv.tex`, Section 2):
When $a \in G$ passes through compact subsets, the extended limit set at the origin fills all
of $L^p(G, \mu)$ ($J_{T_{a,\omega}}(0) = L^p(G)$) if and only if for every compact subset
$\Delta \subseteq G$ with $0 < \mu(\Delta)$, there exist measurable subsets
$E_k \subseteq \Delta$ and a strictly increasing sequence $(n_k)_{k \in \mathbb{N}}$ such that
$\mu(E_k) \to \mu(\Delta)$ and $\mathrm{ess\,sup}_{x \in E_k} \tilde{\omega}_{n_k}(x) \to 0$.
-/
theorem extendedLimitSet_zero_eq_univ_iff_of_passesThroughCompacts {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ]
    [μ.InnerRegularCompactLTTop] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) (a : G)
    (_ha : PassesThroughCompacts a) (ω : G → ℝ) (hω_meas : Measurable ω)
    (hω_pos : ∀ x, 0 < ω x) (hω_bdd : MemLp ω ∞ μ) :
    Dynamics.extendedLimitSet (weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd) 0 =
        Set.univ ↔
      ∀ Δ : Set G, IsCompact Δ → 0 < μ Δ →
        ∃ (E : ℕ → Set G) (n : ℕ → ℕ),
          StrictMono n ∧ (∀ k, E k ⊆ Δ) ∧ (∀ k, MeasurableSet (E k)) ∧
          Filter.Tendsto (fun k ↦ μ (E k)) Filter.atTop (nhds (μ Δ)) ∧
          Filter.Tendsto
            (fun k ↦ essSup (fun x ↦ ENNReal.ofReal (invBackwardWeightProd a ω (n k) x))
              (μ.restrict (E k)))
            Filter.atTop (nhds 0) := by
  let T := weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd
  constructor
  · intro h0 Δ hΔ _hΔ_pos
    have hJ0 : Dynamics.IsJVector T 0 := Dynamics.isJVector_iff.mpr h0
    exact exists_seq_of_step μ a ω (IsCompact.measure_lt_top hΔ).ne
      (step_of_isJVector_zero μ hp_top a ω hω_meas hω_pos hω_bdd hJ0 hΔ)
  · intro h_cond
    rw [← Dynamics.isJVector_iff, Dynamics.isJVector_iff_nhds]
    intro f U hU V hV N
    obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨m, g, hmN, hgU, hgV⟩ := exists_zero_approx_of_invBackwardWeightProd μ hp_top a ω
      hω_meas hω_pos hω_bdd h_cond f N (lt_min hr₁_pos hr₂_pos)
    refine ⟨m, hmN, (T ^ m) g, ?_, ?_⟩
    · refine ⟨g, hr₁ ?_, rfl⟩
      rw [Metric.mem_ball, dist_zero_right]
      exact hgU.trans_le (min_le_left _ _)
    · refine hr₂ ?_
      rw [Metric.mem_ball, dist_eq_norm]
      exact hgV.trans_le (min_le_right _ _)

end Theorem24

/-! ### Theorem 2.8: Interior criterion for $J_{T_{a,\omega}}(0) = L^p(G)$ -/

section Theorem25

private lemma step_of_ball_subset_extendedLimitSet_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (a : G) (ha : PassesThroughCompacts a) (ω : G → ℝ)
    (hω_meas : Measurable ω) (hω_pos : ∀ x, 0 < ω x) (hω_bdd : MemLp ω ∞ μ)
    {r : ℝ} (hr_pos : 0 < r)
    (hball : Metric.ball (0 : Lp ℂ p μ) r ⊆
      Dynamics.extendedLimitSet (weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd) 0)
    {K : Set G} (hK : IsCompact K) (hK_pos : 0 < μ K) (N : ℕ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (m : ℕ) (E : Set G), N < m ∧ E ⊆ K ∧ MeasurableSet E ∧
      μ (K \ E) < ENNReal.ofReal ε₀ ∧
      essSup (fun x ↦ ENNReal.ofReal (invBackwardWeightProd a ω m x)) (μ.restrict E) ≤
        ENNReal.ofReal ε₀ := by
  let T := weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_top
  have hK_fin : μ K ≠ ∞ := (IsCompact.measure_lt_top hK).ne
  let M : ℝ := (μ.real K) ^ (1 / p.toReal)
  have hM_pos : 0 < M :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos hK_pos.ne' hK_fin) _
  let ε : ℝ := min (min (r / 2) ε₀) ((ε₀ / 4) ^ (1 / p.toReal))
  have hε_pos : 0 < ε := lt_min (lt_min (half_pos hr_pos) hε₀)
    (Real.rpow_pos_of_pos (by positivity) _)
  have hε_le_ε₀ : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hε_pow : 2 * ε ^ p.toReal < ε₀ := by
    have h1 : ε ≤ (ε₀ / 4) ^ (1 / p.toReal) := min_le_right _ _
    have h2 : ε ^ p.toReal ≤ ε₀ / 4 := by
      calc
        ε ^ p.toReal ≤ ((ε₀ / 4) ^ (1 / p.toReal)) ^ p.toReal :=
          Real.rpow_le_rpow hε_pos.le h1 hp_pos.le
        _ = ε₀ / 4 := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    linarith
  let c₀ : ℝ := ε / (2 * M)
  have hc₀_pos : 0 < c₀ := by positivity
  let y_K : Lp ℂ p μ := MeasureTheory.indicatorConstLp p hK.measurableSet hK_fin (c₀ : ℂ)
  have hy_ball : y_K ∈ Metric.ball (0 : Lp ℂ p μ) r := by
    rw [Metric.mem_ball, dist_zero_right, norm_indicatorConstLp hp_ne_zero hp_top,
      Complex.norm_real, Real.norm_of_nonneg hc₀_pos.le]
    have heq : c₀ * M = ε / 2 := by simp only [c₀]; field_simp [hM_pos.ne']
    have : ε ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
    rw [heq]; linarith
  obtain ⟨N₀, hN₀⟩ := ha.exists_disjoint hK
  let δ₁ : ℝ := ε ^ 3 / (4 * M)
  let δ₂ : ℝ := ε ^ 2 / (4 * M)
  let δ₃ : ℝ := ε / (4 * M)
  have hδ₂_pos : 0 < δ₂ := by positivity
  have hδ₃_pos : 0 < δ₃ := by positivity
  obtain ⟨m, hm_gt, _, ⟨g, hgU, rfl⟩, hgV⟩ :=
    (Dynamics.mem_extendedLimitSet_iff_nhds T 0 y_K).mp (hball hy_ball)
      (Metric.ball (0 : Lp ℂ p μ) δ₁) (Metric.ball_mem_nhds _ (by positivity))
      (Metric.ball y_K δ₂) (Metric.ball_mem_nhds _ hδ₂_pos) (max N N₀)
  have hmN : N < m := lt_of_le_of_lt (le_max_left _ _) hm_gt
  have hdisj : Disjoint K ((· * a ^ m) '' K) :=
    (hN₀ m (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hm_gt))).1
  have hg_norm : ‖g‖ < ε * δ₂ := by
    have h1 : ‖g‖ < δ₁ := by simpa [Metric.mem_ball, dist_zero_right] using hgU
    have heq : δ₁ = ε * δ₂ := by simp only [δ₁, δ₂]; ring
    rwa [heq] at h1
  have hTg_norm : ‖(T ^ m) g - y_K‖ < ε * δ₃ := by
    have h1 : ‖(T ^ m) g - y_K‖ < δ₂ := by simpa [Metric.mem_ball, dist_eq_norm] using hgV
    have heq : δ₂ = ε * δ₃ := by simp only [δ₂, δ₃]; ring
    rwa [heq] at h1
  let C : Set G := {x ∈ univ \ K | δ₂ ≤ ‖g x‖}
  let D : Set G :=
    {x ∈ K | δ₃ ≤ ‖((invBackwardWeightProd a ω m x)⁻¹ : ℂ) * g (x * a ^ (-(m : ℤ))) - (c₀ : ℂ)‖}
  let E : Set G := K \ (D ∪ ((· * a ^ m) '' C))
  have hC_meas : MeasurableSet C :=
    (MeasurableSet.univ.diff hK.measurableSet).inter
      (Measurable.norm (Lp.stronglyMeasurable g).measurable measurableSet_Ici)
  have hD_meas : MeasurableSet D :=
    measurableSet_backward_dev_ge a hω_meas m g hK.measurableSet (c₀ : ℂ) δ₃
  have hE_meas : MeasurableSet E :=
    hK.measurableSet.diff (hD_meas.union (measurableSet_right_translate_pow a m hC_meas))
  have hC_sub : C ⊆ {x | δ₂ ≤ ‖g x‖} := fun _ hx ↦ hx.2
  have hC_lt : μ C < ENNReal.ofReal (ε ^ p.toReal) :=
    (measure_mono hC_sub).trans_lt
      (measure_ge_lt_of_norm_Lp_lt_mul hp_top g hε_pos hδ₂_pos hg_norm)
  have hD_lt : μ D < ENNReal.ofReal (ε ^ p.toReal) :=
    measure_backward_dev_lt μ hp_top a ω hω_meas hω_pos hω_bdd hK.measurableSet hK_fin
      (c₀ : ℂ) m g hε_pos hδ₃_pos hTg_norm
  have hsdiff_lt : μ (K \ E) < ENNReal.ofReal ε₀ := by
    have hsub : K \ E ⊆ D ∪ ((· * a ^ m) '' C) :=
      fun x hx ↦ by_contra fun hnot ↦ hx.2 ⟨hx.1, hnot⟩
    calc
      μ (K \ E) ≤ μ D + μ ((· * a ^ m) '' C) :=
        (measure_mono hsub).trans (measure_union_le _ _)
      _ = μ D + μ C := by rw [measure_right_translate_pow μ a m hC_meas]
      _ < ENNReal.ofReal (ε ^ p.toReal) + ENNReal.ofReal (ε ^ p.toReal) :=
        ENNReal.add_lt_add hD_lt hC_lt
      _ = ENNReal.ofReal (2 * ε ^ p.toReal) := by
        rw [← ENNReal.ofReal_add (Real.rpow_nonneg hε_pos.le _) (Real.rpow_nonneg hε_pos.le _),
          two_mul]
      _ < ENNReal.ofReal ε₀ := (ENNReal.ofReal_lt_ofReal_iff hε₀).mpr hε_pow
  refine ⟨m, E, hmN, sdiff_subset, hE_meas, hsdiff_lt,
    essSup_ofReal_restrict_le μ hE_meas fun x hxE ↦ ?_⟩
  have hyK : x * a ^ (-(m : ℤ)) ∉ K := by
    intro hy
    have hx_mem : x ∈ (· * a ^ m) '' K := by
      rw [right_translate_eq_preimage_zpow]
      exact hy
    exact Set.disjoint_left.mp hdisj hxE.1 hx_mem
  have hyC : x * a ^ (-(m : ℤ)) ∉ C := fun hy ↦
    hxE.2 (Or.inr (by rw [right_translate_eq_preimage_zpow]; exact hy))
  have hD_lt' :
      ‖((invBackwardWeightProd a ω m x)⁻¹ : ℂ) * g (x * a ^ (-(m : ℤ))) - (c₀ : ℂ)‖ < δ₃ :=
    lt_of_not_ge fun hge ↦ hxE.2 (Or.inl ⟨hxE.1, hge⟩)
  have h_diff : c₀ - δ₃ = δ₃ := by simp only [c₀, δ₃]; ring
  have h_div : δ₂ / δ₃ ≤ ε₀ := by
    have heq : δ₂ / δ₃ = ε := by simp only [δ₂, δ₃]; field_simp [hε_pos.ne', hM_pos.ne']
    exact heq.le.trans hε_le_ε₀
  exact invBackwardWeightProd_le_of_dev_lt a hω_pos m x (g (x * a ^ (-(m : ℤ)))) hc₀_pos.le
    hδ₃_pos hD_lt' h_diff.ge (lt_of_not_ge fun hge ↦ hyC ⟨⟨trivial, hyK⟩, hge⟩) h_div

/-- **Theorem 2.8** (`jvectoronLCG-77-arxiv.tex`, Section 2):
When $a \in G$ passes through compact subsets, the origin $0 \in L^p(G, \mu)$ lies in the
interior of $J_{T_{a,\omega}}(0)$ if and only if $J_{T_{a,\omega}}(0) = L^p(G)$. -/
theorem zero_mem_interior_extendedLimitSet_zero_iff {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) (a : G) (ha : PassesThroughCompacts a)
    (ω : G → ℝ) (hω_meas : Measurable ω) (hω_pos : ∀ x, 0 < ω x)
    (hω_bdd : MemLp ω ∞ μ) :
    (0 : Lp ℂ p μ) ∈
        interior (Dynamics.extendedLimitSet (weightedTranslation μ (p := p) a ω hω_meas
          hω_pos hω_bdd) 0) ↔
      Dynamics.extendedLimitSet (weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd) 0 =
        Set.univ := by
  let T := weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd
  constructor
  · intro hint
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    rw [extendedLimitSet_zero_eq_univ_iff_of_passesThroughCompacts μ hp_top a ha ω hω_meas hω_pos
      hω_bdd]
    intro K hK hK_pos
    exact exists_seq_of_step μ a ω (IsCompact.measure_lt_top hK).ne
      (step_of_ball_subset_extendedLimitSet_zero μ hp_top a ha ω hω_meas hω_pos hω_bdd
        hr_pos hball hK hK_pos)
  · intro huniv
    change (0 : Lp ℂ p μ) ∈ interior (Dynamics.extendedLimitSet T 0)
    rw [huniv, interior_univ]
    trivial

end Theorem25

end Papers.arxiv_2506_04730

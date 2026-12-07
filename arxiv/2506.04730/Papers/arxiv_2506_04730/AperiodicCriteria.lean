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

import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-!
# Necessary Condition and Level-Set Decay for $J$-Class Weighted Translations

This module formalizes the necessary weight-product exhaustion condition for $J$-class weighted
translation operators on $L^p(G, \mu)$ ($1 \le p < \infty$) when $a \in G$ passes through compact
subsets, together with the level-set decay property of nonzero $J$-vectors and reusable measure and
essential supremum estimates, corresponding to Theorem 2.1 and Remark 2.2 of
Imanzadeh Fard, Azimi, and Akbarbaglu, *"$J$-class weighted translations on locally compact
groups"*, `arXiv:2506.04730v2`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.«arxiv-2506.04730».isJClass_weightedTranslation_necessity`: Theorem 2.1,
  necessary weight-product exhaustion condition along compact sets $\Delta$ of positive measure
  when $T_{a,\omega}$ is $J$-class (`PaperLib.Dynamics.IsJClass`, admitting a nonzero $J$-vector)
  and $a$ passes through compact subsets.
- `Papers.«arxiv-2506.04730».isJVector_weightedTranslation_necessity` and
  `Papers.«arxiv-2506.04730».exists_isJVector_weightedTranslation_necessity`: Theorem 2.1 for any
  $J$-vector (including $f = 0$, covering the literal Section 1 definition $\exists f, J_T(f) =
  L^p(G)$).
- `Papers.«arxiv-2506.04730».forwardWeightProd_essSup_tendsto_zero_of_isJVector`: Remark 2.2,
  vanishing essential supremum of forward weight products $\omega_n$ on large subsets of level sets
  $\{x : |f(x)| \ge 1/(m+1)\}$ of a nonzero $J$-vector $f$.

## Source correspondence

- `isJClass_weightedTranslation_necessity`, `isJVector_weightedTranslation_necessity`, and
  `exists_isJVector_weightedTranslation_necessity`: Section 1 and Section 2, Theorem 2.1
  (`jvectoronLCG-77-arxiv.tex`).
- `forwardWeightProd_essSup_tendsto_zero_of_isJVector`: Section 2, Remark 2.2
  (`jvectoronLCG-77-arxiv.tex`).
-/

public section

open Filter MeasureTheory Set PaperLib
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2506_04730

/-! ### Measure, translation, and essential supremum helpers -/

section Helpers

/-- Measurability of the forward weight product $\omega_m$. -/
theorem measurable_forwardWeightProd {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (a : G) {ω : G → ℝ}
    (hω_meas : Measurable ω) (m : ℕ) :
    Measurable (forwardWeightProd a ω m) := by
  rw [forwardWeightProd_def]
  exact Finset.measurable_prod _ fun _ _ ↦ hω_meas.comp (measurable_mul_const _)

/-- Measurability of the inverse backward weight product $\tilde{\omega}_m$. -/
theorem measurable_invBackwardWeightProd {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (a : G) {ω : G → ℝ}
    (hω_meas : Measurable ω) (m : ℕ) :
    Measurable (invBackwardWeightProd a ω m) := by
  rw [invBackwardWeightProd_def]
  exact (Finset.measurable_prod _ fun _ _ ↦ hω_meas.comp (measurable_mul_const _)).inv

/-- Measurability of the deviation set $\{x \in K : \delta \le \|\tilde{\omega}_m(x)^{-1}
g(x a^{-m}) - c_0\|\}$. -/
theorem measurableSet_backward_dev_ge {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} (a : G)
    {ω : G → ℝ} (hω_meas : Measurable ω) (m : ℕ) {p : ℝ≥0∞} (g : Lp ℂ p μ) {K : Set G}
    (hK : MeasurableSet K) (c₀ : ℂ) (δ : ℝ) :
    MeasurableSet
      {x ∈ K | δ ≤ ‖((invBackwardWeightProd a ω m x)⁻¹ : ℂ) * g (x * a ^ (-(m : ℤ))) - c₀‖} := by
  have h1 : Measurable (fun x : G ↦ ((invBackwardWeightProd a ω m x)⁻¹ : ℂ)) :=
    (Complex.continuous_ofReal.measurable.comp (measurable_invBackwardWeightProd a hω_meas m)).inv
  have h2 : Measurable (fun x : G ↦ g (x * a ^ (-(m : ℤ)))) :=
    (Lp.stronglyMeasurable g).measurable.comp (measurable_mul_const _)
  exact hK.inter (Measurable.norm ((h1.mul h2).sub measurable_const) measurableSet_Ici)

/-- Right multiplication by $a^{-m}$ preserves a right-invariant measure $\mu$. -/
theorem measurePreserving_mul_zpow_neg {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] (a : G) (m : ℕ) :
    MeasurePreserving (fun x : G ↦ x * a ^ (-(m : ℤ))) μ μ := by
  have hdiv : (fun x : G ↦ x / a ^ m) = (fun x : G ↦ x * a ^ (-(m : ℤ))) := by
    ext x
    rw [div_eq_mul_inv, zpow_neg, zpow_natCast]
  simpa only [hdiv] using measurePreserving_div_right μ (a ^ m)

/-- Right translation $S a^m$ expressed as preimage under right multiplication by $a^{-m}$. -/
theorem right_translate_eq_preimage_zpow {G : Type*} [Group G] (a : G) (m : ℕ)
    (S : Set G) :
    (· * a ^ m) '' S = (fun x : G ↦ x * a ^ (-(m : ℤ))) ⁻¹' S := by
  ext y
  simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h : x * a ^ m * a ^ (-(m : ℤ)) = x := by
      rw [mul_assoc, ← zpow_natCast a m, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
    rwa [h]
  · intro hy
    refine ⟨y * a ^ (-(m : ℤ)), hy, ?_⟩
    rw [mul_assoc, ← zpow_natCast a m, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]

/-- Measurability of the right translate $S a^m$. -/
theorem measurableSet_right_translate_pow {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (a : G) (m : ℕ) {S : Set G}
    (hS : MeasurableSet S) :
    MeasurableSet ((· * a ^ m) '' S) := by
  rw [right_translate_eq_preimage_zpow]
  exact hS.preimage (measurable_mul_const _)

/-- Right-invariance of $\mu(S a^m) = \mu(S)$ for measurable $S$. -/
theorem measure_right_translate_pow {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] (a : G) (m : ℕ) {S : Set G} (hS : MeasurableSet S) :
    μ ((· * a ^ m) '' S) = μ S := by
  rw [right_translate_eq_preimage_zpow]
  exact (measurePreserving_mul_zpow_neg μ a m).measure_preimage hS.nullMeasurableSet

/-- Chebyshev $L^p$ measure bound: $\|g\|_{L^p} < c \delta$ implies
$\mu(\{x : \delta \le \|g(x)\|\}) < c^p$. -/
theorem measure_ge_lt_of_norm_Lp_lt_mul {G : Type*} [MeasurableSpace G] {μ : Measure G}
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) (g : Lp ℂ p μ)
    {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hg : ‖g‖ < c * δ) :
    μ {x | δ ≤ ‖g x‖} < ENNReal.ofReal (c ^ p.toReal) := by
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_top
  have hset : {x | δ ≤ ‖g x‖} = {x | ENNReal.ofReal δ ≤ ‖g x‖ₑ} := by
    ext x
    simp only [Set.mem_ofPred_eq, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
  have hcheb : ENNReal.ofReal δ ^ p.toReal * μ {x | δ ≤ ‖g x‖} ≤
      eLpNorm (g : G → ℂ) p μ ^ p.toReal := by
    rw [hset]
    exact mul_meas_ge_le_pow_eLpNorm' (μ := μ) hp_ne_zero hp_top (ENNReal.ofReal δ)
  have hnorm_eq : eLpNorm (g : G → ℂ) p μ = ENNReal.ofReal ‖g‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]
  have hright : eLpNorm (g : G → ℂ) p μ ^ p.toReal <
      ENNReal.ofReal (δ ^ p.toReal) * ENNReal.ofReal (c ^ p.toReal) := by
    rw [hnorm_eq, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg g) hp_pos.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ.le _), ← Real.mul_rpow hδ.le hc.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (Real.rpow_lt_rpow (norm_nonneg g) (by linarith) hp_pos)
  rw [ENNReal.ofReal_rpow_of_pos hδ] at hcheb
  have hlt : ENNReal.ofReal (δ ^ p.toReal) * μ {x | δ ≤ ‖g x‖} <
      ENNReal.ofReal (δ ^ p.toReal) * ENNReal.ofReal (c ^ p.toReal) :=
    hcheb.trans_lt hright
  have hd_pos : 0 < ENNReal.ofReal (δ ^ p.toReal) :=
    ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hδ _)
  exact (ENNReal.mul_lt_mul_iff_right hd_pos.ne' ENNReal.ofReal_ne_top).mp hlt

/-- Measure bound on the deviation set $\{x \in K : \delta \le \|\tilde{\omega}_m(x)^{-1}
g(x a^{-m}) - c_0\|\}$ from $\|T_{a,\omega}^m g - c_0 \chi_K\|_{L^p} < r \delta$. -/
theorem measure_backward_dev_lt {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) (a : G)
    (ω : G → ℝ) (hω_meas : Measurable ω) (hω_pos : ∀ x, 0 < ω x) (hω_bdd : MemLp ω ∞ μ)
    {K : Set G} (hK_meas : MeasurableSet K)
    (hK_fin : μ K ≠ ∞) (c₀ : ℂ) (m : ℕ) (g : Lp ℂ p μ) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hTg : ‖(weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd ^ m) g -
      MeasureTheory.indicatorConstLp p hK_meas hK_fin c₀‖ < r * δ) :
    μ {x ∈ K | δ ≤ ‖((invBackwardWeightProd a ω m x)⁻¹ : ℂ) * g (x * a ^ (-(m : ℤ))) - c₀‖} <
      ENNReal.ofReal (r ^ p.toReal) := by
  let T := weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd
  let χ := MeasureTheory.indicatorConstLp p hK_meas hK_fin c₀
  have hae : {x ∈ K | δ ≤ ‖((invBackwardWeightProd a ω m x)⁻¹ : ℂ) * g (x * a ^ (-(m : ℤ))) - c₀‖}
      ≤ᵐ[μ] {x | δ ≤ ‖((T ^ m) g - χ) x‖} := by
    filter_upwards [weightedTranslation_pow_ae μ (p := p) a ω hω_meas hω_pos hω_bdd m g,
      indicatorConstLp_coeFn_mem (p := p) (hs := hK_meas) (hμs := hK_fin) (c := c₀),
      Lp.coeFn_sub ((T ^ m) g) χ] with x hxT hxχ hxsub hxD
    rw [hxsub, Pi.sub_apply, hxT, hxχ hxD.1]
    exact hxD.2
  exact (measure_mono_ae hae).trans_lt
    (measure_ge_lt_of_norm_Lp_lt_mul hp_top ((T ^ m) g - χ) hr hδ hTg)

/-- Pointwise upper bound on $\tilde{\omega}_m(x)$ from $\|\tilde{\omega}_m(x)^{-1} y - c_0\|
< \beta$ and $\|y\| < \gamma$. -/
theorem invBackwardWeightProd_le_of_dev_lt {G : Type*} [Group G] (a : G) {ω : G → ℝ}
    (hω_pos : ∀ x, 0 < ω x) (m : ℕ) (x : G) (y : ℂ) {c₀ α β ε : ℝ} (hc₀ : 0 ≤ c₀)
    (hα : 0 < α) (hdev : ‖((invBackwardWeightProd a ω m x)⁻¹ : ℂ) * y - (c₀ : ℂ)‖ < β)
    (hcβ : α ≤ c₀ - β) {γ : ℝ} (hy : ‖y‖ < γ) (hbound : γ / α ≤ ε) :
    invBackwardWeightProd a ω m x ≤ ε := by
  have hw_pos : 0 < invBackwardWeightProd a ω m x := invBackwardWeightProd_pos a hω_pos m x
  have hrev : α < (invBackwardWeightProd a ω m x)⁻¹ * ‖y‖ := by
    have h1 : ‖(c₀ : ℂ)‖ - ‖((invBackwardWeightProd a ω m x)⁻¹ : ℂ) * y‖ ≤
        ‖(c₀ : ℂ) - ((invBackwardWeightProd a ω m x)⁻¹ : ℂ) * y‖ :=
      norm_sub_norm_le _ _
    rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hc₀, norm_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg hw_pos.le] at h1
    linarith
  have hprod_lt : invBackwardWeightProd a ω m x * α < γ := by
    have hmul := mul_lt_mul_of_pos_left hrev hw_pos
    rw [← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul] at hmul
    exact hmul.trans hy
  exact ((lt_div_iff₀ hα).mpr hprod_lt).le.trans hbound

/-- Essential supremum bound on a measurable subset $E$ from a pointwise bound on $E$. -/
theorem essSup_ofReal_restrict_le {G : Type*} [MeasurableSpace G] (μ : Measure G)
    {E : Set G} (hE : MeasurableSet E) {h : G → ℝ} {c : ℝ} (hh : ∀ x ∈ E, h x ≤ c) :
    essSup (fun x ↦ ENNReal.ofReal (h x)) (μ.restrict E) ≤ ENNReal.ofReal c := by
  refine essSup_le_of_ae_le (ENNReal.ofReal c) ?_
  filter_upwards [ae_restrict_mem hE] with x hxE
  exact ENNReal.ofReal_le_ofReal (hh x hxE)

private lemma tendsto_measure_sub_of_tendsto_sdiff {G : Type*} [MeasurableSpace G]
    (μ : Measure G) {Δ : Set G} (hΔ_fin : μ Δ ≠ ∞) {E : ℕ → Set G}
    (hE_sub : ∀ k, E k ⊆ Δ) (hE_meas : ∀ k, MeasurableSet (E k))
    (hsdiff : Filter.Tendsto (fun k ↦ μ (Δ \ E k)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ μ (E k)) Filter.atTop (nhds (μ Δ)) := by
  have heq : (fun k ↦ μ (E k)) = fun k ↦ μ Δ - μ (Δ \ E k) := by
    funext k
    have hadd : μ (E k) + μ (Δ \ E k) = μ Δ := by
      simpa only [Set.union_eq_right.mpr (hE_sub k)] using
        measure_add_sdiff (hE_meas k).nullMeasurableSet Δ
    rw [← hadd, ENNReal.add_sub_cancel_right
      (ne_top_of_le_ne_top hΔ_fin (measure_mono sdiff_subset))]
  rw [heq]
  simpa only [tsub_zero] using ENNReal.Tendsto.sub tendsto_const_nhds hsdiff (Or.inl hΔ_fin)

/-- Convergence $\mu(\Delta \setminus E_k) \to 0$ from $\mu(E_k) \to \mu(\Delta)$ when
$E_k \subseteq \Delta$ and $\mu(\Delta) < \infty$. -/
theorem tendsto_sdiff_of_tendsto_measure {G : Type*} [MeasurableSpace G]
    (μ : Measure G) {Δ : Set G} (hΔ_fin : μ Δ ≠ ∞) {E : ℕ → Set G}
    (hE_sub : ∀ k, E k ⊆ Δ) (hE_meas : ∀ k, MeasurableSet (E k))
    (hE_tendsto : Filter.Tendsto (fun k ↦ μ (E k)) Filter.atTop (nhds (μ Δ))) :
    Filter.Tendsto (fun k ↦ μ (Δ \ E k)) Filter.atTop (nhds 0) := by
  have heq : (fun k ↦ μ (Δ \ E k)) = fun k ↦ μ Δ - μ (E k) := by
    funext k
    have hadd : μ (E k) + μ (Δ \ E k) = μ Δ := by
      simpa only [Set.union_eq_right.mpr (hE_sub k)] using
        measure_add_sdiff (hE_meas k).nullMeasurableSet Δ
    rw [← hadd, ENNReal.add_sub_cancel_left
      (ne_top_of_le_ne_top hΔ_fin (measure_mono (hE_sub k)))]
  rw [heq]
  simpa only [tsub_self] using ENNReal.Tendsto.sub tendsto_const_nhds hE_tendsto (Or.inl hΔ_fin)

private lemma tendsto_essSup_ofReal_zero_of_le {G : Type*} [MeasurableSpace G]
    (μ : Measure G) (E : ℕ → Set G) (h : ℕ → G → ℝ) {b : ℕ → ℝ}
    (hle : ∀ k, essSup (fun x ↦ ENNReal.ofReal (h k x)) (μ.restrict (E k)) ≤
      ENNReal.ofReal (b k))
    (hb_tendsto : Filter.Tendsto b Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k ↦ essSup (fun x ↦ ENNReal.ofReal (h k x)) (μ.restrict (E k)))
      Filter.atTop (nhds 0) := by
  have hofReal : Filter.Tendsto (fun k ↦ ENNReal.ofReal (b k)) Filter.atTop (nhds 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hb_tendsto
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal
    (fun _ ↦ zero_le) hle

/-- Diagonal sequence extraction from single-step small-complement approximations. -/
theorem exists_seq_of_step {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)
    (a : G) (ω : G → ℝ) {Δ : Set G} (hΔ_fin : μ Δ ≠ ∞)
    (hstep : ∀ (N : ℕ) (ε : ℝ), 0 < ε →
      ∃ (m : ℕ) (E : Set G), N < m ∧ E ⊆ Δ ∧ MeasurableSet E ∧
        μ (Δ \ E) < ENNReal.ofReal ε ∧
        essSup (fun x ↦ ENNReal.ofReal (invBackwardWeightProd a ω m x)) (μ.restrict E) ≤
          ENNReal.ofReal ε) :
    ∃ (E : ℕ → Set G) (n : ℕ → ℕ),
      StrictMono n ∧ (∀ k, E k ⊆ Δ) ∧ (∀ k, MeasurableSet (E k)) ∧
      Filter.Tendsto (fun k ↦ μ (E k)) Filter.atTop (nhds (μ Δ)) ∧
      Filter.Tendsto
        (fun k ↦ essSup (fun x ↦ ENNReal.ofReal (invBackwardWeightProd a ω (n k) x))
          (μ.restrict (E k)))
        Filter.atTop (nhds 0) := by
  let P (k : ℕ) :=
    {p : ℕ × Set G //
      p.2 ⊆ Δ ∧ MeasurableSet p.2 ∧
      μ (Δ \ p.2) < ENNReal.ofReal (1 / (k + 1 : ℝ)) ∧
      essSup (fun x ↦ ENNReal.ofReal (invBackwardWeightProd a ω p.1 x)) (μ.restrict p.2) ≤
        ENNReal.ofReal (1 / (k + 1 : ℝ))}
  let step0 : P 0 :=
    let h0 := hstep 0 1 zero_lt_one
    let hm := Classical.choose_spec h0
    let hE := Classical.choose_spec hm
    ⟨(Classical.choose h0, Classical.choose hm),
      hE.2.1, hE.2.2.1, by simpa using hE.2.2.2.1, by simpa using hE.2.2.2.2⟩
  let stepSucc : ∀ k : ℕ, P k → P (k + 1) := fun k prev ↦
    let hk := hstep prev.1.1 (1 / (k + 2 : ℝ)) (by positivity)
    let hm := Classical.choose_spec hk
    let hE := Classical.choose_spec hm
    ⟨(Classical.choose hk, Classical.choose hm),
      hE.2.1, hE.2.2.1,
      by convert hE.2.2.2.1 using 2; push_cast; ring,
      by convert hE.2.2.2.2 using 2; push_cast; ring⟩
  let seq : (k : ℕ) → P k := Nat.rec step0 stepSucc
  have hlt : ∀ k : ℕ, (seq k).1.1 < (seq (k + 1)).1.1 := fun k ↦ by
    dsimp only [seq, stepSucc]
    exact (Classical.choose_spec
      (Classical.choose_spec (hstep (seq k).1.1 (1 / (k + 2 : ℝ)) (by positivity)))).1
  let n : ℕ → ℕ := fun k ↦ (seq k).1.1
  let E : ℕ → Set G := fun k ↦ (seq k).1.2
  have hb : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (k + 1 : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hsdiff : Filter.Tendsto (fun k ↦ μ (Δ \ E k)) Filter.atTop (nhds 0) := by
    have hofReal : Filter.Tendsto (fun k : ℕ ↦ ENNReal.ofReal (1 / (k + 1 : ℝ)))
        Filter.atTop (nhds 0) := by
      simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hb
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hofReal
      (fun _ ↦ zero_le) (fun k ↦ (seq k).2.2.2.1.le)
  refine ⟨E, n, strictMono_nat_of_lt_succ hlt,
    fun k ↦ (seq k).2.1, fun k ↦ (seq k).2.2.1,
    tendsto_measure_sub_of_tendsto_sdiff μ hΔ_fin (fun k ↦ (seq k).2.1) (fun k ↦ (seq k).2.2.1)
      hsdiff,
    tendsto_essSup_ofReal_zero_of_le μ E (fun k x ↦ invBackwardWeightProd a ω (n k) x)
      (fun k ↦ (seq k).2.2.2.2) hb⟩

/-- $L^p$-membership and norm bound for $\tilde{\omega}_m \varphi \mathbf{1}_E$. -/
theorem memLp_and_eLpNorm_invBackward_mul_indicator_lt {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : G) (ω : G → ℝ) (hω_meas : Measurable ω)
    (hω_pos : ∀ x, 0 < ω x) (m : ℕ) {E : Set G} (hE_meas : MeasurableSet E)
    (f₀ : Lp ℂ p μ) {φ : G → ℂ} (hφ_meas : Measurable φ) (hf₀_ae : (f₀ : G → ℂ) =ᵐ[μ] φ)
    {ε : ℝ}
    (hα : essSup (fun x ↦ ENNReal.ofReal (invBackwardWeightProd a ω m x)) (μ.restrict E) *
      ENNReal.ofReal (‖f₀‖ + 1) < ENNReal.ofReal ε) :
    MemLp (fun x ↦ (invBackwardWeightProd a ω m x : ℂ) * φ x * E.indicator 1 x) p μ ∧
      eLpNorm (fun x ↦ (invBackwardWeightProd a ω m x : ℂ) * φ x * E.indicator 1 x) p μ <
        ENNReal.ofReal ε := by
  let α := essSup (fun x ↦ ENNReal.ofReal (invBackwardWeightProd a ω m x)) (μ.restrict E)
  have hpos_f₀ : (0 : ℝ≥0∞) < ENNReal.ofReal (‖f₀‖ + 1) :=
    ENNReal.ofReal_pos.mpr (add_pos_of_nonneg_of_pos (norm_nonneg f₀) zero_lt_one)
  have hα_ne_top : α ≠ ∞ := by
    intro htop
    have hα' : α * ENNReal.ofReal (‖f₀‖ + 1) < ENNReal.ofReal ε := hα
    rw [htop, ENNReal.top_mul hpos_f₀.ne'] at hα'
    exact not_top_lt hα'
  have hae_E : ∀ᵐ y ∂μ, y ∈ E → ENNReal.ofReal (invBackwardWeightProd a ω m y) ≤ α :=
    (ae_restrict_iff' hE_meas).mp ae_le_essSup
  have hmeas : AEStronglyMeasurable
      (fun x ↦ (invBackwardWeightProd a ω m x : ℂ) * φ x * E.indicator 1 x) μ :=
    (((Complex.continuous_ofReal.measurable.comp
      (measurable_invBackwardWeightProd a hω_meas m)).mul hφ_meas).mul
        (measurable_const.indicator hE_meas)).aestronglyMeasurable
  have hbound : ∀ᵐ y ∂μ,
      ‖(invBackwardWeightProd a ω m y : ℂ) * φ y * E.indicator 1 y‖ ≤ α.toReal * ‖f₀ y‖ := by
    filter_upwards [hae_E, hf₀_ae] with y hyE hyf₀
    by_cases hy : y ∈ E
    · have hw_le : invBackwardWeightProd a ω m y ≤ α.toReal := by
        have := ENNReal.toReal_mono hα_ne_top (hyE hy)
        rwa [ENNReal.toReal_ofReal (invBackwardWeightProd_pos a hω_pos m y).le] at this
      calc
        ‖(invBackwardWeightProd a ω m y : ℂ) * φ y * E.indicator 1 y‖
          = invBackwardWeightProd a ω m y * ‖φ y‖ := by
            simp only [Set.indicator_of_mem hy, Pi.one_apply, mul_one, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (invBackwardWeightProd_pos a hω_pos m y).le]
        _ = invBackwardWeightProd a ω m y * ‖f₀ y‖ := by rw [hyf₀]
        _ ≤ α.toReal * ‖f₀ y‖ := mul_le_mul_of_nonneg_right hw_le (norm_nonneg _)
    · simp only [Set.indicator_of_notMem hy, mul_zero, norm_zero]
      exact mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)
  have h1 : eLpNorm (fun x ↦ (invBackwardWeightProd a ω m x : ℂ) * φ x * E.indicator 1 x) p μ ≤
      α * eLpNorm (f₀ : G → ℂ) p μ := by
    calc
      eLpNorm (fun x ↦ (invBackwardWeightProd a ω m x : ℂ) * φ x * E.indicator 1 x) p μ
        ≤ ENNReal.ofReal α.toReal * eLpNorm (f₀ : G → ℂ) p μ :=
          eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas hbound p
      _ = α * eLpNorm (f₀ : G → ℂ) p μ := by rw [ENNReal.ofReal_toReal hα_ne_top]
  have h2 : eLpNorm (f₀ : G → ℂ) p μ ≤ ENNReal.ofReal (‖f₀‖ + 1) := by
    rw [Lp.norm_def]
    calc
      eLpNorm (f₀ : G → ℂ) p μ
        = ENNReal.ofReal (eLpNorm (f₀ : G → ℂ) p μ).toReal :=
          (ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f₀)).symm
      _ ≤ ENNReal.ofReal ((eLpNorm (f₀ : G → ℂ) p μ).toReal + 1) :=
          ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
  exact ⟨(Lp.memLp f₀).of_le_mul hmeas hbound,
    (h1.trans (mul_le_mul_of_nonneg_left h2 (zero_le : (0 : ℝ≥0∞) ≤ α))).trans_lt hα⟩

/-- $L^p$ seminorm bound on $\varphi \mathbf{1}_E - \varphi$ when $\varphi$ is supported on
$\Delta$ and bounded by $M$. -/
theorem eLpNorm_simple_sdiff_lt {G : Type*} [MeasurableSpace G] (μ : Measure G)
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) {Δ E : Set G}
    (hΔ_meas : MeasurableSet Δ) (hE_meas : MeasurableSet E) {φ : G → ℂ} (hφ_meas : Measurable φ)
    {M η : ℝ} (hM : 0 ≤ M) (hφ_bound : ∀ x, ‖φ x‖ ≤ M) (hφ_zero : ∀ x ∉ Δ, φ x = 0)
    (hsdiff : ENNReal.ofReal (M + 1) * μ (Δ \ E) ^ (1 / p.toReal) < ENNReal.ofReal η) :
    eLpNorm (fun x ↦ φ x * E.indicator 1 x - φ x) p μ < ENNReal.ofReal η := by
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hM1 : 0 ≤ M + 1 := add_nonneg hM zero_le_one
  have hdom : ∀ x,
      ‖φ x * E.indicator 1 x - φ x‖ₑ ≤ ‖(Δ \ E).indicator (fun _ ↦ (M + 1 : ℝ)) x‖ₑ := by
    intro x
    by_cases hxE : x ∈ E
    · simp [Set.indicator_of_mem hxE]
    · by_cases hxΔ : x ∈ Δ
      · have hle : ‖φ x * E.indicator 1 x - φ x‖ ≤ M + 1 := by
          simp only [Set.indicator_of_notMem hxE, mul_zero, zero_sub, norm_neg]
          exact (hφ_bound x).trans (le_add_of_nonneg_right zero_le_one)
        have hx_sdiff : x ∈ Δ \ E := ⟨hxΔ, hxE⟩
        rw [Set.indicator_of_mem hx_sdiff, Real.eNorm_eq_ofReal hM1, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hle
      · simp [hφ_zero x hxΔ]
  have hmeas : AEStronglyMeasurable (fun x ↦ φ x * E.indicator 1 x - φ x) μ :=
    ((hφ_meas.mul (measurable_const.indicator hE_meas)).sub hφ_meas).aestronglyMeasurable
  calc
    eLpNorm (fun x ↦ φ x * E.indicator 1 x - φ x) p μ
      ≤ eLpNorm ((Δ \ E).indicator (fun _ ↦ (M + 1 : ℝ))) p μ :=
        eLpNorm_mono_eNorm hmeas hdom
    _ = ‖(M + 1 : ℝ)‖ₑ * μ (Δ \ E) ^ (1 / p.toReal) :=
        eLpNorm_indicator_const (hΔ_meas.diff hE_meas).nullMeasurableSet hp_ne_zero hp_top
    _ = ENNReal.ofReal (M + 1) * μ (Δ \ E) ^ (1 / p.toReal) := by
        rw [Real.eNorm_eq_ofReal hM1]
    _ < ENNReal.ofReal η := hsdiff

end Helpers

/-! ### Step lemmas for $J$-vectors at $0$ and nonzero $J$-vectors -/

section StepLemmas

/-- Single-step small-complement inverse backward weight bound when $0$ is a $J$-vector. -/
theorem step_of_isJVector_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (a : G) (ω : G → ℝ)
    (hω_meas : Measurable ω) (hω_pos : ∀ x, 0 < ω x) (hω_bdd : MemLp ω ∞ μ)
    (h0 : Dynamics.IsJVector (weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd) 0)
    {Δ : Set G} (hΔ : IsCompact Δ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (E : Set G), N < m ∧ E ⊆ Δ ∧ MeasurableSet E ∧
      μ (Δ \ E) < ENNReal.ofReal ε ∧
      essSup (fun x ↦ ENNReal.ofReal (invBackwardWeightProd a ω m x)) (μ.restrict E) ≤
        ENNReal.ofReal ε := by
  let T := weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_top
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  let η : ℝ := min (1 / 2) (min (ε' / 2) ((ε' / 4) ^ (1 / p.toReal)))
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (half_pos hε'_pos)
    (Real.rpow_pos_of_pos (by positivity) _))
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_div : η / (1 - η) ≤ ε := by
    have h1 : 1 / 2 ≤ 1 - η := by linarith
    have h2 : η ≤ ε' / 2 := (min_le_right _ _).trans (min_le_left _ _)
    calc
      η / (1 - η) ≤ (ε' / 2) / (1 / 2) := div_le_div₀ (by positivity) h2 (by norm_num) h1
      _ = ε' := by ring
      _ ≤ ε := min_le_left _ _
  have hη_pow : 2 * η ^ p.toReal < ε := by
    have h1 : η ≤ (ε' / 4) ^ (1 / p.toReal) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : η ^ p.toReal ≤ ε' / 4 := by
      calc
        η ^ p.toReal ≤ ((ε' / 4) ^ (1 / p.toReal)) ^ p.toReal :=
          Real.rpow_le_rpow hη_pos.le h1 hp_pos.le
        _ = ε' / 4 := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have : ε' ≤ ε := min_le_left _ _
    linarith
  let hΔ_fin : μ Δ ≠ ∞ := (IsCompact.measure_lt_top hΔ).ne
  let χ : Lp ℂ p μ := MeasureTheory.indicatorConstLp p hΔ.measurableSet hΔ_fin (1 : ℂ)
  have hχ_mem : χ ∈ Dynamics.extendedLimitSet T 0 := by
    rw [Dynamics.isJVector_iff.mp h0]; trivial
  obtain ⟨m, hmN, _, ⟨g, hgU, rfl⟩, hgV⟩ := (Dynamics.mem_extendedLimitSet_iff_nhds T 0 χ).mp hχ_mem
    (Metric.ball (0 : Lp ℂ p μ) (η ^ 2)) (Metric.ball_mem_nhds _ (sq_pos_of_pos hη_pos))
    (Metric.ball χ (η ^ 2)) (Metric.ball_mem_nhds _ (sq_pos_of_pos hη_pos)) N
  have hg_norm : ‖g‖ < η ^ 2 := by simpa [Metric.mem_ball, dist_zero_right] using hgU
  have hTg_norm : ‖(T ^ m) g - χ‖ < η ^ 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hgV
  let B : Set G := {x | η ≤ ‖g x‖}
  let C : Set G :=
    {x ∈ Δ | η ≤ ‖((invBackwardWeightProd a ω m x)⁻¹ : ℂ) * g (x * a ^ (-(m : ℤ))) - 1‖}
  let E : Set G := Δ \ (C ∪ ((· * a ^ m) '' B))
  have hB_meas : MeasurableSet B :=
    Measurable.norm (Lp.stronglyMeasurable g).measurable measurableSet_Ici
  have hC_meas : MeasurableSet C :=
    measurableSet_backward_dev_ge a hω_meas m g hΔ.measurableSet 1 η
  have hE_meas : MeasurableSet E :=
    hΔ.measurableSet.diff (hC_meas.union (measurableSet_right_translate_pow a m hB_meas))
  have hB_lt : μ B < ENNReal.ofReal (η ^ p.toReal) :=
    measure_ge_lt_of_norm_Lp_lt hp_top g hη_pos hg_norm
  have hC_lt : μ C < ENNReal.ofReal (η ^ p.toReal) := by
    have h1 : ‖(T ^ m) g - χ‖ < η * η := by linarith [sq η]
    simpa only [Complex.ofReal_one] using
      measure_backward_dev_lt μ hp_top a ω hω_meas hω_pos hω_bdd hΔ.measurableSet hΔ_fin
        (1 : ℂ) m g hη_pos hη_pos h1
  have hsdiff_lt : μ (Δ \ E) < ENNReal.ofReal ε := by
    have hsub : Δ \ E ⊆ C ∪ ((· * a ^ m) '' B) :=
      fun x hx ↦ by_contra fun hnot ↦ hx.2 ⟨hx.1, hnot⟩
    calc
      μ (Δ \ E) ≤ μ C + μ ((· * a ^ m) '' B) :=
        (measure_mono hsub).trans (measure_union_le _ _)
      _ = μ C + μ B := by rw [measure_right_translate_pow μ a m hB_meas]
      _ < ENNReal.ofReal (η ^ p.toReal) + ENNReal.ofReal (η ^ p.toReal) :=
        ENNReal.add_lt_add hC_lt hB_lt
      _ = ENNReal.ofReal (2 * η ^ p.toReal) := by
        rw [← ENNReal.ofReal_add (Real.rpow_nonneg hη_pos.le _) (Real.rpow_nonneg hη_pos.le _),
          two_mul]
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr hη_pow
  refine ⟨m, E, hmN, sdiff_subset, hE_meas, hsdiff_lt,
    essSup_ofReal_restrict_le μ hE_meas fun x hxE ↦ ?_⟩
  have hxB : x * a ^ (-(m : ℤ)) ∉ B := fun hy ↦ hxE.2 (Or.inr
    (by rw [right_translate_eq_preimage_zpow]; exact hy))
  have hC_lt' :
      ‖((invBackwardWeightProd a ω m x)⁻¹ : ℂ) * g (x * a ^ (-(m : ℤ))) - (1 : ℝ)‖ < η := by
    simpa only [Complex.ofReal_one] using
      lt_of_not_ge fun hge ↦ hxE.2 (Or.inl ⟨hxE.1, hge⟩)
  exact invBackwardWeightProd_le_of_dev_lt a hω_pos m x (g (x * a ^ (-(m : ℤ)))) zero_le_one
    (by linarith) hC_lt' (le_refl _) (lt_of_not_ge hxB) hη_div

private lemma exists_pos_measure_norm_gt {G : Type*} [MeasurableSpace G] {μ : Measure G}
    {p : ℝ≥0∞} (f : Lp ℂ p μ) (hf_ne : f ≠ 0) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ 0 < μ {x | η₀ < ‖f x‖} := by
  by_contra hno
  push Not at hno
  have hnull : ∀ k : ℕ, μ {x | (1 / (k + 1 : ℝ)) < ‖f x‖} = 0 := fun k ↦
    le_antisymm (hno (1 / (k + 1 : ℝ)) (by positivity)) zero_le
  have hsub : {x | f x ≠ 0} ⊆ ⋃ k : ℕ, {x | (1 / (k + 1 : ℝ)) < ‖f x‖} := by
    intro x hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hx)
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  apply hf_ne
  rw [Lp.ext_iff]
  filter_upwards [ae_iff.mpr (measure_mono_null hsub (measure_iUnion_null hnull)),
    Lp.coeFn_zero (E := ℂ) (p := p) (μ := μ)] with x hx h0
  rw [h0, Pi.zero_apply]
  exact hx

private lemma step_of_isJVector_ne_zero {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) (a : G) (ha : PassesThroughCompacts a)
    (ω : G → ℝ) (hω_meas : Measurable ω) (hω_pos : ∀ x, 0 < ω x)
    (hω_bdd : MemLp ω ∞ μ) {f : Lp ℂ p μ}
    (hf : Dynamics.IsJVector (weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd) f)
    {η₀ : ℝ} (hη₀_pos : 0 < η₀)
    {Δ : Set G} (hΔ : IsCompact Δ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (E : Set G), N < m ∧ E ⊆ Δ ∧ MeasurableSet E ∧
      μ (Δ \ E) < ENNReal.ofReal ε ∧
      essSup (fun x ↦ ENNReal.ofReal (invBackwardWeightProd a ω m x)) (μ.restrict E) ≤
        ENNReal.ofReal ε := by
  let T := weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_top
  let ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  let η : ℝ := min (min η₀ (1 / 2)) (min (ε' / 4) ((ε' / 6) ^ (1 / p.toReal)))
  have hη_pos : 0 < η := lt_min (lt_min hη₀_pos (by norm_num))
    (lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _))
  have hη_half : η ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hη_div : 2 * η / (1 - η) ≤ ε := by
    have h1 : 1 / 2 ≤ 1 - η := by linarith
    have h2 : η ≤ ε' / 4 := (min_le_right _ _).trans (min_le_left _ _)
    calc
      2 * η / (1 - η) ≤ (2 * (ε' / 4)) / (1 / 2) :=
        div_le_div₀ (by positivity) (by linarith) (by norm_num) h1
      _ = ε' := by ring
      _ ≤ ε := min_le_left _ _
  have hη_pow : 3 * η ^ p.toReal < ε := by
    have h1 : η ≤ (ε' / 6) ^ (1 / p.toReal) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : η ^ p.toReal ≤ ε' / 6 := by
      calc
        η ^ p.toReal ≤ ((ε' / 6) ^ (1 / p.toReal)) ^ p.toReal :=
          Real.rpow_le_rpow hη_pos.le h1 hp_pos.le
        _ = ε' / 6 := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have : ε' ≤ ε := min_le_left _ _
    linarith
  let A : Set G := {x | η < ‖f x‖}
  have hA_meas : MeasurableSet A :=
    Measurable.norm (Lp.stronglyMeasurable f).measurable measurableSet_Ioi
  have hA_fin : μ A ≠ ∞ := by
    have hcheb : ENNReal.ofReal η ^ p.toReal * μ {x | η ≤ ‖f x‖} ≤
        eLpNorm (f : G → ℂ) p μ ^ p.toReal := by
      have hset : {x | η ≤ ‖f x‖} = {x | ENNReal.ofReal η ≤ ‖f x‖ₑ} := by
        ext x
        simp only [Set.mem_ofPred_eq, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
      rw [hset]
      exact mul_meas_ge_le_pow_eLpNorm' (μ := μ) hp_ne_zero hp_top (ENNReal.ofReal η)
    have htop : eLpNorm (f : G → ℂ) p μ ^ p.toReal < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg hp_pos.le (Lp.eLpNorm_ne_top f)
    have hc_pos : 0 < ENNReal.ofReal η ^ p.toReal :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hη_pos) ENNReal.ofReal_ne_top
    have hfin : μ {x | η ≤ ‖f x‖} < ∞ := by
      rcases ENNReal.mul_lt_top_iff.mp (hcheb.trans_lt htop) with ⟨_, h2⟩ | h1 | h2
      · exact h2
      · exact absurd h1 hc_pos.ne'
      · exact h2 ▸ ENNReal.zero_lt_top
    exact ne_top_of_le_ne_top hfin.ne (measure_mono fun _ (hx : η < ‖f _‖) ↦ le_of_lt hx)
  obtain ⟨B, _, hB_comp, hB_closed, hAB_lt⟩ := hA_meas.exists_isCompact_isClosed_sdiff_lt hA_fin
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hη_pos _)).ne'
  obtain ⟨N₀, hN₀⟩ := ha.exists_disjoint (hΔ.union hB_comp)
  let δ : ℝ := η / 2
  have hδ_pos : 0 < δ := half_pos hη_pos
  have hδ_lt_η : δ < η := half_lt_self hη_pos
  have hδ_pow : ENNReal.ofReal (δ ^ p.toReal) ≤ ENNReal.ofReal (η ^ p.toReal) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hδ_pos.le hδ_lt_η.le hp_pos.le)
  let hΔ_fin : μ Δ ≠ ∞ := (IsCompact.measure_lt_top hΔ).ne
  let χ : Lp ℂ p μ := MeasureTheory.indicatorConstLp p hΔ.measurableSet hΔ_fin (1 : ℂ)
  have hχ_mem : χ ∈ Dynamics.extendedLimitSet T f := by
    rw [Dynamics.isJVector_iff.mp hf]; trivial
  obtain ⟨m, hm_gt, _, ⟨g, hgU, rfl⟩, hgV⟩ :=
    (Dynamics.mem_extendedLimitSet_iff_nhds T f χ).mp hχ_mem
      (Metric.ball f (δ ^ 2)) (Metric.ball_mem_nhds _ (sq_pos_of_pos hδ_pos))
      (Metric.ball χ (δ ^ 2)) (Metric.ball_mem_nhds _ (sq_pos_of_pos hδ_pos)) (max N N₀)
  have hmN : N < m := lt_of_le_of_lt (le_max_left _ _) hm_gt
  have hdisj : Disjoint (Δ ∪ B) ((· * a ^ m) '' (Δ ∪ B)) :=
    (hN₀ m (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hm_gt))).1
  have hfg_norm : ‖f - g‖ < δ ^ 2 := by
    rw [norm_sub_rev]
    simpa [Metric.mem_ball, dist_eq_norm] using hgU
  have hTg_norm : ‖(T ^ m) g - χ‖ < δ ^ 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hgV
  let C : Set G := {x ∈ univ \ B | δ ≤ ‖f x - g x‖}
  let D : Set G :=
    {x ∈ Δ | δ ≤ ‖((invBackwardWeightProd a ω m x)⁻¹ : ℂ) * g (x * a ^ (-(m : ℤ))) - 1‖}
  let E : Set G := Δ \ (D ∪ ((· * a ^ m) '' C) ∪ ((· * a ^ m) '' (A \ B)))
  have hC_meas : MeasurableSet C :=
    (MeasurableSet.univ.diff hB_closed.measurableSet).inter
      (Measurable.norm ((Lp.stronglyMeasurable f).measurable.sub
        (Lp.stronglyMeasurable g).measurable) measurableSet_Ici)
  have hD_meas : MeasurableSet D :=
    measurableSet_backward_dev_ge a hω_meas m g hΔ.measurableSet 1 δ
  have hAB_meas : MeasurableSet (A \ B) := hA_meas.diff hB_closed.measurableSet
  have hE_meas : MeasurableSet E :=
    hΔ.measurableSet.diff
      ((hD_meas.union (measurableSet_right_translate_pow a m hC_meas)).union
        (measurableSet_right_translate_pow a m hAB_meas))
  have hC_lt : μ C < ENNReal.ofReal (η ^ p.toReal) := by
    have hsub : C ≤ᵐ[μ] {x | δ ≤ ‖(f - g) x‖} := by
      filter_upwards [Lp.coeFn_sub f g] with x hxsub hxC
      rw [hxsub, Pi.sub_apply]
      exact hxC.2
    exact ((measure_mono_ae hsub).trans_lt
      (measure_ge_lt_of_norm_Lp_lt hp_top (f - g) hδ_pos hfg_norm)).trans_le hδ_pow
  have hD_lt : μ D < ENNReal.ofReal (η ^ p.toReal) := by
    have h1 : ‖(T ^ m) g - χ‖ < δ * δ := by linarith [sq δ]
    exact (measure_backward_dev_lt μ hp_top a ω hω_meas hω_pos hω_bdd
      hΔ.measurableSet hΔ_fin (1 : ℂ) m g hδ_pos hδ_pos h1).trans_le hδ_pow
  have hsdiff_lt : μ (Δ \ E) < ENNReal.ofReal ε := by
    have hsub : Δ \ E ⊆ D ∪ ((· * a ^ m) '' C) ∪ ((· * a ^ m) '' (A \ B)) :=
      fun x hx ↦ by_contra fun hnot ↦ hx.2 ⟨hx.1, hnot⟩
    calc
      μ (Δ \ E) ≤ μ (D ∪ ((· * a ^ m) '' C)) + μ ((· * a ^ m) '' (A \ B)) :=
        (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ μ D + μ ((· * a ^ m) '' C) + μ ((· * a ^ m) '' (A \ B)) :=
        add_le_add_left (measure_union_le _ _) _
      _ = μ D + μ C + μ (A \ B) := by
        rw [measure_right_translate_pow μ a m hC_meas, measure_right_translate_pow μ a m hAB_meas]
      _ < ENNReal.ofReal (η ^ p.toReal) + ENNReal.ofReal (η ^ p.toReal) +
            ENNReal.ofReal (η ^ p.toReal) :=
        ENNReal.add_lt_add (ENNReal.add_lt_add hD_lt hC_lt) hAB_lt
      _ = ENNReal.ofReal (3 * η ^ p.toReal) := by
        rw [← ENNReal.ofReal_add (Real.rpow_nonneg hη_pos.le _) (Real.rpow_nonneg hη_pos.le _),
          ← ENNReal.ofReal_add (by positivity) (Real.rpow_nonneg hη_pos.le _)]
        ring_nf
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).mpr hη_pow
  refine ⟨m, E, hmN, sdiff_subset, hE_meas, hsdiff_lt,
    essSup_ofReal_restrict_le μ hE_meas fun x hxE ↦ ?_⟩
  let y : G := x * a ^ (-(m : ℤ))
  have hy_not_ΔB : y ∉ Δ ∪ B := by
    intro hy
    have hx_mem : x ∈ (· * a ^ m) '' (Δ ∪ B) := by
      rw [right_translate_eq_preimage_zpow]
      exact hy
    exact Set.disjoint_left.mp hdisj (Or.inl hxE.1) hx_mem
  have hyB : y ∉ B := fun h ↦ hy_not_ΔB (Or.inr h)
  have hyC : y ∉ C := fun hy ↦
    hxE.2 (Or.inl (Or.inr (by rw [right_translate_eq_preimage_zpow]; exact hy)))
  have hyAB : y ∉ A \ B := fun hy ↦
    hxE.2 (Or.inr (by rw [right_translate_eq_preimage_zpow]; exact hy))
  have hfy_le : ‖f y‖ ≤ η := by
    by_contra hgt
    push Not at hgt
    exact hyAB ⟨hgt, hyB⟩
  have hfgy_lt : ‖f y - g y‖ < δ := lt_of_not_ge fun hge ↦ hyC ⟨⟨trivial, hyB⟩, hge⟩
  have hgy_lt : ‖g y‖ < 2 * η := by
    have htri : ‖g y‖ ≤ ‖f y‖ + ‖f y - g y‖ := by
      calc
        ‖g y‖ = ‖f y - (f y - g y)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖f y‖ + ‖f y - g y‖ := norm_sub_le _ _
    linarith
  have hD_lt' : ‖((invBackwardWeightProd a ω m x)⁻¹ : ℂ) * g y - (1 : ℝ)‖ < δ := by
    simpa only [Complex.ofReal_one] using
      lt_of_not_ge fun hge ↦ hxE.2 (Or.inl (Or.inl ⟨hxE.1, hge⟩))
  exact invBackwardWeightProd_le_of_dev_lt a hω_pos m x (g y) zero_le_one (by linarith)
    hD_lt' (by linarith) hgy_lt hη_div

end StepLemmas

/-! ### Theorem 2.1: Necessary condition for $J$-class weighted translations -/

section Theorem21

/-- **Theorem 2.1** (`jvectoronLCG-77-arxiv.tex`, Section 2):
If $a \in G$ passes through compact subsets and $T_{a,\omega}$ is a $J$-class operator on
$L^p(G, \mu)$ ($1 \le p < \infty$), then for every compact subset $\Delta \subseteq G$ with
$0 < \mu(\Delta)$, there exist a sequence of measurable subsets $(E_k)_{k \in \mathbb{N}}$ of
$\Delta$ and a strictly increasing sequence $(n_k)_{k \in \mathbb{N}}$ such that
$\mu(E_k) \to \mu(\Delta)$ and $\mathrm{ess\,sup}_{x \in E_k} \tilde{\omega}_{n_k}(x) \to 0$.
-/
theorem isJClass_weightedTranslation_necessity {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) (a : G) (ha : PassesThroughCompacts a)
    (ω : G → ℝ) (hω_meas : Measurable ω) (hω_pos : ∀ x, 0 < ω x)
    (hω_bdd : MemLp ω ∞ μ)
    (hT : Dynamics.IsJClass (weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd))
    {Δ : Set G} (hΔ : IsCompact Δ) (_hΔ_pos : 0 < μ Δ) :
    ∃ (E : ℕ → Set G) (n : ℕ → ℕ),
      StrictMono n ∧ (∀ k, E k ⊆ Δ) ∧ (∀ k, MeasurableSet (E k)) ∧
      Filter.Tendsto (fun k ↦ μ (E k)) Filter.atTop (nhds (μ Δ)) ∧
      Filter.Tendsto
        (fun k ↦ essSup (fun x ↦ ENNReal.ofReal (invBackwardWeightProd a ω (n k) x))
          (μ.restrict (E k)))
        Filter.atTop (nhds 0) := by
  obtain ⟨f, hf_ne, hf⟩ := Dynamics.isJClass_iff.mp hT
  have hΔ_fin : μ Δ ≠ ∞ := (IsCompact.measure_lt_top hΔ).ne
  obtain ⟨η₀, hη₀_pos, _⟩ := exists_pos_measure_norm_gt f hf_ne
  exact exists_seq_of_step μ a ω hΔ_fin
    (step_of_isJVector_ne_zero μ hp_top a ha ω hω_meas hω_pos hω_bdd hf hη₀_pos hΔ)

/-- **Theorem 2.1 (general $J$-vector version)** (`jvectoronLCG-77-arxiv.tex`, Sections 1–2):
If $a \in G$ passes through compact subsets and $f \in L^p(G, \mu)$ ($1 \le p < \infty$) is any
$J$-vector for $T_{a,\omega}$ (whether $f = 0$ or $f \ne 0$), then for every compact subset
$\Delta \subseteq G$ with $0 < \mu(\Delta)$, there exist a sequence of measurable subsets
$(E_k)_{k \in \mathbb{N}}$ of $\Delta$ and a strictly increasing sequence $(n_k)_{k \in \mathbb{N}}$
such that $\mu(E_k) \to \mu(\Delta)$ and
$\mathrm{ess\,sup}_{x \in E_k} \tilde{\omega}_{n_k}(x) \to 0$. -/
theorem isJVector_weightedTranslation_necessity {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) (a : G) (ha : PassesThroughCompacts a)
    (ω : G → ℝ) (hω_meas : Measurable ω) (hω_pos : ∀ x, 0 < ω x)
    (hω_bdd : MemLp ω ∞ μ) {f : Lp ℂ p μ}
    (hf : Dynamics.IsJVector (weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd) f)
    {Δ : Set G} (hΔ : IsCompact Δ) (_hΔ_pos : 0 < μ Δ) :
    ∃ (E : ℕ → Set G) (n : ℕ → ℕ),
      StrictMono n ∧ (∀ k, E k ⊆ Δ) ∧ (∀ k, MeasurableSet (E k)) ∧
      Filter.Tendsto (fun k ↦ μ (E k)) Filter.atTop (nhds (μ Δ)) ∧
      Filter.Tendsto
        (fun k ↦ essSup (fun x ↦ ENNReal.ofReal (invBackwardWeightProd a ω (n k) x))
          (μ.restrict (E k)))
        Filter.atTop (nhds 0) := by
  have hΔ_fin : μ Δ ≠ ∞ := (IsCompact.measure_lt_top hΔ).ne
  by_cases hf0 : f = 0
  · subst hf0
    exact exists_seq_of_step μ a ω hΔ_fin
      (step_of_isJVector_zero μ hp_top a ω hω_meas hω_pos hω_bdd hf hΔ)
  · obtain ⟨η₀, hη₀_pos, _⟩ := exists_pos_measure_norm_gt f hf0
    exact exists_seq_of_step μ a ω hΔ_fin
      (step_of_isJVector_ne_zero μ hp_top a ha ω hω_meas hω_pos hω_bdd hf hη₀_pos hΔ)

/-- **Theorem 2.1 (existential $J$-vector version)** (`jvectoronLCG-77-arxiv.tex`, Sections 1–2):
Under the literal Section 1 definition admitting any $J$-vector $f \in L^p(G, \mu)$ (including
$f = 0$), $\exists f, J_{T_{a,\omega}}(f) = L^p(G)$ implies the same exhaustion condition. -/
theorem exists_isJVector_weightedTranslation_necessity {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞) (a : G) (ha : PassesThroughCompacts a)
    (ω : G → ℝ) (hω_meas : Measurable ω) (hω_pos : ∀ x, 0 < ω x)
    (hω_bdd : MemLp ω ∞ μ)
    (hT : ∃ f : Lp ℂ p μ,
      Dynamics.IsJVector (weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd) f)
    {Δ : Set G} (hΔ : IsCompact Δ) (hΔ_pos : 0 < μ Δ) :
    ∃ (E : ℕ → Set G) (n : ℕ → ℕ),
      StrictMono n ∧ (∀ k, E k ⊆ Δ) ∧ (∀ k, MeasurableSet (E k)) ∧
      Filter.Tendsto (fun k ↦ μ (E k)) Filter.atTop (nhds (μ Δ)) ∧
      Filter.Tendsto
        (fun k ↦ essSup (fun x ↦ ENNReal.ofReal (invBackwardWeightProd a ω (n k) x))
          (μ.restrict (E k)))
        Filter.atTop (nhds 0) := by
  obtain ⟨_, hf⟩ := hT
  exact isJVector_weightedTranslation_necessity μ hp_top a ha ω hω_meas hω_pos hω_bdd hf hΔ
    hΔ_pos

end Theorem21

/-! ### Remark 2.2: Forward weight product essential supremum along $J$-vector level sets -/

section Remark21

/-- **Remark 2.2** (`jvectoronLCG-77-arxiv.tex`, Section 2):
If $f \in L^p(G, \mu)$ is a nonzero $J$-vector for $T_{a,\omega}$, then for every level set
$A_m = \{x \in G : (m+1)^{-1} \le \|f(x)\|\}$ of positive measure and any $\varepsilon, \delta > 0$,
there exist $n \in \mathbb{N}$ and a measurable subset $E \subseteq A_m$ with
$\mu(A_m \setminus E) < \delta$ and
$\mathrm{ess\,sup}_{x \in E} \omega_n(x) \le \varepsilon$. -/
theorem forwardWeightProd_essSup_tendsto_zero_of_isJVector {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulRightInvariant] {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (a : G) (ω : G → ℝ) (hω_meas : Measurable ω) (hω_pos : ∀ x, 0 < ω x)
    (hω_bdd : MemLp ω ∞ μ) {f : Lp ℂ p μ}
    (hf : Dynamics.IsJVector (weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd) f)
    (_hf_ne : f ≠ 0) (m : ℕ)
    (_hm : 0 < μ {x | (1 / (m + 1 : ℝ)) ≤ ‖f x‖}) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ (n : ℕ) (E : Set G),
      E ⊆ {x | (1 / (m + 1 : ℝ)) ≤ ‖f x‖} ∧ MeasurableSet E ∧
      μ ({x | (1 / (m + 1 : ℝ)) ≤ ‖f x‖} \ E) < ENNReal.ofReal δ ∧
      essSup (fun x ↦ ENNReal.ofReal (forwardWeightProd a ω n x)) (μ.restrict E) ≤
        ENNReal.ofReal ε := by
  let T := weightedTranslation μ (p := p) a ω hω_meas hω_pos hω_bdd
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_top
  let c : ℝ := 1 / (m + 1 : ℝ)
  have hc_pos : 0 < c := by positivity
  let η : ℝ := min (min (c / 2) (ε * c / 2)) ((δ / 4) ^ (1 / p.toReal))
  have hη_pos : 0 < η := lt_min (lt_min (half_pos hc_pos) (by positivity))
    (Real.rpow_pos_of_pos (by positivity) _)
  have hη_div : η / (c - η) ≤ ε := by
    have h1 : c / 2 ≤ c - η := by
      have : η ≤ c / 2 := (min_le_left _ _).trans (min_le_left _ _); linarith
    have h2 : η ≤ ε * c / 2 := (min_le_left _ _).trans (min_le_right _ _)
    calc
      η / (c - η) ≤ (ε * c / 2) / (c / 2) :=
        div_le_div₀ (by positivity) h2 (half_pos hc_pos) h1
      _ = ε := by field_simp [hc_pos.ne']
  have hη_pow : 2 * η ^ p.toReal < δ := by
    have h1 : η ≤ (δ / 4) ^ (1 / p.toReal) := min_le_right _ _
    have h2 : η ^ p.toReal ≤ δ / 4 := by
      calc
        η ^ p.toReal ≤ ((δ / 4) ^ (1 / p.toReal)) ^ p.toReal :=
          Real.rpow_le_rpow hη_pos.le h1 hp_pos.le
        _ = δ / 4 := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    linarith
  have h0_mem : (0 : Lp ℂ p μ) ∈ Dynamics.extendedLimitSet T f := by
    rw [Dynamics.isJVector_iff.mp hf]; trivial
  obtain ⟨n, _, _, ⟨g, hgU, rfl⟩, hgV⟩ := (Dynamics.mem_extendedLimitSet_iff_nhds T f 0).mp h0_mem
    (Metric.ball f (η ^ 2)) (Metric.ball_mem_nhds _ (sq_pos_of_pos hη_pos))
    (Metric.ball (0 : Lp ℂ p μ) (η ^ 2)) (Metric.ball_mem_nhds _ (sq_pos_of_pos hη_pos)) 0
  have hfg_norm : ‖f - g‖ < η ^ 2 := by
    rw [norm_sub_rev]
    simpa [Metric.mem_ball, dist_eq_norm] using hgU
  have hTg_norm : ‖(T ^ n) g‖ < η ^ 2 := by simpa [Metric.mem_ball, dist_zero_right] using hgV
  let A : Set G := {x | c ≤ ‖f x‖}
  let B : Set G := {x ∈ A | η ≤ ‖f x - g x‖}
  let C : Set G := {x ∈ A | η ≤ ‖(forwardWeightProd a ω n x : ℂ) * g x‖}
  let E : Set G := A \ (B ∪ C)
  have hA_meas : MeasurableSet A :=
    Measurable.norm (Lp.stronglyMeasurable f).measurable measurableSet_Ici
  have hB_meas : MeasurableSet B :=
    hA_meas.inter (Measurable.norm ((Lp.stronglyMeasurable f).measurable.sub
      (Lp.stronglyMeasurable g).measurable) measurableSet_Ici)
  have hfw_meas : Measurable (fun x : G ↦ (forwardWeightProd a ω n x : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_forwardWeightProd a hω_meas n)
  have hC_meas : MeasurableSet C :=
    hA_meas.inter
      (Measurable.norm (hfw_meas.mul (Lp.stronglyMeasurable g).measurable) measurableSet_Ici)
  have hE_meas : MeasurableSet E := hA_meas.diff (hB_meas.union hC_meas)
  have hB_lt : μ B < ENNReal.ofReal (η ^ p.toReal) := by
    have hsub : B ≤ᵐ[μ] {x | η ≤ ‖(f - g) x‖} := by
      filter_upwards [Lp.coeFn_sub f g] with x hxsub hxB
      rw [hxsub, Pi.sub_apply]
      exact hxB.2
    exact (measure_mono_ae hsub).trans_lt
      (measure_ge_lt_of_norm_Lp_lt hp_top (f - g) hη_pos hfg_norm)
  have hfw_memLp : MemLp (fun x : G ↦ (forwardWeightProd a ω n x : ℂ) * g x) p μ := by
    change eLpNorm _ p μ < ∞
    rw [← eLpNorm_weightedTranslation_pow μ a ω hω_meas hω_pos hω_bdd n g]
    exact Lp.eLpNorm_lt_top _
  let h_lp : Lp ℂ p μ := hfw_memLp.toLp _
  have hh_norm : ‖h_lp‖ < η ^ 2 := by
    rw [Lp.norm_toLp, ← eLpNorm_weightedTranslation_pow μ (p := p) a ω hω_meas hω_pos hω_bdd n g,
      ← Lp.norm_def]
    exact hTg_norm
  have hC_lt : μ C < ENNReal.ofReal (η ^ p.toReal) := by
    have hsub : C ≤ᵐ[μ] {x | η ≤ ‖h_lp x‖} := by
      filter_upwards [MemLp.coeFn_toLp hfw_memLp] with x hxh hxC
      rw [hxh]
      exact hxC.2
    exact (measure_mono_ae hsub).trans_lt
      (measure_ge_lt_of_norm_Lp_lt hp_top h_lp hη_pos hh_norm)
  have hsdiff_lt : μ (A \ E) < ENNReal.ofReal δ := by
    have hsub : A \ E ⊆ B ∪ C := fun x hx ↦ by_contra fun hnot ↦ hx.2 ⟨hx.1, hnot⟩
    calc
      μ (A \ E) ≤ μ B + μ C := (measure_mono hsub).trans (measure_union_le _ _)
      _ < ENNReal.ofReal (η ^ p.toReal) + ENNReal.ofReal (η ^ p.toReal) :=
        ENNReal.add_lt_add hB_lt hC_lt
      _ = ENNReal.ofReal (2 * η ^ p.toReal) := by
        rw [← ENNReal.ofReal_add (Real.rpow_nonneg hη_pos.le _) (Real.rpow_nonneg hη_pos.le _),
          two_mul]
      _ < ENNReal.ofReal δ := (ENNReal.ofReal_lt_ofReal_iff hδ).mpr hη_pow
  refine ⟨n, E, sdiff_subset, hE_meas, hsdiff_lt,
    essSup_ofReal_restrict_le μ hE_meas fun x hxE ↦ ?_⟩
  have hxB : ‖f x - g x‖ < η := lt_of_not_ge fun hge ↦ hxE.2 (Or.inl ⟨hxE.1, hge⟩)
  have hxC : ‖(forwardWeightProd a ω n x : ℂ) * g x‖ < η :=
    lt_of_not_ge fun hge ↦ hxE.2 (Or.inr ⟨hxE.1, hge⟩)
  have hgy_ge : c - η ≤ ‖g x‖ := by
    have h1 : ‖f x‖ - ‖f x - g x‖ ≤ ‖g x‖ := by
      calc
        ‖f x‖ - ‖f x - g x‖ ≤ ‖f x - (f x - g x)‖ := norm_sub_norm_le _ _
        _ = ‖g x‖ := by rw [sub_sub_cancel]
    have : c ≤ ‖f x‖ := hxE.1
    linarith
  have hfw_pos : 0 < forwardWeightProd a ω n x := forwardWeightProd_pos a hω_pos n x
  have hcη : 0 < c - η := by
    have : η ≤ c / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have hprod_lt : forwardWeightProd a ω n x * (c - η) < η := by
    calc
      forwardWeightProd a ω n x * (c - η) ≤ forwardWeightProd a ω n x * ‖g x‖ :=
        mul_le_mul_of_nonneg_left hgy_ge hfw_pos.le
      _ = ‖(forwardWeightProd a ω n x : ℂ) * g x‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hfw_pos.le]
      _ < η := hxC
  exact ((lt_div_iff₀ hcη).mpr hprod_lt).le.trans hη_div

end Remark21

end Papers.arxiv_2506_04730

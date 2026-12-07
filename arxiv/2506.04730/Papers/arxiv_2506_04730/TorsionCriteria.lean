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
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.MeasureTheory.Function.EssSup
public import Papers.arxiv_2506_04730.WeightedTranslation

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Torsion Criteria for $J$-Class Weighted Translations on Locally Compact Groups

This module formalizes the characterization of when $0$ is a $J$-vector (and when $0$ belongs to
the interior of $J_{T_{a,\omega}}(0)$) for a weighted translation operator $T_{a,\omega}$ on
$L^p(G, \mu)$ induced by a torsion element $a \in G$, corresponding to Theorem 2.4 and
Corollary 2.5 of Imanzadeh Fard, Azimi, and Akbarbaglu, *"$J$-class weighted translations on
locally compact groups"*, `arXiv:2506.04730v2`, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2506.04730».extendedLimitSet_zero_eq_univ_iff_of_isOfFinOrder`: Theorem 2.4,
  characterizing $J_{T_{a,\omega}}(0) = L^p(G, \mu)$ for a finite-order element $a \in G$ via
  small-complement Borel subsets $E \subseteq F$ on which $\mathrm{ess\,sup}_{x \in E}
  \omega_n(x)^{-1} \le \varepsilon$.
- `Papers.«arxiv-2506.04730».zero_mem_interior_extendedLimitSet_zero_iff_of_isOfFinOrder`:
  Corollary 2.5, showing that $0 \in J_{T_{a,\omega}}(0)^\circ$ if and only if
  $J_{T_{a,\omega}}(0) = L^p(G, \mu)$ when $a \in G$ has finite order.

## Source correspondence

- `extendedLimitSet_zero_eq_univ_iff_of_isOfFinOrder`: Section 2, Theorem 2.4
  (`jvectoronLCG-77-arxiv.tex`).
- `zero_mem_interior_extendedLimitSet_zero_iff_of_isOfFinOrder`: Section 2, Corollary 2.5
  (`jvectoronLCG-77-arxiv.tex`).
-/

public section

open Filter MeasureTheory Set PaperLib
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2506_04730

section Helpers

private lemma forwardWeightProd_orderOf_mul {G : Type*} [Group G] (a : G) (ω : G → ℝ)
    (k : ℕ) (x : G) :
    forwardWeightProd a ω (orderOf a * k) x = forwardWeightProd a ω (orderOf a) x ^ k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Nat.mul_succ, forwardWeightProd_add, ih, pow_succ]
    have ha_pow : a ^ (orderOf a * k) = 1 := by
      rw [pow_mul, pow_orderOf_eq_one, one_pow]
    rw [ha_pow, mul_one]

private lemma forwardWeightProd_div_add_mod {G : Type*} [Group G] (a : G) (ω : G → ℝ)
    (n : ℕ) (x : G) :
    forwardWeightProd a ω n x =
      forwardWeightProd a ω (orderOf a) x ^ (n / orderOf a) *
        forwardWeightProd a ω (n % orderOf a) x := by
  have hdecomp : n = orderOf a * (n / orderOf a) + n % orderOf a :=
    (Nat.div_add_mod n (orderOf a)).symm
  conv_lhs => rw [hdecomp]
  rw [forwardWeightProd_add, forwardWeightProd_orderOf_mul]
  have ha_pow : a ^ (orderOf a * (n / orderOf a)) = 1 := by
    rw [pow_mul, pow_orderOf_eq_one, one_pow]
  rw [ha_pow, mul_one]

private lemma forwardWeightProd_continuous {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (a : G) {ω : G → ℝ} (hω_cont : Continuous ω) (m : ℕ) :
    Continuous (forwardWeightProd a ω m) := by
  induction m with
  | zero =>
    rw [forwardWeightProd_def]
    simp [continuous_const]
  | succ m ih =>
    have heq : forwardWeightProd a ω (m + 1) =
        fun x ↦ forwardWeightProd a ω m x * ω (x * a ^ (m + 1)) :=
      funext (forwardWeightProd_succ a ω m)
    rw [heq]
    exact ih.mul (hω_cont.comp (continuous_mul_const _))

private lemma forwardWeightProd_measurable {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (a : G) {ω : G → ℝ}
    (hω_cont : Continuous ω) (m : ℕ) :
    Measurable (forwardWeightProd a ω m) :=
  (forwardWeightProd_continuous a hω_cont m).measurable

private lemma exists_subset_essSup_inv_le_of_mem_extendedLimitSet
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μ]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (a : G) (ha : IsOfFinOrder a) (ω : G → ℝ) (hω_cont : Continuous ω)
    (hω_pos : ∀ x, 0 < ω x) (hω_bdd : MemLp ω ∞ μ)
    {F : Set G} (hF_comp : IsCompact F)
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hmem : ∀ (S : Set G) (hS_meas : MeasurableSet S) (hS_fin : μ S ≠ ∞),
      indicatorConstLp p hS_meas hS_fin (1 : ℂ) ∈
        Dynamics.extendedLimitSet
          (weightedTranslation μ (p := p) a ω hω_cont.measurable hω_pos hω_bdd) 0) :
    ∃ (n : ℕ) (E : Set G), E ⊆ F ∧ MeasurableSet E ∧
      μ (F \ E) < ENNReal.ofReal δ ∧
      essSup (fun x ↦ ENNReal.ofReal (forwardWeightProd a ω n x)⁻¹) (μ.restrict E) ≤
        ENNReal.ofReal ε := by
  set T := weightedTranslation μ (p := p) a ω hω_cont.measurable hω_pos hω_bdd
  set γ : ℕ := orderOf a
  have hγ_pos : 0 < γ := ha.orderOf_pos
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_top
  have hF_meas : MeasurableSet F := hF_comp.isClosed.measurableSet
  set S : Set G := ⋃ k ∈ Finset.range γ, (· * a ^ k) '' F
  have hS_comp : IsCompact S :=
    Finset.isCompact_biUnion _ fun k _ ↦ hF_comp.image (continuous_mul_const _)
  have hS_meas : MeasurableSet S := hS_comp.isClosed.measurableSet
  have hS_fin : μ S ≠ ∞ := hS_comp.measure_lt_top.ne
  set f_S : Lp ℂ p μ := indicatorConstLp p hS_meas hS_fin (1 : ℂ)
  set δ₀ : ℝ := min (1 / 4) (min (ε / 2) ((δ / 4) ^ (1 / p.toReal)))
  have hδ₀_pos : 0 < δ₀ := by
    refine lt_min (by norm_num) (lt_min (half_pos hε) ?_)
    exact Real.rpow_pos_of_pos (by positivity) _
  have hδ₀_le_quarter : δ₀ ≤ 1 / 4 := min_le_left _ _
  have hδ₀_le_half_ε : δ₀ ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₀_le_rpow : δ₀ ≤ (δ / 4) ^ (1 / p.toReal) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have h_one_sub_pos : 0 < 1 - δ₀ := by linarith
  have h_half_le_one_sub : 1 / 2 ≤ 1 - δ₀ := by linarith
  have hδ₀_div_le : δ₀ / (1 - δ₀) ≤ ε := by
    calc
      δ₀ / (1 - δ₀) ≤ δ₀ / (1 / 2) :=
        div_le_div_of_nonneg_left hδ₀_pos.le (by norm_num) h_half_le_one_sub
      _ = 2 * δ₀ := by ring
      _ ≤ 2 * (ε / 2) := by linarith
      _ = ε := by ring
  have htwo_δ₀_pow_lt : 2 * δ₀ ^ p.toReal < δ := by
    have hpow : δ₀ ^ p.toReal ≤ δ / 4 := by
      calc
        δ₀ ^ p.toReal ≤ ((δ / 4) ^ (1 / p.toReal)) ^ p.toReal :=
          Real.rpow_le_rpow hδ₀_pos.le hδ₀_le_rpow hp_pos.le
        _ = (δ / 4) ^ ((1 / p.toReal) * p.toReal) :=
          (Real.rpow_mul (by positivity) _ _).symm
        _ = δ / 4 := by
          rw [one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    linarith
  have hf_mem : f_S ∈ Dynamics.extendedLimitSet T 0 := hmem S hS_meas hS_fin
  rw [Dynamics.mem_extendedLimitSet_iff_nhds] at hf_mem
  obtain ⟨n, _, _, ⟨g, hg_ball, rfl⟩, hu_ball⟩ :=
    hf_mem (Metric.ball 0 (δ₀ ^ 2)) (Metric.ball_mem_nhds 0 (sq_pos_of_pos hδ₀_pos))
      (Metric.ball f_S (δ₀ ^ 2)) (Metric.ball_mem_nhds f_S (sq_pos_of_pos hδ₀_pos)) 0
  have hg_norm : ‖g‖ < δ₀ ^ 2 := by
    simpa [dist_zero_right] using hg_ball
  have hTg_norm : ‖(T ^ n) g - f_S‖ < δ₀ ^ 2 := by
    simpa [dist_eq_norm] using hu_ball
  set A : Set G := {x ∈ F | δ₀ ≤ ‖g x‖}
  set B : Set G := {x ∈ F | δ₀ ≤ ‖(forwardWeightProd a ω n x : ℂ) * g x - 1‖}
  have hg_meas : Measurable (g : G → ℂ) := (Lp.stronglyMeasurable g).measurable
  have hfw_meas : Measurable (forwardWeightProd a ω n) :=
    forwardWeightProd_measurable a hω_cont n
  have hA_meas : MeasurableSet A :=
    hF_meas.inter (measurableSet_le (measurable_const : Measurable (fun _ : G ↦ δ₀)) hg_meas.norm)
  have hB_meas : MeasurableSet B := by
    refine hF_meas.inter (measurableSet_le (measurable_const : Measurable (fun _ : G ↦ δ₀)) ?_)
    exact (((Complex.continuous_ofReal.measurable.comp hfw_meas).mul hg_meas).sub
      (measurable_const : Measurable (fun _ : G ↦ (1 : ℂ)))).norm
  have hμA : μ A < ENNReal.ofReal (δ₀ ^ p.toReal) :=
    (measure_mono (fun _ (hx : _ ∈ A) ↦ hx.2)).trans_lt
      (measure_ge_lt_of_norm_Lp_lt hp_top g hδ₀_pos hg_norm)
  set h : Lp ℂ p μ := (T ^ n) g - f_S
  have hμh : μ {y | δ₀ ≤ ‖h y‖} < ENNReal.ofReal (δ₀ ^ p.toReal) :=
    measure_ge_lt_of_norm_Lp_lt hp_top h hδ₀_pos hTg_norm
  have hmp : MeasurePreserving (fun x : G ↦ x * a ^ n) μ μ :=
    measurePreserving_mul_right μ (a ^ n)
  have hae_y : ∀ᵐ y ∂μ,
      h y = ((invBackwardWeightProd a ω n y)⁻¹ : ℂ) * g (y * a ^ (-(n : ℤ))) -
        S.indicator (fun _ ↦ (1 : ℂ)) y := by
    filter_upwards [Lp.coeFn_sub ((T ^ n) g) f_S,
      weightedTranslation_pow_ae μ a ω hω_cont.measurable hω_pos hω_bdd n g,
      (indicatorConstLp_coeFn : (f_S : G → ℂ) =ᵐ[μ] S.indicator fun _ ↦ (1 : ℂ))] with
      y hy1 hy2 hy3
    rw [hy1, Pi.sub_apply, hy2, hy3]
  have hae_x : ∀ᵐ x ∂μ,
      h (x * a ^ n) = ((invBackwardWeightProd a ω n (x * a ^ n))⁻¹ : ℂ) *
        g ((x * a ^ n) * a ^ (-(n : ℤ))) - S.indicator (fun _ ↦ (1 : ℂ)) (x * a ^ n) :=
    hmp.quasiMeasurePreserving.ae hae_y
  have hB_ae : B ≤ᵐ[μ] (fun x : G ↦ x * a ^ n) ⁻¹' {y | δ₀ ≤ ‖h y‖} := by
    filter_upwards [hae_x] with x hx hxB
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hxF : x ∈ F := hxB.1
    have hx_bound : δ₀ ≤ ‖(forwardWeightProd a ω n x : ℂ) * g x - 1‖ := hxB.2
    have hx_mul_inv : (x * a ^ n) * a ^ (-(n : ℤ)) = x := by
      rw [mul_assoc, ← zpow_natCast a n, ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
    have hx_wt : (invBackwardWeightProd a ω n (x * a ^ n))⁻¹ = forwardWeightProd a ω n x := by
      rw [invBackwardWeightProd_mul_pow_eq_inv_forwardWeightProd, inv_inv]
    have hx_in_S : x * a ^ n ∈ S := by
      simp only [S, Set.mem_iUnion, Finset.mem_range, exists_prop]
      refine ⟨n % γ, Nat.mod_lt n hγ_pos, x, hxF, ?_⟩
      have hdecomp : n = γ * (n / γ) + n % γ := (Nat.div_add_mod n γ).symm
      conv_rhs => rw [hdecomp, pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
    rw [hx, hx_mul_inv, ← Complex.ofReal_inv, hx_wt, Set.indicator_of_mem hx_in_S]
    exact hx_bound
  have hμB : μ B < ENNReal.ofReal (δ₀ ^ p.toReal) := by
    calc
      μ B ≤ μ ((fun x : G ↦ x * a ^ n) ⁻¹' {y | δ₀ ≤ ‖h y‖}) := measure_mono_ae hB_ae
      _ = μ {y | δ₀ ≤ ‖h y‖} :=
          hmp.measure_preimage_emb (MeasurableEquiv.mulRight _).measurableEmbedding _
      _ < ENNReal.ofReal (δ₀ ^ p.toReal) := hμh
  set E : Set G := F \ (A ∪ B)
  refine ⟨n, E, Set.sdiff_subset, hF_meas.diff (hA_meas.union hB_meas), ?_, ?_⟩
  · have hFE_sub : F \ E ⊆ A ∪ B := by
      intro x hx
      simp only [E, Set.mem_sdiff, Set.mem_union, not_and, not_not] at hx
      exact hx.2 hx.1
    calc
      μ (F \ E) ≤ μ (A ∪ B) := measure_mono hFE_sub
      _ ≤ μ A + μ B := measure_union_le A B
      _ < ENNReal.ofReal (δ₀ ^ p.toReal) + ENNReal.ofReal (δ₀ ^ p.toReal) :=
          ENNReal.add_lt_add hμA hμB
      _ = ENNReal.ofReal (2 * δ₀ ^ p.toReal) := by
          rw [← ENNReal.ofReal_add (Real.rpow_nonneg hδ₀_pos.le _) (Real.rpow_nonneg hδ₀_pos.le _),
            two_mul]
      _ < ENNReal.ofReal δ :=
          (ENNReal.ofReal_lt_ofReal_iff hδ).mpr htwo_δ₀_pow_lt
  · refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_restrict_mem (hF_meas.diff (hA_meas.union hB_meas))] with x hxE
    have hxF : x ∈ F := hxE.1
    have hx_not_AB : x ∉ A ∪ B := hxE.2
    have hgx_lt : ‖g x‖ < δ₀ := by
      by_contra hge
      push Not at hge
      exact hx_not_AB (Or.inl ⟨hxF, hge⟩)
    have hprod_lt : ‖(forwardWeightProd a ω n x : ℂ) * g x - 1‖ < δ₀ := by
      by_contra hge
      push Not at hge
      exact hx_not_AB (Or.inr ⟨hxF, hge⟩)
    have hfw_pos : 0 < forwardWeightProd a ω n x := forwardWeightProd_pos a hω_pos n x
    have hrev : 1 - forwardWeightProd a ω n x * ‖g x‖ ≤
        ‖(forwardWeightProd a ω n x : ℂ) * g x - 1‖ := by
      have h1 : ‖(1 : ℂ)‖ - ‖(forwardWeightProd a ω n x : ℂ) * g x‖ ≤
          ‖(1 : ℂ) - (forwardWeightProd a ω n x : ℂ) * g x‖ := norm_sub_norm_le _ _
      rw [norm_sub_rev, norm_one, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hfw_pos.le] at h1
      exact h1
    have h_one_sub_lt : 1 - δ₀ < forwardWeightProd a ω n x * δ₀ := by
      have h2 : forwardWeightProd a ω n x * ‖g x‖ ≤ forwardWeightProd a ω n x * δ₀ :=
        mul_le_mul_of_nonneg_left hgx_lt.le hfw_pos.le
      linarith
    have hinv_le : (forwardWeightProd a ω n x)⁻¹ ≤ ε := by
      have h3 : (forwardWeightProd a ω n x)⁻¹ ≤ δ₀ / (1 - δ₀) := by
        rw [inv_eq_one_div]
        exact (div_le_div_iff₀ hfw_pos h_one_sub_pos).mpr (by linarith)
      exact h3.trans hδ₀_div_le
    exact (ENNReal.ofReal_le_ofReal_iff hε.le).mpr hinv_le

private lemma extendedLimitSet_zero_eq_univ_of_forall_essSup_inv_le
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (a : G) (ha : IsOfFinOrder a) (ω : G → ℝ) (hω_cont : Continuous ω)
    (hω_pos : ∀ x, 0 < ω x) (hω_bdd : MemLp ω ∞ μ)
    (hcond : ∀ F : Set G, IsCompact F → 0 < μ F → ∀ ε δ : ℝ, 0 < ε → 0 < δ →
      ∃ (n : ℕ) (E : Set G), E ⊆ F ∧ MeasurableSet E ∧
        μ (F \ E) < ENNReal.ofReal δ ∧
        essSup (fun x ↦ ENNReal.ofReal (forwardWeightProd a ω n x)⁻¹) (μ.restrict E) ≤
          ENNReal.ofReal ε) :
    Dynamics.extendedLimitSet
        (weightedTranslation μ (p := p) a ω hω_cont.measurable hω_pos hω_bdd) 0 =
      Set.univ := by
  set T := weightedTranslation μ (p := p) a ω hω_cont.measurable hω_pos hω_bdd
  set γ : ℕ := orderOf a
  have hγ_pos : 0 < γ := ha.orderOf_pos
  have hp_ne_zero : p ≠ 0 := (zero_lt_one.trans_le hp.out).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp_ne_zero hp_top
  refine Set.eq_univ_iff_forall.mpr fun y ↦ ?_
  rw [Dynamics.mem_extendedLimitSet_iff_nhds]
  intro U hU V hV N
  obtain ⟨rU, hrU, hballU⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨rV, hrV, hballV⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨k₀, c, K, y₀, hK_comp, hK_closed, hy_approx, hy₀_ae⟩ :=
    exists_compact_simple_approx_Lp μ hp_top y (half_pos hrV)
  set F : Set G := ⋃ i : Fin k₀, K i
  have hF_comp : IsCompact F := isCompact_iUnion hK_comp
  have hF_closed : IsClosed F := isClosed_iUnion_of_finite hK_closed
  have hF_meas : MeasurableSet F := hF_closed.measurableSet
  have hy₀_supp : ∀ᵐ x ∂μ, x ∉ F → y₀ x = 0 := by
    filter_upwards [hy₀_ae] with x hx hxF
    rw [hx]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hxKi : x ∉ K i := fun hmem ↦ hxF (Set.mem_iUnion.mpr ⟨i, hmem⟩)
    simp [Set.indicator_of_notMem hxKi]
  by_cases hμF : μ F = 0
  · have hy₀_zero : y₀ = 0 := by
      rw [Lp.ext_iff]
      have hnotF : ∀ᵐ x ∂μ, x ∉ F := compl_mem_ae_iff.mpr hμF
      filter_upwards [hy₀_supp, hnotF, Lp.coeFn_zero (E := ℂ) (p := p) (μ := μ)] with x h1 h2 h3
      rw [h1 h2, h3, Pi.zero_apply]
    refine ⟨N + 1, Nat.lt_succ_self N, (T ^ (N + 1)) 0, ?_, ?_⟩
    · exact ⟨0, hballU (by simp [hrU]), rfl⟩
    · refine hballV ?_
      rw [Metric.mem_ball, map_zero, dist_zero_left]
      have hy_lt : ‖y‖ < rV / 2 := by simpa [hy₀_zero] using hy_approx
      linarith
  · have hμF_pos : 0 < μ F := pos_iff_ne_zero.mpr hμF
    have hF_ne : F.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      exact hμF (by simp [hempty])
    obtain ⟨x₀, hx₀F⟩ := hF_ne
    set M : ℝ := 1 + ∑ r ∈ Finset.range γ, sSup ((forwardWeightProd a ω r) '' F)
    have hsSup_nonneg : ∀ r : ℕ, 0 ≤ sSup ((forwardWeightProd a ω r) '' F) := by
      intro r
      have hbdd : BddAbove ((forwardWeightProd a ω r) '' F) :=
        (hF_comp.image (forwardWeightProd_continuous a hω_cont r)).bddAbove
      exact (forwardWeightProd_pos a hω_pos r x₀).le.trans
        (le_csSup hbdd (Set.mem_image_of_mem _ hx₀F))
    have hM_ge_one : 1 ≤ M := by
      have hsum_nonneg : 0 ≤ ∑ r ∈ Finset.range γ, sSup ((forwardWeightProd a ω r) '' F) :=
        Finset.sum_nonneg fun r _ ↦ hsSup_nonneg r
      linarith
    have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge_one
    have hfw_le_M : ∀ r ∈ Finset.range γ, ∀ x ∈ F, forwardWeightProd a ω r x ≤ M := by
      intro r hr x hxF
      have hbdd : BddAbove ((forwardWeightProd a ω r) '' F) :=
        (hF_comp.image (forwardWeightProd_continuous a hω_cont r)).bddAbove
      have h1 : forwardWeightProd a ω r x ≤ sSup ((forwardWeightProd a ω r) '' F) :=
        le_csSup hbdd (Set.mem_image_of_mem _ hxF)
      have h2 : sSup ((forwardWeightProd a ω r) '' F) ≤
          ∑ s ∈ Finset.range γ, sSup ((forwardWeightProd a ω s) '' F) :=
        Finset.single_le_sum (fun s _ ↦ hsSup_nonneg s) hr
      linarith
    set Cy : ℝ := 1 + ∑ i : Fin k₀, ‖c i‖
    have hCy_pos : 0 < Cy := by
      have : 0 ≤ ∑ i : Fin k₀, ‖c i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
      linarith
    have hy₀_norm_le : ∀ᵐ x ∂μ, ‖y₀ x‖ ≤ Cy := by
      filter_upwards [hy₀_ae] with x hx
      rw [hx]
      have hsum : ‖∑ i : Fin k₀, c i * (K i).indicator 1 x‖ ≤ ∑ i : Fin k₀, ‖c i‖ := by
        calc
          ‖∑ i : Fin k₀, c i * (K i).indicator 1 x‖ ≤
              ∑ i : Fin k₀, ‖c i * (K i).indicator 1 x‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin k₀, ‖c i‖ := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [norm_mul]
              by_cases hxKi : x ∈ K i
              · simp [Set.indicator_of_mem hxKi]
              · simp [Set.indicator_of_notMem hxKi]
      linarith
    set ε : ℝ := (2 * M)⁻¹
    have hε_pos : 0 < ε := inv_pos.mpr (by positivity)
    set δ : ℝ := min ((rV / (4 * Cy)) ^ p.toReal) ((μ F).toReal / 2)
    have hμF_toReal_pos : 0 < (μ F).toReal :=
      ENNReal.toReal_pos hμF hF_comp.measure_lt_top.ne
    have hδ_pos : 0 < δ :=
      lt_min (Real.rpow_pos_of_pos (by positivity) _) (half_pos hμF_toReal_pos)
    obtain ⟨n₀, E, hEF, hE_meas, hμFE, hess⟩ := hcond F hF_comp hμF_pos ε δ hε_pos hδ_pos
    have hμFE_lt_μF : μ (F \ E) < μ F := by
      have hδ_lt : ENNReal.ofReal δ < μ F := by
        calc
          ENNReal.ofReal δ ≤ ENNReal.ofReal ((μ F).toReal / 2) :=
            ENNReal.ofReal_le_ofReal (min_le_right _ _)
          _ < ENNReal.ofReal (μ F).toReal :=
            (ENNReal.ofReal_lt_ofReal_iff hμF_toReal_pos).mpr (half_lt_self hμF_toReal_pos)
          _ = μ F := ENNReal.ofReal_toReal hF_comp.measure_lt_top.ne
      exact hμFE.trans hδ_lt
    have hμE_pos : 0 < μ E := by
      by_contra hμE0
      push Not at hμE0
      have hμE_eq : μ E = 0 := nonpos_iff_eq_zero.mp hμE0
      have hF_sub : F ⊆ E ∪ (F \ E) := fun x hx ↦
        by_cases (fun hxE : x ∈ E ↦ Or.inl hxE) (fun hxE ↦ Or.inr ⟨hx, hxE⟩)
      have hle : μ F ≤ μ (F \ E) := by
        calc
          μ F ≤ μ (E ∪ (F \ E)) := measure_mono hF_sub
          _ ≤ μ E + μ (F \ E) := measure_union_le E (F \ E)
          _ = μ (F \ E) := by simp [hμE_eq]
      exact not_lt_of_ge hle hμFE_lt_μF
    have : NeBot (ae (μ.restrict E)) := ae_neBot.mpr (by simp [hμE_pos.ne'])
    set q : ℕ := n₀ / γ
    set r : ℕ := n₀ % γ
    have hr_lt : r < γ := Nat.mod_lt n₀ hγ_pos
    have hae_fw_ge : ∀ᵐ x ∂(μ.restrict E),
        2 ≤ forwardWeightProd a ω γ x ^ q := by
      have hae_ess : ∀ᵐ x ∂(μ.restrict E),
          ENNReal.ofReal (forwardWeightProd a ω n₀ x)⁻¹ ≤ ENNReal.ofReal ε :=
        (ENNReal.ae_le_essSup _).mono fun x hx ↦ hx.trans hess
      filter_upwards [ae_restrict_mem hE_meas, hae_ess] with x hxE hx_ess
      have hx_inv_le : (forwardWeightProd a ω n₀ x)⁻¹ ≤ (2 * M)⁻¹ :=
        (ENNReal.ofReal_le_ofReal_iff hε_pos.le).mp hx_ess
      have h2M_le : 2 * M ≤ forwardWeightProd a ω n₀ x := by
        have htmp :=
          (inv_le_comm₀ (forwardWeightProd_pos a hω_pos n₀ x) (by positivity)).mp hx_inv_le
        rwa [inv_inv] at htmp
      have hr_pos : 0 < forwardWeightProd a ω r x := forwardWeightProd_pos a hω_pos r x
      have hr_le : forwardWeightProd a ω r x ≤ M :=
        hfw_le_M r (Finset.mem_range.mpr hr_lt) x (hEF hxE)
      rw [forwardWeightProd_div_add_mod] at h2M_le
      have hprod_le : forwardWeightProd a ω γ x ^ q * forwardWeightProd a ω r x ≤
          forwardWeightProd a ω γ x ^ q * M :=
        mul_le_mul_of_nonneg_left hr_le (pow_nonneg (forwardWeightProd_pos a hω_pos γ x).le q)
      have h2M_le' : 2 * M ≤ forwardWeightProd a ω γ x ^ q * M := h2M_le.trans hprod_le
      exact le_of_mul_le_mul_right h2M_le' hM_pos
    have hq_pos : 0 < q := by
      obtain ⟨x₁, hx₁⟩ := hae_fw_ge.exists
      by_contra hq0
      push Not at hq0
      have hq_eq : q = 0 := Nat.eq_zero_of_le_zero hq0
      rw [hq_eq, pow_zero] at hx₁
      linarith
    have hq_real_pos : 0 < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    have hae_fw_ge_mu : ∀ᵐ x ∂μ, x ∈ E → 2 ≤ forwardWeightProd a ω γ x ^ q :=
      (ae_restrict_iff' hE_meas).mp hae_fw_ge
    set ψE : G → ℂ := E.indicator (y₀ : G → ℂ)
    have hψE_mem : MemLp ψE p μ := (Lp.memLp y₀).indicator hE_meas.nullMeasurableSet
    set yE : Lp ℂ p μ := hψE_mem.toLp ψE
    have hyE_ae : (yE : G → ℂ) =ᵐ[μ] ψE := MemLp.coeFn_toLp hψE_mem
    have hy₀_yE_lt : ‖y₀ - yE‖ < rV / 2 := by
      rw [Lp.norm_def]
      have hae_diff : ((y₀ - yE : Lp ℂ p μ) : G → ℂ) =ᵐ[μ]
          (F \ E).indicator (y₀ : G → ℂ) := by
        filter_upwards [Lp.coeFn_sub y₀ yE, hyE_ae, hy₀_supp] with x hsub hyEx hsupp
        rw [hsub, Pi.sub_apply, hyEx]
        by_cases hxF : x ∈ F
        · by_cases hxE : x ∈ E
          · have hxFE : x ∉ F \ E := fun hmem ↦ hmem.2 hxE
            simp [ψE, Set.indicator_of_mem hxE, Set.indicator_of_notMem hxFE]
          · have hxFE : x ∈ F \ E := ⟨hxF, hxE⟩
            simp [ψE, Set.indicator_of_notMem hxE, Set.indicator_of_mem hxFE]
        · have hxE : x ∉ E := fun hmem ↦ hxF (hEF hmem)
          have hxFE : x ∉ F \ E := fun hmem ↦ hxF hmem.1
          simp [ψE, hsupp hxF, Set.indicator_of_notMem hxE, Set.indicator_of_notMem hxFE]
      rw [eLpNorm_congr_ae hae_diff]
      have hdiff_meas : MeasurableSet (F \ E) := hF_meas.diff hE_meas
      have hae_bound : ∀ᵐ x ∂μ,
          ‖(F \ E).indicator (y₀ : G → ℂ) x‖ ≤ Cy * ‖(F \ E).indicator (fun _ ↦ (1 : ℂ)) x‖ := by
        filter_upwards [hy₀_norm_le] with x hxCy
        by_cases hxFE : x ∈ F \ E
        · simp [Set.indicator_of_mem hxFE, hxCy]
        · simp [Set.indicator_of_notMem hxFE]
      have hmeas_ind : AEStronglyMeasurable ((F \ E).indicator (y₀ : G → ℂ)) μ :=
        (Lp.aestronglyMeasurable y₀).indicator hdiff_meas
      have heLp_le : eLpNorm ((F \ E).indicator (y₀ : G → ℂ)) p μ ≤
          ENNReal.ofReal Cy * eLpNorm ((F \ E).indicator (fun _ ↦ (1 : ℂ))) p μ :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas_ind hae_bound p
      rw [eLpNorm_indicator_const hdiff_meas.nullMeasurableSet hp_ne_zero hp_top] at heLp_le
      simp only [eNorm_one, one_mul] at heLp_le
      have hfin_rhs : ENNReal.ofReal Cy * μ (F \ E) ^ (1 / p.toReal) ≠ ∞ := by
        refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
        exact ENNReal.rpow_ne_top_of_nonneg (by positivity)
          (lt_trans hμFE ENNReal.ofReal_lt_top).ne
      calc
        (eLpNorm ((F \ E).indicator (y₀ : G → ℂ)) p μ).toReal
          ≤ (ENNReal.ofReal Cy * μ (F \ E) ^ (1 / p.toReal)).toReal :=
            ENNReal.toReal_mono hfin_rhs heLp_le
        _ = Cy * (μ (F \ E)).toReal ^ (1 / p.toReal) := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCy_pos.le, ENNReal.toReal_rpow]
        _ ≤ Cy * δ ^ (1 / p.toReal) := by
            gcongr
            exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hμFE.le).trans
              (ENNReal.toReal_ofReal hδ_pos.le).le
        _ ≤ Cy * ((rV / (4 * Cy)) ^ p.toReal) ^ (1 / p.toReal) := by
            gcongr
            exact min_le_left _ _
        _ = Cy * (rV / (4 * Cy)) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
        _ = rV / 4 := by
            field_simp [hCy_pos.ne']
        _ < rV / 2 := by linarith
    have hyE_in_V : yE ∈ V := by
      refine hballV ?_
      rw [Metric.mem_ball, dist_eq_norm]
      calc
        ‖yE - y‖ = ‖y - yE‖ := norm_sub_rev yE y
        _ ≤ ‖y - y₀‖ + ‖y₀ - yE‖ := norm_sub_le_norm_sub_add_norm_sub y y₀ yE
        _ < rV / 2 + rV / 2 := add_lt_add hy_approx hy₀_yE_lt
        _ = rV := add_halves rV
    have ht_tendsto :
        Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℝ) / (q : ℝ)) * ‖y₀‖) atTop (nhds 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ -(m : ℝ) / (q : ℝ)) atTop atBot := by
        have hpos_mul : Tendsto (fun m : ℕ ↦ (m : ℝ) * (q : ℝ)⁻¹) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_mul_const (inv_pos.mpr hq_real_pos)
        simpa [Function.comp_def, div_eq_mul_inv, neg_mul] using
          tendsto_neg_atTop_atBot.comp hpos_mul
      have h2 : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (-(m : ℝ) / (q : ℝ))) atTop (nhds 0) :=
        (tendsto_rpow_atBot_of_base_gt_one 2 (by norm_num : (1 : ℝ) < 2)).comp h1
      simpa using h2.mul_const ‖y₀‖
    have hev_small : ∀ᶠ m : ℕ in atTop,
        (2 : ℝ) ^ (-(m : ℝ) / (q : ℝ)) * ‖y₀‖ < rU :=
      (tendsto_order.mp ht_tendsto).2 rU hrU
    obtain ⟨m, hm_small, hm_large⟩ :=
      (hev_small.and (eventually_ge_atTop (N + 1))).exists
    set ψm : G → ℂ := E.indicator fun x ↦ ((forwardWeightProd a ω γ x ^ m : ℝ) : ℂ)⁻¹ * y₀ x
    have hψm_meas : AEStronglyMeasurable ψm μ := by
      have hfw_m_meas : Measurable (fun x : G ↦ ((forwardWeightProd a ω γ x ^ m : ℝ) : ℂ)⁻¹) :=
        (Complex.continuous_ofReal.measurable.comp
          ((forwardWeightProd_measurable a hω_cont γ).pow_const m)).inv
      exact (hfw_m_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable y₀)).indicator hE_meas
    have hψm_bound : ∀ᵐ x ∂μ, ‖ψm x‖ ≤ (2 : ℝ) ^ (-(m : ℝ) / (q : ℝ)) * ‖y₀ x‖ := by
      filter_upwards [hae_fw_ge_mu] with x hxE_ge
      by_cases hxE : x ∈ E
      · simp only [ψm, Set.indicator_of_mem hxE, norm_mul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg (forwardWeightProd_pos a hω_pos γ x).le m)]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        have hw_pos : 0 < forwardWeightProd a ω γ x := forwardWeightProd_pos a hω_pos γ x
        have hw_ge2 : (2 : ℝ) ≤ forwardWeightProd a ω γ x ^ q := hxE_ge hxE
        have h2_rpow_le : (2 : ℝ) ^ ((1 : ℝ) / (q : ℝ)) ≤ forwardWeightProd a ω γ x := by
          calc
            (2 : ℝ) ^ ((1 : ℝ) / (q : ℝ)) ≤
                (forwardWeightProd a ω γ x ^ q) ^ ((1 : ℝ) / (q : ℝ)) :=
              Real.rpow_le_rpow (by norm_num) hw_ge2 (by positivity)
            _ = (forwardWeightProd a ω γ x ^ (q : ℝ)) ^ ((1 : ℝ) / (q : ℝ)) := by
              rw [Real.rpow_natCast]
            _ = forwardWeightProd a ω γ x ^ ((q : ℝ) * ((1 : ℝ) / (q : ℝ))) :=
              (Real.rpow_mul hw_pos.le _ _).symm
            _ = forwardWeightProd a ω γ x := by
              rw [mul_one_div_cancel hq_real_pos.ne', Real.rpow_one]
        have h2_pow_le : (2 : ℝ) ^ ((m : ℝ) / (q : ℝ)) ≤ forwardWeightProd a ω γ x ^ m := by
          calc
            (2 : ℝ) ^ ((m : ℝ) / (q : ℝ)) =
                (2 : ℝ) ^ (((1 : ℝ) / (q : ℝ)) * (m : ℝ)) := by
              congr 1
              ring
            _ = ((2 : ℝ) ^ ((1 : ℝ) / (q : ℝ))) ^ (m : ℝ) :=
              Real.rpow_mul (by norm_num) _ _
            _ ≤ forwardWeightProd a ω γ x ^ (m : ℝ) :=
              Real.rpow_le_rpow (by positivity) h2_rpow_le (Nat.cast_nonneg m)
            _ = forwardWeightProd a ω γ x ^ m :=
              Real.rpow_natCast _ m
        calc
          (forwardWeightProd a ω γ x ^ m)⁻¹ ≤ ((2 : ℝ) ^ ((m : ℝ) / (q : ℝ)))⁻¹ :=
            inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _) h2_pow_le
          _ = (2 : ℝ) ^ (-((m : ℝ) / (q : ℝ))) :=
            (Real.rpow_neg (by norm_num) _).symm
          _ = (2 : ℝ) ^ (-(m : ℝ) / (q : ℝ)) := by
            congr 1
            ring
      · simp only [ψm, Set.indicator_of_notMem hxE, norm_zero]
        positivity
    have hψm_mem : MemLp ψm p μ := (Lp.memLp y₀).of_le_mul hψm_meas hψm_bound
    set um : Lp ℂ p μ := hψm_mem.toLp ψm
    have hum_ae : (um : G → ℂ) =ᵐ[μ] ψm := MemLp.coeFn_toLp hψm_mem
    have hum_norm_lt : ‖um‖ < rU := by
      have heLp_um : eLpNorm ψm p μ ≤
          ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) / (q : ℝ))) * eLpNorm (y₀ : G → ℂ) p μ :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul hψm_meas hψm_bound p
      have hnorm_le : ‖um‖ ≤ (2 : ℝ) ^ (-(m : ℝ) / (q : ℝ)) * ‖y₀‖ := by
        rw [Lp.norm_toLp, Lp.norm_def]
        have hfin :
            ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) / (q : ℝ))) * eLpNorm (y₀ : G → ℂ) p μ ≠ ∞ :=
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top y₀)
        calc
          (eLpNorm ψm p μ).toReal ≤
              (ENNReal.ofReal ((2 : ℝ) ^ (-(m : ℝ) / (q : ℝ))) * eLpNorm (y₀ : G → ℂ) p μ).toReal :=
            ENNReal.toReal_mono hfin heLp_um
          _ = (2 : ℝ) ^ (-(m : ℝ) / (q : ℝ)) * (eLpNorm (y₀ : G → ℂ) p μ).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (by norm_num) _)]
      exact hnorm_le.trans_lt hm_small
    have hum_in_U : um ∈ U := hballU (by simpa [dist_zero_right] using hum_norm_lt)
    have hTum_eq : (T ^ (γ * m)) um = yE := by
      rw [Lp.ext_iff]
      filter_upwards [weightedTranslation_pow_ae μ a ω hω_cont.measurable hω_pos hω_bdd (γ * m) um,
        hum_ae, hyE_ae] with x hTx hux hyEx
      have ha_pow : a ^ (γ * m) = 1 := by
        rw [pow_mul, pow_orderOf_eq_one, one_pow]
      have ha_zpow : a ^ (-((γ * m : ℕ) : ℤ)) = 1 := by
        rw [zpow_neg, zpow_natCast, ha_pow, inv_one]
      rw [hTx, ha_zpow, mul_one, ← Complex.ofReal_inv,
        inv_invBackwardWeightProd_eq_forwardWeightProd_mul_zpow, ha_zpow, mul_one,
        forwardWeightProd_orderOf_mul, hux, hyEx]
      by_cases hxE : x ∈ E
      · have hw_ne : ((forwardWeightProd a ω γ x ^ m : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (pow_ne_zero m (forwardWeightProd_ne_zero a hω_pos γ x))
        simp only [ψm, ψE, Set.indicator_of_mem hxE, ← mul_assoc]
        change ((forwardWeightProd a ω γ x ^ m : ℝ) : ℂ) *
            ((forwardWeightProd a ω γ x ^ m : ℝ) : ℂ)⁻¹ * y₀ x = y₀ x
        rw [mul_inv_cancel₀ hw_ne, one_mul]
      · simp [ψm, ψE, Set.indicator_of_notMem hxE]
    have hN_lt : N < γ * m := by
      have h1 : N + 1 ≤ γ * m := by
        calc
          N + 1 = 1 * (N + 1) := (one_mul _).symm
          _ ≤ γ * m := Nat.mul_le_mul hγ_pos hm_large
      omega
    exact ⟨γ * m, hN_lt, (T ^ (γ * m)) um, ⟨um, hum_in_U, rfl⟩, hTum_eq ▸ hyE_in_V⟩

end Helpers

/-! ### Theorem 2.4 and Corollary 2.5 -/

section MainResults

/-- **Theorem 2.4** (`jvectoronLCG-77-arxiv.tex`, Section 2):
For a locally compact Hausdorff group $G$ with right Haar measure $\mu$, a finite-order element
$a \in G$, and a continuous strictly positive weight $\omega : G \to (0, \infty)$ with
$\omega \in L^\infty(G, \mu)$ and $1/\omega \in L^\infty(G, \mu)$, the extended limit set
$J_{T_{a,\omega}}(0)$ equals $L^p(G, \mu)$ ($1 \le p < \infty$) if and only if for every
compact $F \subseteq G$ with $\mu(F) > 0$ and every $\varepsilon, \delta > 0$, there exist
$n \in \mathbb{N}$ and a Borel subset $E \subseteq F$ with $\mu(F \setminus E) < \delta$ and
$\mathrm{ess\,sup}_{x \in E} \omega_n(x)^{-1} \le \varepsilon$. -/
theorem extendedLimitSet_zero_eq_univ_iff_of_isOfFinOrder
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (a : G) (ha : IsOfFinOrder a) (ω : G → ℝ) (hω_cont : Continuous ω)
    (hω_pos : ∀ x, 0 < ω x) (hω_bdd : MemLp ω ∞ μ)
    (_hω_inv_bdd : MemLp (fun x ↦ (ω x)⁻¹) ∞ μ) :
    Dynamics.extendedLimitSet
        (weightedTranslation μ (p := p) a ω hω_cont.measurable hω_pos hω_bdd) 0 =
        Set.univ ↔
      ∀ F : Set G, IsCompact F → 0 < μ F → ∀ ε δ : ℝ, 0 < ε → 0 < δ →
        ∃ (n : ℕ) (E : Set G), E ⊆ F ∧ MeasurableSet E ∧
          μ (F \ E) < ENNReal.ofReal δ ∧
          essSup (fun x ↦ ENNReal.ofReal (forwardWeightProd a ω n x)⁻¹) (μ.restrict E) ≤
            ENNReal.ofReal ε := by
  constructor
  · intro huniv F hF_comp _ ε δ hε hδ
    exact exists_subset_essSup_inv_le_of_mem_extendedLimitSet μ hp_top a ha ω hω_cont hω_pos hω_bdd
      hF_comp hε hδ fun S hS_meas hS_fin ↦ by simp [huniv]
  · intro hcond
    exact extendedLimitSet_zero_eq_univ_of_forall_essSup_inv_le μ hp_top a ha ω hω_cont hω_pos
      hω_bdd hcond

/-- **Corollary 2.5** (`jvectoronLCG-77-arxiv.tex`, Section 2):
For a torsion element $a \in G$ of a locally compact Hausdorff group $G$ and a continuous strictly
positive weight $\omega : G \to (0, \infty)$ with $\omega, 1/\omega \in L^\infty(G, \mu)$, $0$ lies
in the interior of $J_{T_{a,\omega}}(0)$ in $L^p(G, \mu)$ ($1 \le p < \infty$) if and only if
$J_{T_{a,\omega}}(0) = L^p(G, \mu)$. -/
theorem zero_mem_interior_extendedLimitSet_zero_iff_of_isOfFinOrder
    {G : Type*} [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μ] [μ.InnerRegularCompactLTTop]
    {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (a : G) (ha : IsOfFinOrder a) (ω : G → ℝ) (hω_cont : Continuous ω)
    (hω_pos : ∀ x, 0 < ω x) (hω_bdd : MemLp ω ∞ μ)
    (hω_inv_bdd : MemLp (fun x ↦ (ω x)⁻¹) ∞ μ) :
    (0 : Lp ℂ p μ) ∈ interior
        (Dynamics.extendedLimitSet
          (weightedTranslation μ (p := p) a ω hω_cont.measurable hω_pos hω_bdd) 0) ↔
      Dynamics.extendedLimitSet
          (weightedTranslation μ (p := p) a ω hω_cont.measurable hω_pos hω_bdd) 0 =
        Set.univ := by
  set T := weightedTranslation μ (p := p) a ω hω_cont.measurable hω_pos hω_bdd
  constructor
  · intro h0_int
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
    refine (extendedLimitSet_zero_eq_univ_iff_of_isOfFinOrder μ hp_top a ha ω hω_cont hω_pos
      hω_bdd hω_inv_bdd).mpr fun F hF_comp _ ε δ hε hδ ↦ ?_
    refine exists_subset_essSup_inv_le_of_mem_extendedLimitSet μ hp_top a ha ω hω_cont hω_pos hω_bdd
      hF_comp hε hδ fun S hS_meas hS_fin ↦ ?_
    set f_S : Lp ℂ p μ := indicatorConstLp p hS_meas hS_fin (1 : ℂ)
    rw [Dynamics.mem_extendedLimitSet_iff_nhds]
    intro U hU V hV N
    obtain ⟨rU, hrU, hballU⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨rV, hrV, hballV⟩ := Metric.mem_nhds_iff.mp hV
    set t : ℝ := r / (2 * (‖f_S‖ + 1))
    have ht_pos : 0 < t := div_pos hr (by positivity)
    have htf_in_ball : ((t : ℂ) • f_S) ∈ Metric.ball (0 : Lp ℂ p μ) r := by
      simp only [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le]
      have hlt : ‖f_S‖ / (‖f_S‖ + 1) < 1 := (div_lt_one (by positivity)).mpr (lt_add_one _)
      calc
        t * ‖f_S‖ = (r / 2) * (‖f_S‖ / (‖f_S‖ + 1)) := by
          simp only [t]
          field_simp
        _ < (r / 2) * 1 := mul_lt_mul_of_pos_left hlt (half_pos hr)
        _ < r := by linarith
    have htf_mem : ((t : ℂ) • f_S) ∈ Dynamics.extendedLimitSet T 0 := hball htf_in_ball
    rw [Dynamics.mem_extendedLimitSet_iff_nhds] at htf_mem
    obtain ⟨n, hn, _, ⟨g, hg_in_U, rfl⟩, hTg_ball⟩ :=
      htf_mem (Metric.ball 0 (t * rU)) (Metric.ball_mem_nhds 0 (mul_pos ht_pos hrU))
        (Metric.ball ((t : ℂ) • f_S) (t * rV))
        (Metric.ball_mem_nhds _ (mul_pos ht_pos hrV)) N
    set u : Lp ℂ p μ := ((t : ℂ)⁻¹) • g
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hu_in_U : u ∈ U := by
      refine hballU ?_
      simp only [u, Metric.mem_ball, dist_zero_right, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le] at hg_in_U ⊢
      calc
        t⁻¹ * ‖g‖ < t⁻¹ * (t * rU) := mul_lt_mul_of_pos_left hg_in_U (inv_pos.mpr ht_pos)
        _ = rU := inv_mul_cancel_left₀ ht_pos.ne' rU
    have hTu_in_V : (T ^ n) u ∈ V := by
      refine hballV ?_
      simp only [Metric.mem_ball, dist_eq_norm] at hTg_ball ⊢
      have hscale : (T ^ n) u - f_S = ((t : ℂ)⁻¹) • ((T ^ n) g - (t : ℂ) • f_S) := by
        simp only [u, map_smul, smul_sub, smul_smul, inv_mul_cancel₀ ht_ne, one_smul]
      rw [hscale, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      calc
        t⁻¹ * ‖(T ^ n) g - (t : ℂ) • f_S‖ < t⁻¹ * (t * rV) :=
          mul_lt_mul_of_pos_left hTg_ball (inv_pos.mpr ht_pos)
        _ = rV := inv_mul_cancel_left₀ ht_pos.ne' rV
    exact ⟨n, hn, (T ^ n) u, ⟨u, hu_in_U, rfl⟩, hTu_in_V⟩
  · intro huniv
    simp [huniv]

end MainResults

end Papers.arxiv_2506_04730

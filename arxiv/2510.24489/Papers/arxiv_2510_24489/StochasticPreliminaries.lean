module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqian Qin, Yuchao Tang, Jigen Peng,
   "Nonlinear forward-backward-half forward splitting with momentum for monotone inclusions",
   arXiv:2510.24489 (arXiv:2510.24489v2), https://arxiv.org/abs/2510.24489. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
public import Papers.arxiv_2510_24489.WarpedResolvent

import PaperLib.Statistics.Sequential.WaldIdentity
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Stochastic Quasi-Fejér Convergence, Variance-Reduced Oracles, and Algorithm 4.1

Formalizes the stochastic preliminary framework and Section 4.0–4.1 algorithmic setup of Qin,
Tang, and Peng (`arXiv:2510.24489v2`, Lemma 2.4 L321–333 and Section 4 L646–716):

- Warped-resolvent Lipschitz and continuity properties (`metricNorm_warpedResolvent_sub_le`,
  `continuous_warpedResolvent`).
- Simultaneous almost-sure `S`-norm convergence and measurability of weak limits
  (`ae_forall_tendsto_metricNorm_of_forall_ae`, `exists_measurable_weak_limit_of_ae_opial`).
- Combettes–Pesquet stochastic quasi-Fejér convergence (`combettes_pesquet_quasi_fejer`,
  `combettes_pesquet_quasi_fejer_natural`, and `S`-metric variants).
- Finite-sum three-operator monotone inclusion (`finiteSumThreeOp`) and discrete sampling oracles
  for uniform and importance sampling (`discreteSamplingOracle`, `remark_4_1_i_uniform_sampling`,
  `remark_4_1_ii_importance_sampling`).
- Stochastic variance-reduced nonlinear FBHF with momentum (`stochX`, `stochW`, `stochU`,
  `stochXBar`, `stochY`) and Assumption 4.1 (`StochAssumption4_1`).

## Main declarations

* `metricNorm_warpedResolvent_sub_le`, `continuous_warpedResolvent`: Lipschitz and continuity
  properties of `(M_k + A)⁻¹`.
* `ae_forall_tendsto_metricNorm_of_forall_ae`, `exists_measurable_weak_limit_of_ae_opial`:
  simultaneous almost-sure `S`-norm convergence over separable sets and Borel measurability of
  weak almost-sure limits.
* `combettes_pesquet_part_i`, `combettes_pesquet_part_ii`, `combettes_pesquet_part_iii`,
  `combettes_pesquet_quasi_fejer`, `combettes_pesquet_quasi_fejer_natural`: Combettes–Pesquet
  stochastic quasi-Fejér lemma in general-filtration, `S`-metric, and natural-filtration forms.
* `finiteSumThreeOp`, `discreteSamplingOracle`, `remark_4_1_i_uniform_sampling`,
  `remark_4_1_ii_importance_sampling`: finite-sum inclusion and variance-reduced sampling bounds.
* `stochX`, `stochW`, `stochU`, `stochXBar`, `stochY`, `StochAssumption4_1`: Algorithm 4.1
  iterates and stochastic convergence hypotheses.

## Source correspondence

* `\label{Comettes}` (`nonlinearFBHF20251028_1_.tex` L321–333): `combettes_pesquet_part_i`,
  `combettes_pesquet_part_ii`, `combettes_pesquet_part_iii`, `combettes_pesquet_quasi_fejer`,
  `combettes_pesquet_quasi_fejer_natural`.
* Section 4 eq. `\eqref{PROB2}` & Remark 4.1 (L649, L681–687): `finiteSumThreeOp`,
  `discreteSamplingOracle`, `remark_4_1_i_uniform_sampling`, `remark_4_1_ii_importance_sampling`.
* `\label{algorithm5}` & `\label{assumption2}` (L654–708): `stochX`, `stochW`, `stochU`,
  `stochXBar`, `stochY`, `StochAssumption4_1`.
-/

public section

namespace Papers.arxiv_2510_24489

open Bornology Filter Finset MeasureTheory ProbabilityTheory Set Topology
open MonotoneOperator VariationalAnalysis
open scoped ENNReal InnerProductSpace NNReal

/-! ### Lipschitz Continuity and Continuity of Warped Resolvents -/

section WarpedResolventRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Continuity of `metricNorm T` for any bounded linear operator `T : H →L[ℝ] H`. -/
theorem continuous_metricNorm (T : H →L[ℝ] H) : Continuous (metricNorm T) := by
  have heq : metricNorm T = fun x : H ↦ Real.sqrt ⟪x, T x⟫_ℝ := funext (metricNorm_def T)
  exact heq ▸ Real.continuous_sqrt.comp (continuous_id.inner T.continuous)

/-- Reverse triangle inequality `|‖x‖_S - ‖y‖_S| ≤ ‖x - y‖_S` for `S ∈ 𝒫(ℋ)`. -/
theorem abs_metricNorm_sub_metricNorm_le {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) (x y : H) :
    |metricNorm S x - metricNorm S y| ≤ metricNorm S (x - y) := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hle : metricNorm S y ≤ metricNorm S (y - x) + metricNorm S x := by
      simpa using hS.metricNorm_add_le (y - x) x
    rw [metricNorm_sub_comm S y x] at hle
    linarith
  · have hle : metricNorm S x ≤ metricNorm S (x - y) + metricNorm S y := by
      simpa using hS.metricNorm_add_le (x - y) y
    linarith

/-- If `S ∈ 𝒫(ℋ)`, `A` is maximally monotone, `γ_k > 0`, `L_k < 1`, and `γ_k M_k - S` is
`L_k`-Lipschitz w.r.t. `S`, then `(M_k + A)⁻¹` is `(γ_k / (1 - L_k))`-Lipschitz from
`(H, ‖·‖_{S⁻¹})` to `(H, ‖·‖_S)`. -/
theorem metricNorm_warpedResolvent_sub_le [CompleteSpace H] {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) {A : H → Set H} (hA : IsMaximalMonotone A)
    {Mk : H → H} {γk Lk : ℝ} (hγk : 0 < γk) (hLk : Lk < 1)
    (hLip : IsMetricLipschitz S Lk (fun x ↦ γk • Mk x - S x)) (z₁ z₂ : H) :
    metricNorm S (warpedResolvent Mk A z₁ - warpedResolvent Mk A z₂) ≤
      (γk / (1 - Lk)) * metricNorm (metricInv S) (z₁ - z₂) := by
  set y₁ := warpedResolvent Mk A z₁
  set y₂ := warpedResolvent Mk A z₂
  have hy₁ : z₁ - Mk y₁ ∈ A y₁ := warpedResolvent_mem hS hA hγk hLk hLip z₁
  have hy₂ : z₂ - Mk y₂ ∈ A y₂ := warpedResolvent_mem hS hA hγk hLk hLip z₂
  have hA_in : 0 ≤ ⟪(z₁ - Mk y₁) - (z₂ - Mk y₂), y₁ - y₂⟫_ℝ := by
    simpa [real_inner_comm] using hA.1 hy₁ hy₂
  have hM_str := warpedKernel_isStronglyMonotoneWrt hS hγk hLk hLip
  have hM_in : ((1 - Lk) / γk) * metricNorm S (y₁ - y₂) ^ 2 ≤ ⟪Mk y₁ - Mk y₂, y₁ - y₂⟫_ℝ :=
    hM_str.le_inner (mem_ofFun_iff.mpr rfl) (mem_ofFun_iff.mpr rfl)
  have hsum : ((z₁ - Mk y₁) - (z₂ - Mk y₂)) + (Mk y₁ - Mk y₂) = z₁ - z₂ := by abel
  have hcs : ⟪z₁ - z₂, y₁ - y₂⟫_ℝ ≤
      metricNorm (metricInv S) (z₁ - z₂) * metricNorm S (y₁ - y₂) :=
    (le_abs_self _).trans (abs_inner_le_metricNorm_metricInv_mul_metricNorm hS (z₁ - z₂) (y₁ - y₂))
  have hcomb : ((1 - Lk) / γk) * metricNorm S (y₁ - y₂) ^ 2 ≤
      metricNorm (metricInv S) (z₁ - z₂) * metricNorm S (y₁ - y₂) := by
    have hin : ⟪z₁ - z₂, y₁ - y₂⟫_ℝ =
        ⟪(z₁ - Mk y₁) - (z₂ - Mk y₂), y₁ - y₂⟫_ℝ + ⟪Mk y₁ - Mk y₂, y₁ - y₂⟫_ℝ := by
      rw [← hsum, inner_add_left]
    linarith
  have h1Lk : 0 < 1 - Lk := sub_pos.mpr hLk
  by_cases hd : metricNorm S (y₁ - y₂) = 0
  · rw [hd]
    exact mul_nonneg (div_nonneg hγk.le h1Lk.le) (metricNorm_nonneg _ _)
  · have hd_pos : 0 < metricNorm S (y₁ - y₂) :=
      lt_of_le_of_ne (metricNorm_nonneg S (y₁ - y₂)) (Ne.symm hd)
    have hmul : metricNorm S (y₁ - y₂) * (((1 - Lk) / γk) * metricNorm S (y₁ - y₂)) ≤
        metricNorm S (y₁ - y₂) * metricNorm (metricInv S) (z₁ - z₂) := by
      linarith
    have hdiv : ((1 - Lk) / γk) * metricNorm S (y₁ - y₂) ≤
        metricNorm (metricInv S) (z₁ - z₂) :=
      le_of_mul_le_mul_left hmul hd_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ h1Lk]
    have hγmul : (1 - Lk) * metricNorm S (y₁ - y₂) ≤
        γk * metricNorm (metricInv S) (z₁ - z₂) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hγk] at hdiv
      linarith
    linarith

/-- Standard-norm Lipschitz continuity of `warpedResolvent Mk A`. -/
theorem exists_lipschitzWith_warpedResolvent [CompleteSpace H] {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) {A : H → Set H} (hA : IsMaximalMonotone A)
    {Mk : H → H} {γk Lk : ℝ} (hγk : 0 < γk) (hLk : Lk < 1)
    (hLip : IsMetricLipschitz S Lk (fun x ↦ γk • Mk x - S x)) :
    ∃ K : ℝ≥0, LipschitzWith K (warpedResolvent Mk A) := by
  obtain ⟨_, C₂, _, hC₂, hEqS⟩ := hS.norm_equiv
  obtain ⟨C₁, _, hC₁, _, hEqInv⟩ := hS.metricInv.norm_equiv
  have hcoef : 0 ≤ (γk / (1 - Lk)) * C₁ / C₂ :=
    div_nonneg (mul_nonneg (div_nonneg hγk.le (sub_pos.mpr hLk).le) hC₁.le) hC₂.le
  set K : ℝ≥0 := ⟨(γk / (1 - Lk)) * C₁ / C₂, hcoef⟩
  refine ⟨K, LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_⟩
  simp only [dist_eq_norm]
  change ‖warpedResolvent Mk A z₁ - warpedResolvent Mk A z₂‖ ≤
    ((γk / (1 - Lk)) * C₁ / C₂) * ‖z₁ - z₂‖
  have h1 := (hEqS (warpedResolvent Mk A z₁ - warpedResolvent Mk A z₂)).1
  have h2 := metricNorm_warpedResolvent_sub_le hS hA hγk hLk hLip z₁ z₂
  have h3 := (hEqInv (z₁ - z₂)).2
  have h4 : C₂ * ‖warpedResolvent Mk A z₁ - warpedResolvent Mk A z₂‖ ≤
      (γk / (1 - Lk)) * (C₁ * ‖z₁ - z₂‖) :=
    h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (div_nonneg hγk.le (sub_pos.mpr hLk).le)))
  rw [div_mul_eq_mul_div, le_div_iff₀ hC₂]
  linarith

/-- Continuity of `warpedResolvent Mk A` in the Hilbert norm topology. -/
theorem continuous_warpedResolvent [CompleteSpace H] {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) {A : H → Set H} (hA : IsMaximalMonotone A)
    {Mk : H → H} {γk Lk : ℝ} (hγk : 0 < γk) (hLk : Lk < 1)
    (hLip : IsMetricLipschitz S Lk (fun x ↦ γk • Mk x - S x)) :
    Continuous (warpedResolvent Mk A) :=
  let ⟨_, hK⟩ := exists_lipschitzWith_warpedResolvent hS hA hγk hLk hLip
  hK.continuous

end WarpedResolventRegularity

/-! ### Combettes–Pesquet Stochastic Quasi-Fejér Convergence -/

section CombettesPesquetQuasiFejer

private lemma tendsto_of_nonneg_of_tendsto_strictMonoOn {t : ℕ → ℝ} (ht : ∀ k, 0 ≤ t k)
    {φ : ℝ → ℝ} (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hφ_coercive : Tendsto φ atTop atTop)
    {v : ℝ} (hv : Tendsto (fun k ↦ φ (t k)) atTop (𝓝 v)) :
    ∃ l : ℝ, Tendsto t atTop (𝓝 l) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (tendsto_atTop.mp hφ_coercive (v + 1))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv 1 zero_lt_one
  set R : ℝ := max (max M 0) (∑ i ∈ Finset.range N, t i)
  have htR : ∀ k, t k ≤ R := fun k ↦ by
    by_cases hk : k < N
    · exact (Finset.single_le_sum (fun i _ ↦ ht i) (Finset.mem_range.mpr hk)).trans
        (le_max_right _ _)
    · by_contra hgt
      push Not at hgt hk
      have hMt : M ≤ t k := ((le_max_left M 0).trans (le_max_left _ _)).trans hgt.le
      have hge : v + 1 ≤ φ (t k) := hM (t k) hMt
      have hlt : dist (φ (t k)) v < 1 := hN k hk
      rw [Real.dist_eq] at hlt
      linarith [abs_lt.mp hlt]
  have hle_lim : ∀ {a b : ℕ → ℕ} {u₁ u₂ : ℝ}, StrictMono a → StrictMono b →
      0 ≤ u₁ → 0 ≤ u₂ → Tendsto (t ∘ a) atTop (𝓝 u₁) → Tendsto (t ∘ b) atTop (𝓝 u₂) →
      u₁ ≤ u₂ := fun {a b u₁ u₂} ha hb hu₁0 hu₂0 hu₁ hu₂ ↦ by
    by_contra hgt
    push Not at hgt
    set m₁ : ℝ := (2 * u₂ + u₁) / 3
    set m₂ : ℝ := (u₂ + 2 * u₁) / 3
    have hm₁0 : 0 ≤ m₁ := by dsimp [m₁]; linarith
    have hm₂0 : 0 ≤ m₂ := by dsimp [m₂]; linarith
    have hm₁₂ : m₁ < m₂ := by dsimp [m₁, m₂]; linarith
    have hu₂_m₁ : u₂ < m₁ := by dsimp [m₁]; linarith
    have hm₂_u₁ : m₂ < u₁ := by dsimp [m₂]; linarith
    have hφlt : φ m₁ < φ m₂ := hφ_mono hm₁0 hm₂0 hm₁₂
    have h₁ : v ≤ φ m₁ := by
      refine le_of_tendsto (hv.comp hb.tendsto_atTop) ?_
      filter_upwards [(tendsto_order.mp hu₂).2 m₁ hu₂_m₁] with n hn
      exact hφ_mono.monotoneOn (ht (b n)) hm₁0 hn.le
    have h₂ : φ m₂ ≤ v := by
      refine ge_of_tendsto (hv.comp ha.tendsto_atTop) ?_
      filter_upwards [(tendsto_order.mp hu₁).1 m₂ hm₂_u₁] with n hn
      exact hφ_mono.monotoneOn hm₂0 (ht (a n)) hn.le
    linarith
  obtain ⟨l, hl_mem, ψ₀, hψ₀, hlim₀⟩ := isCompact_Icc.tendsto_subseq fun k ↦ ⟨ht k, htR k⟩
  refine ⟨l, tendsto_of_subseq_tendsto fun ν hν ↦ ?_⟩
  obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
  obtain ⟨l', hl'_mem, τ, hτ, hlim'⟩ :=
    isCompact_Icc.tendsto_subseq (x := fun k ↦ t (ν (σ k))) fun k ↦ ⟨ht _, htR _⟩
  have heq : l' = l := le_antisymm
    (hle_lim (hνσ.comp hτ) hψ₀ hl'_mem.1 hl_mem.1 hlim' hlim₀)
    (hle_lim hψ₀ (hνσ.comp hτ) hl_mem.1 hl'_mem.1 hlim₀ hlim')
  exact ⟨fun k ↦ σ (τ k), heq ▸ hlim'⟩

private lemma stronglyMeasurable_of_forall_inner {Ω K : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [TopologicalSpace.SeparableSpace K]
    {g : Ω → K} (hg : ∀ v : K, Measurable (fun ω ↦ ⟪v, g ω⟫_ℝ)) :
    StronglyMeasurable g := by
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq K
  set U : ℕ → Submodule ℝ K := fun n ↦ Submodule.span ℝ (d '' Set.Iic n)
  have hU : Monotone U := fun _ _ hmn ↦
    Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hmn))
  have hfin : ∀ n, FiniteDimensional ℝ (U n) := fun n ↦
    FiniteDimensional.span_of_finite ℝ ((Set.finite_Iic n).image d)
  have hdense : ⊤ ≤ (⨆ n, U n).topologicalClosure := by
    intro x _
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe]
    refine closure_mono ?_ (hd x)
    rintro _ ⟨n, rfl⟩
    exact Submodule.mem_iSup_of_mem n (Submodule.subset_span ⟨n, Set.self_mem_Iic, rfl⟩)
  refine stronglyMeasurable_of_tendsto atTop (fun n ↦ ?_)
    (tendsto_pi_nhds.mpr fun ω ↦ Submodule.starProjection_tendsto_self U hU (g ω) hdense)
  let _ := hfin n
  set b := stdOrthonormalBasis ℝ (U n)
  have hsum : (fun ω ↦ ((U n).starProjection (g ω) : K)) =
      fun ω ↦ ∑ i, ⟪(b i : K), g ω⟫_ℝ • (b i : K) := by
    funext ω
    rw [Submodule.starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum, Submodule.coe_sum]
    simp only [Submodule.coe_smul]
  rw [hsum]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ (hg _).stronglyMeasurable.smul_const _

/-- Simultaneous `P`-almost-sure `S`-norm convergence over an arbitrary subset `F` of a separable
real Hilbert space `K`: if for each individual `z ∈ F`, `‖x_k(ω) - z‖_S` converges for `P`-a.e.
`ω`, then there exists a single measurable event `Ξ` with `P Ξ = 1` on which `‖x_k(ω) - z‖_S`
converges for every `z ∈ F`. -/
theorem ae_forall_tendsto_metricNorm_of_forall_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [TopologicalSpace.SeparableSpace K] {S : K →L[ℝ] K}
    (hS : IsStronglyPositiveSelfAdjoint S) {F : Set K} {x : ℕ → Ω → K}
    (hlim : ∀ z ∈ F, ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto (fun k ↦ metricNorm S (x k ω - z)) atTop (𝓝 l)) :
    ∃ Ξ : Set Ω, MeasurableSet Ξ ∧ P Ξ = 1 ∧
      ∀ ω ∈ Ξ, ∀ z ∈ F, ∃ l : ℝ, Tendsto (fun k ↦ metricNorm S (x k ω - z)) atTop (𝓝 l) := by
  have hF_sep : TopologicalSpace.IsSeparable F := TopologicalSpace.IsSeparable.of_separableSpace F
  have _ : TopologicalSpace.SeparableSpace F := hF_sep.separableSpace
  obtain ⟨S₀, hS₀_cnt, hS₀_dense⟩ := TopologicalSpace.exists_countable_dense F
  set D₀ : Set K := Subtype.val '' S₀
  have hD₀_sub : D₀ ⊆ F := Subtype.coe_image_subset F S₀
  have hD₀_cnt : D₀.Countable := hS₀_cnt.image Subtype.val
  have hF_cl : F ⊆ closure D₀ := fun z hz ↦
    (image_closure_subset_closure_image continuous_subtype_val)
      (Set.mem_image_of_mem Subtype.val (hS₀_dense ⟨z, hz⟩))
  have hAE : ∀ᵐ ω ∂P, ∀ z ∈ D₀,
      ∃ l : ℝ, Tendsto (fun k ↦ metricNorm S (x k ω - z)) atTop (𝓝 l) :=
    (ae_ball_iff hD₀_cnt).mpr fun z hz ↦ hlim z (hD₀_sub hz)
  obtain ⟨N₀, hN₀_sub, hN₀_meas, hPN₀⟩ := exists_measurable_superset_of_null (ae_iff.mp hAE)
  refine ⟨N₀ᶜ, hN₀_meas.compl, ?_, ?_⟩
  · rw [prob_compl_eq_one_sub hN₀_meas, hPN₀, tsub_zero]
  · intro ω hω z hz
    have hωD₀ : ∀ z' ∈ D₀, ∃ l : ℝ, Tendsto (fun k ↦ metricNorm S (x k ω - z')) atTop (𝓝 l) := by
      by_contra hnot
      exact hω (hN₀_sub hnot)
    obtain ⟨C₁, _, hC₁, _, hEqS⟩ := hS.norm_equiv
    have hcauchy : CauchySeq (fun k ↦ metricNorm S (x k ω - z)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨z', hz'D₀, hdist⟩ :=
        Metric.mem_closure_iff.mp (hF_cl hz) (ε / (3 * C₁)) (by positivity)
      have hz'_norm : metricNorm S (z' - z) < ε / 3 := by
        have h1 : metricNorm S (z' - z) ≤ C₁ * ‖z' - z‖ := (hEqS (z' - z)).2
        rw [← dist_eq_norm, dist_comm] at h1
        have h2 : C₁ * dist z z' < C₁ * (ε / (3 * C₁)) := mul_lt_mul_of_pos_left hdist hC₁
        have h3 : C₁ * (ε / (3 * C₁)) = ε / 3 := by field_simp [hC₁.ne']
        linarith
      obtain ⟨l', hl'⟩ := hωD₀ z' hz'D₀
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hl'.cauchySeq (ε / 3) (by positivity)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdiff : ∀ k,
          |metricNorm S (x k ω - z) - metricNorm S (x k ω - z')| ≤ metricNorm S (z' - z) := by
        intro k
        have hsub : (x k ω - z) - (x k ω - z') = z' - z := by abel
        simpa only [hsub] using abs_metricNorm_sub_metricNorm_le hS (x k ω - z) (x k ω - z')
      have hm_le := (hdiff m).trans_lt hz'_norm
      have hn_le := (hdiff n).trans_lt hz'_norm
      have hmn := hN m hm n hn
      rw [Real.dist_eq] at hmn ⊢
      exact abs_lt.mpr ⟨by linarith [abs_lt.mp hm_le, abs_lt.mp hn_le, abs_lt.mp hmn],
        by linarith [abs_lt.mp hm_le, abs_lt.mp hn_le, abs_lt.mp hmn]⟩
    exact cauchySeq_tendsto_of_complete hcauchy

/-- Stochastic `S`-metric Opial weak convergence theorem: if `K` is a separable real Hilbert space,
`F ⊆ K` is nonempty, each `x_k` is strongly measurable, `‖x_k(ω) - z‖_S` converges `P`-a.s. for
every `z ∈ F`, and `P`-a.s. every weak sequential cluster point of `{x_k(ω)}` belongs to `F`, then
there exists a Borel-measurable `F`-valued random variable `xBar : Ω → K` to which `{x_k}`
converges weakly `P`-almost surely. -/
theorem exists_measurable_weak_limit_of_ae_opial {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace K]
    [MeasurableSpace K] [BorelSpace K] {S : K →L[ℝ] K} (hS : IsStronglyPositiveSelfAdjoint S)
    {F : Set K} (hF_ne : F.Nonempty) {x : ℕ → Ω → K} (hx_meas : ∀ k, StronglyMeasurable (x k))
    (hlim : ∀ z ∈ F, ∀ᵐ ω ∂P, ∃ l : ℝ, Tendsto (fun k ↦ metricNorm S (x k ω - z)) atTop (𝓝 l))
    (hcluster : ∀ᵐ ω ∂P, ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ z : K,
      Tendsto (fun k ↦ toWeakSpace ℝ K (x (ψ k) ω)) atTop (𝓝 (toWeakSpace ℝ K z)) → z ∈ F) :
    ∃ xBar : Ω → K, Measurable xBar ∧ (∀ ω, xBar ω ∈ F) ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ toWeakSpace ℝ K (x k ω)) atTop (𝓝 (toWeakSpace ℝ K (xBar ω))) := by
  classical
  obtain ⟨Ξ₁, hΞ₁_meas, hPΞ₁, hΞ₁_lim⟩ := ae_forall_tendsto_metricNorm_of_forall_ae P hS hlim
  obtain ⟨N₂, hN₂_sub, hN₂_meas, hPN₂⟩ := exists_measurable_superset_of_null (ae_iff.mp hcluster)
  set Ξ₀ : Set Ω := Ξ₁ ∩ N₂ᶜ
  have hΞ₀_meas : MeasurableSet Ξ₀ := hΞ₁_meas.inter hN₂_meas.compl
  have hΞ₁_ae : ∀ᵐ ω ∂P, ω ∈ Ξ₁ := by
    rw [ae_iff]
    change P (Ξ₁ᶜ) = 0
    rw [prob_compl_eq_one_sub hΞ₁_meas, hPΞ₁, tsub_self]
  have hN₂_ae : ∀ᵐ ω ∂P, ω ∈ N₂ᶜ := by
    rw [ae_iff]
    change P (N₂ᶜᶜ) = 0
    rw [compl_compl]
    exact hPN₂
  have hopial : ∀ ω ∈ Ξ₀, ∃ z ∈ F,
      Tendsto (fun k ↦ toWeakSpace ℝ K (x k ω)) atTop (𝓝 (toWeakSpace ℝ K z)) := by
    rintro ω ⟨hω₁, hω₂⟩
    have hcl : ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ z : K,
        Tendsto (fun k ↦ toWeakSpace ℝ K (x (ψ k) ω)) atTop (𝓝 (toWeakSpace ℝ K z)) → z ∈ F := by
      by_contra hnot
      exact hω₂ (hN₂_sub hnot)
    exact opial_weak_convergence_metricNorm hS hF_ne (hΞ₁_lim ω hω₁) hcl
  obtain ⟨z₀, hz₀⟩ := hF_ne
  set xBar : Ω → K := fun ω ↦ if h : ω ∈ Ξ₀ then (hopial ω h).choose else z₀
  have hxBar_mem : ∀ ω, xBar ω ∈ F := fun ω ↦ by
    dsimp only [xBar]
    split_ifs with h
    · exact (hopial ω h).choose_spec.1
    · exact hz₀
  have hxBar_lim : ∀ ω ∈ Ξ₀,
      Tendsto (fun k ↦ toWeakSpace ℝ K (x k ω)) atTop (𝓝 (toWeakSpace ℝ K (xBar ω))) := by
    intro ω hω
    have heq : xBar ω = (hopial ω hω).choose := by dsimp only [xBar]; split_ifs; rfl
    exact heq ▸ (hopial ω hω).choose_spec.2
  have hxBar_sm : StronglyMeasurable xBar := by
    refine stronglyMeasurable_of_forall_inner fun v ↦ ?_
    refine measurable_of_tendsto_metrizable
      (f := fun k ω ↦ if ω ∈ Ξ₀ then ⟪v, x k ω⟫_ℝ else ⟪v, z₀⟫_ℝ) (fun k ↦ ?_)
      (tendsto_pi_nhds.mpr fun ω ↦ ?_)
    · exact Measurable.ite hΞ₀_meas
        ((stronglyMeasurable_const.inner (hx_meas k)).measurable) measurable_const
    · by_cases hω : ω ∈ Ξ₀
      · simp only [ite_eq_left_iff.mpr fun hnot ↦ (hnot hω).elim]
        exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp (hxBar_lim ω hω))
          (innerSL ℝ v)
      · have hdef : xBar ω = z₀ := dite_eq_right_iff.mpr fun h ↦ (hω h).elim
        simp only [ite_eq_right_iff.mpr fun h ↦ (hω h).elim, hdef]
        exact tendsto_const_nhds
  refine ⟨xBar, hxBar_sm.measurable, hxBar_mem, ?_⟩
  filter_upwards [hΞ₁_ae, hN₂_ae] with ω h₁ h₂
  exact hxBar_lim ω ⟨h₁, h₂⟩

/-- Helper constructing `IsAlmostSupermartingale` for `φ (metricNorm S (x_k - z))` from monotone
`φ` on `[0, ∞)` without requiring a separate measurability hypothesis on `φ`. -/
theorem isAlmostSupermartingale_phi_metricNorm {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {S : K →L[ℝ] K} {φ : ℝ → ℝ} (hφ_nonneg : ∀ t ≥ 0, 0 ≤ φ t)
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) {ℱ : Filtration ℕ mΩ} {x : ℕ → Ω → K}
    (hx_adapt : StronglyAdapted ℱ x) {β ζ ξ : ℕ → Ω → ℝ} (z : K)
    (hβ_adapt : StronglyAdapted ℱ β) (hζ_adapt : StronglyAdapted ℱ ζ)
    (hξ_adapt : StronglyAdapted ℱ ξ)
    (hint : ∀ k, Integrable (fun ω ↦ φ (metricNorm S (x k ω - z))) P)
    (hβ_nn : ∀ k, 0 ≤ᵐ[P] β k) (hζ_nn : ∀ k, 0 ≤ᵐ[P] ζ k) (hξ_nn : ∀ k, 0 ≤ᵐ[P] ξ k)
    (hcond : ∀ k, P[fun ω ↦ φ (metricNorm S (x (k + 1) ω - z)) | ℱ k] ≤ᵐ[P]
      fun ω ↦ (1 + β k ω) * φ (metricNorm S (x k ω - z)) - ζ k ω + ξ k ω) :
    IsAlmostSupermartingale (fun k ω ↦ φ (metricNorm S (x k ω - z))) β ζ ξ ℱ P := by
  have hφ_max_mono : Monotone (fun t : ℝ ↦ φ (max t 0)) := fun a b hab ↦
    hφ_mono.monotoneOn (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
  have hφ_meas : Measurable (fun t : ℝ ↦ φ (max t 0)) := hφ_max_mono.measurable
  have hV_adapt : StronglyAdapted ℱ (fun k ω ↦ φ (metricNorm S (x k ω - z))) := fun k ↦ by
    have hdist_sm : StronglyMeasurable[ℱ k] (fun ω ↦ metricNorm S (x k ω - z)) :=
      (continuous_metricNorm S).comp_stronglyMeasurable ((hx_adapt k).sub stronglyMeasurable_const)
    have heq : (fun ω ↦ φ (metricNorm S (x k ω - z))) =
        fun ω ↦ φ (max (metricNorm S (x k ω - z)) 0) :=
      funext fun ω ↦ congrArg φ (max_eq_left (metricNorm_nonneg S (x k ω - z))).symm
    change StronglyMeasurable[ℱ k] (fun ω ↦ φ (metricNorm S (x k ω - z)))
    rw [heq]
    exact (hφ_meas.comp hdist_sm.measurable).stronglyMeasurable
  rw [isAlmostSupermartingale_iff]
  exact ⟨hV_adapt, hβ_adapt, hζ_adapt, hξ_adapt, hint,
    fun k ↦ ae_of_all P fun ω ↦ hφ_nonneg _ (metricNorm_nonneg S (x k ω - z)),
    hβ_nn, hζ_nn, hξ_nn, hcond⟩

/-- `S`-metric Combettes–Pesquet Lemma 2.4(i) (`\label{Comettes}`, L328): almost-sure summability
of the dissipation sequence `ζ_k(z)` for every `z ∈ F`. -/
theorem combettes_pesquet_metricNorm_part_i {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] {S : K →L[ℝ] K} {F : Set K} {φ : ℝ → ℝ}
    {ℱ : Filtration ℕ mΩ} {x : ℕ → Ω → K} {β ζ ξ : K → ℕ → Ω → ℝ}
    (hRS : ∀ z ∈ F,
      IsAlmostSupermartingale (fun k ω ↦ φ (metricNorm S (x k ω - z))) (β z) (ζ z) (ξ z) ℱ P)
    (hβ_sum : ∀ z ∈ F, ∀ᵐ ω ∂P, Summable (fun k ↦ β z k ω))
    (hξ_sum : ∀ z ∈ F, ∀ᵐ ω ∂P, Summable (fun k ↦ ξ z k ω)) :
    ∀ z ∈ F, ∀ᵐ ω ∂P, Summable (fun k ↦ ζ z k ω) :=
  fun z hz ↦ ((hRS z hz).ae_summable_and_exists_tendsto (hβ_sum z hz) (hξ_sum z hz)).1

/-- `S`-metric Combettes–Pesquet Lemma 2.4(ii) (`\label{Comettes}`, L330): existence of a single
measurable event `Ξ` with `P Ξ = 1` on which `{‖x_k(ω) - z‖_S}` converges for every `z ∈ F`. -/
theorem combettes_pesquet_metricNorm_part_ii {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [TopologicalSpace.SeparableSpace K] {S : K →L[ℝ] K}
    (hS : IsStronglyPositiveSelfAdjoint S) {F : Set K} {φ : ℝ → ℝ}
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hφ_coercive : Tendsto φ atTop atTop)
    {ℱ : Filtration ℕ mΩ} {x : ℕ → Ω → K} {β ζ ξ : K → ℕ → Ω → ℝ}
    (hRS : ∀ z ∈ F,
      IsAlmostSupermartingale (fun k ω ↦ φ (metricNorm S (x k ω - z))) (β z) (ζ z) (ξ z) ℱ P)
    (hβ_sum : ∀ z ∈ F, ∀ᵐ ω ∂P, Summable (fun k ↦ β z k ω))
    (hξ_sum : ∀ z ∈ F, ∀ᵐ ω ∂P, Summable (fun k ↦ ξ z k ω)) :
    ∃ Ξ : Set Ω, MeasurableSet Ξ ∧ P Ξ = 1 ∧
      ∀ ω ∈ Ξ, ∀ z ∈ F, ∃ l : ℝ, Tendsto (fun k ↦ metricNorm S (x k ω - z)) atTop (𝓝 l) := by
  refine ae_forall_tendsto_metricNorm_of_forall_ae P hS fun z hz ↦ ?_
  filter_upwards [((hRS z hz).ae_summable_and_exists_tendsto (hβ_sum z hz) (hξ_sum z hz)).2]
    with ω ⟨v, _, hv⟩
  exact tendsto_of_nonneg_of_tendsto_strictMonoOn
    (fun k ↦ metricNorm_nonneg S (x k ω - z)) hφ_mono hφ_coercive hv

/-- `S`-metric Combettes–Pesquet Lemma 2.4(iii) (`\label{Comettes}`, L332): weak almost-sure
convergence of `{x_k}` to a measurable `F`-valued random variable when all weak sequential cluster
points lie in `F` almost surely. -/
theorem combettes_pesquet_metricNorm_part_iii {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace K]
    [MeasurableSpace K] [BorelSpace K] {S : K →L[ℝ] K} (hS : IsStronglyPositiveSelfAdjoint S)
    {F : Set K} (hF_ne : F.Nonempty) {φ : ℝ → ℝ}
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hφ_coercive : Tendsto φ atTop atTop)
    {ℱ : Filtration ℕ mΩ} {x : ℕ → Ω → K} (hx_adapt : StronglyAdapted ℱ x)
    {β ζ ξ : K → ℕ → Ω → ℝ}
    (hRS : ∀ z ∈ F,
      IsAlmostSupermartingale (fun k ω ↦ φ (metricNorm S (x k ω - z))) (β z) (ζ z) (ξ z) ℱ P)
    (hβ_sum : ∀ z ∈ F, ∀ᵐ ω ∂P, Summable (fun k ↦ β z k ω))
    (hξ_sum : ∀ z ∈ F, ∀ᵐ ω ∂P, Summable (fun k ↦ ξ z k ω))
    (hcluster : ∀ᵐ ω ∂P, ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ z : K,
      Tendsto (fun k ↦ toWeakSpace ℝ K (x (ψ k) ω)) atTop (𝓝 (toWeakSpace ℝ K z)) → z ∈ F) :
    ∃ xBar : Ω → K, Measurable xBar ∧ (∀ ω, xBar ω ∈ F) ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ toWeakSpace ℝ K (x k ω)) atTop (𝓝 (toWeakSpace ℝ K (xBar ω))) := by
  refine exists_measurable_weak_limit_of_ae_opial P hS hF_ne
    (fun k ↦ (hx_adapt k).mono (ℱ.le k)) (fun z hz ↦ ?_) hcluster
  filter_upwards [((hRS z hz).ae_summable_and_exists_tendsto (hβ_sum z hz) (hξ_sum z hz)).2]
    with ω ⟨v, _, hv⟩
  exact tendsto_of_nonneg_of_tendsto_strictMonoOn
    (fun k ↦ metricNorm_nonneg S (x k ω - z)) hφ_mono hφ_coercive hv

/-- Standard-norm Combettes–Pesquet Lemma 2.4(i) (`\label{Comettes}`, L328). -/
theorem combettes_pesquet_part_i {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {K : Type*} [NormedAddCommGroup K]
    {F : Set K} {φ : ℝ → ℝ}
    {ℱ : Filtration ℕ mΩ} {x : ℕ → Ω → K} {β ζ ξ : K → ℕ → Ω → ℝ}
    (hRS : ∀ z ∈ F, IsAlmostSupermartingale (fun k ω ↦ φ ‖x k ω - z‖) (β z) (ζ z) (ξ z) ℱ P)
    (hβ_sum : ∀ z ∈ F, ∀ᵐ ω ∂P, Summable (fun k ↦ β z k ω))
    (hξ_sum : ∀ z ∈ F, ∀ᵐ ω ∂P, Summable (fun k ↦ ξ z k ω)) :
    ∀ z ∈ F, ∀ᵐ ω ∂P, Summable (fun k ↦ ζ z k ω) :=
  fun z hz ↦ ((hRS z hz).ae_summable_and_exists_tendsto (hβ_sum z hz) (hξ_sum z hz)).1

/-- Standard-norm Combettes–Pesquet Lemma 2.4(ii) (`\label{Comettes}`, L330). -/
theorem combettes_pesquet_part_ii {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [TopologicalSpace.SeparableSpace K] {F : Set K} {φ : ℝ → ℝ}
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hφ_coercive : Tendsto φ atTop atTop)
    {ℱ : Filtration ℕ mΩ} {x : ℕ → Ω → K} {β ζ ξ : K → ℕ → Ω → ℝ}
    (hRS : ∀ z ∈ F, IsAlmostSupermartingale (fun k ω ↦ φ ‖x k ω - z‖) (β z) (ζ z) (ξ z) ℱ P)
    (hβ_sum : ∀ z ∈ F, ∀ᵐ ω ∂P, Summable (fun k ↦ β z k ω))
    (hξ_sum : ∀ z ∈ F, ∀ᵐ ω ∂P, Summable (fun k ↦ ξ z k ω)) :
    ∃ Ξ : Set Ω, MeasurableSet Ξ ∧ P Ξ = 1 ∧
      ∀ ω ∈ Ξ, ∀ z ∈ F, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k ω - z‖) atTop (𝓝 l) := by
  simpa only [metricNorm_id] using combettes_pesquet_metricNorm_part_ii P
    isStronglyPositiveSelfAdjoint_id hφ_mono hφ_coercive
    (by simpa only [metricNorm_id] using hRS) hβ_sum hξ_sum

/-- Standard-norm Combettes–Pesquet Lemma 2.4(iii) (`\label{Comettes}`, L332). -/
theorem combettes_pesquet_part_iii {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace K]
    [MeasurableSpace K] [BorelSpace K] {F : Set K} (hF_ne : F.Nonempty) {φ : ℝ → ℝ}
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hφ_coercive : Tendsto φ atTop atTop)
    {ℱ : Filtration ℕ mΩ} {x : ℕ → Ω → K} (hx_adapt : StronglyAdapted ℱ x)
    {β ζ ξ : K → ℕ → Ω → ℝ}
    (hRS : ∀ z ∈ F, IsAlmostSupermartingale (fun k ω ↦ φ ‖x k ω - z‖) (β z) (ζ z) (ξ z) ℱ P)
    (hβ_sum : ∀ z ∈ F, ∀ᵐ ω ∂P, Summable (fun k ↦ β z k ω))
    (hξ_sum : ∀ z ∈ F, ∀ᵐ ω ∂P, Summable (fun k ↦ ξ z k ω))
    (hcluster : ∀ᵐ ω ∂P, ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ z : K,
      Tendsto (fun k ↦ toWeakSpace ℝ K (x (ψ k) ω)) atTop (𝓝 (toWeakSpace ℝ K z)) → z ∈ F) :
    ∃ xBar : Ω → K, Measurable xBar ∧ (∀ ω, xBar ω ∈ F) ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ toWeakSpace ℝ K (x k ω)) atTop (𝓝 (toWeakSpace ℝ K (xBar ω))) :=
  combettes_pesquet_metricNorm_part_iii P isStronglyPositiveSelfAdjoint_id hF_ne hφ_mono
    hφ_coercive hx_adapt (by simpa only [metricNorm_id] using hRS) hβ_sum hξ_sum hcluster

/-- Combined Combettes–Pesquet stochastic quasi-Fejér lemma (`\label{Comettes}`, L321–333) wrt a
general filtration `ℱ` (generalizing away closedness of `F`). -/
theorem combettes_pesquet_quasi_fejer {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace K]
    [MeasurableSpace K] [BorelSpace K] {F : Set K} (hF_ne : F.Nonempty) {φ : ℝ → ℝ}
    (hφ_mono : StrictMonoOn φ (Set.Ici 0)) (hφ_coercive : Tendsto φ atTop atTop)
    {ℱ : Filtration ℕ mΩ} {x : ℕ → Ω → K} (hx_adapt : StronglyAdapted ℱ x)
    {β ζ ξ : K → ℕ → Ω → ℝ}
    (hRS : ∀ z ∈ F, IsAlmostSupermartingale (fun k ω ↦ φ ‖x k ω - z‖) (β z) (ζ z) (ξ z) ℱ P)
    (hβ_sum : ∀ z ∈ F, ∀ᵐ ω ∂P, Summable (fun k ↦ β z k ω))
    (hξ_sum : ∀ z ∈ F, ∀ᵐ ω ∂P, Summable (fun k ↦ ξ z k ω)) :
    (∀ z ∈ F, ∀ᵐ ω ∂P, Summable (fun k ↦ ζ z k ω)) ∧
      (∃ Ξ : Set Ω, MeasurableSet Ξ ∧ P Ξ = 1 ∧
        ∀ ω ∈ Ξ, ∀ z ∈ F, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k ω - z‖) atTop (𝓝 l)) ∧
      ((∀ᵐ ω ∂P, ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ z : K,
          Tendsto (fun k ↦ toWeakSpace ℝ K (x (ψ k) ω)) atTop (𝓝 (toWeakSpace ℝ K z)) → z ∈ F) →
        ∃ xBar : Ω → K, Measurable xBar ∧ (∀ ω, xBar ω ∈ F) ∧
          ∀ᵐ ω ∂P,
            Tendsto (fun k ↦ toWeakSpace ℝ K (x k ω)) atTop (𝓝 (toWeakSpace ℝ K (xBar ω)))) :=
  ⟨combettes_pesquet_part_i P hRS hβ_sum hξ_sum,
   combettes_pesquet_part_ii P hφ_mono hφ_coercive hRS hβ_sum hξ_sum,
   combettes_pesquet_part_iii P hF_ne hφ_mono hφ_coercive hx_adapt hRS hβ_sum hξ_sum⟩

/-- Combettes–Pesquet stochastic quasi-Fejér lemma (`\label{Comettes}`, L321–333) specialized to
the canonical natural filtration `χ_k = σ(x^0, ..., x^k)` (`Filtration.natural x hx_meas`). -/
theorem combettes_pesquet_quasi_fejer_natural {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace K]
    [MeasurableSpace K] [BorelSpace K] {F : Set K} (hF_ne : F.Nonempty) {φ : ℝ → ℝ}
    (hφ_nonneg : ∀ t ≥ 0, 0 ≤ φ t) (hφ_mono : StrictMonoOn φ (Set.Ici 0))
    (hφ_coercive : Tendsto φ atTop atTop) {x : ℕ → Ω → K}
    (hx_meas : ∀ k, StronglyMeasurable (x k)) {β ζ ξ : K → ℕ → Ω → ℝ}
    (hβ_adapt : ∀ z ∈ F, StronglyAdapted (Filtration.natural x hx_meas) (β z))
    (hζ_adapt : ∀ z ∈ F, StronglyAdapted (Filtration.natural x hx_meas) (ζ z))
    (hξ_adapt : ∀ z ∈ F, StronglyAdapted (Filtration.natural x hx_meas) (ξ z))
    (hint : ∀ z ∈ F, ∀ k, Integrable (fun ω ↦ φ ‖x k ω - z‖) P)
    (hβ_nn : ∀ z ∈ F, ∀ k, 0 ≤ᵐ[P] β z k) (hζ_nn : ∀ z ∈ F, ∀ k, 0 ≤ᵐ[P] ζ z k)
    (hξ_nn : ∀ z ∈ F, ∀ k, 0 ≤ᵐ[P] ξ z k)
    (hcond : ∀ z ∈ F, ∀ k,
      P[fun ω ↦ φ ‖x (k + 1) ω - z‖ | Filtration.natural x hx_meas k] ≤ᵐ[P]
        fun ω ↦ (1 + β z k ω) * φ ‖x k ω - z‖ - ζ z k ω + ξ z k ω)
    (hβ_sum : ∀ z ∈ F, ∀ᵐ ω ∂P, Summable (fun k ↦ β z k ω))
    (hξ_sum : ∀ z ∈ F, ∀ᵐ ω ∂P, Summable (fun k ↦ ξ z k ω)) :
    (∀ z ∈ F, ∀ᵐ ω ∂P, Summable (fun k ↦ ζ z k ω)) ∧
      (∃ Ξ : Set Ω, MeasurableSet Ξ ∧ P Ξ = 1 ∧
        ∀ ω ∈ Ξ, ∀ z ∈ F, ∃ l : ℝ, Tendsto (fun k ↦ ‖x k ω - z‖) atTop (𝓝 l)) ∧
      ((∀ᵐ ω ∂P, ∀ (ψ : ℕ → ℕ), StrictMono ψ → ∀ z : K,
          Tendsto (fun k ↦ toWeakSpace ℝ K (x (ψ k) ω)) atTop (𝓝 (toWeakSpace ℝ K z)) → z ∈ F) →
        ∃ xBar : Ω → K, Measurable xBar ∧ (∀ ω, xBar ω ∈ F) ∧
          ∀ᵐ ω ∂P,
            Tendsto (fun k ↦ toWeakSpace ℝ K (x k ω)) atTop (𝓝 (toWeakSpace ℝ K (xBar ω)))) := by
  have hx_adapt : StronglyAdapted (Filtration.natural x hx_meas) x :=
    Filtration.stronglyAdapted_natural hx_meas
  refine combettes_pesquet_quasi_fejer P hF_ne hφ_mono hφ_coercive hx_adapt (fun z hz ↦ ?_)
    hβ_sum hξ_sum
  simpa only [metricNorm_id] using
    isAlmostSupermartingale_phi_metricNorm (S := ContinuousLinearMap.id ℝ K) hφ_nonneg hφ_mono
      hx_adapt z (hβ_adapt z hz) (hζ_adapt z hz) (hξ_adapt z hz)
      (by simpa only [metricNorm_id] using hint z hz)
      (hβ_nn z hz) (hζ_nn z hz) (hξ_nn z hz)
      (by simpa only [metricNorm_id] using hcond z hz)

end CombettesPesquetQuasiFejer

/-! ### Finite-Sum Monotone Inclusion and Variance-Reduced Sampling Oracles (Remark 4.1) -/

section FiniteSumAndSamplingOracles

/-- Structured finite-sum three-operator inclusion `A + (∑_{i=1}^N B_i) + C` (Section 4, eq.
`\eqref{PROB2}`, L649). -/
def finiteSumThreeOp {H : Type*} [AddCommMonoid H] {N : ℕ}
    (A : H → Set H) (B_i : Fin N → H → H) (C : H → H) : H → Set H :=
  threeOpSum A (fun x ↦ ∑ i : Fin N, B_i i x) C

/-- Definitional unfolding of `finiteSumThreeOp`. -/
theorem finiteSumThreeOp_def {H : Type*} [AddCommMonoid H] {N : ℕ}
    (A : H → Set H) (B_i : Fin N → H → H) (C : H → H) :
    finiteSumThreeOp A B_i C = threeOpSum A (fun x ↦ ∑ i : Fin N, B_i i x) C := by
  rfl

/-- Membership characterization for `finiteSumThreeOp`. -/
@[simp] theorem mem_finiteSumThreeOp_iff {H : Type*} [AddCommGroup H] {N : ℕ}
    {A : H → Set H} {B_i : Fin N → H → H} {C : H → H} {x w : H} :
    w ∈ finiteSumThreeOp A B_i C x ↔ w - ((∑ i : Fin N, B_i i x) + C x) ∈ A x :=
  mem_threeOpSum_iff

/-- Zero-set membership for `finiteSumThreeOp` (eq. `\eqref{PROB2}`, L649):
`x ∈ zer(A + ∑ B_i + C) ↔ -((∑ i, B_i i x) + C x) ∈ A x`. -/
theorem mem_zeroSet_finiteSumThreeOp_iff {H : Type*} [AddCommGroup H] {N : ℕ}
    {A : H → Set H} {B_i : Fin N → H → H} {C : H → H} {x : H} :
    x ∈ zeroSet (finiteSumThreeOp A B_i C) ↔ -((∑ i : Fin N, B_i i x) + C x) ∈ A x :=
  mem_zeroSet_threeOpSum_iff

/-- Monotonicity of `x ↦ ∑ i : Fin N, B_i i x` when each `B_i i` is monotone. -/
theorem isMonotoneOperator_finSum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : ℕ} {B_i : Fin N → H → H} (hmono : ∀ i : Fin N, IsMonotoneOperator (B_i i)) :
    IsMonotoneOperator (fun x ↦ ∑ i : Fin N, B_i i x) := by
  intro x y
  change 0 ≤ ⟪(∑ i : Fin N, B_i i x) - ∑ i : Fin N, B_i i y, x - y⟫_ℝ
  rw [← Finset.sum_sub_distrib, sum_inner]
  exact Finset.sum_nonneg fun i _ ↦ hmono i x y

/-- Discrete importance-weighted stochastic oracle `B_ξ(x) := (q_i)⁻¹ • B_i(x)` on `Fin N`
(Remark 4.1, L681–687). -/
noncomputable def discreteSamplingOracle {H : Type*} [SMul ℝ H] {N : ℕ}
    (q : Fin N → ℝ) (B_i : Fin N → H → H) (i : Fin N) (x : H) : H :=
  (q i)⁻¹ • B_i i x

/-- Definitional unfolding of `discreteSamplingOracle`. -/
theorem discreteSamplingOracle_def {H : Type*} [SMul ℝ H] {N : ℕ}
    (q : Fin N → ℝ) (B_i : Fin N → H → H) (i : Fin N) (x : H) :
    discreteSamplingOracle q B_i i x = (q i)⁻¹ • B_i i x := by
  rfl

@[simp] theorem discreteSamplingOracle_apply {H : Type*} [SMul ℝ H] {N : ℕ}
    (q : Fin N → ℝ) (B_i : Fin N → H → H) (i : Fin N) (x : H) :
    discreteSamplingOracle q B_i i x = (q i)⁻¹ • B_i i x := by
  rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Unbiasedness of `discreteSamplingOracle` under positive probability weights `q_i > 0`:
`∑ i, q_i • B_ξ(i, x) = ∑ i, B_i(x)`. -/
theorem discreteSamplingOracle_unbiased {N : ℕ} {q : Fin N → ℝ} (hq : ∀ i, 0 < q i)
    (B_i : Fin N → H → H) (x : H) :
    ∑ i : Fin N, q i • discreteSamplingOracle q B_i i x = ∑ i : Fin N, B_i i x := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [discreteSamplingOracle_apply, smul_smul, mul_inv_cancel₀ (hq i).ne', one_smul]

/-- General expected squared `S⁻¹`-norm Lipschitz bound for `discreteSamplingOracle`:
`∑ i, q_i * ‖(q_i)⁻¹ B_i u - (q_i)⁻¹ B_i v‖_{S⁻¹}^2 ≤ (∑ i, L_i^2 / q_i) * ‖u - v‖_S^2`. -/
theorem discreteSamplingOracle_expected_lip_sq_le [CompleteSpace H] {S : H →L[ℝ] H} {N : ℕ}
    {q L_i : Fin N → ℝ} (hq : ∀ i, 0 < q i) {B_i : Fin N → H → H}
    (hLip : ∀ i : Fin N, IsMetricLipschitz S (L_i i) (B_i i)) (u v : H) :
    ∑ i : Fin N,
        q i * metricNorm (metricInv S)
          (discreteSamplingOracle q B_i i u - discreteSamplingOracle q B_i i v) ^ 2 ≤
      (∑ i : Fin N, (L_i i) ^ 2 / q i) * metricNorm S (u - v) ^ 2 := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hqi : 0 < q i := hq i
  have hsub : discreteSamplingOracle q B_i i u - discreteSamplingOracle q B_i i v =
      (q i)⁻¹ • (B_i i u - B_i i v) := by
    rw [discreteSamplingOracle_apply, discreteSamplingOracle_apply, smul_sub]
  rw [hsub, metricNorm_smul, abs_of_pos (inv_pos.mpr hqi)]
  have hbd : metricNorm (metricInv S) (B_i i u - B_i i v) ^ 2 ≤
      (L_i i) ^ 2 * metricNorm S (u - v) ^ 2 := by
    have h1 := (hLip i).bound u v
    have h2 : 0 ≤ metricNorm (metricInv S) (B_i i u - B_i i v) := metricNorm_nonneg _ _
    have h3 : 0 ≤ L_i i * metricNorm S (u - v) :=
      mul_nonneg (hLip i).nonneg (metricNorm_nonneg _ _)
    nlinarith
  calc
    q i * ((q i)⁻¹ * metricNorm (metricInv S) (B_i i u - B_i i v)) ^ 2
        = (q i)⁻¹ * metricNorm (metricInv S) (B_i i u - B_i i v) ^ 2 := by
          field_simp [hqi.ne']
    _ ≤ (q i)⁻¹ * ((L_i i) ^ 2 * metricNorm S (u - v) ^ 2) :=
        mul_le_mul_of_nonneg_left hbd (inv_nonneg.mpr hqi.le)
    _ = (L_i i) ^ 2 / q i * metricNorm S (u - v) ^ 2 := by ring

/-- Uniform sampling weights `q_i = 1 / N` on `Fin N` (Remark 4.1(i), L684). -/
noncomputable def uniformSamplingWeights (N : ℕ) : Fin N → ℝ :=
  fun _ ↦ (N : ℝ)⁻¹

/-- Definitional unfolding of `uniformSamplingWeights`. -/
theorem uniformSamplingWeights_def (N : ℕ) :
    uniformSamplingWeights N = fun _ ↦ (N : ℝ)⁻¹ := by
  rfl

@[simp] theorem uniformSamplingWeights_apply (N : ℕ) (i : Fin N) :
    uniformSamplingWeights N i = (N : ℝ)⁻¹ := by
  rfl

/-- Stochastic Lipschitz constant `θ = √(N ∑_{i=1}^N L_i^2)` for uniform sampling
(Remark 4.1(i), L684). -/
noncomputable def uniformSamplingLip {N : ℕ} (L_i : Fin N → ℝ) : ℝ :=
  Real.sqrt ((N : ℝ) * ∑ i : Fin N, (L_i i) ^ 2)

/-- Definitional unfolding of `uniformSamplingLip`. -/
theorem uniformSamplingLip_def {N : ℕ} (L_i : Fin N → ℝ) :
    uniformSamplingLip L_i = Real.sqrt ((N : ℝ) * ∑ i : Fin N, (L_i i) ^ 2) := by
  rfl

/-- Remark 4.1(i) (L684): under uniform sampling `q_i = 1 / N` (`N > 0`), `B_ξ(i, x) = N • B_i(x)`
is a valid unbiased stochastic oracle with expected Lipschitz constant `θ = √(N ∑_{i=1}^N L_i^2)`.
-/
theorem remark_4_1_i_uniform_sampling [CompleteSpace H] {S : H →L[ℝ] H} {N : ℕ} (hN : 0 < N)
    {L_i : Fin N → ℝ} {B_i : Fin N → H → H}
    (hLip : ∀ i : Fin N, IsMetricLipschitz S (L_i i) (B_i i)) :
    (∀ i : Fin N, 0 < uniformSamplingWeights N i) ∧
      (∑ i : Fin N, uniformSamplingWeights N i = 1) ∧
      (∀ (i : Fin N) (x : H),
        discreteSamplingOracle (uniformSamplingWeights N) B_i i x = (N : ℝ) • B_i i x) ∧
      (∀ x : H, ∑ i : Fin N,
        uniformSamplingWeights N i • discreteSamplingOracle (uniformSamplingWeights N) B_i i x =
          ∑ i : Fin N, B_i i x) ∧
      ∀ u v : H, ∑ i : Fin N,
        uniformSamplingWeights N i * metricNorm (metricInv S)
          (discreteSamplingOracle (uniformSamplingWeights N) B_i i u -
            discreteSamplingOracle (uniformSamplingWeights N) B_i i v) ^ 2 ≤
        uniformSamplingLip L_i ^ 2 * metricNorm S (u - v) ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hq_pos : ∀ i : Fin N, 0 < uniformSamplingWeights N i := fun _ ↦ inv_pos.mpr hN_pos
  refine ⟨hq_pos, ?_, ?_, discreteSamplingOracle_unbiased hq_pos B_i, fun u v ↦ ?_⟩
  · simp [Finset.sum_const, mul_inv_cancel₀ hN_pos.ne']
  · intro i x
    simp
  · refine (discreteSamplingOracle_expected_lip_sq_le hq_pos hLip u v).trans_eq ?_
    have hnn : 0 ≤ (N : ℝ) * ∑ i : Fin N, (L_i i) ^ 2 :=
      mul_nonneg hN_pos.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    rw [uniformSamplingLip_def, Real.sq_sqrt hnn, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [uniformSamplingWeights_apply, div_inv_eq_mul, mul_comm]

/-- Importance sampling weights `q_i = L_i / ∑_{j=1}^N L_j` on `Fin N` (Remark 4.1(ii), L685). -/
noncomputable def importanceSamplingWeights {N : ℕ} (L_i : Fin N → ℝ) (i : Fin N) : ℝ :=
  L_i i / ∑ j : Fin N, L_i j

/-- Definitional unfolding of `importanceSamplingWeights`. -/
theorem importanceSamplingWeights_def {N : ℕ} (L_i : Fin N → ℝ) (i : Fin N) :
    importanceSamplingWeights L_i i = L_i i / ∑ j : Fin N, L_i j := by
  rfl

@[simp] theorem importanceSamplingWeights_apply {N : ℕ} (L_i : Fin N → ℝ) (i : Fin N) :
    importanceSamplingWeights L_i i = L_i i / ∑ j : Fin N, L_i j := by
  rfl

/-- Stochastic Lipschitz constant `θ = ∑_{i=1}^N L_i` for importance sampling
(Remark 4.1(ii), L685). -/
def importanceSamplingLip {N : ℕ} (L_i : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, L_i i

/-- Definitional unfolding of `importanceSamplingLip`. -/
theorem importanceSamplingLip_def {N : ℕ} (L_i : Fin N → ℝ) :
    importanceSamplingLip L_i = ∑ i : Fin N, L_i i := by
  rfl

/-- Remark 4.1(ii) (L685): when `0 < N` and `L_i > 0` for all `i`, importance sampling
`q_i = L_i / ∑_j L_j` yields a valid unbiased stochastic oracle with expected Lipschitz constant
`θ = ∑_{i=1}^N L_i ≤ √(N ∑_{i=1}^N L_i^2)`. -/
theorem remark_4_1_ii_importance_sampling [CompleteSpace H] {S : H →L[ℝ] H} {N : ℕ} (hN : 0 < N)
    {L_i : Fin N → ℝ} (hL_pos : ∀ i : Fin N, 0 < L_i i) {B_i : Fin N → H → H}
    (hLip : ∀ i : Fin N, IsMetricLipschitz S (L_i i) (B_i i)) :
    (∀ i : Fin N, 0 < importanceSamplingWeights L_i i) ∧
      (∑ i : Fin N, importanceSamplingWeights L_i i = 1) ∧
      (∀ x : H, ∑ i : Fin N,
        importanceSamplingWeights L_i i •
          discreteSamplingOracle (importanceSamplingWeights L_i) B_i i x =
          ∑ i : Fin N, B_i i x) ∧
      (∀ u v : H, ∑ i : Fin N,
        importanceSamplingWeights L_i i * metricNorm (metricInv S)
          (discreteSamplingOracle (importanceSamplingWeights L_i) B_i i u -
            discreteSamplingOracle (importanceSamplingWeights L_i) B_i i v) ^ 2 ≤
        importanceSamplingLip L_i ^ 2 * metricNorm S (u - v) ^ 2) ∧
      importanceSamplingLip L_i ≤ uniformSamplingLip L_i := by
  have hsum_pos : 0 < ∑ j : Fin N, L_i j :=
    Finset.sum_pos (fun j _ ↦ hL_pos j) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hq_pos : ∀ i : Fin N, 0 < importanceSamplingWeights L_i i :=
    fun i ↦ div_pos (hL_pos i) hsum_pos
  refine ⟨hq_pos, ?_, discreteSamplingOracle_unbiased hq_pos B_i, fun u v ↦ ?_, ?_⟩
  · simp only [importanceSamplingWeights_apply, ← Finset.sum_div]
    exact div_self hsum_pos.ne'
  · refine (discreteSamplingOracle_expected_lip_sq_le hq_pos hLip u v).trans_eq ?_
    rw [importanceSamplingLip_def]
    congr 1
    calc
      ∑ i : Fin N, (L_i i) ^ 2 / importanceSamplingWeights L_i i
          = ∑ i : Fin N, L_i i * ∑ j : Fin N, L_i j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hLi : L_i i ≠ 0 := (hL_pos i).ne'
            rw [importanceSamplingWeights_apply]
            field_simp [hLi, hsum_pos.ne']
      _ = (∑ i : Fin N, L_i i) ^ 2 := by rw [← Finset.sum_mul, sq]
  · rw [importanceSamplingLip_def, uniformSamplingLip_def]
    refine Real.le_sqrt_of_sq_le ?_
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N)) (fun _ ↦ (1 : ℝ)) L_i
    simpa [Finset.sum_const, Nat.cast_pos.mpr hN] using hcs

end FiniteSumAndSamplingOracles

/-! ### Algorithm 4.1, Assumption 4.1, Regularity, and Stochastic Lyapunov Function -/

section StochasticAlgorithmAndSetup

/-- Recursive pathwise state `(x_k(ω), ω_k(ω), u_k(ω))` of Algorithm 4.1 (`\label{algorithm5}`,
eqs. (665)–(675), L654–680). -/
noncomputable def stochNFBHFState {Ω Ξ_idx H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H)
    (B_ξ : Ξ_idx → H → H) (M : ℕ → H → H) (γ lam : ℝ) (ξ : ℕ → Ω → Ξ_idx)
    (δ : ℕ → Ω → Bool) (x₀ w₀ u₀ : H) : ℕ → Ω → H × H × H
  | 0, _ => (x₀, w₀, u₀)
  | k + 1, ω =>
    let st := stochNFBHFState S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω
    let xk := st.1
    let wk := st.2.1
    let uk := st.2.2
    let xBark := lam • xk + (1 - lam) • wk
    let yk := warpedResolvent (M k) A (M k xBark - (B wk + C wk) + γ⁻¹ • uk)
    let uk1 := (γ • M k yk - S yk) - (γ • M k xBark - S xBark)
    let xk1 := yk - γ • metricInv S (B_ξ (ξ k ω) yk) + γ • metricInv S (B_ξ (ξ k ω) wk)
    let wk1 := if δ k ω then xk1 else wk
    (xk1, wk1, uk1)

/-- Definitional initial clause of `stochNFBHFState`. -/
theorem stochNFBHFState_def_zero {Ω Ξ_idx H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H)
    (B_ξ : Ξ_idx → H → H) (M : ℕ → H → H) (γ lam : ℝ) (ξ : ℕ → Ω → Ξ_idx)
    (δ : ℕ → Ω → Bool) (x₀ w₀ u₀ : H) (ω : Ω) :
    stochNFBHFState S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ 0 ω = (x₀, w₀, u₀) := by
  rfl

variable {Ω Ξ_idx H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Primal sequence `x_k` generated by Algorithm 4.1 (`\label{algorithm5}`, L669). -/
noncomputable def stochX (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H) (B_ξ : Ξ_idx → H → H)
    (M : ℕ → H → H) (γ lam : ℝ) (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool)
    (x₀ w₀ u₀ : H) (k : ℕ) (ω : Ω) : H :=
  (stochNFBHFState S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω).1

/-- Definitional unfolding of `stochX`. -/
theorem stochX_def (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H) (B_ξ : Ξ_idx → H → H)
    (M : ℕ → H → H) (γ lam : ℝ) (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool)
    (x₀ w₀ u₀ : H) (k : ℕ) (ω : Ω) :
    stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω =
      (stochNFBHFState S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω).1 := by
  rfl

/-- Anchor/reference sequence `ω_k` generated by Algorithm 4.1 (`\label{algorithm5}`, L670). -/
noncomputable def stochW (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H) (B_ξ : Ξ_idx → H → H)
    (M : ℕ → H → H) (γ lam : ℝ) (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool)
    (x₀ w₀ u₀ : H) (k : ℕ) (ω : Ω) : H :=
  (stochNFBHFState S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω).2.1

/-- Definitional unfolding of `stochW`. -/
theorem stochW_def (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H) (B_ξ : Ξ_idx → H → H)
    (M : ℕ → H → H) (γ lam : ℝ) (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool)
    (x₀ w₀ u₀ : H) (k : ℕ) (ω : Ω) :
    stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω =
      (stochNFBHFState S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω).2.1 := by
  rfl

/-- Momentum sequence `u_k` generated by Algorithm 4.1 (`\label{algorithm5}`, L667). -/
noncomputable def stochU (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H) (B_ξ : Ξ_idx → H → H)
    (M : ℕ → H → H) (γ lam : ℝ) (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool)
    (x₀ w₀ u₀ : H) (k : ℕ) (ω : Ω) : H :=
  (stochNFBHFState S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω).2.2

/-- Definitional unfolding of `stochU`. -/
theorem stochU_def (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H) (B_ξ : Ξ_idx → H → H)
    (M : ℕ → H → H) (γ lam : ℝ) (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool)
    (x₀ w₀ u₀ : H) (k : ℕ) (ω : Ω) :
    stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω =
      (stochNFBHFState S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω).2.2 := by
  rfl

/-- Convex combination iterate `x̄_k = λ x_k + (1 - λ) ω_k` in Algorithm 4.1 (L665). -/
noncomputable def stochXBar (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H) (B_ξ : Ξ_idx → H → H)
    (M : ℕ → H → H) (γ lam : ℝ) (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool)
    (x₀ w₀ u₀ : H) (k : ℕ) (ω : Ω) : H :=
  lam • stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω +
    (1 - lam) • stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω

/-- Definitional unfolding of `stochXBar`. -/
theorem stochXBar_def (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H) (B_ξ : Ξ_idx → H → H)
    (M : ℕ → H → H) (γ lam : ℝ) (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool)
    (x₀ w₀ u₀ : H) (k : ℕ) (ω : Ω) :
    stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω =
      lam • stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω +
        (1 - lam) • stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω := by
  rfl

/-- Warped-resolvent iterate `y_k = (M_k + A)⁻¹(M_k x̄_k - (B + C) ω_k + γ⁻¹ u_k)` in Algorithm 4.1
(L666). -/
noncomputable def stochY (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H) (B_ξ : Ξ_idx → H → H)
    (M : ℕ → H → H) (γ lam : ℝ) (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool)
    (x₀ w₀ u₀ : H) (k : ℕ) (ω : Ω) : H :=
  warpedResolvent (M k) A
    (M k (stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) -
      (B (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) +
        C (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) +
      γ⁻¹ • stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)

/-- Definitional unfolding of `stochY`. -/
theorem stochY_def (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H) (B_ξ : Ξ_idx → H → H)
    (M : ℕ → H → H) (γ lam : ℝ) (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool)
    (x₀ w₀ u₀ : H) (k : ℕ) (ω : Ω) :
    stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω =
      warpedResolvent (M k) A
        (M k (stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) -
          (B (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) +
            C (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) +
          γ⁻¹ • stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) := by
  rfl

@[simp] theorem stochX_zero (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H) (B_ξ : Ξ_idx → H → H)
    (M : ℕ → H → H) (γ lam : ℝ) (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool)
    (x₀ w₀ u₀ : H) (ω : Ω) :
    stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ 0 ω = x₀ := by rfl

@[simp] theorem stochW_zero (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H) (B_ξ : Ξ_idx → H → H)
    (M : ℕ → H → H) (γ lam : ℝ) (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool)
    (x₀ w₀ u₀ : H) (ω : Ω) :
    stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ 0 ω = w₀ := by rfl

@[simp] theorem stochU_zero (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H) (B_ξ : Ξ_idx → H → H)
    (M : ℕ → H → H) (γ lam : ℝ) (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool)
    (x₀ w₀ u₀ : H) (ω : Ω) :
    stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ 0 ω = u₀ := by rfl

@[simp] theorem stochXBar_zero (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H) (B_ξ : Ξ_idx → H → H)
    (M : ℕ → H → H) (γ lam : ℝ) (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool)
    (x₀ w₀ u₀ : H) (ω : Ω) :
    stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ 0 ω = lam • x₀ + (1 - lam) • w₀ := by rfl

/-- Step equation for `u_{k+1}` in Algorithm 4.1 (L667). -/
@[simp] theorem stochU_succ (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H) (B_ξ : Ξ_idx → H → H)
    (M : ℕ → H → H) (γ lam : ℝ) (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool)
    (x₀ w₀ u₀ : H) (k : ℕ) (ω : Ω) :
    stochU S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω =
      (γ • M k (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) -
        S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) -
      (γ • M k (stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) -
        S (stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) := by rfl

/-- Step equation for `x_{k+1}` in Algorithm 4.1 (L669). -/
@[simp] theorem stochX_succ (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H) (B_ξ : Ξ_idx → H → H)
    (M : ℕ → H → H) (γ lam : ℝ) (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool)
    (x₀ w₀ u₀ : H) (k : ℕ) (ω : Ω) :
    stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω =
      stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
        γ • metricInv S (B_ξ (ξ k ω) (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) +
        γ • metricInv S (B_ξ (ξ k ω) (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) := by rfl

/-- Step equation for `ω_{k+1}` in Algorithm 4.1 (L670–674). -/
theorem stochW_succ (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H) (B_ξ : Ξ_idx → H → H)
    (M : ℕ → H → H) (γ lam : ℝ) (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool)
    (x₀ w₀ u₀ : H) (k : ℕ) (ω : Ω) :
    stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω =
      if δ k ω then stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω
      else stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω := by rfl

/-- Convex decomposition `y_k - x̄_k = λ (y_k - x_k) + (1 - λ) (y_k - ω_k)` (eq. (35), L861). -/
theorem stochY_sub_stochXBar (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H) (B_ξ : Ξ_idx → H → H)
    (M : ℕ → H → H) (γ lam : ℝ) (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool)
    (x₀ w₀ u₀ : H) (k : ℕ) (ω : Ω) :
    stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
        stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω =
      lam • (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
          stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) +
        (1 - lam) • (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
          stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) := by
  rw [stochXBar_def]
  simp only [smul_sub, sub_smul, one_smul]
  abel

/-- Convexity bound `‖y_k - x̄_k‖_S^2 ≤ λ ‖y_k - x_k‖_S^2 + (1 - λ) ‖y_k - ω_k‖_S^2` for
`λ ∈ [0, 1]` (eq. (35), L862, and eq. (47), L1027). -/
theorem metricNorm_stochY_sub_stochXBar_sq_le {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) (A : H → Set H) (B C : H → H) (B_ξ : Ξ_idx → H → H)
    (M : ℕ → H → H) (γ : ℝ) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool) (x₀ w₀ u₀ : H) (k : ℕ) (ω : Ω) :
    metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
        stochXBar S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 ≤
      lam * metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
          stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 +
        (1 - lam) * metricNorm S (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω -
          stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 := by
  rw [stochY_sub_stochXBar]
  exact hS.metricNorm_combo_sq_le h0 h1 _ _

/-- Squared `S`-norm identity `‖x_{k+1} - y_k‖_S^2 = γ^2 ‖B_{ξ_k} y_k - B_{ξ_k} ω_k‖_{S⁻¹}^2`
(used in eq. (30), L820, and eq. (40), L961). -/
theorem metricNorm_stochX_succ_sub_stochY_sq {S : H →L[ℝ] H}
    (hS : IsStronglyPositiveSelfAdjoint S) (A : H → Set H) (B C : H → H) (B_ξ : Ξ_idx → H → H)
    (M : ℕ → H → H) (γ lam : ℝ) (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool)
    (x₀ w₀ u₀ : H) (k : ℕ) (ω : Ω) :
    metricNorm S (stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω -
        stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) ^ 2 =
      γ ^ 2 * metricNorm (metricInv S)
        (B_ξ (ξ k ω) (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) -
          B_ξ (ξ k ω) (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω)) ^ 2 := by
  have hdiff : stochX S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ (k + 1) ω -
      stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω =
      -(γ • metricInv S (B_ξ (ξ k ω) (stochY S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω) -
          B_ξ (ξ k ω) (stochW S A B C B_ξ M γ lam ξ δ x₀ w₀ u₀ k ω))) := by
    rw [stochX_succ, map_sub, smul_sub]
    abel
  rw [hdiff, metricNorm_neg, metricNorm_smul, metricNorm_apply_metricInv hS, mul_pow, sq_abs]

/-- Assumption 4.1 (`\label{assumption2}`, L695–708) coupled with the filtration and conditional
sampling laws of Algorithm 4.1 (`\label{algorithm5}`, L661–693). -/
structure StochAssumption4_1 {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ ℱ_half : Filtration ℕ mΩ) (S : H →L[ℝ] H) (A : H → Set H) (B C : H → H)
    (B_ξ : Ξ_idx → H → H) (M : ℕ → H → H) (LSeq : ℕ → ℝ) (θ β γ p : ℝ)
    (ξ : ℕ → Ω → Ξ_idx) (δ : ℕ → Ω → Bool) : Prop where
  /-- `S ∈ 𝒫(ℋ)` (Assumption 4.1(iii)). -/
  mem_P : IsStronglyPositiveSelfAdjoint S
  /-- (i) `A : H → 2^H` is maximally monotone. -/
  maximalMonotone_A : IsMaximalMonotone A
  /-- Monotonicity of `B : H → H` (Section 4 intro L651, eq. (29) L815, Theorem 4.1 L914). -/
  monotone_B : IsMonotoneOperator B
  /-- (ii) Positivity `θ > 0` of the stochastic oracle Lipschitz modulus. -/
  θ_pos : 0 < θ
  /-- (iii) `C : H → H` is `β⁻¹`-cocoercive with respect to `S` (`β > 0`). -/
  cocoercive_C : IsMetricCocoercive S β C
  /-- (iv) `Ω* = zer(A + B + C)` is nonempty. -/
  nonempty_sol : (zeroSet (threeOpSum A B C)).Nonempty
  /-- (v) `γ M_k - S` is `L_k`-Lipschitz continuous with respect to `S` for all `k ∈ ℕ`. -/
  lipschitz_kernel : ∀ k : ℕ, IsMetricLipschitz S (LSeq k) (fun x ↦ γ • M k x - S x)
  /-- (v) `0 ≤ L_k` for all `k ∈ ℕ`. -/
  L_nonneg : ∀ k : ℕ, 0 ≤ LSeq k
  /-- (v) `L_k < 1` for all `k ∈ ℕ` (ensuring global single-valuedness of `(M_k + A)⁻¹`). -/
  L_lt_one : ∀ k : ℕ, LSeq k < 1
  /-- (v) Step size `γ > 0`. -/
  γ_pos : 0 < γ
  /-- Anchor update probability `0 < p` (Algorithm 4.1, L661). -/
  p_pos : 0 < p
  /-- Anchor update probability `p ≤ 1` (Algorithm 4.1, L661). -/
  p_le_one : p ≤ 1
  /-- Filtration inclusion `ℱ_k ≤ ℱ_{k+1/2}` (L691–693). -/
  filtration_le_half : ∀ k : ℕ, ℱ k ≤ ℱ_half k
  /-- Filtration inclusion `ℱ_{k+1/2} ≤ ℱ_{k+1}` (L691–693). -/
  half_le_filtration_succ : ∀ k : ℕ, ℱ_half k ≤ ℱ (k + 1)
  /-- Continuity of each deterministic oracle realization `B_ξ i : H → H`. -/
  continuous_B_ξ : ∀ i : Ξ_idx, Continuous (B_ξ i)
  /-- `ℱ_{k+1/2}`-strong measurability of `ω ↦ B_ξ (ξ_k ω) x` for fixed `x ∈ H`. -/
  stronglyMeasurable_B_ξ : ∀ (k : ℕ) (x : H), StronglyMeasurable[ℱ_half k] (fun ω ↦ B_ξ (ξ k ω) x)
  /-- `ℱ_{k+1}`-measurability of the Bernoulli coin flip `δ_k`. -/
  measurable_δ : ∀ k : ℕ, Measurable[ℱ (k + 1)] (δ k)
  /-- `L²(P)` integrability of `ω ↦ B_ξ (ξ_k ω) (Y ω)` for `ℱ_k`-measurable `Y ∈ L²(P)`. -/
  oracle_memLp : ∀ (k : ℕ) {Y : Ω → H}, StronglyMeasurable[ℱ k] Y → MemLp Y 2 P →
    MemLp (fun ω ↦ B_ξ (ξ k ω) (Y ω)) 2 P
  /-- (ii) Conditional unbiasedness `E_k[⟨B_{ξ_k}(Y), Z⟩] = ⟨B(Y), Z⟩` (L699 & L801). -/
  oracle_condExp_inner : ∀ (k : ℕ) {Y Z : Ω → H},
    StronglyMeasurable[ℱ k] Y → StronglyMeasurable[ℱ k] Z → MemLp Y 2 P → MemLp Z 2 P →
    P[fun ω ↦ ⟪B_ξ (ξ k ω) (Y ω), Z ω⟫_ℝ | ℱ k] =ᵐ[P] fun ω ↦ ⟪B (Y ω), Z ω⟫_ℝ
  /-- (ii) Conditional expected `θ`-Lipschitzness `E_k[‖B_{ξ_k} Y - B_{ξ_k} W‖_{S⁻¹}^2] ≤ θ^2 ...`
  (eq. `\eqref{lip}`, L702). -/
  oracle_condExp_sq_le : ∀ (k : ℕ) {Y W : Ω → H},
    StronglyMeasurable[ℱ k] Y → StronglyMeasurable[ℱ k] W → MemLp Y 2 P → MemLp W 2 P →
    P[fun ω ↦ metricNorm (metricInv S) (B_ξ (ξ k ω) (Y ω) - B_ξ (ξ k ω) (W ω)) ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ θ ^ 2 * metricNorm S (Y ω - W ω) ^ 2
  /-- Conditional Bernoulli(`p`) law of `δ_k` given `ℱ_{k+1/2}` (L670–674, L839, L1063). -/
  bernoulli_condExp : ∀ (k : ℕ) {f g : Ω → ℝ},
    StronglyMeasurable[ℱ_half k] f → StronglyMeasurable[ℱ_half k] g →
    Integrable f P → Integrable g P →
    P[fun ω ↦ if δ k ω then f ω else g ω | ℱ_half k] =ᵐ[P] fun ω ↦ p * f ω + (1 - p) * g ω

section UnderStochAssumption

variable {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ ℱ_half : Filtration ℕ mΩ} {S : H →L[ℝ] H} {A : H → Set H} {B C : H → H}
  {B_ξ : Ξ_idx → H → H} {M : ℕ → H → H} {LSeq : ℕ → ℝ} {θ β γ p : ℝ}
  {ξ : ℕ → Ω → Ξ_idx} {δ : ℕ → Ω → Bool}

omit [CompleteSpace H] [IsProbabilityMeasure P] in
private lemma integrable_metricNorm_sq (T : H →L[ℝ] H) {Y : Ω → H} (hY : MemLp Y 2 P) :
    Integrable (fun ω ↦ metricNorm T (Y ω) ^ 2) P := by
  have hnorm_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mp hY
  have hsm : AEStronglyMeasurable (fun ω ↦ metricNorm T (Y ω) ^ 2) P :=
    ((continuous_pow 2).comp (continuous_metricNorm T)).comp_aestronglyMeasurable
      hY.aestronglyMeasurable
  refine (hnorm_sq.const_mul ‖T‖).mono' hsm (ae_of_all P fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), metricNorm_def]
  have hle_max : ⟪Y ω, T (Y ω)⟫_ℝ ≤ ‖T‖ * ‖Y ω‖ ^ 2 := by
    calc
      ⟪Y ω, T (Y ω)⟫_ℝ ≤ ‖Y ω‖ * ‖T (Y ω)‖ := real_inner_le_norm _ _
      _ ≤ ‖Y ω‖ * (‖T‖ * ‖Y ω‖) := mul_le_mul_of_nonneg_left (T.le_opNorm _) (norm_nonneg _)
      _ = ‖T‖ * ‖Y ω‖ ^ 2 := by ring
  calc
    Real.sqrt ⟪Y ω, T (Y ω)⟫_ℝ ^ 2 ≤ max 0 ⟪Y ω, T (Y ω)⟫_ℝ := by
      rcases le_total 0 ⟪Y ω, T (Y ω)⟫_ℝ with h0 | h0
      · rw [Real.sq_sqrt h0, max_eq_right h0]
      · rw [Real.sqrt_eq_zero_of_nonpos h0, sq, mul_zero, max_eq_left h0]
    _ ≤ ‖T‖ * ‖Y ω‖ ^ 2 := max_le (mul_nonneg (norm_nonneg T) (sq_nonneg _)) hle_max

end UnderStochAssumption

end StochasticAlgorithmAndSetup

end Papers.arxiv_2510_24489

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangcheng Zhang, Yige Hong, Weina Wang,
   "Projection-based Lyapunov method for fully heterogeneous weakly-coupled MDPs",
   arXiv:2502.06072 (v6), https://arxiv.org/abs/2502.06072v6. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.BellmanDuality
public import TauCeti.Probability.Process.MarkovChain

import TauCeti.Probability.Kernel.IonescuTulcea.Traj
import TauCeti.Probability.MarkovChain.Occupation

/-!
# Weakly-Coupled MDPs, Policies, and LP Relaxation

This module formalizes the problem setup, trajectory probability measures, long-run average reward
criteria, and fluid linear programming (LP) relaxation for fully heterogeneous weakly-coupled
Markov decision processes (WCMDPs) on finite state and action spaces.

## Main declarations

* `Papers.arxiv_2502_06072.WCMDP`: $N$-armed weakly-coupled MDP with finite state space `S`,
  finite action space `A`, $K$ nonnegative cost functions bounded by budgets $\alpha_k N$, and a
  zero-cost action `zeroAction`.
* `Papers.arxiv_2502_06072.WCMDP.IsFeasibleAction`,
  `Papers.arxiv_2502_06072.HistoryPolicy`, `Papers.arxiv_2502_06072.StationaryPolicy`:
  hard per-step budget constraints, general history-dependent randomized policies, and stationary
  Markov policies.
* `Papers.arxiv_2502_06072.WCMDP.pathLaw`: canonical Ionescu–Tulcea trajectory measure on
  `ℕ → (Fin N → S) × (Fin N → A)` induced by a policy and initial system state.
* `Papers.arxiv_2502_06072.WCMDP.limsupAvgReward`,
  `Papers.arxiv_2502_06072.WCMDP.liminfAvgReward`,
  `Papers.arxiv_2502_06072.WCMDP.avgReward`, `Papers.arxiv_2502_06072.WCMDP.optimalAvgReward`:
  limsup, liminf, Cesàro, and optimal long-run average rewards per arm.
* `Papers.arxiv_2502_06072.WCMDP.IsLPFeasible`, `Papers.arxiv_2502_06072.WCMDP.lpOptimalValue`,
  `Papers.arxiv_2502_06072.WCMDP.exists_isOptimalLPSolution`,
  `Papers.arxiv_2502_06072.WCMDP.lp_upper_bound`: LP relaxation and proof that
  $R^*(N, \bm{S}_0) \le R_N^{\mathrm{rel}}$ over all history-dependent policies.

## Source correspondence

Corresponds to Section 2 and Appendix C of `arXiv:2502.06072v6`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2502_06072

/-! ### 1. Finite Product PMFs and Finite-State Markov Chain Cesàro Limits -/

section DiscreteProbabilityHelpers

/-- Product probability mass function over a finite family of finite types. -/
noncomputable def prodPMF {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) : PMF (∀ i, α i) :=
  PMF.ofFintype (fun x : ∀ i, α i ↦ ∏ i : ι, p i (x i)) <| by
    classical
    rw [← Fintype.prod_sum fun i a ↦ p i a]
    exact Finset.prod_eq_one fun i _ ↦ (tsum_fintype _).symm.trans (p i).tsum_coe

lemma prodPMF_def {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) :
    prodPMF p = PMF.ofFintype (fun x : ∀ i, α i ↦ ∏ i : ι, p i (x i))
      (by classical
          rw [← Fintype.prod_sum fun i a ↦ p i a]
          exact Finset.prod_eq_one fun i _ ↦ (tsum_fintype _).symm.trans (p i).tsum_coe) :=
  rfl

@[simp, grind =]
lemma prodPMF_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (x : ∀ i, α i) :
    prodPMF p x = ∏ i : ι, p i (x i) :=
  PMF.ofFintype_apply _ x

lemma prodPMF_toReal {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (x : ∀ i, α i) :
    (prodPMF p x).toReal = ∏ i : ι, (p i (x i)).toReal := by
  rw [prodPMF_apply, ENNReal.toReal_prod]

/-- Marginalizing `prodPMF p` to coordinate `i₀` recovers `p i₀`. -/
theorem sum_prodPMF_coord {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] (p : ∀ i, PMF (α i)) (i₀ : ι) (a₀ : α i₀) :
    (∑ x : ∀ i, α i, if x i₀ = a₀ then (prodPMF p x).toReal else 0) = (p i₀ a₀).toReal := by
  let g : (i : ι) → α i → ℝ := fun i a ↦
    if h : i = i₀ then (if h ▸ a = a₀ then (p i a).toReal else 0) else (p i a).toReal
  have hfn : ∀ x : ∀ i, α i,
      (if x i₀ = a₀ then (prodPMF p x).toReal else 0) = ∏ i : ι, g i (x i) := fun x ↦ by
    rw [prodPMF_toReal]
    by_cases hx : x i₀ = a₀
    · simp only [hx, ↓reduceIte]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi; simp [g, hx]
      · simp [g, hi]
    · simp only [hx, ↓reduceIte]
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [g, hx])).symm
  rw [Finset.sum_congr rfl (fun x _ ↦ hfn x), ← Fintype.prod_sum g, Finset.prod_eq_single i₀]
  · simp [g]
  · intro i _ hi; simp only [g, hi, ↓reduceDIte]
    have hto := congrArg ENNReal.toReal ((tsum_fintype _).symm.trans (p i).tsum_coe)
    rwa [ENNReal.toReal_sum (fun a _ ↦ (p i).apply_ne_top a), ENNReal.toReal_one] at hto
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-- Expectation of a single-coordinate function under `prodPMF p`. -/
theorem sum_prodPMF_eval {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) (i₀ : ι) (f : α i₀ → ℝ) :
    (∑ x : ∀ i, α i, (prodPMF p x).toReal * f (x i₀)) =
      ∑ a : α i₀, (p i₀ a).toReal * f a := by
  classical
  calc (∑ x : ∀ i, α i, (prodPMF p x).toReal * f (x i₀))
      = ∑ x : ∀ i, α i, ∑ a : α i₀, if x i₀ = a then (prodPMF p x).toReal * f a else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_eq_single (x i₀)]
        · simp
        · intro a _ ha; simp [ha.symm]
        · intro hmem; exact absurd (Finset.mem_univ (x i₀)) hmem
    _ = ∑ a : α i₀, (∑ x : ∀ i, α i, if x i₀ = a then (prodPMF p x).toReal else 0) * f a := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ ↦ ?_; split_ifs <;> ring
    _ = ∑ a : α i₀, (p i₀ a).toReal * f a :=
        Finset.sum_congr rfl fun a _ ↦ by rw [sum_prodPMF_coord]

/-- Expectation of a pairwise product at distinct coordinates under `prodPMF p`. -/
theorem sum_prodPMF_mul_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] (p : ∀ i, PMF (α i)) {i₁ i₂ : ι}
    (hne : i₁ ≠ i₂) (f₁ : α i₁ → ℝ) (f₂ : α i₂ → ℝ) :
    (∑ x : ∀ i, α i, (prodPMF p x).toReal * (f₁ (x i₁) * f₂ (x i₂))) =
      (∑ a : α i₁, (p i₁ a).toReal * f₁ a) * (∑ b : α i₂, (p i₂ b).toReal * f₂ b) := by
  let g : (i : ι) → α i → ℝ := fun i a ↦
    if h1 : i = i₁ then (p i a).toReal * f₁ (h1 ▸ a)
    else if h2 : i = i₂ then (p i a).toReal * f₂ (h2 ▸ a) else (p i a).toReal
  have hfn : ∀ x : ∀ i, α i,
      (prodPMF p x).toReal * (f₁ (x i₁) * f₂ (x i₂)) = ∏ i : ι, g i (x i) := fun x ↦ by
    rw [prodPMF_toReal]
    have hsplit : (∏ i : ι, (p i (x i)).toReal) = (p i₁ (x i₁)).toReal * ((p i₂ (x i₂)).toReal *
        ∏ i ∈ (Finset.univ.erase i₁).erase i₂, (p i (x i)).toReal) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ (p i (x i)).toReal) (Finset.mem_univ i₁),
        ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i ↦ (p i (x i)).toReal)
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
    have hsplit2 : (∏ i : ι, g i (x i)) = ((p i₁ (x i₁)).toReal * f₁ (x i₁)) *
        (((p i₂ (x i₂)).toReal * f₂ (x i₂)) *
          ∏ i ∈ (Finset.univ.erase i₁).erase i₂, (p i (x i)).toReal) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ g i (x i)) (Finset.mem_univ i₁),
        ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i ↦ g i (x i))
          (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
      simp only [g, ↓reduceDIte, hne.symm]; congr 2; refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
      have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [hi1, hi2]
    rw [hsplit, hsplit2]; ring
  rw [Finset.sum_congr rfl (fun x _ ↦ hfn x), ← Fintype.prod_sum g,
    ← Finset.mul_prod_erase Finset.univ (fun i ↦ ∑ a : α i, g i a) (Finset.mem_univ i₁),
    ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun i ↦ ∑ a : α i, g i a)
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
  simp only [g, ↓reduceDIte, hne.symm]
  have hrest : (∏ i ∈ (Finset.univ.erase i₁).erase i₂,
      ∑ a : α i, if h1 : i = i₁ then (p i a).toReal * f₁ (h1 ▸ a)
        else if h2 : i = i₂ then (p i a).toReal * f₂ (h2 ▸ a) else (p i a).toReal) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have hi2 : i ≠ i₂ := (Finset.mem_erase.mp hi).1
    have hi1 : i ≠ i₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    simp only [hi1, ↓reduceDIte, hi2]
    have hto := congrArg ENNReal.toReal ((tsum_fintype _).symm.trans (p i).tsum_coe)
    rwa [ENNReal.toReal_sum (fun a _ ↦ (p i).apply_ne_top a), ENNReal.toReal_one] at hto
  rw [hrest, mul_one]

/-- Integral of a function on a finite type against `q.toMeasure`. -/
theorem integral_pmf_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [DiscreteMeasurableSpace α] (q : PMF α) (f : α → ℝ) :
    (∫ a, f a ∂q.toMeasure) = ∑ a : α, (q a).toReal * f a := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), smul_eq_mul]

/-- Integrability of any real function composed with a measurable map into a finite type. -/
lemma integrable_comp_fintype {Ω β : Type*} [MeasurableSpace Ω] [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → β} (hX : Measurable X) (g : β → ℝ) :
    Integrable (fun ω ↦ g (X ω)) μ := by
  classical
  have := Fintype.ofFinite β
  refine Integrable.of_bound
    (Measurable.aestronglyMeasurable ((measurable_of_countable g).comp hX))
    ((Finset.univ.sup fun b : β ↦ ‖g b‖₊ : ℝ≥0) : ℝ) (.of_forall fun ω ↦ ?_)
  exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun b : β ↦ ‖g b‖₊) (Finset.mem_univ (X ω)))

/-- Expectation of a real function composed with a measurable map into a finite type. -/
lemma integral_comp_fintype {Ω β : Type*} [MeasurableSpace Ω] [Fintype β] [MeasurableSpace β]
    [MeasurableSingletonClass β] {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → β} (hX : Measurable X) (g : β → ℝ) :
    (∫ ω, g (X ω) ∂μ) = ∑ b : β, μ.real {ω | X ω = b} * g b := by
  classical
  have hrew : (fun ω ↦ g (X ω)) =
      fun ω ↦ ∑ b : β, (X ⁻¹' {b}).indicator (fun _ ↦ g b) ω := by
    ext ω
    simp [Set.indicator_apply, eq_comm]
  rw [hrew]
  rw [integral_finsetSum _ fun b _ ↦
    (integrable_const (g b)).indicator ((measurableSet_singleton b).preimage hX)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_indicator_const _ ((measurableSet_singleton b).preimage hX), smul_eq_mul,
    Measure.real]
  rfl

/-- Every finite-state homogeneous Markov chain has a convergent expected Cesàro average for any
observable `f : α → ℝ`. -/
theorem exists_tendsto_cesaro_integral_markovChainLaw {α : Type*} [Finite α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (ν : Measure α) [IsFiniteMeasure ν]
    (κ : Kernel α α) [IsMarkovKernel κ] (f : α → ℝ) :
    ∃ L : ℝ, Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        ∫ ω, f (ω t) ∂markovChainLaw ν κ) atTop (𝓝 L) := by
  classical
  have := Fintype.ofFinite α
  let P := markovChainLaw ν κ
  have : IsFiniteMeasure P := inferInstanceAs (IsFiniteMeasure (markovChainLaw ν κ))
  have hvisit (y : α) := Measure.tendsto_integral_visitCount_div_markovChainLaw ν κ y
  set L : ℝ := ∑ y : α,
    ((P.real {x | hittingAfter (fun n (x : ℕ → α) ↦ x n) {y} 0 x ≠ ⊤}) *
      (κ.meanReturnTime y)⁻¹.toReal) * f y
  refine ⟨L, ?_⟩
  have hshiftLim : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ∫ ω, f (ω (t + 1)) ∂P) atTop (𝓝 L) := by
    have hsumLim : Tendsto (fun T : ℕ ↦ ∑ y : α,
        (∫ ω, (visitCount (fun k ↦ ω (k + 1)) y T : ℝ) / T ∂P) * f y) atTop (𝓝 L) :=
      tendsto_finsetSum Finset.univ fun y _ ↦ (hvisit y).mul_const (f y)
    refine hsumLim.congr fun T ↦ ?_
    have hdecomp (ω : ℕ → α) : (∑ t ∈ Finset.range T, f (ω (t + 1))) =
        ∑ y : α, (visitCount (fun k ↦ ω (k + 1)) y T : ℝ) * f y := by
      simp_rw [visitCount_eq_count, Nat.count_eq_card_filter_range, Finset.card_filter,
        Nat.cast_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [eq_comm]
    have hint (t : ℕ) : Integrable (fun ω : ℕ → α ↦ f (ω (t + 1))) P :=
      integrable_comp_fintype (μ := P) (measurable_pi_apply (t + 1)) f
    have hintV (y : α) : Integrable
        (fun ω : ℕ → α ↦ (visitCount (fun k ↦ ω (k + 1)) y T : ℝ) / T * f y) P := by
      have hvc : Measurable fun ω : ℕ → α ↦ (visitCount (fun k ↦ ω (k + 1)) y T : ℝ) :=
        (measurable_of_countable _).comp
          ((measurable_visitCount y T (measurableSet_singleton y)).comp measurable_shift)
      refine Integrable.of_bound ((hvc.div_const (T : ℝ)).mul_const _).aestronglyMeasurable
        ((T : ℝ) * ‖f y‖) (.of_forall fun ω ↦ ?_)
      rw [norm_mul, norm_div, Real.norm_natCast]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      by_cases hT : T = 0
      · simp [hT]
      · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _), div_le_iff₀ hTpos]
        have hle : visitCount (fun k ↦ ω (k + 1)) y T ≤ T := by
          rw [visitCount_eq_count]; exact Nat.count_le _
        exact le_trans (Nat.cast_le.mpr hle)
          (le_mul_of_one_le_right hTpos.le (by exact_mod_cast Nat.pos_of_ne_zero hT))
    have hfy (y : α) : (∫ ω, (visitCount (fun k ↦ ω (k + 1)) y T : ℝ) / T ∂P) * f y =
        ∫ ω, (visitCount (fun k ↦ ω (k + 1)) y T : ℝ) / T * f y ∂P :=
      (integral_mul_const (f y) _).symm
    have hS1 : (∑ t ∈ Finset.range T, ∫ ω, f (ω (t + 1)) ∂P) =
        ∫ ω, ∑ t ∈ Finset.range T, f (ω (t + 1)) ∂P :=
      (integral_finsetSum _ (fun t _ ↦ hint t)).symm
    have hS2 : (∑ y : α, ∫ ω, (visitCount (fun k ↦ ω (k + 1)) y T : ℝ) / T * f y ∂P) =
        ∫ ω, ∑ y : α, (visitCount (fun k ↦ ω (k + 1)) y T : ℝ) / T * f y ∂P :=
      (integral_finsetSum _ (fun y _ ↦ hintV y)).symm
    simp_rw [hfy]
    rw [hS2, hS1, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [hdecomp ω, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  set M₀ : ℝ := ((Finset.univ.sup fun y : α ↦ ‖f y‖₊ : ℝ≥0) : ℝ)
  have hdiff : Tendsto (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      ∫ ω, f (ω t) ∂P - (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω, f (ω (t + 1)) ∂P)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun T ↦ ?_)
      (tendsto_const_div_atTop_nhds_zero_nat (2 * M₀ * (P Set.univ).toReal))
    by_cases hT : T = 0
    · simp only [hT, Nat.cast_zero, div_zero, zero_mul, sub_self, norm_zero]
      positivity
    · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
      have htele : (∑ t ∈ Finset.range T, ∫ ω, f (ω t) ∂P) -
          (∑ t ∈ Finset.range T, ∫ ω, f (ω (t + 1)) ∂P) =
          (∫ ω, f (ω 0) ∂P) - (∫ ω, f (ω T) ∂P) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_range_sub' (fun t ↦ ∫ ω, f (ω t) ∂P) T
      rw [← mul_sub, htele, norm_mul, norm_div, norm_one, Real.norm_natCast,
        one_div, inv_mul_eq_div, div_le_div_iff_of_pos_right hTpos]
      have hbd (t : ℕ) : ‖∫ ω, f (ω t) ∂P‖ ≤ M₀ * (P Set.univ).toReal := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const M₀) (.of_forall fun ω ↦ ?_)).trans_eq ?_
        · exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun y : α ↦ ‖f y‖₊)
            (Finset.mem_univ (ω t)))
        · simp [Measure.real, mul_comm]
      calc
        ‖(∫ ω, f (ω 0) ∂P) - ∫ ω, f (ω T) ∂P‖
            ≤ ‖∫ ω, f (ω 0) ∂P‖ + ‖∫ ω, f (ω T) ∂P‖ := norm_sub_le _ _
        _ ≤ M₀ * (P Set.univ).toReal + M₀ * (P Set.univ).toReal := add_le_add (hbd 0) (hbd T)
        _ = 2 * M₀ * (P Set.univ).toReal := by ring
  simpa using hshiftLim.add hdiff

end DiscreteProbabilityHelpers

/-! ### 2. Weakly-Coupled MDP Model and Feasible Policies -/

/-- An $N$-armed weakly-coupled Markov decision process (WCMDP) with finite state space `S`,
finite action space `A`, and `K` nonnegative global budget constraints. -/
@[ext]
structure WCMDP (S A : Type*) [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (N K : ℕ) [NeZero N] [NeZero K] where
  /-- Single-arm transition probability kernel $\mathbb{P}_i(s' \mid s, a)$. -/
  kernel : Fin N → S → A → S → ℝ
  /-- Each arm's transition family is a row-stochastic MDP transition kernel. -/
  isMDPKernel : ∀ i : Fin N, ProbabilityTheory.IsMDPTransitionKernel (kernel i)
  /-- Single-arm reward function $r_i(s, a)$. -/
  reward : Fin N → S → A → ℝ
  /-- Single-arm cost functions $c_{k,i}(s, a)$ for $k \in [K]$. -/
  cost : Fin K → Fin N → S → A → ℝ
  /-- Costs are nonnegative. -/
  cost_nonneg : ∀ k : Fin K, ∀ i : Fin N, ∀ s : S, ∀ a : A, 0 ≤ cost k i s a
  /-- Distinguished costless action $0 \in \mathbb{A}$. -/
  zeroAction : A
  /-- Taking `zeroAction` incurs zero cost across all arms, states, and constraints. -/
  cost_zeroAction : ∀ k : Fin K, ∀ i : Fin N, ∀ s : S, cost k i s zeroAction = 0
  /-- Per-arm budget coefficients $\alpha_k > 0$. -/
  budget : Fin K → ℝ
  /-- Every budget coefficient $\alpha_k$ is strictly positive. -/
  budget_pos : ∀ k : Fin K, 0 < budget k

namespace WCMDP

section BasicProps

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

lemma kernel_nonneg (M : WCMDP S A N K) (i : Fin N) (s : S) (a : A) (s' : S) :
    0 ≤ M.kernel i s a s' := (M.isMDPKernel i).nonneg s a s'

lemma kernel_sum_eq_one (M : WCMDP S A N K) (i : Fin N) (s : S) (a : A) :
    ∑ s' : S, M.kernel i s a s' = 1 := (M.isMDPKernel i).sum_eq_one s a

lemma kernel_le_one (M : WCMDP S A N K) (i : Fin N) (s : S) (a : A) (s' : S) :
    M.kernel i s a s' ≤ 1 := by
  rw [← M.kernel_sum_eq_one i s a]
  exact Finset.single_le_sum (fun u _ ↦ M.kernel_nonneg i s a u) (Finset.mem_univ s')

/-- Uniform upper bound $r_{\max} = \max_{i,s,a} |r_i(s,a)|$ on rewards. -/
noncomputable def rMax (M : WCMDP S A N K) : ℝ :=
  (((Finset.univ : Finset (Fin N × S × A)).sup fun p ↦ ‖M.reward p.1 p.2.1 p.2.2‖₊ : ℝ≥0) : ℝ)

lemma rMax_def (M : WCMDP S A N K) :
    M.rMax = (((Finset.univ : Finset (Fin N × S × A)).sup
      fun p ↦ ‖M.reward p.1 p.2.1 p.2.2‖₊ : ℝ≥0) : ℝ) := rfl

lemma rMax_nonneg (M : WCMDP S A N K) : 0 ≤ M.rMax := NNReal.coe_nonneg _

lemma abs_reward_le_rMax (M : WCMDP S A N K) (i : Fin N) (s : S) (a : A) :
    |M.reward i s a| ≤ M.rMax :=
  NNReal.coe_le_coe.mpr (Finset.le_sup
    (f := fun p : Fin N × S × A ↦ ‖M.reward p.1 p.2.1 p.2.2‖₊) (Finset.mem_univ (i, s, a)))

/-- Uniform upper bound $c_{\max} = \max_{k,i,s,a} c_{k,i}(s,a)$ on costs. -/
noncomputable def cMax (M : WCMDP S A N K) : ℝ :=
  (((Finset.univ : Finset (Fin K × Fin N × S × A)).sup
    fun p ↦ ‖M.cost p.1 p.2.1 p.2.2.1 p.2.2.2‖₊ : ℝ≥0) : ℝ)

lemma cMax_def (M : WCMDP S A N K) :
    M.cMax = (((Finset.univ : Finset (Fin K × Fin N × S × A)).sup
      fun p ↦ ‖M.cost p.1 p.2.1 p.2.2.1 p.2.2.2‖₊ : ℝ≥0) : ℝ) := rfl

lemma cMax_nonneg (M : WCMDP S A N K) : 0 ≤ M.cMax := NNReal.coe_nonneg _

lemma cost_le_cMax (M : WCMDP S A N K) (k : Fin K) (i : Fin N) (s : S) (a : A) :
    M.cost k i s a ≤ M.cMax :=
  (le_abs_self _).trans (NNReal.coe_le_coe.mpr (Finset.le_sup
    (f := fun p : Fin K × Fin N × S × A ↦ ‖M.cost p.1 p.2.1 p.2.2.1 p.2.2.2‖₊)
    (Finset.mem_univ (k, i, s, a))))

/-- Minimum budget parameter $\alpha_{\min} = \min_{k \in [K]} \alpha_k$. -/
noncomputable def αMin (M : WCMDP S A N K) : ℝ :=
  (Finset.univ : Finset (Fin K)).inf' ⟨0, Finset.mem_univ 0⟩ M.budget

lemma αMin_def (M : WCMDP S A N K) :
    M.αMin = (Finset.univ : Finset (Fin K)).inf' ⟨0, Finset.mem_univ 0⟩ M.budget := rfl

lemma αMin_pos (M : WCMDP S A N K) : 0 < M.αMin :=
  (Finset.lt_inf'_iff ⟨0, Finset.mem_univ 0⟩).mpr fun k _ ↦ M.budget_pos k

lemma αMin_le_budget (M : WCMDP S A N K) (k : Fin K) : M.αMin ≤ M.budget k :=
  Finset.inf'_le M.budget (Finset.mem_univ k)

/-- Hard global budget feasibility of a system action profile `a` at system state `s`. -/
def IsFeasibleAction (M : WCMDP S A N K) (s : Fin N → S) (a : Fin N → A) : Prop :=
  ∀ k : Fin K, ∑ i : Fin N, M.cost k i (s i) (a i) ≤ M.budget k * N

lemma isFeasibleAction_def (M : WCMDP S A N K) (s : Fin N → S) (a : Fin N → A) :
    M.IsFeasibleAction s a =
      ∀ k : Fin K, ∑ i : Fin N, M.cost k i (s i) (a i) ≤ M.budget k * N := rfl

@[simp, grind =]
lemma isFeasibleAction_iff (M : WCMDP S A N K) (s : Fin N → S) (a : Fin N → A) :
    M.IsFeasibleAction s a ↔
      ∀ k : Fin K, ∑ i : Fin N, M.cost k i (s i) (a i) ≤ M.budget k * N := Iff.rfl

/-- Applying `zeroAction` to every arm always satisfies all budget constraints. -/
theorem isFeasibleAction_zeroAction (M : WCMDP S A N K) (s : Fin N → S) :
    M.IsFeasibleAction s (fun _ ↦ M.zeroAction) := fun k ↦ by
  simp only [M.cost_zeroAction, Finset.sum_const_zero]
  exact mul_nonneg (M.budget_pos k).le (Nat.cast_nonneg N)

end BasicProps
end WCMDP

/-- A general history-dependent randomized policy for `M` satisfying the hard per-step budget
constraints with probability one. -/
@[ext]
structure HistoryPolicy {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {N K : ℕ} [NeZero N] [NeZero K] (M : WCMDP S A N K) where
  /-- Action distribution at time `t` given history `h` and current system state `s`. -/
  actionPMF : (t : ℕ) → (Fin t → (Fin N → S) × (Fin N → A)) → (Fin N → S) → PMF (Fin N → A)
  /-- Every action in the support satisfies the hard budget constraints. -/
  feasible : ∀ t h s a, a ∈ (actionPMF t h s).support → M.IsFeasibleAction s a

/-- A stationary Markov randomized policy for `M` satisfying the hard per-step budget
constraints. -/
@[ext]
structure StationaryPolicy {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    {N K : ℕ} [NeZero N] [NeZero K] (M : WCMDP S A N K) where
  /-- Action distribution given current system state `s`. -/
  actionPMF : (Fin N → S) → PMF (Fin N → A)
  /-- Every action in the support satisfies the hard budget constraints. -/
  feasible : ∀ s a, a ∈ (actionPMF s).support → M.IsFeasibleAction s a

namespace StationaryPolicy

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K] {M : WCMDP S A N K}

/-- Every stationary Markov policy induces a history-dependent policy. -/
def toHistoryPolicy (π : StationaryPolicy M) : HistoryPolicy M where
  actionPMF := fun _ _ s ↦ π.actionPMF s
  feasible := fun _ _ s a ha ↦ π.feasible s a ha

@[simp, grind =]
lemma toHistoryPolicy_actionPMF (π : StationaryPolicy M) (t : ℕ)
    (h : Fin t → (Fin N → S) × (Fin N → A)) (s : Fin N → S) :
    π.toHistoryPolicy.actionPMF t h s = π.actionPMF s := rfl
end StationaryPolicy

namespace WCMDP

section TrajectoryAndReward

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

private noncomputable def armNextPMF (M : WCMDP S A N K) (i : Fin N) (s : S) (a : A) :
    PMF S :=
  PMF.ofFintype (fun s' : S ↦ ENNReal.ofReal (M.kernel i s a s')) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s' _ ↦ M.kernel_nonneg i s a s'),
      M.kernel_sum_eq_one, ENNReal.ofReal_one]

private lemma armNextPMF_apply (M : WCMDP S A N K) (i : Fin N) (s : S) (a : A) (s' : S) :
    armNextPMF M i s a s' = ENNReal.ofReal (M.kernel i s a s') :=
  PMF.ofFintype_apply _ s'

/-- Independent one-step system state transition PMF given current states `s` and actions `a`. -/
noncomputable def nextStatePMF (M : WCMDP S A N K) (s : Fin N → S) (a : Fin N → A) :
    PMF (Fin N → S) :=
  prodPMF fun i : Fin N ↦
    PMF.ofFintype (fun s' : S ↦ ENNReal.ofReal (M.kernel i (s i) (a i) s')) <| by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun s' _ ↦ M.kernel_nonneg i (s i) (a i) s'),
        M.kernel_sum_eq_one, ENNReal.ofReal_one]

@[simp, grind =]
lemma nextStatePMF_apply (M : WCMDP S A N K) (s : Fin N → S) (a : Fin N → A) (s' : Fin N → S) :
    M.nextStatePMF s a s' = ∏ i : Fin N, ENNReal.ofReal (M.kernel i (s i) (a i) (s' i)) := by
  simp [nextStatePMF, PMF.ofFintype_apply]

lemma nextStatePMF_toReal (M : WCMDP S A N K) (s : Fin N → S) (a : Fin N → A) (s' : Fin N → S) :
    (M.nextStatePMF s a s').toReal = ∏ i : Fin N, M.kernel i (s i) (a i) (s' i) := by
  rw [nextStatePMF_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact ENNReal.toReal_ofReal (M.kernel_nonneg i (s i) (a i) (s' i))

/-- Marginal transition probability of arm `i₀` under `nextStatePMF M s a`. -/
theorem sum_nextStatePMF_coord (M : WCMDP S A N K) (s : Fin N → S) (a : Fin N → A)
    (i₀ : Fin N) (s₀ : S) :
    (∑ s' : Fin N → S, if s' i₀ = s₀ then (M.nextStatePMF s a s').toReal else 0) =
      M.kernel i₀ (s i₀) (a i₀) s₀ := by
  have h := sum_prodPMF_coord (fun i : Fin N ↦ armNextPMF M i (s i) (a i)) i₀ s₀
  simpa [nextStatePMF, armNextPMF, armNextPMF_apply,
    ENNReal.toReal_ofReal (M.kernel_nonneg i₀ (s i₀) (a i₀) s₀)] using h

private noncomputable def stepPMF (M : WCMDP S A N K) (π : HistoryPolicy M) (t : ℕ)
    (h : Finset.Iic t → (Fin N → S) × (Fin N → A)) : PMF ((Fin N → S) × (Fin N → A)) :=
  let last := h ⟨t, Finset.mem_Iic.2 le_rfl⟩
  let hist : Fin (t + 1) → (Fin N → S) × (Fin N → A) :=
    fun k ↦ h ⟨k.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩
  (M.nextStatePMF last.1 last.2).bind fun s' ↦
    (π.actionPMF (t + 1) hist s').map fun a' ↦ (s', a')

private noncomputable def initPMF (M : WCMDP S A N K) (π : HistoryPolicy M) (s₀ : Fin N → S) :
    PMF ((Fin N → S) × (Fin N → A)) :=
  (π.actionPMF 0 Fin.elim0 s₀).map fun a₀ ↦ (s₀, a₀)

private lemma initPMF_apply (M : WCMDP S A N K) (π : HistoryPolicy M) (s₀ : Fin N → S)
    (p : (Fin N → S) × (Fin N → A)) :
    initPMF M π s₀ p = if p.1 = s₀ then π.actionPMF 0 Fin.elim0 s₀ p.2 else 0 := by
  rcases p with ⟨s, a⟩
  simp only [initPMF, PMF.map_apply, Prod.mk.injEq]
  by_cases hs : s = s₀
  · subst hs; simp [tsum_fintype]
  · simp [hs]

private lemma stepPMF_apply (M : WCMDP S A N K) (π : HistoryPolicy M) (t : ℕ)
    (h : Finset.Iic t → (Fin N → S) × (Fin N → A)) (p : (Fin N → S) × (Fin N → A)) :
    stepPMF M π t h p =
      M.nextStatePMF (h ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
        (h ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 p.1 *
      π.actionPMF (t + 1)
        (fun k : Fin (t + 1) ↦ h ⟨k.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩) p.1 p.2 := by
  rcases p with ⟨s', a'⟩
  simp only [stepPMF, PMF.bind_apply, PMF.map_apply, tsum_fintype, Prod.mk.injEq]
  rw [Finset.sum_eq_single s']
  · simp only [true_and]
    congr 1
    rw [Finset.sum_eq_single a']
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hmem; exact absurd (Finset.mem_univ a') hmem
  · intro u _ hu
    rw [Finset.sum_eq_zero (fun a _ ↦ by simp [hu.symm]), mul_zero]
  · intro hmem; exact absurd (Finset.mem_univ s') hmem

/-- Canonical path law on `ℕ → (Fin N → S) × (Fin N → A)` under policy `π` from state `s₀`. -/
noncomputable def pathLaw (M : WCMDP S A N K) (π : HistoryPolicy M) (s₀ : Fin N → S)
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    Measure (ℕ → (Fin N → S) × (Fin N → A)) :=
  let init : PMF ((Fin N → S) × (Fin N → A)) :=
    (π.actionPMF 0 Fin.elim0 s₀).map fun a₀ ↦ (s₀, a₀)
  let step : (t : ℕ) → (Finset.Iic t → (Fin N → S) × (Fin N → A)) →
      PMF ((Fin N → S) × (Fin N → A)) := fun t h ↦
    let last := h ⟨t, Finset.mem_Iic.2 le_rfl⟩
    let hist : Fin (t + 1) → (Fin N → S) × (Fin N → A) :=
      fun k ↦ h ⟨k.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩
    (M.nextStatePMF last.1 last.2).bind fun s' ↦
      (π.actionPMF (t + 1) hist s').map fun a' ↦ (s', a')
  ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ (Fin N → S) × (Fin N → A))
    init.toMeasure (fun t ↦ ProbabilityTheory.Kernel.ofPMF (step t))

lemma pathLaw_def (M : WCMDP S A N K) (π : HistoryPolicy M) (s₀ : Fin N → S)
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    M.pathLaw π s₀ =
      ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ (Fin N → S) × (Fin N → A))
        (((π.actionPMF 0 Fin.elim0 s₀).map fun a₀ ↦ (s₀, a₀)).toMeasure)
        (fun t ↦ ProbabilityTheory.Kernel.ofPMF fun h ↦
          let last := h ⟨t, Finset.mem_Iic.2 le_rfl⟩
          let hist : Fin (t + 1) → (Fin N → S) × (Fin N → A) :=
            fun k ↦ h ⟨k.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩
          (M.nextStatePMF last.1 last.2).bind fun s' ↦
            (π.actionPMF (t + 1) hist s').map fun a' ↦ (s', a')) := rfl

private lemma pathLaw_eq_trajMeasure (M : WCMDP S A N K) (π : HistoryPolicy M) (s₀ : Fin N → S)
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    M.pathLaw π s₀ = ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ (Fin N → S) × (Fin N → A))
      (initPMF M π s₀).toMeasure (fun t ↦ ProbabilityTheory.Kernel.ofPMF (stepPMF M π t)) := rfl

instance pathLaw_isProbabilityMeasure (M : WCMDP S A N K) (π : HistoryPolicy M) (s₀ : Fin N → S)
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    IsProbabilityMeasure (M.pathLaw π s₀) := by
  rw [pathLaw_eq_trajMeasure]; infer_instance

private theorem trajMeasure_map_eval_zero {α : Type*} [MeasurableSpace α]
    (μ₀ : Measure α) (κ : (n : ℕ) → Kernel (Finset.Iic n → α) α)
    [∀ n, IsMarkovKernel (κ n)] :
    (ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ α) μ₀ κ).map (fun x ↦ x 0) = μ₀ := by
  have hcomp : (fun x : ℕ → α ↦ x 0) =
      (fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → α) ↦ u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
        Preorder.frestrictLe 0 := rfl
  have hid : (fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → α) ↦ u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
      (MeasurableEquiv.piUnique fun _ : ↥(Finset.Iic (0 : ℕ)) ↦ α).symm = id := by
    funext a; simp [MeasurableEquiv.piUnique, Equiv.piUnique, uniqueElim_const]
  calc
    (ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ α) μ₀ κ).map (fun x ↦ x 0)
        = (ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ α) μ₀ κ).map
            ((fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → α) ↦
              u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘ Preorder.frestrictLe 0) := by rw [hcomp]
    _ = ((ProbabilityTheory.Kernel.trajMeasure (X := fun _ ↦ α) μ₀ κ).map
          (Preorder.frestrictLe 0)).map
          (fun u : ((_ : ↥(Finset.Iic (0 : ℕ))) → α) ↦
            u ⟨0, Finset.mem_Iic.2 le_rfl⟩) :=
          (Measure.map_map (measurable_pi_apply _) (measurable_frestrictLe 0)).symm
    _ = μ₀ := by
          rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
            Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
            Measure.map_map (measurable_pi_apply _) (MeasurableEquiv.measurable _),
            hid, Measure.map_id]

section PathLawProperties

variable [MeasurableSpace S] [DiscreteMeasurableSpace S]
  [MeasurableSpace A] [DiscreteMeasurableSpace A]

/-- At time `0`, the system state is almost surely `s₀`. -/
theorem pathLaw_ae_eval_zero (M : WCMDP S A N K) (π : HistoryPolicy M) (s₀ : Fin N → S) :
    ∀ᵐ ω ∂M.pathLaw π s₀, (ω 0).1 = s₀ := by
  have hmap : (M.pathLaw π s₀).map (fun ω ↦ ω 0) = (initPMF M π s₀).toMeasure := by
    rw [pathLaw_eq_trajMeasure]; exact trajMeasure_map_eval_zero (initPMF M π s₀).toMeasure _
  rw [ae_iff]
  have hpre : {ω : ℕ → (Fin N → S) × (Fin N → A) | ¬ (ω 0).1 = s₀} =
      (fun ω ↦ ω 0) ⁻¹' {p : (Fin N → S) × (Fin N → A) | p.1 ≠ s₀} := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete, hmap,
    PMF.toMeasure_apply_eq_zero_iff (initPMF M π s₀) MeasurableSet.of_discrete, Set.disjoint_left]
  rintro ⟨s, a⟩ hsup hs
  rw [PMF.mem_support_iff, initPMF_apply] at hsup
  simp only [Set.mem_ofPred_eq] at hs; simp only [hs, ↓reduceIte] at hsup; exact hsup rfl

/-- Under any policy `π`, hard budget constraints hold almost surely at every time step `t`. -/
theorem pathLaw_ae_isFeasibleAction (M : WCMDP S A N K) (π : HistoryPolicy M) (s₀ : Fin N → S)
    (t : ℕ) :
    ∀ᵐ ω ∂M.pathLaw π s₀, M.IsFeasibleAction (ω t).1 (ω t).2 := by
  rw [ae_iff]
  induction t with
  | zero =>
    have hmap : (M.pathLaw π s₀).map (fun ω ↦ ω 0) = (initPMF M π s₀).toMeasure := by
      rw [pathLaw_eq_trajMeasure]
      exact trajMeasure_map_eval_zero (initPMF M π s₀).toMeasure _
    have hpre : {ω : ℕ → (Fin N → S) × (Fin N → A) | ¬ M.IsFeasibleAction (ω 0).1 (ω 0).2} =
        (fun ω ↦ ω 0) ⁻¹' {p : (Fin N → S) × (Fin N → A) | ¬ M.IsFeasibleAction p.1 p.2} := rfl
    rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) MeasurableSet.of_discrete, hmap,
      PMF.toMeasure_apply_eq_zero_iff (initPMF M π s₀) MeasurableSet.of_discrete, Set.disjoint_left]
    rintro ⟨s, a⟩ hsup hnot
    rw [PMF.mem_support_iff, initPMF_apply] at hsup
    simp only [Set.mem_ofPred_eq] at hnot
    split_ifs at hsup with hs
    · rcases hs with rfl
      have hp : a ∈ (π.actionPMF 0 Fin.elim0 s).support := by rw [PMF.mem_support_iff]; exact hsup
      exact hnot (π.feasible 0 Fin.elim0 s a hp)
    · exact hsup rfl
  | succ t _ =>
    have hcomp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite
      (X := fun _ ↦ (Fin N → S) × (Fin N → A))
      (μ₀ := (initPMF M π s₀).toMeasure) (κ := fun n ↦ Kernel.ofPMF (stepPMF M π n)) t
    set E : Set ((Fin N → S) × (Fin N → A)) := {p | ¬ M.IsFeasibleAction p.1 p.2}
    have hpre : {ω : ℕ → (Fin N → S) × (Fin N → A) |
          ¬ M.IsFeasibleAction (ω (t + 1)).1 (ω (t + 1)).2} =
        (fun ω ↦ (frestrictLe t ω, ω (t + 1))) ⁻¹' (Set.univ ×ˢ E) := by
      ext ω; simp [E]
    have hpairm : Measurable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
        (frestrictLe t ω, ω (t + 1))) :=
      (measurable_frestrictLe t).prodMk (measurable_pi_apply (t + 1))
    rw [hpre, ← Measure.map_apply hpairm (MeasurableSet.univ.prod MeasurableSet.of_discrete),
      pathLaw_eq_trajMeasure, ← hcomp,
      Measure.compProd_apply_prod MeasurableSet.univ MeasurableSet.of_discrete]
    refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun h ↦ ?_)
    dsimp only
    simp only [Pi.zero_apply]
    rw [Kernel.ofPMF_apply,
      PMF.toMeasure_apply_eq_zero_iff (stepPMF M π t h) MeasurableSet.of_discrete,
      Set.disjoint_left]
    rintro ⟨s', a'⟩ hsup hnot
    rw [PMF.mem_support_iff, stepPMF_apply] at hsup
    simp only [Set.mem_ofPred_eq, E] at hnot
    have hp : a' ∈ (π.actionPMF (t + 1)
        (fun k : Fin (t + 1) ↦ h ⟨k.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩) s').support := by
      rw [PMF.mem_support_iff]; exact right_ne_zero_of_mul hsup
    exact hnot (π.feasible (t + 1) _ s' a' hp)

/-- Single-arm state marginal propagation identity at step `t`:
$\mathbb{P}(S_{i, t+1} = s) = \sum_{s', a'} \mathbb{P}_i(s \mid s', a')
\mathbb{P}(S_{i,t} = s', A_{i,t} = a')$. -/
theorem pathLaw_arm_marginal_succ (M : WCMDP S A N K) (π : HistoryPolicy M) (s₀ : Fin N → S)
    (t : ℕ) (i : Fin N) (s : S) :
    (M.pathLaw π s₀).real {ω | (ω (t + 1)).1 i = s} =
      ∑ s' : S, ∑ a' : A, M.kernel i s' a' s *
        (M.pathLaw π s₀).real {ω | (ω t).1 i = s' ∧ (ω t).2 i = a'} := by
  have hcomp := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite
    (X := fun _ ↦ (Fin N → S) × (Fin N → A))
    (μ₀ := (initPMF M π s₀).toMeasure) (κ := fun n ↦ Kernel.ofPMF (stepPMF M π n)) t
  set C : Set ((Fin N → S) × (Fin N → A)) := {p | p.1 i = s}
  have hpre : {ω : ℕ → (Fin N → S) × (Fin N → A) | (ω (t + 1)).1 i = s} =
      (fun ω ↦ (frestrictLe t ω, ω (t + 1))) ⁻¹' (Set.univ ×ˢ C) := by
    ext ω; simp [C]
  have hmeas_pre : Measurable (frestrictLe (π := fun _ : ℕ ↦ (Fin N → S) × (Fin N → A)) t) :=
    measurable_frestrictLe t
  have hmeas_pair : Measurable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
      (frestrictLe t ω, ω (t + 1))) :=
    hmeas_pre.prodMk (measurable_pi_apply (t + 1))
  have hker_eval (h : Finset.Iic t → (Fin N → S) × (Fin N → A)) :
      ((Kernel.ofPMF (stepPMF M π t)) h C).toReal =
        M.kernel i ((h ⟨t, Finset.mem_Iic.2 le_rfl⟩).1 i)
          ((h ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 i) s := by
    rw [Kernel.ofPMF_apply, PMF.toMeasure_apply_fintype,
      ENNReal.toReal_sum (fun x _ ↦ by
        by_cases hx : x ∈ C
        · simp [hx, (stepPMF M π t h).apply_ne_top x]
        · simp [hx])]
    simp_rw [Set.indicator_apply, apply_ite ENNReal.toReal, ENNReal.toReal_zero]
    have hsum_a : ∀ u : Fin N → S, (∑ a : Fin N → A, if u i = s then
        (stepPMF M π t h (u, a)).toReal else 0) =
        if u i = s then (M.nextStatePMF (h ⟨t, Finset.mem_Iic.2 le_rfl⟩).1
          (h ⟨t, Finset.mem_Iic.2 le_rfl⟩).2 u).toReal else 0 := fun u ↦ by
      by_cases hu : u i = s
      · simp only [hu, ↓reduceIte, stepPMF_apply, ENNReal.toReal_mul, ← Finset.mul_sum]
        have hact : (∑ a : Fin N → A, (π.actionPMF (t + 1)
            (fun k : Fin (t + 1) ↦
              h ⟨k.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩) u a).toReal) = 1 := by
          have hs1 : (∑ a : Fin N → A, π.actionPMF (t + 1)
              (fun k : Fin (t + 1) ↦
                h ⟨k.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩) u a) = 1 :=
            (tsum_fintype _).symm.trans (π.actionPMF (t + 1) _ u).tsum_coe
          have hs2 := congrArg ENNReal.toReal hs1
          rwa [ENNReal.toReal_sum (fun a _ ↦ (π.actionPMF (t + 1) _ u).apply_ne_top a),
            ENNReal.toReal_one] at hs2
        rw [hact, mul_one]
      · simp [hu]
    rw [Fintype.sum_prod_type]
    simp_rw [show ∀ (u : Fin N → S) (a : Fin N → A), ((u, a) ∈ C) = (u i = s) from fun _ _ ↦ rfl]
    simp_rw [hsum_a]
    exact M.sum_nextStatePMF_coord _ _ i s
  have hLHS : (M.pathLaw π s₀).real {ω | (ω (t + 1)).1 i = s} =
      ∫ ω, M.kernel i ((ω t).1 i) ((ω t).2 i) s ∂M.pathLaw π s₀ := by
    have haemeas : AEMeasurable
        (fun a : ℕ → (Fin N → S) × (Fin N → A) ↦
          (Kernel.ofPMF (stepPMF M π t)) (frestrictLe t a) C)
        (M.pathLaw π s₀) := by
      rw [pathLaw_eq_trajMeasure]
      exact ((Kernel.measurable_coe (Kernel.ofPMF (stepPMF M π t))
        (MeasurableSet.of_discrete (s := C))).comp hmeas_pre).aemeasurable
    have hint_eq := integral_toReal haemeas (.of_forall fun ω ↦ measure_lt_top _ _)
    rw [pathLaw_eq_trajMeasure] at hint_eq
    rw [Measure.real, hpre,
      ← Measure.map_apply hmeas_pair (MeasurableSet.univ.prod MeasurableSet.of_discrete),
      pathLaw_eq_trajMeasure, ← hcomp,
      Measure.compProd_apply_prod MeasurableSet.univ MeasurableSet.of_discrete,
      setLIntegral_univ,
      lintegral_map (Kernel.measurable_coe _ MeasurableSet.of_discrete) hmeas_pre,
      ← hint_eq]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact hker_eval (frestrictLe t ω)
  rw [hLHS]
  have hint := integral_comp_fintype (μ := M.pathLaw π s₀)
    (X := fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ ((ω t).1 i, (ω t).2 i))
    (((measurable_pi_apply i).comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply t))))
    (fun p : S × A ↦ M.kernel i p.1 p.2 s)
  rw [hint, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [mul_comm]
  congr 2
  ext ω
  simp [Prod.ext_iff]

/-- Finite-horizon expected average reward per arm over `t = 0, ..., T - 1`. -/
noncomputable def finiteHorizonAvgReward (M : WCMDP S A N K) (π : HistoryPolicy M)
    (s₀ : Fin N → S) (T : ℕ) : ℝ :=
  (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (1 / (N : ℝ)) *
    ∑ i : Fin N, ∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i) ∂M.pathLaw π s₀

lemma finiteHorizonAvgReward_def (M : WCMDP S A N K) (π : HistoryPolicy M)
    (s₀ : Fin N → S) (T : ℕ) :
    M.finiteHorizonAvgReward π s₀ T =
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, (1 / (N : ℝ)) *
        ∑ i : Fin N, ∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i) ∂M.pathLaw π s₀ := rfl

lemma abs_step_reward_le (M : WCMDP S A N K) (π : HistoryPolicy M) (s₀ : Fin N → S) (t : ℕ) :
    |(1 / (N : ℝ)) * ∑ i : Fin N,
      ∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i) ∂M.pathLaw π s₀| ≤ M.rMax := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hN)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (one_div_nonneg.mpr hN.le)).trans ?_
  have hint (i : Fin N) :
      |∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i) ∂M.pathLaw π s₀| ≤ M.rMax := by
    have hle : (∫ ω, |M.reward i ((ω t).1 i) ((ω t).2 i)| ∂M.pathLaw π s₀) ≤
        ∫ _ω, M.rMax ∂M.pathLaw π s₀ :=
      integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
        (integrable_const M.rMax)
        (.of_forall fun ω ↦ M.abs_reward_le_rMax i ((ω t).1 i) ((ω t).2 i))
    have hc : (∫ _ω, M.rMax ∂M.pathLaw π s₀) = M.rMax := by simp
    exact (abs_integral_le_integral_abs).trans (hle.trans_eq hc)
  calc
    (1 / (N : ℝ)) * ∑ i : Fin N, |∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i) ∂M.pathLaw π s₀|
        ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, M.rMax :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hint i) (one_div_nonneg.mpr hN.le)
    _ = M.rMax := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, one_div_mul_cancel hN.ne', one_mul]

lemma abs_finiteHorizonAvgReward_le (M : WCMDP S A N K) (π : HistoryPolicy M)
    (s₀ : Fin N → S) (T : ℕ) : |M.finiteHorizonAvgReward π s₀ T| ≤ M.rMax := by
  rw [finiteHorizonAvgReward_def]
  by_cases hT : T = 0
  · simp [hT, M.rMax_nonneg]
  · have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    rw [abs_mul, abs_of_pos (one_div_pos.mpr hTpos)]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (one_div_nonneg.mpr hTpos.le)).trans ?_
    calc
      (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
          |(1 / (N : ℝ)) * ∑ i : Fin N,
            ∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i) ∂M.pathLaw π s₀|
          ≤ (1 / (T : ℝ)) * ∑ _t ∈ Finset.range T, M.rMax :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ M.abs_step_reward_le π s₀ t)
              (one_div_nonneg.mpr hTpos.le)
      _ = M.rMax := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← mul_assoc, one_div_mul_cancel hTpos.ne', one_mul]

/-- Limsup long-run average reward $R^+(\pi, \bm{S}_0)$. -/
noncomputable def limsupAvgReward (M : WCMDP S A N K) (π : HistoryPolicy M) (s₀ : Fin N → S) : ℝ :=
  Filter.limsup (M.finiteHorizonAvgReward π s₀) Filter.atTop

lemma limsupAvgReward_def (M : WCMDP S A N K) (π : HistoryPolicy M) (s₀ : Fin N → S) :
    M.limsupAvgReward π s₀ = Filter.limsup (M.finiteHorizonAvgReward π s₀) Filter.atTop := rfl

/-- Liminf long-run average reward $R^-(\pi, \bm{S}_0)$. -/
noncomputable def liminfAvgReward (M : WCMDP S A N K) (π : HistoryPolicy M) (s₀ : Fin N → S) : ℝ :=
  Filter.liminf (M.finiteHorizonAvgReward π s₀) Filter.atTop

lemma liminfAvgReward_def (M : WCMDP S A N K) (π : HistoryPolicy M) (s₀ : Fin N → S) :
    M.liminfAvgReward π s₀ = Filter.liminf (M.finiteHorizonAvgReward π s₀) Filter.atTop := rfl

/-- Predicate asserting that the long-run average reward limit exists ($R^+ = R^-$). -/
def HasAvgReward (M : WCMDP S A N K) (π : HistoryPolicy M) (s₀ : Fin N → S) : Prop :=
  M.limsupAvgReward π s₀ = M.liminfAvgReward π s₀

lemma hasAvgReward_def (M : WCMDP S A N K) (π : HistoryPolicy M) (s₀ : Fin N → S) :
    M.HasAvgReward π s₀ = (M.limsupAvgReward π s₀ = M.liminfAvgReward π s₀) := rfl

/-- Long-run average reward $R(\pi, \bm{S}_0)$ when the limit exists. -/
noncomputable def avgReward (M : WCMDP S A N K) (π : HistoryPolicy M) (s₀ : Fin N → S) : ℝ :=
  Filter.limUnder Filter.atTop (M.finiteHorizonAvgReward π s₀)

lemma avgReward_def (M : WCMDP S A N K) (π : HistoryPolicy M) (s₀ : Fin N → S) :
    M.avgReward π s₀ = Filter.limUnder Filter.atTop (M.finiteHorizonAvgReward π s₀) := rfl

lemma finiteHorizonAvgReward_isBoundedUnder (M : WCMDP S A N K) (π : HistoryPolicy M)
    (s₀ : Fin N → S) :
    IsBoundedUnder (· ≤ ·) atTop (M.finiteHorizonAvgReward π s₀) ∧
      IsBoundedUnder (· ≥ ·) atTop (M.finiteHorizonAvgReward π s₀) :=
  ⟨isBoundedUnder_of_eventually_le
      (Eventually.of_forall fun T ↦ (abs_le.mp (M.abs_finiteHorizonAvgReward_le π s₀ T)).2),
   isBoundedUnder_of_eventually_ge
      (Eventually.of_forall fun T ↦ (abs_le.mp (M.abs_finiteHorizonAvgReward_le π s₀ T)).1)⟩

lemma liminfAvgReward_le_limsupAvgReward (M : WCMDP S A N K) (π : HistoryPolicy M)
    (s₀ : Fin N → S) : M.liminfAvgReward π s₀ ≤ M.limsupAvgReward π s₀ :=
  liminf_le_limsup (M.finiteHorizonAvgReward_isBoundedUnder π s₀).1
    (M.finiteHorizonAvgReward_isBoundedUnder π s₀).2

lemma hasAvgReward_of_tendsto (M : WCMDP S A N K) {π : HistoryPolicy M} {s₀ : Fin N → S} {L : ℝ}
    (h : Tendsto (M.finiteHorizonAvgReward π s₀) atTop (𝓝 L)) : M.HasAvgReward π s₀ := by
  rw [HasAvgReward, limsupAvgReward, liminfAvgReward, h.limsup_eq, h.liminf_eq]

lemma HasAvgReward.avgReward_eq_limsup {M : WCMDP S A N K} {π : HistoryPolicy M} {s₀ : Fin N → S}
    (h : M.HasAvgReward π s₀) : M.avgReward π s₀ = M.limsupAvgReward π s₀ :=
  (tendsto_of_liminf_eq_limsup h.symm rfl
    (M.finiteHorizonAvgReward_isBoundedUnder π s₀).1
    (M.finiteHorizonAvgReward_isBoundedUnder π s₀).2).limUnder_eq

lemma HasAvgReward.avgReward_eq_liminf {M : WCMDP S A N K} {π : HistoryPolicy M} {s₀ : Fin N → S}
    (h : M.HasAvgReward π s₀) : M.avgReward π s₀ = M.liminfAvgReward π s₀ :=
  h.avgReward_eq_limsup.trans h

/-- Optimal long-run average reward $R^*(N, \bm{S}_0)$ over all feasible history-dependent
policies. -/
noncomputable def optimalAvgReward (M : WCMDP S A N K) (s₀ : Fin N → S) : ℝ :=
  sSup (Set.range fun π : HistoryPolicy M ↦ M.liminfAvgReward π s₀)

lemma optimalAvgReward_def (M : WCMDP S A N K) (s₀ : Fin N → S) :
    M.optimalAvgReward s₀ = sSup (Set.range fun π : HistoryPolicy M ↦ M.liminfAvgReward π s₀) :=
  rfl

lemma liminfAvgReward_le_optimalAvgReward (M : WCMDP S A N K) (π : HistoryPolicy M)
    (s₀ : Fin N → S) :
    M.liminfAvgReward π s₀ ≤ M.optimalAvgReward s₀ := by
  refine le_csSup ⟨M.rMax, ?_⟩ ⟨π, rfl⟩
  rintro _ ⟨π', rfl⟩
  exact (M.liminfAvgReward_le_limsupAvgReward π' s₀).trans
    (limsup_le_of_le (M.finiteHorizonAvgReward_isBoundedUnder π' s₀).2.isCoboundedUnder_le
      (Eventually.of_forall fun T : ℕ ↦ (abs_le.mp (M.abs_finiteHorizonAvgReward_le π' s₀ T)).2))

lemma optimalAvgReward_le_of_forall (M : WCMDP S A N K) {s₀ : Fin N → S} {B : ℝ}
    (h : ∀ π : HistoryPolicy M, M.liminfAvgReward π s₀ ≤ B) :
    M.optimalAvgReward s₀ ≤ B := by
  let π₀ : HistoryPolicy M := ⟨fun _ _ _ ↦ PMF.pure (fun _ ↦ M.zeroAction), fun _ _ s a ha ↦ by
    rw [PMF.support_pure, Set.mem_singleton_iff] at ha
    subst ha
    exact M.isFeasibleAction_zeroAction s⟩
  exact csSup_le ⟨_, ⟨π₀, rfl⟩⟩ (by rintro _ ⟨π, rfl⟩; exact h π)

/-- Every stationary Markov policy induces a homogeneous Markov chain on
`(Fin N → S) × (Fin N → A)` and therefore possesses a well-defined long-run average reward
($R^+ = R^-$). -/
theorem stationaryPolicy_hasAvgReward (M : WCMDP S A N K) (π : StationaryPolicy M)
    (s₀ : Fin N → S) :
    M.HasAvgReward π.toHistoryPolicy s₀ := by
  let κ : Kernel ((Fin N → S) × (Fin N → A)) ((Fin N → S) × (Fin N → A)) :=
    Kernel.ofPMF fun p ↦ (M.nextStatePMF p.1 p.2).bind fun s' ↦
      (π.actionPMF s').map fun a' ↦ (s', a')
  have hpath : M.pathLaw π.toHistoryPolicy s₀ =
      markovChainLaw (initPMF M π.toHistoryPolicy s₀).toMeasure κ := by
    refine Measure.eq_markovChainLaw (initPMF M π.toHistoryPolicy s₀).toMeasure κ ?_ fun n ↦ ?_
    · rw [pathLaw_eq_trajMeasure]
      exact trajMeasure_map_eval_zero (initPMF M π.toHistoryPolicy s₀).toMeasure _
    · have h1 := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure_of_sFinite
        (X := fun _ ↦ (Fin N → S) × (Fin N → A))
        (μ₀ := (initPMF M π.toHistoryPolicy s₀).toMeasure)
        (κ := fun t ↦ Kernel.ofPMF (stepPMF M π.toHistoryPolicy t)) n
      rw [← pathLaw_eq_trajMeasure] at h1
      have hker : stepPMF M π.toHistoryPolicy n =
          fun h ↦ (M.nextStatePMF (h ⟨n, Finset.mem_Iic.2 le_rfl⟩).1
            (h ⟨n, Finset.mem_Iic.2 le_rfl⟩).2).bind fun s' ↦
            (π.actionPMF s').map fun a' ↦ (s', a') := rfl
      refine Measure.ext_prod fun {E₁ E₂} hE₁ hE₂ ↦ ?_
      have hpre : Measurable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
          fun i : Fin (n + 1) ↦ ω i.1) := by fun_prop
      have hfr : Measurable (frestrictLe (π := fun _ : ℕ ↦ (Fin N → S) × (Fin N → A)) n) :=
        measurable_frestrictLe n
      have hprojm : Measurable (fun h : Finset.Iic n → (Fin N → S) × (Fin N → A) ↦
          fun i : Fin (n + 1) ↦ h ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩) := by fun_prop
      let g : (Finset.Iic n → (Fin N → S) × (Fin N → A)) × ((Fin N → S) × (Fin N → A)) →
          (Fin (n + 1) → (Fin N → S) × (Fin N → A)) × ((Fin N → S) × (Fin N → A)) :=
        Prod.map (fun h (i : Fin (n + 1)) ↦ h ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩) id
      have hgm : Measurable g :=
        (hprojm.comp measurable_fst).prodMk (measurable_id.comp measurable_snd)
      have hpair_eq : (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
            ((fun i : Fin (n + 1) ↦ ω i.1), ω (n + 1))) =
          g ∘ (fun ω ↦ (frestrictLe n ω, ω (n + 1))) := rfl
      rw [Measure.compProd_apply_prod hE₁ hE₂,
        setLIntegral_map hE₁ (Kernel.measurable_coe _ hE₂) hpre, hpair_eq,
        ← Measure.map_map hgm (hfr.prodMk (measurable_pi_apply (n + 1))),
        ← h1, Measure.map_apply hgm (hE₁.prod hE₂)]
      have hpre2 : g ⁻¹' (E₁ ×ˢ E₂) =
          ((fun h (i : Fin (n + 1)) ↦
            h ⟨i.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 i.2)⟩) ⁻¹' E₁) ×ˢ E₂ := by
        ext ⟨h, y⟩; simp [g]
      rw [hpre2, Measure.compProd_apply_prod (hE₁.preimage hprojm) hE₂,
        setLIntegral_map (hE₁.preimage hprojm) (Kernel.measurable_coe _ hE₂) hfr]
      exact setLIntegral_congr_fun (by measurability) fun ω _ ↦ by
        simp [Kernel.ofPMF_apply, hker, κ]
  let f : (Fin N → S) × (Fin N → A) → ℝ :=
    fun p ↦ (1 / (N : ℝ)) * ∑ i : Fin N, M.reward i (p.1 i) (p.2 i)
  obtain ⟨L, hL⟩ := exists_tendsto_cesaro_integral_markovChainLaw
    (initPMF M π.toHistoryPolicy s₀).toMeasure κ f
  refine M.hasAvgReward_of_tendsto (L := L) (hL.congr fun T ↦ ?_)
  rw [finiteHorizonAvgReward_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← hpath]
  simp only [f]
  rw [integral_const_mul]
  congr 1
  exact integral_finsetSum _ (fun i _ ↦
    integrable_comp_fintype
      (X := fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ ((ω t).1 i, (ω t).2 i))
      (((measurable_pi_apply i).comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply t))))
      (fun p : S × A ↦ M.reward i p.1 p.2))
end PathLawProperties
end TrajectoryAndReward

/-! ### 3. Fluid Linear Programming (LP) Relaxation -/

section LPRelaxation

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

/-- Feasibility predicate for the fluid LP relaxation (`eq:lp`). -/
def IsLPFeasible (M : WCMDP S A N K) (y : Fin N → S → A → ℝ) : Prop :=
  (∀ i s a, 0 ≤ y i s a) ∧
  (∀ i, ∑ s : S, ∑ a : A, y i s a = 1) ∧
  (∀ i s, ∑ s' : S, ∑ a' : A, M.kernel i s' a' s * y i s' a' = ∑ a : A, y i s a) ∧
  (∀ k : Fin K, (1 / (N : ℝ)) * ∑ i : Fin N, ∑ s : S, ∑ a : A,
    y i s a * M.cost k i s a ≤ M.budget k)

lemma isLPFeasible_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ) :
    M.IsLPFeasible y = ((∀ i s a, 0 ≤ y i s a) ∧ (∀ i, ∑ s : S, ∑ a : A, y i s a = 1) ∧
      (∀ i s, ∑ s' : S, ∑ a' : A, M.kernel i s' a' s * y i s' a' = ∑ a : A, y i s a) ∧
      (∀ k : Fin K, (1 / (N : ℝ)) * ∑ i : Fin N, ∑ s : S, ∑ a : A,
        y i s a * M.cost k i s a ≤ M.budget k)) := rfl

lemma IsLPFeasible.nonneg {M : WCMDP S A N K} {y : Fin N → S → A → ℝ} (hy : M.IsLPFeasible y) :
    ∀ i s a, 0 ≤ y i s a := hy.1

lemma IsLPFeasible.sum_eq_one {M : WCMDP S A N K} {y : Fin N → S → A → ℝ}
    (hy : M.IsLPFeasible y) (i : Fin N) : ∑ s : S, ∑ a : A, y i s a = 1 := hy.2.1 i

lemma IsLPFeasible.le_one {M : WCMDP S A N K} {y : Fin N → S → A → ℝ} (hy : M.IsLPFeasible y)
    (i : Fin N) (s : S) (a : A) : y i s a ≤ 1 := by
  rw [← hy.sum_eq_one i]
  exact (Finset.single_le_sum (fun a' _ ↦ hy.nonneg i s a') (Finset.mem_univ a)).trans
    (Finset.single_le_sum (fun s' _ ↦ Finset.sum_nonneg fun a' _ ↦ hy.nonneg i s' a')
      (Finset.mem_univ s))

lemma IsLPFeasible.stationarity {M : WCMDP S A N K} {y : Fin N → S → A → ℝ}
    (hy : M.IsLPFeasible y) (i : Fin N) (s : S) :
    ∑ s' : S, ∑ a' : A, M.kernel i s' a' s * y i s' a' = ∑ a : A, y i s a := hy.2.2.1 i s

lemma IsLPFeasible.budget_le {M : WCMDP S A N K} {y : Fin N → S → A → ℝ}
    (hy : M.IsLPFeasible y) (k : Fin K) :
    (1 / (N : ℝ)) * ∑ i : Fin N, ∑ s : S, ∑ a : A, y i s a * M.cost k i s a ≤ M.budget k :=
  hy.2.2.2 k

/-- Linear objective function of the fluid LP relaxation. -/
noncomputable def lpObj (M : WCMDP S A N K) (y : Fin N → S → A → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, ∑ s : S, ∑ a : A, y i s a * M.reward i s a

lemma lpObj_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ) :
    M.lpObj y = (1 / (N : ℝ)) * ∑ i : Fin N, ∑ s : S, ∑ a : A, y i s a * M.reward i s a := rfl

lemma abs_lpObj_le (M : WCMDP S A N K) {y : Fin N → S → A → ℝ} (hy : M.IsLPFeasible y) :
    |M.lpObj y| ≤ M.rMax := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [lpObj_def, abs_mul, abs_of_pos (one_div_pos.mpr hN)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (one_div_nonneg.mpr hN.le)).trans ?_
  have harm (i : Fin N) : |∑ s : S, ∑ a : A, y i s a * M.reward i s a| ≤ M.rMax := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ s : S, |∑ a : A, y i s a * M.reward i s a|
          ≤ ∑ s : S, ∑ a : A, |y i s a * M.reward i s a| :=
            Finset.sum_le_sum fun s _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s : S, ∑ a : A, y i s a * M.rMax :=
            Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦ by
              rw [abs_mul, abs_of_nonneg (hy.nonneg i s a)]
              exact mul_le_mul_of_nonneg_left (M.abs_reward_le_rMax i s a) (hy.nonneg i s a)
      _ = M.rMax := by simp_rw [← Finset.sum_mul, hy.sum_eq_one i, one_mul]
  calc (1 / (N : ℝ)) * ∑ i : Fin N, |∑ s : S, ∑ a : A, y i s a * M.reward i s a|
      ≤ (1 / (N : ℝ)) * ∑ _i : Fin N, M.rMax :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ harm i) (one_div_nonneg.mpr hN.le)
    _ = M.rMax := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, one_div_mul_cancel hN.ne', one_mul]

/-- Optimal value $R_N^{\mathrm{rel}}$ of the fluid LP relaxation (`eq:lp`). -/
noncomputable def lpOptimalValue (M : WCMDP S A N K) : ℝ :=
  sSup (M.lpObj '' {y | M.IsLPFeasible y})

lemma lpOptimalValue_def (M : WCMDP S A N K) :
    M.lpOptimalValue = sSup (M.lpObj '' {y | M.IsLPFeasible y}) := rfl

lemma lpObj_le_lpOptimalValue (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    (hy : M.IsLPFeasible y) : M.lpObj y ≤ M.lpOptimalValue := by
  refine le_csSup ⟨M.rMax, ?_⟩ ⟨y, hy, rfl⟩
  rintro _ ⟨y', hy', rfl⟩; exact (abs_le.mp (M.abs_lpObj_le hy')).2

/-- Predicate asserting that `y` is an optimal solution to the fluid LP relaxation (`eq:lp`). -/
def IsOptimalLPSolution (M : WCMDP S A N K) (y : Fin N → S → A → ℝ) : Prop :=
  M.IsLPFeasible y ∧ M.lpObj y = M.lpOptimalValue

lemma isOptimalLPSolution_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ) :
    M.IsOptimalLPSolution y = (M.IsLPFeasible y ∧ M.lpObj y = M.lpOptimalValue) := rfl

lemma IsOptimalLPSolution.isLPFeasible {M : WCMDP S A N K} {y : Fin N → S → A → ℝ}
    (hy : M.IsOptimalLPSolution y) : M.IsLPFeasible y := hy.1

lemma IsOptimalLPSolution.lpObj_eq {M : WCMDP S A N K} {y : Fin N → S → A → ℝ}
    (hy : M.IsOptimalLPSolution y) : M.lpObj y = M.lpOptimalValue := hy.2

/-- Every finite-state stochastic matrix has a stationary probability distribution. -/
private theorem exists_stationary_of_isStochasticMatrix {α : Type*} [Fintype α] [Nonempty α]
    {P : Matrix α α ℝ} (hP : ProbabilityTheory.IsStochasticMatrix P) :
    ∃ μ : α → ℝ, (∀ s, 0 ≤ μ s) ∧ (∑ s, μ s = 1) ∧ (∀ s, ∑ s', μ s' * P s' s = μ s) := by
  classical
  obtain ⟨s₀⟩ := ‹Nonempty α›
  let u : ℕ → α → ℝ := fun T s ↦ (1 / ((T + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (T + 1), (P ^ t) s₀ s
  have hpow_nn : ∀ (t : ℕ) (x y : α), 0 ≤ (P ^ t) x y := fun t ↦ by
    induction t with
    | zero => intro x y; by_cases h : x = y <;> simp [h]
    | succ t ih =>
      intro x y; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (ih x z) (hP.nonneg z y)
  have hpow_row : ∀ (t : ℕ) (x : α), ∑ y : α, (P ^ t) x y = 1 := fun t ↦ by
    induction t with
    | zero => intro x; simp [Matrix.one_apply]
    | succ t ih =>
      intro x; simp_rw [pow_succ, Matrix.mul_apply]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hP.row_sum, mul_one]; exact ih x
  have hu_mem : ∀ T : ℕ, u T ∈ Set.pi Set.univ fun _ : α ↦ Set.Icc (0 : ℝ) 1 := fun T s _ ↦ by
    have hTpos : (0 : ℝ) < (T + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos T)
    refine ⟨mul_nonneg (one_div_nonneg.mpr hTpos.le)
      (Finset.sum_nonneg fun t _ ↦ hpow_nn t s₀ s), ?_⟩
    change (1 / ((T + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (T + 1), (P ^ t) s₀ s ≤ 1
    rw [one_div, inv_mul_le_iff₀ hTpos, mul_one]
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun t _ ↦ ?_).trans_eq (by simp)
    rw [← hpow_row t s₀]; exact Finset.single_le_sum (fun y _ ↦ hpow_nn t s₀ y) (Finset.mem_univ s)
  obtain ⟨μ, hμ_mem, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_univ_pi fun _ : α ↦ isCompact_Icc).tendsto_subseq hu_mem
  have hcoord : ∀ s : α, Tendsto (fun k ↦ u (φ k) s) atTop (𝓝 (μ s)) := tendsto_pi_nhds.mp hφ_lim
  refine ⟨μ, fun s ↦ (hμ_mem s (Set.mem_univ s)).1, ?_, fun s ↦ ?_⟩
  · have hsum_u : ∀ T : ℕ, ∑ s : α, u T s = 1 := fun T ↦ by
      have hTpos : (0 : ℝ) < (T + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos T)
      simp only [u, ← Finset.mul_sum]; rw [Finset.sum_comm]; simp_rw [hpow_row]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_div]
      exact inv_mul_cancel₀ hTpos.ne'
    exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ fun s _ ↦ hcoord s)
      (tendsto_const_nhds.congr fun k ↦ (hsum_u (φ k)).symm)
  · have hLHS : Tendsto (fun k ↦ ∑ s' : α, u (φ k) s' * P s' s)
        atTop (𝓝 (∑ s' : α, μ s' * P s' s)) :=
      tendsto_finsetSum Finset.univ fun s' _ ↦ (hcoord s').mul_const (P s' s)
    have hu_eq : ∀ T s, u T s =
        (1 / ((T + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (T + 1), (P ^ t) s₀ s := fun _ _ ↦ rfl
    have hdiff : ∀ T : ℕ, (∑ s' : α, u T s' * P s' s) - u T s =
        (1 / ((T + 1 : ℕ) : ℝ)) * ((P ^ (T + 1)) s₀ s - (P ^ 0) s₀ s) := fun T ↦ by
      have h1 : (∑ s' : α, u T s' * P s' s) =
          (1 / ((T + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (T + 1), (P ^ (t + 1)) s₀ s := by
        simp only [hu_eq, Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun t _ ↦ by rw [← Finset.mul_sum, pow_succ, Matrix.mul_apply]
      rw [h1, hu_eq T s, ← mul_sub, ← Finset.sum_sub_distrib,
        Finset.sum_range_sub (fun t ↦ (P ^ t) s₀ s) (T + 1)]
    have hzero : Tendsto (fun k ↦ (∑ s' : α, u (φ k) s' * P s' s) - u (φ k) s) atTop (𝓝 0) := by
      simp_rw [hdiff]
      have hidx : Tendsto (fun k : ℕ ↦ φ k + 1) atTop atTop :=
        (Filter.tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop
      refine squeeze_zero_norm (fun k ↦ ?_) ((tendsto_const_div_atTop_nhds_zero_nat 2).comp hidx)
      have hkpos : (0 : ℝ) < (φ k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos (φ k))
      rw [Function.comp_apply, norm_mul, norm_div, norm_one, Real.norm_natCast,
        one_div, inv_mul_eq_div, div_le_div_iff_of_pos_right hkpos]
      have hle1 : |(P ^ (φ k + 1)) s₀ s| ≤ 1 := by
        rw [abs_of_nonneg (hpow_nn _ _ _), ← hpow_row (φ k + 1) s₀]
        exact Finset.single_le_sum (fun y _ ↦ hpow_nn (φ k + 1) s₀ y) (Finset.mem_univ s)
      have hle0 : |(P ^ 0) s₀ s| ≤ 1 := by by_cases h : s₀ = s <;> simp [h]
      exact (norm_sub_le _ _).trans ((add_le_add hle1 hle0).trans_eq (by norm_num))
    exact sub_eq_zero.mp (tendsto_nhds_unique (hLHS.sub (hcoord s)) hzero)

/-- The fluid LP relaxation always admits an optimal solution when `S` is nonempty. -/
theorem exists_isOptimalLPSolution (M : WCMDP S A N K) [Nonempty S] :
    ∃ y, M.IsOptimalLPSolution y := by
  classical
  have hzero_feas : ∃ y₀, M.IsLPFeasible y₀ := by
    have hex : ∀ i : Fin N, ∃ μ : S → ℝ,
        (∀ s, 0 ≤ μ s) ∧ (∑ s, μ s = 1) ∧
        (∀ s, ∑ s', μ s' * M.kernel i s' M.zeroAction s = μ s) := fun i ↦
      exists_stationary_of_isStochasticMatrix
        ⟨fun s s' ↦ M.kernel_nonneg i s M.zeroAction s',
         fun s ↦ M.kernel_sum_eq_one i s M.zeroAction⟩
    choose μ hμ_nn hμ_sum hμ_stat using hex
    refine ⟨fun i s a ↦ if a = M.zeroAction then μ i s else 0, ?_, ?_, ?_, ?_⟩
    · intro i s a; dsimp only; split_ifs with h <;> simp [hμ_nn i s]
    · intro i; simp [hμ_sum i]
    · intro i s
      have h1 : (∑ s' : S, ∑ a' : A, M.kernel i s' a' s *
          (if a' = M.zeroAction then μ i s' else 0)) =
          ∑ s' : S, μ i s' * M.kernel i s' M.zeroAction s :=
        Finset.sum_congr rfl fun s' _ ↦ by simp [mul_comm]
      rw [h1, hμ_stat i s]; simp
    · intro k
      have h0 : (∑ i : Fin N, ∑ s : S, ∑ a : A,
          (if a = M.zeroAction then μ i s else 0) * M.cost k i s a) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun s _ ↦ by simp [M.cost_zeroAction]
      rw [h0, mul_zero]; exact (M.budget_pos k).le
  let F : Set (Fin N → S → A → ℝ) := {y | M.IsLPFeasible y}
  have hF_sub : F ⊆ Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦
      Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := fun y hy i _ s _ a _ ↦
    ⟨hy.nonneg i s a, hy.le_one i s a⟩
  have hcoordCont (i : Fin N) (s : S) (a : A) :
      Continuous fun y : Fin N → S → A → ℝ ↦ y i s a :=
    (continuous_apply a).comp ((continuous_apply s).comp (continuous_apply i))
  have hF_closed : IsClosed F := by
    have heq : F =
        (⋂ i, ⋂ s, ⋂ a, {y : Fin N → S → A → ℝ | 0 ≤ y i s a}) ∩
        (⋂ i, {y | ∑ s : S, ∑ a : A, y i s a = 1}) ∩
        (⋂ i, ⋂ s, {y | ∑ s' : S, ∑ a' : A, M.kernel i s' a' s * y i s' a' =
          ∑ a : A, y i s a}) ∩
        (⋂ k, {y | (1 / (N : ℝ)) * ∑ i : Fin N, ∑ s : S, ∑ a : A,
          y i s a * M.cost k i s a ≤ M.budget k}) := by
      ext y; simp [F, IsLPFeasible, and_assoc]
    rw [heq]
    exact (((isClosed_iInter fun i ↦ isClosed_iInter fun s ↦ isClosed_iInter fun a ↦
      isClosed_le continuous_const (hcoordCont i s a)).inter
      (isClosed_iInter fun i ↦ isClosed_eq (continuous_finsetSum Finset.univ fun s _ ↦
        continuous_finsetSum Finset.univ fun a _ ↦ hcoordCont i s a) continuous_const)).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun s ↦ isClosed_eq
        (continuous_finsetSum Finset.univ fun s' _ ↦ continuous_finsetSum Finset.univ fun a' _ ↦
          continuous_const.mul (hcoordCont i s' a'))
        (continuous_finsetSum Finset.univ fun a _ ↦ hcoordCont i s a))).inter
      (isClosed_iInter fun k ↦ isClosed_le (continuous_const.mul
        (continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun s _ ↦
          continuous_finsetSum Finset.univ fun a _ ↦
            (hcoordCont i s a).mul continuous_const)) continuous_const)
  have hF_compact : IsCompact F :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_Icc).of_isClosed_subset hF_closed hF_sub
  have hcont : ContinuousOn M.lpObj F :=
    (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun s _ ↦
        continuous_finsetSum Finset.univ fun a _ ↦
          (hcoordCont i s a).mul continuous_const)).continuousOn
  obtain ⟨y, hyF, hyMax⟩ := hF_compact.exists_isMaxOn hzero_feas hcont
  refine ⟨y, hyF, le_antisymm (M.lpObj_le_lpOptimalValue hyF) ?_⟩
  exact csSup_le ⟨_, ⟨y, hyF, rfl⟩⟩ (by rintro _ ⟨y', hy', rfl⟩; exact hyMax hy')

/-- **LP relaxation upper bound:**
For any history-dependent feasible policy `π` and initial state `s₀`, the long-run average reward
(even in `limsup` sense) is bounded above by the LP optimal value $R_N^{\mathrm{rel}}$. -/
theorem lp_upper_bound (M : WCMDP S A N K) (π : HistoryPolicy M) (s₀ : Fin N → S)
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    M.limsupAvgReward π s₀ ≤ M.lpOptimalValue := by
  obtain ⟨φ, hφ_lim, hφ_atTop⟩ :=
    exists_seq_tendsto_limsup (u := M.finiteHorizonAvgReward π s₀)
      (M.finiteHorizonAvgReward_isBoundedUnder π s₀).2.isCoboundedUnder_le
      (M.finiteHorizonAvgReward_isBoundedUnder π s₀).1
  let P := M.pathLaw π s₀
  obtain ⟨yBar, hyBar_eq⟩ : ∃ yBar : ℕ → Fin N → S → A → ℝ, ∀ T i s a,
      yBar T i s a = (1 / ((T + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (T + 1),
        P.real {ω | (ω t).1 i = s ∧ (ω t).2 i = a} :=
    ⟨_, fun _ _ _ _ ↦ rfl⟩
  have hyBar_mem : ∀ T : ℕ, yBar T ∈ Set.pi Set.univ fun _ : Fin N ↦
      Set.pi Set.univ fun _ : S ↦ Set.pi Set.univ fun _ : A ↦ Set.Icc (0 : ℝ) 1 := by
    intro T i _ s _ a _
    have hTpos : (0 : ℝ) < (T + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos T)
    rw [hyBar_eq]
    refine ⟨mul_nonneg (one_div_nonneg.mpr hTpos.le)
      (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg), ?_⟩
    rw [one_div, inv_mul_le_iff₀ hTpos, mul_one]
    calc
      ∑ t ∈ Finset.range (T + 1), P.real {ω | (ω t).1 i = s ∧ (ω t).2 i = a}
          ≤ ∑ _t ∈ Finset.range (T + 1), (1 : ℝ) :=
            Finset.sum_le_sum fun t _ ↦ measureReal_le_one
      _ = ((T + 1 : ℕ) : ℝ) := by simp
  obtain ⟨y, _, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
      isCompact_Icc).tendsto_subseq (fun k ↦ hyBar_mem (φ k))
  have hy_coord : ∀ i s a, Tendsto (fun k ↦ yBar (φ (ψ k)) i s a) atTop (𝓝 (y i s a)) :=
    fun i s a ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hψ_lim i) s) a
  have hT_atTop : Tendsto (fun k ↦ φ (ψ k) + 1) atTop atTop :=
    (Filter.tendsto_add_atTop_nat 1).comp (hφ_atTop.comp hψ_mono.tendsto_atTop)
  have hmeas_coord (t : ℕ) (i : Fin N) :
      Measurable (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ ((ω t).1 i, (ω t).2 i)) :=
    ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_pi_apply t))).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply t)))
  have hstep_rew (t : ℕ) (i : Fin N) (f : S → A → ℝ) :
      (∫ ω, f ((ω t).1 i) ((ω t).2 i) ∂P) =
        ∑ s : S, ∑ a : A, P.real {ω | (ω t).1 i = s ∧ (ω t).2 i = a} * f s a := by
    have hint := integral_comp_fintype (μ := P) (hmeas_coord t i) (fun p : S × A ↦ f p.1 p.2)
    rw [hint, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    congr 2; ext ω; simp [Prod.ext_iff]
  have hsum_yBar_mul : ∀ (T : ℕ) (w : Fin N → S → A → ℝ),
      (∑ i : Fin N, ∑ s : S, ∑ a : A, yBar T i s a * w i s a) =
        (1 / ((T + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (T + 1),
          ∑ i : Fin N, ∑ s : S, ∑ a : A,
            P.real {ω | (ω t).1 i = s ∧ (ω t).2 i = a} * w i s a := by
    intro T w
    have hterm : ∀ i s a, yBar T i s a * w i s a =
        (1 / ((T + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (T + 1),
          P.real {ω | (ω t).1 i = s ∧ (ω t).2 i = a} * w i s a := fun i s a ↦ by
      rw [hyBar_eq, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset A)) (t := Finset.range (T + 1)),
      Finset.sum_comm (s := (Finset.univ : Finset S)) (t := Finset.range (T + 1))]
    rw [Finset.sum_comm]
  have hy_feas : M.IsLPFeasible y := by
    refine ⟨fun i s a ↦ ge_of_tendsto (hy_coord i s a)
      (.of_forall fun k ↦ (hyBar_mem (φ (ψ k)) i (Set.mem_univ _) s (Set.mem_univ _) a
        (Set.mem_univ _)).1), fun i ↦ ?_, fun i s ↦ ?_, fun k ↦ ?_⟩
    · have hsum_yBar : ∀ T : ℕ, ∑ s : S, ∑ a : A, yBar T i s a = 1 := fun T ↦ by
        have hTpos : (0 : ℝ) < (T + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos T)
        have hstep_sum : ∀ t : ℕ, ∑ s : S, ∑ a : A,
            P.real {ω | (ω t).1 i = s ∧ (ω t).2 i = a} = 1 := fun t ↦ by
          simpa using (hstep_rew t i (fun _ _ ↦ (1 : ℝ))).symm
        simp_rw [hyBar_eq, ← Finset.mul_sum,
          Finset.sum_comm (s := (Finset.univ : Finset A)) (t := Finset.range (T + 1))]
        rw [Finset.sum_comm]; simp_rw [hstep_sum]
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_div]
        exact inv_mul_cancel₀ hTpos.ne'
      exact tendsto_nhds_unique
        (tendsto_finsetSum Finset.univ fun s _ ↦ tendsto_finsetSum Finset.univ fun a _ ↦
          hy_coord i s a)
        (tendsto_const_nhds.congr fun k ↦ (hsum_yBar (φ (ψ k))).symm)
    · have hLHS : Tendsto
          (fun k ↦ ∑ s' : S, ∑ a' : A, M.kernel i s' a' s * yBar (φ (ψ k)) i s' a')
          atTop (𝓝 (∑ s' : S, ∑ a' : A, M.kernel i s' a' s * y i s' a')) :=
        tendsto_finsetSum Finset.univ fun s' _ ↦ tendsto_finsetSum Finset.univ fun a' _ ↦
          tendsto_const_nhds.mul (hy_coord i s' a')
      have hRHS : Tendsto (fun k ↦ ∑ a : A, yBar (φ (ψ k)) i s a)
          atTop (𝓝 (∑ a : A, y i s a)) :=
        tendsto_finsetSum Finset.univ fun a _ ↦ hy_coord i s a
      have hstat_diff : ∀ T : ℕ,
          (∑ s' : S, ∑ a' : A, M.kernel i s' a' s * yBar T i s' a') - (∑ a : A, yBar T i s a) =
          (1 / ((T + 1 : ℕ) : ℝ)) *
            (P.real {ω | (ω (T + 1)).1 i = s} - P.real {ω | (ω 0).1 i = s}) := fun T ↦ by
        have h1 : (∑ s' : S, ∑ a' : A, M.kernel i s' a' s * yBar T i s' a') =
            (1 / ((T + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (T + 1),
              P.real {ω | (ω (t + 1)).1 i = s} := by
          have hterm : ∀ s' a', M.kernel i s' a' s * yBar T i s' a' =
              ∑ t ∈ Finset.range (T + 1), (1 / ((T + 1 : ℕ) : ℝ)) *
                (M.kernel i s' a' s * P.real {ω | (ω t).1 i = s' ∧ (ω t).2 i = a'}) :=
            fun s' a' ↦ by
              rw [hyBar_eq, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun t _ ↦ by ring
          simp_rw [hterm, ← Finset.mul_sum]; congr 1
          trans ∑ s' : S, ∑ a' : A, ∑ t ∈ Finset.range (T + 1),
            M.kernel i s' a' s * P.real {ω | (ω t).1 i = s' ∧ (ω t).2 i = a'}
          · exact Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun a' _ ↦
              Finset.mul_sum (Finset.range (T + 1))
                (fun t ↦ P.real {ω | (ω t).1 i = s' ∧ (ω t).2 i = a'}) (M.kernel i s' a' s)
          trans ∑ s' : S, ∑ t ∈ Finset.range (T + 1), ∑ a' : A,
            M.kernel i s' a' s * P.real {ω | (ω t).1 i = s' ∧ (ω t).2 i = a'}
          · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ ↦ (M.pathLaw_arm_marginal_succ π s₀ t i s).symm
        have h2 : (∑ a : A, yBar T i s a) =
            (1 / ((T + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (T + 1),
              P.real {ω | (ω t).1 i = s} := by
          simp_rw [hyBar_eq, ← Finset.mul_sum]; congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have hdisj : ((Finset.univ : Finset A) : Set A).PairwiseDisjoint fun a : A ↦
              {ω : ℕ → (Fin N → S) × (Fin N → A) | (ω t).1 i = s ∧ (ω t).2 i = a} := by
            intro a₁ _ a₂ _ ha; dsimp only [Function.onFun]; rw [Set.disjoint_left]
            rintro ω ⟨_, h₁⟩ ⟨_, h₂⟩; exact ha (h₁.symm.trans h₂)
          have hmeasA : ∀ a ∈ (Finset.univ : Finset A), MeasurableSet
              {ω : ℕ → (Fin N → S) × (Fin N → A) | (ω t).1 i = s ∧ (ω t).2 i = a} :=
            fun a _ ↦ ((measurableSet_singleton s).preimage
              ((measurable_pi_apply i).comp (measurable_fst.comp (measurable_pi_apply t)))).inter
              ((measurableSet_singleton a).preimage
                ((measurable_pi_apply i).comp (measurable_snd.comp (measurable_pi_apply t))))
          have hunion : (⋃ a ∈ (Finset.univ : Finset A),
              {ω : ℕ → (Fin N → S) × (Fin N → A) | (ω t).1 i = s ∧ (ω t).2 i = a}) =
              {ω : ℕ → (Fin N → S) × (Fin N → A) | (ω t).1 i = s} := by ext ω; simp
          simp_rw [Measure.real]
          rw [← ENNReal.toReal_sum (fun a _ ↦ measure_ne_top _ _),
            ← measure_biUnion_finset hdisj hmeasA, hunion]
        rw [h1, h2, ← mul_sub, ← Finset.sum_sub_distrib,
          Finset.sum_range_sub (fun t ↦ P.real {ω | (ω t).1 i = s}) (T + 1)]
      have hzero : Tendsto
          (fun k ↦ (∑ s' : S, ∑ a' : A, M.kernel i s' a' s * yBar (φ (ψ k)) i s' a') -
            (∑ a : A, yBar (φ (ψ k)) i s a)) atTop (𝓝 0) := by
        simp_rw [hstat_diff]
        refine squeeze_zero_norm (fun k ↦ ?_)
          ((tendsto_const_div_atTop_nhds_zero_nat 2).comp hT_atTop)
        have hkpos : (0 : ℝ) < (φ (ψ k) + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
        rw [Function.comp_apply, norm_mul, norm_div, norm_one, Real.norm_natCast,
          one_div, inv_mul_eq_div, div_le_div_iff_of_pos_right hkpos]
        have hb1 : ‖P.real {ω | (ω (φ (ψ k) + 1)).1 i = s}‖ ≤ 1 := by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
        have hb2 : ‖P.real {ω | (ω 0).1 i = s}‖ ≤ 1 := by
          rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
        exact (norm_sub_le _ _).trans ((add_le_add hb1 hb2).trans_eq (by norm_num))
      exact sub_eq_zero.mp (tendsto_nhds_unique (hLHS.sub hRHS) hzero)
    · have hbud_T : ∀ T : ℕ, (1 / (N : ℝ)) * ∑ i : Fin N, ∑ s : S, ∑ a : A,
          yBar T i s a * M.cost k i s a ≤ M.budget k := fun T ↦ by
        have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
        have hTpos : (0 : ℝ) < (T + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos T)
        have hstep_cost : ∀ t : ℕ, (1 / (N : ℝ)) * ∑ i : Fin N,
            ∫ ω, M.cost k i ((ω t).1 i) ((ω t).2 i) ∂P ≤ M.budget k := fun t ↦ by
          rw [one_div, inv_mul_le_iff₀ hN]
          have hint_i (i : Fin N) : Integrable
              (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦ M.cost k i ((ω t).1 i) ((ω t).2 i)) P :=
            integrable_comp_fintype (μ := P) (hmeas_coord t i) (fun p : S × A ↦ M.cost k i p.1 p.2)
          have hint_sum : Integrable
              (fun ω : ℕ → (Fin N → S) × (Fin N → A) ↦
                ∑ i : Fin N, M.cost k i ((ω t).1 i) ((ω t).2 i)) P :=
            Integrable.of_bound
              (Measurable.aestronglyMeasurable
                (Finset.measurable_sum Finset.univ fun i _ ↦
                  (measurable_of_countable (fun p : S × A ↦ M.cost k i p.1 p.2)).comp
                    (hmeas_coord t i)))
              ((N : ℝ) * M.cMax) (.of_forall fun ω ↦ by
                rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦ M.cost_nonneg k i _ _)]
                exact (Finset.sum_le_sum fun i _ ↦ M.cost_le_cMax k i _ _).trans_eq (by simp))
          calc
            ∑ i : Fin N, ∫ ω, M.cost k i ((ω t).1 i) ((ω t).2 i) ∂P
                = ∫ ω, ∑ i : Fin N, M.cost k i ((ω t).1 i) ((ω t).2 i) ∂P :=
                  (integral_finsetSum _ (fun i _ ↦ hint_i i)).symm
            _ ≤ ∫ _ω, M.budget k * N ∂P := by
                  refine integral_mono_ae hint_sum (integrable_const _) ?_
                  filter_upwards [M.pathLaw_ae_isFeasibleAction π s₀ t] with ω hω
                  exact hω k
            _ = (N : ℝ) * M.budget k := by simp [P, mul_comm]
        calc
          (1 / (N : ℝ)) * ∑ i : Fin N, ∑ s : S, ∑ a : A, yBar T i s a * M.cost k i s a
              = (1 / ((T + 1 : ℕ) : ℝ)) * ∑ t ∈ Finset.range (T + 1),
                  ((1 / (N : ℝ)) * ∑ i : Fin N,
                    ∫ ω, M.cost k i ((ω t).1 i) ((ω t).2 i) ∂P) := by
                rw [hsum_yBar_mul T (fun i s a ↦ M.cost k i s a), mul_left_comm]
                congr 1; rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ ↦ congrArg _ ?_
                simp_rw [← hstep_rew t _ (fun s a ↦ M.cost k _ s a)]
          _ ≤ (1 / ((T + 1 : ℕ) : ℝ)) * ∑ _t ∈ Finset.range (T + 1), M.budget k :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ hstep_cost t)
                  (one_div_nonneg.mpr hTpos.le)
          _ = M.budget k := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
                  ← mul_assoc, one_div_mul_cancel hTpos.ne', one_mul]
      have hlim_bud : Tendsto (fun m ↦ (1 / (N : ℝ)) * ∑ i : Fin N, ∑ s : S, ∑ a : A,
          yBar (φ (ψ m)) i s a * M.cost k i s a) atTop
          (𝓝 ((1 / (N : ℝ)) * ∑ i : Fin N, ∑ s : S, ∑ a : A, y i s a * M.cost k i s a)) :=
        tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦
          tendsto_finsetSum Finset.univ fun s _ ↦ tendsto_finsetSum Finset.univ fun a _ ↦
            (hy_coord i s a).mul_const _)
      exact le_of_tendsto hlim_bud (.of_forall fun m ↦ hbud_T (φ (ψ m)))
  have hobj_eq : ∀ T : ℕ, M.lpObj (yBar T) = M.finiteHorizonAvgReward π s₀ (T + 1) := fun T ↦ by
    rw [lpObj_def, finiteHorizonAvgReward_def, hsum_yBar_mul T M.reward, mul_left_comm]
    congr 1; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ congrArg _ ?_
    simp_rw [← hstep_rew t _ (fun s a ↦ M.reward _ s a)]; rfl
  have hlim_obj : Tendsto (fun k ↦ M.lpObj (yBar (φ (ψ k)))) atTop (𝓝 (M.lpObj y)) :=
    tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun s _ ↦ tendsto_finsetSum Finset.univ fun a _ ↦
        (hy_coord i s a).mul_const _)
  have hlim_rew : Tendsto (fun k ↦ M.finiteHorizonAvgReward π s₀ (φ (ψ k) + 1)) atTop
      (𝓝 (M.limsupAvgReward π s₀)) := by
    have hadj : Tendsto (fun k ↦ M.finiteHorizonAvgReward π s₀ (φ (ψ k) + 1) -
        M.finiteHorizonAvgReward π s₀ (φ (ψ k))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun k ↦ ?_)
        ((tendsto_const_div_atTop_nhds_zero_nat (2 * M.rMax)).comp hT_atTop)
      set T := φ (ψ k)
      have hTpos : (0 : ℝ) < (T + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos T)
      rw [Function.comp_apply]
      by_cases hT0 : T = 0
      · have h0 : M.finiteHorizonAvgReward π s₀ T = 0 := by
          rw [finiteHorizonAvgReward_def, hT0, Nat.cast_zero, div_zero, zero_mul]
        have h1 : M.finiteHorizonAvgReward π s₀ (T + 1) =
            (1 / (N : ℝ)) * ∑ i : Fin N, ∫ ω, M.reward i ((ω 0).1 i) ((ω 0).2 i) ∂P := by
          simp [finiteHorizonAvgReward_def, hT0, P]
        rw [h0, sub_zero, h1, Real.norm_eq_abs]
        exact (M.abs_step_reward_le π s₀ 0).trans (by
          have hT0' : φ (ψ k) = 0 := hT0
          have h1' : ((φ (ψ k) + 1 : ℕ) : ℝ) = 1 := by simp [hT0']
          rw [h1', div_one]; linarith [M.rMax_nonneg])
      · have hT0pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT0)
        set S_T : ℝ := ∑ t ∈ Finset.range T, (1 / (N : ℝ)) *
          ∑ i : Fin N, ∫ ω, M.reward i ((ω t).1 i) ((ω t).2 i) ∂P
        set r_T : ℝ := (1 / (N : ℝ)) *
          ∑ i : Fin N, ∫ ω, M.reward i ((ω T).1 i) ((ω T).2 i) ∂P
        have hS_bd : |S_T| ≤ T * M.rMax :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun t _ ↦ M.abs_step_reward_le π s₀ t).trans_eq (by simp))
        have hid : M.finiteHorizonAvgReward π s₀ (T + 1) - M.finiteHorizonAvgReward π s₀ T =
            (r_T - S_T / T) / ((T + 1 : ℕ) : ℝ) := by
          rw [finiteHorizonAvgReward_def, finiteHorizonAvgReward_def, Finset.sum_range_succ]
          change (1 / ((T + 1 : ℕ) : ℝ)) * (S_T + r_T) - (1 / (T : ℝ)) * S_T = _
          have hcast : ((T + 1 : ℕ) : ℝ) = (T : ℝ) + 1 := Nat.cast_succ T
          rw [hcast]; field_simp [hT0pos.ne']; ring
        rw [hid, norm_div, Real.norm_natCast, div_le_div_iff_of_pos_right hTpos, Real.norm_eq_abs]
        calc
          |r_T - S_T / T| ≤ |r_T| + |S_T / T| := abs_sub _ _
          _ = |r_T| + |S_T| / T := by rw [abs_div, abs_of_pos hT0pos]
          _ ≤ M.rMax + (T * M.rMax) / T :=
              add_le_add (M.abs_step_reward_le π s₀ T)
                (div_le_div_of_nonneg_right hS_bd hT0pos.le)
          _ = 2 * M.rMax := by rw [mul_div_cancel_left₀ _ hT0pos.ne']; ring
    simpa [limsupAvgReward] using (hφ_lim.comp hψ_mono.tendsto_atTop).add hadj
  have heq : M.limsupAvgReward π s₀ = M.lpObj y :=
    tendsto_nhds_unique hlim_rew (hlim_obj.congr fun k ↦ hobj_eq (φ (ψ k)))
  rw [heq]; exact M.lpObj_le_lpOptimalValue hy_feas

/-- Optimal value $R^*(N, \bm{S}_0)$ is bounded above by the fluid LP optimal value
$R_N^{\mathrm{rel}}$. -/
theorem optimalAvgReward_le_lpOptimalValue (M : WCMDP S A N K) (s₀ : Fin N → S)
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] :
    M.optimalAvgReward s₀ ≤ M.lpOptimalValue :=
  M.optimalAvgReward_le_of_forall fun π ↦
    (M.liminfAvgReward_le_limsupAvgReward π s₀).trans (M.lp_upper_bound π s₀)

end LPRelaxation
end WCMDP
end Papers.arxiv_2502_06072

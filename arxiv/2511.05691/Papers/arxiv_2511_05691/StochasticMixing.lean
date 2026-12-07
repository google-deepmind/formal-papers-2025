module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamara Broderick, Ali Jadbabaie, Vanessa
   Lin, Manuel Quintero, Arnab Sarker, Sean R. Sinclair, "Network and Risk Analysis of Surety
   Bonds", arXiv:2511.05691 (v2), https://arxiv.org/abs/2511.05691. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2511_05691.Stationary

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Synchronous Quantile Coupling and Mixing Time of Surety Failure Chains

This module formalizes Section 4.1 (`\label{sec:mixing_time}`, lines 23–136) of
`arXiv:2511.05691v2`:

1. **Synchronous quantile coupling and Lemma 4 (`\label{lem:one_step_expected_difference}`)**:
   optimal Bernoulli quantile coupling `bernoulliCouplingMass` with uniform-threshold law on
   `Ioc 0 1`, product coupling `syncBernoulliCoupling`, coupled Markov matrix
   `coupledTransitionMatrix`, discrepancy vector `coupledDiffVec`, and one-step contraction
   `D^{t+1} ≤ (A * W) *ᵥ D^t`.
2. **Theorem 2 (`\label{thm:mixing_time}`, `\label{eq:tmix_bound}`)**: TV contraction
   `d_TV(π, P(X^t)) ≤ n ‖(A * W)^t‖` (both `tvDistVec` and `probTvDist`), DAG mixing bound
   `t_mix(ε) ≤ d + 1`, and general logarithmic mixing bound
   `t_mix(ε) ≤ 2 + 2 / (1 - ‖(A * W)^2‖) * log (n / ε)` for `0 < ε ≤ n` (plus clamped `max 0` form
   for arbitrary `ε > 0`).

## Main declarations

- `Papers.«arxiv-2511.05691».bernoulliCouplingMass`,
  `Papers.«arxiv-2511.05691».volume_restrict_Ioc_bernoulliCouplingMass`,
  `Papers.«arxiv-2511.05691».syncBernoulliCoupling`
- `Papers.«arxiv-2511.05691».ContractorNetwork.coupledTransitionMatrix`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.coupledDiffVec`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.coupledDiffVec_succ_le`
- `Papers.«arxiv-2511.05691».ContractorNetwork.tvDistVec_stationaryDist_stateDist_le`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.probTvDist_stationaryMeasure_chainLaw_map_eval_le`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.mixingTime`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.mixingTime_le_maxPathLength_succ_of_isAcyclic`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.mixingTime_le_of_le_card`,
  `Papers.«arxiv-2511.05691».ContractorNetwork.mixingTime_le_max_log`

## Source correspondence

- `parts/stochastic_process.tex` (lines 23–136):
  `\label{thm:mixing_time}`, `\label{eq:tmix_bound}`, `\label{eq:tv_bound_l1_norm}`,
  `\label{lem:one_step_expected_difference}`, and `\label{eq:tv_bound_intermed}`.

## Formalization notes

- In Theorem 2 (`\label{eq:tmix_bound}`, `parts/stochastic_process.tex`, line 46), when `ε > n`
  we have `log (n / ε) < 0` so `2 + 2 / (1 - ‖(A * W)^2‖) * log (n / ε)` can be negative while
  `t_mix(ε) = 0`. `mixingTime_le_of_le_card` adds the natural guard `ε ≤ Fintype.card V`, and
  `mixingTime_le_max_log` gives the unrestricted `0 < ε` bound with `max 0 (Real.log (n / ε))`;
  see `README.md#formalization-notes` and `Papers/arxiv-2511.05691/Counterexamples.lean`.
-/

public section

namespace Papers.arxiv_2511_05691

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 2. Synchronous Quantile Coupling and One-Step Expected Discrepancy (Lemma 4) -/

section CouplingPrimitives

/-- Optimal 1-coordinate synchronous quantile coupling mass of `Bernoulli(p)` and `Bernoulli(q)`. -/
def bernoulliCouplingMass (p q : ℝ) (b₁ b₂ : Bool) : ℝ :=
  match b₁, b₂ with
  | true, true => min p q | true, false => max (p - q) 0
  | false, true => max (q - p) 0 | false, false => 1 - max p q
lemma bernoulliCouplingMass_def (p q : ℝ) (b₁ b₂ : Bool) :
    bernoulliCouplingMass p q b₁ b₂ = match b₁, b₂ with
      | true, true => min p q | true, false => max (p - q) 0
      | false, true => max (q - p) 0 | false, false => 1 - max p q := by rfl
@[simp, grind =] lemma bernoulliCouplingMass_true_true (p q : ℝ) :
    bernoulliCouplingMass p q true true = min p q := by rfl
@[simp, grind =] lemma bernoulliCouplingMass_true_false (p q : ℝ) :
    bernoulliCouplingMass p q true false = max (p - q) 0 := by rfl
@[simp, grind =] lemma bernoulliCouplingMass_false_true (p q : ℝ) :
    bernoulliCouplingMass p q false true = max (q - p) 0 := by rfl
@[simp, grind =] lemma bernoulliCouplingMass_false_false (p q : ℝ) :
    bernoulliCouplingMass p q false false = 1 - max p q := by rfl

lemma bernoulliCouplingMass_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b₁ b₂ : Bool) : 0 ≤ bernoulliCouplingMass p q b₁ b₂ := by
  cases b₁ <;> cases b₂ <;> simp [hp0, hp1, hq0, hq1]

/-- First marginal of `bernoulliCouplingMass p q` is `bernoulliMass p`. -/
lemma sum_bernoulliCouplingMass_right (p q : ℝ) (b₁ : Bool) :
    ∑ b₂ : Bool, bernoulliCouplingMass p q b₁ b₂ = bernoulliMass p b₁ := by
  cases b₁ <;> simp only [Fintype.sum_bool, bernoulliCouplingMass_true_true,
    bernoulliCouplingMass_true_false, bernoulliCouplingMass_false_true,
    bernoulliCouplingMass_false_false, bernoulliMass_true, bernoulliMass_false] <;>
    rcases le_total p q with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right h]; ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left h]; ring
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]; ring

/-- Second marginal of `bernoulliCouplingMass p q` is `bernoulliMass q`. -/
lemma sum_bernoulliCouplingMass_left (p q : ℝ) (b₂ : Bool) :
    ∑ b₁ : Bool, bernoulliCouplingMass p q b₁ b₂ = bernoulliMass q b₂ := by
  cases b₂ <;> simp only [Fintype.sum_bool, bernoulliCouplingMass_true_true,
    bernoulliCouplingMass_true_false, bernoulliCouplingMass_false_true,
    bernoulliCouplingMass_false_false, bernoulliMass_true, bernoulliMass_false] <;>
    rcases le_total p q with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_right h]; ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_left h]; ring
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]; ring
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h)]; ring

lemma sum_bernoulliCouplingMass (p q : ℝ) :
    ∑ b₁ : Bool, ∑ b₂ : Bool, bernoulliCouplingMass p q b₁ b₂ = 1 := by
  simp_rw [sum_bernoulliCouplingMass_right, sum_bernoulliMass]

/-- Expected absolute indicator difference under `bernoulliCouplingMass p q` equals `|p - q|`. -/
lemma sum_bernoulliCouplingMass_mul_abs_sub (p q : ℝ) :
    ∑ b₁ : Bool, ∑ b₂ : Bool, bernoulliCouplingMass p q b₁ b₂ *
      |(if b₁ then (1 : ℝ) else 0) - (if b₂ then 1 else 0)| = |p - q| := by
  rw [show ∑ b₁ : Bool, ∑ b₂ : Bool, bernoulliCouplingMass p q b₁ b₂ *
      |(if b₁ then (1 : ℝ) else 0) - (if b₂ then 1 else 0)| = max (p - q) 0 + max (q - p) 0 by
    norm_num [Fintype.sum_bool]]
  rcases le_total p q with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h),
      abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h),
      abs_of_nonneg (sub_nonneg.mpr h)]; ring

/-- Uniform-threshold representation. -/
theorem volume_restrict_Ioc_bernoulliCouplingMass {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (b₁ b₂ : Bool) :
    (Measure.restrict volume (Set.Ioc (0 : ℝ) 1)).real
      {θ : ℝ | decide (θ ≤ p) = b₁ ∧ decide (θ ≤ q) = b₂} =
      bernoulliCouplingMass p q b₁ b₂ := by
  rw [measureReal_def, Measure.restrict_apply' measurableSet_Ioc]; cases b₁ <;> cases b₂
  · rw [show {θ : ℝ | decide (θ ≤ p) = false ∧ decide (θ ≤ q) = false} ∩ Set.Ioc 0 1 =
        Set.Ioc (max p q) 1 by
      ext θ; simp only [Set.mem_inter_iff, Set.mem_ofPred, decide_eq_false_iff_not, not_le,
        Set.mem_Ioc, max_lt_iff]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hp0.trans_lt h.1.1, h.2⟩⟩,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (max_le hp1 hq1)),
      bernoulliCouplingMass_false_false]
  · rw [show {θ : ℝ | decide (θ ≤ p) = false ∧ decide (θ ≤ q) = true} ∩ Set.Ioc 0 1 =
        Set.Ioc p q by
      ext θ; simp only [Set.mem_inter_iff, Set.mem_ofPred, decide_eq_false_iff_not,
        decide_eq_true_eq, not_le, Set.mem_Ioc]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hp0.trans_lt h.1, h.2.trans hq1⟩⟩,
      Real.volume_Ioc, ENNReal.toReal_ofReal', bernoulliCouplingMass_false_true]
  · rw [show {θ : ℝ | decide (θ ≤ p) = true ∧ decide (θ ≤ q) = false} ∩ Set.Ioc 0 1 =
        Set.Ioc q p by
      ext θ; simp only [Set.mem_inter_iff, Set.mem_ofPred, decide_eq_true_eq,
        decide_eq_false_iff_not, not_le, Set.mem_Ioc]
      exact ⟨fun h ↦ ⟨h.1.2, h.1.1⟩, fun h ↦ ⟨⟨h.2, h.1⟩, hq0.trans_lt h.1, h.2.trans hp1⟩⟩,
      Real.volume_Ioc, ENNReal.toReal_ofReal', bernoulliCouplingMass_true_false]
  · rw [show {θ : ℝ | decide (θ ≤ p) = true ∧ decide (θ ≤ q) = true} ∩ Set.Ioc 0 1 =
        Set.Ioc 0 (min p q) by
      ext θ; simp only [Set.mem_inter_iff, Set.mem_ofPred, decide_eq_true_eq, Set.mem_Ioc,
        le_min_iff]
      exact ⟨fun h ↦ ⟨h.2.1, h.1.1, h.1.2⟩, fun h ↦ ⟨⟨h.2.1, h.2.2⟩, h.1, h.2.1.trans hp1⟩⟩,
      Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal (le_min hp0 hq0),
      bernoulliCouplingMass_true_true]

/-- Product synchronous Bernoulli coupling on `(V → Bool) × (V → Bool)`. -/
def syncBernoulliCoupling {V : Type*} [Fintype V] (p q : V → ℝ)
    (xy : (V → Bool) × (V → Bool)) : ℝ :=
  ∏ i : V, bernoulliCouplingMass (p i) (q i) (xy.1 i) (xy.2 i)
lemma syncBernoulliCoupling_def {V : Type*} [Fintype V] (p q : V → ℝ) :
    syncBernoulliCoupling p q =
      fun xy ↦ ∏ i : V, bernoulliCouplingMass (p i) (q i) (xy.1 i) (xy.2 i) := by rfl
@[simp, grind =] lemma syncBernoulliCoupling_apply {V : Type*} [Fintype V] (p q : V → ℝ)
    (xy : (V → Bool) × (V → Bool)) :
    syncBernoulliCoupling p q xy =
      ∏ i : V, bernoulliCouplingMass (p i) (q i) (xy.1 i) (xy.2 i) := by rfl

/-- First marginal of `syncBernoulliCoupling p q` is the product Bernoulli law for `p`. -/
lemma sum_syncBernoulliCoupling_right {V : Type*} [Fintype V] [DecidableEq V] (p q : V → ℝ)
    (x : V → Bool) :
    ∑ y : V → Bool, syncBernoulliCoupling p q (x, y) = ∏ i : V, bernoulliMass (p i) (x i) := by
  simp only [syncBernoulliCoupling_apply]
  rw [← Fintype.prod_sum (f := fun i b ↦ bernoulliCouplingMass (p i) (q i) (x i) b)]
  exact Finset.prod_congr rfl fun i _ ↦ sum_bernoulliCouplingMass_right (p i) (q i) (x i)

/-- Second marginal of `syncBernoulliCoupling p q` is the product Bernoulli law for `q`. -/
lemma sum_syncBernoulliCoupling_left {V : Type*} [Fintype V] [DecidableEq V] (p q : V → ℝ)
    (y : V → Bool) :
    ∑ x : V → Bool, syncBernoulliCoupling p q (x, y) = ∏ i : V, bernoulliMass (q i) (y i) := by
  simp only [syncBernoulliCoupling_apply]
  rw [← Fintype.prod_sum (f := fun i b ↦ bernoulliCouplingMass (p i) (q i) b (y i))]
  exact Finset.prod_congr rfl fun i _ ↦ sum_bernoulliCouplingMass_left (p i) (q i) (y i)

/-- `syncBernoulliCoupling p q` is a probability distribution when `p i, q i ∈ [0, 1]`. -/
lemma isProbDist_syncBernoulliCoupling {V : Type*} [Fintype V] [DecidableEq V] {p q : V → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1) :
    IsProbDist (syncBernoulliCoupling p q) := by
  refine ⟨fun xy ↦ Finset.prod_nonneg fun i _ ↦
    bernoulliCouplingMass_nonneg (hp0 i) (hp1 i) (hq0 i) (hq1 i) (xy.1 i) (xy.2 i), ?_⟩
  rw [Fintype.sum_prod_type]; simp_rw [sum_syncBernoulliCoupling_right]
  exact (isProbDist_prod_bernoulliMass hp0 hp1).sum_eq_one

/-- Coordinatewise expected absolute indicator discrepancy under `syncBernoulliCoupling p q` equals
`|p i - q i|`. -/
lemma sum_syncBernoulliCoupling_mul_abs_failInd_sub {V : Type*} [Fintype V] [DecidableEq V]
    (p q : V → ℝ) (i : V) : ∑ xy : (V → Bool) × (V → Bool),
      syncBernoulliCoupling p q xy * |failInd xy.1 i - failInd xy.2 i| = |p i - q i| := by
  let e : (V → Bool × Bool) ≃ (V → Bool) × (V → Bool) :=
    { toFun := fun f ↦ (fun j ↦ (f j).1, fun j ↦ (f j).2), invFun := fun xy j ↦ (xy.1 j, xy.2 j)
      left_inv := fun f ↦ by ext j <;> rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have he1 (f : V → Bool × Bool) (j : V) : (e f).1 j = (f j).1 := rfl
  have he2 (f : V → Bool × Bool) (j : V) : (e f).2 j = (f j).2 := rfl
  let g (j : V) (b : Bool × Bool) : ℝ := if j = i then bernoulliCouplingMass (p i) (q i) b.1 b.2 *
    |(if b.1 then (1 : ℝ) else 0) - (if b.2 then 1 else 0)|
    else bernoulliCouplingMass (p j) (q j) b.1 b.2
  rw [← Equiv.sum_comp e]
  have hprod (f : V → Bool × Bool) :
      syncBernoulliCoupling p q (e f) * |failInd (e f).1 i - failInd (e f).2 i| =
        ∏ j : V, g j (f j) := by
    rw [syncBernoulliCoupling_apply, failInd_apply, failInd_apply]; simp_rw [he1, he2]
    have hg_er : ∏ j ∈ Finset.univ.erase i, g j (f j) =
        ∏ j ∈ Finset.univ.erase i, bernoulliCouplingMass (p j) (q j) (f j).1 (f j).2 :=
      Finset.prod_congr rfl fun j hj ↦ by simp [g, Finset.ne_of_mem_erase hj]
    rw [← Finset.mul_prod_erase Finset.univ
        (fun j ↦ bernoulliCouplingMass (p j) (q j) (f j).1 (f j).2) (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j ↦ g j (f j)) (Finset.mem_univ i), hg_er]
    simp only [g, ↓reduceIte]; ring
  simp_rw [hprod, ← Fintype.prod_sum]; rw [Finset.prod_eq_single i]
  · simp only [g, ↓reduceIte, Fintype.sum_prod_type]
    exact sum_bernoulliCouplingMass_mul_abs_sub (p i) (q i)
  · intro j _ hji; dsimp [g]; split_ifs with h; · exact (hji h).elim
    rw [Fintype.sum_prod_type]; exact sum_bernoulliCouplingMass (p j) (q j)
  · intro hm; exact (hm (Finset.mem_univ i)).elim

end CouplingPrimitives

namespace ContractorNetwork

section CoupledMatrixDef
variable {V : Type*} [Fintype V] (net : ContractorNetwork V)

/-- Synchronous coupled Markov transition matrix on `(V → Bool) × (V → Bool)`. -/
noncomputable def coupledTransitionMatrix :
    Matrix ((V → Bool) × (V → Bool)) ((V → Bool) × (V → Bool)) ℝ :=
  Matrix.of fun xy zw ↦ syncBernoulliCoupling (net.condFailProb xy.1) (net.condFailProb xy.2) zw
lemma coupledTransitionMatrix_def : net.coupledTransitionMatrix =
    Matrix.of fun xy zw ↦
      syncBernoulliCoupling (net.condFailProb xy.1) (net.condFailProb xy.2) zw := by rfl
@[simp, grind =] lemma coupledTransitionMatrix_apply (xy zw : (V → Bool) × (V → Bool)) :
    net.coupledTransitionMatrix xy zw =
      syncBernoulliCoupling (net.condFailProb xy.1) (net.condFailProb xy.2) zw := by rfl

end CoupledMatrixDef

section CoupledDynamics
variable {V : Type*} [Fintype V] [DecidableEq V] (net : ContractorNetwork V)

/-- First marginal of `coupledTransitionMatrix` equals `transitionMatrix` on the first copy. -/
lemma sum_coupledTransitionMatrix_right (x y z : V → Bool) :
    ∑ w : V → Bool, net.coupledTransitionMatrix (x, y) (z, w) = net.transitionMatrix x z := by
  simp_rw [coupledTransitionMatrix_apply]
  rw [sum_syncBernoulliCoupling_right, ← transitionMatrix_apply]

/-- Second marginal of `coupledTransitionMatrix` equals `transitionMatrix` on the second copy. -/
lemma sum_coupledTransitionMatrix_left (x y w : V → Bool) :
    ∑ z : V → Bool, net.coupledTransitionMatrix (x, y) (z, w) = net.transitionMatrix y w := by
  simp_rw [coupledTransitionMatrix_apply]
  rw [sum_syncBernoulliCoupling_left, ← transitionMatrix_apply]

lemma isStochasticMatrix_coupledTransitionMatrix :
    IsStochasticMatrix net.coupledTransitionMatrix :=
  ⟨fun xy zw ↦ (isProbDist_syncBernoulliCoupling (net.condFailProb_nonneg xy.1)
    (net.condFailProb_le_one xy.1) (net.condFailProb_nonneg xy.2)
    (net.condFailProb_le_one xy.2)).nonneg zw,
   fun xy ↦ (isProbDist_syncBernoulliCoupling (net.condFailProb_nonneg xy.1)
    (net.condFailProb_le_one xy.1) (net.condFailProb_nonneg xy.2)
    (net.condFailProb_le_one xy.2)).sum_eq_one⟩

private lemma sum_vecMul_coupledTransitionMatrix_pow_right {γ₀ : (V → Bool) × (V → Bool) → ℝ}
    {μ₀ : (V → Bool) → ℝ} (hγ₀ : ∀ x, ∑ y, γ₀ (x, y) = μ₀ x) (t : ℕ) (z : V → Bool) :
    ∑ w : V → Bool, (γ₀ ᵥ* (net.coupledTransitionMatrix ^ t)) (z, w) =
      (μ₀ ᵥ* (net.transitionMatrix ^ t)) z := by
  induction t generalizing z with
  | zero => simp [pow_zero, Matrix.vecMul_one, hγ₀ z]
  | succ t ih =>
    conv_lhs => rw [pow_succ, ← Matrix.vecMul_vecMul]; change ∑ w, ∑ xy,
      (γ₀ ᵥ* (net.coupledTransitionMatrix ^ t)) xy * net.coupledTransitionMatrix xy (z, w)
    conv_rhs => rw [pow_succ, ← Matrix.vecMul_vecMul]; change ∑ x,
      (μ₀ ᵥ* (net.transitionMatrix ^ t)) x * net.transitionMatrix x z
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine (Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_).trans
      (Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.sum_mul, ih x])
    rw [← Finset.mul_sum, net.sum_coupledTransitionMatrix_right]

private lemma sum_vecMul_coupledTransitionMatrix_pow_left {γ₀ : (V → Bool) × (V → Bool) → ℝ}
    {ν₀ : (V → Bool) → ℝ} (hγ₀ : ∀ y, ∑ x, γ₀ (x, y) = ν₀ y) (t : ℕ) (w : V → Bool) :
    ∑ z : V → Bool, (γ₀ ᵥ* (net.coupledTransitionMatrix ^ t)) (z, w) =
      (ν₀ ᵥ* (net.transitionMatrix ^ t)) w := by
  induction t generalizing w with
  | zero => simp [pow_zero, Matrix.vecMul_one, hγ₀ w]
  | succ t ih =>
    conv_lhs => rw [pow_succ, ← Matrix.vecMul_vecMul]; change ∑ z, ∑ xy,
      (γ₀ ᵥ* (net.coupledTransitionMatrix ^ t)) xy * net.coupledTransitionMatrix xy (z, w)
    conv_rhs => rw [pow_succ, ← Matrix.vecMul_vecMul]; change ∑ y,
      (ν₀ ᵥ* (net.transitionMatrix ^ t)) y * net.transitionMatrix y w
    rw [Finset.sum_comm, Fintype.sum_prod_type_right]
    refine (Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_).trans
      (Finset.sum_congr rfl fun y _ ↦ by rw [← Finset.sum_mul, ih y])
    rw [← Finset.mul_sum, net.sum_coupledTransitionMatrix_left]

/-- Expected nodewise discrepancy `D_i^t = E[|X_i^t - Y_i^t|]` under initial coupling `γ₀`. -/
noncomputable def coupledDiffVec (γ₀ : (V → Bool) × (V → Bool) → ℝ) (t : ℕ) (i : V) : ℝ :=
  ∑ xy : (V → Bool) × (V → Bool),
    (γ₀ ᵥ* (net.coupledTransitionMatrix ^ t)) xy * |failInd xy.1 i - failInd xy.2 i|
lemma coupledDiffVec_def (γ₀ : (V → Bool) × (V → Bool) → ℝ) (t : ℕ) :
    net.coupledDiffVec γ₀ t = fun i ↦ ∑ xy : (V → Bool) × (V → Bool),
      (γ₀ ᵥ* (net.coupledTransitionMatrix ^ t)) xy * |failInd xy.1 i - failInd xy.2 i| := by rfl
@[simp, grind =] lemma coupledDiffVec_apply (γ₀ : (V → Bool) × (V → Bool) → ℝ) (t : ℕ) (i : V) :
    net.coupledDiffVec γ₀ t i = ∑ xy : (V → Bool) × (V → Bool),
      (γ₀ ᵥ* (net.coupledTransitionMatrix ^ t)) xy * |failInd xy.1 i - failInd xy.2 i| := by rfl

private lemma coupledDiffVec_nonneg {γ₀ : (V → Bool) × (V → Bool) → ℝ} (hγ₀ : IsProbDist γ₀)
    (t : ℕ) (i : V) : 0 ≤ net.coupledDiffVec γ₀ t i :=
  let hγt := (net.isStochasticMatrix_coupledTransitionMatrix.pow t).vecMul_isProbDist hγ₀
  Finset.sum_nonneg fun xy _ ↦ mul_nonneg (hγt.nonneg xy) (abs_nonneg _)

private lemma coupledDiffVec_le_one {γ₀ : (V → Bool) × (V → Bool) → ℝ} (hγ₀ : IsProbDist γ₀)
    (t : ℕ) (i : V) : net.coupledDiffVec γ₀ t i ≤ 1 := by
  have hγt := (net.isStochasticMatrix_coupledTransitionMatrix.pow t).vecMul_isProbDist hγ₀
  calc net.coupledDiffVec γ₀ t i
      ≤ ∑ xy, (γ₀ ᵥ* (net.coupledTransitionMatrix ^ t)) xy * 1 :=
        Finset.sum_le_sum fun xy _ ↦ mul_le_mul_of_nonneg_left
          (by rw [failInd_apply, failInd_apply]; cases xy.1 i <;> cases xy.2 i <;> norm_num)
          (hγt.nonneg xy)
    _ = 1 := by simp [hγt.sum_eq_one]

/-- Pointwise Lipschitz bound `|h_i(x) - h_i(y)| ≤ ∑_j (A * W)_{ij} |x_j - y_j|`. -/
lemma abs_condFailProb_sub_le (x y : V → Bool) (i : V) :
    |net.condFailProb x i - net.condFailProb y i| ≤
      ∑ j : V, (net.exposureMatrix * net.weight) i j * |failInd x j - failInd y j| := by
  rw [show net.condFailProb x i - net.condFailProb y i =
      net.exposure i * ∑ j : V, net.weight i j * (failInd x j - failInd y j) by
    rw [condFailProb_eq_sum_univ, condFailProb_eq_sum_univ]
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring, abs_mul, abs_of_nonneg (net.exposure_nonneg i)]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
    (net.exposure_nonneg i)).trans_eq ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← propMatrix_def, propMatrix_apply, abs_mul, abs_of_nonneg (net.weight_nonneg i j),
      mul_assoc]

/-- One-step expected discrepancy contraction: for every `t : ℕ` and initial
probability coupling `γ₀`, `D^{t+1} ≤ (A * W) *ᵥ D^t` coordinatewise. -/
theorem coupledDiffVec_succ_le {γ₀ : (V → Bool) × (V → Bool) → ℝ} (hγ₀ : IsProbDist γ₀)
    (t : ℕ) (i : V) : net.coupledDiffVec γ₀ (t + 1) i ≤
      ((net.exposureMatrix * net.weight) *ᵥ net.coupledDiffVec γ₀ t) i := by
  have hγt := (net.isStochasticMatrix_coupledTransitionMatrix.pow t).vecMul_isProbDist hγ₀
  let γt := γ₀ ᵥ* (net.coupledTransitionMatrix ^ t)
  have hcond (xy : (V → Bool) × (V → Bool)) :
      ∑ zw, net.coupledTransitionMatrix xy zw * |failInd zw.1 i - failInd zw.2 i| =
        |net.condFailProb xy.1 i - net.condFailProb xy.2 i| := by
    simp_rw [coupledTransitionMatrix_apply]
    exact sum_syncBernoulliCoupling_mul_abs_failInd_sub _ _ i
  calc net.coupledDiffVec γ₀ (t + 1) i
      = ∑ zw, (∑ xy, γt xy * net.coupledTransitionMatrix xy zw) *
          |failInd zw.1 i - failInd zw.2 i| := by
          rw [coupledDiffVec_apply, pow_succ, ← Matrix.vecMul_vecMul]; rfl
    _ = ∑ xy, γt xy * |net.condFailProb xy.1 i - net.condFailProb xy.2 i| := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun xy _ ↦ by
            simp_rw [mul_assoc]; rw [← Finset.mul_sum, hcond xy]
    _ ≤ ∑ xy, γt xy *
          ∑ j, (net.exposureMatrix * net.weight) i j * |failInd xy.1 j - failInd xy.2 j| :=
          Finset.sum_le_sum fun xy _ ↦
            mul_le_mul_of_nonneg_left (net.abs_condFailProb_sub_le xy.1 xy.2 i) (hγt.nonneg xy)
    _ = ((net.exposureMatrix * net.weight) *ᵥ net.coupledDiffVec γ₀ t) i := by
          change _ = ∑ j, (net.exposureMatrix * net.weight) i j *
            ∑ xy, γt xy * |failInd xy.1 j - failInd xy.2 j|
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Iterating one-step discrepancy contraction yields `D^t ≤ ((A * W)^t *ᵥ D^0)` coordinatewise
for all `t : ℕ`. -/
theorem coupledDiffVec_le_propMatrix_pow {γ₀ : (V → Bool) × (V → Bool) → ℝ}
    (hγ₀ : IsProbDist γ₀) (t : ℕ) (i : V) : net.coupledDiffVec γ₀ t i ≤
      (((net.exposureMatrix * net.weight) ^ t) *ᵥ net.coupledDiffVec γ₀ 0) i := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    refine (net.coupledDiffVec_succ_le hγ₀ t i).trans ?_
    rw [pow_succ', ← Matrix.mulVec_mulVec (net.coupledDiffVec γ₀ 0)
      (net.exposureMatrix * net.weight) ((net.exposureMatrix * net.weight) ^ t)]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) ?_
    rw [← propMatrix_def]; exact net.propMatrix_nonneg i j

end CoupledDynamics

/-! ### 3. Mixing Time Bounds (Theorem 2) -/

section MixingTime
open scoped Matrix.Norms.Operator
variable {V : Type*} [Fintype V] [DecidableEq V] (net : ContractorNetwork V)

private lemma tvDistVec_le_sum_coupling_abs_failInd {μ ν : (V → Bool) → ℝ}
    {γ : (V → Bool) × (V → Bool) → ℝ} (hγ_nn : ∀ xy, 0 ≤ γ xy)
    (hμ : ∀ x, ∑ y, γ (x, y) = μ x) (hν : ∀ y, ∑ x, γ (x, y) = ν y) :
    tvDistVec μ ν ≤ ∑ i : V, ∑ xy, γ xy * |failInd xy.1 i - failInd xy.2 i| := by
  have htv_ne : tvDistVec μ ν ≤ ∑ xy, if xy.1 = xy.2 then 0 else γ xy := by
    have hpt (z : V → Bool) : |μ z - ν z| ≤
        ∑ y, if z = y then 0 else γ (z, y) + γ (y, z) := by
      rw [← hμ z, ← hν z, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
      split_ifs with hzy
      · subst hzy; simp
      · exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg (hγ_nn _), abs_of_nonneg (hγ_nn _)])
    have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) ↦ hpt z
    have hsplit : (∑ z, ∑ y, if z = y then (0 : ℝ) else γ (z, y) + γ (y, z)) =
        2 * ∑ xy, if xy.1 = xy.2 then 0 else γ xy := by
      have h1 : (∑ z, ∑ y, if z = y then (0 : ℝ) else γ (z, y) + γ (y, z)) =
          (∑ z, ∑ y, if z = y then 0 else γ (z, y)) +
            ∑ z, ∑ y, if y = z then 0 else γ (y, z) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases h : z = y <;> simp [h, eq_comm]
      have h2 : ∑ xy : (V → Bool) × (V → Bool), (if xy.1 = xy.2 then (0 : ℝ) else γ xy) =
          ∑ z, ∑ y, if z = y then 0 else γ (z, y) := Fintype.sum_prod_type _
      have h3 : ∑ xy : (V → Bool) × (V → Bool), (if xy.1 = xy.2 then (0 : ℝ) else γ xy) =
          ∑ z, ∑ y, if y = z then 0 else γ (y, z) := Fintype.sum_prod_type_right _
      rw [h1, ← h2, ← h3]; ring
    rw [hsplit] at hsum; rw [tvDistVec_apply]; linarith
  calc tvDistVec μ ν
      ≤ ∑ xy, if xy.1 = xy.2 then 0 else γ xy := htv_ne
    _ ≤ ∑ xy, γ xy * ∑ i : V, |failInd xy.1 i - failInd xy.2 i| := by
        refine Finset.sum_le_sum fun xy _ ↦ ?_
        split_ifs with hxy
        · exact mul_nonneg (hγ_nn xy) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hxy
          have heq : |failInd xy.1 i₀ - failInd xy.2 i₀| = 1 := by
            rw [failInd_apply, failInd_apply]
            cases h1 : xy.1 i₀ <;> cases h2 : xy.2 i₀ <;> simp_all
          have h1le : (1 : ℝ) ≤ ∑ i : V, |failInd xy.1 i - failInd xy.2 i| :=
            heq ▸ Finset.single_le_sum (f := fun i ↦ |failInd xy.1 i - failInd xy.2 i|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i₀)
          simpa only [mul_one] using mul_le_mul_of_nonneg_left h1le (hγ_nn xy)
    _ = ∑ i : V, ∑ xy, γ xy * |failInd xy.1 i - failInd xy.2 i| := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm

/-- Uniform total-variation contraction for any two initial probability distributions `μ₀, ν₀`:
`d_TV(μ₀ P^t, ν₀ P^t) ≤ n ‖(A * W)^t‖`. -/
theorem tvDistVec_vecMul_transitionMatrix_pow_le {μ₀ ν₀ : (V → Bool) → ℝ}
    (hμ₀ : IsProbDist μ₀) (hν₀ : IsProbDist ν₀) (t : ℕ) :
    tvDistVec (μ₀ ᵥ* (net.transitionMatrix ^ t)) (ν₀ ᵥ* (net.transitionMatrix ^ t)) ≤
      (Fintype.card V : ℝ) * ‖(net.exposureMatrix * net.weight) ^ t‖ := by
  let γ₀ : (V → Bool) × (V → Bool) → ℝ := fun xy ↦ μ₀ xy.1 * ν₀ xy.2
  have hγ₀ : IsProbDist γ₀ := ⟨fun xy ↦ mul_nonneg (hμ₀.nonneg xy.1) (hν₀.nonneg xy.2), by
    rw [Fintype.sum_prod_type]; dsimp only [γ₀]
    simp_rw [← Finset.mul_sum, hν₀.sum_eq_one, mul_one, hμ₀.sum_eq_one]⟩
  have hγt := (net.isStochasticMatrix_coupledTransitionMatrix.pow t).vecMul_isProbDist hγ₀
  have hnormD0 : ‖net.coupledDiffVec γ₀ 0‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    fun i ↦ by rw [Real.norm_of_nonneg (net.coupledDiffVec_nonneg hγ₀ 0 i)]; exact
      net.coupledDiffVec_le_one hγ₀ 0 i
  calc tvDistVec (μ₀ ᵥ* (net.transitionMatrix ^ t)) (ν₀ ᵥ* (net.transitionMatrix ^ t))
      ≤ ∑ i : V, net.coupledDiffVec γ₀ t i :=
        tvDistVec_le_sum_coupling_abs_failInd hγt.nonneg
          (net.sum_vecMul_coupledTransitionMatrix_pow_right
            (fun x ↦ by simp [γ₀, ← Finset.mul_sum, hν₀.sum_eq_one]) t)
          (net.sum_vecMul_coupledTransitionMatrix_pow_left
            (fun y ↦ by simp [γ₀, ← Finset.sum_mul, hμ₀.sum_eq_one]) t)
    _ ≤ ∑ i : V, (((net.exposureMatrix * net.weight) ^ t) *ᵥ net.coupledDiffVec γ₀ 0) i :=
        Finset.sum_le_sum fun i _ ↦ net.coupledDiffVec_le_propMatrix_pow hγ₀ t i
    _ ≤ ∑ _i : V, ‖((net.exposureMatrix * net.weight) ^ t) *ᵥ net.coupledDiffVec γ₀ 0‖ :=
        Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (Real.norm_eq_abs _ ▸ norm_le_pi_norm _ i)
    _ ≤ (Fintype.card V : ℝ) *
          (‖(net.exposureMatrix * net.weight) ^ t‖ * ‖net.coupledDiffVec γ₀ 0‖) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (Matrix.linfty_opNorm_mulVec _ _) (Nat.cast_nonneg _)
    _ ≤ (Fintype.card V : ℝ) * ‖(net.exposureMatrix * net.weight) ^ t‖ := by
        simpa using mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hnormD0 (norm_nonneg _)) (Nat.cast_nonneg _)

/-- Total-variation contraction to stationarity:
`d_TV(π, P(X^t)) ≤ n ‖(A * W)^t‖` for all `t : ℕ`. -/
theorem tvDistVec_stationaryDist_stateDist_le (t : ℕ) :
    tvDistVec net.stationaryDist (net.stateDist t) ≤
      (Fintype.card V : ℝ) * ‖(net.exposureMatrix * net.weight) ^ t‖ := by
  rw [← (isStationaryMeasure_iff _ _).mp (net.isStationaryMeasure_stationaryDist.pow t),
    stateDist_def]
  exact net.tvDistVec_vecMul_transitionMatrix_pow_le net.isProbDist_stationaryDist
    net.isProbDist_initDist t

/-- Measure-theoretic `probTvDist` bridge identifying `d_TV(π, P(X^t))` on `stationaryMeasure` and
the time-`t` pushforward of `chainLaw`. -/
theorem probTvDist_stationaryMeasure_chainLaw_map_eval_eq_tvDistVec (t : ℕ) :
    probTvDist net.stationaryMeasure (net.chainLaw.map (fun ω ↦ ω t)) =
      tvDistVec net.stationaryDist (net.stateDist t) := by
  rw [stationaryMeasure_def, net.chainLaw_map_eval t,
    ← tvDistVec_eq_probTvDist net.isProbDist_stationaryDist (net.isProbDist_stateDist t)]

/-- Measure-theoretic `probTvDist` contraction to stationarity:
`d_TV(π, P(X^t)) ≤ |V| * ‖(A * W)^t‖` for all `t : ℕ`. -/
theorem probTvDist_stationaryMeasure_chainLaw_map_eval_le (t : ℕ) :
    probTvDist net.stationaryMeasure (net.chainLaw.map (fun ω ↦ ω t)) ≤
      (Fintype.card V : ℝ) * ‖(net.exposureMatrix * net.weight) ^ t‖ := by
  rw [net.probTvDist_stationaryMeasure_chainLaw_map_eval_eq_tvDistVec t]
  exact net.tvDistVec_stationaryDist_stateDist_le t

/-- Worst-case total-variation contraction `maxTvDist ≤ n ‖(A * W)^t‖`. -/
theorem maxTvDist_transitionMatrix_le (t : ℕ) :
    net.transitionMatrix.maxTvDist net.stationaryDist t ≤
      (Fintype.card V : ℝ) * ‖(net.exposureMatrix * net.weight) ^ t‖ := by
  refine Matrix.maxTvDist_le_of_forall
    (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)) fun ν hν ↦ ?_
  conv_lhs => rw [← (isStationaryMeasure_iff _ _).mp (net.isStationaryMeasure_stationaryDist.pow t)]
  exact net.tvDistVec_vecMul_transitionMatrix_pow_le hν net.isProbDist_stationaryDist t

/-- Process mixing time `t_mix(ε) = inf {t ≥ 0 : d_TV(π, P(X^t)) ≤ ε}`. -/
noncomputable def mixingTime (ε : ℝ) : ℕ :=
  sInf {t : ℕ | tvDistVec net.stationaryDist (net.stateDist t) ≤ ε}
lemma mixingTime_def (ε : ℝ) :
    net.mixingTime ε = sInf {t : ℕ | tvDistVec net.stationaryDist (net.stateDist t) ≤ ε} := by rfl

private lemma exists_maxTvDist_transitionMatrix_le {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, net.transitionMatrix.maxTvDist net.stationaryDist t ≤ ε := by
  have hlim : Tendsto (fun t : ℕ ↦
      (Fintype.card V : ℝ) * ‖(net.exposureMatrix * net.weight) ^ t‖) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp
      net.tendsto_propMatrix_pow_zero).const_mul (Fintype.card V : ℝ)
  obtain ⟨t, ht⟩ := ((tendsto_order.mp hlim).2 ε hε).exists
  exact ⟨t, (net.maxTvDist_transitionMatrix_le t).trans ht.le⟩

/-- Nonemptiness guard for `mixingTime`: for every `ε > 0`, some `t` has `d_TV(π, P(X^t)) ≤ ε`. -/
lemma exists_tvDistVec_stationaryDist_stateDist_le {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, tvDistVec net.stationaryDist (net.stateDist t) ≤ ε := by
  obtain ⟨t, ht⟩ := net.exists_maxTvDist_transitionMatrix_le hε
  exact ⟨t, by rw [tvDistVec_comm, stateDist_def]; exact
    (Matrix.tvDistVec_vecMul_pow_le_maxTvDist _ _ t net.isProbDist_initDist).trans ht⟩

/-- Attainment `d_TV(π, P(X^{t_mix(ε)})) ≤ ε` for `ε > 0`. -/
theorem tvDistVec_stationaryDist_stateDist_mixingTime_le {ε : ℝ} (hε : 0 < ε) :
    tvDistVec net.stationaryDist (net.stateDist (net.mixingTime ε)) ≤ ε :=
  Nat.sInf_mem (show {t : ℕ | tvDistVec net.stationaryDist (net.stateDist t) ≤ ε}.Nonempty from
    net.exists_tvDistVec_stationaryDist_stateDist_le hε)

/-- `net.mixingTime ε` is bounded above by the worst-case `Matrix.mixingTime` for `ε > 0`. -/
theorem mixingTime_le_matrix_mixingTime {ε : ℝ} (hε : 0 < ε) :
    net.mixingTime ε ≤ net.transitionMatrix.mixingTime net.stationaryDist ε := by
  refine Nat.sInf_le (show tvDistVec net.stationaryDist (net.stateDist _) ≤ ε from ?_)
  rw [tvDistVec_comm, stateDist_def]
  exact (Matrix.tvDistVec_vecMul_pow_le_maxTvDist _ _ _ net.isProbDist_initDist).trans
    (Matrix.maxTvDist_mixingTime_le (net.exists_maxTvDist_transitionMatrix_le hε))

/-- Worst-case DAG mixing-time bound `transitionMatrix.mixingTime stationaryDist ε ≤ d + 1`. -/
theorem matrix_mixingTime_le_maxPathLength_succ_of_isAcyclic
    (hDAG : net.digraph.IsAcyclic) {ε : ℝ} (hε : 0 < ε) :
    net.transitionMatrix.mixingTime net.stationaryDist ε ≤ net.maxPathLength + 1 := by
  refine Matrix.mixingTime_le_of_le
    ((net.maxTvDist_transitionMatrix_le (net.maxPathLength + 1)).trans ?_)
  have hzero : (net.exposureMatrix * net.weight) ^ (net.maxPathLength + 1) = 0 := by
    rw [← propMatrix_def]; exact net.propMatrix_pow_eq_zero_of_gt_maxPathLength hDAG (by omega)
  rw [hzero, norm_zero, mul_zero]; exact hε.le

/-- Acyclic contractor-network mixing-time bound: `t_mix(ε) ≤ d + 1` for all `ε > 0`. -/
theorem mixingTime_le_maxPathLength_succ_of_isAcyclic
    (hDAG : net.digraph.IsAcyclic) {ε : ℝ} (hε : 0 < ε) :
    net.mixingTime ε ≤ net.maxPathLength + 1 :=
  (net.mixingTime_le_matrix_mixingTime hε).trans
    (net.matrix_mixingTime_le_maxPathLength_succ_of_isAcyclic hDAG hε)

/-- Worst-case general mixing-time bound for `0 < ε ≤ |V|`. -/
theorem matrix_mixingTime_le_of_le_card [Nonempty V] {ε : ℝ} (hε : 0 < ε)
    (hεn : ε ≤ Fintype.card V) :
    (net.transitionMatrix.mixingTime net.stationaryDist ε : ℝ) ≤
      2 + 2 / (1 - ‖(net.exposureMatrix * net.weight) ^ 2‖) *
        Real.log ((Fintype.card V : ℝ) / ε) := by
  set n : ℝ := (Fintype.card V : ℝ); set γ : ℝ := ‖(net.exposureMatrix * net.weight) ^ 2‖
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hγ_lt : γ < 1 := net.norm_propMatrix_sq_lt_one
  have h1γ_pos : 0 < 1 - γ := sub_pos.mpr hγ_lt
  have hL_nonneg : 0 ≤ Real.log (n / ε) := Real.log_nonneg ((one_le_div hε).mpr hεn)
  rcases eq_or_lt_of_le (show 0 ≤ γ from norm_nonneg _) with hγ0 | hγ_pos
  · have ht2 : net.transitionMatrix.maxTvDist net.stationaryDist 2 ≤ ε :=
      (net.maxTvDist_transitionMatrix_le 2).trans
        (by change n * γ ≤ ε; rw [← hγ0, mul_zero]; linarith)
    have hm2 : (net.transitionMatrix.mixingTime net.stationaryDist ε : ℝ) ≤ 2 := by
      exact_mod_cast Matrix.mixingTime_le_of_le ht2
    linarith [mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) h1γ_pos.le) hL_nonneg]
  · have hc_pos : 0 < -Real.log γ := neg_pos.mpr (Real.log_neg hγ_pos hγ_lt)
    have h1γ_le_c : 1 - γ ≤ -Real.log γ := by linarith [Real.log_le_sub_one_of_pos hγ_pos]
    set k : ℕ := ⌈Real.log (n / ε) / (-Real.log γ)⌉₊
    have hk_ge : Real.log (n / ε) / (-Real.log γ) ≤ (k : ℝ) := Nat.le_ceil _
    have hk_log : (k : ℝ) * Real.log γ ≤ -Real.log (n / ε) := by
      have hmul := mul_le_mul_of_nonneg_right hk_ge hc_pos.le
      rw [div_mul_cancel₀ _ hc_pos.ne'] at hmul; linarith
    have hpow_le : n * γ ^ k ≤ ε := by
      rw [← Real.log_le_log_iff (mul_pos hn_pos (pow_pos hγ_pos k)) hε,
        Real.log_mul hn_pos.ne' (pow_pos hγ_pos k).ne', Real.log_pow]
      linarith [Real.log_div hn_pos.ne' hε.ne']
    have ht2k : net.transitionMatrix.maxTvDist net.stationaryDist (2 * k) ≤ ε :=
      (net.maxTvDist_transitionMatrix_le (2 * k)).trans ((mul_le_mul_of_nonneg_left (by
        simpa [Nat.mul_div_right k (by decide : 0 < 2)] using net.norm_propMatrix_pow_le (2 * k))
        hn_pos.le).trans hpow_le)
    have hmk : (net.transitionMatrix.mixingTime net.stationaryDist ε : ℝ) ≤ (2 * k : ℕ) := by
      exact_mod_cast Matrix.mixingTime_le_of_le ht2k
    have hk_lt : (k : ℝ) < Real.log (n / ε) / (-Real.log γ) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hL_nonneg hc_pos.le)
    have hfrac_le := div_le_div_of_nonneg_left hL_nonneg h1γ_pos h1γ_le_c
    push_cast at hmk
    calc (net.transitionMatrix.mixingTime net.stationaryDist ε : ℝ)
        ≤ 2 * (Real.log (n / ε) / (-Real.log γ) + 1) := by linarith
      _ ≤ 2 * (Real.log (n / ε) / (1 - γ) + 1) := by linarith
      _ = 2 + 2 / (1 - γ) * Real.log (n / ε) := by ring

/-- Logarithmic process mixing-time bound: for any nonempty contractor
network and `0 < ε ≤ |V|`, `t_mix(ε) ≤ 2 + 2 / (1 - ‖(A * W)^2‖) * log (|V| / ε)`. -/
theorem mixingTime_le_of_le_card [Nonempty V] {ε : ℝ} (hε : 0 < ε) (hεn : ε ≤ Fintype.card V) :
    (net.mixingTime ε : ℝ) ≤ 2 + 2 / (1 - ‖(net.exposureMatrix * net.weight) ^ 2‖) *
      Real.log ((Fintype.card V : ℝ) / ε) :=
  (Nat.cast_le.mpr (net.mixingTime_le_matrix_mixingTime hε)).trans
    (net.matrix_mixingTime_le_of_le_card hε hεn)

/-- Unrestricted `ε > 0` worst-case matrix mixing-time bound clamping `log (|V| / ε)` at `0`. -/
theorem matrix_mixingTime_le_max_log [Nonempty V] {ε : ℝ} (hε : 0 < ε) :
    (net.transitionMatrix.mixingTime net.stationaryDist ε : ℝ) ≤
      2 + 2 / (1 - ‖(net.exposureMatrix * net.weight) ^ 2‖) *
        max 0 (Real.log ((Fintype.card V : ℝ) / ε)) := by
  by_cases hεn : ε ≤ Fintype.card V
  · rw [max_eq_right (Real.log_nonneg ((one_le_div hε).mpr hεn))]
    exact net.matrix_mixingTime_le_of_le_card hε hεn
  · push Not at hεn
    have ht0 : net.transitionMatrix.maxTvDist net.stationaryDist 0 ≤ ε :=
      Matrix.maxTvDist_le_of_forall hε.le fun ν hν ↦ by
        rw [pow_zero, Matrix.vecMul_one]
        exact (tvDistVec_le_one hν net.isProbDist_stationaryDist).trans
          (((by exact_mod_cast Fintype.card_pos : (1 : ℝ) ≤ Fintype.card V)).trans hεn.le)
    have hm0 := Nat.eq_zero_of_le_zero (Matrix.mixingTime_le_of_le ht0)
    have h1γ : 0 < 1 - ‖(net.exposureMatrix * net.weight) ^ 2‖ :=
      sub_pos.mpr net.norm_propMatrix_sq_lt_one
    rw [hm0, Nat.cast_zero]; positivity

/-- Unrestricted `ε > 0` process mixing-time bound clamping `log (|V| / ε)` at `0`. -/
theorem mixingTime_le_max_log [Nonempty V] {ε : ℝ} (hε : 0 < ε) :
    (net.mixingTime ε : ℝ) ≤ 2 + 2 / (1 - ‖(net.exposureMatrix * net.weight) ^ 2‖) *
      max 0 (Real.log ((Fintype.card V : ℝ) / ε)) :=
  (Nat.cast_le.mpr (net.mixingTime_le_matrix_mixingTime hε)).trans
    (net.matrix_mixingTime_le_max_log hε)

end MixingTime
end ContractorNetwork
end Papers.arxiv_2511_05691

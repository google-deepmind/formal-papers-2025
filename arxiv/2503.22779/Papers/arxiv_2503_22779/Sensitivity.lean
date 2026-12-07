module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junkai Hu, Li Xia, "Policy Optimization and
   Multi-agent Reinforcement Learning for Mean-variance Team Stochastic Games", arXiv:2503.22779
   (v3), https://arxiv.org/abs/2503.22779v3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22779.SensitivityDiff

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Equilibria, Stationarity, and Local Optimality in Mean-Variance Team Stochastic Games

This module builds on `Papers.arxiv_2503_22779.SensitivityDiff` to formalize the equilibrium,
determinism, first-order stationarity, saddle-point escaping, and strict local optimality theory in
Sections 3.2–3.3 (Definitions 1–2, Theorems 1, 3, 5, and Corollary 1) of
`main.tex` (`arXiv:2503.22779v3`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_22779.TeamStochasticGame.IsNashEquilibrium`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.IsLocalNE`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.IsStrictLocalNE`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.IsStrictLocalMax`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.IsFirstOrderStationary`:
  equilibrium, local optimum, and first-order stationarity predicates.
* `Papers.arxiv_2503_22779.TeamStochasticGame.isFirstOrderStationary_iff_derivWithin_nonpos`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.IsLocalNE.isFirstOrderStationary`:
  first-order derivative characterization of stationarity and necessity for local Nash equilibria.
* `Papers.arxiv_2503_22779.TeamStochasticGame.exists_det_isOptimal_and_isNE`:
  existence of a deterministic globally optimal Nash equilibrium when $\beta \ge 0$.
* `Papers.arxiv_2503_22779.TeamStochasticGame.isStrictLocalNE_of_strict_firstOrder`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.isLocalNE_iff_avgReward_const_on_zero_deriv`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.mvPerf_lt_of_avgReward_ne_of_deriv_eq_zero`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.isStrictLocalNE_iff_isStrictLocalMax`:
  local geometric characterization of first-order stationary points, saddle-point escaping, and
  equivalence between strict local Nash equilibria and strict local optima.

## Source correspondence

`main.tex` (`arXiv:2503.22779v3`):
* Definition `\label{def:local_NE}`: `IsNashEquilibrium`, `IsLocalNE`, `IsStrictLocalNE`.
* Theorem `\label{threm:deterministic NE}`: `exists_det_isOptimal_and_isNE`.
* Definition `\label{def:statationary policy}`: `IsFirstOrderStationary`,
  `isFirstOrderStationary_iff_derivWithin_nonpos`.
* Theorem `\label{theorem:stationary policy}`: `isStrictLocalNE_of_strict_firstOrder`,
  `isLocalNE_iff_avgReward_const_on_zero_deriv`.
* Corollary `\label{coro:escape_saddle}`: `mvPerf_lt_of_avgReward_ne_of_deriv_eq_zero`.
* Theorem `\label{theorem:strict local optima}`: `isStrictLocalNE_iff_isStrictLocalMax`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2503_22779

section EquilibriaAndStationaryPoints

private def pointDetPolicy {S B : Type*} [Fintype B] [DecidableEq B] [DecidableEq S]
    (μi : AgentPolicy S B) (s₀ : S) (a₀ : B) : AgentPolicy S B where
  toFun s a := if s = s₀ then (Pi.single a₀ (1 : ℝ) : B → ℝ) a else μi s a
  isProbDist s := by
    by_cases hs : s = s₀
    · subst hs; simpa using isProbDist_pi_single a₀
    · have hfun : (fun a ↦ if s = s₀ then (Pi.single a₀ (1 : ℝ) : B → ℝ) a else μi s a) =
          μi s := funext fun a ↦ by simp [hs]
      rw [hfun]; exact μi.isProbDist s

private lemma pointDetPolicy_apply_self {S B : Type*} [Fintype B] [DecidableEq B] [DecidableEq S]
    (μi : AgentPolicy S B) (s₀ : S) (a₀ a : B) :
    pointDetPolicy μi s₀ a₀ s₀ a = if a = a₀ then 1 else 0 := by
  change (if s₀ = s₀ then (Pi.single a₀ (1 : ℝ) : B → ℝ) a else μi s₀ a) = _
  simp [Pi.single_apply]

private lemma pointDetPolicy_apply_ne {S B : Type*} [Fintype B] [DecidableEq B] [DecidableEq S]
    (μi : AgentPolicy S B) {s s₀ : S} (hs : s ≠ s₀) (a₀ a : B) :
    pointDetPolicy μi s₀ a₀ s a = μi s a := by
  change (if s = s₀ then (Pi.single a₀ (1 : ℝ) : B → ℝ) a else μi s a) = _
  simp [hs]

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  {A : ι → Type*} [∀ i, Fintype (A i)] (G : TeamStochasticGame ι S A)

private noncomputable def onesMatrix : Matrix S S ℝ := Matrix.of fun _ _ ↦ 1

private lemma stationaryOf_eq_unichain_stationary {q : S → (∀ i, A i) → ℝ}
    (hq : ∀ s, IsProbDist (q s)) (hIrr : (G.transitionMatrixOf q).IsIrreducible) :
    G.stationaryOf hq hIrr = (G.isUnichainOf hq hIrr).stationary :=
  (G.isUnichainOf hq hIrr).eq_stationary
    (G.isProbDist_stationaryOf hq hIrr) (G.isStationaryMeasure_stationaryOf hq hIrr)

/-- Nash equilibrium in an MV-TSG: no agent can strictly increase `J` by a unilateral policy
change. -/
def TeamStochasticGame.IsNashEquilibrium (β : ℝ) (hG : G.IsErgodic)
    (μstar : JointPolicy ι S A) : Prop :=
  ∀ (i : ι) (μi : AgentPolicy S (A i)),
    G.mvPerf β hG (μstar.update i μi) ≤ G.mvPerf β hG μstar

lemma TeamStochasticGame.isNashEquilibrium_def (β : ℝ) (hG : G.IsErgodic)
    (μstar : JointPolicy ι S A) :
    G.IsNashEquilibrium β hG μstar = (∀ (i : ι) (μi : AgentPolicy S (A i)),
      G.mvPerf β hG (μstar.update i μi) ≤ G.mvPerf β hG μstar) := rfl

@[simp, grind =]
lemma TeamStochasticGame.isNashEquilibrium_iff (β : ℝ) (hG : G.IsErgodic)
    (μstar : JointPolicy ι S A) :
    G.IsNashEquilibrium β hG μstar ↔ ∀ (i : ι) (μi : AgentPolicy S (A i)),
      G.mvPerf β hG (μstar.update i μi) ≤ G.mvPerf β hG μstar := Iff.rfl

/-- Local Nash equilibrium with uniform radius `δbar ∈ (0, 1]`. -/
def TeamStochasticGame.IsLocalNE (β : ℝ) (hG : G.IsErgodic)
    (μstar : JointPolicy ι S A) : Prop :=
  ∃ δbar ∈ Set.Ioc (0 : ℝ) 1, ∀ δ ∈ Set.Ioc (0 : ℝ) δbar,
    ∀ (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : ι) (μi : AgentPolicy S (A i)),
      G.mvPerf β hG (μstar.update i ((μstar i).mix μi hδ0 hδ1)) ≤ G.mvPerf β hG μstar

lemma TeamStochasticGame.isLocalNE_def (β : ℝ) (hG : G.IsErgodic) (μstar : JointPolicy ι S A) :
    G.IsLocalNE β hG μstar = (∃ δbar ∈ Set.Ioc (0 : ℝ) 1, ∀ δ ∈ Set.Ioc (0 : ℝ) δbar,
      ∀ (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : ι) (μi : AgentPolicy S (A i)),
        G.mvPerf β hG (μstar.update i ((μstar i).mix μi hδ0 hδ1)) ≤ G.mvPerf β hG μstar) := rfl

@[simp, grind =]
lemma TeamStochasticGame.isLocalNE_iff (β : ℝ) (hG : G.IsErgodic) (μstar : JointPolicy ι S A) :
    G.IsLocalNE β hG μstar ↔ ∃ δbar ∈ Set.Ioc (0 : ℝ) 1, ∀ δ ∈ Set.Ioc (0 : ℝ) δbar,
      ∀ (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : ι) (μi : AgentPolicy S (A i)),
        G.mvPerf β hG (μstar.update i ((μstar i).mix μi hδ0 hδ1)) ≤ G.mvPerf β hG μstar := Iff.rfl

lemma TeamStochasticGame.IsNashEquilibrium.isLocalNE {β : ℝ} {hG : G.IsErgodic}
    {μstar : JointPolicy ι S A} (hNE : G.IsNashEquilibrium β hG μstar) :
    G.IsLocalNE β hG μstar :=
  ⟨1, ⟨zero_lt_one, le_rfl⟩, fun _ _ hδ0 hδ1 i μi ↦ hNE i ((μstar i).mix μi hδ0 hδ1)⟩

/-- Strict local Nash equilibrium with uniform radius `δbar ∈ (0, 1]`. -/
def TeamStochasticGame.IsStrictLocalNE (β : ℝ) (hG : G.IsErgodic)
    (μstar : JointPolicy ι S A) : Prop :=
  ∃ δbar ∈ Set.Ioc (0 : ℝ) 1, ∀ δ ∈ Set.Ioc (0 : ℝ) δbar,
    ∀ (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : ι) (μi : AgentPolicy S (A i)),
      μi ≠ μstar i → G.mvPerf β hG (μstar.update i ((μstar i).mix μi hδ0 hδ1)) < G.mvPerf β hG μstar

lemma TeamStochasticGame.isStrictLocalNE_def (β : ℝ) (hG : G.IsErgodic)
    (μstar : JointPolicy ι S A) :
    G.IsStrictLocalNE β hG μstar = (∃ δbar ∈ Set.Ioc (0 : ℝ) 1, ∀ δ ∈ Set.Ioc (0 : ℝ) δbar,
      ∀ (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : ι) (μi : AgentPolicy S (A i)), μi ≠ μstar i →
        G.mvPerf β hG (μstar.update i ((μstar i).mix μi hδ0 hδ1)) < G.mvPerf β hG μstar) := rfl

@[simp, grind =]
lemma TeamStochasticGame.isStrictLocalNE_iff (β : ℝ) (hG : G.IsErgodic)
    (μstar : JointPolicy ι S A) :
    G.IsStrictLocalNE β hG μstar ↔ ∃ δbar ∈ Set.Ioc (0 : ℝ) 1, ∀ δ ∈ Set.Ioc (0 : ℝ) δbar,
      ∀ (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (i : ι) (μi : AgentPolicy S (A i)), μi ≠ μstar i →
        G.mvPerf β hG (μstar.update i ((μstar i).mix μi hδ0 hδ1)) < G.mvPerf β hG μstar := Iff.rfl

lemma TeamStochasticGame.IsStrictLocalNE.isLocalNE {β : ℝ} {hG : G.IsErgodic}
    {μstar : JointPolicy ι S A} (hSNE : G.IsStrictLocalNE β hG μstar) :
    G.IsLocalNE β hG μstar := by
  obtain ⟨δbar, hδbar, hlt⟩ := hSNE
  refine ⟨δbar, hδbar, fun δ hδ hδ0 hδ1 i μi ↦ ?_⟩
  by_cases hEq : μi = μstar i
  · subst hEq
    have hmix : (μstar i).mix (μstar i) hδ0 hδ1 = μstar i := by
      ext s a; change ((μstar i).mix (μstar i) hδ0 hδ1) s a = (μstar i) s a
      rw [AgentPolicy.mix_apply]; ring
    rw [hmix, JointPolicy.update_self]
  · exact (hlt δ hδ hδ0 hδ1 i μi hEq).le

/-- Strict local maximum of `J` over the joint policy space. -/
def TeamStochasticGame.IsStrictLocalMax (β : ℝ) (hG : G.IsErgodic)
    (μstar : JointPolicy ι S A) : Prop :=
  ∃ δbar ∈ Set.Ioc (0 : ℝ) 1, ∀ δ ∈ Set.Ioc (0 : ℝ) δbar,
    ∀ (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (μ : JointPolicy ι S A),
      μ ≠ μstar → G.mvPerf β hG (μstar.prodMix μ hδ0 hδ1) < G.mvPerf β hG μstar

lemma TeamStochasticGame.isStrictLocalMax_def (β : ℝ) (hG : G.IsErgodic)
    (μstar : JointPolicy ι S A) :
    G.IsStrictLocalMax β hG μstar = (∃ δbar ∈ Set.Ioc (0 : ℝ) 1, ∀ δ ∈ Set.Ioc (0 : ℝ) δbar,
      ∀ (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (μ : JointPolicy ι S A), μ ≠ μstar →
        G.mvPerf β hG (μstar.prodMix μ hδ0 hδ1) < G.mvPerf β hG μstar) := rfl

@[simp, grind =]
lemma TeamStochasticGame.isStrictLocalMax_iff (β : ℝ) (hG : G.IsErgodic)
    (μstar : JointPolicy ι S A) :
    G.IsStrictLocalMax β hG μstar ↔ ∃ δbar ∈ Set.Ioc (0 : ℝ) 1, ∀ δ ∈ Set.Ioc (0 : ℝ) δbar,
      ∀ (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (μ : JointPolicy ι S A), μ ≠ μstar →
        G.mvPerf β hG (μstar.prodMix μ hδ0 hδ1) < G.mvPerf β hG μstar := Iff.rfl

/-- First-order stationary point of `J` under unilateral policy perturbations. -/
def TeamStochasticGame.IsFirstOrderStationary (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) : Prop :=
  ∀ (i : ι) (μi : AgentPolicy S (A i)),
    ∑ s : S, G.stationary hG μ s * ∑ a : ∀ i, A i, (μ.update i μi).jointProb s a *
      G.mvAdv β hG μ s a ≤ 0

lemma TeamStochasticGame.isFirstOrderStationary_def (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) :
    G.IsFirstOrderStationary β hG μ = (∀ (i : ι) (μi : AgentPolicy S (A i)),
      ∑ s : S, G.stationary hG μ s * ∑ a : ∀ i, A i, (μ.update i μi).jointProb s a *
        G.mvAdv β hG μ s a ≤ 0) := rfl

@[simp, grind =]
lemma TeamStochasticGame.isFirstOrderStationary_iff (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) :
    G.IsFirstOrderStationary β hG μ ↔ ∀ (i : ι) (μi : AgentPolicy S (A i)),
      ∑ s : S, G.stationary hG μ s * ∑ a : ∀ i, A i, (μ.update i μi).jointProb s a *
        G.mvAdv β hG μ s a ≤ 0 := Iff.rfl

/-- First-order stationarity is equivalent to nonpositivity of all unilateral directional
derivatives. -/
theorem TeamStochasticGame.isFirstOrderStationary_iff_derivWithin_nonpos (β : ℝ)
    (hG : G.IsErgodic) (μ : JointPolicy ι S A) :
    G.IsFirstOrderStationary β hG μ ↔ ∀ (i : ι) (μi : AgentPolicy S (A i)),
      derivWithin (G.mvPerfMix β hG μ (μ.update i μi)) (Set.Icc (0 : ℝ) 1) 0 ≤ 0 := by
  simp_rw [G.derivWithin_mvPerfMix_zero, G.isFirstOrderStationary_iff]

/-- Every local Nash equilibrium is a first-order stationary point. -/
theorem TeamStochasticGame.IsLocalNE.isFirstOrderStationary {β : ℝ} {hG : G.IsErgodic}
    {μstar : JointPolicy ι S A} (hLNE : G.IsLocalNE β hG μstar) :
    G.IsFirstOrderStationary β hG μstar := by
  rw [G.isFirstOrderStationary_iff_derivWithin_nonpos]
  intro i μi
  obtain ⟨δbar, hδbar, hle⟩ := hLNE
  have hderiv := G.hasDerivWithinAt_mvPerfMix β hG μstar (μstar.update i μi)
  have hslope_le : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      slope (G.mvPerfMix β hG μstar (μstar.update i μi)) 0 δ ≤ 0 := by
    have hmem : Set.Ioo (0 : ℝ) (min 1 δbar) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (lt_min zero_lt_one hδbar.1)
    filter_upwards [hmem] with δ hδ
    have hδ0 : 0 ≤ δ := hδ.1.le
    have hδ1 : δ ≤ 1 := hδ.2.le.trans (min_le_left _ _)
    rw [slope_def_field, sub_zero, G.mvPerfMix_zero,
      ← G.mvPerf_update_mix_eq_mvPerfMix β hG μstar i μi hδ0 hδ1]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hle δ ⟨hδ.1, hδ.2.le.trans (min_le_right _ _)⟩ hδ0 hδ1 i μi)) hδ0
  have hle_filt : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0 :=
    nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
      fun δ ⟨h0, h1⟩ ↦ ⟨⟨h0.le, h1.le⟩, ne_of_gt h0⟩)
  rw [hderiv.derivWithin (uniqueDiffOn_Icc_zero_one 0 ⟨le_rfl, zero_le_one⟩)]
  exact le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hderiv).mono_left hle_filt) hslope_le

private lemma determinize_single_pair (β : ℝ) (hG : G.IsErgodic) (hβ : 0 ≤ β)
    (μ : JointPolicy ι S A) (i : ι) (s₀ : S) [Nonempty (A i)] [DecidableEq (A i)] :
    ∃ a₀ : A i, G.mvPerf β hG μ ≤ G.mvPerf β hG (μ.update i (pointDetPolicy (μ i) s₀ a₀)) := by
  classical
  let h (a₀ : A i) : ℝ := ∑ a : ∀ j, A j,
    (if a i = a₀ then ∏ j ∈ Finset.univ.erase i, μ j s₀ (a j) else 0) * G.mvAdv β hG μ s₀ a
  have hsum_h : ∑ a₀ : A i, μ i s₀ a₀ * h a₀ = 0 := by
    have h1 : ∑ a₀ : A i, μ i s₀ a₀ * h a₀ =
        ∑ a : ∀ j, A j, μ.jointProb s₀ a * G.mvAdv β hG μ s₀ a := by
      simp_rw [h, Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hterm (a₀ : A i) :
          μ i s₀ a₀ * ((if a i = a₀ then ∏ j ∈ Finset.univ.erase i, μ j s₀ (a j) else 0) *
            G.mvAdv β hG μ s₀ a) =
          if a₀ = a i then μ.jointProb s₀ a * G.mvAdv β hG μ s₀ a else 0 := by
        by_cases hEq : a₀ = a i
        · subst hEq; simp only [JointPolicy.jointProb_apply, ite_true]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; ring
        · simp [hEq, Ne.symm hEq]
      simp_rw [hterm]; simp [Finset.sum_ite_eq']
    rw [h1, G.expected_mvAdv_eq_zero]
  obtain ⟨a₀, -, ha₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (A i)) h
    Finset.univ_nonempty
  have ha₀_nonneg : 0 ≤ h a₀ := by
    have hle := Finset.sum_le_sum (s := Finset.univ) fun b _ ↦
      mul_le_mul_of_nonneg_left (ha₀_max b (Finset.mem_univ b)) ((μ i).nonneg s₀ b)
    rw [hsum_h, ← Finset.sum_mul, (μ i).sum_eq_one s₀, one_mul] at hle; exact hle
  refine ⟨a₀, ?_⟩
  let μi' := pointDetPolicy (μ i) s₀ a₀
  have hdiff := G.mvPerf_difference β hG μ (μ.update i μi')
  have hrow (s : S) : ∑ a : ∀ j, A j, (μ.update i μi').jointProb s a * G.mvAdv β hG μ s a =
      if s = s₀ then h a₀ else 0 := by
    by_cases hs : s = s₀
    · subst hs; simp only [↓reduceIte]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [JointPolicy.jointProb_apply]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), JointPolicy.update_apply_same,
        pointDetPolicy_apply_self]
      have hrest : ∏ j ∈ Finset.univ.erase i, (μ.update i μi') j s (a j) =
          ∏ j ∈ Finset.univ.erase i, μ j s (a j) :=
        Finset.prod_congr rfl fun j hj ↦
          by rw [JointPolicy.update_apply_ne _ (Finset.ne_of_mem_erase hj)]
      rw [hrest]; by_cases hai : a i = a₀ <;> simp [hai]
    · simp only [hs, ↓reduceIte]
      have hjp : (μ.update i μi').jointProb s = μ.jointProb s := by
        ext a; simp only [JointPolicy.jointProb_apply]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        by_cases hji : j = i
        · subst hji; rw [JointPolicy.update_apply_same, pointDetPolicy_apply_ne _ hs]
        · rw [JointPolicy.update_apply_ne _ hji]
      rw [hjp, G.expected_mvAdv_eq_zero]
  have hterm_nonneg : 0 ≤ ∑ s : S, G.stationary hG (μ.update i μi') s *
      ∑ a : ∀ j, A j, (μ.update i μi').jointProb s a * G.mvAdv β hG μ s a := by
    simp_rw [hrow, mul_ite, mul_zero]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact mul_nonneg (G.stationary_nonneg hG (μ.update i μi') s₀) ha₀_nonneg
  have hquad_nonneg : 0 ≤ β * (G.avgReward hG (μ.update i μi') - G.avgReward hG μ) ^ 2 :=
    mul_nonneg hβ (sq_nonneg _)
  linarith

private lemma determinize_finset (β : ℝ) (hG : G.IsErgodic) (hβ : 0 ≤ β)
    [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)] (K : Finset (ι × S))
    (μ : JointPolicy ι S A) :
    ∃ μ' : JointPolicy ι S A, G.mvPerf β hG μ ≤ G.mvPerf β hG μ' ∧
      (∀ p ∈ K, ∃ a₀ : A p.1, ∀ a : A p.1, μ' p.1 p.2 a = if a = a₀ then 1 else 0) := by
  classical
  induction K using Finset.induction with
  | empty => exact ⟨μ, le_rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert p K hp ih =>
    obtain ⟨μ₁, hJ₁, hdet₁⟩ := ih
    obtain ⟨a₀, hJ₂⟩ := determinize_single_pair G β hG hβ μ₁ p.1 p.2
    let μi' := pointDetPolicy (μ₁ p.1) p.2 a₀
    refine ⟨μ₁.update p.1 μi', hJ₁.trans hJ₂, fun q hq ↦ ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqK
    · exact ⟨a₀, fun a ↦ by
        rw [JointPolicy.update_apply_same]; exact pointDetPolicy_apply_self _ _ _ _⟩
    · have hne : q ≠ p := fun h ↦ hp (h ▸ hqK)
      obtain ⟨b₀, hb₀⟩ := hdet₁ q hqK
      refine ⟨b₀, fun a ↦ ?_⟩
      rcases q with ⟨q1, q2⟩; dsimp only at hb₀ ⊢
      by_cases hq1 : q1 = p.1
      · subst hq1
        have hq2 : q2 ≠ p.2 := fun hs ↦ hne (Prod.ext rfl hs)
        rw [JointPolicy.update_apply_same, pointDetPolicy_apply_ne _ hq2]; exact hb₀ a
      · rw [JointPolicy.update_apply_ne _ hq1]; exact hb₀ a

/-- Existence of a deterministic globally optimal Nash equilibrium when `β ≥ 0`. -/
theorem TeamStochasticGame.exists_det_isOptimal_and_isNE (β : ℝ) (hG : G.IsErgodic) (hβ : 0 ≤ β)
    [∀ i, Nonempty (A i)] [∀ i, DecidableEq (A i)] :
    ∃ d : DetJointPolicy ι S A,
      (∀ μ : JointPolicy ι S A, G.mvPerf β hG μ ≤ G.mvPerf β hG d.toJointPolicy) ∧
      G.IsNashEquilibrium β hG d.toJointPolicy := by
  obtain ⟨μstar, -, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (G.continuous_mvPerf β hG).continuousOn
  obtain ⟨μ', hJ, hdet⟩ := determinize_finset G β hG hβ Finset.univ μstar
  let d : DetJointPolicy ι S A := fun i s ↦ (hdet (i, s) (Finset.mem_univ (i, s))).choose
  have hd_eq : d.toJointPolicy = μ' := by
    ext i s a; change d.toJointPolicy i s a = μ' i s a
    rw [DetJointPolicy.toJointPolicy_apply]
    exact ((hdet (i, s) (Finset.mem_univ (i, s))).choose_spec a).symm
  have hopt : ∀ μ : JointPolicy ι S A, G.mvPerf β hG μ ≤ G.mvPerf β hG d.toJointPolicy := by
    intro μ; rw [hd_eq]; exact (hmax (Set.mem_univ μ)).trans hJ
  exact ⟨d, hopt, fun i μi ↦ hopt (d.toJointPolicy.update i μi)⟩

private noncomputable def agentAdvWeight (β : ℝ) (hG : G.IsErgodic)
    (ν : JointPolicy ι S A) (i : ι) (s : S) (ai : A i) : ℝ :=
  let _ := Classical.decEq (A i)
  G.stationary hG ν s * ∑ a : ∀ j, A j,
    (if a i = ai then ∏ j ∈ Finset.univ.erase i, ν j s (a j) else 0) * G.mvAdv β hG ν s a

private lemma continuous_agentAdvWeight (β : ℝ) (hG : G.IsErgodic) (i : ι) (s : S)
    (ai : A i) : Continuous (fun ν : JointPolicy ι S A ↦ agentAdvWeight G β hG ν i s ai) := by
  classical
  have heq (ν : JointPolicy ι S A) :
      agentAdvWeight G β hG ν i s ai = G.stationary hG ν s * ∑ a : ∀ j, A j,
        (if a i = ai then ∏ j ∈ Finset.univ.erase i, ν j s (a j) else 0) * G.mvAdv β hG ν s a := by
    simp only [agentAdvWeight]
  simp_rw [heq]
  refine (G.continuous_stationary hG s).mul (continuous_finsetSum Finset.univ fun a _ ↦ ?_)
  refine Continuous.mul ?_ (G.continuous_mvAdv β hG s a)
  by_cases hai : a i = ai
  · simp only [hai, ↓reduceIte]
    exact continuous_finsetProd _ fun j _ ↦
      (AgentPolicy.continuous_apply s (a j)).comp (continuous_apply j)
  · simp only [hai, ↓reduceIte]; exact continuous_const

private lemma sum_agentAdvWeight_eq (β : ℝ) (hG : G.IsErgodic) (ν : JointPolicy ι S A)
    (i : ι) (μi : AgentPolicy S (A i)) :
    ∑ s : S, ∑ ai : A i, μi s ai * agentAdvWeight G β hG ν i s ai =
      ∑ s : S, G.stationary hG ν s * ∑ a : ∀ j, A j,
        (ν.update i μi).jointProb s a * G.mvAdv β hG ν s a := by
  classical
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.mul_sum]
  have hsplit : ∑ ai : A i, μi s ai * agentAdvWeight G β hG ν i s ai =
      ∑ a : ∀ j, A j, (∑ ai : A i, if a i = ai then
        G.stationary hG ν s * (μi s ai * ∏ j ∈ Finset.univ.erase i, ν j s (a j)) *
          G.mvAdv β hG ν s a else 0) := by
    simp_rw [agentAdvWeight, mul_left_comm (μi s _) (G.stationary hG ν s), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun ai _ ↦ by split_ifs <;> ring
  rw [hsplit]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hsingle : (∑ ai : A i, if a i = ai then
      G.stationary hG ν s * (μi s ai * ∏ j ∈ Finset.univ.erase i, ν j s (a j)) *
        G.mvAdv β hG ν s a else 0) =
      G.stationary hG ν s * (μi s (a i) * ∏ j ∈ Finset.univ.erase i, ν j s (a j)) *
        G.mvAdv β hG ν s a := by simp [Finset.sum_ite_eq]
  rw [hsingle]; simp only [JointPolicy.jointProb_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), JointPolicy.update_apply_same]
  have hrest : ∏ j ∈ Finset.univ.erase i, (ν.update i μi) j s (a j) =
      ∏ j ∈ Finset.univ.erase i, ν j s (a j) :=
    Finset.prod_congr rfl fun j hj ↦
      by rw [JointPolicy.update_apply_ne _ (Finset.ne_of_mem_erase hj)]
  rw [hrest]; ring

private lemma sum_self_agentAdvWeight_eq_zero (β : ℝ) (hG : G.IsErgodic)
    (ν : JointPolicy ι S A) (i : ι) (s : S) :
    ∑ ai : A i, ν i s ai * agentAdvWeight G β hG ν i s ai = 0 := by
  classical
  have hrow_eq : ∑ ai : A i, ν i s ai * agentAdvWeight G β hG ν i s ai =
      G.stationary hG ν s * ∑ a : ∀ j, A j, ν.jointProb s a * G.mvAdv β hG ν s a := by
    rw [Finset.mul_sum]
    have hsplit : ∑ ai : A i, ν i s ai * agentAdvWeight G β hG ν i s ai =
        ∑ a : ∀ j, A j, ∑ ai : A i, if a i = ai then
          G.stationary hG ν s * (ν i s ai * ∏ j ∈ Finset.univ.erase i, ν j s (a j)) *
            G.mvAdv β hG ν s a else 0 := by
      simp_rw [agentAdvWeight, mul_left_comm (ν i s _) (G.stationary hG ν s), Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun ai _ ↦ by split_ifs <;> ring
    rw [hsplit]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, JointPolicy.jointProb_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; ring
  rw [hrow_eq, G.expected_mvAdv_eq_zero, mul_zero]

private lemma prodMix_deriv_eq_sum_agentAdvWeight (β : ℝ) (hG : G.IsErgodic)
    (α γ ν : JointPolicy ι S A) :
    (∑ s : S, G.stationary hG ν s * ∑ a : ∀ k, A k,
      (∑ i : ι, (γ i s (a i) - α i s (a i)) *
        ∏ j ∈ Finset.univ.erase i, ν j s (a j)) * G.mvAdv β hG ν s a) =
      ∑ i : ι, ∑ s : S, ∑ ai : A i, (γ i s ai - α i s ai) * agentAdvWeight G β hG ν i s ai := by
  classical
  have h1 (s : S) : G.stationary hG ν s * ∑ a : ∀ k, A k,
      (∑ i : ι, (γ i s (a i) - α i s (a i)) * ∏ j ∈ Finset.univ.erase i, ν j s (a j)) *
        G.mvAdv β hG ν s a =
      ∑ i : ι, ∑ ai : A i, (γ i s ai - α i s ai) * agentAdvWeight G β hG ν i s ai := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [agentAdvWeight, mul_left_comm (_ - _) (G.stationary hG ν s), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hterm (ai : A i) : G.stationary hG ν s * ((γ i s ai - α i s ai) *
        ((if a i = ai then ∏ j ∈ Finset.univ.erase i, ν j s (a j) else 0) * G.mvAdv β hG ν s a)) =
        if ai = a i then G.stationary hG ν s * (((γ i s (a i) - α i s (a i)) *
          ∏ j ∈ Finset.univ.erase i, ν j s (a j)) * G.mvAdv β hG ν s a) else 0 := by
      by_cases hEq : ai = a i
      · subst hEq; simp only [ite_true]; ring
      · simp [hEq, Ne.symm hEq]
    simp_rw [hterm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [h1]; exact Finset.sum_comm

private lemma exists_ball_jointPolicy_agentAdvWeight (β : ℝ) (hG : G.IsErgodic)
    (μstar : JointPolicy ι S A) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ ν : JointPolicy ι S A,
      (∀ (j : ι) (s : S) (b : A j), |ν j s b - μstar j s b| < r) →
      ∀ (i : ι) (s : S) (ai : A i),
        |agentAdvWeight G β hG ν i s ai - agentAdvWeight G β hG μstar i s ai| < ε := by
  let U : Set (JointPolicy ι S A) := ⋂ (i : ι) (s : S) (ai : A i),
    (fun ν ↦ agentAdvWeight G β hG ν i s ai) ⁻¹'
      Metric.ball (agentAdvWeight G β hG μstar i s ai) ε
  have hU_open : IsOpen U := isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun s ↦
    isOpen_iInter_of_finite fun ai ↦
      Metric.isOpen_ball.preimage (continuous_agentAdvWeight G β hG i s ai)
  have hU_nhds : U ∈ 𝓝 μstar := hU_open.mem_nhds (by
    simp only [U, Set.mem_iInter, Set.mem_preimage, Metric.mem_ball, dist_self]
    exact fun _ _ _ ↦ hε)
  rw [nhds_pi, Filter.mem_pi] at hU_nhds
  obtain ⟨_, _, t, ht_nhds, ht_sub⟩ := hU_nhds
  have hcoord (j : ι) : ∃ rj : ℝ, 0 < rj ∧
      ∀ μj : AgentPolicy S (A j), (∀ s b, |μj s b - μstar j s b| < rj) → μj ∈ t j := by
    have hmem : t j ∈ @nhds _ (TopologicalSpace.induced
        (fun μj : AgentPolicy S (A j) ↦ (μj : S → A j → ℝ)) inferInstance) (μstar j) := ht_nhds j
    rw [nhds_induced, Filter.mem_comap] at hmem; obtain ⟨W, hW_nhds, hW_sub⟩ := hmem
    rw [nhds_pi, Filter.mem_pi] at hW_nhds; obtain ⟨_, _, u, hu_nhds, hu_sub⟩ := hW_nhds
    have hsu (s : S) : ∃ rs : ℝ, 0 < rs ∧
        ∀ g : A j → ℝ, (∀ b, |g b - μstar j s b| < rs) → g ∈ u s := by
      have hus := hu_nhds s; rw [nhds_pi, Filter.mem_pi] at hus
      obtain ⟨_, _, v, hv_nhds, hv_sub⟩ := hus
      have hba (b : A j) : ∃ rb : ℝ, 0 < rb ∧ ∀ x : ℝ, |x - μstar j s b| < rb → x ∈ v b := by
        obtain ⟨rb, hrb, hball⟩ := Metric.mem_nhds_iff.mp (hv_nhds b)
        exact ⟨rb, hrb, fun x hx ↦ hball (by simpa [Real.dist_eq] using hx)⟩
      choose rbs hrbs_pos hrbs_mem using hba
      by_cases hne : (Finset.univ : Finset (A j)).Nonempty
      · exact ⟨Finset.univ.inf' hne rbs, (Finset.lt_inf'_iff hne).mpr fun b _ ↦ hrbs_pos b,
          fun g hg ↦ hv_sub fun b _ ↦ hrbs_mem b (g b)
            ((hg b).trans_le (Finset.inf'_le rbs (Finset.mem_univ b)))⟩
      · exact ⟨1, zero_lt_one, fun _ _ ↦ hv_sub fun b _ ↦ (hne ⟨b, Finset.mem_univ b⟩).elim⟩
    choose rss hrss_pos hrss_mem using hsu
    exact ⟨Finset.univ.inf' Finset.univ_nonempty rss,
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun s _ ↦ hrss_pos s, fun μj hμj ↦
      hW_sub (hu_sub fun s _ ↦ hrss_mem s (μj s) fun b ↦
        (hμj s b).trans_le (Finset.inf'_le rss (Finset.mem_univ s)))⟩
  choose rjs hrjs_pos hrjs_mem using hcoord
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · refine ⟨Finset.univ.inf' hne rjs,
      (Finset.lt_inf'_iff hne).mpr fun j _ ↦ hrjs_pos j, fun ν hν i s ai ↦ ?_⟩
    have hνU : ν ∈ U := ht_sub fun j _ ↦ hrjs_mem j (ν j) fun s b ↦
      (hν j s b).trans_le (Finset.inf'_le rjs (Finset.mem_univ j))
    simp only [U, Set.mem_iInter, Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hνU
    exact hνU i s ai
  · exact ⟨1, zero_lt_one, fun _ _ i _ _ ↦ (hne ⟨i, Finset.mem_univ i⟩).elim⟩

private lemma agentAdvWeight_nonpos_of_isFirstOrderStationary (β : ℝ) (hG : G.IsErgodic)
    {μstar : JointPolicy ι S A} (hstat : G.IsFirstOrderStationary β hG μstar)
    (i : ι) (s : S) (ai : A i) : agentAdvWeight G β hG μstar i s ai ≤ 0 := by
  classical
  let μi' := pointDetPolicy (μstar i) s ai
  have hle := hstat i μi'
  rw [← sum_agentAdvWeight_eq G β hG μstar i μi'] at hle
  have hcalc : (∑ s' : S, ∑ b : A i, μi' s' b * agentAdvWeight G β hG μstar i s' b) =
      agentAdvWeight G β hG μstar i s ai := by
    have hrow (s' : S) : ∑ b : A i, μi' s' b * agentAdvWeight G β hG μstar i s' b =
        if s' = s then agentAdvWeight G β hG μstar i s ai else 0 := by
      by_cases hs : s' = s
      · subst hs; simp [μi', pointDetPolicy_apply_self, Finset.sum_ite_eq']
      · simp [μi', hs, pointDetPolicy_apply_ne _ hs, sum_self_agentAdvWeight_eq_zero]
    simp_rw [hrow]; simp [Finset.sum_ite_eq']
  rwa [hcalc] at hle

private lemma policy_eq_zero_of_agentAdvWeight_ne_zero (β : ℝ) (hG : G.IsErgodic)
    {μstar : JointPolicy ι S A} (hstat : G.IsFirstOrderStationary β hG μstar)
    {i : ι} {s : S} {b : A i} (hb : agentAdvWeight G β hG μstar i s b ≠ 0) :
    μstar i s b = 0 := by
  have hlt := lt_of_le_of_ne (agentAdvWeight_nonpos_of_isFirstOrderStationary G β hG hstat i s b) hb
  have h0 := sum_self_agentAdvWeight_eq_zero G β hG μstar i s
  have hle : ∀ x ∈ (Finset.univ : Finset (A i)),
      0 ≤ -(μstar i s x * agentAdvWeight G β hG μstar i s x) := fun x _ ↦
    neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ((μstar i).nonneg s x)
      (agentAdvWeight_nonpos_of_isFirstOrderStationary G β hG hstat i s x))
  have hneg : ∑ x : A i, -(μstar i s x * agentAdvWeight G β hG μstar i s x) = 0 := by
    rw [Finset.sum_neg_distrib, h0, neg_zero]
  have hb0 := (Finset.sum_eq_zero_iff_of_nonneg hle).mp hneg b (Finset.mem_univ b)
  rw [neg_eq_zero, mul_eq_zero] at hb0; exact hb0.resolve_right hlt.ne

private lemma eq_zero_of_isFirstOrderStationary_of_deriv_eq_zero (β : ℝ) (hG : G.IsErgodic)
    {μstar : JointPolicy ι S A} (hstat : G.IsFirstOrderStationary β hG μstar)
    {i : ι} {μi' : AgentPolicy S (A i)}
    (hderiv : derivWithin (G.mvPerfMix β hG μstar (μstar.update i μi'))
      (Set.Icc (0 : ℝ) 1) 0 = 0) (s : S) :
    ∑ a : ∀ j, A j, (μstar.update i μi').jointProb s a * G.mvAdv β hG μstar s a = 0 := by
  rw [G.derivWithin_mvPerfMix_zero] at hderiv
  have hrow_nonpos (s' : S) :
      ∑ a : ∀ j, A j, (μstar.update i μi').jointProb s' a * G.mvAdv β hG μstar s' a ≤ 0 := by
    let νi : AgentPolicy S (A i) :=
      { toFun := fun t a ↦ if t = s' then μi' s' a else μstar i t a
        isProbDist := fun t ↦ by
          by_cases ht : t = s'
          · subst ht; simp only [↓reduceIte]; exact μi'.isProbDist t
          · simp only [ht, ↓reduceIte]; exact (μstar i).isProbDist t }
    have hle := hstat i νi
    have hsplit (t : S) : G.stationary hG μstar t * ∑ a : ∀ j, A j,
          (μstar.update i νi).jointProb t a * G.mvAdv β hG μstar t a =
        if t = s' then G.stationary hG μstar s' * ∑ a : ∀ j, A j,
          (μstar.update i μi').jointProb s' a * G.mvAdv β hG μstar s' a else 0 := by
      by_cases ht : t = s'
      · subst ht; simp only [↓reduceIte]; congr 1; refine Finset.sum_congr rfl fun a _ ↦ ?_
        have hjp : (μstar.update i νi).jointProb t a = (μstar.update i μi').jointProb t a := by
          simp only [JointPolicy.jointProb_apply]; refine Finset.prod_congr rfl fun j _ ↦ ?_
          by_cases hji : j = i
          · subst hji; simp [νi]
          · simp [JointPolicy.update_apply_ne _ hji]
        rw [hjp]
      · simp only [ht, ↓reduceIte]
        have hjp : (μstar.update i νi).jointProb t = μstar.jointProb t := by
          ext a; simp only [JointPolicy.jointProb_apply]; refine Finset.prod_congr rfl fun j _ ↦ ?_
          by_cases hji : j = i
          · subst hji; simp [νi, ht]
          · simp [JointPolicy.update_apply_ne _ hji]
        rw [hjp, G.expected_mvAdv_eq_zero, mul_zero]
    simp_rw [hsplit] at hle; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hle
    exact nonpos_of_mul_nonpos_right hle (G.stationary_pos hG μstar s')
  have hterm_nonneg : ∀ s' ∈ (Finset.univ : Finset S), 0 ≤ -(G.stationary hG μstar s' *
      ∑ a : ∀ j, A j, (μstar.update i μi').jointProb s' a * G.mvAdv β hG μstar s' a) :=
    fun s' _ ↦ neg_nonneg.mpr
      (mul_nonpos_of_nonneg_of_nonpos (G.stationary_nonneg hG μstar s') (hrow_nonpos s'))
  have hneg : ∑ s' : S, -(G.stationary hG μstar s' *
      ∑ a : ∀ j, A j, (μstar.update i μi').jointProb s' a * G.mvAdv β hG μstar s' a) = 0 := by
    rw [Finset.sum_neg_distrib, hderiv, neg_zero]
  have hs := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hneg s (Finset.mem_univ s)
  rw [neg_eq_zero, mul_eq_zero] at hs; exact hs.resolve_left (G.stationary_pos hG μstar s).ne'

private lemma strictFirstOrder_implies_det_and_neg (β : ℝ) (hG : G.IsErgodic)
    (μstar : JointPolicy ι S A)
    (hstrict : ∀ (i : ι) (μi : AgentPolicy S (A i)), μi ≠ μstar i →
      derivWithin (G.mvPerfMix β hG μstar (μstar.update i μi)) (Set.Icc (0 : ℝ) 1) 0 < 0)
    (i : ι) (s : S) (b : A i) (hb : μstar i s b < 1) :
    agentAdvWeight G β hG μstar i s b < 0 := by
  classical
  let μi' := pointDetPolicy (μstar i) s b
  have hne : μi' ≠ μstar i := fun hEq ↦ by
    have hvb := congrFun (DFunLike.congr_fun hEq s) b
    rw [pointDetPolicy_apply_self] at hvb
    simp only [↓reduceIte] at hvb; linarith
  have hlt := hstrict i μi' hne
  rw [G.derivWithin_mvPerfMix_zero, ← sum_agentAdvWeight_eq G β hG μstar i μi'] at hlt
  have hcalc : (∑ s' : S, ∑ a : A i, μi' s' a * agentAdvWeight G β hG μstar i s' a) =
      agentAdvWeight G β hG μstar i s b := by
    have hrow (s' : S) : ∑ a : A i, μi' s' a * agentAdvWeight G β hG μstar i s' a =
        if s' = s then agentAdvWeight G β hG μstar i s b else 0 := by
      by_cases hs : s' = s
      · subst hs; simp [μi', pointDetPolicy_apply_self, Finset.sum_ite_eq']
      · simp [μi', hs, pointDetPolicy_apply_ne _ hs, sum_self_agentAdvWeight_eq_zero]
    simp_rw [hrow]; simp [Finset.sum_ite_eq']
  rwa [hcalc] at hlt

private lemma prodMix_deriv_pert_le (β : ℝ) (hG : G.IsErgodic) (μstar α γ ν : JointPolicy ι S A)
    {c₀ : ℝ}
    (hpert : ∀ (j : ι) (s : S) (b : A j),
      |agentAdvWeight G β hG ν j s b - agentAdvWeight G β hG μstar j s b| < c₀ / 4)
    (hbase : ∑ j : ι, ∑ s : S, ∑ b : A j, (γ j s b - α j s b) *
      agentAdvWeight G β hG μstar j s b ≤
      -(c₀ / 2) * ∑ j : ι, ∑ s : S, ∑ b : A j, |γ j s b - α j s b|) :
    ∑ j : ι, ∑ s : S, ∑ b : A j, (γ j s b - α j s b) * agentAdvWeight G β hG ν j s b ≤
      -(c₀ / 4) * ∑ j : ι, ∑ s : S, ∑ b : A j, |γ j s b - α j s b| := by
  have hdiff_bound :
      (∑ j : ι, ∑ s : S, ∑ b : A j, (γ j s b - α j s b) *
        (agentAdvWeight G β hG ν j s b - agentAdvWeight G β hG μstar j s b)) ≤
        (c₀ / 4) * ∑ j : ι, ∑ s : S, ∑ b : A j, |γ j s b - α j s b| := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun b _ ↦ ?_
    calc (γ j s b - α j s b) *
          (agentAdvWeight G β hG ν j s b - agentAdvWeight G β hG μstar j s b)
        ≤ |γ j s b - α j s b| *
          |agentAdvWeight G β hG ν j s b - agentAdvWeight G β hG μstar j s b| :=
          by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |γ j s b - α j s b| * (c₀ / 4) :=
          mul_le_mul_of_nonneg_left (hpert j s b).le (abs_nonneg _)
      _ = (c₀ / 4) * |γ j s b - α j s b| := mul_comm _ _
  have hsplit :
      (∑ j : ι, ∑ s : S, ∑ b : A j, (γ j s b - α j s b) * agentAdvWeight G β hG ν j s b) =
      (∑ j : ι, ∑ s : S, ∑ b : A j, (γ j s b - α j s b) * agentAdvWeight G β hG μstar j s b) +
      (∑ j : ι, ∑ s : S, ∑ b : A j, (γ j s b - α j s b) *
        (agentAdvWeight G β hG ν j s b - agentAdvWeight G β hG μstar j s b)) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦
      Finset.sum_congr rfl fun b _ ↦ by ring
  linarith

private lemma isStrictLocalMax_of_strict_firstOrder (β : ℝ) (hG : G.IsErgodic)
    (μstar : JointPolicy ι S A)
    (hstrict : ∀ (i : ι) (μi : AgentPolicy S (A i)), μi ≠ μstar i →
      derivWithin (G.mvPerfMix β hG μstar (μstar.update i μi)) (Set.Icc (0 : ℝ) 1) 0 < 0) :
    G.IsStrictLocalMax β hG μstar := by
  classical
  let P := Σ i : ι, S × A i
  let Sneg : Finset P := Finset.univ.filter fun p ↦ μstar p.1 p.2.1 p.2.2 < 1
  by_cases hSne : Sneg.Nonempty
  · have hdet : ∀ (i : ι) (s : S), ∃ a₀ : A i, μstar i s a₀ = 1 := by
      intro i s; by_contra hall; push Not at hall
      have hw_neg : ∀ b : A i, agentAdvWeight G β hG μstar i s b < 0 := fun b ↦
        strictFirstOrder_implies_det_and_neg G β hG μstar hstrict i s b
          (lt_of_le_of_ne ((μstar i).le_one s b) (hall b))
      have hle_zero : ∀ b ∈ (Finset.univ : Finset (A i)),
          μstar i s b * agentAdvWeight G β hG μstar i s b ≤ 0 := fun b _ ↦
        mul_nonpos_of_nonneg_of_nonpos ((μstar i).nonneg s b) (hw_neg b).le
      have hex : ∃ b ∈ (Finset.univ : Finset (A i)),
          μstar i s b * agentAdvWeight G β hG μstar i s b < 0 := by
        by_contra hnone; push Not at hnone
        have hall0 : ∀ b : A i, μstar i s b = 0 := fun b ↦
          (mul_eq_zero.mp (le_antisymm (hle_zero b (Finset.mem_univ b))
            (hnone b (Finset.mem_univ b)))).resolve_right (hw_neg b).ne
        have hsum := (μstar i).sum_eq_one s; simp [hall0] at hsum
      obtain ⟨b₀, hb₀, hlt0⟩ := hex
      have hsum_neg := Finset.sum_lt_sum (fun b _ ↦ hle_zero b (Finset.mem_univ b))
        ⟨b₀, Finset.mem_univ b₀, hlt0⟩
      simp only [Finset.sum_const_zero] at hsum_neg
      rw [sum_self_agentAdvWeight_eq_zero] at hsum_neg; exact lt_irrefl 0 hsum_neg
    let c₀ : ℝ := Sneg.inf' hSne fun p ↦ -agentAdvWeight G β hG μstar p.1 p.2.1 p.2.2
    have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff hSne).mpr fun p hp ↦
      neg_pos.mpr (strictFirstOrder_implies_det_and_neg G β hG μstar hstrict p.1 p.2.1 p.2.2
        (Finset.mem_filter.mp hp).2)
    have hweight_le : ∀ (i : ι) (s : S) (b : A i), μstar i s b < 1 →
        agentAdvWeight G β hG μstar i s b ≤ -c₀ := fun i s b hb ↦ by
      have hp : (⟨i, s, b⟩ : P) ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
      linarith [Finset.inf'_le (fun p : P ↦ -agentAdvWeight G β hG μstar p.1 p.2.1 p.2.2) hp]
    have hbase_bound (μ : JointPolicy ι S A) :
        ∑ i : ι, ∑ s : S, ∑ b : A i, (μ i s b - μstar i s b) *
          agentAdvWeight G β hG μstar i s b ≤
        -(c₀ / 2) * ∑ i : ι, ∑ s : S, ∑ b : A i, |μ i s b - μstar i s b| := by
      have hcell (i : ι) (s : S) : ∑ b : A i, (μ i s b - μstar i s b) *
          agentAdvWeight G β hG μstar i s b ≤ -(c₀ / 2) * ∑ b : A i, |μ i s b - μstar i s b| := by
        obtain ⟨a₀, ha₀⟩ := hdet i s
        have hzero_other : ∀ b ≠ a₀, μstar i s b = 0 := fun b hba ↦ by
          by_contra hbne
          have hpos : 0 < μstar i s b := lt_of_le_of_ne ((μstar i).nonneg s b) (Ne.symm hbne)
          have hsum_ge : μstar i s a₀ + μstar i s b ≤ ∑ x : A i, μstar i s x := by
            have := Finset.sum_le_sum_of_subset_of_nonneg (show {a₀, b} ⊆ Finset.univ by simp)
              fun x _ _ ↦ (μstar i).nonneg s x
            rwa [Finset.sum_pair hba.symm] at this
          rw [(μstar i).sum_eq_one s, ha₀] at hsum_ge; linarith
        have hwa₀ : agentAdvWeight G β hG μstar i s a₀ = 0 := by
          have h0 := sum_self_agentAdvWeight_eq_zero G β hG μstar i s
          have hsum_eq : ∑ b : A i, μstar i s b * agentAdvWeight G β hG μstar i s b =
              agentAdvWeight G β hG μstar i s a₀ := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀), ha₀, one_mul,
              Finset.sum_eq_zero (fun b hb ↦ by
                rw [hzero_other b (Finset.ne_of_mem_erase hb), zero_mul]), add_zero]
          linarith
        have hlhs : ∑ b : A i, (μ i s b - μstar i s b) * agentAdvWeight G β hG μstar i s b =
            ∑ b ∈ Finset.univ.erase a₀, μ i s b * agentAdvWeight G β hG μstar i s b := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀), hwa₀, mul_zero, zero_add]
          refine Finset.sum_congr rfl fun b hb ↦ by
            rw [hzero_other b (Finset.ne_of_mem_erase hb), sub_zero]
        have hlhs_le : ∑ b ∈ Finset.univ.erase a₀, μ i s b * agentAdvWeight G β hG μstar i s b ≤
            -c₀ * ∑ b ∈ Finset.univ.erase a₀, μ i s b := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun b hb ↦ ?_
          have hw := hweight_le i s b
            (by rw [hzero_other b (Finset.ne_of_mem_erase hb)]; exact zero_lt_one)
          nlinarith [(μ i).nonneg s b]
        have habs_eq : ∑ b : A i, |μ i s b - μstar i s b| =
            2 * ∑ b ∈ Finset.univ.erase a₀, μ i s b := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀), ha₀,
            abs_of_nonpos (sub_nonpos.mpr ((μ i).le_one s a₀))]
          have hrest_abs : ∑ b ∈ Finset.univ.erase a₀, |μ i s b - μstar i s b| =
              ∑ b ∈ Finset.univ.erase a₀, μ i s b := Finset.sum_congr rfl fun b hb ↦ by
            rw [hzero_other b (Finset.ne_of_mem_erase hb), sub_zero,
              abs_of_nonneg ((μ i).nonneg s b)]
          have hsum_rest : 1 - μ i s a₀ = ∑ b ∈ Finset.univ.erase a₀, μ i s b := by
            have htot := (μ i).sum_eq_one s
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a₀)] at htot; linarith
          rw [hrest_abs]; linarith
        rw [hlhs, habs_eq]; linarith
      calc ∑ i : ι, ∑ s : S, ∑ b : A i, (μ i s b - μstar i s b) *
              agentAdvWeight G β hG μstar i s b
          ≤ ∑ i : ι, ∑ s : S, -(c₀ / 2) * ∑ b : A i, |μ i s b - μstar i s b| :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun s _ ↦ hcell i s
        _ = -(c₀ / 2) * ∑ i : ι, ∑ s : S, ∑ b : A i, |μ i s b - μstar i s b| := by
            simp only [← Finset.mul_sum]
    obtain ⟨r, hr_pos, hr_ball⟩ :=
      exists_ball_jointPolicy_agentAdvWeight G β hG μstar (by positivity : 0 < c₀ / 4)
    refine ⟨min 1 (r / 2), ⟨lt_min zero_lt_one (half_pos hr_pos), min_le_left _ _⟩, ?_⟩
    intro δ hδ hδ0 hδ1 μ hμne
    have hL1_pos : 0 < ∑ i : ι, ∑ s : S, ∑ b : A i, |μ i s b - μstar i s b| := by
      by_contra hnot; push Not at hnot
      have hzero : ∑ i : ι, ∑ s : S, ∑ b : A i, |μ i s b - μstar i s b| = 0 :=
        le_antisymm hnot (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun s _ ↦
          Finset.sum_nonneg fun b _ ↦ abs_nonneg _)
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ Finset.sum_nonneg fun s _ ↦
        Finset.sum_nonneg fun b _ ↦ abs_nonneg _)] at hzero
      apply hμne; ext i s b
      have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ Finset.sum_nonneg fun b _ ↦
        abs_nonneg _)).mp (hzero i (Finset.mem_univ i)) s (Finset.mem_univ s)
      have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ ↦ abs_nonneg _)).mp hs b
        (Finset.mem_univ b)
      exact sub_eq_zero.mp (abs_eq_zero.mp hb)
    let φ : ℝ → ℝ := fun u ↦
      if h : u ∈ Set.Icc (0 : ℝ) 1 then G.mvPerf β hG (μstar.prodMix μ h.1 h.2) else 0
    let Dφ : ℝ → ℝ := fun u ↦
      if h : u ∈ Set.Icc (0 : ℝ) 1 then
        ∑ i : ι, ∑ s : S, ∑ b : A i, (μ i s b - μstar i s b) *
          agentAdvWeight G β hG (μstar.prodMix μ h.1 h.2) i s b
      else 0
    have hderiv_all : ∀ t ∈ Set.Icc (0 : ℝ) δ,
        HasDerivWithinAt φ (Dφ t) (Set.Icc (0 : ℝ) δ) t := fun t ht ↦ by
      have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans (hδ.2.trans (min_le_left _ _))⟩
      have hbase := G.hasDerivWithinAt_mvPerf_prodMix β hG μstar μ ht1
      rw [prodMix_deriv_eq_sum_agentAdvWeight] at hbase
      have hDeq : Dφ t = ∑ i : ι, ∑ s : S, ∑ ai : A i, (μ i s ai - μstar i s ai) *
          agentAdvWeight G β hG (μstar.prodMix μ ht1.1 ht1.2) i s ai := by
        simp only [Dφ, ht1, ↓reduceDIte]
      rw [← hDeq] at hbase
      exact hbase.mono (Set.Icc_subset_Icc_right (hδ.2.trans (min_le_left _ _)))
    have hD_neg : ∀ t ∈ interior (Set.Icc (0 : ℝ) δ), Dφ t < 0 := fun t ht ↦ by
      rw [interior_Icc] at ht
      have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le.trans (hδ.2.trans (min_le_left _ _))⟩
      have hclose (j : ι) (s : S) (b : A j) :
          |(μstar.prodMix μ ht1.1 ht1.2) j s b - μstar j s b| < r := by
        rw [JointPolicy.prodMix_apply, AgentPolicy.mix_apply]
        have heq : (1 - t) * μstar j s b + t * μ j s b - μstar j s b =
            t * (μ j s b - μstar j s b) := by ring
        rw [heq, abs_mul, abs_of_nonneg ht1.1]
        have habs_le : |μ j s b - μstar j s b| ≤ 1 := abs_sub_le_iff.mpr
          ⟨by linarith [(μ j).le_one s b, (μstar j).nonneg s b],
           by linarith [(μ j).nonneg s b, (μstar j).le_one s b]⟩
        calc t * |μ j s b - μstar j s b| ≤ t * 1 := mul_le_mul_of_nonneg_left habs_le ht1.1
          _ = t := mul_one t
          _ < δ := ht.2
          _ ≤ r / 2 := hδ.2.trans (min_le_right _ _)
          _ < r := half_lt_self hr_pos
      have hbound := prodMix_deriv_pert_le G β hG μstar μstar μ (μstar.prodMix μ ht1.1 ht1.2)
        (hr_ball (μstar.prodMix μ ht1.1 ht1.2) hclose) (hbase_bound μ)
      simp only [Dφ, ht1, ↓reduceDIte]
      exact lt_of_le_of_lt hbound
        (mul_neg_of_neg_of_pos (neg_neg_iff_pos.mpr (by positivity)) hL1_pos)
    have hanti := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc (0 : ℝ) δ)
      (fun t ht ↦ (hderiv_all t ht).continuousWithinAt)
      (fun t ht ↦ (hderiv_all t (interior_subset ht)).mono interior_subset) hD_neg
    have hlt := hanti ⟨le_rfl, hδ.1.le⟩ ⟨hδ.1.le, le_rfl⟩ hδ.1
    have h0 : φ 0 = G.mvPerf β hG μstar := by
      have h0Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
      simp only [φ, h0Icc, ↓reduceDIte]; congr 1; ext i s a
      change (μstar.prodMix μ h0Icc.1 h0Icc.2 i) s a = (μstar i) s a
      simp [JointPolicy.prodMix_apply]
    have hδeq : φ δ = G.mvPerf β hG (μstar.prodMix μ hδ0 hδ1) := by simp [φ, hδ0, hδ1]
    rwa [h0, hδeq] at hlt
  · refine ⟨1, ⟨zero_lt_one, le_rfl⟩, fun _ _ _ _ μ hμne ↦ ?_⟩
    exfalso; apply hμne; ext i s b
    have hall1 : ∀ (j : ι) (s' : S) (a : A j), μstar j s' a = 1 := fun j s' a ↦ by
      have hnot : (⟨j, s', a⟩ : P) ∉ Sneg := fun hmem ↦ hSne ⟨_, hmem⟩
      simp only [Sneg, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm ((μstar j).le_one s' a) hnot
    have hsub : Subsingleton (A i) := ⟨fun a₁ a₂ ↦ by
      by_contra hne
      have hge : μstar i s a₁ + μstar i s a₂ ≤ ∑ a : A i, μstar i s a := by
        have := Finset.sum_le_sum_of_subset_of_nonneg (show {a₁, a₂} ⊆ Finset.univ by simp)
          fun a _ _ ↦ (μstar i).nonneg s a
        rwa [Finset.sum_pair hne] at this
      rw [hall1 i s a₁, hall1 i s a₂, (μstar i).sum_eq_one s] at hge; linarith⟩
    have huniq : μ i s b = 1 := by
      have hsum := (μ i).sum_eq_one s; rwa [Fintype.sum_subsingleton _ b] at hsum
    change (μ i) s b = (μstar i) s b; rw [huniq, hall1 i s b]

/-- If every nontrivial unilateral directional derivative at `μ*` is strictly negative, then `μ*`
is a strict local Nash equilibrium. -/
theorem TeamStochasticGame.isStrictLocalNE_of_strict_firstOrder (β : ℝ) (hG : G.IsErgodic)
    (μstar : JointPolicy ι S A)
    (hstrict : ∀ (i : ι) (μi : AgentPolicy S (A i)), μi ≠ μstar i →
      derivWithin (G.mvPerfMix β hG μstar (μstar.update i μi)) (Set.Icc (0 : ℝ) 1) 0 < 0) :
    G.IsStrictLocalNE β hG μstar := by
  obtain ⟨δbar, hδbar, hmax⟩ := isStrictLocalMax_of_strict_firstOrder G β hG μstar hstrict
  refine ⟨δbar, hδbar, fun δ hδ hδ0 hδ1 i μi hne ↦ ?_⟩
  have hupdate_ne : μstar.update i μi ≠ μstar := fun hEq ↦
    hne (by simpa [JointPolicy.update_apply_same] using congrFun hEq i)
  rw [← JointPolicy.prodMix_update_eq μstar i μi hδ0 hδ1]
  exact hmax δ hδ hδ0 hδ1 (μstar.update i μi) hupdate_ne

private lemma avgReward_update_mix_eq_of_eqOn_Ioc (hG : G.IsErgodic) (μstar : JointPolicy ι S A)
    (i : ι) (μi' : AgentPolicy S (A i)) {δbar : ℝ} (hδbar : δbar ∈ Set.Ioc (0 : ℝ) 1)
    (hconst : ∀ δ ∈ Set.Ioc (0 : ℝ) δbar, ∀ (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1),
      G.avgReward hG (μstar.update i ((μstar i).mix μi' hδ0 hδ1)) = G.avgReward hG μstar)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    G.avgReward hG (μstar.update i ((μstar i).mix μi' ht0 ht1)) = G.avgReward hG μstar := by
  let μ₁ := μstar.update i μi'
  let P₀ := G.transitionMatrix μstar
  let P₁ := G.transitionMatrix μ₁
  let r₀ := G.expectedReward μstar
  let r₁ := G.expectedReward μ₁
  let X : Polynomial ℝ := Polynomial.X
  let Ppoly : Matrix S S (Polynomial ℝ) :=
    Matrix.of fun u v ↦ (1 - X) * Polynomial.C (P₀ u v) + X * Polynomial.C (P₁ u v)
  let Bpoly : Matrix S S (Polynomial ℝ) := 1 - Ppoly + Matrix.of fun _ _ ↦ (1 : Polynomial ℝ)
  let rpoly : S → Polynomial ℝ := fun s ↦ (1 - X) * Polynomial.C (r₀ s) + X * Polynomial.C (r₁ s)
  let dpoly : Polynomial ℝ := Bpoly.det
  let npoly : Polynomial ℝ := ∑ s : S, (∑ j : S, Bpoly.adjugate j s) * rpoly s
  let Q : Polynomial ℝ := npoly - Polynomial.C (G.avgReward hG μstar) * dpoly
  have heval_B (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      Bpoly.map (Polynomial.evalRingHom u) =
        1 - G.transitionMatrix (μstar.update i ((μstar i).mix μi' hu.1 hu.2)) + onesMatrix := by
    ext x y
    simp only [Bpoly, Ppoly, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.of_apply, Polynomial.coe_evalRingHom, onesMatrix, Polynomial.eval_add,
      Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C]
    have hPeq : G.transitionMatrix (μstar.update i ((μstar i).mix μi' hu.1 hu.2)) x y =
        (1 - u) * P₀ x y + u * P₁ x y := by
      simp only [P₀, P₁, μ₁, G.transitionMatrix_def,
        JointPolicy.jointProb_update_mix μstar i μi' hu.1 hu.2]
      rw [G.transitionMatrixOf_mixJointAction]
      simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hPeq]; dsimp only [X]; split_ifs <;> simp
  have heval_r (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) (s : S) :
      (rpoly s).eval u = G.expectedReward (μstar.update i ((μstar i).mix μi' hu.1 hu.2)) s := by
    have hjp := JointPolicy.jointProb_update_mix μstar i μi' hu.1 hu.2
    dsimp only [rpoly, r₀, r₁, μ₁, X]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C, G.expectedReward_apply, hjp,
      JointPolicy.mixJointAction_apply, add_mul, mul_assoc, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  have hd_ne (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) : dpoly.eval u ≠ 0 := by
    have hunit : IsUnit (Bpoly.map (Polynomial.evalRingHom u)) := by
      rw [heval_B u hu]
      exact (G.isUnichainOf
        (μstar.update i ((μstar i).mix μi' hu.1 hu.2)).isProbDist_jointProb
        (hG (μstar.update i ((μstar i).mix μi' hu.1 hu.2)))).isUnit_one_sub_add_ones
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    rw [← RingHom.mapMatrix_apply, ← (Polynomial.evalRingHom u).map_det Bpoly] at hdet
    exact hdet.ne_zero
  have heval_eta (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      npoly.eval u =
        G.avgReward hG (μstar.update i ((μstar i).mix μi' hu.1 hu.2)) * dpoly.eval u := by
    let μu := μstar.update i ((μstar i).mix μi' hu.1 hu.2)
    let Bu := 1 - G.transitionMatrix μu + onesMatrix
    have hBu_eq : Bpoly.map (Polynomial.evalRingHom u) = Bu := heval_B u hu
    have hdet_eq : dpoly.eval u = Bu.det := by
      change Polynomial.evalRingHom u Bpoly.det = Bu.det
      rw [(Polynomial.evalRingHom u).map_det Bpoly, RingHom.mapMatrix_apply, hBu_eq]
    have hadj_eq (j s : S) : (Bpoly.adjugate j s).eval u = Bu.adjugate j s := by
      change ((Polynomial.evalRingHom u).mapMatrix Bpoly.adjugate) j s = Bu.adjugate j s
      rw [(Polynomial.evalRingHom u).map_adjugate Bpoly, RingHom.mapMatrix_apply, hBu_eq]
    have hstat_eq (s : S) : G.stationary hG μu s * dpoly.eval u = ∑ j : S, Bu.adjugate j s := by
      have hcol := (G.isUnichainOf μu.isProbDist_jointProb (hG μu)).sum_one_sub_add_ones_inv_col s
      change ∑ j : S, Bu⁻¹ j s = _ at hcol
      have hinveq (j : S) : Bu⁻¹ j s = Bu.det⁻¹ * Bu.adjugate j s := by
        rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
      have hsum : G.stationary hG μu s = Bu.det⁻¹ * ∑ j : S, Bu.adjugate j s := by
        rw [G.stationary_def, stationaryOf_eq_unichain_stationary G μu.isProbDist_jointProb (hG μu),
          ← hcol]
        simp_rw [hinveq, ← Finset.mul_sum]
      rw [hsum, hdet_eq, mul_assoc, mul_comm _ Bu.det, ← mul_assoc,
        inv_mul_cancel₀ (hdet_eq ▸ hd_ne u hu), one_mul]
    have hneval : npoly.eval u = ∑ s : S, (∑ j : S, Bu.adjugate j s) * G.expectedReward μu s := by
      change Polynomial.evalRingHom u npoly = _
      simp only [npoly, map_sum, map_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      congr 1
      · exact Finset.sum_congr rfl fun j _ ↦ hadj_eq j s
      · exact heval_r u hu s
    have heta_def : G.avgReward hG μu = ∑ s : S, G.stationary hG μu s * G.expectedReward μu s := rfl
    rw [hneval, heta_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ by rw [← hstat_eq s]; ring
  have hQ_inf : Set.Infinite {u : ℝ | Q.IsRoot u} := by
    refine (Set.Ioc_infinite hδbar.1).mono fun δ hδ ↦ ?_
    have hδIcc : δ ∈ Set.Icc (0 : ℝ) 1 := ⟨hδ.1.le, hδ.2.trans hδbar.2⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Q, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, heval_eta δ hδIcc, hconst δ hδ hδIcc.1 hδIcc.2, sub_self]
  have hQt := congrArg (Polynomial.eval t) (Polynomial.eq_zero_of_infinite_isRoot Q hQ_inf)
  simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero,
    heval_eta t ⟨ht0, ht1⟩, sub_eq_zero] at hQt
  exact mul_right_cancel₀ (hd_ne t ⟨ht0, ht1⟩) hQt

private noncomputable def zeroFaceProj (β : ℝ) (hG : G.IsErgodic) (μstar : JointPolicy ι S A)
    (hstat : G.IsFirstOrderStationary β hG μstar) (i : ι) (μδi : AgentPolicy S (A i)) :
    AgentPolicy S (A i) where
  toFun s b :=
    let _ := Classical.decEq ℝ
    let eps := ∑ x : A i, if agentAdvWeight G β hG μstar i s x = 0 then 0 else μδi s x
    if agentAdvWeight G β hG μstar i s b = 0 then μδi s b + eps * μstar i s b else 0
  isProbDist s := by
    classical
    let eps : ℝ := ∑ x : A i, if agentAdvWeight G β hG μstar i s x = 0 then 0 else μδi s x
    refine isProbDist_iff.mpr ⟨fun b ↦ ?_, ?_⟩
    · split_ifs
      · exact add_nonneg (μδi.nonneg s b) (mul_nonneg (Finset.sum_nonneg fun x _ ↦ by
          split_ifs
          · exact le_rfl
          · exact μδi.nonneg s x) ((μstar i).nonneg s b))
      · exact le_rfl
    · have hsum_star : (∑ b : A i,
          if agentAdvWeight G β hG μstar i s b = 0 then μstar i s b else 0) = 1 := by
        rw [← (μstar i).sum_eq_one s]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        split_ifs with hb
        · rfl
        · exact (policy_eq_zero_of_agentAdvWeight_ne_zero G β hG hstat hb).symm
      have hsum_split : (∑ b : A i,
          if agentAdvWeight G β hG μstar i s b = 0 then μδi s b else 0) + eps = 1 := by
        rw [← Finset.sum_add_distrib, ← μδi.sum_eq_one s]
        exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
      have hsplit_ite : (∑ b : A i, if agentAdvWeight G β hG μstar i s b = 0 then
          μδi s b + eps * μstar i s b else 0) =
          (∑ b : A i, if agentAdvWeight G β hG μstar i s b = 0 then μδi s b else 0) +
          eps * ∑ b : A i,
            if agentAdvWeight G β hG μstar i s b = 0 then μstar i s b else 0 := by
        simp_rw [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
      rw [hsplit_ite, hsum_star, mul_one, hsum_split]

/-- At a first-order stationary point, local Nash equilibrium holds iff the long-run average
reward is locally constant along every zero-derivative unilateral direction. -/
theorem TeamStochasticGame.isLocalNE_iff_avgReward_const_on_zero_deriv (β : ℝ) (hG : G.IsErgodic)
    (μstar : JointPolicy ι S A) (hβ : 0 ≤ β) (hstat : G.IsFirstOrderStationary β hG μstar) :
    G.IsLocalNE β hG μstar ↔
      ∀ (i : ι) (μi' : AgentPolicy S (A i)),
        derivWithin (G.mvPerfMix β hG μstar (μstar.update i μi')) (Set.Icc (0 : ℝ) 1) 0 = 0 →
        ∃ δbar ∈ Set.Ioc (0 : ℝ) 1, ∀ δ ∈ Set.Ioc (0 : ℝ) δbar,
          ∀ (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1),
            G.avgReward hG (μstar.update i ((μstar i).mix μi' hδ0 hδ1)) = G.avgReward hG μstar := by
  classical
  constructor
  · intro hLNE i μi' hderiv
    obtain ⟨δbar, hδbar, hle⟩ := hLNE
    refine ⟨δbar, hδbar, fun δ hδ hδ0 hδ1 ↦ ?_⟩
    have hkey := eq_zero_of_isFirstOrderStationary_of_deriv_eq_zero G β hG hstat hderiv
    let μδ := μstar.update i ((μstar i).mix μi' hδ0 hδ1)
    have hdiff := G.mvPerf_difference β hG μstar μδ
    have hadv (s : S) : ∑ a : ∀ j, A j, μδ.jointProb s a * G.mvAdv β hG μstar s a = 0 := by
      simp_rw [μδ, JointPolicy.jointProb_update_mix μstar i μi' hδ0 hδ1,
        JointPolicy.mixJointAction_apply, add_mul, mul_assoc, Finset.sum_add_distrib,
        ← Finset.mul_sum, G.expected_mvAdv_eq_zero, hkey s, mul_zero, add_zero]
    simp_rw [hadv, mul_zero, Finset.sum_const_zero, zero_add] at hdiff
    rcases eq_or_lt_of_le hβ with rfl | hβpos
    · have h0 : G.mvPerf 0 hG μδ - G.mvPerf 0 hG μstar =
          G.avgReward hG μδ - G.avgReward hG μstar := by simp [G.mvPerf_def]
      linarith
    · have hle_perf := hle δ hδ hδ0 hδ1 i μi'
      have hsq : (G.avgReward hG μδ - G.avgReward hG μstar) ^ 2 = 0 := by
        nlinarith [sq_nonneg (G.avgReward hG μδ - G.avgReward hG μstar)]
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hconst
    have hface_perf (i : ι) (νi : AgentPolicy S (A i))
        (hzero : derivWithin (G.mvPerfMix β hG μstar (μstar.update i νi))
          (Set.Icc (0 : ℝ) 1) 0 = 0) :
        G.mvPerf β hG (μstar.update i νi) = G.mvPerf β hG μstar := by
      obtain ⟨δbar, hδbar, havg⟩ := hconst i νi hzero
      have havg1 := avgReward_update_mix_eq_of_eqOn_Ioc G hG μstar i νi hδbar havg
        zero_le_one le_rfl
      have hmix1 : (μstar i).mix νi zero_le_one le_rfl = νi := by
        ext s a; change (1 - 1 : ℝ) * (μstar i) s a + 1 * νi s a = νi s a; ring
      rw [hmix1] at havg1
      have hkey := eq_zero_of_isFirstOrderStationary_of_deriv_eq_zero G β hG hstat hzero
      have hdiff := G.mvPerf_difference β hG μstar (μstar.update i νi)
      simp_rw [hkey, mul_zero, Finset.sum_const_zero, zero_add, havg1, sub_self, sq, mul_zero,
        sub_eq_zero] at hdiff
      exact hdiff
    let P := Σ i : ι, S × A i
    let Sneg : Finset P :=
      Finset.univ.filter fun p ↦ agentAdvWeight G β hG μstar p.1 p.2.1 p.2.2 < 0
    by_cases hSne : Sneg.Nonempty
    · let c₀ : ℝ := Sneg.inf' hSne fun p ↦ -agentAdvWeight G β hG μstar p.1 p.2.1 p.2.2
      have hc₀ : 0 < c₀ := (Finset.lt_inf'_iff hSne).mpr fun p hp ↦
        neg_pos.mpr (Finset.mem_filter.mp hp).2
      have hw_le (i : ι) (s : S) (ai : A i) (hne : agentAdvWeight G β hG μstar i s ai ≠ 0) :
          agentAdvWeight G β hG μstar i s ai ≤ -c₀ := by
        have hlt := lt_of_le_of_ne
          (agentAdvWeight_nonpos_of_isFirstOrderStationary G β hG hstat i s ai) hne
        have hp : (⟨i, s, ai⟩ : P) ∈ Sneg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
        linarith [Finset.inf'_le (fun p : P ↦ -agentAdvWeight G β hG μstar p.1 p.2.1 p.2.2) hp]
      obtain ⟨r, hr_pos, hr_ball⟩ :=
        exists_ball_jointPolicy_agentAdvWeight G β hG μstar (by positivity : 0 < c₀ / 4)
      refine ⟨min 1 (r / 4), ⟨lt_min zero_lt_one (by positivity), min_le_left _ _⟩, ?_⟩
      intro δ hδ hδ0 hδ1 i μi
      let μδi : AgentPolicy S (A i) := (μstar i).mix μi hδ0 hδ1
      let eps (s : S) : ℝ := ∑ b : A i,
        if agentAdvWeight G β hG μstar i s b = 0 then 0 else μδi s b
      let νδi : AgentPolicy S (A i) := zeroFaceProj G β hG μstar hstat i μδi
      have hν_app (s : S) (b : A i) : νδi s b =
          if agentAdvWeight G β hG μstar i s b = 0 then μδi s b + eps s * μstar i s b else 0 := by
        change (if agentAdvWeight G β hG μstar i s b = 0 then μδi s b + _ * μstar i s b else 0) = _
        by_cases hb : agentAdvWeight G β hG μstar i s b = 0
        · simp only [hb, ↓reduceIte]; rfl
        · simp only [hb, ↓reduceIte]
      have hν_deriv : derivWithin (G.mvPerfMix β hG μstar (μstar.update i νδi))
          (Set.Icc (0 : ℝ) 1) 0 = 0 := by
        rw [G.derivWithin_mvPerfMix_zero, ← sum_agentAdvWeight_eq G β hG μstar i νδi]
        refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        rw [hν_app]; split_ifs with hb <;> simp [hb]
      have hJν : G.mvPerf β hG (μstar.update i νδi) = G.mvPerf β hG μstar :=
        hface_perf i νδi hν_deriv
      let α := μstar.update i νδi
      let γ := μstar.update i μδi
      let φ : ℝ → ℝ := fun t ↦
        if h : t ∈ Set.Icc (0 : ℝ) 1 then G.mvPerf β hG (α.prodMix γ h.1 h.2) else 0
      let Dφ : ℝ → ℝ := fun t ↦
        if h : t ∈ Set.Icc (0 : ℝ) 1 then
          ∑ j : ι, ∑ s : S, ∑ b : A j, (γ j s b - α j s b) *
            agentAdvWeight G β hG (α.prodMix γ h.1 h.2) j s b
        else 0
      have hderiv_all : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt φ (Dφ t) (Set.Icc (0 : ℝ) 1) t := fun t ht ↦ by
        have hbase := G.hasDerivWithinAt_mvPerf_prodMix β hG α γ ht
        rw [prodMix_deriv_eq_sum_agentAdvWeight] at hbase
        have hDeq : Dφ t = ∑ j : ι, ∑ s : S, ∑ b : A j, (γ j s b - α j s b) *
            agentAdvWeight G β hG (α.prodMix γ ht.1 ht.2) j s b := by
          simp only [Dφ, ht, ↓reduceDIte]
        rwa [← hDeq] at hbase
      have heps_le (s : S) : eps s ≤ δ := by
        have h1 : eps s = ∑ b : A i,
            if agentAdvWeight G β hG μstar i s b = 0 then 0 else δ * μi s b :=
          Finset.sum_congr rfl fun b _ ↦ by
            split_ifs with hb
            · rfl
            · simp [μδi, AgentPolicy.mix_apply,
                policy_eq_zero_of_agentAdvWeight_ne_zero G β hG hstat hb]
        calc eps s = _ := h1
          _ ≤ ∑ b : A i, δ * μi s b := Finset.sum_le_sum fun b _ ↦ by
            split_ifs
            · exact mul_nonneg hδ0 (μi.nonneg s b)
            · exact le_rfl
          _ = δ := by rw [← Finset.mul_sum, μi.sum_eq_one s, mul_one]
      have hD_nonpos : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1), Dφ t ≤ 0 := fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
        have hclose (j : ι) (s : S) (b : A j) :
            |(α.prodMix γ ht1.1 ht1.2) j s b - μstar j s b| < r := by
          by_cases hji : j = i
          · subst hji
            rw [JointPolicy.prodMix_apply, AgentPolicy.mix_apply]
            simp only [α, γ, JointPolicy.update_apply_same]
            have hμ_close : |μδi s b - μstar j s b| ≤ δ := by
              have h1 : μδi s b - μstar j s b = δ * (μi s b - μstar j s b) := by
                simp [μδi, AgentPolicy.mix_apply]; ring
              rw [h1, abs_mul, abs_of_nonneg hδ0]
              have hle1 : |μi s b - μstar j s b| ≤ 1 := abs_sub_le_iff.mpr
                ⟨by linarith [μi.le_one s b, (μstar j).nonneg s b],
                 by linarith [μi.nonneg s b, (μstar j).le_one s b]⟩
              nlinarith
            have hν_close : |νδi s b - μstar j s b| ≤ 2 * δ := by
              rw [hν_app]; split_ifs with hb
              · have h2 : |eps s * μstar j s b| ≤ δ := by
                  rw [abs_mul, abs_of_nonneg (Finset.sum_nonneg fun x _ ↦ by
                    split_ifs
                    · exact le_rfl
                    · exact μδi.nonneg s x),
                    abs_of_nonneg ((μstar j).nonneg s b)]
                  calc eps s * μstar j s b ≤ δ * 1 :=
                        mul_le_mul (heps_le s) ((μstar j).le_one s b) ((μstar j).nonneg s b) hδ0
                    _ = δ := mul_one δ
                calc |μδi s b + eps s * μstar j s b - μstar j s b|
                    = |(μδi s b - μstar j s b) + eps s * μstar j s b| := by ring_nf
                  _ ≤ |μδi s b - μstar j s b| + |eps s * μstar j s b| := abs_add_le _ _
                  _ ≤ δ + δ := add_le_add hμ_close h2
                  _ = 2 * δ := by ring
              · rw [policy_eq_zero_of_agentAdvWeight_ne_zero G β hG hstat hb, sub_zero, abs_zero]
                nlinarith
            have hconv : (1 - t) * νδi s b + t * μδi s b - μstar j s b =
                (1 - t) * (νδi s b - μstar j s b) + t * (μδi s b - μstar j s b) := by ring
            rw [hconv]
            calc |(1 - t) * (νδi s b - μstar j s b) + t * (μδi s b - μstar j s b)|
                ≤ |(1 - t) * (νδi s b - μstar j s b)| +
                    |t * (μδi s b - μstar j s b)| := abs_add_le _ _
              _ = (1 - t) * |νδi s b - μstar j s b| + t * |μδi s b - μstar j s b| := by
                  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1.2), abs_of_nonneg ht1.1]
              _ ≤ (1 - t) * (2 * δ) + t * (2 * δ) := add_le_add
                  (mul_le_mul_of_nonneg_left hν_close (sub_nonneg.mpr ht1.2))
                  (mul_le_mul_of_nonneg_left (by linarith) ht1.1)
              _ = 2 * δ := by ring
              _ ≤ 2 * (r / 4) := by linarith [hδ.2.trans (min_le_right _ _)]
              _ < r := by linarith
          · rw [JointPolicy.prodMix_apply, AgentPolicy.mix_apply]
            simp only [α, γ, JointPolicy.update_apply_ne _ hji]
            have heq : (1 - t) * μstar j s b + t * μstar j s b - μstar j s b = 0 := by ring
            rwa [heq, abs_zero]
        have hbase_le : (∑ j : ι, ∑ s : S, ∑ b : A j, (γ j s b - α j s b) *
            agentAdvWeight G β hG μstar j s b) ≤ -c₀ * ∑ s : S, eps s := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            Finset.sum_eq_zero (fun j hj ↦ Finset.sum_eq_zero fun s _ ↦
              Finset.sum_eq_zero fun b _ ↦ by
                simp [α, γ, JointPolicy.update_apply_ne _ (Finset.ne_of_mem_erase hj)]),
            add_zero, Finset.mul_sum]
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have hrow_eq : (∑ b : A i, (γ i s b - α i s b) * agentAdvWeight G β hG μstar i s b) =
              ∑ b : A i, if agentAdvWeight G β hG μstar i s b = 0 then 0 else
                μδi s b * agentAdvWeight G β hG μstar i s b := Finset.sum_congr rfl fun b _ ↦ by
            simp only [α, γ, JointPolicy.update_apply_same]; rw [hν_app]
            split_ifs with hb <;> simp [hb]
          rw [hrow_eq]; dsimp only [eps]; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun b _ ↦ ?_
          split_ifs with hb
          · simp
          · rw [mul_comm (-c₀)]; exact mul_le_mul_of_nonneg_left (hw_le i s b hb) (μδi.nonneg s b)
        have hl1_eq : (∑ j : ι, ∑ s : S, ∑ b : A j, |γ j s b - α j s b|) = 2 * ∑ s : S, eps s := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
            Finset.sum_eq_zero (fun j hj ↦ Finset.sum_eq_zero fun s _ ↦
              Finset.sum_eq_zero fun b _ ↦ by
                simp [α, γ, JointPolicy.update_apply_ne _ (Finset.ne_of_mem_erase hj)]),
            add_zero, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          have hsum_star : (∑ b : A i,
              if agentAdvWeight G β hG μstar i s b = 0 then μstar i s b else 0) = 1 := by
            rw [← (μstar i).sum_eq_one s]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            split_ifs with hb
            · rfl
            · exact (policy_eq_zero_of_agentAdvWeight_ne_zero G β hG hstat hb).symm
          have hrow_abs : (∑ b : A i, |γ i s b - α i s b|) =
              (∑ b : A i, if agentAdvWeight G β hG μstar i s b = 0 then
                eps s * μstar i s b else 0) + eps s := by
            dsimp only [eps]; rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp only [α, γ, JointPolicy.update_apply_same]; rw [hν_app]
            split_ifs with hb
            · have heps_nn : 0 ≤ eps s := Finset.sum_nonneg fun x _ ↦ by
                split_ifs
                · exact le_rfl
                · exact μδi.nonneg s x
              have heq : μδi s b - (μδi s b + eps s * μstar i s b) =
                  -(eps s * μstar i s b) := by ring
              rw [heq, abs_neg, abs_of_nonneg (mul_nonneg heps_nn ((μstar i).nonneg s b)), add_zero]
            · rw [sub_zero, abs_of_nonneg (μδi.nonneg s b), zero_add]
          have hfact : (∑ b : A i,
              if agentAdvWeight G β hG μstar i s b = 0 then eps s * μstar i s b else 0) =
              eps s * ∑ b : A i,
                if agentAdvWeight G β hG μstar i s b = 0 then μstar i s b else 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
          rw [hrow_abs, hfact, hsum_star, mul_one]; ring
        have hbound := prodMix_deriv_pert_le G β hG μstar α γ (α.prodMix γ ht1.1 ht1.2)
          (hr_ball (α.prodMix γ ht1.1 ht1.2) hclose) (by rw [hl1_eq]; linarith)
        have hl1_nn : 0 ≤ ∑ j : ι, ∑ s : S, ∑ b : A j, |γ j s b - α j s b| :=
          Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun s _ ↦
            Finset.sum_nonneg fun b _ ↦ abs_nonneg _
        simp only [Dφ, ht1, ↓reduceDIte]; nlinarith
      have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (0 : ℝ) 1)
        (fun t ht ↦ (hderiv_all t ht).continuousWithinAt)
        (fun t ht ↦ (hderiv_all t (interior_subset ht)).mono interior_subset) hD_nonpos
      have hle1 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
      have h0 : φ 0 = G.mvPerf β hG α := by
        have h0Icc : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
        simp only [φ, h0Icc, ↓reduceDIte]; congr 1; ext j s a
        change (α.prodMix γ h0Icc.1 h0Icc.2 j) s a = (α j) s a; simp [JointPolicy.prodMix_apply]
      have h1 : φ 1 = G.mvPerf β hG γ := by
        have h1Icc : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
        simp only [φ, h1Icc, ↓reduceDIte]; congr 1; ext j s a
        change (α.prodMix γ h1Icc.1 h1Icc.2 j) s a = (γ j) s a; simp [JointPolicy.prodMix_apply]
      rw [h0, h1, hJν] at hle1; exact hle1
    · refine ⟨1, ⟨zero_lt_one, le_rfl⟩, fun δ _ hδ0 hδ1 i μi ↦ ?_⟩
      have hderiv0 :
          derivWithin (G.mvPerfMix β hG μstar (μstar.update i ((μstar i).mix μi hδ0 hδ1)))
            (Set.Icc (0 : ℝ) 1) 0 = 0 := by
        rw [G.derivWithin_mvPerfMix_zero, ← sum_agentAdvWeight_eq G β hG μstar i]
        refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
        have hnot : (⟨i, s, b⟩ : P) ∉ Sneg := fun hmem ↦ hSne ⟨_, hmem⟩
        simp only [Sneg, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        rw [le_antisymm (agentAdvWeight_nonpos_of_isFirstOrderStationary G β hG hstat i s b) hnot,
          mul_zero]
      exact (hface_perf i ((μstar i).mix μi hδ0 hδ1) hderiv0).le

/-- At a first-order stationary point `μ*`, if an agent `i` has a deviation `μi'` with zero
directional derivative and different long-run average reward, then switching agent `i` to `μi'`
strictly improves mean-variance performance. -/
theorem TeamStochasticGame.mvPerf_lt_of_avgReward_ne_of_deriv_eq_zero (β : ℝ) (hG : G.IsErgodic)
    (μstar : JointPolicy ι S A) (hβ : 0 ≤ β)
    (hstat : G.IsFirstOrderStationary β hG μstar) (i : ι) (μi' : AgentPolicy S (A i))
    (hderiv : derivWithin (G.mvPerfMix β hG μstar (μstar.update i μi'))
      (Set.Icc (0 : ℝ) 1) 0 = 0)
    (hne : G.avgReward hG (μstar.update i μi') ≠ G.avgReward hG μstar) :
    G.mvPerf β hG μstar < G.mvPerf β hG (μstar.update i μi') := by
  have hkey := eq_zero_of_isFirstOrderStationary_of_deriv_eq_zero G β hG hstat hderiv
  have hdiff := G.mvPerf_difference β hG μstar (μstar.update i μi')
  simp_rw [hkey, mul_zero, Finset.sum_const_zero, zero_add] at hdiff
  rcases eq_or_lt_of_le hβ with rfl | hβpos
  · exfalso
    have h0 : G.mvPerf 0 hG (μstar.update i μi') - G.mvPerf 0 hG μstar =
        G.avgReward hG (μstar.update i μi') - G.avgReward hG μstar := by simp [G.mvPerf_def]
    apply hne; linarith
  · have hpos : 0 < β * (G.avgReward hG (μstar.update i μi') - G.avgReward hG μstar) ^ 2 :=
      mul_pos hβpos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    linarith

/-- When `β ≥ 0`, a joint policy `μ*` is a strict local Nash equilibrium if and only if it is a
strict local maximum of `J`. -/
theorem TeamStochasticGame.isStrictLocalNE_iff_isStrictLocalMax (β : ℝ) (hG : G.IsErgodic)
    (μstar : JointPolicy ι S A) (hβ : 0 ≤ β) :
    G.IsStrictLocalNE β hG μstar ↔ G.IsStrictLocalMax β hG μstar := by
  constructor
  · intro hSNE
    have hstat := hSNE.isLocalNE.isFirstOrderStationary
    have hstrict : ∀ (i : ι) (μi : AgentPolicy S (A i)), μi ≠ μstar i →
        derivWithin (G.mvPerfMix β hG μstar (μstar.update i μi)) (Set.Icc (0 : ℝ) 1) 0 < 0 := by
      intro i μi hne
      have hle := (G.isFirstOrderStationary_iff_derivWithin_nonpos β hG μstar).mp hstat i μi
      refine lt_of_le_of_ne hle fun hzero ↦ ?_
      obtain ⟨δbar, hδbar, hlt⟩ := hSNE
      have hδ0 : 0 ≤ δbar := hδbar.1.le
      have hδ1 : δbar ≤ 1 := hδbar.2
      have hkey := eq_zero_of_isFirstOrderStationary_of_deriv_eq_zero G β hG hstat hzero
      let μδ := μstar.update i ((μstar i).mix μi hδ0 hδ1)
      have hdiff := G.mvPerf_difference β hG μstar μδ
      have hadv (s : S) : ∑ a : ∀ j, A j, μδ.jointProb s a * G.mvAdv β hG μstar s a = 0 := by
        simp_rw [μδ, JointPolicy.jointProb_update_mix μstar i μi hδ0 hδ1,
          JointPolicy.mixJointAction_apply, add_mul, mul_assoc, Finset.sum_add_distrib,
          ← Finset.mul_sum, G.expected_mvAdv_eq_zero, hkey s, mul_zero, add_zero]
      simp_rw [hadv, mul_zero, Finset.sum_const_zero, zero_add] at hdiff
      have hnonneg : 0 ≤ G.mvPerf β hG μδ - G.mvPerf β hG μstar := by
        rw [hdiff]; exact mul_nonneg hβ (sq_nonneg _)
      have hstrict_lt := hlt δbar ⟨hδbar.1, le_rfl⟩ hδ0 hδ1 i μi hne
      linarith
    exact isStrictLocalMax_of_strict_firstOrder G β hG μstar hstrict
  · intro hMax
    obtain ⟨δbar, hδbar, hlt⟩ := hMax
    refine ⟨δbar, hδbar, fun δ hδ hδ0 hδ1 i μi hne ↦ ?_⟩
    have hupdate_ne : μstar.update i μi ≠ μstar := fun hEq ↦
      hne (by simpa [JointPolicy.update_apply_same] using congrFun hEq i)
    rw [← JointPolicy.prodMix_update_eq μstar i μi hδ0 hδ1]
    exact hlt δ hδ hδ0 hδ1 (μstar.update i μi) hupdate_ne

end EquilibriaAndStationaryPoints

end Papers.arxiv_2503_22779

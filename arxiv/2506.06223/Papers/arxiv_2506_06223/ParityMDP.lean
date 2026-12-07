module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthon, Joost-Pieter Katoen, Zihan
   Zhou, "A Direct Reduction from Stochastic Parity Games to Simple Stochastic Games",
   arXiv:2506.06223, https://arxiv.org/abs/2506.06223. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_06223.StochasticGame

import CslibFrontier.Probability.PMF
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Papers.arxiv_2506_06223.ReachabilityDeterminacy
import TauCeti.Probability.Kernel.PMF
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.MarkovChain

/-!
# Pure Memoryless Optimality for 1-Player Parity MDPs

This module proves pure memoryless best-response optimality for finite-state 1-player parity
Markov Decision Processes (MDPs) via end components:

1. Under any general history-dependent randomized strategy in a finite-state MDP, the set
   `inf(π)` of infinitely often visited vertices is almost surely an end component.
2. Overlapping even end components merge into larger even end components, partitioning the
   maximal even end components `W_even`.
3. Inside each maximal even end component, shortest-path routing to a minimum-priority vertex
   guarantees winning the parity objective with probability `1`; outside `W_even`, an optimal
   pure memoryless reachability strategy to `W_even` (from `srg_pure_memoryless_determinacy`)
   attains the global supremum over all history-dependent randomized strategies.

Together with the gadget reduction (`Gadget.lean`), this yields a self-contained, zero-circularity
proof of pure memoryless determinacy for finite-state stochastic parity games (Theorem 4 and
Corollary 5) under standard Lean axioms.

## Main definitions

* `IsEndComponent`, `IsEvenEndComponent`: end components and even end components of an MDP.
* `fixAdamArena`, `swapArena`: fixing Adam's pure memoryless strategy to obtain an MDP, and
  swapping Eve/Adam roles.

## Main results

* `parity_mdp_pure_memoryless_optimal`: pure memoryless optimality for 1-player Eve Parity MDPs.
* `parity_best_response_eve`: pure memoryless best response for Eve against any pure memoryless
  Adam strategy in a finite-state SPG.
* `parity_best_response_adam`: pure memoryless best response for Adam against any pure memoryless
  Eve strategy in a finite-state SPG.
-/

namespace Papers.arxiv_2506_06223

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

public section

/-- An end component `C ⊆ V` of a stochastic arena `G`: nonempty, non-blocking within `C`,
strongly connected in the induced subgraph on `C`, and closed under all random outgoing edges. -/
def IsEndComponent {V : Type*} (G : StochasticArena V) (C : Set V) : Prop :=
  C.Nonempty ∧
  (∀ u ∈ C, ∃ w ∈ C, G.edge u w) ∧
  (∀ u ∈ C, ∀ w ∈ C, Relation.ReflTransGen (fun x y => x ∈ C ∧ y ∈ C ∧ G.edge x y) u w) ∧
  (∀ u ∈ C, G.owner u = Owner.rand → ∀ w : V, G.edge u w → w ∈ C)

/-- An even end component for priority function `p`: an end component whose minimum priority is
even. -/
def IsEvenEndComponent {V : Type*} (G : StochasticArena V) (p : V → ℕ) (C : Set V) : Prop :=
  IsEndComponent G C ∧
    ∃ k : ℕ, Even k ∧ (∃ u ∈ C, p u = k) ∧ ∀ u ∈ C, k ≤ p u

private theorem historyMC_shift_measure {V : Type*} [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (σ : EveStrategy G) (γ : AdamStrategy G)
    (h : PlayHistory V) {E : Set (ℕ → PlayHistory V)} (hE : MeasurableSet E) :
    pathMeasure (historyMC G σ γ) h (TauCeti.Probability.shift (PlayHistory V) ⁻¹' E) =
      ∑ u : V, stepDist G σ γ h.past h.current u *
        pathMeasure (historyMC G σ γ) ⟨h.past ++ [h.current], u⟩ E := by
  let Q := historyMC G σ γ
  have hshift_meas : Measurable (TauCeti.Probability.shift (PlayHistory V)) :=
    measurable_pi_iff.mpr fun n => measurable_pi_apply (n + 1)
  rw [← Measure.map_apply hshift_meas hE]
  have hmap := Measure.markovChainLaw_map_shift_iterate
    (ν := Measure.dirac h) (κ := mcKernel Q) 1
  simp only [Function.iterate_one, pow_one] at hmap
  rw [pathMeasure_eq, hmap, Measure.dirac_bind (Kernel.measurable _),
    Measure.markovChainLaw_eq_comp, Measure.bind_apply hE (Kernel.measurable _).aemeasurable]
  have hker : (mcKernel Q) h =
      ((stepDist G σ γ h.past h.current).toMeasure).map
        (fun u => PlayHistory.mk (h.past ++ [h.current]) u) := by
    rw [mcKernel_apply, historyMC_step]
    exact (PMF.toMeasure_map _ _ Measurable.of_discrete).symm
  rw [hker, lintegral_map (Kernel.measurable_coe _ hE) Measurable.of_discrete,
    lintegral_countable', tsum_fintype]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete, mul_comm]
  congr 1
  rw [pathMeasure_eq, Measure.markovChainLaw_eq_comp, Measure.dirac_bind (Kernel.measurable _)]

/-- Recursive event on `ℕ → PlayHistory V`: within `k` steps, vertex `u` is visited at least `m`
times without taking the transition `u → w` immediately after any of those visits. -/
private def hasAvoidVisits {V : Type*} (u w : V) : ℕ → ℕ → (ℕ → PlayHistory V) → Prop
  | 0, _, _ => True
  | _ + 1, 0, _ => False
  | m + 1, k + 1, H =>
    ((H 0).current = u ∧ (H 1).current ≠ w ∧
      hasAvoidVisits u w m k (TauCeti.Probability.shift (PlayHistory V) H)) ∨
    ((H 0).current ≠ u ∧
      hasAvoidVisits u w (m + 1) k (TauCeti.Probability.shift (PlayHistory V) H))

private theorem measurableSet_hasAvoidVisits {V : Type*} [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (u w : V) :
    ∀ (k m : ℕ), MeasurableSet {H : ℕ → PlayHistory V | hasAvoidVisits u w m k H} := by
  have hshift_meas : Measurable (TauCeti.Probability.shift (PlayHistory V)) :=
    measurable_pi_iff.mpr fun n => measurable_pi_apply (n + 1)
  intro k
  induction k with
  | zero =>
    intro m
    cases m with
    | zero => exact MeasurableSet.univ
    | succ m => exact MeasurableSet.empty
  | succ k ih =>
    intro m
    cases m with
    | zero => exact MeasurableSet.univ
    | succ m =>
      have h0 : MeasurableSet {H : ℕ → PlayHistory V | (H 0).current = u} :=
        (Measurable.of_discrete.comp (measurable_pi_apply 0)) (MeasurableSet.singleton u)
      have h1 : MeasurableSet {H : ℕ → PlayHistory V | (H 1).current ≠ w} :=
        ((Measurable.of_discrete.comp (measurable_pi_apply 1)) (MeasurableSet.singleton w)).compl
      have heq : {H : ℕ → PlayHistory V | hasAvoidVisits u w (m + 1) (k + 1) H} =
          ({H | (H 0).current = u} ∩ {H | (H 1).current ≠ w} ∩
            TauCeti.Probability.shift (PlayHistory V) ⁻¹' {H | hasAvoidVisits u w m k H}) ∪
          ({H | (H 0).current = u}ᶜ ∩
            TauCeti.Probability.shift (PlayHistory V) ⁻¹' {H | hasAvoidVisits u w (m +
              1) k H}) := by
        ext H
        simp [hasAvoidVisits, and_assoc]
      rw [heq]
      exact ((h0.inter h1).inter (hshift_meas (ih m))).union (h0.compl.inter (hshift_meas (ih (m +
        1))))

private theorem hasAvoidVisits_mono {V : Type*} (u w : V) :
    ∀ (k m : ℕ) (H : ℕ → PlayHistory V),
      hasAvoidVisits u w m k H → hasAvoidVisits u w m (k + 1) H := by
  intro k
  induction k with
  | zero =>
    intro m H hm
    cases m with
    | zero => trivial
    | succ m => exact hm.elim
  | succ k ih =>
    intro m H hm
    cases m with
    | zero => trivial
    | succ m =>
      unfold hasAvoidVisits at hm ⊢
      rcases hm with ⟨h0, h1, h2⟩ | ⟨h0, h1⟩
      · exact Or.inl ⟨h0, h1, ih m _ h2⟩
      · exact Or.inr ⟨h0, ih (m + 1) _ h1⟩

private theorem hasAvoidVisits_le_pow {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (σ : EveStrategy G) (γ : AdamStrategy G)
    {u w : V} (hu : G.owner u = Owner.rand) :
    ∀ (k m : ℕ) (h : PlayHistory V),
      (pathMeasure (historyMC G σ γ) h).real {H | hasAvoidVisits u w m k H} ≤
        (1 - randProb G u w) ^ m := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let Q := historyMC G σ γ
  let q : ℝ := 1 - randProb G u w
  have hq0 : 0 ≤ q := sub_nonneg.mpr (randProb_le_one G u w)
  intro k
  induction k with
  | zero =>
    intro m h
    cases m with
    | zero =>
      have _ : IsProbabilityMeasure (pathMeasure Q h) := pathMeasure_isProbabilityMeasure Q h
      rw [pow_zero, Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    | succ m =>
      have h0 : {H : ℕ → PlayHistory V | hasAvoidVisits u w (m + 1) 0 H} = ∅ := rfl
      rw [h0, measureReal_empty]
      exact pow_nonneg hq0 (m + 1)
  | succ k ih =>
    intro m h
    cases m with
    | zero =>
      have _ : IsProbabilityMeasure (pathMeasure Q h) := pathMeasure_isProbabilityMeasure Q h
      rw [pow_zero, Measure.real]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    | succ m =>
      have h0ae : ∀ᵐ H ∂pathMeasure Q h, H 0 = h := by
        rw [pathMeasure_eq]
        exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (mcKernel Q) h
      by_cases hcu : h.current = u
      · let E' : Set (ℕ → PlayHistory V) :=
          {H | (H 0).current ≠ w} ∩ {H | hasAvoidVisits u w m k H}
        have hE'm : MeasurableSet E' :=
          (((Measurable.of_discrete.comp (measurable_pi_apply 0))
            (MeasurableSet.singleton w)).compl).inter (measurableSet_hasAvoidVisits u w k m)
        have hcongr : pathMeasure Q h {H | hasAvoidVisits u w (m + 1) (k + 1) H} =
            pathMeasure Q h (TauCeti.Probability.shift (PlayHistory V) ⁻¹' E') := by
          refine measure_congr ?_
          filter_upwards [h0ae] with H hH
          simp only [Set.mem_preimage]
          unfold hasAvoidVisits
          simp [hH, hcu, E', TauCeti.Probability.shift]
        rw [Measure.real, hcongr, historyMC_shift_measure G σ γ h hE'm,
          ENNReal.toReal_sum (fun z _ =>
            ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (measure_ne_top _ _))]
        have hstep_rand : ∀ z : V, (stepDist G σ γ h.past h.current z).toReal = randProb G u z := by
          intro z
          rw [hcu, stepDist_rand G σ γ h.past hu, randProb_eq]
        have hterm : ∀ z : V,
            (stepDist G σ γ h.past h.current z *
              pathMeasure Q ⟨h.past ++ [h.current], z⟩ E').toReal ≤
              (if z = w then 0 else randProb G u z * q ^ m) := by
          intro z
          rw [ENNReal.toReal_mul, hstep_rand z]
          by_cases hzw : z = w
          · subst hzw
            have hzero : pathMeasure Q ⟨h.past ++ [h.current], z⟩ E' = 0 := by
              have h0z : ∀ᵐ H ∂pathMeasure Q ⟨h.past ++ [h.current], z⟩,
                  H 0 = ⟨h.past ++ [h.current], z⟩ := by
                rw [pathMeasure_eq]
                exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (mcKernel Q) _
              have hne : ∀ᵐ H ∂pathMeasure Q ⟨h.past ++ [h.current], z⟩, H ∉ E' := by
                filter_upwards [h0z] with H hHz hmem
                exact hmem.1 (by simp [hHz])
              have h0 := ae_iff.mp hne
              simpa using h0
            simp [hzero]
          · simp only [hzw, ↓reduceIte]
            have hmono : (pathMeasure Q ⟨h.past ++ [h.current], z⟩).real E' ≤
                (pathMeasure Q ⟨h.past ++ [h.current], z⟩).real {H | hasAvoidVisits u w m k H} :=
              measureReal_mono Set.inter_subset_right
            exact mul_le_mul_of_nonneg_left (hmono.trans (ih m _)) (randProb_nonneg G u z)
        calc ∑ z : V, (stepDist G σ γ h.past h.current z *
                pathMeasure Q ⟨h.past ++ [h.current], z⟩ E').toReal
            ≤ ∑ z : V, (if z = w then 0 else randProb G u z * q ^ m) :=
              Finset.sum_le_sum fun z _ => hterm z
          _ = (∑ z : V, if z = w then 0 else randProb G u z) * q ^ m := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
          _ = q * q ^ m := by
              have hsum : (∑ z : V, if z = w then 0 else randProb G u z) + randProb G u w =
                  ∑ z : V, randProb G u z := by
                have hpt : randProb G u w = ∑ z : V, if z = w then randProb G u z else 0 := by simp
                rw [hpt, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun z _ => by split_ifs <;> ring
              rw [sum_randProb_eq_one] at hsum
              have hqeq : ∑ z : V, (if z = w then 0 else randProb G u z) = q := by linarith
              rw [hqeq]
          _ = q ^ (m + 1) := by rw [pow_succ']
      · let E' : Set (ℕ → PlayHistory V) := {H | hasAvoidVisits u w (m + 1) k H}
        have hE'm : MeasurableSet E' := measurableSet_hasAvoidVisits u w k (m + 1)
        have hcongr : pathMeasure Q h {H | hasAvoidVisits u w (m + 1) (k + 1) H} =
            pathMeasure Q h (TauCeti.Probability.shift (PlayHistory V) ⁻¹' E') := by
          refine measure_congr ?_
          filter_upwards [h0ae] with H hH
          simp only [Set.mem_preimage]
          unfold hasAvoidVisits
          simp [hH, hcu, E']
        rw [Measure.real, hcongr, historyMC_shift_measure G σ γ h hE'm,
          ENNReal.toReal_sum (fun z _ =>
            ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (measure_ne_top _ _))]
        have hsum1 : ∑ z : V, (stepDist G σ γ h.past h.current z).toReal = 1 :=
          Cslib.Probability.PMF.sum_toReal (stepDist G σ γ h.past h.current)
        calc ∑ z : V, (stepDist G σ γ h.past h.current z *
                pathMeasure Q ⟨h.past ++ [h.current], z⟩ E').toReal
            = ∑ z : V, (stepDist G σ γ h.past h.current z).toReal *
                (pathMeasure Q ⟨h.past ++ [h.current], z⟩).real E' := by
              refine Finset.sum_congr rfl fun z _ => by rw [ENNReal.toReal_mul, Measure.real]
          _ ≤ ∑ z : V, (stepDist G σ γ h.past h.current z).toReal * q ^ (m + 1) :=
              Finset.sum_le_sum fun z _ =>
                mul_le_mul_of_nonneg_left (ih (m + 1) _) ENNReal.toReal_nonneg
          _ = q ^ (m + 1) := by rw [← Finset.sum_mul, hsum1, one_mul]

private theorem exists_hasAvoidVisits_of_inf_avoid {V : Type*} (u w : V) :
    ∀ (m : ℕ) (H : ℕ → PlayHistory V),
      u ∈ infVisited (fun n => (H n).current) →
      (∀ n : ℕ, 1 ≤ n → (H n).current ≠ w) →
      ∃ k : ℕ, hasAvoidVisits u w m k H := by
  classical
  intro m
  induction m with
  | zero => intro _ _ _; exact ⟨0, trivial⟩
  | succ m ih =>
    intro H hinf havoid
    have hex : ∃ t : ℕ, (H t).current = u := by
      obtain ⟨t, _, ht⟩ := (mem_infVisited_iff _ u).mp hinf 0
      exact ⟨t, ht⟩
    let t := Nat.find hex
    have ht_eq : (H t).current = u := Nat.find_spec hex
    have ht_min : ∀ j < t, (H j).current ≠ u := fun j hj => Nat.find_min hex hj
    let H' : ℕ → PlayHistory V := (TauCeti.Probability.shift (PlayHistory V))^[t + 1] H
    have hshift_eval : ∀ r n,
        ((TauCeti.Probability.shift (PlayHistory V))^[r] H) n = H (n + r) := by
      intro r
      induction r with
      | zero => intro n; simp
      | succ r ihr =>
        intro n
        rw [Function.iterate_succ_apply', TauCeti.Probability.shift, ihr (n + 1)]
        congr 1; omega
    have hinf' : u ∈ infVisited (fun n => (H' n).current) := by
      rw [mem_infVisited_iff] at hinf ⊢
      intro N
      obtain ⟨n, hn, hnu⟩ := hinf (N + (t + 1))
      refine ⟨n - (t + 1), by omega, ?_⟩
      dsimp only [H']
      rw [hshift_eval]
      have heq : n - (t + 1) + (t + 1) = n := by omega
      rw [heq]
      exact hnu
    have havoid' : ∀ n : ℕ, 1 ≤ n → (H' n).current ≠ w := by
      intro n hn
      dsimp only [H']
      rw [hshift_eval]
      exact havoid (n + (t + 1)) (by omega)
    obtain ⟨k, hk⟩ := ih H' hinf' havoid'
    have hwalk : ∀ (r : ℕ) (K : ℕ → PlayHistory V),
        (∀ j < r, (K j).current ≠ u) →
        (K r).current = u →
        (K (r + 1)).current ≠ w →
        hasAvoidVisits u w m k ((TauCeti.Probability.shift (PlayHistory V))^[r + 1] K) →
        hasAvoidVisits u w (m + 1) (r + k + 1) K := by
      intro r
      induction r with
      | zero =>
        intro K _ h0 h1 hrest
        unfold hasAvoidVisits
        exact Or.inl ⟨h0, h1, by simpa using hrest⟩
      | succ r ihr =>
        intro K hmin hr hr1 hrest
        have h0ne : (K 0).current ≠ u := hmin 0 (Nat.succ_pos r)
        have heq_idx : r + 1 + k + 1 = (r + k + 1) + 1 := by omega
        rw [heq_idx]
        unfold hasAvoidVisits
        refine Or.inr ⟨h0ne, ihr (TauCeti.Probability.shift (PlayHistory V) K)
          (fun j hj => hmin (j + 1) (Nat.succ_lt_succ hj)) hr hr1 ?_⟩
        simpa [Function.iterate_succ_apply] using hrest
    exact ⟨t + k + 1, hwalk t H ht_min ht_eq (havoid (t + 1) (by omega)) hk⟩

/-- Under any general strategies `(σ, γ)` on a finite-state stochastic arena, if `u ∈ V_R` and
`G.edge u w`, then almost surely visiting `u` infinitely often forces visiting `w` infinitely
often. -/
private theorem playMeasure_rand_closed_ae {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (σ : EveStrategy G) (γ : AdamStrategy G)
    (v : V) {u w : V} (hu : G.owner u = Owner.rand) (huw : G.edge u w) :
    playMeasure G σ γ v {π | u ∈ infVisited π ∧ w ∉ infVisited π} = 0 := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let Q := historyMC G σ γ
  let badBase : Set (ℕ → PlayHistory V) :=
    {H | u ∈ infVisited (fun n => (H n).current) ∧ ∀ n : ℕ, 1 ≤ n → (H n).current ≠ w}
  have hbadBase_zero : ∀ h : PlayHistory V, pathMeasure Q h badBase = 0 := by
    intro h
    let q : ℝ := 1 - randProb G u w
    have hq0 : 0 ≤ q := sub_nonneg.mpr (randProb_le_one G u w)
    have hq1 : q < 1 := by
      have hp : 0 < randProb G u w := (randProb_pos_iff_edge G hu w).mpr huw
      linarith
    have hle_m : ∀ m : ℕ, (pathMeasure Q h).real badBase ≤ q ^ m := by
      intro m
      have hsub : badBase ⊆ ⋃ k : ℕ, {H | hasAvoidVisits u w m k H} := by
        intro H ⟨hinf, hav⟩
        obtain ⟨k, hk⟩ := exists_hasAvoidVisits_of_inf_avoid u w m H hinf hav
        exact Set.mem_iUnion.mpr ⟨k, hk⟩
      have hmono : Monotone fun k : ℕ => {H : ℕ → PlayHistory V | hasAvoidVisits u w m k H} :=
        monotone_nat_of_le_succ fun k H hH => hasAvoidVisits_mono u w k m H hH
      have ht := tendsto_measure_iUnion_atTop hmono (μ := pathMeasure Q h)
      have _ : IsProbabilityMeasure (pathMeasure Q h) := pathMeasure_isProbabilityMeasure Q h
      have htr : Tendsto (fun k => (pathMeasure Q h).real {H | hasAvoidVisits u w m k H}) atTop
          (𝓝 ((pathMeasure Q h).real (⋃ k : ℕ, {H | hasAvoidVisits u w m k H}))) :=
        (ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp ht
      have hlim : (pathMeasure Q h).real (⋃ k : ℕ, {H | hasAvoidVisits u w m k H}) ≤ q ^ m :=
        le_of_tendsto htr
          (Filter.Eventually.of_forall fun k => hasAvoidVisits_le_pow G σ γ hu k m h)
      exact (measureReal_mono hsub).trans hlim
    have hreal0 : (pathMeasure Q h).real badBase = 0 := by
      have hle0 : (pathMeasure Q h).real badBase ≤ 0 :=
        le_of_tendsto_of_tendsto tendsto_const_nhds
          (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
          (Filter.Eventually.of_forall hle_m)
      exact le_antisymm hle0 measureReal_nonneg
    have _ : IsProbabilityMeasure (pathMeasure Q h) := pathMeasure_isProbabilityMeasure Q h
    exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top _ _)
  have hbadBase_meas : MeasurableSet badBase := by
    have h1 : MeasurableSet {H : ℕ → PlayHistory V | u ∈ infVisited (fun n => (H n).current)} :=
      measurable_projPlay (measurableSet_infVisited_mem u)
    have h2 : MeasurableSet {H : ℕ → PlayHistory V | ∀ n : ℕ, 1 ≤ n → (H n).current ≠ w} := by
      have heq : {H : ℕ → PlayHistory V | ∀ n : ℕ, 1 ≤ n → (H n).current ≠ w} =
          ⋂ n : ℕ, (fun H : ℕ → PlayHistory V => (H (n + 1)).current) ⁻¹' {w}ᶜ := by
        ext H
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff,
          Set.mem_singleton_iff]
        exact ⟨fun h n => h (n + 1) (Nat.succ_pos n), fun h n hn => by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
          exact h k⟩
      rw [heq]
      exact MeasurableSet.iInter fun n =>
        (Measurable.of_discrete.comp (measurable_pi_apply (n +
          1))) (MeasurableSet.singleton w).compl
    exact h1.inter h2
  have hmeas_uw : MeasurableSet {π : ℕ → V | u ∈ infVisited π ∧ w ∉ infVisited π} :=
    (measurableSet_infVisited_mem u).inter (measurableSet_infVisited_mem w).compl
  rw [playMeasure_eq, Measure.map_apply measurable_projPlay hmeas_uw]
  have hsub : (fun (H : ℕ → PlayHistory V) (n : ℕ) => (H n).current) ⁻¹'
      {π | u ∈ infVisited π ∧ w ∉ infVisited π} ⊆
      ⋃ N : ℕ, ((TauCeti.Probability.shift (PlayHistory V))^[N]) ⁻¹' badBase := by
    intro H ⟨hinf, hnotw⟩
    rw [mem_infVisited_iff] at hnotw
    push Not at hnotw
    obtain ⟨N, hN⟩ := hnotw
    refine Set.mem_iUnion.mpr ⟨N, ?_⟩
    have hshift_eval : ∀ r n,
        ((TauCeti.Probability.shift (PlayHistory V))^[r] H) n = H (n + r) := by
      intro r
      induction r with
      | zero => intro n; simp
      | succ r ihr =>
        intro n
        rw [Function.iterate_succ_apply', TauCeti.Probability.shift, ihr (n + 1)]
        congr 1; omega
    refine ⟨?_, ?_⟩
    · rw [mem_infVisited_iff] at hinf ⊢
      intro M
      obtain ⟨n, hn, hnu⟩ := hinf (M + N)
      refine ⟨n - N, by omega, ?_⟩
      rw [hshift_eval]
      have heq : n - N + N = n := by omega
      rw [heq]
      exact hnu
    · intro n hn
      rw [hshift_eval]
      exact hN (n + N) (by omega)
  refine measure_mono_null hsub (measure_iUnion_null fun N => ?_)
  have hshiftN_meas : Measurable ((TauCeti.Probability.shift (PlayHistory V))^[N]) := by
    have h1 : Measurable (TauCeti.Probability.shift (PlayHistory V)) :=
      measurable_pi_iff.mpr fun n => measurable_pi_apply (n + 1)
    exact h1.iterate N
  rw [← Measure.map_apply hshiftN_meas hbadBase_meas, pathMeasure_eq,
    Measure.markovChainLaw_map_shift_iterate, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hbadBase_meas (Kernel.measurable _).aemeasurable]
  refine (lintegral_eq_zero_iff (Kernel.measurable_coe _ hbadBase_meas)).mpr ?_
  refine Filter.Eventually.of_forall fun h => ?_
  dsimp only [Pi.zero_apply]
  have hEq : (mcKernel Q).markovChainKernel h badBase = pathMeasure Q h badBase := by
    rw [pathMeasure_eq, Measure.markovChainLaw_eq_comp, Measure.dirac_bind (Kernel.measurable _)]
  rw [hEq, hbadBase_zero h]

/-- Almost surely under any general strategies `(σ, γ)` on a finite-state arena `G`, the set
`inf(π)` of infinitely often visited vertices is an end component of `G`. -/
theorem playMeasure_infVisited_isEndComponent_ae {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (σ : EveStrategy G) (γ : AdamStrategy G)
    (v : V) :
    ∀ᵐ π ∂playMeasure G σ γ v, IsEndComponent G (infVisited π) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have _ : IsProbabilityMeasure (playMeasure G σ γ v) :=
    playMeasure_isProbabilityMeasure G σ γ v
  have hplay : ∀ᵐ π ∂playMeasure G σ γ v, π ∈ playSet G := by
    rw [ae_iff]
    change playMeasure G σ γ v (playSet G)ᶜ = 0
    rw [prob_compl_eq_zero_iff (measurableSet_playSet G)]
    exact playMeasure_playSet_eq_one G σ γ v
  have hrand : ∀ᵐ π ∂playMeasure G σ γ v,
      ∀ u : V, G.owner u = Owner.rand → ∀ w : V, G.edge u w →
        u ∈ infVisited π → w ∈ infVisited π := by
    rw [ae_all_iff]
    intro u
    by_cases hu : G.owner u = Owner.rand
    · rw [ae_all_iff]
      intro _
      rw [ae_all_iff]
      intro w
      by_cases huw : G.edge u w
      · rw [ae_all_iff]
        intro _
        rw [ae_iff]
        have hsub : {π : ℕ → V | ¬ (u ∈ infVisited π → w ∈ infVisited π)} =
            {π | u ∈ infVisited π ∧ w ∉ infVisited π} := by
          ext π; simp
        rw [hsub]
        exact playMeasure_rand_closed_ae G σ γ v hu huw
      · exact Filter.Eventually.of_forall fun _ h => (huw h).elim
    · exact Filter.Eventually.of_forall fun _ h => (hu h).elim
  filter_upwards [hplay, hrand] with π hπ hrc
  -- Every infinite sequence in a finite type has nonempty `infVisited π` and stabilizes into it.
  have hne : (infVisited π).Nonempty := by
    obtain ⟨x, hx⟩ := Finite.exists_infinite_fiber π
    exact ⟨x, (mem_infVisited_iff π x).mpr fun N => by
      by_contra hall
      push Not at hall
      have hsub : π ⁻¹' {x} ⊆ Set.Iio N := fun n hn => by
        by_contra hge
        exact hall n (not_lt.mp hge) (Set.mem_singleton_iff.mp hn)
      exact (Set.infinite_coe_iff.mp hx) ((Set.finite_Iio N).subset hsub)⟩
  have hstab : ∃ N : ℕ, ∀ n ≥ N, π n ∈ infVisited π := by
    let notInf : Finset V := Finset.univ.filter fun u => u ∉ infVisited π
    have hbound : ∀ u ∈ notInf, ∃ N : ℕ, ∀ n ≥ N, π n ≠ u := by
      intro u hu
      have hnot := (Finset.mem_filter.mp hu).2
      rw [mem_infVisited_iff] at hnot
      push Not at hnot
      exact hnot
    choose f hf using hbound
    refine ⟨notInf.attach.sup (fun u => f u.1 u.2), fun n hn => ?_⟩
    by_contra hnot
    have hmem : π n ∈ notInf := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩
    have hle : f (π n) hmem ≤ notInf.attach.sup (fun u => f u.1 u.2) :=
      Finset.le_sup (f := fun u : {x // x ∈ notInf} => f u.1 u.2)
        (Finset.mem_attach notInf ⟨π n, hmem⟩)
    exact hf (π n) hmem n (hle.trans hn) rfl
  obtain ⟨N, hN⟩ := hstab
  have hπe : ∀ n, G.edge (π n) (π (n + 1)) := (mem_playSet_iff G π).mp hπ
  refine ⟨hne, ?_, ?_, fun u hu ho w hw => hrc u ho w hw hu⟩
  · intro u hu
    obtain ⟨n, hn, hnu⟩ := (mem_infVisited_iff π u).mp hu N
    exact ⟨π (n + 1), hN (n + 1) (by omega), hnu ▸ hπe n⟩
  · intro u hu w hw
    obtain ⟨n₁, hn₁, hnu⟩ := (mem_infVisited_iff π u).mp hu N
    obtain ⟨n₂, hn₂, hnw⟩ := (mem_infVisited_iff π w).mp hw n₁
    have hpath : ∀ k : ℕ,
        Relation.ReflTransGen (fun x y => x ∈ infVisited π ∧ y ∈ infVisited π ∧ G.edge x y)
          (π n₁) (π (n₁ + k)) := by
      intro k
      induction k with
      | zero => exact Relation.ReflTransGen.refl
      | succ k ih =>
        refine ih.tail ⟨hN (n₁ + k) (by omega), hN (n₁ + k + 1) (by omega), hπe (n₁ + k)⟩
    have hwalk := hpath (n₂ - n₁)
    rw [Nat.add_sub_of_le hn₂, hnu, hnw] at hwalk
    exact hwalk

private theorem isEvenEndComponent_union {V : Type*} {G : StochasticArena V} {p : V → ℕ}
    {C₁ C₂ : Set V} (h₁ : IsEvenEndComponent G p C₁) (h₂ : IsEvenEndComponent G p C₂)
    (hinter : (C₁ ∩ C₂).Nonempty) :
    IsEvenEndComponent G p (C₁ ∪ C₂) := by
  obtain ⟨z, hz₁, hz₂⟩ := hinter
  have hsub₁ : ∀ u v, Relation.ReflTransGen (fun x y => x ∈ C₁ ∧ y ∈ C₁ ∧ G.edge x y) u v →
      Relation.ReflTransGen (fun x y => x ∈ C₁ ∪ C₂ ∧ y ∈ C₁ ∪ C₂ ∧ G.edge x y) u v := by
    intro u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail ⟨Or.inl hstep.1, Or.inl hstep.2.1, hstep.2.2⟩
  have hsub₂ : ∀ u v, Relation.ReflTransGen (fun x y => x ∈ C₂ ∧ y ∈ C₂ ∧ G.edge x y) u v →
      Relation.ReflTransGen (fun x y => x ∈ C₁ ∪ C₂ ∧ y ∈ C₁ ∪ C₂ ∧ G.edge x y) u v := by
    intro u v h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact ih.tail ⟨Or.inr hstep.1, Or.inr hstep.2.1, hstep.2.2⟩
  refine ⟨⟨⟨z, Or.inl hz₁⟩, ?_, ?_, ?_⟩, ?_⟩
  · intro u hu
    rcases hu with hu₁ | hu₂
    · obtain ⟨w, hw, he⟩ := h₁.1.2.1 u hu₁
      exact ⟨w, Or.inl hw, he⟩
    · obtain ⟨w, hw, he⟩ := h₂.1.2.1 u hu₂
      exact ⟨w, Or.inr hw, he⟩
  · intro u hu w hw
    rcases hu with hu₁ | hu₂ <;> rcases hw with hw₁ | hw₂
    · exact hsub₁ u w (h₁.1.2.2.1 u hu₁ w hw₁)
    · exact (hsub₁ u z (h₁.1.2.2.1 u hu₁ z hz₁)).trans (hsub₂ z w (h₂.1.2.2.1 z hz₂ w hw₂))
    · exact (hsub₂ u z (h₂.1.2.2.1 u hu₂ z hz₂)).trans (hsub₁ z w (h₁.1.2.2.1 z hz₁ w hw₁))
    · exact hsub₂ u w (h₂.1.2.2.1 u hu₂ w hw₂)
  · intro u hu ho w he
    rcases hu with hu₁ | hu₂
    · exact Or.inl (h₁.1.2.2.2 u hu₁ ho w he)
    · exact Or.inr (h₂.1.2.2.2 u hu₂ ho w he)
  · obtain ⟨k₁, hk₁e, ⟨u₁, hu₁, hp₁⟩, hmin₁⟩ := h₁.2
    obtain ⟨k₂, hk₂e, ⟨u₂, hu₂, hp₂⟩, hmin₂⟩ := h₂.2
    by_cases hle : k₁ ≤ k₂
    · refine ⟨k₁, hk₁e, ⟨u₁, Or.inl hu₁, hp₁⟩, fun u hu => ?_⟩
      rcases hu with hu₁' | hu₂'
      · exact hmin₁ u hu₁'
      · exact hle.trans (hmin₂ u hu₂')
    · refine ⟨k₂, hk₂e, ⟨u₂, Or.inr hu₂, hp₂⟩, fun u hu => ?_⟩
      rcases hu with hu₁' | hu₂'
      · exact (le_of_not_ge hle).trans (hmin₁ u hu₁')
      · exact hmin₂ u hu₂'

/-- Reachability within `C` to target `K` in `d` graph steps. -/
private def canReachIn {V : Type*} (G : StochasticArena V) (C K : Set V) : ℕ → V → Prop
  | 0, u => u ∈ C ∧ u ∈ K
  | d + 1, u => u ∈ C ∧ ∃ w ∈ C, G.edge u w ∧ canReachIn G C K d w

private theorem exists_canReachIn_of_rtran {V : Type*} {G : StochasticArena V} {C K : Set V}
    {u w : V} (hu : u ∈ C) (hwK : w ∈ K)
    (h : Relation.ReflTransGen (fun x y => x ∈ C ∧ y ∈ C ∧ G.edge x y) u w) :
    ∃ d : ℕ, canReachIn G C K d u := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0, hu, hwK⟩
  | @head a b hab _ ih =>
    obtain ⟨d, hd⟩ := ih hab.2.1
    exact ⟨d + 1, hab.1, b, hab.2.1, hab.2.2, hd⟩

/-- **1-Player Parity MDP Pure Memoryless Optimality**:
If `G` has no Adam vertices (`∀ v, G.owner v ≠ Owner.adam`), then there exists a pure memoryless
Eve strategy `σ* ∈ Σ_∃` that simultaneously maximizes `ℙ^v_{σ,γ}(PA(p))` over all general
history-dependent randomized strategies `σ ∈ Σ_∃^A` from every vertex `v ∈ V`. -/
theorem parity_mdp_pure_memoryless_optimal {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V)
    (hMDP : ∀ v : V, G.owner v ≠ Owner.adam) (p : V → ℕ) :
    ∃ σStar : PureMemorylessEve G,
      ∀ (σ : EveStrategy G) (γ : AdamStrategy G) (γ₀ : PureMemorylessAdam G) (v : V),
        winProb G σ γ (parityObjective G p) v ≤
          winProb G σStar.toStrategy γ₀.toStrategy (parityObjective G p) v := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  -- Union `W_even` of all even end components.
  let W_even : Set V := ⋃ C ∈ {C : Set V | IsEvenEndComponent G p C}, C
  -- For each `v ∈ W_even`, the maximal even end component `maxEC v` containing `v`.
  let maxEC : V → Set V := fun v =>
    ⋃ C ∈ {C : Set V | IsEvenEndComponent G p C ∧ v ∈ C}, C
  have hmaxEC_even : ∀ v ∈ W_even, IsEvenEndComponent G p (maxEC v) ∧ v ∈ maxEC v := by
    intro v hv
    obtain ⟨C₀, hC₀, hvC₀⟩ := Set.mem_iUnion₂.mp hv
    let fam : Finset (Set V) :=
      (Set.toFinite {C : Set V | IsEvenEndComponent G p C ∧ v ∈ C}).toFinset
    have hfam_eq : maxEC v = ⋃ C ∈ fam, C := by
      ext x
      simp [maxEC, fam]
    have hC₀_mem : C₀ ∈ fam := by
      simp [fam, Set.mem_ofPred_eq.mp hC₀, hvC₀]
    have hfold : ∀ s : Finset (Set V), s.Nonempty →
        (∀ C ∈ s, IsEvenEndComponent G p C ∧ v ∈ C) →
        IsEvenEndComponent G p (⋃ C ∈ s, C) ∧ v ∈ ⋃ C ∈ s, C := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hne; exact (Finset.not_nonempty_empty hne).elim
      | insert A s hAs ih =>
        intro _ hall
        have hA := hall A (Finset.mem_insert_self A s)
        by_cases hs : s.Nonempty
        · have hs_res := ih hs fun C hC => hall C (Finset.mem_insert_of_mem hC)
          have heq : (⋃ C ∈ insert A s, C) = A ∪ ⋃ C ∈ s, C := by
            ext x; simp
          rw [heq]
          exact ⟨isEvenEndComponent_union hA.1 hs_res.1 ⟨v, hA.2, hs_res.2⟩, Or.inl hA.2⟩
        · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
          simpa using hA
    rw [hfam_eq]
    exact hfold fam ⟨C₀, hC₀_mem⟩ fun C hC => by simpa [fam] using hC
  have hmaxEC_eq : ∀ {u v : V}, u ∈ W_even → v ∈ maxEC u → maxEC v = maxEC u := by
    intro u v hu hvu
    have hv : v ∈ W_even := Set.mem_biUnion (hmaxEC_even u hu).1 hvu
    have hu_ec := hmaxEC_even u hu
    have hv_ec := hmaxEC_even v hv
    have hunion := isEvenEndComponent_union hu_ec.1 hv_ec.1 ⟨v, hvu, hv_ec.2⟩
    apply Set.Subset.antisymm
    · intro x hx
      exact Set.mem_biUnion ⟨hunion, Or.inl hu_ec.2⟩ (Or.inr hx)
    · intro x hx
      exact Set.mem_biUnion ⟨hunion, Or.inr hv_ec.2⟩ (Or.inl hx)
  -- For each `v ∈ W_even`, shortest-path distance in `maxEC v` to its minimum-priority subset.
  let minPrio : V → ℕ := fun v =>
    if h : v ∈ W_even then Classical.choose (hmaxEC_even v h).1.2 else 0
  have hminPrio_spec : ∀ (v : V) (hv : v ∈ W_even),
      Even (minPrio v) ∧ (∃ u ∈ maxEC v, p u = minPrio v) ∧
        ∀ u ∈ maxEC v, minPrio v ≤ p u := by
    intro v hv
    simpa [minPrio, hv] using Classical.choose_spec (hmaxEC_even v hv).1.2
  have hminPrio_eq : ∀ {u v : V}, u ∈ W_even → v ∈ maxEC u → minPrio v = minPrio u := by
    intro u v hu hvu
    have hv : v ∈ W_even := Set.mem_biUnion (hmaxEC_even u hu).1 hvu
    have heq := hmaxEC_eq hu hvu
    obtain ⟨_, ⟨x₁, hx₁, hp₁⟩, hm₁⟩ := hminPrio_spec u hu
    obtain ⟨_, ⟨x₂, hx₂, hp₂⟩, hm₂⟩ := hminPrio_spec v hv
    rw [heq] at hx₂ hm₂
    exact le_antisymm (hp₁ ▸ hm₂ x₁ hx₁) (hp₂ ▸ hm₁ x₂ hx₂)
  let targetEC : V → Set V := fun v => {x ∈ maxEC v | p x = minPrio v}
  have htargetEC_eq : ∀ {u v : V}, u ∈ W_even → v ∈ maxEC u → targetEC v = targetEC u := by
    intro u v hu hvu
    dsimp only [targetEC]
    rw [hmaxEC_eq hu hvu, hminPrio_eq hu hvu]
  have hex_dist : ∀ (v : V), v ∈ W_even →
      ∃ d : ℕ, canReachIn G (maxEC v) (targetEC v) d v := by
    intro v hv
    obtain ⟨_, ⟨u₀, hu₀, hp₀⟩, _⟩ := hminPrio_spec v hv
    have hv_in := (hmaxEC_even v hv).2
    exact exists_canReachIn_of_rtran hv_in ⟨hu₀, hp₀⟩
      ((hmaxEC_even v hv).1.1.2.2.1 v hv_in u₀ hu₀)
  let distEC : V → ℕ := fun v => if h : v ∈ W_even then Nat.find (hex_dist v h) else 0
  have hdistEC_spec : ∀ (v : V) (hv : v ∈ W_even),
      canReachIn G (maxEC v) (targetEC v) (distEC v) v := by
    intro v hv
    simpa [distEC, hv] using Nat.find_spec (hex_dist v hv)
  have hdistEC_le : ∀ {u v : V} (hu : u ∈ W_even) (hvu : v ∈ maxEC u) {d : ℕ},
      canReachIn G (maxEC u) (targetEC u) d v → distEC v ≤ d := by
    intro u v hu hvu d hd
    have hv : v ∈ W_even := Set.mem_biUnion (hmaxEC_even u hu).1 hvu
    dsimp only [distEC]
    simp only [hv, ↓reduceDIte]
    refine Nat.find_min' (hex_dist v hv) ?_
    rw [hmaxEC_eq hu hvu, htargetEC_eq hu hvu]
    exact hd
  -- Inside `W_even`, choose a pure memoryless successor decreasing `distEC` when `distEC v > 0`.
  have hex_inside : ∀ (v : V), v ∈ W_even →
      ∃ w ∈ maxEC v, G.edge v w ∧ (0 < distEC v → distEC w < distEC v) := by
    intro v hv
    cases hd : distEC v with
    | zero =>
      obtain ⟨w, hw, he⟩ := (hmaxEC_even v hv).1.1.2.1 v (hmaxEC_even v hv).2
      exact ⟨w, hw, he, fun h => absurd h (Nat.lt_irrefl 0)⟩
    | succ d =>
      have hreach := hdistEC_spec v hv
      rw [hd] at hreach
      obtain ⟨_, w, hw, he, hnext⟩ := hreach
      refine ⟨w, hw, he, fun _ => ?_⟩
      exact Nat.lt_succ_of_le (hdistEC_le hv hw hnext)
  -- Outside `W_even`, obtain an optimal pure memoryless reachability strategy `σ_reach` to
  -- `W_even`.
  obtain ⟨σ_reach, γ_dummy, hReachEve, _⟩ := srg_pure_memoryless_determinacy G W_even
  -- Combine `σ_inside` on `W_even` and `σ_reach` outside `W_even`.
  let σStar : PureMemorylessEve G :=
    ⟨fun v hv =>
      if hW : v ∈ W_even then Classical.choose (hex_inside v hW)
      else σ_reach.next v hv,
     fun v hv => by
      split_ifs with hW
      · exact (Classical.choose_spec (hex_inside v hW)).2.1
      · exact σ_reach.valid v hv⟩
  refine ⟨σStar, fun σ γ γ₀ v => ?_⟩
  -- Step 1: Upper bound `ℙ^v_{σ,γ}(PA(p)) ≤ ℙ^v_{σ,γ}(RE(W_even))`.
  have h_ub1 : winProb G σ γ (parityObjective G p) v ≤
      winProb G σ γ (reachObjective G W_even) v := by
    have _ : IsProbabilityMeasure (playMeasure G σ γ v) :=
      playMeasure_isProbabilityMeasure G σ γ v
    rw [winProb_eq, winProb_eq, Measure.real, Measure.real]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    have hae := playMeasure_infVisited_isEndComponent_ae G σ γ v
    filter_upwards [hae] with π hEC hpar
    rw [parityObjective_eq] at hpar
    rw [reachObjective_eq]
    refine ⟨hpar.1, ?_⟩
    have heven : IsEvenEndComponent G p (infVisited π) := ⟨hEC, (mem_parityEvent_iff p π).mp hpar.2⟩
    obtain ⟨u, hu⟩ := hEC.1
    obtain ⟨n, _, hnu⟩ := (mem_infVisited_iff π u).mp hu 0
    exact (mem_reachEvent_iff W_even π).mpr ⟨n, hnu ▸ Set.mem_biUnion heven hu⟩
  -- Step 2: Since `G` has no Adam vertices, `γ` and `γ_dummy.toStrategy` induce the same
  -- playMeasure.
  have hstep_indep : ∀ (σ' : EveStrategy G) (γ₁ γ₂ : AdamStrategy G) (w : List V) (u : V),
      stepDist G σ' γ₁ w u = stepDist G σ' γ₂ w u := by
    intro σ' γ₁ γ₂ w u
    cases ho : G.owner u with
    | eve => rw [stepDist_eve G _ _ w ho, stepDist_eve G _ _ w ho]
    | adam => exact (hMDP u ho).elim
    | rand => rw [stepDist_rand G _ _ w ho, stepDist_rand G _ _ w ho]
  have hplay_indep : ∀ (σ' : EveStrategy G) (γ₁ γ₂ : AdamStrategy G) (u : V),
      playMeasure G σ' γ₁ u = playMeasure G σ' γ₂ u := by
    intro σ' γ₁ γ₂ u
    rw [playMeasure_eq, playMeasure_eq, historyMC_eq_of_stepDist (hstep_indep σ' γ₁ γ₂)]
  have h_ub2 : winProb G σ γ (reachObjective G W_even) v ≤
      reachProb (inducedMC G σ_reach γ₀) W_even v := by
    have h1 : winProb G σ γ (reachObjective G W_even) v =
        winProb G σ γ_dummy.toStrategy (reachObjective G W_even) v := by
      rw [winProb_eq, winProb_eq, hplay_indep σ γ γ_dummy.toStrategy v]
    have h2 : winProb G σ_reach.toStrategy γ_dummy.toStrategy (reachObjective G W_even) v =
        reachProb (inducedMC G σ_reach γ₀) W_even v := by
      rw [← winProb_reachObjective_pureMemoryless G σ_reach γ₀ W_even v,
        winProb_eq, winProb_eq, hplay_indep σ_reach.toStrategy γ_dummy.toStrategy γ₀.toStrategy v]
    rw [h1, ← h2]
    exact hReachEve v σ
  -- Step 3: `reachProb (inducedMC G σ_reach γ₀) W_even v = reachProb (inducedMC G σStar γ₀) W_even
  -- v`.
  let P := inducedMC G σStar γ₀
  let Pr := inducedMC G σ_reach γ₀
  have htrans_outside : ∀ u ∉ W_even, ∀ z : V, transProb Pr u z = transProb P u z := by
    intro u hu z
    cases ho : G.owner u with
    | eve =>
      rw [transProb_inducedMC_eve G σ_reach γ₀ ho z, transProb_inducedMC_eve G σStar γ₀ ho z]
      have hnext : σStar.next u ho = σ_reach.next u ho := by
        simp only [σStar, hu, ↓reduceDIte]
      rw [hnext]
    | adam => exact (hMDP u ho).elim
    | rand =>
      rw [transProb_inducedMC_rand G σ_reach γ₀ ho z, transProb_inducedMC_rand G σStar γ₀ ho z]
  have hreach_eq : reachProb Pr W_even v = reachProb P W_even v := by
    have hle_k : ∀ k u, reachProbLe Pr W_even k u = reachProbLe P W_even k u := by
      intro k
      induction k with
      | zero =>
        intro u
        by_cases hu : u ∈ W_even
        · rw [reachProbLe_zero_of_mem Pr hu, reachProbLe_zero_of_mem P hu]
        · rw [reachProbLe_zero_of_notMem Pr hu, reachProbLe_zero_of_notMem P hu]
      | succ k ih =>
        intro u
        by_cases hu : u ∈ W_even
        · rw [reachProbLe_succ_of_mem Pr hu, reachProbLe_succ_of_mem P hu]
        · rw [reachProbLe_succ_of_notMem Pr hu k, reachProbLe_succ_of_notMem P hu k]
          refine Finset.sum_congr rfl fun z _ => by rw [htrans_outside u hu z, ih z]
    exact tendsto_nhds_unique (tendsto_reachProbLe Pr W_even v)
      (by simpa [hle_k] using tendsto_reachProbLe P W_even v)
  -- Step 4: For every `u ∈ W_even`, `reachProb P (evenBSCCUnion P p) u = 1`.
  have hP_closed_maxEC : ∀ {u : V}, u ∈ W_even → (mcKernel P).IsClosedSet (maxEC u) := by
    intro u hu
    rw [isClosedSet_iff_transProb]
    intro x hx z hxz
    have hxW : x ∈ W_even := Set.mem_biUnion (hmaxEC_even u hu).1 hx
    cases ho : G.owner x with
    | eve =>
      rw [transProb_inducedMC_eve G σStar γ₀ ho z] at hxz
      split_ifs at hxz with hzx
      · subst hzx
        have hspec := Classical.choose_spec (hex_inside x hxW)
        have hmem : σStar.next x ho ∈ maxEC x := by
          simp only [σStar, hxW, ↓reduceDIte]; exact hspec.1
        rw [hmaxEC_eq hu hx] at hmem
        exact hmem
      · linarith
    | adam => exact (hMDP x ho).elim
    | rand =>
      rw [transProb_inducedMC_rand G σStar γ₀ ho z] at hxz
      exact (hmaxEC_even u hu).1.1.2.2.2 x hx ho z ((randProb_pos_iff_edge G ho z).mp hxz)
  have hW_win : ∀ u ∈ W_even, reachProb P (evenBSCCUnion P p) u = 1 := by
    intro u hu
    -- Every BSCC `B` intersecting `maxEC u` is contained in `maxEC u` and is an even BSCC.
    have hBSCC_even : ∀ B : Set V, IsBSCC P B → (B ∩ maxEC u).Nonempty →
        B ⊆ maxEC u ∧
        (∃ k : ℕ, Even k ∧ (∃ x ∈ B, p x = k) ∧ ∀ x ∈ B, k ≤ p x) := by
      intro B hB ⟨b₀, hb₀B, hb₀M⟩
      have hBsub : B ⊆ maxEC u := by
        intro x hx
        have hreach : (mcKernel P).Reaches b₀ x := isBSCC_reaches hB b₀ hb₀B x hx
        exact (Kernel.isClosedSet_iff_forall_reaches_mem.mp (hP_closed_maxEC hu)) b₀ hb₀M x hreach
      -- Pick `x₀ ∈ B` minimizing `distEC`.
      have hBfin : (Finset.univ.filter fun x => x ∈ B).Nonempty :=
        ⟨b₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₀B⟩⟩
      obtain ⟨x₀, hx₀f, hx₀min⟩ := Finset.exists_min_image _ distEC hBfin
      have hx₀B : x₀ ∈ B := (Finset.mem_filter.mp hx₀f).2
      have hx₀M : x₀ ∈ maxEC u := hBsub hx₀B
      have hx₀W : x₀ ∈ W_even := Set.mem_biUnion (hmaxEC_even u hu).1 hx₀M
      have hd0 : distEC x₀ = 0 := by
        by_contra hne0
        have hpos : 0 < distEC x₀ := Nat.pos_of_ne_zero hne0
        have hex_drop : ∃ z : V, 0 < transProb P x₀ z ∧ distEC z < distEC x₀ := by
          cases ho : G.owner x₀ with
          | eve =>
            let z := σStar.next x₀ ho
            have hspec := Classical.choose_spec (hex_inside x₀ hx₀W)
            have hz_eq : z = Classical.choose (hex_inside x₀ hx₀W) := by
              simp only [z, σStar, hx₀W, ↓reduceDIte]
            refine ⟨z, ?_, hz_eq ▸ hspec.2.2 hpos⟩
            rw [transProb_inducedMC_eve G σStar γ₀ ho z]
            simp [z]
          | adam => exact (hMDP x₀ ho).elim
          | rand =>
            have hreach := hdistEC_spec x₀ hx₀W
            cases hd : distEC x₀ with
            | zero => exact absurd hd hne0
            | succ d =>
              rw [hd] at hreach
              obtain ⟨_, z, hz, he, hnext⟩ := hreach
              refine ⟨z, ?_, ?_⟩
              · rw [transProb_inducedMC_rand G σStar γ₀ ho z]
                exact (randProb_pos_iff_edge G ho z).mpr he
              · exact Nat.lt_succ_of_le (hdistEC_le hx₀W hz hnext)
        obtain ⟨z, hzpos, hzlt⟩ := hex_drop
        have hzB : z ∈ B := isBSCC_closed hB x₀ hx₀B z hzpos
        have hmin := hx₀min z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzB⟩)
        omega
      have hx₀_tgt : x₀ ∈ targetEC x₀ := by
        have h := hdistEC_spec x₀ hx₀W
        rw [hd0] at h
        exact h.2
      have hp_eq : p x₀ = minPrio u := by
        have h1 : p x₀ = minPrio x₀ := hx₀_tgt.2
        rw [h1, hminPrio_eq hu hx₀M]
      obtain ⟨heven, _, hmin⟩ := hminPrio_spec u hu
      exact ⟨hBsub, minPrio u, heven, ⟨x₀, hx₀B, hp_eq⟩, fun x hx => hmin x (hBsub hx)⟩
    -- Use `limit_behavior_markov_chain` + `hP_closed_maxEC`: a.s. `infVisited π` is a BSCC inside
    -- `maxEC u`.
    have h_ae_even : pathMeasure P u (reachEvent (evenBSCCUnion P p)) = 1 := by
      have _ : IsProbabilityMeasure (pathMeasure P u) := pathMeasure_isProbabilityMeasure P u
      rw [← prob_compl_eq_zero_iff (measurableSet_reachEvent (evenBSCCUnion P p))]
      have hlim : ∀ᵐ π ∂pathMeasure P u, infVisited π ∈ bsccSet P := by
        have h1 := limit_behavior_markov_chain P u
        have hm : MeasurableSet {π : ℕ → V | infVisited π ∈ bsccSet P} := by
          have heq : {π : ℕ → V | infVisited π ∈ bsccSet P} =
              ⋃ B ∈ (bsccSet P).toFinite.toFinset, {π : ℕ → V | infVisited π = B} := by
            ext π; simp
          rw [heq]
          refine MeasurableSet.biUnion (Finset.countable_toSet _) fun B _ => ?_
          have hB : {π : ℕ → V | infVisited π = B} =
              (⋂ x ∈ Finset.univ.filter (fun x => x ∈ B), {π | x ∈ infVisited π}) ∩
              (⋂ x ∈ Finset.univ.filter (fun x => x ∉ B), {π | x ∈ infVisited π}ᶜ) := by
            ext π
            simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_filter,
              Finset.mem_univ, true_and, Set.mem_compl_iff]
            constructor
            · intro h; subst h; exact ⟨fun _ hx => hx, fun _ hx => hx⟩
            · rintro ⟨h1, h2⟩
              ext x
              by_cases hx : x ∈ B
              · exact ⟨fun _ => hx, fun _ => h1 x hx⟩
              · exact ⟨fun h => absurd h (h2 x hx), fun h => absurd h hx⟩
          rw [hB]
          exact (MeasurableSet.biInter (Finset.countable_toSet _) fun x _ =>
            measurableSet_infVisited_mem x).inter
            (MeasurableSet.biInter (Finset.countable_toSet _) fun x _ =>
              (measurableSet_infVisited_mem x).compl)
        rw [ae_iff]
        change pathMeasure P u {π : ℕ → V | infVisited π ∈ bsccSet P}ᶜ = 0
        rw [prob_compl_eq_zero_iff hm]
        exact h1
      have h0 : ∀ᵐ π ∂pathMeasure P u, π 0 = u := by
        rw [pathMeasure_eq]
        exact TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (mcKernel P) u
      have hreach : ∀ᵐ π ∂pathMeasure P u, ∀ i j, i ≤ j → (mcKernel P).Reaches (π i) (π j) :=
        ae_forall_reaches_pathMeasure P u
      have hae : ∀ᵐ π ∂pathMeasure P u, π ∈ reachEvent (evenBSCCUnion P p) := by
        filter_upwards [hlim, h0, hreach] with π hπ hπ0 hpr
        have hBSCC : IsBSCC P (infVisited π) := (mem_bsccSet_iff P _).mp hπ
        obtain ⟨x, hx⟩ := isBSCC_nonempty hBSCC
        obtain ⟨n, _, hnx⟩ := (mem_infVisited_iff π x).mp hx 0
        have hxM : x ∈ maxEC u := by
          have hr : (mcKernel P).Reaches u x := by
            rw [← hπ0, ← hnx]
            exact hpr 0 n (Nat.zero_le n)
          exact (Kernel.isClosedSet_iff_forall_reaches_mem.mp (hP_closed_maxEC hu))
            u (hmaxEC_even u hu).2 x hr
        have hEv := (hBSCC_even (infVisited π) hBSCC ⟨x, hx, hxM⟩).2
        refine (mem_reachEvent_iff _ π).mpr ⟨n, ?_⟩
        rw [hnx]
        exact (mem_evenBSCCUnion_iff P p x).mpr ⟨infVisited π, ⟨hBSCC, hEv⟩, hx⟩
      change pathMeasure P u {a | a ∉ reachEvent (evenBSCCUnion P p)} = 0
      exact ae_iff.mp hae
    rw [reachProb_eq, Measure.real, h_ae_even, ENNReal.toReal_one]
  -- Step 5: `reachProb P W_even v ≤ reachProb P (evenBSCCUnion P p) v` by superharmonicity.
  have h_lb : reachProb P W_even v ≤ reachProb P (evenBSCCUnion P p) v := by
    refine reachProb_le_of_superharmonic P W_even (fun u => reachProb P (evenBSCCUnion P p) u)
      (fun u => reachProb_nonneg P _ u)
      (fun u hu => by rw [hW_win u hu])
      (fun u _ => ?_) v
    by_cases huE : u ∈ evenBSCCUnion P p
    · rw [reachProb_eq_one_of_mem P huE]
      calc ∑ z : V, transProb P u z * reachProb P (evenBSCCUnion P p) z
          ≤ ∑ z : V, transProb P u z * 1 :=
            Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (reachProb_le_one P _ z) (transProb_nonneg P u z)
        _ = 1 := by simp [sum_transProb_eq_one]
    · rw [reachProb_eq_sum_of_notMem P huE]
  -- Combine Steps 1–5 with `winProb_parityObjective_pureMemoryless`.
  rw [winProb_parityObjective_pureMemoryless G σStar γ₀ p v]
  exact h_ub1.trans (h_ub2.trans (hreach_eq ▸ h_lb))

/-- Fixing a pure memoryless Adam strategy `γ` converts all Adam vertices to deterministic random
vertices, yielding an Eve-only MDP. -/
noncomputable def fixAdamArena {V : Type*} (G : StochasticArena V)
    (γ : PureMemorylessAdam G) : StochasticArena V where
  owner v := if G.owner v = Owner.adam then Owner.rand else G.owner v
  edges := {e : V × V | if h : G.owner e.1 = Owner.adam then e.2 = γ.next e.1 h else G.edge e.1 e.2}
  trans v := if h : G.owner v = Owner.adam then PMF.pure (γ.next v h) else G.trans v
  nonBlocking v := by
    by_cases h : G.owner v = Owner.adam
    · exact ⟨γ.next v h, by simp [h]⟩
    · obtain ⟨w, hw⟩ := G.nonBlocking v
      exact ⟨w, by simp [h, hw]⟩
  edge_iff_rand v hv w := by
    by_cases ha : G.owner v = Owner.adam
    · simp only [ha, ↓reduceDIte, PMF.pure_apply, Set.mem_ofPred_eq]
      by_cases hw : w = γ.next v ha <;> simp [hw]
    · simp only [ha, ↓reduceIte, ↓reduceDIte, Set.mem_ofPred_eq] at hv ⊢
      exact G.edge_iff_rand v hv w

/-- Swapping the roles of Eve and Adam in a stochastic arena. -/
def swapArena {V : Type*} (G : StochasticArena V) : StochasticArena V where
  owner v :=
    match G.owner v with
    | Owner.eve => Owner.adam
    | Owner.adam => Owner.eve
    | Owner.rand => Owner.rand
  edges := G.edges
  trans := G.trans
  nonBlocking := G.nonBlocking
  edge_iff_rand v hv w := by
    cases ho : G.owner v with
    | eve => simp [ho] at hv
    | adam => simp [ho] at hv
    | rand => exact G.edge_iff_rand v ho w

/-- **Pure Memoryless Best Response for Eve in a Finite-State SPG**:
Against any fixed pure memoryless Adam strategy `γ ∈ Σ_∀`, Eve has a pure memoryless best
response `σ* ∈ Σ_∃` beating all general history-dependent randomized strategies `σ ∈ Σ_∃^A` from
every starting vertex `v ∈ V`. -/
theorem parity_best_response_eve {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (p : V → ℕ)
    (γ : PureMemorylessAdam G) :
    ∃ σStar : PureMemorylessEve G,
      ∀ (σ : EveStrategy G) (v : V),
        winProb G σ γ.toStrategy (parityObjective G p) v ≤
          winProb G σStar.toStrategy γ.toStrategy (parityObjective G p) v := by
  let G' := fixAdamArena G γ
  have hMDP : ∀ v : V, G'.owner v ≠ Owner.adam := by
    intro v
    dsimp only [G', fixAdamArena]
    split_ifs with h
    · decide
    · exact h
  have howner_eve : ∀ v : V, G'.owner v = Owner.eve ↔ G.owner v = Owner.eve := by
    intro v
    dsimp only [G', fixAdamArena]
    cases ho : G.owner v <;> simp
  obtain ⟨σ'Star, hopt⟩ := parity_mdp_pure_memoryless_optimal G' hMDP p
  let σStar : PureMemorylessEve G :=
    ⟨fun v hv => σ'Star.next v ((howner_eve v).mpr hv),
     fun v hv => by
      have he := σ'Star.valid v ((howner_eve v).mpr hv)
      have hna : G.owner v ≠ Owner.adam := by rw [hv]; decide
      simpa [G', fixAdamArena, StochasticArena.edge_iff, hna] using he⟩
  obtain ⟨γ'⟩ := nonempty_pureMemorylessAdam G'
  have hlift : ∀ (σ : EveStrategy G), ∃ σ' : EveStrategy G',
      ∀ v : V, playMeasure G σ γ.toStrategy v = playMeasure G' σ' γ'.toStrategy v := by
    intro σ
    let σ' : EveStrategy G' :=
      ⟨σ.choose, fun w v hv v' hv' => by
        have hvG : G.owner v = Owner.eve := (howner_eve v).mp hv
        have hna : G.owner v ≠ Owner.adam := by rw [hvG]; decide
        simpa [G', fixAdamArena, StochasticArena.edge_iff, hna] using σ.valid w v hvG v' hv'⟩
    refine ⟨σ', fun v => ?_⟩
    have hstep : ∀ w u, stepDist G σ γ.toStrategy w u = stepDist G' σ' γ'.toStrategy w u := by
      intro w u
      cases ho : G.owner u with
      | eve =>
        have ho' : G'.owner u = Owner.eve := (howner_eve u).mpr ho
        rw [stepDist_eve G _ _ w ho, stepDist_eve G' _ _ w ho']
      | adam =>
        have ho' : G'.owner u = Owner.rand := by simp [G', fixAdamArena, ho]
        rw [stepDist_adam G _ _ w ho, stepDist_rand G' _ _ w ho',
          PureMemorylessAdam.toStrategy_choose γ w ho]
        simp [G', fixAdamArena, ho]
      | rand =>
        have ho' : G'.owner u = Owner.rand := by simp [G', fixAdamArena, ho]
        rw [stepDist_rand G _ _ w ho, stepDist_rand G' _ _ w ho']
        simp [G', fixAdamArena, ho]
    rw [playMeasure_eq, playMeasure_eq, historyMC_eq_of_stepDist hstep]
  have hplay_star : ∀ v : V,
      playMeasure G σStar.toStrategy γ.toStrategy v =
        playMeasure G' σ'Star.toStrategy γ'.toStrategy v := by
    intro v
    have hstep : ∀ w u,
        stepDist G σStar.toStrategy γ.toStrategy w u =
          stepDist G' σ'Star.toStrategy γ'.toStrategy w u := by
      intro w u
      cases ho : G.owner u with
      | eve =>
        have ho' : G'.owner u = Owner.eve := (howner_eve u).mpr ho
        rw [stepDist_eve G _ _ w ho, stepDist_eve G' _ _ w ho',
          PureMemorylessEve.toStrategy_choose σStar w ho,
          PureMemorylessEve.toStrategy_choose σ'Star w ho']
      | adam =>
        have ho' : G'.owner u = Owner.rand := by simp [G', fixAdamArena, ho]
        rw [stepDist_adam G _ _ w ho, stepDist_rand G' _ _ w ho',
          PureMemorylessAdam.toStrategy_choose γ w ho]
        simp [G', fixAdamArena, ho]
      | rand =>
        have ho' : G'.owner u = Owner.rand := by simp [G', fixAdamArena, ho]
        rw [stepDist_rand G _ _ w ho, stepDist_rand G' _ _ w ho']
        simp [G', fixAdamArena, ho]
    rw [playMeasure_eq, playMeasure_eq, historyMC_eq_of_stepDist hstep]
  refine ⟨σStar, fun σ v => ?_⟩
  obtain ⟨σ', hσ'⟩ := hlift σ
  have h1 : winProb G σ γ.toStrategy (parityObjective G p) v =
      winProb G' σ' γ'.toStrategy (parityObjective G' p) v := by
    rw [parityObjective_eq, parityObjective_eq, winProb_inter_playSet, winProb_inter_playSet,
      winProb_eq, winProb_eq, hσ' v]
  have h2 : winProb G σStar.toStrategy γ.toStrategy (parityObjective G p) v =
      winProb G' σ'Star.toStrategy γ'.toStrategy (parityObjective G' p) v := by
    rw [parityObjective_eq, parityObjective_eq, winProb_inter_playSet, winProb_inter_playSet,
      winProb_eq, winProb_eq, hplay_star v]
  rw [h1, h2]
  exact hopt σ' γ'.toStrategy γ' v

/-- **Pure Memoryless Best Response for Adam in a Finite-State SPG**:
Against any fixed pure memoryless Eve strategy `σ ∈ Σ_∃`, Adam has a pure memoryless best
response `γ* ∈ Σ_∀` minimizing Eve's parity winning probability over all general history-dependent
randomized Adam strategies `γ ∈ Σ_∀^A` from every starting vertex `v ∈ V`. -/
theorem parity_best_response_adam {V : Type*} [Finite V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : StochasticArena V) (p : V → ℕ)
    (σ : PureMemorylessEve G) :
    ∃ γStar : PureMemorylessAdam G,
      ∀ (γ : AdamStrategy G) (v : V),
        winProb G σ.toStrategy γStar.toStrategy (parityObjective G p) v ≤
          winProb G σ.toStrategy γ (parityObjective G p) v := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let Gs := swapArena G
  let p' : V → ℕ := fun v => p v + 1
  have howner_adam : ∀ v, Gs.owner v = Owner.adam ↔ G.owner v = Owner.eve := by
    intro v; dsimp only [Gs, swapArena]; cases G.owner v <;> simp
  have howner_eve : ∀ v, Gs.owner v = Owner.eve ↔ G.owner v = Owner.adam := by
    intro v; dsimp only [Gs, swapArena]; cases G.owner v <;> simp
  let σAsAdam : PureMemorylessAdam Gs :=
    ⟨fun v hv => σ.next v ((howner_adam v).mp hv),
     fun v hv => σ.valid v ((howner_adam v).mp hv)⟩
  obtain ⟨γStarAsEve, hopt⟩ := parity_best_response_eve Gs p' σAsAdam
  let γStar : PureMemorylessAdam G :=
    ⟨fun v hv => γStarAsEve.next v ((howner_eve v).mpr hv),
     fun v hv => γStarAsEve.valid v ((howner_eve v).mpr hv)⟩
  -- For any `π : ℕ → V` on a finite state space, `π ∈ parityEvent (p + 1) ↔ π ∉ parityEvent p`.
  have hpar_compl : parityEvent p' = (parityEvent p)ᶜ := by
    ext π
    simp only [Set.mem_compl_iff, mem_parityEvent_iff]
    have hne : (infVisited π).Nonempty := by
      obtain ⟨x, hx⟩ := Finite.exists_infinite_fiber π
      exact ⟨x, (mem_infVisited_iff π x).mpr fun N => by
        by_contra hall
        push Not at hall
        have hsub : π ⁻¹' {x} ⊆ Set.Iio N := fun n hn => by
          by_contra hge
          exact hall n (not_lt.mp hge) (Set.mem_singleton_iff.mp hn)
        exact (Set.infinite_coe_iff.mp hx) ((Set.finite_Iio N).subset hsub)⟩
    have hfin : (Finset.univ.filter fun u => u ∈ infVisited π).Nonempty := by
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    obtain ⟨u₀, hu₀f, hu₀min⟩ := Finset.exists_min_image _ p hfin
    have hu₀ : u₀ ∈ infVisited π := (Finset.mem_filter.mp hu₀f).2
    have hmin_p : ∀ u ∈ infVisited π, p u₀ ≤ p u := fun u hu =>
      hu₀min u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
    constructor
    · rintro ⟨k', hk'e, ⟨u₁, hu₁, hp₁⟩, hmin'⟩ ⟨k, hke, ⟨u₂, hu₂, hp₂⟩, hmin⟩
      have hk_eq : k = p u₀ := le_antisymm (hmin u₀ hu₀) (hp₂ ▸ hmin_p u₂ hu₂)
      have hk'_eq : k' = p u₀ + 1 := by
        have h1 : k' ≤ p u₀ + 1 := hmin' u₀ hu₀
        have h2 : p u₀ + 1 ≤ k' := by
          have := hmin_p u₁ hu₁
          dsimp only [p'] at hp₁
          omega
        omega
      rw [hk_eq] at hke
      rw [hk'_eq, Nat.even_add_one] at hk'e
      exact hk'e hke
    · intro hnot
      refine ⟨p u₀ + 1, ?_, ⟨u₀, hu₀, rfl⟩, fun u hu => Nat.succ_le_succ (hmin_p u hu)⟩
      rw [Nat.even_add_one]
      intro heven
      exact hnot ⟨p u₀, heven, ⟨u₀, hu₀, rfl⟩, hmin_p⟩
  have hswap_prob : ∀ (γ : AdamStrategy G) (γAsEve : EveStrategy Gs),
      (∀ w u, G.owner u = Owner.adam → γAsEve.choose w u = γ.choose w u) →
      ∀ v : V,
        winProb Gs γAsEve σAsAdam.toStrategy (parityObjective Gs p') v =
          1 - winProb G σ.toStrategy γ (parityObjective G p) v := by
    intro γ γAsEve hchoose v
    have hstep : ∀ w u,
        stepDist Gs γAsEve σAsAdam.toStrategy w u = stepDist G σ.toStrategy γ w u := by
      intro w u
      cases ho : G.owner u with
      | eve =>
        have ho' : Gs.owner u = Owner.adam := (howner_adam u).mpr ho
        rw [stepDist_adam Gs _ _ w ho', stepDist_eve G _ _ w ho,
          PureMemorylessAdam.toStrategy_choose σAsAdam w ho',
          PureMemorylessEve.toStrategy_choose σ w ho]
      | adam =>
        have ho' : Gs.owner u = Owner.eve := (howner_eve u).mpr ho
        rw [stepDist_eve Gs _ _ w ho', stepDist_adam G _ _ w ho]
        exact hchoose w u ho
      | rand =>
        have ho' : Gs.owner u = Owner.rand := by simp [Gs, swapArena, ho]
        rw [stepDist_rand Gs _ _ w ho', stepDist_rand G _ _ w ho]
        rfl
    have hpm : playMeasure Gs γAsEve σAsAdam.toStrategy v = playMeasure G σ.toStrategy γ v := by
      rw [playMeasure_eq, playMeasure_eq, historyMC_eq_of_stepDist hstep]
    have hplay_eq : playSet Gs = playSet G := by
      ext π
      simp [mem_playSet_iff, Gs, swapArena]
    have hobj : parityObjective Gs p' = playSet G \ parityObjective G p := by
      ext π
      rw [parityObjective_eq, parityObjective_eq, hplay_eq, hpar_compl]
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]
      tauto
    rw [hobj, winProb_eq, hpm, ← winProb_eq,
      winProb_compl_playSet G _ _ (measurableSet_parityObjective G p)
        (parityObjective_subset_playSet G p) v]
  refine ⟨γStar, fun γ v => ?_⟩
  let γAsEve : EveStrategy Gs :=
    ⟨γ.choose, fun w u hu u' hu' => γ.valid w u ((howner_eve u).mp hu) u' hu'⟩
  have h1 := hswap_prob γ γAsEve (fun _ _ _ => rfl) v
  have h2 := hswap_prob γStar.toStrategy γStarAsEve.toStrategy (fun w u hu => by
    have ho' : Gs.owner u = Owner.eve := (howner_eve u).mpr hu
    rw [PureMemorylessEve.toStrategy_choose γStarAsEve w ho',
      PureMemorylessAdam.toStrategy_choose γStar w hu]) v
  have hle := hopt γAsEve v
  linarith

end

end Papers.arxiv_2506_06223

/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Haslegrave, "Lonely passengers: a
   short proof", arXiv:2503.05363 (v2), https://arxiv.org/abs/2503.05363, DOI:
   https://doi.org/10.1214/25-ECP722. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05363.Definitions

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sigma
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Papers.arxiv_2503_05363.Coupling

/-!
# Theorem 1: Strictly Increasing Probability of a Lonely Passenger

Formalizes Theorem 1 of John Haslegrave's *Lonely passengers: a short proof*
(`arXiv:2503.05363v2`, Section 2):
for every `n ≥ 2` and `k ≥ 1`, `p_{n,k+1,1} > p_{n,k,1}`.
-/

namespace Papers.arxiv_2503_05363

private def firstIdx {n : ℕ} (hn : 2 ≤ n) : Fin n := ⟨0, by omega⟩

/-- Event `B_m` from Section 2: `X_{k+1} = 1`, `X_{Y_1} = m - 1`, and `X_i ≠ 1` for all
`i ≠ Y_1, k + 1`. -/
private def eventB {n k : ℕ} (hn : 2 ≤ n) (m : ℕ) : Finset (Config n k) :=
  Finset.univ.filter fun σ =>
    busCount σ.init (Fin.last k) = 1 ∧
    busCount σ.init (σ.targets (firstIdx hn)).castSucc = m - 1 ∧
    ∀ i : Fin k, i ≠ σ.targets (firstIdx hn) → busCount σ.init i.castSucc ≠ 1

/-- Event `B'_m` from Section 2: `X_{k+1} = m`, `X_i ≠ 1` for all `i ≤ k`, and `X_{Y_j} = 0` for
some `j < m`. -/
private def eventB' (n k m : ℕ) : Finset (Config n k) :=
  Finset.univ.filter fun σ =>
    busCount σ.init (Fin.last k) = m ∧
    (∀ i : Fin k, busCount σ.init i.castSucc ≠ 1) ∧
    ∃ j : Fin n, j.val < m ∧ busCount σ.init (σ.targets j).castSucc = 0

/-- Event `C_{m,j}` from Section 2: `B'_m` intersected with `X_{Y_j} = 0`. -/
private def eventC (n k m : ℕ) (j : Fin n) : Finset (Config n k) :=
  (eventB' n k m).filter fun σ => busCount σ.init (σ.targets j).castSucc = 0

private lemma eventB_subset_sdiff {n k m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    eventB (k := k) hn m ⊆ eventA n k 1 \ eventA' n k 1 := by
  intro σ hσ
  simp only [eventB, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  obtain ⟨hlast, hy1, hother⟩ := hσ
  rw [Finset.mem_sdiff]
  constructor
  · simp only [eventA, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [lonelyCount_succ, hlast]
    simp
  · simp only [eventA', Finset.mem_filter, Finset.mem_univ, true_and, not_le, Nat.lt_one_iff]
    unfold lonelyCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    rw [busCount_reassign_of_last_eq_one (by omega) σ hlast i]
    by_cases hi : i = σ.targets (firstIdx hn)
    · subst hi
      dsimp only [firstIdx] at hy1 ⊢
      simp only [↓reduceIte]
      omega
    · dsimp only [firstIdx] at hi
      simp only [hi, ↓reduceIte, add_zero]
      exact hother i hi

private lemma eventB_pairwiseDisjoint {n k : ℕ} (hn : 2 ≤ n) :
    (Finset.Icc 2 n : Set ℕ).PairwiseDisjoint (eventB (k := k) hn) := by
  intro m₁ hm₁ m₂ hm₂ hne
  simp only [Function.onFun, Finset.disjoint_left]
  intro σ h₁ h₂
  simp only [eventB, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  obtain ⟨_, hm₁_eq, _⟩ := h₁
  obtain ⟨_, hm₂_eq, _⟩ := h₂
  obtain ⟨hm₁_ge, _⟩ := Finset.mem_Icc.mp hm₁
  obtain ⟨hm₂_ge, _⟩ := Finset.mem_Icc.mp hm₂
  omega

private lemma sdiff_subset_biUnion_eventB' {n k : ℕ} :
    eventA' n k 1 \ eventA n k 1 ⊆ (Finset.Icc 2 n).biUnion (eventB' n k) := by
  intro σ hσ
  rw [Finset.mem_sdiff] at hσ
  simp only [eventA', eventA, Finset.mem_filter, Finset.mem_univ, true_and, not_le,
    Nat.lt_one_iff] at hσ
  obtain ⟨hpos, hzero⟩ := hσ
  have hall_ne : ∀ b : Fin (k + 1), busCount σ.init b ≠ 1 := by
    intro b
    unfold lonelyCount at hzero
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hzero
    exact hzero (Finset.mem_univ b)
  unfold lonelyCount at hpos
  obtain ⟨s, hs⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
  rw [busCount_reassign] at hs
  have hs0 : busCount σ.init s.castSucc = 0 := by
    have hne1 := hall_ne s.castSucc
    omega
  have hcnt1 :
      (Finset.univ.filter
        (fun j : Fin n => j.val < busCount σ.init (Fin.last k) ∧ σ.targets j = s)).card = 1 := by
    omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hcnt1]; decide)
  obtain ⟨hj_lt, hj_eq⟩ := (Finset.mem_filter.mp hj).right
  have hm_ge1 : 1 ≤ busCount σ.init (Fin.last k) := by omega
  have hm_ne1 : busCount σ.init (Fin.last k) ≠ 1 := hall_ne (Fin.last k)
  have hm_le : busCount σ.init (Fin.last k) ≤ n := by
    simpa [busCount] using
      Finset.card_le_univ (Finset.univ.filter (fun p : Fin n => σ.init p = Fin.last k))
  rw [Finset.mem_biUnion]
  refine ⟨busCount σ.init (Fin.last k), Finset.mem_Icc.mpr ⟨by omega, hm_le⟩, ?_⟩
  simp only [eventB', Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun i => hall_ne i.castSucc, j, hj_lt, hj_eq.symm ▸ hs0⟩

private lemma sdiff_ssubset_biUnion_eventB' {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    eventA' n k 1 \ eventA n k 1 ⊂ (Finset.Icc 2 n).biUnion (eventB' n k) := by
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨sdiff_subset_biUnion_eventB', ?_⟩
  intro heq
  let b0 : Fin k := ⟨0, by omega⟩
  let σ : Config n k := ⟨fun _ => Fin.last k, fun _ => b0⟩
  have hmem : σ ∈ (Finset.Icc 2 n).biUnion (eventB' n k) := by
    rw [Finset.mem_biUnion]
    refine ⟨n, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩, ?_⟩
    simp only [eventB', Finset.mem_filter, Finset.mem_univ, true_and]
    have hlast : busCount σ.init (Fin.last k) = n := by
      simp [busCount, σ]
    have hcast : ∀ i : Fin k, busCount σ.init i.castSucc = 0 := by
      intro i
      simp [busCount, σ, (Fin.castSucc_ne_last i).symm]
    exact ⟨hlast, fun i => by rw [hcast i]; omega, firstIdx hn,
      by dsimp only [firstIdx]; omega, hcast b0⟩
  rw [← heq, Finset.mem_sdiff] at hmem
  have hA' := hmem.left
  simp only [eventA', Finset.mem_filter, Finset.mem_univ, true_and] at hA'
  have hreass : reassign σ = fun _ => b0 := by
    ext p
    unfold reassign
    simp [σ]
  rw [hreass] at hA'
  have hlone : lonelyCount (fun _ : Fin n => b0) = 0 := by
    unfold lonelyCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    by_cases hi : i = b0
    · subst hi
      have hb : busCount (fun _ : Fin n => b0) b0 = n := by simp [busCount]
      omega
    · simp [busCount, Ne.symm hi]
  omega

private lemma card_eventC_eq {n k m : ℕ} (hn : 2 ≤ n) {j : Fin n} (hj : j.val < m) :
    (eventC n k m j).card = (eventC n k m (firstIdx hn)).card := by
  have hm_pos : 0 < m := by omega
  let sw : Equiv.Perm (Fin n) := Equiv.swap j (firstIdx hn)
  have hsw_lt : ∀ x : Fin n, (sw x).val < m ↔ x.val < m := by
    intro x
    by_cases h1 : x = j
    · subst h1; simp [sw, firstIdx, hj, hm_pos]
    · by_cases h2 : x = firstIdx hn
      · subst h2; simp [sw, firstIdx, hj, hm_pos]
      · simp [sw, Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine Finset.card_bij
    (fun σ _ => ⟨σ.init, σ.targets ∘ sw⟩)
    ?_ ?_ ?_
  · intro σ hσ
    simp only [eventC, eventB', Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    obtain ⟨⟨hlast, hne1, _⟩, h0⟩ := hσ
    refine ⟨⟨hlast, hne1, ?_⟩, ?_⟩
    · refine ⟨firstIdx hn, by dsimp only [firstIdx]; omega, ?_⟩
      simpa [sw, Function.comp] using h0
    · simpa [sw, Function.comp] using h0
  · intro σ₁ _ σ₂ _ heq
    obtain ⟨hinit, htarg⟩ := Config.mk.inj heq
    refine Config.ext hinit (funext fun p => ?_)
    have := congrFun htarg (sw.symm p)
    simpa [Function.comp] using this
  · intro τ hτ
    refine ⟨⟨τ.init, τ.targets ∘ sw⟩, ?_, ?_⟩
    · simp only [eventC, eventB', Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      obtain ⟨⟨hlast, hne1, _⟩, h0⟩ := hτ
      refine ⟨⟨hlast, hne1, ?_⟩, ?_⟩
      · refine ⟨j, hj, ?_⟩
        simpa [sw, Function.comp] using h0
      · simpa [sw, Function.comp] using h0
    · refine Config.ext rfl (funext fun p => ?_)
      simp [sw, Function.comp]

private lemma card_eventB'_le {n k m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n) :
    (eventB' n k m).card ≤ m * (eventC n k m (firstIdx hn)).card := by
  let idxSet := Finset.univ.filter (fun j : Fin n => j.val < m)
  have hcov : eventB' n k m ⊆ idxSet.biUnion (eventC n k m) := by
    intro σ hσ
    have hmem := hσ
    simp only [eventB', Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨_, _, j, hj, h0⟩ := hmem
    rw [Finset.mem_biUnion]
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩,
      Finset.mem_filter.mpr ⟨hσ, h0⟩⟩
  calc
    (eventB' n k m).card
      ≤ (idxSet.biUnion (eventC n k m)).card := Finset.card_le_card hcov
    _ ≤ ∑ j ∈ idxSet, (eventC n k m j).card := Finset.card_biUnion_le
    _ = ∑ _j ∈ idxSet, (eventC n k m (firstIdx hn)).card := by
        refine Finset.sum_congr rfl fun j hj => ?_
        exact card_eventC_eq hn (Finset.mem_filter.mp hj).right
    _ = idxSet.card * (eventC n k m (firstIdx hn)).card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = m * (eventC n k m (firstIdx hn)).card := by
        rw [card_fin_lt hm]

/-- Forward bijection map for `card_eventB_eq`. -/
private def eventCFwd {n k : ℕ} (hn : 2 ≤ n) (x : Σ _ : Config n k, Fin n) : Config n k :=
  ⟨fun q => if x.fst.init q = Fin.last k ∧ q ≠ x.snd then
      (x.fst.targets (firstIdx hn)).castSucc
    else x.fst.init q,
   x.fst.targets⟩

private lemma eventCFwd_mem_eventB {n k m : ℕ} (hn : 2 ≤ n) {σ : Config n k} {p : Fin n}
    (hx : σ ∈ eventC n k m (firstIdx hn) ∧ p ∈ lastBusPassengers σ.init) :
    eventCFwd hn ⟨σ, p⟩ ∈ eventB (k := k) hn m := by
  obtain ⟨hC, hfp⟩ := hx
  simp only [eventC, eventB', Finset.mem_filter, Finset.mem_univ, true_and] at hC
  obtain ⟨⟨hlast, hne1, _⟩, hy0⟩ := hC
  replace hfp : σ.init p = Fin.last k := (Finset.mem_filter.mp hfp).right
  simp only [eventB, Finset.mem_filter, Finset.mem_univ, true_and, eventCFwd]
  refine ⟨?_, ?_, ?_⟩
  · unfold busCount
    rw [Finset.card_eq_one]
    refine ⟨p, ?_⟩
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hq : q = p
    · subst hq; simp [hfp]
    · by_cases hql : σ.init q = Fin.last k
      · simp [hql, hq, Fin.castSucc_ne_last]
      · simp [hql, hq]
  · unfold busCount at hy0 ⊢
    have hempty : ∀ q : Fin n, σ.init q ≠ (σ.targets (firstIdx hn)).castSucc := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hy0
      exact fun q => hy0 (Finset.mem_univ q)
    have hset :
        Finset.univ.filter (fun q : Fin n =>
          (if σ.init q = Fin.last k ∧ q ≠ p then (σ.targets (firstIdx hn)).castSucc else σ.init q) =
            (σ.targets (firstIdx hn)).castSucc) =
        (lastBusPassengers σ.init).erase p := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        lastBusPassengers]
      by_cases hql : σ.init q = Fin.last k
      · by_cases hqp : q = p
        · subst hqp; simp [hql, (Fin.castSucc_ne_last _).symm]
        · simp [hql, hqp]
      · simp [hql, hempty q]
    have hp_mem : p ∈ lastBusPassengers σ.init := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hfp⟩
    rw [hset, Finset.card_erase_of_mem hp_mem, card_lastBusPassengers, hlast]
  · intro i hi
    have hset :
        Finset.univ.filter (fun q : Fin n =>
          (if σ.init q = Fin.last k ∧ q ≠ p then (σ.targets (firstIdx hn)).castSucc else σ.init q) =
            i.castSucc) =
        Finset.univ.filter (fun q : Fin n => σ.init q = i.castSucc) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hql : σ.init q = Fin.last k
      · by_cases hqp : q = p
        · simp [hqp]
        · simp [hql, hqp, Ne.symm hi, (Fin.castSucc_ne_last i).symm]
      · simp [hql]
    unfold busCount
    rw [hset]
    exact hne1 i

private lemma eventCFwd_inj {n k m : ℕ} (hn : 2 ≤ n)
    {x₁ x₂ : Σ _ : Config n k, Fin n}
    (hx₁ : x₁.fst ∈ eventC n k m (firstIdx hn) ∧ x₁.snd ∈ lastBusPassengers x₁.fst.init)
    (hx₂ : x₂.fst ∈ eventC n k m (firstIdx hn) ∧ x₂.snd ∈ lastBusPassengers x₂.fst.init)
    (heq : eventCFwd hn x₁ = eventCFwd hn x₂) : x₁ = x₂ := by
  rcases x₁ with ⟨σ₁, p₁⟩
  rcases x₂ with ⟨σ₂, p₂⟩
  obtain ⟨hC₁, hfp₁⟩ := hx₁
  obtain ⟨hC₂, hfp₂⟩ := hx₂
  have hinit₁ : σ₁.init p₁ = Fin.last k := (Finset.mem_filter.mp hfp₁).right
  have hinit₂ : σ₂.init p₂ = Fin.last k := (Finset.mem_filter.mp hfp₂).right
  have hy0₁ : busCount σ₁.init (σ₁.targets (firstIdx hn)).castSucc = 0 :=
    (Finset.mem_filter.mp hC₁).right
  have hy0₂ : busCount σ₂.init (σ₂.targets (firstIdx hn)).castSucc = 0 :=
    (Finset.mem_filter.mp hC₂).right
  obtain ⟨hf_raw, hy⟩ := Config.mk.inj heq
  have hf : ∀ q : Fin n,
      (if σ₁.init q = Fin.last k ∧ q ≠ p₁ then (σ₁.targets (firstIdx hn)).castSucc
       else σ₁.init q) =
      (if σ₂.init q = Fin.last k ∧ q ≠ p₂ then (σ₂.targets (firstIdx hn)).castSucc
       else σ₂.init q) :=
    fun q => congrFun hf_raw q
  have hp : p₁ = p₂ := by
    have h1 := hf p₁
    simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte, hinit₁] at h1
    by_contra hne
    by_cases h2l : σ₂.init p₁ = Fin.last k
    · simp only [h2l, hne, not_false_eq_true, and_self, ↓reduceIte] at h1
      exact Fin.castSucc_ne_last _ h1.symm
    · simp only [h2l, false_and, ↓reduceIte] at h1
      exact h2l h1.symm
  subst hp
  have hσ1 : σ₁.init = σ₂.init := by
    funext q
    have hq := hf q
    rw [hy] at hq
    have hempty₁ : σ₁.init q ≠ (σ₂.targets (firstIdx hn)).castSucc := by
      rw [hy] at hy0₁
      unfold busCount at hy0₁
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hy0₁
      exact hy0₁ (Finset.mem_univ q)
    have hempty₂ : σ₂.init q ≠ (σ₂.targets (firstIdx hn)).castSucc := by
      unfold busCount at hy0₂
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hy0₂
      exact hy0₂ (Finset.mem_univ q)
    split_ifs at hq with h1 h2 h2
    · rw [h1.left, h2.left]
    · exact False.elim (hempty₂ hq.symm)
    · exact False.elim (hempty₁ hq)
    · exact hq
  have hσ : σ₁ = σ₂ := Config.ext hσ1 hy
  subst hσ
  rfl

private lemma eventCFwd_surj {n k m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) (τ : Config n k)
    (hτ : τ ∈ eventB (k := k) hn m) :
    ∃ x ∈ (eventC n k m (firstIdx hn)).sigma (fun σ => lastBusPassengers σ.init),
      eventCFwd hn x = τ := by
  simp only [eventB, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
  obtain ⟨hlast, hy1, hother⟩ := hτ
  obtain ⟨p, hp_set⟩ := Finset.card_eq_one.mp hlast
  have hp_last : τ.init p = Fin.last k := by
    have : p ∈ Finset.univ.filter (fun q : Fin n => τ.init q = Fin.last k) := by
      rw [hp_set]; exact Finset.mem_singleton_self p
    exact (Finset.mem_filter.mp this).right
  have hp_uniq : ∀ q : Fin n, τ.init q = Fin.last k → q = p := by
    intro q hq
    have : q ∈ Finset.univ.filter (fun x : Fin n => τ.init x = Fin.last k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ q, hq⟩
    rw [hp_set, Finset.mem_singleton] at this
    exact this
  let σ : Config n k :=
    ⟨fun q => if τ.init q = (τ.targets (firstIdx hn)).castSucc then Fin.last k else τ.init q,
     τ.targets⟩
  refine ⟨⟨σ, p⟩, ?_, ?_⟩
  · simp only [Finset.mem_sigma, eventC, eventB', lastBusPassengers,
      Finset.mem_filter, Finset.mem_univ, true_and]
    have hσ_y0 : busCount σ.init (σ.targets (firstIdx hn)).castSucc = 0 := by
      unfold busCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro q _
      simp only [σ]
      split_ifs with hq
      · exact (Fin.castSucc_ne_last _).symm
      · exact hq
    have hσ_last : busCount σ.init (Fin.last k) = m := by
      unfold busCount
      let Y1set :=
        Finset.univ.filter (fun q : Fin n => τ.init q = (τ.targets (firstIdx hn)).castSucc)
      have hset : Finset.univ.filter (fun q : Fin n => σ.init q = Fin.last k) = insert p Y1set := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, σ, Y1set]
        by_cases hq : τ.init q = (τ.targets (firstIdx hn)).castSucc
        · simp [hq]
        · simp only [hq, ↓reduceIte, or_false]
          exact ⟨hp_uniq q, fun h => h ▸ hp_last⟩
      have hp_not_in : p ∉ Y1set := by
        simp only [Y1set, Finset.mem_filter, Finset.mem_univ, true_and, hp_last]
        exact (Fin.castSucc_ne_last _).symm
      rw [hset, Finset.card_insert_of_notMem hp_not_in]
      have : Y1set.card = m - 1 := hy1
      omega
    refine ⟨⟨⟨hσ_last, ?_, firstIdx hn, by dsimp only [firstIdx]; omega, hσ_y0⟩, hσ_y0⟩, ?_⟩
    · intro i
      by_cases hi : i = τ.targets (firstIdx hn)
      · subst hi; rw [hσ_y0]; omega
      · have hset : Finset.univ.filter (fun q : Fin n => σ.init q = i.castSucc) =
            Finset.univ.filter (fun q : Fin n => τ.init q = i.castSucc) := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, σ]
          split_ifs with hq
          · simp [hq, Ne.symm hi, (Fin.castSucc_ne_last i).symm]
          · rfl
        unfold busCount
        rw [hset]
        exact hother i hi
    · simp only [σ, hp_last, (Fin.castSucc_ne_last _).symm, ↓reduceIte]
  · refine Config.ext (funext fun q => ?_) rfl
    simp only [eventCFwd, σ]
    by_cases hq : τ.init q = (τ.targets (firstIdx hn)).castSucc
    · have hqp : q ≠ p := by
        intro h; subst h; rw [hp_last] at hq; exact (Fin.castSucc_ne_last _).symm hq
      simp [hq, hqp]
    · by_cases hql : τ.init q = Fin.last k
      · have hqp := hp_uniq q hql
        subst hqp; simp [hql]
      · simp [hq, hql]

/-- Core bijection of Theorem 1: `|B_m| = m * |C_{m,1}|`. -/
private lemma card_eventB_eq {n k m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m) :
    (eventB (k := k) hn m).card = m * (eventC n k m (firstIdx hn)).card := by
  let sigFin := (eventC n k m (firstIdx hn)).sigma (fun σ => lastBusPassengers σ.init)
  have hsig : sigFin.card = m * (eventC n k m (firstIdx hn)).card := by
    rw [Finset.card_sigma]
    have hconst : ∀ σ ∈ eventC n k m (firstIdx hn), (lastBusPassengers σ.init).card = m := by
      intro σ hσ
      simp only [eventC, eventB', Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact hσ.left.left
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hsig]
  symm
  refine Finset.card_bij (fun x _ => eventCFwd hn x)
    (fun _ hx => eventCFwd_mem_eventB hn (Finset.mem_sigma.mp hx))
    (fun _ hx₁ _ hx₂ heq =>
      eventCFwd_inj hn (Finset.mem_sigma.mp hx₁) (Finset.mem_sigma.mp hx₂) heq)
    (fun τ hτ => by simpa [sigFin] using eventCFwd_surj hn hm τ hτ)

public section

/-- **Theorem 1** (`arXiv:2503.05363v2`, Section 2, Theorem 1):
For every `n ≥ 2` and `k ≥ 1`, the probability of at least one lonely passenger is strictly
greater with `k + 1` buses than with `k` buses: `p_{n,k+1,1} > p_{n,k,1}`. -/
theorem theorem_one {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    lonelyProb n k 1 < lonelyProb n (k + 1) 1 := by
  rw [lonelyProb_lt_iff_card_sdiff hk]
  have hlt :
      (eventA' n k 1 \ eventA n k 1).card <
        ((Finset.Icc 2 n).biUnion (eventB' n k)).card :=
    Finset.card_lt_card (sdiff_ssubset_biUnion_eventB' hn hk)
  have hupper :
      ((Finset.Icc 2 n).biUnion (eventB' n k)).card ≤
        ∑ m ∈ Finset.Icc 2 n, (eventB (k := k) hn m).card := by
    calc
      ((Finset.Icc 2 n).biUnion (eventB' n k)).card
        ≤ ∑ m ∈ Finset.Icc 2 n, (eventB' n k m).card := Finset.card_biUnion_le
      _ ≤ ∑ m ∈ Finset.Icc 2 n, m * (eventC n k m (firstIdx hn)).card := by
          refine Finset.sum_le_sum fun m hm => card_eventB'_le hn (Finset.mem_Icc.mp hm).right
      _ = ∑ m ∈ Finset.Icc 2 n, (eventB (k := k) hn m).card := by
          refine Finset.sum_congr rfl fun m hm =>
            (card_eventB_eq hn (Finset.mem_Icc.mp hm).left).symm
  have hlower :
      ∑ m ∈ Finset.Icc 2 n, (eventB (k := k) hn m).card ≤
        (eventA n k 1 \ eventA' n k 1).card := by
    rw [← Finset.card_biUnion (eventB_pairwiseDisjoint hn)]
    refine Finset.card_le_card ?_
    rw [Finset.biUnion_subset]
    intro m hm
    exact eventB_subset_sdiff hn (Finset.mem_Icc.mp hm).left
  omega

end

end Papers.arxiv_2503_05363

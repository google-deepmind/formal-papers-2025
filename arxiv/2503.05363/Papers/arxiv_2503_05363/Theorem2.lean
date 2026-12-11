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
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Papers.arxiv_2503_05363.Coupling
import Papers.arxiv_2503_05363.Theorem1

/-!
# Theorem 2: Stochastic Dominance for Lonely Passengers

Formalizes Theorem 2 of John Haslegrave's *Lonely passengers: a short proof*
(`arXiv:2503.05363v2`, Section 2):
for every `n ≥ 2` and `k ≥ 1`, `L_n^(k+1) ≻ L_n^(k)`, i.e., `p_{n,k,r} ≤ p_{n,k+1,r}` for all
`r : ℕ` with strict inequality at `r = 1` (by Theorem 1).

Note on the proof of Theorem 2: in the definition of the event `D` in Section 2 of the paper,
condition (iii) states `J(σ) > 1`. When `r - ℓ = 1` and `m ≥ 3`, the constructed configuration `τ`
has `m + ℓ - r = m - 1 ≥ 2` passengers on bus `Y_1` and hence `J(τ) = 1`, while still belonging
to `A_r \ A'_r` (since `X_{Y_1}(τ) = m - 1 ≥ 2` implies `X'_{Y_1}(τ) = m ≥ 3 ≠ 1`). Our definition
of `eventD` allows `J(τ) = 1` in the `initLonelyCount = r - 1` branch, keeping the `D_{m,ℓ}`
pairwise disjoint and contained in `A_r \ A'_r`.
-/

namespace Papers.arxiv_2503_05363

/-- Index set `P = {(m, ℓ) : 2 ≤ m ≤ n, ℓ < r, r - ℓ ≤ m}`. -/
private def indexP (n r : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 2 n ×ˢ Finset.range r).filter fun p => r - p.2 ≤ p.1

private lemma mem_indexP {n r m ℓ : ℕ} :
    (m, ℓ) ∈ indexP n r ↔ 2 ≤ m ∧ m ≤ n ∧ ℓ < r ∧ r - ℓ ≤ m := by
  simp only [indexP, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range,
    and_assoc]

/-- Buses `s ∈ [k]` that initially have `0` passengers and receive exactly `1` reassigned
passenger among the first `m` entries of `σ.targets`. -/
private def gainedBuses {n k : ℕ} (σ : Config n k) (m : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun s : Fin k =>
    busCount σ.init s.castSucc = 0 ∧
    (Finset.univ.filter (fun j : Fin n => j.val < m ∧ σ.targets j = s)).card = 1

/-- Event `D'_{m,ℓ}` from Section 2. -/
private def eventD' (n k r m ℓ : ℕ) : Finset (Config n k) :=
  Finset.univ.filter fun σ =>
    busCount σ.init (Fin.last k) = m ∧
    initLonelyCount σ.init = ℓ ∧
    r - ℓ ≤ (gainedBuses σ m).card ∧
    ((gainedBuses σ m).card = r - ℓ →
      ∀ j : Fin n, j.val < m → busCount σ.init (σ.targets j).castSucc ≠ 1)

/-- Predicate that index `j < m` is the unique index `< m` mapped to an initially empty bus. -/
private def isUniqueEmptyIdx {n k : ℕ} (σ : Config n k) (m : ℕ) (hm : m ≤ n) (j : Fin m) : Prop :=
  let jn : Fin n := ⟨j.val, lt_of_lt_of_le j.isLt hm⟩
  busCount σ.init (σ.targets jn).castSucc = 0 ∧
    ∀ j' : Fin n, j'.val < m → σ.targets j' = σ.targets jn → j'.val = j.val

private instance {n k : ℕ} (σ : Config n k) (m : ℕ) (hm : m ≤ n) (j : Fin m) :
    Decidable (isUniqueEmptyIdx σ m hm j) := by
  unfold isUniqueEmptyIdx
  infer_instance

/-- Event `E_{m,ℓ,S}` from Section 2: `D'_{m,ℓ}` where every `j ∈ S` satisfies
`isUniqueEmptyIdx`. -/
private def eventE (n k r m ℓ : ℕ) (hm : m ≤ n) (S : Finset (Fin m)) : Finset (Config n k) :=
  (eventD' n k r m ℓ).filter fun σ => ∀ j ∈ S, isUniqueEmptyIdx σ m hm j

/-- The initial prefix `{0, ..., t - 1} ⊆ Fin m`. -/
private def initPrefixSet (m t : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m => j.val < t

private lemma card_initPrefixSet {m t : ℕ} (ht : t ≤ m) : (initPrefixSet m t).card = t :=
  card_fin_lt ht

/-- Zero-indexed `J₀(σ)`: least `j < n` with `X_{Y_j} ≠ 1`, or `n` if no such `j` exists. -/
private def firstNonLonely {n k : ℕ} (σ : Config n k) : ℕ :=
  let S := Finset.univ.filter fun j : Fin n => busCount σ.init (σ.targets j).castSucc ≠ 1
  if h : S.Nonempty then (S.min' h).val else n

private lemma firstNonLonely_le {n k : ℕ} (σ : Config n k) : firstNonLonely σ ≤ n := by
  unfold firstNonLonely
  dsimp only
  split_ifs with h
  · exact le_of_lt (Finset.min' _ h).isLt
  · exact le_rfl

private lemma firstNonLonely_spec {n k : ℕ} (σ : Config n k) (h : firstNonLonely σ < n) :
    busCount σ.init (σ.targets ⟨firstNonLonely σ, h⟩).castSucc ≠ 1 := by
  unfold firstNonLonely at h ⊢
  dsimp only at h ⊢
  split_ifs at h with hne
  · have hmem := Finset.min'_mem _ hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    simpa [hne] using hmem
  · omega

private lemma busCount_eq_one_of_lt_firstNonLonely {n k : ℕ} (σ : Config n k) {j : Fin n}
    (hj : j.val < firstNonLonely σ) :
    busCount σ.init (σ.targets j).castSucc = 1 := by
  by_contra hne
  have hmem : j ∈
      Finset.univ.filter (fun i : Fin n => busCount σ.init (σ.targets i).castSucc ≠ 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
  have hnonempty : (Finset.univ.filter
      (fun i : Fin n => busCount σ.init (σ.targets i).castSucc ≠ 1)).Nonempty := ⟨j, hmem⟩
  have hle : (Finset.min' _ hnonempty).val ≤ j.val := Finset.min'_le _ j hmem
  have hdef : firstNonLonely σ = (Finset.min' _ hnonempty).val := by
    unfold firstNonLonely
    simp only [hnonempty, ↓reduceDIte]
  omega

private lemma firstNonLonely_eq_of_min {n k : ℕ} (σ : Config n k) (j₀ : Fin n)
    (hne : busCount σ.init (σ.targets j₀).castSucc ≠ 1)
    (hlt : ∀ j : Fin n, j.val < j₀.val → busCount σ.init (σ.targets j).castSucc = 1) :
    firstNonLonely σ = j₀.val := by
  have hmem : j₀ ∈
      Finset.univ.filter (fun i : Fin n => busCount σ.init (σ.targets i).castSucc ≠ 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hne⟩
  have hnonempty : (Finset.univ.filter
      (fun i : Fin n => busCount σ.init (σ.targets i).castSucc ≠ 1)).Nonempty := ⟨j₀, hmem⟩
  unfold firstNonLonely
  simp only [hnonempty, ↓reduceDIte]
  apply le_antisymm
  · exact Finset.min'_le _ j₀ hmem
  · by_contra hlt'
    push Not at hlt'
    have hmin_mem := Finset.min'_mem _ hnonempty
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmin_mem
    exact hmin_mem (hlt _ hlt')

/-- Event `D_{m,ℓ}` from Section 2 (with the `J₀ = 0` branch included when `initLonelyCount = r - 1`
and `m ≥ 3`). -/
private def eventD (n k r m ℓ : ℕ) : Finset (Config n k) :=
  Finset.univ.filter fun σ =>
    busCount σ.init (Fin.last k) = 1 ∧
    ∃ hJ : firstNonLonely σ < n,
      (∀ j₁ j₂ : Fin n, j₁.val < firstNonLonely σ → j₂.val < firstNonLonely σ →
        σ.targets j₁ = σ.targets j₂ → j₁ = j₂) ∧
      ((initLonelyCount σ.init = r - 1 ∧
          (firstNonLonely σ + 1) + busCount σ.init (σ.targets ⟨firstNonLonely σ, hJ⟩).castSucc = m ∧
          (firstNonLonely σ + 1) + ℓ = r) ∨
        (initLonelyCount σ.init = r ∧
          firstNonLonely σ + 1 = m ∧
          (firstNonLonely σ + 1) + ℓ = r + 1))

private lemma busCount_last_ge_two_of_mem_sdiff {n k r : ℕ} {σ : Config n k}
    (hσ : σ ∈ eventA' n k r \ eventA n k r) :
    2 ≤ busCount σ.init (Fin.last k) := by
  rw [Finset.mem_sdiff] at hσ
  simp only [eventA', eventA, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hσ
  obtain ⟨hge, hlt⟩ := hσ
  set m := busCount σ.init (Fin.last k)
  by_contra hm_lt2
  rcases show m = 0 ∨ m = 1 by omega with hm0 | hm1
  · have hreass_eq : ∀ i : Fin k, busCount (reassign σ) i = busCount σ.init i.castSucc := by
      intro i
      rw [busCount_reassign]
      have : Finset.univ.filter (fun j : Fin n => j.val < m ∧ σ.targets j = i) = ∅ := by
        ext j; simp [hm0]
      rw [this, Finset.card_empty, add_zero]
    have hlone_eq : lonelyCount (reassign σ) = lonelyCount σ.init := by
      rw [lonelyCount_succ]
      simp only [show busCount σ.init (Fin.last k) ≠ 1 by omega, ↓reduceIte, add_zero]
      unfold lonelyCount initLonelyCount
      congr 1; ext i; simp [hreass_eq i]
    omega
  · have hn_pos : 0 < n := by
      have := lonelyCount_le_passengers (reassign σ)
      omega
    let j0 : Fin n := ⟨0, hn_pos⟩
    have hreass_le : lonelyCount (reassign σ) ≤ initLonelyCount σ.init + 1 := by
      have hsub : Finset.univ.filter (fun i : Fin k => busCount (reassign σ) i = 1) ⊆
          insert (σ.targets j0)
            (Finset.univ.filter (fun i : Fin k => busCount σ.init i.castSucc = 1)) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        by_cases heq : i = σ.targets j0
        · rw [heq]; exact Finset.mem_insert_self _ _
        · apply Finset.mem_insert_of_mem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [busCount_reassign_of_last_eq_one hn_pos σ hm1 i] at hi
          dsimp only [j0] at heq
          simp only [heq, ↓reduceIte, add_zero] at hi
          exact hi
      calc
        lonelyCount (reassign σ)
          ≤ (insert (σ.targets j0) (Finset.univ.filter
              (fun i : Fin k => busCount σ.init i.castSucc = 1))).card := Finset.card_le_card hsub
        _ ≤ initLonelyCount σ.init + 1 := Finset.card_insert_le _ _
    have hlone_init : lonelyCount σ.init = initLonelyCount σ.init + 1 := by
      rw [lonelyCount_succ]
      split_ifs with h
      · rfl
      · exact absurd hm1 h
    omega

private lemma lonelyCount_balance_of_sdiff {n k : ℕ} (σ : Config n k) (m : ℕ)
    (hm : busCount σ.init (Fin.last k) = m) :
    let L := Finset.univ.filter fun i : Fin k =>
      busCount σ.init i.castSucc = 1 ∧ busCount (reassign σ) i ≠ 1
    lonelyCount (reassign σ) + L.card = initLonelyCount σ.init + (gainedBuses σ m).card := by
  intro L
  have hG_eq : gainedBuses σ m = Finset.univ.filter fun s : Fin k =>
      busCount σ.init s.castSucc = 0 ∧ busCount (reassign σ) s = 1 := by
    ext s
    simp only [gainedBuses, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [busCount_reassign, hm]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
  let S_old := Finset.univ.filter fun i : Fin k => busCount σ.init i.castSucc = 1
  let S_new := Finset.univ.filter fun i : Fin k => busCount (reassign σ) i = 1
  have hL_eq : L = S_old \ S_new := by ext i; simp [L, S_old, S_new]
  have hG_sdiff : gainedBuses σ m = S_new \ S_old := by
    rw [hG_eq]
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, S_new, S_old]
    rw [busCount_reassign]
    constructor
    · rintro ⟨h0, h1⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, hne1⟩; exact ⟨by omega, h1⟩
  rw [hL_eq, hG_sdiff]
  unfold lonelyCount initLonelyCount
  have h1 := Finset.card_sdiff_add_card_inter S_old S_new
  have h2 := Finset.card_sdiff_add_card_inter S_new S_old
  rw [Finset.inter_comm] at h2
  dsimp only [S_old, S_new] at h1 h2 ⊢
  omega

private lemma sdiff_subset_biUnion_eventD' {n k r : ℕ} (_hr : 2 ≤ r) :
    eventA' n k r \ eventA n k r ⊆ (indexP n r).biUnion fun p => eventD' n k r p.1 p.2 := by
  intro σ hσ
  have hm_ge2 : 2 ≤ busCount σ.init (Fin.last k) := busCount_last_ge_two_of_mem_sdiff hσ
  rw [Finset.mem_sdiff] at hσ
  simp only [eventA', eventA, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hσ
  obtain ⟨hge, hlt⟩ := hσ
  set m := busCount σ.init (Fin.last k)
  set ℓ := initLonelyCount σ.init
  have hm_le : m ≤ n := by
    simpa [m, busCount] using
      Finset.card_le_univ (Finset.univ.filter (fun p : Fin n => σ.init p = Fin.last k))
  have hl_lt : ℓ < r := by
    have : lonelyCount σ.init = ℓ := by
      rw [lonelyCount_succ]
      simp only [show busCount σ.init (Fin.last k) ≠ 1 by omega, ↓reduceIte, add_zero]
      rfl
    omega
  let L := Finset.univ.filter fun i : Fin k =>
    busCount σ.init i.castSucc = 1 ∧ busCount (reassign σ) i ≠ 1
  have hbal : lonelyCount (reassign σ) + L.card = ℓ + (gainedBuses σ m).card :=
    lonelyCount_balance_of_sdiff σ m rfl
  have hG_ge : r - ℓ ≤ (gainedBuses σ m).card := by omega
  have hG_le_m : (gainedBuses σ m).card ≤ m := by
    let idxM := Finset.univ.filter fun j : Fin n => j.val < m
    have hsub : gainedBuses σ m ⊆ idxM.image σ.targets := by
      intro s hs
      simp only [gainedBuses, Finset.mem_filter, Finset.mem_univ, true_and] at hs
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hs.right]; decide)
      obtain ⟨hj_lt, hj_eq⟩ := (Finset.mem_filter.mp hj).right
      exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_lt⟩, hj_eq⟩
    calc
      (gainedBuses σ m).card ≤ (idxM.image σ.targets).card := Finset.card_le_card hsub
      _ ≤ idxM.card := Finset.card_image_le
      _ = m := card_fin_lt hm_le
  rw [Finset.mem_biUnion]
  refine ⟨(m, ℓ), mem_indexP.mpr ⟨hm_ge2, hm_le, hl_lt, le_trans hG_ge hG_le_m⟩, ?_⟩
  simp only [eventD', Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨rfl, rfl, hG_ge, ?_⟩
  intro hGeq j hj h1
  have hL0 : L.card = 0 := by omega
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hL0
  have hnotL := hL0 (Finset.mem_univ (σ.targets j))
  push Not at hnotL
  have hreass1 : busCount (reassign σ) (σ.targets j) = 1 := hnotL h1
  rw [busCount_reassign, h1] at hreass1
  let cnt := (Finset.univ.filter (fun j' : Fin n => j'.val < m ∧ σ.targets j' = σ.targets j)).card
  have hpos : 0 < cnt :=
    Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, rfl⟩⟩
  have hsum1 : 1 + cnt = 1 := hreass1
  omega

/-- Extends a permutation `πm` of `Fin m` to a permutation of `Fin n` (fixing indices `≥ m`). -/
private def extendPermFin {m n : ℕ} (hm : m ≤ n) (πm : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin n) where
  toFun j := if hj : j.val < m then ⟨(πm ⟨j.val, hj⟩).val, lt_of_lt_of_le (πm _).isLt hm⟩ else j
  invFun j :=
    if hj : j.val < m then ⟨(πm.symm ⟨j.val, hj⟩).val, lt_of_lt_of_le (πm.symm _).isLt hm⟩ else j
  left_inv j := by
    by_cases hj : j.val < m
    · simp only [hj, ↓reduceDIte, Fin.ext_iff]
      simp only [(πm ⟨j.val, hj⟩).isLt, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    · simp [hj]
  right_inv j := by
    by_cases hj : j.val < m
    · simp only [hj, ↓reduceDIte, Fin.ext_iff]
      simp only [(πm.symm ⟨j.val, hj⟩).isLt, ↓reduceDIte, Fin.eta, Equiv.apply_symm_apply]
    · simp [hj]

private lemma extendPermFin_lt {m n : ℕ} (hm : m ≤ n) (πm : Equiv.Perm (Fin m)) (j : Fin n) :
    (extendPermFin hm πm j).val < m ↔ j.val < m := by
  by_cases hj : j.val < m
  · simp only [extendPermFin, Equiv.coe_fn_mk, hj, ↓reduceDIte]
    exact iff_of_true (πm ⟨j.val, hj⟩).isLt trivial
  · simp [extendPermFin, hj]

private lemma extendPermFin_symm_eq {m n : ℕ} (hm : m ≤ n) (πm : Equiv.Perm (Fin m)) :
    (extendPermFin hm πm).symm = extendPermFin hm πm.symm := rfl

private lemma isUniqueEmptyIdx_comp_perm {n k m : ℕ} (hm : m ≤ n)
    (πm : Equiv.Perm (Fin m)) (σ : Config n k) (j : Fin m)
    (h : isUniqueEmptyIdx σ m hm (πm j)) :
    isUniqueEmptyIdx ⟨σ.init, σ.targets ∘ extendPermFin hm πm⟩ m hm j := by
  obtain ⟨h0, huniq⟩ := h
  have hval : extendPermFin hm πm ⟨j.val, lt_of_lt_of_le j.isLt hm⟩ =
      ⟨(πm j).val, lt_of_lt_of_le (πm j).isLt hm⟩ := by
    simp [extendPermFin, j.isLt]
  refine ⟨by simpa [Function.comp, hval] using h0, fun j' hj' hjeq => ?_⟩
  have hjeq' : σ.targets (extendPermFin hm πm j') =
      σ.targets ⟨(πm j).val, lt_of_lt_of_le (πm j).isLt hm⟩ := by
    simpa [Function.comp, hval] using hjeq
  have hveq : (extendPermFin hm πm j').val = (πm j).val :=
    huniq (extendPermFin hm πm j') ((extendPermFin_lt hm πm j').mpr hj') hjeq'
  have hfin : πm ⟨j'.val, hj'⟩ = πm j := Fin.ext (by simpa [extendPermFin, hj'] using hveq)
  exact congrArg Fin.val (πm.injective hfin)

private lemma card_eventE_eq {n k r m ℓ : ℕ} (hm : m ≤ n) {S : Finset (Fin m)}
    (hS : S.card = r - ℓ) (ht : r - ℓ ≤ m) :
    (eventE n k r m ℓ hm S).card =
      (eventE n k r m ℓ hm (initPrefixSet m (r - ℓ))).card := by
  set P₀ := initPrefixSet m (r - ℓ)
  have hP₀ : P₀.card = r - ℓ := card_initPrefixSet ht
  have heq_in : Fintype.card {x : Fin m // x ∈ P₀} = Fintype.card {x : Fin m // x ∈ S} := by
    simp [Fintype.card_coe, hP₀, hS]
  have heq_out : Fintype.card {x : Fin m // x ∉ P₀} = Fintype.card {x : Fin m // x ∉ S} := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hP₀, hS]
  let e_in : {x : Fin m // x ∈ P₀} ≃ {x : Fin m // x ∈ S} := Fintype.equivOfCardEq heq_in
  let e_out : {x : Fin m // x ∉ P₀} ≃ {x : Fin m // x ∉ S} := Fintype.equivOfCardEq heq_out
  let πm : Equiv.Perm (Fin m) :=
    (Equiv.sumCompl (· ∈ P₀)).symm.trans
      ((Equiv.sumCongr e_in e_out).trans (Equiv.sumCompl (· ∈ S)))
  have hπm_mem : ∀ j : Fin m, πm j ∈ S ↔ j ∈ P₀ := by
    intro j
    by_cases hj : j ∈ P₀
    · have : πm j = (e_in ⟨j, hj⟩).val := by simp [πm, hj]
      rw [this]
      exact iff_of_true (e_in ⟨j, hj⟩).property hj
    · have : πm j = (e_out ⟨j, hj⟩).val := by simp [πm, hj]
      rw [this]
      exact iff_of_false (e_out ⟨j, hj⟩).property hj
  let πn := extendPermFin hm πm
  have hcnt_eq : ∀ (σ : Config n k) (s : Fin k),
      (Finset.univ.filter (fun j : Fin n => j.val < m ∧ (σ.targets ∘ πn) j = s)).card =
        (Finset.univ.filter (fun j : Fin n => j.val < m ∧ σ.targets j = s)).card := by
    intro σ s
    refine Finset.card_bij (fun j _ => πn j) ?_ (fun _ _ _ _ h => πn.injective h) ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp] at hj ⊢
      exact ⟨(extendPermFin_lt hm πm j).mpr hj.left, hj.right⟩
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨πn.symm j, ?_, πn.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp,
        πn.apply_symm_apply]
      rw [extendPermFin_symm_eq]
      exact ⟨(extendPermFin_lt hm πm.symm j).mpr hj.left, hj.right⟩
  have hgained_eq : ∀ σ : Config n k,
      gainedBuses ⟨σ.init, σ.targets ∘ πn⟩ m = gainedBuses σ m := by
    intro σ; ext s
    simp only [gainedBuses, Finset.mem_filter, Finset.mem_univ, true_and, hcnt_eq]
  have hD'_iff : ∀ σ : Config n k,
      ⟨σ.init, σ.targets ∘ πn⟩ ∈ eventD' n k r m ℓ ↔ σ ∈ eventD' n k r m ℓ := by
    intro σ
    simp only [eventD', Finset.mem_filter, Finset.mem_univ, true_and, hgained_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, h3, fun hg j hj => ?_⟩
      have hj' : (πn.symm j).val < m := by
        rw [extendPermFin_symm_eq]; exact (extendPermFin_lt hm πm.symm j).mpr hj
      simpa [Function.comp] using h4 hg (πn.symm j) hj'
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, h3, fun hg j hj => h4 hg (πn j) ((extendPermFin_lt hm πm j).mpr hj)⟩
  refine Finset.card_bij (fun σ _ => ⟨σ.init, σ.targets ∘ πn⟩) ?_ ?_ ?_
  · intro σ hσ
    simp only [eventE, Finset.mem_filter] at hσ ⊢
    obtain ⟨hD', huniq⟩ := hσ
    exact ⟨(hD'_iff σ).mpr hD', fun j hj =>
      isUniqueEmptyIdx_comp_perm hm πm σ j (huniq (πm j) ((hπm_mem j).mpr hj))⟩
  · intro σ₁ _ σ₂ _ h
    obtain ⟨h1, h2⟩ := Config.mk.inj h
    refine Config.ext h1 (funext fun p => ?_)
    simpa [Function.comp] using congrFun h2 (πn.symm p)
  · intro τ hτ
    refine ⟨⟨τ.init, τ.targets ∘ πn.symm⟩, ?_, ?_⟩
    · have hback : (⟨τ.init, (τ.targets ∘ πn.symm) ∘ πn⟩ : Config n k) = τ := by
        refine Config.ext rfl (funext fun p => by simp [Function.comp])
      simp only [eventE, Finset.mem_filter] at hτ ⊢
      obtain ⟨hD', huniq⟩ := hτ
      refine ⟨(hD'_iff _).mp (hback.symm ▸ hD'), fun j hj => ?_⟩
      have hjP₀ : πm.symm j ∈ P₀ := (hπm_mem (πm.symm j)).mp (by simpa using hj)
      rw [extendPermFin_symm_eq]
      exact isUniqueEmptyIdx_comp_perm hm πm.symm τ j (huniq (πm.symm j) hjP₀)
    · exact Config.ext rfl (funext fun p => by simp [Function.comp])

private lemma eventD'_subset_biUnion_eventE {n k r m ℓ : ℕ} (hm_le : m ≤ n) (_ht_le : r - ℓ ≤ m) :
    eventD' n k r m ℓ ⊆
      (Finset.powersetCard (r - ℓ) (Finset.univ : Finset (Fin m))).biUnion
        (eventE n k r m ℓ hm_le) := by
  intro σ hσ
  have hmem := hσ
  simp only [eventD', Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  obtain ⟨_, _, hGge, _⟩ := hmem
  obtain ⟨G₀, hG₀_sub, hG₀_card⟩ := Finset.exists_subset_card_eq hGge
  let idxOf : (s : Fin k) → s ∈ G₀ → Fin m := fun s hs =>
    have hsG : s ∈ gainedBuses σ m := hG₀_sub hs
    have hcard1 : (Finset.univ.filter (fun j : Fin n => j.val < m ∧ σ.targets j = s)).card = 1 :=
      (Finset.mem_filter.mp hsG).right.right
    have hne : (Finset.univ.filter (fun j : Fin n => j.val < m ∧ σ.targets j = s)).Nonempty :=
      Finset.card_pos.mp (by omega)
    let j := Finset.min' _ hne
    ⟨j.val, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).right.left⟩
  have hidx_val : ∀ (s : Fin k) (hs : s ∈ G₀),
      σ.targets ⟨(idxOf s hs).val, lt_of_lt_of_le (idxOf s hs).isLt hm_le⟩ = s := by
    intro s hs
    have hcard1 := (Finset.mem_filter.mp (hG₀_sub hs)).right.right
    have hne : (Finset.univ.filter (fun j : Fin n => j.val < m ∧ σ.targets j = s)).Nonempty :=
      Finset.card_pos.mp (by omega)
    exact (Finset.mem_filter.mp (Finset.min'_mem _ hne)).right.right
  let S : Finset (Fin m) := G₀.attach.image (fun x => idxOf x.val x.property)
  have hS_card : S.card = r - ℓ := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, hG₀_card]
    · intro x₁ x₂ heq
      ext
      have hfin : (⟨(idxOf x₁.val x₁.property).val,
          lt_of_lt_of_le (idxOf x₁.val x₁.property).isLt hm_le⟩ : Fin n) =
          ⟨(idxOf x₂.val x₂.property).val,
          lt_of_lt_of_le (idxOf x₂.val x₂.property).isLt hm_le⟩ :=
        Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)
      rw [← hidx_val x₁.val x₁.property, ← hidx_val x₂.val x₂.property, hfin]
  rw [Finset.mem_biUnion]
  refine ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS_card⟩, ?_⟩
  simp only [eventE, Finset.mem_filter]
  refine ⟨hσ, ?_⟩
  intro j hj
  obtain ⟨⟨s, hs⟩, _, rfl⟩ := Finset.mem_image.mp hj
  have hsG : s ∈ gainedBuses σ m := hG₀_sub hs
  simp only [gainedBuses, Finset.mem_filter, Finset.mem_univ, true_and] at hsG
  have hval := hidx_val s hs
  refine ⟨by rw [hval]; exact hsG.left, fun j' hj' hjeq => ?_⟩
  rw [hval] at hjeq
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hsG.right
  have hmem1 : j' ∈ Finset.univ.filter (fun x : Fin n => x.val < m ∧ σ.targets x = s) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj', hjeq⟩
  have hmem2 : (⟨(idxOf s hs).val, lt_of_lt_of_le (idxOf s hs).isLt hm_le⟩ : Fin n) ∈
      Finset.univ.filter (fun x : Fin n => x.val < m ∧ σ.targets x = s) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (idxOf s hs).isLt, hval⟩
  rw [ha, Finset.mem_singleton] at hmem1 hmem2
  exact congrArg Fin.val (hmem1.trans hmem2.symm)

private lemma card_eventD'_le {n k r m ℓ : ℕ} (hp : (m, ℓ) ∈ indexP n r) :
    (eventD' n k r m ℓ).card ≤
      m.choose (r - ℓ) *
        (eventE n k r m ℓ (mem_indexP.mp hp).right.left (initPrefixSet m (r - ℓ))).card := by
  obtain ⟨_, hm_le, _, ht_le⟩ := mem_indexP.mp hp
  let subsets := Finset.powersetCard (r - ℓ) (Finset.univ : Finset (Fin m))
  calc
    (eventD' n k r m ℓ).card
      ≤ (subsets.biUnion (eventE n k r m ℓ hm_le)).card :=
        Finset.card_le_card (eventD'_subset_biUnion_eventE hm_le ht_le)
    _ ≤ ∑ S ∈ subsets, (eventE n k r m ℓ hm_le S).card := Finset.card_biUnion_le
    _ = ∑ _S ∈ subsets, (eventE n k r m ℓ hm_le (initPrefixSet m (r - ℓ))).card := by
        refine Finset.sum_congr rfl fun S hS => ?_
        exact card_eventE_eq hm_le (Finset.mem_powersetCard.mp hS).right ht_le
    _ = subsets.card * (eventE n k r m ℓ hm_le (initPrefixSet m (r - ℓ))).card := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = m.choose (r - ℓ) * (eventE n k r m ℓ hm_le (initPrefixSet m (r - ℓ))).card := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma eventD_subset_sdiff {n k r m ℓ : ℕ} (hr : 2 ≤ r) (hp : (m, ℓ) ∈ indexP n r) :
    eventD n k r m ℓ ⊆ eventA n k r \ eventA' n k r := by
  obtain ⟨hm_ge2, _, _, _⟩ := mem_indexP.mp hp
  intro σ hσ
  simp only [eventD, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  obtain ⟨hlast, hJ, _, hbranch⟩ := hσ
  have hn_pos : 0 < n := by omega
  let j0 : Fin n := ⟨0, hn_pos⟩
  rw [Finset.mem_sdiff]
  constructor
  · simp only [eventA, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [lonelyCount_succ, hlast]
    simp only [↓reduceIte]
    rcases hbranch with ⟨hinit, _, _⟩ | ⟨hinit, _, _⟩ <;> omega
  · simp only [eventA', Finset.mem_filter, Finset.mem_univ, true_and, not_le]
    have hsub_erase :
        Finset.univ.filter (fun i : Fin k => busCount (reassign σ) i = 1) ⊆
          (Finset.univ.filter (fun i : Fin k => busCount σ.init i.castSucc = 1)).erase
            (σ.targets j0) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [busCount_reassign_of_last_eq_one hn_pos σ hlast i] at hi
      by_cases heq : i = σ.targets j0
      · subst heq
        dsimp only [j0] at hi
        simp only [↓reduceIte] at hi
        have hzero : busCount σ.init (σ.targets j0).castSucc = 0 := by dsimp only [j0]; omega
        exfalso
        rcases hbranch with ⟨_, hsum, _⟩ | ⟨_, hJeq, _⟩
        · by_cases hJ0 : firstNonLonely σ = 0
          · have hfin : (⟨firstNonLonely σ, hJ⟩ : Fin n) = j0 := Fin.ext (by simp [j0, hJ0])
            rw [hfin, hzero, hJ0] at hsum
            omega
          · have := busCount_eq_one_of_lt_firstNonLonely σ (j := j0) (by dsimp only [j0]; omega)
            omega
        · have := busCount_eq_one_of_lt_firstNonLonely σ (j := j0) (by dsimp only [j0]; omega)
          omega
      · dsimp only [j0] at heq
        simp only [heq, ↓reduceIte, add_zero] at hi
        exact Finset.mem_erase.mpr ⟨heq, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    rcases hbranch with ⟨hinit, _, _⟩ | ⟨hinit, hJeq, _⟩
    · calc
        lonelyCount (reassign σ)
          ≤ ((Finset.univ.filter
              (fun i : Fin k => busCount σ.init i.castSucc = 1)).erase (σ.targets j0)).card :=
            Finset.card_le_card hsub_erase
        _ ≤ (Finset.univ.filter (fun i : Fin k => busCount σ.init i.castSucc = 1)).card :=
            Finset.card_erase_le
        _ = r - 1 := hinit
        _ < r := by omega
    · have hj0_one : busCount σ.init (σ.targets j0).castSucc = 1 :=
        busCount_eq_one_of_lt_firstNonLonely σ (j := j0) (by dsimp only [j0]; omega)
      have hmem :
          σ.targets j0 ∈
            Finset.univ.filter (fun i : Fin k => busCount σ.init i.castSucc = 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0_one⟩
      calc
        lonelyCount (reassign σ)
          ≤ ((Finset.univ.filter
              (fun i : Fin k => busCount σ.init i.castSucc = 1)).erase (σ.targets j0)).card :=
            Finset.card_le_card hsub_erase
        _ = (Finset.univ.filter (fun i : Fin k => busCount σ.init i.castSucc = 1)).card - 1 :=
            Finset.card_erase_of_mem hmem
        _ = r - 1 := by unfold initLonelyCount at hinit; rw [hinit]
        _ < r := by omega

private lemma eventD_pairwiseDisjoint {n k r : ℕ} (_hr : 2 ≤ r) :
    (indexP n r : Set (ℕ × ℕ)).PairwiseDisjoint fun p => eventD n k r p.1 p.2 := by
  rintro ⟨m₁, ℓ₁⟩ _ ⟨m₂, ℓ₂⟩ _ hne
  simp only [Function.onFun, Finset.disjoint_left]
  intro σ h₁ h₂
  simp only [eventD, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
  obtain ⟨_, hJ₁, _, hb₁⟩ := h₁
  obtain ⟨_, hJ₂, _, hb₂⟩ := h₂
  rcases hb₁ with ⟨hi₁, hm₁, hl₁⟩ | ⟨hi₁, hm₁, hl₁⟩
  · rcases hb₂ with ⟨hi₂, hm₂, hl₂⟩ | ⟨hi₂, _, _⟩
    · exact hne (Prod.ext (hm₁.symm.trans hm₂) (by omega))
    · omega
  · rcases hb₂ with ⟨hi₂, _, _⟩ | ⟨hi₂, hm₂, hl₂⟩
    · omega
    · exact hne (Prod.ext (hm₁.symm.trans hm₂) (by omega))

/-- Valid injective `t`-tuples of passengers from `lastBusPassengers σ.init`. -/
private def validTuples {n k : ℕ} (t : ℕ) (σ : Config n k) : Finset (Fin t → Fin n) :=
  Finset.univ.filter fun u : Fin t → Fin n =>
    Function.Injective u ∧ ∀ i : Fin t, u i ∈ lastBusPassengers σ.init

private lemma card_validTuples {n k t m : ℕ} (σ : Config n k)
    (hlast : busCount σ.init (Fin.last k) = m) :
    (validTuples t σ).card = m.descFactorial t := by
  have hcard_emb : Fintype.card (Fin t ↪ {p : Fin n // p ∈ lastBusPassengers σ.init}) =
      m.descFactorial t := by
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe,
      card_lastBusPassengers, hlast]
  rw [← hcard_emb, ← Finset.card_univ]
  refine Finset.card_bij
    (fun u hu =>
      ⟨fun i => ⟨u i, (Finset.mem_filter.mp hu).right.right i⟩,
       fun i₁ i₂ h => (Finset.mem_filter.mp hu).right.left (congrArg Subtype.val h)⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun u₁ _ u₂ _ h => funext fun i => congrArg (fun e => (e i).val) h)
    (fun e _ => ⟨fun i => (e i).val,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i₁ i₂ h => e.injective (Subtype.ext h), fun i => (e i).property⟩,
      by ext i; rfl⟩)

/-- Forward move map for `descFactorial_mul_card_eventE_le`:
leaves `u 0` on `Fin.last k`, moves `u (j + 1)` to `σ.targets j` for `j < t - 1`,
and moves all remaining passengers of `lastBusPassengers σ.init` to `σ.targets (t - 1)`. -/
private noncomputable def moveFun {n k t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    (σ : Config n k) (u : Fin t → Fin n) : Fin n → Fin (k + 1) :=
  fun p =>
    if _hlast : σ.init p = Fin.last k then
      if _h0 : p = u ⟨0, ht⟩ then
        Fin.last k
      else if hex : ∃ i : Fin t, 0 < i.val ∧ u i = p then
        let i := Classical.choose hex
        (σ.targets ⟨i.val - 1, by have := i.isLt; omega⟩).castSucc
      else
        (σ.targets ⟨t - 1, by omega⟩).castSucc
    else
      σ.init p

private structure EventEProps {n k r m ℓ t : ℕ} (σ : Config n k) : Prop where
  last_eq : busCount σ.init (Fin.last k) = m
  init_eq : initLonelyCount σ.init = ℓ
  gained_ge : r - ℓ ≤ (gainedBuses σ m).card
  gained_eq_imp : (gainedBuses σ m).card = r - ℓ →
    ∀ j : Fin n, j.val < m → busCount σ.init (σ.targets j).castSucc ≠ 1
  pref_uniq : ∀ j : Fin n, j.val < t →
    busCount σ.init (σ.targets j).castSucc = 0 ∧
    ∀ j' : Fin n, j'.val < m → σ.targets j' = σ.targets j → j' = j

private lemma eventE_prefix_props {n k r m ℓ t : ℕ} (hm : m ≤ n) (ht : t ≤ m)
    {σ : Config n k} (hσ : σ ∈ eventE n k r m ℓ hm (initPrefixSet m t)) :
    EventEProps (r := r) (m := m) (ℓ := ℓ) (t := t) σ := by
  simp only [eventE, eventD', Finset.mem_filter, Finset.mem_univ, true_and] at hσ
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hσ
  refine ⟨h1, h2, h3, h4, fun j hj => ?_⟩
  have hj_mem : (⟨j.val, lt_of_lt_of_le hj ht⟩ : Fin m) ∈ initPrefixSet m t :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  obtain ⟨h0, huniq⟩ := h5 ⟨j.val, lt_of_lt_of_le hj ht⟩ hj_mem
  exact ⟨h0, fun j' hj' hjeq => Fin.ext (huniq j' hj' hjeq)⟩

private lemma moveFun_u_eq {n k t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    {σ : Config n k} {u : Fin t → Fin n}
    (hinj : Function.Injective u) (hu_last : ∀ i : Fin t, σ.init (u i) = Fin.last k)
    (i : Fin t) (hi : 0 < i.val) :
    moveFun ht htn σ u (u i) =
      (σ.targets ⟨i.val - 1, by have := i.isLt; omega⟩).castSucc := by
  unfold moveFun
  have hne0 : u i ≠ u ⟨0, ht⟩ := fun h => by
    have hv : i.val = 0 := congrArg Fin.val (hinj h)
    omega
  have hex : ∃ i' : Fin t, 0 < i'.val ∧ u i' = u i := ⟨i, hi, rfl⟩
  simp only [hu_last i, hne0, hex, ↓reduceDIte]
  have hch : Classical.choose hex = i := hinj (Classical.choose_spec hex).right
  congr 1
  exact congrArg σ.targets (Fin.ext (by simp [hch]))

private lemma moveFun_busCounts {n k r m ℓ t : ℕ} (hm : m ≤ n) (ht : 1 ≤ t) (htm : t ≤ m)
    (htn : t ≤ n) {σ : Config n k} {u : Fin t → Fin n}
    (hσ : σ ∈ eventE n k r m ℓ hm (initPrefixSet m t)) (hu : u ∈ validTuples t σ) :
    let τ : Config n k := ⟨moveFun ht htn σ u, σ.targets⟩
    let jLast : Fin n := ⟨t - 1, by omega⟩
    busCount τ.init (Fin.last k) = 1 ∧
    (∀ j : Fin n, j.val < t - 1 → busCount τ.init (σ.targets j).castSucc = 1) ∧
    busCount τ.init (σ.targets jLast).castSucc = m - t ∧
    (∀ i : Fin k, (∀ j : Fin n, j.val < t → i ≠ σ.targets j) →
      busCount τ.init i.castSucc = busCount σ.init i.castSucc) := by
  intro τ jLast
  have hjLast_val : jLast.val = t - 1 := rfl
  obtain ⟨hlast, _, _, _, hpref⟩ := eventE_prefix_props hm htm hσ
  obtain ⟨hinj, hmem_last⟩ := (Finset.mem_filter.mp hu).right
  have hu_last : ∀ i : Fin t, σ.init (u i) = Fin.last k :=
    fun i => (Finset.mem_filter.mp (hmem_last i)).right
  have hσ_empty : ∀ j : Fin n, j.val < t → ∀ p : Fin n, σ.init p ≠ (σ.targets j).castSucc := by
    intro j hj p
    have h0 := (hpref j hj).left
    unfold busCount at h0
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
    exact h0 (Finset.mem_univ p)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold busCount
    rw [Finset.card_eq_one]
    refine ⟨u ⟨0, ht⟩, ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, τ]
    constructor
    · intro hp
      unfold moveFun at hp
      by_cases hpl : σ.init p = Fin.last k
      · simp only [hpl, ↓reduceDIte] at hp
        by_cases hp0 : p = u ⟨0, ht⟩
        · exact hp0
        · simp only [hp0, ↓reduceDIte] at hp
          split_ifs at hp <;> exact False.elim (Fin.castSucc_ne_last _ hp)
      · simp only [hpl, ↓reduceDIte] at hp
    · rintro rfl
      unfold moveFun
      simp only [hu_last ⟨0, ht⟩, ↓reduceDIte]
  · intro j hj
    let ij : Fin t := ⟨j.val + 1, by omega⟩
    unfold busCount
    rw [Finset.card_eq_one]
    refine ⟨u ij, ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, τ]
    constructor
    · intro hp
      unfold moveFun at hp
      by_cases hpl : σ.init p = Fin.last k
      · simp only [hpl, ↓reduceDIte] at hp
        by_cases hp0 : p = u ⟨0, ht⟩
        · simp only [hp0, ↓reduceDIte] at hp
          exact False.elim ((Fin.castSucc_ne_last _).symm hp)
        · simp only [hp0, ↓reduceDIte] at hp
          by_cases hex : ∃ i : Fin t, 0 < i.val ∧ u i = p
          · simp only [hex, ↓reduceDIte] at hp
            have hclt : (Classical.choose hex).val < t := (Classical.choose hex).isLt
            have hy_eq : σ.targets ⟨(Classical.choose hex).val - 1, by omega⟩ = σ.targets j :=
              Fin.castSucc_inj.mp hp
            have hidx_eq : (⟨(Classical.choose hex).val - 1, by omega⟩ : Fin n) = j :=
              (hpref j (by omega)).right _ (by dsimp only; omega) hy_eq
            have hci : Classical.choose hex = ij := by
              ext
              have hpos := (Classical.choose_spec hex).left
              have hveq : (Classical.choose hex).val - 1 = j.val := congrArg Fin.val hidx_eq
              dsimp only [ij]; omega
            rw [← (Classical.choose_spec hex).right, hci]
          · simp only [hex, ↓reduceDIte] at hp
            have hy_eq : σ.targets ⟨t - 1, by omega⟩ = σ.targets j := Fin.castSucc_inj.mp hp
            have hidx_eq :=
              (hpref j (by omega)).right ⟨t - 1, by omega⟩ (by dsimp only; omega) hy_eq
            have : t - 1 = j.val := congrArg Fin.val hidx_eq
            omega
      · simp only [hpl, ↓reduceDIte] at hp
        exact False.elim (hσ_empty j (by omega) p hp)
    · rintro rfl
      have := moveFun_u_eq ht htn hinj hu_last ij (by dsimp only [ij]; omega)
      simpa [ij] using this
  · unfold busCount
    let imgU := Finset.univ.image u
    have hset :
        Finset.univ.filter (fun p : Fin n => moveFun ht htn σ u p = (σ.targets jLast).castSucc) =
          lastBusPassengers σ.init \ imgU := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        lastBusPassengers, imgU, Finset.mem_image]
      constructor
      · intro hp
        unfold moveFun at hp
        by_cases hpl : σ.init p = Fin.last k
        · simp only [hpl, ↓reduceDIte] at hp
          refine ⟨hpl, ?_⟩
          rintro ⟨i, rfl⟩
          by_cases hi0 : i.val = 0
          · have hi_eq : i = ⟨0, ht⟩ := Fin.ext hi0
            simp only [hi_eq, ↓reduceDIte] at hp
            exact (Fin.castSucc_ne_last _).symm hp
          · have hilt : i.val < t := i.isLt
            have hne0 : u i ≠ u ⟨0, ht⟩ := fun h => hi0 (congrArg Fin.val (hinj h))
            have hex : ∃ i' : Fin t, 0 < i'.val ∧ u i' = u i := ⟨i, by omega, rfl⟩
            simp only [hne0, hex, ↓reduceDIte] at hp
            have hch : Classical.choose hex = i := hinj (Classical.choose_spec hex).right
            have hfin : (⟨(Classical.choose hex).val - 1, by omega⟩ : Fin n) =
                ⟨i.val - 1, by omega⟩ := Fin.ext (by simp [hch])
            have hy_eq : σ.targets ⟨i.val - 1, by omega⟩ = σ.targets jLast := by
              rw [← hfin]; exact Fin.castSucc_inj.mp hp
            have hidx_eq :=
              (hpref jLast (by omega)).right _ (by dsimp only; omega) hy_eq
            have : i.val - 1 = t - 1 := congrArg Fin.val hidx_eq
            omega
        · simp only [hpl, ↓reduceDIte] at hp
          exact False.elim (hσ_empty jLast (by omega) p hp)
      · rintro ⟨hpl, hnotu⟩
        unfold moveFun
        have hne0 : p ≠ u ⟨0, ht⟩ := fun h => hnotu ⟨⟨0, ht⟩, h.symm⟩
        have hnotex : ¬ ∃ i : Fin t, 0 < i.val ∧ u i = p := fun ⟨i, _, hi⟩ => hnotu ⟨i, hi⟩
        simp only [hpl, hne0, hnotex, ↓reduceDIte]
        dsimp only [jLast]
    have hsub : imgU ⊆ lastBusPassengers σ.init := by
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
      exact hmem_last i
    dsimp only [τ]
    rw [hset, Finset.card_sdiff_of_subset hsub, card_lastBusPassengers, hlast,
      Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · intro i hi
    unfold busCount
    congr 1; ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, τ]
    unfold moveFun
    by_cases hpl : σ.init p = Fin.last k
    · simp only [hpl, ↓reduceDIte, (Fin.castSucc_ne_last i).symm, iff_false]
      by_cases hp0 : p = u ⟨0, ht⟩
      · simp only [hp0, ↓reduceDIte]; exact (Fin.castSucc_ne_last i).symm
      · simp only [hp0, ↓reduceDIte]
        by_cases hex : ∃ i' : Fin t, 0 < i'.val ∧ u i' = p
        · simp only [hex, ↓reduceDIte]
          intro heq
          have hclt : (Classical.choose hex).val < t := (Classical.choose hex).isLt
          exact hi ⟨(Classical.choose hex).val - 1, by omega⟩ (by dsimp only; omega)
            (Fin.castSucc_inj.mp heq).symm
        · simp only [hex, ↓reduceDIte]
          intro heq
          exact hi jLast (by omega) (Fin.castSucc_inj.mp heq).symm
    · simp only [hpl, ↓reduceDIte]

private lemma moveFun_mem_eventD {n k r m ℓ t : ℕ} (ht_def : t = r - ℓ)
    (hp : (m, ℓ) ∈ indexP n r) (ht : 1 ≤ t) (htm : t ≤ m) (htn : t ≤ n)
    {σ : Config n k} {u : Fin t → Fin n}
    (hσ : σ ∈ eventE n k r m ℓ (mem_indexP.mp hp).right.left (initPrefixSet m t))
    (hu : u ∈ validTuples t σ) :
    (⟨moveFun ht htn σ u, σ.targets⟩ : Config n k) ∈ eventD n k r m ℓ := by
  obtain ⟨_, hm_le, hl_lt, _⟩ := mem_indexP.mp hp
  obtain ⟨_, _, hGge, hGeq, hpref⟩ := eventE_prefix_props hm_le htm hσ
  obtain ⟨hτ_last, hτ_pref, hτ_jLast, hτ_other⟩ := moveFun_busCounts hm_le ht htm htn hσ hu
  let τ : Config n k := ⟨moveFun ht htn σ u, σ.targets⟩
  let jLast : Fin n := ⟨t - 1, by omega⟩
  have hjLast_val : jLast.val = t - 1 := rfl
  let S_bus := (Finset.univ.filter (fun j : Fin n => j.val < t - 1)).image σ.targets
  have hnot_S : σ.targets jLast ∉ S_bus := by
    rw [Finset.mem_image]
    rintro ⟨j', hj', heq⟩
    have hj'_lt : j'.val < t - 1 := (Finset.mem_filter.mp hj').right
    have := (hpref jLast (by omega)).right j' (by omega) heq
    have : j'.val = t - 1 := congrArg Fin.val this
    omega
  have hS_bus_card : S_bus.card = t - 1 := by
    rw [Finset.card_image_of_injOn, card_fin_lt (by omega)]
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 : j₁.val < t - 1 := (Finset.mem_filter.mp hj₁).right
    have h2 : j₂.val < t - 1 := (Finset.mem_filter.mp hj₂).right
    exact (hpref j₂ (by omega)).right j₁ (by omega) heq
  have hinit_split :
      (Finset.univ.filter (fun i : Fin k => busCount τ.init i.castSucc = 1)) =
        (Finset.univ.filter (fun i : Fin k => busCount σ.init i.castSucc = 1)) ∪
          (if m - t = 1 then insert (σ.targets jLast) S_bus else S_bus) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hi_pref : ∃ j : Fin n, j.val < t ∧ i = σ.targets j
    · obtain ⟨j, hj, rfl⟩ := hi_pref
      have hσ0 : busCount σ.init (σ.targets j).castSucc = 0 := (hpref j hj).left
      by_cases hj_last : j.val = t - 1
      · have hj_eq : j = jLast := Fin.ext (by dsimp only [jLast]; omega)
        rw [hj_eq, hτ_jLast]
        split_ifs with hmt
        · simp [hmt]
        · rw [hj_eq] at hσ0
          simp [hmt, hnot_S, hσ0]
      · have hj_lt : j.val < t - 1 := by omega
        have hmem_S : σ.targets j ∈ S_bus :=
          Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_lt⟩, rfl⟩
        rw [hτ_pref j hj_lt]
        split_ifs <;> simp [hmem_S]
    · push Not at hi_pref
      rw [hτ_other i hi_pref]
      have hnot_S' : i ∉ S_bus := by
        rw [Finset.mem_image]
        rintro ⟨j, hj, rfl⟩
        exact hi_pref j (by have := (Finset.mem_filter.mp hj).right; omega) rfl
      have hnot_last : i ≠ σ.targets jLast := hi_pref jLast (by omega)
      split_ifs <;> simp [hnot_S', hnot_last]
  have hdisj_S : Disjoint
      (Finset.univ.filter (fun i : Fin k => busCount σ.init i.castSucc = 1)) S_bus := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi₂
    have hj_lt : j.val < t - 1 := (Finset.mem_filter.mp hj).right
    have := (hpref j (by omega)).left
    omega
  simp only [eventD, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hmt : m - t = 1
  · have hm_eq : m = t + 1 := by omega
    have ht_lt_n : t < n := by omega
    let jT : Fin n := ⟨t, ht_lt_n⟩
    have hjT_val : jT.val = t := rfl
    have hjT_ne_pref : ∀ j : Fin n, j.val < t → σ.targets jT ≠ σ.targets j := by
      intro j hj heq
      have := (hpref j hj).right jT (by omega) heq
      have : t = j.val := congrArg Fin.val this
      omega
    have hτ_jT_ne1 : busCount τ.init (σ.targets jT).castSucc ≠ 1 := by
      rw [hτ_other (σ.targets jT) hjT_ne_pref]
      intro h1
      have hG_le : (gainedBuses σ m).card ≤ t := by
        have hsub : gainedBuses σ m ⊆
            (Finset.univ.filter (fun j : Fin n => j.val < t)).image σ.targets := by
          intro s hs
          simp only [gainedBuses, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          obtain ⟨j, hj⟩ := Finset.card_pos.mp (by rw [hs.right]; decide)
          obtain ⟨hj_lt, hj_eq⟩ := (Finset.mem_filter.mp hj).right
          have hj_lt_t : j.val < t := by
            by_contra hge_t
            have hj_eq_jT : j = jT := Fin.ext (by dsimp only [jT]; omega)
            rw [hj_eq_jT] at hj_eq
            rw [← hj_eq] at hs
            omega
          exact Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_lt_t⟩, hj_eq⟩
        calc
          (gainedBuses σ m).card
            ≤ ((Finset.univ.filter (fun j : Fin n => j.val < t)).image σ.targets).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ.filter (fun j : Fin n => j.val < t)).card := Finset.card_image_le
          _ = t := card_fin_lt htn
      subst ht_def
      exact hGeq (le_antisymm hG_le hGge) jT (by omega) h1
    have hJ_eq : firstNonLonely τ = t := by
      apply firstNonLonely_eq_of_min τ jT hτ_jT_ne1
      intro j hj
      by_cases hjl : j.val = t - 1
      · have hj_eq : j = jLast := Fin.ext (by dsimp only [jLast]; omega)
        rw [hj_eq, hτ_jLast, hmt]
      · exact hτ_pref j (by dsimp only [jT] at hj; omega)
    have hτ_init : initLonelyCount τ.init = r := by
      unfold initLonelyCount
      rw [hinit_split]
      simp only [hmt, ↓reduceIte]
      have hdisj' : Disjoint
          (Finset.univ.filter (fun i : Fin k => busCount σ.init i.castSucc = 1))
          (insert (σ.targets jLast) S_bus) := by
        rw [Finset.disjoint_insert_right]
        refine ⟨?_, hdisj_S⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := (hpref jLast (by omega)).left
        omega
      rw [Finset.card_union_of_disjoint hdisj', Finset.card_insert_of_notMem hnot_S, hS_bus_card]
      unfold initLonelyCount at *
      omega
    have hJ_lt : firstNonLonely τ < n := by rw [hJ_eq]; omega
    refine ⟨hτ_last, hJ_lt, ?_, Or.inr ⟨hτ_init, by rw [hJ_eq]; omega, by rw [hJ_eq]; omega⟩⟩
    intro j₁ j₂ hj₁ hj₂ heq
    rw [hJ_eq] at hj₁ hj₂
    exact (hpref j₂ hj₂).right j₁ (lt_of_lt_of_le hj₁ htm) heq
  · have hJ_eq : firstNonLonely τ = t - 1 := by
      apply firstNonLonely_eq_of_min τ jLast
      · rw [hτ_jLast]; exact hmt
      · intro j hj; exact hτ_pref j hj
    have hτ_init : initLonelyCount τ.init = r - 1 := by
      unfold initLonelyCount
      rw [hinit_split]
      simp only [hmt, ↓reduceIte]
      rw [Finset.card_union_of_disjoint hdisj_S, hS_bus_card]
      unfold initLonelyCount at *
      omega
    have hJ_lt : firstNonLonely τ < n := by rw [hJ_eq]; omega
    refine ⟨hτ_last, hJ_lt, ?_, Or.inl ⟨hτ_init, ?_, by rw [hJ_eq]; omega⟩⟩
    · intro j₁ j₂ hj₁ hj₂ heq
      rw [hJ_eq] at hj₁ hj₂
      exact (hpref j₂ (by omega)).right j₁ (by omega) heq
    · have hfin : (⟨firstNonLonely τ, hJ_lt⟩ : Fin n) = jLast :=
        Fin.ext (by dsimp only [jLast]; omega)
      rw [hfin, hτ_jLast, hJ_eq]
      omega

private lemma init_recover_of_moveFun {n k r m ℓ t : ℕ} (hm : m ≤ n) (ht : 1 ≤ t) (htm : t ≤ m)
    (htn : t ≤ n) {σ : Config n k} {u : Fin t → Fin n}
    (hσ : σ ∈ eventE n k r m ℓ hm (initPrefixSet m t)) (p : Fin n) :
    σ.init p = if ∃ j : Fin n, j.val < t ∧ moveFun ht htn σ u p = (σ.targets j).castSucc
      then Fin.last k else moveFun ht htn σ u p := by
  obtain ⟨_, _, _, _, hpref⟩ := eventE_prefix_props hm htm hσ
  by_cases hpl : σ.init p = Fin.last k
  · rw [hpl]
    unfold moveFun
    simp only [hpl, ↓reduceDIte]
    by_cases hp0 : p = u ⟨0, ht⟩
    · simp only [hp0, ↓reduceDIte]
      have hnot : ¬ ∃ j : Fin n, j.val < t ∧ Fin.last k = (σ.targets j).castSucc :=
        fun ⟨j, _, hj⟩ => (Fin.castSucc_ne_last _).symm hj
      simp only [hnot, ↓reduceIte]
    · simp only [hp0, ↓reduceDIte]
      by_cases hex : ∃ i : Fin t, 0 < i.val ∧ u i = p
      · simp only [hex, ↓reduceDIte]
        have hclt : (Classical.choose hex).val < t := (Classical.choose hex).isLt
        have hex' : ∃ j : Fin n, j.val < t ∧
            (σ.targets ⟨(Classical.choose hex).val - 1, by omega⟩).castSucc =
              (σ.targets j).castSucc :=
          ⟨⟨(Classical.choose hex).val - 1, by omega⟩, by dsimp only; omega, rfl⟩
        simp only [hex', ↓reduceIte]
      · simp only [hex, ↓reduceDIte]
        have hex' : ∃ j : Fin n, j.val < t ∧
            (σ.targets ⟨t - 1, by omega⟩).castSucc = (σ.targets j).castSucc :=
          ⟨⟨t - 1, by omega⟩, by dsimp only; omega, rfl⟩
        simp only [hex', ↓reduceIte]
  · unfold moveFun
    simp only [hpl, ↓reduceDIte]
    have hnot : ¬ ∃ j : Fin n, j.val < t ∧ σ.init p = (σ.targets j).castSucc := by
      rintro ⟨j, hj, hjeq⟩
      have h0 := (hpref j hj).left
      unfold busCount at h0
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      exact h0 (Finset.mem_univ p) hjeq
    simp only [hnot, ↓reduceIte]

private lemma moveFun_injOn {n k r m ℓ t : ℕ} (hm : m ≤ n) (ht : 1 ≤ t) (htm : t ≤ m)
    (htn : t ≤ n) :
    Set.InjOn (fun x : Σ _ : Config n k, Fin t → Fin n =>
        (⟨moveFun ht htn x.fst x.snd, x.fst.targets⟩ : Config n k))
      ((eventE n k r m ℓ hm (initPrefixSet m t)).sigma (validTuples t)) := by
  rintro ⟨σ₁, u₁⟩ hx₁ ⟨σ₂, u₂⟩ hx₂ heq
  simp only [Finset.mem_coe, Finset.mem_sigma] at hx₁ hx₂
  obtain ⟨hσ₁, hu₁⟩ := hx₁
  obtain ⟨hσ₂, hu₂⟩ := hx₂
  obtain ⟨hf, hy⟩ := Config.mk.inj heq
  have hσ1_eq : σ₁.init = σ₂.init := by
    funext p
    rw [init_recover_of_moveFun hm ht htm htn hσ₁ p,
      init_recover_of_moveFun hm ht htm htn hσ₂ p, hf, hy]
  have hσ_eq : σ₁ = σ₂ := Config.ext hσ1_eq hy
  subst hσ_eq
  obtain ⟨_, _, _, _, hpref⟩ := eventE_prefix_props hm htm hσ₁
  obtain ⟨hinj₁, hmem₁⟩ := (Finset.mem_filter.mp hu₁).right
  have hu_last₁ : ∀ i : Fin t, σ₁.init (u₁ i) = Fin.last k :=
    fun i => (Finset.mem_filter.mp (hmem₁ i)).right
  have hu_eq : u₁ = u₂ := by
    funext i
    by_cases hi0 : i.val = 0
    · have hi : i = ⟨0, ht⟩ := Fin.ext hi0
      rw [hi]
      have h1 : moveFun ht htn σ₁ u₁ (u₁ ⟨0, ht⟩) = Fin.last k := by
        unfold moveFun; simp only [hu_last₁ _, ↓reduceDIte]
      rw [hf] at h1
      unfold moveFun at h1
      simp only [hu_last₁ _, ↓reduceDIte] at h1
      by_cases h0 : u₁ ⟨0, ht⟩ = u₂ ⟨0, ht⟩
      · exact h0
      · simp only [h0, ↓reduceDIte] at h1
        split_ifs at h1 <;> exact False.elim (Fin.castSucc_ne_last _ h1)
    · have hilt : i.val < t := i.isLt
      have h1 : moveFun ht htn σ₁ u₁ (u₁ i) =
          (σ₁.targets ⟨i.val - 1, by omega⟩).castSucc :=
        moveFun_u_eq ht htn hinj₁ hu_last₁ i (by omega)
      rw [hf] at h1
      unfold moveFun at h1
      simp only [hu_last₁ i, ↓reduceDIte] at h1
      by_cases h0 : u₁ i = u₂ ⟨0, ht⟩
      · simp only [h0, ↓reduceDIte] at h1
        exact False.elim ((Fin.castSucc_ne_last _).symm h1)
      · simp only [h0, ↓reduceDIte] at h1
        by_cases hex : ∃ i' : Fin t, 0 < i'.val ∧ u₂ i' = u₁ i
        · simp only [hex, ↓reduceDIte] at h1
          have hclt : (Classical.choose hex).val < t := (Classical.choose hex).isLt
          have hy_eq : σ₁.targets ⟨(Classical.choose hex).val - 1, by omega⟩ =
              σ₁.targets ⟨i.val - 1, by omega⟩ := Fin.castSucc_inj.mp h1
          have hidx_eq := (hpref ⟨i.val - 1, by omega⟩ (by dsimp only; omega)).right _
            (by dsimp only; omega) hy_eq
          have hci : Classical.choose hex = i := by
            ext
            have hpos := (Classical.choose_spec hex).left
            have hveq : (Classical.choose hex).val - 1 = i.val - 1 := congrArg Fin.val hidx_eq
            omega
          exact (hci ▸ (Classical.choose_spec hex).right).symm
        · simp only [hex, ↓reduceDIte] at h1
          have hy_eq : σ₁.targets ⟨t - 1, by omega⟩ =
              σ₁.targets ⟨i.val - 1, by omega⟩ := Fin.castSucc_inj.mp h1
          have hidx_eq := (hpref ⟨i.val - 1, by omega⟩ (by dsimp only; omega)).right
            ⟨t - 1, by omega⟩ (by dsimp only; omega) hy_eq
          have : t - 1 = i.val - 1 := congrArg Fin.val hidx_eq
          omega
  subst hu_eq
  rfl

/-- Core injection of Theorem 2:
`m.descFactorial (r - ℓ) * |E_{m,ℓ,[r-ℓ]}| ≤ |D_{m,ℓ}|`. -/
private lemma descFactorial_mul_card_eventE_le {n k r m ℓ : ℕ} (_hr : 2 ≤ r)
    (hp : (m, ℓ) ∈ indexP n r) :
    m.descFactorial (r - ℓ) *
      (eventE n k r m ℓ (mem_indexP.mp hp).right.left (initPrefixSet m (r - ℓ))).card ≤
      (eventD n k r m ℓ).card := by
  obtain ⟨hm_ge2, hm_le, hl_lt, ht_le⟩ := mem_indexP.mp hp
  set t := r - ℓ
  have ht_pos : 1 ≤ t := by omega
  have ht_le_n : t ≤ n := le_trans ht_le hm_le
  let E₀ := eventE n k r m ℓ hm_le (initPrefixSet m t)
  have hvalid_card : ∀ σ ∈ E₀, (validTuples t σ).card = m.descFactorial t := fun σ hσ =>
    card_validTuples σ (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).left).right.left
  have hsig_card : (E₀.sigma (validTuples t)).card = m.descFactorial t * E₀.card := by
    rw [Finset.card_sigma, Finset.sum_congr rfl hvalid_card, Finset.sum_const, smul_eq_mul,
      mul_comm]
  rw [← hsig_card]
  refine Finset.card_le_card_of_injOn (fun x => ⟨moveFun ht_pos ht_le_n x.fst x.snd, x.fst.targets⟩)
    (fun x hx => by
      obtain ⟨hσ, hu⟩ := Finset.mem_sigma.mp (Finset.mem_coe.mp hx)
      exact Finset.mem_coe.mpr (moveFun_mem_eventD rfl hp ht_pos ht_le ht_le_n hσ hu))
    (moveFun_injOn hm_le ht_pos ht_le ht_le_n)

public section

/-- Tail probability monotonicity for every `r : ℕ`: `p_{n,k,r} ≤ p_{n,k+1,r}` whenever
`n ≥ 2` and `k ≥ 1`. -/
theorem lonelyProb_le_succ {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) (r : ℕ) :
    lonelyProb n k r ≤ lonelyProb n (k + 1) r := by
  by_cases hr0 : r = 0
  · subst hr0
    rw [lonelyProb_zero hk, lonelyProb_zero (by omega)]
  · by_cases hr1 : r = 1
    · subst hr1
      exact le_of_lt (theorem_one hn hk)
    · by_cases hrn : n < r
      · rw [lonelyProb_of_gt hrn, lonelyProb_of_gt hrn]
      · have hr2 : 2 ≤ r := by omega
        rw [lonelyProb_le_iff_card_sdiff hk]
        calc
          (eventA' n k r \ eventA n k r).card
            ≤ ((indexP n r).biUnion fun p => eventD' n k r p.1 p.2).card :=
              Finset.card_le_card (sdiff_subset_biUnion_eventD' hr2)
          _ ≤ ∑ p ∈ indexP n r, (eventD' n k r p.1 p.2).card := Finset.card_biUnion_le
          _ ≤ ∑ p ∈ indexP n r, (eventD n k r p.1 p.2).card := by
              refine Finset.sum_le_sum fun p hp => ?_
              have h1 := card_eventD'_le (k := k) hp
              have h2 := descFactorial_mul_card_eventE_le (k := k) hr2 hp
              have hfact : p.1.choose (r - p.2) ≤ p.1.descFactorial (r - p.2) := by
                rw [Nat.descFactorial_eq_factorial_mul_choose]
                exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
              calc
                (eventD' n k r p.1 p.2).card
                  ≤ p.1.choose (r - p.2) *
                      (eventE n k r p.1 p.2 (mem_indexP.mp hp).right.left
                        (initPrefixSet p.1 (r - p.2))).card := h1
                _ ≤ p.1.descFactorial (r - p.2) *
                      (eventE n k r p.1 p.2 (mem_indexP.mp hp).right.left
                        (initPrefixSet p.1 (r - p.2))).card := Nat.mul_le_mul_right _ hfact
                _ ≤ (eventD n k r p.1 p.2).card := h2
          _ = ((indexP n r).biUnion fun p => eventD n k r p.1 p.2).card :=
              (Finset.card_biUnion (eventD_pairwiseDisjoint hr2)).symm
          _ ≤ (eventA n k r \ eventA' n k r).card := by
              refine Finset.card_le_card ?_
              rw [Finset.biUnion_subset]
              intro p hp
              exact eventD_subset_sdiff hr2 hp

/-- **Theorem 2** (`arXiv:2503.05363v2`, Section 2, Theorem 2):
For every `n ≥ 2` and `k ≥ 1`, the number of lonely passengers with `k + 1` buses strictly
stochastically dominates that with `k` buses: `L_n^(k+1) ≻ L_n^(k)`. -/
theorem theorem_two {n k : ℕ} (hn : 2 ≤ n) (hk : 1 ≤ k) :
    StochasticallyDominates n (k + 1) k :=
  ⟨lonelyProb_le_succ hn hk, 1, theorem_one hn hk⟩

end

end Papers.arxiv_2503_05363

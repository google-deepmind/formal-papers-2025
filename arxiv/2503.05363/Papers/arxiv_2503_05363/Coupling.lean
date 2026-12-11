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

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Prod
public import Papers.arxiv_2503_05363.Definitions

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reassignment Coupling for Lonely Passengers

Formalizes the configuration space `[k+1]^n × [k]^n` and the bus-reassignment coupling from
Section 2 of `arXiv:2503.05363v2`:
- `Config n k`: pairs `(f, y)` of an initial assignment to `k + 1` buses and reassignment targets.
- `reassign`: reassigns passengers on bus `k + 1` (`Fin.last k`) to `y 0, ..., y (m - 1)`.
- `busCount_reassign`: post-reassignment bus counts `X'_i = X_i + |{j < X_{k+1} : Y_j = i}|`.
- `card_filter_reassign` / `card_filter_fst`: exact uniform-law marginals via fiber counting.
- `lonelyProb_lt_iff_card_sdiff` / `lonelyProb_le_iff_card_sdiff`: reduction of probability
  comparisons to `Finset.card` comparisons on `A_r \ A'_r` and `A'_r \ A_r`.
-/

namespace Papers.arxiv_2503_05363

public section

/-- A configuration `(init, targets) ∈ [k+1]^n × [k]^n`: `init` assigns passengers to `k + 1`
buses, and `targets` gives the reassignment targets `Y_1, ..., Y_n ∈ [k]`. -/
@[ext]
structure Config (n k : ℕ) where
  /-- Initial assignment of the `n` passengers to `k + 1` buses. -/
  init : Fin n → Fin (k + 1)
  /-- Reassignment target buses `Y_1, ..., Y_n ∈ [k]`. -/
  targets : Fin n → Fin k
  deriving DecidableEq

instance {n k : ℕ} : Fintype (Config n k) :=
  Fintype.ofEquiv ((Fin n → Fin (k + 1)) × (Fin n → Fin k))
    { toFun := fun (f, y) => ⟨f, y⟩
      invFun := fun σ => (σ.init, σ.targets)
      left_inv := fun (_, _) => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- The set of passengers initially assigned to bus `k + 1` (`Fin.last k`). -/
@[expose] def lastBusPassengers {n k : ℕ} (f : Fin n → Fin (k + 1)) : Finset (Fin n) :=
  Finset.univ.filter (fun p : Fin n => f p = Fin.last k)

lemma card_lastBusPassengers {n k : ℕ} (f : Fin n → Fin (k + 1)) :
    (lastBusPassengers f).card = busCount f (Fin.last k) := rfl

/-- Number of buses in `[k]` (excluding bus `k + 1`) that initially have exactly one passenger. -/
@[expose] def initLonelyCount {n k : ℕ} (f : Fin n → Fin (k + 1)) : ℕ :=
  (Finset.univ.filter (fun i : Fin k => busCount f i.castSucc = 1)).card

/-- Splitting `lonelyCount` on `k + 1` buses into the first `k` buses and bus `k + 1`. -/
lemma lonelyCount_succ {n k : ℕ} (f : Fin n → Fin (k + 1)) :
    lonelyCount f = initLonelyCount f + if busCount f (Fin.last k) = 1 then 1 else 0 := by
  unfold lonelyCount initLonelyCount
  simp only [Finset.card_filter]
  exact Fin.sum_univ_castSucc (fun b : Fin (k + 1) => if busCount f b = 1 then 1 else 0)

/-- Reassign all passengers on bus `k + 1` (in increasing order of passenger index) to buses
`targets 0, ..., targets (m - 1)`, leaving all other passengers on their initial bus. -/
@[expose] def reassign {n k : ℕ} (σ : Config n k) : Fin n → Fin k :=
  fun p =>
    if hp : σ.init p = Fin.last k then
      let T := lastBusPassengers σ.init
      have hpT : p ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
      let idx : Fin T.card := (T.orderIsoOfFin rfl).symm ⟨p, hpT⟩
      have hidx : idx.val < n := lt_of_lt_of_le idx.isLt (by simpa using Finset.card_le_univ T)
      σ.targets ⟨idx.val, hidx⟩
    else
      Fin.castPred (σ.init p) hp

private lemma reassign_of_ne_last {n k : ℕ} (σ : Config n k) {p : Fin n}
    (hp : σ.init p ≠ Fin.last k) : reassign σ p = Fin.castPred (σ.init p) hp := by
  unfold reassign
  simp only [hp, ↓reduceDIte]

private lemma card_filter_reassign_ne_last {n k : ℕ} (σ : Config n k) (i : Fin k) :
    ((Finset.univ.filter (fun p : Fin n => reassign σ p = i)).filter
      (fun p : Fin n => σ.init p ≠ Fin.last k)).card = busCount σ.init i.castSucc := by
  unfold busCount
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hr, hne⟩
    rw [reassign_of_ne_last σ hne] at hr
    rw [← hr, Fin.castSucc_castPred]
  · intro hfeq
    have hne : σ.init p ≠ Fin.last k := by rw [hfeq]; exact Fin.castSucc_ne_last i
    refine ⟨?_, hne⟩
    rw [reassign_of_ne_last σ hne]
    exact Fin.ext (by simp [hfeq])

private lemma card_filter_reassign_eq_last {n k : ℕ} (σ : Config n k) (i : Fin k) :
    ((Finset.univ.filter (fun p : Fin n => reassign σ p = i)).filter
      (fun p : Fin n => σ.init p = Fin.last k)).card =
      (Finset.univ.filter
        (fun j : Fin n => j.val < busCount σ.init (Fin.last k) ∧ σ.targets j = i)).card := by
  let T := lastBusPassengers σ.init
  refine Finset.card_bij
    (fun p hp =>
      have hpT : p ∈ T := by
        simp only [Finset.mem_filter] at hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp.right⟩
      let idx := (T.orderIsoOfFin rfl).symm ⟨p, hpT⟩
      ⟨idx.val, lt_of_lt_of_le idx.isLt (by simpa using Finset.card_le_univ T)⟩)
    ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    obtain ⟨hr, hlast⟩ := hp
    have hpT : p ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hlast⟩
    refine ⟨((T.orderIsoOfFin rfl).symm ⟨p, hpT⟩).isLt, ?_⟩
    unfold reassign at hr
    simp only [hlast, ↓reduceDIte] at hr
    exact hr
  · intro p₁ hp₁ p₂ hp₂ heq
    have hp₁T : p₁ ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ p₁, (Finset.mem_filter.mp hp₁).right⟩
    have hp₂T : p₂ ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ p₂, (Finset.mem_filter.mp hp₂).right⟩
    have hval : ((T.orderIsoOfFin rfl).symm ⟨p₁, hp₁T⟩).val =
        ((T.orderIsoOfFin rfl).symm ⟨p₂, hp₂T⟩).val := by
      simpa using congrArg Fin.val heq
    have hidx : (T.orderIsoOfFin rfl).symm ⟨p₁, hp₁T⟩ = (T.orderIsoOfFin rfl).symm ⟨p₂, hp₂T⟩ :=
      Fin.ext hval
    have hsub : (⟨p₁, hp₁T⟩ : {x // x ∈ T}) = ⟨p₂, hp₂T⟩ :=
      (T.orderIsoOfFin rfl).symm.injective hidx
    exact congrArg Subtype.val hsub
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨hjlt, hjeq⟩ := hj
    let j' : Fin T.card := ⟨j.val, hjlt⟩
    let pSub := (T.orderIsoOfFin rfl) j'
    have hpT : pSub.val ∈ T := pSub.property
    have hfp : σ.init pSub.val = Fin.last k := (Finset.mem_filter.mp hpT).right
    have hsym : (T.orderIsoOfFin rfl).symm ⟨pSub.val, hpT⟩ = j' :=
      (T.orderIsoOfFin rfl).symm_apply_apply j'
    refine ⟨pSub.val, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hfp⟩
      unfold reassign
      simp only [hfp, ↓reduceDIte]
      have hfin : (⟨((T.orderIsoOfFin rfl).symm ⟨pSub.val, hpT⟩).val,
          lt_of_lt_of_le ((T.orderIsoOfFin rfl).symm ⟨pSub.val, hpT⟩).isLt
            (by simpa using Finset.card_le_univ T)⟩ : Fin n) = j := by
        ext; rw [hsym]
      rw [hfin]
      exact hjeq
    · ext; simp [hsym, j']

/-- Exact post-reassignment bus counts:
`X'_i = X_i + |{j < X_{k+1} : Y_j = i}|` for every `i : Fin k`. -/
lemma busCount_reassign {n k : ℕ} (σ : Config n k) (i : Fin k) :
    busCount (reassign σ) i =
      busCount σ.init i.castSucc +
        (Finset.univ.filter
          (fun j : Fin n => j.val < busCount σ.init (Fin.last k) ∧ σ.targets j = i)).card := by
  unfold busCount
  rw [add_comm, ← Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun p : Fin n => reassign σ p = i))
    (p := fun p : Fin n => σ.init p = Fin.last k)]
  rw [card_filter_reassign_eq_last, card_filter_reassign_ne_last]
  unfold busCount
  exact rfl

/-- Post-reassignment bus count when bus `k + 1` initially has exactly one passenger:
`X'_i = X_i + 1` if `i = Y_0`, and `X'_i = X_i` otherwise. -/
lemma busCount_reassign_of_last_eq_one {n k : ℕ} (hn : 0 < n) (σ : Config n k)
    (hlast : busCount σ.init (Fin.last k) = 1) (i : Fin k) :
    busCount (reassign σ) i =
      busCount σ.init i.castSucc + if i = σ.targets ⟨0, hn⟩ then 1 else 0 := by
  rw [busCount_reassign, hlast]
  congr 1
  by_cases hi : i = σ.targets ⟨0, hn⟩
  · subst hi
    simp only [↓reduceIte, Finset.card_eq_one]
    refine ⟨⟨0, hn⟩, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨hj, _⟩ => Fin.ext (Nat.lt_one_iff.mp hj),
      fun h => ⟨by simp [h], h ▸ rfl⟩⟩
  · simp only [hi, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro j _ ⟨hj, hjeq⟩
    have hj0 : j = ⟨0, hn⟩ := Fin.ext (Nat.lt_one_iff.mp hj)
    exact hi (hj0 ▸ hjeq).symm

/-- Number of indices in `Fin n` with value `< m` (for `m ≤ n`). -/
lemma card_fin_lt {m n : ℕ} (hm : m ≤ n) :
    (Finset.univ.filter (fun j : Fin n => j.val < m)).card = m := by
  have h : (Finset.univ.filter (fun j : Fin n => j.val < m)).card =
      (Finset.univ : Finset (Fin m)).card := by
    refine Finset.card_bij
      (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).right⟩ : Fin m))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
      (fun j _ => ⟨⟨j.val, lt_of_lt_of_le j.isLt hm⟩, by simp, Fin.ext rfl⟩)
  simpa using h

private lemma orderIsoOfFin_val_congr {n : ℕ} {T₁ T₂ : Finset (Fin n)} (h : T₁ = T₂)
    (j : ℕ) (hj₁ : j < T₁.card) (hj₂ : j < T₂.card) :
    ((T₁.orderIsoOfFin rfl) ⟨j, hj₁⟩).val = ((T₂.orderIsoOfFin rfl) ⟨j, hj₂⟩).val := by
  subst h; rfl

private lemma targets_eq_of_reassign {n k : ℕ} {σ : Config n k} {g : Fin n → Fin k}
    {T : Finset (Fin n)} (hr : reassign σ = g) (hT : lastBusPassengers σ.init = T)
    {p : Fin n} (hp : p.val < T.card) :
    σ.targets p = g ((T.orderIsoOfFin rfl) ⟨p.val, hp⟩).val := by
  let pSub := (T.orderIsoOfFin rfl) ⟨p.val, hp⟩
  have hpT : pSub.val ∈ lastBusPassengers σ.init := hT.symm ▸ pSub.property
  have hlast : σ.init pSub.val = Fin.last k := (Finset.mem_filter.mp hpT).right
  have hgp := congrFun hr pSub.val
  unfold reassign at hgp
  simp only [hlast, ↓reduceDIte] at hgp
  have hcard : (lastBusPassengers σ.init).card = T.card := by rw [hT]
  have hval : ((lastBusPassengers σ.init).orderIsoOfFin rfl
      ⟨p.val, hcard.symm ▸ hp⟩).val = pSub.val :=
    orderIsoOfFin_val_congr hT p.val (hcard.symm ▸ hp) hp
  have hsub : (lastBusPassengers σ.init).orderIsoOfFin rfl ⟨p.val, hcard.symm ▸ hp⟩ =
      ⟨pSub.val, hpT⟩ := Subtype.ext hval
  have hidx :
      (((lastBusPassengers σ.init).orderIsoOfFin rfl).symm ⟨pSub.val, hpT⟩).val = p.val := by
    rw [← hsub, OrderIso.symm_apply_apply]
  have hfin : (⟨(((lastBusPassengers σ.init).orderIsoOfFin rfl).symm ⟨pSub.val, hpT⟩).val,
      lt_of_lt_of_le (((lastBusPassengers σ.init).orderIsoOfFin rfl).symm ⟨pSub.val, hpT⟩).isLt
        (by simpa using Finset.card_le_univ (lastBusPassengers σ.init))⟩ : Fin n) = p :=
    Fin.ext hidx
  rwa [hfin] at hgp

private lemma card_filter_reassign_fiber_T {n k : ℕ} (g : Fin n → Fin k)
    (T : Finset (Fin n)) :
    ((Finset.univ.filter (fun σ : Config n k => reassign σ = g)).filter
      (fun σ => lastBusPassengers σ.init = T)).card = k ^ (n - T.card) := by
  let fiber := Finset.univ.filter (fun σ : Config n k => reassign σ = g)
  let tailIdx := Finset.univ.filter (fun j : Fin n => T.card ≤ j.val)
  have htail_card : tailIdx.card = n - T.card := by
    have hcompl : (Finset.univ.filter (fun j : Fin n => j.val < T.card)).card = T.card :=
      card_fin_lt (by simpa using Finset.card_le_univ T)
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun j : Fin n => j.val < T.card)
    have hcard_univ : (Finset.univ : Finset (Fin n)).card = n := by simp
    have hneg : Finset.univ.filter (fun j : Fin n => ¬ j.val < T.card) = tailIdx := by
      ext j; simp [tailIdx, not_lt]
    rw [hcompl, hneg, hcard_univ] at hsum
    omega
  have hpi : Fintype.card (tailIdx → Fin k) = k ^ (n - T.card) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, htail_card]
  rw [← hpi, ← Finset.card_univ]
  refine Finset.card_bij (fun σ _ => fun j : tailIdx => σ.targets j.val)
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro σ₁ hσ₁ σ₂ hσ₂ htail_eq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ₁ hσ₂
    obtain ⟨hr₁, hT₁⟩ := hσ₁
    obtain ⟨hr₂, hT₂⟩ := hσ₂
    ext p
    · by_cases hpT : p ∈ T
      · have h₁ : σ₁.init p = Fin.last k :=
          (Finset.mem_filter.mp (hT₁.symm ▸ hpT : p ∈ lastBusPassengers σ₁.init)).right
        have h₂ : σ₂.init p = Fin.last k :=
          (Finset.mem_filter.mp (hT₂.symm ▸ hpT : p ∈ lastBusPassengers σ₂.init)).right
        rw [h₁, h₂]
      · have hne₁ : σ₁.init p ≠ Fin.last k :=
          fun h => hpT (hT₁ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
        have hne₂ : σ₂.init p ≠ Fin.last k :=
          fun h => hpT (hT₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ p, h⟩)
        have hg₁ : Fin.castPred (σ₁.init p) hne₁ = g p := by
          have := congrFun hr₁ p; rw [reassign_of_ne_last σ₁ hne₁] at this; exact this
        have hg₂ : Fin.castPred (σ₂.init p) hne₂ = g p := by
          have := congrFun hr₂ p; rw [reassign_of_ne_last σ₂ hne₂] at this; exact this
        rw [← Fin.castSucc_castPred (σ₁.init p) hne₁, ← Fin.castSucc_castPred (σ₂.init p) hne₂,
          hg₁.trans hg₂.symm]
    · by_cases hj : p.val < T.card
      · rw [targets_eq_of_reassign hr₁ hT₁ hj, targets_eq_of_reassign hr₂ hT₂ hj]
      · exact Fin.ext_iff.mp
          (congrFun htail_eq ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, not_lt.mp hj⟩⟩)
  · intro tail _
    let f : Fin n → Fin (k + 1) := fun p => if p ∈ T then Fin.last k else (g p).castSucc
    let y : Fin n → Fin k := fun j =>
      if hj : j.val < T.card then g ((T.orderIsoOfFin rfl) ⟨j.val, hj⟩).val
      else tail ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_lt.mp hj⟩⟩
    have hlast : lastBusPassengers f = T := by
      ext p
      simp only [lastBusPassengers, f, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hp : p ∈ T <;> simp [hp, Fin.castSucc_ne_last]
    refine ⟨⟨f, y⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, hlast⟩
      ext p
      unfold reassign
      by_cases hp : f p = Fin.last k
      · simp only [hp, ↓reduceDIte]
        have hidx_lt : (((lastBusPassengers f).orderIsoOfFin rfl).symm
            ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩).val < T.card := by
          rw [← hlast]; exact (((lastBusPassengers f).orderIsoOfFin rfl).symm _).isLt
        simp only [y, hidx_lt, ↓reduceDIte]
        set idx := ((lastBusPassengers f).orderIsoOfFin rfl).symm
          ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
        have h1 := orderIsoOfFin_val_congr hlast.symm idx.val hidx_lt idx.isLt
        have h2 : ((lastBusPassengers f).orderIsoOfFin rfl ⟨idx.val, idx.isLt⟩).val = p :=
          congrArg Subtype.val (((lastBusPassengers f).orderIsoOfFin rfl).apply_symm_apply
            ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩)
        exact congrArg (fun x : Fin n => (g x).val) (h1.trans h2)
      · simp only [hp, ↓reduceDIte]
        have hpT : p ∉ T := fun h => hp (by simp [f, h])
        simp [f, hpT]
    · ext ⟨j, hj⟩
      dsimp only [y]
      split_ifs with h
      · exact absurd h (not_lt.mpr (Finset.mem_filter.mp hj).right)
      · rfl

private lemma sum_pow_sub_card_eq (n k : ℕ) :
    ∑ T : Finset (Fin n), k ^ (n - T.card) = (k + 1) ^ n := by
  have hbinom : ∑ T : Finset (Fin n), k ^ (n - T.card) =
      ∑ m ∈ Finset.range (n + 1), n.choose m * k ^ (n - m) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun T : Finset (Fin n) => T.card)
      (t := Finset.range (n + 1)) (fun T _ => Finset.mem_range.mpr
        (Nat.lt_succ_of_le (by simpa using Finset.card_le_univ T)))]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_congr rfl (fun T hT => by rw [(Finset.mem_filter.mp hT).right]),
      Finset.sum_const, smul_eq_mul]
    congr 1
    have hpow : Finset.univ.filter (fun T : Finset (Fin n) => T.card = m) =
        Finset.powersetCard m (Finset.univ : Finset (Fin n)) := by
      ext T; simp [Finset.mem_powersetCard]
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hbinom]
  have hadd := add_pow 1 k n
  simp only [one_pow, one_mul] at hadd
  rw [add_comm 1 k] at hadd
  rw [hadd]
  exact Finset.sum_congr rfl fun m _ => by simp [mul_comm]

/-- Every post-reassignment allocation `g : Fin n → Fin k` has fiber size `(k + 1)^n` under
`reassign`. -/
lemma card_filter_reassign_eq {n k : ℕ} (g : Fin n → Fin k) :
    (Finset.univ.filter (fun σ : Config n k => reassign σ = g)).card = (k + 1) ^ n := by
  let fiber := Finset.univ.filter (fun σ : Config n k => reassign σ = g)
  have hpart :
      fiber.card = ∑ T : Finset (Fin n),
        (fiber.filter (fun σ => lastBusPassengers σ.init = T)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext σ
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun h => ⟨lastBusPassengers σ.init, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    · intro T₁ _ T₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro σ h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).right.symm.trans (Finset.mem_filter.mp h₂).right)
  rw [hpart]
  dsimp only [fiber]
  simp_rw [card_filter_reassign_fiber_T]
  exact sum_pow_sub_card_eq n k

/-- Marginal law of `reassign σ`: uniform on `Fin n → Fin k`. -/
lemma card_filter_reassign {n k : ℕ} (P : (Fin n → Fin k) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun σ : Config n k => P (reassign σ))).card =
      (k + 1) ^ n * (Finset.univ.filter P).card := by
  have hfib : (Finset.univ.filter (fun σ : Config n k => P (reassign σ))).card =
      ∑ g ∈ Finset.univ.filter P,
        (Finset.univ.filter (fun σ : Config n k => reassign σ = g)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext σ
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => ⟨reassign σ, h, rfl⟩, fun ⟨g, hg, hrg⟩ => hrg ▸ hg⟩
    · intro g₁ _ g₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro σ h₁ h₂
      exact hne ((Finset.mem_filter.mp h₁).right.symm.trans (Finset.mem_filter.mp h₂).right)
  rw [hfib]
  simp_rw [card_filter_reassign_eq]
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-- Marginal law of `σ.init`: uniform on `Fin n → Fin (k + 1)`. -/
lemma card_filter_fst {n k : ℕ} (P : (Fin n → Fin (k + 1)) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun σ : Config n k => P σ.init)).card =
      k ^ n * (Finset.univ.filter P).card := by
  have hprod : (Finset.univ.filter (fun σ : Config n k => P σ.init)).card =
      ((Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Fin n → Fin k))).card := by
    refine Finset.card_bij (fun σ _ => (σ.init, σ.targets))
      (fun σ hσ => Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).right⟩, Finset.mem_univ _⟩)
      (fun σ₁ _ σ₂ _ heq => by
        obtain ⟨h1, h2⟩ := Prod.mk.inj heq
        exact Config.ext h1 h2)
      (fun ⟨f, y⟩ hp => ⟨⟨f, y⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp (Finset.mem_product.mp hp).left).right⟩, rfl⟩)
  rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- Event `A_r`: at least `r` lonely passengers before reassignment (on `k + 1` buses). -/
@[expose] def eventA (n k r : ℕ) : Finset (Config n k) :=
  Finset.univ.filter (fun σ : Config n k => r ≤ lonelyCount σ.init)

/-- Event `A'_r`: at least `r` lonely passengers after reassignment (on `k` buses). -/
@[expose] def eventA' (n k r : ℕ) : Finset (Config n k) :=
  Finset.univ.filter (fun σ : Config n k => r ≤ lonelyCount (reassign σ))

private lemma card_eventA_eq (n k r : ℕ) :
    (eventA n k r).card =
      k ^ n * (Finset.univ.filter (fun f : Fin n → Fin (k + 1) => r ≤ lonelyCount f)).card :=
  card_filter_fst (fun f => r ≤ lonelyCount f)

private lemma card_eventA'_eq (n k r : ℕ) :
    (eventA' n k r).card =
      (k + 1) ^ n * (Finset.univ.filter (fun g : Fin n → Fin k => r ≤ lonelyCount g)).card :=
  card_filter_reassign (fun g => r ≤ lonelyCount g)

/-- Strict comparison of `p_{n,k,r}` and `p_{n,k+1,r}` reduces to comparing `|A'_r \ A_r|` and
`|A_r \ A'_r|`. -/
lemma lonelyProb_lt_iff_card_sdiff {n k r : ℕ} (hk : 1 ≤ k) :
    lonelyProb n k r < lonelyProb n (k + 1) r ↔
      (eventA' n k r \ eventA n k r).card < (eventA n k r \ eventA' n k r).card := by
  unfold lonelyProb
  have hpos₁ : (0 : ℝ) < (k : ℝ) ^ n := by positivity
  have hpos₂ : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ n := by positivity
  rw [div_lt_div_iff₀ hpos₁ hpos₂]
  have hcastA : ((eventA n k r).card : ℝ) = (k : ℝ) ^ n *
      ((Finset.univ.filter (fun f : Fin n → Fin (k + 1) => r ≤ lonelyCount f)).card : ℝ) := by
    exact_mod_cast card_eventA_eq n k r
  have hcastA' : ((eventA' n k r).card : ℝ) = ((k + 1 : ℕ) : ℝ) ^ n *
      ((Finset.univ.filter (fun g : Fin n → Fin k => r ≤ lonelyCount g)).card : ℝ) := by
    exact_mod_cast card_eventA'_eq n k r
  have hmul :
      ((Finset.univ.filter (fun g : Fin n → Fin k => r ≤ lonelyCount g)).card : ℝ) *
          ((k + 1 : ℕ) : ℝ) ^ n <
        ((Finset.univ.filter (fun f : Fin n → Fin (k + 1) => r ≤ lonelyCount f)).card : ℝ) *
          (k : ℝ) ^ n ↔
      (eventA' n k r).card < (eventA n k r).card := by
    rw [mul_comm _ (((k + 1 : ℕ) : ℝ) ^ n), mul_comm _ ((k : ℝ) ^ n), ← hcastA', ← hcastA]
    exact_mod_cast Iff.rfl
  rw [hmul]
  have h1 := (Finset.card_sdiff_add_card_inter (eventA n k r) (eventA' n k r)).symm
  have h2 := (Finset.card_sdiff_add_card_inter (eventA' n k r) (eventA n k r)).symm
  rw [Finset.inter_comm] at h2
  omega

/-- Non-strict comparison of `p_{n,k,r}` and `p_{n,k+1,r}` reduces to comparing `|A'_r \ A_r|` and
`|A_r \ A'_r|`. -/
lemma lonelyProb_le_iff_card_sdiff {n k r : ℕ} (hk : 1 ≤ k) :
    lonelyProb n k r ≤ lonelyProb n (k + 1) r ↔
      (eventA' n k r \ eventA n k r).card ≤ (eventA n k r \ eventA' n k r).card := by
  unfold lonelyProb
  have hpos₁ : (0 : ℝ) < (k : ℝ) ^ n := by positivity
  have hpos₂ : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) ^ n := by positivity
  rw [div_le_div_iff₀ hpos₁ hpos₂]
  have hcastA : ((eventA n k r).card : ℝ) = (k : ℝ) ^ n *
      ((Finset.univ.filter (fun f : Fin n → Fin (k + 1) => r ≤ lonelyCount f)).card : ℝ) := by
    exact_mod_cast card_eventA_eq n k r
  have hcastA' : ((eventA' n k r).card : ℝ) = ((k + 1 : ℕ) : ℝ) ^ n *
      ((Finset.univ.filter (fun g : Fin n → Fin k => r ≤ lonelyCount g)).card : ℝ) := by
    exact_mod_cast card_eventA'_eq n k r
  have hmul :
      ((Finset.univ.filter (fun g : Fin n → Fin k => r ≤ lonelyCount g)).card : ℝ) *
          ((k + 1 : ℕ) : ℝ) ^ n ≤
        ((Finset.univ.filter (fun f : Fin n → Fin (k + 1) => r ≤ lonelyCount f)).card : ℝ) *
          (k : ℝ) ^ n ↔
      (eventA' n k r).card ≤ (eventA n k r).card := by
    rw [mul_comm _ (((k + 1 : ℕ) : ℝ) ^ n), mul_comm _ ((k : ℝ) ^ n), ← hcastA', ← hcastA]
    exact_mod_cast Iff.rfl
  rw [hmul]
  have h1 := (Finset.card_sdiff_add_card_inter (eventA n k r) (eventA' n k r)).symm
  have h2 := (Finset.card_sdiff_add_card_inter (eventA' n k r) (eventA n k r)).symm
  rw [Finset.inter_comm] at h2
  omega

end

end Papers.arxiv_2503_05363

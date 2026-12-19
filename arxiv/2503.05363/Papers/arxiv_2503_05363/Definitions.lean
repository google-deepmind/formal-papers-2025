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

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Positivity

/-!
# Lonely Passengers: Core Definitions

Core definitions for John Haslegrave's *Lonely passengers: a short proof* (`arXiv:2503.05363v2`,
Section 1):
- `busCount`: number of passengers boarding a given bus.
- `lonelyCount`: number of lonely passengers `L_n^(k)`.
- `lonelyProb`: tail probability `p_{n,k,r} = P(L_n^(k) ≥ r)` under uniform independent boarding.
- `StochasticallyDominates`: strict stochastic dominance `L_n^(k₁) ≻ L_n^(k₂)`.
-/

namespace Papers.arxiv_2503_05363

public section

/-- Number of passengers assigned to bus `b` under assignment `f : Fin n → Fin k`. -/
@[expose] def busCount {n k : ℕ} (f : Fin n → Fin k) (b : Fin k) : ℕ :=
  (Finset.univ.filter (fun p : Fin n => f p = b)).card

/-- Number of lonely passengers (equivalently, buses with exactly one passenger) under `f`. -/
@[expose] def lonelyCount {n k : ℕ} (f : Fin n → Fin k) : ℕ :=
  (Finset.univ.filter (fun b : Fin k => busCount f b = 1)).card

/-- Tail probability `p_{n,k,r} = P(L_n^(k) ≥ r)` when `n` passengers independently board one of
`k` buses uniformly at random. Defined as `0` when `k = 0` via division in `ℝ`; all theorems
assume `1 ≤ k`. -/
@[expose] noncomputable def lonelyProb (n k r : ℕ) : ℝ :=
  ((Finset.univ.filter (fun f : Fin n → Fin k => r ≤ lonelyCount f)).card : ℝ) / (k : ℝ) ^ n

/-- Strict stochastic dominance `L_n^(k₁) ≻ L_n^(k₂)` as defined in Section 1 of the paper:
`p_{n,k₂,r} ≤ p_{n,k₁,r}` for every `r : ℕ`, with strict inequality for at least one `r`. -/
@[expose] def StochasticallyDominates (n k₁ k₂ : ℕ) : Prop :=
  (∀ r : ℕ, lonelyProb n k₂ r ≤ lonelyProb n k₁ r) ∧
    ∃ r : ℕ, lonelyProb n k₂ r < lonelyProb n k₁ r

/-- A passenger `p` is lonely under `f` iff `f p` is a bus with `busCount f (f p) = 1`. -/
lemma busCount_eq_one_iff {n k : ℕ} (f : Fin n → Fin k) (p : Fin n) :
    busCount f (f p) = 1 ↔ ∀ q : Fin n, f q = f p → q = p := by
  unfold busCount
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩ q hq
    have hp : p ∈ Finset.univ.filter (fun x : Fin n => f x = f p) := by simp
    have hq' : q ∈ Finset.univ.filter (fun x : Fin n => f x = f p) := by simp [hq]
    rw [ha, Finset.mem_singleton] at hp hq'
    exact hq'.trans hp.symm
  · intro h
    refine ⟨p, ?_⟩
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨h q, fun hq => by rw [hq]⟩

/-- The number of buses with a single passenger equals the number of lonely passengers. -/
theorem lonelyCount_eq_card_lonely_passengers {n k : ℕ} (f : Fin n → Fin k) :
    lonelyCount f =
      (Finset.univ.filter (fun p : Fin n => ∀ q : Fin n, f q = f p → q = p)).card := by
  unfold lonelyCount
  symm
  refine Finset.card_bij (fun p _ => f p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (busCount_eq_one_iff f p).2 hp
  · intro p₁ hp₁ p₂ _ hfeq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁
    exact (hp₁ p₂ hfeq.symm).symm
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    unfold busCount at hb
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hb
    have hmem : p ∈ Finset.univ.filter (fun x : Fin n => f x = b) := by
      rw [hp]; exact Finset.mem_singleton_self p
    have hfp : f p = b := (Finset.mem_filter.mp hmem).2
    refine ⟨p, ?_, hfp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← busCount_eq_one_iff, hfp]
    exact hb

/-- The number of lonely passengers never exceeds `n`. -/
lemma lonelyCount_le_passengers {n k : ℕ} (f : Fin n → Fin k) : lonelyCount f ≤ n := by
  rw [lonelyCount_eq_card_lonely_passengers]
  calc
    (Finset.univ.filter (fun p : Fin n => ∀ q : Fin n, f q = f p → q = p)).card
      ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
    _ = n := by simp

/-- For `r = 0` and `1 ≤ k`, `p_{n,k,0} = 1`. -/
lemma lonelyProb_zero {n k : ℕ} (hk : 1 ≤ k) : lonelyProb n k 0 = 1 := by
  unfold lonelyProb
  have hk0 : (k : ℝ) ^ n ≠ 0 := by positivity
  simp [Fintype.card_pi, div_self hk0]

/-- For `r > n`, `p_{n,k,r} = 0`. -/
lemma lonelyProb_of_gt {n k r : ℕ} (hr : n < r) : lonelyProb n k r = 0 := by
  unfold lonelyProb
  have hempty : Finset.univ.filter (fun f : Fin n → Fin k => r ≤ lonelyCount f) = ∅ := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_le]
    exact lt_of_le_of_lt (lonelyCount_le_passengers f) hr
  simp [hempty]

end

end Papers.arxiv_2503_05363

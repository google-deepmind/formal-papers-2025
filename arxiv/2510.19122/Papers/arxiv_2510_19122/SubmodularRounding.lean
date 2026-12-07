module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyue Liu, Sheng Liu, Mingyao Qi,
   "Recommend-to-Match with Random Supply Rejections: Formulation, Approximation, and Analysis",
   arXiv:2510.19122 (v3), https://arxiv.org/abs/2510.19122v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19122.Formulation
public import Papers.arxiv_2510_19122.SubmodularMultilinear

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Fractional Support Graph and Lossless Path/Cycle Rounding

Formalization of Steps 3 and 4 in the proof of Proposition 6 (Section EC.1.14) and the
rounding loop of Algorithm 1 (Section EC.2.1, `Cap-SW`) from Liu, Liu, and Qi
(`arXiv:2510.19122v3`) under standard Lean axioms:

1. **Fractional support graph (`G_x`)**: `fracEdges` and `IsAlternatingMove`, plus existence of an
   alternating cycle or maximal simple path direction (`exists_isAlternatingMove`) whenever
   `fracEdges x` is nonempty.
2. **Step-size feasibility & edge reduction**: maximal feasible step lengths `alphaStep` and
   `betaStep`, preservation of `IsFeasibleFrac θ (x + t • d)` on `[-alphaStep x d, betaStep x d]`,
   and strict decrease of `(fracEdges ·).card` at both endpoints.
3. **Lossless rounding (`roundFrac`)**: finite-step rounding `roundFrac u ξ μ x` yielding
   `IsFeasibleRec θ (roundFrac u ξ μ x)` and `multilinearObj u ξ μ x ≤ objE u ξ μ (roundFrac u ξ μ
   x)`.

## Source correspondence

- Section 4.1.2 and Section EC.1.14, Proof of Proposition 6 (Steps 3–4); Section EC.2.1, Algorithm 1
  (`Cap-SW` rounding loop).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ProbabilityTheory

namespace Papers.arxiv_2510_19122

/-! ### Steps 3–4: Fractional support graph, alternating paths/cycles, and lossless rounding -/

section AlternatingGraphRounding

variable {D S Ω : Type*}

/-- Fractional edges `E_x = {(i, j) | 0 < x i j < 1}` of the bipartite support graph `G_x`. -/
noncomputable def fracEdges [Fintype D] [Fintype S] (x : D → S → ℝ) : Finset (D × S) := by
  classical
  exact Finset.univ.filter (fun p ↦ 0 < x p.1 p.2 ∧ x p.1 p.2 < 1)

@[simp]
lemma mem_fracEdges_iff [Fintype D] [Fintype S] {x : D → S → ℝ} {i : D} {j : S} :
    (i, j) ∈ fracEdges x ↔ 0 < x i j ∧ x i j < 1 := by
  classical
  simp [fracEdges]

lemma eq_zero_or_one_of_notMem_fracEdges [Fintype D] [Fintype S] {x : D → S → ℝ}
    (hx : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) {i : D} {j : S} (hn : (i, j) ∉ fracEdges x) :
    x i j = 0 ∨ x i j = 1 := by
  rw [mem_fracEdges_iff, not_and_or] at hn
  rcases hn with h0 | h1
  · exact Or.inl (le_antisymm (not_lt.mp h0) (hx i j).1)
  · exact Or.inr (le_antisymm (hx i j).2 (not_lt.mp h1))

lemma isFeasibleRec_of_fracEdges_empty [Fintype D] [Fintype S] {θ : ℕ} {x : D → S → ℝ}
    (hx : IsFeasibleFrac θ x) (he : ¬ (fracEdges x).Nonempty) :
    IsFeasibleRec θ x :=
  ⟨fun i j ↦ eq_zero_or_one_of_notMem_fracEdges hx.1 fun hmem ↦ he ⟨(i, j), hmem⟩,
    hx.2.1, hx.2.2⟩

/-- Alternating cycle or maximal path direction `d : D → S → ℝ` on the fractional support graph
`G_x`: entries lie in `{0, 1, -1}` and are supported on `fracEdges x` (with nonempty support);
every demand/supply vertex either has net change zero (`0` or one `+1` and one `-1`) or is an
endpoint incident to a unique fractional edge in `fracEdges x`. -/
structure IsAlternatingMove (D S : Type*) [Fintype D] [Fintype S] (x d : D → S → ℝ) : Prop where
  entries_mem : ∀ i j, d i j = 0 ∨ d i j = 1 ∨ d i j = -1
  support_sub : ∀ i j, d i j ≠ 0 → (i, j) ∈ fracEdges x
  support_nonempty : ∃ i j, d i j ≠ 0
  demand_cond : ∀ i,
    (∀ j, d i j = 0) ∨
      (∃ j₁ j₂, j₁ ≠ j₂ ∧ d i j₁ = 1 ∧ d i j₂ = -1 ∧ ∀ j', j' ≠ j₁ → j' ≠ j₂ → d i j' = 0) ∨
      (∃ j, d i j ≠ 0 ∧ (∀ j', j' ≠ j → d i j' = 0) ∧ ∀ j', (i, j') ∈ fracEdges x → j' = j)
  supply_cond : ∀ j,
    (∀ i, d i j = 0) ∨
      (∃ i₁ i₂, i₁ ≠ i₂ ∧ d i₁ j = 1 ∧ d i₂ j = -1 ∧ ∀ i', i' ≠ i₁ → i' ≠ i₂ → d i' j = 0) ∨
      (∃ i, d i j ≠ 0 ∧ (∀ i', i' ≠ i → d i' j = 0) ∧ ∀ i', (i', j) ∈ fracEdges x → i' = i)

lemma IsAlternatingMove.isSubmodularLineSlice [Fintype D] [Fintype S] {x d : D → S → ℝ}
    (hm : IsAlternatingMove D S x d) (i : D) :
    IsSubmodularLineSlice (d i) := by
  rcases hm.demand_cond i with h0 | ⟨j₁, j₂, hne, h1, h2, hr⟩ | ⟨j, _, hj, _⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inr ⟨j₁, j₂, hne, h1, h2, hr⟩)
  · exact Or.inr (Or.inl ⟨j, hj⟩)

section ExistenceOfAlternatingMove

private lemma sum_swap_inj : Function.Injective (Sum.swap : D ⊕ S → S ⊕ D) := fun a b h ↦ by
  cases a <;> cases b <;> cases h <;> rfl

private def bipAdj (E : Finset (D × S)) (u v : D ⊕ S) : Prop :=
  (∃ i j, u = .inl i ∧ v = .inr j ∧ (i, j) ∈ E) ∨
    (∃ i j, u = .inr j ∧ v = .inl i ∧ (i, j) ∈ E)

private lemma bipAdj_symm {E : Finset (D × S)} {u v : D ⊕ S} (h : bipAdj E u v) :
    bipAdj E v u := by
  rcases h with ⟨i, j, rfl, rfl, hij⟩ | ⟨i, j, rfl, rfl, hij⟩
  · exact Or.inr ⟨i, j, rfl, rfl, hij⟩
  · exact Or.inl ⟨i, j, rfl, rfl, hij⟩

private lemma bipAdj_inl_iff {E : Finset (D × S)} {i : D} {u : D ⊕ S} :
    bipAdj E (.inl i) u ↔ ∃ j, u = .inr j ∧ (i, j) ∈ E := by
  refine ⟨?_, fun ⟨j, hj, hij⟩ ↦ Or.inl ⟨i, j, rfl, hj, hij⟩⟩
  rintro (⟨_, j, h1, h2, hij⟩ | ⟨_, _, h1, _, _⟩)
  · obtain rfl := Sum.inl.inj h1
    exact ⟨j, h2, hij⟩
  · cases h1

private lemma bipAdj_to_inl_iff {E : Finset (D × S)} {u : D ⊕ S} {i : D} :
    bipAdj E u (.inl i) ↔ ∃ j, u = .inr j ∧ (i, j) ∈ E :=
  ⟨fun h ↦ bipAdj_inl_iff.mp (bipAdj_symm h), fun h ↦ bipAdj_symm (bipAdj_inl_iff.mpr h)⟩

private def isLeftSide : D ⊕ S → Bool :=
  Sum.elim (fun _ ↦ true) (fun _ ↦ false)

private lemma bipAdj_side {E : Finset (D × S)} {u v : D ⊕ S} (h : bipAdj E u v) :
    isLeftSide v = !(isLeftSide u) := by
  rcases h with ⟨i, j, rfl, rfl, _⟩ | ⟨i, j, rfl, rfl, _⟩ <;> rfl

private lemma bipAdj_ne {E : Finset (D × S)} {u v : D ⊕ S} (h : bipAdj E u v) : u ≠ v := by
  intro heq; subst heq
  have hs := bipAdj_side h
  cases isLeftSide u <;> simp at hs

private lemma bipAdj_swap [Fintype D] [Fintype S] {x : D → S → ℝ} {u v : D ⊕ S}
    (h : bipAdj (fracEdges x) u v) :
    bipAdj (fracEdges (fun j i ↦ x i j)) u.swap v.swap := by
  rcases h with ⟨i, j, rfl, rfl, hij⟩ | ⟨i, j, rfl, rfl, hij⟩
  · exact Or.inr ⟨j, i, rfl, rfl, mem_fracEdges_iff.mpr (mem_fracEdges_iff.mp hij)⟩
  · exact Or.inl ⟨j, i, rfl, rfl, mem_fracEdges_iff.mpr (mem_fracEdges_iff.mp hij)⟩

private def IsBipPath (E : Finset (D × S)) {k : ℕ} (c : Fin k → D ⊕ S) : Prop :=
  2 ≤ k ∧ Function.Injective c ∧
    ∀ t (ht : t + 1 < k), bipAdj E (c ⟨t, Nat.lt_of_succ_lt ht⟩) (c ⟨t + 1, ht⟩)

private def HasBipPath (E : Finset (D × S)) (k : ℕ) : Prop :=
  ∃ c : Fin k → D ⊕ S, IsBipPath E c

private lemma side_shift_of_isBipPath {E : Finset (D × S)} {k : ℕ} {c : Fin k → D ⊕ S}
    (hc : IsBipPath E c) (t n : ℕ) (htn : t + n < k) :
    isLeftSide (c ⟨t + n, htn⟩) =
      if n % 2 = 0 then isLeftSide (c ⟨t, by omega⟩)
      else !(isLeftSide (c ⟨t, by omega⟩)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have htm : t + m < k := by omega
    have hside := bipAdj_side (hc.2.2 (t + m) htn)
    rw [ih htm] at hside
    have harg : (⟨t + (m + 1), htn⟩ : Fin k) = ⟨(t + m) + 1, htn⟩ :=
      Fin.ext (Nat.add_assoc t m 1).symm
    rw [harg, hside]
    by_cases hm : m % 2 = 0
    · simp only [hm, ↓reduceIte, show (m + 1) % 2 ≠ 0 by omega]
    · simp only [hm, ↓reduceIte, show (m + 1) % 2 = 0 by omega]
      cases isLeftSide (c ⟨t, by omega⟩) <;> rfl

private lemma even_cycle_of_edge_back {E : Finset (D × S)} {k : ℕ} {c : Fin k → D ⊕ S}
    (hc : IsBipPath E c) (t : ℕ) (ht : t + 2 < k)
    (hadj : bipAdj E (c ⟨k - 1, by omega⟩) (c ⟨t, by omega⟩)) :
    Even (k - t) ∧ 4 ≤ k - t := by
  have hs := bipAdj_side hadj
  have hshift := side_shift_of_isBipPath hc t (k - 1 - t) (by omega)
  have hk_idx : (⟨t + (k - 1 - t), by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hk_idx] at hshift
  have hodd : (k - 1 - t) % 2 ≠ 0 := fun hev ↦ by
    simp only [hev, ↓reduceIte] at hshift
    rw [hshift] at hs
    cases isLeftSide (c ⟨t, by omega⟩) <;> simp at hs
  exact ⟨Nat.even_iff.mpr (by omega), by omega⟩

private structure ValidBipWalk (E : Finset (D × S)) (m : ℕ) [NeZero m]
    (w : Fin (m + 1) → D ⊕ S) : Prop where
  adj : ∀ s : Fin m, bipAdj E (w s.castSucc) (w s.succ)
  init_inj : Function.Injective (fun s : Fin m ↦ w s.castSucc)
  endpoints :
    (Even m ∧ 4 ≤ m ∧ w (Fin.last m) = w 0) ∨
    (w (Fin.last m) ∉ Set.range (fun s : Fin m ↦ w s.castSucc) ∧
      (∀ u, bipAdj E (w 0) u → u = w ⟨1, Nat.succ_lt_succ (NeZero.pos m)⟩) ∧
      (∀ u, bipAdj E (w (Fin.last m)) u → u = w ⟨m - 1, by have := NeZero.pos m; omega⟩))

private lemma ValidBipWalk.swap [Fintype D] [Fintype S] {x : D → S → ℝ} {m : ℕ} [NeZero m]
    {w : Fin (m + 1) → D ⊕ S} (hw : ValidBipWalk (fracEdges x) m w) :
    ValidBipWalk (fracEdges (fun j i ↦ x i j)) m (Sum.swap ∘ w) where
  adj s := bipAdj_swap (hw.adj s)
  init_inj s₁ s₂ h := hw.init_inj (sum_swap_inj h)
  endpoints := by
    rcases hw.endpoints with ⟨heven, hm4, hclose⟩ | ⟨hnmem, hL, hR⟩
    · exact Or.inl ⟨heven, hm4, by simp [hclose]⟩
    · refine Or.inr ⟨fun ⟨s, hs⟩ ↦ hnmem ⟨s, sum_swap_inj hs⟩, fun u hu ↦ ?_, fun u hu ↦ ?_⟩
      · have h := hL u.swap (by simpa using bipAdj_swap hu)
        simpa using congrArg Sum.swap h
      · have h := hR u.swap (by simpa using bipAdj_swap hu)
        simpa using congrArg Sum.swap h

private noncomputable def walkEdgeSign {m : ℕ} (w : Fin (m + 1) → D ⊕ S)
    (i : D) (j : S) (s : Fin m) : ℝ := by
  classical
  exact if (w s.castSucc = .inl i ∧ w s.succ = .inr j) ∨
      (w s.castSucc = .inr j ∧ w s.succ = .inl i)
    then (if s.1 % 2 = 0 then 1 else -1) else 0

private noncomputable def moveFromWalk {m : ℕ} (w : Fin (m + 1) → D ⊕ S)
    (i : D) (j : S) : ℝ :=
  ∑ s : Fin m, walkEdgeSign w i j s

private lemma walk_edge_uniq {E : Finset (D × S)} {m : ℕ} [NeZero m]
    {w : Fin (m + 1) → D ⊕ S} (hw : ValidBipWalk E m w) {i : D} {j : S} {s₁ s₂ : Fin m}
    (h1 : (w s₁.castSucc = .inl i ∧ w s₁.succ = .inr j) ∨
      (w s₁.castSucc = .inr j ∧ w s₁.succ = .inl i))
    (h2 : (w s₂.castSucc = .inl i ∧ w s₂.succ = .inr j) ∨
      (w s₂.castSucc = .inr j ∧ w s₂.succ = .inl i)) :
    s₁ = s₂ := by
  have hrev : ∀ a b : Fin m, w a.castSucc = w b.succ → w a.succ = w b.castSucc → False := by
    intro a b ha hb
    by_cases ha1 : a.1 + 1 < m
    · have ha_eq : a.succ = (⟨a.1 + 1, ha1⟩ : Fin m).castSucc := Fin.ext rfl
      have hwa : w (⟨a.1 + 1, ha1⟩ : Fin m).castSucc = w b.castSucc := by rw [← ha_eq, hb]
      have hval := congrArg Fin.val (hw.init_inj hwa)
      by_cases hb1 : b.1 + 1 < m
      · have hb_eq : b.succ = (⟨b.1 + 1, hb1⟩ : Fin m).castSucc := Fin.ext rfl
        have hwb : w a.castSucc = w (⟨b.1 + 1, hb1⟩ : Fin m).castSucc := by rw [ha, ← hb_eq]
        have hval2 := congrArg Fin.val (hw.init_inj hwb)
        dsimp at hval hval2; omega
      · have hb_last : b.succ = Fin.last m :=
          Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
        rw [hb_last] at ha
        rcases hw.endpoints with ⟨_, _, hclose⟩ | ⟨hnmem, _, _⟩
        · rw [hclose] at ha
          have h0_eq : (0 : Fin (m + 1)) = (⟨0, NeZero.pos m⟩ : Fin m).castSucc := Fin.ext rfl
          rw [h0_eq] at ha
          have h0 := congrArg Fin.val (hw.init_inj ha)
          dsimp at hval h0; omega
        · exact hnmem ⟨a, ha⟩
    · have ha_last : a.succ = Fin.last m :=
        Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
      rw [ha_last] at hb
      rcases hw.endpoints with ⟨_, _, hclose⟩ | ⟨hnmem, _, _⟩
      · rw [hclose] at hb
        have h0_eq : (0 : Fin (m + 1)) = (⟨0, NeZero.pos m⟩ : Fin m).castSucc := Fin.ext rfl
        rw [h0_eq] at hb
        have h0 := congrArg Fin.val (hw.init_inj hb.symm)
        by_cases hb1 : b.1 + 1 < m
        · have hb_eq : b.succ = (⟨b.1 + 1, hb1⟩ : Fin m).castSucc := Fin.ext rfl
          have hwb : w a.castSucc = w (⟨b.1 + 1, hb1⟩ : Fin m).castSucc := by rw [ha, ← hb_eq]
          have hval2 := congrArg Fin.val (hw.init_inj hwb)
          dsimp at h0 hval2; omega
        · dsimp at h0; omega
      · exact hnmem ⟨b, hb.symm⟩
  rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
  · exact hw.init_inj (ha1.trans ha2.symm)
  · exact False.elim (hrev s₁ s₂ (ha1.trans hb2.symm) (hb1.trans ha2.symm))
  · exact False.elim (hrev s₁ s₂ (ha1.trans hb2.symm) (hb1.trans ha2.symm))
  · exact hw.init_inj (ha1.trans ha2.symm)

private lemma moveFromWalk_eq_sign {E : Finset (D × S)} {m : ℕ} [NeZero m]
    {w : Fin (m + 1) → D ⊕ S} (hw : ValidBipWalk E m w) {i : D} {j : S} {s₀ : Fin m}
    (hs₀ : (w s₀.castSucc = .inl i ∧ w s₀.succ = .inr j) ∨
      (w s₀.castSucc = .inr j ∧ w s₀.succ = .inl i)) :
    moveFromWalk w i j = if s₀.1 % 2 = 0 then 1 else -1 := by
  classical
  rw [moveFromWalk, Finset.sum_eq_single s₀]
  · simp [walkEdgeSign, hs₀]
  · intro s _ hne
    by_cases hs : (w s.castSucc = .inl i ∧ w s.succ = .inr j) ∨
        (w s.castSucc = .inr j ∧ w s.succ = .inl i)
    · exact False.elim (hne (walk_edge_uniq hw hs hs₀))
    · simp [walkEdgeSign, hs]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma moveFromWalk_swap {m : ℕ} (w : Fin (m + 1) → D ⊕ S) (j : S) (i : D) :
    moveFromWalk (Sum.swap ∘ w) j i = moveFromWalk w i j := by
  classical
  simp only [moveFromWalk, walkEdgeSign, Function.comp_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hiff : ((w s.castSucc).swap = .inl j ∧ (w s.succ).swap = .inr i) ∨
      ((w s.castSucc).swap = .inr i ∧ (w s.succ).swap = .inl j) ↔
      (w s.castSucc = .inl i ∧ w s.succ = .inr j) ∨
        (w s.castSucc = .inr j ∧ w s.succ = .inl i) := by
    cases w s.castSucc <;> cases w s.succ <;> simp [eq_comm, and_comm, or_comm]
  simp [hiff]

private lemma ValidBipWalk.demand_cond [Fintype D] [Fintype S] {x : D → S → ℝ} {m : ℕ} [NeZero m]
    {w : Fin (m + 1) → D ⊕ S} (hw : ValidBipWalk (fracEdges x) m w) (i : D) :
    (∀ j, moveFromWalk w i j = 0) ∨
      (∃ j₁ j₂, j₁ ≠ j₂ ∧ moveFromWalk w i j₁ = 1 ∧ moveFromWalk w i j₂ = -1 ∧
        ∀ j', j' ≠ j₁ → j' ≠ j₂ → moveFromWalk w i j' = 0) ∨
      (∃ j, moveFromWalk w i j ≠ 0 ∧ (∀ j', j' ≠ j → moveFromWalk w i j' = 0) ∧
        ∀ j', (i, j') ∈ fracEdges x → j' = j) := by
  classical
  have hm_pos : 0 < m := NeZero.pos m
  have hzero_edge : ∀ j, (∀ s : Fin m, ¬((w s.castSucc = .inl i ∧ w s.succ = .inr j) ∨
      (w s.castSucc = .inr j ∧ w s.succ = .inl i))) → moveFromWalk w i j = 0 := fun j hno ↦ by
    rw [moveFromWalk]
    exact Finset.sum_eq_zero fun s _ ↦ by simp [walkEdgeSign, hno s]
  by_cases h0 : w 0 = .inl i
  · let s1 : Fin m := ⟨0, hm_pos⟩
    have hs1_cast : w s1.castSucc = .inl i := h0
    have hs1_succ : s1.succ = ⟨1, Nat.succ_lt_succ hm_pos⟩ := Fin.ext rfl
    have hadj1 : bipAdj (fracEdges x) (.inl i) (w s1.succ) := by
      have h := hw.adj s1
      rwa [hs1_cast] at h
    obtain ⟨j₁, hj₁, _⟩ := bipAdj_inl_iff.mp hadj1
    have hj₁_cast : w ⟨1, Nat.succ_lt_succ hm_pos⟩ = .inr j₁ := by rwa [← hs1_succ]
    rcases hw.endpoints with ⟨heven, hm4, hclose⟩ | ⟨hnmem, hL, _⟩
    · let s2 : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
      have hs2_succ : s2.succ = Fin.last m := Fin.ext (by simp [s2]; omega)
      have hadj2 : bipAdj (fracEdges x) (w s2.castSucc) (.inl i) := by
        have h := hw.adj s2
        rwa [hs2_succ, hclose, h0] at h
      obtain ⟨j₂, hj₂, _⟩ := bipAdj_to_inl_iff.mp hadj2
      let s1n : Fin m := ⟨1, by omega⟩
      have hs1n_cast : w s1n.castSucc = .inr j₁ := hj₁_cast
      have hne_j : j₁ ≠ j₂ := fun heq ↦ by
        have hv := congrArg Fin.val (hw.init_inj (hs1n_cast.trans (by rw [heq]; exact hj₂.symm)))
        dsimp [s1n, s2] at hv; omega
      have hv1 := moveFromWalk_eq_sign hw (s₀ := s1) (Or.inl ⟨hs1_cast, hj₁⟩)
      have hv2 := moveFromWalk_eq_sign hw (s₀ := s2)
        (Or.inr ⟨hj₂, by rw [hs2_succ, hclose, h0]⟩)
      have hodd : s2.1 % 2 = 1 := by obtain ⟨r, hr⟩ := heven; dsimp [s2]; omega
      right; left
      refine ⟨j₁, j₂, hne_j, by simp [hv1, s1], by simp [hv2, hodd], fun j' hj1' hj2' ↦
        hzero_edge j' fun s hs ↦ ?_⟩
      rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · obtain rfl : s = s1 := hw.init_inj (ha.trans hs1_cast.symm)
        exact hj1' (Sum.inr.inj (hj₁.symm.trans hb)).symm
      · by_cases hs1 : s.1 + 1 < m
        · have heq : s.succ = (⟨s.1 + 1, hs1⟩ : Fin m).castSucc := Fin.ext rfl
          have hws : w (⟨s.1 + 1, hs1⟩ : Fin m).castSucc = w s1.castSucc := by
            rw [← heq, hb, ← hs1_cast]
          have hv := congrArg Fin.val (hw.init_inj hws)
          dsimp [s1] at hv; omega
        · have hs_eq : s = s2 := Fin.ext (by dsimp [s2]; omega)
          rw [hs_eq] at ha
          exact hj2' (Sum.inr.inj (hj₂.symm.trans ha)).symm
    · have hv1 := moveFromWalk_eq_sign hw (s₀ := s1) (Or.inl ⟨hs1_cast, hj₁⟩)
      right; right
      refine ⟨j₁, by simp [hv1, s1], fun j' hj' ↦ hzero_edge j' fun s hs ↦ ?_,
        fun j' hij' ↦ ?_⟩
      · rcases hs with ⟨ha, hb⟩ | ⟨_, hb⟩
        · obtain rfl : s = s1 := hw.init_inj (ha.trans hs1_cast.symm)
          exact hj' (Sum.inr.inj (hj₁.symm.trans hb)).symm
        · by_cases hs1 : s.1 + 1 < m
          · have heq : s.succ = (⟨s.1 + 1, hs1⟩ : Fin m).castSucc := Fin.ext rfl
            have hws : w (⟨s.1 + 1, hs1⟩ : Fin m).castSucc = w s1.castSucc := by
              rw [← heq, hb, ← hs1_cast]
            have hv := congrArg Fin.val (hw.init_inj hws)
            dsimp [s1] at hv; omega
          · have hs_eq : s.succ = Fin.last m :=
              Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
            rw [hs_eq] at hb
            exact hnmem ⟨s1, hs1_cast.trans hb.symm⟩
      · have hadj' : bipAdj (fracEdges x) (w 0) (.inr j') := by
          rw [h0]; exact bipAdj_inl_iff.mpr ⟨j', rfl, hij'⟩
        exact Sum.inr.inj ((hL (.inr j') hadj').trans hj₁_cast)
  · by_cases hm_last : w (Fin.last m) = .inl i
    · rcases hw.endpoints with ⟨_, _, hclose⟩ | ⟨hnmem, _, hR⟩
      · exact False.elim (h0 (hclose.symm.trans hm_last))
      · let s2 : Fin m := ⟨m - 1, Nat.sub_lt hm_pos Nat.one_pos⟩
        have hs2_succ : s2.succ = Fin.last m := Fin.ext (by simp [s2]; omega)
        have hadj2 : bipAdj (fracEdges x) (w s2.castSucc) (.inl i) := by
          have h := hw.adj s2
          rwa [hs2_succ, hm_last] at h
        obtain ⟨j₀, hj₀, _⟩ := bipAdj_to_inl_iff.mp hadj2
        have hv2 := moveFromWalk_eq_sign hw (s₀ := s2) (Or.inr ⟨hj₀, by rw [hs2_succ, hm_last]⟩)
        right; right
        refine ⟨j₀, by rw [hv2]; split_ifs <;> norm_num,
          fun j' hj' ↦ hzero_edge j' fun s hs ↦ ?_, fun j' hij' ↦ ?_⟩
        · rcases hs with ⟨ha, _⟩ | ⟨ha, hb⟩
          · exact hnmem ⟨s, ha.trans hm_last.symm⟩
          · by_cases hs1 : s.1 + 1 < m
            · have heq : s.succ = (⟨s.1 + 1, hs1⟩ : Fin m).castSucc := Fin.ext rfl
              exact hnmem ⟨⟨s.1 + 1, hs1⟩, by dsimp only; rw [← heq, hb, ← hm_last]⟩
            · have hs_eq : s = s2 := Fin.ext (by dsimp [s2]; omega)
              rw [hs_eq] at ha
              exact hj' (Sum.inr.inj (hj₀.symm.trans ha)).symm
        · have hadj' : bipAdj (fracEdges x) (w (Fin.last m)) (.inr j') := by
            rw [hm_last]; exact bipAdj_inl_iff.mpr ⟨j', rfl, hij'⟩
          have heq := hR (.inr j') hadj'
          have hs2_eq : (⟨m - 1, by have := NeZero.pos m; omega⟩ : Fin (m + 1)) = s2.castSucc :=
            Fin.ext rfl
          rw [hs2_eq, hj₀] at heq
          exact Sum.inr.inj heq
    · by_cases hin : ∃ s₀ : Fin m, w s₀.castSucc = .inl i
      · obtain ⟨s₀, hs₀⟩ := hin
        have hs0_pos : 0 < s₀.1 := Nat.pos_of_ne_zero fun hz ↦
          h0 (by rw [← hs₀]; congr 1; exact Fin.ext hz.symm)
        let s_prev : Fin m := ⟨s₀.1 - 1, by omega⟩
        have hsp_succ : s_prev.succ = s₀.castSucc := Fin.ext (by simp [s_prev]; omega)
        have hadj1 : bipAdj (fracEdges x) (.inl i) (w s₀.succ) := by
          have h := hw.adj s₀; rwa [hs₀] at h
        obtain ⟨j₁, hj₁, _⟩ := bipAdj_inl_iff.mp hadj1
        have hadj2 : bipAdj (fracEdges x) (w s_prev.castSucc) (.inl i) := by
          have h := hw.adj s_prev; rwa [hsp_succ, hs₀] at h
        obtain ⟨j₂, hj₂, _⟩ := bipAdj_to_inl_iff.mp hadj2
        have hne_j : j₁ ≠ j₂ := fun heq ↦ by
          have heq_w : w s₀.succ = w s_prev.castSucc := hj₁.trans (by rw [heq]; exact hj₂.symm)
          by_cases hs01 : s₀.1 + 1 < m
          · have h_eq : s₀.succ = (⟨s₀.1 + 1, hs01⟩ : Fin m).castSucc := Fin.ext rfl
            have hw_eq : w (⟨s₀.1 + 1, hs01⟩ : Fin m).castSucc = w s_prev.castSucc := by
              rw [← h_eq, heq_w]
            have hv := congrArg Fin.val (hw.init_inj hw_eq)
            dsimp [s_prev] at hv; omega
          · have hs_last : s₀.succ = Fin.last m :=
              Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
            rw [hs_last] at heq_w
            rcases hw.endpoints with ⟨_, _, hclose⟩ | ⟨hnmem, _, _⟩
            · rw [hclose] at heq_w
              have h0_eq : (0 : Fin (m + 1)) = (⟨0, hm_pos⟩ : Fin m).castSucc := Fin.ext rfl
              rw [h0_eq] at heq_w
              have hv := congrArg Fin.val (hw.init_inj heq_w.symm)
              dsimp [s_prev] at hv; omega
            · exact hnmem ⟨s_prev, heq_w.symm⟩
        have hv1 := moveFromWalk_eq_sign hw (s₀ := s₀) (Or.inl ⟨hs₀, hj₁⟩)
        have hv2 := moveFromWalk_eq_sign hw (s₀ := s_prev)
          (Or.inr ⟨hj₂, by rw [hsp_succ, hs₀]⟩)
        have hother : ∀ j', j' ≠ j₁ → j' ≠ j₂ → moveFromWalk w i j' = 0 := fun j' hj1' hj2' ↦
          hzero_edge j' fun s hs ↦ by
            rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · obtain rfl : s = s₀ := hw.init_inj (ha.trans hs₀.symm)
              exact hj1' (Sum.inr.inj (hj₁.symm.trans hb)).symm
            · by_cases hs1 : s.1 + 1 < m
              · have heq : s.succ = (⟨s.1 + 1, hs1⟩ : Fin m).castSucc := Fin.ext rfl
                have hw_eq : w (⟨s.1 + 1, hs1⟩ : Fin m).castSucc = w s₀.castSucc := by
                  rw [← heq, hb, ← hs₀]
                have hv := congrArg Fin.val (hw.init_inj hw_eq)
                have hseq : s = s_prev := Fin.ext (by dsimp [s_prev]; dsimp at hv; omega)
                rw [hseq] at ha
                exact hj2' (Sum.inr.inj (hj₂.symm.trans ha)).symm
              · have hs_last : s.succ = Fin.last m :=
                  Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
                exact hm_last (by rw [← hs_last, hb])
        right; left
        by_cases hp : s₀.1 % 2 = 0
        · have hp' : s_prev.1 % 2 ≠ 0 := by dsimp [s_prev]; omega
          refine ⟨j₁, j₂, hne_j, by simp [hv1, hp], by simp [hv2, hp'], hother⟩
        · have hp' : s_prev.1 % 2 = 0 := by dsimp [s_prev]; omega
          refine ⟨j₂, j₁, hne_j.symm, by simp [hv2, hp'], by simp [hv1, hp],
            fun j' h1 h2 ↦ hother j' h2 h1⟩
      · left
        refine fun j ↦ hzero_edge j fun s hs ↦ ?_
        rcases hs with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact hin ⟨s, ha⟩
        · by_cases hs1 : s.1 + 1 < m
          · exact hin ⟨⟨s.1 + 1, hs1⟩, hb⟩
          · have hs_last : s.succ = Fin.last m :=
              Fin.ext (by simp only [Fin.val_succ, Fin.val_last]; omega)
            exact hm_last (by rw [← hs_last, hb])

private lemma ValidBipWalk.isAlternatingMove [Fintype D] [Fintype S] {x : D → S → ℝ}
    {m : ℕ} [NeZero m] {w : Fin (m + 1) → D ⊕ S} (hw : ValidBipWalk (fracEdges x) m w) :
    IsAlternatingMove D S x (moveFromWalk w) := by
  classical
  have hentry : ∀ i j,
      moveFromWalk w i j = 0 ∨ moveFromWalk w i j = 1 ∨ moveFromWalk w i j = -1 := fun i j ↦ by
    by_cases hex : ∃ s : Fin m,
        (w s.castSucc = .inl i ∧ w s.succ = .inr j) ∨
          (w s.castSucc = .inr j ∧ w s.succ = .inl i)
    · obtain ⟨s₀, hs₀⟩ := hex
      rw [moveFromWalk_eq_sign hw hs₀]
      split_ifs <;> simp
    · left
      rw [moveFromWalk]
      exact Finset.sum_eq_zero fun s _ ↦ by
        have hnot : ¬((w s.castSucc = .inl i ∧ w s.succ = .inr j) ∨
            (w s.castSucc = .inr j ∧ w s.succ = .inl i)) := fun h ↦ hex ⟨s, h⟩
        simp [walkEdgeSign, hnot]
  have hsub : ∀ i j, moveFromWalk w i j ≠ 0 → (i, j) ∈ fracEdges x := fun i j hne ↦ by
    by_contra hnot
    apply hne
    rw [moveFromWalk]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs : (w s.castSucc = .inl i ∧ w s.succ = .inr j) ∨
        (w s.castSucc = .inr j ∧ w s.succ = .inl i)
    · exfalso
      rcases hw.adj s with ⟨i', j', h1, h2, hij⟩ | ⟨i', j', h1, h2, hij⟩
      · rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · obtain rfl := Sum.inl.inj (h1.symm.trans ha)
          obtain rfl := Sum.inr.inj (h2.symm.trans hb)
          exact hnot hij
        · cases (h1.symm.trans ha)
      · rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · cases (h1.symm.trans ha)
        · obtain rfl := Sum.inr.inj (h1.symm.trans ha)
          obtain rfl := Sum.inl.inj (h2.symm.trans hb)
          exact hnot hij
    · simp [walkEdgeSign, hs]
  have hnonempty : ∃ i j, moveFromWalk w i j ≠ 0 := by
    let s₀ : Fin m := ⟨0, NeZero.pos m⟩
    have hpair : ∃ i j,
        (w s₀.castSucc = .inl i ∧ w s₀.succ = .inr j) ∨
          (w s₀.castSucc = .inr j ∧ w s₀.succ = .inl i) := by
      rcases hw.adj s₀ with ⟨i, j, h1, h2, _⟩ | ⟨i, j, h1, h2, _⟩
      · exact ⟨i, j, Or.inl ⟨h1, h2⟩⟩
      · exact ⟨i, j, Or.inr ⟨h1, h2⟩⟩
    obtain ⟨i, j, hij⟩ := hpair
    refine ⟨i, j, ?_⟩
    rw [moveFromWalk_eq_sign hw hij]
    simp [s₀]
  have hsup := hw.swap.demand_cond
  simp_rw [moveFromWalk_swap] at hsup
  refine ⟨hentry, hsub, hnonempty, hw.demand_cond, fun j ↦ ?_⟩
  rcases hsup j with h0 | h2 | ⟨i, hi1, hi2, hi3⟩
  · exact Or.inl h0
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨i, hi1, hi2, fun i' hi' ↦
      hi3 i' (mem_fracEdges_iff.mpr (mem_fracEdges_iff.mp hi'))⟩)

/-- Whenever `fracEdges x` is nonempty, the fractional support graph `G_x` admits an alternating
cycle or maximal simple path direction `d` satisfying `IsAlternatingMove D S x d`. -/
theorem exists_isAlternatingMove [Fintype D] [Fintype S] (x : D → S → ℝ)
    (hne : (fracEdges x).Nonempty) :
    ∃ d : D → S → ℝ, IsAlternatingMove D S x d := by
  classical
  let E := fracEdges x
  obtain ⟨⟨i₀, j₀⟩, hij₀⟩ := hne
  let c₀ : Fin 2 → D ⊕ S := fun t ↦ if t.1 = 0 then .inl i₀ else .inr j₀
  have hc0 : IsBipPath E c₀ := by
    refine ⟨le_rfl, fun a b hab ↦ ?_, fun t ht ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> simp [c₀] at hab ⊢
    · obtain rfl : t = 0 := by omega
      exact Or.inl ⟨i₀, j₀, rfl, rfl, hij₀⟩
  have hbound : ∀ k, HasBipPath E k → k ≤ Fintype.card (D ⊕ S) := by
    rintro k ⟨c, hc⟩
    simpa using Fintype.card_le_of_injective c hc.2.1
  let S_len : Finset ℕ := (Finset.range (Fintype.card (D ⊕ S) + 1)).filter (HasBipPath E)
  have h2_mem : 2 ∈ S_len := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound 2 ⟨c₀, hc0⟩)), ⟨c₀, hc0⟩⟩
  let k : ℕ := S_len.max' ⟨2, h2_mem⟩
  obtain ⟨c, hc⟩ := (Finset.mem_filter.mp (Finset.max'_mem S_len ⟨2, h2_mem⟩)).2
  have hk2 : 2 ≤ k := hc.1
  have hno_succ : ¬ HasBipPath E (k + 1) := fun hs ↦ by
    have hmem : k + 1 ∈ S_len := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbound (k + 1) hs)), hs⟩
    have := Finset.le_max' S_len (k + 1) hmem
    omega
  have hright_in : ∀ u : D ⊕ S, bipAdj E (c ⟨k - 1, by omega⟩) u → u ∈ Set.range c := by
    intro u hadj
    by_contra hnot
    apply hno_succ
    refine ⟨Fin.snoc c u, ⟨by omega, fun a b hab ↦ ?_, fun t ht ↦ ?_⟩⟩
    · by_cases ha : a.1 < k <;> by_cases hb : b.1 < k
      · have ha' : a = Fin.castSucc ⟨a.1, ha⟩ := Fin.ext rfl
        have hb' : b = Fin.castSucc ⟨b.1, hb⟩ := Fin.ext rfl
        rw [ha', hb', Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
        have hfin : (⟨a.1, ha⟩ : Fin k) = ⟨b.1, hb⟩ := hc.2.1 hab
        exact Fin.ext (congrArg (@Fin.val k) hfin)
      · have hb_last : b = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
        have ha' : a = Fin.castSucc ⟨a.1, ha⟩ := Fin.ext rfl
        rw [ha', hb_last, Fin.snoc_castSucc, Fin.snoc_last] at hab
        exact False.elim (hnot ⟨⟨a.1, ha⟩, hab⟩)
      · have ha_last : a = Fin.last k := Fin.ext (by simp only [Fin.val_last]; omega)
        have hb' : b = Fin.castSucc ⟨b.1, hb⟩ := Fin.ext rfl
        rw [ha_last, hb', Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact False.elim (hnot ⟨⟨b.1, hb⟩, hab.symm⟩)
      · exact Fin.ext (by omega)
    · by_cases htk : t + 1 < k
      · have h1 : (⟨t, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨t, by omega⟩ := rfl
        have h2 : (⟨t + 1, ht⟩ : Fin (k + 1)) = Fin.castSucc ⟨t + 1, htk⟩ := rfl
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hc.2.2 t htk
      · have h1 : (⟨t, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨k - 1, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_castSucc]; omega)
        have h2 : (⟨t + 1, ht⟩ : Fin (k + 1)) = Fin.last k :=
          Fin.ext (by simp only [Fin.val_last]; omega)
        rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_last]
        exact hadj
  have hleft_in : ∀ u : D ⊕ S, bipAdj E u (c ⟨0, by omega⟩) → u ∈ Set.range c := by
    intro u hadj
    by_contra hnot
    apply hno_succ
    refine ⟨Fin.cons u c, ⟨by omega, fun a b hab ↦ ?_, fun t ht ↦ ?_⟩⟩
    · cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ b' =>
          simp only [Fin.cons_zero, Fin.cons_succ] at hab
          exact False.elim (hnot ⟨b', hab.symm⟩)
      | succ a' =>
        cases b using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ] at hab
          exact False.elim (hnot ⟨a', hab⟩)
        | succ b' => simp only [Fin.cons_succ] at hab; rw [hc.2.1 hab]
    · by_cases ht0 : t = 0
      · have h1 : (⟨t, by omega⟩ : Fin (k + 1)) = 0 := Fin.ext ht0
        have h2 : (⟨t + 1, ht⟩ : Fin (k + 1)) = Fin.succ ⟨0, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        rw [h1, h2, Fin.cons_zero, Fin.cons_succ]
        exact hadj
      · have h1 : (⟨t, by omega⟩ : Fin (k + 1)) = Fin.succ ⟨t - 1, by omega⟩ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        have h2 : (⟨t + 1, ht⟩ : Fin (k + 1)) = Fin.succ ⟨t, by omega⟩ := Fin.ext rfl
        rw [h1, h2, Fin.cons_succ, Fin.cons_succ]
        convert hc.2.2 (t - 1) (by omega) using 2
        ext; simp; omega
  by_cases hcycR : ∃ t : Fin k, t.1 + 2 < k ∧ bipAdj E (c ⟨k - 1, by omega⟩) (c t)
  · obtain ⟨t, ht, hadj⟩ := hcycR
    obtain ⟨heven, hm4⟩ := even_cycle_of_edge_back hc t.1 ht (by simpa using hadj)
    let m := k - t.1
    let _ : NeZero m := ⟨by omega⟩
    let w : Fin (m + 1) → D ⊕ S := fun s ↦ if hs : s.1 < m then c ⟨t.1 + s.1, by omega⟩ else c t
    have hw : ValidBipWalk E m w :=
      { adj := fun s ↦ by
          by_cases hs1 : s.1 + 1 < m
          · have hw1 : w s.castSucc = c ⟨t.1 + s.1, by omega⟩ := by simp [w, s.2]
            have hw2 : w s.succ = c ⟨(t.1 + s.1) + 1, by omega⟩ := by
              have hval : (s.succ : ℕ) = s.1 + 1 := Fin.val_succ s
              dsimp only [w]
              split_ifs with hlt
              · rfl
              · exfalso; apply hlt; rw [hval]; exact hs1
            rw [hw1, hw2]
            exact hc.2.2 (t.1 + s.1) (by omega)
          · have hw1 : w s.castSucc = c ⟨k - 1, by omega⟩ := by
              simp only [w, Fin.val_castSucc, s.2, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp; omega)
            have hw2 : w s.succ = c t := by
              dsimp only [w]
              split_ifs with hlt
              · exfalso; simp only [Fin.val_succ] at hlt; omega
              · rfl
            rw [hw1, hw2]
            exact hadj
        init_inj := fun s₁ s₂ hs ↦ by
          simp only [w, Fin.val_castSucc, s₁.2, s₂.2, ↓reduceDIte] at hs
          have hfin : (⟨t.1 + s₁.1, by omega⟩ : Fin k) = ⟨t.1 + s₂.1, by omega⟩ := hc.2.1 hs
          have hv := congrArg (@Fin.val k) hfin
          exact Fin.ext (by dsimp at hv; omega)
        endpoints := Or.inl ⟨heven, hm4, by simp [w, NeZero.pos m]⟩ }
    exact ⟨moveFromWalk w, hw.isAlternatingMove⟩
  · by_cases hcycL : ∃ t : Fin k, 1 < t.1 ∧ bipAdj E (c t) (c ⟨0, by omega⟩)
    · obtain ⟨t, ht, hadj⟩ := hcycL
      let c_sub : Fin (t.1 + 1) → D ⊕ S := fun s ↦ c ⟨s.1, by omega⟩
      have hc_sub : IsBipPath E c_sub :=
        ⟨by omega, fun s₁ s₂ hs ↦ by
          have hfin : (⟨s₁.1, by omega⟩ : Fin k) = ⟨s₂.1, by omega⟩ := hc.2.1 hs
          exact Fin.ext (congrArg (@Fin.val k) hfin),
          fun s hs ↦ hc.2.2 s (by omega)⟩
      have hadj' : bipAdj E (c_sub ⟨(t.1 + 1) - 1, by omega⟩) (c_sub ⟨0, by omega⟩) := by
        have hct : c_sub ⟨(t.1 + 1) - 1, by omega⟩ = c t := rfl
        rw [hct]; exact hadj
      obtain ⟨heven, hm4⟩ := even_cycle_of_edge_back hc_sub 0 (by omega) hadj'
      simp only [Nat.sub_zero] at heven hm4
      let m := t.1 + 1
      let _ : NeZero m := ⟨by omega⟩
      let w : Fin (m + 1) → D ⊕ S := fun s ↦
        if hs : s.1 < m then c ⟨s.1, by omega⟩ else c ⟨0, by omega⟩
      have hw : ValidBipWalk E m w :=
        { adj := fun s ↦ by
            by_cases hs1 : s.1 + 1 < m
            · simp only [w, Fin.val_castSucc, Fin.val_succ, s.2, hs1, ↓reduceDIte]
              exact hc.2.2 s.1 (by omega)
            · have hw1 : w s.castSucc = c t := by
                simp only [w, Fin.val_castSucc, s.2, ↓reduceDIte]
                congr 1; exact Fin.ext (by dsimp [m] at *; omega)
              have hw2 : w s.succ = c ⟨0, by omega⟩ := by
                dsimp only [w]
                split_ifs with hlt
                · exfalso; simp only [Fin.val_succ] at hlt; omega
                · rfl
              rw [hw1, hw2]; exact hadj
          init_inj := fun s₁ s₂ hs ↦ by
            simp only [w, Fin.val_castSucc, s₁.2, s₂.2, ↓reduceDIte] at hs
            have hfin : (⟨s₁.1, by omega⟩ : Fin k) = ⟨s₂.1, by omega⟩ := hc.2.1 hs
            exact Fin.ext (congrArg (@Fin.val k) hfin)
          endpoints := Or.inl ⟨heven, hm4, by simp [w, NeZero.pos m]⟩ }
      exact ⟨moveFromWalk w, hw.isAlternatingMove⟩
    · let m := k - 1
      let _ : NeZero m := ⟨by omega⟩
      let w : Fin (m + 1) → D ⊕ S := fun s ↦ c ⟨s.1, by omega⟩
      have hw : ValidBipWalk E m w :=
        { adj := fun s ↦ hc.2.2 s.1 (by omega)
          init_inj := fun s₁ s₂ hs ↦ by
            have hfin : (⟨s₁.1, by omega⟩ : Fin k) = ⟨s₂.1, by omega⟩ := hc.2.1 hs
            exact Fin.ext (congrArg (@Fin.val k) hfin)
          endpoints := Or.inr ⟨fun ⟨s, hs⟩ ↦ by
            have hv := congrArg Fin.val (hc.2.1 hs)
            dsimp [w, m] at hv; exact absurd s.2 (by omega),
            fun u hadj ↦ by
              obtain ⟨t, ht_eq⟩ := hleft_in u (bipAdj_symm hadj)
              rw [← ht_eq] at hadj ⊢
              have hne0 : t.1 ≠ 0 := fun h0 ↦ bipAdj_ne hadj (congrArg c (Fin.ext h0.symm))
              have hle1 : t.1 ≤ 1 := by
                by_contra hgt
                exact hcycL ⟨t, Nat.lt_of_not_ge hgt, bipAdj_symm hadj⟩
              exact congrArg c (Fin.ext (by simp; omega)),
            fun u hadj ↦ by
              obtain ⟨t, ht_eq⟩ := hright_in u hadj
              rw [← ht_eq] at hadj ⊢
              have hne_last : t.1 ≠ k - 1 := fun hlast ↦
                bipAdj_ne hadj (congrArg c (Fin.ext hlast.symm))
              have hge : k - 2 ≤ t.1 := by
                by_contra hlt
                exact hcycR ⟨t, by omega, hadj⟩
              exact congrArg c (Fin.ext (by dsimp [m]; omega))⟩ }
      exact ⟨moveFromWalk w, hw.isAlternatingMove⟩

end ExistenceOfAlternatingMove

/-- Support set `{(i, j) | d i j ≠ 0}` of an alternating direction matrix `d`. -/
noncomputable def moveSupport [Fintype D] [Fintype S] (d : D → S → ℝ) : Finset (D × S) := by
  classical
  exact Finset.univ.filter (fun p ↦ d p.1 p.2 ≠ 0)

@[simp]
lemma mem_moveSupport_iff [Fintype D] [Fintype S] {d : D → S → ℝ} {i : D} {j : S} :
    (i, j) ∈ moveSupport d ↔ d i j ≠ 0 := by
  classical
  simp [moveSupport]

/-- Maximum downward step `α > 0` keeping all entries of `x - α • d` in `[0, 1]`. -/
noncomputable def alphaStep [Fintype D] [Fintype S] (x d : D → S → ℝ) : ℝ := by
  classical
  exact if hs : (moveSupport d).Nonempty then
    ((moveSupport d).image (fun p ↦ if d p.1 p.2 = 1 then x p.1 p.2 else 1 - x p.1 p.2)).min'
      (hs.image _)
  else 0

/-- Maximum upward step `β > 0` keeping all entries of `x + β • d` in `[0, 1]`. -/
noncomputable def betaStep [Fintype D] [Fintype S] (x d : D → S → ℝ) : ℝ := by
  classical
  exact if hs : (moveSupport d).Nonempty then
    ((moveSupport d).image (fun p ↦ if d p.1 p.2 = 1 then 1 - x p.1 p.2 else x p.1 p.2)).min'
      (hs.image _)
  else 0

private lemma alphaStep_eq_min' [Fintype D] [Fintype S] (x d : D → S → ℝ)
    (hs : (moveSupport d).Nonempty) :
    alphaStep x d =
      ((moveSupport d).image
        (fun p ↦ @ite ℝ (d p.1 p.2 = 1) (Classical.propDecidable _) (x p.1 p.2)
          (1 - x p.1 p.2))).min' (hs.image _) := by
  classical
  rw [alphaStep]
  split_ifs
  rfl

private lemma betaStep_eq_min' [Fintype D] [Fintype S] (x d : D → S → ℝ)
    (hs : (moveSupport d).Nonempty) :
    betaStep x d =
      ((moveSupport d).image
        (fun p ↦ @ite ℝ (d p.1 p.2 = 1) (Classical.propDecidable _) (1 - x p.1 p.2)
          (x p.1 p.2))).min' (hs.image _) := by
  classical
  rw [betaStep]
  split_ifs
  rfl

theorem alphaStep_pos [Fintype D] [Fintype S] {x d : D → S → ℝ}
    (hm : IsAlternatingMove D S x d) : 0 < alphaStep x d := by
  classical
  obtain ⟨i₀, j₀, hne⟩ := hm.support_nonempty
  have hs : (moveSupport d).Nonempty := ⟨(i₀, j₀), mem_moveSupport_iff.mpr hne⟩
  rw [alphaStep_eq_min' x d hs, Finset.lt_min'_iff]
  rintro y hy
  rw [Finset.mem_image] at hy
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
  obtain ⟨hpos, hlt⟩ := mem_fracEdges_iff.mp (hm.support_sub i j (mem_moveSupport_iff.mp hij))
  split_ifs
  · exact hpos
  · linarith

theorem betaStep_pos [Fintype D] [Fintype S] {x d : D → S → ℝ}
    (hm : IsAlternatingMove D S x d) : 0 < betaStep x d := by
  classical
  obtain ⟨i₀, j₀, hne⟩ := hm.support_nonempty
  have hs : (moveSupport d).Nonempty := ⟨(i₀, j₀), mem_moveSupport_iff.mpr hne⟩
  rw [betaStep_eq_min' x d hs, Finset.lt_min'_iff]
  rintro y hy
  rw [Finset.mem_image] at hy
  obtain ⟨⟨i, j⟩, hij, rfl⟩ := hy
  obtain ⟨hpos, hlt⟩ := mem_fracEdges_iff.mp (hm.support_sub i j (mem_moveSupport_iff.mp hij))
  split_ifs
  · linarith
  · exact hpos

private lemma alphaStep_le_of_eq_one [Fintype D] [Fintype S] {x d : D → S → ℝ} {i : D} {j : S}
    (h1 : d i j = 1) : alphaStep x d ≤ x i j := by
  classical
  have hmem : (i, j) ∈ moveSupport d := mem_moveSupport_iff.mpr (by simp [h1])
  rw [alphaStep_eq_min' x d ⟨(i, j), hmem⟩]
  refine Finset.min'_le _ (x i j) (Finset.mem_image.mpr ⟨(i, j), hmem, ?_⟩)
  simp [h1]

private lemma alphaStep_le_of_eq_neg_one [Fintype D] [Fintype S] {x d : D → S → ℝ} {i : D} {j : S}
    (hn : d i j = -1) : alphaStep x d ≤ 1 - x i j := by
  classical
  have hmem : (i, j) ∈ moveSupport d := mem_moveSupport_iff.mpr (by simp [hn])
  rw [alphaStep_eq_min' x d ⟨(i, j), hmem⟩]
  refine Finset.min'_le _ (1 - x i j) (Finset.mem_image.mpr ⟨(i, j), hmem, ?_⟩)
  simp [show d i j ≠ 1 by linarith]

private lemma betaStep_le_of_eq_one [Fintype D] [Fintype S] {x d : D → S → ℝ} {i : D} {j : S}
    (h1 : d i j = 1) : betaStep x d ≤ 1 - x i j := by
  classical
  have hmem : (i, j) ∈ moveSupport d := mem_moveSupport_iff.mpr (by simp [h1])
  rw [betaStep_eq_min' x d ⟨(i, j), hmem⟩]
  refine Finset.min'_le _ (1 - x i j) (Finset.mem_image.mpr ⟨(i, j), hmem, ?_⟩)
  simp [h1]

private lemma betaStep_le_of_eq_neg_one [Fintype D] [Fintype S] {x d : D → S → ℝ} {i : D} {j : S}
    (hn : d i j = -1) : betaStep x d ≤ x i j := by
  classical
  have hmem : (i, j) ∈ moveSupport d := mem_moveSupport_iff.mpr (by simp [hn])
  rw [betaStep_eq_min' x d ⟨(i, j), hmem⟩]
  refine Finset.min'_le _ (x i j) (Finset.mem_image.mpr ⟨(i, j), hmem, ?_⟩)
  simp [show d i j ≠ 1 by linarith]

lemma box_line_of_isAlternatingMove [Fintype D] [Fintype S] {x d : D → S → ℝ}
    (hx : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) (hm : IsAlternatingMove D S x d)
    {t : ℝ} (htL : -alphaStep x d ≤ t) (htR : t ≤ betaStep x d) :
    ∀ i j, 0 ≤ x i j + t * d i j ∧ x i j + t * d i j ≤ 1 := fun i j ↦ by
  rcases hm.entries_mem i j with h0 | h1 | hneg1
  · simp [h0, (hx i j).1, (hx i j).2]
  · have ha := alphaStep_le_of_eq_one (x := x) h1
    have hb := betaStep_le_of_eq_one (x := x) h1
    rw [h1, mul_one]; constructor <;> linarith
  · have ha := alphaStep_le_of_eq_neg_one (x := x) hneg1
    have hb := betaStep_le_of_eq_neg_one (x := x) hneg1
    rw [hneg1]; constructor <;> linarith

/-- Any alternating move `d` preserves polytope membership `IsFeasibleFrac θ (x + t • d)` for all
`t ∈ [-alphaStep x d, betaStep x d]`. -/
theorem isFeasibleFrac_line_of_isAlternatingMove [Fintype D] [Fintype S] {θ : ℕ}
    {x d : D → S → ℝ} (hx : IsFeasibleFrac θ x) (hm : IsAlternatingMove D S x d)
    {t : ℝ} (htL : -alphaStep x d ≤ t) (htR : t ≤ betaStep x d) :
    IsFeasibleFrac θ (fun i j ↦ x i j + t * d i j) := by
  classical
  have hbox := box_line_of_isAlternatingMove hx.1 hm htL htR
  refine ⟨hbox, fun i ↦ ?_, fun j ↦ ?_⟩
  · rcases hm.demand_cond i with h0 | ⟨j₁, j₂, hne, h1, h2, hr⟩ | ⟨j, hne, hj, huniq⟩
    · rw [show (∑ j : S, (x i j + t * d i j)) = ∑ j : S, x i j from
        Finset.sum_congr rfl fun j _ ↦ by simp [h0 j]]
      exact hx.2.1 i
    · have hsum_d : ∑ j : S, d i j = 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁),
          ← Finset.add_sum_erase (Finset.univ.erase j₁) _
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j₂⟩)]
        have hzero : ∑ k ∈ (Finset.univ.erase j₁).erase j₂, d i k = 0 :=
          Finset.sum_eq_zero fun k hk ↦
            hr k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
        rw [hzero, h1, h2]; ring
      calc ∑ j : S, (x i j + t * d i j) = (∑ j : S, x i j) + t * ∑ j : S, d i j := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = ∑ j : S, x i j := by rw [hsum_d, mul_zero, add_zero]
        _ ≤ (θ : ℝ) := hx.2.1 i
    · let S_rest : Finset S := Finset.univ.erase j
      have hbin : ∀ j' ∈ S_rest, x i j' = 0 ∨ x i j' = 1 := fun j' hj' ↦
        eq_zero_or_one_of_notMem_fracEdges hx.1 fun hf ↦ (Finset.mem_erase.mp hj').1 (huniq j' hf)
      let K : ℕ := (S_rest.filter (fun j' ↦ x i j' = 1)).card
      have hsum_rest : ∑ j' ∈ S_rest, x i j' = (K : ℝ) := by
        have hite : ∑ j' ∈ S_rest, x i j' =
            ∑ j' ∈ S_rest, if x i j' = 1 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun j' hj' ↦ by
            rcases hbin j' hj' with h0 | h1
            · simp [h0]
            · simp [h1]
        rw [hite, Finset.sum_boole]
      have hx_sum := hx.2.1 i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)] at hx_sum
      change x i j + ∑ j' ∈ S_rest, x i j' ≤ (θ : ℝ) at hx_sum
      rw [hsum_rest] at hx_sum
      have hj_pos : 0 < x i j := (mem_fracEdges_iff.mp (hm.support_sub i j hne)).1
      have hK_succ : (K : ℝ) + 1 ≤ (θ : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.cast_lt.mp (by linarith : (K : ℝ) < (θ : ℝ)))
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      have hrest_eq : ∑ j' ∈ S_rest, (x i j' + t * d i j') = ∑ j' ∈ S_rest, x i j' :=
        Finset.sum_congr rfl fun j' hj' ↦ by simp [hj j' (Finset.mem_erase.mp hj').1]
      change (x i j + t * d i j) + ∑ j' ∈ S_rest, (x i j' + t * d i j') ≤ (θ : ℝ)
      rw [hrest_eq, hsum_rest]
      exact (add_le_add (hbox i j).2 le_rfl).trans (by linarith)
  · rcases hm.supply_cond j with h0 | ⟨i₁, i₂, hne, h1, h2, hr⟩ | ⟨i, hne, hi, huniq⟩
    · rw [show (∑ i : D, (x i j + t * d i j)) = ∑ i : D, x i j from
        Finset.sum_congr rfl fun i _ ↦ by simp [h0 i]]
      exact hx.2.2 j
    · have hsum_d : ∑ i : D, d i j = 0 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₁),
          ← Finset.add_sum_erase (Finset.univ.erase i₁) _
            (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩)]
        have hzero : ∑ k ∈ (Finset.univ.erase i₁).erase i₂, d k j = 0 :=
          Finset.sum_eq_zero fun k hk ↦
            hr k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Finset.mem_erase.mp hk).1
        rw [hzero, h1, h2]; ring
      calc ∑ i : D, (x i j + t * d i j) = (∑ i : D, x i j) + t * ∑ i : D, d i j := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ = ∑ i : D, x i j := by rw [hsum_d, mul_zero, add_zero]
        _ ≤ 1 := hx.2.2 j
    · let D_rest : Finset D := Finset.univ.erase i
      have hbin : ∀ i' ∈ D_rest, x i' j = 0 ∨ x i' j = 1 := fun i' hi' ↦
        eq_zero_or_one_of_notMem_fracEdges hx.1 fun hf ↦ (Finset.mem_erase.mp hi').1 (huniq i' hf)
      let K' : ℕ := (D_rest.filter (fun i' ↦ x i' j = 1)).card
      have hsum_rest : ∑ i' ∈ D_rest, x i' j = (K' : ℝ) := by
        have hite : ∑ i' ∈ D_rest, x i' j =
            ∑ i' ∈ D_rest, if x i' j = 1 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun i' hi' ↦ by
            rcases hbin i' hi' with h0 | h1
            · simp [h0]
            · simp [h1]
        rw [hite, Finset.sum_boole]
      have hx_sum := hx.2.2 j
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hx_sum
      change x i j + ∑ i' ∈ D_rest, x i' j ≤ 1 at hx_sum
      rw [hsum_rest] at hx_sum
      have hi_pos : 0 < x i j := (mem_fracEdges_iff.mp (hm.support_sub i j hne)).1
      have hK1 : (K' : ℝ) < 1 := by linarith
      have hK0 : K' = 0 := by
        rcases Nat.eq_zero_or_pos K' with h0 | hp
        · exact h0
        · have : (1 : ℝ) ≤ (K' : ℝ) := by exact_mod_cast hp
          linarith
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest_eq : ∑ i' ∈ D_rest, (x i' j + t * d i' j) = ∑ i' ∈ D_rest, x i' j :=
        Finset.sum_congr rfl fun i' hi' ↦ by simp [hi i' (Finset.mem_erase.mp hi').1]
      change (x i j + t * d i j) + ∑ i' ∈ D_rest, (x i' j + t * d i' j) ≤ 1
      rw [hrest_eq, hsum_rest, hK0, Nat.cast_zero, add_zero]
      exact (hbox i j).2

lemma fracEdges_line_subset [Fintype D] [Fintype S] {x d : D → S → ℝ}
    (hm : IsAlternatingMove D S x d) (t : ℝ) :
    fracEdges (fun i j ↦ x i j + t * d i j) ⊆ fracEdges x := by
  rintro ⟨i, j⟩ hp
  by_contra hnot
  have hd0 : d i j = 0 := by_contra fun hne ↦ hnot (hm.support_sub i j hne)
  rw [mem_fracEdges_iff, hd0, mul_zero, add_zero] at hp
  exact hnot (mem_fracEdges_iff.mpr hp)

/-- Stepping `-alphaStep x d` strictly decreases the number of fractional edges. -/
theorem card_fracEdges_sub_alphaStep_lt [Fintype D] [Fintype S] {x d : D → S → ℝ}
    (hm : IsAlternatingMove D S x d) :
    (fracEdges (fun i j ↦ x i j - alphaStep x d * d i j)).card < (fracEdges x).card := by
  classical
  obtain ⟨i₀, j₀, hne⟩ := hm.support_nonempty
  have hs : (moveSupport d).Nonempty := ⟨(i₀, j₀), mem_moveSupport_iff.mpr hne⟩
  let S_vals := (moveSupport d).image
    (fun p ↦ @ite ℝ (d p.1 p.2 = 1) (Classical.propDecidable _) (x p.1 p.2) (1 - x p.1 p.2))
  obtain ⟨⟨i₁, j₁⟩, hij₁, heq⟩ := Finset.mem_image.mp (Finset.min'_mem S_vals (hs.image _))
  have ha_eq : alphaStep x d = if d i₁ j₁ = 1 then x i₁ j₁ else 1 - x i₁ j₁ := by
    rw [alphaStep_eq_min' x d hs]; exact heq.symm
  have hnot : (i₁, j₁) ∉ fracEdges (fun i j ↦ x i j - alphaStep x d * d i j) := by
    rw [mem_fracEdges_iff]
    rcases hm.entries_mem i₁ j₁ with h0 | h1 | hneg1
    · exact False.elim (mem_moveSupport_iff.mp hij₁ h0)
    · have hval : x i₁ j₁ - alphaStep x d * d i₁ j₁ = 0 := by rw [ha_eq, h1]; simp
      simp [hval]
    · have hval : x i₁ j₁ - alphaStep x d * d i₁ j₁ = 1 := by
        rw [ha_eq, ite_eq_right_iff.mpr (fun h ↦ by linarith [hneg1, h]), hneg1]; ring
      simp [hval]
  have hsub : fracEdges (fun i j ↦ x i j - alphaStep x d * d i j) ⊆ fracEdges x := by
    simpa only [sub_eq_add_neg, neg_mul] using fracEdges_line_subset hm (-alphaStep x d)
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq_s ↦
    hnot (heq_s ▸ hm.support_sub i₁ j₁ (mem_moveSupport_iff.mp hij₁))⟩)

/-- Stepping `+betaStep x d` strictly decreases the number of fractional edges. -/
theorem card_fracEdges_add_betaStep_lt [Fintype D] [Fintype S] {x d : D → S → ℝ}
    (hm : IsAlternatingMove D S x d) :
    (fracEdges (fun i j ↦ x i j + betaStep x d * d i j)).card < (fracEdges x).card := by
  classical
  obtain ⟨i₀, j₀, hne⟩ := hm.support_nonempty
  have hs : (moveSupport d).Nonempty := ⟨(i₀, j₀), mem_moveSupport_iff.mpr hne⟩
  let S_vals := (moveSupport d).image
    (fun p ↦ @ite ℝ (d p.1 p.2 = 1) (Classical.propDecidable _) (1 - x p.1 p.2) (x p.1 p.2))
  obtain ⟨⟨i₁, j₁⟩, hij₁, heq⟩ := Finset.mem_image.mp (Finset.min'_mem S_vals (hs.image _))
  have hb_eq : betaStep x d = if d i₁ j₁ = 1 then 1 - x i₁ j₁ else x i₁ j₁ := by
    rw [betaStep_eq_min' x d hs]; exact heq.symm
  have hnot : (i₁, j₁) ∉ fracEdges (fun i j ↦ x i j + betaStep x d * d i j) := by
    rw [mem_fracEdges_iff]
    rcases hm.entries_mem i₁ j₁ with h0 | h1 | hneg1
    · exact False.elim (mem_moveSupport_iff.mp hij₁ h0)
    · have hval : x i₁ j₁ + betaStep x d * d i₁ j₁ = 1 := by rw [hb_eq, h1]; simp
      simp [hval]
    · have hval : x i₁ j₁ + betaStep x d * d i₁ j₁ = 0 := by
        rw [hb_eq, ite_eq_right_iff.mpr (fun h ↦ by linarith [hneg1, h]), hneg1]; ring
      simp [hval]
  exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨fracEdges_line_subset hm (betaStep x d), fun heq_s ↦
      hnot (heq_s ▸ hm.support_sub i₁ j₁ (mem_moveSupport_iff.mp hij₁))⟩)

/-- One lossless alternating-move rounding step choosing the better endpoint `x - α d` or
`x + β d`. -/
noncomputable def roundStep [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω) (x : D → S → ℝ)
    (hne : (fracEdges x).Nonempty) : D → S → ℝ :=
  let d := Classical.choose (exists_isAlternatingMove x hne)
  let xMinus : D → S → ℝ := fun i j ↦ x i j - alphaStep x d * d i j
  let xPlus : D → S → ℝ := fun i j ↦ x i j + betaStep x d * d i j
  if multilinearObj u ξ μ xMinus ≤ multilinearObj u ξ μ xPlus then xPlus else xMinus

lemma roundStep_isFeasibleFrac [Fintype D] [Fintype S] [MeasurableSpace Ω] {θ : ℕ}
    (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω) {x : D → S → ℝ}
    (hx : IsFeasibleFrac θ x) (hne : (fracEdges x).Nonempty) :
    IsFeasibleFrac θ (roundStep u ξ μ x hne) := by
  dsimp only [roundStep]
  have hm := Classical.choose_spec (exists_isAlternatingMove x hne)
  have ha := alphaStep_pos hm
  have hb := betaStep_pos hm
  split_ifs
  · exact isFeasibleFrac_line_of_isAlternatingMove hx hm (by linarith) le_rfl
  · simpa only [sub_eq_add_neg, neg_mul] using
      isFeasibleFrac_line_of_isAlternatingMove hx hm le_rfl (by linarith)

lemma roundStep_card_lt [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω) (x : D → S → ℝ)
    (hne : (fracEdges x).Nonempty) :
    (fracEdges (roundStep u ξ μ x hne)).card < (fracEdges x).card := by
  dsimp only [roundStep]
  have hm := Classical.choose_spec (exists_isAlternatingMove x hne)
  split_ifs
  · exact card_fracEdges_add_betaStep_lt hm
  · exact card_fracEdges_sub_alphaStep_lt hm

lemma multilinearObj_le_roundStep [Fintype D] [Fintype S] [MeasurableSpace Ω] {θ : ℕ}
    {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {μ : Measure Ω}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    {x : D → S → ℝ} (hx : IsFeasibleFrac θ x) (hne : (fracEdges x).Nonempty) :
    multilinearObj u ξ μ x ≤ multilinearObj u ξ μ (roundStep u ξ μ x hne) := by
  dsimp only [roundStep]
  set d := Classical.choose (exists_isAlternatingMove x hne)
  have hm : IsAlternatingMove D S x d := Classical.choose_spec (exists_isAlternatingMove x hne)
  let xMinus : D → S → ℝ := fun i j ↦ x i j - alphaStep x d * d i j
  let xPlus : D → S → ℝ := fun i j ↦ x i j + betaStep x d * d i j
  have ha_pos := alphaStep_pos hm
  have hb_pos := betaStep_pos hm
  have hconv := convexOn_multilinearObj_line (u := u) hLaw hx hm.isSubmodularLineSlice
  let I : Set ℝ := {t : ℝ | ∀ i j, 0 ≤ x i j + t * d i j ∧ x i j + t * d i j ≤ 1}
  have hmemL : -alphaStep x d ∈ I := box_line_of_isAlternatingMove hx.1 hm le_rfl (by linarith)
  have hmemR : betaStep x d ∈ I := box_line_of_isAlternatingMove hx.1 hm (by linarith) le_rfl
  let wL : ℝ := betaStep x d / (alphaStep x d + betaStep x d)
  let wR : ℝ := alphaStep x d / (alphaStep x d + betaStep x d)
  have hdenom : 0 < alphaStep x d + betaStep x d := add_pos ha_pos hb_pos
  have hwL : 0 ≤ wL := div_nonneg hb_pos.le hdenom.le
  have hwR : 0 ≤ wR := div_nonneg ha_pos.le hdenom.le
  have hw_sum : wL + wR = 1 := by dsimp [wL, wR]; field_simp; ring
  have hcenter : wL • (-alphaStep x d) + wR • betaStep x d = 0 := by
    rw [smul_eq_mul, smul_eq_mul]; dsimp [wL, wR]; field_simp; ring
  have hineq := hconv.2 hmemL hmemR hwL hwR hw_sum
  rw [hcenter] at hineq
  dsimp only at hineq
  have hφ0 : multilinearObj u ξ μ x = multilinearObj u ξ μ (fun i j ↦ x i j + 0 * d i j) := by
    simp
  have hφL : multilinearObj u ξ μ (fun i j ↦ x i j + (-alphaStep x d) * d i j) =
      multilinearObj u ξ μ xMinus := by simp [xMinus, sub_eq_add_neg]
  rw [← hφ0, hφL, smul_eq_mul, smul_eq_mul] at hineq
  split_ifs with hle
  · calc multilinearObj u ξ μ x
        ≤ wL * multilinearObj u ξ μ xMinus + wR * multilinearObj u ξ μ xPlus := hineq
      _ ≤ wL * multilinearObj u ξ μ xPlus + wR * multilinearObj u ξ μ xPlus :=
          add_le_add (mul_le_mul_of_nonneg_left hle hwL) le_rfl
      _ = (wL + wR) * multilinearObj u ξ μ xPlus := by ring
      _ = multilinearObj u ξ μ xPlus := by rw [hw_sum, one_mul]
  · calc multilinearObj u ξ μ x
        ≤ wL * multilinearObj u ξ μ xMinus + wR * multilinearObj u ξ μ xPlus := hineq
      _ ≤ wL * multilinearObj u ξ μ xMinus + wR * multilinearObj u ξ μ xMinus :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (not_le.mp hle).le hwR)
      _ = (wL + wR) * multilinearObj u ξ μ xMinus := by ring
      _ = multilinearObj u ξ μ xMinus := by rw [hw_sum, one_mul]

/-- Finite-step lossless rounding of a fractional recommendation matrix `x ∈ P_θ` to a binary
feasible recommendation matrix. -/
noncomputable def roundFrac [Fintype D] [Fintype S] [MeasurableSpace Ω]
    (u : D → S → ℝ) (ξ : D → S → Ω → ℝ) (μ : Measure Ω) (x : D → S → ℝ) : D → S → ℝ :=
  if hne : (fracEdges x).Nonempty then roundFrac u ξ μ (roundStep u ξ μ x hne) else x
termination_by (fracEdges x).card
decreasing_by exact roundStep_card_lt u ξ μ x hne

/-- Rounding preserves feasibility and produces a binary matrix `roundFrac u ξ μ x ∈ IsFeasibleRec
θ`. -/
theorem roundFrac_isFeasibleRec [Fintype D] [Fintype S] [MeasurableSpace Ω] {θ : ℕ}
    {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {μ : Measure Ω} {x : D → S → ℝ}
    (hx : IsFeasibleFrac θ x) :
    IsFeasibleRec θ (roundFrac u ξ μ x) := by
  induction hn : (fracEdges x).card using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [roundFrac]
    split_ifs with hne
    · exact ih _ (hn ▸ roundStep_card_lt u ξ μ x hne)
        (roundStep_isFeasibleFrac u ξ μ hx hne) rfl
    · exact isFeasibleRec_of_fracEdges_empty hx hne

/-- Each rounding step and hence the entire finite rounding procedure never decreases the
multilinear extension objective `multilinearObj`. -/
theorem multilinearObj_le_multilinearObj_roundFrac [Fintype D] [Fintype S] [MeasurableSpace Ω]
    {θ : ℕ} {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {μ : Measure Ω}
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ)
    {x : D → S → ℝ} (hx : IsFeasibleFrac θ x) :
    multilinearObj u ξ μ x ≤ multilinearObj u ξ μ (roundFrac u ξ μ x) := by
  induction hn : (fracEdges x).card using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    rw [roundFrac]
    split_ifs with hne
    · exact (multilinearObj_le_roundStep hLaw hx hne).trans
        (ih _ (hn ▸ roundStep_card_lt u ξ μ x hne)
          (roundStep_isFeasibleFrac u ξ μ hx hne) rfl)
    · exact le_rfl

/-- Lossless rounding guarantee: for any fractional point `x ∈ P_θ`, `roundFrac u ξ μ x` is binary
feasible and satisfies `multilinearObj u ξ μ x ≤ objE u ξ μ (roundFrac u ξ μ x)`. -/
theorem multilinearObj_le_objE_roundFrac [Fintype D] [Fintype S] [MeasurableSpace Ω] {θ : ℕ}
    {u : D → S → ℝ} {ξ : D → S → Ω → ℝ} {p : D → S → unitInterval} {μ : Measure Ω}
    {x : D → S → ℝ} (hx : IsFeasibleFrac θ x)
    (hLaw : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p i j) μ) :
    multilinearObj u ξ μ x ≤ objE u ξ μ (roundFrac u ξ μ x) := by
  have hrec : IsFeasibleRec θ (roundFrac u ξ μ x) := roundFrac_isFeasibleRec hx
  rw [← multilinearObj_eq_objE_of_binary u ξ μ hrec.1]
  exact multilinearObj_le_multilinearObj_roundFrac hLaw hx

end AlternatingGraphRounding

end Papers.arxiv_2510_19122

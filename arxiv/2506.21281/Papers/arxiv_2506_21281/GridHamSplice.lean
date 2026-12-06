module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denise Graafsma, Bodo Manthey, Alexander
   Skopalik, "Playing Snake on a Graph", arXiv:2506.21281, https://arxiv.org/abs/2506.21281.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21281.GridHamTiles
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.FinCases

/-!
# Cycle Splicing, Ring Detours, and Local Backward Forcing Lemmas

This module provides the cycle-algebra and local backward-soundness machinery for the direct
`ThreeSAT ≤ₚ UnitGridHamCycle` reduction on `24 × 24` undirected macrocells:
- undirected cycle adjacency (`hasCycleEdge`), degree-2 forcing (`cycle_deg2_both_edges`),
  degree-3 complementarity (`cycle_deg3_iff_not_third`), and cut-parity forcing
  (`cut_zero_absurd`, `cut_two_ports_forced`);
- local backward soundness for `arcs12` (`arcs12_left_ports_iff`), forced interior wires
  (`wire_deg2_propagate`), and `V_{++-}` half-boxes (`vppm_half_box_absurd`);
- forward cycle opening (`cyclic_open_at_edge`), parallel-rail cycle splicing
  (`cyclic_splice_two`), and outer-ring detour assembly (`ringCycleWithDetours_ok`).

## Main definitions

* `Papers.arxiv_2506_21281.hasCycleEdge`: undirected adjacency along a cyclic vertex list.
* `Papers.arxiv_2506_21281.rotList`: cyclic list rotation.
* `Papers.arxiv_2506_21281.ringCycleWithDetours`: outer-ring cyclic list with spliced detours.

## Main results

* `Papers.arxiv_2506_21281.arcs12_left_ports_iff`,
  `Papers.arxiv_2506_21281.cut_two_ports_forced`, `Papers.arxiv_2506_21281.cut_zero_absurd`,
  `Papers.arxiv_2506_21281.vppm_half_box_absurd`.
* `Papers.arxiv_2506_21281.cyclic_splice_two`,
  `Papers.arxiv_2506_21281.ringCycleWithDetours_ok`.
-/

public section

namespace Papers.arxiv_2506_21281

/-! ### Section 1: Undirected Cycle Adjacency and Local Forcing -/

/-- Undirected consecutive adjacency of `u` and `v` in a cyclic list `L`. -/
def hasCycleEdge (L : List (ℤ × ℤ)) (u v : ℤ × ℤ) : Prop :=
  ∃ (i : ℕ) (hi : i < L.length),
    (L[i]'hi = u ∧ L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = v) ∨
    (L[i]'hi = v ∧ L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = u)

/-- `hasCycleEdge` is symmetric. -/
theorem hasCycleEdge_symm {L : List (ℤ × ℤ)} {u v : ℤ × ℤ}
    (h : hasCycleEdge L u v) : hasCycleEdge L v u := by
  rcases h with ⟨i, hi, h1 | h2⟩
  · exact ⟨i, hi, Or.inr h1⟩
  · exact ⟨i, hi, Or.inl h2⟩

/-- In a duplicate-free cyclic list of length `≥ 3`, every consecutive edge `(u, v)` has
`u ∈ L`, `v ∈ L`, and `u ≠ v`. -/
theorem hasCycleEdge_props {L : List (ℤ × ℤ)} (hnd : L.Nodup) (h3 : 3 ≤ L.length)
    {u v : ℤ × ℤ} (h : hasCycleEdge L u v) : u ∈ L ∧ v ∈ L ∧ u ≠ v := by
  have hne : ∀ (i : ℕ) (hi : i < L.length),
      L[i]'hi ≠ L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
    intro i hi hEq
    have hidx : i = (i + 1) % L.length := congrArg Fin.val
      (List.nodup_iff_injective_getElem.mp hnd
        (a₁ := ⟨i, hi⟩) (a₂ := ⟨(i + 1) % L.length, Nat.mod_lt _ (by omega)⟩) hEq)
    by_cases hlt : i + 1 < L.length
    · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
    · have hl : i + 1 = L.length := by omega
      rw [hl, Nat.mod_self] at hidx; omega
  rcases h with ⟨i, hi, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨List.getElem_mem _, List.getElem_mem _, hne i hi⟩
  · exact ⟨List.getElem_mem _, List.getElem_mem _, (hne i hi).symm⟩

/-- Every element `L[i]` in a duplicate-free cyclic list of length `≥ 3` has exactly two cycle
neighbors: its predecessor and its successor. -/
theorem hasCycleEdge_iff_pred_or_succ {L : List (ℤ × ℤ)} (hnd : L.Nodup) (h3 : 3 ≤ L.length)
    {i : ℕ} (hi : i < L.length) (w : ℤ × ℤ) :
    hasCycleEdge L (L[i]'hi) w ↔
      w = L[(i + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)) ∨
      w = L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
  constructor
  · rintro ⟨j, hj, ⟨hju, hjv⟩ | ⟨hjv, hju⟩⟩
    · have hij : j = i := congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
        (a₁ := ⟨j, hj⟩) (a₂ := ⟨i, hi⟩) hju)
      subst hij
      exact Or.inr hjv.symm
    · have hji : (j + 1) % L.length = i := congrArg Fin.val
        (List.nodup_iff_injective_getElem.mp hnd
          (a₁ := ⟨(j + 1) % L.length, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨i, hi⟩) hju)
      have hj_eq : j = (i + L.length - 1) % L.length := by
        by_cases hj1 : j + 1 < L.length
        · rw [Nat.mod_eq_of_lt hj1] at hji
          have : i + L.length - 1 = L.length + j := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt hj]
        · have hjl : j + 1 = L.length := by omega
          rw [hjl, Nat.mod_self] at hji
          rw [← hji, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      exact Or.inl (by rw [← hjv]; congr 1)
  · rintro (rfl | rfl)
    · refine ⟨(i + L.length - 1) % L.length, Nat.mod_lt _ (by omega), Or.inr ⟨rfl, ?_⟩⟩
      have hmod : ((i + L.length - 1) % L.length + 1) % L.length = i := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (by omega),
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      simp only [hmod]
    · exact ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩

/-- In a duplicate-free cyclic list of length `≥ 3`, the predecessor and successor of `L[i]` are
distinct. -/
theorem cyclic_pred_ne_succ {L : List (ℤ × ℤ)} (hnd : L.Nodup) (h3 : 3 ≤ L.length)
    {i : ℕ} (hi : i < L.length) :
    L[(i + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)) ≠
    L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
  intro hEq
  have hidx : (i + L.length - 1) % L.length = (i + 1) % L.length :=
    congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
      (a₁ := ⟨(i + L.length - 1) % L.length, Nat.mod_lt _ (by omega)⟩)
      (a₂ := ⟨(i + 1) % L.length, Nat.mod_lt _ (by omega)⟩) hEq)
  by_cases h0 : i = 0
  · rw [h0, Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.zero_add,
      Nat.mod_eq_of_lt (by omega)] at hidx
    omega
  · have hsub : i + L.length - 1 = L.length + (i - 1) := by omega
    rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hidx
    by_cases hlt : i + 1 < L.length
    · rw [Nat.mod_eq_of_lt hlt] at hidx; omega
    · have : i + 1 = L.length := by omega
      rw [this, Nat.mod_self] at hidx; omega

/-- Degree-2 forcing: if `u ∈ L` has all its cycle neighbors inside `{a, b}`, then both `(u, a)`
and `(u, b)` are cycle edges of `L`. -/
theorem cycle_deg2_both_edges {L : List (ℤ × ℤ)} (hnd : L.Nodup) (h3 : 3 ≤ L.length)
    {u a b : ℤ × ℤ} (hu : u ∈ L)
    (hnb : ∀ w, hasCycleEdge L u w → w = a ∨ w = b) :
    hasCycleEdge L u a ∧ hasCycleEdge L u b := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  set p := L[(i + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega))
  set q := L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))
  have hp : hasCycleEdge L (L[i]'hi) p :=
    (hasCycleEdge_iff_pred_or_succ hnd h3 hi p).mpr (Or.inl rfl)
  have hq : hasCycleEdge L (L[i]'hi) q :=
    (hasCycleEdge_iff_pred_or_succ hnd h3 hi q).mpr (Or.inr rfl)
  have hpq : p ≠ q := cyclic_pred_ne_succ hnd h3 hi
  rcases hnb p hp with rfl | rfl <;> rcases hnb q hq with hEq | hEq
  · exact absurd hEq.symm hpq
  · rw [← hEq]; exact ⟨hp, hq⟩
  · rw [← hEq]; exact ⟨hq, hp⟩
  · exact absurd hEq.symm hpq

/-- Degree-3 complementarity: if `u ∈ L` has all cycle neighbors inside `{a, b, c}` (pairwise
distinct) and `(u, a)` is a cycle edge, then `(u, b)` is a cycle edge iff `(u, c)` is not. -/
theorem cycle_deg3_iff_not_third {L : List (ℤ × ℤ)} (hnd : L.Nodup) (h3 : 3 ≤ L.length)
    {u a b c : ℤ × ℤ} (hu : u ∈ L) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hnb : ∀ w, hasCycleEdge L u w → w = a ∨ w = b ∨ w = c)
    (ha : hasCycleEdge L u a) :
    hasCycleEdge L u b ↔ ¬ hasCycleEdge L u c := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  set p := L[(i + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega))
  set q := L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))
  have hp : hasCycleEdge L (L[i]'hi) p :=
    (hasCycleEdge_iff_pred_or_succ hnd h3 hi p).mpr (Or.inl rfl)
  have hq : hasCycleEdge L (L[i]'hi) q :=
    (hasCycleEdge_iff_pred_or_succ hnd h3 hi q).mpr (Or.inr rfl)
  have hpq : p ≠ q := cyclic_pred_ne_succ hnd h3 hi
  have hiff := hasCycleEdge_iff_pred_or_succ hnd h3 hi
  rcases (hiff a).mp ha with rfl | rfl
  · rcases hnb q hq with hqa | rfl | rfl
    · exact absurd hqa.symm hpq
    · constructor
      · intro _ hc
        rcases (hiff c).mp hc with hca | hcb
        · exact hac hca.symm
        · exact hbc hcb.symm
      · intro _; exact hq
    · constructor
      · intro hb
        rcases (hiff b).mp hb with hba | hbc'
        · exact absurd hba.symm hab
        · exact absurd hbc' hbc
      · intro hnc; exact absurd hq hnc
  · rcases hnb p hp with hpa | rfl | rfl
    · exact absurd hpa hpq
    · constructor
      · intro _ hc
        rcases (hiff c).mp hc with hcb | hca
        · exact hbc hcb.symm
        · exact hac hca.symm
      · intro _; exact hp
    · constructor
      · intro hb
        rcases (hiff b).mp hb with hbc' | hba
        · exact absurd hbc' hbc
        · exact absurd hba.symm hab
      · intro hnp; exact absurd hp hnp

/-- Cut-zero contradiction: if `S` is nonempty and proper on `L` and no cycle edge of `L` crosses
`S`, we derive `False`. -/
theorem cut_zero_absurd {L : List (ℤ × ℤ)} (S : ℤ × ℤ → Bool)
    (hx : ∃ x ∈ L, S x = true) (hy : ∃ y ∈ L, S y = false)
    (hno : ∀ u v, S u = true → S v = false → ¬ hasCycleEdge L u v) : False := by
  have ⟨hcut, hex⟩ := cutCount_eq_two_mul_exitCount (L := L) (P := S) hx hy
  have hzero : cutCount L S = 0 := by
    rw [cutCount_eq_card_filter]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ hne
    have hlt : (i.1 + 1) % L.length < L.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)
    have hedge : hasCycleEdge L L[i.1] (L[(i.1 + 1) % L.length]'hlt) :=
      ⟨i.1, i.2, Or.inl ⟨rfl, rfl⟩⟩
    cases h1 : S L[i.1] <;> cases h2 : S (L[(i.1 + 1) % L.length]'hlt)
    · rw [h1, h2] at hne; exact hne rfl
    · exact hno _ _ h2 h1 (hasCycleEdge_symm hedge)
    · exact hno _ _ h1 h2 hedge
    · rw [h1, h2] at hne; exact hne rfl
  omega

/-- Two-port forcing across a cut: if `S` is nonempty and proper on `L`, every cycle edge crossing
`S` is one of `{e1, e2, e3, e4}`, and neither `e1` nor `e2` is a cycle edge, then both `e3` and
`e4` MUST be cycle edges of `L`. -/
theorem cut_two_ports_forced {L : List (ℤ × ℤ)} (hnd : L.Nodup) (h3 : 3 ≤ L.length)
    (S : ℤ × ℤ → Bool)
    (hx : ∃ x ∈ L, S x = true) (hy : ∃ y ∈ L, S y = false)
    (e1 e2 e3 e4 : (ℤ × ℤ) × (ℤ × ℤ))
    (hbdry : ∀ u v, S u = true → S v = false → hasCycleEdge L u v →
      (u, v) = e1 ∨ (u, v) = e2 ∨ (u, v) = e3 ∨ (u, v) = e4)
    (hn1 : ¬ hasCycleEdge L e1.1 e1.2) (hn2 : ¬ hasCycleEdge L e2.1 e2.2) :
    hasCycleEdge L e3.1 e3.2 ∧ hasCycleEdge L e4.1 e4.2 := by
  have ⟨hcut, hex⟩ := cutCount_eq_two_mul_exitCount (L := L) (P := S) hx hy
  set filt := Finset.univ.filter fun i : Fin L.length =>
    S L[i.1] ≠ S (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)))
  have h1lt : 1 < filt.card := by change 1 < cutCount L S; omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp h1lt
  have classify : ∀ k ∈ filt,
      let u := L[k.1]'k.2
      let v := L[(k.1 + 1) % L.length]'(Nat.mod_lt _ (by omega))
      ((u = e3.1 ∧ v = e3.2) ∨ (v = e3.1 ∧ u = e3.2)) ∨
      ((u = e4.1 ∧ v = e4.2) ∨ (v = e4.1 ∧ u = e4.2)) := by
    intro k hk
    simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hedge : hasCycleEdge L (L[k.1]'k.2)
        (L[(k.1 + 1) % L.length]'(Nat.mod_lt _ (by omega))) :=
      ⟨k.1, k.2, Or.inl ⟨rfl, rfl⟩⟩
    cases h1 : S (L[k.1]'k.2) <;>
      cases h2 : S (L[(k.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)))
    · rw [h1, h2] at hk; exact absurd rfl hk
    · rcases hbdry _ _ h2 h1 (hasCycleEdge_symm hedge) with h | h | h | h
      · rw [← h] at hn1; exact absurd (hasCycleEdge_symm hedge) hn1
      · rw [← h] at hn2; exact absurd (hasCycleEdge_symm hedge) hn2
      · rw [Prod.mk.injEq] at h; exact Or.inl (Or.inr h)
      · rw [Prod.mk.injEq] at h; exact Or.inr (Or.inr h)
    · rcases hbdry _ _ h1 h2 hedge with h | h | h | h
      · rw [← h] at hn1; exact absurd hedge hn1
      · rw [← h] at hn2; exact absurd hedge hn2
      · rw [Prod.mk.injEq] at h; exact Or.inl (Or.inl h)
      · rw [Prod.mk.injEq] at h; exact Or.inr (Or.inl h)
    · rw [h1, h2] at hk; exact absurd rfl hk
  have hne_same : ∀ (k1 k2 : Fin L.length) (e : (ℤ × ℤ) × (ℤ × ℤ)), k1 ≠ k2 →
      ((L[k1.1]'k1.2 = e.1 ∧ L[(k1.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = e.2) ∨
       (L[(k1.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = e.1 ∧ L[k1.1]'k1.2 = e.2)) →
      ((L[k2.1]'k2.2 = e.1 ∧ L[(k2.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = e.2) ∨
       (L[(k2.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = e.1 ∧ L[k2.1]'k2.2 = e.2)) →
      False := by
    intro k1 k2 e hk h1 h2
    have hndup := cyclic_no_dup_undir_edge hnd h3 k1 k2
    apply hk
    apply hndup
    rw [Sym2.eq_iff]
    rcases h1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases h2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
    · exact Or.inl ⟨ha1.trans ha2.symm, hb1.trans hb2.symm⟩
    · exact Or.inr ⟨ha1.trans ha2.symm, hb1.trans hb2.symm⟩
    · exact Or.inr ⟨hb1.trans hb2.symm, ha1.trans ha2.symm⟩
    · exact Or.inl ⟨hb1.trans hb2.symm, ha1.trans ha2.symm⟩
  rcases classify i hi with hi3 | hi4 <;> rcases classify j hj with hj3 | hj4
  · exact absurd hj3 (fun h => hne_same i j e3 hij hi3 h)
  · exact ⟨⟨i.1, i.2, hi3.imp id (fun h => ⟨h.2, h.1⟩)⟩,
      ⟨j.1, j.2, hj4.imp id (fun h => ⟨h.2, h.1⟩)⟩⟩
  · exact ⟨⟨j.1, j.2, hj3.imp id (fun h => ⟨h.2, h.1⟩)⟩,
      ⟨i.1, i.2, hi4.imp id (fun h => ⟨h.2, h.1⟩)⟩⟩
  · exact absurd hj4 (fun h => hne_same i j e4 hij hi4 h)

/-- 4-line backward matching lemma for `arcs12_UNDIR`: on any shifted/rotated copy of `arcs12`
inside a cyclic Hamiltonian cycle `L`, the two Left port edges are used together. -/
theorem arcs12_left_ports_iff {L : List (ℤ × ℤ)} (hnd : L.Nodup) (h3 : 3 ≤ L.length)
    (f : ℤ × ℤ → ℤ × ℤ) (hf : Function.Injective f)
    (hv00 : f (19, 14) ∈ L) (hv01 : f (19, 15) ∈ L)
    (hv02 : f (19, 16) ∈ L) (hv12 : f (20, 16) ∈ L)
    (hnb00 : ∀ w, hasCycleEdge L (f (19, 14)) w → w = f (19, 15) ∨ w = f (20, 14))
    (hnb12 : ∀ w, hasCycleEdge L (f (20, 16)) w → w = f (19, 16) ∨ w = f (20, 15))
    (hnb01 : ∀ w, hasCycleEdge L (f (19, 15)) w →
      w = f (19, 14) ∨ w = f (18, 15) ∨ w = f (19, 16))
    (hnb02 : ∀ w, hasCycleEdge L (f (19, 16)) w →
      w = f (20, 16) ∨ w = f (18, 16) ∨ w = f (19, 15)) :
    hasCycleEdge L (f (18, 15)) (f (19, 15)) ↔ hasCycleEdge L (f (18, 16)) (f (19, 16)) := by
  have h00 := (cycle_deg2_both_edges hnd h3 hv00 hnb00).1
  have h12 := (cycle_deg2_both_edges hnd h3 hv12 hnb12).1
  have hne1 : f (19, 14) ≠ f (18, 15) := fun h => by have := hf h; simp at this
  have hne2 : f (19, 14) ≠ f (19, 16) := fun h => by have := hf h; simp at this
  have hne3 : f (18, 15) ≠ f (19, 16) := fun h => by have := hf h; simp at this
  have hne4 : f (20, 16) ≠ f (18, 16) := fun h => by have := hf h; simp at this
  have hne5 : f (20, 16) ≠ f (19, 15) := fun h => by have := hf h; simp at this
  have hne6 : f (18, 16) ≠ f (19, 15) := fun h => by have := hf h; simp at this
  have hiff1 := cycle_deg3_iff_not_third hnd h3 hv01 hne1 hne2 hne3 hnb01 (hasCycleEdge_symm h00)
  have hiff2 := cycle_deg3_iff_not_third hnd h3 hv02 hne4 hne5 hne6 hnb02 (hasCycleEdge_symm h12)
  exact ⟨fun h => hasCycleEdge_symm (hiff2.mpr fun h' => hiff1.mp (hasCycleEdge_symm h)
      (hasCycleEdge_symm h')),
    fun h => hasCycleEdge_symm (hiff1.mpr fun h' => hiff2.mp (hasCycleEdge_symm h)
      (hasCycleEdge_symm h'))⟩

/-- Generic wire-propagation lemma: along a wire `w` of length `≥ 2` where every interior vertex
has all its cycle neighbors among its predecessor and successor in `w`, if the first edge is in
`L` then the last edge is also in `L`. -/
theorem wire_deg2_propagate {L : List (ℤ × ℤ)} (hnd : L.Nodup) (h3 : 3 ≤ L.length)
    (w : List (ℤ × ℤ)) (hw2 : 2 ≤ w.length)
    (hw_mem : ∀ p ∈ w, p ∈ L)
    (hw_int : ∀ (k : ℕ) (hk : 0 < k) (hk2 : k + 1 < w.length),
      ∀ z, hasCycleEdge L (w[k]'(by omega)) z →
        z = w[k - 1]'(by omega) ∨ z = w[k + 1]'hk2)
    (hfirst : hasCycleEdge L (w[0]'(by omega)) (w[1]'(by omega))) :
    hasCycleEdge L (w[w.length - 2]'(by omega)) (w[w.length - 1]'(by omega)) := by
  have hstep_fwd : ∀ (k : ℕ) (hk : k + 1 < w.length),
      hasCycleEdge L (w[k]'(by omega)) (w[k + 1]'hk) := by
    intro k
    induction k with
    | zero => intro _; exact hfirst
    | succ m ih =>
      intro hm
      have _ := ih (by omega)
      exact (cycle_deg2_both_edges hnd h3 (hw_mem _ (List.getElem_mem _))
        (hw_int (m + 1) (by omega) hm)).2
  have hlast := hstep_fwd (w.length - 2) (by omega)
  have heq : w.length - 2 + 1 = w.length - 1 := by omega
  simpa only [heq] using hlast

/-- Generic `V_{++-}` half-box contradiction: given two wires `wa` (`u → p`) and `wb` (`v → q`)
forming a Plesník 4-box `(u, v, q, p)` with `S = wa ∪ wb`, if the 3 external ring attachments at
`u, v, p` are not in `L`, we derive `False`. -/
theorem vppm_half_box_absurd {L : List (ℤ × ℤ)} (hnd : L.Nodup) (h3 : 3 ≤ L.length)
    (wa wb : List (ℤ × ℤ)) (hwa2 : 2 ≤ wa.length) (hwb2 : 2 ≤ wb.length)
    (ru rv rp q' : ℤ × ℤ) (u v p q : ℤ × ℤ)
    (hu : wa[0]'(by omega) = u) (hp : wa[wa.length - 1]'(by omega) = p)
    (hv : wb[0]'(by omega) = v) (hq : wb[wb.length - 1]'(by omega) = q)
    (hS_mem : ∀ x ∈ wa ++ wb, x ∈ L)
    (hnot_all : ∃ y ∈ L, y ∉ wa ++ wb)
    (hwb_int : ∀ (k : ℕ) (hk : 0 < k) (hk2 : k + 1 < wb.length),
      ∀ z, hasCycleEdge L (wb[k]'(by omega)) z →
        z = wb[k - 1]'(by omega) ∨ z = wb[k + 1]'hk2)
    (hnb_v : ∀ z, hasCycleEdge L v z → z = rv ∨ z = u ∨ z = wb[1]'(by omega))
    (hnb_p : ∀ z, hasCycleEdge L p z →
      z = rp ∨ z = q ∨ z = wa[wa.length - 2]'(by omega))
    (hnb_q : ∀ z, hasCycleEdge L q z →
      z = q' ∨ z = p ∨ z = wb[wb.length - 2]'(by omega))
    (hq_ne1 : q' ≠ p) (hq_ne2 : q' ≠ wb[wb.length - 2]'(by omega))
    (hq_ne3 : p ≠ wb[wb.length - 2]'(by omega))
    (hru : ¬ hasCycleEdge L u ru) (hrv : ¬ hasCycleEdge L v rv)
    (hrp : ¬ hasCycleEdge L p rp)
    (hS_bdry : ∀ x y, x ∈ wa ++ wb → y ∉ wa ++ wb → hasCycleEdge L x y →
      (x = u ∧ y = ru) ∨ (x = v ∧ y = rv) ∨ (x = p ∧ y = rp) ∨ (x = q ∧ y = q')) :
    False := by
  have huL : u ∈ L := hS_mem u (List.mem_append_left _ (hu ▸ List.getElem_mem _))
  have hvL : v ∈ L := hS_mem v (List.mem_append_right _ (hv ▸ List.getElem_mem _))
  have hpL : p ∈ L := hS_mem p (List.mem_append_left _ (hp ▸ List.getElem_mem _))
  have hqL : q ∈ L := hS_mem q (List.mem_append_right _ (hq ▸ List.getElem_mem _))
  have hv_edges := cycle_deg2_both_edges hnd h3 hvL fun z hz => by
    rcases hnb_v z hz with rfl | h2 | h3'
    · exact absurd hz hrv
    · exact Or.inl h2
    · exact Or.inr h3'
  have hp_edges := cycle_deg2_both_edges hnd h3 hpL fun z hz => by
    rcases hnb_p z hz with rfl | h2 | h3'
    · exact absurd hz hrp
    · exact Or.inl h2
    · exact Or.inr h3'
  have hwb_last : hasCycleEdge L (wb[wb.length - 2]'(by omega)) q := by
    have hprop := wire_deg2_propagate hnd h3 wb hwb2
      (fun x hx => hS_mem x (List.mem_append_right _ hx)) hwb_int
      (by rw [hv]; exact hv_edges.2)
    rwa [hq] at hprop
  have hqq' : ¬ hasCycleEdge L q q' := by
    have hiff := cycle_deg3_iff_not_third hnd h3 hqL hq_ne3.symm hq_ne2.symm hq_ne1.symm
      (fun z hz => by
        rcases hnb_q z hz with h1 | h2 | h3'
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h2)
        · exact Or.inl h3')
      (hasCycleEdge_symm hwb_last)
    intro hc
    exact hiff.mp (hasCycleEdge_symm hp_edges.1) hc
  rcases hnot_all with ⟨y, hyL, hyS⟩
  refine cut_zero_absurd (fun x => (wa ++ wb).contains x)
    ⟨u, huL, List.contains_iff_mem.mpr (List.mem_append_left _ (hu ▸ List.getElem_mem _))⟩
    ⟨y, hyL, Bool.eq_false_iff.mpr fun h => hyS (List.contains_iff_mem.mp h)⟩ ?_
  intro x z hxS hzS hxz
  have hx' : x ∈ wa ++ wb := List.contains_iff_mem.mp hxS
  have hz' : z ∉ wa ++ wb := fun h => by
    rw [List.contains_iff_mem.mpr h] at hzS; exact Bool.noConfusion hzS
  rcases hS_bdry x z hx' hz' hxz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hru hxz
  · exact hrv hxz
  · exact hrp hxz
  · exact hqq' hxz

/-! ### Section 2: Cycle Opening, Parallel-Rail Splicing, and Ring Detours -/

/-- Rotate a cyclic list `C` starting at index `k < C.length`. -/
@[expose] def rotList {α : Type*} (C : List α) (k : ℕ) : List α :=
  C.drop k ++ C.take k

private theorem rotList_length {α : Type*} (C : List α) (k : ℕ) :
    (rotList C k).length = C.length := by
  simp [rotList]; omega

private theorem rotList_mem {α : Type*} (C : List α) (k : ℕ) (x : α) :
    x ∈ rotList C k ↔ x ∈ C := by
  simp only [rotList, List.mem_append]
  have h := List.take_append_drop k C
  constructor
  · rintro (h1 | h2)
    · rw [← h]; exact List.mem_append_right _ h1
    · rw [← h]; exact List.mem_append_left _ h2
  · intro hx
    rw [← h, List.mem_append] at hx
    exact hx.symm

private theorem rotList_nodup {α : Type*} {C : List α} (hnd : C.Nodup) (k : ℕ) :
    (rotList C k).Nodup := by
  have h := List.take_append_drop k C
  rw [← h, List.nodup_append] at hnd
  rw [rotList, List.nodup_append]
  exact ⟨hnd.2.1, hnd.1, fun a ha b hb hEq => hnd.2.2 b hb a ha hEq.symm⟩

private theorem rotList_getElem {α : Type*} (C : List α) (k : ℕ) (hk : k < C.length)
    (i : ℕ) (hi : i < (rotList C k).length) :
    (rotList C k)[i]'hi = C[(k + i) % C.length]'(Nat.mod_lt _ (by omega)) := by
  have hlen : (rotList C k).length = C.length := rotList_length C k
  have hd_len : (C.drop k).length = C.length - k := by simp
  by_cases hlt : i < C.length - k
  · simp only [rotList]
    rw [List.getElem_append_left (by omega), List.getElem_drop]
    have hmod : (k + i) % C.length = k + i := Nat.mod_eq_of_lt (by omega)
    simp only [hmod]
  · simp only [rotList]
    rw [List.getElem_append_right (by omega), List.getElem_take]
    have hmod : (k + i) % C.length = i - (C.length - k) := by
      have h1 : k + i = C.length + (i - (C.length - k)) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    simp only [hmod, hd_len]

private theorem mem_pathEdges_of_getElem (l : List (ℤ × ℤ)) (i : ℕ) (hi : i + 1 < l.length) :
    (l[i]'(by omega), l[i + 1]'hi) ∈ pathEdges l := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x t ih =>
    cases t with
    | nil => simp at hi
    | cons y t' =>
      cases i with
      | zero => simp
      | succ m => exact List.mem_cons_of_mem _ (ih m (by simpa using hi))

private theorem list_getElem_congr {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by
  subst h; rfl

private theorem hasCycleEdge_reverse {C : List (ℤ × ℤ)} {u v : ℤ × ℤ}
    (h : hasCycleEdge C u v) : hasCycleEdge C.reverse u v := by
  have hlen : C.reverse.length = C.length := List.length_reverse
  have hrev_step : ∀ (j : ℕ) (hj : j < C.length),
      ∃ (k : ℕ) (hk : k < C.reverse.length),
        C.reverse[k]'hk = C[(j + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∧
        C.reverse[(k + 1) % C.reverse.length]'(Nat.mod_lt _ (by omega)) = C[j]'hj := by
    intro j hj
    by_cases hj1 : j + 1 < C.length
    · refine ⟨C.length - 1 - (j + 1), by rw [hlen]; omega, ?_, ?_⟩
      · rw [List.getElem_reverse]
        exact list_getElem_congr _ _ (by rw [Nat.mod_eq_of_lt hj1]; omega)
      · rw [List.getElem_reverse]
        exact list_getElem_congr _ _
          (by rw [hlen, Nat.mod_eq_of_lt (by omega)]; omega)
    · have hjl : j + 1 = C.length := by omega
      refine ⟨C.length - 1, by rw [hlen]; omega, ?_, ?_⟩
      · rw [List.getElem_reverse]
        exact list_getElem_congr _ _ (by rw [hjl, Nat.mod_self]; omega)
      · rw [List.getElem_reverse]
        exact list_getElem_congr _ _
          (by rw [hlen, Nat.sub_add_cancel (by omega), Nat.mod_self]; omega)
  rcases h with ⟨j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · rcases hrev_step j hj with ⟨k, hk, hk1, hk2⟩
    exact ⟨k, hk, Or.inr ⟨hk1.trans h2, hk2.trans h1⟩⟩
  · rcases hrev_step j hj with ⟨k, hk, hk1, hk2⟩
    exact ⟨k, hk, Or.inl ⟨hk1.trans h2, hk2.trans h1⟩⟩

/-- Open a cyclic list `C` at consecutive edge `(a, b)` into a Hamiltonian path `P` starting at
`b` and ending at `a`, preserving all other consecutive undirected edges of `C`. -/
theorem cyclic_open_at_edge {C : List (ℤ × ℤ)} {adj : ℤ × ℤ → ℤ × ℤ → Prop}
    (hsym : ∀ u v, adj u v → adj v u)
    (hnd : C.Nodup) (h3 : 3 ≤ C.length)
    (hstep : ∀ (i : ℕ) (hi : i < C.length),
      adj (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega))))
    {a b : ℤ × ℤ} (hab : hasCycleEdge C a b) :
    ∃ P : List (ℤ × ℤ), P.Nodup ∧ P.length = C.length ∧
      (∀ x, x ∈ P ↔ x ∈ C) ∧
      P.head? = some b ∧ P.getLast? = some a ∧
      (∀ (i : ℕ) (hi : i + 1 < P.length), adj (P[i]'(by omega)) (P[i + 1]'hi)) ∧
      (∀ u v, hasCycleEdge C u v →
        ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) →
        (u, v) ∈ pathEdges P ∨ (v, u) ∈ pathEdges P) := by
  have open_fwd : ∀ (D : List (ℤ × ℤ)), D.Nodup → 3 ≤ D.length →
      (∀ (i : ℕ) (hi : i < D.length),
        adj (D[i]'hi) (D[(i + 1) % D.length]'(Nat.mod_lt _ (by omega)))) →
      ∀ (k : ℕ) (hk : k < D.length),
        D[k]'hk = a → D[(k + 1) % D.length]'(Nat.mod_lt _ (by omega)) = b →
      ∃ P : List (ℤ × ℤ), P.Nodup ∧ P.length = D.length ∧
        (∀ x, x ∈ P ↔ x ∈ D) ∧
        P.head? = some b ∧ P.getLast? = some a ∧
        (∀ (i : ℕ) (hi : i + 1 < P.length), adj (P[i]'(by omega)) (P[i + 1]'hi)) ∧
        (∀ u v, hasCycleEdge D u v →
          ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) →
          (u, v) ∈ pathEdges P ∨ (v, u) ∈ pathEdges P) := by
    intro D hDnd hD3 hDstep k hk hka hkb
    let s := (k + 1) % D.length
    have hs : s < D.length := Nat.mod_lt _ (by omega)
    let P := rotList D s
    have hPlen : P.length = D.length := rotList_length D s
    have hPne : P ≠ [] := by intro h; rw [h] at hPlen; simp at hPlen; omega
    have hPget : ∀ (i : ℕ) (hi : i < P.length),
        P[i]'hi = D[(s + i) % D.length]'(Nat.mod_lt _ (by omega)) :=
      rotList_getElem D s hs
    have hmod_step : ∀ i : ℕ, ((s + i) % D.length + 1) % D.length = (s + (i + 1)) % D.length := by
      intro i; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
    have hidx_map : ∀ (j : ℕ) (hj : j < D.length), j ≠ k →
        let idx := (j + D.length - s) % D.length
        idx + 1 < P.length ∧ (s + idx) % D.length = j ∧
        (s + (idx + 1)) % D.length = (j + 1) % D.length := by
      intro j hj hjk
      let idx := (j + D.length - s) % D.length
      have hsi : (s + idx) % D.length = j := by
        by_cases hjs : s ≤ j
        · have h2 : idx = j - s := by
            have h3' : j + D.length - s = D.length + (j - s) := by omega
            rw [show idx = (j + D.length - s) % D.length from rfl, h3', Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
          rw [h2, Nat.add_sub_cancel' hjs, Nat.mod_eq_of_lt hj]
        · have h2 : idx = j + D.length - s := Nat.mod_eq_of_lt (by omega)
          rw [h2, show s + (j + D.length - s) = D.length + j by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt hj]
      have hsi1 : (s + (idx + 1)) % D.length = (j + 1) % D.length := by
        rw [← hmod_step idx, hsi]
      have hidx_lt : idx + 1 < P.length := by
        have h1 : idx < D.length := Nat.mod_lt _ (by omega)
        by_contra hge
        have hidx_eq : idx = D.length - 1 := by omega
        have hlast_s : (s + (D.length - 1)) % D.length = k := by
          by_cases hk1 : k + 1 < D.length
          · have hs' : s = k + 1 := Nat.mod_eq_of_lt hk1
            rw [hs', show k + 1 + (D.length - 1) = D.length + k by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt hk]
          · have hkl : k + 1 = D.length := by omega
            have hs' : s = 0 := by simp [s, hkl]
            rw [hs', Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
        rw [hidx_eq, hlast_s] at hsi
        exact hjk hsi.symm
      exact ⟨hidx_lt, hsi, hsi1⟩
    refine ⟨P, rotList_nodup hDnd s, hPlen, rotList_mem D s, ?_, ?_, ?_, ?_⟩
    · rw [List.head?_eq_some_head hPne, List.head_eq_getElem hPne, hPget 0 (by omega)]
      simp only [Nat.add_zero, Nat.mod_eq_of_lt hs, s, hkb]
    · rw [List.getLast?_eq_some_getLast hPne, List.getLast_eq_getElem hPne,
        hPget (P.length - 1) (by omega)]
      have hlast_mod : (s + (P.length - 1)) % D.length = k := by
        rw [hPlen]
        by_cases hk1 : k + 1 < D.length
        · have hs' : s = k + 1 := Nat.mod_eq_of_lt hk1
          rw [hs', show k + 1 + (D.length - 1) = D.length + k by omega, Nat.add_mod_left,
            Nat.mod_eq_of_lt hk]
        · have hkl : k + 1 = D.length := by omega
          have hs' : s = 0 := by simp [s, hkl]
          rw [hs', Nat.zero_add, Nat.mod_eq_of_lt (by omega)]; omega
      simp only [hlast_mod, hka]
    · intro i hi
      rw [hPget i (by omega), hPget (i + 1) hi]
      simpa only [hmod_step i] using hDstep ((s + i) % D.length) (Nat.mod_lt _ (by omega))
    · intro u v huv hne
      rcases huv with ⟨j, hj, ⟨hju, hjv⟩ | ⟨hjv, hju⟩⟩
      · have hjk : j ≠ k := by
          intro hEq; subst hEq; exact hne (Or.inl ⟨hju.symm.trans hka, hjv.symm.trans hkb⟩)
        rcases hidx_map j hj hjk with ⟨hlt, hsi, hsi1⟩
        left
        have hpm := mem_pathEdges_of_getElem P ((j + D.length - s) % D.length) hlt
        rw [hPget _ (by omega), hPget _ hlt] at hpm
        simpa only [hsi, hsi1, hju, hjv] using hpm
      · have hjk : j ≠ k := by
          intro hEq; subst hEq; exact hne (Or.inr ⟨hju.symm.trans hkb, hjv.symm.trans hka⟩)
        rcases hidx_map j hj hjk with ⟨hlt, hsi, hsi1⟩
        right
        have hpm := mem_pathEdges_of_getElem P ((j + D.length - s) % D.length) hlt
        rw [hPget _ (by omega), hPget _ hlt] at hpm
        simpa only [hsi, hsi1, hju, hjv] using hpm
  rcases hab with ⟨k, hk, ⟨hka, hkb⟩ | ⟨hkb, hka⟩⟩
  · exact open_fwd C hnd h3 hstep k hk hka hkb
  · have hRnd : C.reverse.Nodup := List.nodup_reverse.mpr hnd
    have hRlen : C.reverse.length = C.length := List.length_reverse
    have hRstep : ∀ (i : ℕ) (hi : i < C.reverse.length),
        adj (C.reverse[i]'hi)
          (C.reverse[(i + 1) % C.reverse.length]'(Nat.mod_lt _ (by omega))) := by
      intro i hi
      rw [List.getElem_reverse, List.getElem_reverse]
      by_cases hi1 : i + 1 < C.length
      · have hst := hsym _ _ (hstep (C.length - 1 - (i + 1)) (by omega))
        have he1 : C[C.length - 1 - i]'(by omega) =
            C[(C.length - 1 - (i + 1) + 1) % C.length]'(Nat.mod_lt _ (by omega)) :=
          list_getElem_congr _ _ (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
        have he2 : C[C.length - 1 - (i + 1) % C.reverse.length]'(by omega) =
            C[C.length - 1 - (i + 1)]'(by omega) :=
          list_getElem_congr _ _ (by rw [hRlen, Nat.mod_eq_of_lt hi1])
        rwa [he1, he2]
      · have hil : i + 1 = C.length := by omega
        have hst := hsym _ _ (hstep (C.length - 1) (by omega))
        have he1 : C[C.length - 1 - i]'(by omega) =
            C[(C.length - 1 + 1) % C.length]'(Nat.mod_lt _ (by omega)) :=
          list_getElem_congr _ _ (by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]; omega)
        have he2 : C[C.length - 1 - (i + 1) % C.reverse.length]'(by omega) =
            C[C.length - 1]'(by omega) :=
          list_getElem_congr _ _ (by rw [hRlen, hil, Nat.mod_self]; omega)
        rwa [he1, he2]
    have hRab : ∃ k' : ℕ, ∃ hk' : k' < C.reverse.length,
        C.reverse[k']'hk' = a ∧
        C.reverse[(k' + 1) % C.reverse.length]'(Nat.mod_lt _ (by omega)) = b := by
      by_cases hk1 : k + 1 < C.length
      · refine ⟨C.length - 1 - (k + 1), by rw [hRlen]; omega, ?_, ?_⟩
        · rw [List.getElem_reverse]
          exact (list_getElem_congr _ _ (by rw [Nat.mod_eq_of_lt hk1]; omega)).trans hka
        · rw [List.getElem_reverse]
          exact (list_getElem_congr _ _
            (by rw [hRlen, Nat.mod_eq_of_lt (by omega)]; omega)).trans hkb
      · have hkl : k + 1 = C.length := by omega
        refine ⟨C.length - 1, by rw [hRlen]; omega, ?_, ?_⟩
        · rw [List.getElem_reverse]
          exact (list_getElem_congr _ _ (by rw [hkl, Nat.mod_self]; omega)).trans hka
        · rw [List.getElem_reverse]
          exact (list_getElem_congr _ _
            (by rw [hRlen, Nat.sub_add_cancel (by omega), Nat.mod_self]; omega)).trans hkb
    rcases hRab with ⟨k', hk', hk'a, hk'b⟩
    rcases open_fwd C.reverse hRnd (by omega) hRstep k' hk' hk'a hk'b with
      ⟨P, hPnd, hPlen, hPmem, hPhd, hPlast, hPstep, hPpres⟩
    exact ⟨P, hPnd, hPlen.trans hRlen, fun x => (hPmem x).trans List.mem_reverse, hPhd, hPlast,
      hPstep, fun u v huv hne => hPpres u v (hasCycleEdge_reverse huv) hne⟩

private theorem hasCycleEdge_of_mem_pathEdges_append {A B C : List (ℤ × ℤ)}
    {u v : ℤ × ℤ} (h : (u, v) ∈ pathEdges B) :
    hasCycleEdge (A ++ B ++ C) u v := by
  have hidx : ∀ (l : List (ℤ × ℤ)), (u, v) ∈ pathEdges l →
      ∃ (i : ℕ) (hi : i + 1 < l.length), l[i]'(by omega) = u ∧ l[i + 1]'hi = v := by
    intro l hl
    induction l with
    | nil => simp at hl
    | cons x t ih =>
      cases t with
      | nil => simp at hl
      | cons y t' =>
        simp only [pathEdges_cons_cons, List.mem_cons, Prod.mk.injEq] at hl
        rcases hl with ⟨rfl, rfl⟩ | hrest
        · exact ⟨0, by simp, rfl, rfl⟩
        · rcases ih hrest with ⟨j, hj, h1, h2⟩
          exact ⟨j + 1, by simpa using Nat.succ_lt_succ hj, h1, h2⟩
  rcases hidx B h with ⟨i, hi, hu, hv⟩
  refine ⟨A.length + i, by simp; omega, Or.inl ⟨?_, ?_⟩⟩
  · have hlt1 : A.length + i < (A ++ B).length := by simp; omega
    rw [List.getElem_append_left hlt1, List.getElem_append_right (by omega)]
    simpa only [Nat.add_sub_cancel_left] using hu
  · have hlt : A.length + i + 1 < (A ++ B ++ C).length := by simp; omega
    have hlt2 : A.length + i + 1 < (A ++ B).length := by simp; omega
    simp only [Nat.mod_eq_of_lt hlt]
    rw [List.getElem_append_left hlt2, List.getElem_append_right (by omega)]
    simpa only [show A.length + i + 1 - A.length = i + 1 by omega] using hv

private theorem chain_append_adj {adj : ℤ × ℤ → ℤ × ℤ → Prop} (A B : List (ℤ × ℤ))
    (hA : ∀ (i : ℕ) (hi : i + 1 < A.length), adj (A[i]'(by omega)) (A[i + 1]'hi))
    (hB : ∀ (i : ℕ) (hi : i + 1 < B.length), adj (B[i]'(by omega)) (B[i + 1]'hi))
    (hseam : ∀ x y, A.getLast? = some x → B.head? = some y → adj x y) :
    ∀ (i : ℕ) (hi : i + 1 < (A ++ B).length),
      adj ((A ++ B)[i]'(by omega)) ((A ++ B)[i + 1]'hi) := by
  intro i hi
  by_cases h1 : i + 1 < A.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left h1]
    exact hA i h1
  · by_cases h2 : i < A.length
    · have hAne : A ≠ [] := by intro h; rw [h] at h2; simp at h2
      have hBne : B ≠ [] := by intro h; simp [h] at hi; omega
      rw [List.getElem_append_left h2, List.getElem_append_right (by omega)]
      have h0 : i + 1 - A.length = 0 := by omega
      simp only [h0]
      refine hseam _ _ ?_ ?_
      · rw [List.getLast?_eq_some_getLast hAne, List.getLast_eq_getElem hAne]
        congr 1; congr 1; omega
      · rw [List.head?_eq_some_head hBne, List.head_eq_getElem hBne]
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hs : i + 1 - A.length = (i - A.length) + 1 := by omega
      simp only [hs]
      exact hB (i - A.length) (by simp at hi; omega)

private theorem decomp_endpoints {R : List (ℤ × ℤ)} {x y : ℤ × ℤ} (hlen : 2 ≤ R.length)
    (hhd : R.head? = some x) (hlast : R.getLast? = some y) :
    R = [x] ++ R.tail.dropLast ++ [y] := by
  cases R with
  | nil => simp at hlen
  | cons r0 rs =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    cases rs with
    | nil => simp at hlen
    | cons r1 rs' =>
      have hrs_ne : r1 :: rs' ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hrs_ne] at hlast
      have hrlast : (r1 :: rs').getLast hrs_ne = y := Option.some.inj hlast
      rw [List.tail_cons, List.singleton_append, List.cons_append]
      have hdl := List.dropLast_append_getLast hrs_ne
      rw [hrlast] at hdl
      exact congrArg (r0 :: ·) hdl.symm

private theorem list_getElem_eq_of_eq {α : Type*} {A B : List α} (h : A = B) (k : ℕ)
    (hk : k < A.length) : A[k]'hk = B[k]'(h ▸ hk) := by
  subst h; rfl

private theorem chain_interior_steps {adj : ℤ × ℤ → ℤ × ℤ → Prop}
    {R : List (ℤ × ℤ)} {x y : ℤ × ℤ}
    (hlen : 2 ≤ R.length) (hhd : R.head? = some x) (hlast : R.getLast? = some y)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < R.length), adj (R[i]'(by omega)) (R[i + 1]'hi)) :
    let I := R.tail.dropLast
    (∀ (i : ℕ) (hi : i + 1 < I.length), adj (I[i]'(by omega)) (I[i + 1]'hi)) ∧
    (I = [] → adj x y) ∧
    (∀ z, I.head? = some z → adj x z) ∧
    (∀ z, I.getLast? = some z → adj z y) := by
  intro I
  have hReq : R = x :: (I ++ [y]) := by
    have h0 := decomp_endpoints hlen hhd hlast
    rwa [List.singleton_append, List.cons_append] at h0
  have hRlen : R.length = I.length + 2 := by rw [hReq]; simp
  have hget : ∀ (k : ℕ) (hk : k < R.length),
      R[k]'hk = (x :: (I ++ [y]))[k]'(hReq ▸ hk) := fun k hk => list_getElem_eq_of_eq hReq k hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    have hst := hstep (i + 1) (by omega)
    rw [hget (i + 1) (by omega), hget (i + 2) (by omega)] at hst
    simpa only [List.getElem_cons_succ, List.getElem_append_left (show i < I.length by omega),
      List.getElem_append_left hi] using hst
  · intro hInil
    have hst := hstep 0 (by omega)
    rw [hget 0 (by omega), hget 1 (by omega)] at hst
    simpa only [hInil, List.nil_append, List.getElem_cons_zero, List.getElem_cons_succ] using hst
  · intro z hz
    have hIne : I ≠ [] := by intro h; rw [h] at hz; simp at hz
    have hpos : 0 < I.length := List.length_pos_of_ne_nil hIne
    have hz0 : I[0]'hpos = z := by
      rw [List.head?_eq_some_head hIne, List.head_eq_getElem hIne] at hz
      exact Option.some.inj hz
    have hst := hstep 0 (by omega)
    rw [hget 0 (by omega), hget 1 (by omega)] at hst
    simpa only [List.getElem_cons_zero, List.getElem_cons_succ,
      List.getElem_append_left hpos, hz0] using hst
  · intro z hz
    have hIne : I ≠ [] := by intro h; rw [h] at hz; simp at hz
    have hpos : 0 < I.length := List.length_pos_of_ne_nil hIne
    have hzL : I[I.length - 1]'(by omega) = z := by
      rw [List.getLast?_eq_some_getLast hIne, List.getLast_eq_getElem hIne] at hz
      exact Option.some.inj hz
    have hst := hstep I.length (by omega)
    rw [hget I.length (by omega), hget (I.length + 1) (by omega)] at hst
    have hg1 : (x :: (I ++ [y]))[I.length]'(by simp) = z := by
      have h1 : I.length = (I.length - 1) + 1 := by omega
      rw [list_getElem_congr (j := (I.length - 1) + 1) (by simp) (by simp) h1,
        List.getElem_cons_succ, List.getElem_append_left (by omega), hzL]
    have hg2 : (x :: (I ++ [y]))[I.length + 1]'(by simp) = y := by
      rw [List.getElem_cons_succ, List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
    rwa [hg1, hg2] at hst

/-- Generic cycle-splicing theorem: splicing two vertex-disjoint cycles `C1` and `C2` across
consecutive edges `(a, b) ∈ C1` and `(c, d) ∈ C2` via two vertex-disjoint rails `R1` (`a → c`)
and `R2` (`b → d`) produces a single cycle `M` covering `C1 ∪ C2 ∪ int(R1) ∪ int(R2)` and
preserving every other consecutive undirected edge of `C1` and `C2`. -/
theorem cyclic_splice_two {adj : ℤ × ℤ → ℤ × ℤ → Prop}
    (hsym : ∀ u v, adj u v → adj v u)
    {C1 C2 R1 R2 : List (ℤ × ℤ)} {a b c d : ℤ × ℤ}
    (h1nd : C1.Nodup) (h13 : 3 ≤ C1.length)
    (h1step : ∀ (i : ℕ) (hi : i < C1.length),
      adj (C1[i]'hi) (C1[(i + 1) % C1.length]'(Nat.mod_lt _ (by omega))))
    (h2nd : C2.Nodup) (h23 : 3 ≤ C2.length)
    (h2step : ∀ (i : ℕ) (hi : i < C2.length),
      adj (C2[i]'hi) (C2[(i + 1) % C2.length]'(Nat.mod_lt _ (by omega))))
    (h12_disj : ∀ x ∈ C1, x ∉ C2)
    (hab : hasCycleEdge C1 a b) (hcd : hasCycleEdge C2 c d)
    (hR1_nd : R1.Nodup) (hR1_hd : R1.head? = some a) (hR1_last : R1.getLast? = some c)
    (hR1_step : ∀ (i : ℕ) (hi : i + 1 < R1.length), adj (R1[i]'(by omega)) (R1[i + 1]'hi))
    (hR2_nd : R2.Nodup) (hR2_hd : R2.head? = some b) (hR2_last : R2.getLast? = some d)
    (hR2_step : ∀ (i : ℕ) (hi : i + 1 < R2.length), adj (R2[i]'(by omega)) (R2[i + 1]'hi))
    (hR1_len : 2 ≤ R1.length) (hR2_len : 2 ≤ R2.length)
    (hR1_disj1 : ∀ x ∈ R1.tail.dropLast, x ∉ C1)
    (hR1_disj2 : ∀ x ∈ R1.tail.dropLast, x ∉ C2)
    (hR2_disj1 : ∀ x ∈ R2.tail.dropLast, x ∉ C1)
    (hR2_disj2 : ∀ x ∈ R2.tail.dropLast, x ∉ C2)
    (hR12_disj : ∀ x ∈ R1.tail.dropLast, x ∉ R2.tail.dropLast) :
    ∃ M : List (ℤ × ℤ), M.Nodup ∧ 3 ≤ M.length ∧
      (∀ x, x ∈ M ↔ x ∈ C1 ∨ x ∈ C2 ∨ x ∈ R1.tail.dropLast ∨ x ∈ R2.tail.dropLast) ∧
      (∀ (i : ℕ) (hi : i < M.length),
        adj (M[i]'hi) (M[(i + 1) % M.length]'(Nat.mod_lt _ (by omega)))) ∧
      (∀ u v, hasCycleEdge C1 u v → ¬ ((u = a ∧ v = b) ∨ (u = b ∧ v = a)) →
        hasCycleEdge M u v) ∧
      (∀ u v, hasCycleEdge C2 u v → ¬ ((u = c ∧ v = d) ∨ (u = d ∧ v = c)) →
        hasCycleEdge M u v) := by
  obtain ⟨P1, hP1nd, hP1len, hP1mem, hP1hd, hP1last, hP1step, hP1pres⟩ :=
    cyclic_open_at_edge hsym h1nd h13 h1step hab
  obtain ⟨P2, hP2nd, hP2len, hP2mem, hP2hd, hP2last, hP2step, hP2pres⟩ :=
    cyclic_open_at_edge hsym h2nd h23 h2step (hasCycleEdge_symm hcd)
  let I1 := R1.tail.dropLast
  let I2 := R2.tail.dropLast.reverse
  have hR1_eq := decomp_endpoints hR1_len hR1_hd hR1_last
  have hR2_eq := decomp_endpoints hR2_len hR2_hd hR2_last
  have hI1_nd : I1.Nodup := by
    have := hR1_nd; rw [hR1_eq, List.nodup_append, List.nodup_append] at this; exact this.1.2.1
  have hI2_nd : I2.Nodup := by
    have := hR2_nd; rw [hR2_eq, List.nodup_append, List.nodup_append] at this
    exact List.nodup_reverse.mpr this.1.2.1
  let M := P1 ++ I1 ++ P2 ++ I2
  have hM_mem : ∀ x, x ∈ M ↔ x ∈ C1 ∨ x ∈ C2 ∨ x ∈ R1.tail.dropLast ∨ x ∈ R2.tail.dropLast := by
    intro x; simp only [M, I1, I2, List.mem_append, hP1mem, hP2mem, List.mem_reverse]; tauto
  have hM_nd : M.Nodup := by
    simp only [M, List.nodup_append]
    refine ⟨⟨⟨hP1nd, hI1_nd, fun x hx y hy hEq => hR1_disj1 y hy ((hP1mem y).mp (hEq ▸ hx))⟩,
      hP2nd, fun x hx y hy hEq => ?_⟩, hI2_nd, fun x hx y hy hEq => ?_⟩
    · subst hEq
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact h12_disj x ((hP1mem x).mp hx1) ((hP2mem x).mp hy)
      · exact hR1_disj2 x hx2 ((hP2mem x).mp hy)
    · subst hEq
      rw [List.mem_reverse] at hy
      rcases List.mem_append.mp hx with hx12 | hx3
      · rcases List.mem_append.mp hx12 with hx1 | hx2
        · exact hR2_disj1 x hy ((hP1mem x).mp hx1)
        · exact hR12_disj x hx2 hy
      · exact hR2_disj2 x hy ((hP2mem x).mp hx3)
  have hM3 : 3 ≤ M.length := by simp only [M, List.length_append]; omega
  obtain ⟨hI1_step, hI1_nil, hI1_hd, hI1_last⟩ :=
    chain_interior_steps hR1_len hR1_hd hR1_last hR1_step
  obtain ⟨hI2_raw_step, hI2_nil, hI2_hd, hI2_last⟩ :=
    chain_interior_steps hR2_len hR2_hd hR2_last hR2_step
  have hI2_step : ∀ (i : ℕ) (hi : i + 1 < I2.length), adj (I2[i]'(by omega)) (I2[i + 1]'hi) := by
    intro i hi
    simp only [I2, List.getElem_reverse]
    have hlen : I2.length = R2.tail.dropLast.length := List.length_reverse
    have hst := hsym _ _ (hI2_raw_step (R2.tail.dropLast.length - 1 - (i + 1)) (by omega))
    have heq : R2.tail.dropLast[R2.tail.dropLast.length - 1 - i]'(by omega) =
        R2.tail.dropLast[R2.tail.dropLast.length - 1 - (i + 1) + 1]'(by omega) :=
      list_getElem_congr _ _ (by omega)
    rwa [heq]
  have hP1ne : P1 ≠ [] := by intro h; rw [h] at hP1len; simp at hP1len; omega
  have hP2ne : P2 ≠ [] := by intro h; rw [h] at hP2len; simp at hP2len; omega
  have hP1I1_step : ∀ (i : ℕ) (hi : i + 1 < (P1 ++ I1).length),
      adj ((P1 ++ I1)[i]'(by omega)) ((P1 ++ I1)[i + 1]'hi) := by
    apply chain_append_adj P1 I1 hP1step hI1_step
    intro x y hx hy
    rw [hP1last] at hx; obtain rfl := Option.some.inj hx
    exact hI1_hd y hy
  have hP1I1P2_step : ∀ (i : ℕ) (hi : i + 1 < (P1 ++ I1 ++ P2).length),
      adj ((P1 ++ I1 ++ P2)[i]'(by omega)) ((P1 ++ I1 ++ P2)[i + 1]'hi) := by
    apply chain_append_adj (P1 ++ I1) P2 hP1I1_step hP2step
    intro x y hx hy
    rw [hP2hd] at hy; obtain rfl := Option.some.inj hy
    cases hI1 : I1 with
    | nil =>
      rw [hI1, List.append_nil, hP1last] at hx; obtain rfl := Option.some.inj hx
      exact hI1_nil hI1
    | cons z zs =>
      rw [List.getLast?_append_of_ne_nil _ (by rw [hI1]; exact List.cons_ne_nil _ _)] at hx
      exact hI1_last x hx
  have hM_chain : ∀ (i : ℕ) (hi : i + 1 < M.length),
      adj (M[i]'(by omega)) (M[i + 1]'hi) := by
    apply chain_append_adj (P1 ++ I1 ++ P2) I2 hP1I1P2_step hI2_step
    intro x y hx hy
    rw [List.getLast?_append_of_ne_nil _ hP2ne, hP2last] at hx
    obtain rfl := Option.some.inj hx
    rw [show I2 = R2.tail.dropLast.reverse from rfl, List.head?_reverse] at hy
    exact hsym _ _ (hI2_last y hy)
  have hM_wrap : ∀ (i : ℕ) (hi : i < M.length),
      adj (M[i]'hi) (M[(i + 1) % M.length]'(Nat.mod_lt _ (by omega))) := by
    intro i hi
    by_cases hlt : i + 1 < M.length
    · simpa only [Nat.mod_eq_of_lt hlt] using hM_chain i hlt
    · have hi_eq : i + 1 = M.length := by omega
      have hm0 : (i + 1) % M.length = 0 := by rw [hi_eq, Nat.mod_self]
      simp only [hm0]
      have hMne : M ≠ [] := by intro h; rw [h] at hM3; simp at hM3
      have hM0 : M[0]'(by omega) = b := by
        have h1 : M.head? = some (M[0]'(by omega)) := by
          rw [List.head?_eq_some_head hMne, List.head_eq_getElem hMne]
        have h2 : M.head? = some b := by
          simp only [M, List.append_assoc]
          rw [List.head?_append_of_ne_nil _ hP1ne, hP1hd]
        exact Option.some.inj (h1.symm.trans h2)
      rw [hM0]
      cases hI2 : R2.tail.dropLast with
      | nil =>
        have hMi : M[i]'hi = d := by
          have h1 : M.getLast? = some (M[i]'hi) := by
            rw [List.getLast?_eq_some_getLast hMne, List.getLast_eq_getElem hMne]
            congr 1; congr 1; omega
          have h2 : M.getLast? = some d := by
            simp only [M, I2, hI2, List.reverse_nil, List.append_nil]
            rw [List.getLast?_append_of_ne_nil _ hP2ne, hP2last]
          exact Option.some.inj (h1.symm.trans h2)
        rw [hMi]
        exact hsym _ _ (hI2_nil hI2)
      | cons z zs =>
        have hI2ne : I2 ≠ [] := by simp [I2, hI2]
        have hMi : M[i]'hi = z := by
          have h1 : M.getLast? = some (M[i]'hi) := by
            rw [List.getLast?_eq_some_getLast hMne, List.getLast_eq_getElem hMne]
            congr 1; congr 1; omega
          have h2 : M.getLast? = some z := by
            simp only [M]
            rw [List.getLast?_append_of_ne_nil _ hI2ne]
            simp [I2, hI2]
          exact Option.some.inj (h1.symm.trans h2)
        rw [hMi]
        exact hsym _ _ (hI2_hd z (by simp [hI2]))
  refine ⟨M, hM_nd, hM3, hM_mem, hM_wrap, ?_, ?_⟩
  · intro u v huv hne
    rcases hP1pres u v huv hne with h | h
    · have := hasCycleEdge_of_mem_pathEdges_append (A := []) (B := P1) (C := I1 ++ P2 ++ I2) h
      simpa only [List.nil_append, List.append_assoc, M] using this
    · have := hasCycleEdge_of_mem_pathEdges_append (A := []) (B := P1) (C := I1 ++ P2 ++ I2) h
      exact hasCycleEdge_symm (by simpa only [List.nil_append, List.append_assoc, M] using this)
  · intro u v huv hne
    have hne' : ¬ ((u = d ∧ v = c) ∨ (u = c ∧ v = d)) := fun h => hne h.symm
    rcases hP2pres u v huv hne' with h | h
    · exact hasCycleEdge_of_mem_pathEdges_append (A := P1 ++ I1) (B := P2) (C := I2) h
    · exact hasCycleEdge_symm
        (hasCycleEdge_of_mem_pathEdges_append (A := P1 ++ I1) (B := P2) (C := I2) h)

/-- Build the global cyclic list of a vertex tile's outer ring `∂([5..18]²)` at `cell`, splicing
in detour `detour s g` across each slot `(s, g)` (`g = false` for `7-8`, `g = true` for `15-16`). -/
@[expose] def ringCycleWithDetours (cell : ℤ × ℤ)
    (detour : Fin 4 → Bool → List (ℤ × ℤ)) : List (ℤ × ℤ) :=
  let sideSeg (s : Fin 4) : List (ℤ × ℤ) :=
    let pt (p : ℤ × ℤ) := shiftCell cell (rotCell s p)
    let a1 := (segPts (18, 5) (18, 7)).map pt
    let d0 := (detour s false).tail
    let a2 := (segPts (18, 8) (18, 15)).tail.map pt
    let d1 := (detour s true).tail
    let a3 := (segPts (18, 16) (18, 17)).tail.map pt
    a1 ++ d0 ++ a2 ++ d1 ++ a3
  ([0, 1, 2, 3] : List (Fin 4)).flatMap sideSeg

/-- `ringCycleWithDetours` covers the shifted `ringVerts` plus all detour interiors, is `Nodup`,
has every consecutive step in `adj`, and retains every untouched slot as a cycle edge. -/
theorem ringCycleWithDetours_ok {adj : ℤ × ℤ → ℤ × ℤ → Prop}
    (cell : ℤ × ℤ) (detour : Fin 4 → Bool → List (ℤ × ℤ))
    (hring_adj : ∀ (s : Fin 4) (e : (ℤ × ℤ) × (ℤ × ℤ)),
      e ∈ pathEdges (segPts (18, 5) (18, 7)) ++ pathEdges (segPts (18, 8) (18, 15)) ++
          pathEdges (segPts (18, 16) (18, 18)) →
      adj (shiftCell cell (rotCell s e.1)) (shiftCell cell (rotCell s e.2)))
    (hd_ok : ∀ (s : Fin 4) (g : Bool),
      let (y0, y1) : ℤ × ℤ := if g then (15, 16) else (7, 8)
      (detour s g).Nodup ∧ 2 ≤ (detour s g).length ∧
      (detour s g).head? = some (shiftCell cell (rotCell s (18, y0))) ∧
      (detour s g).getLast? = some (shiftCell cell (rotCell s (18, y1))) ∧
      (∀ (i : ℕ) (hi : i + 1 < (detour s g).length),
        adj ((detour s g)[i]'(by omega)) ((detour s g)[i + 1]'hi)) ∧
      (∀ p ∈ (detour s g).tail.dropLast, p ∉ ringVerts.map (shiftCell cell)))
    (hd_disj : ∀ s1 g1 s2 g2, (s1, g1) ≠ (s2, g2) →
      ∀ p ∈ (detour s1 g1).tail.dropLast, p ∉ (detour s2 g2).tail.dropLast) :
    let C := ringCycleWithDetours cell detour
    C.Nodup ∧ 3 ≤ C.length ∧
    (∀ p, p ∈ C ↔ p ∈ ringVerts.map (shiftCell cell) ∨
      ∃ (s : Fin 4) (g : Bool), p ∈ (detour s g).tail.dropLast) ∧
    (∀ (i : ℕ) (hi : i < C.length),
      adj (C[i]'hi) (C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)))) ∧
    (∀ (s : Fin 4) (g : Bool),
      let (y0, y1) : ℤ × ℤ := if g then (15, 16) else (7, 8)
      detour s g = [shiftCell cell (rotCell s (18, y0)), shiftCell cell (rotCell s (18, y1))] →
      hasCycleEdge C (shiftCell cell (rotCell s (18, y0)))
        (shiftCell cell (rotCell s (18, y1)))) := by
  dsimp only
  let pt (s : Fin 4) (p : ℤ × ℤ) := shiftCell cell (rotCell s p)
  let I (s : Fin 4) (g : Bool) := (detour s g).tail.dropLast
  have hdeq : ∀ (s : Fin 4) (g : Bool),
      detour s g = [pt s (18, if g then 15 else 7)] ++ I s g ++
        [pt s (18, if g then 16 else 8)] := fun s g => by
    cases g <;>
      (rcases hd_ok s _ with ⟨_, hlen, hhd, hlast, _, _⟩; exact decomp_endpoints hlen hhd hlast)
  have htail_eq : ∀ (s : Fin 4) (g : Bool),
      (detour s g).tail = I s g ++ [pt s (18, if g then 16 else 8)] := fun s g => by
    conv_lhs => rw [hdeq s g]
    simp [I]
  let sideSeg (s : Fin 4) : List (ℤ × ℤ) :=
    (segPts (18, 5) (18, 7)).map (pt s) ++
    I s false ++
    (segPts (18, 8) (18, 15)).map (pt s) ++
    I s true ++
    (segPts (18, 16) (18, 17)).map (pt s)
  have hside_eq : ∀ s : Fin 4,
      (segPts (18, 5) (18, 7)).map (pt s) ++ (detour s false).tail ++
      (segPts (18, 8) (18, 15)).tail.map (pt s) ++ (detour s true).tail ++
      (segPts (18, 16) (18, 17)).tail.map (pt s) = sideSeg s := by
    intro s
    have hseg8 : segPts (18, 8) (18, 15) = (18, 8) :: (segPts (18, 8) (18, 15)).tail := by decide
    have hseg16 : segPts (18, 16) (18, 17) = (18, 16) :: (segPts (18, 16) (18, 17)).tail := by
      decide
    simp only [sideSeg, htail_eq]
    conv_rhs => rw [hseg8, hseg16]
    simp [List.append_assoc]
  have hC_eq :
      ringCycleWithDetours cell detour = ([0, 1, 2, 3] : List (Fin 4)).flatMap sideSeg := by
    unfold ringCycleWithDetours
    exact List.flatMap_congr fun s _ => hside_eq s
  have hring_side_split : ∀ p, p ∈ ringSideBase ↔
      p ∈ segPts (18, 5) (18, 7) ∨ p ∈ segPts (18, 8) (18, 15) ∨ p ∈ segPts (18, 16) (18, 17) := by
    have heq : ringSideBase = segPts (18, 5) (18, 7) ++ segPts (18, 8) (18, 15) ++
        segPts (18, 16) (18, 17) := by decide
    intro p; rw [heq]; simp only [List.mem_append]; tauto
  have hring_side_nd :
      (segPts (18, 5) (18, 7) ++ segPts (18, 8) (18, 15) ++ segPts (18, 16) (18, 17)).Nodup := by
    decide
  have hside_mem : ∀ (s : Fin 4) (p : ℤ × ℤ),
      p ∈ sideSeg s ↔ p ∈ ringSideBase.map (pt s) ∨ p ∈ I s false ∨ p ∈ I s true := by
    intro s p
    simp only [sideSeg, List.mem_append, List.mem_map]
    constructor
    · rintro ((((⟨q, hq, rfl⟩ | hi0) | ⟨q, hq, rfl⟩) | hi1) | ⟨q, hq, rfl⟩)
      · exact Or.inl ⟨q, (hring_side_split q).mpr (Or.inl hq), rfl⟩
      · exact Or.inr (Or.inl hi0)
      · exact Or.inl ⟨q, (hring_side_split q).mpr (Or.inr (Or.inl hq)), rfl⟩
      · exact Or.inr (Or.inr hi1)
      · exact Or.inl ⟨q, (hring_side_split q).mpr (Or.inr (Or.inr hq)), rfl⟩
    · rintro (⟨q, hq, rfl⟩ | hi0 | hi1)
      · rcases (hring_side_split q).mp hq with h1 | h2 | h3
        · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨q, h1, rfl⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨q, h2, rfl⟩))
        · exact Or.inr ⟨q, h3, rfl⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inr hi0)))
      · exact Or.inl (Or.inr hi1)
  have hring_mem_sides : ∀ p, p ∈ ringVerts.map (shiftCell cell) ↔
      ∃ s : Fin 4, p ∈ ringSideBase.map (pt s) := by
    intro p
    simp only [List.mem_map, mem_ringVerts_iff, pt]
    constructor
    · rintro ⟨q, ⟨s, _, r, hr, rfl⟩, rfl⟩; exact ⟨s, r, hr, rfl⟩
    · rintro ⟨s, r, hr, rfl⟩
      have hs : s ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases s <;> decide
      exact ⟨rotCell s r, ⟨s, hs, r, hr, rfl⟩, rfl⟩
  have hC_mem : ∀ p, p ∈ ringCycleWithDetours cell detour ↔
      p ∈ ringVerts.map (shiftCell cell) ∨ ∃ (s : Fin 4) (g : Bool), p ∈ I s g := by
    intro p
    rw [hC_eq, List.mem_flatMap, hring_mem_sides]
    constructor
    · rintro ⟨s, _, hp⟩
      rcases (hside_mem s p).mp hp with h1 | h2 | h3
      · exact Or.inl ⟨s, h1⟩
      · exact Or.inr ⟨s, false, h2⟩
      · exact Or.inr ⟨s, true, h3⟩
    · rintro (⟨s, hp⟩ | ⟨s, g, hp⟩)
      · have hs : s ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases s <;> decide
        exact ⟨s, hs, (hside_mem s p).mpr (Or.inl hp)⟩
      · have hs : s ∈ ([0, 1, 2, 3] : List (Fin 4)) := by fin_cases s <;> decide
        cases g
        · exact ⟨s, hs, (hside_mem s p).mpr (Or.inr (Or.inl hp))⟩
        · exact ⟨s, hs, (hside_mem s p).mpr (Or.inr (Or.inr hp))⟩
  have hI_nd : ∀ s g, (I s g).Nodup := fun s g =>
    ((hd_ok s g).1.sublist (List.tail_sublist _)).sublist (List.dropLast_sublist _)
  have hring_sides_disj : ∀ s1 s2 : Fin 4, s1 ≠ s2 →
      ∀ p ∈ ringSideBase.map (pt s1), p ∉ ringSideBase.map (pt s2) := by
    intro s1 s2 hne p hp1 hp2
    rcases List.mem_map.mp hp1 with ⟨q1, hq1, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨q2, hq2, heq⟩
    have hrot := shiftCell_right_inj cell heq
    have hcheck : ∀ (a b : Fin 4), a ≠ b →
        ∀ x ∈ ringSideBase, ∀ y ∈ ringSideBase, rotCell a x ≠ rotCell b y := by decide
    exact hcheck s1 s2 hne q1 hq1 q2 hq2 hrot.symm
  have hside_nd : ∀ s : Fin 4, (sideSeg s).Nodup := by
    intro s
    have hseg_nd : ((segPts (18, 5) (18, 7)).map (pt s) ++
        (segPts (18, 8) (18, 15)).map (pt s) ++
        (segPts (18, 16) (18, 17)).map (pt s)).Nodup := by
      have hm := hring_side_nd.map fun _ _ h => rotCell_inj s (shiftCell_right_inj cell h)
      simpa only [List.map_append] using hm
    simp only [List.nodup_append] at hseg_nd
    rcases hseg_nd with ⟨⟨h57, h815, h57_815⟩, h1617, h57815_1617⟩
    have hmem_ring : ∀ q, q ∈ (segPts (18, 5) (18, 7)).map (pt s) ∨
        q ∈ (segPts (18, 8) (18, 15)).map (pt s) ∨ q ∈ (segPts (18, 16) (18, 17)).map (pt s) →
        q ∈ ringVerts.map (shiftCell cell) := by
      intro q hq
      rw [hring_mem_sides]
      refine ⟨s, ?_⟩
      rcases hq with h | h | h <;> rcases List.mem_map.mp h with ⟨r, hr, rfl⟩
      · exact List.mem_map.mpr ⟨r, (hring_side_split r).mpr (Or.inl hr), rfl⟩
      · exact List.mem_map.mpr ⟨r, (hring_side_split r).mpr (Or.inr (Or.inl hr)), rfl⟩
      · exact List.mem_map.mpr ⟨r, (hring_side_split r).mpr (Or.inr (Or.inr hr)), rfl⟩
    simp only [sideSeg, List.nodup_append]
    refine ⟨⟨⟨⟨h57, hI_nd s false, fun x hx y hy hEq =>
        (hd_ok s false).2.2.2.2.2 y hy (hEq ▸ hmem_ring x (Or.inl hx))⟩,
      h815, fun x hx y hy hEq => ?_⟩,
      hI_nd s true, fun x hx y hy hEq => ?_⟩,
      h1617, fun x hx y hy hEq => ?_⟩
    · subst hEq
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact h57_815 x hx1 x hy rfl
      · exact (hd_ok s false).2.2.2.2.2 x hx2 (hmem_ring x (Or.inr (Or.inl hy)))
    · subst hEq
      rcases List.mem_append.mp hx with hx12 | hx3
      · rcases List.mem_append.mp hx12 with hx1 | hx2
        · exact (hd_ok s true).2.2.2.2.2 x hy (hmem_ring x (Or.inl hx1))
        · exact hd_disj s false s true (fun h => by cases (Prod.mk.inj h).2) x hx2 hy
      · exact (hd_ok s true).2.2.2.2.2 x hy (hmem_ring x (Or.inr (Or.inl hx3)))
    · subst hEq
      rcases List.mem_append.mp hx with hx123 | hx4
      · rcases List.mem_append.mp hx123 with hx12 | hx3
        · rcases List.mem_append.mp hx12 with hx1 | hx2
          · exact h57815_1617 x (List.mem_append_left _ hx1) x hy rfl
          · exact (hd_ok s false).2.2.2.2.2 x hx2 (hmem_ring x (Or.inr (Or.inr hy)))
        · exact h57815_1617 x (List.mem_append_right _ hx3) x hy rfl
      · exact (hd_ok s true).2.2.2.2.2 x hx4 (hmem_ring x (Or.inr (Or.inr hy)))
  have hC_nd : (ringCycleWithDetours cell detour).Nodup := by
    rw [hC_eq, List.nodup_flatMap]
    refine ⟨fun s _ => hside_nd s, ?_⟩
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab p hpa hpb
    have hne : ([0, 1, 2, 3] : List (Fin 4))[a]'ha ≠ ([0, 1, 2, 3] : List (Fin 4))[b]'hb := by
      have : ([0, 1, 2, 3] : List (Fin 4)).Nodup := by decide
      exact fun hEq => Nat.ne_of_lt hab (congrArg Fin.val (List.nodup_iff_injective_getElem.mp
        this (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hEq))
    set s1 := ([0, 1, 2, 3] : List (Fin 4))[a]'ha
    set s2 := ([0, 1, 2, 3] : List (Fin 4))[b]'hb
    rcases (hside_mem s1 p).mp hpa with h1 | h1 | h1 <;>
    rcases (hside_mem s2 p).mp hpb with h2 | h2 | h2
    · exact hring_sides_disj s1 s2 hne p h1 h2
    · exact (hd_ok s2 false).2.2.2.2.2 p h2 ((hring_mem_sides p).mpr ⟨s1, h1⟩)
    · exact (hd_ok s2 true).2.2.2.2.2 p h2 ((hring_mem_sides p).mpr ⟨s1, h1⟩)
    · exact (hd_ok s1 false).2.2.2.2.2 p h1 ((hring_mem_sides p).mpr ⟨s2, h2⟩)
    · exact hd_disj s1 false s2 false (by intro h; exact hne (Prod.mk.inj h).1) p h1 h2
    · exact hd_disj s1 false s2 true (by intro h; exact hne (Prod.mk.inj h).1) p h1 h2
    · exact (hd_ok s1 true).2.2.2.2.2 p h1 ((hring_mem_sides p).mpr ⟨s2, h2⟩)
    · exact hd_disj s1 true s2 false (by intro h; exact hne (Prod.mk.inj h).1) p h1 h2
    · exact hd_disj s1 true s2 true (by intro h; exact hne (Prod.mk.inj h).1) p h1 h2
  have hC3 : 3 ≤ (ringCycleWithDetours cell detour).length := by
    rw [hC_eq]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, sideSeg]
    have hlen : (segPts (18, 5) (18, 7)).length = 3 := by decide
    simp only [List.length_map, hlen]; omega
  have hseg_adj : ∀ (s : Fin 4) (l : List (ℤ × ℤ)),
      (∀ e ∈ pathEdges l, e ∈ pathEdges (segPts (18, 5) (18, 7)) ++
        pathEdges (segPts (18, 8) (18, 15)) ++ pathEdges (segPts (18, 16) (18, 18))) →
      ∀ (i : ℕ) (hi : i + 1 < (l.map (pt s)).length),
        adj ((l.map (pt s))[i]'(by omega)) ((l.map (pt s))[i + 1]'hi) := by
    intro s l hl i hi
    simp only [List.length_map] at hi
    simp only [List.getElem_map]
    exact hring_adj s _ (hl _ (mem_pathEdges_of_getElem l i hi))
  have hdet_chain : ∀ (s : Fin 4) (g : Bool) (A B : List (ℤ × ℤ)),
      (∀ (i : ℕ) (hi : i + 1 < A.length), adj (A[i]'(by omega)) (A[i + 1]'hi)) →
      (∀ (i : ℕ) (hi : i + 1 < B.length), adj (B[i]'(by omega)) (B[i + 1]'hi)) →
      A.getLast? = some (pt s (18, if g then 15 else 7)) →
      B.head? = some (pt s (18, if g then 16 else 8)) →
      ∀ (i : ℕ) (hi : i + 1 < (A ++ I s g ++ B).length),
        adj ((A ++ I s g ++ B)[i]'(by omega)) ((A ++ I s g ++ B)[i + 1]'hi) := by
    intro s g A B hA hB hAlast hBhd
    have hok' : 2 ≤ (detour s g).length ∧
        (detour s g).head? = some (pt s (18, if g then 15 else 7)) ∧
        (detour s g).getLast? = some (pt s (18, if g then 16 else 8)) ∧
        (∀ (i : ℕ) (hi : i + 1 < (detour s g).length),
          adj ((detour s g)[i]'(by omega)) ((detour s g)[i + 1]'hi)) := by
      cases g <;> (rcases hd_ok s _ with ⟨_, h1, h2, h3, h4, _⟩; exact ⟨h1, h2, h3, h4⟩)
    obtain ⟨hIstep, hInil, hIhd, hIlast⟩ :=
      chain_interior_steps hok'.1 hok'.2.1 hok'.2.2.1 hok'.2.2.2
    have hAI : ∀ (i : ℕ) (hi : i + 1 < (A ++ I s g).length),
        adj ((A ++ I s g)[i]'(by omega)) ((A ++ I s g)[i + 1]'hi) := by
      apply chain_append_adj A (I s g) hA hIstep
      intro x y hx hy
      rw [hAlast] at hx; obtain rfl := Option.some.inj hx
      exact hIhd y hy
    apply chain_append_adj (A ++ I s g) B hAI hB
    intro x y hx hy
    rw [hBhd] at hy; obtain rfl := Option.some.inj hy
    cases hIg : I s g with
    | nil =>
      rw [hIg, List.append_nil, hAlast] at hx; obtain rfl := Option.some.inj hx
      exact hInil hIg
    | cons z zs =>
      rw [List.getLast?_append_of_ne_nil _ (by rw [hIg]; exact List.cons_ne_nil _ _)] at hx
      exact hIlast x hx
  have hside_chain : ∀ s : Fin 4,
      (∀ (i : ℕ) (hi : i + 1 < (sideSeg s).length),
        adj ((sideSeg s)[i]'(by omega)) ((sideSeg s)[i + 1]'hi)) ∧
      (sideSeg s).head? = some (pt s (18, 5)) ∧
      (sideSeg s).getLast? = some (pt s (18, 17)) := by
    intro s
    have hA := hseg_adj s (segPts (18, 5) (18, 7)) (by decide)
    have hB := hseg_adj s (segPts (18, 8) (18, 15)) (by decide)
    have hC' := hseg_adj s (segPts (18, 16) (18, 17)) (by decide)
    have h57_hd : ((segPts (18, 5) (18, 7)).map (pt s)).head? = some (pt s (18, 5)) := by
      rw [List.head?_map, show (segPts (18, 5) (18, 7)).head? = some (18, 5) by decide]; rfl
    have h57_last : ((segPts (18, 5) (18, 7)).map (pt s)).getLast? = some (pt s (18, 7)) := by
      rw [List.getLast?_map, show (segPts (18, 5) (18, 7)).getLast? = some (18, 7) by decide]; rfl
    have h815_hd : ((segPts (18, 8) (18, 15)).map (pt s)).head? = some (pt s (18, 8)) := by
      rw [List.head?_map, show (segPts (18, 8) (18, 15)).head? = some (18, 8) by decide]; rfl
    have h815_last : ((segPts (18, 8) (18, 15)).map (pt s)).getLast? = some (pt s (18, 15)) := by
      rw [List.getLast?_map, show (segPts (18, 8) (18, 15)).getLast? = some (18, 15) by decide]; rfl
    have h1617_hd : ((segPts (18, 16) (18, 17)).map (pt s)).head? = some (pt s (18, 16)) := by
      rw [List.head?_map, show (segPts (18, 16) (18, 17)).head? = some (18, 16) by decide]; rfl
    have h1617_last : ((segPts (18, 16) (18, 17)).map (pt s)).getLast? = some (pt s (18, 17)) := by
      rw [List.getLast?_map, show (segPts (18, 16) (18, 17)).getLast? = some (18, 17) by decide]
      rfl
    have hstep1 := hdet_chain s false _ _ hA hB h57_last h815_hd
    have hne815 : (segPts (18, 8) (18, 15)).map (pt s) ≠ [] := by
      intro h; rw [h] at h815_hd; simp at h815_hd
    have hstep1_last : ((segPts (18, 5) (18, 7)).map (pt s) ++ I s false ++
        (segPts (18, 8) (18, 15)).map (pt s)).getLast? = some (pt s (18, 15)) := by
      rw [List.getLast?_append_of_ne_nil _ hne815, h815_last]
    have hstep2 := hdet_chain s true _ _ hstep1 hC' hstep1_last h1617_hd
    have hne57 : (segPts (18, 5) (18, 7)).map (pt s) ≠ [] := by
      intro h; rw [h] at h57_hd; simp at h57_hd
    have hne1617 : (segPts (18, 16) (18, 17)).map (pt s) ≠ [] := by
      intro h; rw [h] at h1617_hd; simp at h1617_hd
    refine ⟨hstep2, ?_, ?_⟩
    · simp only [sideSeg, List.append_assoc]
      rw [List.head?_append_of_ne_nil _ hne57, h57_hd]
    · simp only [sideSeg]
      rw [List.getLast?_append_of_ne_nil _ hne1617, h1617_last]
  have hseam_side : ∀ s : Fin 4, adj (pt s (18, 17)) (pt (addRot s 1) (18, 5)) := by
    intro s
    have hrot : rotCell (addRot s 1) (18, 5) = rotCell s (18, 18) := by fin_cases s <;> decide
    have hmem : ((18, 17), (18, 18)) ∈ pathEdges (segPts (18, 5) (18, 7)) ++
        pathEdges (segPts (18, 8) (18, 15)) ++ pathEdges (segPts (18, 16) (18, 18)) := by decide
    simpa only [pt, hrot] using hring_adj s ((18, 17), (18, 18)) hmem
  have h01 := chain_append_adj (sideSeg 0) (sideSeg 1) (hside_chain 0).1 (hside_chain 1).1
    (fun x y hx hy => by
      rw [(hside_chain 0).2.2] at hx; rw [(hside_chain 1).2.1] at hy
      obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj hy; exact hseam_side 0)
  have h23 := chain_append_adj (sideSeg 2) (sideSeg 3) (hside_chain 2).1 (hside_chain 3).1
    (fun x y hx hy => by
      rw [(hside_chain 2).2.2] at hx; rw [(hside_chain 3).2.1] at hy
      obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj hy; exact hseam_side 2)
  have hne_side : ∀ s : Fin 4, sideSeg s ≠ [] := fun s h => by
    have := (hside_chain s).2.1; rw [h] at this; simp at this
  have h0123 := chain_append_adj (sideSeg 0 ++ sideSeg 1) (sideSeg 2 ++ sideSeg 3) h01 h23
    (fun x y hx hy => by
      rw [List.getLast?_append_of_ne_nil _ (hne_side 1), (hside_chain 1).2.2] at hx
      rw [List.head?_append_of_ne_nil _ (hne_side 2), (hside_chain 2).2.1] at hy
      obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj hy; exact hseam_side 1)
  have hC_flat : ringCycleWithDetours cell detour =
      (sideSeg 0 ++ sideSeg 1) ++ (sideSeg 2 ++ sideSeg 3) := by
    rw [hC_eq]; simp [List.append_assoc]
  refine ⟨hC_nd, hC3, hC_mem, ?_, ?_⟩
  · intro i hi
    by_cases hlt : i + 1 < (ringCycleWithDetours cell detour).length
    · simp only [Nat.mod_eq_of_lt hlt]
      simpa only [hC_flat] using h0123 i (by rwa [← hC_flat])
    · have hi_eq : i + 1 = (ringCycleWithDetours cell detour).length := by omega
      have hm0 : (i + 1) % (ringCycleWithDetours cell detour).length = 0 := by
        rw [hi_eq, Nat.mod_self]
      simp only [hm0]
      have hCne : ringCycleWithDetours cell detour ≠ [] := by
        intro h; rw [h] at hC3; simp at hC3
      have hhead : (ringCycleWithDetours cell detour)[0]'(by omega) = pt 0 (18, 5) := by
        have h1 : (ringCycleWithDetours cell detour).head? =
            some ((ringCycleWithDetours cell detour)[0]'(by omega)) := by
          rw [List.head?_eq_some_head hCne, List.head_eq_getElem hCne]
        have h2 : (ringCycleWithDetours cell detour).head? = some (pt 0 (18, 5)) := by
          rw [hC_flat, List.append_assoc, List.head?_append_of_ne_nil _ (hne_side 0),
            (hside_chain 0).2.1]
        exact Option.some.inj (h1.symm.trans h2)
      have hlast : (ringCycleWithDetours cell detour)[i]'hi = pt 3 (18, 17) := by
        have h1 : (ringCycleWithDetours cell detour).getLast? =
            some ((ringCycleWithDetours cell detour)[i]'hi) := by
          rw [List.getLast?_eq_some_getLast hCne, List.getLast_eq_getElem hCne]
          congr 1; congr 1; omega
        have h2 : (ringCycleWithDetours cell detour).getLast? = some (pt 3 (18, 17)) := by
          rw [hC_flat, List.getLast?_append_of_ne_nil _ (by simp [hne_side 3]),
            List.getLast?_append_of_ne_nil _ (hne_side 3), (hside_chain 3).2.2]
        exact Option.some.inj (h1.symm.trans h2)
      rw [hhead, hlast]
      exact hseam_side 3
  · intro s g hdefault
    have hInil : I s g = [] := by simp [I, hdefault]
    have hpe : (pt s (18, if g then 15 else 7), pt s (18, if g then 16 else 8)) ∈
        pathEdges (sideSeg s) := by
      have hcat : ∀ (A B : List (ℤ × ℤ)) (x y : ℤ × ℤ),
          A.getLast? = some x → B.head? = some y → (x, y) ∈ pathEdges (A ++ B) := by
        intro A B x y hx hy
        induction A with
        | nil => simp at hx
        | cons a t ih =>
          cases t with
          | nil =>
            simp only [List.getLast?_singleton, Option.some.injEq] at hx; subst hx
            cases B with
            | nil => simp at hy
            | cons b bs =>
              simp only [List.head?_cons, Option.some.injEq] at hy; subst hy; simp
          | cons a2 t' =>
            simp only [List.cons_append, pathEdges_cons_cons, List.mem_cons]
            exact Or.inr (ih (by simpa using hx))
      have hsub : ∀ (A B C : List (ℤ × ℤ)) (e : (ℤ × ℤ) × (ℤ × ℤ)),
          e ∈ pathEdges B → e ∈ pathEdges (A ++ B ++ C) := by
        intro A B C e he
        have h1 : ∀ (X Y : List (ℤ × ℤ)), e ∈ pathEdges Y → e ∈ pathEdges (X ++ Y) := by
          intro X Y hY
          induction X with
          | nil => simpa using hY
          | cons x xs ih =>
            cases xs with
            | nil =>
              cases Y with
              | nil => simp at hY
              | cons y ys => exact List.mem_cons_of_mem _ hY
            | cons x2 xs' => exact List.mem_cons_of_mem _ ih
        have h2 : ∀ (X Y : List (ℤ × ℤ)), e ∈ pathEdges X → e ∈ pathEdges (X ++ Y) := by
          intro X Y hX
          induction X with
          | nil => simp at hX
          | cons x xs ih =>
            cases xs with
            | nil => simp at hX
            | cons x2 xs' =>
              rcases List.mem_cons.mp hX with rfl | hrest
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (ih hrest)
        exact h2 _ C (h1 A B he)
      cases g
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp only [sideSeg]
        rw [hInil, List.append_nil]
        have he0 : (pt s (18, 7), pt s (18, 8)) ∈
            pathEdges ((segPts (18, 5) (18, 7)).map (pt s) ++
              (segPts (18, 8) (18, 15)).map (pt s)) :=
          hcat _ _ _ _
            (by rw [List.getLast?_map, show (segPts (18, 5) (18, 7)).getLast? = some (18, 7)
              by decide]; rfl)
            (by rw [List.head?_map, show (segPts (18, 8) (18, 15)).head? = some (18, 8)
              by decide]; rfl)
        simpa only [List.nil_append, List.append_assoc] using
          hsub [] ((segPts (18, 5) (18, 7)).map (pt s) ++ (segPts (18, 8) (18, 15)).map (pt s))
            (I s true ++ (segPts (18, 16) (18, 17)).map (pt s)) _ he0
      · simp only [↓reduceIte]
        dsimp only [sideSeg]
        rw [hInil, List.append_nil]
        have he1 : (pt s (18, 15), pt s (18, 16)) ∈
            pathEdges ((segPts (18, 8) (18, 15)).map (pt s) ++
              (segPts (18, 16) (18, 17)).map (pt s)) :=
          hcat _ _ _ _
            (by rw [List.getLast?_map, show (segPts (18, 8) (18, 15)).getLast? = some (18, 15)
              by decide]; rfl)
            (by rw [List.head?_map, show (segPts (18, 16) (18, 17)).head? = some (18, 16)
              by decide]; rfl)
        simpa only [List.append_nil, List.append_assoc] using
          hsub ((segPts (18, 5) (18, 7)).map (pt s) ++ I s false)
            ((segPts (18, 8) (18, 15)).map (pt s) ++ (segPts (18, 16) (18, 17)).map (pt s)) [] _ he1
    have hpe' : (shiftCell cell (rotCell s (18, (if g then (15, 16) else (7, 8) : ℤ × ℤ).1)),
        shiftCell cell (rotCell s (18, (if g then (15, 16) else (7, 8) : ℤ × ℤ).2))) ∈
        pathEdges (sideSeg s) := by
      cases g <;> exact hpe
    rw [hC_flat]
    fin_cases s
    · simpa only [List.nil_append, List.append_assoc] using
        hasCycleEdge_of_mem_pathEdges_append (A := []) (B := sideSeg 0)
          (C := sideSeg 1 ++ sideSeg 2 ++ sideSeg 3) hpe'
    · simpa only [List.append_assoc] using
        hasCycleEdge_of_mem_pathEdges_append (A := sideSeg 0) (B := sideSeg 1)
          (C := sideSeg 2 ++ sideSeg 3) hpe'
    · simpa only [List.append_assoc] using
        hasCycleEdge_of_mem_pathEdges_append (A := sideSeg 0 ++ sideSeg 1) (B := sideSeg 2)
          (C := sideSeg 3) hpe'
    · simpa only [List.append_nil, List.append_assoc] using
        hasCycleEdge_of_mem_pathEdges_append (A := sideSeg 0 ++ sideSeg 1 ++ sideSeg 2)
          (B := sideSeg 3) (C := []) hpe'

end Papers.arxiv_2506_21281

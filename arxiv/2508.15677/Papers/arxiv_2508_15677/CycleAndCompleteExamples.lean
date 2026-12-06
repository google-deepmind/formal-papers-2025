module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debanjana Kundu, Katharina Mueller,
   "Understanding ramification of branched {$\mathbb{Z}_p$}-covers", arXiv:2508.15677,
   https://arxiv.org/abs/2508.15677. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_15677.LineGraphExamples
public import Mathlib.Data.Nat.Choose.Basic

import PaperLib.Combinatorics.LabeledTree.Cayley
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph
import TauCeti.Combinatorics.Graph.Connectivity.Isomorphism
import TauCeti.Combinatorics.Graph.Simple

/-!
# Segmental Spanning Forest Counts for Modified Cycle and Complete Graph Families

Formalization of Sections 7.2 ("Modified cycle graphs": Lemma 7.5, Proposition 7.6, repaired
Proposition 7.8, and counterexample `prop_7_7_counterexample` on `C_5(3; 2, 4)`) and 7.3
("Complete graphs": Cayley's formula and Proposition 7.9) of Debanjana Kundu and Katharina
Mueller, "Understanding ramification of branched `ℤ_p`-covers" (`arXiv:2508.15677`).
-/

public section

namespace Papers.arxiv_2508_15677

open TauCeti
open scoped Graph

/-! ### 0. Local Triple-Complement and Sorting Helpers -/

section CycleHelpers

private theorem compl_ncard_eq_three {α : Type*} [Finite α] {F : Set α} {N Vcard : ℕ}
    (hcard : Nat.card α = N) (hk : N = Vcard + 1) (hF : F.ncard + 2 = Vcard) :
    ∃ e₁ e₂ e₃ : α, e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧ F = Set.univ \ {e₁, e₂, e₃} := by
  have h1 := Set.ncard_add_ncard_compl F (Set.toFinite F); rw [hcard] at h1
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, hc⟩ := Set.ncard_eq_three.mp (show Fᶜ.ncard = 3 by omega)
  refine ⟨e₁, e₂, e₃, h12, h13, h23, ?_⟩; ext q
  have hq := Set.ext_iff.mp hc q; simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_univ,
    true_and] at hq ⊢; tauto

private theorem sorted_triple_eq {N : ℕ} {a b c d e f : Fin N} (hab : a.1 < b.1) (hbc : b.1 < c.1)
    (hde : d.1 < e.1) (hef : e.1 < f.1) (h : ({a, b, c} : Set (Fin N)) = {d, e, f}) :
    a = d ∧ b = e ∧ c = f := by
  have h1 : a = d ∨ a = e ∨ a = f := by simpa using h.subset (Or.inl rfl : a ∈ ({a, b, c} : _))
  have h2 : b = d ∨ b = e ∨ b = f := by
    simpa using h.subset (Or.inr (Or.inl rfl) : b ∈ ({a, b, c} : Set (Fin N)))
  have h3 : c = d ∨ c = e ∨ c = f := by
    simpa using h.subset (Or.inr (Or.inr rfl) : c ∈ ({a, b, c} : Set (Fin N)))
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
    rcases h3 with rfl | rfl | rfl <;> first | exact ⟨rfl, rfl, rfl⟩ | omega

private theorem sort_three_fin {N : ℕ} (p q s : Fin N) (hpq : p ≠ q) (hps : p ≠ s)
    (hqs : q ≠ s) :
    ∃ r₁ r₂ r₃ : Fin N, r₁.1 < r₂.1 ∧ r₂.1 < r₃.1 ∧
      ({p, q, s} : Set (Fin N)) = {r₁, r₂, r₃} := by
  have aux : ∀ x y z : Fin N, x.1 < y.1 → x ≠ z → y ≠ z →
      ∃ r₁ r₂ r₃ : Fin N, r₁.1 < r₂.1 ∧ r₂.1 < r₃.1 ∧
        ({x, y, z} : Set (Fin N)) = {r₁, r₂, r₃} := fun x y z hxy hxz hyz ↦ by
    rcases lt_or_gt_of_ne hyz with h1 | h1
    · exact ⟨x, y, z, hxy, h1, rfl⟩
    · rcases lt_or_gt_of_ne hxz with h2 | h2
      · exact ⟨x, z, y, h2, h1, by ext t; simp; tauto⟩
      · exact ⟨z, x, y, h2, hxy, by ext t; simp; tauto⟩
  rcases lt_or_gt_of_ne hpq with h1 | h1
  · exact aux p q s h1 hps hqs
  · obtain ⟨r₁, r₂, r₃, h12, h23, heq⟩ := aux q p s h1 hqs hps
    exact ⟨r₁, r₂, r₃, h12, h23, by rw [← heq]; ext t; simp; tauto⟩

private theorem pair_chord_eq {α : Type*} {N : ℕ} {f : Fin N → α} {ch : α}
    (hf : Function.Injective f) (hch : ∀ r, f r ≠ ch) {a b a' b' : Fin N}
    (h : ({ch, f a, f b} : Set α) = {ch, f a', f b'}) : ({a, b} : Set (Fin N)) = {a', b'} := by
  ext r; simpa [hch r, hf.eq_iff] using congrArg (f r ∈ ·) h

private theorem triple_sort_chord {α : Type*} {N : ℕ} {f : Fin N → α} {ch : α}
    (hch : ∀ r, f r ≠ ch) (hcases : ∀ x : α, (∃ r, x = f r) ∨ x = ch)
    {e₁ e₂ e₃ : α} (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hin : ch ∈ ({e₁, e₂, e₃} : Set α)) :
    ∃ a b : Fin N, a.1 < b.1 ∧ ({e₁, e₂, e₃} : Set α) = {ch, f a, f b} := by
  have hord : ∀ p q : Fin N, p ≠ q → ∃ a b : Fin N, a.1 < b.1 ∧
      ({ch, f p, f q} : Set α) = {ch, f a, f b} := fun p q hpq ↦
    if hlt : p.1 < q.1 then ⟨p, q, hlt, rfl⟩
    else ⟨q, p, Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) (Fin.val_ne_of_ne hpq.symm),
      by ext e; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto⟩
  rcases hcases e₁ with ⟨r₁, rfl⟩ | rfl <;> rcases hcases e₂ with ⟨r₂, rfl⟩ | rfl <;>
    rcases hcases e₃ with ⟨r₃, rfl⟩ | rfl
  · exact (hin.elim (hch r₁).symm fun h ↦ h.elim (hch r₂).symm (hch r₃).symm).elim
  · obtain ⟨a, b, hab, hE⟩ := hord r₁ r₂ (fun h ↦ h12 (congrArg f h))
    exact ⟨a, b, hab, by rw [← hE]; ext e; simp; tauto⟩
  · obtain ⟨a, b, hab, hE⟩ := hord r₁ r₃ (fun h ↦ h13 (congrArg f h))
    exact ⟨a, b, hab, by rw [← hE]; ext e; simp; tauto⟩
  · exact absurd rfl h23
  · exact hord r₂ r₃ (fun h ↦ h23 (congrArg f h))
  · exact absurd rfl h13
  · exact absurd rfl h12
  · exact absurd rfl h12

private theorem triple_sort_no_chord {α : Type*} {N : ℕ} {f : Fin N → α} {ch : α}
    (hcases : ∀ x : α, (∃ r, x = f r) ∨ x = ch)
    {e₁ e₂ e₃ : α} (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hout : ch ∉ ({e₁, e₂, e₃} : Set α)) :
    ∃ r₁ r₂ r₃ : Fin N, r₁.1 < r₂.1 ∧ r₂.1 < r₃.1 ∧
      ({e₁, e₂, e₃} : Set α) = {f r₁, f r₂, f r₃} := by
  have hmem : ∀ e, e ∈ ({e₁, e₂, e₃} : Set α) → ∃ r, e = f r := fun e he ↦
    (hcases e).resolve_right fun h ↦ hout (h ▸ he)
  obtain ⟨p, rfl⟩ := hmem e₁ (Or.inl rfl)
  obtain ⟨q, rfl⟩ := hmem e₂ (Or.inr (Or.inl rfl))
  obtain ⟨s, rfl⟩ := hmem e₃ (Or.inr (Or.inr rfl))
  obtain ⟨r₁, r₂, r₃, h1, h2, hp⟩ := sort_three_fin p q s (fun h ↦ h12 (congrArg f h))
    (fun h ↦ h13 (congrArg f h)) (fun h ↦ h23 (congrArg f h))
  refine ⟨r₁, r₂, r₃, h1, h2, ?_⟩; ext e
  simpa only [Set.image_insert_eq, Set.image_singleton] using
    eq_iff_iff.mp (congrArg (e ∈ ·) (congrArg (f '' ·) hp))

end CycleHelpers

/-! ### 1. Section 7.2 — Modified Cycle Graphs `C_n(t; i, j)` -/

section ModifiedCycleGraphs

/-- Modified cycle graph `C_n(i, j)` (1-indexed vertices `1, ..., n` with `n ≥ 3`): the `n`-cycle
on `Fin n` with edges `(r, (r + 1) mod n)` plus one chord joining `v_i` and `v_j`. -/
@[expose] def modifiedCycleGraph (n i j : ℕ) (hn : 3 ≤ n) (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ n) : SerreGraph where
  V := Fin n
  E := (Fin n × Bool) ⊕ Bool
  src
    | .inl (r, false) => r
    | .inl (r, true) => ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
    | .inr false => ⟨i - 1, by omega⟩
    | .inr true => ⟨j - 1, by omega⟩
  rev
    | .inl (r, b) => .inl (r, !b)
    | .inr b => .inr (!b)
  rev_rev e := by rcases e with ⟨r, b⟩ | b <;> cases b <;> rfl
  rev_ne e h := by rcases e with ⟨r, b⟩ | b <;> cases b <;> simp at h

private def cycEdge (n i j : ℕ) (hn : 3 ≤ n) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n)
    (r : Fin n) : (modifiedCycleGraph n i j hn hi hij hj).Edge :=
  (modifiedCycleGraph n i j hn hi hij hj).edge (.inl (r, false))

private def cycChord (n i j : ℕ) (hn : 3 ≤ n) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    (modifiedCycleGraph n i j hn hi hij hj).Edge :=
  (modifiedCycleGraph n i j hn hi hij hj).edge (.inr false)

private theorem cycEdge_injective (n i j : ℕ) (hn : 3 ≤ n) (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ n) : Function.Injective (cycEdge n i j hn hi hij hj) := fun r₁ r₂ h ↦ by
  let Γ := modifiedCycleGraph n i j hn hi hij hj
  rcases (Γ.edge_eq_iff (.inl (r₁, false)) (.inl (r₂, false))).mp h with h1 | h2
  · exact congrArg Prod.fst (Sum.inl.inj h1)
  · have hb := congrArg (fun x : Γ.E ↦ match x with | .inl (_, b) => b | .inr b => b) h2
    simp [Γ, modifiedCycleGraph] at hb

private theorem cycEdge_ne_chord (n i j : ℕ) (hn : 3 ≤ n) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n)
    (r : Fin n) : cycEdge n i j hn hi hij hj r ≠ cycChord n i j hn hi hij hj := fun h ↦ by
  rcases ((modifiedCycleGraph n i j hn hi hij hj).edge_eq_iff
    (.inl (r, false)) (.inr false)).mp h with h1 | h2
  · cases h1
  · cases h2

private theorem cycEdge_cases (n i j : ℕ) (hn : 3 ≤ n) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n)
    (q : (modifiedCycleGraph n i j hn hi hij hj).Edge) :
    (∃ r : Fin n, q = cycEdge n i j hn hi hij hj r) ∨ q = cycChord n i j hn hi hij hj := by
  let Γ := modifiedCycleGraph n i j hn hi hij hj
  obtain ⟨e, rfl⟩ := Γ.edge_surjective q
  rcases e with ⟨r, b⟩ | b <;> cases b
  exacts [Or.inl ⟨r, rfl⟩, Or.inl ⟨r, Γ.edge_rev (.inl (r, false) : Γ.E)⟩,
    Or.inr rfl, Or.inr (Γ.edge_rev (.inr false : Γ.E))]

private theorem cycEdge_isLink (n i j : ℕ) (hn : 3 ≤ n) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n)
    (r : Fin n) :
    (modifiedCycleGraph n i j hn hi hij hj).toGraph.IsLink
      (cycEdge n i j hn hi hij hj r) (r : (modifiedCycleGraph n i j hn hi hij hj).V)
      (⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : (modifiedCycleGraph n i j hn hi hij hj).V) :=
  isLink_of_edge_eq (Γ := modifiedCycleGraph n i j hn hi hij hj) (.inl (r, false)) rfl rfl

private theorem cycChord_isLink (n i j : ℕ) (hn : 3 ≤ n) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    (modifiedCycleGraph n i j hn hi hij hj).toGraph.IsLink
      (cycChord n i j hn hi hij hj)
      (⟨i - 1, by omega⟩ : (modifiedCycleGraph n i j hn hi hij hj).V)
      (⟨j - 1, by omega⟩ : (modifiedCycleGraph n i j hn hi hij hj).V) :=
  isLink_of_edge_eq (Γ := modifiedCycleGraph n i j hn hi hij hj) (.inr false) rfl rfl

private theorem cyc_reachable_interval (n i j : ℕ) (hn : 3 ≤ n) (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ n) (F : Set (modifiedCycleGraph n i j hn hi hij hj).Edge) {a b : ℕ}
    (hab : a ≤ b) (hb : b < n)
    (hstep : ∀ r : Fin n, a ≤ r.1 → r.1 < b → cycEdge n i j hn hi hij hj r ∈ F) :
    ((modifiedCycleGraph n i j hn hi hij hj).toGraph.restrict F).Reachable
      (⟨a, by omega⟩ : (modifiedCycleGraph n i j hn hi hij hj).V)
      (⟨b, hb⟩ : (modifiedCycleGraph n i j hn hi hij hj).V) :=
  fin_reachable_interval (Γ := modifiedCycleGraph n i j hn hi hij hj)
    (fun r hr ↦ (⟨r, hr⟩ : Fin n)) F hab hb fun r hr h1 h2 ↦
      ⟨cycEdge n i j hn hi hij hj ⟨r, by omega⟩, hstep ⟨r, by omega⟩ h1 h2, by
        simpa [Nat.mod_eq_of_lt hr] using cycEdge_isLink n i j hn hi hij hj ⟨r, by omega⟩⟩

private theorem cyc_wrap_reachable (n i j : ℕ) (hn : 3 ≤ n) (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ n) (F : Set (modifiedCycleGraph n i j hn hi hij hj).Edge)
    (hlast : cycEdge n i j hn hi hij hj ⟨n - 1, by omega⟩ ∈ F) :
    ((modifiedCycleGraph n i j hn hi hij hj).toGraph.restrict F).Reachable
      (⟨n - 1, by omega⟩ : (modifiedCycleGraph n i j hn hi hij hj).V)
      (⟨0, by omega⟩ : (modifiedCycleGraph n i j hn hi hij hj).V) := by
  have hmod : (n - 1 + 1) % n = 0 := by rw [show n - 1 + 1 = n by omega, Nat.mod_self]
  let rlast : Fin n := ⟨n - 1, by omega⟩
  exact (show ((modifiedCycleGraph n i j hn hi hij hj).toGraph.restrict F).IsLink
    (cycEdge n i j hn hi hij hj rlast) rlast (⟨0, by omega⟩ : Fin n) from
      ⟨hlast, by simpa [rlast, hmod] using cycEdge_isLink n i j hn hi hij hj rlast⟩).reachable

private theorem cyc_cut_sep (n i j : ℕ) (hn : 3 ≤ n) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n)
    (F : Set (modifiedCycleGraph n i j hn hi hij hj).Edge) (u w : Fin n) (_huw : u.1 < w.1)
    (hu : cycEdge n i j hn hi hij hj u ∉ F) (hw : cycEdge n i j hn hi hij hj w ∉ F)
    (hch : cycChord n i j hn hi hij hj ∈ F →
      ((u.1 < i - 1 ∧ i - 1 ≤ w.1) ↔ (u.1 < j - 1 ∧ j - 1 ≤ w.1)))
    {x y : (modifiedCycleGraph n i j hn hi hij hj).V}
    (hx : u.1 < (x : Fin n).1 ∧ (x : Fin n).1 ≤ w.1)
    (hy : ¬ (u.1 < (y : Fin n).1 ∧ (y : Fin n).1 ≤ w.1)) :
    ¬ ((modifiedCycleGraph n i j hn hi hij hj).toGraph.restrict F).Reachable x y :=
  not_reachable_of_cut (fun v : (modifiedCycleGraph n i j hn hi hij hj).V ↦
      u.1 < (v : Fin n).1 ∧ (v : Fin n).1 ≤ w.1)
    (fun q hq _ _ hlink ↦ by
      rcases cycEdge_cases n i j hn hi hij hj q with ⟨r, rfl⟩ | rfl
      · have hrun : r.1 ≠ u.1 := fun h ↦ hu (Fin.ext h ▸ hq)
        have hrwn : r.1 ≠ w.1 := fun h ↦ hw (Fin.ext h ▸ hq)
        have hiff : (u.1 < r.1 ∧ r.1 ≤ w.1) ↔
            (u.1 < (r.1 + 1) % n ∧ (r.1 + 1) % n ≤ w.1) := by
          by_cases hlast : r.1 + 1 = n
          · rw [show (r.1 + 1) % n = 0 by rw [hlast, Nat.mod_self]]; have := w.2; omega
          · rw [Nat.mod_eq_of_lt (by omega)]; constructor <;> omega
        exact prop_iff_of_isLink (fun v : (modifiedCycleGraph n i j hn hi hij hj).V ↦
            u.1 < (v : Fin n).1 ∧ (v : Fin n).1 ≤ w.1)
          (cycEdge_isLink n i j hn hi hij hj r) hiff hlink
      · exact prop_iff_of_isLink (fun v : (modifiedCycleGraph n i j hn hi hij hj).V ↦
            u.1 < (v : Fin n).1 ∧ (v : Fin n).1 ≤ w.1)
          (cycChord_isLink n i j hn hi hij hj) (hch hq) hlink)
    hx hy

/-- `modifiedCycleGraph n i j` is connected for all `3 ≤ n` and `1 ≤ i < j ≤ n`. -/
theorem modifiedCycleGraph_connected (n i j : ℕ) (hn : 3 ≤ n) (hi : 1 ≤ i) (hij : i < j)
    (hj : j ≤ n) : (modifiedCycleGraph n i j hn hi hij hj).Connected := by
  rw [← SerreGraph.connected_toGraph_iff, Graph.connected_iff_forall_reachable]
  let v₀ : (modifiedCycleGraph n i j hn hi hij hj).V := (⟨0, by omega⟩ : Fin n)
  refine ⟨⟨v₀, by rw [SerreGraph.vertexSet_toGraph]; trivial⟩, fun x y _ _ ↦ ?_⟩
  have h0 : ∀ u : (modifiedCycleGraph n i j hn hi hij hj).V,
      (modifiedCycleGraph n i j hn hi hij hj).toGraph.Reachable v₀ u := fun u ↦
    (cyc_reachable_interval n i j hn hi hij hj Set.univ (Nat.zero_le (u : Fin n).1) (u : Fin n).2
      (fun _ _ _ ↦ trivial)).mono Graph.restrict_le
  exact (h0 x).symm.trans (h0 y)

private theorem segmentalForestCount_modifiedCycleGraph_same_arc_raw (n t i j : ℕ) (hn : 3 ≤ n)
    (ht : 2 ≤ t) (htn : t ≤ n) (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t) :
    segmentalForestCount (modifiedCycleGraph n i j hn hi (by omega) (by omega))
        {⟨0, by omega⟩, ⟨t - 1, by omega⟩} =
      (n - t + 1) * ((t - j + i) * (j - i + 1) - 1) := by
  let Γ := modifiedCycleGraph n i j hn hi (by omega) (by omega)
  let cEdge := cycEdge n i j hn hi (by omega) (by omega)
  let chord := cycChord n i j hn hi (by omega) (by omega)
  have hc_inj : Function.Injective cEdge := cycEdge_injective n i j hn hi (by omega) (by omega)
  have hc_ne_ch : ∀ r, cEdge r ≠ chord := cycEdge_ne_chord n i j hn hi (by omega) (by omega)
  let R : Set Γ.V := {(⟨0, by omega⟩ : Fin n), (⟨t - 1, by omega⟩ : Fin n)}
  let V : Bool → Set Γ.V
    | false => {u : Fin n | u.1 ≤ t - 1}
    | true => {u : Fin n | u.1 = 0 ∨ t - 1 ≤ u.1}
  let E : Bool → Set Γ.Edge
    | false => insert chord {q | ∃ r : Fin n, r.1 < t - 1 ∧ q = cEdge r}
    | true => {q | ∃ r : Fin n, t - 1 ≤ r.1 ∧ q = cEdge r}
  have hedge_inl : ∀ r : Fin n, ∀ b : Bool, Γ.edge (.inl (r, b)) = cEdge r := fun r b ↦ by
    cases b <;> [rfl; exact Γ.edge_rev (.inl (r, false) : Γ.E)]
  have hedge_inr : ∀ b : Bool, Γ.edge (.inr b) = chord := fun b ↦ by
    cases b <;> [rfl; exact Γ.edge_rev (.inr false : Γ.E)]
  have hmemE_f : ∀ e : Γ.E, Γ.edge e ∈ E false ↔
      match e with | .inl (r, _) => r.1 < t - 1 | .inr _ => True := fun e ↦ by
    rcases e with ⟨r, b⟩ | b
    · rw [hedge_inl]; exact ⟨fun h ↦ h.elim (fun h' ↦ (hc_ne_ch r h').elim)
        fun ⟨r', hr', he⟩ ↦ (hc_inj he) ▸ hr', fun hr ↦ Or.inr ⟨r, hr, rfl⟩⟩
    · rw [hedge_inr]; exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl rfl⟩
  have hmemE_t : ∀ e : Γ.E, Γ.edge e ∈ E true ↔
      match e with | .inl (r, _) => t - 1 ≤ r.1 | .inr _ => False := fun e ↦ by
    rcases e with ⟨r, b⟩ | b
    · rw [hedge_inl]; exact ⟨fun ⟨r', hr', he⟩ ↦ (hc_inj he) ▸ hr', fun hr ↦ ⟨r, hr, rfl⟩⟩
    · rw [hedge_inr]; exact ⟨fun ⟨r, _, h⟩ ↦ hc_ne_ch r h.symm, False.elim⟩
  have hVE : ∀ b : Bool, ∀ {e : Γ.E}, Γ.edge e ∈ E b → Γ.src e ∈ V b ∧ Γ.tgt e ∈ V b := by
    intro b e he; rw [Γ.tgt_def e]; cases b
    · rw [hmemE_f] at he; rcases e with ⟨r, d⟩ | d <;> cases d
      · exact ⟨show r.1 ≤ t - 1 by omega,
          show (r.1 + 1) % n ≤ t - 1 by rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
      · exact ⟨show (r.1 + 1) % n ≤ t - 1 by rw [Nat.mod_eq_of_lt (by omega)]; omega,
          show r.1 ≤ t - 1 by omega⟩
      · exact ⟨show i - 1 ≤ t - 1 by omega, show j - 1 ≤ t - 1 by omega⟩
      · exact ⟨show j - 1 ≤ t - 1 by omega, show i - 1 ≤ t - 1 by omega⟩
    · rw [hmemE_t] at he; rcases e with ⟨r, d⟩ | d
      · have hr : t - 1 ≤ r.1 := he
        have hsucc : (r.1 + 1) % n = 0 ∨ t - 1 ≤ (r.1 + 1) % n := by
          by_cases hlast : r.1 + 1 = n
          · left; rw [hlast, Nat.mod_self]
          · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
        cases d <;> [exact ⟨Or.inr hr, hsucc⟩; exact ⟨hsucc, Or.inr hr⟩]
      · exact he.elim
  have hE_disj : Pairwise fun b₁ b₂ ↦ Disjoint (E b₁) (E b₂) := fun b₁ b₂ hne ↦ by
    refine Set.disjoint_left.mpr fun q h1 h2 ↦ ?_; obtain ⟨e, rfl⟩ := Γ.edge_surjective q
    cases b₁ <;> cases b₂
    · exact hne rfl
    · rw [hmemE_f] at h1; rw [hmemE_t] at h2; rcases e with ⟨r, _⟩ | _ <;> [omega; exact h2]
    · rw [hmemE_t] at h1; rw [hmemE_f] at h2; rcases e with ⟨r, _⟩ | _ <;> [omega; exact h1]
    · exact hne rfl
  have hE_cover : ∀ q : Γ.Edge, ∃ b, q ∈ E b := fun q ↦ by
    obtain ⟨e, rfl⟩ := Γ.edge_surjective q; rcases e with ⟨r, _⟩ | _
    · exact if hr : r.1 < t - 1 then ⟨false, (hmemE_f _).mpr hr⟩
        else ⟨true, (hmemE_t _).mpr (by omega)⟩
    · exact ⟨false, (hmemE_f _).mpr trivial⟩
  have hV_cover : ∀ u : Γ.V, ∃ b, u ∈ V b := fun u ↦
    if hu : (u : Fin n).1 ≤ t - 1 then ⟨false, hu⟩ else ⟨true, Or.inr (by omega)⟩
  have hV_inter : ∀ ⦃b₁ b₂⦄, b₁ ≠ b₂ → V b₁ ∩ V b₂ ⊆ R := fun b₁ b₂ hne u ⟨h1, h2⟩ ↦ by
    have hft : ∀ {a : Fin n}, a ∈ V false → a ∈ V true → a ∈ R := fun {a} ha1 ha2 ↦
      ha2.elim (fun h0 ↦ Or.inl (Fin.ext h0)) (fun hge ↦ Or.inr (Fin.ext (by
        have hle : a.1 ≤ t - 1 := ha1; have hge' : t - 1 ≤ a.1 := hge; dsimp only; omega)))
    cases b₁ <;> cases b₂ <;> first | exact (hne rfl).elim | exact hft h1 h2 | exact hft h2 h1
  let Δ₀ := inducedSubgraph Γ (V false) (E false) (hVE false)
  let Δ₁ := inducedSubgraph Γ (V true) (E true) (hVE true)
  let L0 := modifiedLineGraph t i j hi hij hjt; let P1 := pathGraph (n - t + 2)
  let iso0 : SerreGraphIso L0 Δ₀ :=
    { toHom :=
        { mapV := fun u ↦ ⟨⟨(u : Fin t).1, by have := (u : Fin t).2; omega⟩,
            show (u : Fin t).1 ≤ t - 1 by have := (u : Fin t).2; omega⟩
          mapE := fun e ↦ match e with
            | .inl (r, d) => ⟨.inl (⟨r.1, by have := r.2; omega⟩, d), (hmemE_f _).mpr r.2⟩
            | .inr d => ⟨.inr d, (hmemE_f _).mpr trivial⟩
          map_src := fun e ↦ Subtype.ext <| Fin.ext <| by
            rcases e with ⟨r, d⟩ | d <;> cases d
            · rfl
            · exact Nat.mod_eq_of_lt (show r.1 + 1 < n by omega)
            · rfl
            · rfl
          map_rev := fun e ↦ by rcases e with ⟨_, d⟩ | d <;> cases d <;> rfl }
      invHom :=
        { mapV := fun u ↦ ⟨u.1.1, by have : u.1.1 ≤ t - 1 := u.2; omega⟩
          mapE := fun ⟨e, he⟩ ↦ match e, he with
            | .inl (r, d), he => .inl (⟨r.1, (hmemE_f _).mp he⟩, d)
            | .inr d, _ => .inr d
          map_src := fun ⟨e, he⟩ ↦ Fin.ext <| by
            rcases e with ⟨r, d⟩ | d
            · have hr : r.1 < t - 1 := (hmemE_f _).mp he
              cases d
              · rfl
              · exact (Nat.mod_eq_of_lt (show r.1 + 1 < n by omega)).symm
            · cases d <;> rfl
          map_rev := fun ⟨e, he⟩ ↦ by rcases e with ⟨_, d⟩ | d <;> cases d <;> rfl }
      left_inv := SerreGraph.Hom.ext (Γ := L0) (Δ := L0)
        (funext fun _ ↦ by simp only [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV]; rfl)
        (funext fun e ↦ by
          simp only [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE]
          rcases e with ⟨_, d⟩ | d <;> cases d <;> rfl)
      right_inv := SerreGraph.Hom.ext (Γ := Δ₀) (Δ := Δ₀)
        (funext fun ⟨_, _⟩ ↦ by simp only [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV]; rfl)
        (funext fun ⟨e, he⟩ ↦ Subtype.ext <| by
          simp only [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE]
          rcases e with ⟨_, d⟩ | d <;> cases d <;> rfl) }
  let toV1 : Fin (n - t + 2) → Δ₁.V := fun u ↦
    if hu : u.1 = n - t + 1 then ⟨⟨0, by omega⟩, Or.inl rfl⟩
    else ⟨⟨t - 1 + u.1, by have := u.2; omega⟩, Or.inr (by dsimp only; omega)⟩
  let invV1 : Δ₁.V → Fin (n - t + 2) := fun ⟨u, hu⟩ ↦
    if h0 : (u : Fin n).1 = 0 then ⟨n - t + 1, by omega⟩
    else ⟨(u : Fin n).1 - (t - 1), by rcases hu with h | h <;> have := u.2 <;> omega⟩
  have htoV1_val : ∀ u : Fin (n - t + 2),
      ((toV1 u).1 : Fin n).1 = if u.1 = n - t + 1 then 0 else t - 1 + u.1 := fun u ↦ by
    by_cases hu : u.1 = n - t + 1 <;> simp [toV1, hu]
  have hinvV1_val : ∀ x : Δ₁.V,
      (invV1 x).1 = if (x.1 : Fin n).1 = 0 then n - t + 1 else (x.1 : Fin n).1 - (t - 1) :=
    fun ⟨u, hu⟩ ↦ by
      dsimp only [invV1]
      split_ifs <;> rfl
  let iso1 : SerreGraphIso P1 Δ₁ :=
    { toHom :=
        { mapV := toV1
          mapE := fun ⟨r, _, d⟩ ↦
            ⟨.inl (⟨t - 1 + r.1, by have := r.2; omega⟩, d),
              (hmemE_t _).mpr (by dsimp only; omega)⟩
          map_src := fun ⟨r, c, d⟩ ↦ Subtype.ext <| Fin.ext <| by
            have hr2 := r.2
            cases d
            · have hs : ((toV1 (P1.src ⟨r, c, false⟩)).1 : Fin n).1 =
                  if r.1 = n - t + 1 then 0 else t - 1 + r.1 := htoV1_val ⟨r.1, by omega⟩
              rw [hs]; split_ifs <;> [omega; rfl]
            · have hs : ((toV1 (P1.src ⟨r, c, true⟩)).1 : Fin n).1 =
                  if r.1 + 1 = n - t + 1 then 0 else t - 1 + (r.1 + 1) :=
                htoV1_val ⟨r.1 + 1, by omega⟩
              rw [hs]; change (t - 1 + r.1 + 1) % n = _
              split_ifs with hlast
              · rw [show t - 1 + r.1 + 1 = n by omega, Nat.mod_self]
              · rw [Nat.mod_eq_of_lt (show t - 1 + r.1 + 1 < n by omega)]; omega
          map_rev := fun ⟨_, _, d⟩ ↦ by cases d <;> rfl }
      invHom :=
        { mapV := invV1
          mapE := fun ⟨e, he⟩ ↦ match e, he with
            | .inl (r, d), he =>
              ⟨⟨r.1 - (t - 1), by have := (hmemE_t _).mp he; omega⟩, ⟨0, Nat.zero_lt_one⟩, d⟩
            | .inr _, he => ((hmemE_t _).mp he).elim
          map_src := fun ⟨e, he⟩ ↦ Fin.ext <| by
            rcases e with ⟨r, d⟩ | d
            · have hr : t - 1 ≤ r.1 := (hmemE_t _).mp he
              have hr2 := r.2
              cases d
              · rw [hinvV1_val]; change r.1 - (t - 1) = if r.1 = 0 then n - t + 1 else r.1 - (t - 1)
                split_ifs <;> omega
              · rw [hinvV1_val]
                change r.1 - (t - 1) + 1 =
                  if (r.1 + 1) % n = 0 then n - t + 1 else (r.1 + 1) % n - (t - 1)
                split_ifs with hmod
                · have hlast : r.1 + 1 = n := by
                    by_contra hne; rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
                  omega
                · have hlt : r.1 + 1 < n := by
                    by_contra hge
                    exact hmod (by rw [show r.1 + 1 = n by omega, Nat.mod_self])
                  rw [Nat.mod_eq_of_lt hlt]; omega
            · exact ((hmemE_t _).mp he).elim
          map_rev := fun ⟨e, he⟩ ↦ by
            rcases e with ⟨_, d⟩ | _
            · cases d <;> rfl
            · exact ((hmemE_t _).mp he).elim }
      left_inv := SerreGraph.Hom.ext (Γ := P1) (Δ := P1)
        (funext fun u ↦ Fin.ext <| by
          simp only [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV]
          let u0 : Fin (n - t + 2) := u
          have hu1 : ((toV1 u0).1 : Fin n).1 =
              if u0.1 = n - t + 1 then 0 else t - 1 + u0.1 := htoV1_val u0
          have hu2 : (invV1 (toV1 u0)).1 =
              if ((toV1 u0).1 : Fin n).1 = 0 then n - t + 1
              else ((toV1 u0).1 : Fin n).1 - (t - 1) := hinvV1_val (toV1 u0)
          change (invV1 (toV1 u0)).1 = u0.1
          rw [hu2, hu1]
          have hu_lt : u0.1 < n - t + 2 := u0.2
          split_ifs <;> omega)
        (funext fun ⟨r, ⟨c, hc⟩, d⟩ ↦ by
          have hc' : c < 1 := hc
          obtain rfl : c = 0 := by omega
          have hr2 : r.1 < n - t + 1 := r.2
          simp only [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE]
          exact Sigma.ext (Fin.ext (by change (t - 1 + r.1) - (t - 1) = r.1; omega))
            (heq_of_eq (Prod.ext (Fin.ext rfl) rfl)))
      right_inv := SerreGraph.Hom.ext (Γ := Δ₁) (Δ := Δ₁)
        (funext fun x ↦ Subtype.ext <| Fin.ext <| by
          rcases x with ⟨u, hu⟩
          simp only [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV]
          let x0 : Δ₁.V := ⟨u, hu⟩
          have hx1 : (invV1 x0).1 = if u.1 = 0 then n - t + 1 else u.1 - (t - 1) :=
            hinvV1_val x0
          have hx2 : ((toV1 (invV1 x0)).1 : Fin n).1 =
              if (invV1 x0).1 = n - t + 1 then 0 else t - 1 + (invV1 x0).1 :=
            htoV1_val (invV1 x0)
          change ((toV1 (invV1 x0)).1 : Fin n).1 = u.1
          rw [hx2, hx1]
          have hu2 := u.2; rcases hu with h0 | hge <;> split_ifs <;> omega)
        (funext fun ⟨e, he⟩ ↦ Subtype.ext <| by
          simp only [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE]
          rcases e with ⟨r, d⟩ | _
          · have hr : t - 1 ≤ r.1 := (hmemE_t _).mp he
            exact congrArg Sum.inl (Prod.ext
              (Fin.ext (by change t - 1 + (r.1 - (t - 1)) = r.1; omega)) rfl)
          · exact ((hmemE_t _).mp he).elim) }
  have hR0 : iso0.toHom.mapV '' ({(⟨0, by omega⟩ : Fin t), (⟨t - 1, by omega⟩ : Fin t)} :
      Set L0.V) = {u : Δ₀.V | u.1 ∈ R} := by
    ext ⟨u, hu⟩; simp only [R]
    refine ⟨?_, fun h ↦ h.elim
      (fun h0 ↦ ⟨⟨0, by omega⟩, Or.inl rfl, Subtype.ext (Fin.ext (congrArg Fin.val h0).symm)⟩)
      (fun ht' ↦
        ⟨⟨t - 1, by omega⟩, Or.inr rfl, Subtype.ext (Fin.ext (congrArg Fin.val ht').symm)⟩)⟩
    rintro ⟨_, rfl | rfl, hEq⟩
    · exact Or.inl (Fin.ext (congrArg (fun z : Δ₀.V ↦ z.1.1) hEq).symm)
    · exact Or.inr (Fin.ext (congrArg (fun z : Δ₀.V ↦ z.1.1) hEq).symm)
  have hR1 : iso1.toHom.mapV ''
      ({(⟨0, by omega⟩ : P1.V), (⟨n - t + 2 - 1, by omega⟩ : P1.V)} : Set P1.V) =
        {u : Δ₁.V | u.1 ∈ R} := by
    have h0val : ((toV1 ⟨0, by omega⟩).1 : Fin n).1 = t - 1 := by
      have hne0 : (0 : ℕ) ≠ n - t + 1 := by omega
      rw [htoV1_val]; dsimp only; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne0 h)), add_zero]
    have h1val : ((toV1 ⟨n - t + 2 - 1, by omega⟩).1 : Fin n).1 = 0 := by
      rw [htoV1_val]; dsimp only; split_ifs <;> [rfl; omega]
    ext ⟨u, hu⟩; simp only [R]
    refine ⟨?_, fun h ↦ h.elim
      (fun h0 ↦ ⟨(⟨n - t + 2 - 1, by omega⟩ : P1.V), Or.inr rfl, Subtype.ext <| Fin.ext <|
        h1val.trans (congrArg Fin.val h0).symm⟩)
      (fun ht' ↦ ⟨(⟨0, by omega⟩ : P1.V), Or.inl rfl, Subtype.ext <| Fin.ext <|
        h0val.trans (congrArg Fin.val ht').symm⟩)⟩
    rintro ⟨_, rfl | rfl, hEq⟩
    · exact Or.inr (Fin.ext ((congrArg (fun z : Δ₁.V ↦ z.1.1) hEq).symm.trans h0val))
    · exact Or.inl (Fin.ext ((congrArg (fun z : Δ₁.V ↦ z.1.1) hEq).symm.trans h1val))
  have hpart := segmentalForestCount_eq_prod_of_edgePartition_same_ramified Γ R V E hVE
    hE_disj hE_cover hV_cover hV_inter
  rw [Fintype.prod_bool] at hpart
  have hs1 := segmentalForestCount_congr_iso iso0
    ({(⟨0, by omega⟩ : Fin t), (⟨t - 1, by omega⟩ : Fin t)} : Set L0.V)
  have hs2 := segmentalForestCount_congr_iso iso1
    ({(⟨0, by omega⟩ : P1.V), (⟨n - t + 2 - 1, by omega⟩ : P1.V)} : Set P1.V)
  change segmentalForestCount Γ R = _
  rw [hpart, ← hR0, ← hR1, ← hs1, ← hs2]
  have hp1 : segmentalForestCount P1
      ({(⟨0, by omega⟩ : P1.V), (⟨n - t + 2 - 1, by omega⟩ : P1.V)} : Set P1.V) = n - t + 2 - 1 :=
    segmentalForestCount_pathGraph (n - t + 2) (by omega)
  have hl0 : segmentalForestCount L0
      ({(⟨0, by omega⟩ : Fin t), (⟨t - 1, by omega⟩ : Fin t)} : Set L0.V) =
        (t - j + i) * (j - i + 1) - 1 :=
    segmentalForestCount_modifiedLineGraph t i j hi hij hjt
  rw [hp1, hl0, show n - t + 2 - 1 = n - t + 1 by omega]

/-- **Lemma 7.5 (`arXiv:2508.15677`)**: for `X = C_n(t; i, i + 1)` with `3 ≤ n`, `2 ≤ t ≤ n`,
and `1 ≤ i < t`, the segmental 2-forest count relative to `{v_1, v_t}` is `n - 1` if
`i = 1 ∧ t = 2` and `(2 * t - 3) * (n - t + 1)` otherwise. -/
theorem segmentalForestCount_modifiedCycleGraph_adj (n t i : ℕ) (hn : 3 ≤ n) (ht : 2 ≤ t)
    (htn : t ≤ n) (hi : 1 ≤ i) (hit : i < t) :
    segmentalForestCount (modifiedCycleGraph n i (i + 1) hn hi (by omega) (by omega))
        {⟨0, by omega⟩, ⟨t - 1, by omega⟩} =
      if i = 1 ∧ t = 2 then n - 1 else (2 * t - 3) * (n - t + 1) := by
  rw [segmentalForestCount_modifiedCycleGraph_same_arc_raw n t i (i + 1) hn ht htn hi (by omega)
    (by omega), show t - (i + 1) + i = t - 1 by omega, show i + 1 - i + 1 = 2 by omega]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; omega
  · rw [show (t - 1) * 2 - 1 = 2 * t - 3 by omega, mul_comm]

/-- **Proposition 7.6 (`arXiv:2508.15677`)**: for `X = C_n(t; i, j)` with `3 ≤ n`, `2 ≤ t ≤ n`,
and `1 ≤ i < j ≤ t`, the segmental 2-forest count relative to `{v_1, v_t}` is
`(t - 1) * (n - t + 1)` if `i = 1 ∧ j = t`, and `(n - t + 1) * ((t - j + i) * (j - i + 1) - 1)`
otherwise. -/
theorem segmentalForestCount_modifiedCycleGraph_same_arc (n t i j : ℕ) (hn : 3 ≤ n) (ht : 2 ≤ t)
    (htn : t ≤ n) (hi : 1 ≤ i) (hij : i < j) (hjt : j ≤ t) :
    segmentalForestCount (modifiedCycleGraph n i j hn hi (by omega) (by omega))
        {⟨0, by omega⟩, ⟨t - 1, by omega⟩} =
      if i = 1 ∧ j = t then (t - 1) * (n - t + 1)
      else (n - t + 1) * ((t - j + i) * (j - i + 1) - 1) := by
  rw [segmentalForestCount_modifiedCycleGraph_same_arc_raw n t i j hn ht htn hi hij hjt]
  split_ifs with h
  · obtain ⟨rfl, hjt'⟩ := h; rw [hjt', show t - t + 1 = 1 by omega,
      show 1 * (t - 1 + 1) - 1 = t - 1 by omega, mul_comm]
  · rfl

/-- **Repaired Proposition 7.8 (`arXiv:2508.15677`)**: for `X = C_n(t; i, j)` with
`2 ≤ i < t < j ≤ n`, the exact segmental 2-forest count relative to `{v_1, v_t}` is
`(n - j + 1) * ((i - 1) * (j - i + 1) + (t - i)) + (j - t) * ((t - i) * (n - j + i + 1) +
(i - 1))`. (In `arXiv:2508.15677`, the factor `n - j + i + 1` in the second term was printed as
`n - j + i + 2` due to an off-by-one count of edges between `v_1` and `v_i`.) -/
theorem segmentalForestCount_modifiedCycleGraph_cross_arc (n t i j : ℕ) (hi : 2 ≤ i)
    (hit : i < t) (htj : t < j) (hjn : j ≤ n) :
    segmentalForestCount (modifiedCycleGraph n i j (by omega) (by omega) (by omega) hjn)
        {⟨0, by omega⟩, ⟨t - 1, by omega⟩} =
      (n - j + 1) * ((i - 1) * (j - i + 1) + (t - i)) +
        (j - t) * ((t - i) * (n - j + i + 1) + (i - 1)) := by
  let hn : 3 ≤ n := by omega
  let hi1 : 1 ≤ i := by omega
  let hij : i < j := by omega
  let Γ := modifiedCycleGraph n i j hn hi1 hij hjn
  have hFV : Finite Γ.V := inferInstanceAs (Finite (Fin n))
  have hFE : Finite Γ.E := inferInstanceAs (Finite ((Fin n × Bool) ⊕ Bool))
  have hFEdge : Finite Γ.Edge := Finite.of_surjective _ Γ.edge_surjective
  let cEdge := cycEdge n i j hn hi1 hij hjn; let chord := cycChord n i j hn hi1 hij hjn
  have hc_inj : Function.Injective cEdge := cycEdge_injective n i j hn hi1 hij hjn
  have hc_ne_ch : ∀ r, cEdge r ≠ chord := cycEdge_ne_chord n i j hn hi1 hij hjn
  let v₀ : Γ.V := (⟨0, by omega⟩ : Fin n); let v₁ : Γ.V := (⟨t - 1, by omega⟩ : Fin n)
  have hv₀ : (v₀ : Fin n).1 = 0 := rfl; have hv₁ : (v₁ : Fin n).1 = t - 1 := rfl
  have hne : v₀ ≠ v₁ := by intro h; have : (0 : ℕ) = t - 1 := congrArg Fin.val h; omega
  have hcardE : Nat.card Γ.Edge = n + 1 := by
    let eE : (Fin n ⊕ Unit) ≃ Γ.Edge := Equiv.ofBijective (Sum.elim cEdge (fun _ ↦ chord))
      ⟨fun x y h ↦ by
        rcases x with r₁ | ⟨⟩ <;> rcases y with r₂ | ⟨⟩
        exacts [congrArg Sum.inl (hc_inj h), (hc_ne_ch r₁ h).elim,
          (hc_ne_ch r₂ h.symm).elim, rfl],
       fun q ↦ (cycEdge_cases n i j hn hi1 hij hjn q).elim
        (fun ⟨r, hr⟩ ↦ ⟨.inl r, hr.symm⟩) (fun hr ↦ ⟨.inr (), hr.symm⟩)⟩
    rw [← Nat.card_congr eE, Nat.card_sum, Nat.card_fin, Nat.card_unique]
  let P_A := {x : Fin n // x.1 < t - 1} × {x : Fin n // t - 1 ≤ x.1}
  let P_B1 := ({x : Fin n // x.1 < i - 1} × {x : Fin n // i - 1 ≤ x.1 ∧ x.1 < j - 1}) ×
      {x : Fin n // j - 1 ≤ x.1}
  let P_B2a := ({x : Fin n // x.1 < i - 1} × {x : Fin n // i - 1 ≤ x.1 ∧ x.1 < t - 1}) ×
      {x : Fin n // t - 1 ≤ x.1 ∧ x.1 < j - 1}
  let P_B2b := ({x : Fin n // i - 1 ≤ x.1 ∧ x.1 < t - 1} ×
      {x : Fin n // t - 1 ≤ x.1 ∧ x.1 < j - 1}) × {x : Fin n // j - 1 ≤ x.1}
  let Idx := P_A ⊕ (P_B1 ⊕ (P_B2a ⊕ P_B2b))
  let toSet : Idx → Set Γ.Edge
    | .inl (a, b) => Set.univ \ {chord, cEdge a.1, cEdge b.1}
    | .inr (.inl ((a, b), c)) => Set.univ \ {cEdge a.1, cEdge b.1, cEdge c.1}
    | .inr (.inr (.inl ((a, b), c))) => Set.univ \ {cEdge a.1, cEdge b.1, cEdge c.1}
    | .inr (.inr (.inr ((a, b), c))) => Set.univ \ {cEdge a.1, cEdge b.1, cEdge c.1}
  have harc2 : ∀ (F : Set Γ.Edge) (a b : Fin n), a.1 < b.1 →
      (∀ r : Fin n, r ≠ a → r ≠ b → cEdge r ∈ F) →
      ∀ (x y : Fin n), (∀ r : Fin n, r = a ∨ r = b → ¬ (x.1 ≤ r.1 ∧ r.1 < y.1)) → x.1 ≤ y.1 →
        (Γ.toGraph.restrict F).Reachable (x : Γ.V) (y : Γ.V) := fun F a b _ hs x y hf hxy ↦
    cyc_reachable_interval n i j hn hi1 hij hjn F hxy y.2 fun r hr1 hr2 ↦
      hs r (fun h ↦ hf r (Or.inl h) ⟨hr1, hr2⟩) (fun h ↦ hf r (Or.inr h) ⟨hr1, hr2⟩)
  have harc3 : ∀ (F : Set Γ.Edge) (r₁ r₂ r₃ : Fin n), r₁.1 < r₂.1 → r₂.1 < r₃.1 →
      (∀ r : Fin n, r ≠ r₁ → r ≠ r₂ → r ≠ r₃ → cEdge r ∈ F) →
      ∀ u v : Γ.V,
        (((u : Fin n).1 ≤ r₁.1 ∨ r₃.1 < (u : Fin n).1) ∧
          ((v : Fin n).1 ≤ r₁.1 ∨ r₃.1 < (v : Fin n).1)) ∨
        ((r₁.1 < (u : Fin n).1 ∧ (u : Fin n).1 ≤ r₂.1) ∧
          (r₁.1 < (v : Fin n).1 ∧ (v : Fin n).1 ≤ r₂.1)) ∨
        ((r₂.1 < (u : Fin n).1 ∧ (u : Fin n).1 ≤ r₃.1) ∧
          (r₂.1 < (v : Fin n).1 ∧ (v : Fin n).1 ≤ r₃.1)) →
        (Γ.toGraph.restrict F).Reachable u v := fun F r₁ r₂ r₃ h12 h23 hF u v h ↦ by
    have hseg : ∀ a b : Fin n, a.1 ≤ b.1 →
        (b.1 ≤ r₁.1 ∨ (r₁.1 < a.1 ∧ b.1 ≤ r₂.1) ∨ (r₂.1 < a.1 ∧ b.1 ≤ r₃.1) ∨ r₃.1 < a.1) →
        (Γ.toGraph.restrict F).Reachable (a : Γ.V) (b : Γ.V) := fun a b hab hreg ↦
      cyc_reachable_interval n i j hn hi1 hij hjn F hab b.2 fun r hr1 hr2 ↦
        hF r (fun h ↦ by subst h; rcases hreg with h1 | ⟨h2, _⟩ | ⟨h3, _⟩ | h4 <;> omega)
          (fun h ↦ by subst h; rcases hreg with h1 | ⟨_, h2⟩ | ⟨h3, _⟩ | h4 <;> omega)
          (fun h ↦ by subst h; rcases hreg with h1 | ⟨_, h2⟩ | ⟨_, h3⟩ | h4 <;> omega)
    rcases h with ⟨hu, hv⟩ | ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩ | ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩
    · have hto0 : ∀ w : Fin n, (w.1 ≤ r₁.1 ∨ r₃.1 < w.1) →
          (Γ.toGraph.restrict F).Reachable (w : Γ.V) v₀ := fun w hw ↦ hw.elim
        (fun hw1 ↦ (hseg v₀ w (Nat.zero_le _) (Or.inl hw1)).symm)
        (fun hw2 ↦ (hseg w ⟨n - 1, by omega⟩ (show w.1 ≤ n - 1 by omega)
          (Or.inr (Or.inr (Or.inr hw2)))).trans (cyc_wrap_reachable n i j hn hi1 hij hjn F
            (hF ⟨n - 1, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
              (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
              (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega))))
      exact (hto0 u hu).trans (hto0 v hv).symm
    · exact if hle : (u : Fin n).1 ≤ (v : Fin n).1 then
          hseg u v hle (Or.inr (Or.inl ⟨hu1, hv2⟩))
        else (hseg v u (by omega) (Or.inr (Or.inl ⟨hv1, hu2⟩))).symm
    · exact if hle : (u : Fin n).1 ≤ (v : Fin n).1 then
          hseg u v hle (Or.inr (Or.inr (Or.inl ⟨hu1, hv2⟩)))
        else (hseg v u (by omega) (Or.inr (Or.inr (Or.inl ⟨hv1, hu2⟩)))).symm
  have hch_of_3 : ∀ r₁ r₂ r₃ : Fin n,
      (Γ.toGraph.restrict (Set.univ \ {cEdge r₁, cEdge r₂, cEdge r₃})).IsLink chord
        (⟨i - 1, by omega⟩ : Fin n) (⟨j - 1, by omega⟩ : Fin n) := fun r₁ r₂ r₃ ↦
    ⟨⟨trivial, fun h ↦ h.elim (hc_ne_ch r₁).symm fun h' ↦ h'.elim (hc_ne_ch r₂).symm
        (hc_ne_ch r₃).symm⟩, cycChord_isLink n i j hn hi1 hij hjn⟩
  have hfree3 : ∀ (r₁ r₂ r₃ r : Fin n), r ≠ r₁ → r ≠ r₂ → r ≠ r₃ →
      cEdge r ∈ (Set.univ \ {cEdge r₁, cEdge r₂, cEdge r₃} : Set Γ.Edge) :=
    fun r₁ r₂ r₃ r h1 h2 h3 ↦ ⟨trivial, fun h ↦ h.elim (fun he ↦ h1 (hc_inj he))
      fun h' ↦ h'.elim (fun he ↦ h2 (hc_inj he)) (fun he ↦ h3 (hc_inj he))⟩
  have hVcard : Nat.card Γ.V = n := Nat.card_fin n
  have hnc3 : ∀ x y z : Γ.Edge, x ≠ y → x ≠ z → y ≠ z →
      (Set.univ \ {x, y, z} : Set Γ.Edge).ncard + 2 = Nat.card Γ.V := fun x y z h1 h2 h3 ↦
    have h3c : ({x, y, z} : Set Γ.Edge).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [h1, h2]), Set.ncard_pair h3]
    ncard_sdiff_eq_add_two hcardE (by rw [h3c, hVcard])
  have hB_iff : ∀ {r₁ r₂ r₃ : Fin n} (h12 : r₁.1 < r₂.1) (h23 : r₂.1 < r₃.1),
      IsSegmentalForest Γ {v₀, v₁} (Set.univ \ {cEdge r₁, cEdge r₂, cEdge r₃}) ↔
        (r₁.1 < i - 1 ∧ i - 1 ≤ r₂.1 ∧ r₂.1 < j - 1 ∧ j - 1 ≤ r₃.1) ∨
        (r₁.1 < i - 1 ∧ i - 1 ≤ r₂.1 ∧ r₂.1 < t - 1 ∧ t - 1 ≤ r₃.1 ∧ r₃.1 < j - 1) ∨
        (i - 1 ≤ r₁.1 ∧ r₁.1 < t - 1 ∧ t - 1 ≤ r₂.1 ∧ r₂.1 < j - 1 ∧ j - 1 ≤ r₃.1) := by
    intro r₁ r₂ r₃ h12 h23; have h13 : r₁.1 < r₃.1 := lt_trans h12 h23
    let F : Set Γ.Edge := Set.univ \ {cEdge r₁, cEdge r₂, cEdge r₃}
    have h3 := harc3 F r₁ r₂ r₃ h12 h23 (hfree3 r₁ r₂ r₃)
    rw [isSegmentalForest_pair_iff_reach_and_ncard Γ hne]
    refine ⟨fun hF ↦ ?_, fun hcond ↦ ?_⟩
    · have h1_lt_t : r₁.1 < t - 1 := by
        by_contra hge
        exact hF.1 (h3 v₀ v₁ (Or.inl ⟨Or.inl (Nat.zero_le _), Or.inl (by omega)⟩))
      have ht_le_3 : t - 1 ≤ r₃.1 := by
        by_contra hlt
        exact hF.1 (h3 v₀ v₁ (Or.inl ⟨Or.inl (Nat.zero_le _), Or.inr (by omega)⟩))
      have h_no_same : ¬ ((i - 1 ≤ r₁.1 ∧ (j - 1 ≤ r₁.1 ∨ r₃.1 < j - 1)) ∨
          (r₁.1 < i - 1 ∧ i - 1 ≤ r₂.1 ∧ r₁.1 < j - 1 ∧ j - 1 ≤ r₂.1) ∨
          (r₂.1 < i - 1 ∧ i - 1 ≤ r₃.1 ∧ r₂.1 < j - 1 ∧ j - 1 ≤ r₃.1)) := fun hsame ↦ by
        by_cases ht2 : t - 1 ≤ r₂.1
        · exact (hF.2.1 (⟨r₂.1 + 1, by omega⟩ : Fin n)).elim
            (cyc_cut_sep n i j hn hi1 hij hjn F r₂ r₃ h23 (fun ⟨_, h⟩ ↦ h (Or.inr (Or.inl rfl)))
              (fun ⟨_, h⟩ ↦ h (Or.inr (Or.inr rfl))) (fun _ ↦ by
                rcases hsame with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega)
              (x := (⟨r₂.1 + 1, by omega⟩ : Fin n)) (y := v₀)
              ⟨by dsimp only; omega, by dsimp only; omega⟩ (by rw [hv₀]; omega))
            (cyc_cut_sep n i j hn hi1 hij hjn F r₂ r₃ h23 (fun ⟨_, h⟩ ↦ h (Or.inr (Or.inl rfl)))
              (fun ⟨_, h⟩ ↦ h (Or.inr (Or.inr rfl))) (fun _ ↦ by
                rcases hsame with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega)
              (x := (⟨r₂.1 + 1, by omega⟩ : Fin n)) (y := v₁)
              ⟨by dsimp only; omega, by dsimp only; omega⟩ (by rw [hv₁]; omega))
        · exact (hF.2.1 (⟨r₁.1 + 1, by omega⟩ : Fin n)).elim
            (cyc_cut_sep n i j hn hi1 hij hjn F r₁ r₂ h12 (fun ⟨_, h⟩ ↦ h (Or.inl rfl))
              (fun ⟨_, h⟩ ↦ h (Or.inr (Or.inl rfl))) (fun _ ↦ by
                rcases hsame with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega)
              (x := (⟨r₁.1 + 1, by omega⟩ : Fin n)) (y := v₀)
              ⟨by dsimp only; omega, by dsimp only; omega⟩ (by rw [hv₀]; omega))
            (cyc_cut_sep n i j hn hi1 hij hjn F r₁ r₂ h12 (fun ⟨_, h⟩ ↦ h (Or.inl rfl))
              (fun ⟨_, h⟩ ↦ h (Or.inr (Or.inl rfl))) (fun _ ↦ by
                rcases hsame with ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega)
              (x := (⟨r₁.1 + 1, by omega⟩ : Fin n)) (y := v₁)
              ⟨by dsimp only; omega, by dsimp only; omega⟩ (by rw [hv₁]; omega))
      by_cases h1 : r₁.1 < i - 1
      · by_cases h3j : j - 1 ≤ r₃.1
        · have h2a : i - 1 ≤ r₂.1 := by
            by_contra hlt; exact h_no_same (Or.inr (Or.inr ⟨by omega, by omega, by omega, h3j⟩))
          have h2b : r₂.1 < j - 1 := by
            by_contra hge; exact h_no_same (Or.inr (Or.inl ⟨h1, h2a, by omega, by omega⟩))
          exact Or.inl ⟨h1, h2a, h2b, h3j⟩
        · have h2a : i - 1 ≤ r₂.1 := by
            by_contra hlt
            exact hF.1 ((h3 v₀ ⟨j - 1, by omega⟩ (Or.inl ⟨Or.inl (Nat.zero_le _),
              Or.inr (by dsimp only; omega)⟩)).trans ((hch_of_3 r₁ r₂ r₃).symm.reachable.trans
                (h3 _ v₁ (Or.inr (Or.inr ⟨⟨by dsimp only; omega, by dsimp only; omega⟩,
                  by omega, by omega⟩)))))
          have h2b : r₂.1 < t - 1 := by
            by_contra hge
            exact hF.1 ((h3 v₀ ⟨j - 1, by omega⟩ (Or.inl ⟨Or.inl (Nat.zero_le _),
              Or.inr (by dsimp only; omega)⟩)).trans ((hch_of_3 r₁ r₂ r₃).symm.reachable.trans
                (h3 _ v₁ (Or.inr (Or.inl ⟨⟨h1, h2a⟩, by omega, by omega⟩)))))
          exact Or.inr (Or.inl ⟨h1, h2a, h2b, ht_le_3, by omega⟩)
      · have h3j : j - 1 ≤ r₃.1 := by
          by_contra hlt; exact h_no_same (Or.inl ⟨by omega, Or.inr (by omega)⟩)
        have h2a : t - 1 ≤ r₂.1 := by
          by_contra hlt
          exact hF.1 ((h3 v₀ ⟨i - 1, by omega⟩ (Or.inl ⟨Or.inl (Nat.zero_le _),
            Or.inl (by dsimp only; omega)⟩)).trans ((hch_of_3 r₁ r₂ r₃).reachable.trans
              (h3 _ v₁ (Or.inr (Or.inr ⟨⟨by dsimp only; omega, h3j⟩, by omega, by omega⟩)))))
        have h2b : r₂.1 < j - 1 := by
          by_contra hge
          exact hF.1 ((h3 v₀ ⟨i - 1, by omega⟩ (Or.inl ⟨Or.inl (Nat.zero_le _),
            Or.inl (by dsimp only; omega)⟩)).trans ((hch_of_3 r₁ r₂ r₃).reachable.trans
              (h3 _ v₁ (Or.inr (Or.inl ⟨⟨by dsimp only; omega, by dsimp only; omega⟩,
                by omega, by omega⟩)))))
        exact Or.inr (Or.inr ⟨by omega, h1_lt_t, h2a, h2b, h3j⟩)
    · refine ⟨?_, fun u ↦ ?_, hnc3 (cEdge r₁) (cEdge r₂) (cEdge r₃)
          (fun h ↦ h12.ne (congrArg Fin.val (hc_inj h)))
          (fun h ↦ h13.ne (congrArg Fin.val (hc_inj h)))
          (fun h ↦ h23.ne (congrArg Fin.val (hc_inj h)))⟩
      · rcases hcond with ⟨h1, h2, h3a, h4⟩ | ⟨h1, h2, h3a, h4, h5⟩ | ⟨h1, h2, h3a, h4, h5⟩
        · exact fun hr ↦ cyc_cut_sep n i j hn hi1 hij hjn F r₁ r₃ h13
            (fun ⟨_, h⟩ ↦ h (Or.inl rfl)) (fun ⟨_, h⟩ ↦ h (Or.inr (Or.inr rfl)))
            (fun _ ↦ by omega) (x := v₁) (y := v₀) ⟨by omega, by omega⟩
            (by rw [hv₀]; omega) hr.symm
        · exact fun hr ↦ cyc_cut_sep n i j hn hi1 hij hjn F r₂ r₃ h23
            (fun ⟨_, h⟩ ↦ h (Or.inr (Or.inl rfl))) (fun ⟨_, h⟩ ↦ h (Or.inr (Or.inr rfl)))
            (fun _ ↦ by omega) (x := v₁) (y := v₀) ⟨by omega, by omega⟩
            (by rw [hv₀]; omega) hr.symm
        · exact fun hr ↦ cyc_cut_sep n i j hn hi1 hij hjn F r₁ r₂ h12
            (fun ⟨_, h⟩ ↦ h (Or.inl rfl)) (fun ⟨_, h⟩ ↦ h (Or.inr (Or.inl rfl)))
            (fun _ ↦ by omega) (x := v₁) (y := v₀) ⟨by omega, by omega⟩
            (by rw [hv₀]; omega) hr.symm
      · by_cases hu0 : (u : Fin n).1 ≤ r₁.1 ∨ r₃.1 < (u : Fin n).1
        · exact Or.inl (h3 u v₀ (Or.inl ⟨hu0, Or.inl (Nat.zero_le _)⟩))
        · rcases hcond with ⟨h1, h2, h3a, h4⟩ | ⟨h1, h2, h3a, h4, h5⟩ | ⟨h1, h2, h3a, h4, h5⟩
          · by_cases hu1 : (u : Fin n).1 ≤ r₂.1
            · have hui := h3 u ⟨i - 1, by omega⟩ (Or.inr (Or.inl ⟨⟨by omega, hu1⟩, h1, h2⟩))
              by_cases hbt : t - 1 ≤ r₂.1
              · exact Or.inr (hui.trans (h3 _ v₁
                  (Or.inr (Or.inl ⟨⟨h1, h2⟩, by omega, by omega⟩))))
              · exact Or.inr (hui.trans ((hch_of_3 r₁ r₂ r₃).reachable.trans
                  (h3 _ v₁ (Or.inr (Or.inr ⟨⟨h3a, h4⟩, by omega, by omega⟩)))))
            · have huj := h3 u ⟨j - 1, by omega⟩ (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, h3a, h4⟩))
              by_cases hbt : t - 1 ≤ r₂.1
              · exact Or.inr (huj.trans ((hch_of_3 r₁ r₂ r₃).symm.reachable.trans
                  (h3 _ v₁ (Or.inr (Or.inl ⟨⟨h1, h2⟩, by omega, by omega⟩)))))
              · exact Or.inr (huj.trans (h3 _ v₁
                  (Or.inr (Or.inr ⟨⟨h3a, h4⟩, by omega, by omega⟩))))
          · by_cases hu1 : (u : Fin n).1 ≤ r₂.1
            · exact Or.inl ((h3 u ⟨i - 1, by omega⟩
                (Or.inr (Or.inl ⟨⟨by omega, hu1⟩, h1, h2⟩))).trans
                ((hch_of_3 r₁ r₂ r₃).reachable.trans
                  (h3 _ v₀ (Or.inl ⟨Or.inr h5, Or.inl (Nat.zero_le _)⟩))))
            · exact Or.inr (h3 u v₁ (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, by omega, by omega⟩)))
          · by_cases hu1 : (u : Fin n).1 ≤ r₂.1
            · exact Or.inr (h3 u v₁ (Or.inr (Or.inl ⟨⟨by omega, hu1⟩, by omega, by omega⟩)))
            · exact Or.inl ((h3 u ⟨j - 1, by omega⟩
                (Or.inr (Or.inr ⟨⟨by omega, by omega⟩, h4, h5⟩))).trans
                ((hch_of_3 r₁ r₂ r₃).symm.reachable.trans
                  (h3 _ v₀ (Or.inl ⟨Or.inl h1, Or.inl (Nat.zero_le _)⟩))))
  have hMem : ∀ idx : Idx, IsSegmentalForest Γ {v₀, v₁} (toSet idx) := fun idx ↦ by
    rcases idx with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨⟨a, ha⟩, ⟨b, hb1, hb2⟩⟩, ⟨c, hc⟩⟩ |
        ⟨⟨⟨a, ha⟩, ⟨b, hb1, hb2⟩⟩, ⟨c, hc1, hc2⟩⟩ | ⟨⟨⟨a, ha1, ha2⟩, ⟨b, hb1, hb2⟩⟩, ⟨c, hc⟩⟩
    · let F : Set Γ.Edge := Set.univ \ {chord, cEdge a, cEdge b}
      change IsSegmentalForest Γ {v₀, v₁} F
      rw [isSegmentalForest_pair_iff_reach_and_ncard Γ hne]
      have hab_lt : a.1 < b.1 := Nat.lt_of_lt_of_le ha hb
      refine ⟨fun hr ↦ cyc_cut_sep n i j hn hi1 hij hjn F a b hab_lt
          (fun ⟨_, h⟩ ↦ h (Or.inr (Or.inl rfl))) (fun ⟨_, h⟩ ↦ h (Or.inr (Or.inr rfl)))
          (fun ⟨_, h⟩ ↦ (h (Or.inl rfl)).elim) (x := v₁) (y := v₀) ⟨by omega, by omega⟩
          (by rw [hv₀]; omega) hr.symm,
        fun u ↦ ?_, hnc3 chord (cEdge a) (cEdge b) (hc_ne_ch a).symm (hc_ne_ch b).symm
          fun h ↦ hab_lt.ne (congrArg Fin.val (hc_inj h))⟩
      have hfree : ∀ r : Fin n, r ≠ a → r ≠ b → cEdge r ∈ F := fun r h1 h2 ↦
        ⟨trivial, fun h ↦ h.elim (hc_ne_ch r) fun h' ↦ h'.elim (fun he ↦ h1 (hc_inj he))
          (fun he ↦ h2 (hc_inj he))⟩
      by_cases hu1 : (u : Fin n).1 ≤ a.1
      · exact Or.inl (harc2 F a b hab_lt hfree v₀ u
          (by rintro r (rfl | rfl) ⟨_, hr2⟩ <;> omega) (Nat.zero_le _)).symm
      · by_cases hu2 : (u : Fin n).1 ≤ b.1
        · by_cases hut : (u : Fin n).1 ≤ t - 1
          · exact Or.inr (harc2 F a b hab_lt hfree u v₁
              (by rintro r (rfl | rfl) ⟨hr1, hr2⟩ <;> omega) hut)
          · exact Or.inr (harc2 F a b hab_lt hfree v₁ u
              (by rintro r (rfl | rfl) ⟨hr1, _⟩ <;> omega) (by omega)).symm
        · exact Or.inl ((harc2 F a b hab_lt hfree u ⟨n - 1, by omega⟩
            (by rintro r (rfl | rfl) ⟨hr1, _⟩ <;> omega)
            (show (u : Fin n).1 ≤ n - 1 by have := (u : Fin n).2; omega)).trans
            (cyc_wrap_reachable n i j hn hi1 hij hjn F
              (hfree ⟨n - 1, by omega⟩
                (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
                (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega))))
    · exact (hB_iff (Nat.lt_of_lt_of_le ha hb1) (Nat.lt_of_lt_of_le hb2 hc)).mpr
        (Or.inl ⟨ha, hb1, hb2, hc⟩)
    · exact (hB_iff (Nat.lt_of_lt_of_le ha hb1) (Nat.lt_of_lt_of_le hb2 hc1)).mpr
        (Or.inr (Or.inl ⟨ha, hb1, hb2, hc1, hc2⟩))
    · exact (hB_iff (Nat.lt_of_lt_of_le ha2 hb1) (Nat.lt_of_lt_of_le hb2 hc)).mpr
        (Or.inr (Or.inr ⟨ha1, ha2, hb1, hb2, hc⟩))
  let tripleOf : (P_B1 ⊕ (P_B2a ⊕ P_B2b)) → Fin n × Fin n × Fin n
    | .inl ((a, b), c) => (a.1, b.1, c.1)
    | .inr (.inl ((a, b), c)) => (a.1, b.1, c.1)
    | .inr (.inr ((a, b), c)) => (a.1, b.1, c.1)
  have htriple_ord : ∀ u : P_B1 ⊕ (P_B2a ⊕ P_B2b),
      (tripleOf u).1.1 < (tripleOf u).2.1.1 ∧ (tripleOf u).2.1.1 < (tripleOf u).2.2.1 := by
    rintro (⟨⟨⟨a, ha⟩, ⟨b, hb1, hb2⟩⟩, ⟨c, hc⟩⟩ |
        ⟨⟨⟨a, ha⟩, ⟨b, hb1, hb2⟩⟩, ⟨c, hc1, hc2⟩⟩ | ⟨⟨⟨a, ha1, ha2⟩, ⟨b, hb1, hb2⟩⟩, ⟨c, hc⟩⟩) <;>
      simp only [tripleOf] <;> omega
  have htriple_inj : Function.Injective tripleOf := fun u v huv ↦ by
    have hteq : tripleOf u = tripleOf v := huv
    rcases u with ⟨⟨⟨a, ha⟩, ⟨b, hb1, hb2⟩⟩, ⟨c, hc⟩⟩ |
        ⟨⟨⟨a, ha⟩, ⟨b, hb1, hb2⟩⟩, ⟨c, hc1, hc2⟩⟩ | ⟨⟨⟨a, ha1, ha2⟩, ⟨b, hb1, hb2⟩⟩, ⟨c, hc⟩⟩ <;>
      rcases v with ⟨⟨⟨a', ha'⟩, ⟨b', hb1', hb2'⟩⟩, ⟨c', hc'⟩⟩ |
        ⟨⟨⟨a', ha'⟩, ⟨b', hb1', hb2'⟩⟩, ⟨c', hc1', hc2'⟩⟩ |
        ⟨⟨⟨a', ha1', ha2'⟩, ⟨b', hb1', hb2'⟩⟩, ⟨c', hc'⟩⟩ <;>
      simp only [tripleOf, Prod.mk.injEq] at hteq <;>
      rcases hteq with ⟨rfl, rfl, rfl⟩ <;> first | rfl | omega
  have htoSet_B : ∀ u : P_B1 ⊕ (P_B2a ⊕ P_B2b), toSet (.inr u) =
      Set.univ \ {cEdge (tripleOf u).1, cEdge (tripleOf u).2.1, cEdge (tripleOf u).2.2} := by
    rintro (⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩ | ⟨⟨_, _⟩, _⟩) <;> rfl
  have hInj : Function.Injective toSet := fun x y hxy ↦ by
    have hc_mem : ∀ u a b,
        (Set.univ \ {chord, cEdge a, cEdge b} : Set Γ.Edge) ≠
          Set.univ \ {cEdge (tripleOf u).1, cEdge (tripleOf u).2.1, cEdge (tripleOf u).2.2} :=
      fun u a b h ↦ by
        have hm : chord ∈ ({cEdge (tripleOf u).1, cEdge (tripleOf u).2.1,
            cEdge (tripleOf u).2.2} : Set Γ.Edge) :=
          sdiff_eq_of_eq h ▸ (Or.inl rfl : chord ∈ ({chord, cEdge a, cEdge b} : Set Γ.Edge))
        exact hm.elim (hc_ne_ch _).symm fun h' ↦ h'.elim (hc_ne_ch _).symm (hc_ne_ch _).symm
    rcases x with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | u <;> rcases y with ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ | v
    · obtain ⟨rfl, rfl⟩ := sorted_pair_eq (Nat.lt_of_lt_of_le ha hb) (Nat.lt_of_lt_of_le ha' hb')
        (pair_chord_eq hc_inj hc_ne_ch (sdiff_eq_of_eq hxy))
      rfl
    · rw [htoSet_B v] at hxy; exact (hc_mem v a b hxy).elim
    · rw [htoSet_B u] at hxy; exact (hc_mem u a' b' hxy.symm).elim
    · rw [htoSet_B u, htoSet_B v] at hxy
      have hset : ({(tripleOf u).1, (tripleOf u).2.1, (tripleOf u).2.2} : Set (Fin n)) =
          {(tripleOf v).1, (tripleOf v).2.1, (tripleOf v).2.2} := by
        ext r; have hr := congrArg (cEdge r ∈ ·) (sdiff_eq_of_eq hxy)
        simpa [hc_inj.eq_iff] using hr
      obtain ⟨h1, h2, h3'⟩ := sorted_triple_eq (htriple_ord u).1 (htriple_ord u).2
        (htriple_ord v).1 (htriple_ord v).2 hset
      exact congrArg Sum.inr (htriple_inj (Prod.ext h1 (Prod.ext h2 h3')))
  have hSurj : ∀ F ∈ segmentalForestSets Γ {v₀, v₁}, ∃ idx, toSet idx = F := fun F hF ↦ by
    rw [mem_segmentalForestSets_iff] at hF
    have hF' := (isSegmentalForest_pair_iff_reach_and_ncard Γ hne F).mp hF
    obtain ⟨e₁, e₂, e₃, h12, h13, h23, hF_eq⟩ :=
      compl_ncard_eq_three hcardE (by rw [hVcard]) hF'.2.2
    by_cases hch_out : chord ∈ ({e₁, e₂, e₃} : Set Γ.Edge)
    · obtain ⟨a, b, hab, htriple⟩ :=
        triple_sort_chord hc_ne_ch (cycEdge_cases n i j hn hi1 hij hjn) h12 h13 h23 hch_out
      rw [htriple] at hF_eq
      have hfree : ∀ r : Fin n, r ≠ a → r ≠ b → cEdge r ∈ F := fun r h1 h2 ↦ by
        rw [hF_eq]; exact ⟨trivial, fun h ↦ h.elim (hc_ne_ch r)
          fun h' ↦ h'.elim (fun he ↦ h1 (hc_inj he)) (fun he ↦ h2 (hc_inj he))⟩
      have ha : a.1 < t - 1 := by
        by_contra hge
        exact hF'.1 (harc2 F a b hab hfree v₀ v₁
          (by rintro r (rfl | rfl) ⟨_, hr2⟩ <;> omega) (Nat.zero_le _))
      have hb : t - 1 ≤ b.1 := by
        by_contra hlt
        exact hF'.1 ((harc2 F a b hab hfree v₁ ⟨n - 1, by omega⟩
          (by rintro r (rfl | rfl) ⟨hr1, _⟩ <;> omega) (by dsimp only; omega)).trans
          (cyc_wrap_reachable n i j hn hi1 hij hjn F
            (hfree ⟨n - 1, by omega⟩
              (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)
              (fun h ↦ by have := congrArg Fin.val h; dsimp only at this; omega)))).symm
      exact ⟨.inl (⟨a, ha⟩, ⟨b, hb⟩), hF_eq.symm⟩
    · obtain ⟨r₁, r₂, r₃, h12lt, h23lt, htriple⟩ :=
        triple_sort_no_chord (cycEdge_cases n i j hn hi1 hij hjn) h12 h13 h23 hch_out
      rw [htriple] at hF_eq; subst hF_eq
      rcases (hB_iff h12lt h23lt).mp hF with ⟨h1, h2a, h2b, h3j⟩ |
          ⟨h1, h2a, h2b, ht3, h3j⟩ | ⟨h1a, h1b, h2a, h2b, h3j⟩
      · exact ⟨.inr (.inl ((⟨r₁, h1⟩, ⟨r₂, h2a, h2b⟩), ⟨r₃, h3j⟩)), rfl⟩
      · exact ⟨.inr (.inr (.inl ((⟨r₁, h1⟩, ⟨r₂, h2a, h2b⟩), ⟨r₃, ht3, h3j⟩))), rfl⟩
      · exact ⟨.inr (.inr (.inr ((⟨r₁, h1a, h1b⟩, ⟨r₂, h2a, h2b⟩), ⟨r₃, h3j⟩))), rfl⟩
  have e : Idx ≃ segmentalForestSets Γ {v₀, v₁} :=
    Equiv.ofBijective (fun idx ↦ ⟨toSet idx, (mem_segmentalForestSets_iff ..).mpr (hMem idx)⟩)
      ⟨fun _ _ h ↦ hInj (congrArg Subtype.val h), fun ⟨F, hF⟩ ↦
        let ⟨idx, hidx⟩ := hSurj F hF; ⟨idx, Subtype.ext hidx⟩⟩
  change segmentalForestCount Γ {v₀, v₁} = _
  rw [segmentalForestCount_def, ← Nat.card_coe_set_eq, ← Nat.card_congr e, Nat.card_sum,
    Nat.card_sum, Nat.card_sum, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod,
    Nat.card_prod, Nat.card_prod, Nat.card_prod,
    fin_card_lt (t - 1) (by omega), fin_card_ge (t - 1),
    fin_card_lt (i - 1) (by omega), fin_card_ico (i - 1) (j - 1) (by omega),
    fin_card_ge (j - 1), fin_card_ico (i - 1) (t - 1) (by omega),
    fin_card_ico (t - 1) (j - 1) (by omega),
    show n - (t - 1) = n - t + 1 by omega, show j - 1 - (i - 1) = j - i by omega,
    show n - (j - 1) = n - j + 1 by omega, show t - 1 - (i - 1) = t - i by omega,
    show j - 1 - (t - 1) = j - t by omega]
  zify [show 1 ≤ t by omega, show t ≤ n by omega, show 1 ≤ i by omega, show i ≤ j by omega,
    show j ≤ n by omega, show i ≤ t by omega, show t ≤ j by omega]
  ring

/-- Counterexample to the printed formula of Proposition 7.8 in `arXiv:2508.15677`:
on `C_5(3; 2, 4)` (`n = 5`, `t = 3`, `i = 2`, `j = 4`), every standing assumption holds
(including `2 ≤ t ≤ ⌈n/2⌉ = 3`, `2 ≤ i ≤ t - 1`, and `t + 1 ≤ j ≤ n`), yet the exact count is
`13` whereas the printed formula evaluates to `14`. -/
theorem prop_7_7_counterexample :
    let n := 5
    let t := 3
    let i := 2
    let j := 4
    2 ≤ t ∧ t ≤ (n + 1) / 2 ∧ 2 ≤ i ∧ i ≤ t - 1 ∧ t + 1 ≤ j ∧ j ≤ n ∧
      segmentalForestCount (modifiedCycleGraph n i j (by omega) (by omega) (by omega) (by omega))
        {⟨0, by omega⟩, ⟨t - 1, by omega⟩} = 13 ∧
      (n - j + 1) * ((i - 1) * (j - i + 1) + (t - i)) +
        (j - t) * ((t - i) * (n - j + i + 2) + (i - 1)) = 14 := by
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, by decide⟩
  rw [segmentalForestCount_modifiedCycleGraph_cross_arc 5 3 2 4 (by omega) (by omega) (by omega)
    (by omega)]

end ModifiedCycleGraphs

/-! ### 2. Section 7.3 — Complete Graphs `K(n)` -/

section CompleteGraphs

/-- The complete graph `K(n)` as a Serre graph on `Fin n` with one undirected edge between every
pair of distinct vertices. -/
@[expose] def completeSerreGraph (n : ℕ) : SerreGraph where
  V := Fin n
  E := {p : Fin n × Fin n // p.1 ≠ p.2}
  src e := e.1.1
  rev e := ⟨(e.1.2, e.1.1), e.2.symm⟩
  rev_rev _ := rfl
  rev_ne e h := e.2.symm (congrArg (fun x : {p : Fin n × Fin n // p.1 ≠ p.2} ↦ x.1.1) h)

private theorem completeEdge_ends (n : ℕ) (a b : Fin n) (hab : a ≠ b) :
    (completeSerreGraph n).edgeEnds
      ((completeSerreGraph n).edge (⟨(a, b), hab⟩ : (completeSerreGraph n).E)) =
      s((a : (completeSerreGraph n).V), (b : (completeSerreGraph n).V)) := by
  let d : (completeSerreGraph n).E := ⟨(a, b), hab⟩
  change (completeSerreGraph n).edgeEnds ((completeSerreGraph n).edge d) = _
  rw [(completeSerreGraph n).edgeEnds_edge d, (completeSerreGraph n).tgt_def d]; rfl

private theorem completeEdge_isLink (n : ℕ) (a b : Fin n) (hab : a ≠ b) :
    (completeSerreGraph n).toGraph.IsLink
      ((completeSerreGraph n).edge (⟨(a, b), hab⟩ : (completeSerreGraph n).E))
      (a : (completeSerreGraph n).V) (b : (completeSerreGraph n).V) :=
  ((completeSerreGraph n).toGraph_isLink _ _ _).mpr (completeEdge_ends n a b hab)

private theorem completeEdge_ends_injective (n : ℕ) :
    Function.Injective (completeSerreGraph n).edgeEnds := fun q₁ q₂ h ↦ by
  let Γ := completeSerreGraph n
  obtain ⟨⟨⟨a₁, b₁⟩, h₁⟩, rfl⟩ := Γ.edge_surjective q₁
  obtain ⟨⟨⟨a₂, b₂⟩, h₂⟩, rfl⟩ := Γ.edge_surjective q₂
  have hs : s(a₁, b₁) = s(a₂, b₂) :=
    (completeEdge_ends n a₁ b₁ h₁).symm.trans (h.trans (completeEdge_ends n a₂ b₂ h₂))
  let d₁ : Γ.E := ⟨(a₁, b₁), h₁⟩; let d₂ : Γ.E := ⟨(a₂, b₂), h₂⟩
  change Γ.edge d₁ = Γ.edge d₂; rw [Γ.edge_eq_iff]
  rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [Or.inl rfl, Or.inr rfl]

private def restrictCompleteSimpleGraph (n : ℕ) (F : Set (completeSerreGraph n).Edge) :
    SimpleGraph (Fin n) where
  Adj u v := ∃ q ∈ F, (completeSerreGraph n).toGraph.IsLink q
    (u : (completeSerreGraph n).V) (v : (completeSerreGraph n).V)
  symm := ⟨fun _ _ ⟨q, hq, hl⟩ ↦ ⟨q, hq, hl.symm⟩⟩
  loopless := ⟨fun u ⟨q, _, hl⟩ ↦ by
    obtain ⟨⟨⟨a, b⟩, hab⟩, rfl⟩ := (completeSerreGraph n).edge_surjective q
    have hs : s(a, b) = s(u, u) := (completeEdge_ends n a b hab).symm.trans
      (((completeSerreGraph n).toGraph_isLink _ _ _).mp hl)
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hab rfl⟩

private noncomputable def restrictCompleteIsoSimple (n : ℕ)
    (F : Set (completeSerreGraph n).Edge) :
    Graph.Iso ((completeSerreGraph n).toGraph.restrict F)
      (Graph.ofSimpleGraph (restrictCompleteSimpleGraph n F)) where
  vertexEquiv := ⟨fun ⟨u, _⟩ ↦ ⟨u, by rw [Graph.vertexSet_ofSimpleGraph]; trivial⟩,
    fun ⟨u, _⟩ ↦ ⟨u, by rw [Graph.vertexSet_restrict, SerreGraph.vertexSet_toGraph]; trivial⟩,
    fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  edgeEquiv := Equiv.ofBijective
    (fun ⟨q, hq⟩ ↦ ⟨(completeSerreGraph n).edgeEnds q, by
      rw [Graph.edgeSet_ofSimpleGraph]
      obtain ⟨⟨⟨a, b⟩, hab⟩, rfl⟩ := (completeSerreGraph n).edge_surjective q
      simp only [Graph.edgeSet_restrict, SerreGraph.edgeSet_toGraph, Set.univ_inter] at hq
      rw [completeEdge_ends]
      exact ⟨_, hq, completeEdge_isLink n a b hab⟩⟩)
    ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (completeEdge_ends_injective n (congrArg Subtype.val h)),
     fun ⟨s, hs⟩ ↦ by
      rw [Graph.edgeSet_ofSimpleGraph] at hs
      induction s using Sym2.ind with | _ a b =>
      obtain ⟨q, hqF, hl⟩ := hs
      exact ⟨⟨q, by rwa [Graph.edgeSet_restrict, SerreGraph.edgeSet_toGraph, Set.univ_inter]⟩,
        Subtype.ext (((completeSerreGraph n).toGraph_isLink q a b).mp hl)⟩⟩
  map_isLink_iff := fun ⟨q, hq⟩ ⟨u, _⟩ ⟨v, _⟩ ↦ by
    simp only [Graph.edgeSet_restrict, SerreGraph.edgeSet_toGraph, Set.univ_inter] at hq
    let G := restrictCompleteSimpleGraph n F
    let u' : Fin n := u; let v' : Fin n := v
    let s : Sym2 (Fin n) := (completeSerreGraph n).edgeEnds q
    have hl1 : (Graph.ofSimpleGraph G).IsLink s u' v' ↔ G.Adj u' v' ∧ s = s(u', v') := by
      rw [Graph.ofSimpleGraph_isLink]
      exact ⟨fun ⟨heq, hm⟩ ↦ ⟨by rwa [heq, SimpleGraph.mem_edgeSet] at hm, heq⟩,
        fun ⟨ha, heq⟩ ↦ ⟨heq, by rwa [heq, SimpleGraph.mem_edgeSet]⟩⟩
    have hl2 : (completeSerreGraph n).toGraph.IsLink q u v ↔ s = s(u', v') :=
      (completeSerreGraph n).toGraph_isLink q u v
    change (Graph.ofSimpleGraph G).IsLink s u' v' ↔
      q ∈ F ∧ (completeSerreGraph n).toGraph.IsLink q u v
    rw [hl1, hl2, and_iff_right hq]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨q, hq, hl2.mpr h⟩, h⟩⟩

private def completeEdgeSetEquivSimpleGraph (n : ℕ) :
    Set (completeSerreGraph n).Edge ≃ SimpleGraph (Fin n) where
  toFun := restrictCompleteSimpleGraph n
  invFun G := {q | ∃ u v, G.Adj u v ∧ (completeSerreGraph n).toGraph.IsLink q u v}
  left_inv F := by
    ext q; simp only [Set.mem_ofPred_eq, restrictCompleteSimpleGraph]
    refine ⟨fun ⟨u, v, ⟨q', hq', hl'⟩, hl⟩ ↦ ?_, fun hq ↦ ?_⟩
    · have hl1 := ((completeSerreGraph n).toGraph_isLink q u v).mp hl
      have hl2 := ((completeSerreGraph n).toGraph_isLink q' u v).mp hl'
      exact (completeEdge_ends_injective n (hl1.trans hl2.symm)) ▸ hq'
    · obtain ⟨⟨⟨a, b⟩, hab⟩, rfl⟩ := (completeSerreGraph n).edge_surjective q
      exact ⟨a, b, ⟨_, hq, completeEdge_isLink n a b hab⟩, completeEdge_isLink n a b hab⟩
  right_inv G := by
    ext u v; simp only [restrictCompleteSimpleGraph, Set.mem_ofPred_eq]
    refine ⟨fun ⟨q, ⟨x, y, hxy, hl1⟩, hl2⟩ ↦ ?_, fun huv ↦
      ⟨(completeSerreGraph n).edge (⟨(u, v), huv.ne⟩ : (completeSerreGraph n).E),
        ⟨u, v, huv, completeEdge_isLink n u v huv.ne⟩, completeEdge_isLink n u v huv.ne⟩⟩
    have hs : s(x, y) = s(u, v) := (((completeSerreGraph n).toGraph_isLink ..).mp hl1).symm.trans
      (((completeSerreGraph n).toGraph_isLink ..).mp hl2)
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hxy, hxy.symm]

/-- `completeSerreGraph n` is connected whenever `1 ≤ n`. -/
theorem completeSerreGraph_connected (n : ℕ) (hn : 1 ≤ n) : (completeSerreGraph n).Connected := by
  rw [← SerreGraph.connected_toGraph_iff, Graph.connected_iff_forall_reachable]
  let v₀ : (completeSerreGraph n).V := (⟨0, by omega⟩ : Fin n)
  refine ⟨⟨v₀, by rw [SerreGraph.vertexSet_toGraph]; trivial⟩, fun x y _ _ ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; exact Graph.Reachable.refl (by rw [SerreGraph.vertexSet_toGraph]; trivial)
  · exact (completeEdge_isLink n x y hxy).reachable

/-- **Cayley's formula on `completeSerreGraph n`**: for `1 ≤ n`, the complete graph on `n`
vertices has `n ^ (n - 2)` spanning trees. -/
theorem spanningTreeCount_completeSerreGraph (n : ℕ) (hn : 1 ≤ n) :
    (completeSerreGraph n).toGraph.spanningTreeCount = n ^ (n - 2) := by
  have hneN : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hiff : ∀ F : Set (completeSerreGraph n).Edge,
      F ∈ (completeSerreGraph n).toGraph.spanningTreeSets ↔
        (completeEdgeSetEquivSimpleGraph n F).IsTree := fun F ↦ by
    rw [Graph.mem_spanningTreeSets_iff, Graph.isSpanningTree_def, Graph.isTree_def]
    simp only [SerreGraph.edgeSet_toGraph, Set.subset_univ, Graph.restrict_isSpanningSubgraph,
      true_and]
    let hiso := restrictCompleteIsoSimple n F
    rw [← hiso.connected_iff, ← hiso.isForest_iff, Graph.isForest_ofSimpleGraph_iff,
      Graph.connected_iff_toSimpleGraph_connected, SimpleGraph.isTree_iff]
    exact and_congr_left fun _ ↦
      (Graph.toSimpleGraphOfSimpleGraphIso (restrictCompleteSimpleGraph n F)).connected_iff
  let e : (completeSerreGraph n).toGraph.spanningTreeSets ≃
      {T : SimpleGraph (Fin n) // T.IsTree} :=
    { toFun := fun ⟨F, hF⟩ ↦ ⟨completeEdgeSetEquivSimpleGraph n F, (hiff F).mp hF⟩
      invFun := fun ⟨T, hT⟩ ↦ ⟨(completeEdgeSetEquivSimpleGraph n).symm T,
        (hiff _).mpr (by simpa using hT)⟩
      left_inv :=
        fun ⟨_, _⟩ ↦ Subtype.ext ((completeEdgeSetEquivSimpleGraph n).symm_apply_apply _)
      right_inv :=
        fun ⟨_, _⟩ ↦ Subtype.ext ((completeEdgeSetEquivSimpleGraph n).apply_symm_apply _) }
  rw [Graph.spanningTreeCount_def, ← Nat.card_coe_set_eq, Nat.card_congr e,
    SimpleGraph.natCard_isTree (Fin n), Nat.card_fin]

/-- **Proposition 7.9 (`arXiv:2508.15677`)**: for `n ≥ 2` and any two distinct ramified vertices
`v₁ ≠ v₂` of `K(n)`, the segmental 2-tree spanning forest count equals
`∑ i ∈ Finset.Icc 1 (n - 1), Nat.choose (n - 2) (i - 1) * i ^ (i - 2) * (n - i) ^ (n - i - 2)`. -/
theorem segmentalForestCount_completeSerreGraph (n : ℕ) (hn : 2 ≤ n)
    {v₁ v₂ : (completeSerreGraph n).V} (hne : v₁ ≠ v₂) :
    segmentalForestCount (completeSerreGraph n) {v₁, v₂} =
      ∑ i ∈ Finset.Icc 1 (n - 1),
        Nat.choose (n - 2) (i - 1) * i ^ (i - 2) * (n - i) ^ (n - i - 2) := by
  let v₁' : Fin n := v₁; let v₂' : Fin n := v₂; have hne' : v₁' ≠ v₂' := hne
  let IsSegSimple (G : SimpleGraph (Fin n)) : Prop :=
    G.IsAcyclic ∧ ¬ G.Reachable v₁' v₂' ∧ ∀ u, G.Reachable u v₁' ∨ G.Reachable u v₂'
  have hiff : ∀ F : Set (completeSerreGraph n).Edge,
      IsSegmentalForest (completeSerreGraph n) {v₁, v₂} F ↔
        IsSegSimple (completeEdgeSetEquivSimpleGraph n F) := fun F ↦ by
    rw [isSegmentalForest_pair_iff _ hne]
    let hiso := restrictCompleteIsoSimple n F
    have hreach : ∀ a b : Fin n, ((completeSerreGraph n).toGraph.restrict F).Reachable
        (a : (completeSerreGraph n).V) (b : (completeSerreGraph n).V) ↔
        (restrictCompleteSimpleGraph n F).Reachable a b := fun a b ↦
      (hiso.reachable_iff
        ⟨a, by rw [Graph.vertexSet_restrict, SerreGraph.vertexSet_toGraph]; trivial⟩
        ⟨b, by rw [Graph.vertexSet_restrict, SerreGraph.vertexSet_toGraph]; trivial⟩).symm.trans
        (SimpleGraph.reachable_ofSimpleGraph_iff (restrictCompleteSimpleGraph n F) a b)
    exact and_congr (hiso.isForest_iff.symm.trans Graph.isForest_ofSimpleGraph_iff)
      (and_congr (not_congr (hreach v₁' v₂'))
        (forall_congr' fun u ↦ or_congr (hreach u v₁') (hreach u v₂')))
  let e0 : segmentalForestSets (completeSerreGraph n) {v₁, v₂} ≃
      {G : SimpleGraph (Fin n) // IsSegSimple G} :=
    { toFun := fun ⟨F, hF⟩ ↦ ⟨completeEdgeSetEquivSimpleGraph n F,
        (hiff F).mp ((mem_segmentalForestSets_iff ..).mp hF)⟩
      invFun := fun ⟨G, hG⟩ ↦ ⟨(completeEdgeSetEquivSimpleGraph n).symm G,
        (mem_segmentalForestSets_iff ..).mpr ((hiff _).mpr (by simpa using hG))⟩
      left_inv :=
        fun ⟨_, _⟩ ↦ Subtype.ext ((completeEdgeSetEquivSimpleGraph n).symm_apply_apply _)
      right_inv :=
        fun ⟨_, _⟩ ↦ Subtype.ext ((completeEdgeSetEquivSimpleGraph n).apply_symm_apply _) }
  let Parts := {S : Finset (Fin n) // v₁' ∈ S ∧ v₂' ∉ S}
  let Fiber (S : Parts) :=
    {T : SimpleGraph {u : Fin n // u ∈ S.1} // T.IsTree} ×
    {T : SimpleGraph {u : Fin n // u ∉ S.1} // T.IsTree}
  let mkGraph (S : Parts) (p : Fiber S) : SimpleGraph (Fin n) :=
    { Adj := fun x y ↦
        (∃ (hx : x ∈ S.1) (hy : y ∈ S.1), p.1.1.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
        (∃ (hx : x ∉ S.1) (hy : y ∉ S.1), p.2.1.Adj ⟨x, hx⟩ ⟨y, hy⟩)
      symm := ⟨fun _ _ h ↦ h.imp (fun ⟨hx, hy, ha⟩ ↦ ⟨hy, hx, ha.symm⟩)
        (fun ⟨hx, hy, ha⟩ ↦ ⟨hy, hx, ha.symm⟩)⟩
      loopless := ⟨fun _ h ↦ h.elim (fun ⟨_, _, ha⟩ ↦ ha.ne rfl) (fun ⟨_, _, ha⟩ ↦ ha.ne rfl)⟩ }
  have hmk_reach : ∀ (S : Parts) (p : Fiber S) (x y : Fin n),
      (mkGraph S p).Reachable x y ↔ (x ∈ S.1 ↔ y ∈ S.1) := fun S p x y ↦ by
    refine ⟨fun ⟨w⟩ ↦ ?_, fun hxy ↦ ?_⟩
    · induction w with
      | nil => exact Iff.rfl
      | @cons a b c hab w ih =>
        exact (hab.elim (fun ⟨ha, hb, _⟩ ↦ iff_of_true ha hb)
          (fun ⟨ha, hb, _⟩ ↦ iff_of_false ha hb)).trans (ih ⟨w⟩)
    · by_cases hx : x ∈ S.1
      · obtain ⟨w⟩ := p.1.2.connected ⟨x, hx⟩ ⟨y, hxy.mp hx⟩
        exact ⟨w.map { toFun := Subtype.val, map_rel' := fun h ↦ Or.inl ⟨_, _, h⟩ }⟩
      · obtain ⟨w⟩ := p.2.2.connected ⟨x, hx⟩ ⟨y, mt hxy.mpr hx⟩
        exact ⟨w.map { toFun := Subtype.val, map_rel' := fun h ↦ Or.inr ⟨_, _, h⟩ }⟩
  have hmk_mem : ∀ (S : Parts) (p : Fiber S), IsSegSimple (mkGraph S p) := fun S p ↦ by
    refine ⟨fun u w hw ↦ ?_,
      fun hr ↦ S.2.2 ((hmk_reach S p v₁' v₂').mp hr |>.mp S.2.1), fun u ↦ ?_⟩
    · by_cases hu : u ∈ S.1
      · have hall : ∀ v ∈ w.support, v ∈ S.1 := fun v hv ↦
          (hmk_reach S p u v).mp (SimpleGraph.Walk.reachable_of_mem_support
            w.start_mem_support hv) |>.mp hu
        let f : (mkGraph S p).induce (S.1 : Set (Fin n)) →g p.1.1 :=
          { toFun := id, map_rel' := fun {a _} h ↦ h.elim (fun ⟨_, _, h'⟩ ↦ h')
              (fun ⟨ha, _, _⟩ ↦ (ha a.2).elim) }
        exact p.1.2.isAcyclic _ ((SimpleGraph.Walk.isCycle_map_iff_of_injective
          (f := f) Function.injective_id).mpr (SimpleGraph.Walk.IsCycle.of_map
            (f := (SimpleGraph.Embedding.induce _).toHom) (by rwa [SimpleGraph.Walk.map_induce])))
      · have hall : ∀ v ∈ w.support, v ∉ S.1 := fun v hv ↦
          mt ((hmk_reach S p u v).mp (SimpleGraph.Walk.reachable_of_mem_support
            w.start_mem_support hv)).mpr hu
        let f : (mkGraph S p).induce (S.1 : Set (Fin n))ᶜ →g p.2.1 :=
          { toFun := id, map_rel' := fun {a _} h ↦ h.elim
              (fun ⟨ha, _, _⟩ ↦ (a.2 ha).elim) (fun ⟨_, _, h'⟩ ↦ h') }
        exact p.2.2.isAcyclic _ ((SimpleGraph.Walk.isCycle_map_iff_of_injective
          (f := f) Function.injective_id).mpr (SimpleGraph.Walk.IsCycle.of_map
            (f := (SimpleGraph.Embedding.induce _).toHom) (by rwa [SimpleGraph.Walk.map_induce])))
    · by_cases hu : u ∈ S.1
      · exact Or.inl ((hmk_reach S p u v₁').mpr (iff_of_true hu S.2.1))
      · exact Or.inr ((hmk_reach S p u v₂').mpr (iff_of_false hu S.2.2))
  let ePart : (Σ S : Parts, Fiber S) ≃ {G : SimpleGraph (Fin n) // IsSegSimple G} := by
    classical
    exact
      { toFun := fun ⟨S, p⟩ ↦ ⟨mkGraph S p, hmk_mem S p⟩
        invFun := fun ⟨G, hG⟩ ↦
          let S : Parts := ⟨Finset.univ.filter fun u ↦ G.Reachable u v₁',
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩,
            fun h ↦ hG.2.1 (Finset.mem_filter.mp h).2.symm⟩
          have hconn1 : (G.induce (S.1 : Set (Fin n))).Connected :=
            { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
                obtain ⟨w⟩ := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
                exact ⟨w.induce _ fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (SimpleGraph.Walk.reachable_of_mem_support hz w.end_mem_support).trans
                    (Finset.mem_filter.mp hb).2⟩⟩
              nonempty := ⟨⟨v₁', S.2.1⟩⟩ }
          have hconn2 : (G.induce (S.1 : Set (Fin n))ᶜ).Connected :=
            { preconnected := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
                have har : G.Reachable a v₂' := (hG.2.2 a).resolve_left
                  fun h ↦ ha (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                have hbr : G.Reachable b v₂' := (hG.2.2 b).resolve_left
                  fun h ↦ hb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
                obtain ⟨w⟩ := har.trans hbr.symm
                exact ⟨w.induce _ fun z hz hm ↦ hG.2.1 ((Finset.mem_filter.mp hm).2.symm.trans
                  ((SimpleGraph.Walk.reachable_of_mem_support hz w.end_mem_support).trans hbr))⟩
              nonempty := ⟨⟨v₂', S.2.2⟩⟩ }
          ⟨S, ⟨⟨G.induce (S.1 : Set (Fin n)),
              (SimpleGraph.isTree_iff _).mpr ⟨hconn1, hG.1.induce _⟩⟩,
            ⟨G.induce (S.1 : Set (Fin n))ᶜ,
              (SimpleGraph.isTree_iff _).mpr ⟨hconn2, hG.1.induce _⟩⟩⟩⟩
        left_inv := fun ⟨⟨S, hSprop⟩, p⟩ ↦ by
          have hS : (Finset.univ.filter fun u ↦ (mkGraph ⟨S, hSprop⟩ p).Reachable u v₁') = S := by
            ext u; simp [hmk_reach ⟨S, hSprop⟩ p u v₁', hSprop.1]
          refine Sigma.ext (Subtype.ext hS) ?_
          rcases p with ⟨⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩⟩
          let Gmk := mkGraph ⟨S, hSprop⟩ ⟨⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩⟩
          have haux : ∀ (S' : Finset (Fin n)) (hS'p : v₁' ∈ S' ∧ v₂' ∉ S')
              (c1 : (Gmk.induce (S' : Set (Fin n))).IsTree)
              (c2 : (Gmk.induce (S' : Set (Fin n))ᶜ).IsTree), S' = S →
              HEq ((⟨Gmk.induce (S' : Set (Fin n)), c1⟩,
                ⟨Gmk.induce (S' : Set (Fin n))ᶜ, c2⟩) : Fiber ⟨S', hS'p⟩)
                ((⟨T₁, hT₁⟩, ⟨T₂, hT₂⟩) : Fiber ⟨S, hSprop⟩) := by
            rintro S' _ c1 c2 rfl
            refine heq_of_eq (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;>
              · ext ⟨a, ha⟩ ⟨b, hb⟩; simp [Gmk, mkGraph, ha, hb]
          exact haux _ _ _ _ hS
        right_inv := fun ⟨G, hG⟩ ↦ Subtype.ext <| by
          ext x y; simp only [mkGraph, SimpleGraph.induce_adj, Finset.mem_filter,
            Finset.mem_univ, true_and]
          refine ⟨fun h ↦ h.elim (fun ⟨_, _, ha⟩ ↦ ha) (fun ⟨_, _, ha⟩ ↦ ha), fun hxy ↦ ?_⟩
          by_cases hx : G.Reachable x v₁'
          · exact Or.inl ⟨hx, hxy.reachable.symm.trans hx, hxy⟩
          · exact Or.inr ⟨hx, fun hy ↦ hx (hxy.reachable.trans hy), hxy⟩ }
  rw [segmentalForestCount_def, ← Nat.card_coe_set_eq, Nat.card_congr e0, ← Nat.card_congr ePart,
    Nat.card_sigma]
  have hfiber : ∀ S : Parts,
      Nat.card (Fiber S) = S.1.card ^ (S.1.card - 2) * (n - S.1.card) ^ (n - S.1.card - 2) :=
    fun S ↦ by
      have hne1 : Nonempty {u : Fin n // u ∈ S.1} := ⟨⟨v₁', S.2.1⟩⟩
      have hne2 : Nonempty {u : Fin n // u ∉ S.1} := ⟨⟨v₂', S.2.2⟩⟩
      rw [Nat.card_prod, SimpleGraph.natCard_isTree, SimpleGraph.natCard_isTree,
        Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_eq_fintype_card,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  simp_rw [hfiber]
  let rest : Finset (Fin n) := (Finset.univ.erase v₁').erase v₂'
  have hrest_card : rest.card = n - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne'.symm, Finset.mem_univ v₂'⟩),
      Finset.card_erase_of_mem (Finset.mem_univ v₁'), Finset.card_fin]; omega
  let eSub : Parts ≃ rest.powerset :=
    { toFun := fun ⟨S, _, h2⟩ ↦ ⟨S.erase v₁', Finset.mem_powerset.mpr fun u hu ↦ by
        rw [Finset.mem_erase] at hu
        exact Finset.mem_erase.mpr ⟨fun h ↦ h2 (h ▸ hu.2),
          Finset.mem_erase.mpr ⟨hu.1, Finset.mem_univ u⟩⟩⟩
      invFun := fun ⟨T, hT⟩ ↦ ⟨insert v₁' T, Finset.mem_insert_self v₁' T, fun h ↦ by
        rcases Finset.mem_insert.mp h with rfl | hmem
        · exact hne' rfl
        · exact (Finset.mem_erase.mp (Finset.mem_powerset.mp hT hmem)).1 rfl⟩
      left_inv := fun ⟨S, h1, _⟩ ↦ Subtype.ext (Finset.insert_erase h1)
      right_inv := fun ⟨T, hT⟩ ↦ Subtype.ext (Finset.erase_insert fun h ↦
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).2).1 rfl) }
  let g : ℕ → ℕ := fun k ↦ (k + 1) ^ (k + 1 - 2) * (n - (k + 1)) ^ (n - (k + 1) - 2)
  rw [Fintype.sum_equiv eSub _ (fun T : rest.powerset ↦ g T.1.card) (fun ⟨S, h1, _⟩ ↦ by
      dsimp only [eSub, Equiv.coe_fn_mk, g]; rw [← Finset.card_erase_add_one h1]),
    Finset.sum_coe_sort rest.powerset (fun T ↦ g T.card),
    Finset.sum_powerset_apply_card g, hrest_card]
  refine Finset.sum_bij (fun k _ ↦ k + 1)
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hk; omega⟩)
    (fun _ _ _ _ h ↦ by omega)
    (fun i hi ↦ ⟨i - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hi; omega),
      by rw [Finset.mem_Icc] at hi; omega⟩)
    (fun k _ ↦ by simp [g, smul_eq_mul, mul_assoc])

end CompleteGraphs

end Papers.arxiv_2508_15677

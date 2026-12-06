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

public import Papers.arxiv_2506_21281.GridInstance
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Cyclic Hamiltonian Cycles, Cut Contraction, and Grid Geometry Utilities

This module provides shared cyclic-list Hamiltonian-cycle equivalences, cut-parity and
quotient-contraction lemmas, and polynomial-time binary integer grid utilities used across the
multi-stage NP-hardness reduction for `GridHamCycle`.

## Main definitions

* `Papers.arxiv_2506_21281.CyclicHamCycle`: cyclic duplicate-free vertex-list presentation of
  Hamiltonian cycles.
* `Papers.arxiv_2506_21281.cutCount`, `Papers.arxiv_2506_21281.exitCount`: cyclic cut and exit
  counts for Boolean vertex predicates.
* `Papers.arxiv_2506_21281.isUnitStep`, `Papers.arxiv_2506_21281.isEvenPt`,
  `Papers.arxiv_2506_21281.dirVec`, `Papers.arxiv_2506_21281.rot90`,
  `Papers.arxiv_2506_21281.ptAdd`, `Papers.arxiv_2506_21281.isUnitChain`: grid primitives.

## Main results

* `Papers.arxiv_2506_21281.mem_GridHamCycle_iff_cyclic` and
  `Papers.arxiv_2506_21281.mem_UnitGridHamCycle_iff_cyclic`.
* `Papers.arxiv_2506_21281.cutCount_eq_two_mul_exitCount` and
  `Papers.arxiv_2506_21281.cyclic_quotient_of_cutCount_two`.
-/

public section

namespace Papers.arxiv_2506_21281

open SimpleGraph Cslib.Complexity Cslib.Orthogonal Turing.MultiTapeTM

/-! ### Cyclic Hamiltonian cycles -/

/-- A cyclic duplicate-free vertex list witnessing a Hamiltonian cycle on a finite vertex list `V`
with adjacency relation `Adj`. -/
@[expose] def CyclicHamCycle {α : Type*} (V : List α) (Adj : α → α → Prop) : Prop :=
  ∃ L : List α,
    L.Nodup ∧ 3 ≤ L.length ∧ (∀ v, v ∈ L ↔ v ∈ V) ∧
    ∀ (i : ℕ) (hi : i < L.length),
      Adj L[i] (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)))

/-- Convert a `SimpleGraph.Walk.IsHamiltonianCycle` on `Fin V.length` to a `CyclicHamCycle`. -/
theorem cyclicHamCycle_of_walk {α : Type*} {V : List α} (hnd : V.Nodup)
    {G : SimpleGraph (Fin V.length)} {Adj : α → α → Prop}
    (hadj : ∀ i j : Fin V.length, G.Adj i j → Adj V[i] V[j])
    {v₀ : Fin V.length} {c : G.Walk v₀ v₀} (hc : c.IsHamiltonianCycle) :
    CyclicHamCycle V Adj := by
  let L : List α := c.support.tail.map fun i => V[i]
  have htail_nd : c.support.tail.Nodup := hc.toIsCycle.support_nodup
  have htail_mem : ∀ i : Fin V.length, i ∈ c.support.tail := fun i => by
    have h1 := hc.2 i
    have hsup : c.tail.support = c.support.tail := by
      cases c with
      | nil => exact absurd rfl hc.toIsCycle.ne_nil
      | cons _ w => simp
    rw [hsup] at h1
    exact List.count_pos_iff.mp (by omega)
  have hL_nd : L.Nodup := by
    rw [List.nodup_map_iff_inj_on htail_nd]
    intro a _ b _ hab
    exact List.nodup_iff_injective_getElem.mp hnd hab
  have hL_len : L.length = c.length := by
    simp only [L, List.length_map, List.length_tail, Walk.length_support]; omega
  have h3 : 3 ≤ L.length := by
    rw [hL_len]; exact hc.toIsCycle.three_le_length
  have hmem : ∀ v, v ∈ L ↔ v ∈ V := by
    intro v
    simp only [L, List.mem_map]
    constructor
    · rintro ⟨i, _, rfl⟩; exact List.getElem_mem _
    · intro hv
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      exact ⟨⟨k, hk⟩, htail_mem ⟨k, hk⟩, rfl⟩
  refine ⟨L, hL_nd, h3, hmem, fun i hi => ?_⟩
  have hsup_len : c.support.length = c.length + 1 := Walk.length_support c
  have htail_len : c.support.tail.length = c.length := by simp [hsup_len]
  have hsup_getVert : ∀ {u v : Fin V.length} (w : G.Walk u v) (k : ℕ) (hk : k < w.support.length),
      w.support[k]'hk = w.getVert k := by
    intro u v w
    induction w with
    | nil =>
      intro k hk
      simp only [Walk.support_nil, List.length_singleton] at hk
      have : k = 0 := by omega
      subst this; rfl
    | @cons a b d hab w' ih =>
      intro k hk
      cases k with
      | zero => rfl
      | succ k =>
        simp only [Walk.support_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
        exact ih k (by simpa using hk)
  have hgetL : ∀ (j : ℕ) (hj : j < L.length),
      L[j] = V[c.support[j + 1]'(by omega)] := fun j hj => by
    simp only [L, List.getElem_map, List.getElem_tail]
  rw [hgetL i hi, hgetL ((i + 1) % L.length) (Nat.mod_lt _ (by omega))]
  by_cases hlast : i + 1 < L.length
  · have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt hlast
    simp only [hmod]
    have hAdjG : G.Adj (c.support[i + 1]'(by omega)) (c.support[i + 2]'(by omega)) := by
      rw [hsup_getVert c (i + 1) (by omega), hsup_getVert c (i + 2) (by omega)]
      exact c.adj_getVert_succ (by omega)
    exact hadj _ _ hAdjG
  · have hi_eq : i + 1 = L.length := by omega
    have hmod : (i + 1) % L.length = 0 := by rw [hi_eq, Nat.mod_self]
    simp only [hmod]
    have hAdjG : G.Adj (c.support[i + 1]'(by omega)) (c.support[0 + 1]'(by omega)) := by
      rw [hsup_getVert c (i + 1) (by omega), hsup_getVert c (0 + 1) (by omega)]
      have hlen_eq : i + 1 = c.length := by omega
      rw [hlen_eq, Walk.getVert_length]
      have hstep0 : G.Adj (c.getVert 0) (c.getVert (0 + 1)) := c.adj_getVert_succ (by omega)
      simpa using hstep0
    exact hadj _ _ hAdjG

private def walkOfChain {V : Type*} {G : SimpleGraph V} :
    (l : List V) → (hne : l ≠ []) →
    (∀ (i : ℕ) (hi : i + 1 < l.length), G.Adj l[i] l[i + 1]) →
    G.Walk (l.head hne) (l.getLast hne)
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => Walk.nil
  | a :: b :: t, _, hadj =>
    Walk.cons (hadj 0 (by simp))
      (walkOfChain (b :: t) (List.cons_ne_nil _ _) fun i hi =>
        hadj (i + 1) (by simpa using Nat.succ_lt_succ hi))

private theorem support_walkOfChain {V : Type*} {G : SimpleGraph V}
    (l : List V) (hne : l ≠ [])
    (hadj : ∀ (i : ℕ) (hi : i + 1 < l.length), G.Adj l[i] l[i + 1]) :
    (walkOfChain l hne hadj).support = l := by
  match l with
  | [] => exact absurd rfl hne
  | [a] => rfl
  | a :: b :: t =>
    simp only [walkOfChain]
    exact congrArg (a :: ·) (support_walkOfChain (b :: t) (List.cons_ne_nil _ _) _)

/-- Convert a `CyclicHamCycle` on `V` back to a `SimpleGraph.Walk.IsHamiltonianCycle`. -/
theorem walk_of_cyclicHamCycle {α : Type*} {V : List α} (hnd : V.Nodup)
    {G : SimpleGraph (Fin V.length)} {Adj : α → α → Prop}
    (hadj : ∀ i j : Fin V.length, Adj V[i] V[j] → G.Adj i j)
    (hcyc : CyclicHamCycle V Adj) :
    ∃ (v₀ : Fin V.length) (c : G.Walk v₀ v₀), c.IsHamiltonianCycle := by
  classical
  rcases hcyc with ⟨L, hL_nd, h3, hmem, hstep⟩
  let toFin : (x : α) → x ∈ L → Fin V.length :=
    fun x hx => ⟨V.idxOf x, List.idxOf_lt_length_iff.mpr ((hmem x).mp hx)⟩
  have hval : ∀ (x : α) (hx : x ∈ L), V[toFin x hx] = x := fun x hx =>
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ((hmem x).mp hx))
  let idxL : List (Fin V.length) :=
    (List.finRange L.length).map fun k => toFin L[k.1] (List.getElem_mem _)
  have hidx_len : idxL.length = L.length := by simp [idxL]
  have hidx_ne : idxL ≠ [] := by
    intro h; have hlen : idxL.length = 0 := congrArg List.length h; omega
  have hidx_get : ∀ (i : ℕ) (hi : i < idxL.length),
      V[idxL[i]'hi] = L[i]'(by omega) := fun i hi => by
    simp only [idxL, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    exact hval (L[i]'(by omega)) (List.getElem_mem (by omega))
  have hidx_nd : idxL.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    dsimp only at hij
    have hVeq : V[idxL[i.1]'i.2] = V[idxL[j.1]'j.2] := congrArg (fun x : Fin V.length => V[x]) hij
    rw [hidx_get i.1 i.2, hidx_get j.1 j.2] at hVeq
    have hLij := List.nodup_iff_injective_getElem.mp hL_nd
      (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hVeq
    exact Fin.ext (by simpa using congrArg Fin.val hLij)
  have hchain_adj : ∀ (i : ℕ) (hi : i + 1 < idxL.length), G.Adj idxL[i] idxL[i + 1] := by
    intro i hi
    apply hadj
    rw [hidx_get i (by omega), hidx_get (i + 1) hi]
    have hmod : (i + 1) % L.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    simpa [hmod] using hstep i (by omega)
  let p := walkOfChain idxL hidx_ne hchain_adj
  have hp_sup : p.support = idxL := support_walkOfChain idxL hidx_ne hchain_adj
  have hp_path : p.IsPath := Walk.IsPath.mk' (by rwa [hp_sup])
  have hclose : G.Adj (idxL.getLast hidx_ne) (idxL.head hidx_ne) := by
    apply hadj
    have hlast_eq : idxL.getLast hidx_ne = idxL[idxL.length - 1]'(by omega) :=
      List.getLast_eq_getElem hidx_ne
    have hhead_eq : idxL.head hidx_ne = idxL[0]'(by omega) :=
      List.head_eq_getElem hidx_ne
    rw [hlast_eq, hhead_eq, hidx_get (idxL.length - 1) (by omega), hidx_get 0 (by omega)]
    have hmod : (L.length - 1 + 1) % L.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have hst := hstep (L.length - 1) (by omega)
    simp only [hmod] at hst
    simpa [hidx_len] using hst
  let c : G.Walk (idxL.getLast hidx_ne) (idxL.getLast hidx_ne) := Walk.cons hclose p
  have hp_len : 2 ≤ p.length := by
    have := p.length_support; rw [hp_sup, hidx_len] at this; omega
  have hnot_edge : ∀ {x y : Fin V.length} (w : G.Walk x y),
      w.IsPath → 2 ≤ w.length → s(y, x) ∉ w.edges := by
    intro x y w hw hlen hme
    cases w with
    | nil => simp at hlen
    | @cons _ z _ hxz w' =>
      rw [Walk.edges_cons, List.mem_cons] at hme
      rcases hme with hEq | hme'
      · rw [Sym2.eq_iff] at hEq
        rcases hEq with ⟨_, hxz'⟩ | ⟨hyz, _⟩
        · exact G.loopless.irrefl _ (hxz' ▸ hxz)
        · subst hyz
          cases w' with
          | nil => simp at hlen
          | cons _ w'' =>
            have hndw := hw.support_nodup
            simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hndw
            exact hndw.2.1 w''.end_mem_support
      · have hndw := hw.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hndw
        exact hndw.1 (Walk.snd_mem_support_of_mem_edges w' hme')
  have hcov : ∀ u : Fin V.length, u ∈ idxL := by
    intro u
    have huL : V[u.1] ∈ L := (hmem V[u.1]).mpr (List.getElem_mem _)
    obtain ⟨k, hk, hLk⟩ := List.getElem_of_mem huL
    have hidxk : idxL[k]'(by omega) = u := by
      have hVeq : V[idxL[k]'(by omega)] = V[u] := by
        rw [hidx_get k (by omega), hLk]; rfl
      exact List.nodup_iff_injective_getElem.mp hnd hVeq
    rw [← hidxk]
    exact List.getElem_mem _
  refine ⟨idxL.getLast hidx_ne, c, ?_⟩
  refine ⟨⟨⟨⟨?_⟩, by simp [c]⟩, by simpa [c, hp_sup] using hidx_nd⟩, fun u => ?_⟩
  · simp only [c, Walk.edges_cons, List.nodup_cons]
    exact ⟨hnot_edge p hp_path hp_len, hp_path.edges_nodup⟩
  · have hsup_tail : c.tail.support = idxL := by simp [c, hp_sup]
    rw [hsup_tail]
    exact List.count_eq_one_of_mem hidx_nd (hcov u)

/-- `GridHamCycle` is equivalent to `CyclicHamCycle` on `L.verts` with `intGridGraph.Adj`. -/
theorem mem_GridHamCycle_iff_cyclic (G : GridGraphInstance) :
    G ∈ GridHamCycle ↔ CyclicHamCycle G.verts intGridGraph.Adj := by
  constructor
  · rintro ⟨v₀, c, hc⟩
    exact cyclicHamCycle_of_walk (nodup_dedupFirst G) (fun _ _ h => h) hc
  · exact walk_of_cyclicHamCycle (nodup_dedupFirst G) (fun _ _ h => h)

/-- `UnitGridHamCycle` is equivalent to well-formedness plus `CyclicHamCycle` on `H.verts`. -/
theorem mem_UnitGridHamCycle_iff_cyclic (H : UnitGridGraph) :
    H ∈ UnitGridHamCycle ↔
      H.WellFormed ∧ 3 ≤ H.verts.length ∧
        CyclicHamCycle H.verts fun u v =>
          intGridGraph.Adj u v ∧ ((u, v) ∈ H.edges ∨ (v, u) ∈ H.edges) := by
  constructor
  · rintro ⟨hwf, h3, v₀, c, hc⟩
    exact ⟨hwf, h3, cyclicHamCycle_of_walk hwf.1 (fun _ _ h => h) hc⟩
  · rintro ⟨hwf, h3, hcyc⟩
    exact ⟨hwf, h3, walk_of_cyclicHamCycle hwf.1 (fun _ _ h => h) hcyc⟩

/-! ### Cut-parity and quotient contraction -/

/-- Number of cyclic transitions across a Boolean predicate `P` along a list `L`. -/
@[expose] def cutCount {α : Type*} (L : List α) (P : α → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin L.length =>
    P L[i.1] ≠ P (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)))).card

/-- Cardinality characterization of `cutCount`. -/
theorem cutCount_eq_card_filter {α : Type*} (L : List α) (P : α → Bool) :
    cutCount L P =
      (Finset.univ.filter fun i : Fin L.length =>
        P L[i.1] ≠ P (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)))).card :=
  rfl

/-- Number of cyclic exits (`P = true → P = false`) along a list `L`. -/
@[expose] def exitCount {α : Type*} (L : List α) (P : α → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin L.length =>
    P L[i.1] = true ∧
      P (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.2))) = false).card

/-- Every nonempty proper cut of a cyclic list satisfies `cutCount = 2 * exitCount` and
`1 ≤ exitCount`. -/
theorem cutCount_eq_two_mul_exitCount {α : Type*} {L : List α} {P : α → Bool}
    (ha : ∃ a ∈ L, P a = true) (hb : ∃ b ∈ L, P b = false) :
    cutCount L P = 2 * exitCount L P ∧ 1 ≤ exitCount L P := by
  rcases ha with ⟨a, haL, hPa⟩
  rcases hb with ⟨b, hbL, hPb⟩
  have hn : 0 < L.length := List.length_pos_iff_ne_nil.mpr (List.ne_nil_of_mem haL)
  let next : Fin L.length ≃ Fin L.length :=
    { toFun := fun i => ⟨(i.1 + 1) % L.length, Nat.mod_lt _ hn⟩
      invFun := fun i => ⟨(i.1 + L.length - 1) % L.length, Nat.mod_lt _ hn⟩
      left_inv := fun ⟨i, hi⟩ => by
        apply Fin.ext; dsimp only
        by_cases h : i + 1 < L.length
        · rw [Nat.mod_eq_of_lt h]
          have : i + 1 + L.length - 1 = i + L.length := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
        · have hi1 : i + 1 = L.length := by omega
          rw [hi1, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
          omega
      right_inv := fun ⟨i, hi⟩ => by
        apply Fin.ext; dsimp only
        have h1 : ((i + L.length - 1) % L.length + 1) % L.length =
            (i + L.length) % L.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (by omega)]
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi] }
  let enterS := Finset.univ.filter fun i : Fin L.length =>
    P L[i.1] = false ∧ P L[(next i).1] = true
  let exitS := Finset.univ.filter fun i : Fin L.length =>
    P L[i.1] = true ∧ P L[(next i).1] = false
  let cutS := Finset.univ.filter fun i : Fin L.length => P L[i.1] ≠ P L[(next i).1]
  have hcut_eq : cutS = enterS ∪ exitS := by
    ext i
    simp only [cutS, enterS, exitS, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases P L[i.1] <;> cases P L[(next i).1] <;> simp
  have hdisj : Disjoint enterS exitS := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [enterS, exitS, Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    rw [hi1.1] at hi2; exact Bool.false_ne_true hi2.1
  have hsum_eq : (∑ i : Fin L.length, (P L[i.1]).toNat) =
      ∑ i : Fin L.length, (P L[(next i).1]).toNat :=
    (Equiv.sum_comp next fun i : Fin L.length => (P L[i.1]).toNat).symm
  have hpoint : ∀ i : Fin L.length,
      (P L[i.1]).toNat + (if i ∈ enterS then 1 else 0) =
      (P L[(next i).1]).toNat + (if i ∈ exitS then 1 else 0) := by
    intro i
    simp only [enterS, exitS, Finset.mem_filter, Finset.mem_univ, true_and]
    cases h1 : P L[i.1] <;> cases h2 : P L[(next i).1] <;> simp
  have htot := Finset.sum_congr (s₁ := Finset.univ) rfl fun i _ => hpoint i
  simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id] at htot
  have hcard_enter : enterS.card = exitS.card := by
    have he1 : (Finset.univ.filter fun i : Fin L.length => i ∈ enterS).card = enterS.card := by
      congr 1; ext i; simp
    have he2 : (Finset.univ.filter fun i : Fin L.length => i ∈ exitS).card = exitS.card := by
      congr 1; ext i; simp
    rw [he1, he2, hsum_eq] at htot
    omega
  have hcut_card : cutCount L P = 2 * exitCount L P := by
    change cutS.card = 2 * exitS.card
    rw [hcut_eq, Finset.card_union_of_disjoint hdisj, hcard_enter]
    omega
  have hexit_pos : 1 ≤ exitCount L P := by
    by_contra h0
    change ¬ 1 ≤ exitS.card at h0
    have hemp : exitS = ∅ := Finset.card_eq_zero.mp (by omega)
    have hstep : ∀ i : Fin L.length, P L[i.1] = true → P L[(next i).1] = true := by
      intro i hi
      by_contra hfalse
      have hfb : P L[(next i).1] = false := Bool.eq_false_iff.mpr hfalse
      have hmem : i ∈ exitS := by simp [exitS, hi, hfb]
      rw [hemp] at hmem; simp at hmem
    obtain ⟨ia, hia, rfl⟩ := List.getElem_of_mem haL
    obtain ⟨ib, hib, rfl⟩ := List.getElem_of_mem hbL
    have hall : ∀ k : ℕ, P (L[(ia + k) % L.length]'(Nat.mod_lt _ hn)) = true := by
      intro k
      induction k with
      | zero => simpa [Nat.mod_eq_of_lt hia] using hPa
      | succ k ih =>
        have hs := hstep ⟨(ia + k) % L.length, Nat.mod_lt _ hn⟩ ih
        have hmod : ((ia + k) % L.length + 1) % L.length = (ia + (k + 1)) % L.length := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
        simpa [next, hmod] using hs
    have hmodb : (ia + (L.length - ia + ib)) % L.length = ib := by
      have : ia + (L.length - ia + ib) = ib + L.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hib]
    have htb := hall (L.length - ia + ib)
    simp only [hmodb] at htb
    rw [htb] at hPb
    exact Bool.noConfusion hPb
  exact ⟨hcut_card, hexit_pos⟩

/-- Quotient contraction of a cyclic list: if every fiber `owner⁻¹(u)` (`u ∈ V`) is nonempty and
crossed exactly twice (`cutCount = 2`), then the cyclic sequence of exit owners forms a
`CyclicHamCycle` on `V`. -/
theorem cyclic_quotient_of_cutCount_two {α β : Type*} [DecidableEq β]
    {L : List α} {V : List β} {owner : α → β} {Adj : β → β → Prop}
    (hV_nd : V.Nodup) (hV3 : 3 ≤ V.length)
    (hown_mem : ∀ x ∈ L, owner x ∈ V)
    (hsurj : ∀ u ∈ V, ∃ x ∈ L, owner x = u)
    (hcut2 : ∀ u ∈ V, cutCount L (fun x => decide (owner x = u)) = 2)
    (hadj : ∀ (i : ℕ) (hi : i < L.length),
      owner L[i] ≠ owner (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))) →
      Adj (owner L[i]) (owner (L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega))))) :
    CyclicHamCycle V Adj := by
  have hL_pos : 0 < L.length := by
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil V (by intro h; simp [h] at hV3)
    obtain ⟨x, hx, _⟩ := hsurj u hu
    exact List.length_pos_iff_ne_nil.mpr (List.ne_nil_of_mem hx)
  let nextIdx (i : ℕ) : ℕ := (i + 1) % L.length
  let isExit (i : Fin L.length) : Bool :=
    decide (owner L[i.1] ≠ owner (L[nextIdx i.1]'(Nat.mod_lt _ hL_pos)))
  let exits : List (Fin L.length) := (List.finRange L.length).filter isExit
  let Q : List β := exits.map fun i => owner L[i.1]
  have hexit_u_one : ∀ u ∈ V, exitCount L (fun x => decide (owner x = u)) = 1 := by
    intro u hu
    obtain ⟨x, hx, hxu⟩ := hsurj u hu
    have hother : ∃ v ∈ V, v ≠ u := by
      by_contra hall
      push Not at hall
      have hsub : V.toFinset ⊆ ({u} : Finset β) := fun v hv =>
        Finset.mem_singleton.mpr (hall v (List.mem_toFinset.mp hv))
      have hle := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hV_nd, Finset.card_singleton] at hle
      omega
    obtain ⟨v, hv, hvu⟩ := hother
    obtain ⟨y, hy, hyv⟩ := hsurj v hv
    have hc := cutCount_eq_two_mul_exitCount (L := L)
      (P := fun z => decide (owner z = u)) ⟨x, hx, by simp [hxu]⟩ ⟨y, hy, by simp [hyv, hvu]⟩
    have h2 := hcut2 u hu
    omega
  have hQ_count : ∀ u ∈ V, Q.count u = 1 := by
    intro u hu
    have hcnt_eq : Q.count u =
        ((List.finRange L.length).filter fun i : Fin L.length =>
          decide (owner L[i.1] = u ∧
            owner (L[nextIdx i.1]'(Nat.mod_lt _ hL_pos)) ≠ u)).length := by
      simp only [Q, exits, List.count_eq_length_filter, List.filter_map, List.length_map,
        List.filter_filter]
      congr 1
      apply List.filter_congr
      intro i _
      simp only [isExit]
      by_cases h1 : owner L[i.1] = u
      · simp [h1, eq_comm]
      · simp [h1]
    rw [hcnt_eq]
    have hfin : ((List.finRange L.length).filter fun i : Fin L.length =>
        decide (owner L[i.1] = u ∧ owner (L[nextIdx i.1]'(Nat.mod_lt _ hL_pos)) ≠ u)).length =
        exitCount L (fun x => decide (owner x = u)) := by
      have hndf : ((List.finRange L.length).filter fun i : Fin L.length =>
          decide (owner L[i.1] = u ∧
            owner (L[nextIdx i.1]'(Nat.mod_lt _ hL_pos)) ≠ u)).Nodup :=
        (List.nodup_finRange L.length).filter _
      rw [← List.toFinset_card_of_nodup hndf]
      congr 1
      ext i
      simp [nextIdx]
    rw [hfin, hexit_u_one u hu]
  have hQ_mem : ∀ u, u ∈ Q ↔ u ∈ V := by
    intro u
    constructor
    · intro huQ
      rcases List.mem_map.mp huQ with ⟨i, _, rfl⟩
      exact hown_mem L[i.1] (List.getElem_mem _)
    · intro huV
      exact List.count_pos_iff.mp (by rw [hQ_count u huV]; omega)
  have hQ_nd : Q.Nodup := by
    rw [List.nodup_iff_count_le_one]
    intro u
    by_cases hu : u ∈ V
    · rw [hQ_count u hu]
    · have : u ∉ Q := fun h => hu ((hQ_mem u).mp h)
      rw [List.count_eq_zero_of_not_mem this]; omega
  have hQ_len : Q.length = V.length := by
    have hset : Q.toFinset = V.toFinset := by ext u; simp [hQ_mem]
    have := congrArg Finset.card hset
    rwa [List.toFinset_card_of_nodup hQ_nd, List.toFinset_card_of_nodup hV_nd] at this
  have hexits_len : exits.length = Q.length := by simp [Q]
  have hexits_sorted : ∀ {a b : ℕ} (ha : a < exits.length) (hb : b < exits.length),
      a < b → (exits[a]'ha).1 < (exits[b]'hb).1 := by
    have hpw : exits.Pairwise fun i j : Fin L.length => i.1 < j.1 := by
      apply List.Pairwise.filter
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab
      simpa using hab
    rw [List.pairwise_iff_getElem] at hpw
    intro a b ha hb hab
    exact hpw a b ha hb hab
  have hnot_exit_eq : ∀ (j : ℕ) (hj : j < L.length), ⟨j, hj⟩ ∉ exits →
      owner L[j] = owner (L[nextIdx j]'(Nat.mod_lt _ hL_pos)) := by
    intro j hj hnot
    by_contra hne
    apply hnot
    simp only [exits, List.mem_filter, List.mem_finRange, true_and, isExit, decide_eq_true_eq]
    exact hne
  have hrun : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
      a ≤ b → (∀ j, a ≤ j → j < b → ∀ (hj : j < L.length), ⟨j, hj⟩ ∉ exits) →
      owner L[a] = owner L[b] := by
    intro a b ha hb hab hno
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 : a + d < L.length := by omega
      have hprev := ih h1 (by omega) fun j hj1 hj2 hj => hno j hj1 (by omega) hj
      have hstep := hnot_exit_eq (a + d) h1 (hno (a + d) (by omega) (by omega) h1)
      have hmod : nextIdx (a + d) = a + d + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod] at hstep
      exact hprev.trans hstep
  refine ⟨Q, hQ_nd, by omega, hQ_mem, fun k hk => ?_⟩
  have hk_ex : k < exits.length := by omega
  have hkn_ex : (k + 1) % exits.length < exits.length := Nat.mod_lt _ (by omega)
  have hQget : ∀ (m : ℕ) (hm : m < Q.length), Q[m] = owner L[(exits[m]'(by omega)).1] :=
    fun m hm => by simp [Q]
  rw [hQget k hk, hQget ((k + 1) % Q.length) (Nat.mod_lt _ (by omega))]
  have hmod_eq : (k + 1) % Q.length = (k + 1) % exits.length := by rw [hexits_len]
  simp only [hmod_eq]
  set ik : Fin L.length := exits[k]'hk_ex
  set inext : Fin L.length := exits[(k + 1) % exits.length]'hkn_ex
  have hik_exit : owner L[ik.1] ≠ owner (L[nextIdx ik.1]'(Nat.mod_lt _ hL_pos)) := by
    have hmem_ex : ik ∈ exits := List.getElem_mem hk_ex
    simp only [exits, List.mem_filter, List.mem_finRange, true_and, isExit,
      decide_eq_true_eq] at hmem_ex
    exact hmem_ex
  have howner_eq : owner (L[nextIdx ik.1]'(Nat.mod_lt _ hL_pos)) = owner L[inext.1] := by
    by_cases hlast : k + 1 < exits.length
    · have hmod' : (k + 1) % exits.length = k + 1 := Nat.mod_eq_of_lt hlast
      have hlt : ik.1 < inext.1 := by
        simpa [inext, hmod'] using hexits_sorted hk_ex hlast (Nat.lt_succ_self k)
      have hnxt : nextIdx ik.1 = ik.1 + 1 := Nat.mod_eq_of_lt (by omega)
      simp only [hnxt]
      apply hrun (ik.1 + 1) inext.1 (by omega) inext.2 (by omega)
      intro j hj1 hj2 hj hmemj
      obtain ⟨m, hm, hEqm⟩ := List.getElem_of_mem hmemj
      have hmk : k < m := by
        by_contra hle; push Not at hle
        rcases eq_or_lt_of_le hle with rfl | hlt'
        · have : j = ik.1 := congrArg Fin.val hEqm.symm; omega
        · have := hexits_sorted hm hk_ex hlt'
          have : j = (exits[m]'hm).1 := congrArg Fin.val hEqm.symm; omega
      have hlt_next : m < k + 1 := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hlt'
        · have : j = inext.1 := by
            simpa [inext, hmod'] using congrArg Fin.val hEqm.symm
          omega
        · have := hexits_sorted hlast hm hlt'
          have : j = (exits[m]'hm).1 := congrArg Fin.val hEqm.symm
          have hin : inext = exits[k + 1]'hlast := by simp [inext, hmod']
          rw [hin] at hj2; omega
      omega
    · have hmod' : (k + 1) % exits.length = 0 := by
        have : k + 1 = exits.length := by omega
        rw [this, Nat.mod_self]
      have hin0 : inext = exits[0]'(by omega) := by simp [inext, hmod']
      have hno_above : ∀ j, ik.1 < j → ∀ (hj : j < L.length), ⟨j, hj⟩ ∉ exits := by
        intro j hgt hj hmemj
        obtain ⟨m, hm, hEqm⟩ := List.getElem_of_mem hmemj
        have hkm : m ≤ k := by omega
        rcases eq_or_lt_of_le hkm with rfl | hlt'
        · have : j = ik.1 := congrArg Fin.val hEqm.symm; omega
        · have := hexits_sorted hm hk_ex hlt'
          have : j = (exits[m]'hm).1 := congrArg Fin.val hEqm.symm; omega
      have hno_below : ∀ j, j < inext.1 → ∀ (hj : j < L.length), ⟨j, hj⟩ ∉ exits := by
        intro j hlt hj hmemj
        obtain ⟨m, hm, hEqm⟩ := List.getElem_of_mem hmemj
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · have : j = inext.1 := by rw [hin0]; exact congrArg Fin.val hEqm.symm
          omega
        · have := hexits_sorted (by omega) hm hmpos
          have : j = (exits[m]'hm).1 := congrArg Fin.val hEqm.symm
          rw [hin0] at hlt; omega
      have h0_to_inext : owner L[0] = owner L[inext.1] :=
        hrun 0 inext.1 hL_pos inext.2 (Nat.zero_le _) fun j _ hj2 hj => hno_below j hj2 hj
      by_cases hik_last : ik.1 + 1 = L.length
      · have hnxt : nextIdx ik.1 = 0 := by simp [nextIdx, hik_last]
        simp only [hnxt]
        exact h0_to_inext
      · have hnxt : nextIdx ik.1 = ik.1 + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hnxt]
        have h1 : owner (L[ik.1 + 1]'(by omega)) = owner (L[L.length - 1]'(by omega)) :=
          hrun (ik.1 + 1) (L.length - 1) (by omega) (by omega) (by omega)
            fun j hj1 _ hj => hno_above j (by omega) hj
        have h2 : owner (L[L.length - 1]'(by omega)) = owner L[0] := by
          have hs := hnot_exit_eq (L.length - 1) (by omega) (hno_above (L.length - 1) (by omega) _)
          have hm : nextIdx (L.length - 1) = 0 := by
            simp [nextIdx, Nat.sub_add_cancel hL_pos]
          simpa [hm] using hs
        exact h1.trans (h2.trans h0_to_inext)
  change Adj (owner L[ik.1]) (owner L[inext.1])
  rw [← howner_eq]
  exact hadj ik.1 ik.2 hik_exit

/-- No undirected edge `{L[i], L[i+1]}` is traversed twice in a duplicate-free cyclic list of
length at least `3`. -/
theorem cyclic_no_dup_undir_edge {α : Type*} {L : List α} (hnd : L.Nodup) (h3 : 3 ≤ L.length)
    (i j : Fin L.length)
    (hEq : s(L[i.1], L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by omega))) =
      s(L[j.1], L[(j.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)))) : i = j := by
  rw [Sym2.eq_iff] at hEq
  rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact List.nodup_iff_injective_getElem.mp hnd h1
  · have hi_eq : i.1 = (j.1 + 1) % L.length :=
      congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
        (a₁ := i) (a₂ := ⟨(j.1 + 1) % L.length, Nat.mod_lt _ (by omega)⟩) h1)
    have hj_eq : (i.1 + 1) % L.length = j.1 :=
      congrArg Fin.val (List.nodup_iff_injective_getElem.mp hnd
        (a₁ := ⟨(i.1 + 1) % L.length, Nat.mod_lt _ (by omega)⟩) (a₂ := j) h2)
    have h2mod : (j.1 + 2) % L.length = j.1 := by
      have htmp : ((j.1 + 1) % L.length + 1) % L.length = (j.1 + 2) % L.length := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rw [← htmp, ← hi_eq, hj_eq]
    by_cases hj2 : j.1 + 2 < L.length
    · rw [Nat.mod_eq_of_lt hj2] at h2mod; omega
    · have hsub : j.1 + 2 = (j.1 + 2 - L.length) + L.length := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2mod
      omega

/-! ### Grid primitives and polynomial-time helpers -/

/-- Boolean test for Manhattan adjacency on `ℤ × ℤ`. -/
@[expose] def isUnitStep (p q : ℤ × ℤ) : Bool :=
  (q.1 == p.1 + 1 && q.2 == p.2) ||
  (q.1 == p.1 - 1 && q.2 == p.2) ||
  (q.1 == p.1 && q.2 == p.2 + 1) ||
  (q.1 == p.1 && q.2 == p.2 - 1)

/-- `isUnitStep p q = true` iff `intGridGraph.Adj p q`. -/
theorem isUnitStep_eq_true_iff (p q : ℤ × ℤ) :
    isUnitStep p q = true ↔ intGridGraph.Adj p q := by
  simp only [isUnitStep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, intGridGraph_adj_iff]
  constructor
  · rintro (((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> omega
  · intro h; omega

/-- Polynomial-time parity test `(p.1 + p.2) % 2 = 0` on binary integer coordinates. -/
@[expose] def isEvenPt (p : ℤ × ℤ) : Bool :=
  !((p.1 + p.2).natAbs.bits.headD false)

private theorem bits_headD_false (n : ℕ) : n.bits.headD false = decide (n % 2 = 1) := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b m hm _ =>
    rw [Nat.bits_append_bit m b hm]
    simp only [List.headD_cons, Nat.bit_val]
    cases b <;> simp

/-- `isEvenPt p = true` iff `(p.1 + p.2) % 2 = 0`. -/
theorem isEvenPt_eq_true_iff (p : ℤ × ℤ) : isEvenPt p = true ↔ (p.1 + p.2) % 2 = 0 := by
  simp only [isEvenPt, Bool.not_eq_true', bits_headD_false, decide_eq_false_iff_not]
  omega

/-- Adjacent points in `intGridGraph` have opposite parities. -/
theorem isEvenPt_ne_of_adj {p q : ℤ × ℤ} (h : intGridGraph.Adj p q) :
    isEvenPt p ≠ isEvenPt q := by
  intro heq
  cases hp : isEvenPt p
  · rw [hp] at heq
    have h1 : (p.1 + p.2) % 2 ≠ 0 := by
      intro hz; rw [(isEvenPt_eq_true_iff p).mpr hz] at hp; exact Bool.noConfusion hp
    have h2 : (q.1 + q.2) % 2 ≠ 0 := by
      intro hz; rw [(isEvenPt_eq_true_iff q).mpr hz] at heq; exact Bool.noConfusion heq
    change (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1 at h
    omega
  · rw [hp] at heq
    have h1 := (isEvenPt_eq_true_iff p).mp hp
    have h2 := (isEvenPt_eq_true_iff q).mp heq.symm
    change (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1 at h
    omega

/-- Cardinal unit vectors indexed by `Fin 4` (East, North, West, South). -/
@[expose] def dirVec : Fin 4 → ℤ × ℤ
  | ⟨0, _⟩ => (1, 0)
  | ⟨1, _⟩ => (0, 1)
  | ⟨2, _⟩ => (-1, 0)
  | ⟨3, _⟩ => (0, -1)

@[simp] theorem dirVec_zero : dirVec 0 = (1, 0) := rfl
@[simp] theorem dirVec_one : dirVec 1 = (0, 1) := rfl
@[simp] theorem dirVec_two : dirVec 2 = (-1, 0) := rfl
@[simp] theorem dirVec_three : dirVec 3 = (0, -1) := rfl

/-- Counterclockwise rotation by `90° * k` on `ℤ × ℤ`. -/
@[expose] def rot90 : Fin 4 → ℤ × ℤ → ℤ × ℤ
  | ⟨0, _⟩, (x, y) => (x, y)
  | ⟨1, _⟩, (x, y) => (-y, x)
  | ⟨2, _⟩, (x, y) => (-x, -y)
  | ⟨3, _⟩, (x, y) => (y, -x)

/-- Point addition on `ℤ × ℤ`. -/
@[expose] def ptAdd (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 + b.1, a.2 + b.2)

/-- Coordinate formula for `ptAdd`. -/
theorem ptAdd_eq (a b : ℤ × ℤ) : ptAdd a b = (a.1 + b.1, a.2 + b.2) := rfl

@[simp] theorem ptAdd_fst (a b : ℤ × ℤ) : (ptAdd a b).1 = a.1 + b.1 := rfl
@[simp] theorem ptAdd_snd (a b : ℤ × ℤ) : (ptAdd a b).2 = a.2 + b.2 := rfl

/-- Every adjacent grid pair differs by some cardinal unit vector `dirVec k`. -/
theorem dirVec_of_adj {u v : ℤ × ℤ} (h : intGridGraph.Adj u v) :
    ∃ k : Fin 4, v = ptAdd u (dirVec k) := by
  change (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1 at h
  by_cases h1 : v.1 = u.1 + 1 ∧ v.2 = u.2
  · exact ⟨0, Prod.ext (by dsimp [ptAdd, dirVec]; omega) (by dsimp [ptAdd, dirVec]; omega)⟩
  · by_cases h2 : v.1 = u.1 ∧ v.2 = u.2 + 1
    · exact ⟨1, Prod.ext (by dsimp [ptAdd, dirVec]; omega) (by dsimp [ptAdd, dirVec]; omega)⟩
    · by_cases h3 : v.1 = u.1 - 1 ∧ v.2 = u.2
      · exact ⟨2, Prod.ext (by dsimp [ptAdd, dirVec]; omega) (by dsimp [ptAdd, dirVec]; omega)⟩
      · exact ⟨3, Prod.ext (by dsimp [ptAdd, dirVec]; omega) (by dsimp [ptAdd, dirVec]; omega)⟩

/-- `dirVec` is injective. -/
theorem dirVec_inj : Function.Injective dirVec := by decide

/-- `k ↦ ptAdd u (dirVec k)` is injective. -/
theorem ptAdd_dirVec_inj {u : ℤ × ℤ} {k1 k2 : Fin 4}
    (h : ptAdd u (dirVec k1) = ptAdd u (dirVec k2)) : k1 = k2 := by
  apply dirVec_inj
  simp only [ptAdd, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

/-- Boolean test that every consecutive pair in a point list is a unit Manhattan step. -/
@[expose] def isUnitChain : List (ℤ × ℤ) → Bool
  | [] => true
  | [_] => true
  | a :: b :: t => isUnitStep a b && isUnitChain (b :: t)

/-- `isUnitChain l = true` iff every consecutive pair in `l` is adjacent in `intGridGraph`. -/
theorem isUnitChain_iff : ∀ l : List (ℤ × ℤ),
    isUnitChain l = true ↔
      ∀ (i : ℕ) (hi : i + 1 < l.length), intGridGraph.Adj l[i] l[i + 1]
  | [] => by simp [isUnitChain]
  | [_] => by simp [isUnitChain]
  | a :: b :: t => by
    simp only [isUnitChain, Bool.and_eq_true, isUnitStep_eq_true_iff, isUnitChain_iff (b :: t)]
    constructor
    · rintro ⟨hab, hrest⟩ i hi
      cases i with
      | zero => exact hab
      | succ i => exact hrest i (by simpa using Nat.lt_of_succ_lt_succ hi)
    · intro h
      exact ⟨h 0 (by simp), fun i hi => h (i + 1) (by simpa using Nat.succ_lt_succ hi)⟩

/-- Translation preserves `Nodup`. -/
theorem shift_nodup (c : ℤ × ℤ) {l : List (ℤ × ℤ)} (h : l.Nodup) :
    (l.map fun p => (c.1 + p.1, c.2 + p.2)).Nodup := by
  rw [List.nodup_map_iff_inj_on h]
  intro a _ b _ hab
  simp only [Prod.mk.injEq] at hab
  exact Prod.ext (by omega) (by omega)

/-- Translation preserves `isUnitChain`. -/
theorem shift_unitChain (c : ℤ × ℤ) {l : List (ℤ × ℤ)} (h : isUnitChain l = true) :
    isUnitChain (l.map fun p => (c.1 + p.1, c.2 + p.2)) = true := by
  rw [isUnitChain_iff] at h ⊢
  intro i hi
  simp only [List.length_map] at hi
  simp only [List.getElem_map]
  have ha := h i hi
  change (l[i].1 - l[i + 1].1).natAbs + (l[i].2 - l[i + 1].2).natAbs = 1 at ha
  change ((c.1 + l[i].1) - (c.1 + l[i + 1].1)).natAbs +
         ((c.2 + l[i].2) - (c.2 + l[i + 1].2)).natAbs = 1
  omega

/-- Reversing preserves `isUnitChain`. -/
theorem isUnitChain_reverse {l : List (ℤ × ℤ)} (h : isUnitChain l = true) :
    isUnitChain l.reverse = true := by
  rw [isUnitChain_iff] at h ⊢
  intro i hi
  simp only [List.length_reverse] at hi
  simp only [List.getElem_reverse]
  have ha := h (l.length - 1 - (i + 1)) (by omega)
  have heq : l.length - 1 - (i + 1) + 1 = l.length - 1 - i := by omega
  have ha' : intGridGraph.Adj l[l.length - 1 - (i + 1)] l[l.length - 1 - i] := by
    simpa only [heq] using ha
  exact intGridGraph.symm.symm _ _ ha'

/-- Appending two unit chains whose seam endpoints are adjacent gives a unit chain. -/
theorem isUnitChain_append {l₁ l₂ : List (ℤ × ℤ)} {a b : ℤ × ℤ}
    (h1 : isUnitChain l₁ = true) (h2 : isUnitChain l₂ = true)
    (hlast : l₁.getLast? = some a) (hhead : l₂.head? = some b)
    (hadj : intGridGraph.Adj a b) :
    isUnitChain (l₁ ++ l₂) = true := by
  have h1ne : l₁ ≠ [] := by intro h; rw [h] at hlast; simp at hlast
  have h2ne : l₂ ≠ [] := by intro h; rw [h] at hhead; simp at hhead
  rw [isUnitChain_iff] at h1 h2 ⊢
  intro idx hidx
  rw [List.length_append] at hidx
  by_cases hlt : idx + 1 < l₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
    exact h1 idx hlt
  · by_cases hgt : l₁.length ≤ idx
    · rw [List.getElem_append_right hgt, List.getElem_append_right (by omega)]
      have hst := h2 (idx - l₁.length) (by omega)
      have : idx + 1 - l₁.length = idx - l₁.length + 1 := by omega
      simpa [this] using hst
    · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have h0 : idx + 1 - l₁.length = 0 := by omega
      simp only [h0]
      have ha_eq : l₁[idx]'(by omega) = a := by
        have he1 : l₁.getLast? = some (l₁[idx]'(by omega)) := by
          rw [List.getLast?_eq_some_getLast h1ne, List.getLast_eq_getElem h1ne]
          congr 1; congr 1; omega
        exact Option.some.inj (he1.symm.trans hlast)
      have hb_eq : l₂[0]'(List.length_pos_iff_ne_nil.mpr h2ne) = b := by
        have he2 : l₂.head? = some (l₂[0]'(List.length_pos_iff_ne_nil.mpr h2ne)) := by
          rw [List.head?_eq_some_head h2ne, List.head_eq_getElem h2ne]
        exact Option.some.inj (he2.symm.trans hhead)
      rw [ha_eq, hb_eq]
      exact hadj

/-- `isUnitStep` is polynomial-time computable. -/
theorem computableInPolyTime_isUnitStep :
    ComputableInPolyTime (fun p : (ℤ × ℤ) × (ℤ × ℤ) => isUnitStep p.1 p.2)
      (encPair encPoint encPoint) encBool := by
  unfold isUnitStep encPoint
  fun_prop

/-- `isEvenPt` is polynomial-time computable. -/
theorem computableInPolyTime_isEvenPt :
    ComputableInPolyTime isEvenPt encPoint encBool := by
  have hsum : ComputableInPolyTime (fun p : ℤ × ℤ => (p.1 + p.2).natAbs) encPoint encNat := by
    unfold encPoint; fun_prop
  have hbits : ComputableInPolyTime Nat.bits encNat encBits :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hhead : ComputableInPolyTime (fun bs : List Bool => bs.headD false) encBits encBool :=
    ComputableInPolyTime.headD false
  exact ComputableInPolyTime.bool_not.comp (hhead.comp (hbits.comp hsum))

/-- `UnitGridGraph.verts` is polynomial-time computable. -/
theorem computableInPolyTime_unitGrid_verts :
    ComputableInPolyTime UnitGridGraph.verts encUnitGridGraph encRoute :=
  (ComputableInPolyTime.fst encRoute (encList (encPair encPoint encPoint))).comp
    (ComputableInPolyTime.of_eq (f := fun H : UnitGridGraph => (H.verts, H.edges))
      (encIn := encUnitGridGraph)
      (encOut := encPair encRoute (encList (encPair encPoint encPoint))) fun _ => rfl)

/-- `UnitGridGraph.edges` is polynomial-time computable. -/
theorem computableInPolyTime_unitGrid_edges :
    ComputableInPolyTime UnitGridGraph.edges encUnitGridGraph
      (encList (encPair encPoint encPoint)) :=
  (ComputableInPolyTime.snd encRoute (encList (encPair encPoint encPoint))).comp
    (ComputableInPolyTime.of_eq (f := fun H : UnitGridGraph => (H.verts, H.edges))
      (encIn := encUnitGridGraph)
      (encOut := encPair encRoute (encList (encPair encPoint encPoint))) fun _ => rfl)

/-- `UnitGridGraph.mk` is polynomial-time computable. -/
theorem computableInPolyTime_unitGrid_mk :
    ComputableInPolyTime (fun p : List (ℤ × ℤ) × List ((ℤ × ℤ) × (ℤ × ℤ)) =>
        UnitGridGraph.mk p.1 p.2)
      (encPair encRoute (encList (encPair encPoint encPoint))) encUnitGridGraph :=
  ComputableInPolyTime.of_eq fun _ => rfl

/-- `DirUnitGridGraph.verts` is polynomial-time computable. -/
theorem computableInPolyTime_dirUnitGrid_verts :
    ComputableInPolyTime DirUnitGridGraph.verts encDirUnitGridGraph encRoute :=
  (ComputableInPolyTime.fst encRoute (encList (encPair encPoint encPoint))).comp
    (ComputableInPolyTime.of_eq (f := fun D : DirUnitGridGraph => (D.verts, D.arcs))
      (encIn := encDirUnitGridGraph)
      (encOut := encPair encRoute (encList (encPair encPoint encPoint))) fun _ => rfl)

/-- `DirUnitGridGraph.arcs` is polynomial-time computable. -/
theorem computableInPolyTime_dirUnitGrid_arcs :
    ComputableInPolyTime DirUnitGridGraph.arcs encDirUnitGridGraph
      (encList (encPair encPoint encPoint)) :=
  (ComputableInPolyTime.snd encRoute (encList (encPair encPoint encPoint))).comp
    (ComputableInPolyTime.of_eq (f := fun D : DirUnitGridGraph => (D.verts, D.arcs))
      (encIn := encDirUnitGridGraph)
      (encOut := encPair encRoute (encList (encPair encPoint encPoint))) fun _ => rfl)

/-- `DirUnitGridGraph.mk` is polynomial-time computable. -/
theorem computableInPolyTime_dirUnitGrid_mk :
    ComputableInPolyTime (fun p : List (ℤ × ℤ) × List ((ℤ × ℤ) × (ℤ × ℤ)) =>
        DirUnitGridGraph.mk p.1 p.2)
      (encPair encRoute (encList (encPair encPoint encPoint))) encDirUnitGridGraph :=
  ComputableInPolyTime.of_eq fun _ => rfl

end Papers.arxiv_2506_21281

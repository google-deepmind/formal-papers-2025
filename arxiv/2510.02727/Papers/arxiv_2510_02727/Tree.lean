module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Torres, Ramavarapu Sreenivas, Richard
   Sowers, "Path Enumeration by Position-Visit Counts in Recombining Trinomial Trees",
   arXiv:2510.02727 (v2), https://arxiv.org/abs/2510.02727v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.PiLex

import Mathlib.Data.Int.Interval
import Mathlib.Tactic

/-!
# Recombining Trinomial Tree, Paths, Step Increments, and Lexicographic Path Order

Formalizes Section 2 and the order/extremal-path foundations of Section 4 of arXiv:2510.02727v2:

- `TreeVertex D` and `trinomialDigraph D : Digraph (TreeVertex D)` modeling $\mathscr{T}_D =
  (V_D, E_D)$, together with reflection invariance across $k = 0$.
- `TrinomialWalk D` using `TauCeti.ArrowWalk`, position projection `posProj` ($\pi$), and the
  increment bijection `walkEquivSteps : TrinomialWalk D ≃ (Fin D → TriStep)` yielding
  `Fintype.card (TrinomialWalk D) = 3 ^ D`.
- Terminal-position families `WalksAt D kStar` ($\mathcal{P}_{D, k^*}$) and nonnegative families
  `PosWalksAt D kStar` ($\mathcal{P}^+_{D, k^*}$).
- The strict lexicographic path order `pathPrec` ($\prec_{\mathrm{path}}$) and extremal
  nonnegative paths `lowestPosPath` and `highestPosPath`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2510_02727

/-! ### Vertices, Directed Edges, and the Trinomial Tree Digraph -/

/-- The vertex set $V_D = \{(k, d) \in \mathbb{Z} \times \mathbb{Z}_+ : 0 \le d \le D, |k| \le d\}$
of the depth-`D` recombining trinomial tree. -/
structure TreeVertex (D : ℕ) where
  /-- Underlying `(pos, depth)` pair. -/
  val : ℤ × ℕ
  /-- Depth bound and cone condition `d ≤ D ∧ |k| ≤ d`. -/
  property : val.2 ≤ D ∧ |val.1| ≤ (val.2 : ℤ)
  deriving DecidableEq

namespace TreeVertex

/-- Position coordinate $k$ of a tree vertex $(k, d)$. -/
def pos {D : ℕ} (v : TreeVertex D) : ℤ := v.1.1

/-- Depth coordinate $d$ of a tree vertex $(k, d)$. -/
def depth {D : ℕ} (v : TreeVertex D) : ℕ := v.1.2

theorem pos_coe {D : ℕ} (v : TreeVertex D) : v.pos = v.1.1 := rfl
theorem depth_coe {D : ℕ} (v : TreeVertex D) : v.depth = v.1.2 := rfl

theorem depth_le {D : ℕ} (v : TreeVertex D) : v.depth ≤ D := v.2.1
theorem abs_pos_le_depth {D : ℕ} (v : TreeVertex D) : |v.pos| ≤ (v.depth : ℤ) := v.2.2

theorem abs_pos_le {D : ℕ} (v : TreeVertex D) : |v.pos| ≤ (D : ℤ) :=
  v.abs_pos_le_depth.trans (Int.ofNat_le.mpr v.depth_le)

@[ext]
theorem ext {D : ℕ} {u v : TreeVertex D} (hp : u.pos = v.pos) (hd : u.depth = v.depth) :
    u = v := by
  cases u with | mk uval upro =>
  cases v with | mk vval vpro =>
  cases Prod.ext hp hd
  rfl

/-- Root vertex $(0, 0) \in V_D$. -/
def root (D : ℕ) : TreeVertex D :=
  ⟨(0, 0), Nat.zero_le D, by simp⟩

@[simp] theorem root_pos (D : ℕ) : (root D).pos = 0 := rfl
@[simp] theorem root_depth (D : ℕ) : (root D).depth = 0 := rfl

/-- Reflect a tree vertex across the position axis $k = 0$. -/
def reflect {D : ℕ} (v : TreeVertex D) : TreeVertex D :=
  ⟨(-v.pos, v.depth), v.depth_le, by simpa [abs_neg] using v.abs_pos_le_depth⟩

@[simp] theorem reflect_pos {D : ℕ} (v : TreeVertex D) : v.reflect.pos = -v.pos := rfl
@[simp] theorem reflect_depth {D : ℕ} (v : TreeVertex D) : v.reflect.depth = v.depth := rfl

@[simp]
theorem reflect_reflect {D : ℕ} (v : TreeVertex D) : v.reflect.reflect = v := by
  ext <;> simp

noncomputable instance instFintype (D : ℕ) : Fintype (TreeVertex D) :=
  Fintype.ofEquiv
    { p : Finset.Icc (-(D : ℤ)) D × Fin (D + 1) // |p.1.1| ≤ (p.2.1 : ℤ) }
    { toFun := fun p ↦ ⟨(p.1.1.1, p.1.2.1), Nat.lt_succ_iff.mp p.1.2.2, p.2⟩
      invFun := fun v ↦
        ⟨(⟨v.pos, Finset.mem_Icc.mpr (abs_le.mp v.abs_pos_le)⟩,
          ⟨v.depth, Nat.lt_succ_of_le v.depth_le⟩), v.abs_pos_le_depth⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end TreeVertex

/-- Step increments $s \in \{-1, 0, 1\}$ for a trinomial tree. -/
@[ext]
structure TriStep where
  /-- Step increment value in `{-1, 0, 1}`. -/
  val : ℤ
  /-- Membership in `{-1, 0, 1}`. -/
  property : val = -1 ∨ val = 0 ∨ val = 1
  deriving DecidableEq

namespace TriStep

/-- Downward step $-1$. -/
def down : TriStep := ⟨-1, Or.inl rfl⟩

/-- Horizontal stay step $0$. -/
def stay : TriStep := ⟨0, Or.inr (Or.inl rfl)⟩

/-- Upward step $+1$. -/
def up : TriStep := ⟨1, Or.inr (Or.inr rfl)⟩

@[simp] theorem down_val : down.1 = -1 := rfl
@[simp] theorem stay_val : stay.1 = 0 := rfl
@[simp] theorem up_val : up.1 = 1 := rfl

theorem abs_le_one (s : TriStep) : |s.1| ≤ 1 := by
  rcases s.2 with h | h | h <;> simp [h]

/-- Negate a trinomial step increment ($s \mapsto -s$). -/
def neg (s : TriStep) : TriStep :=
  ⟨-s.1, by
    rcases s.2 with h | h | h
    · exact Or.inr (Or.inr (by omega))
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inl (by omega)⟩

@[simp]
theorem neg_val (s : TriStep) : s.neg.1 = -s.1 := rfl

/-- Canonical equivalence `TriStep ≃ Fin 3` (`-1 ↦ 0, 0 ↦ 1, 1 ↦ 2`). -/
def equivFinThree : TriStep ≃ Fin 3 where
  toFun s := if s.1 = -1 then 0 else if s.1 = 0 then 1 else 2
  invFun
    | ⟨0, _⟩ => down
    | ⟨1, _⟩ => stay
    | ⟨2, _⟩ => up
  left_inv s := by
    rcases s with ⟨x, h | h | h⟩ <;> subst h <;> rfl
  right_inv i := by
    fin_cases i <;> rfl

noncomputable instance instFintype : Fintype TriStep :=
  Fintype.ofEquiv (Fin 3) equivFinThree.symm

@[simp]
theorem card_eq_three : Fintype.card TriStep = 3 := by
  rw [Fintype.card_congr equivFinThree, Fintype.card_fin]

end TriStep

/-- The depth-`D` recombining trinomial tree $\mathscr{T}_D = (V_D, E_D)$ as a `Digraph`,
where an edge joins $(k, d - 1)$ to $(k + s, d)$ for $s \in \{-1, 0, 1\}$. -/
def trinomialDigraph (D : ℕ) : Digraph (TreeVertex D) where
  Adj u v := v.depth = u.depth + 1 ∧ |v.pos - u.pos| ≤ 1

@[simp]
theorem trinomialDigraph_adj {D : ℕ} (u v : TreeVertex D) :
    (trinomialDigraph D).Adj u v ↔ v.depth = u.depth + 1 ∧ |v.pos - u.pos| ≤ 1 :=
  Iff.rfl

/-- Characterization of edges matching the explicit increment definition
`((k, d - 1), (k + s, d))` with `s ∈ {-1, 0, 1}` (`E:EdgeDef`). -/
theorem trinomialDigraph_adj_iff_step {D : ℕ} (u v : TreeVertex D) :
    (trinomialDigraph D).Adj u v ↔
      ∃ s : TriStep, v.pos = u.pos + s.1 ∧ v.depth = u.depth + 1 := by
  constructor
  · rintro ⟨hd, hp⟩
    rw [abs_le] at hp
    have hcases : v.pos - u.pos = -1 ∨ v.pos - u.pos = 0 ∨ v.pos - u.pos = 1 := by omega
    exact ⟨⟨v.pos - u.pos, hcases⟩, by ring, hd⟩
  · rintro ⟨s, hp, hd⟩
    refine ⟨hd, ?_⟩
    rw [hp, add_sub_cancel_left]
    exact s.abs_le_one

/-- Decidability of adjacency in `trinomialDigraph D`. -/
local instance instDecidableRelTrinomialAdj (D : ℕ) :
    DecidableRel (trinomialDigraph D).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (v.depth = u.depth + 1 ∧ |v.pos - u.pos| ≤ 1))

/-- Position reflection $k \mapsto -k$ is a digraph automorphism of `trinomialDigraph D`. -/
def reflectIso (D : ℕ) : (trinomialDigraph D).Iso (trinomialDigraph D) where
  toFun := TreeVertex.reflect
  invFun := TreeVertex.reflect
  left_inv := TreeVertex.reflect_reflect
  right_inv := TreeVertex.reflect_reflect
  map_rel_iff' := by
    intro u v
    simp only [Equiv.coe_fn_mk, trinomialDigraph_adj, TreeVertex.reflect_depth,
      TreeVertex.reflect_pos]
    rw [show -v.pos - -u.pos = -(v.pos - u.pos) by ring, abs_neg]

/-! ### Depth-`D` Walks, Position Projections, and Increment Bijection -/

private theorem length_arrowWalk_trinomial {D : ℕ} {u v : TreeVertex D}
    (w : TauCeti.ArrowWalk (trinomialDigraph D).AdjHom u v) :
    TauCeti.ArrowWalk.length w + u.depth = v.depth := by
  induction w with
  | nil => simp
  | @cons y z w e ih =>
    have hstep : z.depth = y.depth + 1 := ((trinomialDigraph_adj y z).mp e.down).1
    change TauCeti.ArrowWalk.length w + 1 + u.depth = z.depth
    omega

private theorem length_vertices_arrowWalk {V : Type*} {Q : V → V → Type*} {u v : V}
    (w : TauCeti.ArrowWalk Q u v) :
    (TauCeti.ArrowWalk.vertices w).length = TauCeti.ArrowWalk.length w + 1 := by
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map,
    TauCeti.ArrowWalk.length_arrows]

/-- A depth-`D` path in $\mathscr{T}_D$, represented as a `TauCeti.ArrowWalk` from $(0, 0)$ to
a depth-`D` terminal vertex $(k^*, D)$. -/
structure TrinomialWalk (D : ℕ) where
  /-- Terminal position $k^*$. -/
  endPos : ℤ
  /-- Feasibility bound $|k^*| \le D$. -/
  abs_endPos_le : |endPos| ≤ D
  /-- Directed walk in `trinomialDigraph D` from `(0, 0)` to `(endPos, D)`. -/
  walk : TauCeti.ArrowWalk (trinomialDigraph D).AdjHom (TreeVertex.root D)
    ⟨(endPos, D), le_rfl, abs_endPos_le⟩

namespace TrinomialWalk

/-- Vertex sequence visited along a walk `p : TrinomialWalk D`. -/
def vertices {D : ℕ} (p : TrinomialWalk D) : List (TreeVertex D) :=
  TauCeti.ArrowWalk.vertices p.walk

/-- Terminal vertex $(k^*, D)$ of a walk `p : TrinomialWalk D`. -/
def endVertex {D : ℕ} (p : TrinomialWalk D) : TreeVertex D :=
  ⟨(p.endPos, D), le_rfl, p.abs_endPos_le⟩

@[simp]
theorem length_walk {D : ℕ} (p : TrinomialWalk D) :
    TauCeti.ArrowWalk.length p.walk = D := by
  have h := length_arrowWalk_trinomial p.walk
  rw [TreeVertex.root_depth, add_zero] at h
  exact h

@[simp]
theorem length_vertices {D : ℕ} (p : TrinomialWalk D) : p.vertices.length = D + 1 := by
  rw [vertices, length_vertices_arrowWalk, p.length_walk]

@[ext]
theorem ext_vertices {D : ℕ} {p q : TrinomialWalk D} (h : p.vertices = q.vertices) : p = q := by
  have hlast := congrArg List.getLast? h
  change (TauCeti.ArrowWalk.vertices p.walk).getLast? =
    (TauCeti.ArrowWalk.vertices q.walk).getLast? at hlast
  rw [TauCeti.ArrowWalk.vertices_getLast?, TauCeti.ArrowWalk.vertices_getLast?] at hlast
  have hend : p.endPos = q.endPos :=
    congrArg (fun v : TreeVertex D ↦ v.pos) (Option.some.inj hlast)
  cases p
  cases q
  dsimp only at hend h
  subst hend
  congr 1
  exact TauCeti.ArrowWalk.vertices_injective h

/-- The position projection $\pi(\mathbf{p}) = (k_0, \dots, k_D) \in \mathbb{Z}^{D + 1}$ of a
walk `p : TrinomialWalk D` (`E:piDef`). -/
def posProj {D : ℕ} (p : TrinomialWalk D) (d : Fin (D + 1)) : ℤ :=
  (p.vertices[d.1]'(by rw [p.length_vertices]; exact d.isLt)).pos

private theorem depth_arrowWalk_vertices_getElem {D : ℕ} {u v : TreeVertex D}
    (w : TauCeti.ArrowWalk (trinomialDigraph D).AdjHom u v) (i : ℕ)
    (hi : i < (TauCeti.ArrowWalk.vertices w).length) :
    ((TauCeti.ArrowWalk.vertices w)[i]'hi).depth = u.depth + i := by
  induction w generalizing i with
  | nil =>
    simp only [TauCeti.ArrowWalk.vertices_nil, List.length_singleton] at hi
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    simp
  | @cons y z w e ih =>
    have hstep : z.depth = y.depth + 1 := ((trinomialDigraph_adj y z).mp e.down).1
    have hlen : TauCeti.ArrowWalk.length w + u.depth = y.depth :=
      length_arrowWalk_trinomial w
    have hwlen : (TauCeti.ArrowWalk.vertices w).length = TauCeti.ArrowWalk.length w + 1 :=
      length_vertices_arrowWalk w
    have hcons : TauCeti.ArrowWalk.vertices (TauCeti.ArrowWalk.cons w e) =
        TauCeti.ArrowWalk.vertices w ++ [z] := by
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
    have hi' : i < (TauCeti.ArrowWalk.vertices w ++ [z]).length := by
      simpa [hcons] using hi
    rw [List.length_append, List.length_singleton] at hi'
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi') with hlt | heq
    · have hget : (TauCeti.ArrowWalk.vertices (TauCeti.ArrowWalk.cons w e))[i]'hi =
          (TauCeti.ArrowWalk.vertices w)[i]'hlt := by
        simp [hcons, List.getElem_append_left hlt]
      rw [hget]
      exact ih i hlt
    · subst heq
      have hget : (TauCeti.ArrowWalk.vertices
          (TauCeti.ArrowWalk.cons w e))[(TauCeti.ArrowWalk.vertices w).length]'hi = z := by
        simp [hcons]
      rw [hget, hwlen]
      omega

@[simp]
theorem depth_vertices_getElem {D : ℕ} (p : TrinomialWalk D) (d : Fin (D + 1)) :
    (p.vertices[d.1]'(by rw [p.length_vertices]; exact d.isLt)).depth = d.1 := by
  have h := depth_arrowWalk_vertices_getElem p.walk d.1
    (by rw [← vertices, p.length_vertices]; exact d.isLt)
  rw [TreeVertex.root_depth, zero_add] at h
  exact h

@[simp]
theorem posProj_zero {D : ℕ} (p : TrinomialWalk D) : p.posProj 0 = 0 := by
  have hhead : (TauCeti.ArrowWalk.vertices p.walk).head? = some (TreeVertex.root D) :=
    @Quiver.Path.vertices_head? _ ⟨(trinomialDigraph D).AdjHom⟩ _ _ p.walk
  have h0 : p.vertices[0]'(by rw [p.length_vertices]; omega) = TreeVertex.root D := by
    rw [List.head?_eq_some_iff] at hhead
    obtain ⟨_, ht⟩ := hhead
    change (TauCeti.ArrowWalk.vertices p.walk)[0]'(by
      rw [← vertices, p.length_vertices]; omega) = _
    simp [ht]
  unfold posProj
  simp only [Fin.val_zero]
  rw [h0]
  rfl

@[simp]
theorem posProj_last {D : ℕ} (p : TrinomialWalk D) : p.posProj (Fin.last D) = p.endPos := by
  have hlast := TauCeti.ArrowWalk.vertices_getLast? p.walk
  have hlen : (TauCeti.ArrowWalk.vertices p.walk).length = D + 1 := by
    rw [← vertices, p.length_vertices]
  rw [List.getLast?_eq_getElem?, hlen, Nat.add_sub_cancel,
    List.getElem?_eq_getElem (by rw [hlen]; exact Nat.lt_succ_self D)] at hlast
  exact congrArg TreeVertex.pos (Option.some.inj hlast)

theorem abs_posProj_le {D : ℕ} (p : TrinomialWalk D) (d : Fin (D + 1)) :
    |p.posProj d| ≤ (d.1 : ℤ) := by
  have h := (p.vertices[d.1]'(by rw [p.length_vertices]; exact d.isLt)).abs_pos_le_depth
  rw [depth_vertices_getElem] at h
  exact h

theorem posProj_step_abs_le {D : ℕ} (p : TrinomialWalk D) (d : Fin D) :
    |p.posProj d.succ - p.posProj d.castSucc| ≤ 1 := by
  have hchain := Digraph.isChain_vertices p.walk
  rw [List.isChain_iff_getElem] at hchain
  have hlt : d.1 + 1 < (TauCeti.ArrowWalk.vertices p.walk).length := by
    rw [← vertices, p.length_vertices]
    exact Nat.succ_lt_succ d.2
  exact ((trinomialDigraph_adj _ _).mp (hchain d.1 hlt)).2

theorem posProj_injective {D : ℕ} : Function.Injective (posProj (D := D)) := by
  intro p q hpq
  apply ext_vertices
  refine List.ext_getElem (p.length_vertices.trans q.length_vertices.symm) fun i hi1 hi2 ↦ ?_
  have hiD : i < D + 1 := by rwa [p.length_vertices] at hi1
  let d : Fin (D + 1) := ⟨i, hiD⟩
  have hpos : (p.vertices[i]'hi1).pos = (q.vertices[i]'hi2).pos :=
    congrFun hpq d
  have hdep : (p.vertices[i]'hi1).depth = (q.vertices[i]'hi2).depth :=
    (p.depth_vertices_getElem d).trans (q.depth_vertices_getElem d).symm
  exact TreeVertex.ext hpos hdep

/-- Prefix sum of increments `s : Fin D → TriStep` at depth `d : ℕ` (`E:walktopathA`). -/
def stepPrefixSum {D : ℕ} (s : Fin D → TriStep) (d : ℕ) : ℤ :=
  ∑ i : Fin D, if i.1 < d then (s i).1 else 0

@[simp]
theorem stepPrefixSum_zero {D : ℕ} (s : Fin D → TriStep) : stepPrefixSum s 0 = 0 := by
  simp [stepPrefixSum]

theorem stepPrefixSum_succ {D : ℕ} (s : Fin D → TriStep) (d : Fin D) :
    stepPrefixSum s (d.1 + 1) = stepPrefixSum s d.1 + (s d).1 := by
  unfold stepPrefixSum
  have hsplit : ∀ i : Fin D,
      (if i.1 < d.1 + 1 then (s i).1 else 0) =
        (if i.1 < d.1 then (s i).1 else 0) + (if i = d then (s i).1 else 0) := by
    intro i
    rcases lt_trichotomy i.1 d.1 with h | h | h
    · have hne : i ≠ d := fun heq ↦ by omega
      simp [h, Nat.lt_succ_of_lt h, hne]
    · have heq : i = d := Fin.ext h
      simp [heq]
    · have hne : i ≠ d := fun heq ↦ by omega
      simp [show ¬ i.1 < d.1 by omega, show ¬ i.1 < d.1 + 1 by omega, hne]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem abs_stepPrefixSum_le {D : ℕ} (s : Fin D → TriStep) (d : ℕ) :
    |stepPrefixSum s d| ≤ (d : ℤ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    by_cases hd : d < D
    · let df : Fin D := ⟨d, hd⟩
      change |stepPrefixSum s (df.1 + 1)| ≤ (d : ℤ) + 1
      rw [stepPrefixSum_succ s df]
      exact (abs_add_le _ _).trans (add_le_add ih (s df).abs_le_one)
    · have heq : stepPrefixSum s (d + 1) = stepPrefixSum s d := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : i.1 < d := lt_of_lt_of_le i.2 (not_lt.mp hd)
        simp [hi, Nat.lt_succ_of_lt hi]
      rw [heq]
      exact ih.trans (by omega)

/-- Vertex at depth `d ≤ D` generated by increments `s : Fin D → TriStep`. -/
def stepPrefixVertex {D : ℕ} (s : Fin D → TriStep) (d : ℕ) (hd : d ≤ D) : TreeVertex D :=
  ⟨(stepPrefixSum s d, d), hd, abs_stepPrefixSum_le s d⟩

theorem stepPrefixVertex_zero {D : ℕ} (s : Fin D → TriStep) :
    stepPrefixVertex s 0 (Nat.zero_le D) = TreeVertex.root D := by
  apply TreeVertex.ext
  · simp [stepPrefixVertex, TreeVertex.pos_coe, TreeVertex.root]
  · rfl

/-- Partial directed walk from depth `0` to depth `d ≤ D` induced by step increments `s`. -/
def walkPrefixAux {D : ℕ} (s : Fin D → TriStep) :
    (d : ℕ) → (hd : d ≤ D) →
      TauCeti.ArrowWalk (trinomialDigraph D).AdjHom
        (stepPrefixVertex s 0 (Nat.zero_le D)) (stepPrefixVertex s d hd)
  | 0, _ => TauCeti.ArrowWalk.nil (stepPrefixVertex s 0 (Nat.zero_le D))
  | d + 1, hd =>
    have hd' : d ≤ D := Nat.le_of_succ_le hd
    have hadj : (trinomialDigraph D).Adj
        (stepPrefixVertex s d hd') (stepPrefixVertex s (d + 1) hd) := by
      refine ⟨rfl, ?_⟩
      change |stepPrefixSum s (d + 1) - stepPrefixSum s d| ≤ 1
      rw [stepPrefixSum_succ s ⟨d, hd⟩, add_sub_cancel_left]
      exact (s ⟨d, hd⟩).abs_le_one
    TauCeti.ArrowWalk.cons (walkPrefixAux s d hd') ⟨hadj⟩

private theorem length_vertices_walkPrefixAux {D : ℕ} (s : Fin D → TriStep)
    (d : ℕ) (hd : d ≤ D) :
    (TauCeti.ArrowWalk.vertices (walkPrefixAux s d hd)).length = d + 1 := by
  rw [length_vertices_arrowWalk]
  have h := length_arrowWalk_trinomial (walkPrefixAux s d hd)
  change TauCeti.ArrowWalk.length (walkPrefixAux s d hd) + 0 = d at h
  omega

private theorem pos_walkPrefixAux {D : ℕ} (s : Fin D → TriStep)
    (d : ℕ) (hd : d ≤ D) (k : ℕ) (hk : k ≤ d) :
    ((TauCeti.ArrowWalk.vertices (walkPrefixAux s d hd))[k]'(by
      rw [length_vertices_walkPrefixAux]; omega)).pos = stepPrefixSum s k := by
  induction d with
  | zero =>
    obtain rfl : k = 0 := Nat.le_zero.mp hk
    simp [walkPrefixAux, stepPrefixVertex, TreeVertex.pos_coe]
  | succ d ih =>
    have hd' : d ≤ D := Nat.le_of_succ_le hd
    have hlen' : (TauCeti.ArrowWalk.vertices (walkPrefixAux s d hd')).length = d + 1 :=
      length_vertices_walkPrefixAux s d hd'
    have hcons : TauCeti.ArrowWalk.vertices (walkPrefixAux s (d + 1) hd) =
        TauCeti.ArrowWalk.vertices (walkPrefixAux s d hd') ++
          [stepPrefixVertex s (d + 1) hd] := by
      change TauCeti.ArrowWalk.vertices (TauCeti.ArrowWalk.cons (walkPrefixAux s d hd') _) = _
      rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]
    rcases Nat.lt_or_eq_of_le hk with hlt | rfl
    · have hk' : k ≤ d := Nat.lt_succ_iff.mp hlt
      have hget : (TauCeti.ArrowWalk.vertices (walkPrefixAux s (d + 1) hd))[k]'(by
          rw [length_vertices_walkPrefixAux]; omega) =
          (TauCeti.ArrowWalk.vertices (walkPrefixAux s d hd'))[k]'(by
            rw [hlen']; omega) := by
        simp [hcons, List.getElem_append_left (by rw [hlen']; omega)]
      rw [hget]
      exact ih hd' hk'
    · have hget : (TauCeti.ArrowWalk.vertices (walkPrefixAux s (d + 1) hd))[d + 1]'(by
          rw [length_vertices_walkPrefixAux]; omega) =
          stepPrefixVertex s (d + 1) hd := by
        simp [hcons, hlen']
      rw [hget]
      rfl

/-- Construct a full depth-`D` `TrinomialWalk D` from its step increment sequence `s`. -/
def ofSteps {D : ℕ} (s : Fin D → TriStep) : TrinomialWalk D where
  endPos := stepPrefixSum s D
  abs_endPos_le := abs_stepPrefixSum_le s D
  walk :=
    (stepPrefixVertex_zero s).symm ▸ walkPrefixAux s D le_rfl

private theorem pos_cast_arrowWalk {D : ℕ} {u v : TreeVertex D} (hu : u = TreeVertex.root D)
    (w : TauCeti.ArrowWalk (trinomialDigraph D).AdjHom u v) (k : ℕ)
    (hl1 : k < (TauCeti.ArrowWalk.vertices (hu ▸ w)).length)
    (hl2 : k < (TauCeti.ArrowWalk.vertices w).length) :
    ((TauCeti.ArrowWalk.vertices (hu ▸ w))[k]'hl1).pos =
      ((TauCeti.ArrowWalk.vertices w)[k]'hl2).pos := by
  cases hu
  rfl

@[simp]
theorem posProj_ofSteps {D : ℕ} (s : Fin D → TriStep) (d : Fin (D + 1)) :
    (ofSteps s).posProj d = stepPrefixSum s d.1 :=
  (pos_cast_arrowWalk (stepPrefixVertex_zero s) (walkPrefixAux s D le_rfl) d.1
    (by
      change d.1 < (ofSteps s).vertices.length
      rw [(ofSteps s).length_vertices]
      exact d.isLt)
    (by rw [length_vertices_walkPrefixAux]; exact d.isLt)).trans
    (pos_walkPrefixAux s D le_rfl d.1 (Nat.lt_succ_iff.mp d.2))

@[simp]
theorem endPos_ofSteps {D : ℕ} (s : Fin D → TriStep) :
    (ofSteps s).endPos = ∑ i : Fin D, (s i).1 := by
  change stepPrefixSum s D = _
  unfold stepPrefixSum
  exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2]

/-- Extract the step increment sequence `s : Fin D → TriStep` of a walk `p` (`E:walktopathB`). -/
def stepInc {D : ℕ} (p : TrinomialWalk D) (d : Fin D) : TriStep :=
  ⟨p.posProj d.succ - p.posProj d.castSucc, by
    have h := p.posProj_step_abs_le d
    rw [abs_le] at h
    omega⟩

@[simp]
theorem stepInc_val {D : ℕ} (p : TrinomialWalk D) (d : Fin D) :
    (p.stepInc d).1 = p.posProj d.succ - p.posProj d.castSucc := rfl

theorem stepPrefixSum_stepInc {D : ℕ} (p : TrinomialWalk D) (k : ℕ) (hk : k ≤ D) :
    stepPrefixSum p.stepInc k = p.posProj ⟨k, Nat.lt_succ_of_le hk⟩ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k < D := Nat.lt_of_succ_le hk
    have hstep := stepPrefixSum_succ p.stepInc ⟨k, hk'⟩
    change stepPrefixSum p.stepInc (k + 1) = stepPrefixSum p.stepInc k + (p.stepInc ⟨k, hk'⟩).1
      at hstep
    rw [hstep, ih hk'.le, stepInc_val]
    change p.posProj ⟨k, _⟩ + (p.posProj ⟨k + 1, _⟩ - p.posProj ⟨k, _⟩) = _
    ring

/-- Explicit bijection `TrinomialWalk D ≃ (Fin D → TriStep)` (`E:walktopathA`, `E:walktopathB`). -/
def walkEquivSteps (D : ℕ) : TrinomialWalk D ≃ (Fin D → TriStep) where
  toFun := stepInc
  invFun := ofSteps
  left_inv p := by
    apply posProj_injective
    ext d
    rw [posProj_ofSteps, stepPrefixSum_stepInc p d.1 (Nat.lt_succ_iff.mp d.2)]
  right_inv s := by
    funext d
    apply TriStep.ext
    rw [stepInc_val, posProj_ofSteps, posProj_ofSteps]
    change stepPrefixSum s (d.1 + 1) - stepPrefixSum s d.1 = (s d).1
    rw [stepPrefixSum_succ s d, add_sub_cancel_left]

noncomputable instance instFintype (D : ℕ) : Fintype (TrinomialWalk D) :=
  Fintype.ofEquiv (Fin D → TriStep) (walkEquivSteps D).symm

instance instDecidableEq (D : ℕ) : DecidableEq (TrinomialWalk D) :=
  fun p q ↦ decidable_of_iff (p.posProj = q.posProj) posProj_injective.eq_iff

/-- Total number of depth-`D` paths in $\mathscr{T}_D$: $|\mathcal{P}_D| = 3^D$. -/
theorem card_eq_three_pow (D : ℕ) : Fintype.card (TrinomialWalk D) = 3 ^ D := by
  rw [Fintype.card_congr (walkEquivSteps D), Fintype.card_fun, TriStep.card_eq_three,
    Fintype.card_fin]

/-- Bijection between `TrinomialWalk D` and valid position sequences starting at `0` with steps
in `{-1, 0, 1}`. -/
def walkEquivPosSeq (D : ℕ) :
    TrinomialWalk D ≃
      { k : Fin (D + 1) → ℤ // k 0 = 0 ∧ ∀ d : Fin D, |k d.succ - k d.castSucc| ≤ 1 } where
  toFun p := ⟨p.posProj, p.posProj_zero, p.posProj_step_abs_le⟩
  invFun k := ofSteps fun d ↦
    ⟨k.1 d.succ - k.1 d.castSucc, by
      have h := k.2.2 d
      rw [abs_le] at h
      omega⟩
  left_inv p := posProj_injective (by
    ext d
    rw [posProj_ofSteps]
    exact stepPrefixSum_stepInc p d.1 (Nat.lt_succ_iff.mp d.2))
  right_inv k := by
    apply Subtype.ext
    ext d
    change (ofSteps fun d ↦
      ⟨k.1 d.succ - k.1 d.castSucc, _⟩).posProj d = k.1 d
    rw [posProj_ofSteps]
    induction d using Fin.induction with
    | zero => simpa using k.2.1.symm
    | succ d ih =>
      change stepPrefixSum _ (d.1 + 1) = k.1 d.succ
      rw [stepPrefixSum_succ]
      simp only [Fin.val_castSucc] at ih
      change stepPrefixSum _ d.1 + (k.1 d.succ - k.1 d.castSucc) = k.1 d.succ
      rw [ih]
      ring

@[simp]
theorem walkEquivPosSeq_symm_posProj {D : ℕ}
    (k : { k : Fin (D + 1) → ℤ // k 0 = 0 ∧ ∀ d : Fin D, |k d.succ - k d.castSucc| ≤ 1 })
    (d : Fin (D + 1)) :
    ((walkEquivPosSeq D).symm k).posProj d = k.1 d := by
  exact congrFun (congrArg Subtype.val ((walkEquivPosSeq D).apply_symm_apply k)) d

/-- Reflect a walk `p` across the position axis $k = 0$ (`\ppath'`). -/
def reflect {D : ℕ} (p : TrinomialWalk D) : TrinomialWalk D :=
  ofSteps fun d ↦ (p.stepInc d).neg

@[simp]
theorem posProj_reflect {D : ℕ} (p : TrinomialWalk D) (d : Fin (D + 1)) :
    p.reflect.posProj d = -p.posProj d := by
  rw [reflect, posProj_ofSteps]
  have heq : stepPrefixSum (fun d ↦ (p.stepInc d).neg) d.1 = -stepPrefixSum p.stepInc d.1 := by
    simp only [stepPrefixSum, TriStep.neg_val, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [heq, stepPrefixSum_stepInc p d.1 (Nat.lt_succ_iff.mp d.2)]

@[simp]
theorem endPos_reflect {D : ℕ} (p : TrinomialWalk D) : p.reflect.endPos = -p.endPos := by
  rw [← posProj_last, posProj_reflect, posProj_last]

@[simp]
theorem reflect_reflect {D : ℕ} (p : TrinomialWalk D) : p.reflect.reflect = p := by
  apply posProj_injective
  ext d
  simp

end TrinomialWalk

/-! ### Endpoint-Constrained Families, Lexicographic Order, and Extremal Paths -/

/-- Set $\mathcal{P}_{D, k^*}$ of depth-`D` walks ending at position `kStar`. -/
noncomputable def WalksAt (D : ℕ) (kStar : ℤ) : Finset (TrinomialWalk D) :=
  Finset.univ.filter fun p ↦ p.endPos = kStar

@[simp]
theorem mem_WalksAt {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D} :
    p ∈ WalksAt D kStar ↔ p.endPos = kStar := by
  simp [WalksAt]

/-- Set $\mathcal{P}^+_{D, k^*}$ of nonnegative depth-`D` walks ending at `kStar`
(`eq:positive-path-family`). -/
noncomputable def PosWalksAt (D : ℕ) (kStar : ℤ) : Finset (TrinomialWalk D) :=
  (WalksAt D kStar).filter fun p ↦ ∀ d : Fin (D + 1), 0 ≤ p.posProj d

@[simp]
theorem mem_PosWalksAt {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D} :
    p ∈ PosWalksAt D kStar ↔ p.endPos = kStar ∧ ∀ d : Fin (D + 1), 0 ≤ p.posProj d := by
  simp [PosWalksAt]

theorem PosWalksAt_eq_empty_of_neg {D : ℕ} {kStar : ℤ} (hk : kStar < 0) :
    PosWalksAt D kStar = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_PosWalksAt] at hp
  have h0 := hp.2 (Fin.last D)
  rw [TrinomialWalk.posProj_last, hp.1] at h0
  omega

/-- Strict lexicographic path order $\mathbf{p} \prec \mathbf{q}$ on depth-`D` walks
(`S:LexOrd`). -/
def pathPrec {D : ℕ} (p q : TrinomialWalk D) : Prop :=
  toLex p.posProj < toLex q.posProj

/-- Explicit earliest-difference characterization of `pathPrec` (`S:LexOrd`). -/
theorem pathPrec_iff {D : ℕ} (p q : TrinomialWalk D) :
    pathPrec p q ↔
      ∃ d : Fin (D + 1), (∀ i < d, p.posProj i = q.posProj i) ∧ p.posProj d < q.posProj d :=
  Iff.rfl

instance instDecidableRelPathPrec (D : ℕ) : DecidableRel (pathPrec (D := D)) :=
  fun p q ↦ decidable_of_iff
    (∃ d : Fin (D + 1), (∀ i < d, p.posProj i = q.posProj i) ∧ p.posProj d < q.posProj d)
    (pathPrec_iff p q).symm

theorem pathPrec_irrefl {D : ℕ} (p : TrinomialWalk D) : ¬ pathPrec p p :=
  lt_irrefl (toLex p.posProj)

theorem pathPrec_trans {D : ℕ} {p q r : TrinomialWalk D}
    (hpq : pathPrec p q) (hqr : pathPrec q r) : pathPrec p r :=
  lt_trans hpq hqr

theorem pathPrec_trichotomous {D : ℕ} (p q : TrinomialWalk D) :
    pathPrec p q ∨ p = q ∨ pathPrec q p := by
  rcases lt_trichotomy (toLex p.posProj) (toLex q.posProj) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (TrinomialWalk.posProj_injective (toLex_inj.mp h)))
  · exact Or.inr (Or.inr h)

theorem pathPrec_asymm {D : ℕ} {p q : TrinomialWalk D}
    (hpq : pathPrec p q) (hqp : pathPrec q p) : False :=
  pathPrec_irrefl p (pathPrec_trans hpq hqp)

/-- Position sequence of the lexicographically lowest nonnegative path in $\mathcal{P}^+_{D, k^*}$:
$(0, \dots, 0, 1, 2, \dots, k^*)$. -/
def lowestPosSeq (D : ℕ) (kStar : ℤ) (d : Fin (D + 1)) : ℤ :=
  max 0 ((d.1 : ℤ) - ((D : ℤ) - kStar))

/-- Position sequence of the lexicographically highest nonnegative path in $\mathcal{P}^+_{D, k^*}$:
$k_d = \min(d, k^* + D - d)$ (`E:highestpath`). -/
def highestPosSeq (D : ℕ) (kStar : ℤ) (d : Fin (D + 1)) : ℤ :=
  min (d.1 : ℤ) (kStar + (D : ℤ) - d.1)

/-- Lowest nonnegative path in `PosWalksAt D kStar` for $0 \le k^* \le D$. -/
def lowestPosPath (D : ℕ) (kStar : ℤ) (hk : kStar ≤ D) :
    TrinomialWalk D :=
  (TrinomialWalk.walkEquivPosSeq D).symm
    ⟨lowestPosSeq D kStar,
      by simp [lowestPosSeq]; omega,
      fun d ↦ by
        rw [abs_le]
        dsimp only [lowestPosSeq]
        have hsucc : (d.succ.1 : ℤ) = (d.castSucc.1 : ℤ) + 1 := by simp
        rw [hsucc]
        omega⟩

/-- Highest nonnegative path in `PosWalksAt D kStar` for $0 \le k^* \le D$ (`E:highestpath`). -/
def highestPosPath (D : ℕ) (kStar : ℤ) (h0 : 0 ≤ kStar) :
    TrinomialWalk D :=
  (TrinomialWalk.walkEquivPosSeq D).symm
    ⟨highestPosSeq D kStar,
      by simp [highestPosSeq]; omega,
      fun d ↦ by
        rw [abs_le]
        dsimp only [highestPosSeq]
        have hsucc : (d.succ.1 : ℤ) = (d.castSucc.1 : ℤ) + 1 := by simp
        rw [hsucc]
        omega⟩

@[simp]
theorem posProj_lowestPosPath {D : ℕ} {kStar : ℤ} (hk : kStar ≤ D)
    (d : Fin (D + 1)) :
    (lowestPosPath D kStar hk).posProj d = max 0 ((d.1 : ℤ) - ((D : ℤ) - kStar)) :=
  TrinomialWalk.walkEquivPosSeq_symm_posProj _ d

@[simp]
theorem posProj_highestPosPath {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar)
    (d : Fin (D + 1)) :
    (highestPosPath D kStar h0).posProj d = min (d.1 : ℤ) (kStar + (D : ℤ) - d.1) :=
  TrinomialWalk.walkEquivPosSeq_symm_posProj _ d

theorem lowestPosPath_mem {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    lowestPosPath D kStar hk ∈ PosWalksAt D kStar := by
  rw [mem_PosWalksAt]
  refine ⟨?_, fun d ↦ by simp⟩
  rw [← TrinomialWalk.posProj_last, posProj_lowestPosPath]
  simp only [Fin.val_last]
  omega

theorem highestPosPath_mem {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar) (hk : kStar ≤ D) :
    highestPosPath D kStar h0 ∈ PosWalksAt D kStar := by
  rw [mem_PosWalksAt]
  refine ⟨?_, fun d ↦ by simp only [posProj_highestPosPath]; omega⟩
  rw [← TrinomialWalk.posProj_last, posProj_highestPosPath]
  simp only [Fin.val_last]
  omega

/-- Parity characterization of `highestPosPath` matching the two branches of `E:highestpath`. -/
theorem highestPosPath_eq_cases {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar)
    (d : Fin (D + 1)) :
    (((D : ℤ) - kStar) % 2 = 0 ∧
        (highestPosPath D kStar h0).posProj d =
          if (d.1 : ℤ) ≤ ((D : ℤ) + kStar) / 2 then (d.1 : ℤ) else kStar + D - d.1) ∨
      (((D : ℤ) - kStar) % 2 = 1 ∧
        (highestPosPath D kStar h0).posProj d =
          if (d.1 : ℤ) ≤ ((D : ℤ) + kStar - 1) / 2 then (d.1 : ℤ) else kStar + D - d.1) := by
  rw [posProj_highestPosPath]
  rcases Int.emod_two_eq_zero_or_one ((D : ℤ) - kStar) with hpar | hpar
  · left
    refine ⟨hpar, ?_⟩
    split_ifs <;> omega
  · right
    refine ⟨hpar, ?_⟩
    split_ifs <;> omega

private theorem abs_posProj_sub_add_le {D : ℕ} (p : TrinomialWalk D) (a : ℕ) :
    ∀ m : ℕ, ∀ h : a + m ≤ D,
      |p.posProj ⟨a + m, Nat.lt_succ_of_le h⟩ - p.posProj ⟨a, by omega⟩| ≤ (m : ℤ)
  | 0, _ => by simp
  | m + 1, h => by
    have ih := abs_posProj_sub_add_le p a m (by omega)
    have hstep := p.posProj_step_abs_le ⟨a + m, by omega⟩
    have hstep' : |p.posProj ⟨a + m + 1, Nat.lt_succ_of_le h⟩ -
        p.posProj ⟨a + m, by omega⟩| ≤ 1 := by
      simpa using hstep
    have heq : p.posProj ⟨a + (m + 1), Nat.lt_succ_of_le h⟩ - p.posProj ⟨a, by omega⟩ =
        (p.posProj ⟨a + m + 1, Nat.lt_succ_of_le h⟩ - p.posProj ⟨a + m, by omega⟩) +
          (p.posProj ⟨a + m, by omega⟩ - p.posProj ⟨a, by omega⟩) := by
      rw [show (⟨a + (m + 1), Nat.lt_succ_of_le h⟩ : Fin (D + 1)) =
        ⟨a + m + 1, Nat.lt_succ_of_le h⟩ from Fin.ext (Nat.add_assoc a m 1).symm]
      ring
    rw [heq]
    calc
      |_ + _| ≤ |p.posProj ⟨a + m + 1, Nat.lt_succ_of_le h⟩ - p.posProj ⟨a + m, by omega⟩| +
          |p.posProj ⟨a + m, by omega⟩ - p.posProj ⟨a, by omega⟩| := abs_add_le _ _
      _ ≤ 1 + (m : ℤ) := add_le_add hstep' ih
      _ = ((m + 1 : ℕ) : ℤ) := by omega

/-- Discrete $1$-Lipschitz bound along any trinomial walk `p`. -/
theorem abs_posProj_sub_posProj_le {D : ℕ} (p : TrinomialWalk D) (a b : Fin (D + 1)) :
    |p.posProj b - p.posProj a| ≤ |(b.1 : ℤ) - (a.1 : ℤ)| := by
  rcases le_total a.1 b.1 with hab | hba
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hab
    have haD : a.1 + m ≤ D := by have := b.2; omega
    have hbound := abs_posProj_sub_add_le p a.1 m haD
    have hb : (⟨a.1 + m, Nat.lt_succ_of_le haD⟩ : Fin (D + 1)) = b := Fin.ext hm.symm
    have ha : (⟨a.1, by omega⟩ : Fin (D + 1)) = a := Fin.ext rfl
    rw [hb, ha] at hbound
    have hmZ : (b.1 : ℤ) = (a.1 : ℤ) + m := by exact_mod_cast hm
    have hle : (m : ℤ) ≤ |(b.1 : ℤ) - (a.1 : ℤ)| := by
      rw [hmZ, add_sub_cancel_left, abs_of_nonneg (Int.natCast_nonneg m)]
    exact hbound.trans hle
  · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hba
    have hbD : b.1 + m ≤ D := by have := a.2; omega
    have hbound := abs_posProj_sub_add_le p b.1 m hbD
    have ha : (⟨b.1 + m, Nat.lt_succ_of_le hbD⟩ : Fin (D + 1)) = a := Fin.ext hm.symm
    have hb : (⟨b.1, by omega⟩ : Fin (D + 1)) = b := Fin.ext rfl
    rw [ha, hb, abs_sub_comm] at hbound
    have hmZ : (a.1 : ℤ) = (b.1 : ℤ) + m := by exact_mod_cast hm
    have hle : (m : ℤ) ≤ |(b.1 : ℤ) - (a.1 : ℤ)| := by
      rw [hmZ, show (b.1 : ℤ) - ((b.1 : ℤ) + m) = -(m : ℤ) by ring, abs_neg,
        abs_of_nonneg (Int.natCast_nonneg m)]
    exact hbound.trans hle

theorem abs_endPos_sub_posProj_le {D : ℕ} (p : TrinomialWalk D) (d : Fin (D + 1)) :
    |p.endPos - p.posProj d| ≤ (D : ℤ) - (d.1 : ℤ) := by
  have h := abs_posProj_sub_posProj_le p d (Fin.last D)
  rw [TrinomialWalk.posProj_last, Fin.val_last] at h
  have hd : d.1 ≤ D := Nat.lt_succ_iff.mp d.2
  have hle : |(D : ℤ) - (d.1 : ℤ)| ≤ (D : ℤ) - (d.1 : ℤ) := by rw [abs_le]; omega
  exact h.trans hle

/-- Every nonnegative walk ending at `kStar` lies pointwise between `lowestPosSeq` and
`highestPosSeq`. -/
theorem posProj_lowest_le_and_le_highest {D : ℕ} {kStar : ℤ} {p : TrinomialWalk D}
    (hp : p ∈ PosWalksAt D kStar) (d : Fin (D + 1)) :
    lowestPosSeq D kStar d ≤ p.posProj d ∧ p.posProj d ≤ highestPosSeq D kStar d := by
  rw [mem_PosWalksAt] at hp
  have h0 : 0 ≤ p.posProj d := hp.2 d
  have hup := p.abs_posProj_le d
  have hrem := abs_endPos_sub_posProj_le p d
  rw [hp.1] at hrem
  rw [abs_le] at hup hrem
  refine ⟨?_, ?_⟩
  · unfold lowestPosSeq; omega
  · unfold highestPosSeq; omega

/-- `lowestPosPath D kStar hk` is the unique $\prec_{\mathrm{path}}$-minimum element of
`PosWalksAt D kStar`. -/
theorem lowestPosPath_pathPrec_of_ne {D : ℕ} {kStar : ℤ} (hk : kStar ≤ D)
    {p : TrinomialWalk D} (hp : p ∈ PosWalksAt D kStar)
    (hne : p ≠ lowestPosPath D kStar hk) :
    pathPrec (lowestPosPath D kStar hk) p := by
  rcases pathPrec_trichotomous (lowestPosPath D kStar hk) p with hlt | heq | hgt
  · exact hlt
  · exact absurd heq.symm hne
  · exfalso
    rw [pathPrec_iff] at hgt
    rcases hgt with ⟨d, _, hdlt⟩
    have hlow := (posProj_lowest_le_and_le_highest hp d).1
    rw [posProj_lowestPosPath] at hdlt
    dsimp only [lowestPosSeq] at hlow
    omega

/-- `highestPosPath D kStar h0` is the unique $\prec_{\mathrm{path}}$-maximum element of
`PosWalksAt D kStar`. -/
theorem pathPrec_highestPosPath_of_ne {D : ℕ} {kStar : ℤ} (h0 : 0 ≤ kStar)
    {p : TrinomialWalk D} (hp : p ∈ PosWalksAt D kStar)
    (hne : p ≠ highestPosPath D kStar h0) :
    pathPrec p (highestPosPath D kStar h0) := by
  rcases pathPrec_trichotomous p (highestPosPath D kStar h0) with hlt | heq | hgt
  · exact hlt
  · exact absurd heq hne
  · exfalso
    rw [pathPrec_iff] at hgt
    rcases hgt with ⟨d, _, hdlt⟩
    have hhigh := (posProj_lowest_le_and_le_highest hp d).2
    rw [posProj_highestPosPath] at hdlt
    dsimp only [highestPosSeq] at hhigh
    omega

end Papers.arxiv_2510_02727

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedangi Bengali, Nikolaj Tatti, Iiro
   Kumpulainen, Florian Adriaens, Nate Veldt, "The Densest SWAMP problem: subhypergraphs with
   arbitrary monotonic partial edge rewards", arXiv:2506.12998,
   https://arxiv.org/abs/2506.12998. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Reduction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 3-Regular Independent Set Instances and Degree-Padding Gadget

Defines explicit 3-regular graph independent-set instances (`CubicGraphInstance`), their
canonical polynomial-time encoding `encCubicGraphInstance`, the decision language
`CubicIndependentSet`, and the degree-padding gadget `padToCubic` turning any max-degree-3
simple graph into an equivalent 3-regular simple graph (`padToCubic_isCubic`,
`padToCubic_indep_iff`, `computableInPolyTime_padToCubic`).

## Main definitions

* `Papers.arxiv_2506_12998.CubicGraphInstance`: explicit graph independent-set instance.
* `Papers.arxiv_2506_12998.CubicGraphInstance.IsCubic`: simple 3-regular graph with `≥ 4` nodes.
* `Papers.arxiv_2506_12998.CubicIndependentSet`: decision language for 3-regular Independent Set.
* `Papers.arxiv_2506_12998.padToCubic`: 5-vertex `(K_4 - e) + p` degree-padding reduction.

## Main results

* `Papers.arxiv_2506_12998.CubicGraphInstance.IsCubic.two_mul_edges_eq`: `2 |E| = 3 |V|`.
* `Papers.arxiv_2506_12998.padToCubic_isCubic`, `padToCubic_indep_iff`: correctness of padding.
-/

public section

namespace Papers.arxiv_2506_12998

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### 3-regular graph instances and canonical encoding -/

/-- An explicit graph independent-set instance on vertex set `{0, ..., numVerts - 1}` with
undirected edges `(u, v)` (`u < v < numVerts`) and target independent-set size `target`. -/
@[ext]
structure CubicGraphInstance where
  /-- Number of vertices `n`. -/
  numVerts : ℕ
  /-- Undirected simple edge list `(u, v)` normalized with `u < v < numVerts`. -/
  edges : List (ℕ × ℕ)
  /-- Target independent set cardinality `t`. -/
  target : ℕ
  deriving DecidableEq, Repr

/-- Canonical polynomial-time encoding of `CubicGraphInstance` with unary vertex indices,
edge endpoints, and target size. -/
def encCubicGraphInstance : CubicGraphInstance ↪ List Bool where
  toFun inst :=
    encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary
      ((inst.numVerts, inst.edges), inst.target)
  inj' a b h := by
    have h' :=
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary).injective h
    have h1 := Prod.mk.inj h'
    have h2 := Prod.mk.inj h1.1
    cases a; cases b
    simp only at h1 h2
    rw [h2.1, h2.2, h1.2]

namespace CubicGraphInstance

private theorem computableInPolyTime_toTuple :
    ComputableInPolyTime
      (fun inst : CubicGraphInstance ↦ ((inst.numVerts, inst.edges), inst.target))
      encCubicGraphInstance
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary) :=
  ComputableInPolyTime.of_eq fun _ ↦ rfl

theorem computableInPolyTime_numVerts :
    ComputableInPolyTime numVerts encCubicGraphInstance encUnary :=
  computableInPolyTime_toTuple.fst'.fst'

theorem computableInPolyTime_edges :
    ComputableInPolyTime edges encCubicGraphInstance (encList (encPair encUnary encUnary)) :=
  computableInPolyTime_toTuple.fst'.snd'

theorem computableInPolyTime_target :
    ComputableInPolyTime target encCubicGraphInstance encUnary :=
  computableInPolyTime_toTuple.snd'

attribute [local irreducible] ComputableInPolyTime in
theorem computableInPolyTime_mk {α : Type} {encIn : α ↪ List Bool}
    {fn : α → ℕ} {fe : α → List (ℕ × ℕ)} {ft : α → ℕ}
    (hn : ComputableInPolyTime fn encIn encUnary)
    (he : ComputableInPolyTime fe encIn (encList (encPair encUnary encUnary)))
    (ht : ComputableInPolyTime ft encIn encUnary) :
    ComputableInPolyTime (fun a ↦ CubicGraphInstance.mk (fn a) (fe a) (ft a))
      encIn encCubicGraphInstance := by
  have h1 : ComputableInPolyTime (fun a ↦ (fn a, fe a)) encIn
      (encPair encUnary (encList (encPair encUnary encUnary))) := hn.pair he
  have h2 : ComputableInPolyTime (fun a ↦ ((fn a, fe a), ft a)) encIn
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary) := h1.pair ht
  have hinv : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ CubicGraphInstance.mk p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary)
      encCubicGraphInstance :=
    ComputableInPolyTime.of_eq fun _ ↦ rfl
  exact hinv.comp h2

/-- Degree of vertex `v` in an undirected edge list `edges`. -/
def edgeDegree (edges : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  (edges.filter fun e ↦ decide (e.1 = v ∨ e.2 = v)).length

theorem edgeDegree_eq (edges : List (ℕ × ℕ)) (v : ℕ) :
    edgeDegree edges v = (edges.filter fun e ↦ decide (e.1 = v ∨ e.2 = v)).length := by
  rfl

theorem edgeDegree_append (e₁ e₂ : List (ℕ × ℕ)) (v : ℕ) :
    edgeDegree (e₁ ++ e₂) v = edgeDegree e₁ v + edgeDegree e₂ v := by
  simp [edgeDegree, List.filter_append]

theorem edgeDegree_flatMap {α : Type*} (l : List α) (f : α → List (ℕ × ℕ)) (v : ℕ) :
    edgeDegree (l.flatMap f) v = (l.map fun a ↦ edgeDegree (f a) v).sum := by
  induction l with
  | nil => simp [edgeDegree]
  | cons a l ih =>
    simp only [List.flatMap_cons, edgeDegree_append, List.map_cons, List.sum_cons, ih]

/-- Validity predicate: simple 3-regular graph on `{0, ..., numVerts - 1}` with `4 ≤ numVerts`. -/
structure IsCubic (inst : CubicGraphInstance) : Prop where
  /-- At least 4 vertices (smallest simple 3-regular graph is `K_4`). -/
  four_le : 4 ≤ inst.numVerts
  /-- No duplicate edges. -/
  edges_nodup : inst.edges.Nodup
  /-- Every edge `(u, v)` satisfies `u < v < numVerts`. -/
  edges_valid : ∀ e ∈ inst.edges, e.1 < e.2 ∧ e.2 < inst.numVerts
  /-- Every vertex has exact degree 3. -/
  deg_three : ∀ v < inst.numVerts, edgeDegree inst.edges v = 3

/-- Handshaking identity for 3-regular graphs: `2 · |E| = 3 · |V|`. -/
theorem IsCubic.two_mul_edges_eq {inst : CubicGraphInstance} (h : inst.IsCubic) :
    2 * inst.edges.length = 3 * inst.numVerts := by
  have hsum : ∀ (l : List (ℕ × ℕ)), (∀ e ∈ l, e.1 < e.2 ∧ e.2 < inst.numVerts) →
      ∑ v ∈ Finset.range inst.numVerts, edgeDegree l v = 2 * l.length := by
    intro l hl
    induction l with
    | nil => simp [edgeDegree]
    | cons e l ih =>
      have he := hl e (by simp)
      have hl' := ih fun e' he' ↦ hl e' (by simp [he'])
      have hstep : ∀ v ∈ Finset.range inst.numVerts,
          edgeDegree (e :: l) v = (if e.1 = v ∨ e.2 = v then 1 else 0) + edgeDegree l v := by
        intro v _
        unfold edgeDegree
        by_cases hv : e.1 = v ∨ e.2 = v
        · simp [hv]; omega
        · simp [hv]
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, hl']
      have hpair : ∑ v ∈ Finset.range inst.numVerts,
          (if e.1 = v ∨ e.2 = v then 1 else 0) = 2 := by
        have hfilt : (Finset.range inst.numVerts).filter (fun v ↦ e.1 = v ∨ e.2 = v) =
            {e.1, e.2} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, rfl | rfl⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨by omega, Or.inl rfl⟩
            · exact ⟨he.2, Or.inr rfl⟩
        rw [← Finset.sum_filter, hfilt, Finset.sum_pair (by omega)]
      rw [hpair, List.length_cons]
      omega
  have hdeg : ∑ v ∈ Finset.range inst.numVerts, edgeDegree inst.edges v = 3 * inst.numVerts := by
    rw [Finset.sum_congr rfl fun v hv ↦ h.deg_three v (Finset.mem_range.mp hv), Finset.sum_const,
      Finset.card_range, smul_eq_mul, mul_comm]
  linarith [hsum inst.edges h.edges_valid]

/-- An independent set `I ⊆ {0, ..., numVerts - 1}` in `inst`. -/
def IsIndepSet (inst : CubicGraphInstance) (I : Finset ℕ) : Prop :=
  (∀ v ∈ I, v < inst.numVerts) ∧ ∀ e ∈ inst.edges, ¬ (e.1 ∈ I ∧ e.2 ∈ I)

theorem isIndepSet_iff {inst : CubicGraphInstance} {I : Finset ℕ} :
    inst.IsIndepSet I ↔
      (∀ v ∈ I, v < inst.numVerts) ∧ ∀ e ∈ inst.edges, ¬ (e.1 ∈ I ∧ e.2 ∈ I) := by
  rfl

end CubicGraphInstance

/-- The decision language of Maximum Independent Set on 3-regular graphs. -/
def CubicIndependentSet : Set CubicGraphInstance :=
  { inst | inst.IsCubic ∧ ∃ I : Finset ℕ, inst.IsIndepSet I ∧ inst.target ≤ I.card }

theorem mem_cubicIndependentSet_iff {inst : CubicGraphInstance} :
    inst ∈ CubicIndependentSet ↔
      inst.IsCubic ∧ ∃ I : Finset ℕ, inst.IsIndepSet I ∧ inst.target ≤ I.card :=
  Iff.rfl

/-! ### Degree-padding gadget `D = (K_4 - ab) + p` to exact 3-regularity -/

/-- Degree deficit `3 - deg(u)` of vertex `u` in edge list `E₀`. -/
def padDeficit (E₀ : List (ℕ × ℕ)) (u : ℕ) : ℕ :=
  3 - CubicGraphInstance.edgeDegree E₀ u

/-- Prefix sum of degree deficits over `{0, ..., u - 1}`. -/
def padOffset (E₀ : List (ℕ × ℕ)) (u : ℕ) : ℕ :=
  ((List.range u).map (padDeficit E₀)).sum

/-- The 8 edges of one copy of `(K_4 - ab) + p` attached to vertex `u` at base index `b`. -/
def gadgetEdges (u b : ℕ) : List (ℕ × ℕ) :=
  [(u, b), (b, b + 1), (b, b + 2), (b + 1, b + 3), (b + 1, b + 4),
   (b + 2, b + 3), (b + 2, b + 4), (b + 3, b + 4)]

/-- All gadget edges added to pad a max-degree-3 graph `(N₀, E₀)` to exact 3-regularity. -/
def padEdges (N₀ : ℕ) (E₀ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range N₀).flatMap fun u ↦
    (List.range (padDeficit E₀ u)).flatMap fun s ↦
      gadgetEdges u (N₀ + 5 * (padOffset E₀ u + s))

/-- Pad a max-degree-3 graph `(N₀, E₀)` with target `t₀` into an equivalent 3-regular graph. -/
def padToCubic (N₀ : ℕ) (E₀ : List (ℕ × ℕ)) (t₀ : ℕ) : CubicGraphInstance :=
  let P := padOffset E₀ N₀
  ⟨N₀ + 5 * P, E₀ ++ padEdges N₀ E₀, t₀ + 2 * P⟩

private theorem padOffset_succ (E₀ : List (ℕ × ℕ)) (u : ℕ) :
    padOffset E₀ (u + 1) = padOffset E₀ u + padDeficit E₀ u := by
  simp [padOffset, List.range_succ]

private theorem padOffset_mono (E₀ : List (ℕ × ℕ)) {u v : ℕ} (h : u ≤ v) :
    padOffset E₀ u ≤ padOffset E₀ v := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [padOffset_succ]; omega

private theorem padOffset_add_lt_of_lt {E₀ : List (ℕ × ℕ)} {u₁ u₂ s₁ : ℕ}
    (hu : u₁ < u₂) (hs : s₁ < padDeficit E₀ u₁) :
    padOffset E₀ u₁ + s₁ < padOffset E₀ u₂ := by
  have h1 : padOffset E₀ (u₁ + 1) ≤ padOffset E₀ u₂ := padOffset_mono E₀ hu
  rw [padOffset_succ] at h1
  omega

/-- Sum of a function over a nodup list supported at a single element. -/
theorem list_sum_map_eq_single {α : Type*} (l : List α) (hl : l.Nodup)
    (f : α → ℕ) {a₀ : α} (ha₀ : a₀ ∈ l) (hzero : ∀ a ∈ l, a ≠ a₀ → f a = 0) :
    (l.map f).sum = f a₀ := by
  induction l with
  | nil => simp at ha₀
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha₀ with rfl | hmem
    · have h0 : (l.map f).sum = 0 := by
        refine List.sum_eq_zero fun x hx ↦ ?_
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hzero y (List.mem_cons_of_mem _ hy) (fun h ↦ hl.1 (h ▸ hy))
      omega
    · have hfa : f a = 0 := hzero a (List.mem_cons_self ..) (fun h ↦ hl.1 (h ▸ hmem))
      rw [hfa, zero_add, ih hl.2 hmem (fun y hy hne ↦ hzero y (List.mem_cons_of_mem _ hy) hne)]

private theorem gadgetEdges_nodup {u b : ℕ} (hu : u < b) : (gadgetEdges u b).Nodup := by
  unfold gadgetEdges
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq,
    List.nodup_nil, and_true, not_or]
  repeat' constructor
  all_goals (intro h; omega)

private theorem edgeDegree_gadgetEdges_inner {u b rem : ℕ} (hu : u < b) (hrem : rem < 5) :
    CubicGraphInstance.edgeDegree (gadgetEdges u b) (b + rem) = 3 := by
  unfold CubicGraphInstance.edgeDegree gadgetEdges
  have hu0 : u ≠ b := by omega
  have hu1 : u ≠ b + 1 := by omega
  have hu2 : u ≠ b + 2 := by omega
  have hu3 : u ≠ b + 3 := by omega
  have hu4 : u ≠ b + 4 := by omega
  interval_cases rem <;> simp [hu0, hu1, hu2, hu3, hu4]

/-- Padding a simple max-degree-3 graph with `≥ 4` vertices produces a valid `IsCubic` graph. -/
theorem padToCubic_isCubic {N₀ : ℕ} {E₀ : List (ℕ × ℕ)} {t₀ : ℕ}
    (hN : 4 ≤ N₀) (hnodup : E₀.Nodup) (hvalid : ∀ e ∈ E₀, e.1 < e.2 ∧ e.2 < N₀)
    (hdeg : ∀ v < N₀, CubicGraphInstance.edgeDegree E₀ v ≤ 3) :
    (padToCubic N₀ E₀ t₀).IsCubic := by
  set P := padOffset E₀ N₀
  have hpad_valid : ∀ e ∈ padEdges N₀ E₀, e.1 < e.2 ∧ e.2 < N₀ + 5 * P ∧ N₀ ≤ e.2 := by
    intro e he
    unfold padEdges at he
    obtain ⟨u, hu, he1⟩ := List.mem_flatMap.mp he
    obtain ⟨s, hs, he2⟩ := List.mem_flatMap.mp he1
    rw [List.mem_range] at hu hs
    have hlt : padOffset E₀ u + s < P := padOffset_add_lt_of_lt hu hs
    unfold gadgetEdges at he2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he2
    rcases he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hpad_nodup : (padEdges N₀ E₀).Nodup := by
    rw [padEdges, List.nodup_flatMap]
    refine ⟨fun u hu ↦ ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun s _ ↦ gadgetEdges_nodup (by rw [List.mem_range] at hu; omega), ?_⟩
      refine List.Pairwise.imp_of_mem (fun {s₁ s₂} hs₁ hs₂ hne ↦ ?_) List.nodup_range
      rw [Function.onFun, List.disjoint_left]
      intro e he₁ he₂
      unfold gadgetEdges at he₁ he₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he₁ he₂
      rw [List.mem_range] at hu hs₁ hs₂
      rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases he₂ with h | h | h | h | h | h | h | h <;>
        simp only [Prod.mk.injEq] at h <;> omega
    · refine List.Pairwise.imp_of_mem (fun {u₁ u₂} hu₁ hu₂ hne ↦ ?_) List.nodup_range
      rw [Function.onFun, List.disjoint_left]
      intro e he₁ he₂
      obtain ⟨s₁, hs₁, hg₁⟩ := List.mem_flatMap.mp he₁
      obtain ⟨s₂, hs₂, hg₂⟩ := List.mem_flatMap.mp he₂
      rw [List.mem_range] at hu₁ hu₂ hs₁ hs₂
      have hgne : padOffset E₀ u₁ + s₁ ≠ padOffset E₀ u₂ + s₂ := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ne_of_lt (lt_of_lt_of_le (padOffset_add_lt_of_lt hlt hs₁) (Nat.le_add_right _ _))
        · exact ne_of_gt (lt_of_lt_of_le (padOffset_add_lt_of_lt hgt hs₂) (Nat.le_add_right _ _))
      unfold gadgetEdges at hg₁ hg₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg₁ hg₂
      rcases hg₁ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hg₂ with h | h | h | h | h | h | h | h <;>
        simp only [Prod.mk.injEq] at h <;> omega
  refine ⟨by dsimp [padToCubic]; omega, ?_, ?_, ?_⟩
  · dsimp [padToCubic]
    rw [List.nodup_append]
    refine ⟨hnodup, hpad_nodup, fun e₁ he₁ e₂ he₂ heq ↦ ?_⟩
    subst heq
    have h1 := (hvalid e₁ he₁).2
    have h2 := (hpad_valid e₁ he₂).2.2
    omega
  · intro e he
    dsimp [padToCubic] at he ⊢
    rcases List.mem_append.mp he with h1 | h2
    · exact ⟨(hvalid e h1).1, by have := (hvalid e h1).2; omega⟩
    · exact ⟨(hpad_valid e h2).1, (hpad_valid e h2).2.1⟩
  · intro v hv
    dsimp [padToCubic] at hv ⊢
    rw [CubicGraphInstance.edgeDegree_append]
    by_cases hv0 : v < N₀
    · have hpad_deg : CubicGraphInstance.edgeDegree (padEdges N₀ E₀) v = padDeficit E₀ v := by
        unfold padEdges
        rw [CubicGraphInstance.edgeDegree_flatMap]
        rw [list_sum_map_eq_single (List.range N₀) List.nodup_range _ (List.mem_range.mpr hv0)]
        · rw [CubicGraphInstance.edgeDegree_flatMap]
          have h1 : ∀ s ∈ List.range (padDeficit E₀ v),
              CubicGraphInstance.edgeDegree (gadgetEdges v (N₀ + 5 * (padOffset E₀ v + s))) v =
                1 := by
            intro s _
            unfold CubicGraphInstance.edgeDegree gadgetEdges
            have hne : ∀ t : ℕ, N₀ + 5 * (padOffset E₀ v + s) + t ≠ v := by omega
            have hne0 : N₀ + 5 * (padOffset E₀ v + s) ≠ v := by omega
            simp [hne, hne0]
          rw [List.map_congr_left h1]
          simp
        · intro u _ hne
          rw [CubicGraphInstance.edgeDegree_flatMap]
          refine List.sum_eq_zero fun x hx ↦ ?_
          obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
          unfold CubicGraphInstance.edgeDegree gadgetEdges
          have hb : ∀ t : ℕ, N₀ + 5 * (padOffset E₀ u + s) + t ≠ v := by omega
          have hb0 : N₀ + 5 * (padOffset E₀ u + s) ≠ v := by omega
          simp [hne, hb, hb0]
      rw [hpad_deg]
      have hd := hdeg v hv0
      unfold padDeficit; omega
    · have hE0_deg : CubicGraphInstance.edgeDegree E₀ v = 0 := by
        unfold CubicGraphInstance.edgeDegree
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro e he
        have := hvalid e he
        simp; omega
      rw [hE0_deg, zero_add]
      set g := (v - N₀) / 5
      set rem := (v - N₀) % 5
      have hg_lt : g < P := by omega
      have hv_eq : v = N₀ + 5 * g + rem := by omega
      have hrem_lt : rem < 5 := Nat.mod_lt _ (by omega)
      have hex_us : ∀ n, ∀ g' < padOffset E₀ n,
          ∃ u < n, ∃ s < padDeficit E₀ u, padOffset E₀ u + s = g' := by
        intro n
        induction n with
        | zero => intro g' hg'; simp [padOffset] at hg'
        | succ n ih =>
          intro g' hg'
          rw [padOffset_succ] at hg'
          by_cases hlt : g' < padOffset E₀ n
          · obtain ⟨u, hu, s, hs, heq⟩ := ih g' hlt
            exact ⟨u, by omega, s, hs, heq⟩
          · exact ⟨n, by omega, g' - padOffset E₀ n, by omega, by omega⟩
      obtain ⟨u₀, hu₀, s₀, hs₀, hgus⟩ := hex_us N₀ g hg_lt
      unfold padEdges
      rw [CubicGraphInstance.edgeDegree_flatMap,
        list_sum_map_eq_single (List.range N₀) List.nodup_range _ (List.mem_range.mpr hu₀)]
      · rw [CubicGraphInstance.edgeDegree_flatMap,
          list_sum_map_eq_single (List.range (padDeficit E₀ u₀)) List.nodup_range _
            (List.mem_range.mpr hs₀)]
        · rw [hgus, hv_eq]
          exact edgeDegree_gadgetEdges_inner (by omega) hrem_lt
        · intro s _ hne
          unfold CubicGraphInstance.edgeDegree gadgetEdges
          have hne_g : padOffset E₀ u₀ + s ≠ g := by omega
          have hu_ne : u₀ ≠ v := by omega
          have hb : ∀ t < 5, N₀ + 5 * (padOffset E₀ u₀ + s) + t ≠ v := by intro t ht; omega
          have hb0 : N₀ + 5 * (padOffset E₀ u₀ + s) ≠ v := by omega
          simp [hu_ne, hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega)]
      · intro u hu hne
        rw [CubicGraphInstance.edgeDegree_flatMap]
        refine List.sum_eq_zero fun x hx ↦ ?_
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
        rw [List.mem_range] at hu hs
        have hne_g : padOffset E₀ u + s ≠ g := by
          rw [← hgus]
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ne_of_lt (lt_of_lt_of_le (padOffset_add_lt_of_lt hlt hs) (Nat.le_add_right _ _))
          · exact ne_of_gt (lt_of_lt_of_le (padOffset_add_lt_of_lt hgt hs₀) (Nat.le_add_right _ _))
        unfold CubicGraphInstance.edgeDegree gadgetEdges
        have hu_ne : u ≠ v := by omega
        have hb : ∀ t < 5, N₀ + 5 * (padOffset E₀ u + s) + t ≠ v := by intro t ht; omega
        have hb0 : N₀ + 5 * (padOffset E₀ u + s) ≠ v := by omega
        simp [hu_ne, hb0, hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega)]

/-- Exact independent-set equivalence under `padToCubic`. -/
theorem padToCubic_indep_iff {N₀ : ℕ} {E₀ : List (ℕ × ℕ)} {t₀ : ℕ}
    (hvalid : ∀ e ∈ E₀, e.1 < e.2 ∧ e.2 < N₀) :
    (∃ I : Finset ℕ, (padToCubic N₀ E₀ t₀).IsIndepSet I ∧ (padToCubic N₀ E₀ t₀).target ≤ I.card) ↔
      ∃ I₀ : Finset ℕ, (∀ v ∈ I₀, v < N₀) ∧ (∀ e ∈ E₀, ¬ (e.1 ∈ I₀ ∧ e.2 ∈ I₀)) ∧
        t₀ ≤ I₀.card := by
  set P := padOffset E₀ N₀
  constructor
  · rintro ⟨I, ⟨hIv, hIe⟩, hcard⟩
    refine ⟨I.filter (· < N₀), fun v hv ↦ (Finset.mem_filter.mp hv).2,
      fun e he ⟨h1, h2⟩ ↦ hIe e (List.mem_append_left _ he)
        ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h2).1⟩, ?_⟩
    have hex_us : ∀ g < P, ∃ u < N₀, ∃ s < padDeficit E₀ u, padOffset E₀ u + s = g := by
      have aux : ∀ n, ∀ g' < padOffset E₀ n,
          ∃ u < n, ∃ s < padDeficit E₀ u, padOffset E₀ u + s = g' := by
        intro n
        induction n with
        | zero => intro g' hg'; simp [padOffset] at hg'
        | succ n ih =>
          intro g' hg'; rw [padOffset_succ] at hg'
          by_cases hlt : g' < padOffset E₀ n
          · obtain ⟨u, hu, s, hs, heq⟩ := ih g' hlt; exact ⟨u, by omega, s, hs, heq⟩
          · exact ⟨n, by omega, g' - padOffset E₀ n, by omega, by omega⟩
      exact aux N₀
    have hgad_le : ∀ g < P,
        (I.filter fun v ↦ N₀ + 5 * g ≤ v ∧ v < N₀ + 5 * g + 5).card ≤ 2 := by
      intro g hg
      obtain ⟨u, hu, s, hs, hgus⟩ := hex_us g hg
      set b := N₀ + 5 * g
      have hmem_gad : ∀ e ∈ gadgetEdges u b, e ∈ (padToCubic N₀ E₀ t₀).edges := by
        intro e he
        refine List.mem_append_right _ ?_
        unfold padEdges
        refine List.mem_flatMap.mpr ⟨u, List.mem_range.mpr hu, List.mem_flatMap.mpr ⟨s,
          List.mem_range.mpr hs, by rwa [hgus]⟩⟩
      have hpa : ¬ (b ∈ I ∧ b + 1 ∈ I) :=
        hIe (b, b + 1) (hmem_gad _ (by simp [gadgetEdges]))
      have hbc : ¬ (b + 2 ∈ I ∧ b + 3 ∈ I) :=
        hIe (b + 2, b + 3) (hmem_gad _ (by simp [gadgetEdges]))
      have hbd : ¬ (b + 2 ∈ I ∧ b + 4 ∈ I) :=
        hIe (b + 2, b + 4) (hmem_gad _ (by simp [gadgetEdges]))
      have hcd : ¬ (b + 3 ∈ I ∧ b + 4 ∈ I) :=
        hIe (b + 3, b + 4) (hmem_gad _ (by simp [gadgetEdges]))
      have hsub : (I.filter fun v ↦ b ≤ v ∧ v < b + 5) ⊆
          (I.filter fun v ↦ v = b ∨ v = b + 1) ∪
          (I.filter fun v ↦ v = b + 2 ∨ v = b + 3 ∨ v = b + 4) := by
        intro v hv
        rw [Finset.mem_filter] at hv
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases h1 : v = b ∨ v = b + 1
        · exact Or.inl ⟨hv.1, h1⟩
        · exact Or.inr ⟨hv.1, by omega⟩
      have hc1 : (I.filter fun v ↦ v = b ∨ v = b + 1).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        rw [Finset.mem_filter] at hx hy
        rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
        · rfl
        · exact False.elim (hpa ⟨hx.1, hy.1⟩)
        · exact False.elim (hpa ⟨hy.1, hx.1⟩)
        · rfl
      have hc2 : (I.filter fun v ↦ v = b + 2 ∨ v = b + 3 ∨ v = b + 4).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro x hx y hy
        rw [Finset.mem_filter] at hx hy
        rcases hx.2 with rfl | rfl | rfl <;> rcases hy.2 with rfl | rfl | rfl
        · rfl
        · exact False.elim (hbc ⟨hx.1, hy.1⟩)
        · exact False.elim (hbd ⟨hx.1, hy.1⟩)
        · exact False.elim (hbc ⟨hy.1, hx.1⟩)
        · rfl
        · exact False.elim (hcd ⟨hx.1, hy.1⟩)
        · exact False.elim (hbd ⟨hy.1, hx.1⟩)
        · exact False.elim (hcd ⟨hy.1, hx.1⟩)
        · rfl
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    have hcov : I ⊆ I.filter (· < N₀) ∪
        (Finset.range P).biUnion fun g ↦ I.filter fun v ↦ N₀ + 5 * g ≤ v ∧ v < N₀ + 5 * g + 5 := by
      intro v hv
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_biUnion]
      by_cases hv0 : v < N₀
      · exact Or.inl ⟨hv, hv0⟩
      · right
        have hvn : v < N₀ + 5 * P := hIv v hv
        refine ⟨(v - N₀) / 5, Finset.mem_range.mpr (by omega),
          Finset.mem_filter.mpr ⟨hv, by omega, by omega⟩⟩
    have htot : I.card ≤ (I.filter (· < N₀)).card + 2 * P := by
      calc I.card ≤ (I.filter (· < N₀) ∪ (Finset.range P).biUnion
              fun g ↦ I.filter fun v ↦ N₀ + 5 * g ≤ v ∧ v < N₀ + 5 * g + 5).card :=
            Finset.card_le_card hcov
        _ ≤ (I.filter (· < N₀)).card +
            ((Finset.range P).biUnion
              fun g ↦ I.filter fun v ↦ N₀ + 5 * g ≤ v ∧ v < N₀ + 5 * g + 5).card :=
            Finset.card_union_le _ _
        _ ≤ (I.filter (· < N₀)).card +
            ∑ g ∈ Finset.range P,
              (I.filter fun v ↦ N₀ + 5 * g ≤ v ∧ v < N₀ + 5 * g + 5).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ (I.filter (· < N₀)).card + ∑ _g ∈ Finset.range P, 2 :=
            Nat.add_le_add_left (Finset.sum_le_sum fun g hg ↦ hgad_le g (Finset.mem_range.mp hg)) _
        _ = (I.filter (· < N₀)).card + 2 * P := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
    dsimp [padToCubic] at hcard
    omega
  · rintro ⟨I₀, hI₀v, hI₀e, hcard⟩
    let Gset : Finset ℕ :=
      (Finset.range P).biUnion fun g ↦ {N₀ + 5 * g + 1, N₀ + 5 * g + 2}
    refine ⟨I₀ ∪ Gset, ⟨?_, ?_⟩, ?_⟩
    · intro v hv
      dsimp [padToCubic]
      rcases Finset.mem_union.mp hv with h1 | h2
      · have := hI₀v v h1; omega
      · obtain ⟨g, hg, hvg⟩ := Finset.mem_biUnion.mp h2
        rw [Finset.mem_range] at hg
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvg
        rcases hvg with rfl | rfl <;> omega
    · intro e he ⟨h1, h2⟩
      dsimp [padToCubic] at he
      rcases List.mem_append.mp he with he₀ | he_pad
      · have hv1 := (hvalid e he₀).1
        have hv2 := (hvalid e he₀).2
        have hnotG : ∀ x < N₀, x ∉ Gset := by
          intro x hx hmem
          obtain ⟨g, _, hxg⟩ := Finset.mem_biUnion.mp hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxg
          rcases hxg with rfl | rfl <;> omega
        exact hI₀e e he₀ ⟨(Finset.mem_union.mp h1).resolve_right (hnotG _ (by omega)),
          (Finset.mem_union.mp h2).resolve_right (hnotG _ hv2)⟩
      · unfold padEdges at he_pad
        obtain ⟨u, hu, he1⟩ := List.mem_flatMap.mp he_pad
        obtain ⟨s, hs, he2⟩ := List.mem_flatMap.mp he1
        rw [List.mem_range] at hu hs
        set g := padOffset E₀ u + s
        set b := N₀ + 5 * g
        have hnotI₀ : ∀ x ≥ N₀, x ∉ I₀ := fun x hx hm ↦ by have := hI₀v x hm; omega
        have hmod : ∀ x ∈ Gset, (x - N₀) % 5 = 1 ∨ (x - N₀) % 5 = 2 := by
          intro x hx
          obtain ⟨g', _, hxg⟩ := Finset.mem_biUnion.mp hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxg
          rcases hxg with rfl | rfl <;> omega
        unfold gadgetEdges at he2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he2
        rcases he2 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · have := hmod b ((Finset.mem_union.mp h2).resolve_left (hnotI₀ b (by omega))); omega
        · have := hmod b ((Finset.mem_union.mp h1).resolve_left (hnotI₀ b (by omega))); omega
        · have := hmod b ((Finset.mem_union.mp h1).resolve_left (hnotI₀ b (by omega))); omega
        · have := hmod (b + 3) ((Finset.mem_union.mp h2).resolve_left (hnotI₀ _ (by omega))); omega
        · have := hmod (b + 4) ((Finset.mem_union.mp h2).resolve_left (hnotI₀ _ (by omega))); omega
        · have := hmod (b + 3) ((Finset.mem_union.mp h2).resolve_left (hnotI₀ _ (by omega))); omega
        · have := hmod (b + 4) ((Finset.mem_union.mp h2).resolve_left (hnotI₀ _ (by omega))); omega
        · have := hmod (b + 3) ((Finset.mem_union.mp h1).resolve_left (hnotI₀ _ (by omega))); omega
    · have hdisj : Disjoint I₀ Gset := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        have hlt := hI₀v v hv1
        obtain ⟨g, _, hvg⟩ := Finset.mem_biUnion.mp hv2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvg
        rcases hvg with rfl | rfl <;> omega
      have hGcard : Gset.card = 2 * P := by
        rw [Finset.card_biUnion]
        · have h2 : ∀ g ∈ Finset.range P,
              ({N₀ + 5 * g + 1, N₀ + 5 * g + 2} : Finset ℕ).card = 2 :=
            fun g _ ↦ Finset.card_pair (by omega)
          rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
        · intro g₁ _ g₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx₁ hx₂
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
          rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> omega
      rw [Finset.card_union_of_disjoint hdisj, hGcard]
      dsimp [padToCubic]
      omega

attribute [local irreducible] ComputableInPolyTime in
theorem computableInPolyTime_padToCubic :
    ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ padToCubic p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary (encList (encPair encUnary encUnary))) encUnary)
      encCubicGraphInstance := by
  unfold padToCubic
  set encE := encList (encPair encUnary encUnary)
  set encIn := encPair (encPair encUnary encE) encUnary
  have hN₀ : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.1.1) encIn encUnary :=
    ComputableInPolyTime.id'.fst'.fst'
  have hE₀ : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.1.2) encIn encE :=
    ComputableInPolyTime.id'.fst'.snd'
  have ht₀ : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.2) encIn encUnary :=
    ComputableInPolyTime.id'.snd'
  have hdeg : ComputableInPolyTime
      (fun q : List (ℕ × ℕ) × ℕ ↦ CubicGraphInstance.edgeDegree q.1 q.2)
      (encPair encE encUnary) encUnary := by
    unfold CubicGraphInstance.edgeDegree
    have hpred : ComputableInPolyTime
        (fun r : ℕ × (ℕ × ℕ) ↦ decide (r.2.1 = r.1 ∨ r.2.2 = r.1))
        (encPair encUnary (encPair encUnary encUnary)) encBool := by
      have hf1 : ComputableInPolyTime (fun r : ℕ × (ℕ × ℕ) ↦ r.1)
          (encPair encUnary (encPair encUnary encUnary)) encUnary :=
        ComputableInPolyTime.id'.fst'
      have hf21 : ComputableInPolyTime (fun r : ℕ × (ℕ × ℕ) ↦ r.2.1)
          (encPair encUnary (encPair encUnary encUnary)) encUnary :=
        ComputableInPolyTime.id'.snd'.fst'
      have hf22 : ComputableInPolyTime (fun r : ℕ × (ℕ × ℕ) ↦ r.2.2)
          (encPair encUnary (encPair encUnary encUnary)) encUnary :=
        ComputableInPolyTime.id'.snd'.snd'
      have h1 := ComputableInPolyTime.decide_eq' hf21 hf1
      have h2 := ComputableInPolyTime.decide_eq' hf22 hf1
      have h := ComputableInPolyTime.bool_or.comp (h1.pair h2)
      convert h using 1; funext r; simp
    exact (ComputableInPolyTime.length_list (encPair encUnary encUnary)).comp
      (ComputableInPolyTime.filterWith hpred ComputableInPolyTime.id'.snd'
        ComputableInPolyTime.id'.fst')
  have hdefic : ComputableInPolyTime
      (fun q : List (ℕ × ℕ) × ℕ ↦ padDeficit q.1 q.2)
      (encPair encE encUnary) encUnary :=
    ComputableInPolyTime.unary_sub' (ComputableInPolyTime.const 3) hdeg
  have hoff : ComputableInPolyTime
      (fun q : List (ℕ × ℕ) × ℕ ↦ padOffset q.1 q.2)
      (encPair encE encUnary) encUnary := by
    unfold padOffset
    have hmap := ComputableInPolyTime.mapWith hdefic ComputableInPolyTime.id'.fst'
      (ComputableInPolyTime.range.comp ComputableInPolyTime.id'.snd')
    have hsum : ComputableInPolyTime List.sum (encList encUnary) encUnary := by
      have hconst : ComputableInPolyTime (fun _ : List ℕ ↦ true) (encList encUnary) encBool :=
        ComputableInPolyTime.const true
      have hsnd : ComputableInPolyTime (fun p : Bool × ℕ ↦ p.2) (encPair encBool encUnary)
          encUnary := ComputableInPolyTime.id'.snd'
      have hfm : ComputableInPolyTime (fun l : List ℕ ↦ l.flatMap List.range)
          (encList encUnary) (encList encUnary) :=
        ComputableInPolyTime.flatMapWith
          (ComputableInPolyTime.range.comp hsnd) hconst ComputableInPolyTime.id'
      have hlen := (ComputableInPolyTime.length_list encUnary).comp hfm
      convert hlen using 1
      funext l
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [Function.comp_apply, List.sum_cons, List.flatMap_cons, List.length_append,
          List.length_range]
        exact congrArg (a + ·) ih
    exact hsum.comp hmap
  have hP : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ padOffset p.1.2 p.1.1) encIn encUnary :=
    hoff.comp (hE₀.pair hN₀)
  have hN' : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.1.1 + 5 * padOffset p.1.2 p.1.1) encIn encUnary :=
    ComputableInPolyTime.unary_add' hN₀
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 5) hP)
  have ht' : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ p.2 + 2 * padOffset p.1.2 p.1.1) encIn encUnary :=
    ComputableInPolyTime.unary_add' ht₀
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hP)
  have hgad : ComputableInPolyTime
      (fun q : ℕ × ℕ ↦ gadgetEdges q.1 q.2)
      (encPair encUnary encUnary) encE := by
    unfold gadgetEdges
    have hc := ComputableInPolyTime.cons (encPair encUnary encUnary)
    have hb : ComputableInPolyTime (fun q : ℕ × ℕ ↦ q.2) (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.id'.snd'
    have hu : ComputableInPolyTime (fun q : ℕ × ℕ ↦ q.1) (encPair encUnary encUnary) encUnary :=
      ComputableInPolyTime.id'.fst'
    have addC : ∀ c : ℕ, ComputableInPolyTime (fun q : ℕ × ℕ ↦ q.2 + c)
        (encPair encUnary encUnary) encUnary := fun c ↦
      ComputableInPolyTime.unary_add' hb (ComputableInPolyTime.const c)
    have hnil : ComputableInPolyTime (fun _ : ℕ × ℕ ↦ ([] : List (ℕ × ℕ)))
        (encPair encUnary encUnary) encE := ComputableInPolyTime.const []
    have consE : ∀ {f g : ℕ × ℕ → ℕ} {l : ℕ × ℕ → List (ℕ × ℕ)},
        ComputableInPolyTime f (encPair encUnary encUnary) encUnary →
        ComputableInPolyTime g (encPair encUnary encUnary) encUnary →
        ComputableInPolyTime l (encPair encUnary encUnary) encE →
        ComputableInPolyTime (fun q ↦ (f q, g q) :: l q) (encPair encUnary encUnary) encE :=
      fun {f g _} hf hg hl ↦
        have hfg : ComputableInPolyTime (fun q ↦ (f q, g q)) (encPair encUnary encUnary)
            (encPair encUnary encUnary) := hf.pair hg
        hc.comp (hfg.pair hl)
    have e8 := consE (addC 3) (addC 4) hnil
    have e7 := consE (addC 2) (addC 4) e8
    have e6 := consE (addC 2) (addC 3) e7
    have e5 := consE (addC 1) (addC 4) e6
    have e4 := consE (addC 1) (addC 3) e5
    have e3 := consE hb (addC 2) e4
    have e2 := consE hb (addC 1) e3
    exact consE hu hb e2
  have hpad : ComputableInPolyTime
      (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ padEdges p.1.1 p.1.2) encIn encE := by
    unfold padEdges
    have hinner : ComputableInPolyTime
        (fun q : (ℕ × List (ℕ × ℕ)) × ℕ ↦
          (List.range (padDeficit q.1.2 q.2)).flatMap fun s ↦
            gadgetEdges q.2 (q.1.1 + 5 * (padOffset q.1.2 q.2 + s)))
        (encPair (encPair encUnary encE) encUnary) encE := by
      set encQ := encPair (encPair encUnary encE) encUnary
      have hqE : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × ℕ ↦ q.1.2) encQ encE :=
        ComputableInPolyTime.id'.fst'.snd'
      have hqu : ComputableInPolyTime (fun q : (ℕ × List (ℕ × ℕ)) × ℕ ↦ q.2) encQ encUnary :=
        ComputableInPolyTime.id'.snd'
      have hrange_s := ComputableInPolyTime.range.comp (hdefic.comp (hqE.pair hqu))
      have hfn_s : ComputableInPolyTime
          (fun r : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦
            gadgetEdges r.1.2 (r.1.1.1 + 5 * (padOffset r.1.1.2 r.1.2 + r.2)))
          (encPair encQ encUnary) encE := by
        set encR := encPair encQ encUnary
        have hrN : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ r.1.1.1)
            encR encUnary := ComputableInPolyTime.id'.fst'.fst'.fst'
        have hrE : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ r.1.1.2)
            encR encE := ComputableInPolyTime.id'.fst'.fst'.snd'
        have hru : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ r.1.2)
            encR encUnary := ComputableInPolyTime.id'.fst'.snd'
        have hrs : ComputableInPolyTime (fun r : ((ℕ × List (ℕ × ℕ)) × ℕ) × ℕ ↦ r.2)
            encR encUnary := ComputableInPolyTime.id'.snd'
        have hoff_r := hoff.comp (hrE.pair hru)
        have hb_r := ComputableInPolyTime.unary_add' hrN
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 5)
            (ComputableInPolyTime.unary_add' hoff_r hrs))
        exact hgad.comp (hru.pair hb_r)
      exact ComputableInPolyTime.flatMapWith hfn_s ComputableInPolyTime.id' hrange_s
    have hNE : ComputableInPolyTime (fun p : (ℕ × List (ℕ × ℕ)) × ℕ ↦ (p.1.1, p.1.2))
        encIn (encPair encUnary encE) := hN₀.pair hE₀
    exact ComputableInPolyTime.flatMapWith hinner hNE
      (ComputableInPolyTime.range.comp hN₀)
  have hE' := (ComputableInPolyTime.listAppend (encPair encUnary encUnary)).comp (hE₀.pair hpad)
  exact CubicGraphInstance.computableInPolyTime_mk hN' hE' ht'

end Papers.arxiv_2506_12998

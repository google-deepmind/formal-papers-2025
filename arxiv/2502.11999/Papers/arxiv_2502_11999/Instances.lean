module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Cassis, Andreas Karrenbauer,
   André Nusser, Paolo Luigi Rinaldi, "Algorithm Engineering of SSSP With Negative Edge
   Weights", arXiv:2502.11999, https://arxiv.org/abs/2502.11999. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11999.Johnson
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Benchmark Instance Constructions and Restrictedness Properties (Appendices A & B)

Formalization of the mathematical constructions and correctness claims in Appendix A (`Instances`,
`main.tex:714-773`) and Appendix B (`BAD Instances`, `main.tex:785-1004`) of *Algorithm
Engineering of SSSP With Negative Edge Weights* (`arXiv:2502.11999`).

## Main results

* `Papers.arxiv_2502_11999.augmentDAG_hasMinCycleMeanGeOne`, `augmentDAG_isRestricted`:
  augmenting any DAG with uniform weight `W ≥ |P| + 1 - w(P)` over all DAG paths `P` ensures
  minimum cycle mean `≥ 1` (`main.tex:725-730`).
* `Papers.arxiv_2502_11999.randomRestricted_isRestricted`: the `RANDOM RESTRICTED` generation
  procedure produces a restricted graph (`main.tex:756-766`).
* `Papers.arxiv_2502_11999.usaShifted_edge_bounds`, `usaShifted_one_isRestricted`: the `USA`
  potential-shift procedure yields edge weights `≥ -W` (and in `[-W, W]` on shortest-path tree
  edges), producing restricted graphs for `W = 1` (`main.tex:767-773`).
* `Papers.arxiv_2502_11999.badBFCT`, `badGOR`, `badRD`, `badRDRestricted`, `badRDB`,
  `badRDBRestricted`, `badDFS`: exact constructions, edge counts, acyclicity (DAG), and
  restrictedness characterizations for all five `BAD` families (`main.tex:737-741, 792-1004`).
-/

public section

namespace Papers.arxiv_2502_11999

open Cslib.Algorithms.Lean.BellmanFord Cslib.Algorithms.Lean.DFS

variable {V : Type*}

/-! ### General acyclicity and DAG-restrictedness helpers -/

/-- A graph admitting a strictly increasing vertex rank along every edge is acyclic (a DAG). -/
theorem acyclic_of_rank {adj : V → List (V × ℤ)} (rank : V → ℕ)
    (hrank : ∀ u v w, (v, w) ∈ adj u → rank u < rank v) :
    Relation.Acyclic (Edge (unweightedAdj adj)) := by
  have htrans : ∀ a b, Relation.TransGen (Edge (unweightedAdj adj)) a b → rank a < rank b := by
    intro a b hab
    induction hab with
    | single h =>
      obtain ⟨w, hw⟩ := edge_unweightedAdj_iff.1 h
      exact hrank _ _ w hw
    | tail _ hbc ih =>
      obtain ⟨w, hw⟩ := edge_unweightedAdj_iff.1 hbc
      exact ih.trans (hrank _ _ w hw)
  exact ⟨fun u hu => lt_irrefl _ (htrans u u hu)⟩

/-- Any walk of positive length induces strict reachability (`TransGen`). -/
private theorem walk_pos_toTransGen {adj : V → List (V × ℤ)} {a b : V} (p : Walk adj a b)
    (hpos : 0 < p.length) : Relation.TransGen (Edge (unweightedAdj adj)) a b := by
  induction p using Walk.induction with
  | nil => simp at hpos
  | @snoc x y w q h ih =>
    have hstep : Edge (unweightedAdj adj) x y := edge_unweightedAdj_iff.2 ⟨w, h⟩
    by_cases hq0 : q.length = 0
    · have haeq : a = x := by
        have hsup := Walk.length_support q
        have hstart := Walk.start_mem_support q
        have hdrop := Walk.dropLast_support_append q
        rw [hq0] at hsup
        cases hq : q.support with
        | nil => simp [hq] at hsup
        | cons u rest =>
          rw [hq] at hsup hstart hdrop
          have hrest : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hsup)
          subst hrest
          simp only [List.mem_singleton] at hstart
          simp only [List.dropLast_singleton, List.nil_append, List.cons.injEq, and_true] at hdrop
          exact hstart.trans hdrop.symm
      subst haeq
      exact Relation.TransGen.single hstep
    · exact (ih (Nat.pos_of_ne_zero hq0)).tail hstep

/-- Any walk of length `0` has weight `0`. -/
private theorem walkWeight_eq_zero_of_length_zero {adj : V → List (V × ℤ)} {a b : V}
    (p : Walk adj a b) (h0 : p.length = 0) : walkWeight p = 0 := by
  induction p using Walk.induction with
  | nil => simp
  | snoc _ _ _ => simp at h0

/-- Every acyclic graph (DAG) vacuously has minimum cycle mean at least `1`. -/
theorem hasMinCycleMeanGeOne_of_acyclic {adj : V → List (V × ℤ)}
    (hacyc : Relation.Acyclic (Edge (unweightedAdj adj))) :
    HasMinCycleMeanGeOne adj := by
  rw [hasMinCycleMeanGeOne_iff]
  intro u c hc
  obtain ⟨hpos, _⟩ := isSimpleCycle_iff.1 hc
  exact absurd (walk_pos_toTransGen c hpos) (hacyc.irrefl u)

/-- Every acyclic graph whose edge weights are at least `-1` is restricted. -/
theorem isRestricted_of_acyclic {adj : V → List (V × ℤ)}
    (hacyc : Relation.Acyclic (Edge (unweightedAdj adj)))
    (hw : ∀ u v w, (v, w) ∈ adj u → -1 ≤ w) : IsRestricted adj :=
  isRestricted_iff.2 ⟨hw, hasMinCycleMeanGeOne_of_acyclic hacyc⟩

/-! ### Appendix A.1: Augmented `BAD` instances (`main.tex:718-742`) -/

/-- Augment a directed weighted graph `adj₀` with new edges `augEdges` of uniform weight `W`
(`main.tex:722-730`). -/
@[expose] def augmentDAG (adj₀ : V → List (V × ℤ)) (augEdges : V → List V) (W : ℤ) :
    V → List (V × ℤ) :=
  fun u => adj₀ u ++ (augEdges u).map fun v => (v, W)

theorem mem_augmentDAG_iff {adj₀ : V → List (V × ℤ)} {augEdges : V → List V} {W : ℤ}
    {u v : V} {w : ℤ} :
    (v, w) ∈ augmentDAG adj₀ augEdges W u ↔ (v, w) ∈ adj₀ u ∨ (v ∈ augEdges u ∧ w = W) := by
  simp only [augmentDAG, List.mem_append, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro (h | ⟨x, hx, rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hx, rfl⟩
  · rintro (h | ⟨hv, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨v, hv, rfl, rfl⟩

/-- Decomposition invariant for walks in `augmentDAG adj₀ augEdges W`. -/
private theorem augmentDAG_walk_decomp {adj₀ : V → List (V × ℤ)} {augEdges : V → List V} {W : ℤ}
    (hW : ∀ (a b : V) (p : Walk adj₀ a b), (p.length : ℤ) + 1 - walkWeight p ≤ W) :
    ∀ {a b : V} (p : Walk (augmentDAG adj₀ augEdges W) a b),
      (∃ q : Walk adj₀ a b, q.length = p.length ∧ walkWeight q = walkWeight p) ∨
      (∃ (x y : V) (q₁ : Walk adj₀ a x) (q₂ : Walk adj₀ y b),
        (p.length : ℤ) + W + walkWeight q₁ + walkWeight q₂ ≤
          walkWeight p + (q₁.length : ℤ) + (q₂.length : ℤ) + 1) := by
  intro a b p
  induction p using Walk.induction with
  | nil => exact Or.inl ⟨.nil, rfl, by simp⟩
  | @snoc b c w q h ih =>
    rcases mem_augmentDAG_iff.1 h with hbase | ⟨_, rfl⟩
    · rcases ih with ⟨q₀, hlen, hwt⟩ | ⟨x, y, q₁, q₂, hineq⟩
      · exact Or.inl ⟨Walk.snoc q₀ hbase, by rw [length_snoc, length_snoc, hlen],
          by rw [walkWeight_snoc, walkWeight_snoc, hwt]⟩
      · refine Or.inr ⟨x, y, q₁, Walk.snoc q₂ hbase, ?_⟩
        rw [length_snoc, length_snoc, walkWeight_snoc, walkWeight_snoc]
        push_cast
        linarith
    · rcases ih with ⟨q₀, hlen, hwt⟩ | ⟨x, y, q₁, q₂, hineq⟩
      · refine Or.inr ⟨b, c, q₀, .nil, ?_⟩
        rw [length_snoc, length_nil_walk, walkWeight_snoc, walkWeight_nil, hlen, hwt]
        push_cast
        linarith
      · have hq₂ := hW y b q₂
        refine Or.inr ⟨x, c, q₁, .nil, ?_⟩
        rw [length_snoc, length_nil_walk, walkWeight_snoc, walkWeight_nil]
        push_cast
        linarith

/-- **Appendix A.1 DAG Augmentation Theorem (`main.tex:725-730`)**: augmenting an acyclic graph
`adj₀` with edges of uniform weight `W ≥ |P| + 1 - w(P)` for every path `P` in `adj₀` produces a
graph whose minimum cycle mean is at least `1`. -/
theorem augmentDAG_hasMinCycleMeanGeOne {adj₀ : V → List (V × ℤ)} {augEdges : V → List V} {W : ℤ}
    (hacyc : Relation.Acyclic (Edge (unweightedAdj adj₀)))
    (hW : ∀ (a b : V) (p : Walk adj₀ a b), (p.length : ℤ) + 1 - walkWeight p ≤ W) :
    HasMinCycleMeanGeOne (augmentDAG adj₀ augEdges W) := by
  rw [hasMinCycleMeanGeOne_iff_closedWalk]
  intro u c
  rcases augmentDAG_walk_decomp hW c with ⟨q, hlen, hwt⟩ | ⟨x, y, q₁, q₂, hineq⟩
  · have hq0 : q.length = 0 := by
      by_contra hne
      exact hacyc.irrefl u (walk_pos_toTransGen q (Nat.pos_of_ne_zero hne))
    have hqwt0 : walkWeight q = 0 := walkWeight_eq_zero_of_length_zero q hq0
    rw [← hlen, ← hwt, hq0, hqwt0]
    simp
  · have hcomp := hW y x (q₂.comp q₁)
    rw [length_comp_walk, walkWeight_comp] at hcomp
    push_cast at hcomp
    linarith

/-- If every edge of the base DAG `adj₀` also has weight `≥ -1`, the augmented graph is
restricted (`main.tex:724-737`). -/
theorem augmentDAG_isRestricted {adj₀ : V → List (V × ℤ)} {augEdges : V → List V} {W : ℤ}
    (hacyc : Relation.Acyclic (Edge (unweightedAdj adj₀)))
    (hbase : ∀ u v w, (v, w) ∈ adj₀ u → -1 ≤ w)
    (hW : ∀ (a b : V) (p : Walk adj₀ a b), (p.length : ℤ) + 1 - walkWeight p ≤ W) :
    IsRestricted (augmentDAG adj₀ augEdges W) := by
  rw [isRestricted_iff]
  refine ⟨?_, augmentDAG_hasMinCycleMeanGeOne hacyc hW⟩
  intro u v w h
  rcases mem_augmentDAG_iff.1 h with hb | ⟨_, rfl⟩
  · exact hbase u v w hb
  · have hnil := hW u u .nil
    rw [length_nil_walk, walkWeight_nil] at hnil
    linarith

/-! ### Appendix A.2: `RANDOM RESTRICTED` generation (`main.tex:756-766`) -/

/-- Weighted adjacency list produced by the `RANDOM RESTRICTED` procedure (`main.tex:757-765`):
starting from all edge weights `2`, partitioning vertices into Dijkstra trees indexed by
`treeIdx` (so cross-tree edges satisfy `treeIdx v < treeIdx u`), potential-shifting within each
tree by Dijkstra distances `dist`, setting cross-tree edge weights to `0`, and finally decreasing
all edge weights by `1`. -/
def randomRestrictedAdj (baseAdj : V → List V) (treeIdx : V → ℕ) (dist : V → ℤ) :
    V → List (V × ℤ) :=
  fun u => (baseAdj u).map fun v =>
    if treeIdx u = treeIdx v then (v, 2 + dist u - dist v - 1) else (v, -1)

theorem mem_randomRestrictedAdj_iff {baseAdj : V → List V} {treeIdx : V → ℕ} {dist : V → ℤ}
    {u v : V} {w : ℤ} :
    (v, w) ∈ randomRestrictedAdj baseAdj treeIdx dist u ↔
      v ∈ baseAdj u ∧
        w = if treeIdx u = treeIdx v then 2 + dist u - dist v - 1 else -1 := by
  simp only [randomRestrictedAdj, List.mem_map]
  constructor
  · rintro ⟨x, hx, heq⟩
    split_ifs at heq with htree
    · cases heq
      exact ⟨hx, by simp [htree]⟩
    · cases heq
      exact ⟨hx, by simp [htree]⟩
  · rintro ⟨hv, rfl⟩
    refine ⟨v, hv, ?_⟩
    split_ifs <;> rfl

/-- **Appendix A.2 `RANDOM RESTRICTED` Theorem (`main.tex:765`)**: when `treeIdx` is
non-increasing along all edges (iterative Dijkstra reachability order) and `dist` satisfies the
Dijkstra triangle inequality within each tree (`dist v ≤ dist u + 2`), the resulting graph is
restricted (`w(e) ≥ -1` and minimum cycle mean `≥ 1`). -/
theorem randomRestricted_isRestricted {baseAdj : V → List V} {treeIdx : V → ℕ} {dist : V → ℤ}
    (hmono : ∀ u v, v ∈ baseAdj u → treeIdx v ≤ treeIdx u)
    (htri : ∀ u v, v ∈ baseAdj u → treeIdx u = treeIdx v → dist v ≤ dist u + 2) :
    IsRestricted (randomRestrictedAdj baseAdj treeIdx dist) := by
  rw [isRestricted_iff]
  refine ⟨?_, ?_⟩
  · intro u v w h
    obtain ⟨hv, rfl⟩ := mem_randomRestrictedAdj_iff.1 h
    split_ifs with htree
    · have := htri u v hv htree
      omega
    · omega
  · rw [hasMinCycleMeanGeOne_iff_closedWalk]
    intro u c
    have hwalk : ∀ {a b : V} (p : Walk (randomRestrictedAdj baseAdj treeIdx dist) a b),
        treeIdx b ≤ treeIdx a ∧
          (treeIdx a = treeIdx b → walkWeight p = (p.length : ℤ) + dist a - dist b) := by
      intro a b p
      induction p using Walk.induction with
      | nil => exact ⟨le_rfl, fun _ => by simp⟩
      | @snoc x y w q h ih =>
        obtain ⟨hy, rfl⟩ := mem_randomRestrictedAdj_iff.1 h
        have hstep := hmono x y hy
        refine ⟨hstep.trans ih.1, fun haeq => ?_⟩
        have hax : treeIdx a = treeIdx x := le_antisymm (haeq ▸ hstep) ih.1
        have hxy : treeIdx x = treeIdx y := hax.symm.trans haeq
        have hq := ih.2 hax
        rw [walkWeight_snoc, length_snoc, hq]
        simp only [hxy, ↓reduceIte]
        push_cast
        linarith
    have hc := (hwalk c).2 rfl
    linarith

/-! ### Appendix A.3: `USA` potential-shift construction (`main.tex:767-773`) -/

/-- Reweight a positive-weight graph by shortest-path potentials `φ₀` perturbed by `r`
(`main.tex:769-771`). -/
@[expose] def usaShiftedAdj (adj : V → List (V × ℤ)) (φ₀ r : V → ℤ) : V → List (V × ℤ) :=
  reweight adj (fun v => φ₀ v + r v)

/-- **Appendix A.3 `USA` Weight Bounds (`main.tex:772`)**: if `φ₀` is a valid potential for `adj`
and `r(v) ∈ [0, W]`, then every shifted edge has weight `≥ -W`, and every shortest-path tree edge
(`w + φ₀ u - φ₀ v = 0`) has weight in `[-W, W]`. -/
theorem usaShifted_edge_bounds {adj : V → List (V × ℤ)} {φ₀ r : V → ℤ} {W : ℤ}
    (hφ₀ : IsValidPotential adj φ₀) (hr : ∀ v, 0 ≤ r v ∧ r v ≤ W) :
    (∀ u v w', (v, w') ∈ usaShiftedAdj adj φ₀ r u → -W ≤ w') ∧
    (∀ u v w, (v, w) ∈ adj u → w + φ₀ u - φ₀ v = 0 →
      -W ≤ w + (φ₀ u + r u) - (φ₀ v + r v) ∧ w + (φ₀ u + r u) - (φ₀ v + r v) ≤ W) := by
  refine ⟨?_, ?_⟩
  · intro u v w' hw'
    obtain ⟨w, hw, rfl⟩ := mem_reweight_iff.1 hw'
    have h0 := isValidPotential_iff.1 hφ₀ u v w hw
    have hru := hr u
    have hrv := hr v
    omega
  · intro u v w _ htree
    have hru := hr u
    have hrv := hr v
    omega

/-- **Appendix A.3 `USA` Restrictedness for `W = 1` (`main.tex:772`)**: when all original edge
weights are positive integers (`≥ 1`), `φ₀` is a valid potential, and `r(v) ∈ [0, 1]`, the shifted
graph is restricted. -/
theorem usaShifted_one_isRestricted {adj : V → List (V × ℤ)} {φ₀ r : V → ℤ}
    (hpos : ∀ u v w, (v, w) ∈ adj u → 1 ≤ w)
    (hφ₀ : IsValidPotential adj φ₀) (hr : ∀ v, 0 ≤ r v ∧ r v ≤ 1) :
    IsRestricted (usaShiftedAdj adj φ₀ r) := by
  rw [isRestricted_iff]
  refine ⟨(usaShifted_edge_bounds hφ₀ hr).1, ?_⟩
  rw [hasMinCycleMeanGeOne_iff_closedWalk]
  intro u c
  obtain ⟨q, hlen, hwt⟩ := exists_walk_of_reweight c
  have hwalk : ∀ {a b : V} (p : Walk adj a b), (p.length : ℤ) ≤ walkWeight p := by
    intro a b p
    induction p using Walk.induction with
    | nil => simp
    | @snoc x y w r' hr' ih =>
      have h1 := hpos x y w hr'
      rw [length_snoc, walkWeight_snoc]
      push_cast
      linarith
  have hq : (c.length : ℤ) ≤ walkWeight q := hlen ▸ hwalk q
  rw [add_sub_cancel_right] at hwt
  exact hwt.symm ▸ hq

/-! ### Appendix B: The five `BAD` benchmark families (`main.tex:785-1004`) -/

/-- Total edge count `∑ u, (adj u).length` of a finite adjacency list. -/
def totalEdges [Fintype V] (adj : V → List (V × ℤ)) : ℕ :=
  ∑ u : V, (adj u).length

/-- Helper: count elements of `Fin n` satisfying `p` via a bijection from `Fin m`. -/
private theorem sum_boole_fin_eq {n m : ℕ} (p : Fin n → Prop) [DecidablePred p]
    (f : Fin m → Fin n) (hf_inj : Function.Injective f)
    (hf_range : ∀ u : Fin n, p u ↔ ∃ i : Fin m, f i = u) :
    (∑ u : Fin n, if p u then 1 else 0) = m := by
  rw [Finset.sum_boole, Nat.cast_id]
  have hcard : (Finset.univ.filter p) = (Finset.univ : Finset (Fin m)).map ⟨f, hf_inj⟩ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact hf_range u
  rw [hcard, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-! #### B.1: `BAD-BFCT` (`main.tex:792-830`) -/

/-- The `BAD-BFCT` graph family on `n = 4k - 1` vertices (0-indexed `0, ..., 4k - 2` corresponding
to `1, ..., 4k - 1` in `main.tex:793-795`), all edges of weight `-1`. -/
def badBFCT (k : ℕ) (hk : 1 ≤ k) : Fin (4 * k - 1) → List (Fin (4 * k - 1) × ℤ) :=
  fun u =>
    let pathEdge : List (Fin (4 * k - 1) × ℤ) :=
      if h : 1 ≤ u.1 ∧ u.1 ≤ 3 * k - 3 then [(⟨u.1 - 1, by omega⟩, -1)] else []
    let hubIn : List (Fin (4 * k - 1) × ℤ) :=
      if h : u.1 < 3 * k - 2 ∧ u.1 % 3 = 0 then [(⟨3 * k - 2, by omega⟩, -1)] else []
    let hubOut : List (Fin (4 * k - 1) × ℤ) :=
      if u.1 = 3 * k - 2 then
        (List.finRange k).map fun i => (⟨3 * k - 1 + i.1, by omega⟩, -1)
      else []
    pathEdge ++ hubIn ++ hubOut

/-- `BAD-BFCT` is a DAG (`main.tex:511, 794`). -/
theorem badBFCT_acyclic (k : ℕ) (hk : 1 ≤ k) :
    Relation.Acyclic (Edge (unweightedAdj (badBFCT k hk))) := by
  let rank : Fin (4 * k - 1) → ℕ :=
    fun u => if u.1 < 3 * k - 2 then (3 * k - 2) - u.1 else u.1 + 1
  refine acyclic_of_rank rank fun u v w h => ?_
  unfold badBFCT at h
  simp only [List.mem_append] at h
  rcases h with (h1 | h2) | h3
  · split_ifs at h1 with hc
    · simp only [List.mem_singleton, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, _⟩
      dsimp only [rank]
      split_ifs <;> omega
    · simp at h1
  · split_ifs at h2 with hc
    · simp only [List.mem_singleton, Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl, _⟩
      dsimp only [rank]
      split_ifs <;> omega
    · simp at h2
  · split_ifs at h3 with hc
    · simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at h3
      obtain ⟨i, rfl, _⟩ := h3
      dsimp only [rank]
      split_ifs <;> omega
    · simp at h3

/-- `BAD-BFCT` is restricted (`main.tex:737`). -/
theorem badBFCT_isRestricted (k : ℕ) (hk : 1 ≤ k) : IsRestricted (badBFCT k hk) := by
  refine isRestricted_of_acyclic (badBFCT_acyclic k hk) fun u v w h => ?_
  unfold badBFCT at h
  simp only [List.mem_append] at h
  rcases h with (h1 | h2) | h3
  · split_ifs at h1
    · simp only [List.mem_singleton, Prod.mk.injEq] at h1; omega
    · simp at h1
  · split_ifs at h2
    · simp only [List.mem_singleton, Prod.mk.injEq] at h2; omega
    · simp at h2
  · split_ifs at h3
    · simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at h3
      obtain ⟨_, _, rfl⟩ := h3
      omega
    · simp at h3

/-- `BAD-BFCT` has exactly `m = 5k - 3` edges (`main.tex:793`). -/
theorem badBFCT_edgeCount (k : ℕ) (hk : 1 ≤ k) :
    totalEdges (badBFCT k hk) = 5 * k - 3 := by
  unfold totalEdges
  have hlen : ∀ u : Fin (4 * k - 1), (badBFCT k hk u).length =
      (if 1 ≤ u.1 ∧ u.1 ≤ 3 * k - 3 then 1 else 0) +
      (if u.1 < 3 * k - 2 ∧ u.1 % 3 = 0 then 1 else 0) +
      (if u = ⟨3 * k - 2, by omega⟩ then k else 0) := by
    intro u
    unfold badBFCT
    simp only [List.length_append]
    have h1 : (if h : 1 ≤ u.1 ∧ u.1 ≤ 3 * k - 3 then
        [(⟨u.1 - 1, by omega⟩, (-1 : ℤ))] else ([] : List (Fin (4 * k - 1) × ℤ))).length =
        if 1 ≤ u.1 ∧ u.1 ≤ 3 * k - 3 then 1 else 0 := by split_ifs <;> simp
    have h2 : (if h : u.1 < 3 * k - 2 ∧ u.1 % 3 = 0 then
        [(⟨3 * k - 2, by omega⟩, (-1 : ℤ))] else ([] : List (Fin (4 * k - 1) × ℤ))).length =
        if u.1 < 3 * k - 2 ∧ u.1 % 3 = 0 then 1 else 0 := by split_ifs <;> simp
    have h3 : (if u.1 = 3 * k - 2 then
        (List.finRange k).map fun i => (⟨3 * k - 1 + i.1, by omega⟩, (-1 : ℤ))
        else ([] : List (Fin (4 * k - 1) × ℤ))).length =
        if u = ⟨3 * k - 2, by omega⟩ then k else 0 := by
      by_cases hu : u = ⟨3 * k - 2, by omega⟩
      · rw [hu]; simp
      · have hv : u.1 ≠ 3 * k - 2 := fun h => hu (Fin.ext h)
        simp [hu, hv]
    rw [h1, h2, h3]
  simp_rw [hlen, Finset.sum_add_distrib]
  have s1 : (∑ u : Fin (4 * k - 1), if 1 ≤ u.1 ∧ u.1 ≤ 3 * k - 3 then 1 else 0) = 3 * k - 3 :=
    sum_boole_fin_eq _ (fun i : Fin (3 * k - 3) => ⟨i.1 + 1, by omega⟩)
      (fun a b h => by ext; have := congrArg Fin.val h; simp at this; omega)
      (fun u => ⟨fun h => ⟨⟨u.1 - 1, by omega⟩, by ext; simp; omega⟩,
        fun ⟨i, hi⟩ => by have := congrArg Fin.val hi; simp at this; omega⟩)
  have s2 : (∑ u : Fin (4 * k - 1), if u.1 < 3 * k - 2 ∧ u.1 % 3 = 0 then 1 else 0) = k :=
    sum_boole_fin_eq _ (fun i : Fin k => ⟨3 * i.1, by omega⟩)
      (fun a b h => by ext; have := congrArg Fin.val h; simp at this; omega)
      (fun u => ⟨fun h => ⟨⟨u.1 / 3, by omega⟩, by ext; simp; omega⟩,
        fun ⟨i, hi⟩ => by have := congrArg Fin.val hi; simp at this; omega⟩)
  have s3 : (∑ u : Fin (4 * k - 1), if u = ⟨3 * k - 2, by omega⟩ then k else 0) = k := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [s1, s2, s3]
  omega

/-! #### B.2: `BAD-GOR` (`main.tex:832-888`) -/

/-- The `BAD-GOR` graph family on `n = 2k + 1` vertices for `k ≥ 2` (0-indexed `0, ..., 2k`
corresponding to `1, ..., 2k + 1` in `main.tex:833-835`). -/
def badGOR (k : ℕ) (hk : 2 ≤ k) : Fin (2 * k + 1) → List (Fin (2 * k + 1) × ℤ) :=
  fun u =>
    let pathEdge : List (Fin (2 * k + 1) × ℤ) :=
      if h : u.1 = 0 then [(⟨1, by omega⟩, -3 * (k : ℤ))]
      else if h2 : 1 ≤ u.1 ∧ u.1 + 1 < k then [(⟨u.1 + 1, by omega⟩, 1)]
      else []
    let hubIn : List (Fin (2 * k + 1) × ℤ) :=
      if u.1 = 0 then [(⟨k, by omega⟩, -1)]
      else if 1 ≤ u.1 ∧ u.1 < k then [(⟨k, by omega⟩, 2 * ((k : ℤ) - (u.1 + 1 : ℕ)))]
      else []
    let hubOut : List (Fin (2 * k + 1) × ℤ) :=
      if u.1 = k then
        (List.finRange k).map fun i => (⟨k + 1 + i.1, by omega⟩, -1)
      else []
    pathEdge ++ hubIn ++ hubOut

/-- `BAD-GOR` is a DAG (`main.tex:511, 834`). -/
theorem badGOR_acyclic (k : ℕ) (hk : 2 ≤ k) :
    Relation.Acyclic (Edge (unweightedAdj (badGOR k hk))) := by
  refine acyclic_of_rank (fun u : Fin (2 * k + 1) => u.1) fun u v w h => ?_
  unfold badGOR at h
  simp only [List.mem_append] at h
  rcases h with (h1 | h2) | h3
  · split_ifs at h1 with hc1 hc2
    · simp only [List.mem_singleton, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, _⟩; dsimp only; omega
    · simp only [List.mem_singleton, Prod.mk.injEq] at h1
      rcases h1 with ⟨rfl, _⟩; dsimp only; omega
    · simp at h1
  · split_ifs at h2 with hc1 hc2
    · simp only [List.mem_singleton, Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl, _⟩; dsimp only; omega
    · simp only [List.mem_singleton, Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl, _⟩; dsimp only; omega
    · simp at h2
  · split_ifs at h3 with hc
    · simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at h3
      obtain ⟨i, rfl, _⟩ := h3
      dsimp only; omega
    · simp at h3

/-- `BAD-GOR` is not restricted because edge `(1, 2)` (0-indexed `(0, 1)`) has weight `-3k < -1`
(`main.tex:741`), while every other edge has weight `≥ -1`. -/
theorem badGOR_not_isRestricted (k : ℕ) (hk : 2 ≤ k) :
    ¬ IsRestricted (badGOR k hk) ∧
      ∀ u v w, (v, w) ∈ badGOR k hk u → (u.1 = 0 ∧ v.1 = 1 → w = -3 * (k : ℤ)) ∧
        (¬ (u.1 = 0 ∧ v.1 = 1) → -1 ≤ w) := by
  refine ⟨?_, ?_⟩
  · intro hres
    have h01 : (⟨1, by omega⟩, -3 * (k : ℤ)) ∈ badGOR k hk ⟨0, by omega⟩ := by
      unfold badGOR
      simp
    have hge := hres.edge_weight_ge_neg_one h01
    omega
  · intro u v w h
    unfold badGOR at h
    simp only [List.mem_append] at h
    rcases h with (h1 | h2) | h3
    · split_ifs at h1 with hc1 hc2
      · simp only [List.mem_singleton, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        exact ⟨fun _ => rfl, fun hne => absurd ⟨hc1, rfl⟩ hne⟩
      · simp only [List.mem_singleton, Prod.mk.injEq] at h1
        rcases h1 with ⟨rfl, rfl⟩
        exact ⟨fun hc => by omega, fun _ => by omega⟩
      · simp at h1
    · split_ifs at h2 with hc1 hc2
      · simp only [List.mem_singleton, Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        exact ⟨fun hc => by dsimp only at hc; omega, fun _ => by omega⟩
      · simp only [List.mem_singleton, Prod.mk.injEq] at h2
        rcases h2 with ⟨rfl, rfl⟩
        exact ⟨fun hc => by omega, fun _ => by omega⟩
      · simp at h2
    · split_ifs at h3 with hc
      · simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at h3
        obtain ⟨_, rfl, rfl⟩ := h3
        exact ⟨fun hc' => by omega, fun _ => by omega⟩
      · simp at h3

/-- `BAD-GOR` has exactly `m = 3k - 1` edges (`main.tex:834`). -/
theorem badGOR_edgeCount (k : ℕ) (hk : 2 ≤ k) :
    totalEdges (badGOR k hk) = 3 * k - 1 := by
  unfold totalEdges
  have hlen : ∀ u : Fin (2 * k + 1), (badGOR k hk u).length =
      (if u.1 < k - 1 then 1 else 0) +
      (if u.1 < k then 1 else 0) +
      (if u = ⟨k, by omega⟩ then k else 0) := by
    intro u
    unfold badGOR
    simp only [List.length_append]
    have h1 : (if h : u.1 = 0 then [(⟨1, by omega⟩, -3 * (k : ℤ))]
        else if h2 : 1 ≤ u.1 ∧ u.1 + 1 < k then [(⟨u.1 + 1, by omega⟩, (1 : ℤ))]
        else ([] : List (Fin (2 * k + 1) × ℤ))).length =
        if u.1 < k - 1 then 1 else 0 := by
      split_ifs <;> (try simp only [List.length_cons, List.length_nil]) <;> omega
    have h2 : (if u.1 = 0 then [(⟨k, by omega⟩, (-1 : ℤ))]
        else if 1 ≤ u.1 ∧ u.1 < k then [(⟨k, by omega⟩, 2 * ((k : ℤ) - (u.1 + 1 : ℕ)))]
        else ([] : List (Fin (2 * k + 1) × ℤ))).length =
        if u.1 < k then 1 else 0 := by
      split_ifs <;> (try simp only [List.length_cons, List.length_nil]) <;> omega
    have h3 : (if u.1 = k then
        (List.finRange k).map fun i => (⟨k + 1 + i.1, by omega⟩, (-1 : ℤ))
        else ([] : List (Fin (2 * k + 1) × ℤ))).length =
        if u = ⟨k, by omega⟩ then k else 0 := by
      by_cases hu : u = ⟨k, by omega⟩
      · rw [hu]; simp
      · have hv : u.1 ≠ k := fun h => hu (Fin.ext h)
        simp [hu, hv]
    rw [h1, h2, h3]
  simp_rw [hlen, Finset.sum_add_distrib]
  have s1 : (∑ u : Fin (2 * k + 1), if u.1 < k - 1 then 1 else 0) = k - 1 :=
    sum_boole_fin_eq _ (fun i : Fin (k - 1) => ⟨i.1, by omega⟩)
      (fun a b h => by ext; have := congrArg Fin.val h; simp at this; omega)
      (fun u => ⟨fun h => ⟨⟨u.1, h⟩, by ext; rfl⟩,
        fun ⟨i, hi⟩ => by have := congrArg Fin.val hi; simp at this; omega⟩)
  have s2 : (∑ u : Fin (2 * k + 1), if u.1 < k then 1 else 0) = k :=
    sum_boole_fin_eq _ (fun i : Fin k => ⟨i.1, by omega⟩)
      (fun a b h => by ext; have := congrArg Fin.val h; simp at this; omega)
      (fun u => ⟨fun h => ⟨⟨u.1, h⟩, by ext; rfl⟩,
        fun ⟨i, hi⟩ => by have := congrArg Fin.val hi; simp at this; omega⟩)
  have s3 : (∑ u : Fin (2 * k + 1), if u = ⟨k, by omega⟩ then k else 0) = k := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [s1, s2, s3]
  omega

/-! #### B.3: `BAD-RD` and its restricted modification (`main.tex:738-740, 890-921`) -/

/-- Parameterized `BAD-RD` family on `n = 2k` vertices (`x_i = 2i`, `y_i = 2i + 1` in 0-based
indexing) with weights `(wxy, wyx)` on `(x_i, y_i)` and `(y_i, x_{i+1})` for `1 ≤ i < k`, and
`wxyLast` on `(x_k, y_k)`: `(0, -2, 0)` is original `BAD-RD` (`main.tex:892`), and `(-1, -1, 0)`
is the restricted version (`main.tex:738-740`). -/
def badRDGen (k : ℕ) (wxy wyx : ℤ) (wxyLast : ℤ := wxy) :
    Fin (2 * k) → List (Fin (2 * k) × ℤ) :=
  fun u =>
    if h1 : u.1 % 2 = 0 then
      if h2 : u.1 + 2 < 2 * k then
        [(⟨u.1 + 1, by omega⟩, wxy), (⟨u.1 + 2, h2⟩, -1)]
      else [(⟨u.1 + 1, by omega⟩, wxyLast)]
    else
      if h2 : u.1 + 1 < 2 * k then [(⟨u.1 + 1, h2⟩, wyx)] else []

/-- Original `BAD-RD` (`main.tex:890-893`). -/
@[expose] def badRD (k : ℕ) : Fin (2 * k) → List (Fin (2 * k) × ℤ) :=
  badRDGen k 0 (-2)

/-- Restricted modification of `BAD-RD` (`main.tex:738-740`), changing `(0, -2)` to `(-1, -1)` on
every `(x_i, y_i, x_{i+1})` pair (`1 ≤ i < k`) while preserving `w(x_k, y_k) = 0`. -/
@[expose] def badRDRestricted (k : ℕ) : Fin (2 * k) → List (Fin (2 * k) × ℤ) :=
  badRDGen k (-1) (-1) 0

/-- `badRDGen` is a DAG (`main.tex:511, 891`). -/
theorem badRDGen_acyclic (k : ℕ) (wxy wyx : ℤ) (wxyLast : ℤ := wxy) :
    Relation.Acyclic (Edge (unweightedAdj (badRDGen k wxy wyx wxyLast))) := by
  refine acyclic_of_rank (fun u : Fin (2 * k) => u.1) fun u v w h => ?_
  unfold badRDGen at h
  split_ifs at h with h1 h2 h3
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> dsimp only <;> omega
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; dsimp only; omega
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; dsimp only; omega
  · simp at h

/-- The modified `BAD-RD` graph is restricted (`main.tex:738-740`). -/
theorem badRDRestricted_isRestricted (k : ℕ) : IsRestricted (badRDRestricted k) := by
  refine isRestricted_of_acyclic (badRDGen_acyclic k (-1) (-1) 0) fun u v w h => ?_
  unfold badRDRestricted badRDGen at h
  split_ifs at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; omega
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; omega
  · simp at h

/-- `BAD-RD` has exactly `m = 3k - 2` edges for `k ≥ 1` (`main.tex:918`). -/
theorem badRDGen_edgeCount (k : ℕ) (hk : 1 ≤ k) (wxy wyx : ℤ) (wxyLast : ℤ := wxy) :
    totalEdges (badRDGen k wxy wyx wxyLast) = 3 * k - 2 := by
  unfold totalEdges
  have hlen : ∀ u : Fin (2 * k), (badRDGen k wxy wyx wxyLast u).length =
      (if u.1 % 2 = 0 then 1 else 0) + (if u.1 + 2 < 2 * k then 1 else 0) := by
    intro u
    unfold badRDGen
    split_ifs <;> (try simp only [List.length_cons, List.length_nil]) <;> omega
  simp_rw [hlen, Finset.sum_add_distrib]
  have s1 : (∑ u : Fin (2 * k), if u.1 % 2 = 0 then 1 else 0) = k :=
    sum_boole_fin_eq _ (fun i : Fin k => ⟨2 * i.1, by omega⟩)
      (fun a b h => by ext; have := congrArg Fin.val h; simp at this; omega)
      (fun u => ⟨fun h => ⟨⟨u.1 / 2, by omega⟩, by ext; simp; omega⟩,
        fun ⟨i, hi⟩ => by have := congrArg Fin.val hi; simp at this; omega⟩)
  have s2 : (∑ u : Fin (2 * k), if u.1 + 2 < 2 * k then 1 else 0) = 2 * k - 2 :=
    sum_boole_fin_eq _ (fun i : Fin (2 * k - 2) => ⟨i.1, by omega⟩)
      (fun a b h => by ext; have := congrArg Fin.val h; simp at this; omega)
      (fun u => ⟨fun h => ⟨⟨u.1, by omega⟩, by ext; rfl⟩,
        fun ⟨i, hi⟩ => by have := congrArg Fin.val hi; simp at this; omega⟩)
  rw [s1, s2]
  omega

/-! #### B.4: `BAD-RDB` and its restricted modification (`main.tex:738-740, 923-968`) -/

/-- Parameterized `BAD-RDB` family on `n = 3k + 1` vertices (`main.tex:923-925`): extends
`BAD-RD` by connecting each `y_i` (`2i + 1`) to hub `2k` and `2k` to `2k + 1, ..., 3k` with
weight `-1`. -/
def badRDBGen (k : ℕ) (wxy wyx : ℤ) (wxyLast : ℤ := wxy) :
    Fin (3 * k + 1) → List (Fin (3 * k + 1) × ℤ) :=
  fun u =>
    if h1 : u.1 < 2 * k then
      if h2 : u.1 % 2 = 0 then
        if h3 : u.1 + 2 < 2 * k then
          [(⟨u.1 + 1, by omega⟩, wxy), (⟨u.1 + 2, by omega⟩, -1)]
        else [(⟨u.1 + 1, by omega⟩, wxyLast)]
      else
        [(⟨2 * k, by omega⟩, -1)] ++
          if h3 : u.1 + 1 < 2 * k then [(⟨u.1 + 1, by omega⟩, wyx)] else []
    else if u.1 = 2 * k then
      (List.finRange k).map fun i => (⟨2 * k + 1 + i.1, by omega⟩, -1)
    else []

/-- Original `BAD-RDB` (`main.tex:923-925`). -/
@[expose] def badRDB (k : ℕ) : Fin (3 * k + 1) → List (Fin (3 * k + 1) × ℤ) :=
  badRDBGen k 0 (-2)

/-- Restricted modification of `BAD-RDB` (`main.tex:738-740`), changing `(0, -2)` to `(-1, -1)`
on every `(x_i, y_i, x_{i+1})` pair (`1 ≤ i < k`) while preserving `w(x_k, y_k) = 0`. -/
@[expose] def badRDBRestricted (k : ℕ) : Fin (3 * k + 1) → List (Fin (3 * k + 1) × ℤ) :=
  badRDBGen k (-1) (-1) 0

/-- `badRDBGen` is a DAG (`main.tex:511, 924`). -/
theorem badRDBGen_acyclic (k : ℕ) (wxy wyx : ℤ) (wxyLast : ℤ := wxy) :
    Relation.Acyclic (Edge (unweightedAdj (badRDBGen k wxy wyx wxyLast))) := by
  refine acyclic_of_rank (fun u : Fin (3 * k + 1) => u.1) fun u v w h => ?_
  unfold badRDBGen at h
  split_ifs at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> dsimp only <;> omega
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; dsimp only; omega
  · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> dsimp only <;> omega
  · simp only [List.append_nil, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩; dsimp only; omega
  · simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at h
    obtain ⟨_, rfl, _⟩ := h; dsimp only; omega
  · simp at h

/-- The modified `BAD-RDB` graph is restricted (`main.tex:738-740`). -/
theorem badRDBRestricted_isRestricted (k : ℕ) : IsRestricted (badRDBRestricted k) := by
  refine isRestricted_of_acyclic (badRDBGen_acyclic k (-1) (-1) 0) fun u v w h => ?_
  unfold badRDBRestricted badRDBGen at h
  split_ifs at h
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · simp only [List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; omega
  · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · simp only [List.append_nil, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; omega
  · simp only [List.mem_map, List.mem_finRange, true_and, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h; omega
  · simp at h

/-- `BAD-RDB` has exactly `m = 5k - 2` edges for `k ≥ 1` (`main.tex:924`). -/
theorem badRDBGen_edgeCount (k : ℕ) (hk : 1 ≤ k) (wxy wyx : ℤ) (wxyLast : ℤ := wxy) :
    totalEdges (badRDBGen k wxy wyx wxyLast) = 5 * k - 2 := by
  unfold totalEdges
  have hlen : ∀ u : Fin (3 * k + 1), (badRDBGen k wxy wyx wxyLast u).length =
      (if u.1 < 2 * k then 1 else 0) +
      (if u.1 + 2 < 2 * k then 1 else 0) +
      (if u = ⟨2 * k, by omega⟩ then k else 0) := by
    intro u
    unfold badRDBGen
    by_cases hu : u = ⟨2 * k, by omega⟩
    · rw [hu]; simp
    · have hv : u.1 ≠ 2 * k := fun h => hu (Fin.ext h)
      simp only [hu, hv, ↓reduceIte]
      split_ifs <;>
        (try simp only [List.length_append, List.length_cons, List.length_nil]) <;> omega
  simp_rw [hlen, Finset.sum_add_distrib]
  have s1 : (∑ u : Fin (3 * k + 1), if u.1 < 2 * k then 1 else 0) = 2 * k :=
    sum_boole_fin_eq _ (fun i : Fin (2 * k) => ⟨i.1, by omega⟩)
      (fun a b h => by ext; have := congrArg Fin.val h; simp at this; omega)
      (fun u => ⟨fun h => ⟨⟨u.1, h⟩, by ext; rfl⟩,
        fun ⟨i, hi⟩ => by have := congrArg Fin.val hi; simp at this; omega⟩)
  have s2 : (∑ u : Fin (3 * k + 1), if u.1 + 2 < 2 * k then 1 else 0) = 2 * k - 2 :=
    sum_boole_fin_eq _ (fun i : Fin (2 * k - 2) => ⟨i.1, by omega⟩)
      (fun a b h => by ext; have := congrArg Fin.val h; simp at this; omega)
      (fun u => ⟨fun h => ⟨⟨u.1, by omega⟩, by ext; rfl⟩,
        fun ⟨i, hi⟩ => by have := congrArg Fin.val hi; simp at this; omega⟩)
  have s3 : (∑ u : Fin (3 * k + 1), if u = ⟨2 * k, by omega⟩ then k else 0) = k := by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [s1, s2, s3]
  omega

/-! #### B.5: `BAD-DFS` (`main.tex:970-1003`) -/

/-- The `BAD-DFS` graph family on `n = 2k` vertices (`0..k-1` bottom row, `k..2k-1` top row,
all edge weights `-1`, `main.tex:970-1001`). -/
def badDFS (k : ℕ) : Fin (2 * k) → List (Fin (2 * k) × ℤ) :=
  fun u =>
    if h1 : u.1 < k then
      [(⟨u.1 + k, by omega⟩, -1)] ++
        if h2 : u.1 + 1 < k then [(⟨u.1 + 1, by omega⟩, -1)] else []
    else
      if h2 : u.1 + 1 < 2 * k then
        [(⟨u.1 - k + 1, by omega⟩, -1), (⟨u.1 + 1, h2⟩, -1)]
      else []

/-- `BAD-DFS` is a DAG (`main.tex:511, 971`). -/
theorem badDFS_acyclic (k : ℕ) :
    Relation.Acyclic (Edge (unweightedAdj (badDFS k))) := by
  let rank : Fin (2 * k) → ℕ :=
    fun u => if u.1 < k then 2 * u.1 else 2 * (u.1 - k) + 1
  refine acyclic_of_rank rank fun u v w h => ?_
  unfold badDFS at h
  split_ifs at h
  · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> dsimp only [rank] <;> split_ifs <;> omega
  · simp only [List.append_nil, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩
    dsimp only [rank]; split_ifs <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> dsimp only [rank] <;> split_ifs <;> omega
  · simp at h

/-- `BAD-DFS` is restricted (`main.tex:737`). -/
theorem badDFS_isRestricted (k : ℕ) : IsRestricted (badDFS k) := by
  refine isRestricted_of_acyclic (badDFS_acyclic k) fun u v w h => ?_
  unfold badDFS at h
  split_ifs at h
  · simp only [List.mem_append, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · simp only [List.append_nil, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
  · simp at h

/-- `BAD-DFS` has exactly `m = 4k - 3` edges for `k ≥ 1` (`main.tex:1001`). -/
theorem badDFS_edgeCount (k : ℕ) (hk : 1 ≤ k) :
    totalEdges (badDFS k) = 4 * k - 3 := by
  unfold totalEdges
  have hlen : ∀ u : Fin (2 * k), (badDFS k u).length =
      (if u.1 < k then 1 else 0) +
      (if u.1 + 1 < k then 1 else 0) +
      2 * (if k ≤ u.1 ∧ u.1 + 1 < 2 * k then 1 else 0) := by
    intro u
    unfold badDFS
    split_ifs <;> (try simp only [List.length_append, List.length_cons, List.length_nil]) <;> omega
  simp_rw [hlen, Finset.sum_add_distrib, ← Finset.mul_sum]
  have s1 : (∑ u : Fin (2 * k), if u.1 < k then 1 else 0) = k :=
    sum_boole_fin_eq _ (fun i : Fin k => ⟨i.1, by omega⟩)
      (fun a b h => by ext; have := congrArg Fin.val h; simp at this; omega)
      (fun u => ⟨fun h => ⟨⟨u.1, h⟩, by ext; rfl⟩,
        fun ⟨i, hi⟩ => by have := congrArg Fin.val hi; simp at this; omega⟩)
  have s2 : (∑ u : Fin (2 * k), if u.1 + 1 < k then 1 else 0) = k - 1 :=
    sum_boole_fin_eq _ (fun i : Fin (k - 1) => ⟨i.1, by omega⟩)
      (fun a b h => by ext; have := congrArg Fin.val h; simp at this; omega)
      (fun u => ⟨fun h => ⟨⟨u.1, by omega⟩, by ext; rfl⟩,
        fun ⟨i, hi⟩ => by have := congrArg Fin.val hi; simp at this; omega⟩)
  have s3 : (∑ u : Fin (2 * k), if k ≤ u.1 ∧ u.1 + 1 < 2 * k then 1 else 0) = k - 1 :=
    sum_boole_fin_eq _ (fun i : Fin (k - 1) => ⟨k + i.1, by omega⟩)
      (fun a b h => by ext; have := congrArg Fin.val h; simp at this; omega)
      (fun u => ⟨fun h => ⟨⟨u.1 - k, by omega⟩, by ext; simp; omega⟩,
        fun ⟨i, hi⟩ => by have := congrArg Fin.val hi; simp at this; omega⟩)
  rw [s1, s2, s3]
  omega

end Papers.arxiv_2502_11999

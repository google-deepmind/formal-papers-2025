module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Lakshmanan, "Computational Complexity of
   Finding Subgroups of a Given Order", arXiv:2503.11238 (v2), https://arxiv.org/abs/2503.11238.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.QueryComplexity.DecisionTree
public import Papers.arxiv_2503_11238.Algorithm
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Cayley-Table Query Complexity: Refutation of Proposition 4.1 and Unpromised-Table Lower Bounds

This module formalizes Section 4, Proposition 4.1 (`recnew.tex`,
lines 264--270) of K. Lakshmanan, *Computational Complexity of Finding Subgroups of a Given Order*
(`arXiv:2503.11238v2`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Proposition 4.1 claims that for a finite group $G$ of order $n$ given by its Cayley table, any
algorithm determining or constructing a subgroup must inspect at least a constant fraction of the
$n^2$ table entries ($\Omega(n^2)$ queries). In the deterministic Cayley-table query model
(`QueryComplexity.DTree (V × V) V O`), this claim is false:

1. **Formal refutation (`refutation_prop_4_1_subquadratic_subgroup_query_complexity`)**:
   By associativity and Lagrange's theorem, `reconstructGroupTableTree V` reconstructs the *entire*
   Cayley table of *any* finite group structure (abelian or non-abelian) on $V$ in at most
   $n(\lfloor \log_2 n \rfloor + 1) = O(n \log n) = o(n^2)$ queries. Post-composing with zero-query
   subgroup selection gives `subgroupOfOrderTree V m`, deciding existence of a subgroup of order
   $m$ and constructing one whenever it exists (in particular for every finite abelian group and
   every $m \mid n$) in strictly fewer than $c n^2$ queries for every $c > 0$ and large $n$.
2. **Standing-hypothesis non-vacuity (`nonvacuity_prop_4_1_standing_hypotheses`)**:
   Explicit witnesses on non-abelian $S_3 = \mathrm{Equiv.Perm}(\mathrm{Fin}\;3)$ ($n = 6, m = 3$),
   non-cyclic abelian $\mathbb{Z}_2 \times \mathbb{Z}_6$ ($n = 12, m = 4$), and arbitrarily large
   finite abelian groups $\mathbb{Z}_2 \times \mathbb{Z}_{2k+2}$ with proper divisor $2k + 2$.
3. **Contrasting unpromised multiplication-table lower bounds**:
   When the oracle $T : V \times V \to V$ is *not* promised to satisfy the group axioms, certifying
   or deciding closure of a proper subset $H \subsetneq V$ requires inspecting all $|H|^2$ entries
   of $H \times H$ (`card_sq_le_cost_of_decides_mulClosed`,
   `card_sq_le_cost_of_constructs_mulClosed`).

## Main declarations

- `queriedEntries`, `card_queriedEntries_le_cost`, `eval_eq_of_eq_on_queriedEntries`,
  `card_sq_le_cost_of_inspects_all_entries`, `IsMulClosed`, `IsFiniteSubgroupCarrier`,
  `isFiniteSubgroupCarrier_cayleyTable_iff`, `subset_queriedEntries_of_certifies_mulClosed`,
  `subset_queriedEntries_of_decides_mulClosed`, `card_sq_le_cost_of_decides_mulClosed`,
  `card_sq_le_cost_of_constructs_mulClosed`.
- `mapTree`, `queryFunc`, `reconstructGroupTableTree`, `reconstructGroupTableTree_cost_le`,
  `reconstructGroupTableTree_eval`, `subgroupOfOrderTree`, `subgroupOfOrderTree_cost_le`,
  `subgroupOfOrderTree_eval_some_iff`, `subgroupOfOrderTree_eval_spec`,
  `subgroupOfOrderTree_eval_commGroup_of_dvd`.
- `refutation_prop_4_1_subquadratic_subgroup_query_complexity`,
  `nonvacuity_prop_4_1_standing_hypotheses`,
  `counterexample_prop_4_1_promised_group_zero_queries`.

## Source correspondence & errata

- `recnew.tex` (`arXiv:2503.11238v2`), Section 4, lines 264--270
  (Proposition 4.1): refuted for finite groups given by their Cayley table by
  `refutation_prop_4_1_subquadratic_subgroup_query_complexity` (with standing-hypothesis witness
  `nonvacuity_prop_4_1_standing_hypotheses` and $0$-query $m = n$ witness
  `counterexample_prop_4_1_promised_group_zero_queries`); contrasting $|H|^2$ lower bounds for
  unpromised tables are proved in `card_sq_le_cost_of_decides_mulClosed` and
  `card_sq_le_cost_of_constructs_mulClosed`.
-/

public section

namespace Papers.arxiv_2503_11238

open QueryComplexity

/-! ### 1. Decision-Tree Primitives and Unpromised Multiplication-Table Lower Bounds -/

section UnpromisedLowerBounds

variable {V O : Type*}

/-- The finite set of entries $(x, y) \in V \times V$ inspected by `tree` on input table $T$. -/
noncomputable def queriedEntries : DTree (V × V) V O → (V × V → V) → Finset (V × V)
  | .leaf _, _ => ∅
  | .node p k, T => by
      classical
      exact insert p (queriedEntries (k (T p)) T)

/-- At a leaf node, no multiplication-table entries are inspected. -/
@[simp]
theorem queriedEntries_leaf (o : O) (T : V × V → V) :
    queriedEntries (DTree.leaf o : DTree (V × V) V O) T = ∅ := (rfl)

/-- The number of distinct entries inspected by `tree` on $T$ is at most `tree.cost T`. -/
theorem card_queriedEntries_le_cost (tree : DTree (V × V) V O) (T : V × V → V) :
    (queriedEntries tree T).card ≤ tree.cost T := by
  classical
  induction tree with
  | leaf _ => simp
  | node p k ih =>
    rw [DTree.cost_node, queriedEntries]
    have h1 := Finset.card_insert_le p (queriedEntries (k (T p)) T)
    have h2 := ih (T p)
    omega

/-- If tables $T_1, T_2$ agree on `queriedEntries tree T₁`, then `tree` produces the same output on
$T_1$ and $T_2$. -/
theorem eval_eq_of_eq_on_queriedEntries (tree : DTree (V × V) V O) {T₁ T₂ : V × V → V}
    (h : ∀ p ∈ queriedEntries tree T₁, T₁ p = T₂ p) :
    tree.eval T₁ = tree.eval T₂ := by
  classical
  induction tree with
  | leaf _ => rfl
  | node p k ih =>
    rw [DTree.eval_node, DTree.eval_node]
    have hp : T₁ p = T₂ p := h p (by rw [queriedEntries]; exact Finset.mem_insert_self p _)
    rw [← hp]
    exact ih (T₁ p) fun q hq ↦ h q (by rw [queriedEntries]; exact Finset.mem_insert_of_mem hq)

/-- Any decision tree inspecting all $|G \times G| = |G|^2$ entries of `cayleyTable G` has query
cost at least $|G|^2$. -/
theorem card_sq_le_cost_of_inspects_all_entries {G : Type*} [Mul G] [Fintype G]
    (tree : DTree (G × G) G O)
    (hall : (Finset.univ : Finset (G × G)) ⊆ queriedEntries tree (cayleyTable G)) :
    (Nat.card G) ^ 2 ≤ tree.cost (cayleyTable G) := by
  calc
    (Nat.card G) ^ 2 = Nat.card (G × G) := (card_cayleyTable_domain G).symm
    _ = (Finset.univ : Finset (G × G)).card := by rw [Nat.card_eq_fintype_card, Finset.card_univ]
    _ ≤ (queriedEntries tree (cayleyTable G)).card := Finset.card_le_card hall
    _ ≤ tree.cost (cayleyTable G) := card_queriedEntries_le_cost tree (cayleyTable G)

/-- A finite subset $H \subseteq V$ is closed under $T : V \times V \to V$ if $T(x, y) \in H$ for
all $x, y \in H$. -/
def IsMulClosed (T : V × V → V) (H : Finset V) : Prop :=
  ∀ x ∈ H, ∀ y ∈ H, T (x, y) ∈ H

/-- Definitional unfolding of `IsMulClosed`. -/
theorem isMulClosed_def (T : V × V → V) (H : Finset V) :
    IsMulClosed T H = (∀ x ∈ H, ∀ y ∈ H, T (x, y) ∈ H) := (rfl)

/-- Equivalence characterization of `IsMulClosed`. -/
@[simp]
theorem isMulClosed_iff {T : V × V → V} {H : Finset V} :
    IsMulClosed T H ↔ ∀ x ∈ H, ∀ y ∈ H, T (x, y) ∈ H := Iff.rfl

/-- For any subgroup $K \le G$ of a finite group $G$, its carrier `Finset` is closed under
`cayleyTable G`. -/
theorem isMulClosed_cayleyTable_of_subgroup {G : Type*} [Group G] [Fintype G]
    (K : Subgroup G) [DecidablePred (· ∈ K)] :
    IsMulClosed (cayleyTable G) (Finset.univ.filter (· ∈ K)) := by
  intro x hx y hy
  rw [cayleyTable_apply, Finset.mem_filter]
  rw [Finset.mem_filter] at hx hy
  exact ⟨Finset.mem_univ _, K.mul_mem hx.2 hy.2⟩

/-- A nonempty subset $H \subseteq V$ closed under multiplication table $T : V \times V \to V$. -/
def IsFiniteSubgroupCarrier (T : V × V → V) (H : Finset V) : Prop :=
  H.Nonempty ∧ IsMulClosed T H

/-- Definitional unfolding of `IsFiniteSubgroupCarrier`. -/
theorem isFiniteSubgroupCarrier_def (T : V × V → V) (H : Finset V) :
    IsFiniteSubgroupCarrier T H = (H.Nonempty ∧ IsMulClosed T H) := (rfl)

/-- Equivalence characterization of `IsFiniteSubgroupCarrier`. -/
@[simp]
theorem isFiniteSubgroupCarrier_iff {T : V × V → V} {H : Finset V} :
    IsFiniteSubgroupCarrier T H ↔ H.Nonempty ∧ IsMulClosed T H := Iff.rfl

/-- In any finite group $G$, `IsFiniteSubgroupCarrier (cayleyTable G) H` holds iff $H$ is the
underlying set of a subgroup $K \le G$. -/
theorem isFiniteSubgroupCarrier_cayleyTable_iff {G : Type*} [Group G] [Finite G] {H : Finset G} :
    IsFiniteSubgroupCarrier (cayleyTable G) H ↔ ∃ K : Subgroup G, (H : Set G) = (K : Set G) := by
  constructor
  · rintro ⟨⟨x₀, hx₀⟩, hclosed⟩
    have hmul : ∀ a ∈ H, ∀ b ∈ H, a * b ∈ H := fun a ha b hb ↦ by
      simpa [cayleyTable_apply] using hclosed a ha b hb
    have hpow_pos : ∀ x ∈ H, ∀ k : ℕ, 1 ≤ k → x ^ k ∈ H := by
      intro x hx k hk
      induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simpa using hx
        | succ m => simpa [pow_succ] using hmul _ (ih (by omega)) _ hx
    have h1 : (1 : G) ∈ H := by
      simpa [pow_orderOf_eq_one] using hpow_pos x₀ hx₀ (orderOf x₀) (orderOf_pos x₀)
    have hpow : ∀ x ∈ H, ∀ k : ℕ, x ^ k ∈ H := fun x hx k ↦ by
      cases k with
      | zero => simpa using h1
      | succ m => exact hpow_pos x hx (m + 1) (by omega)
    have hinv : ∀ x ∈ H, x⁻¹ ∈ H := fun x hx ↦ by
      have hinv_eq : x⁻¹ = x ^ (orderOf x - 1) := inv_eq_of_mul_eq_one_right <| by
        rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos x), pow_orderOf_eq_one]
      rw [hinv_eq]
      exact hpow x hx (orderOf x - 1)
    exact ⟨{
      carrier := (H : Set G)
      one_mem' := h1
      mul_mem' := fun {a b} ha hb ↦ hmul a ha b hb
      inv_mem' := fun {a} ha ↦ hinv a ha
    }, rfl⟩
  · rintro ⟨K, hHK⟩
    refine ⟨⟨1, by change (1 : G) ∈ (H : Set G); rw [hHK]; exact K.one_mem⟩, ?_⟩
    intro x hx y hy
    rw [cayleyTable_apply]
    have hxK : x ∈ K := by change x ∈ (K : Set G); rw [← hHK]; exact hx
    have hyK : y ∈ K := by change y ∈ (K : Set G); rw [← hHK]; exact hy
    change x * y ∈ (H : Set G)
    rw [hHK]
    exact K.mul_mem hxK hyK

/-- Pointwise sensitivity for unpromised tables: if `tree` outputs `tree.eval T` only on tables
under which a proper subset $H \subsetneq V$ ($z \notin H$) is closed, then `tree` inspects every
entry of $H \times H$ on $T$. -/
theorem subset_queriedEntries_of_certifies_mulClosed {H : Finset V} {z : V} (hz : z ∉ H)
    (tree : DTree (V × V) V O) {T : V × V → V}
    (hcert : ∀ T' : V × V → V, tree.eval T' = tree.eval T → IsMulClosed T' H) :
    H ×ˢ H ⊆ queriedEntries tree T := by
  classical
  rintro ⟨x, y⟩ hxy
  rw [Finset.mem_product] at hxy
  by_contra hnot_queried
  let T' : V × V → V := Function.update T (x, y) z
  have heq : tree.eval T = tree.eval T' := eval_eq_of_eq_on_queriedEntries tree fun p hp ↦
    (Function.update_of_ne (fun h : p = (x, y) ↦ hnot_queried (h ▸ hp)) z T).symm
  have hxy_in : T' (x, y) ∈ H := (hcert T' heq.symm) x hxy.1 y hxy.2
  rw [show T' (x, y) = z by simp [T']] at hxy_in
  exact hz hxy_in

/-- Any decision tree deciding `IsMulClosed T' H` over all unpromised tables $T' : V \times V \to V$
must inspect every entry of $H \times H$ on any table $T$ under which $H \subsetneq V$ is closed. -/
theorem subset_queriedEntries_of_decides_mulClosed {H : Finset V} {z : V} (hz : z ∉ H)
    (tree : DTree (V × V) V Bool)
    (hcorr : ∀ T' : V × V → V, tree.eval T' = true ↔ IsMulClosed T' H)
    {T : V × V → V} (hT : IsMulClosed T H) :
    H ×ˢ H ⊆ queriedEntries tree T :=
  subset_queriedEntries_of_certifies_mulClosed hz tree fun T' heq ↦
    (hcorr T').mp (heq.trans ((hcorr T).mpr hT))

/-- Quadratic $|H|^2$ lower bound for deciding closure of $H \subsetneq V$ on unpromised tables. -/
theorem card_sq_le_cost_of_decides_mulClosed {H : Finset V} {z : V} (hz : z ∉ H)
    (tree : DTree (V × V) V Bool)
    (hcorr : ∀ T' : V × V → V, tree.eval T' = true ↔ IsMulClosed T' H)
    {T : V × V → V} (hT : IsMulClosed T H) :
    H.card ^ 2 ≤ tree.cost T := by
  calc
    H.card ^ 2 = (H ×ˢ H).card := by rw [Finset.card_product, sq]
    _ ≤ (queriedEntries tree T).card :=
        Finset.card_le_card (subset_queriedEntries_of_decides_mulClosed hz tree hcorr hT)
    _ ≤ tree.cost T := card_queriedEntries_le_cost tree T

/-- Quadratic $|H|^2$ lower bound for constructing a certified closed proper subset `some H` over
unpromised multiplication tables $T' : V \times V \to V$. -/
theorem card_sq_le_cost_of_constructs_mulClosed
    (tree : DTree (V × V) V (Option (Finset V)))
    (hcorr : ∀ (T' : V × V → V) (H' : Finset V), tree.eval T' = some H' → IsMulClosed T' H')
    {T : V × V → V} {H : Finset V} {z : V} (hz : z ∉ H)
    (heval : tree.eval T = some H) :
    H.card ^ 2 ≤ tree.cost T := by
  have hsub : H ×ˢ H ⊆ queriedEntries tree T :=
    subset_queriedEntries_of_certifies_mulClosed hz tree fun T' heq ↦
      hcorr T' H (heq.trans heval)
  calc
    H.card ^ 2 = (H ×ˢ H).card := by rw [Finset.card_product, sq]
    _ ≤ (queriedEntries tree T).card := Finset.card_le_card hsub
    _ ≤ tree.cost T := card_queriedEntries_le_cost tree T

end UnpromisedLowerBounds

/-! ### 2. $O(n \log n)$ Adaptive Cayley-Table Reconstruction and Refutation of Proposition 4.1 -/

section SubquadraticReconstruction

/-- Post-composition of a deterministic decision tree with a pure function $f : O \to O'$. -/
def mapTree {I A O O' : Type*} (f : O → O') : DTree I A O → DTree I A O'
  | .leaf o => .leaf (f o)
  | .node i k => .node i (fun a ↦ mapTree f (k a))

/-- Evaluating `mapTree f tree` on $T$ equals $f(\mathrm{tree.eval}\;T)$. -/
@[simp]
theorem mapTree_eval {I A O O' : Type*} (f : O → O') (tree : DTree I A O) (T : I → A) :
    (mapTree f tree).eval T = f (tree.eval T) := by
  induction tree with
  | leaf _ => rfl
  | node _ _ ih => rw [mapTree, DTree.eval_node, DTree.eval_node]; exact ih _

/-- Post-composing a decision tree with a pure function preserves its query cost. -/
@[simp]
theorem mapTree_cost {I A O O' : Type*} (f : O → O') (tree : DTree I A O) (T : I → A) :
    (mapTree f tree).cost T = tree.cost T := by
  induction tree with
  | leaf _ => rfl
  | node _ _ ih => rw [mapTree, DTree.cost_node, DTree.cost_node, ih _]

/-- Queries an oracle along a list `qs : List J` via `toQ : J → I`, passing the assembled answer
function (with fallback `default` outside `qs`) to the continuation `k`. -/
def queryFunc {I J A O : Type*} [DecidableEq J] (toQ : J → I) :
    List J → A → ((J → A) → DTree I A O) → DTree I A O
  | [], default, k => k (fun _ ↦ default)
  | j :: qs, default, k =>
      DTree.node (toQ j) fun a ↦
        queryFunc toQ qs default (fun f ↦ k (Function.update f j a))

/-- Evaluating `queryFunc` passes `j ↦ if j ∈ qs then T (toQ j) else default` to `k`. -/
theorem queryFunc_eval {I J A O : Type*} [DecidableEq J] (toQ : J → I) (qs : List J)
    (default : A) (k : (J → A) → DTree I A O) (T : I → A) :
    (queryFunc toQ qs default k).eval T =
      (k (fun j ↦ if j ∈ qs then T (toQ j) else default)).eval T := by
  induction qs generalizing k with
  | nil => simp [queryFunc]
  | cons j qs ih =>
    rw [queryFunc, DTree.eval_node, ih]
    congr 2; funext x; by_cases hx : x = j <;> simp [hx]

/-- The path query cost of `queryFunc` is `qs.length` plus the continuation cost. -/
theorem queryFunc_cost {I J A O : Type*} [DecidableEq J] (toQ : J → I) (qs : List J)
    (default : A) (k : (J → A) → DTree I A O) (T : I → A) :
    (queryFunc toQ qs default k).cost T =
      qs.length + (k (fun j ↦ if j ∈ qs then T (toQ j) else default)).cost T := by
  induction qs generalizing k with
  | nil => simp [queryFunc]
  | cons j qs ih =>
    rw [queryFunc, DTree.cost_node, ih]
    have hfun :
        Function.update (fun x ↦ if x ∈ qs then T (toQ x) else default) j (T (toQ j)) =
          fun x ↦ if x ∈ j :: qs then T (toQ x) else default := by
      funext x; by_cases hx : x = j <;> simp [hx]
    rw [hfun, List.length_cons]; omega

/-- One zero-query associativity-closure step for a partial table of right-multiplication columns
under right-translation maps `acts`. -/
private noncomputable def stepTable {V : Type*} [Fintype V] [DecidableEq V]
    (acts : List (V → V)) (tbl : V → Option (V → V)) (z : V) : Option (V → V) :=
  match tbl z with
  | some col => some col
  | none =>
      let pairs := (Finset.univ : Finset V).toList.flatMap fun y ↦ acts.map fun f ↦ (y, f)
      match pairs.find? (fun p ↦ (tbl p.1).isSome && decide (p.2 p.1 = z)) with
      | some (y, f) =>
          match tbl y with
          | some col_y => some (fun x ↦ f (col_y x))
          | none => none
      | none => none

/-- Initial partial column table recording only the identity column `id` at `e`. -/
private def initTable {V : Type*} [DecidableEq V] (e : V) : V → Option (V → V) :=
  fun y ↦ if y = e then some id else none

/-- Iterates `stepTable acts` for `Fintype.card V` rounds from `initTable e` with zero queries. -/
private noncomputable def buildTable {V : Type*} [Fintype V] [DecidableEq V]
    (e : V) (acts : List (V → V)) : V → Option (V → V) :=
  (stepTable acts)^[Fintype.card V] (initTable e)

private theorem stepTable_cases {V : Type*} [Fintype V] [DecidableEq V]
    {acts : List (V → V)} {tbl : V → Option (V → V)} {z : V} {col : V → V}
    (h : stepTable acts tbl z = some col) :
    tbl z = some col ∨
      ∃ y f col_y, f ∈ acts ∧ tbl y = some col_y ∧ f y = z ∧ col = fun x ↦ f (col_y x) := by
  unfold stepTable at h
  cases hz : tbl z with
  | some col' =>
    simp only [hz, Option.some.injEq] at h; exact Or.inl (h ▸ rfl)
  | none =>
    simp only [hz] at h
    set pairs := (Finset.univ : Finset V).toList.flatMap fun u ↦ acts.map fun f ↦ (u, f)
    set pred : V × (V → V) → Bool := fun p ↦ (tbl p.1).isSome && decide (p.2 p.1 = z)
    cases hfind : pairs.find? pred with
    | none => simp [hfind] at h
    | some p =>
      rcases p with ⟨y, f⟩
      simp only [hfind] at h
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred : pred (y, f) = true := List.find?_some hfind
      have hfy : f y = z := by simpa using (Bool.and_eq_true _ _ |>.mp hpred).2
      have hf : f ∈ acts := by
        simp only [pairs, List.mem_flatMap, List.mem_map] at hmem
        rcases hmem with ⟨_, _, f', hf', hEq⟩; cases hEq; exact hf'
      cases hty : tbl y with
      | none => simp [hty] at h
      | some col_y =>
        simp only [hty, Option.some.injEq] at h
        exact Or.inr ⟨y, f, col_y, hf, hty, hfy, h.symm⟩

private theorem stepTable_isSome_of_isSome {V : Type*} [Fintype V] [DecidableEq V]
    (acts : List (V → V)) (tbl : V → Option (V → V)) {z : V}
    (hz : (tbl z).isSome = true) :
    (stepTable acts tbl z).isSome = true := by
  obtain ⟨col, hcol⟩ := Option.isSome_iff_exists.mp hz; simp [stepTable, hcol]

private theorem stepTable_isSome_apply {V : Type*} [Fintype V] [DecidableEq V]
    (acts : List (V → V)) (tbl : V → Option (V → V)) {y : V} {f : V → V}
    (hy : (tbl y).isSome = true) (hf : f ∈ acts) :
    (stepTable acts tbl (f y)).isSome = true := by
  unfold stepTable
  cases hfz : tbl (f y) with
  | some _ => rfl
  | none =>
    dsimp only
    set pairs := (Finset.univ : Finset V).toList.flatMap fun u ↦ acts.map fun h ↦ (u, h)
    set pred : V × (V → V) → Bool := fun p ↦ (tbl p.1).isSome && decide (p.2 p.1 = f y)
    have hmem : (y, f) ∈ pairs := by
      simp only [pairs, List.mem_flatMap, List.mem_map]
      exact ⟨y, Finset.mem_toList.mpr (Finset.mem_univ y), f, hf, rfl⟩
    have hpred : pred (y, f) = true := by simp [pred, hy]
    cases hfind : pairs.find? pred with
    | none => have hfalse := List.find?_eq_none.mp hfind (y, f) hmem; simp [hpred] at hfalse
    | some p =>
      rcases p with ⟨y', f'⟩
      have hp : pred (y', f') = true := List.find?_some hfind
      obtain ⟨col_y', hcol_y'⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true _ _ |>.mp hp).1
      dsimp only; rw [hcol_y']; rfl

private theorem buildTable_sound {V : Type*} [Group V] [Fintype V] [DecidableEq V]
    (gens : List V) :
    ∀ y col, buildTable (1 : V) (gens.map fun g x ↦ x * g) y = some col →
      ∀ x, col x = x * y := by
  unfold buildTable
  suffices h : ∀ k : ℕ, ∀ y col,
      ((stepTable (gens.map fun g x ↦ x * g))^[k] (initTable (1 : V))) y = some col →
      ∀ x, col x = x * y from h (Fintype.card V)
  intro k
  induction k with
  | zero =>
    intro y col h x
    simp only [Function.iterate_zero, id_eq, initTable] at h
    by_cases hy : y = 1
    · subst hy; simp only [↓reduceIte, Option.some.injEq] at h; subst h; simp
    · simp [hy] at h
  | succ k ih =>
    intro z col hstep x
    rw [Function.iterate_succ_apply'] at hstep
    rcases stepTable_cases hstep with hz | ⟨y, f, col_y, hf, hty, hfy, rfl⟩
    · exact ih z col hz x
    · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hf
      dsimp only at hfy ⊢
      rw [ih y col_y hty x, mul_assoc, hfy]

private theorem buildTable_isSome_iff {V : Type*} [Group V] [Fintype V] [DecidableEq V]
    (gens : List V) (y : V) :
    (buildTable (1 : V) (gens.map fun g x ↦ x * g) y).isSome = true ↔
      y ∈ Subgroup.closure (gens.toFinset : Set V) := by
  set acts := gens.map fun g x ↦ x * g
  set D : ℕ → Finset V :=
    fun k ↦ Finset.univ.filter fun u ↦ (((stepTable acts)^[k] (initTable (1 : V))) u).isSome
  have hmono_step : ∀ k, D k ⊆ D (k + 1) := fun k u hu ↦ by
    dsimp only [D] at hu ⊢
    rw [Finset.mem_filter] at hu ⊢
    refine ⟨Finset.mem_univ u, ?_⟩
    rw [Function.iterate_succ_apply']
    exact stepTable_isSome_of_isSome acts _ hu.2
  have hmono : ∀ {a b}, a ≤ b → D a ⊆ D b := fun hab ↦ by
    induction hab with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact ih.trans (hmono_step _)
  have hD_sub_K : ∀ k, ∀ u ∈ D k, u ∈ Subgroup.closure (gens.toFinset : Set V) := fun k ↦ by
    induction k with
    | zero =>
      intro u hu
      have h0 : (initTable (1 : V) u).isSome = true := by simpa using (Finset.mem_filter.mp hu).2
      by_cases hu1 : u = 1
      · subst hu1; exact Subgroup.one_mem _
      · simp [initTable, hu1] at h0
    | succ k ih =>
      intro u hu
      have hstep : (stepTable acts ((stepTable acts)^[k] (initTable (1 : V))) u).isSome = true := by
        simpa [Function.iterate_succ_apply'] using (Finset.mem_filter.mp hu).2
      obtain ⟨col, hcol⟩ := Option.isSome_iff_exists.mp hstep
      rcases stepTable_cases hcol with hz | ⟨v, f, _, hf, htv, hfv, _⟩
      · exact ih u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by simp [hz]⟩)
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
        rw [← hfv]
        exact Subgroup.mul_mem _ (ih v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, by simp [htv]⟩))
          (Subgroup.subset_closure (by simpa using hg))
  constructor
  · intro hy
    rw [buildTable] at hy
    exact hD_sub_K (Fintype.card V) y (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)
  · intro hyK
    have h1D0 : (1 : V) ∈ D 0 := Finset.mem_filter.mpr ⟨Finset.mem_univ 1, by simp [initTable]⟩
    have hex_fix : ∃ k < Fintype.card V, D (k + 1) = D k := by
      by_contra hno
      push Not at hno
      have hgrow : ∀ k ≤ Fintype.card V, k + 1 ≤ (D k).card := fun k hk ↦ by
        induction k with
        | zero => exact Finset.card_pos.mpr ⟨1, h1D0⟩
        | succ k ih =>
          have hlt := Finset.card_lt_card <|
            Finset.ssubset_iff_subset_ne.mpr ⟨hmono_step k, (hno k (by omega)).symm⟩
          have ihk := ih (by omega)
          omega
      have hbig := hgrow (Fintype.card V) le_rfl
      have hle : (D (Fintype.card V)).card ≤ Fintype.card V := Finset.card_le_univ _
      omega
    obtain ⟨k₀, hk₀_lt, hfix⟩ := hex_fix
    let S : Finset V := D k₀
    have hH_mul_pow : ∀ a : V, (∀ u ∈ S, u * a ∈ S) → ∀ r : ℕ, ∀ u ∈ S, u * a ^ r ∈ S := by
      intro a ha r
      induction r with
      | zero => intro u hu; simpa using hu
      | succ r ih => intro u hu; simpa [pow_succ, mul_assoc] using ha (u * a ^ r) (ih u hu)
    let H : Subgroup V := {
      carrier := {a : V | ∀ u ∈ S, u * a ∈ S}
      one_mem' := fun u hu ↦ by simpa using hu
      mul_mem' := fun {a b} ha hb u hu ↦ by rw [← mul_assoc]; exact hb (u * a) (ha u hu)
      inv_mem' := fun {a} ha u hu ↦ by
        have hinv_eq : a⁻¹ = a ^ (orderOf a - 1) := inv_eq_of_mul_eq_one_right <| by
          rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one]
        rw [hinv_eq]
        exact hH_mul_pow a ha (orderOf a - 1) u hu
    }
    have hgens_sub : (gens.toFinset : Set V) ⊆ (H : Set V) := fun g hg u hu ↦ by
      have hu_some : (((stepTable acts)^[k₀] (initTable (1 : V))) u).isSome = true :=
        (Finset.mem_filter.mp hu).2
      have hnext : (((stepTable acts)^[k₀ + 1] (initTable (1 : V))) (u * g)).isSome = true := by
        rw [Function.iterate_succ_apply']
        exact stepTable_isSome_apply acts _ (y := u) (f := fun x ↦ x * g) hu_some
          (List.mem_map.mpr ⟨g, by simpa using hg, rfl⟩)
      have hmem_succ : u * g ∈ D (k₀ + 1) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnext⟩
      simpa [S, hfix] using hmem_succ
    have hyS : y ∈ S := by
      simpa using (Subgroup.closure_le H).mpr hgens_sub hyK 1 (hmono (Nat.zero_le k₀) h1D0)
    exact (Finset.mem_filter.mp (hmono (le_of_lt hk₀_lt) hyS)).2

private theorem eval_buildTable_eq_cayleyTable {V : Type*} [Group V] [Fintype V] [DecidableEq V]
    (gens : List V)
    (hall : ∀ y : V, (buildTable (1 : V) (gens.map fun g x ↦ x * g) y).isSome = true) :
    (fun p : V × V ↦ match buildTable (1 : V) (gens.map fun g x ↦ x * g) p.2 with
      | some col => col p.1 | none => 1) = cayleyTable V := by
  funext ⟨x, y⟩
  obtain ⟨col, hcol⟩ := Option.isSome_iff_exists.mp (hall y)
  simp only [hcol, cayleyTable_apply]
  exact buildTable_sound gens y col hcol x

/-- Adaptive generator-discovery loop querying at most `fuel` full columns of length $|V|$. -/
private noncomputable def reconstructLoop {V : Type*} [Fintype V] [DecidableEq V]
    (e : V) : ℕ → List (V → V) → DTree (V × V) V (V × V → V)
  | 0, acts =>
      let tbl := buildTable e acts
      DTree.leaf fun p ↦ match tbl p.2 with | some col => col p.1 | none => e
  | fuel + 1, acts =>
      let tbl := buildTable e acts
      match (Finset.univ : Finset V).toList.find? (fun y ↦ !(tbl y).isSome) with
      | none =>
          DTree.leaf fun p ↦ match tbl p.2 with | some col => col p.1 | none => e
      | some g =>
          queryFunc (fun x ↦ (x, g)) (Finset.univ : Finset V).toList e fun col_g ↦
            reconstructLoop e fuel (col_g :: acts)

private theorem reconstructLoop_cost_le {V : Type*} [Fintype V] [DecidableEq V]
    (e : V) (fuel : ℕ) (acts : List (V → V)) (T : V × V → V) :
    (reconstructLoop e fuel acts).cost T ≤ fuel * Fintype.card V := by
  induction fuel generalizing acts with
  | zero => simp [reconstructLoop]
  | succ fuel ih =>
    unfold reconstructLoop; dsimp only
    cases hfind : (Finset.univ : Finset V).toList.find?
        (fun y ↦ !(buildTable e acts y).isSome) with
    | none => simp
    | some g =>
      rw [queryFunc_cost, Finset.length_toList, Finset.card_univ]
      have hsub := ih ((fun x ↦
        if x ∈ (Finset.univ : Finset V).toList then T (x, g) else e) :: acts)
      have hmul : (fuel + 1) * Fintype.card V = Fintype.card V + fuel * Fintype.card V := by ring
      omega

private theorem reconstructLoop_eval_cayleyTable {V : Type*} [Group V] [Fintype V] [DecidableEq V]
    (fuel : ℕ) (gens : List V) (k : ℕ)
    (hpow : 2 ^ k ≤ Nat.card (Subgroup.closure (gens.toFinset : Set V)))
    (hfuel : Nat.log 2 (Fintype.card V) ≤ k + fuel) :
    (reconstructLoop (1 : V) fuel (gens.map fun g x ↦ x * g)).eval (cayleyTable V) =
      cayleyTable V := by
  induction fuel generalizing gens k with
  | zero =>
    let K := Subgroup.closure (gens.toFinset : Set V)
    have hpow_log : 2 ^ Nat.log 2 (Fintype.card V) ≤ Nat.card K :=
      (Nat.pow_le_pow_right (by decide) (by omega)).trans hpow
    obtain ⟨q, hq⟩ : Nat.card K ∣ Fintype.card V := by
      simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card K
    have hlt : Fintype.card V < 2 * 2 ^ Nat.log 2 (Fintype.card V) := by
      simpa [pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (Fintype.card V)
    have hq_pos : 0 < q := by
      by_contra hq0; rw [show q = 0 by omega, mul_zero] at hq
      exact (Fintype.card_pos (α := V)).ne' hq
    have hq1 : q = 1 := by
      by_contra hqne
      have h1 : 2 * 2 ^ Nat.log 2 (Fintype.card V) ≤ 2 * Nat.card K :=
        Nat.mul_le_mul_left 2 hpow_log
      have h2 : 2 * Nat.card K ≤ Nat.card K * q := by
        rw [mul_comm (Nat.card K) q]; exact Nat.mul_le_mul_right (Nat.card K) (by omega)
      omega
    have hcardK : Nat.card K = Fintype.card V := by rw [hq, hq1, mul_one]
    have hallK : ∀ y : V, y ∈ K := fun y ↦ by
      classical
      have hfin_eq : Finset.univ.filter (· ∈ K) = Finset.univ :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) <| by
          rw [Finset.card_univ, ← hcardK, Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact (Finset.mem_filter.mp (hfin_eq ▸ Finset.mem_univ y)).2
    unfold reconstructLoop; rw [DTree.eval_leaf]
    exact eval_buildTable_eq_cayleyTable gens fun y ↦ (buildTable_isSome_iff gens y).mpr (hallK y)
  | succ fuel ih =>
    unfold reconstructLoop; dsimp only
    cases hfind : (Finset.univ : Finset V).toList.find?
        (fun y ↦ !(buildTable (1 : V) (gens.map fun g x ↦ x * g) y).isSome) with
    | none =>
      rw [DTree.eval_leaf]
      refine eval_buildTable_eq_cayleyTable gens fun y ↦ ?_
      have hnone := List.find?_eq_none.mp hfind y (Finset.mem_toList.mpr (Finset.mem_univ y))
      cases h : (buildTable (1 : V) (gens.map fun g x ↦ x * g) y).isSome
      · simp [h] at hnone
      · rfl
    | some g =>
      rw [queryFunc_eval]
      have hcol_g :
          (fun x ↦ if x ∈ (Finset.univ : Finset V).toList then cayleyTable V (x, g) else 1) =
            (fun x ↦ x * g) := by funext x; simp [Finset.mem_toList]
      rw [hcol_g]
      have hg_not_some : (buildTable (1 : V) (gens.map fun g x ↦ x * g) g).isSome = false := by
        simpa using List.find?_some hfind
      let K := Subgroup.closure (gens.toFinset : Set V)
      let K' := Subgroup.closure ((g :: gens).toFinset : Set V)
      have hg_not_K : g ∉ K := fun hgK ↦ by
        have := (buildTable_isSome_iff gens g).mpr hgK; rw [hg_not_some] at this; contradiction
      have hle : K ≤ K' := Subgroup.closure_mono fun x hx ↦ by
        simp only [List.toFinset_cons, Finset.coe_insert, Set.mem_insert_iff]; exact Or.inr hx
      have hcard_lt : Nat.card K < Nat.card K' := by
        classical
        have hss : Finset.univ.filter (· ∈ K) ⊂ Finset.univ.filter (· ∈ K') := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩
          · rw [Finset.mem_filter] at hx ⊢; exact ⟨Finset.mem_univ x, hle hx.2⟩
          · have hg_mem : g ∈ Finset.univ.filter (· ∈ K') :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ g, Subgroup.subset_closure (by simp)⟩
            rw [← heq, Finset.mem_filter] at hg_mem; exact hg_not_K hg_mem.2
        simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using Finset.card_lt_card hss
      obtain ⟨r, hr⟩ := Subgroup.card_dvd_of_le hle
      have hr_ge2 : 2 ≤ r := by
        by_contra hlt2
        have hle' : Nat.card K' ≤ Nat.card K := by
          rw [hr]; exact (Nat.mul_le_mul_left _ (by omega : r ≤ 1)).trans_eq (mul_one _)
        omega
      have hpow' : 2 ^ (k + 1) ≤ Nat.card K' := by
        calc
          2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
          _ ≤ 2 * Nat.card K := Nat.mul_le_mul_left 2 hpow
          _ ≤ r * Nat.card K := Nat.mul_le_mul_right (Nat.card K) hr_ge2
          _ = Nat.card K' := by rw [hr, mul_comm]
      exact ih (g :: gens) (k + 1) hpow' (by omega)

/-- Deterministic adaptive query decision tree that reconstructs the entire $n \times n$ Cayley
table of any finite group structure on $V$ using at most $n(\lfloor \log_2 n \rfloor + 1)$ queries:
Phase 1 queries one row `(x₀, ·)` to identify the identity $e$; Phase 2 iteratively queries columns
for at most $\lfloor \log_2 n \rfloor$ new generators and closes each stage via associativity. -/
noncomputable def reconstructGroupTableTree (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V] :
    DTree (V × V) V (V × V → V) :=
  let x₀ : V := Classical.arbitrary V
  let elems : List V := (Finset.univ : Finset V).toList
  queryFunc (fun y ↦ (x₀, y)) elems x₀ fun row ↦
    let e : V := (elems.find? (fun y ↦ decide (row y = x₀))).getD x₀
    reconstructLoop e (Nat.log 2 (Fintype.card V)) []

/-- For every table $T : V \times V \to V$, `reconstructGroupTableTree V` performs at most
$n(\lfloor \log_2 n \rfloor + 1)$ queries ($n = |V|$). -/
theorem reconstructGroupTableTree_cost_le (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V]
    (T : V × V → V) :
    (reconstructGroupTableTree V).cost T ≤ Nat.card V * (Nat.log 2 (Nat.card V) + 1) := by
  unfold reconstructGroupTableTree; dsimp only
  rw [queryFunc_cost, Finset.length_toList, Finset.card_univ, Nat.card_eq_fintype_card]
  have hloop := reconstructLoop_cost_le
    (((Finset.univ : Finset V).toList.find?
      (fun y ↦ decide
        ((if y ∈ (Finset.univ : Finset V).toList then T (Classical.arbitrary V, y)
          else Classical.arbitrary V) = Classical.arbitrary V))).getD (Classical.arbitrary V))
    (Nat.log 2 (Fintype.card V)) [] T
  calc
    Fintype.card V + _ ≤ Fintype.card V + Nat.log 2 (Fintype.card V) * Fintype.card V :=
      Nat.add_le_add_left hloop _
    _ = Fintype.card V * (Nat.log 2 (Fintype.card V) + 1) := by ring

/-- For every finite group structure on $V$ (abelian or non-abelian), `reconstructGroupTableTree V`
exactly recovers `cayleyTable V`. -/
theorem reconstructGroupTableTree_eval (V : Type*) [Group V] [Fintype V] [DecidableEq V] :
    (reconstructGroupTableTree V).eval (cayleyTable V) = cayleyTable V := by
  unfold reconstructGroupTableTree; dsimp only; rw [queryFunc_eval]
  set x₀ : V := Classical.arbitrary V
  set elems : List V := (Finset.univ : Finset V).toList
  set row : V → V := fun y ↦ if y ∈ elems then cayleyTable V (x₀, y) else x₀
  have hrow : ∀ y : V, row y = x₀ * y := fun y ↦ by simp [row, elems, Finset.mem_toList]
  have he : (elems.find? (fun y ↦ decide (row y = x₀))).getD x₀ = 1 := by
    cases hfind : elems.find? (fun y ↦ decide (row y = x₀)) with
    | none =>
      have hnone := List.find?_eq_none.mp hfind 1 (Finset.mem_toList.mpr (Finset.mem_univ 1))
      simp [hrow] at hnone
    | some e' =>
      have hmul : x₀ * e' = x₀ := by simpa [hrow] using List.find?_some hfind
      simpa using mul_left_cancel (a := x₀) (by simpa [mul_one] using hmul)
  rw [he]
  exact reconstructLoop_eval_cayleyTable (V := V) (Nat.log 2 (Fintype.card V)) [] 0
    (by simp) (by omega)

/-- Pure (zero-query) selection of a subgroup carrier of cardinality $m$ from a table $T$. -/
private noncomputable def selectSubgroupOfOrder {V : Type*} [Fintype V]
    (m : ℕ) (T : V × V → V) : Option (Finset V) := by
  classical
  exact if h : ∃ H : Finset V, H.card = m ∧ IsFiniteSubgroupCarrier T H then some h.choose else none

/-- Deterministic adaptive query decision tree returning `some H` for a subgroup carrier $H$ of
order $m$ if one exists (and `none` otherwise) in at most $n(\lfloor \log_2 n \rfloor + 1)$
queries. -/
noncomputable def subgroupOfOrderTree (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V]
    (m : ℕ) : DTree (V × V) V (Option (Finset V)) :=
  mapTree (selectSubgroupOfOrder m) (reconstructGroupTableTree V)

/-- For every table $T : V \times V \to V$, `subgroupOfOrderTree V m` makes at most
$n(\lfloor \log_2 n \rfloor + 1)$ queries. -/
theorem subgroupOfOrderTree_cost_le (V : Type*) [Fintype V] [DecidableEq V] [Nonempty V]
    (m : ℕ) (T : V × V → V) :
    (subgroupOfOrderTree V m).cost T ≤ Nat.card V * (Nat.log 2 (Nat.card V) + 1) := by
  rw [subgroupOfOrderTree, mapTree_cost]
  exact reconstructGroupTableTree_cost_le V T

private theorem card_subgroup_eq_finset_card {V : Type*} [Group V]
    {K : Subgroup V} {H : Finset V} (hHK : (H : Set V) = (K : Set V)) :
    Nat.card K = H.card := by
  have h1 : Nat.card K = Nat.card (K : Set V) := rfl
  rw [h1, ← hHK, Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- For every finite group structure on $V$ and every $m \in \mathbb{N}$, `subgroupOfOrderTree V m`
returns `some H` on `cayleyTable V` iff $V$ admits a subgroup of order $m$. -/
theorem subgroupOfOrderTree_eval_some_iff {V : Type*} [Group V] [Fintype V] [DecidableEq V]
    (m : ℕ) :
    (∃ H, (subgroupOfOrderTree V m).eval (cayleyTable V) = some H) ↔
      ∃ K : Subgroup V, Nat.card K = m := by
  classical
  rw [subgroupOfOrderTree, mapTree_eval, reconstructGroupTableTree_eval, selectSubgroupOfOrder]
  split_ifs with hex
  · refine ⟨fun _ ↦ ?_, fun _ ↦ ⟨hex.choose, rfl⟩⟩
    obtain ⟨H, hHcard, hHcar⟩ := hex
    obtain ⟨K, hHK⟩ := isFiniteSubgroupCarrier_cayleyTable_iff.mp hHcar
    exact ⟨K, (card_subgroup_eq_finset_card hHK).trans hHcard⟩
  · refine ⟨fun ⟨_, hH⟩ ↦ by simp at hH, fun ⟨K, hK⟩ ↦ ?_⟩
    exfalso; apply hex
    let H : Finset V := Finset.univ.filter (· ∈ K)
    have hHK : (H : Set V) = (K : Set V) := by ext x; simp [H]
    exact ⟨H, (card_subgroup_eq_finset_card hHK).symm.trans hK,
      isFiniteSubgroupCarrier_cayleyTable_iff.mpr ⟨K, hHK⟩⟩

/-- Whenever `subgroupOfOrderTree V m` returns `some H` on `cayleyTable V`, $H$ has cardinality
$m$ and equals the carrier of a subgroup $K \le V$. -/
theorem subgroupOfOrderTree_eval_spec {V : Type*} [Group V] [Fintype V] [DecidableEq V]
    {m : ℕ} {H : Finset V}
    (heval : (subgroupOfOrderTree V m).eval (cayleyTable V) = some H) :
    H.card = m ∧ ∃ K : Subgroup V, (H : Set V) = (K : Set V) := by
  classical
  rw [subgroupOfOrderTree, mapTree_eval, reconstructGroupTableTree_eval,
    selectSubgroupOfOrder] at heval
  split_ifs at heval with hex
  simp only [Option.some.injEq] at heval
  subst heval
  exact ⟨hex.choose_spec.1, isFiniteSubgroupCarrier_cayleyTable_iff.mp hex.choose_spec.2⟩

/-- For every finite abelian group $V$ and every divisor $m \mid |V|$, `subgroupOfOrderTree V m`
returns a subgroup carrier $H$ of exact cardinality $m$. -/
theorem subgroupOfOrderTree_eval_commGroup_of_dvd {V : Type*} [CommGroup V] [Fintype V]
    [DecidableEq V] {m : ℕ} (hm : m ∣ Nat.card V) :
    ∃ H : Finset V,
      (subgroupOfOrderTree V m).eval (cayleyTable V) = some H ∧
      H.card = m ∧
      ∃ K : Subgroup V, (H : Set V) = (K : Set V) := by
  have hexK : ∃ K : Subgroup V, Nat.card K = m := ⟨findSubgroup V m, findSubgroup_card_eq hm⟩
  obtain ⟨H, hH⟩ := (subgroupOfOrderTree_eval_some_iff (V := V) m).mpr hexK
  exact ⟨H, hH, subgroupOfOrderTree_eval_spec hH⟩

private theorem succ_sq_le_four_mul_two_pow : ∀ k : ℕ, (k + 1) ^ 2 ≤ 4 * 2 ^ k
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | k + 3 => by
      have ih := succ_sq_le_four_mul_two_pow (k + 2)
      have hsq : (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := by
        have hdiff : (k + 4) ^ 2 + (k ^ 2 + 4 * k + 2) = 2 * (k + 3) ^ 2 := by ring
        omega
      calc
        (k + 4) ^ 2 ≤ 2 * (k + 3) ^ 2 := hsq
        _ ≤ 2 * (4 * 2 ^ (k + 2)) := Nat.mul_le_mul_left 2 ih
        _ = 4 * 2 ^ (k + 3) := by ring

/-- **Formal Refutation of the $\Omega(n^2)$ Query Lower Bound**: for every $c > 0$, there exists
$N_0 \in \mathbb{N}$ such that for every finite nonempty type $V$ of cardinality $n = |V| \ge N_0$
and every $m \in \mathbb{N}$, there is a single deterministic Cayley-table query tree (independent
of the group law) making strictly fewer than $c n^2$ queries on *every* table $T : V \times V \to V$
that decides and constructs a subgroup of order $m$ for every finite group structure on $V$ (and
always succeeds on every finite abelian group structure whenever $m \mid n$). -/
theorem refutation_prop_4_1_subquadratic_subgroup_query_complexity.{u} :
    ∀ c : ℝ, 0 < c →
      ∃ N₀ : ℕ,
        ∀ (V : Type u) [Fintype V] [DecidableEq V] [Nonempty V],
          N₀ ≤ Nat.card V →
          ∀ m : ℕ,
            ∃ tree : DTree (V × V) V (Option (Finset V)),
              (∀ T : V × V → V, (tree.cost T : ℝ) < c * (Nat.card V : ℝ) ^ 2) ∧
              (∀ [Group V],
                ((∃ H, tree.eval (cayleyTable V) = some H) ↔
                  ∃ K : Subgroup V, Nat.card K = m) ∧
                ∀ H, tree.eval (cayleyTable V) = some H →
                  H.card = m ∧ ∃ K : Subgroup V, (H : Set V) = (K : Set V)) ∧
              (∀ [CommGroup V], m ∣ Nat.card V →
                ∃ H, tree.eval (cayleyTable V) = some H ∧
                  H.card = m ∧ ∃ K : Subgroup V, (H : Set V) = (K : Set V)) := by
  intro c hc
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (4 / c ^ 2)
  refine ⟨max N₁ 1, fun V _ _ _ hN m ↦ ⟨subgroupOfOrderTree V m, ?_, ?_, ?_⟩⟩
  · intro T
    have hn_ge1 : 1 ≤ Nat.card V := le_trans (le_max_right N₁ 1) hN
    have hn_pos : (0 : ℝ) < (Nat.card V : ℝ) := by exact_mod_cast hn_ge1
    have h4_lt : (4 : ℝ) < c ^ 2 * (Nat.card V : ℝ) := by
      have hdiv : 4 / c ^ 2 < (Nat.card V : ℝ) :=
        lt_of_lt_of_le hN₁ (by exact_mod_cast le_trans (le_max_left N₁ 1) hN)
      exact (div_lt_iff₀ (sq_pos_of_pos hc)).mp hdiv |> fun h ↦ by linarith
    have hlog_sq_real : ((Nat.log 2 (Nat.card V) + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (Nat.card V : ℝ) := by
      exact_mod_cast (succ_sq_le_four_mul_two_pow (Nat.log 2 (Nat.card V))).trans
        (Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 (by omega)))
    have hlog_lt : ((Nat.log 2 (Nat.card V) + 1 : ℕ) : ℝ) < c * (Nat.card V : ℝ) := by
      have hsq_lt :
          ((Nat.log 2 (Nat.card V) + 1 : ℕ) : ℝ) ^ 2 < (c * (Nat.card V : ℝ)) ^ 2 := by
        calc
          ((Nat.log 2 (Nat.card V) + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (Nat.card V : ℝ) := hlog_sq_real
          _ < (c ^ 2 * (Nat.card V : ℝ)) * (Nat.card V : ℝ) := mul_lt_mul_of_pos_right h4_lt hn_pos
          _ = (c * (Nat.card V : ℝ)) ^ 2 := by ring
      have hnonneg : (0 : ℝ) ≤ ((Nat.log 2 (Nat.card V) + 1 : ℕ) : ℝ) := by positivity
      have hcn_pos : (0 : ℝ) < c * (Nat.card V : ℝ) := mul_pos hc hn_pos
      by_contra hle; push Not at hle; nlinarith
    have hcost_real :
        ((subgroupOfOrderTree V m).cost T : ℝ) ≤
          (Nat.card V : ℝ) * ((Nat.log 2 (Nat.card V) + 1 : ℕ) : ℝ) := by
      exact_mod_cast subgroupOfOrderTree_cost_le V m T
    calc
      ((subgroupOfOrderTree V m).cost T : ℝ)
        ≤ (Nat.card V : ℝ) * ((Nat.log 2 (Nat.card V) + 1 : ℕ) : ℝ) := hcost_real
      _ < (Nat.card V : ℝ) * (c * (Nat.card V : ℝ)) := mul_lt_mul_of_pos_left hlog_lt hn_pos
      _ = c * (Nat.card V : ℝ) ^ 2 := by ring
  · intro _
    exact ⟨subgroupOfOrderTree_eval_some_iff m, fun _ hH ↦ subgroupOfOrderTree_eval_spec hH⟩
  · intro _ hm
    exact subgroupOfOrderTree_eval_commGroup_of_dvd hm

/-- **Standing-Hypothesis Non-Vacuity**: witnesses that the standing hypotheses of the Cayley-table
subgroup problem are jointly inhabited by non-abelian $S_3$ ($n = 6, m = 3$), non-cyclic abelian
$\mathbb{Z}_2 \times \mathbb{Z}_6$ ($n = 12, m = 4$), and arbitrarily large finite abelian groups
$\mathbb{Z}_2 \times \mathbb{Z}_{2k+2}$ with proper divisor $2k + 2$. -/
theorem nonvacuity_prop_4_1_standing_hypotheses :
    (Nat.card (Equiv.Perm (Fin 3)) = 6 ∧
      (∃ a b : Equiv.Perm (Fin 3), a * b ≠ b * a) ∧
      (reconstructGroupTableTree (Equiv.Perm (Fin 3))).eval
        (cayleyTable (Equiv.Perm (Fin 3))) = cayleyTable (Equiv.Perm (Fin 3)) ∧
      ∃ H : Finset (Equiv.Perm (Fin 3)),
        (subgroupOfOrderTree (Equiv.Perm (Fin 3)) 3).eval
          (cayleyTable (Equiv.Perm (Fin 3))) = some H ∧
        H.card = 3 ∧
        ∃ K : Subgroup (Equiv.Perm (Fin 3)), (H : Set (Equiv.Perm (Fin 3))) = (K : Set _)) ∧
    (Nat.card (Multiplicative (ZMod 2 × ZMod 6)) = 12 ∧
      ∃ H : Finset (Multiplicative (ZMod 2 × ZMod 6)),
        (subgroupOfOrderTree (Multiplicative (ZMod 2 × ZMod 6)) 4).eval
          (cayleyTable (Multiplicative (ZMod 2 × ZMod 6))) = some H ∧
        H.card = 4 ∧
        ∃ K : Subgroup (Multiplicative (ZMod 2 × ZMod 6)),
          (H : Set (Multiplicative (ZMod 2 × ZMod 6))) = (K : Set _)) ∧
    (∀ N₀ : ℕ, ∃ k : ℕ,
      let G := Multiplicative (ZMod 2 × ZMod (2 * k + 2))
      N₀ ≤ Nat.card G ∧
      1 < 2 * k + 2 ∧
      2 * k + 2 < Nat.card G ∧
      2 * k + 2 ∣ Nat.card G ∧
      ∃ H : Finset G,
        (subgroupOfOrderTree G (2 * k + 2)).eval (cayleyTable G) = some H ∧
        H.card = 2 * k + 2 ∧
        ∃ K : Subgroup G, (H : Set G) = (K : Set G)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hcardS3 : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
    let s1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let s2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let c3 : Equiv.Perm (Fin 3) := s1 * s2
    have hord_c3 : orderOf c3 = 3 := by
      refine orderOf_eq_of_pow_and_pow_div_prime (by decide) fun p hp hpd ↦ ?_
      have hp3 : p = 3 := by
        have hle : p ≤ 3 := Nat.le_of_dvd (by decide) hpd
        interval_cases p <;> simp_all +decide
      subst hp3; decide
    have hexK3 : ∃ K : Subgroup (Equiv.Perm (Fin 3)), Nat.card K = 3 :=
      ⟨Subgroup.zpowers c3, by rw [Nat.card_zpowers, hord_c3]⟩
    obtain ⟨H, hH⟩ := (subgroupOfOrderTree_eval_some_iff (V := Equiv.Perm (Fin 3)) 3).mpr hexK3
    exact ⟨hcardS3, ⟨s1, s2, by decide⟩, reconstructGroupTableTree_eval (Equiv.Perm (Fin 3)),
      H, hH, subgroupOfOrderTree_eval_spec hH⟩
  · have hcard12 : Nat.card (Multiplicative (ZMod 2 × ZMod 6)) = 12 := by
      rw [Nat.card_eq_fintype_card]; decide
    exact ⟨hcard12, subgroupOfOrderTree_eval_commGroup_of_dvd (by rw [hcard12]; decide)⟩
  · intro N₀
    refine ⟨N₀, ?_⟩
    dsimp only
    let G := Multiplicative (ZMod 2 × ZMod (2 * N₀ + 2))
    have hcardG : Nat.card G = 4 * N₀ + 4 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd,
        Fintype.card_prod, ZMod.card, ZMod.card]
      omega
    have hdvd : 2 * N₀ + 2 ∣ Nat.card G := by rw [hcardG]; exact ⟨2, by omega⟩
    exact ⟨by rw [hcardG]; omega, by omega, by rw [hcardG]; omega, hdvd,
      subgroupOfOrderTree_eval_commGroup_of_dvd hdvd⟩

/-- **Zero-Query Promised-Group Counterexample at $m = n$**: for any finite abelian group $G$ of
order $n = |G| \ge 1$, the constant leaf tree `DTree.leaf ⊤` returns a subgroup of order
$m = n \mid n$ with $0 < n^2$ queries. -/
theorem counterexample_prop_4_1_promised_group_zero_queries
    (G : Type*) [CommGroup G] [Finite G] :
    let n := Nat.card G
    let m := n
    0 < m ∧
      m ∣ n ∧
      ∃ tree : DTree (G × G) G (Subgroup G),
        Nat.card (tree.eval (cayleyTable G)) = m ∧
        tree.cost (cayleyTable G) = 0 ∧
        tree.cost (cayleyTable G) < n ^ 2 := by
  dsimp only
  have hpos : 0 < Nat.card G := Nat.card_pos
  refine ⟨hpos, dvd_rfl, DTree.leaf (⊤ : Subgroup G), by simp, rfl, ?_⟩
  rw [DTree.cost_leaf]
  exact pow_pos hpos 2

end SubquadraticReconstruction

end Papers.arxiv_2503_11238

end

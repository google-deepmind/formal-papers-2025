module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily Buslov, "When a forest, narrowed to
   an atom of subset algebra, turns out to be a tree", arXiv:2501.19068,
   https://arxiv.org/abs/2501.19068v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_19068.Defs
public import Papers.arxiv_2501_19068.TreePartition

/-!
# Concrete Weighted Digraph Examples for Subset-Algebra Atoms and Sharpness

This module formalizes the two concrete finite weighted digraph examples from Vasily Buslov,
*"When a forest, narrowed to an atom of subset algebra, turns out to be a tree"*
(`arXiv:2501.19068v3`), under standard Lean axioms:

1. **Six-vertex digraph with a two-vertex unlabeled atom**:
   `Ex1Vert`, `ex1WeightedDigraph`, `ex1ForestF`, `ex1ForestF'`, `ex1Forest3`, atoms `ex1AtomL`,
   `ex1AtomU`, `ex1AtomM`, and disjoint root sets `ex1SetA`, `ex1SetA'`. We prove `kInForests 1`
   is empty (`minForestWeight 1 = ⊤`), compute `minForestWeight 2 = 8` and `minForestWeight 3 = 5`
   (`IsStrictConvexAt ex1WeightedDigraph 2`), show `atomsAt 2 = atomsAt 3` and
   `algebraAt 2 = algebraAt 3` while `ex1AtomU` transitions from unlabeled (`k = 2`) to labeled
   (`k = 3`), verify `AtomTreeHypothesis ex1WeightedDigraph 2`, and establish the disjoint tree
   partitions and distinct atom-induced trees of `ex1ForestF` and `ex1ForestF'`.
2. **Four-vertex digraph demonstrating sharpness of restriction to next-level atoms**:
   `Ex2Vert`, `ex2WeightedDigraph`, and minimal forests `ex2Forest1`–`ex2Forest4`. We compute
   `minForestWeight k` for `k ∈ {0, 1, 2, 3, 4, 5}`, prove strict convexity for `k ∈ {1, 2, 3, 4}`
   and unique minimality `minKInForests k = {ex2Forest_k}`, verify that `ex2Forest1` restricts to
   a tree on `{a, b, c} ∈ labeledAtomsAt 2` outside `inducedForests (minKInForests 2) {a, b, c}`,
   and prove `¬ (ex2Forest1.induce {a, b}).IsInTree` for `{a, b} ∈ labeledAtomsAt 3`.

## Source correspondence

- `main.tex` (`arXiv:2501.19068v3`):
  - Lines 1281--1392 (Figure 9 `\label{woody}`, Example 1): `Ex1Vert`, `ex1WeightedDigraph`,
    `ex1ForestF`, `ex1ForestF'`, `ex1Forest3`, `ex1AtomL`, `ex1AtomU`, `ex1AtomM`, `ex1SetA`,
    `ex1SetA'`, and the minimal-forest, atom, labeled/unlabeled, and tree-partition theorems.
  - Lines 1419--1510 (Figure 10 `\label{ato}`, Example 2): `Ex2Vert`, `ex2WeightedDigraph`,
    `ex2Forest1`, `ex2Forest2`, `ex2Forest3`, `ex2Forest4`, `ex2AtomABC`, `ex2AtomAB`,
    `ex2_sharpness_restrictions`, and `ex2_errata_nonminimal_counterexample`.

## Formalization Notes

- `main.tex:1424, 1507` (`arXiv:2501.19068v3`, Example 2) asserts
  `{F_k} = F^k = \tilde{F}^k` for `k ∈ {1, 2, 3, 4}` and `F_1|_{a,b,c} ∉ F^2|_{a,b,c}` (missing
  the minimal-weight tilde on `F^2` and `F^3`). Both `ex2Graph.kInForests 2` (`5` forests) and
  `ex2Graph.kInForests 3` (`4` forests) contain heavier non-minimal forests; in particular,
  `{(a, c), (c, b)} ∈ ex2Graph.kInForests 2` restricts to `ex2Forest1.induce ex2AtomABC`
  (`ex2_errata_nonminimal_counterexample`). The sharp claims hold for `minKInForests`.
-/

public section

namespace Papers.arxiv_2501_19068

open Digraph WeightedDigraph Finset Function Relation

/-! ### Generic small-graph and indicator utilities -/

private lemma isAcyclic_of_rank {V : Type*} (D : Digraph V) (rank : V → ℕ)
    (hr : ∀ u v, D.Adj u v → rank v < rank u) : D.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  intro v hv
  have hlt : ∀ {a b : V}, TransGen D.Adj a b → rank b < rank a := fun hab ↦ by
    induction hab with
    | single h => exact hr _ _ h
    | tail _ h ih => exact lt_trans (hr _ _ h) ih
  exact Nat.lt_irrefl (rank v) (hlt hv)

private lemma witness_mem_kInForests {V : Type*} {G F : Digraph V} (hle : F ≤ G)
    (rank : V → ℕ) (hr : ∀ u v, F.Adj u v → rank v < rank u)
    (hout : ∀ u v₁ v₂, F.Adj u v₁ → F.Adj u v₂ → v₁ = v₂) {k : ℕ}
    (hcnt : F ≤ G → F.IsInForest → (F.inForestRootCount : ℝ) = k) : F ∈ G.kInForests k :=
  have hFin : F.IsInForest := Digraph.isInForest_iff.mpr ⟨isAcyclic_of_rank F rank hr, hout⟩
  Digraph.mem_kInForests_iff.mpr ⟨hle, hFin, by exact_mod_cast hcnt hle hFin⟩

private lemma inSubtreeVerts_subset_of_closed {V : Type*} (F : Digraph V) {r : V}
    {S : Set V} (hr : r ∈ S) (hclosed : ∀ u v, F.Adj u v → v ∈ S → u ∈ S) :
    F.inSubtreeVerts r ⊆ S := by
  intro v hv; rw [Digraph.mem_inSubtreeVerts_iff] at hv
  induction hv using ReflTransGen.head_induction_on with
  | refl => exact hr
  | head huv _ ih => exact hclosed _ _ huv ih

private lemma inSubtreeVerts_singleton_eq {V : Type*} (F : Digraph V) (r : V)
    (hnone : ∀ x, ¬ F.Adj x r) : F.inSubtreeVerts r = {r} := by
  refine Set.Subset.antisymm (inSubtreeVerts_subset_of_closed F (S := {r}) rfl
    fun u _ huv hv ↦ False.elim (hnone u (Set.mem_singleton_iff.mp hv ▸ huv))) fun v hv ↦ ?_
  rw [Digraph.mem_inSubtreeVerts_iff, Set.mem_singleton_iff.mp hv]

private lemma inSubtreeVerts_pair_eq {V : Type*} (F : Digraph V) (u r : V) (hur : F.Adj u r)
    (hclosed : ∀ x y, F.Adj x y → (y = r ∨ y = u) → (x = r ∨ x = u)) :
    F.inSubtreeVerts r = {r, u} := by
  refine Set.Subset.antisymm (inSubtreeVerts_subset_of_closed F (S := {r, u}) (Or.inl rfl)
    fun x y hxy hy ↦ hclosed x y hxy
      (by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hy)) fun v hv ↦ ?_
  rw [Digraph.mem_inSubtreeVerts_iff]
  rcases hv with rfl | rfl <;> [exact .refl; exact .single hur]

private lemma isInTree_of_two_vert_adj {V : Type*} {F : Digraph V} {S : Set V}
    {u r : V} (hr : r ∈ S) (hne : u ≠ r) (hS : ∀ x ∈ S, x = u ∨ x = r)
    (hur : F.Adj u r) (hnor : ¬ F.Adj r u) (hloopless : F.IsLoopless) :
    (F.induce S).IsInTree := by
  classical
  let root : S := ⟨r, hr⟩
  refine Digraph.isInTree_of_parentMap (F.induce S) root (fun _ ↦ root)
    (fun x ↦ if x.1 = r then 0 else 1) ?_ fun ⟨x, _⟩ hne_root ↦ by
      simp [root, show x ≠ r from fun h ↦ hne_root (Subtype.ext h)]
  intro ⟨x, hx⟩ ⟨y, hy⟩; rw [Digraph.induce_adj]
  rcases hS x hx with rfl | rfl <;> rcases hS y hy with rfl | rfl
  · exact ⟨fun h ↦ (hloopless.not_adj_self _ h).elim,
      fun ⟨_, heq⟩ ↦ (hne (congrArg Subtype.val heq).symm).elim⟩
  · exact ⟨fun _ ↦ ⟨fun heq ↦ hne (congrArg Subtype.val heq), rfl⟩, fun _ ↦ hur⟩
  · exact ⟨fun h ↦ (hnor h).elim, fun ⟨h, _⟩ ↦ (h (Subtype.ext rfl)).elim⟩
  · exact ⟨fun h ↦ (hloopless.not_adj_self _ h).elim, fun ⟨h, _⟩ ↦ (h (Subtype.ext rfl)).elim⟩

private lemma minForestWeight_eq_coe_of_witness {V : Type*} [Finite V] {W : WeightedDigraph V}
    {k : ℕ} {F₀ : Digraph V} (hF₀ : F₀ ∈ W.graph.kInForests k) {c : ℝ} (hc : W.totalWeight F₀ = c)
    (hmin : ∀ F ∈ W.graph.kInForests k, c ≤ W.totalWeight F) :
    W.minForestWeight k = (c : EReal) := by
  obtain ⟨G, hG⟩ := W.exists_mem_minKInForests_of_nonempty ⟨F₀, hF₀⟩
  obtain ⟨hGk, hGw⟩ := WeightedDigraph.mem_minKInForests_iff.mp hG
  refine le_antisymm (hc ▸ W.minForestWeight_le_of_mem hF₀) ?_
  rw [← hGw, EReal.coe_le_coe_iff]; exact hmin G hGk

private lemma minForestWeight_eq_top_of_kInForests_empty {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} (hemp : W.graph.kInForests k = ∅) :
    W.minForestWeight k = ⊤ := by
  apply W.minForestWeight_eq_top_of_empty; ext F; simp [WeightedDigraph.mem_minKInForests_iff, hemp]

private lemma minKInForests_singleton_of_unique {V : Type*} [Finite V] {W : WeightedDigraph V}
    {k : ℕ} {F₀ : Digraph V} {c : ℝ} (hF₀ : F₀ ∈ W.graph.kInForests k)
    (hc : W.totalWeight F₀ = c) (hm : W.minForestWeight k = (c : EReal))
    (huniq : ∀ F ∈ W.graph.kInForests k, W.totalWeight F = c → F = F₀) :
    W.minKInForests k = {F₀} := by
  ext F; rw [WeightedDigraph.mem_minKInForests_iff, Set.mem_singleton_iff, hm, EReal.coe_eq_coe_iff]
  exact ⟨fun ⟨hF, hw⟩ ↦ huniq F hF hw, fun h ↦ h ▸ ⟨hF₀, hc⟩⟩

private lemma mem_unlabeledAtomsAt_iff_mem_and_not_mem {V : Type*} [Finite V]
    {W : WeightedDigraph V} {k : ℕ} {E : Set V} :
    E ∈ unlabeledAtomsAt W k ↔ E ∈ atomsAt W k ∧ E ∉ labeledAtomsAt W k := by
  rw [mem_unlabeledAtomsAt_iff, mem_labeledAtomsAt_iff, mem_atomsAt_iff]; tauto

private noncomputable def ind (P : Prop) : ℝ :=
  let _ := Classical.propDecidable P
  if P then 1 else 0

private lemma ind_bounds (P : Prop) : 0 ≤ ind P ∧ ind P ≤ 1 := by
  dsimp [ind]; split_ifs <;> norm_num
private lemma ind_zero_or_one (P : Prop) : ind P = 0 ∨ ind P = 1 := by
  dsimp [ind]; split_ifs <;> simp
private lemma ind_eq_one_iff (P : Prop) : ind P = 1 ↔ P := by
  dsimp [ind]; split_ifs with h <;> simp [h]
private lemma ind_eq_zero_iff (P : Prop) : ind P = 0 ↔ ¬ P := by
  dsimp [ind]; split_ifs with h <;> simp [h]
private lemma ind_add_le_one {P Q : Prop} (h : ¬ (P ∧ Q)) : ind P + ind Q ≤ 1 := by
  dsimp [ind]; split_ifs <;> simp_all
private lemma ite_const_eq_mul_ind (P : Prop) [Decidable P] (c : ℝ) :
    (if P then c else 0) = c * ind P := by dsimp [ind]; split_ifs <;> simp
private lemma iff_not_of_ind_add_eq_one {P Q : Prop} (h : ind P + ind Q = 1) : P ↔ ¬ Q := by
  rcases ind_zero_or_one P with hP | hP
  · have hQ : ind Q = 1 := by linarith
    simp [(ind_eq_zero_iff P).mp hP, (ind_eq_one_iff Q).mp hQ]
  · have hQ : ind Q = 0 := by linarith
    simp [(ind_eq_one_iff P).mp hP, (ind_eq_zero_iff Q).mp hQ]
private lemma ind_sink_one {P Q : Prop} (hiff : P ↔ ¬ Q) : ind P = 1 - ind Q := by
  dsimp [ind]; by_cases hQ : Q <;> simp [hiff, hQ]
private lemma ind_sink_pair {P Q R : Prop} (hiff : P ↔ ¬ (Q ∨ R)) (hdisj : ¬ (Q ∧ R)) :
    ind P = 1 - ind Q - ind R := by
  dsimp [ind]; by_cases hQ : Q <;> by_cases hR : R <;> simp [hiff, hQ, hR] at hdisj ⊢

/-! ### Six-vertex weighted digraph with an unlabeled atom -/

/-- Six-vertex set for the weighted digraph with an unlabeled two-vertex atom. -/
inductive Ex1Vert : Type where | alpha | beta | gamma | zeta | eta | xi deriving DecidableEq, Repr

/-- Finite enumeration of `Ex1Vert`. -/
instance instFintypeEx1Vert : Fintype Ex1Vert where
  elems := {.alpha, .beta, .gamma, .zeta, .eta, .xi}
  complete v := by cases v <;> simp

/-- `Ex1Vert` is nonempty. -/
instance instNonemptyEx1Vert : Nonempty Ex1Vert := ⟨.alpha⟩

/-- Cardinality of `Ex1Vert` is `6`. -/
@[simp] theorem ex1Vert_card : Fintype.card Ex1Vert = 6 := by
  have h : ({.alpha, .beta, .gamma, .zeta, .eta, .xi} : Finset Ex1Vert).card = 6 := by
    simp [Finset.card_insert_of_notMem]
  exact h

private lemma ex1Vert_sum {M : Type*} [AddCommMonoid M] (inst : Fintype Ex1Vert) (f : Ex1Vert → M) :
    ∑ u ∈ @Finset.univ Ex1Vert inst, f u =
      f .alpha + f .beta + f .gamma + f .zeta + f .eta + f .xi := by
  have hu : @Finset.univ Ex1Vert inst = {.alpha, .beta, .gamma, .zeta, .eta, .xi} := by
    ext x; cases x <;> simp
  rw [hu]; simp [Finset.sum_insert, add_assoc]

/-- Underlying directed graph on `Ex1Vert`. -/
def ex1Graph : Digraph Ex1Vert :=
  ⟨fun u v ↦ (u = .gamma ∧ v = .xi) ∨ (u = .xi ∧ v = .gamma) ∨ (u = .beta ∧ v = .eta) ∨
    (u = .eta ∧ v = .beta) ∨ (u = .alpha ∧ v = .zeta) ∨ (u = .zeta ∧ v = .alpha) ∨
    (u = .beta ∧ v = .gamma) ∨ (u = .eta ∧ v = .zeta)⟩
/-- Definitional unfolding of `ex1Graph`. -/
theorem ex1Graph_def : ex1Graph = ⟨fun u v ↦ (u = .gamma ∧ v = .xi) ∨ (u = .xi ∧ v = .gamma) ∨
    (u = .beta ∧ v = .eta) ∨ (u = .eta ∧ v = .beta) ∨ (u = .alpha ∧ v = .zeta) ∨
    (u = .zeta ∧ v = .alpha) ∨ (u = .beta ∧ v = .gamma) ∨ (u = .eta ∧ v = .zeta)⟩ := by rfl
/-- Adjacency characterization for `ex1Graph`. -/
@[simp] theorem ex1Graph_adj (u v : Ex1Vert) : ex1Graph.Adj u v ↔
    (u = .gamma ∧ v = .xi) ∨ (u = .xi ∧ v = .gamma) ∨ (u = .beta ∧ v = .eta) ∨
    (u = .eta ∧ v = .beta) ∨ (u = .alpha ∧ v = .zeta) ∨ (u = .zeta ∧ v = .alpha) ∨
    (u = .beta ∧ v = .gamma) ∨ (u = .eta ∧ v = .zeta) := by rfl

/-- Real arc weight function on `Ex1Vert`. -/
def ex1Weight (u v : Ex1Vert) : ℝ :=
  if u = .gamma ∧ v = .xi then 2 else if u = .xi ∧ v = .gamma then 2
  else if u = .beta ∧ v = .eta then 1 else if u = .eta ∧ v = .beta then 1
  else if u = .alpha ∧ v = .zeta then 2 else if u = .zeta ∧ v = .alpha then 2
  else if u = .beta ∧ v = .gamma then 3 else if u = .eta ∧ v = .zeta then 3 else 0
/-- Definitional unfolding of `ex1Weight`. -/
theorem ex1Weight_def : ex1Weight = fun u v ↦
    if u = .gamma ∧ v = .xi then 2 else if u = .xi ∧ v = .gamma then 2
    else if u = .beta ∧ v = .eta then 1 else if u = .eta ∧ v = .beta then 1
    else if u = .alpha ∧ v = .zeta then 2 else if u = .zeta ∧ v = .alpha then 2
    else if u = .beta ∧ v = .gamma then 3 else if u = .eta ∧ v = .zeta then 3 else 0 := by rfl
/-- Pointwise evaluation of `ex1Weight`. -/
@[simp] theorem ex1Weight_apply (u v : Ex1Vert) : ex1Weight u v =
    if u = .gamma ∧ v = .xi then 2 else if u = .xi ∧ v = .gamma then 2
    else if u = .beta ∧ v = .eta then 1 else if u = .eta ∧ v = .beta then 1
    else if u = .alpha ∧ v = .zeta then 2 else if u = .zeta ∧ v = .alpha then 2
    else if u = .beta ∧ v = .gamma then 3 else if u = .eta ∧ v = .zeta then 3 else 0 := by rfl

/-- Weighted digraph on `Ex1Vert`. -/
def ex1WeightedDigraph : WeightedDigraph Ex1Vert := ⟨ex1Graph, ex1Weight⟩
/-- Definitional unfolding of `ex1WeightedDigraph`. -/
theorem ex1WeightedDigraph_def : ex1WeightedDigraph = ⟨ex1Graph, ex1Weight⟩ := by rfl
/-- Graph projection of `ex1WeightedDigraph`. -/
@[simp] theorem ex1WeightedDigraph_graph : ex1WeightedDigraph.graph = ex1Graph := by rfl
/-- Weight projection of `ex1WeightedDigraph`. -/
@[simp] theorem ex1WeightedDigraph_weight : ex1WeightedDigraph.weight = ex1Weight := by rfl

/-- Minimal two-component entering forest rooted at `alpha` and `gamma`. -/
def ex1ForestF : Digraph Ex1Vert :=
  ⟨fun u v ↦ (u = .zeta ∧ v = .alpha) ∨ (u = .eta ∧ v = .beta) ∨
    (u = .beta ∧ v = .gamma) ∨ (u = .xi ∧ v = .gamma)⟩
/-- Definitional unfolding of `ex1ForestF`. -/
theorem ex1ForestF_def : ex1ForestF = ⟨fun u v ↦ (u = .zeta ∧ v = .alpha) ∨
    (u = .eta ∧ v = .beta) ∨ (u = .beta ∧ v = .gamma) ∨ (u = .xi ∧ v = .gamma)⟩ := by rfl
/-- Adjacency characterization for `ex1ForestF`. -/
@[simp] theorem ex1ForestF_adj (u v : Ex1Vert) : ex1ForestF.Adj u v ↔
    (u = .zeta ∧ v = .alpha) ∨ (u = .eta ∧ v = .beta) ∨
    (u = .beta ∧ v = .gamma) ∨ (u = .xi ∧ v = .gamma) := by rfl

/-- Minimal two-component entering forest rooted at `zeta` and `xi`. -/
def ex1ForestF' : Digraph Ex1Vert :=
  ⟨fun u v ↦ (u = .alpha ∧ v = .zeta) ∨ (u = .beta ∧ v = .eta) ∨
    (u = .eta ∧ v = .zeta) ∨ (u = .gamma ∧ v = .xi)⟩
/-- Definitional unfolding of `ex1ForestF'`. -/
theorem ex1ForestF'_def : ex1ForestF' = ⟨fun u v ↦ (u = .alpha ∧ v = .zeta) ∨
    (u = .beta ∧ v = .eta) ∨ (u = .eta ∧ v = .zeta) ∨ (u = .gamma ∧ v = .xi)⟩ := by rfl
/-- Adjacency characterization for `ex1ForestF'`. -/
@[simp] theorem ex1ForestF'_adj (u v : Ex1Vert) : ex1ForestF'.Adj u v ↔
    (u = .alpha ∧ v = .zeta) ∨ (u = .beta ∧ v = .eta) ∨
    (u = .eta ∧ v = .zeta) ∨ (u = .gamma ∧ v = .xi) := by rfl

/-- Minimal three-component entering forest rooted at `alpha`, `beta`, and `gamma`. -/
def ex1Forest3 : Digraph Ex1Vert :=
  ⟨fun u v ↦ (u = .zeta ∧ v = .alpha) ∨ (u = .eta ∧ v = .beta) ∨ (u = .xi ∧ v = .gamma)⟩
/-- Definitional unfolding of `ex1Forest3`. -/
theorem ex1Forest3_def : ex1Forest3 = ⟨fun u v ↦ (u = .zeta ∧ v = .alpha) ∨
    (u = .eta ∧ v = .beta) ∨ (u = .xi ∧ v = .gamma)⟩ := by rfl
/-- Adjacency characterization for `ex1Forest3`. -/
@[simp] theorem ex1Forest3_adj (u v : Ex1Vert) : ex1Forest3.Adj u v ↔
    (u = .zeta ∧ v = .alpha) ∨ (u = .eta ∧ v = .beta) ∨ (u = .xi ∧ v = .gamma) := by rfl

/-- Top-layer atom `{alpha, zeta}`. -/
def ex1AtomL : Set Ex1Vert := {.alpha, .zeta}
/-- Definitional unfolding of `ex1AtomL`. -/
theorem ex1AtomL_def : ex1AtomL = {.alpha, .zeta} := by rfl
/-- Membership characterization for `ex1AtomL`. -/
@[simp] theorem mem_ex1AtomL_iff {v : Ex1Vert} : v ∈ ex1AtomL ↔ v = .alpha ∨ v = .zeta := by rfl

/-- Middle-layer atom `{beta, eta}`. -/
def ex1AtomU : Set Ex1Vert := {.beta, .eta}
/-- Definitional unfolding of `ex1AtomU`. -/
theorem ex1AtomU_def : ex1AtomU = {.beta, .eta} := by rfl
/-- Membership characterization for `ex1AtomU`. -/
@[simp] theorem mem_ex1AtomU_iff {v : Ex1Vert} : v ∈ ex1AtomU ↔ v = .beta ∨ v = .eta := by rfl
/-- Cardinality of `ex1AtomU` is `2`. -/
theorem ex1AtomU_ncard : ex1AtomU.ncard = 2 := by
  rw [ex1AtomU_def]; exact Set.ncard_pair (by decide)

/-- Bottom-layer atom `{gamma, xi}`. -/
def ex1AtomM : Set Ex1Vert := {.gamma, .xi}
/-- Definitional unfolding of `ex1AtomM`. -/
theorem ex1AtomM_def : ex1AtomM = {.gamma, .xi} := by rfl
/-- Membership characterization for `ex1AtomM`. -/
@[simp] theorem mem_ex1AtomM_iff {v : Ex1Vert} : v ∈ ex1AtomM ↔ v = .gamma ∨ v = .xi := by rfl

/-- Tree-partition root set `{alpha, beta, gamma}` associated to `ex1ForestF`. -/
def ex1SetA : Set Ex1Vert := {.alpha, .beta, .gamma}
/-- Definitional unfolding of `ex1SetA`. -/
theorem ex1SetA_def : ex1SetA = {.alpha, .beta, .gamma} := by rfl
/-- Membership characterization for `ex1SetA`. -/
@[simp] theorem mem_ex1SetA_iff {v : Ex1Vert} :
    v ∈ ex1SetA ↔ v = .alpha ∨ v = .beta ∨ v = .gamma := by rfl

/-- Tree-partition root set `{zeta, eta, xi}` associated to `ex1ForestF'`. -/
def ex1SetA' : Set Ex1Vert := {.zeta, .eta, .xi}
/-- Definitional unfolding of `ex1SetA'`. -/
theorem ex1SetA'_def : ex1SetA' = {.zeta, .eta, .xi} := by rfl
/-- Membership characterization for `ex1SetA'`. -/
@[simp] theorem mem_ex1SetA'_iff {v : Ex1Vert} :
    v ∈ ex1SetA' ↔ v = .zeta ∨ v = .eta ∨ v = .xi := by rfl

private lemma ex1_rootCount_and_weight {F : Digraph Ex1Vert}
    (hle : F ≤ ex1Graph) (hF : F.IsInForest) :
    ind (F.Adj .alpha .zeta) + ind (F.Adj .zeta .alpha) ≤ 1 ∧
    ind (F.Adj .gamma .xi) + ind (F.Adj .xi .gamma) ≤ 1 ∧
    ind (F.Adj .beta .eta) + ind (F.Adj .eta .beta) ≤ 1 ∧
    ind (F.Adj .beta .eta) + ind (F.Adj .beta .gamma) ≤ 1 ∧
    ind (F.Adj .eta .beta) + ind (F.Adj .eta .zeta) ≤ 1 ∧
    (F.inForestRootCount : ℝ) =
      6 - (ind (F.Adj .alpha .zeta) + ind (F.Adj .zeta .alpha) + ind (F.Adj .gamma .xi) +
           ind (F.Adj .xi .gamma) + ind (F.Adj .beta .eta) + ind (F.Adj .beta .gamma) +
           ind (F.Adj .eta .beta) + ind (F.Adj .eta .zeta)) ∧
    ex1WeightedDigraph.totalWeight F =
      2 * ind (F.Adj .alpha .zeta) + 2 * ind (F.Adj .zeta .alpha) + 2 * ind (F.Adj .gamma .xi) +
      2 * ind (F.Adj .xi .gamma) + ind (F.Adj .beta .eta) + 3 * ind (F.Adj .beta .gamma) +
      ind (F.Adj .eta .beta) + 3 * ind (F.Adj .eta .zeta) := by
  have haz : ¬ (F.Adj .alpha .zeta ∧ F.Adj .zeta .alpha) :=
    fun ⟨h1, h2⟩ ↦ hF.isAcyclic .alpha ((TransGen.single h1).tail h2)
  have hgx : ¬ (F.Adj .gamma .xi ∧ F.Adj .xi .gamma) :=
    fun ⟨h1, h2⟩ ↦ hF.isAcyclic .gamma ((TransGen.single h1).tail h2)
  have hbe : ¬ (F.Adj .beta .eta ∧ F.Adj .eta .beta) :=
    fun ⟨h1, h2⟩ ↦ hF.isAcyclic .beta ((TransGen.single h1).tail h2)
  have hbeg : ¬ (F.Adj .beta .eta ∧ F.Adj .beta .gamma) :=
    fun ⟨h1, h2⟩ ↦ absurd (hF.eq_of_adj_left h1 h2) (by decide)
  have hebz : ¬ (F.Adj .eta .beta ∧ F.Adj .eta .zeta) :=
    fun ⟨h1, h2⟩ ↦ absurd (hF.eq_of_adj_left h1 h2) (by decide)
  refine ⟨ind_add_le_one haz, ind_add_le_one hgx, ind_add_le_one hbe, ind_add_le_one hbeg,
    ind_add_le_one hebz, ?_, ?_⟩
  · classical
    rw [Digraph.inForestRootCount_eq_card_filter (F := F), Finset.card_filter,
      Nat.cast_sum, ex1Vert_sum inferInstance]
    have h1 : ∀ P : Prop, ((if P then 1 else 0 : ℕ) : ℝ) = ind P := fun P ↦ by
      dsimp [ind]; split_ifs <;> simp
    simp_rw [h1]
    rw [ind_sink_one (P := F.IsSink .alpha)
        ⟨fun h ↦ h .zeta, fun h v hv ↦ by have := hle hv; cases v <;> simp_all⟩,
      ind_sink_pair (P := F.IsSink .beta)
        ⟨fun h h1 ↦ h1.elim (h .eta) (h .gamma),
          fun h v hv ↦ by have := hle hv; cases v <;> simp_all⟩ hbeg,
      ind_sink_one (P := F.IsSink .gamma)
        ⟨fun h ↦ h .xi, fun h v hv ↦ by have := hle hv; cases v <;> simp_all⟩,
      ind_sink_one (P := F.IsSink .zeta)
        ⟨fun h ↦ h .alpha, fun h v hv ↦ by have := hle hv; cases v <;> simp_all⟩,
      ind_sink_pair (P := F.IsSink .eta)
        ⟨fun h h1 ↦ h1.elim (h .beta) (h .zeta),
          fun h v hv ↦ by have := hle hv; cases v <;> simp_all⟩ hebz,
      ind_sink_one (P := F.IsSink .xi)
        ⟨fun h ↦ h .gamma, fun h v hv ↦ by have := hle hv; cases v <;> simp_all⟩]
    ring
  · rw [WeightedDigraph.totalWeight_def, WeightedDigraph.setWeight_def]
    simp only [Set.mem_univ, ↓reduceIte, ex1WeightedDigraph_weight]
    rw [ex1Vert_sum (Fintype.ofFinite Ex1Vert)]
    simp_rw [ex1Vert_sum (Fintype.ofFinite Ex1Vert)]
    simp only [ex1Weight_apply, reduceCtorEq, and_self, ↓reduceIte, and_false, and_true, ite_self,
      add_zero, zero_add]
    simp_rw [ite_const_eq_mul_ind]; ring

/-- Every spanning entering forest of `ex1Graph` has at least two roots, so `kInForests 1` is
empty and `minForestWeight 1 = ⊤`. -/
theorem ex1Graph_kInForests_one :
    ex1Graph.kInForests 1 = ∅ ∧ ex1WeightedDigraph.minForestWeight 1 = ⊤ := by
  have hk1 : ex1Graph.kInForests 1 = ∅ := by
    ext F; simp only [Digraph.mem_kInForests_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hle, hF, hcnt⟩
    obtain ⟨h1, h2, -, h3, h4, hrc, -⟩ := ex1_rootCount_and_weight hle hF
    rw [hcnt] at hrc; norm_num at hrc; linarith
  exact ⟨hk1, minForestWeight_eq_top_of_kInForests_empty hk1⟩

/-- `ex1ForestF` and `ex1ForestF'` belong to `kInForests 2` with total weight `8`, and `ex1Forest3`
belongs to `kInForests 3` with total weight `5`. -/
theorem ex1_witness_forests_mem_and_weights :
    ex1ForestF ∈ ex1Graph.kInForests 2 ∧ ex1ForestF' ∈ ex1Graph.kInForests 2 ∧
    ex1Forest3 ∈ ex1Graph.kInForests 3 ∧
    ex1WeightedDigraph.totalWeight ex1ForestF = 8 ∧
    ex1WeightedDigraph.totalWeight ex1ForestF' = 8 ∧
    ex1WeightedDigraph.totalWeight ex1Forest3 = 5 := by
  have hF : ex1ForestF ∈ ex1Graph.kInForests 2 :=
    witness_mem_kInForests (fun u v _ ↦ by cases u <;> cases v <;> simp_all)
      (fun | .eta => 2 | .zeta | .beta | .xi => 1 | _ => 0)
      (fun u v _ ↦ by cases u <;> cases v <;> simp_all)
      (fun u v₁ v₂ _ _ ↦ by cases u <;> cases v₁ <;> cases v₂ <;> simp_all)
      fun hle hFin ↦ by rw [(ex1_rootCount_and_weight hle hFin).2.2.2.2.2.1]; simp [ind]; norm_num
  have hF' : ex1ForestF' ∈ ex1Graph.kInForests 2 :=
    witness_mem_kInForests (fun u v _ ↦ by cases u <;> cases v <;> simp_all)
      (fun | .beta => 2 | .alpha | .eta | .gamma => 1 | _ => 0)
      (fun u v _ ↦ by cases u <;> cases v <;> simp_all)
      (fun u v₁ v₂ _ _ ↦ by cases u <;> cases v₁ <;> cases v₂ <;> simp_all)
      fun hle hFin ↦ by rw [(ex1_rootCount_and_weight hle hFin).2.2.2.2.2.1]; simp [ind]; norm_num
  have h3 : ex1Forest3 ∈ ex1Graph.kInForests 3 :=
    witness_mem_kInForests (fun u v _ ↦ by cases u <;> cases v <;> simp_all)
      (fun | .zeta | .eta | .xi => 1 | _ => 0)
      (fun u v _ ↦ by cases u <;> cases v <;> simp_all)
      (fun u v₁ v₂ _ _ ↦ by cases u <;> cases v₁ <;> cases v₂ <;> simp_all)
      fun hle hFin ↦ by rw [(ex1_rootCount_and_weight hle hFin).2.2.2.2.2.1]; simp [ind]; norm_num
  refine ⟨hF, hF', h3, ?_, ?_, ?_⟩
  · obtain ⟨hFle, hFfin, -⟩ := Digraph.mem_kInForests_iff.mp hF
    rw [(ex1_rootCount_and_weight hFle hFfin).2.2.2.2.2.2]; simp [ind]; norm_num
  · obtain ⟨hF'le, hF'fin, -⟩ := Digraph.mem_kInForests_iff.mp hF'
    rw [(ex1_rootCount_and_weight hF'le hF'fin).2.2.2.2.2.2]; simp [ind]; norm_num
  · obtain ⟨h3le, h3fin, -⟩ := Digraph.mem_kInForests_iff.mp h3
    rw [(ex1_rootCount_and_weight h3le h3fin).2.2.2.2.2.2]; simp [ind]; norm_num

private lemma ex1_two_forest_lower {F : Digraph Ex1Vert} (hF : F ∈ ex1Graph.kInForests 2) :
    8 ≤ ex1WeightedDigraph.totalWeight F ∧
    (ex1WeightedDigraph.totalWeight F = 8 →
      (F.Adj .alpha .zeta ↔ ¬ F.Adj .zeta .alpha) ∧
      (F.Adj .gamma .xi ↔ ¬ F.Adj .xi .gamma) ∧
      ((F.Adj .beta .eta ∧ F.Adj .eta .zeta ∧ ¬ F.Adj .beta .gamma ∧ ¬ F.Adj .eta .beta) ∨
       (F.Adj .eta .beta ∧ F.Adj .beta .gamma ∧ ¬ F.Adj .eta .zeta ∧ ¬ F.Adj .beta .eta))) := by
  rw [Digraph.mem_kInForests_iff] at hF
  obtain ⟨hL, hM, hbe, hbeg, hebz, hrc, hwt⟩ := ex1_rootCount_and_weight hF.1 hF.2.1
  rw [hF.2.2] at hrc; norm_num at hrc
  refine ⟨by linarith, fun hw ↦ ?_⟩
  have h1L : ind (F.Adj .alpha .zeta) + ind (F.Adj .zeta .alpha) = 1 := by linarith
  have h1M : ind (F.Adj .gamma .xi) + ind (F.Adj .xi .gamma) = 1 := by linarith
  refine ⟨iff_not_of_ind_add_eq_one h1L, iff_not_of_ind_add_eq_one h1M, ?_⟩
  rcases ind_zero_or_one (F.Adj .beta .eta) with hbe0 | hbe1
  · have heb1 : ind (F.Adj .eta .beta) = 1 := by linarith
    have hbg1 : ind (F.Adj .beta .gamma) = 1 := by linarith
    have hez0 : ind (F.Adj .eta .zeta) = 0 := by linarith
    exact .inr ⟨(ind_eq_one_iff _).mp heb1, (ind_eq_one_iff _).mp hbg1,
      (ind_eq_zero_iff _).mp hez0, (ind_eq_zero_iff _).mp hbe0⟩
  · have heb0 : ind (F.Adj .eta .beta) = 0 := by linarith
    have hbg0 : ind (F.Adj .beta .gamma) = 0 := by linarith
    have hez1 : ind (F.Adj .eta .zeta) = 1 := by linarith
    exact .inl ⟨(ind_eq_one_iff _).mp hbe1, (ind_eq_one_iff _).mp hez1,
      (ind_eq_zero_iff _).mp hbg0, (ind_eq_zero_iff _).mp heb0⟩

private lemma ex1_three_forest_lower {F : Digraph Ex1Vert} (hF : F ∈ ex1Graph.kInForests 3) :
    5 ≤ ex1WeightedDigraph.totalWeight F ∧
    (ex1WeightedDigraph.totalWeight F = 5 →
      (F.Adj .alpha .zeta ↔ ¬ F.Adj .zeta .alpha) ∧
      (F.Adj .gamma .xi ↔ ¬ F.Adj .xi .gamma) ∧
      ((F.Adj .beta .eta ∧ ¬ F.Adj .eta .beta) ∨
       (F.Adj .eta .beta ∧ ¬ F.Adj .beta .eta))) := by
  rw [Digraph.mem_kInForests_iff] at hF
  obtain ⟨hL, hM, hbe, -, -, hrc, hwt⟩ := ex1_rootCount_and_weight hF.1 hF.2.1
  rw [hF.2.2] at hrc; norm_num at hrc
  have hbg0 := (ind_bounds (F.Adj .beta .gamma)).1
  have hez0 := (ind_bounds (F.Adj .eta .zeta)).1
  refine ⟨by linarith, fun hw ↦ ?_⟩
  have h1L : ind (F.Adj .alpha .zeta) + ind (F.Adj .zeta .alpha) = 1 := by linarith
  have h1M : ind (F.Adj .gamma .xi) + ind (F.Adj .xi .gamma) = 1 := by linarith
  refine ⟨iff_not_of_ind_add_eq_one h1L, iff_not_of_ind_add_eq_one h1M, ?_⟩
  rcases ind_zero_or_one (F.Adj .beta .eta) with hbe0 | hbe1
  · have heb1 : ind (F.Adj .eta .beta) = 1 := by linarith
    exact .inr ⟨(ind_eq_one_iff _).mp heb1, (ind_eq_zero_iff _).mp hbe0⟩
  · have heb0 : ind (F.Adj .eta .beta) = 0 := by linarith
    exact .inl ⟨(ind_eq_one_iff _).mp hbe1, (ind_eq_zero_iff _).mp heb0⟩

/-- Minimum weights at `k = 2` and `k = 3`, strict convexity at `k = 2`, and membership of
`ex1ForestF`, `ex1ForestF'`, and `ex1Forest3` in the minimal-forest families. -/
theorem ex1WeightedDigraph_minWeights_and_strictConvex :
    ex1WeightedDigraph.minForestWeight 2 = (8 : ℝ) ∧
    ex1WeightedDigraph.minForestWeight 3 = (5 : ℝ) ∧
    ex1WeightedDigraph.IsStrictConvexAt 2 ∧
    ex1ForestF ∈ ex1WeightedDigraph.minKInForests 2 ∧
    ex1ForestF' ∈ ex1WeightedDigraph.minKInForests 2 ∧
    ex1Forest3 ∈ ex1WeightedDigraph.minKInForests 3 := by
  obtain ⟨hfF, hfF', hf3, hwF, hwF', hw3⟩ := ex1_witness_forests_mem_and_weights
  have hm2 := minForestWeight_eq_coe_of_witness hfF hwF fun F hF ↦ (ex1_two_forest_lower hF).1
  have hm3 := minForestWeight_eq_coe_of_witness hf3 hw3 fun F hF ↦ (ex1_three_forest_lower hF).1
  refine ⟨hm2, hm3, ?_, ?_, ?_, ?_⟩
  · rw [WeightedDigraph.isStrictConvexAt_def]
    change ex1WeightedDigraph.minForestWeight 1 - ex1WeightedDigraph.minForestWeight 2 >
      ex1WeightedDigraph.minForestWeight 2 - ex1WeightedDigraph.minForestWeight 3
    rw [ex1Graph_kInForests_one.2, hm2, hm3, EReal.top_sub_coe, ← EReal.coe_sub]
    exact EReal.coe_lt_top _
  · exact WeightedDigraph.mem_minKInForests_iff.mpr ⟨hfF, by rw [hwF, hm2]⟩
  · exact WeightedDigraph.mem_minKInForests_iff.mpr ⟨hfF', by rw [hwF', hm2]⟩
  · exact WeightedDigraph.mem_minKInForests_iff.mpr ⟨hf3, by rw [hw3, hm3]⟩

private def ex1AtomOf : Ex1Vert → Set Ex1Vert
  | .alpha | .zeta => ex1AtomL | .beta | .eta => ex1AtomU | .gamma | .xi => ex1AtomM

private lemma ex1_subtrees_witnesses :
    ex1ForestF.IsSink .alpha ∧ ex1ForestF.inSubtreeVerts .alpha = ex1AtomL ∧
    ex1ForestF'.IsSink .xi ∧ ex1ForestF'.inSubtreeVerts .xi = ex1AtomM ∧
    ex1Forest3.IsSink .alpha ∧ ex1Forest3.inSubtreeVerts .alpha = ex1AtomL ∧
    ex1Forest3.IsSink .beta ∧ ex1Forest3.inSubtreeVerts .beta = ex1AtomU ∧
    ex1Forest3.IsSink .gamma ∧ ex1Forest3.inSubtreeVerts .gamma = ex1AtomM :=
  ⟨fun _ ↦ by simp, inSubtreeVerts_pair_eq ex1ForestF .zeta .alpha (by simp)
      fun x y _ _ ↦ by cases x <;> cases y <;> simp_all,
   fun _ ↦ by simp, (by
      rw [ex1AtomM_def, Set.pair_comm]
      exact inSubtreeVerts_pair_eq ex1ForestF' .gamma .xi (by simp)
        fun x y _ _ ↦ by cases x <;> cases y <;> simp_all),
   fun _ ↦ by simp, inSubtreeVerts_pair_eq ex1Forest3 .zeta .alpha (by simp)
      fun x y _ _ ↦ by cases x <;> cases y <;> simp_all,
   fun _ ↦ by simp, inSubtreeVerts_pair_eq ex1Forest3 .eta .beta (by simp)
      fun x y _ _ ↦ by cases x <;> cases y <;> simp_all,
   fun _ ↦ by simp, inSubtreeVerts_pair_eq ex1Forest3 .xi .gamma (by simp)
      fun x y _ _ ↦ by cases x <;> cases y <;> simp_all⟩

private lemma ex1_atomThrough_of {S : Set (Digraph Ex1Vert)}
    (hLgen : ex1AtomL ∈ Digraph.forestGenerators S)
    (hMgen : ex1AtomM ∈ Digraph.forestGenerators S)
    (hconn : ∀ G ∈ S, G.IsInForest ∧ (G.Adj .alpha .zeta ∨ G.Adj .zeta .alpha) ∧
      (G.Adj .beta .eta ∨ G.Adj .eta .beta) ∧ (G.Adj .gamma .xi ∨ G.Adj .xi .gamma))
    (u : Ex1Vert) : SetAlgebra.atomThrough (Digraph.forestGenerators S) u = ex1AtomOf u := by
  ext v; rw [SetAlgebra.mem_atomThrough_iff]
  refine ⟨fun hall ↦ ?_, fun hv A hA ↦ ?_⟩
  · have hL := hall ex1AtomL hLgen; have hM := hall ex1AtomM hMgen
    cases u <;> cases v <;> simp_all [ex1AtomOf]
  · obtain ⟨G, hG, r, hr, rfl⟩ := Digraph.mem_forestGenerators_iff.mp hA
    obtain ⟨hGin, hL, hU, hM⟩ := hconn G hG
    have hrootL := hL.elim hGin.inForestRoot_of_adj (fun h ↦ (hGin.inForestRoot_of_adj h).symm)
    have hrootU := hU.elim hGin.inForestRoot_of_adj (fun h ↦ (hGin.inForestRoot_of_adj h).symm)
    have hrootM := hM.elim hGin.inForestRoot_of_adj (fun h ↦ (hGin.inForestRoot_of_adj h).symm)
    rw [hGin.mem_inSubtreeVerts_iff_inForestRoot_eq hr u,
      hGin.mem_inSubtreeVerts_iff_inForestRoot_eq hr v]
    cases u <;> cases v <;> simp_all [ex1AtomOf]

/-- Atoms at `k = 2` and `k = 3`, and coincidence of `algebraAt 2` and `algebraAt 3`. -/
theorem ex1WeightedDigraph_atoms_and_algebra :
    atomsAt ex1WeightedDigraph 2 = {ex1AtomL, ex1AtomU, ex1AtomM} ∧
    atomsAt ex1WeightedDigraph 3 = {ex1AtomL, ex1AtomU, ex1AtomM} ∧
    algebraAt ex1WeightedDigraph 2 = algebraAt ex1WeightedDigraph 3 := by
  obtain ⟨hsF, hvsF, hsF', hvsF', hs3a, hvs3a, -, -, hs3g, hvs3g⟩ := ex1_subtrees_witnesses
  obtain ⟨hw2, hw3, -, hmF, hmF', hm3⟩ := ex1WeightedDigraph_minWeights_and_strictConvex
  have hrange : ∀ S : Set (Set Ex1Vert), (∀ u, SetAlgebra.atomThrough S u = ex1AtomOf u) →
      SetAlgebra.setAlgebraAtoms S = {ex1AtomL, ex1AtomU, ex1AtomM} := fun S hS ↦ by
    ext E; simp only [SetAlgebra.mem_setAlgebraAtoms_iff, hS, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨fun ⟨u, hu⟩ ↦ by cases u <;> simp [ex1AtomOf] at hu <;> simp [hu], ?_⟩
    rintro (rfl | rfl | rfl) <;> [exact ⟨.alpha, rfl⟩; exact ⟨.beta, rfl⟩; exact ⟨.gamma, rfl⟩]
  have ha2 : atomsAt ex1WeightedDigraph 2 = {ex1AtomL, ex1AtomU, ex1AtomM} := by
    rw [atomsAt_def, Digraph.forestAtoms_def]
    refine hrange _ (ex1_atomThrough_of
      (Digraph.mem_forestGenerators_iff.mpr
        ⟨ex1ForestF, hmF, .alpha, Digraph.mem_inForestRoots_iff.mpr hsF, hvsF.symm⟩)
      (Digraph.mem_forestGenerators_iff.mpr
        ⟨ex1ForestF', hmF', .xi, Digraph.mem_inForestRoots_iff.mpr hsF', hvsF'.symm⟩)
      fun G hG ↦ ?_)
    rw [WeightedDigraph.mem_minKInForests_iff, hw2, EReal.coe_eq_coe_iff] at hG
    obtain ⟨hL, hM, hU⟩ := (ex1_two_forest_lower hG.1).2 hG.2
    exact ⟨(Digraph.mem_kInForests_iff.mp hG.1).2.1, by tauto,
      hU.elim (fun h ↦ .inl h.1) (fun h ↦ .inr h.1), by tauto⟩
  have ha3 : atomsAt ex1WeightedDigraph 3 = {ex1AtomL, ex1AtomU, ex1AtomM} := by
    rw [atomsAt_def, Digraph.forestAtoms_def]
    refine hrange _ (ex1_atomThrough_of
      (Digraph.mem_forestGenerators_iff.mpr
        ⟨ex1Forest3, hm3, .alpha, Digraph.mem_inForestRoots_iff.mpr hs3a, hvs3a.symm⟩)
      (Digraph.mem_forestGenerators_iff.mpr
        ⟨ex1Forest3, hm3, .gamma, Digraph.mem_inForestRoots_iff.mpr hs3g, hvs3g.symm⟩)
      fun G hG ↦ ?_)
    rw [WeightedDigraph.mem_minKInForests_iff, hw3, EReal.coe_eq_coe_iff] at hG
    obtain ⟨hL, hM, hU⟩ := (ex1_three_forest_lower hG.1).2 hG.2
    exact ⟨(Digraph.mem_kInForests_iff.mp hG.1).2.1, by tauto,
      hU.elim (fun h ↦ .inl h.1) (fun h ↦ .inr h.1), by tauto⟩
  refine ⟨ha2, ha3, ?_⟩
  ext A
  rw [mem_algebraAt_iff, mem_algebraAt_iff, Digraph.forestAlgebra_def, Digraph.forestAlgebra_def,
    SetAlgebra.mem_setAlgebra_iff_biUnion_atoms, SetAlgebra.mem_setAlgebra_iff_biUnion_atoms]
  have hatoms :
      SetAlgebra.setAlgebraAtoms (Digraph.forestGenerators (ex1WeightedDigraph.minKInForests 2)) =
      SetAlgebra.setAlgebraAtoms
        (Digraph.forestGenerators (ex1WeightedDigraph.minKInForests 3)) := by
    rw [← Digraph.forestAtoms_def, ← Digraph.forestAtoms_def, ← atomsAt_def, ← atomsAt_def,
      ha2, ha3]
  simp only [hatoms]

/-- Labeled and unlabeled atom decompositions at `k = 2` and `k = 3`: `ex1AtomU` is unlabeled at
`k = 2` and becomes labeled at `k = 3`. -/
theorem ex1WeightedDigraph_labeled_unlabeled :
    labeledAtomsAt ex1WeightedDigraph 2 = {ex1AtomL, ex1AtomM} ∧
    unlabeledAtomsAt ex1WeightedDigraph 2 = {ex1AtomU} ∧
    labeledAtomsAt ex1WeightedDigraph 3 = {ex1AtomL, ex1AtomU, ex1AtomM} ∧
    unlabeledAtomsAt ex1WeightedDigraph 3 = ∅ := by
  obtain ⟨ha2, ha3, -⟩ := ex1WeightedDigraph_atoms_and_algebra
  obtain ⟨hsF, -, hsF', -, hs3a, -, hs3b, -, hs3g, -⟩ := ex1_subtrees_witnesses
  obtain ⟨hw2, -, -, hmF, hmF', hm3⟩ := ex1WeightedDigraph_minWeights_and_strictConvex
  have hl2 : labeledAtomsAt ex1WeightedDigraph 2 = {ex1AtomL, ex1AtomM} := by
    ext E; rw [mem_labeledAtomsAt_iff, ← mem_atomsAt_iff, ha2, Digraph.isLabeledAtom_def]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨rfl | rfl | rfl, G, hG, v, hv_root, hv_mem⟩
      · exact .inl rfl
      · exfalso
        rw [Digraph.mem_inForestRoots_iff] at hv_root
        rw [WeightedDigraph.mem_minKInForests_iff, hw2, EReal.coe_eq_coe_iff] at hG
        obtain ⟨-, -, hU⟩ := (ex1_two_forest_lower hG.1).2 hG.2
        rcases mem_ex1AtomU_iff.mp hv_mem with rfl | rfl <;>
          rcases hU with ⟨h1, h2, -, -⟩ | ⟨h1, h2, -, -⟩ <;>
          first | exact hv_root .eta h1 | exact hv_root .gamma h2 |
            exact hv_root .zeta h2 | exact hv_root .beta h1
      · exact .inr rfl
    · rintro (rfl | rfl) <;>
        [exact ⟨.inl rfl, ex1ForestF, hmF, .alpha, Digraph.mem_inForestRoots_iff.mpr hsF, by simp⟩;
         exact ⟨.inr (.inr rfl), ex1ForestF', hmF', .xi,
           Digraph.mem_inForestRoots_iff.mpr hsF', by simp⟩]
  have hu2 : unlabeledAtomsAt ex1WeightedDigraph 2 = {ex1AtomU} := by
    ext E; rw [mem_unlabeledAtomsAt_iff_mem_and_not_mem, ha2, hl2]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨by rintro ⟨rfl | rfl | rfl, hnot⟩ <;> tauto, ?_⟩
    rintro rfl; refine ⟨.inr (.inl rfl), ?_⟩
    rintro (h' | h') <;>
      [have hc := congrArg (.alpha ∈ ·) h'; have hc := congrArg (.gamma ∈ ·) h'] <;> simp at hc
  have hl3 : labeledAtomsAt ex1WeightedDigraph 3 = {ex1AtomL, ex1AtomU, ex1AtomM} := by
    ext E; rw [mem_labeledAtomsAt_iff, ← mem_atomsAt_iff, ha3, Digraph.isLabeledAtom_def]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
    rcases h with rfl | rfl | rfl <;>
      [exact ⟨ex1Forest3, hm3, .alpha, Digraph.mem_inForestRoots_iff.mpr hs3a, by simp⟩;
       exact ⟨ex1Forest3, hm3, .beta, Digraph.mem_inForestRoots_iff.mpr hs3b, by simp⟩;
       exact ⟨ex1Forest3, hm3, .gamma, Digraph.mem_inForestRoots_iff.mpr hs3g, by simp⟩]
  have hu3 : unlabeledAtomsAt ex1WeightedDigraph 3 = ∅ := by
    ext E; rw [mem_unlabeledAtomsAt_iff_mem_and_not_mem, ha3, hl3]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]; tauto
  exact ⟨hl2, hu2, hl3, hu3⟩

/-- Every minimal `2`-component entering forest of `ex1WeightedDigraph` restricts to an entering
tree on every atom of `algebraAt ex1WeightedDigraph 2`. -/
theorem ex1WeightedDigraph_atomTreeHypothesis_two :
    AtomTreeHypothesis ex1WeightedDigraph 2 := by
  rw [atomTreeHypothesis_iff]
  intro F hF E hE
  rw [ex1WeightedDigraph_atoms_and_algebra.1] at hE
  rw [WeightedDigraph.mem_minKInForests_iff, ex1WeightedDigraph_minWeights_and_strictConvex.1,
    EReal.coe_eq_coe_iff] at hF
  have hFin := (Digraph.mem_kInForests_iff.mp hF.1).2.1
  obtain ⟨hL, hM, hU⟩ := (ex1_two_forest_lower hF.1).2 hF.2
  rcases hE with rfl | rfl | rfl
  · by_cases ha : F.Adj .alpha .zeta
    · exact isInTree_of_two_vert_adj (u := .alpha) (r := .zeta) (by simp) (by decide)
        (fun x hx ↦ mem_ex1AtomL_iff.mp hx) ha (hL.mp ha) hFin.isLoopless
    · exact isInTree_of_two_vert_adj (u := .zeta) (r := .alpha) (by simp) (by decide)
        (fun x hx ↦ (mem_ex1AtomL_iff.mp hx).symm) (by tauto) ha hFin.isLoopless
  · rcases hU with ⟨hbe, -, -, heb⟩ | ⟨heb, -, -, hbe⟩
    · exact isInTree_of_two_vert_adj (u := .beta) (r := .eta) (by simp) (by decide)
        (fun x hx ↦ mem_ex1AtomU_iff.mp hx) hbe heb hFin.isLoopless
    · exact isInTree_of_two_vert_adj (u := .eta) (r := .beta) (by simp) (by decide)
        (fun x hx ↦ (mem_ex1AtomU_iff.mp hx).symm) heb hbe hFin.isLoopless
  · by_cases hg : F.Adj .gamma .xi
    · exact isInTree_of_two_vert_adj (u := .gamma) (r := .xi) (by simp) (by decide)
        (fun x hx ↦ mem_ex1AtomM_iff.mp hx) hg (hM.mp hg) hFin.isLoopless
    · exact isInTree_of_two_vert_adj (u := .xi) (r := .gamma) (by simp) (by decide)
        (fun x hx ↦ (mem_ex1AtomM_iff.mp hx).symm) (by tauto) hg hFin.isLoopless

/-- The root sets `ex1SetA` and `ex1SetA'` are disjoint, both generate `atomsAt 2` as tree
partitions of `ex1ForestF` and `ex1ForestF'`, and on every atom the two induced trees differ. -/
theorem ex1ForestF_treePartition_and_distinct_induce :
    Disjoint ex1SetA ex1SetA' ∧
    treePartition ex1ForestF ex1SetA = atomsAt ex1WeightedDigraph 2 ∧
    treePartition ex1ForestF' ex1SetA' = atomsAt ex1WeightedDigraph 2 ∧
    IsTreePartition ex1ForestF (atomsAt ex1WeightedDigraph 2) ∧
    IsTreePartition ex1ForestF' (atomsAt ex1WeightedDigraph 2) ∧
    ∀ E ∈ atomsAt ex1WeightedDigraph 2,
      ex1ForestF.induce E ≠ ex1ForestF'.induce E ∧
      (ex1ForestF.induce E).IsInTree ∧ (ex1ForestF'.induce E).IsInTree := by
  have hdisj : Disjoint ex1SetA ex1SetA' := by
    rw [Set.disjoint_left]; intro v _ _; cases v <;> simp_all
  have hcutF : ex1ForestF.cutOutArcs ex1SetA = ex1Forest3 := by
    ext u v; rw [Digraph.cutOutArcs_adj]; cases u <;> cases v <;> simp
  have hcutF' : ex1ForestF'.cutOutArcs ex1SetA' = ex1Forest3.reverse := by
    ext u v; rw [Digraph.cutOutArcs_adj, Digraph.reverse_adj]; cases u <;> cases v <;> simp
  obtain ⟨-, -, -, -, -, hvs3a, -, hvs3b, -, hvs3g⟩ := ex1_subtrees_witnesses
  have hbF : treePartitionBlock ex1ForestF ex1SetA .alpha = ex1AtomL ∧
      treePartitionBlock ex1ForestF ex1SetA .beta = ex1AtomU ∧
      treePartitionBlock ex1ForestF ex1SetA .gamma = ex1AtomM := by
    simp only [treePartitionBlock_eq_inSubtreeVerts, hcutF, hvs3a, hvs3b, hvs3g, and_self]
  have hrev : ∀ x y : Ex1Vert, ex1Forest3.reverse.Adj x y →
      (x = .alpha ∧ y = .zeta) ∨ (x = .beta ∧ y = .eta) ∨ (x = .gamma ∧ y = .xi) := fun x y h ↦ by
    rw [Digraph.reverse_adj] at h; cases x <;> cases y <;> simp_all
  have hpair_rev : ∀ u r : Ex1Vert, ex1Forest3.Adj r u →
      ex1Forest3.reverse.inSubtreeVerts r = {r, u} := fun u r hr ↦
    inSubtreeVerts_pair_eq ex1Forest3.reverse u r (by rw [Digraph.reverse_adj]; exact hr)
      fun x y h _ ↦ by
        rcases (ex1Forest3_adj r u).mp hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases hrev x y h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
  have hbF' : treePartitionBlock ex1ForestF' ex1SetA' .zeta = ex1AtomL ∧
      treePartitionBlock ex1ForestF' ex1SetA' .eta = ex1AtomU ∧
      treePartitionBlock ex1ForestF' ex1SetA' .xi = ex1AtomM := by
    simp only [treePartitionBlock_eq_inSubtreeVerts, hcutF']
    exact ⟨by rw [ex1AtomL_def, Set.pair_comm]; exact hpair_rev .alpha .zeta (by simp),
      by rw [ex1AtomU_def, Set.pair_comm]; exact hpair_rev .beta .eta (by simp),
      by rw [ex1AtomM_def, Set.pair_comm]; exact hpair_rev .gamma .xi (by simp)⟩
  have htpF : treePartition ex1ForestF ex1SetA = atomsAt ex1WeightedDigraph 2 := by
    ext X; rw [mem_treePartition_iff, ex1WeightedDigraph_atoms_and_algebra.1]
    simp only [mem_ex1SetA_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨r, rfl | rfl | rfl, rfl⟩ <;> [exact .inl hbF.1;
      exact .inr (.inl hbF.2.1); exact .inr (.inr hbF.2.2)],
      by rintro (rfl | rfl | rfl) <;> [exact ⟨.alpha, .inl rfl, hbF.1⟩;
        exact ⟨.beta, .inr (.inl rfl), hbF.2.1⟩; exact ⟨.gamma, .inr (.inr rfl), hbF.2.2⟩]⟩
  have htpF' : treePartition ex1ForestF' ex1SetA' = atomsAt ex1WeightedDigraph 2 := by
    ext X; rw [mem_treePartition_iff, ex1WeightedDigraph_atoms_and_algebra.1]
    simp only [mem_ex1SetA'_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨r, rfl | rfl | rfl, rfl⟩ <;> [exact .inl hbF'.1;
      exact .inr (.inl hbF'.2.1); exact .inr (.inr hbF'.2.2)],
      by rintro (rfl | rfl | rfl) <;> [exact ⟨.zeta, .inl rfl, hbF'.1⟩;
        exact ⟨.eta, .inr (.inl rfl), hbF'.2.1⟩; exact ⟨.xi, .inr (.inr rfl), hbF'.2.2⟩]⟩
  have hpF : IsTreePartition ex1ForestF (atomsAt ex1WeightedDigraph 2) :=
    htpF ▸ isTreePartition_treePartition
      (Digraph.mem_kInForests_iff.mp ex1_witness_forests_mem_and_weights.1).2.1 fun v hv ↦ by
        rw [Digraph.mem_inForestRoots_iff, Digraph.isSink_iff] at hv; cases v <;> simp_all
  have hpF' : IsTreePartition ex1ForestF' (atomsAt ex1WeightedDigraph 2) :=
    htpF' ▸ isTreePartition_treePartition
      (Digraph.mem_kInForests_iff.mp ex1_witness_forests_mem_and_weights.2.1).2.1 fun v hv ↦ by
        rw [Digraph.mem_inForestRoots_iff, Digraph.isSink_iff] at hv; cases v <;> simp_all
  refine ⟨hdisj, htpF, htpF', hpF, hpF', fun E hE ↦ ⟨fun heq ↦ ?_,
    (isTreePartition_iff.mp hpF).2.2.2 E hE, (isTreePartition_iff.mp hpF').2.2.2 E hE⟩⟩
  rw [ex1WeightedDigraph_atoms_and_algebra.1] at hE
  rcases hE with rfl | rfl | rfl <;> [
    have h := congrArg (fun D : Digraph ex1AtomL ↦ D.Adj ⟨.zeta, by simp⟩ ⟨.alpha, by simp⟩) heq;
    have h := congrArg (fun D : Digraph ex1AtomU ↦ D.Adj ⟨.eta, by simp⟩ ⟨.beta, by simp⟩) heq;
    have h := congrArg (fun D : Digraph ex1AtomM ↦ D.Adj ⟨.xi, by simp⟩ ⟨.gamma, by simp⟩) heq] <;>
    simp at h

/-! ### Four-vertex weighted digraph demonstrating restriction sharpness -/

/-- Four-vertex set for the weighted digraph sharpness example. -/
inductive Ex2Vert : Type where | a | b | c | d deriving DecidableEq, Repr

/-- Finite enumeration of `Ex2Vert`. -/
instance instFintypeEx2Vert : Fintype Ex2Vert where
  elems := {.a, .b, .c, .d}
  complete v := by cases v <;> simp

/-- `Ex2Vert` is nonempty. -/
instance instNonemptyEx2Vert : Nonempty Ex2Vert := ⟨.a⟩

/-- Cardinality of `Ex2Vert` is `4`. -/
@[simp] theorem ex2Vert_card : Fintype.card Ex2Vert = 4 := by
  have h : ({.a, .b, .c, .d} : Finset Ex2Vert).card = 4 := by
    simp [Finset.card_insert_of_notMem]
  exact h

private lemma ex2Vert_sum {M : Type*} [AddCommMonoid M] (inst : Fintype Ex2Vert) (f : Ex2Vert → M) :
    ∑ u ∈ @Finset.univ Ex2Vert inst, f u = f .a + f .b + f .c + f .d := by
  have hu : @Finset.univ Ex2Vert inst = {.a, .b, .c, .d} := by ext x; cases x <;> simp
  rw [hu]; simp [Finset.sum_insert, add_assoc]

/-- Underlying directed graph on `Ex2Vert`. -/
def ex2Graph : Digraph Ex2Vert :=
  ⟨fun u v ↦ (u = .b ∧ v = .a) ∨ (u = .a ∧ v = .c) ∨ (u = .b ∧ v = .d) ∨ (u = .c ∧ v = .b)⟩
/-- Definitional unfolding of `ex2Graph`. -/
theorem ex2Graph_def : ex2Graph = ⟨fun u v ↦ (u = .b ∧ v = .a) ∨ (u = .a ∧ v = .c) ∨
    (u = .b ∧ v = .d) ∨ (u = .c ∧ v = .b)⟩ := by rfl
/-- Adjacency characterization for `ex2Graph`. -/
@[simp] theorem ex2Graph_adj (u v : Ex2Vert) : ex2Graph.Adj u v ↔
    (u = .b ∧ v = .a) ∨ (u = .a ∧ v = .c) ∨ (u = .b ∧ v = .d) ∨ (u = .c ∧ v = .b) := by rfl

/-- Real arc weight function on `Ex2Vert`. -/
def ex2Weight (u v : Ex2Vert) : ℝ :=
  if u = .b ∧ v = .a then 1 else if u = .a ∧ v = .c then 2
  else if u = .b ∧ v = .d then 2 else if u = .c ∧ v = .b then 3 else 0
/-- Definitional unfolding of `ex2Weight`. -/
theorem ex2Weight_def : ex2Weight = fun u v ↦
    if u = .b ∧ v = .a then 1 else if u = .a ∧ v = .c then 2
    else if u = .b ∧ v = .d then 2 else if u = .c ∧ v = .b then 3 else 0 := by rfl
/-- Pointwise evaluation of `ex2Weight`. -/
@[simp] theorem ex2Weight_apply (u v : Ex2Vert) : ex2Weight u v =
    if u = .b ∧ v = .a then 1 else if u = .a ∧ v = .c then 2
    else if u = .b ∧ v = .d then 2 else if u = .c ∧ v = .b then 3 else 0 := by rfl

/-- Weighted digraph on `Ex2Vert`. -/
def ex2WeightedDigraph : WeightedDigraph Ex2Vert := ⟨ex2Graph, ex2Weight⟩
/-- Definitional unfolding of `ex2WeightedDigraph`. -/
theorem ex2WeightedDigraph_def : ex2WeightedDigraph = ⟨ex2Graph, ex2Weight⟩ := by rfl
/-- Graph projection of `ex2WeightedDigraph`. -/
@[simp] theorem ex2WeightedDigraph_graph : ex2WeightedDigraph.graph = ex2Graph := by rfl
/-- Weight projection of `ex2WeightedDigraph`. -/
@[simp] theorem ex2WeightedDigraph_weight : ex2WeightedDigraph.weight = ex2Weight := by rfl

/-- Unique spanning `1`-component entering forest (`a -> c -> b -> d`) of `ex2WeightedDigraph`. -/
def ex2Forest1 : Digraph Ex2Vert :=
  ⟨fun u v ↦ (u = .a ∧ v = .c) ∨ (u = .c ∧ v = .b) ∨ (u = .b ∧ v = .d)⟩
/-- Definitional unfolding of `ex2Forest1`. -/
theorem ex2Forest1_def : ex2Forest1 = ⟨fun u v ↦ (u = .a ∧ v = .c) ∨ (u = .c ∧ v = .b) ∨
    (u = .b ∧ v = .d)⟩ := by rfl
/-- Adjacency characterization for `ex2Forest1`. -/
@[simp] theorem ex2Forest1_adj (u v : Ex2Vert) :
    ex2Forest1.Adj u v ↔ (u = .a ∧ v = .c) ∨ (u = .c ∧ v = .b) ∨ (u = .b ∧ v = .d) := by rfl

/-- Unique minimal `2`-component entering forest (`b -> a -> c`, isolated `d`). -/
def ex2Forest2 : Digraph Ex2Vert := ⟨fun u v ↦ (u = .b ∧ v = .a) ∨ (u = .a ∧ v = .c)⟩
/-- Definitional unfolding of `ex2Forest2`. -/
theorem ex2Forest2_def :
    ex2Forest2 = ⟨fun u v ↦ (u = .b ∧ v = .a) ∨ (u = .a ∧ v = .c)⟩ := by rfl
/-- Adjacency characterization for `ex2Forest2`. -/
@[simp] theorem ex2Forest2_adj (u v : Ex2Vert) :
    ex2Forest2.Adj u v ↔ (u = .b ∧ v = .a) ∨ (u = .a ∧ v = .c) := by rfl

/-- Unique minimal `3`-component entering forest (`b -> a`, isolated `c` and `d`). -/
def ex2Forest3 : Digraph Ex2Vert := ⟨fun u v ↦ u = .b ∧ v = .a⟩
/-- Definitional unfolding of `ex2Forest3`. -/
theorem ex2Forest3_def : ex2Forest3 = ⟨fun u v ↦ u = .b ∧ v = .a⟩ := by rfl
/-- Adjacency characterization for `ex2Forest3`. -/
@[simp] theorem ex2Forest3_adj (u v : Ex2Vert) : ex2Forest3.Adj u v ↔ u = .b ∧ v = .a := by rfl

/-- Empty `4`-component entering forest of `ex2WeightedDigraph`. -/
def ex2Forest4 : Digraph Ex2Vert := ⊥
/-- Definitional unfolding of `ex2Forest4`. -/
theorem ex2Forest4_def : ex2Forest4 = (⊥ : Digraph Ex2Vert) := by rfl
/-- Adjacency characterization for `ex2Forest4`. -/
@[simp] theorem ex2Forest4_adj (u v : Ex2Vert) : ex2Forest4.Adj u v ↔ False := by
  rw [ex2Forest4_def]; simp

/-- Subset `{a, b, c} ⊆ Ex2Vert`. -/
def ex2AtomABC : Set Ex2Vert := {.a, .b, .c}
/-- Definitional unfolding of `ex2AtomABC`. -/
theorem ex2AtomABC_def : ex2AtomABC = {.a, .b, .c} := by rfl
/-- Membership characterization for `ex2AtomABC`. -/
@[simp] theorem mem_ex2AtomABC_iff {v : Ex2Vert} :
    v ∈ ex2AtomABC ↔ v = .a ∨ v = .b ∨ v = .c := by rfl

/-- Subset `{a, b} ⊆ Ex2Vert`. -/
def ex2AtomAB : Set Ex2Vert := {.a, .b}
/-- Definitional unfolding of `ex2AtomAB`. -/
theorem ex2AtomAB_def : ex2AtomAB = {.a, .b} := by rfl
/-- Membership characterization for `ex2AtomAB`. -/
@[simp] theorem mem_ex2AtomAB_iff {v : Ex2Vert} : v ∈ ex2AtomAB ↔ v = .a ∨ v = .b := by rfl

private lemma ex2_subgraph_eq {F G : Digraph Ex2Vert} (hleF : F ≤ ex2Graph) (hleG : G ≤ ex2Graph)
    (h1 : F.Adj .b .a ↔ G.Adj .b .a) (h2 : F.Adj .a .c ↔ G.Adj .a .c)
    (h3 : F.Adj .b .d ↔ G.Adj .b .d) (h4 : F.Adj .c .b ↔ G.Adj .c .b) : F = G := by
  ext u v; constructor <;> intro huv
  · rcases (ex2Graph_adj u v).mp (hleF huv) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> tauto
  · rcases (ex2Graph_adj u v).mp (hleG huv) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> tauto

private lemma ex2_rootCount_and_weight {F : Digraph Ex2Vert}
    (hle : F ≤ ex2Graph) (hF : F.IsInForest) :
    ind (F.Adj .b .a) + ind (F.Adj .b .d) ≤ 1 ∧
    ind (F.Adj .a .c) + ind (F.Adj .c .b) + ind (F.Adj .b .a) ≤ 2 ∧
    (F.inForestRootCount : ℝ) =
      4 - (ind (F.Adj .b .a) + ind (F.Adj .a .c) + ind (F.Adj .b .d) + ind (F.Adj .c .b)) ∧
    ex2WeightedDigraph.totalWeight F =
      ind (F.Adj .b .a) + 2 * ind (F.Adj .a .c) + 2 * ind (F.Adj .b .d) +
        3 * ind (F.Adj .c .b) := by
  have hbad : ¬ (F.Adj .b .a ∧ F.Adj .b .d) :=
    fun ⟨h1, h2⟩ ↦ absurd (hF.eq_of_adj_left h1 h2) (by decide)
  have hcyc : ¬ (F.Adj .a .c ∧ F.Adj .c .b ∧ F.Adj .b .a) :=
    fun ⟨h1, h2, h3⟩ ↦ hF.isAcyclic .a (((TransGen.single h1).tail h2).tail h3)
  have hcyc_ind : ind (F.Adj .a .c) + ind (F.Adj .c .b) + ind (F.Adj .b .a) ≤ 2 := by
    dsimp [ind]; split_ifs <;> simp_all <;> norm_num
  refine ⟨ind_add_le_one hbad, hcyc_ind, ?_, ?_⟩
  · classical
    rw [Digraph.inForestRootCount_eq_card_filter (F := F), Finset.card_filter,
      Nat.cast_sum, ex2Vert_sum inferInstance]
    have h1 : ∀ P : Prop, ((if P then 1 else 0 : ℕ) : ℝ) = ind P := fun P ↦ by
      dsimp [ind]; split_ifs <;> simp
    simp_rw [h1]
    rw [ind_sink_one (P := F.IsSink .a)
        ⟨fun h ↦ h .c, fun h v hv ↦ by have := hle hv; cases v <;> simp_all⟩,
      ind_sink_pair (P := F.IsSink .b)
        ⟨fun h h1 ↦ h1.elim (h .a) (h .d),
          fun h v hv ↦ by have := hle hv; cases v <;> simp_all⟩ hbad,
      ind_sink_one (P := F.IsSink .c)
        ⟨fun h ↦ h .b, fun h v hv ↦ by have := hle hv; cases v <;> simp_all⟩,
      show ind (F.IsSink .d) = 1 by
        dsimp [ind]
        simp [show F.IsSink .d from fun v hv ↦ by have := hle hv; cases v <;> simp_all]]
    ring
  · rw [WeightedDigraph.totalWeight_def, WeightedDigraph.setWeight_def]
    simp only [Set.mem_univ, ↓reduceIte, ex2WeightedDigraph_weight]
    rw [ex2Vert_sum (Fintype.ofFinite Ex2Vert)]
    simp_rw [ex2Vert_sum (Fintype.ofFinite Ex2Vert)]
    simp only [ex2Weight_apply, reduceCtorEq, and_true, ↓reduceIte, and_false, and_self, ite_self,
      add_zero, zero_add]
    simp_rw [ite_const_eq_mul_ind]; ring

private lemma ex2_forests_mem :
    ex2Forest1 ∈ ex2Graph.kInForests 1 ∧ ex2Forest2 ∈ ex2Graph.kInForests 2 ∧
    ex2Forest3 ∈ ex2Graph.kInForests 3 ∧ ex2Forest4 ∈ ex2Graph.kInForests 4 :=
  ⟨witness_mem_kInForests (fun u v _ ↦ by cases u <;> cases v <;> simp_all)
      (fun | .a => 3 | .c => 2 | .b => 1 | .d => 0)
      (fun u v _ ↦ by cases u <;> cases v <;> simp_all)
      (fun u v₁ v₂ _ _ ↦ by cases u <;> cases v₁ <;> cases v₂ <;> simp_all)
      fun hle hF ↦ by rw [(ex2_rootCount_and_weight hle hF).2.2.1]; simp [ind]; norm_num,
   witness_mem_kInForests (fun u v _ ↦ by cases u <;> cases v <;> simp_all)
      (fun | .b => 2 | .a => 1 | _ => 0)
      (fun u v _ ↦ by cases u <;> cases v <;> simp_all)
      (fun u v₁ v₂ _ _ ↦ by cases u <;> cases v₁ <;> cases v₂ <;> simp_all)
      fun hle hF ↦ by rw [(ex2_rootCount_and_weight hle hF).2.2.1]; simp [ind]; norm_num,
   witness_mem_kInForests (fun u v _ ↦ by cases u <;> cases v <;> simp_all)
      (fun | .b => 1 | _ => 0)
      (fun u v _ ↦ by cases u <;> cases v <;> simp_all)
      (fun u v₁ v₂ _ _ ↦ by cases u <;> cases v₁ <;> cases v₂ <;> simp_all)
      fun hle hF ↦ by rw [(ex2_rootCount_and_weight hle hF).2.2.1]; simp [ind]; norm_num,
   by rw [Digraph.mem_kInForests_iff, ex2Forest4_def]
      exact ⟨bot_le, Digraph.isInForest_bot, by rw [Digraph.inForestRootCount_bot, ex2Vert_card]⟩⟩

/-- Minimum weights (`⊤, 7, 3, 1, 0, ⊤`) and unique minimal forests (`{ex2Forest_k}` for
`k ∈ {1, 2, 3, 4}`), plus strict convexity at `k ∈ {1, 2, 3, 4}` for `ex2WeightedDigraph`. -/
theorem ex2WeightedDigraph_weights_minKInForests_and_strictConvex :
    ex2WeightedDigraph.minForestWeight 0 = ⊤ ∧
    ex2WeightedDigraph.minForestWeight 1 = (7 : ℝ) ∧
    ex2WeightedDigraph.minForestWeight 2 = (3 : ℝ) ∧
    ex2WeightedDigraph.minForestWeight 3 = (1 : ℝ) ∧
    ex2WeightedDigraph.minForestWeight 4 = (0 : ℝ) ∧
    ex2WeightedDigraph.minForestWeight 5 = ⊤ ∧
    ex2WeightedDigraph.minKInForests 1 = {ex2Forest1} ∧
    ex2WeightedDigraph.minKInForests 2 = {ex2Forest2} ∧
    ex2WeightedDigraph.minKInForests 3 = {ex2Forest3} ∧
    ex2WeightedDigraph.minKInForests 4 = {ex2Forest4} ∧
    ex2WeightedDigraph.IsStrictConvexAt 1 ∧ ex2WeightedDigraph.IsStrictConvexAt 2 ∧
    ex2WeightedDigraph.IsStrictConvexAt 3 ∧ ex2WeightedDigraph.IsStrictConvexAt 4 := by
  obtain ⟨hf1, hf2, hf3, hf4⟩ := ex2_forests_mem
  have hw0 := ex2WeightedDigraph.minForestWeight_zero_eq_top
  have hw5 : ex2WeightedDigraph.minForestWeight 5 = ⊤ := by
    apply minForestWeight_eq_top_of_kInForests_empty
    ext F; simp only [Digraph.mem_kInForests_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨-, -, hcnt⟩; have hle := Digraph.inForestRootCount_le_card F
    rw [Nat.card_eq_fintype_card, ex2Vert_card, hcnt] at hle; omega
  have hwt1 : ex2WeightedDigraph.totalWeight ex2Forest1 = 7 := by
    obtain ⟨hle1, hfin1, -⟩ := Digraph.mem_kInForests_iff.mp hf1
    rw [(ex2_rootCount_and_weight hle1 hfin1).2.2.2]; simp [ind]; norm_num
  have hwt2 : ex2WeightedDigraph.totalWeight ex2Forest2 = 3 := by
    obtain ⟨hle2, hfin2, -⟩ := Digraph.mem_kInForests_iff.mp hf2
    rw [(ex2_rootCount_and_weight hle2 hfin2).2.2.2]; simp [ind]; norm_num
  have hwt3 : ex2WeightedDigraph.totalWeight ex2Forest3 = 1 := by
    obtain ⟨hle3, hfin3, -⟩ := Digraph.mem_kInForests_iff.mp hf3
    rw [(ex2_rootCount_and_weight hle3 hfin3).2.2.2]; simp [ind]
  have hwt4 : ex2WeightedDigraph.totalWeight ex2Forest4 = 0 := by
    obtain ⟨hle4, hfin4, -⟩ := Digraph.mem_kInForests_iff.mp hf4
    rw [(ex2_rootCount_and_weight hle4 hfin4).2.2.2]; simp [ind]
  have hu1 : ∀ F ∈ ex2Graph.kInForests 1, F = ex2Forest1 := by
    intro F hF; rw [Digraph.mem_kInForests_iff] at hF
    obtain ⟨hbad, hcyc, hrc, -⟩ := ex2_rootCount_and_weight hF.1 hF.2.1
    rw [hF.2.2] at hrc; norm_num at hrc
    have hac1 := (ind_bounds (F.Adj .a .c)).2; have hcb1 := (ind_bounds (F.Adj .c .b)).2
    have hba0 := (ind_bounds (F.Adj .b .a)).1
    have hba : ¬ F.Adj .b .a := (ind_eq_zero_iff (F.Adj .b .a)).mp (by linarith)
    have hac : F.Adj .a .c := (ind_eq_one_iff (F.Adj .a .c)).mp (by linarith)
    have hbd : F.Adj .b .d := (ind_eq_one_iff (F.Adj .b .d)).mp (by linarith)
    have hcb : F.Adj .c .b := (ind_eq_one_iff (F.Adj .c .b)).mp (by linarith)
    exact ex2_subgraph_eq hF.1 (Digraph.mem_kInForests_iff.mp hf1).1
      (by simp [hba]) (by simp [hac]) (by simp [hbd]) (by simp [hcb])
  have hl2 : ∀ F ∈ ex2Graph.kInForests 2, 3 ≤ ex2WeightedDigraph.totalWeight F ∧
      (ex2WeightedDigraph.totalWeight F = 3 → F = ex2Forest2) := by
    intro F hF; rw [Digraph.mem_kInForests_iff] at hF
    obtain ⟨hbad, -, hrc, hwt⟩ := ex2_rootCount_and_weight hF.1 hF.2.1
    rw [hF.2.2] at hrc; norm_num at hrc
    have hba1 := (ind_bounds (F.Adj .b .a)).2; have hcb0 := (ind_bounds (F.Adj .c .b)).1
    have hbd0 := (ind_bounds (F.Adj .b .d)).1; have hac1 := (ind_bounds (F.Adj .a .c)).2
    refine ⟨by linarith, fun hw ↦ ?_⟩
    have hba : F.Adj .b .a := (ind_eq_one_iff (F.Adj .b .a)).mp (by linarith)
    have hac : F.Adj .a .c := (ind_eq_one_iff (F.Adj .a .c)).mp (by linarith)
    have hbd : ¬ F.Adj .b .d := (ind_eq_zero_iff (F.Adj .b .d)).mp (by linarith)
    have hcb : ¬ F.Adj .c .b := (ind_eq_zero_iff (F.Adj .c .b)).mp (by linarith)
    exact ex2_subgraph_eq hF.1 (Digraph.mem_kInForests_iff.mp hf2).1
      (by simp [hba]) (by simp [hac]) (by simp [hbd]) (by simp [hcb])
  have hl3 : ∀ F ∈ ex2Graph.kInForests 3, 1 ≤ ex2WeightedDigraph.totalWeight F ∧
      (ex2WeightedDigraph.totalWeight F = 1 → F = ex2Forest3) := by
    intro F hF; rw [Digraph.mem_kInForests_iff] at hF
    obtain ⟨-, -, hrc, hwt⟩ := ex2_rootCount_and_weight hF.1 hF.2.1
    rw [hF.2.2] at hrc; norm_num at hrc
    have hba0 := (ind_bounds (F.Adj .b .a)).1; have hac0 := (ind_bounds (F.Adj .a .c)).1
    have hbd0 := (ind_bounds (F.Adj .b .d)).1; have hcb0 := (ind_bounds (F.Adj .c .b)).1
    refine ⟨by linarith, fun hw ↦ ?_⟩
    have hba : F.Adj .b .a := (ind_eq_one_iff (F.Adj .b .a)).mp (by linarith)
    have hac : ¬ F.Adj .a .c := (ind_eq_zero_iff (F.Adj .a .c)).mp (by linarith)
    have hbd : ¬ F.Adj .b .d := (ind_eq_zero_iff (F.Adj .b .d)).mp (by linarith)
    have hcb : ¬ F.Adj .c .b := (ind_eq_zero_iff (F.Adj .c .b)).mp (by linarith)
    exact ex2_subgraph_eq hF.1 (Digraph.mem_kInForests_iff.mp hf3).1
      (by simp [hba]) (by simp [hac]) (by simp [hbd]) (by simp [hcb])
  have hu4 : ∀ F ∈ ex2Graph.kInForests 4, F = ex2Forest4 := by
    intro F hF; rw [Digraph.mem_kInForests_iff] at hF
    obtain ⟨-, -, hrc, -⟩ := ex2_rootCount_and_weight hF.1 hF.2.1
    rw [hF.2.2] at hrc; norm_num at hrc
    have hba0 := (ind_bounds (F.Adj .b .a)).1; have hac0 := (ind_bounds (F.Adj .a .c)).1
    have hbd0 := (ind_bounds (F.Adj .b .d)).1; have hcb0 := (ind_bounds (F.Adj .c .b)).1
    have hba : ¬ F.Adj .b .a := (ind_eq_zero_iff (F.Adj .b .a)).mp (by linarith)
    have hac : ¬ F.Adj .a .c := (ind_eq_zero_iff (F.Adj .a .c)).mp (by linarith)
    have hbd : ¬ F.Adj .b .d := (ind_eq_zero_iff (F.Adj .b .d)).mp (by linarith)
    have hcb : ¬ F.Adj .c .b := (ind_eq_zero_iff (F.Adj .c .b)).mp (by linarith)
    exact ex2_subgraph_eq hF.1 (Digraph.mem_kInForests_iff.mp hf4).1
      (by simp [hba]) (by simp [hac]) (by simp [hbd]) (by simp [hcb])
  have hm1 := minForestWeight_eq_coe_of_witness hf1 hwt1 fun F hF ↦ by rw [hu1 F hF, hwt1]
  have hm2 := minForestWeight_eq_coe_of_witness hf2 hwt2 fun F hF ↦ (hl2 F hF).1
  have hm3 := minForestWeight_eq_coe_of_witness hf3 hwt3 fun F hF ↦ (hl3 F hF).1
  have hm4 := minForestWeight_eq_coe_of_witness hf4 hwt4 fun F hF ↦ by rw [hu4 F hF, hwt4]
  have hk1 := minKInForests_singleton_of_unique hf1 hwt1 hm1 fun F hF _ ↦ hu1 F hF
  have hk2 := minKInForests_singleton_of_unique hf2 hwt2 hm2 fun F hF hw ↦ (hl2 F hF).2 hw
  have hk3 := minKInForests_singleton_of_unique hf3 hwt3 hm3 fun F hF hw ↦ (hl3 F hF).2 hw
  have hk4 := minKInForests_singleton_of_unique hf4 hwt4 hm4 fun F hF _ ↦ hu4 F hF
  refine ⟨hw0, hm1, hm2, hm3, hm4, hw5, hk1, hk2, hk3, hk4,
    isStrictConvexAt_one ⟨ex2Forest1, hk1 ▸ Set.mem_singleton _⟩, ?_, ?_, ?_⟩
  · rw [WeightedDigraph.isStrictConvexAt_def]
    change ex2WeightedDigraph.minForestWeight 2 - ex2WeightedDigraph.minForestWeight 3 <
      ex2WeightedDigraph.minForestWeight 1 - ex2WeightedDigraph.minForestWeight 2
    rw [hm1, hm2, hm3, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_lt_coe_iff]; norm_num
  · rw [WeightedDigraph.isStrictConvexAt_def]
    change ex2WeightedDigraph.minForestWeight 3 - ex2WeightedDigraph.minForestWeight 4 <
      ex2WeightedDigraph.minForestWeight 2 - ex2WeightedDigraph.minForestWeight 3
    rw [hm2, hm3, hm4, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_lt_coe_iff]; norm_num
  · rw [WeightedDigraph.isStrictConvexAt_def]
    change ex2WeightedDigraph.minForestWeight 4 - ex2WeightedDigraph.minForestWeight 5 <
      ex2WeightedDigraph.minForestWeight 3 - ex2WeightedDigraph.minForestWeight 4
    rw [hm3, hm4, hw5, ← EReal.coe_sub]
    have hsub : ((0 : ℝ) : EReal) - ⊤ = ⊥ := by simp
    rw [hsub]; exact EReal.bot_lt_coe _

/-- `ex2AtomABC` is a labeled atom of `algebraAt ex2WeightedDigraph 2`, and `ex2AtomAB` is a
labeled atom of `algebraAt ex2WeightedDigraph 3`. -/
theorem ex2Atoms_mem_labeledAtomsAt :
    ex2AtomABC ∈ labeledAtomsAt ex2WeightedDigraph 2 ∧
    ex2AtomAB ∈ labeledAtomsAt ex2WeightedDigraph 3 := by
  have hmin2 := ex2WeightedDigraph_weights_minKInForests_and_strictConvex.2.2.2.2.2.2.2.1
  have hmin3 := ex2WeightedDigraph_weights_minKInForests_and_strictConvex.2.2.2.2.2.2.2.2.1
  have hsc2 : ex2Forest2.IsSink .c := by rw [Digraph.isSink_iff]; intro v; simp
  have hs2c : ex2Forest2.inSubtreeVerts .c = ex2AtomABC := by
    refine Set.Subset.antisymm (inSubtreeVerts_subset_of_closed ex2Forest2 (S := ex2AtomABC)
      (by simp) fun u v _ _ ↦ by cases u <;> cases v <;> simp_all) fun v hv ↦ ?_
    rw [Digraph.mem_inSubtreeVerts_iff]
    rcases mem_ex2AtomABC_iff.mp hv with rfl | rfl | rfl <;>
      [exact .single (by simp); exact .head (b := .a) (by simp) (.single (by simp)); exact .refl]
  have hs2d : ex2Forest2.inSubtreeVerts .d = {.d} :=
    inSubtreeVerts_singleton_eq ex2Forest2 .d fun x ↦ by cases x <;> simp
  have hroot2 : ex2Forest2.inForestRoots = {.c, .d} := by
    ext r; rw [Digraph.mem_inForestRoots_iff]; cases r <;> simp [Digraph.isSink_iff]
  have hgen2 : Digraph.forestGenerators (ex2WeightedDigraph.minKInForests 2) =
      {ex2AtomABC, ({.d} : Set Ex2Vert)} := by
    ext S; rw [Digraph.mem_forestGenerators_iff, hmin2]
    simp only [Set.mem_singleton_iff, exists_eq_left, hroot2, Set.mem_insert_iff]
    exact ⟨by rintro ⟨r, rfl | rfl, rfl⟩ <;> [exact .inl hs2c; exact .inr hs2d],
      by rintro (rfl | rfl) <;> [exact ⟨.c, .inl rfl, hs2c.symm⟩;
        exact ⟨.d, .inr rfl, hs2d.symm⟩]⟩
  have hsa3 : ex2Forest3.IsSink .a := by rw [Digraph.isSink_iff]; intro v; simp
  have hs3a : ex2Forest3.inSubtreeVerts .a = ex2AtomAB :=
    inSubtreeVerts_pair_eq ex2Forest3 .b .a (by simp)
      fun x y _ _ ↦ by cases x <;> cases y <;> simp_all
  have hs3c : ex2Forest3.inSubtreeVerts .c = {.c} :=
    inSubtreeVerts_singleton_eq ex2Forest3 .c fun x ↦ by cases x <;> simp
  have hs3d : ex2Forest3.inSubtreeVerts .d = {.d} :=
    inSubtreeVerts_singleton_eq ex2Forest3 .d fun x ↦ by cases x <;> simp
  have hroot3 : ex2Forest3.inForestRoots = {.a, .c, .d} := by
    ext r; rw [Digraph.mem_inForestRoots_iff]; cases r <;> simp [Digraph.isSink_iff]
  have hgen3 : Digraph.forestGenerators (ex2WeightedDigraph.minKInForests 3) =
      {ex2AtomAB, ({.c} : Set Ex2Vert), {.d}} := by
    ext S; rw [Digraph.mem_forestGenerators_iff, hmin3]
    simp only [Set.mem_singleton_iff, exists_eq_left, hroot3, Set.mem_insert_iff]
    exact ⟨by rintro ⟨r, rfl | rfl | rfl, rfl⟩ <;> [exact .inl hs3a; exact .inr (.inl hs3c);
      exact .inr (.inr hs3d)],
      by rintro (rfl | rfl | rfl) <;> [exact ⟨.a, .inl rfl, hs3a.symm⟩;
        exact ⟨.c, .inr (.inl rfl), hs3c.symm⟩; exact ⟨.d, .inr (.inr rfl), hs3d.symm⟩]⟩
  refine ⟨?_, ?_⟩ <;>
    rw [mem_labeledAtomsAt_iff, Digraph.forestAtoms_def, SetAlgebra.mem_setAlgebraAtoms_iff,
      Digraph.isLabeledAtom_def]
  · refine ⟨⟨.a, ?_⟩, ex2Forest2, hmin2 ▸ Set.mem_singleton _, .c,
      Digraph.mem_inForestRoots_iff.mpr hsc2, by simp⟩
    ext v; rw [SetAlgebra.mem_atomThrough_iff, hgen2, mem_ex2AtomABC_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; cases v <;> simp
  · refine ⟨⟨.a, ?_⟩, ex2Forest3, hmin3 ▸ Set.mem_singleton _, .a,
      Digraph.mem_inForestRoots_iff.mpr hsa3, by simp⟩
    ext v; rw [SetAlgebra.mem_atomThrough_iff, hgen3, mem_ex2AtomAB_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; cases v <;> simp

/-- Sharpness summary for `ex2WeightedDigraph`: `ex2Forest1` restricts to a tree on `ex2AtomABC`
(outside `inducedForests (minKInForests 2) ex2AtomABC`), `ex2Forest2` restricts to a tree on
`ex2AtomAB`, and `ex2Forest1` restricted to `ex2AtomAB` is the empty digraph on two vertices and
not a tree. -/
theorem ex2_sharpness_restrictions :
    (ex2Forest1.induce ex2AtomABC).IsInTree ∧
    ex2Forest1.induce ex2AtomABC ∉
      inducedForests (ex2WeightedDigraph.minKInForests 2) ex2AtomABC ∧
    (ex2Forest2.induce ex2AtomAB).IsInTree ∧
    ¬ (ex2Forest1.induce ex2AtomAB).IsInTree := by
  have htree1 : (ex2Forest1.induce ex2AtomABC).IsInTree := by
    let root : ex2AtomABC := ⟨.b, by simp⟩
    let parent : ex2AtomABC → ex2AtomABC
      | ⟨.a, _⟩ => ⟨.c, by simp⟩ | ⟨.c, _⟩ => ⟨.b, by simp⟩
      | ⟨.b, _⟩ => ⟨.b, by simp⟩ | ⟨.d, h⟩ => False.elim (by simp at h)
    let rank : ex2AtomABC → ℕ
      | ⟨.a, _⟩ => 2 | ⟨.c, _⟩ => 1 | ⟨.b, _⟩ => 0 | ⟨.d, h⟩ => False.elim (by simp at h)
    refine Digraph.isInTree_of_parentMap (ex2Forest1.induce ex2AtomABC) root parent rank ?_ ?_
    · intro ⟨u, hu⟩ ⟨v, hv⟩; rw [Digraph.induce_adj]
      rcases mem_ex2AtomABC_iff.mp hu with rfl | rfl | rfl <;>
        rcases mem_ex2AtomABC_iff.mp hv with rfl | rfl | rfl <;> simp [root, parent]
    · intro ⟨u, hu⟩ hne
      rcases mem_ex2AtomABC_iff.mp hu with rfl | rfl | rfl <;>
        [simp [parent, rank]; exact (hne rfl).elim; simp [parent, rank]]
  have hnotmem : ex2Forest1.induce ex2AtomABC ∉
      inducedForests (ex2WeightedDigraph.minKInForests 2) ex2AtomABC := by
    rw [mem_inducedForests_iff,
      ex2WeightedDigraph_weights_minKInForests_and_strictConvex.2.2.2.2.2.2.2.1]
    rintro ⟨G, hG, heq⟩; rw [Set.mem_singleton_iff] at hG; subst hG
    have hbad := congrArg (fun D : Digraph ex2AtomABC ↦ D.Adj ⟨.b, by simp⟩ ⟨.a, by simp⟩) heq
    simp at hbad
  have htree2 : (ex2Forest2.induce ex2AtomAB).IsInTree :=
    isInTree_of_two_vert_adj (u := .b) (r := .a) (by simp) (by decide)
      (fun x hx ↦ (mem_ex2AtomAB_iff.mp hx).symm) (by simp) (by simp)
      (Digraph.mem_kInForests_iff.mp ex2_forests_mem.2.1).2.1.isLoopless
  have hnot_tree : ¬ (ex2Forest1.induce ex2AtomAB).IsInTree := by
    have hind : ex2Forest1.induce ex2AtomAB = ⊥ := by
      ext ⟨u, hu⟩ ⟨v, hv⟩; rw [Digraph.induce_adj]
      rcases mem_ex2AtomAB_iff.mp hu with rfl | rfl <;>
        rcases mem_ex2AtomAB_iff.mp hv with rfl | rfl <;> simp
    have : Nontrivial ex2AtomAB := ⟨⟨⟨.a, by simp⟩, ⟨.b, by simp⟩, by simp⟩⟩
    rw [hind]; exact Digraph.not_isInTree_bot_of_nontrivial
  exact ⟨htree1, hnotmem, htree2, hnot_tree⟩

/-- Counterexample witnessing that `ex2Graph.kInForests 2` and `ex2Graph.kInForests 3` contain
non-minimal entering forests distinct from `ex2Forest2` and `ex2Forest3`, and that the
non-minimal `2`-component forest `{(a, c), (c, b)}` induces the same tree on `ex2AtomABC` as
`ex2Forest1`. -/
theorem ex2_errata_nonminimal_counterexample :
    ∃ H₂ H₃ : Digraph Ex2Vert,
      H₂ ∈ ex2Graph.kInForests 2 ∧ H₂ ≠ ex2Forest2 ∧
      H₂.induce ex2AtomABC = ex2Forest1.induce ex2AtomABC ∧
      ex2Forest1.induce ex2AtomABC ∈ inducedForests (ex2Graph.kInForests 2) ex2AtomABC ∧
      H₃ ∈ ex2Graph.kInForests 3 ∧ H₃ ≠ ex2Forest3 := by
  let H₂ : Digraph Ex2Vert := ⟨fun u v ↦ (u = .a ∧ v = .c) ∨ (u = .c ∧ v = .b)⟩
  let H₃ : Digraph Ex2Vert := ⟨fun u v ↦ u = .a ∧ v = .c⟩
  have hH₂ : H₂ ∈ ex2Graph.kInForests 2 :=
    witness_mem_kInForests (fun u v _ ↦ by cases u <;> cases v <;> simp_all [H₂])
      (fun | .a => 2 | .c => 1 | _ => 0)
      (fun u v _ ↦ by cases u <;> cases v <;> simp_all [H₂])
      (fun u v₁ v₂ _ _ ↦ by cases u <;> cases v₁ <;> cases v₂ <;> simp_all [H₂])
      fun hle hF ↦ by rw [(ex2_rootCount_and_weight hle hF).2.2.1]; simp [ind, H₂]; norm_num
  have hH₃ : H₃ ∈ ex2Graph.kInForests 3 :=
    witness_mem_kInForests (fun u v _ ↦ by cases u <;> cases v <;> simp_all [H₃])
      (fun | .a => 1 | _ => 0)
      (fun u v _ ↦ by cases u <;> cases v <;> simp_all [H₃])
      (fun u v₁ v₂ _ _ ↦ by cases u <;> cases v₁ <;> cases v₂ <;> simp_all [H₃])
      fun hle hF ↦ by rw [(ex2_rootCount_and_weight hle hF).2.2.1]; simp [ind, H₃]; norm_num
  have hne₂ : H₂ ≠ ex2Forest2 := fun h ↦ by
    have hadj := congrArg (fun D : Digraph Ex2Vert ↦ D.Adj .c .b) h
    simp [H₂] at hadj
  have hne₃ : H₃ ≠ ex2Forest3 := fun h ↦ by
    have hadj := congrArg (fun D : Digraph Ex2Vert ↦ D.Adj .a .c) h
    simp [H₃] at hadj
  have hind : H₂.induce ex2AtomABC = ex2Forest1.induce ex2AtomABC := by
    ext ⟨u, hu⟩ ⟨v, hv⟩; rw [Digraph.induce_adj, Digraph.induce_adj]
    rcases mem_ex2AtomABC_iff.mp hu with rfl | rfl | rfl <;>
      rcases mem_ex2AtomABC_iff.mp hv with rfl | rfl | rfl <;> simp [H₂]
  exact ⟨H₂, H₃, hH₂, hne₂, hind, mem_inducedForests_iff.mpr ⟨H₂, hH₂, hind⟩, hH₃, hne₃⟩

end Papers.arxiv_2501_19068

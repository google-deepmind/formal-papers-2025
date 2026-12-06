module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Panca Jodiawan,
   Jean-François Côté, Leandro C. Coelho, "Superadditivity-based valid inequalities and
   asymptotic bounds for the vehicle routing problem with stochastic demands", arXiv:2508.05877
   (v2), https://arxiv.org/abs/2508.05877. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2508_05877.Defs

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# VRPSD First-Stage MIP Formulation, Path-Partition Equivalence, and Integer L-Shaped Cut

This module formalizes the two-index vehicle-routing edge-flow MIP constraints, first-stage
travel cost, exact bijection between integer first-stage MIP solutions and feasible path
partitions, decomposition of edge-subsets of a path partition into subpath partitions, and
the classical integer L-shaped optimality cut.

## Main declarations

- **MIP formulation & flows**: `Papers.arxiv_2508_05877.IsFirstStageFeasible`,
  `Papers.arxiv_2508_05877.firstStageCost`, `Papers.arxiv_2508_05877.routeEdgeFlow`,
  `Papers.arxiv_2508_05877.partitionEdgeFlow`,
  `Papers.arxiv_2508_05877.partitionFleetIndicator`,
  `Papers.arxiv_2508_05877.isFirstStageFeasible_partitionEdgeFlow`,
  `Papers.arxiv_2508_05877.firstStageCost_routeEdgeFlow_concat_le`,
  `Papers.arxiv_2508_05877.pathFlow_partitionEdgeFlow_eq_of_infix`,
  `Papers.arxiv_2508_05877.pathFlow_partitionEdgeFlow_le_sub_two_of_not_infix`.
- **Tree/path decomposition & exact MIP-to-partition correspondence**:
  `Papers.arxiv_2508_05877.exists_subpath_partition_of_edgeSubset`,
  `Papers.arxiv_2508_05877.exists_isPathPartition_of_isFirstStageFeasible`.
- **Classical integer L-shaped cut**: `Papers.arxiv_2508_05877.classicalOptimalityCut`,
  `Papers.arxiv_2508_05877.classicalOptimalityCut_self`,
  `Papers.arxiv_2508_05877.classicalOptimalityCut_le_of_ne_fixedFleet`.

## Source correspondence
- `main_v2.tex`:
  - Section 2.4: first-stage edge-flow MIP formulation and first-stage objective.
  - Section 3.1: classical optimality cut Eq. (3.1) and its restriction to a fixed fleet size
    `|M| = 1`.
  - Section 3.2: path-flow evaluation for subpaths and non-subpaths of a partition.
  - Section 5.1 (Eq. (5.1)): edge-set subpath partitioning lemma.
  - Section 7.1 / Section 8.4: single-route concatenation inequality.
- **Formalization notes**: None.
-/

public section

namespace Papers.arxiv_2508_05877

/-! ### 1. First-stage MIP formulation and route edge flows -/

section MIPAndFlows

variable {ι : Type*}

/-- Feasibility predicate for a first-stage VRPSD edge-flow solution `(x, z)` with expected
demands `μ`, load factor `f`, vehicle capacity `Q`, and permitted fleet sizes `M`. -/
@[expose] def IsFirstStageFeasible [Fintype ι] (μ : ι → ℝ) (f Q : ℝ) (M : Finset ℕ)
    (x : Sym2 (Option ι) → ℝ) (z : ℕ → ℝ) : Prop :=
  (∑ e ∈ depotIncidentEdges ι, x e = 2 * ∑ m ∈ M, (m : ℝ) * z m) ∧
  (∀ i : ι, ∑ e ∈ incidentEdges (some i), x e = 2) ∧ (∀ S : Finset ι,
    ∑ e ∈ edgeSetOf S, x e ≤ (S.card : ℝ) - (Nat.ceil ((∑ i ∈ S, μ i) / (f * Q)) : ℝ)) ∧
  (∑ m ∈ M, z m = 1) ∧ (∀ e ∈ depotIncidentEdges ι, x e = 0 ∨ x e = 1 ∨ x e = 2) ∧
  (∀ e ∈ edgeSetOf (Finset.univ : Finset ι), x e = 0 ∨ x e = 1) ∧
  (∀ m ∈ M, z m = 0 ∨ z m = 1) ∧
  (∀ e : Sym2 (Option ι), e.IsDiag → x e = 0) ∧ (∀ m ∉ M, z m = 0)

lemma isFirstStageFeasible_def [Fintype ι] (μ : ι → ℝ) (f Q : ℝ) (M : Finset ℕ)
    (x : Sym2 (Option ι) → ℝ) (z : ℕ → ℝ) :
    IsFirstStageFeasible μ f Q M x z ↔
      (∑ e ∈ depotIncidentEdges ι, x e = 2 * ∑ m ∈ M, (m : ℝ) * z m) ∧
      (∀ i : ι, ∑ e ∈ incidentEdges (some i), x e = 2) ∧ (∀ S : Finset ι,
        ∑ e ∈ edgeSetOf S, x e ≤ (S.card : ℝ) - (Nat.ceil ((∑ i ∈ S, μ i) / (f * Q)) : ℝ)) ∧
      (∑ m ∈ M, z m = 1) ∧ (∀ e ∈ depotIncidentEdges ι, x e = 0 ∨ x e = 1 ∨ x e = 2) ∧
      (∀ e ∈ edgeSetOf (Finset.univ : Finset ι), x e = 0 ∨ x e = 1) ∧
      (∀ m ∈ M, z m = 0 ∨ z m = 1) ∧
      (∀ e : Sym2 (Option ι), e.IsDiag → x e = 0) ∧ (∀ m ∉ M, z m = 0) := Iff.rfl

/-- First-stage travel cost of an edge flow `x` under metric cost `c`:
$\sum_{e \in \delta(0) \cup E(N)} c_e x_e$. -/
@[expose] noncomputable def firstStageCost [Fintype ι] (c : MetricCost ι)
    (x : Sym2 (Option ι) → ℝ) : ℝ :=
  let _ : DecidableEq ι := Classical.decEq ι
  ∑ e ∈ depotIncidentEdges ι ∪ edgeSetOf (Finset.univ : Finset ι), c.cost e * x e

lemma firstStageCost_def [Fintype ι] (c : MetricCost ι) (x : Sym2 (Option ι) → ℝ) :
    firstStageCost c x = let _ : DecidableEq ι := Classical.decEq ι
      ∑ e ∈ depotIncidentEdges ι ∪ edgeSetOf (Finset.univ : Finset ι), c.cost e * x e := rfl

/-- Undirected edge flow induced by visiting customer sequence `p : List ι` from and back to the
depot (`2` on `s(none, some i)` for `[i]`, `1` on depot ends and `pathEdges p` otherwise). -/
@[expose] noncomputable def routeEdgeFlow (p : List ι) (e : Sym2 (Option ι)) : ℝ :=
  let _ : DecidableEq ι := Classical.decEq ι
  match p with
  | [] => 0
  | a :: rest => (if e = s(none, some a) then 1 else 0) +
      (if e = s(none, some ((a :: rest).getLast (List.cons_ne_nil a rest))) then 1 else 0) +
      (if e ∈ pathEdges (a :: rest) then 1 else 0)

lemma routeEdgeFlow_def (p : List ι) (e : Sym2 (Option ι)) :
    routeEdgeFlow p e = let _ : DecidableEq ι := Classical.decEq ι
      match p with
      | [] => 0
      | a :: rest => (if e = s(none, some a) then 1 else 0) +
          (if e = s(none, some ((a :: rest).getLast (List.cons_ne_nil a rest))) then 1 else 0) +
          (if e ∈ pathEdges (a :: rest) then 1 else 0) := rfl

private lemma routeEdgeFlow_eq_of_ne_nil [DecidableEq ι] {p : List ι} (hp : p ≠ [])
    (e : Sym2 (Option ι)) :
    routeEdgeFlow p e = (if e = s(none, some (p.head hp)) then 1 else 0) +
      (if e = s(none, some (p.getLast hp)) then 1 else 0) +
      (if e ∈ pathEdges p then 1 else 0) := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a rest =>
    rw [routeEdgeFlow_def]
    by_cases h1 : e = s(none, some a) <;>
      by_cases h2 : e = s(none, some ((a :: rest).getLast hp)) <;>
      by_cases h3 : e ∈ pathEdges (a :: rest) <;> simp [h1, h2, h3]

@[simp] lemma routeEdgeFlow_nil (e : Sym2 (Option ι)) : routeEdgeFlow ([] : List ι) e = 0 := rfl

lemma routeEdgeFlow_singleton (a : ι) (e : Sym2 (Option ι)) :
    routeEdgeFlow [a] e =
      let _ : DecidableEq ι := Classical.decEq ι
      if e = s(none, some a) then 2 else 0 := by
  classical
  rw [routeEdgeFlow_eq_of_ne_nil (List.cons_ne_nil a [])]
  simp only [List.head_cons, List.getLast_singleton, pathEdges_singleton, Finset.notMem_empty,
    ↓reduceIte, add_zero]
  by_cases h : e = s(none, some a)
  · simp [h]; norm_num
  · simp [h]

lemma routeEdgeFlow_reverse (p : List ι) (e : Sym2 (Option ι)) :
    routeEdgeFlow p.reverse e = routeEdgeFlow p e := by
  classical
  cases p with
  | nil => simp
  | cons a rest =>
    have hrev : (a :: rest).reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil a rest)
    rw [routeEdgeFlow_eq_of_ne_nil hrev, routeEdgeFlow_eq_of_ne_nil (List.cons_ne_nil a rest),
      List.head_reverse hrev, List.getLast_reverse hrev, pathEdges_reverse]; ring

private lemma ne_depot_of_some_some (i j a : ι) : s(some i, some j) ≠ s(none, some a) := by
  intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [simp at h1; simp at h2]

private lemma not_mem_pathEdges_depot (p : List ι) (i : ι) : s(none, some i) ∉ pathEdges p := by
  intro hm; rcases mem_pathEdges_endpoints hm with ⟨x, _, y, _, hxy⟩
  exact ne_depot_of_some_some x y i hxy.symm

private lemma routeEdgeFlow_some_some [DecidableEq ι] (p : List ι) (i j : ι) :
    routeEdgeFlow p s(some i, some j) = if s(some i, some j) ∈ pathEdges p then 1 else 0 := by
  cases p with
  | nil => simp
  | cons a rest =>
    rw [routeEdgeFlow_eq_of_ne_nil (List.cons_ne_nil a rest)]
    by_cases h : s(some i, some j) ∈ pathEdges (a :: rest) <;> simp [h]

private lemma routeEdgeFlow_cons_cons [DecidableEq ι] {a b : ι} {rest : List ι}
    (hp : (a :: b :: rest).Nodup) (e : Sym2 (Option ι)) :
    routeEdgeFlow (a :: b :: rest) e = routeEdgeFlow (b :: rest) e +
      (if e = s(none, some a) then 1 else 0) - (if e = s(none, some b) then 1 else 0) +
      (if e = s(some a, some b) then 1 else 0) := by
  rw [routeEdgeFlow_eq_of_ne_nil (List.cons_ne_nil a (b :: rest)),
    routeEdgeFlow_eq_of_ne_nil (List.cons_ne_nil b rest)]
  simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b rest), pathEdges_cons_cons]
  have hnot := not_mem_pathEdges_cons_cons hp
  by_cases hab : e = s(some a, some b)
  · subst hab; simp [hnot, Finset.mem_insert]
  · by_cases ha : e = s(none, some a)
    · subst ha; simp [Finset.mem_insert, hab, not_mem_pathEdges_depot]; ring
    · by_cases hb : e = s(none, some b)
      · subst hb; simp [Finset.mem_insert, hab, ha, not_mem_pathEdges_depot]
      · by_cases hpe : e ∈ pathEdges (b :: rest) <;> simp [Finset.mem_insert, hab, ha, hb, hpe]

private lemma routeEdgeFlow_nonneg (p : List ι) (e : Sym2 (Option ι)) : 0 ≤ routeEdgeFlow p e := by
  classical
  cases p with
  | nil => simp
  | cons a r => rw [routeEdgeFlow_eq_of_ne_nil (List.cons_ne_nil a r)]; positivity

private lemma routeEdgeFlow_eq_zero_of_isDiag {p : List ι} (hp : p.Nodup)
    {e : Sym2 (Option ι)} (he : e.IsDiag) : routeEdgeFlow p e = 0 := by
  classical
  cases p with
  | nil => simp
  | cons a rest =>
    rw [routeEdgeFlow_eq_of_ne_nil (List.cons_ne_nil a rest)]
    simp [show ∀ x : ι, e ≠ s(none, some x) from fun x h ↦ by
        subst h; simp [Sym2.mk_isDiag_iff] at he,
      show e ∉ pathEdges (a :: rest) from fun hm ↦
        not_isDiag_of_mem_edgeSetOf (pathEdges_subset_edgeSetOf hp hm) he]

private lemma routeEdgeFlow_eq_zero_of_notMem {p : List ι} {e : Sym2 (Option ι)} {i : ι}
    (hi : i ∉ p) (hinc : some i ∈ e) : routeEdgeFlow p e = 0 := by
  classical
  cases p with
  | nil => simp
  | cons a rest =>
    rw [routeEdgeFlow_eq_of_ne_nil (List.cons_ne_nil a rest)]
    have hne_dep : ∀ x ∈ a :: rest, e ≠ s(none, some x) := fun x hx h ↦ by
      subst h; simp only [Sym2.mem_iff, Option.some.injEq, reduceCtorEq, false_or] at hinc
      exact hi (hinc ▸ hx)
    simp [hne_dep a List.mem_cons_self, hne_dep _ (List.getLast_mem (List.cons_ne_nil a rest)),
      show e ∉ pathEdges (a :: rest) from fun hm ↦ by
        induction e using Sym2.ind with | _ u v =>
        rcases mem_pathEdges_endpoints hm with ⟨x, hx, y, hy, hxy⟩
        rw [hxy, Sym2.mem_iff, Option.some.injEq, Option.some.injEq] at hinc
        rcases hinc with rfl | rfl <;> exact hi ‹_›]

/-- Total edge flow induced by a finite collection of routes `π : Finset (List ι)`. -/
@[expose] noncomputable def partitionEdgeFlow (π : Finset (List ι)) (e : Sym2 (Option ι)) : ℝ :=
  ∑ p ∈ π, routeEdgeFlow p e

lemma partitionEdgeFlow_def (π : Finset (List ι)) (e : Sym2 (Option ι)) :
    partitionEdgeFlow π e = ∑ p ∈ π, routeEdgeFlow p e := rfl

@[simp] lemma partitionEdgeFlow_empty (e : Sym2 (Option ι)) : partitionEdgeFlow ∅ e = 0 := by
  simp [partitionEdgeFlow_def]

private lemma partitionEdgeFlow_nonneg (π : Finset (List ι)) (e : Sym2 (Option ι)) :
    0 ≤ partitionEdgeFlow π e := Finset.sum_nonneg fun p _ ↦ routeEdgeFlow_nonneg p e

/-- Binary fleet-size indicator `z_k` selecting fleet size `m`: `1` if `k = m`, `0` otherwise. -/
@[expose] def partitionFleetIndicator (m k : ℕ) : ℝ := if k = m then 1 else 0

lemma partitionFleetIndicator_def (m k : ℕ) :
    partitionFleetIndicator m k = if k = m then 1 else 0 := rfl

@[simp] lemma partitionFleetIndicator_self (m : ℕ) : partitionFleetIndicator m m = 1 := by
  simp [partitionFleetIndicator_def]

@[simp] lemma partitionFleetIndicator_of_ne {m k : ℕ} (h : k ≠ m) :
    partitionFleetIndicator m k = 0 := by simp [partitionFleetIndicator_def, h]

private lemma infix_two_cons_cons {α : Type*} (u v x y : α) (rest : List α) :
    [u, v] <:+: x :: y :: rest ↔ (u = x ∧ v = y) ∨ [u, v] <:+: y :: rest := by
  conv_lhs => rw [List.infix_cons_iff]; simp [List.cons_prefix_cons]

private lemma infix_two_singleton_iff {α : Type*} (u v x : α) : ¬ [u, v] <:+: [x] := by
  rintro ⟨l, r, h⟩; have hl := congrArg List.length h; simp at hl; omega

private lemma infix_two_map_iff {α β : Type*} {f : α → β} (hf : Function.Injective f)
    (a b : α) (l : List α) : [f a, f b] <:+: l.map f ↔ [a, b] <:+: l := by
  induction l with
  | nil => simp
  | cons x xs ih => cases xs with
    | nil => simp [infix_two_singleton_iff]
    | cons y ys => rw [List.map_cons, List.map_cons, infix_two_cons_cons, infix_two_cons_cons,
        ← List.map_cons, ih, hf.eq_iff, hf.eq_iff]

private lemma mem_pathEdges_iff_infix {p : List ι} {a b : ι} :
    s(some a, some b) ∈ pathEdges p ↔ [a, b] <:+: p ∨ [b, a] <:+: p := by
  classical
  induction p with
  | nil => simp
  | cons x xs ih => cases xs with
    | nil => simp [infix_two_singleton_iff]
    | cons y ys => rw [pathEdges_cons_cons, Finset.mem_insert, ih, infix_two_cons_cons,
        infix_two_cons_cons, Sym2.eq_iff]; simp only [Option.some.injEq]; tauto

private lemma mem_of_mem_pathEdges_some {p : List ι} {a b : ι}
    (h : s(some a, some b) ∈ pathEdges p) : a ∈ p ∧ b ∈ p := by
  rcases mem_pathEdges_iff_infix.mp h with h1 | h2
  · exact ⟨h1.subset (by simp), h1.subset (by simp)⟩
  · exact ⟨h2.subset (by simp), h2.subset (by simp)⟩

private lemma sum_filter_eq_card_of_zero_or_one {α : Type*} (s : Finset α)
    (f : α → ℝ) (hf : ∀ a ∈ s, f a = 0 ∨ f a = 1) :
    ∑ a ∈ s, f a = ((let _ := Classical.propDecidable; s.filter (fun a ↦ f a = 1)).card : ℝ) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not s (fun a ↦ f a = 1), Finset.sum_eq_zero (fun a ha ↦
    (hf a (Finset.mem_filter.mp ha).1).resolve_right (Finset.mem_filter.mp ha).2), add_zero,
    Finset.sum_congr rfl (fun a ha ↦ (Finset.mem_filter.mp ha).2), Finset.sum_const,
    nsmul_eq_mul, mul_one]

private lemma sum_depotIncidentEdges_routeEdgeFlow [Fintype ι] {p : List ι} (hp : p ≠ []) :
    ∑ e ∈ depotIncidentEdges ι, routeEdgeFlow p e = 2 := by
  classical
  have h1 : ∀ e ∈ depotIncidentEdges ι, routeEdgeFlow p e =
      (if e = s(none, some (p.head hp)) then 1 else 0) +
        (if e = s(none, some (p.getLast hp)) then 1 else 0) := fun e he ↦ by
    rcases mem_depotIncidentEdges_iff.mp he with ⟨i, rfl⟩
    rw [routeEdgeFlow_eq_of_ne_nil hp]; simp [not_mem_pathEdges_depot]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp [mem_depotIncidentEdges_iff]; norm_num

private lemma sum_incidentEdges_routeEdgeFlow [Fintype ι] [DecidableEq ι] {p : List ι}
    (hp : p.Nodup) (i : ι) :
    ∑ e ∈ incidentEdges (some i), routeEdgeFlow p e = if i ∈ p then 2 else 0 := by
  induction p with
  | nil => simp
  | cons a tail ih => cases tail with
    | nil =>
      have hsingle : ∀ e, routeEdgeFlow [a] e = if e = s(none, some a) then 2 else 0 := fun e ↦ by
        by_cases h : e = s(none, some a) <;> simp [routeEdgeFlow_singleton a, h]
      have hmem : s(none, some a) ∈ incidentEdges (some i) ↔ i = a := by
        rw [mem_incidentEdges_iff]; simp [Sym2.mk_isDiag_iff, eq_comm]
      simp_rw [hsingle]; by_cases hia : i = a <;> simp [hmem, hia]
    | cons b rest =>
      simp_rw [routeEdgeFlow_cons_cons hp]
      have hab : a ≠ b := fun h ↦ (List.nodup_cons.mp hp).1 (h ▸ List.mem_cons_self)
      have h1 : s(none, some a) ∈ incidentEdges (some i) ↔ i = a := by
        rw [mem_incidentEdges_iff]; simp [Sym2.mk_isDiag_iff]
      have h2 : s(none, some b) ∈ incidentEdges (some i) ↔ i = b := by
        rw [mem_incidentEdges_iff]; simp [Sym2.mk_isDiag_iff]
      have h3 : s(some a, some b) ∈ incidentEdges (some i) ↔ i = a ∨ i = b := by
        rw [mem_incidentEdges_iff]; simp [Sym2.mk_isDiag_iff, hab]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        ih hp.of_cons, h1, h2, h3]
      by_cases hia : i = a
      · subst hia; simp [hab, (List.nodup_cons.mp hp).1]; norm_num
      · by_cases hib : i = b
        · subst hib; simp [hia]
        · simp [hia, hib]

private lemma sum_incidentEdges_partitionEdgeFlow [Fintype ι] [DecidableEq ι] {μ : ι → ℝ} {f Q : ℝ}
    {S : Finset ι} {m : ℕ} {π : Finset (List ι)} (hπ : IsPathPartition μ f Q S m π) (i : ι) :
    ∑ e ∈ incidentEdges (some i), partitionEdgeFlow π e = if i ∈ S then 2 else 0 := by
  simp_rw [partitionEdgeFlow_def]
  rw [Finset.sum_comm, Finset.sum_congr rfl
    (fun p hp ↦ sum_incidentEdges_routeEdgeFlow (hπ.2.1 p hp).2.1 i)]
  by_cases hiS : i ∈ S
  · rcases (hπ.2.2.2 i).mp hiS with ⟨p₀, hp₀, hip₀⟩
    rw [Finset.sum_eq_single p₀ (fun p hp hne ↦ by
      simp [show i ∉ p from fun hm ↦ Finset.disjoint_left.mp (hπ.2.2.1 hp₀ hp hne.symm)
        hip₀ (mem_pathNodes_iff.mpr hm)]) (fun h ↦ absurd hp₀ h)]
    simp [hiS, mem_pathNodes_iff.mp hip₀]
  · simp only [hiS, ↓reduceIte]; exact Finset.sum_eq_zero fun p hp ↦ by
      simp [show i ∉ p from fun hm ↦ hiS ((hπ.2.2.2 i).mpr ⟨p, hp, mem_pathNodes_iff.mpr hm⟩)]

private lemma partitionEdgeFlow_edgeSetOf_eq_one_iff {μ : ι → ℝ} {f Q : ℝ} {S T : Finset ι}
    {m : ℕ} {π : Finset (List ι)} (hπ : IsPathPartition μ f Q S m π)
    {e : Sym2 (Option ι)} (he : e ∈ edgeSetOf T) :
    partitionEdgeFlow π e = 1 ↔ ∃ p ∈ π, e ∈ pathEdges p := by
  classical
  rcases mem_edgeSetOf_iff.mp he with ⟨i, _, j, _, _, rfl⟩
  simp_rw [partitionEdgeFlow_def, routeEdgeFlow_some_some]
  constructor
  · intro h1; by_contra hno; push Not at hno
    rw [Finset.sum_eq_zero (fun p hp ↦ by simp [hno p hp])] at h1; norm_num at h1
  · rintro ⟨p₀, hp₀, hep₀⟩
    rw [Finset.sum_eq_single p₀ (fun p hp hne ↦ by
      have hi_not : i ∉ p := fun hm ↦ Finset.disjoint_left.mp (hπ.2.2.1 hp₀ hp hne.symm)
        (mem_pathNodes_iff.mpr (mem_of_mem_pathEdges_some hep₀).1) (mem_pathNodes_iff.mpr hm)
      simp [show s(some i, some j) ∉ pathEdges p from
        fun hm ↦ hi_not (mem_of_mem_pathEdges_some hm).1]) (fun h ↦ absurd hp₀ h)]
    simp [hep₀]

private lemma partitionEdgeFlow_edgeSetOf_zero_or_one {μ : ι → ℝ} {f Q : ℝ} {S T : Finset ι}
    {m : ℕ} {π : Finset (List ι)} (hπ : IsPathPartition μ f Q S m π)
    {e : Sym2 (Option ι)} (he : e ∈ edgeSetOf T) :
    partitionEdgeFlow π e = 0 ∨ partitionEdgeFlow π e = 1 := by
  classical
  by_cases h1 : ∃ p ∈ π, e ∈ pathEdges p
  · exact Or.inr ((partitionEdgeFlow_edgeSetOf_eq_one_iff hπ he).mpr h1)
  · left; push Not at h1; rcases mem_edgeSetOf_iff.mp he with ⟨i, _, j, _, _, rfl⟩
    simp_rw [partitionEdgeFlow_def, routeEdgeFlow_some_some]
    exact Finset.sum_eq_zero fun p hp ↦ by simp [h1 p hp]

private lemma eq_of_append_cons_eq_append_cons {α : Type*} {xs ys xs' ys' : List α} {b : α}
    (h : (xs ++ b :: ys).Nodup) (heq : xs ++ b :: ys = xs' ++ b :: ys') :
    xs = xs' ∧ ys = ys' := by
  induction xs generalizing xs' with
  | nil => cases xs' with
    | nil => simpa using heq
    | cons x t =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      exact absurd (heq.2 ▸ List.mem_append_right t List.mem_cons_self)
        (List.nodup_cons.mp (heq.1 ▸ h)).1
  | cons x t ih => cases xs' with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
      exact absurd (List.mem_append_right t List.mem_cons_self) (List.nodup_cons.mp (heq.1 ▸ h)).1
    | cons x' t' =>
      simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, htail⟩
      obtain ⟨ht, hy⟩ := ih h.of_cons htail; exact ⟨congrArg (x :: ·) ht, hy⟩

private lemma infix_cons_left_of_mem_pathEdges {p : List ι} (hp : p.Nodup) {a b : ι}
    {rest : List ι} (hnodup : (a :: b :: rest).Nodup) (htail : (b :: rest) <:+: p)
    (hmem : s(some a, some b) ∈ pathEdges p) :
    (a :: b :: rest) <:+: p ∨ (a :: b :: rest).reverse <:+: p := by
  cases rest with
  | nil => rw [mem_pathEdges_iff_infix] at hmem; simpa [List.reverse_cons] using hmem
  | cons c rest' =>
    have hnot_ac : a ≠ c := fun h ↦
      (List.nodup_cons.mp hnodup).1 (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    rcases htail with ⟨l, r, hp₀⟩
    have h0 : l ++ b :: (c :: rest' ++ r) = p := by simpa [List.append_assoc] using hp₀
    rcases mem_pathEdges_iff_infix.mp hmem with ⟨l₁, r₁, hp₁⟩ | ⟨l₁, r₁, hp₁⟩
    · obtain ⟨hl, _⟩ := eq_of_append_cons_eq_append_cons (h0 ▸ hp)
        (show l ++ b :: (c :: rest' ++ r) = (l₁ ++ [a]) ++ b :: r₁ by
          rw [h0, ← hp₁]; simp [List.append_assoc])
      exact Or.inl ⟨l₁, r, by rw [← hp₀, hl]; simp [List.append_assoc]⟩
    · obtain ⟨_, hr⟩ := eq_of_append_cons_eq_append_cons (h0 ▸ hp)
        (show l ++ b :: (c :: rest' ++ r) = l₁ ++ b :: (a :: r₁) by
          rw [h0, ← hp₁]; simp [List.append_assoc])
      simp only [List.cons_append, List.cons.injEq] at hr; exact absurd hr.1.symm hnot_ac

private lemma exists_infix_of_forall_mem_pathEdges {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι} {m : ℕ}
    {π : Finset (List ι)} (hπ : IsPathPartition μ f Q S m π) {p' : List ι}
    (hp'_len : 2 ≤ p'.length) (hp'_nodup : p'.Nodup)
    (hedge : ∀ e ∈ pathEdges p', ∃ p ∈ π, e ∈ pathEdges p) :
    ∃ p ∈ π, p' <:+: p ∨ p'.reverse <:+: p := by
  classical
  induction p' with
  | nil => simp at hp'_len
  | cons a tail ih => cases tail with
    | nil => simp at hp'_len
    | cons b rest => cases rest with
      | nil =>
        rcases hedge _ (by rw [pathEdges_cons_cons]; exact Finset.mem_insert_self _ _) with
          ⟨p, hp, hep⟩
        rw [mem_pathEdges_iff_infix] at hep; exact ⟨p, hp, by simpa [List.reverse_cons] using hep⟩
      | cons c rest' =>
        obtain ⟨p, hp, htail_inf⟩ := ih (by simp) hp'_nodup.of_cons fun e he ↦
          hedge e (by rw [pathEdges_cons_cons]; exact Finset.mem_insert_of_mem he)
        obtain ⟨q, hq, heq⟩ := hedge _
          (by rw [pathEdges_cons_cons]; exact Finset.mem_insert_self _ _)
        have hbp : b ∈ pathNodes p := mem_pathNodes_iff.mpr (by
          rcases htail_inf with h1 | h2
          · exact h1.subset List.mem_cons_self
          · exact h2.subset (List.mem_reverse.mpr List.mem_cons_self))
        have hpq : q = p := by
          by_contra hne; exact Finset.disjoint_left.mp (hπ.2.2.1 hq hp hne)
            (mem_pathNodes_iff.mpr (mem_of_mem_pathEdges_some heq).2) hbp
        subst hpq; refine ⟨q, hq, ?_⟩
        rcases htail_inf with h1 | h2
        · exact infix_cons_left_of_mem_pathEdges (hπ.2.1 q hq).2.1 hp'_nodup h1 heq
        · have h2' : (b :: c :: rest') <:+: q.reverse := by
            simpa [List.reverse_reverse] using List.reverse_infix.mpr h2
          rcases infix_cons_left_of_mem_pathEdges (List.nodup_reverse.mpr (hπ.2.1 q hq).2.1)
            hp'_nodup h2' (by rw [pathEdges_reverse]; exact heq) with hr1 | hr2
          · exact Or.inr (by simpa [List.reverse_reverse] using List.reverse_infix.mpr hr1)
          · exact Or.inl (by simpa [List.reverse_reverse] using List.reverse_infix.mpr hr2)

/-- For a path `p'` occurring as a subpath (in either orientation) of some route in partition `π`,
the total edge flow `pathFlow (partitionEdgeFlow π) p'` equals `p'.length - 1`. -/
theorem pathFlow_partitionEdgeFlow_eq_of_infix {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι} {m : ℕ}
    {π : Finset (List ι)} (hπ : IsPathPartition μ f Q S m π) {p' : List ι}
    (hp'_ne : p' ≠ []) (hp'_nodup : p'.Nodup)
    (hinf : ∃ p ∈ π, p' <:+: p ∨ p'.reverse <:+: p) :
    pathFlow (partitionEdgeFlow π) p' = (p'.length : ℝ) - 1 := by
  classical
  rw [pathFlow_eq_sum_pathEdges (partitionEdgeFlow π) hp'_nodup]; rcases hinf with ⟨p, hp, hsub⟩
  have hpe_sub : pathEdges p' ⊆ pathEdges p := by
    rcases hsub with h1 | h2
    · exact pathEdges_subset_of_infix h1
    · rw [← pathEdges_reverse p']; exact pathEdges_subset_of_infix h2
  rw [Finset.sum_congr rfl (fun e he ↦ (partitionEdgeFlow_edgeSetOf_eq_one_iff hπ
      (pathEdges_subset_edgeSetOf (hπ.2.1 p hp).2.1 (hpe_sub he))).mpr ⟨p, hp, hpe_sub he⟩),
    Finset.sum_const, nsmul_eq_mul, mul_one, card_pathEdges_of_nodup hp'_nodup,
    Nat.cast_sub (Nat.pos_of_ne_zero (List.length_pos_iff.mpr hp'_ne).ne'), Nat.cast_one]

/-- For a nonempty `Nodup` customer list `p'` that is not a subpath (in either orientation) of any
route in partition `π` of `Finset.univ`, `pathFlow (partitionEdgeFlow π) p' ≤ p'.length - 2`. -/
theorem pathFlow_partitionEdgeFlow_le_sub_two_of_not_infix [Fintype ι] {μ : ι → ℝ} {f Q : ℝ}
    {m : ℕ} {π : Finset (List ι)} (hπ : IsPathPartition μ f Q Finset.univ m π)
    {p' : List ι} (hp'_ne : p' ≠ []) (hp'_nodup : p'.Nodup)
    (hnot : ¬ ∃ p ∈ π, p' <:+: p ∨ p'.reverse <:+: p) :
    pathFlow (partitionEdgeFlow π) p' ≤ (p'.length : ℝ) - 2 := by
  classical
  have hp'_len : 2 ≤ p'.length := by
    by_contra hlt
    have h1 : p'.length = 1 := by have hpos := List.length_pos_iff.mpr hp'_ne; omega
    rcases List.length_eq_one_iff.mp h1 with ⟨a, rfl⟩
    rcases (hπ.2.2.2 a).mp (Finset.mem_univ a) with ⟨p, hp, hap⟩
    exact hnot ⟨p, hp, Or.inl ((List.singleton_infix_iff a p).mpr (mem_pathNodes_iff.mp hap))⟩
  rw [pathFlow_eq_sum_pathEdges (partitionEdgeFlow π) hp'_nodup]
  have hsub := pathEdges_subset_edgeSetOf hp'_nodup
  have h01 : ∀ e ∈ pathEdges p', partitionEdgeFlow π e = 0 ∨ partitionEdgeFlow π e = 1 :=
    fun e he ↦ partitionEdgeFlow_edgeSetOf_zero_or_one hπ (hsub he)
  have hex0 : ∃ e₀ ∈ pathEdges p', partitionEdgeFlow π e₀ ≠ 1 := by
    by_contra hall; push Not at hall
    exact hnot (exists_infix_of_forall_mem_pathEdges hπ hp'_len hp'_nodup fun e he ↦
      (partitionEdgeFlow_edgeSetOf_eq_one_iff hπ (hsub he)).mp (hall e he))
  rcases hex0 with ⟨e₀, he₀, hne1⟩
  rw [← Finset.add_sum_erase _ _ he₀, (h01 e₀ he₀).resolve_right hne1, zero_add]
  calc ∑ e ∈ (pathEdges p').erase e₀, partitionEdgeFlow π e ≤
        ∑ _ ∈ (pathEdges p').erase e₀, (1 : ℝ) := Finset.sum_le_sum fun e he ↦ by
          rcases h01 e (Finset.mem_of_mem_erase he) with h0 | h1 <;> linarith
    _ = (p'.length : ℝ) - 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem he₀,
          card_pathEdges_of_nodup hp'_nodup, Nat.cast_sub (by omega : 1 ≤ p'.length - 1),
          Nat.cast_sub (by omega : 1 ≤ p'.length), Nat.cast_one]
        linarith

private lemma mem_pathEdges_append_of_ne_nil {q₁ q₂ : List ι} (hq₁ : q₁ ≠ []) (hq₂ : q₂ ≠ [])
    {e : Sym2 (Option ι)} (he : e ∈ pathEdges (q₁ ++ q₂)) :
    e = s(some (q₁.getLast hq₁), some (q₂.head hq₂)) ∨ e ∈ pathEdges q₁ ∨ e ∈ pathEdges q₂ := by
  classical
  induction q₁ with
  | nil => exact absurd rfl hq₁
  | cons x xs ih => cases q₂ with
    | nil => exact absurd rfl hq₂
    | cons y ys => cases xs with
      | nil =>
        simp only [List.nil_append, List.cons_append, pathEdges_cons_cons, Finset.mem_insert] at he
        rcases he with rfl | he' <;> [exact Or.inl rfl; exact Or.inr (Or.inr he')]
      | cons z zs =>
        change e ∈ pathEdges (x :: z :: (zs ++ y :: ys)) at he
        rw [pathEdges_cons_cons, Finset.mem_insert] at he
        rcases he with rfl | he'
        · right; left; rw [pathEdges_cons_cons]; exact Finset.mem_insert_self _ _
        · rcases ih (List.cons_ne_nil z zs) he' with rfl | h1 | h2
          · exact Or.inl rfl
          · right; left; rw [pathEdges_cons_cons]; exact Finset.mem_insert_of_mem h1
          · exact Or.inr (Or.inr h2)

/-- Concatenating two customer sequences does not increase the first-stage route cost under a
metric cost function. -/
theorem firstStageCost_routeEdgeFlow_concat_le [Fintype ι] (c : MetricCost ι)
    (p₁ p₂ : List ι) :
    firstStageCost c (routeEdgeFlow (p₁ ++ p₂)) ≤
      firstStageCost c (routeEdgeFlow p₁) + firstStageCost c (routeEdgeFlow p₂) := by
  classical
  have hnonneg : ∀ p : List ι, 0 ≤ firstStageCost c (routeEdgeFlow p) := fun p ↦ by
    rw [firstStageCost_def]
    exact Finset.sum_nonneg fun e _ ↦ mul_nonneg (c.nonneg e) (routeEdgeFlow_nonneg p e)
  cases p₁ with
  | nil => simp only [List.nil_append]; linarith [hnonneg ([] : List ι)]
  | cons a₁ r₁ => cases p₂ with
    | nil => simp only [List.append_nil]; linarith [hnonneg ([] : List ι)]
    | cons a₂ r₂ =>
      set E := depotIncidentEdges ι ∪ edgeSetOf (Finset.univ : Finset ι)
      have hcost_single : ∀ e₀ ∈ E,
          ∑ e ∈ E, c.cost e * (if e = e₀ then (1 : ℝ) else 0) = c.cost e₀ := fun e₀ he₀ ↦ by
        have ht : ∀ e ∈ E, c.cost e * (if e = e₀ then (1 : ℝ) else 0) =
            if e = e₀ then c.cost e else 0 := fun e _ ↦ by split_ifs <;> simp
        rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq']; simp [he₀]
      have hcost_route : ∀ (p : List ι) (hp : p ≠ []), firstStageCost c (routeEdgeFlow p) =
          c.cost s(none, some (p.head hp)) + c.cost s(none, some (p.getLast hp)) +
            ∑ e ∈ E, c.cost e * (if e ∈ pathEdges p then 1 else 0) := fun p hp ↦ by
        have hcongr : ∀ e ∈ E, c.cost e * routeEdgeFlow p e =
            c.cost e * (if e = s(none, some (p.head hp)) then 1 else 0) +
              c.cost e * (if e = s(none, some (p.getLast hp)) then 1 else 0) +
              c.cost e * (if e ∈ pathEdges p then 1 else 0) := fun e _ ↦ by
          rw [routeEdgeFlow_eq_of_ne_nil hp]; ring
        rw [firstStageCost_def, Finset.sum_congr rfl hcongr, Finset.sum_add_distrib,
          Finset.sum_add_distrib,
          hcost_single _ (Finset.mem_union_left _ (mem_depotIncidentEdges_iff.mpr ⟨_, rfl⟩)),
          hcost_single _ (Finset.mem_union_left _ (mem_depotIncidentEdges_iff.mpr ⟨_, rfl⟩))]
      have hp₁ : a₁ :: r₁ ≠ [] := List.cons_ne_nil a₁ r₁
      have hp₂ : a₂ :: r₂ ≠ [] := List.cons_ne_nil a₂ r₂
      have hp₁₂ : (a₁ :: r₁) ++ (a₂ :: r₂) ≠ [] := List.append_ne_nil_of_left_ne_nil hp₁ _
      set l₁ := (a₁ :: r₁).getLast hp₁
      have hmid_cost : ∑ e ∈ E, c.cost e * (if e = s(some l₁, some a₂) then (1 : ℝ) else 0) =
          c.cost s(some l₁, some a₂) := by
        by_cases hdiag : l₁ = a₂
        · subst hdiag
          rw [Finset.sum_eq_zero (fun e he ↦ by simp [show e ≠ s(some l₁, some l₁) from fun h ↦ by
            subst h; rcases Finset.mem_union.mp he with h1 | h2
            · rcases mem_depotIncidentEdges_iff.mp h1 with ⟨k, hk⟩
              exact ne_depot_of_some_some l₁ l₁ k hk
            · exact not_isDiag_of_mem_edgeSetOf h2 (by simp [Sym2.mk_isDiag_iff])]), c.diag_zero]
        · exact hcost_single _ (Finset.mem_union_right _
            (mem_edgeSetOf_iff.mpr ⟨l₁, Finset.mem_univ _, a₂, Finset.mem_univ _, hdiag, rfl⟩))
      have hsum_le :
          ∑ e ∈ E, c.cost e * (if e ∈ pathEdges ((a₁ :: r₁) ++ (a₂ :: r₂)) then (1 : ℝ) else 0) ≤
            (∑ e ∈ E, c.cost e * (if e ∈ pathEdges (a₁ :: r₁) then 1 else 0)) +
              (∑ e ∈ E, c.cost e * (if e ∈ pathEdges (a₂ :: r₂) then 1 else 0)) +
              c.cost s(some l₁, some a₂) := calc
        _ ≤ ∑ e ∈ E, c.cost e * ((if e ∈ pathEdges (a₁ :: r₁) then 1 else 0) +
              (if e ∈ pathEdges (a₂ :: r₂) then 1 else 0) +
              (if e = s(some l₁, some a₂) then 1 else 0)) := Finset.sum_le_sum fun e _ ↦ by
            refine mul_le_mul_of_nonneg_left ?_ (c.nonneg e)
            by_cases he : e ∈ pathEdges ((a₁ :: r₁) ++ (a₂ :: r₂))
            · have hm := mem_pathEdges_append_of_ne_nil hp₁ hp₂ he
              change e = s(some l₁, some a₂) ∨ e ∈ pathEdges (a₁ :: r₁) ∨
                e ∈ pathEdges (a₂ :: r₂) at hm
              by_cases h1 : e ∈ pathEdges (a₁ :: r₁) <;>
                by_cases h2 : e ∈ pathEdges (a₂ :: r₂) <;>
                by_cases h3 : e = s(some l₁, some a₂) <;> simp_all
            · simp only [he, ↓reduceIte]; positivity
        _ = _ := by simp_rw [mul_add, Finset.sum_add_distrib, hmid_cost]
      have htri := c.triangle (some l₁) none (some a₂); rw [c.cost_symm (some l₁) none] at htri
      rw [hcost_route _ hp₁₂, hcost_route _ hp₁, hcost_route _ hp₂,
        show (a₁ :: r₁).head hp₁ = a₁ from rfl, show (a₂ :: r₂).head hp₂ = a₂ from rfl,
        show (a₁ :: r₁).getLast hp₁ = l₁ from rfl,
        show ((a₁ :: r₁) ++ (a₂ :: r₂)).head hp₁₂ = a₁ from rfl,
        List.getLast_append_of_ne_nil hp₁₂ hp₂]
      linarith

end MIPAndFlows

/-! ### 2. Tree/path decomposition and exact MIP-to-partition correspondence -/

section TreeDecompositionAndBijection

variable {ι : Type*}

private lemma exists_adj_across_walk {V : Type*} {H : SimpleGraph V} {u z : V} (w : H.Walk u z)
    (S : Set V) (hu : u ∈ S) (hz : z ∉ S) : ∃ a ∈ S, ∃ b ∉ S, H.Adj a b := by
  induction w with
  | nil => exact absurd hu hz
  | @cons a b _ hadj _ ih =>
    by_cases hb : b ∈ S <;> [exact ih hb hz; exact ⟨a, hu, b, hb, hadj⟩]

private lemma exists_two_neighbors_of_mem_walk_ne {V : Type*} {H : SimpleGraph V} {u v x : V}
    (w : H.Walk u v) (hw : w.IsPath) (hx : x ∈ w.support) (hxu : x ≠ u) (hxv : x ≠ v) :
    ∃ x₁ ∈ w.support, ∃ x₂ ∈ w.support, x₁ ≠ x₂ ∧ H.Adj x x₁ ∧ H.Adj x x₂ := by
  induction w with
  | nil => rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx; exact absurd hx hxu
  | @cons a b _ hadj w' ih =>
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx; rcases hx with rfl | hx'
    · exact absurd rfl hxu
    · by_cases hxb : x = b
      · subst hxb; cases w' with
        | nil => exact absurd rfl hxv
        | @cons _ d _ hadj' w'' =>
          have hnodup := hw.support_nodup
          rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
          have hd_mem : d ∈ (SimpleGraph.Walk.cons hadj' w'').support := by
            rw [SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support w'')
          refine ⟨a, SimpleGraph.Walk.start_mem_support _, d, ?_,
            fun h ↦ hnodup.1 (h ▸ hd_mem), hadj.symm, hadj'⟩
          rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ hd_mem
      · obtain ⟨x₁, hx₁, x₂, hx₂, hne, ha₁, ha₂⟩ := ih hw.of_cons hx' hxb hxv
        exact ⟨x₁, List.mem_cons_of_mem _ hx₁, x₂, List.mem_cons_of_mem _ hx₂, hne, ha₁, ha₂⟩

private lemma mem_edges_iff_infix_support {V : Type*} {H : SimpleGraph V} :
    ∀ {u v : V} (w : H.Walk u v) (a b : V),
      s(a, b) ∈ w.edges ↔ [a, b] <:+: w.support ∨ [b, a] <:+: w.support
  | _, _, .nil, a, b => by
    simp [SimpleGraph.Walk.edges_nil, SimpleGraph.Walk.support_nil, infix_two_singleton_iff]
  | _, _, .cons (v := y) _ w', a, b => by
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons, SimpleGraph.Walk.support_cons]
    have hsup : w'.support = y :: w'.support.tail := (SimpleGraph.Walk.cons_tail_support w').symm
    rw [hsup, infix_two_cons_cons, infix_two_cons_cons, ← hsup, mem_edges_iff_infix_support w' a b,
      Sym2.eq_iff]; tauto

private lemma exists_hamiltonian_path_of_isTree_degree_le_two
    {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hTree : H.IsTree) (hdeg : ∀ v, H.degree v ≤ 2) :
    ∃ p : List V, p ≠ [] ∧ p.Nodup ∧ p.toFinset = Finset.univ ∧
      ∀ u v : V, H.Adj u v ↔ [u, v] <:+: p ∨ [v, u] <:+: p := by
  by_cases hsub : Subsingleton V
  · have hne : Nonempty V := hTree.connected.nonempty; let u : V := Classical.arbitrary V
    refine ⟨[u], List.cons_ne_nil u [], List.nodup_singleton u,
      by ext v; simp [Subsingleton.elim v u], fun a b ↦
        ⟨fun hadj ↦ absurd (Subsingleton.elim a b) hadj.ne,
         fun h ↦ absurd h (by simp [infix_two_singleton_iff])⟩⟩
  · have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    obtain ⟨u, v, huv, hdu, hdv⟩ := hTree.exists_ne_and_degree_eq_one
    obtain ⟨w, hw⟩ := hTree.connected.exists_isPath u v
    have hcover : ∀ z : V, z ∈ w.support := by
      by_contra hnot; push Not at hnot; rcases hnot with ⟨z, hz⟩
      obtain ⟨q⟩ := hTree.connected u z
      obtain ⟨x, hx, y, hy, hadj⟩ :=
        exists_adj_across_walk q {s | s ∈ w.support} w.start_mem_support hz
      by_cases hxu : x = u
      · subst hxu; cases hwe : w with
        | nil => exact absurd rfl huv
        | @cons _ u₁ _ hadj₁ w₁ =>
          have hmem_u₁ : u₁ ∈ (SimpleGraph.Walk.cons hadj₁ w₁).support := by
            rw [SimpleGraph.Walk.support_cons]
            exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support w₁)
          obtain ⟨_, _, hw₀_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdu
          rw [hwe] at hy; exact hy ((hw₀_uniq y hadj).trans (hw₀_uniq u₁ hadj₁).symm ▸ hmem_u₁)
      · by_cases hxv : x = v
        · subst hxv; cases hwe : w.reverse with
          | nil => exact absurd rfl huv.symm
          | @cons _ v₁ _ hadj₁ w₁ =>
            have hmem_v₁ : v₁ ∈ w.support := by
              rw [← List.mem_reverse, ← SimpleGraph.Walk.support_reverse, hwe,
                SimpleGraph.Walk.support_cons]
              exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support w₁)
            obtain ⟨_, _, hw₀_uniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdv
            exact hy ((hw₀_uniq y hadj).trans (hw₀_uniq v₁ hadj₁).symm ▸ hmem_v₁)
        · obtain ⟨x₁, hx₁, x₂, hx₂, hne, ha₁, ha₂⟩ :=
            exists_two_neighbors_of_mem_walk_ne w hw hx hxu hxv
          have hcard3 : ({x₁, x₂, y} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · intro h; rw [Finset.mem_singleton] at h; subst h; exact hy hx₂
            · simp only [Finset.mem_insert, Finset.mem_singleton]
              rintro (rfl | rfl) <;> [exact hne rfl; exact hy hx₁]
          have h3 : 3 ≤ H.degree x := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hcard3]
            exact Finset.card_le_card fun t ht ↦ by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rw [SimpleGraph.mem_neighborFinset]; rcases ht with rfl | rfl | rfl <;> assumption
          exact absurd (h3.trans (hdeg x)) (by omega)
    refine ⟨w.support, SimpleGraph.Walk.support_ne_nil w, hw.support_nodup,
      by ext z; simp [hcover z], fun a b ↦ ?_⟩
    rw [← mem_edges_iff_infix_support w a b]
    refine ⟨fun hadj ↦ ?_, w.adj_of_mem_edges⟩
    obtain ⟨w₁, w₂, hw₁, hw₂, hweq⟩ := hw.mem_support_iff_exists_append.mp (hcover a)
    rcases (SimpleGraph.Walk.mem_support_append_iff w₁ w₂).mp (hweq ▸ hcover b) with hb₁ | hb₂
    · obtain ⟨_, q₂, _, hq₂, hqeq⟩ := hw₁.mem_support_iff_exists_append.mp hb₁
      have hpe : q₂ = hadj.symm.toWalk := Subtype.mk.inj <|
        (hTree.isAcyclic.subsingleton_path b a).elim ⟨q₂, hq₂⟩ ⟨_, hadj.symm.isPath_toWalk⟩
      rw [hweq, SimpleGraph.Walk.edges_append, List.mem_append, hqeq,
        SimpleGraph.Walk.edges_append, List.mem_append, Sym2.eq_swap]
      exact Or.inl (Or.inr (by rw [hpe]; simp))
    · obtain ⟨q₁, _, hq₁, _, hqeq⟩ := hw₂.mem_support_iff_exists_append.mp hb₂
      have hpe : q₁ = hadj.toWalk := Subtype.mk.inj <|
        (hTree.isAcyclic.subsingleton_path a b).elim ⟨q₁, hq₁⟩ ⟨_, hadj.isPath_toWalk⟩
      rw [hweq, SimpleGraph.Walk.edges_append, List.mem_append, hqeq,
        SimpleGraph.Walk.edges_append, List.mem_append]
      exact Or.inr (Or.inl (by rw [hpe]; simp))

private lemma card_neighborFinset_of_adj_iff_infix {V : Type*} [Fintype V] [DecidableEq V]
    (p : List V) (hp_ne : p ≠ []) (hp_nodup : p.Nodup) (v : V) (hv : v ∈ p) :
    (Finset.univ.filter (fun w : V ↦ [v, w] <:+: p ∨ [w, v] <:+: p)).card =
      2 - (if v = p.head hp_ne then 1 else 0) - (if v = p.getLast hp_ne then 1 else 0) := by
  induction p with
  | nil => exact absurd rfl hp_ne
  | cons a tail ih => cases tail with
    | nil =>
      rcases List.mem_singleton.mp hv with rfl
      rw [show Finset.univ.filter (fun w : V ↦ [v, w] <:+: [v] ∨ [w, v] <:+: [v]) = ∅ from
        Finset.filter_eq_empty_iff.mpr fun w _ ↦ by simp [infix_two_singleton_iff]]
      simp
    | cons b rest =>
      have ha_notMem : a ∉ b :: rest := (List.nodup_cons.mp hp_nodup).1
      have hlast : (a :: b :: rest).getLast hp_ne =
          (b :: rest).getLast (List.cons_ne_nil b rest) :=
        List.getLast_cons (List.cons_ne_nil b rest)
      have hinf_step : ∀ w : V, ([v, w] <:+: a :: b :: rest ∨ [w, v] <:+: a :: b :: rest) ↔
          (v = a ∧ w = b) ∨ (w = a ∧ v = b) ∨ ([v, w] <:+: b :: rest ∨ [w, v] <:+: b :: rest) :=
        fun w ↦ by rw [infix_two_cons_cons, infix_two_cons_cons]; tauto
      by_cases hva : v = a
      · subst hva
        have hfilt : Finset.univ.filter (fun w : V ↦ [v, w] <:+: v :: b :: rest ∨
              [w, v] <:+: v :: b :: rest) = {b} := by
          ext w; rw [Finset.mem_filter, Finset.mem_singleton, hinf_step w]
          simp only [Finset.mem_univ, true_and]; refine ⟨?_, fun h ↦ by subst h; simp⟩
          rintro (⟨_, rfl⟩ | ⟨rfl, hvb⟩ | (h1 | h2))
          · rfl
          · exact absurd hvb (fun h ↦ ha_notMem (h ▸ List.mem_cons_self))
          · exact absurd (h1.subset List.mem_cons_self) ha_notMem
          · exact absurd (h2.subset (List.mem_cons_of_mem _ List.mem_cons_self)) ha_notMem
        rw [hfilt, Finset.card_singleton, hlast]
        simp [show v ≠ (b :: rest).getLast (List.cons_ne_nil b rest) from
          fun h ↦ ha_notMem (h ▸ List.getLast_mem (List.cons_ne_nil b rest))]
      · have ih_tail := ih (List.cons_ne_nil b rest) hp_nodup.of_cons
          ((List.mem_cons.mp hv).resolve_left hva)
        rw [show (b :: rest).head (List.cons_ne_nil b rest) = b from rfl] at ih_tail
        by_cases hvb : v = b
        · subst hvb
          have hfilt : Finset.univ.filter (fun w : V ↦ [v, w] <:+: a :: v :: rest ∨
                [w, v] <:+: a :: v :: rest) = insert a (Finset.univ.filter (fun w : V ↦
                  [v, w] <:+: v :: rest ∨ [w, v] <:+: v :: rest)) := by
            ext w; rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_filter, hinf_step w]
            simp only [Finset.mem_univ, true_and, hva, false_and, false_or, and_true]
          have ha_not_tail : a ∉ Finset.univ.filter (fun w : V ↦
              [v, w] <:+: v :: rest ∨ [w, v] <:+: v :: rest) := fun hm ↦ by
            rcases (Finset.mem_filter.mp hm).2 with h1 | h2
            · exact ha_notMem (h1.subset (List.mem_cons_of_mem _ List.mem_cons_self))
            · exact ha_notMem (h2.subset List.mem_cons_self)
          rw [hfilt, Finset.card_insert_of_notMem ha_not_tail, ih_tail, hlast]
          simp only [List.head_cons, hva, ↓reduceIte, Nat.sub_zero]; split_ifs <;> omega
        · have hfilt : Finset.univ.filter (fun w : V ↦ [v, w] <:+: a :: b :: rest ∨
                [w, v] <:+: a :: b :: rest) = Finset.univ.filter (fun w : V ↦
                [v, w] <:+: b :: rest ∨ [w, v] <:+: b :: rest) := by
            ext w; rw [Finset.mem_filter, Finset.mem_filter, hinf_step w]; simp [hva, hvb]
          simp only [hvb, ↓reduceIte, Nat.sub_zero] at ih_tail; rw [hfilt, ih_tail, hlast]
          simp [hva]

private lemma exists_component_paths_of_isAcyclic_degree_le_two [DecidableEq ι]
    {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hAcyc : H.IsAcyclic) (hDeg : ∀ v, H.degree v ≤ 2) (f : V → ι) (hf : Function.Injective f) :
    ∃ compPath : H.ConnectedComponent → List ι,
      (∀ c, ∃ hne : compPath c ≠ [], (compPath c).Nodup ∧
        (∀ i, i ∈ pathNodes (compPath c) ↔ ∃ v ∈ c.supp, f v = i) ∧
        (∀ u v, u ∈ c.supp → v ∈ c.supp →
          (H.Adj u v ↔ [f u, f v] <:+: compPath c ∨ [f v, f u] <:+: compPath c)) ∧
        (∀ v, v ∈ c.supp → H.degree v =
          2 - (if f v = (compPath c).head hne then 1 else 0) -
            (if f v = (compPath c).getLast hne then 1 else 0))) := by
  classical
  have hcomp_list : ∀ c : H.ConnectedComponent,
      ∃ q : List ι, ∃ hne : q ≠ [], q.Nodup ∧
        (∀ i, i ∈ pathNodes q ↔ ∃ v ∈ c.supp, f v = i) ∧
        (∀ u v, u ∈ c.supp → v ∈ c.supp → (H.Adj u v ↔ [f u, f v] <:+: q ∨ [f v, f u] <:+: q)) ∧
        (∀ v, v ∈ c.supp → H.degree v =
          2 - (if f v = q.head hne then 1 else 0) - (if f v = q.getLast hne then 1 else 0)) := by
    intro c
    have hcdeg_eq : ∀ u : c, c.toSimpleGraph.degree u = H.degree u.1 := fun u ↦ by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun y _ ↦ y.1)
        (fun y hy ↦ (H.mem_neighborFinset u.1 y.1).mpr
          ((c.toSimpleGraph.mem_neighborFinset u y).mp hy))
        (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦ ?_
      have h1 : H.Adj u.1 w := (H.mem_neighborFinset u.1 w).mp hw
      exact ⟨⟨w, c.mem_supp_of_adj_mem_supp u.2 h1⟩,
        (c.toSimpleGraph.mem_neighborFinset u ⟨w, _⟩).mpr h1, rfl⟩
    obtain ⟨pc, hpc_ne, hpc_nodup, hpc_univ, hpc_adj⟩ :=
      exists_hamiltonian_path_of_isTree_degree_le_two c.toSimpleGraph
        (hAcyc.isTree_connectedComponent c) (fun u ↦ (hcdeg_eq u).symm ▸ hDeg u.1)
    let q : List ι := pc.map (fun x : c ↦ f x.1)
    have hq_ne : q ≠ [] := mt List.map_eq_nil_iff.mp hpc_ne
    have hfc_inj : Function.Injective (fun x : c ↦ f x.1) := hf.comp Subtype.val_injective
    refine ⟨q, hq_ne, hpc_nodup.map hfc_inj, ?_, ?_, ?_⟩
    · intro i; rw [mem_pathNodes_iff, List.mem_map]
      exact ⟨fun ⟨x, _, hxi⟩ ↦ ⟨x.1, x.2, hxi⟩, fun ⟨v, hv, hvi⟩ ↦
        ⟨⟨v, hv⟩, List.mem_toFinset.mp (hpc_univ.symm ▸ Finset.mem_univ _), hvi⟩⟩
    · intro u v hu hv
      have h1 : H.Adj u v ↔ c.toSimpleGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ := Iff.rfl
      rw [h1, hpc_adj ⟨u, hu⟩ ⟨v, hv⟩, ← infix_two_map_iff hfc_inj ⟨u, hu⟩ ⟨v, hv⟩ pc,
        ← infix_two_map_iff hfc_inj ⟨v, hv⟩ ⟨u, hu⟩ pc]
    · intro v hv
      rw [← hcdeg_eq ⟨v, hv⟩, ← SimpleGraph.card_neighborFinset_eq_degree]
      have hfilt : c.toSimpleGraph.neighborFinset ⟨v, hv⟩ =
          Finset.univ.filter (fun w : c ↦ [⟨v, hv⟩, w] <:+: pc ∨ [w, ⟨v, hv⟩] <:+: pc) := by
        ext w; rw [c.toSimpleGraph.mem_neighborFinset, Finset.mem_filter]; simp [hpc_adj]
      have hvm : (⟨v, hv⟩ : c) ∈ pc := List.mem_toFinset.mp (hpc_univ.symm ▸ Finset.mem_univ _)
      rw [hfilt, card_neighborFinset_of_adj_iff_infix pc hpc_ne hpc_nodup ⟨v, hv⟩ hvm]
      have hhead : (⟨v, hv⟩ = pc.head hpc_ne) ↔ (f v = q.head hq_ne) := by
        cases pc with
        | nil => exact absurd rfl hpc_ne
        | cons a t => simp [q, hf.eq_iff, Subtype.ext_iff]
      have hlast : (⟨v, hv⟩ = pc.getLast hpc_ne) ↔ (f v = q.getLast hq_ne) := by
        have h1 : q.getLast hq_ne = f (pc.getLast hpc_ne).1 := by simp only [q, List.getLast_map]
        rw [h1, hf.eq_iff, Subtype.ext_iff]
      simp [hhead, hlast]
  choose compPath hcomp_ne hcomp_nodup hcomp_nodes hcomp_adj hcomp_deg using hcomp_list
  exact ⟨compPath, fun c ↦
    ⟨hcomp_ne c, hcomp_nodup c, hcomp_nodes c, hcomp_adj c, hcomp_deg c⟩⟩

private lemma nat_covBy_iff (a b : ℕ) : a ⋖ b ↔ a + 1 = b := by
  rw [covBy_iff_lt_and_eq_or_eq]
  exact ⟨fun ⟨_, hc⟩ ↦ by
    by_contra h; rcases hc (a + 1) (by omega) (by omega) with h1 | h2 <;> omega,
    fun h ↦ ⟨by omega, fun c h1 h2 ↦ by omega⟩⟩

private lemma idxOf_adjacent_of_infix {α : Type*} [DecidableEq α] {q : List α} (hq : q.Nodup)
    {a b : α} (hinf : [a, b] <:+: q) : q.idxOf a + 1 = q.idxOf b := by
  induction q with
  | nil => rcases hinf with ⟨l, r, h⟩; simp at h
  | cons x xs ih =>
    rw [List.infix_cons_iff] at hinf; rcases hinf with hpre | hinf'
    · cases xs with
      | nil => rcases hpre with ⟨r, h⟩; simp at h
      | cons y ys =>
        simp only [List.cons_prefix_cons, List.nil_prefix, and_true] at hpre
        rcases hpre with ⟨rfl, rfl⟩
        have hab : a ≠ b := fun h ↦ by
          subst h; exact (List.nodup_cons.mp hq).1 List.mem_cons_self
        rw [List.idxOf_cons_self, List.idxOf_cons_ne (b :: ys) hab, List.idxOf_cons_self]
    · have hxa : x ≠ a := fun h ↦
        (List.nodup_cons.mp hq).1 (h ▸ hinf'.subset List.mem_cons_self)
      have hxb : x ≠ b := fun h ↦
        (List.nodup_cons.mp hq).1 (h ▸ hinf'.subset (List.mem_cons_of_mem _ List.mem_cons_self))
      rw [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxb]
      have hrec := ih hq.of_cons hinf'; omega

private lemma mem_pathEdges_component_adj {V : Type*} {H : SimpleGraph V}
    {f : V → ι} {c : H.ConnectedComponent} {q : List ι}
    (hnodes : ∀ i, i ∈ pathNodes q ↔ ∃ v ∈ c.supp, f v = i)
    (hadj : ∀ u v, u ∈ c.supp → v ∈ c.supp → (H.Adj u v ↔ [f u, f v] <:+: q ∨ [f v, f u] <:+: q))
    {e : Sym2 (Option ι)} (he : e ∈ pathEdges q) :
    ∃ u ∈ c.supp, ∃ v ∈ c.supp, H.Adj u v ∧ e = s(some (f u), some (f v)) := by
  induction e using Sym2.ind with | _ a' b' =>
  rcases mem_pathEdges_endpoints he with ⟨a, _, b, _, hxy⟩
  have hab_edge : s(some a, some b) ∈ pathEdges q := hxy ▸ he
  have ⟨ha, hb⟩ := mem_of_mem_pathEdges_some hab_edge
  rcases (hnodes a).mp (mem_pathNodes_iff.mpr ha) with ⟨x, hx, rfl⟩
  rcases (hnodes b).mp (mem_pathNodes_iff.mpr hb) with ⟨y, hy, rfl⟩
  exact ⟨x, hx, y, hy, (hadj x y hx hy).mpr (mem_pathEdges_iff_infix.mp hab_edge), hxy⟩

private lemma isAcyclic_subpathGraph [Fintype ι] {μ : ι → ℝ} {f Q : ℝ} {m : ℕ}
    {π : Finset (List ι)} (hπ : IsPathPartition μ f Q Finset.univ m π)
    {S : Finset ι} {E_S : Finset (Sym2 (Option ι))} (hES : E_S ⊆ edgeSetOf S) :
    ({ Adj := fun u v : {i : ι // i ∈ S} ↦ u.1 ≠ v.1 ∧ s(some u.1, some v.1) ∈ E_S ∧
          partitionEdgeFlow π s(some u.1, some v.1) = 1
       symm := ⟨fun _ _ ⟨hne, hm, hf⟩ ↦ ⟨hne.symm, Sym2.eq_swap ▸ hm, Sym2.eq_swap ▸ hf⟩⟩
       loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } :
        SimpleGraph {i : ι // i ∈ S}).IsAcyclic := by
  classical
  have hex_route : ∀ i : ι, ∃ p ∈ π, i ∈ pathNodes p := fun i ↦ (hπ.2.2.2 i).mp (Finset.mem_univ i)
  let routeOf (i : ι) := Classical.choose (hex_route i)
  have hroute_mem (i : ι) : routeOf i ∈ π := (Classical.choose_spec (hex_route i)).1
  have hroute_node (i : ι) : i ∈ pathNodes (routeOf i) := (Classical.choose_spec (hex_route i)).2
  have hroute_eq : ∀ {i : ι} {p : List ι}, p ∈ π → i ∈ pathNodes p → p = routeOf i := by
    intro i p hp hip; by_contra hne
    exact Finset.disjoint_left.mp (hπ.2.2.1 hp (hroute_mem i) hne) hip (hroute_node i)
  let eπ := π.equivFin; let C := Fintype.card ι + 2
  let idx (v : {i : ι // i ∈ S}) :=
    (eπ ⟨routeOf v.1, hroute_mem v.1⟩).val * C + (routeOf v.1).idxOf v.1
  have hidx_lt (v : {i : ι // i ∈ S}) : (routeOf v.1).idxOf v.1 < C := by
    have hlt := List.idxOf_lt_length_of_mem (mem_pathNodes_iff.mp (hroute_node v.1))
    have hlen : (routeOf v.1).length ≤ Fintype.card ι := by
      rw [← pathNodes_card_eq_length (hπ.2.1 _ (hroute_mem v.1)).2.1]; exact Finset.card_le_univ _
    omega
  have hidx_inj : Function.Injective idx := fun u v heq ↦ by
    have hu := hidx_lt u; have hv := hidx_lt v
    have hdiv1 : (eπ ⟨routeOf u.1, hroute_mem u.1⟩).val =
        (eπ ⟨routeOf v.1, hroute_mem v.1⟩).val := by dsimp only [idx] at heq; nlinarith
    have hdiv2 : (routeOf u.1).idxOf u.1 = (routeOf v.1).idxOf v.1 := by
      dsimp only [idx] at heq; rw [hdiv1] at heq; omega
    have hr : routeOf u.1 = routeOf v.1 := congrArg Subtype.val (eπ.injective (Fin.ext hdiv1))
    have hg1 := List.getElem_idxOf
      (List.idxOf_lt_length_of_mem (mem_pathNodes_iff.mp (hroute_node u.1)))
    have hg2 := List.getElem_idxOf
      (List.idxOf_lt_length_of_mem (hr ▸ mem_pathNodes_iff.mp (hroute_node v.1)))
    simp only [show (routeOf u.1).idxOf u.1 = (routeOf u.1).idxOf v.1 by rw [hdiv2, hr]] at hg1
    exact Subtype.ext (hg1.symm.trans hg2)
  refine (SimpleGraph.isAcyclic_hasse_of_linearOrder ℕ).comap ⟨idx, ?_⟩ hidx_inj
  intro u v ⟨_, he_mem, hflow⟩
  obtain ⟨p, hp, hep⟩ := (partitionEdgeFlow_edgeSetOf_eq_one_iff hπ (hES he_mem)).mp hflow
  have ⟨hu_mem, hv_mem⟩ := mem_of_mem_pathEdges_some hep
  have hpu : p = routeOf u.1 := hroute_eq hp (mem_pathNodes_iff.mpr hu_mem)
  have hpv : p = routeOf v.1 := hroute_eq hp (mem_pathNodes_iff.mpr hv_mem)
  have hidx_u : idx u = (eπ ⟨routeOf v.1, hroute_mem v.1⟩).val * C + p.idxOf u.1 := by
    dsimp only [idx]; rw [show (⟨routeOf u.1, hroute_mem u.1⟩ : π) = ⟨routeOf v.1, hroute_mem v.1⟩
      from Subtype.ext (hpu.symm.trans hpv), hpu]
  have hidx_v : idx v = (eπ ⟨routeOf v.1, hroute_mem v.1⟩).val * C + p.idxOf v.1 := by
    dsimp only [idx]; rw [hpv]
  rw [SimpleGraph.hasse_adj, nat_covBy_iff, nat_covBy_iff, hidx_u, hidx_v]
  rcases mem_pathEdges_iff_infix.mp hep with hinf | hinf <;>
    [left; right] <;> have := idxOf_adjacent_of_infix (hπ.2.1 p hp).2.1 hinf <;> omega

/-- Given a feasible path partition `π` of `Finset.univ`, a customer subset `S`, and an edge
subset `E_S ⊆ edgeSetOf S`, the subgraph `(S, {e ∈ E_S | partitionEdgeFlow π e = 1})`
decomposes into `k` connected components, each forming a feasible subpath `q ∈ σ` of some route
in `π` with `pathEdges q ⊆ E_S`, and the total `partitionEdgeFlow π` on `E_S` equals
`S.card - k`. -/
theorem exists_subpath_partition_of_edgeSubset [Fintype ι] {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {f Q : ℝ} {m : ℕ} {π : Finset (List ι)} (hπ : IsPathPartition μ f Q Finset.univ m π)
    {S : Finset ι} {E_S : Finset (Sym2 (Option ι))} (hES : E_S ⊆ edgeSetOf S) :
    ∃ k : ℕ, ∃ σ : Finset (List ι),
      IsPathPartition μ f Q S k σ ∧
      (∀ q ∈ σ, ∃ p ∈ π, (q <:+: p ∨ q.reverse <:+: p) ∧ pathEdges q ⊆ E_S) ∧
      ∑ e ∈ E_S, partitionEdgeFlow π e = (S.card : ℝ) - (k : ℝ) := by
  classical
  let V := {i : ι // i ∈ S}
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ u.1 ≠ v.1 ∧ s(some u.1, some v.1) ∈ E_S ∧
        partitionEdgeFlow π s(some u.1, some v.1) = 1
      symm := ⟨fun _ _ ⟨hne, hm, hf⟩ ↦ ⟨hne.symm, Sym2.eq_swap ▸ hm, Sym2.eq_swap ▸ hf⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hH_acyc : H.IsAcyclic := isAcyclic_subpathGraph hπ hES
  have hH_deg : ∀ v : V, H.degree v ≤ 2 := fun v ↦ by
    have hinj : Function.Injective (fun w : V ↦ s(some v.1, some w.1)) := fun w₁ w₂ h ↦ by
      rw [Sym2.eq_iff] at h; rcases h with ⟨_, hw⟩ | ⟨hvw, hw⟩
      · exact Subtype.ext (Option.some.inj hw)
      · exact Subtype.ext ((Option.some.inj hw).trans (Option.some.inj hvw))
    have hsum1 : ((H.degree v : ℕ) : ℝ) =
        ∑ e ∈ (H.neighborFinset v).image (fun w : V ↦ s(some v.1, some w.1)),
          partitionEdgeFlow π e := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.sum_image (fun x _ y _ h ↦ hinj h),
        Finset.sum_congr rfl (fun w hw ↦ ((H.mem_neighborFinset v w).mp hw).2.2),
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have htot := sum_incidentEdges_partitionEdgeFlow hπ v.1
    simp only [Finset.mem_univ, ↓reduceIte] at htot
    exact_mod_cast (show ((H.degree v : ℕ) : ℝ) ≤ 2 from hsum1 ▸ htot ▸
      Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ by
        rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
        exact mem_incidentEdges_iff.mpr
          ⟨by simp [Sym2.mk_isDiag_iff, ((H.mem_neighborFinset v w).mp hw).1],
            Sym2.mem_mk_left _ _⟩)
        (fun e _ _ ↦ partitionEdgeFlow_nonneg π e))
  obtain ⟨compPath, hcomp_prop⟩ := exists_component_paths_of_isAcyclic_degree_le_two H hH_acyc
    hH_deg Subtype.val Subtype.val_injective
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  let σ := Finset.univ.image compPath; let k := Fintype.card H.ConnectedComponent
  have hcomp_inj : Function.Injective compPath := fun c₁ c₂ heq ↦ by
    obtain ⟨v, hv⟩ := c₁.nonempty_supp
    have h1 : v.1 ∈ pathNodes (compPath c₁) := ((hcomp_prop c₁).2.2.1 v.1).mpr ⟨v, hv, rfl⟩
    rcases ((hcomp_prop c₂).2.2.1 v.1).mp (heq ▸ h1) with ⟨v', hv', hv'_eq⟩
    exact SimpleGraph.ConnectedComponent.eq_of_common_vertex hv (Subtype.ext hv'_eq ▸ hv')
  have hcomp_inf : ∀ c : H.ConnectedComponent,
      ∃ p ∈ π, (compPath c <:+: p ∨ (compPath c).reverse <:+: p) ∧
        pathEdges (compPath c) ⊆ E_S := fun c ↦ by
    have hce : ∀ e ∈ pathEdges (compPath c), e ∈ E_S ∧ partitionEdgeFlow π e = 1 := fun e he ↦ by
      rcases mem_pathEdges_component_adj (hcomp_prop c).2.2.1 (hcomp_prop c).2.2.2.1 he with
        ⟨_, _, _, _, hadj, rfl⟩
      exact ⟨hadj.2.1, hadj.2.2⟩
    have hsub : pathEdges (compPath c) ⊆ E_S := fun e he ↦ (hce e he).1
    rcases hcomp_prop c with ⟨hne, hnodup, _, _, _⟩
    by_cases hlen1 : (compPath c).length = 1
    · rcases List.length_eq_one_iff.mp hlen1 with ⟨a, ha⟩
      rcases (hπ.2.2.2 a).mp (Finset.mem_univ a) with ⟨p, hp, hap⟩
      exact ⟨p, hp,
        Or.inl (ha ▸ (List.singleton_infix_iff a p).mpr (mem_pathNodes_iff.mp hap)), hsub⟩
    · obtain ⟨p, hp, hinf⟩ := exists_infix_of_forall_mem_pathEdges hπ
        (by have := List.length_pos_iff.mpr hne; omega) hnodup fun e he ↦
        (partitionEdgeFlow_edgeSetOf_eq_one_iff hπ (hES (hsub he))).mp (hce e he).2
      exact ⟨p, hp, hinf, hsub⟩
  refine ⟨k, σ, ⟨Finset.card_image_of_injective Finset.univ hcomp_inj, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro q hq; rcases Finset.mem_image.mp hq with ⟨c, _, rfl⟩
    rcases hcomp_inf c with ⟨p, hp, h1 | h2, _⟩
    · exact isFeasiblePath_of_infix hμ (hcomp_prop c).1 h1 (hπ.2.1 p hp)
    · simpa using isFeasiblePath_reverse
        (isFeasiblePath_of_infix hμ (by simpa using (hcomp_prop c).1) h2 (hπ.2.1 p hp))
  · intro q₁ hq₁ q₂ hq₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hq₁ hq₂
    rcases hq₁ with ⟨c₁, _, rfl⟩; rcases hq₂ with ⟨c₂, _, rfl⟩
    rw [Finset.disjoint_left]; intro i hi₁ hi₂
    rcases ((hcomp_prop c₁).2.2.1 i).mp hi₁ with ⟨v₁, hv₁, hv₁_eq⟩
    rcases ((hcomp_prop c₂).2.2.1 i).mp hi₂ with ⟨v₂, hv₂, hv₂_eq⟩
    exact Set.disjoint_left.mp (H.pairwise_disjoint_supp_connectedComponent
      (fun h ↦ hne (congrArg compPath h))) hv₁ (Subtype.ext (hv₂_eq.trans hv₁_eq.symm) ▸ hv₂)
  · intro i; exact ⟨fun hi ↦ ⟨compPath (H.connectedComponentMk ⟨i, hi⟩),
      Finset.mem_image_of_mem _ (Finset.mem_univ _),
      ((hcomp_prop _).2.2.1 i).mpr ⟨⟨i, hi⟩, rfl, rfl⟩⟩,
      fun ⟨q, hq, hiq⟩ ↦ by
        rcases Finset.mem_image.mp hq with ⟨c, _, rfl⟩
        rcases ((hcomp_prop c).2.2.1 i).mp hiq with ⟨v, _, rfl⟩; exact v.2⟩
  · intro q hq; rcases Finset.mem_image.mp hq with ⟨c, _, rfl⟩; exact hcomp_inf c
  · let E₁ := E_S.filter (fun e ↦ partitionEdgeFlow π e = 1)
    have hcard_bij : H.edgeFinset.card = E₁.card := by
      refine Finset.card_bij (fun e _ ↦ e.map (fun v : V ↦ some v.1))
        (fun e he ↦ by
          rw [SimpleGraph.mem_edgeFinset] at he
          induction e using Sym2.ind with | _ u v =>
            change H.Adj u v at he; exact Finset.mem_filter.mpr ⟨he.2.1, he.2.2⟩)
        (fun _ _ _ _ heq ↦ Sym2.map.injective (fun _ _ h ↦ Subtype.ext (Option.some.inj h)) heq)
        fun e he ↦ by
          rw [Finset.mem_filter] at he
          rcases mem_edgeSetOf_iff.mp (hES he.1) with ⟨i, hi, j, hj, hij, rfl⟩
          exact ⟨s(⟨i, hi⟩, ⟨j, hj⟩), H.mem_edgeFinset.mpr ⟨hij, he.1, he.2⟩, rfl⟩
    have hncard := hH_acyc.ncard_edgeSet_add_card_connectedComponent
    rw [Nat.card_eq_fintype_card (α := V), Fintype.card_coe, Nat.card_eq_fintype_card,
      ← H.coe_edgeFinset, Set.ncard_coe_finset, hcard_bij] at hncard
    rw [sum_filter_eq_card_of_zero_or_one E_S (partitionEdgeFlow π)
      (fun e he ↦ partitionEdgeFlow_edgeSetOf_zero_or_one hπ (hES he)),
      show E₁.card = S.card - k by omega, Nat.cast_sub (by omega : k ≤ S.card)]

private lemma sum_incidentEdges_eq_depot_add_neighbors [Fintype ι] [DecidableEq ι]
    (x : Sym2 (Option ι) → ℝ) (i : ι) :
    ∑ e ∈ incidentEdges (some i), x e =
      x s(none, some i) + ∑ j ∈ Finset.univ.erase i, x s(some i, some j) := by
  have hinj : ∀ j₁ ∈ Finset.univ.erase i, ∀ j₂ ∈ Finset.univ.erase i,
      s(some i, some j₁) = s(some i, some j₂) → j₁ = j₂ := fun j₁ hj₁ j₂ _ heq ↦ by
    rw [Sym2.eq_iff] at heq; rcases heq with ⟨_, h⟩ | ⟨_, h⟩
    · exact Option.some.inj h
    · exact absurd (Option.some.inj h) (Finset.mem_erase.mp hj₁).1
  let nbrEdges := (Finset.univ.erase i).image (fun j ↦ s(some i, some j))
  have hpart : incidentEdges (some i) = insert s(none, some i) nbrEdges := by
    ext e; rw [mem_incidentEdges_iff, Finset.mem_insert, Finset.mem_image]
    refine ⟨fun ⟨hdiag, hmem⟩ ↦ ?_, ?_⟩
    · induction e using Sym2.ind with | _ u v =>
      rw [Sym2.mem_iff] at hmem; rcases hmem with rfl | rfl
      · cases v with
        | none => left; rw [Sym2.eq_swap]
        | some j => exact Or.inr ⟨j, Finset.mem_erase.mpr
            ⟨fun h ↦ hdiag (by subst h; simp [Sym2.mk_isDiag_iff]), Finset.mem_univ j⟩, rfl⟩
      · cases u with
        | none => left; rfl
        | some j => exact Or.inr ⟨j, Finset.mem_erase.mpr
            ⟨fun h ↦ hdiag (by subst h; simp [Sym2.mk_isDiag_iff]), Finset.mem_univ j⟩,
            Sym2.eq_swap⟩
    · rintro (rfl | ⟨j, hj, rfl⟩)
      · exact ⟨by simp [Sym2.mk_isDiag_iff], Sym2.mem_mk_right _ _⟩
      · exact ⟨by simp [Sym2.mk_isDiag_iff, (Finset.mem_erase.mp hj).1.symm], Sym2.mem_mk_left _ _⟩
  rw [hpart, Finset.sum_insert (fun hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩; exact ne_depot_of_some_some i j i hj),
    Finset.sum_image hinj]

private lemma two_mul_sum_edgeSetOf_add_sum_depot [Fintype ι] (x : Sym2 (Option ι) → ℝ)
    (hflow : ∀ i : ι, ∑ e ∈ incidentEdges (some i), x e = 2) :
    2 * (∑ e ∈ edgeSetOf (Finset.univ : Finset ι), x e) +
      (∑ e ∈ depotIncidentEdges ι, x e) = 2 * (Fintype.card ι : ℝ) := by
  classical
  have htot : ∑ i : ι, ∑ e ∈ incidentEdges (some i), x e = 2 * (Fintype.card ι : ℝ) := by
    simp [hflow, mul_comm]
  rw [Finset.sum_congr rfl (fun i _ ↦ sum_incidentEdges_eq_depot_add_neighbors x i),
    Finset.sum_add_distrib] at htot
  have hdepot : ∑ i : ι, x s(none, some i) = ∑ e ∈ depotIncidentEdges ι, x e := by
    rw [depotIncidentEdges_def]; refine (Finset.sum_image (fun a _ b _ h ↦ ?_)).symm
    rw [Sym2.eq_iff] at h; rcases h with ⟨_, hab⟩ | ⟨h, _⟩
    · exact Option.some.inj hab
    · simp at h
  have hoff : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, x s(some i, some j) =
      ∑ p ∈ (Finset.univ : Finset ι).offDiag, x s(some p.1, some p.2) := by
    simp_rw [fun i : ι ↦ show ∑ j ∈ Finset.univ.erase i, x s(some i, some j) =
      ∑ j : ι, if j ≠ i then x s(some i, some j) else 0 from by
      rw [← Finset.sum_filter, Finset.filter_ne'], ← Finset.sum_product', ← Finset.sum_filter]
    exact Finset.sum_congr (by ext ⟨i, j⟩; simp [Finset.mem_offDiag, ne_comm]) fun _ _ ↦ rfl
  have hdouble : ∑ p ∈ (Finset.univ : Finset ι).offDiag, x s(some p.1, some p.2) =
      2 * (∑ e ∈ edgeSetOf (Finset.univ : Finset ι), x e) := by
    have hmap : ∀ p ∈ (Finset.univ : Finset ι).offDiag,
        s(some p.1, some p.2) ∈ edgeSetOf (Finset.univ : Finset ι) := fun p hp ↦
      mem_edgeSetOf_iff.mpr ⟨p.1, Finset.mem_univ _, p.2, Finset.mem_univ _,
        (Finset.mem_offDiag.mp hp).2.2, rfl⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap (fun p ↦ x s(some p.1, some p.2)),
      Finset.sum_congr rfl (fun e he ↦ ?_), Finset.mul_sum]
    rcases mem_edgeSetOf_iff.mp he with ⟨a, _, b, _, hab_ne, rfl⟩
    have hset : (Finset.univ : Finset ι).offDiag.filter
          (fun p ↦ s(some p.1, some p.2) = s(some a, some b)) = {(a, b), (b, a)} := by
      ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff, Option.some.injEq]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ h.elim (fun ⟨rfl, rfl⟩ ↦ ⟨hab_ne, Or.inl ⟨rfl, rfl⟩⟩)
        (fun ⟨rfl, rfl⟩ ↦ ⟨hab_ne.symm, Or.inr ⟨rfl, rfl⟩⟩)⟩
    rw [hset, Finset.sum_pair (fun h ↦ hab_ne (congrArg Prod.fst h)), Sym2.eq_swap, two_mul]
  rw [hdepot, hoff, hdouble] at htot; linarith

private lemma customerGraph_isAcyclic [Fintype ι] {μ : ι → ℝ} (hμ : ∀ i, 0 < μ i)
    {f Q : ℝ} (hfQ : 0 < f * Q) {x : Sym2 (Option ι) → ℝ}
    (hcap : ∀ S : Finset ι,
      ∑ e ∈ edgeSetOf S, x e ≤ (S.card : ℝ) - (Nat.ceil ((∑ i ∈ S, μ i) / (f * Q)) : ℝ))
    (hxcust : ∀ e ∈ edgeSetOf (Finset.univ : Finset ι), x e = 0 ∨ x e = 1) :
    ({ Adj := fun i j : ι ↦ i ≠ j ∧ x s(some i, some j) = 1
       symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, Sym2.eq_swap ▸ h⟩⟩
       loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } : SimpleGraph ι).IsAcyclic := by
  classical
  intro v c hc
  let S : Finset ι := c.support.toFinset
  have hS_ne : S.Nonempty := ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
  have hS_card : S.card = c.length := by
    have hsup_eq : c.support = v :: c.support.tail := (SimpleGraph.Walk.cons_tail_support c).symm
    have hlen_pos : 0 < c.support.tail.length := by
      have := hc.three_le_length; rw [List.length_tail, c.length_support]; omega
    have hv_tail : v ∈ c.support.tail := by
      cases htail : c.support.tail with
      | nil => simp [htail] at hlen_pos
      | cons y ys =>
        have hlast_opt : c.support.tail.getLast? = some v := by
          have h0 : c.support.getLast? = some v := by
            rw [List.getLast?_eq_some_getLast (SimpleGraph.Walk.support_ne_nil c),
              c.getLast_support]
          rw [hsup_eq, htail, List.getLast?_cons_cons] at h0; rw [htail]; exact h0
        rcases List.getLast?_eq_some_iff.mp hlast_opt with ⟨_, hlast_eq⟩
        rw [← htail, hlast_eq]; simp
    have hfin : S = c.support.tail.toFinset := by
      ext u; simp only [S, List.mem_toFinset]; rw [hsup_eq, List.mem_cons]
      exact ⟨fun h ↦ h.elim (fun h' ↦ h' ▸ hv_tail) id, Or.inr⟩
    rw [hfin, List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, c.length_support]
    omega
  let E_c : Finset (Sym2 (Option ι)) := (c.edges.map (Sym2.map some)).toFinset
  have hEc_val : ∀ e ∈ E_c, x e = 1 := fun e he ↦ by
    rw [List.mem_toFinset, List.mem_map] at he; rcases he with ⟨e', he', rfl⟩
    induction e' using Sym2.ind with | _ a b => exact (c.adj_of_mem_edges he').2
  have hEc_sub : E_c ⊆ edgeSetOf S := fun e he ↦ by
    rw [List.mem_toFinset, List.mem_map] at he; rcases he with ⟨e', he', rfl⟩
    induction e' using Sym2.ind with | _ a b =>
      exact mem_edgeSetOf_iff.mpr ⟨a, List.mem_toFinset.mpr (c.fst_mem_support_of_mem_edges he'),
        b, List.mem_toFinset.mpr (c.snd_mem_support_of_mem_edges he'),
        (c.adj_of_mem_edges he').1, rfl⟩
  have hsum_ge : (S.card : ℝ) ≤ ∑ e ∈ edgeSetOf S, x e := calc
    (S.card : ℝ) = (E_c.card : ℝ) := by rw [hS_card, List.toFinset_card_of_nodup
      (hc.isTrail.edges_nodup.map (Sym2.map.injective (fun _ _ ↦ Option.some.inj))),
      List.length_map, c.length_edges]
    _ = ∑ e ∈ E_c, x e := by
      rw [Finset.sum_congr rfl hEc_val, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ e ∈ edgeSetOf S, x e := Finset.sum_le_sum_of_subset_of_nonneg hEc_sub fun e he _ ↦ by
      rcases hxcust e (edgeSetOf_mono (Finset.subset_univ S) he) with h0 | h1 <;> linarith
  have hcapS := hcap S
  have hceil_r : (1 : ℝ) ≤ (Nat.ceil ((∑ i ∈ S, μ i) / (f * Q)) : ℝ) := by
    exact_mod_cast Nat.ceil_pos.mpr (div_pos (Finset.sum_pos (fun i _ ↦ hμ i) hS_ne) hfQ)
  linarith

private lemma unique_fleet_of_isFirstStageFeasible {M : Finset ℕ} {z : ℕ → ℝ}
    (hzsum : ∑ m ∈ M, z m = 1) (hzval : ∀ m ∈ M, z m = 0 ∨ z m = 1) :
    ∃ m ∈ M, z m = 1 ∧ ∀ k ∈ M, k ≠ m → z k = 0 := by
  classical
  have hz_nonneg : ∀ k ∈ M, 0 ≤ z k := fun k hk ↦ by rcases hzval k hk with h | h <;> linarith
  have hex_m : ∃ m ∈ M, z m = 1 := by
    by_contra hno; push Not at hno
    rw [Finset.sum_eq_zero (fun k hk ↦ (hzval k hk).resolve_right (hno k hk))] at hzsum
    norm_num at hzsum
  rcases hex_m with ⟨m, hm, hzm⟩
  refine ⟨m, hm, hzm, fun k hk hne ↦ ?_⟩
  rcases hzval k hk with h0 | h1
  · exact h0
  · have hsub : ({m, k} : Finset ℕ) ⊆ M := fun t ht ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ ↦ hz_nonneg j hj)
    rw [Finset.sum_pair hne.symm, hzm, h1] at hle; linarith

private lemma eq_partitionEdgeFlow_of_components [Fintype ι] [DecidableEq ι]
    {μ : ι → ℝ} {f Q : ℝ} {x : Sym2 (Option ι) → ℝ}
    (hxcust : ∀ e ∈ edgeSetOf (Finset.univ : Finset ι), x e = 0 ∨ x e = 1)
    (hxdiag : ∀ e : Sym2 (Option ι), e.IsDiag → x e = 0)
    (G : SimpleGraph ι) [DecidableRel G.Adj] [Fintype G.ConnectedComponent]
    (hG_adj : ∀ i j, G.Adj i j ↔ i ≠ j ∧ x s(some i, some j) = 1)
    (hdeg_eq : ∀ i : ι, x s(none, some i) + (G.degree i : ℝ) = 2)
    (compPath : G.ConnectedComponent → List ι)
    (hcomp_prop : ∀ c, ∃ hne : compPath c ≠ [], (compPath c).Nodup ∧
      (∀ i, i ∈ pathNodes (compPath c) ↔ ∃ v ∈ c.supp, id v = i) ∧
      (∀ u v, u ∈ c.supp → v ∈ c.supp →
        (G.Adj u v ↔ [id u, id v] <:+: compPath c ∨ [id v, id u] <:+: compPath c)) ∧
      (∀ v, v ∈ c.supp → G.degree v =
        2 - (if id v = (compPath c).head hne then 1 else 0) -
          (if id v = (compPath c).getLast hne then 1 else 0)))
    {π : Finset (List ι)} (hπ_def : π = Finset.univ.image compPath)
    (hpart_temp : IsPathPartition μ f Q Finset.univ π.card π) :
    ∀ e : Sym2 (Option ι), x e = partitionEdgeFlow π e := by
  have hflow_depot : ∀ i : ι, x s(none, some i) = partitionEdgeFlow π s(none, some i) := fun i ↦ by
    let c := G.connectedComponentMk i
    rw [partitionEdgeFlow_def, Finset.sum_eq_single (compPath c) (fun p hp hne ↦ by
      rw [hπ_def, Finset.mem_image] at hp; rcases hp with ⟨c', _, rfl⟩
      exact routeEdgeFlow_eq_zero_of_notMem (fun hm ↦ by
        rcases ((hcomp_prop c').2.2.1 i).mp (mem_pathNodes_iff.mpr hm) with ⟨w, hw, rfl⟩
        exact Set.disjoint_left.mp (G.pairwise_disjoint_supp_connectedComponent
          (fun h ↦ hne (congrArg compPath h))) hw rfl) (Sym2.mem_mk_right _ _))
      (fun h ↦ absurd (hπ_def ▸ Finset.mem_image_of_mem _ (Finset.mem_univ c)) h)]
    rcases hcomp_prop c with ⟨hne, _, _, _, hdegc⟩
    have hdi := hdegc i rfl
    change G.degree i = 2 - (if i = (compPath c).head hne then 1 else 0) -
      (if i = (compPath c).getLast hne then 1 else 0) at hdi
    have h2 : (G.degree i : ℝ) = 2 - (if i = (compPath c).head hne then (1 : ℝ) else 0) -
        (if i = (compPath c).getLast hne then 1 else 0) := by
      rw [hdi, Nat.cast_sub (by split_ifs <;> omega), Nat.cast_sub (by split_ifs <;> omega)]
      split_ifs <;> norm_num
    rw [routeEdgeFlow_eq_of_ne_nil hne]
    simp only [not_mem_pathEdges_depot, ↓reduceIte, add_zero,
      show s(none, some i) = s(none, some ((compPath c).head hne)) ↔
        i = (compPath c).head hne by rw [Sym2.eq_iff]; simp,
      show s(none, some i) = s(none, some ((compPath c).getLast hne)) ↔
        i = (compPath c).getLast hne by rw [Sym2.eq_iff]; simp]
    linarith [hdeg_eq i]
  intro e; by_cases hdiag : e.IsDiag
  · rw [hxdiag e hdiag, partitionEdgeFlow_def]
    refine (Finset.sum_eq_zero fun p hp ↦ ?_).symm
    rw [hπ_def, Finset.mem_image] at hp; rcases hp with ⟨c, _, rfl⟩
    exact routeEdgeFlow_eq_zero_of_isDiag (hcomp_prop c).2.1 hdiag
  · induction e using Sym2.ind with | _ u v => cases u with
    | none => cases v with | none => exact absurd rfl hdiag | some i => exact hflow_depot i
    | some i => cases v with
      | none => rw [Sym2.eq_swap]; exact hflow_depot i
      | some j =>
        have hij : i ≠ j := fun h ↦ hdiag (by subst h; simp [Sym2.mk_isDiag_iff])
        have he_edge : s(some i, some j) ∈ edgeSetOf (Finset.univ : Finset ι) :=
          mem_edgeSetOf_iff.mpr ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, hij, rfl⟩
        rcases hxcust _ he_edge with hx0 | hx1
        · rw [hx0]
          refine (partitionEdgeFlow_edgeSetOf_zero_or_one hpart_temp he_edge).elim
            Eq.symm fun h1 ↦ ?_
          obtain ⟨p, hp, hep⟩ := (partitionEdgeFlow_edgeSetOf_eq_one_iff hpart_temp he_edge).mp h1
          rw [hπ_def, Finset.mem_image] at hp; rcases hp with ⟨c, _, rfl⟩
          rcases mem_pathEdges_component_adj (hcomp_prop c).2.2.1 (hcomp_prop c).2.2.2.1 hep with
            ⟨w₁, _, w₂, _, hadj, heq⟩
          have h2 : x s(some w₁, some w₂) = 1 := ((hG_adj w₁ w₂).mp hadj).2
          have hx0' : x s(some w₁, some w₂) = 0 := by simpa only [id_eq] using heq ▸ hx0
          linarith
        · have hadj : G.Adj i j := (hG_adj i j).mpr ⟨hij, hx1⟩
          let c := G.connectedComponentMk i
          rw [hx1, (partitionEdgeFlow_edgeSetOf_eq_one_iff hpart_temp he_edge).mpr
            ⟨compPath c, hπ_def ▸ Finset.mem_image_of_mem _ (Finset.mem_univ c),
              mem_pathEdges_iff_infix.mpr
                (((hcomp_prop c).2.2.2.1 i j rfl (c.mem_supp_of_adj_mem_supp rfl hadj)).mp hadj)⟩]

/-- Exact converse to `isFirstStageFeasible_partitionEdgeFlow`: under strictly positive expected
demands `∀ i, 0 < μ i` and `0 < f * Q`, every feasible first-stage solution `(x, z)` determines
a selected fleet size `m ∈ M` with `z m = 1` and a feasible path partition `π` of `Finset.univ`
into `m` routes such that `x = partitionEdgeFlow π`. -/
theorem exists_isPathPartition_of_isFirstStageFeasible [Fintype ι] {μ : ι → ℝ}
    (hμ : ∀ i, 0 < μ i) {f Q : ℝ} (hfQ : 0 < f * Q) {M : Finset ℕ}
    {x : Sym2 (Option ι) → ℝ} {z : ℕ → ℝ} (hx : IsFirstStageFeasible μ f Q M x z) :
    ∃ m ∈ M, ∃ π : Finset (List ι),
      z m = 1 ∧ IsPathPartition μ f Q Finset.univ m π ∧ ∀ e, x e = partitionEdgeFlow π e := by
  classical
  rcases hx with ⟨hutil, hflow, hcap, hzsum, hxdep, hxcust, hzval, hxdiag, _⟩
  obtain ⟨m, hm, hzm, hz_other⟩ := unique_fleet_of_isFirstStageFeasible hzsum hzval
  have hdepot_sum : ∑ e ∈ depotIncidentEdges ι, x e = 2 * (m : ℝ) := by
    rw [hutil, Finset.sum_eq_single m (fun k hk hne ↦ by simp [hz_other k hk hne])
      (fun h ↦ absurd hm h), hzm, mul_one]
  let G : SimpleGraph ι :=
    { Adj := fun i j ↦ i ≠ j ∧ x s(some i, some j) = 1
      symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, Sym2.eq_swap ▸ h⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hdeg_eq : ∀ i : ι, x s(none, some i) + (G.degree i : ℝ) = 2 := fun i ↦ by
    have hsi := hflow i; rw [sum_incidentEdges_eq_depot_add_neighbors x i] at hsi
    have hfilt : G.neighborFinset i =
        (Finset.univ.erase i).filter (fun j ↦ x s(some i, some j) = 1) := by
      ext j; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_univ, and_true]; exact ⟨fun ⟨a, b⟩ ↦ ⟨a.symm, b⟩, fun ⟨a, b⟩ ↦ ⟨a.symm, b⟩⟩
    have hnbr : ∑ j ∈ Finset.univ.erase i, x s(some i, some j) = (G.degree i : ℝ) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hfilt]
      exact sum_filter_eq_card_of_zero_or_one (Finset.univ.erase i) (fun j ↦ x s(some i, some j))
        (fun j hj ↦ hxcust _ (mem_edgeSetOf_iff.mpr ⟨i, Finset.mem_univ _, j, Finset.mem_univ _,
          (Finset.mem_erase.mp hj).1.symm, rfl⟩))
    linarith
  have hG_deg : ∀ i : ι, G.degree i ≤ 2 := fun i ↦ by
    have h0 : 0 ≤ x s(none, some i) := by
      rcases hxdep _ (mem_depotIncidentEdges_iff.mpr ⟨i, rfl⟩) with h | h | h <;> linarith
    exact_mod_cast (show (G.degree i : ℝ) ≤ 2 by linarith [hdeg_eq i])
  obtain ⟨compPath, hcomp_prop⟩ := exists_component_paths_of_isAcyclic_degree_le_two G
    (customerGraph_isAcyclic hμ hfQ hcap hxcust) hG_deg id Function.injective_id
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  let π := Finset.univ.image compPath
  have hpart_aux : (∀ p ∈ π, IsFeasiblePath μ f Q p) ∧
      (Set.Pairwise (π : Set (List ι)) fun p₁ p₂ ↦ Disjoint (pathNodes p₁) (pathNodes p₂)) ∧
      (∀ i : ι, i ∈ (Finset.univ : Finset ι) ↔ ∃ p ∈ π, i ∈ pathNodes p) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp; rcases Finset.mem_image.mp hp with ⟨c, _, rfl⟩
      rcases hcomp_prop c with ⟨hne, hnodup, hnodes, hadj_iff, _⟩
      refine ⟨hne, hnodup, ?_⟩
      let S := pathNodes (compPath c)
      have hpe_one : ∀ e ∈ pathEdges (compPath c), x e = 1 := fun e he ↦ by
        rcases mem_pathEdges_component_adj hnodes hadj_iff he with ⟨_, _, _, _, hadj, rfl⟩
        exact hadj.2
      have hsum_pe : (S.card : ℝ) - 1 = ∑ e ∈ pathEdges (compPath c), x e := by
        rw [Finset.sum_congr rfl hpe_one, Finset.sum_const, nsmul_eq_mul, mul_one,
          card_pathEdges_of_nodup hnodup, pathNodes_card_eq_length hnodup,
          Nat.cast_sub (Nat.pos_of_ne_zero (List.length_pos_iff.mpr hne).ne'), Nat.cast_one]
      have hsum_le : (S.card : ℝ) - 1 ≤ ∑ e ∈ edgeSetOf S, x e :=
        hsum_pe ▸ Finset.sum_le_sum_of_subset_of_nonneg (pathEdges_subset_edgeSetOf hnodup)
          fun e he _ ↦ by
            rcases hxcust e (edgeSetOf_mono (Finset.subset_univ S) he) with h0 | h1 <;> linarith
      have hceil_nat : Nat.ceil ((∑ i ∈ S, μ i) / (f * Q)) ≤ 1 := by
        exact_mod_cast (show (Nat.ceil ((∑ i ∈ S, μ i) / (f * Q)) : ℝ) ≤ 1 by linarith [hcap S])
      exact (div_le_one hfQ).mp (by simpa using Nat.ceil_le.mp hceil_nat)
    · intro p₁ hp₁ p₂ hp₂ hne
      rw [Finset.mem_coe, Finset.mem_image] at hp₁ hp₂
      rcases hp₁ with ⟨c₁, _, rfl⟩; rcases hp₂ with ⟨c₂, _, rfl⟩
      rw [Finset.disjoint_left]; intro i hi₁ hi₂
      rcases ((hcomp_prop c₁).2.2.1 i).mp hi₁ with ⟨v₁, hv₁, hv₁_eq⟩
      rcases ((hcomp_prop c₂).2.2.1 i).mp hi₂ with ⟨v₂, hv₂, hv₂_eq⟩
      have hv12 : v₁ = v₂ := hv₁_eq.trans hv₂_eq.symm
      exact Set.disjoint_left.mp (G.pairwise_disjoint_supp_connectedComponent
        (fun h ↦ hne (congrArg compPath h))) hv₁ (hv12 ▸ hv₂)
    · intro i; exact ⟨fun _ ↦ ⟨compPath (G.connectedComponentMk i),
        Finset.mem_image.mpr ⟨G.connectedComponentMk i, Finset.mem_univ _, rfl⟩,
        ((hcomp_prop (G.connectedComponentMk i)).2.2.1 i).mpr ⟨i, rfl, rfl⟩⟩,
        fun _ ↦ Finset.mem_univ i⟩
  have hflow_eq := eq_partitionEdgeFlow_of_components hxcust hxdiag G (fun _ _ ↦ Iff.rfl) hdeg_eq
    compPath hcomp_prop rfl ⟨rfl, hpart_aux.1, hpart_aux.2.1, hpart_aux.2.2⟩
  have hcard_eq : π.card = m := by
    have hsum_pi : ∑ e ∈ depotIncidentEdges ι, partitionEdgeFlow π e = 2 * (π.card : ℝ) := by
      simp_rw [partitionEdgeFlow_def]; rw [Finset.sum_comm, Finset.sum_congr rfl (fun p hp ↦
        sum_depotIncidentEdges_routeEdgeFlow (hpart_aux.1 p hp).1), Finset.sum_const, nsmul_eq_mul]
      ring
    have hsum_x : ∑ e ∈ depotIncidentEdges ι, x e = 2 * (π.card : ℝ) := by
      rw [Finset.sum_congr rfl (fun e _ ↦ hflow_eq e), hsum_pi]
    exact_mod_cast (show (m : ℝ) = π.card by linarith [hdepot_sum, hsum_x]).symm
  exact ⟨m, hm, π, hzm, ⟨hcard_eq, hpart_aux.1, hpart_aux.2.1, hpart_aux.2.2⟩, hflow_eq⟩

/-- Every feasible path partition `π` of `Finset.univ` into `m ∈ M` routes induces a feasible
first-stage MIP solution `(partitionEdgeFlow π, partitionFleetIndicator m)` when expected
demands are non-negative and `0 < f * Q`. -/
theorem isFirstStageFeasible_partitionEdgeFlow [Fintype ι] {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {f Q : ℝ} (hfQ : 0 < f * Q) {M : Finset ℕ} {m : ℕ} (hm : m ∈ M)
    {π : Finset (List ι)} (hπ : IsPathPartition μ f Q Finset.univ m π) :
    IsFirstStageFeasible μ f Q M (partitionEdgeFlow π) (partitionFleetIndicator m) := by
  classical
  rw [isFirstStageFeasible_def]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp_rw [partitionEdgeFlow_def]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun p hp ↦
      sum_depotIncidentEdges_routeEdgeFlow (hπ.2.1 p hp).1), Finset.sum_const, nsmul_eq_mul, hπ.1,
      Finset.sum_eq_single m (fun k _ hne ↦ by simp [hne]) (fun h ↦ absurd hm h),
      partitionFleetIndicator_self, mul_one]; ring
  · intro i; simpa using sum_incidentEdges_partitionEdgeFlow hπ i
  · intro S; obtain ⟨k, σ, hσ, _, hsum⟩ :=
      exists_subpath_partition_of_edgeSubset hμ hπ (Finset.Subset.refl (edgeSetOf S))
    have hceil_r : (Nat.ceil ((∑ i ∈ S, μ i) / (f * Q)) : ℝ) ≤ (k : ℝ) := by
      exact_mod_cast Nat.ceil_le.mpr ((div_le_iff₀ hfQ).mpr (sum_demand_le_of_isPathPartition hσ))
    linarith
  · rw [Finset.sum_eq_single m (fun k _ hne ↦ partitionFleetIndicator_of_ne hne)
      (fun h ↦ absurd hm h), partitionFleetIndicator_self]
  · intro e he; rcases mem_depotIncidentEdges_iff.mp he with ⟨i, rfl⟩
    rcases (hπ.2.2.2 i).mp (Finset.mem_univ i) with ⟨p₀, hp₀, hip₀⟩
    rw [partitionEdgeFlow_def, Finset.sum_eq_single p₀ (fun p hp hne ↦
      routeEdgeFlow_eq_zero_of_notMem (fun hm' ↦ Finset.disjoint_left.mp
        (hπ.2.2.1 hp₀ hp hne.symm) hip₀ (mem_pathNodes_iff.mpr hm')) (Sym2.mem_mk_right _ _))
      (fun h ↦ absurd hp₀ h)]
    cases hp₀_eq : p₀ with
    | nil => exact absurd hp₀_eq (hπ.2.1 p₀ hp₀).1
    | cons a tail => cases tail with
      | nil =>
        by_cases h : s(none, some i) = s(none, some a) <;> simp [routeEdgeFlow_singleton a, h]
      | cons b rest =>
        have hne_last : a ≠ (b :: rest).getLast (List.cons_ne_nil b rest) := fun h ↦
          (List.nodup_cons.mp (hp₀_eq ▸ (hπ.2.1 p₀ hp₀).2.1)).1
            (h ▸ List.getLast_mem (List.cons_ne_nil b rest))
        rw [routeEdgeFlow_eq_of_ne_nil (List.cons_ne_nil a (b :: rest))]
        simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b rest),
          not_mem_pathEdges_depot, ↓reduceIte, add_zero]
        by_cases h1 : i = a
        · subst h1; simp [hne_last]
        · by_cases h2 : i = (b :: rest).getLast (List.cons_ne_nil b rest)
          · subst h2; simp [h1]
          · simp [h1, h2]
  · intro e he; exact partitionEdgeFlow_edgeSetOf_zero_or_one hπ he
  · intro k _; by_cases hkm : k = m
    · subst hkm; exact Or.inr (partitionFleetIndicator_self k)
    · exact Or.inl (partitionFleetIndicator_of_ne hkm)
  · intro e he; rw [partitionEdgeFlow_def]
    exact Finset.sum_eq_zero fun p hp ↦ routeEdgeFlow_eq_zero_of_isDiag (hπ.2.1 p hp).2.1 he
  · intro k hk; exact partitionFleetIndicator_of_ne (fun h ↦ hk (h ▸ hm))

end TreeDecompositionAndBijection

/-! ### 3. Classical integer L-shaped optimality cut -/

section ClassicalCut

variable {ι : Type*}

/-- Classical integer L-shaped optimality cut right-hand side evaluated at flow `x` around
integer incumbent `xν` with recourse value `Qx` and global lower bound `L`:
$L + (\mathcal{Q}(x^\nu) - L) \left(\sum_{e \in E(N),\, x^\nu_e = 1} x_e -
\sum_{e \in E(N)} x^\nu_e + 1\right)$. -/
@[expose] noncomputable def classicalOptimalityCut [Fintype ι] (L Qx : ℝ)
    (xν x : Sym2 (Option ι) → ℝ) : ℝ :=
  let _ : DecidableEq ι := Classical.decEq ι
  L + (Qx - L) *
    ((∑ e ∈ (edgeSetOf (Finset.univ : Finset ι)).filter (fun e ↦ xν e = 1), x e) -
      (∑ e ∈ edgeSetOf (Finset.univ : Finset ι), xν e) + 1)

lemma classicalOptimalityCut_def [Fintype ι] (L Qx : ℝ) (xν x : Sym2 (Option ι) → ℝ) :
    classicalOptimalityCut L Qx xν x =
      let _ : DecidableEq ι := Classical.decEq ι
      L + (Qx - L) *
        ((∑ e ∈ (edgeSetOf (Finset.univ : Finset ι)).filter (fun e ↦ xν e = 1), x e) -
          (∑ e ∈ edgeSetOf (Finset.univ : Finset ι), xν e) + 1) := rfl

/-- At `x = xν`, for any `{0, 1}`-valued customer edge flow `xν`, the classical optimality cut
evaluates to `Qx`. -/
theorem classicalOptimalityCut_self [Fintype ι] (L Qx : ℝ) {xν : Sym2 (Option ι) → ℝ}
    (hxν : ∀ e ∈ edgeSetOf (Finset.univ : Finset ι), xν e = 0 ∨ xν e = 1) :
    classicalOptimalityCut L Qx xν xν = Qx := by
  classical
  rw [classicalOptimalityCut_def]
  have hsum_eq :
      ∑ e ∈ (edgeSetOf (Finset.univ : Finset ι)).filter (fun e ↦ xν e = 1), xν e =
        ∑ e ∈ edgeSetOf (Finset.univ : Finset ι), xν e := by
    rw [← Finset.sum_filter_add_sum_filter_not (edgeSetOf (Finset.univ : Finset ι))
      (fun e ↦ xν e = 1) xν, Finset.sum_eq_zero (fun e he ↦
        (hxν e (Finset.mem_filter.mp he).1).resolve_right (Finset.mem_filter.mp he).2), add_zero]
  rw [hsum_eq]; ring

/-- Under a fixed fleet size `M.card = 1`, any feasible first-stage solution `(x, z)` distinct
from `(xν, zν)` satisfies `classicalOptimalityCut L Qx xν x ≤ L` whenever `L ≤ Qx`. -/
theorem classicalOptimalityCut_le_of_ne_fixedFleet [Fintype ι]
    {μ : ι → ℝ} {f Q L Qx : ℝ} {M : Finset ℕ}
    {xν x : Sym2 (Option ι) → ℝ} {zν z : ℕ → ℝ}
    (hM : M.card = 1) (hxν : IsFirstStageFeasible μ f Q M xν zν)
    (hx : IsFirstStageFeasible μ f Q M x z) (hne : x ≠ xν) (hL : L ≤ Qx) :
    classicalOptimalityCut L Qx xν x ≤ L := by
  classical
  rcases Finset.card_eq_one.mp hM with ⟨m, rfl⟩; rw [isFirstStageFeasible_def] at hxν hx
  rcases hxν with ⟨hutilν, hflowν, _, hzsumν, _, hxcustν, _, hxdiagν, _⟩
  rcases hx with ⟨hutil, hflow, _, hzsum, _, hxcust, _, hxdiag, _⟩
  have hdep_eq : ∑ e ∈ depotIncidentEdges ι, x e = ∑ e ∈ depotIncidentEdges ι, xν e := by
    rw [hutil, hutilν]; simp [show z m = 1 by simpa using hzsum,
      show zν m = 1 by simpa using hzsumν]
  have hcust_sum_eq : ∑ e ∈ edgeSetOf (Finset.univ : Finset ι), x e =
      ∑ e ∈ edgeSetOf (Finset.univ : Finset ι), xν e := by
    linarith [two_mul_sum_edgeSetOf_add_sum_depot x hflow,
      two_mul_sum_edgeSetOf_add_sum_depot xν hflowν]
  have hdiff_cust : ∃ e₀ ∈ edgeSetOf (Finset.univ : Finset ι), x e₀ ≠ xν e₀ := by
    by_contra hagree; push Not at hagree; apply hne; ext e
    by_cases hdiag : e.IsDiag
    · rw [hxdiag e hdiag, hxdiagν e hdiag]
    · have hdep_i : ∀ i : ι, x s(none, some i) = xν s(none, some i) := fun i ↦ by
        have h1 := hflow i; have h2 := hflowν i
        rw [sum_incidentEdges_eq_depot_add_neighbors x i] at h1
        rw [sum_incidentEdges_eq_depot_add_neighbors xν i] at h2
        have hnbr : ∑ j ∈ Finset.univ.erase i, x s(some i, some j) =
            ∑ j ∈ Finset.univ.erase i, xν s(some i, some j) := Finset.sum_congr rfl fun j hj ↦
          hagree _ (mem_edgeSetOf_iff.mpr
            ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, (Finset.mem_erase.mp hj).1.symm, rfl⟩)
        linarith
      induction e using Sym2.ind with | _ u v => cases u with
      | none => cases v with | none => exact absurd rfl hdiag | some i => exact hdep_i i
      | some i => cases v with
        | none => rw [Sym2.eq_swap]; exact hdep_i i
        | some j => exact hagree _ (mem_edgeSetOf_iff.mpr ⟨i, Finset.mem_univ _, j,
            Finset.mem_univ _, fun h ↦ hdiag (by subst h; simp [Sym2.mk_isDiag_iff]), rfl⟩)
  have hex_one_zero : ∃ e₁ ∈ edgeSetOf (Finset.univ : Finset ι), xν e₁ = 1 ∧ x e₁ = 0 := by
    by_contra hno; push Not at hno
    have hle : ∀ e ∈ edgeSetOf (Finset.univ : Finset ι), xν e ≤ x e := fun e he ↦ by
      rcases hxcustν e he with h0 | h1
      · rcases hxcust e he with hx0 | hx1 <;> linarith
      · have hx1 : x e = 1 := (hxcust e he).resolve_left (hno e he h1); linarith
    rcases hdiff_cust with ⟨e₀, he₀, hne₀⟩
    linarith [Finset.sum_lt_sum hle ⟨e₀, he₀, lt_of_le_of_ne (hle e₀ he₀) hne₀.symm⟩]
  rcases hex_one_zero with ⟨e₁, he₁, hxν₁, hx₁⟩
  let E₁ := (edgeSetOf (Finset.univ : Finset ι)).filter (fun e ↦ xν e = 1)
  have he₁_mem : e₁ ∈ E₁ := Finset.mem_filter.mpr ⟨he₁, hxν₁⟩
  have hsum_xν : ∑ e ∈ edgeSetOf (Finset.univ : Finset ι), xν e = (E₁.card : ℝ) :=
    sum_filter_eq_card_of_zero_or_one (edgeSetOf (Finset.univ : Finset ι)) xν hxcustν
  have hsum_x : ∑ e ∈ E₁, x e ≤ (E₁.card : ℝ) - 1 := by
    rw [← Finset.add_sum_erase E₁ x he₁_mem, hx₁, zero_add]
    calc ∑ e ∈ E₁.erase e₁, x e ≤ ∑ _ ∈ E₁.erase e₁, (1 : ℝ) := Finset.sum_le_sum fun e he ↦ by
          rcases hxcust e (Finset.mem_filter.mp (Finset.mem_of_mem_erase he)).1 with h0 | h1 <;>
            linarith
      _ = (E₁.card : ℝ) - 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem he₁_mem,
            Nat.cast_sub (Finset.card_pos.mpr ⟨e₁, he₁_mem⟩), Nat.cast_one]
  rw [classicalOptimalityCut_def]; linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hL)
    (show (∑ e ∈ E₁, x e) - (∑ e ∈ edgeSetOf (Finset.univ : Finset ι), xν e) + 1 ≤ 0 by linarith)]

end ClassicalCut

attribute [nolint defsWithUnderscore] IsFirstStageFeasible firstStageCost routeEdgeFlow
  partitionEdgeFlow partitionFleetIndicator classicalOptimalityCut

end Papers.arxiv_2508_05877

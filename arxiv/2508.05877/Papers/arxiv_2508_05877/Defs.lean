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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.WithTop
public import Mathlib.Order.Lattice.Nat

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# VRPSD Graph, Metric Costs, Path Partitions, and Recourse Trip Arithmetic

Foundational definitions and lemmas for the Vehicle Routing Problem with Stochastic Demands
(VRPSD) on a complete undirected graph $G = (N_0, E)$ with depot `none : Option ι` and customer
set `ι`, edge costs satisfying the triangle inequality, customer paths, feasible route partitions,
and discrete ceiling recourse-trip arithmetic.

## Main declarations
- **Graph edges & metric costs**: `Papers.arxiv_2508_05877.depotIncidentEdges`,
  `Papers.arxiv_2508_05877.edgeSetOf`, `Papers.arxiv_2508_05877.incidentEdges`,
  `Papers.arxiv_2508_05877.MetricCost`, `Papers.arxiv_2508_05877.failureCost`,
  `Papers.arxiv_2508_05877.preventiveCost`.
- **Paths & partitions**: `Papers.arxiv_2508_05877.pathNodes`,
  `Papers.arxiv_2508_05877.pathEdges`, `Papers.arxiv_2508_05877.pathFlow`,
  `Papers.arxiv_2508_05877.IsFeasiblePath`, `Papers.arxiv_2508_05877.IsPathPartition`,
  `Papers.arxiv_2508_05877.minVehicles`, `Papers.arxiv_2508_05877.minRecoursePartition`.
- **Discrete ceiling recourse trips**: `Papers.arxiv_2508_05877.failureTrips`,
  `Papers.arxiv_2508_05877.residualAfter`, `Papers.arxiv_2508_05877.failureTrips_add`,
  `Papers.arxiv_2508_05877.residualAfter_add`.

## Source correspondence
- `main_v2.tex`:
  - Section 2.1: complete graph $G = (N_0, E)$, $E(S)$, $\delta(h)$,
    paths, subpaths, subsequences.
  - Section 2.4: feasible paths $\mathcal{P}$, route partitions
    $\Pi(S, m)$, $m(S)$, and $\mathcal{L}(S, m)$.
  - Section 2.5.1: failure cost $c^F_i$, preventive cost $c^P_{i, j}$,
    and ceiling trip function $\Psi(s, q) = \lceil (s - q)/Q \rceil^+$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_05877

/-! ### 1. Graph edges and metric costs -/

section GraphAndCosts

variable {ι : Type*}

/-- Edges incident to the depot `none : Option ι` ($\delta(0)$). -/
@[expose] noncomputable def depotIncidentEdges (ι : Type*) [Fintype ι] :
    Finset (Sym2 (Option ι)) :=
  let _ : DecidableEq ι := Classical.decEq ι
  Finset.univ.image (fun i : ι ↦ s(none, some i))

lemma depotIncidentEdges_def [Fintype ι] :
    depotIncidentEdges ι =
      let _ : DecidableEq ι := Classical.decEq ι
      Finset.univ.image (fun i : ι ↦ s(none, some i)) := rfl

@[simp, grind =]
lemma mem_depotIncidentEdges_iff [Fintype ι] {e : Sym2 (Option ι)} :
    e ∈ depotIncidentEdges ι ↔ ∃ i : ι, e = s(none, some i) := by
  classical
  simp only [depotIncidentEdges, Finset.mem_image, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨i, hi⟩ <;> exact ⟨i, hi.symm⟩

/-- Undirected non-diagonal customer edges with both endpoints in `S : Finset ι` ($E(S)$). -/
@[expose] noncomputable def edgeSetOf (S : Finset ι) : Finset (Sym2 (Option ι)) :=
  let _ : DecidableEq ι := Classical.decEq ι
  S.offDiag.image (fun p ↦ s(some p.1, some p.2))

lemma edgeSetOf_def (S : Finset ι) :
    edgeSetOf S =
      let _ : DecidableEq ι := Classical.decEq ι
      S.offDiag.image (fun p ↦ s(some p.1, some p.2)) := rfl

@[simp, grind =]
lemma mem_edgeSetOf_iff {S : Finset ι} {e : Sym2 (Option ι)} :
    e ∈ edgeSetOf S ↔ ∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ e = s(some i, some j) := by
  classical
  simp only [edgeSetOf, Finset.mem_image, Finset.mem_offDiag, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩
    exact ⟨a, ha, b, hb, hab, rfl⟩
  · rintro ⟨i, hi, j, hj, hij, rfl⟩
    exact ⟨i, j, ⟨hi, hj, hij⟩, rfl⟩

@[simp]
lemma edgeSetOf_empty : edgeSetOf (∅ : Finset ι) = ∅ := by
  classical
  ext e
  simp

lemma edgeSetOf_mono {S T : Finset ι} (hST : S ⊆ T) : edgeSetOf S ⊆ edgeSetOf T := by
  intro e he
  rw [mem_edgeSetOf_iff] at he ⊢
  rcases he with ⟨i, hi, j, hj, hij, rfl⟩
  exact ⟨i, hST hi, j, hST hj, hij, rfl⟩

lemma not_isDiag_of_mem_edgeSetOf {S : Finset ι} {e : Sym2 (Option ι)} (he : e ∈ edgeSetOf S) :
    ¬ e.IsDiag := by
  rw [mem_edgeSetOf_iff] at he
  rcases he with ⟨i, _, j, _, hij, rfl⟩
  simp [Sym2.mk_isDiag_iff, hij]

/-- Undirected edges in the complete graph on `Option ι` incident to `h : Option ι`
($\delta(h)$). -/
@[expose] noncomputable def incidentEdges [Fintype ι] (h : Option ι) :
    Finset (Sym2 (Option ι)) :=
  let _ : DecidableEq ι := Classical.decEq ι
  Finset.univ.filter (fun e ↦ ¬ e.IsDiag ∧ h ∈ e)

lemma incidentEdges_def [Fintype ι] (h : Option ι) :
    incidentEdges h =
      let _ : DecidableEq ι := Classical.decEq ι
      Finset.univ.filter (fun e ↦ ¬ e.IsDiag ∧ h ∈ e) := rfl

@[simp, grind =]
lemma mem_incidentEdges_iff [Fintype ι] {h : Option ι} {e : Sym2 (Option ι)} :
    e ∈ incidentEdges h ↔ ¬ e.IsDiag ∧ h ∈ e := by
  classical
  simp [incidentEdges]

lemma depotIncidentEdges_eq_incidentEdges [Fintype ι] :
    depotIncidentEdges ι = incidentEdges (none : Option ι) := by
  classical
  ext e
  rw [mem_depotIncidentEdges_iff, mem_incidentEdges_iff]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨by simp [Sym2.mk_isDiag_iff], Sym2.mem_mk_left _ _⟩
  · rcases e with ⟨u, v⟩
    intro ⟨hdiag, hmem⟩
    simp only [Sym2.mk_isDiag_iff, Sym2.mem_iff] at hdiag hmem
    rcases hmem with rfl | rfl
    · cases v with
      | none => exact absurd rfl hdiag
      | some i => exact ⟨i, rfl⟩
    · cases u with
      | none => exact absurd rfl hdiag
      | some i => exact ⟨i, Sym2.eq_swap⟩

/-- Non-negative undirected traveling costs on `Sym2 (Option ι)` satisfying the triangle
inequality (with zero self-distances). -/
@[ext]
structure MetricCost (ι : Type*) where
  /-- Edge travel cost function. -/
  cost : Sym2 (Option ι) → ℝ
  /-- All edge costs are non-negative. -/
  nonneg : ∀ e, 0 ≤ cost e
  /-- Diagonal (self-loop) costs vanish. -/
  diag_zero : ∀ u, cost s(u, u) = 0
  /-- Triangle inequality on `Option ι`. -/
  triangle : ∀ u v w, cost s(u, w) ≤ cost s(u, v) + cost s(v, w)

lemma MetricCost.cost_symm (c : MetricCost ι) (u v : Option ι) :
    c.cost s(u, v) = c.cost s(v, u) :=
  congrArg c.cost Sym2.eq_swap

/-- Expected failure recourse cost at customer `i`: $c^F_i := b^F + 2 c_{0, i}$. -/
@[expose] def failureCost (c : MetricCost ι) (bF : ℝ) (i : ι) : ℝ :=
  bF + 2 * c.cost s(none, some i)

lemma failureCost_def (c : MetricCost ι) (bF : ℝ) (i : ι) :
    failureCost c bF i = bF + 2 * c.cost s(none, some i) := rfl

lemma failureCost_nonneg (c : MetricCost ι) {bF : ℝ} (hbF : 0 ≤ bF) (i : ι) :
    0 ≤ failureCost c bF i := by
  rw [failureCost_def]
  linarith [c.nonneg s(none, some i)]

/-- Preventive restocking cost between nodes `u` and `v`:
$c^P_{u, v} := b^P + c_{0, u} + c_{0, v} - c_{u, v}$. -/
@[expose] def preventiveCost (c : MetricCost ι) (bP : ℝ) (u v : Option ι) : ℝ :=
  bP + c.cost s(none, u) + c.cost s(none, v) - c.cost s(u, v)

lemma preventiveCost_def (c : MetricCost ι) (bP : ℝ) (u v : Option ι) :
    preventiveCost c bP u v = bP + c.cost s(none, u) + c.cost s(none, v) - c.cost s(u, v) := rfl

lemma preventiveCost_nonneg (c : MetricCost ι) {bP : ℝ} (hbP : 0 ≤ bP) (u v : Option ι) :
    0 ≤ preventiveCost c bP u v := by
  rw [preventiveCost_def]
  have htri := c.triangle u none v
  rw [c.cost_symm u none] at htri
  linarith

@[simp]
lemma preventiveCost_none_left (c : MetricCost ι) (bP : ℝ) (v : Option ι) :
    preventiveCost c bP none v = bP := by
  rw [preventiveCost_def, c.diag_zero none]
  ring

lemma preventiveCost_symm (c : MetricCost ι) (bP : ℝ) (u v : Option ι) :
    preventiveCost c bP u v = preventiveCost c bP v u := by
  rw [preventiveCost_def, preventiveCost_def, c.cost_symm u v]
  ring

lemma preventiveCost_le_failureCost (c : MetricCost ι) {bP bF : ℝ} (hPF : bP ≤ bF) (i j : ι) :
    preventiveCost c bP (some i) (some j) ≤ failureCost c bF i := by
  rw [preventiveCost_def, failureCost_def]
  have htri := c.triangle (none : Option ι) (some i) (some j)
  linarith

lemma failureCost_sub_preventiveCost_nonneg (c : MetricCost ι) {bP bF : ℝ} (hPF : bP ≤ bF)
    (i j : ι) :
    0 ≤ failureCost c bF i - preventiveCost c bP (some i) (some j) :=
  sub_nonneg.mpr (preventiveCost_le_failureCost c hPF i j)

end GraphAndCosts

/-! ### 2. Customer paths, flow, subpaths, and partitions -/

section PathsAndPartitions

variable {ι : Type*}

/-- The finite set of customers visited by a path `p : List ι` ($N(p)$). -/
@[expose] noncomputable def pathNodes (p : List ι) : Finset ι :=
  let _ : DecidableEq ι := Classical.decEq ι
  p.toFinset

lemma pathNodes_def (p : List ι) :
    pathNodes p =
      let _ : DecidableEq ι := Classical.decEq ι
      p.toFinset := rfl

@[simp, grind =]
lemma mem_pathNodes_iff {p : List ι} {i : ι} : i ∈ pathNodes p ↔ i ∈ p := by
  classical
  simp [pathNodes]

@[simp]
lemma pathNodes_nil : pathNodes ([] : List ι) = ∅ := by
  classical
  simp [pathNodes]

lemma pathNodes_singleton (i : ι) : pathNodes [i] = {i} := by
  classical
  ext x
  simp

@[simp]
lemma pathNodes_cons (a : ι) (p : List ι) :
    pathNodes (a :: p) =
      let _ : DecidableEq ι := Classical.decEq ι
      insert a (pathNodes p) := by
  classical
  ext x
  simp

@[simp]
lemma pathNodes_append (p₁ p₂ : List ι) :
    pathNodes (p₁ ++ p₂) =
      let _ : DecidableEq ι := Classical.decEq ι
      pathNodes p₁ ∪ pathNodes p₂ := by
  classical
  ext x
  simp

@[simp]
lemma pathNodes_reverse (p : List ι) : pathNodes p.reverse = pathNodes p := by
  classical
  ext x
  simp

lemma pathNodes_card_eq_length {p : List ι} (hp : p.Nodup) :
    (pathNodes p).card = p.length := by
  classical
  simpa [pathNodes] using List.toFinset_card_of_nodup hp

lemma pathNodes_subset_of_sublist {p' p : List ι} (hsub : List.Sublist p' p) :
    pathNodes p' ⊆ pathNodes p := by
  intro i hi
  rw [mem_pathNodes_iff] at hi ⊢
  exact hsub.mem hi

lemma pathNodes_subset_of_infix {p' p : List ι} (hinf : p' <:+: p) :
    pathNodes p' ⊆ pathNodes p :=
  pathNodes_subset_of_sublist hinf.sublist

/-- The finite set of undirected edges traversed consecutively along path `p : List ι`. -/
@[expose] noncomputable def pathEdges : List ι → Finset (Sym2 (Option ι))
  | [] => ∅
  | [_] => ∅
  | a :: b :: rest =>
    let _ : DecidableEq ι := Classical.decEq ι
    insert s(some a, some b) (pathEdges (b :: rest))

@[simp]
lemma pathEdges_nil : pathEdges ([] : List ι) = ∅ := rfl

@[simp]
lemma pathEdges_singleton (a : ι) : pathEdges [a] = ∅ := rfl

lemma pathEdges_cons_cons (a b : ι) (rest : List ι) :
    pathEdges (a :: b :: rest) =
      let _ : DecidableEq ι := Classical.decEq ι
      insert s(some a, some b) (pathEdges (b :: rest)) := rfl

lemma pathEdges_append_two (q : List ι) (a b : ι) :
    pathEdges (q ++ [a, b]) =
      let _ : DecidableEq ι := Classical.decEq ι
      insert s(some a, some b) (pathEdges (q ++ [a])) := by
  classical
  induction q with
  | nil => simp [pathEdges_cons_cons]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append, pathEdges_cons_cons]
      exact Finset.insert_comm _ _ _
    | cons y ys =>
      change insert s(some x, some y) (pathEdges (y :: ys ++ [a, b])) =
        insert s(some a, some b) (insert s(some x, some y) (pathEdges (y :: ys ++ [a])))
      rw [ih, Finset.insert_comm]

lemma pathEdges_reverse (p : List ι) : pathEdges p.reverse = pathEdges p := by
  classical
  induction p with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil => rfl
    | cons b rest =>
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [pathEdges_append_two, pathEdges_cons_cons]
      have hrev : (b :: rest).reverse = rest.reverse ++ [b] := List.reverse_cons
      rw [← hrev, ih, Sym2.eq_swap]

lemma pathEdges_subset_edgeSetOf {p : List ι} (hp : p.Nodup) :
    pathEdges p ⊆ edgeSetOf (pathNodes p) := by
  classical
  induction p with
  | nil => simp
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b rest =>
      rw [pathEdges_cons_cons]
      have hnodup_tail : (b :: rest).Nodup := hp.of_cons
      have hab : a ≠ b := fun h ↦ by
        subst h
        exact (List.nodup_cons.mp hp).1 List.mem_cons_self
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · rw [mem_edgeSetOf_iff]
        exact ⟨a, by simp, b, by simp, hab, rfl⟩
      · exact edgeSetOf_mono (fun x hx ↦ by
          rw [mem_pathNodes_iff] at hx ⊢
          exact List.mem_cons_of_mem a hx) (ih hnodup_tail he')

lemma mem_pathEdges_endpoints {p : List ι} {u v : Option ι}
    (he : s(u, v) ∈ pathEdges p) : ∃ a ∈ p, ∃ b ∈ p, s(u, v) = s(some a, some b) := by
  classical
  induction p with
  | nil => simp at he
  | cons x xs ih =>
    cases xs with
    | nil => simp at he
    | cons y ys =>
      rw [pathEdges_cons_cons, Finset.mem_insert] at he
      rcases he with hxy | he'
      · exact ⟨x, List.mem_cons_self, y, List.mem_cons_of_mem _ List.mem_cons_self, hxy⟩
      · rcases ih he' with ⟨a, ha, b, hb, hab⟩
        exact ⟨a, List.mem_cons_of_mem _ ha, b, List.mem_cons_of_mem _ hb, hab⟩

lemma not_mem_pathEdges_cons_cons {a b : ι} {rest : List ι}
    (hp : (a :: b :: rest).Nodup) : s(some a, some b) ∉ pathEdges (b :: rest) := by
  intro hmem
  rcases mem_pathEdges_endpoints hmem with ⟨u, hu, v, hv, huv⟩
  rw [Sym2.eq_iff] at huv
  have ha : a ∉ b :: rest := (List.nodup_cons.mp hp).1
  rcases huv with ⟨h1, _⟩ | ⟨h1, _⟩
  · cases h1
    exact ha hu
  · cases h1
    exact ha hv

lemma card_pathEdges_of_nodup {p : List ι} (hp : p.Nodup) :
    (pathEdges p).card = p.length - 1 := by
  classical
  induction p with
  | nil => simp
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b rest =>
      rw [pathEdges_cons_cons, Finset.card_insert_of_notMem (not_mem_pathEdges_cons_cons hp)]
      rw [ih hp.of_cons]
      simp

lemma pathEdges_subset_of_infix {p' p : List ι} (hinf : p' <:+: p) :
    pathEdges p' ⊆ pathEdges p := by
  classical
  rcases hinf with ⟨l, r, hEq⟩
  rw [← hEq]
  have hpref : ∀ (q₁ q₂ : List ι), pathEdges q₁ ⊆ pathEdges (q₁ ++ q₂) := by
    intro q₁ q₂
    induction q₁ with
    | nil => simp
    | cons a tail ih =>
      cases tail with
      | nil => simp
      | cons b rest =>
        intro e he
        rw [pathEdges_cons_cons, Finset.mem_insert] at he
        change e ∈ pathEdges (a :: b :: (rest ++ q₂))
        rw [pathEdges_cons_cons, Finset.mem_insert]
        rcases he with rfl | he'
        · exact Or.inl rfl
        · exact Or.inr (ih he')
  have hsuff : ∀ (q₁ q₂ : List ι), pathEdges q₂ ⊆ pathEdges (q₁ ++ q₂) := by
    intro q₁ q₂
    induction q₁ with
    | nil => simp
    | cons a tail ih =>
      cases tail with
      | nil =>
        cases q₂ with
        | nil => simp
        | cons x xs =>
          intro e he
          change e ∈ pathEdges (a :: x :: xs)
          rw [pathEdges_cons_cons, Finset.mem_insert]
          exact Or.inr he
      | cons b rest =>
        intro e he
        change e ∈ pathEdges (a :: b :: (rest ++ q₂))
        rw [pathEdges_cons_cons, Finset.mem_insert]
        exact Or.inr (ih he)
  simpa [List.append_assoc] using Finset.Subset.trans (hpref p' r) (hsuff l (p' ++ r))

/-- Total edge flow along the consecutive customer edges of `p` ($p(x)$). -/
@[expose] def pathFlow (x : Sym2 (Option ι) → ℝ) : List ι → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => x s(some a, some b) + pathFlow x (b :: rest)

@[simp]
lemma pathFlow_nil (x : Sym2 (Option ι) → ℝ) : pathFlow x [] = 0 := rfl

@[simp]
lemma pathFlow_singleton (x : Sym2 (Option ι) → ℝ) (a : ι) : pathFlow x [a] = 0 := rfl

@[simp]
lemma pathFlow_cons_cons (x : Sym2 (Option ι) → ℝ) (a b : ι) (rest : List ι) :
    pathFlow x (a :: b :: rest) = x s(some a, some b) + pathFlow x (b :: rest) := rfl

lemma pathFlow_append_two (x : Sym2 (Option ι) → ℝ) (q : List ι) (a b : ι) :
    pathFlow x (q ++ [a, b]) = pathFlow x (q ++ [a]) + x s(some a, some b) := by
  induction q with
  | nil => simp
  | cons u us ih =>
    cases us with
    | nil => simp
    | cons v vs =>
      change x s(some u, some v) + pathFlow x (v :: vs ++ [a, b]) =
        x s(some u, some v) + pathFlow x (v :: vs ++ [a]) + x s(some a, some b)
      rw [ih]
      ring

lemma pathFlow_reverse (x : Sym2 (Option ι) → ℝ) (p : List ι) :
    pathFlow x p.reverse = pathFlow x p := by
  induction p with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil => rfl
    | cons b rest =>
      rw [List.reverse_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [pathFlow_append_two]
      have hrev : (b :: rest).reverse = rest.reverse ++ [b] := List.reverse_cons
      rw [← hrev, ih, pathFlow_cons_cons, Sym2.eq_swap, add_comm]

lemma pathFlow_eq_sum_pathEdges (x : Sym2 (Option ι) → ℝ) {p : List ι} (hp : p.Nodup) :
    pathFlow x p = ∑ e ∈ pathEdges p, x e := by
  classical
  induction p with
  | nil => simp
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b rest =>
      rw [pathFlow_cons_cons, pathEdges_cons_cons,
        Finset.sum_insert (not_mem_pathEdges_cons_cons hp), ih hp.of_cons]

lemma pathFlow_le_card_sub_one (x : Sym2 (Option ι) → ℝ) (hx : ∀ e, x e ≤ 1)
    {p : List ι} (hp : p ≠ []) :
    pathFlow x p ≤ (p.length : ℝ) - 1 := by
  induction p with
  | nil => exact absurd rfl hp
  | cons a tail ih =>
    cases tail with
    | nil => simp
    | cons b rest =>
      rw [pathFlow_cons_cons]
      have htail := ih (List.cons_ne_nil b rest)
      have h1 : x s(some a, some b) ≤ 1 := hx _
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at htail ⊢
      linarith

/-- A customer path `p : List ι` belongs to the feasible path set $\mathcal{P}$ if it is
nonempty, visits distinct customers (`p.Nodup`), and has total expected demand at most `f * Q`. -/
@[expose] def IsFeasiblePath (μ : ι → ℝ) (f Q : ℝ) (p : List ι) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ (∑ i ∈ pathNodes p, μ i) ≤ f * Q

lemma isFeasiblePath_def (μ : ι → ℝ) (f Q : ℝ) (p : List ι) :
    IsFeasiblePath μ f Q p ↔ p ≠ [] ∧ p.Nodup ∧ (∑ i ∈ pathNodes p, μ i) ≤ f * Q := Iff.rfl

lemma isFeasiblePath_iff {μ : ι → ℝ} {f Q : ℝ} {p : List ι} :
    IsFeasiblePath μ f Q p ↔ p ≠ [] ∧ p.Nodup ∧ (∑ i ∈ pathNodes p, μ i) ≤ f * Q := Iff.rfl

lemma isFeasiblePath_reverse {μ : ι → ℝ} {f Q : ℝ} {p : List ι}
    (hp : IsFeasiblePath μ f Q p) : IsFeasiblePath μ f Q p.reverse := by
  refine ⟨by simpa using hp.1, List.nodup_reverse.mpr hp.2.1, ?_⟩
  simpa [pathNodes_reverse] using hp.2.2

lemma isFeasiblePath_of_sublist {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) {f Q : ℝ}
    {p' p : List ι} (hne : p' ≠ []) (hsub : List.Sublist p' p) (hp : IsFeasiblePath μ f Q p) :
    IsFeasiblePath μ f Q p' := by
  refine ⟨hne, hp.2.1.sublist hsub, ?_⟩
  exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg (pathNodes_subset_of_sublist hsub)
    fun i _ _ ↦ hμ i) hp.2.2

lemma isFeasiblePath_of_infix {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) {f Q : ℝ}
    {p' p : List ι} (hne : p' ≠ []) (hinf : p' <:+: p) (hp : IsFeasiblePath μ f Q p) :
    IsFeasiblePath μ f Q p' :=
  isFeasiblePath_of_sublist hμ hne hinf.sublist hp

lemma isFeasiblePath_singleton {μ : ι → ℝ} {f Q : ℝ} {i : ι} (hi : μ i ≤ f * Q) :
    IsFeasiblePath μ f Q [i] := by
  refine ⟨List.cons_ne_nil i [], List.nodup_singleton i, ?_⟩
  simpa using hi

/-- A finite collection `π : Finset (List ι)` is a partition of `S` into `m` feasible paths
($\pi \in \Pi(S, m)$) if `π.card = m`, every path in `π` is feasible, their node sets are
pairwise disjoint, and their union is `S`. -/
@[expose] def IsPathPartition (μ : ι → ℝ) (f Q : ℝ) (S : Finset ι) (m : ℕ)
    (π : Finset (List ι)) : Prop :=
  π.card = m ∧
    (∀ p ∈ π, IsFeasiblePath μ f Q p) ∧
    (Set.Pairwise (π : Set (List ι)) fun p₁ p₂ ↦ Disjoint (pathNodes p₁) (pathNodes p₂)) ∧
    (∀ i, i ∈ S ↔ ∃ p ∈ π, i ∈ pathNodes p)

lemma isPathPartition_def (μ : ι → ℝ) (f Q : ℝ) (S : Finset ι) (m : ℕ)
    (π : Finset (List ι)) :
    IsPathPartition μ f Q S m π ↔
      π.card = m ∧
        (∀ p ∈ π, IsFeasiblePath μ f Q p) ∧
        (Set.Pairwise (π : Set (List ι)) fun p₁ p₂ ↦ Disjoint (pathNodes p₁) (pathNodes p₂)) ∧
        (∀ i, i ∈ S ↔ ∃ p ∈ π, i ∈ pathNodes p) := Iff.rfl

lemma biUnion_eq_of_isPathPartition [DecidableEq ι] {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι} {m : ℕ}
    {π : Finset (List ι)} (hπ : IsPathPartition μ f Q S m π) :
    π.biUnion pathNodes = S := by
  ext i
  rw [Finset.mem_biUnion, hπ.2.2.2 i]

lemma card_pos_of_isPathPartition {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι} {m : ℕ}
    {π : Finset (List ι)} (hπ : IsPathPartition μ f Q S m π) (hS : S.Nonempty) : 1 ≤ m := by
  rcases hS with ⟨i, hiS⟩
  rcases (hπ.2.2.2 i).mp hiS with ⟨p, hp, _⟩
  rw [← hπ.1]
  exact Finset.card_pos.mpr ⟨p, hp⟩

lemma card_le_card_of_isPathPartition {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι} {m : ℕ}
    {π : Finset (List ι)} (hπ : IsPathPartition μ f Q S m π) : m ≤ S.card := by
  classical
  rw [← hπ.1, ← biUnion_eq_of_isPathPartition hπ]
  have h1 : π.card = ∑ _p ∈ π, 1 := by simp
  rw [h1, Finset.card_biUnion hπ.2.2.1]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hne : (pathNodes p).Nonempty := by
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil p (hπ.2.1 p hp).1
    exact ⟨a, mem_pathNodes_iff.mpr ha⟩
  exact Finset.card_pos.mpr hne

lemma sum_demand_le_of_isPathPartition {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι} {m : ℕ}
    {π : Finset (List ι)} (hπ : IsPathPartition μ f Q S m π) :
    ∑ i ∈ S, μ i ≤ (m : ℝ) * (f * Q) := by
  classical
  rw [← biUnion_eq_of_isPathPartition hπ, Finset.sum_biUnion hπ.2.2.1]
  calc
    ∑ p ∈ π, ∑ i ∈ pathNodes p, μ i ≤ ∑ _p ∈ π, (f * Q) :=
      Finset.sum_le_sum fun p hp ↦ (hπ.2.1 p hp).2.2
    _ = (m : ℝ) * (f * Q) := by simp [hπ.1]

/-- Finite set of all `Nodup` feasible paths on `ι`. -/
lemma finite_isFeasiblePath [Finite ι] (μ : ι → ℝ) (f Q : ℝ) :
    {p : List ι | IsFeasiblePath μ f Q p}.Finite := by
  classical
  have _ : Fintype ι := Fintype.ofFinite ι
  have hsub : {p : List ι | IsFeasiblePath μ f Q p} ⊆
      {p : List ι | p.length ≤ Fintype.card ι ∧ ∀ a ∈ p, a ∈ (Finset.univ : Finset ι)} := by
    intro p hp
    refine ⟨?_, fun a _ ↦ Finset.mem_univ a⟩
    rw [← pathNodes_card_eq_length hp.2.1]
    exact Finset.card_le_univ _
  refine Set.Finite.subset ?_ hsub
  have huniv : ∀ n : ℕ, {p : List ι | p.length = n}.Finite := by
    intro n
    induction n with
    | zero =>
      have : {p : List ι | p.length = 0} = {[]} := by ext p; simp
      rw [this]
      exact Set.finite_singleton []
    | succ n ih =>
      have himg : {p : List ι | p.length = n + 1} ⊆
          (fun x : ι × List ι ↦ x.1 :: x.2) ''
            ((Set.univ : Set ι) ×ˢ {q : List ι | q.length = n}) := by
        intro p hp
        cases p with
        | nil => simp at hp
        | cons a q =>
          exact ⟨(a, q), ⟨Set.mem_univ a, by simpa using hp⟩, rfl⟩
      exact Set.Finite.subset (Set.Finite.image _ (Set.finite_univ.prod ih)) himg
  have hfin : (⋃ n ∈ Finset.range (Fintype.card ι + 1), {p : List ι | p.length = n}).Finite :=
    (Finset.finite_toSet _).biUnion fun n _ ↦ huniv n
  refine hfin.subset ?_
  intro p hp
  simp only [Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
  exact ⟨p.length, Nat.lt_succ_of_le hp.1, rfl⟩

lemma finite_isPathPartition [Finite ι] (μ : ι → ℝ) (f Q : ℝ) (S : Finset ι) (m : ℕ) :
    {π : Finset (List ι) | IsPathPartition μ f Q S m π}.Finite := by
  classical
  have hP := finite_isFeasiblePath (ι := ι) μ f Q
  have hsub : {π : Finset (List ι) | IsPathPartition μ f Q S m π} ⊆
      ((Finset.powerset hP.toFinset : Finset (Finset (List ι))) : Set (Finset (List ι))) := by
    intro π hπ
    simp only [Finset.mem_coe, Finset.mem_powerset]
    intro p hp
    rw [Set.Finite.mem_toFinset]
    exact hπ.2.1 p hp
  exact Set.Finite.subset (Finset.finite_toSet _) hsub

/-- Minimum number of feasible paths needed to partition `S` ($m(S)$). -/
@[expose] noncomputable def minVehicles (μ : ι → ℝ) (f Q : ℝ) (S : Finset ι) : ℕ :=
  sInf {m : ℕ | ∃ π, IsPathPartition μ f Q S m π}

lemma minVehicles_def (μ : ι → ℝ) (f Q : ℝ) (S : Finset ι) :
    minVehicles μ f Q S = sInf {m : ℕ | ∃ π, IsPathPartition μ f Q S m π} := rfl

lemma exists_singleton_isPathPartition {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι}
    (hS : ∀ i ∈ S, μ i ≤ f * Q) :
    ∃ π : Finset (List ι), IsPathPartition μ f Q S S.card π := by
  classical
  refine ⟨S.image (fun i ↦ [i]), ?_, ?_, ?_, ?_⟩
  · exact Finset.card_image_of_injective S (fun i j hij ↦ by simpa using hij)
  · intro p hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨i, hi, rfl⟩
    exact isFeasiblePath_singleton (hS i hi)
  · intro p₁ hp₁ p₂ hp₂ hne
    rw [Finset.mem_coe, Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨i₁, _, rfl⟩
    rcases hp₂ with ⟨i₂, _, rfl⟩
    have hij : i₁ ≠ i₂ := fun h ↦ hne (by rw [h])
    simpa using hij
  · intro i
    simp

lemma minVehicles_le_of_isPathPartition {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι} {m : ℕ}
    {π : Finset (List ι)} (hπ : IsPathPartition μ f Q S m π) :
    minVehicles μ f Q S ≤ m :=
  Nat.sInf_le ⟨π, hπ⟩

lemma exists_isPathPartition_minVehicles {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι}
    (hS : ∀ i ∈ S, μ i ≤ f * Q) :
    ∃ π : Finset (List ι), IsPathPartition μ f Q S (minVehicles μ f Q S) π := by
  obtain ⟨π₀, hπ₀⟩ := exists_singleton_isPathPartition hS
  exact Nat.sInf_mem (s := {m : ℕ | ∃ π, IsPathPartition μ f Q S m π}) ⟨S.card, π₀, hπ₀⟩

lemma one_le_minVehicles {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι}
    (hNe : S.Nonempty) (hS : ∀ i ∈ S, μ i ≤ f * Q) :
    1 ≤ minVehicles μ f Q S := by
  obtain ⟨π, hπ⟩ := exists_isPathPartition_minVehicles hS
  exact card_pos_of_isPathPartition hπ hNe

lemma minVehicles_le_card {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι}
    (hS : ∀ i ∈ S, μ i ≤ f * Q) :
    minVehicles μ f Q S ≤ S.card := by
  obtain ⟨π₀, hπ₀⟩ := exists_singleton_isPathPartition hS
  exact minVehicles_le_of_isPathPartition hπ₀

lemma ceil_div_le_minVehicles {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι}
    (hfQ : 0 < f * Q) (hS : ∀ i ∈ S, μ i ≤ f * Q) :
    Nat.ceil ((∑ i ∈ S, μ i) / (f * Q)) ≤ minVehicles μ f Q S := by
  obtain ⟨π, hπ⟩ := exists_isPathPartition_minVehicles hS
  rw [Nat.ceil_le, div_le_iff₀ hfQ]
  exact sum_demand_le_of_isPathPartition hπ

/-- Minimum total recourse cost over partitions of `S` into `m` feasible paths
($\mathcal{L}(S, m)$), taking value `⊤` when $\Pi(S, m) = \emptyset$. -/
@[expose] noncomputable def minRecoursePartition (Qfn : List ι → ℝ) (μ : ι → ℝ) (f Q : ℝ)
    (S : Finset ι) (m : ℕ) : WithTop ℝ :=
  sInf ((fun π : Finset (List ι) ↦ ((∑ p ∈ π, Qfn p : ℝ) : WithTop ℝ)) ''
    {π : Finset (List ι) | IsPathPartition μ f Q S m π})

lemma minRecoursePartition_def (Qfn : List ι → ℝ) (μ : ι → ℝ) (f Q : ℝ)
    (S : Finset ι) (m : ℕ) :
    minRecoursePartition Qfn μ f Q S m =
      sInf ((fun π : Finset (List ι) ↦ ((∑ p ∈ π, Qfn p : ℝ) : WithTop ℝ)) ''
        {π : Finset (List ι) | IsPathPartition μ f Q S m π}) := rfl

lemma minRecoursePartition_le_of_isPathPartition [Finite ι] {Qfn : List ι → ℝ}
    {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι} {m : ℕ} {π : Finset (List ι)}
    (hπ : IsPathPartition μ f Q S m π) :
    minRecoursePartition Qfn μ f Q S m ≤ ((∑ p ∈ π, Qfn p : ℝ) : WithTop ℝ) := by
  have hfin := finite_isPathPartition (ι := ι) μ f Q S m
  have hbdd : BddBelow ((fun π' : Finset (List ι) ↦ ((∑ p ∈ π', Qfn p : ℝ) : WithTop ℝ)) ''
      {π' : Finset (List ι) | IsPathPartition μ f Q S m π'}) := by
    obtain ⟨π₀, hπ₀, hmin⟩ := Set.exists_min_image _ (fun π' ↦ ∑ p ∈ π', Qfn p) hfin ⟨π, hπ⟩
    refine ⟨((∑ p ∈ π₀, Qfn p : ℝ) : WithTop ℝ), ?_⟩
    rintro _ ⟨π', hπ', rfl⟩
    exact WithTop.coe_le_coe.mpr (hmin π' hπ')
  exact csInf_le hbdd ⟨π, hπ, rfl⟩

lemma le_minRecoursePartition_iff [Finite ι] {Qfn : List ι → ℝ} {μ : ι → ℝ} {f Q : ℝ}
    {S : Finset ι} {m : ℕ} {L : WithTop ℝ}
    (hne : ∃ π, IsPathPartition μ f Q S m π) :
    L ≤ minRecoursePartition Qfn μ f Q S m ↔
      ∀ π : Finset (List ι), IsPathPartition μ f Q S m π →
        L ≤ ((∑ p ∈ π, Qfn p : ℝ) : WithTop ℝ) := by
  rcases hne with ⟨π₀, hπ₀⟩
  have hne_set : ((fun π : Finset (List ι) ↦ ((∑ p ∈ π, Qfn p : ℝ) : WithTop ℝ)) ''
      {π : Finset (List ι) | IsPathPartition μ f Q S m π}).Nonempty :=
    ⟨_, π₀, hπ₀, rfl⟩
  constructor
  · intro hL π hπ
    exact le_trans hL (minRecoursePartition_le_of_isPathPartition hπ)
  · intro hforall
    rw [minRecoursePartition_def]
    exact le_csInf hne_set (by rintro _ ⟨π, hπ, rfl⟩; exact hforall π hπ)

lemma minRecoursePartition_eq_top_of_empty {Qfn : List ι → ℝ} {μ : ι → ℝ} {f Q : ℝ}
    {S : Finset ι} {m : ℕ} (hempty : ¬ ∃ π, IsPathPartition μ f Q S m π) :
    minRecoursePartition Qfn μ f Q S m = ⊤ := by
  have he : {π : Finset (List ι) | IsPathPartition μ f Q S m π} = ∅ := by
    ext π
    simp only [Set.mem_empty_iff_false, iff_false, Set.mem_ofPred_eq]
    intro h
    exact hempty ⟨π, h⟩
  rw [minRecoursePartition_def, he, Set.image_empty, WithTop.sInf_empty]

lemma exists_isPathPartition_eq_minRecoursePartition [Finite ι]
    (Qfn : List ι → ℝ) (μ : ι → ℝ) (f Q : ℝ) (S : Finset ι) (m : ℕ)
    (hne : ∃ π, IsPathPartition μ f Q S m π) :
    ∃ π : Finset (List ι), IsPathPartition μ f Q S m π ∧
      minRecoursePartition Qfn μ f Q S m = ((∑ p ∈ π, Qfn p : ℝ) : WithTop ℝ) := by
  have hfin := finite_isPathPartition (ι := ι) μ f Q S m
  obtain ⟨π₀, hπ₀, hmin⟩ := Set.exists_min_image _ (fun π ↦ ∑ p ∈ π, Qfn p) hfin hne
  refine ⟨π₀, hπ₀, le_antisymm (minRecoursePartition_le_of_isPathPartition hπ₀) ?_⟩
  refine le_csInf ⟨_, π₀, hπ₀, rfl⟩ ?_
  rintro _ ⟨π, hπ, rfl⟩
  exact WithTop.coe_le_coe.mpr (hmin π hπ)

end PathsAndPartitions

/-! ### 3. Discrete ceiling recourse-trip arithmetic -/

section FailureTrips

/-- Number of mandatory restocking trips required to serve integer demand `s` starting from
residual capacity `q` in a vehicle of capacity `Q`:
$\Psi(s, q) := \lceil (s - q)/Q \rceil^+$. -/
@[expose] def failureTrips (Q s q : ℕ) : ℕ :=
  if s ≤ q then 0 else (s - q + Q - 1) / Q

/-- Residual vehicle capacity after serving demand `s` from residual capacity `q` with
mandatory restocking trips `failureTrips Q s q`: $\Psi(s, q) Q + q - s$. -/
@[expose] def residualAfter (Q s q : ℕ) : ℕ :=
  failureTrips Q s q * Q + q - s

lemma failureTrips_def (Q s q : ℕ) :
    failureTrips Q s q = if s ≤ q then 0 else (s - q + Q - 1) / Q := rfl

lemma residualAfter_def (Q s q : ℕ) :
    residualAfter Q s q = failureTrips Q s q * Q + q - s := rfl

lemma failureTrips_eq_zero_of_le {Q s q : ℕ} (h : s ≤ q) : failureTrips Q s q = 0 := by
  simp [failureTrips, h]

lemma failureTrips_of_lt {Q s q : ℕ} (h : q < s) :
    failureTrips Q s q = (s - q + Q - 1) / Q := by
  rw [failureTrips]
  split_ifs with hs
  · omega
  · rfl

lemma failureTrips_pos_of_lt {Q s q : ℕ} (hQ : 0 < Q) (h : q < s) :
    0 < failureTrips Q s q := by
  rw [failureTrips_of_lt h]
  exact Nat.div_pos (by omega) hQ

lemma mul_failureTrips_ge_sub {Q s q : ℕ} (hQ : 0 < Q) :
    s - q ≤ failureTrips Q s q * Q := by
  by_cases h : s ≤ q
  · simp [failureTrips, h]
  · rw [failureTrips_of_lt (not_le.mp h)]
    have hlt := Nat.lt_div_mul_add hQ (a := s - q + Q - 1)
    omega

lemma mul_failureTrips_sub_lt {Q s q : ℕ} (hQ : 0 < Q) (h : q < s) :
    failureTrips Q s q * Q + q - s < Q := by
  rw [failureTrips_of_lt h]
  have hmul : (s - q + Q - 1) / Q * Q ≤ s - q + Q - 1 := Nat.div_mul_le_self _ _
  omega

lemma residualAfter_le {Q s q : ℕ} (hQ : 0 < Q) (hq : q ≤ Q) :
    residualAfter Q s q ≤ Q := by
  rw [residualAfter]
  by_cases h : s ≤ q
  · simp [failureTrips, h]; omega
  · exact le_of_lt (mul_failureTrips_sub_lt hQ (not_le.mp h))

lemma residualAfter_eq_add_sub {Q s q : ℕ} (hQ : 0 < Q) :
    (residualAfter Q s q : ℤ) = (failureTrips Q s q : ℤ) * Q + q - s := by
  have hge := mul_failureTrips_ge_sub (Q := Q) (s := s) (q := q) hQ
  rw [residualAfter]
  omega

lemma failureTrips_add {Q s₁ s₂ q : ℕ} (hQ : 0 < Q) (hq : q ≤ Q) :
    failureTrips Q (s₁ + s₂) q =
      failureTrips Q s₁ q + failureTrips Q s₂ (residualAfter Q s₁ q) := by
  have hr1 : residualAfter Q s₁ q ≤ Q := residualAfter_le hQ hq
  have hr1_z := residualAfter_eq_add_sub (Q := Q) (s := s₁) (q := q) hQ
  by_cases htot : s₁ + s₂ ≤ q
  · have h1 : s₁ ≤ q := by omega
    have hψ1 : failureTrips Q s₁ q = 0 := failureTrips_eq_zero_of_le h1
    have h2 : s₂ ≤ residualAfter Q s₁ q := by
      have : (residualAfter Q s₁ q : ℤ) = q - s₁ := by simp [hr1_z, hψ1]
      omega
    rw [failureTrips_eq_zero_of_le htot, hψ1, failureTrips_eq_zero_of_le h2]
  · have hr2_z := residualAfter_eq_add_sub (Q := Q) (s := s₂) (q := residualAfter Q s₁ q) hQ
    have hpos : 0 < failureTrips Q s₁ q + failureTrips Q s₂ (residualAfter Q s₁ q) := by
      by_contra hz
      have h01 : failureTrips Q s₁ q = 0 := by omega
      have h02 : failureTrips Q s₂ (residualAfter Q s₁ q) = 0 := by omega
      have h1 : s₁ ≤ q := by
        by_contra hlt
        have := failureTrips_pos_of_lt hQ (not_le.mp hlt)
        omega
      have h2 : s₂ ≤ residualAfter Q s₁ q := by
        by_contra hlt
        have := failureTrips_pos_of_lt hQ (not_le.mp hlt)
        omega
      have : (residualAfter Q s₁ q : ℤ) = q - s₁ := by simp [hr1_z, h01]
      omega
    have hr2_lt : residualAfter Q s₂ (residualAfter Q s₁ q) < Q := by
      by_cases h2 : residualAfter Q s₁ q < s₂
      · exact mul_failureTrips_sub_lt hQ h2
      · have h2le : s₂ ≤ residualAfter Q s₁ q := not_lt.mp h2
        have hψ2 : failureTrips Q s₂ (residualAfter Q s₁ q) = 0 := failureTrips_eq_zero_of_le h2le
        have h1lt : q < s₁ := by
          by_contra h1le
          have h1 : s₁ ≤ q := not_lt.mp h1le
          have hψ1 : failureTrips Q s₁ q = 0 := failureTrips_eq_zero_of_le h1
          have : (residualAfter Q s₁ q : ℤ) = q - s₁ := by simp [hr1_z, hψ1]
          omega
        have hlt1 := mul_failureTrips_sub_lt hQ h1lt
        have h1_lt : (residualAfter Q s₁ q : ℤ) < Q := by exact_mod_cast hlt1
        have h2_eq :
            (residualAfter Q s₂ (residualAfter Q s₁ q) : ℤ) = residualAfter Q s₁ q - s₂ := by
          simp [hr2_z, hψ2]
        omega
    set ψ := failureTrips Q s₁ q + failureTrips Q s₂ (residualAfter Q s₁ q)
    set r₂ := residualAfter Q s₂ (residualAfter Q s₁ q)
    have hr2_eq_z : (r₂ : ℤ) = (ψ : ℤ) * Q + q - (s₁ + s₂) := by
      have hsum :
          (ψ : ℤ) = (failureTrips Q s₁ q : ℤ) + failureTrips Q s₂ (residualAfter Q s₁ q) := by
        push_cast [ψ]; rfl
      rw [hsum]
      linarith
    have hdiv_num : s₁ + s₂ - q + Q - 1 = (Q - r₂ - 1) + ψ * Q := by
      have htot' : q ≤ s₁ + s₂ := by omega
      have h1_le : 1 ≤ s₁ + s₂ - q + Q := by omega
      have hr2_le' : r₂ + 1 ≤ Q := hr2_lt
      have hr2_sub : 1 ≤ Q - r₂ := by omega
      zify [htot', h1_le, hr2_lt.le, hr2_sub]
      linarith
    rw [failureTrips_of_lt (not_le.mp htot), hdiv_num,
      Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt (by omega), zero_add]

lemma residualAfter_add {Q s₁ s₂ q : ℕ} (hQ : 0 < Q) (hq : q ≤ Q) :
    residualAfter Q (s₁ + s₂) q = residualAfter Q s₂ (residualAfter Q s₁ q) := by
  have hr1_z := residualAfter_eq_add_sub (Q := Q) (s := s₁) (q := q) hQ
  have hr2_z := residualAfter_eq_add_sub (Q := Q) (s := s₂) (q := residualAfter Q s₁ q) hQ
  have hr_tot := residualAfter_eq_add_sub (Q := Q) (s := s₁ + s₂) (q := q) hQ
  rw [failureTrips_add hQ hq] at hr_tot
  push_cast at hr_tot
  linarith

lemma failureTrips_zero_eq_add_one {Q s : ℕ} (hQ : 0 < Q) (hs : 0 < s) :
    failureTrips Q s 0 = failureTrips Q s Q + 1 := by
  rw [failureTrips_of_lt hs, Nat.sub_zero]
  by_cases hsQ : s ≤ Q
  · rw [failureTrips_eq_zero_of_le hsQ, zero_add]
    have : s + Q - 1 = (s - 1) + 1 * Q := by omega
    rw [this, Nat.add_mul_div_right _ _ hQ, Nat.div_eq_of_lt (by omega), zero_add]
  · rw [failureTrips_of_lt (not_le.mp hsQ)]
    have : s + Q - 1 = (s - Q + Q - 1) + 1 * Q := by omega
    rw [this, Nat.add_mul_div_right _ _ hQ]

lemma residualAfter_zero_eq_full {Q s : ℕ} (hQ : 0 < Q) (hs : 0 < s) :
    residualAfter Q s 0 = residualAfter Q s Q := by
  have h1 := residualAfter_eq_add_sub (Q := Q) (s := s) (q := 0) hQ
  have h2 := residualAfter_eq_add_sub (Q := Q) (s := s) (q := Q) hQ
  rw [failureTrips_zero_eq_add_one hQ hs] at h1
  push_cast at h1
  linarith

lemma failureTrips_antitone_q {Q s q₁ q₂ : ℕ} (hQ : 0 < Q) (hq : q₁ ≤ q₂) :
    failureTrips Q s q₂ ≤ failureTrips Q s q₁ := by
  by_cases h2 : s ≤ q₂
  · rw [failureTrips_eq_zero_of_le h2]; exact Nat.zero_le _
  · have h1 : q₁ < s := lt_of_le_of_lt hq (not_le.mp h2)
    rw [failureTrips_of_lt h1, failureTrips_of_lt (not_le.mp h2)]
    exact Nat.div_le_div_right (by omega)

lemma failureTrips_diff_le_one {Q s q₁ q₂ : ℕ} (hQ : 0 < Q) (hq : q₁ ≤ q₂) (hq2 : q₂ ≤ Q) :
    failureTrips Q s q₁ = failureTrips Q s q₂ ∨
      failureTrips Q s q₁ = failureTrips Q s q₂ + 1 := by
  have hle := failureTrips_antitone_q (s := s) hQ hq
  have hge0 := failureTrips_antitone_q (s := s) hQ (Nat.zero_le q₁)
  have hgeQ := failureTrips_antitone_q (s := s) hQ hq2
  by_cases hs : s = 0
  · subst hs; simp [failureTrips]
  · have hspos : 0 < s := Nat.pos_of_ne_zero hs
    have h0 := failureTrips_zero_eq_add_one hQ hspos
    omega

lemma failureTrips_le_div_add_one {Q s q : ℕ} (hQ : 0 < Q) :
    (failureTrips Q s q : ℝ) ≤ (s : ℝ) / (Q : ℝ) + 1 := by
  have hQpos : (0 : ℝ) < Q := by exact_mod_cast hQ
  by_cases h : s ≤ q
  · rw [failureTrips_eq_zero_of_le h]
    have hdiv : (0 : ℝ) ≤ (s : ℝ) / (Q : ℝ) := by positivity
    linarith
  · rw [failureTrips_of_lt (not_le.mp h)]
    have h1 : ((s - q + Q - 1) / Q) * Q ≤ s - q + Q - 1 := Nat.div_mul_le_self _ _
    have h1r : (((s - q + Q - 1) / Q : ℕ) : ℝ) * Q ≤ (s : ℝ) + Q := by
      exact_mod_cast le_trans h1 (by omega)
    have hle : (((s - q + Q - 1) / Q : ℕ) : ℝ) ≤ ((s : ℝ) + Q) / Q :=
      (le_div_iff₀ hQpos).mpr h1r
    have hdiv_eq : ((s : ℝ) + Q) / Q = (s : ℝ) / Q + 1 := by
      rw [add_div, div_self hQpos.ne']
    linarith

end FailureTrips

attribute [nolint defsWithUnderscore] depotIncidentEdges edgeSetOf incidentEdges MetricCost.cost
  failureCost preventiveCost pathNodes pathEdges pathFlow IsFeasiblePath IsPathPartition
  minVehicles minRecoursePartition failureTrips residualAfter

end Papers.arxiv_2508_05877

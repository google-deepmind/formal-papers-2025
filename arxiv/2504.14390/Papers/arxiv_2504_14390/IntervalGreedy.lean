module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Chaplick, Grzegorz Gutowski, Tomasz
   Krawczyk, "A Note on the Complexity of Defensive Domination", arXiv:2504.14390,
   https://arxiv.org/abs/2504.14390, DOI: https://doi.org/10.4230/LIPIcs.MFCS.2025.35. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2504_14390.Defs

/-!
# Greedy Multiset Defensive Domination on Interval Graphs (Section 3, Algorithm 1)

Formalizes **Observation 2**, **Observation 3**, **Lemma 3**, and the correctness and
minimum-cardinality optimality of **Algorithm 1** from Section 3
(`defensive_domination.tex:374–539`) of *A Note on the Complexity of Defensive Domination*
(`arXiv:2504.14390`), proved under standard Lean axioms on `IsClosedIntervalRepr` and
`IsDistinctEndpointRepr`.

## Main definitions

* `intervalSum`, `intervalSpan`: interval union `sum(Y) = ⋃_{v ∈ Y} [l(v), r(v)]` and convex span
  `span(Y) = [min_{v ∈ Y} l(v), max_{v ∈ Y} r(v)]` (`defensive_domination.tex:396–401`).
* `IsMaximalInterval`, `IsProperMultiset`, `IsProperFinset`: inclusion-maximal intervals and proper
  defenses (`defensive_domination.tex:384–386`).
* `verticesLeftOf`, `intervalBlock`, `IsBlockDefense`: left sets `V_x = {v : r(v) ≤ x}`, blocks
  `B_{x, i}`, and `k`-block defenses (`defensive_domination.tex:411–418`).
* `bestDefender`, `greedyQueries`, `greedyStepList`, `greedyDefenseList`, `greedyDefense`:
  **Algorithm 1** (`defensive_domination.tex:483`).

## Main results

* `exists_isProperMultiset_counters`, `exists_isProperMultiset_isDefensiveDominatingMultiset`:
  **Observation 2** (`defensive_domination.tex:387`).
* `multisetCount_closedNbr_lt_of_intervalSum_subset`,
  `setCount_closedNbr_lt_of_intervalSum_subset`: **Observation 3** (`defensive_domination.tex:402`).
* `IsBlockDefense.isDefensiveDominatingMultiset`: **Lemma 3** (`defensive_domination.tex:419`).
* `greedyDefense_isDefensiveDominatingMultiset`, `card_greedyDefense_le`: correctness and
  minimum-cardinality optimality of **Algorithm 1** (`defensive_domination.tex:494–539`).
-/

public section

namespace Papers.arxiv_2504_14390

/-! ### 0. Closed-interval graph representations and endpoint perturbation -/

/-- A closed-interval representation `(l, r)` of a simple graph `G` in a linear order `α`:
each vertex `v` is assigned a nonempty closed interval `[l v, r v]` (`l v ≤ r v`), and distinct
vertices are adjacent iff their intervals intersect. -/
structure IsClosedIntervalRepr {V α : Type*} [LinearOrder α]
    (G : _root_.SimpleGraph V) (l r : V → α) : Prop where
  /-- Every interval `[l v, r v]` is nonempty. -/
  le : ∀ v : V, l v ≤ r v
  /-- Distinct vertices are adjacent iff their intervals share a point. -/
  adj_iff : ∀ {u v : V}, u ≠ v →
    (G.Adj u v ↔ ∃ x : α, x ∈ Set.Icc (l u) (r u) ∧ x ∈ Set.Icc (l v) (r v))

theorem IsClosedIntervalRepr.adj_iff_le {V α : Type*} [LinearOrder α]
    {G : _root_.SimpleGraph V} {l r : V → α} (h : IsClosedIntervalRepr G l r)
    {u v : V} (huv : u ≠ v) : G.Adj u v ↔ l u ≤ r v ∧ l v ≤ r u := by
  rw [h.adj_iff huv]
  constructor
  · rintro ⟨x, ⟨hlu, hru⟩, ⟨hlv, hrv⟩⟩
    exact ⟨hlu.trans hrv, hlv.trans hru⟩
  · rintro ⟨h1, h2⟩
    rcases le_total (l u) (l v) with hlu | hlv
    · exact ⟨l v, ⟨hlu, h2⟩, ⟨le_rfl, h.le v⟩⟩
    · exact ⟨l u, ⟨le_rfl, h.le u⟩, ⟨hlv, h1⟩⟩

/-- A distinct-endpoint closed-interval representation `(l, r)` of `G`. -/
structure IsDistinctEndpointRepr {V α : Type*} [LinearOrder α]
    (G : _root_.SimpleGraph V) (l r : V → α) : Prop where
  /-- Underlying closed-interval representation. -/
  toIsClosedIntervalRepr : IsClosedIntervalRepr G l r
  /-- Left endpoints are pairwise distinct. -/
  injective_left : Function.Injective l
  /-- Right endpoints are pairwise distinct. -/
  injective_right : Function.Injective r
  /-- No left endpoint equals any right endpoint. -/
  left_ne_right : ∀ u v : V, l u ≠ r v

theorem IsDistinctEndpointRepr.lt {V α : Type*} [LinearOrder α]
    {G : _root_.SimpleGraph V} {l r : V → α} (h : IsDistinctEndpointRepr G l r) (v : V) :
    l v < r v :=
  lt_of_le_of_ne (h.toIsClosedIntervalRepr.le v) (h.left_ne_right v v)

/-- The intersection graph of closed intervals `[l v, r v]` on `V`. -/
@[expose, nolint defsWithUnderscore]
def closedIntervalGraph {V α : Type*} [LinearOrder α] (l r : V → α) :
    _root_.SimpleGraph V where
  Adj u v := u ≠ v ∧ l u ≤ r v ∧ l v ≤ r u
  symm := ⟨fun _ _ ⟨hne, h1, h2⟩ => ⟨hne.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

theorem isClosedIntervalRepr_closedIntervalGraph {V α : Type*} [LinearOrder α]
    {l r : V → α} (hle : ∀ v : V, l v ≤ r v) :
    IsClosedIntervalRepr (closedIntervalGraph l r) l r where
  le := hle
  adj_iff := fun {u v} huv => by
    change (u ≠ v ∧ l u ≤ r v ∧ l v ≤ r u) ↔ _
    simp only [huv, ne_eq, not_false_eq_true, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      rcases le_total (l u) (l v) with hlu | hlv
      · exact ⟨l v, ⟨hlu, h2⟩, ⟨le_rfl, hle v⟩⟩
      · exact ⟨l u, ⟨le_rfl, hle u⟩, ⟨hlv, h1⟩⟩
    · rintro ⟨x, ⟨hlu, hru⟩, ⟨hlv, hrv⟩⟩
      exact ⟨hlu.trans hrv, hlv.trans hru⟩

/-- A simple graph `G` is an **interval graph** if it admits a closed-interval representation
`[l v, r v] ⊆ ℝ`. -/
@[expose, nolint defsWithUnderscore]
def IsIntervalGraph {V : Type*} (G : _root_.SimpleGraph V) : Prop :=
  ∃ l r : V → ℝ, IsClosedIntervalRepr G l r

theorem IsClosedIntervalRepr.isIntervalGraph_of_nat {V : Type*} {G : _root_.SimpleGraph V}
    {l r : V → ℕ} (h : IsClosedIntervalRepr G l r) : IsIntervalGraph G :=
  ⟨fun v => (l v : ℝ), fun v => (r v : ℝ),
    { le := fun v => Nat.cast_le.mpr (h.le v)
      adj_iff := fun {u v} huv => by
        rw [h.adj_iff_le huv]
        constructor
        · rintro ⟨h1, h2⟩
          rcases le_total (l u) (l v) with hlu | hlv
          · exact ⟨(l v : ℝ), ⟨Nat.cast_le.mpr hlu, Nat.cast_le.mpr h2⟩,
              ⟨le_rfl, Nat.cast_le.mpr (h.le v)⟩⟩
          · exact ⟨(l u : ℝ), ⟨le_rfl, Nat.cast_le.mpr (h.le u)⟩,
              ⟨Nat.cast_le.mpr hlv, Nat.cast_le.mpr h1⟩⟩
        · rintro ⟨x, ⟨hlu, hru⟩, ⟨hlv, hrv⟩⟩
          exact ⟨Nat.cast_le.mp (hlu.trans hrv), Nat.cast_le.mp (hlv.trans hru)⟩ }⟩

/-- Canonical tie-breaking perturbation of left endpoints on `Fin n`. -/
@[expose, nolint defsWithUnderscore]
def perturbEndpointLeft {n : ℕ} (l : Fin n → ℕ) (i : Fin n) : ℕ :=
  (2 * n + 2) * l i + (n - 1 - i.1)

/-- Canonical tie-breaking perturbation of right endpoints on `Fin n`. -/
@[expose, nolint defsWithUnderscore]
def perturbEndpointRight {n : ℕ} (r : Fin n → ℕ) (i : Fin n) : ℕ :=
  (2 * n + 2) * r i + (n + 1 + i.1)

private theorem perturbEndpoint_le_iff {n : ℕ} (a b : ℕ) (i j : Fin n) :
    (2 * n + 2) * a + (n - 1 - i.1) ≤ (2 * n + 2) * b + (n + 1 + j.1) ↔ a ≤ b := by
  have hi := i.2
  have hj := j.2
  constructor
  · intro h
    by_contra hlt
    have hba : b + 1 ≤ a := Nat.lt_of_not_ge hlt
    have hmul : (2 * n + 2) * b + (2 * n + 2) ≤ (2 * n + 2) * a := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hba
    omega
  · intro h
    have hmul : (2 * n + 2) * a ≤ (2 * n + 2) * b := Nat.mul_le_mul_left _ h
    omega

theorem isDistinctEndpointRepr_perturbEndpoint {n : ℕ} {G : _root_.SimpleGraph (Fin n)}
    {l r : Fin n → ℕ} (h : IsClosedIntervalRepr G l r) :
    IsDistinctEndpointRepr G (perturbEndpointLeft l) (perturbEndpointRight r) where
  toIsClosedIntervalRepr :=
    { le := fun i => (perturbEndpoint_le_iff (l i) (r i) i i).mpr (h.le i)
      adj_iff := fun {i j} hij => by
        rw [h.adj_iff_le hij]
        have h1 := perturbEndpoint_le_iff (l i) (r j) i j
        have h2 := perturbEndpoint_le_iff (l j) (r i) j i
        constructor
        · rintro ⟨hij1, hij2⟩
          have h1' : perturbEndpointLeft l i ≤ perturbEndpointRight r j := h1.mpr hij1
          have h2' : perturbEndpointLeft l j ≤ perturbEndpointRight r i := h2.mpr hij2
          rcases le_total (perturbEndpointLeft l i) (perturbEndpointLeft l j) with hle | hle
          · exact ⟨perturbEndpointLeft l j, ⟨hle, h2'⟩,
              ⟨le_rfl, (perturbEndpoint_le_iff (l j) (r j) j j).mpr (h.le j)⟩⟩
          · exact ⟨perturbEndpointLeft l i,
              ⟨le_rfl, (perturbEndpoint_le_iff (l i) (r i) i i).mpr (h.le i)⟩, ⟨hle, h1'⟩⟩
        · rintro ⟨x, ⟨hli, hri⟩, ⟨hlj, hrj⟩⟩
          exact ⟨h1.mp (hli.trans hrj), h2.mp (hlj.trans hri)⟩ }
  injective_left := fun i j heq => by
    dsimp only [perturbEndpointLeft] at heq
    have hi := i.2; have hj := j.2
    have hq : l i = l j := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : (2 * n + 2) * l i + (2 * n + 2) ≤ (2 * n + 2) * l j := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
        omega
      · have : (2 * n + 2) * l j + (2 * n + 2) ≤ (2 * n + 2) * l i := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
        omega
    rw [hq] at heq
    exact Fin.ext (by omega)
  injective_right := fun i j heq => by
    dsimp only [perturbEndpointRight] at heq
    have hi := i.2; have hj := j.2
    have hq : r i = r j := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : (2 * n + 2) * r i + (2 * n + 2) ≤ (2 * n + 2) * r j := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
        omega
      · have : (2 * n + 2) * r j + (2 * n + 2) ≤ (2 * n + 2) * r i := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
        omega
    rw [hq] at heq
    exact Fin.ext (by omega)
  left_ne_right := fun i j heq => by
    dsimp only [perturbEndpointLeft, perturbEndpointRight] at heq
    have hi := i.2; have hj := j.2
    rcases lt_trichotomy (l i) (r j) with hlt | he | hgt
    · have : (2 * n + 2) * l i + (2 * n + 2) ≤ (2 * n + 2) * r j := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
      omega
    · rw [he] at heq; omega
    · have : (2 * n + 2) * r j + (2 * n + 2) ≤ (2 * n + 2) * l i := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hgt
      omega

theorem IsIntervalGraph.exists_nat_isDistinctEndpointRepr {V : Type*} [Finite V]
    {G : _root_.SimpleGraph V} (hG : IsIntervalGraph G) :
    ∃ l r : V → ℕ, IsDistinctEndpointRepr G l r := by
  classical
  cases nonempty_fintype V
  obtain ⟨lR, rR, hR⟩ := hG
  let S : Finset ℝ := Finset.univ.image lR ∪ Finset.univ.image rR
  let rk : ℝ → ℕ := fun x => (S.filter (· < x)).card
  have hrk_le : ∀ {x y : ℝ}, x ∈ S → y ∈ S → (rk x ≤ rk y ↔ x ≤ y) := by
    intro x y hx hy
    constructor
    · intro hle
      by_contra hnot
      have hyx : y < x := lt_of_not_ge hnot
      have hss : S.filter (· < y) ⊂ S.filter (· < x) :=
        (Finset.ssubset_iff_of_subset fun z hz => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans hyx⟩).mpr
          ⟨y, Finset.mem_filter.mpr ⟨hy, hyx⟩, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
      exact Nat.not_lt.mpr hle (Finset.card_lt_card hss)
    · intro hxy
      exact Finset.card_le_card fun z hz => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans_le hxy⟩
  have hlS : ∀ v : V, lR v ∈ S := fun v =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have hrS : ∀ v : V, rR v ∈ S := fun v =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let l₀ : Fin (Fintype.card V) → ℕ := fun i => rk (lR (e i))
  let r₀ : Fin (Fintype.card V) → ℕ := fun i => rk (rR (e i))
  let G₀ : _root_.SimpleGraph (Fin (Fintype.card V)) :=
    { Adj := fun i j => G.Adj (e i) (e j)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩ }
  have h0 : IsClosedIntervalRepr G₀ l₀ r₀ :=
    { le := fun i => (hrk_le (hlS _) (hrS _)).mpr (hR.le (e i))
      adj_iff := fun {i j} hij => by
        change G.Adj (e i) (e j) ↔ _
        rw [hR.adj_iff_le (e.injective.ne hij),
          ← hrk_le (hlS (e i)) (hrS (e j)), ← hrk_le (hlS (e j)) (hrS (e i))]
        change (l₀ i ≤ r₀ j ∧ l₀ j ≤ r₀ i) ↔ _
        constructor
        · rintro ⟨h1, h2⟩
          rcases le_total (l₀ i) (l₀ j) with hli | hlj
          · exact ⟨l₀ j, ⟨hli, h2⟩, ⟨le_rfl, (hrk_le (hlS _) (hrS _)).mpr (hR.le (e j))⟩⟩
          · exact ⟨l₀ i, ⟨le_rfl, (hrk_le (hlS _) (hrS _)).mpr (hR.le (e i))⟩, ⟨hlj, h1⟩⟩
        · rintro ⟨x, ⟨hli, hri⟩, ⟨hlj, hrj⟩⟩
          exact ⟨hli.trans hrj, hlj.trans hri⟩ }
  have hd := isDistinctEndpointRepr_perturbEndpoint h0
  refine ⟨fun v => perturbEndpointLeft l₀ (e.symm v),
    fun v => perturbEndpointRight r₀ (e.symm v), ?_⟩
  exact
    { toIsClosedIntervalRepr :=
        { le := fun v => hd.toIsClosedIntervalRepr.le (e.symm v)
          adj_iff := fun {u v} huv => by
            have he := hd.toIsClosedIntervalRepr.adj_iff (e.symm.injective.ne huv)
            change G.Adj (e (e.symm u)) (e (e.symm v)) ↔ _ at he
            simpa only [Equiv.apply_symm_apply] using he }
      injective_left := fun u v heq => e.symm.injective (hd.injective_left heq)
      injective_right := fun u v heq => e.symm.injective (hd.injective_right heq)
      left_ne_right := fun u v => hd.left_ne_right (e.symm u) (e.symm v) }

/-! ### 1. Interval sums, spans, proper defenses, and Observations 2 and 3 -/

section ProperAndSpan
variable {V α : Type*} [LinearOrder α]

/-- The union `sum(Y) = ⋃_{v ∈ Y} [l(v), r(v)]` of representing intervals
(`defensive_domination.tex:397`). -/
@[nolint defsWithUnderscore] def intervalSum (l r : V → α) (Y : Finset V) : Set α :=
  ⋃ v ∈ Y, Set.Icc (l v) (r v)

/-- Membership in `intervalSum l r Y`. -/
@[simp]
theorem mem_intervalSum_iff {l r : V → α} {Y : Finset V} {x : α} :
    x ∈ intervalSum l r Y ↔ ∃ v ∈ Y, x ∈ Set.Icc (l v) (r v) := by
  simp only [intervalSum, Set.mem_iUnion, exists_prop]

/-- The interval sum of `∅` is empty. -/
@[simp] theorem intervalSum_empty (l r : V → α) : intervalSum l r ∅ = ∅ := by
  simp [intervalSum]

/-- Monotonicity of `intervalSum` with respect to subset inclusion. -/
theorem intervalSum_mono (l r : V → α) {Y₁ Y₂ : Finset V} (h : Y₁ ⊆ Y₂) :
    intervalSum l r Y₁ ⊆ intervalSum l r Y₂ := fun _ hx =>
  let ⟨v, hv, hxv⟩ := mem_intervalSum_iff.mp hx
  mem_intervalSum_iff.mpr ⟨v, h hv, hxv⟩

/-- The closed convex hull `span(Y) = [min_{v ∈ Y} l(v), max_{v ∈ Y} r(v)]` of a nonempty vertex
finset `Y`, and `∅` when `Y = ∅` (`defensive_domination.tex:398`). -/
@[nolint defsWithUnderscore]
noncomputable def intervalSpan (l r : V → α) (Y : Finset V) : Set α := by
  classical exact if h : Y.Nonempty then Set.Icc (Y.inf' h l) (Y.sup' h r) else ∅

/-- The interval span of `∅` is empty. -/
@[simp] theorem intervalSpan_empty (l r : V → α) : intervalSpan l r ∅ = ∅ := by
  simp [intervalSpan]

/-- Explicit closed-interval formula for `intervalSpan` on a nonempty finset. -/
theorem intervalSpan_of_nonempty (l r : V → α) {Y : Finset V} (hY : Y.Nonempty) :
    intervalSpan l r Y = Set.Icc (Y.inf' hY l) (Y.sup' hY r) := by
  simp [intervalSpan, hY]

/-- Every interval sum is contained in its interval span: `sum(Y) ⊆ span(Y)`. -/
theorem intervalSum_subset_intervalSpan (l r : V → α) (Y : Finset V) :
    intervalSum l r Y ⊆ intervalSpan l r Y := fun _ hx => by
  obtain ⟨v, hv, hlv, hrv⟩ := mem_intervalSum_iff.mp hx
  rw [intervalSpan_of_nonempty l r ⟨v, hv⟩]
  exact ⟨(Y.inf'_le l hv).trans hlv, hrv.trans (Y.le_sup' r hv)⟩

/-- Globally inclusion-maximal representing interval `[l v, r v]` among `{[l u, r u] | u : V}`. -/
@[nolint defsWithUnderscore] def IsMaximalInterval (l r : V → α) (v : V) : Prop :=
  ∀ u : V, ¬ (Set.Icc (l v) (r v) ⊂ Set.Icc (l u) (r u))

/-- A multiset `D` of vertices is **proper** under `(l, r)` if no interval representing a member of
`D` is strictly contained in an interval representing another member of `D`
(`defensive_domination.tex:384–386`). -/
@[nolint defsWithUnderscore] def IsProperMultiset (l r : V → α) (D : Multiset V) : Prop :=
  ∀ u ∈ D, ∀ v ∈ D, ¬ (Set.Icc (l u) (r u) ⊂ Set.Icc (l v) (r v))

/-- The empty multiset is proper. -/
@[simp] theorem isProperMultiset_zero (l r : V → α) : IsProperMultiset l r 0 :=
  fun _ h => nomatch h

/-- Sub-multisets of a proper multiset are proper. -/
theorem IsProperMultiset.mono {l r : V → α} {D₁ D₂ : Multiset V} (hD : D₁ ≤ D₂)
    (h : IsProperMultiset l r D₂) : IsProperMultiset l r D₁ :=
  fun u hu v hv => h u (Multiset.mem_of_le hD hu) v (Multiset.mem_of_le hD hv)

/-- Any multiset supported on globally inclusion-maximal intervals is proper. -/
theorem isProperMultiset_of_forall_isMaximalInterval {l r : V → α} {D : Multiset V}
    (hmax : ∀ v ∈ D, IsMaximalInterval l r v) : IsProperMultiset l r D :=
  fun u hu _ _ => hmax u hu _

/-- A finite set `Y` of vertices is **proper** under `(l, r)` if `Y.val` is proper. -/
@[nolint defsWithUnderscore] def IsProperFinset (l r : V → α) (Y : Finset V) : Prop :=
  IsProperMultiset l r Y.val

private theorem closedNbrSet_subset_of_Icc_subset {G : _root_.SimpleGraph V} {l r : V → α}
    (hlr : IsClosedIntervalRepr G l r) {u v : V}
    (hsub : Set.Icc (l u) (r u) ⊆ Set.Icc (l v) (r v)) :
    closedNbrSet G u ⊆ closedNbrSet G v := fun w hw => by
  by_cases hvw : w = v
  · exact hvw ▸ self_mem_closedNbrSet G v
  · rcases mem_closedNbrSet.mp hw with rfl | hadj
    · exact mem_closedNbrSet.mpr (.inr ((hlr.adj_iff (Ne.symm hvw)).mpr
        ⟨l w, hsub ⟨le_rfl, hlr.le w⟩, le_rfl, hlr.le w⟩))
    · obtain ⟨x, hxu, hxw⟩ := (hlr.adj_iff hadj.ne).mp hadj
      exact mem_closedNbrSet.mpr (.inr ((hlr.adj_iff (Ne.symm hvw)).mpr ⟨x, hsub hxu, hxw⟩))

private theorem exists_isMaximalInterval_superset [Finite V] (l r : V → α) (u : V) :
    ∃ v : V, Set.Icc (l u) (r u) ⊆ Set.Icc (l v) (r v) ∧ IsMaximalInterval l r v := by
  classical
  cases nonempty_fintype V
  let subCnt : V → ℕ := fun w =>
    (Finset.univ.filter fun z : V => Set.Icc (l z) (r z) ⊆ Set.Icc (l w) (r w)).card
  let S : Finset V := Finset.univ.filter fun w => Set.Icc (l u) (r u) ⊆ Set.Icc (l w) (r w)
  obtain ⟨v, hvS, hvMax⟩ := Finset.exists_max_image S subCnt
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, Set.Subset.rfl⟩⟩
  refine ⟨v, (Finset.mem_filter.mp hvS).2, fun w hssub => ?_⟩
  have hwS : w ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hvS).2.trans hssub.1⟩
  have hsub_flt : (Finset.univ.filter fun z : V => Set.Icc (l z) (r z) ⊆ Set.Icc (l v) (r v)) ⊂
      Finset.univ.filter fun z : V => Set.Icc (l z) (r z) ⊆ Set.Icc (l w) (r w) := by
    rw [Finset.ssubset_iff_of_subset fun z hz => Finset.mem_filter.mpr
      ⟨Finset.mem_univ z, (Finset.mem_filter.mp hz).2.trans hssub.1⟩]
    exact ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, Set.Subset.rfl⟩,
      fun hwv => hssub.2 (Finset.mem_filter.mp hwv).2⟩
  exact Nat.not_lt.mpr (hvMax w hwS) (Finset.card_lt_card hsub_flt)

/-- Strengthened **Observation 2** (`defensive_domination.tex:387`): every
multiset defense `D` on a finite interval graph can be replaced by a multiset defense `D'` of equal
cardinality supported entirely on globally inclusion-maximal intervals that counters every attack
countered by `D`. -/
theorem exists_isMaximalInterval_counters [Finite V] {G : _root_.SimpleGraph V} {l r : V → α}
    (hlr : IsClosedIntervalRepr G l r) (D : Multiset V) :
    ∃ D' : Multiset V, (∀ v ∈ D', IsMaximalInterval l r v) ∧ IsProperMultiset l r D' ∧
      D'.card = D.card ∧ ∀ A : Finset V, MultisetCounters G D A → MultisetCounters G D' A := by
  choose φ hφ_sub hφ_max using exists_isMaximalInterval_superset l r
  have hmax : ∀ v ∈ D.map φ, IsMaximalInterval l r v := fun v hv => by
    obtain ⟨u, _, rfl⟩ := Multiset.mem_map.mp hv; exact hφ_max u
  refine ⟨D.map φ, hmax, isProperMultiset_of_forall_isMaximalInterval hmax,
    Multiset.card_map φ D, fun A ⟨g, hnbr, hle⟩ => ⟨φ ∘ g, fun a => ?_, ?_⟩⟩
  · have ha_mem : (a : V) ∈ closedNbrSet G (g a) := mem_closedNbrSet.mpr
      ((mem_closedNbrSet.mp (hnbr a)).elim (fun h => .inl h.symm) fun h => .inr h.symm)
    exact mem_closedNbrSet.mpr
      ((mem_closedNbrSet.mp (closedNbrSet_subset_of_Icc_subset hlr (hφ_sub (g a)) ha_mem)).elim
        (fun h => .inl h.symm) fun h => .inr h.symm)
  · rw [← Multiset.map_map]; exact Multiset.map_le_map hle

/-- **Observation 2** (`defensive_domination.tex:387`): for every multiset
defense `D` in a finite interval graph `G`, there exists a proper multiset defense `D'` of the same
cardinality countering all attacks countered by `D`. -/
theorem exists_isProperMultiset_counters [Finite V] {G : _root_.SimpleGraph V} {l r : V → α}
    (hlr : IsClosedIntervalRepr G l r) (D : Multiset V) :
    ∃ D' : Multiset V, IsProperMultiset l r D' ∧ D'.card = D.card ∧
      ∀ A : Finset V, MultisetCounters G D A → MultisetCounters G D' A :=
  let ⟨D', _, hprop, hcard, hcnt⟩ := exists_isMaximalInterval_counters hlr D
  ⟨D', hprop, hcard, hcnt⟩

/-- Every `k`-defensive dominating multiset `D` on a finite interval graph admits a proper
`k`-defensive dominating multiset `D'` of equal cardinality (`defensive_domination.tex:387–394`). -/
theorem exists_isProperMultiset_isDefensiveDominatingMultiset [Finite V] {G : _root_.SimpleGraph V}
    {l r : V → α} (hlr : IsClosedIntervalRepr G l r) {k : ℕ} {D : Multiset V}
    (hD : IsDefensiveDominatingMultiset G k D) :
    ∃ D' : Multiset V, IsProperMultiset l r D' ∧ D'.card = D.card ∧
      IsDefensiveDominatingMultiset G k D' :=
  let ⟨D', hprop, hcard, hcnt⟩ := exists_isProperMultiset_counters hlr D
  ⟨D', hprop, hcard, fun A hA => hcnt A (hD A hA)⟩

/-- Closed-neighborhood membership characterization via `intervalSum`. -/
theorem mem_closedNbrFinset_iff_inter_intervalSum [Fintype V]
    {G : _root_.SimpleGraph V} {l r : V → α} (hlr : IsClosedIntervalRepr G l r)
    (A : Finset V) (d : V) :
    d ∈ closedNbrFinset G A ↔ (Set.Icc (l d) (r d) ∩ intervalSum l r A).Nonempty := by
  rw [mem_closedNbrFinset]
  constructor
  · rintro ⟨a, ha, rfl | hadj⟩
    · exact ⟨l d, ⟨le_rfl, hlr.le d⟩, mem_intervalSum_iff.mpr ⟨d, ha, le_rfl, hlr.le d⟩⟩
    · obtain ⟨x, hxa, hxd⟩ := (hlr.adj_iff hadj.ne).mp hadj
      exact ⟨x, hxd, mem_intervalSum_iff.mpr ⟨a, ha, hxa⟩⟩
  · rintro ⟨x, hxd, hxsum⟩
    obtain ⟨a, ha, hxa⟩ := mem_intervalSum_iff.mp hxsum
    refine ⟨a, ha, ?_⟩
    by_cases hda : d = a
    · exact .inl hda
    · exact .inr ((hlr.adj_iff (Ne.symm hda)).mpr ⟨x, hxa, hxd⟩)

/-- Inclusion of interval unions implies inclusion of closed neighborhoods in an interval graph. -/
theorem closedNbrFinset_subset_of_intervalSum_subset [Fintype V]
    {G : _root_.SimpleGraph V} {l r : V → α} (hlr : IsClosedIntervalRepr G l r)
    {A₁ A₂ : Finset V} (hsum : intervalSum l r A₂ ⊆ intervalSum l r A₁) :
    closedNbrFinset G A₂ ⊆ closedNbrFinset G A₁ := fun d hd =>
  let ⟨x, hxd, hxsum⟩ := (mem_closedNbrFinset_iff_inter_intervalSum hlr A₂ d).mp hd
  (mem_closedNbrFinset_iff_inter_intervalSum hlr A₁ d).mpr ⟨x, hxd, hsum hxsum⟩

/-- **Observation 3 (multiset variant)** (`defensive_domination.tex:402`): if
`count_D(N_G[A₁]) < |A₁| ≤ |A₂|` and `sum(A₂) ⊆ sum(A₁)`, then `count_D(N_G[A₂]) < |A₂|`. -/
theorem multisetCount_closedNbr_lt_of_intervalSum_subset [Fintype V]
    {G : _root_.SimpleGraph V} {l r : V → α} (hlr : IsClosedIntervalRepr G l r) (D : Multiset V)
    {A₁ A₂ : Finset V} (hlt : multisetCount D (closedNbrFinset G A₁) < A₁.card)
    (hcard : A₁.card ≤ A₂.card) (hsum : intervalSum l r A₂ ⊆ intervalSum l r A₁) :
    multisetCount D (closedNbrFinset G A₂) < A₂.card :=
  ((multisetCount_mono_right D
    (closedNbrFinset_subset_of_intervalSum_subset hlr hsum)).trans_lt hlt).trans_le hcard

/-- **Observation 3 (set variant)** (`defensive_domination.tex:402`). -/
theorem setCount_closedNbr_lt_of_intervalSum_subset [Fintype V]
    {G : _root_.SimpleGraph V} {l r : V → α} (hlr : IsClosedIntervalRepr G l r) (D A₁ A₂ : Finset V)
    (hlt : setCount D (closedNbrFinset G A₁) < A₁.card)
    (hcard : A₁.card ≤ A₂.card) (hsum : intervalSum l r A₂ ⊆ intervalSum l r A₁) :
    setCount D (closedNbrFinset G A₂) < A₂.card := by
  rw [← multisetCount_coe] at hlt ⊢
  exact multisetCount_closedNbr_lt_of_intervalSum_subset hlr D.val hlt hcard hsum

end ProperAndSpan

/-! ### 2. Blocks and Lemma 3 (`defensive_domination.tex:411–471`) -/

section BlocksAndLemma3
variable {V α : Type*} [LinearOrder α]

/-- In a distinct-endpoint representation, `u ∈ N_G[v]` holds iff `l u < r v ∧ l v < r u`. -/
theorem mem_closedNbrSet_iff_of_distinct {G : _root_.SimpleGraph V} {l r : V → α}
    (h : IsDistinctEndpointRepr G l r) {u v : V} :
    u ∈ closedNbrSet G v ↔ l u < r v ∧ l v < r u := by
  rw [mem_closedNbrSet]
  by_cases huv : u = v
  · subst huv; simp [h.lt u]
  · rw [or_iff_right huv, h.toIsClosedIntervalRepr.adj_iff_le (Ne.symm huv)]
    exact ⟨fun ⟨h1, h2⟩ => ⟨lt_of_le_of_ne h2 (h.left_ne_right u v),
        lt_of_le_of_ne h1 (h.left_ne_right v u)⟩,
      fun ⟨h1, h2⟩ => ⟨h2.le, h1.le⟩⟩

/-- On distinct-endpoint representations, two globally inclusion-maximal intervals satisfy
`l u < l v ↔ r u < r v`. -/
theorem lt_left_iff_lt_right_of_isMaximalInterval {G : _root_.SimpleGraph V} {l r : V → α}
    (hlr : IsDistinctEndpointRepr G l r) {u v : V}
    (hu : IsMaximalInterval l r u) (hv : IsMaximalInterval l r v) : l u < l v ↔ r u < r v := by
  constructor
  · intro hlt
    have hne : u ≠ v := fun heq => by subst heq; exact lt_irrefl _ hlt
    rcases lt_or_gt_of_ne (hlr.injective_right.ne hne) with h | h
    · exact h
    · exact (hv u ⟨fun z hz => ⟨hlt.le.trans hz.1, hz.2.trans h.le⟩,
        fun hs => lt_irrefl (l u) (hlt.trans_le (hs ⟨le_rfl, (hlr.lt u).le⟩).1)⟩).elim
  · intro hrlt
    have hne : u ≠ v := fun heq => by subst heq; exact lt_irrefl _ hrlt
    rcases lt_or_gt_of_ne (hlr.injective_left.ne hne) with h | h
    · exact h
    · exact (hu v ⟨fun z hz => ⟨h.le.trans hz.1, hz.2.trans hrlt.le⟩,
        fun hs => lt_irrefl (l v) (h.trans_le (hs ⟨le_rfl, (hlr.lt v).le⟩).1)⟩).elim

/-- The set `V_x = {v ∈ V : r(v) ≤ x}` of vertices whose intervals lie completely to the left of
`x` (`defensive_domination.tex:411`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def verticesLeftOf [Fintype V] (r : V → α) (x : α) : Finset V := by
  classical exact Finset.univ.filter fun v => r v ≤ x

/-- Membership in `verticesLeftOf r x`. -/
@[simp]
theorem mem_verticesLeftOf_iff [Fintype V] {r : V → α} {x : α} {v : V} :
    v ∈ verticesLeftOf r x ↔ r v ≤ x := by
  classical simp [verticesLeftOf]

/-- Monotonicity of `verticesLeftOf r` in the threshold `x`. -/
theorem verticesLeftOf_mono [Fintype V] (r : V → α) {x y : α} (hxy : x ≤ y) :
    verticesLeftOf r x ⊆ verticesLeftOf r y := fun _ hv =>
  mem_verticesLeftOf_iff.mpr ((mem_verticesLeftOf_iff.mp hv).trans hxy)

/-- The **`i`-th block** `B_{x, i}` at `x`: the `i` vertices of `V_x` with the largest left
endpoints `l(v)` (`defensive_domination.tex:412–414`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def intervalBlock [Fintype V] (l r : V → α) (x : α) (i : ℕ) :
    Finset V := by
  classical exact (verticesLeftOf r x).filter fun v =>
    ((verticesLeftOf r x).filter fun u => l v < l u).card < i

/-- Membership in `intervalBlock l r x i`. -/
theorem mem_intervalBlock_iff [Fintype V] {l r : V → α} {x : α} {i : ℕ} {v : V} :
    v ∈ intervalBlock l r x i ↔
      r v ≤ x ∧
        (by classical exact ((verticesLeftOf r x).filter fun u => l v < l u).card) < i := by
  classical simp [intervalBlock]

/-- The `0`-th block `B_{x, 0}` is empty. -/
@[simp]
theorem intervalBlock_zero [Fintype V] (l r : V → α) (x : α) :
    intervalBlock l r x 0 = ∅ := by
  ext v; simp [mem_intervalBlock_iff]

/-- Nesting `B_{x, i} ⊆ B_{x, i + 1}` (`defensive_domination.tex:413`). -/
theorem intervalBlock_subset_succ [Fintype V] (l r : V → α) (x : α) (i : ℕ) :
    intervalBlock l r x i ⊆ intervalBlock l r x (i + 1) := fun _ hv =>
  let ⟨hrv, hlt⟩ := mem_intervalBlock_iff.mp hv
  mem_intervalBlock_iff.mpr ⟨hrv, Nat.lt_succ_of_lt hlt⟩

/-- Upward closure of `B_{x, i}` in `l` within `V_x`. -/
theorem mem_intervalBlock_of_le_left [Fintype V] {l r : V → α} {x : α} {i : ℕ} {v w : V}
    (hv : v ∈ intervalBlock l r x i) (hw : w ∈ verticesLeftOf r x) (hl : l v ≤ l w) :
    w ∈ intervalBlock l r x i := by
  classical
  refine mem_intervalBlock_iff.mpr ⟨mem_verticesLeftOf_iff.mp hw, lt_of_le_of_lt
    (Finset.card_le_card fun u hu => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hu).1, hl.trans_lt (Finset.mem_filter.mp hu).2⟩)
    (mem_intervalBlock_iff.mp hv).2⟩

private theorem injective_orderRank_finset {S : Finset V} {f : V → α} (hf : Function.Injective f) :
    let rk : S → Fin S.card := fun v => by
      classical refine ⟨(S.filter fun u => f v.1 < f u).card, Finset.card_lt_card
        ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ S)).mpr
          ⟨v.1, v.2, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩)⟩
    Function.Bijective rk := by
  classical
  intro rk
  refine (Fintype.bijective_iff_injective_and_card rk).mpr ⟨fun v₁ v₂ heq => ?_, by simp⟩
  by_contra hne
  have hval : (rk v₁).1 = (rk v₂).1 := congrArg Fin.val heq
  rcases lt_or_gt_of_ne (hf.ne fun h => hne (Subtype.ext h)) with hlt | hgt
  · have hltc := Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset fun u hu => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hu).1, hlt.trans (Finset.mem_filter.mp hu).2⟩).mpr
        ⟨v₂.1, Finset.mem_filter.mpr ⟨v₂.2, hlt⟩, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩)
    dsimp only [rk] at hval; omega
  · have hltc := Finset.card_lt_card
      ((Finset.ssubset_iff_of_subset fun u hu => Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hu).1, hgt.trans (Finset.mem_filter.mp hu).2⟩).mpr
        ⟨v₁.1, Finset.mem_filter.mpr ⟨v₁.2, hgt⟩, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩)
    dsimp only [rk] at hval; omega

/-- When `l` is injective and `i ≤ |V_x|`, the block `B_{x, i}` has exact cardinality `i`. -/
theorem card_intervalBlock [Fintype V] {l r : V → α} (hl : Function.Injective l) (x : α)
    {i : ℕ} (hi : i ≤ (verticesLeftOf r x).card) : (intervalBlock l r x i).card = i := by
  classical
  let S := verticesLeftOf r x
  let e := Equiv.ofBijective _ (injective_orderRank_finset (S := S) hl)
  have hmap : intervalBlock l r x i =
      ((Finset.univ : Finset (Fin S.card)).filter fun k => k.1 < i).map
        (e.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩) := by
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Function.Embedding.coeFn_mk]
    refine ⟨fun hv => ?_, ?_⟩
    · obtain ⟨hrv, hlt⟩ := mem_intervalBlock_iff.mp hv
      exact ⟨e ⟨v, mem_verticesLeftOf_iff.mpr hrv⟩, hlt, by simp⟩
    · rintro ⟨k, hk, rfl⟩
      have hval : (S.filter fun u => l (e.symm k).1 < l u).card = k.1 :=
        congrArg Fin.val (e.apply_symm_apply k)
      exact mem_intervalBlock_iff.mpr ⟨mem_verticesLeftOf_iff.mp (e.symm k).2, hval.trans_lt hk⟩
  rw [hmap, Finset.card_map]
  refine (Finset.card_bij (fun k _ => k.1)
    (fun _ hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2) (fun _ _ _ _ h => Fin.ext h)
    fun m hm => ⟨⟨m, (Finset.mem_range.mp hm).trans_le hi⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩).trans
    (Finset.card_range i)

/-- Strict left-endpoint maximization of `B_{x, i}` among `i`-subsets of `V_x`
(`defensive_domination.tex:414`). -/
theorem lt_inf'_intervalBlock_of_ne [Fintype V] {l r : V → α} (hl : Function.Injective l)
    {x : α} {i : ℕ} {X : Finset V} (hXsub : X ⊆ verticesLeftOf r x) (hXcard : X.card = i)
    (hXne : X.Nonempty) (hne : X ≠ intervalBlock l r x i) :
    let hBne : (intervalBlock l r x i).Nonempty := by
      rw [← Finset.card_pos, card_intervalBlock hl x (hXcard ▸ Finset.card_le_card hXsub)]
      exact hXcard ▸ Finset.card_pos.mpr hXne
    X.inf' hXne l < (intervalBlock l r x i).inf' hBne l := by
  intro hBne; by_contra hnot_lt
  have hle : (intervalBlock l r x i).inf' hBne l ≤ X.inf' hXne l := not_lt.mp hnot_lt
  obtain ⟨b₀, hb₀, hb₀_eq⟩ := Finset.exists_mem_eq_inf' hBne l
  have hsubB : X ⊆ intervalBlock l r x i := fun a ha =>
    mem_intervalBlock_of_le_left hb₀ (hXsub ha) ((hb₀_eq ▸ hle).trans (X.inf'_le l ha))
  have hcardB : (intervalBlock l r x i).card ≤ X.card := by
    rw [card_intervalBlock hl x (hXcard ▸ Finset.card_le_card hXsub), hXcard]
  exact hne (Finset.eq_of_subset_of_card_le hsubB hcardB)

/-- A multiset `D` is a **`k`-block defense** of `G` under `(l, r)` if it counters every block
`B_{r(v₀), i}` for every `v₀ : V` and `1 ≤ i ≤ min (|V_{r(v₀)}|, k)`
(`defensive_domination.tex:416–418`). -/
@[nolint defsWithUnderscore]
def IsBlockDefense [Fintype V] (G : _root_.SimpleGraph V) (l r : V → α) (k : ℕ)
    (D : Multiset V) : Prop :=
  ∀ v₀ : V, ∀ i : ℕ, 1 ≤ i → i ≤ min (verticesLeftOf r (r v₀)).card k →
    MultisetCounters G D (intervalBlock l r (r v₀) i)

/-- Localized Hall-form block-defense lemma up to a right-endpoint threshold `y`
(`defensive_domination.tex:422–471`). -/
theorem card_le_multisetCount_of_forall_intervalBlock_le [Fintype V]
    {G : _root_.SimpleGraph V} {l r : V → α} (hlr : IsDistinctEndpointRepr G l r) {k : ℕ}
    {D : Multiset V} (hprop : IsProperMultiset l r D) {y : α}
    (hblk : ∀ v₀ : V, r v₀ ≤ y → ∀ i : ℕ, 1 ≤ i → i ≤ min (verticesLeftOf r (r v₀)).card k →
      i ≤ multisetCount D (closedNbrFinset G (intervalBlock l r (r v₀) i))) :
    ∀ A : Finset V, A ⊆ verticesLeftOf r y → A.card ≤ k →
      A.card ≤ multisetCount D (closedNbrFinset G A) := by
  classical
  intro A; generalize hm : A.card = m
  induction m using Nat.strong_induction_on generalizing A with
  | ind m ih =>
    intro hAy hAk
    rcases A.eq_empty_or_nonempty with rfl | hAne
    · dsimp only [Finset.card_empty] at hm; subst hm; exact Nat.zero_le _
    · by_contra hnot_le
      have hlt_cnt : multisetCount D (closedNbrFinset G A) < m := Nat.lt_of_not_ge hnot_le
      obtain ⟨w, hwA, hwMax⟩ := Finset.exists_max_image A r hAne
      let x := r w
      have hAx : A ⊆ verticesLeftOf r x := fun v hv => mem_verticesLeftOf_iff.mpr (hwMax v hv)
      have hm_vx : m ≤ (verticesLeftOf r x).card := hm ▸ Finset.card_le_card hAx
      let B := intervalBlock l r x m
      have hlt_AB : multisetCount D (closedNbrFinset G A) <
          multisetCount D (closedNbrFinset G B) :=
        hlt_cnt.trans_le (hblk w (mem_verticesLeftOf_iff.mp (hAy hwA)) m
          (hm ▸ Finset.card_pos.mpr hAne) (le_min hm_vx (hm ▸ hAk)))
      have hne_AB : A ≠ B := fun heq => lt_irrefl _ (heq ▸ hlt_AB)
      have hex_d : ∃ d ∈ D, d ∈ closedNbrFinset G B ∧ d ∉ closedNbrFinset G A := by
        by_contra hno; push Not at hno
        have hle_sum : multisetCount D (closedNbrFinset G B) ≤
            multisetCount D (closedNbrFinset G A) := by
          rw [multisetCount_eq_sum, multisetCount_eq_sum]
          refine (Finset.sum_subset Finset.inter_subset_left fun v hvB hvI => ?_).symm.le.trans
            (Finset.sum_le_sum_of_subset Finset.inter_subset_right)
          exact if hvD : v ∈ D then absurd (Finset.mem_inter.mpr ⟨hvB, hno v hvD hvB⟩) hvI
            else Multiset.count_eq_zero_of_notMem hvD
        exact Nat.not_lt.mpr hle_sum hlt_AB
      obtain ⟨d, hdD, hdB, hdNotA⟩ := hex_d
      let A₁ := A.filter fun v => r v < l d
      let A₂ := A.filter fun v => r d < l v
      have hpart : ∀ v ∈ A, r v < l d ∨ r d < l v := fun v hv => by
        have hn : d ∉ closedNbrSet G v := fun hmem =>
          hdNotA (mem_closedNbrFinset.mpr ⟨v, hv, mem_closedNbrSet.mp hmem⟩)
        rw [mem_closedNbrSet_iff_of_distinct hlr, not_and_or, not_lt, not_lt] at hn
        exact hn.imp (fun h1 => lt_of_le_of_ne h1 (hlr.left_ne_right d v).symm)
          fun h2 => lt_of_le_of_ne h2 (hlr.left_ne_right v d).symm
      have hA_union : A = A₁ ∪ A₂ := by
        ext v; simp only [A₁, A₂, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun hv => (hpart v hv).elim (fun h => .inl ⟨hv, h⟩) fun h => .inr ⟨hv, h⟩,
          fun h => h.elim And.left And.left⟩
      have hdisj : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun v hv₁ hv₂ =>
        lt_irrefl (l v) (((hlr.lt v).trans (Finset.mem_filter.mp hv₁).2).trans
          ((hlr.lt d).trans (Finset.mem_filter.mp hv₂).2))
      obtain ⟨b, hbB, hdb⟩ := mem_closedNbrFinset.mp hdB
      have hdb_lt := (mem_closedNbrSet_iff_of_distinct hlr).mp (mem_closedNbrSet.mpr hdb)
      have hw_in_A₂ : w ∈ A₂ := by
        rcases hpart w hwA with hlt_w | hgt_w
        · exact absurd (hlt_w.trans (hdb_lt.1.trans_le (mem_intervalBlock_iff.mp hbB).1))
            (lt_irrefl x)
        · exact Finset.mem_filter.mpr ⟨hwA, hgt_w⟩
      have hA₁_ne : A₁.Nonempty := by
        have hlt_inf := lt_inf'_intervalBlock_of_ne hlr.injective_left hAx hm hAne hne_AB
        obtain ⟨a₀, ha₀A, ha₀_eq⟩ := Finset.exists_mem_eq_inf' hAne l
        have hla₀ : l a₀ < r d := ((ha₀_eq ▸ hlt_inf).trans_le (B.inf'_le l hbB)).trans hdb_lt.2
        exact (hpart a₀ ha₀A).elim (fun h1 => ⟨a₀, Finset.mem_filter.mpr ⟨ha₀A, h1⟩⟩)
          fun h2 => absurd (hla₀.trans h2) (lt_irrefl _)
      have hcard_sum : m = A₁.card + A₂.card := by
        rw [← hm, hA_union, Finset.card_union_of_disjoint hdisj]
      have hA₁_pos := Finset.card_pos.mpr hA₁_ne
      have hA₂_pos := Finset.card_pos.mpr ⟨w, hw_in_A₂⟩
      have ih₁ := ih A₁.card (by omega) A₁ rfl ((Finset.filter_subset _ A).trans hAy) (by omega)
      have ih₂ := ih A₂.card (by omega) A₂ rfl ((Finset.filter_subset _ A).trans hAy) (by omega)
      have hsum_inter : multisetCount D (closedNbrFinset G A) +
          multisetCount D (closedNbrFinset G A₁ ∩ closedNbrFinset G A₂) =
          multisetCount D (closedNbrFinset G A₁) + multisetCount D (closedNbrFinset G A₂) := by
        simp only [hA_union, closedNbrFinset_union, multisetCount_eq_sum, Finset.sum_union_inter]
      have hinter_pos :
          0 < multisetCount D (closedNbrFinset G A₁ ∩ closedNbrFinset G A₂) := by omega
      have hex_d' : ∃ d' ∈ closedNbrFinset G A₁ ∩ closedNbrFinset G A₂, 0 < D.count d' := by
        by_contra hall0; push Not at hall0
        rw [multisetCount_eq_sum,
          Finset.sum_eq_zero fun z hz => Nat.eq_zero_of_le_zero (hall0 z hz)] at hinter_pos
        omega
      obtain ⟨d', hd'Inter, hd'Pos⟩ := hex_d'
      obtain ⟨hd'1, hd'2⟩ := Finset.mem_inter.mp hd'Inter
      obtain ⟨u₁, hu₁, hd'u₁⟩ := mem_closedNbrFinset.mp hd'1
      obtain ⟨u₂, hu₂, hd'u₂⟩ := mem_closedNbrFinset.mp hd'2
      have h1 : l d' < l d :=
        ((mem_closedNbrSet_iff_of_distinct hlr).mp (mem_closedNbrSet.mpr hd'u₁)).1.trans
          (Finset.mem_filter.mp hu₁).2
      have h2 : r d < r d' := (Finset.mem_filter.mp hu₂).2.trans
        ((mem_closedNbrSet_iff_of_distinct hlr).mp (mem_closedNbrSet.mpr hd'u₂)).2
      exact hprop d hdD d' (Multiset.count_pos.mp hd'Pos)
        ⟨fun z hz => ⟨h1.le.trans hz.1, hz.2.trans h2.le⟩,
          fun hsub => lt_irrefl (l d') (h1.trans_le (hsub ⟨le_rfl, (hlr.lt d').le⟩).1)⟩

/-- **Lemma 3** (`defensive_domination.tex:419`): every proper `k`-block
defense counters every `k`-attack in an interval graph represented with distinct endpoints. -/
theorem IsBlockDefense.isDefensiveDominatingMultiset [Fintype V] {G : _root_.SimpleGraph V}
    {l r : V → α} (hlr : IsDistinctEndpointRepr G l r) {k : ℕ} {D : Multiset V}
    (hprop : IsProperMultiset l r D) (hblk : IsBlockDefense G l r k D) :
    IsDefensiveDominatingMultiset G k D := by
  classical
  rw [isDefensiveDominatingMultiset_iff_hall]
  intro A hAk
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact Nat.zero_le _
  · obtain ⟨w, _, hwMax⟩ := Finset.exists_max_image A r hAne
    refine card_le_multisetCount_of_forall_intervalBlock_le hlr hprop
      (y := r w) (fun v₀ _ i hi₁ hi₂ => ?_) A
      (fun v hv => mem_verticesLeftOf_iff.mpr (hwMax v hv)) hAk
    have hcnt := (multisetCounters_iff_forall_subset G D (intervalBlock l r (r v₀) i)).mp
      (hblk v₀ i hi₁ hi₂) (intervalBlock l r (r v₀) i) Finset.Subset.rfl
    rwa [card_intervalBlock hlr.injective_left (r v₀) (le_min_iff.mp hi₂).1] at hcnt

end BlocksAndLemma3

/-! ### 3. Algorithm 1 (`greedyDefense`): correctness and minimum-cardinality optimality -/

section GreedyAlgorithm
variable {V α : Type*} [LinearOrder α]

/-- Strictly monotone rank `|{w ∈ V : f(w) < f(u)}|` of `u : V` under `f`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def endpointRank [Fintype V] (f : V → α) (u : V) : ℕ := by
  classical exact (Finset.univ.filter fun w => f w < f u).card

/-- Every endpoint rank is strictly less than `Fintype.card V`. -/
theorem endpointRank_lt_card [Fintype V] (f : V → α) (u : V) :
    endpointRank f u < Fintype.card V := by
  classical
  rw [endpointRank, ← Finset.card_univ]
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
    ⟨u, Finset.mem_univ u, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩)

/-- `endpointRank f` preserves and reflects strict inequalities. -/
theorem endpointRank_lt_iff [Fintype V] (f : V → α) {u v : V} :
    endpointRank f u < endpointRank f v ↔ f u < f v := by
  classical
  refine ⟨fun hlt => lt_of_not_ge fun hle => Nat.not_lt.mpr
    (Finset.card_le_card fun w hw => Finset.mem_filter.mpr
      ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.trans_le hle⟩) hlt, fun hlt => ?_⟩
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun w hw => Finset.mem_filter.mpr
    ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2.trans hlt⟩).mpr
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hlt⟩,
      fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩)

/-- When `f` is injective, `endpointRank f` is injective. -/
theorem endpointRank_injective [Fintype V] {f : V → α} (hf : Function.Injective f) :
    Function.Injective (endpointRank f) := fun u v heq => by
  by_contra hne
  rcases lt_or_gt_of_ne (hf.ne hne) with h | h <;>
    exact absurd ((endpointRank_lt_iff f).mpr h) (by omega)

/-- Equivalence `V ≃ Fin (Fintype.card V)` ordering `V` ascending by an injective map `f`
(`defensive_domination.tex:486`). -/
@[nolint defsWithUnderscore]
noncomputable def sortedEquiv [Fintype V] {f : V → α} (hf : Function.Injective f) :
    V ≃ Fin (Fintype.card V) :=
  Equiv.ofBijective (fun u => ⟨endpointRank f u, endpointRank_lt_card f u⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h => endpointRank_injective hf (congrArg Fin.val h),
        (Fintype.card_fin (Fintype.card V)).symm⟩)

/-- Underlying natural rank of `sortedEquiv hf u`. -/
@[simp]
theorem val_sortedEquiv [Fintype V] {f : V → α} (hf : Function.Injective f) (u : V) :
    (sortedEquiv hf u).1 = endpointRank f u := by simp [sortedEquiv]

private theorem lt_symm_sortedEquiv_iff [Fintype V] {f : V → α} (hf : Function.Injective f)
    {i j : Fin (Fintype.card V)} :
    f ((sortedEquiv hf).symm i) < f ((sortedEquiv hf).symm j) ↔ i < j := by
  rw [← endpointRank_lt_iff f]
  change (sortedEquiv hf ((sortedEquiv hf).symm i)).1 <
    (sortedEquiv hf ((sortedEquiv hf).symm j)).1 ↔ i < j
  rw [(sortedEquiv hf).apply_symm_apply, (sortedEquiv hf).apply_symm_apply]
  exact Fin.lt_def.symm

private theorem le_symm_sortedEquiv_iff [Fintype V] {f : V → α} (hf : Function.Injective f)
    {i j : Fin (Fintype.card V)} :
    f ((sortedEquiv hf).symm i) ≤ f ((sortedEquiv hf).symm j) ↔ i ≤ j := by
  rw [← not_lt, lt_symm_sortedEquiv_iff hf, not_lt]

private theorem card_verticesLeftOf_sortedEquiv_symm [Fintype V] {r : V → α}
    (hr : Function.Injective r) (idx : Fin (Fintype.card V)) :
    (verticesLeftOf r (r ((sortedEquiv hr).symm idx))).card = idx.1 + 1 := by
  classical
  have hbij : (verticesLeftOf r (r ((sortedEquiv hr).symm idx))).card =
      ((Finset.univ : Finset (Fin (Fintype.card V))).filter fun j => j ≤ idx).card := by
    refine Finset.card_bij (fun u _ => sortedEquiv hr u)
      (fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      (fun _ _ _ _ h => (sortedEquiv hr).injective h) fun j hj =>
        ⟨(sortedEquiv hr).symm j, mem_verticesLeftOf_iff.mpr
          ((le_symm_sortedEquiv_iff hr).mpr (Finset.mem_filter.mp hj).2),
          (sortedEquiv hr).apply_symm_apply j⟩
    rw [← le_symm_sortedEquiv_iff hr, Equiv.symm_apply_apply]
    exact mem_verticesLeftOf_iff.mp hu
  rw [hbij]
  refine (Finset.card_bij (fun j _ => j.1)
    (fun _ hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Fin.le_def.mp (Finset.mem_filter.mp hj).2)))
    (fun _ _ _ _ h => Fin.ext h) fun m hm => ?_).trans (Finset.card_range (idx.1 + 1))
  have hm_le : m ≤ idx.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  exact ⟨⟨m, hm_le.trans_lt idx.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm_le⟩, rfl⟩

/-- The unique defender `d : V` with `l d < r v` maximizing `r d` in a distinct-endpoint
representation (`defensive_domination.tex:489`, line 6 of Algorithm 1). -/
@[nolint defsWithUnderscore]
noncomputable def bestDefender [Fintype V] {G : _root_.SimpleGraph V} (l r : V → α)
    (hlr : IsDistinctEndpointRepr G l r) (v : V) : V := by
  classical
  exact (Finset.exists_max_image (Finset.univ.filter fun u : V => l u < r v) r
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlr.lt v⟩⟩).choose

/-- `bestDefender l r hlr v` satisfies `l d < r v`. -/
theorem bestDefender_left_lt [Fintype V] {G : _root_.SimpleGraph V} {l r : V → α}
    (hlr : IsDistinctEndpointRepr G l r) (v : V) : l (bestDefender l r hlr v) < r v := by
  classical
  exact (Finset.mem_filter.mp (Finset.exists_max_image (Finset.univ.filter fun u : V => l u < r v) r
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlr.lt v⟩⟩).choose_spec.1).2

/-- `bestDefender l r hlr v` maximizes `r u` over all `u` with `l u < r v`. -/
theorem bestDefender_right_ge_of_left_lt [Fintype V] {G : _root_.SimpleGraph V} {l r : V → α}
    (hlr : IsDistinctEndpointRepr G l r) (v : V) {u : V} (hu : l u < r v) :
    r u ≤ r (bestDefender l r hlr v) := by
  classical
  exact (Finset.exists_max_image (Finset.univ.filter fun w : V => l w < r v) r
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlr.lt v⟩⟩).choose_spec.2 u
    (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)

/-- Uniqueness characterization of `bestDefender l r hlr v`. -/
theorem bestDefender_eq_of_spec [Fintype V] {G : _root_.SimpleGraph V} {l r : V → α}
    (hlr : IsDistinctEndpointRepr G l r) (v d : V)
    (hld : l d < r v) (hmax : ∀ u : V, l u < r v → r u ≤ r d) :
    d = bestDefender l r hlr v :=
  hlr.injective_right (le_antisymm (bestDefender_right_ge_of_left_lt hlr v hld)
    (hmax _ (bestDefender_left_lt hlr v)))

/-- Every `bestDefender` interval is globally inclusion-maximal. -/
theorem isMaximalInterval_bestDefender [Fintype V] {G : _root_.SimpleGraph V} {l r : V → α}
    (hlr : IsDistinctEndpointRepr G l r) (v : V) :
    IsMaximalInterval l r (bestDefender l r hlr v) := fun u hssub => by
  let d := bestDefender l r hlr v
  have hne : u ≠ d := fun heq => hssub.2 (heq ▸ Set.Subset.rfl)
  have hlu : l u < r v := (hssub.1 ⟨le_rfl, (hlr.lt d).le⟩).1.trans_lt (bestDefender_left_lt hlr v)
  exact hne (hlr.injective_right (le_antisymm (bestDefender_right_ge_of_left_lt hlr v hlu)
    (hssub.1 ⟨(hlr.lt d).le, le_rfl⟩).2))

/-- Ordered list of `(v_i, m)` block queries scanned by **Algorithm 1**
(`defensive_domination.tex:486–488`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def greedyQueries [Fintype V] {G : _root_.SimpleGraph V} {l r : V → α}
    (hlr : IsDistinctEndpointRepr G l r) (k : ℕ) : List (V × ℕ) :=
  (List.finRange (Fintype.card V)).flatMap fun idx =>
    let v := (sortedEquiv hlr.injective_right).symm idx
    (List.range (min (idx.1 + 1) k)).map fun j => (v, j + 1)

/-- Single greedy step updating the defender list `acc` on block query `q = (v, m)`
(`defensive_domination.tex:489–491`, lines 6–8 of Algorithm 1). -/
@[expose, nolint defsWithUnderscore]
noncomputable def greedyStepList [Fintype V] (G : _root_.SimpleGraph V) (l r : V → α)
    (hlr : IsDistinctEndpointRepr G l r) (acc : List V) (q : V × ℕ) : List V := by
  classical
  let deficit := q.2 - multisetCount (↑acc : Multiset V)
    (closedNbrFinset G (intervalBlock l r (r q.1) q.2))
  exact acc ++ List.replicate deficit (bestDefender l r hlr q.1)

/-- Ordered list of defenders produced by **Algorithm 1** (`defensive_domination.tex:483`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def greedyDefenseList [Fintype V] (G : _root_.SimpleGraph V) (l r : V → α)
    (hlr : IsDistinctEndpointRepr G l r) (k : ℕ) : List V :=
  (greedyQueries hlr k).foldl (greedyStepList G l r hlr) []

/-- Multiset defense returned by **Algorithm 1** (`defensive_domination.tex:483`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def greedyDefense [Fintype V] (G : _root_.SimpleGraph V) (l r : V → α)
    (hlr : IsDistinctEndpointRepr G l r) (k : ℕ) : Multiset V :=
  ↑(greedyDefenseList G l r hlr k)

private theorem foldl_greedyStepList_prefix [Fintype V] (G : _root_.SimpleGraph V) (l r : V → α)
    (hlr : IsDistinctEndpointRepr G l r) :
    ∀ (qs : List (V × ℕ)) (acc : List V), acc <+: qs.foldl (greedyStepList G l r hlr) acc
  | [], acc => List.prefix_refl acc
  | q :: qs, acc => (List.prefix_append acc _).trans
      (foldl_greedyStepList_prefix G l r hlr qs (greedyStepList G l r hlr acc q))

private theorem multiset_le_of_prefix {L₁ L₂ : List V} (hp : L₁ <+: L₂) :
    (↑L₁ : Multiset V) ≤ (↑L₂ : Multiset V) := by
  obtain ⟨t, rfl⟩ := hp; rw [← Multiset.coe_add]; exact Multiset.le_add_right _ _

private theorem mem_greedyQueries_iff [Fintype V] {G : _root_.SimpleGraph V} {l r : V → α}
    (hlr : IsDistinctEndpointRepr G l r) {k : ℕ} {v : V} {m : ℕ} :
    (v, m) ∈ greedyQueries hlr k ↔ 1 ≤ m ∧ m ≤ min (verticesLeftOf r (r v)).card k := by
  simp only [greedyQueries, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    List.mem_range, Prod.mk.injEq]
  refine ⟨?_, fun ⟨hm1, hm2⟩ => ⟨sortedEquiv hlr.injective_right v, m - 1, ?_,
    (sortedEquiv hlr.injective_right).symm_apply_apply v, by omega⟩⟩
  · rintro ⟨idx, j, hj, rfl, rfl⟩
    rw [card_verticesLeftOf_sortedEquiv_symm hlr.injective_right idx]; omega
  · have hcard := card_verticesLeftOf_sortedEquiv_symm hlr.injective_right
      (sortedEquiv hlr.injective_right v)
    rw [Equiv.symm_apply_apply] at hcard; omega

private theorem pairwise_flatMap_of_rel {β γ : Type*} {xs : List β} {f : β → List γ}
    {P : β → β → Prop} {Q : γ → γ → Prop} (hxs : xs.Pairwise P)
    (hf : ∀ x ∈ xs, (f x).Pairwise Q) (hrel : ∀ x y, P x y → ∀ a ∈ f x, ∀ b ∈ f y, Q a b) :
    (xs.flatMap f).Pairwise Q := by
  induction hxs with
  | nil => exact .nil
  | @cons x xs hx _ ih =>
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨hf x List.mem_cons_self, ih fun y hy => hf y (List.mem_cons_of_mem x hy),
      fun a ha b hb => ?_⟩
    obtain ⟨y, hy, hby⟩ := List.mem_flatMap.mp hb
    exact hrel x y (hx y hy) a ha b hby

private theorem finRange_pairwise_lt : ∀ n : ℕ, (List.finRange n).Pairwise (· < ·)
  | 0 => .nil
  | n + 1 => by
    rw [List.finRange_succ, List.pairwise_cons, List.pairwise_map]
    refine ⟨fun x hx => ?_, (finRange_pairwise_lt n).imp fun h => Fin.succ_lt_succ_iff.mpr h⟩
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx; exact Fin.succ_pos y

private theorem pairwise_right_greedyQueries [Fintype V] {G : _root_.SimpleGraph V} {l r : V → α}
    (hlr : IsDistinctEndpointRepr G l r) (k : ℕ) :
    (greedyQueries hlr k).Pairwise (fun q₁ q₂ => r q₁.1 ≤ r q₂.1) := by
  refine pairwise_flatMap_of_rel (finRange_pairwise_lt (Fintype.card V))
    (fun idx _ => ?_) fun i₁ i₂ hlt a ha b hb => ?_
  · rw [List.pairwise_map]; exact List.nodup_range.imp fun _ => le_rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    exact ((lt_symm_sortedEquiv_iff hlr.injective_right).mpr hlt).le

private theorem intervalBlock_eq_of_subset_verticesLeftOf [Fintype V] {l r : V → α}
    (hl : Function.Injective l) {x z : α} {m : ℕ} (hzx : z ≤ x)
    (hm : m ≤ (verticesLeftOf r x).card) (hsub : intervalBlock l r x m ⊆ verticesLeftOf r z) :
    intervalBlock l r x m = intervalBlock l r z m ∧ m ≤ (verticesLeftOf r z).card := by
  have hm_z : m ≤ (verticesLeftOf r z).card :=
    card_intervalBlock hl x hm ▸ Finset.card_le_card hsub
  refine ⟨Finset.eq_of_subset_of_card_le (fun b hb => ?_) ?_, hm_z⟩
  · classical
    refine mem_intervalBlock_iff.mpr ⟨mem_verticesLeftOf_iff.mp (hsub hb),
      lt_of_le_of_lt (Finset.card_le_card fun u hu => Finset.mem_filter.mpr
        ⟨verticesLeftOf_mono r hzx (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩)
        (mem_intervalBlock_iff.mp hb).2⟩
  · rw [card_intervalBlock hl z hm_z, card_intervalBlock hl x hm]

private theorem take_succ_eq_append_getElem {β : Type*} :
    ∀ (xs : List β) (t : ℕ) (ht : t < xs.length), xs.take (t + 1) = xs.take t ++ [xs[t]'ht]
  | [], _, ht => absurd ht (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | x :: xs, t + 1, ht => congrArg (x :: ·)
      (take_succ_eq_append_getElem xs t (Nat.lt_of_succ_lt_succ ht))

private noncomputable def greedyPrefix [Fintype V] (G : _root_.SimpleGraph V) (l r : V → α)
    (hlr : IsDistinctEndpointRepr G l r) (k t : ℕ) : List V :=
  ((greedyQueries hlr k).take t).foldl (greedyStepList G l r hlr) []

private theorem greedyPrefix_succ [Fintype V] (G : _root_.SimpleGraph V) (l r : V → α)
    (hlr : IsDistinctEndpointRepr G l r) (k : ℕ) {t : ℕ}
    (ht : t < (greedyQueries hlr k).length) :
    greedyPrefix G l r hlr k (t + 1) =
      greedyStepList G l r hlr (greedyPrefix G l r hlr k t) ((greedyQueries hlr k)[t]'ht) := by
  rw [greedyPrefix, take_succ_eq_append_getElem _ t ht, List.foldl_append]; rfl

private theorem greedyPrefix_full [Fintype V] (G : _root_.SimpleGraph V) (l r : V → α)
    (hlr : IsDistinctEndpointRepr G l r) (k : ℕ) :
    greedyPrefix G l r hlr k (greedyQueries hlr k).length = greedyDefenseList G l r hlr k := by
  simp [greedyPrefix, greedyDefenseList]

private theorem greedyPrefix_prefix_of_le [Fintype V] (G : _root_.SimpleGraph V) (l r : V → α)
    (hlr : IsDistinctEndpointRepr G l r) (k : ℕ) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    greedyPrefix G l r hlr k t₁ <+: greedyPrefix G l r hlr k t₂ := by
  let qs := greedyQueries hlr k
  have htake : qs.take t₂ = qs.take t₁ ++ (qs.drop t₁).take (t₂ - t₁) := by
    rw [← List.take_add, show t₁ + (t₂ - t₁) = t₂ by omega]
  change (qs.take t₁).foldl (greedyStepList G l r hlr) [] <+:
    (qs.take t₂).foldl (greedyStepList G l r hlr) []
  rw [htake, List.foldl_append]
  exact foldl_greedyStepList_prefix G l r hlr _ _

private theorem mem_greedyPrefix_exists_step [Fintype V] (G : _root_.SimpleGraph V) (l r : V → α)
    (hlr : IsDistinctEndpointRepr G l r) (k : ℕ) :
    ∀ {t : ℕ} (ht : t ≤ (greedyQueries hlr k).length) {u : V},
      u ∈ greedyPrefix G l r hlr k t →
        ∃ (s : ℕ) (hs : s < t),
          u = bestDefender l r hlr ((greedyQueries hlr k)[s]'(lt_of_lt_of_le hs ht)).1
  | 0, _, _, hu => (List.not_mem_nil hu).elim
  | t + 1, ht, u, hu => by
    have ht' : t < (greedyQueries hlr k).length := Nat.lt_of_succ_le ht
    rw [greedyPrefix_succ G l r hlr k ht'] at hu; dsimp only [greedyStepList] at hu
    rcases List.mem_append.mp hu with hprev | hnew
    · obtain ⟨s, hs, rfl⟩ := mem_greedyPrefix_exists_step G l r hlr k ht'.le hprev
      exact ⟨s, Nat.lt_succ_of_lt hs, rfl⟩
    · exact ⟨t, Nat.lt_succ_self t, List.eq_of_mem_replicate hnew⟩

/-- Every defender added by **Algorithm 1** has a globally inclusion-maximal interval
(`defensive_domination.tex:504`). -/
theorem forall_isMaximalInterval_greedyDefense [Fintype V] (G : _root_.SimpleGraph V) (l r : V → α)
    (hlr : IsDistinctEndpointRepr G l r) (k : ℕ) :
    ∀ u ∈ greedyDefense G l r hlr k, IsMaximalInterval l r u := fun u hu => by
  rw [greedyDefense, Multiset.mem_coe, ← greedyPrefix_full G l r hlr k] at hu
  obtain ⟨_, _, rfl⟩ := mem_greedyPrefix_exists_step G l r hlr k le_rfl hu
  exact isMaximalInterval_bestDefender hlr _

/-- The multiset defense produced by **Algorithm 1** is proper (`defensive_domination.tex:504`). -/
theorem isProperMultiset_greedyDefense [Fintype V] (G : _root_.SimpleGraph V) (l r : V → α)
    (hlr : IsDistinctEndpointRepr G l r) (k : ℕ) :
    IsProperMultiset l r (greedyDefense G l r hlr k) :=
  isProperMultiset_of_forall_isMaximalInterval (forall_isMaximalInterval_greedyDefense G l r hlr k)

private theorem greedyPrefix_counters [Fintype V] (G : _root_.SimpleGraph V)
    (l r : V → α) (hlr : IsDistinctEndpointRepr G l r) (k : ℕ) :
    ∀ {t : ℕ} (ht : t ≤ (greedyQueries hlr k).length) (s : ℕ) (hs : s < t),
      let q := (greedyQueries hlr k)[s]'(hs.trans_le ht)
      q.2 ≤ multisetCount ↑(greedyPrefix G l r hlr k t)
        (closedNbrFinset G (intervalBlock l r (r q.1) q.2))
  | 0, _, _, hs => (Nat.not_lt_zero _ hs).elim
  | t + 1, ht, s, hs => by
    have ht' : t < (greedyQueries hlr k).length := Nat.lt_of_succ_le ht
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hslt | rfl
    · exact (greedyPrefix_counters G l r hlr k ht'.le s hslt).trans (multisetCount_mono_left
        (multiset_le_of_prefix (greedyPrefix_prefix_of_le G l r hlr k (Nat.le_succ t))) _)
    · rw [greedyPrefix_succ G l r hlr k ht']
      classical
      let q := (greedyQueries hlr k)[s]'ht'
      let acc := greedyPrefix G l r hlr k s
      let B := intervalBlock l r (r q.1) q.2
      let cnt := multisetCount (↑acc : Multiset V) (closedNbrFinset G B)
      have hstep_eq : greedyStepList G l r hlr acc q =
          acc ++ List.replicate (q.2 - cnt) (bestDefender l r hlr q.1) := by
        rfl
      change q.2 ≤ multisetCount ↑(greedyStepList G l r hlr acc q) (closedNbrFinset G B)
      rw [hstep_eq, ← Multiset.coe_add, multisetCount_add]
      change q.2 ≤ cnt + multisetCount ↑(List.replicate (q.2 - cnt) (bestDefender l r hlr q.1))
        (closedNbrFinset G B)
      by_cases hle : q.2 ≤ cnt
      · omega
      · have hlt : cnt < q.2 := Nat.lt_of_not_ge hle
        obtain ⟨hm1, hm2⟩ := (mem_greedyQueries_iff hlr).mp (List.getElem_mem ht')
        have hm_vx : q.2 ≤ (verticesLeftOf r (r q.1)).card := (le_min_iff.mp hm2).1
        have hq_in_B : q.1 ∈ B := by
          by_contra hnotB
          have hBne : B.Nonempty := by
            rw [← Finset.card_pos, card_intervalBlock hlr.injective_left (r q.1) hm_vx]; omega
          obtain ⟨b₀, hb₀B, hb₀Max⟩ := Finset.exists_max_image B r hBne
          have hrb₀_le : r b₀ ≤ r q.1 := (mem_intervalBlock_iff.mp hb₀B).1
          have hne_bq : b₀ ≠ q.1 := fun heq => hnotB (heq ▸ hb₀B)
          have hrb₀_lt : r b₀ < r q.1 := lt_of_le_of_ne hrb₀_le (hlr.injective_right.ne hne_bq)
          obtain ⟨hBeq, hm_vb₀⟩ := intervalBlock_eq_of_subset_verticesLeftOf hlr.injective_left
            hrb₀_le hm_vx fun b hb => mem_verticesLeftOf_iff.mpr (hb₀Max b hb)
          obtain ⟨s₀, hs₀_lt, hs₀_eq⟩ := List.mem_iff_getElem.mp
            ((mem_greedyQueries_iff hlr).mpr ⟨hm1, le_min hm_vb₀ (le_min_iff.mp hm2).2⟩)
          have hs₀_lt_s : s₀ < s := by
            by_contra hge
            rcases eq_or_lt_of_le (Nat.not_lt.mp hge) with rfl | hgt
            · exact hne_bq (Prod.mk.inj hs₀_eq).1.symm
            · have hpw := List.pairwise_iff_getElem.mp (pairwise_right_greedyQueries hlr k)
                s s₀ ht' hs₀_lt hgt
              rw [hs₀_eq] at hpw; exact not_lt_of_ge hpw hrb₀_lt
          have ih₀ := greedyPrefix_counters G l r hlr k ht'.le s₀ hs₀_lt_s
          change ((greedyQueries hlr k)[s₀]'hs₀_lt).2 ≤ multisetCount ↑acc
            (closedNbrFinset G (intervalBlock l r
              (r ((greedyQueries hlr k)[s₀]'hs₀_lt).1) ((greedyQueries hlr k)[s₀]'hs₀_lt).2)) at ih₀
          rw [hs₀_eq] at ih₀; dsimp only at ih₀
          change q.2 ≤ multisetCount ↑acc (closedNbrFinset G (intervalBlock l r (r b₀) q.2)) at ih₀
          rw [← hBeq] at ih₀; exact Nat.not_lt.mpr ih₀ hlt
        have hd_in_NB : bestDefender l r hlr q.1 ∈ closedNbrFinset G B :=
          mem_closedNbrFinset.mpr ⟨q.1, hq_in_B, mem_closedNbrSet.mp
            ((mem_closedNbrSet_iff_of_distinct hlr).mpr ⟨bestDefender_left_lt hlr q.1,
              (hlr.lt q.1).trans_le (bestDefender_right_ge_of_left_lt hlr q.1 (hlr.lt q.1))⟩)⟩
        have hrep_cnt : multisetCount ↑(List.replicate (q.2 - cnt) (bestDefender l r hlr q.1))
            (closedNbrFinset G B) = q.2 - cnt := by
          rw [Multiset.coe_replicate, multisetCount_eq_sum,
            Finset.sum_eq_single (bestDefender l r hlr q.1)]
          · simp
          · intro z _ hne; rw [Multiset.count_replicate,
            ite_eq_right]; exact fun e => (hne e.symm).elim
          · intro hn; exact (hn hd_in_NB).elim
        rw [hrep_cnt]; omega

/-- **Correctness of Algorithm 1** (`defensive_domination.tex:494–505`): `greedyDefense G l r hlr k`
counters every `k`-attack in `G`. -/
theorem greedyDefense_isDefensiveDominatingMultiset [Fintype V] (G : _root_.SimpleGraph V)
    (l r : V → α) (hlr : IsDistinctEndpointRepr G l r) (k : ℕ) :
    IsDefensiveDominatingMultiset G k (greedyDefense G l r hlr k) := by
  classical
  rw [isDefensiveDominatingMultiset_iff_hall]
  intro A hAk
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact Nat.zero_le _
  · obtain ⟨w, _, hwMax⟩ := Finset.exists_max_image A r hAne
    refine card_le_multisetCount_of_forall_intervalBlock_le hlr
      (isProperMultiset_greedyDefense G l r hlr k) (y := r w) (fun v₀ _ i hi₁ hi₂ => ?_) A
      (fun v hv => mem_verticesLeftOf_iff.mpr (hwMax v hv)) hAk
    obtain ⟨s, hs_lt, hs_eq⟩ := List.mem_iff_getElem.mp
      ((mem_greedyQueries_iff hlr).mpr ⟨hi₁, hi₂⟩)
    have hcnt := greedyPrefix_counters G l r hlr k le_rfl s hs_lt
    rw [greedyPrefix_full G l r hlr k] at hcnt
    change ((greedyQueries hlr k)[s]'hs_lt).2 ≤ multisetCount (greedyDefense G l r hlr k)
      (closedNbrFinset G (intervalBlock l r
        (r ((greedyQueries hlr k)[s]'hs_lt).1) ((greedyQueries hlr k)[s]'hs_lt).2)) at hcnt
    rwa [hs_eq] at hcnt

/-- The multiset returned by **Algorithm 1** is a `k`-block defense. -/
theorem greedyDefense_isBlockDefense [Fintype V] (G : _root_.SimpleGraph V) (l r : V → α)
    (hlr : IsDistinctEndpointRepr G l r) (k : ℕ) :
    IsBlockDefense G l r k (greedyDefense G l r hlr k) := fun v₀ _ _ hm2 =>
  greedyDefense_isDefensiveDominatingMultiset G l r hlr k _
    ((card_intervalBlock hlr.injective_left (r v₀) (le_min_iff.mp hm2).1).trans_le
      (le_min_iff.mp hm2).2)

private noncomputable def insLeft (l : V → α) (x : V) : List V → List V
  | [] => [x]
  | y :: ys => by classical exact if l x ≤ l y then x :: y :: ys else y :: insLeft l x ys

private noncomputable def sortListLeft (l : V → α) : List V → List V
  | [] => []
  | x :: xs => insLeft l x (sortListLeft l xs)

private theorem perm_insLeft (l : V → α) (x : V) :
    ∀ ys : List V, (insLeft l x ys).Perm (x :: ys)
  | [] => List.Perm.refl _
  | y :: ys => by
    classical dsimp only [insLeft]; split_ifs
    · exact List.Perm.refl _
    · exact ((perm_insLeft l x ys).cons y).trans (List.Perm.swap x y ys)

private theorem perm_sortListLeft (l : V → α) : ∀ xs : List V, (sortListLeft l xs).Perm xs
  | [] => List.Perm.refl _
  | x :: xs => (perm_insLeft l x _).trans ((perm_sortListLeft l xs).cons x)

private theorem pairwise_insLeft (l : V → α) (x : V) :
    ∀ {ys : List V}, ys.Pairwise (fun u w => l u ≤ l w) →
      (insLeft l x ys).Pairwise (fun u w => l u ≤ l w)
  | [], _ => List.pairwise_singleton _ x
  | y :: ys, hpw => by
    classical
    obtain ⟨hy, hys⟩ := List.pairwise_cons.mp hpw
    dsimp only [insLeft]; split_ifs with hxy
    · exact List.pairwise_cons.mpr ⟨fun z hz => (List.mem_cons.mp hz).elim
        (fun h => h ▸ hxy) fun hz' => hxy.trans (hy z hz'), hpw⟩
    · refine List.pairwise_cons.mpr ⟨fun z hz => ?_, pairwise_insLeft l x hys⟩
      rcases List.mem_cons.mp ((perm_insLeft l x ys).subset hz) with rfl | hz'
      · exact (not_le.mp hxy).le
      · exact hy z hz'

private theorem pairwise_sortListLeft (l : V → α) :
    ∀ xs : List V, (sortListLeft l xs).Pairwise (fun u w => l u ≤ l w)
  | [] => .nil
  | x :: xs => pairwise_insLeft l x (pairwise_sortListLeft l xs)

private theorem exists_step_of_lt_greedyPrefix [Fintype V] (G : _root_.SimpleGraph V) (l r : V → α)
    (hlr : IsDistinctEndpointRepr G l r) (k p : ℕ) :
    ∀ {t : ℕ}, p < (greedyPrefix G l r hlr k t).length →
      ∃ s < t, (greedyPrefix G l r hlr k s).length ≤ p ∧
        p < (greedyPrefix G l r hlr k (s + 1)).length
  | 0, hp => absurd hp (Nat.not_lt_zero _)
  | t + 1, hp =>
    if hlt : p < (greedyPrefix G l r hlr k t).length then
      let ⟨s, hs, h1, h2⟩ := exists_step_of_lt_greedyPrefix G l r hlr k p hlt
      ⟨s, Nat.lt_succ_of_lt hs, h1, h2⟩
    else ⟨t, Nat.lt_succ_self t, Nat.not_lt.mp hlt, hp⟩

private theorem greedyDefenseList_index_spec [Fintype V]
    (G : _root_.SimpleGraph V) (l r : V → α) (hlr : IsDistinctEndpointRepr G l r) (k : ℕ)
    {p : ℕ} (hp : p < (greedyDefenseList G l r hlr k).length) :
    ∃ (v : V) (m : ℕ), 1 ≤ m ∧ m ≤ min (verticesLeftOf r (r v)).card k ∧
      ((greedyDefenseList G l r hlr k)[p]'hp) = bestDefender l r hlr v ∧
      multisetCount (↑((greedyDefenseList G l r hlr k).take p) : Multiset V)
        (closedNbrFinset G (intervalBlock l r (r v) m)) < m ∧
      ∀ v' : V, r v' < r v → ∀ q : ℕ, 1 ≤ q → q ≤ min (verticesLeftOf r (r v')).card k →
        q ≤ multisetCount (↑((greedyDefenseList G l r hlr k).take p) : Multiset V)
          (closedNbrFinset G (intervalBlock l r (r v') q)) := by
  classical
  let J := greedyDefenseList G l r hlr k
  have hp' : p < (greedyPrefix G l r hlr k (greedyQueries hlr k).length).length := by
    rwa [greedyPrefix_full]
  obtain ⟨s, hs, hlo, hhi⟩ := exists_step_of_lt_greedyPrefix G l r hlr k p hp'
  let q := (greedyQueries hlr k)[s]'hs
  let acc := greedyPrefix G l r hlr k s
  let acc1 := greedyPrefix G l r hlr k (s + 1)
  let B := intervalBlock l r (r q.1) q.2
  let cnt := multisetCount (↑acc : Multiset V) (closedNbrFinset G B)
  let defc := q.2 - cnt
  have hacc1_eq : acc1 = acc ++ List.replicate defc (bestDefender l r hlr q.1) := by
    change greedyPrefix G l r hlr k (s + 1) = _
    rw [greedyPrefix_succ G l r hlr k hs]; rfl
  have hpref : acc1 <+: J := by
    change greedyPrefix G l r hlr k (s + 1) <+: greedyDefenseList G l r hlr k
    rw [← greedyPrefix_full G l r hlr k]
    exact greedyPrefix_prefix_of_le G l r hlr k (Nat.succ_le_of_lt hs)
  obtain ⟨rest, hJ_eq⟩ := hpref
  have hlen1 : acc1.length = acc.length + defc := by
    rw [hacc1_eq, List.length_append, List.length_replicate]
  have hJp : (J[p]'hp) = bestDefender l r hlr q.1 := by
    have h1 : (J[p]'hp) = (acc1[p]'hhi) := by
      simp only [← hJ_eq]; exact List.getElem_append_left hhi
    rw [h1]; simp only [hacc1_eq]; rw [List.getElem_append_right hlo]
    exact List.getElem_replicate _
  have htake_eq :
      J.take p = acc ++ List.replicate (p - acc.length) (bestDefender l r hlr q.1) := by
    have ht1 : J.take p = acc1.take p := by
      simp only [← hJ_eq]; exact List.take_append_of_le_length hhi.le
    have hsub_le : p - acc.length ≤ defc := by
      dsimp only [acc1, acc, defc] at hlen1 hhi hlo ⊢; omega
    rw [ht1, hacc1_eq, List.take_append, List.take_of_length_le hlo, List.take_replicate,
      Nat.min_eq_left hsub_le]
  obtain ⟨hm1, hm2⟩ := (mem_greedyQueries_iff hlr).mp (List.getElem_mem hs)
  refine ⟨q.1, q.2, hm1, hm2, hJp, ?_, fun v' hrv' qn hq1 hq2 => ?_⟩
  · change multisetCount ↑(J.take p) (closedNbrFinset G B) < q.2
    rw [htake_eq, ← Multiset.coe_add, multisetCount_add, Multiset.coe_replicate]
    have hle_rep : multisetCount (Multiset.replicate (p - acc.length) (bestDefender l r hlr q.1))
        (closedNbrFinset G B) ≤ p - acc.length :=
      (multisetCount_le_card _ _).trans_eq (Multiset.card_replicate _ _)
    dsimp only [acc1, acc, defc, cnt, q, B] at hlen1 hhi hlo hle_rep ⊢
    omega
  · obtain ⟨s', hs'_lt, hs'_eq⟩ := List.mem_iff_getElem.mp
      ((mem_greedyQueries_iff hlr).mpr ⟨hq1, hq2⟩)
    have hs'_lt_s : s' < s := by
      by_contra hge
      rcases eq_or_lt_of_le (Nat.not_lt.mp hge) with rfl | hgt
      · change r v' < r ((greedyQueries hlr k)[s]'hs).1 at hrv'
        rw [hs'_eq] at hrv'; exact lt_irrefl _ hrv'
      · have hpw := List.pairwise_iff_getElem.mp (pairwise_right_greedyQueries hlr k)
          s s' hs hs'_lt hgt
        rw [hs'_eq] at hpw; exact not_lt_of_ge hpw hrv'
    have hcnt_acc := greedyPrefix_counters G l r hlr k hs.le s' hs'_lt_s
    change ((greedyQueries hlr k)[s']'hs'_lt).2 ≤ multisetCount ↑acc
      (closedNbrFinset G (intervalBlock l r
        (r ((greedyQueries hlr k)[s']'hs'_lt).1) ((greedyQueries hlr k)[s']'hs'_lt).2)) at hcnt_acc
    rw [hs'_eq] at hcnt_acc
    exact hcnt_acc.trans (multisetCount_mono_left (multiset_le_of_prefix ⟨_, htake_eq.symm⟩) _)

/-- **Minimum-cardinality optimality of Algorithm 1** (`defensive_domination.tex:506–539`): every
`k`-defensive dominating multiset `D₀` of `G` has cardinality at least
`(greedyDefense G l r hlr k).card`. -/
theorem card_greedyDefense_le [Fintype V] (G : _root_.SimpleGraph V) (l r : V → α)
    (hlr : IsDistinctEndpointRepr G l r) (k : ℕ) {D₀ : Multiset V}
    (hD₀ : IsDefensiveDominatingMultiset G k D₀) :
    (greedyDefense G l r hlr k).card ≤ D₀.card := by
  classical
  by_contra hnot_le
  classical
  let J := greedyDefenseList G l r hlr k
  let ℓ' := D₀.card
  have hℓ'_lt : ℓ' < J.length := by
    change D₀.card < (greedyDefense G l r hlr k).card; omega
  obtain ⟨D₁, hD₁_max, _, hD₁_card, hD₁_cnt⟩ :=
    exists_isMaximalInterval_counters hlr.toIsClosedIntervalRepr D₀
  have hD₁_dom : IsDefensiveDominatingMultiset G k D₁ := fun A hA => hD₁_cnt A (hD₀ A hA)
  let Adm : Multiset V → Prop := fun M =>
    M.card = ℓ' ∧ (∀ v ∈ M, IsMaximalInterval l r v) ∧ IsDefensiveDominatingMultiset G k M
  let score : Multiset V → ℕ := fun M => (M.map (endpointRank l)).sum
  have hscore_le : ∀ M : Multiset V, M.card = ℓ' → score M ≤ ℓ' * Fintype.card V := fun M hM => by
    have hbound : ∀ x ∈ M.map (endpointRank l), x ≤ Fintype.card V := fun x hx => by
      obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hx; exact (endpointRank_lt_card l v).le
    simpa [score, hM] using Multiset.sum_le_card_nsmul (M.map (endpointRank l)) (Fintype.card V)
      hbound
  let scSet : Finset ℕ := (Finset.range (ℓ' * Fintype.card V + 1)).filter fun sc =>
    ∃ M, Adm M ∧ score M = sc
  have hsc_ne : scSet.Nonempty := ⟨score D₁, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hscore_le D₁ hD₁_card)),
      D₁, ⟨hD₁_card, hD₁_max, hD₁_dom⟩, rfl⟩⟩
  obtain ⟨D', ⟨hD'_card, hD'_max, hD'_dom⟩, hD'_sc⟩ :=
    (Finset.mem_filter.mp (scSet.max'_mem hsc_ne)).2
  have hD'_opt : ∀ M, Adm M → score M ≤ score D' := fun M hM => by
    rw [hD'_sc]; exact scSet.le_max' (score M) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hscore_le M hM.1)), M, hM, rfl⟩)
  let K := sortListLeft l D'.toList
  have hK_coe : (↑K : Multiset V) = D' :=
    (Multiset.coe_eq_coe.mpr (perm_sortListLeft l D'.toList)).trans (Multiset.coe_toList D')
  have hK_len : K.length = ℓ' := by rw [← Multiset.coe_card, hK_coe, hD'_card]
  have hK_pw : K.Pairwise (fun u w => l u ≤ l w) := pairwise_sortListLeft l D'.toList
  have hex_diff : ∃ i : Fin K.length, K[i.1] ≠ J[i.1]'(i.2.trans (hK_len ▸ hℓ'_lt)) := by
    by_contra hall_eq; push Not at hall_eq
    have hK_take : K = J.take ℓ' := List.ext_getElem
      (by rw [hK_len, List.length_take, Nat.min_eq_left hℓ'_lt.le])
      fun i hi₁ _ => (hall_eq ⟨i, hi₁⟩).trans (by simp [List.getElem_take])
    obtain ⟨v, m, _, hm2, _, hlt_m, _⟩ := greedyDefenseList_index_spec G l r hlr k hℓ'_lt
    rw [← hK_take, hK_coe] at hlt_m
    have hge_m := (isDefensiveDominatingMultiset_iff_hall G k D').mp hD'_dom
      (intervalBlock l r (r v) m)
      ((card_intervalBlock hlr.injective_left (r v) (le_min_iff.mp hm2).1).trans_le
        (le_min_iff.mp hm2).2)
    rw [card_intervalBlock hlr.injective_left (r v) (le_min_iff.mp hm2).1] at hge_m
    exact Nat.not_lt.mpr hge_m hlt_m
  let diffSet : Finset (Fin K.length) := Finset.univ.filter fun i =>
    K[i.1] ≠ J[i.1]'(i.2.trans (hK_len ▸ hℓ'_lt))
  have hdiff_ne : diffSet.Nonempty :=
    let ⟨i, hi⟩ := hex_diff; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let pFin := diffSet.min' hdiff_ne
  let p := pFin.1
  have hpK : p < K.length := pFin.2
  have hpJ : p < J.length := hpK.trans (hK_len ▸ hℓ'_lt)
  have hne_p : K[p] ≠ J[p] := (Finset.mem_filter.mp (diffSet.min'_mem hdiff_ne)).2
  have htake_KJ : K.take p = J.take p := List.ext_getElem
    (by simp [Nat.min_eq_left hpK.le, Nat.min_eq_left hpJ.le]) fun i hi₁ _ => by
      have hip : i < p := by have := List.length_take_of_le hpK.le; omega
      have hiK : i < K.length := hip.trans hpK
      have hnot_mem : (⟨i, hiK⟩ : Fin K.length) ∉ diffSet := fun hm =>
        Nat.not_lt.mpr (Fin.le_def.mp (diffSet.min'_le _ hm)) hip
      simp only [diffSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot_mem
      simp [List.getElem_take, hnot_mem]
  let d := J[p]'hpJ
  let d' := K[p]'hpK
  obtain ⟨vx, m, _, hm2, hd_eq, hpref_lt, hpref_early⟩ :=
    greedyDefenseList_index_spec G l r hlr k hpJ
  change d = bestDefender l r hlr vx at hd_eq
  have hd_max : IsMaximalInterval l r d := by
    rw [hd_eq]; exact isMaximalInterval_bestDefender hlr vx
  have hd'_max : IsMaximalInterval l r d' := hD'_max d' (hK_coe ▸ List.getElem_mem hpK)
  rcases lt_or_gt_of_ne (hlr.injective_left.ne (Ne.symm hne_p)) with hld_lt | hld'_lt
  · have hrd_lt : r d < r d' :=
      (lt_left_iff_lt_right_of_isMaximalInterval hlr hd_max hd'_max).mp hld_lt
    have hx_lt_ld' : r vx < l d' := by
      by_contra hle; push Not at hle
      have hlt_x : l d' < r vx := lt_of_le_of_ne hle (hlr.left_ne_right d' vx)
      have hrd'_le : r d' ≤ r d := by
        rw [hd_eq]; exact bestDefender_right_ge_of_left_lt hlr vx hlt_x
      exact not_lt_of_ge hrd'_le hrd_lt
    have hK_split : K = J.take p ++ K.drop p := by rw [← htake_KJ, List.take_append_drop]
    have hdrop_zero : multisetCount (↑(K.drop p) : Multiset V)
        (closedNbrFinset G (intervalBlock l r (r vx) m)) = 0 := by
      rw [multisetCount_eq_sum]; refine Finset.sum_eq_zero fun z hz => ?_
      refine Multiset.count_eq_zero.mpr fun hzDrop => ?_
      rw [Multiset.mem_coe] at hzDrop
      obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp hzDrop
      have hidx_K : p + idx < K.length := by rw [List.length_drop] at hidx_lt; omega
      have hl_le : l d' ≤ l ((K.drop p)[idx]) := by
        rw [List.getElem_drop]
        rcases Nat.eq_zero_or_pos idx with rfl | _
        · simp [d']
        · exact List.pairwise_iff_getElem.mp hK_pw p (p + idx) hpK hidx_K (by omega)
      obtain ⟨b, hbB, hzb⟩ := mem_closedNbrFinset.mp hz
      have hlt_rb := ((mem_closedNbrSet_iff_of_distinct hlr).mp (mem_closedNbrSet.mpr hzb)).1
      exact not_lt_of_ge ((mem_intervalBlock_iff.mp hbB).1.trans (hx_lt_ld'.le.trans hl_le)) hlt_rb
    have hcnt_D' : multisetCount D' (closedNbrFinset G (intervalBlock l r (r vx) m)) < m := by
      rw [← hK_coe, hK_split, ← Multiset.coe_add, multisetCount_add, hdrop_zero, add_zero]
      exact hpref_lt
    have hge_m := (isDefensiveDominatingMultiset_iff_hall G k D').mp hD'_dom
      (intervalBlock l r (r vx) m)
      ((card_intervalBlock hlr.injective_left (r vx) (le_min_iff.mp hm2).1).trans_le
        (le_min_iff.mp hm2).2)
    rw [card_intervalBlock hlr.injective_left (r vx) (le_min_iff.mp hm2).1] at hge_m
    exact Nat.not_lt.mpr hge_m hcnt_D'
  · have hrd'_lt : r d' < r d :=
      (lt_left_iff_lt_right_of_isMaximalInterval hlr hd'_max hd_max).mp hld'_lt
    let M₀ : Multiset V := ↑(J.take p)
    let M₁ : Multiset V := ↑(K.drop (p + 1))
    have hK_decomp : D' = M₀ + (d' ::ₘ M₁) := by
      rw [← hK_coe]
      have hk1 : K = K.take p ++ d' :: K.drop (p + 1) := by
        rw [← List.drop_eq_getElem_cons hpK, List.take_append_drop]
      conv_lhs => rw [hk1, htake_KJ]
      rw [← Multiset.coe_add]; rfl
    let D'' : Multiset V := M₀ + (d ::ₘ M₁)
    have hD''_card : D''.card = ℓ' := by
      have hc := hD'_card; rw [hK_decomp] at hc
      simp only [D'', Multiset.card_add, Multiset.card_cons] at hc ⊢; exact hc
    have hD''_max : ∀ v ∈ D'', IsMaximalInterval l r v := fun v hv => by
      rcases Multiset.mem_add.mp hv with hv₀ | hvd₁
      · exact forall_isMaximalInterval_greedyDefense G l r hlr k v
          (Multiset.mem_coe.mpr (List.mem_of_mem_take (Multiset.mem_coe.mp hv₀)))
      · rcases Multiset.mem_cons.mp hvd₁ with rfl | hv₁
        · exact hd_max
        · exact hD'_max v
            (by rw [hK_decomp]; exact Multiset.mem_add.mpr (.inr (Multiset.mem_cons_of_mem hv₁)))
    have hD''_blk_cnt : ∀ vy : V, ∀ q : ℕ, 1 ≤ q → q ≤ min (verticesLeftOf r (r vy)).card k →
        q ≤ multisetCount D'' (closedNbrFinset G (intervalBlock l r (r vy) q)) := by
      intro vy q hq1 hq2
      let B := intervalBlock l r (r vy) q
      have hq_vy : q ≤ (verticesLeftOf r (r vy)).card := (le_min_iff.mp hq2).1
      by_cases hall_lt : ∀ w ∈ B, r w < r vx
      · have hBne : B.Nonempty := by
          rw [← Finset.card_pos, card_intervalBlock hlr.injective_left (r vy) hq_vy]; omega
        obtain ⟨w₀, hw₀B, hw₀Max⟩ := Finset.exists_max_image B r hBne
        obtain ⟨hBeq, hq_vw₀⟩ := intervalBlock_eq_of_subset_verticesLeftOf hlr.injective_left
          (mem_intervalBlock_iff.mp hw₀B).1 hq_vy
          fun w hw => mem_verticesLeftOf_iff.mpr (hw₀Max w hw)
        rw [hBeq]
        exact (hpref_early w₀ (hall_lt w₀ hw₀B) q hq1 (le_min hq_vw₀ (le_min_iff.mp hq2).2)).trans
          (multisetCount_mono_left (Multiset.le_add_right M₀ _) _)
      · push Not at hall_lt
        obtain ⟨w₀, hw₀B, hwx⟩ := hall_lt
        have hd'_imp_d : d' ∈ closedNbrFinset G B → d ∈ closedNbrFinset G B := fun hd'B => by
          have hld_vx : l d < r vx := by rw [hd_eq]; exact bestDefender_left_lt hlr vx
          rcases lt_or_ge (r vy) (r d) with hry_lt | hrd_le
          · exact mem_closedNbrFinset.mpr ⟨w₀, hw₀B, mem_closedNbrSet.mp
              ((mem_closedNbrSet_iff_of_distinct hlr).mpr ⟨hld_vx.trans_le hwx,
                (hlr.lt w₀).trans ((mem_intervalBlock_iff.mp hw₀B).1.trans_lt hry_lt)⟩)⟩
          · obtain ⟨u₂, hu₂B, hd'u₂⟩ := mem_closedNbrFinset.mp hd'B
            have hu₂_lt := (mem_closedNbrSet_iff_of_distinct hlr).mp (mem_closedNbrSet.mpr hd'u₂)
            rcases lt_or_gt_of_ne (hlr.left_ne_right d u₂) with hld_ru₂ | hru₂_ld
            · exact mem_closedNbrFinset.mpr ⟨u₂, hu₂B, mem_closedNbrSet.mp
                ((mem_closedNbrSet_iff_of_distinct hlr).mpr ⟨hld_ru₂, hu₂_lt.2.trans hrd'_lt⟩)⟩
            · exact mem_closedNbrFinset.mpr ⟨d, mem_intervalBlock_of_le_left hu₂B
                (mem_verticesLeftOf_iff.mpr hrd_le) ((hlr.lt u₂).trans hru₂_ld).le, .inl rfl⟩
        have hge_D' := (isDefensiveDominatingMultiset_iff_hall G k D').mp hD'_dom B
          ((card_intervalBlock hlr.injective_left (r vy) hq_vy).trans_le (le_min_iff.mp hq2).2)
        rw [card_intervalBlock hlr.injective_left (r vy) hq_vy] at hge_D'
        refine hge_D'.trans ?_
        have hcons_eq : ∀ z : V, ∀ X : Finset V,
            multisetCount (z ::ₘ M₁) X = (if z ∈ X then 1 else 0) + multisetCount M₁ X :=
          fun z X => by
            rw [← Multiset.singleton_add, multisetCount_add, multisetCount_eq_sum]
            by_cases hz : z ∈ X
            · rw [Finset.sum_eq_single z (fun x _ hx => by simp [hx]) fun h => (h hz).elim]
              simp [hz]
            · rw [Finset.sum_eq_zero fun x hx => by
                have hne : x ≠ z := fun h => hz (h ▸ hx); simp [hne]]
              simp [hz]
        change multisetCount D' (closedNbrFinset G B) ≤
          multisetCount (M₀ + (d ::ₘ M₁)) (closedNbrFinset G B)
        rw [hK_decomp, multisetCount_add, hcons_eq, multisetCount_add, hcons_eq]
        split_ifs with h1 h2
        · omega
        · exact absurd (hd'_imp_d h1) h2
        · omega
        · omega
    have hD''_dom : IsDefensiveDominatingMultiset G k D'' := by
      rw [isDefensiveDominatingMultiset_iff_hall]
      intro A hAk
      rcases A.eq_empty_or_nonempty with rfl | hAne
      · exact Nat.zero_le _
      · obtain ⟨w, _, hwMax⟩ := Finset.exists_max_image A r hAne
        exact card_le_multisetCount_of_forall_intervalBlock_le hlr
          (isProperMultiset_of_forall_isMaximalInterval hD''_max)
          (y := r w) (fun v₀ _ i hi₁ hi₂ => hD''_blk_cnt v₀ i hi₁ hi₂) A
          (fun v hv => mem_verticesLeftOf_iff.mpr (hwMax v hv)) hAk
    have hsc_lt : score D' < score D'' := by
      have hrk_lt : endpointRank l d' < endpointRank l d := (endpointRank_lt_iff l).mpr hld'_lt
      simp only [score, hK_decomp, D'', Multiset.map_add, Multiset.map_cons, Multiset.sum_add,
        Multiset.sum_cons]
      omega
    exact Nat.not_lt.mpr (hD'_opt D'' ⟨hD''_card, hD''_max, hD''_dom⟩) hsc_lt

end GreedyAlgorithm

/-- Explicit list characterization of `greedyQueries`. -/
theorem greedyQueries_eq {V α : Type*} [Fintype V] [LinearOrder α] {G : _root_.SimpleGraph V}
    {l r : V → α} (hlr : IsDistinctEndpointRepr G l r) (k : ℕ) :
    greedyQueries hlr k = (List.finRange (Fintype.card V)).flatMap fun idx =>
      let v := (sortedEquiv hlr.injective_right).symm idx
      (List.range (min (idx.1 + 1) k)).map fun j => (v, j + 1) := rfl

/-- Explicit step characterization of `greedyStepList`. -/
theorem greedyStepList_eq {V α : Type*} [Fintype V] [LinearOrder α] (G : _root_.SimpleGraph V)
    (l r : V → α) (hlr : IsDistinctEndpointRepr G l r) (acc : List V) (q : V × ℕ) :
    greedyStepList G l r hlr acc q = acc ++ List.replicate
      (q.2 - multisetCount (↑acc : Multiset V) (closedNbrFinset G (intervalBlock l r (r q.1) q.2)))
      (bestDefender l r hlr q.1) := rfl

end Papers.arxiv_2504_14390

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Buslov, "Splitting a graph by a
   given partition of the set of vertices based on the minimum weight of the induced trees",
   arXiv:2507.11909 (v2) (2025-09-21), https://arxiv.org/abs/2507.11909v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11909.SubsetTrees

/-!
# Partition-Arc Trees and Splitting Digraph `Ψ|ℵ` (§2.1–2.2)

Formalization of Subsections 2.1–2.2 (partition-arc trees `T_{XY}`, weight identities `Eq. lxy`,
tree-divisibility, splitting digraph `Ψ|ℵ`, splitting arc weights `Eq. wei` / `Eq. vxy`,
unweighted unit weights, and weight inequalities `Eq. leq`) from V. A. Buslov, *Splitting a graph
by a given partition of the set of vertices based on the minimum weight of the induced trees*
(`Splitting.tex`, `arXiv:2507.11909v2`).

## Main declarations

* **Partition-arc trees `T_{XY}` (`§2.1`)**: `Subdigraph.IsPartitionArcTree`,
  `Subdigraph.IsPartitionArcTree.existsUnique_arc_between`,
  `Subdigraph.isOutRootedSubsetTree_iff_existsUnique_part`,
  `partitionArcTreeFinset`, `partitionArcTreeWeight`, `Subdigraph.IsMinPartitionArcTree`,
  `outRootedSubsetTreeWeight_eq_inf_partitionArcTreeWeight`, `partitionArcTreeWeight_eq`.
* **Tree-divisibility & splitting digraph `Ψ|ℵ` (`§2.2`)**: `IsTreeDivisibleBy`,
  `splittingDigraph`, `splittingWeight`, `coe_splittingWeight_add_subsetTreeWeight`,
  `splittingWeight_eq_one_of_const_one`, `subsetTreeWeight_le_of_le`,
  `partitionArcTreeWeight_le_of_le`.

## Source correspondence

* `Splitting.tex` §2.1 (lines 204–221): `T_{XY}`, disjoint decomposition of `T_X^∘`,
  minimal weight `λ_{XY}`, and `Eq. lxy`.
* `Splitting.tex` §2.2 (lines 222–253): tree-divisibility, splitting digraph `Ψ^ℵ = Ψ|ℵ`,
  splitting weights `ψ^ℵ_{XY}` (`Eq. wei`, `Eq. vxy`), and unweighted unit weights.
* `Splitting.tex` §2.3 (line 589): weight monotonicity inequalities (`Eq. leq`).

## Formalization Notes

None in the sections formalized here.
-/

public section

open Finset Function Relation Digraph

namespace Papers.arxiv_2507_11909

/-! ### Trees of Type `T_{XY}` (§2.1) -/

section PartitionArcTrees

variable {V : Type*}

namespace Subdigraph

/-- `T ∈ T_{XY}(Ψ)`: `X` and `Y` are disjoint vertex sets, `T ∈ T_X^∘(Ψ)`, and the unique vertex
of `T` outside `X` belongs to `Y` (§2.1 lines 206–207). -/
@[expose] def IsPartitionArcTree {Ψ : Digraph V} (T : Subdigraph Ψ) (X Y : Set V) : Prop :=
  Disjoint X Y ∧ T.IsOutRootedSubsetTree X ∧ T.verts \ X ⊆ Y

lemma isPartitionArcTree_def {Ψ : Digraph V} (T : Subdigraph Ψ) (X Y : Set V) :
    T.IsPartitionArcTree X Y =
      (Disjoint X Y ∧ T.IsOutRootedSubsetTree X ∧ T.verts \ X ⊆ Y) := rfl

@[simp, grind =]
theorem isPartitionArcTree_iff {Ψ : Digraph V} {T : Subdigraph Ψ} {X Y : Set V} :
    T.IsPartitionArcTree X Y ↔
      Disjoint X Y ∧ T.IsOutRootedSubsetTree X ∧ T.verts \ X ⊆ Y := .rfl

theorem IsPartitionArcTree.disjoint {Ψ : Digraph V} {T : Subdigraph Ψ} {X Y : Set V}
    (h : T.IsPartitionArcTree X Y) : Disjoint X Y := h.1

theorem IsPartitionArcTree.isOutRootedSubsetTree {Ψ : Digraph V} {T : Subdigraph Ψ} {X Y : Set V}
    (h : T.IsPartitionArcTree X Y) : T.IsOutRootedSubsetTree X := h.2.1

theorem IsPartitionArcTree.sdiff_subset {Ψ : Digraph V} {T : Subdigraph Ψ} {X Y : Set V}
    (h : T.IsPartitionArcTree X Y) : T.verts \ X ⊆ Y := h.2.2

/-- Structural characterization of `T ∈ T_{XY}(Ψ)` on finite `V`: there exist unique `q ∈ X` and
`r ∈ Y` such that `T.verts = insert r X`, `r` is the root of `T`, `q` is the root of `T|_X`,
and `(q, r)` is the unique arc of `T` leaving `X` (§2.1 lines 206–207). -/
theorem IsPartitionArcTree.existsUnique_arc_between [Finite V] {Ψ : Digraph V}
    {T : Subdigraph Ψ} {X Y : Set V} (h : T.IsPartitionArcTree X Y) :
    ∃! r : V, r ∈ Y ∧ r ∉ X ∧ T.verts = insert r X ∧ (∀ w, ¬ T.Adj r w) ∧
      ∃! q : V, q ∈ X ∧ T.Adj q r ∧ (T.induce X).IsRootedSubsetTree X q := by
  obtain ⟨r, hrT, hrX, hverts, hrsink, q, hqspec, hquniq⟩ := h.2.1.existsUnique_arc_out
  have hrY : r ∈ Y := h.2.2 ⟨hrT, hrX⟩
  refine ⟨r, ⟨hrY, hrX, hverts, hrsink, q, hqspec, hquniq⟩, ?_⟩
  rintro r' ⟨_, hr'X, hverts', _⟩
  have hr'T : r' ∈ T.verts := hverts' ▸ Set.mem_insert r' X
  rw [hverts, Set.mem_insert_iff] at hr'T
  exact hr'T.resolve_right hr'X

/-- Every arc of `T ∈ T_{XY}(Ψ)` either lies inside `T|_X` or is the unique bridging arc
`(q, r)` from `q ∈ X` to `r ∈ Y`. -/
theorem IsPartitionArcTree.adj_iff_of_between {Ψ : Digraph V}
    {T : Subdigraph Ψ} {X Y : Set V} (h : T.IsPartitionArcTree X Y)
    {q r : V} (hrX : r ∉ X) (hverts : T.verts = insert r X) (hrsink : ∀ w, ¬ T.Adj r w)
    (hqX : q ∈ X) (hqr : T.Adj q r) (hTq : (T.induce X).IsRootedSubsetTree X q)
    (hquniq : ∀ q', q' ∈ X ∧ T.Adj q' r ∧ (T.induce X).IsRootedSubsetTree X q' → q' = q)
    (u v : V) :
    T.Adj u v ↔ (T.induce X).Adj u v ∨ (u = q ∧ v = r) := by
  have hT_forest : Papers.arxiv_2507_11909.IsEnteringForest T.toDigraph :=
    Subdigraph.isEnteringForest_iff_toDigraph.mp h.2.1.1.1
  constructor
  · intro huv
    have huX : u ∈ X := by
      have huT : u ∈ T.verts := T.fst_mem huv
      rw [hverts, Set.mem_insert_iff] at huT
      exact huT.resolve_left fun hu ↦ hrsink v (hu ▸ huv)
    by_cases hvX : v ∈ X
    · exact Or.inl ⟨huv, huX, hvX⟩
    · have hvT : v ∈ T.verts := T.snd_mem huv
      rw [hverts, Set.mem_insert_iff] at hvT
      have hvr : v = r := hvT.resolve_right hvX
      subst hvr
      have hu_sink_ind : ∀ y, ¬ (T.induce X).Adj u y := fun y ⟨huy, _, hyX⟩ ↦
        hrX ((hT_forest.eq_of_adj_left huy huv) ▸ hyX)
      have huq : u = q :=
        hquniq u ⟨huX, huv, ⟨hTq.1, hTq.2.1, huX, hu_sink_ind⟩⟩
      exact Or.inr ⟨huq, rfl⟩
  · rintro (huv | ⟨rfl, rfl⟩)
    exacts [huv.1, hqr]

/-- Disjoint decomposition `T_X^∘ = ⨆_{Y ∈ P \ {X}} T_{XY}` for a `Finpartition` `P` of
`Finset.univ` (§2.1 line 211). -/
theorem isOutRootedSubsetTree_iff_existsUnique_part [Fintype V] [DecidableEq V]
    {Ψ : Digraph V} {P : Finpartition (Finset.univ : Finset V)}
    {X : Finset V} (hXP : X ∈ P.parts) {T : Subdigraph Ψ} :
    T.IsOutRootedSubsetTree (X : Set V) ↔
      ∃! Y ∈ P.parts, Y ≠ X ∧ T.IsPartitionArcTree (X : Set V) (Y : Set V) := by
  constructor
  · intro hT
    obtain ⟨r, hrT, hrX, hverts, _, _⟩ := hT.existsUnique_arc_out
    obtain ⟨Y, hYP, hrY⟩ := P.exists_mem (Finset.mem_univ r)
    have hYX : Y ≠ X := fun heq ↦ hrX (heq ▸ hrY)
    have hdisj : Disjoint (X : Set V) (Y : Set V) :=
      Finset.disjoint_coe.mpr (P.disjoint hXP hYP hYX.symm)
    have hsdiff : T.verts \ (X : Set V) ⊆ (Y : Set V) := by
      intro z ⟨hzT, hzX⟩
      rw [hverts, Set.mem_insert_iff] at hzT
      rcases hzT with rfl | hzX'
      · exact Finset.mem_coe.mpr hrY
      · exact (hzX hzX').elim
    refine ⟨Y, ⟨hYP, hYX, hdisj, hT, hsdiff⟩, ?_⟩
    rintro Y' ⟨hY'P, _, _, _, hsdiff'⟩
    have hrY' : r ∈ Y' := Finset.mem_coe.mp (hsdiff' ⟨hrT, hrX⟩)
    by_contra hne
    exact Finset.disjoint_left.mp (P.disjoint hY'P hYP hne) hrY' hrY
  · rintro ⟨Y, ⟨_, _, hpart⟩, _⟩
    exact hpart.isOutRootedSubsetTree

end Subdigraph

end PartitionArcTrees

section PartitionArcWeights

variable {V : Type*} [Fintype V]

/-- Finite set of trees in `T_{XY}(Ψ)`. -/
noncomputable def partitionArcTreeFinset (Ψ : Digraph V) (X Y : Set V) :
    Finset (Subdigraph Ψ) := by
  classical exact Finset.univ.filter fun T ↦ T.IsPartitionArcTree X Y

@[simp]
theorem mem_partitionArcTreeFinset {Ψ : Digraph V} {X Y : Set V} {T : Subdigraph Ψ} :
    T ∈ partitionArcTreeFinset Ψ X Y ↔ T.IsPartitionArcTree X Y := by
  classical simp [partitionArcTreeFinset]

/-- Minimum weight `λ_{XY}(Ψ) = inf_{T ∈ T_{XY}} Υ^T` in `WithTop ℝ` (§2.1 Eq. `lxy`). -/
@[expose] noncomputable def partitionArcTreeWeight (Ψ : Digraph V) (w : V → V → ℝ) (X Y : Set V) :
    WithTop ℝ :=
  (partitionArcTreeFinset Ψ X Y).inf fun T ↦ (T.totalWeight w : WithTop ℝ)

lemma partitionArcTreeWeight_def (Ψ : Digraph V) (w : V → V → ℝ) (X Y : Set V) :
    partitionArcTreeWeight Ψ w X Y =
      (partitionArcTreeFinset Ψ X Y).inf fun T ↦ (T.totalWeight w : WithTop ℝ) := rfl

@[simp]
theorem partitionArcTreeWeight_eq_top_iff {Ψ : Digraph V} {w : V → V → ℝ} {X Y : Set V} :
    partitionArcTreeWeight Ψ w X Y = ⊤ ↔ ∀ T : Subdigraph Ψ, ¬ T.IsPartitionArcTree X Y := by
  rw [partitionArcTreeWeight_def, Finset.inf_eq_top_iff]
  simp only [mem_partitionArcTreeFinset, WithTop.coe_ne_top, imp_false]

theorem partitionArcTreeWeight_le_of_mem {Ψ : Digraph V} {w : V → V → ℝ} {X Y : Set V}
    {T : Subdigraph Ψ} (hT : T.IsPartitionArcTree X Y) :
    partitionArcTreeWeight Ψ w X Y ≤ (T.totalWeight w : WithTop ℝ) :=
  Finset.inf_le (mem_partitionArcTreeFinset.mpr hT)

theorem exists_isPartitionArcTree_totalWeight_eq {Ψ : Digraph V} {w : V → V → ℝ}
    {X Y : Set V} (hne : ∃ T : Subdigraph Ψ, T.IsPartitionArcTree X Y) :
    ∃ T : Subdigraph Ψ, T.IsPartitionArcTree X Y ∧
      (T.totalWeight w : WithTop ℝ) = partitionArcTreeWeight Ψ w X Y := by
  obtain ⟨T₀, hT₀⟩ := hne
  obtain ⟨T, hT, hTeq⟩ := exists_mem_finset_eq_inf_withTop
    (partitionArcTreeFinset Ψ X Y) ⟨T₀, mem_partitionArcTreeFinset.mpr hT₀⟩
    (fun T ↦ T.totalWeight w)
  exact ⟨T, mem_partitionArcTreeFinset.mp hT, hTeq⟩

/-- Minimal partition-arc tree `T ∈ tilde T_{XY}(Ψ)` (§2.1 line 213). -/
@[expose] def Subdigraph.IsMinPartitionArcTree {Ψ : Digraph V} (w : V → V → ℝ) (T : Subdigraph Ψ)
    (X Y : Set V) : Prop :=
  T.IsPartitionArcTree X Y ∧ (T.totalWeight w : WithTop ℝ) = partitionArcTreeWeight Ψ w X Y

lemma Subdigraph.isMinPartitionArcTree_def {Ψ : Digraph V} (w : V → V → ℝ) (T : Subdigraph Ψ)
    (X Y : Set V) :
    T.IsMinPartitionArcTree w X Y =
      (T.IsPartitionArcTree X Y ∧
        (T.totalWeight w : WithTop ℝ) = partitionArcTreeWeight Ψ w X Y) := rfl

@[simp, grind =]
theorem Subdigraph.isMinPartitionArcTree_iff {Ψ : Digraph V} {w : V → V → ℝ} {T : Subdigraph Ψ}
    {X Y : Set V} :
    T.IsMinPartitionArcTree w X Y ↔
      T.IsPartitionArcTree X Y ∧
        (T.totalWeight w : WithTop ℝ) = partitionArcTreeWeight Ψ w X Y := .rfl

/-- Attaching an arc `(q, r)` with `q ∈ X`, `r ∈ Y`, `Disjoint X Y` to `T₀ ∈ T_X^{•q}` produces a
tree `T ∈ T_{XY}(Ψ)` of total weight `Υ^{T₀} + w q r`. -/
theorem attachOutArc_isPartitionArcTree {Ψ : Digraph V} (w : V → V → ℝ) {X Y : Set V}
    (hdisj : Disjoint X Y) {q r : V} (hqX : q ∈ X) (hrY : r ∈ Y) (hqr : Ψ.Adj q r)
    {T₀ : Subdigraph Ψ} (hT₀ : T₀.IsRootedSubsetTree X q) :
    ∃ T : Subdigraph Ψ, T.IsPartitionArcTree X Y ∧
      T.totalWeight w = T₀.totalWeight w + w q r := by
  have hrX : r ∉ X := fun hrX ↦ Set.disjoint_left.mp hdisj hrX hrY
  let T : Subdigraph Ψ :=
    { verts := insert r X
      arcs := {p | T₀.Adj p.1 p.2 ∨ (p.1 = q ∧ p.2 = r)}
      adj_sub' := by rintro u v (h | ⟨rfl, rfl⟩); exacts [T₀.adj_sub h, hqr]
      fst_mem' := by
        rintro u v (h | ⟨h1, _⟩) <;> dsimp at *
        · exact Set.mem_insert_of_mem r (hT₀.1 ▸ T₀.fst_mem h)
        · exact h1 ▸ Set.mem_insert_of_mem r hqX
      snd_mem' := by
        rintro u v (h | ⟨_, h2⟩) <;> dsimp at *
        · exact Set.mem_insert_of_mem r (hT₀.1 ▸ T₀.snd_mem h)
        · exact h2 ▸ Set.mem_insert r X }
  have hr_sink : ∀ y, ¬ T.Adj r y := by
    rintro y (h | ⟨hrq, _⟩) <;> dsimp at *
    · exact hrX (hT₀.1 ▸ T₀.fst_mem h)
    · exact hrX (hrq ▸ hqX)
  have hT_forest : Papers.arxiv_2507_11909.IsEnteringForest T.toDigraph := by
    rw [isEnteringForest_iff]
    have hT₀f : Papers.arxiv_2507_11909.IsEnteringForest T₀.toDigraph :=
      Subdigraph.isEnteringForest_iff_toDigraph.mp hT₀.2.1.1
    refine ⟨fun v hv ↦ ?_, fun u v₁ v₂ h₁ h₂ ↦ ?_⟩
    · have hcycle_sub : ∀ {x y : V}, TransGen T.toDigraph.Adj x y → y ≠ r →
          TransGen T₀.toDigraph.Adj x y := by
        intro x y hxy hyr
        induction hxy with
        | single h =>
          rcases h with h | ⟨_, rfl⟩
          · exact .single h
          · exact (hyr rfl).elim
        | @tail b c _ hbc ih =>
          have hbr : b ≠ r := fun heq ↦ hr_sink c (heq ▸ hbc)
          rcases hbc with hbc | ⟨_, rfl⟩
          · exact (ih hbr).tail hbc
          · exact (hyr rfl).elim
      by_cases hvr : v = r
      · subst hvr
        have hstart : ∀ {z : V}, TransGen T.toDigraph.Adj v z → False := by
          intro z hvz
          induction hvz with
          | single h => exact hr_sink _ h
          | tail _ _ ih => exact ih
        exact hstart hv
      · exact hT₀f.isAcyclic v (hcycle_sub hv hvr)
    · rcases h₁ with h₁ | ⟨rfl, rfl⟩ <;> rcases h₂ with h₂ | ⟨huq, rfl⟩
      · exact hT₀f.eq_of_adj_left h₁ h₂
      · exact (hT₀.2.2.2 v₁ (huq ▸ h₁)).elim
      · exact (hT₀.2.2.2 v₂ h₂).elim
      · rfl
  have hT_conn : T.coe.toSimpleGraphInclusive.Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨r, Set.mem_insert r X⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    rcases Set.mem_insert_iff.mp hx with rfl | hxX
    · exact SimpleGraph.Reachable.refl _
    · have hreach₀ : ReflTransGen T₀.coe.Adj ⟨x, hT₀.1.symm ▸ hxX⟩ ⟨q, hT₀.1.symm ▸ hqX⟩ :=
        hT₀.2.1.isEnteringForest.reflTransGen_of_isSink_of_mem_carrier
          (W := T₀.coe.toWCC ⟨q, hT₀.1.symm ▸ hqX⟩) rfl
          (fun y hqy ↦ hT₀.2.2.2 y.1 ((Subdigraph.coe_adj T₀ _ _).mp hqy))
          (toWCC_eq_iff_reachable.mpr (hT₀.2.1.connected _ _))
      have hlift : ∀ {a b : T₀.verts}, ReflTransGen T₀.coe.Adj a b →
          ∀ (haT : a.1 ∈ T.verts) (hbT : b.1 ∈ T.verts),
          ReflTransGen T.coe.Adj ⟨a.1, haT⟩ ⟨b.1, hbT⟩ := by
        intro a b hab
        induction hab with
        | refl => intro _ _; exact .refl
        | @tail c d _ hcd ih =>
          intro haT hdT
          have hcT : c.1 ∈ T.verts := Set.mem_insert_of_mem r (hT₀.1 ▸ c.2)
          exact (ih haT hcT).tail
            ((Subdigraph.coe_adj T ⟨c.1, hcT⟩ ⟨d.1, hdT⟩).mpr
              (Or.inl ((Subdigraph.coe_adj T₀ c d).mp hcd)))
      have hall : ReflTransGen T.coe.Adj ⟨x, hx⟩ ⟨r, Set.mem_insert r X⟩ :=
        (hlift hreach₀ hx (Set.mem_insert_of_mem r hqX)).tail
          ((Subdigraph.coe_adj T ⟨q, Set.mem_insert_of_mem r hqX⟩
            ⟨r, Set.mem_insert r X⟩).mpr (Or.inr ⟨rfl, rfl⟩))
      have hwalk : ∀ {u v : T.verts}, ReflTransGen T.coe.Adj u v →
          T.coe.toSimpleGraphInclusive.Reachable u v := by
        intro u v huv
        induction huv with
        | refl => exact SimpleGraph.Reachable.refl _
        | @tail a b _ hab ih =>
          have hne : a ≠ b :=
            fun heq ↦ hT_forest.isLoopless a.1 (heq ▸ (Subdigraph.coe_adj T a b).mp hab)
          exact ih.trans (SimpleGraph.Adj.reachable ⟨hne, .inl hab⟩)
      exact (hwalk hall).symm
  have hT_ind : T.induce X = T₀ := by
    ext u v
    · simp only [Subdigraph.induce_verts]
      exact ⟨fun ⟨_, hu⟩ ↦ hT₀.1.symm ▸ hu,
        fun hu ↦ ⟨Set.mem_insert_of_mem r (hT₀.1 ▸ hu), hT₀.1 ▸ hu⟩⟩
    · simp only [Subdigraph.induce_adj, T]
      constructor
      · rintro ⟨(h | ⟨_, rfl⟩), _, hv⟩
        · exact h
        · exact (hrX hv).elim
      · intro h; exact ⟨Or.inl h, hT₀.1 ▸ T₀.fst_mem h, hT₀.1 ▸ T₀.snd_mem h⟩
  have hdiff : (T.verts \ X).ncard = 1 := by
    have hdiff_eq : T.verts \ X = {r} := by
      ext y; simp only [T, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hy, hyX⟩ ↦ hy.resolve_right hyX, fun h ↦ by subst h; exact ⟨Or.inl rfl, hrX⟩⟩
    rw [hdiff_eq, Set.ncard_singleton]
  have hout : ∀ x ∈ X, ∃ y, T.Adj x y := by
    intro x hxX
    by_cases hxq : x = q
    · subst hxq; exact ⟨r, Or.inr ⟨rfl, rfl⟩⟩
    · have hreach₀ : ReflTransGen T₀.coe.Adj ⟨x, hT₀.1.symm ▸ hxX⟩ ⟨q, hT₀.1.symm ▸ hqX⟩ :=
        hT₀.2.1.isEnteringForest.reflTransGen_of_isSink_of_mem_carrier
          (W := T₀.coe.toWCC ⟨q, hT₀.1.symm ▸ hqX⟩) rfl
          (fun y hqy ↦ hT₀.2.2.2 y.1 ((Subdigraph.coe_adj T₀ _ _).mp hqy))
          (toWCC_eq_iff_reachable.mpr (hT₀.2.1.connected _ _))
      rcases ReflTransGen.cases_head hreach₀ with heq | ⟨y, hxy, _⟩
      · exact (hxq (congrArg Subtype.val heq)).elim
      · exact ⟨y.1, Or.inl ((Subdigraph.coe_adj T₀ _ _).mp hxy)⟩
  have hT_out : T.IsOutRootedSubsetTree X :=
    ⟨⟨Subdigraph.isEnteringForest_iff_toDigraph.mpr hT_forest, hT_conn⟩,
      Set.subset_insert r X, hT_ind ▸ ⟨hT₀.1, hT₀.2.1⟩, hdiff, hout⟩
  have hsdiffY : T.verts \ X ⊆ Y := by
    intro z ⟨hzT, hzX⟩
    rcases Set.mem_insert_iff.mp hzT with rfl | hzX'
    · exact hrY
    · exact (hzX hzX').elim
  refine ⟨T, ⟨hdisj, hT_out, hsdiffY⟩, ?_⟩
  classical
  simp only [Subdigraph.totalWeight_eq_toDigraph, totalWeight_def, outWeight_def]
  have hdisj_arcs : Disjoint
      (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ Set.univ ∧ T₀.toDigraph.Adj p.1 p.2)
        (Classical.decPred _) Finset.univ)
      {(q, r)} := by
    rw [Finset.disjoint_singleton_right]
    intro hmem; rw [@Finset.mem_filter] at hmem
    exact hT₀.2.2.2 r hmem.2.2
  have hunion :
      (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ Set.univ ∧ T.toDigraph.Adj p.1 p.2)
        (Classical.decPred _) Finset.univ) =
      (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ Set.univ ∧ T₀.toDigraph.Adj p.1 p.2)
        (Classical.decPred _) Finset.univ) ∪ {(q, r)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton, Prod.mk.injEq, Subdigraph.toDigraph_adj, Set.mem_univ, T,
      Subdigraph.adj_mk]; rfl
  rw [hunion, Finset.sum_union hdisj_arcs, Finset.sum_singleton]

/-- **Equation `lxy` (Part 1)** (§2.1 line 216): for `X ∈ P.parts`,
`λ_X^∘ = inf_{Y ∈ P.parts \ {X}} λ_{XY}`. -/
theorem outRootedSubsetTreeWeight_eq_inf_partitionArcTreeWeight [DecidableEq V]
    (Ψ : Digraph V) (w : V → V → ℝ) (P : Finpartition (Finset.univ : Finset V))
    {X : Finset V} (hXP : X ∈ P.parts) :
    outRootedSubsetTreeWeight Ψ w (X : Set V) =
      (P.parts.erase X).inf fun Y ↦ partitionArcTreeWeight Ψ w (X : Set V) (Y : Set V) := by
  apply le_antisymm
  · rw [Finset.le_inf_iff]
    intro Y _
    rw [partitionArcTreeWeight_def, Finset.le_inf_iff]
    intro T hTmem
    exact outRootedSubsetTreeWeight_le_of_mem
      (mem_partitionArcTreeFinset.mp hTmem).isOutRootedSubsetTree
  · rw [outRootedSubsetTreeWeight_def, Finset.le_inf_iff]
    intro T hTmem
    have hT := mem_outRootedSubsetTreeFinset.mp hTmem
    obtain ⟨Y, ⟨hYP, hYX, hpart⟩, _⟩ :=
      (Subdigraph.isOutRootedSubsetTree_iff_existsUnique_part hXP).mp hT
    exact (Finset.inf_le (Finset.mem_erase.mpr ⟨hYX, hYP⟩)).trans
      (partitionArcTreeWeight_le_of_mem hpart)

/-- **Equation `lxy` (Part 2)** (§2.1 line 216): for disjoint subsets `X, Y`,
`λ_{XY} = inf_{q ∈ X} (λ_X^{•q} + inf_{r ∈ Y, Ψ.Adj q r} w q r)`. -/
theorem partitionArcTreeWeight_eq (Ψ : Digraph V) (w : V → V → ℝ) {X Y : Set V}
    (hdisj : Disjoint X Y) :
    partitionArcTreeWeight Ψ w X Y =
      (@Finset.filter V (fun q : V ↦ q ∈ X) (Classical.decPred _) Finset.univ).inf fun q ↦
        rootedSubsetTreeWeight Ψ w X q +
          (@Finset.filter V (fun r : V ↦ r ∈ Y ∧ Ψ.Adj q r) (Classical.decPred _) Finset.univ).inf
            fun r ↦ (w q r : WithTop ℝ) := by
  classical
  apply le_antisymm
  · rw [Finset.le_inf_iff]
    intro q hqmem
    have hqX : q ∈ X := (Finset.mem_filter.mp hqmem).2
    by_cases hT₀ : ∃ T₀ : Subdigraph Ψ, T₀.IsRootedSubsetTree X q
    · by_cases hr_ne :
          (@Finset.filter V (fun r : V ↦ r ∈ Y ∧ Ψ.Adj q r)
            (Classical.decPred _) Finset.univ).Nonempty
      · obtain ⟨T₀, hT₀_mem, hT₀_wt⟩ := exists_isRootedSubsetTree_totalWeight_eq (w := w) hT₀
        obtain ⟨r, hrmem, hr_wt⟩ := exists_mem_finset_eq_inf_withTop
          (@Finset.filter V (fun r : V ↦ r ∈ Y ∧ Ψ.Adj q r) (Classical.decPred _) Finset.univ)
          hr_ne (fun r ↦ w q r)
        have hrmem' : r ∈ Y ∧ Ψ.Adj q r := by
          rw [@Finset.mem_filter] at hrmem; exact hrmem.2
        obtain ⟨T, hT_mem, hT_wt⟩ :=
          attachOutArc_isPartitionArcTree w hdisj hqX hrmem'.1 hrmem'.2 hT₀_mem
        have hle := partitionArcTreeWeight_le_of_mem (w := w) hT_mem
        rw [hT_wt, WithTop.coe_add, hT₀_wt, hr_wt] at hle; exact hle
      · rw [Finset.not_nonempty_iff_eq_empty] at hr_ne
        rw [hr_ne, Finset.inf_empty, WithTop.add_top]; exact le_top
    · have htop : rootedSubsetTreeWeight Ψ w X q = ⊤ :=
        rootedSubsetTreeWeight_eq_top_iff.mpr (by push Not at hT₀; exact hT₀)
      rw [htop, WithTop.top_add]; exact le_top
  · rw [partitionArcTreeWeight_def, Finset.le_inf_iff]
    intro T hTmem
    have hT := mem_partitionArcTreeFinset.mp hTmem
    obtain ⟨r, ⟨hrY, hrX, hverts, hrsink, q, ⟨hqX, hqr, hTq⟩, hquniq⟩, _⟩ :=
      hT.existsUnique_arc_between
    have hT_arcs : ∀ u v : V, T.Adj u v ↔ (T.induce X).Adj u v ∨ (u = q ∧ v = r) :=
      hT.adj_iff_of_between hrX hverts hrsink hqX hqr hTq (fun q' hq' ↦ hquniq q' hq')
    have hwt : T.totalWeight w = (T.induce X).totalWeight w + w q r := by
      simp only [Subdigraph.totalWeight_eq_toDigraph, totalWeight_def, outWeight_def]
      have hdisj_arcs : Disjoint
          (@Finset.filter (V × V)
            (fun p : V × V ↦ p.1 ∈ Set.univ ∧ (T.induce X).toDigraph.Adj p.1 p.2)
            (Classical.decPred _) Finset.univ)
          {(q, r)} := by
        rw [Finset.disjoint_singleton_right]
        intro hmem; rw [@Finset.mem_filter] at hmem; exact hrX hmem.2.2.2.2
      have hunion :
          (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ Set.univ ∧ T.toDigraph.Adj p.1 p.2)
            (Classical.decPred _) Finset.univ) =
          (@Finset.filter (V × V)
            (fun p : V × V ↦ p.1 ∈ Set.univ ∧ (T.induce X).toDigraph.Adj p.1 p.2)
            (Classical.decPred _) Finset.univ) ∪ {(q, r)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_singleton, Prod.mk.injEq, Subdigraph.toDigraph_adj, Set.mem_univ]
        exact hT_arcs u v
      rw [hunion, Finset.sum_union hdisj_arcs, Finset.sum_singleton]
    have hq_inf :
        (@Finset.filter V (fun q' : V ↦ q' ∈ X) (Classical.decPred _) Finset.univ).inf
            (fun q' ↦ rootedSubsetTreeWeight Ψ w X q' +
              (@Finset.filter V (fun r' : V ↦ r' ∈ Y ∧ Ψ.Adj q' r')
                (Classical.decPred _) Finset.univ).inf fun r' ↦ (w q' r' : WithTop ℝ)) ≤
          rootedSubsetTreeWeight Ψ w X q +
            (@Finset.filter V (fun r' : V ↦ r' ∈ Y ∧ Ψ.Adj q r')
              (Classical.decPred _) Finset.univ).inf fun r' ↦ (w q r' : WithTop ℝ) :=
      Finset.inf_le (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hqX)
    refine hq_inf.trans ?_
    rw [hwt, WithTop.coe_add]
    exact add_le_add (rootedSubsetTreeWeight_le_of_mem hTq) (Finset.inf_le (by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hrY, T.adj_sub hqr⟩))

end PartitionArcWeights

/-! ### Digraph Splitting `Ψ|ℵ` and Splitting Arc Weights (§2.2) -/

section SubdigraphLE

variable {V : Type*}

/-- Lift a subdigraph `T : Subdigraph Ψ₁` to `Subdigraph Ψ₂` along `Ψ₁ ≤ Ψ₂`. -/
@[expose] def Subdigraph.mapOfLE {Ψ₁ Ψ₂ : Digraph V} (hle : Ψ₁ ≤ Ψ₂) (T : Subdigraph Ψ₁) :
    Subdigraph Ψ₂ where
  verts := T.verts
  arcs := T.arcs
  adj_sub' h := hle (T.adj_sub' h)
  fst_mem' h := T.fst_mem' h
  snd_mem' h := T.snd_mem' h

@[simp] theorem Subdigraph.mapOfLE_verts {Ψ₁ Ψ₂ : Digraph V} (hle : Ψ₁ ≤ Ψ₂) (T : Subdigraph Ψ₁) :
    (T.mapOfLE hle).verts = T.verts := rfl

@[simp, grind =] theorem Subdigraph.mapOfLE_adj {Ψ₁ Ψ₂ : Digraph V} (hle : Ψ₁ ≤ Ψ₂)
    (T : Subdigraph Ψ₁) (u v : V) : (T.mapOfLE hle).Adj u v ↔ T.Adj u v := by rfl

@[simp] theorem Subdigraph.mapOfLE_toDigraph {Ψ₁ Ψ₂ : Digraph V} (hle : Ψ₁ ≤ Ψ₂)
    (T : Subdigraph Ψ₁) : (T.mapOfLE hle).toDigraph = T.toDigraph := rfl

@[simp] theorem Subdigraph.mapOfLE_coe {Ψ₁ Ψ₂ : Digraph V} (hle : Ψ₁ ≤ Ψ₂)
    (T : Subdigraph Ψ₁) : (T.mapOfLE hle).coe = T.coe := rfl

end SubdigraphLE

section WeightMonotonicity

variable {V : Type*} [Fintype V]

/-- Weight monotonicity for `λ_D^•` under spanning subdigraph inclusion `Ψ₁ ≤ Ψ₂`
(§2.3 Eq. `leq`). -/
theorem subsetTreeWeight_le_of_le {Ψ₁ Ψ₂ : Digraph V} (hle : Ψ₁ ≤ Ψ₂) (w : V → V → ℝ)
    (D : Set V) :
    subsetTreeWeight Ψ₂ w D ≤ subsetTreeWeight Ψ₁ w D := by
  rw [subsetTreeWeight_def (Ψ := Ψ₁), Finset.le_inf_iff]
  intro T hTmem
  obtain ⟨hverts, htree⟩ := mem_subsetTreeFinset.mp hTmem
  exact subsetTreeWeight_le_of_mem (T := T.mapOfLE hle) ⟨hverts, htree⟩

/-- Weight monotonicity for `λ_{XY}` under spanning subdigraph inclusion `Ψ₁ ≤ Ψ₂`
(§2.3 Eq. `leq`). -/
theorem partitionArcTreeWeight_le_of_le {Ψ₁ Ψ₂ : Digraph V} (hle : Ψ₁ ≤ Ψ₂) (w : V → V → ℝ)
    (X Y : Set V) :
    partitionArcTreeWeight Ψ₂ w X Y ≤ partitionArcTreeWeight Ψ₁ w X Y := by
  rw [partitionArcTreeWeight_def (Ψ := Ψ₁), Finset.le_inf_iff]
  intro T hTmem
  obtain ⟨hdisj, htree, hsub⟩ := mem_partitionArcTreeFinset.mp hTmem
  exact partitionArcTreeWeight_le_of_mem (T := T.mapOfLE hle) ⟨hdisj, htree, hsub⟩

end WeightMonotonicity

section DigraphSplittingDef

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A digraph `Ψ` is *tree-divisible* by a partition `P` of `Finset.univ` if `T_X^•(Ψ) ≠ ∅` for
every part `X ∈ P.parts` (§2.2 line 225). -/
@[expose] def IsTreeDivisibleBy (Ψ : Digraph V)
    (P : Finpartition (Finset.univ : Finset V)) : Prop :=
  ∀ X ∈ P.parts, ∃ T : Subdigraph Ψ, T.IsSubsetTree (X : Set V)

lemma isTreeDivisibleBy_def (Ψ : Digraph V) (P : Finpartition (Finset.univ : Finset V)) :
    IsTreeDivisibleBy Ψ P =
      (∀ X ∈ P.parts, ∃ T : Subdigraph Ψ, T.IsSubsetTree (X : Set V)) := rfl

@[simp, grind =]
theorem isTreeDivisibleBy_iff {Ψ : Digraph V} {P : Finpartition (Finset.univ : Finset V)} :
    IsTreeDivisibleBy Ψ P ↔
      ∀ X ∈ P.parts, ∃ T : Subdigraph Ψ, T.IsSubsetTree (X : Set V) := .rfl

/-- If a spanning subdigraph `Ψ₁ ≤ Ψ₂` is tree-divisible by `P`, then `Ψ₂` is tree-divisible by
`P` (§2.2 line 232). -/
theorem IsTreeDivisibleBy.mono {Ψ₁ Ψ₂ : Digraph V} (hle : Ψ₁ ≤ Ψ₂)
    {P : Finpartition (Finset.univ : Finset V)} (h : IsTreeDivisibleBy Ψ₁ P) :
    IsTreeDivisibleBy Ψ₂ P := by
  intro X hXP
  obtain ⟨T, hverts, htree⟩ := h X hXP
  exact ⟨T.mapOfLE hle, hverts, htree⟩

/-- The *splitting digraph* `Ψ^ℵ = Ψ|ℵ` on vertex set `P.parts`: `(X, Y)` is an arc iff `X ≠ Y`
and `T_{XY}(Ψ) ≠ ∅` (§2.2 line 225). -/
@[expose] def splittingDigraph (Ψ : Digraph V) (P : Finpartition (Finset.univ : Finset V)) :
    Digraph P.parts where
  Adj X Y := X ≠ Y ∧ ∃ T : Subdigraph Ψ, T.IsPartitionArcTree (X.1 : Set V) (Y.1 : Set V)

lemma splittingDigraph_def (Ψ : Digraph V) (P : Finpartition (Finset.univ : Finset V)) :
    splittingDigraph Ψ P =
      ⟨fun X Y ↦ X ≠ Y ∧ ∃ T : Subdigraph Ψ, T.IsPartitionArcTree (X.1 : Set V) (Y.1 : Set V)⟩ :=
  rfl

@[simp, grind =]
theorem splittingDigraph_adj {Ψ : Digraph V} {P : Finpartition (Finset.univ : Finset V)}
    {X Y : P.parts} :
    (splittingDigraph Ψ P).Adj X Y ↔
      X ≠ Y ∧ ∃ T : Subdigraph Ψ, T.IsPartitionArcTree (X.1 : Set V) (Y.1 : Set V) := .rfl

theorem splittingDigraph_isLoopless (Ψ : Digraph V) (P : Finpartition (Finset.univ : Finset V)) :
    (splittingDigraph Ψ P).IsLoopless := fun _ h ↦ h.1 rfl

theorem splittingDigraph_mono {Ψ₁ Ψ₂ : Digraph V} (hle : Ψ₁ ≤ Ψ₂)
    (P : Finpartition (Finset.univ : Finset V)) :
    splittingDigraph Ψ₁ P ≤ splittingDigraph Ψ₂ P := by
  rintro X Y ⟨hne, T, hdisj, htree, hsub⟩
  exact ⟨hne, T.mapOfLE hle, hdisj, htree, hsub⟩

/-- Whenever `(Ψ|ℵ).Adj X Y`, both `partitionArcTreeWeight Ψ w X.1 Y.1` and
`subsetTreeWeight Ψ w X.1` are finite (`≠ ⊤`) (§2.2 line 227). -/
theorem partitionArcTreeWeight_ne_top_of_splittingDigraph_adj {Ψ : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} {w : V → V → ℝ} {X Y : P.parts}
    (hadj : (splittingDigraph Ψ P).Adj X Y) :
    partitionArcTreeWeight Ψ w (X.1 : Set V) (Y.1 : Set V) ≠ ⊤ := by
  intro htop
  rw [partitionArcTreeWeight_eq_top_iff] at htop
  obtain ⟨_, T, hT⟩ := hadj
  exact htop T hT

theorem subsetTreeWeight_ne_top_of_splittingDigraph_adj {Ψ : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} {w : V → V → ℝ} {X Y : P.parts}
    (hadj : (splittingDigraph Ψ P).Adj X Y) :
    subsetTreeWeight Ψ w (X.1 : Set V) ≠ ⊤ := by
  intro htop
  rw [subsetTreeWeight_eq_top_iff] at htop
  obtain ⟨_, T, hT⟩ := hadj
  exact htop (T.induce (X.1 : Set V)) hT.isOutRootedSubsetTree.2.2.1

/-- Weight `ψ^ℵ_{XY} = λ_{XY} - λ_X^•` of an arc `(X, Y)` of the splitting digraph `Ψ|ℵ`
(§2.2 Eqs. `wei`, `vxy`, lines 237, 249). -/
@[expose] noncomputable def splittingWeight (Ψ : Digraph V) (w : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) (X Y : P.parts) : ℝ :=
  @dite _ ((splittingDigraph Ψ P).Adj X Y) (Classical.dec _)
    (fun hadj ↦
      (partitionArcTreeWeight Ψ w (X.1 : Set V) (Y.1 : Set V)).untop
        (partitionArcTreeWeight_ne_top_of_splittingDigraph_adj hadj) -
      (subsetTreeWeight Ψ w (X.1 : Set V)).untop
        (subsetTreeWeight_ne_top_of_splittingDigraph_adj hadj))
    (fun _ ↦ 0)

lemma splittingWeight_def {Ψ : Digraph V} (w : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) (X Y : P.parts) :
    splittingWeight Ψ w P X Y =
      @dite _ ((splittingDigraph Ψ P).Adj X Y) (Classical.dec _)
        (fun hadj ↦
          (partitionArcTreeWeight Ψ w (X.1 : Set V) (Y.1 : Set V)).untop
            (partitionArcTreeWeight_ne_top_of_splittingDigraph_adj hadj) -
          (subsetTreeWeight Ψ w (X.1 : Set V)).untop
            (subsetTreeWeight_ne_top_of_splittingDigraph_adj hadj))
        (fun _ ↦ 0) := rfl

theorem splittingWeight_of_not_adj {Ψ : Digraph V} (w : V → V → ℝ)
    {P : Finpartition (Finset.univ : Finset V)} {X Y : P.parts}
    (hnadj : ¬ (splittingDigraph Ψ P).Adj X Y) :
    splittingWeight Ψ w P X Y = 0 :=
  dite_eq_right fun h ↦ (hnadj h).elim

/-- Core identity `(ψ^ℵ_{XY} : WithTop ℝ) + λ_X^• = λ_{XY}` for every arc `(X, Y)` of `Ψ|ℵ`. -/
theorem coe_splittingWeight_add_subsetTreeWeight {Ψ : Digraph V} (w : V → V → ℝ)
    {P : Finpartition (Finset.univ : Finset V)} {X Y : P.parts}
    (hadj : (splittingDigraph Ψ P).Adj X Y) :
    (splittingWeight Ψ w P X Y : WithTop ℝ) + subsetTreeWeight Ψ w (X.1 : Set V) =
      partitionArcTreeWeight Ψ w (X.1 : Set V) (Y.1 : Set V) := by
  have hsw : splittingWeight Ψ w P X Y =
      (partitionArcTreeWeight Ψ w (X.1 : Set V) (Y.1 : Set V)).untop
        (partitionArcTreeWeight_ne_top_of_splittingDigraph_adj hadj) -
      (subsetTreeWeight Ψ w (X.1 : Set V)).untop
        (subsetTreeWeight_ne_top_of_splittingDigraph_adj hadj) :=
    by rw [splittingWeight_def]; split_ifs; rfl
  rw [hsw]
  nth_rw 2 [← WithTop.coe_untop (subsetTreeWeight Ψ w (X.1 : Set V))
    (subsetTreeWeight_ne_top_of_splittingDigraph_adj hadj)]
  rw [← WithTop.coe_add, sub_add_cancel, WithTop.coe_untop]

end DigraphSplittingDef

section UnweightedSplitting

variable {V : Type*} [Fintype V]

private lemma arcCount_subdigraph_eq_filter_card {Ψ : Digraph V} (T : Subdigraph Ψ)
    [Fintype T.verts] :
    (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ Set.univ ∧ T.toDigraph.Adj p.1 p.2)
      (Classical.decPred _) Finset.univ).card = T.coe.arcCount := by
  classical
  rw [Digraph.arcCount_eq_card_filter]
  refine Finset.card_bij
    (fun p hp ↦ (⟨p.1, T.fst_mem (by rw [@Finset.mem_filter] at hp; exact hp.2.2)⟩,
      ⟨p.2, T.snd_mem (by rw [@Finset.mem_filter] at hp; exact hp.2.2)⟩))
    (fun p hp ↦ by
      rw [@Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, (Subdigraph.coe_adj T _ _).mpr hp.2.2⟩)
    (fun p₁ _ p₂ _ h ↦ by
      cases p₁; cases p₂; simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
      exact Prod.ext h.1 h.2)
    (fun ⟨a, b⟩ hab ↦ by
      rw [@Finset.mem_filter] at hab
      refine ⟨(a.1, b.1), ?_, rfl⟩
      rw [@Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Set.mem_univ _, (Subdigraph.coe_adj T _ _).mp hab.2⟩)

/-- For an unweighted digraph (`w _ _ = 1`), every arc of `Ψ|ℵ` has splitting weight `1`
(§2.2 line 244). -/
theorem splittingWeight_eq_one_of_const_one [DecidableEq V] {Ψ : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} {X Y : P.parts}
    (hadj : (splittingDigraph Ψ P).Adj X Y) :
    splittingWeight Ψ (fun _ _ ↦ (1 : ℝ)) P X Y = 1 := by
  have hsub_wt : ∀ T : Subdigraph Ψ, T.IsSubsetTree (X.1 : Set V) →
      T.totalWeight (fun _ _ ↦ (1 : ℝ)) = ((X.1.card - 1 : ℕ) : ℝ) := by
    intro T hT
    let _ : Fintype T.verts := Fintype.ofFinite _
    have hcard : T.coe.arcCount + 1 = Fintype.card T.verts := hT.2.arcCount_add_one_eq_card
    have hvcard : Fintype.card T.verts = X.1.card := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hT.1, Set.ncard_coe_finset]
    simp only [Subdigraph.totalWeight_eq_toDigraph, totalWeight_def, outWeight_def,
      Finset.sum_const, nsmul_eq_mul, mul_one, arcCount_subdigraph_eq_filter_card]
    norm_cast; omega
  have harc_wt : ∀ T : Subdigraph Ψ, T.IsPartitionArcTree (X.1 : Set V) (Y.1 : Set V) →
      T.totalWeight (fun _ _ ↦ (1 : ℝ)) = (X.1.card : ℝ) := by
    intro T hT
    let _ : Fintype T.verts := Fintype.ofFinite _
    obtain ⟨r, ⟨_, hrX, hverts, _⟩, _⟩ := hT.existsUnique_arc_between
    have hcard : T.coe.arcCount + 1 = Fintype.card T.verts :=
      hT.isOutRootedSubsetTree.1.arcCount_add_one_eq_card
    have hvcard : Fintype.card T.verts = X.1.card + 1 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hverts,
        Set.ncard_insert_of_notMem hrX, Set.ncard_coe_finset]
    simp only [Subdigraph.totalWeight_eq_toDigraph, totalWeight_def, outWeight_def,
      Finset.sum_const, nsmul_eq_mul, mul_one, arcCount_subdigraph_eq_filter_card]
    norm_cast; omega
  have hsub_val : subsetTreeWeight Ψ (fun _ _ ↦ (1 : ℝ)) (X.1 : Set V) =
      (((X.1.card - 1 : ℕ) : ℝ) : WithTop ℝ) := by
    apply le_antisymm
    · obtain ⟨_, T, hT⟩ := hadj
      have hTX := hT.isOutRootedSubsetTree.2.2.1
      exact (hsub_wt _ hTX) ▸ subsetTreeWeight_le_of_mem hTX
    · rw [subsetTreeWeight_def, Finset.le_inf_iff]
      intro T hTmem
      rw [hsub_wt T (mem_subsetTreeFinset.mp hTmem)]
  have harc_val : partitionArcTreeWeight Ψ (fun _ _ ↦ (1 : ℝ)) (X.1 : Set V) (Y.1 : Set V) =
      ((X.1.card : ℝ) : WithTop ℝ) := by
    apply le_antisymm
    · obtain ⟨_, T, hT⟩ := hadj
      exact (harc_wt T hT) ▸ partitionArcTreeWeight_le_of_mem hT
    · rw [partitionArcTreeWeight_def, Finset.le_inf_iff]
      intro T hTmem
      rw [harc_wt T (mem_partitionArcTreeFinset.mp hTmem)]
  have h1 : (partitionArcTreeWeight Ψ (fun _ _ ↦ (1 : ℝ)) (X.1 : Set V) (Y.1 : Set V)).untop
      (partitionArcTreeWeight_ne_top_of_splittingDigraph_adj hadj) = (X.1.card : ℝ) := by
    rw [← WithTop.coe_inj, WithTop.coe_untop, harc_val]
  have h2 : (subsetTreeWeight Ψ (fun _ _ ↦ (1 : ℝ)) (X.1 : Set V)).untop
      (subsetTreeWeight_ne_top_of_splittingDigraph_adj hadj) = ((X.1.card - 1 : ℕ) : ℝ) := by
    rw [← WithTop.coe_inj, WithTop.coe_untop, hsub_val]
  have hpos : 1 ≤ X.1.card :=
    Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (P.ne_bot X.2))
  have hsw : splittingWeight Ψ (fun _ _ ↦ (1 : ℝ)) P X Y =
      (X.1.card : ℝ) - ((X.1.card - 1 : ℕ) : ℝ) := by
    unfold splittingWeight; split_ifs; rw [h1, h2]
  rw [hsw, Nat.cast_sub hpos, Nat.cast_one]
  ring

end UnweightedSplitting

end Papers.arxiv_2507_11909

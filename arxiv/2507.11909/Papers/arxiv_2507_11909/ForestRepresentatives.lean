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

public import Papers.arxiv_2507_11909.DigraphSplitting

/-!
# Divisible Entering Forests, Representatives, and Propositions 1–6 (§2.3)

Formalization of Subsection 2.3 (tree-divisibility of spanning entering forests, **Proposition 1**,
**Proposition 2**, labeled/unlabeled partition decomposition `ℵ = ℵ_F^• ∪ ℵ_F^∘`,
**Proposition 3**, representatives and principals, **Proposition 4**, **Proposition 5**, and
**Proposition 6** `Eq. fv` / `Eq. weifa`) from V. A. Buslov, *Splitting a graph by a given
partition of the set of vertices based on the minimum weight of the induced trees*
(`Splitting.tex`, `arXiv:2507.11909v2`).

## Main declarations

* **Forest tree-divisibility (`§2.3`)**: `IsDivisibleEnteringForest`,
  `IsDivisibleEnteringForest.isTreeDivisibleBy`, `partRootOfDivisible`.
* **Propositions 1–3 (`§2.3`)**:
  `IsDivisibleEnteringForest.subsingleton_roots_in_part` (**Proposition 1**),
  `IsDivisibleEnteringForest.le_card_parts` (**Proposition 2**),
  `forestLabeledParts`, `forestUnlabeledParts`,
  `IsDivisibleEnteringForest.splittingDigraph_mem_kEnteringForests_and_arcCount`
  (**Proposition 3**).
* **Representatives, principals & Propositions 4–6 (`§2.3`)**:
  `IsRepresentative`, `IsPrincipal`,
  `existsUnique_representative` (**Proposition 4**),
  `exists_principal` (**Proposition 5**),
  `splittingWeight_forest_eq` (**Proposition 6**).

## Source correspondence

* `Splitting.tex` §2.3 (lines 505–579): tree-divisible spanning forests, **Propositions 1–6**,
  representatives, principals, and `Eq. fv` / `Eq. weifa`.

## Formalization Notes

None in the sections formalized here.
-/

public section

open Finset Function Relation Digraph

namespace Papers.arxiv_2507_11909

section ForestRepresentatives

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A digraph `F` is a *tree-divisible entering forest* with respect to partition `P` if `F` is an
entering forest and `F|_X` is an entering tree on `X` for every `X ∈ P.parts` (§2.3 line 505). -/
@[expose] def IsDivisibleEnteringForest (F : Digraph V)
    (P : Finpartition (Finset.univ : Finset V)) : Prop :=
  IsEnteringForest F ∧
    ∀ X ∈ P.parts,
      ((Subdigraph.ofDigraph F (le_refl F)).induce (X : Set V)).IsSubsetTree (X : Set V)

lemma isDivisibleEnteringForest_def (F : Digraph V)
    (P : Finpartition (Finset.univ : Finset V)) :
    IsDivisibleEnteringForest F P =
      (IsEnteringForest F ∧
        ∀ X ∈ P.parts,
          ((Subdigraph.ofDigraph F (le_refl F)).induce (X : Set V)).IsSubsetTree (X : Set V)) :=
  rfl

@[simp, grind =]
theorem isDivisibleEnteringForest_iff {F : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} :
    IsDivisibleEnteringForest F P ↔
      IsEnteringForest F ∧
        ∀ X ∈ P.parts,
          ((Subdigraph.ofDigraph F (le_refl F)).induce (X : Set V)).IsSubsetTree (X : Set V) :=
  .rfl

theorem IsDivisibleEnteringForest.isEnteringForest {F : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} (h : IsDivisibleEnteringForest F P) :
    IsEnteringForest F := h.1

theorem IsDivisibleEnteringForest.isTreeDivisibleBy {Ψ F : Digraph V} (hFΨ : F ≤ Ψ)
    {P : Finpartition (Finset.univ : Finset V)} (h : IsDivisibleEnteringForest F P) :
    IsTreeDivisibleBy Ψ P := by
  intro X hXP
  obtain ⟨hverts, htree⟩ := h.2 X hXP
  exact ⟨((Subdigraph.ofDigraph F (le_refl F)).induce (X : Set V)).mapOfLE hFΨ, hverts, htree⟩

/-- Canonical root `q_X ∈ X` of the induced entering tree `F|_X` for a divisible entering forest
`F`. -/
noncomputable def partRootOfDivisible {F : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} (hdiv : IsDivisibleEnteringForest F P)
    (X : P.parts) : V :=
  ((hdiv.2 X.1 X.2).2.existsUnique_root).choose

theorem partRootOfDivisible_mem {F : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} (hdiv : IsDivisibleEnteringForest F P)
    (X : P.parts) : partRootOfDivisible hdiv X ∈ X.1 := by
  have hspec := ((hdiv.2 X.1 X.2).2.existsUnique_root).choose_spec.1.1
  have hverts := (hdiv.2 X.1 X.2).1
  exact Finset.mem_coe.mp (hverts ▸ hspec)

theorem partRootOfDivisible_isSink_induce {F : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} (hdiv : IsDivisibleEnteringForest F P)
    (X : P.parts) :
    ∀ w, ¬ ((Subdigraph.ofDigraph F (le_refl F)).induce (X.1 : Set V)).Adj
      (partRootOfDivisible hdiv X) w :=
  ((hdiv.2 X.1 X.2).2.existsUnique_root).choose_spec.1.2

theorem partRootOfDivisible_eq_of_isSink_induce {F : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} (hdiv : IsDivisibleEnteringForest F P)
    {X : P.parts} {x : V} (hxX : x ∈ X.1)
    (hxsink : ∀ w, ¬ ((Subdigraph.ofDigraph F (le_refl F)).induce (X.1 : Set V)).Adj x w) :
    x = partRootOfDivisible hdiv X :=
  ((hdiv.2 X.1 X.2).2.existsUnique_root).choose_spec.2 x ⟨⟨Set.mem_univ x, hxX⟩, hxsink⟩

theorem reflTransGen_partRootOfDivisible {F : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} (hdiv : IsDivisibleEnteringForest F P)
    {X : P.parts} {x : V} (hxX : x ∈ X.1) :
    ReflTransGen F.Adj x (partRootOfDivisible hdiv X) := by
  let indX := (Subdigraph.ofDigraph F (le_refl F)).induce (X.1 : Set V)
  obtain ⟨_, htreeX⟩ := hdiv.2 X.1 X.2
  have hqX_mem : partRootOfDivisible hdiv X ∈ indX.verts :=
    ⟨Set.mem_univ _, partRootOfDivisible_mem hdiv X⟩
  have hqX_sink : indX.coe.IsSink ⟨partRootOfDivisible hdiv X, hqX_mem⟩ := fun y hqy ↦
    partRootOfDivisible_isSink_induce hdiv X y.1 ((Subdigraph.coe_adj indX _ _).mp hqy)
  have hr := htreeX.1.reflTransGen_of_isSink_of_mem_carrier
    (W := indX.coe.toWCC ⟨partRootOfDivisible hdiv X, hqX_mem⟩) rfl hqX_sink
    (toWCC_eq_iff_reachable.mpr
      (htreeX.2 ⟨x, Set.mem_univ x, hxX⟩ ⟨partRootOfDivisible hdiv X, hqX_mem⟩))
  have hsub : ∀ {u v : indX.verts}, ReflTransGen indX.coe.Adj u v → ReflTransGen F.Adj u.1 v.1 := by
    intro u v huv; induction huv with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail ((Subdigraph.coe_adj indX _ _).mp hstep).1
  exact hsub hr

/-- **Proposition 1** (§2.3 lines 507–513): If a spanning forest `F` is tree-divisible by a
partition `P`, then any part `X ∈ P.parts` contains at most one root (sink) of `F`. -/
theorem IsDivisibleEnteringForest.subsingleton_roots_in_part {F : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} (h : IsDivisibleEnteringForest F P)
    {X : Finset V} (hXP : X ∈ P.parts) :
    {x : V | x ∈ X ∧ F.IsSink x}.Subsingleton := by
  obtain ⟨_, htree⟩ := h.2 X hXP
  obtain ⟨q, _, hquniq⟩ := htree.existsUnique_root
  intro x hx y hy
  have hxsink : ∀ w, ¬ ((Subdigraph.ofDigraph F (le_refl F)).induce (X : Set V)).Adj x w :=
    fun w hxw ↦ hx.2 w hxw.1
  have hysink : ∀ w, ¬ ((Subdigraph.ofDigraph F (le_refl F)).induce (X : Set V)).Adj y w :=
    fun w hyw ↦ hy.2 w hyw.1
  have hxq : x = q := hquniq x ⟨⟨Set.mem_univ x, hx.1⟩, hxsink⟩
  have hyq : y = q := hquniq y ⟨⟨Set.mem_univ y, hy.1⟩, hysink⟩
  exact hxq.trans hyq.symm

/-- **Proposition 2** (§2.3 lines 515–521): If `F ∈ F^k(Ψ)` is tree-divisible by partition `P`,
then `k ≤ |P.parts|`. -/
theorem IsDivisibleEnteringForest.le_card_parts {Ψ F : Digraph V} {k : ℕ}
    (hF : F ∈ kEnteringForests Ψ k) {P : Finpartition (Finset.univ : Finset V)}
    (hdiv : IsDivisibleEnteringForest F P) :
    k ≤ P.parts.card := by
  classical
  rw [← hF.2.2]
  refine Finset.card_le_card_of_injOn (fun x ↦ P.part x)
    (fun x _ ↦ (P.part_mem).mpr (Finset.mem_univ x))
    (fun x hx y hy heq ↦ ?_)
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  dsimp only at heq
  have hxpart : x ∈ P.part x := P.mem_part (Finset.mem_univ x)
  have hypart : y ∈ P.part x := by rw [heq]; exact P.mem_part (Finset.mem_univ y)
  exact hdiv.subsingleton_roots_in_part ((P.part_mem).mpr (Finset.mem_univ x))
    ⟨hxpart, hx⟩ ⟨hypart, hy⟩

/-- The sub-collection `ℵ_F^• ⊆ P.parts` of parts containing a root of `F` (§2.3 line 526). -/
noncomputable def forestLabeledParts (F : Digraph V)
    (P : Finpartition (Finset.univ : Finset V)) : Finset (Finset V) := by
  classical
  exact P.parts.filter fun Z ↦ ∃ r ∈ Z, F.IsSink r

/-- The sub-collection `ℵ_F^∘ = P.parts \ ℵ_F^•` of parts containing no root of `F`
(§2.3 line 526). -/
noncomputable def forestUnlabeledParts (F : Digraph V)
    (P : Finpartition (Finset.univ : Finset V)) : Finset (Finset V) :=
  P.parts \ forestLabeledParts F P

@[simp, grind =]
theorem mem_forestLabeledParts_iff {F : Digraph V} {P : Finpartition (Finset.univ : Finset V)}
    {Z : Finset V} :
    Z ∈ forestLabeledParts F P ↔ Z ∈ P.parts ∧ ∃ r ∈ Z, F.IsSink r := by
  classical simp [forestLabeledParts]

@[simp, grind =]
theorem mem_forestUnlabeledParts_iff {F : Digraph V} {P : Finpartition (Finset.univ : Finset V)}
    {X : Finset V} :
    X ∈ forestUnlabeledParts F P ↔ X ∈ P.parts ∧ ∀ r ∈ X, ¬ F.IsSink r := by
  classical
  simp only [forestUnlabeledParts, Finset.mem_sdiff, mem_forestLabeledParts_iff]
  push Not
  tauto

/-- Characterization of arcs of `splittingDigraph F P` for a divisible entering forest `F`:
`(X, Y)` is an arc iff `X ≠ Y` and there exist `x ∈ X`, `y ∈ Y` with `F.Adj x y`. -/
theorem IsDivisibleEnteringForest.splittingDigraph_adj_iff {F : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} (hdiv : IsDivisibleEnteringForest F P)
    (X Y : P.parts) :
    (splittingDigraph F P).Adj X Y ↔ X ≠ Y ∧ ∃ x ∈ X.1, ∃ y ∈ Y.1, F.Adj x y := by
  constructor
  · rintro ⟨hne, T, hT⟩
    obtain ⟨r, ⟨hrY, _, _, _, ⟨q, ⟨hqX, hqr, _⟩, _⟩⟩, _⟩ := hT.existsUnique_arc_between
    exact ⟨hne, q, hqX, r, hrY, T.adj_sub hqr⟩
  · rintro ⟨hne, x, hxX, y, hyY, hxy⟩
    have hdisj : Disjoint (X.1 : Set V) (Y.1 : Set V) :=
      Finset.disjoint_coe.mpr (P.disjoint X.2 Y.2 (Subtype.coe_ne_coe.mpr hne))
    obtain ⟨hverts, htree⟩ := hdiv.2 X.1 X.2
    have hxsink : ∀ w, ¬ ((Subdigraph.ofDigraph F (le_refl F)).induce (X.1 : Set V)).Adj x w := by
      rintro w ⟨hxw, _, hwX⟩
      exact Set.disjoint_left.mp hdisj hwX ((hdiv.1.eq_of_adj_left hxw hxy) ▸ hyY)
    have hTq : ((Subdigraph.ofDigraph F (le_refl F)).induce (X.1 : Set V)).IsRootedSubsetTree
        (X.1 : Set V) x := ⟨hverts, htree, hxX, hxsink⟩
    obtain ⟨T, hT, _⟩ :=
      attachOutArc_isPartitionArcTree (fun _ _ ↦ (0 : ℝ)) hdisj hxX hyY hxy hTq
    exact ⟨hne, T, hT⟩

/-- In a divisible entering forest `F`, `Z : P.parts` is a sink of `splittingDigraph F P` iff
`Z.1 ∈ forestLabeledParts F P`. -/
theorem IsDivisibleEnteringForest.splittingDigraph_isSink_iff {F : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} (hdiv : IsDivisibleEnteringForest F P)
    (Z : P.parts) :
    (splittingDigraph F P).IsSink Z ↔ Z.1 ∈ forestLabeledParts F P := by
  rw [isSink_iff, mem_forestLabeledParts_iff]
  simp only [Z.2, true_and, hdiv.splittingDigraph_adj_iff]
  constructor
  · intro hno
    by_contra hnoSink
    push Not at hnoSink
    obtain ⟨hverts, htree⟩ := hdiv.2 Z.1 Z.2
    obtain ⟨q, ⟨hqZ_verts, hqsink⟩, _⟩ := htree.existsUnique_root
    have hqZ : q ∈ Z.1 := Finset.mem_coe.mp (hverts ▸ hqZ_verts)
    have hnq : ¬ F.IsSink q := hnoSink q hqZ
    rw [isSink_iff] at hnq; push Not at hnq
    obtain ⟨y, hqy⟩ := hnq
    have hyZ : y ∉ Z.1 := fun hyZ ↦ hqsink y ⟨hqy, hqZ, hyZ⟩
    obtain ⟨Y, hYP, hyY⟩ := P.exists_mem (Finset.mem_univ y)
    have hZY : Z ≠ ⟨Y, hYP⟩ := fun heq ↦ hyZ (heq ▸ hyY)
    exact hno ⟨Y, hYP⟩ ⟨hZY, q, hqZ, y, hyY, hqy⟩
  · rintro ⟨r, hrZ, hrsink⟩ Y ⟨hZY, x, hxZ, y, hyY, hxy⟩
    have hyZ : y ∉ Z.1 := fun hyZ ↦
      Finset.disjoint_left.mp (P.disjoint Z.2 Y.2 (Subtype.coe_ne_coe.mpr hZY)) hyZ hyY
    have hxsink : ∀ w, ¬ ((Subdigraph.ofDigraph F (le_refl F)).induce (Z.1 : Set V)).Adj x w :=
      fun w ⟨hxw, _, hwZ⟩ ↦ hyZ ((hdiv.1.eq_of_adj_left hxw hxy) ▸ hwZ)
    have hrsink' : ∀ w, ¬ ((Subdigraph.ofDigraph F (le_refl F)).induce (Z.1 : Set V)).Adj r w :=
      fun w ⟨hrw, _, _⟩ ↦ hrsink w hrw
    have hxr : x = r :=
      (partRootOfDivisible_eq_of_isSink_induce hdiv hxZ hxsink).trans
        (partRootOfDivisible_eq_of_isSink_induce hdiv hrZ hrsink').symm
    exact hrsink y (hxr ▸ hxy)

/-- **Proposition 3** (§2.3 lines 526–531): If `F ∈ F^k(Ψ)` is tree-divisible by partition `P`,
then `F|ℵ` is a `k`-component entering forest on `P.parts` whose sink set is `ℵ_F^•`, with
`|ℵ_F^•| = k` and `|A(F|ℵ)| + k = |P.parts|`. -/
theorem IsDivisibleEnteringForest.splittingDigraph_mem_kEnteringForests_and_arcCount
    {Ψ F : Digraph V} {k : ℕ} (hF : F ∈ kEnteringForests Ψ k)
    {P : Finpartition (Finset.univ : Finset V)} (hdiv : IsDivisibleEnteringForest F P) :
    splittingDigraph F P ∈ kEnteringForests (splittingDigraph F P) k ∧
      (∀ Z : P.parts, (splittingDigraph F P).IsSink Z ↔ Z.1 ∈ forestLabeledParts F P) ∧
      (forestLabeledParts F P).card = k ∧
      (splittingDigraph F P).arcCount + k = P.parts.card := by
  classical
  have hforest : IsEnteringForest (splittingDigraph F P) := by
    rw [isEnteringForest_iff]
    refine ⟨fun X hXX ↦ ?_, fun X Y₁ Y₂ h₁ h₂ ↦ ?_⟩
    · have hstep : ∀ {A B : P.parts}, (splittingDigraph F P).Adj A B →
          TransGen F.Adj (partRootOfDivisible hdiv A) (partRootOfDivisible hdiv B) := by
        intro A B hAB
        obtain ⟨hAB_ne, a, haA, b, hbB, hab⟩ := (hdiv.splittingDigraph_adj_iff A B).mp hAB
        have hbA : b ∉ A.1 := fun hbA ↦
          Finset.disjoint_left.mp (P.disjoint A.2 B.2 (Subtype.coe_ne_coe.mpr hAB_ne)) hbA hbB
        have hasink : ∀ w, ¬ ((Subdigraph.ofDigraph F (le_refl F)).induce (A.1 : Set V)).Adj a w :=
          fun w ⟨haw, _, hwA⟩ ↦ hbA ((hdiv.1.eq_of_adj_left haw hab) ▸ hwA)
        have ha_eq : a = partRootOfDivisible hdiv A :=
          partRootOfDivisible_eq_of_isSink_induce hdiv haA hasink
        exact TransGen.head' (ha_eq ▸ hab) (reflTransGen_partRootOfDivisible hdiv hbB)
      have hlift : ∀ {A B : P.parts}, TransGen (splittingDigraph F P).Adj A B →
          TransGen F.Adj (partRootOfDivisible hdiv A) (partRootOfDivisible hdiv B) := by
        intro A B hAB
        induction hAB with
        | single h => exact hstep h
        | tail _ hBC ih => exact ih.trans (hstep hBC)
      exact hdiv.1.isAcyclic (partRootOfDivisible hdiv X) (hlift hXX)
    · obtain ⟨hXY₁, x₁, hx₁X, y₁, hy₁Y₁, hxy₁⟩ := (hdiv.splittingDigraph_adj_iff X Y₁).mp h₁
      obtain ⟨hXY₂, x₂, hx₂X, y₂, hy₂Y₂, hxy₂⟩ := (hdiv.splittingDigraph_adj_iff X Y₂).mp h₂
      have hy₁X : y₁ ∉ X.1 := fun hy₁X ↦
        Finset.disjoint_left.mp (P.disjoint X.2 Y₁.2 (Subtype.coe_ne_coe.mpr hXY₁)) hy₁X hy₁Y₁
      have hy₂X : y₂ ∉ X.1 := fun hy₂X ↦
        Finset.disjoint_left.mp (P.disjoint X.2 Y₂.2 (Subtype.coe_ne_coe.mpr hXY₂)) hy₂X hy₂Y₂
      have hx₁sink : ∀ w, ¬ ((Subdigraph.ofDigraph F (le_refl F)).induce (X.1 : Set V)).Adj x₁ w :=
        fun w ⟨hxw, _, hwX⟩ ↦ hy₁X ((hdiv.1.eq_of_adj_left hxw hxy₁) ▸ hwX)
      have hx₂sink : ∀ w, ¬ ((Subdigraph.ofDigraph F (le_refl F)).induce (X.1 : Set V)).Adj x₂ w :=
        fun w ⟨hxw, _, hwX⟩ ↦ hy₂X ((hdiv.1.eq_of_adj_left hxw hxy₂) ▸ hwX)
      have hxeq : x₁ = x₂ :=
        (partRootOfDivisible_eq_of_isSink_induce hdiv hx₁X hx₁sink).trans
          (partRootOfDivisible_eq_of_isSink_induce hdiv hx₂X hx₂sink).symm
      have hyeq : y₁ = y₂ := hdiv.1.eq_of_adj_left (hxeq ▸ hxy₁) hxy₂
      by_contra hne
      exact Finset.disjoint_left.mp
        (P.disjoint Y₁.2 Y₂.2 (Subtype.coe_ne_coe.mpr hne)) hy₁Y₁ (hyeq ▸ hy₂Y₂)
  have hsink_iff : ∀ Z : P.parts,
      (splittingDigraph F P).IsSink Z ↔ Z.1 ∈ forestLabeledParts F P :=
    hdiv.splittingDigraph_isSink_iff
  have hcard_labeled : (forestLabeledParts F P).card = k := by
    rw [← hF.2.2]
    refine Finset.card_bij
      (fun Z (hZ : Z ∈ forestLabeledParts F P) ↦
        partRootOfDivisible hdiv ⟨Z, (mem_forestLabeledParts_iff.mp hZ).1⟩)
      (fun Z hZ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        obtain ⟨hZP, r, hrZ, hrsink⟩ := mem_forestLabeledParts_iff.mp hZ
        have hrsink' : ∀ w, ¬ ((Subdigraph.ofDigraph F (le_refl F)).induce (Z : Set V)).Adj r w :=
          fun w ⟨hrw, _, _⟩ ↦ hrsink w hrw
        have hr_eq := partRootOfDivisible_eq_of_isSink_induce hdiv (X := ⟨Z, hZP⟩) hrZ hrsink'
        exact hr_eq ▸ hrsink)
      (fun Z₁ hZ₁ Z₂ hZ₂ heq ↦ by
        have hZP₁ : Z₁ ∈ P.parts := (mem_forestLabeledParts_iff.mp hZ₁).1
        have hZP₂ : Z₂ ∈ P.parts := (mem_forestLabeledParts_iff.mp hZ₂).1
        have h1 : partRootOfDivisible hdiv ⟨Z₁, hZP₁⟩ ∈ Z₁ :=
          partRootOfDivisible_mem hdiv ⟨Z₁, hZP₁⟩
        have h2 : partRootOfDivisible hdiv ⟨Z₁, hZP₁⟩ ∈ Z₂ :=
          heq ▸ partRootOfDivisible_mem hdiv ⟨Z₂, hZP₂⟩
        by_contra hne
        exact Finset.disjoint_left.mp (P.disjoint hZP₁ hZP₂ hne) h1 h2)
      (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        let Z : Finset V := P.part r
        have hZP : Z ∈ P.parts := (P.part_mem).mpr (Finset.mem_univ r)
        have hrZ : r ∈ Z := P.mem_part (Finset.mem_univ r)
        have hrsink' : ∀ w, ¬ ((Subdigraph.ofDigraph F (le_refl F)).induce (Z : Set V)).Adj r w :=
          fun w ⟨hrw, _, _⟩ ↦ hr w hrw
        refine ⟨Z, ?_,
          (partRootOfDivisible_eq_of_isSink_induce hdiv (X := ⟨Z, hZP⟩) hrZ hrsink').symm⟩
        rw [mem_forestLabeledParts_iff]
        exact ⟨hZP, r, hrZ, hr⟩)
  have hcard_sinks :
      (@Finset.filter P.parts (fun Z ↦ (splittingDigraph F P).IsSink Z)
        (Classical.decPred _) Finset.univ).card = k := by
    rw [← hcard_labeled]
    refine Finset.card_bij (fun Z _ ↦ Z.1)
      (fun Z hZ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hZ
        exact (hsink_iff Z).mp hZ)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun Z hZ ↦ by
        have hZP : Z ∈ P.parts := (mem_forestLabeledParts_iff.mp hZ).1
        refine ⟨⟨Z, hZP⟩, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hsink_iff ⟨Z, hZP⟩).mpr hZ)
  have harc_count := hforest.arcCount_add_card_sinks_eq_card
  rw [hcard_sinks, Fintype.card_coe] at harc_count
  exact ⟨⟨le_refl _, hforest, hcard_sinks⟩, hsink_iff, hcard_labeled, harc_count⟩

/-- A spanning forest `F' : Digraph P.parts` is a *representative* of a tree-divisible entering
forest `F` if `F' = F|ℵ` (§2.3 line 534). -/
@[expose] def IsRepresentative (F : Digraph V) (P : Finpartition (Finset.univ : Finset V))
    (F' : Digraph P.parts) : Prop :=
  IsDivisibleEnteringForest F P ∧ F' = splittingDigraph F P

/-- `F : Digraph V` is a *principal* of `F' : Digraph P.parts` in `Ψ` if `F ≤ Ψ` and `F'` is the
representative of `F` (§2.3 line 534). -/
@[expose] def IsPrincipal (Ψ : Digraph V) (P : Finpartition (Finset.univ : Finset V))
    (F' : Digraph P.parts) (F : Digraph V) : Prop :=
  F ≤ Ψ ∧ IsRepresentative F P F'

lemma isRepresentative_def (F : Digraph V) (P : Finpartition (Finset.univ : Finset V))
    (F' : Digraph P.parts) :
    IsRepresentative F P F' = (IsDivisibleEnteringForest F P ∧ F' = splittingDigraph F P) := rfl

lemma isPrincipal_def (Ψ : Digraph V) (P : Finpartition (Finset.univ : Finset V))
    (F' : Digraph P.parts) (F : Digraph V) :
    IsPrincipal Ψ P F' F = (F ≤ Ψ ∧ IsRepresentative F P F') := rfl

@[simp, grind =]
theorem isRepresentative_iff {F : Digraph V} {P : Finpartition (Finset.univ : Finset V)}
    {F' : Digraph P.parts} :
    IsRepresentative F P F' ↔ IsDivisibleEnteringForest F P ∧ F' = splittingDigraph F P := .rfl

@[simp, grind =]
theorem isPrincipal_iff {Ψ : Digraph V} {P : Finpartition (Finset.univ : Finset V)}
    {F' : Digraph P.parts} {F : Digraph V} :
    IsPrincipal Ψ P F' F ↔ F ≤ Ψ ∧ IsRepresentative F P F' := .rfl

/-- **Proposition 4** (§2.3 lines 536–545): Every tree-divisible entering forest
`F ∈ F^k(Ψ)` has a unique representative `F' ∈ F^k(Ψ|ℵ)`. -/
theorem existsUnique_representative {Ψ F : Digraph V} {k : ℕ}
    (hF : F ∈ kEnteringForests Ψ k) {P : Finpartition (Finset.univ : Finset V)}
    (hdiv : IsDivisibleEnteringForest F P) :
    ∃! F' ∈ kEnteringForests (splittingDigraph Ψ P) k, IsRepresentative F P F' := by
  have hprop3 := (hdiv.splittingDigraph_mem_kEnteringForests_and_arcCount hF).1
  refine ⟨splittingDigraph F P,
    ⟨⟨splittingDigraph_mono hF.1 P, hprop3.2.1, hprop3.2.2⟩, hdiv, rfl⟩,
    fun G' ⟨_, _, hG'⟩ ↦ hG'⟩

/-- **Proposition 5** (§2.3 lines 549–560): When `Ψ` is tree-divisible by `P`, every
`F' ∈ F^k(Ψ|ℵ)` has at least one principal `F ∈ F^k(Ψ)`. -/
theorem exists_principal {Ψ : Digraph V} {P : Finpartition (Finset.univ : Finset V)}
    (hdivΨ : IsTreeDivisibleBy Ψ P) {k : ℕ}
    {F' : Digraph P.parts} (hF' : F' ∈ kEnteringForests (splittingDigraph Ψ P) k) :
    ∃ F ∈ kEnteringForests Ψ k, IsPrincipal Ψ P F' F := by
  classical
  have hex_part_tree : ∀ X : P.parts, ∃ T : Subdigraph Ψ,
      (∀ Y : P.parts, F'.Adj X Y → T.IsPartitionArcTree (X.1 : Set V) (Y.1 : Set V)) ∧
      (F'.IsSink X → T.IsSubsetTree (X.1 : Set V)) := by
    intro X
    by_cases hsink : F'.IsSink X
    · obtain ⟨T, hT⟩ := hdivΨ X.1 X.2
      exact ⟨T, fun Y hXY ↦ (hsink Y hXY).elim, fun _ ↦ hT⟩
    · rw [isSink_iff] at hsink; push Not at hsink
      obtain ⟨Y₀, hXY₀⟩ := hsink
      obtain ⟨_, T, hT⟩ := hF'.1 hXY₀
      refine ⟨T, fun Y hXY ↦ ?_, fun hs ↦ (hs Y₀ hXY₀).elim⟩
      have hYY₀ : Y = Y₀ := hF'.2.1.eq_of_adj_left hXY hXY₀
      exact hYY₀ ▸ hT
  let Tpart : P.parts → Subdigraph Ψ := fun X ↦ (hex_part_tree X).choose
  have hTpart_arc : ∀ (X Y : P.parts), F'.Adj X Y →
      (Tpart X).IsPartitionArcTree (X.1 : Set V) (Y.1 : Set V) :=
    fun X ↦ (hex_part_tree X).choose_spec.1
  have hTpart_sink : ∀ (X : P.parts), F'.IsSink X → (Tpart X).IsSubsetTree (X.1 : Set V) :=
    fun X ↦ (hex_part_tree X).choose_spec.2
  let F : Digraph V :=
    { Adj := fun u v ↦ ∃ X : P.parts, u ∈ X.1 ∧ (Tpart X).Adj u v }
  have hFΨ : F ≤ Ψ := by
    rintro u v ⟨X, _, huv⟩
    exact (Tpart X).adj_sub huv
  have hF_induce_verts : ∀ X : P.parts,
      ((Subdigraph.ofDigraph F (le_refl F)).induce (X.1 : Set V)).verts = (X.1 : Set V) := by
    intro X
    ext u
    simp only [Subdigraph.induce_verts, Subdigraph.ofDigraph_verts, Set.univ_inter]
  have hF_induce_adj : ∀ (X : P.parts) (u v : V),
      ((Subdigraph.ofDigraph F (le_refl F)).induce (X.1 : Set V)).Adj u v ↔
        ((Tpart X).induce (X.1 : Set V)).Adj u v := by
    intro X u v
    simp only [Subdigraph.induce_adj, Subdigraph.ofDigraph_adj, F]
    constructor
    · rintro ⟨⟨X', huX', huv⟩, huX, hvX⟩
      have hXX' : X = X' := by
        apply Subtype.ext; by_contra hne
        exact Finset.disjoint_left.mp (P.disjoint X.2 X'.2 hne) huX huX'
      subst hXX'
      exact ⟨huv, huX, hvX⟩
    · rintro ⟨huv, huX, hvX⟩
      exact ⟨⟨X, huX, huv⟩, huX, hvX⟩
  have hF_induce_tree : ∀ X : P.parts,
      ((Subdigraph.ofDigraph F (le_refl F)).induce (X.1 : Set V)).IsSubsetTree (X.1 : Set V) := by
    intro X
    have hTsub : ((Tpart X).induce (X.1 : Set V)).IsSubsetTree (X.1 : Set V) := by
      by_cases hsink : F'.IsSink X
      · obtain ⟨hverts, htree⟩ := hTpart_sink X hsink
        have hind_eq : (Tpart X).induce (X.1 : Set V) = Tpart X := by
          ext u v
          · simp [hverts]
          · simp only [Subdigraph.induce_adj]
            exact ⟨fun h ↦ h.1,
              fun h ↦ ⟨h, hverts ▸ (Tpart X).fst_mem h, hverts ▸ (Tpart X).snd_mem h⟩⟩
        rw [hind_eq]; exact ⟨hverts, htree⟩
      · rw [isSink_iff] at hsink; push Not at hsink
        obtain ⟨Y, hXY⟩ := hsink
        exact (hTpart_arc X Y hXY).isOutRootedSubsetTree.2.2.1
    have hmem_map : ∀ {v : V},
        v ∈ ((Subdigraph.ofDigraph F (le_refl F)).induce (X.1 : Set V)).verts →
        v ∈ ((Tpart X).induce (X.1 : Set V)).verts := by
      intro v hv
      rw [hTsub.1, ← hF_induce_verts X]
      exact hv
    have hmem_inv : ∀ {v : V},
        v ∈ ((Tpart X).induce (X.1 : Set V)).verts →
        v ∈ ((Subdigraph.ofDigraph F (le_refl F)).induce (X.1 : Set V)).verts := by
      intro v hv
      rw [hF_induce_verts X, ← hTsub.1]
      exact hv
    refine ⟨hF_induce_verts X, ⟨?_, ?_⟩, ?_⟩
    · intro u hcycle
      have hmap : ∀ {a b : ((Subdigraph.ofDigraph F (le_refl F)).induce (X.1 : Set V)).verts},
          TransGen ((Subdigraph.ofDigraph F (le_refl F)).induce (X.1 : Set V)).coe.reverse.Adj a b →
          TransGen ((Tpart X).induce (X.1 : Set V)).coe.reverse.Adj
            ⟨a.1, hmem_map a.2⟩ ⟨b.1, hmem_map b.2⟩ := by
        intro a b hab
        induction hab with
        | single h =>
          refine .single ?_
          rw [Digraph.reverse_adj, Subdigraph.coe_adj] at h ⊢
          exact (hF_induce_adj X _ _).mp h
        | tail _ hstep ih =>
          refine ih.tail ?_
          rw [Digraph.reverse_adj, Subdigraph.coe_adj] at hstep ⊢
          exact (hF_induce_adj X _ _).mp hstep
      exact hTsub.2.1.1 _ (hmap hcycle)
    · intro u₁ u₂ v h₁ h₂
      have h₁' : ((Tpart X).induce (X.1 : Set V)).coe.reverse.Adj
          ⟨u₁.1, hmem_map u₁.2⟩ ⟨v.1, hmem_map v.2⟩ := by
        rw [Digraph.reverse_adj, Subdigraph.coe_adj] at h₁ ⊢
        exact (hF_induce_adj X v.1 u₁.1).mp h₁
      have h₂' : ((Tpart X).induce (X.1 : Set V)).coe.reverse.Adj
          ⟨u₂.1, hmem_map u₂.2⟩ ⟨v.1, hmem_map v.2⟩ := by
        rw [Digraph.reverse_adj, Subdigraph.coe_adj] at h₂ ⊢
        exact (hF_induce_adj X v.1 u₂.1).mp h₂
      have heq := hTsub.2.1.2 ⟨u₁.1, hmem_map u₁.2⟩ ⟨u₂.1, hmem_map u₂.2⟩ ⟨v.1, hmem_map v.2⟩
        h₁' h₂'
      exact Subtype.ext
        (congrArg (Subtype.val : ((Tpart X).induce (X.1 : Set V)).verts → V) heq)
    · have hsg_iso :
          ((Subdigraph.ofDigraph F (le_refl F)).induce (X.1 : Set V)).coe.toSimpleGraphInclusive ≃g
            ((Tpart X).induce (X.1 : Set V)).coe.toSimpleGraphInclusive :=
        { toFun := fun u ↦ ⟨u.1, hmem_map u.2⟩
          invFun := fun u ↦ ⟨u.1, hmem_inv u.2⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl
          map_rel_iff' := by
            intro a b
            simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel, Subdigraph.coe_adj,
              hF_induce_adj]
            exact and_congr
              ⟨fun h ha ↦ h (congrArg _ ha), fun h ha ↦ h (Subtype.ext
                (congrArg (Subtype.val : ((Tpart X).induce (X.1 : Set V)).verts → V) ha))⟩
              .rfl }
      exact hsg_iso.connected_iff.mpr hTsub.2.2
  have hF_out_le_one : ∀ u v₁ v₂ : V, F.Adj u v₁ → F.Adj u v₂ → v₁ = v₂ := by
    rintro u v₁ v₂ ⟨X₁, hu₁, huv₁⟩ ⟨X₂, hu₂, huv₂⟩
    have hXeq : X₁ = X₂ := by
      apply Subtype.ext; by_contra hne
      exact Finset.disjoint_left.mp (P.disjoint X₁.2 X₂.2 hne) hu₁ hu₂
    subst hXeq
    have hTforest : Papers.arxiv_2507_11909.IsEnteringForest (Tpart X₁).toDigraph := by
      by_cases hsink : F'.IsSink X₁
      · exact Subdigraph.isEnteringForest_iff_toDigraph.mp (hTpart_sink X₁ hsink).2.1
      · rw [isSink_iff] at hsink; push Not at hsink
        obtain ⟨Y, hXY⟩ := hsink
        exact Subdigraph.isEnteringForest_iff_toDigraph.mp
          (hTpart_arc X₁ Y hXY).isOutRootedSubsetTree.1.1
    exact hTforest.eq_of_adj_left huv₁ huv₂
  have hF_step_part : ∀ (A B : P.parts) (a b : V), a ∈ A.1 → b ∈ B.1 → F.Adj a b →
      (A = B ∧ ((Subdigraph.ofDigraph F (le_refl F)).induce (A.1 : Set V)).Adj a b) ∨
      F'.Adj A B := by
    intro A B a b haA hbB hab
    by_cases hAB : A = B
    · subst hAB
      exact Or.inl ⟨rfl, hab, haA, hbB⟩
    · right
      obtain ⟨X, haX, hTab⟩ := hab
      have hXA : X = A := by
        apply Subtype.ext; by_contra hne
        exact Finset.disjoint_left.mp (P.disjoint X.2 A.2 hne) haX haA
      subst hXA
      by_cases hsink : F'.IsSink X
      · have hb_verts : b ∈ (Tpart X).verts := (Tpart X).snd_mem hTab
        rw [(hTpart_sink X hsink).1] at hb_verts
        exact False.elim (Finset.disjoint_left.mp
          (P.disjoint X.2 B.2 (Subtype.coe_ne_coe.mpr hAB)) hb_verts hbB)
      · rw [isSink_iff] at hsink; push Not at hsink
        obtain ⟨Y, hXY⟩ := hsink
        have hTarc := hTpart_arc X Y hXY
        have hbX : b ∉ X.1 := fun hbX ↦
          Finset.disjoint_left.mp (P.disjoint X.2 B.2 (Subtype.coe_ne_coe.mpr hAB)) hbX hbB
        have hbY : b ∈ Y.1 :=
          Finset.mem_coe.mp (hTarc.sdiff_subset ⟨(Tpart X).snd_mem hTab, hbX⟩)
        have hYB : Y = B := by
          apply Subtype.ext; by_contra hne
          exact Finset.disjoint_left.mp (P.disjoint Y.2 B.2 hne) hbY hbB
        exact hYB ▸ hXY
  have hF_acyc : F.IsAcyclic := by
    intro v hvv
    have hlift : ∀ {a b : V}, TransGen F.Adj a b →
        ∀ (A B : P.parts) (haA : a ∈ A.1) (hbB : b ∈ B.1),
        (∃ (hAB : A = B),
          TransGen ((Subdigraph.ofDigraph F (le_refl F)).induce (A.1 : Set V)).coe.Adj
            ⟨a, Set.mem_univ a, haA⟩ ⟨b, Set.mem_univ b, hAB ▸ hbB⟩) ∨
        TransGen F'.Adj A B := by
      intro a b hab
      induction hab with
      | @single b h =>
        intro A B haA hbB
        rcases hF_step_part A B a b haA hbB h with ⟨hAB, hadj⟩ | hF'adj
        · cases hAB
          left
          refine ⟨rfl, .single ?_⟩
          rw [Subdigraph.coe_adj]; exact hadj
        · exact Or.inr (.single hF'adj)
      | @tail b c h_ab hbc ih =>
        intro A C haA hcC
        generalize hBdef : (⟨P.part b, (P.part_mem).mpr (Finset.mem_univ b)⟩ : P.parts) = B
        have hbB : b ∈ B.1 := hBdef ▸ P.mem_part (Finset.mem_univ b)
        rcases ih A B haA hbB with ⟨hAB, h1⟩ | h1
        · cases hAB
          rcases hF_step_part A C b c hbB hcC hbc with ⟨hAC, hadj⟩ | h2
          · cases hAC
            left
            refine ⟨rfl, h1.tail ?_⟩
            rw [Subdigraph.coe_adj]; exact hadj
          · exact Or.inr (.single h2)
        · rcases hF_step_part B C b c hbB hcC hbc with ⟨hBC, _⟩ | h2
          · cases hBC
            exact Or.inr h1
          · exact Or.inr (h1.tail h2)
    let A : P.parts := ⟨P.part v, (P.part_mem).mpr (Finset.mem_univ v)⟩
    have hvA : v ∈ A.1 := P.mem_part (Finset.mem_univ v)
    rcases hlift hvv A A hvA hvA with ⟨_, hcycle⟩ | hcycle
    · exact (hF_induce_tree A).2.1.isAcyclic ⟨v, Set.mem_univ v, hvA⟩ hcycle
    · exact hF'.2.1.isAcyclic A hcycle
  have hF_forest : IsEnteringForest F := isEnteringForest_iff.mpr ⟨hF_acyc, hF_out_le_one⟩
  have hF_div : IsDivisibleEnteringForest F P := ⟨hF_forest, fun X hXP ↦ hF_induce_tree ⟨X, hXP⟩⟩
  have hF_split_eq : splittingDigraph F P = F' := by
    ext X Y
    rw [hF_div.splittingDigraph_adj_iff]
    constructor
    · rintro ⟨hXY, x, hxX, y, hyY, hxy⟩
      rcases hF_step_part X Y x y hxX hyY hxy with ⟨hEq, _⟩ | hF'adj
      · exact (hXY hEq).elim
      · exact hF'adj
    · intro hXY
      have hne : X ≠ Y := hF'.2.1.isLoopless.ne_of_adj hXY
      obtain ⟨r, ⟨hrY, _, _, _, ⟨q, ⟨hqX, hqr, _⟩, _⟩⟩, _⟩ :=
        (hTpart_arc X Y hXY).existsUnique_arc_between
      exact ⟨hne, q, hqX, r, hrY, ⟨X, hqX, hqr⟩⟩
  have hF_sinks_card :
      (@Finset.filter V (fun v ↦ F.IsSink v) (Classical.decPred _) Finset.univ).card = k := by
    have hlab_eq :
        (@Finset.filter P.parts (fun Z ↦ F'.IsSink Z) (Classical.decPred _) Finset.univ).image
          Subtype.val = forestLabeledParts F P := by
      ext Z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_forestLabeledParts_iff]
      constructor
      · rintro ⟨Z', hZ'sink, rfl⟩
        rw [← hF_split_eq, hF_div.splittingDigraph_isSink_iff,
          mem_forestLabeledParts_iff] at hZ'sink
        exact hZ'sink
      · rintro ⟨hZP, hrest⟩
        refine ⟨⟨Z, hZP⟩, ?_, rfl⟩
        rw [← hF_split_eq, hF_div.splittingDigraph_isSink_iff, mem_forestLabeledParts_iff]
        exact ⟨hZP, hrest⟩
    have hcard_part : (forestLabeledParts F P).card = k := by
      rw [← hlab_eq, Finset.card_image_of_injective _ Subtype.val_injective, hF'.2.2]
    rw [← hcard_part]
    refine Finset.card_bij (fun r _ ↦ P.part r)
      (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rw [mem_forestLabeledParts_iff]
        exact ⟨(P.part_mem).mpr (Finset.mem_univ r), r, P.mem_part (Finset.mem_univ r), hr⟩)
      (fun r₁ hr₁ r₂ hr₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
        exact hF_div.subsingleton_roots_in_part ((P.part_mem).mpr (Finset.mem_univ r₁))
          ⟨P.mem_part (Finset.mem_univ r₁), hr₁⟩ ⟨heq ▸ P.mem_part (Finset.mem_univ r₂), hr₂⟩)
      (fun Z hZ ↦ by
        obtain ⟨hZP, r, hrZ, hrsink⟩ := mem_forestLabeledParts_iff.mp hZ
        refine ⟨r, ?_, P.part_eq_of_mem hZP hrZ⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hrsink)
  exact ⟨F, ⟨hFΨ, hF_forest, hF_sinks_card⟩, hFΨ, hF_div, hF_split_eq.symm⟩

/-- **Proposition 6** (§2.3 lines 563–579, Eqs. `fv`, `weifa`): For a tree-divisible entering
forest `F`, if `(X, Y)` is an arc of `F|ℵ` and `(x, y)` is the unique arc of `F` with `x ∈ X`
and `y ∈ Y`, then the splitting arc weight `f^ℵ_{XY}` equals `w x y`. -/
theorem splittingWeight_forest_eq {F : Digraph V} (w : V → V → ℝ)
    {P : Finpartition (Finset.univ : Finset V)} (hdiv : IsDivisibleEnteringForest F P)
    {X Y : P.parts} (hadj : (splittingDigraph F P).Adj X Y)
    {x y : V} (hxX : x ∈ X.1) (hyY : y ∈ Y.1) (hxy : F.Adj x y) :
    splittingWeight F w P X Y = w x y := by
  classical
  have hyX : y ∉ X.1 := fun hyX ↦
    Finset.disjoint_left.mp (P.disjoint X.2 Y.2 (Subtype.coe_ne_coe.mpr hadj.1)) hyX hyY
  have hsub_unique : ∀ T : Subdigraph F, T.IsSubsetTree (X.1 : Set V) →
      T.totalWeight w = outWeight F w (X.1 : Set V) - w x y := by
    intro T hT
    have hverts : T.verts = (X.1 : Set V) := hT.1
    have hxsink_T : ∀ z, ¬ T.Adj x z := fun z hxz ↦
      hyX (Finset.mem_coe.mp
        (hverts ▸ ((hdiv.1.eq_of_adj_left (T.adj_sub hxz) hxy) ▸ T.snd_mem hxz)))
    have harcs_eq : ∀ u v : V, T.Adj u v ↔ F.Adj u v ∧ u ∈ X.1 ∧ u ≠ x := by
      intro u v
      constructor
      · intro huv
        have huX : u ∈ X.1 := Finset.mem_coe.mp (hverts ▸ T.fst_mem huv)
        have hvX : v ∈ X.1 := Finset.mem_coe.mp (hverts ▸ T.snd_mem huv)
        have hux : u ≠ x := fun hux ↦
          hyX ((hdiv.1.eq_of_adj_left (T.adj_sub huv) (hux ▸ hxy)) ▸ hvX)
        exact ⟨T.adj_sub huv, huX, hux⟩
      · rintro ⟨hFuv, huX, hux⟩
        obtain ⟨qT, ⟨hqTv, hqTsink⟩, hquniqT⟩ := hT.2.existsUnique_root
        have hqT_eq : qT = x :=
          (hquniqT x ⟨hverts.symm ▸ hxX, hxsink_T⟩).symm
        have hu_not_sink : ¬ ∀ z, ¬ T.Adj u z := by
          intro husink
          exact hux ((hquniqT u ⟨hverts.symm ▸ huX, husink⟩).trans hqT_eq)
        push Not at hu_not_sink
        obtain ⟨w', huw'⟩ := hu_not_sink
        exact (hdiv.1.eq_of_adj_left (T.adj_sub huw') hFuv) ▸ huw'
    simp only [Subdigraph.totalWeight_eq_toDigraph, totalWeight_def, outWeight_def]
    have hsplit_arcs :
        (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ (X.1 : Set V) ∧ F.Adj p.1 p.2)
          (Classical.decPred _) Finset.univ) =
        (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ Set.univ ∧ T.toDigraph.Adj p.1 p.2)
          (Classical.decPred _) Finset.univ) ∪ {(x, y)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Prod.mk.injEq, Subdigraph.toDigraph_adj, Set.mem_univ,
        Finset.mem_coe, harcs_eq]
      constructor
      · rintro ⟨huX, hFuv⟩
        by_cases hux : u = x
        · subst hux; exact Or.inr ⟨rfl, hdiv.1.eq_of_adj_left hFuv hxy⟩
        · exact Or.inl ⟨hFuv, huX, hux⟩
      · rintro (⟨hFuv, huX, _⟩ | ⟨rfl, rfl⟩)
        exacts [⟨huX, hFuv⟩, ⟨hxX, hxy⟩]
    have hdisj_xy : Disjoint
        (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ Set.univ ∧ T.toDigraph.Adj p.1 p.2)
          (Classical.decPred _) Finset.univ) {(x, y)} := by
      rw [Finset.disjoint_singleton_right]
      intro hmem; rw [@Finset.mem_filter] at hmem
      exact ((harcs_eq x y).mp hmem.2.2).2.2 rfl
    rw [hsplit_arcs, Finset.sum_union hdisj_xy, Finset.sum_singleton]
    ring
  have harc_unique : ∀ T : Subdigraph F, T.IsPartitionArcTree (X.1 : Set V) (Y.1 : Set V) →
      T.totalWeight w = outWeight F w (X.1 : Set V) := by
    intro T hT
    obtain ⟨r, ⟨hrY, hrX, hverts, hrsink, ⟨q, ⟨hqX, hqr, hTq⟩, hquniq⟩⟩, _⟩ :=
      hT.existsUnique_arc_between
    have hq_eq : q = x := by
      have hxsink : ∀ z, ¬ ((Subdigraph.ofDigraph F (le_refl F)).induce (X.1 : Set V)).Adj x z :=
        fun z ⟨hxz, _, hzX⟩ ↦ hyX ((hdiv.1.eq_of_adj_left hxz hxy) ▸ hzX)
      have hqsink : ∀ z, ¬ ((Subdigraph.ofDigraph F (le_refl F)).induce (X.1 : Set V)).Adj q z :=
        fun z ⟨hqz, _, hzX⟩ ↦ hrX ((hdiv.1.eq_of_adj_left hqz (T.adj_sub hqr)) ▸ hzX)
      exact (partRootOfDivisible_eq_of_isSink_induce hdiv hqX hqsink).trans
        (partRootOfDivisible_eq_of_isSink_induce hdiv hxX hxsink).symm
    have hr_eq : r = y := hdiv.1.eq_of_adj_left (hq_eq ▸ T.adj_sub hqr) hxy
    have harcs_eq : ∀ u v : V, T.Adj u v ↔ F.Adj u v ∧ u ∈ X.1 := by
      intro u v
      rw [hT.adj_iff_of_between hrX hverts hrsink hqX hqr hTq (fun q' hq' ↦ hquniq q' hq')]
      constructor
      · rintro (⟨huv, huX, _⟩ | ⟨rfl, rfl⟩)
        · exact ⟨T.adj_sub huv, huX⟩
        · exact ⟨T.adj_sub hqr, hqX⟩
      · rintro ⟨hFuv, huX⟩
        by_cases hux : u = x
        · subst hux
          exact Or.inr ⟨hq_eq.symm, hr_eq ▸ hdiv.1.eq_of_adj_left hFuv hxy⟩
        · have hTind_sub : (T.induce (X.1 : Set V)).IsSubsetTree (X.1 : Set V) :=
            hT.isOutRootedSubsetTree.2.2.1
          obtain ⟨qT, ⟨hqTv, hqTsink⟩, hquniqT⟩ := hTind_sub.2.existsUnique_root
          have hxsink_ind : ∀ z, ¬ (T.induce (X.1 : Set V)).Adj x z := by
            rintro z ⟨hxz, _, hzX⟩
            exact hyX ((hdiv.1.eq_of_adj_left (T.adj_sub hxz) hxy) ▸ hzX)
          have hqT_eq : qT = x :=
            (hquniqT x ⟨hTind_sub.1.symm ▸ hxX, hxsink_ind⟩).symm
          have hu_not_sink : ¬ ∀ z, ¬ (T.induce (X.1 : Set V)).Adj u z := by
            intro husink
            exact hux ((hquniqT u ⟨hTind_sub.1.symm ▸ huX, husink⟩).trans hqT_eq)
          push Not at hu_not_sink
          obtain ⟨w', huw'⟩ := hu_not_sink
          left
          exact (hdiv.1.eq_of_adj_left (T.adj_sub huw'.1) hFuv) ▸ huw'
    simp only [Subdigraph.totalWeight_eq_toDigraph, totalWeight_def, outWeight_def]
    congr 1; ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ,
      Subdigraph.toDigraph_adj, Finset.mem_coe, harcs_eq, and_comm]
  have hsub_val : subsetTreeWeight F w (X.1 : Set V) =
      ((outWeight F w (X.1 : Set V) - w x y : ℝ) : WithTop ℝ) := by
    apply le_antisymm
    · obtain ⟨_, T, hT⟩ := hadj
      have hTX := hT.isOutRootedSubsetTree.2.2.1
      exact (hsub_unique _ hTX) ▸ subsetTreeWeight_le_of_mem hTX
    · rw [subsetTreeWeight_def, Finset.le_inf_iff]
      intro T hTmem
      rw [hsub_unique T (mem_subsetTreeFinset.mp hTmem)]
  have harc_val : partitionArcTreeWeight F w (X.1 : Set V) (Y.1 : Set V) =
      (outWeight F w (X.1 : Set V) : WithTop ℝ) := by
    apply le_antisymm
    · obtain ⟨_, T, hT⟩ := hadj
      exact (harc_unique T hT) ▸ partitionArcTreeWeight_le_of_mem hT
    · rw [partitionArcTreeWeight_def, Finset.le_inf_iff]
      intro T hTmem
      rw [harc_unique T (mem_partitionArcTreeFinset.mp hTmem)]
  have h1 : (partitionArcTreeWeight F w (X.1 : Set V) (Y.1 : Set V)).untop
      (partitionArcTreeWeight_ne_top_of_splittingDigraph_adj hadj) =
        outWeight F w (X.1 : Set V) := by
    rw [← WithTop.coe_inj, WithTop.coe_untop, harc_val]
  have h2 : (subsetTreeWeight F w (X.1 : Set V)).untop
      (subsetTreeWeight_ne_top_of_splittingDigraph_adj hadj) =
        outWeight F w (X.1 : Set V) - w x y := by
    rw [← WithTop.coe_inj, WithTop.coe_untop, hsub_val]
  have hsw : splittingWeight F w P X Y =
      outWeight F w (X.1 : Set V) - (outWeight F w (X.1 : Set V) - w x y) := by
    rw [splittingWeight_def]; split_ifs; rw [h1, h2]
  rw [hsw]
  ring

end ForestRepresentatives

end Papers.arxiv_2507_11909

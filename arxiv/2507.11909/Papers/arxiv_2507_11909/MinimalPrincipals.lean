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

public import Papers.arxiv_2507_11909.ForestRepresentatives

/-!
# Minimal Principals, Minimum Among Divisibles, and Irrelevant Arc Removal (§2.4–2.6)

Formalization of Subsections 2.4–2.6 and Figures 1–3 from V. A. Buslov, *Splitting a graph by a
given partition of the set of vertices based on the minimum weight of the induced trees*
(`Splitting.tex`, `arXiv:2507.11909v2`):

* **§2.4 Minimum principals**: `IsMinimalPrincipal`, existence `exists_minimalPrincipal`,
  **Theorem 1** (`isMinimalPrincipal_iff`, `Eq. l=`), and **Theorem 2**
  (`minimalPrincipal_splittingWeight_ge`, `Eqs. vv, lll, ll`).
* **§2.5 Minimum among divisibles**: `divisibleKEnteringForests` (`F^{*k}`),
  `minDivisibleKEnteringForests` (`tilde F^{*k}`), weight relation `Eqs. yps, ypsg`, and
  **Theorem 3** (`mem_minDivisibleKEnteringForests_iff`).
* **§2.6 Removing irrelevant arcs**: `lightweightDigraph` (`hat Psi`) and preservation of the
  splitting digraph, splitting weights, minimal principals, and `tilde F^{*k}`.
* **Figures 1–3 concrete 9-vertex witness** (in `FiguresWitness.lean`): explicit construction on
  `Fin 9` with partition `P = {{s,t,x,u}, {y,v}, {p,r,q}}` verifying tree-divisibility, exact
  subset/partition-arc tree weights `lambda^bullet_X = 3` and `lambda_{XY} = 8`, and strict
  inequality `psi^aleph_{XY} = 5 > 4 = f^aleph_{XY}` in **Theorem 2**.

## Source correspondence

* `Splitting.tex` §2.4 (lines 603–679): `IsMinimalPrincipal`, **Theorem 1** (`Eq. l=`),
  **Theorem 2** (`Eqs. vv, lll, ll`).
* `Splitting.tex` §2.5 (lines 680–729): `divisibleKEnteringForests`,
  `minDivisibleKEnteringForests`, **Theorem 3** (`Eqs. yps, ypsg`).
* `Splitting.tex` §2.6 (lines 731–864) & Figures 1–3 (lines 255–388, 394–501, 733–853):
  `lightweightDigraph` and 9-vertex witness.

## Formalization Notes

None in the sections formalized here.
-/

public section

open Finset Function Relation Digraph

namespace Papers.arxiv_2507_11909

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- When `Ψ` is tree-divisible by `P`, `subsetTreeWeight Ψ w Y.1` is finite (`≠ ⊤`). -/
theorem subsetTreeWeight_ne_top_of_isTreeDivisibleBy {Ψ : Digraph V} {w : V → V → ℝ}
    {P : Finpartition (Finset.univ : Finset V)} (hdiv : IsTreeDivisibleBy Ψ P) (Y : P.parts) :
    subsetTreeWeight Ψ w (Y.1 : Set V) ≠ ⊤ := by
  intro htop
  rw [subsetTreeWeight_eq_top_iff] at htop
  obtain ⟨T, hT⟩ := hdiv Y.1 Y.2
  exact htop T hT

/-- If `F` is tree-divisible by `P`, then `splittingDigraph F P` is an entering forest. -/
private lemma IsDivisibleEnteringForest.splittingDigraph_isEnteringForest {F : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} (hdiv : IsDivisibleEnteringForest F P) :
    IsEnteringForest (splittingDigraph F P) := by
  rw [isEnteringForest_iff]
  refine ⟨fun X hXX ↦ ?_, fun X Y₁ Y₂ h₁ h₂ ↦ ?_⟩
  · have hstep : ∀ {A B : P.parts}, (splittingDigraph F P).Adj A B →
        TransGen F.Adj (partRootOfDivisible hdiv A) (partRootOfDivisible hdiv B) := by
      intro A B hAB
      obtain ⟨hAB_ne, a, haA, b, hbB, hab⟩ := (hdiv.splittingDigraph_adj_iff A B).mp hAB
      have hbA : b ∉ A.1 := fun hbA ↦
        Finset.disjoint_left.mp (P.disjoint A.2 B.2 (Subtype.coe_ne_coe.mpr hAB_ne)) hbA hbB
      have hasink : ∀ w, ¬ ((Subdigraph.ofDigraph F (le_refl F)).induce (A.1 : Set V)).Adj a w :=
        fun w ⟨haw, _, hwA⟩ ↦ hbA (((hdiv.1 : IsEnteringForest F).eq_of_adj_left haw hab) ▸ hwA)
      have ha_eq : a = partRootOfDivisible hdiv A :=
        partRootOfDivisible_eq_of_isSink_induce hdiv haA hasink
      exact TransGen.head' (ha_eq ▸ hab) (reflTransGen_partRootOfDivisible hdiv hbB)
    have hlift : ∀ {A B : P.parts}, TransGen (splittingDigraph F P).Adj A B →
        TransGen F.Adj (partRootOfDivisible hdiv A) (partRootOfDivisible hdiv B) := by
      intro A B hAB
      induction hAB with
      | single h => exact hstep h
      | tail _ hBC ih => exact ih.trans (hstep hBC)
    exact (hdiv.1 : IsEnteringForest F).isAcyclic (partRootOfDivisible hdiv X) (hlift hXX)
  · obtain ⟨hXY₁, x₁, hx₁X, y₁, hy₁Y₁, hxy₁⟩ := (hdiv.splittingDigraph_adj_iff X Y₁).mp h₁
    obtain ⟨hXY₂, x₂, hx₂X, y₂, hy₂Y₂, hxy₂⟩ := (hdiv.splittingDigraph_adj_iff X Y₂).mp h₂
    have hy₁X : y₁ ∉ X.1 := fun hy₁X ↦
      Finset.disjoint_left.mp (P.disjoint X.2 Y₁.2 (Subtype.coe_ne_coe.mpr hXY₁)) hy₁X hy₁Y₁
    have hy₂X : y₂ ∉ X.1 := fun hy₂X ↦
      Finset.disjoint_left.mp (P.disjoint X.2 Y₂.2 (Subtype.coe_ne_coe.mpr hXY₂)) hy₂X hy₂Y₂
    have hx₁sink : ∀ w, ¬ ((Subdigraph.ofDigraph F (le_refl F)).induce (X.1 : Set V)).Adj x₁ w :=
      fun w ⟨hxw, _, hwX⟩ ↦ hy₁X (((hdiv.1 : IsEnteringForest F).eq_of_adj_left hxw hxy₁) ▸ hwX)
    have hx₂sink : ∀ w, ¬ ((Subdigraph.ofDigraph F (le_refl F)).induce (X.1 : Set V)).Adj x₂ w :=
      fun w ⟨hxw, _, hwX⟩ ↦ hy₂X (((hdiv.1 : IsEnteringForest F).eq_of_adj_left hxw hxy₂) ▸ hwX)
    have hxeq : x₁ = x₂ :=
      (partRootOfDivisible_eq_of_isSink_induce hdiv hx₁X hx₁sink).trans
        (partRootOfDivisible_eq_of_isSink_induce hdiv hx₂X hx₂sink).symm
    have hyeq : y₁ = y₂ :=
      (hdiv.1 : IsEnteringForest F).eq_of_adj_left (hxeq ▸ hxy₁) hxy₂
    exact Subtype.ext (P.eq_of_mem_parts Y₁.2 Y₂.2 hy₁Y₁ (hyeq ▸ hy₂Y₂))

/-- Every principal `F` of `F' ∈ kEnteringForests (splittingDigraph Ψ P) k` belongs to
`kEnteringForests Ψ k`. -/
private lemma IsPrincipal.mem_kEnteringForests {Ψ F : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} {F' : Digraph P.parts} {k : ℕ}
    (hF' : F' ∈ kEnteringForests (splittingDigraph Ψ P) k)
    (hprin : IsPrincipal Ψ P F' F) :
    F ∈ kEnteringForests Ψ k := by
  classical
  have hlab : (forestLabeledParts F P).card = k := by
    have himg :
        (@Finset.filter P.parts (fun Z ↦ F'.IsSink Z) (Classical.decPred _) Finset.univ).image
          Subtype.val = forestLabeledParts F P := by
      ext Z
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_forestLabeledParts_iff]
      constructor
      · rintro ⟨Z', hZ', rfl⟩
        rw [hprin.2.2, hprin.2.1.splittingDigraph_isSink_iff, mem_forestLabeledParts_iff] at hZ'
        exact hZ'
      · rintro ⟨hZP, hrest⟩
        refine ⟨⟨Z, hZP⟩, ?_, rfl⟩
        rw [hprin.2.2, hprin.2.1.splittingDigraph_isSink_iff, mem_forestLabeledParts_iff]
        exact ⟨hZP, hrest⟩
    rw [← himg, Finset.card_image_of_injective _ Subtype.val_injective, hF'.2.2]
  have hcard_sinks :
      (@Finset.filter V (fun v ↦ F.IsSink v) (Classical.decPred _) Finset.univ).card = k := by
    rw [← hlab]
    refine Finset.card_bij (fun r _ ↦ P.part r)
      (fun r hr ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rw [mem_forestLabeledParts_iff]
        exact ⟨(P.part_mem).mpr (Finset.mem_univ r), r, P.mem_part (Finset.mem_univ r), hr⟩)
      (fun r₁ hr₁ r₂ hr₂ heq ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
        exact hprin.2.1.subsingleton_roots_in_part ((P.part_mem).mpr (Finset.mem_univ r₁))
          ⟨P.mem_part (Finset.mem_univ r₁), hr₁⟩ ⟨heq ▸ P.mem_part (Finset.mem_univ r₂), hr₂⟩)
      (fun Z hZ ↦ by
        obtain ⟨hZP, r, hrZ, hrsink⟩ := mem_forestLabeledParts_iff.mp hZ
        refine ⟨r, ?_, P.part_eq_of_mem hZP hrZ⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hrsink)
  exact ⟨hprin.1, hprin.2.1.1, hcard_sinks⟩

private lemma IsDivisibleEnteringForest.induce_isSubsetTree_of_le {Ψ F : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} (hdiv : IsDivisibleEnteringForest F P)
    (hle : F ≤ Ψ) (Z : P.parts) :
    ((Subdigraph.ofDigraph F hle).induce (Z.1 : Set V)).IsSubsetTree (Z.1 : Set V) := by
  have hcoe_eq :
      ((Subdigraph.ofDigraph F hle).induce (Z.1 : Set V)).coe =
        ((Subdigraph.ofDigraph F (le_refl F)).induce (Z.1 : Set V)).coe := by
    ext; rfl
  refine ⟨by simp [Subdigraph.induce_verts], ⟨?_, ?_⟩⟩
  · rw [hcoe_eq]; exact (hdiv.2 Z.1 Z.2).2.1
  · rw [hcoe_eq]; exact (hdiv.2 Z.1 Z.2).2.2

omit [Fintype V] [DecidableEq V] in
private lemma replaceOut_induce_isSubsetTree_of_disjoint {F G : Digraph V}
    {S A : Set V} (hdisj : Disjoint A S)
    (hF_tree : ((Subdigraph.ofDigraph F (le_refl F)).induce A).IsSubsetTree A)
    (hagree : ∀ u v : V, u ∉ S → (G.Adj u v ↔ F.Adj u v)) :
    ((Subdigraph.ofDigraph G (le_refl G)).induce A).IsSubsetTree A := by
  let e : ((Subdigraph.ofDigraph G (le_refl G)).induce A).verts ≃
      ((Subdigraph.ofDigraph F (le_refl F)).induce A).verts :=
    { toFun := fun u ↦ ⟨u.1, by simpa [Subdigraph.induce_verts] using u.2⟩
      invFun := fun u ↦ ⟨u.1, by simpa [Subdigraph.induce_verts] using u.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hadj : ∀ u v : ((Subdigraph.ofDigraph G (le_refl G)).induce A).verts,
      ((Subdigraph.ofDigraph G (le_refl G)).induce A).coe.Adj u v ↔
        ((Subdigraph.ofDigraph F (le_refl F)).induce A).coe.Adj (e u) (e v) := by
    intro u v
    have huA : u.1 ∈ A := by simpa [Subdigraph.induce_verts] using u.2
    simp only [Subdigraph.coe_adj, Subdigraph.induce_adj, Subdigraph.ofDigraph_adj]
    exact and_congr (hagree u.1 v.1 (Set.disjoint_left.mp hdisj huA)) .rfl
  refine ⟨by simp [Subdigraph.induce_verts], ⟨⟨fun u huu ↦ ?_, fun u v₁ v₂ h₁ h₂ ↦ ?_⟩, ?_⟩⟩
  · have hlift : ∀ {a b : ((Subdigraph.ofDigraph G (le_refl G)).induce A).verts},
        TransGen ((Subdigraph.ofDigraph G (le_refl G)).induce A).coe.reverse.Adj a b →
        TransGen ((Subdigraph.ofDigraph F (le_refl F)).induce A).coe.reverse.Adj (e a) (e b) := by
      intro a b hab
      induction hab with
      | single h => exact .single ((hadj _ a).mp h)
      | tail _ h ih => exact ih.tail ((hadj _ _).mp h)
    exact hF_tree.2.1.1 (e u) (hlift huu)
  · exact e.injective (hF_tree.2.1.2 (e u) (e v₁) (e v₂) ((hadj _ _).mp h₁) ((hadj _ _).mp h₂))
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    obtain ⟨rF⟩ := hF_tree.2.2.nonempty
    refine ⟨e.symm rF, fun u ↦ ?_⟩
    obtain ⟨w⟩ := hF_tree.2.2.preconnected (e (e.symm rF)) (e u)
    refine ⟨w.map ⟨e.symm, ?_⟩⟩
    intro x y hxy
    rcases hxy with ⟨hne, h | h⟩
    · exact ⟨fun h' ↦ hne (e.symm.injective h'),
        Or.inl ((hadj _ _).mpr (by convert h <;> exact e.apply_symm_apply _))⟩
    · exact ⟨fun h' ↦ hne (e.symm.injective h'),
        Or.inr ((hadj _ _).mpr (by convert h <;> exact e.apply_symm_apply _))⟩

private lemma IsDivisibleEnteringForest.induce_totalWeight_eq_of_isSink {Ψ F : Digraph V}
    (w : V → V → ℝ) {P : Finpartition (Finset.univ : Finset V)}
    (hdiv : IsDivisibleEnteringForest F P) (hle : F ≤ Ψ)
    {F' : Digraph P.parts} (hsplit : F' = splittingDigraph F P)
    {Z : P.parts} (hZsink : F'.IsSink Z) :
    ((Subdigraph.ofDigraph F hle).induce (Z.1 : Set V)).totalWeight w =
      outWeight F w (Z.1 : Set V) := by
  classical
  simp only [Subdigraph.totalWeight_eq_toDigraph, totalWeight_def, outWeight_def]
  congr 1; ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ,
    Subdigraph.toDigraph_adj, Subdigraph.induce_adj, Subdigraph.ofDigraph_adj, Finset.mem_coe]
  constructor
  · rintro ⟨hFuv, huZ, _⟩; exact ⟨huZ, hFuv⟩
  · rintro ⟨huZ, hFuv⟩
    refine ⟨hFuv, huZ, ?_⟩
    by_contra hvZ
    obtain ⟨Y, hYP, hvY⟩ := P.exists_mem (Finset.mem_univ v)
    have hZY : Z ≠ ⟨Y, hYP⟩ := fun heq ↦ hvZ ((congrArg Subtype.val heq) ▸ hvY)
    have hadj : F'.Adj Z ⟨Y, hYP⟩ := by
      rw [hsplit, hdiv.splittingDigraph_adj_iff]
      exact ⟨hZY, u, huZ, v, hvY, hFuv⟩
    exact hZsink ⟨Y, hYP⟩ hadj

private lemma IsDivisibleEnteringForest.outRestrict_isPartitionArcTree_of_adj {Ψ F : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} (hdiv : IsDivisibleEnteringForest F P)
    (hle : F ≤ Ψ) {F' : Digraph P.parts} (hsplit : F' = splittingDigraph F P)
    {X Y : P.parts} (hXY : F'.Adj X Y) :
    ((Subdigraph.ofDigraph F hle).outRestrict (X.1 : Set V)).IsPartitionArcTree
      (X.1 : Set V) (Y.1 : Set V) := by
  have hFX_tree := hdiv.induce_isSubsetTree_of_le hle X
  have hnoSink : ∀ x ∈ (X.1 : Set V), ¬ F.IsSink x := by
    intro x hxX hxsink
    have hXlab : X.1 ∈ forestLabeledParts F P :=
      mem_forestLabeledParts_iff.mpr ⟨X.2, x, hxX, hxsink⟩
    have hXsink : F'.IsSink X := by
      rw [hsplit, hdiv.splittingDigraph_isSink_iff]; exact hXlab
    exact hXsink Y hXY
  have hout :=
    Subdigraph.IsEnteringForest.outRestrict_isOutRootedSubsetTree hle hdiv.1 hFX_tree hnoSink
  obtain ⟨Y', ⟨hY'P, hY'X, hpart'⟩, _⟩ :=
    (Subdigraph.isOutRootedSubsetTree_iff_existsUnique_part X.2).mp hout
  have hpartF :
      ((Subdigraph.ofDigraph F (le_refl F)).outRestrict (X.1 : Set V)).IsPartitionArcTree
        (X.1 : Set V) (Y' : Set V) := by
    have hmap :
        ((Subdigraph.ofDigraph F (le_refl F)).outRestrict (X.1 : Set V)).mapOfLE hle =
          (Subdigraph.ofDigraph F hle).outRestrict (X.1 : Set V) := by
      ext x y
      · simp [Subdigraph.mapOfLE_verts, Subdigraph.outRestrict_verts, Subdigraph.ofDigraph_verts]
      · simp [Subdigraph.mapOfLE_adj, Subdigraph.outRestrict_adj, Subdigraph.ofDigraph_adj]
    rw [← hmap] at hpart'
    exact hpart'
  have hXY'_F : (splittingDigraph F P).Adj X ⟨Y', hY'P⟩ :=
    ⟨fun h ↦ hY'X (congrArg Subtype.val h).symm,
      (Subdigraph.ofDigraph F (le_refl F)).outRestrict (X.1 : Set V), hpartF⟩
  have hF'_forest : IsEnteringForest F' := hsplit ▸ hdiv.splittingDigraph_isEnteringForest
  have hYY' : Y = ⟨Y', hY'P⟩ := hF'_forest.eq_of_adj_left hXY (hsplit ▸ hXY'_F)
  have hYY'_set : (Y' : Set V) = (Y.1 : Set V) :=
    congrArg (fun S : Finset V ↦ (S : Set V)) (congrArg Subtype.val hYY').symm
  rwa [← hYY'_set]

omit [DecidableEq V] in
private lemma outRestrict_totalWeight_eq {Ψ F : Digraph V}
    (w : V → V → ℝ) (hle : F ≤ Ψ) (X : Set V) :
    ((Subdigraph.ofDigraph F hle).outRestrict X).totalWeight w = outWeight F w X := by
  classical
  simp only [Subdigraph.totalWeight_eq_toDigraph, totalWeight_def, outWeight_def]
  congr 1; ext ⟨u, v⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ,
    Subdigraph.toDigraph_adj, Subdigraph.outRestrict_adj, Subdigraph.ofDigraph_adj]
  tauto

omit [DecidableEq V] in
private lemma mem_minKEnteringForests_iff_forall_le {Ψ' : Digraph V} {w' : V → V → ℝ}
    {k : ℕ} {F' : Digraph V} (hF' : F' ∈ kEnteringForests Ψ' k) :
    F' ∈ minKEnteringForests Ψ' w' k ↔
      ∀ G' ∈ kEnteringForests Ψ' k, totalWeight F' w' ≤ totalWeight G' w' := by
  simp only [mem_minKEnteringForests_iff, hF', true_and]
  constructor
  · intro heq G' hG'
    have hle := minForestWeight_le_of_mem (w := w') hG'
    rw [← heq, WithTop.coe_le_coe] at hle
    exact hle
  · intro hmin
    apply le_antisymm
    · rw [minForestWeight_def, Finset.le_inf_iff]
      intro G' hG'
      rw [WithTop.coe_le_coe]
      exact hmin G' (mem_kEnteringForestFinset.mp hG')
    · exact minForestWeight_le_of_mem hF'

end Helpers

section MinimalPrincipals

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A principal `F` of `F'` in `Ψ` is a *minimal principal* if it minimizes `totalWeight F w` among
all principals of `F'` (§2.4 line 607). -/
@[expose] def IsMinimalPrincipal (Ψ : Digraph V) (w : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) (F' : Digraph P.parts) (F : Digraph V) : Prop :=
  IsPrincipal Ψ P F' F ∧ ∀ G : Digraph V, IsPrincipal Ψ P F' G → totalWeight F w ≤ totalWeight G w

lemma isMinimalPrincipal_def (Ψ : Digraph V) (w : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) (F' : Digraph P.parts) (F : Digraph V) :
    IsMinimalPrincipal Ψ w P F' F =
      (IsPrincipal Ψ P F' F ∧
        ∀ G : Digraph V, IsPrincipal Ψ P F' G → totalWeight F w ≤ totalWeight G w) := rfl

@[simp, grind =]
theorem isMinimalPrincipal_iff_def {Ψ : Digraph V} {w : V → V → ℝ}
    {P : Finpartition (Finset.univ : Finset V)} {F' : Digraph P.parts} {F : Digraph V} :
    IsMinimalPrincipal Ψ w P F' F ↔
      IsPrincipal Ψ P F' F ∧
        ∀ G : Digraph V, IsPrincipal Ψ P F' G → totalWeight F w ≤ totalWeight G w := .rfl

/-- Existence of a minimal principal for every `F' ∈ F^k(Ψ|ℵ)` when `Ψ` is tree-divisible by `P`. -/
theorem exists_minimalPrincipal {Ψ : Digraph V} (w : V → V → ℝ)
    {P : Finpartition (Finset.univ : Finset V)} (hdivΨ : IsTreeDivisibleBy Ψ P) {k : ℕ}
    {F' : Digraph P.parts} (hF' : F' ∈ kEnteringForests (splittingDigraph Ψ P) k) :
    ∃ F ∈ kEnteringForests Ψ k, IsMinimalPrincipal Ψ w P F' F := by
  classical
  obtain ⟨F₀, _, hprin₀⟩ := exists_principal hdivΨ hF'
  let S : Finset (Digraph V) := Finset.univ.filter fun G ↦ IsPrincipal Ψ P F' G
  have hSne : S.Nonempty := ⟨F₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprin₀⟩⟩
  obtain ⟨F, hFS, hFmin⟩ := Finset.exists_min_image S (fun G ↦ totalWeight G w) hSne
  have hprinF : IsPrincipal Ψ P F' F := (Finset.mem_filter.mp hFS).2
  exact ⟨F, hprinF.mem_kEnteringForests hF', hprinF, fun G hG ↦
    hFmin G (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG⟩)⟩

/-- Helper: replacing outgoing arcs on `X.1` of a principal `F` of `F'` with a tree
`T : Subdigraph Ψ` satisfying `T.IsPartitionArcTree X.1 Y.1` (when `F'.Adj X Y`) produces another
principal `replaceOut F T.toDigraph X.1` of `F'` in `Ψ`. -/
private lemma replaceOut_partitionArcTree_isPrincipal {Ψ F : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} {F' : Digraph P.parts}
    (hprin : IsPrincipal Ψ P F' F) {X Y : P.parts} (hXY : F'.Adj X Y)
    {T : Subdigraph Ψ} (hT : T.IsPartitionArcTree (X.1 : Set V) (Y.1 : Set V)) :
    IsPrincipal Ψ P F' (replaceOut F T.toDigraph (X.1 : Set V)) := by
  classical
  let H := replaceOut F T.toDigraph (X.1 : Set V)
  have hHΨ : H ≤ Ψ := replaceOut_le_of_le (X.1 : Set V) hprin.1 T.toDigraph_le
  have hTforest : Papers.arxiv_2507_11909.IsEnteringForest T.toDigraph :=
    Subdigraph.isEnteringForest_iff_toDigraph.mp hT.isOutRootedSubsetTree.1.1
  have hH_out : ∀ u v₁ v₂ : V, H.Adj u v₁ → H.Adj u v₂ → v₁ = v₂ := by
    rintro u v₁ v₂ (⟨_, h1⟩ | ⟨hu, h1⟩) (⟨_, h2⟩ | ⟨hu', h2⟩)
    · exact hTforest.eq_of_adj_left h1 h2
    · exact (hu' ‹_›).elim
    · exact (hu ‹_›).elim
    · exact (hprin.2.1.1 : IsEnteringForest F).eq_of_adj_left h1 h2
  obtain ⟨r, ⟨hrY, hrX, hTverts, _, ⟨q, ⟨hqX, hqr, hTq⟩, _⟩⟩, _⟩ :=
    hT.existsUnique_arc_between
  have hH_out_X : ∀ u v : V, u ∈ X.1 → H.Adj u v → v ∈ X.1 ∨ (u = q ∧ v = r) := by
    rintro u v huX (⟨_, hTuv⟩ | ⟨hu', _⟩)
    · have hvT : v ∈ T.verts := T.snd_mem hTuv
      rw [hTverts, Set.mem_insert_iff] at hvT
      rcases hvT with rfl | hvX
      · right
        have husink : ∀ z, ¬ (T.induce (X.1 : Set V)).Adj u z := by
          rintro z ⟨huz, _, hzX⟩
          exact hrX ((hTforest.eq_of_adj_left huz hTuv) ▸ hzX)
        obtain ⟨_, _, hquniqT⟩ := hT.isOutRootedSubsetTree.2.2.1.2.existsUnique_root
        have huq : u = q :=
          (hquniqT u ⟨hTq.1.symm ▸ huX, husink⟩).trans
            (hquniqT q ⟨hTq.1.symm ▸ hqX, hTq.2.2.2⟩).symm
        exact ⟨huq, rfl⟩
      · exact Or.inl hvX
    · exact (hu' (Finset.mem_coe.mpr huX)).elim
  have hH_step_part : ∀ (A B : P.parts) (a b : V), a ∈ A.1 → b ∈ B.1 → H.Adj a b →
      (A = B ∧ ((Subdigraph.ofDigraph H (le_refl H)).induce (A.1 : Set V)).Adj a b) ∨
      F'.Adj A B := by
    intro A B a b haA hbB hab
    by_cases hAB : A = B
    · subst hAB; exact Or.inl ⟨rfl, hab, haA, hbB⟩
    · right
      by_cases hAX : A = X
      · subst hAX
        rcases hH_out_X a b haA hab with hbX | ⟨_, rfl⟩
        · exact False.elim (Finset.disjoint_left.mp
            (P.disjoint A.2 B.2 (Subtype.coe_ne_coe.mpr hAB)) hbX hbB)
        · have hYB : Y = B := by
            apply Subtype.ext; by_contra hne
            exact Finset.disjoint_left.mp (P.disjoint Y.2 B.2 hne) hrY hbB
          exact hYB ▸ hXY
      · have haX : a ∉ X.1 := fun haX ↦
          Finset.disjoint_left.mp (P.disjoint A.2 X.2 (Subtype.coe_ne_coe.mpr hAX)) haA haX
        have hFab : F.Adj a b := by
          rcases hab with ⟨ha', _⟩ | ⟨_, hFab⟩
          · exact (haX ha').elim
          · exact hFab
        rw [hprin.2.2, hprin.2.1.splittingDigraph_adj_iff]
        exact ⟨hAB, a, haA, b, hbB, hFab⟩
  have hH_induce_tree : ∀ A : P.parts,
      ((Subdigraph.ofDigraph H (le_refl H)).induce (A.1 : Set V)).IsSubsetTree (A.1 : Set V) := by
    intro A
    by_cases hAX : A = X
    · subst hAX
      have hTsub : (T.induce (A.1 : Set V)).IsSubsetTree (A.1 : Set V) :=
        hT.isOutRootedSubsetTree.2.2.1
      have hverts :
          ((Subdigraph.ofDigraph H (le_refl H)).induce (A.1 : Set V)).verts = (A.1 : Set V) := by
        ext u; simp [Subdigraph.induce_verts, Subdigraph.ofDigraph_verts]
      have hadj_iff : ∀ u v : V,
          ((Subdigraph.ofDigraph H (le_refl H)).induce (A.1 : Set V)).Adj u v ↔
            (T.induce (A.1 : Set V)).Adj u v := by
        intro u v
        simp only [Subdigraph.induce_adj, Subdigraph.ofDigraph_adj, H, replaceOut_adj]
        constructor
        · rintro ⟨⟨_, hTuv⟩ | ⟨hu', _⟩, huA, hvA⟩
          · exact ⟨hTuv, huA, hvA⟩
          · exact (hu' huA).elim
        · rintro ⟨hTuv, huA, hvA⟩
          exact ⟨Or.inl ⟨huA, hTuv⟩, huA, hvA⟩
      have hmem_map : ∀ {v : V},
          v ∈ ((Subdigraph.ofDigraph H (le_refl H)).induce (A.1 : Set V)).verts →
          v ∈ (T.induce (A.1 : Set V)).verts := fun hv ↦ hTsub.1.symm ▸ (hverts ▸ hv)
      have hmem_inv : ∀ {v : V},
          v ∈ (T.induce (A.1 : Set V)).verts →
          v ∈ ((Subdigraph.ofDigraph H (le_refl H)).induce (A.1 : Set V)).verts :=
        fun hv ↦ hverts.symm ▸ (hTsub.1 ▸ hv)
      refine ⟨hverts, ⟨?_, ?_⟩, ?_⟩
      · intro u hcycle
        have hmap : ∀ {a b : ((Subdigraph.ofDigraph H (le_refl H)).induce (A.1 : Set V)).verts},
            TransGen ((Subdigraph.ofDigraph H (le_refl H)).induce (A.1 : Set V)).coe.reverse.Adj
              a b →
            TransGen (T.induce (A.1 : Set V)).coe.reverse.Adj
              ⟨a.1, hmem_map a.2⟩ ⟨b.1, hmem_map b.2⟩ := by
          intro a b hab
          induction hab with
          | single h =>
            refine .single ?_
            rw [Digraph.reverse_adj, Subdigraph.coe_adj] at h ⊢
            exact (hadj_iff _ _).mp h
          | tail _ hstep ih =>
            refine ih.tail ?_
            rw [Digraph.reverse_adj, Subdigraph.coe_adj] at hstep ⊢
            exact (hadj_iff _ _).mp hstep
        exact hTsub.2.1.1 _ (hmap hcycle)
      · intro u₁ u₂ v h₁ h₂
        have h₁' : (T.induce (A.1 : Set V)).coe.reverse.Adj
            ⟨u₁.1, hmem_map u₁.2⟩ ⟨v.1, hmem_map v.2⟩ := by
          rw [Digraph.reverse_adj, Subdigraph.coe_adj] at h₁ ⊢
          exact (hadj_iff v.1 u₁.1).mp h₁
        have h₂' : (T.induce (A.1 : Set V)).coe.reverse.Adj
            ⟨u₂.1, hmem_map u₂.2⟩ ⟨v.1, hmem_map v.2⟩ := by
          rw [Digraph.reverse_adj, Subdigraph.coe_adj] at h₂ ⊢
          exact (hadj_iff v.1 u₂.1).mp h₂
        have heq := hTsub.2.1.2 ⟨u₁.1, hmem_map u₁.2⟩ ⟨u₂.1, hmem_map u₂.2⟩ ⟨v.1, hmem_map v.2⟩
          h₁' h₂'
        exact Subtype.ext (congrArg (Subtype.val : (T.induce (A.1 : Set V)).verts → V) heq)
      · have hsg_iso :
            ((Subdigraph.ofDigraph H (le_refl H)).induce
                (A.1 : Set V)).coe.toSimpleGraphInclusive ≃g
              (T.induce (A.1 : Set V)).coe.toSimpleGraphInclusive :=
          { toFun := fun u ↦ ⟨u.1, hmem_map u.2⟩
            invFun := fun u ↦ ⟨u.1, hmem_inv u.2⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext rfl
            map_rel_iff' := by
              intro a b
              dsimp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel, Subtype.mk.injEq]
              simp only [Subdigraph.coe_adj, hadj_iff]
              exact and_congr
                ⟨fun h ha ↦ h (congrArg _ ha), fun h ha ↦ h (Subtype.ext
                  (congrArg (Subtype.val : (T.induce (A.1 : Set V)).verts → V) ha))⟩
                .rfl }
        exact hsg_iso.connected_iff.mpr hTsub.2.2
    · exact replaceOut_induce_isSubsetTree_of_disjoint
        (Finset.disjoint_coe.mpr (P.disjoint A.2 X.2 (Subtype.coe_ne_coe.mpr hAX)))
        (hprin.2.1.2 A.1 A.2)
        (fun u v huX ↦ by simp only [H, replaceOut_adj]; tauto)
  have hF'forest : IsEnteringForest F' :=
    hprin.2.2 ▸ hprin.2.1.splittingDigraph_isEnteringForest
  have hH_acyc : H.IsAcyclic := by
    intro v hvv
    have hlift : ∀ {a b : V}, TransGen H.Adj a b →
        ∀ (A B : P.parts) (haA : a ∈ A.1) (hbB : b ∈ B.1),
        (∃ (hAB : A = B),
          TransGen ((Subdigraph.ofDigraph H (le_refl H)).induce (A.1 : Set V)).coe.Adj
            ⟨a, Set.mem_univ a, haA⟩ ⟨b, Set.mem_univ b, hAB ▸ hbB⟩) ∨
        TransGen F'.Adj A B := by
      intro a b hab
      induction hab with
      | @single b h =>
        intro A B haA hbB
        rcases hH_step_part A B a b haA hbB h with ⟨hAB, hadj⟩ | hF'adj
        · cases hAB; left
          refine ⟨rfl, .single ?_⟩
          rw [Subdigraph.coe_adj]; exact hadj
        · exact Or.inr (.single hF'adj)
      | @tail b c h_ab hbc ih =>
        intro A C haA hcC
        generalize hBdef : (⟨P.part b, (P.part_mem).mpr (Finset.mem_univ b)⟩ : P.parts) = B
        have hbB : b ∈ B.1 := hBdef ▸ P.mem_part (Finset.mem_univ b)
        rcases ih A B haA hbB with ⟨hAB, h1⟩ | h1
        · cases hAB
          rcases hH_step_part A C b c hbB hcC hbc with ⟨hAC, hadj⟩ | h2
          · cases hAC; left
            refine ⟨rfl, h1.tail ?_⟩
            rw [Subdigraph.coe_adj]; exact hadj
          · exact Or.inr (.single h2)
        · rcases hH_step_part B C b c hbB hcC hbc with ⟨hBC, _⟩ | h2
          · cases hBC; exact Or.inr h1
          · exact Or.inr (h1.tail h2)
    let A : P.parts := ⟨P.part v, (P.part_mem).mpr (Finset.mem_univ v)⟩
    have hvA : v ∈ A.1 := P.mem_part (Finset.mem_univ v)
    rcases hlift hvv A A hvA hvA with ⟨_, hcycle⟩ | hcycle
    · exact (hH_induce_tree A).2.1.isAcyclic ⟨v, Set.mem_univ v, hvA⟩ hcycle
    · exact hF'forest.isAcyclic A hcycle
  have hH_div : IsDivisibleEnteringForest H P :=
    ⟨isEnteringForest_iff.mpr ⟨hH_acyc, hH_out⟩, fun A hAP ↦ hH_induce_tree ⟨A, hAP⟩⟩
  have hH_split_eq : splittingDigraph H P = F' := by
    ext A B
    rw [hH_div.splittingDigraph_adj_iff]
    constructor
    · rintro ⟨hAB, a, haA, b, hbB, hab⟩
      rcases hH_step_part A B a b haA hbB hab with ⟨hEq, _⟩ | hF'adj
      · exact (hAB hEq).elim
      · exact hF'adj
    · intro hAB
      have hne : A ≠ B := fun hEq ↦ hF'forest.isLoopless A (hEq ▸ hAB)
      by_cases hAX : A = X
      · subst hAX
        have hBY : B = Y := by
          by_contra hBY
          exact hBY (hF'forest.eq_of_adj_left hAB hXY)
        subst hBY
        exact ⟨hne, q, hqX, r, hrY, Or.inl ⟨hqX, hqr⟩⟩
      · obtain ⟨_, a, haA, b, hbB, hFab⟩ :=
          (hprin.2.1.splittingDigraph_adj_iff A B).mp (hprin.2.2 ▸ hAB)
        have haX : a ∉ X.1 := fun haX ↦
          Finset.disjoint_left.mp (P.disjoint A.2 X.2 (Subtype.coe_ne_coe.mpr hAX)) haA haX
        exact ⟨hne, a, haA, b, hbB, Or.inr ⟨haX, hFab⟩⟩
  exact ⟨hHΨ, hH_div, hH_split_eq.symm⟩

/-- Helper: replacing outgoing arcs on `Z.1` of a principal `F` of `F'` with a tree
`T : Subdigraph Ψ` satisfying `T.IsSubsetTree Z.1` (when `F'.IsSink Z`) produces another
principal `replaceOut F T.toDigraph Z.1` of `F'` in `Ψ`. -/
private lemma replaceOut_subsetTree_isPrincipal {Ψ F : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} {F' : Digraph P.parts}
    (hprin : IsPrincipal Ψ P F' F) {Z : P.parts} (hsink : F'.IsSink Z)
    {T : Subdigraph Ψ} (hT : T.IsSubsetTree (Z.1 : Set V)) :
    IsPrincipal Ψ P F' (replaceOut F T.toDigraph (Z.1 : Set V)) := by
  classical
  let G := replaceOut F T.toDigraph (Z.1 : Set V)
  have hGΨ : G ≤ Ψ := replaceOut_le_of_le (Z.1 : Set V) hprin.1 T.toDigraph_le
  have hTforest : Papers.arxiv_2507_11909.IsEnteringForest T.toDigraph :=
    Subdigraph.isEnteringForest_iff_toDigraph.mp hT.2.1
  have hout_empty : outNeighborhood T.toDigraph (Z.1 : Set V) = ∅ := by
    ext v
    simp only [mem_outNeighborhood_iff, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    intro hvZ u _ hTuv
    exact hvZ (hT.1 ▸ T.snd_mem hTuv)
  have hG_forest : IsEnteringForest G :=
    IsEnteringForest.replaceOut_of_outNeighborhood_eq_empty hprin.2.1.1 hTforest hout_empty
  have hG_induce_tree : ∀ A : P.parts,
      ((Subdigraph.ofDigraph G (le_refl G)).induce (A.1 : Set V)).IsSubsetTree (A.1 : Set V) := by
    intro A
    by_cases hAZ : A = Z
    · subst hAZ
      have hverts :
          ((Subdigraph.ofDigraph G (le_refl G)).induce (A.1 : Set V)).verts = (A.1 : Set V) := by
        ext u; simp [Subdigraph.induce_verts, Subdigraph.ofDigraph_verts]
      have hadj_iff : ∀ u v : V,
          ((Subdigraph.ofDigraph G (le_refl G)).induce (A.1 : Set V)).Adj u v ↔ T.Adj u v := by
        intro u v
        simp only [Subdigraph.induce_adj, Subdigraph.ofDigraph_adj, G, replaceOut_adj]
        constructor
        · rintro ⟨⟨_, hTuv⟩ | ⟨hu', _⟩, huA, _⟩
          · exact hTuv
          · exact (hu' huA).elim
        · intro hTuv
          exact ⟨Or.inl ⟨hT.1 ▸ T.fst_mem hTuv, hTuv⟩,
            hT.1 ▸ T.fst_mem hTuv, hT.1 ▸ T.snd_mem hTuv⟩
      have hmem_map : ∀ {v : V},
          v ∈ ((Subdigraph.ofDigraph G (le_refl G)).induce (A.1 : Set V)).verts → v ∈ T.verts :=
        fun hv ↦ hT.1.symm ▸ (hverts ▸ hv)
      have hmem_inv : ∀ {v : V},
          v ∈ T.verts → v ∈ ((Subdigraph.ofDigraph G (le_refl G)).induce (A.1 : Set V)).verts :=
        fun hv ↦ hverts.symm ▸ (hT.1 ▸ hv)
      refine ⟨hverts, ⟨?_, ?_⟩, ?_⟩
      · intro u hcycle
        have hmap : ∀ {a b : ((Subdigraph.ofDigraph G (le_refl G)).induce (A.1 : Set V)).verts},
            TransGen ((Subdigraph.ofDigraph G (le_refl G)).induce (A.1 : Set V)).coe.reverse.Adj
              a b →
            TransGen T.coe.reverse.Adj ⟨a.1, hmem_map a.2⟩ ⟨b.1, hmem_map b.2⟩ := by
          intro a b hab
          induction hab with
          | single h =>
            refine .single ?_
            rw [Digraph.reverse_adj, Subdigraph.coe_adj] at h ⊢
            exact (hadj_iff _ _).mp h
          | tail _ hstep ih =>
            refine ih.tail ?_
            rw [Digraph.reverse_adj, Subdigraph.coe_adj] at hstep ⊢
            exact (hadj_iff _ _).mp hstep
        exact hT.2.1.1 _ (hmap hcycle)
      · intro u₁ u₂ v h₁ h₂
        have h₁' : T.coe.reverse.Adj ⟨u₁.1, hmem_map u₁.2⟩ ⟨v.1, hmem_map v.2⟩ := by
          rw [Digraph.reverse_adj, Subdigraph.coe_adj] at h₁ ⊢
          exact (hadj_iff v.1 u₁.1).mp h₁
        have h₂' : T.coe.reverse.Adj ⟨u₂.1, hmem_map u₂.2⟩ ⟨v.1, hmem_map v.2⟩ := by
          rw [Digraph.reverse_adj, Subdigraph.coe_adj] at h₂ ⊢
          exact (hadj_iff v.1 u₂.1).mp h₂
        have heq := hT.2.1.2 ⟨u₁.1, hmem_map u₁.2⟩ ⟨u₂.1, hmem_map u₂.2⟩ ⟨v.1, hmem_map v.2⟩
          h₁' h₂'
        exact Subtype.ext (congrArg (Subtype.val : T.verts → V) heq)
      · have hsg_iso :
            ((Subdigraph.ofDigraph G (le_refl G)).induce
                (A.1 : Set V)).coe.toSimpleGraphInclusive ≃g
              T.coe.toSimpleGraphInclusive :=
          { toFun := fun u ↦ ⟨u.1, hmem_map u.2⟩
            invFun := fun u ↦ ⟨u.1, hmem_inv u.2⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext rfl
            map_rel_iff' := by
              intro a b
              dsimp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel, Subtype.mk.injEq]
              simp only [Subdigraph.coe_adj, hadj_iff]
              exact and_congr
                ⟨fun h ha ↦ h (congrArg _ ha), fun h ha ↦ h (Subtype.ext
                  (congrArg (Subtype.val : T.verts → V) ha))⟩
                .rfl }
        exact hsg_iso.connected_iff.mpr hT.2.2
    · exact replaceOut_induce_isSubsetTree_of_disjoint
        (Finset.disjoint_coe.mpr (P.disjoint A.2 Z.2 (Subtype.coe_ne_coe.mpr hAZ)))
        (hprin.2.1.2 A.1 A.2)
        (fun u v huZ ↦ by simp only [G, replaceOut_adj]; tauto)
  have hG_div : IsDivisibleEnteringForest G P := ⟨hG_forest, fun A hAP ↦ hG_induce_tree ⟨A, hAP⟩⟩
  have hG_split_eq : splittingDigraph G P = F' := by
    ext A B
    rw [hG_div.splittingDigraph_adj_iff, hprin.2.2, hprin.2.1.splittingDigraph_adj_iff]
    constructor
    · rintro ⟨hAB, a, haA, b, hbB, ⟨haZ, hTab⟩ | ⟨_, hFab⟩⟩
      · have hAZ : A = Z := by
          apply Subtype.ext; by_contra hne
          exact Finset.disjoint_left.mp (P.disjoint A.2 Z.2 hne) haA haZ
        subst hAZ
        have hbA : b ∈ A.1 := Finset.mem_coe.mp (hT.1 ▸ T.snd_mem hTab)
        exact False.elim (Finset.disjoint_left.mp
          (P.disjoint A.2 B.2 (Subtype.coe_ne_coe.mpr hAB)) hbA hbB)
      · exact ⟨hAB, a, haA, b, hbB, hFab⟩
    · rintro ⟨hAB, a, haA, b, hbB, hFab⟩
      have hAZ : A ≠ Z := by
        rintro rfl
        have hF'_adj : F'.Adj A B := by
          rw [hprin.2.2, hprin.2.1.splittingDigraph_adj_iff]
          exact ⟨hAB, a, haA, b, hbB, hFab⟩
        exact hsink B hF'_adj
      have haZ : a ∉ Z.1 := fun haZ ↦
        Finset.disjoint_left.mp (P.disjoint A.2 Z.2 (Subtype.coe_ne_coe.mpr hAZ)) haA haZ
      exact ⟨hAB, a, haA, b, hbB, Or.inr ⟨haZ, hFab⟩⟩
  exact ⟨hGΨ, hG_div, hG_split_eq.symm⟩

/-- **Theorem 1** (§2.4 lines 610–637, `Eq. l=`): Let `F' ∈ F^k(Ψ|ℵ)` and let `F` be a principal
of `F'`. Then `F` is a minimal principal if and only if
1. `Υ^F_Z = λ^•_Z` for every `Z ∈ ℵ_F^•` (`F'.IsSink Z`), and
2. `Υ^F_X = λ_{XY}` for every `(X, Y) ∈ A(F')` (`F'.Adj X Y`). -/
theorem isMinimalPrincipal_iff {Ψ : Digraph V} (w : V → V → ℝ)
    {P : Finpartition (Finset.univ : Finset V)} {k : ℕ}
    {F' : Digraph P.parts} (_hF' : F' ∈ kEnteringForests (splittingDigraph Ψ P) k)
    {F : Digraph V} (hprin : IsPrincipal Ψ P F' F) :
    IsMinimalPrincipal Ψ w P F' F ↔
      (∀ Z : P.parts, F'.IsSink Z →
        (outWeight F w (Z.1 : Set V) : WithTop ℝ) = subsetTreeWeight Ψ w (Z.1 : Set V)) ∧
      (∀ X Y : P.parts, F'.Adj X Y →
        (outWeight F w (X.1 : Set V) : WithTop ℝ) =
          partitionArcTreeWeight Ψ w (X.1 : Set V) (Y.1 : Set V)) := by
  constructor
  · intro hmin
    refine ⟨fun Z hZsink ↦ ?_, fun X Y hXY ↦ ?_⟩
    · have hFZ_tree := hprin.2.1.induce_isSubsetTree_of_le hprin.1 Z
      have hwt := hprin.2.1.induce_totalWeight_eq_of_isSink w hprin.1 hprin.2.2 hZsink
      have hle : subsetTreeWeight Ψ w (Z.1 : Set V) ≤ (outWeight F w (Z.1 : Set V) : WithTop ℝ) :=
        hwt ▸ subsetTreeWeight_le_of_mem hFZ_tree
      obtain ⟨T, hT, hTwt⟩ := exists_isSubsetTree_totalWeight_eq (w := w) ⟨_, hFZ_tree⟩
      have hGge : totalWeight F w ≤ totalWeight (replaceOut F T.toDigraph (Z.1 : Set V)) w :=
        hmin.2 _ (replaceOut_subsetTree_isPrincipal hprin hZsink hT)
      rw [totalWeight_replaceOut] at hGge
      have hTout : outWeight T.toDigraph w (Z.1 : Set V) = T.totalWeight w := by
        simp only [Subdigraph.totalWeight_eq_toDigraph, totalWeight_def, outWeight_def]
        congr 1; ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ,
          Subdigraph.toDigraph_adj]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hT.1 ▸ T.fst_mem h, h⟩⟩
      have hTwt' : (outWeight T.toDigraph w (Z.1 : Set V) : WithTop ℝ) =
          subsetTreeWeight Ψ w (Z.1 : Set V) := by
        rw [hTout]; exact hTwt
      have hFsplit :
          totalWeight F w = outWeight F w (Z.1 : Set V) + outWeight F w (Z.1 : Set V)ᶜ := by
        rw [totalWeight_def, ← Set.union_compl_self (Z.1 : Set V),
          outWeight_union _ _ disjoint_compl_right]
      have hle2 :
          (outWeight F w (Z.1 : Set V) : WithTop ℝ) ≤ subsetTreeWeight Ψ w (Z.1 : Set V) := by
        rw [← hTwt', WithTop.coe_le_coe]; linarith
      exact le_antisymm hle2 hle
    · have hFXY_tree := hprin.2.1.outRestrict_isPartitionArcTree_of_adj hprin.1 hprin.2.2 hXY
      have hwt := outRestrict_totalWeight_eq w hprin.1 (X.1 : Set V)
      have hle :
          partitionArcTreeWeight Ψ w (X.1 : Set V) (Y.1 : Set V) ≤
            (outWeight F w (X.1 : Set V) : WithTop ℝ) :=
        hwt ▸ partitionArcTreeWeight_le_of_mem hFXY_tree
      obtain ⟨T, hT, hTwt⟩ := exists_isPartitionArcTree_totalWeight_eq ⟨_, hFXY_tree⟩
      have hHge : totalWeight F w ≤ totalWeight (replaceOut F T.toDigraph (X.1 : Set V)) w :=
        hmin.2 _ (replaceOut_partitionArcTree_isPrincipal hprin hXY hT)
      rw [totalWeight_replaceOut] at hHge
      have hTwt' : (outWeight T.toDigraph w (X.1 : Set V) : WithTop ℝ) =
          partitionArcTreeWeight Ψ w (X.1 : Set V) (Y.1 : Set V) := by
        have hverts_eq :
            (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ Set.univ ∧ T.toDigraph.Adj p.1 p.2)
              (Classical.decPred _) Finset.univ) =
            (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ (X.1 : Set V) ∧ T.toDigraph.Adj p.1 p.2)
              (Classical.decPred _) Finset.univ) := by
          ext ⟨u, v⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_univ,
            Subdigraph.toDigraph_adj]
          refine ⟨fun hTuv ↦ ⟨?_, hTuv⟩, fun ⟨_, hTuv⟩ ↦ hTuv⟩
          obtain ⟨r, ⟨_, hrX, hTverts, hrsink, _⟩, _⟩ := hT.existsUnique_arc_between
          have huT : u ∈ (X.1 : Set V) ∨ u = r := by
            have := T.fst_mem hTuv
            rw [hTverts, Set.mem_insert_iff] at this
            exact this.symm
          rcases huT with huX | rfl
          · exact huX
          · exact (hrsink v hTuv).elim
        have hsum_eq : T.totalWeight w = outWeight T.toDigraph w (X.1 : Set V) := by
          simp only [Subdigraph.totalWeight_eq_toDigraph, totalWeight_def, outWeight_def, hverts_eq]
        rwa [← hsum_eq]
      have hFsplit :
          totalWeight F w = outWeight F w (X.1 : Set V) + outWeight F w (X.1 : Set V)ᶜ := by
        rw [totalWeight_def, ← Set.union_compl_self (X.1 : Set V),
          outWeight_union _ _ disjoint_compl_right]
      have hle2 :
          (outWeight F w (X.1 : Set V) : WithTop ℝ) ≤
            partitionArcTreeWeight Ψ w (X.1 : Set V) (Y.1 : Set V) := by
        rw [← hTwt', WithTop.coe_le_coe]; linarith
      exact le_antisymm hle2 hle
  · rintro ⟨hsink_eq, harc_eq⟩
    refine ⟨hprin, fun G hGprin ↦ ?_⟩
    have hF_sum : totalWeight F w = ∑ X : P.parts, outWeight F w (X.1 : Set V) := by
      rw [← sum_outWeight_finpartition F w P]; symm
      refine Finset.sum_bij (fun X _ ↦ X.1) (fun X _ ↦ X.2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun X hX ↦ ⟨⟨X, hX⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have hG_sum : totalWeight G w = ∑ X : P.parts, outWeight G w (X.1 : Set V) := by
      rw [← sum_outWeight_finpartition G w P]; symm
      refine Finset.sum_bij (fun X _ ↦ X.1) (fun X _ ↦ X.2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun X hX ↦ ⟨⟨X, hX⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hF_sum, hG_sum]
    refine Finset.sum_le_sum fun X _ ↦ ?_
    by_cases hXsink : F'.IsSink X
    · have hle := subsetTreeWeight_le_of_mem (w := w)
        (hGprin.2.1.induce_isSubsetTree_of_le hGprin.1 X)
      rw [← hsink_eq X hXsink,
        hGprin.2.1.induce_totalWeight_eq_of_isSink w hGprin.1 hGprin.2.2 hXsink,
        WithTop.coe_le_coe] at hle
      exact hle
    · rw [isSink_iff] at hXsink; push Not at hXsink
      obtain ⟨Y, hXY⟩ := hXsink
      have hle := partitionArcTreeWeight_le_of_mem (w := w)
        (hGprin.2.1.outRestrict_isPartitionArcTree_of_adj hGprin.1 hGprin.2.2 hXY)
      rw [← harc_eq X Y hXY, outRestrict_totalWeight_eq w hGprin.1 (X.1 : Set V),
        WithTop.coe_le_coe] at hle
      exact hle

/-- **Theorem 2** (§2.4 lines 645–673, `Eqs. vv, lll, ll`): Let `F' ∈ F^k(Ψ|ℵ)`, let `F` be a
minimal principal of `F'`, let `X ∈ ℵ_F^∘` (so `(X, Y) ∈ A(F')`), and let `(x, y)` be the unique
arc of `F` with `x ∈ X` and `y ∈ Y`. Then
`f'_{XY} = ψ^ℵ_{XY} ≥ ψ_{xy} = f^ℵ_{XY}`, with `ψ^ℵ_{XY} - ψ_{xy} = λ^{•x}_X - λ^•_X ≥ 0`,
and equality holds if and only if `F|_X ∈ tilde T^•_X`. -/
theorem minimalPrincipal_splittingWeight_ge {Ψ : Digraph V} (w : V → V → ℝ)
    {P : Finpartition (Finset.univ : Finset V)} {k : ℕ}
    {F' : Digraph P.parts} (hF' : F' ∈ kEnteringForests (splittingDigraph Ψ P) k)
    {F : Digraph V} (hmin : IsMinimalPrincipal Ψ w P F' F)
    {X Y : P.parts} (hXY : F'.Adj X Y)
    {x y : V} (hxX : x ∈ X.1) (hyY : y ∈ Y.1) (hxy : F.Adj x y) :
    splittingWeight F w P X Y ≤ splittingWeight Ψ w P X Y ∧
      (splittingWeight Ψ w P X Y = splittingWeight F w P X Y ↔
        ((Subdigraph.ofDigraph F hmin.1.1).induce (X.1 : Set V)).IsMinSubsetTree
          w (X.1 : Set V)) := by
  have hXY_Ψ : (splittingDigraph Ψ P).Adj X Y := hF'.1 hXY
  have hXY_F : (splittingDigraph F P).Adj X Y := hmin.1.2.2 ▸ hXY
  have harc_eq := ((isMinimalPrincipal_iff w hF' hmin.1).mp hmin).2 X Y hXY
  have hhyX : y ∉ X.1 := fun hyX ↦
    Finset.disjoint_left.mp (P.disjoint X.2 Y.2 (Subtype.coe_ne_coe.mpr hXY_F.1)) hyX hyY
  have hFX_ind :
      ((Subdigraph.ofDigraph F hmin.1.1).induce (X.1 : Set V)).IsRootedSubsetTree
        (X.1 : Set V) x := by
    refine ⟨by simp [Subdigraph.induce_verts],
      (hmin.1.2.1.induce_isSubsetTree_of_le hmin.1.1 X).2, hxX, fun z hxz ↦ ?_⟩
    rw [Subdigraph.induce_adj] at hxz
    exact hhyX (((hmin.1.2.1.1 : IsEnteringForest F).eq_of_adj_left hxz.1 hxy) ▸ hxz.2.2)
  have hFX_wt :
      ((Subdigraph.ofDigraph F hmin.1.1).induce (X.1 : Set V)).totalWeight w =
        outWeight F w (X.1 : Set V) - w x y := by
    classical
    simp only [Subdigraph.totalWeight_eq_toDigraph, totalWeight_def, outWeight_def]
    have hsplit :
        (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ (X.1 : Set V) ∧ F.Adj p.1 p.2)
          (Classical.decPred _) Finset.univ) =
        (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ Set.univ ∧
          ((Subdigraph.ofDigraph F hmin.1.1).induce (X.1 : Set V)).toDigraph.Adj p.1 p.2)
          (Classical.decPred _) Finset.univ) ∪ {(x, y)} := by
      ext ⟨u, v⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, Prod.mk.injEq, Subdigraph.toDigraph_adj, Subdigraph.induce_adj,
        Subdigraph.ofDigraph_adj, Set.mem_univ, Finset.mem_coe]
      constructor
      · rintro ⟨huX, hFuv⟩
        by_cases hux : u = x
        · subst hux
          exact Or.inr ⟨rfl, (hmin.1.2.1.1 : IsEnteringForest F).eq_of_adj_left hFuv hxy⟩
        · have hvX : v ∈ X.1 := by
            by_contra hvX
            have husink :
                ∀ z, ¬ ((Subdigraph.ofDigraph F (le_refl F)).induce (X.1 : Set V)).Adj u z :=
              fun z ⟨huz, _, hzX⟩ ↦
                hvX (((hmin.1.2.1.1 : IsEnteringForest F).eq_of_adj_left huz hFuv) ▸ hzX)
            have hxsink :
                ∀ z, ¬ ((Subdigraph.ofDigraph F (le_refl F)).induce (X.1 : Set V)).Adj x z :=
              fun z ⟨hxz, _, hzX⟩ ↦
                hhyX (((hmin.1.2.1.1 : IsEnteringForest F).eq_of_adj_left hxz hxy) ▸ hzX)
            exact hux ((partRootOfDivisible_eq_of_isSink_induce hmin.1.2.1 huX husink).trans
              (partRootOfDivisible_eq_of_isSink_induce hmin.1.2.1 hxX hxsink).symm)
          exact Or.inl ⟨hFuv, huX, hvX⟩
      · rintro (⟨hFuv, huX, _⟩ | ⟨rfl, rfl⟩)
        exacts [⟨huX, hFuv⟩, ⟨hxX, hxy⟩]
    have hdisj : Disjoint
        (@Finset.filter (V × V) (fun p : V × V ↦ p.1 ∈ Set.univ ∧
          ((Subdigraph.ofDigraph F hmin.1.1).induce (X.1 : Set V)).toDigraph.Adj p.1 p.2)
          (Classical.decPred _) Finset.univ) {(x, y)} := by
      rw [Finset.disjoint_singleton_right]
      intro hmem; rw [@Finset.mem_filter] at hmem
      simp only [Subdigraph.toDigraph_adj, Subdigraph.induce_adj] at hmem
      exact hhyX hmem.2.2.2.2
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_singleton]
    ring
  have hsw_F : splittingWeight F w P X Y = w x y :=
    splittingWeight_forest_eq w hmin.1.2.1 hXY_F hxX hyY hxy
  have h1 : (partitionArcTreeWeight Ψ w (X.1 : Set V) (Y.1 : Set V)).untop
      (partitionArcTreeWeight_ne_top_of_splittingDigraph_adj hXY_Ψ) =
      outWeight F w (X.1 : Set V) := by
    rw [← WithTop.coe_inj, WithTop.coe_untop, harc_eq]
  have hsw_Ψ : splittingWeight Ψ w P X Y =
      outWeight F w (X.1 : Set V) -
        (subsetTreeWeight Ψ w (X.1 : Set V)).untop
          (subsetTreeWeight_ne_top_of_splittingDigraph_adj hXY_Ψ) := by
    rw [splittingWeight_def]; split_ifs; rw [h1]
  have hsub_le : subsetTreeWeight Ψ w (X.1 : Set V) ≤
      ((outWeight F w (X.1 : Set V) - w x y : ℝ) : WithTop ℝ) :=
    hFX_wt ▸ subsetTreeWeight_le_of_mem ⟨hFX_ind.1, hFX_ind.2.1⟩
  have hsub_untop_le :
      (subsetTreeWeight Ψ w (X.1 : Set V)).untop
        (subsetTreeWeight_ne_top_of_splittingDigraph_adj hXY_Ψ) ≤
      outWeight F w (X.1 : Set V) - w x y := by
    rw [← WithTop.coe_le_coe, WithTop.coe_untop]
    exact hsub_le
  refine ⟨?_, ?_⟩
  · rw [hsw_F, hsw_Ψ]; linarith
  · rw [hsw_F, hsw_Ψ, Subdigraph.isMinSubsetTree_iff, hFX_wt]
    have htree_part :
        ((Subdigraph.ofDigraph F hmin.1.1).induce (X.1 : Set V)).IsSubsetTree (X.1 : Set V) :=
      ⟨hFX_ind.1, hFX_ind.2.1⟩
    simp only [htree_part, true_and]
    constructor
    · intro heq
      rw [← WithTop.coe_untop (subsetTreeWeight Ψ w (X.1 : Set V))
        (subsetTreeWeight_ne_top_of_splittingDigraph_adj hXY_Ψ), WithTop.coe_inj]
      linarith
    · intro hwt_eq
      have hu :
          (subsetTreeWeight Ψ w (X.1 : Set V)).untop
            (subsetTreeWeight_ne_top_of_splittingDigraph_adj hXY_Ψ) =
          outWeight F w (X.1 : Set V) - w x y := by
        rw [← WithTop.coe_inj, WithTop.coe_untop, hwt_eq]
      linarith

end MinimalPrincipals

section MinimumAmongDivisibles

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set `F^{*k}(Ψ, P)` of `k`-component spanning entering forests of `Ψ` that are
tree-divisible by `P` (§2.5 line 682). -/
@[expose] def divisibleKEnteringForests (Ψ : Digraph V)
    (P : Finpartition (Finset.univ : Finset V)) (k : ℕ) : Set (Digraph V) :=
  {F ∈ kEnteringForests Ψ k | IsDivisibleEnteringForest F P}

/-- The set `tilde F^{*k}(Ψ, P)` of minimum-weight `P`-divisible `k`-component spanning entering
forests of `Ψ` (§2.5 lines 682–685). -/
@[expose] def minDivisibleKEnteringForests (Ψ : Digraph V) (w : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) (k : ℕ) : Set (Digraph V) :=
  {F ∈ divisibleKEnteringForests Ψ P k |
    ∀ G ∈ divisibleKEnteringForests Ψ P k, totalWeight F w ≤ totalWeight G w}

@[simp, grind =]
theorem mem_divisibleKEnteringForests_iff {Ψ : Digraph V}
    {P : Finpartition (Finset.univ : Finset V)} {k : ℕ} {F : Digraph V} :
    F ∈ divisibleKEnteringForests Ψ P k ↔
      F ∈ kEnteringForests Ψ k ∧ IsDivisibleEnteringForest F P := .rfl

@[simp, grind =]
theorem mem_minDivisibleKEnteringForests_iff_def {Ψ : Digraph V} {w : V → V → ℝ}
    {P : Finpartition (Finset.univ : Finset V)} {k : ℕ} {F : Digraph V} :
    F ∈ minDivisibleKEnteringForests Ψ w P k ↔
      F ∈ divisibleKEnteringForests Ψ P k ∧
        ∀ G ∈ divisibleKEnteringForests Ψ P k, totalWeight F w ≤ totalWeight G w := .rfl

/-- Helper: for any `F' ∈ F^k(Ψ|ℵ)` and any minimal principal `F` of `F'`, the total weight of `F'`
in `Ψ|ℵ` satisfies `Υ^{F'} = Υ^F - ∑_{Y ∈ P.parts} λ^•_Y` (`Eq. yps` in §2.5 line 702). -/
theorem minimalPrincipal_totalWeight_eq {Ψ : Digraph V} (w : V → V → ℝ)
    {P : Finpartition (Finset.univ : Finset V)} (hdivΨ : IsTreeDivisibleBy Ψ P) {k : ℕ}
    {F' : Digraph P.parts} (hF' : F' ∈ kEnteringForests (splittingDigraph Ψ P) k)
    {F : Digraph V} (hmin : IsMinimalPrincipal Ψ w P F' F) :
    totalWeight F' (splittingWeight Ψ w P) =
      totalWeight F w -
        ∑ Y : P.parts,
          (subsetTreeWeight Ψ w (Y.1 : Set V)).untop
            (subsetTreeWeight_ne_top_of_isTreeDivisibleBy hdivΨ Y) := by
  classical
  have hth1 := (isMinimalPrincipal_iff w hF' hmin.1).mp hmin
  have hF'_sum : totalWeight F' (splittingWeight Ψ w P) =
      ∑ X : P.parts, outWeight F' (splittingWeight Ψ w P) {X} := by
    rw [totalWeight_def]
    have huniv :
        (Set.univ : Set P.parts) = ⋃ X ∈ (Finset.univ : Finset P.parts), ({X} : Set P.parts) := by
      ext X; simp
    rw [huniv,
      outWeight_biUnion F' (splittingWeight Ψ w P) Finset.univ (fun X ↦ ({X} : Set P.parts))]
    intro X _ Y _ hne
    exact Set.disjoint_singleton.mpr hne
  have hterm : ∀ X : P.parts,
      outWeight F' (splittingWeight Ψ w P) {X} =
        outWeight F w (X.1 : Set V) -
          (subsetTreeWeight Ψ w (X.1 : Set V)).untop
            (subsetTreeWeight_ne_top_of_isTreeDivisibleBy hdivΨ X) := by
    intro X
    by_cases hXsink : F'.IsSink X
    · have hout0 : outWeight F' (splittingWeight Ψ w P) {X} = 0 := by
        simp only [outWeight_def]
        have hemp :
            (@Finset.filter (P.parts × P.parts)
              (fun p : P.parts × P.parts ↦ p.1 ∈ ({X} : Set P.parts) ∧ F'.Adj p.1 p.2)
              (Classical.decPred _) Finset.univ) = ∅ := by
          ext ⟨A, B⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff,
            Finset.notMem_empty, iff_false, not_and]
          rintro rfl hAB
          exact hXsink B hAB
        rw [hemp, Finset.sum_empty]
      have hwt_eq : outWeight F w (X.1 : Set V) =
          (subsetTreeWeight Ψ w (X.1 : Set V)).untop
            (subsetTreeWeight_ne_top_of_isTreeDivisibleBy hdivΨ X) := by
        rw [← WithTop.coe_inj, WithTop.coe_untop, hth1.1 X hXsink]
      rw [hout0, hwt_eq, sub_self]
    · have hXsink' := hXsink
      rw [isSink_iff] at hXsink'; push Not at hXsink'
      obtain ⟨Y, hXY⟩ := hXsink'
      have hsing :
          (@Finset.filter (P.parts × P.parts)
            (fun p : P.parts × P.parts ↦ p.1 ∈ ({X} : Set P.parts) ∧ F'.Adj p.1 p.2)
            (Classical.decPred _) Finset.univ) = {(X, Y)} := by
        ext ⟨A, B⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_singleton_iff,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨rfl, hAB⟩
          exact ⟨rfl, hF'.2.1.eq_of_adj_left hAB hXY⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨rfl, hXY⟩
      have hout1 : outWeight F' (splittingWeight Ψ w P) {X} = splittingWeight Ψ w P X Y := by
        simp only [outWeight_def, hsing, Finset.sum_singleton]
      have hXY_Ψ : (splittingDigraph Ψ P).Adj X Y := hF'.1 hXY
      have harc_untop :
          (partitionArcTreeWeight Ψ w (X.1 : Set V) (Y.1 : Set V)).untop
            (partitionArcTreeWeight_ne_top_of_splittingDigraph_adj hXY_Ψ) =
          outWeight F w (X.1 : Set V) := by
        rw [← WithTop.coe_inj, WithTop.coe_untop, hth1.2 X Y hXY]
      have hsw_eq : splittingWeight Ψ w P X Y =
          outWeight F w (X.1 : Set V) -
            (subsetTreeWeight Ψ w (X.1 : Set V)).untop
              (subsetTreeWeight_ne_top_of_isTreeDivisibleBy hdivΨ X) := by
        rw [splittingWeight_def]; split_ifs; rw [harc_untop]
      rw [hout1, hsw_eq]
  have hF_sum : totalWeight F w = ∑ X : P.parts, outWeight F w (X.1 : Set V) := by
    rw [← sum_outWeight_finpartition F w P]; symm
    refine Finset.sum_bij (fun X _ ↦ X.1) (fun X _ ↦ X.2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun X hX ↦ ⟨⟨X, hX⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hF'_sum]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, hF_sum]

/-- **Theorem 3** (§2.5 lines 689–723, `Eqs. yps, ypsg`): Let `F' ∈ F^k(Ψ|ℵ)` and let `F` be a
minimal principal of `F'`. Then `F ∈ tilde F^{*k}(Ψ, P)` if and only if
`F' ∈ tilde F^k(Ψ|ℵ)`. -/
theorem mem_minDivisibleKEnteringForests_iff {Ψ : Digraph V} (w : V → V → ℝ)
    {P : Finpartition (Finset.univ : Finset V)} (hdivΨ : IsTreeDivisibleBy Ψ P) {k : ℕ}
    {F' : Digraph P.parts} (hF' : F' ∈ kEnteringForests (splittingDigraph Ψ P) k)
    {F : Digraph V} (hmin : IsMinimalPrincipal Ψ w P F' F) :
    F ∈ minDivisibleKEnteringForests Ψ w P k ↔
      F' ∈ minKEnteringForests (splittingDigraph Ψ P) (splittingWeight Ψ w P) k := by
  let C : ℝ := ∑ Y : P.parts,
    (subsetTreeWeight Ψ w (Y.1 : Set V)).untop
      (subsetTreeWeight_ne_top_of_isTreeDivisibleBy hdivΨ Y)
  have hF_div_k : F ∈ divisibleKEnteringForests Ψ P k :=
    ⟨hmin.1.mem_kEnteringForests hF', hmin.1.2.1⟩
  have hF'_wt : totalWeight F' (splittingWeight Ψ w P) = totalWeight F w - C :=
    minimalPrincipal_totalWeight_eq w hdivΨ hF' hmin
  rw [mem_minDivisibleKEnteringForests_iff_def, mem_minKEnteringForests_iff_forall_le hF']
  simp only [hF_div_k, true_and]
  constructor
  · intro hFmin G' hG'
    obtain ⟨G, _, hGmin⟩ := exists_minimalPrincipal w hdivΨ hG'
    have hG'_wt : totalWeight G' (splittingWeight Ψ w P) = totalWeight G w - C :=
      minimalPrincipal_totalWeight_eq w hdivΨ hG' hGmin
    have hFG : totalWeight F w ≤ totalWeight G w :=
      hFmin G ⟨hGmin.1.mem_kEnteringForests hG', hGmin.1.2.1⟩
    linarith
  · intro hF'min G ⟨hGk, hGdiv⟩
    obtain ⟨G', ⟨hG'k, hG'prin⟩, _⟩ := existsUnique_representative hGk hGdiv
    obtain ⟨G_min, _, hG_min⟩ := exists_minimalPrincipal w hdivΨ hG'k
    have hG'_wt : totalWeight G' (splittingWeight Ψ w P) = totalWeight G_min w - C :=
      minimalPrincipal_totalWeight_eq w hdivΨ hG'k hG_min
    have hG_le : totalWeight G_min w ≤ totalWeight G w := hG_min.2 G ⟨hGk.1, hG'prin⟩
    have hF'G' : totalWeight F' (splittingWeight Ψ w P) ≤ totalWeight G' (splittingWeight Ψ w P) :=
      hF'min G' hG'k
    linarith

end MinimumAmongDivisibles

section LightweightDigraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The lightweight digraph `hat Ψ` obtained from `Ψ` by retaining only arcs belonging to minimal
subset trees `tilde T^•_X` (`X ∈ P.parts`) or minimal partition-arc trees `tilde T_{XY}`
(`X, Y ∈ P.parts`) (§2.6 line 857). -/
@[expose] def lightweightDigraph (Ψ : Digraph V) (w : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) : Digraph V where
  Adj u v :=
    (∃ X ∈ P.parts, ∃ T : Subdigraph Ψ, T.IsMinSubsetTree w (X : Set V) ∧ T.Adj u v) ∨
    (∃ X ∈ P.parts, ∃ Y ∈ P.parts, ∃ T : Subdigraph Ψ,
      T.IsMinPartitionArcTree w (X : Set V) (Y : Set V) ∧ T.Adj u v)

theorem lightweightDigraph_le (Ψ : Digraph V) (w : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) :
    lightweightDigraph Ψ w P ≤ Ψ := by
  rintro u v (⟨_, _, T, _, huv⟩ | ⟨_, _, _, _, T, _, huv⟩)
  exacts [T.adj_sub huv, T.adj_sub huv]

/-- Lifting a `Subdigraph (lightweightDigraph Ψ w P)` to `Subdigraph Ψ`. -/
@[expose] def Subdigraph.liftLightweight {Ψ : Digraph V} {w : V → V → ℝ}
    {P : Finpartition (Finset.univ : Finset V)} (T : Subdigraph (lightweightDigraph Ψ w P)) :
    Subdigraph Ψ :=
  T.mapOfLE (lightweightDigraph_le Ψ w P)

@[simp]
theorem Subdigraph.liftLightweight_verts {Ψ : Digraph V} {w : V → V → ℝ}
    {P : Finpartition (Finset.univ : Finset V)} (T : Subdigraph (lightweightDigraph Ψ w P)) :
    T.liftLightweight.verts = T.verts := rfl

@[simp]
theorem Subdigraph.liftLightweight_adj {Ψ : Digraph V} {w : V → V → ℝ}
    {P : Finpartition (Finset.univ : Finset V)} (T : Subdigraph (lightweightDigraph Ψ w P))
    (u v : V) :
    T.liftLightweight.Adj u v ↔ T.Adj u v := by rfl

theorem Subdigraph.liftLightweight_totalWeight {Ψ : Digraph V} (w : V → V → ℝ)
    {P : Finpartition (Finset.univ : Finset V)} (T : Subdigraph (lightweightDigraph Ψ w P)) :
    T.liftLightweight.totalWeight w = T.totalWeight w := rfl

/-- Projecting a `Subdigraph Ψ` whose arcs all lie in `lightweightDigraph Ψ w P` to
`Subdigraph (lightweightDigraph Ψ w P)`. -/
@[expose] def Subdigraph.toLightweight {Ψ : Digraph V} {w : V → V → ℝ}
    {P : Finpartition (Finset.univ : Finset V)} (T : Subdigraph Ψ)
    (hT : ∀ u v, T.Adj u v → (lightweightDigraph Ψ w P).Adj u v) :
    Subdigraph (lightweightDigraph Ψ w P) where
  verts := T.verts
  arcs := T.arcs
  adj_sub' h := hT _ _ h
  fst_mem' h := T.fst_mem' h
  snd_mem' h := T.snd_mem' h

/-- `hat Ψ` and `Ψ` have identical `subsetTreeWeight` on every `X ∈ P.parts`. -/
theorem subsetTreeWeight_lightweightDigraph (Ψ : Digraph V) (w : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) {X : Finset V} (hXP : X ∈ P.parts) :
    subsetTreeWeight (lightweightDigraph Ψ w P) w (X : Set V) =
      subsetTreeWeight Ψ w (X : Set V) := by
  apply le_antisymm
  · by_cases hne : ∃ T : Subdigraph Ψ, T.IsSubsetTree (X : Set V)
    · obtain ⟨Tmin, hTmin⟩ := exists_isSubsetTree_totalWeight_eq (w := w) hne
      let T' : Subdigraph (lightweightDigraph Ψ w P) :=
        Tmin.toLightweight fun u v huv ↦ Or.inl ⟨X, hXP, Tmin, ⟨hTmin.1, hTmin.2⟩, huv⟩
      calc subsetTreeWeight (lightweightDigraph Ψ w P) w (X : Set V)
          ≤ (T'.totalWeight w : WithTop ℝ) := subsetTreeWeight_le_of_mem hTmin.1
        _ = (Tmin.totalWeight w : WithTop ℝ) := rfl
        _ = subsetTreeWeight Ψ w (X : Set V) := hTmin.2
    · have htop : subsetTreeWeight Ψ w (X : Set V) = ⊤ :=
        subsetTreeWeight_eq_top_iff.mpr fun T hT ↦ hne ⟨T, hT⟩
      rw [htop]
      exact le_top
  · exact subsetTreeWeight_le_of_le (lightweightDigraph_le Ψ w P) w (X : Set V)

/-- `hat Ψ` and `Ψ` have identical `partitionArcTreeWeight` on every pair `X, Y ∈ P.parts`. -/
theorem partitionArcTreeWeight_lightweightDigraph (Ψ : Digraph V) (w : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) {X Y : Finset V}
    (hXP : X ∈ P.parts) (hYP : Y ∈ P.parts) :
    partitionArcTreeWeight (lightweightDigraph Ψ w P) w (X : Set V) (Y : Set V) =
      partitionArcTreeWeight Ψ w (X : Set V) (Y : Set V) := by
  apply le_antisymm
  · by_cases hne : ∃ T : Subdigraph Ψ, T.IsPartitionArcTree (X : Set V) (Y : Set V)
    · obtain ⟨Tmin, hTmin⟩ := exists_isPartitionArcTree_totalWeight_eq (w := w) hne
      let T' : Subdigraph (lightweightDigraph Ψ w P) :=
        Tmin.toLightweight fun u v huv ↦ Or.inr ⟨X, hXP, Y, hYP, Tmin, ⟨hTmin.1, hTmin.2⟩, huv⟩
      calc partitionArcTreeWeight (lightweightDigraph Ψ w P) w (X : Set V) (Y : Set V)
          ≤ (T'.totalWeight w : WithTop ℝ) := partitionArcTreeWeight_le_of_mem hTmin.1
        _ = (Tmin.totalWeight w : WithTop ℝ) := rfl
        _ = partitionArcTreeWeight Ψ w (X : Set V) (Y : Set V) := hTmin.2
    · have htop : partitionArcTreeWeight Ψ w (X : Set V) (Y : Set V) = ⊤ :=
        partitionArcTreeWeight_eq_top_iff.mpr fun T hT ↦ hne ⟨T, hT⟩
      rw [htop]
      exact le_top
  · exact partitionArcTreeWeight_le_of_le (lightweightDigraph_le Ψ w P) w (X : Set V) (Y : Set V)

/-- Removing irrelevant arcs preserves tree-divisibility: `hat Ψ` is tree-divisible by `P` iff `Ψ`
is (§2.6 line 858). -/
theorem isTreeDivisibleBy_lightweightDigraph_iff (Ψ : Digraph V) (w : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) :
    IsTreeDivisibleBy (lightweightDigraph Ψ w P) P ↔ IsTreeDivisibleBy Ψ P := by
  constructor
  · intro h X hXP
    obtain ⟨T, hT⟩ := h X hXP
    exact ⟨T.liftLightweight, hT⟩
  · intro h X hXP
    obtain ⟨T₀, hT₀⟩ := h X hXP
    obtain ⟨Tmin, hTmin⟩ := exists_isSubsetTree_totalWeight_eq ⟨T₀, hT₀⟩
    exact ⟨Tmin.toLightweight fun u v huv ↦ Or.inl ⟨X, hXP, Tmin, ⟨hTmin.1, hTmin.2⟩, huv⟩, hTmin.1⟩

/-- **Lightweight splitting equality** (§2.6 line 858): `hat Ψ | ℵ = Ψ | ℵ` as weighted
digraphs. -/
theorem splittingDigraph_lightweightDigraph (Ψ : Digraph V) (w : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) :
    splittingDigraph (lightweightDigraph Ψ w P) P = splittingDigraph Ψ P := by
  ext X Y
  simp only [splittingDigraph_adj]
  constructor
  · rintro ⟨hne, T, hT⟩
    exact ⟨hne, T.liftLightweight, hT⟩
  · rintro ⟨hne, T₀, hT₀⟩
    obtain ⟨Tmin, hTmin⟩ := exists_isPartitionArcTree_totalWeight_eq ⟨T₀, hT₀⟩
    exact ⟨hne, Tmin.toLightweight fun u v huv ↦
      Or.inr ⟨X.1, X.2, Y.1, Y.2, Tmin, ⟨hTmin.1, hTmin.2⟩, huv⟩, hTmin.1⟩

theorem splittingWeight_lightweightDigraph (Ψ : Digraph V) (w : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) :
    splittingWeight (lightweightDigraph Ψ w P) w P = splittingWeight Ψ w P := by
  ext X Y
  by_cases hadj : (splittingDigraph Ψ P).Adj X Y
  · have hadj' : (splittingDigraph (lightweightDigraph Ψ w P) P).Adj X Y := by
      rwa [splittingDigraph_lightweightDigraph]
    have h1 := coe_splittingWeight_add_subsetTreeWeight (Ψ := lightweightDigraph Ψ w P) w hadj'
    have h2 := coe_splittingWeight_add_subsetTreeWeight (Ψ := Ψ) w hadj
    rw [partitionArcTreeWeight_lightweightDigraph Ψ w P X.2 Y.2,
      subsetTreeWeight_lightweightDigraph Ψ w P X.2] at h1
    rw [← h2] at h1
    have hfin := subsetTreeWeight_ne_top_of_splittingDigraph_adj (w := w) hadj
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hfin
    rw [← hr, ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj] at h1
    linarith
  · have hadj' : ¬ (splittingDigraph (lightweightDigraph Ψ w P) P).Adj X Y := by
      rwa [splittingDigraph_lightweightDigraph]
    rw [splittingWeight_of_not_adj w hadj', splittingWeight_of_not_adj w hadj]

/-- Minimal principals in `hat Ψ` and `Ψ` coincide (§2.6 lines 858–863). -/
theorem isMinimalPrincipal_lightweightDigraph_iff (Ψ : Digraph V) (w : V → V → ℝ)
    (P : Finpartition (Finset.univ : Finset V)) {k : ℕ}
    {F' : Digraph P.parts} (hF' : F' ∈ kEnteringForests (splittingDigraph Ψ P) k)
    {F : Digraph V} :
    IsMinimalPrincipal (lightweightDigraph Ψ w P) w P F' F ↔ IsMinimalPrincipal Ψ w P F' F := by
  have hF'_hat : F' ∈ kEnteringForests (splittingDigraph (lightweightDigraph Ψ w P) P) k := by
    rw [splittingDigraph_lightweightDigraph]; exact hF'
  have hmem_hat : ∀ {G : Digraph V}, IsPrincipal Ψ P F' G →
      (∀ Z : P.parts, F'.IsSink Z →
        (outWeight G w (Z.1 : Set V) : WithTop ℝ) = subsetTreeWeight Ψ w (Z.1 : Set V)) →
      (∀ X Y : P.parts, F'.Adj X Y →
        (outWeight G w (X.1 : Set V) : WithTop ℝ) =
          partitionArcTreeWeight Ψ w (X.1 : Set V) (Y.1 : Set V)) →
      G ≤ lightweightDigraph Ψ w P := by
    intro G hGprin hGsink hGarc u v huv
    obtain ⟨X, hXP, huX⟩ := P.exists_mem (Finset.mem_univ u)
    let Xp : P.parts := ⟨X, hXP⟩
    by_cases hXsink : F'.IsSink Xp
    · have hvX : v ∈ X := by
        by_contra hvX
        obtain ⟨Y, hYP, hvY⟩ := P.exists_mem (Finset.mem_univ v)
        have hXY : Xp ≠ ⟨Y, hYP⟩ := by
          intro heq
          have hYX : Y = X := (congrArg Subtype.val heq).symm
          exact hvX (hYX ▸ hvY)
        have hadj : F'.Adj Xp ⟨Y, hYP⟩ := by
          rw [hGprin.2.2, hGprin.2.1.splittingDigraph_adj_iff]
          exact ⟨hXY, u, huX, v, hvY, huv⟩
        exact hXsink ⟨Y, hYP⟩ hadj
      let T : Subdigraph Ψ := (Subdigraph.ofDigraph G hGprin.1).induce (X : Set V)
      have hTsub : T.IsSubsetTree (X : Set V) := hGprin.2.1.induce_isSubsetTree_of_le hGprin.1 Xp
      have hTwt := hGprin.2.1.induce_totalWeight_eq_of_isSink w hGprin.1 hGprin.2.2 hXsink
      exact Or.inl ⟨X, hXP, T, ⟨hTsub, hTwt.symm ▸ hGsink Xp hXsink⟩, huv, huX, hvX⟩
    · have hXsink' := hXsink
      rw [isSink_iff] at hXsink'; push Not at hXsink'
      obtain ⟨Y, hXY⟩ := hXsink'
      let T : Subdigraph Ψ := (Subdigraph.ofDigraph G hGprin.1).outRestrict (X : Set V)
      have hTarc := hGprin.2.1.outRestrict_isPartitionArcTree_of_adj hGprin.1 hGprin.2.2 hXY
      have hTwt := outRestrict_totalWeight_eq w hGprin.1 (X : Set V)
      exact Or.inr ⟨X, hXP, Y.1, Y.2, T, ⟨hTarc, hTwt.symm ▸ hGarc Xp Y hXY⟩, huv, huX⟩
  constructor
  · intro hmin_hat
    have hth1_hat := (isMinimalPrincipal_iff w hF'_hat hmin_hat.1).mp hmin_hat
    have hFprin : IsPrincipal Ψ P F' F :=
      ⟨hmin_hat.1.1.trans (lightweightDigraph_le Ψ w P), hmin_hat.1.2⟩
    rw [isMinimalPrincipal_iff w hF' hFprin]
    refine ⟨fun Z hZ ↦ ?_, fun X Y hXY ↦ ?_⟩
    · rw [← subsetTreeWeight_lightweightDigraph Ψ w P Z.2]; exact hth1_hat.1 Z hZ
    · rw [← partitionArcTreeWeight_lightweightDigraph Ψ w P X.2 Y.2]; exact hth1_hat.2 X Y hXY
  · intro hmin
    have hth1 := (isMinimalPrincipal_iff w hF' hmin.1).mp hmin
    have hFprin_hat : IsPrincipal (lightweightDigraph Ψ w P) P F' F :=
      ⟨hmem_hat hmin.1 hth1.1 hth1.2, hmin.1.2⟩
    rw [isMinimalPrincipal_iff w hF'_hat hFprin_hat]
    refine ⟨fun Z hZ ↦ ?_, fun X Y hXY ↦ ?_⟩
    · rw [subsetTreeWeight_lightweightDigraph Ψ w P Z.2]; exact hth1.1 Z hZ
    · rw [partitionArcTreeWeight_lightweightDigraph Ψ w P X.2 Y.2]; exact hth1.2 X Y hXY

/-- Minimum-weight divisible `k`-forests in `hat Ψ` and `Ψ` coincide:
`tilde F^{*k}(hat Ψ, P) = tilde F^{*k}(Ψ, P)` (§2.6 lines 860–863). -/
theorem mem_minDivisibleKEnteringForests_lightweightDigraph_iff (Ψ : Digraph V) (w : V → V → ℝ)
    {P : Finpartition (Finset.univ : Finset V)} (hdivΨ : IsTreeDivisibleBy Ψ P) {k : ℕ}
    {F : Digraph V} :
    F ∈ minDivisibleKEnteringForests (lightweightDigraph Ψ w P) w P k ↔
      F ∈ minDivisibleKEnteringForests Ψ w P k := by
  have hdiv_hat : IsTreeDivisibleBy (lightweightDigraph Ψ w P) P :=
    (isTreeDivisibleBy_lightweightDigraph_iff Ψ w P).mpr hdivΨ
  have hsub_le : ∀ G : Digraph V,
      G ∈ divisibleKEnteringForests (lightweightDigraph Ψ w P) P k →
      G ∈ divisibleKEnteringForests Ψ P k := fun G ⟨⟨hGle, hGf, hGk⟩, hGdiv⟩ ↦
    ⟨⟨hGle.trans (lightweightDigraph_le Ψ w P), hGf, hGk⟩, hGdiv⟩
  constructor
  · intro hF_hat
    have hFk_div : F ∈ divisibleKEnteringForests Ψ P k := hsub_le F hF_hat.1
    refine ⟨hFk_div, fun G hGk_div ↦ ?_⟩
    obtain ⟨F', ⟨hF'k, hF'prin⟩, _⟩ := existsUnique_representative hFk_div.1 hFk_div.2
    have hF'_hat_k : F' ∈ kEnteringForests (splittingDigraph (lightweightDigraph Ψ w P) P) k := by
      rw [splittingDigraph_lightweightDigraph]; exact hF'k
    obtain ⟨F_min, _, hF_min_hat⟩ := exists_minimalPrincipal w hdiv_hat hF'_hat_k
    have hF_min := (isMinimalPrincipal_lightweightDigraph_iff Ψ w P hF'k).mp hF_min_hat
    have hF_min_le : totalWeight F_min w ≤ totalWeight F w := hF_min.2 F ⟨hFk_div.1.1, hF'prin⟩
    have hF_le_min : totalWeight F w ≤ totalWeight F_min w :=
      hF_hat.2 F_min ⟨hF_min_hat.1.mem_kEnteringForests hF'_hat_k, hF_min_hat.1.2.1⟩
    have hF_is_min : IsMinimalPrincipal Ψ w P F' F :=
      ⟨⟨hFk_div.1.1, hF'prin⟩, fun H hH ↦ le_trans hF_le_min (hF_min.2 H hH)⟩
    have hF'_min : F' ∈ minKEnteringForests (splittingDigraph Ψ P) (splittingWeight Ψ w P) k :=
      (mem_minDivisibleKEnteringForests_iff w hdivΨ hF'k hF_is_min).mp ⟨hFk_div, by
        intro H hH
        obtain ⟨H', ⟨hH'k, hH'prin⟩, _⟩ := existsUnique_representative hH.1 hH.2
        have hH'_hat_k :
            H' ∈ kEnteringForests (splittingDigraph (lightweightDigraph Ψ w P) P) k := by
          rw [splittingDigraph_lightweightDigraph]; exact hH'k
        obtain ⟨H_min, _, hH_min_hat⟩ := exists_minimalPrincipal w hdiv_hat hH'_hat_k
        have hH_min := (isMinimalPrincipal_lightweightDigraph_iff Ψ w P hH'k).mp hH_min_hat
        have hH_min_le : totalWeight H_min w ≤ totalWeight H w := hH_min.2 H ⟨hH.1.1, hH'prin⟩
        have hF_le_Hmin : totalWeight F w ≤ totalWeight H_min w :=
          hF_hat.2 H_min ⟨hH_min_hat.1.mem_kEnteringForests hH'_hat_k, hH_min_hat.1.2.1⟩
        exact le_trans hF_le_Hmin hH_min_le⟩
    exact ((mem_minDivisibleKEnteringForests_iff w hdivΨ hF'k hF_is_min).mpr hF'_min).2 G hGk_div
  · intro hF
    obtain ⟨F', ⟨hF'k, hF'prin⟩, _⟩ := existsUnique_representative hF.1.1 hF.1.2
    have hF_is_min : IsMinimalPrincipal Ψ w P F' F :=
      ⟨⟨hF.1.1.1, hF'prin⟩, fun H hH ↦ hF.2 H ⟨hH.mem_kEnteringForests hF'k, hH.2.1⟩⟩
    have hF_min_hat := (isMinimalPrincipal_lightweightDigraph_iff Ψ w P hF'k).mpr hF_is_min
    exact ⟨⟨⟨hF_min_hat.1.1, hF.1.1.2.1, hF.1.1.2.2⟩, hF.1.2⟩,
      fun G hG ↦ hF.2 G (hsub_le G hG)⟩

end LightweightDigraph

end Papers.arxiv_2507_11909

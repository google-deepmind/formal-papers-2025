module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily Buslov, "Algorithm for Constructing
   Related Spanning Directed Forests of Minimum Weight", arXiv:2502.05946 (v2),
   https://arxiv.org/abs/2502.05946v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05946.EnteringForest

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Chu–Liu–Edmonds Cycle-Contraction Algorithm and Complement-Contracted Out-Forest Minima

This module formalizes the Chu–Liu–Edmonds cycle-contraction algorithm for minimum-weight spanning
entering trees with a prescribed root and its complement-contraction reduction computing the
rootless subset minimum $\mu^\circ_{\mathcal{S}}$ and an attaining forest in
$\mathcal{F}^\circ_{\mathcal{S}}$ for Vasily Buslov's paper *Algorithm for Constructing Related
Spanning Directed Forests of Minimum Weight* (`arXiv:2502.05946v2`), proved in Lean with standard
axioms:

1. **Full-digraph rooted spanning entering trees**:
   `spanningTreesRootedAt W r`, order equivalence `univDigraphOrderIso` with
   `rootedTreesOn W Set.univ r`, and equality `spanningTreeMinRooted_eq_treeMinRooted_univ` between
   `spanningTreeMinRooted W w r` and `treeMinRooted W w Set.univ r`.
2. **Genuine Chu–Liu–Edmonds cycle-contraction algorithm**:
   `chuLiuEdmonds W w r` on arbitrary finite digraphs `W : Digraph β`, operating on `W.loopless` by
   selecting minimum-weight outgoing arcs at all non-root vertices, returning `some M` when the
   greedy functional subdigraph `M` is acyclic, and otherwise contracting a directed cycle `C` of
   `M` into the super-vertex `none` of `Option {x : β // x ∉ C}` with reduced outgoing arc costs
   $w'_{q, v} = w_{q, v} - w_{q, m(q)}$ from `C`, recursing on strictly fewer vertices, and
   restoring an optimal spanning entering tree by breaking `C` at the chosen exit vertex. Full
   specification theorems `chuLiuEdmonds_eq_none_iff`, `chuLiuEdmonds_eq_some_spec`, and
   `isSome_chuLiuEdmonds_iff` establish exact soundness and completeness.
3. **Complement contraction on $\mathcal{S} \cup \{*\}$ and computing $\mu^\circ_{\mathcal{S}}$**:
   `contractComplement V S` on `Option S`, `contractExitWeight` for
   $w_{q*} = \min_{p \in \overline{\mathcal{S}}} v_{qp}$, `contractWeight`, forest restoration
   `restoreOutForest`, the exact reduction identity
   `outForestMin_eq_treeMinRooted_contractComplement`, and the packaged subroutine
   `computeOutForestMin` with specification theorems `computeOutForestMin_eq_none_iff`,
   `isSome_computeOutForestMin_iff`, and `computeOutForestMin_eq_some_spec`.

## Main declarations

- `Papers.arxiv_2502_05946.spanningTreesRootedAt`,
  `Papers.arxiv_2502_05946.spanningTreeMinRooted`,
  `Papers.arxiv_2502_05946.spanningTreeMinRooted_eq_treeMinRooted_univ`
- `Papers.arxiv_2502_05946.chuLiuEdmonds`,
  `Papers.arxiv_2502_05946.chuLiuEdmonds_eq_none_iff`,
  `Papers.arxiv_2502_05946.chuLiuEdmonds_eq_some_spec`,
  `Papers.arxiv_2502_05946.isSome_chuLiuEdmonds_iff`
- `Papers.arxiv_2502_05946.contractComplement`,
  `Papers.arxiv_2502_05946.contractExitWeight`,
  `Papers.arxiv_2502_05946.contractWeight`,
  `Papers.arxiv_2502_05946.restoreOutForest`,
  `Papers.arxiv_2502_05946.restoreOutForest_mem_forestsNoRootIn`,
  `Papers.arxiv_2502_05946.outForestMin_eq_treeMinRooted_contractComplement`
- `Papers.arxiv_2502_05946.computeOutForestMin`,
  `Papers.arxiv_2502_05946.computeOutForestMin_eq_none_iff`,
  `Papers.arxiv_2502_05946.isSome_computeOutForestMin_iff`,
  `Papers.arxiv_2502_05946.computeOutForestMin_eq_some_spec`

## Source correspondence

- Section 3.3 (`Place of the Chu-Liu-Edmonds algorithm`, lines 440–457) and Section 6 (line 660):
  - Full-digraph entering spanning trees and Chu–Liu–Edmonds cycle contraction:
    `spanningTreesRootedAt`, `spanningTreeMinRooted`, `chuLiuEdmonds`,
    `chuLiuEdmonds_eq_none_iff`, `chuLiuEdmonds_eq_some_spec`, `isSome_chuLiuEdmonds_iff`.
  - Equation (8) (`\label{ficsd}`, lines 448–457): contracted digraph $W$ on
    $\mathcal{S} \cup \{*\}$, exit weights $w_{q*} = \min_{p \in \overline{\mathcal{S}}} v_{qp}$,
    forest restoration into $\mathcal{F}^\circ_{\mathcal{S}}$, and computation of
    $\mu^\circ_{\mathcal{S}}$: `contractComplement`, `contractExitWeight`, `contractWeight`,
    `restoreOutForest`, `restoreOutForest_mem_forestsNoRootIn`,
    `outForestMin_eq_treeMinRooted_contractComplement`, `computeOutForestMin`,
    `computeOutForestMin_eq_some_spec`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

open Finset Function Relation

namespace Papers.arxiv_2502_05946

/-! ### Section 1: Full-Digraph Rooted Spanning Entering Trees -/

section SpanningTreesRootedAt
variable {β : Type*}

private lemma isInTreeRootedAt_of_sink_reach {γ : Type*} {D : Digraph γ} {r : γ}
    (huniq : ∀ u v₁ v₂ : γ, D.Adj u v₁ → D.Adj u v₂ → v₁ = v₂)
    (hsink : D.IsSink r) (hreach : ∀ u : γ, ReflTransGen D.Adj u r) :
    IsInTreeRootedAt D r := by
  have hno_cyc : ∀ {u : γ}, ReflTransGen D.Adj u r → ¬ TransGen D.Adj u u := by
    intro u hur; induction hur using ReflTransGen.head_induction_on with
    | refl => intro hrr; obtain ⟨z, hrz, -⟩ := TransGen.head'_iff.mp hrr; exact hsink z hrz
    | @head a b hab _ ih =>
      intro haa; obtain ⟨b', hab', hb'a⟩ := TransGen.head'_iff.mp haa
      exact ih (TransGen.tail' (huniq a b' b hab' hab ▸ hb'a) hab)
  exact isInTreeRootedAt_iff.mpr ⟨isInForest_iff.mpr ⟨fun u ↦ hno_cyc (hreach u), huniq⟩, hreach⟩

/-- Spanning entering trees of `W` rooted at `r`. -/
def spanningTreesRootedAt (W : Digraph β) (r : β) : Set (Digraph β) :=
  {T | T ≤ W ∧ IsInTreeRootedAt T r}

/-- Definitional unfolding of `spanningTreesRootedAt`. -/
lemma spanningTreesRootedAt_def (W : Digraph β) (r : β) :
    spanningTreesRootedAt W r = {T | T ≤ W ∧ IsInTreeRootedAt T r} := rfl

/-- Membership characterization for `spanningTreesRootedAt`. -/
@[simp, grind =] theorem mem_spanningTreesRootedAt_iff {W T : Digraph β} {r : β} :
    T ∈ spanningTreesRootedAt W r ↔ T ≤ W ∧ IsInTreeRootedAt T r := .rfl

/-- Removing self-loops from `W` does not change `spanningTreesRootedAt W r`. -/
@[simp] theorem spanningTreesRootedAt_loopless (W : Digraph β) (r : β) :
    spanningTreesRootedAt W.loopless r = spanningTreesRootedAt W r := by
  ext T; simp only [mem_spanningTreesRootedAt_iff]
  refine ⟨fun ⟨hle, hT⟩ ↦ ⟨hle.trans W.loopless_le, hT⟩, fun ⟨hle, hT⟩ ↦ ⟨fun u v huv ↦ ?_, hT⟩⟩
  exact (Digraph.loopless_adj W u v).mpr ⟨hle huv, hT.isInForest.isLoopless.ne_of_adj huv⟩

/-- Order isomorphism between digraphs induced on `Set.univ` and digraphs on `β`. -/
def univDigraphOrderIso (β : Type*) : Digraph (Set.univ : Set β) ≃o Digraph β where
  toFun T := ⟨fun u v ↦ T.Adj ⟨u, trivial⟩ ⟨v, trivial⟩⟩
  invFun T := T.induce Set.univ
  left_inv T := by ext ⟨u, _⟩ ⟨v, _⟩; simp
  right_inv T := by ext u v; simp
  map_rel_iff' := ⟨fun h ⟨u, _⟩ ⟨v, _⟩ hadj ↦ h hadj, fun h u v hadj ↦ h hadj⟩

/-- Adjacency in `univDigraphOrderIso β T`. -/
@[simp, grind =] theorem univDigraphOrderIso_adj (T : Digraph (Set.univ : Set β)) (u v : β) :
    (univDigraphOrderIso β T).Adj u v ↔ T.Adj ⟨u, trivial⟩ ⟨v, trivial⟩ := by rfl

/-- Adjacency in `(univDigraphOrderIso β).symm T`. -/
@[simp, grind =] theorem univDigraphOrderIso_symm_adj (T : Digraph β) (a b : (Set.univ : Set β)) :
    ((univDigraphOrderIso β).symm T).Adj a b ↔ T.Adj a.1 b.1 := Digraph.induce_adj

private lemma isInTreeRootedAt_univDigraphOrderIso_iff {T : Digraph (Set.univ : Set β)} {r : β} :
    IsInTreeRootedAt (univDigraphOrderIso β T) r ↔ IsInTreeRootedAt T ⟨r, trivial⟩ := by
  have hlift : ∀ {x y : β}, ReflTransGen (univDigraphOrderIso β T).Adj x y →
      ReflTransGen T.Adj ⟨x, trivial⟩ ⟨y, trivial⟩ := by
    intro x y hxy; induction hxy with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail ((univDigraphOrderIso_adj T _ _).mp hadj)
  have hpush : ∀ {a b : (Set.univ : Set β)}, ReflTransGen T.Adj a b →
      ReflTransGen (univDigraphOrderIso β T).Adj a.1 b.1 := by
    intro a b hab; induction hab with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail ((univDigraphOrderIso_adj T _ _).mpr hadj)
  refine ⟨fun h ↦ isInTreeRootedAt_of_sink_reach
    (fun ⟨u, _⟩ ⟨v₁, _⟩ ⟨v₂, _⟩ h₁ h₂ ↦ Subtype.ext (h.isInForest.eq_of_adj_left h₁ h₂))
    (fun ⟨w, _⟩ h₁ ↦ h.isSink_root w h₁) (fun ⟨u, _⟩ ↦ hlift ((isInTreeRootedAt_iff.mp h).2 u)),
    fun h ↦ isInTreeRootedAt_of_sink_reach
      (fun _ _ _ h₁ h₂ ↦ congrArg Subtype.val (h.isInForest.eq_of_adj_left h₁ h₂))
      (fun w h₁ ↦ h.isSink_root ⟨w, trivial⟩ h₁)
      (fun u ↦ hpush ((isInTreeRootedAt_iff.mp h).2 ⟨u, trivial⟩))⟩

/-- `univDigraphOrderIso β` maps `rootedTreesOn W Set.univ r` bijectively onto
`spanningTreesRootedAt W r`. -/
theorem univDigraphOrderIso_mem_spanningTreesRootedAt_iff {W : Digraph β} {r : β}
    {T : Digraph (Set.univ : Set β)} :
    univDigraphOrderIso β T ∈ spanningTreesRootedAt W r ↔ T ∈ rootedTreesOn W Set.univ r := by
  rw [mem_spanningTreesRootedAt_iff, mem_rootedTreesOn_iff,
    isInTreeRootedAt_univDigraphOrderIso_iff]
  have hle : univDigraphOrderIso β T ≤ W ↔ T ≤ W.induce Set.univ :=
    ((univDigraphOrderIso β).le_symm_apply).symm
  simp only [hle, Set.mem_univ, exists_true_left]

/-- `(univDigraphOrderIso β).symm` maps `spanningTreesRootedAt W r` into
`rootedTreesOn W Set.univ r`. -/
theorem univDigraphOrderIso_symm_mem_rootedTreesOn_iff {W T : Digraph β} {r : β} :
    (univDigraphOrderIso β).symm T ∈ rootedTreesOn W Set.univ r ↔
      T ∈ spanningTreesRootedAt W r := by
  rw [← univDigraphOrderIso_mem_spanningTreesRootedAt_iff, OrderIso.apply_symm_apply]

/-- Image identity between `rootedTreesOn W Set.univ r` and `spanningTreesRootedAt W r`. -/
theorem image_univDigraphOrderIso_rootedTreesOn (W : Digraph β) (r : β) :
    univDigraphOrderIso β '' rootedTreesOn W Set.univ r = spanningTreesRootedAt W r := by
  ext T; simp only [Set.mem_image]
  exact ⟨by rintro ⟨T', hT', rfl⟩; exact univDigraphOrderIso_mem_spanningTreesRootedAt_iff.mpr hT',
    fun hT ↦ ⟨(univDigraphOrderIso β).symm T,
      univDigraphOrderIso_symm_mem_rootedTreesOn_iff.mpr hT,
      (univDigraphOrderIso β).apply_symm_apply T⟩⟩

/-- `spanningTreesRootedAt W r = ∅` iff `rootedTreesOn W Set.univ r = ∅`. -/
theorem spanningTreesRootedAt_eq_empty_iff_rootedTreesOn_univ {W : Digraph β} {r : β} :
    spanningTreesRootedAt W r = ∅ ↔ rootedTreesOn W Set.univ r = ∅ := by
  rw [← image_univDigraphOrderIso_rootedTreesOn, Set.image_eq_empty]

private lemma digraphWeight_univDigraphOrderIso [Finite β] (w : β → β → ℝ)
    (T : Digraph (Set.univ : Set β)) :
    digraphWeight w (univDigraphOrderIso β T) =
      digraphWeight (fun a b : (Set.univ : Set β) ↦ w a.1 b.1) T := by
  have hext : (univDigraphOrderIso β T).extBoundary Set.univ = ∅ := by ext x; simp
  have hind : (univDigraphOrderIso β T).induce Set.univ = T := by ext ⟨u, _⟩ ⟨v, _⟩; simp
  rw [← subsetWeight_univ, subsetWeight_eq_digraphWeight_induce w hext, hind]

/-- Minimum total weight among all `T ∈ spanningTreesRootedAt W r` (`⊤` when none exist). -/
noncomputable def spanningTreeMinRooted [Fintype β] (W : Digraph β) (w : β → β → ℝ) (r : β) :
    WithTop ℝ :=
  setInfWithTop (finite_set_digraph (spanningTreesRootedAt W r))
    fun T ↦ (digraphWeight w T : WithTop ℝ)

/-- Definitional unfolding of `spanningTreeMinRooted`. -/
lemma spanningTreeMinRooted_def [Fintype β] (W : Digraph β) (w : β → β → ℝ) (r : β) :
    spanningTreeMinRooted W w r =
      setInfWithTop (finite_set_digraph (spanningTreesRootedAt W r))
        fun T ↦ (digraphWeight w T : WithTop ℝ) := rfl

/-- Universal lower-bound characterization of `spanningTreeMinRooted`. -/
theorem le_spanningTreeMinRooted_iff [Fintype β] {W : Digraph β} {w : β → β → ℝ} {r : β}
    {c : WithTop ℝ} :
    c ≤ spanningTreeMinRooted W w r ↔
      ∀ T ∈ spanningTreesRootedAt W r, c ≤ (digraphWeight w T : WithTop ℝ) :=
  le_setInfWithTop_iff

/-- Every `T ∈ spanningTreesRootedAt W r` has weight at least `spanningTreeMinRooted W w r`. -/
theorem spanningTreeMinRooted_le_of_mem [Fintype β] {W T : Digraph β} (w : β → β → ℝ) {r : β}
    (hT : T ∈ spanningTreesRootedAt W r) :
    spanningTreeMinRooted W w r ≤ (digraphWeight w T : WithTop ℝ) :=
  setInfWithTop_le_of_mem _ _ hT

/-- `spanningTreeMinRooted W w r = ⊤` iff `spanningTreesRootedAt W r = ∅`. -/
theorem spanningTreeMinRooted_eq_top_iff [Fintype β] {W : Digraph β} {w : β → β → ℝ} {r : β} :
    spanningTreeMinRooted W w r = ⊤ ↔ spanningTreesRootedAt W r = ∅ :=
  setInfWithTop_coe_eq_top_iff

/-- `spanningTreeMinRooted W w r` coincides with `treeMinRooted W w Set.univ r`. -/
theorem spanningTreeMinRooted_eq_treeMinRooted_univ [Fintype β] (W : Digraph β) (w : β → β → ℝ)
    (r : β) : spanningTreeMinRooted W w r = treeMinRooted W w Set.univ r := by
  refine le_antisymm (le_treeMinRooted_iff.mpr fun T hT ↦ ?_)
    (le_spanningTreeMinRooted_iff.mpr fun T hT ↦ ?_)
  · rw [← digraphWeight_univDigraphOrderIso w T]
    exact spanningTreeMinRooted_le_of_mem w
      (univDigraphOrderIso_mem_spanningTreesRootedAt_iff.mpr hT)
  · have hmem := univDigraphOrderIso_symm_mem_rootedTreesOn_iff.mpr hT
    have hw := digraphWeight_univDigraphOrderIso w ((univDigraphOrderIso β).symm T)
    rw [OrderIso.apply_symm_apply] at hw
    exact hw ▸ treeMinRooted_le_of_mem w hmem

end SpanningTreesRootedAt

/-! ### Section 2: Chu–Liu–Edmonds Cycle-Contraction Algorithm -/

section ChuLiuEdmonds

private lemma classDite_pos {α : Sort*} {P : Prop} {t : P → α} {e : ¬ P → α} (h : P) :
    @dite α P (Classical.propDecidable P) t e = t h := by
  cases Classical.propDecidable P with
  | isFalse hn => exact (hn h).elim
  | isTrue _ => rfl

private lemma classDite_neg {α : Sort*} {P : Prop} {t : P → α} {e : ¬ P → α} (h : ¬ P) :
    @dite α P (Classical.propDecidable P) t e = e h := by
  cases Classical.propDecidable P with
  | isFalse _ => rfl
  | isTrue hp => exact (h hp).elim

private lemma classIte_pos {α : Sort*} {P : Prop} {t e : α} (h : P) :
    @ite α P (Classical.propDecidable P) t e = t := classDite_pos h

private lemma classIte_neg {α : Sort*} {P : Prop} {t e : α} (h : ¬ P) :
    @ite α P (Classical.propDecidable P) t e = e := classDite_neg h

private lemma subsetWeight_singleton_of_unique_adj {γ : Type*} [Finite γ] (w : γ → γ → ℝ)
    {G : Digraph γ} {x y : γ} (hxy : G.Adj x y) (huniq : ∀ z, G.Adj x z → z = y) :
    subsetWeight w G {x} = w x y := by
  have hsing : subsetArcFinset G {x} = {(x, y)} := by
    ext ⟨a, b⟩
    simp only [mem_subsetArcFinset_iff, Set.mem_singleton_iff, Finset.mem_singleton, Prod.mk.injEq]
    exact ⟨by rintro ⟨rfl, hab⟩; exact ⟨rfl, huniq b hab⟩, by rintro ⟨rfl, rfl⟩; exact ⟨rfl, hxy⟩⟩
  rw [subsetWeight_def, hsing, Finset.sum_singleton]

private lemma subsetWeight_eq_sum_subtype_of_fintype {γ : Type*} [Finite γ] (w : γ → γ → ℝ)
    (G : Digraph γ) (A : Set γ) [Fintype A] :
    subsetWeight w G A = ∑ u : A, subsetWeight w G {u.1} := by
  conv_lhs => rw [← (Set.toFinite A).coe_toFinset]
  rw [subsetWeight_coe_finset]
  exact (Finset.sum_bij (fun (u : A) _ ↦ u.1)
    (fun u _ ↦ (Set.toFinite A).mem_toFinset.mpr u.2) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, (Set.toFinite A).mem_toFinset.mp hx⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)).symm

private lemma digraphWeight_option {σ : Type*} [Fintype σ] (w' : Option σ → Option σ → ℝ)
    (G : Digraph (Option σ)) :
    digraphWeight w' G = subsetWeight w' G {none} + ∑ u : σ, subsetWeight w' G {some u} := by
  rw [← subsetWeight_univ, ← Finset.coe_univ, subsetWeight_coe_finset, Fintype.sum_option]

private lemma exists_min_on_nonempty {γ : Type*} [Finite γ] {A : Set γ} (hne : A.Nonempty)
    (f : γ → ℝ) : ∃ x ∈ A, ∀ y ∈ A, f x ≤ f y := by
  obtain ⟨x, hx, hmin⟩ :=
    exists_mem_eq_setInfWithTop_of_nonempty (Set.toFinite A) (fun y ↦ (f y : WithTop ℝ)) hne
  exact ⟨x, hx, fun y hy ↦ WithTop.coe_le_coe.mp
    (hmin ▸ setInfWithTop_le_of_mem (Set.toFinite A) (fun z ↦ (f z : WithTop ℝ)) hy)⟩

private def greedyOutDigraph {β : Type*} (r : β) (m : β → β) : Digraph β where
  Adj u v := u ≠ r ∧ v = m u

private lemma greedyOutDigraph_isSink_root {β : Type*} (r : β) (m : β → β) :
    (greedyOutDigraph r m).IsSink r := fun _ h ↦ h.1 rfl

private lemma greedyOutDigraph_outUnique {β : Type*} (r : β) (m : β → β) :
    ∀ u v₁ v₂ : β, (greedyOutDigraph r m).Adj u v₁ → (greedyOutDigraph r m).Adj u v₂ → v₁ = v₂ :=
  fun _ _ _ h₁ h₂ ↦ h₁.2.trans h₂.2.symm

private lemma acyclic_greedyOutDigraph_spec {β : Type*} [Fintype β] {W : Digraph β}
    {w : β → β → ℝ} {r : β} {m : β → β}
    (hm_adj : ∀ u : β, u ≠ r → W.loopless.Adj u (m u))
    (hm_min : ∀ u y : β, u ≠ r → W.loopless.Adj u y → w u (m u) ≤ w u y)
    (hacyc : (greedyOutDigraph r m).IsAcyclic) :
    let M := greedyOutDigraph r m
    M ∈ spanningTreesRootedAt W r ∧
      (digraphWeight w M : WithTop ℝ) = spanningTreeMinRooted W w r := by
  intro M
  have hMinF : IsInForest M := isInForest_iff.mpr ⟨hacyc, greedyOutDigraph_outUnique r m⟩
  have hMW₀ : M ≤ W.loopless := by rintro u v ⟨hu, rfl⟩; exact hm_adj u hu
  have hreach : ∀ u : β, ReflTransGen M.Adj u r := fun u ↦ by
    obtain ⟨q, ⟨hq, huq⟩, -⟩ := hMinF.existsUnique_root_reflTransGen u
    have hqr : q = r := by by_contra hne; exact mem_inRootSet_iff.mp hq (m q) ⟨hne, rfl⟩
    exact hqr ▸ huq
  have hM_mem : M ∈ spanningTreesRootedAt W r :=
    ⟨hMW₀.trans W.loopless_le, isInTreeRootedAt_iff.mpr ⟨hMinF, hreach⟩⟩
  refine ⟨hM_mem, le_antisymm (le_spanningTreeMinRooted_iff.mpr fun T hT ↦ ?_)
    (spanningTreeMinRooted_le_of_mem w hM_mem)⟩
  have hTW₀ : T ≤ W.loopless := (spanningTreesRootedAt_loopless W r ▸ hT).1
  rw [WithTop.coe_le_coe, ← subsetWeight_univ, ← subsetWeight_univ, ← Finset.coe_univ,
    subsetWeight_coe_finset, subsetWeight_coe_finset]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  by_cases hur : u = r
  · subst hur; rw [subsetWeight_singleton_of_isSink w (greedyOutDigraph_isSink_root u m),
      subsetWeight_singleton_of_isSink w hT.2.isSink_root]
  · rcases reflTransGen_iff_eq_or_transGen.mp ((isInTreeRootedAt_iff.mp hT.2).2 u) with rfl | htr
    · exact (hur (Eq.refl _)).elim
    · obtain ⟨y, huy, -⟩ := TransGen.head'_iff.mp htr
      rw [hMinF.subsetWeight_singleton_of_adj w (p := m u) ⟨hur, rfl⟩,
        hT.2.isInForest.subsetWeight_singleton_of_adj w huy]
      exact hm_min u y hur (hTW₀ huy)

private lemma cycleSet_properties {β : Type*} [Finite β] {r : β} {m : β → β}
    (hloop : (greedyOutDigraph r m).IsLoopless) {x₀ : β}
    (hx₀ : TransGen (greedyOutDigraph r m).Adj x₀ x₀) :
    let M := greedyOutDigraph r m
    let C : Set β := {x : β | ReflTransGen M.Adj x₀ x}
    x₀ ∈ C ∧ r ∉ C ∧ 2 ≤ C.ncard ∧
      (∀ x ∈ C, m x ∈ C ∧ x ≠ m x) ∧
      (∀ x ∈ C, ∀ y ∈ C, ReflTransGen M.Adj x y) := by
  intro M C
  have huniq := greedyOutDigraph_outUnique r m
  have hstep_cancel : ∀ {a b c : β}, M.Adj a b → ReflTransGen M.Adj a c →
      c = a ∨ ReflTransGen M.Adj b c := fun hab hac ↦ by
    rcases reflTransGen_iff_eq_or_transGen.mp hac with rfl | htr
    · exact .inl rfl
    · obtain ⟨b', hab', hb'c⟩ := TransGen.head'_iff.mp htr
      exact .inr (huniq _ b' _ hab' hab ▸ hb'c)
  have hto_x₀ : ∀ {x : β}, ReflTransGen M.Adj x₀ x → ReflTransGen M.Adj x x₀ := by
    intro x hx; induction hx with
    | refl => exact .refl
    | @tail b c _ hbc ih =>
      rcases hstep_cancel hbc ih with hbx₀ | hcx₀
      · have hxb : x₀ = b := hbx₀
        subst hxb; obtain ⟨b', hxb', hb'x⟩ := TransGen.head'_iff.mp hx₀
        exact huniq x₀ b' c hxb' hbc ▸ hb'x
      · exact hcx₀
  have hrNotC : r ∉ C := fun hrC ↦ by
    have hreq : x₀ = r := (greedyOutDigraph_isSink_root r m).eq_of_reflTransGen (hto_x₀ hrC)
    obtain ⟨z, hrz, -⟩ := TransGen.head'_iff.mp (hreq ▸ hx₀)
    exact greedyOutDigraph_isSink_root r m z hrz
  have hclosed : ∀ x ∈ C, m x ∈ C ∧ x ≠ m x := fun x hxC ↦
    let hadj : M.Adj x (m x) := ⟨fun h ↦ hrNotC (h ▸ hxC), rfl⟩
    ⟨hxC.tail hadj, hloop.ne_of_adj hadj⟩
  have hcard : 2 ≤ C.ncard := by
    obtain ⟨hmx₀, hne⟩ := hclosed x₀ .refl
    have hsub : ({x₀, m x₀} : Set β) ⊆ C := by rintro z (rfl | rfl); exacts [.refl, hmx₀]
    exact Set.ncard_pair hne ▸ Set.ncard_le_ncard hsub (Set.toFinite C)
  exact ⟨.refl, hrNotC, hcard, hclosed, fun x hx y hy ↦ (hto_x₀ hx).trans hy⟩

private lemma card_option_compl_lt {β : Type*} [Fintype β] {C : Set β}
    [Fintype {x : β // x ∉ C}] (hcard : 2 ≤ C.ncard) :
    Fintype.card (Option {x : β // x ∉ C}) < Fintype.card β := by
  have hsum : C.ncard + Cᶜ.ncard = Fintype.card β := by
    simpa [Nat.card_eq_fintype_card] using Set.ncard_add_ncard_compl C
  have hcompl : Fintype.card {x : β // x ∉ C} = Cᶜ.ncard := by
    rw [← Nat.card_eq_fintype_card]; exact Nat.card_coe_set_eq Cᶜ
  rw [Fintype.card_option, hcompl]; omega

private def contractCycleDigraph {β : Type*} (W₀ : Digraph β) (C : Set β) :
    Digraph (Option {x : β // x ∉ C}) where
  Adj a b := match a, b with
    | some u, some v => W₀.Adj u.1 v.1
    | some u, none => ∃ q ∈ C, W₀.Adj u.1 q
    | none, some v => ∃ q ∈ C, W₀.Adj q v.1
    | none, none => False

private abbrev inMinProp {β : Type*} (W₀ : Digraph β) (w : β → β → ℝ) (C : Set β) (x q : β) :
    Prop := q ∈ C ∧ W₀.Adj x q ∧ ∀ q' ∈ C, W₀.Adj x q' → w x q ≤ w x q'

private abbrev outMinProp {β : Type*} (W₀ : Digraph β) (w : β → β → ℝ) (m : β → β) (C : Set β)
    (y q : β) : Prop :=
  q ∈ C ∧ W₀.Adj q y ∧ ∀ q' ∈ C, W₀.Adj q' y → w q y - w q (m q) ≤ w q' y - w q' (m q')

private lemma exists_inMinProp {β : Type*} [Finite β] {W₀ : Digraph β} {w : β → β → ℝ}
    {C : Set β} {x : β} (h : ∃ q ∈ C, W₀.Adj x q) : ∃ q, inMinProp W₀ w C x q := by
  obtain ⟨q₀, hq₀C, hq₀adj⟩ := h
  obtain ⟨q, ⟨hqC, hqadj⟩, hmin⟩ :=
    exists_min_on_nonempty (A := {q : β | q ∈ C ∧ W₀.Adj x q}) ⟨q₀, hq₀C, hq₀adj⟩ (w x)
  exact ⟨q, hqC, hqadj, fun q' hq'C hq'adj ↦ hmin q' ⟨hq'C, hq'adj⟩⟩

private lemma exists_outMinProp {β : Type*} [Finite β] {W₀ : Digraph β} {w : β → β → ℝ}
    {m : β → β} {C : Set β} {y : β} (h : ∃ q ∈ C, W₀.Adj q y) :
    ∃ q, outMinProp W₀ w m C y q := by
  obtain ⟨q₀, hq₀C, hq₀adj⟩ := h
  obtain ⟨q, ⟨hqC, hqadj⟩, hmin⟩ :=
    exists_min_on_nonempty (A := {q : β | q ∈ C ∧ W₀.Adj q y}) ⟨q₀, hq₀C, hq₀adj⟩
      (fun q ↦ w q y - w q (m q))
  exact ⟨q, hqC, hqadj, fun q' hq'C hq'adj ↦ hmin q' ⟨hq'C, hq'adj⟩⟩

private noncomputable def contractCycleWeight {β : Type*} (W₀ : Digraph β)
    (w : β → β → ℝ) (m : β → β) (C : Set β) :
    Option {x : β // x ∉ C} → Option {x : β // x ∉ C} → ℝ
  | some u, some v => w u.1 v.1
  | some u, none =>
    @dite _ (∃ q, inMinProp W₀ w C u.1 q) (Classical.propDecidable _)
      (fun h ↦ w u.1 (Classical.choose h)) (fun _ ↦ 0)
  | none, some v =>
    @dite _ (∃ q, outMinProp W₀ w m C v.1 q) (Classical.propDecidable _)
      (fun h ↦ let q₀ := Classical.choose h; w q₀ v.1 - w q₀ (m q₀)) (fun _ ↦ 0)
  | none, none => 0

private noncomputable def expandContractedTree {β : Type*} (W₀ : Digraph β)
    (w : β → β → ℝ) (m : β → β) (C : Set β)
    (T' : Digraph (Option {x : β // x ∉ C})) : Digraph β where
  Adj x y :=
    @dite _ (x ∉ C) (Classical.propDecidable _)
      (fun hx ↦
        (∃ hy : y ∉ C, T'.Adj (some ⟨x, hx⟩) (some ⟨y, hy⟩)) ∨
          (T'.Adj (some ⟨x, hx⟩) none ∧
            ∃ hin : (∃ q, inMinProp W₀ w C x q), y = Classical.choose hin))
      (fun _ ↦
        @dite _ (∃ v : {z : β // z ∉ C}, T'.Adj none (some v) ∧ ∃ q, outMinProp W₀ w m C v.1 q)
          (Classical.propDecidable _)
          (fun hex ↦
            let v₀ := Classical.choose hex
            let q₀ := Classical.choose (Classical.choose_spec hex).2
            @ite _ (x = q₀) (Classical.propDecidable _) (y = v₀.1) (y = m x))
          (fun _ ↦ y = m x))

private lemma expandContractedTree_spec {β : Type*} [Finite β] {W : Digraph β}
    {w : β → β → ℝ} {r : β} {m : β → β} {C : Set β}
    (hrNotC : r ∉ C) (hm_adj : ∀ x ∈ C, W.loopless.Adj x (m x) ∧ m x ∈ C)
    (hC_reach : ∀ x ∈ C, ∀ y ∈ C, ReflTransGen (greedyOutDigraph r m).Adj x y)
    {T' : Digraph (Option {x : β // x ∉ C})}
    (hT' : T' ∈ spanningTreesRootedAt (contractCycleDigraph W.loopless C) (some ⟨r, hrNotC⟩)) :
    let T := expandContractedTree W.loopless w m C T'
    let M := greedyOutDigraph r m
    T ∈ spanningTreesRootedAt W r ∧
      digraphWeight w T =
        subsetWeight w M C + digraphWeight (contractCycleWeight W.loopless w m C) T' := by
  intro T M
  let _ : Fintype {x : β // x ∉ C} := Fintype.ofFinite {x : β // x ∉ C}
  let W₀ := W.loopless
  let r' : Option {x : β // x ∉ C} := some ⟨r, hrNotC⟩
  have hT'_le : T' ≤ contractCycleDigraph W₀ C := hT'.1
  have hT'_tree : IsInTreeRootedAt T' r' := hT'.2
  have hnone_reach : ReflTransGen T'.Adj none r' := (isInTreeRootedAt_iff.mp hT'_tree).2 none
  have hnone_out :
      ∃ v : {z : β // z ∉ C}, T'.Adj none (some v) ∧ ∃ q, outMinProp W₀ w m C v.1 q := by
    rcases reflTransGen_iff_eq_or_transGen.mp hnone_reach with h | htr
    · nomatch h
    · obtain ⟨b, hnb, -⟩ := TransGen.head'_iff.mp htr
      cases b with
      | none => exact (hT'_le hnb).elim
      | some v => exact ⟨v, hnb, exists_outMinProp (hT'_le hnb)⟩
  let v₀ : {z : β // z ∉ C} := Classical.choose hnone_out
  have hv₀_adj : T'.Adj none (some v₀) := (Classical.choose_spec hnone_out).1
  have hv₀_out : ∃ q, outMinProp W₀ w m C v₀.1 q := (Classical.choose_spec hnone_out).2
  let q₀ : β := Classical.choose hv₀_out
  have hq₀_spec : outMinProp W₀ w m C v₀.1 q₀ := Classical.choose_spec hv₀_out
  have hq₀C : q₀ ∈ C := hq₀_spec.1
  have hq₀_adj : W₀.Adj q₀ v₀.1 := hq₀_spec.2.1
  have hT_adj_inC : ∀ {x y : β}, x ∈ C →
      (T.Adj x y ↔ @ite _ (x = q₀) (Classical.propDecidable _) (y = v₀.1) (y = m x)) := by
    intro x y hxC
    change @dite _ (x ∉ C) (Classical.propDecidable _) _ _ ↔ _
    rw [classDite_neg (not_not.mpr hxC), classDite_pos hnone_out]
  have hT_adj_outC : ∀ (u : {z : β // z ∉ C}) (y : β),
      T.Adj u.1 y ↔
        (∃ hy : y ∉ C, T'.Adj (some u) (some ⟨y, hy⟩)) ∨
          (T'.Adj (some u) none ∧
            ∃ hin : (∃ q, inMinProp W₀ w C u.1 q), y = Classical.choose hin) := by
    rintro ⟨x, hx⟩ y
    change @dite _ (x ∉ C) (Classical.propDecidable _) _ _ ↔ _
    rw [classDite_pos hx]
  have hTW₀ : T ≤ W₀ := by
    intro x y hxy
    by_cases hx : x ∉ C
    · rcases (hT_adj_outC ⟨x, hx⟩ y).mp hxy with ⟨_, hadj⟩ | ⟨_, hin, rfl⟩
      · exact hT'_le hadj
      · exact (Classical.choose_spec hin).2.1
    · push Not at hx; rw [hT_adj_inC hx] at hxy
      by_cases hxq₀ : x = q₀
      · rw [classIte_pos hxq₀] at hxy; subst hxq₀ hxy; exact hq₀_adj
      · rw [classIte_neg hxq₀] at hxy; subst hxy; exact (hm_adj x hx).1
  have hT_uniq : ∀ x y₁ y₂ : β, T.Adj x y₁ → T.Adj x y₂ → y₁ = y₂ := by
    intro x y₁ y₂ h₁ h₂
    by_cases hx : x ∉ C
    · rcases (hT_adj_outC ⟨x, hx⟩ y₁).mp h₁ with ⟨_, ha₁⟩ | ⟨ha₁, _, rfl⟩ <;>
        rcases (hT_adj_outC ⟨x, hx⟩ y₂).mp h₂ with ⟨_, ha₂⟩ | ⟨ha₂, _, rfl⟩
      · exact congrArg (fun z : Option {z : β // z ∉ C} ↦ match z with | some v => v.1 | none => x)
          (hT'_tree.isInForest.eq_of_adj_left ha₁ ha₂)
      · exact absurd (hT'_tree.isInForest.eq_of_adj_left ha₁ ha₂) (Option.some_ne_none _)
      · exact absurd (hT'_tree.isInForest.eq_of_adj_left ha₂ ha₁) (Option.some_ne_none _)
      · rfl
    · push Not at hx; rw [hT_adj_inC hx] at h₁ h₂
      by_cases hxq₀ : x = q₀
      · rw [classIte_pos hxq₀] at h₁ h₂; exact h₁.trans h₂.symm
      · rw [classIte_neg hxq₀] at h₁ h₂; exact h₁.trans h₂.symm
  have hT_sink : T.IsSink r := fun y hy ↦ by
    rcases (hT_adj_outC ⟨r, hrNotC⟩ y).mp hy with ⟨hy', hadj⟩ | ⟨hadj, -⟩
    · exact hT'_tree.isSink_root (some ⟨y, hy'⟩) hadj
    · exact hT'_tree.isSink_root none hadj
  have hC_to_q₀ : ∀ q ∈ C, ReflTransGen T.Adj q q₀ := by
    have hwalk : ∀ {a : β}, ReflTransGen M.Adj a q₀ → a ∈ C → ReflTransGen T.Adj a q₀ := by
      intro a haq₀; induction haq₀ using ReflTransGen.head_induction_on with
      | refl => intro _; exact .refl
      | @head a b hab _ ih =>
        intro haC
        by_cases haq : a = q₀
        · exact haq ▸ .refl
        · have hTab : T.Adj a b := (hT_adj_inC haC).mpr (by rw [classIte_neg haq]; exact hab.2)
          exact ReflTransGen.head hTab (ih (hab.2 ▸ (hm_adj a haC).2))
    exact fun q hqC ↦ hwalk (hC_reach q hqC q₀ hq₀C) hqC
  have hTq₀_v₀ : T.Adj q₀ v₀.1 := (hT_adj_inC hq₀C).mpr (by rw [classIte_pos rfl])
  have hC_to_v₀ : ∀ q ∈ C, ReflTransGen T.Adj q v₀.1 :=
    fun q hqC ↦ (hC_to_q₀ q hqC).tail hTq₀_v₀
  have hreach_lift : ∀ z : Option {z : β // z ∉ C}, ReflTransGen T'.Adj z r' →
      match z with
      | none => ∀ q ∈ C, ReflTransGen T.Adj q r
      | some u => ReflTransGen T.Adj u.1 r := by
    intro z hzr'; induction hzr' using ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head a b hab _ ih =>
      rcases a with _ | u
      · have hb_eq : b = some v₀ := hT'_tree.isInForest.eq_of_adj_left hab hv₀_adj
        subst hb_eq
        exact fun q hqC ↦ (hC_to_v₀ q hqC).trans ih
      · rcases b with _ | v
        · have hin := exists_inMinProp (w := w) (hT'_le hab)
          let q_in := Classical.choose hin
          exact ReflTransGen.head ((hT_adj_outC u q_in).mpr (.inr ⟨hab, hin, rfl⟩))
            (ih q_in (Classical.choose_spec hin).1)
        · exact ReflTransGen.head ((hT_adj_outC u v.1).mpr (.inl ⟨v.2, hab⟩)) ih
  have hT_reach : ∀ x : β, ReflTransGen T.Adj x r := fun x ↦ by
    by_cases hx : x ∉ C
    · exact hreach_lift (some ⟨x, hx⟩) ((isInTreeRootedAt_iff.mp hT'_tree).2 (some ⟨x, hx⟩))
    · push Not at hx; exact hreach_lift none hnone_reach x hx
  have hT_tree : IsInTreeRootedAt T r := isInTreeRootedAt_of_sink_reach hT_uniq hT_sink hT_reach
  refine ⟨⟨hTW₀.trans W.loopless_le, hT_tree⟩, ?_⟩
  let w' := contractCycleWeight W₀ w m C
  have hw_compl : subsetWeight w T Cᶜ = ∑ u : {z : β // z ∉ C}, subsetWeight w' T' {some u} := by
    rw [subsetWeight_eq_sum_subtype_of_fintype w T Cᶜ]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hur : u = ⟨r, hrNotC⟩
    · subst hur; rw [subsetWeight_singleton_of_isSink w hT_sink,
        subsetWeight_singleton_of_isSink w' hT'_tree.isSink_root]
    · rcases reflTransGen_iff_eq_or_transGen.mp
        ((isInTreeRootedAt_iff.mp hT'_tree).2 (some u)) with heq | htr
      · exact (hur (Option.some.inj heq.symm)).elim
      · obtain ⟨b, hub, -⟩ := TransGen.head'_iff.mp htr
        rcases b with _ | v
        · have hin := exists_inMinProp (w := w) (hT'_le hub)
          let q_in := Classical.choose hin
          have hTuq : T.Adj u.1 q_in := (hT_adj_outC u q_in).mpr (.inr ⟨hub, hin, rfl⟩)
          rw [hT_tree.isInForest.subsetWeight_singleton_of_adj w hTuq,
            hT'_tree.isInForest.subsetWeight_singleton_of_adj w' hub]
          change w u.1 q_in = @dite _ _ (Classical.propDecidable _) _ _
          rw [classDite_pos hin]
        · have hTuv : T.Adj u.1 v.1 := (hT_adj_outC u v.1).mpr (.inl ⟨v.2, hub⟩)
          rw [hT_tree.isInForest.subsetWeight_singleton_of_adj w hTuv,
            hT'_tree.isInForest.subsetWeight_singleton_of_adj w' hub]; rfl
  have hw_C : subsetWeight w T C = subsetWeight w M C + subsetWeight w' T' {none} := by
    classical
    let CF := (Set.toFinite C).toFinset
    have hq₀CF : q₀ ∈ CF := (Set.toFinite C).mem_toFinset.mpr hq₀C
    have hTC : subsetWeight w T C = ∑ q ∈ CF, subsetWeight w T {q} := by
      conv_lhs => rw [← (Set.toFinite C).coe_toFinset]; exact subsetWeight_coe_finset w T CF
    have hMC : subsetWeight w M C = ∑ q ∈ CF, subsetWeight w M {q} := by
      conv_lhs => rw [← (Set.toFinite C).coe_toFinset]; exact subsetWeight_coe_finset w M CF
    rw [hTC, hMC, ← Finset.add_sum_erase _ _ hq₀CF,
      ← Finset.add_sum_erase _ (fun q ↦ subsetWeight w M {q}) hq₀CF]
    have herase : ∑ q ∈ CF.erase q₀, subsetWeight w T {q} =
        ∑ q ∈ CF.erase q₀, subsetWeight w M {q} := Finset.sum_congr rfl fun q hq ↦ by
      have hq_ne : q ≠ q₀ := (Finset.mem_erase.mp hq).1
      have hqC : q ∈ C := (Set.toFinite C).mem_toFinset.mp (Finset.mem_erase.mp hq).2
      have hTq : T.Adj q (m q) := (hT_adj_inC hqC).mpr (by rw [classIte_neg hq_ne])
      have hMq : M.Adj q (m q) := ⟨fun h ↦ hrNotC (h ▸ hqC), rfl⟩
      rw [hT_tree.isInForest.subsetWeight_singleton_of_adj w hTq,
        subsetWeight_singleton_of_unique_adj w hMq (fun _ hz ↦ hz.2)]
    have hq₀_T : subsetWeight w T {q₀} = w q₀ v₀.1 :=
      hT_tree.isInForest.subsetWeight_singleton_of_adj w hTq₀_v₀
    have hq₀_M : subsetWeight w M {q₀} = w q₀ (m q₀) :=
      subsetWeight_singleton_of_unique_adj w ⟨fun h ↦ hrNotC (h ▸ hq₀C), rfl⟩ (fun _ hz ↦ hz.2)
    have hnone_w' : subsetWeight w' T' {none} = w q₀ v₀.1 - w q₀ (m q₀) := by
      rw [hT'_tree.isInForest.subsetWeight_singleton_of_adj w' hv₀_adj]
      exact classDite_pos hv₀_out
    rw [herase, hq₀_T, hq₀_M, hnone_w']; ring
  rw [← subsetWeight_add_compl w T C, digraphWeight_option w' T', hw_C, hw_compl]; ring

private lemma exists_transGen_maximal_in_set {β : Type*} [Finite β] {D : Digraph β}
    (hacyc : D.IsAcyclic) {C : Set β} (hne : C.Nonempty) :
    ∃ q ∈ C, ∀ q' ∈ C, ¬ TransGen D.Adj q q' := by
  classical
  have hfin : ∀ (S : Finset β), S.Nonempty → ∃ q ∈ S, ∀ q' ∈ S, ¬ TransGen D.Adj q q' := by
    intro S; induction S using Finset.induction_on with
    | empty => rintro ⟨_, hx⟩; exact (Finset.notMem_empty _ hx).elim
    | @insert a t _ ih =>
      intro _; rcases t.eq_empty_or_nonempty with rfl | ht
      · exact ⟨a, Finset.mem_singleton_self a,
          fun q' hq' ↦ Finset.mem_singleton.mp hq' ▸ hacyc.not_transGen_self a⟩
      · obtain ⟨b, hbt, hbmax⟩ := ih ht
        by_cases hba : TransGen D.Adj b a
        · refine ⟨a, Finset.mem_insert_self a t, fun q' hq' haq' ↦ ?_⟩
          rcases Finset.mem_insert.mp hq' with rfl | hq't
          · exact hacyc.not_transGen_self q' haq'
          · exact hbmax q' hq't (hba.trans haq')
        · refine ⟨b, Finset.mem_insert_of_mem hbt, fun q' hq' ↦ ?_⟩
          rcases Finset.mem_insert.mp hq' with rfl | hq't; exacts [hba, hbmax q' hq't]
  obtain ⟨q, hq, hmax⟩ :=
    hfin (Set.toFinite C).toFinset ((Set.toFinite C).toFinset_nonempty.mpr hne)
  exact ⟨q, (Set.toFinite C).mem_toFinset.mp hq,
    fun q' hq' ↦ hmax q' ((Set.toFinite C).mem_toFinset.mpr hq')⟩

private lemma projectContractedTree_spec {β : Type*} [Finite β] {W : Digraph β}
    {w : β → β → ℝ} {r : β} {m : β → β}
    (hm_min : ∀ u y : β, u ≠ r → W.loopless.Adj u y → w u (m u) ≤ w u y)
    {C : Set β} (hne : C.Nonempty) (hrNotC : r ∉ C)
    {T₁ : Digraph β} (hT₁ : T₁ ∈ spanningTreesRootedAt W r) :
    let M := greedyOutDigraph r m
    ∃ T₁' ∈ spanningTreesRootedAt (contractCycleDigraph W.loopless C) (some ⟨r, hrNotC⟩),
      subsetWeight w M C +
        digraphWeight (contractCycleWeight W.loopless w m C) T₁' ≤ digraphWeight w T₁ := by
  intro M
  let _ : Fintype {x : β // x ∉ C} := Fintype.ofFinite {x : β // x ∉ C}
  let W₀ := W.loopless
  let r' : Option {x : β // x ∉ C} := some ⟨r, hrNotC⟩
  have hT₁W₀ : T₁ ≤ W₀ := (spanningTreesRootedAt_loopless W r ▸ hT₁).1
  have hT₁_tree : IsInTreeRootedAt T₁ r := hT₁.2
  obtain ⟨q_star, hq_starC, hq_star_max⟩ :=
    exists_transGen_maximal_in_set hT₁_tree.isInForest.isAcyclic hne
  have hq_star_ne_r : q_star ≠ r := fun h ↦ hrNotC (h ▸ hq_starC)
  have hp_ex : ∃ p : β, T₁.Adj q_star p := by
    rcases reflTransGen_iff_eq_or_transGen.mp
        ((isInTreeRootedAt_iff.mp hT₁_tree).2 q_star) with rfl | htr
    · exact (hq_star_ne_r rfl).elim
    · obtain ⟨p, hqp, -⟩ := TransGen.head'_iff.mp htr; exact ⟨p, hqp⟩
  let p_star := Classical.choose hp_ex
  have hqp_star : T₁.Adj q_star p_star := Classical.choose_spec hp_ex
  have hp_star_avoidC : ∀ q' ∈ C, ¬ ReflTransGen T₁.Adj p_star q' :=
    fun q' hq'C hpq' ↦ hq_star_max q' hq'C (TransGen.head' hqp_star hpq')
  have hp_starNotC : p_star ∉ C := fun hpC ↦ hp_star_avoidC p_star hpC .refl
  let T₁' : Digraph (Option {x : β // x ∉ C}) :=
    { Adj := fun a b ↦ match a, b with
        | some u, some v => T₁.Adj u.1 v.1
        | some u, none => ∃ q ∈ C, T₁.Adj u.1 q
        | none, some v => v = ⟨p_star, hp_starNotC⟩
        | none, none => False }
  have hT₁'_le : T₁' ≤ contractCycleDigraph W₀ C := by
    rintro (_ | u) (_ | v) hab
    · exact hab.elim
    · subst hab; exact ⟨q_star, hq_starC, hT₁W₀ hqp_star⟩
    · obtain ⟨q, hqC, huq⟩ := hab; exact ⟨q, hqC, hT₁W₀ huq⟩
    · exact hT₁W₀ hab
  have hT₁'_uniq : ∀ a b₁ b₂ : Option {x : β // x ∉ C},
      T₁'.Adj a b₁ → T₁'.Adj a b₂ → b₁ = b₂ := by
    rintro (_ | u) (_ | v₁) (_ | v₂) h₁ h₂
    · exact h₁.elim
    · exact h₁.elim
    · exact h₂.elim
    · exact congrArg some (h₁.trans h₂.symm)
    · rfl
    · obtain ⟨q, hqC, huq⟩ := h₁
      exact (v₂.2 (hT₁_tree.isInForest.eq_of_adj_left h₂ huq ▸ hqC)).elim
    · obtain ⟨q, hqC, huq⟩ := h₂
      exact (v₁.2 (hT₁_tree.isInForest.eq_of_adj_left h₁ huq ▸ hqC)).elim
    · exact congrArg some (Subtype.ext (hT₁_tree.isInForest.eq_of_adj_left h₁ h₂))
  have hT₁'_sink : T₁'.IsSink r' := by
    rintro (_ | v) hb
    · obtain ⟨q, _, hrq⟩ := hb; exact hT₁_tree.isSink_root q hrq
    · exact hT₁_tree.isSink_root v.1 hb
  have havoid_reach : ∀ {x : β}, ReflTransGen T₁.Adj x r →
      (∀ q' ∈ C, ¬ ReflTransGen T₁.Adj x q') →
      ∀ hx : x ∉ C, ReflTransGen T₁'.Adj (some ⟨x, hx⟩) r' := by
    intro x hxr; induction hxr using ReflTransGen.head_induction_on with
    | refl => intro _ _; exact .refl
    | @head c d hcd _ ih =>
      intro hc_avoid hcNotC
      have hd_avoid : ∀ q' ∈ C, ¬ ReflTransGen T₁.Adj d q' :=
        fun q' hq'C hdq' ↦ hc_avoid q' hq'C (ReflTransGen.head hcd hdq')
      have hdNotC : d ∉ C := fun hdC ↦ hd_avoid d hdC .refl
      exact ReflTransGen.head (b := some ⟨d, hdNotC⟩) hcd (ih hd_avoid hdNotC)
  have hnone_to_r' : ReflTransGen T₁'.Adj none r' :=
    ReflTransGen.head (b := some ⟨p_star, hp_starNotC⟩) rfl
      (havoid_reach ((isInTreeRootedAt_iff.mp hT₁_tree).2 p_star) hp_star_avoidC hp_starNotC)
  have hall_some_reach : ∀ {x : β}, ReflTransGen T₁.Adj x r →
      ∀ hx : x ∉ C, ReflTransGen T₁'.Adj (some ⟨x, hx⟩) r' := by
    intro x hxr; induction hxr using ReflTransGen.head_induction_on with
    | refl => intro _; exact .refl
    | @head c d hcd _ ih =>
      intro hcNotC
      by_cases hd : d ∉ C
      · exact ReflTransGen.head (b := some ⟨d, hd⟩) hcd (ih hd)
      · push Not at hd
        exact ReflTransGen.head (b := none) ⟨d, hd, hcd⟩ hnone_to_r'
  have hT₁'_tree : IsInTreeRootedAt T₁' r' :=
    isInTreeRootedAt_of_sink_reach hT₁'_uniq hT₁'_sink fun
      | none => hnone_to_r'
      | some u => hall_some_reach ((isInTreeRootedAt_iff.mp hT₁_tree).2 u.1) u.2
  refine ⟨T₁', ⟨hT₁'_le, hT₁'_tree⟩, ?_⟩
  let w' := contractCycleWeight W₀ w m C
  have hw_compl :
      ∑ u : {x : β // x ∉ C}, subsetWeight w' T₁' {some u} ≤ subsetWeight w T₁ Cᶜ := by
    rw [subsetWeight_eq_sum_subtype_of_fintype w T₁ Cᶜ]
    refine Finset.sum_le_sum fun u _ ↦ ?_
    by_cases hur : u.1 = r
    · have hu_eq : u = ⟨r, hrNotC⟩ := Subtype.ext hur
      subst hu_eq
      rw [subsetWeight_singleton_of_isSink w' hT₁'_sink,
        subsetWeight_singleton_of_isSink w hT₁_tree.isSink_root]
    · rcases reflTransGen_iff_eq_or_transGen.mp
        ((isInTreeRootedAt_iff.mp hT₁_tree).2 u.1) with heq | htr
      · exact (hur heq.symm).elim
      · obtain ⟨y, huy, -⟩ := TransGen.head'_iff.mp htr
        by_cases hy : y ∉ C
        · have hstep : T₁'.Adj (some u) (some ⟨y, hy⟩) := huy
          rw [hT₁'_tree.isInForest.subsetWeight_singleton_of_adj w' hstep,
            hT₁_tree.isInForest.subsetWeight_singleton_of_adj w huy]; rfl
        · push Not at hy
          have hstep : T₁'.Adj (some u) none := ⟨y, hy, huy⟩
          have hin := exists_inMinProp (w := w) ⟨y, hy, hT₁W₀ huy⟩
          rw [hT₁'_tree.isInForest.subsetWeight_singleton_of_adj w' hstep,
            hT₁_tree.isInForest.subsetWeight_singleton_of_adj w huy]
          exact (classDite_pos hin).trans_le ((Classical.choose_spec hin).2.2 y hy (hT₁W₀ huy))
  have hw_C : subsetWeight w M C + subsetWeight w' T₁' {none} ≤ subsetWeight w T₁ C := by
    classical
    let CF := (Set.toFinite C).toFinset
    have hq_starCF : q_star ∈ CF := (Set.toFinite C).mem_toFinset.mpr hq_starC
    have hMC : subsetWeight w M C = ∑ q ∈ CF, subsetWeight w M {q} := by
      conv_lhs => rw [← (Set.toFinite C).coe_toFinset]; exact subsetWeight_coe_finset w M CF
    have hT₁C : subsetWeight w T₁ C = ∑ q ∈ CF, subsetWeight w T₁ {q} := by
      conv_lhs => rw [← (Set.toFinite C).coe_toFinset]; exact subsetWeight_coe_finset w T₁ CF
    have hsplitM := (Finset.add_sum_erase CF (fun q ↦ subsetWeight w M {q}) hq_starCF).symm
    have hsplitT₁ := (Finset.add_sum_erase CF (fun q ↦ subsetWeight w T₁ {q}) hq_starCF).symm
    have herase : ∑ q ∈ CF.erase q_star, subsetWeight w M {q} ≤
        ∑ q ∈ CF.erase q_star, subsetWeight w T₁ {q} := Finset.sum_le_sum fun q hq ↦ by
      have hqC : q ∈ C := (Set.toFinite C).mem_toFinset.mp (Finset.mem_erase.mp hq).2
      have hqr : q ≠ r := fun h ↦ hrNotC (h ▸ hqC)
      rcases reflTransGen_iff_eq_or_transGen.mp
          ((isInTreeRootedAt_iff.mp hT₁_tree).2 q) with rfl | htr
      · exact (hqr (Eq.refl _)).elim
      · obtain ⟨y, hqy, -⟩ := TransGen.head'_iff.mp htr
        rw [subsetWeight_singleton_of_unique_adj w (G := M) (y := m q) ⟨hqr, rfl⟩
            (fun _ hz ↦ hz.2),
          hT₁_tree.isInForest.subsetWeight_singleton_of_adj w hqy]
        exact hm_min q y hqr (hT₁W₀ hqy)
    have hq_star_M : subsetWeight w M {q_star} = w q_star (m q_star) :=
      subsetWeight_singleton_of_unique_adj w (G := M) (y := m q_star) ⟨hq_star_ne_r, rfl⟩
        (fun _ hz ↦ hz.2)
    have hq_star_T₁ : subsetWeight w T₁ {q_star} = w q_star p_star :=
      hT₁_tree.isInForest.subsetWeight_singleton_of_adj w hqp_star
    have hnone_adj : T₁'.Adj none (some ⟨p_star, hp_starNotC⟩) := rfl
    have hout := exists_outMinProp (w := w) (m := m) ⟨q_star, hq_starC, hT₁W₀ hqp_star⟩
    have hnone_le : subsetWeight w' T₁' {none} ≤ w q_star p_star - w q_star (m q_star) := by
      rw [hT₁'_tree.isInForest.subsetWeight_singleton_of_adj w' hnone_adj]
      exact (classDite_pos hout).trans_le
        ((Classical.choose_spec hout).2.2 q_star hq_starC (hT₁W₀ hqp_star))
    linarith only [hMC, hT₁C, hsplitM, hsplitT₁, herase, hq_star_M, hq_star_T₁, hnone_le]
  have hw_opt := digraphWeight_option w' T₁'
  have hw_tot := (subsetWeight_add_compl w T₁ C).symm
  linarith only [hw_compl, hw_C, hw_opt, hw_tot]

/-- The Chu–Liu–Edmonds cycle-contraction algorithm computing a minimum-weight spanning entering
tree of `W` rooted at `r`, or `none` if no spanning entering tree rooted at `r` exists. -/
noncomputable def chuLiuEdmonds {β : Type u} [Fintype β] (W : Digraph β) (w : β → β → ℝ)
    (r : β) : Option (Digraph β) :=
  (@Nat.rec
    (fun n ↦ ∀ {γ : Type u} [Fintype γ], Fintype.card γ ≤ n →
      Digraph γ → (γ → γ → ℝ) → γ → Option (Digraph γ))
    (fun {_} [_] hcard _ _ r₀ ↦
      False.elim (Nat.not_lt_zero _ (lt_of_lt_of_le (@Fintype.card_pos _ _ ⟨r₀⟩) hcard)))
    (fun _ rec {γ} [_] hcard Wg wg r₀ ↦
      let W₀ := Wg.loopless
      @dite _ (∀ u : γ, u ≠ r₀ → ∃ v : γ, W₀.Adj u v ∧ ∀ z : γ, W₀.Adj u z → wg u v ≤ wg u z)
        (Classical.propDecidable _)
        (fun hall ↦
          let m : γ → γ := fun u ↦
            @dite _ (u ≠ r₀) (Classical.propDecidable _)
              (fun hu ↦ Classical.choose (hall u hu)) (fun _ ↦ r₀)
          let M : Digraph γ := ⟨fun u v ↦ u ≠ r₀ ∧ v = m u⟩
          @dite _ M.IsAcyclic (Classical.propDecidable _)
            (fun _ ↦ some M)
            (fun _ ↦
              @dite _ (∃ x₀ : γ, TransGen M.Adj x₀ x₀) (Classical.propDecidable _)
                (fun hcyc ↦
                  let C : Set γ := {x : γ | ReflTransGen M.Adj (Classical.choose hcyc) x}
                  @dite _ (r₀ ∉ C) (Classical.propDecidable _)
                    (fun hrC ↦
                      let _ : Fintype {x : γ // x ∉ C} := Fintype.ofFinite {x : γ // x ∉ C}
                      @dite _ (Fintype.card (Option {x : γ // x ∉ C}) < Fintype.card γ)
                        (Classical.propDecidable _)
                        (fun hlt ↦
                          let W' : Digraph (Option {x : γ // x ∉ C}) :=
                            ⟨fun a b ↦ match a, b with
                              | some u, some v => W₀.Adj u.1 v.1
                              | some u, none => ∃ q ∈ C, W₀.Adj u.1 q
                              | none, some v => ∃ q ∈ C, W₀.Adj q v.1
                              | none, none => False⟩
                          let w' : Option {x : γ // x ∉ C} → Option {x : γ // x ∉ C} → ℝ :=
                            fun a b ↦ match a, b with
                              | some u, some v => wg u.1 v.1
                              | some u, none =>
                                @dite _ (∃ q, q ∈ C ∧ W₀.Adj u.1 q ∧
                                    ∀ q' ∈ C, W₀.Adj u.1 q' → wg u.1 q ≤ wg u.1 q')
                                  (Classical.propDecidable _)
                                  (fun h ↦ wg u.1 (Classical.choose h)) (fun _ ↦ 0)
                              | none, some v =>
                                @dite _ (∃ q, q ∈ C ∧ W₀.Adj q v.1 ∧ ∀ q' ∈ C, W₀.Adj q' v.1 →
                                    wg q v.1 - wg q (m q) ≤ wg q' v.1 - wg q' (m q'))
                                  (Classical.propDecidable _)
                                  (fun h ↦ let q₀ := Classical.choose h; wg q₀ v.1 - wg q₀ (m q₀))
                                  (fun _ ↦ 0)
                              | none, none => 0
                          match rec (Nat.lt_succ_iff.mp (lt_of_lt_of_le hlt hcard))
                              W' w' (some ⟨r₀, hrC⟩) with
                          | none => none
                          | some T' =>
                            some ⟨fun x y ↦
                              @dite _ (x ∉ C) (Classical.propDecidable _)
                                (fun hx ↦
                                  (∃ hy : y ∉ C, T'.Adj (some ⟨x, hx⟩) (some ⟨y, hy⟩)) ∨
                                    (T'.Adj (some ⟨x, hx⟩) none ∧
                                      ∃ hin : (∃ q, q ∈ C ∧ W₀.Adj x q ∧
                                          ∀ q' ∈ C, W₀.Adj x q' → wg x q ≤ wg x q'),
                                        y = Classical.choose hin))
                                (fun _ ↦
                                  @dite _ (∃ v : {z : γ // z ∉ C}, T'.Adj none (some v) ∧
                                      ∃ q, q ∈ C ∧ W₀.Adj q v.1 ∧ ∀ q' ∈ C, W₀.Adj q' v.1 →
                                        wg q v.1 - wg q (m q) ≤ wg q' v.1 - wg q' (m q'))
                                    (Classical.propDecidable _)
                                    (fun hex ↦
                                      let v₀ := Classical.choose hex
                                      let q₀ := Classical.choose (Classical.choose_spec hex).2
                                      @ite _ (x = q₀) (Classical.propDecidable _)
                                        (y = v₀.1) (y = m x))
                                    (fun _ ↦ y = m x))⟩)
                        (fun _ ↦ none))
                    (fun _ ↦ none))
                (fun _ ↦ none)))
        (fun _ ↦ none))
    (Fintype.card β)) le_rfl W w r

private noncomputable def cleFuel (n : ℕ) {β : Type u} [Fintype β] (hcard : Fintype.card β ≤ n)
    (W : Digraph β) (w : β → β → ℝ) (r : β) : Option (Digraph β) :=
  (@Nat.rec
    (fun k ↦ ∀ {γ : Type u} [Fintype γ], Fintype.card γ ≤ k →
      Digraph γ → (γ → γ → ℝ) → γ → Option (Digraph γ))
    (fun {_} [_] hc _ _ r₀ ↦
      False.elim (Nat.not_lt_zero _ (lt_of_lt_of_le (@Fintype.card_pos _ _ ⟨r₀⟩) hc)))
    (fun _ rec {γ} [_] hc Wg wg r₀ ↦
      let W₀ := Wg.loopless
      @dite _ (∀ u : γ, u ≠ r₀ → ∃ v : γ, W₀.Adj u v ∧ ∀ z : γ, W₀.Adj u z → wg u v ≤ wg u z)
        (Classical.propDecidable _)
        (fun hall ↦
          let m : γ → γ := fun u ↦
            @dite _ (u ≠ r₀) (Classical.propDecidable _)
              (fun hu ↦ Classical.choose (hall u hu)) (fun _ ↦ r₀)
          let M : Digraph γ := greedyOutDigraph r₀ m
          @dite _ M.IsAcyclic (Classical.propDecidable _) (fun _ ↦ some M) fun _ ↦
            @dite _ (∃ x₀ : γ, TransGen M.Adj x₀ x₀) (Classical.propDecidable _)
              (fun hcyc ↦
                let C : Set γ := {x : γ | ReflTransGen M.Adj (Classical.choose hcyc) x}
                @dite _ (r₀ ∉ C) (Classical.propDecidable _)
                  (fun hrC ↦
                    let _ : Fintype {x : γ // x ∉ C} := Fintype.ofFinite {x : γ // x ∉ C}
                    @dite _ (Fintype.card (Option {x : γ // x ∉ C}) < Fintype.card γ)
                      (Classical.propDecidable _)
                      (fun hlt ↦
                        match rec (Nat.lt_succ_iff.mp (lt_of_lt_of_le hlt hc))
                            (contractCycleDigraph W₀ C) (contractCycleWeight W₀ wg m C)
                            (some ⟨r₀, hrC⟩) with
                        | none => none
                        | some T' => some (expandContractedTree W₀ wg m C T'))
                      (fun _ ↦ none))
                  (fun _ ↦ none))
              (fun _ ↦ none))
        (fun _ ↦ none))
    n) hcard W w r

private lemma chuLiuEdmonds_eq_cleFuel {β : Type u} [Fintype β] (W : Digraph β) (w : β → β → ℝ)
    (r : β) : chuLiuEdmonds W w r = cleFuel (Fintype.card β) le_rfl W w r := rfl

private lemma cleFuel_spec :
    ∀ (n : ℕ) {β : Type u} [Fintype β] (hcard : Fintype.card β ≤ n)
      (W : Digraph β) (w : β → β → ℝ) (r : β),
      match cleFuel n hcard W w r with
      | none => spanningTreesRootedAt W r = ∅
      | some T => T ∈ spanningTreesRootedAt W r ∧
          (digraphWeight w T : WithTop ℝ) = spanningTreeMinRooted W w r := by
  intro n; induction n with
  | zero =>
    intro _ _ hcard _ _ r
    exact False.elim (Nat.not_lt_zero _ (lt_of_lt_of_le (@Fintype.card_pos _ _ ⟨r⟩) hcard))
  | succ n ih =>
    intro β _ hcard W w r
    let W₀ := W.loopless
    by_cases hall : ∀ u : β, u ≠ r → ∃ v : β, W₀.Adj u v ∧ ∀ z : β, W₀.Adj u z → w u v ≤ w u z
    · let m : β → β := fun u ↦
        @dite _ (u ≠ r) (Classical.propDecidable _)
          (fun hu ↦ Classical.choose (hall u hu)) (fun _ ↦ r)
      have hm_adj : ∀ u : β, u ≠ r → W₀.Adj u (m u) := fun u hu ↦ by
        change W₀.Adj u (@dite _ (u ≠ r) (Classical.propDecidable _) _ _)
        rw [classDite_pos hu]; exact (Classical.choose_spec (hall u hu)).1
      have hm_min : ∀ u y : β, u ≠ r → W₀.Adj u y → w u (m u) ≤ w u y := fun u y hu huy ↦ by
        change w u (@dite _ (u ≠ r) (Classical.propDecidable _) _ _) ≤ w u y
        rw [classDite_pos hu]; exact (Classical.choose_spec (hall u hu)).2 y huy
      let M := greedyOutDigraph r m
      by_cases hacyc : M.IsAcyclic
      · have heq : cleFuel (n + 1) hcard W w r = some M := by
          change @dite _ _ (Classical.propDecidable _) _ _ = some M
          rw [classDite_pos hall, classDite_pos hacyc]
        rw [heq]; exact acyclic_greedyOutDigraph_spec hm_adj hm_min hacyc
      · have hcyc : ∃ x₀ : β, TransGen M.Adj x₀ x₀ := by
          by_contra hno; push Not at hno; exact hacyc (Digraph.isAcyclic_iff.mpr hno)
        let x₀ := Classical.choose hcyc
        let C : Set β := {x : β | ReflTransGen M.Adj x₀ x}
        have hM_loop : M.IsLoopless :=
          (Digraph.isLoopless_loopless W).anti (by rintro u v ⟨hu, rfl⟩; exact hm_adj u hu)
        have hprops := cycleSet_properties hM_loop (Classical.choose_spec hcyc)
        have hrNotC : r ∉ C := hprops.2.1
        let _ : Fintype {x : β // x ∉ C} := Fintype.ofFinite {x : β // x ∉ C}
        have hlt : Fintype.card (Option {x : β // x ∉ C}) < Fintype.card β :=
          card_option_compl_lt hprops.2.2.1
        have hle_n : Fintype.card (Option {x : β // x ∉ C}) ≤ n :=
          Nat.lt_succ_iff.mp (lt_of_lt_of_le hlt hcard)
        let W' := contractCycleDigraph W₀ C
        let w' := contractCycleWeight W₀ w m C
        have hstep : cleFuel (n + 1) hcard W w r =
            match cleFuel n hle_n W' w' (some ⟨r, hrNotC⟩) with
            | none => none
            | some T' => some (expandContractedTree W₀ w m C T') := by
          change @dite _ _ (Classical.propDecidable _) _ _ = _
          rw [classDite_pos hall, classDite_neg hacyc, classDite_pos hcyc,
            classDite_pos hrNotC, classDite_pos hlt]
          rfl
        rw [hstep]
        have hrec_spec := ih hle_n W' w' (some ⟨r, hrNotC⟩)
        cases hrec : cleFuel n hle_n W' w' (some ⟨r, hrNotC⟩) with
        | none =>
          rw [hrec] at hrec_spec
          rw [Set.eq_empty_iff_forall_notMem]; intro T₁ hT₁
          obtain ⟨T₁', hT₁', -⟩ := projectContractedTree_spec hm_min ⟨x₀, hprops.1⟩ hrNotC hT₁
          rw [hrec_spec] at hT₁'; exact hT₁'
        | some T' =>
          rw [hrec] at hrec_spec
          have hm_inC : ∀ x ∈ C, W₀.Adj x (m x) ∧ m x ∈ C := fun x hxC ↦
            ⟨hm_adj x (fun h ↦ hrNotC (h ▸ hxC)), (hprops.2.2.2.1 x hxC).1⟩
          obtain ⟨hT_mem, hwT⟩ :=
            expandContractedTree_spec hrNotC hm_inC hprops.2.2.2.2 hrec_spec.1
          refine ⟨hT_mem, le_antisymm (le_spanningTreeMinRooted_iff.mpr fun T₁ hT₁ ↦ ?_)
            (spanningTreeMinRooted_le_of_mem w hT_mem)⟩
          obtain ⟨T₁', hT₁'_mem, hproj_le⟩ :=
            projectContractedTree_spec hm_min ⟨x₀, hprops.1⟩ hrNotC hT₁
          have hT'_le : digraphWeight w' T' ≤ digraphWeight w' T₁' :=
            WithTop.coe_le_coe.mp (hrec_spec.2 ▸ spanningTreeMinRooted_le_of_mem w' hT₁'_mem)
          rw [WithTop.coe_le_coe, hwT]; linarith only [hproj_le, hT'_le]
    · have heq : cleFuel (n + 1) hcard W w r = none := by
        change @dite _ _ (Classical.propDecidable _) _ _ = none; rw [classDite_neg hall]
      rw [heq, Set.eq_empty_iff_forall_notMem]
      have hmissing : ∃ u : β, u ≠ r ∧ ∀ v : β, ¬ W₀.Adj u v := by
        by_contra hhas; push Not at hhas; apply hall; intro u hu
        obtain ⟨v₀, hv₀⟩ := hhas u hu
        obtain ⟨v, hv, hmin⟩ := exists_min_on_nonempty (A := {z : β | W₀.Adj u z}) ⟨v₀, hv₀⟩ (w u)
        exact ⟨v, hv, fun z hz ↦ hmin z hz⟩
      obtain ⟨u, hur, hno_out⟩ := hmissing
      intro T hT
      have hTW₀ : T ≤ W₀ := (spanningTreesRootedAt_loopless W r ▸ hT).1
      rcases reflTransGen_iff_eq_or_transGen.mp ((isInTreeRootedAt_iff.mp hT.2).2 u) with rfl | htr
      · exact hur (Eq.refl _)
      · obtain ⟨v, huv, -⟩ := TransGen.head'_iff.mp htr; exact hno_out v (hTW₀ huv)

/-- `chuLiuEdmonds W w r = none` iff `spanningTreesRootedAt W r = ∅`. -/
theorem chuLiuEdmonds_eq_none_iff_spanningTreesRootedAt_eq_empty {β : Type*} [Fintype β]
    {W : Digraph β} {w : β → β → ℝ} {r : β} :
    chuLiuEdmonds W w r = none ↔ spanningTreesRootedAt W r = ∅ := by
  have hspec := cleFuel_spec (Fintype.card β) le_rfl W w r
  rw [← chuLiuEdmonds_eq_cleFuel] at hspec
  cases h : chuLiuEdmonds W w r with
  | none =>
    rw [h] at hspec
    exact ⟨fun _ ↦ hspec, fun _ ↦ rfl⟩
  | some T =>
    rw [h] at hspec
    refine ⟨fun h' ↦ (Option.some_ne_none T h').elim, fun hemp ↦ ?_⟩
    have hmem := hspec.1
    rw [hemp] at hmem
    exact (Set.notMem_empty T hmem).elim

/-- `chuLiuEdmonds W w r = none` iff `treeMinRooted W w Set.univ r = ⊤`. -/
theorem chuLiuEdmonds_eq_none_iff {β : Type*} [Fintype β] {W : Digraph β} {w : β → β → ℝ}
    {r : β} : chuLiuEdmonds W w r = none ↔ treeMinRooted W w Set.univ r = ⊤ := by
  rw [chuLiuEdmonds_eq_none_iff_spanningTreesRootedAt_eq_empty,
    ← spanningTreeMinRooted_eq_top_iff (w := w), spanningTreeMinRooted_eq_treeMinRooted_univ]

/-- Whenever `chuLiuEdmonds W w r = some T`, `T` is a spanning entering tree of `W` rooted at `r`
attaining the minimum weight `treeMinRooted W w Set.univ r`. -/
theorem chuLiuEdmonds_eq_some_spec {β : Type*} [Fintype β] {W : Digraph β} {w : β → β → ℝ}
    {r : β} {T : Digraph β} (h : chuLiuEdmonds W w r = some T) :
    T ∈ spanningTreesRootedAt W r ∧
      (digraphWeight w T : WithTop ℝ) = treeMinRooted W w Set.univ r := by
  have hspec := cleFuel_spec (Fintype.card β) le_rfl W w r
  rw [← chuLiuEdmonds_eq_cleFuel, h, spanningTreeMinRooted_eq_treeMinRooted_univ] at hspec
  exact hspec

/-- `(chuLiuEdmonds W w r).isSome` iff `treeMinRooted W w Set.univ r < ⊤`. -/
theorem isSome_chuLiuEdmonds_iff {β : Type*} [Fintype β] {W : Digraph β} {w : β → β → ℝ}
    {r : β} : (chuLiuEdmonds W w r).isSome ↔ treeMinRooted W w Set.univ r < ⊤ := by
  rw [Option.isSome_iff_ne_none, lt_top_iff_ne_top, ne_eq, chuLiuEdmonds_eq_none_iff]

end ChuLiuEdmonds

/-! ### Section 3: Complement-Contracted Digraph on `Option S` and Computing `outForestMin` -/

section ContractComplement
variable {α : Type*}

/-- The contracted digraph on `Option S` (`S` together with the merged complement vertex `none`),
retaining all arcs of `V` inside `S`, adding an arc `(some q, none)` whenever `V` has an arc from
`q` into `Sᶜ`, and placing no outgoing arcs at `none`. -/
def contractComplement (V : Digraph α) (S : Set α) : Digraph (Option S) where
  Adj a b := match a, b with
    | some q, some p => V.Adj q.1 p.1
    | some q, none => ∃ p ∉ S, V.Adj q.1 p
    | none, _ => False

/-- Definitional unfolding of `contractComplement`. -/
lemma contractComplement_def (V : Digraph α) (S : Set α) :
    contractComplement V S =
      ⟨fun a b ↦ match a, b with
        | some q, some p => V.Adj q.1 p.1
        | some q, none => ∃ p ∉ S, V.Adj q.1 p
        | none, _ => False⟩ := rfl

/-- Adjacency between two vertices of `S` in `contractComplement V S`. -/
@[simp, grind =] theorem contractComplement_adj_some_some (V : Digraph α) (S : Set α) (q p : S) :
    (contractComplement V S).Adj (some q) (some p) ↔ V.Adj q.1 p.1 := .rfl

/-- Adjacency from `some q` to the merged complement vertex `none` in `contractComplement V S`. -/
@[simp, grind =] theorem contractComplement_adj_some_none (V : Digraph α) (S : Set α) (q : S) :
    (contractComplement V S).Adj (some q) none ↔ ∃ p ∉ S, V.Adj q.1 p := .rfl

/-- The merged complement vertex `none` has no outgoing arcs in `contractComplement V S`. -/
@[simp] theorem contractComplement_adj_none (V : Digraph α) (S : Set α) (b : Option S) :
    ¬ (contractComplement V S).Adj none b := id

/-- The merged complement vertex `none` is a sink of `contractComplement V S`. -/
@[simp] theorem isSink_none_contractComplement (V : Digraph α) (S : Set α) :
    (contractComplement V S).IsSink none := fun _ h ↦ h

/-- Minimum weight in `WithTop ℝ` of an arc in `V` from `q` to a vertex outside `S` (`⊤` if none
exist). -/
noncomputable def contractExitWeight [Fintype α] (V : Digraph α) (v : α → α → ℝ) (S : Set α)
    (q : α) : WithTop ℝ :=
  setInfWithTop (Set.toFinite {p : α | p ∉ S ∧ V.Adj q p}) fun p ↦ (v q p : WithTop ℝ)

/-- Definitional unfolding of `contractExitWeight`. -/
lemma contractExitWeight_def [Fintype α] (V : Digraph α) (v : α → α → ℝ) (S : Set α) (q : α) :
    contractExitWeight V v S q =
      setInfWithTop (Set.toFinite {p : α | p ∉ S ∧ V.Adj q p}) fun p ↦ (v q p : WithTop ℝ) := rfl

/-- Universal lower-bound characterization of `contractExitWeight`. -/
theorem le_contractExitWeight_iff [Fintype α] {V : Digraph α} {v : α → α → ℝ} {S : Set α}
    {q : α} {c : WithTop ℝ} :
    c ≤ contractExitWeight V v S q ↔ ∀ p ∉ S, V.Adj q p → c ≤ (v q p : WithTop ℝ) := by
  rw [contractExitWeight_def, le_setInfWithTop_iff]
  exact ⟨fun h p hp hadj ↦ h p ⟨hp, hadj⟩, fun h p ⟨hp, hadj⟩ ↦ h p hp hadj⟩

/-- Any arc `(q, p)` of `V` with `p ∉ S` upper-bounds `contractExitWeight V v S q`. -/
theorem contractExitWeight_le_of_adj [Fintype α] {V : Digraph α} (v : α → α → ℝ) {S : Set α}
    {q p : α} (hp : p ∉ S) (hadj : V.Adj q p) :
    contractExitWeight V v S q ≤ (v q p : WithTop ℝ) :=
  setInfWithTop_le_of_mem (Set.toFinite {p : α | p ∉ S ∧ V.Adj q p}) _ ⟨hp, hadj⟩

/-- `contractExitWeight V v S q = ⊤` iff `q` has no outgoing arc of `V` into `Sᶜ`. -/
theorem contractExitWeight_eq_top_iff [Fintype α] {V : Digraph α} {v : α → α → ℝ} {S : Set α}
    {q : α} : contractExitWeight V v S q = ⊤ ↔ ∀ p ∉ S, ¬ V.Adj q p := by
  rw [contractExitWeight_def, setInfWithTop_coe_eq_top_iff, Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h p hp hadj ↦ h p ⟨hp, hadj⟩, fun h p ⟨hp, hadj⟩ ↦ h p hp hadj⟩

private lemma exists_exit_attaining_contractExitWeight [Fintype α] {V : Digraph α}
    {v : α → α → ℝ} {S : Set α} {q : α} (h : ∃ p ∉ S, V.Adj q p) :
    ∃ p ∉ S, V.Adj q p ∧ (v q p : WithTop ℝ) = contractExitWeight V v S q := by
  obtain ⟨p₀, hp₀, hadj₀⟩ := h
  obtain ⟨p, ⟨hpNotS, hadj⟩, hmin⟩ := exists_mem_eq_setInfWithTop_of_nonempty
    (Set.toFinite {p : α | p ∉ S ∧ V.Adj q p}) (fun p ↦ (v q p : WithTop ℝ)) ⟨p₀, hp₀, hadj₀⟩
  exact ⟨p, hpNotS, hadj, hmin⟩

/-- Arc weight function on `Option S` for `contractComplement V S`, agreeing with `v` on pairs in
`S` and attaining `contractExitWeight V v S q.1` on `(some q, none)` whenever `q.1` has an arc into
`Sᶜ`. -/
noncomputable def contractWeight [Fintype α] (V : Digraph α) (v : α → α → ℝ) (S : Set α) :
    Option S → Option S → ℝ
  | some q, some p => v q.1 p.1
  | some q, none => (contractExitWeight V v S q.1).untopD 0
  | none, _ => 0

/-- Evaluation of `contractWeight` on two vertices in `S`. -/
@[simp, grind =] theorem contractWeight_some_some [Fintype α] (V : Digraph α) (v : α → α → ℝ)
    (S : Set α) (q p : S) : contractWeight V v S (some q) (some p) = v q.1 p.1 := rfl

/-- Evaluation of `contractWeight` on `(some q, none)`. -/
@[simp, grind =] theorem contractWeight_some_none [Fintype α] (V : Digraph α) (v : α → α → ℝ)
    (S : Set α) (q : S) :
    contractWeight V v S (some q) none = (contractExitWeight V v S q.1).untopD 0 := rfl

/-- Evaluation of `contractWeight` from `none`. -/
@[simp, grind =] theorem contractWeight_none [Fintype α] (V : Digraph α) (v : α → α → ℝ)
    (S : Set α) (b : Option S) : contractWeight V v S none b = 0 := rfl

/-- When `(some q, none)` is an arc of `contractComplement V S`, `contractWeight` attains
`contractExitWeight V v S q.1`. -/
theorem coe_contractWeight_some_none_of_adj [Fintype α] {V : Digraph α} {v : α → α → ℝ}
    {S : Set α} {q : S} (h : (contractComplement V S).Adj (some q) none) :
    (contractWeight V v S (some q) none : WithTop ℝ) = contractExitWeight V v S q.1 := by
  obtain ⟨p, _, _, hmin⟩ := exists_exit_attaining_contractExitWeight (v := v) h
  rw [contractWeight_some_none, ← hmin]; rfl

/-- Any arc `(q.1, p)` of `V` with `p ∉ S` upper-bounds `contractWeight V v S (some q) none`. -/
theorem contractWeight_some_none_le [Fintype α] {V : Digraph α} (v : α → α → ℝ) {S : Set α}
    {q : S} {p : α} (hp : p ∉ S) (hadj : V.Adj q.1 p) :
    contractWeight V v S (some q) none ≤ v q.1 p := by
  apply WithTop.coe_le_coe.mp
  rw [coe_contractWeight_some_none_of_adj ⟨p, hp, hadj⟩]
  exact contractExitWeight_le_of_adj v hp hadj

/-- Restores a spanning forest on `α` supported on `S` from a tree `T` on `Option S` by replacing
each exit arc `(some q, none)` with a minimum-weight outgoing arc from `q` into `Sᶜ`. -/
noncomputable def restoreOutForest [Fintype α] (V : Digraph α) (v : α → α → ℝ) (S : Set α)
    (T : Digraph (Option S)) : Digraph α where
  Adj q p := ∃ hq : q ∈ S,
    (∃ hp : p ∈ S, T.Adj (some ⟨q, hq⟩) (some ⟨p, hp⟩)) ∨
      (T.Adj (some ⟨q, hq⟩) none ∧
        ∃ hex : (∃ p' ∉ S, V.Adj q p' ∧ (v q p' : WithTop ℝ) = contractExitWeight V v S q),
          p = Classical.choose hex)

/-- Definitional unfolding of `restoreOutForest`. -/
lemma restoreOutForest_def [Fintype α] (V : Digraph α) (v : α → α → ℝ) (S : Set α)
    (T : Digraph (Option S)) :
    restoreOutForest V v S T =
      ⟨fun q p ↦ ∃ hq : q ∈ S,
        (∃ hp : p ∈ S, T.Adj (some ⟨q, hq⟩) (some ⟨p, hp⟩)) ∨
          (T.Adj (some ⟨q, hq⟩) none ∧
            ∃ hex : (∃ p' ∉ S, V.Adj q p' ∧ (v q p' : WithTop ℝ) = contractExitWeight V v S q),
              p = Classical.choose hex)⟩ := rfl

/-- No arc of `restoreOutForest V v S T` leaves a vertex outside `S`. -/
theorem restoreOutForest_not_adj_of_notMem [Fintype α] (V : Digraph α) (v : α → α → ℝ) (S : Set α)
    (T : Digraph (Option S)) {q : α} (hq : q ∉ S) (p : α) :
    ¬ (restoreOutForest V v S T).Adj q p :=
  fun ⟨hqS, _⟩ ↦ hq hqS

/-- Every spanning entering tree `T` of `contractComplement V S` rooted at `none` restores to a
spanning entering forest in `forestsNoRootIn V S` supported on `S` with matching weight. -/
theorem restoreOutForest_mem_forestsNoRootIn [Fintype α] {V : Digraph α} {v : α → α → ℝ}
    {S : Set α} {T : Digraph (Option S)}
    (hT : T ∈ spanningTreesRootedAt (contractComplement V S) none) :
    let H := restoreOutForest V v S T
    H ∈ forestsNoRootIn V S ∧
      (∀ q ∉ S, ∀ p, ¬ H.Adj q p) ∧
      subsetWeight v H S = digraphWeight (contractWeight V v S) T ∧
      digraphWeight v H = digraphWeight (contractWeight V v S) T := by
  intro H
  let _ : Fintype S := Fintype.ofFinite S
  have hT_le : T ≤ contractComplement V S := hT.1
  have hT_tree : IsInTreeRootedAt T none := hT.2
  have hHV : H ≤ V := by
    rintro q p ⟨_, ⟨_, hadj⟩ | ⟨_, hex, rfl⟩⟩
    · exact hT_le hadj
    · exact (Classical.choose_spec hex).2.1
  have hH_uniq : ∀ u p₁ p₂ : α, H.Adj u p₁ → H.Adj u p₂ → p₁ = p₂ := by
    rintro u p₁ p₂ ⟨_, ⟨_, ha₁⟩ | ⟨ha₁, _, rfl⟩⟩ ⟨_, ⟨_, ha₂⟩ | ⟨ha₂, _, rfl⟩⟩
    · exact congrArg (fun z : Option S ↦ match z with | some x => x.1 | none => u)
        (hT_tree.isInForest.eq_of_adj_left ha₁ ha₂)
    · exact absurd (hT_tree.isInForest.eq_of_adj_left ha₁ ha₂) (Option.some_ne_none _)
    · exact absurd (hT_tree.isInForest.eq_of_adj_left ha₂ ha₁) (Option.some_ne_none _)
    · rfl
  have hH_acyc : H.IsAcyclic := by
    have hstep_S : ∀ {a b : α} (ha : a ∈ S) (hb : b ∈ S),
        H.Adj a b → T.Adj (some ⟨a, ha⟩) (some ⟨b, hb⟩) := by
      rintro a b _ hb ⟨_, ⟨_, hadj⟩ | ⟨_, hex, rfl⟩⟩
      · exact hadj
      · exact ((Classical.choose_spec hex).1 hb).elim
    have htrans_lift : ∀ {a b : α}, TransGen H.Adj a b →
        a ∈ S ∧ ∀ hb : b ∈ S, ∃ ha : a ∈ S, TransGen T.Adj (some ⟨a, ha⟩) (some ⟨b, hb⟩) := by
      intro a b htr; induction htr with
      | @single y hay => exact ⟨hay.1, fun hyS ↦ ⟨hay.1, .single (hstep_S hay.1 hyS hay)⟩⟩
      | @tail y z _ hyz ih =>
        obtain ⟨haS, hay_lift⟩ := ih; obtain ⟨haS', htay⟩ := hay_lift hyz.1
        exact ⟨haS, fun hzS ↦ ⟨haS', htay.tail (hstep_S hyz.1 hzS hyz)⟩⟩
    intro x hxx
    obtain ⟨hxS, hlift⟩ := htrans_lift hxx; obtain ⟨_, htxx⟩ := hlift hxS
    exact hT_tree.isInForest.isAcyclic (some ⟨x, hxS⟩) htxx
  have hH_in : IsInForest H := isInForest_iff.mpr ⟨hH_acyc, hH_uniq⟩
  have hH_disj : Disjoint (inRootSet H) S := Set.disjoint_left.mpr fun q hq_root hqS ↦ by
    rcases reflTransGen_iff_eq_or_transGen.mp
        ((isInTreeRootedAt_iff.mp hT_tree).2 (some ⟨q, hqS⟩)) with heq | htr
    · nomatch heq
    · obtain ⟨b, hqb, -⟩ := TransGen.head'_iff.mp htr
      rcases b with _ | p
      · have hex := exists_exit_attaining_contractExitWeight (v := v) (hT_le hqb)
        exact mem_inRootSet_iff.mp hq_root (Classical.choose hex) ⟨hqS, .inr ⟨hqb, hex, rfl⟩⟩
      · exact mem_inRootSet_iff.mp hq_root p.1 ⟨hqS, .inl ⟨p.2, hqb⟩⟩
  have hw_S : subsetWeight v H S = digraphWeight (contractWeight V v S) T := by
    let w' := contractWeight V v S
    rw [subsetWeight_eq_sum_subtype_of_fintype v H S, digraphWeight_option w' T,
      subsetWeight_singleton_of_isSink w' hT_tree.isSink_root, zero_add]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rcases reflTransGen_iff_eq_or_transGen.mp
        ((isInTreeRootedAt_iff.mp hT_tree).2 (some q)) with heq | htr
    · nomatch heq
    · obtain ⟨b, hqb, -⟩ := TransGen.head'_iff.mp htr
      rcases b with _ | p
      · have hex := exists_exit_attaining_contractExitWeight (v := v) (hT_le hqb)
        have hHqp : H.Adj q.1 (Classical.choose hex) := ⟨q.2, .inr ⟨hqb, hex, rfl⟩⟩
        rw [hH_in.subsetWeight_singleton_of_adj v hHqp,
          hT_tree.isInForest.subsetWeight_singleton_of_adj w' hqb]
        have hcoe : (v q.1 (Classical.choose hex) : WithTop ℝ) = contractExitWeight V v S q.1 :=
          (Classical.choose_spec hex).2.2
        change v q.1 (Classical.choose hex) = (contractExitWeight V v S q.1).untopD 0
        conv_rhs => rw [← hcoe]
        rfl
      · have hHqp : H.Adj q.1 p.1 := ⟨q.2, .inl ⟨p.2, hqb⟩⟩
        rw [hH_in.subsetWeight_singleton_of_adj v hHqp,
          hT_tree.isInForest.subsetWeight_singleton_of_adj w' hqb]; rfl
  have hw_compl : subsetWeight v H Sᶜ = 0 := by
    rw [subsetWeight_congr v (G₂ := ⊥) (fun q hq p ↦
      ⟨fun h ↦ (restoreOutForest_not_adj_of_notMem V v S T hq p h).elim, False.elim⟩),
      subsetWeight_bot]
  exact ⟨⟨hHV, hH_in, hH_disj⟩, fun q hq p ↦ restoreOutForest_not_adj_of_notMem V v S T hq p,
    hw_S, by rw [← subsetWeight_add_compl v H S, hw_compl, add_zero, hw_S]⟩

/-- The rootless subset minimum `outForestMin V v S` equals the minimum rooted spanning tree weight
of `contractComplement V S` rooted at `none`. -/
theorem outForestMin_eq_treeMinRooted_contractComplement [Fintype α] (V : Digraph α)
    (v : α → α → ℝ) (S : Set α) :
    outForestMin V v S =
      treeMinRooted (contractComplement V S) (contractWeight V v S) Set.univ none := by
  let _ : Fintype S := Fintype.ofFinite S
  rw [← spanningTreeMinRooted_eq_treeMinRooted_univ]
  refine le_antisymm (le_spanningTreeMinRooted_iff.mpr fun T hT ↦ ?_)
    (le_outForestMin_iff.mpr fun F hF ↦ ?_)
  · obtain ⟨hH_mem, -, hw_S, -⟩ := restoreOutForest_mem_forestsNoRootIn (v := v) hT
    exact hw_S ▸ outForestMin_le_of_mem v hH_mem
  · have hFV : F ≤ V := hF.1
    have hF_in : IsInForest F := hF.2.1
    have hF_disj : Disjoint (inRootSet F) S := hF.2.2
    let T : Digraph (Option S) :=
      { Adj := fun a b ↦ match a, b with
          | some q, some p => F.Adj q.1 p.1
          | some q, none => ∃ p ∉ S, F.Adj q.1 p
          | none, _ => False }
    have hT_le : T ≤ contractComplement V S := by
      rintro (_ | q) (_ | p) hab
      · exact hab.elim
      · exact hab.elim
      · obtain ⟨p, hp, hqp⟩ := hab; exact ⟨p, hp, hFV hqp⟩
      · exact hFV hab
    have hT_uniq : ∀ a b₁ b₂ : Option S, T.Adj a b₁ → T.Adj a b₂ → b₁ = b₂ := by
      rintro (_ | q) (_ | p₁) (_ | p₂) h₁ h₂
      · exact h₁.elim
      · exact h₁.elim
      · exact h₁.elim
      · exact h₁.elim
      · rfl
      · obtain ⟨p₁, hp₁, hqp₁⟩ := h₁
        exact (hp₁ (hF_in.eq_of_adj_left h₂ hqp₁ ▸ p₂.2)).elim
      · obtain ⟨p₂, hp₂, hqp₂⟩ := h₂
        exact (hp₂ (hF_in.eq_of_adj_left h₁ hqp₂ ▸ p₁.2)).elim
      · exact congrArg some (Subtype.ext (hF_in.eq_of_adj_left h₁ h₂))
    have hT_sink : T.IsSink none := fun _ h ↦ h
    have hwalk_to_none : ∀ {x r₀ : α}, r₀ ∉ S → ReflTransGen F.Adj x r₀ →
        ∀ hx : x ∈ S, ReflTransGen T.Adj (some ⟨x, hx⟩) none := by
      intro x r₀ hr₀ hxr₀; induction hxr₀ using ReflTransGen.head_induction_on with
      | refl => intro hxS; exact (hr₀ hxS).elim
      | @head a b hab _ ih =>
        intro haS
        by_cases hbS : b ∈ S
        · exact ReflTransGen.head (b := some ⟨b, hbS⟩) hab (ih hbS)
        · exact .single (b := none) ⟨b, hbS, hab⟩
    have hT_tree : IsInTreeRootedAt T none :=
      isInTreeRootedAt_of_sink_reach hT_uniq hT_sink fun z ↦ by
        rcases z with _ | q
        · exact .refl
        · obtain ⟨r₀, ⟨hr₀_root, hqr₀⟩, -⟩ := hF_in.existsUnique_root_reflTransGen q.1
          exact hwalk_to_none (Set.disjoint_left.mp hF_disj hr₀_root) hqr₀ q.2
    refine (spanningTreeMinRooted_le_of_mem (contractWeight V v S) ⟨hT_le, hT_tree⟩).trans ?_
    rw [WithTop.coe_le_coe]
    let w' := contractWeight V v S
    rw [digraphWeight_option w' T, subsetWeight_singleton_of_isSink w' hT_sink, zero_add,
      subsetWeight_eq_sum_subtype_of_fintype v F S]
    refine Finset.sum_le_sum fun q _ ↦ ?_
    have hq_not_sink : ¬ F.IsSink q.1 :=
      fun hs ↦ Set.disjoint_left.mp hF_disj (mem_inRootSet_iff.mpr hs) q.2
    rw [Digraph.isSink_iff] at hq_not_sink; push Not at hq_not_sink
    obtain ⟨p, hqp⟩ := hq_not_sink
    by_cases hpS : p ∈ S
    · have hstep : T.Adj (some q) (some ⟨p, hpS⟩) := hqp
      rw [hT_tree.isInForest.subsetWeight_singleton_of_adj w' hstep,
        hF_in.subsetWeight_singleton_of_adj v hqp]; rfl
    · have hstep : T.Adj (some q) none := ⟨p, hpS, hqp⟩
      rw [hT_tree.isInForest.subsetWeight_singleton_of_adj w' hstep,
        hF_in.subsetWeight_singleton_of_adj v hqp]
      exact contractWeight_some_none_le v hpS (hFV hqp)

/-- Computes `outForestMin V v S` together with an attaining spanning entering forest supported on
`S` by running `chuLiuEdmonds` on `contractComplement V S` rooted at `none` and restoring the
resulting forest via `restoreOutForest`. -/
noncomputable def computeOutForestMin [Fintype α] (V : Digraph α) (v : α → α → ℝ) (S : Set α) :
    Option (Digraph α × ℝ) :=
  let _ : Fintype S := Fintype.ofFinite S
  (chuLiuEdmonds (contractComplement V S) (contractWeight V v S) none).map fun T ↦
    let H := restoreOutForest V v S T
    (H, subsetWeight v H S)

/-- Definitional unfolding of `computeOutForestMin`. -/
lemma computeOutForestMin_def [Fintype α] (V : Digraph α) (v : α → α → ℝ) (S : Set α) :
    computeOutForestMin V v S =
      (let _ : Fintype S := Fintype.ofFinite S
       (chuLiuEdmonds (contractComplement V S) (contractWeight V v S) none).map fun T ↦
         let H := restoreOutForest V v S T
         (H, subsetWeight v H S)) := rfl

/-- `computeOutForestMin V v S = none` iff `outForestMin V v S = ⊤`. -/
theorem computeOutForestMin_eq_none_iff [Fintype α] {V : Digraph α} {v : α → α → ℝ} {S : Set α} :
    computeOutForestMin V v S = none ↔ outForestMin V v S = ⊤ := by
  let _ : Fintype S := Fintype.ofFinite S
  rw [computeOutForestMin_def]
  change (Option.map _ (chuLiuEdmonds _ _ _)) = none ↔ _
  rw [Option.map_eq_none_iff, chuLiuEdmonds_eq_none_iff,
    outForestMin_eq_treeMinRooted_contractComplement]

/-- `(computeOutForestMin V v S).isSome` iff `outForestMin V v S < ⊤`. -/
theorem isSome_computeOutForestMin_iff [Fintype α] {V : Digraph α} {v : α → α → ℝ} {S : Set α} :
    (computeOutForestMin V v S).isSome ↔ outForestMin V v S < ⊤ := by
  let _ : Fintype S := Fintype.ofFinite S
  rw [computeOutForestMin_def]
  change (Option.map _ (chuLiuEdmonds _ _ _)).isSome ↔ _
  rw [Option.isSome_map, isSome_chuLiuEdmonds_iff,
    outForestMin_eq_treeMinRooted_contractComplement]

/-- Whenever `computeOutForestMin V v S = some (H, μ)`, `H` belongs to `forestsNoRootIn V S`, has
no outgoing arcs outside `S`, and satisfies `subsetWeight v H S = μ`, `digraphWeight v H = μ`, and
`(μ : WithTop ℝ) = outForestMin V v S`. -/
theorem computeOutForestMin_eq_some_spec [Fintype α] {V : Digraph α} {v : α → α → ℝ}
    {S : Set α} {H : Digraph α} {μ : ℝ} (h : computeOutForestMin V v S = some (H, μ)) :
    H ∈ forestsNoRootIn V S ∧
      (∀ q ∉ S, ∀ p, ¬ H.Adj q p) ∧
      subsetWeight v H S = μ ∧
      digraphWeight v H = μ ∧
      (μ : WithTop ℝ) = outForestMin V v S := by
  let _ : Fintype S := Fintype.ofFinite S
  rw [computeOutForestMin_def] at h
  change Option.map _ (chuLiuEdmonds _ _ _) = some (H, μ) at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨T, hcle, hpair⟩ := h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  obtain ⟨hT_mem, hT_min⟩ := chuLiuEdmonds_eq_some_spec hcle
  obtain ⟨hH_mem, hH_supp, hw_S, hw_tot⟩ := restoreOutForest_mem_forestsNoRootIn (v := v) hT_mem
  refine ⟨hH_mem, hH_supp, rfl, hw_tot.trans hw_S.symm, ?_⟩
  rw [hw_S, hT_min, outForestMin_eq_treeMinRooted_contractComplement]

end ContractComplement

/-! ### Section 4: Concrete Benchmark Witnesses on `Fin 3` -/

section Benchmark

private def cycleBenchDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)

private def cycleBenchWeight : Fin 3 → Fin 3 → ℝ
  | 0, 2 => 1
  | 1, 2 => 4
  | _, _ => 0

/-- Existence of a 3-vertex weighted digraph with a 2-cycle `0 ↔ 1` on which `chuLiuEdmonds`
rooted at `2` succeeds and returns a valid minimum spanning entering tree. -/
theorem exists_chuLiuEdmonds_some_fin_three :
    ∃ (W : Digraph (Fin 3)) (w : Fin 3 → Fin 3 → ℝ) (T : Digraph (Fin 3)),
      W.Adj 0 1 ∧ W.Adj 1 0 ∧
        chuLiuEdmonds W w 2 = some T ∧ T ∈ spanningTreesRootedAt W 2 := by
  let T₀ : Digraph (Fin 3) := ⟨fun u v ↦ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2)⟩
  have hT₀_le : T₀ ≤ cycleBenchDigraph := by
    rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  have hT₀_uniq : ∀ u v₁ v₂ : Fin 3, T₀.Adj u v₁ → T₀.Adj u v₂ → v₁ = v₂ := by
    rintro u v₁ v₂ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h₁, rfl⟩ | ⟨h₁, rfl⟩) <;> first | rfl | cases h₁
  have hT₀_sink : T₀.IsSink 2 := by rintro v (⟨h, _⟩ | ⟨h, _⟩) <;> cases h
  have hT₀_reach : ∀ u : Fin 3, ReflTransGen T₀.Adj u 2 := by
    intro u; fin_cases u
    · exact .single (.inr ⟨rfl, rfl⟩)
    · exact ReflTransGen.head (b := 0) (.inl ⟨rfl, rfl⟩) (.single (.inr ⟨rfl, rfl⟩))
    · exact .refl
  have hT₀_mem : T₀ ∈ spanningTreesRootedAt cycleBenchDigraph 2 :=
    ⟨hT₀_le, isInTreeRootedAt_of_sink_reach hT₀_uniq hT₀_sink hT₀_reach⟩
  have hne : spanningTreesRootedAt cycleBenchDigraph 2 ≠ ∅ :=
    Set.nonempty_iff_ne_empty.mp ⟨T₀, hT₀_mem⟩
  have hsome : (chuLiuEdmonds cycleBenchDigraph cycleBenchWeight 2).isSome := by
    rw [Option.isSome_iff_ne_none, ne_eq, chuLiuEdmonds_eq_none_iff_spanningTreesRootedAt_eq_empty]
    exact hne
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hsome
  exact ⟨cycleBenchDigraph, cycleBenchWeight, T, .inl ⟨rfl, rfl⟩, .inr (.inl ⟨rfl, rfl⟩), hT,
    (chuLiuEdmonds_eq_some_spec hT).1⟩

/-- On the empty digraph on `Fin 3`, `chuLiuEdmonds` returns `none`. -/
theorem chuLiuEdmonds_bot_fin_three :
    chuLiuEdmonds (⊥ : Digraph (Fin 3)) (fun _ _ ↦ 0) 2 = none := by
  rw [chuLiuEdmonds_eq_none_iff_spanningTreesRootedAt_eq_empty, Set.eq_empty_iff_forall_notMem]
  rintro T ⟨hTbot, hT⟩
  rcases reflTransGen_iff_eq_or_transGen.mp ((isInTreeRootedAt_iff.mp hT).2 0) with heq | htr
  · cases heq
  · obtain ⟨v, h0v, -⟩ := TransGen.head'_iff.mp htr
    exact hTbot h0v

/-- Existence of a 3-vertex weighted digraph on which `computeOutForestMin` on `{0, 1}` succeeds
and returns an attaining rootless-on-`{0, 1}` forest. -/
theorem exists_computeOutForestMin_some_fin_three :
    ∃ (V : Digraph (Fin 3)) (v : Fin 3 → Fin 3 → ℝ),
      (computeOutForestMin V v ({0, 1} : Set (Fin 3))).isSome := by
  refine ⟨cycleBenchDigraph, cycleBenchWeight, ?_⟩
  rw [isSome_computeOutForestMin_iff, lt_top_iff_ne_top, ne_eq, outForestMin_eq_top_iff]
  let T₀ : Digraph (Fin 3) := ⟨fun u w ↦ (u = 1 ∧ w = 0) ∨ (u = 0 ∧ w = 2)⟩
  have hT₀_le : T₀ ≤ cycleBenchDigraph := by
    rintro u w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact .inr (.inl ⟨rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  have hT₀_uniq : ∀ u v₁ v₂ : Fin 3, T₀.Adj u v₁ → T₀.Adj u v₂ → v₁ = v₂ := by
    rintro u v₁ v₂ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨h₁, rfl⟩ | ⟨h₁, rfl⟩) <;> first | rfl | cases h₁
  have hT₀_sink : T₀.IsSink 2 := by rintro w (⟨h, _⟩ | ⟨h, _⟩) <;> cases h
  have hT₀_reach : ∀ u : Fin 3, ReflTransGen T₀.Adj u 2 := by
    intro u; fin_cases u
    · exact .single (.inr ⟨rfl, rfl⟩)
    · exact ReflTransGen.head (b := 0) (.inl ⟨rfl, rfl⟩) (.single (.inr ⟨rfl, rfl⟩))
    · exact .refl
  have hT₀_tree : IsInTreeRootedAt T₀ 2 :=
    isInTreeRootedAt_of_sink_reach hT₀_uniq hT₀_sink hT₀_reach
  refine Set.nonempty_iff_ne_empty.mp ⟨T₀, hT₀_le, hT₀_tree.isInForest, ?_⟩
  rw [hT₀_tree.inRootSet_eq_singleton, Set.disjoint_singleton_left]
  simp

end Benchmark

end Papers.arxiv_2502_05946

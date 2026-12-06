module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Bousquet, Daniel W. Cranston, "A
   Linear Kernel for Independent Set Reconfiguration in Planar Graphs", arXiv:2506.03319 (v2),
   https://arxiv.org/abs/2506.03319. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_03319.GeneralC1C3

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# General $K_{3,r}$-Minor-Free Kernel Construction and $\mathcal{C}_2'$ Size Bound

Formalizes Construction `\label{G'const}`, Proposition (L497--499), Remark `\label{rem:allgraal}`,
and Lemma `\label{lem:minor2vertices}` of Section 2.3 of Nicolas Bousquet and Daniel W. Cranston,
*A Linear Kernel for Independent Set Reconfiguration in Planar Graphs* (`arXiv:2506.03319v2`),
strictly under standard Lean axioms.

## Main definitions

- `IsBigTwoClass`, `IsHelpful`, `bigTwoClassKeys`, `bigClassC2`, `generalRawIndepSet`,
  `keptInBigClass`, `generalKernelSet`, `generalHelpfulSet`.

## Main results

- `tokenJumpReachableWithin_of_isHelpful`: Remark `rem:allgraal`.
- `lem_minor2vertices`, `card_pair_neighbors_in_other_twoClass_le`: Lemma `lem:minor2vertices` and
  its pair-neighborhood corollary.
- `subset_generalKernelSet_nonC2`, `card_generalKernelSet_classC2_le`: Construction `G'const` and
  Proposition (L497--499).

## Source correspondence

Citing `linear-kernel-planar-SIDMA-revised2.tex`
(`arXiv:2506.03319v2`):
- Section 2.3 (`C2:sec`, L473--530): Construction `G'const`, Proposition L497, Remark
  `rem:allgraal`, Lemma `lem:minor2vertices`.
-/

public section

namespace Papers.arxiv_2506_03319

open PaperLib PaperLib.SimpleGraph _root_.SimpleGraph Finset

/-! ### 1. Big $2$-Classes, Helpful Independent Sets, and Remark `rem:allgraal` -/

section BigClassesAndHelpful

variable {V : Type*}

/-- A $2$-class $\mathcal{C}_Y$ is *big* if $Y \in \mathrm{twoClassKeys}(G, X)$ and
$|\mathcal{C}_Y| \ge c (2 r - 1) + 1$. -/
def IsBigTwoClass [Fintype V] [DecidableEq V] (c r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) : Prop :=
  Y ∈ twoClassKeys G X ∧ c * (2 * r - 1) + 1 ≤ (projClass G X Y).card

/-- Explicit unfolding of `IsBigTwoClass`. -/
theorem isBigTwoClass_def [Fintype V] [DecidableEq V] (c r : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] (X Y : Finset V) :
    IsBigTwoClass c r G X Y =
      (Y ∈ twoClassKeys G X ∧ c * (2 * r - 1) + 1 ≤ (projClass G X Y).card) := by rfl

/-- Characterization of `IsBigTwoClass`. -/
@[simp, grind =]
theorem isBigTwoClass_iff [Fintype V] [DecidableEq V] {c r : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Finset V} :
    IsBigTwoClass c r G X Y ↔
      Y ∈ twoClassKeys G X ∧ c * (2 * r - 1) + 1 ≤ (projClass G X Y).card := by rfl

/-- Every big $2$-class has its key pair in `twoClassKeys G X`. -/
theorem IsBigTwoClass.mem_twoClassKeys [Fintype V] [DecidableEq V] {c r : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Finset V} (h : IsBigTwoClass c r G X Y) :
    Y ∈ twoClassKeys G X := h.1

/-- Every big $2$-class has cardinality at least `c * (2 * r - 1) + 1`. -/
theorem IsBigTwoClass.card_ge [Fintype V] [DecidableEq V] {c r : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {X Y : Finset V} (h : IsBigTwoClass c r G X Y) :
    c * (2 * r - 1) + 1 ≤ (projClass G X Y).card := h.2

/-- A vertex set `J` is *helpful* (relative to `I` and `k`) if `I` is independent, `J ⊆ I`, and
`|J| = k`. -/
def IsHelpful (G : SimpleGraph V) (I J : Finset V) (k : ℕ) : Prop :=
  G.IsIndepSet (I : Set V) ∧ J ⊆ I ∧ J.card = k

/-- Explicit unfolding of `IsHelpful`. -/
theorem isHelpful_def (G : SimpleGraph V) (I J : Finset V) (k : ℕ) :
    IsHelpful G I J k = (G.IsIndepSet (I : Set V) ∧ J ⊆ I ∧ J.card = k) := by rfl

/-- Characterization of `IsHelpful`. -/
@[simp, grind =]
theorem isHelpful_iff {G : SimpleGraph V} {I J : Finset V} {k : ℕ} :
    IsHelpful G I J k ↔ G.IsIndepSet (I : Set V) ∧ J ⊆ I ∧ J.card = k := by rfl

/-- **Remark `rem:allgraal`**: any two helpful independent sets relative to a common independent
set `I` are token-jump reachable within `I`. -/
theorem tokenJumpReachableWithin_of_isHelpful {G : SimpleGraph V} {I J₁ J₂ : Finset V} {k : ℕ}
    (h₁ : IsHelpful G I J₁ k) (h₂ : IsHelpful G I J₂ k) :
    TokenJumpReachableWithin G (I : Set V) J₁ J₂ :=
  tokenJumpReachableWithin_of_subset_isIndepSet h₁.1 (Finset.coe_subset.mpr h₁.2.1)
    (Finset.coe_subset.mpr h₂.2.1) (h₁.2.2.trans h₂.2.2.symm)

end BigClassesAndHelpful

/-! ### 2. Lemma `lem:minor2vertices` and Neighbor Bounds -/

section MinorTwoVertices

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma `lem:minor2vertices`**: for a $2$-class $C = \mathcal{C}_Y$ (`Y.card = 2`) in a
$K_{3,r}$-minor-free graph `G`, any nonempty connected vertex subset `A` disjoint from $C \cup Y$
has at most `r - 1` neighbors in $C$. -/
theorem lem_minor2vertices {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V} {r : ℕ}
    (hminor : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G)
    (hY : Y.card = 2) {A : Set V} (hAconn : (G.induce A).Connected)
    (hAdisj : Disjoint A ((projClass G X Y ∪ Y : Finset V) : Set V))
    [DecidablePred fun v ↦ ∃ a ∈ A, G.Adj a v] :
    ((projClass G X Y).filter fun v ↦ ∃ a ∈ A, G.Adj a v).card ≤ r - 1 := by
  classical
  set N := (projClass G X Y).filter fun v ↦ ∃ a ∈ A, G.Adj a v
  suffices hlt : N.card < r by omega
  by_contra hge; push Not at hge
  obtain ⟨x, x', hxx', hYeq⟩ := Finset.card_eq_two.mp hY
  obtain ⟨N₀, hN₀_sub, hN₀_card⟩ := Finset.exists_subset_card_eq hge
  let eN : Fin r ≃ N₀ := (Fintype.equivFinOfCardEq (by simp [hN₀_card])).symm
  let B : Fin 3 ⊕ Fin r → Set V := Sum.elim
    (fun i ↦ match i with | ⟨0, _⟩ => {x} | ⟨1, _⟩ => {x'} | ⟨2, _⟩ => A) (fun j ↦ {(eN j).1})
  have hN₀ : ∀ j, (eN j).1 ∈ projClass G X Y ∧ ∃ a ∈ A, G.Adj a (eN j).1 :=
    fun j ↦ Finset.mem_filter.mp (hN₀_sub (eN j).2)
  have hxY : x ∈ Y := hYeq ▸ Finset.mem_insert_self x {x'}
  have hx'Y : x' ∈ Y := hYeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x')
  have hadjx : ∀ j, G.Adj x (eN j).1 := fun j ↦ (adj_of_mem_projClass (hN₀ j).1 hxY).symm
  have hadjx' : ∀ j, G.Adj x' (eN j).1 := fun j ↦ (adj_of_mem_projClass (hN₀ j).1 hx'Y).symm
  have hdisjU : ∀ v ∈ A, v ∉ projClass G X Y ∧ v ∉ Y := fun v hv ↦ by
    have h := Set.disjoint_left.mp hAdisj hv
    exact ⟨fun h1 ↦ h (Finset.mem_coe.mpr (Finset.mem_union_left _ h1)),
      fun h2 ↦ h (Finset.mem_coe.mpr (Finset.mem_union_right _ h2))⟩
  have hsing : ∀ v : V, (G.induce ({v} : Set V)).Connected :=
    fun v ↦ @Connected.mk _ _ Preconnected.of_subsingleton ⟨⟨v, Set.mem_singleton v⟩⟩
  refine hminor ((isMinor_iff _ _).mpr ⟨B, (isMinorModel_iff _ _ _).mpr ⟨?_, ?_, ?_, ?_⟩⟩)
  · rintro (i | j)
    · fin_cases i <;> [exact Set.singleton_nonempty x; exact Set.singleton_nonempty x';
        exact let ⟨⟨a, ha⟩⟩ := hAconn.nonempty; ⟨a, ha⟩]
    · exact Set.singleton_nonempty (eN j).1
  · rintro (i | j)
    · fin_cases i <;> [exact hsing x; exact hsing x'; exact hAconn]
    · exact hsing (eN j).1
  · rintro (i₁ | j₁) (i₂ | j₂) hne
    · fin_cases i₁ <;> fin_cases i₂ <;> [exact (hne rfl).elim;
        exact Set.disjoint_singleton.mpr hxx';
        exact Set.disjoint_singleton_left.mpr fun h ↦ (hdisjU x h).2 hxY;
        exact Set.disjoint_singleton.mpr hxx'.symm; exact (hne rfl).elim;
        exact Set.disjoint_singleton_left.mpr fun h ↦ (hdisjU x' h).2 hx'Y;
        exact Set.disjoint_singleton_right.mpr fun h ↦ (hdisjU x h).2 hxY;
        exact Set.disjoint_singleton_right.mpr fun h ↦ (hdisjU x' h).2 hx'Y; exact (hne rfl).elim]
    · fin_cases i₁ <;> [exact Set.disjoint_singleton.mpr (hadjx j₂).ne;
        exact Set.disjoint_singleton.mpr (hadjx' j₂).ne;
        exact Set.disjoint_singleton_right.mpr fun h ↦ (hdisjU _ h).1 (hN₀ j₂).1]
    · fin_cases i₂ <;> [exact Set.disjoint_singleton.mpr (hadjx j₁).ne';
        exact Set.disjoint_singleton.mpr (hadjx' j₁).ne';
        exact Set.disjoint_singleton_left.mpr fun h ↦ (hdisjU _ h).1 (hN₀ j₁).1]
    · exact Set.disjoint_singleton.mpr fun h ↦
        hne (congrArg Sum.inr (eN.injective (Subtype.ext h)))
  · rintro (i | j) (i' | j') hadj
    · simp at hadj
    · fin_cases i <;> [exact ⟨x, rfl, (eN j').1, rfl, hadjx j'⟩;
        exact ⟨x', rfl, (eN j').1, rfl, hadjx' j'⟩;
        exact let ⟨a, ha, h⟩ := (hN₀ j').2; ⟨a, ha, (eN j').1, rfl, h⟩]
    · fin_cases i' <;> [exact ⟨(eN j).1, rfl, x, rfl, (hadjx j).symm⟩;
        exact ⟨(eN j).1, rfl, x', rfl, (hadjx' j).symm⟩;
        exact let ⟨a, ha, h⟩ := (hN₀ j).2; ⟨(eN j).1, rfl, a, ha, h.symm⟩]
    · simp at hadj

/-- Any two vertices `a, b` in a $2$-class `projClass G X Y` together have at most `r - 1`
neighbors in any distinct $2$-class `projClass G X Y'` of a $K_{3,r}$-minor-free graph. -/
theorem card_pair_neighbors_in_other_twoClass_le
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y Y' : Finset V} {r : ℕ}
    (hminor : ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin r)) G)
    (hY : Y.card = 2) (hY'sub : Y' ⊆ X) (hY' : Y'.card = 2) (hne : Y ≠ Y')
    {a b : V} (ha : a ∈ projClass G X Y) (hb : b ∈ projClass G X Y) :
    ((projClass G X Y').filter fun v ↦ G.Adj a v ∨ G.Adj b v).card ≤ r - 1 := by
  classical
  have ⟨x, hxY, hxY'⟩ : ∃ x ∈ Y, x ∉ Y' := by
    by_contra! hall; exact hne (Finset.eq_of_subset_of_card_le hall (by omega))
  let A : Set V := {x, a, b}
  have hAconn : (G.induce A).Connected := by
    have hr : ∀ w : A, (G.induce A).Reachable ⟨x, Or.inl rfl⟩ w := by
      rintro ⟨w, rfl | rfl | rfl⟩ <;> [exact .refl _;
        exact Adj.reachable (adj_of_mem_projClass ha hxY).symm;
        exact Adj.reachable (adj_of_mem_projClass hb hxY).symm]
    exact @Connected.mk _ _ (fun u v ↦ (hr u).symm.trans (hr v)) ⟨⟨x, Or.inl rfl⟩⟩
  have hAdisj : Disjoint A ((projClass G X Y' ∪ Y' : Finset V) : Set V) :=
    Set.disjoint_left.mpr fun v hvA hvU ↦ by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hvU) with h | h
      · rcases hvA with rfl | rfl | rfl
        · exact (mem_projClass_iff.mp h).1
            (xNbr_subset G X a ((mem_projClass_iff.mp ha).2.symm ▸ hxY))
        · exact Finset.disjoint_left.mp (disjoint_projClass hne) ha h
        · exact Finset.disjoint_left.mp (disjoint_projClass hne) hb h
      · rcases hvA with rfl | rfl | rfl
        · exact hxY' h
        · exact (mem_projClass_iff.mp ha).1 (hY'sub h)
        · exact (mem_projClass_iff.mp hb).1 (hY'sub h)
  refine (Finset.card_le_card fun v hv ↦ ?_).trans (lem_minor2vertices hminor hY' hAconn hAdisj)
  obtain ⟨hvC, hdisj⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hvC, hdisj.elim (fun h ↦ ⟨a, Or.inr (Or.inl rfl), h⟩)
    (fun h ↦ ⟨b, Or.inr (Or.inr rfl), h⟩)⟩

end MinorTwoVertices

/-! ### 3. Construction `G'const` and Proposition (L479) -/

section SmallHelpers

variable {V : Type*}

/-- Cardinality upper bound for a finite `biUnion` with uniformly bounded fiber sizes. -/
private lemma card_biUnion_le_mul {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    (b : ℕ) (hb : ∀ x ∈ s, (f x).card ≤ b) : (s.biUnion f).card ≤ s.card * b :=
  Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum hb).trans (by rw [Finset.sum_const, smul_eq_mul]))

/-- Extract an `m`-element independent subset of `A` from a `c`-coloring whenever
`A.card ≤ c * n → m ≤ n`. -/
theorem exists_subset_isIndepSet_card_eq_of_colorable
    {G : SimpleGraph V} {c m : ℕ} (hcol : G.Colorable c) {A : Finset V}
    (hcard : ∀ n : ℕ, A.card ≤ c * n → m ≤ n) :
    ∃ I : Finset V, I ⊆ A ∧ G.IsIndepSet (I : Set V) ∧ I.card = m := by
  classical
  obtain ⟨C⟩ := hcol
  obtain ⟨J, hJind, hJcard⟩ := exists_isIndepSet_mul_card_ge_of_colorable
    (⟨C.comp (Embedding.induce (A : Set V)).toHom⟩ : (G.induce (A : Set V)).Colorable c)
  have hm_le : m ≤ J.card := hcard J.card ((Fintype.card_coe A) ▸ hJcard)
  let I₀ : Finset V := J.map (Function.Embedding.subtype (· ∈ (A : Set V)))
  obtain ⟨I, hIsub', hIcard⟩ :=
    Finset.exists_subset_card_eq (by simpa [I₀] using hm_le : m ≤ I₀.card)
  refine ⟨I, fun v hv ↦ ?_, fun u hu v hv hne hadj ↦ ?_, hIcard⟩
  · obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp (hIsub' hv); exact u.2
  · obtain ⟨u', hu', rfl⟩ := Finset.mem_map.mp (hIsub' hu)
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp (hIsub' hv)
    exact hJind hu' hv' (fun h ↦ hne (congrArg Subtype.val h)) hadj

end SmallHelpers

section GeneralKernelConstruction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The $2$-class key pairs whose projection class is big. -/
def bigTwoClassKeys (c r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : Finset (Finset V) :=
  (twoClassKeys G X).filter fun Y ↦ c * (2 * r - 1) + 1 ≤ (projClass G X Y).card

/-- Explicit unfolding of `bigTwoClassKeys`. -/
theorem bigTwoClassKeys_def (c r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    bigTwoClassKeys c r G X =
      (twoClassKeys G X).filter fun Y ↦ c * (2 * r - 1) + 1 ≤ (projClass G X Y).card := by rfl

/-- The union of all big $2$-classes. -/
def bigClassC2 (c r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : Finset V :=
  (bigTwoClassKeys c r G X).biUnion (projClass G X)

/-- Explicit unfolding of `bigClassC2`. -/
theorem bigClassC2_def (c r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    bigClassC2 c r G X = (bigTwoClassKeys c r G X).biUnion (projClass G X) := by rfl

/-- Membership characterization of `bigClassC2`. -/
@[simp, grind =]
theorem mem_bigClassC2_iff {c r : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj] {X : Finset V}
    {v : V} : v ∈ bigClassC2 c r G X ↔ ∃ Y ∈ bigTwoClassKeys c r G X, v ∈ projClass G X Y := by
  simp [bigClassC2]

private def smallTwoClassKeys (c r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : Finset (Finset V) :=
  (twoClassKeys G X).filter fun Y ↦ ¬ c * (2 * r - 1) + 1 ≤ (projClass G X Y).card

private def smallClassC2 (c r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : Finset V :=
  (smallTwoClassKeys c r G X).biUnion (projClass G X)

/-- Membership characterization of `bigTwoClassKeys`. -/
@[simp, grind =]
theorem mem_bigTwoClassKeys_iff {c r : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} : Y ∈ bigTwoClassKeys c r G X ↔ IsBigTwoClass c r G X Y := by
  simp [bigTwoClassKeys, isBigTwoClass_iff]

private lemma card_smallClassC2_le (c r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) :
    (smallClassC2 c r G X).card ≤ (smallTwoClassKeys c r G X).card * (c * (2 * r - 1)) :=
  card_biUnion_le_mul _ _ _ fun _ hY ↦ by have := (Finset.mem_filter.mp hY).2; omega

private lemma classC2_eq_big_union_small (c r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : classC2 G X = bigClassC2 c r G X ∪ smallClassC2 c r G X := by
  ext v; simp only [classC2_eq_biUnion, bigClassC2, smallClassC2, Finset.mem_union,
    Finset.mem_biUnion, bigTwoClassKeys, smallTwoClassKeys, Finset.mem_filter]
  refine ⟨fun ⟨Y, hY, hv⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨Y, ⟨hY, _⟩, hv⟩ ↦ ⟨Y, hY, hv⟩)
    fun ⟨Y, ⟨hY, _⟩, hv⟩ ↦ ⟨Y, hY, hv⟩⟩
  by_cases hbig : c * (2 * r - 1) + 1 ≤ (projClass G X Y).card
  · exact Or.inl ⟨Y, ⟨hY, hbig⟩, hv⟩
  · exact Or.inr ⟨Y, ⟨hY, hbig⟩, hv⟩

private lemma disjoint_bigClassC2_smallClassC2 (c r : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : Disjoint (bigClassC2 c r G X) (smallClassC2 c r G X) :=
  Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦ by
    obtain ⟨Y₁, hY₁, hvY₁⟩ := Finset.mem_biUnion.mp hv₁
    obtain ⟨Y₂, hY₂, hvY₂⟩ := Finset.mem_biUnion.mp hv₂
    exact Finset.disjoint_left.mp (disjoint_projClass
      fun h : Y₁ = Y₂ ↦ (Finset.mem_filter.mp hY₂).2 (h ▸ (Finset.mem_filter.mp hY₁).2)) hvY₁ hvY₂

/-- Global independent set `I_raw ⊆ bigClassC2` of size `numTwoClasses G X * (2 * r) + k` used in
Construction `G'const` (selecting `I` inside big $2$-classes at threshold `2 * r` avoids
small-class vertices in `I` while achieving the exact stated bound). -/
noncomputable def generalRawIndepSet (c r k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : Finset V :=
  if h : ∃ I : Finset V, I ⊆ bigClassC2 c r G X ∧ G.IsIndepSet (I : Set V) ∧
      I.card = numTwoClasses G X * (2 * r) + k then h.choose else ∅

/-- Subset retained in a big $2$-class `projClass G X Y` during Construction `G'const`. -/
noncomputable def keptInBigClass (c r k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) : Finset V :=
  let I := generalRawIndepSet c r k G X
  if 2 * r ≤ (projClass G X Y ∩ I).card then projClass G X Y ∩ I
  else if h : ∃ A : Finset V, A ⊆ projClass G X Y ∧ G.IsIndepSet (A : Set V) ∧ A.card = 2 * r
    then h.choose else ∅

/-- **Construction `G'const`** (reduced vertex set `S = V(G')`): if
$|\mathcal{C}_2| \le c (N_2(G) (4 r - 1) + k)$, keep all vertices; otherwise keep everything
outside big $2$-classes together with `keptInBigClass` in each big $2$-class. -/
noncomputable def generalKernelSet (c r k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : Finset V :=
  if (classC2 G X).card ≤ c * (numTwoClasses G X * (4 * r - 1) + k) then Finset.univ
  else (Finset.univ \ bigClassC2 c r G X) ∪
    (bigTwoClassKeys c r G X).biUnion (keptInBigClass c r k G X)

/-- Explicit unfolding of `generalKernelSet`. -/
theorem generalKernelSet_def (c r k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    generalKernelSet c r k G X =
      if (classC2 G X).card ≤ c * (numTwoClasses G X * (4 * r - 1) + k) then Finset.univ
      else (Finset.univ \ bigClassC2 c r G X) ∪
        (bigTwoClassKeys c r G X).biUnion (keptInBigClass c r k G X) := by rfl

/-- Surviving global independent set `I_kept` after step (5b) of Construction `G'const`. -/
noncomputable def generalHelpfulSet (c r k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : Finset V :=
  let I := generalRawIndepSet c r k G X
  ((bigTwoClassKeys c r G X).filter fun Y ↦ 2 * r ≤ (projClass G X Y ∩ I).card).biUnion
    fun Y ↦ projClass G X Y ∩ I

/-- Explicit unfolding of `generalHelpfulSet`. -/
theorem generalHelpfulSet_def (c r k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    generalHelpfulSet c r k G X =
      ((bigTwoClassKeys c r G X).filter fun Y ↦
          2 * r ≤ (projClass G X Y ∩ generalRawIndepSet c r k G X).card).biUnion
        fun Y ↦ projClass G X Y ∩ generalRawIndepSet c r k G X := by rfl

private lemma sdiff_bigClassC2_subset_generalKernelSet (c r k : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) :
    Finset.univ \ bigClassC2 c r G X ⊆ generalKernelSet c r k G X := by
  rw [generalKernelSet_def]
  split_ifs <;> [exact Finset.subset_univ _; exact Finset.subset_union_left]

/-- Every vertex set disjoint from `bigClassC2` is retained in `generalKernelSet`. -/
theorem subset_generalKernelSet_of_disjoint_big {c r k : ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {X A : Finset V} (hdisj : Disjoint A (bigClassC2 c r G X)) :
    (A : Set V) ⊆ (generalKernelSet c r k G X : Set V) :=
  Finset.coe_subset.mpr (Finset.Subset.trans
    (fun w hw ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, Finset.disjoint_left.mp hdisj hw⟩)
    (sdiff_bigClassC2_subset_generalKernelSet c r k G X))

/-- `generalKernelSet` preserves $X \cup \mathcal{C}_1 \cup \mathcal{C}_3$. -/
theorem subset_generalKernelSet_nonC2 (c r k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) :
    X ∪ classC1 G X ∪ classC3 G X ⊆ generalKernelSet c r k G X := by
  refine Finset.Subset.trans ?_ (sdiff_bigClassC2_subset_generalKernelSet c r k G X)
  intro v hv; refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hbig ↦ ?_⟩
  obtain ⟨Y, hY, hvY⟩ := Finset.mem_biUnion.mp hbig
  have hdeg : (xNbr G X v).card = 2 := by
    rw [(mem_projClass_iff.mp hvY).2, (mem_twoClassKeys_iff.mp (Finset.mem_filter.mp hY).1).2.1]
  simp only [Finset.mem_union, mem_classC1_iff, mem_classC3_iff] at hv
  rcases hv with (hv' | ⟨_, h1⟩) | ⟨_, h3⟩ <;>
    [exact (mem_projClass_iff.mp hvY).1 hv'; omega; omega]

/-- `generalHelpfulSet` is a subset of `generalRawIndepSet`. -/
theorem generalHelpfulSet_subset_raw (c r k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj]
    (X : Finset V) : generalHelpfulSet c r k G X ⊆ generalRawIndepSet c r k G X := fun _ hv ↦ by
  rw [generalHelpfulSet_def] at hv
  obtain ⟨_, _, hv'⟩ := Finset.mem_biUnion.mp hv; exact (Finset.mem_inter.mp hv').2

/-- `generalHelpfulSet` is contained in `generalKernelSet`. -/
theorem generalHelpfulSet_subset_generalKernelSet (c r k : ℕ) (G : SimpleGraph V)
    [DecidableRel G.Adj] (X : Finset V) :
    generalHelpfulSet c r k G X ⊆ generalKernelSet c r k G X := by
  rw [generalKernelSet_def]; split_ifs
  · exact Finset.subset_univ _
  · intro v hv; rw [generalHelpfulSet_def] at hv
    obtain ⟨Y, hYfilt, hvY⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hYbig, hge⟩ := Finset.mem_filter.mp hYfilt
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Y, hYbig, ?_⟩)
    simp only [keptInBigClass, hge, ↓reduceIte]; exact hvY

private lemma two_le_of_colorable_of_large {c r k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} (hcol : G.Colorable c)
    (hlarge : ¬ (classC2 G X).card ≤ c * (numTwoClasses G X * (4 * r - 1) + k)) : 2 ≤ c := by
  by_contra hlt; obtain ⟨C⟩ := hcol
  rcases Nat.eq_zero_or_pos c with rfl | hcpos
  · have : IsEmpty V := ⟨fun v ↦ (C v).elim0⟩
    rw [Finset.eq_empty_of_isEmpty (classC2 G X)] at hlarge; simp at hlarge
  · have hc1 : c = 1 := by omega
    subst hc1
    have hempty : classC2 G X = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv ↦ by
      have h2 := (mem_classC2_iff.mp hv).2
      have h0 : xNbr G X v = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
        C.valid (mem_xNbr_iff.mp hx).2 (Subsingleton.elim (C v) (C x))
      rw [h0, Finset.card_empty] at h2; omega
    rw [hempty] at hlarge; simp at hlarge

/-- Specification of `generalRawIndepSet` in the large-`C₂` regime. -/
theorem generalRawIndepSet_spec {c r k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} (hcol : G.Colorable c) (hr : 1 ≤ r)
    (hlarge : ¬ (classC2 G X).card ≤ c * (numTwoClasses G X * (4 * r - 1) + k)) :
    let I := generalRawIndepSet c r k G X
    I ⊆ bigClassC2 c r G X ∧ G.IsIndepSet (I : Set V) ∧
      I.card = numTwoClasses G X * (2 * r) + k := by
  have hc2 : 2 ≤ c := two_le_of_colorable_of_large hcol hlarge
  have hpart : (classC2 G X).card = (bigClassC2 c r G X).card + (smallClassC2 c r G X).card := by
    rw [classC2_eq_big_union_small c r G X,
      Finset.card_union_of_disjoint (disjoint_bigClassC2_smallClassC2 c r G X)]
  have hkeys : (smallTwoClassKeys c r G X).card ≤ numTwoClasses G X := by
    rw [numTwoClasses_def]; exact Finset.card_le_card (Finset.filter_subset _ _)
  have hsmall_le : (smallClassC2 c r G X).card ≤ c * (numTwoClasses G X * (2 * r - 1)) :=
    ((card_smallClassC2_le c r G X).trans (Nat.mul_le_mul_right _ hkeys)).trans_eq (by ring)
  have hsplit : c * (numTwoClasses G X * (4 * r - 1) + k) =
      c * (numTwoClasses G X * (2 * r - 1)) + c * (numTwoClasses G X * (2 * r) + k) := by
    rw [show 4 * r - 1 = (2 * r - 1) + 2 * r by omega]; ring
  have hex : ∃ I : Finset V, I ⊆ bigClassC2 c r G X ∧ G.IsIndepSet (I : Set V) ∧
      I.card = numTwoClasses G X * (2 * r) + k :=
    exists_subset_isIndepSet_card_eq_of_colorable hcol fun n hn ↦
      Nat.le_of_mul_le_mul_left (by omega : c * _ ≤ c * n) (by omega)
  simpa only [generalRawIndepSet, hex, ↓reduceDIte] using hex.choose_spec

/-- Specification of `keptInBigClass` in the large-`C₂` regime. -/
theorem keptInBigClass_spec {c r k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} (hcol : G.Colorable c) (hr : 1 ≤ r) (hbig : IsBigTwoClass c r G X Y)
    (hlarge : ¬ (classC2 G X).card ≤ c * (numTwoClasses G X * (4 * r - 1) + k)) :
    let K := keptInBigClass c r k G X Y
    K ⊆ projClass G X Y ∧ G.IsIndepSet (K : Set V) ∧ 2 * r ≤ K.card := by
  have hraw := generalRawIndepSet_spec (k := k) hcol hr hlarge
  simp only [keptInBigClass]; split_ifs with hge hex
  · exact ⟨Finset.inter_subset_left,
      hraw.2.1.mono (Finset.coe_subset.mpr Finset.inter_subset_right), hge⟩
  · exact ⟨hex.choose_spec.1, hex.choose_spec.2.1, hex.choose_spec.2.2.ge⟩
  · exfalso; refine hex (exists_subset_isIndepSet_card_eq_of_colorable hcol fun n hn ↦ ?_)
    have := Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le (Nat.lt_succ_self _) (hbig.2.trans hn))
    omega

/-- When a big $2$-class contains at least `2 * r` vertices of `generalRawIndepSet`,
`keptInBigClass` retains precisely `projClass G X Y ∩ generalRawIndepSet c r k G X`. -/
theorem keptInBigClass_eq_inter_of_ge {c r k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {X Y : Finset V} (hge : 2 * r ≤ (projClass G X Y ∩ generalRawIndepSet c r k G X).card) :
    keptInBigClass c r k G X Y = projClass G X Y ∩ generalRawIndepSet c r k G X := by
  simp [keptInBigClass, hge]

/-- **Proposition (L479--481)**: in Construction `G'const`, the reduced $\mathcal{C}_2$ part
`generalKernelSet c r k G X ∩ classC2 G X` has cardinality at most
`c * (numTwoClasses G X * (4 * r - 1) + k)`. -/
theorem card_generalKernelSet_classC2_le {c r k : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {X : Finset V} (hcol : G.Colorable c) (hr : 1 ≤ r) :
    (generalKernelSet c r k G X ∩ classC2 G X).card ≤
      c * (numTwoClasses G X * (4 * r - 1) + k) := by
  rw [generalKernelSet_def]; split_ifs with hsmall
  · simpa using hsmall
  · have hc2 : 2 ≤ c := two_le_of_colorable_of_large hcol hsmall
    have hraw := generalRawIndepSet_spec (k := k) hcol hr hsmall
    set I := generalRawIndepSet c r k G X; set B := bigTwoClassKeys c r G X
    set Blo := B.filter fun Y ↦ ¬ 2 * r ≤ (projClass G X Y ∩ I).card
    have hcover :
        ((Finset.univ \ bigClassC2 c r G X) ∪ B.biUnion (keptInBigClass c r k G X)) ∩
            classC2 G X ⊆
          smallClassC2 c r G X ∪ Blo.biUnion (keptInBigClass c r k G X) ∪ I := by
      intro v hv; obtain ⟨hvS, hvC2⟩ := Finset.mem_inter.mp hv
      rcases Finset.mem_union.mp hvS with hvnotbig | hvkept
      · rw [classC2_eq_big_union_small c r G X] at hvC2
        exact Finset.mem_union_left _ (Finset.mem_union_left _
          ((Finset.mem_union.mp hvC2).resolve_left (Finset.mem_sdiff.mp hvnotbig).2))
      · obtain ⟨Y, hYB, hvK⟩ := Finset.mem_biUnion.mp hvkept
        by_cases hge : 2 * r ≤ (projClass G X Y ∩ I).card
        · simp only [keptInBigClass, show generalRawIndepSet c r k G X = I from rfl, hge,
            ↓reduceIte] at hvK
          exact Finset.mem_union_right _ (Finset.mem_inter.mp hvK).2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨Y, Finset.mem_filter.mpr ⟨hYB, hge⟩, hvK⟩))
    have hBlo_card : (Blo.biUnion (keptInBigClass c r k G X)).card ≤
        Blo.card * (c * (2 * r - 1)) := card_biUnion_le_mul _ _ _ fun Y hY ↦ by
      have hnot : ¬ 2 * r ≤ (projClass G X Y ∩ I).card := (Finset.mem_filter.mp hY).2
      have hKle : (keptInBigClass c r k G X Y).card ≤ 2 * r := by
        simp only [keptInBigClass, show generalRawIndepSet c r k G X = I from rfl, hnot, ↓reduceIte]
        split_ifs with hex <;> [exact hex.choose_spec.2.2.le; exact Nat.zero_le _]
      exact hKle.trans ((show 2 * r ≤ 2 * (2 * r - 1) by omega).trans (Nat.mul_le_mul_right _ hc2))
    have hkeys_le : (smallTwoClassKeys c r G X).card + Blo.card ≤ numTwoClasses G X := by
      have hdisj : Disjoint (smallTwoClassKeys c r G X) Blo :=
        Finset.disjoint_left.mpr fun Y h1 h2 ↦
          (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2
      rw [← Finset.card_union_of_disjoint hdisj, numTwoClasses_def]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
    have hcard_le := (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    have hsum1 : (smallClassC2 c r G X).card + (Blo.biUnion (keptInBigClass c r k G X)).card ≤
        numTwoClasses G X * (c * (2 * r - 1)) :=
      ((Nat.add_le_add (card_smallClassC2_le c r G X) hBlo_card).trans_eq
        (Nat.add_mul _ _ _).symm).trans (Nat.mul_le_mul_right _ hkeys_le)
    have hI_le : I.card ≤ c * (numTwoClasses G X * (2 * r) + k) :=
      hraw.2.2 ▸ Nat.le_mul_of_pos_left _ (by omega)
    have h4 : (2 * r - 1) + 2 * r = 4 * r - 1 := by omega
    calc (((Finset.univ \ bigClassC2 c r G X) ∪ B.biUnion (keptInBigClass c r k G X)) ∩
            classC2 G X).card
        ≤ numTwoClasses G X * (c * (2 * r - 1)) + c * (numTwoClasses G X * (2 * r) + k) := by omega
      _ = c * (numTwoClasses G X * ((2 * r - 1) + 2 * r) + k) := by ring
      _ = c * (numTwoClasses G X * (4 * r - 1) + k) := by rw [h4]

end GeneralKernelConstruction


end Papers.arxiv_2506_03319

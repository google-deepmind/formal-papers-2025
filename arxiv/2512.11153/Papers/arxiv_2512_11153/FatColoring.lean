module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Saeed Shaebani,
"Concerning FAT Colorings of Graphs", arXiv:2512.11153 (v1),
https://arxiv.org/abs/2512.11153. Original paper copyright (c) 2025 Saeed Shaebani,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2512_11153.Prerequisites.Combinatorics.SimpleGraph.FairTolerantColoring
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Setoid.Partition

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fair and Tolerant (FAT) Graph Colorings

This module formalizes under standard Lean axioms the introductory theory, parameter identities,
extremal examples, Question 1, and Remarks 1 and 2
from Section 1 and the start of Section 2 of Saeed Shaebani, *Concerning FAT Colorings of Graphs*
(`Fat_Alpha_Less_Than.tex`, `arXiv:2512.11153v1`), built directly on
the canonical `SimpleGraph.neighborInterCard`, `SimpleGraph.IsFairTolerantColoringWith`,
`SimpleGraph.IsFairTolerantColoring`, `SimpleGraph.IsFairTolerantColorable`, and
`SimpleGraph.fatChromaticNumber` definitions:

1. **Color-class partition correspondence (Section 1, lines 151–156)**:
   equivalence between `(Setoid.ker c).classes` and the nonempty color classes
   `{S : Set V | S.Nonempty ∧ ∃ r : C, S = c ⁻¹' {r}}`, and realization of any partition
   `Setoid.IsPartition P` by a surjective vertex coloring.
2. **FAT $k$-colorability with fixed parameters (`IsFairTolerantColorableWith`)**:
   definition, `@[simp, grind =]` characterization, arbitrary finite color-set equivalence, graph
   isomorphism invariance, locally finite degree and regular-graph characterizations, and recall of
   `SimpleGraph.IsFairTolerantColorable`.
3. **Parameter identities and canonical $1$-coloring (Section 1, lines 181–196; Section 2,
   lines 202–208)**:
   $\beta + (k - 1)\alpha = 1$ whenever a vertex has positive degree or `G.edgeSet.Nonempty`,
   $\alpha \le 1 / (k - 1)$ for $k > 1$, the canonical FAT $1$-coloring with $(\alpha, \beta) =
   (0, 1)$, and attainment of `G.fatChromaticNumber` as the greatest element of
   `{k : ℕ | G.IsFairTolerantColorable k}` on finite nonempty graphs.
4. **Complete graph $K_k$, edgeless graph $\overline{K}_k$, Question 1, and rationality at
positive minimum degree**:
   singleton colorings of $K_k$ ($\alpha = 1 / (k - 1)$, $\beta = 0$) and $\overline{K}_k$
   (`⊥` and `(⊤ : SimpleGraph (Fin k))ᶜ` for all $\alpha, \beta \in [0, 1]$), the affirmative
   answer to `\label{Q7}` via $\overline{K}_k$, rationality $\alpha, \beta \in \mathbb{Q}$ when
   $k > 1$ and $\delta(G) > 0$, and an unconditional non-degenerate witness on $K_3$.

## Main declarations

* `Papers.arxiv_2512_11153.classes_ker_eq_nonempty_preimages`,
  `Papers.arxiv_2512_11153.isPartition_nonempty_preimages`,
  `Papers.arxiv_2512_11153.exists_surjective_coloring_of_isPartition`
* `Papers.arxiv_2512_11153.IsFairTolerantColorableWith`,
  `Papers.arxiv_2512_11153.isFairTolerantColorableWith_def`,
  `Papers.arxiv_2512_11153.isFairTolerantColorableWith_iff`,
  `Papers.arxiv_2512_11153.isFairTolerantColorableWith_iff_exists_color_set`,
  `Papers.arxiv_2512_11153.Iso.isFairTolerantColorableWith_iff`,
  `Papers.arxiv_2512_11153.IsFairTolerantColorableWith.isFairTolerantColorable`
* `Papers.arxiv_2512_11153.isFairTolerantColoringWith_iff_degree`,
  `Papers.arxiv_2512_11153.isRegularOfDegree_isFairTolerantColoringWith_iff`
* `Papers.arxiv_2512_11153.beta_add_mul_alpha_eq_one_of_pos_degree`,
  `Papers.arxiv_2512_11153.beta_add_mul_alpha_eq_one_of_edgeSet_nonempty`,
  `Papers.arxiv_2512_11153.alpha_le_one_div_of_edgeSet_nonempty`
* `Papers.arxiv_2512_11153.isFairTolerantColorableWith_one`,
  `Papers.arxiv_2512_11153.isGreatest_isFairTolerantColorable_fatChromaticNumber`,
  `Papers.arxiv_2512_11153.one_le_fatChromaticNumber`,
  `Papers.arxiv_2512_11153.fatChromaticNumber_le_natCard`
* `Papers.arxiv_2512_11153.isFairTolerantColoringWith_top_id`,
  `Papers.arxiv_2512_11153.isFairTolerantColorableWith_top`,
  `Papers.arxiv_2512_11153.fatChromaticNumber_top`
* `Papers.arxiv_2512_11153.isFairTolerantColoringWith_bot_id`,
  `Papers.arxiv_2512_11153.isFairTolerantColorableWith_bot`,
  `Papers.arxiv_2512_11153.isFairTolerantColorableWith_compl_top`,
  `Papers.arxiv_2512_11153.question1_affirmative`
* `Papers.arxiv_2512_11153.exists_eq_div_ncard_of_pos`,
  `Papers.arxiv_2512_11153.exists_eq_div_degree_of_minDegree_pos`,
  `Papers.arxiv_2512_11153.mem_range_ratCast_of_minDegree_pos`,
  `Papers.arxiv_2512_11153.remark2_witness_nondegenerate`

## Source correspondence

Corresponds to Section 1 and the introductory results, Question 1, and Remarks 1–2 of Section 2 in
`Fat_Alpha_Less_Than.tex` (`arXiv:2512.11153v1`):

* Section 1, lines 151–156 (nonempty color classes and partitions of $V(G)$):
  `classes_ker_eq_nonempty_preimages`, `isPartition_nonempty_preimages`,
  `classes_ker_eq_range_preimage_of_surjective`, `isPartition_range_preimage_of_surjective`,
  `exists_surjective_coloring_of_isPartition`.
* Section 1, lines 158–178 ($e(v, S) := |S \cap N(v)|$ and FAT $k$-colorings):
  `SimpleGraph.neighborInterCard`, `SimpleGraph.IsFairTolerantColoringWith`,
  `SimpleGraph.IsFairTolerantColoring`, `SimpleGraph.IsFairTolerantColorable`,
  `IsFairTolerantColorableWith`, `isFairTolerantColorableWith_iff_exists_color_set`,
  `isFairTolerantColoringWith_iff_degree`.
* Section 1, lines 181–187 and Section 2, lines 202–208 ($\beta + (k - 1)\alpha = 1$ and
  $\alpha \le 1 / (k - 1)$):
  `beta_add_mul_alpha_eq_one_of_pos_degree`, `beta_add_mul_alpha_eq_one_of_edgeSet_nonempty`,
  `alpha_le_one_div_of_edgeSet_nonempty`.
* Section 1, lines 191–196 (canonical FAT $1$-coloring and $\chi^{\mathrm{FAT}}(G)$):
  `SimpleGraph.fatChromaticNumber`, `isFairTolerantColorableWith_one`,
  `isGreatest_isFairTolerantColorable_fatChromaticNumber`, `one_le_fatChromaticNumber`,
  `fatChromaticNumber_le_natCard`.
* Section 2, lines 209–212 (complete graph $K_k$ with $\alpha = 1 / (k - 1)$ and $\beta = 0$):
  `isFairTolerantColoringWith_top_id`, `isFairTolerantColorableWith_top`,
  `fatChromaticNumber_top`.
* `\label{Q7}` (Section 2, Question 1, lines 217–222): `question1_affirmative`.
* `\label{S1}` (Section 2, Remark 1, lines 230–251: edgeless graph $\overline{K}_k$):
  `isFairTolerantColoringWith_bot_id`, `isFairTolerantColorableWith_bot`,
  `isFairTolerantColorableWith_compl_top`.
* `\label{S2}` (Section 2, Remark 2, lines 255–274: rationality of $\alpha$ and $\beta$ when
  $k > 1$ and $\delta(G) > 0$):
  `exists_eq_div_ncard_of_pos`, `exists_eq_div_degree_of_minDegree_pos`,
  `mem_range_ratCast_of_minDegree_pos`, `remark2_witness_nondegenerate`.

## Formalization notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2512_11153

open SimpleGraph Function Finset

/-! ### 1. Nonempty Color-Class Partition Correspondence -/

section ColorClassPartitions

/-- For any vertex coloring `c : V → C`, the equivalence classes of `Setoid.ker c` coincide with
the collection of all nonempty color classes `c ⁻¹' {r}`. -/
theorem classes_ker_eq_nonempty_preimages {V C : Type*} (c : V → C) :
    (Setoid.ker c).classes = {S : Set V | S.Nonempty ∧ ∃ r : C, S = c ⁻¹' {r}} := by
  ext S
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨⟨v, rfl⟩, c v, rfl⟩
  · rintro ⟨⟨v, hv⟩, r, rfl⟩
    rcases hv with rfl
    exact ⟨v, rfl⟩

/-- For any vertex coloring `c : V → C`, the family of all nonempty color classes `c ⁻¹' {r}`
forms a partition of `V`. -/
theorem isPartition_nonempty_preimages {V C : Type*} (c : V → C) :
    Setoid.IsPartition {S : Set V | S.Nonempty ∧ ∃ r : C, S = c ⁻¹' {r}} := by
  rw [← classes_ker_eq_nonempty_preimages]
  exact Setoid.isPartition_classes (Setoid.ker c)

/-- When a vertex coloring `c : V → C` is surjective, every color class `c ⁻¹' {r}` is nonempty
and the equivalence classes of `Setoid.ker c` are precisely `Set.range (fun r : C ↦ c ⁻¹' {r})`. -/
theorem classes_ker_eq_range_preimage_of_surjective {V C : Type*} {c : V → C}
    (hc : Surjective c) :
    (Setoid.ker c).classes = Set.range (fun r : C ↦ c ⁻¹' {r}) := by
  rw [classes_ker_eq_nonempty_preimages]
  ext S
  constructor
  · rintro ⟨_, r, rfl⟩
    exact ⟨r, rfl⟩
  · rintro ⟨r, rfl⟩
    obtain ⟨v, hv⟩ := hc r
    exact ⟨⟨v, hv⟩, r, rfl⟩

/-- When a vertex coloring `c : V → C` is surjective, the family `Set.range (fun r : C ↦ c ⁻¹' {r})`
of all color classes forms a partition of `V`. -/
theorem isPartition_range_preimage_of_surjective {V C : Type*} {c : V → C}
    (hc : Surjective c) :
    Setoid.IsPartition (Set.range (fun r : C ↦ c ⁻¹' {r})) := by
  rw [← classes_ker_eq_range_preimage_of_surjective hc]
  exact Setoid.isPartition_classes (Setoid.ker c)

/-- Conversely, every partition `P` of `V` is realized by a surjective vertex coloring `c : V → P`
whose color class `c ⁻¹' {r}` at each `r : P` equals `(r : Set V)`, so both
`Set.range (fun r : P ↦ c ⁻¹' {r})` and the collection of nonempty color classes recover `P`. -/
theorem exists_surjective_coloring_of_isPartition {V : Type*} {P : Set (Set V)}
    (hP : Setoid.IsPartition P) :
    ∃ c : V → P,
      Surjective c ∧
      (∀ r : P, c ⁻¹' {r} = (r : Set V)) ∧
      Set.range (fun r : P ↦ c ⁻¹' {r}) = P ∧
      {S : Set V | S.Nonempty ∧ ∃ r : P, S = c ⁻¹' {r}} = P := by
  classical
  let c : V → P := fun v ↦ ⟨(hP.2 v).choose, (hP.2 v).choose_spec.1.1⟩
  have hpre : ∀ r : P, c ⁻¹' {r} = (r : Set V) := by
    intro r
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, c, Subtype.ext_iff]
    constructor
    · intro hEq
      rw [← hEq]
      exact (hP.2 v).choose_spec.1.2
    · intro hv
      exact ((hP.2 v).choose_spec.2 r.1 ⟨r.2, hv⟩).symm
  have hsurj : Surjective c := by
    intro r
    obtain ⟨v, hv⟩ := Setoid.nonempty_of_mem_partition hP r.2
    refine ⟨v, ?_⟩
    have hv' : v ∈ c ⁻¹' {r} := by rwa [hpre]
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hv'
  have hrange : Set.range (fun r : P ↦ c ⁻¹' {r}) = P := by
    ext S
    simp only [Set.mem_range, hpre, Subtype.exists, exists_prop, exists_eq_right]
  refine ⟨c, hsurj, hpre, hrange, ?_⟩
  rw [← classes_ker_eq_nonempty_preimages,
    classes_ker_eq_range_preimage_of_surjective hsurj, hrange]

end ColorClassPartitions

/-! ### 2. FAT $k$-Colorability with Fixed Parameters -/

section FairTolerantColorableWith

@[expose] section

/-- A graph `G` admits a FAT `k`-coloring with parameters `α` and `β` if there exists a vertex
coloring `c : V → Fin k` satisfying `G.IsFairTolerantColoringWith c α β`. -/
def IsFairTolerantColorableWith {V : Type*} (G : SimpleGraph V) (k : ℕ) (α β : ℝ) : Prop :=
  ∃ c : V → Fin k, G.IsFairTolerantColoringWith c α β

end

/-- Definitional unfolding of `IsFairTolerantColorableWith`. -/
theorem isFairTolerantColorableWith_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (α β : ℝ) :
    IsFairTolerantColorableWith G k α β = ∃ c : V → Fin k, G.IsFairTolerantColoringWith c α β :=
  rfl

@[simp, grind =]
theorem isFairTolerantColorableWith_iff {V : Type*} {G : SimpleGraph V} {k : ℕ} {α β : ℝ} :
    IsFairTolerantColorableWith G k α β ↔ ∃ c : V → Fin k, G.IsFairTolerantColoringWith c α β :=
  Iff.rfl

/-- For any finite color type `C` of cardinality `Nat.card C = k`, `G` admits a FAT coloring into
`C` with parameters `(α, β)` if and only if `IsFairTolerantColorableWith G k α β`. -/
theorem isFairTolerantColorableWith_iff_exists_color_set {V C : Type*} [Finite C]
    (G : SimpleGraph V) {k : ℕ} (hk : Nat.card C = k) (α β : ℝ) :
    (∃ c : V → C, G.IsFairTolerantColoringWith c α β) ↔ IsFairTolerantColorableWith G k α β := by
  cases nonempty_fintype C
  rw [Nat.card_eq_fintype_card] at hk
  let e : C ≃ Fin k := Fintype.equivFinOfCardEq hk
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨e ∘ c, (isFairTolerantColoringWith_comp_equiv_iff e).mpr hc⟩,
    fun ⟨c, hc⟩ ↦ ⟨e.symm ∘ c, (isFairTolerantColoringWith_comp_equiv_iff e.symm).mpr hc⟩⟩

/-- Graph isomorphisms preserve `IsFairTolerantColorableWith`. -/
theorem Iso.isFairTolerantColorableWith_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) {k : ℕ} {α β : ℝ} :
    IsFairTolerantColorableWith G k α β ↔ IsFairTolerantColorableWith H k α β := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c ∘ φ.symm, hc.map_iso φ⟩
  · rintro ⟨c, hc⟩
    exact ⟨c ∘ φ, φ.isFairTolerantColoringWith_comp_iff.mpr hc⟩

/-- Witnessing `G.IsFairTolerantColorable k` from `IsFairTolerantColorableWith G k α β`. -/
theorem IsFairTolerantColorableWith.isFairTolerantColorable {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {α β : ℝ} (h : IsFairTolerantColorableWith G k α β) :
    G.IsFairTolerantColorable k := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, α, β, hc⟩

/-- On a locally finite graph `G`, `G.IsFairTolerantColoringWith c α β` is equivalently expressed in
terms of `G.degree v` in place of `(G.neighborSet v).ncard`. -/
theorem isFairTolerantColoringWith_iff_degree {V C : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (c : V → C) (α β : ℝ) :
    G.IsFairTolerantColoringWith c α β ↔
      Surjective c ∧ α ∈ Set.Icc 0 1 ∧ β ∈ Set.Icc 0 1 ∧
        (∀ (v : V) (r : C), c v ≠ r →
          (G.neighborInterCard v (c ⁻¹' {r}) : ℝ) = α * (G.degree v : ℝ)) ∧
        (∀ v : V, (G.neighborInterCard v (c ⁻¹' {c v}) : ℝ) = β * (G.degree v : ℝ)) := by
  refine ⟨fun hc ↦ ⟨hc.surjective, hc.alpha_mem_Icc, hc.beta_mem_Icc,
      fun v r hne ↦ hc.neighborInterCard_of_ne_degree v r hne,
      fun v ↦ hc.neighborInterCard_same_degree v⟩,
    fun ⟨hsurj, hα, hβ, hne, hsame⟩ ↦
      IsFairTolerantColoringWith.of_degree hsurj hα hβ hne hsame⟩

/-- On a locally finite `d`-regular graph `G`, `G.IsFairTolerantColoringWith c α β` holds if and
only if `c` is surjective, `α, β ∈ [0, 1]`, and each vertex has `α * d` neighbors in every other
color class and `β * d` neighbors in its own color class. -/
theorem isRegularOfDegree_isFairTolerantColoringWith_iff {V C : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) (c : V → C) (α β : ℝ) :
    G.IsFairTolerantColoringWith c α β ↔
      Surjective c ∧ α ∈ Set.Icc 0 1 ∧ β ∈ Set.Icc 0 1 ∧
        (∀ (v : V) (r : C), c v ≠ r →
          (G.neighborInterCard v (c ⁻¹' {r}) : ℝ) = α * (d : ℝ)) ∧
        (∀ v : V, (G.neighborInterCard v (c ⁻¹' {c v}) : ℝ) = β * (d : ℝ)) := by
  rw [isFairTolerantColoringWith_iff_degree]
  simp_rw [hreg.degree_eq]

end FairTolerantColorableWith

/-! ### 3. Parameter Identities and FAT Chromatic Number Attainment -/

section ParameterIdentities

/-- If a locally finite graph `G` has a vertex `v` of positive degree and admits a FAT `k`-coloring
with parameters `α` and `β`, then $\beta + (k - 1)\alpha = 1$. -/
theorem beta_add_mul_alpha_eq_one_of_pos_degree {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} {α β : ℝ} (h : IsFairTolerantColorableWith G k α β)
    (hdeg : ∃ v : V, 0 < G.degree v) :
    β + ((k : ℝ) - 1) * α = 1 := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨v, hv⟩ := hdeg
  have hv' : 0 < (G.neighborSet v).ncard := by rwa [ncard_neighborSet]
  exact hc.beta_add_sub_one_mul_alpha_eq_one hv'

/-- If a graph `G` with at least one edge admits a FAT `k`-coloring with parameters `α` and `β`,
then $\beta + (k - 1)\alpha = 1$. -/
theorem beta_add_mul_alpha_eq_one_of_edgeSet_nonempty {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {α β : ℝ} (h : IsFairTolerantColorableWith G k α β) (he : G.edgeSet.Nonempty) :
    β + ((k : ℝ) - 1) * α = 1 := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨e, he_mem⟩ := he
  induction e using Sym2.ind with
  | _ u w =>
    have hadj : G.Adj u w := by simpa only [mem_edgeSet] using he_mem
    have hu : 0 < (G.neighborSet u).ncard :=
      (Set.ncard_pos (hc.neighborSet_finite u)).mpr ⟨w, hadj⟩
    exact hc.beta_add_sub_one_mul_alpha_eq_one hu

/-- If $k > 1$ and a graph `G` with at least one edge admits a FAT `k`-coloring with parameters `α`
and `β`, then $\alpha \le \frac{1}{k - 1}$. -/
theorem alpha_le_one_div_of_edgeSet_nonempty {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 1 < k) {α β : ℝ} (h : IsFairTolerantColorableWith G k α β)
    (he : G.edgeSet.Nonempty) :
    α ≤ 1 / ((k : ℝ) - 1) := by
  have hsum := beta_add_mul_alpha_eq_one_of_edgeSet_nonempty h he
  obtain ⟨c, hc⟩ := h
  have hβ : 0 ≤ β := hc.beta_nonneg
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := sub_pos.mpr (Nat.one_lt_cast.mpr hk)
  rw [le_div_iff₀ hk_pos]
  linarith

/-- Every nonempty graph `G` with finite neighborhoods admits the canonical FAT $1$-coloring with
sole color class `V` and parameters $\alpha = 0$ and $\beta = 1$. -/
theorem isFairTolerantColorableWith_one {V : Type*} [Nonempty V] (G : SimpleGraph V)
    (hfin : ∀ v : V, (G.neighborSet v).Finite) :
    IsFairTolerantColorableWith G 1 0 1 := by
  refine ⟨fun _ ↦ 0, fun r ↦ ⟨Classical.arbitrary V, Subsingleton.elim _ r⟩,
    ⟨le_rfl, zero_le_one⟩, ⟨zero_le_one, le_rfl⟩, hfin,
    fun _ _ hne ↦ False.elim (hne (Subsingleton.elim _ _)), fun v ↦ ?_⟩
  have huniv : (fun _ : V ↦ (0 : Fin 1)) ⁻¹' {0} = Set.univ :=
    Set.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ rfl⟩
  simp [huniv]

/-- On a finite graph `G`, the set of natural numbers `k` for which `G` is FAT `k`-colorable
has `G.fatChromaticNumber` as its greatest element. -/
theorem isGreatest_isFairTolerantColorable_fatChromaticNumber {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    IsGreatest {k : ℕ | G.IsFairTolerantColorable k} G.fatChromaticNumber :=
  ⟨G.isFairTolerantColorable_fatChromaticNumber, fun _ hm ↦ hm.le_fatChromaticNumber⟩

/-- For every finite nonempty graph `G`, $1 \le \chi^{\mathrm{FAT}}(G)$. -/
theorem one_le_fatChromaticNumber {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V) :
    1 ≤ G.fatChromaticNumber :=
  SimpleGraph.one_le_fatChromaticNumber G

/-- For every finite graph `G`, $\chi^{\mathrm{FAT}}(G) \le |V|$. -/
theorem fatChromaticNumber_le_natCard {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.fatChromaticNumber ≤ Nat.card V :=
  SimpleGraph.fatChromaticNumber_le_natCard G

end ParameterIdentities

/-! ### 4. Complete Graph $K_k$, Remark 1, Question 1, and Remark 2 -/

section CompleteEdgelessAndRemarks

/-- For $k > 1$, the singleton coloring `id : Fin k → Fin k` of the complete graph $K_k$
(`⊤ : SimpleGraph (Fin k)`) is a FAT $k$-coloring with parameters $\alpha = \frac{1}{k - 1}$ and
$\beta = 0$. -/
theorem isFairTolerantColoringWith_top_id {k : ℕ} (hk : 1 < k) :
    (⊤ : SimpleGraph (Fin k)).IsFairTolerantColoringWith id (1 / ((k : ℝ) - 1)) 0 := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
    have hsub : 1 ≤ k - 1 := by omega
    calc
      (1 : ℝ) = ((1 : ℕ) : ℝ) := Nat.cast_one.symm
      _ ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hsub
      _ = (k : ℝ) - 1 := by rw [Nat.cast_sub (Nat.one_le_of_lt hk), Nat.cast_one]
  have hk_pos : (0 : ℝ) < (k : ℝ) - 1 := lt_of_lt_of_le zero_lt_one hk1
  rw [isFairTolerantColoringWith_iff_degree]
  refine ⟨Function.surjective_id, ⟨div_nonneg zero_le_one hk_pos.le,
    div_le_one_of_le₀ hk1 hk_pos.le⟩, ⟨le_rfl, zero_le_one⟩, fun v r hne ↦ ?_, fun v ↦ ?_⟩
  · have hdeg : ((⊤ : SimpleGraph (Fin k)).degree v : ℝ) = (k : ℝ) - 1 := by
      rw [complete_graph_degree, Fintype.card_fin, Nat.cast_sub (Nat.one_le_of_lt hk),
        Nat.cast_one]
    have hset :
        (id ⁻¹' ({r} : Set (Fin k))) ∩ (⊤ : SimpleGraph (Fin k)).neighborSet v = {r} := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_preimage, id_eq, Set.mem_singleton_iff,
        mem_neighborSet, top_adj, and_iff_left_iff_imp]
      rintro rfl
      exact hne
    rw [neighborInterCard_def, hset, Set.ncard_singleton, Nat.cast_one, hdeg,
      one_div_mul_cancel hk_pos.ne']
  · have hset :
        (id ⁻¹' ({id v} : Set (Fin k))) ∩ (⊤ : SimpleGraph (Fin k)).neighborSet v = ∅ := by
      ext w
      simp only [Set.mem_inter_iff, Set.mem_preimage, id_eq, Set.mem_singleton_iff,
        mem_neighborSet, top_adj, Set.mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      exact fun h ↦ h rfl
    rw [neighborInterCard_def, hset, Set.ncard_empty, Nat.cast_zero, zero_mul]

/-- For $k > 1$, the complete graph $K_k$ (`⊤ : SimpleGraph (Fin k)`) admits a FAT $k$-coloring
with parameters $\alpha = \frac{1}{k - 1}$ and $\beta = 0$. -/
theorem isFairTolerantColorableWith_top {k : ℕ} (hk : 1 < k) :
    IsFairTolerantColorableWith (⊤ : SimpleGraph (Fin k)) k (1 / ((k : ℝ) - 1)) 0 :=
  ⟨id, isFairTolerantColoringWith_top_id hk⟩

/-- For every natural number $k$, the complete graph $K_k$ on `Fin k` has FAT chromatic number
$\chi^{\mathrm{FAT}}(K_k) = k$. -/
theorem fatChromaticNumber_top (k : ℕ) :
    (⊤ : SimpleGraph (Fin k)).fatChromaticNumber = k := by
  simp

/-- Remark 1: on the edgeless graph `⊥ : SimpleGraph (Fin k)`, the singleton
coloring `id : Fin k → Fin k` is a FAT $k$-coloring for any parameters $\alpha, \beta \in [0, 1]$
(in particular whenever $\beta + (k - 1)\alpha = 1$). -/
theorem isFairTolerantColoringWith_bot_id {k : ℕ} {α β : ℝ} (hα : α ∈ Set.Icc 0 1)
    (hβ : β ∈ Set.Icc 0 1) :
    (⊥ : SimpleGraph (Fin k)).IsFairTolerantColoringWith id α β := by
  refine ⟨Function.surjective_id, hα, hβ, fun _ ↦ Set.toFinite _, fun _ _ _ ↦ ?_, fun _ ↦ ?_⟩
  · simp [neighborInterCard_bot]
  · simp [neighborInterCard_bot]

/-- Remark 1: the edgeless graph `⊥ : SimpleGraph (Fin k)` admits a FAT
$k$-coloring for any parameters $\alpha, \beta \in [0, 1]$ (in particular whenever
$\beta + (k - 1)\alpha = 1$). -/
theorem isFairTolerantColorableWith_bot {k : ℕ} {α β : ℝ} (hα : α ∈ Set.Icc 0 1)
    (hβ : β ∈ Set.Icc 0 1) :
    IsFairTolerantColorableWith (⊥ : SimpleGraph (Fin k)) k α β :=
  ⟨id, isFairTolerantColoringWith_bot_id hα hβ⟩

/-- Remark 1: the complement $\overline{K}_k =
(⊤ : \mathrm{SimpleGraph}\;(\mathrm{Fin}\;k))^c$ of the complete graph on `Fin k` admits a FAT
$k$-coloring for any parameters $\alpha, \beta \in [0, 1]$ (in particular whenever
$\beta + (k - 1)\alpha = 1$). -/
theorem isFairTolerantColorableWith_compl_top {k : ℕ} {α β : ℝ} (hα : α ∈ Set.Icc 0 1)
    (hβ : β ∈ Set.Icc 0 1) :
    IsFairTolerantColorableWith (⊤ : SimpleGraph (Fin k))ᶜ k α β := by
  rw [compl_top]
  exact isFairTolerantColorableWith_bot hα hβ

/-- Affirmative answer to Question 1 (`\label{Q7}`, Beers and Mulas): for every integer $k > 1$
and real numbers $\alpha \in [0, \frac{1}{k - 1})$ and $\beta \in [0, 1]$ with
$\beta + (k - 1)\alpha = 1$, there exists a finite nonempty graph $G$ (namely $\overline{K}_k$)
admitting a FAT $k$-coloring with parameters $\alpha$ and $\beta$. -/
theorem question1_affirmative {k : ℕ} (hk : 1 < k) {α β : ℝ}
    (hα : α ∈ Set.Ico 0 (1 / ((k : ℝ) - 1))) (hβ : β ∈ Set.Icc 0 1)
    (hsum : β + ((k : ℝ) - 1) * α = 1) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
      IsFairTolerantColorableWith G k α β := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) - 1 := by
    have hsub : 1 ≤ k - 1 := by omega
    calc
      (1 : ℝ) = ((1 : ℕ) : ℝ) := Nat.cast_one.symm
      _ ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hsub
      _ = (k : ℝ) - 1 := by rw [Nat.cast_sub (Nat.one_le_of_lt hk), Nat.cast_one]
  have hα_le : α ≤ 1 := by
    have hβ0 : 0 ≤ β := hβ.1
    have hα0 : 0 ≤ α := hα.1
    nlinarith
  have hne : Nonempty (Fin k) := ⟨⟨0, Nat.zero_lt_of_lt hk⟩⟩
  exact ⟨Fin k, inferInstance, hne, ⊥, isFairTolerantColorableWith_bot ⟨hα.1, hα_le⟩ hβ⟩

/-- Remark 2: if $k > 1$, `c : V → Fin k` is a FAT $k$-coloring of a graph `G`
with parameters `α` and `β`, and every vertex of `G` has positive `Set.ncard` neighborhood size,
then for color $r_0 = 0 \in \mathrm{Fin}\;k$ there exist vertices $u$ with $c(u) \ne r_0$ and $w$
with $c(w) = r_0$ witnessing $\alpha = e(u, c^{-1}(\{r_0\})) / |N_G(u)|$ and
$\beta = e(w, c^{-1}(\{r_0\})) / |N_G(w)|$, whence both $\alpha$ and $\beta$ are rational. -/
theorem exists_eq_div_ncard_of_pos {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 1 < k) {c : V → Fin k} {α β : ℝ} (hc : G.IsFairTolerantColoringWith c α β)
    (hpos : ∀ v : V, 0 < (G.neighborSet v).ncard) :
    let r₀ : Fin k := ⟨0, Nat.zero_lt_of_lt hk⟩
    (∃ u : V, c u ≠ r₀ ∧
      α = (G.neighborInterCard u (c ⁻¹' {r₀}) : ℝ) / ((G.neighborSet u).ncard : ℝ)) ∧
    (∃ w : V, c w = r₀ ∧
      β = (G.neighborInterCard w (c ⁻¹' {r₀}) : ℝ) / ((G.neighborSet w).ncard : ℝ)) ∧
    α ∈ Set.range ((↑) : ℚ → ℝ) ∧ β ∈ Set.range ((↑) : ℚ → ℝ) := by
  intro r₀
  let r₁ : Fin k := ⟨1, hk⟩
  obtain ⟨u, hu⟩ := hc.surjective r₁
  obtain ⟨w, hw⟩ := hc.surjective r₀
  have hu_ne : c u ≠ r₀ := by
    rw [hu]
    intro hEq
    exact Nat.one_ne_zero (congrArg Fin.val hEq)
  have hdu_ne : ((G.neighborSet u).ncard : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos u).ne'
  have hdw_ne : ((G.neighborSet w).ncard : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos w).ne'
  have hα_eq : α = (G.neighborInterCard u (c ⁻¹' {r₀}) : ℝ) / ((G.neighborSet u).ncard : ℝ) :=
    (eq_div_iff hdu_ne).mpr (hc.neighborInterCard_of_ne u r₀ hu_ne).symm
  have hsame := hc.neighborInterCard_same w
  rw [hw] at hsame
  have hβ_eq : β = (G.neighborInterCard w (c ⁻¹' {r₀}) : ℝ) / ((G.neighborSet w).ncard : ℝ) :=
    (eq_div_iff hdw_ne).mpr hsame.symm
  refine ⟨⟨u, hu_ne, hα_eq⟩, ⟨w, hw, hβ_eq⟩, ?_, ?_⟩
  · refine ⟨(G.neighborInterCard u (c ⁻¹' {r₀}) : ℚ) / ((G.neighborSet u).ncard : ℚ), ?_⟩
    rw [hα_eq, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  · refine ⟨(G.neighborInterCard w (c ⁻¹' {r₀}) : ℚ) / ((G.neighborSet w).ncard : ℚ), ?_⟩
    rw [hβ_eq, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]

/-- Remark 2: if $k > 1$ and `c : V → Fin k` is a FAT $k$-coloring of a finite
graph `G` with positive minimum degree $\delta(G) > 0$, then for color
$r_0 = 0 \in \mathrm{Fin}\;k$ there exist vertices $u$ with $c(u) \ne r_0$ and $w$ with
$c(w) = r_0$ witnessing $\alpha = e(u, c^{-1}(\{r_0\})) / \deg(u)$ and
$\beta = e(w, c^{-1}(\{r_0\})) / \deg(w)$, whence both $\alpha$ and $\beta$ are rational. -/
theorem exists_eq_div_degree_of_minDegree_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 < k) {c : V → Fin k} {α β : ℝ}
    (hc : G.IsFairTolerantColoringWith c α β) (hδ : 0 < G.minDegree) :
    let r₀ : Fin k := ⟨0, Nat.zero_lt_of_lt hk⟩
    (∃ u : V, c u ≠ r₀ ∧
      α = (G.neighborInterCard u (c ⁻¹' {r₀}) : ℝ) / (G.degree u : ℝ)) ∧
    (∃ w : V, c w = r₀ ∧
      β = (G.neighborInterCard w (c ⁻¹' {r₀}) : ℝ) / (G.degree w : ℝ)) ∧
    α ∈ Set.range ((↑) : ℚ → ℝ) ∧ β ∈ Set.range ((↑) : ℚ → ℝ) := by
  have hpos : ∀ v : V, 0 < (G.neighborSet v).ncard := by
    intro v
    rw [ncard_neighborSet]
    exact lt_of_lt_of_le hδ (G.minDegree_le_degree v)
  simpa only [ncard_neighborSet] using exists_eq_div_ncard_of_pos hk hc hpos

/-- Remark 2: if $k > 1$ and a finite graph `G` with positive minimum degree
$\delta(G) > 0$ admits a FAT $k$-coloring with parameters `α` and `β`, then both `α` and `β`
are rational numbers. -/
theorem mem_range_ratCast_of_minDegree_pos {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 1 < k) {α β : ℝ}
    (h : IsFairTolerantColorableWith G k α β) (hδ : 0 < G.minDegree) :
    α ∈ Set.range ((↑) : ℚ → ℝ) ∧ β ∈ Set.range ((↑) : ℚ → ℝ) := by
  obtain ⟨c, hc⟩ := h
  exact (exists_eq_div_degree_of_minDegree_pos hk hc hδ).2.2

/-- Unconditional non-degenerate witness for Remark 2: the complete graph $K_3$
(`⊤ : SimpleGraph (Fin 3)`) satisfies $\delta(K_3) > 0$ and admits a FAT $3$-coloring with
parameters $\alpha = 1 / 2$ and $\beta = 0$. -/
theorem remark2_witness_nondegenerate :
    0 < (⊤ : SimpleGraph (Fin 3)).minDegree ∧
      (⊤ : SimpleGraph (Fin 3)).IsFairTolerantColoringWith id (1 / 2 : ℝ) 0 ∧
      IsFairTolerantColorableWith (⊤ : SimpleGraph (Fin 3)) 3 (1 / 2 : ℝ) 0 := by
  have hδ : 0 < (⊤ : SimpleGraph (Fin 3)).minDegree := by decide
  have hhalf : (1 / (((3 : ℕ) : ℝ) - 1)) = (1 / 2 : ℝ) := by norm_num
  have hcol : (⊤ : SimpleGraph (Fin 3)).IsFairTolerantColoringWith id (1 / 2 : ℝ) 0 := by
    rw [← hhalf]
    exact isFairTolerantColoringWith_top_id (k := 3) (by decide)
  exact ⟨hδ, hcol, ⟨id, hcol⟩⟩

end CompleteEdgelessAndRemarks

end Papers.arxiv_2512_11153

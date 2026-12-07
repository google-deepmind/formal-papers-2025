module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Jinia Ghosh,
   "Boxicity and Cubicity of Divisor Graphs and Power Graphs", arXiv:2501.16233 (v2),
   https://arxiv.org/abs/2501.16233. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Data.Fin.Rev
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.NumberTheory.Divisors

import Mathlib.Data.Nat.Prime.Nth

/-!
# Comparability Graphs, Divisor Graphs, and Transitive Closures of Complete Graph Products

Formalization of Section 1.4 of L. Sunil Chandran and Jinia Ghosh,
*"Boxicity and Cubicity of Divisor Graphs and Power Graphs"*
([arXiv:2501.16233v2](https://arxiv.org/abs/2501.16233)), covering comparability graphs,
divisibility posets and divisor graphs $D(n)$, Cartesian products of complete graphs
$C(a_1, \dots, a_s)$, their single-coordinate orientation $\prec$ and transitive closure
$\mathrm{TCC}(a_1, \dots, a_s)$, hypercube specializations $\mathrm{TC}(H_s)$ and
$\mathrm{TC}^*(H_s)$ and their Boolean-lattice realizations, and the isomorphism between $D(n)$
and $\mathrm{TCC}(a_1, \dots, a_s)$ for $n = \prod_{i=1}^s p_i^{a_i}$.

## Main declarations

- **Comparability graphs and divisibility posets**:
  `Papers.arxiv_2501_16233.comparabilityGraph`,
  `Papers.arxiv_2501_16233.comparabilityGraph_def`,
  `Papers.arxiv_2501_16233.comparabilityGraph_adj`,
  `Papers.arxiv_2501_16233.comparabilityGraph_adj_iff_lt`,
  `Papers.arxiv_2501_16233.comparabilityGraphIso`,
  `Papers.arxiv_2501_16233.comparabilityGraph_eq_top_iff_isChain`,
  `Papers.arxiv_2501_16233.divisorSubgraph`,
  `Papers.arxiv_2501_16233.DivisibilityPoset`,
  `Papers.arxiv_2501_16233.divisorSubgraphIsoComparabilityDivisibilityPoset`,
  `Papers.arxiv_2501_16233.exists_divisorSubgraph_iso_comparabilityGraph`,
  `Papers.arxiv_2501_16233.DivisorPoset`,
  `Papers.arxiv_2501_16233.divisorPoset_mem_divisors`,
  `Papers.arxiv_2501_16233.divisorPoset_pos`,
  `Papers.arxiv_2501_16233.divisorPoset_dvd`,
  `Papers.arxiv_2501_16233.divisorGraph`,
  `Papers.arxiv_2501_16233.divisorGraphIsoComparabilityDivisorPoset`.
- **Cartesian products of complete graphs and $\mathrm{TCC}(a_1, \dots, a_s)$**:
  `Papers.arxiv_2501_16233.cartesianCompleteGraph`,
  `Papers.arxiv_2501_16233.gridSnocOrderIso`,
  `Papers.arxiv_2501_16233.cartesianCompleteGraphSnocIsoBoxProd`,
  `Papers.arxiv_2501_16233.coordStep`,
  `Papers.arxiv_2501_16233.cartesianCompleteGraph_adj_iff_coordStep`,
  `Papers.arxiv_2501_16233.transGen_coordStep_iff_lt`,
  `Papers.arxiv_2501_16233.tccGraph`,
  `Papers.arxiv_2501_16233.tccGraph_eq_comparabilityGraph`,
  `Papers.arxiv_2501_16233.tccGraph_adj`,
  `Papers.arxiv_2501_16233.tccGraph_adj_iff_lt`,
  `Papers.arxiv_2501_16233.tccGraph_eq_top_of_le_one`,
  `Papers.arxiv_2501_16233.tccGraphPermIso`,
  `Papers.arxiv_2501_16233.tccGraphRevIso`,
  `Papers.arxiv_2501_16233.tccGraphSnocIsoComparabilityProd`.
- **Hamming graphs, $\mathrm{TC}(H_s)$, and $\mathrm{TC}^*(H_s)$**:
  `Papers.arxiv_2501_16233.cartesianCompleteGraphConstIsoUniformHammingGraph`,
  `Papers.arxiv_2501_16233.cartesianCompleteGraphOneIsoHypercubeGraph`,
  `Papers.arxiv_2501_16233.tcHypercube`,
  `Papers.arxiv_2501_16233.finTwoFunOrderIsoFinset`,
  `Papers.arxiv_2501_16233.tcHypercubeIsoFinsetComparability`,
  `Papers.arxiv_2501_16233.IsNonUniformTuple`,
  `Papers.arxiv_2501_16233.isNonUniformTuple_fin_two_iff`,
  `Papers.arxiv_2501_16233.tcTruncHypercube`,
  `Papers.arxiv_2501_16233.tcTruncHypercube_vertex_iff`,
  `Papers.arxiv_2501_16233.tcTruncHypercubeEmbedding`,
  `Papers.arxiv_2501_16233.tcTruncHypercubeIsoProperFinset`.
- **Divisor graph and TCC equivalence**:
  `Papers.arxiv_2501_16233.divisorPosetProdPrimePowOrderIsoGrid`,
  `Papers.arxiv_2501_16233.divisorGraphProdPrimePowIsoTcc`,
  `Papers.arxiv_2501_16233.divisorGraphProdPrimesIsoTcHypercube`.
- **Decidability and non-degeneracy witnesses**:
  `DecidableRel`/`DecidablePred` instances for the graph families and `IsNonUniformTuple`,
  `Papers.arxiv_2501_16233.tcHypercube_two_ne_top`,
  `Papers.arxiv_2501_16233.tcTruncHypercube_two_eq_bot`,
  `Papers.arxiv_2501_16233.tcTruncHypercube_three_ne_bot`,
  `Papers.arxiv_2501_16233.divisorGraph_six_iso_tcHypercube_two`.

## Source correspondence

Anchored to `main.tex` (`\label{sec: divisor graphs}`, lines
238 and 264–334):
- Comparability graphs and divisibility posets (lines 238, 267–270, 382):
  `comparabilityGraph`, `divisorSubgraph`, `DivisibilityPoset`, `DivisorPoset`,
  `exists_divisorSubgraph_iso_comparabilityGraph`, `divisorGraph`,
  `divisorGraphIsoComparabilityDivisorPoset`.
- Cartesian product $C(a_1, \dots, a_s)$, $\prec$, and $\mathrm{TCC}(a_1, \dots, a_s)$
  (lines 276–290, 517, 611): `cartesianCompleteGraph`,
  `cartesianCompleteGraphSnocIsoBoxProd`, `coordStep`,
  `cartesianCompleteGraph_adj_iff_coordStep`, `transGen_coordStep_iff_lt`, `tccGraph`,
  `tccGraph_eq_comparabilityGraph`, `tccGraph_eq_top_of_le_one`, `tccGraphPermIso`,
  `tccGraphRevIso`, `gridSnocOrderIso`, `tccGraphSnocIsoComparabilityProd`.
- Special cases $H(s, q)$, $H_s$, $\mathrm{TC}(H_s)$, and $\mathrm{TC}^*(H_s)$ (lines 297–306):
  `cartesianCompleteGraphConstIsoUniformHammingGraph`,
  `cartesianCompleteGraphOneIsoHypercubeGraph`, `tcHypercube`,
  `tcHypercubeIsoFinsetComparability`, `IsNonUniformTuple`, `isNonUniformTuple_fin_two_iff`,
  `tcTruncHypercube`, `tcTruncHypercube_vertex_iff`, `tcTruncHypercubeEmbedding`,
  `tcTruncHypercubeIsoProperFinset`.
- `\label{equivalence of divisor graph and tcc}` (lines 317–328):
  `divisorPosetProdPrimePowOrderIsoGrid`, `divisorGraphProdPrimePowIsoTcc`,
  `divisorGraphProdPrimesIsoTcHypercube`.

## Formalization Notes

None.
-/

@[expose] public section

/-! ### Comparability graphs, divisibility posets, and divisor graphs -/

/-- The comparability graph of a relation `[LE P]`, in which two distinct elements are adjacent
if and only if they are comparable (`x ≤ y ∨ y ≤ x`). -/
def Papers.arxiv_2501_16233.comparabilityGraph (P : Type*) [LE P] : SimpleGraph P where
  Adj x y := x ≠ y ∧ (x ≤ y ∨ y ≤ x)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

open Papers.arxiv_2501_16233

/-- Definitional expansion of `comparabilityGraph`. -/
theorem Papers.arxiv_2501_16233.comparabilityGraph_def (P : Type*) [LE P] :
    comparabilityGraph P =
      { Adj := fun x y ↦ x ≠ y ∧ (x ≤ y ∨ y ≤ x)
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.comparabilityGraph_adj {P : Type*} [LE P] {x y : P} :
    (comparabilityGraph P).Adj x y ↔ x ≠ y ∧ (x ≤ y ∨ y ≤ x) := Iff.rfl

/-- In a partial order, two vertices are adjacent in the comparability graph if and only if one
is strictly less than the other. -/
theorem Papers.arxiv_2501_16233.comparabilityGraph_adj_iff_lt {P : Type*} [PartialOrder P]
    {x y : P} : (comparabilityGraph P).Adj x y ↔ x < y ∨ y < x := by
  simp only [comparabilityGraph_adj, lt_iff_le_and_ne]
  exact ⟨fun ⟨hne, h⟩ ↦ h.elim (fun hxy ↦ Or.inl ⟨hxy, hne⟩) (fun hyx ↦ Or.inr ⟨hyx, hne.symm⟩),
    fun h ↦ h.elim (fun ⟨hxy, hne⟩ ↦ ⟨hne, Or.inl hxy⟩)
      (fun ⟨hyx, hne⟩ ↦ ⟨hne.symm, Or.inr hyx⟩)⟩

/-- An order isomorphism `P ≃o Q` induces a graph isomorphism between their comparability
graphs. -/
def Papers.arxiv_2501_16233.comparabilityGraphIso {P Q : Type*} [LE P] [LE Q] (e : P ≃o Q) :
    comparabilityGraph P ≃g comparabilityGraph Q where
  toEquiv := e.toEquiv
  map_rel_iff' {x y} := by
    simp [comparabilityGraph_adj, e.le_iff_le]

@[simp, grind =]
theorem Papers.arxiv_2501_16233.comparabilityGraphIso_apply {P Q : Type*} [LE P] [LE Q]
    (e : P ≃o Q) (x : P) : comparabilityGraphIso e x = e x := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.comparabilityGraphIso_symm_apply {P Q : Type*} [LE P] [LE Q]
    (e : P ≃o Q) (y : Q) : (comparabilityGraphIso e).symm y = e.symm y := rfl

/-- The comparability graph of a partial order `P` is complete if and only if `P` is a chain. -/
theorem Papers.arxiv_2501_16233.comparabilityGraph_eq_top_iff_isChain
    {P : Type*} [PartialOrder P] :
    comparabilityGraph P = ⊤ ↔ IsChain (· ≤ ·) (Set.univ : Set P) := by
  rw [SimpleGraph.ext_iff]
  simp only [funext_iff, eq_iff_iff, SimpleGraph.top_adj, comparabilityGraph_adj, IsChain,
    Set.pairwise_univ]
  exact ⟨fun h x y hne ↦ ((h x y).mpr hne).2,
    fun h x y ↦ ⟨fun hne ↦ hne.1, fun hne ↦ ⟨hne, h hne⟩⟩⟩

/-- Decidable adjacency on `comparabilityGraph P` when equality and `≤` are decidable on `P`. -/
instance Papers.arxiv_2501_16233.instDecidableRelComparabilityGraphAdj (P : Type*) [LE P]
    [DecidableEq P] [DecidableRel (· ≤ · : P → P → Prop)] :
    DecidableRel (comparabilityGraph P).Adj :=
  fun x y ↦ decidable_of_iff (x ≠ y ∧ (x ≤ y ∨ y ≤ x)) comparabilityGraph_adj.symm

/-- The divisor graph on an arbitrary subset `S : Set ℕ`, in which distinct vertices are adjacent
when one divides the other. -/
def Papers.arxiv_2501_16233.divisorSubgraph (S : Set ℕ) : SimpleGraph S where
  Adj a b := a ≠ b ∧ (a.1 ∣ b.1 ∨ b.1 ∣ a.1)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `divisorSubgraph`. -/
theorem Papers.arxiv_2501_16233.divisorSubgraph_def (S : Set ℕ) :
    divisorSubgraph S =
      { Adj := fun a b ↦ a ≠ b ∧ (a.1 ∣ b.1 ∨ b.1 ∣ a.1)
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.divisorSubgraph_adj {S : Set ℕ} {a b : S} :
    (divisorSubgraph S).Adj a b ↔ a ≠ b ∧ (a.1 ∣ b.1 ∨ b.1 ∣ a.1) := Iff.rfl

/-- Decidable adjacency on `divisorSubgraph S`. -/
instance Papers.arxiv_2501_16233.instDecidableRelDivisorSubgraphAdj (S : Set ℕ) :
    DecidableRel (divisorSubgraph S).Adj :=
  fun a b ↦ decidable_of_iff (a ≠ b ∧ (a.1 ∣ b.1 ∨ b.1 ∣ a.1)) divisorSubgraph_adj.symm

/-- Type wrapper on `S : Set ℕ` equipping elements of `S` with the divisibility partial order
`a.1 ∣ b.1` rather than the inherited natural-number order `≤`. -/
def Papers.arxiv_2501_16233.DivisibilityPoset (S : Set ℕ) : Type := S

/-- Definitional expansion of `DivisibilityPoset`. -/
theorem Papers.arxiv_2501_16233.divisibilityPoset_def (S : Set ℕ) :
    DivisibilityPoset S = S := rfl

/-- Extensionality for `DivisibilityPoset S`. -/
@[ext]
theorem Papers.arxiv_2501_16233.divisibilityPoset_ext {S : Set ℕ}
    {a b : DivisibilityPoset S} (h : a.1 = b.1) : a = b :=
  Subtype.ext h

/-- The divisibility partial order on `DivisibilityPoset S`, where `a ≤ b` iff `a.1 ∣ b.1`. -/
instance Papers.arxiv_2501_16233.instPartialOrderDivisibilityPoset (S : Set ℕ) :
    PartialOrder (DivisibilityPoset S) where
  le a b := a.1 ∣ b.1
  le_refl _ := dvd_refl _
  le_trans _ _ _ := dvd_trans
  le_antisymm _ _ hab hba := Subtype.ext (Nat.dvd_antisymm hab hba)

@[simp, grind =]
theorem Papers.arxiv_2501_16233.divisibilityPoset_le_iff {S : Set ℕ}
    {a b : DivisibilityPoset S} : a ≤ b ↔ a.1 ∣ b.1 := Iff.rfl

/-- Strict divisibility order characterization on `DivisibilityPoset S`. -/
theorem Papers.arxiv_2501_16233.divisibilityPoset_lt_iff {S : Set ℕ}
    {a b : DivisibilityPoset S} : a < b ↔ a.1 ∣ b.1 ∧ a.1 ≠ b.1 := by
  rw [lt_iff_le_and_ne, divisibilityPoset_le_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h hval ↦ h (divisibilityPoset_ext hval), fun h heq ↦ h (congrArg Subtype.val heq)⟩

/-- Decidable equality on `DivisibilityPoset S`. -/
instance Papers.arxiv_2501_16233.instDecidableEqDivisibilityPoset (S : Set ℕ) :
    DecidableEq (DivisibilityPoset S) :=
  fun a b ↦ decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

/-- Decidable divisibility order on `DivisibilityPoset S`. -/
instance Papers.arxiv_2501_16233.instDecidableLEDivisibilityPoset (S : Set ℕ) :
    DecidableRel (· ≤ · : DivisibilityPoset S → DivisibilityPoset S → Prop) :=
  fun a b ↦ inferInstanceAs (Decidable (a.1 ∣ b.1))

/-- The divisor graph `divisorSubgraph S` coincides with the comparability graph of
`DivisibilityPoset S`. -/
def Papers.arxiv_2501_16233.divisorSubgraphIsoComparabilityDivisibilityPoset (S : Set ℕ) :
    divisorSubgraph S ≃g comparabilityGraph (DivisibilityPoset S) where
  toFun a := a
  invFun a := a
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.divisorSubgraphIsoComparabilityDivisibilityPoset_apply
    (S : Set ℕ) (a : S) :
    (divisorSubgraphIsoComparabilityDivisibilityPoset S a).1 = a.1 := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.divisorSubgraphIsoComparabilityDivisibilityPoset_symm_apply
    (S : Set ℕ) (a : DivisibilityPoset S) :
    ((divisorSubgraphIsoComparabilityDivisibilityPoset S).symm a).1 = a.1 := rfl

/-- Every finite partial order `P` has a comparability graph isomorphic to a divisor graph
`divisorSubgraph S` on a set `S` of positive integers, constructed via distinct primes indexed by
the principal down-sets `{y : P | y ≤ x}`. -/
theorem Papers.arxiv_2501_16233.exists_divisorSubgraph_iso_comparabilityGraph
    (P : Type*) [PartialOrder P] [Finite P] :
    ∃ S : Set ℕ, (∀ m ∈ S, 0 < m) ∧ Nonempty (comparabilityGraph P ≃g divisorSubgraph S) := by
  classical
  let _ := Fintype.ofFinite P
  let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
  let p : P → ℕ := fun z ↦ Nat.nth Nat.Prime (e z)
  have hp_prime : ∀ z : P, (p z).Prime := fun z ↦
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (e z)
  have hp_inj : Function.Injective p :=
    (Nat.nth_injective Nat.infinite_setOfPred_prime).comp (Fin.val_injective.comp e.injective)
  let f : P → ℕ := fun x ↦ ∏ y ∈ Finset.univ.filter (· ≤ x), p y
  have hf_pos : ∀ x : P, 0 < f x := fun x ↦
    Finset.prod_pos fun y _ ↦ (hp_prime y).pos
  have hdvd_prod : ∀ {x : P} {T : Finset P},
      p x ∣ ∏ y ∈ T, p y → ∃ z ∈ T, p x ∣ p z := by
    intro x T
    induction T using Finset.induction_on with
    | empty =>
      intro h
      exact ((hp_prime x).not_dvd_one (by simpa using h)).elim
    | insert a T ha ih =>
      rw [Finset.prod_insert ha, (hp_prime x).dvd_mul]
      rintro (h | h)
      · exact ⟨a, Finset.mem_insert_self a T, h⟩
      · obtain ⟨z, hz, hxz⟩ := ih h
        exact ⟨z, Finset.mem_insert_of_mem hz, hxz⟩
  have hf_le_iff : ∀ x y : P, x ≤ y ↔ f x ∣ f y := by
    intro x y
    refine ⟨fun hxy ↦ Finset.prod_dvd_prod_of_subset _ _ _ fun z hz ↦ ?_, fun hdvd ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz.trans hxy
    · have hpx : p x ∣ f x := Finset.dvd_prod_of_mem p (by simp)
      obtain ⟨z, hz, hpxz⟩ := hdvd_prod (hpx.trans hdvd)
      have hxz_eq : p x = p z := (((hp_prime z).dvd_iff_eq (hp_prime x).ne_one).mp hpxz).symm
      rw [hp_inj hxz_eq]
      exact (Finset.mem_filter.mp hz).2
  have hf_inj : Function.Injective f := fun x y hxy ↦
    le_antisymm ((hf_le_iff x y).mpr (hxy ▸ dvd_refl _))
      ((hf_le_iff y x).mpr (hxy ▸ dvd_refl _))
  refine ⟨Set.range f, ?_, ?_⟩
  · rintro m ⟨x, rfl⟩
    exact hf_pos x
  · let φ : P ≃ Set.range f := Equiv.ofInjective f hf_inj
    refine ⟨{ toEquiv := φ, map_rel_iff' := fun {x y} ↦ ?_ }⟩
    simp only [divisorSubgraph_adj, comparabilityGraph_adj, ne_eq]
    have hd1 : (φ x).1 ∣ (φ y).1 ↔ x ≤ y := (hf_le_iff x y).symm
    have hd2 : (φ y).1 ∣ (φ x).1 ↔ y ≤ x := (hf_le_iff y x).symm
    simp [hd1, hd2]

/-- The divisibility poset `P_{D(n)}` on the positive divisors of `n`. -/
abbrev Papers.arxiv_2501_16233.DivisorPoset (n : ℕ) : Type :=
  DivisibilityPoset (n.divisors : Set ℕ)

/-- Fintype instance on `DivisorPoset n`. -/
instance Papers.arxiv_2501_16233.instFintypeDivisorPoset (n : ℕ) :
    Fintype (DivisorPoset n) :=
  Fintype.ofEquiv {d : ℕ // d ∈ n.divisors}
    { toFun := fun d ↦ ⟨d.1, d.2⟩
      invFun := fun d ↦ ⟨d.1, d.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Any element `a : DivisorPoset n` has `a.1 ∈ n.divisors`. -/
theorem Papers.arxiv_2501_16233.divisorPoset_mem_divisors {n : ℕ} (a : DivisorPoset n) :
    a.1 ∈ n.divisors := a.2

/-- Every element of `DivisorPoset n` has a strictly positive underlying natural number. -/
theorem Papers.arxiv_2501_16233.divisorPoset_pos {n : ℕ} (a : DivisorPoset n) : 0 < a.1 :=
  Nat.pos_of_mem_divisors (divisorPoset_mem_divisors a)

/-- Every element of `DivisorPoset n` divides `n`. -/
theorem Papers.arxiv_2501_16233.divisorPoset_dvd {n : ℕ} (a : DivisorPoset n) : a.1 ∣ n :=
  Nat.dvd_of_mem_divisors (divisorPoset_mem_divisors a)

/-- The divisor graph `D(n)` on the set of positive divisors `{d : ℕ // d ∈ n.divisors}` of `n`,
where two distinct divisors are adjacent if and only if one divides the other. -/
def Papers.arxiv_2501_16233.divisorGraph (n : ℕ) :
    SimpleGraph {d : ℕ // d ∈ n.divisors} where
  Adj a b := a ≠ b ∧ (a.1 ∣ b.1 ∨ b.1 ∣ a.1)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `divisorGraph`. -/
theorem Papers.arxiv_2501_16233.divisorGraph_def (n : ℕ) :
    divisorGraph n =
      { Adj := fun a b ↦ a ≠ b ∧ (a.1 ∣ b.1 ∨ b.1 ∣ a.1)
        symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.symm⟩⟩
        loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.divisorGraph_adj {n : ℕ}
    {a b : {d : ℕ // d ∈ n.divisors}} :
    (divisorGraph n).Adj a b ↔ a ≠ b ∧ (a.1 ∣ b.1 ∨ b.1 ∣ a.1) := Iff.rfl

/-- Decidable adjacency on `divisorGraph n`. -/
instance Papers.arxiv_2501_16233.instDecidableRelDivisorGraphAdj (n : ℕ) :
    DecidableRel (divisorGraph n).Adj :=
  fun a b ↦ decidable_of_iff (a ≠ b ∧ (a.1 ∣ b.1 ∨ b.1 ∣ a.1)) divisorGraph_adj.symm

/-- Graph isomorphism identifying `divisorGraph n` with the comparability graph of
`DivisorPoset n`. -/
def Papers.arxiv_2501_16233.divisorGraphIsoComparabilityDivisorPoset (n : ℕ) :
    divisorGraph n ≃g comparabilityGraph (DivisorPoset n) where
  toFun a := ⟨a.1, a.2⟩
  invFun a := ⟨a.1, a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {a b} :=
    and_congr
      ⟨fun h h' ↦ h (by subst h'; rfl), fun h h' ↦ h (Subtype.ext (congrArg Subtype.val h'))⟩
      Iff.rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.divisorGraphIsoComparabilityDivisorPoset_apply (n : ℕ)
    (a : {d : ℕ // d ∈ n.divisors}) :
    (divisorGraphIsoComparabilityDivisorPoset n a).1 = a.1 := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.divisorGraphIsoComparabilityDivisorPoset_symm_apply (n : ℕ)
    (a : DivisorPoset n) :
    ((divisorGraphIsoComparabilityDivisorPoset n).symm a).1 = a.1 := rfl

/-! ### Cartesian product $C(a_1, \dots, a_s)$, orientation $\prec$, and $\mathrm{TCC}$ -/

/-- The Cartesian product of complete graphs $C(a_1, \dots, a_s) = \square_{i=1}^s K_{a_i + 1}$
on tuples `∀ i : Fin s, Fin (a i + 1)`. -/
def Papers.arxiv_2501_16233.cartesianCompleteGraph {s : ℕ} (a : Fin s → ℕ) :
    SimpleGraph (∀ i : Fin s, Fin (a i + 1)) :=
  SimpleGraph.piHammingGraph (fun i : Fin s ↦ Fin (a i + 1))

/-- Definitional expansion of `cartesianCompleteGraph`. -/
theorem Papers.arxiv_2501_16233.cartesianCompleteGraph_def {s : ℕ} (a : Fin s → ℕ) :
    cartesianCompleteGraph a = SimpleGraph.piHammingGraph (fun i : Fin s ↦ Fin (a i + 1)) :=
  rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.cartesianCompleteGraph_adj {s : ℕ} {a : Fin s → ℕ}
    {x y : ∀ i : Fin s, Fin (a i + 1)} :
    (cartesianCompleteGraph a).Adj x y ↔ ∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j :=
  SimpleGraph.piHammingGraph_adj

/-- Decidable adjacency on `cartesianCompleteGraph a`. -/
instance Papers.arxiv_2501_16233.instDecidableRelCartesianCompleteGraphAdj {s : ℕ}
    (a : Fin s → ℕ) : DecidableRel (cartesianCompleteGraph a).Adj :=
  fun x y ↦ decidable_of_iff (∃ i, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j)
    cartesianCompleteGraph_adj.symm

/-- Order isomorphism decomposing the grid `∀ i : Fin (s + 1), Fin (Fin.snoc a last i + 1)` into
a prefix tuple in `∀ i : Fin s, Fin (a i + 1)` and a final coordinate in `Fin (last + 1)`. -/
def Papers.arxiv_2501_16233.gridSnocOrderIso {s : ℕ} (a : Fin s → ℕ) (last : ℕ) :
    (∀ i : Fin (s + 1), Fin ((Fin.snoc a last : Fin (s + 1) → ℕ) i + 1)) ≃o
      (∀ i : Fin s, Fin (a i + 1)) × Fin (last + 1) where
  toFun x := (fun i ↦ (x i.castSucc).cast (by simp), (x (Fin.last s)).cast (by simp))
  invFun p := Fin.lastCases (p.2.cast (by simp)) (fun i ↦ (p.1 i).cast (by simp))
  left_inv x := by
    ext i
    dsimp only
    induction i using Fin.lastCases with
    | last => rw [Fin.lastCases_last, Fin.val_cast, Fin.val_cast]
    | cast j => rw [Fin.lastCases_castSucc, Fin.val_cast, Fin.val_cast]
  right_inv p := by
    refine Prod.ext (funext fun i ↦ Fin.ext ?_) (Fin.ext ?_)
    · dsimp only; rw [Fin.lastCases_castSucc, Fin.val_cast, Fin.val_cast]
    · dsimp only; rw [Fin.lastCases_last, Fin.val_cast, Fin.val_cast]
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, Prod.le_def, Pi.le_def, Fin.forall_fin_succ']
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hi := h1 i; rw [Fin.le_def, Fin.val_cast, Fin.val_cast] at hi; exact hi
      · rw [Fin.le_def, Fin.val_cast, Fin.val_cast] at h2; exact h2
    · rintro ⟨h1, h2⟩
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hi := h1 i; rw [Fin.le_def, Fin.val_cast, Fin.val_cast]; exact hi
      · rw [Fin.le_def, Fin.val_cast, Fin.val_cast]; exact h2

@[simp, grind =]
theorem Papers.arxiv_2501_16233.gridSnocOrderIso_apply {s : ℕ} (a : Fin s → ℕ) (last : ℕ)
    (x : ∀ i : Fin (s + 1), Fin ((Fin.snoc a last : Fin (s + 1) → ℕ) i + 1)) :
    gridSnocOrderIso a last x =
      (fun i ↦ (x i.castSucc).cast (by simp), (x (Fin.last s)).cast (by simp)) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.gridSnocOrderIso_symm_apply {s : ℕ} (a : Fin s → ℕ)
    (last : ℕ) (p : (∀ i : Fin s, Fin (a i + 1)) × Fin (last + 1)) :
    (gridSnocOrderIso a last).symm p =
      Fin.lastCases (p.2.cast (by simp)) (fun i ↦ (p.1 i).cast (by simp)) := rfl

/-- Inductive box-product decomposition
$C(a_1, \dots, a_s, \mathrm{last}) \simeq_g
  C(a_1, \dots, a_s) \mathbin{\square} K_{\mathrm{last}+1}$. -/
def Papers.arxiv_2501_16233.cartesianCompleteGraphSnocIsoBoxProd {s : ℕ} (a : Fin s → ℕ)
    (last : ℕ) :
    cartesianCompleteGraph (Fin.snoc a last) ≃g
      cartesianCompleteGraph a □ (⊤ : SimpleGraph (Fin (last + 1))) where
  toEquiv := (gridSnocOrderIso a last).toEquiv
  map_rel_iff' {x y} := by
    simp only [RelIso.coe_fn_toEquiv, gridSnocOrderIso_apply, SimpleGraph.boxProd_adj,
      cartesianCompleteGraph_adj, SimpleGraph.top_adj, ne_eq]
    constructor
    · rintro (⟨⟨i, hne, heq⟩, hlast⟩ | ⟨hlast, heq⟩)
      · refine ⟨i.castSucc, ?_, fun j hj ↦ ?_⟩
        · simpa [Fin.ext_iff] using hne
        · induction j using Fin.lastCases with
          | last => simpa [Fin.ext_iff] using hlast
          | cast k =>
            have hki : k ≠ i := fun h ↦ hj (congrArg Fin.castSucc h)
            simpa [Fin.ext_iff] using heq k hki
      · refine ⟨Fin.last s, ?_, fun j hj ↦ ?_⟩
        · simpa [Fin.ext_iff] using hlast
        · induction j using Fin.lastCases with
          | last => exact (hj rfl).elim
          | cast k =>
            have hk := congrArg (fun f ↦ (f k).val) heq
            simpa [Fin.ext_iff] using hk
    · rintro ⟨k, hne, heq⟩
      refine Fin.lastCases ?_ (fun i ↦ ?_) k hne heq
      · intro hne_last heq_last
        refine Or.inr ⟨?_, funext fun i ↦ ?_⟩
        · simpa [Fin.ext_iff] using hne_last
        · simp [heq_last i.castSucc (Fin.castSucc_lt_last i).ne]
      · intro hne' heq'
        refine Or.inl ⟨⟨i, ?_, fun j hji ↦ ?_⟩, ?_⟩
        · simpa [Fin.ext_iff] using hne'
        · simp [heq' j.castSucc (fun h ↦ hji (Fin.castSucc_inj.mp h))]
        · simp [heq' (Fin.last s) (Fin.castSucc_lt_last i).ne']

@[simp, grind =]
theorem Papers.arxiv_2501_16233.cartesianCompleteGraphSnocIsoBoxProd_apply {s : ℕ}
    (a : Fin s → ℕ) (last : ℕ)
    (x : ∀ i : Fin (s + 1), Fin ((Fin.snoc a last : Fin (s + 1) → ℕ) i + 1)) :
    cartesianCompleteGraphSnocIsoBoxProd a last x = gridSnocOrderIso a last x := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.cartesianCompleteGraphSnocIsoBoxProd_symm_apply {s : ℕ}
    (a : Fin s → ℕ) (last : ℕ) (p : (∀ i : Fin s, Fin (a i + 1)) × Fin (last + 1)) :
    (cartesianCompleteGraphSnocIsoBoxProd a last).symm p =
      (gridSnocOrderIso a last).symm p := rfl

/-- The single-coordinate strict step orientation `x ≺ y` on `∀ i : Fin s, Fin (a i + 1)`:
`x` and `y` agree at all coordinates except a unique `k : Fin s` where `x k < y k`. -/
def Papers.arxiv_2501_16233.coordStep {s : ℕ} {a : Fin s → ℕ}
    (x y : ∀ i : Fin s, Fin (a i + 1)) : Prop :=
  ∃ k : Fin s, x k < y k ∧ ∀ i : Fin s, i ≠ k → x i = y i

/-- Definitional expansion of `coordStep`. -/
theorem Papers.arxiv_2501_16233.coordStep_def {s : ℕ} {a : Fin s → ℕ}
    (x y : ∀ i : Fin s, Fin (a i + 1)) :
    coordStep x y = ∃ k : Fin s, x k < y k ∧ ∀ i : Fin s, i ≠ k → x i = y i := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.coordStep_iff {s : ℕ} {a : Fin s → ℕ}
    {x y : ∀ i : Fin s, Fin (a i + 1)} :
    coordStep x y ↔ ∃ k : Fin s, x k < y k ∧ ∀ i : Fin s, i ≠ k → x i = y i := Iff.rfl

/-- Every edge of `cartesianCompleteGraph a` is oriented by `coordStep` in one of the two
directions. -/
theorem Papers.arxiv_2501_16233.cartesianCompleteGraph_adj_iff_coordStep
    {s : ℕ} {a : Fin s → ℕ} {x y : ∀ i : Fin s, Fin (a i + 1)} :
    (cartesianCompleteGraph a).Adj x y ↔ coordStep x y ∨ coordStep y x := by
  simp only [cartesianCompleteGraph_adj, coordStep_iff, ne_iff_lt_or_gt]
  constructor
  · rintro ⟨k, hlt | hgt, heq⟩
    · exact Or.inl ⟨k, hlt, heq⟩
    · exact Or.inr ⟨k, hgt, fun i hi ↦ (heq i hi).symm⟩
  · rintro (⟨k, hlt, heq⟩ | ⟨k, hgt, heq⟩)
    · exact ⟨k, Or.inl hlt, heq⟩
    · exact ⟨k, Or.inr hgt, fun i hi ↦ (heq i hi).symm⟩

private lemma coordStep_lt {s : ℕ} {a : Fin s → ℕ}
    {x y : ∀ i : Fin s, Fin (a i + 1)} (h : coordStep x y) : x < y := by
  obtain ⟨k, hlt, heq⟩ := h
  refine lt_of_le_of_ne (fun i ↦ ?_) (fun he ↦ ne_of_lt hlt (congrFun he k))
  by_cases hi : i = k
  · subst hi; exact hlt.le
  · exact (heq i hi).le

private lemma transGen_coordStep_of_card_lt {s : ℕ} {a : Fin s → ℕ} :
    ∀ n : ℕ, ∀ x y : ∀ i : Fin s, Fin (a i + 1),
      x < y → (Finset.univ.filter fun i : Fin s ↦ x i < y i).card = n →
      Relation.TransGen coordStep x y
  | 0, x, y, hxy, hcard => by
    exfalso
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
    have hle : y ≤ x := fun i ↦ not_lt.mp (by simpa using hcard (Finset.mem_univ i))
    exact not_lt_of_ge hle hxy
  | n + 1, x, y, hxy, hcard => by
    classical
    have hne : (Finset.univ.filter fun i : Fin s ↦ x i < y i).Nonempty := by
      rw [← Finset.card_pos, hcard]
      exact Nat.succ_pos n
    obtain ⟨k, hk⟩ := hne
    have hxk : x k < y k := (Finset.mem_filter.mp hk).2
    let z : ∀ i : Fin s, Fin (a i + 1) := Function.update x k (y k)
    have hxz : coordStep x z := ⟨k, by simpa [z] using hxk, fun i hi ↦ by simp [z, hi]⟩
    by_cases hzy : z = y
    · exact hzy ▸ Relation.TransGen.single hxz
    · have hzy_le : z ≤ y := fun i ↦ by
        by_cases hi : i = k
        · subst hi; simp [z]
        · simp [z, hi, hxy.le i]
      have hzy_lt : z < y := lt_of_le_of_ne hzy_le hzy
      have hfilter : (Finset.univ.filter fun i : Fin s ↦ z i < y i) =
          (Finset.univ.filter fun i : Fin s ↦ x i < y i).erase k := by
        ext i
        by_cases hi : i = k
        · subst hi; simp [z]
        · simp [z, hi]
      have hcard_z : (Finset.univ.filter fun i : Fin s ↦ z i < y i).card = n := by
        have hsub := Finset.card_erase_add_one hk
        rw [hfilter]
        rw [hcard] at hsub
        omega
      exact Relation.TransGen.head hxz (transGen_coordStep_of_card_lt n z y hzy_lt hcard_z)

/-- The transitive closure of the single-coordinate step relation `coordStep` coincides with the
strict componentwise partial order `<` on `∀ i : Fin s, Fin (a i + 1)`. -/
theorem Papers.arxiv_2501_16233.transGen_coordStep_iff_lt {s : ℕ} {a : Fin s → ℕ}
    {x y : ∀ i : Fin s, Fin (a i + 1)} :
    Relation.TransGen coordStep x y ↔ x < y := by
  refine ⟨fun h ↦ ?_, fun h ↦ transGen_coordStep_of_card_lt _ x y h rfl⟩
  induction h with
  | single hstep => exact coordStep_lt hstep
  | tail _ hstep ih => exact lt_trans ih (coordStep_lt hstep)

/-- The transitive closure comparability graph $\mathrm{TCC}(a_1, \dots, a_s)$ on
`∀ i : Fin s, Fin (a i + 1)`, defined via the transitive closure of `coordStep`. -/
def Papers.arxiv_2501_16233.tccGraph {s : ℕ} (a : Fin s → ℕ) :
    SimpleGraph (∀ i : Fin s, Fin (a i + 1)) where
  Adj x y := Relation.TransGen coordStep x y ∨ Relation.TransGen coordStep y x
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ h.elim (fun hx ↦ lt_irrefl x (transGen_coordStep_iff_lt.mp hx))
    (fun hx ↦ lt_irrefl x (transGen_coordStep_iff_lt.mp hx))⟩

/-- Definitional expansion of `tccGraph`. -/
theorem Papers.arxiv_2501_16233.tccGraph_def {s : ℕ} (a : Fin s → ℕ) :
    tccGraph a =
      { Adj := fun x y ↦ Relation.TransGen coordStep x y ∨ Relation.TransGen coordStep y x
        symm := ⟨fun _ _ h ↦ h.symm⟩
        loopless := ⟨fun x h ↦ h.elim (fun hx ↦ lt_irrefl x (transGen_coordStep_iff_lt.mp hx))
          (fun hx ↦ lt_irrefl x (transGen_coordStep_iff_lt.mp hx))⟩ } := rfl

/-- `tccGraph a` equals the comparability graph of the product partial order on
`∀ i : Fin s, Fin (a i + 1)`. -/
theorem Papers.arxiv_2501_16233.tccGraph_eq_comparabilityGraph {s : ℕ} (a : Fin s → ℕ) :
    tccGraph a = comparabilityGraph (∀ i : Fin s, Fin (a i + 1)) := by
  ext x y
  change (Relation.TransGen coordStep x y ∨ Relation.TransGen coordStep y x) ↔
    (comparabilityGraph (∀ i : Fin s, Fin (a i + 1))).Adj x y
  rw [comparabilityGraph_adj_iff_lt, transGen_coordStep_iff_lt, transGen_coordStep_iff_lt]

@[simp, grind =]
theorem Papers.arxiv_2501_16233.tccGraph_adj {s : ℕ} {a : Fin s → ℕ}
    {x y : ∀ i : Fin s, Fin (a i + 1)} :
    (tccGraph a).Adj x y ↔ x ≠ y ∧ (x ≤ y ∨ y ≤ x) := by
  rw [tccGraph_eq_comparabilityGraph, comparabilityGraph_adj]

/-- Decidable adjacency on `tccGraph a`. -/
instance Papers.arxiv_2501_16233.instDecidableRelTccGraphAdj {s : ℕ} (a : Fin s → ℕ) :
    DecidableRel (tccGraph a).Adj :=
  fun x y ↦ decidable_of_iff (x ≠ y ∧ (x ≤ y ∨ y ≤ x)) tccGraph_adj.symm

/-- Strict order characterization of adjacency in `tccGraph a`. -/
theorem Papers.arxiv_2501_16233.tccGraph_adj_iff_lt {s : ℕ} {a : Fin s → ℕ}
    {x y : ∀ i : Fin s, Fin (a i + 1)} :
    (tccGraph a).Adj x y ↔ x < y ∨ y < x := by
  rw [tccGraph_eq_comparabilityGraph, comparabilityGraph_adj_iff_lt]

/-- For `s ≤ 1`, `tccGraph a` is a complete graph. -/
theorem Papers.arxiv_2501_16233.tccGraph_eq_top_of_le_one {s : ℕ} (hs : s ≤ 1)
    (a : Fin s → ℕ) : tccGraph a = ⊤ := by
  rw [tccGraph_eq_comparabilityGraph, comparabilityGraph_eq_top_iff_isChain]
  intro x _ y _ _
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs with rfl | rfl
  · exact Or.inl fun i ↦ Fin.elim0 i
  · rcases le_total (x 0) (y 0) with h | h
    · exact Or.inl fun i ↦ by rwa [Fin.eq_zero i]
    · exact Or.inr fun i ↦ by rwa [Fin.eq_zero i]

/-- Coordinate permutation invariance of `tccGraph`. -/
def Papers.arxiv_2501_16233.tccGraphPermIso {s : ℕ} (a : Fin s → ℕ)
    (σ : Equiv.Perm (Fin s)) : tccGraph a ≃g tccGraph (a ∘ σ) where
  toFun x j := x (σ j)
  invFun y i := (y (σ.symm i)).cast (by simp)
  left_inv x := by
    ext i
    simp only [Fin.val_cast]
    exact congrArg (fun j ↦ (x j).val) (σ.apply_symm_apply i)
  right_inv y := by
    ext j
    simp only [Fin.val_cast]
    exact congrArg (fun k ↦ (y k).val) (σ.symm_apply_apply j)
  map_rel_iff' {x y} := by
    dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    simp only [tccGraph_adj, ne_eq, Pi.le_def]
    have hfun : (fun j ↦ x (σ j)) = (fun j ↦ y (σ j)) ↔ x = y := by
      constructor
      · intro h
        ext i
        have hi := congrArg (fun f ↦ f (σ.symm i)) h
        dsimp only at hi
        rw [Equiv.apply_symm_apply] at hi
        exact congrArg Fin.val hi
      · intro h; subst h; rfl
    have hle1 : (∀ j, x (σ j) ≤ y (σ j)) ↔ ∀ i, x i ≤ y i :=
      ⟨fun h i ↦ by have hi := h (σ.symm i); rwa [Equiv.apply_symm_apply] at hi,
        fun h j ↦ h (σ j)⟩
    have hle2 : (∀ j, y (σ j) ≤ x (σ j)) ↔ ∀ i, y i ≤ x i :=
      ⟨fun h i ↦ by have hi := h (σ.symm i); rwa [Equiv.apply_symm_apply] at hi,
        fun h j ↦ h (σ j)⟩
    rw [hfun, hle1, hle2]

@[simp, grind =]
theorem Papers.arxiv_2501_16233.tccGraphPermIso_apply {s : ℕ} (a : Fin s → ℕ)
    (σ : Equiv.Perm (Fin s)) (x : ∀ i : Fin s, Fin (a i + 1)) :
    tccGraphPermIso a σ x = fun j ↦ x (σ j) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.tccGraphPermIso_symm_apply {s : ℕ} (a : Fin s → ℕ)
    (σ : Equiv.Perm (Fin s)) (y : ∀ j : Fin s, Fin ((a ∘ σ) j + 1)) :
    (tccGraphPermIso a σ).symm y = fun i ↦ (y (σ.symm i)).cast (by simp) := rfl

/-- Coordinate reversal isomorphism `tccGraph a ≃g tccGraph (a ∘ Fin.revPerm)`. -/
def Papers.arxiv_2501_16233.tccGraphRevIso {s : ℕ} (a : Fin s → ℕ) :
    tccGraph a ≃g tccGraph (a ∘ Fin.revPerm) :=
  tccGraphPermIso a Fin.revPerm

@[simp, grind =]
theorem Papers.arxiv_2501_16233.tccGraphRevIso_apply {s : ℕ} (a : Fin s → ℕ)
    (x : ∀ i : Fin s, Fin (a i + 1)) :
    tccGraphRevIso a x = fun j ↦ x (Fin.revPerm j) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.tccGraphRevIso_symm_apply {s : ℕ} (a : Fin s → ℕ)
    (y : ∀ j : Fin s, Fin ((a ∘ Fin.revPerm) j + 1)) :
    (tccGraphRevIso a).symm y = fun i ↦ (y (Fin.revPerm.symm i)).cast (by simp) := rfl

/-- Snoc decomposition of `tccGraph (Fin.snoc a last)` as the comparability graph of the product
poset `(∀ i : Fin s, Fin (a i + 1)) × Fin (last + 1)`. -/
def Papers.arxiv_2501_16233.tccGraphSnocIsoComparabilityProd {s : ℕ} (a : Fin s → ℕ)
    (last : ℕ) :
    tccGraph (Fin.snoc a last) ≃g
      comparabilityGraph ((∀ i : Fin s, Fin (a i + 1)) × Fin (last + 1)) where
  toEquiv := (gridSnocOrderIso a last).toEquiv
  map_rel_iff' {x y} := by
    simp only [RelIso.coe_fn_toEquiv, comparabilityGraph_adj, tccGraph_adj, ne_eq,
      EquivLike.apply_eq_iff_eq, OrderIso.le_iff_le]

@[simp, grind =]
theorem Papers.arxiv_2501_16233.tccGraphSnocIsoComparabilityProd_apply {s : ℕ}
    (a : Fin s → ℕ) (last : ℕ)
    (x : ∀ i : Fin (s + 1), Fin ((Fin.snoc a last : Fin (s + 1) → ℕ) i + 1)) :
    tccGraphSnocIsoComparabilityProd a last x = gridSnocOrderIso a last x := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.tccGraphSnocIsoComparabilityProd_symm_apply {s : ℕ}
    (a : Fin s → ℕ) (last : ℕ) (p : (∀ i : Fin s, Fin (a i + 1)) × Fin (last + 1)) :
    (tccGraphSnocIsoComparabilityProd a last).symm p = (gridSnocOrderIso a last).symm p := rfl

/-! ### Hamming graphs, $\mathrm{TC}(H_s)$, and $\mathrm{TC}^*(H_s)$ -/

/-- When all coordinate upper bounds equal `q - 1` (for `1 ≤ q`), `cartesianCompleteGraph` is
isomorphic to `SimpleGraph.uniformHammingGraph s q`. -/
def Papers.arxiv_2501_16233.cartesianCompleteGraphConstIsoUniformHammingGraph
    {s q : ℕ} (hq : 1 ≤ q) :
    cartesianCompleteGraph (fun _ : Fin s ↦ q - 1) ≃g SimpleGraph.uniformHammingGraph s q where
  toFun x i := (x i).cast (Nat.sub_add_cancel hq)
  invFun y i := (y i).cast (Nat.sub_add_cancel hq).symm
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {x y} := by
    dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    simp only [SimpleGraph.uniformHammingGraph_adj, cartesianCompleteGraph_adj, ne_eq,
      Fin.ext_iff, Fin.val_cast]

@[simp, grind =]
theorem Papers.arxiv_2501_16233.cartesianCompleteGraphConstIsoUniformHammingGraph_apply
    {s q : ℕ} (hq : 1 ≤ q) (x : ∀ _ : Fin s, Fin ((q - 1) + 1)) :
    cartesianCompleteGraphConstIsoUniformHammingGraph hq x =
      fun i ↦ (x i).cast (Nat.sub_add_cancel hq) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.cartesianCompleteGraphConstIsoUniformHammingGraph_symm_apply
    {s q : ℕ} (hq : 1 ≤ q) (y : Fin s → Fin q) :
    (cartesianCompleteGraphConstIsoUniformHammingGraph hq).symm y =
      fun i ↦ (y i).cast (Nat.sub_add_cancel hq).symm := rfl

/-- When all coordinate upper bounds equal `1`, `cartesianCompleteGraph` is isomorphic to the
$s$-dimensional hypercube graph `SimpleGraph.hypercubeGraph s`. -/
def Papers.arxiv_2501_16233.cartesianCompleteGraphOneIsoHypercubeGraph (s : ℕ) :
    cartesianCompleteGraph (fun _ : Fin s ↦ 1) ≃g SimpleGraph.hypercubeGraph s :=
  (cartesianCompleteGraphConstIsoUniformHammingGraph (s := s) (q := 2) (by decide)).trans
    (SimpleGraph.uniformHammingGraphTwoIsoHypercubeGraph s)

@[simp, grind =]
theorem Papers.arxiv_2501_16233.cartesianCompleteGraphOneIsoHypercubeGraph_apply (s : ℕ)
    (x : ∀ _ : Fin s, Fin (1 + 1)) :
    cartesianCompleteGraphOneIsoHypercubeGraph s x = fun i ↦ finTwoEquiv (x i) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.cartesianCompleteGraphOneIsoHypercubeGraph_symm_apply (s : ℕ)
    (y : Fin s → Bool) :
    (cartesianCompleteGraphOneIsoHypercubeGraph s).symm y =
      fun i ↦ finTwoEquiv.symm (y i) := rfl

/-- The transitive closure $\mathrm{TC}(H_s)$ of the $s$-dimensional hypercube, realized on
`Fin s → Fin 2` as `tccGraph (fun _ : Fin s ↦ 1)`. -/
def Papers.arxiv_2501_16233.tcHypercube (s : ℕ) : SimpleGraph (Fin s → Fin 2) :=
  tccGraph (fun _ : Fin s ↦ 1)

/-- Definitional expansion of `tcHypercube`. -/
theorem Papers.arxiv_2501_16233.tcHypercube_def (s : ℕ) :
    tcHypercube s = tccGraph (fun _ : Fin s ↦ 1) := rfl

/-- `tcHypercube s` equals the comparability graph of `Fin s → Fin 2`. -/
theorem Papers.arxiv_2501_16233.tcHypercube_eq_comparabilityGraph (s : ℕ) :
    tcHypercube s = comparabilityGraph (Fin s → Fin 2) :=
  tccGraph_eq_comparabilityGraph (fun _ : Fin s ↦ 1)

@[simp, grind =]
theorem Papers.arxiv_2501_16233.tcHypercube_adj {s : ℕ} {x y : Fin s → Fin 2} :
    (tcHypercube s).Adj x y ↔ x ≠ y ∧ (x ≤ y ∨ y ≤ x) :=
  tccGraph_adj

/-- Decidable adjacency on `tcHypercube s`. -/
instance Papers.arxiv_2501_16233.instDecidableRelTcHypercubeAdj (s : ℕ) :
    DecidableRel (tcHypercube s).Adj :=
  fun x y ↦ decidable_of_iff (x ≠ y ∧ (x ≤ y ∨ y ≤ x)) tcHypercube_adj.symm

/-- Strict order characterization of adjacency in `tcHypercube s`. -/
theorem Papers.arxiv_2501_16233.tcHypercube_adj_iff_lt {s : ℕ} {x y : Fin s → Fin 2} :
    (tcHypercube s).Adj x y ↔ x < y ∨ y < x :=
  tccGraph_adj_iff_lt

/-- Order isomorphism between binary tuples `Fin s → Fin 2` and subsets `Finset (Fin s)`
ordered by inclusion. -/
def Papers.arxiv_2501_16233.finTwoFunOrderIsoFinset (s : ℕ) :
    (Fin s → Fin 2) ≃o Finset (Fin s) where
  toFun x := Finset.univ.filter fun i ↦ x i = 1
  invFun A i := if i ∈ A then 1 else 0
  left_inv x := by
    ext i
    generalize ha : x i = a
    fin_cases a <;> simp_all
  right_inv A := by
    ext i
    simp
  map_rel_iff' {x y} := by
    simp only [Equiv.coe_fn_mk, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      Pi.le_def]
    refine ⟨fun h i ↦ ?_, fun h i hx ↦ ?_⟩
    · by_cases hxi : x i = 1
      · rw [hxi, h hxi]
      · have h0 : x i = 0 := by
          generalize ha : x i = a at hxi ⊢
          fin_cases a <;> simp_all
        rw [h0]
        exact Fin.zero_le _
    · exact le_antisymm (Fin.le_last _) (hx ▸ h i)

@[simp, grind =]
theorem Papers.arxiv_2501_16233.finTwoFunOrderIsoFinset_apply (s : ℕ) (x : Fin s → Fin 2) :
    finTwoFunOrderIsoFinset s x = Finset.univ.filter (fun i ↦ x i = 1) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.finTwoFunOrderIsoFinset_symm_apply (s : ℕ)
    (A : Finset (Fin s)) :
    (finTwoFunOrderIsoFinset s).symm A = fun i ↦ if i ∈ A then 1 else 0 := rfl

/-- Boolean-lattice isomorphism identifying `tcHypercube s` with the comparability graph of
`Finset (Fin s)` ordered by subset inclusion. -/
def Papers.arxiv_2501_16233.tcHypercubeIsoFinsetComparability (s : ℕ) :
    tcHypercube s ≃g comparabilityGraph (Finset (Fin s)) where
  toEquiv := (finTwoFunOrderIsoFinset s).toEquiv
  map_rel_iff' {x y} := by
    simp only [RelIso.coe_fn_toEquiv, comparabilityGraph_adj, tcHypercube_adj, ne_eq,
      EquivLike.apply_eq_iff_eq, OrderIso.le_iff_le]

@[simp, grind =]
theorem Papers.arxiv_2501_16233.tcHypercubeIsoFinsetComparability_apply (s : ℕ)
    (x : Fin s → Fin 2) :
    tcHypercubeIsoFinsetComparability s x = Finset.univ.filter (fun i ↦ x i = 1) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.tcHypercubeIsoFinsetComparability_symm_apply (s : ℕ)
    (A : Finset (Fin s)) :
    (tcHypercubeIsoFinsetComparability s).symm A = fun i ↦ if i ∈ A then 1 else 0 := rfl

/-- Predicate stating that a tuple `x : Fin s → α` is non-uniform, i.e., takes at least two
distinct values at two coordinates. -/
def Papers.arxiv_2501_16233.IsNonUniformTuple {s : ℕ} {α : Type*} (x : Fin s → α) : Prop :=
  ∃ i j : Fin s, x i ≠ x j

/-- Definitional expansion of `IsNonUniformTuple`. -/
theorem Papers.arxiv_2501_16233.isNonUniformTuple_def {s : ℕ} {α : Type*} (x : Fin s → α) :
    IsNonUniformTuple x = ∃ i j : Fin s, x i ≠ x j := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.isNonUniformTuple_iff {s : ℕ} {α : Type*}
    {x : Fin s → α} : IsNonUniformTuple x ↔ ∃ i j : Fin s, x i ≠ x j := Iff.rfl

/-- Decidability of `IsNonUniformTuple` when coordinate equality is decidable. -/
instance Papers.arxiv_2501_16233.instDecidablePredIsNonUniformTuple {s : ℕ} {α : Type*}
    [DecidableEq α] : DecidablePred (IsNonUniformTuple (s := s) (α := α)) :=
  fun x ↦ decidable_of_iff (∃ i j : Fin s, x i ≠ x j) isNonUniformTuple_iff.symm

/-- For binary tuples `x : Fin s → Fin 2`, non-uniformity is equivalent to being neither the
all-zeros tuple nor the all-ones tuple, for every `s : ℕ`. -/
theorem Papers.arxiv_2501_16233.isNonUniformTuple_fin_two_iff {s : ℕ} {x : Fin s → Fin 2} :
    IsNonUniformTuple x ↔ x ≠ (fun _ ↦ 0) ∧ x ≠ (fun _ ↦ 1) := by
  refine ⟨fun ⟨i, j, hij⟩ ↦ ⟨fun h0 ↦ hij ?_, fun h1 ↦ hij ?_⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  · simp [h0]
  · simp [h1]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h0
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h1
    refine ⟨i, j, ?_⟩
    generalize hxi : x i = a
    generalize hxj : x j = b
    fin_cases a <;> fin_cases b <;> simp_all

/-- The truncated transitive closure $\mathrm{TC}^*(H_s) = \mathrm{TC}(H_s) \setminus
\{\mathbf{0}, \mathbf{1}\}$, defined as the induced subgraph on non-uniform tuples. -/
def Papers.arxiv_2501_16233.tcTruncHypercube (s : ℕ) :
    SimpleGraph {x : Fin s → Fin 2 // IsNonUniformTuple x} :=
  (tcHypercube s).induce {x : Fin s → Fin 2 | IsNonUniformTuple x}

/-- Definitional expansion of `tcTruncHypercube`. -/
theorem Papers.arxiv_2501_16233.tcTruncHypercube_def (s : ℕ) :
    tcTruncHypercube s = (tcHypercube s).induce {x : Fin s → Fin 2 | IsNonUniformTuple x} := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.tcTruncHypercube_adj {s : ℕ}
    {x y : {x : Fin s → Fin 2 // IsNonUniformTuple x}} :
    (tcTruncHypercube s).Adj x y ↔ x ≠ y ∧ (x.1 ≤ y.1 ∨ y.1 ≤ x.1) := by
  rw [tcTruncHypercube_def, SimpleGraph.induce_adj, tcHypercube_adj, ne_eq, ne_eq,
    Subtype.ext_iff]

/-- Decidable adjacency on `tcTruncHypercube s`. -/
instance Papers.arxiv_2501_16233.instDecidableRelTcTruncHypercubeAdj (s : ℕ) :
    DecidableRel (tcTruncHypercube s).Adj :=
  fun x y ↦ decidable_of_iff (x ≠ y ∧ (x.1 ≤ y.1 ∨ y.1 ≤ x.1)) tcTruncHypercube_adj.symm

/-- Strict order characterization of adjacency in `tcTruncHypercube s`. -/
theorem Papers.arxiv_2501_16233.tcTruncHypercube_adj_iff_lt {s : ℕ}
    {x y : {x : Fin s → Fin 2 // IsNonUniformTuple x}} :
    (tcTruncHypercube s).Adj x y ↔ x.1 < y.1 ∨ y.1 < x.1 := by
  rw [tcTruncHypercube_def, SimpleGraph.induce_adj, tcHypercube_adj_iff_lt]

/-- Identification of the vertex set of `tcTruncHypercube s` with the complement of the two
universal tuples `fun _ ↦ 0` and `fun _ ↦ 1`. -/
theorem Papers.arxiv_2501_16233.tcTruncHypercube_vertex_iff (s : ℕ) :
    {x : Fin s → Fin 2 | IsNonUniformTuple x} =
      {x : Fin s → Fin 2 | x ≠ (fun _ ↦ 0) ∧ x ≠ (fun _ ↦ 1)} := by
  ext x
  exact isNonUniformTuple_fin_two_iff

/-- Canonical graph embedding of `tcTruncHypercube s` into `tcHypercube s`. -/
def Papers.arxiv_2501_16233.tcTruncHypercubeEmbedding (s : ℕ) :
    tcTruncHypercube s ↪g tcHypercube s :=
  SimpleGraph.Embedding.induce {x : Fin s → Fin 2 | IsNonUniformTuple x}

@[simp, grind =]
theorem Papers.arxiv_2501_16233.tcTruncHypercubeEmbedding_apply (s : ℕ)
    (x : {x : Fin s → Fin 2 // IsNonUniformTuple x}) :
    tcTruncHypercubeEmbedding s x = x.1 := rfl

/-- Graph isomorphism identifying `tcTruncHypercube s` with the comparability graph of nonempty
proper subsets of `Fin s`. -/
def Papers.arxiv_2501_16233.tcTruncHypercubeIsoProperFinset (s : ℕ) :
    tcTruncHypercube s ≃g
      comparabilityGraph {A : Finset (Fin s) // A.Nonempty ∧ A ≠ Finset.univ} where
  toFun x := ⟨finTwoFunOrderIsoFinset s x.1, by
    have hx := isNonUniformTuple_fin_two_iff.mp x.2
    refine ⟨Finset.nonempty_iff_ne_empty.mpr fun h ↦ hx.1 (funext fun i ↦ ?_),
      fun h ↦ hx.2 (funext fun i ↦ ?_)⟩
    · have hi : i ∉ finTwoFunOrderIsoFinset s x.1 := by simp [h]
      simp only [finTwoFunOrderIsoFinset_apply, Finset.mem_filter, Finset.mem_univ,
        true_and] at hi
      generalize ha : x.1 i = a
      fin_cases a
      · rfl
      · exact (hi ha).elim
    · have hi : i ∈ finTwoFunOrderIsoFinset s x.1 := by simp [h]
      simpa using hi⟩
  invFun A := ⟨(finTwoFunOrderIsoFinset s).symm A.1, by
    rw [isNonUniformTuple_fin_two_iff]
    refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · have hemp : A.1 = ∅ := by
        rw [← (finTwoFunOrderIsoFinset s).apply_symm_apply A.1, h0]
        ext i; simp
      exact (Finset.nonempty_iff_ne_empty.mp A.2.1) hemp
    · have huniv : A.1 = Finset.univ := by
        rw [← (finTwoFunOrderIsoFinset s).apply_symm_apply A.1, h1]
        ext i; simp
      exact A.2.2 huniv⟩
  left_inv x := Subtype.ext ((finTwoFunOrderIsoFinset s).left_inv x.1)
  right_inv A := Subtype.ext ((finTwoFunOrderIsoFinset s).right_inv A.1)
  map_rel_iff' {x y} := by
    dsimp only [RelIso.coe_fn_mk, Equiv.coe_fn_mk]
    simp only [comparabilityGraph_adj, tcTruncHypercube_adj, ne_eq, Subtype.ext_iff,
      EquivLike.apply_eq_iff_eq, Subtype.mk_le_mk, OrderIso.le_iff_le]

@[simp, grind =]
theorem Papers.arxiv_2501_16233.tcTruncHypercubeIsoProperFinset_apply (s : ℕ)
    (x : {x : Fin s → Fin 2 // IsNonUniformTuple x}) :
    (tcTruncHypercubeIsoProperFinset s x).1 = Finset.univ.filter (fun i ↦ x.1 i = 1) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.tcTruncHypercubeIsoProperFinset_symm_apply (s : ℕ)
    (A : {A : Finset (Fin s) // A.Nonempty ∧ A ≠ Finset.univ}) :
    ((tcTruncHypercubeIsoProperFinset s).symm A).1 = fun i ↦ if i ∈ A.1 then 1 else 0 := rfl

/-! ### Isomorphism between $D(n)$ and $\mathrm{TCC}(a_1, \dots, a_s)$ -/

/-- Explicit order isomorphism between the divisibility poset `DivisorPoset (∏ i, p i ^ a i)`
and the product poset `∀ i : Fin s, Fin (a i + 1)` via prime-power exponents. -/
def Papers.arxiv_2501_16233.divisorPosetProdPrimePowOrderIsoGrid {s : ℕ} {p a : Fin s → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    DivisorPoset (∏ i, p i ^ a i) ≃o (∀ i : Fin s, Fin (a i + 1)) where
  toFun d i := ⟨d.1.factorization (p i), by
    have hd_dvd : d.1 ∣ ∏ j : Fin s, p j ^ a j := (Nat.mem_divisors.mp d.2).1
    have hN_ne : (∏ j : Fin s, p j ^ a j) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero (a j) (hp j).ne_zero
    have hd_ne : d.1 ≠ 0 := ne_zero_of_dvd_ne_zero hN_ne hd_dvd
    have hle := (Nat.factorization_le_iff_dvd hd_ne hN_ne).mpr hd_dvd (p i)
    have hfac : (∏ j : Fin s, p j ^ a j).factorization (p i) = a i := by
      rw [Nat.factorization_prod (fun j _ ↦ pow_ne_zero (a j) (hp j).ne_zero),
        Finsupp.finsetSum_apply]
      simp only [(hp _).factorization_pow, Finsupp.single_apply]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [hinj.ne hji]
      · simp
    rw [hfac] at hle
    exact Nat.lt_succ_of_le hle⟩
  invFun x := ⟨∏ i : Fin s, p i ^ (x i : ℕ), Nat.mem_divisors.mpr
    ⟨Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ Nat.pow_dvd_pow (p i) (Nat.lt_succ_iff.mp (x i).2),
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (a i) (hp i).ne_zero⟩⟩
  left_inv d := by
    ext
    have hd_dvd : d.1 ∣ ∏ i : Fin s, p i ^ a i := (Nat.mem_divisors.mp d.2).1
    have hN_ne : (∏ i : Fin s, p i ^ a i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (a i) (hp i).ne_zero
    have hd_ne : d.1 ≠ 0 := ne_zero_of_dvd_ne_zero hN_ne hd_dvd
    have hle : d.1.factorization ≤ (∏ i : Fin s, p i ^ a i).factorization :=
      (Nat.factorization_le_iff_dvd hd_ne hN_ne).mpr hd_dvd
    have hsub : d.1.factorization.support ⊆ Finset.univ.image p := by
      intro q hq
      by_contra hnot
      have hq_zero : (∏ j : Fin s, p j ^ a j).factorization q = 0 := by
        rw [Nat.factorization_prod (fun j _ ↦ pow_ne_zero (a j) (hp j).ne_zero),
          Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [(hp j).factorization_pow, Finsupp.single_apply, ite_eq_right]
        exact fun h ↦ (hnot (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, h⟩)).elim
      exact Finsupp.mem_support_iff.mp hq (Nat.eq_zero_of_le_zero ((hle q).trans_eq hq_zero))
    calc
      (∏ i : Fin s, p i ^ d.1.factorization (p i))
          = ∏ q ∈ Finset.univ.image p, q ^ d.1.factorization q := by
        rw [Finset.prod_image fun i _ j _ hij ↦ hinj hij]
      _ = ∏ q ∈ d.1.factorization.support, q ^ d.1.factorization q := by
        refine (Finset.prod_subset hsub fun q _ hq ↦ ?_).symm
        rw [Finsupp.notMem_support_iff.mp hq, pow_zero]
      _ = d.1 := Nat.prod_factorization_pow_eq_self hd_ne
  right_inv x := by
    ext i
    simp only
    rw [Nat.factorization_prod (fun j _ ↦ pow_ne_zero (x j : ℕ) (hp j).ne_zero),
      Finsupp.finsetSum_apply]
    simp only [(hp _).factorization_pow, Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hinj.ne hji]
    · simp
  map_rel_iff' {d₁ d₂} := by
    have hN_ne : (∏ i : Fin s, p i ^ a i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (a i) (hp i).ne_zero
    have hd₁_dvd : d₁.1 ∣ ∏ i : Fin s, p i ^ a i := (Nat.mem_divisors.mp d₁.2).1
    have hd₂_dvd : d₂.1 ∣ ∏ i : Fin s, p i ^ a i := (Nat.mem_divisors.mp d₂.2).1
    have hd₁_ne : d₁.1 ≠ 0 := ne_zero_of_dvd_ne_zero hN_ne hd₁_dvd
    have hd₂_ne : d₂.1 ≠ 0 := ne_zero_of_dvd_ne_zero hN_ne hd₂_dvd
    change (∀ i, d₁.1.factorization (p i) ≤ d₂.1.factorization (p i)) ↔ d₁.1 ∣ d₂.1
    rw [← Nat.factorization_le_iff_dvd hd₁_ne hd₂_ne]
    refine ⟨fun h q ↦ ?_, fun h i ↦ h (p i)⟩
    by_cases hq : q ∈ Set.range p
    · obtain ⟨i, rfl⟩ := hq
      exact h i
    · have hq_zero : (∏ j : Fin s, p j ^ a j).factorization q = 0 := by
        rw [Nat.factorization_prod (fun j _ ↦ pow_ne_zero (a j) (hp j).ne_zero),
          Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [(hp j).factorization_pow, Finsupp.single_apply, ite_eq_right]
        exact fun hqp ↦ (hq ⟨j, hqp⟩).elim
      have hd₁_le := (Nat.factorization_le_iff_dvd hd₁_ne hN_ne).mpr hd₁_dvd q
      rw [hq_zero] at hd₁_le
      rw [Nat.eq_zero_of_le_zero hd₁_le]
      exact Nat.zero_le _

@[simp, grind =]
theorem Papers.arxiv_2501_16233.divisorPosetProdPrimePowOrderIsoGrid_apply {s : ℕ}
    {p a : Fin s → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (d : DivisorPoset (∏ i, p i ^ a i)) (i : Fin s) :
    (divisorPosetProdPrimePowOrderIsoGrid hp hinj d i : ℕ) = d.1.factorization (p i) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.divisorPosetProdPrimePowOrderIsoGrid_symm_apply {s : ℕ}
    {p a : Fin s → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (x : ∀ i : Fin s, Fin (a i + 1)) :
    ((divisorPosetProdPrimePowOrderIsoGrid hp hinj).symm x).1 = ∏ i, p i ^ (x i : ℕ) := rfl

/-- Graph isomorphism between the divisor graph $D(\prod_{i=1}^s p_i^{a_i})$ for distinct primes
`p` and the transitive closure comparability graph $\mathrm{TCC}(a_1, \dots, a_s)$. -/
def Papers.arxiv_2501_16233.divisorGraphProdPrimePowIsoTcc {s : ℕ} {p a : Fin s → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    divisorGraph (∏ i, p i ^ a i) ≃g tccGraph a where
  toFun v := divisorPosetProdPrimePowOrderIsoGrid hp hinj ⟨v.1, v.2⟩
  invFun x :=
    ⟨((divisorPosetProdPrimePowOrderIsoGrid hp hinj).symm x).1,
      ((divisorPosetProdPrimePowOrderIsoGrid hp hinj).symm x).2⟩
  left_inv v := Subtype.ext (congrArg (fun d : DivisorPoset (∏ i, p i ^ a i) ↦ d.1)
    ((divisorPosetProdPrimePowOrderIsoGrid hp hinj).left_inv ⟨v.1, v.2⟩))
  right_inv x := (divisorPosetProdPrimePowOrderIsoGrid hp hinj).right_inv x
  map_rel_iff' {u v} := by
    change (tccGraph a).Adj (divisorPosetProdPrimePowOrderIsoGrid hp hinj ⟨u.1, u.2⟩)
      (divisorPosetProdPrimePowOrderIsoGrid hp hinj ⟨v.1, v.2⟩) ↔
      (divisorGraph (∏ i, p i ^ a i)).Adj u v
    rw [tccGraph_adj, divisorGraph_adj]
    have hne : divisorPosetProdPrimePowOrderIsoGrid hp hinj ⟨u.1, u.2⟩ ≠
        divisorPosetProdPrimePowOrderIsoGrid hp hinj ⟨v.1, v.2⟩ ↔ u ≠ v :=
      ⟨fun h h' ↦ h (by subst h'; rfl), fun h h' ↦ by
        have hval := congrArg (fun d : DivisorPoset (∏ i, p i ^ a i) ↦ d.1)
          ((divisorPosetProdPrimePowOrderIsoGrid hp hinj).injective h')
        exact h (Subtype.ext hval)⟩
    have hle1 : divisorPosetProdPrimePowOrderIsoGrid hp hinj ⟨u.1, u.2⟩ ≤
        divisorPosetProdPrimePowOrderIsoGrid hp hinj ⟨v.1, v.2⟩ ↔ u.1 ∣ v.1 :=
      (divisorPosetProdPrimePowOrderIsoGrid hp hinj).le_iff_le
    have hle2 : divisorPosetProdPrimePowOrderIsoGrid hp hinj ⟨v.1, v.2⟩ ≤
        divisorPosetProdPrimePowOrderIsoGrid hp hinj ⟨u.1, u.2⟩ ↔ v.1 ∣ u.1 :=
      (divisorPosetProdPrimePowOrderIsoGrid hp hinj).le_iff_le
    rw [hne, hle1, hle2]

@[simp, grind =]
theorem Papers.arxiv_2501_16233.divisorGraphProdPrimePowIsoTcc_apply {s : ℕ}
    {p a : Fin s → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (v : {d : ℕ // d ∈ (∏ i, p i ^ a i).divisors}) (i : Fin s) :
    (divisorGraphProdPrimePowIsoTcc hp hinj v i : ℕ) = v.1.factorization (p i) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.divisorGraphProdPrimePowIsoTcc_symm_apply {s : ℕ}
    {p a : Fin s → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (x : ∀ i : Fin s, Fin (a i + 1)) :
    ((divisorGraphProdPrimePowIsoTcc hp hinj).symm x).1 = ∏ i, p i ^ (x i : ℕ) := rfl

/-- Squarefree specialization: for distinct primes `p : Fin d → ℕ`, the divisor graph
$D(\prod_{i=1}^d p_i)$ is isomorphic to $\mathrm{TC}(H_d)$. -/
def Papers.arxiv_2501_16233.divisorGraphProdPrimesIsoTcHypercube {d : ℕ} {p : Fin d → ℕ}
    (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    divisorGraph (∏ i, p i) ≃g tcHypercube d where
  toFun v := divisorGraphProdPrimePowIsoTcc (a := fun _ ↦ 1) hp hinj
    ⟨v.1, by simpa only [pow_one] using v.2⟩
  invFun x :=
    ⟨((divisorGraphProdPrimePowIsoTcc (a := fun _ ↦ 1) hp hinj).symm x).1, by
      simpa only [pow_one] using
        ((divisorGraphProdPrimePowIsoTcc (a := fun _ ↦ 1) hp hinj).symm x).2⟩
  left_inv v := by
    have hv : v.1 ∈ (∏ i, p i ^ (1 : ℕ)).divisors := by simpa only [pow_one] using v.2
    have h := congrArg (fun d : {x // x ∈ (∏ i, p i ^ (1 : ℕ)).divisors} ↦ d.1)
      ((divisorGraphProdPrimePowIsoTcc (a := fun _ ↦ 1) hp hinj).symm_apply_apply ⟨v.1, hv⟩)
    exact Subtype.ext h
  right_inv x := by
    let e := divisorGraphProdPrimePowIsoTcc (a := fun _ ↦ 1) hp hinj
    have harg : (⟨(e.symm x).1, by simpa only [pow_one] using (e.symm x).2⟩ :
        {d : ℕ // d ∈ (∏ i, p i ^ (1 : ℕ)).divisors}) = e.symm x := Subtype.eta _ _
    change e ⟨(e.symm x).1, _⟩ = x
    rw [harg, e.apply_symm_apply]
  map_rel_iff' {u v} := by
    have hu : u.1 ∈ (∏ i, p i ^ (1 : ℕ)).divisors := by simpa only [pow_one] using u.2
    have hv : v.1 ∈ (∏ i, p i ^ (1 : ℕ)).divisors := by simpa only [pow_one] using v.2
    have hmap := (divisorGraphProdPrimePowIsoTcc (a := fun _ ↦ 1) hp hinj).map_rel_iff
      (a := ⟨u.1, hu⟩) (b := ⟨v.1, hv⟩)
    change (tcHypercube d).Adj
      (divisorGraphProdPrimePowIsoTcc (a := fun _ ↦ 1) hp hinj ⟨u.1, _⟩)
      (divisorGraphProdPrimePowIsoTcc (a := fun _ ↦ 1) hp hinj ⟨v.1, _⟩) ↔
      (divisorGraph (∏ i, p i)).Adj u v
    rw [tcHypercube_def, hmap]
    simp only [divisorGraph_adj, ne_eq, Subtype.ext_iff]

@[simp, grind =]
theorem Papers.arxiv_2501_16233.divisorGraphProdPrimesIsoTcHypercube_apply {d : ℕ}
    {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (v : {x : ℕ // x ∈ (∏ i, p i).divisors}) (i : Fin d) :
    (divisorGraphProdPrimesIsoTcHypercube hp hinj v i : ℕ) = v.1.factorization (p i) := rfl

@[simp, grind =]
theorem Papers.arxiv_2501_16233.divisorGraphProdPrimesIsoTcHypercube_symm_apply {d : ℕ}
    {p : Fin d → ℕ} (hp : ∀ i, (p i).Prime) (hinj : Function.Injective p)
    (x : Fin d → Fin 2) :
    ((divisorGraphProdPrimesIsoTcHypercube hp hinj).symm x).1 = ∏ i, p i ^ (x i : ℕ) := rfl

/-! ### Concrete non-degeneracy witnesses -/

/-- `tcHypercube 2` is not a complete graph since `![0, 1]` and `![1, 0]` are incomparable. -/
theorem Papers.arxiv_2501_16233.tcHypercube_two_ne_top : tcHypercube 2 ≠ ⊤ := by
  intro h
  have hadj : (tcHypercube 2).Adj ![0, 1] ![1, 0] := by
    rw [h]
    decide
  rw [tcHypercube_adj] at hadj
  revert hadj
  decide

/-- `tcTruncHypercube 2` is edgeless since its two non-uniform vertices are incomparable. -/
theorem Papers.arxiv_2501_16233.tcTruncHypercube_two_eq_bot : tcTruncHypercube 2 = ⊥ := by
  ext x y
  simp only [tcTruncHypercube_adj, SimpleGraph.bot_adj, iff_false, not_and, not_or]
  intro hne
  have hx : x.1 = ![0, 1] ∨ x.1 = ![1, 0] := by
    have h0 := (isNonUniformTuple_fin_two_iff.mp x.2).1
    have h1 := (isNonUniformTuple_fin_two_iff.mp x.2).2
    generalize ha : x.1 0 = a
    generalize hb : x.1 1 = b
    fin_cases a <;> fin_cases b
    · exact (h0 (funext (Fin.forall_fin_two.mpr ⟨ha, hb⟩))).elim
    · exact Or.inl (funext (Fin.forall_fin_two.mpr ⟨ha, hb⟩))
    · exact Or.inr (funext (Fin.forall_fin_two.mpr ⟨ha, hb⟩))
    · exact (h1 (funext (Fin.forall_fin_two.mpr ⟨ha, hb⟩))).elim
  have hy : y.1 = ![0, 1] ∨ y.1 = ![1, 0] := by
    have h0 := (isNonUniformTuple_fin_two_iff.mp y.2).1
    have h1 := (isNonUniformTuple_fin_two_iff.mp y.2).2
    generalize ha : y.1 0 = a
    generalize hb : y.1 1 = b
    fin_cases a <;> fin_cases b
    · exact (h0 (funext (Fin.forall_fin_two.mpr ⟨ha, hb⟩))).elim
    · exact Or.inl (funext (Fin.forall_fin_two.mpr ⟨ha, hb⟩))
    · exact Or.inr (funext (Fin.forall_fin_two.mpr ⟨ha, hb⟩))
    · exact (h1 (funext (Fin.forall_fin_two.mpr ⟨ha, hb⟩))).elim
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact ⟨fun hle ↦ hne (Subtype.ext (hx.trans hy.symm)),
      fun hle ↦ hne (Subtype.ext (hx.trans hy.symm))⟩
  · rw [hx, hy]; decide
  · rw [hx, hy]; decide
  · exact ⟨fun hle ↦ hne (Subtype.ext (hx.trans hy.symm)),
      fun hle ↦ hne (Subtype.ext (hx.trans hy.symm))⟩

/-- `tcTruncHypercube 3` has at least one edge (`![1, 0, 0]` to `![1, 1, 0]`). -/
theorem Papers.arxiv_2501_16233.tcTruncHypercube_three_ne_bot : tcTruncHypercube 3 ≠ ⊥ := by
  intro h
  let u : {x : Fin 3 → Fin 2 // IsNonUniformTuple x} :=
    ⟨![1, 0, 0], ⟨0, 1, by decide⟩⟩
  let v : {x : Fin 3 → Fin 2 // IsNonUniformTuple x} :=
    ⟨![1, 1, 0], ⟨0, 2, by decide⟩⟩
  have hadj : (tcTruncHypercube 3).Adj u v := by
    rw [tcTruncHypercube_adj]
    refine ⟨by decide, Or.inl (fun i ↦ ?_)⟩
    fin_cases i <;> decide
  rw [h] at hadj
  exact hadj

/-- Concrete witness for the prime-product isomorphism: `divisorGraph 6 ≃g tcHypercube 2`. -/
theorem Papers.arxiv_2501_16233.divisorGraph_six_iso_tcHypercube_two :
    Nonempty (divisorGraph 6 ≃g tcHypercube 2) := by
  have hp : ∀ i : Fin 2, Nat.Prime (![2, 3] i) := fun i ↦ by fin_cases i <;> decide
  have hinj : Function.Injective ![2, 3] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hprod : (∏ i : Fin 2, ![2, 3] i) = 6 := by decide
  rw [← hprod]
  exact ⟨divisorGraphProdPrimesIsoTcHypercube hp hinj⟩

end

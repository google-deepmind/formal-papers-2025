module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula M. S. Fialho, Aldo Procacci, "On the
   independent set polynomial of graphs and claw-free graphs", arXiv:2505.22766 (v2),
   https://arxiv.org/abs/2505.22766. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.ENNReal.Basic
public import Papers.arxiv_2505_22766.PartitionScheme

import PaperLib.Combinatorics.SimpleGraph.FernandezProcacci
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polymer-Gas Representation of the Independence Polynomial

Formalization of the statistical-mechanics polymer-gas derivation and partition-scheme forest
representation of the independence polynomial of a finite simple graph, following Section 3.1 of
Paula M. S. Fialho and Aldo Procacci, *"On the independent set polynomial of graphs and claw-free
graphs"* (arXiv:2505.22766v2).

Main results include:
- the occupation-number lattice-gas representation (`independencePolynomial_eq_sum_occupation`),
- the Mayer edge expansion (`independencePolynomial_eq_sum_edgePowerset`),
- the polymer-gas partition function factorization (`independencePolynomial_eq_polymer_poly` and
  `independencePolynomial_eq_polymerPartitionFunction`),
- the partition-scheme forest representation (Theorem 3.2, in polynomial form
  `independencePolynomial_eq_partitionScheme_poly`,
  `independencePolynomial_eq_partitionScheme_polynomial`, and complex form
  `independencePolynomial_eq_partitionScheme`),
- special evaluations at `z = -1`, `z = -1/2`, and the repaired `z = 1` identity, together with
  the `K₂` counterexample (`top_fin_two_eval_one_counterexample`) showing that the unnumbered
  `z = 1` formula in Section 3 fails on `K₂`.

All proofs use standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_22766

open SimpleGraph
open scoped ENNReal

section OccupationGas

variable {V : Type*}

/-- The hard-core pair potential assigning `⊤` to edges of `G` and `0` to non-edges. -/
noncomputable def pairPotential (G : SimpleGraph V) (e : Sym2 V) : ℝ≥0∞ := by
  classical exact if e ∈ G.edgeSet then ⊤ else 0

theorem pairPotential_def (G : SimpleGraph V) (e : Sym2 V) [Decidable (e ∈ G.edgeSet)] :
    pairPotential G e = if e ∈ G.edgeSet then ⊤ else 0 := by
  classical simp [pairPotential]

@[simp]
theorem pairPotential_of_mem {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet) :
    pairPotential G e = ⊤ := by classical simp [pairPotential, he]

@[simp]
theorem pairPotential_of_notMem {G : SimpleGraph V} {e : Sym2 V} (he : e ∉ G.edgeSet) :
    pairPotential G e = 0 := by classical simp [pairPotential, he]

/-- The Boltzmann factor `e^{-n_x n_y V(x,y)}` for an occupation configuration `n : V → Bool`:
equal to `0` if `e ∈ G.edgeSet` and both endpoints are occupied, and `1` otherwise. -/
noncomputable def boltzmannWeight (G : SimpleGraph V) (n : V → Bool) (e : Sym2 V) : ℤ := by
  classical exact if e ∈ G.edgeSet ∧ ∀ x ∈ e, n x = true then 0 else 1

theorem boltzmannWeight_def (G : SimpleGraph V) (n : V → Bool) (e : Sym2 V)
    [Decidable (e ∈ G.edgeSet ∧ ∀ x ∈ e, n x = true)] :
    boltzmannWeight G n e = if e ∈ G.edgeSet ∧ ∀ x ∈ e, n x = true then 0 else 1 := by
  classical simp [boltzmannWeight]

theorem boltzmannWeight_of_mem {G : SimpleGraph V} {n : V → Bool} {e : Sym2 V}
    (h : e ∈ G.edgeSet ∧ ∀ x ∈ e, n x = true) : boltzmannWeight G n e = 0 := by
  classical
  change (if e ∈ G.edgeSet ∧ ∀ x ∈ e, n x = true then (0 : ℤ) else 1) = 0
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd h hnot

@[simp]
theorem boltzmannWeight_of_notMem {G : SimpleGraph V} {n : V → Bool} {e : Sym2 V}
    (h : ¬(e ∈ G.edgeSet ∧ ∀ x ∈ e, n x = true)) : boltzmannWeight G n e = 1 := by
  classical
  change (if e ∈ G.edgeSet ∧ ∀ x ∈ e, n x = true then (0 : ℤ) else 1) = 1
  exact ite_eq_right_iff.mpr fun hpos ↦ absurd hpos h

theorem boltzmannWeight_eq_zero_iff (G : SimpleGraph V) (n : V → Bool) (e : Sym2 V) :
    boltzmannWeight G n e = 0 ↔ pairPotential G e = ⊤ ∧ ∀ x ∈ e, n x = true := by
  by_cases h : e ∈ G.edgeSet ∧ ∀ x ∈ e, n x = true
  · rw [boltzmannWeight_of_mem h, pairPotential_of_mem h.1]; exact ⟨fun _ ↦ ⟨rfl, h.2⟩, fun _ ↦ rfl⟩
  · rw [boltzmannWeight_of_notMem h]
    refine ⟨fun h0 ↦ absurd h0 one_ne_zero, fun ⟨hp, hall⟩ ↦ ?_⟩
    by_cases he : e ∈ G.edgeSet
    · exact absurd ⟨he, hall⟩ h
    · rw [pairPotential_of_notMem he] at hp; exact absurd hp.symm ENNReal.top_ne_zero

/-- The Mayer edge factor `e^{-n_x n_y V(x,y)} - 1`, equal to `-1` when `e ∈ G.edgeSet` and both
endpoints are occupied, and `0` otherwise. -/
noncomputable def mayerEdgeFactor (G : SimpleGraph V) (n : V → Bool) (e : Sym2 V) : ℤ :=
  boltzmannWeight G n e - 1

theorem mayerEdgeFactor_def (G : SimpleGraph V) (n : V → Bool) (e : Sym2 V) :
    mayerEdgeFactor G n e = boltzmannWeight G n e - 1 := by rfl

theorem mayerEdgeFactor_of_mem {G : SimpleGraph V} {n : V → Bool} {e : Sym2 V}
    (h : e ∈ G.edgeSet ∧ ∀ x ∈ e, n x = true) : mayerEdgeFactor G n e = -1 := by
  rw [mayerEdgeFactor_def, boltzmannWeight_of_mem h]; norm_num

@[simp]
theorem mayerEdgeFactor_of_notMem {G : SimpleGraph V} {n : V → Bool} {e : Sym2 V}
    (h : ¬(e ∈ G.edgeSet ∧ ∀ x ∈ e, n x = true)) : mayerEdgeFactor G n e = 0 := by
  rw [mayerEdgeFactor_def, boltzmannWeight_of_notMem h]; norm_num

theorem boltzmannWeight_eq_one_add_mayerEdgeFactor (G : SimpleGraph V) (n : V → Bool)
    (e : Sym2 V) : boltzmannWeight G n e = 1 + mayerEdgeFactor G n e := by
  rw [mayerEdgeFactor_def]; ring

private def occupationEquivFinset [Fintype V] [DecidableEq V] : (V → Bool) ≃ Finset V where
  toFun n := Finset.univ.filter fun x ↦ n x = true
  invFun S x := decide (x ∈ S)
  left_inv n := by ext x; simp
  right_inv S := by ext x; simp

private theorem prod_boltzmannWeight_of_isIndepSet {R : Type*} [CommRing R] [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {n : V → Bool}
    (hind : G.IsIndepSet ((Finset.univ.filter fun x ↦ n x = true : Finset V) : Set V)) :
    ∏ e ∈ G.edgeFinset, (boltzmannWeight G n e : R) = 1 := by
  refine Finset.prod_eq_one fun e he ↦ ?_
  have hnot : ¬(e ∈ G.edgeSet ∧ ∀ x ∈ e, n x = true) := by
    rintro ⟨hmem, hall⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := hmem
      exact hind (by simp [hall u (by simp)]) (by simp [hall v (by simp)]) huv.ne huv
  rw [boltzmannWeight_of_notMem hnot]; simp

private theorem prod_boltzmannWeight_of_not_isIndepSet {R : Type*} [CommRing R] [Fintype V]
    (G : SimpleGraph V) [Fintype G.edgeSet] {n : V → Bool}
    (hind : ¬G.IsIndepSet ((Finset.univ.filter fun x ↦ n x = true : Finset V) : Set V)) :
    ∏ e ∈ G.edgeFinset, (boltzmannWeight G n e : R) = 0 := by
  have hex : ∃ u v : V, n u = true ∧ n v = true ∧ G.Adj u v := by
    by_contra h; push Not at h
    exact hind fun u hu v hv _ hadj ↦ h u v (by simpa using hu) (by simpa using hv) hadj
  obtain ⟨u, v, hu, hv, hadj⟩ := hex
  refine Finset.prod_eq_zero (G.mem_edgeFinset.mpr (G.mem_edgeSet.mpr hadj)) ?_
  have hcond : s(u, v) ∈ G.edgeSet ∧ ∀ x ∈ s(u, v), n x = true :=
    ⟨hadj, fun x hx ↦ by rcases Sym2.mem_iff.mp hx with rfl | rfl; exacts [hu, hv]⟩
  rw [boltzmannWeight_of_mem hcond]; simp

/-- Occupation-number representation of the independence polynomial of a finite simple graph over
an arbitrary commutative ring. -/
theorem independencePolynomial_eq_sum_occupation {R : Type*} [CommRing R] [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet] (z : R) :
    Polynomial.aeval z G.independencePolynomial =
      ∑ n : V → Bool,
        z ^ (Finset.univ.filter fun x ↦ n x = true).card *
          ∏ e ∈ G.edgeFinset, (boltzmannWeight G n e : R) := by
  classical
  rw [SimpleGraph.independencePolynomial_def, map_sum]
  have h1 :
      ∑ I ∈ G.indepFinsets, Polynomial.aeval z ((Polynomial.X : Polynomial ℤ) ^ I.card) =
        ∑ S : Finset V, if G.IsIndepSet (S : Set V) then z ^ S.card else 0 := by
    rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext S; simp) fun S _ ↦ by simp
  rw [h1, ← Fintype.sum_equiv (occupationEquivFinset (V := V)) _ _ fun n ↦ rfl]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  change (if G.IsIndepSet ((Finset.univ.filter fun x ↦ n x = true : Finset V) : Set V) then
      z ^ (Finset.univ.filter fun x ↦ n x = true).card else 0) = _
  split_ifs with hind
  · rw [prod_boltzmannWeight_of_isIndepSet G hind, mul_one]
  · rw [prod_boltzmannWeight_of_not_isIndepSet G hind, mul_zero]

end OccupationGas

section PolymerGasDef

variable {V : Type*} [Fintype V]

/-- The collection of compatible polymer configurations on `G`: families of pairwise disjoint
connected vertex subsets of cardinality at least `2`. -/
noncomputable def polymerGasFamily (G : SimpleGraph V) : Finset (Finset (Finset V)) := by
  classical exact (connectedSubsets G).powerset.filter fun P : Finset (Finset V) ↦
    (P : Set (Finset V)).PairwiseDisjoint id

theorem polymerGasFamily_def (G : SimpleGraph V)
    [DecidablePred fun P : Finset (Finset V) ↦ (P : Set (Finset V)).PairwiseDisjoint id] :
    polymerGasFamily G =
      (connectedSubsets G).powerset.filter fun P : Finset (Finset V) ↦
        (P : Set (Finset V)).PairwiseDisjoint id := by
  ext P; classical simp [polymerGasFamily]

@[simp]
theorem mem_polymerGasFamily {G : SimpleGraph V} {P : Finset (Finset V)} :
    P ∈ polymerGasFamily G ↔
      P ⊆ connectedSubsets G ∧ (P : Set (Finset V)).PairwiseDisjoint id := by
  classical simp [polymerGasFamily]

end PolymerGasDef

section MayerAndPolymerGas

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem prod_mayerEdgeFactor_of_forall {R : Type*} [CommRing R] (G : SimpleGraph V)
    {E : Finset (Sym2 V)} (hE : (E : Set (Sym2 V)) ⊆ G.edgeSet) {n : V → Bool}
    (hall : ∀ x ∈ edgeVertices E, n x = true) :
    ∏ e ∈ E, (mayerEdgeFactor G n e : R) = (-1 : R) ^ E.card := by
  rw [← Finset.prod_const (-1 : R)]
  refine Finset.prod_congr rfl fun e he ↦ ?_
  have hcond : e ∈ G.edgeSet ∧ ∀ x ∈ e, n x = true :=
    ⟨hE he, fun x hx ↦ hall x (mem_edgeVertices.mpr ⟨e, he, hx⟩)⟩
  rw [mayerEdgeFactor_of_mem hcond]; simp

private theorem prod_mayerEdgeFactor_of_not_forall {R : Type*} [CommRing R] (G : SimpleGraph V)
    {E : Finset (Sym2 V)} {n : V → Bool} (hnot : ¬∀ x ∈ edgeVertices E, n x = true) :
    ∏ e ∈ E, (mayerEdgeFactor G n e : R) = 0 := by
  push Not at hnot
  obtain ⟨x, hx, hnx⟩ := hnot
  obtain ⟨e, he, hxe⟩ := mem_edgeVertices.mp hx
  refine Finset.prod_eq_zero he ?_
  rw [mayerEdgeFactor_of_notMem fun ⟨_, hy⟩ ↦ hnx (hy x hxe)]; simp

private theorem sum_pow_card_superset {R : Type*} [CommRing R] (A : Finset V) (z : R) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ A ⊆ S), z ^ S.card =
      z ^ A.card * (1 + z) ^ (Fintype.card V - A.card) := by
  have hbij :
      ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ A ⊆ S), z ^ S.card =
        ∑ T ∈ (Finset.univ \ A).powerset, z ^ A.card * z ^ T.card := by
    refine Finset.sum_bij (fun S _ ↦ S \ A)
      (fun S _ ↦ Finset.mem_powerset.mpr
        (Finset.sdiff_subset_sdiff (Finset.subset_univ S) Finset.Subset.rfl))
      (fun _ hS₁ _ hS₂ hEq ↦ by
        rw [← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS₁).2,
          ← Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS₂).2, hEq])
      (fun T hT ↦ ⟨A ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left⟩,
        Finset.union_sdiff_cancel_left
          (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hT)
            disjoint_sdiff_self_right)⟩)
      (fun _ hS ↦ by
        rw [← pow_add, ← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset (Finset.mem_filter.mp hS).2])
  rw [hbij, ← Finset.mul_sum]
  have hpow : ∑ T ∈ (Finset.univ \ A).powerset, z ^ T.card = (1 + z) ^ (Finset.univ \ A).card := by
    rw [← Finset.prod_const (1 + z), Finset.prod_one_add (Finset.univ \ A)]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.prod_const z).symm
  rw [hpow, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]

/-- Mayer edge-subset expansion of the independence polynomial over any commutative ring. -/
theorem independencePolynomial_eq_sum_edgePowerset {R : Type*} [CommRing R] (G : SimpleGraph V)
    [Fintype G.edgeSet] (z : R) :
    Polynomial.aeval z G.independencePolynomial =
      ∑ E ∈ G.edgeFinset.powerset,
        (-1 : R) ^ E.card * z ^ (edgeVertices E).card *
          (1 + z) ^ (Fintype.card V - (edgeVertices E).card) := by
  classical
  rw [independencePolynomial_eq_sum_occupation G z]
  have hexp :
      ∀ n : V → Bool,
        z ^ (Finset.univ.filter fun x ↦ n x = true).card *
            ∏ e ∈ G.edgeFinset, (boltzmannWeight G n e : R) =
          ∑ E ∈ G.edgeFinset.powerset,
            z ^ (Finset.univ.filter fun x ↦ n x = true).card *
              ∏ e ∈ E, (mayerEdgeFactor G n e : R) := fun n ↦ by
    rw [← Finset.mul_sum, ← Finset.prod_one_add G.edgeFinset]
    congr 1; refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [boltzmannWeight_eq_one_add_mayerEdgeFactor]; push_cast; rfl
  rw [Finset.sum_congr rfl fun n _ ↦ hexp n, Finset.sum_comm]
  refine Finset.sum_congr rfl fun E hE ↦ ?_
  have hEsub : (E : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦
    G.mem_edgeFinset.mp (Finset.mem_powerset.mp hE he)
  have hinner :
      ∑ n : V → Bool,
          z ^ (Finset.univ.filter fun x ↦ n x = true).card *
            ∏ e ∈ E, (mayerEdgeFactor G n e : R) =
        (-1 : R) ^ E.card *
          ∑ S ∈ Finset.univ.filter (fun S : Finset V ↦ edgeVertices E ⊆ S), z ^ S.card := by
    rw [Finset.mul_sum, Finset.sum_filter,
      ← Fintype.sum_equiv (occupationEquivFinset (V := V)) _ _ fun n ↦ rfl]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hiff : (∀ x ∈ edgeVertices E, n x = true) ↔
        edgeVertices E ⊆ occupationEquivFinset n := by
      simp [Finset.subset_iff, occupationEquivFinset]
    change _ = if edgeVertices E ⊆ occupationEquivFinset n then
      (-1 : R) ^ E.card * z ^ (Finset.univ.filter fun x ↦ n x = true).card else 0
    simp only [← hiff]
    split_ifs with hall
    · rw [prod_mayerEdgeFactor_of_forall G hEsub hall, mul_comm]
    · rw [prod_mayerEdgeFactor_of_not_forall G hall, mul_zero]
  rw [hinner, sum_pow_card_superset, mul_assoc]

/-- The alternating connected-subgraph weight `∑_{E ∈ 𝒞_R} (-1)^{|E|}` of a vertex subset `R`. -/
noncomputable def connectedSubgraphWeight (G : SimpleGraph V) (R : Finset V) : ℤ :=
  ∑ E ∈ spanningConnectedEdges G R, (-1 : ℤ) ^ E.card

theorem connectedSubgraphWeight_def (G : SimpleGraph V) (R : Finset V) :
    connectedSubgraphWeight G R = ∑ E ∈ spanningConnectedEdges G R, (-1 : ℤ) ^ E.card := by rfl

/-- The complex polymer activity `ζ(R, z) = (z / (1 + z))^{|R|} ∑_{E ∈ 𝒞_R} (-1)^{|E|}`. -/
noncomputable def polymerActivity (G : SimpleGraph V) (R : Finset V) (z : ℂ) : ℂ :=
  (z / (1 + z)) ^ R.card * (connectedSubgraphWeight G R : ℂ)

theorem polymerActivity_def (G : SimpleGraph V) (R : Finset V) (z : ℂ) :
    polymerActivity G R z = (z / (1 + z)) ^ R.card * (connectedSubgraphWeight G R : ℂ) := by rfl

/-- The polymer-gas partition function `Ξ_𝔾(z)` summing products of polymer activities over all
compatible families of polymers. -/
noncomputable def polymerPartitionFunction (G : SimpleGraph V) (z : ℂ) : ℂ :=
  ∑ P ∈ polymerGasFamily G, ∏ R ∈ P, polymerActivity G R z

theorem polymerPartitionFunction_def (G : SimpleGraph V) (z : ℂ) :
    polymerPartitionFunction G z = ∑ P ∈ polymerGasFamily G, ∏ R ∈ P, polymerActivity G R z := by
  rfl

private theorem prod_polymerActivity {G : SimpleGraph V} {P : Finset (Finset V)}
    (hP : P ∈ polymerGasFamily G) (z : ℂ) :
    ∏ R ∈ P, polymerActivity G R z =
      (z / (1 + z)) ^ (P.biUnion id).card * ∏ R ∈ P, (connectedSubgraphWeight G R : ℂ) := by
  simp only [polymerActivity_def, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, Finset.card_biUnion (mem_polymerGasFamily.mp hP).2]; rfl

private theorem edgeVertices_mem_connectedSubsets_of_mem_edgeComponents {G : SimpleGraph V}
    {E E' : Finset (Sym2 V)} (hE : (E : Set (Sym2 V)) ⊆ G.edgeSet) (hE' : E' ∈ edgeComponents E) :
    edgeVertices E' ∈ connectedSubsets G := by
  have hloopless := loopless_of_subset_edgeSet hE
  obtain ⟨hE'ne, hE'conn⟩ := edgeComponents_connected hloopless hE'
  have hE'sub : (E' : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦
    hE (by rw [← biUnion_edgeComponents hloopless]; exact Finset.mem_biUnion.mpr ⟨E', hE', he⟩)
  let φ : edgeGraph E' →g G.induce (edgeVertices E' : Set V) :=
    { toFun := id, map_rel' := fun hadj ↦ hE'sub (edgeGraph_adj.mp hadj).1 }
  exact mem_connectedSubsets.mpr
    ⟨{ preconnected := fun u v ↦ (hE'conn.preconnected u v).map φ, nonempty := hE'conn.nonempty },
      two_le_card_edgeVertices_of_nonempty (loopless_of_subset_edgeSet hE'sub) hE'ne⟩

private theorem mem_spanningConnectedEdges_of_mem_edgeComponents {G : SimpleGraph V}
    {E E' : Finset (Sym2 V)} (hE : (E : Set (Sym2 V)) ⊆ G.edgeSet) (hE' : E' ∈ edgeComponents E) :
    E' ∈ spanningConnectedEdges G (edgeVertices E') := by
  have hloopless := loopless_of_subset_edgeSet hE
  have hE'sub : (E' : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦
    hE (by rw [← biUnion_edgeComponents hloopless]; exact Finset.mem_biUnion.mpr ⟨E', hE', he⟩)
  exact mem_spanningConnectedEdges.mpr
    ⟨subset_inducedEdges_iff.mpr ⟨hE'sub, Finset.Subset.rfl⟩, rfl,
      (edgeComponents_connected hloopless hE').2⟩

private theorem sum_component_factorization {A : Type*} [CommRing A]
    (G : SimpleGraph V) (ℱ : Finset V → Finset (Finset (Sym2 V)))
    (hℱ : ∀ R ∈ connectedSubsets G, ∀ E' ∈ ℱ R, E' ∈ spanningConnectedEdges G R)
    (S : Finset (Finset (Sym2 V)))
    (hS : ∀ E, E ∈ S ↔
      (E : Set (Sym2 V)) ⊆ G.edgeSet ∧ ∀ E' ∈ edgeComponents E, E' ∈ ℱ (edgeVertices E'))
    (φ : Finset V → A) :
    ∑ E ∈ S, (-1 : A) ^ E.card * φ (edgeVertices E) =
      ∑ P ∈ polymerGasFamily G,
        φ (P.biUnion id) * ∏ R ∈ P, ∑ E' ∈ ℱ R, (-1 : A) ^ E'.card := by
  classical
  have hrhs :
      ∑ P ∈ polymerGasFamily G, φ (P.biUnion id) * ∏ R ∈ P, ∑ E' ∈ ℱ R, (-1 : A) ^ E'.card =
        ∑ x ∈ (polymerGasFamily G).sigma (fun P ↦ P.pi ℱ),
          (∏ R ∈ x.1.attach, (-1 : A) ^ (x.2 R.1 R.2).card) * φ (x.1.biUnion id) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [Finset.prod_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hrhs]; symm
  have hcomp_eq : ∀ (P : Finset (Finset V)) (f : ∀ R ∈ P, Finset (Sym2 V)),
      P ∈ polymerGasFamily G → f ∈ P.pi ℱ →
      edgeComponents (P.attach.biUnion fun R ↦ f R.1 R.2) =
        P.attach.image fun R ↦ f R.1 R.2 := fun P f hP hf ↦ by
    obtain ⟨hPsub, hPdisj⟩ := mem_polymerGasFamily.mp hP
    have hfsp : ∀ R : {R // R ∈ P}, f R.1 R.2 ∈ spanningConnectedEdges G R.1 := fun R ↦
      hℱ R.1 (hPsub R.2) _ (Finset.mem_pi.mp hf R.1 R.2)
    have hV : ∀ R : {R // R ∈ P}, edgeVertices (f R.1 R.2) = R.1 := fun R ↦
      (mem_spanningConnectedEdges.mp (hfsp R)).2.1
    have hbi : (P.attach.image fun R ↦ f R.1 R.2).biUnion id =
        P.attach.biUnion fun R ↦ f R.1 R.2 := by ext e; simp
    rw [← hbi]
    refine edgeComponents_biUnion_eq (fun E' hE' ↦ ?_) (fun E₁ hE₁ E₂ hE₂ hne ↦ ?_)
    · obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp hE'
      exact (mem_spanningConnectedEdges.mp (hfsp R)).2.2
    · obtain ⟨R₁, _, rfl⟩ := Finset.mem_image.mp hE₁
      obtain ⟨R₂, _, rfl⟩ := Finset.mem_image.mp hE₂
      change Disjoint (edgeVertices (f R₁.1 R₁.2)) (edgeVertices (f R₂.1 R₂.2))
      rw [hV R₁, hV R₂]
      refine hPdisj R₁.2 R₂.2 fun hEq ↦ hne ?_
      have hSub : R₁ = R₂ := Subtype.ext hEq
      subst hSub; rfl
  refine Finset.sum_bij (fun x _ ↦ x.1.attach.biUnion fun R ↦ x.2 R.1 R.2)
    (fun ⟨P, f⟩ hx ↦ ?_) (fun ⟨P₁, f₁⟩ hx₁ ⟨P₂, f₂⟩ hx₂ hEq ↦ ?_)
    (fun E hE ↦ ?_) (fun ⟨P, f⟩ hx ↦ ?_)
  · obtain ⟨hP, hf⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hPsub, _⟩ := mem_polymerGasFamily.mp hP
    rw [hS]
    refine ⟨fun e he ↦ ?_, fun E' hE' ↦ ?_⟩
    · obtain ⟨R, _, heR⟩ := Finset.mem_biUnion.mp he
      have hsp := hℱ R.1 (hPsub R.2) _ (Finset.mem_pi.mp hf R.1 R.2)
      exact subset_edgeSet_of_subset_inducedEdges (mem_spanningConnectedEdges.mp hsp).1 heR
    · rw [hcomp_eq P f hP hf] at hE'
      obtain ⟨R, _, rfl⟩ := Finset.mem_image.mp hE'
      have hsp := hℱ R.1 (hPsub R.2) _ (Finset.mem_pi.mp hf R.1 R.2)
      rw [(mem_spanningConnectedEdges.mp hsp).2.1]; exact Finset.mem_pi.mp hf R.1 R.2
  · obtain ⟨hP₁, hf₁⟩ := Finset.mem_sigma.mp hx₁
    obtain ⟨hP₂, hf₂⟩ := Finset.mem_sigma.mp hx₂
    have himg : ∀ (P : Finset (Finset V)) (f : ∀ R ∈ P, Finset (Sym2 V)),
        P ∈ polymerGasFamily G → f ∈ P.pi ℱ →
        (P.attach.image fun R ↦ f R.1 R.2).image edgeVertices = P := fun P f hP hf ↦ by
      obtain ⟨hPsub, _⟩ := mem_polymerGasFamily.mp hP
      ext R; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      refine ⟨?_, fun hR ↦ ⟨f R hR, ⟨R, hR, rfl⟩,
        (mem_spanningConnectedEdges.mp (hℱ R (hPsub hR) _ (Finset.mem_pi.mp hf R hR))).2.1⟩⟩
      rintro ⟨_, ⟨R', hR', rfl⟩, rfl⟩
      rw [(mem_spanningConnectedEdges.mp (hℱ R' (hPsub hR') _ (Finset.mem_pi.mp hf R' hR'))).2.1]
      exact hR'
    have hcomp12 :
        (P₁.attach.image fun R ↦ f₁ R.1 R.2) = (P₂.attach.image fun R ↦ f₂ R.1 R.2) := by
      rw [← hcomp_eq P₁ f₁ hP₁ hf₁, ← hcomp_eq P₂ f₂ hP₂ hf₂, hEq]
    have hPeq : P₁ = P₂ := by
      rw [← himg P₁ f₁ hP₁ hf₁, ← himg P₂ f₂ hP₂ hf₂, hcomp12]
    subst hPeq; congr 1; funext R hR
    have hmem : f₁ R hR ∈ P₁.attach.image fun R' ↦ f₂ R'.1 R'.2 := by
      rw [← hcomp12]; exact Finset.mem_image.mpr ⟨⟨R, hR⟩, Finset.mem_attach _ _, rfl⟩
    obtain ⟨⟨R', hR'⟩, _, hfeq⟩ := Finset.mem_image.mp hmem
    obtain ⟨hPsub, _⟩ := mem_polymerGasFamily.mp hP₁
    have hV₁ := (mem_spanningConnectedEdges.mp (hℱ R (hPsub hR) _ (Finset.mem_pi.mp hf₁ R hR))).2.1
    have hV₂ :=
      (mem_spanningConnectedEdges.mp (hℱ R' (hPsub hR') _ (Finset.mem_pi.mp hf₂ R' hR'))).2.1
    dsimp only at hV₁ hV₂ hfeq
    have hReq : R' = R := by rw [← hV₂, hfeq, hV₁]
    subst hReq; exact hfeq.symm
  · obtain ⟨hEsub, hEcomp⟩ := (hS E).mp hE
    have hloopless := loopless_of_subset_edgeSet hEsub
    let P : Finset (Finset V) := (edgeComponents E).image edgeVertices
    have hP : P ∈ polymerGasFamily G := by
      rw [mem_polymerGasFamily]
      refine ⟨fun R hR ↦ ?_, fun R₁ hR₁ R₂ hR₂ hne ↦ ?_⟩
      · obtain ⟨E', hE', rfl⟩ := Finset.mem_image.mp hR
        exact edgeVertices_mem_connectedSubsets_of_mem_edgeComponents hEsub hE'
      · obtain ⟨E₁, hE₁, rfl⟩ := Finset.mem_image.mp hR₁
        obtain ⟨E₂, hE₂, rfl⟩ := Finset.mem_image.mp hR₂
        exact pairwiseDisjoint_edgeVertices_edgeComponents hloopless hE₁ hE₂
          fun hEq ↦ hne (congrArg edgeVertices hEq)
    let f : ∀ R ∈ P, Finset (Sym2 V) := fun R hR ↦ (Finset.mem_image.mp hR).choose
    have hf_mem : ∀ R (hR : R ∈ P), f R hR ∈ edgeComponents E := fun R hR ↦
      (Finset.mem_image.mp hR).choose_spec.1
    have hf_vert : ∀ R (hR : R ∈ P), edgeVertices (f R hR) = R := fun R hR ↦
      (Finset.mem_image.mp hR).choose_spec.2
    have hf : f ∈ P.pi ℱ := Finset.mem_pi.mpr fun R hR ↦ by
      have h := hEcomp (f R hR) (hf_mem R hR); rwa [hf_vert R hR] at h
    refine ⟨⟨P, f⟩, Finset.mem_sigma.mpr ⟨hP, hf⟩, ?_⟩
    have himg : (P.attach.image fun R ↦ f R.1 R.2) = edgeComponents E := by
      ext E'; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      refine ⟨fun ⟨R, hR, hEq⟩ ↦ hEq ▸ hf_mem R hR, fun hE' ↦ ?_⟩
      have hRP : edgeVertices E' ∈ P := Finset.mem_image.mpr ⟨E', hE', rfl⟩
      refine ⟨edgeVertices E', hRP, ?_⟩
      by_contra hne
      have hdisj := pairwiseDisjoint_edgeVertices_edgeComponents hloopless (hf_mem _ hRP) hE' hne
      change Disjoint (edgeVertices (f (edgeVertices E') hRP)) (edgeVertices E') at hdisj
      rw [hf_vert _ hRP] at hdisj
      have hemp : edgeVertices E' = ∅ := disjoint_self.mp hdisj
      have hcard :=
        (mem_connectedSubsets.mp
          (edgeVertices_mem_connectedSubsets_of_mem_edgeComponents hEsub hE')).2
      rw [hemp] at hcard; simp at hcard
    have hbi : (P.attach.image fun R ↦ f R.1 R.2).biUnion id =
        P.attach.biUnion fun R ↦ f R.1 R.2 := by ext e; simp
    rw [← hbi, himg, biUnion_edgeComponents hloopless]
  · obtain ⟨hP, hf⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hPsub, hPdisj⟩ := mem_polymerGasFamily.mp hP
    have hV : ∀ R : {R // R ∈ P}, edgeVertices (f R.1 R.2) = R.1 := fun R ↦
      (mem_spanningConnectedEdges.mp (hℱ R.1 (hPsub R.2) _ (Finset.mem_pi.mp hf R.1 R.2))).2.1
    have hvert_bi : edgeVertices (P.attach.biUnion fun R ↦ f R.1 R.2) = P.biUnion id := by
      rw [edgeVertices_biUnion]
      ext x; simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, id_eq]
      exact ⟨fun ⟨R, hR, hx'⟩ ↦ ⟨R, hR, by simpa [hV ⟨R, hR⟩] using hx'⟩,
        fun ⟨R, hR, hx'⟩ ↦ ⟨R, hR, by simpa [hV ⟨R, hR⟩] using hx'⟩⟩
    have hdisj_f : (P.attach : Set {R // R ∈ P}).PairwiseDisjoint fun R ↦ f R.1 R.2 := by
      intro R₁ _ R₂ _ hne
      refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        have hu₁ : u ∈ R₁.1 := hV R₁ ▸ mem_edgeVertices.mpr ⟨s(u, v), he₁, by simp⟩
        have hu₂ : u ∈ R₂.1 := hV R₂ ▸ mem_edgeVertices.mpr ⟨s(u, v), he₂, by simp⟩
        exact Finset.disjoint_left.mp (hPdisj R₁.2 R₂.2 fun hEq ↦ hne (Subtype.ext hEq)) hu₁ hu₂
    rw [hvert_bi, Finset.card_biUnion hdisj_f, Finset.prod_pow_eq_pow_sum]

/-- Polynomial form of the polymer-gas expansion of the independence polynomial over any
commutative ring. -/
theorem independencePolynomial_eq_polymer_poly {A : Type*} [CommRing A] (G : SimpleGraph V)
    (z : A) :
    Polynomial.aeval z G.independencePolynomial =
      ∑ P ∈ polymerGasFamily G,
        z ^ (P.biUnion id).card * (1 + z) ^ (Fintype.card V - (P.biUnion id).card) *
          ∏ R ∈ P, (connectedSubgraphWeight G R : A) := by
  classical
  rw [independencePolynomial_eq_sum_edgePowerset G z]
  have hS : ∀ E, E ∈ G.edgeFinset.powerset ↔
      (E : Set (Sym2 V)) ⊆ G.edgeSet ∧
        ∀ E' ∈ edgeComponents E, E' ∈ spanningConnectedEdges G (edgeVertices E') := fun E ↦
    ⟨fun hE ↦ let hsub : (E : Set (Sym2 V)) ⊆ G.edgeSet := fun e he ↦
        G.mem_edgeFinset.mp (Finset.mem_powerset.mp hE he)
      ⟨hsub, fun E' hE' ↦ mem_spanningConnectedEdges_of_mem_edgeComponents hsub hE'⟩,
     fun ⟨hsub, _⟩ ↦ Finset.mem_powerset.mpr fun e he ↦ G.mem_edgeFinset.mpr (hsub he)⟩
  have hfac := sum_component_factorization (A := A) G (spanningConnectedEdges G)
    (fun _ _ _ h ↦ h) G.edgeFinset.powerset hS
    (fun W ↦ z ^ W.card * (1 + z) ^ (Fintype.card V - W.card))
  rw [Finset.sum_congr rfl (fun _ _ ↦ mul_assoc _ _ _), hfac]
  refine Finset.sum_congr rfl fun _ _ ↦ congrArg _ (Finset.prod_congr rfl fun _ _ ↦ ?_)
  rw [connectedSubgraphWeight_def]; push_cast; rfl

/-- Complex polymer-gas factorization of the independence polynomial for `z ≠ -1`. -/
theorem independencePolynomial_eq_polymerPartitionFunction (G : SimpleGraph V) {z : ℂ}
    (hz : z ≠ -1) :
    Polynomial.aeval z G.independencePolynomial =
      (1 + z) ^ Fintype.card V * polymerPartitionFunction G z := by
  have h1z : (1 + z : ℂ) ≠ 0 := by intro h; apply hz; linear_combination h
  rw [independencePolynomial_eq_polymer_poly G z, polymerPartitionFunction_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  rw [prod_polymerActivity hP z, ← mul_assoc]; congr 1
  have hsplit : (1 + z) ^ Fintype.card V =
      (1 + z) ^ (P.biUnion id).card * (1 + z) ^ (Fintype.card V - (P.biUnion id).card) := by
    rw [← pow_add, Nat.add_sub_of_le (Finset.card_le_univ _)]
  rw [hsplit, div_pow]; field_simp [h1z]

end MayerAndPolymerGas

section PartitionSchemeRepresentation

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Expression of the polymer activity in terms of `m`-invariant spanning trees via the Penrose
identity. -/
theorem polymerActivity_eq_invSpanningTrees (G : SimpleGraph V) (m : PartitionScheme G)
    {R : Finset V} (hR : R ∈ connectedSubsets G) (z : ℂ) :
    polymerActivity G R z =
      (z / (1 + z)) ^ R.card * (-1 : ℂ) ^ (R.card - 1) * ((m.invSpanningTrees R).card : ℂ) := by
  rw [polymerActivity_def, connectedSubgraphWeight_def, penrose_identity G m hR]
  push_cast; ring

private theorem sum_invSpanningTrees_eq_connectedSubgraphWeight {A : Type*} [CommRing A]
    (G : SimpleGraph V) (m : PartitionScheme G) {R : Finset V} (hR : R ∈ connectedSubsets G) :
    ∑ τ ∈ m.invSpanningTrees R, (-1 : A) ^ τ.card = (connectedSubgraphWeight G R : A) := by
  have hconst :
      ∑ τ ∈ m.invSpanningTrees R, (-1 : A) ^ τ.card =
        ∑ _τ ∈ m.invSpanningTrees R, (-1 : A) ^ (R.card - 1) :=
    Finset.sum_congr rfl fun τ hτ ↦ by
      have hcard := (mem_spanningTreeEdges.mp ((PartitionScheme.mem_invSpanningTrees m).mp hτ).1).2
      have heq : τ.card = R.card - 1 := by omega
      rw [heq]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm, connectedSubgraphWeight_def,
    penrose_identity G m hR]
  push_cast; rfl

private theorem mem_invForests_iff_components (G : SimpleGraph V) (m : PartitionScheme G)
    (F : Finset (Sym2 V)) :
    F ∈ m.invForests ↔
      (F : Set (Sym2 V)) ⊆ G.edgeSet ∧
        ∀ τ ∈ edgeComponents F, τ ∈ m.invSpanningTrees (edgeVertices τ) := by
  rw [PartitionScheme.mem_invForests, mem_forestEdgeSets, isForestEdgeSet_iff]
  refine ⟨fun ⟨⟨hsub, htree⟩, hfix⟩ ↦ ⟨hsub, fun τ hτ ↦
    (PartitionScheme.mem_invSpanningTrees m).mpr
      ⟨mem_spanningTreeEdges_iff_isTreeEdgeSet.mpr ⟨htree τ hτ, rfl⟩, hfix τ hτ⟩⟩,
    fun ⟨hsub, hall⟩ ↦ ⟨⟨hsub, fun τ hτ ↦
      (mem_spanningTreeEdges_iff_isTreeEdgeSet.mp
        ((PartitionScheme.mem_invSpanningTrees m).mp (hall τ hτ)).1).1⟩,
      fun τ hτ ↦ ((PartitionScheme.mem_invSpanningTrees m).mp (hall τ hτ)).2⟩⟩

/-- Polymer-gas partition function rewritten as a sum over `m`-invariant forests. -/
theorem polymerPartitionFunction_eq_sum_invForests (G : SimpleGraph V) (m : PartitionScheme G)
    (z : ℂ) :
    polymerPartitionFunction G z =
      ∑ F ∈ m.invForests, (-1 : ℂ) ^ F.card * (z / (1 + z)) ^ (edgeVertices F).card := by
  have hfac := sum_component_factorization (A := ℂ) G m.invSpanningTrees
    (fun _ _ _ hτ ↦ (mem_spanningTreeEdges.mp ((PartitionScheme.mem_invSpanningTrees m).mp hτ).1).1)
    m.invForests (mem_invForests_iff_components G m) (fun W ↦ (z / (1 + z)) ^ W.card)
  rw [hfac, polymerPartitionFunction_def]
  refine Finset.sum_congr rfl fun P hP ↦ ?_
  rw [prod_polymerActivity hP z]
  exact congrArg _ (Finset.prod_congr rfl fun R hR ↦
    (sum_invSpanningTrees_eq_connectedSubgraphWeight G m
      ((mem_polymerGasFamily.mp hP).1 hR)).symm)

/-- Partition-scheme forest representation of the independence polynomial over any commutative
ring. -/
theorem independencePolynomial_eq_partitionScheme_poly {A : Type*} [CommRing A]
    (G : SimpleGraph V) (m : PartitionScheme G) (z : A) :
    Polynomial.aeval z G.independencePolynomial =
      ∑ F ∈ m.invForests,
        (-1 : A) ^ F.card * z ^ (edgeVertices F).card *
          (1 + z) ^ (Fintype.card V - (edgeVertices F).card) := by
  have hfac := sum_component_factorization (A := A) G m.invSpanningTrees
    (fun _ _ _ hτ ↦ (mem_spanningTreeEdges.mp ((PartitionScheme.mem_invSpanningTrees m).mp hτ).1).1)
    m.invForests (mem_invForests_iff_components G m)
    (fun W ↦ z ^ W.card * (1 + z) ^ (Fintype.card V - W.card))
  rw [independencePolynomial_eq_polymer_poly G z]
  symm
  rw [Finset.sum_congr rfl (fun _ _ ↦ mul_assoc _ _ _), hfac]
  refine Finset.sum_congr rfl fun P hP ↦ congrArg _ (Finset.prod_congr rfl fun R hR ↦
    sum_invSpanningTrees_eq_connectedSubgraphWeight G m ((mem_polymerGasFamily.mp hP).1 hR))

/-- Partition-scheme forest representation as an exact identity in `Polynomial ℤ`. -/
theorem independencePolynomial_eq_partitionScheme_polynomial (G : SimpleGraph V)
    (m : PartitionScheme G) :
    G.independencePolynomial =
      ∑ F ∈ m.invForests,
        (-1 : Polynomial ℤ) ^ F.card * Polynomial.X ^ (edgeVertices F).card *
          (1 + Polynomial.X) ^ (Fintype.card V - (edgeVertices F).card) := by
  rw [← independencePolynomial_eq_partitionScheme_poly G m (Polynomial.X : Polynomial ℤ),
    Polynomial.aeval_def]
  exact (Polynomial.eval₂_C_X (p := G.independencePolynomial)).symm.trans
    (congrArg (fun f ↦ Polynomial.eval₂ f Polynomial.X G.independencePolynomial)
      (RingHom.ext_int _ _))

/-- Partition-scheme forest representation of the independence polynomial over `ℂ` for `z ≠ -1`. -/
theorem independencePolynomial_eq_partitionScheme (G : SimpleGraph V) (m : PartitionScheme G)
    {z : ℂ} (hz : z ≠ -1) :
    Polynomial.aeval z G.independencePolynomial =
      (1 + z) ^ Fintype.card V *
        ∑ F ∈ m.invForests, (-1 : ℂ) ^ F.card * (z / (1 + z)) ^ (edgeVertices F).card := by
  rw [independencePolynomial_eq_polymerPartitionFunction G hz,
    polymerPartitionFunction_eq_sum_invForests G m z]

end PartitionSchemeRepresentation

section SpecialEvaluations

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem aeval_int_eq_eval (p : Polynomial ℤ) (a : ℤ) :
    Polynomial.aeval a p = p.eval a := by
  rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id]

private theorem neg_one_pow_mul_neg_one_pow_edgeVertices {A : Type*} [CommRing A]
    {G : SimpleGraph V} {F : Finset (Sym2 V)} (hF : IsForestEdgeSet G F) :
    (-1 : A) ^ F.card * (-1 : A) ^ (edgeVertices F).card =
      (-1 : A) ^ forestComponentCount F := by
  rw [card_edgeVertices_eq_add_forestComponentCount hF, pow_add, ← mul_assoc, ← mul_pow]; simp

private theorem aeval_neg_one_eq_sum_spanning_invForests_ring {A : Type*} [CommRing A]
    (G : SimpleGraph V) (m : PartitionScheme G) :
    Polynomial.aeval (-1 : A) G.independencePolynomial =
      ∑ F ∈ m.invForests.filter (fun F ↦ (edgeVertices F).card = Fintype.card V),
        (-1 : A) ^ forestComponentCount F := by
  rw [independencePolynomial_eq_partitionScheme_poly G m (-1 : A), Finset.sum_filter]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  have hForest : IsForestEdgeSet G F :=
    mem_forestEdgeSets.mp ((PartitionScheme.mem_invForests m).mp hF).1
  have hle : (edgeVertices F).card ≤ Fintype.card V := Finset.card_le_univ _
  rw [add_neg_cancel]
  split_ifs with hcard
  · rw [neg_one_pow_mul_neg_one_pow_edgeVertices hForest, hcard, Nat.sub_self, pow_zero, mul_one]
  · rw [zero_pow (by omega), mul_zero]

/-- Evaluation of the independence polynomial at `z = -1` over `ℤ` as the alternating sum over
spanning `m`-invariant forests. -/
theorem eval_neg_one_eq_sum_spanning_invForests (G : SimpleGraph V) (m : PartitionScheme G) :
    G.independencePolynomial.eval (-1) =
      ∑ F ∈ m.invForests.filter (fun F ↦ (edgeVertices F).card = Fintype.card V),
        (-1 : ℤ) ^ forestComponentCount F := by
  rw [← aeval_int_eq_eval]
  exact aeval_neg_one_eq_sum_spanning_invForests_ring (A := ℤ) G m

/-- Evaluation of the independence polynomial at `z = -1` over `ℂ` as the alternating sum over
spanning `m`-invariant forests. -/
theorem aeval_neg_one_eq_sum_spanning_invForests (G : SimpleGraph V) (m : PartitionScheme G) :
    Polynomial.aeval (-1 : ℂ) G.independencePolynomial =
      ∑ F ∈ m.invForests.filter (fun F ↦ (edgeVertices F).card = Fintype.card V),
        (-1 : ℂ) ^ forestComponentCount F :=
  aeval_neg_one_eq_sum_spanning_invForests_ring G m

private theorem aeval_neg_half_eq_sum_invForests_field {K : Type*} [Field K] [CharZero K]
    (G : SimpleGraph V) (m : PartitionScheme G) :
    Polynomial.aeval (-(1 / 2 : K)) G.independencePolynomial =
      (1 / (2 : K) ^ Fintype.card V) *
        ∑ F ∈ m.invForests, (-1 : K) ^ forestComponentCount F := by
  rw [independencePolynomial_eq_partitionScheme_poly G m (-(1 / 2 : K)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  have hForest : IsForestEdgeSet G F :=
    mem_forestEdgeSets.mp ((PartitionScheme.mem_invForests m).mp hF).1
  have hneg : (-(1 / 2 : K)) = (-1 : K) * (1 / 2 : K) := by ring
  have hadd : (1 + -(1 / 2 : K)) = (1 / 2 : K) := by norm_num
  rw [hadd, hneg, mul_pow, ← mul_assoc, neg_one_pow_mul_neg_one_pow_edgeVertices hForest,
    mul_assoc, ← pow_add, Nat.add_sub_of_le (Finset.card_le_univ _), one_div_pow, mul_comm]

/-- Evaluation of the independence polynomial at `z = -1/2` over `ℂ`. -/
theorem aeval_neg_half_eq_sum_invForests (G : SimpleGraph V) (m : PartitionScheme G) :
    Polynomial.aeval (-(1 / 2 : ℂ)) G.independencePolynomial =
      (1 / (2 : ℂ) ^ Fintype.card V) *
        ∑ F ∈ m.invForests, (-1 : ℂ) ^ forestComponentCount F :=
  aeval_neg_half_eq_sum_invForests_field G m

/-- Evaluation of the independence polynomial at `z = -1/2` over `ℝ`. -/
theorem aeval_neg_half_eq_sum_invForests_real (G : SimpleGraph V) (m : PartitionScheme G) :
    Polynomial.aeval (-(1 / 2 : ℝ)) G.independencePolynomial =
      (1 / (2 : ℝ) ^ Fintype.card V) *
        ∑ F ∈ m.invForests, (-1 : ℝ) ^ forestComponentCount F :=
  aeval_neg_half_eq_sum_invForests_field G m

/-- Repaired evaluation of the independence polynomial at `z = 1` over `ℂ`. -/
theorem aeval_one_eq_sum_invForests (G : SimpleGraph V) (m : PartitionScheme G) :
    Polynomial.aeval (1 : ℂ) G.independencePolynomial =
      (2 : ℂ) ^ Fintype.card V *
        ∑ F ∈ m.invForests, (-1 : ℂ) ^ F.card * (1 / 2 : ℂ) ^ (edgeVertices F).card := by
  have h := independencePolynomial_eq_partitionScheme G m (z := 1) (by norm_num)
  norm_num at h; exact h

/-- Repaired evaluation of the independence polynomial at `z = 1` over `ℤ`. -/
theorem eval_one_eq_sum_invForests (G : SimpleGraph V) (m : PartitionScheme G) :
    G.independencePolynomial.eval 1 =
      ∑ F ∈ m.invForests, (-1 : ℤ) ^ F.card * 2 ^ (Fintype.card V - (edgeVertices F).card) := by
  rw [← aeval_int_eq_eval, independencePolynomial_eq_partitionScheme_poly G m (1 : ℤ)]
  exact Finset.sum_congr rfl fun _ _ ↦ by norm_num

/-- Counterexample showing that `Z_G(1) = 2 ^ |V| * ∑ F ∈ m.invForests, (-1) ^ ‖F‖` fails on
`K₂ = (⊤ : SimpleGraph (Fin 2))` for every partition scheme `m` (witnessed by `k2PartitionScheme`):
the independence polynomial evaluates to `3`, whereas the right-hand side evaluates to `0`. -/
theorem top_fin_two_eval_one_counterexample (m : PartitionScheme (⊤ : SimpleGraph (Fin 2))) :
    Polynomial.aeval (1 : ℂ) (⊤ : SimpleGraph (Fin 2)).independencePolynomial = 3 ∧
      (2 : ℂ) ^ Fintype.card (Fin 2) *
        ∑ F ∈ m.invForests, (-1 : ℂ) ^ forestComponentCount F = 0 ∧
      Polynomial.aeval (1 : ℂ) (⊤ : SimpleGraph (Fin 2)).independencePolynomial ≠
        (2 : ℂ) ^ Fintype.card (Fin 2) *
          ∑ F ∈ m.invForests, (-1 : ℂ) ^ forestComponentCount F := by
  have h1 : Polynomial.aeval (1 : ℂ) (⊤ : SimpleGraph (Fin 2)).independencePolynomial = 3 := by
    rw [← SimpleGraph.mvIndependenceEval_const, SimpleGraph.mvIndependenceEval_top_fin_two]
    norm_num
  have hhalf :
      Polynomial.aeval (-(1 / 2 : ℂ)) (⊤ : SimpleGraph (Fin 2)).independencePolynomial = 0 := by
    rw [← SimpleGraph.mvIndependenceEval_const, SimpleGraph.mvIndependenceEval_top_fin_two]
    norm_num
  have hsum : ∑ F ∈ m.invForests, (-1 : ℂ) ^ forestComponentCount F = 0 := by
    have h := aeval_neg_half_eq_sum_invForests (⊤ : SimpleGraph (Fin 2)) m
    rw [hhalf] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (by norm_num)
  have hrhs :
      (2 : ℂ) ^ Fintype.card (Fin 2) *
        ∑ F ∈ m.invForests, (-1 : ℂ) ^ forestComponentCount F = 0 := by rw [hsum, mul_zero]
  refine ⟨h1, hrhs, ?_⟩
  rw [h1, hrhs]; norm_num

end SpecialEvaluations

end Papers.arxiv_2505_22766

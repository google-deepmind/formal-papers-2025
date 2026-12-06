module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subarsha Banerjee, "The Szeged Index of
   Power Graph of Finite Groups", arXiv:2510.25686 (v1), https://arxiv.org/abs/2510.25686.
   Original paper copyright (c) 2025 Subarsha Banerjee, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Szeged

import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Szeged Index of Generalized Joins of Finite Simple Graphs (`arXiv:2510.25686v1`)

Lean 4 formalization, proved under standard Lean axioms, of Sections 1 and 2 of Subarsha Banerjee,
*The Szeged Index of Power Graph of Finite Groups* (`arXiv:2510.25686v1`,
`Submission.tex`, lines 76–291).

Given a base graph $\mathcal{G}$ on $\{1, \dots, n\}$ (`calG : SimpleGraph (Fin n)`) and a family
of constituent graphs $G_i$ on $V_i$ (`G : ∀ i : Fin n, SimpleGraph (V i)`), the generalized join
$\mathcal{G}[G_1, \dots, G_n]$ is represented on the canonical substitution carrier
`calG.subst G : SimpleGraph (Σ i : Fin n, V i)`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_25686`:

* **Introductory topological-index identities**:
  * `wienerIndex_cast_rat`: rational Wiener index formula
    $(W(G) : \mathbb{Q}) = \frac{1}{2} \sum_{a, b} d(a, b)$.
  * `closerVertexCard_pair_eq_card_filter_dist`,
    `edgeSzegedWeight_mk_eq_card_filter_dist_mul`: connected-graph shortest-path distance
    characterizations of $n_1(ab \mid G)$, $n_2(ab \mid G)$, and their product.
  * `isTree_wienerIndex_eq_sum_edgeFinset_closerVertexCard_mul`: tree identity expressing
    `G.wienerIndex` as `∑ e ∈ G.edgeFinset, G.edgeSzegedWeight e`.
  * `szegedIndex_eq_sum_edgeFinset_card_filter_dist`: connected-graph expansion of `G.szegedIndex`
    in terms of shortest-path closer-count filters.
* **Generalized-join Szeged formulas**:
  * `generalizedJoinPaperFormula`, `generalizedJoinPaperFormula_def`:
    the ordered-edge expression displayed in Section 2 (Theorem 2.1) of `arXiv:2510.25686v1`.
  * `szegedIndex_subst_fin_eq_paper_formula`: sharp repaired generalized-join theorem showing
    `(calG.subst G).szegedIndex = generalizedJoinPaperFormula calG G` when every fiber `G i = ⊤`
    is complete and `∀ i j, calG.edist i j ≤ 2`.
  * `szegedIndex_subst_fin_of_connected`, `substFinOneIso`,
    `szegedIndex_subst_fin_one`: general Szeged index formulas for `calG.subst G` over any
    connected base graph on `Fin n` (`2 ≤ n` and `n = 1`) and arbitrary nonempty finite
    constituent graphs `G i`.
* **Sharpness counterexamples, literal-statement disproof, and intended-domain witness**:
  * `wienerIndex_pathGraph_three`, `szegedIndex_pathGraph_three`:
    exact topological indices (`4`) of `pathGraph 3`.
  * `connected_subst_pathGraph_four_top_fin_one`,
    `szegedIndex_subst_pathGraph_four_top_fin_one`,
    `generalizedJoinPaperFormula_pathGraph_four_top_fin_one`,
    `szegedIndex_subst_pathGraph_four_top_fin_one_ne_paper_formula`,
    `pathGraph_four_subst_counterexample`: $P_4[K_1, K_1, K_1, K_1]$ has Szeged index `10`
    whereas `generalizedJoinPaperFormula` evaluates to `8`.
  * `fanJoinVert`, `fanJoinFiber`, `connected_fanJoinFiber`,
    `connected_subst_top_fanJoinFiber`, `szegedIndex_subst_top_fanJoinFiber`,
    `generalizedJoinPaperFormula_top_fanJoinFiber`,
    `szegedIndex_subst_top_fanJoinFiber_ne_paper_formula`,
    `fanJoin_subst_counterexample`: $K_2[P_3, K_1]$ has Szeged index `9` whereas
    `generalizedJoinPaperFormula` evaluates to `7`.
  * `not_forall_szegedIndex_subst_fin_eq_paper_formula`: disproof of the unguarded literal
    statement across finite connected base and constituent graphs.
  * `p3JoinVert`, `p3JoinFiber`, `szegedIndex_subst_pathGraph_three_p3JoinFiber`,
    `generalizedJoinPaperFormula_pathGraph_three_p3JoinFiber`,
    `p3Join_standing_hypotheses_nonvacuous`: non-degenerate witness $P_3[K_1, K_2, K_3]$ where
    all standing and repaired hypotheses hold and both expressions evaluate to `24`.

## Source correspondence

Corresponds to `Submission.tex` (`arXiv:2510.25686v1`):
* Section 1, Equation (1) (line 90): `wienerIndex_cast_rat`.
* Section 1, Equation (2) (lines 97–98):
  `closerVertexCard_pair_eq_card_filter_dist`, `edgeSzegedWeight_mk_eq_card_filter_dist_mul`.
* Section 1, Equation (3) (line 105):
  `isTree_wienerIndex_eq_sum_edgeFinset_closerVertexCard_mul`.
* Section 1, Equation (4) (line 113):
  `szegedIndex_eq_sum_edgeFinset_card_filter_dist`.
* Section 2, Definition 2.1 (lines 147–153):
  represented directly by `SimpleGraph.subst` (`calG.subst G`).
* Section 2, Theorem 2.1 (lines 156–166):
  `generalizedJoinPaperFormula`, `szegedIndex_subst_fin_eq_paper_formula`,
  `szegedIndex_subst_fin_of_connected`, `szegedIndex_subst_fin_one`,
  `pathGraph_four_subst_counterexample`, `fanJoin_subst_counterexample`,
  `not_forall_szegedIndex_subst_fin_eq_paper_formula`,
  `p3Join_standing_hypotheses_nonvacuous`.

## Formalization notes

One statement discrepancy in Section 2 of `arXiv:2510.25686v1` is recorded in
`README.md#formalization-notes` together with finite connected counterexamples and repaired
theorems:

* **Section 2, Theorem 2.1 (lines 156–166, proof lines 204–269)**: the stated formula
  `generalizedJoinPaperFormula` omits the hypotheses that every constituent graph $G_i$
  is complete (`∀ i, G i = ⊤`) and that the base graph $\mathcal{G}$ has extended diameter at most
  `2` (`∀ i j, calG.edist i j ≤ 2`), both of which hold in the paper's Section 3 power-graph
  applications. Without `diam(calG) ≤ 2`, vertices in fibers $G_k$ at base distance $\ge 2$ from
  both endpoints of a base edge $ij$ can still satisfy $d_{\mathcal{G}}(k, i) <
  d_{\mathcal{G}}(k, j)$, as witnessed by $P_4[K_1, K_1, K_1, K_1]$ (`10 ≠ 8`,
  `pathGraph_four_subst_counterexample`). Without completeness of $G_j$, vertices in
  $G_j \setminus (\{b\} \cup N_{G_j}(b))$ lie at distance `1` from $a \in G_i$ and distance `2`
  from $b \in G_j$ across a base edge $i \sim j$ (and intra-fiber distances are compressed to at
  most `2` whenever $i$ has a base neighbor), as witnessed by $K_2[P_3, K_1]$ (`9 ≠ 7`,
  `fanJoin_subst_counterexample`). Both hypotheses are restored in
  `szegedIndex_subst_fin_eq_paper_formula`, while `szegedIndex_subst_fin_of_connected` gives the
  general formula without either restriction.
-/

public section

open scoped Finset

namespace Papers.arxiv_2510_25686

open SimpleGraph

/-! ### 1. Wiener Index, Closer Counts, Trees, and Szeged Index Identities -/

section IntroIdentities

variable {V : Type*}

/-- Over `ℚ`, the Wiener index of a finite graph equals half the sum of all ordered pairwise
shortest-path distances. -/
theorem wienerIndex_cast_rat [Fintype V] (G : SimpleGraph V) :
    (G.wienerIndex : ℚ) = (1 / 2 : ℚ) * ∑ a : V, ∑ b : V, (G.dist a b : ℚ) := by
  have h : ((2 * G.wienerIndex : ℕ) : ℚ) = ((∑ a : V, ∑ b : V, G.dist a b : ℕ) : ℚ) :=
    congrArg Nat.cast G.two_mul_wienerIndex_eq_sum
  push_cast at h
  linarith

/-- In a finite connected simple graph, the two opposite closer-vertex counts
`G.closerVertexCard a b` and `G.closerVertexCard b a` equal the cardinalities of
`{x | G.dist x a < G.dist x b}` and `{x | G.dist x b < G.dist x a}`. -/
theorem closerVertexCard_pair_eq_card_filter_dist [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (a b : V) :
    G.closerVertexCard a b = (Finset.univ.filter fun x ↦ G.dist x a < G.dist x b).card ∧
      G.closerVertexCard b a = (Finset.univ.filter fun x ↦ G.dist x b < G.dist x a).card :=
  ⟨closerVertexCard_eq_card_filter_dist hG a b, closerVertexCard_eq_card_filter_dist hG b a⟩

/-- In a finite connected simple graph, `G.edgeSzegedWeight s(a, b)` equals the product of the
cardinalities of `{x | G.dist x a < G.dist x b}` and `{x | G.dist x b < G.dist x a}`. -/
theorem edgeSzegedWeight_mk_eq_card_filter_dist_mul [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (a b : V) :
    G.edgeSzegedWeight s(a, b) =
      (Finset.univ.filter fun x ↦ G.dist x a < G.dist x b).card *
        (Finset.univ.filter fun x ↦ G.dist x b < G.dist x a).card := by
  rw [edgeSzegedWeight_mk, closerVertexCard_eq_card_filter_dist hG a b,
    closerVertexCard_eq_card_filter_dist hG b a]

/-- On every finite tree `G`, the Wiener index equals the sum of `G.edgeSzegedWeight e` over all
edges `e ∈ G.edgeFinset`. -/
theorem isTree_wienerIndex_eq_sum_edgeFinset_closerVertexCard_mul [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hT : G.IsTree) :
    G.wienerIndex = ∑ e ∈ G.edgeFinset, G.edgeSzegedWeight e := by
  rw [hT.wienerIndex_eq_szegedIndex, G.szegedIndex_eq_sum_edgeSzegedWeight]

/-- On a finite connected simple graph, `G.szegedIndex` equals the sum over `e ∈ G.edgeFinset` of
the product of the two shortest-path closer-set cardinalities across `e`. -/
theorem szegedIndex_eq_sum_edgeFinset_card_filter_dist [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.szegedIndex =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift
          ⟨fun a b ↦
            (Finset.univ.filter fun x ↦ G.dist x a < G.dist x b).card *
              (Finset.univ.filter fun x ↦ G.dist x b < G.dist x a).card,
            fun _ _ ↦ mul_comm _ _⟩ e := by
  rw [G.szegedIndex_eq_sum_edgeSzegedWeight]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ a b => exact edgeSzegedWeight_mk_eq_card_filter_dist_mul hG a b

end IntroIdentities

/-! ### 2. Generalized Join (`SimpleGraph.subst`) and Szeged Index Formulas -/

section GeneralizedJoinFormulas

private lemma sum_edgeFinset_lift_eq_sum_lt_fin {n : ℕ} (calG : SimpleGraph (Fin n))
    [DecidableRel calG.Adj] (f : Fin n → Fin n → ℕ) (hf : ∀ i j, f i j = f j i) :
    (∑ e ∈ calG.edgeFinset, Sym2.lift ⟨f, hf⟩ e) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ calG.Adj i j), f i j := by
  rw [← Finset.sum_sigma (s := Finset.univ)
    (t := fun i : Fin n ↦ Finset.univ.filter (fun j ↦ i < j ∧ calG.Adj i j))
    (f := fun p ↦ f p.1 p.2)]
  symm
  refine Finset.sum_bij (fun p _ ↦ s(p.1, p.2))
    (fun p hp ↦ calG.mem_edgeFinset.mpr (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2.2)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_) (fun e he ↦ ?_) (fun _ _ ↦ rfl)
  · have hlt₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2.1
    have hlt₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2.1
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sigma.ext h1 (heq_of_eq h2)
    · exact (lt_asymm hlt₁ (h1 ▸ h2 ▸ hlt₂)).elim
  · induction e using Sym2.ind with
    | _ a b =>
      have hab : calG.Adj a b := calG.mem_edgeFinset.mp he
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ a,
          Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlt, hab⟩⟩, rfl⟩
      · exact (calG.loopless.irrefl a hab).elim
      · exact ⟨⟨b, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ b,
          Finset.mem_filter.mpr ⟨Finset.mem_univ a, hgt, hab.symm⟩⟩, Sym2.eq_swap⟩

/-- The closed-form generalized-join expression summing the constituent Szeged indices `(G i)` and,
for each ordered base edge `i < j` with `calG.Adj i j`, the product of one-step exclusive-neighbor
fiber-size sums times `|V i| * |V j|`. -/
@[expose] noncomputable def generalizedJoinPaperFormula {n : ℕ} (calG : SimpleGraph (Fin n))
    [DecidableRel calG.Adj] {V : Fin n → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i : Fin n, SimpleGraph (V i)) : ℕ :=
  (∑ i : Fin n, (G i).szegedIndex) +
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ calG.Adj i j),
      ((∑ k ∈ Finset.univ.filter (fun k ↦ calG.Adj k i ∧ calGᶜ.Adj k j),
          Fintype.card (V k)) + 1) *
        ((∑ k ∈ Finset.univ.filter (fun k ↦ calGᶜ.Adj k i ∧ calG.Adj k j),
          Fintype.card (V k)) + 1) *
        Fintype.card (V i) * Fintype.card (V j)

/-- Definitional unfolding of `generalizedJoinPaperFormula`. -/
theorem generalizedJoinPaperFormula_def {n : ℕ} (calG : SimpleGraph (Fin n))
    [DecidableRel calG.Adj] {V : Fin n → Type*} [∀ i, Fintype (V i)]
    (G : ∀ i : Fin n, SimpleGraph (V i)) :
    generalizedJoinPaperFormula calG G =
      (∑ i : Fin n, (G i).szegedIndex) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ calG.Adj i j),
          ((∑ k ∈ Finset.univ.filter (fun k ↦ calG.Adj k i ∧ calGᶜ.Adj k j),
              Fintype.card (V k)) + 1) *
            ((∑ k ∈ Finset.univ.filter (fun k ↦ calGᶜ.Adj k i ∧ calG.Adj k j),
              Fintype.card (V k)) + 1) *
            Fintype.card (V i) * Fintype.card (V j) := rfl

/-- When every constituent graph `G i` is complete (`∀ i, G i = ⊤`) and the base graph `calG` on
`Fin n` has extended diameter at most `2` (`∀ i j, calG.edist i j ≤ 2`) with nonempty finite
fibers, `(calG.subst G).szegedIndex` equals `generalizedJoinPaperFormula calG G`. -/
theorem szegedIndex_subst_fin_eq_paper_formula {n : ℕ} {calG : SimpleGraph (Fin n)}
    [DecidableRel calG.Adj] {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    {G : ∀ i : Fin n, SimpleGraph (V i)} (hcomplete : ∀ i, G i = ⊤)
    (hdiam : ∀ i j, calG.edist i j ≤ 2) :
    (calG.subst G).szegedIndex = generalizedJoinPaperFormula calG G := by
  have hG : G = fun i ↦ (⊤ : SimpleGraph (V i)) := funext hcomplete
  subst hG
  rw [generalizedJoinPaperFormula_def]
  exact szegedIndex_subst_top_linearOrder_of_edist_le_two hdiam

/-- Exact Szeged index formula for a generalized join `calG.subst G` over any connected base graph
`calG` on `Fin n` with `2 ≤ n` and any family of nonempty finite constituent graphs `G i`. -/
theorem szegedIndex_subst_fin_of_connected {n : ℕ} {calG : SimpleGraph (Fin n)}
    [DecidableRel calG.Adj] {V : Fin n → Type*} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
    (G : ∀ i : Fin n, SimpleGraph (V i)) [∀ i, DecidableRel (G i).Adj]
    (hn : 2 ≤ n) (hcalG : calG.Connected) :
    (calG.subst G).szegedIndex =
      (∑ i : Fin n, ∑ e ∈ (G i).edgeFinset,
        Sym2.lift ⟨fun u v ↦
          ((G i).degree u - ((G i).neighborFinset u ∩ (G i).neighborFinset v).card) *
            ((G i).degree v - ((G i).neighborFinset v ∩ (G i).neighborFinset u).card),
          fun _ _ ↦ mul_comm _ _⟩ e) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j ∧ calG.Adj i j),
        ((Fintype.card (V j) ^ 2 - 2 * #(G j).edgeFinset) +
          Fintype.card (V j) *
            ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ i ∧ k ≠ j ∧ calG.dist k i < calG.dist k j),
              Fintype.card (V k)) *
        ((Fintype.card (V i) ^ 2 - 2 * #(G i).edgeFinset) +
          Fintype.card (V i) *
            ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j ∧ k ≠ i ∧ calG.dist k j < calG.dist k i),
              Fintype.card (V k)) := by
  let _ : Nontrivial (Fin n) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h ↦ by injection h; omega⟩
  rw [szegedIndex_subst_of_nontrivial (H := G) hcalG, sum_edgeFinset_lift_eq_sum_lt_fin calG]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hfilt : ∀ a b : Fin n,
      Finset.univ.filter (fun k ↦ k ≠ a ∧ k ≠ b ∧ calG.edist k a < calG.edist k b) =
        Finset.univ.filter (fun k ↦ k ≠ a ∧ k ≠ b ∧ calG.dist k a < calG.dist k b) := by
    intro a b; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      ← (hcalG k a).coe_dist_eq_edist, ← (hcalG k b).coe_dist_eq_edist, Nat.cast_lt]
  rw [hfilt i j, hfilt j i]

/-- Canonical graph isomorphism `calG.subst G ≃g G 0` over a one-vertex base `Fin 1`. -/
@[expose] def substFinOneIso {V : Fin 1 → Type*} (calG : SimpleGraph (Fin 1))
    (G : ∀ i : Fin 1, SimpleGraph (V i)) : calG.subst G ≃g G 0 where
  toEquiv :=
    { toFun := fun ⟨i, u⟩ ↦ Fin.cases (motive := fun k ↦ V k → V 0) id (fun j ↦ j.elim0) i u
      invFun := fun u ↦ ⟨0, u⟩
      left_inv := fun ⟨i, _⟩ ↦ by fin_cases i; rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {x y} := by
    rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
    fin_cases i; fin_cases j
    exact subst_adj_mk_same.symm

@[simp, grind =] theorem substFinOneIso_apply {V : Fin 1 → Type*} (calG : SimpleGraph (Fin 1))
    (G : ∀ i : Fin 1, SimpleGraph (V i)) (u : V 0) :
    substFinOneIso calG G ⟨0, u⟩ = u := rfl

@[simp, grind =] theorem substFinOneIso_symm_apply {V : Fin 1 → Type*}
    (calG : SimpleGraph (Fin 1)) (G : ∀ i : Fin 1, SimpleGraph (V i)) (u : V 0) :
    (substFinOneIso calG G).symm u = ⟨0, u⟩ := rfl

/-- Over a one-vertex base graph `calG : SimpleGraph (Fin 1)`, the generalized join `calG.subst G`
has the same Szeged index as its sole constituent graph `G 0`. -/
theorem szegedIndex_subst_fin_one {V : Fin 1 → Type*} (calG : SimpleGraph (Fin 1))
    (G : ∀ i : Fin 1, SimpleGraph (V i)) :
    (calG.subst G).szegedIndex = (G 0).szegedIndex :=
  (substFinOneIso calG G).symm.szegedIndex_eq

end GeneralizedJoinFormulas

/-! ### 3. Path Helper, Sharpness Counterexamples, and Intended-Domain Witness -/

section CounterexamplesAndWitnesses

/-- Explicit Wiener index evaluation on `pathGraph 3`: `(pathGraph 3).wienerIndex = 4`. -/
theorem wienerIndex_pathGraph_three : (pathGraph 3).wienerIndex = 4 := by
  rw [wienerIndex_pathGraph 2]; decide

/-- Explicit Szeged index evaluation on `pathGraph 3`: `(pathGraph 3).szegedIndex = 4`. -/
theorem szegedIndex_pathGraph_three : (pathGraph 3).szegedIndex = 4 := by
  rw [szegedIndex_pathGraph 2]; decide

/-! #### Counterexample 1A: Diameter-`3` base with complete fibers ($P_4[K_1, K_1, K_1, K_1]$) -/

private def substTopFinOneIso {n : ℕ} (calG : SimpleGraph (Fin n)) :
    (calG.subst fun _ : Fin n ↦ (⊤ : SimpleGraph (Fin 1))) ≃g calG where
  toEquiv :=
    { toFun := fun x ↦ x.1
      invFun := fun i ↦ ⟨i, 0⟩
      left_inv := fun ⟨_, ⟨0, _⟩⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' {x y} := by
    rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
    rcases eq_or_ne i j with rfl | hij
    · cases Subsingleton.elim u v; simp
    · exact (subst_adj_mk_of_ne hij).symm

/-- Connectedness of the generalized join $P_4[K_1, K_1, K_1, K_1]$. -/
theorem connected_subst_pathGraph_four_top_fin_one :
    ((pathGraph 4).subst fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 1))).Connected :=
  connected_subst (connected_pathGraph_add_one 3) (Or.inr fun _ ↦ connected_top)

/-- The generalized join $P_4[K_1, K_1, K_1, K_1]$ has Szeged index `10`. -/
theorem szegedIndex_subst_pathGraph_four_top_fin_one :
    ((pathGraph 4).subst fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 1))).szegedIndex = 10 := by
  rw [(substTopFinOneIso (pathGraph 4)).symm.szegedIndex_eq, szegedIndex_pathGraph_four]

/-- On $P_4[K_1, K_1, K_1, K_1]$, `generalizedJoinPaperFormula` evaluates to `8`. -/
theorem generalizedJoinPaperFormula_pathGraph_four_top_fin_one :
    generalizedJoinPaperFormula (pathGraph 4) (fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 1))) = 8 := by
  rw [generalizedJoinPaperFormula_def]
  simp only [szegedIndex_top, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- On $P_4[K_1, K_1, K_1, K_1]$ (diameter-`3` base with complete connected fibers), the actual
Szeged index (`10`) disagrees with `generalizedJoinPaperFormula` (`8`). -/
theorem szegedIndex_subst_pathGraph_four_top_fin_one_ne_paper_formula :
    ((pathGraph 4).subst fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 1))).szegedIndex ≠
      generalizedJoinPaperFormula (pathGraph 4) (fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 1))) := by
  rw [szegedIndex_subst_pathGraph_four_top_fin_one,
    generalizedJoinPaperFormula_pathGraph_four_top_fin_one]
  decide

/-- Complete standing-assumption-compliant counterexample package for $P_4[K_1, K_1, K_1, K_1]$:
the base graph, every fiber, and the generalized join are finite, nonempty, and connected, every
fiber is complete, yet `(calG.subst G).szegedIndex ≠ generalizedJoinPaperFormula calG G` because
`pathGraph 4` has diameter `3 > 2`. -/
theorem pathGraph_four_subst_counterexample :
    (pathGraph 4).Connected ∧
      (∀ i : Fin 4, ((fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 1))) i).Connected) ∧
      ((pathGraph 4).subst fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 1))).Connected ∧
      ((pathGraph 4).subst fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 1))).szegedIndex = 10 ∧
      generalizedJoinPaperFormula (pathGraph 4)
        (fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 1))) = 8 ∧
      ((pathGraph 4).subst fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 1))).szegedIndex ≠
        generalizedJoinPaperFormula (pathGraph 4)
          (fun _ : Fin 4 ↦ (⊤ : SimpleGraph (Fin 1))) :=
  ⟨connected_pathGraph_add_one 3, fun _ ↦ connected_top,
    connected_subst_pathGraph_four_top_fin_one, szegedIndex_subst_pathGraph_four_top_fin_one,
    generalizedJoinPaperFormula_pathGraph_four_top_fin_one,
    szegedIndex_subst_pathGraph_four_top_fin_one_ne_paper_formula⟩

/-! #### Counterexample 1B: Non-complete fiber over diameter-`1` base ($K_2[P_3, K_1]$) -/

/-- Vertex-type family for the $K_2[P_3, K_1]$ counterexample (`Fin 3` over `0`, `Fin 1` over `1`).
-/
@[expose] def fanJoinVert : Fin 2 → Type
  | ⟨0, _⟩ => Fin 3
  | ⟨1, _⟩ => Fin 1

/-- Definitional unfolding of `fanJoinVert`. -/
theorem fanJoinVert_def (i : Fin 2) :
    fanJoinVert i = match i with | ⟨0, _⟩ => Fin 3 | ⟨1, _⟩ => Fin 1 := rfl

/-- Finite vertex-type instance on `fanJoinVert`. -/
instance instFintypeFanJoinVert : ∀ i : Fin 2, Fintype (fanJoinVert i)
  | ⟨0, _⟩ => by dsimp only [fanJoinVert]; infer_instance
  | ⟨1, _⟩ => by dsimp only [fanJoinVert]; infer_instance

/-- Decidable vertex equality on `fanJoinVert`. -/
instance instDecidableEqFanJoinVert : ∀ i : Fin 2, DecidableEq (fanJoinVert i)
  | ⟨0, _⟩ => by dsimp only [fanJoinVert]; infer_instance
  | ⟨1, _⟩ => by dsimp only [fanJoinVert]; infer_instance

/-- Nonemptiness of each fiber vertex type `fanJoinVert i`. -/
@[expose] instance instNonemptyFanJoinVert : ∀ i : Fin 2, Nonempty (fanJoinVert i)
  | ⟨0, _⟩ => by dsimp only [fanJoinVert]; infer_instance
  | ⟨1, _⟩ => by dsimp only [fanJoinVert]; infer_instance

/-- Fiber-graph family for $K_2[P_3, K_1]$: `pathGraph 3` over `0` and `⊤` (`K_1`) over `1`. -/
@[expose] def fanJoinFiber : ∀ i : Fin 2, SimpleGraph (fanJoinVert i)
  | ⟨0, _⟩ => pathGraph 3
  | ⟨1, _⟩ => ⊤

/-- Definitional unfolding of `fanJoinFiber`. -/
theorem fanJoinFiber_def (i : Fin 2) :
    fanJoinFiber i =
      match (motive := ∀ i : Fin 2, SimpleGraph (fanJoinVert i)) i with
      | ⟨0, _⟩ => pathGraph 3
      | ⟨1, _⟩ => ⊤ := rfl

/-- Decidable adjacency on each fiber graph `fanJoinFiber i`. -/
instance instDecidableRelFanJoinFiberAdj : ∀ i : Fin 2, DecidableRel (fanJoinFiber i).Adj
  | ⟨0, _⟩ => inferInstanceAs (DecidableRel (pathGraph 3).Adj)
  | ⟨1, _⟩ => inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 1)).Adj)

/-- Every constituent fiber graph `fanJoinFiber i` in $K_2[P_3, K_1]$ is connected. -/
theorem connected_fanJoinFiber (i : Fin 2) : (fanJoinFiber i).Connected := by
  fin_cases i
  · exact connected_pathGraph_add_one 2
  · exact connected_top

/-- The generalized join $K_2[P_3, K_1]$ is connected. -/
theorem connected_subst_top_fanJoinFiber :
    ((⊤ : SimpleGraph (Fin 2)).subst fanJoinFiber).Connected :=
  connected_subst connected_top (Or.inr connected_fanJoinFiber)

/-- Exact Szeged index of the generalized join $K_2[P_3, K_1]$: `9`. -/
theorem szegedIndex_subst_top_fanJoinFiber :
    ((⊤ : SimpleGraph (Fin 2)).subst fanJoinFiber).szegedIndex = 9 := by
  rw [szegedIndex_subst_fin_of_connected fanJoinFiber (by decide : 2 ≤ 2) connected_top]
  have hempty : ∀ a b : Fin 2, a ≠ b →
      Finset.univ.filter
          (fun k : Fin 2 ↦ k ≠ a ∧ k ≠ b ∧ (⊤ : SimpleGraph (Fin 2)).dist k a <
            (⊤ : SimpleGraph (Fin 2)).dist k b) = ∅ := by
    intro a b hab; ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
      not_and]
    intro hka hkb
    fin_cases a <;> fin_cases b <;> fin_cases k <;> contradiction
  have hj01 : ∑ j ∈ Finset.univ.filter (fun j : Fin 2 ↦ (0 : Fin 2) < j ∧
      (⊤ : SimpleGraph (Fin 2)).Adj 0 j),
      ((Fintype.card (fanJoinVert j) ^ 2 - 2 * #(fanJoinFiber j).edgeFinset) +
        Fintype.card (fanJoinVert j) *
          ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ 0 ∧ k ≠ j ∧
            (⊤ : SimpleGraph (Fin 2)).dist k 0 < (⊤ : SimpleGraph (Fin 2)).dist k j),
              Fintype.card (fanJoinVert k)) *
      ((Fintype.card (fanJoinVert 0) ^ 2 - 2 * #(fanJoinFiber 0).edgeFinset) +
        Fintype.card (fanJoinVert 0) *
          ∑ k ∈ Finset.univ.filter (fun k ↦ k ≠ j ∧ k ≠ 0 ∧
            (⊤ : SimpleGraph (Fin 2)).dist k j < (⊤ : SimpleGraph (Fin 2)).dist k 0),
              Fintype.card (fanJoinVert k)) = 5 := by
    have hf : Finset.univ.filter
        (fun j : Fin 2 ↦ (0 : Fin 2) < j ∧ (⊤ : SimpleGraph (Fin 2)).Adj 0 j) = {1} := by decide
    rw [hf, Finset.sum_singleton, hempty 0 1 (by decide), hempty 1 0 (by decide)]
    decide
  have hj1 : Finset.univ.filter
      (fun j : Fin 2 ↦ (1 : Fin 2) < j ∧ (⊤ : SimpleGraph (Fin 2)).Adj 1 j) = ∅ := by decide
  rw [Fin.sum_univ_two, Fin.sum_univ_two, hj01, hj1, Finset.sum_empty, add_zero]
  decide

/-- On $K_2[P_3, K_1]$, `generalizedJoinPaperFormula` evaluates to `7`. -/
theorem generalizedJoinPaperFormula_top_fanJoinFiber :
    generalizedJoinPaperFormula (⊤ : SimpleGraph (Fin 2)) fanJoinFiber = 7 := by
  rw [generalizedJoinPaperFormula_def, Fin.sum_univ_two]
  change (pathGraph 3).szegedIndex + (⊤ : SimpleGraph (Fin 1)).szegedIndex + _ = 7
  rw [szegedIndex_pathGraph_three, szegedIndex_top]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

/-- On $K_2[P_3, K_1]$ (diameter-`1` connected base with connected nonempty fibers, one fiber
non-complete), the actual Szeged index (`9`) disagrees with `generalizedJoinPaperFormula` (`7`). -/
theorem szegedIndex_subst_top_fanJoinFiber_ne_paper_formula :
    ((⊤ : SimpleGraph (Fin 2)).subst fanJoinFiber).szegedIndex ≠
      generalizedJoinPaperFormula (⊤ : SimpleGraph (Fin 2)) fanJoinFiber := by
  rw [szegedIndex_subst_top_fanJoinFiber, generalizedJoinPaperFormula_top_fanJoinFiber]
  decide

/-- Complete standing-assumption-compliant counterexample package for $K_2[P_3, K_1]$: the base
graph `K_2`, both constituent graphs `P_3` and `K_1`, and their generalized join are finite,
nonempty, and connected, and `K_2` has diameter `1 ≤ 2`, yet `(calG.subst G).szegedIndex ≠
generalizedJoinPaperFormula calG G` because `P_3` is not complete. -/
theorem fanJoin_subst_counterexample :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      (∀ i : Fin 2, (fanJoinFiber i).Connected) ∧
      ((⊤ : SimpleGraph (Fin 2)).subst fanJoinFiber).Connected ∧
      ((⊤ : SimpleGraph (Fin 2)).subst fanJoinFiber).szegedIndex = 9 ∧
      generalizedJoinPaperFormula (⊤ : SimpleGraph (Fin 2)) fanJoinFiber = 7 ∧
      ((⊤ : SimpleGraph (Fin 2)).subst fanJoinFiber).szegedIndex ≠
        generalizedJoinPaperFormula (⊤ : SimpleGraph (Fin 2)) fanJoinFiber :=
  ⟨connected_top, connected_fanJoinFiber, connected_subst_top_fanJoinFiber,
    szegedIndex_subst_top_fanJoinFiber, generalizedJoinPaperFormula_top_fanJoinFiber,
    szegedIndex_subst_top_fanJoinFiber_ne_paper_formula⟩

/-- Formal disproof of the unguarded universal generalized-join formula across finite connected
base and constituent graphs: not every connected generalized join `calG.subst G` of finite
nonempty connected graphs `G i` over a finite connected base `calG : SimpleGraph (Fin n)` satisfies
`(calG.subst G).szegedIndex = generalizedJoinPaperFormula calG G`. -/
theorem not_forall_szegedIndex_subst_fin_eq_paper_formula :
    ¬ ∀ (n : ℕ) (calG : SimpleGraph (Fin n)) [DecidableRel calG.Adj]
      (V : Fin n → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
      (G : ∀ i : Fin n, SimpleGraph (V i)),
      calG.Connected → (∀ i, (G i).Connected) → (calG.subst G).Connected →
        (calG.subst G).szegedIndex = generalizedJoinPaperFormula calG G := fun hall ↦
  szegedIndex_subst_pathGraph_four_top_fin_one_ne_paper_formula
    (hall 4 (pathGraph 4) (fun _ ↦ Fin 1) (fun _ ↦ ⊤)
      (connected_pathGraph_add_one 3) (fun _ ↦ connected_top)
      connected_subst_pathGraph_four_top_fin_one)

/-! #### Positive Intended-Domain Witness: $P_3[K_1, K_2, K_3]$ -/

/-- Vertex-type family for the positive witness $P_3[K_1, K_2, K_3]$ (`Fin 1`, `Fin 2`, `Fin 3`).
-/
@[expose] def p3JoinVert : Fin 3 → Type
  | ⟨0, _⟩ => Fin 1
  | ⟨1, _⟩ => Fin 2
  | ⟨2, _⟩ => Fin 3

/-- Definitional unfolding of `p3JoinVert`. -/
theorem p3JoinVert_def (i : Fin 3) :
    p3JoinVert i = match i with | ⟨0, _⟩ => Fin 1 | ⟨1, _⟩ => Fin 2 | ⟨2, _⟩ => Fin 3 := rfl

/-- Finite vertex-type instance on `p3JoinVert`. -/
instance instFintypeP3JoinVert : ∀ i : Fin 3, Fintype (p3JoinVert i)
  | ⟨0, _⟩ => by dsimp only [p3JoinVert]; infer_instance
  | ⟨1, _⟩ => by dsimp only [p3JoinVert]; infer_instance
  | ⟨2, _⟩ => by dsimp only [p3JoinVert]; infer_instance

/-- Decidable vertex equality on `p3JoinVert`. -/
instance instDecidableEqP3JoinVert : ∀ i : Fin 3, DecidableEq (p3JoinVert i)
  | ⟨0, _⟩ => by dsimp only [p3JoinVert]; infer_instance
  | ⟨1, _⟩ => by dsimp only [p3JoinVert]; infer_instance
  | ⟨2, _⟩ => by dsimp only [p3JoinVert]; infer_instance

/-- Nonemptiness of each fiber vertex type `p3JoinVert i`. -/
@[expose] instance instNonemptyP3JoinVert : ∀ i : Fin 3, Nonempty (p3JoinVert i)
  | ⟨0, _⟩ => by dsimp only [p3JoinVert]; infer_instance
  | ⟨1, _⟩ => by dsimp only [p3JoinVert]; infer_instance
  | ⟨2, _⟩ => by dsimp only [p3JoinVert]; infer_instance

/-- Complete-fiber family `K_1, K_2, K_3` over `Fin 3` for $P_3[K_1, K_2, K_3]$. -/
@[expose] def p3JoinFiber (i : Fin 3) : SimpleGraph (p3JoinVert i) := ⊤

/-- Definitional unfolding of `p3JoinFiber`. -/
theorem p3JoinFiber_def (i : Fin 3) : p3JoinFiber i = ⊤ := rfl

@[simp, grind =] theorem p3JoinFiber_apply (i : Fin 3) : p3JoinFiber i = ⊤ := rfl

/-- Decidable adjacency on each complete fiber `p3JoinFiber i`. -/
instance instDecidableRelP3JoinFiberAdj (i : Fin 3) : DecidableRel (p3JoinFiber i).Adj :=
  inferInstanceAs (DecidableRel (⊤ : SimpleGraph (p3JoinVert i)).Adj)

private lemma edist_pathGraph_three_le_two (i j : Fin 3) :
    (pathGraph 3).edist i j ≤ 2 := by
  have hadj01 : (pathGraph 3).Adj 0 1 := by decide
  have hadj12 : (pathGraph 3).Adj 1 2 := by decide
  have h01 : (pathGraph 3).edist 0 1 ≤ 2 := by rw [edist_eq_one_iff_adj.mpr hadj01]; decide
  have h12 : (pathGraph 3).edist 1 2 ≤ 2 := by rw [edist_eq_one_iff_adj.mpr hadj12]; decide
  have h02 : (pathGraph 3).edist 0 2 ≤ 2 := (Walk.cons hadj01 (.cons hadj12 .nil)).edist_le
  fin_cases i <;> fin_cases j
  · simp
  · exact h01
  · exact h02
  · exact edist_comm.trans_le h01
  · simp
  · exact h12
  · exact edist_comm.trans_le h02
  · exact edist_comm.trans_le h12
  · simp

/-- On the diameter-`2` complete-fiber generalized join $P_3[K_1, K_2, K_3]$,
`generalizedJoinPaperFormula` evaluates to `24`. -/
theorem generalizedJoinPaperFormula_pathGraph_three_p3JoinFiber :
    generalizedJoinPaperFormula (pathGraph 3) p3JoinFiber = 24 := by
  rw [generalizedJoinPaperFormula_def, Fin.sum_univ_three]
  simp only [p3JoinFiber_apply, szegedIndex_top, Nat.card_eq_fintype_card]
  decide

/-- On the diameter-`2` complete-fiber generalized join $P_3[K_1, K_2, K_3]$, the Szeged index
equals `24`, matching `generalizedJoinPaperFormula` via `szegedIndex_subst_fin_eq_paper_formula`. -/
theorem szegedIndex_subst_pathGraph_three_p3JoinFiber :
    ((pathGraph 3).subst p3JoinFiber).szegedIndex = 24 := by
  rw [szegedIndex_subst_fin_eq_paper_formula p3JoinFiber_apply edist_pathGraph_three_le_two,
    generalizedJoinPaperFormula_pathGraph_three_p3JoinFiber]

/-- Joint non-vacuity witness on $P_3[K_1, K_2, K_3]$: all standing connectedness assumptions and
repaired completeness / diameter-`≤ 2` assumptions hold simultaneously on a non-complete base with
heterogeneous fiber sizes `1, 2, 3`, yielding Szeged index `24`. -/
theorem p3Join_standing_hypotheses_nonvacuous :
    (pathGraph 3).Connected ∧
      (∀ i : Fin 3, (p3JoinFiber i).Connected) ∧
      ((pathGraph 3).subst p3JoinFiber).Connected ∧
      (∀ i : Fin 3, p3JoinFiber i = ⊤) ∧
      (∀ i j : Fin 3, (pathGraph 3).edist i j ≤ 2) ∧
      ((pathGraph 3).subst p3JoinFiber).szegedIndex = 24 ∧
      ((pathGraph 3).subst p3JoinFiber).szegedIndex =
        generalizedJoinPaperFormula (pathGraph 3) p3JoinFiber :=
  ⟨connected_pathGraph_add_one 2, fun i ↦ by rw [p3JoinFiber_apply]; exact connected_top,
    connected_subst (connected_pathGraph_add_one 2)
      (Or.inr fun i ↦ by rw [p3JoinFiber_apply]; exact connected_top),
    p3JoinFiber_apply, edist_pathGraph_three_le_two,
    szegedIndex_subst_pathGraph_three_p3JoinFiber,
    szegedIndex_subst_pathGraph_three_p3JoinFiber.trans
      generalizedJoinPaperFormula_pathGraph_three_p3JoinFiber.symm⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2510_25686

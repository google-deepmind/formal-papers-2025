module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Gao, "Extremal graphs with maximum
   complementary second Zagreb index", arXiv:2503.01343, https://arxiv.org/abs/2503.01343.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01343.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preliminaries: Observations 1 and 2, Operation A, and Operation B

Formalization (under standard Lean axioms) of Section 2 (`Preliminaries`, `main.tex:174-243`) of
Hui Gao, *Extremal graphs with maximum complementary second Zagreb index* (`arXiv:2503.01343`):

1. **Observation 1 (`observation_1`, `observation_1_eq`)**: lower bound on `cM₂(G)` by summing
   `d_{F'}(u)² - d_{F'}(v)²` over oriented arcs of any partial orientation `F'` of `G`, with
   equality for `F' = degreeOrient G`.
2. **Observation 2 (`observation_2`, `observation_2_eq`)**: vertex-sum reformulation
   `∑ v, (d⁺_{F'}(v) - d⁻_{F'}(v)) d_{F'}(v)² ≤ cM₂(G)` with equality for `F' = degreeOrient G`,
   and its localized difference bound
   (`sub_complementarySecondZagrebIndex_ge_sum_of_agree_outside`).
3. **Operation A (`operation_A_le`, `operation_A_eq`)**: adding a non-edge `{u, v}` inside `X`
   does not decrease `cM₂(G)`, and equality forces `d_G(u) = d_G(v)`, `d⁺_F(u) = d⁻_F(u)`, and
   `d⁺_F(v) = d⁻_F(v)`.
4. **Operation B (`operation_B`)**: replacing a directed 2-path `u → v → w` through `v ∈ Y` with
   the non-edge `uw` strictly increases `cM₂(G)`.
-/

public section

namespace Papers.arxiv_2503_01343

/-! ### 1. Observations 1 and 2 (`main.tex:185-201`) -/

section Observations

private lemma degree_eq_of_underlyingGraph_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (F' : MixedGraph V) [DecidableRel F'.digon.Adj] [DecidableRel F'.arc]
    (hF' : F'.underlyingGraph = G) (v : V) :
    F'.degree v = G.degree v := by
  rw [MixedGraph.degree_def, ← SimpleGraph.ncard_neighborSet, hF', SimpleGraph.ncard_neighborSet]

private lemma sum_edgeFinset_eq_digon_add_arc {V : Type*} [Fintype V] (F' : MixedGraph V)
    [DecidableRel F'.digon.Adj] [DecidableRel F'.arc] (f : Sym2 V → ℝ) :
    ∑ e ∈ F'.underlyingGraph.edgeFinset, f e =
      (∑ e ∈ F'.digonFinset, f e) + ∑ p ∈ F'.arcFinset, f s(p.1, p.2) := by
  classical
  have hL : ∑ e ∈ F'.underlyingGraph.edgeFinset, f e =
      ∑ e : F'.underlyingGraph.edgeSet, f e.1 := by
    rw [← Finset.sum_subtype F'.underlyingGraph.edgeFinset (fun e ↦ by
      simp [SimpleGraph.mem_edgeFinset])]
  have hD : ∑ e ∈ F'.digonFinset, f e = ∑ e : F'.digon.edgeSet, f e.1 := by
    rw [← Finset.sum_subtype F'.digonFinset (fun e ↦ by simp [MixedGraph.mem_digonFinset])]
  have hA : ∑ p ∈ F'.arcFinset, f s(p.1, p.2) =
      ∑ p : {p : V × V // F'.arc p.1 p.2}, f s(p.1.1, p.1.2) := by
    let g : V × V → ℝ := fun p ↦ f s(p.1, p.2)
    exact Finset.sum_subtype F'.arcFinset (p := fun p ↦ F'.arc p.1 p.2)
      (fun p ↦ by simp [MixedGraph.mem_arcFinset]) g
  rw [hL, hD, hA]
  let h : F'.digon.edgeSet ⊕ {p : V × V // F'.arc p.1 p.2} → ℝ :=
    Sum.elim (fun e ↦ f e.1) (fun p ↦ f s(p.1.1, p.1.2))
  have hsum : ∑ x, h x =
      (∑ e : F'.digon.edgeSet, f e.1) +
        ∑ p : {p : V × V // F'.arc p.1 p.2}, f s(p.1.1, p.1.2) :=
    Fintype.sum_sum_type h
  rw [← hsum]
  refine (Fintype.sum_equiv F'.edgeSumEquiv _ _ fun x ↦ ?_).symm
  cases x with
  | inl e => simp [h, MixedGraph.coe_edgeSumEquiv_inl]
  | inr p => simp [h, MixedGraph.coe_edgeSumEquiv_inr]

/-- **Observation 1** (inequality, `main.tex:185-189`): for any mixed graph `F'` obtained by
partially orienting `G` (`F'.underlyingGraph = G`),
`∑_{(u, v) ∈ A(F')} (d_{F'}(u)² - d_{F'}(v)²) ≤ cM₂(G)`. -/
theorem observation_1 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F' : MixedGraph V) [DecidableRel F'.digon.Adj] [DecidableRel F'.arc]
    (hF' : F'.underlyingGraph = G) :
    ∑ p ∈ F'.arcFinset, ((F'.degree p.1 : ℝ) ^ 2 - (F'.degree p.2 : ℝ) ^ 2) ≤
      G.complementarySecondZagrebIndex := by
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ |(G.degree u : ℝ) ^ 2 - (G.degree v : ℝ) ^ 2|,
      fun _ _ ↦ abs_sub_comm _ _⟩
  have hG : G.complementarySecondZagrebIndex = ∑ e ∈ F'.underlyingGraph.edgeFinset, f e := by
    rw [SimpleGraph.complementarySecondZagrebIndex_eq_sum_edgeFinset]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext e
    simp [SimpleGraph.mem_edgeFinset, hF']
  rw [hG, sum_edgeFinset_eq_digon_add_arc F' f]
  have hdig : 0 ≤ ∑ e ∈ F'.digonFinset, f e := by
    refine Finset.sum_nonneg fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v => exact abs_nonneg _
  have harc :
      ∑ p ∈ F'.arcFinset, ((F'.degree p.1 : ℝ) ^ 2 - (F'.degree p.2 : ℝ) ^ 2) ≤
        ∑ p ∈ F'.arcFinset, f s(p.1, p.2) := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    simp only [f, Sym2.lift_mk, degree_eq_of_underlyingGraph_eq G F' hF']
    exact le_abs_self _
  linarith

/-- **Observation 1** (equality, `main.tex:188`): equality holds when `F' = degreeOrient G`. -/
theorem observation_1_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ p ∈ (degreeOrient G).arcFinset,
      (((degreeOrient G).degree p.1 : ℝ) ^ 2 - ((degreeOrient G).degree p.2 : ℝ) ^ 2) =
      G.complementarySecondZagrebIndex := by
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ |(G.degree u : ℝ) ^ 2 - (G.degree v : ℝ) ^ 2|,
      fun _ _ ↦ abs_sub_comm _ _⟩
  have hG : G.complementarySecondZagrebIndex =
      ∑ e ∈ (degreeOrient G).underlyingGraph.edgeFinset, f e := by
    rw [SimpleGraph.complementarySecondZagrebIndex_eq_sum_edgeFinset]
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext e
    simp [SimpleGraph.mem_edgeFinset, underlyingGraph_degreeOrient]
  rw [hG, sum_edgeFinset_eq_digon_add_arc (degreeOrient G) f]
  have hdig : ∑ e ∈ (degreeOrient G).digonFinset, f e = 0 := by
    refine Finset.sum_eq_zero fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      rw [MixedGraph.mem_digonFinset] at he
      have hd : G.degree u = G.degree v := ((degreeOrient_digon_adj G u v).mp he).2
      simp [f, hd]
  rw [hdig, zero_add]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [MixedGraph.mem_arcFinset, degreeOrient_arc] at hp
  simp only [f, Sym2.lift_mk, degree_degreeOrient]
  have hle : (G.degree p.2 : ℝ) ≤ (G.degree p.1 : ℝ) := by exact_mod_cast hp.2.le
  have hnonneg : (0 : ℝ) ≤ (G.degree p.1 : ℝ) ^ 2 - (G.degree p.2 : ℝ) ^ 2 := by nlinarith
  exact (abs_of_nonneg hnonneg).symm

/-- Reindexing identity from arc sum to vertex sum used in Observation 2. -/
theorem sum_arc_sq_diff_eq_sum_vertex {V : Type*} [Fintype V] (F' : MixedGraph V)
    [DecidableRel F'.digon.Adj] [DecidableRel F'.arc] :
    ∑ p ∈ F'.arcFinset, ((F'.degree p.1 : ℝ) ^ 2 - (F'.degree p.2 : ℝ) ^ 2) =
      ∑ v : V, ((F'.outArcDegree v : ℝ) - (F'.inArcDegree v : ℝ)) * (F'.degree v : ℝ) ^ 2 := by
  classical
  rw [Finset.sum_sub_distrib]
  have hout :
      ∑ p ∈ F'.arcFinset, (F'.degree p.1 : ℝ) ^ 2 =
        ∑ v : V, (F'.outArcDegree v : ℝ) * (F'.degree v : ℝ) ^ 2 := by
    rw [MixedGraph.arcFinset_def, Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_filter]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, MixedGraph.outArcDegree_def]
  have hin :
      ∑ p ∈ F'.arcFinset, (F'.degree p.2 : ℝ) ^ 2 =
        ∑ v : V, (F'.inArcDegree v : ℝ) * (F'.degree v : ℝ) ^ 2 := by
    rw [MixedGraph.arcFinset_def, Finset.sum_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_filter]
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, MixedGraph.inArcDegree_def]
  rw [hout, hin, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ by ring

/-- **Observation 2** (inequality, `main.tex:190-201`): for any mixed graph `F'` with
`F'.underlyingGraph = G`, `∑ v, (d⁺_{F'}(v) - d⁻_{F'}(v)) d_{F'}(v)² ≤ cM₂(G)`. -/
theorem observation_2 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (F' : MixedGraph V) [DecidableRel F'.digon.Adj] [DecidableRel F'.arc]
    (hF' : F'.underlyingGraph = G) :
    ∑ v : V, ((F'.outArcDegree v : ℝ) - (F'.inArcDegree v : ℝ)) * (F'.degree v : ℝ) ^ 2 ≤
      G.complementarySecondZagrebIndex := by
  rw [← sum_arc_sq_diff_eq_sum_vertex F']
  exact observation_1 G F' hF'

/-- **Observation 2** (equality, `main.tex:200`): equality holds when `F' = degreeOrient G`. -/
theorem observation_2_eq {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V,
      (((degreeOrient G).outArcDegree v : ℝ) - ((degreeOrient G).inArcDegree v : ℝ)) *
        ((degreeOrient G).degree v : ℝ) ^ 2 =
      G.complementarySecondZagrebIndex := by
  rw [← sum_arc_sq_diff_eq_sum_vertex (degreeOrient G)]
  exact observation_1_eq G

/-- Localized difference lower bound from Observation 2: if `F'` has underlying graph `G'` and
matches `degreeOrient G` in out-arc degree, in-arc degree, and total degree outside `S`, then
`cM₂(G') - cM₂(G)` is bounded below by the sum of vertex-term differences over `S`. -/
theorem sub_complementarySecondZagrebIndex_ge_sum_of_agree_outside {V : Type*} [Fintype V]
    (G G' : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (F' : MixedGraph V) [DecidableRel F'.digon.Adj] [DecidableRel F'.arc]
    (hF' : F'.underlyingGraph = G') (S : Finset V)
    (hagree : ∀ v ∉ S,
      F'.outArcDegree v = (degreeOrient G).outArcDegree v ∧
      F'.inArcDegree v = (degreeOrient G).inArcDegree v ∧
      F'.degree v = (degreeOrient G).degree v) :
    ∑ v ∈ S,
      (((F'.outArcDegree v : ℝ) - (F'.inArcDegree v : ℝ)) * (F'.degree v : ℝ) ^ 2 -
        (((degreeOrient G).outArcDegree v : ℝ) - ((degreeOrient G).inArcDegree v : ℝ)) *
          ((degreeOrient G).degree v : ℝ) ^ 2) ≤
      G'.complementarySecondZagrebIndex - G.complementarySecondZagrebIndex := by
  have h1 := observation_2 G' F' hF'
  have h2 := observation_2_eq G
  have hdiff :
      ∑ v ∈ S,
        (((F'.outArcDegree v : ℝ) - (F'.inArcDegree v : ℝ)) * (F'.degree v : ℝ) ^ 2 -
          (((degreeOrient G).outArcDegree v : ℝ) - ((degreeOrient G).inArcDegree v : ℝ)) *
            ((degreeOrient G).degree v : ℝ) ^ 2) =
      (∑ v : V, ((F'.outArcDegree v : ℝ) - (F'.inArcDegree v : ℝ)) * (F'.degree v : ℝ) ^ 2) -
        ∑ v : V,
          (((degreeOrient G).outArcDegree v : ℝ) - ((degreeOrient G).inArcDegree v : ℝ)) *
            ((degreeOrient G).degree v : ℝ) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_subset (Finset.subset_univ S) fun v _ hv ↦ ?_
    obtain ⟨ho, hi, hd⟩ := hagree v hv
    rw [ho, hi, hd, sub_self]
  linarith

end Observations

/-! ### 2. Operation A (`main.tex:205-225`) -/

section OperationA

private lemma operation_A_ordered {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) (hnot : ¬ G.Adj u v) :
    (((degreeOrient G).outArcDegree u : ℝ) - ((degreeOrient G).inArcDegree u : ℝ)) *
        (2 * (G.degree u : ℝ) + 1) +
      (((degreeOrient G).outArcDegree v : ℝ) - ((degreeOrient G).inArcDegree v : ℝ)) *
        (2 * (G.degree v : ℝ) + 1) +
      (((G.degree u : ℝ) + 1) ^ 2 - ((G.degree v : ℝ) + 1) ^ 2) ≤
      (addEdge G u v).complementarySecondZagrebIndex - G.complementarySecondZagrebIndex := by
  let F := degreeOrient G
  have hnotF : ¬ F.underlyingGraph.Adj u v := by
    rwa [underlyingGraph_degreeOrient]
  let F' := addArc F u v hne hnotF
  have hF' : F'.underlyingGraph = addEdge G u v := by
    rw [underlyingGraph_addArc, underlyingGraph_degreeOrient]
  have hbound := sub_complementarySecondZagrebIndex_ge_sum_of_agree_outside G (addEdge G u v)
    F' hF' {u, v} (by
      intro w hw
      have hwu : w ≠ u := fun h ↦ hw (by simp [h])
      have hwv : w ≠ v := fun h ↦ hw (by simp [h])
      refine ⟨?_, ?_, ?_⟩
      · simp [F', F, outArcDegree_addArc, hwu]
      · simp [F', F, inArcDegree_addArc, hwv]
      · simp [F', F, degree_addArc, hwu, hwv])
  rw [Finset.sum_pair hne] at hbound
  have hou : F'.outArcDegree u = F.outArcDegree u + 1 := by
    simp [F', outArcDegree_addArc]
  have hiu : F'.inArcDegree u = F.inArcDegree u := by
    simp [F', inArcDegree_addArc, hne]
  have hdu : F'.degree u = G.degree u + 1 := by
    simp [F', F, degree_addArc]
  have hov : F'.outArcDegree v = F.outArcDegree v := by
    simp [F', outArcDegree_addArc, hne.symm]
  have hiv : F'.inArcDegree v = F.inArcDegree v + 1 := by
    simp [F', inArcDegree_addArc]
  have hdv : F'.degree v = G.degree v + 1 := by
    simp [F', F, degree_addArc]
  have hduF : F.degree u = G.degree u := degree_degreeOrient G u
  have hdvF : F.degree v = G.degree v := degree_degreeOrient G v
  have halg :
      (((F'.outArcDegree u : ℝ) - (F'.inArcDegree u : ℝ)) * (F'.degree u : ℝ) ^ 2 -
        ((F.outArcDegree u : ℝ) - (F.inArcDegree u : ℝ)) * (F.degree u : ℝ) ^ 2) +
      (((F'.outArcDegree v : ℝ) - (F'.inArcDegree v : ℝ)) * (F'.degree v : ℝ) ^ 2 -
        ((F.outArcDegree v : ℝ) - (F.inArcDegree v : ℝ)) * (F.degree v : ℝ) ^ 2) =
      ((F.outArcDegree u : ℝ) - (F.inArcDegree u : ℝ)) * (2 * (G.degree u : ℝ) + 1) +
        ((F.outArcDegree v : ℝ) - (F.inArcDegree v : ℝ)) * (2 * (G.degree v : ℝ) + 1) +
        (((G.degree u : ℝ) + 1) ^ 2 - ((G.degree v : ℝ) + 1) ^ 2) := by
    rw [hou, hiu, hdu, hov, hiv, hdv, hduF, hdvF]
    push_cast
    ring
  linarith

/-- **Operation A** (inequality): for distinct nonadjacent vertices `u, v ∈ X`, adding the edge
`{u, v}` does not decrease `cM₂(G)`. -/
theorem operation_A_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (hu : u ∈ xFinset G) (hv : v ∈ xFinset G)
    (hne : u ≠ v) (hnot : ¬ G.Adj u v) :
    G.complementarySecondZagrebIndex ≤ (addEdge G u v).complementarySecondZagrebIndex := by
  have hu' : ((degreeOrient G).inArcDegree u : ℝ) ≤ ((degreeOrient G).outArcDegree u : ℝ) := by
    exact_mod_cast (mem_xFinset G u).mp hu
  have hv' : ((degreeOrient G).inArcDegree v : ℝ) ≤ ((degreeOrient G).outArcDegree v : ℝ) := by
    exact_mod_cast (mem_xFinset G v).mp hv
  rcases le_total (G.degree v) (G.degree u) with hdeg | hdeg
  · have hbound := operation_A_ordered G hne hnot
    have hdegR : (G.degree v : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast hdeg
    have hdu0 : (0 : ℝ) ≤ (G.degree u : ℝ) := Nat.cast_nonneg _
    have hdv0 : (0 : ℝ) ≤ (G.degree v : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hnot' : ¬ G.Adj v u := fun h ↦ hnot h.symm
    have hbound := operation_A_ordered G hne.symm hnot'
    have hdegR : (G.degree u : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hdeg
    have hdu0 : (0 : ℝ) ≤ (G.degree u : ℝ) := Nat.cast_nonneg _
    have hdv0 : (0 : ℝ) ≤ (G.degree v : ℝ) := Nat.cast_nonneg _
    have hcomm : (addEdge G v u).complementarySecondZagrebIndex =
        (addEdge G u v).complementarySecondZagrebIndex := by
      congr 1
      exact addEdge_comm G v u
    nlinarith

/-- **Operation A** (equality characterization): for distinct nonadjacent vertices `u, v ∈ X`,
if `cM₂(G + uv) = cM₂(G)`, then `d_G(u) = d_G(v)`, `d⁺_F(u) = d⁻_F(u)`, and
`d⁺_F(v) = d⁻_F(v)`. -/
theorem operation_A_eq {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (hu : u ∈ xFinset G) (hv : v ∈ xFinset G)
    (hne : u ≠ v) (hnot : ¬ G.Adj u v)
    (heq : (addEdge G u v).complementarySecondZagrebIndex = G.complementarySecondZagrebIndex) :
    G.degree u = G.degree v ∧
      (degreeOrient G).outArcDegree u = (degreeOrient G).inArcDegree u ∧
      (degreeOrient G).outArcDegree v = (degreeOrient G).inArcDegree v := by
  have huN : (degreeOrient G).inArcDegree u ≤ (degreeOrient G).outArcDegree u :=
    (mem_xFinset G u).mp hu
  have hvN : (degreeOrient G).inArcDegree v ≤ (degreeOrient G).outArcDegree v :=
    (mem_xFinset G v).mp hv
  have hu' : ((degreeOrient G).inArcDegree u : ℝ) ≤ ((degreeOrient G).outArcDegree u : ℝ) := by
    exact_mod_cast huN
  have hv' : ((degreeOrient G).inArcDegree v : ℝ) ≤ ((degreeOrient G).outArcDegree v : ℝ) := by
    exact_mod_cast hvN
  have hdu0 : (0 : ℝ) ≤ (G.degree u : ℝ) := Nat.cast_nonneg _
  have hdv0 : (0 : ℝ) ≤ (G.degree v : ℝ) := Nat.cast_nonneg _
  rcases le_total (G.degree v) (G.degree u) with hdeg | hdeg
  · have hbound := operation_A_ordered G hne hnot
    have hdegR : (G.degree v : ℝ) ≤ (G.degree u : ℝ) := by exact_mod_cast hdeg
    have h1 : ((degreeOrient G).outArcDegree u : ℝ) = ((degreeOrient G).inArcDegree u : ℝ) := by
      nlinarith
    have h2 : ((degreeOrient G).outArcDegree v : ℝ) = ((degreeOrient G).inArcDegree v : ℝ) := by
      nlinarith
    have h3 : (G.degree u : ℝ) = (G.degree v : ℝ) := by nlinarith
    exact ⟨by exact_mod_cast h3, by exact_mod_cast h1, by exact_mod_cast h2⟩
  · have hnot' : ¬ G.Adj v u := fun h ↦ hnot h.symm
    have hbound := operation_A_ordered G hne.symm hnot'
    have hdegR : (G.degree u : ℝ) ≤ (G.degree v : ℝ) := by exact_mod_cast hdeg
    have hcomm : (addEdge G v u).complementarySecondZagrebIndex =
        (addEdge G u v).complementarySecondZagrebIndex := by
      congr 1
      exact addEdge_comm G v u
    have h1 : ((degreeOrient G).outArcDegree v : ℝ) = ((degreeOrient G).inArcDegree v : ℝ) := by
      nlinarith
    have h2 : ((degreeOrient G).outArcDegree u : ℝ) = ((degreeOrient G).inArcDegree u : ℝ) := by
      nlinarith
    have h3 : (G.degree v : ℝ) = (G.degree u : ℝ) := by nlinarith
    exact ⟨(by exact_mod_cast h3 : G.degree v = G.degree u).symm,
      by exact_mod_cast h2, by exact_mod_cast h1⟩

end OperationA

/-! ### 3. Operation B (`main.tex:227-242`) -/

section OperationB

/-- **Operation B**: if `v ∈ Y`, `(u, v)` and `(v, w)` are arcs in `degreeOrient G`, and
`¬ G.Adj u w`, then `cM₂(G) < cM₂(G - uv - vw + uw)`. -/
theorem operation_B {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v w : V} (hv : v ∈ yFinset G)
    (huv : (degreeOrient G).arc u v) (hvw : (degreeOrient G).arc v w)
    (huw : ¬ G.Adj u w) :
    G.complementarySecondZagrebIndex <
      (addEdge (delEdge (delEdge G u v) v w) u w).complementarySecondZagrebIndex := by
  let F := degreeOrient G
  have hduv : G.degree v < G.degree u := ((degreeOrient_arc G u v).mp huv).2
  have hdvw : G.degree w < G.degree v := ((degreeOrient_arc G v w).mp hvw).2
  have hne_uv : u ≠ v := fun h ↦ by subst h; omega
  have hne_vw : v ≠ w := fun h ↦ by subst h; omega
  have hne_uw : u ≠ w := fun h ↦ by subst h; omega
  let F₁ := delArc F u v
  have hvw₁ : F₁.arc v w := by
    rw [delArc_arc]
    exact ⟨hvw, fun ⟨h₁, _⟩ ↦ hne_uv h₁.symm⟩
  let F₂ := delArc F₁ v w
  have hF₁_ug : F₁.underlyingGraph = delEdge G u v := by
    rw [underlyingGraph_delArc F huv, underlyingGraph_degreeOrient]
  have hF₂_ug : F₂.underlyingGraph = delEdge (delEdge G u v) v w := by
    rw [underlyingGraph_delArc F₁ hvw₁, hF₁_ug]
  have hnot_uw : ¬ F₂.underlyingGraph.Adj u w := by
    rw [hF₂_ug]
    simp [huw]
  let F' := addArc F₂ u w hne_uw hnot_uw
  have hF'_ug : F'.underlyingGraph = addEdge (delEdge (delEdge G u v) v w) u w := by
    rw [underlyingGraph_addArc, hF₂_ug]
  have h1_out_u : 1 ≤ F.outArcDegree u := by
    rw [MixedGraph.outArcDegree_def]
    exact Finset.one_le_card.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
  have h1_in_v : 1 ≤ F.inArcDegree v := by
    rw [MixedGraph.inArcDegree_def]
    exact Finset.one_le_card.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
  have h1_out_v : 1 ≤ F.outArcDegree v := by
    rw [MixedGraph.outArcDegree_def]
    exact Finset.one_le_card.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩
  have h1_in_w : 1 ≤ F.inArcDegree w := by
    rw [MixedGraph.inArcDegree_def]
    exact Finset.one_le_card.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩
  have h1_deg_u : 1 ≤ F.degree u := by
    rw [MixedGraph.degree_eq_digonDegree_add_outArcDegree_add_inArcDegree]
    omega
  have h2_deg_v : 2 ≤ F.degree v := by
    rw [MixedGraph.degree_eq_digonDegree_add_outArcDegree_add_inArcDegree]
    omega
  have h1_deg_w : 1 ≤ F.degree w := by
    rw [MixedGraph.degree_eq_digonDegree_add_outArcDegree_add_inArcDegree]
    omega
  have hbound := sub_complementarySecondZagrebIndex_ge_sum_of_agree_outside G
    (addEdge (delEdge (delEdge G u v) v w) u w) F' hF'_ug {v} (by
      intro x hx
      have hxv : x ≠ v := by simpa using hx
      have hout : F'.outArcDegree x = F.outArcDegree x := by
        rw [outArcDegree_addArc F₂ hne_uw hnot_uw, outArcDegree_delArc F₁ hvw₁,
          outArcDegree_delArc F huv]
        by_cases hxu : x = u
        · subst hxu; simp only [hxv, ↓reduceIte, Nat.sub_zero]; omega
        · simp [hxu, hxv]
      have hin : F'.inArcDegree x = F.inArcDegree x := by
        rw [inArcDegree_addArc F₂ hne_uw hnot_uw, inArcDegree_delArc F₁ hvw₁,
          inArcDegree_delArc F huv]
        by_cases hxw : x = w
        · subst hxw; simp only [hxv, ↓reduceIte, Nat.sub_zero]; omega
        · simp [hxw, hxv]
      have hdeg : F'.degree x = F.degree x := by
        rw [degree_addArc F₂ hne_uw hnot_uw, degree_delArc F₁ hvw₁, degree_delArc F huv]
        by_cases hxu : x = u
        · subst hxu
          simp only [hne_uw, hxv, or_false, ↓reduceIte, Nat.sub_zero]
          omega
        · by_cases hxw : x = w
          · subst hxw
            simp only [hxu, hxv, false_or, or_true, ↓reduceIte, Nat.sub_zero]
            omega
          · simp [hxu, hxw, hxv]
      exact ⟨hout, hin, hdeg⟩)
  rw [Finset.sum_singleton] at hbound
  have hov : F'.outArcDegree v = F.outArcDegree v - 1 := by
    rw [outArcDegree_addArc F₂ hne_uw hnot_uw, outArcDegree_delArc F₁ hvw₁,
      outArcDegree_delArc F huv]
    simp [hne_uv.symm]
  have hiv : F'.inArcDegree v = F.inArcDegree v - 1 := by
    rw [inArcDegree_addArc F₂ hne_uw hnot_uw, inArcDegree_delArc F₁ hvw₁,
      inArcDegree_delArc F huv]
    simp [hne_vw]
  have hdv : F'.degree v = F.degree v - 2 := by
    rw [degree_addArc F₂ hne_uw hnot_uw, degree_delArc F₁ hvw₁, degree_delArc F huv]
    simp only [hne_uv.symm, hne_vw, or_self, ↓reduceIte, add_zero, or_true, true_or]
    omega
  have hv_lt : (F.outArcDegree v : ℝ) < (F.inArcDegree v : ℝ) := by
    exact_mod_cast (mem_yFinset G v).mp hv
  have hdv_ge : (2 : ℝ) ≤ (F.degree v : ℝ) := by exact_mod_cast h2_deg_v
  have hov_cast : (F'.outArcDegree v : ℝ) = (F.outArcDegree v : ℝ) - 1 := by
    rw [hov, Nat.cast_sub h1_out_v, Nat.cast_one]
  have hiv_cast : (F'.inArcDegree v : ℝ) = (F.inArcDegree v : ℝ) - 1 := by
    rw [hiv, Nat.cast_sub h1_in_v, Nat.cast_one]
  have hdv_cast : (F'.degree v : ℝ) = (F.degree v : ℝ) - 2 := by
    rw [hdv, Nat.cast_sub h2_deg_v, Nat.cast_ofNat]
  rw [hov_cast, hiv_cast, hdv_cast] at hbound
  have hpos :
      (0 : ℝ) < -4 * ((F.outArcDegree v : ℝ) - (F.inArcDegree v : ℝ)) * ((F.degree v : ℝ) - 1) := by
    nlinarith
  have halg :
      (((F.outArcDegree v : ℝ) - 1) - ((F.inArcDegree v : ℝ) - 1)) * ((F.degree v : ℝ) - 2) ^ 2 -
        ((F.outArcDegree v : ℝ) - (F.inArcDegree v : ℝ)) * (F.degree v : ℝ) ^ 2 =
      -4 * ((F.outArcDegree v : ℝ) - (F.inArcDegree v : ℝ)) * ((F.degree v : ℝ) - 1) := by
    ring
  linarith

end OperationB

end Papers.arxiv_2503_01343

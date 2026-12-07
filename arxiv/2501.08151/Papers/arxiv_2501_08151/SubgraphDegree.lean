module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Renormalising
   Feynman diagrams with multi-indices", arXiv:2501.08151 (v3),
   https://arxiv.org/abs/2501.08151v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2501_08151.FeynmanDiagram

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith

/-!
# Valuation Map, Subgraphs, and Subgraph Degrees for Feynman Diagrams

Formalization of the Feynman-diagram valuation map `\Pi_{\mathbf{F}}` and the combinatorics of
subgraphs, connected components, and subgraph degrees from Sections 2.1 and 2.2 of Yvain Bruned
and Yingtong Hou, *Renormalising Feynman diagrams with multi-indices* (`arXiv:2501.08151v3`),
under standard Lean axioms.

## Main declarations

- `edgeEnd₁`, `edgeEnd₂`, `edgeWeight`, `concreteIntegrand`, `concretePiF`, `piF`, `piFAlg`:
  the Feynman-diagram valuation map `\Pi_{\mathbf{F}}` on concrete diagrams, isomorphism classes
  (`FeynmanDiagram`), and the forest algebra `DiagramForestAlg` (`eq:valuation`, L1645 and
  L1685).
- `activeVerts`, `AdjIn`, `ReachIn`, `IsConnectedEdgeSet`, `subgraphDeg`, `compVerts`,
  `compCount`, `fullCompCount`, `HasPosSubgraphDeg`, `FeynmanDiagram.HasPosSubgraphDeg`:
  subgraphs, connected components, subgraph degrees (`eq:Fdeg`, L1695–1697), and the
  positive-subgraph-degree condition (`prop:divergence_degree`, L1698–1701).
- `forestSubgraphDeg_pos_of_hasPosSubgraphDeg`, `hasPosSubgraphDeg_iff_forall_nonempty`,
  `FeynmanDiagram.hasPosSubgraphDeg_iff_forall_nonempty`: additive decomposition of subgraph
  degrees across connected components and equivalence between positivity on connected nonempty
  subgraphs and positivity on all nonempty subgraphs.

## Source correspondence

- Valuation map `\Pi_{\mathbf{F}}` (`multi_indices_QFT.tex`, `eq:valuation`, L1645; L1685)
- Subgraphs and subgraph degree (`eq:Fdeg`, L1695–1697)
- Subgraph positivity criterion (`prop:divergence_degree`, L1698–1701)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators
open MeasureTheory

public section

/-! ### Valuation Map on Concrete Diagrams, Isomorphism Classes, and Forests -/

/-- Canonical first endpoint of an edge `e` in a concrete Feynman diagram. -/
noncomputable def edgeEnd₁ (G : ConcreteDiagram) (e : Fin G.ne) : Fin G.nv :=
  (G.exists_isLink e).choose

/-- Canonical second endpoint of an edge `e` in a concrete Feynman diagram. -/
noncomputable def edgeEnd₂ (G : ConcreteDiagram) (e : Fin G.ne) : Fin G.nv :=
  (G.exists_isLink e).choose_spec.choose

/-- The canonical endpoints of an edge `e` are distinct. -/
theorem edgeEnd₁_ne_edgeEnd₂ (G : ConcreteDiagram) (e : Fin G.ne) :
    edgeEnd₁ G e ≠ edgeEnd₂ G e :=
  (G.exists_isLink e).choose_spec.choose_spec.1

/-- The edge `e` links `edgeEnd₁ G e` and `edgeEnd₂ G e`. -/
theorem isLink_edgeEnd (G : ConcreteDiagram) (e : Fin G.ne) :
    G.graph.IsLink e (edgeEnd₁ G e) (edgeEnd₂ G e) :=
  (G.exists_isLink e).choose_spec.choose_spec.2

/-- Edge kernel factor `K(x_{e_+} - x_{e_-})` for an edge `e` of a concrete diagram. -/
noncomputable def edgeWeight {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : ConcreteDiagram) (x : Fin G.nv → EuclideanSpace ℝ (Fin d)) (e : Fin G.ne) : ℝ :=
  K (x (edgeEnd₁ G e) - x (edgeEnd₂ G e))

/-- Unfolding lemma for `edgeWeight`. -/
theorem edgeWeight_def {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : ConcreteDiagram) (x : Fin G.nv → EuclideanSpace ℝ (Fin d)) (e : Fin G.ne) :
    edgeWeight K G x e = K (x (edgeEnd₁ G e) - x (edgeEnd₂ G e)) := by rfl

/-- For a symmetric kernel `K(-z) = K(z)`, `edgeWeight` is independent of endpoint ordering. -/
theorem edgeWeight_eq_of_isLink {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ∀ z, K (-z) = K z) {G : ConcreteDiagram} {e : Fin G.ne} {u v : Fin G.nv}
    (h : G.graph.IsLink e u v) (x : Fin G.nv → EuclideanSpace ℝ (Fin d)) :
    edgeWeight K G x e = K (x u - x v) := by
  rw [edgeWeight_def]
  have h0 := isLink_edgeEnd G e
  have hu : u = edgeEnd₁ G e ∨ u = edgeEnd₂ G e := h.inc_left.eq_or_eq_of_isLink h0
  have hv : v = edgeEnd₁ G e ∨ v = edgeEnd₂ G e := h.inc_right.eq_or_eq_of_isLink h0
  have huv : u ≠ v := G.ne_of_isLink h
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact absurd rfl huv
  · rfl
  · rw [← hK (x (edgeEnd₂ G e) - x (edgeEnd₁ G e)), neg_sub]
  · exact absurd rfl huv

/-- Integrand `\prod_{e \in \mathcal{E}} K(x_{e_+} - x_{e_-})` of a concrete diagram. -/
noncomputable def concreteIntegrand {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : ConcreteDiagram) (x : Fin G.nv → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ e : Fin G.ne, edgeWeight K G x e

/-- Unfolding lemma for `concreteIntegrand`. -/
theorem concreteIntegrand_def {d : ℕ} (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (G : ConcreteDiagram) (x : Fin G.nv → EuclideanSpace ℝ (Fin d)) :
    concreteIntegrand K G x = ∏ e : Fin G.ne, edgeWeight K G x e := by rfl

/-- Measurability of `concreteIntegrand` for a measurable kernel `K`. -/
theorem measurable_concreteIntegrand {d : ℕ} {K : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : Measurable K) (G : ConcreteDiagram) :
    Measurable (concreteIntegrand K G) := by
  have hfun : concreteIntegrand K G = fun x ↦ ∏ e : Fin G.ne, edgeWeight K G x e := by
    ext x; rfl
  rw [hfun]
  refine Finset.measurable_prod Finset.univ fun e _ ↦ ?_
  have he : (fun x : Fin G.nv → EuclideanSpace ℝ (Fin d) ↦ edgeWeight K G x e) =
      fun x ↦ K (x (edgeEnd₁ G e) - x (edgeEnd₂ G e)) := by ext x; rfl
  rw [he]
  exact hK.comp ((measurable_pi_apply (edgeEnd₁ G e)).sub (measurable_pi_apply (edgeEnd₂ G e)))

/-- Valuation `\Pi_{\mathbf{F}}(G) = \int_{\Lambda^{|\mathcal{V}|}} \prod_e K(x_{e_+} - x_{e_-})`
on a concrete diagram. -/
noncomputable def concretePiF {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (G : ConcreteDiagram) : ℝ :=
  ∫ x : Fin G.nv → EuclideanSpace ℝ (Fin d) in Set.pi Set.univ (fun _ ↦ Λ),
    concreteIntegrand K G x

/-- Unfolding lemma for `concretePiF` in terms of `concreteIntegrand`. -/
theorem concretePiF_def {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (G : ConcreteDiagram) :
    concretePiF Λ K G =
      ∫ x : Fin G.nv → EuclideanSpace ℝ (Fin d) in Set.pi Set.univ (fun _ ↦ Λ),
        concreteIntegrand K G x := by rfl

/-- Expansion of `concretePiF` as the set integral of the edge-weight product. -/
theorem concretePiF_eq_setIntegral_prod {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (G : ConcreteDiagram) :
    concretePiF Λ K G =
      ∫ x : Fin G.nv → EuclideanSpace ℝ (Fin d) in Set.pi Set.univ (fun _ ↦ Λ),
        ∏ e : Fin G.ne, edgeWeight K G x e := by rfl

/-- For a symmetric kernel, `concretePiF` is invariant under diagram isomorphism. -/
theorem concretePiF_eq_of_iso {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d)))
    {K : EuclideanSpace ℝ (Fin d) → ℝ} (hK : ∀ z, K (-z) = K z)
    {G₁ G₂ : ConcreteDiagram} (φ : DiagramIso G₁ G₂) :
    concretePiF Λ K G₁ = concretePiF Λ K G₂ := by
  let eV : Fin G₁.nv ≃ Fin G₂.nv := DiagramIso.vEquiv φ
  let eE : Fin G₁.ne ≃ Fin G₂.ne := DiagramIso.eEquiv φ
  let Ψ : (Fin G₁.nv → EuclideanSpace ℝ (Fin d)) ≃ᵐ (Fin G₂.nv → EuclideanSpace ℝ (Fin d)) :=
    MeasurableEquiv.piCongrLeft (fun _ ↦ EuclideanSpace ℝ (Fin d)) eV
  have hmp : MeasurePreserving Ψ volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ ↦ EuclideanSpace ℝ (Fin d)) eV
  have hpre : Ψ ⁻¹' (Set.pi Set.univ fun _ ↦ Λ) = Set.pi Set.univ fun _ ↦ Λ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · intro hx v
      have := hx (eV v)
      simpa [Ψ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply] using this
    · intro hx w
      have := hx (eV.symm w)
      simpa [Ψ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply] using this
  have hfun : ∀ x, concreteIntegrand K G₂ (Ψ x) = concreteIntegrand K G₁ x := by
    intro x
    simp only [concreteIntegrand_def]
    rw [← Equiv.prod_comp eE]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    have hlink : G₂.graph.IsLink (eE e) (eV (edgeEnd₁ G₁ e)) (eV (edgeEnd₂ G₁ e)) :=
      (DiagramIso.map_isLink_fin_iff φ e (edgeEnd₁ G₁ e) (edgeEnd₂ G₁ e)).mpr
        (isLink_edgeEnd G₁ e)
    rw [edgeWeight_eq_of_isLink hK hlink, edgeWeight_def]
    simp [Ψ, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  rw [concretePiF, concretePiF, ← hmp.setIntegral_preimage_emb Ψ.measurableEmbedding, hpre]
  exact (integral_congr_ae (Filter.Eventually.of_forall hfun)).symm

/-- Valuation map `\Pi_{\mathbf{F}} : \mathbf{F} \to \mathbb{R}` on isomorphism classes of
Feynman diagrams. -/
noncomputable def piF {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ z, K (-z) = K z) : FeynmanDiagram → ℝ :=
  FeynmanDiagram.lift (concretePiF Λ K) fun _ _ ⟨φ⟩ ↦ concretePiF_eq_of_iso Λ hK φ

@[simp]
theorem piF_mk {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ z, K (-z) = K z) (G : ConcreteDiagram) :
    piF Λ K hK G.toFeynmanDiagram = concretePiF Λ K G := by
  rw [piF, FeynmanDiagram.lift_mk]

/-- Multiplicative extension of `\Pi_{\mathbf{F}}` to the forest algebra
`\langle \mathcal{F} \rangle`. -/
noncomputable def piFAlg {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ z, K (-z) = K z) : DiagramForestAlg →ₐ[ℝ] ℝ :=
  MvPolynomial.aeval (piF Λ K hK)

/-- Unfolding lemma for `piFAlg`. -/
theorem piFAlg_def {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ z, K (-z) = K z) :
    piFAlg Λ K hK = MvPolynomial.aeval (piF Λ K hK) := by rfl

@[simp]
theorem piFAlg_X {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ z, K (-z) = K z) (Γ : FeynmanDiagram) :
    piFAlg Λ K hK (MvPolynomial.X Γ) = piF Λ K hK Γ := by
  simp [piFAlg]

/-- On a forest monomial, `\Pi_{\mathbf{F}}` evaluates to the product of component valuations. -/
theorem piFAlg_forestMonomialF {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d)))
    (K : EuclideanSpace ℝ (Fin d) → ℝ) (hK : ∀ z, K (-z) = K z) (F : DiagramForest) :
    piFAlg Λ K hK (forestMonomialF F) = ∏ Γ ∈ F.support, (piF Λ K hK Γ) ^ (F Γ) := by
  rw [piFAlg_def, forestMonomialF_def, MvPolynomial.aeval_monomial, map_one, one_mul,
    Finsupp.prod]

/-! ### Subgraphs, Connected Components, and Subgraph Degrees -/

/-- Active vertices of an edge subset `S`: all vertices incident to at least one edge in `S`. -/
noncomputable def activeVerts (G : ConcreteDiagram) (S : Finset (Fin G.ne)) :
    Finset (Fin G.nv) := by
  classical
  exact Finset.univ.filter fun v ↦ ∃ e ∈ S, G.graph.Inc e v

@[simp]
theorem mem_activeVerts {G : ConcreteDiagram} {S : Finset (Fin G.ne)} {v : Fin G.nv} :
    v ∈ activeVerts G S ↔ ∃ e ∈ S, G.graph.Inc e v := by
  classical
  simp [activeVerts]

/-- Every nonempty edge subset has at least two active vertices. -/
theorem two_le_card_activeVerts {G : ConcreteDiagram} {S : Finset (Fin G.ne)} (hS : S.Nonempty) :
    2 ≤ (activeVerts G S).card := by
  obtain ⟨e, he⟩ := hS
  have hsub : ({edgeEnd₁ G e, edgeEnd₂ G e} : Finset (Fin G.nv)) ⊆ activeVerts G S := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_activeVerts.mpr ⟨e, he, (isLink_edgeEnd G e).inc_left⟩
    · exact mem_activeVerts.mpr ⟨e, he, (isLink_edgeEnd G e).inc_right⟩
  calc
    2 = ({edgeEnd₁ G e, edgeEnd₂ G e} : Finset (Fin G.nv)).card :=
      (Finset.card_pair (edgeEnd₁_ne_edgeEnd₂ G e)).symm
    _ ≤ (activeVerts G S).card := Finset.card_le_card hsub

/-- All vertices of a concrete Feynman diagram are active for `Finset.univ`. -/
theorem activeVerts_univ (G : ConcreteDiagram) : activeVerts G Finset.univ = Finset.univ := by
  ext v
  simp only [mem_activeVerts, Finset.mem_univ, true_and, iff_true]
  have hpos : 0 < (G.incEdges v).card := by
    rw [← G.arity_eq_card_incEdges]
    exact Nat.lt_of_lt_of_le (by omega) (G.one_le_arity v)
  obtain ⟨e, he⟩ := Finset.card_pos.mp hpos
  exact ⟨e, (G.mem_incEdges).mp he⟩

/-- Adjacency relation on `Fin G.nv` using edges from `S`. -/
@[expose] def AdjIn (G : ConcreteDiagram) (S : Finset (Fin G.ne)) (u v : Fin G.nv) : Prop :=
  ∃ e ∈ S, G.graph.IsLink e u v

@[simp]
theorem adjIn_iff {G : ConcreteDiagram} {S : Finset (Fin G.ne)} {u v : Fin G.nv} :
    AdjIn G S u v ↔ ∃ e ∈ S, G.graph.IsLink e u v := Iff.rfl

/-- Reachability relation on `Fin G.nv` using edges from `S`. -/
@[expose] def ReachIn (G : ConcreteDiagram) (S : Finset (Fin G.ne)) :
    Fin G.nv → Fin G.nv → Prop :=
  Relation.ReflTransGen (AdjIn G S)

/-- Unfolding lemma for `ReachIn`. -/
theorem reachIn_def (G : ConcreteDiagram) (S : Finset (Fin G.ne)) :
    ReachIn G S = Relation.ReflTransGen (AdjIn G S) := rfl

/-- Reflexivity of `ReachIn`. -/
theorem reachIn_refl (G : ConcreteDiagram) (S : Finset (Fin G.ne)) (v : Fin G.nv) :
    ReachIn G S v v := Relation.ReflTransGen.refl

/-- Transitivity of `ReachIn`. -/
theorem reachIn_trans {G : ConcreteDiagram} {S : Finset (Fin G.ne)} {u v w : Fin G.nv}
    (h₁ : ReachIn G S u v) (h₂ : ReachIn G S v w) : ReachIn G S u w := h₁.trans h₂

/-- Symmetry of `ReachIn`. -/
theorem reachIn_symm {G : ConcreteDiagram} {S : Finset (Fin G.ne)} {u v : Fin G.nv}
    (h : ReachIn G S u v) : ReachIn G S v u := by
  induction h with
  | refl => exact reachIn_refl G S _
  | tail _ hstep ih =>
    obtain ⟨e, he, hl⟩ := hstep
    exact (Relation.ReflTransGen.single ⟨e, he, hl.symm⟩).trans ih

/-- Monotonicity of `ReachIn` with respect to edge-subset inclusion. -/
theorem reachIn_mono {G : ConcreteDiagram} {S₁ S₂ : Finset (Fin G.ne)} (hS : S₁ ⊆ S₂)
    {u v : Fin G.nv} (h : ReachIn G S₁ u v) : ReachIn G S₂ u v := by
  induction h with
  | refl => exact reachIn_refl G S₂ _
  | tail _ hstep ih =>
    obtain ⟨e, he, hl⟩ := hstep
    exact ih.trans (Relation.ReflTransGen.single ⟨e, hS he, hl⟩)

/-- Every pair of vertices in a concrete diagram is reachable using `Finset.univ`. -/
theorem reachIn_univ (G : ConcreteDiagram) (u v : Fin G.nv) : ReachIn G Finset.univ u v := by
  have hreach : G.graph.Reachable u v :=
    G.connected.reachable (G.mem_vertexSet u) (G.mem_vertexSet v)
  rw [Graph.reachable_def] at hreach
  obtain ⟨_, ⟨p⟩⟩ := hreach
  induction p with
  | nil => exact reachIn_refl G Finset.univ _
  | @cons _ b _ e hlink _ ih =>
    exact (Relation.ReflTransGen.single ⟨e, Finset.mem_univ e, hlink⟩).trans
      (ih (G.mem_vertexSet b))

/-- Predicate that a nonempty edge subset `S` induces a connected subgraph on
`activeVerts G S`. -/
def IsConnectedEdgeSet (G : ConcreteDiagram) (S : Finset (Fin G.ne)) : Prop :=
  S.Nonempty ∧ ∀ u ∈ activeVerts G S, ∀ v ∈ activeVerts G S, ReachIn G S u v

@[simp]
theorem isConnectedEdgeSet_iff (G : ConcreteDiagram) (S : Finset (Fin G.ne)) :
    IsConnectedEdgeSet G S ↔
      S.Nonempty ∧ ∀ u ∈ activeVerts G S, ∀ v ∈ activeVerts G S, ReachIn G S u v := by rfl

/-- The full edge set `Finset.univ` of a concrete diagram is connected. -/
theorem isConnectedEdgeSet_univ (G : ConcreteDiagram) : IsConnectedEdgeSet G Finset.univ :=
  ⟨⟨⟨0, G.ne_pos⟩, Finset.mem_univ _⟩, fun u _ v _ ↦ reachIn_univ G u v⟩

/-- Degree `\deg \bar\Gamma = \ell |\bar{\mathcal{E}}| + d(|\bar{\mathcal{V}}| - 1)` of a subgraph
specified by an edge subset `S`. -/
noncomputable def subgraphDeg (d : ℕ) (ℓ : ℝ) (G : ConcreteDiagram)
    (S : Finset (Fin G.ne)) : ℝ :=
  ℓ * (S.card : ℝ) + (d : ℝ) * (((activeVerts G S).card - 1 : ℕ) : ℝ)

/-- Unfolding lemma for `subgraphDeg`. -/
theorem subgraphDeg_def (d : ℕ) (ℓ : ℝ) (G : ConcreteDiagram) (S : Finset (Fin G.ne)) :
    subgraphDeg d ℓ G S =
      ℓ * (S.card : ℝ) + (d : ℝ) * (((activeVerts G S).card - 1 : ℕ) : ℝ) := by
  rfl

/-- The subgraph degree of the full edge set equals `diagramDeg`. -/
theorem subgraphDeg_univ (d : ℕ) (ℓ : ℝ) (G : ConcreteDiagram) :
    subgraphDeg d ℓ G Finset.univ = diagramDeg d ℓ G.toFeynmanDiagram := by
  rw [subgraphDeg_def, diagramDeg_def, activeVerts_univ]; simp

/-- Positive-subgraph-degree condition on a concrete diagram: every connected nonempty subgraph
has strictly positive degree. -/
def HasPosSubgraphDeg (d : ℕ) (ℓ : ℝ) (G : ConcreteDiagram) : Prop :=
  ∀ S : Finset (Fin G.ne), IsConnectedEdgeSet G S → 0 < subgraphDeg d ℓ G S

@[simp]
theorem hasPosSubgraphDeg_iff (d : ℕ) (ℓ : ℝ) (G : ConcreteDiagram) :
    HasPosSubgraphDeg d ℓ G ↔
      ∀ S : Finset (Fin G.ne), IsConnectedEdgeSet G S → 0 < subgraphDeg d ℓ G S := by rfl

private theorem hasPosSubgraphDeg_of_iso {d : ℕ} {ℓ : ℝ} {G₁ G₂ : ConcreteDiagram}
    (φ : DiagramIso G₁ G₂) (h : HasPosSubgraphDeg d ℓ G₁) : HasPosSubgraphDeg d ℓ G₂ := by
  classical
  intro S₂ hconn₂
  let S₁ : Finset (Fin G₁.ne) := S₂.map (DiagramIso.eEquiv φ).symm.toEmbedding
  have hact : activeVerts G₁ S₁ =
      (activeVerts G₂ S₂).map (DiagramIso.vEquiv φ).symm.toEmbedding := by
    ext v₁
    simp only [mem_activeVerts, Finset.mem_map, Equiv.coe_toEmbedding, S₁]
    constructor
    · rintro ⟨e₁, ⟨e₂, he₂, rfl⟩, hinc⟩
      refine ⟨DiagramIso.vEquiv φ v₁, ⟨e₂, he₂, ?_⟩, by simp⟩
      simpa using (DiagramIso.map_inc_fin_iff φ ((DiagramIso.eEquiv φ).symm e₂) v₁).mpr hinc
    · rintro ⟨v₂, ⟨e₂, he₂, hinc⟩, rfl⟩
      refine ⟨(DiagramIso.eEquiv φ).symm e₂, ⟨e₂, he₂, rfl⟩, ?_⟩
      exact (DiagramIso.map_inc_fin_iff φ ((DiagramIso.eEquiv φ).symm e₂)
        ((DiagramIso.vEquiv φ).symm v₂)).mp (by simpa using hinc)
  have hreach : ∀ a b : Fin G₂.nv, ReachIn G₂ S₂ a b →
      ReachIn G₁ S₁ ((DiagramIso.vEquiv φ).symm a) ((DiagramIso.vEquiv φ).symm b) := by
    intro a b hr
    induction hr with
    | refl => exact reachIn_refl G₁ S₁ _
    | tail _ hstep ih =>
      obtain ⟨e₂, he₂, hlink⟩ := hstep
      refine ih.trans (Relation.ReflTransGen.single ⟨(DiagramIso.eEquiv φ).symm e₂,
        Finset.mem_map.mpr ⟨e₂, he₂, rfl⟩, ?_⟩)
      exact (DiagramIso.map_isLink_fin_iff φ ((DiagramIso.eEquiv φ).symm e₂)
        ((DiagramIso.vEquiv φ).symm _) ((DiagramIso.vEquiv φ).symm _)).mp (by simpa using hlink)
  have hconn₁ : IsConnectedEdgeSet G₁ S₁ := by
    refine ⟨hconn₂.1.map, fun u hu v hv ↦ ?_⟩
    rw [hact, Finset.mem_map] at hu hv
    obtain ⟨u₂, hu₂, rfl⟩ := hu; obtain ⟨v₂, hv₂, rfl⟩ := hv
    exact hreach u₂ v₂ (hconn₂.2 u₂ hu₂ v₂ hv₂)
  have hpos := h S₁ hconn₁
  have hdeg : subgraphDeg d ℓ G₁ S₁ = subgraphDeg d ℓ G₂ S₂ := by
    simp only [subgraphDeg_def, S₁, hact, Finset.card_map]
  rwa [hdeg] at hpos

/-- Positive subgraph degree is invariant under diagram isomorphism. -/
theorem hasPosSubgraphDeg_iff_of_iso {d : ℕ} {ℓ : ℝ} {G₁ G₂ : ConcreteDiagram}
    (φ : DiagramIso G₁ G₂) : HasPosSubgraphDeg d ℓ G₁ ↔ HasPosSubgraphDeg d ℓ G₂ :=
  ⟨hasPosSubgraphDeg_of_iso φ, hasPosSubgraphDeg_of_iso φ.symm⟩

/-- Positive-subgraph-degree condition on isomorphism classes `FeynmanDiagram`. -/
def FeynmanDiagram.HasPosSubgraphDeg (d : ℕ) (ℓ : ℝ) : FeynmanDiagram → Prop :=
  FeynmanDiagram.lift (Papers.arxiv_2501_08151.HasPosSubgraphDeg d ℓ)
    fun _ _ ⟨φ⟩ ↦ propext (hasPosSubgraphDeg_iff_of_iso φ)

@[simp]
theorem FeynmanDiagram.hasPosSubgraphDeg_mk (d : ℕ) (ℓ : ℝ) (G : ConcreteDiagram) :
    G.toFeynmanDiagram.HasPosSubgraphDeg d ℓ ↔
      Papers.arxiv_2501_08151.HasPosSubgraphDeg d ℓ G := by
  rw [FeynmanDiagram.HasPosSubgraphDeg, FeynmanDiagram.lift_mk]

/-- Connected component of vertex `v` in `(Fin G.nv, S)`. -/
noncomputable def compVerts (G : ConcreteDiagram) (S : Finset (Fin G.ne))
    (v : Fin G.nv) : Finset (Fin G.nv) := by
  classical
  exact Finset.univ.filter (ReachIn G S v)

@[simp]
theorem mem_compVerts {G : ConcreteDiagram} {S : Finset (Fin G.ne)} {v w : Fin G.nv} :
    w ∈ compVerts G S v ↔ ReachIn G S v w := by
  classical simp [compVerts]

/-- Two vertices have the same connected component in `S` iff they are `ReachIn`-related. -/
theorem compVerts_eq_iff {G : ConcreteDiagram} {S : Finset (Fin G.ne)} {u v : Fin G.nv} :
    compVerts G S u = compVerts G S v ↔ ReachIn G S u v := by
  refine ⟨fun h ↦ mem_compVerts.mp (h ▸ mem_compVerts.mpr (reachIn_refl G S v)), fun h ↦ ?_⟩
  ext w; simp only [mem_compVerts]
  exact ⟨fun huw ↦ reachIn_trans (reachIn_symm h) huw, fun hvw ↦ reachIn_trans h hvw⟩

private theorem compVerts_subset_activeVerts {G : ConcreteDiagram} {S : Finset (Fin G.ne)}
    {v : Fin G.nv} (hv : v ∈ activeVerts G S) : compVerts G S v ⊆ activeVerts G S := by
  intro w hw
  cases mem_compVerts.mp hw with
  | refl => exact hv
  | tail _ hstep => obtain ⟨e, he, hl⟩ := hstep; exact mem_activeVerts.mpr ⟨e, he, hl.inc_right⟩

/-- An inactive vertex forms a singleton connected component `{v}` in `(Fin G.nv, S)`. -/
theorem compVerts_of_not_active {G : ConcreteDiagram} {S : Finset (Fin G.ne)}
    {v : Fin G.nv} (hv : v ∉ activeVerts G S) : compVerts G S v = {v} := by
  ext w
  simp only [mem_compVerts, Finset.mem_singleton]
  refine ⟨fun hr ↦ ?_, fun h ↦ h ▸ reachIn_refl G S v⟩
  rcases Relation.ReflTransGen.cases_head hr with rfl | ⟨_, ⟨e, he, hl⟩, _⟩
  · rfl
  · exact absurd (mem_activeVerts.mpr ⟨e, he, hl.inc_left⟩) hv

/-- Number of connected components of `(activeVerts G S, S)`. -/
noncomputable def compCount (G : ConcreteDiagram) (S : Finset (Fin G.ne)) : ℕ :=
  ((activeVerts G S).image (compVerts G S)).card

/-- Unfolding lemma for `compCount`. -/
theorem compCount_def (G : ConcreteDiagram) (S : Finset (Fin G.ne)) :
    compCount G S = ((activeVerts G S).image (compVerts G S)).card := by rfl

/-- Number of connected components of `(Fin G.nv, S)` including isolated vertices. -/
noncomputable def fullCompCount (G : ConcreteDiagram) (S : Finset (Fin G.ne)) : ℕ :=
  ((Finset.univ : Finset (Fin G.nv)).image (compVerts G S)).card

/-- Unfolding lemma for `fullCompCount`. -/
theorem fullCompCount_def (G : ConcreteDiagram) (S : Finset (Fin G.ne)) :
    fullCompCount G S = ((Finset.univ : Finset (Fin G.nv)).image (compVerts G S)).card := by rfl

/-- Active-vertex count minus active-component count equals `G.nv - fullCompCount G S`. -/
theorem card_activeVerts_sub_compCount (G : ConcreteDiagram) (S : Finset (Fin G.ne)) :
    (activeVerts G S).card - compCount G S = G.nv - fullCompCount G S := by
  classical
  let iso : Finset (Fin G.nv) := Finset.univ \ activeVerts G S
  let actC := (activeVerts G S).image (compVerts G S)
  let isoC := iso.image fun v ↦ ({v} : Finset (Fin G.nv))
  have hfull : (Finset.univ : Finset (Fin G.nv)).image (compVerts G S) = actC ∪ isoC := by
    ext C
    simp only [actC, isoC, iso, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_sdiff]
    constructor
    · rintro ⟨v, rfl⟩
      by_cases hv : v ∈ activeVerts G S
      · exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr ⟨v, hv, (compVerts_of_not_active hv).symm⟩
    · rintro (⟨v, _, rfl⟩ | ⟨v, hv, rfl⟩)
      · exact ⟨v, rfl⟩
      · exact ⟨v, compVerts_of_not_active hv⟩
  have hdisj : Disjoint actC isoC := by
    rw [Finset.disjoint_left]
    intro C hC₁ hC₂
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hC₁
    obtain ⟨v, hv, hvC⟩ := Finset.mem_image.mp hC₂
    exact (Finset.mem_sdiff.mp hv).2 (compVerts_subset_activeVerts hu (by rw [← hvC]; simp))
  have hfull_eq : fullCompCount G S = compCount G S + iso.card := by
    rw [fullCompCount_def, compCount_def, hfull, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ fun _ _ h ↦ Finset.singleton_injective h]
  have hpart : (activeVerts G S).card + iso.card = G.nv := by
    simpa [iso, add_comm] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (activeVerts G S))
  have hle : compCount G S ≤ (activeVerts G S).card := Finset.card_image_le
  omega

private noncomputable def compEdges (G : ConcreteDiagram) (S : Finset (Fin G.ne))
    (C : Finset (Fin G.nv)) : Finset (Fin G.ne) := by
  classical exact S.filter fun e ↦ edgeEnd₁ G e ∈ C

/-- If every connected nonempty subgraph of `G` has positive degree, then every nonempty subgraph
`S` (possibly disconnected) satisfies `0 < ℓ |S| + d (|V(S)| - c(S))`. -/
theorem forestSubgraphDeg_pos_of_hasPosSubgraphDeg {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram}
    (hdeg : HasPosSubgraphDeg d ℓ G) {S : Finset (Fin G.ne)} (hS : S.Nonempty) :
    0 < ℓ * (S.card : ℝ) + (d : ℝ) * (((activeVerts G S).card - compCount G S : ℕ) : ℝ) := by
  classical
  let actC := (activeVerts G S).image (compVerts G S)
  have hC_prop : ∀ C ∈ actC,
      activeVerts G (compEdges G S C) = C ∧ IsConnectedEdgeSet G (compEdges G S C) := by
    intro C hC
    obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hC
    have hmem : ∀ e ∈ S, edgeEnd₁ G e ∈ compVerts G S v₀ ↔ edgeEnd₂ G e ∈ compVerts G S v₀ := by
      intro e he
      have h12 : ReachIn G S (edgeEnd₁ G e) (edgeEnd₂ G e) :=
        Relation.ReflTransGen.single ⟨e, he, isLink_edgeEnd G e⟩
      simp only [mem_compVerts]
      exact ⟨fun h ↦ h.trans h12, fun h ↦ h.trans (reachIn_symm h12)⟩
    have hact : activeVerts G (compEdges G S (compVerts G S v₀)) = compVerts G S v₀ := by
      ext w
      simp only [mem_activeVerts, compEdges, Finset.mem_filter]
      constructor
      · rintro ⟨e, ⟨he, h1⟩, hinc⟩
        rcases hinc.eq_or_eq_of_isLink (isLink_edgeEnd G e) with rfl | rfl
        · exact h1
        · exact (hmem e he).mp h1
      · intro hw
        obtain ⟨e, he, hinc⟩ := mem_activeVerts.mp (compVerts_subset_activeVerts hv₀ hw)
        refine ⟨e, ⟨he, ?_⟩, hinc⟩
        rcases hinc.eq_or_eq_of_isLink (isLink_edgeEnd G e) with rfl | rfl
        · exact hw
        · exact (hmem e he).mpr hw
    have hne : (compEdges G S (compVerts G S v₀)).Nonempty := by
      obtain ⟨e, he, hinc⟩ := mem_activeVerts.mp hv₀
      refine ⟨e, Finset.mem_filter.mpr ⟨he, ?_⟩⟩
      have hv0m : v₀ ∈ compVerts G S v₀ := mem_compVerts.mpr (reachIn_refl G S v₀)
      rcases hinc.eq_or_eq_of_isLink (isLink_edgeEnd G e) with rfl | rfl
      · exact hv0m
      · exact (hmem e he).mpr hv0m
    refine ⟨hact, hne, fun u hu w hw ↦ ?_⟩
    rw [hact] at hu hw
    have hr : ReachIn G S u w := (reachIn_symm (mem_compVerts.mp hu)).trans (mem_compVerts.mp hw)
    have hlift : ∀ a b, ReachIn G S a b → a ∈ compVerts G S v₀ →
        ReachIn G (compEdges G S (compVerts G S v₀)) a b := by
      intro a b hab
      induction hab with
      | refl => intro _; exact reachIn_refl G _ _
      | @tail b c h_ab hstep ih =>
        intro ha
        have hb : b ∈ compVerts G S v₀ := mem_compVerts.mpr ((mem_compVerts.mp ha).trans h_ab)
        obtain ⟨e, he, hl⟩ := hstep
        have heC : e ∈ compEdges G S (compVerts G S v₀) := by
          refine Finset.mem_filter.mpr ⟨he, ?_⟩
          rcases hl.inc_left.eq_or_eq_of_isLink (isLink_edgeEnd G e) with hbe | hbe
          · exact hbe ▸ hb
          · exact (hmem e he).mpr (hbe ▸ hb)
        exact (ih ha).trans (Relation.ReflTransGen.single ⟨e, heC, hl⟩)
    exact hlift u w hr hu
  have hdisjV : (actC : Set (Finset (Fin G.nv))).PairwiseDisjoint id := by
    intro C₁ hC₁ C₂ hC₂ hne
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₁)
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hC₂)
    rw [Function.onFun, Finset.disjoint_left]
    intro w hw₁ hw₂
    exact hne (compVerts_eq_iff.mpr
      ((mem_compVerts.mp hw₁).trans (reachIn_symm (mem_compVerts.mp hw₂))))
  have hsumV : ∑ C ∈ actC, C.card = (activeVerts G S).card := by
    have hbi : actC.biUnion id = activeVerts G S := by
      ext w; simp only [Finset.mem_biUnion, id_eq, actC, Finset.mem_image]
      exact ⟨fun ⟨_, ⟨v, hv, rfl⟩, hw⟩ ↦ compVerts_subset_activeVerts hv hw,
        fun hw ↦ ⟨compVerts G S w, ⟨w, hw, rfl⟩, mem_compVerts.mpr (reachIn_refl G S w)⟩⟩
    calc ∑ C ∈ actC, C.card = (actC.biUnion id).card := (Finset.card_biUnion hdisjV).symm
      _ = (activeVerts G S).card := congrArg Finset.card hbi
  have hsumE : ∑ C ∈ actC, (compEdges G S C).card = S.card := by
    have hdisjE : (actC : Set (Finset (Fin G.nv))).PairwiseDisjoint (compEdges G S) :=
      fun C₁ hC₁ C₂ hC₂ hne ↦ Finset.disjoint_left.mpr fun e he₁ he₂ ↦
        Finset.disjoint_left.mp (hdisjV hC₁ hC₂ hne)
          (Finset.mem_filter.mp he₁).2 (Finset.mem_filter.mp he₂).2
    have hbi : actC.biUnion (compEdges G S) = S := by
      ext e
      simp only [Finset.mem_biUnion, compEdges, Finset.mem_filter, actC, Finset.mem_image]
      refine ⟨fun ⟨_, _, he, _⟩ ↦ he, fun he ↦ ?_⟩
      have h1 : edgeEnd₁ G e ∈ activeVerts G S :=
        mem_activeVerts.mpr ⟨e, he, (isLink_edgeEnd G e).inc_left⟩
      exact ⟨compVerts G S (edgeEnd₁ G e), ⟨edgeEnd₁ G e, h1, rfl⟩, he,
        mem_compVerts.mpr (reachIn_refl G S _)⟩
    calc ∑ C ∈ actC, (compEdges G S C).card = (actC.biUnion (compEdges G S)).card :=
        (Finset.card_biUnion hdisjE).symm
      _ = S.card := congrArg Finset.card hbi
  have hneC : actC.Nonempty := by
    obtain ⟨e, he⟩ := hS
    exact ⟨compVerts G S (edgeEnd₁ G e), Finset.mem_image.mpr
      ⟨edgeEnd₁ G e, mem_activeVerts.mpr ⟨e, he, (isLink_edgeEnd G e).inc_left⟩, rfl⟩⟩
  have hpos : 0 < ∑ C ∈ actC, subgraphDeg d ℓ G (compEdges G S C) :=
    Finset.sum_pos (fun C hC ↦ hdeg _ (hC_prop C hC).2) hneC
  have hsum_eq : ∑ C ∈ actC, subgraphDeg d ℓ G (compEdges G S C) =
      ℓ * (S.card : ℝ) + (d : ℝ) * (((activeVerts G S).card - compCount G S : ℕ) : ℝ) := by
    have h1 : ∑ C ∈ actC, subgraphDeg d ℓ G (compEdges G S C) =
        ∑ C ∈ actC, (ℓ * ((compEdges G S C).card : ℝ) + (d : ℝ) * ((C.card : ℝ) - 1)) := by
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      have hge : 1 ≤ C.card := by
        rw [← (hC_prop C hC).1]
        exact le_trans (by omega) (two_le_card_activeVerts (hC_prop C hC).2.1)
      rw [subgraphDeg_def, (hC_prop C hC).1, Nat.cast_sub hge, Nat.cast_one]
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hEcast : (∑ C ∈ actC, ((compEdges G S C).card : ℝ)) = (S.card : ℝ) := by
      exact_mod_cast hsumE
    have hVcast : (∑ C ∈ actC, (C.card : ℝ)) = ((activeVerts G S).card : ℝ) := by
      exact_mod_cast hsumV
    have hle : compCount G S ≤ (activeVerts G S).card := Finset.card_image_le
    rw [hEcast, hVcast, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcc : actC.card = compCount G S := rfl
    rw [hcc, Nat.cast_sub hle]
  rwa [← hsum_eq]

/-- `HasPosSubgraphDeg` is equivalent to positivity of `subgraphDeg` on all nonempty subgraphs. -/
theorem hasPosSubgraphDeg_iff_forall_nonempty {d : ℕ} {ℓ : ℝ} {G : ConcreteDiagram} :
    HasPosSubgraphDeg d ℓ G ↔ ∀ S : Finset (Fin G.ne), S.Nonempty → 0 < subgraphDeg d ℓ G S := by
  refine ⟨fun hdeg S hS ↦ ?_, fun h S hconn ↦ h S hconn.1⟩
  have hpos := forestSubgraphDeg_pos_of_hasPosSubgraphDeg hdeg hS
  have h1 : 1 ≤ compCount G S := by
    obtain ⟨e, he⟩ := hS
    exact Finset.card_pos.mpr ⟨compVerts G S (edgeEnd₁ G e), Finset.mem_image.mpr
      ⟨edgeEnd₁ G e, mem_activeVerts.mpr ⟨e, he, (isLink_edgeEnd G e).inc_left⟩, rfl⟩⟩
  have hsub : (((activeVerts G S).card - compCount G S : ℕ) : ℝ) ≤
      (((activeVerts G S).card - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le_sub_left h1 _)
  rw [subgraphDeg_def]
  linarith [mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg d)]

/-- On an isomorphism class `Γ`, `HasPosSubgraphDeg` is equivalent to positivity of `subgraphDeg`
on every nonempty edge subset of any concrete representative of `Γ`. -/
theorem FeynmanDiagram.hasPosSubgraphDeg_iff_forall_nonempty
    {d : ℕ} {ℓ : ℝ} {Γ : FeynmanDiagram} :
    Γ.HasPosSubgraphDeg d ℓ ↔
      ∀ G : ConcreteDiagram, G.toFeynmanDiagram = Γ →
        ∀ S : Finset (Fin G.ne), S.Nonempty → 0 < subgraphDeg d ℓ G S := by
  constructor
  · rintro h G rfl S hS
    exact Papers.arxiv_2501_08151.hasPosSubgraphDeg_iff_forall_nonempty.mp
      ((FeynmanDiagram.hasPosSubgraphDeg_mk d ℓ G).mp h) S hS
  · intro h
    rw [← Γ.out_eq, FeynmanDiagram.hasPosSubgraphDeg_mk,
      Papers.arxiv_2501_08151.hasPosSubgraphDeg_iff_forall_nonempty]
    exact h Γ.out Γ.out_eq

end

end Papers.arxiv_2501_08151

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishan Saxena, Bernd Westphal, Martin
   Fränzle, "Abstract Scene Graphs: Formalizing and Monitoring Spatial Properties of Automated
   Driving Functions", arXiv:2511.14430v1, https://arxiv.org/abs/2511.14430, DOI:
   https://doi.org/10.4204/EPTCS.436.3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14430.RuntimeMonitoring
public import Papers.arxiv_2511_14430.Scenarios
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# End-to-End Runtime Monitoring of Euclidean $\mathbb{R}^2$ Spatial Scenarios

This module integrates the Euclidean $\mathbb{R}^2$ automotive spatial property specifications of
`Scenarios` with the Concrete Scene Graph and runtime monitoring procedures (`sgComparison`,
`sgComparisonAt`, and `sgComparisonBacktrackAt`) of `RuntimeMonitoring` in Lean with standard
axioms.

## Main declarations

- `Papers.arxiv_2511_14430.DirectedHeteroGraph.eq_top_of_iso_self`,
  `Papers.arxiv_2511_14430.DirectedHeteroGraph.atMostOneIsoSubgraph_self`,
  `Papers.arxiv_2511_14430.DirectedHeteroGraph.subsingleton_embedding_self`: finite pigeonhole
  self-uniqueness showing `⊤` is the unique self-isomorphic subgraph of any finite directed
  heterogeneous multigraph, yielding `AtMostOneIsoSubgraph G G` and (for rigid `G`)
  `Subsingleton (G.Embedding G)`.
- `Papers.arxiv_2511_14430.p1Step1CSG`, `Papers.arxiv_2511_14430.p1Step2CSG`,
  `Papers.arxiv_2511_14430.p1Step3CSG`, `Papers.arxiv_2511_14430.p1Phase1PredList`,
  `Papers.arxiv_2511_14430.p1Phase2PredList`, `Papers.arxiv_2511_14430.p1Phase3PredList`,
  `Papers.arxiv_2511_14430.sgComparison_p1Step1_eq_true`,
  `Papers.arxiv_2511_14430.sgComparison_p1Step2_eq_true`,
  `Papers.arxiv_2511_14430.sgComparison_p1Step3_eq_true`,
  `Papers.arxiv_2511_14430.sgComparison_p1UnsafeGap_eq_false`,
  `Papers.arxiv_2511_14430.sgComparison_p1UnsafeSpeed_eq_false`: Concrete Scene Graphs and
  end-to-end `sgComparison`, `sgComparisonAt`, and `sgComparisonBacktrackAt` verdicts across all
  three phases of the parallel parking-exit scenario, unsafe gap/speed rejections, and cross-phase
  structural mismatches.
- `Papers.arxiv_2511_14430.p2Step1CSG`, `Papers.arxiv_2511_14430.p2Step2CSG`,
  `Papers.arxiv_2511_14430.p2Step3CSG`, `Papers.arxiv_2511_14430.p2Step4CSG`,
  `Papers.arxiv_2511_14430.p2Step5CSG`, `Papers.arxiv_2511_14430.sgComparison_p2Step1_eq_true`,
  `Papers.arxiv_2511_14430.sgComparison_p2Step5_eq_true`,
  `Papers.arxiv_2511_14430.sgComparison_p2UnsafePhase2Oncoming_eq_false`,
  `Papers.arxiv_2511_14430.sgComparison_p2MovingObstacle_eq_false`: Concrete Scene Graphs and
  end-to-end monitoring verdicts for all five phases of the obstacle-in-lane overtaking maneuver,
  safety threshold violations, and wrong-lane cross-phase rejections.
- `Papers.arxiv_2511_14430.p2ClutteredStep3CSG`,
  `Papers.arxiv_2511_14430.p2Step3ToClutteredEmb`,
  `Papers.arxiv_2511_14430.satisfiesAt_p2ClutteredStep3CSG`,
  `Papers.arxiv_2511_14430.sgComparisonBacktrackAt_p2ClutteredStep3_eq_true`: nine-entity
  cluttered urban traffic scene ($|V(G_A)| = 6 < 9 = |V(G_C)|$) matched via a proper subgraph
  $G'_C \neq \top$ and verified by `sgComparisonBacktrackAt`.
- `Papers.arxiv_2511_14430.AutomotiveNonRigidCounterexample`,
  `Papers.arxiv_2511_14430.AutomotiveNonRigidCounterexample.swapLanesEmb`,
  `Papers.arxiv_2511_14430.AutomotiveNonRigidCounterexample.sgComparisonBacktrackAt_ego_eq_true`:
  genuine Euclidean $\mathbb{R}^2$ two-lane urban-road counterexample over `automotiveOM` and
  `automotiveInterp` demonstrating how lane-swap symmetry during a centerline lane change causes a
  single ego-fixing VF2 witness to return `false` under `AtMostOneIsoSubgraph` while
  `sgComparisonBacktrackAt` returns `true`.

## Source correspondence

- `sections/nhtsa_scenarios.tex` (Section 3, Figure 2(a)) and `sections/rm_asg.tex` (Section 4,
  Algorithm 1): `p1Step1CSG`..`p1Step3CSG`, `p1UnsafeGapCSG`, `p1UnsafeSpeedCSG`,
  `sgComparison_p1Step1_eq_true`..`sgComparison_p1Step3_eq_true`,
  `sgComparison_p1UnsafeGap_eq_false`, `sgComparison_p1UnsafeSpeed_eq_false`.
- `sections/nhtsa_scenarios.tex` (Section 3, Figure 2(b)), `sections/appendix.tex` (Appendix,
  Figures 5(a)–(b)), and `sections/rm_asg.tex` (Section 4, Algorithm 1):
  `p2Step1CSG`..`p2Step5CSG`, `sgComparison_p2Step1_eq_true`..`sgComparison_p2Step5_eq_true`,
  `p2ClutteredStep3CSG`, `AutomotiveNonRigidCounterexample`.
-/

public section

namespace Papers.arxiv_2511_14430

/-! ### 1. Finite Subgraph Self-Uniqueness and Monitoring Verdict Infrastructure -/

namespace DirectedHeteroGraph

private lemma hom_cast_injective {V : Type*} [Quiver V] {u₁ v₁ u₂ v₂ : V}
    (hu : u₁ = u₂) (hv : v₁ = v₂) : Function.Injective (Quiver.Hom.cast hu hv) := by
  subst hu hv; exact Function.injective_id

private lemma card_hom_eq_of_eq {V : Type*} [Quiver V] [∀ u v : V, Fintype (u ⟶ v)]
    {u₁ v₁ u₂ v₂ : V} (hu : u₁ = u₂) (hv : v₁ = v₂) :
    Fintype.card (u₁ ⟶ v₁) = Fintype.card (u₂ ⟶ v₂) := by
  subst hu hv; rfl

/-- In any finite directed heterogeneous multigraph `G`, the top subgraph `⊤` is the unique
subgraph of `G` isomorphic to `G`. -/
theorem eq_top_of_iso_self {OM : ObjectModel} (G : DirectedHeteroGraph OM)
    [Finite G.Node] [∀ u v : G.Node, Finite (u ⟶ v)]
    (S : G.Subgraph) (iso : S.toGraph.Iso G) : S = ⊤ := by
  classical
  let _ : Fintype G.Node := Fintype.ofFinite G.Node
  let _ : ∀ u v : G.Node, Fintype (u ⟶ v) := fun u v ↦ Fintype.ofFinite (u ⟶ v)
  let emb : G.Embedding G := iso.symm.toEmbedding.trans S.embedding
  have hbij_obj : Function.Bijective emb.obj :=
    (Fintype.bijective_iff_injective_and_card emb.obj).mpr ⟨emb.obj_injective, rfl⟩
  let σ : G.Node ≃ G.Node := Equiv.ofBijective emb.obj hbij_obj
  rw [S.eq_rangeSubgraph_of_iso iso]
  have h_verts : emb.rangeSubgraph.verts = (⊤ : G.Subgraph).verts := by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ hbij_obj.2 x⟩
  refine Subgraph.ext h_verts (fun {x y} _ _ e ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩)
  let u : G.Node := σ.symm x
  let v : G.Node := σ.symm y
  have hu : emb.obj u = x := σ.apply_symm_apply x
  have hv : emb.obj v = y := σ.apply_symm_apply y
  have hle : ∀ p ∈ (Finset.univ : Finset (G.Node × G.Node)),
      Fintype.card (p.1 ⟶ p.2) ≤ Fintype.card (σ p.1 ⟶ σ p.2) :=
    fun p _ ↦ Fintype.card_le_of_injective (@emb.map p.1 p.2) emb.map_injective
  have hsum : (∑ p : G.Node × G.Node, Fintype.card (p.1 ⟶ p.2)) =
      ∑ p : G.Node × G.Node, Fintype.card (σ p.1 ⟶ σ p.2) :=
    ((σ.prodCongr σ).sum_comp (fun q : G.Node × G.Node ↦ Fintype.card (q.1 ⟶ q.2))).symm
  have hcard_uv : Fintype.card (u ⟶ v) = Fintype.card (σ u ⟶ σ v) :=
    (Finset.sum_eq_sum_iff_of_le hle).mp hsum (u, v) (Finset.mem_univ _)
  let f : (u ⟶ v) → (x ⟶ y) := fun a ↦ Quiver.Hom.cast hu hv (emb.map a)
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨(hom_cast_injective hu hv).comp emb.map_injective,
        hcard_uv.trans (card_hom_eq_of_eq hu hv)⟩
  obtain ⟨a, ha⟩ := hf_bij.2 e
  exact ⟨u, v, hu, hv, a, ha⟩

/-- Every finite directed heterogeneous multigraph satisfies `AtMostOneIsoSubgraph` with itself. -/
theorem atMostOneIsoSubgraph_self {OM : ObjectModel} (G : DirectedHeteroGraph OM)
    [Finite G.Node] [∀ u v : G.Node, Finite (u ⟶ v)] : G.AtMostOneIsoSubgraph G := by
  intro S₁ S₂ ⟨iso₁⟩ ⟨iso₂⟩
  rw [eq_top_of_iso_self G S₁ iso₁, eq_top_of_iso_self G S₂ iso₂]

/-- Every finite rigid directed heterogeneous multigraph has at most one self-embedding. -/
theorem subsingleton_embedding_self {OM : ObjectModel} (G : DirectedHeteroGraph OM)
    [Finite G.Node] [∀ u v : G.Node, Finite (u ⟶ v)] [Subsingleton (G.Iso G)] :
    Subsingleton (G.Embedding G) :=
  (G.subsingleton_embedding_iff_atMostOneIsoSubgraph G).mpr (atMostOneIsoSubgraph_self G)

end DirectedHeteroGraph

/-- Builds a `Fintype` instance on each edge type `E u v` from a complete list of sigma-bundled
edges. -/
@[expose, instance_reducible]
def mkFintypeEdge {V : Type} [DecidableEq V] {E : V → V → Type}
    [∀ u v, DecidableEq (E u v)]
    (allEdges : List (Σ u' : V, Σ v' : V, E u' v'))
    (hcomplete : ∀ {u v : V} (e : E u v),
      (⟨u, ⟨v, e⟩⟩ : Σ u' : V, Σ v' : V, E u' v') ∈ allEdges)
    (u v : V) : Fintype (E u v) where
  elems := (allEdges.filterMap fun x ↦
    if hu : x.1 = u then
      if hv : x.2.1 = v then some (@Quiver.Hom.cast V ⟨E⟩ x.1 x.2.1 u v hu hv x.2.2) else none
    else none).toFinset
  complete e := by
    refine List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨⟨u, ⟨v, e⟩⟩, hcomplete e, ?_⟩)
    change (if hu : u = u then
      if hv : v = v then some (@Quiver.Hom.cast V ⟨E⟩ u v u v hu hv e) else none
      else none) = some e
    split_ifs with hu hv
    · obtain rfl : hu = rfl := Subsingleton.elim hu rfl
      obtain rfl : hv = rfl := Subsingleton.elim hv rfl
      rfl
    · exact False.elim (hv rfl)
    · exact False.elim (hu rfl)

/-- Builds a constructive `Fintype` on `G_A.Embedding G_C` for `automotiveOM` scene graphs. -/
@[expose, instance_reducible]
def mkFintypeAutoEmbedding (G_A G_C : DirectedHeteroGraph automotiveOM)
    (fnA : Fintype G_A.Node) (dnA : DecidableEq G_A.Node)
    (fnC : Fintype G_C.Node) (dnC : DecidableEq G_C.Node)
    (feA : ∀ u v : G_A.Node, Fintype (@Quiver.Hom G_A.Node G_A.quiver u v))
    (deA : ∀ u v : G_A.Node, DecidableEq (@Quiver.Hom G_A.Node G_A.quiver u v))
    (feC : ∀ x y : G_C.Node, Fintype (@Quiver.Hom G_C.Node G_C.quiver x y))
    (deC : ∀ x y : G_C.Node, DecidableEq (@Quiver.Hom G_C.Node G_C.quiver x y)) :
    Fintype (G_A.Embedding G_C) :=
  @DirectedHeteroGraph.instFintypeEmbedding automotiveOM G_A G_C
    fnA dnA fnC dnC feA deA feC deC
    (inferInstanceAs (DecidableEq AutoClass)) (inferInstanceAs (DecidableEq AutoRel))

private abbrev embObj {OM : ObjectModel} {G₁ G₂ : DirectedHeteroGraph OM}
    (emb : G₁.Embedding G₂) (u : G₁.Node) : G₂.Node :=
  @Prefunctor.obj G₁.Node G₁.quiver G₂.Node G₂.quiver emb.toPrefunctor u

private abbrev embMap {OM : ObjectModel} {G₁ G₂ : DirectedHeteroGraph OM}
    (emb : G₁.Embedding G₂) {u v : G₁.Node} (e : @Quiver.Hom G₁.Node G₁.quiver u v) :
    @Quiver.Hom G₂.Node G₂.quiver (embObj emb u) (embObj emb v) :=
  @Prefunctor.map G₁.Node G₁.quiver G₂.Node G₂.quiver emb.toPrefunctor u v e

private lemma setOf_mem_list2 {α : Type*} (a₁ a₂ : α) :
    {x | x ∈ [a₁, a₂]} = ({a₁, a₂} : Set α) := by ext; simp
private lemma setOf_mem_list3 {α : Type*} (a₁ a₂ a₃ : α) :
    {x | x ∈ [a₁, a₂, a₃]} = ({a₁, a₂, a₃} : Set α) := by ext; simp
private lemma setOf_mem_list5 {α : Type*} (a₁ a₂ a₃ a₄ a₅ : α) :
    {x | x ∈ [a₁, a₂, a₃, a₄, a₅]} = ({a₁, a₂, a₃, a₄, a₅} : Set α) := by ext; simp
private lemma setOf_mem_list6 {α : Type*} (a₁ a₂ a₃ a₄ a₅ a₆ : α) :
    {x | x ∈ [a₁, a₂, a₃, a₄, a₅, a₆]} = ({a₁, a₂, a₃, a₄, a₅, a₆} : Set α) := by ext; simp
private lemma setOf_mem_list9 {α : Type*} (a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ : α) :
    {x | x ∈ [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉]} =
      ({a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉} : Set α) := by ext; simp

private lemma satisfiesPointed_sameGraph {OM : ObjectModel} {interp : OM.Interpretation}
    (asg : AbstractSceneGraph OM)
    (ρ : ∀ u : asg.graph.Node, interp.ObjDom (asg.graph.nodeType u))
    (u : asg.graph.Node) (hsat : asg.SatisfiesAttrs interp ρ) :
    (ConcreteSceneGraph.mk asg.graph ρ).SatisfiesPointed u asg u :=
  ⟨DirectedHeteroGraph.Embedding.refl asg.graph, rfl, hsat⟩

private lemma sgComparison_sameGraph_eq_true {OM : ObjectModel} {interp : OM.Interpretation}
    (asg : AbstractSceneGraph OM)
    (ρ : ∀ u : asg.graph.Node, interp.ObjDom (asg.graph.nodeType u))
    [Subsingleton (asg.graph.Embedding asg.graph)]
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar))
    (hpreds : {φ | φ ∈ predList} = asg.preds)
    (u : asg.graph.Node) (hsat : asg.SatisfiesAttrs interp ρ) :
    sgComparison ⟨asg.graph, ρ⟩ asg predList = true :=
  (sgComparison_eq_true_iff_satisfies_of_subsingleton_embedding ⟨asg.graph, ρ⟩ asg
    predList hpreds).mpr (satisfiesPointed_sameGraph asg ρ u hsat).satisfies

private lemma sgComparisonAt_sameGraph_eq_true {OM : ObjectModel} {interp : OM.Interpretation}
    (asg : AbstractSceneGraph OM)
    (ρ : ∀ u : asg.graph.Node, interp.ObjDom (asg.graph.nodeType u))
    [hSub : Subsingleton (asg.graph.Embedding asg.graph)]
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar))
    (hpreds : {φ | φ ∈ predList} = asg.preds)
    (u : asg.graph.Node) (hsat : asg.SatisfiesAttrs interp ρ) :
    sgComparisonAt ⟨asg.graph, ρ⟩ u asg predList = true :=
  (sgComparisonAt_eq_true_iff_satisfiesAt_of_subsingleton ⟨asg.graph, ρ⟩ u asg
    (fun e₁ e₂ _ _ ↦ hSub.elim e₁ e₂) predList hpreds).mpr
    (satisfiesPointed_sameGraph asg ρ u hsat).satisfiesAt

private lemma not_satisfies_sameGraph_of_not_satisfiesAttrs {OM : ObjectModel}
    {interp : OM.Interpretation} (asg : AbstractSceneGraph OM)
    (ρ : ∀ u : asg.graph.Node, interp.ObjDom (asg.graph.nodeType u))
    [hSub : Subsingleton (asg.graph.Embedding asg.graph)]
    (hnot : ¬ asg.SatisfiesAttrs interp ρ) :
    ¬ (ConcreteSceneGraph.mk asg.graph ρ).Satisfies asg := by
  rw [(ConcreteSceneGraph.mk asg.graph ρ).satisfies_iff_exists_embedding asg]
  rintro ⟨emb, hsat⟩
  obtain rfl : emb = DirectedHeteroGraph.Embedding.refl asg.graph :=
    hSub.elim emb (DirectedHeteroGraph.Embedding.refl asg.graph)
  exact hnot hsat

private lemma sgComparison_sameGraph_eq_false {OM : ObjectModel} {interp : OM.Interpretation}
    (asg : AbstractSceneGraph OM)
    (ρ : ∀ u : asg.graph.Node, interp.ObjDom (asg.graph.nodeType u))
    [Subsingleton (asg.graph.Embedding asg.graph)]
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar))
    (hpreds : {φ | φ ∈ predList} = asg.preds) (hnot : ¬ asg.SatisfiesAttrs interp ρ) :
    sgComparison ⟨asg.graph, ρ⟩ asg predList = false :=
  (sgComparison_eq_false_iff_not_satisfies_of_subsingleton_embedding ⟨asg.graph, ρ⟩ asg
    predList hpreds).mpr (not_satisfies_sameGraph_of_not_satisfiesAttrs asg ρ hnot)

private lemma sgComparisonAt_eq_false_of_not_satisfies {OM : ObjectModel}
    {interp : OM.Interpretation} (csg : ConcreteSceneGraph OM interp) (ego : csg.graph.Node)
    (asg : AbstractSceneGraph OM) (predList : List (OM.lang.MSFormula asg.graph.NodeVar))
    (hpreds : {φ | φ ∈ predList} = asg.preds) (hnot : ¬ csg.Satisfies asg) :
    sgComparisonAt csg ego asg predList = false :=
  Bool.eq_false_iff.mpr fun htrue ↦
    hnot (sgComparisonAt_eq_true_imp_satisfiesAt csg ego asg predList hpreds htrue).satisfies

private lemma sgComparison_eq_false_of_isEmpty_embedding {OM : ObjectModel}
    {interp : OM.Interpretation} (csg : ConcreteSceneGraph OM interp)
    (asg : AbstractSceneGraph OM) (predList : List (OM.lang.MSFormula asg.graph.NodeVar))
    (hpreds : {φ | φ ∈ predList} = asg.preds)
    (hemp : IsEmpty (asg.graph.Embedding csg.graph)) :
    sgComparison csg asg predList = false := by
  have _ : Subsingleton (asg.graph.Embedding csg.graph) := ⟨fun e _ ↦ hemp.elim e⟩
  refine (sgComparison_eq_false_iff_not_satisfies_of_subsingleton_embedding
    csg asg predList hpreds).mpr ?_
  rw [csg.satisfies_iff_exists_embedding asg]
  exact fun ⟨emb, _⟩ ↦ hemp.false emb

/-! ### 2. Parallel Parking-Exit Concrete Scene Graphs and Monitoring Verdicts -/

/-- Finiteness of `P1Phase1Edge u v` for every vertex pair. -/
instance instFintypeP1Phase1Edge (u v : P1Node) : Fintype (P1Phase1Edge u v) :=
  mkFintypeEdge
    [⟨.ego, ⟨.parkingBay, .egoInBay⟩⟩, ⟨.parkingBay, ⟨.drivingLane, .bayNextToLane⟩⟩,
     ⟨.behindVeh, ⟨.drivingLane, .behindInLane⟩⟩]
    (fun e ↦ by cases e <;> simp) u v

/-- Finiteness of `P1ActiveEdge u v` for every vertex pair. -/
instance instFintypeP1ActiveEdge (u v : P1Node) : Fintype (P1ActiveEdge u v) :=
  mkFintypeEdge
    [⟨.parkingBay, ⟨.drivingLane, .bayNextToLane⟩⟩, ⟨.ego, ⟨.drivingLane, .egoInLane⟩⟩,
     ⟨.behindVeh, ⟨.drivingLane, .behindInLane⟩⟩, ⟨.ego, ⟨.behindVeh, .egoInFrontBehind⟩⟩]
    (fun e ↦ by cases e <;> simp) u v

/-- Concrete Scene Graph for parallel parking-exit step 1 (standing still in parking bay). -/
@[expose] noncomputable def p1Step1CSG : ConcreteSceneGraph automotiveOM automotiveInterp :=
  ⟨p1Phase1Graph, p1Step1Attrs⟩

/-- Concrete Scene Graph for parallel parking-exit step 2 (turning safely into driving lane). -/
@[expose] noncomputable def p1Step2CSG : ConcreteSceneGraph automotiveOM automotiveInterp :=
  ⟨p1Phase2Graph, p1Step2Attrs⟩

/-- Concrete Scene Graph for parallel parking-exit step 3 (driving ahead on lane). -/
@[expose] noncomputable def p1Step3CSG : ConcreteSceneGraph automotiveOM automotiveInterp :=
  ⟨p1Phase3Graph, p1Step3Attrs⟩

/-- Three-step sequence of Concrete Scene Graphs along the Euclidean $\mathbb{R}^2$ parking-exit
trajectory. -/
@[expose]
noncomputable def p1TrajectoryCSG : Fin 3 → ConcreteSceneGraph automotiveOM automotiveInterp
  | 0 => p1Step1CSG | 1 => p1Step2CSG | 2 => p1Step3CSG

/-- Unsafe Concrete Scene Graph for parking-exit phase 2 with Euclidean separation
$< 15\;\mathrm{m}$. -/
@[expose] noncomputable def p1UnsafeGapCSG : ConcreteSceneGraph automotiveOM automotiveInterp :=
  ⟨p1Phase2Graph, p1UnsafeGapAttrs⟩

/-- Unsafe Concrete Scene Graph for parking-exit phase 2 exceeding $30\;\mathrm{km}/\mathrm{h}$. -/
@[expose] noncomputable def p1UnsafeSpeedCSG : ConcreteSceneGraph automotiveOM automotiveInterp :=
  ⟨p1Phase2Graph, p1UnsafeSpeedAttrs⟩

/-- Vertex finiteness of `p1Step1CSG`. -/
instance instFintypeP1Step1CSGNode : Fintype p1Step1CSG.graph.Node := instFintypeP1Node
/-- Vertex finiteness of `p1Step2CSG`. -/
instance instFintypeP1Step2CSGNode : Fintype p1Step2CSG.graph.Node := instFintypeP1Node
/-- Vertex finiteness of `p1Step3CSG`. -/
instance instFintypeP1Step3CSGNode : Fintype p1Step3CSG.graph.Node := instFintypeP1Node

/-- Vertex finiteness of `p1TrajectoryCSG k`. -/
instance instFintypeP1TrajectoryCSGNode : ∀ k : Fin 3, Fintype (p1TrajectoryCSG k).graph.Node
  | 0 | 1 | 2 => instFintypeP1Node

/-- Constructive `Fintype` on embeddings of `p1Phase1ASG.graph` into `p1Step1CSG.graph`. -/
instance instFintypeP1Step1Embedding : Fintype (p1Phase1ASG.graph.Embedding p1Step1CSG.graph) :=
  mkFintypeAutoEmbedding p1Phase1Graph p1Phase1Graph
    instFintypeP1Node (inferInstanceAs (DecidableEq P1Node))
    instFintypeP1Node (inferInstanceAs (DecidableEq P1Node))
    instFintypeP1Phase1Edge (fun u v ↦ @instDecidableEqP1Phase1Edge u v)
    instFintypeP1Phase1Edge (fun u v ↦ @instDecidableEqP1Phase1Edge u v)

/-- Constructive `Fintype` on embeddings of `p1Phase2ASG.graph` into `p1Step2CSG.graph`. -/
instance instFintypeP1Step2Embedding : Fintype (p1Phase2ASG.graph.Embedding p1Step2CSG.graph) :=
  mkFintypeAutoEmbedding p1Phase2Graph p1Phase2Graph
    instFintypeP1Node (inferInstanceAs (DecidableEq P1Node))
    instFintypeP1Node (inferInstanceAs (DecidableEq P1Node))
    instFintypeP1ActiveEdge (fun u v ↦ @instDecidableEqP1ActiveEdge u v)
    instFintypeP1ActiveEdge (fun u v ↦ @instDecidableEqP1ActiveEdge u v)

/-- Constructive `Fintype` on embeddings of `p1Phase3ASG.graph` into `p1Step3CSG.graph`. -/
instance instFintypeP1Step3Embedding : Fintype (p1Phase3ASG.graph.Embedding p1Step3CSG.graph) :=
  mkFintypeAutoEmbedding p1Phase3Graph p1Phase3Graph
    instFintypeP1Node (inferInstanceAs (DecidableEq P1Node))
    instFintypeP1Node (inferInstanceAs (DecidableEq P1Node))
    instFintypeP1ActiveEdge (fun u v ↦ @instDecidableEqP1ActiveEdge u v)
    instFintypeP1ActiveEdge (fun u v ↦ @instDecidableEqP1ActiveEdge u v)

/-- Every step `k` of `p1TrajectoryCSG` projects via `toTrafficScene` to `p1Scene k`. -/
theorem p1TrajectoryCSG_toTrafficScene_eq (k : Fin 3) :
    (p1TrajectoryCSG k).toTrafficScene = p1Scene k := by
  fin_cases k <;> rfl

/-- `p1Step1CSG.toTrafficScene` attribute records coincide with `p1Scene 0`. -/
theorem p1Step1CSG_toTrafficScene_attributeRecord (u : P1Node) :
    p1Step1CSG.toTrafficScene.attributeRecord p1Step1CSG.isComplete_toTrafficScene u
      (Part.mem_some (p1NodeType u)) =
      (p1Scene 0).attributeRecord (p1Scene_isComplete 0) u (Part.mem_some (p1NodeType u)) := rfl

/-- `p1Step2CSG.toTrafficScene` attribute records coincide with `p1Scene 1`. -/
theorem p1Step2CSG_toTrafficScene_attributeRecord (u : P1Node) :
    p1Step2CSG.toTrafficScene.attributeRecord p1Step2CSG.isComplete_toTrafficScene u
      (Part.mem_some (p1NodeType u)) =
      (p1Scene 1).attributeRecord (p1Scene_isComplete 1) u (Part.mem_some (p1NodeType u)) := rfl

/-- `p1Step3CSG.toTrafficScene` attribute records coincide with `p1Scene 2`. -/
theorem p1Step3CSG_toTrafficScene_attributeRecord (u : P1Node) :
    p1Step3CSG.toTrafficScene.attributeRecord p1Step3CSG.isComplete_toTrafficScene u
      (Part.mem_some (p1NodeType u)) =
      (p1Scene 2).attributeRecord (p1Scene_isComplete 2) u (Part.mem_some (p1NodeType u)) := rfl

/-- At most one subgraph of `p1Step1CSG.graph` is isomorphic to `p1Phase1ASG.graph`. -/
theorem atMostOneIsoSubgraph_p1Phase1 :
    p1Phase1ASG.graph.AtMostOneIsoSubgraph p1Step1CSG.graph :=
  @DirectedHeteroGraph.atMostOneIsoSubgraph_self automotiveOM p1Phase1Graph
    (Finite.of_fintype P1Node) (fun u v ↦ Finite.of_fintype (P1Phase1Edge u v))

/-- At most one subgraph of `p1Step2CSG.graph` is isomorphic to `p1Phase2ASG.graph`. -/
theorem atMostOneIsoSubgraph_p1Phase2 :
    p1Phase2ASG.graph.AtMostOneIsoSubgraph p1Step2CSG.graph :=
  @DirectedHeteroGraph.atMostOneIsoSubgraph_self automotiveOM p1Phase2Graph
    (Finite.of_fintype P1Node) (fun u v ↦ Finite.of_fintype (P1ActiveEdge u v))

/-- At most one subgraph of `p1Step3CSG.graph` is isomorphic to `p1Phase3ASG.graph`. -/
theorem atMostOneIsoSubgraph_p1Phase3 :
    p1Phase3ASG.graph.AtMostOneIsoSubgraph p1Step3CSG.graph :=
  @DirectedHeteroGraph.atMostOneIsoSubgraph_self automotiveOM p1Phase3Graph
    (Finite.of_fintype P1Node) (fun u v ↦ Finite.of_fintype (P1ActiveEdge u v))

/-- Uniqueness of typed subgraph embeddings of `p1Phase1Graph` into itself. -/
instance instSubsingletonP1Phase1Embedding :
    Subsingleton (p1Phase1Graph.Embedding p1Phase1Graph) :=
  @DirectedHeteroGraph.subsingleton_embedding_self automotiveOM p1Phase1Graph
    (Finite.of_fintype P1Node) (fun u v ↦ Finite.of_fintype (P1Phase1Edge u v))
    instSubsingletonP1Phase1GraphIso

/-- Uniqueness of typed subgraph embeddings of `p1Phase2Graph` (and `p1Phase3Graph`) into itself. -/
instance instSubsingletonP1Phase2Embedding :
    Subsingleton (p1Phase2Graph.Embedding p1Phase2Graph) :=
  @DirectedHeteroGraph.subsingleton_embedding_self automotiveOM p1Phase2Graph
    (Finite.of_fintype P1Node) (fun u v ↦ Finite.of_fintype (P1ActiveEdge u v))
    instSubsingletonP1Phase2GraphIso

/-- Uniqueness of typed subgraph embeddings of `p1Phase3ASG.graph` into `p1Step3CSG.graph`. -/
theorem subsingleton_p1Phase3Embedding :
    Subsingleton (p1Phase3ASG.graph.Embedding p1Step3CSG.graph) :=
  instSubsingletonP1Phase2Embedding

/-- Explicit finite formula list enumerating `p1Phase1ASG.preds`. -/
@[expose] def p1Phase1PredList : List (automotiveOM.lang.MSFormula p1Phase1ASG.graph.NodeVar) :=
  [ p1Phase1Graph.unaryAttrEqFormula .ego AutoFuncSym.getVehVel AutoFuncSym.zeroVel,
    p1Phase1Graph.binaryObjFormula .ego .parkingBay AutoPredSym.vehInSpot ]

/-- Explicit finite formula list enumerating `p1Phase2ASG.preds`. -/
@[expose] def p1Phase2PredList : List (automotiveOM.lang.MSFormula p1Phase2ASG.graph.NodeVar) :=
  [ p1Phase2Graph.unaryAttrRelFormula .ego AutoFuncSym.getVehVel AutoPredSym.drivingAheadVel,
    p1Phase2Graph.unaryAttrRelFormula .behindVeh
      AutoFuncSym.getVehVel AutoPredSym.nonnegWithinLimitVel,
    p1Phase2Graph.binaryFuncRelFormula .ego .behindVeh
      AutoFuncSym.distVehVeh AutoFuncSym.dist15 AutoPredSym.distGe ]

/-- Explicit finite formula list enumerating `p1Phase3ASG.preds`. -/
@[expose] def p1Phase3PredList : List (automotiveOM.lang.MSFormula p1Phase3ASG.graph.NodeVar) :=
  [ p1Phase3Graph.binaryObjFormula .ego .drivingLane AutoPredSym.vehInLane,
    p1Phase3Graph.unaryAttrRelFormula .ego AutoFuncSym.getVehVel AutoPredSym.drivingAheadVel ]

/-- `p1Phase1PredList` enumerates `p1Phase1ASG.preds`. -/
theorem setOf_mem_p1Phase1PredList : {φ | φ ∈ p1Phase1PredList} = p1Phase1ASG.preds :=
  setOf_mem_list2 _ _

/-- `p1Phase2PredList` enumerates `p1Phase2ASG.preds`. -/
theorem setOf_mem_p1Phase2PredList : {φ | φ ∈ p1Phase2PredList} = p1Phase2ASG.preds :=
  setOf_mem_list3 _ _ _

/-- `p1Phase3PredList` enumerates `p1Phase3ASG.preds`. -/
theorem setOf_mem_p1Phase3PredList : {φ | φ ∈ p1Phase3PredList} = p1Phase3ASG.preds :=
  setOf_mem_list2 _ _

/-- Ego-anchored satisfaction of `p1Phase1ASG` by `p1Step1CSG`. -/
theorem satisfiesAt_p1Step1CSG : p1Step1CSG.SatisfiesAt P1Node.ego p1Phase1ASG :=
  (satisfiesPointed_sameGraph p1Phase1ASG p1Step1Attrs .ego satisfies_p1Phase1_step1).satisfiesAt

/-- Ego-anchored satisfaction of `p1Phase2ASG` by `p1Step2CSG`. -/
theorem satisfiesAt_p1Step2CSG : p1Step2CSG.SatisfiesAt P1Node.ego p1Phase2ASG :=
  (satisfiesPointed_sameGraph p1Phase2ASG p1Step2Attrs .ego satisfies_p1Phase2_step2).satisfiesAt

/-- Ego-anchored satisfaction of `p1Phase3ASG` by `p1Step3CSG`. -/
theorem satisfiesAt_p1Step3CSG : p1Step3CSG.SatisfiesAt P1Node.ego p1Phase3ASG :=
  (satisfiesPointed_sameGraph p1Phase3ASG p1Step3Attrs .ego satisfies_p1Phase3_step3).satisfiesAt

/-- End-to-end `sgComparison` verdict `true` for parking-exit step 1. -/
theorem sgComparison_p1Step1_eq_true :
    sgComparison p1Step1CSG p1Phase1ASG p1Phase1PredList = true :=
  sgComparison_sameGraph_eq_true p1Phase1ASG p1Step1Attrs p1Phase1PredList
    setOf_mem_p1Phase1PredList .ego satisfies_p1Phase1_step1

/-- End-to-end `sgComparison` verdict `true` for parking-exit step 2. -/
theorem sgComparison_p1Step2_eq_true :
    sgComparison p1Step2CSG p1Phase2ASG p1Phase2PredList = true :=
  sgComparison_sameGraph_eq_true p1Phase2ASG p1Step2Attrs p1Phase2PredList
    setOf_mem_p1Phase2PredList .ego satisfies_p1Phase2_step2

/-- End-to-end `sgComparison` verdict `true` for parking-exit step 3. -/
theorem sgComparison_p1Step3_eq_true :
    sgComparison p1Step3CSG p1Phase3ASG p1Phase3PredList = true :=
  sgComparison_sameGraph_eq_true p1Phase3ASG p1Step3Attrs p1Phase3PredList
    setOf_mem_p1Phase3PredList .ego satisfies_p1Phase3_step3

/-- End-to-end ego-anchored `sgComparisonAt` verdict `true` for parking-exit step 1. -/
theorem sgComparisonAt_p1Step1_eq_true :
    sgComparisonAt p1Step1CSG P1Node.ego p1Phase1ASG p1Phase1PredList = true :=
  sgComparisonAt_sameGraph_eq_true p1Phase1ASG p1Step1Attrs p1Phase1PredList
    setOf_mem_p1Phase1PredList .ego satisfies_p1Phase1_step1

/-- End-to-end ego-anchored `sgComparisonAt` verdict `true` for parking-exit step 2. -/
theorem sgComparisonAt_p1Step2_eq_true :
    sgComparisonAt p1Step2CSG P1Node.ego p1Phase2ASG p1Phase2PredList = true :=
  sgComparisonAt_sameGraph_eq_true p1Phase2ASG p1Step2Attrs p1Phase2PredList
    setOf_mem_p1Phase2PredList .ego satisfies_p1Phase2_step2

/-- End-to-end ego-anchored `sgComparisonAt` verdict `true` for parking-exit step 3. -/
theorem sgComparisonAt_p1Step3_eq_true :
    sgComparisonAt p1Step3CSG P1Node.ego p1Phase3ASG p1Phase3PredList = true :=
  sgComparisonAt_sameGraph_eq_true p1Phase3ASG p1Step3Attrs p1Phase3PredList
    setOf_mem_p1Phase3PredList .ego satisfies_p1Phase3_step3

/-- Backtracking monitor verdict `true` for parking-exit step 1. -/
theorem sgComparisonBacktrackAt_p1Step1_eq_true :
    sgComparisonBacktrackAt p1Step1CSG P1Node.ego p1Phase1ASG p1Phase1PredList = true :=
  (sgComparisonBacktrackAt_eq_true_iff_satisfiesAt p1Step1CSG P1Node.ego p1Phase1ASG
    p1Phase1PredList setOf_mem_p1Phase1PredList).mpr satisfiesAt_p1Step1CSG

/-- Backtracking monitor verdict `true` for parking-exit step 2. -/
theorem sgComparisonBacktrackAt_p1Step2_eq_true :
    sgComparisonBacktrackAt p1Step2CSG P1Node.ego p1Phase2ASG p1Phase2PredList = true :=
  (sgComparisonBacktrackAt_eq_true_iff_satisfiesAt p1Step2CSG P1Node.ego p1Phase2ASG
    p1Phase2PredList setOf_mem_p1Phase2PredList).mpr satisfiesAt_p1Step2CSG

/-- Backtracking monitor verdict `true` for parking-exit step 3. -/
theorem sgComparisonBacktrackAt_p1Step3_eq_true :
    sgComparisonBacktrackAt p1Step3CSG P1Node.ego p1Phase3ASG p1Phase3PredList = true :=
  (sgComparisonBacktrackAt_eq_true_iff_satisfiesAt p1Step3CSG P1Node.ego p1Phase3ASG
    p1Phase3PredList setOf_mem_p1Phase3PredList).mpr satisfiesAt_p1Step3CSG

/-- `sgComparison` rejects `p1UnsafeGapCSG` when Euclidean separation is below $15\;\mathrm{m}$. -/
theorem sgComparison_p1UnsafeGap_eq_false :
    sgComparison p1UnsafeGapCSG p1Phase2ASG p1Phase2PredList = false :=
  sgComparison_sameGraph_eq_false p1Phase2ASG p1UnsafeGapAttrs p1Phase2PredList
    setOf_mem_p1Phase2PredList not_satisfies_p1Phase2_unsafeGap

/-- Ego-anchored `sgComparisonAt` rejects `p1UnsafeGapCSG`. -/
theorem sgComparisonAt_p1UnsafeGap_eq_false :
    sgComparisonAt p1UnsafeGapCSG P1Node.ego p1Phase2ASG p1Phase2PredList = false :=
  sgComparisonAt_eq_false_of_not_satisfies p1UnsafeGapCSG P1Node.ego p1Phase2ASG p1Phase2PredList
    setOf_mem_p1Phase2PredList
    (not_satisfies_sameGraph_of_not_satisfiesAttrs p1Phase2ASG p1UnsafeGapAttrs
      not_satisfies_p1Phase2_unsafeGap)

/-- `sgComparison` rejects `p1UnsafeSpeedCSG` when ego speed exceeds
$30\;\mathrm{km}/\mathrm{h}$. -/
theorem sgComparison_p1UnsafeSpeed_eq_false :
    sgComparison p1UnsafeSpeedCSG p1Phase2ASG p1Phase2PredList = false :=
  sgComparison_sameGraph_eq_false p1Phase2ASG p1UnsafeSpeedAttrs p1Phase2PredList
    setOf_mem_p1Phase2PredList not_satisfies_p1Phase2_unsafeSpeed

/-- Ego-anchored `sgComparisonAt` rejects `p1UnsafeSpeedCSG`. -/
theorem sgComparisonAt_p1UnsafeSpeed_eq_false :
    sgComparisonAt p1UnsafeSpeedCSG P1Node.ego p1Phase2ASG p1Phase2PredList = false :=
  sgComparisonAt_eq_false_of_not_satisfies p1UnsafeSpeedCSG P1Node.ego p1Phase2ASG p1Phase2PredList
    setOf_mem_p1Phase2PredList
    (not_satisfies_sameGraph_of_not_satisfiesAttrs p1Phase2ASG p1UnsafeSpeedAttrs
      not_satisfies_p1Phase2_unsafeSpeed)

private lemma no_p1Phase1_inFrontOf {x y : P1Node} (e : P1Phase1Edge x y)
    (hr : p1Phase1Graph.edgeType e = .inFrontOf) : False := by
  cases e <;> cases hr

/-- No typed subgraph embedding exists from `p1Phase2Graph` into `p1Phase1Graph`. -/
theorem isEmpty_p1Phase2_to_p1Phase1_embedding :
    IsEmpty (p1Phase2Graph.Embedding p1Phase1Graph) :=
  ⟨fun emb ↦ no_p1Phase1_inFrontOf (embMap emb P1ActiveEdge.egoInFrontBehind)
    (emb.edgeType_map P1ActiveEdge.egoInFrontBehind)⟩

private lemma no_p1Active_to_parkingBay {x : P1Node} (e : P1ActiveEdge x .parkingBay) : False := by
  cases x <;> cases e

/-- No typed subgraph embedding exists from `p1Phase1Graph` into `p1Phase2Graph`. -/
theorem isEmpty_p1Phase1_to_p1Phase2_embedding :
    IsEmpty (p1Phase1Graph.Embedding p1Phase2Graph) := by
  refine ⟨fun emb ↦ ?_⟩
  have hbay : embObj emb .parkingBay = .parkingBay := by
    have ht : p1NodeType (embObj emb .parkingBay) = .parkingSpot := emb.nodeType_map .parkingBay
    revert ht; cases embObj emb .parkingBay <;> intro ht <;> first | rfl | nomatch ht
  exact no_p1Active_to_parkingBay (hbay ▸ embMap emb P1Phase1Edge.egoInBay)

/-- Cross-phase structural mismatch: `sgComparison` returns `false` on `p1Step1CSG` against
`p1Phase2ASG` because no isomorphic subgraph exists. -/
theorem sgComparison_p1Step1_p1Phase2_eq_false :
    sgComparison p1Step1CSG p1Phase2ASG p1Phase2PredList = false :=
  sgComparison_eq_false_of_isEmpty_embedding p1Step1CSG p1Phase2ASG p1Phase2PredList
    setOf_mem_p1Phase2PredList isEmpty_p1Phase2_to_p1Phase1_embedding

/-- Cross-phase structural mismatch: `sgComparison` returns `false` on `p1Step1CSG` against
`p1Phase3ASG` because no isomorphic subgraph exists. -/
theorem sgComparison_p1Step1_p1Phase3_eq_false :
    sgComparison p1Step1CSG p1Phase3ASG p1Phase3PredList = false :=
  sgComparison_eq_false_of_isEmpty_embedding p1Step1CSG p1Phase3ASG p1Phase3PredList
    setOf_mem_p1Phase3PredList isEmpty_p1Phase2_to_p1Phase1_embedding

/-- Cross-phase structural mismatch: `sgComparison` returns `false` on `p1Step2CSG` against
`p1Phase1ASG` because `ego` has left `parkingBay`. -/
theorem sgComparison_p1Step2_p1Phase1_eq_false :
    sgComparison p1Step2CSG p1Phase1ASG p1Phase1PredList = false :=
  sgComparison_eq_false_of_isEmpty_embedding p1Step2CSG p1Phase1ASG p1Phase1PredList
    setOf_mem_p1Phase1PredList isEmpty_p1Phase1_to_p1Phase2_embedding

/-- Cross-phase structural mismatch: `sgComparison` returns `false` on `p1Step3CSG` against
`p1Phase1ASG` because `ego` is driving on `drivingLane` rather than parked in `parkingBay`. -/
theorem sgComparison_p1Step3_p1Phase1_eq_false :
    sgComparison p1Step3CSG p1Phase1ASG p1Phase1PredList = false :=
  sgComparison_eq_false_of_isEmpty_embedding p1Step3CSG p1Phase1ASG p1Phase1PredList
    setOf_mem_p1Phase1PredList isEmpty_p1Phase1_to_p1Phase2_embedding

/-! ### 3. Obstacle-in-Lane Concrete Scene Graphs and Five-Phase Monitoring Verdicts -/

private lemma p2Phase3Edge_subsingleton {u v : P2Node} (a b : P2Phase3Edge u v) : a = b := by
  cases a <;> cases b <;> rfl

/-- Finiteness of `P2Phase1Edge u v` for every vertex pair. -/
instance instFintypeP2Phase1Edge (u v : P2Node) : Fintype (P2Phase1Edge u v) :=
  mkFintypeEdge
    [⟨.origLane, ⟨.road, .origPartRoad⟩⟩, ⟨.oppLane, ⟨.road, .oppPartRoad⟩⟩,
     ⟨.ego, ⟨.origLane, .egoInOrig⟩⟩, ⟨.obstacle, ⟨.origLane, .obsInOrig⟩⟩,
     ⟨.oncoming, ⟨.oppLane, .oncInOpp⟩⟩, ⟨.obstacle, ⟨.ego, .obsInFrontEgo⟩⟩]
    (fun e ↦ by cases e <;> simp) u v

/-- Finiteness of `P2Phase2Edge u v` for every vertex pair. -/
instance instFintypeP2Phase2Edge (u v : P2Node) : Fintype (P2Phase2Edge u v) :=
  mkFintypeEdge
    [⟨.origLane, ⟨.road, .origPartRoad⟩⟩, ⟨.oppLane, ⟨.road, .oppPartRoad⟩⟩,
     ⟨.ego, ⟨.origLane, .egoInOrig⟩⟩, ⟨.ego, ⟨.oppLane, .egoInOpp⟩⟩,
     ⟨.obstacle, ⟨.origLane, .obsInOrig⟩⟩, ⟨.oncoming, ⟨.oppLane, .oncInOpp⟩⟩,
     ⟨.oncoming, ⟨.ego, .oncInFrontEgo⟩⟩]
    (fun e ↦ by cases e <;> simp) u v

/-- Finiteness of `P2Phase3Edge u v` for every vertex pair. -/
instance instFintypeP2Phase3Edge (u v : P2Node) : Fintype (P2Phase3Edge u v) :=
  mkFintypeEdge
    [⟨.origLane, ⟨.road, .origPartRoad⟩⟩, ⟨.oppLane, ⟨.road, .oppPartRoad⟩⟩,
     ⟨.ego, ⟨.oppLane, .egoInOpp⟩⟩, ⟨.obstacle, ⟨.origLane, .obsInOrig⟩⟩,
     ⟨.oncoming, ⟨.oppLane, .oncInOpp⟩⟩, ⟨.oncoming, ⟨.ego, .oncInFrontEgo⟩⟩]
    (fun e ↦ by cases e <;> simp) u v

/-- Finiteness of `P2Phase4Edge u v` for every vertex pair. -/
instance instFintypeP2Phase4Edge (u v : P2Node) : Fintype (P2Phase4Edge u v) :=
  mkFintypeEdge
    [⟨.origLane, ⟨.road, .origPartRoad⟩⟩, ⟨.oppLane, ⟨.road, .oppPartRoad⟩⟩,
     ⟨.ego, ⟨.oppLane, .egoInOpp⟩⟩, ⟨.ego, ⟨.origLane, .egoInOrig⟩⟩,
     ⟨.obstacle, ⟨.origLane, .obsInOrig⟩⟩, ⟨.oncoming, ⟨.oppLane, .oncInOpp⟩⟩,
     ⟨.ego, ⟨.obstacle, .egoInFrontObs⟩⟩, ⟨.oncoming, ⟨.ego, .oncInFrontEgo⟩⟩]
    (fun e ↦ by cases e <;> simp) u v

/-- Finiteness of `P2Phase5Edge u v` for every vertex pair. -/
instance instFintypeP2Phase5Edge (u v : P2Node) : Fintype (P2Phase5Edge u v) :=
  mkFintypeEdge
    [⟨.origLane, ⟨.road, .origPartRoad⟩⟩, ⟨.oppLane, ⟨.road, .oppPartRoad⟩⟩,
     ⟨.ego, ⟨.origLane, .egoInOrig⟩⟩, ⟨.obstacle, ⟨.origLane, .obsInOrig⟩⟩,
     ⟨.oncoming, ⟨.oppLane, .oncInOpp⟩⟩, ⟨.ego, ⟨.obstacle, .egoInFrontObs⟩⟩]
    (fun e ↦ by cases e <;> simp) u v

/-- Concrete Scene Graph for obstacle-avoidance step 1 (approaching obstacle on `origLane`). -/
@[expose] noncomputable def p2Step1CSG : ConcreteSceneGraph automotiveOM automotiveInterp :=
  ⟨p2Phase1Graph, p2Step1Attrs⟩
/-- Concrete Scene Graph for obstacle-avoidance step 2 (lane-change into `oppLane`). -/
@[expose] noncomputable def p2Step2CSG : ConcreteSceneGraph automotiveOM automotiveInterp :=
  ⟨p2Phase2Graph, p2Step2Attrs⟩
/-- Concrete Scene Graph for obstacle-avoidance step 3 (passing obstacle on `oppLane`). -/
@[expose] noncomputable def p2Step3CSG : ConcreteSceneGraph automotiveOM automotiveInterp :=
  ⟨p2Phase3Graph, p2Step3Attrs⟩
/-- Concrete Scene Graph for obstacle-avoidance step 4 (returning from `oppLane` to `origLane`). -/
@[expose] noncomputable def p2Step4CSG : ConcreteSceneGraph automotiveOM automotiveInterp :=
  ⟨p2Phase4Graph, p2Step4Attrs⟩
/-- Concrete Scene Graph for obstacle-avoidance step 5 (continuing ahead on `origLane`). -/
@[expose] noncomputable def p2Step5CSG : ConcreteSceneGraph automotiveOM automotiveInterp :=
  ⟨p2Phase5Graph, p2Step5Attrs⟩

/-- Five-step sequence of Concrete Scene Graphs along the Euclidean $\mathbb{R}^2$ obstacle-in-lane
overtaking maneuver. -/
@[expose]
noncomputable def p2ManeuverCSG : Fin 5 → ConcreteSceneGraph automotiveOM automotiveInterp
  | 0 => p2Step1CSG | 1 => p2Step2CSG | 2 => p2Step3CSG | 3 => p2Step4CSG | 4 => p2Step5CSG

/-- Vertex finiteness of `p2Step1CSG`. -/
instance instFintypeP2Step1CSGNode : Fintype p2Step1CSG.graph.Node := instFintypeP2Node
/-- Vertex finiteness of `p2Step2CSG`. -/
instance instFintypeP2Step2CSGNode : Fintype p2Step2CSG.graph.Node := instFintypeP2Node
/-- Vertex finiteness of `p2Step3CSG`. -/
instance instFintypeP2Step3CSGNode : Fintype p2Step3CSG.graph.Node := instFintypeP2Node
/-- Vertex finiteness of `p2Step4CSG`. -/
instance instFintypeP2Step4CSGNode : Fintype p2Step4CSG.graph.Node := instFintypeP2Node
/-- Vertex finiteness of `p2Step5CSG`. -/
instance instFintypeP2Step5CSGNode : Fintype p2Step5CSG.graph.Node := instFintypeP2Node
/-- Vertex finiteness of `p2ManeuverCSG k`. -/
instance instFintypeP2ManeuverCSGNode : ∀ k : Fin 5, Fintype (p2ManeuverCSG k).graph.Node
  | 0 | 1 | 2 | 3 | 4 => instFintypeP2Node

/-- Every snapshot `k` of `p2ManeuverCSG` projects via `toTrafficScene` to `p2Scene k`. -/
theorem p2ManeuverCSG_toTrafficScene_eq (k : Fin 5) :
    (p2ManeuverCSG k).toTrafficScene = p2Scene k := by
  fin_cases k <;> rfl

/-- Unsafe phase-2 Concrete Scene Graph with oncoming Euclidean distance $< 30\;\mathrm{m}$. -/
@[expose]
noncomputable def p2UnsafePhase2OncomingCSG : ConcreteSceneGraph automotiveOM automotiveInterp :=
  ⟨p2Phase2Graph, p2UnsafePhase2OncomingAttrs⟩
/-- Unsafe phase-3 Concrete Scene Graph with oncoming Euclidean distance $< 30\;\mathrm{m}$. -/
@[expose]
noncomputable def p2UnsafePhase3OncomingCSG : ConcreteSceneGraph automotiveOM automotiveInterp :=
  ⟨p2Phase3Graph, p2UnsafePhase3OncomingAttrs⟩
/-- Unsafe phase-3 Concrete Scene Graph with lateral obstacle clearance $< 2\;\mathrm{m}$. -/
@[expose]
noncomputable def p2UnsafePhase3LateralCSG : ConcreteSceneGraph automotiveOM automotiveInterp :=
  ⟨p2Phase3Graph, p2UnsafePhase3LateralAttrs⟩
/-- Unsafe phase-4 Concrete Scene Graph with oncoming Euclidean distance $< 20\;\mathrm{m}$. -/
@[expose]
noncomputable def p2UnsafePhase4OncomingCSG : ConcreteSceneGraph automotiveOM automotiveInterp :=
  ⟨p2Phase4Graph, p2UnsafePhase4OncomingAttrs⟩
/-- Unsafe phase-3 Concrete Scene Graph where the obstacle has nonzero velocity. -/
@[expose]
noncomputable def p2MovingObstacleCSG : ConcreteSceneGraph automotiveOM automotiveInterp :=
  ⟨p2Phase3Graph, p2MovingObstacleAttrs⟩

/-- At most one subgraph of `p2Step1CSG.graph` is isomorphic to `p2Phase1ASG.graph`. -/
theorem atMostOneIsoSubgraph_p2Phase1 :
    p2Phase1ASG.graph.AtMostOneIsoSubgraph p2Step1CSG.graph :=
  @DirectedHeteroGraph.atMostOneIsoSubgraph_self automotiveOM p2Phase1Graph
    (Finite.of_fintype P2Node) (fun u v ↦ Finite.of_fintype (P2Phase1Edge u v))

/-- At most one subgraph of `p2Step2CSG.graph` is isomorphic to `p2Phase2ASG.graph`. -/
theorem atMostOneIsoSubgraph_p2Phase2 :
    p2Phase2ASG.graph.AtMostOneIsoSubgraph p2Step2CSG.graph :=
  @DirectedHeteroGraph.atMostOneIsoSubgraph_self automotiveOM p2Phase2Graph
    (Finite.of_fintype P2Node) (fun u v ↦ Finite.of_fintype (P2Phase2Edge u v))

/-- At most one subgraph of `p2Step3CSG.graph` is isomorphic to `p2Phase3ASG.graph`. -/
theorem atMostOneIsoSubgraph_p2Phase3 :
    p2Phase3ASG.graph.AtMostOneIsoSubgraph p2Step3CSG.graph :=
  @DirectedHeteroGraph.atMostOneIsoSubgraph_self automotiveOM p2Phase3Graph
    (Finite.of_fintype P2Node) (fun u v ↦ Finite.of_fintype (P2Phase3Edge u v))

/-- At most one subgraph of `p2Step4CSG.graph` is isomorphic to `p2Phase4ASG.graph`. -/
theorem atMostOneIsoSubgraph_p2Phase4 :
    p2Phase4ASG.graph.AtMostOneIsoSubgraph p2Step4CSG.graph :=
  @DirectedHeteroGraph.atMostOneIsoSubgraph_self automotiveOM p2Phase4Graph
    (Finite.of_fintype P2Node) (fun u v ↦ Finite.of_fintype (P2Phase4Edge u v))

/-- At most one subgraph of `p2Step5CSG.graph` is isomorphic to `p2Phase5ASG.graph`. -/
theorem atMostOneIsoSubgraph_p2Phase5 :
    p2Phase5ASG.graph.AtMostOneIsoSubgraph p2Step5CSG.graph :=
  @DirectedHeteroGraph.atMostOneIsoSubgraph_self automotiveOM p2Phase5Graph
    (Finite.of_fintype P2Node) (fun u v ↦ Finite.of_fintype (P2Phase5Edge u v))

/-- Uniqueness of typed subgraph embeddings of `p2Phase1Graph` into itself. -/
instance instSubsingletonP2Phase1Embedding :
    Subsingleton (p2Phase1Graph.Embedding p2Phase1Graph) :=
  @DirectedHeteroGraph.subsingleton_embedding_self automotiveOM p2Phase1Graph
    (Finite.of_fintype P2Node) (fun u v ↦ Finite.of_fintype (P2Phase1Edge u v))
    instSubsingletonP2Phase1GraphIso

/-- Uniqueness of typed subgraph embeddings of `p2Phase2Graph` into itself. -/
instance instSubsingletonP2Phase2Embedding :
    Subsingleton (p2Phase2Graph.Embedding p2Phase2Graph) :=
  @DirectedHeteroGraph.subsingleton_embedding_self automotiveOM p2Phase2Graph
    (Finite.of_fintype P2Node) (fun u v ↦ Finite.of_fintype (P2Phase2Edge u v))
    instSubsingletonP2Phase2GraphIso

/-- Uniqueness of typed subgraph embeddings of `p2Phase3Graph` into itself. -/
instance instSubsingletonP2Phase3Embedding :
    Subsingleton (p2Phase3Graph.Embedding p2Phase3Graph) :=
  @DirectedHeteroGraph.subsingleton_embedding_self automotiveOM p2Phase3Graph
    (Finite.of_fintype P2Node) (fun u v ↦ Finite.of_fintype (P2Phase3Edge u v))
    instSubsingletonP2Phase3GraphIso

/-- Uniqueness of typed subgraph embeddings of `p2Phase4Graph` into itself. -/
instance instSubsingletonP2Phase4Embedding :
    Subsingleton (p2Phase4Graph.Embedding p2Phase4Graph) :=
  @DirectedHeteroGraph.subsingleton_embedding_self automotiveOM p2Phase4Graph
    (Finite.of_fintype P2Node) (fun u v ↦ Finite.of_fintype (P2Phase4Edge u v))
    instSubsingletonP2Phase4GraphIso

/-- Uniqueness of typed subgraph embeddings of `p2Phase5Graph` into itself. -/
instance instSubsingletonP2Phase5Embedding :
    Subsingleton (p2Phase5Graph.Embedding p2Phase5Graph) :=
  @DirectedHeteroGraph.subsingleton_embedding_self automotiveOM p2Phase5Graph
    (Finite.of_fintype P2Node) (fun u v ↦ Finite.of_fintype (P2Phase5Edge u v))
    instSubsingletonP2Phase5GraphIso

/-- Explicit finite formula list enumerating `p2Phase1ASG.preds`. -/
@[expose] def p2Phase1PredList : List (automotiveOM.lang.MSFormula p2Phase1ASG.graph.NodeVar) :=
  [ p2Phase1Graph.unaryAttrEqFormula .obstacle AutoFuncSym.getObsVel AutoFuncSym.zeroVel,
    p2Phase1Graph.unaryAttrRelFormula .ego AutoFuncSym.getVehVel AutoPredSym.drivingAheadVel,
    p2Phase1Graph.unaryAttrRelFormula .oncoming AutoFuncSym.getVehVel AutoPredSym.oncomingVel,
    p2Phase1Graph.binaryFuncRelFormula .ego .obstacle
      AutoFuncSym.distVehObs AutoFuncSym.dist5 AutoPredSym.distGe,
    p2Phase1Graph.binaryObjFormula .ego .origLane AutoPredSym.vehInLane,
    p2Phase1Graph.binaryObjFormula .obstacle .origLane AutoPredSym.obsInLane,
    p2Phase1Graph.binaryObjFormula .oncoming .oppLane AutoPredSym.vehInLane,
    p2Phase1Graph.binaryObjFormula .origLane .road AutoPredSym.laneSubRoad,
    p2Phase1Graph.binaryObjFormula .oppLane .road AutoPredSym.laneSubRoad ]

/-- Explicit finite formula list enumerating `p2Phase2ASG.preds`. -/
@[expose] def p2Phase2PredList : List (automotiveOM.lang.MSFormula p2Phase2ASG.graph.NodeVar) :=
  [ p2Phase2Graph.unaryAttrEqFormula .obstacle AutoFuncSym.getObsVel AutoFuncSym.zeroVel,
    p2Phase2Graph.unaryAttrRelFormula .ego AutoFuncSym.getVehVel AutoPredSym.drivingAheadVel,
    p2Phase2Graph.unaryAttrRelFormula .oncoming AutoFuncSym.getVehVel AutoPredSym.oncomingVel,
    p2Phase2Graph.binaryFuncRelFormula .ego .oncoming
      AutoFuncSym.distVehVeh AutoFuncSym.dist30 AutoPredSym.distGe,
    p2Phase2Graph.binaryFuncRelFormula .ego .obstacle
      AutoFuncSym.distVehObs AutoFuncSym.dist5 AutoPredSym.distGe ]

/-- Explicit finite formula list enumerating `p2Phase3ASG.preds`. -/
@[expose] def p2Phase3PredList : List (automotiveOM.lang.MSFormula p2Phase3ASG.graph.NodeVar) :=
  [ p2Phase3Graph.unaryAttrEqFormula .obstacle AutoFuncSym.getObsVel AutoFuncSym.zeroVel,
    p2Phase3Graph.unaryAttrRelFormula .ego AutoFuncSym.getVehVel AutoPredSym.drivingAheadVel,
    p2Phase3Graph.unaryAttrRelFormula .oncoming AutoFuncSym.getVehVel AutoPredSym.oncomingVel,
    p2Phase3Graph.binaryFuncRelFormula .ego .oncoming
      AutoFuncSym.distVehVeh AutoFuncSym.dist30 AutoPredSym.distGe,
    p2Phase3Graph.binaryFuncRelFormula .ego .obstacle
      AutoFuncSym.distVehObs AutoFuncSym.dist2 AutoPredSym.distGe,
    p2Phase3Graph.binaryObjFormula .ego .oppLane AutoPredSym.vehInLane ]

/-- Explicit finite formula list enumerating `p2Phase4ASG.preds`. -/
@[expose] def p2Phase4PredList : List (automotiveOM.lang.MSFormula p2Phase4ASG.graph.NodeVar) :=
  [ p2Phase4Graph.unaryAttrEqFormula .obstacle AutoFuncSym.getObsVel AutoFuncSym.zeroVel,
    p2Phase4Graph.unaryAttrRelFormula .ego AutoFuncSym.getVehVel AutoPredSym.drivingAheadVel,
    p2Phase4Graph.unaryAttrRelFormula .oncoming AutoFuncSym.getVehVel AutoPredSym.oncomingVel,
    p2Phase4Graph.binaryFuncRelFormula .ego .obstacle
      AutoFuncSym.distVehObs AutoFuncSym.dist5 AutoPredSym.distGe,
    p2Phase4Graph.binaryFuncRelFormula .ego .oncoming
      AutoFuncSym.distVehVeh AutoFuncSym.dist20 AutoPredSym.distGe ]

/-- Explicit finite formula list enumerating `p2Phase5ASG.preds`. -/
@[expose] def p2Phase5PredList : List (automotiveOM.lang.MSFormula p2Phase5ASG.graph.NodeVar) :=
  [ p2Phase5Graph.unaryAttrEqFormula .obstacle AutoFuncSym.getObsVel AutoFuncSym.zeroVel,
    p2Phase5Graph.unaryAttrRelFormula .ego AutoFuncSym.getVehVel AutoPredSym.drivingAheadVel,
    p2Phase5Graph.binaryObjFormula .ego .origLane AutoPredSym.vehInLane ]

/-- `p2Phase1PredList` enumerates `p2Phase1ASG.preds`. -/
theorem setOf_mem_p2Phase1PredList : {φ | φ ∈ p2Phase1PredList} = p2Phase1ASG.preds :=
  setOf_mem_list9 _ _ _ _ _ _ _ _ _
/-- `p2Phase2PredList` enumerates `p2Phase2ASG.preds`. -/
theorem setOf_mem_p2Phase2PredList : {φ | φ ∈ p2Phase2PredList} = p2Phase2ASG.preds :=
  setOf_mem_list5 _ _ _ _ _
/-- `p2Phase3PredList` enumerates `p2Phase3ASG.preds`. -/
theorem setOf_mem_p2Phase3PredList : {φ | φ ∈ p2Phase3PredList} = p2Phase3ASG.preds :=
  setOf_mem_list6 _ _ _ _ _ _
/-- `p2Phase4PredList` enumerates `p2Phase4ASG.preds`. -/
theorem setOf_mem_p2Phase4PredList : {φ | φ ∈ p2Phase4PredList} = p2Phase4ASG.preds :=
  setOf_mem_list5 _ _ _ _ _
/-- `p2Phase5PredList` enumerates `p2Phase5ASG.preds`. -/
theorem setOf_mem_p2Phase5PredList : {φ | φ ∈ p2Phase5PredList} = p2Phase5ASG.preds :=
  setOf_mem_list3 _ _ _

/-- Ego-anchored satisfaction of `p2Phase1ASG` by `p2Step1CSG`. -/
theorem satisfiesAt_p2Step1CSG : p2Step1CSG.SatisfiesAt P2Node.ego p2Phase1ASG :=
  (satisfiesPointed_sameGraph p2Phase1ASG p2Step1Attrs .ego satisfies_p2Phase1_step1).satisfiesAt
/-- Ego-anchored satisfaction of `p2Phase2ASG` by `p2Step2CSG`. -/
theorem satisfiesAt_p2Step2CSG : p2Step2CSG.SatisfiesAt P2Node.ego p2Phase2ASG :=
  (satisfiesPointed_sameGraph p2Phase2ASG p2Step2Attrs .ego satisfies_p2Phase2_step2).satisfiesAt
/-- Ego-anchored satisfaction of `p2Phase3ASG` by `p2Step3CSG`. -/
theorem satisfiesAt_p2Step3CSG : p2Step3CSG.SatisfiesAt P2Node.ego p2Phase3ASG :=
  (satisfiesPointed_sameGraph p2Phase3ASG p2Step3Attrs .ego satisfies_p2Phase3_step3).satisfiesAt
/-- Ego-anchored satisfaction of `p2Phase4ASG` by `p2Step4CSG`. -/
theorem satisfiesAt_p2Step4CSG : p2Step4CSG.SatisfiesAt P2Node.ego p2Phase4ASG :=
  (satisfiesPointed_sameGraph p2Phase4ASG p2Step4Attrs .ego satisfies_p2Phase4_step4).satisfiesAt
/-- Ego-anchored satisfaction of `p2Phase5ASG` by `p2Step5CSG`. -/
theorem satisfiesAt_p2Step5CSG : p2Step5CSG.SatisfiesAt P2Node.ego p2Phase5ASG :=
  (satisfiesPointed_sameGraph p2Phase5ASG p2Step5Attrs .ego satisfies_p2Phase5_step5).satisfiesAt

/-- End-to-end `sgComparison` verdict `true` for obstacle-avoidance step 1. -/
theorem sgComparison_p2Step1_eq_true :
    sgComparison p2Step1CSG p2Phase1ASG p2Phase1PredList = true :=
  sgComparison_sameGraph_eq_true p2Phase1ASG p2Step1Attrs p2Phase1PredList
    setOf_mem_p2Phase1PredList .ego satisfies_p2Phase1_step1
/-- End-to-end `sgComparison` verdict `true` for obstacle-avoidance step 2. -/
theorem sgComparison_p2Step2_eq_true :
    sgComparison p2Step2CSG p2Phase2ASG p2Phase2PredList = true :=
  sgComparison_sameGraph_eq_true p2Phase2ASG p2Step2Attrs p2Phase2PredList
    setOf_mem_p2Phase2PredList .ego satisfies_p2Phase2_step2
/-- End-to-end `sgComparison` verdict `true` for obstacle-avoidance step 3. -/
theorem sgComparison_p2Step3_eq_true :
    sgComparison p2Step3CSG p2Phase3ASG p2Phase3PredList = true :=
  sgComparison_sameGraph_eq_true p2Phase3ASG p2Step3Attrs p2Phase3PredList
    setOf_mem_p2Phase3PredList .ego satisfies_p2Phase3_step3
/-- End-to-end `sgComparison` verdict `true` for obstacle-avoidance step 4. -/
theorem sgComparison_p2Step4_eq_true :
    sgComparison p2Step4CSG p2Phase4ASG p2Phase4PredList = true :=
  sgComparison_sameGraph_eq_true p2Phase4ASG p2Step4Attrs p2Phase4PredList
    setOf_mem_p2Phase4PredList .ego satisfies_p2Phase4_step4
/-- End-to-end `sgComparison` verdict `true` for obstacle-avoidance step 5. -/
theorem sgComparison_p2Step5_eq_true :
    sgComparison p2Step5CSG p2Phase5ASG p2Phase5PredList = true :=
  sgComparison_sameGraph_eq_true p2Phase5ASG p2Step5Attrs p2Phase5PredList
    setOf_mem_p2Phase5PredList .ego satisfies_p2Phase5_step5

/-- End-to-end ego-anchored `sgComparisonAt` verdict `true` for obstacle-avoidance step 1. -/
theorem sgComparisonAt_p2Step1_eq_true :
    sgComparisonAt p2Step1CSG P2Node.ego p2Phase1ASG p2Phase1PredList = true :=
  sgComparisonAt_sameGraph_eq_true p2Phase1ASG p2Step1Attrs p2Phase1PredList
    setOf_mem_p2Phase1PredList .ego satisfies_p2Phase1_step1
/-- End-to-end ego-anchored `sgComparisonAt` verdict `true` for obstacle-avoidance step 2. -/
theorem sgComparisonAt_p2Step2_eq_true :
    sgComparisonAt p2Step2CSG P2Node.ego p2Phase2ASG p2Phase2PredList = true :=
  sgComparisonAt_sameGraph_eq_true p2Phase2ASG p2Step2Attrs p2Phase2PredList
    setOf_mem_p2Phase2PredList .ego satisfies_p2Phase2_step2
/-- End-to-end ego-anchored `sgComparisonAt` verdict `true` for obstacle-avoidance step 3. -/
theorem sgComparisonAt_p2Step3_eq_true :
    sgComparisonAt p2Step3CSG P2Node.ego p2Phase3ASG p2Phase3PredList = true :=
  sgComparisonAt_sameGraph_eq_true p2Phase3ASG p2Step3Attrs p2Phase3PredList
    setOf_mem_p2Phase3PredList .ego satisfies_p2Phase3_step3
/-- End-to-end ego-anchored `sgComparisonAt` verdict `true` for obstacle-avoidance step 4. -/
theorem sgComparisonAt_p2Step4_eq_true :
    sgComparisonAt p2Step4CSG P2Node.ego p2Phase4ASG p2Phase4PredList = true :=
  sgComparisonAt_sameGraph_eq_true p2Phase4ASG p2Step4Attrs p2Phase4PredList
    setOf_mem_p2Phase4PredList .ego satisfies_p2Phase4_step4
/-- End-to-end ego-anchored `sgComparisonAt` verdict `true` for obstacle-avoidance step 5. -/
theorem sgComparisonAt_p2Step5_eq_true :
    sgComparisonAt p2Step5CSG P2Node.ego p2Phase5ASG p2Phase5PredList = true :=
  sgComparisonAt_sameGraph_eq_true p2Phase5ASG p2Step5Attrs p2Phase5PredList
    setOf_mem_p2Phase5PredList .ego satisfies_p2Phase5_step5

/-- `sgComparison` rejects `p2UnsafePhase2OncomingCSG` when oncoming distance $< 30\;\mathrm{m}$. -/
theorem sgComparison_p2UnsafePhase2Oncoming_eq_false :
    sgComparison p2UnsafePhase2OncomingCSG p2Phase2ASG p2Phase2PredList = false :=
  sgComparison_sameGraph_eq_false p2Phase2ASG p2UnsafePhase2OncomingAttrs p2Phase2PredList
    setOf_mem_p2Phase2PredList not_satisfies_p2Phase2_unsafeOncoming

/-- `sgComparison` rejects `p2UnsafePhase3OncomingCSG` when oncoming distance $< 30\;\mathrm{m}$. -/
theorem sgComparison_p2UnsafePhase3Oncoming_eq_false :
    sgComparison p2UnsafePhase3OncomingCSG p2Phase3ASG p2Phase3PredList = false :=
  sgComparison_sameGraph_eq_false p2Phase3ASG p2UnsafePhase3OncomingAttrs p2Phase3PredList
    setOf_mem_p2Phase3PredList not_satisfies_p2Phase3_unsafeOncoming

/-- `sgComparison` rejects `p2UnsafePhase3LateralCSG` when lateral clearance $< 2\;\mathrm{m}$. -/
theorem sgComparison_p2UnsafePhase3Lateral_eq_false :
    sgComparison p2UnsafePhase3LateralCSG p2Phase3ASG p2Phase3PredList = false :=
  sgComparison_sameGraph_eq_false p2Phase3ASG p2UnsafePhase3LateralAttrs p2Phase3PredList
    setOf_mem_p2Phase3PredList not_satisfies_p2Phase3_unsafeLateral

/-- `sgComparison` rejects `p2UnsafePhase4OncomingCSG` when oncoming distance $< 20\;\mathrm{m}$. -/
theorem sgComparison_p2UnsafePhase4Oncoming_eq_false :
    sgComparison p2UnsafePhase4OncomingCSG p2Phase4ASG p2Phase4PredList = false :=
  sgComparison_sameGraph_eq_false p2Phase4ASG p2UnsafePhase4OncomingAttrs p2Phase4PredList
    setOf_mem_p2Phase4PredList not_satisfies_p2Phase4_unsafeOncoming

/-- `sgComparison` rejects `p2MovingObstacleCSG` when the obstacle is non-stationary. -/
theorem sgComparison_p2MovingObstacle_eq_false :
    sgComparison p2MovingObstacleCSG p2Phase3ASG p2Phase3PredList = false :=
  sgComparison_sameGraph_eq_false p2Phase3ASG p2MovingObstacleAttrs p2Phase3PredList
    setOf_mem_p2Phase3PredList not_satisfies_p2Phase3_movingObstacle

private lemma no_p2Phase5_inFrontOf_to_veh {x y : P2Node} (e : P2Phase5Edge x y)
    (hr : p2Phase5Graph.edgeType e = .inFrontOf) (hy : p2NodeType y = .vehicle) : False := by
  cases e <;> cases hr
  exact AutoClass.noConfusion hy

/-- No typed subgraph embedding exists from `p2Phase3Graph` into `p2Phase5Graph`. -/
theorem isEmpty_p2Phase3_to_p2Phase5_embedding :
    IsEmpty (p2Phase3Graph.Embedding p2Phase5Graph) :=
  ⟨fun emb ↦ no_p2Phase5_inFrontOf_to_veh (embMap emb P2Phase3Edge.oncInFrontEgo)
    (emb.edgeType_map P2Phase3Edge.oncInFrontEgo) (emb.nodeType_map .ego)⟩

private lemma no_p2Phase3_inFrontOf_to_obs {x y : P2Node} (e : P2Phase3Edge x y)
    (hr : p2Phase3Graph.edgeType e = .inFrontOf) (hy : p2NodeType y = .staticObj) : False := by
  cases e <;> cases hr
  exact AutoClass.noConfusion hy

/-- No typed subgraph embedding exists from `p2Phase5Graph` into `p2Phase3Graph`. -/
theorem isEmpty_p2Phase5_to_p2Phase3_embedding :
    IsEmpty (p2Phase5Graph.Embedding p2Phase3Graph) :=
  ⟨fun emb ↦ no_p2Phase3_inFrontOf_to_obs (embMap emb P2Phase5Edge.egoInFrontObs)
    (emb.edgeType_map P2Phase5Edge.egoInFrontObs) (emb.nodeType_map .obstacle)⟩

/-- Cross-phase verdict: `sgComparison` returns `false` on `p2Step5CSG` against `p2Phase3ASG`. -/
theorem sgComparison_p2Step5_p2Phase3_eq_false :
    sgComparison p2Step5CSG p2Phase3ASG p2Phase3PredList = false :=
  sgComparison_eq_false_of_isEmpty_embedding p2Step5CSG p2Phase3ASG p2Phase3PredList
    setOf_mem_p2Phase3PredList isEmpty_p2Phase3_to_p2Phase5_embedding

/-- Cross-phase verdict: `sgComparison` returns `false` on `p2Step3CSG` against `p2Phase5ASG`. -/
theorem sgComparison_p2Step3_p2Phase5_eq_false :
    sgComparison p2Step3CSG p2Phase5ASG p2Phase5PredList = false :=
  sgComparison_eq_false_of_isEmpty_embedding p2Step3CSG p2Phase5ASG p2Phase5PredList
    setOf_mem_p2Phase5PredList isEmpty_p2Phase5_to_p2Phase3_embedding

/-- Attribute-level wrong-lane rejection: placing `p2Step5Attrs` (`ego` on `origLane`) onto
`p2Phase3Graph` yields `sgComparison = false` against `p2Phase3ASG`. -/
theorem sgComparison_p2Phase3Graph_step5Attrs_eq_false :
    sgComparison ⟨p2Phase3Graph, p2Step5Attrs⟩ p2Phase3ASG p2Phase3PredList = false :=
  sgComparison_sameGraph_eq_false p2Phase3ASG p2Step5Attrs p2Phase3PredList
    setOf_mem_p2Phase3PredList not_satisfies_p2Phase3_step5

/-- Attribute-level wrong-lane rejection: placing `p2Step3Attrs` (`ego` on `oppLane`) onto
`p2Phase5Graph` yields `sgComparison = false` against `p2Phase5ASG`. -/
theorem sgComparison_p2Phase5Graph_step3Attrs_eq_false :
    sgComparison ⟨p2Phase5Graph, p2Step3Attrs⟩ p2Phase5ASG p2Phase5PredList = false :=
  sgComparison_sameGraph_eq_false p2Phase5ASG p2Step3Attrs p2Phase5PredList
    setOf_mem_p2Phase5PredList not_satisfies_p2Phase5_step3

/-! ### 4. Proper-Subgraph Cluttered Urban Traffic Scene Monitoring ($|V(G_A)| < |V(G_C)|$) -/

/-- Additional background entities in a cluttered urban road scene: a parked vehicle inside a
roadside parking bay adjacent to `origLane` and a trailing vehicle cruising behind `obstacle`. -/
inductive ClutteredExtraNode : Type
  /-- Parked background vehicle inside `sideParkingSpot`. -/
  | parkedVeh : ClutteredExtraNode
  /-- Roadside parallel parking bay adjacent to `origLane`. -/
  | sideParkingSpot : ClutteredExtraNode
  /-- Trailing vehicle driving in `origLane` behind `obstacle`. -/
  | trailingVeh : ClutteredExtraNode
  deriving DecidableEq, Repr

/-- `ClutteredExtraNode` has three background entities. -/
instance instFintypeClutteredExtraNode : Fintype ClutteredExtraNode where
  elems := {.parkedVeh, .sideParkingSpot, .trailingVeh}
  complete u := by cases u <;> simp

/-- Nine-entity vertex type of the cluttered urban obstacle-avoidance scene. -/
abbrev ClutteredP2Node : Type := P2Node ⊕ ClutteredExtraNode

/-- Object class assignment for `ClutteredP2Node`. -/
@[expose, reducible] def clutteredP2NodeType : ClutteredP2Node → AutoClass
  | .inl u => p2NodeType u
  | .inr .parkedVeh | .inr .trailingVeh => .vehicle
  | .inr .sideParkingSpot => .parkingSpot

/-- Directed spatial relationship edges of the nine-entity cluttered urban scene. -/
inductive ClutteredP2Phase3Edge : ClutteredP2Node → ClutteredP2Node → Type
  /-- Embedded core edge from `p2Phase3Graph`. -/
  | core {u v : P2Node} (e : P2Phase3Edge u v) : ClutteredP2Phase3Edge (.inl u) (.inl v)
  /-- `parkedVeh --isIn--> sideParkingSpot`. -/
  | parkedInSpot : ClutteredP2Phase3Edge (.inr .parkedVeh) (.inr .sideParkingSpot)
  /-- `sideParkingSpot --nextTo--> origLane`. -/
  | spotNextToOrig : ClutteredP2Phase3Edge (.inr .sideParkingSpot) (.inl .origLane)
  /-- `trailingVeh --isIn--> origLane`. -/
  | trailingInOrig : ClutteredP2Phase3Edge (.inr .trailingVeh) (.inl .origLane)
  /-- `obstacle --inFrontOf--> trailingVeh`. -/
  | obsInFrontTrailing : ClutteredP2Phase3Edge (.inl .obstacle) (.inr .trailingVeh)

/-- Quiver structure on `ClutteredP2Node`. -/
instance instQuiverClutteredP2Node : Quiver ClutteredP2Node where
  Hom := ClutteredP2Phase3Edge

private lemma clutteredEdge_subsingleton {u v : ClutteredP2Node}
    (a b : ClutteredP2Phase3Edge u v) : a = b := by
  rcases a with ⟨e₁⟩ | _ | _ | _ | _ <;> rcases b with ⟨e₂⟩ | _ | _ | _ | _
  · exact congrArg ClutteredP2Phase3Edge.core (p2Phase3Edge_subsingleton e₁ e₂)
  all_goals rfl

/-- Decidable equality on `ClutteredP2Phase3Edge u v`. -/
instance instDecidableEqClutteredP2Phase3Edge (u v : ClutteredP2Node) :
    DecidableEq (ClutteredP2Phase3Edge u v) :=
  fun a b ↦ isTrue (by exact clutteredEdge_subsingleton a b)

/-- Finiteness of `ClutteredP2Phase3Edge u v` for every vertex pair. -/
instance instFintypeClutteredP2Phase3Edge (u v : ClutteredP2Node) :
    Fintype (ClutteredP2Phase3Edge u v) :=
  mkFintypeEdge
    [⟨.inl .origLane, ⟨.inl .road, .core .origPartRoad⟩⟩,
     ⟨.inl .oppLane, ⟨.inl .road, .core .oppPartRoad⟩⟩,
     ⟨.inl .ego, ⟨.inl .oppLane, .core .egoInOpp⟩⟩,
     ⟨.inl .obstacle, ⟨.inl .origLane, .core .obsInOrig⟩⟩,
     ⟨.inl .oncoming, ⟨.inl .oppLane, .core .oncInOpp⟩⟩,
     ⟨.inl .oncoming, ⟨.inl .ego, .core .oncInFrontEgo⟩⟩,
     ⟨.inr .parkedVeh, ⟨.inr .sideParkingSpot, .parkedInSpot⟩⟩,
     ⟨.inr .sideParkingSpot, ⟨.inl .origLane, .spotNextToOrig⟩⟩,
     ⟨.inr .trailingVeh, ⟨.inl .origLane, .trailingInOrig⟩⟩,
     ⟨.inl .obstacle, ⟨.inr .trailingVeh, .obsInFrontTrailing⟩⟩]
    (fun e ↦ by rcases e with ⟨e⟩ | _ | _ | _ | _ <;> [cases e <;> simp; simp; simp; simp; simp])
    u v

/-- Edge relationship label of each `ClutteredP2Phase3Edge`. -/
@[expose, reducible] def clutteredP2EdgeType : ∀ {u v : ClutteredP2Node},
    ClutteredP2Phase3Edge u v → AutoRel
  | _, _, .core e => p2Phase3Graph.edgeType e
  | _, _, .parkedInSpot | _, _, .trailingInOrig => .isIn
  | _, _, .spotNextToOrig => .nextTo
  | _, _, .obsInFrontTrailing => .inFrontOf

private lemma clutteredP2Edge_allowed : ∀ {u v : ClutteredP2Node}
    (e : ClutteredP2Phase3Edge u v),
    automotiveOM.allowedRel (clutteredP2EdgeType e) (clutteredP2NodeType u)
      (clutteredP2NodeType v)
  | _, _, .core e => p2Phase3Graph.edge_allowed e
  | _, _, .parkedInSpot => ⟨Or.inl rfl, Or.inr rfl⟩
  | _, _, .spotNextToOrig => ⟨rfl, rfl⟩
  | _, _, .trailingInOrig => ⟨Or.inl rfl, Or.inl rfl⟩
  | _, _, .obsInFrontTrailing => ⟨Or.inr rfl, Or.inl rfl⟩

/-- Directed heterogeneous multigraph of the nine-entity cluttered urban scene. -/
@[expose, reducible] def p2ClutteredStep3Graph : DirectedHeteroGraph automotiveOM where
  Node := ClutteredP2Node
  nodeType := clutteredP2NodeType
  edgeType := clutteredP2EdgeType
  edge_allowed := by exact clutteredP2Edge_allowed

/-- Euclidean $\mathbb{R}^2$ attributes for the nine-entity cluttered urban scene. -/
@[expose] noncomputable def p2ClutteredStep3Attrs :
    ∀ u : ClutteredP2Node, automotiveInterp.ObjDom (clutteredP2NodeType u)
  | .inl u => p2Step3Attrs u
  | .inr .parkedVeh => mkVehicleRecord !₂[20, -1.5] 0 0
  | .inr .sideParkingSpot => mkParkingSpotRecord (rectRegion 17 23 (-3) 0)
  | .inr .trailingVeh => mkVehicleRecord !₂[25, 1.75] 15 0

/-- Cluttered urban `ConcreteSceneGraph` extending `p2Step3CSG` with three background entities
($|V(G_A)| = 6 < 9 = |V(G_C)|$). -/
@[expose]
noncomputable def p2ClutteredStep3CSG : ConcreteSceneGraph automotiveOM automotiveInterp :=
  ⟨p2ClutteredStep3Graph, p2ClutteredStep3Attrs⟩

/-- Vertex finiteness of `p2ClutteredStep3CSG`. -/
instance instFintypeP2ClutteredStep3CSGNode : Fintype p2ClutteredStep3CSG.graph.Node :=
  inferInstanceAs (Fintype ClutteredP2Node)

/-- Constructive `Fintype` on embeddings of `p2Phase3ASG.graph` into `p2ClutteredStep3CSG.graph`. -/
instance instFintypeP2ClutteredStep3Embedding :
    Fintype (p2Phase3ASG.graph.Embedding p2ClutteredStep3CSG.graph) :=
  mkFintypeAutoEmbedding p2Phase3Graph p2ClutteredStep3Graph
    instFintypeP2Node (inferInstanceAs (DecidableEq P2Node))
    (inferInstanceAs (Fintype ClutteredP2Node)) (inferInstanceAs (DecidableEq ClutteredP2Node))
    instFintypeP2Phase3Edge (fun u v ↦ @instDecidableEqP2Phase3Edge u v)
    instFintypeClutteredP2Phase3Edge instDecidableEqClutteredP2Phase3Edge

/-- Strict vertex-count inequality $|V(G_A)| = 6 < 9 = |V(G_C)|$ for `p2ClutteredStep3CSG`. -/
theorem card_p2Phase3_lt_card_p2ClutteredStep3 :
    Fintype.card p2Phase3ASG.graph.Node = 6 ∧
      Fintype.card p2ClutteredStep3CSG.graph.Node = 9 ∧
      Fintype.card p2Phase3ASG.graph.Node < Fintype.card p2ClutteredStep3CSG.graph.Node := by
  decide

/-- Explicit attribute-preserving `ConcreteSceneGraph.Embedding` from `p2Step3CSG` into
`p2ClutteredStep3CSG`. -/
@[expose] noncomputable def p2Step3ToClutteredEmb : p2Step3CSG.Embedding p2ClutteredStep3CSG where
  obj := Sum.inl
  map := ClutteredP2Phase3Edge.core
  obj_injective := Sum.inl_injective
  map_injective {_ _} _ _ h := by cases h; rfl
  nodeType_map _ := rfl
  edgeType_map _ := rfl
  attrs_map := rfl

/-- Proper subgraph of `p2ClutteredStep3CSG.graph` cut out by `p2Step3ToClutteredEmb`. -/
@[expose] noncomputable def p2ClutteredMatchedSubgraph : p2ClutteredStep3CSG.graph.Subgraph :=
  p2Step3ToClutteredEmb.toEmbedding.rangeSubgraph

/-- Every subgraph of `p2ClutteredStep3CSG.graph` isomorphic to `p2Phase3ASG.graph` is strictly
proper ($\neq \top$) because $|V(G_A)| = 6 \neq 9 = |V(G_C)|$. -/
theorem ne_top_of_iso_p2Phase3Graph (S : p2ClutteredStep3CSG.graph.Subgraph)
    (iso : S.toGraph.Iso p2Phase3ASG.graph) : S ≠ ⊤ := by
  rintro rfl
  let topEquiv : ClutteredP2Node ≃ P2Node :=
    ((DirectedHeteroGraph.Subgraph.topIso p2ClutteredStep3Graph).symm.trans iso).nodeEquiv
  exact absurd (Fintype.card_congr topEquiv) (by decide)

/-- `p2ClutteredStep3CSG` satisfies `p2Phase3ASG` at `Sum.inl P2Node.ego`. -/
theorem satisfiesAt_p2ClutteredStep3CSG :
    p2ClutteredStep3CSG.SatisfiesAt (.inl .ego) p2Phase3ASG :=
  p2Step3ToClutteredEmb.satisfiesAt satisfiesAt_p2Step3CSG

/-- Explicit proper-subgraph witness ($G'_C \neq \top$) establishing ego-anchored satisfaction of
`p2Phase3ASG` inside `p2ClutteredStep3CSG`. -/
theorem exists_proper_subgraph_satisfiesAt_p2ClutteredStep3CSG :
    ∃ G'_C : p2ClutteredStep3CSG.graph.Subgraph,
      G'_C ≠ ⊤ ∧ (.inl .ego : ClutteredP2Node) ∈ G'_C.verts ∧
      ∃ iso : G'_C.toGraph.Iso p2Phase3ASG.graph,
        p2Phase3ASG.SatisfiesAttrs automotiveInterp
          (fun u ↦ iso.symm.nodeType_map u ▸
            p2ClutteredStep3CSG.attrs (iso.symm.nodeEquiv u).1) := by
  obtain ⟨G'_C, hego, iso, hsat⟩ :=
    (p2ClutteredStep3CSG.satisfiesAt_def (.inl .ego) p2Phase3ASG).mp
      satisfiesAt_p2ClutteredStep3CSG
  exact ⟨G'_C, ne_top_of_iso_p2Phase3Graph G'_C iso, hego, iso, hsat⟩

/-- End-to-end backtracking monitor verdict `true` on the nine-entity cluttered urban scene
`p2ClutteredStep3CSG`. -/
theorem sgComparisonBacktrackAt_p2ClutteredStep3_eq_true :
    sgComparisonBacktrackAt p2ClutteredStep3CSG (.inl .ego) p2Phase3ASG p2Phase3PredList = true :=
  (sgComparisonBacktrackAt_eq_true_iff_satisfiesAt p2ClutteredStep3CSG (.inl .ego)
    p2Phase3ASG p2Phase3PredList setOf_mem_p2Phase3PredList).mpr satisfiesAt_p2ClutteredStep3CSG

/-! ### 5. Euclidean $\mathbb{R}^2$ Two-Lane Urban-Road Non-Rigidity Counterexample -/

namespace AutomotiveNonRigidCounterexample

/-- Five-entity vertex type on a two-lane city road: `ego` straddling the centerline during lane
change, `oncoming` vehicle ahead on the opposite lane, two symmetric lane vertices `laneA` and
`laneB`, and the enclosing two-lane `road`. -/
inductive LaneSymNode : Type
  /-- Automated driving ego-vehicle crossing the lane boundary $y = 3.5$. -/ | ego : LaneSymNode
  /-- Oncoming traffic vehicle travelling in the opposite lane. -/ | oncoming : LaneSymNode
  /-- First lane vertex (realized as `p2OrigLaneRegion = ℝ × [0, 3.5]`). -/ | laneA : LaneSymNode
  /-- Second lane vertex (realized as `p2OppLaneRegion = ℝ × [3.5, 7]`). -/ | laneB : LaneSymNode
  /-- Enclosing two-lane urban road (`p2RoadRegion = ℝ × [0, 7]`). -/ | road : LaneSymNode
  deriving DecidableEq, Repr

/-- `LaneSymNode` has five vertices. -/
instance instFintypeLaneSymNode : Fintype LaneSymNode where
  elems := {.ego, .oncoming, .laneA, .laneB, .road}
  complete u := by cases u <;> simp

/-- Object class assignment for `LaneSymNode`. -/
@[expose, reducible] def laneSymNodeType : LaneSymNode → AutoClass
  | .ego | .oncoming => .vehicle | .laneA | .laneB => .lane | .road => .road

/-- Directed spatial relationship edges of `laneSymGraph`: both lanes are part of `road`, `ego`
is in both `laneA` and `laneB` while crossing the centerline, and `oncoming` is in front of
`ego`. -/
inductive LaneSymEdge : LaneSymNode → LaneSymNode → Type
  /-- `laneA --isPartOf--> road`. -/ | laneAPartRoad : LaneSymEdge .laneA .road
  /-- `laneB --isPartOf--> road`. -/ | laneBPartRoad : LaneSymEdge .laneB .road
  /-- `ego --isIn--> laneA`. -/ | egoInLaneA : LaneSymEdge .ego .laneA
  /-- `ego --isIn--> laneB`. -/ | egoInLaneB : LaneSymEdge .ego .laneB
  /-- `oncoming --inFrontOf--> ego`. -/ | oncInFrontEgo : LaneSymEdge .oncoming .ego

/-- Quiver structure on `LaneSymNode`. -/
instance instQuiverLaneSymNode : Quiver LaneSymNode where
  Hom := LaneSymEdge

private lemma laneSymEdge_subsingleton {u v : LaneSymNode} (a b : LaneSymEdge u v) : a = b := by
  cases a <;> cases b <;> rfl

/-- Decidable equality on `LaneSymEdge u v`. -/
instance instDecidableEqLaneSymEdge (u v : LaneSymNode) : DecidableEq (LaneSymEdge u v) :=
  fun a b ↦ isTrue (by exact laneSymEdge_subsingleton a b)

/-- Finiteness of `LaneSymEdge u v` for every vertex pair. -/
instance instFintypeLaneSymEdge (u v : LaneSymNode) : Fintype (LaneSymEdge u v) :=
  mkFintypeEdge
    [⟨.laneA, ⟨.road, .laneAPartRoad⟩⟩, ⟨.laneB, ⟨.road, .laneBPartRoad⟩⟩,
     ⟨.ego, ⟨.laneA, .egoInLaneA⟩⟩, ⟨.ego, ⟨.laneB, .egoInLaneB⟩⟩,
     ⟨.oncoming, ⟨.ego, .oncInFrontEgo⟩⟩]
    (fun e ↦ by cases e <;> simp) u v

/-- Edge relationship label of each `LaneSymEdge`. -/
@[expose, reducible] def laneSymEdgeType : ∀ {u v : LaneSymNode}, LaneSymEdge u v → AutoRel
  | _, _, .laneAPartRoad | _, _, .laneBPartRoad => .isPartOf
  | _, _, .egoInLaneA | _, _, .egoInLaneB => .isIn
  | _, _, .oncInFrontEgo => .inFrontOf

private lemma laneSymEdge_allowed : ∀ {u v : LaneSymNode} (e : LaneSymEdge u v),
    automotiveOM.allowedRel (laneSymEdgeType e) (laneSymNodeType u) (laneSymNodeType v)
  | _, _, .laneAPartRoad | _, _, .laneBPartRoad => ⟨rfl, rfl⟩
  | _, _, .egoInLaneA | _, _, .egoInLaneB => ⟨Or.inl rfl, Or.inl rfl⟩
  | _, _, .oncInFrontEgo => ⟨Or.inl rfl, Or.inl rfl⟩

/-- Directed heterogeneous multigraph on `LaneSymNode` over `automotiveOM`. -/
@[expose, reducible] def laneSymGraph : DirectedHeteroGraph automotiveOM where
  Node := LaneSymNode
  nodeType := laneSymNodeType
  edgeType := laneSymEdgeType
  edge_allowed := by exact laneSymEdge_allowed

/-- Predicate list constraining city-limit speeds, $30\;\mathrm{m}$ oncoming Euclidean safety
distance, lane-in-road inclusion, centerline containment of `ego`, and spatial containment of
`oncoming` inside `laneB`'s planar region. -/
@[expose] def laneSymPredList : List (automotiveOM.lang.MSFormula laneSymGraph.NodeVar) :=
  [ laneSymGraph.unaryAttrRelFormula .ego AutoFuncSym.getVehVel AutoPredSym.drivingAheadVel,
    laneSymGraph.unaryAttrRelFormula .oncoming AutoFuncSym.getVehVel AutoPredSym.oncomingVel,
    laneSymGraph.binaryFuncRelFormula .ego .oncoming
      AutoFuncSym.distVehVeh AutoFuncSym.dist30 AutoPredSym.distGe,
    laneSymGraph.binaryObjFormula .ego .laneA AutoPredSym.vehInLane,
    laneSymGraph.binaryObjFormula .ego .laneB AutoPredSym.vehInLane,
    laneSymGraph.binaryObjFormula .oncoming .laneB AutoPredSym.vehInLane,
    laneSymGraph.binaryObjFormula .laneA .road AutoPredSym.laneSubRoad,
    laneSymGraph.binaryObjFormula .laneB .road AutoPredSym.laneSubRoad ]

/-- Abstract Scene Graph on `laneSymGraph` with predicate set enumerated by `laneSymPredList`. -/
@[expose, reducible] def laneSymASG : AbstractSceneGraph automotiveOM where
  graph := laneSymGraph
  preds := {φ | φ ∈ laneSymPredList}

/-- Euclidean $\mathbb{R}^2$ two-lane urban road attributes: `ego` straddling $y = 3.5$ at
$(44, 3.5)$ with speed $25\;\mathrm{km}/\mathrm{h}$, `oncoming` at $(80, 5.25)$ on
`p2OppLaneRegion` with velocity $-25\;\mathrm{km}/\mathrm{h}$, `laneA = p2OrigLaneRegion`,
`laneB = p2OppLaneRegion`, and `road = p2RoadRegion`. -/
@[expose] noncomputable def laneSymAttrs :
    ∀ u : LaneSymNode, automotiveInterp.ObjDom (laneSymNodeType u)
  | .ego => mkVehicleRecord !₂[44, 3.5] 25 0
  | .oncoming => mkVehicleRecord !₂[80, 5.25] (-25) 0
  | .laneA => mkLaneRecord p2OrigLaneRegion
  | .laneB => mkLaneRecord p2OppLaneRegion
  | .road => mkRoadRecord p2RoadRegion

/-- Concrete Scene Graph over `automotiveOM` and `automotiveInterp` on the Euclidean $\mathbb{R}^2$
two-lane urban road. -/
@[expose] noncomputable def laneSymCSG : ConcreteSceneGraph automotiveOM automotiveInterp :=
  ⟨laneSymGraph, laneSymAttrs⟩

/-- Constructive `Fintype` on embeddings of `laneSymASG.graph` into `laneSymCSG.graph`. -/
instance instFintypeLaneSymEmbedding : Fintype (laneSymASG.graph.Embedding laneSymCSG.graph) :=
  mkFintypeAutoEmbedding laneSymGraph laneSymGraph
    instFintypeLaneSymNode (inferInstanceAs (DecidableEq LaneSymNode))
    instFintypeLaneSymNode (inferInstanceAs (DecidableEq LaneSymNode))
    instFintypeLaneSymEdge instDecidableEqLaneSymEdge
    instFintypeLaneSymEdge instDecidableEqLaneSymEdge

/-- Every vehicle in `laneSymCSG` obeys the $30\;\mathrm{km}/\mathrm{h}$ urban speed limit
($|v| \le \text{`citySpeedLimitKmh`}$), with `ego` speed in $[0, \text{`citySpeedLimitKmh`}]$. -/
theorem laneSymCSG_speeds_within_city_limit :
    laneSymCSG.attrs .ego .vehVel ∈ Set.Icc (0 : ℝ) citySpeedLimitKmh ∧
      ∀ (u : LaneSymNode) (hu : laneSymCSG.graph.nodeType u = .vehicle),
        |(hu ▸ laneSymCSG.attrs u : automotiveInterp.ObjDom .vehicle) .vehVel| ≤
          citySpeedLimitKmh := by
  refine ⟨?_, fun u hu ↦ ?_⟩
  · change (25 : ℝ) ∈ Set.Icc (0 : ℝ) citySpeedLimitKmh
    rw [Set.mem_Icc, citySpeedLimitKmh_def]; norm_num
  · cases u with
    | ego =>
      obtain rfl : hu = rfl := Subsingleton.elim hu rfl
      change |(25 : ℝ)| ≤ citySpeedLimitKmh; rw [citySpeedLimitKmh_def]; norm_num
    | oncoming =>
      obtain rfl : hu = rfl := Subsingleton.elim hu rfl
      change |(-25 : ℝ)| ≤ citySpeedLimitKmh; rw [citySpeedLimitKmh_def]; norm_num
    | laneA | laneB | road => cases hu

/-- Two-lane Euclidean $\mathbb{R}^2$ road geometry of `laneSymCSG`: `laneA` and `laneB` partition
`road` up to their shared centerline and have disjoint topological interiors. -/
theorem laneSymCSG_two_lane_road_geometry :
    laneSymCSG.attrs .laneA .laneRegion ∪ laneSymCSG.attrs .laneB .laneRegion =
        laneSymCSG.attrs .road .roadRegion ∧
      Disjoint (interior (laneSymCSG.attrs .laneA .laneRegion))
        (interior (laneSymCSG.attrs .laneB .laneRegion)) :=
  ⟨p2OrigLane_union_oppLane_eq_road, disjoint_interior_p2OrigLane_p2OppLane⟩

/-- `⊤` is the unique subgraph of `laneSymCSG.graph` isomorphic to `laneSymASG.graph`. -/
theorem eq_top_of_iso_laneSymGraph (S : laneSymCSG.graph.Subgraph)
    (iso : S.toGraph.Iso laneSymASG.graph) : S = ⊤ :=
  @DirectedHeteroGraph.eq_top_of_iso_self automotiveOM laneSymGraph
    (Finite.of_fintype LaneSymNode) (fun u v ↦ Finite.of_fintype (LaneSymEdge u v)) S iso

/-- `laneSymASG.graph` satisfies `AtMostOneIsoSubgraph` against `laneSymCSG.graph`. -/
theorem atMostOneIsoSubgraph_laneSym :
    DirectedHeteroGraph.AtMostOneIsoSubgraph laneSymASG.graph laneSymCSG.graph :=
  @DirectedHeteroGraph.atMostOneIsoSubgraph_self automotiveOM laneSymGraph
    (Finite.of_fintype LaneSymNode) (fun u v ↦ Finite.of_fintype (LaneSymEdge u v))

/-- Pointed ego-anchored satisfaction of `laneSymASG` by `laneSymCSG` via the identity embedding. -/
theorem satisfiesPointed_laneSymCSG :
    laneSymCSG.SatisfiesPointed .ego laneSymASG .ego := by
  refine ⟨DirectedHeteroGraph.Embedding.refl laneSymGraph, rfl, fun φ hφ ↦ ?_⟩
  simp only [laneSymASG, laneSymPredList, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine (laneSymGraph.realize_unaryAttrRelFormula automotiveInterp laneSymAttrs _ _ _).mpr ?_
    change (0 : ℝ) < 25 ∧ (25 : ℝ) ≤ citySpeedLimitKmh
    rw [citySpeedLimitKmh_def]; norm_num
  · refine (laneSymGraph.realize_unaryAttrRelFormula automotiveInterp laneSymAttrs _ _ _).mpr ?_
    change (-25 : ℝ) < 0 ∧ -citySpeedLimitKmh ≤ (-25 : ℝ)
    rw [citySpeedLimitKmh_def]; norm_num
  · refine (laneSymGraph.realize_binaryFuncRelFormula
      automotiveInterp laneSymAttrs _ _ _ _ _).mpr ?_
    change (30 : ℝ) ≤ dist (!₂[44, 3.5] : EuclideanSpace ℝ (Fin 2)) !₂[80, 5.25]
    rw [← sq_le_sq₀ (by norm_num) dist_nonneg, euclideanPlane_dist_sq]; norm_num
  · refine (laneSymGraph.realize_binaryObjFormula automotiveInterp laneSymAttrs _ _ _).mpr ?_
    change (!₂[44, 3.5] : EuclideanSpace ℝ (Fin 2)) ∈ horizontalStripRegion 0 3.5
    rw [mem_horizontalStripRegion_iff]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num
  · refine (laneSymGraph.realize_binaryObjFormula automotiveInterp laneSymAttrs _ _ _).mpr ?_
    change (!₂[44, 3.5] : EuclideanSpace ℝ (Fin 2)) ∈ horizontalStripRegion 3.5 7
    rw [mem_horizontalStripRegion_iff]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num
  · refine (laneSymGraph.realize_binaryObjFormula automotiveInterp laneSymAttrs _ _ _).mpr ?_
    change (!₂[80, 5.25] : EuclideanSpace ℝ (Fin 2)) ∈ horizontalStripRegion 3.5 7
    rw [mem_horizontalStripRegion_iff]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; norm_num
  · refine (laneSymGraph.realize_binaryObjFormula automotiveInterp laneSymAttrs _ _ _).mpr ?_
    change horizontalStripRegion 0 3.5 ⊆ horizontalStripRegion 0 7
    exact horizontalStripRegion_mono (le_refl 0) (by norm_num)
  · refine (laneSymGraph.realize_binaryObjFormula automotiveInterp laneSymAttrs _ _ _).mpr ?_
    change horizontalStripRegion 3.5 7 ⊆ horizontalStripRegion 0 7
    exact horizontalStripRegion_mono (by norm_num) (le_refl 7)

/-- Ego-anchored satisfaction `laneSymCSG.SatisfiesAt .ego laneSymASG`. -/
theorem satisfiesAt_laneSymCSG : laneSymCSG.SatisfiesAt .ego laneSymASG :=
  satisfiesPointed_laneSymCSG.satisfiesAt

/-- Involution on `LaneSymNode` swapping `laneA` and `laneB` while fixing `ego`, `oncoming`, and
`road`. -/
@[expose] def swapLaneNode : LaneSymNode → LaneSymNode
  | .ego => .ego | .oncoming => .oncoming
  | .laneA => .laneB | .laneB => .laneA | .road => .road

/-- `swapLaneNode` is an involution. -/
theorem swapLaneNode_involutive (u : LaneSymNode) : swapLaneNode (swapLaneNode u) = u := by
  cases u <;> rfl

/-- Action of `swapLaneNode` on directed edges `LaneSymEdge`. -/
@[expose] def swapLaneEdge : ∀ {u v : LaneSymNode},
    LaneSymEdge u v → LaneSymEdge (swapLaneNode u) (swapLaneNode v)
  | _, _, .laneAPartRoad => .laneBPartRoad | _, _, .laneBPartRoad => .laneAPartRoad
  | _, _, .egoInLaneA => .egoInLaneB | _, _, .egoInLaneB => .egoInLaneA
  | _, _, .oncInFrontEgo => .oncInFrontEgo

/-- Typed graph automorphism of `laneSymGraph` fixing `ego`, `oncoming`, and `road` while swapping
`laneA` and `laneB`. -/
@[expose] def swapLanesIso : laneSymGraph.Iso laneSymGraph where
  nodeEquiv :=
    { toFun := swapLaneNode, invFun := swapLaneNode,
      left_inv := swapLaneNode_involutive, right_inv := swapLaneNode_involutive }
  edgeEquiv u v :=
    { toFun := swapLaneEdge
      invFun := fun e ↦ Quiver.Hom.cast (swapLaneNode_involutive u)
        (swapLaneNode_involutive v) (swapLaneEdge e)
      left_inv := fun e ↦ by cases e <;> rfl
      right_inv := fun e ↦ by cases u <;> cases v <;> cases e <;> rfl }
  nodeType_map u := by cases u <;> rfl
  edgeType_map e := by cases e <;> rfl

/-- Ego-fixing typed VF2 embedding induced by `swapLanesIso`. -/
@[expose]
def swapLanesEmb : laneSymASG.graph.Embedding laneSymCSG.graph := swapLanesIso.toEmbedding

/-- `swapLanesEmb` fixes `.ego`. -/
@[simp] theorem swapLanesEmb_ego : swapLanesEmb.obj .ego = .ego := rfl

private lemma ego_of_laneSym_inFrontOf {x y : LaneSymNode} (e : LaneSymEdge x y)
    (hr : laneSymEdgeType e = .inFrontOf) : y = .ego := by
  cases e <;> first | rfl | cases hr

/-- Every typed embedding of `laneSymGraph` into itself fixes `.ego`. -/
theorem laneSymGraph_embedding_ego (emb : laneSymGraph.Embedding laneSymGraph) :
    emb.obj .ego = .ego :=
  ego_of_laneSym_inFrontOf (emb.map LaneSymEdge.oncInFrontEgo)
    (emb.edgeType_map LaneSymEdge.oncInFrontEgo)

/-- Evaluating `sgComparisonWith` on the ego-fixing VF2 embedding `swapLanesEmb` returns `false`
because `oncoming` at $(80, 5.25)$ lies outside `p2OrigLaneRegion`. -/
theorem sgComparisonWith_swapLanesEmb_eq_false :
    sgComparisonWith laneSymCSG laneSymASG (some swapLanesEmb) laneSymPredList = false := by
  rw [sgComparisonWith_some, checkAllPredicates_eq_false_iff]
  refine ⟨laneSymGraph.binaryObjFormula .oncoming .laneB AutoPredSym.vehInLane, ?_, fun hreal ↦ ?_⟩
  · simp [laneSymPredList]
  · have hmem := (laneSymGraph.realize_binaryObjFormula automotiveInterp
      (getMappedAttributeValues laneSymCSG swapLanesEmb)
      .oncoming .laneB AutoPredSym.vehInLane).mp hreal
    change (!₂[80, 5.25] : EuclideanSpace ℝ (Fin 2)) ∈ horizontalStripRegion 0 3.5 at hmem
    rw [mem_horizontalStripRegion_iff] at hmem
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hmem
    linarith [hmem.2]

/-- Meanwhile, the finite backtracking monitor `sgComparisonBacktrackAt` returns `true` on
`laneSymCSG` and `laneSymASG`. -/
theorem sgComparisonBacktrackAt_ego_eq_true :
    sgComparisonBacktrackAt laneSymCSG .ego laneSymASG laneSymPredList = true :=
  (sgComparisonBacktrackAt_eq_true_iff_satisfiesAt laneSymCSG .ego laneSymASG
    laneSymPredList rfl).mpr satisfiesAt_laneSymCSG

/-- Euclidean $\mathbb{R}^2$ two-lane urban-road counterexample bundling speed-limit compliance,
adjacent lane geometry, `AtMostOneIsoSubgraph`, ego-anchored satisfaction, negative single-witness
VF2 verdict on `swapLanesEmb`, and positive `sgComparisonBacktrackAt` verdict. -/
theorem automotive_euclidean_non_rigid_counterexample :
    laneSymCSG.attrs .ego .vehVel ∈ Set.Icc (0 : ℝ) citySpeedLimitKmh ∧
      (∀ (u : LaneSymNode) (hu : laneSymCSG.graph.nodeType u = .vehicle),
        |(hu ▸ laneSymCSG.attrs u : automotiveInterp.ObjDom .vehicle) .vehVel| ≤
          citySpeedLimitKmh) ∧
      laneSymCSG.attrs .laneA .laneRegion ∪ laneSymCSG.attrs .laneB .laneRegion =
        laneSymCSG.attrs .road .roadRegion ∧
      Disjoint (interior (laneSymCSG.attrs .laneA .laneRegion))
        (interior (laneSymCSG.attrs .laneB .laneRegion)) ∧
      DirectedHeteroGraph.AtMostOneIsoSubgraph laneSymASG.graph laneSymCSG.graph ∧
      laneSymCSG.SatisfiesAt .ego laneSymASG ∧
      swapLanesEmb.obj .ego = .ego ∧
      sgComparisonWith laneSymCSG laneSymASG (some swapLanesEmb) laneSymPredList = false ∧
      sgComparisonBacktrackAt laneSymCSG .ego laneSymASG laneSymPredList = true :=
  ⟨laneSymCSG_speeds_within_city_limit.1, laneSymCSG_speeds_within_city_limit.2,
    p2OrigLane_union_oppLane_eq_road, disjoint_interior_p2OrigLane_p2OppLane,
    atMostOneIsoSubgraph_laneSym, satisfiesAt_laneSymCSG, rfl,
    sgComparisonWith_swapLanesEmb_eq_false, sgComparisonBacktrackAt_ego_eq_true⟩

/-- Refutation of un-repaired completeness for single-witness VF2 comparison under
`AtMostOneIsoSubgraph` without graph rigidity: there exist a Euclidean $\mathbb{R}^2$
`ConcreteSceneGraph`, a non-rigid `AbstractSceneGraph`, and an ego-fixing VF2 isomorphism witness
onto the unique isomorphic subgraph (`⊤`) where `csg.SatisfiesAt .ego asg` holds yet
`sgComparisonWith` returns `false`. -/
theorem not_sgComparisonWith_complete_of_atMostOneIsoSubgraph :
    ¬ (∀ (csg : ConcreteSceneGraph.{0, 0} automotiveOM automotiveInterp)
        (asg : AbstractSceneGraph.{0, 0} automotiveOM)
        (ego : csg.graph.Node)
        (emb : asg.graph.Embedding csg.graph)
        (_ : ego ∈ Set.range emb.obj)
        (_ : DirectedHeteroGraph.AtMostOneIsoSubgraph asg.graph csg.graph)
        (predList : List (automotiveOM.lang.MSFormula asg.graph.NodeVar))
        (_ : {φ | φ ∈ predList} = asg.preds),
        sgComparisonWith csg asg (some emb) predList = true ↔ csg.SatisfiesAt ego asg) := by
  intro h
  have hiff := h laneSymCSG laneSymASG .ego swapLanesEmb ⟨LaneSymNode.ego, rfl⟩
    atMostOneIsoSubgraph_laneSym laneSymPredList rfl
  have htrue :
      sgComparisonWith laneSymCSG laneSymASG (some swapLanesEmb) laneSymPredList = true :=
    hiff.mpr satisfiesAt_laneSymCSG
  rw [sgComparisonWith_swapLanesEmb_eq_false] at htrue
  cases htrue

end AutomotiveNonRigidCounterexample

end Papers.arxiv_2511_14430

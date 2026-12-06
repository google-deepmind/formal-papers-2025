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

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma
public import Papers.arxiv_2511_14430.SceneGraph

/-!
# Concrete Scene Graphs and Runtime Monitoring

This module formalizes Concrete Scene Graphs ($CSG : G_C$), Scene Graph Generation bridges with
Concrete Traffic Scenes, the satisfaction relations $\mathrm{CSG} \vDash \mathrm{ASG}$ (unpointed,
ego-anchored, and pointed), constructive finiteness of typed subgraph embeddings for finite
directed heterogeneous multigraphs, the single-witness VF2 Scene Graph comparison procedure, its
soundness and sharp completeness characterization, a concrete automotive non-rigidity
counterexample, and an unconditionally sound-and-complete finite backtracking monitor in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2511_14430.ConcreteSceneGraph`,
  `Papers.arxiv_2511_14430.ConcreteSceneGraph.Embedding`,
  `Papers.arxiv_2511_14430.ConcreteSceneGraph.Iso`,
  `Papers.arxiv_2511_14430.ConcreteSceneGraph.toTrafficScene`,
  `Papers.arxiv_2511_14430.ConcreteSceneGraph.ofTrafficScene`,
  `Papers.arxiv_2511_14430.ConcreteSceneGraph.generateFromRecordScene`: Concrete Scene Graphs
  pairing $G_C$ with typed node attributes $\varrho_C$, structure-preserving morphisms, and
  bidirectional Scene Graph Generation bridges with `ConcreteTrafficScene`.
- `Papers.arxiv_2511_14430.ConcreteSceneGraph.Satisfies`,
  `Papers.arxiv_2511_14430.ConcreteSceneGraph.SatisfiesAt`,
  `Papers.arxiv_2511_14430.ConcreteSceneGraph.SatisfiesPointed`,
  `Papers.arxiv_2511_14430.ConcreteSceneGraph.satisfies_iff_exists_embedding`,
  `Papers.arxiv_2511_14430.ConcreteSceneGraph.satisfiesAt_iff_exists_embedding_mem`:
  subgraph-isomorphism satisfaction $\mathrm{CSG} \vDash \mathrm{ASG}$, ego-anchored and pointed
  refinements, quiver-embedding equivalences, isomorphism invariance, and monotonicity.
- `Papers.arxiv_2511_14430.DirectedHeteroGraph.instFintypeEmbedding`,
  `Papers.arxiv_2511_14430.DirectedHeteroGraph.AtMostOneIsoSubgraph`,
  `Papers.arxiv_2511_14430.DirectedHeteroGraph.subsingleton_embedding_iff`: constructive
  `Fintype` and `DecidableEq` instances on `G_A.Embedding G_C` and exact characterization of
  `Subsingleton (G_A.Embedding G_C)`.
- `Papers.arxiv_2511_14430.checkIsomorphismVF2`,
  `Papers.arxiv_2511_14430.sgComparisonWith`,
  `Papers.arxiv_2511_14430.sgComparison`,
  `Papers.arxiv_2511_14430.sgComparisonAt`,
  `Papers.arxiv_2511_14430.sgComparison_eq_true_imp_satisfies`,
  `Papers.arxiv_2511_14430.sgComparison_eq_true_iff_satisfies_of_subsingleton_embedding`,
  `Papers.arxiv_2511_14430.sgComparison_eq_true_iff_satisfies_of_atMostOneIsoSubgraph`:
  Scene Graph comparison procedure, unconditional soundness, and sharp completeness.
- `Papers.arxiv_2511_14430.RuntimeMonitoringCounterexample`,
  `Papers.arxiv_2511_14430.sgComparisonBacktrack`,
  `Papers.arxiv_2511_14430.sgComparisonBacktrackAt`,
  `Papers.arxiv_2511_14430.sgComparisonBacktrack_eq_true_iff_satisfies`,
  `Papers.arxiv_2511_14430.sgComparisonBacktrackAt_eq_true_iff_satisfiesAt`: three-vehicle
  city-speed ($\le 30\,\mathrm{km/h}$) non-rigidity counterexample and unconditional finite
  backtracking monitor.

## Source correspondence

- `sections/rm_asg.tex` (Section 4, lines 11–18): `ConcreteSceneGraph`,
  `ConcreteSceneGraph.toTrafficScene`, `ConcreteSceneGraph.ofTrafficScene`,
  `ConcreteSceneGraph.generateFromRecordScene`.
- `sections/rm_asg.tex` (Section 4, lines 28–37): `ConcreteSceneGraph.Satisfies`,
  `ConcreteSceneGraph.SatisfiesAt`, `ConcreteSceneGraph.SatisfiesPointed`,
  `ConcreteSceneGraph.satisfies_iff_exists_embedding`,
  `ConcreteSceneGraph.satisfiesAt_iff_exists_embedding_mem`.
- `sections/rm_asg.tex` (Section 4, Algorithm 1, lines 38–80):
  `DirectedHeteroGraph.AtMostOneIsoSubgraph`, `DirectedHeteroGraph.subsingleton_embedding_iff`,
  `checkIsomorphismVF2`, `getMappedAttributeValues`, `checkIfPredicateSatisfied`,
  `sgComparisonWith`, `sgComparison`, `sgComparisonAt`, `sgComparisonBacktrack`,
  `sgComparisonBacktrackAt`.
- `sections/nhtsa_scenarios.tex` (Section 3, line 10) and `sections/rm_asg.tex`
  (lines 46, 52): `RuntimeMonitoringCounterexample`.
-/

public section

namespace Papers.arxiv_2511_14430
open scoped FirstOrder.MSLanguage

/-! ### 1. Concrete Scene Graphs and Scene Graph Generation Bridge -/

section ConcreteSceneGraphDef
universe uV uH

/-- Concrete Scene Graph $CSG : G_C$ pairing a directed heterogeneous multigraph `graph` ($G_C$)
with typed node attribute representations `attrs` ($\varrho_C$). -/
structure ConcreteSceneGraph (OM : ObjectModel) (interp : OM.Interpretation) where
  /-- Underlying directed heterogeneous multigraph $G_C$ of scene entities and spatial relations. -/
  graph : DirectedHeteroGraph.{uV, uH, _, _, _, _, _, _} OM
  /-- Typed object representation $\varrho_C(u)$ stored at each vertex $u$ of `graph`. -/
  attrs : ∀ u : graph.Node, interp.ObjDom (graph.nodeType u)

end ConcreteSceneGraphDef

namespace ConcreteTrafficScene
variable {OM : ObjectModel} {interp : OM.Interpretation} (scene : ConcreteTrafficScene interp)

/-- Subtype of active object identities present in `scene.objClass.Dom`. -/
abbrev ActiveID : Type _ := { id : scene.ID // id ∈ scene.objClass.Dom }

/-- Object class $c \in \mathcal{C}$ assigned to an active identity `u : scene.ActiveID`. -/
@[expose] def activeClass (u : scene.ActiveID) : OM.ObjClass := (scene.objClass u.1).get u.2

@[simp] theorem activeClass_mem (u : scene.ActiveID) :
    scene.activeClass u ∈ scene.objClass u.1 := Part.get_mem u.2

/-- Finiteness of `scene.ActiveID` when membership in `scene.objClass.Dom` is decidable. -/
instance instFintypeActiveID [DecidablePred (· ∈ scene.objClass.Dom)] :
    Fintype scene.ActiveID := Subtype.fintype (· ∈ scene.objClass.Dom)

end ConcreteTrafficScene

namespace ConcreteSceneGraph

section MorphismsAndBridge
variable {OM : ObjectModel} {interp : OM.Interpretation}

private lemma pullbackAttrs_eq_of_obj_eq {G₁ G₂ : DirectedHeteroGraph OM}
    {e₁ e₂ : G₁.Embedding G₂} (hobj : ∀ u : G₁.Node, e₁.obj u = e₂.obj u)
    (ρ : ∀ x : G₂.Node, interp.ObjDom (G₂.nodeType x)) :
    e₁.pullbackAttrs interp ρ = e₂.pullbackAttrs interp ρ := by
  funext u
  change e₁.nodeType_map u ▸ ρ (e₁.obj u) = e₂.nodeType_map u ▸ ρ (e₂.obj u)
  generalize e₁.nodeType_map u = h₁; generalize e₂.nodeType_map u = h₂
  revert h₁; rw [hobj u]; intro _; rfl

/-- Attribute assignment $\varrho_C|_{G'_C}$ restricted to a subgraph `G'_C` of `csg.graph`. -/
@[expose] def subgraphAttrs (csg : ConcreteSceneGraph OM interp) (G'_C : csg.graph.Subgraph)
    (x : G'_C.toGraph.Node) : interp.ObjDom (G'_C.toGraph.nodeType x) := csg.attrs x.1

@[simp, grind =] lemma subgraphAttrs_apply (csg : ConcreteSceneGraph OM interp)
    (G'_C : csg.graph.Subgraph) (x : G'_C.toGraph.Node) :
    csg.subgraphAttrs G'_C x = csg.attrs x.1 := rfl

/-- Attribute-preserving subgraph embedding of Concrete Scene Graphs. -/
structure Embedding (csg₁ csg₂ : ConcreteSceneGraph OM interp)
    extends csg₁.graph.Embedding csg₂.graph where
  /-- Pullback of `csg₂.attrs` along `toEmbedding` equals `csg₁.attrs`. -/
  attrs_map : toEmbedding.pullbackAttrs interp csg₂.attrs = csg₁.attrs

namespace Embedding
variable {csg₁ csg₂ csg₃ : ConcreteSceneGraph OM interp}

@[ext (iff := false)]
theorem ext {e₁ e₂ : csg₁.Embedding csg₂} (h : e₁.toEmbedding = e₂.toEmbedding) : e₁ = e₂ := by
  cases e₁; cases e₂; congr

@[simp, grind =] lemma pullbackAttrs_toEmbedding (e : csg₁.Embedding csg₂) :
    e.toEmbedding.pullbackAttrs interp csg₂.attrs = csg₁.attrs := e.attrs_map

/-- Identity Concrete Scene Graph embedding. -/
@[expose, refl] def refl (csg : ConcreteSceneGraph OM interp) : csg.Embedding csg where
  toEmbedding := DirectedHeteroGraph.Embedding.refl csg.graph; attrs_map := by rfl

@[simp, grind =] lemma refl_toEmbedding (csg : ConcreteSceneGraph OM interp) :
    (refl csg).toEmbedding = DirectedHeteroGraph.Embedding.refl csg.graph := rfl

/-- Composition of Concrete Scene Graph embeddings (`e₁` followed by `e₂`). -/
@[expose, trans] def trans (e₁ : csg₁.Embedding csg₂) (e₂ : csg₂.Embedding csg₃) :
    csg₁.Embedding csg₃ where
  toEmbedding := e₁.toEmbedding.trans e₂.toEmbedding
  attrs_map := by rw [DirectedHeteroGraph.Embedding.pullbackAttrs_trans, e₂.attrs_map, e₁.attrs_map]

@[simp, grind =] lemma trans_toEmbedding (e₁ : csg₁.Embedding csg₂) (e₂ : csg₂.Embedding csg₃) :
    (e₁.trans e₂).toEmbedding = e₁.toEmbedding.trans e₂.toEmbedding := rfl

end Embedding

/-- Typed isomorphism between Concrete Scene Graphs preserving `attrs`. -/
structure Iso (csg₁ csg₂ : ConcreteSceneGraph OM interp)
    extends csg₁.graph.Iso csg₂.graph where
  /-- Pullback of `csg₂.attrs` along `toIso.toEmbedding` equals `csg₁.attrs`. -/
  attrs_map : toIso.toEmbedding.pullbackAttrs interp csg₂.attrs = csg₁.attrs

namespace Iso
variable {csg₁ csg₂ csg₃ : ConcreteSceneGraph OM interp}

@[ext (iff := false)]
theorem ext {e₁ e₂ : csg₁.Iso csg₂} (h : e₁.toIso = e₂.toIso) : e₁ = e₂ := by
  cases e₁; cases e₂; congr

@[simp, grind =] lemma pullbackAttrs_toEmbedding (e : csg₁.Iso csg₂) :
    e.toIso.toEmbedding.pullbackAttrs interp csg₂.attrs = csg₁.attrs := e.attrs_map

/-- Underlying attribute-preserving Concrete Scene Graph embedding of an isomorphism. -/
@[expose] def toCSGEmbedding (e : csg₁.Iso csg₂) : csg₁.Embedding csg₂ where
  toEmbedding := e.toIso.toEmbedding; attrs_map := e.attrs_map

@[simp, grind =] lemma toCSGEmbedding_toEmbedding (e : csg₁.Iso csg₂) :
    e.toCSGEmbedding.toEmbedding = e.toIso.toEmbedding := rfl

/-- Identity Concrete Scene Graph isomorphism. -/
@[expose, refl] def refl (csg : ConcreteSceneGraph OM interp) : csg.Iso csg where
  toIso := DirectedHeteroGraph.Iso.refl csg.graph; attrs_map := by rfl

@[simp, grind =] lemma refl_toIso (csg : ConcreteSceneGraph OM interp) :
    (refl csg).toIso = DirectedHeteroGraph.Iso.refl csg.graph := rfl

/-- Inverse of a Concrete Scene Graph isomorphism. -/
@[expose, symm] def symm (e : csg₁.Iso csg₂) : csg₂.Iso csg₁ where
  toIso := e.toIso.symm
  attrs_map := by
    rw [← e.attrs_map]
    have h := e.toIso.symm.pullbackAttrs_symm_trans
      (DirectedHeteroGraph.Embedding.refl csg₂.graph) interp csg₂.attrs
    have hcongr : (e.toIso.symm.symm.toEmbedding.trans
        (DirectedHeteroGraph.Embedding.refl csg₂.graph)).pullbackAttrs interp csg₂.attrs =
        e.toIso.toEmbedding.pullbackAttrs interp csg₂.attrs :=
      pullbackAttrs_eq_of_obj_eq (fun _ ↦ rfl) csg₂.attrs
    rw [← hcongr, DirectedHeteroGraph.Embedding.pullbackAttrs_def]; exact h

@[simp, grind =] lemma symm_toIso (e : csg₁.Iso csg₂) : e.symm.toIso = e.toIso.symm := rfl

/-- Composition of Concrete Scene Graph isomorphisms (`e₁` followed by `e₂`). -/
@[expose, trans] def trans (e₁ : csg₁.Iso csg₂) (e₂ : csg₂.Iso csg₃) : csg₁.Iso csg₃ where
  toIso := e₁.toIso.trans e₂.toIso
  attrs_map := by
    have htrans : (e₁.toIso.trans e₂.toIso).toEmbedding =
        e₁.toIso.toEmbedding.trans e₂.toIso.toEmbedding := by ext u v a <;> rfl
    rw [htrans, DirectedHeteroGraph.Embedding.pullbackAttrs_trans, e₂.attrs_map, e₁.attrs_map]

@[simp, grind =] lemma trans_toIso (e₁ : csg₁.Iso csg₂) (e₂ : csg₂.Iso csg₃) :
    (e₁.trans e₂).toIso = e₁.toIso.trans e₂.toIso := rfl

end Iso

/-- Projects a finite `ConcreteSceneGraph` to its underlying complete `ConcreteTrafficScene`. -/
@[expose] def toTrafficScene (csg : ConcreteSceneGraph OM interp) [Fintype csg.graph.Node] :
    ConcreteTrafficScene interp :=
  ConcreteTrafficScene.ofTotal interp csg.graph.Node csg.graph.nodeType
    (fun u ↦ interp.toAttributeRecord (csg.attrs u))

lemma toTrafficScene_def (csg : ConcreteSceneGraph OM interp) [Fintype csg.graph.Node] :
    csg.toTrafficScene = ConcreteTrafficScene.ofTotal interp csg.graph.Node csg.graph.nodeType
      (fun u ↦ interp.toAttributeRecord (csg.attrs u)) := rfl

/-- Every `ConcreteTrafficScene` induced by a finite `ConcreteSceneGraph` is complete. -/
theorem isComplete_toTrafficScene (csg : ConcreteSceneGraph OM interp) [Fintype csg.graph.Node] :
    csg.toTrafficScene.IsComplete :=
  ConcreteTrafficScene.isComplete_ofTotal interp csg.graph.Node csg.graph.nodeType
    (fun u ↦ interp.toAttributeRecord (csg.attrs u))

/-- Attribute records extracted from `csg.toTrafficScene` agree with `interp.toAttributeRecord`. -/
@[simp, grind =]
theorem toTrafficScene_attributeRecord (csg : ConcreteSceneGraph OM interp)
    [Fintype csg.graph.Node] (u : csg.graph.Node) :
    csg.toTrafficScene.attributeRecord csg.isComplete_toTrafficScene u
      (Part.mem_some (csg.graph.nodeType u)) = interp.toAttributeRecord (csg.attrs u) :=
  ConcreteTrafficScene.ofTotal_attributeRecord interp csg.graph.Node csg.graph.nodeType
    (fun u ↦ interp.toAttributeRecord (csg.attrs u)) u

/-- Every vertex of `csg.graph` belongs to `csg.toTrafficScene.toPFun.Dom`. -/
theorem mem_dom_toTrafficScene_toPFun (csg : ConcreteSceneGraph OM interp)
    [Fintype csg.graph.Node] (u : csg.graph.Node) :
    u ∈ csg.toTrafficScene.toPFun.Dom := by
  rw [ConcreteTrafficScene.dom_toPFun]
  exact Part.dom_iff_mem.mpr ⟨csg.graph.nodeType u, Part.mem_some _⟩

/-- Scene Graph Generation from a complete `ConcreteTrafficScene`, an object-record constructor
`ofRecord`, and a quiver of detected spatial relations on `scene.ActiveID`. -/
@[expose] def ofTrafficScene (scene : ConcreteTrafficScene interp) (hComplete : scene.IsComplete)
    (ofRecord : ∀ {c : OM.ObjClass}, OM.AttributeRecord interp.ValDom c → interp.ObjDom c)
    [q : Quiver scene.ActiveID] (edgeType : ∀ {u v : scene.ActiveID}, (u ⟶ v) → OM.RelType)
    (edge_allowed : ∀ {u v : scene.ActiveID} (e : u ⟶ v),
      OM.allowedRel (edgeType e) (scene.activeClass u) (scene.activeClass v)) :
    ConcreteSceneGraph OM interp where
  graph :=
    { Node := scene.ActiveID
      quiver := q
      nodeType := scene.activeClass
      edgeType := edgeType
      edge_allowed := edge_allowed }
  attrs u := ofRecord (scene.attributeRecord hComplete u.1 (scene.activeClass_mem u))

@[simp, grind =]
lemma ofTrafficScene_attrs (scene : ConcreteTrafficScene interp) (hComplete : scene.IsComplete)
    (ofRecord : ∀ {c : OM.ObjClass}, OM.AttributeRecord interp.ValDom c → interp.ObjDom c)
    [Quiver scene.ActiveID] (edgeType : ∀ {u v : scene.ActiveID}, (u ⟶ v) → OM.RelType)
    (edge_allowed : ∀ {u v : scene.ActiveID} (e : u ⟶ v),
      OM.allowedRel (edgeType e) (scene.activeClass u) (scene.activeClass v))
    (u : scene.ActiveID) :
    (ofTrafficScene scene hComplete ofRecord edgeType edge_allowed).attrs u =
      ofRecord (scene.attributeRecord hComplete u.1 (scene.activeClass_mem u)) := rfl

/-- Round-trip attribute preservation for `ofTrafficScene` when `ofRecord` is a section of
`interp.toAttributeRecord`. -/
theorem ofTrafficScene_toAttributeRecord (scene : ConcreteTrafficScene interp)
    (hComplete : scene.IsComplete)
    (ofRecord : ∀ {c : OM.ObjClass}, OM.AttributeRecord interp.ValDom c → interp.ObjDom c)
    (h_section : ∀ {c : OM.ObjClass} (rec : OM.AttributeRecord interp.ValDom c),
      interp.toAttributeRecord (ofRecord rec) = rec)
    [Quiver scene.ActiveID] (edgeType : ∀ {u v : scene.ActiveID}, (u ⟶ v) → OM.RelType)
    (edge_allowed : ∀ {u v : scene.ActiveID} (e : u ⟶ v),
      OM.allowedRel (edgeType e) (scene.activeClass u) (scene.activeClass v))
    (u : scene.ActiveID) :
    interp.toAttributeRecord
      ((ofTrafficScene scene hComplete ofRecord edgeType edge_allowed).attrs u) =
      scene.attributeRecord hComplete u.1 (scene.activeClass_mem u) :=
  h_section (scene.attributeRecord hComplete u.1 (scene.activeClass_mem u))

/-- Scene Graph Generation from a complete `ConcreteTrafficScene` and a binary spatial relation
detector `relPred` over $\mathcal{E}$. -/
@[expose]
def generateFromScene (scene : ConcreteTrafficScene interp) (hComplete : scene.IsComplete)
    (ofRecord : ∀ {c : OM.ObjClass}, OM.AttributeRecord interp.ValDom c → interp.ObjDom c)
    (relPred : scene.ActiveID → scene.ActiveID → OM.RelType → Prop)
    (rel_allowed : ∀ {u v : scene.ActiveID} {r : OM.RelType},
      relPred u v r → OM.allowedRel r (scene.activeClass u) (scene.activeClass v)) :
    ConcreteSceneGraph OM interp :=
  let q : Quiver scene.ActiveID := ⟨fun u v ↦ { r : OM.RelType // relPred u v r }⟩
  @ofTrafficScene OM interp scene hComplete ofRecord q (fun e ↦ e.1) (fun e ↦ rel_allowed e.2)

end MorphismsAndBridge

section RecordSceneBridge
universe uC uT uA uF uR uE uD
variable {OM : ObjectModel.{uC, uT, uA, uF, uR, uE}} {ValDom : OM.BasicType → Type (max uA uD)}
  {msStruct : OM.lang.MSStructure (Sum.elim (OM.AttributeRecord ValDom) ValDom)}

/-- Canonical Scene Graph Generation over `ObjectModel.Interpretation.ofAttributeRecords`. -/
@[expose] def generateFromRecordScene
    (scene : ConcreteTrafficScene
      (ObjectModel.Interpretation.ofAttributeRecords OM ValDom msStruct))
    (hComplete : scene.IsComplete)
    (relPred : scene.ActiveID → scene.ActiveID → OM.RelType → Prop)
    (rel_allowed : ∀ {u v : scene.ActiveID} {r : OM.RelType},
      relPred u v r → OM.allowedRel r (scene.activeClass u) (scene.activeClass v)) :
    ConcreteSceneGraph OM (ObjectModel.Interpretation.ofAttributeRecords OM ValDom msStruct) :=
  generateFromScene scene hComplete id relPred rel_allowed

/-- Finiteness of vertices of `generateFromRecordScene` when active-domain membership is
decidable. -/
instance instFintypeGenerateFromRecordSceneNode
    (scene : ConcreteTrafficScene
      (ObjectModel.Interpretation.ofAttributeRecords OM ValDom msStruct))
    [DecidablePred (· ∈ scene.objClass.Dom)] (hComplete : scene.IsComplete)
    (relPred : scene.ActiveID → scene.ActiveID → OM.RelType → Prop)
    (rel_allowed : ∀ {u v : scene.ActiveID} {r : OM.RelType},
      relPred u v r → OM.allowedRel r (scene.activeClass u) (scene.activeClass v)) :
    Fintype (generateFromRecordScene scene hComplete relPred rel_allowed).graph.Node :=
  scene.instFintypeActiveID

@[simp, grind =]
theorem generateFromRecordScene_attrs
    (scene : ConcreteTrafficScene
      (ObjectModel.Interpretation.ofAttributeRecords OM ValDom msStruct))
    (hComplete : scene.IsComplete)
    (relPred : scene.ActiveID → scene.ActiveID → OM.RelType → Prop)
    (rel_allowed : ∀ {u v : scene.ActiveID} {r : OM.RelType},
      relPred u v r → OM.allowedRel r (scene.activeClass u) (scene.activeClass v))
    (u : scene.ActiveID) :
    (generateFromRecordScene scene hComplete relPred rel_allowed).attrs u =
      scene.attributeRecord hComplete u.1 (scene.activeClass_mem u) := rfl

/-- Converting `generateFromRecordScene` back to a `ConcreteTrafficScene` preserves every active
entity's `AttributeRecord`. -/
theorem toTrafficScene_generateFromRecordScene_attributeRecord
    (scene : ConcreteTrafficScene
      (ObjectModel.Interpretation.ofAttributeRecords OM ValDom msStruct))
    [DecidablePred (· ∈ scene.objClass.Dom)] (hComplete : scene.IsComplete)
    (relPred : scene.ActiveID → scene.ActiveID → OM.RelType → Prop)
    (rel_allowed : ∀ {u v : scene.ActiveID} {r : OM.RelType},
      relPred u v r → OM.allowedRel r (scene.activeClass u) (scene.activeClass v))
    (u : scene.ActiveID) :
    (generateFromRecordScene scene hComplete relPred rel_allowed).toTrafficScene.attributeRecord
      (generateFromRecordScene scene hComplete relPred rel_allowed).isComplete_toTrafficScene u
      (Part.mem_some (scene.activeClass u)) =
      scene.attributeRecord hComplete u.1 (scene.activeClass_mem u) :=
  (generateFromRecordScene scene hComplete relPred rel_allowed).toTrafficScene_attributeRecord u

/-- Canonical round-trip isomorphism between a finite `ConcreteSceneGraph` over
`ofAttributeRecords` and the `ConcreteSceneGraph` reconstructed from `csg.toTrafficScene`. -/
@[expose] def ofToTrafficSceneIso
    (csg : ConcreteSceneGraph OM
      (ObjectModel.Interpretation.ofAttributeRecords OM ValDom msStruct))
    [Fintype csg.graph.Node] :
    let q : Quiver csg.toTrafficScene.ActiveID :=
      ⟨fun u v ↦ Quiver.Hom (V := csg.graph.Node) u.1 v.1⟩
    (@ofTrafficScene OM _ csg.toTrafficScene csg.isComplete_toTrafficScene id q
      (fun e ↦ csg.graph.edgeType e) (fun e ↦ csg.graph.edge_allowed e)).Iso csg :=
  let q : Quiver csg.toTrafficScene.ActiveID :=
    ⟨fun u v ↦ Quiver.Hom (V := csg.graph.Node) u.1 v.1⟩
  { toIso :=
      { nodeEquiv :=
          { toFun := fun u ↦ u.1
            invFun := fun x ↦ ⟨x, csg.mem_dom_toTrafficScene_toPFun x⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ rfl }
        edgeEquiv := fun _ _ ↦ Equiv.refl _
        nodeType_map := fun _ ↦ rfl
        edgeType_map := fun _ ↦ rfl }
    attrs_map := by let _ := q; rfl }

end RecordSceneBridge

/-! ### 2. Satisfaction Relation $\mathrm{CSG} \vDash \mathrm{ASG}$ -/

section Satisfaction
variable {OM : ObjectModel} {interp : OM.Interpretation}

/-- Concrete Scene Graph satisfaction $\mathrm{CSG} \vDash \mathrm{ASG}$: there exists a subgraph
$G'_C$ of `csg.graph` and a typed graph isomorphism $\iota : G'_C \cong G_A$ whose matched concrete
object attributes satisfy all predicate formulas in `asg.preds`. -/
@[expose]
def Satisfies (csg : ConcreteSceneGraph OM interp) (asg : AbstractSceneGraph OM) : Prop :=
  ∃ (G'_C : csg.graph.Subgraph) (iso : G'_C.toGraph.Iso asg.graph),
    asg.SatisfiesAttrs interp
      (fun u ↦ iso.symm.nodeType_map u ▸ csg.attrs (iso.symm.nodeEquiv u).1)

lemma satisfies_def (csg : ConcreteSceneGraph OM interp) (asg : AbstractSceneGraph OM) :
    csg.Satisfies asg ↔
      ∃ (G'_C : csg.graph.Subgraph) (iso : G'_C.toGraph.Iso asg.graph),
        asg.SatisfiesAttrs interp
          (fun u ↦ iso.symm.nodeType_map u ▸ csg.attrs (iso.symm.nodeEquiv u).1) := by rfl

/-- Ego-anchored satisfaction requiring the Automated Driving Function vertex `ego` to lie in the
matched concrete subgraph $G'_C$. -/
@[expose] def SatisfiesAt (csg : ConcreteSceneGraph OM interp) (ego : csg.graph.Node)
    (asg : AbstractSceneGraph OM) : Prop :=
  ∃ G'_C : csg.graph.Subgraph, ego ∈ G'_C.verts ∧
    ∃ iso : G'_C.toGraph.Iso asg.graph,
      asg.SatisfiesAttrs interp
        (fun u ↦ iso.symm.nodeType_map u ▸ csg.attrs (iso.symm.nodeEquiv u).1)

lemma satisfiesAt_def (csg : ConcreteSceneGraph OM interp) (ego : csg.graph.Node)
    (asg : AbstractSceneGraph OM) :
    csg.SatisfiesAt ego asg ↔
      ∃ G'_C : csg.graph.Subgraph, ego ∈ G'_C.verts ∧
        ∃ iso : G'_C.toGraph.Iso asg.graph,
          asg.SatisfiesAttrs interp
            (fun u ↦ iso.symm.nodeType_map u ▸ csg.attrs (iso.symm.nodeEquiv u).1) := by rfl

/-- Pointed satisfaction anchoring abstract vertex `egoA` of `asg.graph` to `egoC` of
`csg.graph`. -/
@[expose] def SatisfiesPointed (csg : ConcreteSceneGraph OM interp) (egoC : csg.graph.Node)
    (asg : AbstractSceneGraph OM) (egoA : asg.graph.Node) : Prop :=
  ∃ emb : asg.graph.Embedding csg.graph, emb.obj egoA = egoC ∧
    asg.SatisfiesAttrs interp (emb.pullbackAttrs interp csg.attrs)

lemma satisfiesPointed_def (csg : ConcreteSceneGraph OM interp) (egoC : csg.graph.Node)
    (asg : AbstractSceneGraph OM) (egoA : asg.graph.Node) :
    csg.SatisfiesPointed egoC asg egoA ↔
      ∃ emb : asg.graph.Embedding csg.graph, emb.obj egoA = egoC ∧
        asg.SatisfiesAttrs interp (emb.pullbackAttrs interp csg.attrs) := by rfl

private lemma rangeSubgraphIso_symm_val_eq {G₁ G₂ : DirectedHeteroGraph OM}
    (emb : G₁.Embedding G₂) (u : G₁.Node) :
    (emb.rangeSubgraphIso.symm.nodeEquiv u).1 = emb.obj u := by
  have h := emb.rangeSubgraphIso.nodeEquiv.symm_apply_apply ⟨emb.obj u, ⟨u, rfl⟩⟩
  rw [emb.rangeSubgraphIso_nodeEquiv_apply u] at h
  exact congrArg Subtype.val h.symm

/-- Fundamental embedding characterization of $\mathrm{CSG} \vDash \mathrm{ASG}$. -/
theorem satisfies_iff_exists_embedding (csg : ConcreteSceneGraph OM interp)
    (asg : AbstractSceneGraph OM) :
    csg.Satisfies asg ↔
      ∃ emb : asg.graph.Embedding csg.graph,
        asg.SatisfiesAttrs interp (emb.pullbackAttrs interp csg.attrs) := by
  constructor
  · rintro ⟨G'_C, iso, hsat⟩; exact ⟨iso.symm.toEmbedding.trans G'_C.embedding, hsat⟩
  · rintro ⟨emb, hsat⟩
    refine ⟨emb.rangeSubgraph, emb.rangeSubgraphIso, ?_⟩
    have hpull : (emb.rangeSubgraphIso.symm.toEmbedding.trans
        emb.rangeSubgraph.embedding).pullbackAttrs interp csg.attrs =
        emb.pullbackAttrs interp csg.attrs :=
      pullbackAttrs_eq_of_obj_eq (rangeSubgraphIso_symm_val_eq emb) csg.attrs
    change asg.SatisfiesAttrs interp
      ((emb.rangeSubgraphIso.symm.toEmbedding.trans
        emb.rangeSubgraph.embedding).pullbackAttrs interp csg.attrs)
    rwa [hpull]

/-- Embedding characterization of ego-anchored satisfaction `csg.SatisfiesAt ego asg`. -/
theorem satisfiesAt_iff_exists_embedding_mem (csg : ConcreteSceneGraph OM interp)
    (ego : csg.graph.Node) (asg : AbstractSceneGraph OM) :
    csg.SatisfiesAt ego asg ↔
      ∃ emb : asg.graph.Embedding csg.graph, ego ∈ Set.range emb.obj ∧
        asg.SatisfiesAttrs interp (emb.pullbackAttrs interp csg.attrs) := by
  constructor
  · rintro ⟨G'_C, hego, iso, hsat⟩
    refine ⟨iso.symm.toEmbedding.trans G'_C.embedding, ⟨iso.nodeEquiv ⟨ego, hego⟩, ?_⟩, hsat⟩
    exact congrArg Subtype.val (iso.nodeEquiv.symm_apply_apply (⟨ego, hego⟩ : G'_C.toGraph.Node))
  · rintro ⟨emb, hego, hsat⟩
    refine ⟨emb.rangeSubgraph, hego, emb.rangeSubgraphIso, ?_⟩
    have hpull : (emb.rangeSubgraphIso.symm.toEmbedding.trans
        emb.rangeSubgraph.embedding).pullbackAttrs interp csg.attrs =
        emb.pullbackAttrs interp csg.attrs :=
      pullbackAttrs_eq_of_obj_eq (rangeSubgraphIso_symm_val_eq emb) csg.attrs
    change asg.SatisfiesAttrs interp
      ((emb.rangeSubgraphIso.symm.toEmbedding.trans
        emb.rangeSubgraph.embedding).pullbackAttrs interp csg.attrs)
    rwa [hpull]

/-- Model-theoretic characterization of $\mathrm{CSG} \vDash \mathrm{ASG}$ via constant-expansion
models of `asg.toConstantTheory`. -/
theorem satisfies_iff_exists_embedding_models_toConstantTheory
    (csg : ConcreteSceneGraph OM interp) (asg : AbstractSceneGraph OM) :
    csg.Satisfies asg ↔
      ∃ emb : asg.graph.Embedding csg.graph,
        @FirstOrder.MSLanguage.MSTheory.Models _
          (OM.lang.withConstants asg.graph.NodeVar) interp.Carrier
          (FirstOrder.MSLanguage.MSStructure.withConstants
            (L := OM.lang) (asg.graph.valuation interp (emb.pullbackAttrs interp csg.attrs)))
          asg.toConstantTheory := by
  rw [satisfies_iff_exists_embedding]
  exact exists_congr fun emb ↦
    asg.satisfiesAttrs_iff_models_toConstantTheory interp (emb.pullbackAttrs interp csg.attrs)

/-- Pointed satisfaction implies ego-anchored satisfaction at `egoC`. -/
theorem SatisfiesPointed.satisfiesAt {csg : ConcreteSceneGraph OM interp}
    {egoC : csg.graph.Node} {asg : AbstractSceneGraph OM} {egoA : asg.graph.Node}
    (h : csg.SatisfiesPointed egoC asg egoA) : csg.SatisfiesAt egoC asg :=
  let ⟨emb, hmap, hsat⟩ := h
  (csg.satisfiesAt_iff_exists_embedding_mem egoC asg).mpr ⟨emb, ⟨egoA, hmap⟩, hsat⟩

/-- Ego-anchored satisfaction holds iff pointed satisfaction holds for some `egoA`. -/
theorem satisfiesAt_iff_exists_satisfiesPointed (csg : ConcreteSceneGraph OM interp)
    (egoC : csg.graph.Node) (asg : AbstractSceneGraph OM) :
    csg.SatisfiesAt egoC asg ↔ ∃ egoA : asg.graph.Node, csg.SatisfiesPointed egoC asg egoA := by
  rw [satisfiesAt_iff_exists_embedding_mem]
  exact ⟨fun ⟨emb, ⟨egoA, hmap⟩, hsat⟩ ↦ ⟨egoA, emb, hmap, hsat⟩,
    fun ⟨egoA, emb, hmap, hsat⟩ ↦ ⟨emb, ⟨egoA, hmap⟩, hsat⟩⟩

/-- Ego-anchored satisfaction implies unpointed Concrete Scene Graph satisfaction. -/
theorem SatisfiesAt.satisfies {csg : ConcreteSceneGraph OM interp} {ego : csg.graph.Node}
    {asg : AbstractSceneGraph OM} (h : csg.SatisfiesAt ego asg) : csg.Satisfies asg :=
  let ⟨G'_C, _, iso, hsat⟩ := h; ⟨G'_C, iso, hsat⟩

/-- Pointed satisfaction implies unpointed Concrete Scene Graph satisfaction. -/
theorem SatisfiesPointed.satisfies {csg : ConcreteSceneGraph OM interp} {egoC : csg.graph.Node}
    {asg : AbstractSceneGraph OM} {egoA : asg.graph.Node}
    (h : csg.SatisfiesPointed egoC asg egoA) : csg.Satisfies asg := h.satisfiesAt.satisfies

/-- Monotonicity of `Satisfies` along an attribute-preserving Concrete Scene Graph embedding. -/
theorem Embedding.satisfies {csg₁ csg₂ : ConcreteSceneGraph OM interp}
    (e : csg₁.Embedding csg₂) {asg : AbstractSceneGraph OM} (h : csg₁.Satisfies asg) :
    csg₂.Satisfies asg := by
  rw [satisfies_iff_exists_embedding] at h ⊢
  obtain ⟨emb, hsat⟩ := h
  refine ⟨emb.trans e.toEmbedding, ?_⟩
  rwa [DirectedHeteroGraph.Embedding.pullbackAttrs_trans, e.attrs_map]

/-- Monotonicity of ego-anchored `SatisfiesAt` along a Concrete Scene Graph embedding. -/
theorem Embedding.satisfiesAt {csg₁ csg₂ : ConcreteSceneGraph OM interp}
    (e : csg₁.Embedding csg₂) {ego : csg₁.graph.Node} {asg : AbstractSceneGraph OM}
    (h : csg₁.SatisfiesAt ego asg) : csg₂.SatisfiesAt (e.obj ego) asg := by
  rw [satisfiesAt_iff_exists_embedding_mem] at h ⊢
  obtain ⟨emb, ⟨u, rfl⟩, hsat⟩ := h
  refine ⟨emb.trans e.toEmbedding, ⟨u, rfl⟩, ?_⟩
  rwa [DirectedHeteroGraph.Embedding.pullbackAttrs_trans, e.attrs_map]

/-- Isomorphism invariance of `Satisfies` under `ConcreteSceneGraph.Iso`. -/
theorem Iso.satisfies_iff {csg₁ csg₂ : ConcreteSceneGraph OM interp}
    (e : csg₁.Iso csg₂) (asg : AbstractSceneGraph OM) :
    csg₁.Satisfies asg ↔ csg₂.Satisfies asg :=
  ⟨e.toCSGEmbedding.satisfies, e.symm.toCSGEmbedding.satisfies⟩

/-- Isomorphism invariance of ego-anchored `SatisfiesAt` under `ConcreteSceneGraph.Iso`. -/
theorem Iso.satisfiesAt_iff {csg₁ csg₂ : ConcreteSceneGraph OM interp}
    (e : csg₁.Iso csg₂) (ego : csg₁.graph.Node) (asg : AbstractSceneGraph OM) :
    csg₁.SatisfiesAt ego asg ↔ csg₂.SatisfiesAt (e.toIso.nodeEquiv ego) asg := by
  refine ⟨e.toCSGEmbedding.satisfiesAt, fun h ↦ ?_⟩
  have h' := e.symm.toCSGEmbedding.satisfiesAt h
  change csg₁.SatisfiesAt (e.toIso.nodeEquiv.symm (e.toIso.nodeEquiv ego)) asg at h'
  rwa [Equiv.symm_apply_apply] at h'

/-- Isomorphism invariance of `Satisfies` under `AbstractSceneGraph.Iso`. -/
theorem satisfies_iff_of_asgIso (csg : ConcreteSceneGraph OM interp)
    {asg₁ asg₂ : AbstractSceneGraph OM} (e : asg₁.Iso asg₂) :
    csg.Satisfies asg₁ ↔ csg.Satisfies asg₂ := by
  rw [satisfies_iff_exists_embedding, satisfies_iff_exists_embedding]
  exact e.exists_embedding_satisfiesAttrs_iff csg.graph interp csg.attrs

/-- Isomorphism invariance of ego-anchored `SatisfiesAt` under `AbstractSceneGraph.Iso`. -/
theorem satisfiesAt_iff_of_asgIso (csg : ConcreteSceneGraph OM interp) (ego : csg.graph.Node)
    {asg₁ asg₂ : AbstractSceneGraph OM} (e : asg₁.Iso asg₂) :
    csg.SatisfiesAt ego asg₁ ↔ csg.SatisfiesAt ego asg₂ := by
  rw [satisfiesAt_iff_exists_embedding_mem, satisfiesAt_iff_exists_embedding_mem]
  exact e.exists_embedding_mem_satisfiesAttrs_iff csg.graph ego interp csg.attrs

/-- Antitonicity of `Satisfies` under predicate-set inclusion $D_2 \subseteq D_1$. -/
theorem satisfies_mono_preds (csg : ConcreteSceneGraph OM interp)
    {G_A : DirectedHeteroGraph OM} {D₁ D₂ : Set (OM.lang.MSFormula G_A.NodeVar)}
    (hD : D₂ ⊆ D₁) (h : csg.Satisfies ⟨G_A, D₁⟩) : csg.Satisfies ⟨G_A, D₂⟩ := by
  rw [satisfies_iff_exists_embedding] at h ⊢
  exact let ⟨emb, hsat⟩ := h; ⟨emb, fun φ hφ ↦ hsat φ (hD hφ)⟩

/-- Antitonicity of ego-anchored `SatisfiesAt` under $D_2 \subseteq D_1$. -/
theorem satisfiesAt_mono_preds (csg : ConcreteSceneGraph OM interp) (ego : csg.graph.Node)
    {G_A : DirectedHeteroGraph OM} {D₁ D₂ : Set (OM.lang.MSFormula G_A.NodeVar)}
    (hD : D₂ ⊆ D₁) (h : csg.SatisfiesAt ego ⟨G_A, D₁⟩) : csg.SatisfiesAt ego ⟨G_A, D₂⟩ := by
  rw [satisfiesAt_iff_exists_embedding_mem] at h ⊢
  exact let ⟨emb, hego, hsat⟩ := h; ⟨emb, hego, fun φ hφ ↦ hsat φ (hD hφ)⟩

end Satisfaction
end ConcreteSceneGraph

/-! ### 3. Constructive Finiteness of Embeddings and Uniqueness Equivalence -/

namespace DirectedHeteroGraph

section FinitenessAndUniqueness
variable {OM : ObjectModel}

/-- Canonical equivalence between typed subgraph embeddings `G_A.Embedding G_C` and subtype-guarded
dependent pairs of vertex maps and arrow maps. -/
@[expose] def Embedding.equivSigmaSubtype (G_A G_C : DirectedHeteroGraph OM) :
    G_A.Embedding G_C ≃
      { p : Σ obj : G_A.Node → G_C.Node, ∀ u v : G_A.Node, (u ⟶ v) → (obj u ⟶ obj v) //
        (∀ u₁ u₂ : G_A.Node, p.1 u₁ = p.1 u₂ → u₁ = u₂) ∧
          (∀ (u v : G_A.Node) (a₁ a₂ : u ⟶ v), p.2 u v a₁ = p.2 u v a₂ → a₁ = a₂) ∧
          (∀ u : G_A.Node, G_C.nodeType (p.1 u) = G_A.nodeType u) ∧
          (∀ (u v : G_A.Node) (e : u ⟶ v), G_C.edgeType (p.2 u v e) = G_A.edgeType e) } where
  toFun emb := ⟨⟨emb.obj, fun u v ↦ @emb.map u v⟩, by
    refine ⟨fun _ _ h ↦ emb.obj_injective h, fun _ _ _ _ h ↦ emb.map_injective h,
      emb.nodeType_map, fun _ _ e ↦ emb.edgeType_map e⟩⟩
  invFun p :=
    { obj := p.1.1
      map := p.1.2 _ _
      obj_injective := by intro _ _ h; exact p.2.1 _ _ h
      map_injective := by intro _ _ _ _ h; exact p.2.2.1 _ _ _ _ h
      nodeType_map := by exact p.2.2.2.1
      edgeType_map := by intro _ _ e; exact p.2.2.2.2 _ _ e }
  left_inv emb := by cases emb; rfl
  right_inv p := by rcases p with ⟨⟨_, _⟩, _⟩; rfl

/-- Decidable equality on `G_A.Embedding G_C` for finite vertex and hom types. -/
instance instDecidableEqEmbedding {G_A G_C : DirectedHeteroGraph OM}
    [Fintype G_A.Node] [DecidableEq G_C.Node]
    [∀ u v : G_A.Node, Fintype (u ⟶ v)] [∀ x y : G_C.Node, DecidableEq (x ⟶ y)] :
    DecidableEq (G_A.Embedding G_C) :=
  (Embedding.equivSigmaSubtype G_A G_C).decidableEq

/-- Constructive `Fintype` instance on `G_A.Embedding G_C` for finite decidable graphs. -/
instance instFintypeEmbedding {G_A G_C : DirectedHeteroGraph OM}
    [Fintype G_A.Node] [DecidableEq G_A.Node] [Fintype G_C.Node] [DecidableEq G_C.Node]
    [∀ u v : G_A.Node, Fintype (u ⟶ v)] [∀ u v : G_A.Node, DecidableEq (u ⟶ v)]
    [∀ x y : G_C.Node, Fintype (x ⟶ y)] [∀ x y : G_C.Node, DecidableEq (x ⟶ y)]
    [DecidableEq OM.ObjClass] [DecidableEq OM.RelType] :
    Fintype (G_A.Embedding G_C) :=
  Fintype.ofEquiv _ (Embedding.equivSigmaSubtype G_A G_C).symm

private lemma Embedding.map_cast_eq {G₁ G₂ : DirectedHeteroGraph OM}
    {f₁ f₂ : G₁.Embedding G₂} (hf : f₁ = f₂) {u v : G₁.Node} {x y : G₂.Node}
    (hu₁ : f₁.obj u = x) (hv₁ : f₁.obj v = y)
    (hu₂ : f₂.obj u = x) (hv₂ : f₂.obj v = y) (a : u ⟶ v) :
    Quiver.Hom.cast hu₁ hv₁ (f₁.map a) = Quiver.Hom.cast hu₂ hv₂ (f₂.map a) := by
  subst hf hu₁ hv₁; rfl

private lemma Iso.edgeEquiv_cast_eq {G₁ G₂ : DirectedHeteroGraph OM}
    {f₁ f₂ : G₁.Iso G₂} (hf : f₁ = f₂) {u v : G₁.Node} {x y : G₂.Node}
    (hu₁ : f₁.nodeEquiv u = x) (hv₁ : f₁.nodeEquiv v = y)
    (hu₂ : f₂.nodeEquiv u = x) (hv₂ : f₂.nodeEquiv v = y) (a : u ⟶ v) :
    Quiver.Hom.cast hu₁ hv₁ (f₁.edgeEquiv u v a) =
      Quiver.Hom.cast hu₂ hv₂ (f₂.edgeEquiv u v a) := by
  subst hf hu₁ hv₁; rfl

/-- `Iso.toEmbedding` is injective. -/
theorem Iso.toEmbedding_injective {G₁ G₂ : DirectedHeteroGraph OM} :
    Function.Injective (@Iso.toEmbedding OM G₁ G₂) := by
  intro e₁ e₂ h
  have h_node : ∀ u : G₁.Node, e₁.nodeEquiv u = e₂.nodeEquiv u := fun u ↦
    congrArg (fun f : G₁.Embedding G₂ ↦ f.obj u) h
  obtain ⟨n₁, m₁, _, _⟩ := e₁; obtain ⟨n₂, m₂, _, _⟩ := e₂
  have hn : n₁ = n₂ := Equiv.ext h_node
  subst hn; congr; funext u v
  exact Equiv.ext fun a ↦ Embedding.map_cast_eq h rfl rfl rfl rfl a

/-- Corestriction of `emb : G_A.Embedding G_C` onto `emb.rangeSubgraph.toGraph`. -/
@[expose] noncomputable def Embedding.toRangeSubgraphIso {G_A G_C : DirectedHeteroGraph OM}
    (emb : G_A.Embedding G_C) : G_A.Iso emb.rangeSubgraph.toGraph :=
  emb.toRangeSubgraphEmbedding.toIsoOfSurjective
    (fun ⟨_, ⟨u, rfl⟩⟩ ↦ ⟨u, rfl⟩)
    (fun u v ⟨e, ⟨u', v', hu', hv', a, ha⟩⟩ ↦ by
      have hu_eq : u' = u := emb.obj_injective hu'
      have hv_eq : v' = v := emb.obj_injective hv'
      subst hu_eq hv_eq
      exact ⟨a, Subtype.ext ((Quiver.Hom.cast_rfl_rfl (emb.map a)).symm.trans ha)⟩)

@[simp] lemma Embedding.toRangeSubgraphIso_trans_embedding {G_A G_C : DirectedHeteroGraph OM}
    (emb : G_A.Embedding G_C) :
    emb.toRangeSubgraphIso.toEmbedding.trans emb.rangeSubgraph.embedding = emb := rfl

private lemma Subgraph.cast_val_cast {G_C : DirectedHeteroGraph OM} {S : G_C.Subgraph}
    {z₁' z₂' z₁ z₂ : S.toGraph.Node} (h₁ : z₁' = z₁) (h₂ : z₂' = z₂) (f : z₁ ⟶ z₂) :
    Quiver.Hom.cast (congrArg Subtype.val h₁) (congrArg Subtype.val h₂)
      (Quiver.Hom.cast h₁.symm h₂.symm f).1 = f.1 := by subst h₁ h₂; rfl

/-- Every subgraph `S` of `G_C` with `iso : S.toGraph.Iso G_A` equals the range subgraph of
`iso.symm.toEmbedding.trans S.embedding`. -/
theorem Subgraph.eq_rangeSubgraph_of_iso {G_A G_C : DirectedHeteroGraph OM}
    (S : G_C.Subgraph) (iso : S.toGraph.Iso G_A) :
    S = (iso.symm.toEmbedding.trans S.embedding).rangeSubgraph := by
  let emb := iso.symm.toEmbedding.trans S.embedding
  have h_verts : S.verts = emb.rangeSubgraph.verts := by
    ext x; refine ⟨fun hx ↦ ⟨iso.nodeEquiv ⟨x, hx⟩,
      congrArg Subtype.val (iso.nodeEquiv.symm_apply_apply (⟨x, hx⟩ : S.toGraph.Node))⟩, ?_⟩
    rintro ⟨u, rfl⟩; exact (iso.symm.nodeEquiv u).2
  refine Subgraph.ext h_verts (fun {x y} hx hy e ↦ ?_)
  constructor
  · intro he
    let z₁ : S.toGraph.Node := ⟨x, hx⟩; let z₂ : S.toGraph.Node := ⟨y, hy⟩
    let u : G_A.Node := iso.symm.nodeEquiv.symm z₁
    let v : G_A.Node := iso.symm.nodeEquiv.symm z₂
    have hux : iso.symm.nodeEquiv u = z₁ := iso.symm.nodeEquiv.apply_symm_apply z₁
    have hvy : iso.symm.nodeEquiv v = z₂ := iso.symm.nodeEquiv.apply_symm_apply z₂
    let e' : iso.symm.nodeEquiv u ⟶ iso.symm.nodeEquiv v :=
      Quiver.Hom.cast hux.symm hvy.symm (⟨e, he⟩ : z₁ ⟶ z₂)
    let a : u ⟶ v := (iso.symm.edgeEquiv u v).symm e'
    have ha : iso.symm.edgeEquiv u v a = e' := (iso.symm.edgeEquiv u v).apply_symm_apply e'
    refine ⟨u, v, congrArg Subtype.val hux, congrArg Subtype.val hvy, a, ?_⟩
    change Quiver.Hom.cast (congrArg Subtype.val hux) (congrArg Subtype.val hvy)
      (iso.symm.edgeEquiv u v a).1 = e
    rw [ha]; exact Subgraph.cast_val_cast hux hvy (⟨e, he⟩ : z₁ ⟶ z₂)
  · rintro ⟨u, v, hu, hv, a, rfl⟩
    have hmem := (iso.symm.edgeEquiv u v a).2
    change (iso.symm.edgeEquiv u v a).1 ∈
      S.arrows (iso.symm.nodeEquiv u).2 (iso.symm.nodeEquiv v).2 at hmem
    change Quiver.Hom.cast hu hv (iso.symm.edgeEquiv u v a).1 ∈ S.arrows hx hy
    subst hu hv; exact hmem

/-- At-most-one-isomorphic-subgraph condition: at most one subgraph of `G_C` is isomorphic to
`G_A`. -/
@[expose] def AtMostOneIsoSubgraph (G_A G_C : DirectedHeteroGraph OM) : Prop :=
  ∀ S₁ S₂ : G_C.Subgraph,
    Nonempty (S₁.toGraph.Iso G_A) → Nonempty (S₂.toGraph.Iso G_A) → S₁ = S₂

lemma atMostOneIsoSubgraph_def (G_A G_C : DirectedHeteroGraph OM) :
    AtMostOneIsoSubgraph G_A G_C ↔
      ∀ S₁ S₂ : G_C.Subgraph,
        Nonempty (S₁.toGraph.Iso G_A) → Nonempty (S₂.toGraph.Iso G_A) → S₁ = S₂ := Iff.rfl

private def castSubgraphIso {G_C : DirectedHeteroGraph OM} {S₁ S₂ : G_C.Subgraph}
    (h : S₁ = S₂) : S₁.toGraph.Iso S₂.toGraph := h ▸ Iso.refl S₁.toGraph

private lemma castSubgraphIso_trans_embedding {G_C : DirectedHeteroGraph OM}
    {S₁ S₂ : G_C.Subgraph} (h : S₁ = S₂) :
    (castSubgraphIso h).toEmbedding.trans S₂.embedding = S₁.embedding := by cases h; rfl

private lemma subsingleton_iso_of_subsingleton_aut {G₁ G₂ : DirectedHeteroGraph OM}
    [hAut : Subsingleton (G₁.Iso G₁)] : Subsingleton (G₁.Iso G₂) := by
  refine ⟨fun β₁ β₂ ↦ ?_⟩
  have htrans : β₁.trans β₂.symm = β₂.trans β₂.symm := hAut.elim _ _
  have h_node : ∀ u : G₁.Node, β₁.nodeEquiv u = β₂.nodeEquiv u := fun u ↦
    β₂.nodeEquiv.symm.injective (congrArg (fun f : G₁.Iso G₁ ↦ f.nodeEquiv u) htrans)
  obtain ⟨n₁, m₁, nt₁, et₁⟩ := β₁; obtain ⟨n₂, m₂, nt₂, et₂⟩ := β₂
  have hn : n₁ = n₂ := Equiv.ext h_node
  subst hn
  let ι₁ : G₁.Iso G₂ :=
    { nodeEquiv := n₁, edgeEquiv := m₁, nodeType_map := nt₁, edgeType_map := et₁ }
  let ι₂ : G₁.Iso G₂ :=
    { nodeEquiv := n₁, edgeEquiv := m₂, nodeType_map := nt₂, edgeType_map := et₂ }
  have hγ : ι₁.trans ι₂.symm = ι₂.trans ι₂.symm := hAut.elim _ _
  congr; funext u v; refine Equiv.ext fun a ↦ ?_
  exact (ι₂.symm.edgeEquiv (n₁ u) (n₁ v)).injective (Iso.edgeEquiv_cast_eq hγ rfl rfl rfl rfl a)

/-- Exact characterization of embedding uniqueness: `Subsingleton (G_A.Embedding G_C)` holds iff
at most one subgraph of `G_C` is isomorphic to `G_A` and `G_A` is rigid whenever an embedding
exists. -/
theorem subsingleton_embedding_iff (G_A G_C : DirectedHeteroGraph OM) :
    Subsingleton (G_A.Embedding G_C) ↔
      AtMostOneIsoSubgraph G_A G_C ∧
        (Nonempty (G_A.Embedding G_C) → Subsingleton (G_A.Iso G_A)) := by
  constructor
  · intro hSub
    refine ⟨fun S₁ S₂ ⟨iso₁⟩ ⟨iso₂⟩ ↦ ?_, fun ⟨emb⟩ ↦ ⟨fun α₁ α₂ ↦ ?_⟩⟩
    · rw [S₁.eq_rangeSubgraph_of_iso iso₁, S₂.eq_rangeSubgraph_of_iso iso₂]
      exact congrArg Embedding.rangeSubgraph
        (hSub.elim (iso₁.symm.toEmbedding.trans S₁.embedding)
          (iso₂.symm.toEmbedding.trans S₂.embedding))
    · have heq : α₁.toEmbedding.trans emb = α₂.toEmbedding.trans emb := hSub.elim _ _
      have h_node : ∀ u : G_A.Node, α₁.nodeEquiv u = α₂.nodeEquiv u := fun u ↦
        emb.obj_injective (congrArg (fun f : G_A.Embedding G_C ↦ f.obj u) heq)
      obtain ⟨n₁, m₁, _, _⟩ := α₁; obtain ⟨n₂, m₂, _, _⟩ := α₂
      have hn : n₁ = n₂ := Equiv.ext h_node
      subst hn; congr; funext u v
      exact Equiv.ext fun a ↦ emb.map_injective (Embedding.map_cast_eq heq rfl rfl rfl rfl a)
  · rintro ⟨hUnique, hRigid⟩
    refine ⟨fun emb₁ emb₂ ↦ ?_⟩
    have hAut : Subsingleton (G_A.Iso G_A) := hRigid ⟨emb₁⟩
    have hS : emb₁.rangeSubgraph = emb₂.rangeSubgraph :=
      hUnique emb₁.rangeSubgraph emb₂.rangeSubgraph
        ⟨emb₁.toRangeSubgraphIso.symm⟩ ⟨emb₂.toRangeSubgraphIso.symm⟩
    have hSubIso : Subsingleton (G_A.Iso emb₂.rangeSubgraph.toGraph) :=
      subsingleton_iso_of_subsingleton_aut
    let β₁ : G_A.Iso emb₂.rangeSubgraph.toGraph :=
      emb₁.toRangeSubgraphIso.trans (castSubgraphIso hS)
    let β₂ : G_A.Iso emb₂.rangeSubgraph.toGraph := emb₂.toRangeSubgraphIso
    have hβ : β₁ = β₂ := hSubIso.elim β₁ β₂
    have hemb₁ : β₁.toEmbedding.trans emb₂.rangeSubgraph.embedding = emb₁ := by
      have hcomp : β₁.toEmbedding =
          emb₁.toRangeSubgraphIso.toEmbedding.trans (castSubgraphIso hS).toEmbedding := by
        ext u v a <;> rfl
      have hassoc : (emb₁.toRangeSubgraphIso.toEmbedding.trans
          (castSubgraphIso hS).toEmbedding).trans emb₂.rangeSubgraph.embedding =
          emb₁.toRangeSubgraphIso.toEmbedding.trans
            ((castSubgraphIso hS).toEmbedding.trans emb₂.rangeSubgraph.embedding) := by
        ext u v a <;> rfl
      rw [hcomp, hassoc, castSubgraphIso_trans_embedding hS,
        emb₁.toRangeSubgraphIso_trans_embedding]
    rw [← hemb₁, hβ, emb₂.toRangeSubgraphIso_trans_embedding]

/-- For rigid `G_A`, `Subsingleton (G_A.Embedding G_C)` is equivalent to
`AtMostOneIsoSubgraph G_A G_C`. -/
theorem subsingleton_embedding_iff_atMostOneIsoSubgraph (G_A G_C : DirectedHeteroGraph OM)
    [hAut : Subsingleton (G_A.Iso G_A)] :
    Subsingleton (G_A.Embedding G_C) ↔ AtMostOneIsoSubgraph G_A G_C := by
  rw [subsingleton_embedding_iff]; exact ⟨And.left, fun h ↦ ⟨h, fun _ ↦ hAut⟩⟩

end FinitenessAndUniqueness
end DirectedHeteroGraph

/-! ### 4. Scene Graph Comparison Procedure (`sg_comparison`), Soundness, and Completeness -/

section SceneGraphComparison
variable {OM : ObjectModel} {interp : OM.Interpretation}

/-- Subgraph-isomorphism search (`check_isomorphism_VF2`), returning `(true, some emb)` when a
typed subgraph embedding `emb : G_A.Embedding G_C` exists and `(false, none)` otherwise. -/
@[expose] noncomputable def checkIsomorphismVF2 (G_A G_C : DirectedHeteroGraph OM) :
    Bool × Option (G_A.Embedding G_C) := by
  classical
  exact if h : Nonempty (G_A.Embedding G_C) then (true, some (Classical.choice h))
    else (false, none)

/-- Ego-anchored subgraph-isomorphism search returning `(true, some emb)` when a typed embedding
covering `ego : G_C.Node` exists and `(false, none)` otherwise. -/
@[expose]
noncomputable def checkIsomorphismVF2At (G_A G_C : DirectedHeteroGraph OM) (ego : G_C.Node) :
    Bool × Option (G_A.Embedding G_C) := by
  classical
  exact if h : ∃ emb : G_A.Embedding G_C, ego ∈ Set.range emb.obj then (true, some h.choose)
    else (false, none)

@[simp, grind =] theorem checkIsomorphismVF2_fst_eq_true_iff (G_A G_C : DirectedHeteroGraph OM) :
    (checkIsomorphismVF2 G_A G_C).1 = true ↔ Nonempty (G_A.Embedding G_C) := by
  dsimp [checkIsomorphismVF2]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨False.elim, fun hne ↦ False.elim (h hne)⟩

theorem checkIsomorphismVF2_snd_isSome_iff (G_A G_C : DirectedHeteroGraph OM) :
    (checkIsomorphismVF2 G_A G_C).2.isSome ↔ Nonempty (G_A.Embedding G_C) := by
  dsimp [checkIsomorphismVF2]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun hf ↦ (nomatch hf), fun hne ↦ False.elim (h hne)⟩

theorem checkIsomorphismVF2_fst_eq_snd_isSome (G_A G_C : DirectedHeteroGraph OM) :
    (checkIsomorphismVF2 G_A G_C).1 = (checkIsomorphismVF2 G_A G_C).2.isSome := by
  dsimp [checkIsomorphismVF2]; split_ifs <;> rfl

@[simp, grind =] theorem checkIsomorphismVF2At_fst_eq_true_iff (G_A G_C : DirectedHeteroGraph OM)
    (ego : G_C.Node) :
    (checkIsomorphismVF2At G_A G_C ego).1 = true ↔
      ∃ emb : G_A.Embedding G_C, ego ∈ Set.range emb.obj := by
  dsimp [checkIsomorphismVF2At]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨False.elim, fun hne ↦ False.elim (h hne)⟩

theorem checkIsomorphismVF2At_snd_isSome_iff (G_A G_C : DirectedHeteroGraph OM) (ego : G_C.Node) :
    (checkIsomorphismVF2At G_A G_C ego).2.isSome ↔
      ∃ emb : G_A.Embedding G_C, ego ∈ Set.range emb.obj := by
  dsimp [checkIsomorphismVF2At]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun hf ↦ (nomatch hf), fun hne ↦ False.elim (h hne)⟩

theorem checkIsomorphismVF2At_fst_eq_snd_isSome (G_A G_C : DirectedHeteroGraph OM)
    (ego : G_C.Node) :
    (checkIsomorphismVF2At G_A G_C ego).1 = (checkIsomorphismVF2At G_A G_C ego).2.isSome := by
  dsimp [checkIsomorphismVF2At]; split_ifs <;> rfl

/-- Any embedding witness returned by `checkIsomorphismVF2At` contains `ego` in its image. -/
theorem checkIsomorphismVF2At_mem_range {G_A G_C : DirectedHeteroGraph OM} {ego : G_C.Node}
    {emb : G_A.Embedding G_C} (h : (checkIsomorphismVF2At G_A G_C ego).2 = some emb) :
    ego ∈ Set.range emb.obj := by
  dsimp [checkIsomorphismVF2At] at h; split_ifs at h with hex; cases h; exact hex.choose_spec

/-- Extracts matched concrete attribute representations along `emb`
(`get_mapped_attribute_values`). -/
@[expose] def getMappedAttributeValues {G_A : DirectedHeteroGraph OM}
    (csg : ConcreteSceneGraph OM interp) (emb : G_A.Embedding csg.graph) :
    ∀ u : G_A.Node, interp.ObjDom (G_A.nodeType u) := emb.pullbackAttrs interp csg.attrs

lemma getMappedAttributeValues_def {G_A : DirectedHeteroGraph OM}
    (csg : ConcreteSceneGraph OM interp) (emb : G_A.Embedding csg.graph) :
    getMappedAttributeValues csg emb = emb.pullbackAttrs interp csg.attrs := rfl

@[simp, grind =] lemma getMappedAttributeValues_apply {G_A : DirectedHeteroGraph OM}
    (csg : ConcreteSceneGraph OM interp) (emb : G_A.Embedding csg.graph) (u : G_A.Node) :
    getMappedAttributeValues csg emb u = emb.pullbackAttrs interp csg.attrs u := rfl

/-- Evaluates whether `attr` satisfies a predicate formula `φ` (`check_if_predicate_satisfied`). -/
@[expose] noncomputable def checkIfPredicateSatisfied {G_A : DirectedHeteroGraph OM}
    (interp : OM.Interpretation) (attr : ∀ u : G_A.Node, interp.ObjDom (G_A.nodeType u))
    (φ : OM.lang.MSFormula G_A.NodeVar) : Bool := by
  classical exact decide (φ.Realize (G_A.valuation interp attr))

@[simp, grind =]
theorem checkIfPredicateSatisfied_eq_true_iff {G_A : DirectedHeteroGraph OM}
    (interp : OM.Interpretation) (attr : ∀ u : G_A.Node, interp.ObjDom (G_A.nodeType u))
    (φ : OM.lang.MSFormula G_A.NodeVar) :
    checkIfPredicateSatisfied interp attr φ = true ↔ φ.Realize (G_A.valuation interp attr) := by
  classical dsimp [checkIfPredicateSatisfied]; exact decide_eq_true_iff

theorem checkIfPredicateSatisfied_eq_false_iff {G_A : DirectedHeteroGraph OM}
    (interp : OM.Interpretation) (attr : ∀ u : G_A.Node, interp.ObjDom (G_A.nodeType u))
    (φ : OM.lang.MSFormula G_A.NodeVar) :
    checkIfPredicateSatisfied interp attr φ = false ↔ ¬ φ.Realize (G_A.valuation interp attr) := by
  rw [Bool.eq_false_iff, Ne, checkIfPredicateSatisfied_eq_true_iff]

/-- Sequential early-exit loop checking every formula in `predList` against `attr`. -/
@[expose] noncomputable def checkAllPredicates {G_A : DirectedHeteroGraph OM}
    (interp : OM.Interpretation) (attr : ∀ u : G_A.Node, interp.ObjDom (G_A.nodeType u)) :
    List (OM.lang.MSFormula G_A.NodeVar) → Bool
  | [] => true
  | φ :: rest =>
    if checkIfPredicateSatisfied interp attr φ = false then false
    else checkAllPredicates interp attr rest

@[simp, grind =]
theorem checkAllPredicates_eq_true_iff {G_A : DirectedHeteroGraph OM}
    (interp : OM.Interpretation) (attr : ∀ u : G_A.Node, interp.ObjDom (G_A.nodeType u))
    (predList : List (OM.lang.MSFormula G_A.NodeVar)) :
    checkAllPredicates interp attr predList = true ↔
      ∀ φ ∈ predList, φ.Realize (G_A.valuation interp attr) := by
  induction predList with
  | nil => simp [checkAllPredicates]
  | cons φ rest ih =>
    change (if checkIfPredicateSatisfied interp attr φ = false then false
      else checkAllPredicates interp attr rest) = true ↔ _
    split_ifs with hfalse
    · rw [checkIfPredicateSatisfied_eq_false_iff] at hfalse
      exact ⟨False.elim, fun hall ↦ False.elim (hfalse (hall φ List.mem_cons_self))⟩
    · have htrue : φ.Realize (G_A.valuation interp attr) :=
        (checkIfPredicateSatisfied_eq_true_iff interp attr φ).mp
          (Bool.eq_true_of_not_eq_false hfalse)
      rw [ih, List.forall_mem_cons]; exact ⟨fun hrest ↦ ⟨htrue, hrest⟩, And.right⟩

theorem checkAllPredicates_eq_false_iff {G_A : DirectedHeteroGraph OM}
    (interp : OM.Interpretation) (attr : ∀ u : G_A.Node, interp.ObjDom (G_A.nodeType u))
    (predList : List (OM.lang.MSFormula G_A.NodeVar)) :
    checkAllPredicates interp attr predList = false ↔
      ∃ φ ∈ predList, ¬ φ.Realize (G_A.valuation interp attr) := by
  rw [Bool.eq_false_iff, Ne, checkAllPredicates_eq_true_iff]; push Not; rfl

/-- Scene Graph comparison parameterized by an arbitrary subgraph-embedding selector `vf2`. -/
@[expose] noncomputable def sgComparisonWith (csg : ConcreteSceneGraph OM interp)
    (asg : AbstractSceneGraph OM) (vf2 : Option (asg.graph.Embedding csg.graph))
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar)) : Bool :=
  match vf2 with
  | some emb => checkAllPredicates interp (getMappedAttributeValues csg emb) predList
  | none => false

@[simp, grind =] lemma sgComparisonWith_some (csg : ConcreteSceneGraph OM interp)
    (asg : AbstractSceneGraph OM) (emb : asg.graph.Embedding csg.graph)
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar)) :
    sgComparisonWith csg asg (some emb) predList =
      checkAllPredicates interp (getMappedAttributeValues csg emb) predList := rfl

@[simp, grind =] lemma sgComparisonWith_none (csg : ConcreteSceneGraph OM interp)
    (asg : AbstractSceneGraph OM) (predList : List (OM.lang.MSFormula asg.graph.NodeVar)) :
    sgComparisonWith csg asg none predList = false := rfl

/-- Single-witness VF2 Scene Graph comparison procedure (`sg_comparison`). -/
@[expose]
noncomputable def sgComparison (csg : ConcreteSceneGraph OM interp) (asg : AbstractSceneGraph OM)
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar)) : Bool :=
  let res := checkIsomorphismVF2 asg.graph csg.graph
  if res.1 then sgComparisonWith csg asg res.2 predList else false

theorem sgComparison_eq_sgComparisonWith (csg : ConcreteSceneGraph OM interp)
    (asg : AbstractSceneGraph OM) (predList : List (OM.lang.MSFormula asg.graph.NodeVar)) :
    sgComparison csg asg predList =
      sgComparisonWith csg asg (checkIsomorphismVF2 asg.graph csg.graph).2 predList := by
  dsimp [sgComparison]; rw [checkIsomorphismVF2_fst_eq_snd_isSome]
  cases (checkIsomorphismVF2 asg.graph csg.graph).2 <;> rfl

/-- Set-level Scene Graph comparison evaluating `asg.SatisfiesAttrs` directly on the single witness
returned by `checkIsomorphismVF2`. -/
@[expose] noncomputable def sgComparisonSet (csg : ConcreteSceneGraph OM interp)
    (asg : AbstractSceneGraph OM) : Bool := by
  classical
  exact match (checkIsomorphismVF2 asg.graph csg.graph).2 with
    | some emb => decide (asg.SatisfiesAttrs interp (getMappedAttributeValues csg emb))
    | none => false

/-- When `predList` enumerates `asg.preds`, `sgComparison` coincides with `sgComparisonSet`. -/
theorem sgComparison_eq_sgComparisonSet (csg : ConcreteSceneGraph OM interp)
    (asg : AbstractSceneGraph OM) (predList : List (OM.lang.MSFormula asg.graph.NodeVar))
    (hpreds : {φ | φ ∈ predList} = asg.preds) :
    sgComparison csg asg predList = sgComparisonSet csg asg := by
  classical
  rw [sgComparison_eq_sgComparisonWith]; dsimp [sgComparisonSet]
  cases (checkIsomorphismVF2 asg.graph csg.graph).2 with
  | none => rfl
  | some emb =>
    apply Bool.eq_iff_iff.mpr
    rw [sgComparisonWith_some, checkAllPredicates_eq_true_iff, decide_eq_true_iff,
      AbstractSceneGraph.satisfiesAttrs_iff, ← hpreds]; rfl

/-- Ego-anchored Scene Graph comparison invoking `checkIsomorphismVF2At`. -/
@[expose]
noncomputable def sgComparisonAt (csg : ConcreteSceneGraph OM interp) (ego : csg.graph.Node)
    (asg : AbstractSceneGraph OM) (predList : List (OM.lang.MSFormula asg.graph.NodeVar)) : Bool :=
  let res := checkIsomorphismVF2At asg.graph csg.graph ego
  if res.1 then sgComparisonWith csg asg res.2 predList else false

theorem sgComparisonAt_eq_sgComparisonWith (csg : ConcreteSceneGraph OM interp)
    (ego : csg.graph.Node) (asg : AbstractSceneGraph OM)
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar)) :
    sgComparisonAt csg ego asg predList =
      sgComparisonWith csg asg (checkIsomorphismVF2At asg.graph csg.graph ego).2 predList := by
  dsimp [sgComparisonAt]; rw [checkIsomorphismVF2At_fst_eq_snd_isSome]
  cases (checkIsomorphismVF2At asg.graph csg.graph ego).2 <;> rfl

/-- Unconditional soundness of `sgComparisonWith` for any candidate witness `vf2`. -/
theorem sgComparisonWith_eq_true_imp_satisfies (csg : ConcreteSceneGraph OM interp)
    (asg : AbstractSceneGraph OM) (vf2 : Option (asg.graph.Embedding csg.graph))
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar))
    (hpreds : asg.preds ⊆ {φ | φ ∈ predList})
    (htrue : sgComparisonWith csg asg vf2 predList = true) : csg.Satisfies asg := by
  cases vf2 with
  | none => cases htrue
  | some emb =>
    rw [sgComparisonWith_some, checkAllPredicates_eq_true_iff] at htrue
    exact (csg.satisfies_iff_exists_embedding asg).mpr ⟨emb, fun φ hφ ↦ htrue φ (hpreds hφ)⟩

/-- Unconditional soundness of `sgComparison`: returning `true` implies `csg.Satisfies asg`. -/
theorem sgComparison_eq_true_imp_satisfies (csg : ConcreteSceneGraph OM interp)
    (asg : AbstractSceneGraph OM) (predList : List (OM.lang.MSFormula asg.graph.NodeVar))
    (hpreds : {φ | φ ∈ predList} = asg.preds)
    (htrue : sgComparison csg asg predList = true) : csg.Satisfies asg := by
  rw [sgComparison_eq_sgComparisonWith] at htrue
  exact sgComparisonWith_eq_true_imp_satisfies csg asg _ predList hpreds.symm.subset htrue

/-- Unconditional soundness of ego-anchored `sgComparisonAt`. -/
theorem sgComparisonAt_eq_true_imp_satisfiesAt (csg : ConcreteSceneGraph OM interp)
    (ego : csg.graph.Node) (asg : AbstractSceneGraph OM)
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar))
    (hpreds : {φ | φ ∈ predList} = asg.preds)
    (htrue : sgComparisonAt csg ego asg predList = true) : csg.SatisfiesAt ego asg := by
  rw [sgComparisonAt_eq_sgComparisonWith] at htrue
  cases h : (checkIsomorphismVF2At asg.graph csg.graph ego).2 with
  | none => rw [h] at htrue; cases htrue
  | some emb =>
    rw [h, sgComparisonWith_some, checkAllPredicates_eq_true_iff] at htrue
    refine (csg.satisfiesAt_iff_exists_embedding_mem ego asg).mpr ⟨emb,
      checkIsomorphismVF2At_mem_range h, fun φ hφ ↦ htrue φ ((Set.ext_iff.mp hpreds φ).mpr hφ)⟩

/-- Sharp completeness of `sgComparisonWith` for any valid VF2 selector under
`Subsingleton (asg.graph.Embedding csg.graph)`. -/
theorem sgComparisonWith_eq_true_iff_satisfies_of_subsingleton_embedding
    (csg : ConcreteSceneGraph OM interp) (asg : AbstractSceneGraph OM)
    [hSub : Subsingleton (asg.graph.Embedding csg.graph)]
    (vf2 : Option (asg.graph.Embedding csg.graph))
    (hvf2 : vf2.isSome ↔ Nonempty (asg.graph.Embedding csg.graph))
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar))
    (hpreds : {φ | φ ∈ predList} = asg.preds) :
    sgComparisonWith csg asg vf2 predList = true ↔ csg.Satisfies asg := by
  refine ⟨sgComparisonWith_eq_true_imp_satisfies csg asg vf2 predList hpreds.symm.subset, ?_⟩
  intro hsat
  obtain ⟨emb₀, hsat₀⟩ := (csg.satisfies_iff_exists_embedding asg).mp hsat
  obtain ⟨emb, rfl⟩ := Option.isSome_iff_exists.mp (hvf2.mpr ⟨emb₀⟩)
  obtain rfl : emb = emb₀ := hSub.elim emb emb₀
  rw [sgComparisonWith_some, checkAllPredicates_eq_true_iff]
  exact fun φ hφ ↦ hsat₀ φ ((Set.ext_iff.mp hpreds φ).mp hφ)

/-- Sharp completeness of `sgComparison` under `Subsingleton (asg.graph.Embedding csg.graph)`. -/
theorem sgComparison_eq_true_iff_satisfies_of_subsingleton_embedding
    (csg : ConcreteSceneGraph OM interp) (asg : AbstractSceneGraph OM)
    [Subsingleton (asg.graph.Embedding csg.graph)]
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar))
    (hpreds : {φ | φ ∈ predList} = asg.preds) :
    sgComparison csg asg predList = true ↔ csg.Satisfies asg := by
  rw [sgComparison_eq_sgComparisonWith]
  exact sgComparisonWith_eq_true_iff_satisfies_of_subsingleton_embedding csg asg
    (checkIsomorphismVF2 asg.graph csg.graph).2
    (checkIsomorphismVF2_snd_isSome_iff asg.graph csg.graph) predList hpreds

/-- Negative verdict completeness under `Subsingleton (asg.graph.Embedding csg.graph)`. -/
theorem sgComparison_eq_false_iff_not_satisfies_of_subsingleton_embedding
    (csg : ConcreteSceneGraph OM interp) (asg : AbstractSceneGraph OM)
    [Subsingleton (asg.graph.Embedding csg.graph)]
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar))
    (hpreds : {φ | φ ∈ predList} = asg.preds) :
    sgComparison csg asg predList = false ↔ ¬ csg.Satisfies asg := by
  rw [Bool.eq_false_iff, Ne,
    sgComparison_eq_true_iff_satisfies_of_subsingleton_embedding csg asg predList hpreds]

/-- Sharp completeness of `sgComparison` under `AtMostOneIsoSubgraph asg.graph csg.graph` whenever
`asg.graph` is rigid (`Subsingleton (asg.graph.Iso asg.graph)`). -/
theorem sgComparison_eq_true_iff_satisfies_of_atMostOneIsoSubgraph
    (csg : ConcreteSceneGraph OM interp) (asg : AbstractSceneGraph OM)
    [Subsingleton (asg.graph.Iso asg.graph)]
    (hUnique : DirectedHeteroGraph.AtMostOneIsoSubgraph asg.graph csg.graph)
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar))
    (hpreds : {φ | φ ∈ predList} = asg.preds) :
    sgComparison csg asg predList = true ↔ csg.Satisfies asg := by
  have _ : Subsingleton (asg.graph.Embedding csg.graph) :=
    (DirectedHeteroGraph.subsingleton_embedding_iff_atMostOneIsoSubgraph
      asg.graph csg.graph).mpr hUnique
  exact sgComparison_eq_true_iff_satisfies_of_subsingleton_embedding csg asg predList hpreds

/-- Negative verdict completeness of `sgComparison` for rigid `asg.graph` under
`AtMostOneIsoSubgraph asg.graph csg.graph`. -/
theorem sgComparison_eq_false_iff_not_satisfies_of_atMostOneIsoSubgraph
    (csg : ConcreteSceneGraph OM interp) (asg : AbstractSceneGraph OM)
    [Subsingleton (asg.graph.Iso asg.graph)]
    (hUnique : DirectedHeteroGraph.AtMostOneIsoSubgraph asg.graph csg.graph)
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar))
    (hpreds : {φ | φ ∈ predList} = asg.preds) :
    sgComparison csg asg predList = false ↔ ¬ csg.Satisfies asg := by
  rw [Bool.eq_false_iff, Ne,
    sgComparison_eq_true_iff_satisfies_of_atMostOneIsoSubgraph csg asg hUnique predList hpreds]

/-- Sharp completeness of ego-anchored `sgComparisonAt` when at most one embedding covers `ego`. -/
theorem sgComparisonAt_eq_true_iff_satisfiesAt_of_subsingleton
    (csg : ConcreteSceneGraph OM interp) (ego : csg.graph.Node) (asg : AbstractSceneGraph OM)
    (hSub : ∀ e₁ e₂ : asg.graph.Embedding csg.graph,
      ego ∈ Set.range e₁.obj → ego ∈ Set.range e₂.obj → e₁ = e₂)
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar))
    (hpreds : {φ | φ ∈ predList} = asg.preds) :
    sgComparisonAt csg ego asg predList = true ↔ csg.SatisfiesAt ego asg := by
  refine ⟨sgComparisonAt_eq_true_imp_satisfiesAt csg ego asg predList hpreds, fun hsat ↦ ?_⟩
  obtain ⟨emb₀, hego₀, hsat₀⟩ := (csg.satisfiesAt_iff_exists_embedding_mem ego asg).mp hsat
  obtain ⟨emb, hemb⟩ := Option.isSome_iff_exists.mp
    ((checkIsomorphismVF2At_snd_isSome_iff asg.graph csg.graph ego).mpr ⟨emb₀, hego₀⟩)
  obtain rfl : emb = emb₀ := hSub emb emb₀ (checkIsomorphismVF2At_mem_range hemb) hego₀
  rw [sgComparisonAt_eq_sgComparisonWith, hemb, sgComparisonWith_some,
    checkAllPredicates_eq_true_iff]
  exact fun φ hφ ↦ hsat₀ φ ((Set.ext_iff.mp hpreds φ).mp hφ)

/-- Sharp completeness of ego-anchored `sgComparisonAt` under `AtMostOneIsoSubgraph` whenever
`asg.graph` is rigid (`Subsingleton (asg.graph.Iso asg.graph)`). -/
theorem sgComparisonAt_eq_true_iff_satisfiesAt_of_atMostOneIsoSubgraph
    (csg : ConcreteSceneGraph OM interp) (ego : csg.graph.Node) (asg : AbstractSceneGraph OM)
    [Subsingleton (asg.graph.Iso asg.graph)]
    (hUnique : DirectedHeteroGraph.AtMostOneIsoSubgraph asg.graph csg.graph)
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar))
    (hpreds : {φ | φ ∈ predList} = asg.preds) :
    sgComparisonAt csg ego asg predList = true ↔ csg.SatisfiesAt ego asg := by
  have hSub : Subsingleton (asg.graph.Embedding csg.graph) :=
    (DirectedHeteroGraph.subsingleton_embedding_iff_atMostOneIsoSubgraph
      asg.graph csg.graph).mpr hUnique
  exact sgComparisonAt_eq_true_iff_satisfiesAt_of_subsingleton csg ego asg
    (fun e₁ e₂ _ _ ↦ hSub.elim e₁ e₂) predList hpreds

/-- Negative verdict completeness of ego-anchored `sgComparisonAt` for rigid `asg.graph` under
`AtMostOneIsoSubgraph`. -/
theorem sgComparisonAt_eq_false_iff_not_satisfiesAt_of_atMostOneIsoSubgraph
    (csg : ConcreteSceneGraph OM interp) (ego : csg.graph.Node) (asg : AbstractSceneGraph OM)
    [Subsingleton (asg.graph.Iso asg.graph)]
    (hUnique : DirectedHeteroGraph.AtMostOneIsoSubgraph asg.graph csg.graph)
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar))
    (hpreds : {φ | φ ∈ predList} = asg.preds) :
    sgComparisonAt csg ego asg predList = false ↔ ¬ csg.SatisfiesAt ego asg := by
  rw [Bool.eq_false_iff, Ne,
    sgComparisonAt_eq_true_iff_satisfiesAt_of_atMostOneIsoSubgraph csg ego asg hUnique
      predList hpreds]

end SceneGraphComparison

/-! ### 5. Unconditional Backtracking Monitor for Finite Scene Graphs -/

section BacktrackingMonitor
variable {OM : ObjectModel} {interp : OM.Interpretation}

/-- Backtracking Scene Graph monitor checking whether any typed subgraph embedding in
`Finset.univ : Finset (asg.graph.Embedding csg.graph)` satisfies `predList`. -/
@[expose] noncomputable def sgComparisonBacktrack (csg : ConcreteSceneGraph OM interp)
    (asg : AbstractSceneGraph OM) [Fintype (asg.graph.Embedding csg.graph)]
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar)) : Bool :=
  decide (∃ emb ∈ (Finset.univ : Finset (asg.graph.Embedding csg.graph)),
    checkAllPredicates interp (getMappedAttributeValues csg emb) predList = true)

/-- Ego-anchored backtracking Scene Graph monitor checking whether any typed subgraph embedding in
`Finset.univ : Finset (asg.graph.Embedding csg.graph)` covers `ego` and satisfies `predList`. -/
@[expose] noncomputable def sgComparisonBacktrackAt (csg : ConcreteSceneGraph OM interp)
    (ego : csg.graph.Node) (asg : AbstractSceneGraph OM)
    [Fintype (asg.graph.Embedding csg.graph)]
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar)) : Bool := by
  classical
  exact decide (∃ emb ∈ (Finset.univ : Finset (asg.graph.Embedding csg.graph)),
    ego ∈ Set.range emb.obj ∧
      checkAllPredicates interp (getMappedAttributeValues csg emb) predList = true)

/-- Unconditional soundness and completeness of `sgComparisonBacktrack` on finite graphs. -/
theorem sgComparisonBacktrack_eq_true_iff_satisfies (csg : ConcreteSceneGraph OM interp)
    (asg : AbstractSceneGraph OM) [Fintype (asg.graph.Embedding csg.graph)]
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar))
    (hpreds : {φ | φ ∈ predList} = asg.preds) :
    sgComparisonBacktrack csg asg predList = true ↔ csg.Satisfies asg := by
  dsimp [sgComparisonBacktrack]
  rw [decide_eq_true_iff, csg.satisfies_iff_exists_embedding asg]
  refine ⟨fun ⟨emb, _, htrue⟩ ↦ ?_, fun ⟨emb, hsat⟩ ↦ ⟨emb, Finset.mem_univ emb, ?_⟩⟩
  · rw [checkAllPredicates_eq_true_iff] at htrue
    exact ⟨emb, fun φ hφ ↦ htrue φ ((Set.ext_iff.mp hpreds φ).mpr hφ)⟩
  · rw [checkAllPredicates_eq_true_iff]
    exact fun φ hφ ↦ hsat φ ((Set.ext_iff.mp hpreds φ).mp hφ)

/-- Unconditional negative-verdict completeness of `sgComparisonBacktrack`. -/
theorem sgComparisonBacktrack_eq_false_iff_not_satisfies (csg : ConcreteSceneGraph OM interp)
    (asg : AbstractSceneGraph OM) [Fintype (asg.graph.Embedding csg.graph)]
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar))
    (hpreds : {φ | φ ∈ predList} = asg.preds) :
    sgComparisonBacktrack csg asg predList = false ↔ ¬ csg.Satisfies asg := by
  rw [Bool.eq_false_iff, Ne, sgComparisonBacktrack_eq_true_iff_satisfies csg asg predList hpreds]

/-- Unconditional soundness and completeness of ego-anchored `sgComparisonBacktrackAt`. -/
theorem sgComparisonBacktrackAt_eq_true_iff_satisfiesAt (csg : ConcreteSceneGraph OM interp)
    (ego : csg.graph.Node) (asg : AbstractSceneGraph OM)
    [Fintype (asg.graph.Embedding csg.graph)]
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar))
    (hpreds : {φ | φ ∈ predList} = asg.preds) :
    sgComparisonBacktrackAt csg ego asg predList = true ↔ csg.SatisfiesAt ego asg := by
  classical
  dsimp [sgComparisonBacktrackAt]
  rw [decide_eq_true_iff, csg.satisfiesAt_iff_exists_embedding_mem ego asg]
  refine ⟨fun ⟨emb, _, hego, htrue⟩ ↦ ?_,
    fun ⟨emb, hego, hsat⟩ ↦ ⟨emb, Finset.mem_univ emb, hego, ?_⟩⟩
  · rw [checkAllPredicates_eq_true_iff] at htrue
    exact ⟨emb, hego, fun φ hφ ↦ htrue φ ((Set.ext_iff.mp hpreds φ).mpr hφ)⟩
  · rw [checkAllPredicates_eq_true_iff]
    exact fun φ hφ ↦ hsat φ ((Set.ext_iff.mp hpreds φ).mp hφ)

/-- Unconditional negative-verdict completeness of ego-anchored `sgComparisonBacktrackAt`. -/
theorem sgComparisonBacktrackAt_eq_false_iff_not_satisfiesAt (csg : ConcreteSceneGraph OM interp)
    (ego : csg.graph.Node) (asg : AbstractSceneGraph OM)
    [Fintype (asg.graph.Embedding csg.graph)]
    (predList : List (OM.lang.MSFormula asg.graph.NodeVar))
    (hpreds : {φ | φ ∈ predList} = asg.preds) :
    sgComparisonBacktrackAt csg ego asg predList = false ↔ ¬ csg.SatisfiesAt ego asg := by
  rw [Bool.eq_false_iff, Ne,
    sgComparisonBacktrackAt_eq_true_iff_satisfiesAt csg ego asg predList hpreds]

end BacktrackingMonitor

/-! ### 6. Braking Concrete Scene Benchmarks and Automotive Non-Rigidity Counterexample -/

namespace BrakingExample

/-- Concrete Scene Graph realizing safe static-obstacle braking over `brakingInterp`. -/
@[expose] def safeBrakingCSG : ConcreteSceneGraph brakingOM brakingInterp where
  graph := brakingGraph.{0}; attrs := safeBrakingAttrs

/-- Concrete Scene Graph violating static-obstacle braking ($a_{\mathrm{ego}} = 1 \ge 0$). -/
@[expose] def nonBrakingCSG : ConcreteSceneGraph brakingOM brakingInterp where
  graph := brakingGraph.{0}; attrs := nonBrakingAttrs

/-- Subsingleton hom-types on `brakingGraph.{0}`. -/
instance instSubsingletonBrakingHom (u v : brakingGraph.{0}.Node) : Subsingleton (u ⟶ v) :=
  ⟨fun a b ↦ by cases u <;> cases v <;> cases a; cases b; rfl⟩

/-- Rigidity of `brakingGraph.{0}`: distinct vertex object classes and subsingleton hom-types. -/
instance instSubsingletonBrakingEmbedding :
    Subsingleton (brakingGraph.{0}.Embedding brakingGraph.{0}) := by
  refine ⟨fun e₁ e₂ ↦ ?_⟩
  have hego : ∀ e : brakingGraph.{0}.Embedding brakingGraph.{0}, e.obj .ego = .ego := fun e ↦ by
    rcases hx : e.obj .ego with _ | _
    · rfl
    · have h := e.nodeType_map .ego; rw [hx] at h; exact nomatch h
  have hobs : ∀ e : brakingGraph.{0}.Embedding brakingGraph.{0},
      e.obj .obstacle = .obstacle := fun e ↦ by
    rcases hx : e.obj .obstacle with _ | _
    · have h := e.nodeType_map .obstacle; rw [hx] at h; exact nomatch h
    · rfl
  have h_obj : ∀ u : BrakingNode, e₁.obj u = e₂.obj u := fun u ↦ by
    cases u
    · exact (hego e₁).trans (hego e₂).symm
    · exact (hobs e₁).trans (hobs e₂).symm
  exact DirectedHeteroGraph.Embedding.ext h_obj (fun _ _ _ ↦ Subsingleton.elim _ _)

/-- `safeBrakingCSG` satisfies `brakingASG.{0}` with ego-anchoring at `.ego`. -/
theorem satisfiesAt_safeBrakingCSG : safeBrakingCSG.SatisfiesAt .ego brakingASG.{0} :=
  (safeBrakingCSG.satisfiesAt_iff_exists_embedding_mem .ego brakingASG.{0}).mpr
    ⟨DirectedHeteroGraph.Embedding.refl brakingGraph.{0}, ⟨.ego, rfl⟩, satisfies_safeBrakingAttrs⟩

/-- `nonBrakingCSG` does not satisfy `brakingASG.{0}`. -/
theorem not_satisfies_nonBrakingCSG : ¬ nonBrakingCSG.Satisfies brakingASG.{0} := by
  rw [nonBrakingCSG.satisfies_iff_exists_embedding brakingASG.{0}]
  rintro ⟨emb, hsat⟩
  have hemb : emb = DirectedHeteroGraph.Embedding.refl brakingGraph.{0} :=
    instSubsingletonBrakingEmbedding.elim _ _
  subst hemb; exact not_satisfies_nonBrakingAttrs hsat

end BrakingExample

namespace RuntimeMonitoringCounterexample
open BrakingExample

/-- Three-vehicle vertex type modeling an ego vehicle following two vehicles in front on a
two-lane city road ($\le 30\,\mathrm{km/h}$). -/
inductive TwoLeadNode : Type
  /-- Automated driving ego-vehicle vertex. -/ | ego : TwoLeadNode
  /-- First leading vehicle in front of `ego` (braking in the ego lane). -/ | leadOne : TwoLeadNode
  /-- Second leading vehicle in front of `ego` (cruising in the adjacent lane). -/
  | leadTwo : TwoLeadNode
  deriving DecidableEq, Repr

/-- `TwoLeadNode` has three elements. -/
instance instFintypeTwoLeadNode : Fintype TwoLeadNode where
  elems := {.ego, .leadOne, .leadTwo}
  complete u := by cases u <;> simp

/-- Directed arrows on `TwoLeadNode`: both `leadOne` and `leadTwo` have an `inFrontOf` arrow to
`ego` in `Type 0`. -/
@[expose] def TwoLeadHom : TwoLeadNode → TwoLeadNode → Type
  | .leadOne, .ego => Unit | .leadTwo, .ego => Unit | _, _ => Empty

/-- Quiver instance on `TwoLeadNode`. -/
instance instQuiverTwoLeadNode : Quiver TwoLeadNode where Hom := TwoLeadHom

/-- Finiteness of `TwoLeadHom u v`. -/
instance instFintypeTwoLeadHom : ∀ u v : TwoLeadNode, Fintype (u ⟶ v)
  | .leadOne, .ego | .leadTwo, .ego => inferInstanceAs (Fintype Unit)
  | .ego, .ego | .ego, .leadOne | .ego, .leadTwo | .leadOne, .leadOne | .leadOne, .leadTwo
  | .leadTwo, .leadOne | .leadTwo, .leadTwo => inferInstanceAs (Fintype Empty)

/-- Decidable equality on `TwoLeadHom u v`. -/
instance instDecidableEqTwoLeadHom : ∀ u v : TwoLeadNode, DecidableEq (u ⟶ v)
  | .leadOne, .ego | .leadTwo, .ego => inferInstanceAs (DecidableEq Unit)
  | .ego, .ego | .ego, .leadOne | .ego, .leadTwo | .leadOne, .leadOne | .leadOne, .leadTwo
  | .leadTwo, .leadOne | .leadTwo, .leadTwo => inferInstanceAs (DecidableEq Empty)

/-- Subsingleton hom-sets on `TwoLeadNode`. -/
instance instSubsingletonTwoLeadHom : ∀ u v : TwoLeadNode, Subsingleton (u ⟶ v)
  | .leadOne, .ego | .leadTwo, .ego => inferInstanceAs (Subsingleton Unit)
  | .ego, .ego | .ego, .leadOne | .ego, .leadTwo | .leadOne, .leadOne | .leadOne, .leadTwo
  | .leadTwo, .leadOne | .leadTwo, .leadTwo => inferInstanceAs (Subsingleton Empty)

/-- Three-vehicle directed heterogeneous multigraph with two `inFrontOf` edges into `ego`. -/
@[expose] def twoLeadGraph : DirectedHeteroGraph brakingOM where
  Node := TwoLeadNode; nodeType _ := .vehicle; edgeType _ := .inFrontOf; edge_allowed _ := trivial

/-- Predicate list requiring both `ego` and `leadOne` to be braking ($a < 0$). -/
@[expose] def twoLeadPredList : List (brakingOM.lang.MSFormula twoLeadGraph.NodeVar) :=
  [ twoLeadGraph.unaryAttrRelFormula .ego FuncSym.getVehAcc PredSym.isBraking,
    twoLeadGraph.unaryAttrRelFormula .leadOne FuncSym.getVehAcc PredSym.isBraking ]

/-- Abstract Scene Graph requiring `ego` and `leadOne` to brake. -/
@[expose] def twoLeadASG : AbstractSceneGraph brakingOM where
  graph := twoLeadGraph; preds := {φ | φ ∈ twoLeadPredList}

/-- Concrete city-road ($\le 30\,\mathrm{km/h}$) attribute valuation: `ego` ($20\,\mathrm{km/h}$,
$a = -2$) and `leadOne` ($15\,\mathrm{km/h}$, $a = -1$) brake while `leadTwo` ($25\,\mathrm{km/h}$,
$a = 0$) cruises steadily. -/
@[expose]
def twoLeadAttrs : ∀ u : twoLeadGraph.Node, brakingInterp.ObjDom (twoLeadGraph.nodeType u)
  | .ego => fun | .vehPos => (0 : ℝ) | .vehVel => (20 : ℝ) | .vehAcc => (-2 : ℝ)
  | .leadOne => fun | .vehPos => (15 : ℝ) | .vehVel => (15 : ℝ) | .vehAcc => (-1 : ℝ)
  | .leadTwo => fun | .vehPos => (18 : ℝ) | .vehVel => (25 : ℝ) | .vehAcc => (0 : ℝ)

/-- Concrete Scene Graph on `twoLeadGraph` with city-speed attributes `twoLeadAttrs`. -/
@[expose] def twoLeadCSG : ConcreteSceneGraph brakingOM brakingInterp where
  graph := twoLeadGraph; attrs := twoLeadAttrs

/-- Constructive `Fintype` on embeddings between `twoLeadASG.graph` and `twoLeadCSG.graph`. -/
instance instFintypeTwoLeadEmbedding : Fintype (twoLeadASG.graph.Embedding twoLeadCSG.graph) :=
  @DirectedHeteroGraph.instFintypeEmbedding brakingOM twoLeadGraph twoLeadGraph
    instFintypeTwoLeadNode (inferInstanceAs (DecidableEq TwoLeadNode))
    instFintypeTwoLeadNode (inferInstanceAs (DecidableEq TwoLeadNode))
    instFintypeTwoLeadHom instDecidableEqTwoLeadHom
    instFintypeTwoLeadHom instDecidableEqTwoLeadHom
    (inferInstanceAs (DecidableEq Class)) (inferInstanceAs (DecidableEq Rel))

private lemma nat_real_mem_Icc (n : ℕ) (h : n ≤ 30) : (n : ℝ) ∈ Set.Icc (0 : ℝ) 30 :=
  ⟨Nat.cast_nonneg n, by rw [← Nat.cast_ofNat (n := 30)]; exact Nat.cast_le.mpr h⟩

/-- Every vehicle in `twoLeadCSG` travels within $[0, 30]\,\mathrm{km/h}$. -/
theorem twoLeadCSG_vel_mem_Icc (u : twoLeadCSG.graph.Node) :
    twoLeadCSG.attrs u .vehVel ∈ Set.Icc (0 : ℝ) 30 := by
  cases u
  · change (20 : ℝ) ∈ _; rw [← Nat.cast_ofNat (n := 20)]; exact nat_real_mem_Icc 20 (by decide)
  · change (15 : ℝ) ∈ _; rw [← Nat.cast_ofNat (n := 15)]; exact nat_real_mem_Icc 15 (by decide)
  · change (25 : ℝ) ∈ _; rw [← Nat.cast_ofNat (n := 25)]; exact nat_real_mem_Icc 25 (by decide)

/-- Nontrivial typed graph automorphism of `twoLeadGraph` swapping `leadOne` and `leadTwo`. -/
@[expose] def swapLeadsIso : twoLeadGraph.Iso twoLeadGraph where
  nodeEquiv :=
    { toFun := fun | .ego => .ego | .leadOne => .leadTwo | .leadTwo => .leadOne
      invFun := fun | .ego => .ego | .leadOne => .leadTwo | .leadTwo => .leadOne
      left_inv := fun u ↦ by cases u <;> rfl
      right_inv := fun u ↦ by cases u <;> rfl }
  edgeEquiv
    | .leadOne, .ego | .leadTwo, .ego => Equiv.refl Unit
    | .ego, .ego | .ego, .leadOne | .ego, .leadTwo | .leadOne, .leadOne | .leadOne, .leadTwo
    | .leadTwo, .leadOne | .leadTwo, .leadTwo => Equiv.refl Empty
  nodeType_map := by intro _; rfl
  edgeType_map := by intro _ _ _; rfl

/-- Embedding witness from `swapLeadsIso` typed between `twoLeadASG` and `twoLeadCSG`. -/
@[expose]
def swapLeadsEmb : twoLeadASG.graph.Embedding twoLeadCSG.graph := swapLeadsIso.toEmbedding

/-- Every typed embedding of `twoLeadGraph` into itself fixes `.ego`. -/
theorem twoLeadGraph_embedding_ego (emb : twoLeadGraph.Embedding twoLeadGraph) :
    emb.obj .ego = .ego := by
  have he : Nonempty (emb.obj .leadOne ⟶ emb.obj .ego) := ⟨emb.map ()⟩
  cases h : emb.obj .ego with
  | ego => rfl
  | leadOne | leadTwo =>
    rw [h] at he; obtain ⟨a⟩ := he; cases h₁ : emb.obj .leadOne <;> rw [h₁] at a <;> exact a.elim

/-- The top subgraph `⊤` is the unique subgraph of `twoLeadGraph` isomorphic to `twoLeadGraph`. -/
theorem eq_top_of_iso_twoLeadGraph (S : twoLeadGraph.Subgraph)
    (iso : S.toGraph.Iso twoLeadGraph) : S = ⊤ := by
  let emb : twoLeadGraph.Embedding twoLeadGraph := iso.symm.toEmbedding.trans S.embedding
  have hego : emb.obj .ego = .ego := twoLeadGraph_embedding_ego emb
  have hfin : Finite TwoLeadNode := inferInstance
  have hsurj : Function.Surjective emb.obj :=
    @Finite.injective_iff_surjective TwoLeadNode hfin emb.obj |>.mp emb.obj_injective
  rw [S.eq_rangeSubgraph_of_iso iso]
  have h_verts : emb.rangeSubgraph.verts = (⊤ : twoLeadGraph.Subgraph).verts := by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ hsurj x⟩
  refine DirectedHeteroGraph.Subgraph.ext h_verts
    (fun {x y} hx hy e ↦ ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩)
  have hmem (hx_ne : x ≠ .ego) (hyeq : y = .ego) : e ∈ emb.rangeSubgraph.arrows hx hy := by
    subst hyeq; obtain ⟨u, hu⟩ := hsurj x
    have hsub : Subsingleton (x ⟶ TwoLeadNode.ego) := instSubsingletonTwoLeadHom x .ego
    cases u with
    | ego => exact False.elim (hx_ne (hu.symm.trans hego))
    | leadOne => exact ⟨.leadOne, .ego, hu, hego, (), hsub.elim _ e⟩
    | leadTwo => exact ⟨.leadTwo, .ego, hu, hego, (), hsub.elim _ e⟩
  cases x <;> cases y <;>
    first | exact e.elim | exact hmem (fun h ↦ nomatch h) rfl

/-- `twoLeadGraph` satisfies `AtMostOneIsoSubgraph` against `twoLeadCSG.graph`. -/
theorem atMostOneIsoSubgraph_twoLead :
    DirectedHeteroGraph.AtMostOneIsoSubgraph twoLeadASG.graph twoLeadCSG.graph := by
  intro S₁ S₂ ⟨iso₁⟩ ⟨iso₂⟩
  rw [eq_top_of_iso_twoLeadGraph S₁ iso₁, eq_top_of_iso_twoLeadGraph S₂ iso₂]

/-- `twoLeadCSG` satisfies `twoLeadASG` with pointed ego-anchoring at `.ego`. -/
theorem satisfiesPointed_twoLeadCSG :
    twoLeadCSG.SatisfiesPointed .ego twoLeadASG .ego := by
  refine ⟨DirectedHeteroGraph.Embedding.refl twoLeadGraph, rfl, fun φ hφ ↦ ?_⟩
  simp only [twoLeadASG, twoLeadPredList, List.mem_cons, List.not_mem_nil, or_false] at hφ
  rcases hφ with rfl | rfl
  · refine (twoLeadGraph.realize_unaryAttrRelFormula brakingInterp twoLeadAttrs _ _ _).mpr ?_
    change (-2 : ℝ) < 0; exact neg_lt_zero.mpr zero_lt_two
  · refine (twoLeadGraph.realize_unaryAttrRelFormula brakingInterp twoLeadAttrs _ _ _).mpr ?_
    change (-1 : ℝ) < 0; exact neg_lt_zero.mpr zero_lt_one

/-- `twoLeadCSG` satisfies `twoLeadASG` with ego-anchoring at `.ego`. -/
theorem satisfiesAt_twoLeadCSG : twoLeadCSG.SatisfiesAt .ego twoLeadASG :=
  satisfiesPointed_twoLeadCSG.satisfiesAt

/-- Evaluating `sgComparisonWith` on the valid ego-fixing VF2 isomorphism `swapLeadsEmb` returns
`false` despite `twoLeadCSG.SatisfiesAt .ego twoLeadASG`. -/
theorem sgComparisonWith_swapLeadsIso_eq_false :
    sgComparisonWith twoLeadCSG twoLeadASG (some swapLeadsEmb) twoLeadPredList = false := by
  change checkAllPredicates brakingInterp
    (getMappedAttributeValues twoLeadCSG swapLeadsIso.toEmbedding) twoLeadPredList = false
  rw [checkAllPredicates_eq_false_iff]
  refine ⟨twoLeadGraph.unaryAttrRelFormula .leadOne FuncSym.getVehAcc PredSym.isBraking,
    List.mem_cons_of_mem _ List.mem_cons_self, fun hreal ↦ ?_⟩
  have hlt := (twoLeadGraph.realize_unaryAttrRelFormula brakingInterp
    (getMappedAttributeValues twoLeadCSG swapLeadsIso.toEmbedding)
    .leadOne FuncSym.getVehAcc PredSym.isBraking).mp hreal
  exact lt_irrefl (0 : ℝ) hlt

/-- Meanwhile, the finite backtracking monitor `sgComparisonBacktrackAt` returns `true` on
`twoLeadCSG` and `twoLeadASG`. -/
theorem sgComparisonBacktrackAt_twoLeadCSG_eq_true :
    sgComparisonBacktrackAt twoLeadCSG .ego twoLeadASG twoLeadPredList = true :=
  (sgComparisonBacktrackAt_eq_true_iff_satisfiesAt twoLeadCSG .ego twoLeadASG
    twoLeadPredList rfl).mpr satisfiesAt_twoLeadCSG

/-- Genuine automotive counterexample showing that `AtMostOneIsoSubgraph` alone (even with
speeds in $[0, 30]\,\mathrm{km/h}$ and ego-anchoring `emb.obj .ego = .ego`) does not prevent a
single VF2 isomorphism witness from returning `false` when $G_A$ admits a nontrivial typed
automorphism. -/
theorem exists_atMostOneIsoSubgraph_satisfies_and_vf2_false :
    (∀ u : twoLeadCSG.graph.Node, twoLeadCSG.attrs u .vehVel ∈ Set.Icc (0 : ℝ) 30) ∧
      DirectedHeteroGraph.AtMostOneIsoSubgraph twoLeadASG.graph twoLeadCSG.graph ∧
      twoLeadCSG.SatisfiesAt .ego twoLeadASG ∧
      twoLeadCSG.Satisfies twoLeadASG ∧
      ∃ emb : twoLeadASG.graph.Embedding twoLeadCSG.graph,
        .ego ∈ Set.range emb.obj ∧
          sgComparisonWith twoLeadCSG twoLeadASG (some emb) twoLeadPredList = false :=
  ⟨twoLeadCSG_vel_mem_Icc, atMostOneIsoSubgraph_twoLead, satisfiesAt_twoLeadCSG,
    satisfiesAt_twoLeadCSG.satisfies, swapLeadsEmb, ⟨.ego, rfl⟩,
    sgComparisonWith_swapLeadsIso_eq_false⟩

end RuntimeMonitoringCounterexample
end Papers.arxiv_2511_14430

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

public import PaperLib.ModelTheory.MultiSorted.WithConstants
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Quiver.Cast
public import Mathlib.Data.PFun
public import TauCeti.Combinatorics.Quiver.Embedding

/-!
# Object Models, Concrete Traffic Scenes, and Abstract Scene Graphs

This module formalizes the foundational syntax and Tarski model-theoretic semantics of Object
Models, Concrete Traffic Scenes, Directed Heterogeneous Multigraphs, and Abstract Scene Graphs for
specifying spatial properties of Automated Driving Functions under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_14430.EntityRole`, `Papers.arxiv_2511_14430.ObjectModel`,
  `Papers.arxiv_2511_14430.ObjectModel.Interpretation`,
  `Papers.arxiv_2511_14430.ObjectModel.Interpretation.ofAttributeRecords`: multi-sorted Object
  Models $OM = (\mathcal{C}, \mathcal{T}, \mathcal{P}, \mathcal{F}, \mathcal{E})$ over combined
  sorts $\mathcal{C} \oplus \mathcal{T}$, with `FirstOrder.MSLanguage.MSStructure` interpretations.
- `Papers.arxiv_2511_14430.ConcreteTrafficScene`,
  `Papers.arxiv_2511_14430.ConcreteTrafficScene.toPFun`,
  `Papers.arxiv_2511_14430.ConcreteTrafficScene.IsComplete`: concrete traffic scenes over finite
  identity sets realizing $\sigma : \mathrm{ID} \rightharpoonup (\mathrm{attr}(\mathcal{C})
  \rightharpoonup \mathcal{D})$ with class uniqueness and basic-type preservation.
- `Papers.arxiv_2511_14430.DirectedHeteroGraph`,
  `Papers.arxiv_2511_14430.DirectedHeteroGraph.Hom`,
  `Papers.arxiv_2511_14430.DirectedHeteroGraph.Embedding`,
  `Papers.arxiv_2511_14430.DirectedHeteroGraph.Iso`,
  `Papers.arxiv_2511_14430.DirectedHeteroGraph.Subgraph`,
  `Papers.arxiv_2511_14430.DirectedHeteroGraph.exists_subgraph_iso_iff_nonempty_embedding`,
  `Papers.arxiv_2511_14430.DirectedHeteroGraph.exists_subgraph_iso_mem_iff_exists_embedding`,
  `Papers.arxiv_2511_14430.DirectedHeteroGraph.exists_subgraph_iso_pointed_iff_exists_embedding`:
  directed heterogeneous multigraphs over $OM$ and subgraph-isomorphism $\leftrightarrow$ quiver
  embedding equivalences (unpointed and ego-anchored).
- `Papers.arxiv_2511_14430.AbstractSceneGraph`,
  `Papers.arxiv_2511_14430.AbstractSceneGraph.toConstantTheory`,
  `Papers.arxiv_2511_14430.AbstractSceneGraph.realize_preds_iff_models_toConstantTheory`,
  `Papers.arxiv_2511_14430.AbstractSceneGraph.Iso`: Abstract Scene Graphs $ASG = (G_A, D)$,
  constant-expansion theory equivalence, unary/binary node formula constructors, and isomorphism
  invariance of satisfaction.
- `Papers.arxiv_2511_14430.BrakingExample.brakingASG`,
  `Papers.arxiv_2511_14430.BrakingExample.satisfies_safeBrakingAttrs`,
  `Papers.arxiv_2511_14430.BrakingExample.not_satisfies_nonBrakingAttrs`: real-valued benchmark
  instance of the static-obstacle braking Abstract Scene Graph over $\mathbb{R}$.

## Source correspondence

- `sections/asgs.tex` (Section 2, Figure 1): `EntityRole`, `ObjectModel`,
  `ObjectModel.Interpretation`, `ConcreteTrafficScene`, `ConcreteTrafficScene.toPFun`,
  `ConcreteTrafficScene.toPFun_class_unique`, `ConcreteTrafficScene.toPFun_hasBasicType`,
  `ConcreteTrafficScene.IsComplete`, `DirectedHeteroGraph`, `AbstractSceneGraph`,
  `AbstractSceneGraph.realize_preds_iff_models_toConstantTheory`, `BrakingExample.brakingASG`.
- `sections/rm_asg.tex` (Section 4, Algorithm 1): `DirectedHeteroGraph.Subgraph`,
  `DirectedHeteroGraph.Iso`, `DirectedHeteroGraph.Embedding`,
  `DirectedHeteroGraph.exists_subgraph_iso_iff_nonempty_embedding`,
  `DirectedHeteroGraph.exists_subgraph_iso_mem_iff_exists_embedding`,
  `DirectedHeteroGraph.exists_subgraph_iso_pointed_iff_exists_embedding`.
- `sections/appendix.tex` (Appendix, Figure 4, Table 1):
  `ObjectModel.allowedRel`.
-/

public section

namespace Papers.arxiv_2511_14430
open scoped FirstOrder.MSLanguage

/-! ### 1. Object Models and Multi-Sorted Semantic Interpretations -/

/-- Domain role distinguishing active traffic participants from traffic environment entities. -/
inductive EntityRole : Type
  /-- Traffic participant interacting within the traffic environment. -/ | participant : EntityRole
  /-- Traffic environment entity representing infrastructure. -/ | environment : EntityRole
  deriving DecidableEq, Repr

/-- `EntityRole` has two elements. -/
instance instFintypeEntityRole : Fintype EntityRole where
  elems := {.participant, .environment}
  complete x := by cases x <;> simp

section ObjectModelDefs

universe uC uT uA uF uR uE uD

/-- Multi-sorted Object Model $OM = (\mathcal{C}, \mathcal{T}, \mathcal{P}, \mathcal{F},
\mathcal{E})$ over object classes and basic attribute types. -/
structure ObjectModel : Type (max uC uT uA uF uR uE + 1) where
  /-- Type $\mathcal{C}$ of object classes. -/ ObjClass : Type uC
  /-- Type $\mathcal{T}$ of basic attribute value sorts. -/ BasicType : Type uT
  /-- Typed attributes $\mathrm{attr}(c)$ of class $c$. -/ Attr : ObjClass → Type uA
  /-- Each object class has finitely many attributes. -/ [attrFintype : ∀ c, Fintype (Attr c)]
  /-- Basic value sort $\mathrm{attrType}(a) \in \mathcal{T}$ of an attribute $a$. -/
  attrType : ∀ {c : ObjClass}, Attr c → BasicType
  /-- Multi-sorted first-order signature encoding $\mathcal{F}$ and $\mathcal{P}$. -/
  lang : FirstOrder.MSLanguage.{uF, uR, max uC uT} (ObjClass ⊕ BasicType)
  /-- Type $\mathcal{E}$ of spatial relationship labels. -/ RelType : Type uE
  /-- Set of allowed spatial relationship triples $(r, c_1, c_2)$. -/
  allowedRels : Set (RelType × ObjClass × ObjClass)
  /-- Classification of each object class as participant or environment. -/
  role : ObjClass → EntityRole := fun _ ↦ .participant

namespace ObjectModel

/-- Compatibility predicate specifying whether $r \in \mathcal{E}$ is allowed on $(c_1, c_2)$. -/
@[expose, reducible] def allowedRel (OM : ObjectModel)
    (r : OM.RelType) (c₁ c₂ : OM.ObjClass) : Prop :=
  (r, c₁, c₂) ∈ OM.allowedRels

@[simp, grind =] lemma allowedRel_iff {OM : ObjectModel} {r : OM.RelType} {c₁ c₂ : OM.ObjClass} :
    OM.allowedRel r c₁ c₂ ↔ (r, c₁, c₂) ∈ OM.allowedRels := Iff.rfl

/-- Finiteness of typed attributes for each object class in an `ObjectModel`. -/
instance instFintypeAttr (OM : ObjectModel.{uC, uT, uA, uF, uR, uE}) (c : OM.ObjClass) :
    Fintype (OM.Attr c) :=
  OM.attrFintype c

/-- Combined multi-sorted sort type $\mathcal{C} \oplus \mathcal{T}$ of object and value sorts. -/
abbrev SortType (OM : ObjectModel.{uC, uT, uA, uF, uR, uE}) : Type (max uC uT) :=
  OM.ObjClass ⊕ OM.BasicType

/-- Total attribute space $\mathrm{attr}(\mathcal{C})$ pairing attributes with object classes. -/
abbrev TotalAttr (OM : ObjectModel.{uC, uT, uA, uF, uR, uE}) : Type (max uC uA) :=
  Σ c : OM.ObjClass, OM.Attr c

/-- Predicate identifying object classes representing traffic participants. -/
@[expose] def IsParticipant (OM : ObjectModel) (c : OM.ObjClass) : Prop := OM.role c = .participant

/-- Predicate identifying object classes representing traffic environment entities. -/
@[expose] def IsEnvironment (OM : ObjectModel) (c : OM.ObjClass) : Prop := OM.role c = .environment

@[simp, grind =] lemma isParticipant_iff {OM : ObjectModel} {c : OM.ObjClass} :
    OM.IsParticipant c ↔ OM.role c = .participant := Iff.rfl
@[simp, grind =] lemma isEnvironment_iff {OM : ObjectModel} {c : OM.ObjClass} :
    OM.IsEnvironment c ↔ OM.role c = .environment := Iff.rfl

/-- Every object class is either a traffic participant or a traffic environment entity. -/
theorem isParticipant_or_isEnvironment (OM : ObjectModel) (c : OM.ObjClass) :
    OM.IsParticipant c ∨ OM.IsEnvironment c := by
  cases h : OM.role c <;> [exact Or.inl h; exact Or.inr h]

/-- No object class is simultaneously a traffic participant and a traffic environment entity. -/
theorem not_isParticipant_and_isEnvironment (OM : ObjectModel) (c : OM.ObjClass) :
    ¬ (OM.IsParticipant c ∧ OM.IsEnvironment c) := by
  rintro ⟨hp, he⟩; rw [IsParticipant] at hp; rw [IsEnvironment, hp] at he; cases he

/-- Total attribute record for an object of class $c$ over `ValDom`. -/
abbrev AttributeRecord (OM : ObjectModel.{uC, uT, uA, uF, uR, uE})
    (ValDom : OM.BasicType → Type uD) (c : OM.ObjClass) : Type (max uA uD) :=
  (a : OM.Attr c) → ValDom (OM.attrType a)

/-- Semantic interpretation of an `ObjectModel`, supplying domains $\mathcal{D}(t)$ for basic types,
object representation carriers per object class with attribute evaluation, and a genuine
multi-sorted `FirstOrder.MSLanguage.MSStructure` interpreting $\mathcal{F}$ and $\mathcal{P}$. -/
structure Interpretation (OM : ObjectModel.{uC, uT, uA, uF, uR, uE}) :
    Type (max uC uT uA uF uR uD + 1) where
  /-- Semantic value domain $\mathcal{D}(t)$ for each basic type $t \in \mathcal{T}$. -/
  ValDom : OM.BasicType → Type uD
  /-- Carrier of object representations for each object class $c \in \mathcal{C}$. -/
  ObjDom : OM.ObjClass → Type uD
  /-- Attribute evaluation extracting the value of $a \in \mathrm{Attr}(c)$ from an object. -/
  evalAttr : ∀ {c : OM.ObjClass}, ObjDom c → (a : OM.Attr c) → ValDom (OM.attrType a)
  /-- Tarski multi-sorted structure interpreting $\mathcal{F}$ and $\mathcal{P}$. -/
  msStruct : OM.lang.MSStructure (Sum.elim ObjDom ValDom)

namespace Interpretation

/-- Canonical `Interpretation` whose object representations are typed attribute records. -/
@[expose] def ofAttributeRecords (OM : ObjectModel.{uC, uT, uA, uF, uR, uE})
    (ValDom : OM.BasicType → Type (max uA uD))
    (msStruct : OM.lang.MSStructure (Sum.elim (OM.AttributeRecord ValDom) ValDom)) :
    Interpretation.{uC, uT, uA, uF, uR, uE, max uA uD} OM where
  ValDom := ValDom
  ObjDom := OM.AttributeRecord ValDom
  evalAttr rec a := rec a
  msStruct := msStruct

@[simp, grind =] lemma ofAttributeRecords_valDom (OM : ObjectModel.{uC, uT, uA, uF, uR, uE})
    (ValDom : OM.BasicType → Type (max uA uD))
    (msStruct : OM.lang.MSStructure (Sum.elim (OM.AttributeRecord ValDom) ValDom)) :
    (ofAttributeRecords OM ValDom msStruct).ValDom = ValDom := rfl
@[simp, grind =] lemma ofAttributeRecords_objDom (OM : ObjectModel.{uC, uT, uA, uF, uR, uE})
    (ValDom : OM.BasicType → Type (max uA uD))
    (msStruct : OM.lang.MSStructure (Sum.elim (OM.AttributeRecord ValDom) ValDom))
    (c : OM.ObjClass) :
    (ofAttributeRecords OM ValDom msStruct).ObjDom c = OM.AttributeRecord ValDom c := rfl
@[simp, grind =] lemma ofAttributeRecords_evalAttr (OM : ObjectModel.{uC, uT, uA, uF, uR, uE})
    (ValDom : OM.BasicType → Type (max uA uD))
    (msStruct : OM.lang.MSStructure (Sum.elim (OM.AttributeRecord ValDom) ValDom))
    {c : OM.ObjClass} (rec : OM.AttributeRecord ValDom c) (a : OM.Attr c) :
    (ofAttributeRecords OM ValDom msStruct).evalAttr rec a = rec a := rfl

end Interpretation

end ObjectModel

end ObjectModelDefs

namespace ObjectModel.Interpretation

section InterpretationAPI

variable {OM : ObjectModel} (interp : OM.Interpretation)

/-- Sort-indexed carrier family mapping `Sum.inl c` to `ObjDom c` and `Sum.inr t` to `ValDom t`. -/
@[expose] def Carrier : OM.SortType → Type _ := Sum.elim interp.ObjDom interp.ValDom

lemma carrier_def : interp.Carrier = Sum.elim interp.ObjDom interp.ValDom := rfl
@[simp, grind =] lemma carrier_inl (c : OM.ObjClass) :
    interp.Carrier (Sum.inl c) = interp.ObjDom c := rfl
@[simp, grind =] lemma carrier_inr (t : OM.BasicType) :
    interp.Carrier (Sum.inr t) = interp.ValDom t := rfl

/-- Canonical `MSStructure` instance on `interp.Carrier`. -/
instance instMSStructureCarrier : OM.lang.MSStructure interp.Carrier := interp.msStruct

/-- Total semantic attribute domain $\mathcal{D} = \sum_{t \in \mathcal{T}} \mathcal{D}(t)$. -/
abbrev Dom : Type _ := Σ t : OM.BasicType, interp.ValDom t

/-- Predicate stating that $d \in \mathcal{D}$ belongs to basic type $t \in \mathcal{T}$. -/
@[expose] def HasBasicType (d : interp.Dom) (t : OM.BasicType) : Prop := d.1 = t

@[simp, grind =] lemma hasBasicType_iff {d : interp.Dom} {t : OM.BasicType} :
    interp.HasBasicType d t ↔ d.1 = t := Iff.rfl
/-- A bundled domain value `⟨t, v⟩` has basic type `t`. -/
lemma hasBasicType_mk (t : OM.BasicType) (v : interp.ValDom t) :
    interp.HasBasicType ⟨t, v⟩ t := rfl

/-- Projects an object representation in `interp.ObjDom c` to its `AttributeRecord`. -/
@[expose] def toAttributeRecord {c : OM.ObjClass} (x : interp.ObjDom c) :
    OM.AttributeRecord interp.ValDom c := fun a ↦ interp.evalAttr x a

@[simp, grind =] lemma toAttributeRecord_apply {c : OM.ObjClass} (x : interp.ObjDom c)
    (a : OM.Attr c) : interp.toAttributeRecord x a = interp.evalAttr x a := rfl

/-- Evaluates a constant symbol `k : OM.lang.Constants s` in `interp`. -/
@[expose] def evalConst {s : OM.SortType} (k : OM.lang.Constants s) : interp.Carrier s :=
  FirstOrder.MSLanguage.constantMap (L := OM.lang) (M := interp.Carrier) k

/-- Evaluates a unary function symbol `f : OM.lang.Functions 1 ![s₁] s₂` in `interp`. -/
@[expose] def evalUnaryFunc {s₁ s₂ : OM.SortType} (f : OM.lang.Functions 1 ![s₁] s₂)
    (x : interp.Carrier s₁) : interp.Carrier s₂ :=
  FirstOrder.MSLanguage.MSStructure.funMap (L := OM.lang) (M := interp.Carrier) f
    (Fin.cons x (fun i ↦ i.elim0))

/-- Evaluates a binary function symbol `f : OM.lang.Functions 2 ![s₁, s₂] s₃` in `interp`. -/
@[expose] def evalBinaryFunc {s₁ s₂ s₃ : OM.SortType} (f : OM.lang.Functions 2 ![s₁, s₂] s₃)
    (x₁ : interp.Carrier s₁) (x₂ : interp.Carrier s₂) : interp.Carrier s₃ :=
  FirstOrder.MSLanguage.MSStructure.funMap (L := OM.lang) (M := interp.Carrier) f
    (Fin.cons x₁ (Fin.cons x₂ (fun i ↦ i.elim0)))

/-- Evaluates a unary relation symbol `R : OM.lang.Relations 1 ![s₁]` in `interp`. -/
@[expose] def HoldsUnaryRel {s₁ : OM.SortType} (R : OM.lang.Relations 1 ![s₁])
    (x : interp.Carrier s₁) : Prop :=
  Fin.cons x (fun i ↦ i.elim0) ∈
    FirstOrder.MSLanguage.MSStructure.relMap (L := OM.lang) (M := interp.Carrier) R

/-- Evaluates a binary relation symbol `R : OM.lang.Relations 2 ![s₁, s₂]` in `interp`. -/
@[expose] def HoldsBinaryRel {s₁ s₂ : OM.SortType} (R : OM.lang.Relations 2 ![s₁, s₂])
    (x₁ : interp.Carrier s₁) (x₂ : interp.Carrier s₂) : Prop :=
  Fin.cons x₁ (Fin.cons x₂ (fun i ↦ i.elim0)) ∈
    FirstOrder.MSLanguage.MSStructure.relMap (L := OM.lang) (M := interp.Carrier) R

end InterpretationAPI

end ObjectModel.Interpretation

/-! ### 2. Concrete Traffic Scenes ($\sigma : \mathrm{ID} \rightharpoonup
  (\mathrm{attr}(\mathcal{C}) \rightharpoonup \mathcal{D})$) -/

/-- Dependent conjunction of two propositions permitting projection of both proof components. -/
structure DepPropAnd (p : Prop) (q : p → Prop) : Prop where
  /-- First proof component. -/
  fst : p
  /-- Dependent second proof component. -/
  snd : q fst

/-- Concrete traffic scene over an `ObjectModel` interpretation `interp`, consisting of a finite
set of object identities `ID`, a partial object-class assignment `objClass : ID →. OM.ObjClass`,
and a partial typed attribute assignment `attrVal`. -/
structure ConcreteTrafficScene {OM : ObjectModel} (interp : OM.Interpretation) where
  /-- Finite type of object identities present in the traffic scene. -/
  ID : Type*
  /-- Finiteness of `ID`. -/
  [idFintype : Fintype ID]
  /-- Partial assignment of an object class $c \in \mathcal{C}$ to each identity. -/
  objClass : ID →. OM.ObjClass
  /-- Partial typed attribute valuation for each active identity `id` of class `c`. -/
  attrVal : ∀ (id : ID) (c : OM.ObjClass), c ∈ objClass id →
    ∀ (a : OM.Attr c), Part (interp.ValDom (OM.attrType a))

namespace ConcreteTrafficScene

variable {OM : ObjectModel} {interp : OM.Interpretation} (scene : ConcreteTrafficScene interp)

/-- Finiteness of object identities in a `ConcreteTrafficScene`. -/
instance instFintypeID : Fintype scene.ID := scene.idFintype

/-- Partial attribute lookup $\mathrm{attr}(\mathcal{C}) \rightharpoonup \mathcal{D}$ for `id`. -/
@[expose] def objAttrPFun (id : scene.ID) : OM.TotalAttr →. interp.Dom :=
  fun ⟨c, a⟩ ↦
    { Dom := DepPropAnd (c ∈ scene.objClass id) (fun hc ↦ (scene.attrVal id c hc a).Dom)
      get := fun h ↦ ⟨OM.attrType a, (scene.attrVal id c h.fst a).get h.snd⟩ }

/-- Induced partial function $\sigma : \mathrm{ID} \rightharpoonup (\mathrm{attr}(\mathcal{C})
\rightharpoonup \mathcal{D})$ of a concrete traffic scene. -/
@[expose] def toPFun : scene.ID →. (OM.TotalAttr →. interp.Dom) :=
  fun id ↦ { Dom := (scene.objClass id).Dom, get := fun _ ↦ scene.objAttrPFun id }

@[simp, grind =] theorem dom_toPFun : scene.toPFun.Dom = scene.objClass.Dom := rfl
/-- Membership in the domain of `scene.toPFun` coincides with `scene.objClass.Dom`. -/
@[grind =] theorem mem_dom_toPFun (id : scene.ID) :
    id ∈ scene.toPFun.Dom ↔ id ∈ scene.objClass.Dom := Iff.rfl

/-- Characterization of membership `φ ∈ scene.toPFun id`. -/
theorem mem_toPFun_iff {id : scene.ID} {φ : OM.TotalAttr →. interp.Dom} :
    φ ∈ scene.toPFun id ↔ (scene.objClass id).Dom ∧ scene.objAttrPFun id = φ :=
  Part.mem_mk_iff.trans exists_prop

/-- Exact evaluation characterization of `scene.objAttrPFun id` on `⟨c, a⟩ : OM.TotalAttr`. -/
theorem mem_objAttrPFun_iff {id : scene.ID} {c : OM.ObjClass} {a : OM.Attr c} {d : interp.Dom} :
    d ∈ scene.objAttrPFun id ⟨c, a⟩ ↔
      ∃ (hc : c ∈ scene.objClass id) (v : interp.ValDom (OM.attrType a)),
        v ∈ scene.attrVal id c hc a ∧ d = ⟨OM.attrType a, v⟩ := by
  rw [objAttrPFun, Part.mem_mk_iff]
  constructor
  · rintro ⟨⟨hc, ha⟩, rfl⟩
    exact ⟨hc, (scene.attrVal id c hc a).get ha, Part.get_mem ha, rfl⟩
  · rintro ⟨hc, v, hv, rfl⟩
    rw [Part.mem_eq] at hv; obtain ⟨ha, rfl⟩ := hv; exact ⟨⟨hc, ha⟩, rfl⟩

/-- Class coherence of $\sigma = \text{`scene.toPFun`}$: every defined attribute of `id` belongs to
the unique object class assigned to `id`. -/
theorem toPFun_class_unique {id : scene.ID} {φ : OM.TotalAttr →. interp.Dom}
    (hφ : φ ∈ scene.toPFun id) {c₀ c : OM.ObjClass} (hc₀ : c₀ ∈ scene.objClass id)
    {a : OM.Attr c} (hdom : (⟨c, a⟩ : OM.TotalAttr) ∈ φ.Dom) : c = c₀ := by
  obtain ⟨_, rfl⟩ := scene.mem_toPFun_iff.mp hφ
  obtain ⟨d, hd⟩ := (PFun.mem_dom _ _).mp hdom
  obtain ⟨hc, _, _, _⟩ := scene.mem_objAttrPFun_iff.mp hd
  exact Part.mem_unique hc hc₀

/-- Attribute basic-type preservation of $\sigma = \text{`scene.toPFun`}$: every value returned for
attribute `a` has basic type `OM.attrType a` in $\mathcal{D}$. -/
theorem toPFun_hasBasicType {id : scene.ID} {φ : OM.TotalAttr →. interp.Dom}
    (hφ : φ ∈ scene.toPFun id) {c : OM.ObjClass} {a : OM.Attr c} {d : interp.Dom}
    (hd : d ∈ φ ⟨c, a⟩) : interp.HasBasicType d (OM.attrType a) := by
  obtain ⟨_, rfl⟩ := scene.mem_toPFun_iff.mp hφ
  obtain ⟨_, _, _, rfl⟩ := scene.mem_objAttrPFun_iff.mp hd
  rfl

/-- A concrete traffic scene is complete when every active object identity has all attributes of
its assigned object class defined. -/
@[expose] def IsComplete : Prop :=
  ∀ (id : scene.ID) (c : OM.ObjClass) (hc : c ∈ scene.objClass id) (a : OM.Attr c),
    (scene.attrVal id c hc a).Dom

@[simp, grind =] lemma isComplete_iff :
    scene.IsComplete ↔
      ∀ (id : scene.ID) (c : OM.ObjClass) (hc : c ∈ scene.objClass id) (a : OM.Attr c),
        (scene.attrVal id c hc a).Dom := Iff.rfl

/-- Extracts the total `AttributeRecord` of `id` of class `c` from a complete traffic scene. -/
@[expose] def attributeRecord {scene : ConcreteTrafficScene interp}
    (hcomp : scene.IsComplete) (id : scene.ID) {c : OM.ObjClass} (hc : c ∈ scene.objClass id) :
    OM.AttributeRecord interp.ValDom c :=
  fun a ↦ (scene.attrVal id c hc a).get (hcomp id c hc a)

@[simp] theorem attributeRecord_mem {scene : ConcreteTrafficScene interp}
    (hcomp : scene.IsComplete) (id : scene.ID) {c : OM.ObjClass} (hc : c ∈ scene.objClass id)
    (a : OM.Attr c) :
    scene.attributeRecord hcomp id hc a ∈ scene.attrVal id c hc a :=
  Part.get_mem (hcomp id c hc a)

/-- Uniqueness of `attributeRecord` against partial attribute membership. -/
theorem attributeRecord_eq_of_mem {scene : ConcreteTrafficScene interp}
    (hcomp : scene.IsComplete) {id : scene.ID} {c : OM.ObjClass} (hc : c ∈ scene.objClass id)
    {a : OM.Attr c} {v : interp.ValDom (OM.attrType a)} (hv : v ∈ scene.attrVal id c hc a) :
    scene.attributeRecord hcomp id hc a = v :=
  Part.mem_unique (scene.attributeRecord_mem hcomp id hc a) hv

/-- Constructs a complete `ConcreteTrafficScene` from `ID`, total `cls`, and total `attrs`. -/
@[expose] def ofTotal (interp : OM.Interpretation) (ID : Type*) [Fintype ID]
    (cls : ID → OM.ObjClass) (attrs : ∀ id : ID, OM.AttributeRecord interp.ValDom (cls id)) :
    ConcreteTrafficScene interp where
  ID := ID
  objClass id := Part.some (cls id)
  attrVal id _ hc a :=
    Part.some ((Part.mem_some_iff.mp hc) ▸ attrs id ((Part.mem_some_iff.mp hc).symm ▸ a))

/-- Every concrete traffic scene constructed via `ConcreteTrafficScene.ofTotal` is complete. -/
theorem isComplete_ofTotal (interp : OM.Interpretation) (ID : Type*) [Fintype ID]
    (cls : ID → OM.ObjClass) (attrs : ∀ id : ID, OM.AttributeRecord interp.ValDom (cls id)) :
    (ofTotal interp ID cls attrs).IsComplete := fun _ _ _ _ ↦ trivial

@[simp] theorem ofTotal_attributeRecord (interp : OM.Interpretation) (ID : Type*) [Fintype ID]
    (cls : ID → OM.ObjClass) (attrs : ∀ id : ID, OM.AttributeRecord interp.ValDom (cls id))
    (id : ID) :
    (ofTotal interp ID cls attrs).attributeRecord
      (isComplete_ofTotal interp ID cls attrs) id (Part.mem_some (cls id)) = attrs id := rfl

end ConcreteTrafficScene

/-! ### 3. Directed Heterogeneous Multigraphs, Embeddings, Isomorphisms, and Subgraphs -/

section DirectedHeteroGraphDef

universe uV uH

/-- Directed heterogeneous multigraph over an `ObjectModel`, allowing multiple typed directed
edges between the same pair of vertices via `Quiver` and enforcing `OM.allowedRel` on every edge. -/
structure DirectedHeteroGraph (OM : ObjectModel) where
  /-- Vertex type of the graph. -/
  Node : Type uV
  /-- Directed multigraph structure permitting multiple parallel arrows between vertices. -/
  [quiver : Quiver.{uH} Node]
  /-- Object class label $X(u) \in \mathcal{C}$ of each vertex $u$. -/
  nodeType : Node → OM.ObjClass
  /-- Relationship label $Y(e) \in \mathcal{E}$ of each directed edge $e : u \longrightarrow v$. -/
  edgeType : ∀ {u v : Node}, (u ⟶ v) → OM.RelType
  /-- Every directed edge obeys the Object Model compatibility relation `OM.allowedRel`. -/
  edge_allowed : ∀ {u v : Node} (e : u ⟶ v), OM.allowedRel (edgeType e) (nodeType u) (nodeType v)

end DirectedHeteroGraphDef

namespace DirectedHeteroGraph

section GraphCore

variable {OM : ObjectModel}

/-- Quiver structure on the vertices of a `DirectedHeteroGraph`. -/
instance instQuiverNode (G : DirectedHeteroGraph OM) : Quiver G.Node := G.quiver

/-- Set $X_G \subseteq \mathcal{C}$ of object classes occurring on vertices of `G`. -/
@[expose] def nodeClassRange (G : DirectedHeteroGraph OM) : Set OM.ObjClass := Set.range G.nodeType

@[simp, grind =] lemma mem_nodeClassRange_iff {G : DirectedHeteroGraph OM} {c : OM.ObjClass} :
    c ∈ G.nodeClassRange ↔ ∃ u : G.Node, G.nodeType u = c := Iff.rfl

/-- Node types present in `G` form a subset of $\mathcal{C}$. -/
theorem nodeClassRange_subset_univ (G : DirectedHeteroGraph OM) :
    G.nodeClassRange ⊆ Set.univ := Set.subset_univ G.nodeClassRange

/-- Set $Y_G \subseteq \mathcal{E}$ of spatial relationship types occurring on edges of `G`. -/
@[expose] def edgeRelRange (G : DirectedHeteroGraph OM) : Set OM.RelType :=
  { r | ∃ (u v : G.Node) (e : u ⟶ v), G.edgeType e = r }

@[simp, grind =] lemma mem_edgeRelRange_iff {G : DirectedHeteroGraph OM} {r : OM.RelType} :
    r ∈ G.edgeRelRange ↔ ∃ (u v : G.Node) (e : u ⟶ v), G.edgeType e = r := Iff.rfl

/-- Edge relationship types present in `G` form a subset of $\mathcal{E}$. -/
theorem edgeRelRange_subset_univ (G : DirectedHeteroGraph OM) :
    G.edgeRelRange ⊆ Set.univ := Set.subset_univ G.edgeRelRange

@[simp] lemma edgeType_cast {G : DirectedHeteroGraph OM} {u v u' v' : G.Node}
    (hu : u = u') (hv : v = v') (e : u ⟶ v) :
    G.edgeType (Quiver.Hom.cast hu hv e) = G.edgeType e := by subst hu hv; rfl

/-- Typed homomorphism of directed heterogeneous multigraphs, preserving vertex object classes and
edge relationship types. -/
structure Hom (G₁ G₂ : DirectedHeteroGraph OM) extends Prefunctor G₁.Node G₂.Node where
  /-- Vertex mapping preserves object classes. -/
  nodeType_map : ∀ u : G₁.Node, G₂.nodeType (obj u) = G₁.nodeType u
  /-- Edge mapping preserves relationship labels. -/
  edgeType_map : ∀ {u v : G₁.Node} (e : u ⟶ v), G₂.edgeType (map e) = G₁.edgeType e

namespace Hom

variable {G₁ G₂ G₃ : DirectedHeteroGraph OM}

@[ext (iff := false)]
theorem ext {f g : G₁.Hom G₂} (h_obj : ∀ u, f.obj u = g.obj u)
    (h_map : ∀ (u v : G₁.Node) (e : u ⟶ v),
      f.map e = Eq.recOn (h_obj v).symm (Eq.recOn (h_obj u).symm (g.map e))) : f = g := by
  cases f; cases g; congr; exact Prefunctor.ext h_obj h_map

/-- Identity typed homomorphism on `G`. -/
@[expose, simps!] protected def id (G : DirectedHeteroGraph OM) : G.Hom G where
  toPrefunctor := Prefunctor.id G.Node
  nodeType_map _ := rfl
  edgeType_map _ := rfl

/-- Diagrammatic composition of typed graph homomorphisms (`f` followed by `g`). -/
@[expose, simps!] def comp (f : G₁.Hom G₂) (g : G₂.Hom G₃) : G₁.Hom G₃ where
  toPrefunctor := f.toPrefunctor.comp g.toPrefunctor
  nodeType_map u := (g.nodeType_map (f.obj u)).trans (f.nodeType_map u)
  edgeType_map e := (g.edgeType_map (f.map e)).trans (f.edgeType_map e)

@[simp] lemma id_comp (f : G₁.Hom G₂) : (Hom.id G₁).comp f = f := rfl
@[simp] lemma comp_id (f : G₁.Hom G₂) : f.comp (Hom.id G₂) = f := rfl

end Hom

/-- Typed subgraph embedding of `G₁` into `G₂`: a `TauCeti.QuiverEmbedding` injective on vertices
and on parallel arrows between each vertex pair that preserves node classes and edge types. -/
structure Embedding (G₁ G₂ : DirectedHeteroGraph OM)
    extends TauCeti.QuiverEmbedding G₁.Node G₂.Node where
  /-- Vertex embedding preserves object classes. -/
  nodeType_map : ∀ u : G₁.Node, G₂.nodeType (obj u) = G₁.nodeType u
  /-- Arrow embedding preserves relationship labels. -/
  edgeType_map : ∀ {u v : G₁.Node} (e : u ⟶ v), G₂.edgeType (map e) = G₁.edgeType e

namespace Embedding

variable {G₁ G₂ G₃ : DirectedHeteroGraph OM}

@[ext (iff := false)]
theorem ext {f g : G₁.Embedding G₂} (h_obj : ∀ u, f.obj u = g.obj u)
    (h_map : ∀ (u v : G₁.Node) (e : u ⟶ v),
      f.map e = Eq.recOn (h_obj v).symm (Eq.recOn (h_obj u).symm (g.map e))) : f = g := by
  cases f; cases g; congr; exact TauCeti.QuiverEmbedding.ext _ h_obj h_map

/-- Underlying typed homomorphism of an `Embedding`. -/
@[expose] def toHom (emb : G₁.Embedding G₂) : G₁.Hom G₂ where
  toPrefunctor := emb.toPrefunctor
  nodeType_map := emb.nodeType_map
  edgeType_map := emb.edgeType_map

/-- Identity typed embedding on `G`. -/
@[expose, refl, simps!] def refl (G : DirectedHeteroGraph OM) : G.Embedding G where
  toPrefunctor := Prefunctor.id G.Node
  obj_injective := Function.injective_id
  map_injective {_ _} _ _ h := h
  nodeType_map _ := rfl
  edgeType_map _ := rfl

/-- Composition of typed subgraph embeddings (`e₁` followed by `e₂`). -/
@[expose, trans, simps!] def trans (e₁ : G₁.Embedding G₂) (e₂ : G₂.Embedding G₃) :
    G₁.Embedding G₃ where
  toPrefunctor := e₁.toPrefunctor.comp e₂.toPrefunctor
  obj_injective := e₂.obj_injective.comp e₁.obj_injective
  map_injective {_ _} _ _ h := e₁.map_injective (e₂.map_injective h)
  nodeType_map u := (e₂.nodeType_map (e₁.obj u)).trans (e₁.nodeType_map u)
  edgeType_map e := (e₂.edgeType_map (e₁.map e)).trans (e₁.edgeType_map e)

end Embedding

/-- Typed isomorphism $G_1 \cong G_2$ between directed heterogeneous multigraphs. -/
structure Iso (G₁ G₂ : DirectedHeteroGraph OM) where
  /-- Bijection on vertices. -/ nodeEquiv : G₁.Node ≃ G₂.Node
  /-- Bijection on directed edges between corresponding endpoints. -/
  edgeEquiv : ∀ u v : G₁.Node, (u ⟶ v) ≃ (nodeEquiv u ⟶ nodeEquiv v)
  /-- Preservation of vertex object classes. -/
  nodeType_map : ∀ u : G₁.Node, G₂.nodeType (nodeEquiv u) = G₁.nodeType u
  /-- Preservation of edge relationship types. -/
  edgeType_map : ∀ {u v : G₁.Node} (e : u ⟶ v), G₂.edgeType (edgeEquiv u v e) = G₁.edgeType e

namespace Iso

variable {G₁ G₂ G₃ : DirectedHeteroGraph OM}

@[ext (iff := false)]
theorem ext {e₁ e₂ : G₁.Iso G₂} (h_node : ∀ u, e₁.nodeEquiv u = e₂.nodeEquiv u)
    (h_edge : ∀ (u v : G₁.Node) (a : u ⟶ v),
      e₁.edgeEquiv u v a =
        Quiver.Hom.cast (h_node u).symm (h_node v).symm (e₂.edgeEquiv u v a)) : e₁ = e₂ := by
  obtain ⟨n₁, m₁, _, _⟩ := e₁; obtain ⟨n₂, m₂, _, _⟩ := e₂
  have hn : n₁ = n₂ := Equiv.ext h_node
  subst hn; congr; funext u v; exact Equiv.ext (h_edge u v)

/-- Identity typed isomorphism on `G`. -/
@[expose, refl] def refl (G : DirectedHeteroGraph OM) : G.Iso G where
  nodeEquiv := Equiv.refl G.Node; edgeEquiv _ _ := Equiv.refl _
  nodeType_map _ := rfl; edgeType_map _ := rfl

@[simp, grind =] lemma refl_nodeEquiv_apply (G : DirectedHeteroGraph OM) (u : G.Node) :
    (refl G).nodeEquiv u = u := rfl

/-- Inverse arrow equivalence induced by a typed graph isomorphism `iso`. -/
@[expose] def inverseEdgeEquiv (iso : G₁.Iso G₂) (x y : G₂.Node) :
    (x ⟶ y) ≃ (iso.nodeEquiv.symm x ⟶ iso.nodeEquiv.symm y) where
  toFun a := (iso.edgeEquiv _ _).symm
    (Quiver.Hom.cast (iso.nodeEquiv.apply_symm_apply x).symm
      (iso.nodeEquiv.apply_symm_apply y).symm a)
  invFun b := Quiver.Hom.cast (iso.nodeEquiv.apply_symm_apply x)
    (iso.nodeEquiv.apply_symm_apply y) (iso.edgeEquiv _ _ b)
  left_inv a := by simp
  right_inv b := by simp

/-- Inverse of a typed graph isomorphism. -/
@[expose, symm] def symm (iso : G₁.Iso G₂) : G₂.Iso G₁ where
  nodeEquiv := iso.nodeEquiv.symm; edgeEquiv := iso.inverseEdgeEquiv
  nodeType_map x := by
    rw [← iso.nodeType_map (iso.nodeEquiv.symm x), iso.nodeEquiv.apply_symm_apply]
  edgeType_map {_ _} a :=
    (iso.edgeType_map _).symm.trans <|
      (congrArg G₂.edgeType ((iso.edgeEquiv _ _).apply_symm_apply _)).trans (edgeType_cast _ _ a)

@[simp, grind =] lemma symm_nodeEquiv_apply (iso : G₁.Iso G₂) (x : G₂.Node) :
    iso.symm.nodeEquiv x = iso.nodeEquiv.symm x := rfl

/-- Composition of typed graph isomorphisms (`iso₁` followed by `iso₂`). -/
@[expose, trans] def trans (iso₁ : G₁.Iso G₂) (iso₂ : G₂.Iso G₃) : G₁.Iso G₃ where
  nodeEquiv := iso₁.nodeEquiv.trans iso₂.nodeEquiv
  edgeEquiv u v :=
    (iso₁.edgeEquiv u v).trans (iso₂.edgeEquiv (iso₁.nodeEquiv u) (iso₁.nodeEquiv v))
  nodeType_map u := (iso₂.nodeType_map (iso₁.nodeEquiv u)).trans (iso₁.nodeType_map u)
  edgeType_map e := (iso₂.edgeType_map (iso₁.edgeEquiv _ _ e)).trans (iso₁.edgeType_map e)

@[simp, grind =] lemma trans_nodeEquiv_apply (iso₁ : G₁.Iso G₂) (iso₂ : G₂.Iso G₃) (u : G₁.Node) :
    (iso₁.trans iso₂).nodeEquiv u = iso₂.nodeEquiv (iso₁.nodeEquiv u) := rfl
/-- Double symmetry of a graph isomorphism acts as the original vertex equivalence. -/
lemma symm_symm_nodeEquiv_apply (iso : G₁.Iso G₂) (u : G₁.Node) :
    iso.symm.symm.nodeEquiv u = iso.nodeEquiv u := rfl

/-- Underlying typed subgraph embedding of a graph isomorphism. -/
@[expose, simps!] def toEmbedding (iso : G₁.Iso G₂) : G₁.Embedding G₂ where
  obj := iso.nodeEquiv; map := iso.edgeEquiv _ _
  obj_injective := iso.nodeEquiv.injective
  map_injective {_ _} _ _ h := (iso.edgeEquiv _ _).injective h
  nodeType_map := iso.nodeType_map; edgeType_map := iso.edgeType_map

/-- Underlying typed homomorphism of a graph isomorphism. -/
@[expose] def toHom (iso : G₁.Iso G₂) : G₁.Hom G₂ := iso.toEmbedding.toHom

/-- Isomorphic graphs have identical sets of node object classes. -/
theorem nodeClassRange_eq (iso : G₁.Iso G₂) : G₁.nodeClassRange = G₂.nodeClassRange := by
  ext c; constructor
  · rintro ⟨u, rfl⟩; exact ⟨iso.nodeEquiv u, iso.nodeType_map u⟩
  · rintro ⟨x, rfl⟩; exact ⟨iso.symm.nodeEquiv x, iso.symm.nodeType_map x⟩

/-- Isomorphic graphs have identical sets of edge relationship types. -/
theorem edgeRelRange_eq (iso : G₁.Iso G₂) : G₁.edgeRelRange = G₂.edgeRelRange := by
  ext r; constructor
  · rintro ⟨u, v, e, rfl⟩
    exact ⟨iso.nodeEquiv u, iso.nodeEquiv v, iso.edgeEquiv u v e, iso.edgeType_map e⟩
  · rintro ⟨x, y, e, rfl⟩
    exact ⟨iso.symm.nodeEquiv x, iso.symm.nodeEquiv y, iso.symm.edgeEquiv x y e,
      iso.symm.edgeType_map e⟩

end Iso

/-- Upgrades a typed subgraph embedding surjective on vertices and arrows to a graph isomorphism. -/
@[expose] noncomputable def Embedding.toIsoOfSurjective {G₁ G₂ : DirectedHeteroGraph OM}
    (emb : G₁.Embedding G₂) (h_obj : Function.Surjective emb.obj)
    (h_map : ∀ u v : G₁.Node, Function.Surjective (@emb.map u v)) : G₁.Iso G₂ where
  nodeEquiv := Equiv.ofBijective emb.obj ⟨emb.obj_injective, h_obj⟩
  edgeEquiv u v := Equiv.ofBijective (@emb.map u v) ⟨emb.map_injective, h_map u v⟩
  nodeType_map := emb.nodeType_map; edgeType_map := emb.edgeType_map

@[simp] lemma Embedding.toIsoOfSurjective_nodeEquiv_apply {G₁ G₂ : DirectedHeteroGraph OM}
    (emb : G₁.Embedding G₂) (h_obj : Function.Surjective emb.obj)
    (h_map : ∀ u v : G₁.Node, Function.Surjective (@emb.map u v)) (u : G₁.Node) :
    (emb.toIsoOfSurjective h_obj h_map).nodeEquiv u = emb.obj u := rfl

/-- Existence of a typed graph isomorphism $G_1 \cong G_2$. -/
@[expose] def Isomorphic (G₁ G₂ : DirectedHeteroGraph OM) : Prop := Nonempty (G₁.Iso G₂)
@[simp, grind =] lemma isomorphic_iff {G₁ G₂ : DirectedHeteroGraph OM} :
    G₁.Isomorphic G₂ ↔ Nonempty (G₁.Iso G₂) := Iff.rfl

/-- Reflexivity of `DirectedHeteroGraph.Isomorphic`. -/
theorem Isomorphic.refl (G : DirectedHeteroGraph OM) : G.Isomorphic G := ⟨Iso.refl G⟩
/-- Symmetry of `DirectedHeteroGraph.Isomorphic`. -/
theorem Isomorphic.symm {G₁ G₂ : DirectedHeteroGraph OM} (h : G₁.Isomorphic G₂) :
    G₂.Isomorphic G₁ := let ⟨iso⟩ := h; ⟨iso.symm⟩
/-- Transitivity of `DirectedHeteroGraph.Isomorphic`. -/
theorem Isomorphic.trans {G₁ G₂ G₃ : DirectedHeteroGraph OM}
    (h₁₂ : G₁.Isomorphic G₂) (h₂₃ : G₂.Isomorphic G₃) : G₁.Isomorphic G₃ :=
  let ⟨i₁⟩ := h₁₂; let ⟨i₂⟩ := h₂₃; ⟨i₁.trans i₂⟩
/-- `Isomorphic` is an equivalence relation on `DirectedHeteroGraph OM`. -/
theorem equivalence_isomorphic : Equivalence (@Isomorphic OM) :=
  ⟨Isomorphic.refl, Isomorphic.symm, Isomorphic.trans⟩

/-- Subgraph (not necessarily induced) of `G`, selecting vertices `verts` and edges `arrows`. -/
structure Subgraph (G : DirectedHeteroGraph OM) where
  /-- Subset of vertices belonging to the subgraph. -/ verts : Set G.Node
  /-- Subset of arrows retained between each pair of vertices in `verts`. -/
  arrows : ∀ {u v : G.Node}, u ∈ verts → v ∈ verts → Set (u ⟶ v)

namespace Subgraph
variable {G : DirectedHeteroGraph OM}

@[ext (iff := false)]
theorem ext {S₁ S₂ : G.Subgraph} (h_verts : S₁.verts = S₂.verts)
    (h_arrows : ∀ {u v : G.Node} (hu₁ : u ∈ S₁.verts) (hv₁ : v ∈ S₁.verts) (e : u ⟶ v),
      e ∈ S₁.arrows hu₁ hv₁ ↔ e ∈ S₂.arrows (h_verts ▸ hu₁) (h_verts ▸ hv₁)) : S₁ = S₂ := by
  obtain ⟨v₁, a₁⟩ := S₁; obtain ⟨v₂, a₂⟩ := S₂
  dsimp at h_verts h_arrows; subst h_verts; congr
  funext u v hu hv; exact Set.ext (h_arrows hu hv)

/-- Top subgraph containing all vertices and all edges of `G`. -/
instance instTop : Top G.Subgraph := ⟨⟨Set.univ, fun _ _ ↦ Set.univ⟩⟩
/-- Bottom (empty) subgraph containing no vertices or edges of `G`. -/
instance instBot : Bot G.Subgraph := ⟨⟨∅, fun h _ ↦ h.elim⟩⟩

/-- Reifies a `Subgraph` of `G` as a standalone `DirectedHeteroGraph OM`. -/
@[expose] def toGraph (S : G.Subgraph) : DirectedHeteroGraph OM where
  Node := ↥S.verts; quiver := ⟨fun u v ↦ ↥(S.arrows u.2 v.2)⟩
  nodeType u := G.nodeType u.1; edgeType e := G.edgeType e.1; edge_allowed e := G.edge_allowed e.1

@[simp, grind =] lemma toGraph_nodeType (S : G.Subgraph) (u : S.toGraph.Node) :
    S.toGraph.nodeType u = G.nodeType u.1 := rfl

/-- Canonical inclusion `Embedding` of `S.toGraph` into `G`. -/
@[expose, simps!] def embedding (S : G.Subgraph) : S.toGraph.Embedding G where
  obj u := u.1; map e := e.1; obj_injective := Subtype.val_injective
  map_injective {_ _} _ _ h := Subtype.ext h; nodeType_map _ := rfl; edgeType_map _ := rfl

/-- The top subgraph `(⊤ : G.Subgraph).toGraph` is canonically isomorphic to `G`. -/
@[expose] def topIso (G : DirectedHeteroGraph OM) : (⊤ : G.Subgraph).toGraph.Iso G where
  nodeEquiv := Equiv.Set.univ G.Node; edgeEquiv _ _ := Equiv.Set.univ _
  nodeType_map _ := rfl; edgeType_map _ := rfl

end Subgraph

/-- Image subgraph of `G₂` cut out by a typed subgraph embedding `emb : G₁.Embedding G₂`. -/
@[expose] def Embedding.rangeSubgraph {G₁ G₂ : DirectedHeteroGraph OM}
    (emb : G₁.Embedding G₂) : G₂.Subgraph where
  verts := Set.range emb.obj
  arrows {x y} _ _ :=
    { e : x ⟶ y | ∃ (u v : G₁.Node) (hu : emb.obj u = x) (hv : emb.obj v = y) (a : u ⟶ v),
      Quiver.Hom.cast hu hv (emb.map a) = e }

@[simp, grind =] lemma Embedding.rangeSubgraph_verts {G₁ G₂ : DirectedHeteroGraph OM}
    (emb : G₁.Embedding G₂) : emb.rangeSubgraph.verts = Set.range emb.obj := rfl

/-- Canonical corestriction of `emb : G₁.Embedding G₂` onto `emb.rangeSubgraph.toGraph`. -/
@[expose, simps!] def Embedding.toRangeSubgraphEmbedding {G₁ G₂ : DirectedHeteroGraph OM}
    (emb : G₁.Embedding G₂) : G₁.Embedding emb.rangeSubgraph.toGraph where
  obj u := ⟨emb.obj u, ⟨u, rfl⟩⟩
  map {u v} a := ⟨emb.map a, ⟨u, v, rfl, rfl, a, rfl⟩⟩
  obj_injective {_ _} h := emb.obj_injective (Subtype.mk.inj h)
  map_injective {_ _} _ _ h := emb.map_injective (Subtype.mk.inj h)
  nodeType_map u := emb.nodeType_map u; edgeType_map a := emb.edgeType_map a

/-- Every typed subgraph embedding `emb : G₁.Embedding G₂` induces a typed graph isomorphism
`emb.rangeSubgraph.toGraph.Iso G₁` between its image subgraph and `G₁`. -/
@[expose] noncomputable def Embedding.rangeSubgraphIso {G₁ G₂ : DirectedHeteroGraph OM}
    (emb : G₁.Embedding G₂) : emb.rangeSubgraph.toGraph.Iso G₁ := by
  refine (emb.toRangeSubgraphEmbedding.toIsoOfSurjective ?_ ?_).symm
  · rintro ⟨_, ⟨u, rfl⟩⟩; exact ⟨u, rfl⟩
  · rintro u v ⟨e, ⟨u', v', hu', hv', a, ha⟩⟩
    have hu_eq : u' = u := emb.obj_injective hu'
    have hv_eq : v' = v := emb.obj_injective hv'
    subst hu_eq hv_eq
    exact ⟨a, Subtype.ext ((Quiver.Hom.cast_rfl_rfl (emb.map a)).symm.trans ha)⟩

@[simp] lemma Embedding.rangeSubgraphIso_nodeEquiv_apply {G₁ G₂ : DirectedHeteroGraph OM}
    (emb : G₁.Embedding G₂) (u : G₁.Node) :
    emb.rangeSubgraphIso.nodeEquiv ⟨emb.obj u, ⟨u, rfl⟩⟩ = u := by
  change (emb.toRangeSubgraphEmbedding.toIsoOfSurjective _ _).nodeEquiv.symm
    (emb.toRangeSubgraphEmbedding.obj u) = u
  exact (emb.toRangeSubgraphEmbedding.toIsoOfSurjective _ _).nodeEquiv.symm_apply_apply u

/-- Canonical correspondence between subgraph isomorphism and typed quiver embeddings. -/
theorem exists_subgraph_iso_iff_nonempty_embedding (G_A G_C : DirectedHeteroGraph OM) :
    (∃ G'_C : G_C.Subgraph, Nonempty (G'_C.toGraph.Iso G_A)) ↔ Nonempty (G_A.Embedding G_C) := by
  constructor
  · rintro ⟨G'_C, ⟨iso⟩⟩; exact ⟨iso.symm.toEmbedding.trans G'_C.embedding⟩
  · rintro ⟨emb⟩; exact ⟨emb.rangeSubgraph, ⟨emb.rangeSubgraphIso⟩⟩

/-- Ego-anchored subgraph-isomorphism correspondence (membership form). -/
theorem exists_subgraph_iso_mem_iff_exists_embedding
    (G_A G_C : DirectedHeteroGraph OM) (ego : G_C.Node) :
    (∃ G'_C : G_C.Subgraph, ego ∈ G'_C.verts ∧ Nonempty (G'_C.toGraph.Iso G_A)) ↔
      ∃ emb : G_A.Embedding G_C, ego ∈ Set.range emb.obj := by
  constructor
  · rintro ⟨G'_C, hego, ⟨iso⟩⟩
    refine ⟨iso.symm.toEmbedding.trans G'_C.embedding, ⟨iso.nodeEquiv ⟨ego, hego⟩, ?_⟩⟩
    exact congrArg Subtype.val (iso.nodeEquiv.symm_apply_apply (⟨ego, hego⟩ : G'_C.toGraph.Node))
  · rintro ⟨emb, hego⟩; exact ⟨emb.rangeSubgraph, hego, ⟨emb.rangeSubgraphIso⟩⟩

/-- Pointed ego-anchored subgraph-isomorphism correspondence. -/
theorem exists_subgraph_iso_pointed_iff_exists_embedding
    (G_A G_C : DirectedHeteroGraph OM) (ego_A : G_A.Node) (ego_C : G_C.Node) :
    (∃ (G'_C : G_C.Subgraph) (hego : ego_C ∈ G'_C.verts) (iso : G'_C.toGraph.Iso G_A),
        iso.nodeEquiv ⟨ego_C, hego⟩ = ego_A) ↔
      ∃ emb : G_A.Embedding G_C, emb.obj ego_A = ego_C := by
  constructor
  · rintro ⟨G'_C, hego, iso, hmap⟩
    refine ⟨iso.symm.toEmbedding.trans G'_C.embedding, ?_⟩; rw [← hmap]
    exact congrArg Subtype.val (iso.nodeEquiv.symm_apply_apply (⟨ego_C, hego⟩ : G'_C.toGraph.Node))
  · rintro ⟨emb, hmap⟩
    refine ⟨emb.rangeSubgraph, ⟨ego_A, hmap⟩, emb.rangeSubgraphIso, ?_⟩
    subst hmap; exact emb.rangeSubgraphIso_nodeEquiv_apply ego_A

end GraphCore

/-! ### 4. Abstract Scene Graphs ($ASG = (G_A, D)$) and Multi-Sorted Predicate Semantics -/

section NodeVariablesAndFormulas

universe uV uH
variable {OM : ObjectModel}

/-- Sort-indexed free-variable family of a directed heterogeneous graph `G`. -/
@[expose]
def NodeVar (G : DirectedHeteroGraph.{uV, uH, _, _, _, _, _, _} OM) : OM.SortType → Type uV
  | Sum.inl c => { u : G.Node // G.nodeType u = c }
  | Sum.inr _ => PEmpty.{uV + 1}

/-- Canonical free-variable witness associated to a vertex `u : G.Node`. -/
@[expose] def nodeVar (G : DirectedHeteroGraph OM) (u : G.Node) :
    G.NodeVar (Sum.inl (G.nodeType u)) := ⟨u, rfl⟩

/-- Converts a typed node-object assignment `ρ` into a Tarski valuation on `G.NodeVar`. -/
@[expose] def valuation (G : DirectedHeteroGraph OM) (interp : OM.Interpretation)
    (ρ : ∀ u : G.Node, interp.ObjDom (G.nodeType u)) :
    ∀ s : OM.SortType, G.NodeVar s → interp.Carrier s
  | Sum.inl _, ⟨u, rfl⟩ => ρ u
  | Sum.inr _, e => e.elim

@[simp, grind =] lemma valuation_nodeVar (G : DirectedHeteroGraph OM) (interp : OM.Interpretation)
    (ρ : ∀ u : G.Node, interp.ObjDom (G.nodeType u)) (u : G.Node) :
    G.valuation interp ρ (Sum.inl (G.nodeType u)) (G.nodeVar u) = ρ u := rfl

private lemma valuation_inl_eq {G : DirectedHeteroGraph OM} (interp : OM.Interpretation)
    (ρ : ∀ u : G.Node, interp.ObjDom (G.nodeType u)) {c : OM.ObjClass}
    (u : G.Node) (h : G.nodeType u = c) :
    G.valuation interp ρ (Sum.inl c) ⟨u, h⟩ = h ▸ ρ u := by subst h; rfl

private lemma eqRec_trans {α : Type*} {P : α → Type*} {a b c : α}
    (h₁ : a = b) (h₂ : b = c) (x : P a) :
    (h₁.trans h₂) ▸ x = h₂ ▸ (h₁ ▸ x) := by subst h₁ h₂; rfl

/-- Bijection between node-indexed object representations and variable valuations on `G.NodeVar`. -/
@[expose, simps] def valuationEquiv (G : DirectedHeteroGraph OM) (interp : OM.Interpretation) :
    (∀ u : G.Node, interp.ObjDom (G.nodeType u)) ≃
      (∀ s : OM.SortType, G.NodeVar s → interp.Carrier s) where
  toFun := G.valuation interp
  invFun v u := v (Sum.inl (G.nodeType u)) (G.nodeVar u)
  left_inv _ := rfl
  right_inv v := by
    funext s a; cases s with
    | inl _ => rcases a with ⟨_, rfl⟩; rfl
    | inr _ => exact a.elim

/-- Pulls back a node-object assignment `ρ` on `G₂` along `f : G₁.Hom G₂`. -/
@[expose] def Hom.pullbackAttrs {G₁ G₂ : DirectedHeteroGraph OM} (f : G₁.Hom G₂)
    (interp : OM.Interpretation) (ρ : ∀ x : G₂.Node, interp.ObjDom (G₂.nodeType x))
    (u : G₁.Node) : interp.ObjDom (G₁.nodeType u) := f.nodeType_map u ▸ ρ (f.obj u)

@[simp] lemma Hom.pullbackAttrs_id {G : DirectedHeteroGraph OM} (interp : OM.Interpretation)
    (ρ : ∀ u : G.Node, interp.ObjDom (G.nodeType u)) : (Hom.id G).pullbackAttrs interp ρ = ρ := rfl

private lemma pullbackAttrs_congr {G₁ G₂ : DirectedHeteroGraph OM} {f₁ f₂ : G₁.Hom G₂}
    (h : ∀ u, f₁.obj u = f₂.obj u) (interp : OM.Interpretation)
    (ρ : ∀ x : G₂.Node, interp.ObjDom (G₂.nodeType x)) :
    f₁.pullbackAttrs interp ρ = f₂.pullbackAttrs interp ρ := by
  funext u; dsimp [Hom.pullbackAttrs]
  generalize f₁.nodeType_map u = h₁; generalize f₂.nodeType_map u = h₂
  revert h₁; rw [h u]; intro h₁; rfl

lemma Hom.pullbackAttrs_comp {G₁ G₂ G₃ : DirectedHeteroGraph OM}
    (f : G₁.Hom G₂) (g : G₂.Hom G₃) (interp : OM.Interpretation)
    (ρ : ∀ z : G₃.Node, interp.ObjDom (G₃.nodeType z)) :
    (f.comp g).pullbackAttrs interp ρ = f.pullbackAttrs interp (g.pullbackAttrs interp ρ) :=
  funext fun u ↦ eqRec_trans (g.nodeType_map (f.obj u)) (f.nodeType_map u) (ρ (g.obj (f.obj u)))

/-- Pulls back a node-object assignment `ρ` on `G₂` along `emb : G₁.Embedding G₂`. -/
@[expose] def Embedding.pullbackAttrs {G₁ G₂ : DirectedHeteroGraph OM} (emb : G₁.Embedding G₂)
    (interp : OM.Interpretation) (ρ : ∀ x : G₂.Node, interp.ObjDom (G₂.nodeType x))
    (u : G₁.Node) : interp.ObjDom (G₁.nodeType u) := emb.toHom.pullbackAttrs interp ρ u

lemma Embedding.pullbackAttrs_def {G₁ G₂ : DirectedHeteroGraph OM} (emb : G₁.Embedding G₂)
    (interp : OM.Interpretation) (ρ : ∀ x : G₂.Node, interp.ObjDom (G₂.nodeType x)) :
    emb.pullbackAttrs interp ρ = emb.toHom.pullbackAttrs interp ρ := rfl

lemma Embedding.pullbackAttrs_trans {G₁ G₂ G₃ : DirectedHeteroGraph OM}
    (e₁ : G₁.Embedding G₂) (e₂ : G₂.Embedding G₃) (interp : OM.Interpretation)
    (ρ : ∀ z : G₃.Node, interp.ObjDom (G₃.nodeType z)) :
    (e₁.trans e₂).pullbackAttrs interp ρ =
      e₁.pullbackAttrs interp (e₂.pullbackAttrs interp ρ) :=
  Hom.pullbackAttrs_comp e₁.toHom e₂.toHom interp ρ

lemma Iso.pullbackAttrs_symm_trans {G₁ G₂ G₃ : DirectedHeteroGraph OM}
    (iso : G₁.Iso G₂) (emb : G₁.Embedding G₃) (interp : OM.Interpretation)
    (ρ : ∀ z : G₃.Node, interp.ObjDom (G₃.nodeType z)) :
    iso.toHom.pullbackAttrs interp ((iso.symm.toEmbedding.trans emb).pullbackAttrs interp ρ) =
      emb.pullbackAttrs interp ρ := by
  rw [Embedding.pullbackAttrs_def, ← Hom.pullbackAttrs_comp, Embedding.pullbackAttrs_def]
  exact pullbackAttrs_congr (fun u ↦ congrArg emb.obj (iso.nodeEquiv.symm_apply_apply u)) interp ρ

/-- Maps free graph-node variables along a typed homomorphism `f : G₁.Hom G₂`. -/
@[expose] def Hom.mapNodeVar {G₁ G₂ : DirectedHeteroGraph OM} (f : G₁.Hom G₂) :
    ∀ ⦃s : OM.SortType⦄, G₁.NodeVar s → G₂.NodeVar s
  | Sum.inl _, ⟨u, hu⟩ => ⟨f.obj u, (f.nodeType_map u).trans hu⟩
  | Sum.inr _, e => e.elim

/-- Translates a well-typed formula over `G₁.NodeVar` along `f : G₁.Hom G₂` to `G₂.NodeVar`. -/
@[expose] def Hom.mapFormula {G₁ G₂ : DirectedHeteroGraph OM} (f : G₁.Hom G₂)
    (φ : OM.lang.MSFormula G₁.NodeVar) : OM.lang.MSFormula G₂.NodeVar :=
  φ.relabelFree f.mapNodeVar

@[simp] lemma Hom.mapFormula_id {G : DirectedHeteroGraph OM} (φ : OM.lang.MSFormula G.NodeVar) :
    (Hom.id G).mapFormula φ = φ := by
  have hid : (Hom.id G).mapNodeVar = fun ⦃_⦄ x ↦ x := by
    funext s x; cases s with
    | inl _ => rcases x with ⟨_, rfl⟩; rfl
    | inr _ => exact x.elim
  dsimp [Hom.mapFormula]; rw [hid]
  change φ.mapVars (fun _ ↦ Sum.map (fun a : G.NodeVar _ ↦ a) id) = φ
  have hmap : (fun ⦃s⦄ ↦ Sum.map (fun a : G.NodeVar s ↦ a)
      (id : FirstOrder.MSLanguage.BVar [] s → _)) = fun ⦃_⦄ x ↦ x := by
    funext s x; cases x <;> rfl
  rw [hmap, FirstOrder.MSLanguage.MSBoundedFormula.mapVars_id]

private lemma liftVarMap_sumMap_id {S : Type*} {α β : S → Type*} (s₀ : S) (Δ : List S)
    (g : ∀ ⦃s⦄, α s → β s) :
    FirstOrder.MSLanguage.BVar.liftVarMap (s₀ := s₀) (Γ := Δ) (Δ := Δ)
      (fun ⦃s⦄ ↦ Sum.map (@g s) (@id (FirstOrder.MSLanguage.BVar Δ s))) =
    fun ⦃s⦄ ↦ Sum.map (@g s) (@id (FirstOrder.MSLanguage.BVar (s₀ :: Δ) s)) := by
  funext s x; rcases x with a | (_ | v) <;> rfl

private lemma relabelFree_comp_aux {S : Type*} {L : FirstOrder.MSLanguage S}
    {α β γ : S → Type*} (g₁ : ∀ ⦃s⦄, α s → β s) (g₂ : ∀ ⦃s⦄, β s → γ s) :
    ∀ {Γ : List S} (θ : L.MSBoundedFormula α Γ),
      (θ.relabelFree g₁).relabelFree g₂ = θ.relabelFree (fun ⦃_⦄ a ↦ g₂ (g₁ a)) := by
  have hterm : ∀ {Γ : List S} {s : S}
      (t : L.MSTerm (fun r ↦ α r ⊕ FirstOrder.MSLanguage.BVar Γ r) s),
      (t.relabel fun _ ↦ Sum.map (fun a ↦ g₁ a) id).relabel (fun _ ↦ Sum.map (fun b ↦ g₂ b) id) =
        t.relabel (fun _ ↦ Sum.map (fun a ↦ g₂ (g₁ a)) id) := by
    intro Γ s t; induction t with
    | var x => cases x <;> rfl
    | func _ _ ih => simp [ih]
  intro Γ θ
  change (θ.mapVars fun _ ↦ Sum.map (fun a ↦ g₁ a) id).mapVars
      (fun _ ↦ Sum.map (fun b ↦ g₂ b) id) = θ.mapVars fun _ ↦ Sum.map (fun a ↦ g₂ (g₁ a)) id
  induction θ with
  | falsum => rfl
  | equal t₁ t₂ => simp [hterm]
  | rel R ts => simp [hterm]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | @all Δ s₀ ψ ih =>
    simp [liftVarMap_sumMap_id s₀ Δ g₁, liftVarMap_sumMap_id s₀ Δ g₂,
      liftVarMap_sumMap_id s₀ Δ (fun ⦃_⦄ a ↦ g₂ (g₁ a)), ih]

lemma Hom.mapFormula_comp {G₁ G₂ G₃ : DirectedHeteroGraph OM}
    (f : G₁.Hom G₂) (g : G₂.Hom G₃) (φ : OM.lang.MSFormula G₁.NodeVar) :
    (f.comp g).mapFormula φ = g.mapFormula (f.mapFormula φ) := by
  dsimp [Hom.mapFormula]; rw [relabelFree_comp_aux]
  congr 1; funext s x; cases s with
  | inl _ => rcases x with ⟨_, _⟩; rfl
  | inr _ => exact x.elim

/-- Satisfaction of `f.mapFormula φ` under `ρ₂` equals satisfaction of `φ` under `pullbackAttrs`. -/
theorem Hom.realize_mapFormula {G₁ G₂ : DirectedHeteroGraph OM} (f : G₁.Hom G₂)
    (interp : OM.Interpretation) (ρ₂ : ∀ x : G₂.Node, interp.ObjDom (G₂.nodeType x))
    (φ : OM.lang.MSFormula G₁.NodeVar) :
    (f.mapFormula φ).Realize (G₂.valuation interp ρ₂) ↔
      φ.Realize (G₁.valuation interp (f.pullbackAttrs interp ρ₂)) := by
  rw [FirstOrder.MSLanguage.MSFormula.realize_iff, FirstOrder.MSLanguage.MSFormula.realize_iff,
    Hom.mapFormula, FirstOrder.MSLanguage.MSBoundedFormula.realize_relabelFree]
  have hval : (fun s a ↦ G₂.valuation interp ρ₂ s (f.mapNodeVar a)) =
      G₁.valuation interp (f.pullbackAttrs interp ρ₂) := by
    funext s a; cases s with
    | inl _ =>
      rcases a with ⟨u, rfl⟩
      exact valuation_inl_eq interp ρ₂ (f.obj u) (f.nodeType_map u)
    | inr _ => exact a.elim
  rw [hval]

/-- Canonical bijection on well-typed graph-node formulas induced by `iso : G₁.Iso G₂`. -/
@[expose, simps] def Iso.formulaEquiv {G₁ G₂ : DirectedHeteroGraph OM} (iso : G₁.Iso G₂) :
    OM.lang.MSFormula G₁.NodeVar ≃ OM.lang.MSFormula G₂.NodeVar where
  toFun := iso.toHom.mapFormula
  invFun := iso.symm.toHom.mapFormula
  left_inv φ := by
    rw [← Hom.mapFormula_comp]
    have hid : (iso.toHom.comp iso.symm.toHom).mapNodeVar = (Hom.id G₁).mapNodeVar := by
      funext s x; cases s with
      | inl _ =>
        rcases x with ⟨u, rfl⟩
        exact Subtype.ext (by change iso.nodeEquiv.symm (iso.nodeEquiv u) = u; simp)
      | inr _ => exact x.elim
    change ((iso.toHom.comp iso.symm.toHom).mapFormula φ) = φ
    dsimp [Hom.mapFormula]; rw [hid]; exact Hom.mapFormula_id φ
  right_inv ψ := by
    rw [← Hom.mapFormula_comp]
    have hid : (iso.symm.toHom.comp iso.toHom).mapNodeVar = (Hom.id G₂).mapNodeVar := by
      funext s x; cases s with
      | inl _ =>
        rcases x with ⟨y, rfl⟩
        exact Subtype.ext (by change iso.nodeEquiv (iso.nodeEquiv.symm y) = y; simp)
      | inr _ => exact x.elim
    change ((iso.symm.toHom.comp iso.toHom).mapFormula ψ) = ψ
    dsimp [Hom.mapFormula]; rw [hid]; exact Hom.mapFormula_id ψ

section FormulaConstructors

variable (G : DirectedHeteroGraph OM)

/-- Bounded `MSTerm` over free graph-node variables `G.NodeVar` and bound context `Γ`. -/
abbrev NodeTerm (Γ : List OM.SortType) (s : OM.SortType) : Type _ :=
  OM.lang.MSTerm (fun r ↦ G.NodeVar r ⊕ FirstOrder.MSLanguage.BVar Γ r) s

/-- Singleton dependent term tuple over `![s₁]`. -/
@[expose] def termVec1 {Γ : List OM.SortType} {s₁ : OM.SortType} (t₁ : G.NodeTerm Γ s₁) :
    ∀ i : Fin 1, G.NodeTerm Γ (![s₁] i) :=
  Fin.cons (α := fun i ↦ G.NodeTerm Γ (![s₁] i)) t₁ (fun i ↦ i.elim0)

/-- Pair dependent term tuple over `![s₁, s₂]`. -/
@[expose] def termVec2 {Γ : List OM.SortType} {s₁ s₂ : OM.SortType}
    (t₁ : G.NodeTerm Γ s₁) (t₂ : G.NodeTerm Γ s₂) :
    ∀ i : Fin 2, G.NodeTerm Γ (![s₁, s₂] i) :=
  Fin.cons (α := fun i ↦ G.NodeTerm Γ (![s₁, s₂] i)) t₁ (G.termVec1 t₂)

/-- Bounded term representing the free object-node variable `u : G.Node` in context `Γ`. -/
@[expose] def varTerm {Γ : List OM.SortType} (u : G.Node) : G.NodeTerm Γ (Sum.inl (G.nodeType u)) :=
  .var (Sum.inl (G.nodeVar u))

/-- Bounded term representing a constant symbol `k : OM.lang.Constants s` in context `Γ`. -/
@[expose] def constTerm {Γ : List OM.SortType} {s : OM.SortType} (k : OM.lang.Constants s) :
    G.NodeTerm Γ s := .func (n := 0) (σ := Fin.elim0) k (fun i ↦ i.elim0)

/-- Unary object predicate formula $R(u)$ constraining a single graph vertex `u`. -/
@[expose] def unaryObjFormula (u : G.Node) (R : OM.lang.Relations 1 ![Sum.inl (G.nodeType u)]) :
    OM.lang.MSFormula G.NodeVar := .rel R (G.termVec1 (G.varTerm u))

/-- Binary object predicate formula $R(u_1, u_2)$ constraining a pair of graph vertices. -/
@[expose] def binaryObjFormula (u₁ u₂ : G.Node)
    (R : OM.lang.Relations 2 ![Sum.inl (G.nodeType u₁), Sum.inl (G.nodeType u₂)]) :
    OM.lang.MSFormula G.NodeVar := .rel R (G.termVec2 (G.varTerm u₁) (G.varTerm u₂))

/-- Unary attribute equality formula $f(u) =' k$ for an accessor `f` and constant `k`. -/
@[expose] def unaryAttrEqFormula (u : G.Node) {t : OM.BasicType}
    (f : OM.lang.Functions 1 ![Sum.inl (G.nodeType u)] (Sum.inr t))
    (k : OM.lang.Constants (Sum.inr t)) : OM.lang.MSFormula G.NodeVar :=
  .equal (.func f (G.termVec1 (G.varTerm u))) (G.constTerm k)

/-- Unary attribute predicate formula $P(f(u))$ applying a value relation `P` to `f(u)`. -/
@[expose] def unaryAttrRelFormula (u : G.Node) {t : OM.BasicType}
    (f : OM.lang.Functions 1 ![Sum.inl (G.nodeType u)] (Sum.inr t))
    (P : OM.lang.Relations 1 ![Sum.inr t]) : OM.lang.MSFormula G.NodeVar :=
  .rel P (G.termVec1 (.func f (G.termVec1 (G.varTerm u))))

/-- Binary function-comparison formula $R(f(u_1, u_2), k)$ on vertices `u₁` and `u₂`. -/
@[expose] def binaryFuncRelFormula (u₁ u₂ : G.Node) {t : OM.BasicType}
    (f : OM.lang.Functions 2 ![Sum.inl (G.nodeType u₁), Sum.inl (G.nodeType u₂)] (Sum.inr t))
    (k : OM.lang.Constants (Sum.inr t))
    (R : OM.lang.Relations 2 ![Sum.inr t, Sum.inr t]) : OM.lang.MSFormula G.NodeVar :=
  .rel R (G.termVec2 (.func f (G.termVec2 (G.varTerm u₁) (G.varTerm u₂))) (G.constTerm k))

/-- Binary function-predicate formula $P(f(u_1, u_2))$ on vertices `u₁` and `u₂`. -/
@[expose] def binaryFuncPredFormula (u₁ u₂ : G.Node) {t : OM.BasicType}
    (f : OM.lang.Functions 2 ![Sum.inl (G.nodeType u₁), Sum.inl (G.nodeType u₂)] (Sum.inr t))
    (P : OM.lang.Relations 1 ![Sum.inr t]) : OM.lang.MSFormula G.NodeVar :=
  .rel P (G.termVec1 (.func f (G.termVec2 (G.varTerm u₁) (G.varTerm u₂))))

private lemma realize_varTerm_singleton (interp : OM.Interpretation)
    (ρ : ∀ v : G.Node, interp.ObjDom (G.nodeType v)) (u : G.Node) :
    (fun i : Fin 1 ↦ (G.termVec1 (Γ := []) (G.varTerm u) i).realize
      (fun s ↦ Sum.elim (G.valuation interp ρ s)
        (@FirstOrder.MSLanguage.BVar.elimNil _ interp.Carrier s))) =
      Fin.cons (ρ u) (fun j ↦ j.elim0) :=
  funext fun i ↦ Fin.cases rfl (fun j ↦ j.elim0) i

private lemma realize_varTerm_pair (interp : OM.Interpretation)
    (ρ : ∀ v : G.Node, interp.ObjDom (G.nodeType v)) (u₁ u₂ : G.Node) :
    (fun i : Fin 2 ↦ (G.termVec2 (Γ := []) (G.varTerm u₁) (G.varTerm u₂) i).realize
      (fun s ↦ Sum.elim (G.valuation interp ρ s)
        (@FirstOrder.MSLanguage.BVar.elimNil _ interp.Carrier s))) =
      Fin.cons (ρ u₁) (Fin.cons (ρ u₂) (fun j ↦ j.elim0)) :=
  funext fun i ↦ Fin.cases rfl (fun j ↦ Fin.cases rfl (fun k ↦ k.elim0) j) i

private lemma realize_constTerm_nil (interp : OM.Interpretation)
    (ρ : ∀ v : G.Node, interp.ObjDom (G.nodeType v)) {s : OM.SortType}
    (k : OM.lang.Constants s) :
    (G.constTerm (Γ := []) k).realize
      (fun r ↦ Sum.elim (G.valuation interp ρ r)
        (@FirstOrder.MSLanguage.BVar.elimNil _ interp.Carrier r)) = interp.evalConst k :=
  congrArg (FirstOrder.MSLanguage.MSStructure.funMap k) (funext fun i ↦ i.elim0)

@[simp, grind =] theorem realize_unaryObjFormula (interp : OM.Interpretation)
    (ρ : ∀ v : G.Node, interp.ObjDom (G.nodeType v)) (u : G.Node)
    (R : OM.lang.Relations 1 ![Sum.inl (G.nodeType u)]) :
    (G.unaryObjFormula u R).Realize (G.valuation interp ρ) ↔ interp.HoldsUnaryRel R (ρ u) :=
  Eq.to_iff (congrArg (· ∈ FirstOrder.MSLanguage.MSStructure.relMap R)
    (realize_varTerm_singleton G interp ρ u))

@[simp, grind =] theorem realize_binaryObjFormula (interp : OM.Interpretation)
    (ρ : ∀ v : G.Node, interp.ObjDom (G.nodeType v)) (u₁ u₂ : G.Node)
    (R : OM.lang.Relations 2 ![Sum.inl (G.nodeType u₁), Sum.inl (G.nodeType u₂)]) :
    (G.binaryObjFormula u₁ u₂ R).Realize (G.valuation interp ρ) ↔
      interp.HoldsBinaryRel R (ρ u₁) (ρ u₂) :=
  Eq.to_iff (congrArg (· ∈ FirstOrder.MSLanguage.MSStructure.relMap R)
    (realize_varTerm_pair G interp ρ u₁ u₂))

@[simp, grind =] theorem realize_unaryAttrEqFormula (interp : OM.Interpretation)
    (ρ : ∀ v : G.Node, interp.ObjDom (G.nodeType v)) (u : G.Node) {t : OM.BasicType}
    (f : OM.lang.Functions 1 ![Sum.inl (G.nodeType u)] (Sum.inr t))
    (k : OM.lang.Constants (Sum.inr t)) :
    (G.unaryAttrEqFormula u f k).Realize (G.valuation interp ρ) ↔
      interp.evalUnaryFunc f (ρ u) = interp.evalConst k :=
  Eq.to_iff (congrArg₂ Eq
    (congrArg (FirstOrder.MSLanguage.MSStructure.funMap f)
      (realize_varTerm_singleton G interp ρ u))
    (realize_constTerm_nil G interp ρ k))

@[simp, grind =] theorem realize_unaryAttrRelFormula (interp : OM.Interpretation)
    (ρ : ∀ v : G.Node, interp.ObjDom (G.nodeType v)) (u : G.Node) {t : OM.BasicType}
    (f : OM.lang.Functions 1 ![Sum.inl (G.nodeType u)] (Sum.inr t))
    (P : OM.lang.Relations 1 ![Sum.inr t]) :
    (G.unaryAttrRelFormula u f P).Realize (G.valuation interp ρ) ↔
      interp.HoldsUnaryRel P (interp.evalUnaryFunc f (ρ u)) := by
  refine Eq.to_iff (congrArg (· ∈ FirstOrder.MSLanguage.MSStructure.relMap P) (funext fun i ↦ ?_))
  exact Fin.cases (congrArg (FirstOrder.MSLanguage.MSStructure.funMap f)
    (realize_varTerm_singleton G interp ρ u)) (fun j ↦ j.elim0) i

@[simp, grind =] theorem realize_binaryFuncRelFormula (interp : OM.Interpretation)
    (ρ : ∀ v : G.Node, interp.ObjDom (G.nodeType v)) (u₁ u₂ : G.Node) {t : OM.BasicType}
    (f : OM.lang.Functions 2 ![Sum.inl (G.nodeType u₁), Sum.inl (G.nodeType u₂)] (Sum.inr t))
    (k : OM.lang.Constants (Sum.inr t))
    (R : OM.lang.Relations 2 ![Sum.inr t, Sum.inr t]) :
    (G.binaryFuncRelFormula u₁ u₂ f k R).Realize (G.valuation interp ρ) ↔
      interp.HoldsBinaryRel R (interp.evalBinaryFunc f (ρ u₁) (ρ u₂)) (interp.evalConst k) := by
  refine Eq.to_iff (congrArg (· ∈ FirstOrder.MSLanguage.MSStructure.relMap R) (funext fun i ↦ ?_))
  exact Fin.cases
    (congrArg (FirstOrder.MSLanguage.MSStructure.funMap f)
      (realize_varTerm_pair G interp ρ u₁ u₂))
    (fun j ↦ Fin.cases (realize_constTerm_nil G interp ρ k) (fun m ↦ m.elim0) j) i

@[simp, grind =] theorem realize_binaryFuncPredFormula (interp : OM.Interpretation)
    (ρ : ∀ v : G.Node, interp.ObjDom (G.nodeType v)) (u₁ u₂ : G.Node) {t : OM.BasicType}
    (f : OM.lang.Functions 2 ![Sum.inl (G.nodeType u₁), Sum.inl (G.nodeType u₂)] (Sum.inr t))
    (P : OM.lang.Relations 1 ![Sum.inr t]) :
    (G.binaryFuncPredFormula u₁ u₂ f P).Realize (G.valuation interp ρ) ↔
      interp.HoldsUnaryRel P (interp.evalBinaryFunc f (ρ u₁) (ρ u₂)) := by
  refine Eq.to_iff (congrArg (· ∈ FirstOrder.MSLanguage.MSStructure.relMap P) (funext fun i ↦ ?_))
  exact Fin.cases (congrArg (FirstOrder.MSLanguage.MSStructure.funMap f)
    (realize_varTerm_pair G interp ρ u₁ u₂)) (fun j ↦ j.elim0) i

end FormulaConstructors
end NodeVariablesAndFormulas
end DirectedHeteroGraph

section AbstractSceneGraphDef
universe uV uH

/-- Abstract Scene Graph $ASG = (G_A, D)$ over an `ObjectModel`, pairing a directed heterogeneous
multigraph $G_A$ with a set $D$ of well-typed multi-sorted predicate-logic formulas over `OM.lang`
whose free variables are the typed object vertices of $G_A$. -/
structure AbstractSceneGraph (OM : ObjectModel) where
  /-- Underlying directed heterogeneous multigraph $G_A$. -/
  graph : DirectedHeteroGraph.{uV, uH, _, _, _, _, _, _} OM
  /-- Set $D$ of well-typed first-order predicate formulas constraining elements of `graph`. -/
  preds : Set (OM.lang.MSFormula graph.NodeVar)

end AbstractSceneGraphDef

namespace AbstractSceneGraph
variable {OM : ObjectModel}

/-- Satisfaction of all formulas in `asg.preds` under a multi-sorted valuation `v`. -/
@[expose] def SatisfiesValuation (asg : AbstractSceneGraph OM) (interp : OM.Interpretation)
    (v : ∀ s, asg.graph.NodeVar s → interp.Carrier s) : Prop :=
  ∀ φ ∈ asg.preds, φ.Realize v

@[simp, grind =] lemma satisfiesValuation_iff {asg : AbstractSceneGraph OM}
    {interp : OM.Interpretation} {v : ∀ s, asg.graph.NodeVar s → interp.Carrier s} :
    asg.SatisfiesValuation interp v ↔ ∀ φ ∈ asg.preds, φ.Realize v := Iff.rfl

/-- Satisfaction $\varrho \vDash D$ of all predicate constraints in `asg.preds` under `ρ`. -/
@[expose] def SatisfiesAttrs (asg : AbstractSceneGraph OM) (interp : OM.Interpretation)
    (ρ : ∀ u : asg.graph.Node, interp.ObjDom (asg.graph.nodeType u)) : Prop :=
  asg.SatisfiesValuation interp (asg.graph.valuation interp ρ)

@[simp, grind =] lemma satisfiesAttrs_iff {asg : AbstractSceneGraph OM}
    {interp : OM.Interpretation}
    {ρ : ∀ u : asg.graph.Node, interp.ObjDom (asg.graph.nodeType u)} :
    asg.SatisfiesAttrs interp ρ ↔
      ∀ φ ∈ asg.preds, φ.Realize (asg.graph.valuation interp ρ) := Iff.rfl
/-- An Abstract Scene Graph with empty predicate set holds for every attribute valuation. -/
theorem satisfiesAttrs_empty (G : DirectedHeteroGraph OM) (interp : OM.Interpretation)
    (ρ : ∀ u : G.Node, interp.ObjDom (G.nodeType u)) :
    (AbstractSceneGraph.mk G ∅).SatisfiesAttrs interp ρ :=
  fun (_ : OM.lang.MSFormula G.NodeVar) h ↦ False.elim h

/-- Closed multi-sorted first-order theory in `OM.lang.withConstants asg.graph.NodeVar`
corresponding to `asg.preds` via `FirstOrder.MSLanguage.MSSentence.constantsVarsEquiv`. -/
@[expose] def toConstantTheory (asg : AbstractSceneGraph OM) :
    (OM.lang.withConstants asg.graph.NodeVar).MSTheory :=
  FirstOrder.MSLanguage.MSSentence.constantsVarsEquiv ⁻¹' asg.preds

@[simp, grind =] lemma mem_toConstantTheory {asg : AbstractSceneGraph OM}
    {ψ : (OM.lang.withConstants asg.graph.NodeVar).MSSentence} :
    ψ ∈ asg.toConstantTheory ↔
      FirstOrder.MSLanguage.MSSentence.constantsVarsEquiv ψ ∈ asg.preds := Iff.rfl

/-- `toConstantTheory` coincides with the inverse-equivalence image of `asg.preds`. -/
theorem toConstantTheory_eq_image_symm (asg : AbstractSceneGraph OM) :
    asg.toConstantTheory =
      FirstOrder.MSLanguage.MSSentence.constantsVarsEquiv.symm '' asg.preds := by
  ext ψ; constructor
  · intro hψ
    exact ⟨_, hψ, FirstOrder.MSLanguage.MSSentence.constantsVarsEquiv.symm_apply_apply ψ⟩
  · rintro ⟨φ, hφ, rfl⟩
    change FirstOrder.MSLanguage.MSSentence.constantsVarsEquiv
      (FirstOrder.MSLanguage.MSSentence.constantsVarsEquiv.symm φ) ∈ asg.preds
    rwa [Equiv.apply_symm_apply]

/-- Tarski satisfaction equivalence: a valuation `v` realizes every formula in `asg.preds` if and
only if `MSStructure.withConstants v` models `asg.toConstantTheory`. -/
theorem realize_preds_iff_models_toConstantTheory (asg : AbstractSceneGraph OM)
    (interp : OM.Interpretation) (v : ∀ s, asg.graph.NodeVar s → interp.Carrier s) :
    (∀ φ ∈ asg.preds, φ.Realize v) ↔
      @FirstOrder.MSLanguage.MSTheory.Models _
        (OM.lang.withConstants asg.graph.NodeVar) interp.Carrier
        (FirstOrder.MSLanguage.MSStructure.withConstants (L := OM.lang) v)
        asg.toConstantTheory := by
  constructor
  · intro h ψ hψ
    exact (FirstOrder.MSLanguage.MSSentence.realize_constantsVarsEquiv
      (L := OM.lang) v ψ).mp (h _ hψ)
  · intro h φ hφ
    let ψ := FirstOrder.MSLanguage.MSSentence.constantsVarsEquiv.symm φ
    have hψ : ψ ∈ asg.toConstantTheory := by
      change FirstOrder.MSLanguage.MSSentence.constantsVarsEquiv ψ ∈ asg.preds
      rwa [Equiv.apply_symm_apply]
    have hreal := (FirstOrder.MSLanguage.MSSentence.realize_constantsVarsEquiv
      (L := OM.lang) v ψ).mpr (h ψ hψ)
    rwa [Equiv.apply_symm_apply] at hreal

/-- Node-attribute satisfaction `asg.SatisfiesAttrs interp ρ` is equivalent to modeling
`asg.toConstantTheory` in `MSStructure.withConstants (asg.graph.valuation interp ρ)`. -/
theorem satisfiesAttrs_iff_models_toConstantTheory (asg : AbstractSceneGraph OM)
    (interp : OM.Interpretation)
    (ρ : ∀ u : asg.graph.Node, interp.ObjDom (asg.graph.nodeType u)) :
    asg.SatisfiesAttrs interp ρ ↔
      @FirstOrder.MSLanguage.MSTheory.Models _
        (OM.lang.withConstants asg.graph.NodeVar) interp.Carrier
        (FirstOrder.MSLanguage.MSStructure.withConstants
          (L := OM.lang) (asg.graph.valuation interp ρ))
        asg.toConstantTheory :=
  asg.realize_preds_iff_models_toConstantTheory interp (asg.graph.valuation interp ρ)

/-- Isomorphism between two Abstract Scene Graphs: a typed graph isomorphism between their
underlying graphs that transports the predicate formula set bijectively. -/
structure Iso (asg₁ asg₂ : AbstractSceneGraph OM) extends asg₁.graph.Iso asg₂.graph where
  /-- Transport of `asg₁.preds` along `toIso.formulaEquiv` equals `asg₂.preds`. -/
  preds_map : toIso.formulaEquiv '' asg₁.preds = asg₂.preds

namespace Iso
variable {asg₁ asg₂ asg₃ : AbstractSceneGraph OM}

@[ext (iff := false)]
theorem ext {e₁ e₂ : asg₁.Iso asg₂} (h : e₁.toIso = e₂.toIso) : e₁ = e₂ := by
  cases e₁; cases e₂; congr

/-- Identity isomorphism on an Abstract Scene Graph. -/
@[expose, refl] def refl (asg : AbstractSceneGraph OM) : asg.Iso asg where
  toIso := DirectedHeteroGraph.Iso.refl asg.graph
  preds_map := by
    have h : (DirectedHeteroGraph.Iso.refl asg.graph).formulaEquiv = Equiv.refl _ := by
      ext φ; change (DirectedHeteroGraph.Hom.id asg.graph).mapFormula φ = φ
      exact DirectedHeteroGraph.Hom.mapFormula_id φ
    simp [h]

/-- Inverse of an Abstract Scene Graph isomorphism. -/
@[expose, symm] def symm (e : asg₁.Iso asg₂) : asg₂.Iso asg₁ where
  toIso := e.toIso.symm
  preds_map := by
    have h : e.toIso.symm.formulaEquiv = e.toIso.formulaEquiv.symm := Equiv.ext fun _ ↦ rfl
    rw [h, ← e.preds_map, Equiv.symm_image_image]

/-- Composition of Abstract Scene Graph isomorphisms (`e₁` followed by `e₂`). -/
@[expose, trans] def trans (e₁ : asg₁.Iso asg₂) (e₂ : asg₂.Iso asg₃) : asg₁.Iso asg₃ where
  toIso := e₁.toIso.trans e₂.toIso
  preds_map := by
    have hfun : (e₁.toIso.trans e₂.toIso).formulaEquiv =
        e₁.toIso.formulaEquiv.trans e₂.toIso.formulaEquiv := by
      ext φ; change (e₁.toIso.toHom.comp e₂.toIso.toHom).mapFormula φ = _
      exact DirectedHeteroGraph.Hom.mapFormula_comp e₁.toIso.toHom e₂.toIso.toHom φ
    rw [hfun, Equiv.coe_trans, Set.image_comp, e₁.preds_map, e₂.preds_map]

/-- Predicate satisfaction is preserved and reflected along an ASG isomorphism via pullback. -/
theorem satisfiesAttrs_iff (e : asg₁.Iso asg₂) (interp : OM.Interpretation)
    (ρ₂ : ∀ x : asg₂.graph.Node, interp.ObjDom (asg₂.graph.nodeType x)) :
    asg₂.SatisfiesAttrs interp ρ₂ ↔
      asg₁.SatisfiesAttrs interp (e.toIso.toHom.pullbackAttrs interp ρ₂) := by
  rw [AbstractSceneGraph.satisfiesAttrs_iff, AbstractSceneGraph.satisfiesAttrs_iff, ← e.preds_map]
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact forall_congr' fun φ ↦ imp_congr_right fun _ ↦
    e.toIso.toHom.realize_mapFormula interp ρ₂ φ

/-- Isomorphic Abstract Scene Graphs specify equivalent concrete-graph satisfaction properties. -/
theorem exists_embedding_satisfiesAttrs_iff (e : asg₁.Iso asg₂)
    (G_C : DirectedHeteroGraph OM) (interp : OM.Interpretation)
    (ρ_C : ∀ z : G_C.Node, interp.ObjDom (G_C.nodeType z)) :
    (∃ emb₁ : asg₁.graph.Embedding G_C,
        asg₁.SatisfiesAttrs interp (emb₁.pullbackAttrs interp ρ_C)) ↔
      (∃ emb₂ : asg₂.graph.Embedding G_C,
        asg₂.SatisfiesAttrs interp (emb₂.pullbackAttrs interp ρ_C)) := by
  constructor
  · rintro ⟨emb₁, h₁⟩
    refine ⟨e.symm.toIso.toEmbedding.trans emb₁, ?_⟩
    rw [e.satisfiesAttrs_iff]
    change asg₁.SatisfiesAttrs interp
      (e.toIso.toHom.pullbackAttrs interp
        ((e.toIso.symm.toEmbedding.trans emb₁).pullbackAttrs interp ρ_C))
    rwa [e.toIso.pullbackAttrs_symm_trans emb₁ interp ρ_C]
  · rintro ⟨emb₂, h₂⟩
    refine ⟨e.toIso.toEmbedding.trans emb₂, ?_⟩
    rw [e.satisfiesAttrs_iff] at h₂; rwa [DirectedHeteroGraph.Embedding.pullbackAttrs_trans]

/-- Ego-anchored invariance of concrete-graph satisfaction under ASG isomorphism. -/
theorem exists_embedding_mem_satisfiesAttrs_iff (e : asg₁.Iso asg₂)
    (G_C : DirectedHeteroGraph OM) (ego : G_C.Node) (interp : OM.Interpretation)
    (ρ_C : ∀ z : G_C.Node, interp.ObjDom (G_C.nodeType z)) :
    (∃ emb₁ : asg₁.graph.Embedding G_C, ego ∈ Set.range emb₁.obj ∧
        asg₁.SatisfiesAttrs interp (emb₁.pullbackAttrs interp ρ_C)) ↔
      (∃ emb₂ : asg₂.graph.Embedding G_C, ego ∈ Set.range emb₂.obj ∧
        asg₂.SatisfiesAttrs interp (emb₂.pullbackAttrs interp ρ_C)) := by
  constructor
  · rintro ⟨emb₁, ⟨u₁, rfl⟩, h₁⟩
    refine ⟨e.symm.toIso.toEmbedding.trans emb₁, ⟨e.toIso.nodeEquiv u₁, ?_⟩, ?_⟩
    · exact congrArg emb₁.obj (e.toIso.nodeEquiv.symm_apply_apply u₁)
    · rw [e.satisfiesAttrs_iff]
      change asg₁.SatisfiesAttrs interp
        (e.toIso.toHom.pullbackAttrs interp
          ((e.toIso.symm.toEmbedding.trans emb₁).pullbackAttrs interp ρ_C))
      rwa [e.toIso.pullbackAttrs_symm_trans emb₁ interp ρ_C]
  · rintro ⟨emb₂, ⟨u₂, rfl⟩, h₂⟩
    refine ⟨e.toIso.toEmbedding.trans emb₂, ⟨e.toIso.nodeEquiv.symm u₂, ?_⟩, ?_⟩
    · exact congrArg emb₂.obj (e.toIso.nodeEquiv.apply_symm_apply u₂)
    · rw [e.satisfiesAttrs_iff] at h₂; rwa [DirectedHeteroGraph.Embedding.pullbackAttrs_trans]

end Iso
end AbstractSceneGraph

/-! ### 5. Real-Valued Static-Obstacle Braking Benchmark Instance -/

namespace BrakingExample

/-- Object classes in the static-obstacle braking Object Model (`vehicle` and `staticObj`). -/
inductive Class : Type
  /-- Dynamic vehicle participant (`ego`). -/ | vehicle : Class
  /-- Static obstacle participant (`obstacle`). -/ | staticObj : Class
  deriving DecidableEq, Repr

/-- Basic attribute types in the static-obstacle braking Object Model. -/
inductive Basic : Type
  /-- Longitudinal position in metres. -/ | position : Basic
  /-- Velocity in $\mathrm{m}/\mathrm{s}$. -/ | velocity : Basic
  /-- Acceleration in $\mathrm{m}/\mathrm{s}^2$. -/ | acceleration : Basic
  /-- Nonnegative scalar distance in metres. -/ | distance : Basic
  deriving DecidableEq, Repr

/-- Typed attributes per object class in `BrakingExample`. -/
inductive ClassAttr : Class → Type
  /-- Vehicle longitudinal position. -/ | vehPos : ClassAttr .vehicle
  /-- Vehicle velocity. -/ | vehVel : ClassAttr .vehicle
  /-- Vehicle acceleration. -/ | vehAcc : ClassAttr .vehicle
  /-- Static-obstacle longitudinal position. -/ | obsPos : ClassAttr .staticObj
  /-- Static-obstacle velocity. -/ | obsVel : ClassAttr .staticObj
  deriving DecidableEq

/-- `ClassAttr c` is finite for every class `c`. -/
instance instFintypeClassAttr : ∀ c, Fintype (ClassAttr c)
  | .vehicle => { elems := {.vehPos, .vehVel, .vehAcc}, complete := fun a ↦ by cases a <;> simp }
  | .staticObj => { elems := {.obsPos, .obsVel}, complete := fun a ↦ by cases a <;> simp }

/-- Basic sort of each attribute in `ClassAttr`. -/
@[expose] def classAttrType : ∀ {c : Class}, ClassAttr c → Basic
  | _, .vehPos => .position | _, .vehVel => .velocity | _, .vehAcc => .acceleration
  | _, .obsPos => .position | _, .obsVel => .velocity

/-- Spatial relationship labels in `BrakingExample`. -/
inductive Rel : Type
  /-- Spatial `inFrontOf` relationship between traffic participants. -/ | inFrontOf : Rel
  deriving DecidableEq, Repr

/-- Function symbols of the braking signature over `Class ⊕ Basic`. -/
inductive FuncSym : (n : ℕ) → (Fin n → Class ⊕ Basic) → (Class ⊕ Basic) → Type
  /-- Constant $0$ of velocity sort. -/ | zeroVel : FuncSym 0 Fin.elim0 (Sum.inr .velocity)
  /-- Constant $20\,\mathrm{m}$ of distance sort. -/
  | twentyDist : FuncSym 0 Fin.elim0 (Sum.inr .distance)
  /-- Accessor extracting vehicle acceleration. -/
  | getVehAcc : FuncSym 1 ![Sum.inl .vehicle] (Sum.inr .acceleration)
  /-- Accessor extracting static-obstacle velocity. -/
  | getObsVel : FuncSym 1 ![Sum.inl .staticObj] (Sum.inr .velocity)
  /-- Pairwise longitudinal distance $|\mathrm{ego}.\mathrm{pos} - \mathrm{obs}.\mathrm{pos}|$. -/
  | pairDist : FuncSym 2 ![Sum.inl .vehicle, Sum.inl .staticObj] (Sum.inr .distance)

/-- Predicate symbols of the braking signature over `Class ⊕ Basic`. -/
inductive PredSym : (n : ℕ) → (Fin n → Class ⊕ Basic) → Type
  /-- Braking predicate ($a < 0$) on acceleration sort. -/
  | isBraking : PredSym 1 ![Sum.inr .acceleration]
  /-- Comparison predicate ($d_1 \le d_2$) on distance sort. -/
  | distLe : PredSym 2 ![Sum.inr .distance, Sum.inr .distance]

/-- Object Model for the static-obstacle braking property. -/
@[expose] def brakingOM : ObjectModel where
  ObjClass := Class
  BasicType := Basic
  Attr := ClassAttr
  attrType := classAttrType
  lang := ⟨FuncSym, PredSym⟩
  RelType := Rel
  allowedRels := Set.univ

/-- Real-valued basic domains $\mathcal{D}(t) = \mathbb{R}$ for every basic sort $t$. -/
abbrev brakingValDom : Basic → Type := fun _ ↦ ℝ

/-- Multi-sorted $\mathbb{R}$-structure interpreting `FuncSym` and `PredSym` on records. -/
@[expose, instance_reducible] noncomputable def brakingMSStruct :
    brakingOM.lang.MSStructure
      (Sum.elim (brakingOM.AttributeRecord brakingValDom) brakingValDom) where
  funMap {_ _ _} sym x :=
    match sym with
    | .zeroVel => (0 : ℝ)
    | .twentyDist => ((20 : ℕ) : ℝ)
    | .getVehAcc => (x 0 : brakingOM.AttributeRecord brakingValDom .vehicle) .vehAcc
    | .getObsVel => (x 0 : brakingOM.AttributeRecord brakingValDom .staticObj) .obsVel
    | .pairDist =>
      let p₁ : ℝ := (x 0 : brakingOM.AttributeRecord brakingValDom .vehicle) .vehPos
      let p₂ : ℝ := (x 1 : brakingOM.AttributeRecord brakingValDom .staticObj) .obsPos
      (|p₁ - p₂| : ℝ)
  relMap {_ _} r :=
    match r with
    | .isBraking => { x | let a : ℝ := x 0; a < 0 }
    | .distLe => { x | let d₁ : ℝ := x 0; let d₂ : ℝ := x 1; d₁ ≤ d₂ }

/-- Canonical real-valued `AttributeRecord` interpretation of `brakingOM`. -/
@[expose] noncomputable def brakingInterp : brakingOM.Interpretation :=
  ObjectModel.Interpretation.ofAttributeRecords brakingOM brakingValDom brakingMSStruct

/-- Vertex type of the two-node abstract scene graph (`ego` and `obstacle`). -/
inductive BrakingNode : Type
  /-- Automated driving ego-vehicle vertex. -/ | ego : BrakingNode
  /-- Static obstacle vertex. -/ | obstacle : BrakingNode
  deriving DecidableEq, Repr

/-- `BrakingNode` has two elements. -/
instance instFintypeBrakingNode : Fintype BrakingNode where
  elems := {.ego, .obstacle}
  complete u := by cases u <;> simp

/-- Quiver on `BrakingNode` with a single directed edge `obstacle ⟶ ego`. -/
instance instQuiverBrakingNode : Quiver BrakingNode where
  Hom | .obstacle, .ego => PUnit | _, _ => PEmpty

/-- Underlying directed heterogeneous multigraph $G_A$ of the braking example. -/
@[expose] def brakingGraph : DirectedHeteroGraph brakingOM where
  Node := BrakingNode
  nodeType | .ego => .vehicle | .obstacle => .staticObj
  edgeType _ := .inFrontOf
  edge_allowed _ := Set.mem_univ _

/-- Abstract Scene Graph $ASG = (G_A, D)$ for the static-obstacle braking property. -/
@[expose] def brakingASG : AbstractSceneGraph brakingOM where
  graph := brakingGraph
  preds :=
    { brakingGraph.unaryAttrEqFormula .obstacle FuncSym.getObsVel FuncSym.zeroVel,
      brakingGraph.unaryAttrRelFormula .ego FuncSym.getVehAcc PredSym.isBraking,
      brakingGraph.binaryFuncRelFormula .ego .obstacle
        FuncSym.pairDist FuncSym.twentyDist PredSym.distLe }

/-- Safe braking attribute assignment ($x_{\mathrm{ego}} = 0$, $a_{\mathrm{ego}} = -1$). -/
@[expose] def safeBrakingAttrs :
    ∀ u : brakingASG.graph.Node, brakingInterp.ObjDom (brakingASG.graph.nodeType u)
  | .ego => fun (a : ClassAttr .vehicle) ↦
    match a with | .vehPos => (0 : ℝ) | .vehVel => (10 : ℝ) | .vehAcc => (-1 : ℝ)
  | .obstacle => fun (a : ClassAttr .staticObj) ↦
    match a with | .obsPos => (1 : ℝ) | .obsVel => (0 : ℝ)

/-- Non-braking attribute assignment violating braking ($a_{\mathrm{ego}} = 1 \ge 0$). -/
@[expose] def nonBrakingAttrs :
    ∀ u : brakingASG.graph.Node, brakingInterp.ObjDom (brakingASG.graph.nodeType u)
  | .ego => fun (a : ClassAttr .vehicle) ↦
    match a with | .vehPos => (0 : ℝ) | .vehVel => (10 : ℝ) | .vehAcc => (1 : ℝ)
  | .obstacle => fun (a : ClassAttr .staticObj) ↦
    match a with | .obsPos => (1 : ℝ) | .obsVel => (0 : ℝ)

/-- Positive benchmark theorem: `safeBrakingAttrs` satisfies `brakingASG`. -/
theorem satisfies_safeBrakingAttrs :
    brakingASG.SatisfiesAttrs brakingInterp safeBrakingAttrs := by
  rintro φ (rfl | rfl | rfl)
  · exact (brakingGraph.realize_unaryAttrEqFormula brakingInterp safeBrakingAttrs _ _ _).mpr rfl
  · exact (brakingGraph.realize_unaryAttrRelFormula brakingInterp safeBrakingAttrs _ _ _).mpr
      (neg_lt_zero.mpr zero_lt_one)
  · refine (brakingGraph.realize_binaryFuncRelFormula
      brakingInterp safeBrakingAttrs _ _ _ _ _).mpr ?_
    change |(0 : ℝ) - 1| ≤ ((20 : ℕ) : ℝ)
    rw [zero_sub, abs_neg, abs_one]; exact_mod_cast (by decide : 1 ≤ 20)

/-- Negative benchmark theorem: `nonBrakingAttrs` violates `brakingASG` ($1 \not< 0$). -/
theorem not_satisfies_nonBrakingAttrs :
    ¬ brakingASG.SatisfiesAttrs brakingInterp nonBrakingAttrs := by
  intro h
  have hacc := (brakingGraph.realize_unaryAttrRelFormula brakingInterp nonBrakingAttrs _ _ _).mp
    (h _ (Or.inr (Or.inl rfl)))
  change (1 : ℝ) < 0 at hacc; exact not_lt_of_ge zero_le_one hacc

end BrakingExample
end Papers.arxiv_2511_14430

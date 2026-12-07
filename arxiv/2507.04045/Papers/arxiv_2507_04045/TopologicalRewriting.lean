module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adya Musson-Leymarie, "Computing in
   complete local equicharacteristic Noetherian rings via topological rewriting on commutative
   formal power series", arXiv:2507.04045v1, https://arxiv.org/abs/2507.04045, DOI:
   https://doi.org/10.1007/s11786-025-00618-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Logic.ProofTheory.Rewriting
public import Mathlib.Logic.Relation
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.Separation.Basic
public import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Abstract Topological Rewriting

This module formalizes Section 2 of Adya Musson-Leymarie, *Computing in complete local
equicharacteristic Noetherian rings via topological rewriting on commutative formal power series*
(arXiv:2507.04045v1), covering the abstract theory of topological rewriting systems:

* The topological rewriting relation `topRew`, defined as the closure of the reflexive-transitive
  closure of the base reduction relation in the product of the discrete topology with the ambient
  topology, together with its neighborhood, closure, sequential (in first-countable spaces), and
  metric characterizations.
* Normal forms (`Relation.IsNormalForm`, `isNormalForm_iff_set_empty`), their characterization in
  `T1Space`s and for irreflexive reduction relations, normalisation, and the normal form
  properties (`HasNormalFormProp`, `HasUniqueNormalFormProp`, `HasUniqueNormalForms`) together with
  their equivalences.
* Finitary and infinitary topological confluence, globally attractive normal forms in metric
  spaces, and the main theorem showing that finitary topological confluence together with
  transitivity, normalisation, and global attractivity of normal forms implies the unique normal
  form property and the normal form property.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2507_04045

open Filter
open scoped Topology

/-! ### Topological rewriting relation and characterizations -/

/-- The topological rewriting relation of a topological rewriting system `(X, τ, r)`, defined as
the topological closure of `Relation.ReflTransGen r` in `X × X` equipped with the product of the
discrete topology on `X` and `τ`. -/
def topRew {X : Type*} [τ : TopologicalSpace X] (r : X → X → Prop) (a b : X) : Prop :=
  (a, b) ∈ @closure (X × X) (@instTopologicalSpaceProd X X ⊥ τ)
    {p | Relation.ReflTransGen r p.1 p.2}

/-- Definitional characterization of `topRew`. -/
theorem topRew_def {X : Type*} [τ : TopologicalSpace X] (r : X → X → Prop) (a b : X) :
    topRew r a b ↔
      (a, b) ∈ @closure (X × X) (@instTopologicalSpaceProd X X ⊥ τ)
        {p | Relation.ReflTransGen r p.1 p.2} := by
  rfl

/-- Neighborhood characterization of the topological rewriting relation: `topRew r a b` holds if
and only if every neighborhood of `b` contains an element reachable from `a` in finitely many
`r`-steps. -/
theorem topRew_iff_forall_nhds {X : Type*} [τ : TopologicalSpace X] {r : X → X → Prop}
    {a b : X} :
    topRew r a b ↔ ∀ U ∈ 𝓝 b, ∃ c ∈ U, Relation.ReflTransGen r a c := by
  let τprod : TopologicalSpace (X × X) := @instTopologicalSpaceProd X X ⊥ τ
  have hdisc : @DiscreteTopology X ⊥ := @DiscreteTopology.mk X ⊥ rfl
  rw [topRew_def, @mem_closure_iff_nhds (X × X) τprod]
  constructor
  · intro h U hU
    have hnhds : ({a} : Set X) ×ˢ U ∈ @nhds (X × X) τprod (a, b) := by
      rw [@nhds_prod_eq X X ⊥ τ a b, @nhds_discrete X ⊥ hdisc]
      exact Filter.prod_mem_prod (by simp) hU
    obtain ⟨⟨a', c⟩, ⟨ha', hc⟩, hrel⟩ := h _ hnhds
    simp only [Set.mem_singleton_iff] at ha'
    subst ha'
    exact ⟨c, hc, hrel⟩
  · intro h V hV
    rw [@nhds_prod_eq X X ⊥ τ a b, @nhds_discrete X ⊥ hdisc, Filter.mem_prod_iff] at hV
    obtain ⟨W, hW, U, hU, hWU⟩ := hV
    obtain ⟨c, hc, hrel⟩ := h U hU
    have haW : a ∈ W := by simpa using hW
    exact ⟨(a, c), hWU ⟨haW, hc⟩, hrel⟩

/-- Closure characterization of the topological rewriting relation. -/
theorem topRew_iff_mem_closure {X : Type*} [TopologicalSpace X] {r : X → X → Prop} {a b : X} :
    topRew r a b ↔ b ∈ closure {c | Relation.ReflTransGen r a c} := by
  rw [topRew_iff_forall_nhds, mem_closure_iff_nhds]
  constructor
  · intro h U hU
    obtain ⟨c, hc, hrel⟩ := h U hU
    exact ⟨c, hc, hrel⟩
  · intro h U hU
    obtain ⟨c, hc, hrel⟩ := h U hU
    exact ⟨c, hc, hrel⟩

/-- Sequential characterization of the topological rewriting relation in a first-countable
topological space. -/
theorem topRew_iff_exists_seq_tendsto {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    {r : X → X → Prop} {a b : X} :
    topRew r a b ↔
      ∃ h : ℕ → X, (∀ k, Relation.ReflTransGen r a (h k)) ∧ Tendsto h atTop (𝓝 b) := by
  rw [topRew_iff_mem_closure, mem_closure_iff_seq_limit]
  rfl

/-- Metric characterization of the topological rewriting relation. -/
theorem topRew_iff_forall_dist_lt {X : Type*} [MetricSpace X] {r : X → X → Prop} {a b : X} :
    topRew r a b ↔ ∀ ε > 0, ∃ c, dist c b < ε ∧ Relation.ReflTransGen r a c := by
  rw [topRew_iff_mem_closure, Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨c, hrel, hdist⟩ := h ε hε
    exact ⟨c, by rwa [dist_comm], hrel⟩
  · intro h ε hε
    obtain ⟨c, hdist, hrel⟩ := h ε hε
    exact ⟨c, hrel, by rwa [dist_comm]⟩

/-- The reflexive-transitive closure of `r` is a subrelation of `topRew r`. -/
theorem reflTransGen_le_topRew {X : Type*} [TopologicalSpace X] {r : X → X → Prop} {a b : X}
    (h : Relation.ReflTransGen r a b) : topRew r a b :=
  topRew_iff_mem_closure.mpr (subset_closure h)

/-- The base reduction relation `r` is a subrelation of `topRew r`. -/
theorem single_to_topRew {X : Type*} [TopologicalSpace X] {r : X → X → Prop} {a b : X}
    (h : r a b) : topRew r a b :=
  reflTransGen_le_topRew (Relation.ReflTransGen.single h)

/-- The topological rewriting relation is reflexive. -/
theorem topRew_refl {X : Type*} [TopologicalSpace X] {r : X → X → Prop} (a : X) :
    topRew r a a :=
  reflTransGen_le_topRew Relation.ReflTransGen.refl

/-- Under the discrete topology, the topological rewriting relation coincides with the
reflexive-transitive closure of the base reduction relation. -/
theorem topRew_eq_reflTransGen_of_discreteTopology {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] {r : X → X → Prop} :
    topRew r = Relation.ReflTransGen r := by
  funext a b
  apply propext
  constructor
  · intro h
    obtain ⟨c, hc, hrel⟩ := topRew_iff_forall_nhds.mp h {b} ((isOpen_discrete {b}).mem_nhds rfl)
    rw [Set.mem_singleton_iff] at hc
    rwa [← hc]
  · exact reflTransGen_le_topRew

/-- If `s` is a subrelation of `topRew r` and `topRew r` is transitive, then the
reflexive-transitive closure of `s` is a subrelation of `topRew r`. -/
theorem reflTransGen_le_topRew_of_sub_of_trans {X : Type*} [TopologicalSpace X]
    {r s : X → X → Prop} (hsub : ∀ a b, s a b → topRew r a b)
    (htrans : ∀ a b c, topRew r a b → topRew r b c → topRew r a c) {a b : X}
    (h : Relation.ReflTransGen s a b) : topRew r a b := by
  induction h with
  | refl => exact topRew_refl a
  | tail _ hstep ih => exact htrans _ _ _ ih (hsub _ _ hstep)

/-! ### Normal forms and their characterizations -/

/-- Set-theoretic characterization of normal forms: the set of one-step reducts is empty. -/
theorem isNormalForm_iff_set_empty {X : Type*} {r : X → X → Prop} {a : X} :
    Relation.IsNormalForm r a ↔ {b | r a b} = ∅ := by
  simp [Set.eq_empty_iff_forall_notMem]

/-- In a `T1Space`, if `a` is a normal form and `topRew r a b`, then `b = a`. -/
theorem eq_of_isNormalForm_of_topRew {X : Type*} [TopologicalSpace X] [T1Space X]
    {r : X → X → Prop} {a b : X} (ha : Relation.IsNormalForm r a) (h : topRew r a b) :
    b = a := by
  by_contra hne
  have hmem : ({a}ᶜ : Set X) ∈ 𝓝 b := isOpen_compl_singleton.mem_nhds hne
  obtain ⟨c, hc, hrel⟩ := topRew_iff_forall_nhds.mp h ({a}ᶜ) hmem
  exact hc (Relation.eq_of_isNormalForm_of_reflTransGen ha hrel).symm

/-- If `r` is irreflexive and the only element reachable from `a` via `topRew r` is `a` itself,
then `a` is a normal form of `r`. -/
theorem isNormalForm_of_forall_topRew_eq {X : Type*} [TopologicalSpace X] {r : X → X → Prop}
    {a : X} (hirr : ∀ x, ¬ r x x) (h : ∀ b, topRew r a b → b = a) :
    Relation.IsNormalForm r a := by
  intro b hab
  have hba : b = a := h b (single_to_topRew hab)
  rw [hba] at hab
  exact hirr a hab

/-! ### Normalisation and normal form properties -/

/-- A rewriting system with base relation `r` is normalising with respect to `s` if every element
reduces via `Relation.ReflTransGen s` to a normal form of `r`. -/
def IsNormalising {X : Type*} (r s : X → X → Prop) : Prop :=
  ∀ a, ∃ b, Relation.IsNormalForm r b ∧ Relation.ReflTransGen s a b

/-- Definitional unfolding of `IsNormalising`. -/
theorem isNormalising_def {X : Type*} :
    @IsNormalising X =
      fun r s => ∀ a, ∃ b, Relation.IsNormalForm r b ∧ Relation.ReflTransGen s a b := by
  rfl

/-- Characterization of `IsNormalising`. -/
theorem isNormalising_iff {X : Type*} {r s : X → X → Prop} :
    IsNormalising r s ↔ ∀ a, ∃ b, Relation.IsNormalForm r b ∧ Relation.ReflTransGen s a b := by
  rfl

/-- Normalisation is monotone in the reachability relation `s`. -/
theorem IsNormalising.mono {X : Type*} {r s₁ s₂ : X → X → Prop} (hsub : ∀ a b, s₁ a b → s₂ a b)
    (h : IsNormalising r s₁) : IsNormalising r s₂ := by
  intro a
  obtain ⟨b, hb, hab⟩ := h a
  exact ⟨b, hb, Relation.ReflTransGen.mono hsub a b hab⟩

/-- A rewriting system has the normal form property with respect to `s` if whenever `a` is
`s`-equivalent to a normal form `b`, then `a` reduces to `b` via `Relation.ReflTransGen s`. -/
def HasNormalFormProp {X : Type*} (r s : X → X → Prop) : Prop :=
  ∀ a b, Relation.IsNormalForm r b → Relation.EqvGen s a b → Relation.ReflTransGen s a b

/-- Definitional unfolding of `HasNormalFormProp`. -/
theorem hasNormalFormProp_def {X : Type*} :
    @HasNormalFormProp X =
      fun r s =>
        ∀ a b, Relation.IsNormalForm r b → Relation.EqvGen s a b → Relation.ReflTransGen s a b := by
  rfl

/-- Characterization of `HasNormalFormProp`. -/
theorem hasNormalFormProp_iff {X : Type*} {r s : X → X → Prop} :
    HasNormalFormProp r s ↔
      ∀ a b, Relation.IsNormalForm r b → Relation.EqvGen s a b → Relation.ReflTransGen s a b := by
  rfl

/-- A rewriting system has the unique normal form property with respect to `s` if any two
`s`-equivalent normal forms are equal. -/
def HasUniqueNormalFormProp {X : Type*} (r s : X → X → Prop) : Prop :=
  ∀ a b, Relation.IsNormalForm r a → Relation.IsNormalForm r b → Relation.EqvGen s a b → a = b

/-- Definitional unfolding of `HasUniqueNormalFormProp`. -/
theorem hasUniqueNormalFormProp_def {X : Type*} :
    @HasUniqueNormalFormProp X =
      fun r s =>
        ∀ a b, Relation.IsNormalForm r a → Relation.IsNormalForm r b →
          Relation.EqvGen s a b → a = b := by
  rfl

/-- Characterization of `HasUniqueNormalFormProp`. -/
theorem hasUniqueNormalFormProp_iff {X : Type*} {r s : X → X → Prop} :
    HasUniqueNormalFormProp r s ↔
      ∀ a b, Relation.IsNormalForm r a → Relation.IsNormalForm r b →
        Relation.EqvGen s a b → a = b := by
  rfl

/-- A rewriting system has unique normal forms reached by `s` if any two normal forms reachable
from a common element via `Relation.ReflTransGen s` are equal. -/
def HasUniqueNormalForms {X : Type*} (r s : X → X → Prop) : Prop :=
  ∀ a b c, Relation.IsNormalForm r b → Relation.IsNormalForm r c →
    Relation.ReflTransGen s a b → Relation.ReflTransGen s a c → b = c

/-- Definitional unfolding of `HasUniqueNormalForms`. -/
theorem hasUniqueNormalForms_def {X : Type*} :
    @HasUniqueNormalForms X =
      fun r s => ∀ a b c, Relation.IsNormalForm r b → Relation.IsNormalForm r c →
        Relation.ReflTransGen s a b → Relation.ReflTransGen s a c → b = c := by
  rfl

/-- Characterization of `HasUniqueNormalForms`. -/
theorem hasUniqueNormalForms_iff {X : Type*} {r s : X → X → Prop} :
    HasUniqueNormalForms r s ↔
      ∀ a b c, Relation.IsNormalForm r b → Relation.IsNormalForm r c →
        Relation.ReflTransGen s a b → Relation.ReflTransGen s a c → b = c := by
  rfl

private theorem reflTransGen_to_eqvGen {X : Type*} {s : X → X → Prop} {a b : X}
    (h : Relation.ReflTransGen s a b) : Relation.EqvGen s a b := by
  induction h with
  | refl => exact Relation.EqvGen.refl a
  | tail _ hstep ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hstep)

/-- The unique normal form property implies unique normal forms reached by `s`. -/
theorem hasUniqueNormalForms_of_hasUniqueNormalFormProp {X : Type*} {r s : X → X → Prop}
    (h : HasUniqueNormalFormProp r s) : HasUniqueNormalForms r s := by
  intro a b c hb hc hab hac
  have heqv : Relation.EqvGen s b c :=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (reflTransGen_to_eqvGen hab))
      (reflTransGen_to_eqvGen hac)
  exact h b c hb hc heqv

private theorem eq_of_isNormalForm_of_reflTransGen_sub_topRew {X : Type*} [TopologicalSpace X]
    [T1Space X] {r s : X → X → Prop} (hsub : ∀ a b, s a b → topRew r a b) {a b : X}
    (ha : Relation.IsNormalForm r a) (h : Relation.ReflTransGen s a b) : a = b := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | @head x y hstep _ ih =>
    have hyx : y = x := eq_of_isNormalForm_of_topRew ha (hsub x y hstep)
    rw [← hyx]
    exact ih (hyx ▸ ha)

/-- In a `T1Space`, if `s` is a subrelation of `topRew r`, then the normal form property implies
the unique normal form property. -/
theorem hasUniqueNormalFormProp_of_hasNormalFormProp {X : Type*} [TopologicalSpace X] [T1Space X]
    {r s : X → X → Prop} (hsub : ∀ a b, s a b → topRew r a b) (h : HasNormalFormProp r s) :
    HasUniqueNormalFormProp r s := by
  intro a b ha hb heqv
  exact eq_of_isNormalForm_of_reflTransGen_sub_topRew hsub ha (h a b hb heqv)

/-- If a system is normalising with respect to `s`, then the unique normal form property implies
the normal form property. -/
theorem hasNormalFormProp_of_hasUniqueNormalFormProp {X : Type*} {r s : X → X → Prop}
    (hnorm : IsNormalising r s) (h : HasUniqueNormalFormProp r s) : HasNormalFormProp r s := by
  intro a b hb heqv
  obtain ⟨c, hc, hac⟩ := hnorm a
  have hcb : Relation.EqvGen s c b :=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (reflTransGen_to_eqvGen hac)) heqv
  have heq : c = b := h c b hc hb hcb
  rwa [← heq]

/-- If a system is normalising with respect to `s`, then unique normal forms reached by `s`
imply the unique normal form property. -/
theorem hasUniqueNormalFormProp_of_hasUniqueNormalForms {X : Type*} {r s : X → X → Prop}
    (hnorm : IsNormalising r s) (h : HasUniqueNormalForms r s) : HasUniqueNormalFormProp r s := by
  have key : ∀ {x y}, Relation.EqvGen s x y →
      ∀ u v, Relation.IsNormalForm r u → Relation.IsNormalForm r v →
        Relation.ReflTransGen s x u → Relation.ReflTransGen s y v → u = v := by
    intro x y hxy
    induction hxy with
    | rel x y hstep =>
      intro u v hu hv hxu hyv
      exact h x u v hu hv hxu (Relation.ReflTransGen.head hstep hyv)
    | refl x =>
      intro u v hu hv hxu hxv
      exact h x u v hu hv hxu hxv
    | symm x y _ ih =>
      intro u v hu hv hyu hxv
      exact (ih v u hv hu hxv hyu).symm
    | trans x y z _ _ ihxy ihyz =>
      intro u v hu hv hxu hzv
      obtain ⟨w, hw, hyw⟩ := hnorm y
      exact (ihxy u w hu hw hxu hyw).trans (ihyz w v hw hv hyw hzv)
  intro a b ha hb heqv
  exact key heqv a b ha hb Relation.ReflTransGen.refl Relation.ReflTransGen.refl

/-! ### Topological confluence -/

/-- A topological rewriting system is finitary topologically confluent if every pair of finite
reduction paths from a common element can be joined via `topRew r`. -/
def IsFinitaryTopConfluent {X : Type*} [TopologicalSpace X] (r : X → X → Prop) : Prop :=
  ∀ a b c, Relation.ReflTransGen r a b → Relation.ReflTransGen r a c →
    ∃ d, topRew r b d ∧ topRew r c d

/-- Definitional unfolding of `IsFinitaryTopConfluent`. -/
theorem isFinitaryTopConfluent_def {X : Type*} [TopologicalSpace X] :
    @IsFinitaryTopConfluent X _ =
      fun r => ∀ a b c, Relation.ReflTransGen r a b → Relation.ReflTransGen r a c →
        ∃ d, topRew r b d ∧ topRew r c d := by
  rfl

/-- Characterization of `IsFinitaryTopConfluent`. -/
theorem isFinitaryTopConfluent_iff {X : Type*} [TopologicalSpace X] {r : X → X → Prop} :
    IsFinitaryTopConfluent r ↔
      ∀ a b c, Relation.ReflTransGen r a b → Relation.ReflTransGen r a c →
        ∃ d, topRew r b d ∧ topRew r c d := by
  rfl

/-- A topological rewriting system is infinitary topologically confluent if every pair of
`topRew r`-reducts from a common element can be joined via `topRew r`. -/
def IsInfinitaryTopConfluent {X : Type*} [TopologicalSpace X] (r : X → X → Prop) : Prop :=
  ∀ a b c, topRew r a b → topRew r a c → ∃ d, topRew r b d ∧ topRew r c d

/-- Definitional unfolding of `IsInfinitaryTopConfluent`. -/
theorem isInfinitaryTopConfluent_def {X : Type*} [TopologicalSpace X] :
    @IsInfinitaryTopConfluent X _ =
      fun r => ∀ a b c, topRew r a b → topRew r a c → ∃ d, topRew r b d ∧ topRew r c d := by
  rfl

/-- Characterization of `IsInfinitaryTopConfluent`. -/
theorem isInfinitaryTopConfluent_iff {X : Type*} [TopologicalSpace X] {r : X → X → Prop} :
    IsInfinitaryTopConfluent r ↔
      ∀ a b c, topRew r a b → topRew r a c → ∃ d, topRew r b d ∧ topRew r c d := by
  rfl

/-- Infinitary topological confluence implies finitary topological confluence. -/
theorem IsInfinitaryTopConfluent.finitary {X : Type*} [TopologicalSpace X] {r : X → X → Prop}
    (h : IsInfinitaryTopConfluent r) : IsFinitaryTopConfluent r :=
  fun a b c hab hac => h a b c (reflTransGen_le_topRew hab) (reflTransGen_le_topRew hac)

/-! ### Attractivity of normal forms in metric spaces -/

/-- A topological rewriting system on a metric space has globally attractive normal forms if
topological rewriting never increases the distance to any normal form. -/
def HasGloballyAttractiveNF {X : Type*} [MetricSpace X] (r : X → X → Prop) : Prop :=
  ∀ c, Relation.IsNormalForm r c → ∀ a b, topRew r a b → dist b c ≤ dist a c

/-- Definitional characterization of `HasGloballyAttractiveNF`. -/
theorem hasGloballyAttractiveNF_def {X : Type*} [MetricSpace X] (r : X → X → Prop) :
    HasGloballyAttractiveNF r ↔
      ∀ c, Relation.IsNormalForm r c → ∀ a b, topRew r a b → dist b c ≤ dist a c := by
  rfl

/-- Global attractivity of normal forms is equivalent to non-expansion of distance to normal
forms under single `r`-steps. -/
theorem hasGloballyAttractiveNF_iff_one_step {X : Type*} [MetricSpace X] {r : X → X → Prop} :
    HasGloballyAttractiveNF r ↔
      ∀ c, Relation.IsNormalForm r c → ∀ a b, r a b → dist b c ≤ dist a c := by
  constructor
  · intro h c hc a b hab
    exact h c hc a b (single_to_topRew hab)
  · intro h c hc a b hab
    have hmulti : ∀ {x y}, Relation.ReflTransGen r x y → dist y c ≤ dist x c := by
      intro x y hxy
      induction hxy with
      | refl => exact le_rfl
      | tail _ hstep ih => exact (h c hc _ _ hstep).trans ih
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨d, hd, had⟩ := topRew_iff_forall_dist_lt.mp hab ε hε
    have h1 : dist b c ≤ dist b d + dist d c := dist_triangle b d c
    have h2 : dist b d = dist d b := dist_comm b d
    have h3 : dist d c ≤ dist a c := hmulti had
    linarith

/-! ### Finitary topological confluence and uniqueness of normal forms -/

/-- In a metric space, if `s` is a subrelation of a transitive `topRew r`, normal forms are
globally attractive, and `r` is finitary topologically confluent, then the system has unique
normal forms reached by `s`. -/
theorem hasUniqueNormalForms_of_isFinitaryTopConfluent {X : Type*} [MetricSpace X]
    {r s : X → X → Prop} (hsub : ∀ a b, s a b → topRew r a b)
    (htrans : ∀ a b c, topRew r a b → topRew r b c → topRew r a c)
    (hattr : HasGloballyAttractiveNF r) (hconf : IsFinitaryTopConfluent r) :
    HasUniqueNormalForms r s := by
  intro x α α' hα hα' hxα hxα'
  have htopα : topRew r x α := reflTransGen_le_topRew_of_sub_of_trans hsub htrans hxα
  have htopα' : topRew r x α' := reflTransGen_le_topRew_of_sub_of_trans hsub htrans hxα'
  rw [← dist_le_zero]
  apply le_of_forall_pos_le_add
  intro ε hε
  have hρ : 0 < ε / 2 := half_pos hε
  obtain ⟨y, hy, hxy⟩ := topRew_iff_forall_dist_lt.mp htopα (ε / 2) hρ
  obtain ⟨y', hy', hxy'⟩ := topRew_iff_forall_dist_lt.mp htopα' (ε / 2) hρ
  obtain ⟨z, hyz, hy'z⟩ := hconf x y y' hxy hxy'
  have hzα : dist z α ≤ dist y α := hattr α hα y z hyz
  have hzα' : dist z α' ≤ dist y' α' := hattr α' hα' y' z hy'z
  have htri : dist α α' ≤ dist α z + dist z α' := dist_triangle α z α'
  have hsym : dist α z = dist z α := dist_comm α z
  linarith

/-- In a metric space, if `topRew r` is transitive, the system is normalising with respect to a
subrelation `s` of `topRew r`, normal forms are globally attractive, and the system is finitary
topologically confluent, then it has the unique normal form property with respect to `s`. -/
theorem hasUniqueNormalFormProp_of_isFinitaryTopConfluent {X : Type*} [MetricSpace X]
    {r s : X → X → Prop} (hsub : ∀ a b, s a b → topRew r a b)
    (htrans : ∀ a b c, topRew r a b → topRew r b c → topRew r a c)
    (hnorm : IsNormalising r s) (hattr : HasGloballyAttractiveNF r)
    (hconf : IsFinitaryTopConfluent r) : HasUniqueNormalFormProp r s :=
  hasUniqueNormalFormProp_of_hasUniqueNormalForms hnorm
    (hasUniqueNormalForms_of_isFinitaryTopConfluent hsub htrans hattr hconf)

/-- Under the same hypotheses as `hasUniqueNormalFormProp_of_isFinitaryTopConfluent`, the system
has the normal form property with respect to `s`. -/
theorem hasNormalFormProp_of_isFinitaryTopConfluent {X : Type*} [MetricSpace X]
    {r s : X → X → Prop} (hsub : ∀ a b, s a b → topRew r a b)
    (htrans : ∀ a b c, topRew r a b → topRew r b c → topRew r a c)
    (hnorm : IsNormalising r s) (hattr : HasGloballyAttractiveNF r)
    (hconf : IsFinitaryTopConfluent r) : HasNormalFormProp r s :=
  hasNormalFormProp_of_hasUniqueNormalFormProp hnorm
    (hasUniqueNormalFormProp_of_isFinitaryTopConfluent hsub htrans hnorm hattr hconf)

end Papers.arxiv_2507_04045

end

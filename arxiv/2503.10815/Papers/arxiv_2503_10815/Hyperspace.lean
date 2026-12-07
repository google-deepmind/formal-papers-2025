module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Earnest Akofor, "Set-valued metrics and generalized Hausdorff distances", arXiv:2503.10815
(2026-03-11), https://arxiv.org/abs/2503.10815. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Sets.Compacts

import Mathlib.Topology.MetricSpace.Bounded

/-!
# Hyperspaces, Unordering Quotients, and Hausdorff Distance Representations

Formalizes the preliminary hyperspace carriers, unordering quotient maps, and equivalent
characterizations of the Pompeiu--Hausdorff distance from Section 1.1 of Earnest Akofor,
*Set-valued metrics and generalized Hausdorff distances* (`arXiv:2503.10815`, `2026-03-11`).

## Main declarations

- `NonemptyCloseds`, `NonemptyCloseds.singletons`: nonempty closed subsets $Cl(X)$ of a topological
  space $X$, singleton family $\mathrm{Singlt}(X)$, and isometric singleton embedding `{x}` for
  $T_1$ / metric spaces.
- `BoundedCloseds`, `nonemptyCompactsToBoundedCloseds`: nonempty bounded closed subsets $BCl(X)$
  of a pseudometric or metric space $X$, with the Hausdorff `PseudoMetricSpace`/`MetricSpace`
  structure, isometric embeddings from `X` and `NonemptyCompacts X`, and concrete examples.
- `unorderingMap`, `indexedCloseds`, `unorderingQuotTopology`, `indexedBoundedCloseds`:
  the image-closure assignment $q(f) = \overline{f(Y)}$, the $Y$-indexed closed subset hyperspace
  $Cl_Y(X)$ with the quotient topology $\tau_{\pi q}$, and $BCl_Y(X) = Cl_Y(X) \cap BCl(X)$.
- `openInfDistBall`, `closedInfDistBall`: open and closed $r$-neighborhoods $N_r(A)$ and
  $\overline{N}_r(A)$ in terms of `Metric.infDist`.
- `hausdorffDist_eq_max_iSup_infDist`, `hausdorffDist_eq_sInf_closedInfDistBall`,
  `hausdorffDist_eq_iSup_union_abs_infDist_sub`, `hausdorffDist_eq_iSup_abs_infDist_sub`:
  the four equivalent representations of $d_H(A, B)$ for $A, B \in BCl(X)$.

## Source correspondence

- `SvMetricsGenHausDist.tex` (Section 1.1, lines 123–157):
  - `Eq. (1.1) (UnordMapEq)` (`unorderingMap`, `unorderingQuotTopology`)
  - `Eq. (1.2) (IndCloSubEq)` (`indexedCloseds`)
  - `Eq. (1.3) (IndBCloSubEq)` (`indexedBoundedCloseds`)
  - `Eq. (1.4) (HausDistDef)` (`hausdorffDist_eq_max_iSup_infDist`,
    `hausdorffDist_eq_sInf_closedInfDistBall`, `hausdorffDist_eq_iSup_union_abs_infDist_sub`,
    `hausdorffDist_eq_iSup_abs_infDist_sub`)
-/

public section

namespace Papers.arxiv_2503_10815

open Bornology Filter Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal

/-! ### Nonempty Closed Subsets $Cl(X)$ -/

section NonemptyClosedsDefs

/-- The hyperspace $Cl(X)$ of nonempty closed subsets of a topological space $X$. -/
@[ext]
structure NonemptyCloseds (X : Type*) [TopologicalSpace X] where
  /-- The underlying subset of `X`. -/
  carrier : Set X
  /-- Closedness of the underlying subset. -/
  isClosed' : IsClosed carrier
  /-- Nonemptiness of the underlying subset. -/
  nonempty' : carrier.Nonempty

namespace NonemptyCloseds

section Basic
variable {X : Type*} [TopologicalSpace X]

instance instSetLike : SetLike (NonemptyCloseds X) X where
  coe s := s.carrier
  coe_injective s t h := by cases s; cases t; congr

instance instPartialOrder : PartialOrder (NonemptyCloseds X) :=
  fast_instance% .ofSetLike (NonemptyCloseds X)

/-- Closedness of a member of `NonemptyCloseds X`. -/
protected theorem isClosed (s : NonemptyCloseds X) : IsClosed (s : Set X) := s.isClosed'

/-- Nonemptiness of a member of `NonemptyCloseds X`. -/
protected theorem nonempty (s : NonemptyCloseds X) : (s : Set X).Nonempty := s.nonempty'

@[simp, grind =]
theorem coe_mk (s : Set X) (hc : IsClosed s) (hn : s.Nonempty) :
    ((⟨s, hc, hn⟩ : NonemptyCloseds X) : Set X) = s := rfl

@[simp, grind =]
theorem mem_mk {s : Set X} {hc : IsClosed s} {hn : s.Nonempty} {x : X} :
    x ∈ (⟨s, hc, hn⟩ : NonemptyCloseds X) ↔ x ∈ s := Iff.rfl

/-- Forgetful map from `NonemptyCloseds X` into `TopologicalSpace.Closeds X`. -/
@[expose] def toCloseds (s : NonemptyCloseds X) : Closeds X := ⟨s, s.isClosed⟩

/-- Definitional unfolding of `NonemptyCloseds.toCloseds`. -/
theorem toCloseds_def (s : NonemptyCloseds X) : s.toCloseds = ⟨s, s.isClosed⟩ := rfl

@[simp, grind =]
theorem coe_toCloseds (s : NonemptyCloseds X) : (s.toCloseds : Set X) = s := rfl

theorem toCloseds_injective : Function.Injective (toCloseds (X := X)) :=
  fun _ _ h ↦ SetLike.coe_injective (congrArg (fun C : Closeds X ↦ (C : Set X)) h)

/-- Union of two nonempty closed subsets, as an element of `NonemptyCloseds X`. -/
instance instMax : Max (NonemptyCloseds X) where
  max s t := ⟨(s : Set X) ∪ t, s.isClosed.union t.isClosed, s.nonempty.mono subset_union_left⟩

@[simp, grind =]
theorem coe_sup (s t : NonemptyCloseds X) :
    ((s ⊔ t : NonemptyCloseds X) : Set X) = (s : Set X) ∪ t := rfl

/-- In a `T1Space`, every singleton `{x}` belongs to `NonemptyCloseds X`. -/
instance instSingleton [T1Space X] : Singleton X (NonemptyCloseds X) where
  singleton x := ⟨{x}, isClosed_singleton, singleton_nonempty x⟩

@[simp, grind =]
theorem coe_singleton [T1Space X] (x : X) : (({x} : NonemptyCloseds X) : Set X) = {x} := rfl

theorem singleton_injective [T1Space X] :
    Function.Injective (fun x : X ↦ ({x} : NonemptyCloseds X)) :=
  fun _ _ h ↦ Set.singleton_injective (congrArg (fun C : NonemptyCloseds X ↦ (C : Set X)) h)

variable (X) in
/-- The singleton family $\mathrm{Singlt}(X) = \{\{x\} : x \in X\}$ in `NonemptyCloseds X`. -/
@[expose] def singletons [T1Space X] : Set (NonemptyCloseds X) :=
  Set.range (fun x : X ↦ ({x} : NonemptyCloseds X))

variable (X) in
/-- Definitional unfolding of `NonemptyCloseds.singletons`. -/
theorem singletons_def [T1Space X] :
    singletons X = Set.range (fun x : X ↦ ({x} : NonemptyCloseds X)) := rfl

@[simp, grind =]
theorem mem_singletons_iff [T1Space X] {s : NonemptyCloseds X} :
    s ∈ singletons X ↔ ∃ x : X, ({x} : NonemptyCloseds X) = s := Iff.rfl

/-- Image-closure map sending a nonempty subset to its closure in `NonemptyCloseds X`. -/
@[expose] def closureOfNonempty {s : Set X} (hs : s.Nonempty) : NonemptyCloseds X :=
  ⟨closure s, isClosed_closure, hs.closure⟩

@[simp, grind =]
theorem coe_closureOfNonempty {s : Set X} (hs : s.Nonempty) :
    (closureOfNonempty hs : Set X) = closure s := rfl

end Basic

section EMetric
variable {X : Type*} [EMetricSpace X]

noncomputable instance instEMetricSpace : EMetricSpace (NonemptyCloseds X) where
  __ := PseudoEMetricSpace.hausdorff.induced SetLike.coe
  eq_of_edist_eq_zero {s t} h :=
    NonemptyCloseds.ext <| (s.isClosed.hausdorffEDist_zero_iff t.isClosed).1 h

@[simp, grind =]
theorem edist_eq (s t : NonemptyCloseds X) : edist s t = hausdorffEDist (s : Set X) t := rfl

theorem isometry_toCloseds : Isometry (toCloseds (X := X)) :=
  fun s t ↦ by rw [Closeds.edist_eq, edist_eq, coe_toCloseds, coe_toCloseds]

theorem isometry_singleton : Isometry (fun x : X ↦ ({x} : NonemptyCloseds X)) :=
  fun x y ↦ by rw [edist_eq, coe_singleton, coe_singleton, hausdorffEDist_singleton]

theorem isEmbedding_singleton : IsEmbedding (fun x : X ↦ ({x} : NonemptyCloseds X)) :=
  isometry_singleton.isEmbedding

end EMetric

end NonemptyCloseds

end NonemptyClosedsDefs

/-! ### Nonempty Bounded Closed Subsets $BCl(X)$ -/

/-- The hyperspace $BCl(X)$ of nonempty bounded closed subsets of a pseudometric space $X$. -/
@[ext]
structure BoundedCloseds (X : Type*) [PseudoMetricSpace X] where
  /-- The underlying subset of `X`. -/
  carrier : Set X
  /-- Closedness of the underlying subset. -/
  isClosed' : IsClosed carrier
  /-- Boundedness of the underlying subset. -/
  isBounded' : IsBounded carrier
  /-- Nonemptiness of the underlying subset. -/
  nonempty' : carrier.Nonempty

namespace BoundedCloseds

section PseudoMetric
variable {X : Type*} [PseudoMetricSpace X]

instance instSetLike : SetLike (BoundedCloseds X) X where
  coe s := s.carrier
  coe_injective s t h := by cases s; cases t; congr

instance instPartialOrder : PartialOrder (BoundedCloseds X) :=
  fast_instance% .ofSetLike (BoundedCloseds X)

/-- Closedness of a member of `BoundedCloseds X`. -/
protected theorem isClosed (s : BoundedCloseds X) : IsClosed (s : Set X) := s.isClosed'

/-- Boundedness of a member of `BoundedCloseds X`. -/
protected theorem isBounded (s : BoundedCloseds X) : IsBounded (s : Set X) := s.isBounded'

/-- Nonemptiness of a member of `BoundedCloseds X`. -/
protected theorem nonempty (s : BoundedCloseds X) : (s : Set X).Nonempty := s.nonempty'

@[simp, grind =]
theorem coe_mk (s : Set X) (hc : IsClosed s) (hb : IsBounded s) (hn : s.Nonempty) :
    ((⟨s, hc, hb, hn⟩ : BoundedCloseds X) : Set X) = s := rfl

@[simp, grind =]
theorem mem_mk {s : Set X} {hc : IsClosed s} {hb : IsBounded s} {hn : s.Nonempty} {x : X} :
    x ∈ (⟨s, hc, hb, hn⟩ : BoundedCloseds X) ↔ x ∈ s := Iff.rfl

/-- Forgetful embedding of `BoundedCloseds X` into `NonemptyCloseds X`. -/
@[expose] def toNonemptyCloseds (s : BoundedCloseds X) : NonemptyCloseds X :=
  ⟨s, s.isClosed, s.nonempty⟩

/-- Definitional unfolding of `BoundedCloseds.toNonemptyCloseds`. -/
theorem toNonemptyCloseds_def (s : BoundedCloseds X) :
    s.toNonemptyCloseds = ⟨s, s.isClosed, s.nonempty⟩ := rfl

@[simp, grind =]
theorem coe_toNonemptyCloseds (s : BoundedCloseds X) : (s.toNonemptyCloseds : Set X) = s := rfl

theorem toNonemptyCloseds_injective : Function.Injective (toNonemptyCloseds (X := X)) :=
  fun _ _ h ↦ SetLike.coe_injective (congrArg (fun C : NonemptyCloseds X ↦ (C : Set X)) h)

/-- Forgetful embedding of `BoundedCloseds X` into `TopologicalSpace.Closeds X`. -/
@[expose] def toCloseds (s : BoundedCloseds X) : Closeds X := ⟨s, s.isClosed⟩

/-- Definitional unfolding of `BoundedCloseds.toCloseds`. -/
theorem toCloseds_def (s : BoundedCloseds X) : s.toCloseds = ⟨s, s.isClosed⟩ := rfl

@[simp, grind =]
theorem coe_toCloseds (s : BoundedCloseds X) : (s.toCloseds : Set X) = s := rfl

theorem toCloseds_injective : Function.Injective (toCloseds (X := X)) :=
  fun _ _ h ↦ SetLike.coe_injective (congrArg (fun C : Closeds X ↦ (C : Set X)) h)

instance instMax : Max (BoundedCloseds X) where
  max s t :=
    ⟨(s : Set X) ∪ t, s.isClosed.union t.isClosed, s.isBounded.union t.isBounded,
      s.nonempty.mono subset_union_left⟩

@[simp, grind =]
theorem coe_sup (s t : BoundedCloseds X) :
    ((s ⊔ t : BoundedCloseds X) : Set X) = (s : Set X) ∪ t := rfl

/-- Closure of a nonempty bounded subset, as an element of `BoundedCloseds X`. -/
@[expose] def closureOfBounded {s : Set X} (hb : IsBounded s) (hn : s.Nonempty) :
    BoundedCloseds X :=
  ⟨closure s, isClosed_closure, hb.closure, hn.closure⟩

@[simp, grind =]
theorem coe_closureOfBounded {s : Set X} (hb : IsBounded s) (hn : s.Nonempty) :
    (closureOfBounded hb hn : Set X) = closure s := rfl

lemma hausdorffEDist_ne_top (s t : BoundedCloseds X) :
    hausdorffEDist (s : Set X) t ≠ ⊤ :=
  Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded s.nonempty t.nonempty s.isBounded t.isBounded

noncomputable instance instPseudoEMetricSpace : PseudoEMetricSpace (BoundedCloseds X) :=
  PseudoEMetricSpace.hausdorff.induced SetLike.coe

@[simp, grind =]
theorem edist_eq (s t : BoundedCloseds X) : edist s t = hausdorffEDist (s : Set X) t := rfl

noncomputable instance instPseudoMetricSpace : PseudoMetricSpace (BoundedCloseds X) :=
  PseudoEMetricSpace.toPseudoMetricSpace hausdorffEDist_ne_top

@[simp, grind =]
theorem dist_eq (s t : BoundedCloseds X) : dist s t = hausdorffDist (s : Set X) t := rfl

end PseudoMetric

section Metric
variable {X : Type*} [MetricSpace X]

noncomputable instance instMetricSpace : MetricSpace (BoundedCloseds X) where
  __ := instPseudoMetricSpace (X := X)
  eq_of_dist_eq_zero {s t} h :=
    BoundedCloseds.ext <| (s.isClosed.hausdorffDist_zero_iff_eq t.isClosed
      (hausdorffEDist_ne_top s t)).mp h

instance instSingleton : Singleton X (BoundedCloseds X) where
  singleton x := ⟨{x}, isClosed_singleton, isBounded_singleton, singleton_nonempty x⟩

@[simp, grind =]
theorem coe_singleton (x : X) : (({x} : BoundedCloseds X) : Set X) = {x} := rfl

theorem isometry_singleton : Isometry (fun x : X ↦ ({x} : BoundedCloseds X)) :=
  fun x y ↦ by rw [edist_eq, coe_singleton, coe_singleton, hausdorffEDist_singleton]

theorem isEmbedding_singleton : IsEmbedding (fun x : X ↦ ({x} : BoundedCloseds X)) :=
  isometry_singleton.isEmbedding

theorem isometry_toCloseds : Isometry (toCloseds (X := X)) :=
  fun s t ↦ by rw [Closeds.edist_eq, edist_eq, coe_toCloseds, coe_toCloseds]

theorem isometry_toNonemptyCloseds : Isometry (toNonemptyCloseds (X := X)) :=
  fun s t ↦ by rw [NonemptyCloseds.edist_eq, edist_eq, coe_toNonemptyCloseds, coe_toNonemptyCloseds]

end Metric

end BoundedCloseds

section NonemptyCompactsBridge

variable {X : Type*} [MetricSpace X]

/-- Canonical isometric embedding of `NonemptyCompacts X` into `BoundedCloseds X`. -/
@[expose] def nonemptyCompactsToBoundedCloseds (K : NonemptyCompacts X) : BoundedCloseds X :=
  ⟨K, K.isCompact.isClosed, K.isCompact.isBounded, K.nonempty⟩

/-- Definitional unfolding of `nonemptyCompactsToBoundedCloseds`. -/
theorem nonemptyCompactsToBoundedCloseds_def (K : NonemptyCompacts X) :
    nonemptyCompactsToBoundedCloseds K =
      ⟨K, K.isCompact.isClosed, K.isCompact.isBounded, K.nonempty⟩ := rfl

@[simp, grind =]
theorem coe_nonemptyCompactsToBoundedCloseds (K : NonemptyCompacts X) :
    (nonemptyCompactsToBoundedCloseds K : Set X) = K := rfl

theorem nonemptyCompactsToBoundedCloseds_injective :
    Function.Injective (nonemptyCompactsToBoundedCloseds (X := X)) :=
  fun _ _ h ↦ NonemptyCompacts.ext (congrArg (fun C : BoundedCloseds X ↦ (C : Set X)) h)

theorem isometry_nonemptyCompactsToBoundedCloseds :
    Isometry (nonemptyCompactsToBoundedCloseds (X := X)) :=
  fun K L ↦ by
    rw [BoundedCloseds.edist_eq, coe_nonemptyCompactsToBoundedCloseds,
      coe_nonemptyCompactsToBoundedCloseds]
    exact (Closeds.edist_eq (s := K.toCloseds) (t := L.toCloseds)).symm.trans
      (NonemptyCompacts.isometry_toCloseds.edist_eq K L).symm

end NonemptyCompactsBridge

/-! ### Unordering Map $q$ and $Y$-Indexed Closed Subsets $Cl_Y(X)$, $BCl_Y(X)$ -/

section UnorderingMap

variable {X Y : Type*} [TopologicalSpace X]

/-- The unordering map (image-closure assignment) $q(f) = \overline{f(Y)}$ on a family
$\mathcal{F} \subseteq X^Y$, valued in `Closeds X`. -/
@[expose] def unorderingMap (ℱ : Set (Y → X)) (f : ℱ) : Closeds X :=
  Closeds.closure (Set.range f.1)

/-- Definitional unfolding of `unorderingMap`. -/
theorem unorderingMap_def (ℱ : Set (Y → X)) (f : ℱ) :
    unorderingMap ℱ f = Closeds.closure (Set.range f.1) := rfl

@[simp, grind =]
theorem coe_unorderingMap (ℱ : Set (Y → X)) (f : ℱ) :
    (unorderingMap ℱ f : Set X) = closure (Set.range f.1) := rfl

/-- When $Y$ is nonempty, `unorderingMap` lands in `NonemptyCloseds X`. -/
@[expose] def unorderingNonemptyMap [Nonempty Y] (ℱ : Set (Y → X)) (f : ℱ) :
    NonemptyCloseds X :=
  NonemptyCloseds.closureOfNonempty (Set.range_nonempty f.1)

@[simp, grind =]
theorem coe_unorderingNonemptyMap [Nonempty Y] (ℱ : Set (Y → X)) (f : ℱ) :
    (unorderingNonemptyMap ℱ f : Set X) = closure (Set.range f.1) := rfl

/-- The $Y$-indexed closed subsets $Cl_Y(X) = q(\mathcal{F})$ inside `Closeds X`. -/
@[expose] def indexedCloseds (ℱ : Set (Y → X)) : Set (Closeds X) :=
  Set.range (unorderingMap ℱ)

/-- Definitional unfolding of `indexedCloseds`. -/
theorem indexedCloseds_def (ℱ : Set (Y → X)) :
    indexedCloseds ℱ = Set.range (unorderingMap ℱ) := rfl

@[simp, grind =]
theorem mem_indexedCloseds_iff {ℱ : Set (Y → X)} {C : Closeds X} :
    C ∈ indexedCloseds ℱ ↔ ∃ f ∈ ℱ, Closeds.closure (Set.range f) = C := by
  simp only [indexedCloseds, mem_range, Subtype.exists, unorderingMap_def, exists_prop]

/-- Surjective restriction $q : \mathcal{F} \to Cl_Y(X)$ of the unordering map. -/
@[expose] def unorderingQuotMap (ℱ : Set (Y → X)) (f : ℱ) : indexedCloseds ℱ :=
  ⟨unorderingMap ℱ f, mem_range_self f⟩

@[simp, grind =]
theorem coe_unorderingQuotMap (ℱ : Set (Y → X)) (f : ℱ) :
    (unorderingQuotMap ℱ f : Closeds X) = unorderingMap ℱ f := rfl

theorem surjective_unorderingQuotMap (ℱ : Set (Y → X)) :
    Function.Surjective (unorderingQuotMap ℱ) := by
  rintro ⟨C, f, hf⟩
  exact ⟨f, Subtype.ext hf⟩

/-- The quotient topology $\tau_{\pi q}$ on $Cl_Y(X)$ induced by a topology $\tau_\pi$ on
$\mathcal{F} \subseteq X^Y$. -/
@[expose, instance_reducible]
def unorderingQuotTopology (ℱ : Set (Y → X)) [TopologicalSpace ℱ] :
    TopologicalSpace (indexedCloseds ℱ) :=
  TopologicalSpace.coinduced (unorderingQuotMap ℱ) inferInstance

/-- The quotient topology $\tau_{\pi q}$ makes $q : \mathcal{F} \to Cl_Y(X)$ a quotient map. -/
theorem isQuotientMap_unorderingQuotMap (ℱ : Set (Y → X)) [TopologicalSpace ℱ] :
    @Topology.IsQuotientMap ℱ (indexedCloseds ℱ) inferInstance (unorderingQuotTopology ℱ)
      (unorderingQuotMap ℱ) := by
  let _ : TopologicalSpace (indexedCloseds ℱ) := unorderingQuotTopology ℱ
  exact ⟨⟨rfl⟩, surjective_unorderingQuotMap ℱ⟩

/-- Optimality of $\tau_{\pi q}$ (`Eq. (UnordMapEq)` footnote): $\tau_{\pi q}$ is the finest
topology on $Cl_Y(X)$ (least in Lean's `TopologicalSpace` order, largest in open-set inclusion)
for which $q : \mathcal{F} \to Cl_Y(X)$ is continuous. -/
theorem continuous_unorderingQuotMap_iff {ℱ : Set (Y → X)} [TopologicalSpace ℱ]
    (τ : TopologicalSpace (indexedCloseds ℱ)) :
    @Continuous ℱ (indexedCloseds ℱ) inferInstance τ (unorderingQuotMap ℱ) ↔
      unorderingQuotTopology ℱ ≤ τ := by
  rw [unorderingQuotTopology, continuous_iff_coinduced_le]

end UnorderingMap

section IndexedBoundedCloseds

variable {X Y : Type*} [PseudoMetricSpace X]

/-- The $Y$-indexed bounded closed subsets $BCl_Y(X) = Cl_Y(X) \cap BCl(X)$, stored as elements
of `BoundedCloseds X` whose underlying closed set lies in $Cl_Y(X)$. -/
@[expose] def indexedBoundedCloseds (ℱ : Set (Y → X)) : Set (BoundedCloseds X) :=
  {C | C.toCloseds ∈ indexedCloseds ℱ}

/-- Definitional unfolding of `indexedBoundedCloseds`. -/
theorem indexedBoundedCloseds_def (ℱ : Set (Y → X)) :
    indexedBoundedCloseds ℱ = {C | C.toCloseds ∈ indexedCloseds ℱ} := rfl

@[simp, grind =]
theorem mem_indexedBoundedCloseds_iff {ℱ : Set (Y → X)} {C : BoundedCloseds X} :
    C ∈ indexedBoundedCloseds ℱ ↔ ∃ f ∈ ℱ, closure (Set.range f) = (C : Set X) := by
  simp only [indexedBoundedCloseds, mem_ofPred_eq, mem_indexedCloseds_iff,
    Closeds.ext_iff, Closeds.coe_closure, BoundedCloseds.coe_toCloseds]

variable (X Y) in
/-- Functions in $X^Y$ whose image closure is bounded (when $Y$ is nonempty, this is
$q^{-1}(BCl_Y(X))$). -/
@[expose] def boundedParamFunctions : Set (Y → X) :=
  {f | IsBounded (Set.range f)}

/-- Definitional unfolding of `boundedParamFunctions`. -/
theorem boundedParamFunctions_def :
    boundedParamFunctions X Y = {f : Y → X | IsBounded (Set.range f)} := rfl

@[simp, grind =]
theorem mem_boundedParamFunctions_iff {f : Y → X} :
    f ∈ boundedParamFunctions X Y ↔ IsBounded (Set.range f) := Iff.rfl

/-- Mapping a bounded function `f : Y → X` (with `[Nonempty Y]`) into `BoundedCloseds X`. -/
@[expose] def BoundedCloseds.ofParam [Nonempty Y] (f : Y → X) (hf : IsBounded (Set.range f)) :
    BoundedCloseds X :=
  BoundedCloseds.closureOfBounded hf (Set.range_nonempty f)

@[simp, grind =]
theorem BoundedCloseds.coe_ofParam [Nonempty Y] (f : Y → X) (hf : IsBounded (Set.range f)) :
    (BoundedCloseds.ofParam f hf : Set X) = closure (Set.range f) := rfl

theorem BoundedCloseds.ofParam_mem_indexedBoundedCloseds [Nonempty Y]
    {ℱ : Set (Y → X)} {f : Y → X} (hfℱ : f ∈ ℱ) (hf : IsBounded (Set.range f)) :
    BoundedCloseds.ofParam f hf ∈ indexedBoundedCloseds ℱ :=
  mem_indexedBoundedCloseds_iff.mpr ⟨f, hfℱ, rfl⟩

end IndexedBoundedCloseds

/-! ### Four Equivalent Formulas for Hausdorff Distance (`Eq. (HausDistDef)`) -/

section Neighborhoods

variable {X : Type*} [PseudoMetricSpace X]

/-- Open $r$-neighborhood $N_r(A) := \{x \in X \mid \mathrm{dist}(x, A) < r\}$. -/
@[expose] def openInfDistBall (r : ℝ) (A : Set X) : Set X := {x | infDist x A < r}

/-- Definitional unfolding of `openInfDistBall`. -/
theorem openInfDistBall_def (r : ℝ) (A : Set X) :
    openInfDistBall r A = {x | infDist x A < r} := rfl

@[simp, grind =]
theorem mem_openInfDistBall {r : ℝ} {A : Set X} {x : X} :
    x ∈ openInfDistBall r A ↔ infDist x A < r := Iff.rfl

/-- Closed $r$-neighborhood $\overline{N}_r(A) := \{x \in X \mid \mathrm{dist}(x, A) \le r\}$. -/
@[expose] def closedInfDistBall (r : ℝ) (A : Set X) : Set X := {x | infDist x A ≤ r}

/-- Definitional unfolding of `closedInfDistBall`. -/
theorem closedInfDistBall_def (r : ℝ) (A : Set X) :
    closedInfDistBall r A = {x | infDist x A ≤ r} := rfl

@[simp, grind =]
theorem mem_closedInfDistBall {r : ℝ} {A : Set X} {x : X} :
    x ∈ closedInfDistBall r A ↔ infDist x A ≤ r := Iff.rfl

theorem subset_closedInfDistBall {r : ℝ} (hr : 0 ≤ r) (A : Set X) :
    A ⊆ closedInfDistBall r A :=
  fun _ hx ↦ (infDist_zero_of_mem hx).trans_le hr

theorem closedInfDistBall_mono {r s : ℝ} (hrs : r ≤ s) (A : Set X) :
    closedInfDistBall r A ⊆ closedInfDistBall s A :=
  fun _ hx ↦ le_trans hx hrs

end Neighborhoods

section HausDistIdentities

variable {X : Type*} [PseudoMetricSpace X]

private lemma bddAbove_infDist_image {A B : Set X} (hA : A.Nonempty) (hbA : IsBounded A)
    (hB : B.Nonempty) (hbB : IsBounded B) :
    BddAbove ((fun a ↦ infDist a B) '' A) := by
  refine ⟨hausdorffDist A B, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  exact infDist_le_hausdorffDist_of_mem ha
    (hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hbA hbB)

private lemma bddAbove_abs_infDist_sub {A B : Set X} (hA : A.Nonempty) (hbA : IsBounded A)
    (hB : B.Nonempty) (hbB : IsBounded B) :
    BddAbove (Set.range fun x : X ↦ |infDist x A - infDist x B|) := by
  have hfin : hausdorffEDist A B ≠ ⊤ := hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hbA hbB
  have hfin' : hausdorffEDist B A ≠ ⊤ := by rwa [hausdorffEDist_comm]
  refine ⟨hausdorffDist A B, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [abs_sub_le_iff]
  constructor
  · linarith [infDist_le_infDist_add_hausdorffDist hfin' (x := x),
      hausdorffDist_comm (s := A) (t := B)]
  · linarith [infDist_le_infDist_add_hausdorffDist hfin (x := x)]

/-- First representation in `Eq. (HausDistDef)`: for $A, B \in BCl(X)$,
$d_H(A, B) = \max\{\sup_{a \in A} \mathrm{dist}(a, B), \sup_{b \in B} \mathrm{dist}(b, A)\}$. -/
theorem hausdorffDist_eq_max_iSup_infDist {A B : Set X} (hA : A.Nonempty) (hbA : IsBounded A)
    (hB : B.Nonempty) (hbB : IsBounded B) :
    hausdorffDist A B = max (⨆ a : A, infDist (a : X) B) (⨆ b : B, infDist (b : X) A) := by
  have : Nonempty A := hA.to_subtype
  have : Nonempty B := hB.to_subtype
  have hfin : hausdorffEDist A B ≠ ⊤ := hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hbA hbB
  have hbddA : BddAbove (Set.range fun a : A ↦ infDist (a : X) B) := by
    rw [show (fun a : A ↦ infDist (a : X) B) = (fun a ↦ infDist a B) ∘ Subtype.val from rfl,
      Set.range_comp, Subtype.range_coe]
    exact bddAbove_infDist_image hA hbA hB hbB
  have hbddB : BddAbove (Set.range fun b : B ↦ infDist (b : X) A) := by
    rw [show (fun b : B ↦ infDist (b : X) A) = (fun b ↦ infDist b A) ∘ Subtype.val from rfl,
      Set.range_comp, Subtype.range_coe]
    exact bddAbove_infDist_image hB hbB hA hbA
  refine le_antisymm ?_ ?_
  · refine hausdorffDist_le_of_infDist
      (le_max_of_le_left (le_ciSup_of_le hbddA ⟨hA.some, hA.some_mem⟩ infDist_nonneg)) ?_ ?_
    · intro a ha
      exact le_max_of_le_left (le_ciSup hbddA ⟨a, ha⟩)
    · intro b hb
      exact le_max_of_le_right (le_ciSup hbddB ⟨b, hb⟩)
  · refine max_le ?_ ?_
    · refine ciSup_le fun ⟨a, ha⟩ ↦ infDist_le_hausdorffDist_of_mem ha hfin
    · refine ciSup_le fun ⟨b, hb⟩ ↦ ?_
      rw [hausdorffDist_comm]
      exact infDist_le_hausdorffDist_of_mem hb (by rwa [hausdorffEDist_comm])

/-- Second representation in `Eq. (HausDistDef)`:
$d_H(A, B) = \inf \{ r > 0 \mid A \cup B \subseteq \overline{N}_r(A) \cap \overline{N}_r(B) \}$. -/
theorem hausdorffDist_eq_sInf_closedInfDistBall {A B : Set X} (hA : A.Nonempty) (hbA : IsBounded A)
    (hB : B.Nonempty) (hbB : IsBounded B) :
    hausdorffDist A B =
      sInf {r : ℝ | 0 < r ∧ A ∪ B ⊆ closedInfDistBall r A ∩ closedInfDistBall r B} := by
  have hfin : hausdorffEDist A B ≠ ⊤ := hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hbA hbB
  have hfin' : hausdorffEDist B A ≠ ⊤ := by rwa [hausdorffEDist_comm]
  have hne : {r : ℝ | 0 < r ∧ A ∪ B ⊆ closedInfDistBall r A ∩ closedInfDistBall r B}.Nonempty := by
    refine ⟨hausdorffDist A B + 1, add_pos_of_nonneg_of_pos hausdorffDist_nonneg zero_lt_one, ?_⟩
    intro x hx
    have hle : hausdorffDist A B ≤ hausdorffDist A B + 1 := le_add_of_nonneg_right zero_le_one
    rcases hx with hxA | hxB
    · exact ⟨(infDist_zero_of_mem hxA).trans_le (hausdorffDist_nonneg.trans hle),
        (infDist_le_hausdorffDist_of_mem hxA hfin).trans hle⟩
    · exact ⟨(infDist_le_hausdorffDist_of_mem hxB hfin').trans
          (by rw [hausdorffDist_comm]; exact hle),
        (infDist_zero_of_mem hxB).trans_le (hausdorffDist_nonneg.trans hle)⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hne ?_
    rintro r ⟨hr, hsub⟩
    refine hausdorffDist_le_of_infDist hr.le ?_ ?_
    · intro a ha
      exact (hsub (subset_union_left ha)).2
    · intro b hb
      exact (hsub (subset_union_right hb)).1
  · refine le_of_forall_pos_le_add fun ε hε ↦ csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ?_
    refine ⟨add_pos_of_nonneg_of_pos hausdorffDist_nonneg hε, fun x hx ↦ ?_⟩
    have hle : hausdorffDist A B ≤ hausdorffDist A B + ε := le_add_of_nonneg_right hε.le
    rcases hx with hxA | hxB
    · exact ⟨(infDist_zero_of_mem hxA).trans_le (hausdorffDist_nonneg.trans hle),
        (infDist_le_hausdorffDist_of_mem hxA hfin).trans hle⟩
    · exact ⟨(infDist_le_hausdorffDist_of_mem hxB hfin').trans
          (by rw [hausdorffDist_comm]; exact hle),
        (infDist_zero_of_mem hxB).trans_le (hausdorffDist_nonneg.trans hle)⟩

/-- Third representation in `Eq. (HausDistDef)`:
$d_H(A, B) = \sup_{x \in A \cup B} |\mathrm{dist}(x, A) - \mathrm{dist}(x, B)|$. -/
theorem hausdorffDist_eq_iSup_union_abs_infDist_sub {A B : Set X} (hA : A.Nonempty)
    (hbA : IsBounded A) (hB : B.Nonempty) (hbB : IsBounded B) :
    hausdorffDist A B = ⨆ x : ↑(A ∪ B), |infDist (x : X) A - infDist (x : X) B| := by
  have : Nonempty ↑(A ∪ B) := (hA.mono subset_union_left).to_subtype
  have hfin : hausdorffEDist A B ≠ ⊤ := hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hbA hbB
  have hfin' : hausdorffEDist B A ≠ ⊤ := by rwa [hausdorffEDist_comm]
  have hbdd :
      BddAbove (Set.range fun x : ↑(A ∪ B) ↦ |infDist (x : X) A - infDist (x : X) B|) := by
    refine ⟨hausdorffDist A B, ?_⟩
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    rcases hx with hxA | hxB
    · simp only [infDist_zero_of_mem hxA, zero_sub, abs_neg, abs_of_nonneg infDist_nonneg]
      exact infDist_le_hausdorffDist_of_mem hxA hfin
    · simp only [infDist_zero_of_mem hxB, sub_zero, abs_of_nonneg infDist_nonneg]
      rw [hausdorffDist_comm]
      exact infDist_le_hausdorffDist_of_mem hxB hfin'
  refine le_antisymm ?_ ?_
  · refine hausdorffDist_le_of_infDist (le_ciSup_of_le hbdd ⟨hA.some, subset_union_left hA.some_mem⟩
      (abs_nonneg _)) ?_ ?_
    · intro a ha
      have hsub := le_ciSup hbdd ⟨a, subset_union_left ha⟩
      simpa [infDist_zero_of_mem ha, abs_of_nonneg infDist_nonneg] using hsub
    · intro b hb
      have hsub := le_ciSup hbdd ⟨b, subset_union_right hb⟩
      simpa [infDist_zero_of_mem hb, abs_of_nonneg infDist_nonneg] using hsub
  · refine ciSup_le fun ⟨x, hx⟩ ↦ ?_
    rcases hx with hxA | hxB
    · simpa [infDist_zero_of_mem hxA, abs_of_nonneg infDist_nonneg] using
        infDist_le_hausdorffDist_of_mem hxA hfin
    · rw [hausdorffDist_comm]
      simpa [infDist_zero_of_mem hxB, abs_of_nonneg infDist_nonneg] using
        infDist_le_hausdorffDist_of_mem hxB hfin'

/-- Fourth representation in `Eq. (HausDistDef)` (after Conci--Kumbrusly 2017):
$d_H(A, B) = \sup_{x \in X} |\mathrm{dist}(x, A) - \mathrm{dist}(x, B)|$. -/
theorem hausdorffDist_eq_iSup_abs_infDist_sub {A B : Set X} (hA : A.Nonempty) (hbA : IsBounded A)
    (hB : B.Nonempty) (hbB : IsBounded B) :
    hausdorffDist A B = ⨆ x : X, |infDist x A - infDist x B| := by
  have : Nonempty X := ⟨hA.some⟩
  have hbdd : BddAbove (Set.range fun x : X ↦ |infDist x A - infDist x B|) :=
    bddAbove_abs_infDist_sub hA hbA hB hbB
  refine le_antisymm ?_ ?_
  · rw [hausdorffDist_eq_iSup_union_abs_infDist_sub hA hbA hB hbB]
    have : Nonempty ↑(A ∪ B) := (hA.mono subset_union_left).to_subtype
    exact ciSup_le fun ⟨x, _⟩ ↦ le_ciSup hbdd x
  · refine ciSup_le fun x ↦ ?_
    have hfin : hausdorffEDist A B ≠ ⊤ := hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB hbA hbB
    have hfin' : hausdorffEDist B A ≠ ⊤ := by rwa [hausdorffEDist_comm]
    rw [abs_sub_le_iff]
    constructor
    · linarith [infDist_le_infDist_add_hausdorffDist hfin' (x := x),
        hausdorffDist_comm (s := A) (t := B)]
    · linarith [infDist_le_infDist_add_hausdorffDist hfin (x := x)]

/-- Four-part equivalence packaged for `BoundedCloseds X`. -/
theorem BoundedCloseds.dist_eq_representations (A B : BoundedCloseds X) :
    dist A B = max (⨆ a : A, infDist (a : X) B) (⨆ b : B, infDist (b : X) A) ∧
      dist A B =
        sInf {r : ℝ | 0 < r ∧ (A : Set X) ∪ B ⊆ closedInfDistBall r A ∩ closedInfDistBall r B} ∧
      dist A B = ⨆ x : ↑((A : Set X) ∪ B), |infDist (x : X) A - infDist (x : X) B| ∧
      dist A B = ⨆ x : X, |infDist x A - infDist x B| :=
  ⟨hausdorffDist_eq_max_iSup_infDist A.nonempty A.isBounded B.nonempty B.isBounded,
   hausdorffDist_eq_sInf_closedInfDistBall A.nonempty A.isBounded B.nonempty B.isBounded,
   hausdorffDist_eq_iSup_union_abs_infDist_sub A.nonempty A.isBounded B.nonempty B.isBounded,
   hausdorffDist_eq_iSup_abs_infDist_sub A.nonempty A.isBounded B.nonempty B.isBounded⟩

end HausDistIdentities

end Papers.arxiv_2503_10815

end

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Earnest Akofor, "Set-valued metrics and generalized Hausdorff distances", arXiv:2503.10815
(2026-03-11), https://arxiv.org/abs/2503.10815. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2503_10815.Hyperspace
public import Papers.arxiv_2503_10815.SetValuedMetrics
public import PaperLib.Topology.MetricSpace.Correspondence
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Generalized Hausdorff Distance Classes and Relational Hausdorff Distances

Formalizes Section 3 and Section 3.1 (`Definition 3.1 (HausDistClass)`, `Example 3 (RelHausDist1)`,
`Proposition 3.2 (UrbGhdTIC1)`, `Remark 3.3 (HDRremark2)`, `Example 4 (RelHausDist2)`,
`Proposition 3.4 (UrbGhdTIC2)`, `Example 5 (RelHausDist3)`, `Proposition 3.5 (UrbGhdTIC3)`,
`Remark 3.6 (HDRremark3)`) from Earnest Akofor, *Set-valued metrics and generalized Hausdorff
distances* (`arXiv:2503.10815`, `2026-03-11`).

## Main declarations

- `IsGhdClass`, `hausdorffDistContMap`, `IsHausdorffGhdClass`, `scaledHausdorffContMap`,
  `isHausdorffGhdClass_scaledHausdorffContMap`: classes of generalized Hausdorff distances
  (`ghd-class`, `Definition 3.1 (HausDistClass)`) valued in the compact-open continuous function
  space $C(BCl(X)^2, \mathbb{R})$ together with a canonical continuous multiplicative family.
- `IsCompleteRelation`, `IsIntersectionComplete`, `diagonalRel`: complete and
  intersection-complete relations between bounded closed subsets (`ICR(X)`), bridged to
  `Metric.IsCorrespondence`.
- `upperRelDist`, `SatisfiesTICriterion`, `SatisfiesStrongTICriterion`,
  `SatisfiesTICriterion.triangle`, `upperRelDist_triangle_iff_satisfiesTICriterion`: upper
  relational Hausdorff distance $d^R$ (`Example 3 (RelHausDist1)`), the TI-criterion
  (`Proposition 3.2 (UrbGhdTIC1)`), sufficiency, and repaired necessity assuming nonempty relation
  sets.
- `hausdorffRel`, `scaledHausdorffRel`, `iInf_upperRelDist_scaledHausdorffRel`,
  `upperRelDist_hausdorffRel_eq_of_compacts`: canonical Hausdorff relation $R_H$
  (`Remark 3.3 (HDRremark2)`), exact recovery on `NonemptyCompacts X`, and scaled approximation
  $\inf_{\lambda > 1} d^{R_H^\lambda} = d_H$ on all of `BoundedCloseds X`.
- `collectiveUpperRelDist`, `IsDownwardDirectedRelFamily`,
  `collectiveUpperRelDist_triangle_of_isDownwardDirected`: collective upper relational distance
  $d^{\mathcal{R}}$ (`Example 4 (RelHausDist2)`) and its repaired triangle inequality under
  downward-directedness.
- `lowerRelDist`, `lowerRelDist_eq_hausdorffDist_of_isComplete`,
  `lowerRelDist_triangle_of_cod_eq_dom`: lower relational Hausdorff distance $d_S$
  (`Example 5 (RelHausDist3)`, `Remark 3.6 (HDRremark3)`) and its unconditional triangle inequality
  under $\mathrm{ran}(S(A, B)) = \mathrm{dom}(S(B, C))$.
- `upperRelDist_inPostmeasureFamily`, `collectiveUpperRelDist_inPostmeasureFamily`,
  `lowerRelDist_inPostmeasureFamily`: postmeasure-family membership and concrete non-degenerate
  witnesses on `BoundedCloseds ℝ` and `NonemptyCompacts ℝ`.

## Source correspondence

- `SvMetricsGenHausDist.tex` (Section 3 & Section 3.1, lines 440–545):
  - `Definition 3.1 (HausDistClass)` (`IsGhdClass`, `IsHausdorffGhdClass`,
    `isHausdorffGhdClass_scaledHausdorffContMap`)
  - `Example 3 (RelHausDist1)`, `Eq. (3.1) (RelHausDistEq1)`, `Proposition 3.2 (UrbGhdTIC1)`
    (`IsCompleteRelation`, `IsIntersectionComplete`, `upperRelDist`, `SatisfiesTICriterion`,
    `SatisfiesStrongTICriterion`, `upperRelDist_triangle_iff_satisfiesTICriterion`)
  - `Remark 3.3 (HDRremark2)` (`hausdorffRel`, `scaledHausdorffRel`,
    `iInf_upperRelDist_scaledHausdorffRel`, `upperRelDist_hausdorffRel_eq_of_compacts`)
  - `Example 4 (RelHausDist2)`, `Eq. (3.2) (RelHausDistEq2)`, `Proposition 3.4 (UrbGhdTIC2)`
    (`collectiveUpperRelDist`, `IsDownwardDirectedRelFamily`,
    `collectiveUpperRelDist_triangle_of_isDownwardDirected`)
  - `Example 5 (RelHausDist3)`, `Eq. (3.3) (RelHausDistEq3)`, `Proposition 3.5 (UrbGhdTIC3)`,
    `Remark 3.6 (HDRremark3)` (`lowerRelDist`, `lowerRelDist_eq_representations`,
    `lowerRelDist_eq_hausdorffDist_of_isComplete`, `lowerRelDist_triangle_of_cod_eq_dom`)
-/

public section

namespace Papers.arxiv_2503_10815

open Bornology Filter Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal

/-! ### Classes of Generalized Hausdorff Distances (`Definition HausDistClass`) -/

section GhdClass

/-- A family `d : Λ → C(H × H, ℝ)` of continuous real-valued functions on `H × H` is a
*generalized Hausdorff distance class* (`ghd-class`, `Definition HausDistClass`) targeting
`target : C(H × H, ℝ)` if `target` occurs in the range of `d` and `d` is continuous with respect
to the compact-open topology on `C(H × H, ℝ)`. -/
@[expose]
def IsGhdClass {H Λ : Type*} [TopologicalSpace H] [TopologicalSpace Λ]
    (d : Λ → C(H × H, ℝ)) (target : C(H × H, ℝ)) : Prop :=
  (∃ lam : Λ, d lam = target) ∧ Continuous d

/-- Definitional unfolding of `Metric.IsGhdClass`. -/
theorem isGhdClass_def {H Λ : Type*} [TopologicalSpace H] [TopologicalSpace Λ]
    (d : Λ → C(H × H, ℝ)) (target : C(H × H, ℝ)) :
    IsGhdClass d target = ((∃ lam : Λ, d lam = target) ∧ Continuous d) := rfl

@[simp, grind =]
theorem isGhdClass_iff {H Λ : Type*} [TopologicalSpace H] [TopologicalSpace Λ]
    {d : Λ → C(H × H, ℝ)} {target : C(H × H, ℝ)} :
    IsGhdClass d target ↔ (∃ lam : Λ, d lam = target) ∧ Continuous d := Iff.rfl

/-- The Hausdorff distance `dist : BoundedCloseds X × BoundedCloseds X → ℝ` bundled as an element
of the compact-open continuous function space `C(BoundedCloseds X × BoundedCloseds X, ℝ)`. -/
@[expose]
noncomputable def hausdorffDistContMap (X : Type*) [MetricSpace X] :
    C(BoundedCloseds X × BoundedCloseds X, ℝ) where
  toFun p := dist p.1 p.2
  continuous_toFun := continuous_dist

/-- Definitional unfolding of `Metric.hausdorffDistContMap`. -/
theorem hausdorffDistContMap_def (X : Type*) [MetricSpace X] :
    (hausdorffDistContMap X : BoundedCloseds X × BoundedCloseds X → ℝ) = fun p ↦ dist p.1 p.2 :=
  rfl

@[simp, grind =]
theorem hausdorffDistContMap_apply (X : Type*) [MetricSpace X]
    (p : BoundedCloseds X × BoundedCloseds X) :
    hausdorffDistContMap X p = hausdorffDist (p.1 : Set X) p.2 :=
  BoundedCloseds.dist_eq p.1 p.2

/-- A family `d : Λ → C(BoundedCloseds X × BoundedCloseds X, ℝ)` is a *ghd-class on $BCl(X)$*
(`Definition HausDistClass`) if it contains `hausdorffDistContMap X` and is continuous. -/
@[expose]
def IsHausdorffGhdClass {X Λ : Type*} [MetricSpace X] [TopologicalSpace Λ]
    (d : Λ → C(BoundedCloseds X × BoundedCloseds X, ℝ)) : Prop :=
  IsGhdClass d (hausdorffDistContMap X)

/-- Definitional unfolding of `Metric.IsHausdorffGhdClass`. -/
theorem isHausdorffGhdClass_def {X Λ : Type*} [MetricSpace X] [TopologicalSpace Λ]
    (d : Λ → C(BoundedCloseds X × BoundedCloseds X, ℝ)) :
    IsHausdorffGhdClass d = IsGhdClass d (hausdorffDistContMap X) := rfl

@[simp, grind =]
theorem isHausdorffGhdClass_iff {X Λ : Type*} [MetricSpace X] [TopologicalSpace Λ]
    {d : Λ → C(BoundedCloseds X × BoundedCloseds X, ℝ)} :
    IsHausdorffGhdClass d ↔ (∃ lam : Λ, d lam = hausdorffDistContMap X) ∧ Continuous d := Iff.rfl

/-- Rescaled Hausdorff metric family `λ ↦ λ • d_H` indexed by `λ ∈ (0, ∞)`. -/
@[expose]
noncomputable def scaledHausdorffContMap (X : Type*) [MetricSpace X] (lam : Set.Ioi (0 : ℝ)) :
    C(BoundedCloseds X × BoundedCloseds X, ℝ) :=
  lam.1 • hausdorffDistContMap X

@[simp, grind =]
theorem scaledHausdorffContMap_apply (X : Type*) [MetricSpace X] (lam : Set.Ioi (0 : ℝ))
    (p : BoundedCloseds X × BoundedCloseds X) :
    scaledHausdorffContMap X lam p = lam.1 * hausdorffDist (p.1 : Set X) p.2 := by
  rw [scaledHausdorffContMap]
  exact smul_eq_mul lam.1 (hausdorffDistContMap X p)

/-- The scaled Hausdorff metric family `λ ↦ λ • d_H` (`λ > 0`) forms a genuine continuous
`ghd-class` on `BoundedCloseds X` for every metric space `X`. -/
theorem isHausdorffGhdClass_scaledHausdorffContMap (X : Type*) [MetricSpace X] :
    IsHausdorffGhdClass (scaledHausdorffContMap X) := by
  refine ⟨⟨⟨1, zero_lt_one⟩, one_smul _ _⟩, ?_⟩
  exact continuous_subtype_val.smul continuous_const

/-- Every member of `scaledHausdorffContMap X` is a genuine metric on `BoundedCloseds X`. -/
theorem isMetricDist_scaledHausdorffContMap (X : Type*) [MetricSpace X] (lam : Set.Ioi (0 : ℝ)) :
    QuasiUniformity.IsMetricDist
      (fun A B : BoundedCloseds X ↦ scaledHausdorffContMap X lam (A, B)) := by
  refine ⟨⟨⟨⟨fun A B ↦ mul_nonneg lam.2.le hausdorffDist_nonneg, fun A ↦ ?_⟩,
    fun A B C ↦ ?_⟩, fun A B ↦ ?_⟩, fun {A B} h ↦ ?_⟩
  · simp [scaledHausdorffContMap_apply]
  · simp only [scaledHausdorffContMap_apply, ← mul_add, ← BoundedCloseds.dist_eq]
    exact mul_le_mul_of_nonneg_left (dist_triangle A B C) lam.2.le
  · simp [scaledHausdorffContMap_apply, hausdorffDist_comm]
  · simp only [scaledHausdorffContMap_apply, mul_eq_zero, lam.2.ne', false_or,
      ← BoundedCloseds.dist_eq] at h
    exact eq_of_dist_eq_zero h

end GhdClass

/-! ### Complete and Intersection-Complete Relations (`Example RelHausDist1`) -/

section Relations

/-- A relation `R ⊆ A ×ˢ B` is *complete* (`Example RelHausDist1`, `line 439`) if its domain
equals `A` and its range (codomain) equals `B`. -/
@[expose]
def IsCompleteRelation {X : Type*} (A B : Set X) (R : Set (X × X)) : Prop :=
  R ⊆ A ×ˢ B ∧ SetRel.dom R = A ∧ SetRel.cod R = B

/-- Definitional unfolding of `Metric.IsCompleteRelation`. -/
theorem isCompleteRelation_def {X : Type*} (A B : Set X) (R : Set (X × X)) :
    IsCompleteRelation A B R = (R ⊆ A ×ˢ B ∧ SetRel.dom R = A ∧ SetRel.cod R = B) := rfl

@[simp, grind =]
theorem isCompleteRelation_iff {X : Type*} {A B : Set X} {R : Set (X × X)} :
    IsCompleteRelation A B R ↔ R ⊆ A ×ˢ B ∧ SetRel.dom R = A ∧ SetRel.cod R = B := Iff.rfl

theorem IsCompleteRelation.mem_left {X : Type*} {A B : Set X} {R : Set (X × X)}
    (hR : IsCompleteRelation A B R) {a b : X} (hab : (a, b) ∈ R) : a ∈ A :=
  (hR.1 hab).1

theorem IsCompleteRelation.mem_right {X : Type*} {A B : Set X} {R : Set (X × X)}
    (hR : IsCompleteRelation A B R) {a b : X} (hab : (a, b) ∈ R) : b ∈ B :=
  (hR.1 hab).2

theorem IsCompleteRelation.nonempty {X : Type*} {A B : Set X} {R : Set (X × X)}
    (hR : IsCompleteRelation A B R) (hA : A.Nonempty) : R.Nonempty := by
  obtain ⟨a, ha⟩ := hA
  rw [← hR.2.1] at ha
  obtain ⟨b, hab⟩ := ha
  exact ⟨(a, b), hab⟩

theorem IsCompleteRelation.inv {X : Type*} {A B : Set X} {R : Set (X × X)}
    (hR : IsCompleteRelation A B R) : IsCompleteRelation B A (SetRel.inv R) := by
  refine ⟨fun ⟨b, a⟩ h ↦ ⟨(hR.1 h).2, (hR.1 h).1⟩, ?_, ?_⟩
  · rw [SetRel.dom_inv, hR.2.2]
  · rw [SetRel.cod_inv, hR.2.1]

theorem isCompleteRelation_prod {X : Type*} {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty) :
    IsCompleteRelation A B (A ×ˢ B) := by
  refine ⟨Subset.rfl, ext fun a ↦ ?_, ext fun b ↦ ?_⟩
  · simp only [SetRel.mem_dom, Set.mem_prod]
    exact ⟨fun ⟨_, ha, _⟩ ↦ ha, fun ha ↦ ⟨hB.some, ha, hB.some_mem⟩⟩
  · simp only [SetRel.mem_cod, Set.mem_prod]
    exact ⟨fun ⟨_, _, hb⟩ ↦ hb, fun hb ↦ ⟨hA.some, hA.some_mem, hb⟩⟩

/-- Bridge between `IsCompleteRelation A B R` and `Metric.IsCorrespondence` on `A × B`. -/
theorem isCompleteRelation_iff_isCorrespondence {X : Type*} {A B : Set X} (R : Set (A × B)) :
    IsCorrespondence R ↔
      IsCompleteRelation A B ((fun p : A × B ↦ ((p.1 : X), (p.2 : X))) '' R) := by
  constructor
  · intro hR
    refine ⟨?_, ext fun a ↦ ?_, ext fun b ↦ ?_⟩
    · rintro _ ⟨⟨a, b⟩, _, rfl⟩
      exact ⟨a.2, b.2⟩
    · refine ⟨fun ⟨b, p, hp, hpeq⟩ ↦ ?_, fun ha ↦ ?_⟩
      · cases hpeq; exact p.1.2
      · obtain ⟨b, hb⟩ := hR.1 ⟨a, ha⟩
        exact ⟨b.1, (⟨a, ha⟩, b), hb, rfl⟩
    · refine ⟨fun ⟨a, p, hp, hpeq⟩ ↦ ?_, fun hb ↦ ?_⟩
      · cases hpeq; exact p.2.2
      · obtain ⟨a, ha⟩ := hR.2 ⟨b, hb⟩
        exact ⟨a.1, (a, ⟨b, hb⟩), ha, rfl⟩
  · rintro ⟨_, hdom, hcod⟩
    refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
    · have ha' : a ∈ SetRel.dom ((fun p : A × B ↦ ((p.1 : X), (p.2 : X))) '' R) := hdom.symm ▸ ha
      obtain ⟨y, ⟨⟨a', b'⟩, hp, hpeq⟩⟩ := ha'
      simp only [Prod.mk.injEq] at hpeq
      have ha_eq : a' = ⟨a, ha⟩ := Subtype.ext hpeq.1
      rw [ha_eq] at hp
      exact ⟨b', hp⟩
    · have hb' : b ∈ SetRel.cod ((fun p : A × B ↦ ((p.1 : X), (p.2 : X))) '' R) := hcod.symm ▸ hb
      obtain ⟨x, ⟨⟨a', b'⟩, hp, hpeq⟩⟩ := hb'
      simp only [Prod.mk.injEq] at hpeq
      have hb_eq : b' = ⟨b, hb⟩ := Subtype.ext hpeq.2
      rw [hb_eq] at hp
      exact ⟨a', hp⟩

/-- The diagonal relation `{(a, a) | a ∈ A}` inside `A × A`. -/
@[expose]
def diagonalRel {X : Type*} (A : Set X) : Set (X × X) :=
  {p | p.1 ∈ A ∧ p.2 = p.1}

/-- Definitional unfolding of `Metric.diagonalRel`. -/
theorem diagonalRel_def {X : Type*} (A : Set X) :
    diagonalRel A = {p | p.1 ∈ A ∧ p.2 = p.1} := rfl

@[simp, grind =]
theorem mem_diagonalRel {X : Type*} {A : Set X} {p : X × X} :
    p ∈ diagonalRel A ↔ p.1 ∈ A ∧ p.2 = p.1 := Iff.rfl

theorem isCompleteRelation_diagonalRel {X : Type*} (A : Set X) :
    IsCompleteRelation A A (diagonalRel A) := by
  refine ⟨fun ⟨a, b⟩ ⟨ha, hba⟩ ↦ ⟨ha, hba ▸ ha⟩, ext fun a ↦ ?_, ext fun b ↦ ?_⟩
  · simp [SetRel.mem_dom]
  · simp [SetRel.mem_cod]

/-- A relation `R ⊆ A ×ˢ B` is *intersection-complete* (`Example RelHausDist1`, `line 439`) if it
is the intersection of a nonempty family of complete relations between `A` and `B`. -/
@[expose]
def IsIntersectionComplete {X : Type*} (A B : Set X) (R : Set (X × X)) : Prop :=
  R ⊆ A ×ˢ B ∧ ∃ F : Set (Set (X × X)), F.Nonempty ∧ (∀ S ∈ F, IsCompleteRelation A B S) ∧
    R = ⋂₀ F

/-- Definitional unfolding of `Metric.IsIntersectionComplete`. -/
theorem isIntersectionComplete_def {X : Type*} (A B : Set X) (R : Set (X × X)) :
    IsIntersectionComplete A B R =
      (R ⊆ A ×ˢ B ∧ ∃ F : Set (Set (X × X)), F.Nonempty ∧
        (∀ S ∈ F, IsCompleteRelation A B S) ∧ R = ⋂₀ F) := rfl

@[simp, grind =]
theorem isIntersectionComplete_iff {X : Type*} {A B : Set X} {R : Set (X × X)} :
    IsIntersectionComplete A B R ↔
      R ⊆ A ×ˢ B ∧ ∃ F : Set (Set (X × X)), F.Nonempty ∧
        (∀ S ∈ F, IsCompleteRelation A B S) ∧ R = ⋂₀ F := Iff.rfl

theorem IsCompleteRelation.isIntersectionComplete {X : Type*} {A B : Set X} {R : Set (X × X)}
    (hR : IsCompleteRelation A B R) : IsIntersectionComplete A B R :=
  ⟨hR.1, {R}, ⟨R, rfl⟩, fun _ hS ↦ by rwa [Set.mem_singleton_iff.mp hS],
    (Set.sInter_singleton R).symm⟩

theorem isIntersectionComplete_diagonalRel {X : Type*} (A : Set X) :
    IsIntersectionComplete A A (diagonalRel A) :=
  (isCompleteRelation_diagonalRel A).isIntersectionComplete

theorem IsIntersectionComplete.inv {X : Type*} {A B : Set X} {R : Set (X × X)}
    (hR : IsIntersectionComplete A B R) : IsIntersectionComplete B A (SetRel.inv R) := by
  rcases hR with ⟨hsub, F, hFne, hFcomp, rfl⟩
  refine ⟨fun ⟨b, a⟩ h ↦ ⟨(hsub h).2, (hsub h).1⟩, SetRel.inv '' F, hFne.image _, ?_, ?_⟩
  · rintro _ ⟨S, hSF, rfl⟩
    exact (hFcomp S hSF).inv
  · ext ⟨b, a⟩
    simp [SetRel.mem_inv]

end Relations

/-! ### Upper Relational Hausdorff Distance and TI-Criterion (`Example RelHausDist1`,
`Definition UrbGhdTIC`) -/

section UpperRelational

variable {X : Type*} [MetricSpace X]

lemma bddAbove_dist_image_of_subset_prod {A B : BoundedCloseds X} {S : Set (X × X)}
    (hS : S ⊆ (A : Set X) ×ˢ (B : Set X)) :
    BddAbove ((fun p : X × X ↦ dist p.1 p.2) '' S) := by
  refine ⟨diam ((A : Set X) ∪ B), ?_⟩
  rintro _ ⟨⟨a, b⟩, hab, rfl⟩
  exact dist_le_diam_of_mem (A.isBounded.union B.isBounded)
    (subset_union_left (hS hab).1) (subset_union_right (hS hab).2)

/-- The upper relational Hausdorff distance (`Eq. (RelHausDistEq1)` in `Example RelHausDist1`):
$d^R(A, B) := \sup \{ d(a, b) \mid (a, b) \in R(A, B) \}$. -/
@[expose]
noncomputable def upperRelDist (R : BoundedCloseds X → BoundedCloseds X → Set (X × X))
    (A B : BoundedCloseds X) : ℝ :=
  sSup ((fun p : X × X ↦ dist p.1 p.2) '' R A B)

/-- Definitional unfolding of `Metric.upperRelDist`. -/
theorem upperRelDist_def (R : BoundedCloseds X → BoundedCloseds X → Set (X × X))
    (A B : BoundedCloseds X) :
    upperRelDist R A B = sSup ((fun p : X × X ↦ dist p.1 p.2) '' R A B) := rfl

theorem upperRelDist_nonneg (R : BoundedCloseds X → BoundedCloseds X → Set (X × X))
    (A B : BoundedCloseds X) : 0 ≤ upperRelDist R A B := by
  rw [upperRelDist_def]
  exact Real.sSup_nonneg fun _ ⟨p, _, hp⟩ ↦ hp ▸ dist_nonneg

theorem dist_le_upperRelDist {R : BoundedCloseds X → BoundedCloseds X → Set (X × X)}
    {A B : BoundedCloseds X} (hsub : R A B ⊆ (A : Set X) ×ˢ B) {a b : X} (hab : (a, b) ∈ R A B) :
    dist a b ≤ upperRelDist R A B :=
  le_csSup (bddAbove_dist_image_of_subset_prod hsub) ⟨(a, b), hab, rfl⟩

theorem upperRelDist_mono {R₁ R₂ : BoundedCloseds X → BoundedCloseds X → Set (X × X)}
    {A B : BoundedCloseds X} (hsub : R₁ A B ⊆ R₂ A B) (hR₂ : R₂ A B ⊆ (A : Set X) ×ˢ B) :
    upperRelDist R₁ A B ≤ upperRelDist R₂ A B := by
  by_cases hne : (R₁ A B).Nonempty
  · exact csSup_le_csSup (bddAbove_dist_image_of_subset_prod hR₂)
      (hne.image _) (Set.image_mono hsub)
  · rw [upperRelDist_def, Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]
    exact upperRelDist_nonneg R₂ A B

theorem upperRelDist_self_of_diagonal {R : BoundedCloseds X → BoundedCloseds X → Set (X × X)}
    (A : BoundedCloseds X) (hAA : R A A = diagonalRel A) : upperRelDist R A A = 0 := by
  refine le_antisymm ?_ (upperRelDist_nonneg R A A)
  rw [upperRelDist_def, hAA]
  rcases A.nonempty with ⟨a₀, ha₀⟩
  refine csSup_le ⟨0, ⟨(a₀, a₀), ⟨ha₀, rfl⟩, dist_self a₀⟩⟩ ?_
  rintro _ ⟨⟨a, b⟩, ⟨_, hab⟩, rfl⟩
  dsimp only at hab ⊢
  rw [hab, dist_self]

theorem upperRelDist_comm_of_inv {R : BoundedCloseds X → BoundedCloseds X → Set (X × X)}
    (hinv : ∀ A B, R B A = SetRel.inv (R A B)) (A B : BoundedCloseds X) :
    upperRelDist R A B = upperRelDist R B A := by
  rw [upperRelDist_def, upperRelDist_def, hinv A B]
  congr 1
  ext r
  simp only [Set.mem_image, SetRel.mem_inv, Prod.exists]
  constructor
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨b, a, hab, dist_comm b a⟩
  · rintro ⟨b, a, hab, rfl⟩
    exact ⟨a, b, hab, dist_comm a b⟩

theorem hausdorffDist_le_upperRelDist_of_isComplete
    {R : BoundedCloseds X → BoundedCloseds X → Set (X × X)} {A B : BoundedCloseds X}
    (hcomp : IsCompleteRelation (A : Set X) B (R A B)) :
    hausdorffDist (A : Set X) B ≤ upperRelDist R A B := by
  refine hausdorffDist_le_of_infDist (upperRelDist_nonneg R A B) (fun a ha ↦ ?_) (fun b hb ↦ ?_)
  · have ha' : a ∈ SetRel.dom (R A B) := hcomp.2.1.symm ▸ ha
    obtain ⟨b, hab⟩ := ha'
    exact (infDist_le_dist_of_mem (hcomp.1 hab).2).trans (dist_le_upperRelDist hcomp.1 hab)
  · have hb' : b ∈ SetRel.cod (R A B) := hcomp.2.2.symm ▸ hb
    obtain ⟨a, hab⟩ := hb'
    exact (infDist_le_dist_of_mem (hcomp.1 hab).1).trans
      (by rw [dist_comm]; exact dist_le_upperRelDist hcomp.1 hab)

/-- The TI-criterion (`Definition UrbGhdTIC`, `lines 448–450`). -/
@[expose]
def SatisfiesTICriterion (R : BoundedCloseds X → BoundedCloseds X → Set (X × X)) : Prop :=
  ∀ A B C : BoundedCloseds X, ∀ a b : X, (a, b) ∈ R A B →
    ∀ ε : ℝ, 0 < ε → ∃ a' ∈ (A : Set X), ∃ c₁ ∈ (C : Set X), ∃ c₂ ∈ (C : Set X),
      ∃ b' ∈ (B : Set X), (a', c₁) ∈ R A C ∧ (c₂, b') ∈ R C B ∧
        dist a b ≤ dist a' c₁ + dist c₂ b' + ε

/-- Definitional unfolding of `Metric.SatisfiesTICriterion`. -/
theorem satisfiesTICriterion_def (R : BoundedCloseds X → BoundedCloseds X → Set (X × X)) :
    SatisfiesTICriterion R =
      (∀ A B C : BoundedCloseds X, ∀ a b : X, (a, b) ∈ R A B →
        ∀ ε : ℝ, 0 < ε → ∃ a' ∈ (A : Set X), ∃ c₁ ∈ (C : Set X), ∃ c₂ ∈ (C : Set X),
          ∃ b' ∈ (B : Set X), (a', c₁) ∈ R A C ∧ (c₂, b') ∈ R C B ∧
            dist a b ≤ dist a' c₁ + dist c₂ b' + ε) := rfl

/-- The strong `ε/3`-metric proximity criterion mentioned in `Definition UrbGhdTIC`
(`lines 449–450`), which implies `SatisfiesTICriterion`. -/
@[expose]
def SatisfiesStrongTICriterion (R : BoundedCloseds X → BoundedCloseds X → Set (X × X)) : Prop :=
  ∀ A B C : BoundedCloseds X, ∀ a b : X, (a, b) ∈ R A B →
    ∀ ε : ℝ, 0 < ε → ∃ a' ∈ (A : Set X), ∃ c₁ ∈ (C : Set X), ∃ c₂ ∈ (C : Set X),
      ∃ b' ∈ (B : Set X), (a', c₁) ∈ R A C ∧ (c₂, b') ∈ R C B ∧
        dist a a' < ε / 3 ∧ dist c₁ c₂ < ε / 3 ∧ dist b' b < ε / 3

theorem SatisfiesStrongTICriterion.satisfiesTICriterion
    {R : BoundedCloseds X → BoundedCloseds X → Set (X × X)}
    (hstrong : SatisfiesStrongTICriterion R) : SatisfiesTICriterion R := by
  intro A B C a b hab ε hε
  obtain ⟨a', ha', c₁, hc₁, c₂, hc₂, b', hb', hAC, hCB, haa', hc12, hb'b⟩ :=
    hstrong A B C a b hab ε hε
  refine ⟨a', ha', c₁, hc₁, c₂, hc₂, b', hb', hAC, hCB, ?_⟩
  have h1 : dist a b ≤ dist a a' + dist a' b := dist_triangle a a' b
  have h2 : dist a' b ≤ dist a' c₁ + dist c₁ b := dist_triangle a' c₁ b
  have h3 : dist c₁ b ≤ dist c₁ c₂ + dist c₂ b := dist_triangle c₁ c₂ b
  have h4 : dist c₂ b ≤ dist c₂ b' + dist b' b := dist_triangle c₂ b' b
  linarith

/-- Unconditional sufficiency of the TI-criterion (`Definition UrbGhdTIC`) for the triangle
inequality of `upperRelDist R`. -/
theorem SatisfiesTICriterion.triangle {R : BoundedCloseds X → BoundedCloseds X → Set (X × X)}
    (hsub : ∀ A B, R A B ⊆ (A : Set X) ×ˢ B) (hTI : SatisfiesTICriterion R)
    (A B C : BoundedCloseds X) :
    upperRelDist R A B ≤ upperRelDist R A C + upperRelDist R C B := by
  by_cases hne : (R A B).Nonempty
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨a', _, c₁, _, c₂, _, b', _, hAC, hCB, hle⟩ := hTI A B C a b hab ε hε
    have h1 : dist a' c₁ ≤ upperRelDist R A C := dist_le_upperRelDist (hsub A C) hAC
    have h2 : dist c₂ b' ≤ upperRelDist R C B := dist_le_upperRelDist (hsub C B) hCB
    linarith
  · rw [upperRelDist_def, Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]
    exact add_nonneg (upperRelDist_nonneg R A C) (upperRelDist_nonneg R C B)

/-- Repaired necessity and sufficiency of `SatisfiesTICriterion` (`Definition UrbGhdTIC`): under
nonemptiness propagation `(R A B).Nonempty → (R A C).Nonempty ∧ (R C B).Nonempty`, `d^R`
satisfies the triangle inequality if and only if `R` satisfies `SatisfiesTICriterion`. -/
theorem upperRelDist_triangle_iff_satisfiesTICriterion
    {R : BoundedCloseds X → BoundedCloseds X → Set (X × X)}
    (hsub : ∀ A B, R A B ⊆ (A : Set X) ×ˢ B)
    (hne : ∀ A B C, (R A B).Nonempty → (R A C).Nonempty ∧ (R C B).Nonempty) :
    (∀ A B C : BoundedCloseds X,
      upperRelDist R A B ≤ upperRelDist R A C + upperRelDist R C B) ↔
      SatisfiesTICriterion R := by
  refine ⟨fun htri A B C a b hab ε hε ↦ ?_, fun hTI A B C ↦ hTI.triangle hsub A B C⟩
  obtain ⟨hACne, hCBne⟩ := hne A B C ⟨(a, b), hab⟩
  have hAC_lt : upperRelDist R A C - ε / 2 < upperRelDist R A C := by linarith
  have hCB_lt : upperRelDist R C B - ε / 2 < upperRelDist R C B := by linarith
  obtain ⟨_, ⟨⟨a', c₁⟩, hAC, rfl⟩, hlt1⟩ :=
    exists_lt_of_lt_csSup (hACne.image _) hAC_lt
  obtain ⟨_, ⟨⟨c₂, b'⟩, hCB, rfl⟩, hlt2⟩ :=
    exists_lt_of_lt_csSup (hCBne.image _) hCB_lt
  refine ⟨a', (hsub A C hAC).1, c₁, (hsub A C hAC).2, c₂, (hsub C B hCB).1, b',
    (hsub C B hCB).2, hAC, hCB, ?_⟩
  have hle : dist a b ≤ upperRelDist R A B := dist_le_upperRelDist (hsub A B) hab
  linarith [htri A B C]

/-- Induced pseudometric / metric properties of `upperRelDist R`. -/
theorem isPseudometric_upperRelDist {R : BoundedCloseds X → BoundedCloseds X → Set (X × X)}
    (hsub : ∀ A B, R A B ⊆ (A : Set X) ×ˢ B) (hAA : ∀ A, R A A = diagonalRel A)
    (hinv : ∀ A B, R B A = SetRel.inv (R A B)) (hTI : SatisfiesTICriterion R) :
    QuasiUniformity.IsPseudometric (upperRelDist R) := by
  refine ⟨⟨⟨upperRelDist_nonneg R, fun A ↦ upperRelDist_self_of_diagonal A (hAA A)⟩,
    fun A B C ↦ hTI.triangle hsub A C B⟩, fun A B ↦ upperRelDist_comm_of_inv hinv A B⟩

theorem isMetricDist_upperRelDist_of_isComplete
    {R : BoundedCloseds X → BoundedCloseds X → Set (X × X)}
    (hcomp : ∀ A B : BoundedCloseds X, IsCompleteRelation (A : Set X) B (R A B))
    (hAA : ∀ A : BoundedCloseds X, R A A = diagonalRel A)
    (hinv : ∀ A B : BoundedCloseds X, R B A = SetRel.inv (R A B))
    (hTI : SatisfiesTICriterion R) :
    QuasiUniformity.IsMetricDist (upperRelDist R) := by
  have hsub : ∀ A B, R A B ⊆ (A : Set X) ×ˢ B := fun A B ↦ (hcomp A B).1
  refine ⟨isPseudometric_upperRelDist hsub hAA hinv hTI, fun {A B} h ↦ ?_⟩
  have hle := hausdorffDist_le_upperRelDist_of_isComplete (hcomp A B)
  rw [h] at hle
  exact eq_of_dist_eq_zero (le_antisymm (by simpa [BoundedCloseds.dist_eq] using hle) dist_nonneg)

/-- Every symmetric diagonal-vanishing `upperRelDist R` lies in the postmeasure family. -/
theorem upperRelDist_inPostmeasureFamily {R : BoundedCloseds X → BoundedCloseds X → Set (X × X)}
    (hAA : ∀ A, R A A = diagonalRel A) (hinv : ∀ A B, R B A = SetRel.inv (R A B)) :
    InPostmeasureFamily (upperRelDist R) :=
  inPostmeasureFamily_of_nonneg_symm_self (upperRelDist_nonneg R)
    (upperRelDist_comm_of_inv hinv) (fun A ↦ upperRelDist_self_of_diagonal A (hAA A))

end UpperRelational

/-! ### Recovering Hausdorff Distance II.a (`Remark HDRrmk2`) -/

section RecoveringHausdorffIIa

variable {X : Type*} [MetricSpace X]

variable (X) in
/-- The canonical Hausdorff relation (`Remark HDRrmk2`, `line 456`):
$R_H(A, B) := \{(a, b) \in A \times B \mid d(a, b) \le d_H(A, B)\}$. -/
@[expose]
noncomputable def hausdorffRel (A B : Set X) : Set (X × X) :=
  {p ∈ A ×ˢ B | dist p.1 p.2 ≤ hausdorffDist A B}

variable (X) in
/-- Definitional unfolding of `Metric.hausdorffRel`. -/
theorem hausdorffRel_def (A B : Set X) :
    hausdorffRel X A B = {p ∈ A ×ˢ B | dist p.1 p.2 ≤ hausdorffDist A B} := rfl

@[simp, grind =]
theorem mem_hausdorffRel {A B : Set X} {p : X × X} :
    p ∈ hausdorffRel X A B ↔ p.1 ∈ A ∧ p.2 ∈ B ∧ dist p.1 p.2 ≤ hausdorffDist A B := by
  simp [hausdorffRel_def, and_assoc]

variable (X) in
/-- The $\lambda$-scaled Hausdorff relation (`Remark HDRrmk2`, `line 456`):
$R_H^\lambda(A, B) := \{(a, b) \in A \times B \mid d(a, b) \le \lambda d_H(A, B)\}$. -/
@[expose]
noncomputable def scaledHausdorffRel (lam : ℝ) (A B : Set X) : Set (X × X) :=
  {p ∈ A ×ˢ B | dist p.1 p.2 ≤ lam * hausdorffDist A B}

variable (X) in
/-- Definitional unfolding of `Metric.scaledHausdorffRel`. -/
theorem scaledHausdorffRel_def (lam : ℝ) (A B : Set X) :
    scaledHausdorffRel X lam A B = {p ∈ A ×ˢ B | dist p.1 p.2 ≤ lam * hausdorffDist A B} := rfl

@[simp, grind =]
theorem mem_scaledHausdorffRel {lam : ℝ} {A B : Set X} {p : X × X} :
    p ∈ scaledHausdorffRel X lam A B ↔
      p.1 ∈ A ∧ p.2 ∈ B ∧ dist p.1 p.2 ≤ lam * hausdorffDist A B := by
  simp [scaledHausdorffRel_def, and_assoc]

/-- Intersection formula `Remark HDRrmk2` (`line 456`):
$R_H(A, B) = \bigcap_{\lambda > 1} R_H^\lambda(A, B)$. -/
theorem hausdorffRel_eq_iInter_scaledHausdorffRel (A B : Set X) :
    hausdorffRel X A B = ⋂ lam ∈ Set.Ioi (1 : ℝ), scaledHausdorffRel X lam A B := by
  ext ⟨a, b⟩
  simp only [mem_hausdorffRel, Set.mem_iInter, mem_scaledHausdorffRel]
  constructor
  · rintro ⟨ha, hb, hle⟩ lam hlam
    refine ⟨ha, hb, hle.trans (le_mul_of_one_le_left hausdorffDist_nonneg hlam.le)⟩
  · intro hall
    obtain ⟨ha, hb, _⟩ := hall 2 one_lt_two
    refine ⟨ha, hb, ?_⟩
    rcases (hausdorffDist_nonneg (s := A) (t := B)).eq_or_lt with h0 | hpos
    · have h2 := (hall 2 one_lt_two).2.2
      simpa [← h0] using h2
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let lam : ℝ := 1 + ε / hausdorffDist A B
      have hlam : 1 < lam := lt_add_of_pos_right 1 (div_pos hε hpos)
      have hmem := (hall lam hlam).2.2
      have hcalc : lam * hausdorffDist A B = hausdorffDist A B + ε := by
        dsimp [lam]; field_simp
      exact hmem.trans_eq hcalc

theorem hausdorffRel_self (A : BoundedCloseds X) :
    hausdorffRel X A A = diagonalRel A := by
  ext ⟨a, b⟩
  simp only [mem_hausdorffRel, hausdorffDist_self_zero, dist_le_zero, mem_diagonalRel]
  exact ⟨fun ⟨ha, _, h⟩ ↦ ⟨ha, h.symm⟩, fun ⟨ha, hba⟩ ↦ ⟨ha, hba ▸ ha, hba.symm⟩⟩

theorem hausdorffRel_inv (A B : Set X) :
    SetRel.inv (hausdorffRel X A B) = hausdorffRel X B A := by
  ext ⟨b, a⟩
  simp [SetRel.mem_inv, dist_comm, hausdorffDist_comm, and_left_comm]

theorem isCompleteRelation_scaledHausdorffRel {lam : ℝ} (hlam : 1 < lam)
    (A B : BoundedCloseds X) :
    IsCompleteRelation (A : Set X) B (scaledHausdorffRel X lam A B) := by
  have hfin : hausdorffEDist (A : Set X) B ≠ ⊤ := BoundedCloseds.hausdorffEDist_ne_top A B
  have hfin' : hausdorffEDist (B : Set X) A ≠ ⊤ := by rwa [hausdorffEDist_comm]
  refine ⟨fun _ h ↦ ⟨(mem_scaledHausdorffRel.mp h).1, (mem_scaledHausdorffRel.mp h).2.1⟩,
    ext fun a ↦ ?_, ext fun b ↦ ?_⟩
  · refine ⟨fun ⟨b, hb⟩ ↦ (mem_scaledHausdorffRel.mp hb).1, fun ha ↦ ?_⟩
    rcases (hausdorffDist_nonneg (s := (A : Set X)) (t := B)).eq_or_lt with h0 | hpos
    · have heq : A = B := eq_of_dist_eq_zero (by simpa [BoundedCloseds.dist_eq] using h0.symm)
      subst heq
      exact ⟨a, mem_scaledHausdorffRel.mpr ⟨ha, ha, by simp⟩⟩
    · have hgap : 0 < (lam - 1) * hausdorffDist (A : Set X) B :=
        mul_pos (sub_pos.mpr hlam) hpos
      have hinf_lt : infDist a B < lam * hausdorffDist (A : Set X) B := by
        have hle := infDist_le_hausdorffDist_of_mem ha hfin
        linarith
      obtain ⟨b, hbB, hdist⟩ := (infDist_lt_iff B.nonempty).mp hinf_lt
      exact ⟨b, mem_scaledHausdorffRel.mpr ⟨ha, hbB, hdist.le⟩⟩
  · refine ⟨fun ⟨a, ha⟩ ↦ (mem_scaledHausdorffRel.mp ha).2.1, fun hb ↦ ?_⟩
    rcases (hausdorffDist_nonneg (s := (A : Set X)) (t := B)).eq_or_lt with h0 | hpos
    · have heq : A = B := eq_of_dist_eq_zero (by simpa [BoundedCloseds.dist_eq] using h0.symm)
      subst heq
      exact ⟨b, mem_scaledHausdorffRel.mpr ⟨hb, hb, by simp⟩⟩
    · have hgap : 0 < (lam - 1) * hausdorffDist (A : Set X) B :=
        mul_pos (sub_pos.mpr hlam) hpos
      have hinf_lt : infDist b A < lam * hausdorffDist (A : Set X) B := by
        have hle := infDist_le_hausdorffDist_of_mem hb hfin'
        rw [hausdorffDist_comm] at hle
        linarith
      obtain ⟨a, haA, hdist⟩ := (infDist_lt_iff A.nonempty).mp hinf_lt
      rw [dist_comm] at hdist
      exact ⟨a, mem_scaledHausdorffRel.mpr ⟨haA, hb, hdist.le⟩⟩

theorem isIntersectionComplete_hausdorffRel (A B : BoundedCloseds X) :
    IsIntersectionComplete (A : Set X) B (hausdorffRel X A B) := by
  refine ⟨fun _ h ↦ ⟨(mem_hausdorffRel.mp h).1, (mem_hausdorffRel.mp h).2.1⟩,
    Set.range (fun lam : Set.Ioi (1 : ℝ) ↦ scaledHausdorffRel X lam.1 A B),
    ⟨scaledHausdorffRel X 2 A B, ⟨⟨2, one_lt_two⟩, rfl⟩⟩, ?_, ?_⟩
  · rintro _ ⟨lam, rfl⟩
    exact isCompleteRelation_scaledHausdorffRel lam.2 A B
  · rw [hausdorffRel_eq_iInter_scaledHausdorffRel]
    ext p
    simp

theorem upperRelDist_scaledHausdorffRel_bounds {lam : ℝ} (hlam : 1 < lam)
    (A B : BoundedCloseds X) :
    hausdorffDist (A : Set X) B ≤
        upperRelDist (fun U V ↦ scaledHausdorffRel X lam U V) A B ∧
      upperRelDist (fun U V ↦ scaledHausdorffRel X lam U V) A B ≤
        lam * hausdorffDist (A : Set X) B := by
  have hcomp := isCompleteRelation_scaledHausdorffRel hlam A B
  refine ⟨hausdorffDist_le_upperRelDist_of_isComplete hcomp, ?_⟩
  rw [upperRelDist_def]
  have hne : (scaledHausdorffRel X lam A B).Nonempty := hcomp.nonempty A.nonempty
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨⟨a, b⟩, hab, rfl⟩
  exact (mem_scaledHausdorffRel.mp hab).2.2

/-- Exact scaled-infimum recovery of `hausdorffDist` on all of `BoundedCloseds X` (`Remark HDRrmk2`
repaired without compactness). -/
theorem iInf_upperRelDist_scaledHausdorffRel (A B : BoundedCloseds X) :
    (⨅ lam : Set.Ioi (1 : ℝ), upperRelDist (fun U V ↦ scaledHausdorffRel X lam.1 U V) A B) =
      hausdorffDist (A : Set X) B := by
  have : Nonempty (Set.Ioi (1 : ℝ)) := ⟨⟨2, one_lt_two⟩⟩
  refine le_antisymm ?_ ?_
  · rcases (hausdorffDist_nonneg (s := (A : Set X)) (t := B)).eq_or_lt with h0 | hpos
    · have h2 := (upperRelDist_scaledHausdorffRel_bounds one_lt_two A B).2
      have hle : (⨅ lam : Set.Ioi (1 : ℝ),
          upperRelDist (fun U V ↦ scaledHausdorffRel X lam.1 U V) A B) ≤
            upperRelDist (fun U V ↦ scaledHausdorffRel X 2 U V) A B :=
        ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ upperRelDist_nonneg _ A B⟩
          (⟨2, one_lt_two⟩ : Set.Ioi (1 : ℝ))
      linarith
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let lam : ℝ := 1 + ε / hausdorffDist (A : Set X) B
      have hlam : 1 < lam := lt_add_of_pos_right 1 (div_pos hε hpos)
      have hle : (⨅ l : Set.Ioi (1 : ℝ),
          upperRelDist (fun U V ↦ scaledHausdorffRel X l.1 U V) A B) ≤
            upperRelDist (fun U V ↦ scaledHausdorffRel X lam U V) A B :=
        ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ ↦ upperRelDist_nonneg _ A B⟩
          (⟨lam, hlam⟩ : Set.Ioi (1 : ℝ))
      have hup := (upperRelDist_scaledHausdorffRel_bounds hlam A B).2
      have hcalc : lam * hausdorffDist (A : Set X) B = hausdorffDist (A : Set X) B + ε := by
        dsimp [lam]; field_simp
      linarith
  · exact le_ciInf fun lam ↦ (upperRelDist_scaledHausdorffRel_bounds lam.2 A B).1

/-- On compact sets (`IsCompact`), `hausdorffRel X A B` is complete (`Remark HDRrmk2` repaired). -/
theorem isCompleteRelation_hausdorffRel_of_isCompact {A B : BoundedCloseds X}
    (hAc : IsCompact (A : Set X)) (hBc : IsCompact (B : Set X)) :
    IsCompleteRelation (A : Set X) B (hausdorffRel X A B) := by
  have hfin : hausdorffEDist (A : Set X) B ≠ ⊤ := BoundedCloseds.hausdorffEDist_ne_top A B
  have hfin' : hausdorffEDist (B : Set X) A ≠ ⊤ := by rwa [hausdorffEDist_comm]
  refine ⟨fun _ h ↦ ⟨(mem_hausdorffRel.mp h).1, (mem_hausdorffRel.mp h).2.1⟩,
    ext fun a ↦ ?_, ext fun b ↦ ?_⟩
  · refine ⟨fun ⟨b, hb⟩ ↦ (mem_hausdorffRel.mp hb).1, fun ha ↦ ?_⟩
    obtain ⟨b, hbB, hdist⟩ := hBc.exists_infDist_eq_dist B.nonempty a
    have hle : dist a b ≤ hausdorffDist (A : Set X) B :=
      hdist ▸ infDist_le_hausdorffDist_of_mem ha hfin
    exact ⟨b, mem_hausdorffRel.mpr ⟨ha, hbB, hle⟩⟩
  · refine ⟨fun ⟨a, ha⟩ ↦ (mem_hausdorffRel.mp ha).2.1, fun hb ↦ ?_⟩
    obtain ⟨a, haA, hdist⟩ := hAc.exists_infDist_eq_dist A.nonempty b
    have hle : dist a b ≤ hausdorffDist (A : Set X) B := by
      rw [dist_comm, hausdorffDist_comm]
      exact hdist ▸ infDist_le_hausdorffDist_of_mem hb hfin'
    exact ⟨a, mem_hausdorffRel.mpr ⟨haA, hb, hle⟩⟩

/-- Every pair of nonempty compact sets admits `(a, b) ∈ hausdorffRel X A B` realizing
`dist a b = hausdorffDist A B`. -/
theorem exists_mem_hausdorffRel_dist_eq {A B : NonemptyCompacts X} :
    ∃ a ∈ (A : Set X), ∃ b ∈ (B : Set X),
      (a, b) ∈ hausdorffRel X A B ∧ dist a b = hausdorffDist (A : Set X) B := by
  have hcontA : ContinuousOn (fun a : X ↦ infDist a B) A :=
    (continuous_infDist_pt (B : Set X)).continuousOn
  have hcontB : ContinuousOn (fun b : X ↦ infDist b A) B :=
    (continuous_infDist_pt (A : Set X)).continuousOn
  obtain ⟨a₀, ha₀, hmaxA⟩ := A.isCompact.exists_isMaxOn A.nonempty hcontA
  obtain ⟨b₀, hb₀, hdistA⟩ := B.isCompact.exists_infDist_eq_dist B.nonempty a₀
  obtain ⟨b₁, hb₁, hmaxB⟩ := B.isCompact.exists_isMaxOn B.nonempty hcontB
  obtain ⟨a₁, ha₁, hdistB⟩ := A.isCompact.exists_infDist_eq_dist A.nonempty b₁
  have hrepr := hausdorffDist_eq_max_iSup_infDist A.nonempty A.isCompact.isBounded
    B.nonempty B.isCompact.isBounded
  have : Nonempty (A : Set X) := A.nonempty.to_subtype
  have : Nonempty (B : Set X) := B.nonempty.to_subtype
  have hsupA : (⨆ a : (A : Set X), infDist (a : X) B) = infDist a₀ B :=
    le_antisymm (ciSup_le fun ⟨a, ha⟩ ↦ hmaxA ha) (le_ciSup_of_le
      ⟨infDist a₀ B, by rintro _ ⟨⟨a, ha⟩, rfl⟩; exact hmaxA ha⟩ ⟨a₀, ha₀⟩ le_rfl)
  have hsupB : (⨆ b : (B : Set X), infDist (b : X) A) = infDist b₁ A :=
    le_antisymm (ciSup_le fun ⟨b, hb⟩ ↦ hmaxB hb) (le_ciSup_of_le
      ⟨infDist b₁ A, by rintro _ ⟨⟨b, hb⟩, rfl⟩; exact hmaxB hb⟩ ⟨b₁, hb₁⟩ le_rfl)
  rw [hsupA, hsupB] at hrepr
  rcases le_total (infDist a₀ B) (infDist b₁ A) with hAB | hBA
  · have heq : hausdorffDist (A : Set X) B = dist a₁ b₁ := by
      rw [hrepr, max_eq_right hAB, hdistB, dist_comm]
    exact ⟨a₁, ha₁, b₁, hb₁, mem_hausdorffRel.mpr ⟨ha₁, hb₁, heq.symm.le⟩, heq.symm⟩
  · have heq : hausdorffDist (A : Set X) B = dist a₀ b₀ := by
      rw [hrepr, max_eq_left hBA, hdistA]
    exact ⟨a₀, ha₀, b₀, hb₀, mem_hausdorffRel.mpr ⟨ha₀, hb₀, heq.symm.le⟩, heq.symm⟩

/-- On compact sets (`NonemptyCompacts X`), `d^{R_H}(A, B) = d_H(A, B)` (`Remark HDRrmk2`). -/
theorem upperRelDist_hausdorffRel_eq_of_compacts (A B : NonemptyCompacts X) :
    upperRelDist (fun U V ↦ hausdorffRel X U V)
      (nonemptyCompactsToBoundedCloseds A) (nonemptyCompactsToBoundedCloseds B) =
      hausdorffDist (A : Set X) B := by
  obtain ⟨a, ha, b, hb, hab, hdist⟩ := exists_mem_hausdorffRel_dist_eq (A := A) (B := B)
  refine le_antisymm ?_ ?_
  · rw [upperRelDist_def]
    refine csSup_le ⟨dist a b, ⟨(a, b), hab, rfl⟩⟩ ?_
    rintro _ ⟨⟨u, v⟩, huv, rfl⟩
    exact (mem_hausdorffRel.mp huv).2.2
  · rw [← hdist]
    exact dist_le_upperRelDist (fun _ h ↦ ⟨(mem_hausdorffRel.mp h).1, (mem_hausdorffRel.mp h).2.1⟩)
      hab

/-- On compact sets, `hausdorffRel` satisfies the TI-criterion (`Remark HDRrmk2` repaired). -/
theorem satisfiesTICriterion_hausdorffRel_compacts (A B C : NonemptyCompacts X)
    {a b : X} (hab : (a, b) ∈ hausdorffRel X A B) {ε : ℝ} (hε : 0 < ε) :
    ∃ a' ∈ (A : Set X), ∃ c₁ ∈ (C : Set X), ∃ c₂ ∈ (C : Set X), ∃ b' ∈ (B : Set X),
      (a', c₁) ∈ hausdorffRel X A C ∧ (c₂, b') ∈ hausdorffRel X C B ∧
        dist a b ≤ dist a' c₁ + dist c₂ b' + ε := by
  obtain ⟨a', ha', c₁, hc₁, hAC, hdAC⟩ := exists_mem_hausdorffRel_dist_eq (A := A) (B := C)
  obtain ⟨c₂, hc₂, b', hb', hCB, hdCB⟩ := exists_mem_hausdorffRel_dist_eq (A := C) (B := B)
  refine ⟨a', ha', c₁, hc₁, c₂, hc₂, b', hb', hAC, hCB, ?_⟩
  have hle : dist a b ≤ hausdorffDist (A : Set X) B := (mem_hausdorffRel.mp hab).2.2
  have htri := hausdorffDist_triangle (u := (B : Set X))
    (BoundedCloseds.hausdorffEDist_ne_top (nonemptyCompactsToBoundedCloseds A)
      (nonemptyCompactsToBoundedCloseds C))
  simp only [coe_nonemptyCompactsToBoundedCloseds] at htri
  linarith

end RecoveringHausdorffIIa

/-! ### Collective Upper Relational Hausdorff Distance (`Example RelHausDist2`, `Claim`) -/

section CollectiveUpperRelational

variable {X : Type*} [MetricSpace X]

/-- Collective upper relational Hausdorff distance (`Eq. (RelHausDistEq2)` in
`Example RelHausDist2`): $d^{\mathcal{R}}(A, B) := \inf_{R \in \mathcal{R}} d^R(A, B)$. -/
@[expose]
noncomputable def collectiveUpperRelDist
    (ℛ : Set (BoundedCloseds X → BoundedCloseds X → Set (X × X)))
    (A B : BoundedCloseds X) : ℝ :=
  sInf ((fun R ↦ upperRelDist R A B) '' ℛ)

/-- Definitional unfolding of `Metric.collectiveUpperRelDist`. -/
theorem collectiveUpperRelDist_def
    (ℛ : Set (BoundedCloseds X → BoundedCloseds X → Set (X × X)))
    (A B : BoundedCloseds X) :
    collectiveUpperRelDist ℛ A B = sInf ((fun R ↦ upperRelDist R A B) '' ℛ) := rfl

theorem collectiveUpperRelDist_nonneg
    (ℛ : Set (BoundedCloseds X → BoundedCloseds X → Set (X × X)))
    (A B : BoundedCloseds X) : 0 ≤ collectiveUpperRelDist ℛ A B := by
  rw [collectiveUpperRelDist_def]
  by_cases hne : ℛ.Nonempty
  · exact le_csInf (hne.image _) (fun _ ⟨R, _, hEq⟩ ↦ hEq ▸ upperRelDist_nonneg R A B)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sInf_empty]

theorem collectiveUpperRelDist_self_of_diagonal
    {ℛ : Set (BoundedCloseds X → BoundedCloseds X → Set (X × X))}
    (hℛ : ℛ.Nonempty) (hAA : ∀ R ∈ ℛ, ∀ A, R A A = diagonalRel A)
    (A : BoundedCloseds X) : collectiveUpperRelDist ℛ A A = 0 := by
  refine le_antisymm ?_ (collectiveUpperRelDist_nonneg ℛ A A)
  obtain ⟨R, hR⟩ := hℛ
  have hle : collectiveUpperRelDist ℛ A A ≤ upperRelDist R A A :=
    csInf_le ⟨0, fun _ ⟨S, _, hEq⟩ ↦ hEq ▸ upperRelDist_nonneg S A A⟩ ⟨R, hR, rfl⟩
  rwa [upperRelDist_self_of_diagonal A (hAA R hR A)] at hle

theorem collectiveUpperRelDist_comm_of_inv
    {ℛ : Set (BoundedCloseds X → BoundedCloseds X → Set (X × X))}
    (hinv : ∀ R ∈ ℛ, ∀ A B, R B A = SetRel.inv (R A B))
    (A B : BoundedCloseds X) :
    collectiveUpperRelDist ℛ A B = collectiveUpperRelDist ℛ B A := by
  rw [collectiveUpperRelDist_def, collectiveUpperRelDist_def]
  congr 1
  ext r
  simp only [Set.mem_image]
  constructor
  · rintro ⟨R, hR, rfl⟩
    exact ⟨R, hR, (upperRelDist_comm_of_inv (hinv R hR) A B).symm⟩
  · rintro ⟨R, hR, rfl⟩
    exact ⟨R, hR, upperRelDist_comm_of_inv (hinv R hR) A B⟩

/-- Downward-directedness of a relational selection family `ℛ`: every pair `R', R'' ∈ ℛ` admits a
common refinement `R ∈ ℛ` with `R A B ⊆ R' A B ∩ R'' A B` for all `A, B`. -/
@[expose]
def IsDownwardDirectedRelFamily
    (ℛ : Set (BoundedCloseds X → BoundedCloseds X → Set (X × X))) : Prop :=
  ∀ R' ∈ ℛ, ∀ R'' ∈ ℛ, ∃ R ∈ ℛ, ∀ A B : BoundedCloseds X, R A B ⊆ R' A B ∩ R'' A B

/-- Repaired `Claim` after `Example RelHausDist2` (`lines 471–477`): if `ℛ` is downward-directed
and every `d^R` (`R ∈ ℛ`) satisfies the triangle inequality, then `d^ℛ` satisfies the triangle
inequality. -/
theorem collectiveUpperRelDist_triangle_of_isDownwardDirected
    {ℛ : Set (BoundedCloseds X → BoundedCloseds X → Set (X × X))}
    (hsub : ∀ R ∈ ℛ, ∀ A B : BoundedCloseds X, R A B ⊆ (A : Set X) ×ˢ B)
    (hdir : IsDownwardDirectedRelFamily ℛ)
    (htri : ∀ R ∈ ℛ, ∀ A B C : BoundedCloseds X,
      upperRelDist R A B ≤ upperRelDist R A C + upperRelDist R C B)
    (A B C : BoundedCloseds X) :
    collectiveUpperRelDist ℛ A B ≤
      collectiveUpperRelDist ℛ A C + collectiveUpperRelDist ℛ C B := by
  by_cases hne : ℛ.Nonempty
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hbdd_AC : BddBelow ((fun R ↦ upperRelDist R A C) '' ℛ) :=
      ⟨0, fun _ ⟨R, _, hEq⟩ ↦ hEq ▸ upperRelDist_nonneg R A C⟩
    have hbdd_CB : BddBelow ((fun R ↦ upperRelDist R C B) '' ℛ) :=
      ⟨0, fun _ ⟨R, _, hEq⟩ ↦ hEq ▸ upperRelDist_nonneg R C B⟩
    have hbdd_AB : BddBelow ((fun R ↦ upperRelDist R A B) '' ℛ) :=
      ⟨0, fun _ ⟨R, _, hEq⟩ ↦ hEq ▸ upperRelDist_nonneg R A B⟩
    obtain ⟨_, ⟨R', hR', rfl⟩, hlt1⟩ :=
      exists_lt_of_csInf_lt (hne.image _) (by linarith :
        collectiveUpperRelDist ℛ A C < collectiveUpperRelDist ℛ A C + ε / 2)
    obtain ⟨_, ⟨R'', hR'', rfl⟩, hlt2⟩ :=
      exists_lt_of_csInf_lt (hne.image _) (by linarith :
        collectiveUpperRelDist ℛ C B < collectiveUpperRelDist ℛ C B + ε / 2)
    obtain ⟨R, hR, hRsub⟩ := hdir R' hR' R'' hR''
    have hAB : collectiveUpperRelDist ℛ A B ≤ upperRelDist R A B :=
      csInf_le hbdd_AB ⟨R, hR, rfl⟩
    have hAC : upperRelDist R A C ≤ upperRelDist R' A C :=
      upperRelDist_mono (fun _ h ↦ (hRsub A C h).1) (hsub R' hR' A C)
    have hCB : upperRelDist R C B ≤ upperRelDist R'' C B :=
      upperRelDist_mono (fun _ h ↦ (hRsub C B h).2) (hsub R'' hR'' C B)
    linarith [htri R hR A B C]
  · rw [collectiveUpperRelDist_def, collectiveUpperRelDist_def, collectiveUpperRelDist_def,
      Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sInf_empty]
    norm_num

theorem collectiveUpperRelDist_inPostmeasureFamily
    {ℛ : Set (BoundedCloseds X → BoundedCloseds X → Set (X × X))}
    (hℛ : ℛ.Nonempty) (hAA : ∀ R ∈ ℛ, ∀ A, R A A = diagonalRel A)
    (hinv : ∀ R ∈ ℛ, ∀ A B, R B A = SetRel.inv (R A B)) :
    InPostmeasureFamily (collectiveUpperRelDist ℛ) :=
  inPostmeasureFamily_of_nonneg_symm_self (collectiveUpperRelDist_nonneg ℛ)
    (collectiveUpperRelDist_comm_of_inv hinv)
    (collectiveUpperRelDist_self_of_diagonal hℛ hAA)

end CollectiveUpperRelational

/-! ### Lower Relational Hausdorff Distance (`Example RelHausDist3`, `Remark HDRrmk3`) -/

section LowerRelational

variable {X : Type*} [MetricSpace X]

/-- The lower relational Hausdorff distance (`Eq. (RelHausDistEq3)` in `Example RelHausDist3`):
$d_S(A, B) := d_H(A_{S(A, B)}, {}_{S(A, B)}B)$. -/
@[expose]
noncomputable def lowerRelDist (S : BoundedCloseds X → BoundedCloseds X → Set (X × X))
    (A B : BoundedCloseds X) : ℝ :=
  hausdorffDist (SetRel.dom (S A B)) (SetRel.cod (S A B))

/-- Definitional unfolding of `lowerRelDist`. -/
theorem lowerRelDist_def (S : BoundedCloseds X → BoundedCloseds X → Set (X × X))
    (A B : BoundedCloseds X) :
    lowerRelDist S A B = hausdorffDist (SetRel.dom (S A B)) (SetRel.cod (S A B)) := rfl

theorem lowerRelDist_nonneg (S : BoundedCloseds X → BoundedCloseds X → Set (X × X))
    (A B : BoundedCloseds X) : 0 ≤ lowerRelDist S A B := by
  rw [lowerRelDist_def S A B]
  exact hausdorffDist_nonneg

theorem lowerRelDist_self_of_symm {S : BoundedCloseds X → BoundedCloseds X → Set (X × X)}
    (hsymm : ∀ A : BoundedCloseds X, SetRel.inv (S A A) = S A A) (A : BoundedCloseds X) :
    lowerRelDist S A A = 0 := by
  rw [lowerRelDist_def]
  have hdom : SetRel.dom (S A A) = SetRel.cod (S A A) := by
    calc
      SetRel.dom (S A A) = SetRel.dom (SetRel.inv (S A A)) := by rw [hsymm A]
      _ = SetRel.cod (S A A) := SetRel.dom_inv
  rw [hdom, hausdorffDist_self_zero]

theorem lowerRelDist_comm_of_inv {S : BoundedCloseds X → BoundedCloseds X → Set (X × X)}
    (hinv : ∀ A B : BoundedCloseds X, S B A = SetRel.inv (S A B)) (A B : BoundedCloseds X) :
    lowerRelDist S A B = lowerRelDist S B A := by
  rw [lowerRelDist_def, lowerRelDist_def, hinv A B, SetRel.dom_inv, SetRel.cod_inv,
    hausdorffDist_comm]

/-- Four equivalent representations of `lowerRelDist S A B` (`Eq. (RelHausDistEq3)` in
`Example RelHausDist3`, `lines 482–485`) when `S A B` is nonempty inside `A ×ˢ B`. -/
theorem lowerRelDist_eq_representations {S : BoundedCloseds X → BoundedCloseds X → Set (X × X)}
    {A B : BoundedCloseds X} (hsub : S A B ⊆ (A : Set X) ×ˢ B) (hne : (S A B).Nonempty) :
    lowerRelDist S A B =
        max (⨆ a : SetRel.dom (S A B), infDist (a : X) (SetRel.cod (S A B)))
          (⨆ b : SetRel.cod (S A B), infDist (b : X) (SetRel.dom (S A B))) ∧
      lowerRelDist S A B = sInf {r : ℝ | 0 < r ∧
        SetRel.dom (S A B) ∪ SetRel.cod (S A B) ⊆
          closedInfDistBall r (SetRel.dom (S A B)) ∩
            closedInfDistBall r (SetRel.cod (S A B))} ∧
      lowerRelDist S A B =
        ⨆ x : ↑(SetRel.dom (S A B) ∪ SetRel.cod (S A B)),
          |infDist (x : X) (SetRel.dom (S A B)) - infDist (x : X) (SetRel.cod (S A B))| ∧
      lowerRelDist S A B =
        ⨆ x : X, |infDist x (SetRel.dom (S A B)) - infDist x (SetRel.cod (S A B))| := by
  obtain ⟨⟨a₀, b₀⟩, hab₀⟩ := hne
  have hdom_ne : (SetRel.dom (S A B)).Nonempty := ⟨a₀, b₀, hab₀⟩
  have hcod_ne : (SetRel.cod (S A B)).Nonempty := ⟨b₀, a₀, hab₀⟩
  have hdom_bdd : IsBounded (SetRel.dom (S A B)) :=
    A.isBounded.subset fun a ⟨b, hab⟩ ↦ (hsub hab).1
  have hcod_bdd : IsBounded (SetRel.cod (S A B)) :=
    B.isBounded.subset fun b ⟨a, hab⟩ ↦ (hsub hab).2
  rw [lowerRelDist_def]
  exact ⟨hausdorffDist_eq_max_iSup_infDist hdom_ne hdom_bdd hcod_ne hcod_bdd,
    hausdorffDist_eq_sInf_closedInfDistBall hdom_ne hdom_bdd hcod_ne hcod_bdd,
    hausdorffDist_eq_iSup_union_abs_infDist_sub hdom_ne hdom_bdd hcod_ne hcod_bdd,
    hausdorffDist_eq_iSup_abs_infDist_sub hdom_ne hdom_bdd hcod_ne hcod_bdd⟩

/-- Recovering Hausdorff distance II.b (`Remark HDRrmk3`, `lines 488–493`): whenever `S_H A B` is
complete for every pair `(A, B)`, `d_{S_H}(A, B) = d_H(A, B)`. -/
theorem lowerRelDist_eq_hausdorffDist_of_isComplete
    {S : BoundedCloseds X → BoundedCloseds X → Set (X × X)}
    (hcomp : ∀ A B : BoundedCloseds X, IsCompleteRelation (A : Set X) B (S A B))
    (A B : BoundedCloseds X) :
    lowerRelDist S A B = hausdorffDist (A : Set X) B := by
  rw [lowerRelDist_def, (hcomp A B).2.1, (hcomp A B).2.2]

/-- Unconditional triangle inequality for `lowerRelDist` (`Example RelHausDist3`, `lines 494–497`)
under the coherence condition `∀ A B C, SetRel.cod (S A B) = SetRel.dom (S B C)`. -/
theorem lowerRelDist_triangle_of_cod_eq_dom
    {S : BoundedCloseds X → BoundedCloseds X → Set (X × X)}
    (hsub : ∀ A B : BoundedCloseds X, S A B ⊆ (A : Set X) ×ˢ B)
    (hcoh : ∀ A B C : BoundedCloseds X, SetRel.cod (S A B) = SetRel.dom (S B C))
    (A B C : BoundedCloseds X) :
    lowerRelDist S A B ≤ lowerRelDist S A C + lowerRelDist S C B := by
  by_cases hne : (S A B).Nonempty
  · have hdom_eq : SetRel.dom (S A B) = SetRel.dom (S A C) := by
      rw [← hcoh A A B, hcoh A A C]
    have hcod_eq : SetRel.cod (S A B) = SetRel.cod (S C B) := by
      rw [hcoh A B B, ← hcoh C B B]
    have hmid_eq : SetRel.cod (S A C) = SetRel.dom (S C B) := hcoh A C B
    obtain ⟨⟨a₀, b₀⟩, hab₀⟩ := hne
    have hAC_dom_ne : (SetRel.dom (S A C)).Nonempty := by
      rw [← hdom_eq]
      exact ⟨a₀, b₀, hab₀⟩
    have hAC_cod_ne : (SetRel.cod (S A C)).Nonempty := by
      obtain ⟨a, c, hac⟩ := hAC_dom_ne
      exact ⟨c, a, hac⟩
    have hAC_dom_bdd : IsBounded (SetRel.dom (S A C)) :=
      A.isBounded.subset fun a ⟨c, hac⟩ ↦ (hsub A C hac).1
    have hAC_cod_bdd : IsBounded (SetRel.cod (S A C)) :=
      C.isBounded.subset fun c ⟨a, hac⟩ ↦ (hsub A C hac).2
    have hfin : hausdorffEDist (SetRel.dom (S A C)) (SetRel.cod (S A C)) ≠ ⊤ :=
      hausdorffEDist_ne_top_of_nonempty_of_bounded hAC_dom_ne hAC_cod_ne hAC_dom_bdd hAC_cod_bdd
    rw [lowerRelDist_def, lowerRelDist_def, lowerRelDist_def, hdom_eq, hcod_eq, ← hmid_eq]
    exact hausdorffDist_triangle hfin
  · rw [lowerRelDist_def, Set.not_nonempty_iff_eq_empty.mp hne, SetRel.dom_empty, SetRel.cod_empty,
      hausdorffDist_self_zero]
    exact add_nonneg (lowerRelDist_nonneg S A C) (lowerRelDist_nonneg S C B)

theorem lowerRelDist_inPostmeasureFamily {S : BoundedCloseds X → BoundedCloseds X → Set (X × X)}
    (hsymm : ∀ A : BoundedCloseds X, SetRel.inv (S A A) = S A A)
    (hinv : ∀ A B : BoundedCloseds X, S B A = SetRel.inv (S A B)) :
    InPostmeasureFamily (lowerRelDist S) :=
  inPostmeasureFamily_of_nonneg_symm_self (lowerRelDist_nonneg S)
    (lowerRelDist_comm_of_inv hinv) (lowerRelDist_self_of_symm hsymm)

end LowerRelational

/-! ### Non-Vacuous Intended-Domain Witnesses on `ℝ` -/

section Witnesses

/-- Complete Hausdorff-relation witness on compact intervals `[0, 1]` and `[1, 3]` in `ℝ`:
`d^{R_H}([0, 1], [1, 3]) = d_H([0, 1], [1, 3]) = 2`. -/
theorem upperRelDist_hausdorffRel_Icc_zero_one_one_three :
    let K : NonemptyCompacts ℝ := ⟨⟨Set.Icc (0 : ℝ) 1, isCompact_Icc⟩, ⟨0, by norm_num⟩⟩
    let L : NonemptyCompacts ℝ := ⟨⟨Set.Icc (1 : ℝ) 3, isCompact_Icc⟩, ⟨1, by norm_num⟩⟩
    upperRelDist (fun U V ↦ hausdorffRel ℝ U V)
      (nonemptyCompactsToBoundedCloseds K) (nonemptyCompactsToBoundedCloseds L) = 2 := by
  intro K L
  rw [upperRelDist_hausdorffRel_eq_of_compacts K L]
  refine le_antisymm ?_ ?_
  · refine hausdorffDist_le_of_infDist (by norm_num) ?_ ?_
    · intro a ha
      exact (infDist_le_dist_of_mem (x := a) (y := (1 : ℝ))
        (by change (1 : ℝ) ∈ Set.Icc 1 3; norm_num)).trans (by
          rw [Real.dist_eq, abs_le]; constructor <;> linarith [ha.1, ha.2])
    · intro b hb
      exact (infDist_le_dist_of_mem (x := b) (y := (1 : ℝ))
        (by change (1 : ℝ) ∈ Set.Icc 0 1; norm_num)).trans (by
          rw [Real.dist_eq, abs_le]; constructor <;> linarith [hb.1, hb.2])
  · have h3 : (3 : ℝ) ∈ (L : Set ℝ) := by change (3 : ℝ) ∈ Set.Icc 1 3; norm_num
    have hinf : (2 : ℝ) ≤ infDist (3 : ℝ) (K : Set ℝ) := by
      rw [le_infDist K.nonempty]
      intro a ha
      rw [Real.dist_eq, abs_of_nonneg (by linarith [ha.2])]
      linarith [ha.2]
    rw [hausdorffDist_comm]
    exact hinf.trans (infDist_le_hausdorffDist_of_mem h3
      (BoundedCloseds.hausdorffEDist_ne_top (nonemptyCompactsToBoundedCloseds L)
        (nonemptyCompactsToBoundedCloseds K)))

/-- Non-degenerate downward-directed collective family witness on `BoundedCloseds ℝ`:
scaling `R_t(A, B) := {p ∈ A ×ˢ B | dist p.1 p.2 ≤ t * hausdorffDist A B}` for `t ≥ 2` forms a
downward-directed family of complete symmetric relations. -/
theorem collectiveUpperRelDist_scaled_witness :
    let ℛ : Set (BoundedCloseds ℝ → BoundedCloseds ℝ → Set (ℝ × ℝ)) :=
      Set.range fun lam : Set.Ici (2 : ℝ) ↦
        fun U V : BoundedCloseds ℝ ↦ scaledHausdorffRel ℝ lam.1 U V
    IsDownwardDirectedRelFamily ℛ ∧
      (∀ R ∈ ℛ, ∀ U V : BoundedCloseds ℝ, R V U = SetRel.inv (R U V)) ∧
      (∀ R ∈ ℛ, ∀ U V : BoundedCloseds ℝ, IsCompleteRelation (U : Set ℝ) V (R U V)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨lam₁, rfl⟩ _ ⟨lam₂, rfl⟩
    refine ⟨_, ⟨⟨min lam₁.1 lam₂.1, le_min lam₁.2 lam₂.2⟩, rfl⟩,
      fun (U V : BoundedCloseds ℝ) ⟨a, b⟩ hab ↦ ?_⟩
    simp only [Set.mem_inter_iff, mem_scaledHausdorffRel] at hab ⊢
    refine ⟨⟨hab.1, hab.2.1, hab.2.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _)
      hausdorffDist_nonneg)⟩,
      ⟨hab.1, hab.2.1, hab.2.2.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
        hausdorffDist_nonneg)⟩⟩
  · rintro _ ⟨lam, rfl⟩ (U V : BoundedCloseds ℝ)
    ext ⟨b, a⟩
    simp only [SetRel.mem_inv, mem_scaledHausdorffRel, dist_comm, hausdorffDist_comm, and_left_comm]
  · rintro _ ⟨lam, rfl⟩ (U V : BoundedCloseds ℝ)
    exact isCompleteRelation_scaledHausdorffRel (by linarith [Set.mem_Ici.mp lam.2]) U V

/-- Non-degenerate coherent lower-relational witness on `BoundedCloseds ℝ`:
choosing `S(A, B) := {sInf (A : Set ℝ)} ×ˢ {sInf (B : Set ℝ)}` gives a genuine symmetric,
triangle-inequality-satisfying lower relational pseudometric `d_S(A, B) = |inf A - inf B|`
distinct from `d_H`. -/
theorem lowerRelDist_sInf_witness :
    let S : BoundedCloseds ℝ → BoundedCloseds ℝ → Set (ℝ × ℝ) :=
      fun A B ↦ ({sInf (A : Set ℝ)} : Set ℝ) ×ˢ ({sInf (B : Set ℝ)} : Set ℝ)
    (∀ A B, S A B ⊆ (A : Set ℝ) ×ˢ B) ∧
      (∀ A B, S B A = SetRel.inv (S A B)) ∧
      (∀ A B C, SetRel.cod (S A B) = SetRel.dom (S B C)) ∧
      (∀ A B C, lowerRelDist S A B ≤ lowerRelDist S A C + lowerRelDist S C B) ∧
      (let A : BoundedCloseds ℝ := ⟨Set.Icc 0 1, isClosed_Icc, isBounded_Icc 0 1, ⟨0, by norm_num⟩⟩
       let B : BoundedCloseds ℝ := ⟨Set.Icc 0 2, isClosed_Icc, isBounded_Icc 0 2, ⟨0, by norm_num⟩⟩
       lowerRelDist S A B = 0 ∧ A ≠ B) := by
  intro S
  have hmem : ∀ A : BoundedCloseds ℝ, sInf (A : Set ℝ) ∈ (A : Set ℝ) := fun A ↦
    A.isClosed.csInf_mem A.nonempty A.isBounded.bddBelow
  have hsub : ∀ A B, S A B ⊆ (A : Set ℝ) ×ˢ B := fun A B ⟨a, b⟩ ⟨ha, hb⟩ ↦
    ⟨ha ▸ hmem A, hb ▸ hmem B⟩
  have hinv : ∀ A B, S B A = SetRel.inv (S A B) := fun A B ↦ by
    ext ⟨b, a⟩
    simp [S, SetRel.mem_inv, and_comm]
  have hcoh : ∀ A B C, SetRel.cod (S A B) = SetRel.dom (S B C) := fun A B C ↦ by
    ext x
    simp [S, SetRel.mem_cod, SetRel.mem_dom]
  refine ⟨hsub, hinv, hcoh, lowerRelDist_triangle_of_cod_eq_dom hsub hcoh, ?_⟩
  intro A B
  refine ⟨?_, fun hEq ↦ ?_⟩
  · rw [lowerRelDist_def]
    have hAinf : sInf (A : Set ℝ) = 0 := csInf_Icc (zero_le_one' ℝ)
    have hBinf : sInf (B : Set ℝ) = 0 := csInf_Icc (by norm_num : (0 : ℝ) ≤ 2)
    have hdom : SetRel.dom (S A B) = {0} := by ext x; simp [S, SetRel.mem_dom, hAinf]
    have hcod : SetRel.cod (S A B) = {0} := by ext x; simp [S, SetRel.mem_cod, hBinf]
    rw [hdom, hcod, hausdorffDist_self_zero]
  · have h2 : (2 : ℝ) ∈ (B : Set ℝ) := by change (2 : ℝ) ∈ Set.Icc 0 2; norm_num
    rw [← hEq] at h2
    change (2 : ℝ) ∈ Set.Icc 0 1 at h2
    linarith [h2.2]

end Witnesses

end Papers.arxiv_2503_10815

end

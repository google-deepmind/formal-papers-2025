module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaos Bousias, Stefanos Pertigkiozoglou,
   Kostas Daniilidis, George Pappas, "Symmetries-enhanced Multi-Agent Reinforcement Learning",
   arXiv:2501.01136 (v2), https://arxiv.org/abs/2501.01136. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.VectorFieldPushforward
public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Preliminaries, Multi-Robot Control Problem, and Equivariant Problem Definitions

Foundational definitions and preliminary propositions for Bousias, Pertigkiozoglou, Daniilidis,
and Pappas, *Symmetries-enhanced Multi-Agent Reinforcement Learning* (`arXiv:2501.01136v2`),
covering Section 2 (`files/Preliminaries.tex`) and the core symmetry definitions of Section 3
(`files/DynamicalSystemSymmetries.tex:1-27`) under standard Lean axioms:

1. **Group actions, orbits, equivariance, invariance, and dataset orbit generalization**:
   `IsGroupActionMap`, `actionOrbit`, `IsEquivariant`, `IsInvariant`, and `orbitDataset`, together
   with `eqOn_orbitDataset_of_isEquivariant`.
2. **Smooth vector fields, free and transitive actions, homogeneous manifolds, and Lie group
   torsors**: `SmoothVectorField`, `IsFreeAction`, `IsTransitiveAction`, `IsHomogeneousManifold`,
   `IsLieGroupTorsor`, and the explicit non-isomorphic smooth Lie group torsors `Heisenberg3` and
   `AdditiveVec3` acting on `ℝ × ℝ × ℝ` (`heisenberg3_and_additiveVec3_lieGroupTorsors`).
3. **Multi-robot control systems, proximity graphs, distributed policies, and optimal control**:
   `ControlSystem`, `IsLinearControlSystem`, `IsControlAffineSystem`, `IsRobotTrajectory`,
   `IsMultiRobotTrajectory`, `proximityNeighbors`, `closedNeighborhood`, `proximitySimpleGraph`,
   `trajectoryCost`, `IsDistributedPolicy`, `IsObstacleDistributedPolicy`, and
   `IsOptimalControlPolicy`.
4. **Equivariant multi-robot control problem and invariant neighborhoods**:
   `IsInvariantObjective`, `IsEquivariantDynamics` (bridged to
   `Manifold.vectorFieldPushforwardRep` via `isEquivariantDynamics_iff_vectorFieldPushforwardRep`),
   `IsEquivariantProblem`, and `IsInvariantNeighborhood`.

## Main declarations

* `Papers.arxiv_2501_01136.IsGroupActionMap`, `Papers.arxiv_2501_01136.actionOrbit`,
  `Papers.arxiv_2501_01136.IsEquivariant`, `Papers.arxiv_2501_01136.IsInvariant`,
  `Papers.arxiv_2501_01136.eqOn_orbitDataset_of_isEquivariant`.
* `Papers.arxiv_2501_01136.SmoothVectorField`, `Papers.arxiv_2501_01136.IsFreeAction`,
  `Papers.arxiv_2501_01136.IsTransitiveAction`, `Papers.arxiv_2501_01136.IsHomogeneousManifold`,
  `Papers.arxiv_2501_01136.IsLieGroupTorsor`,
  `Papers.arxiv_2501_01136.IsLieGroupTorsor.orbitDiffeomorph`,
  `Papers.arxiv_2501_01136.heisenberg3_and_additiveVec3_lieGroupTorsors`,
  `Papers.arxiv_2501_01136.EuclideanIsom1D`,
  `Papers.arxiv_2501_01136.contMDiff_euclideanIsom1D_act`.
* `Papers.arxiv_2501_01136.ControlSystem`, `Papers.arxiv_2501_01136.IsLinearControlSystem`,
  `Papers.arxiv_2501_01136.IsControlAffineSystem`, `Papers.arxiv_2501_01136.IsRobotTrajectory`,
  `Papers.arxiv_2501_01136.IsMultiRobotTrajectory`,
  `Papers.arxiv_2501_01136.proximityNeighbors`, `Papers.arxiv_2501_01136.closedNeighborhood`,
  `Papers.arxiv_2501_01136.proximitySimpleGraph`, `Papers.arxiv_2501_01136.trajectoryCost`,
  `Papers.arxiv_2501_01136.IsDistributedPolicy`,
  `Papers.arxiv_2501_01136.IsObstacleDistributedPolicy`,
  `Papers.arxiv_2501_01136.IsOptimalControlPolicy`.
* `Papers.arxiv_2501_01136.IsInvariantObjective`,
  `Papers.arxiv_2501_01136.IsEquivariantDynamics`,
  `Papers.arxiv_2501_01136.isEquivariantDynamics_iff_vectorFieldPushforwardRep`,
  `Papers.arxiv_2501_01136.IsEquivariantProblem`,
  `Papers.arxiv_2501_01136.IsInvariantNeighborhood`.

## Source correspondence

Corresponds to `arXiv:2501.01136v2`:
* `files/Preliminaries.tex:5-21` (`\label{definitioin:group_action}` and equivariance):
  `IsGroupActionMap`, `actionOrbit`, `IsEquivariant`, `IsInvariant`.
* `files/Preliminaries.tex:45-50`: `SmoothVectorField`, `IsFreeAction`, `IsTransitiveAction`,
  `IsHomogeneousManifold`, `IsLieGroupTorsor`, `Heisenberg3`, `AdditiveVec3`,
  `heisenberg3_and_additiveVec3_lieGroupTorsors`, `EuclideanIsom1D`.
* `files/Preliminaries.tex:60-79`:
  `ControlSystem`, `IsLinearControlSystem`, `IsControlAffineSystem`, `IsRobotTrajectory`,
  `IsMultiRobotTrajectory`, `proximityNeighbors`, `closedNeighborhood`, `proximitySimpleGraph`,
  `trajectoryCost`, `IsDistributedPolicy`, `IsObstacleDistributedPolicy`,
  `IsOptimalControlPolicy`.
* `files/DynamicalSystemSymmetries.tex:4-27`: `IsInvariantObjective`,
  `IsEquivariantDynamics`, `isEquivariantDynamics_iff_vectorFieldPushforwardRep`,
  `IsEquivariantProblem`, `IsInvariantNeighborhood`, `orbitDataset`,
  `eqOn_orbitDataset_of_isEquivariant`.

## Formalization notes

* In `files/Preliminaries.tex:4`, the prose review of group axioms writes the typographical slip
  `$e \cdot g = g \cdot e = e$` instead of `$e \cdot g = g \cdot e = g$`, and in
  `files/Preliminaries.tex:17` the prose signature writes `$\psi_g : X \to X$` before immediately
  evaluating `$\psi_g[f(x)]$` on `$f : X \to Y$` in line 19; the canonical `Group` and
  codomain-action signatures are used throughout.
-/

public section

namespace Papers.arxiv_2501_01136

open Function Manifold MeasureTheory Set Topology
open scoped ContDiff Manifold Topology

/-! ### 1. Group Actions, Orbits, Equivariance, Invariance, and Dataset Generalization -/

/-- Explicit group-action axioms `(∀ x, φ 1 x = x) ∧ ∀ g h x, φ g (φ h x) = φ (g * h) x` for a
family of transformations `φ : G → X → X`. -/
def IsGroupActionMap {G X : Type*} [Group G] (φ : G → X → X) : Prop :=
  (∀ x, φ 1 x = x) ∧ ∀ g h x, φ g (φ h x) = φ (g * h) x

theorem isGroupActionMap_def {G X : Type*} [Group G] (φ : G → X → X) :
    IsGroupActionMap φ = ((∀ x, φ 1 x = x) ∧ ∀ g h x, φ g (φ h x) = φ (g * h) x) := by rfl

@[simp]
theorem isGroupActionMap_iff {G X : Type*} [Group G] (φ : G → X → X) :
    IsGroupActionMap φ ↔ (∀ x, φ 1 x = x) ∧ ∀ g h x, φ g (φ h x) = φ (g * h) x := by rfl

/-- Any `MulAction G X` satisfies `IsGroupActionMap`. -/
theorem isGroupActionMap_smul (G X : Type*) [Group G] [MulAction G X] :
    IsGroupActionMap (fun (g : G) (x : X) ↦ g • x) :=
  ⟨one_smul G, fun g h x ↦ (mul_smul g h x).symm⟩

/-- Package an `IsGroupActionMap` witness into a `MulAction G X` structure. -/
@[instance_reducible]
def IsGroupActionMap.toMulAction {G X : Type*} [Group G] {φ : G → X → X}
    (hφ : IsGroupActionMap φ) : MulAction G X where
  smul := φ
  one_smul := hφ.1
  mul_smul g h x := (hφ.2 g h x).symm

@[simp]
theorem IsGroupActionMap.toMulAction_smul {G X : Type*} [Group G] {φ : G → X → X}
    (hφ : IsGroupActionMap φ) (g : G) (x : X) :
    @SMul.smul G X hφ.toMulAction.toSMul g x = φ g x := by rfl

/-- The orbit `{g • x | g : G}` of `x : X` under a `G`-action. -/
def actionOrbit (G : Type*) [Group G] {X : Type*} [MulAction G X] (x : X) : Set X :=
  MulAction.orbit G x

theorem actionOrbit_eq_orbit (G : Type*) [Group G] {X : Type*} [MulAction G X] (x : X) :
    actionOrbit G x = MulAction.orbit G x := by rfl

@[simp]
theorem mem_actionOrbit_iff (G : Type*) [Group G] {X : Type*} [MulAction G X] {x y : X} :
    y ∈ actionOrbit G x ↔ ∃ g : G, g • x = y := by
  simp [actionOrbit_eq_orbit, MulAction.mem_orbit_iff]

theorem self_mem_actionOrbit (G : Type*) [Group G] {X : Type*} [MulAction G X] (x : X) :
    x ∈ actionOrbit G x :=
  ⟨1, one_smul G x⟩

/-- A map `f : X → Y` between spaces with `G`-actions is `G`-equivariant if
`f (g • x) = g • f x` for all `g : G` and `x : X`. -/
def IsEquivariant (G : Type*) {X Y : Type*} [SMul G X] [SMul G Y] (f : X → Y) : Prop :=
  ∀ (g : G) (x : X), f (g • x) = g • f x

theorem isEquivariant_def (G : Type*) {X Y : Type*} [SMul G X] [SMul G Y] (f : X → Y) :
    IsEquivariant G f = ∀ (g : G) (x : X), f (g • x) = g • f x := by rfl

@[simp]
theorem isEquivariant_iff (G : Type*) {X Y : Type*} [SMul G X] [SMul G Y] (f : X → Y) :
    IsEquivariant G f ↔ ∀ (g : G) (x : X), f (g • x) = g • f x := by rfl

theorem IsEquivariant.apply {G X Y : Type*} [SMul G X] [SMul G Y] {f : X → Y}
    (hf : IsEquivariant G f) (g : G) (x : X) : f (g • x) = g • f x :=
  hf g x

theorem isEquivariant_id (G X : Type*) [SMul G X] : IsEquivariant G (id : X → X) :=
  fun _ _ ↦ rfl

theorem IsEquivariant.comp {G X Y Z : Type*} [SMul G X] [SMul G Y] [SMul G Z]
    {g : Y → Z} {f : X → Y} (hg : IsEquivariant G g) (hf : IsEquivariant G f) :
    IsEquivariant G (g ∘ f) :=
  fun a x ↦ by simp [Function.comp_apply, hf.apply, hg.apply]

/-- Bundle an `IsEquivariant` map into a `MulActionHom` (`X →[G] Y`). -/
def IsEquivariant.toMulActionHom {G X Y : Type*} [SMul G X] [SMul G Y] {f : X → Y}
    (hf : IsEquivariant G f) : X →[G] Y where
  toFun := f
  map_smul' := hf

@[simp]
theorem IsEquivariant.coe_toMulActionHom {G X Y : Type*} [SMul G X] [SMul G Y] {f : X → Y}
    (hf : IsEquivariant G f) : ⇑hf.toMulActionHom = f := by rfl

theorem isEquivariant_mulActionHom (G : Type*) {X Y : Type*} [SMul G X] [SMul G Y]
    (φ : X →[G] Y) : IsEquivariant G φ :=
  φ.map_smul'

/-- Equivariant maps carry `G`-orbits in `X` onto `G`-orbits in `Y`. -/
theorem IsEquivariant.image_actionOrbit {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    {f : X → Y} (hf : IsEquivariant G f) (x : X) :
    f '' actionOrbit G x = actionOrbit G (f x) := by
  ext y
  simp only [mem_image, mem_actionOrbit_iff]
  constructor
  · rintro ⟨z, ⟨g, rfl⟩, rfl⟩
    exact ⟨g, (hf.apply g x).symm⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g • x, ⟨g, rfl⟩, hf.apply g x⟩

/-- A map `f : X → Y` is `G`-invariant if `f (g • x) = f x` for all `g : G` and `x : X`. -/
def IsInvariant (G : Type*) {X Y : Type*} [SMul G X] (f : X → Y) : Prop :=
  ∀ (g : G) (x : X), f (g • x) = f x

theorem isInvariant_def (G : Type*) {X Y : Type*} [SMul G X] (f : X → Y) :
    IsInvariant G f = ∀ (g : G) (x : X), f (g • x) = f x := by rfl

@[simp]
theorem isInvariant_iff (G : Type*) {X Y : Type*} [SMul G X] (f : X → Y) :
    IsInvariant G f ↔ ∀ (g : G) (x : X), f (g • x) = f x := by rfl

theorem IsInvariant.apply {G X Y : Type*} [SMul G X] {f : X → Y}
    (hf : IsInvariant G f) (g : G) (x : X) : f (g • x) = f x :=
  hf g x

theorem IsInvariant.comp_equivariant {G X Y Z : Type*} [SMul G X] [SMul G Y]
    {h : Y → Z} {f : X → Y} (hh : IsInvariant G h) (hf : IsEquivariant G f) :
    IsInvariant G (h ∘ f) :=
  fun g x ↦ by simp [Function.comp_apply, hf.apply, hh.apply]

/-- Orbit-expanded dataset `D̂ = ⋃ g : G, (g • ·) '' D`. -/
def orbitDataset (G : Type*) {X : Type*} [SMul G X] (D : Set X) : Set X :=
  ⋃ g : G, (g • ·) '' D

theorem orbitDataset_def (G : Type*) {X : Type*} [SMul G X] (D : Set X) :
    orbitDataset G D = ⋃ g : G, (g • ·) '' D := by rfl

@[simp]
theorem mem_orbitDataset_iff (G : Type*) {X : Type*} [SMul G X] {D : Set X} {y : X} :
    y ∈ orbitDataset G D ↔ ∃ g : G, ∃ x ∈ D, g • x = y := by
  simp [orbitDataset_def]

theorem subset_orbitDataset (G : Type*) {X : Type*} [Monoid G] [MulAction G X] (D : Set X) :
    D ⊆ orbitDataset G D :=
  fun x hx ↦ (mem_orbitDataset_iff G).mpr ⟨1, x, hx, one_smul G x⟩

/-- Two `G`-equivariant policies agreeing on a training dataset `D` agree on the entire
`G`-orbit-expanded dataset `orbitDataset G D = ⋃ g : G, (g • ·) '' D`. -/
theorem eqOn_orbitDataset_of_isEquivariant {G X Y : Type*} [SMul G X] [SMul G Y]
    {π₁ π₂ : X → Y} (hπ₁ : IsEquivariant G π₁) (hπ₂ : IsEquivariant G π₂)
    {D : Set X} (hD : Set.EqOn π₁ π₂ D) :
    Set.EqOn π₁ π₂ (orbitDataset G D) := by
  intro y hy
  rcases (mem_orbitDataset_iff G).mp hy with ⟨g, x, hx, rfl⟩
  rw [hπ₁.apply, hπ₂.apply, hD hx]

/-! ### 2. Smooth Vector Fields, Free & Transitive Actions, and Multiple Lie Group Torsors -/

/-- Space `𝔛(M)` of bundled `C^∞` vector fields on a smooth manifold `M` modeled on `I`. -/
abbrev SmoothVectorField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :=
  Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

/-- An action of `G` on `M` is free if `g • x = x ↔ g = 1` for all `x : M` and `g : G`. -/
def IsFreeAction (G M : Type*) [One G] [SMul G M] : Prop :=
  ∀ (x : M) (g : G), g • x = x ↔ g = 1

theorem isFreeAction_def (G M : Type*) [One G] [SMul G M] :
    IsFreeAction G M = ∀ (x : M) (g : G), g • x = x ↔ g = 1 := by rfl

@[simp]
theorem isFreeAction_iff (G M : Type*) [One G] [SMul G M] :
    IsFreeAction G M ↔ ∀ (x : M) (g : G), g • x = x ↔ g = 1 := by rfl

theorem IsFreeAction.smul_eq_self_iff {G M : Type*} [One G] [SMul G M]
    (h : IsFreeAction G M) (x : M) (g : G) : g • x = x ↔ g = 1 :=
  h x g

theorem IsFreeAction.smul_right_injective {G M : Type*} [Group G] [MulAction G M]
    (h : IsFreeAction G M) (x : M) : Function.Injective (fun g : G ↦ g • x) := by
  intro g₁ g₂ h12
  dsimp only at h12
  have hfix : (g₂⁻¹ * g₁) • x = x := by
    rw [mul_smul, h12, inv_smul_smul]
  exact (inv_mul_eq_one.mp ((h.smul_eq_self_iff x (g₂⁻¹ * g₁)).mp hfix)).symm

theorem IsFreeAction.faithfulSMul {G M : Type*} [Group G] [MulAction G M] [Nonempty M]
    (h : IsFreeAction G M) : FaithfulSMul G M := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  exact ⟨fun hg ↦ h.smul_right_injective x₀ (hg x₀)⟩

theorem isFreeAction_self (G : Type*) [Group G] : IsFreeAction G G :=
  fun _ _ ↦ by simp

/-- An action of `G` on `M` is transitive if `∀ x y : M, ∃ g : G, g • x = y`. -/
def IsTransitiveAction (G M : Type*) [SMul G M] : Prop :=
  ∀ x y : M, ∃ g : G, g • x = y

theorem isTransitiveAction_def (G M : Type*) [SMul G M] :
    IsTransitiveAction G M = ∀ x y : M, ∃ g : G, g • x = y := by rfl

@[simp]
theorem isTransitiveAction_iff (G M : Type*) [SMul G M] :
    IsTransitiveAction G M ↔ ∀ x y : M, ∃ g : G, g • x = y := by rfl

theorem isTransitiveAction_iff_isPretransitive (G M : Type*) [SMul G M] :
    IsTransitiveAction G M ↔ MulAction.IsPretransitive G M :=
  ⟨fun h ↦ ⟨h⟩, fun h ↦ h.exists_smul_eq⟩

/-- Transitivity implies that every orbit projection `g ↦ g • x` is surjective. -/
theorem IsTransitiveAction.surjective_orbitMap {G M : Type*} [SMul G M]
    (h : IsTransitiveAction G M) (x : M) : Function.Surjective (fun g : G ↦ g • x) :=
  h x

theorem isTransitiveAction_self (G : Type*) [Group G] : IsTransitiveAction G G :=
  fun x y ↦ ⟨y * x⁻¹, inv_mul_cancel_right y x⟩

/-- `M` is a smooth `G`-homogeneous manifold if the Lie group `G` acts smoothly and transitively on
the smooth manifold `M`. -/
def IsHomogeneousManifold
    {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
    {H_G : Type*} [TopologicalSpace H_G] (I_G : ModelWithCorners ℝ E_G H_G)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G M : Type*) [Group G] [TopologicalSpace G] [ChartedSpace H_G G]
    [TopologicalSpace M] [ChartedSpace H M] [MulAction G M] : Prop :=
  ContMDiffSMul I_G I ∞ G M ∧ IsTransitiveAction G M ∧
    LieGroup I_G ∞ G ∧ IsManifold I ∞ M

@[simp]
theorem isHomogeneousManifold_iff
    {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
    {H_G : Type*} [TopologicalSpace H_G] (I_G : ModelWithCorners ℝ E_G H_G)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G M : Type*) [Group G] [TopologicalSpace G] [ChartedSpace H_G G]
    [TopologicalSpace M] [ChartedSpace H M] [MulAction G M] :
    IsHomogeneousManifold I_G I G M ↔
      ContMDiffSMul I_G I ∞ G M ∧ IsTransitiveAction G M ∧
        LieGroup I_G ∞ G ∧ IsManifold I ∞ M := by
  rfl

/-- `M` is a smooth `G`-torsor if the Lie group `G` acts jointly smoothly, freely, and transitively
on the smooth manifold `M` with smooth orbit diffeomorphisms `G ≃ₘ⟮I_G, I⟯ M`. -/
def IsLieGroupTorsor
    {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
    {H_G : Type*} [TopologicalSpace H_G] (I_G : ModelWithCorners ℝ E_G H_G)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G M : Type*) [Group G] [TopologicalSpace G] [ChartedSpace H_G G]
    [TopologicalSpace M] [ChartedSpace H M] [MulAction G M] : Prop :=
  ContMDiffSMul I_G I ∞ G M ∧ IsFreeAction G M ∧ IsTransitiveAction G M ∧
    (∀ x : M, ∃ φ : G ≃ₘ⟮I_G, I⟯ M, ∀ g : G, φ g = g • x) ∧
    LieGroup I_G ∞ G ∧ IsManifold I ∞ M

@[simp]
theorem isLieGroupTorsor_iff
    {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
    {H_G : Type*} [TopologicalSpace H_G] (I_G : ModelWithCorners ℝ E_G H_G)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (G M : Type*) [Group G] [TopologicalSpace G] [ChartedSpace H_G G]
    [TopologicalSpace M] [ChartedSpace H M] [MulAction G M] :
    IsLieGroupTorsor I_G I G M ↔
      ContMDiffSMul I_G I ∞ G M ∧ IsFreeAction G M ∧ IsTransitiveAction G M ∧
        (∀ x : M, ∃ φ : G ≃ₘ⟮I_G, I⟯ M, ∀ g : G, φ g = g • x) ∧
        LieGroup I_G ∞ G ∧ IsManifold I ∞ M := by
  rfl

theorem IsLieGroupTorsor.isHomogeneousManifold
    {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
    {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G M : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H_G G]
    [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
    (h : IsLieGroupTorsor I_G I G M) : IsHomogeneousManifold I_G I G M :=
  ⟨h.1, h.2.2.1, h.2.2.2.2⟩

theorem IsLieGroupTorsor.bijective_orbitMap
    {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
    {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G M : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H_G G]
    [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
    (h : IsLieGroupTorsor I_G I G M) (x : M) : Function.Bijective (fun g : G ↦ g • x) :=
  ⟨h.2.1.smul_right_injective x, h.2.2.1.surjective_orbitMap x⟩

/-- Smooth orbit diffeomorphism `G ≃ₘ⟮I_G, I⟯ M` induced by `g ↦ g • x` on a `G`-torsor `M`. -/
noncomputable def IsLieGroupTorsor.orbitDiffeomorph
    {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
    {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G M : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H_G G]
    [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
    (h : IsLieGroupTorsor I_G I G M) (x : M) : G ≃ₘ⟮I_G, I⟯ M :=
  (h.2.2.2.1 x).choose

@[simp]
theorem IsLieGroupTorsor.orbitDiffeomorph_apply
    {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
    {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G M : Type*} [Group G] [TopologicalSpace G] [ChartedSpace H_G G]
    [TopologicalSpace M] [ChartedSpace H M] [MulAction G M]
    (h : IsLieGroupTorsor I_G I G M) (x : M) (g : G) :
    h.orbitDiffeomorph x g = g • x :=
  (h.2.2.2.1 x).choose_spec g

/-- Every smooth Lie group acts as a smooth Lie group torsor on its underlying manifold by left
multiplication. -/
theorem isLieGroupTorsor_self
    {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G]
    {H_G : Type*} [TopologicalSpace H_G] (I_G : ModelWithCorners ℝ E_G H_G)
    (G : Type*) [Group G] [TopologicalSpace G] [ChartedSpace H_G G] [LieGroup I_G ∞ G] :
    IsLieGroupTorsor I_G I_G G G := by
  refine ⟨inferInstance, isFreeAction_self G, isTransitiveAction_self G, fun x ↦ ?_,
    inferInstance, inferInstance⟩
  exact ⟨{
    toEquiv := ⟨fun g ↦ g * x, fun y ↦ y * x⁻¹, fun g ↦ mul_inv_cancel_right g x,
      fun y ↦ inv_mul_cancel_right y x⟩
    contMDiff_toFun := contMDiff_mul_right
    contMDiff_invFun := contMDiff_mul_right }, fun _ ↦ rfl⟩

/-- The 3-dimensional real Heisenberg Lie group on `ℝ × ℝ × ℝ` with multiplication
`(a₁, b₁, c₁) * (a₂, b₂, c₂) = (a₁ + a₂, b₁ + b₂, c₁ + c₂ + a₁ * b₂)`. -/
@[ext]
structure Heisenberg3 where
  /-- Underlying coordinate triple `(a, b, c) ∈ ℝ × ℝ × ℝ`. -/
  toTuple : ℝ × ℝ × ℝ

/-- Homeomorphic coordinate equivalence `Heisenberg3 ≃ ℝ × ℝ × ℝ`. -/
def Heisenberg3.equivTuple : Heisenberg3 ≃ (ℝ × ℝ × ℝ) where
  toFun := Heisenberg3.toTuple
  invFun p := ⟨p⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instMulHeisenberg3 : Mul Heisenberg3 where
  mul g h := ⟨(g.toTuple.1 + h.toTuple.1, g.toTuple.2.1 + h.toTuple.2.1,
    g.toTuple.2.2 + h.toTuple.2.2 + g.toTuple.1 * h.toTuple.2.1)⟩

instance instOneHeisenberg3 : One Heisenberg3 where
  one := ⟨(0, 0, 0)⟩

instance instInvHeisenberg3 : Inv Heisenberg3 where
  inv g := ⟨(-g.toTuple.1, -g.toTuple.2.1, -g.toTuple.2.2 + g.toTuple.1 * g.toTuple.2.1)⟩

@[simp]
private lemma heisenberg3_toTuple_mul (g h : Heisenberg3) :
    (g * h).toTuple = (g.toTuple.1 + h.toTuple.1, g.toTuple.2.1 + h.toTuple.2.1,
      g.toTuple.2.2 + h.toTuple.2.2 + g.toTuple.1 * h.toTuple.2.1) := rfl

@[simp]
private lemma heisenberg3_toTuple_one : (1 : Heisenberg3).toTuple = (0, 0, 0) := rfl

@[simp]
private lemma heisenberg3_toTuple_inv (g : Heisenberg3) :
    g⁻¹.toTuple = (-g.toTuple.1, -g.toTuple.2.1, -g.toTuple.2.2 + g.toTuple.1 * g.toTuple.2.1) :=
  rfl

instance instGroupHeisenberg3 : Group Heisenberg3 where
  mul_assoc g h k := by apply Heisenberg3.ext; ext <;> simp <;> ring
  one_mul g := by apply Heisenberg3.ext; ext <;> simp
  mul_one g := by apply Heisenberg3.ext; ext <;> simp
  inv_mul_cancel g := by apply Heisenberg3.ext; ext <;> simp

instance instTopologicalSpaceHeisenberg3 : TopologicalSpace Heisenberg3 :=
  TopologicalSpace.induced Heisenberg3.toTuple inferInstance

/-- Global chart homeomorphism `Heisenberg3 ≃ₜ ℝ × ℝ × ℝ`. -/
def Heisenberg3.homeomorphTuple : Heisenberg3 ≃ₜ (ℝ × ℝ × ℝ) :=
  { Heisenberg3.equivTuple with
    continuous_toFun := continuous_induced_dom
    continuous_invFun := continuous_induced_rng.mpr continuous_id }

@[simp]
private lemma heisenberg3_coe_homeomorphTuple :
    ⇑Heisenberg3.homeomorphTuple = Heisenberg3.toTuple := rfl

noncomputable instance instChartedSpaceHeisenberg3 : ChartedSpace (ℝ × ℝ × ℝ) Heisenberg3 :=
  Heisenberg3.homeomorphTuple.isOpenEmbedding.singletonChartedSpace

instance instIsManifoldHeisenberg3 : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Heisenberg3 :=
  Heisenberg3.homeomorphTuple.isOpenEmbedding.isManifold_singleton

private lemma contMDiff_heisenberg3_toTuple :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Heisenberg3.toTuple :=
  contMDiff_isOpenEmbedding Heisenberg3.homeomorphTuple.isOpenEmbedding

private lemma contDiff_heisenberg3_mulTuple :
    ContDiff ℝ ∞ (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
      (q.1.1 + q.2.1, q.1.2.1 + q.2.2.1, q.1.2.2 + q.2.2.2 + q.1.1 * q.2.2.1)) :=
  (contDiff_fst.fst.add contDiff_snd.fst).prodMk
    ((contDiff_fst.snd.fst.add contDiff_snd.snd.fst).prodMk
      ((contDiff_fst.snd.snd.add contDiff_snd.snd.snd).add
        (contDiff_fst.fst.mul contDiff_snd.snd.fst)))

instance instLieGroupHeisenberg3 : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Heisenberg3 where
  contMDiff_mul := by
    apply ContMDiff.of_comp_isOpenEmbedding Heisenberg3.homeomorphTuple.isOpenEmbedding
    have heq : (⇑Heisenberg3.homeomorphTuple ∘ fun p : Heisenberg3 × Heisenberg3 ↦ p.1 * p.2) =
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
          (q.1.1 + q.2.1, q.1.2.1 + q.2.2.1, q.1.2.2 + q.2.2.2 + q.1.1 * q.2.2.1)) ∘
        fun p : Heisenberg3 × Heisenberg3 ↦ (p.1.toTuple, p.2.toTuple) := by
      funext p; simp
    rw [heq]
    exact contDiff_heisenberg3_mulTuple.contMDiff.comp
      ((contMDiff_heisenberg3_toTuple.comp contMDiff_fst).prodMk_space
        (contMDiff_heisenberg3_toTuple.comp contMDiff_snd))
  contMDiff_inv := by
    have hinv : ContDiff ℝ ∞ (fun p : ℝ × ℝ × ℝ ↦ (-p.1, -p.2.1, -p.2.2 + p.1 * p.2.1)) :=
      contDiff_fst.neg.prodMk
        (contDiff_snd.fst.neg.prodMk (contDiff_snd.snd.neg.add (contDiff_fst.mul contDiff_snd.fst)))
    apply ContMDiff.of_comp_isOpenEmbedding Heisenberg3.homeomorphTuple.isOpenEmbedding
    have heq : (⇑Heisenberg3.homeomorphTuple ∘ fun g : Heisenberg3 ↦ g⁻¹) =
        (fun p : ℝ × ℝ × ℝ ↦ (-p.1, -p.2.1, -p.2.2 + p.1 * p.2.1)) ∘ Heisenberg3.toTuple := by
      funext g; simp
    rw [heq]
    exact hinv.contMDiff.comp contMDiff_heisenberg3_toTuple

instance instSMulHeisenberg3 : SMul Heisenberg3 (ℝ × ℝ × ℝ) where
  smul g p := (g.toTuple.1 + p.1, g.toTuple.2.1 + p.2.1,
    g.toTuple.2.2 + p.2.2 + g.toTuple.1 * p.2.1)

@[simp]
private lemma heisenberg3_smul_def (g : Heisenberg3) (p : ℝ × ℝ × ℝ) :
    g • p = (g.toTuple.1 + p.1, g.toTuple.2.1 + p.2.1,
      g.toTuple.2.2 + p.2.2 + g.toTuple.1 * p.2.1) := rfl

instance instMulActionHeisenberg3 : MulAction Heisenberg3 (ℝ × ℝ × ℝ) where
  one_smul p := by ext <;> simp
  mul_smul g h p := by ext <;> simp <;> ring

instance instContMDiffSMulHeisenberg3 :
    ContMDiffSMul 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ Heisenberg3 (ℝ × ℝ × ℝ) where
  contMDiff_smul := by
    have heq : (fun q : Heisenberg3 × (ℝ × ℝ × ℝ) ↦ q.1 • q.2) =
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) ↦
          (q.1.1 + q.2.1, q.1.2.1 + q.2.2.1, q.1.2.2 + q.2.2.2 + q.1.1 * q.2.2.1)) ∘
        fun q : Heisenberg3 × (ℝ × ℝ × ℝ) ↦ (q.1.toTuple, q.2) := by
      funext q; simp
    rw [heq]
    exact contDiff_heisenberg3_mulTuple.contMDiff.comp
      ((contMDiff_heisenberg3_toTuple.comp contMDiff_fst).prodMk_space contMDiff_snd)

/-- The 3-dimensional abelian translation Lie group on `ℝ × ℝ × ℝ`. -/
@[ext]
structure AdditiveVec3 where
  /-- Underlying coordinate triple `(a, b, c) ∈ ℝ × ℝ × ℝ`. -/
  toTuple : ℝ × ℝ × ℝ

/-- Coordinate equivalence `AdditiveVec3 ≃ ℝ × ℝ × ℝ`. -/
def AdditiveVec3.equivTuple : AdditiveVec3 ≃ (ℝ × ℝ × ℝ) where
  toFun := AdditiveVec3.toTuple
  invFun p := ⟨p⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instMulAdditiveVec3 : Mul AdditiveVec3 where
  mul g h := ⟨g.toTuple + h.toTuple⟩

instance instOneAdditiveVec3 : One AdditiveVec3 where
  one := ⟨0⟩

instance instInvAdditiveVec3 : Inv AdditiveVec3 where
  inv g := ⟨-g.toTuple⟩

@[simp]
private lemma additiveVec3_toTuple_mul (g h : AdditiveVec3) :
    (g * h).toTuple = g.toTuple + h.toTuple := rfl

@[simp]
private lemma additiveVec3_toTuple_one : (1 : AdditiveVec3).toTuple = 0 := rfl

@[simp]
private lemma additiveVec3_toTuple_inv (g : AdditiveVec3) : g⁻¹.toTuple = -g.toTuple := rfl

instance instCommGroupAdditiveVec3 : CommGroup AdditiveVec3 where
  mul_assoc g h k := AdditiveVec3.ext (by simp [add_assoc])
  one_mul g := AdditiveVec3.ext (by simp)
  mul_one g := AdditiveVec3.ext (by simp)
  inv_mul_cancel g := AdditiveVec3.ext (by simp)
  mul_comm g h := AdditiveVec3.ext (by simp [add_comm])

instance instTopologicalSpaceAdditiveVec3 : TopologicalSpace AdditiveVec3 :=
  TopologicalSpace.induced AdditiveVec3.toTuple inferInstance

/-- Global chart homeomorphism `AdditiveVec3 ≃ₜ ℝ × ℝ × ℝ`. -/
def AdditiveVec3.homeomorphTuple : AdditiveVec3 ≃ₜ (ℝ × ℝ × ℝ) :=
  { AdditiveVec3.equivTuple with
    continuous_toFun := continuous_induced_dom
    continuous_invFun := continuous_induced_rng.mpr continuous_id }

@[simp]
private lemma additiveVec3_coe_homeomorphTuple :
    ⇑AdditiveVec3.homeomorphTuple = AdditiveVec3.toTuple := rfl

noncomputable instance instChartedSpaceAdditiveVec3 : ChartedSpace (ℝ × ℝ × ℝ) AdditiveVec3 :=
  AdditiveVec3.homeomorphTuple.isOpenEmbedding.singletonChartedSpace

instance instIsManifoldAdditiveVec3 : IsManifold 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ AdditiveVec3 :=
  AdditiveVec3.homeomorphTuple.isOpenEmbedding.isManifold_singleton

private lemma contMDiff_additiveVec3_toTuple :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ AdditiveVec3.toTuple :=
  contMDiff_isOpenEmbedding AdditiveVec3.homeomorphTuple.isOpenEmbedding

instance instLieGroupAdditiveVec3 : LieGroup 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ AdditiveVec3 where
  contMDiff_mul := by
    apply ContMDiff.of_comp_isOpenEmbedding AdditiveVec3.homeomorphTuple.isOpenEmbedding
    have heq : (⇑AdditiveVec3.homeomorphTuple ∘ fun p : AdditiveVec3 × AdditiveVec3 ↦ p.1 * p.2) =
        fun p : AdditiveVec3 × AdditiveVec3 ↦ p.1.toTuple + p.2.toTuple := by
      funext p; simp
    rw [heq]
    exact (contMDiff_additiveVec3_toTuple.comp contMDiff_fst).add
      (contMDiff_additiveVec3_toTuple.comp contMDiff_snd)
  contMDiff_inv := by
    apply ContMDiff.of_comp_isOpenEmbedding AdditiveVec3.homeomorphTuple.isOpenEmbedding
    have heq : (⇑AdditiveVec3.homeomorphTuple ∘ fun g : AdditiveVec3 ↦ g⁻¹) =
        fun g : AdditiveVec3 ↦ -g.toTuple := by
      funext g; simp
    rw [heq]
    exact contMDiff_additiveVec3_toTuple.neg

instance instSMulAdditiveVec3 : SMul AdditiveVec3 (ℝ × ℝ × ℝ) where
  smul g p := g.toTuple + p

@[simp]
private lemma additiveVec3_smul_def (g : AdditiveVec3) (p : ℝ × ℝ × ℝ) :
    g • p = g.toTuple + p := rfl

instance instMulActionAdditiveVec3 : MulAction AdditiveVec3 (ℝ × ℝ × ℝ) where
  one_smul p := by simp
  mul_smul g h p := by simp [add_assoc]

instance instContMDiffSMulAdditiveVec3 :
    ContMDiffSMul 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ AdditiveVec3 (ℝ × ℝ × ℝ) where
  contMDiff_smul := by
    have heq : (fun q : AdditiveVec3 × (ℝ × ℝ × ℝ) ↦ q.1 • q.2) =
        fun q : AdditiveVec3 × (ℝ × ℝ × ℝ) ↦ q.1.toTuple + q.2 := by
      funext q; simp
    rw [heq]
    exact (contMDiff_additiveVec3_toTuple.comp contMDiff_fst).add contMDiff_snd

/-- Both the non-abelian Heisenberg Lie group `Heisenberg3` and the abelian translation Lie group
`AdditiveVec3` act as smooth Lie group torsors on the same manifold `ℝ × ℝ × ℝ`, while admitting
no group isomorphism `Heisenberg3 ≃* AdditiveVec3`. -/
theorem heisenberg3_and_additiveVec3_lieGroupTorsors :
    IsLieGroupTorsor 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) Heisenberg3 (ℝ × ℝ × ℝ) ∧
    IsLieGroupTorsor 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) AdditiveVec3 (ℝ × ℝ × ℝ) ∧
    IsEmpty (Heisenberg3 ≃* AdditiveVec3) := by
  refine ⟨⟨inferInstance, ?_, ?_, ?_, inferInstance, inferInstance⟩,
    ⟨inferInstance, ?_, ?_, ?_, inferInstance, inferInstance⟩, ⟨fun φ ↦ ?_⟩⟩
  · intro p g
    constructor
    · intro h
      have h1 : g.toTuple.1 + p.1 = p.1 := by simpa using congrArg Prod.fst h
      have h2 : g.toTuple.2.1 + p.2.1 = p.2.1 := by simpa using congrArg (Prod.fst ∘ Prod.snd) h
      have h3 : g.toTuple.2.2 + p.2.2 + g.toTuple.1 * p.2.1 = p.2.2 := by
        simpa using congrArg (Prod.snd ∘ Prod.snd) h
      have hg1 : g.toTuple.1 = 0 := by linarith
      have hg2 : g.toTuple.2.1 = 0 := by linarith
      have hg3 : g.toTuple.2.2 = 0 := by
        linarith [show g.toTuple.1 * p.2.1 = 0 by rw [hg1, zero_mul]]
      apply Heisenberg3.ext; ext <;> simp [hg1, hg2, hg3]
    · rintro rfl
      exact one_smul Heisenberg3 p
  · intro p q
    refine ⟨⟨(q.1 - p.1, q.2.1 - p.2.1, q.2.2 - p.2.2 - (q.1 - p.1) * p.2.1)⟩, ?_⟩
    apply Prod.ext
    · simp
    · apply Prod.ext
      · simp
      · simp; ring
  · intro p
    refine ⟨{
      toFun := fun g : Heisenberg3 ↦ g • p
      invFun := fun q : ℝ × ℝ × ℝ ↦
        ⟨(q.1 - p.1, q.2.1 - p.2.1, q.2.2 - p.2.2 - (q.1 - p.1) * p.2.1)⟩
      left_inv := fun g ↦ by apply Heisenberg3.ext; ext <;> simp; ring
      right_inv := fun q ↦ by
        apply Prod.ext
        · simp
        · apply Prod.ext
          · simp
          · simp; ring
      contMDiff_toFun := contMDiff_id.smul contMDiff_const
      contMDiff_invFun := by
        apply ContMDiff.of_comp_isOpenEmbedding Heisenberg3.homeomorphTuple.isOpenEmbedding
        have hinv : ContDiff ℝ ∞ (fun q : ℝ × ℝ × ℝ ↦
            (q.1 - p.1, q.2.1 - p.2.1, q.2.2 - p.2.2 - (q.1 - p.1) * p.2.1)) :=
          (contDiff_fst.sub contDiff_const).prodMk
            ((contDiff_snd.fst.sub contDiff_const).prodMk
              ((contDiff_snd.snd.sub contDiff_const).sub
                ((contDiff_fst.sub contDiff_const).mul contDiff_const)))
        exact hinv.contMDiff }, fun _ ↦ rfl⟩
  · intro p g
    constructor
    · intro h
      have h0 : g.toTuple = 0 := by simpa using h
      exact AdditiveVec3.ext (by simp [h0])
    · rintro rfl
      exact one_smul AdditiveVec3 p
  · intro p q
    exact ⟨⟨q - p⟩, by simp⟩
  · intro p
    refine ⟨{
      toFun := fun g : AdditiveVec3 ↦ g • p
      invFun := fun q : ℝ × ℝ × ℝ ↦ ⟨q - p⟩
      left_inv := fun g ↦ by apply AdditiveVec3.ext; simp
      right_inv := fun q ↦ by simp
      contMDiff_toFun := contMDiff_id.smul contMDiff_const
      contMDiff_invFun := by
        apply ContMDiff.of_comp_isOpenEmbedding AdditiveVec3.homeomorphTuple.isOpenEmbedding
        exact contMDiff_id.sub contMDiff_const }, fun _ ↦ rfl⟩
  · let u : Heisenberg3 := ⟨(1, 0, 0)⟩
    let v : Heisenberg3 := ⟨(0, 1, 0)⟩
    have huv : u * v = v * u :=
      φ.injective (by rw [map_mul, mul_comm, ← map_mul])
    have hc : ((u * v).toTuple).2.2 = ((v * u).toTuple).2.2 :=
      congrArg (fun g : Heisenberg3 ↦ g.toTuple.2.2) huv
    simp [u, v] at hc

/-- The 1D Euclidean isometry group `O(1) ⋉ ℝ ≃ ℤˣ ⋉ ℝ` with multiplication
`⟨s₁, t₁⟩ * ⟨s₂, t₂⟩ = ⟨s₁ * s₂, t₁ + s₁ * t₂⟩`. -/
@[ext]
structure EuclideanIsom1D where
  /-- Reflection sign `±1 ∈ ℤˣ`. -/
  sign : ℤˣ
  /-- Translation coordinate in `ℝ`. -/
  trans : ℝ

instance instMulEuclideanIsom1D : Mul EuclideanIsom1D where
  mul g h := ⟨g.sign * h.sign, g.trans + ((g.sign : ℤ) : ℝ) * h.trans⟩

instance instOneEuclideanIsom1D : One EuclideanIsom1D where
  one := ⟨1, 0⟩

instance instInvEuclideanIsom1D : Inv EuclideanIsom1D where
  inv g := ⟨g.sign⁻¹, -((((g.sign⁻¹ : ℤˣ) : ℤ) : ℝ) * g.trans)⟩

@[simp]
theorem euclideanIsom1D_mul_sign (g h : EuclideanIsom1D) : (g * h).sign = g.sign * h.sign := rfl

@[simp]
theorem euclideanIsom1D_mul_trans (g h : EuclideanIsom1D) :
    (g * h).trans = g.trans + ((g.sign : ℤ) : ℝ) * h.trans := rfl

@[simp] theorem euclideanIsom1D_one_sign : (1 : EuclideanIsom1D).sign = 1 := rfl
@[simp] theorem euclideanIsom1D_one_trans : (1 : EuclideanIsom1D).trans = 0 := rfl
@[simp] theorem euclideanIsom1D_inv_sign (g : EuclideanIsom1D) : g⁻¹.sign = g.sign⁻¹ := rfl

@[simp]
theorem euclideanIsom1D_inv_trans (g : EuclideanIsom1D) :
    g⁻¹.trans = -((((g.sign⁻¹ : ℤˣ) : ℤ) : ℝ) * g.trans) := rfl

instance instGroupEuclideanIsom1D : Group EuclideanIsom1D where
  mul_assoc g h k := by
    apply EuclideanIsom1D.ext
    · simp [mul_assoc]
    · simp [Units.val_mul, Int.cast_mul]; ring
  one_mul g := by apply EuclideanIsom1D.ext <;> simp
  mul_one g := by apply EuclideanIsom1D.ext <;> simp
  inv_mul_cancel g := by
    apply EuclideanIsom1D.ext
    · simp
    · rcases Int.units_eq_one_or g.sign with h | h <;> simp [h]

/-- Coordinate bijection `EuclideanIsom1D ≃ Bool × ℝ`. -/
@[expose]
def EuclideanIsom1D.equivTuple : EuclideanIsom1D ≃ Bool × ℝ where
  toFun g := (decide (g.sign = 1), g.trans)
  invFun p := ⟨if p.1 then 1 else -1, p.2⟩
  left_inv g := by
    rcases Int.units_eq_one_or g.sign with h | h <;> exact EuclideanIsom1D.ext (by simp [h]) rfl
  right_inv p := by rcases p with ⟨b, t⟩; cases b <;> simp

instance instTopologicalSpaceEuclideanIsom1D : TopologicalSpace EuclideanIsom1D :=
  TopologicalSpace.induced EuclideanIsom1D.equivTuple inferInstance

/-- Global coordinate homeomorphism `EuclideanIsom1D ≃ₜ Bool × ℝ`. -/
@[expose]
def EuclideanIsom1D.homeomorphTuple : EuclideanIsom1D ≃ₜ Bool × ℝ where
  toEquiv := EuclideanIsom1D.equivTuple
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr
    (continuous_id.congr fun p ↦ (EuclideanIsom1D.equivTuple.right_inv p).symm)

private lemma cont_isom_bool : Continuous (fun g : EuclideanIsom1D ↦ decide (g.sign = 1)) :=
  continuous_fst.comp EuclideanIsom1D.homeomorphTuple.continuous

private lemma cont_isom_trans : Continuous EuclideanIsom1D.trans :=
  continuous_snd.comp EuclideanIsom1D.homeomorphTuple.continuous

private lemma cont_isom_signReal : Continuous (fun g : EuclideanIsom1D ↦ ((g.sign : ℤ) : ℝ)) := by
  have heq : (fun g : EuclideanIsom1D ↦ ((g.sign : ℤ) : ℝ)) =
      (fun b : Bool ↦ if b then (1 : ℝ) else -1) ∘ fun g ↦ decide (g.sign = 1) := by
    funext g; rcases Int.units_eq_one_or g.sign with h | h <;> simp [h]
  rw [heq]
  exact continuous_of_discreteTopology.comp cont_isom_bool

/-- Smooth coordinate chart on each sign sheet `{g : EuclideanIsom1D | g.sign = s₀} ≃ ℝ`. -/
@[expose]
def EuclideanIsom1D.chart (s₀ : ℤˣ) : OpenPartialHomeomorph EuclideanIsom1D ℝ where
  toFun g := g.trans
  invFun t := ⟨s₀, t⟩
  source := {g : EuclideanIsom1D | g.sign = s₀}
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' _ _ := rfl
  left_inv' _ hg := EuclideanIsom1D.ext hg.symm rfl
  right_inv' _ _ := rfl
  open_source := by
    have heq : {g : EuclideanIsom1D | g.sign = s₀} =
        EuclideanIsom1D.homeomorphTuple ⁻¹' ({decide (s₀ = 1)} ×ˢ Set.univ) := by
      ext g
      change g.sign = s₀ ↔ decide (g.sign = 1) = decide (s₀ = 1) ∧ g.trans ∈ Set.univ
      rcases Int.units_eq_one_or g.sign with h1 | h1 <;>
        rcases Int.units_eq_one_or s₀ with h2 | h2 <;> simp [h1, h2]
    exact heq ▸ IsOpen.preimage EuclideanIsom1D.homeomorphTuple.continuous
      ((isOpen_discrete _).prod isOpen_univ)
  open_target := isOpen_univ
  continuousOn_toFun :=
    (continuous_snd.comp EuclideanIsom1D.homeomorphTuple.continuous).continuousOn
  continuousOn_invFun := by
    have heq : (fun t : ℝ ↦ (⟨s₀, t⟩ : EuclideanIsom1D)) =
        EuclideanIsom1D.homeomorphTuple.symm ∘ fun t : ℝ ↦ (decide (s₀ = 1), t) := by
      funext t
      rcases Int.units_eq_one_or s₀ with h | h <;>
        simp [h, EuclideanIsom1D.homeomorphTuple, EuclideanIsom1D.equivTuple]
    rw [heq]
    exact (EuclideanIsom1D.homeomorphTuple.symm.continuous.comp
      (continuous_const.prodMk continuous_id)).continuousOn

noncomputable instance instChartedSpaceEuclideanIsom1D : ChartedSpace ℝ EuclideanIsom1D where
  atlas := Set.range EuclideanIsom1D.chart
  chartAt g := EuclideanIsom1D.chart g.sign
  mem_chart_source _ := rfl
  chart_mem_atlas g := ⟨g.sign, rfl⟩

private lemma chartAt_euclideanIsom1D (g : EuclideanIsom1D) :
    chartAt ℝ g = EuclideanIsom1D.chart g.sign := rfl

private lemma chart_symm_sign (s₀ : ℤˣ) (t : ℝ) :
    ((EuclideanIsom1D.chart s₀).symm t).sign = s₀ := rfl

instance instHasGroupoidEuclideanIsom1D :
    HasGroupoid EuclideanIsom1D (contDiffGroupoid ∞ 𝓘(ℝ, ℝ)) where
  compatible {e e'} he he' := by
    rcases he with ⟨s₁, rfl⟩; rcases he' with ⟨s₂, rfl⟩
    by_cases h : s₁ = s₂
    · subst h; exact symm_trans_mem_contDiffGroupoid (EuclideanIsom1D.chart s₁)
    · refine ContDiffGroupoid.mem_of_source_eq_empty _ (Set.eq_empty_iff_forall_notMem.mpr ?_)
      rintro t ⟨_, ht⟩
      change ((EuclideanIsom1D.chart s₁).symm t).sign = s₂ at ht
      rw [chart_symm_sign] at ht
      exact h ht

instance instIsManifoldEuclideanIsom1D : IsManifold 𝓘(ℝ, ℝ) ∞ EuclideanIsom1D where

instance instLieGroupEuclideanIsom1D : LieGroup 𝓘(ℝ, ℝ) ∞ EuclideanIsom1D where
  contMDiff_mul := by
    have hb : Continuous (fun p : EuclideanIsom1D × EuclideanIsom1D ↦
        decide ((p.1 * p.2).sign = 1)) := by
      have heq : (fun p : EuclideanIsom1D × EuclideanIsom1D ↦ decide ((p.1 * p.2).sign = 1)) =
          (fun q : Bool × Bool ↦ q.1 == q.2) ∘
            fun p ↦ (decide (p.1.sign = 1), decide (p.2.sign = 1)) := by
        funext p; rcases Int.units_eq_one_or p.1.sign with h1 | h1 <;>
          rcases Int.units_eq_one_or p.2.sign with h2 | h2 <;> simp [h1, h2]
      rw [heq]
      exact continuous_of_discreteTopology.comp
        ((cont_isom_bool.comp continuous_fst).prodMk (cont_isom_bool.comp continuous_snd))
    have hc : Continuous (fun p : EuclideanIsom1D × EuclideanIsom1D ↦ p.1 * p.2) := by
      rw [EuclideanIsom1D.homeomorphTuple.isInducing.continuous_iff]
      exact hb.prodMk ((cont_isom_trans.comp continuous_fst).add
        ((cont_isom_signReal.comp continuous_fst).mul (cont_isom_trans.comp continuous_snd)))
    intro p; refine contMDiffAt_iff.mpr ⟨hc.continuousAt, ?_⟩
    have heq : (⇑(extChartAt 𝓘(ℝ, ℝ) (p.1 * p.2)) ∘ (fun q : EuclideanIsom1D × EuclideanIsom1D ↦
        q.1 * q.2) ∘ ⇑(extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) p).symm) =
        fun q : ℝ × ℝ ↦ q.1 + ((p.1.sign : ℤ) : ℝ) * q.2 := by
      funext q
      simp [extChartAt, OpenPartialHomeomorph.extend, chartAt_euclideanIsom1D,
        EuclideanIsom1D.chart]
      rfl
    rw [heq]
    exact (contDiff_fst.add (contDiff_const.mul contDiff_snd)).contDiffAt.contDiffWithinAt
  contMDiff_inv := by
    have hc : Continuous (fun g : EuclideanIsom1D ↦ g⁻¹) := by
      rw [EuclideanIsom1D.homeomorphTuple.isInducing.continuous_iff]
      refine Continuous.prodMk ?_ ?_
      · have heq : (fun g : EuclideanIsom1D ↦ decide (g⁻¹.sign = 1)) =
            fun g ↦ decide (g.sign = 1) := by
          funext g; simp [Int.units_inv_eq_self]
        rw [heq]; exact cont_isom_bool
      · have heq : (fun g : EuclideanIsom1D ↦ g⁻¹.trans) =
            fun g ↦ -(((g.sign : ℤ) : ℝ) * g.trans) := by
          funext g; simp [Int.units_inv_eq_self]
        rw [heq]; exact (cont_isom_signReal.mul cont_isom_trans).neg
    intro g; refine contMDiffAt_iff.mpr ⟨hc.continuousAt, ?_⟩
    have heq : (⇑(extChartAt 𝓘(ℝ, ℝ) g⁻¹) ∘ (fun a : EuclideanIsom1D ↦ a⁻¹) ∘
        ⇑(extChartAt 𝓘(ℝ, ℝ) g).symm) =
        fun t : ℝ ↦ -(((g.sign : ℤ) : ℝ) * t) := by
      funext t
      simp [extChartAt, OpenPartialHomeomorph.extend, chartAt_euclideanIsom1D,
        EuclideanIsom1D.chart, Int.units_inv_eq_self]
    rw [heq]
    exact (contDiff_const.mul contDiff_id).neg.contDiffAt.contDiffWithinAt

/-- Smoothness of the affine isometry action `EuclideanIsom1D × ℝ → ℝ`. -/
theorem contMDiff_euclideanIsom1D_act :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : EuclideanIsom1D × ℝ ↦ ((q.1.sign : ℤ) : ℝ) * q.2 + q.1.trans) := by
  have hc : Continuous (fun q : EuclideanIsom1D × ℝ ↦ ((q.1.sign : ℤ) : ℝ) * q.2 + q.1.trans) :=
    ((cont_isom_signReal.comp continuous_fst).mul continuous_snd).add
      (cont_isom_trans.comp continuous_fst)
  intro q; refine contMDiffAt_iff.mpr ⟨hc.continuousAt, ?_⟩
  have heq : (⇑(extChartAt 𝓘(ℝ, ℝ) (((q.1.sign : ℤ) : ℝ) * q.2 + q.1.trans)) ∘
      (fun p : EuclideanIsom1D × ℝ ↦ ((p.1.sign : ℤ) : ℝ) * p.2 + p.1.trans) ∘
      ⇑(extChartAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) q).symm) =
      fun p : ℝ × ℝ ↦ ((q.1.sign : ℤ) : ℝ) * p.2 + p.1 := by
    funext p
    simp [extChartAt, OpenPartialHomeomorph.extend, chartAt_euclideanIsom1D, EuclideanIsom1D.chart]
    rfl
  rw [heq]
  exact ((contDiff_const.mul contDiff_snd).add contDiff_fst).contDiffAt.contDiffWithinAt

/-! ### 3. Multi-Robot Control Systems, Proximity Graphs, and Optimal Control Problem -/

/-- A control-parameterized smooth vector field `U → SmoothVectorField I M` on `M`. -/
abbrev ControlSystem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M U : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] :=
  U → SmoothVectorField I M

/-- `f : ControlSystem I M U` is linear in the control input `u : U`. -/
def IsLinearControlSystem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M U : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [AddCommGroup U] [Module ℝ U] (f : ControlSystem I M U) : Prop :=
  ∃ L : U →ₗ[ℝ] SmoothVectorField I M, ∀ u : U, f u = L u

@[simp]
theorem isLinearControlSystem_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M U : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [AddCommGroup U] [Module ℝ U] (f : ControlSystem I M U) :
    IsLinearControlSystem I f ↔ ∃ L : U →ₗ[ℝ] SmoothVectorField I M, ∀ u : U, f u = L u := by rfl

/-- `f : ControlSystem I M U` is control-affine (`f u = f₀ + f₁ u` for `f₁` linear in `u`). -/
def IsControlAffineSystem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M U : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [AddCommGroup U] [Module ℝ U] (f : ControlSystem I M U) : Prop :=
  ∃ (f₀ : SmoothVectorField I M) (f₁ : U →ₗ[ℝ] SmoothVectorField I M), ∀ u : U, f u = f₀ + f₁ u

@[simp]
theorem isControlAffineSystem_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M U : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [AddCommGroup U] [Module ℝ U] (f : ControlSystem I M U) :
    IsControlAffineSystem I f ↔
      ∃ (f₀ : SmoothVectorField I M) (f₁ : U →ₗ[ℝ] SmoothVectorField I M),
        ∀ u : U, f u = f₀ + f₁ u := by rfl

theorem IsLinearControlSystem.isControlAffineSystem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M U : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [AddCommGroup U] [Module ℝ U] {f : ControlSystem I M U}
    (hf : IsLinearControlSystem I f) : IsControlAffineSystem I f := by
  rcases hf with ⟨L, hL⟩
  exact ⟨0, L, fun u ↦ by simp [hL u]⟩

/-- Single-robot state-control trajectory `(x, u)` on `[0, T]` starting at `x 0 = x₀` and solving
`ẋ(t) = f(u(t))(x(t))` within `Set.Icc 0 T`. -/
def IsRobotTrajectory {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M U : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (f : ControlSystem I M U)
    (T : ℝ) (x₀ : M) (x : ℝ → M) (u : ℝ → U) : Prop :=
  x 0 = x₀ ∧ ∀ t ∈ Set.Icc 0 T,
    HasMFDerivWithinAt 𝓘(ℝ, ℝ) I x (Set.Icc 0 T) t ((1 : ℝ →L[ℝ] ℝ).smulRight (f (u t) (x t)))

theorem isRobotTrajectory_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M U : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (f : ControlSystem I M U)
    (T : ℝ) (x₀ : M) (x : ℝ → M) (u : ℝ → U) :
    IsRobotTrajectory I f T x₀ x u =
      (x 0 = x₀ ∧ ∀ t ∈ Set.Icc 0 T,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I x (Set.Icc 0 T) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (f (u t) (x t)))) := by rfl

@[simp]
theorem isRobotTrajectory_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M U : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (f : ControlSystem I M U)
    (T : ℝ) (x₀ : M) (x : ℝ → M) (u : ℝ → U) :
    IsRobotTrajectory I f T x₀ x u ↔
      x 0 = x₀ ∧ ∀ t ∈ Set.Icc 0 T,
        HasMFDerivWithinAt 𝓘(ℝ, ℝ) I x (Set.Icc 0 T) t
          ((1 : ℝ →L[ℝ] ℝ).smulRight (f (u t) (x t))) := by rfl

/-- Under state feedback `u t = π (x t)`, `IsRobotTrajectory` is equivalent to `x 0 = x₀` together
with Mathlib's `IsMIntegralCurveOn x (fun z ↦ f (π z) z) (Set.Icc 0 T)`. -/
theorem isRobotTrajectory_feedback_iff_isMIntegralCurveOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M U : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] (f : ControlSystem I M U)
    (T : ℝ) (x₀ : M) (x : ℝ → M) (π : M → U) :
    IsRobotTrajectory I f T x₀ x (fun t ↦ π (x t)) ↔
      x 0 = x₀ ∧ IsMIntegralCurveOn x (fun z ↦ f (π z) z) (Set.Icc 0 T) := by rfl

/-- Joint trajectory of `N` homogeneous robots indexed by `Fin N` on `[0, T]`. -/
def IsMultiRobotTrajectory {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M U : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ} (f : ControlSystem I M U)
    (T : ℝ) (x₀ : Fin N → M) (x : ℝ → Fin N → M) (u : ℝ → Fin N → U) : Prop :=
  ∀ i : Fin N, IsRobotTrajectory I f T (x₀ i) (fun t ↦ x t i) (fun t ↦ u t i)

theorem isMultiRobotTrajectory_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M U : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ} (f : ControlSystem I M U)
    (T : ℝ) (x₀ : Fin N → M) (x : ℝ → Fin N → M) (u : ℝ → Fin N → U) :
    IsMultiRobotTrajectory I f T x₀ x u =
      ∀ i : Fin N, IsRobotTrajectory I f T (x₀ i) (fun t ↦ x t i) (fun t ↦ u t i) := by rfl

@[simp]
theorem isMultiRobotTrajectory_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M U : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ} (f : ControlSystem I M U)
    (T : ℝ) (x₀ : Fin N → M) (x : ℝ → Fin N → M) (u : ℝ → Fin N → U) :
    IsMultiRobotTrajectory I f T x₀ x u ↔
      ∀ i : Fin N, IsRobotTrajectory I f T (x₀ i) (fun t ↦ x t i) (fun t ↦ u t i) := by rfl

/-- Sensing/communication proximity neighborhood `𝒩_i = {j ∈ Fin N \ {i} | d (x i) (x j) ≤ ε}`. -/
noncomputable def proximityNeighbors {N : ℕ} {M : Type*} (d : M → M → ℝ) (ε : ℝ)
    (x : Fin N → M) (i : Fin N) : Finset (Fin N) := by
  classical exact Finset.univ.filter fun j ↦ j ≠ i ∧ d (x i) (x j) ≤ ε

@[simp]
theorem mem_proximityNeighbors_iff {N : ℕ} {M : Type*} (d : M → M → ℝ) (ε : ℝ)
    (x : Fin N → M) (i j : Fin N) :
    j ∈ proximityNeighbors d ε x i ↔ j ≠ i ∧ d (x i) (x j) ≤ ε := by
  classical simp [proximityNeighbors]

theorem notMem_proximityNeighbors_self {N : ℕ} {M : Type*} (d : M → M → ℝ) (ε : ℝ)
    (x : Fin N → M) (i : Fin N) : i ∉ proximityNeighbors d ε x i := by simp

/-- Closed neighborhood `𝒩_i ∪ {i}` supplying the local observation index set of robot `i`. -/
def closedNeighborhood {N : ℕ} {M : Type*} (Nbr : (Fin N → M) → Fin N → Finset (Fin N))
    (x : Fin N → M) (i : Fin N) : Finset (Fin N) :=
  insert i (Nbr x i)

theorem closedNeighborhood_def {N : ℕ} {M : Type*} (Nbr : (Fin N → M) → Fin N → Finset (Fin N))
    (x : Fin N → M) (i : Fin N) :
    closedNeighborhood Nbr x i = insert i (Nbr x i) := by rfl

@[simp]
theorem mem_closedNeighborhood_iff {N : ℕ} {M : Type*}
    (Nbr : (Fin N → M) → Fin N → Finset (Fin N)) (x : Fin N → M) (i j : Fin N) :
    j ∈ closedNeighborhood Nbr x i ↔ j = i ∨ j ∈ Nbr x i := by
  simp [closedNeighborhood_def]

theorem self_mem_closedNeighborhood {N : ℕ} {M : Type*}
    (Nbr : (Fin N → M) → Fin N → Finset (Fin N)) (x : Fin N → M) (i : Fin N) :
    i ∈ closedNeighborhood Nbr x i := by simp

/-- Undirected `SimpleGraph (Fin N)` induced by a symmetric distance `d` and range `ε`. -/
def proximitySimpleGraph {N : ℕ} {M : Type*} {d : M → M → ℝ} (hd : ∀ x y, d x y = d y x) (ε : ℝ)
    (x : Fin N → M) : SimpleGraph (Fin N) where
  Adj i j := i ≠ j ∧ d (x i) (x j) ≤ ε
  symm := ⟨fun _ _ ⟨hne, hle⟩ ↦ ⟨hne.symm, (hd _ _).symm ▸ hle⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem proximitySimpleGraph_adj_iff {N : ℕ} {M : Type*} {d : M → M → ℝ}
    (hd : ∀ x y, d x y = d y x) (ε : ℝ) (x : Fin N → M) (i j : Fin N) :
    (proximitySimpleGraph hd ε x).Adj i j ↔ i ≠ j ∧ d (x i) (x j) ≤ ε := by rfl

theorem adj_proximitySimpleGraph_iff_mem_proximityNeighbors {N : ℕ} {M : Type*} {d : M → M → ℝ}
    (hd : ∀ x y, d x y = d y x) (ε : ℝ) (x : Fin N → M) (i j : Fin N) :
    (proximitySimpleGraph hd ε x).Adj i j ↔ j ∈ proximityNeighbors d ε x i := by
  simp [ne_comm]

/-- Finite-horizon integrated loss `∫ τ in Set.Icc 0 T, L (x τ) (u τ)` of a multi-robot
trajectory. -/
noncomputable def trajectoryCost {N : ℕ} {M U : Type*}
    (L : (Fin N → M) → (Fin N → U) → ℝ) (T : ℝ)
    (x : ℝ → Fin N → M) (u : ℝ → Fin N → U) : ℝ :=
  ∫ τ in Set.Icc 0 T, L (x τ) (u τ)

theorem trajectoryCost_def {N : ℕ} {M U : Type*}
    (L : (Fin N → M) → (Fin N → U) → ℝ) (T : ℝ)
    (x : ℝ → Fin N → M) (u : ℝ → Fin N → U) :
    trajectoryCost L T x u = ∫ τ in Set.Icc 0 T, L (x τ) (u τ) := by rfl

theorem trajectoryCost_apply {N : ℕ} {M U : Type*}
    (L : (Fin N → M) → (Fin N → U) → ℝ) (T : ℝ)
    (x : ℝ → Fin N → M) (u : ℝ → Fin N → U) :
    trajectoryCost L T x u = ∫ τ in Set.Icc 0 T, L (x τ) (u τ) := by rfl

/-- A joint feedback policy `π : (Fin N → M) → (Fin N → U)` is distributed with respect to `Nbr`
if agent `i`'s control `π x i` depends only on `Nbr x i` and the states `x j` on
`closedNeighborhood Nbr x i = 𝒩_i ∪ {i}`. -/
def IsDistributedPolicy {N : ℕ} {M U : Type*}
    (Nbr : (Fin N → M) → Fin N → Finset (Fin N)) (π : (Fin N → M) → (Fin N → U)) : Prop :=
  ∀ (x y : Fin N → M) (i : Fin N),
    Nbr x i = Nbr y i → (∀ j ∈ closedNeighborhood Nbr x i, x j = y j) → π x i = π y i

theorem isDistributedPolicy_def {N : ℕ} {M U : Type*}
    (Nbr : (Fin N → M) → Fin N → Finset (Fin N)) (π : (Fin N → M) → (Fin N → U)) :
    IsDistributedPolicy Nbr π =
      ∀ (x y : Fin N → M) (i : Fin N),
        Nbr x i = Nbr y i → (∀ j ∈ closedNeighborhood Nbr x i, x j = y j) → π x i = π y i := by rfl

@[simp]
theorem isDistributedPolicy_iff {N : ℕ} {M U : Type*}
    (Nbr : (Fin N → M) → Fin N → Finset (Fin N)) (π : (Fin N → M) → (Fin N → U)) :
    IsDistributedPolicy Nbr π ↔
      ∀ (x y : Fin N → M) (i : Fin N),
        Nbr x i = Nbr y i → (∀ j ∈ closedNeighborhood Nbr x i, x j = y j) → π x i = π y i := by rfl

/-- Obstacle-conditioned distributed policy `π : Set (EuclideanSpace ℝ (Fin 3)) → (Fin N → M) →
(Fin N → U)` parameterized by an obstacle point cloud `𝒪 ⊆ ℝ³`. -/
def IsObstacleDistributedPolicy {N : ℕ} {M U : Type*}
    (Nbr : (Fin N → M) → Fin N → Finset (Fin N))
    (π : Set (EuclideanSpace ℝ (Fin 3)) → (Fin N → M) → (Fin N → U)) : Prop :=
  ∀ (𝒪 : Set (EuclideanSpace ℝ (Fin 3))) (x y : Fin N → M) (i : Fin N),
    Nbr x i = Nbr y i → (∀ j ∈ closedNeighborhood Nbr x i, x j = y j) → π 𝒪 x i = π 𝒪 y i

theorem isObstacleDistributedPolicy_def {N : ℕ} {M U : Type*}
    (Nbr : (Fin N → M) → Fin N → Finset (Fin N))
    (π : Set (EuclideanSpace ℝ (Fin 3)) → (Fin N → M) → (Fin N → U)) :
    IsObstacleDistributedPolicy Nbr π =
      ∀ (𝒪 : Set (EuclideanSpace ℝ (Fin 3))) (x y : Fin N → M) (i : Fin N),
        Nbr x i = Nbr y i → (∀ j ∈ closedNeighborhood Nbr x i, x j = y j) → π 𝒪 x i = π 𝒪 y i := by
  rfl

@[simp]
theorem isObstacleDistributedPolicy_iff {N : ℕ} {M U : Type*}
    (Nbr : (Fin N → M) → Fin N → Finset (Fin N))
    (π : Set (EuclideanSpace ℝ (Fin 3)) → (Fin N → M) → (Fin N → U)) :
    IsObstacleDistributedPolicy Nbr π ↔
      ∀ (𝒪 : Set (EuclideanSpace ℝ (Fin 3))) (x y : Fin N → M) (i : Fin N),
        Nbr x i = Nbr y i → (∀ j ∈ closedNeighborhood Nbr x i, x j = y j) → π 𝒪 x i = π 𝒪 y i := by
  rfl

theorem IsObstacleDistributedPolicy.specialize {N : ℕ} {M U : Type*}
    {Nbr : (Fin N → M) → Fin N → Finset (Fin N)}
    {π : Set (EuclideanSpace ℝ (Fin 3)) → (Fin N → M) → (Fin N → U)}
    (hπ : IsObstacleDistributedPolicy Nbr π) (𝒪 : Set (EuclideanSpace ℝ (Fin 3))) :
    IsDistributedPolicy Nbr (π 𝒪) :=
  hπ 𝒪

/-- Closed-loop optimality of a feedback policy `π` for the multi-robot optimal control problem on
`[0, T]` with integrable running cost `L`. -/
def IsOptimalControlPolicy {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M U : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ}
    (f : ControlSystem I M U) (L : (Fin N → M) → (Fin N → U) → ℝ) (T : ℝ)
    (π : (Fin N → M) → (Fin N → U)) : Prop :=
  ∀ x₀ : Fin N → M, ∃ x : ℝ → Fin N → M,
    IsMultiRobotTrajectory I f T x₀ x (fun t ↦ π (x t)) ∧
    IntegrableOn (fun τ ↦ L (x τ) (π (x τ))) (Set.Icc 0 T) ∧
    ∀ (x' : ℝ → Fin N → M) (u' : ℝ → Fin N → U),
      IsMultiRobotTrajectory I f T x₀ x' u' →
      IntegrableOn (fun τ ↦ L (x' τ) (u' τ)) (Set.Icc 0 T) →
      trajectoryCost L T x (fun t ↦ π (x t)) ≤ trajectoryCost L T x' u'

theorem isOptimalControlPolicy_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M U : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ}
    (f : ControlSystem I M U) (L : (Fin N → M) → (Fin N → U) → ℝ) (T : ℝ)
    (π : (Fin N → M) → (Fin N → U)) :
    IsOptimalControlPolicy I f L T π =
      ∀ x₀ : Fin N → M, ∃ x : ℝ → Fin N → M,
        IsMultiRobotTrajectory I f T x₀ x (fun t ↦ π (x t)) ∧
        IntegrableOn (fun τ ↦ L (x τ) (π (x τ))) (Set.Icc 0 T) ∧
        ∀ (x' : ℝ → Fin N → M) (u' : ℝ → Fin N → U),
          IsMultiRobotTrajectory I f T x₀ x' u' →
          IntegrableOn (fun τ ↦ L (x' τ) (u' τ)) (Set.Icc 0 T) →
          trajectoryCost L T x (fun t ↦ π (x t)) ≤ trajectoryCost L T x' u' := by rfl

@[simp]
theorem isOptimalControlPolicy_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {M U : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ}
    (f : ControlSystem I M U) (L : (Fin N → M) → (Fin N → U) → ℝ) (T : ℝ)
    (π : (Fin N → M) → (Fin N → U)) :
    IsOptimalControlPolicy I f L T π ↔
      ∀ x₀ : Fin N → M, ∃ x : ℝ → Fin N → M,
        IsMultiRobotTrajectory I f T x₀ x (fun t ↦ π (x t)) ∧
        IntegrableOn (fun τ ↦ L (x τ) (π (x τ))) (Set.Icc 0 T) ∧
        ∀ (x' : ℝ → Fin N → M) (u' : ℝ → Fin N → U),
          IsMultiRobotTrajectory I f T x₀ x' u' →
          IntegrableOn (fun τ ↦ L (x' τ) (u' τ)) (Set.Icc 0 T) →
          trajectoryCost L T x (fun t ↦ π (x t)) ≤ trajectoryCost L T x' u' := by rfl

/-! ### 4. G-Equivariant Problem Definition and G-Invariant Neighborhood Assumption -/

/-- Condition 1 of the `G`-equivariant multi-robot problem: joint state-control invariance
`L (g • x) (g • u) = L x u` of the running loss `L`. -/
def IsInvariantObjective (G : Type*) {N : ℕ} {M U : Type*} [SMul G M] [SMul G U]
    (L : (Fin N → M) → (Fin N → U) → ℝ) : Prop :=
  ∀ (g : G) (x : Fin N → M) (u : Fin N → U), L (g • x) (g • u) = L x u

theorem isInvariantObjective_def (G : Type*) {N : ℕ} {M U : Type*} [SMul G M] [SMul G U]
    (L : (Fin N → M) → (Fin N → U) → ℝ) :
    IsInvariantObjective G L =
      ∀ (g : G) (x : Fin N → M) (u : Fin N → U), L (g • x) (g • u) = L x u := by rfl

@[simp]
theorem isInvariantObjective_iff (G : Type*) {N : ℕ} {M U : Type*} [SMul G M] [SMul G U]
    (L : (Fin N → M) → (Fin N → U) → ℝ) :
    IsInvariantObjective G L ↔
      ∀ (g : G) (x : Fin N → M) (u : Fin N → U), L (g • x) (g • u) = L x u := by rfl

theorem IsInvariantObjective.apply {G : Type*} {N : ℕ} {M U : Type*} [SMul G M] [SMul G U]
    {L : (Fin N → M) → (Fin N → U) → ℝ} (hL : IsInvariantObjective G L)
    (g : G) (x : Fin N → M) (u : Fin N → U) : L (g • x) (g • u) = L x u :=
  hL g x u

/-- Condition 2 of the `G`-equivariant multi-robot problem: single-robot dynamics equivariance
`mfderiv I I (g • ·) x (f u x) = f (g • u) (g • x)` for all `g : G`, `x : M`, and `u : U`. -/
def IsEquivariantDynamics {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (G : Type*)
    {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [SMul G U] (f : ControlSystem I M U) : Prop :=
  ContMDiffConstSMul I ∞ G M ∧
    ∀ (g : G) (x : M) (u : U), mfderiv I I (g • ·) x (f u x) = f (g • u) (g • x)

theorem isEquivariantDynamics_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (G : Type*)
    {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [SMul G U] (f : ControlSystem I M U) :
    IsEquivariantDynamics I G f =
      (ContMDiffConstSMul I ∞ G M ∧
        ∀ (g : G) (x : M) (u : U), mfderiv I I (g • ·) x (f u x) = f (g • u) (g • x)) := by rfl

@[simp]
theorem isEquivariantDynamics_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (G : Type*)
    {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [SMul G U] (f : ControlSystem I M U) :
    IsEquivariantDynamics I G f ↔
      ContMDiffConstSMul I ∞ G M ∧
        ∀ (g : G) (x : M) (u : U), mfderiv I I (g • ·) x (f u x) = f (g • u) (g • x) := by rfl

theorem IsEquivariantDynamics.contMDiffConstSMul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [SMul G U] {f : ControlSystem I M U}
    (hf : IsEquivariantDynamics I G f) : ContMDiffConstSMul I ∞ G M :=
  hf.1

theorem IsEquivariantDynamics.apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G M U : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [SMul G U]
    {f : ControlSystem I M U} (hf : IsEquivariantDynamics I G f) (g : G) (x : M) (u : U) :
    mfderiv I I (g • ·) x (f u x) = f (g • u) (g • x) :=
  hf.2 g x u

/-- Equivalence between pointwise differential equivariance `IsEquivariantDynamics I G f` and
intertwining with `Manifold.vectorFieldPushforwardRep I G M` on bundled smooth vector fields. -/
theorem isEquivariantDynamics_iff_vectorFieldPushforwardRep
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (G : Type*)
    {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [Group G] [MulAction G M] [ContMDiffConstSMul I ∞ G M] [SMul G U]
    (f : ControlSystem I M U) :
    IsEquivariantDynamics I G f ↔
      ∀ (g : G) (u : U), Manifold.vectorFieldPushforwardRep I G M g (f u) = f (g • u) := by
  constructor
  · intro hf g u
    ext y
    have hy : y = g • (g⁻¹ • y) := (smul_inv_smul g y).symm
    conv_lhs => rw [hy]
    rw [Manifold.vectorFieldPushforwardRep_apply_smul, hf.apply g (g⁻¹ • y) u, smul_inv_smul]
  · intro hrep
    refine ⟨inferInstance, fun g x u ↦ ?_⟩
    have h := congrArg (fun V : SmoothVectorField I M ↦ V (g • x)) (hrep g u)
    simpa [Manifold.vectorFieldPushforwardRep_apply_smul] using h

/-- Joint `G`-equivariance of the multi-robot problem: `G`-invariant running objective `L`
together with `G`-equivariant single-robot dynamics `f`. -/
def IsEquivariantProblem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (G : Type*)
    {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ}
    [Group G] [MulAction G M] [SMul G U]
    (L : (Fin N → M) → (Fin N → U) → ℝ) (f : ControlSystem I M U) : Prop :=
  IsInvariantObjective G L ∧ IsEquivariantDynamics I G f

theorem isEquivariantProblem_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (G : Type*)
    {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ}
    [Group G] [MulAction G M] [SMul G U]
    (L : (Fin N → M) → (Fin N → U) → ℝ) (f : ControlSystem I M U) :
    IsEquivariantProblem I G L f = (IsInvariantObjective G L ∧ IsEquivariantDynamics I G f) := by
  rfl

@[simp]
theorem isEquivariantProblem_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (G : Type*)
    {M U : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {N : ℕ}
    [Group G] [MulAction G M] [SMul G U]
    (L : (Fin N → M) → (Fin N → U) → ℝ) (f : ControlSystem I M U) :
    IsEquivariantProblem I G L f ↔ IsInvariantObjective G L ∧ IsEquivariantDynamics I G f := by rfl

/-- `G`-invariance assumption on the multi-robot neighborhood map `Nbr`:
`Nbr (g • x) i = Nbr x i` for all `g : G`, `x : Fin N → M`, and `i : Fin N`. -/
def IsInvariantNeighborhood (G : Type*) {N : ℕ} {M : Type*} [SMul G M]
    (Nbr : (Fin N → M) → Fin N → Finset (Fin N)) : Prop :=
  ∀ (g : G) (x : Fin N → M) (i : Fin N), Nbr (g • x) i = Nbr x i

theorem isInvariantNeighborhood_def (G : Type*) {N : ℕ} {M : Type*} [SMul G M]
    (Nbr : (Fin N → M) → Fin N → Finset (Fin N)) :
    IsInvariantNeighborhood G Nbr =
      ∀ (g : G) (x : Fin N → M) (i : Fin N), Nbr (g • x) i = Nbr x i := by rfl

@[simp]
theorem isInvariantNeighborhood_iff (G : Type*) {N : ℕ} {M : Type*} [SMul G M]
    (Nbr : (Fin N → M) → Fin N → Finset (Fin N)) :
    IsInvariantNeighborhood G Nbr ↔
      ∀ (g : G) (x : Fin N → M) (i : Fin N), Nbr (g • x) i = Nbr x i := by rfl

theorem IsInvariantNeighborhood.closedNeighborhood_eq {G : Type*} {N : ℕ} {M : Type*} [SMul G M]
    {Nbr : (Fin N → M) → Fin N → Finset (Fin N)} (hNbr : IsInvariantNeighborhood G Nbr)
    (g : G) (x : Fin N → M) (i : Fin N) :
    closedNeighborhood Nbr (g • x) i = closedNeighborhood Nbr x i := by
  simp [closedNeighborhood_def, hNbr g x i]

/-- Any `G`-invariant pairwise distance `d` induces a `G`-invariant `proximityNeighbors` map. -/
theorem isInvariantNeighborhood_proximityNeighbors (G : Type*) (N : ℕ) {M : Type*} [SMul G M]
    {d : M → M → ℝ} (hd : ∀ (g : G) (x y : M), d (g • x) (g • y) = d x y) (ε : ℝ) :
    IsInvariantNeighborhood G (N := N) (proximityNeighbors d ε) := by
  intro g x i
  ext j
  simp [hd g (x i) (x j)]

end Papers.arxiv_2501_01136

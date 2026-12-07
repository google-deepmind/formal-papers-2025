module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nunzio Dimola, Nicola Rares Franco, Paolo
   Zunino, "Numerical Solution of Mixed-Dimensional PDEs Using a Neural Preconditioner",
   arXiv:2505.08491 (v1), https://arxiv.org/abs/2505.08491. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.FiniteElement.CoupledGalerkin
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import Papers.arxiv_2505_08491.SobolevMixedDim

import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Mixed-Dimensional 3D-1D Elliptic Model, Distance Parametrization, and Block Preconditioning

This module formalizes Section 2 (Sections 2.1 and 2.2) of Dimola, Franco, and Zunino
(`arXiv:2505.08491v1`):
1. Generalized cylinder $\Sigma$, continuous and bounded-continuous 3D distance maps $d(\Lambda)$
   equipping $\mathcal{P} \subseteq (\Omega \to_b \mathbb{R})$ with the supremum-norm topology,
   unique identification of nonempty closed subsets $\Lambda \subseteq \Omega$, Hausdorff Lipschitz
   continuity, and discrete nodal distance vectors $\mathbf{d}_h^\mu$.
2. Strong-form 3D-1D coupled PDE (Eq. (1), `IsStrongMixedDimSolution`,
   `strongMixedDim_implies_weak`), genuine Sobolev spaces $H^1(\Omega) = W^{1,2}(\Omega)$
   (`H1Space`), $H^1_{0, \partial\Lambda_D}(\Lambda)$ (`h1IntervalZeroLeftSubmodule`,
   `h1DirichletZeroSubmodule`), translated affine space $H^1_{\partial\Lambda_D}(\Lambda)$
   (`H1DirichletOneSet`), 1D Poincaré inequality (`sobolev_interval_poincare_left`), genuine
   Lipschitz frontier-trace + cross-sectional-average operator `sobolevTraceAvgOp`
   ($\mathcal{T}_\Lambda$), coercivity and well-posedness of `mixedDimBilin` on genuine Sobolev
   spaces, and a Sobolev witness + counterexample for the second-slot slip in line 189.
3. Galerkin assembly of Eq. (6), positive semidefiniteness of the metric blocks,
   positive definiteness of `decoupled3DMatrix` (Eq. (10)), `decoupled1DMatrix`, and
   `coupledSystemMatrix`, two-step back-substitution (Eq. (7), Eq. (8), Eq. (9)),
   and acceptable 3D right-hand sides $\mathcal{B}$ (Eq. (11)).

## Main declarations & source correspondence

* Section 2, Eq. (1): `generalizedCylinder`, `generalizedCylinderUnion`,
  `infDist_le_of_mem_generalizedCylinder`, `infDist_le_of_mem_generalizedCylinderUnion`,
  `IsStrongMixedDimSolution`, `strongMixedDim_implies_weak`.
* Section 2.1, Eq. (2)–(6), Remark 1, Remark 3: `graphDistMap`, `graphDistBCF`,
  `distanceParamSpace`, `graphDistMap_eq_iff_eq`, `dist_graphDistBCF_le_hausdorffDist`,
  `nodalDistVec`, `ellipticReactionBilin`, `arcDiffusionBilin`, `mixedDimBilin`,
  `continuousDecoupled3DBilin`, `isCoercive_mixedDimBilin`, `existsUnique_mixedDim_weak_solution`,
  `existsUnique_mixedDim_galerkin_solution`, `H1Space`, `h1IntervalZeroLeftSubmodule`,
  `h1DirichletZeroSubmodule`, `H1DirichletOneSet`, `sobolev_interval_poincare_left`,
  `sobolevTraceAvgOp`, `sobolevEllipticReactionBilin`, `sobolevArcDiffusionBilin`,
  `existsUnique_sobolev_mixedDim_weak_solution`, `existsUnique_sobolev_mixedDim_affine_solution`,
  `exists_measureTheory_mixedDim_coercive_operator`, `coupledSystemMatrix`,
  `galerkinStiffness_mixedDimBilin`, `coupledSystemMatrix_mulVec_eq_iff`.
* Section 2.2, Eq. (7)–(11):
  `posSemidef_metricBlock00`, `posSemidef_couplingBlockMatrix`, `decoupled3DMatrix`,
  `galerkinStiffness_continuousDecoupled3DBilin`, `decoupled1DMatrix`, `coupledUpperTriPart`,
  `isUnit_coupledUpperTriPart`, `coupledRightPrecond_mulVec_eq_iff`,
  `coupledRightPrecond_mulVec_mul_eq_iff`, `coupledUpperTriPart_mulVec_eq_iff`,
  `acceptableRhsSet`, `mem_acceptableRhsSet_of_zero_top_block`.
-/

public section
noncomputable section

namespace Papers.arxiv_2505_08491

open MeasureTheory
open scoped RealInnerProductSpace BoundedContinuousFunction Matrix

/-! ### 1. Slender Cylindrical Geometry and 3D Distance Parameter Space -/

section CylinderAndDistance

/-- Generalized cylinder of radius `ε` around `lam` on `(0, S)` orthogonal to `tau s`. -/
def generalizedCylinder (S : ℝ) (lam tau : ℝ → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∃ s ∈ Set.Ioo 0 S, ∃ w, ‖w‖ ≤ ε ∧ ⟪w, tau s⟫ = 0 ∧ x = lam s + w}
theorem generalizedCylinder_def (S : ℝ) (lam tau : ℝ → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) :
    generalizedCylinder S lam tau ε =
      {x | ∃ s ∈ Set.Ioo 0 S, ∃ w, ‖w‖ ≤ ε ∧ ⟪w, tau s⟫ = 0 ∧ x = lam s + w} := by rfl
@[simp, grind =] theorem mem_generalizedCylinder_iff {S : ℝ}
    {lam tau : ℝ → EuclideanSpace ℝ (Fin 3)} {ε : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ generalizedCylinder S lam tau ε ↔
      ∃ s ∈ Set.Ioo 0 S, ∃ w, ‖w‖ ≤ ε ∧ ⟪w, tau s⟫ = 0 ∧ x = lam s + w := by rfl

/-- For `ε ≥ 0`, `lam '' (0, S)` is contained in `generalizedCylinder S lam tau ε`. -/
theorem centerline_subset_generalizedCylinder {S : ℝ} (lam tau : ℝ → EuclideanSpace ℝ (Fin 3))
    {ε : ℝ} (hε : 0 ≤ ε) : lam '' Set.Ioo 0 S ⊆ generalizedCylinder S lam tau ε := by
  rintro x ⟨s, hs, rfl⟩
  exact ⟨s, hs, 0, by simpa only [norm_zero] using hε, inner_zero_left _, (add_zero _).symm⟩

/-- Every point of `generalizedCylinder S lam tau ε` has distance at most `ε` to `lam '' (0, S)`. -/
theorem infDist_le_of_mem_generalizedCylinder {S : ℝ} {lam tau : ℝ → EuclideanSpace ℝ (Fin 3)}
    {ε : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ generalizedCylinder S lam tau ε) :
    Metric.infDist x (lam '' Set.Ioo 0 S) ≤ ε := by
  rcases hx with ⟨s, hs, w, hw, -, rfl⟩
  exact (Metric.infDist_le_dist_of_mem (show lam s ∈ lam '' Set.Ioo 0 S from ⟨s, hs, rfl⟩)).trans
    (by simpa only [dist_self_add_left] using hw)

/-- Multi-branch slender domain $\Sigma = \bigcup_i \Sigma_i$ formed by a family of generalized
cylinders of common radius `ε`. -/
def generalizedCylinderUnion {ι : Type*} (S : ι → ℝ)
    (lam tau : ι → ℝ → EuclideanSpace ℝ (Fin 3)) (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ i : ι, generalizedCylinder (S i) (lam i) (tau i) ε

/-- Every point of `generalizedCylinderUnion S lam tau ε` lies within distance `ε` of the combined
1D metric-graph centerline $\Lambda = \bigcup_i \lambda_i((0, S_i))$. -/
theorem infDist_le_of_mem_generalizedCylinderUnion {ι : Type*} {S : ι → ℝ}
    {lam tau : ι → ℝ → EuclideanSpace ℝ (Fin 3)} {ε : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ generalizedCylinderUnion S lam tau ε) :
    Metric.infDist x (⋃ i : ι, lam i '' Set.Ioo 0 (S i)) ≤ ε := by
  rcases Set.mem_iUnion.mp hx with ⟨i, hxi⟩
  rcases mem_generalizedCylinder_iff.mp hxi with ⟨s, hs, w, hw, -, rfl⟩
  have hmem : lam i s ∈ ⋃ j : ι, lam j '' Set.Ioo 0 (S j) := Set.mem_iUnion.mpr ⟨i, s, hs, rfl⟩
  exact (Metric.infDist_le_dist_of_mem hmem).trans (by simpa only [dist_self_add_left] using hw)

variable {E : Type*} [MetricSpace E]

/-- Continuous distance function `Ω → ℝ` sending `x ∈ Ω` to `Metric.infDist x.1 Λ`. -/
def graphDistMap (Ω Λ : Set E) : C(Ω, ℝ) :=
  ⟨fun x ↦ Metric.infDist x.1 Λ, (Metric.continuous_infDist_pt Λ).comp continuous_subtype_val⟩
@[simp, grind =] theorem graphDistMap_apply (Ω Λ : Set E) (x : Ω) :
    graphDistMap Ω Λ x = Metric.infDist x.1 Λ := by rfl

private lemma dist_graphDistMap_le_diam {Ω : Set E} (hΩ : Bornology.IsBounded Ω) (Λ : Set E)
    (x y : Ω) : dist (graphDistMap Ω Λ x) (graphDistMap Ω Λ y) ≤ Metric.diam Ω := by
  have hlip : dist (Metric.infDist x.1 Λ) (Metric.infDist y.1 Λ) ≤ dist x.1 y.1 := by
    simpa only [NNReal.coe_one, one_mul] using (Metric.lipschitz_infDist_pt Λ).dist_le_mul x.1 y.1
  exact hlip.trans (Metric.dist_le_diam_of_mem hΩ x.2 y.2)

/-- Bounded continuous distance function `Ω →ᵇ ℝ` associated with `Λ` on bounded `Ω`. -/
def graphDistBCF (Ω : Set E) (hΩ : Bornology.IsBounded Ω) (Λ : Set E) : Ω →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound (graphDistMap Ω Λ) (Metric.diam Ω)
    (dist_graphDistMap_le_diam hΩ Λ)
@[simp, grind =] theorem graphDistBCF_apply (Ω : Set E) (hΩ : Bornology.IsBounded Ω) (Λ : Set E)
    (x : Ω) : graphDistBCF Ω hΩ Λ x = Metric.infDist x.1 Λ := by rfl

/-- Parameter space `𝒫 = {d(Λ) : Λ ∈ G} ⊆ (Ω →ᵇ ℝ)` with the supremum-norm metric topology. -/
def distanceParamSpace (Ω : Set E) (hΩ : Bornology.IsBounded Ω) (G : Set (Set E)) : Set (Ω →ᵇ ℝ) :=
  graphDistBCF Ω hΩ '' G
theorem distanceParamSpace_def (Ω : Set E) (hΩ : Bornology.IsBounded Ω) (G : Set (Set E)) :
    distanceParamSpace Ω hΩ G = graphDistBCF Ω hΩ '' G := by rfl
@[simp, grind =] theorem mem_distanceParamSpace_iff {Ω : Set E} {hΩ : Bornology.IsBounded Ω}
    {G : Set (Set E)} {μ : Ω →ᵇ ℝ} :
    μ ∈ distanceParamSpace Ω hΩ G ↔ ∃ Λ ∈ G, graphDistBCF Ω hΩ Λ = μ := by rfl

/-- Nonempty closed subsets `Λ₁, Λ₂ ⊆ Ω` are uniquely determined by `graphDistMap Ω Λᵢ`. -/
theorem graphDistMap_eq_iff_eq {Ω Λ₁ Λ₂ : Set E} (h₁Ω : Λ₁ ⊆ Ω) (h₂Ω : Λ₂ ⊆ Ω)
    (hc₁ : IsClosed Λ₁) (hc₂ : IsClosed Λ₂) (hne₁ : Λ₁.Nonempty) (hne₂ : Λ₂.Nonempty) :
    graphDistMap Ω Λ₁ = graphDistMap Ω Λ₂ ↔ Λ₁ = Λ₂ := by
  refine ⟨fun h ↦ Set.Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_), fun h ↦ h ▸ rfl⟩
  · have heval := DFunLike.congr_fun h ⟨x, h₁Ω hx⟩
    exact (hc₂.mem_iff_infDist_zero hne₂).mpr
      (by simpa only [graphDistMap_apply, Metric.infDist_zero_of_mem hx] using heval.symm)
  · have heval := DFunLike.congr_fun h ⟨x, h₂Ω hx⟩
    exact (hc₁.mem_iff_infDist_zero hne₁).mpr
      (by simpa only [graphDistMap_apply, Metric.infDist_zero_of_mem hx] using heval)

/-- Nonempty closed subsets `Λ₁, Λ₂ ⊆ Ω` are uniquely determined by `graphDistBCF Ω hΩ Λᵢ`. -/
theorem graphDistBCF_eq_iff_eq {Ω : Set E} (hΩ : Bornology.IsBounded Ω) {Λ₁ Λ₂ : Set E}
    (h₁Ω : Λ₁ ⊆ Ω) (h₂Ω : Λ₂ ⊆ Ω) (hc₁ : IsClosed Λ₁) (hc₂ : IsClosed Λ₂)
    (hne₁ : Λ₁.Nonempty) (hne₂ : Λ₂.Nonempty) :
    graphDistBCF Ω hΩ Λ₁ = graphDistBCF Ω hΩ Λ₂ ↔ Λ₁ = Λ₂ := by
  rw [← graphDistMap_eq_iff_eq h₁Ω h₂Ω hc₁ hc₂ hne₁ hne₂]
  exact ⟨fun h ↦ ContinuousMap.ext fun x ↦ DFunLike.congr_fun h x,
    fun h ↦ BoundedContinuousFunction.ext fun x ↦ DFunLike.congr_fun h x⟩

/-- Supremum-distance Hausdorff Lipschitz bound for `graphDistBCF` on nonempty bounded sets. -/
theorem dist_graphDistBCF_le_hausdorffDist {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Λ₁ Λ₂ : Set E} (hne₁ : Λ₁.Nonempty) (hne₂ : Λ₂.Nonempty)
    (hb₁ : Bornology.IsBounded Λ₁) (hb₂ : Bornology.IsBounded Λ₂) :
    dist (graphDistBCF Ω hΩ Λ₁) (graphDistBCF Ω hΩ Λ₂) ≤ Metric.hausdorffDist Λ₁ Λ₂ := by
  have hfin₁₂ := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne₁ hne₂ hb₁ hb₂
  have hfin₂₁ := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne₂ hne₁ hb₂ hb₁
  refine (BoundedContinuousFunction.dist_le Metric.hausdorffDist_nonneg).mpr fun x ↦ ?_
  rw [graphDistBCF_apply, graphDistBCF_apply, Real.dist_eq, abs_sub_le_iff]
  have hle₁ := Metric.infDist_le_infDist_add_hausdorffDist (x := x.1) hfin₂₁
  have hle₂ := Metric.infDist_le_infDist_add_hausdorffDist (x := x.1) hfin₁₂
  have hsym := Metric.hausdorffDist_comm (s := Λ₁) (t := Λ₂)
  exact ⟨by linarith, by linarith⟩

/-- Supremum-norm Hausdorff Lipschitz bound for `graphDistBCF` on nonempty bounded sets. -/
theorem norm_sub_graphDistBCF_le_hausdorffDist {Ω : Set E} (hΩ : Bornology.IsBounded Ω)
    {Λ₁ Λ₂ : Set E} (hne₁ : Λ₁.Nonempty) (hne₂ : Λ₂.Nonempty)
    (hb₁ : Bornology.IsBounded Λ₁) (hb₂ : Bornology.IsBounded Λ₂) :
    ‖graphDistBCF Ω hΩ Λ₁ - graphDistBCF Ω hΩ Λ₂‖ ≤ Metric.hausdorffDist Λ₁ Λ₂ := by
  rw [← dist_eq_norm]; exact dist_graphDistBCF_le_hausdorffDist hΩ hne₁ hne₂ hb₁ hb₂

/-- Nodal distance vector `d_h^μ ∈ ℝ^{n₀}` evaluating `Metric.infDist · Λ` at `nodes`. -/
def nodalDistVec {n₀ : ℕ} (nodes : Fin n₀ → E) (Λ : Set E) : EuclideanSpace ℝ (Fin n₀) :=
  WithLp.toLp 2 fun i ↦ Metric.infDist (nodes i) Λ
@[simp, grind =] theorem nodalDistVec_apply {n₀ : ℕ} (nodes : Fin n₀ → E) (Λ : Set E) (i : Fin n₀) :
    nodalDistVec nodes Λ i = Metric.infDist (nodes i) Λ := by rfl

/-- Discrete finite-dimensional parameter space `𝒫_h = {d_h^μ : Λ ∈ G} ⊆ ℝ^{n₀}`. -/
def discreteDistanceParamSpace {n₀ : ℕ} (nodes : Fin n₀ → E) (G : Set (Set E)) :
    Set (EuclideanSpace ℝ (Fin n₀)) := nodalDistVec nodes '' G
@[simp, grind =] theorem mem_discreteDistanceParamSpace_iff {n₀ : ℕ} {nodes : Fin n₀ → E}
    {G : Set (Set E)} {d : EuclideanSpace ℝ (Fin n₀)} :
    d ∈ discreteDistanceParamSpace nodes G ↔ ∃ Λ ∈ G, nodalDistVec nodes Λ = d := by rfl

end CylinderAndDistance

/-! ### 2. Mixed-Dimensional Variational Formulation, Weighted $L^2$ Forms, and Coercivity -/

section VariationalFormulation

section NormedCoupling
variable {V_Ω V_Λ H_Λ : Type*} [SeminormedAddCommGroup V_Ω] [NormedSpace ℝ V_Ω]
  [SeminormedAddCommGroup V_Λ] [NormedSpace ℝ V_Λ]
  [NormedAddCommGroup H_Λ] [InnerProductSpace ℝ H_Λ]

/-- Continuous linear interface jump operator `(u_Ω, u_Λ) ↦ T_Λ u_Ω - ι_Λ u_Λ`. -/
def interfaceJumpOp (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) :
    WithLp 2 (V_Ω × V_Λ) →L[ℝ] H_Λ :=
  TΛ.comp (WithLp.fstL 2 ℝ V_Ω V_Λ) - ιΛ.comp (WithLp.sndL 2 ℝ V_Ω V_Λ)
@[simp, grind =] theorem interfaceJumpOp_apply (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ)
    (u : WithLp 2 (V_Ω × V_Λ)) : interfaceJumpOp TΛ ιΛ u = TΛ u.fst - ιΛ u.snd := by rfl

/-- Coupled 3D-1D continuous bilinear form on `WithLp 2 (V_Ω × V_Λ)` evaluating to
`aΩ u₁ v₁ + aΛ u₂ v₂ + 2π ε ⟪TΛ u₁ - ιΛ u₂, TΛ v₁ - ιΛ v₂⟫`. -/
def mixedDimBilin (aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ) (aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ε : ℝ) :
    WithLp 2 (V_Ω × V_Λ) →L[ℝ] WithLp 2 (V_Ω × V_Λ) →L[ℝ] ℝ :=
  aΩ.bilinearComp (WithLp.fstL 2 ℝ V_Ω V_Λ) (WithLp.fstL 2 ℝ V_Ω V_Λ) +
    aΛ.bilinearComp (WithLp.sndL 2 ℝ V_Ω V_Λ) (WithLp.sndL 2 ℝ V_Ω V_Λ) +
    (2 * Real.pi * ε) •
      ((innerSL ℝ).bilinearComp (interfaceJumpOp TΛ ιΛ) (interfaceJumpOp TΛ ιΛ) :
        WithLp 2 (V_Ω × V_Λ) →L[ℝ] WithLp 2 (V_Ω × V_Λ) →L[ℝ] ℝ)
@[simp, grind =] theorem mixedDimBilin_apply (aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ)
    (aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ) (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ε : ℝ)
    (u v : WithLp 2 (V_Ω × V_Λ)) :
    mixedDimBilin aΩ aΛ TΛ ιΛ ε u v = aΩ u.fst v.fst + aΛ u.snd v.snd +
      2 * Real.pi * ε * ⟪TΛ u.fst - ιΛ u.snd, TΛ v.fst - ιΛ v.snd⟫ := by
  simp only [mixedDimBilin, add_apply, smul_apply, ContinuousLinearMap.bilinearComp_apply,
    WithLp.fstL_apply, WithLp.sndL_apply, interfaceJumpOp_apply, innerSL_apply_apply, smul_eq_mul]

/-- Symmetry of `mixedDimBilin` when `aΩ` and `aΛ` are symmetric. -/
theorem mixedDimBilin_symm {aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ} {aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ}
    (hsymΩ : ∀ u v : V_Ω, aΩ u v = aΩ v u) (hsymΛ : ∀ u v : V_Λ, aΛ u v = aΛ v u)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ε : ℝ) (u v : WithLp 2 (V_Ω × V_Λ)) :
    mixedDimBilin aΩ aΛ TΛ ιΛ ε u v = mixedDimBilin aΩ aΛ TΛ ιΛ ε v u := by
  rw [mixedDimBilin_apply, mixedDimBilin_apply, hsymΩ, hsymΛ, real_inner_comm]

/-- Coercivity lower bound `min αΩ αΛ * ‖z‖ ^ 2 ≤ mixedDimBilin aΩ aΛ TΛ ιΛ ε z z` for `ε ≥ 0`. -/
theorem mixedDimBilin_coercive_bound {aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ} {aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ}
    {αΩ αΛ ε : ℝ} (hcoerΩ : ∀ u : V_Ω, αΩ * ‖u‖ ^ 2 ≤ aΩ u u)
    (hcoerΛ : ∀ w : V_Λ, αΛ * ‖w‖ ^ 2 ≤ aΛ w w) (hε : 0 ≤ ε)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (z : WithLp 2 (V_Ω × V_Λ)) :
    min αΩ αΛ * ‖z‖ ^ 2 ≤ mixedDimBilin aΩ aΛ TΛ ιΛ ε z z := by
  have hpen : 0 ≤ 2 * Real.pi * ε * ⟪TΛ z.fst - ιΛ z.snd, TΛ z.fst - ιΛ z.snd⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hε) (sq_nonneg _)
  have h1 := (mul_le_mul_of_nonneg_right (min_le_left αΩ αΛ) (sq_nonneg _)).trans (hcoerΩ z.fst)
  have h2 := (mul_le_mul_of_nonneg_right (min_le_right αΩ αΛ) (sq_nonneg _)).trans (hcoerΛ z.snd)
  rw [mixedDimBilin_apply, WithLp.prod_norm_sq_eq_of_L2, mul_add]; linarith

/-- Coercivity (`IsCoercive`) of `mixedDimBilin` when `0 < αΩ`, `0 < αΛ`, and `0 ≤ ε`. -/
theorem isCoercive_mixedDimBilin {aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ} {aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ}
    {αΩ αΛ ε : ℝ} (hαΩ : 0 < αΩ) (hcoerΩ : ∀ u : V_Ω, αΩ * ‖u‖ ^ 2 ≤ aΩ u u)
    (hαΛ : 0 < αΛ) (hcoerΛ : ∀ w : V_Λ, αΛ * ‖w‖ ^ 2 ≤ aΛ w w) (hε : 0 ≤ ε)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) : IsCoercive (mixedDimBilin aΩ aΛ TΛ ιΛ ε) :=
  ⟨min αΩ αΛ, lt_min hαΩ hαΛ, fun z ↦ by
    simpa only [mul_assoc, ← sq] using mixedDimBilin_coercive_bound hcoerΩ hcoerΛ hε TΛ ιΛ z⟩

/-- Continuous decoupled 3D metric-perturbed bilinear form
`u, v ↦ aΩ u v + 2π ε ⟪TΛ u, TΛ v⟫`. -/
def continuousDecoupled3DBilin (aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ) (TΛ : V_Ω →L[ℝ] H_Λ) (ε : ℝ) :
    V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ :=
  aΩ + (2 * Real.pi * ε) • ((innerSL ℝ).bilinearComp TΛ TΛ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ)

@[simp, grind =]
theorem continuousDecoupled3DBilin_apply (aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ) (TΛ : V_Ω →L[ℝ] H_Λ)
    (ε : ℝ) (u v : V_Ω) :
    continuousDecoupled3DBilin aΩ TΛ ε u v = aΩ u v + 2 * Real.pi * ε * ⟪TΛ u, TΛ v⟫ := by
  simp [continuousDecoupled3DBilin]

/-- Coercivity (`IsCoercive`) of `continuousDecoupled3DBilin` when `0 < αΩ` and `0 ≤ ε`. -/
theorem isCoercive_continuousDecoupled3DBilin {aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ} {αΩ ε : ℝ}
    (hαΩ : 0 < αΩ) (hcoerΩ : ∀ u : V_Ω, αΩ * ‖u‖ ^ 2 ≤ aΩ u u) (hε : 0 ≤ ε)
    (TΛ : V_Ω →L[ℝ] H_Λ) : IsCoercive (continuousDecoupled3DBilin aΩ TΛ ε) := by
  refine ⟨αΩ, hαΩ, fun u ↦ ?_⟩
  have hpen : 0 ≤ 2 * Real.pi * ε * ⟪TΛ u, TΛ u⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hε) (sq_nonneg _)
  have h1 : αΩ * ‖u‖ * ‖u‖ ≤ aΩ u u := by simpa only [mul_assoc, ← sq] using hcoerΩ u
  rw [continuousDecoupled3DBilin_apply]; linarith

end NormedCoupling

section HilbertWellPosedness
variable {V_Ω V_Λ H_Λ : Type*} [NormedAddCommGroup V_Ω] [InnerProductSpace ℝ V_Ω]
  [NormedAddCommGroup V_Λ] [InnerProductSpace ℝ V_Λ]
  [NormedAddCommGroup H_Λ] [InnerProductSpace ℝ H_Λ]

/-- Unique existence of the weak solution `u ∈ WithLp 2 (V_Ω × V_Λ)` on complete Hilbert spaces
(representing the translated mixed-dimensional space `H¹(Ω) × H¹_{0, ∂Λ_D}(Λ)`). -/
theorem existsUnique_mixedDim_weak_solution [CompleteSpace V_Ω] [CompleteSpace V_Λ]
    {aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ} {aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ} {αΩ αΛ ε : ℝ}
    (hαΩ : 0 < αΩ) (hcoerΩ : ∀ u : V_Ω, αΩ * ‖u‖ ^ 2 ≤ aΩ u u)
    (hαΛ : 0 < αΛ) (hcoerΛ : ∀ w : V_Λ, αΛ * ‖w‖ ^ 2 ≤ aΛ w w) (hε : 0 ≤ ε)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (F : StrongDual ℝ (WithLp 2 (V_Ω × V_Λ))) :
    ∃! u : WithLp 2 (V_Ω × V_Λ), ∀ v, mixedDimBilin aΩ aΛ TΛ ιΛ ε u v = F v :=
  (isCoercive_mixedDimBilin hαΩ hcoerΩ hαΛ hcoerΛ hε TΛ ιΛ).existsUnique_forall_eq F

/-- Unique existence of the conforming Galerkin approximation on any complete subspace `W_h`. -/
theorem existsUnique_mixedDim_galerkin_solution
    {aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ} {aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ} {αΩ αΛ ε : ℝ}
    (hαΩ : 0 < αΩ) (hcoerΩ : ∀ u : V_Ω, αΩ * ‖u‖ ^ 2 ≤ aΩ u u)
    (hαΛ : 0 < αΛ) (hcoerΛ : ∀ w : V_Λ, αΛ * ‖w‖ ^ 2 ≤ aΛ w w) (hε : 0 ≤ ε)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (W_h : Submodule ℝ (WithLp 2 (V_Ω × V_Λ)))
    [CompleteSpace W_h] (F : StrongDual ℝ (WithLp 2 (V_Ω × V_Λ))) :
    ∃! u_h : WithLp 2 (V_Ω × V_Λ), u_h ∈ W_h ∧
      ∀ v_h ∈ W_h, mixedDimBilin aΩ aΛ TΛ ιΛ ε u_h v_h = F v_h :=
  (isCoercive_mixedDimBilin hαΩ hcoerΩ hαΛ hcoerΛ hε TΛ ιΛ).existsUnique_mem_forall_eq W_h F

/-- Product finite-element Galerkin well-posedness on `coupledSubmodule V_hΩ V_hΛ`. -/
theorem existsUnique_mixedDim_product_galerkin_solution
    {aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ} {aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ} {αΩ αΛ ε : ℝ}
    (hαΩ : 0 < αΩ) (hcoerΩ : ∀ u : V_Ω, αΩ * ‖u‖ ^ 2 ≤ aΩ u u)
    (hαΛ : 0 < αΛ) (hcoerΛ : ∀ w : V_Λ, αΛ * ‖w‖ ^ 2 ≤ aΛ w w) (hε : 0 ≤ ε)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (V_hΩ : Submodule ℝ V_Ω) (V_hΛ : Submodule ℝ V_Λ)
    [CompleteSpace (ContinuousLinearMap.coupledSubmodule V_hΩ V_hΛ)]
    (F : StrongDual ℝ (WithLp 2 (V_Ω × V_Λ))) :
    ∃! u_h : WithLp 2 (V_Ω × V_Λ), u_h ∈ ContinuousLinearMap.coupledSubmodule V_hΩ V_hΛ ∧
      ∀ v_h ∈ ContinuousLinearMap.coupledSubmodule V_hΩ V_hΛ,
        mixedDimBilin aΩ aΛ TΛ ιΛ ε u_h v_h = F v_h :=
  existsUnique_mixedDim_galerkin_solution hαΩ hcoerΩ hαΛ hcoerΛ hε TΛ ιΛ
    (ContinuousLinearMap.coupledSubmodule V_hΩ V_hΛ) F

end HilbertWellPosedness

section WeightedL2Instantiation
open TauCeti
open scoped ENNReal NNReal TopologicalSpace
variable {X_Ω X_Λ : Type*} [MeasurableSpace X_Ω] [MeasurableSpace X_Λ]
  {V_Ω V_Λ : Type*} [SeminormedAddCommGroup V_Ω] [NormedSpace ℝ V_Ω]
  [SeminormedAddCommGroup V_Λ] [NormedSpace ℝ V_Λ]

/-- Three-dimensional elliptic-reaction bilinear form on `(X_Ω, μΩ)`. -/
def ellipticReactionBilin {μΩ : Measure X_Ω}
    (gradΩ : V_Ω →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 μΩ) (valΩ : V_Ω →L[ℝ] Lp ℝ 2 μΩ)
    (kΩ σΩ : ℝ) : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ :=
  kΩ • (innerSL ℝ : Lp (EuclideanSpace ℝ (Fin 3)) 2 μΩ →L[ℝ] _ →L[ℝ] ℝ).bilinearComp gradΩ gradΩ +
    σΩ • (innerSL ℝ : Lp ℝ 2 μΩ →L[ℝ] Lp ℝ 2 μΩ →L[ℝ] ℝ).bilinearComp valΩ valΩ

/-- Integral representation of `ellipticReactionBilin` on `(X_Ω, μΩ)`. -/
theorem ellipticReactionBilin_eq_integral {μΩ : Measure X_Ω}
    (gradΩ : V_Ω →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3)) 2 μΩ) (valΩ : V_Ω →L[ℝ] Lp ℝ 2 μΩ)
    (kΩ σΩ : ℝ) (u v : V_Ω) : ellipticReactionBilin gradΩ valΩ kΩ σΩ u v =
      kΩ * (∫ x, ⟪gradΩ u x, gradΩ v x⟫ ∂μΩ) + σΩ * (∫ x, valΩ u x * valΩ v x ∂μΩ) := by
  simp only [ellipticReactionBilin, add_apply, smul_apply, ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply_apply, smul_eq_mul, L2.inner_def, RCLike.inner_apply, conj_trivial,
    mul_comm (valΩ u _)]

/-- One-dimensional cross-section-weighted arc-length diffusion bilinear form on `(X_Λ, μD)`. -/
def arcDiffusionBilin {μD : Measure X_Λ} (arcDeriv : V_Λ →L[ℝ] Lp ℝ 2 μD) (kΛ : ℝ) :
    V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ :=
  kΛ • (innerSL ℝ : Lp ℝ 2 μD →L[ℝ] Lp ℝ 2 μD →L[ℝ] ℝ).bilinearComp arcDeriv arcDeriv

/-- Integral representation of `arcDiffusionBilin` with respect to `μD`. -/
theorem arcDiffusionBilin_eq_integral {μD : Measure X_Λ} (arcDeriv : V_Λ →L[ℝ] Lp ℝ 2 μD)
    (kΛ : ℝ) (u v : V_Λ) :
    arcDiffusionBilin arcDeriv kΛ u v = kΛ * ∫ s, arcDeriv u s * arcDeriv v s ∂μD := by
  simp only [arcDiffusionBilin, smul_apply, ContinuousLinearMap.bilinearComp_apply,
    innerSL_apply_apply, smul_eq_mul, L2.inner_def, RCLike.inner_apply, conj_trivial,
    mul_comm (arcDeriv u _)]

/-- Integral representation of `mixedDimBilin` when the interface space is `Lp ℝ 2 μdD`. -/
theorem mixedDimBilin_lp_coupling_eq_integral {μdD : Measure X_Λ}
    (aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ) (aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ)
    (TΛ : V_Ω →L[ℝ] Lp ℝ 2 μdD) (ιΛ : V_Λ →L[ℝ] Lp ℝ 2 μdD) (ε : ℝ)
    (u v : WithLp 2 (V_Ω × V_Λ)) : mixedDimBilin aΩ aΛ TΛ ιΛ ε u v = aΩ u.fst v.fst +
      aΛ u.snd v.snd +
      2 * Real.pi * ε * ∫ s, (TΛ u.fst - ιΛ u.snd) s * (TΛ v.fst - ιΛ v.snd) s ∂μdD := by
  simp only [mixedDimBilin_apply, L2.inner_def, RCLike.inner_apply, conj_trivial,
    mul_comm ((TΛ u.fst - ιΛ u.snd) _)]

section SobolevAndStrongForm
open scoped Papers.arxiv_2505_08491

/-- Genuine 3D Sobolev elliptic-reaction bilinear form
$a_\Omega(u, v) = (k_\Omega \nabla u, \nabla v)_\Omega + (\sigma_\Omega u, v)_\Omega$
(`preprint.tex`, Eq. (3)) using `TauCeti.W1p.gradientL` and `TauCeti.W1p.valueL`. -/
def sobolevEllipticReactionBilin (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (kΩ σΩ : ℝ) : H1Space Ω →L[ℝ] H1Space Ω →L[ℝ] ℝ :=
  ellipticReactionBilin W1p.gradientL W1p.valueL kΩ σΩ

/-- Explicit coercivity of `sobolevEllipticReactionBilin` on $H^1(\Omega)$ with constant
$\min(k_\Omega, \sigma_\Omega)$ for positive $k_\Omega, \sigma_\Omega$. -/
theorem sobolevEllipticReactionBilin_coercive
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) {kΩ σΩ : ℝ}
    (_hk : 0 < kΩ) (_hσ : 0 < σΩ) (u : H1Space Ω) :
    min kΩ σΩ * ‖u‖ ^ 2 ≤ sobolevEllipticReactionBilin Ω kΩ σΩ u u := by
  have hsq : ‖u‖ ^ 2 = ‖W1p.value u‖ ^ 2 + ‖W1p.gradient u‖ ^ 2 :=
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  simp only [sobolevEllipticReactionBilin, ellipticReactionBilin, add_apply, smul_apply,
    ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, W1p.gradientL_apply,
    W1p.valueL_apply, real_inner_self_eq_norm_sq, smul_eq_mul]
  have h1 : min kΩ σΩ * ‖W1p.gradient u‖ ^ 2 ≤ kΩ * ‖W1p.gradient u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h2 : min kΩ σΩ * ‖W1p.value u‖ ^ 2 ≤ σΩ * ‖W1p.value u‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  rw [hsq, mul_add]
  linarith

/-- Genuine 1D Sobolev arc-diffusion bilinear form on any closed Dirichlet subspace
`h1DirichletZeroSubmodule hS dirLeft dirRight`. -/
def sobolevArcDiffusionBilin {S : ℝ} (hS : 0 < S) (dirLeft dirRight : Bool) (kΛ : ℝ) :
    h1DirichletZeroSubmodule hS dirLeft dirRight →L[ℝ]
      h1DirichletZeroSubmodule hS dirLeft dirRight →L[ℝ] ℝ :=
  arcDiffusionBilin
    (W1p.gradientL.comp (h1DirichletZeroSubmodule hS dirLeft dirRight).subtypeL) kΛ

/-- Poincaré coercivity of `sobolevArcDiffusionBilin` on $H^1_{0, \partial\Lambda_D}(0, S)$ when
`kΛ > 0` and $\partial\Lambda_D \ne \emptyset$: coercivity constant `kΛ / (S ^ 2 + 1)`. -/
theorem sobolevArcDiffusionBilin_coercive {S : ℝ} (hS : 0 < S) {dirLeft dirRight : Bool}
    (hD : dirLeft = true ∨ dirRight = true) {kΛ : ℝ} (hk : 0 < kΛ)
    (w : h1DirichletZeroSubmodule hS dirLeft dirRight) :
    (kΛ / (S ^ 2 + 1)) * ‖w‖ ^ 2 ≤ sobolevArcDiffusionBilin hS dirLeft dirRight kΛ w w := by
  have hpoin := sobolev_interval_poincare hS hD w.2
  have hsq : ‖(w : W1p volume (intervalOpens S) 2)‖ ^ 2 =
      ‖W1p.value (w : W1p volume (intervalOpens S) 2)‖ ^ 2 +
        ‖W1p.gradient (w : W1p volume (intervalOpens S) 2)‖ ^ 2 :=
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq w.1
  have hval_sq : ‖W1p.value (w : W1p volume (intervalOpens S) 2)‖ ^ 2 ≤
      S ^ 2 * ‖W1p.gradient (w : W1p volume (intervalOpens S) 2)‖ ^ 2 := by
    calc ‖W1p.value (w : W1p volume (intervalOpens S) 2)‖ ^ 2
        ≤ (S * ‖W1p.gradient (w : W1p volume (intervalOpens S) 2)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hpoin 2
      _ = S ^ 2 * ‖W1p.gradient (w : W1p volume (intervalOpens S) 2)‖ ^ 2 := by ring
  have hnorm_le : ‖w‖ ^ 2 ≤
      (S ^ 2 + 1) * ‖W1p.gradient (w : W1p volume (intervalOpens S) 2)‖ ^ 2 := by
    change ‖(w : W1p volume (intervalOpens S) 2)‖ ^ 2 ≤ _
    rw [hsq]
    linarith
  have hden : 0 < S ^ 2 + 1 := by positivity
  have hdiv : ‖w‖ ^ 2 / (S ^ 2 + 1) ≤ ‖W1p.gradient (w : W1p volume (intervalOpens S) 2)‖ ^ 2 :=
    (div_le_iff₀ hden).mpr (by linarith)
  simp only [sobolevArcDiffusionBilin, arcDiffusionBilin, smul_apply,
    ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.comp_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype, W1p.gradientL_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, smul_eq_mul]
  calc (kΛ / (S ^ 2 + 1)) * ‖w‖ ^ 2
      = kΛ * (‖w‖ ^ 2 / (S ^ 2 + 1)) := by ring
    _ ≤ kΛ * ‖W1p.gradient (w : W1p volume (intervalOpens S) 2)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hdiv hk.le

/-- **Full genuine Sobolev well-posedness for the homogeneous mixed-dimensional weak problem**
(`preprint.tex`, Eq. (2)–(4)) on $H^1(\Omega) \times H^1_{0, \partial\Lambda_D}(0, S)$ with
distributional weak gradients and the genuine Lipschitz trace-average operator
`sobolevTraceAvgOp`. -/
theorem existsUnique_sobolev_mixedDim_weak_solution
    {Ω D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hD_le : D ≤ Ω) {D' : TopologicalSpace.Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))}
    (hD'eq : (D' : Set _) = e3ToProd.symm.toAffineIsometryEquiv ⁻¹' (D : Set _)) {L : ℝ≥0}
    (hD'lip : (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).IsLipschitzDomainWith L)
    (hD'bd : Bornology.IsBounded (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))))
    {S : ℝ} (hS : 0 < S) {dirLeft dirRight : Bool} (hD : dirLeft = true ∨ dirRight = true)
    {kΩ σΩ kΛ ε : ℝ} (hkΩ : 0 < kΩ) (hσΩ : 0 < σΩ) (hkΛ : 0 < kΛ) (hε : 0 ≤ ε)
    (F : StrongDual ℝ (WithLp 2 (H1Space Ω × h1DirichletZeroSubmodule hS dirLeft dirRight))) :
    let _ : IsFiniteMeasure (frontierSurfaceMeasure D') :=
      isFiniteMeasure_frontierSurfaceMeasure hD'lip hD'bd
    let _ : IsFiniteMeasure (pushforwardPerimeterMeasure D') :=
      Measure.isFiniteMeasure_map _ _
    let aΩ := sobolevEllipticReactionBilin Ω kΩ σΩ
    let aΛ := sobolevArcDiffusionBilin hS dirLeft dirRight kΛ
    let TΛ := sobolevTraceAvgOp hD_le hD'eq hD'lip hD'bd
    let ιΛ := (h1IntervalToLp hS (pushforwardPerimeterMeasure D')).comp
      (h1DirichletZeroSubmodule hS dirLeft dirRight).subtypeL
    IsCoercive (mixedDimBilin aΩ aΛ TΛ ιΛ ε) ∧
      ∃! u : WithLp 2 (H1Space Ω × h1DirichletZeroSubmodule hS dirLeft dirRight),
        ∀ v, mixedDimBilin aΩ aΛ TΛ ιΛ ε u v = F v := by
  have : IsFiniteMeasure (frontierSurfaceMeasure D') :=
    isFiniteMeasure_frontierSurfaceMeasure hD'lip hD'bd
  have : IsFiniteMeasure (pushforwardPerimeterMeasure D') := Measure.isFiniteMeasure_map _ _
  let aΩ := sobolevEllipticReactionBilin Ω kΩ σΩ
  let aΛ := sobolevArcDiffusionBilin hS dirLeft dirRight kΛ
  let TΛ := sobolevTraceAvgOp hD_le hD'eq hD'lip hD'bd
  let ιΛ := (h1IntervalToLp hS (pushforwardPerimeterMeasure D')).comp
    (h1DirichletZeroSubmodule hS dirLeft dirRight).subtypeL
  refine ⟨isCoercive_mixedDimBilin (lt_min hkΩ hσΩ)
      (sobolevEllipticReactionBilin_coercive Ω hkΩ hσΩ) (div_pos hkΛ (by positivity))
      (sobolevArcDiffusionBilin_coercive hS hD hkΛ) hε TΛ ιΛ,
    existsUnique_mixedDim_weak_solution (lt_min hkΩ hσΩ)
      (sobolevEllipticReactionBilin_coercive Ω hkΩ hσΩ) (div_pos hkΛ (by positivity))
      (sobolevArcDiffusionBilin_coercive hS hD hkΛ) hε TΛ ιΛ F⟩

private lemma sobolev_mixedDimBilin_incl
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {H_Λ : Type*} [NormedAddCommGroup H_Λ] [InnerProductSpace ℝ H_Λ]
    {S : ℝ} (hS : 0 < S) {dirLeft dirRight : Bool} {kΩ σΩ kΛ ε : ℝ}
    (TΛ : H1Space Ω →L[ℝ] H_Λ) (ιΛ : W1p volume (intervalOpens S) 2 →L[ℝ] H_Λ)
    (x y : WithLp 2 (H1Space Ω × h1DirichletZeroSubmodule hS dirLeft dirRight)) :
    let aΩ := sobolevEllipticReactionBilin Ω kΩ σΩ
    let aΛ :=
      arcDiffusionBilin (W1p.gradientL (mu := volume) (Omega := intervalOpens S) (p := 2)) kΛ
    let aΛ₀ := sobolevArcDiffusionBilin hS dirLeft dirRight kΛ
    let ιΛ₀ := ιΛ.comp (h1DirichletZeroSubmodule hS dirLeft dirRight).subtypeL
    mixedDimBilin aΩ aΛ TΛ ιΛ ε (WithLp.toLp 2 (x.fst, x.snd.1))
        (WithLp.toLp 2 (y.fst, y.snd.1)) =
      mixedDimBilin aΩ aΛ₀ TΛ ιΛ₀ ε x y := by
  intro aΩ aΛ aΛ₀ ιΛ₀
  have h1 := mixedDimBilin_apply aΩ aΛ TΛ ιΛ ε
    (WithLp.toLp 2 (x.fst, x.snd.1)) (WithLp.toLp 2 (y.fst, y.snd.1))
  have h2 := mixedDimBilin_apply aΩ aΛ₀ TΛ ιΛ₀ ε x y
  have haΛ : aΛ x.snd.1 y.snd.1 = aΛ₀ x.snd y.snd := by
    dsimp only [aΛ, aΛ₀, sobolevArcDiffusionBilin]
    rw [arcDiffusionBilin_eq_integral, arcDiffusionBilin_eq_integral]
    rfl
  exact (h1.trans (congrArg (fun t : ℝ ↦ aΩ x.fst y.fst + t +
    2 * Real.pi * ε * ⟪TΛ x.fst - ιΛ x.snd.1, TΛ y.fst - ιΛ y.snd.1⟫) haΛ)).trans h2.symm

private def sobolevIncl {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {S : ℝ} (hS : 0 < S) (dirLeft dirRight : Bool) :
    WithLp 2 (H1Space Ω × h1DirichletZeroSubmodule hS dirLeft dirRight) →L[ℝ]
      WithLp 2 (H1Space Ω × W1p volume (intervalOpens S) 2) where
  toFun v := WithLp.toLp 2 (v.fst, v.snd.1)
  map_add' _ _ := by apply WithLp.ofLp_injective 2; rfl
  map_smul' _ _ := by apply WithLp.ofLp_injective 2; rfl
  cont := (WithLp.prod_continuous_toLp 2 _ _).comp ((WithLp.continuous_fst 2 _ _).prodMk
    (continuous_subtype_val.comp (WithLp.continuous_snd 2 _ _)))

private lemma sobolev_mixedDim_affine_sol
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {H_Λ : Type*} [NormedAddCommGroup H_Λ] [InnerProductSpace ℝ H_Λ]
    {S : ℝ} (hS : 0 < S) {dirLeft dirRight : Bool}
    {kΩ σΩ kΛ ε : ℝ} (TΛ : H1Space Ω →L[ℝ] H_Λ)
    (ιΛ : W1p volume (intervalOpens S) 2 →L[ℝ] H_Λ)
    (F : StrongDual ℝ (WithLp 2 (H1Space Ω × h1DirichletZeroSubmodule hS dirLeft dirRight)))
    [IsFiniteMeasure (volume.restrict (intervalOpens S : Set ℝ))]
    (u₀ : WithLp 2 (H1Space Ω × h1DirichletZeroSubmodule hS dirLeft dirRight))
    (hu₀ : ∀ v, mixedDimBilin (sobolevEllipticReactionBilin Ω kΩ σΩ)
      (sobolevArcDiffusionBilin hS dirLeft dirRight kΛ) TΛ
      (ιΛ.comp (h1DirichletZeroSubmodule hS dirLeft dirRight).subtypeL) ε u₀ v =
      (F - (mixedDimBilin (sobolevEllipticReactionBilin Ω kΩ σΩ)
        (arcDiffusionBilin W1p.gradientL kΛ) TΛ ιΛ ε
        (WithLp.toLp 2 ((0 : H1Space Ω), (W1p.const 1 : W1p volume (intervalOpens S) 2)))).comp
        (sobolevIncl hS dirLeft dirRight)) v) :
    let w1 : W1p volume (intervalOpens S) 2 := W1p.const 1
    let shift := WithLp.toLp 2 ((0 : H1Space Ω), w1)
    let u := sobolevIncl hS dirLeft dirRight u₀ + shift
    u.snd ∈ H1DirichletOneSet hS dirLeft dirRight ∧
    ∀ v : WithLp 2 (H1Space Ω × h1DirichletZeroSubmodule hS dirLeft dirRight),
      mixedDimBilin (sobolevEllipticReactionBilin Ω kΩ σΩ)
        (arcDiffusionBilin W1p.gradientL kΛ) TΛ ιΛ ε u (WithLp.toLp 2 (v.fst, v.snd.1)) = F v := by
  intro w1 shift u
  refine ⟨(mem_H1DirichletOneSet_iff_sub_const_one hS dirLeft dirRight _).mpr ?_, fun v ↦ ?_⟩
  · have hadd_snd : u.snd = u₀.snd.1 + w1 := rfl
    rw [hadd_snd, add_sub_cancel_right]
    exact u₀.snd.2
  · let aΩ := sobolevEllipticReactionBilin Ω kΩ σΩ
    let aΛ :=
      arcDiffusionBilin (W1p.gradientL (mu := volume) (Omega := intervalOpens S) (p := 2)) kΛ
    have hadd := map_add (mixedDimBilin aΩ aΛ TΛ ιΛ ε) (sobolevIncl hS dirLeft dirRight u₀) shift
    have haddv := congrArg (fun L : _ →L[ℝ] ℝ ↦ L (sobolevIncl hS dirLeft dirRight v)) hadd
    rw [add_apply] at haddv
    have hsame := (sobolev_mixedDimBilin_incl hS TΛ ιΛ u₀ v).trans (hu₀ v)
    have hfin := sub_add_cancel (F v)
      (mixedDimBilin aΩ aΛ TΛ ιΛ ε shift (sobolevIncl hS dirLeft dirRight v))
    exact haddv.trans ((congrArg
      (· + mixedDimBilin aΩ aΛ TΛ ιΛ ε shift (sobolevIncl hS dirLeft dirRight v)) hsame).trans
      hfin)

private lemma sobolev_mixedDim_affine_uniq
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {H_Λ : Type*} [NormedAddCommGroup H_Λ] [InnerProductSpace ℝ H_Λ]
    {S : ℝ} (hS : 0 < S) {dirLeft dirRight : Bool}
    {kΩ σΩ kΛ ε : ℝ} (TΛ : H1Space Ω →L[ℝ] H_Λ)
    (ιΛ : W1p volume (intervalOpens S) 2 →L[ℝ] H_Λ)
    (F : StrongDual ℝ (WithLp 2 (H1Space Ω × h1DirichletZeroSubmodule hS dirLeft dirRight)))
    [IsFiniteMeasure (volume.restrict (intervalOpens S : Set ℝ))]
    (u : WithLp 2 (H1Space Ω × W1p volume (intervalOpens S) 2))
    (hu_mem : u.snd ∈ H1DirichletOneSet hS dirLeft dirRight)
    (hu_eq : ∀ v : WithLp 2 (H1Space Ω × h1DirichletZeroSubmodule hS dirLeft dirRight),
      mixedDimBilin (sobolevEllipticReactionBilin Ω kΩ σΩ)
        (arcDiffusionBilin W1p.gradientL kΛ) TΛ ιΛ ε u (WithLp.toLp 2 (v.fst, v.snd.1)) = F v) :
    let w1 : W1p volume (intervalOpens S) 2 := W1p.const 1
    let shift := WithLp.toLp 2 ((0 : H1Space Ω), w1)
    let hu_sub : u.snd - w1 ∈ h1DirichletZeroSubmodule hS dirLeft dirRight :=
      (mem_H1DirichletOneSet_iff_sub_const_one hS dirLeft dirRight u.snd).mp hu_mem
    let u₀' : WithLp 2 (H1Space Ω × h1DirichletZeroSubmodule hS dirLeft dirRight) :=
      WithLp.toLp 2 (u.fst, ⟨u.snd - w1, hu_sub⟩)
    u = sobolevIncl hS dirLeft dirRight u₀' + shift ∧
    ∀ v, mixedDimBilin (sobolevEllipticReactionBilin Ω kΩ σΩ)
      (sobolevArcDiffusionBilin hS dirLeft dirRight kΛ) TΛ
      (ιΛ.comp (h1DirichletZeroSubmodule hS dirLeft dirRight).subtypeL) ε u₀' v =
      (F - (mixedDimBilin (sobolevEllipticReactionBilin Ω kΩ σΩ)
        (arcDiffusionBilin W1p.gradientL kΛ) TΛ ιΛ ε shift).comp
        (sobolevIncl hS dirLeft dirRight)) v := by
  intro w1 shift hu_sub u₀'
  let aΩ := sobolevEllipticReactionBilin Ω kΩ σΩ
  let aΛ := arcDiffusionBilin (W1p.gradientL (mu := volume) (Omega := intervalOpens S) (p := 2)) kΛ
  let incl := sobolevIncl (Ω := Ω) hS dirLeft dirRight
  have hsplit : u = incl u₀' + shift := by
    have hfst_rhs : (incl u₀' + shift).fst = u.fst :=
      ((congrArg Prod.fst (WithLp.ofLp_add 2 (incl u₀') shift)).trans
        (congrArg₂ (fun a b : H1Space Ω ↦ a + b) rfl rfl)).trans (add_zero u.fst)
    have hsnd_rhs : (incl u₀' + shift).snd = u.snd :=
      ((congrArg Prod.snd (WithLp.ofLp_add 2 (incl u₀') shift)).trans
        (congrArg₂ (fun a b : W1p volume (intervalOpens S) 2 ↦ a + b) rfl rfl)).trans
          (sub_add_cancel u.snd w1)
    exact WithLp.ofLp_injective 2 (Prod.ext hfst_rhs.symm hsnd_rhs.symm)
  refine ⟨hsplit, fun v ↦ ?_⟩
  refine (sobolev_mixedDimBilin_incl hS TΛ ιΛ u₀' v).symm.trans ?_
  have hsub := map_sub (mixedDimBilin aΩ aΛ TΛ ιΛ ε) u shift
  have hsubv := congrArg (fun L : _ →L[ℝ] ℝ ↦ L (incl v)) hsub
  rw [sub_apply] at hsubv
  have hincl_sub : incl u₀' = u - shift := eq_sub_of_add_eq hsplit.symm
  have h1 : mixedDimBilin aΩ aΛ TΛ ιΛ ε (incl u₀') (incl v) =
      mixedDimBilin aΩ aΛ TΛ ιΛ ε u (incl v) -
        mixedDimBilin aΩ aΛ TΛ ιΛ ε shift (incl v) :=
    (congrArg (fun z ↦ mixedDimBilin aΩ aΛ TΛ ιΛ ε z (incl v)) hincl_sub).trans hsubv
  exact h1.trans (congrArg (· - _) (hu_eq v))

private lemma existsUnique_sobolev_mixedDim_affine_aux
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {H_Λ : Type*} [NormedAddCommGroup H_Λ] [InnerProductSpace ℝ H_Λ]
    {S : ℝ} (hS : 0 < S) {dirLeft dirRight : Bool} (hD : dirLeft = true ∨ dirRight = true)
    {kΩ σΩ kΛ ε : ℝ} (hkΩ : 0 < kΩ) (hσΩ : 0 < σΩ) (hkΛ : 0 < kΛ) (hε : 0 ≤ ε)
    (TΛ : H1Space Ω →L[ℝ] H_Λ) (ιΛ : W1p volume (intervalOpens S) 2 →L[ℝ] H_Λ)
    (F : StrongDual ℝ (WithLp 2 (H1Space Ω × h1DirichletZeroSubmodule hS dirLeft dirRight))) :
    let aΩ := sobolevEllipticReactionBilin Ω kΩ σΩ
    let aΛ :=
      arcDiffusionBilin (W1p.gradientL (mu := volume) (Omega := intervalOpens S) (p := 2)) kΛ
    ∃! u : WithLp 2 (H1Space Ω × W1p volume (intervalOpens S) 2),
      u.snd ∈ H1DirichletOneSet hS dirLeft dirRight ∧
      ∀ v : WithLp 2 (H1Space Ω × h1DirichletZeroSubmodule hS dirLeft dirRight),
        mixedDimBilin aΩ aΛ TΛ ιΛ ε u (WithLp.toLp 2 (v.fst, v.snd.1)) = F v := by
  intro aΩ aΛ
  have : IsFiniteMeasure (volume.restrict (intervalOpens S : Set ℝ)) := ⟨by simp⟩
  let w1 : W1p volume (intervalOpens S) 2 := W1p.const 1
  let aΛ₀ := sobolevArcDiffusionBilin hS dirLeft dirRight kΛ
  let ιΛ₀ := ιΛ.comp (h1DirichletZeroSubmodule hS dirLeft dirRight).subtypeL
  let shift := WithLp.toLp 2 ((0 : H1Space Ω), w1)
  let F' := F - (mixedDimBilin aΩ aΛ TΛ ιΛ ε shift).comp (sobolevIncl hS dirLeft dirRight)
  obtain ⟨u₀, hu₀, hu₀_uniq⟩ := existsUnique_mixedDim_weak_solution (lt_min hkΩ hσΩ)
    (sobolevEllipticReactionBilin_coercive Ω hkΩ hσΩ) (div_pos hkΛ (by positivity))
    (sobolevArcDiffusionBilin_coercive hS hD hkΛ) hε TΛ ιΛ₀ F'
  refine ⟨sobolevIncl hS dirLeft dirRight u₀ + shift,
    sobolev_mixedDim_affine_sol hS TΛ ιΛ F u₀ hu₀, ?_⟩
  rintro u ⟨hu_mem, hu_eq⟩
  obtain ⟨hsplit, hu₀'⟩ := sobolev_mixedDim_affine_uniq hS TΛ ιΛ F u hu_mem hu_eq
  exact hsplit.trans (congrArg (fun z ↦ sobolevIncl hS dirLeft dirRight z + shift)
    (hu₀_uniq _ hu₀'))

/-- **Unique solvability on the translated affine solution manifold**
$V = H^1(\Omega) \times H^1_{\partial\Lambda_D}(0, S)$ (`u_Λ = 1` on `∂Λ_D`, `preprint.tex` Eq. 2)
for the genuine Sobolev weak formulation. -/
theorem existsUnique_sobolev_mixedDim_affine_solution
    {Ω D : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    (hD_le : D ≤ Ω) {D' : TopologicalSpace.Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))}
    (hD'eq : (D' : Set _) = e3ToProd.symm.toAffineIsometryEquiv ⁻¹' (D : Set _)) {L : ℝ≥0}
    (hD'lip : (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))).IsLipschitzDomainWith L)
    (hD'bd : Bornology.IsBounded (↑D' : Set (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))))
    {S : ℝ} (hS : 0 < S) {dirLeft dirRight : Bool} (hD : dirLeft = true ∨ dirRight = true)
    {kΩ σΩ kΛ ε : ℝ} (hkΩ : 0 < kΩ) (hσΩ : 0 < σΩ) (hkΛ : 0 < kΛ) (hε : 0 ≤ ε)
    (F : StrongDual ℝ (WithLp 2 (H1Space Ω × h1DirichletZeroSubmodule hS dirLeft dirRight))) :
    let _ : IsFiniteMeasure (frontierSurfaceMeasure D') :=
      isFiniteMeasure_frontierSurfaceMeasure hD'lip hD'bd
    let _ : IsFiniteMeasure (pushforwardPerimeterMeasure D') :=
      Measure.isFiniteMeasure_map _ _
    let aΩ := sobolevEllipticReactionBilin Ω kΩ σΩ
    let aΛ :=
      arcDiffusionBilin (W1p.gradientL (mu := volume) (Omega := intervalOpens S) (p := 2)) kΛ
    let TΛ := sobolevTraceAvgOp hD_le hD'eq hD'lip hD'bd
    let ιΛ := h1IntervalToLp hS (pushforwardPerimeterMeasure D')
    ∃! u : WithLp 2 (H1Space Ω × W1p volume (intervalOpens S) 2),
      u.snd ∈ H1DirichletOneSet hS dirLeft dirRight ∧
      ∀ v : WithLp 2 (H1Space Ω × h1DirichletZeroSubmodule hS dirLeft dirRight),
        mixedDimBilin aΩ aΛ TΛ ιΛ ε u (WithLp.toLp 2 (v.fst, v.snd.1)) = F v := by
  have : IsFiniteMeasure (frontierSurfaceMeasure D') :=
    isFiniteMeasure_frontierSurfaceMeasure hD'lip hD'bd
  have : IsFiniteMeasure (pushforwardPerimeterMeasure D') := Measure.isFiniteMeasure_map _ _
  exact existsUnique_sobolev_mixedDim_affine_aux hS hD hkΩ hσΩ hkΛ hε _ _ F

/-- **Strong-form continuous 3D-1D coupled PDE predicate** (`preprint.tex`, Section 2, Eq. (1),
lines 149–158): classical $C^2$ 3D-1D regularity, divergence-form 3D PDE with
Dirac interface jump `2π ε (T_Λ u_Ω - u_Λ) δ_Λ` and homogeneous Neumann BC `-∇u_Ω · n = 0` on
`∂Ω`, strong pointwise 1D ODE `-d_s(k_Λ ∂_s u_Λ) + 2π ε (u_Λ - T_Λ u_Ω) = 0` on `Λ = (0, S)`,
homogeneous Neumann BC `-d_s u_Λ · n = 0` on `∂Λ \ ∂Λ_D`, and Dirichlet BC `u_Λ = 1` on
`∂Λ_D`. -/
structure IsStrongMixedDimSolution
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    {S : ℝ} (hS : 0 < S) (dirLeft dirRight : Bool) (νΛ : Measure ℝ) [IsFiniteMeasure νΛ]
    (kΩ σΩ kΛ ε : ℝ) (TΛ : H1Space Ω →L[ℝ] Lp ℝ 2 νΛ)
    (ιΛ : W1p volume (intervalOpens S) 2 →L[ℝ] Lp ℝ 2 νΛ)
    (uΩ : EuclideanSpace ℝ (Fin 3) → ℝ) (uΛ : ℝ → ℝ)
    (uΩ_sobolev : H1Space Ω) (uΛ_sobolev : W1p volume (intervalOpens S) 2) : Prop where
  /-- 3D solution is $C^2$ and represented by `uΩ_sobolev ∈ H^1(Ω)`. -/
  uΩ_contDiff : ContDiff ℝ 2 uΩ
  uΩ_eq_sobolev : W1p.value uΩ_sobolev =ᵐ[volume.restrict (Ω : Set _)] uΩ
  uΩ_grad_eq : W1p.gradient uΩ_sobolev =ᵐ[volume.restrict (Ω : Set _)] gradient uΩ
  /-- 1D solution is $C^2$ and represented by `uΛ_sobolev ∈ H^1(0, S)`. -/
  uΛ_contDiff : ContDiff ℝ 2 uΛ
  uΛ_eq_sobolev : W1p.value uΛ_sobolev =ᵐ[volume.restrict (Set.Ioo 0 S)] uΛ
  uΛ_deriv_eq : W1p.gradient uΛ_sobolev =ᵐ[volume.restrict (Set.Ioo 0 S)] deriv uΛ
  /-- 3D strong PDE + homogeneous Neumann BC `-∇u_Ω · n = 0` on `∂Ω` in distributional
  divergence-form pairing against all `vΩ ∈ H^1(Ω)` (Eq. (1), lines 151 & 153). -/
  pde3D : ∀ vΩ : H1Space Ω,
    ((kΩ * ∫ x in (Ω : Set _), ⟪gradient uΩ x, W1p.gradient vΩ x⟫) +
      σΩ * ∫ x in (Ω : Set _), uΩ x * W1p.value vΩ x) +
      2 * Real.pi * ε * ⟪TΛ uΩ_sobolev - ιΛ uΛ_sobolev, TΛ vΩ⟫ = 0
  /-- Pointwise 1D ODE `-d_s(k_Λ ∂_s u_Λ) + 2π ε (u_Λ - T_Λ u_Ω) = 0` on `Λ = (0, S)` weighted
  by `νΛ` (Eq. (1), line 152, coupled via `|∂D(s)| ds = νΛ`). -/
  ode1D : ∀ vΛ : h1DirichletZeroSubmodule hS dirLeft dirRight,
    (∫ s in (0 : ℝ)..S, (-deriv (fun r ↦ kΛ * deriv uΛ r) s) *
      W1p.intervalRepresentativeL hS vΛ.1 (Set.projIcc 0 S hS.le s)) +
      2 * Real.pi * ε * ⟪ιΛ uΛ_sobolev - TΛ uΩ_sobolev, ιΛ vΛ.1⟫ = 0
  /-- Dirichlet condition `u_Λ = 1` on `∂Λ_D` (Eq. (1), line 155). -/
  dirichlet_left : dirLeft = true → uΛ 0 = 1
  dirichlet_right : dirRight = true → uΛ S = 1
  /-- Homogeneous Neumann condition `-d_s u_Λ · n = 0` on `∂Λ \ ∂Λ_D` (Eq. (1), line 154). -/
  neumann_left : dirLeft = false → deriv uΛ 0 = 0
  neumann_right : dirRight = false → deriv uΛ S = 0

/-- **Strong-to-weak compatibility for Eq. (1) → Eq. (2)**: every classical solution satisfying
`IsStrongMixedDimSolution` solves the coupled Sobolev variational formulation `mixedDimBilin` on
$V = H^1(\Omega) \times H^1_{\partial\Lambda_D}(0, S)$ via 1D integration by parts. -/
theorem strongMixedDim_implies_weak
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {S : ℝ} (hS : 0 < S) {dirLeft dirRight : Bool} {νΛ : Measure ℝ} [IsFiniteMeasure νΛ]
    {kΩ σΩ kΛ ε : ℝ} {TΛ : H1Space Ω →L[ℝ] Lp ℝ 2 νΛ}
    {ιΛ : W1p volume (intervalOpens S) 2 →L[ℝ] Lp ℝ 2 νΛ}
    {uΩ : EuclideanSpace ℝ (Fin 3) → ℝ} {uΛ : ℝ → ℝ}
    {uΩ_sobolev : H1Space Ω} {uΛ_sobolev : W1p volume (intervalOpens S) 2}
    (hsol : IsStrongMixedDimSolution Ω hS dirLeft dirRight νΛ kΩ σΩ kΛ ε TΛ ιΛ
      uΩ uΛ uΩ_sobolev uΛ_sobolev) :
    let aΩ := sobolevEllipticReactionBilin Ω kΩ σΩ
    let aΛ :=
      arcDiffusionBilin (W1p.gradientL (mu := volume) (Omega := intervalOpens S) (p := 2)) kΛ
    uΛ_sobolev ∈ H1DirichletOneSet hS dirLeft dirRight ∧
    ∀ v : WithLp 2 (H1Space Ω × h1DirichletZeroSubmodule hS dirLeft dirRight),
      mixedDimBilin aΩ aΛ TΛ ιΛ ε
        (WithLp.toLp 2 (uΩ_sobolev, uΛ_sobolev)) (WithLp.toLp 2 (v.fst, v.snd.1)) = 0 := by
  have hrep_uΛ : W1p.intervalRepresentativeL hS uΛ_sobolev =
      ⟨fun s : Set.Icc 0 S ↦ uΛ s.1, hsol.uΛ_contDiff.continuous.comp continuous_subtype_val⟩ := by
    rw [W1p.intervalRepresentativeL_eq_iff]
    filter_upwards [hsol.uΛ_eq_sobolev, ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
    rw [hs, Set.projIcc_of_mem hS.le (Set.Ioo_subset_Icc_self hsIoo)]
    rfl
  rw [mem_H1DirichletOneSet_iff]
  refine ⟨⟨fun hL ↦ ?_, fun hR ↦ ?_⟩, fun v ↦ ?_⟩
  · rw [intervalLeftTraceL_apply, hrep_uΛ]; exact hsol.dirichlet_left hL
  · rw [intervalRightTraceL_apply, hrep_uΛ]; exact hsol.dirichlet_right hR
  · let w := v.snd.1
    let g : ℝ → ℝ := fun s ↦ W1p.intervalRepresentativeL hS w (Set.projIcc 0 S hS.le s)
    let f : ℝ → ℝ := fun r ↦ kΛ * deriv uΛ r
    have hf_c1 : ContDiff ℝ 1 f := contDiff_const.mul (hsol.uΛ_contDiff.iterate_deriv' 1 1)
    have hf_cont : Continuous f := hf_c1.continuous
    have hf'_cont : Continuous (deriv f) := hf_c1.continuous_deriv (le_refl 1)
    have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 S)) := ⟨by simp⟩
    obtain ⟨Cf, hCf⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf_cont.continuousOn (s := Set.Icc 0 S))
    obtain ⟨Cf', hCf'⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf'_cont.continuousOn (s := Set.Icc 0 S))
    have hgrad_f : gradient f = deriv f := funext fun _ ↦ gradient_eq_deriv'
    have hUf_mem : ∃ Uf : W1p volume (intervalOpens S) 2,
        W1p.value Uf =ᵐ[volume.restrict (Set.Ioo 0 S)] f ∧
        W1p.gradient Uf =ᵐ[volume.restrict (Set.Ioo 0 S)] deriv f := by
      rw [← hgrad_f]
      refine W1p.exists_value_gradient_ae_eq_of_contDiffOn (mu := (volume : Measure ℝ))
        (Omega := intervalOpens S) (p := 2) (u := f) hf_c1.contDiffOn ?_ ?_
      · refine MemLp.of_bound hf_cont.aestronglyMeasurable Cf ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hCf s (Set.Ioo_subset_Icc_self hs)
      · rw [hgrad_f]; refine MemLp.of_bound hf'_cont.aestronglyMeasurable Cf' ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        exact hCf' s (Set.Ioo_subset_Icc_self hs)
    obtain ⟨Uf, hUf_val, hUf_grad⟩ := hUf_mem
    have hrep_Uf : W1p.intervalRepresentativeL hS Uf =
        ⟨fun s : Set.Icc 0 S ↦ f s.1, hf_cont.comp continuous_subtype_val⟩ := by
      rw [W1p.intervalRepresentativeL_eq_iff]
      filter_upwards [hUf_val, ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
      rw [hs, Set.projIcc_of_mem hS.le (Set.Ioo_subset_Icc_self hsIoo)]; rfl
    have hibp_1d :
        ∫ s in (0 : ℝ)..S, (kΛ * deriv uΛ s) * W1p.gradient w s =
          (kΛ * deriv uΛ S) * g S - (kΛ * deriv uΛ 0) * g 0 -
            ∫ s in (0 : ℝ)..S, deriv (fun r ↦ kΛ * deriv uΛ r) s * g s := by
      have hraw := W1p.integral_intervalRepresentativeL_mul_gradient_eq_sub hS Uf w
      have hLHS : (∫ s in (0 : ℝ)..S,
            W1p.intervalRepresentativeL hS Uf (Set.projIcc 0 S hS.le s) * W1p.gradient w s) =
          ∫ s in (0 : ℝ)..S, (kΛ * deriv uΛ s) * W1p.gradient w s := by
        rw [intervalIntegral.integral_of_le hS.le, intervalIntegral.integral_of_le hS.le]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Set.projIcc_of_mem hS.le (Set.Ioc_subset_Icc_self hs), hrep_Uf]; rfl
      have hRHS : (∫ s in (0 : ℝ)..S, W1p.gradient Uf s * g s) =
          ∫ s in (0 : ℝ)..S, deriv (fun r ↦ kΛ * deriv uΛ r) s * g s := by
        rw [intervalIntegral.integral_of_le hS.le, intervalIntegral.integral_of_le hS.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine integral_congr_ae ?_; filter_upwards [hUf_grad] with s hs; rw [hs]
      have hU0 : (W1p.intervalTraceL hS Uf).1 = kΛ * deriv uΛ 0 := by
        rw [W1p.intervalTraceL_apply, hrep_Uf]; rfl
      have hUS : (W1p.intervalTraceL hS Uf).2 = kΛ * deriv uΛ S := by
        rw [W1p.intervalTraceL_apply, hrep_Uf]; rfl
      have hg0_tr : (W1p.intervalTraceL hS w).1 = g 0 := by
        dsimp only [g]
        rw [W1p.intervalTraceL_apply, Set.projIcc_of_mem hS.le (Set.left_mem_Icc.2 hS.le)]
      have hgS_tr : (W1p.intervalTraceL hS w).2 = g S := by
        dsimp only [g]
        rw [W1p.intervalTraceL_apply, Set.projIcc_of_mem hS.le (Set.right_mem_Icc.2 hS.le)]
      rw [hLHS, hRHS, hU0, hUS, hg0_tr, hgS_tr] at hraw; exact hraw
    have hbc0 : (kΛ * deriv uΛ 0) * g 0 = 0 := by
      cases hdl : dirLeft
      · rw [hsol.neumann_left hdl, mul_zero, zero_mul]
      · have hw0 : intervalLeftTraceL hS w = 0 :=
          ((mem_h1DirichletZeroSubmodule_iff hS dirLeft dirRight w).mp v.snd.2).1 hdl
        have hg0 : g 0 = 0 := by
          dsimp only [g]
          rw [Set.projIcc_of_mem hS.le (Set.left_mem_Icc.2 hS.le), ← intervalLeftTraceL_apply, hw0]
        rw [hg0, mul_zero]
    have hbcS : (kΛ * deriv uΛ S) * g S = 0 := by
      cases hdr : dirRight
      · rw [hsol.neumann_right hdr, mul_zero, zero_mul]
      · have hwS : intervalRightTraceL hS w = 0 :=
          ((mem_h1DirichletZeroSubmodule_iff hS dirLeft dirRight w).mp v.snd.2).2 hdr
        have hgS : g S = 0 := by
          dsimp only [g]
          rw [Set.projIcc_of_mem hS.le (Set.right_mem_Icc.2 hS.le),
            ← intervalRightTraceL_apply, hwS]
        rw [hgS, mul_zero]
    have haΛ_eq : arcDiffusionBilin
        (W1p.gradientL (mu := volume) (Omega := intervalOpens S) (p := 2)) kΛ uΛ_sobolev v.snd.1 =
        ∫ s in (0 : ℝ)..S, (-deriv (fun r ↦ kΛ * deriv uΛ r) s) *
          W1p.intervalRepresentativeL hS v.snd.1 (Set.projIcc 0 S hS.le s) := by
      rw [arcDiffusionBilin_eq_integral]; simp only [W1p.gradientL_apply]
      have hae_grad : (fun s ↦ W1p.gradient uΛ_sobolev s * W1p.gradient w s) =ᵐ[
          volume.restrict (Set.Ioo 0 S)] fun s ↦ deriv uΛ s * W1p.gradient w s := by
        filter_upwards [hsol.uΛ_deriv_eq] with s hs; rw [hs]
      change kΛ * ∫ s in Set.Ioo 0 S, W1p.gradient uΛ_sobolev s * W1p.gradient w s = _
      rw [integral_congr_ae hae_grad, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hS.le]
      calc kΛ * ∫ s in (0 : ℝ)..S, deriv uΛ s * W1p.gradient w s
          = ∫ s in (0 : ℝ)..S, kΛ * (deriv uΛ s * W1p.gradient w s) :=
            (intervalIntegral.integral_const_mul _ _).symm
        _ = ∫ s in (0 : ℝ)..S, (kΛ * deriv uΛ s) * W1p.gradient w s := by
            congr 1; ext s; ring
        _ = (kΛ * deriv uΛ S) * g S - (kΛ * deriv uΛ 0) * g 0 -
              ∫ s in (0 : ℝ)..S, deriv (fun r ↦ kΛ * deriv uΛ r) s * g s := hibp_1d
        _ = ∫ s in (0 : ℝ)..S, (-deriv (fun r ↦ kΛ * deriv uΛ r) s) * g s := by
            rw [hbc0, hbcS, sub_zero, zero_sub, ← intervalIntegral.integral_neg]
            congr 1; ext s; ring
        _ = _ := by rfl
    have haΩ_eq : sobolevEllipticReactionBilin Ω kΩ σΩ uΩ_sobolev v.fst =
        (kΩ * ∫ x in (Ω : Set _), ⟪gradient uΩ x, W1p.gradient v.fst x⟫) +
          σΩ * ∫ x in (Ω : Set _), uΩ x * W1p.value v.fst x := by
      rw [sobolevEllipticReactionBilin, ellipticReactionBilin_eq_integral]
      simp only [W1p.gradientL_apply, W1p.valueL_apply]
      have hg_ae : (fun x ↦ ⟪W1p.gradient uΩ_sobolev x, W1p.gradient v.fst x⟫) =ᵐ[
          volume.restrict (Ω : Set _)] fun x ↦ ⟪gradient uΩ x, W1p.gradient v.fst x⟫ := by
        filter_upwards [hsol.uΩ_grad_eq] with x hx; rw [hx]
      have hv_ae : (fun x ↦ W1p.value uΩ_sobolev x * W1p.value v.fst x) =ᵐ[
          volume.restrict (Ω : Set _)] fun x ↦ uΩ x * W1p.value v.fst x := by
        filter_upwards [hsol.uΩ_eq_sobolev] with x hx; rw [hx]
      rw [integral_congr_ae hg_ae, integral_congr_ae hv_ae]
    have h3d := hsol.pde3D v.fst
    have h1d := hsol.ode1D v.snd
    rw [mixedDimBilin_apply]; simp only [WithLp.toLp_fst, WithLp.toLp_snd]; rw [haΩ_eq, haΛ_eq]
    have hcoup : inner ℝ (TΛ uΩ_sobolev - ιΛ uΛ_sobolev) (TΛ v.fst - ιΛ v.snd.1) =
        inner ℝ (TΛ uΩ_sobolev - ιΛ uΛ_sobolev) (TΛ v.fst) +
          inner ℝ (ιΛ uΛ_sobolev - TΛ uΩ_sobolev) (ιΛ v.snd.1) := by
      have h1 := inner_sub_right (𝕜 := ℝ) (TΛ uΩ_sobolev - ιΛ uΛ_sobolev) (TΛ v.fst) (ιΛ v.snd.1)
      have h2 := inner_neg_left (𝕜 := ℝ) (TΛ uΩ_sobolev - ιΛ uΛ_sobolev) (ιΛ v.snd.1)
      have h3 : -(TΛ uΩ_sobolev - ιΛ uΛ_sobolev) = ιΛ uΛ_sobolev - TΛ uΩ_sobolev := by abel
      exact h1.trans ((sub_eq_add_neg _ _).trans ((congrArg
        (fun t : ℝ ↦ inner ℝ (TΛ uΩ_sobolev - ιΛ uΛ_sobolev) (TΛ v.fst) + t) h2.symm).trans
        (congrArg (fun a : Lp ℝ 2 νΛ ↦ inner ℝ (TΛ uΩ_sobolev - ιΛ uΛ_sobolev) (TΛ v.fst) +
          inner ℝ a (ιΛ v.snd.1)) h3)))
    refine (congrArg (fun t : ℝ ↦ ((kΩ * ∫ x in (Ω : Set _),
        ⟪gradient uΩ x, W1p.gradient v.fst x⟫) +
        σΩ * ∫ x in (Ω : Set _), uΩ x * W1p.value v.fst x) +
        (∫ s in (0 : ℝ)..S, (-deriv (fun r ↦ kΛ * deriv uΛ r) s) *
          W1p.intervalRepresentativeL hS v.snd.1 (Set.projIcc 0 S hS.le s)) +
        2 * Real.pi * ε * t) hcoup).trans ?_
    calc ((kΩ * ∫ x in (Ω : Set _), ⟪gradient uΩ x, W1p.gradient v.fst x⟫) +
            σΩ * ∫ x in (Ω : Set _), uΩ x * W1p.value v.fst x) +
          (∫ s in (0 : ℝ)..S, (-deriv (fun r ↦ kΛ * deriv uΛ r) s) *
            W1p.intervalRepresentativeL hS v.snd.1 (Set.projIcc 0 S hS.le s)) +
          2 * Real.pi * ε * (inner ℝ (TΛ uΩ_sobolev - ιΛ uΛ_sobolev) (TΛ v.fst) +
            inner ℝ (ιΛ uΛ_sobolev - TΛ uΩ_sobolev) (ιΛ v.snd.1))
        = (((kΩ * ∫ x in (Ω : Set _), ⟪gradient uΩ x, W1p.gradient v.fst x⟫) +
              σΩ * ∫ x in (Ω : Set _), uΩ x * W1p.value v.fst x) +
              2 * Real.pi * ε * inner ℝ (TΛ uΩ_sobolev - ιΛ uΛ_sobolev) (TΛ v.fst)) +
            ((∫ s in (0 : ℝ)..S, (-deriv (fun r ↦ kΛ * deriv uΛ r) s) *
              W1p.intervalRepresentativeL hS v.snd.1 (Set.projIcc 0 S hS.le s)) +
              2 * Real.pi * ε * inner ℝ (ιΛ uΛ_sobolev - TΛ uΩ_sobolev) (ιΛ v.snd.1)) := by ring
      _ = 0 + 0 := by rw [h3d, h1d]
      _ = 0 := zero_add 0

/-- **Pointwise uniqueness of continuous 3D strong representatives**: any Sobolev element
`uΩ_sobolev ∈ H¹(Ω)` has at most one $C^2$ classical representative on the open domain `Ω` among
solutions satisfying `IsStrongMixedDimSolution`. -/
theorem strongMixedDim_uΩ_eqOn_of_eq_sobolev
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {S : ℝ} (hS : 0 < S) {dirLeft dirRight : Bool} {νΛ : Measure ℝ} [IsFiniteMeasure νΛ]
    {kΩ σΩ kΛ ε : ℝ} {TΛ : H1Space Ω →L[ℝ] Lp ℝ 2 νΛ}
    {ιΛ : W1p volume (intervalOpens S) 2 →L[ℝ] Lp ℝ 2 νΛ}
    {uΩ₁ uΩ₂ : EuclideanSpace ℝ (Fin 3) → ℝ} {uΛ₁ uΛ₂ : ℝ → ℝ}
    {uΩ_sobolev : H1Space Ω} {uΛ₁_sobolev uΛ₂_sobolev : W1p volume (intervalOpens S) 2}
    (hsol₁ : IsStrongMixedDimSolution Ω hS dirLeft dirRight νΛ kΩ σΩ kΛ ε TΛ ιΛ
      uΩ₁ uΛ₁ uΩ_sobolev uΛ₁_sobolev)
    (hsol₂ : IsStrongMixedDimSolution Ω hS dirLeft dirRight νΛ kΩ σΩ kΛ ε TΛ ιΛ
      uΩ₂ uΛ₂ uΩ_sobolev uΛ₂_sobolev) :
    Set.EqOn uΩ₁ uΩ₂ (Ω : Set (EuclideanSpace ℝ (Fin 3))) := by
  have hae : uΩ₁ =ᵐ[volume.restrict (Ω : Set _)] uΩ₂ :=
    hsol₁.uΩ_eq_sobolev.symm.trans hsol₂.uΩ_eq_sobolev
  exact MeasureTheory.Measure.eqOn_open_of_ae_eq hae Ω.isOpen
    hsol₁.uΩ_contDiff.continuous.continuousOn
    hsol₂.uΩ_contDiff.continuous.continuousOn

end SobolevAndStrongForm

/-- **Genuine Sobolev 3D-1D operator instantiation** on `Ω = ball 0 1 ⊂ ℝ³` and
`Λ = (0, 1) ⊂ ℝ` with `V_Ω = H¹(Ω) = TauCeti.W1p volume Ω 2`,
`V_Λ = H¹_{0, {0}}(0, 1)`, genuine `TauCeti.W1p.gradientL` / `TauCeti.W1p.valueL`, and a nonzero
Sobolev Lipschitz-frontier-trace + cross-sectional-average operator `TΛ` and coercive symmetric
`mixedDimBilin`. -/
theorem exists_measureTheory_mixedDim_coercive_operator :
    ∃ (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (νΛ : Measure ℝ)
      (_ : IsFiniteMeasure νΛ),
      let VΩ := H1Space Ω
      let VΛ := h1DirichletZeroSubmodule (S := 1) zero_lt_one true false
      let aΩ := sobolevEllipticReactionBilin Ω 1 1
      let aΛ := sobolevArcDiffusionBilin (S := 1) zero_lt_one true false 1
      let ιΛ := (h1IntervalToLp zero_lt_one νΛ).comp VΛ.subtypeL
      ∃ TΛ : VΩ →L[ℝ] Lp ℝ 2 νΛ, TΛ ≠ 0 ∧ IsCoercive (mixedDimBilin aΩ aΛ TΛ ιΛ 1) ∧
        (∀ u v, mixedDimBilin aΩ aΛ TΛ ιΛ 1 u v = mixedDimBilin aΩ aΛ TΛ ιΛ 1 v u) ∧
        ∃ z : WithLp 2 (VΩ × VΛ), interfaceJumpOp TΛ ιΛ z ≠ 0 := by
  refine Exists.elim nestedBallSobolevSetup fun Ω h1 ↦ ?_
  refine Exists.elim h1 fun D h2 ↦ ?_
  refine Exists.elim h2 fun hD h3 ↦ ?_
  refine Exists.elim h3 fun D' h4 ↦ ?_
  refine Exists.elim h4 fun hD'eq h5 ↦ ?_
  refine Exists.elim h5 fun hD'lip h6 ↦ ?_
  refine Exists.elim h6 fun hD'bd h7 ↦ ?_
  refine Exists.elim h7 fun hfinΩ h8 ↦ ?_
  refine Exists.elim h8 fun hfinν h9 ↦ ?_
  have hT_ne_u1 := h9.2
  let νΛ := pushforwardPerimeterMeasure D'
  let VΩ := H1Space Ω
  let VΛ := h1DirichletZeroSubmodule (S := 1) zero_lt_one true false
  let aΩ := sobolevEllipticReactionBilin Ω 1 1
  let aΛ := sobolevArcDiffusionBilin (S := 1) zero_lt_one true false 1
  let TΛ : VΩ →L[ℝ] Lp ℝ 2 νΛ := sobolevTraceAvgOp hD hD'eq hD'lip hD'bd
  let ιΛ : VΛ →L[ℝ] Lp ℝ 2 νΛ := (h1IntervalToLp zero_lt_one νΛ).comp VΛ.subtypeL
  have hT_ne : TΛ ≠ 0 := fun h0 ↦ hT_ne_u1 (by simp [TΛ, h0])
  have hcoerΩ : ∀ u : H1Space Ω, (1 : ℝ) * ‖u‖ ^ 2 ≤ sobolevEllipticReactionBilin Ω 1 1 u u :=
    fun u ↦ by
      simpa only [min_self] using sobolevEllipticReactionBilin_coercive Ω zero_lt_one zero_lt_one u
  have hcoerΛ : ∀ w : VΛ, ((1 : ℝ) / (1 ^ 2 + 1)) * ‖w‖ ^ 2 ≤ aΛ w w :=
    sobolevArcDiffusionBilin_coercive zero_lt_one (Or.inl rfl) zero_lt_one
  have hcoer : IsCoercive (mixedDimBilin aΩ aΛ TΛ ιΛ 1) :=
    isCoercive_mixedDimBilin zero_lt_one hcoerΩ (by norm_num : (0 : ℝ) < 1 / (1 ^ 2 + 1))
      hcoerΛ zero_le_one TΛ ιΛ
  have hsymm : ∀ u v, mixedDimBilin aΩ aΛ TΛ ιΛ 1 u v = mixedDimBilin aΩ aΛ TΛ ιΛ 1 v u :=
    fun u v ↦ mixedDimBilin_symm
      (fun x y ↦ by
        simp only [aΩ, sobolevEllipticReactionBilin, ellipticReactionBilin, add_apply, smul_apply,
          ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, smul_eq_mul]
        rw [real_inner_comm (W1p.gradientL x), real_inner_comm (W1p.valueL x)])
      (fun x y ↦ by
        simp only [aΛ, sobolevArcDiffusionBilin, arcDiffusionBilin, smul_apply,
          ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, smul_eq_mul]
        rw [real_inner_comm])
      TΛ ιΛ 1 u v
  have hjump : ∃ z : WithLp 2 (VΩ × VΛ), interfaceJumpOp TΛ ιΛ z ≠ 0 :=
    ⟨WithLp.toLp 2 (W1p.const 1, 0), by
      rw [interfaceJumpOp_apply, WithLp.toLp_fst, WithLp.toLp_snd, map_zero, sub_zero]
      exact hT_ne_u1⟩
  exact ⟨Ω, νΛ, hfinν, TΛ, hT_ne, hcoer, hsymm, hjump⟩

/-- **Explicit non-vacuity witness for `IsStrongMixedDimSolution`**: on the nested-ball 3D domain
`Ω` with 1D arc `(0, 1)`, unit constant solutions `u_Ω ≡ 1`, `u_Λ ≡ 1`, coefficients
`k_Ω = k_Λ = ε = 1`, `σ_Ω = 0`, mixed boundary flags `(true, false)`, and the genuine nonzero
Sobolev trace-average operator `TΛ = sobolevTraceAvgOp`, all 12 strong-form PDE/ODE/BC fields
hold with nonzero `TΛ`, `u_Ω`, and `u_Λ`. -/
theorem exists_strongMixedDimSolution_witness :
    ∃ (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (νΛ : Measure ℝ)
      (_ : IsFiniteMeasure νΛ) (TΛ : H1Space Ω →L[ℝ] Lp ℝ 2 νΛ)
      (uΩ_sobolev : H1Space Ω) (uΛ_sobolev : W1p volume (intervalOpens 1) 2),
      TΛ ≠ 0 ∧ uΩ_sobolev ≠ 0 ∧ uΛ_sobolev ≠ 0 ∧
      IsStrongMixedDimSolution Ω zero_lt_one true false νΛ 1 0 1 1 TΛ
        (h1IntervalToLp zero_lt_one νΛ) (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
        uΩ_sobolev uΛ_sobolev := by
  obtain ⟨Ω, D, hD, D', hD'eq, hD'lip, hD'bd, hfinΩ, hfinν, hT1, hT1_ne⟩ :=
    nestedBallSobolevSetup
  let νΛ := pushforwardPerimeterMeasure D'
  let TΛ := sobolevTraceAvgOp hD hD'eq hD'lip hD'bd
  have : IsFiniteMeasure (volume.restrict (intervalOpens 1 : Set ℝ)) := ⟨by simp⟩
  let uΩ_s : H1Space Ω := W1p.const 1
  let uΛ_s : W1p volume (intervalOpens 1) 2 := W1p.const 1
  have hι1 : h1IntervalToLp zero_lt_one νΛ uΛ_s = Lp.const 2 νΛ (1 : ℝ) :=
    h1IntervalToLp_const_one zero_lt_one νΛ
  have hcoup0 : TΛ uΩ_s - h1IntervalToLp zero_lt_one νΛ uΛ_s = 0 := by
    rw [hT1, hι1, sub_self]
  have hcoup0' : h1IntervalToLp zero_lt_one νΛ uΛ_s - TΛ uΩ_s = 0 := by
    rw [hT1, hι1, sub_self]
  have hT_ne : TΛ ≠ 0 := fun h ↦ hT1_ne (by simp [TΛ, h])
  have huΩ_ne : uΩ_s ≠ 0 := fun h ↦ hT1_ne (by
    have h0 : (W1p.const 1 : H1Space Ω) = 0 := h
    rw [h0, map_zero])
  have huΛ_ne : uΛ_s ≠ 0 := fun h ↦ hT1_ne (by
    have h0 : h1IntervalToLp zero_lt_one νΛ uΛ_s = 0 := by simp [uΛ_s, h]
    rw [hι1] at h0
    change TΛ uΩ_s = 0
    exact hT1.trans h0)
  have huΩ_val :
      W1p.value uΩ_s =ᵐ[volume.restrict (↑Ω : Set (EuclideanSpace ℝ (Fin 3)))]
        fun _ ↦ (1 : ℝ) := by
    filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞)
      (volume.restrict (↑Ω : Set (EuclideanSpace ℝ (Fin 3)))) (1 : ℝ)] with x hx
    change ((W1p.value (W1p.const 1 : H1Space Ω)) : _ → ℝ) x = 1
    rw [W1p.value_const]
    exact hx
  have huΩ_grad :
      W1p.gradient uΩ_s =ᵐ[volume.restrict (↑Ω : Set (EuclideanSpace ℝ (Fin 3)))]
        gradient (fun _ ↦ (1 : ℝ)) := by
    filter_upwards [Lp.coeFn_zero (EuclideanSpace ℝ (Fin 3)) 2
      (volume.restrict (↑Ω : Set (EuclideanSpace ℝ (Fin 3))))] with x hx
    simpa [uΩ_s, W1p.gradient_const] using hx
  have huΛ_val :
      W1p.value uΛ_s =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [Lp.coeFn_const (2 : ℝ≥0∞) (volume.restrict (Set.Ioo (0 : ℝ) 1)) (1 : ℝ)]
      with s hs
    change ((W1p.value (W1p.const 1 : W1p volume (intervalOpens 1) 2)) : ℝ → ℝ) s = 1
    rw [W1p.value_const]
    exact hs
  have huΛ_grad : W1p.gradient uΛ_s =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      deriv (fun _ : ℝ ↦ (1 : ℝ)) := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))] with s hs
    simpa [uΛ_s, W1p.gradient_const] using hs
  refine ⟨Ω, νΛ, hfinν, TΛ, uΩ_s, uΛ_s, hT_ne, huΩ_ne, huΛ_ne, ?_⟩
  exact
    { uΩ_contDiff := contDiff_const
      uΩ_eq_sobolev := huΩ_val
      uΩ_grad_eq := huΩ_grad
      uΛ_contDiff := contDiff_const
      uΛ_eq_sobolev := huΛ_val
      uΛ_deriv_eq := huΛ_grad
      pde3D := fun vΩ ↦ by simp [hcoup0]
      ode1D := fun vΛ ↦ by simp [hcoup0']
      dirichlet_left := fun _ ↦ rfl
      dirichlet_right := fun h ↦ by cases h
      neumann_left := fun h ↦ by cases h
      neumann_right := fun _ ↦ by simp }

end WeightedL2Instantiation

section ErrataCounterexample

open TauCeti
open scoped ENNReal NNReal TopologicalSpace

/-- Literal transcription of `aΩ u₁ v₁ + aΛ u₂ u₂ + 2π ε ⟪TΛ u₁ - ιΛ u₂, TΛ v₁ - ιΛ v₂⟫` carrying
the repeated `u₂` argument in `aΛ`. -/
def printedMixedDimDisplay {V_Ω V_Λ H_Λ : Type*} [SeminormedAddCommGroup V_Ω] [NormedSpace ℝ V_Ω]
    [SeminormedAddCommGroup V_Λ] [NormedSpace ℝ V_Λ]
    [NormedAddCommGroup H_Λ] [InnerProductSpace ℝ H_Λ]
    (aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ) (aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ε : ℝ) (u v : WithLp 2 (V_Ω × V_Λ)) : ℝ :=
  aΩ u.fst v.fst + aΛ u.snd u.snd +
    2 * Real.pi * ε * ⟪TΛ u.fst - ιΛ u.snd, TΛ v.fst - ιΛ v.snd⟫

/-- On any nontrivial 1D space `V_Λ` with coercive `aΛ`, `printedMixedDimDisplay` is neither
right-additive nor symmetric for any `aΩ`, `TΛ`, `ιΛ`, and `ε`. -/
theorem printedMixedDimDisplay_not_symm_not_linear_right {V_Ω V_Λ H_Λ : Type*}
    [SeminormedAddCommGroup V_Ω] [NormedSpace ℝ V_Ω]
    [NormedAddCommGroup V_Λ] [NormedSpace ℝ V_Λ] [Nontrivial V_Λ]
    [NormedAddCommGroup H_Λ] [InnerProductSpace ℝ H_Λ]
    (aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ) {aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ} {αΛ : ℝ} (hαΛ : 0 < αΛ)
    (hcoerΛ : ∀ w : V_Λ, αΛ * ‖w‖ ^ 2 ≤ aΛ w w)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ε : ℝ) :
    let f := printedMixedDimDisplay aΩ aΛ TΛ ιΛ ε
    (∃ u v₁ v₂ : WithLp 2 (V_Ω × V_Λ), u ≠ 0 ∧ v₁ ≠ 0 ∧ v₂ ≠ 0 ∧ f u (v₁ + v₂) ≠ f u v₁ + f u v₂) ∧
    (∃ u v : WithLp 2 (V_Ω × V_Λ), u ≠ 0 ∧ v ≠ 0 ∧ f u v ≠ f v u) := by
  intro f; obtain ⟨w, hw⟩ := exists_ne (0 : V_Λ)
  have ha_pos : 0 < aΛ w w :=
    (mul_pos hαΛ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw))).trans_le (hcoerΛ w)
  let u : WithLp 2 (V_Ω × V_Λ) := WithLp.toLp 2 (0, w)
  let v : WithLp 2 (V_Ω × V_Λ) := WithLp.toLp 2 (0, (2 : ℝ) • w)
  have hu_ne : u ≠ 0 := fun h ↦ hw (congrArg WithLp.snd h)
  have hv_ne : v ≠ 0 := fun h ↦
    hw ((smul_eq_zero.mp (congrArg WithLp.snd h)).resolve_left two_ne_zero)
  refine ⟨⟨u, u, u, hu_ne, hu_ne, hu_ne, fun hadd ↦ ?_⟩, ⟨u, v, hu_ne, hv_ne, fun hsym ↦ ?_⟩⟩
  · have hval : f u (u + u) - (f u u + f u u) = -aΛ w w := by
      simp only [f, printedMixedDimDisplay, u, WithLp.add_fst, WithLp.add_snd, WithLp.toLp_fst,
        WithLp.toLp_snd, add_zero, map_zero, map_add, zero_sub, neg_add, inner_neg_left,
        inner_neg_right, neg_neg, inner_add_right]; ring
    linarith
  · have hval : f u v - f v u = -3 * aΛ w w := by
      simp only [f, printedMixedDimDisplay, u, v, WithLp.toLp_fst, WithLp.toLp_snd, map_zero,
        map_smul, smul_apply, smul_eq_mul, zero_sub, inner_neg_left, inner_neg_right, neg_neg,
        real_inner_smul_left, real_inner_smul_right]; ring
    linarith

/-- Genuine Sobolev counterexample on $H^1(\Omega) \times H^1_{0, \{0\}}(0, 1)$ showing that with
symmetric coercive `sobolevEllipticReactionBilin` and `sobolevArcDiffusionBilin` and a nonzero
Lipschitz frontier-trace average `TΛ`, `printedMixedDimDisplay` fails both right-additivity and
symmetry for every `ε : ℝ`. -/
theorem exists_printed_mixedDim_display_not_symm_not_linear_right (ε : ℝ) :
    ∃ (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (νΛ : Measure ℝ)
      (_ : IsFiniteMeasure νΛ),
      let VΩ := H1Space Ω
      let VΛ := h1DirichletZeroSubmodule (S := 1) zero_lt_one true false
      let aΩ := sobolevEllipticReactionBilin Ω 1 1
      let aΛ := sobolevArcDiffusionBilin (S := 1) zero_lt_one true false 1
      let ιΛ := (h1IntervalToLp zero_lt_one νΛ).comp VΛ.subtypeL
      ∃ TΛ : VΩ →L[ℝ] Lp ℝ 2 νΛ, TΛ ≠ 0 ∧ IsCoercive (mixedDimBilin aΩ aΛ TΛ ιΛ 1) ∧
        let f := printedMixedDimDisplay aΩ aΛ TΛ ιΛ ε
        (∃ u v₁ v₂ : WithLp 2 (VΩ × VΛ), u ≠ 0 ∧ v₁ ≠ 0 ∧ v₂ ≠ 0 ∧
          f u (v₁ + v₂) ≠ f u v₁ + f u v₂) ∧
        (∃ u v : WithLp 2 (VΩ × VΛ), u ≠ 0 ∧ v ≠ 0 ∧ f u v ≠ f v u) := by
  obtain ⟨Ω, νΛ, hfin, TΛ, hT_ne, hcoer, -, -⟩ :=
    exists_measureTheory_mixedDim_coercive_operator
  have : IsFiniteMeasure (volume.restrict (intervalOpens 1 : Set ℝ)) := ⟨by simp⟩
  have hlin_mem : ∃ w0 : W1p volume (intervalOpens 1) 2,
      W1p.value w0 =ᵐ[volume.restrict (Set.Ioo 0 1)] (fun s : ℝ ↦ s) ∧
      W1p.gradient w0 =ᵐ[volume.restrict (Set.Ioo 0 1)] (fun _ ↦ (1 : ℝ)) := by
    have hgrad_id : gradient (fun s : ℝ ↦ s) = fun _ ↦ (1 : ℝ) := by
      ext s; rw [gradient_eq_deriv', deriv_id'']
    rw [← hgrad_id]
    refine W1p.exists_value_gradient_ae_eq_of_contDiffOn
      (mu := (volume : Measure ℝ)) (Omega := intervalOpens 1) (p := 2)
      (u := fun s : ℝ ↦ s) contDiff_id.contDiffOn ?_ ?_
    · refine MemLp.of_bound measurable_id.aestronglyMeasurable 1 ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      simpa only [Real.norm_eq_abs, abs_of_pos hs.1] using hs.2.le
    · rw [hgrad_id]
      exact MemLp.of_bound aestronglyMeasurable_const 1
        (Filter.Eventually.of_forall fun _ ↦ by norm_num)
  obtain ⟨w0, hw0_val, _⟩ := hlin_mem
  have hw0_rep : W1p.intervalRepresentativeL zero_lt_one w0 =
      ⟨fun s : Set.Icc 0 1 ↦ s.1, continuous_subtype_val⟩ := by
    rw [W1p.intervalRepresentativeL_eq_iff]
    filter_upwards [hw0_val, ae_restrict_mem measurableSet_Ioo] with s hs hsIoo
    rw [hs, Set.projIcc_of_mem zero_le_one (Set.Ioo_subset_Icc_self hsIoo)]
    rfl
  have hw0_ker : w0 ∈ h1DirichletZeroSubmodule (S := 1) zero_lt_one true false := by
    rw [mem_h1DirichletZeroSubmodule_iff]
    refine ⟨fun _ ↦ ?_, fun h ↦ by simp at h⟩
    rw [intervalLeftTraceL_apply, hw0_rep]
    rfl
  have hw0_ne : (⟨w0, hw0_ker⟩ : h1DirichletZeroSubmodule zero_lt_one true false) ≠ 0 := by
    intro h0
    have h0w : w0 = 0 := congrArg Subtype.val h0
    have hrep0 := congrArg (fun u ↦ W1p.intervalRepresentativeL zero_lt_one u
      ⟨1, Set.right_mem_Icc.2 zero_le_one⟩) h0w
    simp [hw0_rep] at hrep0
  have : Nontrivial (h1DirichletZeroSubmodule zero_lt_one true false) :=
    ⟨0, ⟨w0, hw0_ker⟩, hw0_ne.symm⟩
  let aΩ := sobolevEllipticReactionBilin Ω 1 1
  let ιΛ := (h1IntervalToLp zero_lt_one νΛ).comp
    (h1DirichletZeroSubmodule (S := 1) zero_lt_one true false).subtypeL
  exact ⟨Ω, νΛ, hfin, TΛ, hT_ne, hcoer, printedMixedDimDisplay_not_symm_not_linear_right aΩ
    (by norm_num : (0 : ℝ) < 1 / (1 ^ 2 + 1))
    (sobolevArcDiffusionBilin_coercive zero_lt_one (Or.inl rfl) zero_lt_one) TΛ ιΛ ε⟩

end ErrataCounterexample
end VariationalFormulation

/-! ### 3. Discrete $2 \times 2$ Block System, Metric Term, and Block Right Preconditioning -/

section DiscreteBlockSystem
variable {n₀ n₁ : ℕ}

/-- Block-diagonal uncoupled stiffness matrix `K_h^μ = diag(K_{h,00}, K_{h,11}^μ)`. -/
def coupledDiagStiffness (K00 : Matrix (Fin n₀) (Fin n₀) ℝ) (K11 : Matrix (Fin n₁) (Fin n₁) ℝ) :
    Matrix (Fin n₀ ⊕ Fin n₁) (Fin n₀ ⊕ Fin n₁) ℝ := Matrix.fromBlocks K00 0 0 K11

/-- Full coupled $2 \times 2$ block matrix `A_h^μ = K_h^μ + 2π ε M_h^μ`. -/
def coupledSystemMatrix (K00 : Matrix (Fin n₀) (Fin n₀) ℝ) (K11 : Matrix (Fin n₁) (Fin n₁) ℝ)
    (M00 : Matrix (Fin n₀) (Fin n₀) ℝ) (M01 : Matrix (Fin n₀) (Fin n₁) ℝ)
    (M10 : Matrix (Fin n₁) (Fin n₀) ℝ) (M11 : Matrix (Fin n₁) (Fin n₁) ℝ) (ε : ℝ) :
    Matrix (Fin n₀ ⊕ Fin n₁) (Fin n₀ ⊕ Fin n₁) ℝ :=
  Matrix.fromBlocks K00 0 0 K11 + (2 * Real.pi * ε) • Matrix.fromBlocks M00 M01 M10 M11

/-- Positive definiteness of `coupledDiagStiffness K00 K11` when `K00` and `K11` are `PosDef`. -/
theorem posDef_coupledDiagStiffness {K00 : Matrix (Fin n₀) (Fin n₀) ℝ}
    {K11 : Matrix (Fin n₁) (Fin n₁) ℝ} (hK00 : K00.PosDef) (hK11 : K11.PosDef) :
    (coupledDiagStiffness K00 K11).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.IsHermitian.fromBlocks hK00.isHermitian (by simp) hK11.isHermitian) fun x hx ↦ ?_
  simp only [coupledDiagStiffness, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero, zero_add,
    star_trivial, Matrix.dotProduct_block, Sum.elim_comp_inl, Sum.elim_comp_inr]
  have hne : x ∘ Sum.inl ≠ 0 ∨ x ∘ Sum.inr ≠ 0 := by
    by_contra h; push Not at h
    exact hx (funext fun i ↦ by cases i <;> [exact congrFun h.1 _; exact congrFun h.2 _])
  rcases hne with h0 | h1
  · exact add_pos_of_pos_of_nonneg (by simpa [star_trivial] using hK00.dotProduct_mulVec_pos h0)
      (by simpa [star_trivial] using hK11.posSemidef.dotProduct_mulVec_nonneg _)
  · exact add_pos_of_nonneg_of_pos
      (by simpa [star_trivial] using hK00.posSemidef.dotProduct_mulVec_nonneg _)
      (by simpa [star_trivial] using hK11.dotProduct_mulVec_pos h1)

section AssemblyAndPosDef
variable {V_Ω V_Λ H_Λ : Type*} [SeminormedAddCommGroup V_Ω] [NormedSpace ℝ V_Ω]
  [SeminormedAddCommGroup V_Λ] [NormedSpace ℝ V_Λ]
  [NormedAddCommGroup H_Λ] [InnerProductSpace ℝ H_Λ]

/-- Combined finite element basis on `Fin n₀ ⊕ Fin n₁` in `WithLp 2 (V_Ω × V_Λ)`. -/
def coupledBasis (ΦΩ : Fin n₀ → V_Ω) (ΦΛ : Fin n₁ → V_Λ) :
    Fin n₀ ⊕ Fin n₁ → WithLp 2 (V_Ω × V_Λ) :=
  Sum.elim (fun i ↦ WithLp.toLp 2 (ΦΩ i, 0)) (fun k ↦ WithLp.toLp 2 (0, ΦΛ k))

/-- Top-left 3D metric coupling block `M_{h,00}^μ` with entries `⟪TΛ (ΦΩ j), TΛ (ΦΩ i)⟫`. -/
def metricBlock00 (TΛ : V_Ω →L[ℝ] H_Λ) (ΦΩ : Fin n₀ → V_Ω) : Matrix (Fin n₀) (Fin n₀) ℝ :=
  Matrix.gramMass TΛ.toLinearMap ΦΩ

/-- Top-right 3D-1D coupling block `M_{h,01}^μ` with entries `-⟪TΛ (ΦΩ i), ιΛ (ΦΛ l)⟫`. -/
def metricBlock01 (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ΦΩ : Fin n₀ → V_Ω)
    (ΦΛ : Fin n₁ → V_Λ) : Matrix (Fin n₀) (Fin n₁) ℝ :=
  Matrix.of fun i l ↦ -⟪TΛ (ΦΩ i), ιΛ (ΦΛ l)⟫

/-- Bottom-left 1D-3D coupling block `M_{h,10}^μ` with entries `-⟪TΛ (ΦΩ j), ιΛ (ΦΛ k)⟫`. -/
def metricBlock10 (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ΦΩ : Fin n₀ → V_Ω)
    (ΦΛ : Fin n₁ → V_Λ) : Matrix (Fin n₁) (Fin n₀) ℝ :=
  Matrix.of fun k j ↦ -⟪TΛ (ΦΩ j), ιΛ (ΦΛ k)⟫

/-- Bottom-right 1D mass coupling block `M_{h,11}^μ` with entries `⟪ιΛ (ΦΛ l), ιΛ (ΦΛ k)⟫`. -/
def metricBlock11 (ιΛ : V_Λ →L[ℝ] H_Λ) (ΦΛ : Fin n₁ → V_Λ) : Matrix (Fin n₁) (Fin n₁) ℝ :=
  Matrix.gramMass ιΛ.toLinearMap ΦΛ

@[simp, grind =]
theorem metricBlock10_eq_transpose_metricBlock01 (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ)
    (ΦΩ : Fin n₀ → V_Ω) (ΦΛ : Fin n₁ → V_Λ) :
    metricBlock10 TΛ ιΛ ΦΩ ΦΛ = (metricBlock01 TΛ ιΛ ΦΩ ΦΛ)ᵀ := by rfl

/-- Assembled $2 \times 2$ coupling block matrix `M_h^μ`. -/
def couplingBlockMatrix (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ΦΩ : Fin n₀ → V_Ω)
    (ΦΛ : Fin n₁ → V_Λ) : Matrix (Fin n₀ ⊕ Fin n₁) (Fin n₀ ⊕ Fin n₁) ℝ :=
  Matrix.fromBlocks (metricBlock00 TΛ ΦΩ) (metricBlock01 TΛ ιΛ ΦΩ ΦΛ)
    (metricBlock10 TΛ ιΛ ΦΩ ΦΛ) (metricBlock11 ιΛ ΦΛ)

/-- Identification of `couplingBlockMatrix` with the Gram mass matrix of `interfaceJumpOp`. -/
theorem couplingBlockMatrix_eq_gramMass (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ)
    (ΦΩ : Fin n₀ → V_Ω) (ΦΛ : Fin n₁ → V_Λ) : couplingBlockMatrix TΛ ιΛ ΦΩ ΦΛ =
      Matrix.gramMass (interfaceJumpOp TΛ ιΛ).toLinearMap (coupledBasis ΦΩ ΦΛ) := by
  ext (i | k) (j | l) <;>
    simp [couplingBlockMatrix, metricBlock00, metricBlock01, metricBlock10, metricBlock11,
      coupledBasis, real_inner_comm]

/-- Exact Galerkin assembly identity between `Matrix.galerkinStiffness` of `mixedDimBilin` and
`coupledSystemMatrix`. -/
theorem galerkinStiffness_mixedDimBilin (aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ)
    (aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ) (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ε : ℝ)
    (ΦΩ : Fin n₀ → V_Ω) (ΦΛ : Fin n₁ → V_Λ) :
    Matrix.galerkinStiffness (mixedDimBilin aΩ aΛ TΛ ιΛ ε).toLinearMap₁₂ (coupledBasis ΦΩ ΦΛ) =
      coupledSystemMatrix (Matrix.galerkinStiffness aΩ.toLinearMap₁₂ ΦΩ)
        (Matrix.galerkinStiffness aΛ.toLinearMap₁₂ ΦΛ) (metricBlock00 TΛ ΦΩ)
        (metricBlock01 TΛ ιΛ ΦΩ ΦΛ) (metricBlock10 TΛ ιΛ ΦΩ ΦΛ) (metricBlock11 ιΛ ΦΛ) ε := by
  ext (i | k) (j | l) <;>
    simp [coupledBasis, coupledSystemMatrix, metricBlock00, metricBlock01, metricBlock10,
      metricBlock11, smul_eq_mul, real_inner_comm]

/-- Positive semidefiniteness of `metricBlock00`. -/
theorem posSemidef_metricBlock00 (TΛ : V_Ω →L[ℝ] H_Λ) (ΦΩ : Fin n₀ → V_Ω) :
    (metricBlock00 TΛ ΦΩ).PosSemidef := Matrix.posSemidef_gramMass TΛ.toLinearMap ΦΩ

/-- Positive semidefiniteness of `metricBlock11`. -/
theorem posSemidef_metricBlock11 (ιΛ : V_Λ →L[ℝ] H_Λ) (ΦΛ : Fin n₁ → V_Λ) :
    (metricBlock11 ιΛ ΦΛ).PosSemidef := Matrix.posSemidef_gramMass ιΛ.toLinearMap ΦΛ

/-- Positive semidefiniteness of `couplingBlockMatrix`. -/
theorem posSemidef_couplingBlockMatrix (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ)
    (ΦΩ : Fin n₀ → V_Ω) (ΦΛ : Fin n₁ → V_Λ) : (couplingBlockMatrix TΛ ιΛ ΦΩ ΦΛ).PosSemidef :=
  couplingBlockMatrix_eq_gramMass TΛ ιΛ ΦΩ ΦΛ ▸
    Matrix.posSemidef_gramMass (interfaceJumpOp TΛ ιΛ).toLinearMap (coupledBasis ΦΩ ΦΛ)

/-- Positive definiteness of the Galerkin `coupledSystemMatrix` for `K00.PosDef`, `K11.PosDef`,
and `ε ≥ 0`. -/
theorem posDef_coupledSystemMatrix_galerkin {K00 : Matrix (Fin n₀) (Fin n₀) ℝ}
    {K11 : Matrix (Fin n₁) (Fin n₁) ℝ} (hK00 : K00.PosDef) (hK11 : K11.PosDef)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ΦΩ : Fin n₀ → V_Ω) (ΦΛ : Fin n₁ → V_Λ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (coupledSystemMatrix K00 K11 (metricBlock00 TΛ ΦΩ) (metricBlock01 TΛ ιΛ ΦΩ ΦΛ)
      (metricBlock10 TΛ ιΛ ΦΩ ΦΛ) (metricBlock11 ιΛ ΦΛ) ε).PosDef :=
  (posDef_coupledDiagStiffness hK00 hK11).add_posSemidef
    ((posSemidef_couplingBlockMatrix TΛ ιΛ ΦΩ ΦΛ).smul
      (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hε))

/-- Nonsingularity of the Galerkin `coupledSystemMatrix` for `K00.PosDef`, `K11.PosDef`, and
`ε ≥ 0`. -/
theorem isUnit_coupledSystemMatrix_galerkin {K00 : Matrix (Fin n₀) (Fin n₀) ℝ}
    {K11 : Matrix (Fin n₁) (Fin n₁) ℝ} (hK00 : K00.PosDef) (hK11 : K11.PosDef)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ΦΩ : Fin n₀ → V_Ω) (ΦΛ : Fin n₁ → V_Λ)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsUnit (coupledSystemMatrix K00 K11 (metricBlock00 TΛ ΦΩ) (metricBlock01 TΛ ιΛ ΦΩ ΦΛ)
      (metricBlock10 TΛ ιΛ ΦΩ ΦΛ) (metricBlock11 ιΛ ΦΛ) ε) :=
  (posDef_coupledSystemMatrix_galerkin hK00 hK11 TΛ ιΛ ΦΩ ΦΛ hε).isUnit

end AssemblyAndPosDef

/-- Decoupled 3D metric-perturbed operator `C_h^μ = K_{h,00} + 2π ε M_{h,00}^μ`. -/
def decoupled3DMatrix (K00 M00 : Matrix (Fin n₀) (Fin n₀) ℝ) (ε : ℝ) : Matrix (Fin n₀) (Fin n₀) ℝ :=
  K00 + (2 * Real.pi * ε) • M00
theorem decoupled3DMatrix_def (K00 M00 : Matrix (Fin n₀) (Fin n₀) ℝ) (ε : ℝ) :
    decoupled3DMatrix K00 M00 ε = K00 + (2 * Real.pi * ε) • M00 := by rfl

/-- Decoupled 1D diagonal block `K_{h,11}^μ + 2π ε M_{h,11}^μ`. -/
def decoupled1DMatrix (K11 M11 : Matrix (Fin n₁) (Fin n₁) ℝ) (ε : ℝ) : Matrix (Fin n₁) (Fin n₁) ℝ :=
  K11 + (2 * Real.pi * ε) • M11

section GalerkinMatrixEquiv
variable {V_Ω V_Λ H_Λ : Type*} [SeminormedAddCommGroup V_Ω] [NormedSpace ℝ V_Ω]
  [SeminormedAddCommGroup V_Λ] [NormedSpace ℝ V_Λ]
  [NormedAddCommGroup H_Λ] [InnerProductSpace ℝ H_Λ]

/-- Exact Galerkin assembly of `continuousDecoupled3DBilin` as `decoupled3DMatrix`. -/
theorem galerkinStiffness_continuousDecoupled3DBilin (aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ)
    (TΛ : V_Ω →L[ℝ] H_Λ) (ε : ℝ) (ΦΩ : Fin n₀ → V_Ω) :
    Matrix.galerkinStiffness (continuousDecoupled3DBilin aΩ TΛ ε).toLinearMap₁₂ ΦΩ =
      decoupled3DMatrix (Matrix.galerkinStiffness aΩ.toLinearMap₁₂ ΦΩ) (metricBlock00 TΛ ΦΩ) ε := by
  ext i j; simp [decoupled3DMatrix, metricBlock00, smul_eq_mul, real_inner_comm]

/-- Equivalence between the discrete Galerkin variational system on basis test vectors and the
block matrix equation `coupledSystemMatrix *ᵥ u = F`. -/
theorem coupledSystemMatrix_mulVec_eq_iff (aΩ : V_Ω →L[ℝ] V_Ω →L[ℝ] ℝ)
    (aΛ : V_Λ →L[ℝ] V_Λ →L[ℝ] ℝ) (TΛ : V_Ω →L[ℝ] H_Λ) (ιΛ : V_Λ →L[ℝ] H_Λ) (ε : ℝ)
    (ΦΩ : Fin n₀ → V_Ω) (ΦΛ : Fin n₁ → V_Λ) (F : StrongDual ℝ (WithLp 2 (V_Ω × V_Λ)))
    (u : Fin n₀ ⊕ Fin n₁ → ℝ) :
    coupledSystemMatrix (Matrix.galerkinStiffness aΩ.toLinearMap₁₂ ΦΩ)
        (Matrix.galerkinStiffness aΛ.toLinearMap₁₂ ΦΛ) (metricBlock00 TΛ ΦΩ)
        (metricBlock01 TΛ ιΛ ΦΩ ΦΛ) (metricBlock10 TΛ ιΛ ΦΩ ΦΛ) (metricBlock11 ιΛ ΦΛ) ε *ᵥ u =
      (fun idx ↦ F (coupledBasis ΦΩ ΦΛ idx)) ↔
      ∀ idx : Fin n₀ ⊕ Fin n₁,
        mixedDimBilin aΩ aΛ TΛ ιΛ ε (∑ j, u j • coupledBasis ΦΩ ΦΛ j)
          (coupledBasis ΦΩ ΦΛ idx) = F (coupledBasis ΦΩ ΦΛ idx) := by
  rw [← galerkinStiffness_mixedDimBilin, funext_iff]
  refine forall_congr' fun idx ↦ ?_
  rw [Matrix.mulVec_galerkinStiffness_apply]; rfl

end GalerkinMatrixEquiv

/-- Positive definiteness of `decoupled3DMatrix` for `K00.PosDef`, `M00.PosSemidef`, and `ε ≥ 0`. -/
theorem posDef_decoupled3DMatrix {K00 M00 : Matrix (Fin n₀) (Fin n₀) ℝ} {ε : ℝ}
    (hK00 : K00.PosDef) (hM00 : M00.PosSemidef) (hε : 0 ≤ ε) :
    (decoupled3DMatrix K00 M00 ε).PosDef :=
  hK00.add_posSemidef (hM00.smul (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hε))

/-- Nonsingularity of `decoupled3DMatrix` for `K00.PosDef`, `M00.PosSemidef`, and `ε ≥ 0`. -/
theorem isUnit_decoupled3DMatrix {K00 M00 : Matrix (Fin n₀) (Fin n₀) ℝ} {ε : ℝ}
    (hK00 : K00.PosDef) (hM00 : M00.PosSemidef) (hε : 0 ≤ ε) :
    IsUnit (decoupled3DMatrix K00 M00 ε) := (posDef_decoupled3DMatrix hK00 hM00 hε).isUnit

/-- Positive definiteness of `decoupled1DMatrix` for `K11.PosDef`, `M11.PosSemidef`, and `ε ≥ 0`. -/
theorem posDef_decoupled1DMatrix {K11 M11 : Matrix (Fin n₁) (Fin n₁) ℝ} {ε : ℝ}
    (hK11 : K11.PosDef) (hM11 : M11.PosSemidef) (hε : 0 ≤ ε) :
    (decoupled1DMatrix K11 M11 ε).PosDef :=
  hK11.add_posSemidef (hM11.smul (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hε))

/-- Nonsingularity of `decoupled1DMatrix` for `K11.PosDef`, `M11.PosSemidef`, and `ε ≥ 0`. -/
theorem isUnit_decoupled1DMatrix {K11 M11 : Matrix (Fin n₁) (Fin n₁) ℝ} {ε : ℝ}
    (hK11 : K11.PosDef) (hM11 : M11.PosSemidef) (hε : 0 ≤ ε) :
    IsUnit (decoupled1DMatrix K11 M11 ε) := (posDef_decoupled1DMatrix hK11 hM11 hε).isUnit

/-- Block upper-triangular part `U_h^μ` of `coupledSystemMatrix`. -/
def coupledUpperTriPart (K00 : Matrix (Fin n₀) (Fin n₀) ℝ) (K11 : Matrix (Fin n₁) (Fin n₁) ℝ)
    (M00 : Matrix (Fin n₀) (Fin n₀) ℝ) (M01 : Matrix (Fin n₀) (Fin n₁) ℝ)
    (M11 : Matrix (Fin n₁) (Fin n₁) ℝ) (ε : ℝ) : Matrix (Fin n₀ ⊕ Fin n₁) (Fin n₀ ⊕ Fin n₁) ℝ :=
  Matrix.fromBlocks (decoupled3DMatrix K00 M00 ε) ((2 * Real.pi * ε) • M01) 0
    (decoupled1DMatrix K11 M11 ε)
theorem coupledUpperTriPart_def (K00 : Matrix (Fin n₀) (Fin n₀) ℝ)
    (K11 : Matrix (Fin n₁) (Fin n₁) ℝ) (M00 : Matrix (Fin n₀) (Fin n₀) ℝ)
    (M01 : Matrix (Fin n₀) (Fin n₁) ℝ) (M11 : Matrix (Fin n₁) (Fin n₁) ℝ) (ε : ℝ) :
    coupledUpperTriPart K00 K11 M00 M01 M11 ε =
      Matrix.fromBlocks (decoupled3DMatrix K00 M00 ε) ((2 * Real.pi * ε) • M01) 0
        (decoupled1DMatrix K11 M11 ε) := by rfl

/-- `coupledUpperTriPart` is a unit iff `decoupled3DMatrix` and `decoupled1DMatrix` are units. -/
theorem isUnit_coupledUpperTriPart {K00 M00 : Matrix (Fin n₀) (Fin n₀) ℝ}
    {K11 M11 : Matrix (Fin n₁) (Fin n₁) ℝ} {M01 : Matrix (Fin n₀) (Fin n₁) ℝ} {ε : ℝ} :
    IsUnit (coupledUpperTriPart K00 K11 M00 M01 M11 ε) ↔
      IsUnit (decoupled3DMatrix K00 M00 ε) ∧ IsUnit (decoupled1DMatrix K11 M11 ε) :=
  Matrix.isUnit_fromBlocks_zero₂₁

/-- Nonsingularity of `coupledUpperTriPart` for `K00, K11` `PosDef`, `M00, M11` `PosSemidef`, and
`ε ≥ 0`. -/
theorem isUnit_coupledUpperTriPart_of_posDef {K00 M00 : Matrix (Fin n₀) (Fin n₀) ℝ}
    {K11 M11 : Matrix (Fin n₁) (Fin n₁) ℝ} (M01 : Matrix (Fin n₀) (Fin n₁) ℝ) {ε : ℝ}
    (hK00 : K00.PosDef) (hM00 : M00.PosSemidef) (hK11 : K11.PosDef) (hM11 : M11.PosSemidef)
    (hε : 0 ≤ ε) : IsUnit (coupledUpperTriPart K00 K11 M00 M01 M11 ε) :=
  isUnit_coupledUpperTriPart.mpr
    ⟨isUnit_decoupled3DMatrix hK00 hM00 hε, isUnit_decoupled1DMatrix hK11 hM11 hε⟩

/-- Right-preconditioned coupled algebraic equivalence
`(A_h^μ (U_h^μ)⁻¹) z = F ↔ A_h^μ ((U_h^μ)⁻¹ z) = F`. -/
theorem coupledRightPrecond_mulVec_eq_iff (K00 M00 : Matrix (Fin n₀) (Fin n₀) ℝ)
    (K11 M11 : Matrix (Fin n₁) (Fin n₁) ℝ) (M01 : Matrix (Fin n₀) (Fin n₁) ℝ)
    (M10 : Matrix (Fin n₁) (Fin n₀) ℝ) (ε : ℝ) (F z : Fin n₀ ⊕ Fin n₁ → ℝ) :
    (coupledSystemMatrix K00 K11 M00 M01 M10 M11 ε *
        (coupledUpperTriPart K00 K11 M00 M01 M11 ε)⁻¹) *ᵥ z = F ↔
      coupledSystemMatrix K00 K11 M00 M01 M10 M11 ε *ᵥ
        ((coupledUpperTriPart K00 K11 M00 M01 M11 ε)⁻¹ *ᵥ z) = F :=
  Matrix.rightPrecond_mulVec_eq_iff _ _ F z

/-- Right-preconditioned coupled change of variables `(A_h^μ (U_h^μ)⁻¹) (U_h^μ u) = F ↔ A_h^μ u = F`
when `coupledUpperTriPart` is a unit. -/
theorem coupledRightPrecond_mulVec_mul_eq_iff {K00 M00 : Matrix (Fin n₀) (Fin n₀) ℝ}
    {K11 M11 : Matrix (Fin n₁) (Fin n₁) ℝ} {M01 : Matrix (Fin n₀) (Fin n₁) ℝ}
    (M10 : Matrix (Fin n₁) (Fin n₀) ℝ) {ε : ℝ}
    (hU : IsUnit (coupledUpperTriPart K00 K11 M00 M01 M11 ε)) (F u : Fin n₀ ⊕ Fin n₁ → ℝ) :
    (coupledSystemMatrix K00 K11 M00 M01 M10 M11 ε *
        (coupledUpperTriPart K00 K11 M00 M01 M11 ε)⁻¹) *ᵥ
      (coupledUpperTriPart K00 K11 M00 M01 M11 ε *ᵥ u) = F ↔
      coupledSystemMatrix K00 K11 M00 M01 M10 M11 ε *ᵥ u = F :=
  Matrix.rightPrecond_mulVec_mul_eq_iff hU F u

/-- Exact two-step back-substitution equivalence for `coupledUpperTriPart`. -/
theorem coupledUpperTriPart_mulVec_eq_iff (K00 M00 : Matrix (Fin n₀) (Fin n₀) ℝ)
    (K11 M11 : Matrix (Fin n₁) (Fin n₁) ℝ) (M01 : Matrix (Fin n₀) (Fin n₁) ℝ) (ε : ℝ)
    (zTilde0 z0 : Fin n₀ → ℝ) (zTilde1 z1 : Fin n₁ → ℝ) :
    coupledUpperTriPart K00 K11 M00 M01 M11 ε *ᵥ Sum.elim zTilde0 zTilde1 = Sum.elim z0 z1 ↔
      decoupled1DMatrix K11 M11 ε *ᵥ zTilde1 = z1 ∧
        decoupled3DMatrix K00 M00 ε *ᵥ zTilde0 = z0 - (2 * Real.pi * ε) • (M01 *ᵥ zTilde1) := by
  rw [coupledUpperTriPart, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, zero_add,
    Matrix.smul_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
  refine ⟨fun h ↦ ⟨funext fun k ↦ congrFun h (Sum.inr k),
    eq_sub_of_add_eq (funext fun i ↦ congrFun h (Sum.inl i))⟩, fun ⟨h1, h0⟩ ↦ ?_⟩
  ext (i | k)
  · exact congrFun (eq_sub_iff_add_eq.mp h0) i
  · exact congrFun h1 k

/-- Acceptable right-hand side set `ℬ ⊆ ℝ^{n₀}` of 3D forcing vectors `-2π ε M_{01,h}^μ x`
generated by solutions `x : Fin n₁ → ℝ` of `decoupled1DMatrix (K11 μ) (M11 μ) ε *ᵥ x = f1 μ`. -/
def acceptableRhsSet {P : Type*} (S : Set P) (K11 M11 : P → Matrix (Fin n₁) (Fin n₁) ℝ)
    (M01 : P → Matrix (Fin n₀) (Fin n₁) ℝ) (f1 : P → Fin n₁ → ℝ) (ε : ℝ) : Set (Fin n₀ → ℝ) :=
  {b | ∃ μ ∈ S, ∃ x : Fin n₁ → ℝ,
    decoupled1DMatrix (K11 μ) (M11 μ) ε *ᵥ x = f1 μ ∧ b = -(2 * Real.pi * ε) • (M01 μ *ᵥ x)}
@[simp, grind =] theorem mem_acceptableRhsSet_iff {P : Type*} {S : Set P}
    {K11 M11 : P → Matrix (Fin n₁) (Fin n₁) ℝ} {M01 : P → Matrix (Fin n₀) (Fin n₁) ℝ}
    {f1 : P → Fin n₁ → ℝ} {ε : ℝ} {b : Fin n₀ → ℝ} :
    b ∈ acceptableRhsSet S K11 M11 M01 f1 ε ↔ ∃ μ ∈ S, ∃ x : Fin n₁ → ℝ,
      decoupled1DMatrix (K11 μ) (M11 μ) ε *ᵥ x = f1 μ ∧
        b = -(2 * Real.pi * ε) • (M01 μ *ᵥ x) := by rfl

/-- When the coupled right-hand side has zero top block `z0 = 0`, any solution `zTilde1` of the 1D
step `decoupled1DMatrix (K11 μ) (M11 μ) ε *ᵥ zTilde1 = f1 μ` produces a decoupled 3D forcing vector
in `acceptableRhsSet`. -/
theorem mem_acceptableRhsSet_of_zero_top_block {P : Type*} {S : Set P}
    {K11 M11 : P → Matrix (Fin n₁) (Fin n₁) ℝ} {M01 : P → Matrix (Fin n₀) (Fin n₁) ℝ}
    {f1 : P → Fin n₁ → ℝ} {ε : ℝ} {μ : P} (hμ : μ ∈ S) {z0 : Fin n₀ → ℝ} (hz0 : z0 = 0)
    {zTilde1 : Fin n₁ → ℝ} (hz1 : decoupled1DMatrix (K11 μ) (M11 μ) ε *ᵥ zTilde1 = f1 μ) :
    z0 - (2 * Real.pi * ε) • (M01 μ *ᵥ zTilde1) ∈ acceptableRhsSet S K11 M11 M01 f1 ε :=
  ⟨μ, hμ, zTilde1, hz1, by rw [hz0, zero_sub, neg_smul]⟩

end DiscreteBlockSystem

end Papers.arxiv_2505_08491

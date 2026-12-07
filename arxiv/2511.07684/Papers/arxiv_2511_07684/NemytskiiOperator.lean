module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingye Li, Alex Bespalov, Jinglai Li,
   "Nemytskii neural operator: a nonlinear model reduction method for parametrized partial
   differential equations", arXiv:2511.07684v2, https://arxiv.org/abs/2511.07684. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.NemytskiiRegularity
public import Papers.arxiv_2511_07684.Activations
public import Papers.arxiv_2511_07684.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic

/-!
# Autonomous Nemytskii Neural Operators, Regularity Inheritance, and Pointwise Derivatives

This module formalizes Section 3 (`sec:method`) of Li, Bespalov, and Li (`arXiv:2511.07684v2`),
establishing:

* the autonomous Nemytskii (superposition) operator `Φ(ψ; θ)(x) := h(ψ(x); θ)` and its induced
  nonlinear approximation manifold (`Chaptermodel.tex`, §3.1, unnumbered displays),
* **Proposition 1 (`Regularity Inheritance`, `prop:regularity`)**: Sobolev `W^{1,p}(Ω)` membership
  of `Φ(ψ; θ)` when `ψ ∈ [W^{1,p}(Ω) ∩ L^∞(Ω)]^r` and `h(·; θ)` is locally Lipschitz on `ℝ^r`,
  including specialization to single-hidden-layer neural networks with any Remark 1 activation
  function (`ReLU`, `LeakyReLU`, `sigmoid`, `tanh`, `Swish`, `softplus`),
* **Proposition 2 (`Pointwise Structure`)**: explicit pointwise formulas for the weak spatial
  gradient `∇ u_θ(x) = J_ψ(x)ᵀ ∇_z h(ψ(x); θ)` and the parameter partial derivatives
  `∂ u_θ(x) / ∂ θ_i = ∂ h / ∂ θ_i (ψ(x); θ)` (`Chaptermodel.tex`, §3.1, unnumbered displays),
* the composite offline NNO architecture (`dimReductionFeatureMap`, `offlineNnoFeatureMap`), its
  Sobolev regularity inheritance, the weighted `W^{1,2}(Ω)` offline training objective
  `L_off(θ)` (`Eq. (3.6)`), and online adaptation (`Eq. (3.7)` and `Eq. (2.15)`), and
* explicit counterexample witnesses documenting the boundary hypotheses required in Propositions 1
  and 2 (`Papers/arxiv-2511.07684/README.md`, `## Formalization Notes`).

## Main declarations

* `Papers.«arxiv-2511.07684».nemytskiiOp`: pointwise autonomous Nemytskii operator.
* `Papers.«arxiv-2511.07684».nemytskiiSobolevFeatureMap`: evaluation of `h(·; θ)` on a tuple of
  `TauCeti.W1p` feature functions.
* `Papers.«arxiv-2511.07684».regularity_inheritance`: Proposition 1 (`prop:regularity`) for
  locally Lipschitz `h(·; θ)` on finite-measure domains (`1 ≤ p < ∞`).
* `Papers.«arxiv-2511.07684».regularity_inheritance_oneHiddenLayerMlp`: Remark 1 specialization
  to single-hidden-layer MLPs with any locally Lipschitz activation.
* `Papers.«arxiv-2511.07684».weakJacobianMatrix`: weak spatial Jacobian `J_ψ(x) ∈ ℝ^{r × d}`.
* `Papers.«arxiv-2511.07684».pointwise_spatial_gradient`: Proposition 2(1) weak spatial gradient
  chain rule `∇ u_θ(x) = J_ψ(x)ᵀ ∇_z h(ψ(x); θ)`.
* `Papers.«arxiv-2511.07684».pointwise_param_partial_deriv`: Proposition 2(2) pointwise
  parameter partial derivative identity.
* `Papers.«arxiv-2511.07684».offline_nno_regularity`: Sobolev regularity of the composite offline
  DR + SA + HN Nemytskii neural operator.
* `Papers.«arxiv-2511.07684».offlineSobolevLoss`: weighted `W^{1,2}(Ω)` offline training loss
  `L_off(θ)` (`Eq. (3.6)`), with nonnegativity and zero-loss characterization.

## Source correspondence

* `Chaptermodel.tex`, Section 3.1 (`sec:method`), Propositions 1–2, and Remark 1.
* `Chaptermodel.tex`, Section 3.2 (`sec:offline`), Eqs. `(3.1)`–`(3.6)` (`e:map:Phi`–`e:sobolev`).
* `Chaptermodel.tex`, Section 3.3, Eq. `(3.7)` (`e:sol_online`) and Eq. `(2.15)` (`e:loss_pinn`).

## Formalization notes

* Proposition 1 (`Chaptermodel.tex`, lines 330–342) omits the hypothesis that `Ω` has finite
  measure (or `h(0; θ) = 0`); see `counterexample_unbounded_domain_not_memLp`.
* Proposition 2(1) (`Chaptermodel.tex`, lines 403–411) requires differentiability of `h(·; θ)` at
  `ψ(x)` for a.e. `x ∈ Ω`; see `counterexample_nondiff_locus_kink`.
* Proposition 2(2) (`Chaptermodel.tex`, lines 413–422) requires differentiability of `h(ψ(x); ·)`
  at `θ` for a.e. `x ∈ Ω`; see `counterexample_param_nondiff_at_origin`.
-/

public section

namespace Papers.arxiv_2511_07684

open scoped BigOperators ENNReal NNReal Matrix Topology
open MeasureTheory TopologicalSpace

section NemytskiiDefinition

/-- Autonomous Nemytskii (superposition) operator `Φ(ψ; θ)(x) := h(ψ(x); θ)` acting pointwise on
a tuple of scalar feature functions `ψ : Fin r → E → ℝ` (`Chaptermodel.tex`, lines 316–318,
333–335). -/
noncomputable def nemytskiiOp {E Θ : Type*} {r : ℕ}
    (h : EuclideanSpace ℝ (Fin r) → Θ → ℝ) (ψ : Fin r → E → ℝ) (θ : Θ) (x : E) : ℝ :=
  h (WithLp.toLp 2 fun i => ψ i x) θ

theorem nemytskiiOp_def {E Θ : Type*} {r : ℕ}
    (h : EuclideanSpace ℝ (Fin r) → Θ → ℝ) (ψ : Fin r → E → ℝ) (θ : Θ) (x : E) :
    nemytskiiOp h ψ θ x = h (WithLp.toLp 2 fun i => ψ i x) θ := by
  unfold nemytskiiOp
  rfl

/-- Pointwise evaluation `x ↦ h(featureVector ψ x; θ)` of an autonomous Nemytskii operator on a
tuple of Sobolev feature functions `ψ : Fin r → TauCeti.W1p mu Omega p`. -/
noncomputable def nemytskiiSobolevFeatureMap {E Θ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {r : ℕ} (h : EuclideanSpace ℝ (Fin r) → Θ → ℝ)
    (ψ : Fin r → TauCeti.W1p mu Omega p) (θ : Θ) (x : E) : ℝ :=
  h (W1p.NemytskiiOperator.featureVector ψ x) θ

/-- Nemytskii solution approximation manifold
`ℳ_NNO := { u ∈ W^{1,p}(Ω) | ∃ θ ∈ Θ_set, u = Φ(ψ; θ) a.e. on Ω }` (`Chaptermodel.tex`,
Section 3.1). -/
def nemytskiiManifold {E Θ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {r : ℕ} (h : EuclideanSpace ℝ (Fin r) → Θ → ℝ)
    (ψ : Fin r → TauCeti.W1p mu Omega p) (Θ_set : Set Θ) :
    Set (TauCeti.W1p mu Omega p) :=
  { u | ∃ θ ∈ Θ_set, TauCeti.W1p.value u =ᵐ[mu.restrict Omega]
    nemytskiiSobolevFeatureMap h ψ θ }

@[simp]
theorem mem_nemytskiiManifold_iff {E Θ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {r : ℕ} {h : EuclideanSpace ℝ (Fin r) → Θ → ℝ}
    {ψ : Fin r → TauCeti.W1p mu Omega p} {Θ_set : Set Θ}
    {u : TauCeti.W1p mu Omega p} :
    u ∈ nemytskiiManifold h ψ Θ_set ↔
      ∃ θ ∈ Θ_set, TauCeti.W1p.value u =ᵐ[mu.restrict Omega]
        nemytskiiSobolevFeatureMap h ψ θ := by
  unfold nemytskiiManifold
  rfl

end NemytskiiDefinition

section RegularityInheritance

variable {E Θ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Proposition 1 (Regularity Inheritance, `prop:regularity`, `Chaptermodel.tex`, lines
330–342).** Let `Ω ⊂ E` be a finite-measure open domain (`mu Ω ≠ ⊤`), let `1 ≤ p < ∞`, and let
`ψ ∈ [W^{1,p}(Ω) ∩ L^∞(Ω)]^r` (`‖featureVector ψ x‖ ≤ R` almost everywhere on `Ω`). If
`h(·; θ) : ℝ^r → ℝ` is locally Lipschitz on `ℝ^r`, then `Φ(ψ; θ) ∈ W^{1,p}(Ω) ∩ L^∞(Ω)`. -/
theorem regularity_inheritance {r : ℕ} (hp : p ≠ (∞ : ℝ≥0∞))
    (hfin : mu (Omega : Set E) ≠ ⊤)
    (h : EuclideanSpace ℝ (Fin r) → Θ → ℝ) (θ : Θ)
    (hh : LocallyLipschitz fun z => h z θ)
    (ψ : Fin r → TauCeti.W1p mu Omega p) {R : ℝ}
    (hbound : ∀ᵐ x ∂mu.restrict Omega, ‖W1p.NemytskiiOperator.featureVector ψ x‖ ≤ R) :
    ∃ u : TauCeti.W1p mu Omega p,
      (TauCeti.W1p.value u =ᵐ[mu.restrict Omega] nemytskiiSobolevFeatureMap h ψ θ) ∧
      MemLp (TauCeti.W1p.value u) ⊤ (mu.restrict Omega) :=
  W1p.NemytskiiRegularity.exists_comp_of_locallyLipschitz hp hfin hh ψ hbound

/-- **Regularity inheritance for `C^1` globally Lipschitz Nemytskii kernels (`1 ≤ p < ∞`,
including `p = 1` and unbounded domains when `h(0; θ) = 0`).** -/
theorem regularity_inheritance_smooth_or_zero {r : ℕ} (hp : p ≠ (∞ : ℝ≥0∞))
    (h : EuclideanSpace ℝ (Fin r) → Θ → ℝ) (θ : Θ)
    (hh_smooth : ContDiff ℝ 1 fun z => h z θ)
    {M : ℝ≥0} (hh_lip : ∀ z : EuclideanSpace ℝ (Fin r),
      ‖fderiv ℝ (fun w => h w θ) z‖₊ ≤ M)
    (ψ : Fin r → TauCeti.W1p mu Omega p)
    (hfin : mu (Omega : Set E) ≠ ⊤ ∨ h 0 θ = 0) :
    ∃ u : TauCeti.W1p mu Omega p,
      (TauCeti.W1p.value u =ᵐ[mu.restrict Omega] nemytskiiSobolevFeatureMap h ψ θ) ∧
      ‖TauCeti.W1p.gradient u‖ ≤ (M : ℝ) * ∑ i : Fin r, ‖TauCeti.W1p.gradient (ψ i)‖ := by
  obtain ⟨u, hval, _, hgrad_le⟩ :=
    W1p.NemytskiiOperator.exists_comp_of_contDiff_of_lipschitzWith hp hh_smooth hh_lip ψ hfin
  exact ⟨u, hval, hgrad_le⟩

/-- **Remark 1 (`Chaptermodel.tex`, lines 430–434).** Any single-hidden-layer feedforward neural
network `oneHiddenLayerMlp σ W₁ b₁ W₂ b₂` equipped with a locally Lipschitz activation function `σ`
(such as `relu`, `leakyRelu α`, `sigmoid`, `tanhAct`, `swish`, or `softplus`) preserves
`W^{1,p}(Ω)` regularity on finite-measure domains (`1 ≤ p < ∞`). -/
theorem regularity_inheritance_oneHiddenLayerMlp {r m : ℕ}
    (hp : p ≠ (∞ : ℝ≥0∞)) (hfin : mu (Omega : Set E) ≠ ⊤)
    (W₁ : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b₁ : EuclideanSpace ℝ (Fin m))
    (W₂ : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ) (b₂ : ℝ)
    {σ : ℝ → ℝ} (hσ : LocallyLipschitz σ)
    (ψ : Fin r → TauCeti.W1p mu Omega p) {R : ℝ}
    (hbound : ∀ᵐ x ∂mu.restrict Omega, ‖W1p.NemytskiiOperator.featureVector ψ x‖ ≤ R) :
    ∃ u : TauCeti.W1p mu Omega p,
      TauCeti.W1p.value u =ᵐ[mu.restrict Omega]
        fun x => oneHiddenLayerMlp σ W₁ b₁ W₂ b₂ (W1p.NemytskiiOperator.featureVector ψ x) := by
  obtain ⟨u, hval, _⟩ := W1p.NemytskiiRegularity.exists_comp_of_locallyLipschitz hp hfin
    (oneHiddenLayerMlp_locallyLipschitz hσ W₁ b₁ W₂ b₂) ψ hbound
  exact ⟨u, hval⟩

end RegularityInheritance

section PointwiseStructure

/-- Weak spatial Jacobian matrix `J_ψ(x) ∈ ℝ^{r × d}` whose `i`-th row is `∇ ψ_i(x)^⊤`, i.e.
`(J_ψ(x))_{i, j} = ∂ ψ_i(x) / ∂ x_j` (`Chaptermodel.tex`, Proposition 2, line 392). -/
noncomputable def weakJacobianMatrix {d r : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (ψ : Fin r → TauCeti.W1p mu Omega p)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin r) (Fin d) ℝ :=
  Matrix.of fun i j => TauCeti.W1p.gradient (ψ i) x j

theorem weakJacobianMatrix_apply {d r : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (ψ : Fin r → TauCeti.W1p mu Omega p)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin r) (j : Fin d) :
    weakJacobianMatrix ψ x i j = TauCeti.W1p.gradient (ψ i) x j := by
  unfold weakJacobianMatrix
  rfl

/-- Coordinate gradient vector `∇_z g(z) ∈ ℝ^r` of a scalar function `g : ℝ^r → ℝ`, defined in
coordinates by `(∇_z g(z))_i = ∂ g(z) / ∂ z_i = Df(z)(e_i)`. -/
noncomputable def featureGrad {r : ℕ} (g : EuclideanSpace ℝ (Fin r) → ℝ)
    (z : EuclideanSpace ℝ (Fin r)) : Fin r → ℝ :=
  fun i => fderiv ℝ g z (EuclideanSpace.single i 1)

theorem featureGrad_apply {r : ℕ} (g : EuclideanSpace ℝ (Fin r) → ℝ)
    (z : EuclideanSpace ℝ (Fin r)) (i : Fin r) :
    featureGrad g z i = fderiv ℝ g z (EuclideanSpace.single i 1) := by
  unfold featureGrad
  rfl

/-- **Proposition 2, Part 1 (`Pointwise Structure — Spatial Gradient`, `Chaptermodel.tex`,
lines 403–411).** Under the hypotheses of Proposition 1 (`1 ≤ p < ∞`, `‖ψ(x)‖ < R` a.e. on `Ω`,
`h(·; θ)` locally Lipschitz on `ℝ^r`, and differentiable at `ψ(x)` for a.e. `x ∈ Ω`), the weak
spatial gradient of `u_θ(x) = h(ψ(x); θ)` satisfies
`∇ u_θ(x) = J_ψ(x)ᵀ ∇_z h(ψ(x); θ)` almost everywhere on `Ω`. -/
theorem pointwise_spatial_gradient {Θ : Type*} {d r : ℕ}
    {mu : Measure (EuclideanSpace ℝ (Fin d))} [mu.IsAddHaarMeasure]
    {Omega : Opens (EuclideanSpace ℝ (Fin d))} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : p ≠ (∞ : ℝ≥0∞))
    (h : EuclideanSpace ℝ (Fin r) → Θ → ℝ) (θ : Θ)
    (hh_lip : LocallyLipschitz fun z => h z θ)
    (ψ : Fin r → TauCeti.W1p mu Omega p) {R : ℝ}
    (hbound : ∀ᵐ x ∂mu.restrict Omega, ‖W1p.NemytskiiOperator.featureVector ψ x‖ < R)
    (hdiff : ∀ᵐ x ∂mu.restrict Omega,
      DifferentiableAt ℝ (fun z => h z θ) (W1p.NemytskiiOperator.featureVector ψ x))
    (hfin : mu (Omega : Set (EuclideanSpace ℝ (Fin d))) ≠ ⊤ ∨ h 0 θ = 0) :
    ∃ u_θ : TauCeti.W1p mu Omega p,
      (TauCeti.W1p.value u_θ =ᵐ[mu.restrict Omega] nemytskiiSobolevFeatureMap h ψ θ) ∧
      (∀ᵐ x ∂mu.restrict Omega, ∀ j : Fin d,
        TauCeti.W1p.gradient u_θ x j =
          ((weakJacobianMatrix ψ x)ᵀ *ᵥ
            featureGrad (fun z => h z θ) (W1p.NemytskiiOperator.featureVector ψ x)) j) := by
  obtain ⟨u_θ, hval, hgrad⟩ :=
    W1p.NemytskiiRegularity.exists_comp_of_locallyLipschitz_ae_diff
      (u := ψ) (g := fun z => h z θ) hp hh_lip hbound hdiff hfin
  refine ⟨u_θ, hval, ?_⟩
  filter_upwards [hgrad] with x hx j
  rw [hx]
  have hcoord : ∀ y : EuclideanSpace ℝ (Fin d),
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        ((fderiv ℝ (fun z => h z θ) (W1p.NemytskiiOperator.featureVector ψ x)).comp
          (W1p.NemytskiiOperator.featureFDeriv ψ x))) j =
      fderiv ℝ (fun z => h z θ) (W1p.NemytskiiOperator.featureVector ψ x)
        (W1p.NemytskiiOperator.featureFDeriv ψ x (EuclideanSpace.single j 1)) := by
    intro _
    have hinner_coord : ∀ w : EuclideanSpace ℝ (Fin d),
        w j = inner ℝ w (EuclideanSpace.single j (1 : ℝ)) := by
      intro w
      rw [EuclideanSpace.inner_single_right, one_mul]
      simp
    rw [hinner_coord, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply]
  rw [hcoord (TauCeti.W1p.gradient u_θ x)]
  have hbasis_expand :
      W1p.NemytskiiOperator.featureFDeriv ψ x (EuclideanSpace.single j 1) =
        ∑ i : Fin r, (weakJacobianMatrix ψ x i j) • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · simp [EuclideanSpace.single, W1p.NemytskiiOperator.featureFDeriv_apply,
        weakJacobianMatrix_apply, EuclideanSpace.inner_single_right]
    · intro i _ hik
      simp [EuclideanSpace.single, hik.symm]
    · intro hk
      exact False.elim (hk (Finset.mem_univ k))
  rw [hbasis_expand, map_sum]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, weakJacobianMatrix_apply,
    featureGrad_apply, map_smul, smul_eq_mul]

/-- **Proposition 2, Part 2 (`Pointwise Structure — Parameter Partial Derivatives`,
`Chaptermodel.tex`, lines 413–422).** For `u_θ(x) = h(ψ(x); θ)` with `θ ∈ ℝ^ℓ`, whenever
`h(ψ(x); ·)` is differentiable at `θ₀` for almost every `x ∈ Ω`, the partial derivative of
`u_θ(x)` with respect to `θ_i` exists and equals
`∂ h / ∂ θ_i (ψ(x); θ₀)` almost everywhere on `Ω`. -/
theorem pointwise_param_partial_deriv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {r ℓ : ℕ} (h : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin ℓ) → ℝ)
    (ψ : Fin r → TauCeti.W1p mu Omega p) (θ₀ : EuclideanSpace ℝ (Fin ℓ))
    (hdiff : ∀ᵐ x ∂mu.restrict Omega,
      DifferentiableAt ℝ (fun θ : EuclideanSpace ℝ (Fin ℓ) =>
        h (W1p.NemytskiiOperator.featureVector ψ x) θ) θ₀)
    (i : Fin ℓ) :
    ∀ᵐ x ∂mu.restrict Omega,
      HasDerivAt (fun t : ℝ =>
        nemytskiiSobolevFeatureMap h ψ (θ₀ + t • EuclideanSpace.single i 1) x)
        (fderiv ℝ (fun θ : EuclideanSpace ℝ (Fin ℓ) =>
          h (W1p.NemytskiiOperator.featureVector ψ x) θ) θ₀
          (EuclideanSpace.single i 1)) 0 ∧
      deriv (fun t : ℝ =>
        nemytskiiSobolevFeatureMap h ψ (θ₀ + t • EuclideanSpace.single i 1) x) 0 =
        fderiv ℝ (fun θ : EuclideanSpace ℝ (Fin ℓ) =>
          h (W1p.NemytskiiOperator.featureVector ψ x) θ) θ₀
          (EuclideanSpace.single i 1) := by
  filter_upwards [hdiff] with x hx
  have h_line : HasDerivAt (fun t : ℝ => θ₀ + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    have hsmul : HasDerivAt (fun t : ℝ => t • EuclideanSpace.single i (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single i (1 : ℝ)) 0 :=
      (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
    simpa only [one_smul] using hsmul.const_add θ₀
  have hx' : HasFDerivAt
      (fun θ : EuclideanSpace ℝ (Fin ℓ) =>
        h (W1p.NemytskiiOperator.featureVector ψ x) θ)
      (fderiv ℝ (fun θ : EuclideanSpace ℝ (Fin ℓ) =>
        h (W1p.NemytskiiOperator.featureVector ψ x) θ) θ₀)
      (θ₀ + (0 : ℝ) • EuclideanSpace.single i 1) := by
    simpa only [zero_smul, add_zero] using hx.hasFDerivAt
  have hderiv : HasDerivAt (fun t : ℝ =>
      nemytskiiSobolevFeatureMap h ψ (θ₀ + t • EuclideanSpace.single i 1) x)
      (fderiv ℝ (fun θ : EuclideanSpace ℝ (Fin ℓ) =>
        h (W1p.NemytskiiOperator.featureVector ψ x) θ) θ₀
        (EuclideanSpace.single i 1)) 0 :=
    hx'.comp_hasDerivAt 0 h_line
  exact ⟨hderiv, hderiv.deriv⟩

end PointwiseStructure

section OfflineAndOnlineNNO

/-- Dimension-reduction Nemytskii operator `Ψ(ψ'; θ_DR)(x) = g(ψ'(x); θ_DR) ∈ ℝ^r` mapping `r'`
initial reduced-basis feature functions `ψ'` to `r` actual feature functions (`Chaptermodel.tex`,
Eq. `(3.2)`, `e:Phi_NNO`). -/
noncomputable def dimReductionFeatureMap {E Θ_DR : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {r' r : ℕ} (g : EuclideanSpace ℝ (Fin r') → Θ_DR → EuclideanSpace ℝ (Fin r))
    (ψ' : Fin r' → TauCeti.W1p mu Omega p) (θ_DR : Θ_DR) (x : E) :
    EuclideanSpace ℝ (Fin r) :=
  g (W1p.NemytskiiOperator.featureVector ψ' x) θ_DR

/-- Composite offline Nemytskii neural operator predictor
`u_off(x, μ; θ_DR, θ_HN) = h(g(ψ'(x); θ_DR); σ(μ; θ_HN))` combining the dimension-reduction
network `g`, the hypernetwork `σ`, and the solution-approximation network `h`
(`Chaptermodel.tex`, Eq. `(3.5)`). -/
noncomputable def offlineNnoFeatureMap {E Y Θ_DR Θ_SA Θ_HN : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {r' r : ℕ}
    (g : EuclideanSpace ℝ (Fin r') → Θ_DR → EuclideanSpace ℝ (Fin r))
    (h : EuclideanSpace ℝ (Fin r) → Θ_SA → ℝ)
    (σ : Y → Θ_HN → Θ_SA)
    (ψ' : Fin r' → TauCeti.W1p mu Omega p)
    (μ : Y) (θ_DR : Θ_DR) (θ_HN : Θ_HN) (x : E) : ℝ :=
  h (dimReductionFeatureMap g ψ' θ_DR x) (σ μ θ_HN)

/-- **Sobolev regularity of the composite offline NNO predictor (`Chaptermodel.tex`, Eq.
`(3.5)`).** When the initial feature vector `ψ' ∈ [W^{1,p}(Ω) ∩ L^∞(Ω)]^{r'}` on a
finite-measure domain `Ω` (`1 ≤ p < ∞`) is composed with a locally Lipschitz dimension-reduction
map `g(·; θ_DR)` and a locally Lipschitz solution-approximation network `h(·; σ(μ; θ_HN))`, the
resulting offline prediction `u_off(·, μ; θ_DR, θ_HN)` belongs to `W^{1,p}(Ω)`. -/
theorem offline_nno_regularity {E Y Θ_DR Θ_SA Θ_HN : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {r' r : ℕ} (hp : p ≠ (∞ : ℝ≥0∞))
    (hfin : mu (Omega : Set E) ≠ ⊤)
    (g : EuclideanSpace ℝ (Fin r') → Θ_DR → EuclideanSpace ℝ (Fin r))
    (h : EuclideanSpace ℝ (Fin r) → Θ_SA → ℝ)
    (σ : Y → Θ_HN → Θ_SA)
    (ψ' : Fin r' → TauCeti.W1p mu Omega p)
    (μ : Y) (θ_DR : Θ_DR) (θ_HN : Θ_HN)
    (hg : LocallyLipschitz fun z' => g z' θ_DR)
    (hh : LocallyLipschitz fun z => h z (σ μ θ_HN))
    {R : ℝ}
    (hbound : ∀ᵐ x ∂mu.restrict Omega, ‖W1p.NemytskiiOperator.featureVector ψ' x‖ ≤ R) :
    ∃ u_off : TauCeti.W1p mu Omega p,
      TauCeti.W1p.value u_off =ᵐ[mu.restrict Omega]
        offlineNnoFeatureMap g h σ ψ' μ θ_DR θ_HN := by
  obtain ⟨u_off, hval, _⟩ :=
    W1p.NemytskiiRegularity.exists_comp_of_locallyLipschitz hp hfin (hh.comp hg) ψ' hbound
  exact ⟨u_off, hval⟩

/-- Weighted `W^{1,2}(Ω)` Sobolev offline training loss
`L_off = ∑_{i=1}^N (‖u_off^{(i)} - u_h^{(i)}‖_{L^2(Ω)}^2`
`+ λ_∇ ‖∇ u_off^{(i)} - ∇ u_h^{(i)}‖_{L^2(Ω)}^2)` (`Chaptermodel.tex`, Eq. `(3.6)`,
`e:sobolev`). -/
noncomputable def offlineSobolevLoss {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {N : ℕ} (lamGrad : ℝ)
    (u_pred u_ref : Fin N → TauCeti.W1p mu Omega 2) : ℝ :=
  ∑ i : Fin N,
    (‖TauCeti.W1p.value (u_pred i) - TauCeti.W1p.value (u_ref i)‖ ^ 2 +
      lamGrad * ‖TauCeti.W1p.gradient (u_pred i) - TauCeti.W1p.gradient (u_ref i)‖ ^ 2)

theorem offlineSobolevLoss_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {N : ℕ} {lamGrad : ℝ} (hlam : 0 ≤ lamGrad)
    (u_pred u_ref : Fin N → TauCeti.W1p mu Omega 2) :
    0 ≤ offlineSobolevLoss lamGrad u_pred u_ref := by
  unfold offlineSobolevLoss
  refine Finset.sum_nonneg fun i _ => ?_
  exact add_nonneg (sq_nonneg _) (mul_nonneg hlam (sq_nonneg _))

/-- For strictly positive gradient weight `λ_∇ > 0`, the offline Sobolev loss vanishes if and
only if every predicted Sobolev function `u_pred i` agrees with its high-fidelity reference
`u_ref i` in `W^{1,2}(Ω)`. -/
theorem offlineSobolevLoss_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E}
    {N : ℕ} {lamGrad : ℝ} (hlam : 0 < lamGrad)
    (u_pred u_ref : Fin N → TauCeti.W1p mu Omega 2) :
    offlineSobolevLoss lamGrad u_pred u_ref = 0 ↔ ∀ i : Fin N, u_pred i = u_ref i := by
  unfold offlineSobolevLoss
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    add_nonneg (sq_nonneg _) (mul_nonneg hlam.le (sq_nonneg _))]
  simp only [Finset.mem_univ, forall_true_left]
  constructor
  · intro h i
    have hi := h i
    have hval0 : ‖TauCeti.W1p.value (u_pred i) - TauCeti.W1p.value (u_ref i)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖TauCeti.W1p.value (u_pred i) - TauCeti.W1p.value (u_ref i)‖,
        sq_nonneg ‖TauCeti.W1p.gradient (u_pred i) - TauCeti.W1p.gradient (u_ref i)‖]
    have hgrad0 : ‖TauCeti.W1p.gradient (u_pred i) - TauCeti.W1p.gradient (u_ref i)‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖TauCeti.W1p.value (u_pred i) - TauCeti.W1p.value (u_ref i)‖,
        sq_nonneg ‖TauCeti.W1p.gradient (u_pred i) - TauCeti.W1p.gradient (u_ref i)‖]
    have hv_eq : TauCeti.W1p.value (u_pred i) = TauCeti.W1p.value (u_ref i) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hval0))
    have hg_eq : TauCeti.W1p.gradient (u_pred i) = TauCeti.W1p.gradient (u_ref i) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hgrad0))
    exact TauCeti.W1p.ext hv_eq hg_eq
  · intro h i
    simp [h i]

/-- Online stage NNO representation `u_on(x; θ_SA) = h(ψ_off(x); θ_SA)` with fixed offline-trained
feature functions `ψ_off` and tunable solution-network parameters `θ_SA` (`Chaptermodel.tex`,
Section 3.3, Eq. `(3.7)`, `e:sol_online`). -/
noncomputable def onlineNnoFeatureMap {E Θ_SA : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {r : ℕ} (h : EuclideanSpace ℝ (Fin r) → Θ_SA → ℝ)
    (ψ_off : Fin r → TauCeti.W1p mu Omega p) (θ_SA : Θ_SA) (x : E) : ℝ :=
  h (W1p.NemytskiiOperator.featureVector ψ_off x) θ_SA

/-- When `ψ_off` realizes the offline dimension-reduction features `g(ψ'(x); θ_DR)`, initializing
the online parameters at the hypernetwork prediction `θ_SA^(0) = σ(μ^*; θ_HN)` reproduces the
offline NNO prediction identically (`Chaptermodel.tex`, Section 3.3). -/
theorem onlineNnoFeatureMap_init_eq_offline {E Y Θ_DR Θ_SA Θ_HN : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {r' r : ℕ}
    (g : EuclideanSpace ℝ (Fin r') → Θ_DR → EuclideanSpace ℝ (Fin r))
    (h : EuclideanSpace ℝ (Fin r) → Θ_SA → ℝ)
    (σ : Y → Θ_HN → Θ_SA)
    (ψ' : Fin r' → TauCeti.W1p mu Omega p)
    (ψ_off : Fin r → TauCeti.W1p mu Omega p)
    (μ_star : Y) (θ_DR : Θ_DR) (θ_HN : Θ_HN)
    (hfeat : ∀ (k : Fin r) (x : E),
      TauCeti.W1p.value (ψ_off k) x = dimReductionFeatureMap g ψ' θ_DR x k) (x : E) :
    onlineNnoFeatureMap h ψ_off (σ μ_star θ_HN) x =
      offlineNnoFeatureMap g h σ ψ' μ_star θ_DR θ_HN x := by
  unfold onlineNnoFeatureMap offlineNnoFeatureMap
  congr 1
  ext k
  rw [W1p.NemytskiiOperator.featureVector_apply, hfeat k x]

/-- Online variational PINN objective
`L_PINN(θ_SA) = ∑_{i=1}^k ⟨𝒩(u_on(·; θ_SA), μ^*), v_i⟩^2 + λ_BC ‖u_on - b‖_{L^2(∂Ω)}^2`
used to adapt the lightweight reconstruction network `h(·; θ_SA)` during the online stage
(`Chaptermodel.tex`, Section 3.3, line 541). -/
noncomputable def onlinePinnLoss {E V Y Θ_SA X_bdry : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace X_bdry]
    {r k : ℕ} (𝒩 : V → Y → StrongDual ℝ V)
    (toSobolev : (E → ℝ) → V)
    (h : EuclideanSpace ℝ (Fin r) → Θ_SA → ℝ)
    (ψ_off : Fin r → TauCeti.W1p mu Omega p)
    (evalBdry : Θ_SA → X_bdry → ℝ) (b : X_bdry → Y → ℝ) (σ : Measure X_bdry)
    (v_test : Fin k → V) (lam_BC : ℝ) (μ_star : Y) (θ_SA : Θ_SA) : ℝ :=
  weakPinnLoss 𝒩 (fun θ => toSobolev (onlineNnoFeatureMap h ψ_off θ))
    evalBdry b σ v_test lam_BC μ_star θ_SA

theorem onlinePinnLoss_nonneg {E V Y Θ_SA X_bdry : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {mu : Measure E} [mu.IsAddHaarMeasure] {Omega : Opens E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace X_bdry]
    {r k : ℕ} (𝒩 : V → Y → StrongDual ℝ V)
    (toSobolev : (E → ℝ) → V)
    (h : EuclideanSpace ℝ (Fin r) → Θ_SA → ℝ)
    (ψ_off : Fin r → TauCeti.W1p mu Omega p)
    (evalBdry : Θ_SA → X_bdry → ℝ) (b : X_bdry → Y → ℝ) (σ : Measure X_bdry)
    (v_test : Fin k → V) {lam_BC : ℝ} (hlam : 0 ≤ lam_BC) (μ_star : Y) (θ_SA : Θ_SA) :
    0 ≤ onlinePinnLoss 𝒩 toSobolev h ψ_off evalBdry b σ v_test lam_BC μ_star θ_SA :=
  weakPinnLoss_nonneg 𝒩 _ evalBdry b σ v_test hlam μ_star θ_SA

end OfflineAndOnlineNNO

section BoundaryCounterexamples

/-- **Counterexample witness for Proposition 1 (`Chaptermodel.tex`, lines 330–342).**
On the unbounded domain `Ω = ℝ` (`volume Ω = ⊤`), the constant kernel `h(z, ()) = 1` is locally
Lipschitz and `ψ = 0 ∈ [W^{1,2}(ℝ) ∩ L^∞(ℝ)]^1` satisfies `‖featureVector ψ x‖ ≤ 0` a.e., yet
there is no `u ∈ W^{1,2}(ℝ)` whose value agrees a.e. with `nemytskiiSobolevFeatureMap h ψ ()`.
Thus Proposition 1 requires `Ω` to have finite measure (`mu Ω ≠ ⊤`) or `h(0; θ) = 0`. -/
theorem counterexample_unbounded_domain_not_memLp :
    let E := EuclideanSpace ℝ (Fin 1)
    let Omega : Opens E := ⊤
    let h : E → Unit → ℝ := fun _ _ => 1
    let ψ : Fin 1 → TauCeti.W1p volume Omega 2 := fun _ => 0
    LocallyLipschitz (fun z => h z ()) ∧
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        ‖W1p.NemytskiiOperator.featureVector ψ x‖ ≤ 0) ∧
      ¬ ∃ u : TauCeti.W1p volume Omega 2,
        TauCeti.W1p.value u =ᵐ[volume.restrict (Omega : Set E)]
          nemytskiiSobolevFeatureMap h ψ () := by
  intro E Omega h ψ
  refine ⟨(LipschitzWith.const (1 : ℝ)).locallyLipschitz, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Omega : Set E))] with x hx
    have h0 : TauCeti.W1p.value (ψ 0) x = 0 := by
      change TauCeti.W1p.value 0 x = 0
      rw [TauCeti.W1p.value_zero]
      exact hx
    calc
      ‖W1p.NemytskiiOperator.featureVector ψ x‖
        ≤ ∑ i : Fin 1, |TauCeti.W1p.value (ψ i) x| :=
          W1p.NemytskiiOperator.norm_featureVector_le_sum ψ x
      _ = 0 := by
          simp [h0]
  · rintro ⟨u, hu⟩
    have hmem : MemLp (nemytskiiSobolevFeatureMap h ψ ()) 2
        (volume.restrict (Omega : Set E)) :=
      (Lp.memLp (TauCeti.W1p.value u)).ae_eq hu
    have hfn : nemytskiiSobolevFeatureMap h ψ () = fun _ : E => (1 : ℝ) := rfl
    rw [hfn, show (Omega : Set E) = Set.univ from rfl, Measure.restrict_univ,
      memLp_const_iff (by norm_num) (by norm_num)] at hmem
    rcases hmem with h1 | htop
    · exact one_ne_zero h1
    · simp at htop

/-- **Counterexample witness for Proposition 2(1) (`Chaptermodel.tex`, lines 403–411).**
The kernel `h((z₁, z₂), ()) = |z₁| + z₂` is locally Lipschitz on `ℝ²` and differentiable off
`{z₁ = 0}`, yet for `ψ(x) = (0, x₂) ∈ [W^{1,2}(B(0,1)) ∩ L^∞(B(0,1))]²`, `ψ(x)` lies in the
non-differentiability locus `{z₁ = 0}` a.e. on `B(0, 1)`, so `h(·, ())` is a.e. non-differentiable
at `ψ(x)` and the `fderiv`-based spatial gradient chain rule fails (`∇ u_θ = (0, 1)` whereas
`J_ψᵀ featureGrad = (0, 0)`). -/
theorem counterexample_nondiff_locus_kink :
    let E := EuclideanSpace ℝ (Fin 2)
    let Omega : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let h : E → Unit → ℝ := fun z _ => |z 0| + z 1
    LocallyLipschitz (fun z => h z ()) ∧
      (∀ z : E, z 0 ≠ 0 → DifferentiableAt ℝ (fun w => h w ()) z) ∧
      ∃ ψ : Fin 2 → TauCeti.W1p volume Omega 2,
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          ‖W1p.NemytskiiOperator.featureVector ψ x‖ < 1) ∧
        (∀ᵐ x ∂volume.restrict (Omega : Set E),
          ¬ DifferentiableAt ℝ (fun z => h z ())
            (W1p.NemytskiiOperator.featureVector ψ x)) ∧
        ¬ ∃ u_θ : TauCeti.W1p volume Omega 2,
          (TauCeti.W1p.value u_θ =ᵐ[volume.restrict (Omega : Set E)]
            nemytskiiSobolevFeatureMap h ψ ()) ∧
          (∀ᵐ x ∂volume.restrict (Omega : Set E), ∀ j : Fin 2,
            TauCeti.W1p.gradient u_θ x j =
              ((weakJacobianMatrix ψ x)ᵀ *ᵥ
                featureGrad (fun z => h z ())
                  (W1p.NemytskiiOperator.featureVector ψ x)) j) := by
  intro E Omega h
  let coord : Fin 2 → E →L[ℝ] ℝ := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap
  have hlip : LocallyLipschitz (fun z => h z ()) := by
    refine LipschitzWith.locallyLipschitz (K := 2) ?_
    rw [lipschitzWith_iff_dist_le_mul]
    intro z w
    rw [Real.dist_eq, dist_eq_norm]
    have h0 : |z 0 - w 0| ≤ ‖z - w‖ := by
      rw [show z 0 - w 0 = (z - w) 0 from (congrFun (WithLp.ofLp_sub 2 z w) 0).symm,
        ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (z - w) 0
    have h1 : |z 1 - w 1| ≤ ‖z - w‖ := by
      rw [show z 1 - w 1 = (z - w) 1 from (congrFun (WithLp.ofLp_sub 2 z w) 1).symm,
        ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (z - w) 1
    have habs : |(|z 0| - |w 0|)| ≤ |z 0 - w 0| := abs_abs_sub_abs_le_abs_sub (z 0) (w 0)
    have htri : |(|z 0| + z 1) - (|w 0| + w 1)| ≤ |(|z 0| - |w 0|)| + |z 1 - w 1| := by
      have heq : (|z 0| + z 1) - (|w 0| + w 1) = (|z 0| - |w 0|) + (z 1 - w 1) := by ring
      rw [heq]
      exact abs_add_le _ _
    change |(|z 0| + z 1) - (|w 0| + w 1)| ≤ (2 : ℝ) * ‖z - w‖
    linarith
  have hdiff_away : ∀ z : E, z 0 ≠ 0 → DifferentiableAt ℝ (fun w => h w ()) z := by
    intro z hz
    have heq : (fun w : E => h w ()) = fun w : E => |coord 0 w| + coord 1 w := rfl
    rw [heq]
    exact ((differentiableAt_abs hz).comp z (coord 0).differentiableAt).add
      (coord 1).differentiableAt
  obtain ⟨ψ₁, hψ₁_val, hψ₁_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := volume) (Omega := Omega) (p := 2) Metric.isBounded_ball (coord 1)
  let ψ : Fin 2 → TauCeti.W1p volume Omega 2 := fun i => if i = 0 then 0 else ψ₁
  have hfv_ae : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      x ∈ Metric.ball (0 : E) 1 ∧
      W1p.NemytskiiOperator.featureVector ψ x = EuclideanSpace.single 1 (x 1) := by
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet,
      Lp.coeFn_zero ℝ 2 (volume.restrict (Omega : Set E)), hψ₁_val] with x hx h0 hx1
    refine ⟨hx, ?_⟩
    ext i
    fin_cases i
    · rw [W1p.NemytskiiOperator.featureVector_apply]
      have hψ0 : ψ ⟨0, by decide⟩ = 0 := rfl
      dsimp only
      rw [hψ0, TauCeti.W1p.value_zero]
      change (0 : Lp ℝ 2 (volume.restrict (Omega : Set E))) x = _
      rw [h0]
      simp [EuclideanSpace.single]
    · rw [W1p.NemytskiiOperator.featureVector_apply]
      have hψ1 : ψ ⟨1, by decide⟩ = ψ₁ := rfl
      dsimp only
      rw [hψ1, hx1]
      have hcoord1 : coord 1 x = x 1 := rfl
      rw [hcoord1]
      simp [EuclideanSpace.single]
  have hbound : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      ‖W1p.NemytskiiOperator.featureVector ψ x‖ < 1 := by
    filter_upwards [hfv_ae] with x ⟨hx, hfv⟩
    rw [hfv]
    have hnorm : ‖EuclideanSpace.single (1 : Fin 2) (x 1)‖ = |x 1| := by
      simp [Real.norm_eq_abs]
    have hx1_le : |x 1| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1
    have hx_lt : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    linarith
  have hnondiff_single : ∀ y : ℝ,
      ¬ DifferentiableAt ℝ (fun z : E => h z ()) (EuclideanSpace.single 1 y) := by
    intro y hdiff
    have hdiff0 : DifferentiableAt ℝ (fun z : E => h z ())
        (EuclideanSpace.single 1 y + (0 : ℝ) • EuclideanSpace.single 0 1) := by
      simpa using hdiff
    have hline : DifferentiableAt ℝ
        (fun t : ℝ => h (EuclideanSpace.single 1 y + t • EuclideanSpace.single 0 1) ())
        (0 : ℝ) := by
      refine hdiff0.comp (x := (0 : ℝ))
        (f := fun t : ℝ => EuclideanSpace.single 1 y + t • EuclideanSpace.single 0 1) ?_
      exact (differentiableAt_const _).add ((differentiableAt_id).smul_const _)
    have hfn : (fun t : ℝ => h (EuclideanSpace.single 1 y + t • EuclideanSpace.single 0 1) ()) =
        fun t : ℝ => |t| + y := by
      ext t
      have hadd : ∀ a b : E, (a + b).ofLp = a.ofLp + b.ofLp := fun a b => WithLp.ofLp_add 2 a b
      have hsmul : ∀ (c : ℝ) (a : E), (c • a).ofLp = c • a.ofLp :=
        fun c a => WithLp.ofLp_smul 2 c a
      simp [h, hadd, hsmul, EuclideanSpace.single]
    rw [hfn] at hline
    have habs : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
      simpa using hline.sub_const y
    exact not_differentiableAt_abs_zero habs
  have hnondiff_ae : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      ¬ DifferentiableAt ℝ (fun z => h z ()) (W1p.NemytskiiOperator.featureVector ψ x) := by
    filter_upwards [hfv_ae] with x ⟨_, hfv⟩
    rw [hfv]
    exact hnondiff_single (x 1)
  have hno_chain : ¬ ∃ u_θ : TauCeti.W1p volume Omega 2,
      (TauCeti.W1p.value u_θ =ᵐ[volume.restrict (Omega : Set E)]
        nemytskiiSobolevFeatureMap h ψ ()) ∧
      (∀ᵐ x ∂volume.restrict (Omega : Set E), ∀ j : Fin 2,
        TauCeti.W1p.gradient u_θ x j =
          ((weakJacobianMatrix ψ x)ᵀ *ᵥ
            featureGrad (fun z => h z ())
              (W1p.NemytskiiOperator.featureVector ψ x)) j) := by
    rintro ⟨u_θ, hu_val, hu_grad⟩
    have hval_eq_ψ₁ : TauCeti.W1p.value u_θ =ᵐ[volume.restrict (Omega : Set E)]
        TauCeti.W1p.value ψ₁ := by
      filter_upwards [hu_val, hfv_ae, hψ₁_val] with x hux ⟨_, hfv⟩ hx1
      rw [hux]
      change h (W1p.NemytskiiOperator.featureVector ψ x) () = TauCeti.W1p.value ψ₁ x
      rw [hfv, hx1]
      have hcoord1 : coord 1 x = x 1 := rfl
      rw [hcoord1]
      simp [h, EuclideanSpace.single]
    have hu_eq : u_θ = ψ₁ := TauCeti.W1p.ext_value (Lp.ext hval_eq_ψ₁)
    have hne0 : volume.restrict (Omega : Set E) ≠ 0 := by
      intro hzero
      have hpos : 0 < volume (Metric.ball (0 : E) 1) :=
        Metric.measure_ball_pos volume 0 one_pos
      have h0 : volume (Metric.ball (0 : E) 1) = 0 := by
        have := congrArg (fun m : Measure E => m Set.univ) hzero
        simpa [Omega, Measure.restrict_apply_univ] using this
      exact hpos.ne' h0
    have : (ae (volume.restrict (Omega : Set E))).NeBot := ae_neBot.mpr hne0
    have hcontra : ∀ᵐ x ∂volume.restrict (Omega : Set E), (1 : ℝ) = 0 := by
      filter_upwards [hu_grad, hψ₁_grad, hnondiff_ae] with x hgx hψx hnd
      have h1 := hgx 1
      rw [hu_eq, hψx] at h1
      have hdual : ((InnerProductSpace.toDual ℝ E).symm (coord 1)) 1 = (1 : ℝ) := by
        have hinner : ∀ w : E, w 1 = inner ℝ w (EuclideanSpace.single 1 (1 : ℝ)) := by
          intro w
          rw [EuclideanSpace.inner_single_right, one_mul]
          simp
        rw [hinner, InnerProductSpace.toDual_symm_apply]
        have hcoord1 : coord 1 (EuclideanSpace.single 1 (1 : ℝ)) =
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 := rfl
        rw [hcoord1]
        simp [EuclideanSpace.single]
      have hfzero : featureGrad (fun z => h z ())
          (W1p.NemytskiiOperator.featureVector ψ x) = 0 := by
        ext k
        rw [featureGrad_apply, fderiv_zero_of_not_differentiableAt hnd]
        rfl
      rw [hdual, hfzero, Matrix.mulVec_zero, Pi.zero_apply] at h1
      exact h1
    obtain ⟨_, h10⟩ := hcontra.exists
    exact one_ne_zero h10
  exact ⟨hlip, hdiff_away, ψ, hbound, hnondiff_ae, hno_chain⟩

/-- **Counterexample witness for Proposition 2(2) (`Chaptermodel.tex`, lines 413–422).**
For `h(z, θ) = max |z 0| |θ 0|` on `Ω = B(0, 1) ⊂ ℝ`, `h(·, θ)` is locally Lipschitz for every
`θ`, and for every `z ≠ 0` (hence Lebesgue-a.e. `z`), `θ ↦ h(z, θ)` is differentiable at `0`;
yet for `ψ = 0 ∈ [W^{1,2}(Ω) ∩ L^∞(Ω)]^1`, `θ ↦ nemytskiiSobolevFeatureMap h ψ θ x = |θ 0|`
is non-differentiable at `θ = 0` a.e. on `Ω` and admits no directional derivative at `0`. -/
theorem counterexample_param_nondiff_at_origin :
    let E := EuclideanSpace ℝ (Fin 1)
    let Omega : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let h : E → E → ℝ := fun z θ => max |z 0| |θ 0|
    let ψ : Fin 1 → TauCeti.W1p volume Omega 2 := fun _ => 0
    (∀ θ : E, LocallyLipschitz fun z => h z θ) ∧
      (∀ z : E, z 0 ≠ 0 → DifferentiableAt ℝ (fun θ => h z θ) 0) ∧
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        ‖W1p.NemytskiiOperator.featureVector ψ x‖ ≤ 0) ∧
      (∀ᵐ x ∂volume.restrict (Omega : Set E),
        ¬ DifferentiableAt ℝ (fun θ : E => nemytskiiSobolevFeatureMap h ψ θ x) 0) ∧
      ¬ ∃ g : ℝ, ∀ᵐ x ∂volume.restrict (Omega : Set E),
        HasDerivAt (fun t : ℝ =>
          nemytskiiSobolevFeatureMap h ψ (0 + t • EuclideanSpace.single 0 1) x) g 0 := by
  intro E Omega h ψ
  have hlip : ∀ θ : E, LocallyLipschitz fun z => h z θ := by
    intro θ
    refine LipschitzWith.locallyLipschitz (K := 1) ?_
    rw [lipschitzWith_iff_dist_le_mul]
    intro z w
    rw [Real.dist_eq, dist_eq_norm, NNReal.coe_one, one_mul]
    have h0 : |z 0 - w 0| ≤ ‖z - w‖ := by
      rw [show z 0 - w 0 = (z - w) 0 from (congrFun (WithLp.ofLp_sub 2 z w) 0).symm,
        ← Real.norm_eq_abs]
      exact PiLp.norm_apply_le (z - w) 0
    exact (abs_max_sub_max_le_abs |z 0| |w 0| |θ 0|).trans
      ((abs_abs_sub_abs_le_abs_sub (z 0) (w 0)).trans h0)
  have hdiff_away : ∀ z : E, z 0 ≠ 0 → DifferentiableAt ℝ (fun θ => h z θ) 0 := by
    intro z hz
    have hz_pos : 0 < |z 0| := abs_pos.mpr hz
    have hev : (fun θ : E => h z θ) =ᶠ[𝓝 (0 : E)] fun _ : E => |z 0| := by
      refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : E) hz_pos) ?_
      intro θ hθ
      rw [Metric.mem_ball, dist_zero_right] at hθ
      have hθ0 : |θ 0| ≤ ‖θ‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le θ 0
      exact max_eq_left (hθ0.trans_lt hθ).le
    exact (differentiableAt_const |z 0|).congr_of_eventuallyEq hev
  have hval0 : ∀ᵐ x ∂volume.restrict (Omega : Set E), TauCeti.W1p.value (ψ 0) x = 0 := by
    filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Omega : Set E))] with x hx
    change TauCeti.W1p.value 0 x = 0
    rw [TauCeti.W1p.value_zero]
    exact hx
  have hbound : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      ‖W1p.NemytskiiOperator.featureVector ψ x‖ ≤ 0 := by
    filter_upwards [hval0] with x hx
    calc
      ‖W1p.NemytskiiOperator.featureVector ψ x‖
        ≤ ∑ i : Fin 1, |TauCeti.W1p.value (ψ i) x| :=
          W1p.NemytskiiOperator.norm_featureVector_le_sum ψ x
      _ = 0 := by
          simp [hx]
  have hnondiff_ae : ∀ᵐ x ∂volume.restrict (Omega : Set E),
      ¬ DifferentiableAt ℝ (fun θ : E => nemytskiiSobolevFeatureMap h ψ θ x) 0 := by
    filter_upwards [hval0] with x hx hdiff
    have hline : DifferentiableAt ℝ
        (fun t : ℝ => nemytskiiSobolevFeatureMap h ψ (t • EuclideanSpace.single 0 (1 : ℝ)) x)
        (0 : ℝ) := by
      have hdiff0 : DifferentiableAt ℝ
          (fun θ : E => nemytskiiSobolevFeatureMap h ψ θ x)
          ((0 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)) := by
        simpa using hdiff
      exact hdiff0.comp (0 : ℝ) ((differentiableAt_id).smul_const _)
    have hfn :
        (fun t : ℝ => nemytskiiSobolevFeatureMap h ψ (t • EuclideanSpace.single 0 (1 : ℝ)) x) =
          fun t : ℝ => |t| := by
      ext t
      change max |W1p.NemytskiiOperator.featureVector ψ x 0|
        |(t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0| = |t|
      rw [W1p.NemytskiiOperator.featureVector_apply, hx, abs_zero]
      simp [EuclideanSpace.single]
    rw [hfn] at hline
    exact not_differentiableAt_abs_zero hline
  have hno_deriv : ¬ ∃ g : ℝ, ∀ᵐ x ∂volume.restrict (Omega : Set E),
      HasDerivAt (fun t : ℝ =>
        nemytskiiSobolevFeatureMap h ψ (0 + t • EuclideanSpace.single 0 1) x) g 0 := by
    rintro ⟨g, hg⟩
    have hne0 : volume.restrict (Omega : Set E) ≠ 0 := by
      intro hzero
      have hpos : 0 < volume (Metric.ball (0 : E) 1) :=
        Metric.measure_ball_pos volume 0 one_pos
      have h0 : volume (Metric.ball (0 : E) 1) = 0 := by
        have := congrArg (fun m : Measure E => m Set.univ) hzero
        simpa [Omega, Measure.restrict_apply_univ] using this
      exact hpos.ne' h0
    have : (ae (volume.restrict (Omega : Set E))).NeBot := ae_neBot.mpr hne0
    have hcomb : ∀ᵐ x ∂volume.restrict (Omega : Set E),
        HasDerivAt (fun t : ℝ => |t|) g 0 := by
      filter_upwards [hg, hval0] with x hxg hx
      have hfn : (fun t : ℝ =>
          nemytskiiSobolevFeatureMap h ψ (0 + t • EuclideanSpace.single 0 1) x) =
          fun t : ℝ => |t| := by
        ext t
        change max |W1p.NemytskiiOperator.featureVector ψ x 0|
          |((0 : E) + t • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0| = |t|
        rw [W1p.NemytskiiOperator.featureVector_apply, hx, abs_zero]
        simp [EuclideanSpace.single]
      rwa [hfn] at hxg
    obtain ⟨_, hderiv_abs⟩ := hcomb.exists
    exact not_differentiableAt_abs_zero hderiv_abs.differentiableAt
  exact ⟨hlip, hdiff_away, hbound, hnondiff_ae, hno_deriv⟩

end BoundaryCounterexamples

section NonVacuity

/-- Joint non-vacuity witness for Propositions 1 and 2, Remark 1 (both smooth `Real.tanh` and
nonsmooth `Real.relu` networks), and `offline_nno_regularity` on the open unit ball
`Ω = B(0, 1) ⊂ ℝ²` with non-constant coordinate feature functions `ψ(x) = (x₁ / 2, x₂ / 2)` for
both `p = 2` and `p = 1`. -/
theorem nemytskii_propositions_nonvacuous :
    let E := EuclideanSpace ℝ (Fin 2)
    let Omega : Opens E := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    let h : E → E → ℝ := fun z θ => Real.tanh (z 0 + θ 0) + Real.tanh (z 1 + θ 1)
    ∃ (ψ₂ : Fin 2 → TauCeti.W1p volume Omega 2)
      (ψ₁ : Fin 2 → TauCeti.W1p volume Omega 1),
      (∃ u : TauCeti.W1p volume Omega 2,
        TauCeti.W1p.value u =ᵐ[volume.restrict Omega] nemytskiiSobolevFeatureMap h ψ₂ 0 ∧
        MemLp (TauCeti.W1p.value u) ⊤ (volume.restrict Omega)) ∧
      (∃ u₁ : TauCeti.W1p volume Omega 1,
        TauCeti.W1p.value u₁ =ᵐ[volume.restrict Omega] nemytskiiSobolevFeatureMap h ψ₁ 0 ∧
        MemLp (TauCeti.W1p.value u₁) ⊤ (volume.restrict Omega)) ∧
      (∃ u_relu : TauCeti.W1p volume Omega 2,
        TauCeti.W1p.value u_relu =ᵐ[volume.restrict Omega]
          fun x => oneHiddenLayerMlp Real.relu (ContinuousLinearMap.id ℝ E) 0
            (innerSL ℝ (WithLp.toLp 2 ![1, 1])) 0 (W1p.NemytskiiOperator.featureVector ψ₂ x)) ∧
      (∃ u_grad : TauCeti.W1p volume Omega 2,
        (TauCeti.W1p.value u_grad =ᵐ[volume.restrict Omega]
          nemytskiiSobolevFeatureMap h ψ₂ 0) ∧
        (∀ᵐ x ∂volume.restrict Omega, ∀ j : Fin 2,
          TauCeti.W1p.gradient u_grad x j =
            ((weakJacobianMatrix ψ₂ x)ᵀ *ᵥ
              featureGrad (fun z => h z 0) (W1p.NemytskiiOperator.featureVector ψ₂ x)) j)) ∧
      (∀ i : Fin 2, ∀ᵐ x ∂volume.restrict Omega,
        HasDerivAt (fun t : ℝ =>
          nemytskiiSobolevFeatureMap h ψ₂ (0 + t • EuclideanSpace.single i 1) x)
          (fderiv ℝ (fun θ : E => h (W1p.NemytskiiOperator.featureVector ψ₂ x) θ) 0
            (EuclideanSpace.single i 1)) 0 ∧
        deriv (fun t : ℝ =>
          nemytskiiSobolevFeatureMap h ψ₂ (0 + t • EuclideanSpace.single i 1) x) 0 =
          fderiv ℝ (fun θ : E => h (W1p.NemytskiiOperator.featureVector ψ₂ x) θ) 0
            (EuclideanSpace.single i 1)) ∧
      (∃ u_off : TauCeti.W1p volume Omega 2,
        TauCeti.W1p.value u_off =ᵐ[volume.restrict Omega]
          offlineNnoFeatureMap (fun z' (_ : Unit) => z') h (fun (_ : Unit) θ => θ)
            ψ₂ () () 0) := by
  intro E Omega h
  have hfin : volume (Omega : Set E) ≠ ⊤ :=
    ((measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : E) 1).measure_lt_top).ne
  let coord : Fin 2 → E →L[ℝ] ℝ := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearMap
  let L : Fin 2 → E →L[ℝ] ℝ := fun i => (1 / 2 : ℝ) • coord i
  have hex₂ : ∀ i : Fin 2, ∃ v : TauCeti.W1p volume Omega 2,
      TauCeti.W1p.value v =ᵐ[volume.restrict Omega] L i ∧
      TauCeti.W1p.gradient v =ᵐ[volume.restrict Omega]
        fun _ => (InnerProductSpace.toDual ℝ E).symm (L i) := fun i =>
    TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap Metric.isBounded_ball (L i)
  have hex₁ : ∀ i : Fin 2, ∃ v : TauCeti.W1p volume Omega 1,
      TauCeti.W1p.value v =ᵐ[volume.restrict Omega] L i ∧
      TauCeti.W1p.gradient v =ᵐ[volume.restrict Omega]
        fun _ => (InnerProductSpace.toDual ℝ E).symm (L i) := fun i =>
    TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap Metric.isBounded_ball (L i)
  choose ψ₂ hψ₂_val _ using hex₂
  choose ψ₁ hψ₁_val _ using hex₁
  have hbound₂_lt : ∀ᵐ x ∂volume.restrict Omega,
      ‖W1p.NemytskiiOperator.featureVector ψ₂ x‖ < 1 := by
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet, hψ₂_val 0, hψ₂_val 1]
      with x hx hx0 hx1
    have hfv : W1p.NemytskiiOperator.featureVector ψ₂ x = (1 / 2 : ℝ) • x := by
      ext i
      fin_cases i
      · simp [W1p.NemytskiiOperator.featureVector_apply, hx0, L, coord]
        rfl
      · simp [W1p.NemytskiiOperator.featureVector_apply, hx1, L, coord]
        rfl
    rw [hfv, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hx_norm : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    linarith
  have hbound₂_le : ∀ᵐ x ∂volume.restrict Omega, ‖W1p.NemytskiiOperator.featureVector ψ₂ x‖ ≤ 1 :=
    hbound₂_lt.mono fun _ hx => hx.le
  have hbound₁_le : ∀ᵐ x ∂volume.restrict Omega,
      ‖W1p.NemytskiiOperator.featureVector ψ₁ x‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem Omega.isOpen.measurableSet, hψ₁_val 0, hψ₁_val 1]
      with x hx hx0 hx1
    have hfv : W1p.NemytskiiOperator.featureVector ψ₁ x = (1 / 2 : ℝ) • x := by
      ext i
      fin_cases i
      · simp [W1p.NemytskiiOperator.featureVector_apply, hx0, L, coord]
        rfl
      · simp [W1p.NemytskiiOperator.featureVector_apply, hx1, L, coord]
        rfl
    rw [hfv, norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hx_norm : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
    linarith
  have hcont_z : ∀ θ : E, ContDiff ℝ ⊤ fun z : E => h z θ := by
    intro θ
    have heq : (fun z : E => h z θ) =
        fun z => Real.tanh (coord 0 z + θ 0) + Real.tanh (coord 1 z + θ 1) := rfl
    rw [heq]
    exact (NeuralNetwork.contDiff_tanh.comp ((coord 0).contDiff.add contDiff_const)).add
      (NeuralNetwork.contDiff_tanh.comp ((coord 1).contDiff.add contDiff_const))
  have hcont_θ : ∀ z : E, ContDiff ℝ ⊤ fun θ : E => h z θ := by
    intro z
    have heq : (fun θ : E => h z θ) =
        fun θ => Real.tanh (z 0 + coord 0 θ) + Real.tanh (z 1 + coord 1 θ) := rfl
    rw [heq]
    exact (NeuralNetwork.contDiff_tanh.comp (contDiff_const.add (coord 0).contDiff)).add
      (NeuralNetwork.contDiff_tanh.comp (contDiff_const.add (coord 1).contDiff))
  have hlip_z : LocallyLipschitz fun z : E => h z 0 :=
    ((hcont_z 0).of_le le_top).locallyLipschitz
  have hdiff_z : ∀ᵐ x ∂volume.restrict Omega,
      DifferentiableAt ℝ (fun z => h z 0) (W1p.NemytskiiOperator.featureVector ψ₂ x) :=
    Filter.Eventually.of_forall fun x => (hcont_z 0).differentiable (by decide) _
  have hdiff_θ : ∀ᵐ x ∂volume.restrict Omega,
      DifferentiableAt ℝ (fun θ : E => h (W1p.NemytskiiOperator.featureVector ψ₂ x) θ) 0 :=
    Filter.Eventually.of_forall fun x => (hcont_θ _).differentiable (by decide) 0
  refine ⟨ψ₂, ψ₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact regularity_inheritance (by norm_num) hfin h 0 hlip_z ψ₂ hbound₂_le
  · exact regularity_inheritance ENNReal.one_ne_top hfin h 0 hlip_z ψ₁ hbound₁_le
  · exact regularity_inheritance_oneHiddenLayerMlp (by norm_num) hfin
      (ContinuousLinearMap.id ℝ E) 0 (innerSL ℝ (WithLp.toLp 2 ![1, 1])) 0
      relu_locallyLipschitz ψ₂ hbound₂_le
  · exact pointwise_spatial_gradient (by norm_num) h 0 hlip_z ψ₂ hbound₂_lt hdiff_z
      (Or.inl hfin)
  · exact fun i => pointwise_param_partial_deriv h ψ₂ 0 hdiff_θ i
  · exact offline_nno_regularity (by norm_num) hfin
      (fun z' (_ : Unit) => z') h (fun (_ : Unit) θ => θ) ψ₂ () () 0
      LipschitzWith.id.locallyLipschitz hlip_z hbound₂_le

end NonVacuity

end Papers.arxiv_2511_07684

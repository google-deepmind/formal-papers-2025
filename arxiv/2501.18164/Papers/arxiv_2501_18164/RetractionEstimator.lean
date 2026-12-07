module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanata Oowada, Hideaki Iiduka, "Faster
   Convergence of Riemannian Stochastic Gradient Descent with Increasing Batch Size",
   arXiv:2501.18164 (v6), https://arxiv.org/abs/2501.18164. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Optimization.RiemannianGradient.Smoothness
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Probability.ProbabilityMassFunction.Finite

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Retractions, Retraction Smoothness, Bounded-Variance Estimators, and Minibatch Variance Reduction

Formalization of Section 2 (`main.tex:102–122`) and the minibatch probability foundations of
Appendix D (`main.tex:583–619`) of Kanata Oowada and Hideaki Iiduka, *Faster Convergence of
Riemannian Stochastic Gradient Descent with Increasing Batch Size*, `arXiv:2501.18164v6`, proved
under standard Lean axioms:

1. **Retractions on a Riemannian manifold (Definition 1)**: `IsRetraction` requiring `R x 0 = x` and
   `D(R_x)(0_x) = id_{T_x M}` via `HasMFDerivAt`, together with `isRetraction_riemannianExp`
   showing that the Riemannian exponential map `riemannianExp I M` is a retraction.
2. **Retraction smoothness (Assumption 1, `main.tex:110`)**: `IsRetractionSmooth` formalizing the
   quadratic upper model bound
   `f (R x v) ≤ f x + ⟪grad f x, v⟫_x + (L_r / 2) * ‖v‖_x ^ 2`, and the Boumal Corollary 10.54
   criterion `isRetractionSmooth_riemannianExp_of_hasRiemannianLipschitzGrad`.
3. **Empirical risk and bounded-variance stochastic gradient estimators (Assumption 2,
   `main.tex:118`)**: `empiricalRisk`, finite-distribution expectation and variance
   `expectPi`, `expectPiVec`, and `varPiVec` on canonical `PMF (Fin N)`,
   `IsBoundedVarianceEstimator`, and uniform-distribution verification
   `isBoundedVarianceEstimator_uniformFintype` on `PMF.uniformFintype (Fin N)`.
4. **Minibatch gradient and variance reduction under i.i.d. product sampling**: `BatchSample`,
   `batchWeight`, `expectBatch`, `expectBatchVec`, `minibatchGrad`, unbiasedness
   `expectBatchVec_minibatchGrad`, inner-product expectation `expectBatch_inner_minibatchGrad`,
   minibatch variance identity and bound `expectBatch_norm_sub_minibatchGrad_sq_eq` /
   `expectBatch_norm_sub_minibatchGrad_sq_le` (`σ ^ 2 / b`), and second-moment bound
   `expectBatch_norm_minibatchGrad_sq_le`.

## Main declarations

* `Papers.arxiv_2501_18164.IsRetraction`,
  `Papers.arxiv_2501_18164.isRetraction_riemannianExp`
* `Papers.arxiv_2501_18164.IsRetractionSmooth`,
  `Papers.arxiv_2501_18164.isRetractionSmooth_riemannianExp_of_hasRiemannianLipschitzGrad`
* `Papers.arxiv_2501_18164.empiricalRisk`,
  `Papers.arxiv_2501_18164.expectPi`,
  `Papers.arxiv_2501_18164.expectPiVec`,
  `Papers.arxiv_2501_18164.varPiVec`,
  `Papers.arxiv_2501_18164.IsBoundedVarianceEstimator`,
  `Papers.arxiv_2501_18164.isBoundedVarianceEstimator_uniformFintype`
* `Papers.arxiv_2501_18164.BatchSample`,
  `Papers.arxiv_2501_18164.batchWeight`,
  `Papers.arxiv_2501_18164.minibatchGrad`,
  `Papers.arxiv_2501_18164.expectBatchVec_minibatchGrad`,
  `Papers.arxiv_2501_18164.expectBatch_norm_sub_minibatchGrad_sq_eq`,
  `Papers.arxiv_2501_18164.expectBatch_norm_sub_minibatchGrad_sq_le`,
  `Papers.arxiv_2501_18164.expectBatch_norm_minibatchGrad_sq_le`

## Source correspondence

* Section 2 (`main.tex:106`), Definition 1 (Retraction): `IsRetraction`,
  `isRetraction_riemannianExp`.
* Section 2 (`main.tex:110`), Assumption 1: `IsRetractionSmooth`,
  `isRetractionSmooth_riemannianExp_of_hasRiemannianLipschitzGrad`.
* Section 2 (`main.tex:118`), Assumption 2: `IsBoundedVarianceEstimator`,
  `isBoundedVarianceEstimator_uniformFintype`.
* Appendix D (`main.tex:583–619`): `batchWeight`, `expectBatch`,
  `minibatchGrad`, `expectBatch_norm_sub_minibatchGrad_sq_eq`,
  `expectBatch_norm_sub_minibatchGrad_sq_le`, `expectBatch_norm_minibatchGrad_sq_le`.
-/

public section

open Bundle Finset Function Manifold Metric Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold RealInnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2501_18164

/-! ### 1. Retractions on a Riemannian Manifold -/

section Retraction

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Self-charted-space structure on the normed tangent space `TangentSpace I x`. -/
local instance instChartedSpaceTangentSpaceSelf (x : M) :
    ChartedSpace (TangentSpace I x) (TangentSpace I x) :=
  chartedSpaceSelf (TangentSpace I x)

/-- A map `R : (x : M) → TangentSpace I x → M` on a Riemannian manifold `M` is a **retraction** if
for every base point `x : M`, (I) `R x 0 = x`, and (II) under the canonical identification
`NormedSpace.fromTangentSpace` of `T_{0_x}(T_x M)` with `T_x M`, `R x` has manifold derivative equal
to the identity at `0 : TangentSpace I x`. -/
def IsRetraction (R : (x : M) → TangentSpace I x → M) : Prop :=
  (∀ x : M, R x 0 = x) ∧
    ∀ x : M, HasMFDerivAt 𝓘(ℝ, TangentSpace I x) I (R x) 0
      (NormedSpace.fromTangentSpace (0 : TangentSpace I x)).toContinuousLinearMap

/-- Definitional unfolding of `IsRetraction`. -/
theorem isRetraction_def (R : (x : M) → TangentSpace I x → M) :
    IsRetraction I R =
      ((∀ x : M, R x 0 = x) ∧
        ∀ x : M, HasMFDerivAt 𝓘(ℝ, TangentSpace I x) I (R x) 0
          (NormedSpace.fromTangentSpace (0 : TangentSpace I x)).toContinuousLinearMap) := by
  unfold IsRetraction; rfl

/-- Characterization of `IsRetraction`. -/
@[simp, grind =]
theorem isRetraction_iff {R : (x : M) → TangentSpace I x → M} :
    IsRetraction I R ↔
      (∀ x : M, R x 0 = x) ∧
        ∀ x : M, HasMFDerivAt 𝓘(ℝ, TangentSpace I x) I (R x) 0
          (NormedSpace.fromTangentSpace (0 : TangentSpace I x)).toContinuousLinearMap := Iff.rfl

variable {I}

/-- First retraction property (I): `R x 0 = x`. -/
theorem IsRetraction.apply_zero {R : (x : M) → TangentSpace I x → M}
    (hR : IsRetraction I R) (x : M) : R x 0 = x :=
  hR.1 x

/-- Second retraction property (II): `R x` has derivative equal to the canonical identity at `0`. -/
theorem IsRetraction.hasMFDerivAt_zero {R : (x : M) → TangentSpace I x → M}
    (hR : IsRetraction I R) (x : M) :
    HasMFDerivAt 𝓘(ℝ, TangentSpace I x) I (R x) 0
      (NormedSpace.fromTangentSpace (0 : TangentSpace I x)).toContinuousLinearMap :=
  hR.2 x

/-- The manifold differential `mfderiv` of a retraction at `0_x` is the canonical identity of
`T_x M`. -/
theorem IsRetraction.mfderiv_zero {R : (x : M) → TangentSpace I x → M}
    (hR : IsRetraction I R) (x : M) :
    mfderiv 𝓘(ℝ, TangentSpace I x) I (R x) 0 =
      (NormedSpace.fromTangentSpace (0 : TangentSpace I x)).toContinuousLinearMap :=
  (hR.hasMFDerivAt_zero x).mfderiv

/-- Evaluating the manifold differential of a retraction at `0_x` on `v : TangentSpace I x` returns
`v`. -/
theorem IsRetraction.mfderiv_apply_zero {R : (x : M) → TangentSpace I x → M}
    (hR : IsRetraction I R) (x : M) (v : TangentSpace I x) :
    mfderiv 𝓘(ℝ, TangentSpace I x) I (R x) 0 v = v := by
  rw [hR.mfderiv_zero x]
  rfl

variable (I M) in
/-- On a smooth boundaryless Hausdorff Riemannian manifold, the Riemannian exponential map
`riemannianExp I M` is a retraction. -/
theorem isRetraction_riemannianExp [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M]
    [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] :
    IsRetraction I (riemannianExp I M) :=
  ⟨riemannianExp_zero (I := I) (M := M), hasMFDerivAt_riemannianExp_zero (I := I) (M := M)⟩

end Retraction

/-! ### 2. Retraction Smoothness -/

section RetractionSmoothness

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- A function `f : M → ℝ` satisfies **retraction smoothness** with constant `L_r > 0` with respect
to `R : (x : M) → TangentSpace I x → M` if `f` is `C¹` and for all `x : M` and
`v : TangentSpace I x`, `f (R x v) ≤ f x + ⟪grad f x, v⟫_x + (L_r / 2) * ‖v‖_x ^ 2`. -/
def IsRetractionSmooth (R : (x : M) → TangentSpace I x → M) (f : M → ℝ) (L_r : ℝ) : Prop :=
  0 < L_r ∧ ContMDiff I 𝓘(ℝ) 1 f ∧
    ∀ (x : M) (v : TangentSpace I x),
      f (R x v) ≤ f x + inner ℝ (mgradient I f x) v + (L_r / 2) * ‖v‖ ^ 2

/-- Definitional unfolding of `IsRetractionSmooth`. -/
theorem isRetractionSmooth_def (R : (x : M) → TangentSpace I x → M) (f : M → ℝ) (L_r : ℝ) :
    IsRetractionSmooth I R f L_r =
      (0 < L_r ∧ ContMDiff I 𝓘(ℝ) 1 f ∧
        ∀ (x : M) (v : TangentSpace I x),
          f (R x v) ≤ f x + inner ℝ (mgradient I f x) v + (L_r / 2) * ‖v‖ ^ 2) := by
  unfold IsRetractionSmooth; rfl

/-- Characterization of `IsRetractionSmooth`. -/
@[simp, grind =]
theorem isRetractionSmooth_iff {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {L_r : ℝ} :
    IsRetractionSmooth I R f L_r ↔
      0 < L_r ∧ ContMDiff I 𝓘(ℝ) 1 f ∧
        ∀ (x : M) (v : TangentSpace I x),
          f (R x v) ≤ f x + inner ℝ (mgradient I f x) v + (L_r / 2) * ‖v‖ ^ 2 := Iff.rfl

variable {I}

/-- Positivity of the retraction-smoothness constant `L_r`. -/
theorem IsRetractionSmooth.pos {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {L_r : ℝ}
    (hf : IsRetractionSmooth I R f L_r) : 0 < L_r :=
  hf.1

/-- Nonnegativity of the retraction-smoothness constant `L_r`. -/
theorem IsRetractionSmooth.nonneg {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {L_r : ℝ}
    (hf : IsRetractionSmooth I R f L_r) : 0 ≤ L_r :=
  hf.1.le

/-- Continuous differentiability of a retraction-smooth function. -/
theorem IsRetractionSmooth.contMDiff {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {L_r : ℝ}
    (hf : IsRetractionSmooth I R f L_r) : ContMDiff I 𝓘(ℝ) 1 f :=
  hf.2.1

/-- Manifold differentiability of a retraction-smooth function. -/
theorem IsRetractionSmooth.mdifferentiable {R : (x : M) → TangentSpace I x → M} {f : M → ℝ}
    {L_r : ℝ} (hf : IsRetractionSmooth I R f L_r) : MDifferentiable I 𝓘(ℝ) f :=
  hf.contMDiff.mdifferentiable one_ne_zero

/-- Pointwise quadratic upper bound of a retraction-smooth function. -/
theorem IsRetractionSmooth.apply_le {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {L_r : ℝ}
    (hf : IsRetractionSmooth I R f L_r) (x : M) (v : TangentSpace I x) :
    f (R x v) ≤ f x + inner ℝ (mgradient I f x) v + (L_r / 2) * ‖v‖ ^ 2 :=
  hf.2.2 x v

/-- Monotonicity of `IsRetractionSmooth` in the smoothness parameter `L_r`. -/
theorem IsRetractionSmooth.mono {R : (x : M) → TangentSpace I x → M} {f : M → ℝ} {L_r L_r' : ℝ}
    (hf : IsRetractionSmooth I R f L_r) (hL : L_r ≤ L_r') :
    IsRetractionSmooth I R f L_r' := by
  refine ⟨hf.pos.trans_le hL, hf.contMDiff, fun x v ↦ (hf.apply_le x v).trans ?_⟩
  have h1 : (L_r / 2) * ‖v‖ ^ 2 ≤ (L_r' / 2) * ‖v‖ ^ 2 := by gcongr
  linarith

end RetractionSmoothness

section ExponentialRetractionSmoothness

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

/-- On a complete Riemannian manifold, `L_r`-Lipschitz continuity of the Riemannian gradient along
geodesics (`Optimization.HasRiemannianLipschitzGrad I f L_r` with `0 < L_r`) implies retraction
smoothness with respect to the Riemannian exponential map `riemannianExp I M`. -/
theorem isRetractionSmooth_riemannianExp_of_hasRiemannianLipschitzGrad
    {f : M → ℝ} {L_r : ℝ} (hL : 0 < L_r) (hf : Optimization.HasRiemannianLipschitzGrad I f L_r) :
    IsRetractionSmooth I (riemannianExp I M) f L_r :=
  ⟨hL, hf.contMDiff, Optimization.riemannianDescent_le hf⟩

end ExponentialRetractionSmoothness

/-! ### 3. Empirical Risk, Finite `PMF (Fin N)` Expectations, and Bounded-Variance Estimators -/

section EmpiricalRiskAndPMF

variable {M : Type*}

/-- The empirical risk objective `f(x) = N⁻¹ * ∑ j : Fin N, f_comp j x` of a finite family of
component functions `f_comp : Fin N → M → ℝ`. -/
def empiricalRisk {N : ℕ} (f_comp : Fin N → M → ℝ) (x : M) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, f_comp j x

/-- Pointwise evaluation of `empiricalRisk`. -/
@[simp, grind =]
theorem empiricalRisk_apply {N : ℕ} (f_comp : Fin N → M → ℝ) (x : M) :
    empiricalRisk f_comp x = (N : ℝ)⁻¹ * ∑ j : Fin N, f_comp j x := by
  unfold empiricalRisk; rfl

/-- Functional equality for `empiricalRisk` as a scalar multiple of the pointwise sum. -/
theorem empiricalRisk_def {N : ℕ} (f_comp : Fin N → M → ℝ) :
    empiricalRisk f_comp = (N : ℝ)⁻¹ • ∑ j : Fin N, f_comp j := by
  ext x
  simp [empiricalRisk, Finset.sum_apply, smul_eq_mul]

/-- Real probability mass `(PMF.uniformFintype (Fin N) j).toReal = (N : ℝ)⁻¹` of the canonical
uniform distribution on `Fin N`. -/
theorem toReal_uniformFintype_fin (N : ℕ) [NeZero N] (j : Fin N) :
    (PMF.uniformFintype (Fin N) j).toReal = (N : ℝ)⁻¹ := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (Nat.pos_of_neZero N)
  rw [PMF.uniformFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]

/-- Expectation `𝔼_{ξ ∼ P}[g(ξ)] = ∑ j : Fin N, (P j).toReal * g j` of a real-valued random
variable on `Fin N` with respect to `P : PMF (Fin N)`. -/
def expectPi {N : ℕ} (P : PMF (Fin N)) (g : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, (P j).toReal * g j

/-- Definitional unfolding of `expectPi`. -/
theorem expectPi_def {N : ℕ} (P : PMF (Fin N)) (g : Fin N → ℝ) :
    expectPi P g = ∑ j : Fin N, (P j).toReal * g j := by
  unfold expectPi; rfl

/-- Expectation of a constant real function under `P : PMF (Fin N)` is that constant. -/
@[simp]
theorem expectPi_const {N : ℕ} (P : PMF (Fin N)) (c : ℝ) :
    expectPi P (fun _ ↦ c) = c := by
  simp only [expectPi, ← Finset.sum_mul, P.sum_toReal_eq_one, one_mul]

/-- Expectation `𝔼_{ξ ∼ P}[V(ξ)] = ∑ j : Fin N, (P j).toReal • V j` of a vector-valued random
variable on `Fin N` with respect to `P : PMF (Fin N)`. -/
def expectPiVec {N : ℕ} {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (P : PMF (Fin N)) (V : Fin N → F) : F :=
  ∑ j : Fin N, (P j).toReal • V j

/-- Definitional unfolding of `expectPiVec`. -/
theorem expectPiVec_def {N : ℕ} {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (P : PMF (Fin N)) (V : Fin N → F) :
    expectPiVec P V = ∑ j : Fin N, (P j).toReal • V j := by
  unfold expectPiVec; rfl

/-- Expectation of a constant vector under `P : PMF (Fin N)` is that vector. -/
@[simp]
theorem expectPiVec_const {N : ℕ} {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (P : PMF (Fin N)) (v : F) :
    expectPiVec P (fun _ ↦ v) = v := by
  simp only [expectPiVec, ← Finset.sum_smul, P.sum_toReal_eq_one, one_smul]

/-- Linearity of `expectPiVec` in subtraction. -/
theorem expectPiVec_sub {N : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (P : PMF (Fin N)) (V W : Fin N → F) :
    expectPiVec P (fun j ↦ V j - W j) = expectPiVec P V - expectPiVec P W := by
  simp only [expectPiVec, smul_sub, Finset.sum_sub_distrib]

/-- Centering a vector-valued random variable by its mean yields zero expectation under `P`. -/
theorem expectPiVec_sub_const_eq_zero {N : ℕ} {F : Type*} [AddCommGroup F] [Module ℝ F]
    (P : PMF (Fin N)) {V : Fin N → F} {μ : F} (hμ : expectPiVec P V = μ) :
    expectPiVec P (fun j ↦ V j - μ) = 0 := by
  rw [expectPiVec_sub, expectPiVec_const P, hμ, sub_self]

/-- Inner product with a fixed vector commutes with `expectPiVec`. -/
theorem inner_expectPiVec_right {N : ℕ} {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (P : PMF (Fin N)) (u : F) (V : Fin N → F) :
    inner ℝ u (expectPiVec P V) = expectPi P (fun j ↦ inner ℝ u (V j)) := by
  simp only [expectPiVec, expectPi, inner_sum, real_inner_smul_right]

/-- Variance `𝕍_{ξ ∼ P}(V(ξ)) = ∑ j : Fin N, (P j).toReal * ‖V j - 𝔼_{ξ ∼ P}[V(ξ)]‖ ^ 2` of a
normed-space-valued random variable on `Fin N`. -/
def varPiVec {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : PMF (Fin N)) (V : Fin N → F) : ℝ :=
  ∑ j : Fin N, (P j).toReal * ‖V j - expectPiVec P V‖ ^ 2

/-- Definitional unfolding of `varPiVec`. -/
theorem varPiVec_def {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : PMF (Fin N)) (V : Fin N → F) :
    varPiVec P V = ∑ j : Fin N, (P j).toReal * ‖V j - expectPiVec P V‖ ^ 2 := by
  unfold varPiVec; rfl

/-- Nonnegativity of `varPiVec` under any `P : PMF (Fin N)`. -/
theorem varPiVec_nonneg {N : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : PMF (Fin N)) (V : Fin N → F) :
    0 ≤ varPiVec P V :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

end EmpiricalRiskAndPMF

section BoundedVarianceEstimator

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The component functions `f_comp : Fin N → M → ℝ` under distribution `P : PMF (Fin N)` form a
**bounded variance estimator** of `f : M → ℝ` with variance parameter `σ > 0` if for every `x : M`,
(I) `𝔼_{ξ ∼ P}[grad f_ξ(x)] = grad f(x)` and (II) `𝕍_{ξ ∼ P}(grad f_ξ(x)) ≤ σ ^ 2`. -/
def IsBoundedVarianceEstimator {N : ℕ} (P : PMF (Fin N)) (f : M → ℝ)
    (f_comp : Fin N → M → ℝ) (σ : ℝ) : Prop :=
  0 < σ ∧
    (∀ x : M, expectPiVec P (fun j ↦ mgradient I (f_comp j) x) = mgradient I f x) ∧
    ∀ x : M, varPiVec P (fun j ↦ mgradient I (f_comp j) x) ≤ σ ^ 2

/-- Definitional unfolding of `IsBoundedVarianceEstimator`. -/
theorem isBoundedVarianceEstimator_def {N : ℕ} (P : PMF (Fin N)) (f : M → ℝ)
    (f_comp : Fin N → M → ℝ) (σ : ℝ) :
    IsBoundedVarianceEstimator I P f f_comp σ =
      (0 < σ ∧
        (∀ x : M, expectPiVec P (fun j ↦ mgradient I (f_comp j) x) = mgradient I f x) ∧
        ∀ x : M, varPiVec P (fun j ↦ mgradient I (f_comp j) x) ≤ σ ^ 2) := by
  unfold IsBoundedVarianceEstimator; rfl

/-- Characterization of `IsBoundedVarianceEstimator`. -/
@[simp, grind =]
theorem isBoundedVarianceEstimator_iff {N : ℕ} {P : PMF (Fin N)} {f : M → ℝ}
    {f_comp : Fin N → M → ℝ} {σ : ℝ} :
    IsBoundedVarianceEstimator I P f f_comp σ ↔
      0 < σ ∧
        (∀ x : M, expectPiVec P (fun j ↦ mgradient I (f_comp j) x) = mgradient I f x) ∧
        ∀ x : M, varPiVec P (fun j ↦ mgradient I (f_comp j) x) ≤ σ ^ 2 := Iff.rfl

variable {I}

/-- Positivity of the standard deviation parameter `σ`. -/
theorem IsBoundedVarianceEstimator.pos {N : ℕ} {P : PMF (Fin N)} {f : M → ℝ}
    {f_comp : Fin N → M → ℝ} {σ : ℝ}
    (h : IsBoundedVarianceEstimator I P f f_comp σ) : 0 < σ :=
  h.1

/-- Unbiasedness of the stochastic gradient estimator: `𝔼_{ξ ∼ P}[grad f_ξ(x)] = grad f(x)`. -/
theorem IsBoundedVarianceEstimator.unbiased {N : ℕ} {P : PMF (Fin N)} {f : M → ℝ}
    {f_comp : Fin N → M → ℝ} {σ : ℝ}
    (h : IsBoundedVarianceEstimator I P f f_comp σ) (x : M) :
    expectPiVec P (fun j ↦ mgradient I (f_comp j) x) = mgradient I f x :=
  h.2.1 x

/-- Variance bound of the stochastic gradient estimator: `𝕍_{ξ ∼ P}(grad f_ξ(x)) ≤ σ ^ 2`. -/
theorem IsBoundedVarianceEstimator.var_le {N : ℕ} {P : PMF (Fin N)} {f : M → ℝ}
    {f_comp : Fin N → M → ℝ} {σ : ℝ}
    (h : IsBoundedVarianceEstimator I P f f_comp σ) (x : M) :
    varPiVec P (fun j ↦ mgradient I (f_comp j) x) ≤ σ ^ 2 :=
  h.2.2 x

/-- Under `IsBoundedVarianceEstimator`, the variance equals
`𝔼_{ξ ∼ P}[‖grad f_ξ(x) - grad f(x)‖ ^ 2]`. -/
theorem IsBoundedVarianceEstimator.varPiVec_eq {N : ℕ} {P : PMF (Fin N)} {f : M → ℝ}
    {f_comp : Fin N → M → ℝ} {σ : ℝ}
    (h : IsBoundedVarianceEstimator I P f f_comp σ) (x : M) :
    varPiVec P (fun j ↦ mgradient I (f_comp j) x) =
      expectPi P (fun j ↦ ‖mgradient I (f_comp j) x - mgradient I f x‖ ^ 2) := by
  simp only [varPiVec, expectPi, h.unbiased x]

/-- Linearity of the Riemannian gradient over a finite sum of differentiable functions. -/
theorem mgradient_finset_sum {ι : Type*} (s : Finset ι) (g : ι → M → ℝ)
    (hg : ∀ i ∈ s, MDifferentiable I 𝓘(ℝ) (g i)) (x : M) :
    mgradient I (fun y ↦ ∑ i ∈ s, g i y) x = ∑ i ∈ s, mgradient I (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty, Pi.zero_apply] using
      congrFun (mgradient_const (I := I) (M := M) 0) x
  | @insert a s ha ih =>
    have hga : MDifferentiable I 𝓘(ℝ) (g a) := hg a (Finset.mem_insert_self a s)
    have hgs : MDifferentiable I 𝓘(ℝ) (fun y ↦ ∑ i ∈ s, g i y) := by
      intro y
      have h : (fun z ↦ ∑ i ∈ s, g i z) = ∑ i ∈ s, g i := by
        ext z; simp [Finset.sum_apply]
      rw [h]
      exact MDifferentiableAt.sum fun i hi ↦ (hg i (Finset.mem_insert_of_mem hi)) y
    have hfun : (fun y ↦ ∑ i ∈ insert a s, g i y) = g a + (fun y ↦ ∑ i ∈ s, g i y) := by
      ext y; simp [Finset.sum_insert ha]
    rw [hfun]
    have hadd := congrFun (mgradient_add (I := I) hga hgs) x
    simp only [Pi.add_apply] at hadd
    rw [hadd, ih (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

/-- The Riemannian gradient of `empiricalRisk f_comp` is the sample mean of the component
gradients. -/
theorem mgradient_empiricalRisk {N : ℕ} (f_comp : Fin N → M → ℝ)
    (hf : ∀ j : Fin N, MDifferentiable I 𝓘(ℝ) (f_comp j)) (x : M) :
    mgradient I (empiricalRisk f_comp) x =
      (N : ℝ)⁻¹ • ∑ j : Fin N, mgradient I (f_comp j) x := by
  have hfun : empiricalRisk f_comp = (N : ℝ)⁻¹ • (fun y ↦ ∑ j : Fin N, f_comp j y) := by
    ext y; simp [empiricalRisk]
  rw [hfun]
  have hsmul := congrFun (mgradient_smul (I := I) (f := fun y ↦ ∑ j : Fin N, f_comp j y)
    (N : ℝ)⁻¹) x
  simp only [Pi.smul_apply] at hsmul
  rw [hsmul, mgradient_finset_sum Finset.univ f_comp (fun j _ ↦ hf j) x]

/-- Under the uniform distribution `PMF.uniformFintype (Fin N)` (`[NeZero N]`), the expected
component gradient is the gradient of the empirical risk. -/
theorem expectPiVec_uniformFintype_mgradient {N : ℕ} [NeZero N] (f_comp : Fin N → M → ℝ)
    (hf : ∀ j : Fin N, MDifferentiable I 𝓘(ℝ) (f_comp j)) (x : M) :
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (Nat.pos_of_neZero N)
    expectPiVec (PMF.uniformFintype (Fin N)) (fun j ↦ mgradient I (f_comp j) x) =
      mgradient I (empiricalRisk f_comp) x := by
  intro _
  rw [mgradient_empiricalRisk f_comp hf x, expectPiVec]
  simp_rw [toReal_uniformFintype_fin N]
  rw [Finset.smul_sum]

/-- When `P = PMF.uniformFintype (Fin N)` (`[NeZero N]`), each component `f_comp j` is
differentiable, and `‖grad f_j(x) - grad f(x)‖ ^ 2 ≤ σ ^ 2` with `0 < σ`, the empirical risk and
component functions satisfy `IsBoundedVarianceEstimator`. -/
theorem isBoundedVarianceEstimator_uniformFintype {N : ℕ} [NeZero N]
    (f_comp : Fin N → M → ℝ) (hf : ∀ j : Fin N, MDifferentiable I 𝓘(ℝ) (f_comp j))
    {σ : ℝ} (hσ : 0 < σ)
    (hvar : ∀ (j : Fin N) (x : M),
      ‖mgradient I (f_comp j) x - mgradient I (empiricalRisk f_comp) x‖ ^ 2 ≤ σ ^ 2) :
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (Nat.pos_of_neZero N)
    IsBoundedVarianceEstimator I (PMF.uniformFintype (Fin N)) (empiricalRisk f_comp) f_comp σ := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp (Nat.pos_of_neZero N)
  let P := PMF.uniformFintype (Fin N)
  refine ⟨hσ, expectPiVec_uniformFintype_mgradient f_comp hf, fun x ↦ ?_⟩
  rw [varPiVec, expectPiVec_uniformFintype_mgradient f_comp hf x]
  calc ∑ j : Fin N, (P j).toReal *
          ‖mgradient I (f_comp j) x - mgradient I (empiricalRisk f_comp) x‖ ^ 2
      ≤ ∑ j : Fin N, (P j).toReal * σ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hvar j x) ENNReal.toReal_nonneg
    _ = (∑ j : Fin N, (P j).toReal) * σ ^ 2 := (Finset.sum_mul _ _ _).symm
    _ = σ ^ 2 := by rw [P.sum_toReal_eq_one, one_mul]

end BoundedVarianceEstimator

/-! ### 4. Minibatch Gradient, I.I.D. Product Distribution `P^b`, and Variance Reduction -/

section MinibatchVarianceReduction

/-- A minibatch sample of size `b` drawn from `{0, ..., N - 1}` is a tuple `Fin b → Fin N`. -/
abbrev BatchSample (N b : ℕ) : Type :=
  Fin b → Fin N

/-- Product probability weight `P^b(ξ) = ∏ k : Fin b, (P (ξ k)).toReal` of an i.i.d. minibatch
sample `ξ : BatchSample N b` under `P : PMF (Fin N)`. -/
def batchWeight {N : ℕ} (P : PMF (Fin N)) (b : ℕ) (ξ : BatchSample N b) : ℝ :=
  ∏ k : Fin b, (P (ξ k)).toReal

/-- Definitional unfolding of `batchWeight`. -/
theorem batchWeight_def {N : ℕ} (P : PMF (Fin N)) (b : ℕ) (ξ : BatchSample N b) :
    batchWeight P b ξ = ∏ k : Fin b, (P (ξ k)).toReal := by
  unfold batchWeight; rfl

/-- Nonnegativity of `batchWeight` under `P : PMF (Fin N)`. -/
theorem batchWeight_nonneg {N : ℕ} (P : PMF (Fin N)) (b : ℕ)
    (ξ : BatchSample N b) : 0 ≤ batchWeight P b ξ :=
  Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Factorized sum identity for product weights over `BatchSample N b`. -/
private theorem sum_prod_batchSample {N b : ℕ} (Φ : Fin b → Fin N → ℝ) :
    (∑ ξ : BatchSample N b, ∏ k : Fin b, Φ k (ξ k)) =
      ∏ k : Fin b, ∑ j : Fin N, Φ k j :=
  (Fintype.prod_sum Φ).symm

/-- The product weights `batchWeight P b` sum to `1` over `BatchSample N b`. -/
theorem sum_batchWeight_eq_one {N : ℕ} (P : PMF (Fin N)) (b : ℕ) :
    ∑ ξ : BatchSample N b, batchWeight P b ξ = 1 := by
  simp only [batchWeight]
  rw [sum_prod_batchSample (fun _ j ↦ (P j).toReal)]
  simp [P.sum_toReal_eq_one]

/-- Expectation `𝔼_{ξ ∼ P^b}[g(ξ)] = ∑ ξ : BatchSample N b, batchWeight P b ξ * g ξ` of a real
function of a minibatch sample. -/
def expectBatch {N : ℕ} (P : PMF (Fin N)) (b : ℕ) (g : BatchSample N b → ℝ) : ℝ :=
  ∑ ξ : BatchSample N b, batchWeight P b ξ * g ξ

/-- Definitional unfolding of `expectBatch`. -/
theorem expectBatch_def {N : ℕ} (P : PMF (Fin N)) (b : ℕ) (g : BatchSample N b → ℝ) :
    expectBatch P b g = ∑ ξ : BatchSample N b, batchWeight P b ξ * g ξ := by
  unfold expectBatch; rfl

/-- Expectation of a constant real function under `P^b`. -/
@[simp]
theorem expectBatch_const {N : ℕ} (P : PMF (Fin N)) (b : ℕ) (c : ℝ) :
    expectBatch P b (fun _ ↦ c) = c := by
  simp only [expectBatch, ← Finset.sum_mul, sum_batchWeight_eq_one P, one_mul]

/-- Linearity of `expectBatch` over addition. -/
theorem expectBatch_add {N : ℕ} (P : PMF (Fin N)) (b : ℕ) (g₁ g₂ : BatchSample N b → ℝ) :
    expectBatch P b (fun ξ ↦ g₁ ξ + g₂ ξ) = expectBatch P b g₁ + expectBatch P b g₂ := by
  simp only [expectBatch, mul_add, Finset.sum_add_distrib]

/-- Linearity of `expectBatch` over subtraction. -/
theorem expectBatch_sub {N : ℕ} (P : PMF (Fin N)) (b : ℕ) (g₁ g₂ : BatchSample N b → ℝ) :
    expectBatch P b (fun ξ ↦ g₁ ξ - g₂ ξ) = expectBatch P b g₁ - expectBatch P b g₂ := by
  simp only [expectBatch, mul_sub, Finset.sum_sub_distrib]

/-- Linearity of `expectBatch` over constant multiplication. -/
theorem expectBatch_const_mul {N : ℕ} (P : PMF (Fin N)) (b : ℕ) (c : ℝ)
    (g : BatchSample N b → ℝ) :
    expectBatch P b (fun ξ ↦ c * g ξ) = c * expectBatch P b g := by
  simp only [expectBatch, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ξ _ ↦ by ring

/-- Linearity of `expectBatch` over finite sums. -/
theorem expectBatch_sum {ι : Type*} {N : ℕ} (P : PMF (Fin N)) (b : ℕ) (s : Finset ι)
    (g : ι → BatchSample N b → ℝ) :
    expectBatch P b (fun ξ ↦ ∑ i ∈ s, g i ξ) = ∑ i ∈ s, expectBatch P b (g i) := by
  simp only [expectBatch, Finset.mul_sum]
  exact Finset.sum_comm

/-- Monotonicity of `expectBatch` under `P : PMF (Fin N)`. -/
theorem expectBatch_mono {N : ℕ} (P : PMF (Fin N)) (b : ℕ)
    {g₁ g₂ : BatchSample N b → ℝ} (h : ∀ ξ, g₁ ξ ≤ g₂ ξ) :
    expectBatch P b g₁ ≤ expectBatch P b g₂ :=
  Finset.sum_le_sum fun ξ _ ↦ mul_le_mul_of_nonneg_left (h ξ) (batchWeight_nonneg P b ξ)

/-- Marginal expectation of a single coordinate `ξ k` under `P^b` equals `expectPi P`. -/
theorem expectBatch_coord {N b : ℕ} (P : PMF (Fin N)) (k : Fin b) (φ : Fin N → ℝ) :
    expectBatch P b (fun ξ ↦ φ (ξ k)) = expectPi P φ := by
  let Φ : Fin b → Fin N → ℝ := fun i j ↦ (P j).toReal * if i = k then φ j else 1
  have hprod : ∀ ξ : BatchSample N b,
      (∏ i : Fin b, Φ i (ξ i)) = batchWeight P b ξ * φ (ξ k) := by
    intro ξ
    dsimp only [Φ]
    rw [Finset.prod_mul_distrib]
    simp [batchWeight]
  have hsum : ∀ i : Fin b,
      (∑ j : Fin N, Φ i j) = if i = k then expectPi P φ else 1 := by
    intro i
    dsimp only [Φ]
    split_ifs with hik
    · simp [expectPi]
    · simp [P.sum_toReal_eq_one]
  calc expectBatch P b (fun ξ ↦ φ (ξ k))
      = ∑ ξ : BatchSample N b, ∏ i : Fin b, Φ i (ξ i) := by
        simp only [expectBatch, hprod]
    _ = ∏ i : Fin b, ∑ j : Fin N, Φ i j := sum_prod_batchSample Φ
    _ = ∏ i : Fin b, (if i = k then expectPi P φ else 1) := by simp only [hsum]
    _ = expectPi P φ := by simp

/-- Independence of distinct coordinates `k₁ ≠ k₂` under the product distribution `P^b`. -/
theorem expectBatch_mul_coord_of_ne {N b : ℕ} (P : PMF (Fin N))
    {k₁ k₂ : Fin b} (hne : k₁ ≠ k₂) (φ₁ φ₂ : Fin N → ℝ) :
    expectBatch P b (fun ξ ↦ φ₁ (ξ k₁) * φ₂ (ξ k₂)) = expectPi P φ₁ * expectPi P φ₂ := by
  let Φ : Fin b → Fin N → ℝ :=
    fun i j ↦ (P j).toReal * (if i = k₁ then φ₁ j else 1) * (if i = k₂ then φ₂ j else 1)
  have hprod : ∀ ξ : BatchSample N b,
      (∏ i : Fin b, Φ i (ξ i)) = batchWeight P b ξ * (φ₁ (ξ k₁) * φ₂ (ξ k₂)) := by
    intro ξ
    dsimp only [Φ]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    simp [batchWeight, mul_assoc]
  have hsum : ∀ i : Fin b,
      (∑ j : Fin N, Φ i j) =
        (if i = k₁ then expectPi P φ₁ else 1) * (if i = k₂ then expectPi P φ₂ else 1) := by
    intro i
    dsimp only [Φ]
    by_cases h1 : i = k₁
    · subst h1
      simp [hne, expectPi]
    · by_cases h2 : i = k₂
      · subst h2
        simp [hne.symm, expectPi]
      · simp [h1, h2, P.sum_toReal_eq_one]
  calc expectBatch P b (fun ξ ↦ φ₁ (ξ k₁) * φ₂ (ξ k₂))
      = ∑ ξ : BatchSample N b, ∏ i : Fin b, Φ i (ξ i) := by
        simp only [expectBatch, hprod]
    _ = ∏ i : Fin b, ∑ j : Fin N, Φ i j := sum_prod_batchSample Φ
    _ = ∏ i : Fin b,
          ((if i = k₁ then expectPi P φ₁ else 1) * (if i = k₂ then expectPi P φ₂ else 1)) := by
        simp only [hsum]
    _ = expectPi P φ₁ * expectPi P φ₂ := by
        rw [Finset.prod_mul_distrib]
        simp

/-- Expectation `𝔼_{ξ ∼ P^b}[V(ξ)] = ∑ ξ : BatchSample N b, batchWeight P b ξ • V ξ` of a
vector-valued function of a minibatch sample. -/
def expectBatchVec {N : ℕ} {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (P : PMF (Fin N)) (b : ℕ) (V : BatchSample N b → F) : F :=
  ∑ ξ : BatchSample N b, batchWeight P b ξ • V ξ

/-- Definitional unfolding of `expectBatchVec`. -/
theorem expectBatchVec_def {N : ℕ} {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (P : PMF (Fin N)) (b : ℕ) (V : BatchSample N b → F) :
    expectBatchVec P b V = ∑ ξ : BatchSample N b, batchWeight P b ξ • V ξ := by
  unfold expectBatchVec; rfl

/-- Marginal vector expectation of a single coordinate `ξ k` under `P^b` equals `expectPiVec P`. -/
theorem expectBatchVec_coord {N b : ℕ} {F : Type*} [AddCommMonoid F] [Module ℝ F]
    (P : PMF (Fin N)) (k : Fin b) (V : Fin N → F) :
    expectBatchVec P b (fun ξ ↦ V (ξ k)) = expectPiVec P V := by
  have hdecomp : ∀ ξ : BatchSample N b,
      V (ξ k) = ∑ j : Fin N, (if ξ k = j then (1 : ℝ) else 0) • V j := by
    intro ξ; simp
  simp_rw [expectBatchVec, hdecomp, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [smul_smul, ← Finset.sum_smul]
  exact congrArg (· • V j)
    ((expectBatch_coord P k (fun i ↦ if i = j then (1 : ℝ) else 0)).trans (by simp [expectPi]))

/-- For distinct coordinates `k₁ ≠ k₂` and a centered vector family `W : Fin N → F` with
`expectPiVec P W = 0`, the expected inner product `𝔼_{ξ ∼ P^b}[⟪W(ξ_{k₁}), W(ξ_{k₂})⟫]` vanishes. -/
theorem expectBatch_inner_coord_eq_zero_of_ne {N b : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (P : PMF (Fin N)) {W : Fin N → F} (hW : expectPiVec P W = 0)
    {k₁ k₂ : Fin b} (hne : k₁ ≠ k₂) :
    expectBatch P b (fun ξ ↦ inner ℝ (W (ξ k₁)) (W (ξ k₂))) = 0 := by
  have hdecomp : ∀ ξ : BatchSample N b,
      inner ℝ (W (ξ k₁)) (W (ξ k₂)) =
        ∑ j₁ : Fin N, (if ξ k₁ = j₁ then (1 : ℝ) else 0) * inner ℝ (W j₁) (W (ξ k₂)) := by
    intro ξ; simp
  simp_rw [hdecomp]
  rw [expectBatch_sum]
  refine Finset.sum_eq_zero fun j₁ _ ↦ ?_
  rw [expectBatch_mul_coord_of_ne P hne (fun j ↦ if j = j₁ then (1 : ℝ) else 0)
    (fun j ↦ inner ℝ (W j₁) (W j))]
  have hzero : expectPi P (fun j ↦ inner ℝ (W j₁) (W j)) = 0 := by
    rw [← inner_expectPiVec_right, hW, inner_zero_right]
  rw [hzero, mul_zero]

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The minibatch Riemannian gradient
`grad f_B(x) = b⁻¹ • ∑ k : Fin b, grad f_{ξ_k}(x)` for a minibatch sample `ξ : BatchSample N b`. -/
def minibatchGrad {N b : ℕ} (f_comp : Fin N → M → ℝ) (x : M) (ξ : BatchSample N b) :
    TangentSpace I x :=
  (b : ℝ)⁻¹ • ∑ k : Fin b, mgradient I (f_comp (ξ k)) x

/-- Pointwise evaluation of `minibatchGrad`. -/
@[simp, grind =]
theorem minibatchGrad_apply {N b : ℕ} (f_comp : Fin N → M → ℝ) (x : M) (ξ : BatchSample N b) :
    minibatchGrad I f_comp x ξ = (b : ℝ)⁻¹ • ∑ k : Fin b, mgradient I (f_comp (ξ k)) x := by
  unfold minibatchGrad; rfl

variable {I}

/-- For `0 < b`, the minibatch gradient is an unbiased estimator of the full Riemannian gradient
`mgradient I f x`. -/
theorem expectBatchVec_minibatchGrad {N b : ℕ} {P : PMF (Fin N)} {f : M → ℝ}
    {f_comp : Fin N → M → ℝ} {σ : ℝ}
    (hest : IsBoundedVarianceEstimator I P f f_comp σ) (hb : 0 < b) (x : M) :
    expectBatchVec P b (fun ξ ↦ minibatchGrad I f_comp x ξ) = mgradient I f x := by
  simp only [expectBatchVec, minibatchGrad, Finset.smul_sum]
  rw [Finset.sum_comm]
  have hterm : ∀ k : Fin b,
      (∑ ξ : BatchSample N b,
          batchWeight P b ξ • ((b : ℝ)⁻¹ • mgradient I (f_comp (ξ k)) x)) =
        (b : ℝ)⁻¹ • mgradient I f x := by
    intro k
    have hcomm : ∀ ξ : BatchSample N b,
        batchWeight P b ξ • ((b : ℝ)⁻¹ • mgradient I (f_comp (ξ k)) x) =
          (b : ℝ)⁻¹ • (batchWeight P b ξ • mgradient I (f_comp (ξ k)) x) :=
      fun ξ ↦ smul_comm (batchWeight P b ξ) (b : ℝ)⁻¹ _
    simp_rw [hcomm, ← Finset.smul_sum]
    congr 1
    exact (expectBatchVec_coord P k (fun j ↦ mgradient I (f_comp j) x)).trans (hest.unbiased x)
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  rw [smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hb.ne'), one_smul]

/-- Under `IsBoundedVarianceEstimator` and `0 < b`, the expected inner product of `grad f(x)` with
the minibatch gradient equals `‖grad f(x)‖ ^ 2`. -/
theorem expectBatch_inner_minibatchGrad {N b : ℕ} {P : PMF (Fin N)} {f : M → ℝ}
    {f_comp : Fin N → M → ℝ} {σ : ℝ}
    (hest : IsBoundedVarianceEstimator I P f f_comp σ) (hb : 0 < b) (x : M) :
    expectBatch P b (fun ξ ↦ inner ℝ (mgradient I f x) (minibatchGrad I f_comp x ξ)) =
      ‖mgradient I f x‖ ^ 2 := by
  have hinner : expectBatch P b (fun ξ ↦ inner ℝ (mgradient I f x) (minibatchGrad I f_comp x ξ)) =
      inner ℝ (mgradient I f x) (expectBatchVec P b (fun ξ ↦ minibatchGrad I f_comp x ξ)) := by
    simp only [expectBatch, expectBatchVec, inner_sum, real_inner_smul_right]
  rw [hinner, expectBatchVec_minibatchGrad hest hb x, real_inner_self_eq_norm_sq]

/-- For `0 < b`, the difference between the minibatch gradient and full gradient is the sample mean
of the centered component gradients. -/
theorem minibatchGrad_sub_mgradient {N b : ℕ} (f : M → ℝ) (f_comp : Fin N → M → ℝ)
    (hb : 0 < b) (x : M) (ξ : BatchSample N b) :
    minibatchGrad I f_comp x ξ - mgradient I f x =
      (b : ℝ)⁻¹ • ∑ k : Fin b, (mgradient I (f_comp (ξ k)) x - mgradient I f x) := by
  rw [Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hb.ne'),
    one_smul]
  rfl

/-- Exact variance-reduction identity for an i.i.d. minibatch of size `b > 0`:
`𝔼_{ξ ∼ P^b}[‖grad f_B(x) - grad f(x)‖ ^ 2] = 𝕍_{ξ ∼ P}(grad f_ξ(x)) / b`. -/
theorem expectBatch_norm_sub_minibatchGrad_sq_eq {N b : ℕ} {P : PMF (Fin N)} {f : M → ℝ}
    {f_comp : Fin N → M → ℝ} {σ : ℝ}
    (hest : IsBoundedVarianceEstimator I P f f_comp σ) (hb : 0 < b) (x : M) :
    expectBatch P b (fun ξ ↦ ‖minibatchGrad I f_comp x ξ - mgradient I f x‖ ^ 2) =
      varPiVec P (fun j ↦ mgradient I (f_comp j) x) / (b : ℝ) := by
  let W : Fin N → TangentSpace I x := fun j ↦ mgradient I (f_comp j) x - mgradient I f x
  have hW_mean : expectPiVec P W = 0 :=
    expectPiVec_sub_const_eq_zero P (hest.unbiased x)
  have hnorm_expand : ∀ ξ : BatchSample N b,
      ‖minibatchGrad I f_comp x ξ - mgradient I f x‖ ^ 2 =
        ((b : ℝ)⁻¹) ^ 2 * ∑ k₁ : Fin b, ∑ k₂ : Fin b, inner ℝ (W (ξ k₁)) (W (ξ k₂)) := by
    intro ξ
    rw [minibatchGrad_sub_mgradient f f_comp hb x ξ, ← real_inner_self_eq_norm_sq,
      real_inner_smul_left, real_inner_smul_right, sum_inner]
    simp_rw [inner_sum]
    dsimp only [W]
    ring
  simp_rw [hnorm_expand]
  rw [expectBatch_const_mul, expectBatch_sum]
  simp_rw [expectBatch_sum]
  have hterm : ∀ k₁ k₂ : Fin b,
      expectBatch P b (fun ξ ↦ inner ℝ (W (ξ k₁)) (W (ξ k₂))) =
        if k₁ = k₂ then varPiVec P (fun j ↦ mgradient I (f_comp j) x) else 0 := by
    intro k₁ k₂
    split_ifs with hkk
    · subst hkk
      simp_rw [real_inner_self_eq_norm_sq]
      rw [expectBatch_coord P k₁ (fun j ↦ ‖W j‖ ^ 2)]
      exact (hest.varPiVec_eq x).symm
    · exact expectBatch_inner_coord_eq_zero_of_ne P hW_mean hkk
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  field_simp [hb_ne]

/-- Minibatch variance-reduction bound:
`𝔼_{ξ ∼ P^b}[‖grad f_B(x) - grad f(x)‖ ^ 2] ≤ σ ^ 2 / b`. -/
theorem expectBatch_norm_sub_minibatchGrad_sq_le {N b : ℕ} {P : PMF (Fin N)} {f : M → ℝ}
    {f_comp : Fin N → M → ℝ} {σ : ℝ}
    (hest : IsBoundedVarianceEstimator I P f f_comp σ) (hb : 0 < b) (x : M) :
    expectBatch P b (fun ξ ↦ ‖minibatchGrad I f_comp x ξ - mgradient I f x‖ ^ 2) ≤
      σ ^ 2 / (b : ℝ) := by
  rw [expectBatch_norm_sub_minibatchGrad_sq_eq hest hb x]
  exact div_le_div_of_nonneg_right (hest.var_le x) (Nat.cast_nonneg b)

/-- Second-moment bias-variance identity for the minibatch gradient:
`𝔼_{ξ ∼ P^b}[‖grad f_B(x)‖ ^ 2] = 𝔼_{ξ ∼ P^b}[‖grad f_B(x) - grad f(x)‖ ^ 2] + ‖grad f(x)‖ ^ 2`. -/
theorem expectBatch_norm_minibatchGrad_sq_eq {N b : ℕ} {P : PMF (Fin N)} {f : M → ℝ}
    {f_comp : Fin N → M → ℝ} {σ : ℝ}
    (hest : IsBoundedVarianceEstimator I P f f_comp σ) (hb : 0 < b) (x : M) :
    expectBatch P b (fun ξ ↦ ‖minibatchGrad I f_comp x ξ‖ ^ 2) =
      expectBatch P b (fun ξ ↦ ‖minibatchGrad I f_comp x ξ - mgradient I f x‖ ^ 2) +
        ‖mgradient I f x‖ ^ 2 := by
  have hpt : ∀ ξ : BatchSample N b,
      ‖minibatchGrad I f_comp x ξ‖ ^ 2 =
        ‖minibatchGrad I f_comp x ξ - mgradient I f x‖ ^ 2 +
          2 * inner ℝ (mgradient I f x) (minibatchGrad I f_comp x ξ) -
          ‖mgradient I f x‖ ^ 2 := by
    intro ξ
    have h := norm_sub_sq_real (minibatchGrad I f_comp x ξ) (mgradient I f x)
    rw [real_inner_comm] at h
    linarith
  simp_rw [hpt]
  rw [expectBatch_sub, expectBatch_add, expectBatch_const_mul,
    expectBatch_inner_minibatchGrad hest hb x, expectBatch_const P b]
  ring

/-- Second-moment upper bound for the minibatch gradient:
`𝔼_{ξ ∼ P^b}[‖grad f_B(x)‖ ^ 2] ≤ σ ^ 2 / b + ‖grad f(x)‖ ^ 2`. -/
theorem expectBatch_norm_minibatchGrad_sq_le {N b : ℕ} {P : PMF (Fin N)} {f : M → ℝ}
    {f_comp : Fin N → M → ℝ} {σ : ℝ}
    (hest : IsBoundedVarianceEstimator I P f f_comp σ) (hb : 0 < b) (x : M) :
    expectBatch P b (fun ξ ↦ ‖minibatchGrad I f_comp x ξ‖ ^ 2) ≤
      σ ^ 2 / (b : ℝ) + ‖mgradient I f x‖ ^ 2 := by
  rw [expectBatch_norm_minibatchGrad_sq_eq hest hb x]
  linarith [expectBatch_norm_sub_minibatchGrad_sq_le hest hb x]

end MinibatchVarianceReduction

end Papers.arxiv_2501_18164

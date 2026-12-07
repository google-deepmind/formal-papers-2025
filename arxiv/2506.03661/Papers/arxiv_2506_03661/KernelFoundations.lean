module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eloi Tanguy, "Explicit Universal and
   Approximate-Universal Kernels on Compact Metric Spaces", arXiv:2506.03661,
   https://arxiv.org/abs/2506.03661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import PaperLib.Analysis.PositiveDefinite.Aronszajn
import PaperLib.MeasureTheory.Measure.SignedRieszMarkov
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.TietzeExtension
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Foundations of Reproducing Kernel Hilbert Spaces and Universal Kernels

This module formalizes the foundational theory of positive-definite symmetric kernels, canonical
reproducing kernel Hilbert spaces, feature pairs, universal continuous kernels, and explicit Taylor
and radial universal kernels on compact subsets of real inner-product spaces and `ℓ²` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_03661.posSemidef_iff_symm_and_sum_nonneg`,
  `Papers.arxiv_2506_03661.kolmogorovFeature_eval`,
  `Papers.arxiv_2506_03661.kolmogorovFeature_eval_symm`,
  `Papers.arxiv_2506_03661.inner_kolmogorovSpace_kolmogorovFeature`: quadratic-form
  characterization and reproducing evaluation identities on `Matrix.PosSemidef.KolmogorovSpace`.
* `Papers.arxiv_2506_03661.continuous_of_mem_kolmogorovSpace`,
  `Papers.arxiv_2506_03661.rkhsToContinuousMap`,
  `Papers.arxiv_2506_03661.rkhsToContinuousMap_injective`: continuous inclusion of the
  reproducing kernel Hilbert space of a continuous kernel on a compact space into `C(X, ℝ)`.
* `Papers.arxiv_2506_03661.featureToMap`, `Papers.arxiv_2506_03661.featureToMap_surjective`,
  `Papers.arxiv_2506_03661.range_coe_kolmogorovSpace_eq_feature`,
  `Papers.arxiv_2506_03661.norm_eq_sInf_featureToMap`: feature-to-function operator, RKHS
  function-set characterization, and minimum-norm representation over feature pairs.
* `Papers.arxiv_2506_03661.IsUniversalContinuousKernel`,
  `Papers.arxiv_2506_03661.isUniversalContinuousKernel_iff_denseRange`,
  `Papers.arxiv_2506_03661.isUniversalContinuousKernel_iff_forall_approx`,
  `Papers.arxiv_2506_03661.IsUniversalContinuousKernel.restrict`,
  `Papers.arxiv_2506_03661.posSemidef_comp_kernel`,
  `Papers.arxiv_2506_03661.range_coe_pullback_kernel`,
  `Papers.arxiv_2506_03661.isUniversalContinuousKernel_comp_homeomorph`: universal continuous
  kernels on compact metric spaces, compact-subset restriction, and pullback along maps and
  homeomorphisms.
* `Papers.arxiv_2506_03661.setRadius`, `Papers.arxiv_2506_03661.taylorProfile`,
  `Papers.arxiv_2506_03661.taylorKernel`,
  `Papers.arxiv_2506_03661.isUniversalContinuousKernel_taylorKernel`,
  `Papers.arxiv_2506_03661.isUniversalContinuousKernel_taylorKernel_l2`: set radius and
  universality of Taylor kernels on compact subsets of real inner-product spaces and `ℓ²`.
* `Papers.arxiv_2506_03661.taylorDiamCounterexampleSet`,
  `Papers.arxiv_2506_03661.taylorDiamCounterexampleCoeff`,
  `Papers.arxiv_2506_03661.not_summable_taylorKernel_of_diam_only`: counterexample showing that
  series convergence on `[-diam(W)², diam(W)²]` alone does not guarantee convergence at inner
  products `⟪u, v⟫` on `W`.
* `Papers.arxiv_2506_03661.IsRadialMeasure`, `Papers.arxiv_2506_03661.radialProfile`,
  `Papers.arxiv_2506_03661.radialKernel`,
  `Papers.arxiv_2506_03661.isUniversalContinuousKernel_radialKernel`,
  `Papers.arxiv_2506_03661.isUniversalContinuousKernel_radialKernel_l2`,
  `Papers.arxiv_2506_03661.gaussianMeasure`, `Papers.arxiv_2506_03661.gaussianKernel`,
  `Papers.arxiv_2506_03661.isUniversalContinuousKernel_gaussianKernel`: radial kernels, Gaussian
  (RBF) specialization, and their universality.

## Source correspondence

* `sections/intro.tex` (`Elements of RKHS Theory`, lines 56–150):
  - Positive-definite symmetric kernels and Moore–Aronszajn reproducing property:
    `posSemidef_iff_symm_and_sum_nonneg`, `kolmogorovFeature_eval`, `kolmogorovFeature_eval_symm`,
    `inner_kolmogorovSpace_kolmogorovFeature`, `continuous_of_mem_kolmogorovSpace`,
    `rkhsToContinuousMap`, `rkhsToContinuousMap_injective`.
  - Feature pairs (`eqn:def_feature`, `eqn:def_feature_RKHS`, and minimum-norm representation in
    `sections/approx_univ_kernels.tex` lines 514–518): `featureToMap`,
    `featureToMap_kolmogorovIsometry`, `featureToMap_surjective`,
    `range_coe_kolmogorovSpace_eq_feature`, `norm_featureToMap_le`, `norm_eq_sInf_featureToMap`.
  - Definition 1 (`def:universal_kernel`): `IsUniversalContinuousKernel`,
    `isUniversalContinuousKernel_iff_denseRange`, `isUniversalContinuousKernel_iff_forall_approx`,
    and compact restriction `IsUniversalContinuousKernel.restrict`.
  - Definition 2 (`def:taylor_kernel`) and universality of Taylor kernels: `setRadius`,
    `taylorProfile`, `taylorKernel`, `isUniversalContinuousKernel_taylorKernel`,
    `isUniversalContinuousKernel_taylorKernel_l2`.
  - Definition 3 (`def:radial_kernel`), universality of radial kernels, and Gaussian / RBF
    specialization: `IsRadialMeasure`, `radialProfile`, `radialKernel`,
    `isUniversalContinuousKernel_radialKernel`, `isUniversalContinuousKernel_radialKernel_l2`,
    `gaussianMeasure`, `gaussianKernel`, `radialKernel_gaussianMeasure`,
    `isUniversalContinuousKernel_gaussianKernel`.
* `sections/univ_kernel.tex` (lines 1–54):
  - Lemma 4 (`lemma:preliminary_kernels`): `posSemidef_comp_kernel`, `range_coe_pullback_kernel`,
    `isUniversalContinuousKernel_comp_homeomorph`.

## Formalization Notes

* In Definition 2 (`def:taylor_kernel`, `sections/intro.tex`, lines 121–128), absolute convergence
  of `K(t) = ∑_n a_n t^n` is stated on `[-D_W², D_W²]` where `D_W = diam(W)`. When `W ⊂ ℓ²` is
  translated away from the origin, inner products `⟪u, v⟫` can exceed `D_W²`: for the two-point
  compact set `W = {2 e₀, 3 e₀}` (`diam(W) = 1`) and `a_n = 2⁻ⁿ`, `∑_n a_n t^n` converges
  absolutely on `[-1, 1]` while `⟪u, v⟫ ≥ 4 > 2` for every `u, v ∈ W`, so `∑_n a_n ⟪u, v⟫^n`
  diverges everywhere on `W × W` (`not_summable_taylorKernel_of_diam_only`). Replacing `D_W` with
  the set radius `setRadius W = sup_{w ∈ W} ‖w‖` ensures `|⟪u, v⟫| ≤ (setRadius W)²` on `W × W`
  (`abs_inner_le_setRadius_sq`), under which `isUniversalContinuousKernel_taylorKernel` holds
  unconditionally; for the paper's embeddings (`Set.range (ell2Embed xSeq hq)`,
  `discretizedJointSet`, and `truncatedJointSet`), `setRadius W ≤ diam(X)` holds unconditionally
  (`setRadius_range_ell2Embed_le_diam`, `setRadius_discretizedJointSet_le`,
  `setRadius_truncatedJointSet_le`), so the paper's downstream universality results hold under
  convergence on `[-diam(X)², diam(X)²]`.
-/

public section

open MeasureTheory Set Filter Function ContinuousLinearMap
open scoped InnerProductSpace Topology NNReal ENNReal

namespace Papers.arxiv_2506_03661

/-! ### 1. Positive-definite symmetric kernels, RKHS evaluation, and feature pairs -/

/-- Scoped canonical real reproducing kernel Hilbert space instance on `hk.KolmogorovSpace`
compatible with `hk.kolmogorovFeature`. -/
noncomputable scoped instance instRKHSKolmogorovSpace {X : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) : RKHS ℝ hk.KolmogorovSpace X ℝ :=
  hk.rkhs

/-- A real kernel `k : X → X → ℝ` is positive semidefinite if and only if it is symmetric and
all nonempty finite quadratic forms `∑ i, ∑ j, a i * k (x i) (x j) * a j` are nonnegative. -/
theorem posSemidef_iff_symm_and_sum_nonneg {X : Type*} {k : X → X → ℝ} :
    Matrix.PosSemidef k ↔
      (∀ x y, k x y = k y x) ∧
        ∀ (n : ℕ), 0 < n → ∀ (x : Fin n → X) (a : Fin n → ℝ),
          0 ≤ ∑ i, ∑ j, a i * k (x i) (x j) * a j := by
  rw [TauCeti.posSemidef_iff_finite_sum.{_, _, 0}]
  refine ⟨fun ⟨hsymm, hpos⟩ ↦ ⟨fun x y ↦ by simpa using hsymm x y, fun n _ x a ↦ ?_⟩,
    fun ⟨hsymm, hpos⟩ ↦ ⟨fun x y ↦ by simpa using hsymm x y, ?_⟩⟩
  · simpa using hpos x a
  · intro ι _ x a
    classical
    by_cases hne : Nonempty ι
    · let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
      have h := hpos (Fintype.card ι) (Fintype.card_pos_iff.mpr hne) (x ∘ e) (a ∘ e)
      have hsum : (∑ i, ∑ j, a (e i) * k (x (e i)) (x (e j)) * a (e j)) =
          ∑ i : ι, ∑ j : ι, star (a i) * k (x i) (x j) * a j := by
        rw [← e.sum_comp]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← e.sum_comp]; simp
      rwa [← hsum]
    · have : IsEmpty ι := not_nonempty_iff.mp hne
      simp

/-- Evaluating the canonical feature vector `hk.kolmogorovFeature x` of a real positive-semidefinite
kernel `k` at `y` yields `k y x`. -/
@[grind =]
theorem kolmogorovFeature_eval {X : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (x y : X) :
    hk.kolmogorovFeature x y = k y x := by
  rw [hk.rkhs_apply, hk.inner_kolmogorovFeature]

/-- By symmetry of a real positive-semidefinite kernel `k`, evaluating `hk.kolmogorovFeature x` at
`y` also equals `k x y`. -/
theorem kolmogorovFeature_eval_symm {X : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (x y : X) :
    hk.kolmogorovFeature x y = k x y := by
  rw [kolmogorovFeature_eval]
  simpa using hk.isHermitian.apply x y

/-- **Reproducing property** on `hk.KolmogorovSpace`: taking the inner product of `h` with the
canonical feature vector `hk.kolmogorovFeature x` evaluates `h` at `x`. -/
@[simp, grind =]
theorem inner_kolmogorovSpace_kolmogorovFeature {X : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (h : hk.KolmogorovSpace) (x : X) :
    ⟪h, hk.kolmogorovFeature x⟫_ℝ = h x := by
  rw [hk.rkhs_apply, real_inner_comm]

/-- Every function in the canonical reproducing kernel Hilbert space of a jointly continuous real
positive-semidefinite kernel is continuous. -/
theorem continuous_of_mem_kolmogorovSpace {X : Type*} [TopologicalSpace X] {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (hkc : Continuous (uncurry k)) (h : hk.KolmogorovSpace) :
    Continuous h := by
  have heq : (h : X → ℝ) = fun x ↦ ⟪h, hk.kolmogorovFeature x⟫_ℝ :=
    funext fun x ↦ (inner_kolmogorovSpace_kolmogorovFeature hk h x).symm
  exact heq ▸ continuous_const.inner (hk.continuous_kolmogorovFeature hkc)

/-- Pointwise evaluation bound in `hk.KolmogorovSpace`: `|h x| ≤ ‖h‖ * √(k x x)`. -/
theorem abs_eval_kolmogorovSpace_le {X : Type*} {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (h : hk.KolmogorovSpace) (x : X) :
    |h x| ≤ ‖h‖ * √(k x x) := by
  rw [← inner_kolmogorovSpace_kolmogorovFeature hk h x]
  calc |⟪h, hk.kolmogorovFeature x⟫_ℝ|
      ≤ ‖h‖ * ‖hk.kolmogorovFeature x‖ := abs_real_inner_le_norm h (hk.kolmogorovFeature x)
    _ = ‖h‖ * √(‖hk.kolmogorovFeature x‖ ^ 2) := by rw [Real.sqrt_sq (norm_nonneg _)]
    _ = ‖h‖ * √(k x x) := by rw [hk.norm_kolmogorovFeature_sq x, RCLike.re_to_real]

/-- Continuous linear inclusion of the canonical reproducing kernel Hilbert space
`hk.KolmogorovSpace` of a continuous positive-semidefinite kernel on a compact space `X` into the
Banach space `C(X, ℝ)` equipped with the supremum norm. -/
noncomputable def rkhsToContinuousMap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (hkc : Continuous (uncurry k)) :
    hk.KolmogorovSpace →L[ℝ] C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ⟨h, continuous_of_mem_kolmogorovSpace hk hkc h⟩
      map_add' := fun f g ↦ by ext x; simp
      map_smul' := fun c f ↦ by ext x; simp }
    (‖(⟨fun x ↦ √(k x x), (hkc.comp (continuous_id.prodMk continuous_id)).sqrt⟩ : C(X, ℝ))‖)
    fun h ↦ by
      let d : C(X, ℝ) := ⟨fun x ↦ √(k x x), (hkc.comp (continuous_id.prodMk continuous_id)).sqrt⟩
      refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg d) (norm_nonneg h))).mpr fun x ↦ ?_
      change |h x| ≤ ‖d‖ * ‖h‖
      calc |h x|
          ≤ ‖h‖ * d x := abs_eval_kolmogorovSpace_le hk h x
        _ ≤ ‖h‖ * ‖d‖ := mul_le_mul_of_nonneg_left
            ((le_abs_self (d x)).trans (ContinuousMap.norm_coe_le_norm d x)) (norm_nonneg h)
        _ = ‖d‖ * ‖h‖ := mul_comm _ _

/-- Evaluating `rkhsToContinuousMap hk hkc h` at `x` agrees with `h x`. -/
@[simp, grind =]
theorem rkhsToContinuousMap_apply {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (hkc : Continuous (uncurry k))
    (h : hk.KolmogorovSpace) (x : X) :
    rkhsToContinuousMap hk hkc h x = h x := by
  rw [rkhsToContinuousMap]; rfl

/-- Coercing `rkhsToContinuousMap hk hkc h` to a function `X → ℝ` yields `⇑h`. -/
@[simp, grind =]
theorem coe_rkhsToContinuousMap {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (hkc : Continuous (uncurry k))
    (h : hk.KolmogorovSpace) :
    (rkhsToContinuousMap hk hkc h : X → ℝ) = h := by
  ext x; exact rkhsToContinuousMap_apply hk hkc h x

/-- The continuous inclusion `rkhsToContinuousMap hk hkc : hk.KolmogorovSpace →L[ℝ] C(X, ℝ)` is
injective. -/
theorem rkhsToContinuousMap_injective {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (hkc : Continuous (uncurry k)) :
    Function.Injective (rkhsToContinuousMap hk hkc) := by
  intro f g hfg; ext x
  simpa only [rkhsToContinuousMap_apply] using DFunLike.congr_fun hfg x

/-- Calling `rkhsToContinuousMap` on the canonical feature vector `hk.kolmogorovFeature x` gives the
continuous kernel section `y ↦ k x y`. -/
theorem rkhsToContinuousMap_kolmogorovFeature {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (hkc : Continuous (uncurry k)) (x : X) :
    (rkhsToContinuousMap hk hkc (hk.kolmogorovFeature x) : X → ℝ) = k x := by
  ext y; rw [coe_rkhsToContinuousMap]; exact kolmogorovFeature_eval_symm hk x y

section FeaturePairs

variable {X H₀ : Type*} [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
  {k : X → X → ℝ}

/-- The feature-to-function operator `Ψ : H₀ →L[ℝ] hk.KolmogorovSpace` associated to a Hilbert-space
feature pair `(Φ₀, H₀)` satisfying `⟪Φ₀ x, Φ₀ y⟫_ℝ = k x y`, defined as the Hilbert adjoint of the
canonical Kolmogorov comparison isometry `hk.kolmogorovIsometry Φ₀ hΦ₀`. -/
noncomputable def featureToMap (hk : Matrix.PosSemidef k) (Φ₀ : X → H₀)
    (hΦ₀ : ∀ x y, ⟪Φ₀ x, Φ₀ y⟫_ℝ = k x y) : H₀ →L[ℝ] hk.KolmogorovSpace :=
  (hk.kolmogorovIsometry Φ₀ hΦ₀).toContinuousLinearMap.adjoint

/-- Unfolding formula for `featureToMap`. -/
theorem featureToMap_def (hk : Matrix.PosSemidef k) (Φ₀ : X → H₀)
    (hΦ₀ : ∀ x y, ⟪Φ₀ x, Φ₀ y⟫_ℝ = k x y) :
    featureToMap hk Φ₀ hΦ₀ = (hk.kolmogorovIsometry Φ₀ hΦ₀).toContinuousLinearMap.adjoint := by
  rw [featureToMap]

/-- Evaluating `featureToMap hk Φ₀ hΦ₀ h₀` at `x` returns the feature inner product
`⟪h₀, Φ₀ x⟫_ℝ`. -/
@[grind =]
theorem featureToMap_apply (hk : Matrix.PosSemidef k) (Φ₀ : X → H₀)
    (hΦ₀ : ∀ x y, ⟪Φ₀ x, Φ₀ y⟫_ℝ = k x y) (h₀ : H₀) (x : X) :
    featureToMap hk Φ₀ hΦ₀ h₀ x = ⟪h₀, Φ₀ x⟫_ℝ := by
  rw [← inner_kolmogorovSpace_kolmogorovFeature hk, featureToMap_def,
    ContinuousLinearMap.adjoint_inner_left]
  simp

/-- `featureToMap hk Φ₀ hΦ₀` is a left inverse to the canonical comparison isometry
`hk.kolmogorovIsometry Φ₀ hΦ₀`. -/
@[simp, grind =]
theorem featureToMap_kolmogorovIsometry (hk : Matrix.PosSemidef k) (Φ₀ : X → H₀)
    (hΦ₀ : ∀ x y, ⟪Φ₀ x, Φ₀ y⟫_ℝ = k x y) (h : hk.KolmogorovSpace) :
    featureToMap hk Φ₀ hΦ₀ (hk.kolmogorovIsometry Φ₀ hΦ₀ h) = h :=
  ext_inner_right ℝ fun g ↦ by
    rw [featureToMap_def, ContinuousLinearMap.adjoint_inner_left]
    exact (hk.kolmogorovIsometry Φ₀ hΦ₀).inner_map_map h g

/-- For any feature pair `(Φ₀, H₀)` of `k`, the operator `featureToMap hk Φ₀ hΦ₀` is surjective onto
`hk.KolmogorovSpace`. -/
theorem featureToMap_surjective (hk : Matrix.PosSemidef k) (Φ₀ : X → H₀)
    (hΦ₀ : ∀ x y, ⟪Φ₀ x, Φ₀ y⟫_ℝ = k x y) :
    Function.Surjective (featureToMap hk Φ₀ hΦ₀) :=
  fun h ↦ ⟨hk.kolmogorovIsometry Φ₀ hΦ₀ h, featureToMap_kolmogorovIsometry hk Φ₀ hΦ₀ h⟩

/-- **Feature-pair characterization of the RKHS**: the underlying functions of `hk.KolmogorovSpace`
are precisely the functions `x ↦ ⟪h₀, Φ₀ x⟫_ℝ` as `h₀` ranges over `H₀`. -/
theorem range_coe_kolmogorovSpace_eq_feature (hk : Matrix.PosSemidef k) (Φ₀ : X → H₀)
    (hΦ₀ : ∀ x y, ⟪Φ₀ x, Φ₀ y⟫_ℝ = k x y) :
    Set.range (fun h : hk.KolmogorovSpace ↦ (⇑h : X → ℝ)) =
      {f : X → ℝ | ∃ h₀ : H₀, f = fun x ↦ ⟪h₀, Φ₀ x⟫_ℝ} := by
  ext f; simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine ⟨fun ⟨h, hh⟩ ↦ ⟨hk.kolmogorovIsometry Φ₀ hΦ₀ h, ?_⟩,
    fun ⟨h₀, hh₀⟩ ↦ ⟨featureToMap hk Φ₀ hΦ₀ h₀, ?_⟩⟩
  · ext x; rw [← hh, ← featureToMap_apply hk Φ₀ hΦ₀, featureToMap_kolmogorovIsometry]
  · ext x; rw [hh₀, featureToMap_apply]

/-- `featureToMap hk Φ₀ hΦ₀` is a contraction: `‖featureToMap hk Φ₀ hΦ₀ h₀‖ ≤ ‖h₀‖`. -/
theorem norm_featureToMap_le (hk : Matrix.PosSemidef k) (Φ₀ : X → H₀)
    (hΦ₀ : ∀ x y, ⟪Φ₀ x, Φ₀ y⟫_ℝ = k x y) (h₀ : H₀) :
    ‖featureToMap hk Φ₀ hΦ₀ h₀‖ ≤ ‖h₀‖ := by
  have hadj : ‖featureToMap hk Φ₀ hΦ₀‖ ≤ 1 := by
    rw [featureToMap_def, LinearIsometryEquiv.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h ↦ by
      rw [one_mul]; exact ((hk.kolmogorovIsometry Φ₀ hΦ₀).norm_map h).le
  calc ‖featureToMap hk Φ₀ hΦ₀ h₀‖
      ≤ ‖featureToMap hk Φ₀ hΦ₀‖ * ‖h₀‖ := (featureToMap hk Φ₀ hΦ₀).le_opNorm h₀
    _ ≤ 1 * ‖h₀‖ := mul_le_mul_of_nonneg_right hadj (norm_nonneg h₀)
    _ = ‖h₀‖ := one_mul _

/-- For every `h : hk.KolmogorovSpace`, `hk.kolmogorovIsometry Φ₀ hΦ₀ h` lies in the preimage fiber
`{h₀ : H₀ | featureToMap hk Φ₀ hΦ₀ h₀ = h}` and has norm equal to `‖h‖`. -/
theorem kolmogorovIsometry_mem_fiber_and_norm_eq (hk : Matrix.PosSemidef k) (Φ₀ : X → H₀)
    (hΦ₀ : ∀ x y, ⟪Φ₀ x, Φ₀ y⟫_ℝ = k x y) (h : hk.KolmogorovSpace) :
    hk.kolmogorovIsometry Φ₀ hΦ₀ h ∈ {h₀ : H₀ | featureToMap hk Φ₀ hΦ₀ h₀ = h} ∧
      ‖hk.kolmogorovIsometry Φ₀ hΦ₀ h‖ = ‖h‖ :=
  ⟨featureToMap_kolmogorovIsometry hk Φ₀ hΦ₀ h, (hk.kolmogorovIsometry Φ₀ hΦ₀).norm_map h⟩

/-- **Minimum-norm representation over a feature pair**: for any `h : hk.KolmogorovSpace`, its RKHS
norm equals `inf {‖h₀‖ | featureToMap hk Φ₀ hΦ₀ h₀ = h}`. -/
theorem norm_eq_sInf_featureToMap (hk : Matrix.PosSemidef k) (Φ₀ : X → H₀)
    (hΦ₀ : ∀ x y, ⟪Φ₀ x, Φ₀ y⟫_ℝ = k x y) (h : hk.KolmogorovSpace) :
    ‖h‖ = sInf ((fun h₀ : H₀ ↦ ‖h₀‖) '' {h₀ : H₀ | featureToMap hk Φ₀ hΦ₀ h₀ = h}) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨‖hk.kolmogorovIsometry Φ₀ hΦ₀ h‖, hk.kolmogorovIsometry Φ₀ hΦ₀ h,
      featureToMap_kolmogorovIsometry hk Φ₀ hΦ₀ h, rfl⟩ ?_
    rintro _ ⟨h₀, rfl : featureToMap hk Φ₀ hΦ₀ h₀ = h, rfl⟩
    exact norm_featureToMap_le hk Φ₀ hΦ₀ h₀
  · refine csInf_le ⟨0, by rintro _ ⟨h₀, _, rfl⟩; exact norm_nonneg h₀⟩ ?_
    exact ⟨hk.kolmogorovIsometry Φ₀ hΦ₀ h, featureToMap_kolmogorovIsometry hk Φ₀ hΦ₀ h,
      (hk.kolmogorovIsometry Φ₀ hΦ₀).norm_map h⟩

end FeaturePairs

/-! ### 2. Universal continuous kernels, compact restriction, and pullback -/

/-- A real kernel `k : X → X → ℝ` on a topological space `X` is a *universal continuous kernel* if
it is positive semidefinite, jointly continuous on `X × X`, and universal in the sense of
`TauCeti.IsUniversalKernel`. -/
def IsUniversalContinuousKernel {X : Type*} [TopologicalSpace X] (k : X → X → ℝ) : Prop :=
  Matrix.PosSemidef k ∧ Continuous (uncurry k) ∧ TauCeti.IsUniversalKernel k

/-- Unfolding characterization of `IsUniversalContinuousKernel`. -/
theorem isUniversalContinuousKernel_def {X : Type*} [TopologicalSpace X] (k : X → X → ℝ) :
    IsUniversalContinuousKernel k ↔
      Matrix.PosSemidef k ∧ Continuous (uncurry k) ∧ TauCeti.IsUniversalKernel k := by
  rw [IsUniversalContinuousKernel]

/-- Positive semidefiniteness projection of `IsUniversalContinuousKernel`. -/
theorem IsUniversalContinuousKernel.posSemidef {X : Type*} [TopologicalSpace X] {k : X → X → ℝ}
    (hk : IsUniversalContinuousKernel k) : Matrix.PosSemidef k :=
  hk.1

/-- Joint continuity projection of `IsUniversalContinuousKernel`. -/
theorem IsUniversalContinuousKernel.continuous {X : Type*} [TopologicalSpace X] {k : X → X → ℝ}
    (hk : IsUniversalContinuousKernel k) : Continuous (uncurry k) :=
  hk.2.1

/-- `TauCeti.IsUniversalKernel` projection of `IsUniversalContinuousKernel`. -/
theorem IsUniversalContinuousKernel.isUniversalKernel {X : Type*} [TopologicalSpace X]
    {k : X → X → ℝ} (hk : IsUniversalContinuousKernel k) : TauCeti.IsUniversalKernel k :=
  hk.2.2

/-- For a continuous positive-semidefinite kernel `k` on a compact metric space `X`, `k` is a
universal continuous kernel if and only if its RKHS has dense image in `C(X, ℝ)`. -/
theorem isUniversalContinuousKernel_iff_denseRange {X : Type*} [MetricSpace X] [CompactSpace X]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (hkc : Continuous (uncurry k)) :
    IsUniversalContinuousKernel k ↔ DenseRange (rkhsToContinuousMap hk hkc) := by
  let ι := rkhsToContinuousMap hk hkc
  let S : Submodule ℝ C(X, ℝ) := Submodule.span ℝ {f : C(X, ℝ) | ∃ x, ⇑f = k x}
  let F : Submodule ℝ hk.KolmogorovSpace := Submodule.span ℝ (Set.range hk.kolmogorovFeature)
  have hSF : S = F.map ι.toLinearMap := by
    apply le_antisymm
    · refine Submodule.span_le.mpr fun f ⟨x, hfx⟩ ↦
        ⟨hk.kolmogorovFeature x, Submodule.subset_span ⟨x, rfl⟩, ?_⟩
      ext y; change ι (hk.kolmogorovFeature x) y = f y
      rw [rkhsToContinuousMap_apply, kolmogorovFeature_eval_symm hk x y, hfx]
    · rw [Submodule.map_le_iff_le_comap]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, rfl⟩
      exact Submodule.subset_span ⟨x, rkhsToContinuousMap_kolmogorovFeature hk hkc x⟩
  constructor
  · rintro ⟨_, _, hku⟩
    rw [TauCeti.isUniversalKernel_def] at hku
    change Dense (S : Set C(X, ℝ)) at hku
    refine Dense.mono ?_ hku
    rw [hSF]; rintro _ ⟨h, _, rfl⟩; exact ⟨h, rfl⟩
  · intro hdense
    refine ⟨hk, hkc, ?_⟩
    rw [TauCeti.isUniversalKernel_def]
    change Dense (S : Set C(X, ℝ)); rw [hSF]
    intro g; rw [Metric.mem_closure_iff]; intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨_, ⟨h, rfl⟩, hh⟩ := Metric.mem_closure_iff.mp (hdense g) (ε / 2) hε2
    have hF_dense : Dense (F : Set hk.KolmogorovSpace) :=
      Submodule.dense_iff_topologicalClosure_eq_top.mpr hk.kolmogorovFeature_dense
    by_cases hι : ‖ι‖ = 0
    · have hι0 : ι = 0 := norm_eq_zero.mp hι
      refine ⟨0, (F.map ι.toLinearMap).zero_mem, ?_⟩
      change dist g (ι h) < ε / 2 at hh
      rw [hι0, zero_apply] at hh
      exact hh.trans (half_lt_self hε)
    · have hι_pos : 0 < ‖ι‖ := lt_of_le_of_ne (norm_nonneg ι) (Ne.symm hι)
      obtain ⟨u, huF, hu⟩ :=
        Metric.mem_closure_iff.mp (hF_dense h) (ε / 2 / ‖ι‖) (div_pos hε2 hι_pos)
      refine ⟨ι u, ⟨u, huF, rfl⟩, ?_⟩
      calc dist g (ι u)
          ≤ dist g (ι h) + dist (ι h) (ι u) := dist_triangle g (ι h) (ι u)
        _ < ε / 2 + ‖ι (h - u)‖ := by
          rw [dist_eq_norm (ι h) (ι u), ← map_sub]
          exact add_lt_add_of_lt_of_le hh le_rfl
        _ ≤ ε / 2 + ‖ι‖ * ‖h - u‖ := add_le_add le_rfl (ι.le_opNorm (h - u))
        _ < ε / 2 + ‖ι‖ * (ε / 2 / ‖ι‖) := by
          rw [dist_eq_norm] at hu
          exact add_lt_add_right (mul_lt_mul_of_pos_left hu hι_pos) (ε / 2)
        _ = ε := by rw [mul_div_cancel₀ _ (ne_of_gt hι_pos), add_halves]

/-- **Supremum-norm characterization of universal continuous kernels**: a continuous
positive-semidefinite kernel `k` on a compact metric space `X` is universal if and only if for
every `ε > 0` and every `f ∈ C(X, ℝ)`, there exists `h` in `hk.KolmogorovSpace` with
`‖f - rkhsToContinuousMap hk hkc h‖ ≤ ε`. -/
theorem isUniversalContinuousKernel_iff_forall_approx {X : Type*} [MetricSpace X] [CompactSpace X]
    {k : X → X → ℝ} (hk : Matrix.PosSemidef k) (hkc : Continuous (uncurry k)) :
    IsUniversalContinuousKernel k ↔
      ∀ ε : ℝ, 0 < ε → ∀ f : C(X, ℝ),
        ∃ h : hk.KolmogorovSpace, ‖f - rkhsToContinuousMap hk hkc h‖ ≤ ε := by
  rw [isUniversalContinuousKernel_iff_denseRange hk hkc]
  refine ⟨fun hdense ε hε f ↦ ?_, fun happrox f ↦ ?_⟩
  · obtain ⟨_, ⟨h, rfl⟩, hg⟩ := Metric.mem_closure_iff.mp (hdense f) ε hε
    rw [dist_eq_norm] at hg; exact ⟨h, hg.le⟩
  · rw [Metric.mem_closure_iff]; intro ε hε
    obtain ⟨h, hh⟩ := happrox (ε / 2) (half_pos hε) f
    refine ⟨rkhsToContinuousMap hk hkc h, ⟨h, rfl⟩, ?_⟩
    rw [dist_eq_norm]; exact hh.trans_lt (half_lt_self hε)

/-- **Compact-subset restriction of universal continuous kernels**: restricting a universal
continuous kernel `kW` on a compact metric space `W` to any compact subset `V ⊆ W` yields a
universal continuous kernel on `V`. -/
theorem IsUniversalContinuousKernel.restrict {W : Type*} [MetricSpace W] [CompactSpace W]
    {kW : W → W → ℝ} (hkW : IsUniversalContinuousKernel kW) {V : Set W} (hV : IsCompact V) :
    IsUniversalContinuousKernel (fun u v : V ↦ kW u v) := by
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV
  let kV : V → V → ℝ := fun u v ↦ kW u v
  have hkV : Matrix.PosSemidef kV := hkW.posSemidef.submatrix Subtype.val
  have hkVc : Continuous (uncurry kV) :=
    hkW.continuous.comp (continuous_subtype_val.prodMap continuous_subtype_val)
  rw [isUniversalContinuousKernel_iff_forall_approx hkV hkVc]
  intro ε hε f
  obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hV.isClosed f
  obtain ⟨hW, hhW⟩ :=
    (isUniversalContinuousKernel_iff_forall_approx hkW.posSemidef hkW.continuous).mp
      hkW (ε / 2) (half_pos hε) F
  let Φ₀ : V → hkW.posSemidef.KolmogorovSpace := fun u ↦ hkW.posSemidef.kolmogorovFeature u
  have hΦ₀ : ∀ u v : V, ⟪Φ₀ u, Φ₀ v⟫_ℝ = kV u v :=
    fun u v ↦ hkW.posSemidef.inner_kolmogorovFeature u v
  let hV_elem : hkV.KolmogorovSpace := featureToMap hkV Φ₀ hΦ₀ hW
  refine ⟨hV_elem, (ContinuousMap.norm_le _ hε.le).mpr fun u ↦ ?_⟩
  have heval : rkhsToContinuousMap hkV hkVc hV_elem u = hW u := by
    rw [rkhsToContinuousMap_apply]
    change featureToMap hkV Φ₀ hΦ₀ hW u = hW u
    rw [featureToMap_apply, inner_kolmogorovSpace_kolmogorovFeature]
  have hFu : F u = f u := by simpa using DFunLike.congr_fun hF u
  calc ‖(f - rkhsToContinuousMap hkV hkVc hV_elem) u‖
      = ‖(F - rkhsToContinuousMap hkW.posSemidef hkW.continuous hW) u‖ := by simp [heval, hFu]
    _ ≤ ‖F - rkhsToContinuousMap hkW.posSemidef hkW.continuous hW‖ :=
        ContinuousMap.norm_coe_le_norm (F - rkhsToContinuousMap hkW.posSemidef hkW.continuous hW) u
    _ ≤ ε / 2 := hhW
    _ ≤ ε := (half_lt_self hε).le

/-- Pulling back a positive-semidefinite kernel `kY : Y → Y → ℝ` along any map `φ : X → Y`
preserves positive semidefiniteness. -/
theorem posSemidef_comp_kernel {X Y : Type*} {kY : Y → Y → ℝ}
    (hkY : Matrix.PosSemidef kY) (φ : X → Y) :
    Matrix.PosSemidef (fun x x' ↦ kY (φ x) (φ x')) :=
  hkY.submatrix φ

/-- **RKHS pullback function-space identity**: the functions in the canonical RKHS of the pullback
kernel `(x, x') ↦ kY (φ x) (φ x')` are precisely the compositions `hY ∘ φ` as `hY` ranges over the
canonical RKHS of `kY`. -/
theorem range_coe_pullback_kernel {X Y : Type*} {kY : Y → Y → ℝ}
    (hkY : Matrix.PosSemidef kY) (φ : X → Y) :
    Set.range (fun hX : (posSemidef_comp_kernel hkY φ).KolmogorovSpace ↦ (⇑hX : X → ℝ)) =
      {f : X → ℝ | ∃ hY : hkY.KolmogorovSpace, f = hY ∘ φ} := by
  have hΦ : ∀ x x' : X,
      ⟪(hkY.kolmogorovFeature ∘ φ) x, (hkY.kolmogorovFeature ∘ φ) x'⟫_ℝ = kY (φ x) (φ x') :=
    fun x x' ↦ hkY.inner_kolmogorovFeature (φ x) (φ x')
  rw [range_coe_kolmogorovSpace_eq_feature (posSemidef_comp_kernel hkY φ)
    (hkY.kolmogorovFeature ∘ φ) hΦ]
  ext f; simp [Function.comp_def]

/-- Pulling back a universal continuous kernel `kY` on a compact metric space `Y` along a
homeomorphism `φ : X ≃ₜ Y` from a compact metric space `X` yields a universal continuous kernel on
`X`. -/
theorem isUniversalContinuousKernel_comp_homeomorph {X Y : Type*}
    [MetricSpace X] [CompactSpace X] [MetricSpace Y] [CompactSpace Y]
    {kY : Y → Y → ℝ} (φ : X ≃ₜ Y) (hkY : IsUniversalContinuousKernel kY) :
    IsUniversalContinuousKernel (fun x x' ↦ kY (φ x) (φ x')) := by
  let kX : X → X → ℝ := fun x x' ↦ kY (φ x) (φ x')
  have hkX : Matrix.PosSemidef kX := posSemidef_comp_kernel hkY.posSemidef φ
  have hkXc : Continuous (uncurry kX) :=
    hkY.continuous.comp (φ.continuous.prodMap φ.continuous)
  rw [isUniversalContinuousKernel_iff_forall_approx hkX hkXc]
  intro ε hε fX
  let fY : C(Y, ℝ) := fX.comp ⟨φ.symm, φ.symm.continuous⟩
  obtain ⟨hY, hhY⟩ :=
    (isUniversalContinuousKernel_iff_forall_approx hkY.posSemidef hkY.continuous).mp hkY ε hε fY
  obtain ⟨hX, hhX⟩ : ∃ hX : hkX.KolmogorovSpace, (⇑hX : X → ℝ) = hY ∘ φ := by
    have hmem : (hY ∘ φ : X → ℝ) ∈
        {f : X → ℝ | ∃ hY' : hkY.posSemidef.KolmogorovSpace, f = hY' ∘ φ} := ⟨hY, rfl⟩
    rwa [← range_coe_pullback_kernel hkY.posSemidef φ] at hmem
  refine ⟨hX, (ContinuousMap.norm_le _ hε.le).mpr fun x ↦ ?_⟩
  have heval : rkhsToContinuousMap hkX hkXc hX x = hY (φ x) := by
    rw [rkhsToContinuousMap_apply]; exact congrFun hhX x
  have hfYx : fY (φ x) = fX x := by simp [fY]
  calc ‖(fX - rkhsToContinuousMap hkX hkXc hX) x‖
      = ‖(fY - rkhsToContinuousMap hkY.posSemidef hkY.continuous hY) (φ x)‖ := by
        simp [heval, hfYx]
    _ ≤ ‖fY - rkhsToContinuousMap hkY.posSemidef hkY.continuous hY‖ :=
        ContinuousMap.norm_coe_le_norm (fY - rkhsToContinuousMap hkY.posSemidef hkY.continuous hY)
          (φ x)
    _ ≤ ε := hhY

/-! ### 3. Set radius, Taylor kernels, and the diameter-only counterexample -/

/-- The radius `R_W = sup_{w ∈ W} ‖w‖` of a subset `W` of a seminormed group `E`. -/
noncomputable def setRadius {E : Type*} [SeminormedAddCommGroup E] (W : Set E) : ℝ :=
  sSup ((fun w : E ↦ ‖w‖) '' W)

/-- Unfolding formula for `setRadius`. -/
theorem setRadius_def {E : Type*} [SeminormedAddCommGroup E] (W : Set E) :
    setRadius W = sSup ((fun w : E ↦ ‖w‖) '' W) := by
  rw [setRadius]

/-- Every element of a compact set `W` has norm bounded above by `setRadius W`. -/
theorem norm_le_setRadius {E : Type*} [SeminormedAddCommGroup E] {W : Set E}
    (hW : IsCompact W) {w : E} (hw : w ∈ W) :
    ‖w‖ ≤ setRadius W := by
  rw [setRadius_def]
  exact le_csSup (hW.image continuous_norm).bddAbove ⟨w, hw, rfl⟩

/-- The set radius of a nonempty compact set `W` is nonnegative. -/
theorem setRadius_nonneg {E : Type*} [SeminormedAddCommGroup E] {W : Set E}
    (hW : IsCompact W) (hne : W.Nonempty) :
    0 ≤ setRadius W := by
  obtain ⟨w, hw⟩ := hne
  exact (norm_nonneg w).trans (norm_le_setRadius hW hw)

/-- On a nonempty compact set `W`, `setRadius W` is attained at some element `w ∈ W`. -/
theorem exists_norm_eq_setRadius {E : Type*} [SeminormedAddCommGroup E] {W : Set E}
    (hW : IsCompact W) (hne : W.Nonempty) :
    ∃ w ∈ W, ‖w‖ = setRadius W := by
  rw [setRadius_def]
  rcases (hW.image continuous_norm).sSup_mem (hne.image _) with ⟨w, hw, hnorm⟩
  exact ⟨w, hw, hnorm⟩

/-- Cauchy–Schwarz bound on a compact set `W`: `|⟪u, v⟫_ℝ| ≤ (setRadius W) ^ 2` for `u, v ∈ W`. -/
theorem abs_inner_le_setRadius_sq {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Set E} (hW : IsCompact W) {u v : E} (hu : u ∈ W) (hv : v ∈ W) :
    |⟪u, v⟫_ℝ| ≤ setRadius W ^ 2 := by
  have hR : 0 ≤ setRadius W := (norm_nonneg u).trans (norm_le_setRadius hW hu)
  calc |⟪u, v⟫_ℝ|
      ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
    _ ≤ setRadius W * setRadius W :=
      mul_le_mul (norm_le_setRadius hW hu) (norm_le_setRadius hW hv) (norm_nonneg v) hR
    _ = setRadius W ^ 2 := (sq (setRadius W)).symm

/-- Scalar power-series profile `K(t) = ∑' n : ℕ, a n * t ^ n` of a Taylor kernel. -/
noncomputable def taylorProfile (a : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, a n * t ^ n

/-- Unfolding formula for `taylorProfile`. -/
theorem taylorProfile_def (a : ℕ → ℝ) (t : ℝ) :
    taylorProfile a t = ∑' n : ℕ, a n * t ^ n := by
  rw [taylorProfile]

/-- The Taylor kernel `(u, v) ↦ ∑' n : ℕ, a n * ⟪u, v⟫_ℝ ^ n` restricted to a subset `W` of a real
inner-product space `E`. -/
noncomputable def taylorKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Set E) (a : ℕ → ℝ) (u v : W) : ℝ :=
  taylorProfile a ⟪(u : E), (v : E)⟫_ℝ

/-- Unfolding formula for `taylorKernel`. -/
theorem taylorKernel_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Set E) (a : ℕ → ℝ) (u v : W) :
    taylorKernel W a u v = taylorProfile a ⟪(u : E), (v : E)⟫_ℝ := by
  rw [taylorKernel]

/-- Simp evaluation lemma for `taylorKernel`. -/
@[simp, grind =]
theorem taylorKernel_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Set E) (a : ℕ → ℝ) (u v : W) :
    taylorKernel W a u v = ∑' n : ℕ, a n * ⟪(u : E), (v : E)⟫_ℝ ^ n := by
  rw [taylorKernel_def, taylorProfile_def]

/-- Express `taylorKernel W a` as `TauCeti.powerSeriesKernel` of the ambient inner-product kernel on
`W`. -/
private theorem taylorKernel_eq_powerSeriesKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W : Set E) (a : ℕ → ℝ) :
    taylorKernel W a = TauCeti.powerSeriesKernel a (fun u v : W ↦ ⟪(u : E), (v : E)⟫_ℝ) := by
  ext u v; rw [taylorKernel_apply, TauCeti.powerSeriesKernel_def]; simp

/-- Hahn–Banach + compact signed Riesz–Markov criterion for universality of a jointly continuous
kernel on a compact metric space: `TauCeti.IsUniversalKernel k` holds whenever any two finite Borel
measures `μ, ν` having equal section integrals `∫ y, k x y ∂μ = ∫ y, k x y ∂ν` assign equal
integrals to every `f ∈ C(X, ℝ)`. -/
private theorem isUniversalKernel_of_forall_measure_integral_eq
    {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {k : X → X → ℝ} (hkc : Continuous (uncurry k))
    (hsep : ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      (∀ x : X, ∫ y : X, k x y ∂μ = ∫ y : X, k x y ∂ν) →
        ∀ f : C(X, ℝ), ∫ y : X, f y ∂μ = ∫ y : X, f y ∂ν) :
    TauCeti.IsUniversalKernel k := by
  let S : Submodule ℝ C(X, ℝ) := Submodule.span ℝ {f : C(X, ℝ) | ∃ x, ⇑f = k x}
  rw [TauCeti.isUniversalKernel_def]
  change Dense (S : Set C(X, ℝ)); rw [S.dense_iff_topologicalClosure_eq_top]
  by_contra hne
  have hnot_top : ∃ g : C(X, ℝ), g ∉ S.topologicalClosure := by
    by_contra hall; push Not at hall; exact hne (Submodule.eq_top_iff'.mpr hall)
  obtain ⟨g, hg⟩ := hnot_top
  obtain ⟨φ, u, hS_lt, hu_lt⟩ :=
    geometric_hahn_banach_closed_point S.topologicalClosure.convex
      S.isClosed_topologicalClosure hg
  have hφS : ∀ f ∈ S.topologicalClosure, φ f = 0 := fun f hf ↦ by
    by_contra hφf
    have hlt := hS_lt ((u / φ f) • f) (S.topologicalClosure.smul_mem (u / φ f) hf)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hφf] at hlt
    exact lt_irrefl u hlt
  have hφg : φ g ≠ 0 := fun h0 ↦ by
    have hlt0 := hS_lt 0 S.topologicalClosure.zero_mem
    rw [map_zero] at hlt0; rw [h0] at hu_lt; exact lt_asymm hlt0 hu_lt
  let μs := (MeasureTheory.signedRieszMarkovEquiv φ).toSignedMeasure
  let μ : Measure X := μs.toJordanDecomposition.posPart
  let ν : Measure X := μs.toJordanDecomposition.negPart
  have hφ_int : ∀ f : C(X, ℝ), φ f = ∫ y, f y ∂μ - ∫ y, f y ∂ν :=
    MeasureTheory.signedRieszMarkovEquiv_apply_integral φ
  have hsec : ∀ x : X, ∫ y : X, k x y ∂μ = ∫ y : X, k x y ∂ν := fun x ↦ by
    let kx : C(X, ℝ) := ⟨k x, hkc.comp (continuous_const.prodMk continuous_id)⟩
    have h0 := hφS kx (S.le_topologicalClosure (Submodule.subset_span ⟨x, rfl⟩))
    rw [hφ_int kx] at h0; exact sub_eq_zero.mp h0
  exact hφg ((hφ_int g).trans (sub_eq_zero.mpr (hsep μ ν hsec g)))

/-- Generating set `{u ↦ Real.exp ⟪x, u⟫_ℝ | x : E}` of exponential linear functionals in
`C(W, ℝ)`. -/
private noncomputable def expInnerGenerators {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W : Set E) : Set C(W, ℝ) :=
  Set.range fun x : E ↦
    (⟨fun u : W ↦ Real.exp ⟪x, (u : E)⟫_ℝ,
      Real.continuous_exp.comp (continuous_const.inner continuous_subtype_val)⟩ : C(W, ℝ))

/-- The `ℝ`-subalgebra of `C(W, ℝ)` consisting of finite `ℝ`-linear combinations of
`u ↦ Real.exp ⟪x, u⟫_ℝ` for `x : E`. -/
private noncomputable def expInnerSubalgebra {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (W : Set E) : Subalgebra ℝ C(W, ℝ) where
  carrier := Submodule.span ℝ (expInnerGenerators W)
  zero_mem' := Submodule.zero_mem _
  add_mem' ha hb := Submodule.add_mem _ ha hb
  one_mem' := Submodule.subset_span ⟨0, by ext u; simp⟩
  mul_mem' {a b} ha hb := by
    refine Submodule.span_induction (p := fun a _ ↦ a * b ∈ Submodule.span ℝ (expInnerGenerators W))
      ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [add_mul]; exact Submodule.add_mem _ h1 h2)
      (fun c _ _ h1 ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h1) ha
    rintro _ ⟨x, rfl⟩
    refine Submodule.span_induction (p := fun b _ ↦ _ * b ∈ Submodule.span ℝ (expInnerGenerators W))
      ?_ (by simp) (fun _ _ _ _ h1 h2 ↦ by rw [mul_add]; exact Submodule.add_mem _ h1 h2)
      (fun c _ _ h1 ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c h1) hb
    rintro _ ⟨y, rfl⟩
    refine Submodule.subset_span ⟨x + y, ?_⟩
    ext u; simp [← Real.exp_add, inner_add_left]
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨0, by ext u; simp⟩)

/-- `expInnerSubalgebra W` is dense in `C(W, ℝ)` when `W` is compact. -/
private theorem expInnerSubalgebra_dense {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {W : Set E} [CompactSpace W] :
    (expInnerSubalgebra W).topologicalClosure = ⊤ := by
  refine ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ fun u v huv ↦ ?_
  let x : E := (u : E) - (v : E)
  let fx : C(W, ℝ) := ⟨fun w : W ↦ Real.exp ⟪x, (w : E)⟫_ℝ,
    Real.continuous_exp.comp (continuous_const.inner continuous_subtype_val)⟩
  refine ⟨fx, ⟨fx, Submodule.subset_span ⟨x, rfl⟩, rfl⟩, ?_⟩
  change Real.exp ⟪x, (u : E)⟫_ℝ ≠ Real.exp ⟪x, (v : E)⟫_ℝ
  rw [Ne, Real.exp_eq_exp]; intro heq
  have hdiff : ⟪x, (u : E) - (v : E)⟫_ℝ = 0 := by rw [inner_sub_right, heq, sub_self]
  exact sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr huv) (inner_self_eq_zero.mp hdiff)

/-- If two finite Borel measures on a compact subset `W ⊆ E` assign equal integrals to
`u ↦ Real.exp ⟪x, u⟫_ℝ` for every `x : E`, they assign equal integrals to every `f ∈ C(W, ℝ)`. -/
private theorem integral_eq_of_forall_exp_inner_integral_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Set E} [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    {μ ν : Measure W} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hexp : ∀ x : E, ∫ u : W, Real.exp ⟪x, (u : E)⟫_ℝ ∂μ =
      ∫ u : W, Real.exp ⟪x, (u : E)⟫_ℝ ∂ν)
    (f : C(W, ℝ)) :
    ∫ u : W, f u ∂μ = ∫ u : W, f u ∂ν := by
  let Lμ := (MeasureTheory.RadonSignedMeasure.ofMeasure μ).toContinuousMapDual
  let Lν := (MeasureTheory.RadonSignedMeasure.ofMeasure ν).toContinuousMapDual
  have hspan : EqOn Lμ Lν (expInnerSubalgebra W : Set C(W, ℝ)) := fun g hg ↦ by
    change g ∈ Submodule.span ℝ (expInnerGenerators W) at hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨x, rfl⟩
      simp only [Lμ, Lν, MeasureTheory.RadonSignedMeasure.toContinuousMapDual_ofMeasure]
      exact hexp x
    | zero => simp
    | add _ _ _ _ hg₁ hg₂ => simp [map_add, hg₁, hg₂]
    | smul _ _ _ hg₁ => simp [map_smul, hg₁]
  have hdense : Dense (expInnerSubalgebra W : Set C(W, ℝ)) := by
    rw [dense_iff_closure_eq, ← Subalgebra.topologicalClosure_coe, expInnerSubalgebra_dense]; rfl
  have heq := congrFun (Continuous.ext_on hdense Lμ.continuous Lν.continuous hspan) f
  simpa only [Lμ, Lν, MeasureTheory.RadonSignedMeasure.toContinuousMapDual_ofMeasure] using heq

/-- Symmetry + Fubini helper for continuous kernels on compact metric Borel spaces. -/
private theorem swap_symm_double_integral {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] {K : X → X → ℝ} (hKc : Continuous (uncurry K))
    (hsymm : ∀ x y, K x y = K y x) (ρ₁ ρ₂ : Measure X) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] :
    ∫ v : X, (∫ u : X, K v u ∂ρ₂) ∂ρ₁ = ∫ v : X, (∫ u : X, K v u ∂ρ₁) ∂ρ₂ := by
  have hint : Integrable (uncurry K) (ρ₁.prod ρ₂) := hKc.integrable_of_compactSpace
  have hswap := integral_integral_swap hint
  rw [hswap]
  exact integral_congr_ae (ae_of_all _ fun u ↦ integral_congr_ae (ae_of_all _ fun v ↦ hsymm v u))

/-- Interchanging `∑' n` and finite Bochner integration for `a n * ⟪v, u⟫_ℝ ^ n` on compact `W`. -/
private theorem integral_taylorKernel_eq_tsum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Set E} (hW : IsCompact W) [MeasurableSpace W] [BorelSpace W]
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsum : Summable fun n : ℕ ↦ a n * (setRadius W ^ 2) ^ n)
    (ρ : Measure W) [IsFiniteMeasure ρ] (v : W) :
    ∫ u : W, taylorKernel W a v u ∂ρ =
      ∑' n : ℕ, a n * ∫ u : W, ⟪(v : E), (u : E)⟫_ℝ ^ n ∂ρ := by
  have : CompactSpace W := isCompact_iff_compactSpace.mp hW
  let F : ℕ → W → ℝ := fun n u ↦ a n * ⟪(v : E), (u : E)⟫_ℝ ^ n
  have hF_int (n : ℕ) : Integrable (F n) ρ :=
    (continuous_const.mul ((continuous_const.inner continuous_subtype_val).pow n))
      |>.integrable_of_compactSpace
  have hF_bound (n : ℕ) (u : W) : ‖F n u‖ ≤ a n * (setRadius W ^ 2) ^ n := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha n), abs_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_inner_le_setRadius_sq hW v.2 u.2) n) (ha n)
  have hnorm_sum : Summable fun n : ℕ ↦ ∫ u : W, ‖F n u‖ ∂ρ := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) (hsum.mul_right (ρ.real Set.univ))
    calc ∫ u : W, ‖F n u‖ ∂ρ
        ≤ ∫ _ : W, a n * (setRadius W ^ 2) ^ n ∂ρ :=
          integral_mono (hF_int n).norm (integrable_const _) (hF_bound n)
      _ = (a n * (setRadius W ^ 2) ^ n) * ρ.real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
  have htsum := (integral_tsum_of_summable_integral_norm hF_int hnorm_sum).symm
  simp only [F, ← taylorKernel_apply, integral_const_mul] at htsum
  exact htsum

/-- Double-integral series interchange and summability for `taylorKernel W a`. -/
private theorem double_integral_taylorKernel_eq_tsum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Set E} (hW : IsCompact W) [MeasurableSpace W] [BorelSpace W]
    {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hsum : Summable fun n : ℕ ↦ a n * (setRadius W ^ 2) ^ n)
    (ρ₁ ρ₂ : Measure W) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] :
    (Summable fun n : ℕ ↦ a n * ∫ v : W, (∫ u : W, ⟪(v : E), (u : E)⟫_ℝ ^ n ∂ρ₁) ∂ρ₂) ∧
      ∫ v : W, (∫ u : W, taylorKernel W a v u ∂ρ₁) ∂ρ₂ =
        ∑' n : ℕ, a n * ∫ v : W, (∫ u : W, ⟪(v : E), (u : E)⟫_ℝ ^ n ∂ρ₁) ∂ρ₂ := by
  have : CompactSpace W := isCompact_iff_compactSpace.mp hW
  let G : ℕ → W → ℝ := fun n v ↦ a n * ∫ u : W, ⟪(v : E), (u : E)⟫_ℝ ^ n ∂ρ₁
  have hG_cont (n : ℕ) : Continuous (G n) := by
    refine continuous_const.mul (continuous_of_dominated
      (bound := fun _ : W ↦ (setRadius W ^ 2) ^ n) ?_ ?_
      (integrable_const ((setRadius W ^ 2) ^ n)) ?_)
    · intro v; exact ((continuous_const.inner continuous_subtype_val).pow n).aestronglyMeasurable
    · intro v; refine ae_of_all _ fun u ↦ ?_
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_inner_le_setRadius_sq hW v.2 u.2) n
    · exact ae_of_all _ fun _ ↦ (continuous_subtype_val.inner continuous_const).pow n
  have hG_int (n : ℕ) : Integrable (G n) ρ₂ := (hG_cont n).integrable_of_compactSpace
  have hG_bound (n : ℕ) (v : W) : ‖G n v‖ ≤ (a n * (setRadius W ^ 2) ^ n) * ρ₁.real Set.univ := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha n), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (ha n)
    have hint_u : Integrable (fun u : W ↦ ⟪(v : E), (u : E)⟫_ℝ ^ n) ρ₁ :=
      ((continuous_const.inner continuous_subtype_val).pow n).integrable_of_compactSpace
    calc |∫ u : W, ⟪(v : E), (u : E)⟫_ℝ ^ n ∂ρ₁|
        = ‖∫ u : W, ⟪(v : E), (u : E)⟫_ℝ ^ n ∂ρ₁‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u : W, ‖⟪(v : E), (u : E)⟫_ℝ ^ n‖ ∂ρ₁ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : W, (setRadius W ^ 2) ^ n ∂ρ₁ :=
          integral_mono hint_u.norm (integrable_const _) fun u ↦ by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_inner_le_setRadius_sq hW v.2 u.2) n
      _ = (setRadius W ^ 2) ^ n * ρ₁.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  have hnorm_sum : Summable fun n : ℕ ↦ ∫ v : W, ‖G n v‖ ∂ρ₂ := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) ((hsum.mul_right (ρ₁.real Set.univ)).mul_right (ρ₂.real Set.univ))
    calc ∫ v : W, ‖G n v‖ ∂ρ₂
        ≤ ∫ _ : W, (a n * (setRadius W ^ 2) ^ n) * ρ₁.real Set.univ ∂ρ₂ :=
          integral_mono (hG_int n).norm (integrable_const _) (hG_bound n)
      _ = (a n * (setRadius W ^ 2) ^ n) * ρ₁.real Set.univ * ρ₂.real Set.univ := by
          rw [integral_const, smul_eq_mul, mul_comm]
  have hsum_G :
      Summable fun n : ℕ ↦ a n * ∫ v : W, (∫ u : W, ⟪(v : E), (u : E)⟫_ℝ ^ n ∂ρ₁) ∂ρ₂ := by
    refine Summable.of_norm_bounded hnorm_sum fun n ↦ ?_
    have heq : a n * ∫ v : W, (∫ u : W, ⟪(v : E), (u : E)⟫_ℝ ^ n ∂ρ₁) ∂ρ₂ = ∫ v : W, G n v ∂ρ₂ :=
      (integral_const_mul _ _).symm
    rw [heq]; exact norm_integral_le_integral_norm _
  refine ⟨hsum_G, ?_⟩
  have htsum := (integral_tsum_of_summable_integral_norm hG_int hnorm_sum).symm
  have hcongr : (fun v : W ↦ ∫ u : W, taylorKernel W a v u ∂ρ₁) = fun v : W ↦ ∑' n : ℕ, G n v :=
    funext fun v ↦ integral_taylorKernel_eq_tsum hW ha hsum ρ₁ v
  rw [hcongr, htsum]
  exact tsum_congr fun n ↦ integral_const_mul _ _

/-- **Universality of Taylor kernels**: on any compact subset `W` of a real inner-product space `E`,
if `a : ℕ → ℝ` has strictly positive coefficients (`∀ n, 0 < a n`) and
`∑' n, a n * (setRadius W ^ 2) ^ n` converges, then `taylorKernel W a` is a universal continuous
kernel on `W`. -/
theorem isUniversalContinuousKernel_taylorKernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Set E} (hW : IsCompact W) {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hsum : Summable fun n : ℕ ↦ a n * (setRadius W ^ 2) ^ n) :
    IsUniversalContinuousKernel (taylorKernel W a) := by
  have : CompactSpace W := isCompact_iff_compactSpace.mp hW
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ (ha n).le
  let K₀ : W → W → ℝ := fun u v ↦ ⟪(u : E), (v : E)⟫_ℝ
  have hK₀_psd : Matrix.PosSemidef K₀ :=
    TauCeti.posSemidef_of_inner_eq (Φ₀ := (Subtype.val : W → E)) fun _ _ ↦ rfl
  have hK₀_cont : Continuous (uncurry K₀) :=
    (continuous_subtype_val.comp continuous_fst).inner (continuous_subtype_val.comp continuous_snd)
  have hK₀_diag : ∀ u : W, RCLike.re (K₀ u u) ≤ setRadius W ^ 2 := fun u ↦ by
    rw [RCLike.re_to_real]; exact (le_abs_self _).trans (abs_inner_le_setRadius_sq hW u.2 u.2)
  obtain ⟨hcont_ps, hpsd_ps⟩ :=
    TauCeti.continuous_and_posSemidef_powerSeriesKernel ha_nn hK₀_cont hK₀_psd hK₀_diag hsum
  rw [← taylorKernel_eq_powerSeriesKernel W a] at hcont_ps hpsd_ps
  let _ : MeasurableSpace W := borel W
  have : BorelSpace W := ⟨rfl⟩
  refine ⟨hpsd_ps, hcont_ps, isUniversalKernel_of_forall_measure_integral_eq hcont_ps ?_⟩
  intro μ ν _ _ hsec f
  have hK_amb (n : ℕ) : Matrix.PosSemidef (fun x y : E ↦ ⟪x, y⟫_ℝ ^ n) :=
    (TauCeti.posSemidef_of_inner_eq (Φ₀ := (id : E → E)) fun _ _ ↦ rfl).hadamard_pow n
  have hK_amb_cont (n : ℕ) : Continuous (uncurry fun x y : E ↦ ⟪x, y⟫_ℝ ^ n) :=
    (continuous_fst.inner continuous_snd).pow n
  let E_n : ℕ → ℝ := fun n ↦
    ∫ v : W, (∫ u : W, ⟪(v : E), (u : E)⟫_ℝ ^ n ∂μ) ∂μ -
      2 * ∫ v : W, (∫ u : W, ⟪(v : E), (u : E)⟫_ℝ ^ n ∂μ) ∂ν +
      ∫ v : W, (∫ u : W, ⟪(v : E), (u : E)⟫_ℝ ^ n ∂ν) ∂ν
  have hE_eq_norm (n : ℕ) :
      E_n n = ‖∫ u : W, (hK_amb n).kolmogorovFeature (u : E) ∂μ -
        ∫ u : W, (hK_amb n).kolmogorovFeature (u : E) ∂ν‖ ^ 2 := by
    let hKW : Matrix.PosSemidef (fun u v : W ↦ ⟪(u : E), (v : E)⟫_ℝ ^ n) :=
      (hK_amb n).submatrix Subtype.val
    have hKW_cont : Continuous (uncurry fun u v : W ↦ ⟪(u : E), (v : E)⟫_ℝ ^ n) :=
      (hK_amb_cont n).comp (continuous_subtype_val.prodMap continuous_subtype_val)
    let Φ_amb : W → (hK_amb n).KolmogorovSpace := fun u ↦ (hK_amb n).kolmogorovFeature (u : E)
    have hΦ_amb_inner : ∀ u v : W, ⟪Φ_amb u, Φ_amb v⟫_ℝ = ⟪(u : E), (v : E)⟫_ℝ ^ n :=
      fun u v ↦ (hK_amb n).inner_kolmogorovFeature (u : E) (v : E)
    let T := hKW.kolmogorovIsometry Φ_amb hΦ_amb_inner
    have hT_comp : ∀ u : W, T (hKW.kolmogorovFeature u) = Φ_amb u :=
      fun u ↦ hKW.kolmogorovIsometry_apply Φ_amb hΦ_amb_inner u
    have hμ_int := hKW.integrable_kolmogorovFeature hKW_cont μ
    have hν_int := hKW.integrable_kolmogorovFeature hKW_cont ν
    have hmap_μ : T (hKW.kernelMeanEmbedding μ) = ∫ u : W, Φ_amb u ∂μ := by
      rw [hKW.kernelMeanEmbedding_def]
      simpa [hT_comp] using (T.toContinuousLinearMap.integral_comp_comm hμ_int).symm
    have hmap_ν : T (hKW.kernelMeanEmbedding ν) = ∫ u : W, Φ_amb u ∂ν := by
      rw [hKW.kernelMeanEmbedding_def]
      simpa [hT_comp] using (T.toContinuousLinearMap.integral_comp_comm hν_int).symm
    rw [← hmap_μ, ← hmap_ν, ← map_sub, T.norm_map]
    rw [hKW.norm_kernelMeanEmbedding_sub_sq hμ_int hν_int]
    dsimp [E_n]
    have hcomm : ∀ v u : W, ⟪(u : E), (v : E)⟫_ℝ ^ n = ⟪(v : E), (u : E)⟫_ℝ ^ n :=
      fun v u ↦ by rw [real_inner_comm]
    simp_rw [hcomm]
  have hE_nonneg (n : ℕ) : 0 ≤ E_n n := (hE_eq_norm n) ▸ sq_nonneg _
  obtain ⟨hs_mm, hsum_mm⟩ := double_integral_taylorKernel_eq_tsum hW ha_nn hsum μ μ
  obtain ⟨hs_mn, hsum_mn⟩ := double_integral_taylorKernel_eq_tsum hW ha_nn hsum μ ν
  obtain ⟨hs_nn, hsum_nn⟩ := double_integral_taylorKernel_eq_tsum hW ha_nn hsum ν ν
  have hsec_mm : ∫ v : W, (∫ u : W, taylorKernel W a v u ∂μ) ∂μ =
      ∫ v : W, (∫ u : W, taylorKernel W a v u ∂ν) ∂μ :=
    integral_congr_ae (ae_of_all _ fun v ↦ hsec v)
  have hsec_nn : ∫ v : W, (∫ u : W, taylorKernel W a v u ∂μ) ∂ν =
      ∫ v : W, (∫ u : W, taylorKernel W a v u ∂ν) ∂ν :=
    integral_congr_ae (ae_of_all _ fun v ↦ hsec v)
  have hswap_mn := swap_symm_double_integral hcont_ps
    (fun u v ↦ by simpa using hpsd_ps.isHermitian.apply v u) μ ν
  have hDouble0 :
      ∫ v : W, (∫ u : W, taylorKernel W a v u ∂μ) ∂μ -
        2 * ∫ v : W, (∫ u : W, taylorKernel W a v u ∂μ) ∂ν +
        ∫ v : W, (∫ u : W, taylorKernel W a v u ∂ν) ∂ν = 0 := by
    linarith [hsec_mm, hsec_nn, hswap_mn]
  have hs_En : Summable fun n : ℕ ↦ a n * E_n n :=
    ((hs_mm.sub (hs_mn.mul_left 2)).add hs_nn).congr fun n ↦ by dsimp [E_n]; ring
  have htsum_En : ∑' n : ℕ, a n * E_n n = 0 := by
    have hcomb : ∑' n : ℕ, a n * E_n n =
        (∑' n : ℕ, a n * ∫ v : W, (∫ u : W, ⟪(v : E), (u : E)⟫_ℝ ^ n ∂μ) ∂μ) -
          2 * (∑' n : ℕ, a n * ∫ v : W, (∫ u : W, ⟪(v : E), (u : E)⟫_ℝ ^ n ∂μ) ∂ν) +
          (∑' n : ℕ, a n * ∫ v : W, (∫ u : W, ⟪(v : E), (u : E)⟫_ℝ ^ n ∂ν) ∂ν) := by
      rw [← hs_mn.tsum_mul_left 2, ← hs_mm.tsum_sub (hs_mn.mul_left 2),
        ← (hs_mm.sub (hs_mn.mul_left 2)).tsum_add hs_nn]
      exact tsum_congr fun n ↦ by dsimp [E_n]; ring
    rw [hcomb, ← hsum_mm, ← hsum_mn, ← hsum_nn]; exact hDouble0
  have hEn_zero : ∀ n : ℕ, E_n n = 0 := fun n ↦ by
    have hterm0 : a n * E_n n = 0 :=
      le_antisymm
        ((hs_En.le_tsum n fun m _ ↦ mul_nonneg (ha_nn m) (hE_nonneg m)).trans_eq htsum_En)
        (mul_nonneg (ha_nn n) (hE_nonneg n))
    exact (mul_eq_zero.mp hterm0).resolve_left (ne_of_gt (ha n))
  have hmom : ∀ (n : ℕ) (x : E),
      ∫ u : W, ⟪x, (u : E)⟫_ℝ ^ n ∂μ = ∫ u : W, ⟪x, (u : E)⟫_ℝ ^ n ∂ν := fun n x ↦ by
    have hsq0 : ‖∫ u : W, (hK_amb n).kolmogorovFeature (u : E) ∂μ -
        ∫ u : W, (hK_amb n).kolmogorovFeature (u : E) ∂ν‖ ^ 2 = 0 := by
      rw [← hE_eq_norm n, hEn_zero n]
    have hmean_eq : ∫ u : W, (hK_amb n).kolmogorovFeature (u : E) ∂μ =
        ∫ u : W, (hK_amb n).kolmogorovFeature (u : E) ∂ν :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    have hcont_feat : Continuous (fun u : W ↦ (hK_amb n).kolmogorovFeature (u : E)) :=
      ((hK_amb n).continuous_kolmogorovFeature (hK_amb_cont n)).comp continuous_subtype_val
    let L := innerSL ℝ ((hK_amb n).kolmogorovFeature x)
    have hin := congrArg L hmean_eq
    rw [← L.integral_comp_comm hcont_feat.integrable_of_compactSpace,
      ← L.integral_comp_comm hcont_feat.integrable_of_compactSpace] at hin
    simpa only [L, innerSL_apply_apply, (hK_amb n).inner_kolmogorovFeature] using hin
  have hexp : ∀ x : E,
      ∫ u : W, Real.exp ⟪x, (u : E)⟫_ℝ ∂μ = ∫ u : W, Real.exp ⟪x, (u : E)⟫_ℝ ∂ν := fun x ↦ by
    let R : ℝ := ‖x‖ * max (setRadius W) 0
    have hexp_sum : Summable fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * R ^ n :=
      (Real.summable_pow_div_factorial R).congr fun _ ↦ by rw [div_eq_inv_mul]
    have hexp_int (ρ : Measure W) [IsFiniteMeasure ρ] :
        ∫ u : W, Real.exp ⟪x, (u : E)⟫_ℝ ∂ρ =
          ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * ∫ u : W, ⟪x, (u : E)⟫_ℝ ^ n ∂ρ := by
      let H : ℕ → W → ℝ := fun n u ↦ (n.factorial : ℝ)⁻¹ * ⟪x, (u : E)⟫_ℝ ^ n
      have hH_int (n : ℕ) : Integrable (H n) ρ :=
        (continuous_const.mul ((continuous_const.inner continuous_subtype_val).pow n))
          |>.integrable_of_compactSpace
      have hH_bound (n : ℕ) (u : W) : ‖H n u‖ ≤ (n.factorial : ℝ)⁻¹ * R ^ n := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), abs_pow]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ n) (by positivity)
        calc |⟪x, (u : E)⟫_ℝ|
            ≤ ‖x‖ * ‖(u : E)‖ := abs_real_inner_le_norm x (u : E)
          _ ≤ ‖x‖ * max (setRadius W) 0 := mul_le_mul_of_nonneg_left
              ((norm_le_setRadius hW u.2).trans (le_max_left _ _)) (norm_nonneg x)
      have hnorm_H : Summable fun n : ℕ ↦ ∫ u : W, ‖H n u‖ ∂ρ := by
        refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
          (fun n ↦ ?_) (hexp_sum.mul_right (ρ.real Set.univ))
        calc ∫ u : W, ‖H n u‖ ∂ρ
            ≤ ∫ _ : W, (n.factorial : ℝ)⁻¹ * R ^ n ∂ρ :=
              integral_mono (hH_int n).norm (integrable_const _) (hH_bound n)
          _ = ((n.factorial : ℝ)⁻¹ * R ^ n) * ρ.real Set.univ := by
              rw [integral_const, smul_eq_mul, mul_comm]
      have htsum := (integral_tsum_of_summable_integral_norm hH_int hnorm_H).symm
      have hpoint (u : W) : Real.exp ⟪x, (u : E)⟫_ℝ = ∑' n : ℕ, H n u := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        exact tsum_congr fun n ↦ by dsimp [H]; rw [div_eq_inv_mul]
      simp_rw [hpoint]; rw [htsum]
      exact tsum_congr fun n ↦ integral_const_mul _ _
    rw [hexp_int μ, hexp_int ν]
    exact tsum_congr fun n ↦ by rw [hmom n x]
  exact integral_eq_of_forall_exp_inner_integral_eq hexp f

/-- Specialization of `isUniversalContinuousKernel_taylorKernel` to compact subsets `W` of
`ℓ² = lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isUniversalContinuousKernel_taylorKernel_l2
    {W : Set (lp (fun _ : ℕ ↦ ℝ) 2)} (hW : IsCompact W) {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hsum : Summable fun n : ℕ ↦ a n * (setRadius W ^ 2) ^ n) :
    IsUniversalContinuousKernel (taylorKernel W a) :=
  isUniversalContinuousKernel_taylorKernel hW ha hsum

/-- Two-point compact subset `{2 e₀, 3 e₀}` of `ℓ²` witnessing that convergence of `∑_n a_n t^n`
on `[-diam(W)², diam(W)²]` does not imply convergence at inner products `⟪u, v⟫` on `W`. -/
noncomputable def taylorDiamCounterexampleSet : Set (lp (fun _ : ℕ ↦ ℝ) 2) :=
  {(2 : ℝ) • lp.single 2 0 (1 : ℝ), (3 : ℝ) • lp.single 2 0 (1 : ℝ)}

/-- Positive geometric sequence `a_n = 2⁻ⁿ` used in `not_summable_taylorKernel_of_diam_only`. -/
noncomputable def taylorDiamCounterexampleCoeff (n : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ n

/-- **Diameter-only counterexample for Taylor kernels**: `W = {2 e₀, 3 e₀} ⊂ ℓ²` is a nonempty
compact set with `diam(W) = 1 > 0` and `a_n = 2⁻ⁿ > 0` satisfies absolute summability of
`∑_n a_n t^n` on `[-diam(W)², diam(W)²] = [-1, 1]`, yet `∑_n a_n ⟪u, v⟫^n` diverges for every pair
`(u, v) ∈ W × W`. -/
theorem not_summable_taylorKernel_of_diam_only :
    (taylorDiamCounterexampleSet.Nonempty ∧ IsCompact taylorDiamCounterexampleSet) ∧
      Metric.diam taylorDiamCounterexampleSet = 1 ∧
      ((∀ n, 0 < taylorDiamCounterexampleCoeff n) ∧
        ∀ t ∈ Set.Icc (-(Metric.diam taylorDiamCounterexampleSet ^ 2))
            (Metric.diam taylorDiamCounterexampleSet ^ 2),
          Summable fun n : ℕ ↦ |taylorDiamCounterexampleCoeff n * t ^ n|) ∧
      ∀ u v : taylorDiamCounterexampleSet,
        ¬ Summable fun n : ℕ ↦
          taylorDiamCounterexampleCoeff n *
            ⟪(u : lp (fun _ : ℕ ↦ ℝ) 2), (v : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ ^ n := by
  let e₀ : lp (fun _ : ℕ ↦ ℝ) 2 := lp.single 2 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    have h := lp.norm_single (E := fun _ : ℕ ↦ ℝ) (p := 2) (by norm_num) 0 (1 : ℝ)
    simpa only [e₀, norm_one] using h
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  have hdist : dist ((2 : ℝ) • e₀) ((3 : ℝ) • e₀) = 1 := by
    rw [dist_eq_norm, show (2 : ℝ) • e₀ - (3 : ℝ) • e₀ = (-1 : ℝ) • e₀ by module,
      norm_smul, he₀_norm]
    norm_num
  have hdiam : Metric.diam taylorDiamCounterexampleSet = 1 := by
    rw [taylorDiamCounterexampleSet, Metric.diam_pair, hdist]
  refine ⟨⟨⟨(2 : ℝ) • e₀, Set.mem_insert _ _⟩,
      (Set.finite_singleton _ |>.insert _).isCompact⟩,
    hdiam, ⟨fun n ↦ by rw [taylorDiamCounterexampleCoeff]; positivity, ?_⟩, ?_⟩
  · intro t ht
    rw [hdiam, one_pow] at ht
    have htabs : |t| ≤ 1 := abs_le.mpr ht
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_)
      (summable_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num))
    rw [taylorDiamCounterexampleCoeff, abs_mul, abs_of_nonneg (by positivity), abs_pow]
    calc (2 : ℝ)⁻¹ ^ n * |t| ^ n
        ≤ (2 : ℝ)⁻¹ ^ n * 1 ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) htabs n) (by positivity)
      _ = (2 : ℝ)⁻¹ ^ n := by simp
  · intro u v hsum
    have hu_mem : (u : lp (fun _ : ℕ ↦ ℝ) 2) = (2 : ℝ) • e₀ ∨
        (u : lp (fun _ : ℕ ↦ ℝ) 2) = (3 : ℝ) • e₀ := by
      simpa [taylorDiamCounterexampleSet, e₀] using u.2
    have hv_mem : (v : lp (fun _ : ℕ ↦ ℝ) 2) = (2 : ℝ) • e₀ ∨
        (v : lp (fun _ : ℕ ↦ ℝ) 2) = (3 : ℝ) • e₀ := by
      simpa [taylorDiamCounterexampleSet, e₀] using v.2
    have hinner_ge : 4 ≤ ⟪(u : lp (fun _ : ℕ ↦ ℝ) 2), (v : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ := by
      rcases hu_mem with hu | hu <;> rcases hv_mem with hv | hv <;>
        rw [hu, hv, real_inner_smul_left, real_inner_smul_right, he₀_inner] <;> norm_num
    have hterm_ge (n : ℕ) :
        1 ≤ taylorDiamCounterexampleCoeff n *
          ⟪(u : lp (fun _ : ℕ ↦ ℝ) 2), (v : lp (fun _ : ℕ ↦ ℝ) 2)⟫_ℝ ^ n := by
      rw [taylorDiamCounterexampleCoeff, ← mul_pow]
      exact one_le_pow₀ (by linarith)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum.tendsto_atTop_zero (1 / 2) (by norm_num)
    have hlt := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_trans zero_le_one (hterm_ge N))] at hlt
    linarith [hterm_ge N]

/-! ### 4. Radial kernels and Gaussian / RBF specialization -/

/-- A Borel measure `μ` on `ℝ≥0` is a *radial measure* if it is finite, nonzero, and its support
is not equal to `{0}`. -/
def IsRadialMeasure (μ : Measure ℝ≥0) : Prop :=
  IsFiniteMeasure μ ∧ μ ≠ 0 ∧ Measure.support μ ≠ {0}

/-- Unfolding characterization of `IsRadialMeasure`. -/
theorem isRadialMeasure_def (μ : Measure ℝ≥0) :
    IsRadialMeasure μ ↔ IsFiniteMeasure μ ∧ μ ≠ 0 ∧ Measure.support μ ≠ {0} := by
  rw [IsRadialMeasure]

/-- A finite Borel measure `μ` on `ℝ≥0` is a radial measure if and only if `μ (Set.Ioi 0) ≠ 0`. -/
@[simp, grind =]
theorem isRadialMeasure_iff_measure_Ioi_ne_zero (μ : Measure ℝ≥0) [IsFiniteMeasure μ] :
    IsRadialMeasure μ ↔ μ (Set.Ioi 0) ≠ 0 := by
  have hset : ({0}ᶜ : Set ℝ≥0) = Set.Ioi 0 := by
    ext x; simp [pos_iff_ne_zero]
  rw [isRadialMeasure_def]
  refine ⟨fun ⟨_, hne0, hsupp⟩ hIoi0 ↦ ?_, fun hIoi ↦ ⟨inferInstance, ?_, ?_⟩⟩
  · have hsub0 : μ.support ⊆ {0} := by
      refine Measure.support_subset_of_isClosed isClosed_singleton ?_
      rw [mem_ae_iff, hset]; exact hIoi0
    obtain ⟨x, hx⟩ := Measure.nonempty_support hne0
    have hx0 : x = 0 := hsub0 hx
    refine hsupp (Set.Subset.antisymm hsub0 ?_)
    rw [Set.singleton_subset_iff, ← hx0]; exact hx
  · intro h0; exact hIoi (by simp [h0])
  · intro hsupp_eq
    have h0 : μ μ.supportᶜ = 0 := Measure.measure_compl_support
    rw [hsupp_eq, hset] at h0; exact hIoi h0

/-- Laplace-transform radial profile `K(t) = ∫ s : ℝ≥0, Real.exp (-(s : ℝ) * t) ∂μ`. -/
noncomputable def radialProfile (μ : Measure ℝ≥0) (t : ℝ) : ℝ :=
  ∫ s : ℝ≥0, Real.exp (-(s : ℝ) * t) ∂μ

/-- Unfolding formula for `radialProfile`. -/
theorem radialProfile_def (μ : Measure ℝ≥0) (t : ℝ) :
    radialProfile μ t = ∫ s : ℝ≥0, Real.exp (-(s : ℝ) * t) ∂μ := by
  rw [radialProfile]

/-- The radial kernel `(u, v) ↦ ∫ s : ℝ≥0, Real.exp (-(s : ℝ) * ‖u - v‖ ^ 2) ∂μ` restricted to a
subset `W` of a seminormed group `E`. -/
noncomputable def radialKernel {E : Type*} [SeminormedAddCommGroup E]
    (W : Set E) (μ : Measure ℝ≥0) (u v : W) : ℝ :=
  radialProfile μ (‖(u : E) - (v : E)‖ ^ 2)

/-- Unfolding formula for `radialKernel`. -/
theorem radialKernel_def {E : Type*} [SeminormedAddCommGroup E]
    (W : Set E) (μ : Measure ℝ≥0) (u v : W) :
    radialKernel W μ u v = radialProfile μ (‖(u : E) - (v : E)‖ ^ 2) := by
  rw [radialKernel]

/-- Simp evaluation formula for `radialKernel`. -/
@[simp, grind =]
theorem radialKernel_apply {E : Type*} [SeminormedAddCommGroup E]
    (W : Set E) (μ : Measure ℝ≥0) (u v : W) :
    radialKernel W μ u v = ∫ s : ℝ≥0, Real.exp (-(s : ℝ) * ‖(u : E) - (v : E)‖ ^ 2) ∂μ := by
  rw [radialKernel_def, radialProfile_def]

/-- Factorization of the Gaussian slice `Real.exp (-s * ‖u - v‖^2)` into radial weights and the
exponential inner-product kernel. -/
private theorem exp_neg_mul_norm_sub_sq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : ℝ) (u v : E) :
    Real.exp (-s * ‖u - v‖ ^ 2) =
      Real.exp (-s * ‖u‖ ^ 2) * Real.exp (2 * s * ⟪u, v⟫_ℝ) * Real.exp (-s * ‖v‖ ^ 2) := by
  rw [← Real.exp_add, ← Real.exp_add, norm_sub_sq_real]; congr 1; ring

/-- Every nonnegative Gaussian slice `(u, v) ↦ Real.exp (-(s : ℝ) * ‖u - v‖ ^ 2)` is positive
semidefinite on any subset `W` of a real inner-product space `E`. -/
private theorem posSemidef_exp_neg_mul_norm_sub_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (W : Set E) (s : ℝ≥0) :
    Matrix.PosSemidef (fun u v : W ↦ Real.exp (-(s : ℝ) * ‖(u : E) - (v : E)‖ ^ 2)) := by
  have hgram : Matrix.PosSemidef (fun u v : W ↦ (2 * (s : ℝ)) * ⟪(u : E), (v : E)⟫_ℝ) := by
    have h0 : 0 ≤ 2 * (s : ℝ) := by positivity
    exact (TauCeti.posSemidef_of_inner_eq (Φ₀ := (Subtype.val : W → E)) fun _ _ ↦ rfl).smul h0
  have hhad := hgram.real_exp.hadamard
    (TauCeti.posSemidef_rankOne (fun u : W ↦ Real.exp (-(s : ℝ) * ‖(u : E)‖ ^ 2)))
  have heq : Matrix.hadamard
      (fun u v : W ↦ Real.exp (2 * (s : ℝ) * ⟪(u : E), (v : E)⟫_ℝ))
      (fun u v : W ↦
        star (Real.exp (-(s : ℝ) * ‖(u : E)‖ ^ 2)) * Real.exp (-(s : ℝ) * ‖(v : E)‖ ^ 2)) =
      fun u v : W ↦ Real.exp (-(s : ℝ) * ‖(u : E) - (v : E)‖ ^ 2) := by
    ext u v
    change Real.exp (2 * (s : ℝ) * ⟪(u : E), (v : E)⟫_ℝ) *
        (star (Real.exp (-(s : ℝ) * ‖(u : E)‖ ^ 2)) * Real.exp (-(s : ℝ) * ‖(v : E)‖ ^ 2)) =
      Real.exp (-(s : ℝ) * ‖(u : E) - (v : E)‖ ^ 2)
    rw [star_trivial, exp_neg_mul_norm_sub_sq]
    ring
  exact heq ▸ hhad

/-- Every strictly positive Gaussian slice `(u, v) ↦ Real.exp (-s₀ * ‖u - v‖ ^ 2)` (`s₀ > 0`) is a
universal continuous kernel on any compact subset `W ⊆ E`. -/
private theorem isUniversalContinuousKernel_exp_neg_mul_norm_sub_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Set E} (hW : IsCompact W) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    IsUniversalContinuousKernel (fun u v : W ↦ Real.exp (-s₀ * ‖(u : E) - (v : E)‖ ^ 2)) := by
  have : CompactSpace W := isCompact_iff_compactSpace.mp hW
  have hpsd : Matrix.PosSemidef (fun u v : W ↦ Real.exp (-s₀ * ‖(u : E) - (v : E)‖ ^ 2)) :=
    posSemidef_exp_neg_mul_norm_sub_sq W ⟨s₀, hs₀.le⟩
  have hcont : Continuous (uncurry fun u v : W ↦ Real.exp (-s₀ * ‖(u : E) - (v : E)‖ ^ 2)) :=
    Real.continuous_exp.comp
      (continuous_const.mul
        (((continuous_subtype_val.comp continuous_fst).sub
          (continuous_subtype_val.comp continuous_snd)).norm.pow 2))
  refine ⟨hpsd, hcont, ?_⟩
  let a : ℕ → ℝ := fun n ↦ (n.factorial : ℝ)⁻¹ * (2 * s₀) ^ n
  have ha : ∀ n, 0 < a n := fun n ↦ by dsimp [a]; positivity
  have hsum : Summable fun n : ℕ ↦ a n * (setRadius W ^ 2) ^ n :=
    (Real.summable_pow_div_factorial (2 * s₀ * setRadius W ^ 2)).congr fun n ↦ by
      dsimp [a]; rw [div_eq_inv_mul, mul_pow]; ring
  have htaylor := isUniversalContinuousKernel_taylorKernel hW ha hsum
  have htaylor_eq : ∀ u v : W,
      taylorKernel W a u v = Real.exp (2 * s₀ * ⟪(u : E), (v : E)⟫_ℝ) := fun u v ↦ by
    rw [taylorKernel_apply, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact tsum_congr fun n ↦ by dsimp [a]; rw [div_eq_inv_mul, mul_pow]; ring
  let w : C(W, ℝ) := ⟨fun u : W ↦ Real.exp (-s₀ * ‖(u : E)‖ ^ 2),
    Real.continuous_exp.comp (continuous_const.mul (continuous_subtype_val.norm.pow 2))⟩
  let w_inv : C(W, ℝ) := ⟨fun u : W ↦ Real.exp (s₀ * ‖(u : E)‖ ^ 2),
    Real.continuous_exp.comp (continuous_const.mul (continuous_subtype_val.norm.pow 2))⟩
  have hw_mul : w * w_inv = 1 := by
    ext u
    change Real.exp (-s₀ * ‖(u : E)‖ ^ 2) * Real.exp (s₀ * ‖(u : E)‖ ^ 2) = 1
    rw [← Real.exp_add]; simp
  rw [TauCeti.isUniversalKernel_def, Metric.dense_iff]
  intro f ε hε
  have hpos_winv : 0 < ‖w‖ + 1 := by positivity
  obtain ⟨g, hg_ball, hg_mem⟩ :=
    Metric.dense_iff.mp ((TauCeti.isUniversalKernel_def _).mp htaylor.isUniversalKernel)
      (w_inv * f) (ε / (‖w‖ + 1)) (div_pos hε hpos_winv)
  let G_span : Submodule ℝ C(W, ℝ) := Submodule.span ℝ
    {h : C(W, ℝ) | ∃ u : W, ⇑h = fun v : W ↦ Real.exp (-s₀ * ‖(u : E) - (v : E)‖ ^ 2)}
  have hwg_mem : w * g ∈ G_span := by
    refine Submodule.span_induction (p := fun g' _ ↦ w * g' ∈ G_span)
      ?_ (by simp) (fun _ _ _ _ hh₁ hh₂ ↦ by rw [mul_add]; exact G_span.add_mem hh₁ hh₂)
      (fun c _ _ hh₁ ↦ by rw [mul_smul_comm]; exact G_span.smul_mem c hh₁) hg_mem
    rintro h ⟨u, hu⟩
    have heq_sec : w * h = Real.exp (s₀ * ‖(u : E)‖ ^ 2) •
        (⟨fun v : W ↦ Real.exp (-s₀ * ‖(u : E) - (v : E)‖ ^ 2),
          Real.continuous_exp.comp
            (continuous_const.mul ((continuous_const.sub continuous_subtype_val).norm.pow 2))⟩ :
          C(W, ℝ)) := by
      ext v
      change Real.exp (-s₀ * ‖(v : E)‖ ^ 2) * h v = Real.exp (s₀ * ‖(u : E)‖ ^ 2) *
        Real.exp (-s₀ * ‖(u : E) - (v : E)‖ ^ 2)
      rw [congrFun hu v, htaylor_eq u v, exp_neg_mul_norm_sub_sq]
      have hcancel : Real.exp (s₀ * ‖(u : E)‖ ^ 2) * Real.exp (-s₀ * ‖(u : E)‖ ^ 2) = 1 := by
        rw [← Real.exp_add]; simp
      calc Real.exp (-s₀ * ‖(v : E)‖ ^ 2) * Real.exp (2 * s₀ * ⟪(u : E), (v : E)⟫_ℝ)
          = (Real.exp (s₀ * ‖(u : E)‖ ^ 2) * Real.exp (-s₀ * ‖(u : E)‖ ^ 2)) *
              Real.exp (2 * s₀ * ⟪(u : E), (v : E)⟫_ℝ) * Real.exp (-s₀ * ‖(v : E)‖ ^ 2) := by
                rw [hcancel]; ring
        _ = Real.exp (s₀ * ‖(u : E)‖ ^ 2) *
              (Real.exp (-s₀ * ‖(u : E)‖ ^ 2) * Real.exp (2 * s₀ * ⟪(u : E), (v : E)⟫_ℝ) *
                Real.exp (-s₀ * ‖(v : E)‖ ^ 2)) := by ring
    rw [heq_sec]
    exact G_span.smul_mem _ (Submodule.subset_span ⟨u, rfl⟩)
  refine ⟨w * g, ?_, hwg_mem⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  have hwf : f = w * (w_inv * f) := by rw [← mul_assoc, hw_mul, one_mul]
  calc ‖f - w * g‖
      = ‖w * (w_inv * f - g)‖ := by rw [mul_sub, ← hwf]
    _ ≤ ‖w‖ * ‖w_inv * f - g‖ := norm_mul_le w (w_inv * f - g)
    _ ≤ (‖w‖ + 1) * ‖w_inv * f - g‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (‖w‖ + 1) * (ε / (‖w‖ + 1)) := by
        rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hg_ball
        exact mul_lt_mul_of_pos_left hg_ball hpos_winv
    _ = ε := mul_div_cancel₀ ε (ne_of_gt hpos_winv)

private theorem integrable_finset_sum_aux {α ι : Type*} [MeasurableSpace α]
    (t : Finset ι) {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ t, Integrable (f i) μ) :
    Integrable (fun s ↦ ∑ i ∈ t, f i s) μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have ht_int : ∀ i ∈ t, Integrable (f i) μ := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have heq : (fun s ↦ ∑ i ∈ insert a t, f i s) = fun s ↦ f a s + ∑ i ∈ t, f i s := by
      ext s; exact Finset.sum_insert hat
    rw [heq]
    exact ha_int.add (ih ht_int)

private theorem sum_integral_eq_integral_sum {α ι : Type*} [MeasurableSpace α]
    (t : Finset ι) {μ : Measure α} {f : ι → α → ℝ} (hf : ∀ i ∈ t, Integrable (f i) μ) :
    (∑ i ∈ t, ∫ s, f i s ∂μ) = ∫ s, (∑ i ∈ t, f i s) ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a t)
    have ht_int : ∀ i ∈ t, Integrable (f i) μ :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun s ↦ ∑ i ∈ t, f i s) μ :=
      integrable_finset_sum_aux t ht_int
    simp_rw [Finset.sum_insert hat]
    rw [ih ht_int, ← integral_add ha_int hsum_int]

/-- **Universality of radial kernels**: for any compact subset `W` of a real inner-product space `E`
and any radial measure `μ` on `ℝ≥0` (`IsRadialMeasure μ`), `radialKernel W μ` is a universal
continuous kernel on `W`. -/
theorem isUniversalContinuousKernel_radialKernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Set E} (hW : IsCompact W) {μ : Measure ℝ≥0} (hμ : IsRadialMeasure μ) :
    IsUniversalContinuousKernel (radialKernel W μ) := by
  have : CompactSpace W := isCompact_iff_compactSpace.mp hW
  have : IsFiniteMeasure μ := hμ.1
  have hμ_pos : μ (Set.Ioi 0) ≠ 0 := (isRadialMeasure_iff_measure_Ioi_ne_zero μ).mp hμ
  let G : ℝ≥0 → W → W → ℝ := fun s u v ↦ Real.exp (-(s : ℝ) * ‖(u : E) - (v : E)‖ ^ 2)
  have hG_bound (s : ℝ≥0) (u v : W) : ‖G s u v‖ ≤ 1 := by
    change ‖Real.exp (-(s : ℝ) * ‖(u : E) - (v : E)‖ ^ 2)‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    nlinarith [s.coe_nonneg, sq_nonneg ‖(u : E) - (v : E)‖]
  have hG_int_s (u v : W) : Integrable (fun s : ℝ≥0 ↦ G s u v) μ :=
    Integrable.of_bound
      ((Real.continuous_exp.comp ((continuous_subtype_val.neg).mul continuous_const))
        |>.aestronglyMeasurable)
      1 (ae_of_all _ fun s ↦ hG_bound s u v)
  have hrad_cont : Continuous (uncurry (radialKernel W μ)) := by
    have heq : uncurry (radialKernel W μ) = fun p : W × W ↦ ∫ s : ℝ≥0, G s p.1 p.2 ∂μ := by
      ext ⟨u, v⟩; exact radialKernel_apply W μ u v
    rw [heq]
    refine continuous_of_dominated
      (fun ⟨u, v⟩ ↦ (hG_int_s u v).aestronglyMeasurable)
      (fun ⟨u, v⟩ ↦ ae_of_all _ fun s ↦ hG_bound s u v)
      (integrable_const (1 : ℝ))
      (ae_of_all _ fun _ ↦ Real.continuous_exp.comp
        (continuous_const.mul
          (((continuous_subtype_val.comp continuous_fst).sub
            (continuous_subtype_val.comp continuous_snd)).norm.pow 2)))
  have hrad_psd : Matrix.PosSemidef (radialKernel W μ) := by
    rw [posSemidef_iff_symm_and_sum_nonneg]
    refine ⟨fun u v ↦ by simp only [radialKernel_apply, norm_sub_rev], fun n hn x c ↦ ?_⟩
    have hint (i j : Fin n) : Integrable (fun s : ℝ≥0 ↦ c i * G s (x i) (x j) * c j) μ := by
      have hmul : (fun s : ℝ≥0 ↦ c i * G s (x i) (x j) * c j) =
          fun s : ℝ≥0 ↦ (c i * c j) * G s (x i) (x j) := by ext s; ring
      exact hmul ▸ (hG_int_s (x i) (x j)).const_mul (c i * c j)
    have hsum_int :
        (∑ i, ∑ j, c i * radialKernel W μ (x i) (x j) * c j) =
          ∫ s : ℝ≥0, (∑ i, ∑ j, c i * G s (x i) (x j) * c j) ∂μ := by
      have hterm (i j : Fin n) :
          c i * radialKernel W μ (x i) (x j) * c j =
            ∫ s : ℝ≥0, c i * G s (x i) (x j) * c j ∂μ := by
        rw [radialKernel_apply]
        calc c i * (∫ s : ℝ≥0, G s (x i) (x j) ∂μ) * c j
            = (c i * c j) * ∫ s : ℝ≥0, G s (x i) (x j) ∂μ := by ring
          _ = ∫ s : ℝ≥0, (c i * c j) * G s (x i) (x j) ∂μ := (integral_const_mul _ _).symm
          _ = ∫ s : ℝ≥0, c i * G s (x i) (x j) * c j ∂μ :=
              integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
      simp_rw [hterm]
      have hinner (i : Fin n) :
          (∑ j, ∫ s : ℝ≥0, c i * G s (x i) (x j) * c j ∂μ) =
            ∫ s : ℝ≥0, (∑ j, c i * G s (x i) (x j) * c j) ∂μ :=
        sum_integral_eq_integral_sum Finset.univ fun j _ ↦ hint i j
      simp_rw [hinner]
      exact sum_integral_eq_integral_sum Finset.univ fun i _ ↦
        integrable_finset_sum_aux _ fun j _ ↦ hint i j
    rw [hsum_int]
    exact integral_nonneg fun s ↦
      (posSemidef_iff_symm_and_sum_nonneg.mp (posSemidef_exp_neg_mul_norm_sub_sq W s)).2 n hn x c
  let _ : MeasurableSpace W := borel W
  have : BorelSpace W := ⟨rfl⟩
  refine ⟨hrad_psd, hrad_cont, isUniversalKernel_of_forall_measure_integral_eq hrad_cont ?_⟩
  intro ν₁ ν₂ _ _ hsec f
  have hcont3 : Continuous (fun p : ℝ≥0 × W × W ↦ G p.1 p.2.1 p.2.2) :=
    Real.continuous_exp.comp
      (((continuous_subtype_val.comp continuous_fst).neg).mul
        (((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).sub
          (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))).norm.pow 2))
  have hint_u_of (ρ : Measure W) [IsFiniteMeasure ρ] (s : ℝ≥0) (v : W) :
      Integrable (fun u : W ↦ G s v u) ρ :=
    (hcont3.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      |>.integrable_of_compactSpace
  have hnorm_int_u (ρ : Measure W) [IsFiniteMeasure ρ] (s : ℝ≥0) (v : W) :
      ‖∫ u : W, G s v u ∂ρ‖ ≤ ρ.real Set.univ :=
    calc ‖∫ u : W, G s v u ∂ρ‖
        ≤ ∫ u : W, ‖G s v u‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : W, (1 : ℝ) ∂ρ :=
          integral_mono (hint_u_of ρ s v).norm (integrable_const _) fun u ↦ hG_bound s v u
      _ = ρ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_one]
  have hcont_vs (ρ : Measure W) [IsFiniteMeasure ρ] :
      Continuous (uncurry fun v : W ↦ fun s : ℝ≥0 ↦ ∫ u : W, G s v u ∂ρ) :=
    continuous_of_dominated
      (fun ⟨v, s⟩ ↦ (hint_u_of ρ s v).aestronglyMeasurable)
      (fun ⟨v, s⟩ ↦ ae_of_all _ fun u ↦ hG_bound s v u)
      (integrable_const (1 : ℝ))
      (ae_of_all _ fun _ ↦
        hcont3.comp (continuous_snd.prodMk (continuous_fst.prodMk continuous_const)))
  have hFubini (ρ₁ ρ₂ : Measure W) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] :
      ∫ v : W, (∫ u : W, radialKernel W μ v u ∂ρ₁) ∂ρ₂ =
        ∫ s : ℝ≥0, (∫ v : W, (∫ u : W, G s v u ∂ρ₁) ∂ρ₂) ∂μ := by
    have hswap1 (v : W) :
        ∫ u : W, radialKernel W μ v u ∂ρ₁ = ∫ s : ℝ≥0, (∫ u : W, G s v u ∂ρ₁) ∂μ := by
      simp_rw [radialKernel_apply]
      refine integral_integral_swap (Integrable.of_bound ?_ 1 (ae_of_all _ fun ⟨u, s⟩ ↦
        hG_bound s v u))
      exact (hcont3.comp (continuous_snd.prodMk (continuous_const.prodMk continuous_fst)))
        |>.aestronglyMeasurable
    simp_rw [hswap1]
    exact integral_integral_swap (Integrable.of_bound (hcont_vs ρ₁).aestronglyMeasurable
      (ρ₁.real Set.univ) (ae_of_all _ fun ⟨v, s⟩ ↦ hnorm_int_u ρ₁ s v))
  let E_rad : ℝ≥0 → ℝ := fun s ↦
    ∫ v : W, (∫ u : W, G s v u ∂ν₁) ∂ν₁ -
      2 * ∫ v : W, (∫ u : W, G s v u ∂ν₁) ∂ν₂ +
      ∫ v : W, (∫ u : W, G s v u ∂ν₂) ∂ν₂
  have hE_rad_nonneg (s : ℝ≥0) : 0 ≤ E_rad s := by
    let hGs := posSemidef_exp_neg_mul_norm_sub_sq W s
    have hGs_cont : Continuous (uncurry (G s)) :=
      hcont3.comp (continuous_const.prodMk continuous_id)
    have hnorm := hGs.norm_kernelMeanEmbedding_sub_sq
      (hGs.integrable_kolmogorovFeature hGs_cont ν₁)
      (hGs.integrable_kolmogorovFeature hGs_cont ν₂)
    have hE_eq : E_rad s = ‖hGs.kernelMeanEmbedding ν₁ - hGs.kernelMeanEmbedding ν₂‖ ^ 2 := by
      rw [hnorm]; dsimp [E_rad]
      have hcomm (v u : W) : Real.exp (-(s : ℝ) * ‖(u : E) - (v : E)‖ ^ 2) = G s v u := by
        dsimp [G]; rw [norm_sub_rev]
      simp_rw [hcomm]
    exact hE_eq ▸ sq_nonneg _
  have hInt_slice (ρ₁ ρ₂ : Measure W) [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] :
      Integrable (fun s : ℝ≥0 ↦ ∫ v : W, (∫ u : W, G s v u ∂ρ₁) ∂ρ₂) μ := by
    have hcont_s : Continuous (fun s : ℝ≥0 ↦ ∫ v : W, (∫ u : W, G s v u ∂ρ₁) ∂ρ₂) :=
      continuous_of_dominated
        (fun s ↦ ((hcont_vs ρ₁).comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
        (fun s ↦ ae_of_all _ fun v ↦ hnorm_int_u ρ₁ s v)
        (integrable_const (ρ₁.real Set.univ))
        (ae_of_all _ fun _ ↦ (hcont_vs ρ₁).comp (continuous_const.prodMk continuous_id))
    refine Integrable.of_bound hcont_s.aestronglyMeasurable
      (ρ₁.real Set.univ * ρ₂.real Set.univ) (ae_of_all _ fun s ↦ ?_)
    have hint_v : Integrable (fun v : W ↦ ∫ u : W, G s v u ∂ρ₁) ρ₂ :=
      ((hcont_vs ρ₁).comp (continuous_id.prodMk continuous_const)).integrable_of_compactSpace
    calc ‖∫ v : W, (∫ u : W, G s v u ∂ρ₁) ∂ρ₂‖
        ≤ ∫ v : W, ‖∫ u : W, G s v u ∂ρ₁‖ ∂ρ₂ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : W, ρ₁.real Set.univ ∂ρ₂ :=
          integral_mono hint_v.norm (integrable_const _) fun v ↦ hnorm_int_u ρ₁ s v
      _ = ρ₁.real Set.univ * ρ₂.real Set.univ := by rw [integral_const, smul_eq_mul, mul_comm]
  have hE_rad_int : Integrable E_rad μ :=
    ((hInt_slice ν₁ ν₁).sub ((hInt_slice ν₁ ν₂).const_mul 2)).add (hInt_slice ν₂ ν₂)
  have hsec_row (ρ : Measure W) [IsFiniteMeasure ρ] :
      ∫ v : W, (∫ u : W, radialKernel W μ v u ∂ν₁) ∂ρ =
        ∫ v : W, (∫ u : W, radialKernel W μ v u ∂ν₂) ∂ρ :=
    integral_congr_ae (ae_of_all _ fun v ↦ hsec v)
  have hswap_rad := swap_symm_double_integral hrad_cont
    (fun u v ↦ by simp only [radialKernel_apply, norm_sub_rev]) ν₁ ν₂
  have hInt_E0 : ∫ s : ℝ≥0, E_rad s ∂μ = 0 := by
    have h1 := integral_add ((hInt_slice ν₁ ν₁).sub ((hInt_slice ν₁ ν₂).const_mul 2))
      (hInt_slice ν₂ ν₂)
    have h2 := integral_sub (hInt_slice ν₁ ν₁) ((hInt_slice ν₁ ν₂).const_mul 2)
    have h3 := integral_const_mul (2 : ℝ)
      (fun s : ℝ≥0 ↦ ∫ v : W, (∫ u : W, G s v u ∂ν₁) ∂ν₂) (μ := μ)
    have hlin : ∫ s : ℝ≥0, E_rad s ∂μ =
        (∫ s : ℝ≥0, (∫ v : W, (∫ u : W, G s v u ∂ν₁) ∂ν₁) ∂μ) -
          2 * (∫ s : ℝ≥0, (∫ v : W, (∫ u : W, G s v u ∂ν₁) ∂ν₂) ∂μ) +
          (∫ s : ℝ≥0, (∫ v : W, (∫ u : W, G s v u ∂ν₂) ∂ν₂) ∂μ) := by
      dsimp [E_rad] at h1 h2 ⊢; linarith [h1, h2, h3]
    rw [hlin, ← hFubini ν₁ ν₁, ← hFubini ν₁ ν₂, ← hFubini ν₂ ν₂]
    linarith [hsec_row ν₁, hsec_row ν₂, hswap_rad]
  have hae_zero : E_rad =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hE_rad_nonneg hE_rad_int).mp hInt_E0
  obtain ⟨s₀, hs₀, hEs₀⟩ : ∃ s₀ : ℝ≥0, 0 < s₀ ∧ E_rad s₀ = 0 := by
    by_contra hnone; push Not at hnone
    exact hμ_pos (measure_mono_null (fun s hs ↦ hnone s hs) (ae_iff.mp hae_zero))
  have huniv_s₀ := isUniversalContinuousKernel_exp_neg_mul_norm_sub_sq hW (NNReal.coe_pos.mpr hs₀)
  have hGs₀_psd := huniv_s₀.posSemidef
  have hGs₀_cont := huniv_s₀.continuous
  have hnorm_sq0 :
      ‖hGs₀_psd.kernelMeanEmbedding ν₁ - hGs₀_psd.kernelMeanEmbedding ν₂‖ ^ 2 = 0 := by
    rw [hGs₀_psd.norm_kernelMeanEmbedding_sub_sq
      (hGs₀_psd.integrable_kolmogorovFeature hGs₀_cont ν₁)
      (hGs₀_psd.integrable_kolmogorovFeature hGs₀_cont ν₂)]
    have hcomm (v u : W) : Real.exp (-(s₀ : ℝ) * ‖(u : E) - (v : E)‖ ^ 2) = G s₀ v u := by
      dsimp [G]; rw [norm_sub_rev]
    simp_rw [hcomm]; exact hEs₀
  rw [(hGs₀_psd.kernelMeanEmbedding_inj hGs₀_cont huniv_s₀.isUniversalKernel).mp
    (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq0)))]

/-- Specialization of `isUniversalContinuousKernel_radialKernel` to compact subsets `W` of
`ℓ² = lp (fun _ : ℕ ↦ ℝ) 2`. -/
theorem isUniversalContinuousKernel_radialKernel_l2
    {W : Set (lp (fun _ : ℕ ↦ ℝ) 2)} (hW : IsCompact W)
    {μ : Measure ℝ≥0} (hμ : IsRadialMeasure μ) :
    IsUniversalContinuousKernel (radialKernel W μ) :=
  isUniversalContinuousKernel_radialKernel hW hμ

/-- Dirac radial measure `δ_{1 / (2 σ²)}` on `ℝ≥0` generating the Gaussian (RBF) kernel of
bandwidth `σ`. -/
noncomputable def gaussianMeasure (σ : ℝ) : Measure ℝ≥0 :=
  Measure.dirac (⟨1 / (2 * σ ^ 2), by positivity⟩ : ℝ≥0)

/-- Unfolding formula for `gaussianMeasure`. -/
theorem gaussianMeasure_def (σ : ℝ) :
    gaussianMeasure σ = Measure.dirac (⟨1 / (2 * σ ^ 2), by positivity⟩ : ℝ≥0) := by
  rw [gaussianMeasure]; rfl

/-- For every `σ ≠ 0`, `gaussianMeasure σ` is a valid radial measure on `ℝ≥0`. -/
theorem isRadialMeasure_gaussianMeasure {σ : ℝ} (hσ : σ ≠ 0) :
    IsRadialMeasure (gaussianMeasure σ) := by
  let s₀ : ℝ≥0 := ⟨1 / (2 * σ ^ 2), by positivity⟩
  change IsRadialMeasure (Measure.dirac s₀)
  rw [isRadialMeasure_iff_measure_Ioi_ne_zero, Measure.dirac_apply' s₀ isOpen_Ioi.measurableSet]
  have hs₀ : (0 : ℝ≥0) < s₀ := by exact_mod_cast (by positivity : (0 : ℝ) < 1 / (2 * σ ^ 2))
  simp [Set.mem_Ioi.mpr hs₀]

/-- The Gaussian (or RBF) kernel `(u, v) ↦ Real.exp (- ‖u - v‖ ^ 2 / (2 * σ ^ 2))` on a subset `W`
of a seminormed group `E`. -/
noncomputable def gaussianKernel {E : Type*} [SeminormedAddCommGroup E]
    (W : Set E) (σ : ℝ) (u v : W) : ℝ :=
  Real.exp (-‖(u : E) - (v : E)‖ ^ 2 / (2 * σ ^ 2))

/-- Unfolding formula for `gaussianKernel`. -/
@[simp, grind =]
theorem gaussianKernel_apply {E : Type*} [SeminormedAddCommGroup E]
    (W : Set E) (σ : ℝ) (u v : W) :
    gaussianKernel W σ u v = Real.exp (-‖(u : E) - (v : E)‖ ^ 2 / (2 * σ ^ 2)) := by
  rw [gaussianKernel]

/-- The radial kernel associated with `gaussianMeasure σ` equals `gaussianKernel W σ`. -/
theorem radialKernel_gaussianMeasure {E : Type*} [SeminormedAddCommGroup E]
    (W : Set E) (σ : ℝ) (u v : W) :
    radialKernel W (gaussianMeasure σ) u v = gaussianKernel W σ u v := by
  let s₀ : ℝ≥0 := ⟨1 / (2 * σ ^ 2), by positivity⟩
  rw [radialKernel_apply]
  change (∫ s : ℝ≥0, Real.exp (-(s : ℝ) * ‖(u : E) - (v : E)‖ ^ 2) ∂Measure.dirac s₀) =
    gaussianKernel W σ u v
  rw [integral_dirac, gaussianKernel_apply]
  congr 1
  change -(1 / (2 * σ ^ 2)) * ‖(u : E) - (v : E)‖ ^ 2 = -‖(u : E) - (v : E)‖ ^ 2 / (2 * σ ^ 2)
  ring

/-- **Universality of the Gaussian (RBF) kernel**: for any compact subset `W` of a real
inner-product space `E` and any `σ ≠ 0`, `gaussianKernel W σ` is a universal continuous kernel on
`W`. -/
theorem isUniversalContinuousKernel_gaussianKernel
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {W : Set E} (hW : IsCompact W) {σ : ℝ} (hσ : σ ≠ 0) :
    IsUniversalContinuousKernel (gaussianKernel W σ) := by
  have heq : gaussianKernel W σ = radialKernel W (gaussianMeasure σ) :=
    funext fun u ↦ funext fun v ↦ (radialKernel_gaussianMeasure W σ u v).symm
  rw [heq]
  exact isUniversalContinuousKernel_radialKernel hW (isRadialMeasure_gaussianMeasure hσ)

end Papers.arxiv_2506_03661

end

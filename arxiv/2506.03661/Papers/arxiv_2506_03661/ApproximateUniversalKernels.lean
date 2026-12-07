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

public import Papers.arxiv_2506_03661.FeatureRegularity
public import Papers.arxiv_2506_03661.MetricEmbeddings

import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Explicit Approximate-Universal Kernels on Compact Metric Spaces

This module formalizes under standard Lean axioms the discretized and truncated approximate
universal continuous kernels on compact metric spaces, their tractable closed-form evaluations for
Taylor, radial, and Gaussian (RBF) kernels, minimum-norm `ε`-approximants in reproducing kernel
Hilbert spaces and shared feature spaces, quantitative approximate universality bounds, and a
concrete intended-domain instantiation on `[0, 1]`.

## Main declarations

* `Papers.arxiv_2506_03661.discretizedKernel`,
  `Papers.arxiv_2506_03661.discretizedKernel_taylorKernel_eq`,
  `Papers.arxiv_2506_03661.discretizedKernel_radialKernel_eq`,
  `Papers.arxiv_2506_03661.discretizedKernel_gaussianKernel_eq`: finite-cover discretized kernel
  $\hat k(x, x') = k_W(B(\hat\varphi(x)), B(\hat\varphi(x')))$ and its tractable evaluations
  (Corollary 11).
* `Papers.arxiv_2506_03661.norm_rkhsToContinuousMap_discretized_sub_le_taylor`,
  `Papers.arxiv_2506_03661.norm_rkhsToContinuousMap_discretized_sub_le_radial`: uniform supremum
  perturbation bounds between the exact and discretized feature-to-function operators
  (Proposition 14).
* `Papers.arxiv_2506_03661.existsUnique_minNormApprox`,
  `Papers.arxiv_2506_03661.minNormApprox`,
  `Papers.arxiv_2506_03661.existsUnique_minNormFeatureApprox`,
  `Papers.arxiv_2506_03661.minNormFeatureApprox`,
  `Papers.arxiv_2506_03661.norm_minNormFeatureApprox_eq_norm_minNormApprox`: existence,
  uniqueness, and norm identity for minimum-norm `ε`-approximants $h[\varepsilon, f]$ and
  $h_W[\varepsilon, f]$.
* `Papers.arxiv_2506_03661.approx_univ_discretizedKernel_taylor`,
  `Papers.arxiv_2506_03661.isTolApproxUniversalContinuousKernel_discretizedKernel_taylor`,
  `Papers.arxiv_2506_03661.approx_univ_discretizedKernel_radial`,
  `Papers.arxiv_2506_03661.isTolApproxUniversalContinuousKernel_discretizedKernel_radial`:
  approximate universality of the discretized kernel $\hat k$ (Theorem 15).
* `Papers.arxiv_2506_03661.truncatedKernel`,
  `Papers.arxiv_2506_03661.truncatedKernel_taylorKernel_eq`,
  `Papers.arxiv_2506_03661.truncatedKernel_radialKernel_eq`,
  `Papers.arxiv_2506_03661.truncatedKernel_gaussianKernel_eq`,
  `Papers.arxiv_2506_03661.approx_univ_truncatedKernel_taylor`,
  `Papers.arxiv_2506_03661.isTolApproxUniversalContinuousKernel_truncatedKernel_taylor`,
  `Papers.arxiv_2506_03661.approx_univ_truncatedKernel_radial`,
  `Papers.arxiv_2506_03661.isTolApproxUniversalContinuousKernel_truncatedKernel_radial`:
  truncated kernel $k_t(x, y) = k_W(B_t(\varphi_t(x)), B_t(\varphi_t(y)))$, closed forms, and
  approximate universality bounds (Theorem 17).
* `Papers.arxiv_2506_03661.unitIntervalGaussianApproxUnivWitness`: intended-domain non-vacuity
  instantiation on `[0, 1]` with `J = 2`, `η = 1 / 2`, `q = 5 / 4`, `N = 2`, and `σ = 1`.

## Source correspondence

* `sections/approx_univ_kernels.tex`, Section 3.2 (`eqn:def_hat_k`, `cor:tractable_hat_k`,
  `eqn:tractable_hat_k_Taylor`, `eqn:tractable_hat_k_radial`, lines 224–316):
  `discretizedKernel`, `discretizedKernel_taylorKernel_eq`, `discretizedKernel_radialKernel_eq`,
  `discretizedKernel_gaussianKernel_eq`.
* `sections/approx_univ_kernels.tex`, Section 3.3 (`prop:approx_H_H_hat`, `eqn:approx_H_H_hat`,
  `thm:approx_univ_kernel`, `eqn:h_eps_f`, `eqn:approx_univ_kernel`, lines 412–525):
  `norm_rkhsToContinuousMap_discretized_sub_le_taylor`,
  `norm_rkhsToContinuousMap_discretized_sub_le_radial`, `existsUnique_minNormApprox`,
  `minNormApprox`, `existsUnique_minNormFeatureApprox`, `minNormFeatureApprox`,
  `norm_minNormFeatureApprox_eq_norm_minNormApprox`, `approx_univ_discretizedKernel_taylor`,
  `isTolApproxUniversalContinuousKernel_discretizedKernel_taylor`,
  `approx_univ_discretizedKernel_radial`,
  `isTolApproxUniversalContinuousKernel_discretizedKernel_radial`.
* `sections/approx_univ_kernels.tex`, Section 3.4 (`thm:approx_univ_kernel_truncation`,
  `eqn:approx_univ_kernel_truncation`, lines 546–664):
  `truncatedKernel`, `truncatedKernel_taylorKernel_eq`, `truncatedKernel_radialKernel_eq`,
  `truncatedKernel_gaussianKernel_eq`, `norm_rkhsToContinuousMap_truncated_sub_le_taylor`,
  `norm_rkhsToContinuousMap_truncated_sub_le_radial`, `approx_univ_truncatedKernel_taylor`,
  `isTolApproxUniversalContinuousKernel_truncatedKernel_taylor`,
  `approx_univ_truncatedKernel_radial`,
  `isTolApproxUniversalContinuousKernel_truncatedKernel_radial`.

## Formalization Notes

* In Proposition 14 and Theorems 15 and 17, the Taylor-kernel bounds assume the sharp `C¹` boundary
  derivative summability condition `Summable fun n : ℕ ↦ (n : ℝ) * a n * (4 * diam(X)²) ^ (n - 1)`
  (necessary for `taylorDerivBound a (diam(X))` to be finite), and the radial-kernel bounds assume
  finite first moment `Integrable (fun s : ℝ≥0 ↦ (s : ℝ)) μ` (necessary for
  `radialDerivBound μ (diam(X)) = ∫ s dμ(s) < ∞`). See `FeatureRegularity.lean` and `README.md`.
-/

public section

open MeasureTheory Set Filter Function
open scoped InnerProductSpace Topology NNReal ENNReal

namespace Papers.arxiv_2506_03661

/-! ### Private Auxiliary Lemmas -/

private theorem isUniversalContinuousKernel_pullback_ell2Embed
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {xSeq : ℕ → X} (hb : IsMetricBasis xSeq) {q : ℝ} (hq : 1 < q)
    {W : Set (lp (fun _ : ℕ ↦ ℝ) 2)} (hW : IsCompact W)
    (hsub : Set.range (ell2Embed xSeq hq) ⊆ W)
    {kW : W → W → ℝ} (hkW : IsUniversalContinuousKernel kW) :
    IsUniversalContinuousKernel (fun x x' : X ↦
      kW ⟨ell2Embed xSeq hq x, hsub ⟨x, rfl⟩⟩ ⟨ell2Embed xSeq hq x', hsub ⟨x', rfl⟩⟩) := by
  have : CompactSpace W := isCompact_iff_compactSpace.mp hW
  let φW : X → W := fun x ↦ ⟨ell2Embed xSeq hq x, hsub ⟨x, rfl⟩⟩
  have hφW_cont : Continuous φW := (continuous_ell2Embed xSeq hq).subtype_mk _
  have hφW_inj : Function.Injective φW := fun x y hxy ↦
    injective_ell2Embed hb hq (congrArg Subtype.val hxy)
  let V : Set W := Set.range φW
  have hV_comp : IsCompact V := isCompact_range hφW_cont
  have : CompactSpace V := isCompact_iff_compactSpace.mp hV_comp
  have hkV : IsUniversalContinuousKernel (fun u v : V ↦ kW u v) := hkW.restrict hV_comp
  let φ : X ≃ₜ V := (hφW_cont.isClosedEmbedding hφW_inj).isEmbedding.toHomeomorph
  have heq : (fun x x' : X ↦ (fun u v : V ↦ kW u v) (φ x) (φ x')) =
      fun x x' : X ↦
        kW ⟨ell2Embed xSeq hq x, hsub ⟨x, rfl⟩⟩ ⟨ell2Embed xSeq hq x', hsub ⟨x', rfl⟩⟩ := by
    ext x x'; rfl
  rw [← heq]
  exact isUniversalContinuousKernel_comp_homeomorph φ hkV

private theorem existsUnique_minNorm_of_isClosed_convex
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K) :
    ∃! v : H, v ∈ K ∧ ∀ w ∈ K, ‖v‖ ≤ ‖w‖ := by
  obtain ⟨v, hvK, hv_inf⟩ := exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv 0
  simp only [zero_sub, norm_neg] at hv_inf
  have hbdd : BddBelow (Set.range fun w : K ↦ ‖(w : H)‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  have hv_min : ∀ w ∈ K, ‖v‖ ≤ ‖w‖ := fun w hw ↦ hv_inf ▸ ciInf_le hbdd ⟨w, hw⟩
  refine ⟨v, ⟨hvK, hv_min⟩, fun v' ⟨hv'K, hv'_min⟩ ↦ ?_⟩
  have hnorm_eq : ‖v'‖ = ‖v‖ := le_antisymm (hv'_min v hvK) (hv_min v' hv'K)
  have hmid_mem : (2⁻¹ : ℝ) • v' + (2⁻¹ : ℝ) • v ∈ K :=
    hconv hv'K hvK (by norm_num) (by norm_num) (by norm_num)
  have hmid_norm : ‖v‖ ≤ ‖(2⁻¹ : ℝ) • v' + (2⁻¹ : ℝ) • v‖ := hv_min _ hmid_mem
  rw [← smul_add, norm_smul, Real.norm_of_nonneg (by norm_num)] at hmid_norm
  have hpara := parallelogram_law_with_norm_mul (𝕜 := ℝ) v' v
  have hsum_ge : 2 * ‖v‖ ≤ ‖v' + v‖ := by linarith
  have hsum_sq : 4 * (‖v‖ * ‖v‖) ≤ ‖v' + v‖ * ‖v' + v‖ := by nlinarith [norm_nonneg v]
  have hdiff_sq : ‖v' - v‖ * ‖v' - v‖ ≤ 0 := by nlinarith [norm_nonneg v]
  have hdiff_zero : ‖v' - v‖ = 0 := by nlinarith [norm_nonneg (v' - v)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hdiff_zero)

private theorem rpow_half_mul_sqrt_diam_eq (D q : ℝ) (N : ℕ) (hD : 0 ≤ D) (hq : 1 < q) (C : ℝ)
    (hC : 0 ≤ C) :
    Real.sqrt (2 * D * C) * (D / q ^ N) ^ ((1 : ℝ) / 2) =
      q ^ (-(N : ℝ) / 2) * D * Real.sqrt (2 * C) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  rw [← Real.sqrt_eq_rpow (D / q ^ N), ← Real.sqrt_mul (by positivity)]
  have hrew : (2 * D * C) * (D / q ^ N) = (D ^ 2 / q ^ N) * (2 * C) := by ring
  rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg D), Real.sqrt_sq hD,
    Real.sqrt_eq_rpow (q ^ N), ← Real.rpow_natCast q N, ← Real.rpow_mul hq0.le]
  have hexp : (N : ℝ) * (1 / 2 : ℝ) = -(-(N : ℝ) / 2) := by ring
  rw [hexp, Real.rpow_neg hq0.le, div_inv_eq_mul]
  ring

private noncomputable def exactDiscretizedMap {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) (y : Fin J → X) (xSeq : ℕ → X) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    (x : X) : discretizedJointSet hJ y xSeq hq1 β hβ :=
  ⟨ell2Embed xSeq hq1 x, ell2Embed_mem_discretizedJointSet hJ y xSeq hq1 β hβ x⟩

private noncomputable def approxDiscretizedMap {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) (y : Fin J → X) (xSeq : ℕ → X) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    (x : X) : discretizedJointSet hJ y xSeq hq1 β hβ :=
  ⟨embedRJToEll2 hJ hq1 β hβ (hatPhi y x),
    embedRJToEll2_hatPhi_mem_discretizedJointSet hJ y xSeq hq1 β hβ x⟩

private noncomputable def exactTruncatedMap {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q) (x : X) :
    truncatedJointSet xSeq N hq :=
  ⟨ell2Embed xSeq hq x, ell2Embed_mem_truncatedJointSet xSeq N hq x⟩

private noncomputable def approxTruncatedMap {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q) (x : X) :
    truncatedJointSet xSeq N hq :=
  ⟨padIsometry N (phiTrunc xSeq N q x),
    padIsometry_phiTrunc_mem_truncatedJointSet xSeq N hq x⟩

private theorem convex_norm_sub_le {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗ[ℝ] F) (f : F) (ε : ℝ) :
    Convex ℝ {h : E | ‖f - L h‖ ≤ ε} := by
  intro h₁ hh₁ h₂ hh₂ a b ha hb hab
  change ‖f - L (a • h₁ + b • h₂)‖ ≤ ε
  have hlin : f - L (a • h₁ + b • h₂) = a • (f - L h₁) + b • (f - L h₂) := by
    rw [map_add, map_smul, map_smul]
    calc f - (a • L h₁ + b • L h₂)
        = (a + b) • f - (a • L h₁ + b • L h₂) := by rw [hab, one_smul]
      _ = a • (f - L h₁) + b • (f - L h₂) := by module
  rw [hlin]
  calc ‖a • (f - L h₁) + b • (f - L h₂)‖
      ≤ ‖a • (f - L h₁)‖ + ‖b • (f - L h₂)‖ := norm_add_le _ _
    _ = a * ‖f - L h₁‖ + b * ‖f - L h₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * ε + b * ε :=
        add_le_add (mul_le_mul_of_nonneg_left hh₁ ha) (mul_le_mul_of_nonneg_left hh₂ hb)
    _ = ε := by rw [← add_mul, hab, one_mul]

private theorem norm_sub_rkhsToContinuousMap_pullback_le
    {X W : Type*} [TopologicalSpace X] [CompactSpace X]
    {kW : W → W → ℝ} (hkW : Matrix.PosSemidef kW)
    (g₁ g₂ : X → W)
    {hk1 : Matrix.PosSemidef (fun x x' ↦ kW (g₁ x) (g₁ x'))}
    {hk2 : Matrix.PosSemidef (fun x x' ↦ kW (g₂ x) (g₂ x'))}
    (hkc1 : Continuous (uncurry fun x x' ↦ kW (g₁ x) (g₁ x')))
    (hkc2 : Continuous (uncurry fun x x' ↦ kW (g₂ x) (g₂ x')))
    (f : C(X, ℝ)) (hW : hkW.KolmogorovSpace) {ε δ : ℝ}
    (h1 : ‖f - rkhsToContinuousMap hk1 hkc1
      (featureToMap hk1 (pullbackFeatureMap hkW g₁)
        (inner_pullbackFeatureMap_eq hkW g₁) hW)‖ ≤ ε)
    (h2 : ‖rkhsToContinuousMap (posSemidef_comp_kernel hkW g₁) hkc1
            (pullbackFeatureToMap hkW g₁ hW) -
          rkhsToContinuousMap (posSemidef_comp_kernel hkW g₂) hkc2
            (pullbackFeatureToMap hkW g₂ hW)‖ ≤ δ) :
    ‖f - rkhsToContinuousMap hk2 hkc2 (pullbackFeatureToMap hkW g₂ hW)‖ ≤ ε + δ := by
  have h1' : ‖f - rkhsToContinuousMap hk1 hkc1 (pullbackFeatureToMap hkW g₁ hW)‖ ≤ ε := by
    rwa [pullbackFeatureToMap_def]
  have htri :
      f - rkhsToContinuousMap hk2 hkc2 (pullbackFeatureToMap hkW g₂ hW) =
        (f - rkhsToContinuousMap hk1 hkc1 (pullbackFeatureToMap hkW g₁ hW)) +
          (rkhsToContinuousMap (posSemidef_comp_kernel hkW g₁) hkc1
            (pullbackFeatureToMap hkW g₁ hW) -
           rkhsToContinuousMap (posSemidef_comp_kernel hkW g₂) hkc2
            (pullbackFeatureToMap hkW g₂ hW)) := by
    ext x
    simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, rkhsToContinuousMap_apply]
    exact (sub_add_sub_cancel _ _ _).symm
  rw [htri]
  exact (norm_add_le _ _).trans (add_le_add h1' h2)

/-! ### 1. Discretized Kernels and Tractable Closed Forms (Corollary 11) -/

/-- Set-radius upper bound `setRadius (discretizedJointSet ...) ≤ diam(X)`. -/
theorem setRadius_discretizedJointSet_le {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) (y : Fin J → X) (xSeq : ℕ → X) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1))) :
    setRadius (discretizedJointSet hJ y xSeq hq1 β hβ) ≤ Metric.diam (Set.univ : Set X) := by
  rw [setRadius_def]
  refine csSup_le ?_ ?_
  · obtain ⟨w, hw⟩ := discretizedJointSet_nonempty hJ y xSeq hq1 β hβ
    exact ⟨‖w‖, w, hw, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact norm_mem_discretizedJointSet_le hJ y xSeq hq1 β hβ hw

/-- Discretized kernel $\hat k(x, x') = k_W(B(\hat\varphi(x)), B(\hat\varphi(x')))$ on a compact
metric space `X`, induced by pulling back a kernel `kW` on `discretizedJointSet` along the
finite-cover embedding `embedRJToEll2 hJ hq1 β hβ ∘ hatPhi y`. -/
noncomputable def discretizedKernel {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) (y : Fin J → X) (xSeq : ℕ → X) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    (kW : discretizedJointSet hJ y xSeq hq1 β hβ → discretizedJointSet hJ y xSeq hq1 β hβ → ℝ)
    (x x' : X) : ℝ :=
  kW (approxDiscretizedMap hJ y xSeq hq1 β hβ x) (approxDiscretizedMap hJ y xSeq hq1 β hβ x')

/-- Definitional unfolding of `discretizedKernel`. -/
theorem discretizedKernel_def {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) (y : Fin J → X) (xSeq : ℕ → X) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    (kW : discretizedJointSet hJ y xSeq hq1 β hβ → discretizedJointSet hJ y xSeq hq1 β hβ → ℝ) :
    discretizedKernel hJ y xSeq hq1 β hβ kW =
      fun x x' : X ↦
        kW ⟨embedRJToEll2 hJ hq1 β hβ (hatPhi y x),
              embedRJToEll2_hatPhi_mem_discretizedJointSet hJ y xSeq hq1 β hβ x⟩
           ⟨embedRJToEll2 hJ hq1 β hβ (hatPhi y x'),
              embedRJToEll2_hatPhi_mem_discretizedJointSet hJ y xSeq hq1 β hβ x'⟩ := by
  rfl

/-- Evaluation formula for `discretizedKernel`. -/
@[simp, grind =]
theorem discretizedKernel_apply {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) (y : Fin J → X) (xSeq : ℕ → X) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    (kW : discretizedJointSet hJ y xSeq hq1 β hβ → discretizedJointSet hJ y xSeq hq1 β hβ → ℝ)
    (x x' : X) :
    discretizedKernel hJ y xSeq hq1 β hβ kW x x' =
      kW ⟨embedRJToEll2 hJ hq1 β hβ (hatPhi y x),
            embedRJToEll2_hatPhi_mem_discretizedJointSet hJ y xSeq hq1 β hβ x⟩
         ⟨embedRJToEll2 hJ hq1 β hβ (hatPhi y x'),
            embedRJToEll2_hatPhi_mem_discretizedJointSet hJ y xSeq hq1 β hβ x'⟩ := by
  rfl

/-- Positive semidefiniteness of `discretizedKernel` whenever `kW` is positive semidefinite. -/
theorem posSemidef_discretizedKernel {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) (y : Fin J → X) (xSeq : ℕ → X) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    {kW : discretizedJointSet hJ y xSeq hq1 β hβ → discretizedJointSet hJ y xSeq hq1 β hβ → ℝ}
    (hkW : Matrix.PosSemidef kW) :
    Matrix.PosSemidef (discretizedKernel hJ y xSeq hq1 β hβ kW) :=
  posSemidef_comp_kernel hkW (approxDiscretizedMap hJ y xSeq hq1 β hβ)

/-- Joint continuity of `discretizedKernel` whenever `kW` is jointly continuous. -/
theorem continuous_discretizedKernel {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) (y : Fin J → X) (xSeq : ℕ → X) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    {kW : discretizedJointSet hJ y xSeq hq1 β hβ → discretizedJointSet hJ y xSeq hq1 β hβ → ℝ}
    (hkWc : Continuous (uncurry kW)) :
    Continuous (uncurry (discretizedKernel hJ y xSeq hq1 β hβ kW)) :=
  continuous_comp_kernel hkWc
    (((embedRJToEll2 hJ hq1 β hβ).continuous.comp
      (lipschitzWith_one_hatPhi y).continuous).subtype_mk _)

/-- **Tractable closed-form expression for discretized Taylor kernels** (Corollary 11):
$\hat k(x, x') = \sum_{n=0}^\infty a_n \left(\frac{1}{J}\sum_{j=1}^J
d(x, y_j)\,d(x', y_j)\right)^n$. -/
theorem discretizedKernel_taylorKernel_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) (y : Fin J → X) (xSeq : ℕ → X) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    (a : ℕ → ℝ) (x x' : X) :
    discretizedKernel hJ y xSeq hq1 β hβ
        (taylorKernel (discretizedJointSet hJ y xSeq hq1 β hβ) a) x x' =
      ∑' n : ℕ, a n * ((1 / (J : ℝ)) * ∑ j : Fin J, dist x (y j) * dist x' (y j)) ^ n := by
  rw [discretizedKernel_apply, taylorKernel_apply, inner_embedRJToEll2_eq, inner_hatPhi_eq hJ]

/-- **Tractable closed-form expression for discretized radial kernels** (Corollary 11):
$\hat k(x, x') = \int_0^\infty \exp\!\left(-\frac{s}{J}\sum_{j=1}^J
(d(x, y_j) - d(x', y_j))^2\right)\,d\mu(s)$. -/
theorem discretizedKernel_radialKernel_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) (y : Fin J → X) (xSeq : ℕ → X) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    (μ : Measure ℝ≥0) (x x' : X) :
    discretizedKernel hJ y xSeq hq1 β hβ
        (radialKernel (discretizedJointSet hJ y xSeq hq1 β hβ) μ) x x' =
      ∫ s : ℝ≥0,
        Real.exp
          (-(s : ℝ) / (J : ℝ) * ∑ j : Fin J, (dist x (y j) - dist x' (y j)) ^ 2) ∂μ := by
  rw [discretizedKernel_apply, radialKernel_apply, norm_embedRJToEll2_sub_eq,
    norm_hatPhi_sub_sq_eq hJ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
  exact congrArg Real.exp (by ring)

/-- **Tractable closed-form expression for discretized Gaussian (RBF) kernels**:
$\hat k(x, x') = \exp\!\left(-\frac{1}{2 J \sigma^2}\sum_{j=1}^J
(d(x, y_j) - d(x', y_j))^2\right)$. -/
theorem discretizedKernel_gaussianKernel_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) (y : Fin J → X) (xSeq : ℕ → X) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    (σ : ℝ) (x x' : X) :
    discretizedKernel hJ y xSeq hq1 β hβ
        (gaussianKernel (discretizedJointSet hJ y xSeq hq1 β hβ) σ) x x' =
      Real.exp
        (-(1 / (J : ℝ) * ∑ j : Fin J, (dist x (y j) - dist x' (y j)) ^ 2) / (2 * σ ^ 2)) := by
  rw [discretizedKernel_apply, gaussianKernel_apply, norm_embedRJToEll2_sub_eq,
    norm_hatPhi_sub_sq_eq hJ]

/-! ### 2. Perturbation Bounds Between Exact and Discretized Pullback RKHSs (Proposition 14) -/

/-- **Proposition 14 (Taylor kernel case)**: for any shared feature vector
`hW : hkW.KolmogorovSpace` of `taylorKernel W a` on `W = discretizedJointSet ...`, the supremum
distance in `C(X, ℝ)` between its exact pullback `Ψ(hW)` and its discretized pullback `Ψ̂(hW)` is
at most `√η * √(2 * diam(X) * taylorDerivBound a (diam(X))) * ‖hW‖`. -/
theorem norm_rkhsToContinuousMap_discretized_sub_le_taylor
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) {y : Fin J → X} {η : ℝ} (hcov : IsEtaCover y η)
    {xSeq : ℕ → X} {q : ℝ} (hq1 : 1 < q) {β : ℕ → Fin J}
    (hnear : ∀ (n : ℕ) (j : Fin J), dist (xSeq n) (y (β n)) ≤ dist (xSeq n) (y j))
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hsum' : Summable fun n : ℕ ↦
      (n : ℝ) * a n * (4 * Metric.diam (Set.univ : Set X) ^ 2) ^ (n - 1))
    (hkW : Matrix.PosSemidef (taylorKernel (discretizedJointSet hJ y xSeq hq1 β hβ) a))
    (hkc : Continuous (uncurry fun x x' : X ↦
      taylorKernel (discretizedJointSet hJ y xSeq hq1 β hβ) a
        ⟨ell2Embed xSeq hq1 x, ell2Embed_mem_discretizedJointSet hJ y xSeq hq1 β hβ x⟩
        ⟨ell2Embed xSeq hq1 x', ell2Embed_mem_discretizedJointSet hJ y xSeq hq1 β hβ x'⟩))
    (hkc_hat : Continuous (uncurry fun x x' : X ↦
      taylorKernel (discretizedJointSet hJ y xSeq hq1 β hβ) a
        ⟨embedRJToEll2 hJ hq1 β hβ (hatPhi y x),
          embedRJToEll2_hatPhi_mem_discretizedJointSet hJ y xSeq hq1 β hβ x⟩
        ⟨embedRJToEll2 hJ hq1 β hβ (hatPhi y x'),
          embedRJToEll2_hatPhi_mem_discretizedJointSet hJ y xSeq hq1 β hβ x'⟩))
    (hW : hkW.KolmogorovSpace) :
    let W := discretizedJointSet hJ y xSeq hq1 β hβ
    let g_exact : X → W := fun x ↦
      ⟨ell2Embed xSeq hq1 x, ell2Embed_mem_discretizedJointSet hJ y xSeq hq1 β hβ x⟩
    let g_hat : X → W := fun x ↦
      ⟨embedRJToEll2 hJ hq1 β hβ (hatPhi y x),
        embedRJToEll2_hatPhi_mem_discretizedJointSet hJ y xSeq hq1 β hβ x⟩
    ‖rkhsToContinuousMap (posSemidef_comp_kernel hkW g_exact) hkc
        (pullbackFeatureToMap hkW g_exact hW) -
      rkhsToContinuousMap (posSemidef_comp_kernel hkW g_hat) hkc_hat
        (pullbackFeatureToMap hkW g_hat hW)‖ ≤
      (Real.sqrt η *
        Real.sqrt (2 * Metric.diam (Set.univ : Set X) *
          taylorDerivBound a (Metric.diam (Set.univ : Set X)))) * ‖hW‖ := by
  intro W g_exact g_hat
  rw [isEtaCover_def] at hcov
  have hη : 0 ≤ η := by
    obtain ⟨j, hj⟩ := hcov.2 (y ⟨0, hJ⟩)
    exact dist_nonneg.trans hj
  let D_X := Metric.diam (Set.univ : Set X)
  let C_K := taylorDerivBound a D_X
  let δ := Real.sqrt η * Real.sqrt (2 * D_X * C_K)
  have hδ0 : 0 ≤ δ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hbound : ∀ x : X,
      ‖hkW.kolmogorovFeature (g_exact x) - hkW.kolmogorovFeature (g_hat x)‖ ≤ δ := by
    intro x
    calc
      ‖hkW.kolmogorovFeature (g_exact x) - hkW.kolmogorovFeature (g_hat x)‖
          ≤ Real.sqrt (2 * D_X * C_K) *
              ‖(g_exact x : lp (fun _ : ℕ ↦ ℝ) 2) - (g_hat x : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^
                ((1 : ℝ) / 2) :=
            norm_kolmogorovFeature_taylorKernel_sub_le
              (isCompact_discretizedJointSet hJ y xSeq hq1 β hβ) Metric.diam_nonneg
              (setRadius_discretizedJointSet_le hJ y xSeq hq1 β hβ) ha hsum' hkW
              (g_exact x) (g_hat x)
      _ ≤ Real.sqrt (2 * D_X * C_K) * η ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _)
                (norm_ell2Embed_sub_embedRJToEll2_hatPhi_le hJ
                  ((isEtaCover_def y η).mpr hcov) hq1 hnear hβ x)
                (by norm_num))
              (Real.sqrt_nonneg _)
      _ = δ := by
            dsimp [δ]
            rw [← Real.sqrt_eq_rpow η, mul_comm]
  exact (norm_rkhsToContinuousMap_pullbackFeatureToMap_sub_le_of_forall
    hkW g_exact g_hat hkc hkc_hat hW hδ0 hbound).trans_eq (mul_comm _ _)

/-- **Proposition 14 (radial kernel case)**: for any shared feature vector
`hW : hkW.KolmogorovSpace` of `radialKernel W μ` on `W = discretizedJointSet ...`, the supremum
distance in `C(X, ℝ)` between its exact pullback `Ψ(hW)` and its discretized pullback `Ψ̂(hW)` is
at most `η * √(2 * radialDerivBound μ (diam(X))) * ‖hW‖`. -/
theorem norm_rkhsToContinuousMap_discretized_sub_le_radial
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) {y : Fin J → X} {η : ℝ} (hcov : IsEtaCover y η)
    {xSeq : ℕ → X} {q : ℝ} (hq1 : 1 < q) {β : ℕ → Fin J}
    (hnear : ∀ (n : ℕ) (j : Fin J), dist (xSeq n) (y (β n)) ≤ dist (xSeq n) (y j))
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    {μ : Measure ℝ≥0} (hμ : IsRadialMeasure μ)
    (hμ_int : Integrable (fun s : ℝ≥0 ↦ (s : ℝ)) μ)
    (hkW : Matrix.PosSemidef (radialKernel (discretizedJointSet hJ y xSeq hq1 β hβ) μ))
    (hkc : Continuous (uncurry fun x x' : X ↦
      radialKernel (discretizedJointSet hJ y xSeq hq1 β hβ) μ
        ⟨ell2Embed xSeq hq1 x, ell2Embed_mem_discretizedJointSet hJ y xSeq hq1 β hβ x⟩
        ⟨ell2Embed xSeq hq1 x', ell2Embed_mem_discretizedJointSet hJ y xSeq hq1 β hβ x'⟩))
    (hkc_hat : Continuous (uncurry fun x x' : X ↦
      radialKernel (discretizedJointSet hJ y xSeq hq1 β hβ) μ
        ⟨embedRJToEll2 hJ hq1 β hβ (hatPhi y x),
          embedRJToEll2_hatPhi_mem_discretizedJointSet hJ y xSeq hq1 β hβ x⟩
        ⟨embedRJToEll2 hJ hq1 β hβ (hatPhi y x'),
          embedRJToEll2_hatPhi_mem_discretizedJointSet hJ y xSeq hq1 β hβ x'⟩))
    (hW : hkW.KolmogorovSpace) :
    let W := discretizedJointSet hJ y xSeq hq1 β hβ
    let g_exact : X → W := fun x ↦
      ⟨ell2Embed xSeq hq1 x, ell2Embed_mem_discretizedJointSet hJ y xSeq hq1 β hβ x⟩
    let g_hat : X → W := fun x ↦
      ⟨embedRJToEll2 hJ hq1 β hβ (hatPhi y x),
        embedRJToEll2_hatPhi_mem_discretizedJointSet hJ y xSeq hq1 β hβ x⟩
    ‖rkhsToContinuousMap (posSemidef_comp_kernel hkW g_exact) hkc
        (pullbackFeatureToMap hkW g_exact hW) -
      rkhsToContinuousMap (posSemidef_comp_kernel hkW g_hat) hkc_hat
        (pullbackFeatureToMap hkW g_hat hW)‖ ≤
      (η * Real.sqrt (2 * radialDerivBound μ (Metric.diam (Set.univ : Set X)))) * ‖hW‖ := by
  intro W g_exact g_hat
  rw [isEtaCover_def] at hcov
  have hη : 0 ≤ η := by
    obtain ⟨j, hj⟩ := hcov.2 (y ⟨0, hJ⟩)
    exact dist_nonneg.trans hj
  let D_X := Metric.diam (Set.univ : Set X)
  let C_K := radialDerivBound μ D_X
  let δ := η * Real.sqrt (2 * C_K)
  have hδ0 : 0 ≤ δ := mul_nonneg hη (Real.sqrt_nonneg _)
  have hbound : ∀ x : X,
      ‖hkW.kolmogorovFeature (g_exact x) - hkW.kolmogorovFeature (g_hat x)‖ ≤ δ := by
    intro x
    calc
      ‖hkW.kolmogorovFeature (g_exact x) - hkW.kolmogorovFeature (g_hat x)‖
          ≤ Real.sqrt (2 * C_K) *
              ‖(g_exact x : lp (fun _ : ℕ ↦ ℝ) 2) - (g_hat x : lp (fun _ : ℕ ↦ ℝ) 2)‖ :=
            norm_kolmogorovFeature_radialKernel_sub_le
              (isCompact_discretizedJointSet hJ y xSeq hq1 β hβ) Metric.diam_nonneg
              (diam_discretizedJointSet_le hJ y xSeq hq1 β hβ) hμ hμ_int hkW
              (g_exact x) (g_hat x)
      _ ≤ Real.sqrt (2 * C_K) * η :=
            mul_le_mul_of_nonneg_left
              (norm_ell2Embed_sub_embedRJToEll2_hatPhi_le hJ
                ((isEtaCover_def y η).mpr hcov) hq1 hnear hβ x)
              (Real.sqrt_nonneg _)
      _ = δ := mul_comm _ _
  exact (norm_rkhsToContinuousMap_pullbackFeatureToMap_sub_le_of_forall
    hkW g_exact g_hat hkc hkc_hat hW hδ0 hbound).trans_eq (mul_comm _ _)

/-! ### 3. Minimum-Norm `ε`-Approximants and Approximate Universality of $\hat k$ (Theorem 15) -/

/-- **Existence and uniqueness of the minimum-norm `ε`-approximant** `h[ε, f]` in the RKHS of a
universal continuous kernel `k` on a compact metric space `X`. -/
theorem existsUnique_minNormApprox {X : Type*} [MetricSpace X] [CompactSpace X]
    {k : X → X → ℝ} (hk : IsUniversalContinuousKernel k)
    {ε : ℝ} (hε : 0 < ε) (f : C(X, ℝ)) :
    ∃! h : hk.posSemidef.KolmogorovSpace,
      ‖f - rkhsToContinuousMap hk.posSemidef hk.continuous h‖ ≤ ε ∧
      ∀ h' : hk.posSemidef.KolmogorovSpace,
        ‖f - rkhsToContinuousMap hk.posSemidef hk.continuous h'‖ ≤ ε → ‖h‖ ≤ ‖h'‖ := by
  let ι := rkhsToContinuousMap hk.posSemidef hk.continuous
  let K : Set hk.posSemidef.KolmogorovSpace := {h | ‖f - ι h‖ ≤ ε}
  have hne : K.Nonempty :=
    (isUniversalContinuousKernel_iff_forall_approx hk.posSemidef hk.continuous).mp hk ε hε f
  have hclosed : IsClosed K :=
    isClosed_Iic.preimage (continuous_const.sub ι.continuous).norm
  have hconv : Convex ℝ K := convex_norm_sub_le ι.toLinearMap f ε
  exact existsUnique_minNorm_of_isClosed_convex hne hclosed hconv

/-- The unique minimum-norm `ε`-approximant $h[\varepsilon, f] =
\arg\min_{h \in H : \|h - f\|_\infty \le \varepsilon} \|h\|_H^2$. -/
noncomputable def minNormApprox {X : Type*} [MetricSpace X] [CompactSpace X]
    {k : X → X → ℝ} (hk : IsUniversalContinuousKernel k)
    {ε : ℝ} (hε : 0 < ε) (f : C(X, ℝ)) : hk.posSemidef.KolmogorovSpace :=
  Classical.choose (existsUnique_minNormApprox hk hε f).exists

/-- Defining specification of `minNormApprox`. -/
theorem minNormApprox_spec {X : Type*} [MetricSpace X] [CompactSpace X]
    {k : X → X → ℝ} (hk : IsUniversalContinuousKernel k)
    {ε : ℝ} (hε : 0 < ε) (f : C(X, ℝ)) :
    ‖f - rkhsToContinuousMap hk.posSemidef hk.continuous (minNormApprox hk hε f)‖ ≤ ε ∧
    ∀ h' : hk.posSemidef.KolmogorovSpace,
      ‖f - rkhsToContinuousMap hk.posSemidef hk.continuous h'‖ ≤ ε →
        ‖minNormApprox hk hε f‖ ≤ ‖h'‖ :=
  Classical.choose_spec (existsUnique_minNormApprox hk hε f).exists

/-- Approximation bound `‖f - rkhsToContinuousMap _ _ (minNormApprox hk hε f)‖ ≤ ε`. -/
theorem minNormApprox_norm_sub_le {X : Type*} [MetricSpace X] [CompactSpace X]
    {k : X → X → ℝ} (hk : IsUniversalContinuousKernel k)
    {ε : ℝ} (hε : 0 < ε) (f : C(X, ℝ)) :
    ‖f - rkhsToContinuousMap hk.posSemidef hk.continuous (minNormApprox hk hε f)‖ ≤ ε :=
  (minNormApprox_spec hk hε f).1

/-- Minimality property of `minNormApprox`. -/
theorem norm_minNormApprox_le {X : Type*} [MetricSpace X] [CompactSpace X]
    {k : X → X → ℝ} (hk : IsUniversalContinuousKernel k)
    {ε : ℝ} (hε : 0 < ε) (f : C(X, ℝ))
    (h' : hk.posSemidef.KolmogorovSpace)
    (hh' : ‖f - rkhsToContinuousMap hk.posSemidef hk.continuous h'‖ ≤ ε) :
    ‖minNormApprox hk hε f‖ ≤ ‖h'‖ :=
  (minNormApprox_spec hk hε f).2 h' hh'

/-- Uniqueness of `minNormApprox`. -/
theorem minNormApprox_unique {X : Type*} [MetricSpace X] [CompactSpace X]
    {k : X → X → ℝ} (hk : IsUniversalContinuousKernel k)
    {ε : ℝ} (hε : 0 < ε) (f : C(X, ℝ))
    {h : hk.posSemidef.KolmogorovSpace}
    (h_approx : ‖f - rkhsToContinuousMap hk.posSemidef hk.continuous h‖ ≤ ε)
    (h_min : ∀ h' : hk.posSemidef.KolmogorovSpace,
      ‖f - rkhsToContinuousMap hk.posSemidef hk.continuous h'‖ ≤ ε → ‖h‖ ≤ ‖h'‖) :
    h = minNormApprox hk hε f :=
  (existsUnique_minNormApprox hk hε f).unique ⟨h_approx, h_min⟩ (minNormApprox_spec hk hε f)

/-- **Existence and uniqueness of the minimum-norm feature-space `ε`-approximant**
`h_W[ε, f]` in a Hilbert feature space `H₀` for a universal continuous kernel `k`. -/
theorem existsUnique_minNormFeatureApprox {X H₀ : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    {k : X → X → ℝ} (hk : IsUniversalContinuousKernel k)
    (Φ₀ : X → H₀) (hΦ₀ : ∀ x y, ⟪Φ₀ x, Φ₀ y⟫_ℝ = k x y)
    {ε : ℝ} (hε : 0 < ε) (f : C(X, ℝ)) :
    ∃! h₀ : H₀,
      ‖f - rkhsToContinuousMap hk.posSemidef hk.continuous
        (featureToMap hk.posSemidef Φ₀ hΦ₀ h₀)‖ ≤ ε ∧
      ∀ h₀' : H₀,
        ‖f - rkhsToContinuousMap hk.posSemidef hk.continuous
          (featureToMap hk.posSemidef Φ₀ hΦ₀ h₀')‖ ≤ ε → ‖h₀‖ ≤ ‖h₀'‖ := by
  let ι := rkhsToContinuousMap hk.posSemidef hk.continuous
  let Ψ := featureToMap hk.posSemidef Φ₀ hΦ₀
  let K₀ : Set H₀ := {h₀ | ‖f - ι (Ψ h₀)‖ ≤ ε}
  have hne : K₀.Nonempty := by
    obtain ⟨h, hh⟩ :=
      (isUniversalContinuousKernel_iff_forall_approx hk.posSemidef hk.continuous).mp hk ε hε f
    refine ⟨hk.posSemidef.kolmogorovIsometry Φ₀ hΦ₀ h, ?_⟩
    change ‖f - ι (Ψ (hk.posSemidef.kolmogorovIsometry Φ₀ hΦ₀ h))‖ ≤ ε
    simpa only [Ψ, featureToMap_kolmogorovIsometry] using hh
  have hclosed : IsClosed K₀ :=
    isClosed_Iic.preimage (continuous_const.sub (ι.continuous.comp Ψ.continuous)).norm
  have hconv : Convex ℝ K₀ := convex_norm_sub_le (ι.toLinearMap.comp Ψ.toLinearMap) f ε
  exact existsUnique_minNorm_of_isClosed_convex hne hclosed hconv

/-- The unique minimum-norm feature-space `ε`-approximant $h_W[\varepsilon, f] =
\arg\min_{h_W \in H_W : \|\Psi(h_W) - f\|_\infty \le \varepsilon} \|h_W\|_{H_W}^2$. -/
noncomputable def minNormFeatureApprox {X H₀ : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    {k : X → X → ℝ} (hk : IsUniversalContinuousKernel k)
    (Φ₀ : X → H₀) (hΦ₀ : ∀ x y, ⟪Φ₀ x, Φ₀ y⟫_ℝ = k x y)
    {ε : ℝ} (hε : 0 < ε) (f : C(X, ℝ)) : H₀ :=
  Classical.choose (existsUnique_minNormFeatureApprox hk Φ₀ hΦ₀ hε f).exists

/-- Defining specification of `minNormFeatureApprox`. -/
theorem minNormFeatureApprox_spec {X H₀ : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    {k : X → X → ℝ} (hk : IsUniversalContinuousKernel k)
    (Φ₀ : X → H₀) (hΦ₀ : ∀ x y, ⟪Φ₀ x, Φ₀ y⟫_ℝ = k x y)
    {ε : ℝ} (hε : 0 < ε) (f : C(X, ℝ)) :
    ‖f - rkhsToContinuousMap hk.posSemidef hk.continuous
      (featureToMap hk.posSemidef Φ₀ hΦ₀ (minNormFeatureApprox hk Φ₀ hΦ₀ hε f))‖ ≤ ε ∧
    ∀ h₀' : H₀,
      ‖f - rkhsToContinuousMap hk.posSemidef hk.continuous
        (featureToMap hk.posSemidef Φ₀ hΦ₀ h₀')‖ ≤ ε →
          ‖minNormFeatureApprox hk Φ₀ hΦ₀ hε f‖ ≤ ‖h₀'‖ :=
  Classical.choose_spec (existsUnique_minNormFeatureApprox hk Φ₀ hΦ₀ hε f).exists

/-- Approximation bound for `minNormFeatureApprox`. -/
theorem minNormFeatureApprox_norm_sub_le {X H₀ : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    {k : X → X → ℝ} (hk : IsUniversalContinuousKernel k)
    (Φ₀ : X → H₀) (hΦ₀ : ∀ x y, ⟪Φ₀ x, Φ₀ y⟫_ℝ = k x y)
    {ε : ℝ} (hε : 0 < ε) (f : C(X, ℝ)) :
    ‖f - rkhsToContinuousMap hk.posSemidef hk.continuous
      (featureToMap hk.posSemidef Φ₀ hΦ₀ (minNormFeatureApprox hk Φ₀ hΦ₀ hε f))‖ ≤ ε :=
  (minNormFeatureApprox_spec hk Φ₀ hΦ₀ hε f).1

/-- Minimality property of `minNormFeatureApprox`. -/
theorem norm_minNormFeatureApprox_le {X H₀ : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    {k : X → X → ℝ} (hk : IsUniversalContinuousKernel k)
    (Φ₀ : X → H₀) (hΦ₀ : ∀ x y, ⟪Φ₀ x, Φ₀ y⟫_ℝ = k x y)
    {ε : ℝ} (hε : 0 < ε) (f : C(X, ℝ)) (h₀' : H₀)
    (hh₀' : ‖f - rkhsToContinuousMap hk.posSemidef hk.continuous
      (featureToMap hk.posSemidef Φ₀ hΦ₀ h₀')‖ ≤ ε) :
    ‖minNormFeatureApprox hk Φ₀ hΦ₀ hε f‖ ≤ ‖h₀'‖ :=
  (minNormFeatureApprox_spec hk Φ₀ hΦ₀ hε f).2 h₀' hh₀'

/-- **Norm equality between `minNormFeatureApprox` and `minNormApprox`**:
$\|h_W[\varepsilon, f]\|_{H_W} = \|h[\varepsilon, f]\|_H$. -/
theorem norm_minNormFeatureApprox_eq_norm_minNormApprox {X H₀ : Type*}
    [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    {k : X → X → ℝ} (hk : IsUniversalContinuousKernel k)
    (Φ₀ : X → H₀) (hΦ₀ : ∀ x y, ⟪Φ₀ x, Φ₀ y⟫_ℝ = k x y)
    {ε : ℝ} (hε : 0 < ε) (f : C(X, ℝ)) :
    ‖minNormFeatureApprox hk Φ₀ hΦ₀ hε f‖ = ‖minNormApprox hk hε f‖ := by
  let hW_star := minNormFeatureApprox hk Φ₀ hΦ₀ hε f
  let h_star := minNormApprox hk hε f
  have h1 : ‖h_star‖ ≤ ‖hW_star‖ :=
    (norm_minNormApprox_le hk hε f (featureToMap hk.posSemidef Φ₀ hΦ₀ hW_star)
      (minNormFeatureApprox_norm_sub_le hk Φ₀ hΦ₀ hε f)).trans
      (norm_featureToMap_le hk.posSemidef Φ₀ hΦ₀ hW_star)
  let hW_lift := hk.posSemidef.kolmogorovIsometry Φ₀ hΦ₀ h_star
  have hlift_map : featureToMap hk.posSemidef Φ₀ hΦ₀ hW_lift = h_star :=
    featureToMap_kolmogorovIsometry hk.posSemidef Φ₀ hΦ₀ h_star
  have h2 : ‖hW_star‖ ≤ ‖h_star‖ := by
    have hle := norm_minNormFeatureApprox_le hk Φ₀ hΦ₀ hε f hW_lift
      (by rw [hlift_map]; exact minNormApprox_norm_sub_le hk hε f)
    rwa [(hk.posSemidef.kolmogorovIsometry Φ₀ hΦ₀).norm_map] at hle
  exact le_antisymm h2 h1

/-- Universality of the exact pullback Taylor kernel on `X` associated with a countable metric
basis `xSeq` and `discretizedJointSet`. -/
theorem isUniversalContinuousKernel_exactDiscretizedTaylor
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) (y : Fin J → X)
    {xSeq : ℕ → X} (hb : IsMetricBasis xSeq) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hsum : Summable fun n : ℕ ↦ a n * (Metric.diam (Set.univ : Set X) ^ 2) ^ n) :
    IsUniversalContinuousKernel (fun x x' : X ↦
      taylorKernel (discretizedJointSet hJ y xSeq hq1 β hβ) a
        ⟨ell2Embed xSeq hq1 x, ell2Embed_mem_discretizedJointSet hJ y xSeq hq1 β hβ x⟩
        ⟨ell2Embed xSeq hq1 x', ell2Embed_mem_discretizedJointSet hJ y xSeq hq1 β hβ x'⟩) := by
  let W := discretizedJointSet hJ y xSeq hq1 β hβ
  have hW : IsCompact W := isCompact_discretizedJointSet hJ y xSeq hq1 β hβ
  have hsumW := summable_setRadius_sq_of_summable_of_le hW Metric.diam_nonneg
    (setRadius_discretizedJointSet_le hJ y xSeq hq1 β hβ) (fun n ↦ (ha n).le) hsum
  exact isUniversalContinuousKernel_pullback_ell2Embed hb hq1 hW
    (fun z hz ↦ by
      obtain ⟨x, rfl⟩ := hz; exact ell2Embed_mem_discretizedJointSet hJ y xSeq hq1 β hβ x)
    (isUniversalContinuousKernel_taylorKernel_l2 hW ha hsumW)

/-- Universality of the exact pullback radial kernel on `X` associated with a countable metric
basis `xSeq` and `discretizedJointSet`. -/
theorem isUniversalContinuousKernel_exactDiscretizedRadial
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) (y : Fin J → X)
    {xSeq : ℕ → X} (hb : IsMetricBasis xSeq) {q : ℝ} (hq1 : 1 < q)
    (β : ℕ → Fin J)
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    {μ : Measure ℝ≥0} (hμ : IsRadialMeasure μ) :
    IsUniversalContinuousKernel (fun x x' : X ↦
      radialKernel (discretizedJointSet hJ y xSeq hq1 β hβ) μ
        ⟨ell2Embed xSeq hq1 x, ell2Embed_mem_discretizedJointSet hJ y xSeq hq1 β hβ x⟩
        ⟨ell2Embed xSeq hq1 x', ell2Embed_mem_discretizedJointSet hJ y xSeq hq1 β hβ x'⟩) := by
  let W := discretizedJointSet hJ y xSeq hq1 β hβ
  have hW : IsCompact W := isCompact_discretizedJointSet hJ y xSeq hq1 β hβ
  exact isUniversalContinuousKernel_pullback_ell2Embed hb hq1 hW
    (fun z hz ↦ by
      obtain ⟨x, rfl⟩ := hz; exact ell2Embed_mem_discretizedJointSet hJ y xSeq hq1 β hβ x)
    (isUniversalContinuousKernel_radialKernel_l2 hW hμ)

/-- **Theorem 15 (Taylor kernel case)**: for any `ε > 0` and `f ∈ C(X, ℝ)`, there exists `h_hat` in
the canonical RKHS of the discretized Taylor kernel `discretizedKernel ... (taylorKernel W a)` such
that `‖f - rkhsToContinuousMap _ hkc_hat h_hat‖ ≤ ε + √η * √(2 * diam(X) * taylorDerivBound a
(diam(X))) * ‖minNormApprox hk hε f‖`. -/
theorem approx_univ_discretizedKernel_taylor
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) {y : Fin J → X} {η : ℝ} (hcov : IsEtaCover y η)
    {xSeq : ℕ → X} {q : ℝ} (hq1 : 1 < q) {β : ℕ → Fin J}
    (hnear : ∀ (n : ℕ) (j : Fin J), dist (xSeq n) (y (β n)) ≤ dist (xSeq n) (y j))
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hsum' : Summable fun n : ℕ ↦
      (n : ℝ) * a n * (4 * Metric.diam (Set.univ : Set X) ^ 2) ^ (n - 1))
    (hk : IsUniversalContinuousKernel (fun x x' : X ↦
      taylorKernel (discretizedJointSet hJ y xSeq hq1 β hβ) a
        ⟨ell2Embed xSeq hq1 x, ell2Embed_mem_discretizedJointSet hJ y xSeq hq1 β hβ x⟩
        ⟨ell2Embed xSeq hq1 x', ell2Embed_mem_discretizedJointSet hJ y xSeq hq1 β hβ x'⟩))
    (hkc_hat : Continuous (uncurry (discretizedKernel hJ y xSeq hq1 β hβ
      (taylorKernel (discretizedJointSet hJ y xSeq hq1 β hβ) a))))
    {ε : ℝ} (hε : 0 < ε) (f : C(X, ℝ)) :
    let W := discretizedJointSet hJ y xSeq hq1 β hβ
    let hkW : Matrix.PosSemidef (taylorKernel W a) :=
      (isUniversalContinuousKernel_taylorKernel_l2
        (isCompact_discretizedJointSet hJ y xSeq hq1 β hβ) ha
        (summable_setRadius_sq_of_summable_deriv
          (isCompact_discretizedJointSet hJ y xSeq hq1 β hβ) Metric.diam_nonneg
          (setRadius_discretizedJointSet_le hJ y xSeq hq1 β hβ)
          (fun n ↦ (ha n).le) hsum')).posSemidef
    ∃ h_hat : (posSemidef_discretizedKernel hJ y xSeq hq1 β hβ hkW).KolmogorovSpace,
      ‖f - rkhsToContinuousMap
        (posSemidef_discretizedKernel hJ y xSeq hq1 β hβ hkW) hkc_hat h_hat‖ ≤
        ε + (Real.sqrt η *
          Real.sqrt (2 * Metric.diam (Set.univ : Set X) *
            taylorDerivBound a (Metric.diam (Set.univ : Set X)))) *
          ‖minNormApprox hk hε f‖ := by
  intro W hkW
  let g_exact : X → W := exactDiscretizedMap hJ y xSeq hq1 β hβ
  let g_hat : X → W := approxDiscretizedMap hJ y xSeq hq1 β hβ
  have hΦ_inner : ∀ x x' : X,
      ⟪pullbackFeatureMap hkW g_exact x, pullbackFeatureMap hkW g_exact x'⟫_ℝ =
        taylorKernel W a (g_exact x) (g_exact x') :=
    inner_pullbackFeatureMap_eq hkW g_exact
  let hW_star := minNormFeatureApprox hk (pullbackFeatureMap hkW g_exact) hΦ_inner hε f
  let h_hat := pullbackFeatureToMap hkW g_hat hW_star
  refine ⟨h_hat, ?_⟩
  have h1 := minNormFeatureApprox_norm_sub_le hk (pullbackFeatureMap hkW g_exact) hΦ_inner hε f
  have h2 := norm_rkhsToContinuousMap_discretized_sub_le_taylor
    hJ hcov hq1 hnear hβ ha hsum' hkW hk.continuous hkc_hat hW_star
  have hnorm_eq : ‖hW_star‖ = ‖minNormApprox hk hε f‖ :=
    norm_minNormFeatureApprox_eq_norm_minNormApprox
      hk (pullbackFeatureMap hkW g_exact) hΦ_inner hε f
  rw [← hnorm_eq]
  exact norm_sub_rkhsToContinuousMap_pullback_le hkW g_exact g_hat hk.continuous hkc_hat f hW_star
    h1 h2

/-- Tolerance-indexed approximate universality of the discretized Taylor kernel (Theorem 15). -/
theorem isTolApproxUniversalContinuousKernel_discretizedKernel_taylor
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) {y : Fin J → X} {η : ℝ} (hcov : IsEtaCover y η)
    {xSeq : ℕ → X} {q : ℝ} (hq1 : 1 < q) {β : ℕ → Fin J}
    (hnear : ∀ (n : ℕ) (j : Fin J), dist (xSeq n) (y (β n)) ≤ dist (xSeq n) (y j))
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hsum' : Summable fun n : ℕ ↦
      (n : ℝ) * a n * (4 * Metric.diam (Set.univ : Set X) ^ 2) ^ (n - 1))
    (hk : IsUniversalContinuousKernel (fun x x' : X ↦
      taylorKernel (discretizedJointSet hJ y xSeq hq1 β hβ) a
        ⟨ell2Embed xSeq hq1 x, ell2Embed_mem_discretizedJointSet hJ y xSeq hq1 β hβ x⟩
        ⟨ell2Embed xSeq hq1 x', ell2Embed_mem_discretizedJointSet hJ y xSeq hq1 β hβ x'⟩)) :
    IsTolApproxUniversalContinuousKernel
      (discretizedKernel hJ y xSeq hq1 β hβ
        (taylorKernel (discretizedJointSet hJ y xSeq hq1 β hβ) a))
      (fun ε f ↦
        if hε : 0 < ε then
          (Real.sqrt η *
            Real.sqrt (2 * Metric.diam (Set.univ : Set X) *
              taylorDerivBound a (Metric.diam (Set.univ : Set X)))) *
            ‖minNormApprox hk hε f‖
        else 0) := by
  let W := discretizedJointSet hJ y xSeq hq1 β hβ
  have hW : IsCompact W := isCompact_discretizedJointSet hJ y xSeq hq1 β hβ
  have htaylorW := isUniversalContinuousKernel_taylorKernel_l2 hW ha
    (summable_setRadius_sq_of_summable_deriv hW Metric.diam_nonneg
      (setRadius_discretizedJointSet_le hJ y xSeq hq1 β hβ) (fun n ↦ (ha n).le) hsum')
  have hkc_hat : Continuous (uncurry (discretizedKernel hJ y xSeq hq1 β hβ (taylorKernel W a))) :=
    continuous_discretizedKernel hJ y xSeq hq1 β hβ htaylorW.continuous
  rw [isTolApproxUniversalContinuousKernel_def]
  refine ⟨posSemidef_discretizedKernel hJ y xSeq hq1 β hβ htaylorW.posSemidef, hkc_hat, ?_⟩
  intro ε hε f
  obtain ⟨h_hat, hh_hat⟩ :=
    approx_univ_discretizedKernel_taylor hJ hcov hq1 hnear hβ ha hsum' hk hkc_hat hε f
  exact ⟨h_hat, by rwa [dite_eq_left hε]⟩

/-- **Theorem 15 (radial kernel case)**: for any `ε > 0` and `f ∈ C(X, ℝ)`, there exists `h_hat` in
the canonical RKHS of the discretized radial kernel `discretizedKernel ... (radialKernel W μ)` such
that `‖f - rkhsToContinuousMap _ hkc_hat h_hat‖ ≤ ε + η * √(2 * radialDerivBound μ (diam(X))) *
‖minNormApprox hk hε f‖`. -/
theorem approx_univ_discretizedKernel_radial
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) {y : Fin J → X} {η : ℝ} (hcov : IsEtaCover y η)
    {xSeq : ℕ → X} {q : ℝ} (hq1 : 1 < q) {β : ℕ → Fin J}
    (hnear : ∀ (n : ℕ) (j : Fin J), dist (xSeq n) (y (β n)) ≤ dist (xSeq n) (y j))
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    {μ : Measure ℝ≥0} (hμ : IsRadialMeasure μ)
    (hμ_int : Integrable (fun s : ℝ≥0 ↦ (s : ℝ)) μ)
    (hk : IsUniversalContinuousKernel (fun x x' : X ↦
      radialKernel (discretizedJointSet hJ y xSeq hq1 β hβ) μ
        ⟨ell2Embed xSeq hq1 x, ell2Embed_mem_discretizedJointSet hJ y xSeq hq1 β hβ x⟩
        ⟨ell2Embed xSeq hq1 x', ell2Embed_mem_discretizedJointSet hJ y xSeq hq1 β hβ x'⟩))
    (hkc_hat : Continuous (uncurry (discretizedKernel hJ y xSeq hq1 β hβ
      (radialKernel (discretizedJointSet hJ y xSeq hq1 β hβ) μ))))
    {ε : ℝ} (hε : 0 < ε) (f : C(X, ℝ)) :
    let W := discretizedJointSet hJ y xSeq hq1 β hβ
    let hkW : Matrix.PosSemidef (radialKernel W μ) :=
      (isUniversalContinuousKernel_radialKernel_l2
        (isCompact_discretizedJointSet hJ y xSeq hq1 β hβ) hμ).posSemidef
    ∃ h_hat : (posSemidef_discretizedKernel hJ y xSeq hq1 β hβ hkW).KolmogorovSpace,
      ‖f - rkhsToContinuousMap
        (posSemidef_discretizedKernel hJ y xSeq hq1 β hβ hkW) hkc_hat h_hat‖ ≤
        ε + (η * Real.sqrt (2 * radialDerivBound μ (Metric.diam (Set.univ : Set X)))) *
          ‖minNormApprox hk hε f‖ := by
  intro W hkW
  let g_exact : X → W := exactDiscretizedMap hJ y xSeq hq1 β hβ
  let g_hat : X → W := approxDiscretizedMap hJ y xSeq hq1 β hβ
  have hΦ_inner : ∀ x x' : X,
      ⟪pullbackFeatureMap hkW g_exact x, pullbackFeatureMap hkW g_exact x'⟫_ℝ =
        radialKernel W μ (g_exact x) (g_exact x') :=
    inner_pullbackFeatureMap_eq hkW g_exact
  let hW_star := minNormFeatureApprox hk (pullbackFeatureMap hkW g_exact) hΦ_inner hε f
  let h_hat := pullbackFeatureToMap hkW g_hat hW_star
  refine ⟨h_hat, ?_⟩
  have h1 := minNormFeatureApprox_norm_sub_le hk (pullbackFeatureMap hkW g_exact) hΦ_inner hε f
  have h2 := norm_rkhsToContinuousMap_discretized_sub_le_radial
    hJ hcov hq1 hnear hβ hμ hμ_int hkW hk.continuous hkc_hat hW_star
  have hnorm_eq : ‖hW_star‖ = ‖minNormApprox hk hε f‖ :=
    norm_minNormFeatureApprox_eq_norm_minNormApprox
      hk (pullbackFeatureMap hkW g_exact) hΦ_inner hε f
  rw [← hnorm_eq]
  exact norm_sub_rkhsToContinuousMap_pullback_le hkW g_exact g_hat hk.continuous hkc_hat f hW_star
    h1 h2

/-- Tolerance-indexed approximate universality of the discretized radial kernel (Theorem 15). -/
theorem isTolApproxUniversalContinuousKernel_discretizedKernel_radial
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {J : ℕ} (hJ : 0 < J) {y : Fin J → X} {η : ℝ} (hcov : IsEtaCover y η)
    {xSeq : ℕ → X} {q : ℝ} (hq1 : 1 < q) {β : ℕ → Fin J}
    (hnear : ∀ (n : ℕ) (j : Fin J), dist (xSeq n) (y (β n)) ≤ dist (xSeq n) (y j))
    (hβ : ∀ j : Fin J,
      (∑' n : ℕ, if β n = j then 1 / q ^ (2 * n) else 0) = (1 / (J : ℝ)) * (q ^ 2 / (q ^ 2 - 1)))
    {μ : Measure ℝ≥0} (hμ : IsRadialMeasure μ)
    (hμ_int : Integrable (fun s : ℝ≥0 ↦ (s : ℝ)) μ)
    (hk : IsUniversalContinuousKernel (fun x x' : X ↦
      radialKernel (discretizedJointSet hJ y xSeq hq1 β hβ) μ
        ⟨ell2Embed xSeq hq1 x, ell2Embed_mem_discretizedJointSet hJ y xSeq hq1 β hβ x⟩
        ⟨ell2Embed xSeq hq1 x', ell2Embed_mem_discretizedJointSet hJ y xSeq hq1 β hβ x'⟩)) :
    IsTolApproxUniversalContinuousKernel
      (discretizedKernel hJ y xSeq hq1 β hβ
        (radialKernel (discretizedJointSet hJ y xSeq hq1 β hβ) μ))
      (fun ε f ↦
        if hε : 0 < ε then
          (η * Real.sqrt (2 * radialDerivBound μ (Metric.diam (Set.univ : Set X)))) *
            ‖minNormApprox hk hε f‖
        else 0) := by
  let W := discretizedJointSet hJ y xSeq hq1 β hβ
  have hW : IsCompact W := isCompact_discretizedJointSet hJ y xSeq hq1 β hβ
  have hradW := isUniversalContinuousKernel_radialKernel_l2 hW hμ
  have hkc_hat : Continuous (uncurry (discretizedKernel hJ y xSeq hq1 β hβ (radialKernel W μ))) :=
    continuous_discretizedKernel hJ y xSeq hq1 β hβ hradW.continuous
  rw [isTolApproxUniversalContinuousKernel_def]
  refine ⟨posSemidef_discretizedKernel hJ y xSeq hq1 β hβ hradW.posSemidef, hkc_hat, ?_⟩
  intro ε hε f
  obtain ⟨h_hat, hh_hat⟩ :=
    approx_univ_discretizedKernel_radial hJ hcov hq1 hnear hβ hμ hμ_int hk hkc_hat hε f
  exact ⟨h_hat, by rwa [dite_eq_left hε]⟩

/-! ### 4. Truncated Kernel $k_t$ and Approximate Universality (Theorem 17) -/

/-- Set-radius upper bound `setRadius (truncatedJointSet ...) ≤ diam(X)`. -/
theorem setRadius_truncatedJointSet_le {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q) :
    setRadius (truncatedJointSet xSeq N hq) ≤ Metric.diam (Set.univ : Set X) := by
  rw [setRadius_def]
  rcases isEmpty_or_nonempty X with hEmpty | _
  · have hemp :
        ((fun w : lp (fun _ : ℕ ↦ ℝ) 2 ↦ ‖w‖) '' truncatedJointSet xSeq N hq) = ∅ := by
      ext r
      simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro w hw _
      rw [truncatedJointSet_def] at hw
      rcases hw with ⟨x, _⟩ | ⟨x, _⟩ <;> exact IsEmpty.elim hEmpty x
    rw [hemp, Real.sSup_empty]
    exact Metric.diam_nonneg
  · refine csSup_le ?_ ?_
    · obtain ⟨x₀⟩ := ‹Nonempty X›
      exact ⟨‖ell2Embed xSeq hq x₀‖, ell2Embed xSeq hq x₀,
        ell2Embed_mem_truncatedJointSet xSeq N hq x₀, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact norm_mem_truncatedJointSet_le xSeq N hq hw

/-- Truncated kernel $k_t(x, y) = k_W(B_t(\varphi_t(x)), B_t(\varphi_t(y)))$ on a compact metric
space `X`, induced by pulling back a kernel `kW` on `truncatedJointSet` along the zero-padded
`N`-term distance map `padIsometry N ∘ phiTrunc xSeq N q`. -/
noncomputable def truncatedKernel {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q)
    (kW : truncatedJointSet xSeq N hq → truncatedJointSet xSeq N hq → ℝ)
    (x y : X) : ℝ :=
  kW (approxTruncatedMap xSeq N hq x) (approxTruncatedMap xSeq N hq y)

/-- Definitional unfolding of `truncatedKernel`. -/
theorem truncatedKernel_def {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q)
    (kW : truncatedJointSet xSeq N hq → truncatedJointSet xSeq N hq → ℝ) :
    truncatedKernel xSeq N hq kW =
      fun x y : X ↦
        kW ⟨padIsometry N (phiTrunc xSeq N q x),
              padIsometry_phiTrunc_mem_truncatedJointSet xSeq N hq x⟩
           ⟨padIsometry N (phiTrunc xSeq N q y),
              padIsometry_phiTrunc_mem_truncatedJointSet xSeq N hq y⟩ := by
  rfl

/-- Evaluation formula for `truncatedKernel`. -/
@[simp, grind =]
theorem truncatedKernel_apply {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q)
    (kW : truncatedJointSet xSeq N hq → truncatedJointSet xSeq N hq → ℝ)
    (x y : X) :
    truncatedKernel xSeq N hq kW x y =
      kW ⟨padIsometry N (phiTrunc xSeq N q x),
            padIsometry_phiTrunc_mem_truncatedJointSet xSeq N hq x⟩
         ⟨padIsometry N (phiTrunc xSeq N q y),
            padIsometry_phiTrunc_mem_truncatedJointSet xSeq N hq y⟩ := by
  rfl

/-- Positive semidefiniteness of `truncatedKernel` whenever `kW` is positive semidefinite. -/
theorem posSemidef_truncatedKernel {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q)
    {kW : truncatedJointSet xSeq N hq → truncatedJointSet xSeq N hq → ℝ}
    (hkW : Matrix.PosSemidef kW) :
    Matrix.PosSemidef (truncatedKernel xSeq N hq kW) :=
  posSemidef_comp_kernel hkW (approxTruncatedMap xSeq N hq)

/-- Joint continuity of `truncatedKernel` whenever `kW` is jointly continuous. -/
theorem continuous_truncatedKernel {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q)
    {kW : truncatedJointSet xSeq N hq → truncatedJointSet xSeq N hq → ℝ}
    (hkWc : Continuous (uncurry kW)) :
    Continuous (uncurry (truncatedKernel xSeq N hq kW)) :=
  continuous_comp_kernel hkWc
    (((padIsometry N).continuous.comp (lipschitzWith_phiTrunc xSeq N hq).continuous).subtype_mk _)

/-- **Closed-form expression for truncated Taylor kernels**:
$k_t(x, y) = \sum_{n=0}^\infty a_n \left(\sum_{m=0}^{N-1} \frac{c_\varphi^2 d(x, x_m) d(y, x_m)}
{q^{2m}}\right)^n$. -/
theorem truncatedKernel_taylorKernel_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q) (a : ℕ → ℝ) (x y : X) :
    truncatedKernel xSeq N hq (taylorKernel (truncatedJointSet xSeq N hq) a) x y =
      ∑' n : ℕ, a n *
        (∑ m : Fin N,
          phiScale q ^ 2 * dist x (xSeq m) * dist y (xSeq m) / q ^ (2 * (m : ℕ))) ^ n := by
  rw [truncatedKernel_apply, taylorKernel_apply, inner_padIsometry_eq, inner_phiTrunc_eq]

/-- **Closed-form expression for truncated radial kernels**:
$k_t(x, y) = \int_0^\infty \exp\!\left(-s \sum_{n=0}^{N-1} \frac{c_\varphi^2 (d(x, x_n) -
d(y, x_n))^2}{q^{2n}}\right)\,d\mu(s)$. -/
theorem truncatedKernel_radialKernel_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q) (μ : Measure ℝ≥0) (x y : X) :
    truncatedKernel xSeq N hq (radialKernel (truncatedJointSet xSeq N hq) μ) x y =
      ∫ s : ℝ≥0,
        Real.exp (-(s : ℝ) * ∑ n : Fin N,
          phiScale q ^ 2 * (dist x (xSeq n) - dist y (xSeq n)) ^ 2 / q ^ (2 * (n : ℕ))) ∂μ := by
  rw [truncatedKernel_apply, radialKernel_apply, norm_padIsometry_sub_eq, norm_phiTrunc_sub_sq_eq]

/-- **Closed-form expression for truncated Gaussian (RBF) kernels**:
$k_t(x, y) = \exp\!\left(-\frac{1}{2\sigma^2} \sum_{n=0}^{N-1} \frac{c_\varphi^2 (d(x, x_n) -
d(y, x_n))^2}{q^{2n}}\right)$. -/
theorem truncatedKernel_gaussianKernel_eq {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q) (σ : ℝ) (x y : X) :
    truncatedKernel xSeq N hq (gaussianKernel (truncatedJointSet xSeq N hq) σ) x y =
      Real.exp (-(∑ n : Fin N,
        phiScale q ^ 2 * (dist x (xSeq n) - dist y (xSeq n)) ^ 2 / q ^ (2 * (n : ℕ))) /
          (2 * σ ^ 2)) := by
  rw [truncatedKernel_apply, gaussianKernel_apply, norm_padIsometry_sub_eq, norm_phiTrunc_sub_sq_eq]

/-- Universality of the exact pullback Taylor kernel on `X` associated with a countable metric
basis `xSeq` and `truncatedJointSet`. -/
theorem isUniversalContinuousKernel_exactTruncatedTaylor
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {xSeq : ℕ → X} (hb : IsMetricBasis xSeq) (N : ℕ) {q : ℝ} (hq : 1 < q)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hsum : Summable fun n : ℕ ↦ a n * (Metric.diam (Set.univ : Set X) ^ 2) ^ n) :
    IsUniversalContinuousKernel (fun x x' : X ↦
      taylorKernel (truncatedJointSet xSeq N hq) a
        ⟨ell2Embed xSeq hq x, ell2Embed_mem_truncatedJointSet xSeq N hq x⟩
        ⟨ell2Embed xSeq hq x', ell2Embed_mem_truncatedJointSet xSeq N hq x'⟩) := by
  let W := truncatedJointSet xSeq N hq
  have hW : IsCompact W := isCompact_truncatedJointSet xSeq N hq
  have hsumW := summable_setRadius_sq_of_summable_of_le hW Metric.diam_nonneg
    (setRadius_truncatedJointSet_le xSeq N hq) (fun n ↦ (ha n).le) hsum
  exact isUniversalContinuousKernel_pullback_ell2Embed hb hq hW
    (fun z hz ↦ by obtain ⟨x, rfl⟩ := hz; exact ell2Embed_mem_truncatedJointSet xSeq N hq x)
    (isUniversalContinuousKernel_taylorKernel_l2 hW ha hsumW)

/-- Universality of the exact pullback radial kernel on `X` associated with a countable metric
basis `xSeq` and `truncatedJointSet`. -/
theorem isUniversalContinuousKernel_exactTruncatedRadial
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {xSeq : ℕ → X} (hb : IsMetricBasis xSeq) (N : ℕ) {q : ℝ} (hq : 1 < q)
    {μ : Measure ℝ≥0} (hμ : IsRadialMeasure μ) :
    IsUniversalContinuousKernel (fun x x' : X ↦
      radialKernel (truncatedJointSet xSeq N hq) μ
        ⟨ell2Embed xSeq hq x, ell2Embed_mem_truncatedJointSet xSeq N hq x⟩
        ⟨ell2Embed xSeq hq x', ell2Embed_mem_truncatedJointSet xSeq N hq x'⟩) := by
  let W := truncatedJointSet xSeq N hq
  have hW : IsCompact W := isCompact_truncatedJointSet xSeq N hq
  exact isUniversalContinuousKernel_pullback_ell2Embed hb hq hW
    (fun z hz ↦ by obtain ⟨x, rfl⟩ := hz; exact ell2Embed_mem_truncatedJointSet xSeq N hq x)
    (isUniversalContinuousKernel_radialKernel_l2 hW hμ)

/-- Perturbation bound between exact and truncated Taylor pullback functions in `C(X, ℝ)`. -/
theorem norm_rkhsToContinuousMap_truncated_sub_le_taylor
    {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hsum' : Summable fun n : ℕ ↦
      (n : ℝ) * a n * (4 * Metric.diam (Set.univ : Set X) ^ 2) ^ (n - 1))
    (hkW : Matrix.PosSemidef (taylorKernel (truncatedJointSet xSeq N hq) a))
    (hkc : Continuous (uncurry fun x x' : X ↦
      taylorKernel (truncatedJointSet xSeq N hq) a
        ⟨ell2Embed xSeq hq x, ell2Embed_mem_truncatedJointSet xSeq N hq x⟩
        ⟨ell2Embed xSeq hq x', ell2Embed_mem_truncatedJointSet xSeq N hq x'⟩))
    (hkc_t : Continuous (uncurry fun x x' : X ↦
      taylorKernel (truncatedJointSet xSeq N hq) a
        ⟨padIsometry N (phiTrunc xSeq N q x),
          padIsometry_phiTrunc_mem_truncatedJointSet xSeq N hq x⟩
        ⟨padIsometry N (phiTrunc xSeq N q x'),
          padIsometry_phiTrunc_mem_truncatedJointSet xSeq N hq x'⟩))
    (hW : hkW.KolmogorovSpace) :
    let W := truncatedJointSet xSeq N hq
    let g_exact : X → W := fun x ↦
      ⟨ell2Embed xSeq hq x, ell2Embed_mem_truncatedJointSet xSeq N hq x⟩
    let g_t : X → W := fun x ↦
      ⟨padIsometry N (phiTrunc xSeq N q x),
        padIsometry_phiTrunc_mem_truncatedJointSet xSeq N hq x⟩
    ‖rkhsToContinuousMap (posSemidef_comp_kernel hkW g_exact) hkc
        (pullbackFeatureToMap hkW g_exact hW) -
      rkhsToContinuousMap (posSemidef_comp_kernel hkW g_t) hkc_t
        (pullbackFeatureToMap hkW g_t hW)‖ ≤
      (q ^ (-(N : ℝ) / 2) * Metric.diam (Set.univ : Set X) *
        Real.sqrt (2 * taylorDerivBound a (Metric.diam (Set.univ : Set X)))) * ‖hW‖ := by
  intro W g_exact g_t
  have hq0 : 0 < q := zero_lt_one.trans hq
  let D_X := Metric.diam (Set.univ : Set X)
  let C_K := taylorDerivBound a D_X
  have hC_nn : 0 ≤ C_K := taylorDerivBound_nonneg (fun n ↦ (ha n).le) hsum'
  let δ := q ^ (-(N : ℝ) / 2) * D_X * Real.sqrt (2 * C_K)
  have hδ0 : 0 ≤ δ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hq0.le _) Metric.diam_nonneg) (Real.sqrt_nonneg _)
  have hbound : ∀ x : X,
      ‖hkW.kolmogorovFeature (g_exact x) - hkW.kolmogorovFeature (g_t x)‖ ≤ δ := by
    intro x
    calc
      ‖hkW.kolmogorovFeature (g_exact x) - hkW.kolmogorovFeature (g_t x)‖
          ≤ Real.sqrt (2 * D_X * C_K) *
              ‖(g_exact x : lp (fun _ : ℕ ↦ ℝ) 2) - (g_t x : lp (fun _ : ℕ ↦ ℝ) 2)‖ ^
                ((1 : ℝ) / 2) :=
            norm_kolmogorovFeature_taylorKernel_sub_le
              (isCompact_truncatedJointSet xSeq N hq) Metric.diam_nonneg
              (setRadius_truncatedJointSet_le xSeq N hq) ha hsum' hkW
              (g_exact x) (g_t x)
      _ ≤ Real.sqrt (2 * D_X * C_K) * (D_X / q ^ N) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _)
                (norm_ell2Embed_sub_padIsometry_phiTrunc_le xSeq N hq x) (by norm_num))
              (Real.sqrt_nonneg _)
      _ = δ := rpow_half_mul_sqrt_diam_eq D_X q N Metric.diam_nonneg hq C_K hC_nn
  exact (norm_rkhsToContinuousMap_pullbackFeatureToMap_sub_le_of_forall
    hkW g_exact g_t hkc hkc_t hW hδ0 hbound).trans_eq (mul_comm _ _)

/-- Perturbation bound between exact and truncated radial pullback functions in `C(X, ℝ)`. -/
theorem norm_rkhsToContinuousMap_truncated_sub_le_radial
    {X : Type*} [MetricSpace X] [CompactSpace X]
    (xSeq : ℕ → X) (N : ℕ) {q : ℝ} (hq : 1 < q)
    {μ : Measure ℝ≥0} (hμ : IsRadialMeasure μ)
    (hμ_int : Integrable (fun s : ℝ≥0 ↦ (s : ℝ)) μ)
    (hkW : Matrix.PosSemidef (radialKernel (truncatedJointSet xSeq N hq) μ))
    (hkc : Continuous (uncurry fun x x' : X ↦
      radialKernel (truncatedJointSet xSeq N hq) μ
        ⟨ell2Embed xSeq hq x, ell2Embed_mem_truncatedJointSet xSeq N hq x⟩
        ⟨ell2Embed xSeq hq x', ell2Embed_mem_truncatedJointSet xSeq N hq x'⟩))
    (hkc_t : Continuous (uncurry fun x x' : X ↦
      radialKernel (truncatedJointSet xSeq N hq) μ
        ⟨padIsometry N (phiTrunc xSeq N q x),
          padIsometry_phiTrunc_mem_truncatedJointSet xSeq N hq x⟩
        ⟨padIsometry N (phiTrunc xSeq N q x'),
          padIsometry_phiTrunc_mem_truncatedJointSet xSeq N hq x'⟩))
    (hW : hkW.KolmogorovSpace) :
    let W := truncatedJointSet xSeq N hq
    let g_exact : X → W := fun x ↦
      ⟨ell2Embed xSeq hq x, ell2Embed_mem_truncatedJointSet xSeq N hq x⟩
    let g_t : X → W := fun x ↦
      ⟨padIsometry N (phiTrunc xSeq N q x),
        padIsometry_phiTrunc_mem_truncatedJointSet xSeq N hq x⟩
    ‖rkhsToContinuousMap (posSemidef_comp_kernel hkW g_exact) hkc
        (pullbackFeatureToMap hkW g_exact hW) -
      rkhsToContinuousMap (posSemidef_comp_kernel hkW g_t) hkc_t
        (pullbackFeatureToMap hkW g_t hW)‖ ≤
      (q ^ (-(N : ℝ)) * Metric.diam (Set.univ : Set X) *
        Real.sqrt (2 * radialDerivBound μ (Metric.diam (Set.univ : Set X)))) * ‖hW‖ := by
  intro W g_exact g_t
  have hq0 : 0 < q := zero_lt_one.trans hq
  let D_X := Metric.diam (Set.univ : Set X)
  let C_K := radialDerivBound μ D_X
  let δ := q ^ (-(N : ℝ)) * D_X * Real.sqrt (2 * C_K)
  have hδ0 : 0 ≤ δ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hq0.le _) Metric.diam_nonneg) (Real.sqrt_nonneg _)
  have hbound : ∀ x : X,
      ‖hkW.kolmogorovFeature (g_exact x) - hkW.kolmogorovFeature (g_t x)‖ ≤ δ := by
    intro x
    calc
      ‖hkW.kolmogorovFeature (g_exact x) - hkW.kolmogorovFeature (g_t x)‖
          ≤ Real.sqrt (2 * C_K) *
              ‖(g_exact x : lp (fun _ : ℕ ↦ ℝ) 2) - (g_t x : lp (fun _ : ℕ ↦ ℝ) 2)‖ :=
            norm_kolmogorovFeature_radialKernel_sub_le
              (isCompact_truncatedJointSet xSeq N hq) Metric.diam_nonneg
              (diam_truncatedJointSet_le xSeq N hq) hμ hμ_int hkW
              (g_exact x) (g_t x)
      _ ≤ Real.sqrt (2 * C_K) * (D_X / q ^ N) :=
            mul_le_mul_of_nonneg_left
              (norm_ell2Embed_sub_padIsometry_phiTrunc_le xSeq N hq x) (Real.sqrt_nonneg _)
      _ = δ := by
            dsimp [δ]
            rw [← Real.rpow_natCast q N, Real.rpow_neg hq0.le, div_eq_mul_inv]
            ring
  exact (norm_rkhsToContinuousMap_pullbackFeatureToMap_sub_le_of_forall
    hkW g_exact g_t hkc hkc_t hW hδ0 hbound).trans_eq (mul_comm _ _)

/-- **Theorem 17 (Taylor kernel case)**: for any `ε > 0` and `f ∈ C(X, ℝ)`, there exists `h_t` in
the canonical RKHS of the truncated Taylor kernel `truncatedKernel xSeq N hq (taylorKernel W a)`
such that `‖f - rkhsToContinuousMap _ hkc_t h_t‖ ≤ ε + q ^ (-N / 2) * diam(X) *
√(2 * taylorDerivBound a (diam(X))) * ‖minNormApprox hk hε f‖`. -/
theorem approx_univ_truncatedKernel_taylor
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {xSeq : ℕ → X} (N : ℕ) {q : ℝ} (hq : 1 < q)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hsum' : Summable fun n : ℕ ↦
      (n : ℝ) * a n * (4 * Metric.diam (Set.univ : Set X) ^ 2) ^ (n - 1))
    (hk : IsUniversalContinuousKernel (fun x x' : X ↦
      taylorKernel (truncatedJointSet xSeq N hq) a
        ⟨ell2Embed xSeq hq x, ell2Embed_mem_truncatedJointSet xSeq N hq x⟩
        ⟨ell2Embed xSeq hq x', ell2Embed_mem_truncatedJointSet xSeq N hq x'⟩))
    (hkc_t : Continuous (uncurry (truncatedKernel xSeq N hq
      (taylorKernel (truncatedJointSet xSeq N hq) a))))
    {ε : ℝ} (hε : 0 < ε) (f : C(X, ℝ)) :
    let W := truncatedJointSet xSeq N hq
    let hkW : Matrix.PosSemidef (taylorKernel W a) :=
      (isUniversalContinuousKernel_taylorKernel_l2
        (isCompact_truncatedJointSet xSeq N hq) ha
        (summable_setRadius_sq_of_summable_deriv
          (isCompact_truncatedJointSet xSeq N hq) Metric.diam_nonneg
          (setRadius_truncatedJointSet_le xSeq N hq)
          (fun n ↦ (ha n).le) hsum')).posSemidef
    ∃ h_t : (posSemidef_truncatedKernel xSeq N hq hkW).KolmogorovSpace,
      ‖f - rkhsToContinuousMap (posSemidef_truncatedKernel xSeq N hq hkW) hkc_t h_t‖ ≤
        ε + (q ^ (-(N : ℝ) / 2) * Metric.diam (Set.univ : Set X) *
          Real.sqrt (2 * taylorDerivBound a (Metric.diam (Set.univ : Set X)))) *
          ‖minNormApprox hk hε f‖ := by
  intro W hkW
  let g_exact : X → W := exactTruncatedMap xSeq N hq
  let g_t : X → W := approxTruncatedMap xSeq N hq
  have hΦ_inner : ∀ x x' : X,
      ⟪pullbackFeatureMap hkW g_exact x, pullbackFeatureMap hkW g_exact x'⟫_ℝ =
        taylorKernel W a (g_exact x) (g_exact x') :=
    inner_pullbackFeatureMap_eq hkW g_exact
  let hW_star := minNormFeatureApprox hk (pullbackFeatureMap hkW g_exact) hΦ_inner hε f
  let h_t := pullbackFeatureToMap hkW g_t hW_star
  refine ⟨h_t, ?_⟩
  have h1 := minNormFeatureApprox_norm_sub_le hk (pullbackFeatureMap hkW g_exact) hΦ_inner hε f
  have h2 := norm_rkhsToContinuousMap_truncated_sub_le_taylor
    xSeq N hq ha hsum' hkW hk.continuous hkc_t hW_star
  have hnorm_eq : ‖hW_star‖ = ‖minNormApprox hk hε f‖ :=
    norm_minNormFeatureApprox_eq_norm_minNormApprox
      hk (pullbackFeatureMap hkW g_exact) hΦ_inner hε f
  rw [← hnorm_eq]
  exact norm_sub_rkhsToContinuousMap_pullback_le hkW g_exact g_t hk.continuous hkc_t f hW_star
    h1 h2

/-- Tolerance-indexed approximate universality of the truncated Taylor kernel (Theorem 17). -/
theorem isTolApproxUniversalContinuousKernel_truncatedKernel_taylor
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {xSeq : ℕ → X} (N : ℕ) {q : ℝ} (hq : 1 < q)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hsum' : Summable fun n : ℕ ↦
      (n : ℝ) * a n * (4 * Metric.diam (Set.univ : Set X) ^ 2) ^ (n - 1))
    (hk : IsUniversalContinuousKernel (fun x x' : X ↦
      taylorKernel (truncatedJointSet xSeq N hq) a
        ⟨ell2Embed xSeq hq x, ell2Embed_mem_truncatedJointSet xSeq N hq x⟩
        ⟨ell2Embed xSeq hq x', ell2Embed_mem_truncatedJointSet xSeq N hq x'⟩)) :
    IsTolApproxUniversalContinuousKernel
      (truncatedKernel xSeq N hq (taylorKernel (truncatedJointSet xSeq N hq) a))
      (fun ε f ↦
        if hε : 0 < ε then
          (q ^ (-(N : ℝ) / 2) * Metric.diam (Set.univ : Set X) *
            Real.sqrt (2 * taylorDerivBound a (Metric.diam (Set.univ : Set X)))) *
            ‖minNormApprox hk hε f‖
        else 0) := by
  let W := truncatedJointSet xSeq N hq
  have hW : IsCompact W := isCompact_truncatedJointSet xSeq N hq
  have htaylorW := isUniversalContinuousKernel_taylorKernel_l2 hW ha
    (summable_setRadius_sq_of_summable_deriv hW Metric.diam_nonneg
      (setRadius_truncatedJointSet_le xSeq N hq) (fun n ↦ (ha n).le) hsum')
  have hkc_t : Continuous (uncurry (truncatedKernel xSeq N hq (taylorKernel W a))) :=
    continuous_truncatedKernel xSeq N hq htaylorW.continuous
  rw [isTolApproxUniversalContinuousKernel_def]
  refine ⟨posSemidef_truncatedKernel xSeq N hq htaylorW.posSemidef, hkc_t, ?_⟩
  intro ε hε f
  obtain ⟨h_t, hh_t⟩ := approx_univ_truncatedKernel_taylor N hq ha hsum' hk hkc_t hε f
  exact ⟨h_t, by rwa [dite_eq_left hε]⟩

/-- **Theorem 17 (radial kernel case)**: for any `ε > 0` and `f ∈ C(X, ℝ)`, there exists `h_t` in
the canonical RKHS of the truncated radial kernel `truncatedKernel xSeq N hq (radialKernel W μ)`
such that `‖f - rkhsToContinuousMap _ hkc_t h_t‖ ≤ ε + q ^ (-N) * diam(X) *
√(2 * radialDerivBound μ (diam(X))) * ‖minNormApprox hk hε f‖`. -/
theorem approx_univ_truncatedKernel_radial
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {xSeq : ℕ → X} (N : ℕ) {q : ℝ} (hq : 1 < q)
    {μ : Measure ℝ≥0} (hμ : IsRadialMeasure μ)
    (hμ_int : Integrable (fun s : ℝ≥0 ↦ (s : ℝ)) μ)
    (hk : IsUniversalContinuousKernel (fun x x' : X ↦
      radialKernel (truncatedJointSet xSeq N hq) μ
        ⟨ell2Embed xSeq hq x, ell2Embed_mem_truncatedJointSet xSeq N hq x⟩
        ⟨ell2Embed xSeq hq x', ell2Embed_mem_truncatedJointSet xSeq N hq x'⟩))
    (hkc_t : Continuous (uncurry (truncatedKernel xSeq N hq
      (radialKernel (truncatedJointSet xSeq N hq) μ))))
    {ε : ℝ} (hε : 0 < ε) (f : C(X, ℝ)) :
    let W := truncatedJointSet xSeq N hq
    let hkW : Matrix.PosSemidef (radialKernel W μ) :=
      (isUniversalContinuousKernel_radialKernel_l2
        (isCompact_truncatedJointSet xSeq N hq) hμ).posSemidef
    ∃ h_t : (posSemidef_truncatedKernel xSeq N hq hkW).KolmogorovSpace,
      ‖f - rkhsToContinuousMap (posSemidef_truncatedKernel xSeq N hq hkW) hkc_t h_t‖ ≤
        ε + (q ^ (-(N : ℝ)) * Metric.diam (Set.univ : Set X) *
          Real.sqrt (2 * radialDerivBound μ (Metric.diam (Set.univ : Set X)))) *
          ‖minNormApprox hk hε f‖ := by
  intro W hkW
  let g_exact : X → W := exactTruncatedMap xSeq N hq
  let g_t : X → W := approxTruncatedMap xSeq N hq
  have hΦ_inner : ∀ x x' : X,
      ⟪pullbackFeatureMap hkW g_exact x, pullbackFeatureMap hkW g_exact x'⟫_ℝ =
        radialKernel W μ (g_exact x) (g_exact x') :=
    inner_pullbackFeatureMap_eq hkW g_exact
  let hW_star := minNormFeatureApprox hk (pullbackFeatureMap hkW g_exact) hΦ_inner hε f
  let h_t := pullbackFeatureToMap hkW g_t hW_star
  refine ⟨h_t, ?_⟩
  have h1 := minNormFeatureApprox_norm_sub_le hk (pullbackFeatureMap hkW g_exact) hΦ_inner hε f
  have h2 := norm_rkhsToContinuousMap_truncated_sub_le_radial
    xSeq N hq hμ hμ_int hkW hk.continuous hkc_t hW_star
  have hnorm_eq : ‖hW_star‖ = ‖minNormApprox hk hε f‖ :=
    norm_minNormFeatureApprox_eq_norm_minNormApprox
      hk (pullbackFeatureMap hkW g_exact) hΦ_inner hε f
  rw [← hnorm_eq]
  exact norm_sub_rkhsToContinuousMap_pullback_le hkW g_exact g_t hk.continuous hkc_t f hW_star
    h1 h2

/-- Tolerance-indexed approximate universality of the truncated radial kernel (Theorem 17). -/
theorem isTolApproxUniversalContinuousKernel_truncatedKernel_radial
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {xSeq : ℕ → X} (N : ℕ) {q : ℝ} (hq : 1 < q)
    {μ : Measure ℝ≥0} (hμ : IsRadialMeasure μ)
    (hμ_int : Integrable (fun s : ℝ≥0 ↦ (s : ℝ)) μ)
    (hk : IsUniversalContinuousKernel (fun x x' : X ↦
      radialKernel (truncatedJointSet xSeq N hq) μ
        ⟨ell2Embed xSeq hq x, ell2Embed_mem_truncatedJointSet xSeq N hq x⟩
        ⟨ell2Embed xSeq hq x', ell2Embed_mem_truncatedJointSet xSeq N hq x'⟩)) :
    IsTolApproxUniversalContinuousKernel
      (truncatedKernel xSeq N hq (radialKernel (truncatedJointSet xSeq N hq) μ))
      (fun ε f ↦
        if hε : 0 < ε then
          (q ^ (-(N : ℝ)) * Metric.diam (Set.univ : Set X) *
            Real.sqrt (2 * radialDerivBound μ (Metric.diam (Set.univ : Set X)))) *
            ‖minNormApprox hk hε f‖
        else 0) := by
  let W := truncatedJointSet xSeq N hq
  have hW : IsCompact W := isCompact_truncatedJointSet xSeq N hq
  have hradW := isUniversalContinuousKernel_radialKernel_l2 hW hμ
  have hkc_t : Continuous (uncurry (truncatedKernel xSeq N hq (radialKernel W μ))) :=
    continuous_truncatedKernel xSeq N hq hradW.continuous
  rw [isTolApproxUniversalContinuousKernel_def]
  refine ⟨posSemidef_truncatedKernel xSeq N hq hradW.posSemidef, hkc_t, ?_⟩
  intro ε hε f
  obtain ⟨h_t, hh_t⟩ := approx_univ_truncatedKernel_radial N hq hμ hμ_int hk hkc_t hε f
  exact ⟨h_t, by rwa [dite_eq_left hε]⟩

/-- Truncation order `2 ≤ N` specialization of `approx_univ_truncatedKernel_taylor`
(Theorem 17 with $N \ge 2$), bounding the error factor by $q^{-1} \mathrm{diam}(\mathcal{X})
\sqrt{2 C_{K'}}$. -/
theorem approx_univ_truncatedKernel_taylor_of_two_le
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {xSeq : ℕ → X} {N : ℕ} (hN : 2 ≤ N) {q : ℝ} (hq : 1 < q)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hsum' : Summable fun n : ℕ ↦
      (n : ℝ) * a n * (4 * Metric.diam (Set.univ : Set X) ^ 2) ^ (n - 1))
    (hk : IsUniversalContinuousKernel (fun x x' : X ↦
      taylorKernel (truncatedJointSet xSeq N hq) a
        ⟨ell2Embed xSeq hq x, ell2Embed_mem_truncatedJointSet xSeq N hq x⟩
        ⟨ell2Embed xSeq hq x', ell2Embed_mem_truncatedJointSet xSeq N hq x'⟩))
    (hkc_t : Continuous (uncurry (truncatedKernel xSeq N hq
      (taylorKernel (truncatedJointSet xSeq N hq) a))))
    {ε : ℝ} (hε : 0 < ε) (f : C(X, ℝ)) :
    let W := truncatedJointSet xSeq N hq
    let hkW : Matrix.PosSemidef (taylorKernel W a) :=
      (isUniversalContinuousKernel_taylorKernel_l2
        (isCompact_truncatedJointSet xSeq N hq) ha
        (summable_setRadius_sq_of_summable_deriv
          (isCompact_truncatedJointSet xSeq N hq) Metric.diam_nonneg
          (setRadius_truncatedJointSet_le xSeq N hq)
          (fun n ↦ (ha n).le) hsum')).posSemidef
    ∃ h_t : (posSemidef_truncatedKernel xSeq N hq hkW).KolmogorovSpace,
      ‖f - rkhsToContinuousMap (posSemidef_truncatedKernel xSeq N hq hkW) hkc_t h_t‖ ≤
        ε + (q ^ (-1 : ℝ) * Metric.diam (Set.univ : Set X) *
          Real.sqrt (2 * taylorDerivBound a (Metric.diam (Set.univ : Set X)))) *
          ‖minNormApprox hk hε f‖ := by
  obtain ⟨h_t, hh_t⟩ := approx_univ_truncatedKernel_taylor N hq ha hsum' hk hkc_t hε f
  refine ⟨h_t, hh_t.trans ?_⟩
  have hN_cast : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hpow : q ^ (-(N : ℝ) / 2) ≤ q ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
  gcongr

/-- Truncation order `2 ≤ N` specialization of `approx_univ_truncatedKernel_radial`
(Theorem 17 with $N \ge 2$), bounding the error factor by $q^{-2} \mathrm{diam}(\mathcal{X})
\sqrt{2 C_{K'}}$. -/
theorem approx_univ_truncatedKernel_radial_of_two_le
    {X : Type*} [MetricSpace X] [CompactSpace X]
    {xSeq : ℕ → X} {N : ℕ} (hN : 2 ≤ N) {q : ℝ} (hq : 1 < q)
    {μ : Measure ℝ≥0} (hμ : IsRadialMeasure μ)
    (hμ_int : Integrable (fun s : ℝ≥0 ↦ (s : ℝ)) μ)
    (hk : IsUniversalContinuousKernel (fun x x' : X ↦
      radialKernel (truncatedJointSet xSeq N hq) μ
        ⟨ell2Embed xSeq hq x, ell2Embed_mem_truncatedJointSet xSeq N hq x⟩
        ⟨ell2Embed xSeq hq x', ell2Embed_mem_truncatedJointSet xSeq N hq x'⟩))
    (hkc_t : Continuous (uncurry (truncatedKernel xSeq N hq
      (radialKernel (truncatedJointSet xSeq N hq) μ))))
    {ε : ℝ} (hε : 0 < ε) (f : C(X, ℝ)) :
    let W := truncatedJointSet xSeq N hq
    let hkW : Matrix.PosSemidef (radialKernel W μ) :=
      (isUniversalContinuousKernel_radialKernel_l2
        (isCompact_truncatedJointSet xSeq N hq) hμ).posSemidef
    ∃ h_t : (posSemidef_truncatedKernel xSeq N hq hkW).KolmogorovSpace,
      ‖f - rkhsToContinuousMap (posSemidef_truncatedKernel xSeq N hq hkW) hkc_t h_t‖ ≤
        ε + (q ^ (-2 : ℝ) * Metric.diam (Set.univ : Set X) *
          Real.sqrt (2 * radialDerivBound μ (Metric.diam (Set.univ : Set X)))) *
          ‖minNormApprox hk hε f‖ := by
  obtain ⟨h_t, hh_t⟩ := approx_univ_truncatedKernel_radial N hq hμ hμ_int hk hkc_t hε f
  refine ⟨h_t, hh_t.trans ?_⟩
  have hN_cast : (2 : ℝ) ≤ (N : ℝ) := Nat.ofNat_le_cast.mpr hN
  have hpow : q ^ (-(N : ℝ)) ≤ q ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
  gcongr

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

/-- Intended-domain instantiation on `[0, 1]` with `J = 2`, endpoint cover `y = ![0, 1]`,
covering radius `η = 1 / 2`, decay rate `q = 5 / 4`, truncation order `N = 2`, and Gaussian
measure `gaussianMeasure 1` (`σ = 1`), showing that all hypotheses of Theorems 15 and 17 hold
jointly on a concrete compact metric space. -/
theorem unitIntervalGaussianApproxUnivWitness :
    let X := Set.Icc (0 : ℝ) 1
    let y : Fin 2 → X :=
      ![⟨0, Set.left_mem_Icc.mpr zero_le_one⟩, ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩]
    ∃ (xSeq : ℕ → X) (β : ℕ → Fin 2)
      (hβ : ∀ j : Fin 2,
        (∑' n : ℕ, if β n = j then 1 / ((5 / 4 : ℝ)) ^ (2 * n) else 0) =
          (1 / (2 : ℝ)) * (((5 / 4 : ℝ)) ^ 2 / (((5 / 4 : ℝ)) ^ 2 - 1))),
      IsEtaCover y (1 / 2) ∧
      IsMetricBasis xSeq ∧
      (∀ (n : ℕ) (j : Fin 2), dist (xSeq n) (y (β n)) ≤ dist (xSeq n) (y j)) ∧
      IsRadialMeasure (gaussianMeasure 1) ∧
      Integrable (fun s : ℝ≥0 ↦ (s : ℝ)) (gaussianMeasure 1) ∧
      (∃ hk_disc : IsUniversalContinuousKernel (fun x x' : X ↦
          radialKernel
            (discretizedJointSet (by norm_num : 0 < 2) y xSeq
              (by norm_num : (1 : ℝ) < 5 / 4) β hβ)
            (gaussianMeasure 1)
            ⟨ell2Embed xSeq (by norm_num : (1 : ℝ) < 5 / 4) x,
              ell2Embed_mem_discretizedJointSet _ y xSeq _ β hβ x⟩
            ⟨ell2Embed xSeq (by norm_num : (1 : ℝ) < 5 / 4) x',
              ell2Embed_mem_discretizedJointSet _ y xSeq _ β hβ x'⟩),
        IsTolApproxUniversalContinuousKernel
          (discretizedKernel (by norm_num : 0 < 2) y xSeq (by norm_num : (1 : ℝ) < 5 / 4) β hβ
            (radialKernel
              (discretizedJointSet (by norm_num : 0 < 2) y xSeq
                (by norm_num : (1 : ℝ) < 5 / 4) β hβ)
              (gaussianMeasure 1)))
          (fun ε f ↦
            if hε : 0 < ε then
              ((1 / 2 : ℝ) *
                Real.sqrt
                  (2 * radialDerivBound (gaussianMeasure 1) (Metric.diam (Set.univ : Set X)))) *
                ‖minNormApprox hk_disc hε f‖
            else 0)) ∧
      (∃ hk_trunc : IsUniversalContinuousKernel (fun x x' : X ↦
          radialKernel
            (truncatedJointSet xSeq 2 (by norm_num : (1 : ℝ) < 5 / 4))
            (gaussianMeasure 1)
            ⟨ell2Embed xSeq (by norm_num : (1 : ℝ) < 5 / 4) x,
              ell2Embed_mem_truncatedJointSet xSeq 2 _ x⟩
            ⟨ell2Embed xSeq (by norm_num : (1 : ℝ) < 5 / 4) x',
              ell2Embed_mem_truncatedJointSet xSeq 2 _ x'⟩),
        IsTolApproxUniversalContinuousKernel
          (truncatedKernel xSeq 2 (by norm_num : (1 : ℝ) < 5 / 4)
            (radialKernel
              (truncatedJointSet xSeq 2 (by norm_num : (1 : ℝ) < 5 / 4))
              (gaussianMeasure 1)))
          (fun ε f ↦
            if hε : 0 < ε then
              (((5 / 4 : ℝ)) ^ (-(2 : ℝ)) * Metric.diam (Set.univ : Set X) *
                Real.sqrt
                  (2 * radialDerivBound (gaussianMeasure 1) (Metric.diam (Set.univ : Set X)))) *
                ‖minNormApprox hk_trunc hε f‖
            else 0)) := by
  intro X y
  have : CompactSpace X := isCompact_iff_compactSpace.mp isCompact_Icc
  have hy_inj : Function.Injective y := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · have h01 : (0 : ℝ) = 1 := congrArg Subtype.val hij
      norm_num at h01
    · have h10 : (1 : ℝ) = 0 := congrArg Subtype.val hij
      norm_num at h10
    · rfl
  have hcov : IsEtaCover y (1 / 2) := by
    rw [isEtaCover_def]
    refine ⟨hy_inj, fun x ↦ ?_⟩
    by_cases hx : (x : ℝ) ≤ 1 / 2
    · refine ⟨0, ?_⟩
      change |(x : ℝ) - 0| ≤ 1 / 2
      rw [sub_zero, abs_of_nonneg x.2.1]
      exact hx
    · refine ⟨1, ?_⟩
      change |(x : ℝ) - 1| ≤ 1 / 2
      rw [abs_of_nonpos (by linarith [x.2.2])]
      linarith
  have hqJ : (5 / 4 : ℝ) < Real.sqrt (1 + 1 / ((2 : ℝ) - 1)) := by
    rw [show (1 : ℝ) + 1 / ((2 : ℝ) - 1) = 2 by norm_num, Real.lt_sqrt (by norm_num)]
    norm_num
  obtain ⟨xSeq, β, hb, _, hnear, hβ⟩ :=
    exists_adapted_basis (by norm_num : 2 ≤ 2) hy_inj (by norm_num : (1 : ℝ) < 5 / 4) hqJ
  have hμ : IsRadialMeasure (gaussianMeasure 1) :=
    isRadialMeasure_gaussianMeasure (by norm_num : (1 : ℝ) ≠ 0)
  have hμ_int : Integrable (fun s : ℝ≥0 ↦ (s : ℝ)) (gaussianMeasure 1) := by
    rw [gaussianMeasure_def]
    exact integrable_dirac (by simp)
  have hk_disc :=
    isUniversalContinuousKernel_exactDiscretizedRadial (by norm_num : 0 < 2) y hb
      (by norm_num : (1 : ℝ) < 5 / 4) β hβ hμ
  have hk_trunc :=
    isUniversalContinuousKernel_exactTruncatedRadial hb 2 (by norm_num : (1 : ℝ) < 5 / 4) hμ
  exact ⟨xSeq, β, hβ, hcov, hb, hnear, hμ, hμ_int,
    ⟨hk_disc, isTolApproxUniversalContinuousKernel_discretizedKernel_radial
      (by norm_num : 0 < 2) hcov (by norm_num : (1 : ℝ) < 5 / 4) hnear hβ hμ hμ_int hk_disc⟩,
    ⟨hk_trunc, isTolApproxUniversalContinuousKernel_truncatedKernel_radial
      2 (by norm_num : (1 : ℝ) < 5 / 4) hμ hμ_int hk_trunc⟩⟩

end Papers.arxiv_2506_03661

end

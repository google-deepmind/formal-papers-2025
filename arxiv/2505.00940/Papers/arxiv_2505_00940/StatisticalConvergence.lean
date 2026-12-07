module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Wang, Molei Liu, Jing Lei, Francis
   Bach, Zijian Guo, "StablePCA: Distributionally Robust Learning of Shared Representations from
   Multi-Source Data", arXiv:2505.00940 (v3), https://arxiv.org/abs/2505.00940. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00940.FantopeCurvature
public import Papers.arxiv_2505_00940.FantopeTightness
public import Papers.arxiv_2505_00940.MirrorProxStablePCA
public import Papers.arxiv_2505_00940.SubgaussianCovConcentration

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Statistical Convergence of Algorithm 1 for Relaxed and Original StablePCA

This module formalizes the finite-sample statistical convergence theory from Sections 4, 5, 6, and
Appendices B.3–B.4, B.6–B.7, C.5 of Wang, Liu, Lei, Bach, and Guo (`arXiv:2505.00940v3`) on top
of the Fantope curvature and nuclear-Frobenius bounds in `FantopeCurvature.lean`:

1. **Automatic sub-Gaussian scale lower bound and weighted-covariance operator norm**:
   `SubgaussianSourceSamples.maxSourceOpNorm_le_sigma_sq_mul`,
   `SubgaussianSourceSamples.one_le_sigma_sq_of_maxSourceOpNorm_pos`, and
   `spectralNorm_weightedCov_le_maxSourceOpNorm`, ensuring
   `maxSourceOpNorm (empiricalSourceCov X ω)` is absorbed into `C * σ ^ 2 * maxSourceOpNorm Sigma`
   on the concentration event.
2. **Deterministic single-event bridges and high-probability statistical guarantees**:
   - Repaired Theorem 2 (`\label{thm: new conv}`): `exists_const_subgaussian_opt_gap`,
   - Repaired Theorem 3 (`\label{thm: global conv rates alg}`):
     `exists_const_subgaussian_proj_opt_gap`,
   - Repaired Theorem 5 (`\label{thm: conv for tau}`): `exists_const_subgaussian_cert_sq_le`,
   - Repaired Theorem 6 (`\label{thm: point convergence}`):
     `exists_const_subgaussian_proj_point_conv`,
   - Equation (23) (`\label{eq: conv rate of obj original stablepca}`):
     `exists_const_subgaussian_original_opt_gap_fourth_root`.

## Main declarations

- `Papers.«arxiv-2505.00940».SubgaussianSourceSamples.maxSourceOpNorm_le_sigma_sq_mul`,
  `Papers.«arxiv-2505.00940».SubgaussianSourceSamples.one_le_sigma_sq_of_maxSourceOpNorm_pos`:
  automatic sub-Gaussian scale lower bound.
- `Papers.«arxiv-2505.00940».spectralNorm_weightedCov_le_maxSourceOpNorm`,
  `Papers.«arxiv-2505.00940».abs_worstCaseExplainedVar_sub_right_le`: weighted covariance
  `Matrix.spectralNorm` bound and objective perturbation helper.
- `Papers.«arxiv-2505.00940».stablePca_opt_and_proj_gap_of_concentration`,
  `Papers.«arxiv-2505.00940».stablePca_eigengap_conv_of_saddle_gap`: deterministic single-event
  statistical convergence bridges.
- `Papers.«arxiv-2505.00940».exists_const_subgaussian_opt_gap`: repaired Theorem 2
  (`\label{thm: new conv}`).
- `Papers.«arxiv-2505.00940».exists_const_subgaussian_proj_opt_gap`: repaired Theorem 3
  (`\label{thm: global conv rates alg}`).
- `Papers.«arxiv-2505.00940».exists_const_subgaussian_cert_sq_le`: repaired Theorem 5
  (`\label{thm: conv for tau}`).
- `Papers.«arxiv-2505.00940».exists_const_subgaussian_proj_point_conv`: repaired Theorem 6
  (`\label{thm: point convergence}`).
- `Papers.«arxiv-2505.00940».exists_const_subgaussian_original_opt_gap_fourth_root`: Equation (23)
  (`\label{eq: conv rate of obj original stablepca}`).

## Source correspondence

- `main.tex` (`arXiv:2505.00940v3`):
  - Section 4 (`\label{thm: new conv}`, lines 737–756) & Appendix B.3 (`2042–2139`):
    `exists_const_subgaussian_opt_gap`.
  - Section 4.1 (`\label{thm: global conv rates alg}`, lines 764–783) & Appendix B.4 (`2140–2166`):
    `exists_const_subgaussian_proj_opt_gap`.
  - Section 5 (`\label{thm: conv for tau}`, lines 875–883;
    `\label{eq: conv rate of obj original stablepca}`, lines 885–895), Appendix A.2.3
    (`\label{thm: point convergence}`, lines 1327–1335), and Appendix B.6–B.7 (`2241–2389`):
    `exists_const_subgaussian_cert_sq_le`, `exists_const_subgaussian_proj_point_conv`,
    `exists_const_subgaussian_original_opt_gap_fourth_root`.

## Formalization notes

In `arXiv:2505.00940v3`:
1. The step-size display for Theorem 1 (`\label{thm: conv rates alg}`) places $\log(d/k)$ in the
   denominator rather than the numerator; Theorems 2, 3, 5, 6, and Equation (23) use the repaired
   numerator $\log(d/k)$ step sizes from `MirrorProxStablePCA.lean`.
2. Condition 1 (`\label{cond: subgauss}`) and the derived concentration bounds omit the $\sigma^2$
   variance-proxy scaling (so $\sigma^2$ in Theorems 2, 3, 6, $\sigma^6$ in Theorem 5, and
   $\sigma^3$ in Equation (23) are restored consistently from `SubgaussianCovConcentration.lean`).
3. Equation (23) suppresses $\sigma^3 \sqrt{\rho_{\max}^3 / \delta^*} k$ and replaces
   $k \log(d/k) \log L$ by $\log d$ inside $\lesssim$; the exact explicit prefactor is proved in
   `exists_const_subgaussian_original_opt_gap_fourth_root`.
-/

public section

namespace Papers.arxiv_2505_00940

open Finset MeasureTheory Real Set
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Sub-Gaussian Scale Lower Bound and Perturbation Helpers -/

section SubgaussianScaleAndHelpers

/-- Under `SubgaussianSourceSamples μ n X Sigma σ` with `∀ l, 0 < n l`,
`maxSourceOpNorm Sigma ≤ σ ^ 2 * maxSourceOpNorm Sigma`. -/
theorem SubgaussianSourceSamples.maxSourceOpNorm_le_sigma_sq_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {L d : ℕ} {n : Fin L → ℕ}
    {X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ}
    {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} {σ : ℝ}
    (h : SubgaussianSourceSamples μ n X Sigma σ) (hn : ∀ l : Fin L, 0 < n l) :
    maxSourceOpNorm Sigma ≤ σ ^ 2 * maxSourceOpNorm Sigma := by
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [maxSourceOpNorm_def]
  · have _ : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
    rw [maxSourceOpNorm_def]
    refine ciSup_le fun l ↦ ?_
    exact (h.spectralNorm_le_sigma_sq_mul l (hn l)).trans
      (mul_le_mul_of_nonneg_left (spectralNorm_le_maxSourceOpNorm Sigma l) (sq_nonneg σ))

/-- Automatic lower bound on the sub-Gaussian scale factor `σ`: whenever `0 < maxSourceOpNorm Sigma`
and all sample sizes are positive, `1 ≤ σ ^ 2` (and hence `1 ≤ 2 * σ ^ 2`). -/
theorem SubgaussianSourceSamples.one_le_sigma_sq_of_maxSourceOpNorm_pos {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {L d : ℕ} {n : Fin L → ℕ}
    {X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ}
    {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} {σ : ℝ}
    (h : SubgaussianSourceSamples μ n X Sigma σ) (hn : ∀ l : Fin L, 0 < n l)
    (hpos : 0 < maxSourceOpNorm Sigma) :
    1 ≤ σ ^ 2 := by
  have hle := h.maxSourceOpNorm_le_sigma_sq_mul hn
  by_contra hlt
  push Not at hlt
  linarith [mul_lt_mul_of_pos_right hlt hpos]

/-- For `0 < L` and `ω ∈ probSimplex L`,
`Matrix.spectralNorm (weightedCov Sigma ω) ≤ maxSourceOpNorm Sigma`. -/
theorem spectralNorm_weightedCov_le_maxSourceOpNorm {L d : ℕ} (hL : 0 < L)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) {ω : Fin L → ℝ} (hω : ω ∈ probSimplex L) :
    Matrix.spectralNorm (weightedCov Sigma ω) ≤ maxSourceOpNorm Sigma := by
  have hω_c := mem_probSimplex_iff_coords.mp hω
  refine (Matrix.spectralNorm_le_iff (maxSourceOpNorm_nonneg hL Sigma)).mpr fun x ↦ ?_
  rw [weightedCov_def, map_sum, LinearMap.sum_apply]
  calc ‖∑ l : Fin L, (ω l • Sigma l).toEuclideanLin x‖
    _ ≤ ∑ l : Fin L, ‖(ω l • Sigma l).toEuclideanLin x‖ := norm_sum_le _ _
    _ = ∑ l : Fin L, ω l * ‖(Sigma l).toEuclideanLin x‖ := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg (hω_c.1 l)]
    _ ≤ ∑ l : Fin L, ω l * (maxSourceOpNorm Sigma * ‖x‖) := by
      refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left ?_ (hω_c.1 l)
      exact (Matrix.norm_toEuclideanLin_le_spectralNorm (Sigma l) x).trans
        (mul_le_mul_of_nonneg_right (spectralNorm_le_maxSourceOpNorm Sigma l) (norm_nonneg x))
    _ = maxSourceOpNorm Sigma * ‖x‖ := by rw [← Finset.sum_mul, hω_c.2, one_mul]

/-- Perturbation bound for `worstCaseExplainedVar Sigma` when the matrix argument varies: for
`0 < L`, if `|traceInner (Sigma l) M - traceInner (Sigma l) P| ≤ ε` for all `l`, then
`|worstCaseExplainedVar Sigma M - worstCaseExplainedVar Sigma P| ≤ ε`. -/
theorem abs_worstCaseExplainedVar_sub_right_le {L d : ℕ} (hL : 0 < L)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (M P : Matrix (Fin d) (Fin d) ℝ) {ε : ℝ}
    (hε : ∀ l : Fin L, |traceInner (Sigma l) M - traceInner (Sigma l) P| ≤ ε) :
    |worstCaseExplainedVar Sigma M - worstCaseExplainedVar Sigma P| ≤ ε := by
  have _ : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    have hci : worstCaseExplainedVar Sigma M - ε ≤ ⨅ l : Fin L, traceInner (Sigma l) P :=
      le_ciInf fun l ↦ by
        have h1 := worstCaseExplainedVar_le Sigma M l
        have h2 := (abs_sub_le_iff.mp (hε l)).1
        linarith
    rw [← worstCaseExplainedVar_def] at hci
    linarith
  · rw [sub_le_iff_le_add]
    have hci : worstCaseExplainedVar Sigma P - ε ≤ ⨅ l : Fin L, traceInner (Sigma l) M :=
      le_ciInf fun l ↦ by
        have h1 := worstCaseExplainedVar_le Sigma P l
        have h2 := (abs_sub_le_iff.mp (hε l)).2
        linarith
    rw [← worstCaseExplainedVar_def] at hci
    linarith

private lemma bddAbove_wc_fantope {L d k : ℕ} (hL : 0 < L)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    BddAbove (Set.range fun M : fantope d k ↦ worstCaseExplainedVar Sigma M.1) := by
  refine ⟨Matrix.spectralNorm (Sigma ⟨0, hL⟩) * (k : ℝ), ?_⟩
  rintro _ ⟨M, rfl⟩
  exact (worstCaseExplainedVar_le Sigma M.1 ⟨0, hL⟩).trans
    ((le_abs_self _).trans (abs_traceInner_le_spectralNorm_mul_of_mem_fantope _ M.2))

private lemma bddAbove_wc_rankK {L d k : ℕ} (hL : 0 < L)
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) :
    BddAbove (Set.range fun P : rankKProjectors d k ↦ worstCaseExplainedVar Sigma P.1) := by
  refine ⟨Matrix.spectralNorm (Sigma ⟨0, hL⟩) * (k : ℝ), ?_⟩
  rintro _ ⟨P, rfl⟩
  exact (worstCaseExplainedVar_le Sigma P.1 ⟨0, hL⟩).trans
    ((le_abs_self _).trans (abs_traceInner_le_spectralNorm_mul_of_mem_fantope _
      (rankKProjectors_subset_fantope d k P.2)))

private lemma bddAbove_traceInner_fantope {L d k : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (ω : Fin L → ℝ) :
    BddAbove (Set.range fun M : fantope d k ↦ traceInner (weightedCov Sigma ω) M.1) := by
  refine ⟨Matrix.spectralNorm (weightedCov Sigma ω) * (k : ℝ), ?_⟩
  rintro _ ⟨M, rfl⟩
  exact (le_abs_self _).trans (abs_traceInner_le_spectralNorm_mul_of_mem_fantope _ M.2)

private lemma bddBelow_traceInner_simplex {L d : ℕ}
    (Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ) :
    BddBelow (Set.range fun ω : probSimplex L ↦ traceInner (weightedCov Sigma ω.1) M) := by
  refine ⟨worstCaseExplainedVar Sigma M, ?_⟩
  rintro _ ⟨ω, rfl⟩
  exact worstCaseExplainedVar_le_traceInner_weightedCov Sigma M ω.2

private lemma abs_spectralNorm_sub_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    |Matrix.spectralNorm A - Matrix.spectralNorm B| ≤ Matrix.spectralNorm (A - B) := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h := Matrix.spectralNorm_add_le (A - B) B
    rw [sub_add_cancel] at h
    linarith
  · have h := Matrix.spectralNorm_add_le (B - A) A
    rw [sub_add_cancel, Matrix.spectralNorm_sub_rev] at h
    linarith

end SubgaussianScaleAndHelpers

/-! ### 2. Deterministic Single-Event Bridges for Statistical Convergence -/

section DeterministicBridges

open scoped Matrix.Norms.Frobenius

private lemma sqrt_le_quarter_rpow {u : ℝ} (hu_nn : 0 ≤ u) (hu_le : u ≤ 1) :
    Real.sqrt u ≤ u ^ (1 / 4 : ℝ) := by
  have h1 : Real.sqrt u ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hu_le
  have h2 : Real.sqrt u ≤ Real.sqrt (Real.sqrt u) := by
    calc Real.sqrt u = Real.sqrt ((Real.sqrt u) ^ 2) := (Real.sqrt_sq (Real.sqrt_nonneg u)).symm
      _ ≤ Real.sqrt (Real.sqrt u) := Real.sqrt_le_sqrt (by nlinarith [Real.sqrt_nonneg u])
  refine h2.trans_eq ?_
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hu_nn]
  norm_num

private lemma le_half_rpow {s : ℝ} (hs_nn : 0 ≤ s) (hs_le : s ≤ 1) :
    s ≤ s ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  calc s = Real.sqrt (s ^ 2) := (Real.sqrt_sq hs_nn).symm
    _ ≤ Real.sqrt s := Real.sqrt_le_sqrt (by nlinarith)

private lemma sqrt_sqrt_add_le_rpow {u s : ℝ} (hu_nn : 0 ≤ u) (hs_nn : 0 ≤ s) :
    Real.sqrt (Real.sqrt u + s) ≤ u ^ (1 / 4 : ℝ) + s ^ (1 / 2 : ℝ) := by
  have hadd : Real.sqrt (Real.sqrt u + s) ≤ Real.sqrt (Real.sqrt u) + Real.sqrt s :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by
      nlinarith [Real.sqrt_nonneg (Real.sqrt u), Real.sqrt_nonneg s,
        Real.sq_sqrt (Real.sqrt_nonneg u), Real.sq_sqrt hs_nn]⟩
  have hq : Real.sqrt (Real.sqrt u) = u ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hu_nn]; norm_num
  rw [hq] at hadd
  exact hadd.trans_eq (congrArg _ (Real.sqrt_eq_rpow s))

private lemma gap_fourth_root_of_bounds {gap τ : ℝ} (Crho C₁ : ℝ) {σ ρmax δStar k u s : ℝ}
    (hC₁ : 0 ≤ C₁) (hσ1 : 1 ≤ σ) (hρ : 0 ≤ ρmax) (hδ : 0 < δStar) (hk : 0 ≤ k)
    (hu_nn : 0 ≤ u) (hu_le : u ≤ 1) (hs_nn : 0 ≤ s)
    (hρ_sqrt : ρmax ≤ Real.sqrt (ρmax ^ 3 / δStar)) (hgap_triv : gap ≤ ρmax * k)
    (hproj : gap ≤ C₁ * σ ^ 2 * ρmax * k * (Real.sqrt u + s) + τ)
    (hτ_sq : τ ^ 2 ≤ (8 * Crho ^ 2 * C₁) * σ ^ 6 * ρmax ^ 3 * (k ^ 2 / δStar) *
      (Real.sqrt u + s)) :
    gap ≤ (C₁ + Real.sqrt (8 * Crho ^ 2 * C₁) + 1) * σ ^ 3 *
      Real.sqrt (ρmax ^ 3 / δStar) * k * (u ^ (1 / 4 : ℝ) + s ^ (1 / 2 : ℝ)) := by
  have hσ_nn : 0 ≤ σ := zero_le_one.trans hσ1
  have hpre_nn : 0 ≤ σ ^ 3 * Real.sqrt (ρmax ^ 3 / δStar) * k := by positivity
  have hsum_nn : 0 ≤ u ^ (1 / 4 : ℝ) + s ^ (1 / 2 : ℝ) := by positivity
  by_cases hs1 : s ≤ 1
  · have hu_q := sqrt_le_quarter_rpow hu_nn hu_le
    have hs_h := le_half_rpow hs_nn hs1
    have hτ_le : τ ≤ Real.sqrt (8 * Crho ^ 2 * C₁) * σ ^ 3 * Real.sqrt (ρmax ^ 3 / δStar) * k *
        (u ^ (1 / 4 : ℝ) + s ^ (1 / 2 : ℝ)) := by
      have h1 : τ ≤ Real.sqrt (τ ^ 2) := (le_abs_self τ).trans_eq (Real.sqrt_sq_eq_abs τ).symm
      have h2 : Real.sqrt (τ ^ 2) ≤ Real.sqrt ((8 * Crho ^ 2 * C₁) * σ ^ 6 * ρmax ^ 3 *
          (k ^ 2 / δStar) * (Real.sqrt u + s)) := Real.sqrt_le_sqrt hτ_sq
      have hfac : (8 * Crho ^ 2 * C₁) * σ ^ 6 * ρmax ^ 3 * (k ^ 2 / δStar) * (Real.sqrt u + s) =
          ((8 * Crho ^ 2 * C₁) * (σ ^ 3 * k) ^ 2 * (ρmax ^ 3 / δStar)) * (Real.sqrt u + s) := by
        ring
      have hA_nn : 0 ≤ (8 * Crho ^ 2 * C₁) * (σ ^ 3 * k) ^ 2 := by positivity
      have hB_nn : 0 ≤ ρmax ^ 3 / δStar := by positivity
      have hC_nn : 0 ≤ 8 * Crho ^ 2 * C₁ := by positivity
      rw [hfac, Real.sqrt_mul (mul_nonneg hA_nn hB_nn), Real.sqrt_mul hA_nn, Real.sqrt_mul hC_nn,
        Real.sqrt_sq (mul_nonneg (pow_nonneg hσ_nn 3) hk)] at h2
      have hsplit := sqrt_sqrt_add_le_rpow hu_nn hs_nn
      calc τ ≤ Real.sqrt (τ ^ 2) := h1
        _ ≤ Real.sqrt (8 * Crho ^ 2 * C₁) * (σ ^ 3 * k) * Real.sqrt (ρmax ^ 3 / δStar) *
            Real.sqrt (Real.sqrt u + s) := h2
        _ ≤ Real.sqrt (8 * Crho ^ 2 * C₁) * (σ ^ 3 * k) * Real.sqrt (ρmax ^ 3 / δStar) *
            (u ^ (1 / 4 : ℝ) + s ^ (1 / 2 : ℝ)) := by gcongr
        _ = Real.sqrt (8 * Crho ^ 2 * C₁) * σ ^ 3 * Real.sqrt (ρmax ^ 3 / δStar) * k *
            (u ^ (1 / 4 : ℝ) + s ^ (1 / 2 : ℝ)) := by ring
    have hσ23 : σ ^ 2 ≤ σ ^ 3 := by nlinarith
    have hfirst : C₁ * σ ^ 2 * ρmax * k * (Real.sqrt u + s) ≤
        C₁ * σ ^ 3 * Real.sqrt (ρmax ^ 3 / δStar) * k *
          (u ^ (1 / 4 : ℝ) + s ^ (1 / 2 : ℝ)) := by
      calc C₁ * σ ^ 2 * ρmax * k * (Real.sqrt u + s)
        _ ≤ C₁ * σ ^ 3 * Real.sqrt (ρmax ^ 3 / δStar) * k * (Real.sqrt u + s) := by gcongr
        _ ≤ C₁ * σ ^ 3 * Real.sqrt (ρmax ^ 3 / δStar) * k *
            (u ^ (1 / 4 : ℝ) + s ^ (1 / 2 : ℝ)) := by gcongr
    have hC_le : C₁ + Real.sqrt (8 * Crho ^ 2 * C₁) ≤ C₁ + Real.sqrt (8 * Crho ^ 2 * C₁) + 1 :=
      le_add_of_nonneg_right zero_le_one
    calc gap ≤ C₁ * σ ^ 2 * ρmax * k * (Real.sqrt u + s) + τ := hproj
      _ ≤ (C₁ + Real.sqrt (8 * Crho ^ 2 * C₁)) * σ ^ 3 * Real.sqrt (ρmax ^ 3 / δStar) * k *
          (u ^ (1 / 4 : ℝ) + s ^ (1 / 2 : ℝ)) := by linarith
      _ ≤ (C₁ + Real.sqrt (8 * Crho ^ 2 * C₁) + 1) * σ ^ 3 * Real.sqrt (ρmax ^ 3 / δStar) * k *
          (u ^ (1 / 4 : ℝ) + s ^ (1 / 2 : ℝ)) := by gcongr
  · push Not at hs1
    have hs_ge1 : 1 ≤ s ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hs1.le
    have hσ3 : 1 ≤ σ ^ 3 := by nlinarith
    have h1 : (1 : ℝ) ≤ u ^ (1 / 4 : ℝ) + s ^ (1 / 2 : ℝ) := by
      have : 0 ≤ u ^ (1 / 4 : ℝ) := Real.rpow_nonneg hu_nn _
      linarith
    have htriv : gap ≤ 1 * (σ ^ 3 * Real.sqrt (ρmax ^ 3 / δStar) * k *
        (u ^ (1 / 4 : ℝ) + s ^ (1 / 2 : ℝ))) := by
      rw [one_mul]
      calc gap ≤ ρmax * k := hgap_triv
        _ ≤ Real.sqrt (ρmax ^ 3 / δStar) * k := by gcongr
        _ = 1 * Real.sqrt (ρmax ^ 3 / δStar) * k * 1 := by ring
        _ ≤ σ ^ 3 * Real.sqrt (ρmax ^ 3 / δStar) * k * (u ^ (1 / 4 : ℝ) + s ^ (1 / 2 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hσ3 (Real.sqrt_nonneg _)) hk) h1 zero_le_one (by positivity)
    have hC_ge1 : 1 ≤ C₁ + Real.sqrt (8 * Crho ^ 2 * C₁) + 1 := by
      have : 0 ≤ Real.sqrt (8 * Crho ^ 2 * C₁) := Real.sqrt_nonneg _; linarith
    exact htriv.trans (by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hC_ge1 (by positivity))

/-- Deterministic single-event statistical convergence bridge: on any realization where
`Matrix.spectralNorm (SigmaHat l - Sigma l) ≤ C₀ * σ ^ 2 * Matrix.spectralNorm (Sigma l) *
(√u + u)` with `0 ≤ u ≤ 1` and `0 < maxSourceOpNorm Sigma → 1 ≤ σ ^ 2`, Algorithm 1 run on
`SigmaHat` simultaneously satisfies the empirical-scale bound (`1 + 2 * C₀`), the population Fantope
optimality gap (Theorem 2), the population rank-`k` optimality gap with certificate `τ` (Theorem 3),
and the population saddle-point gap, all with universal constant `8 + 16 * C₀`. -/
theorem stablePca_opt_and_proj_gap_of_concentration {L d k T : ℕ} (hL : 1 < L) (hk0 : 0 < k)
    (hkd : k < d) (hT : 0 < T) {SigmaHat Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ}
    (hSigmaHat : ∀ l : Fin L, (SigmaHat l).IsSymm)
    {σ C₀ u : ℝ} (hC₀ : 0 < C₀) (hu_nn : 0 ≤ u) (hu_le : u ≤ 1)
    (hσ_lb : 0 < maxSourceOpNorm Sigma → 1 ≤ σ ^ 2)
    (hop : ∀ l : Fin L, Matrix.spectralNorm (SigmaHat l - Sigma l) ≤
      C₀ * σ ^ 2 * Matrix.spectralNorm (Sigma l) * (Real.sqrt u + u)) :
    let ηM := stablePcaStepM SigmaHat k
    let ηω := stablePcaStepOmega SigmaHat k
    let Mhat := stablePcaAvgM SigmaHat k ηM ηω T
    let ωhat := stablePcaAvgOmega SigmaHat k ηM ηω T
    let Phat := stablePcaProjM SigmaHat k ηM ηω T
    let τ := stablePcaCert SigmaHat k ηM ηω T
    let s := Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) / (T : ℝ)
    let C₁ := 8 + 16 * C₀
    maxSourceOpNorm SigmaHat ≤ (1 + 2 * C₀) * σ ^ 2 * maxSourceOpNorm Sigma ∧
      (0 ≤ (⨆ M : fantope d k, worstCaseExplainedVar Sigma M.1) -
          worstCaseExplainedVar Sigma Mhat ∧
        (⨆ M : fantope d k, worstCaseExplainedVar Sigma M.1) -
            worstCaseExplainedVar Sigma Mhat ≤
          C₁ * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * (Real.sqrt u + s)) ∧
      (0 ≤ (⨆ P : rankKProjectors d k, worstCaseExplainedVar Sigma P.1) -
          worstCaseExplainedVar Sigma Phat ∧
        (⨆ P : rankKProjectors d k, worstCaseExplainedVar Sigma P.1) -
            worstCaseExplainedVar Sigma Phat ≤
          C₁ * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * (Real.sqrt u + s) + τ) ∧
      ((⨆ M : fantope d k, traceInner (weightedCov Sigma ωhat) M.1) -
          (⨅ ω' : probSimplex L, traceInner (weightedCov Sigma ω'.1) Mhat) ≤
        C₁ * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * (Real.sqrt u + s)) := by
  intro ηM ηω Mhat ωhat Phat τ s C₁
  have hL0 : 0 < L := lt_trans Nat.zero_lt_one hL
  have hMhat_fan : Mhat ∈ fantope d k :=
    (stablePcaAvgM_mem_fantope_and_posDef hk0 hkd.le hT hSigmaHat ηM ηω).1
  have hPhat_rk : Phat ∈ rankKProjectors d k :=
    stablePcaProjM_mem_rankKProjectors hkd.le SigmaHat ηM ηω T
  have hωhat_simp : ωhat ∈ probSimplex L :=
    posProbSimplex_subset_probSimplex L
      (stablePcaAvgOmega_mem_posProbSimplex hL0 hT SigmaHat k ηM ηω)
  have _ : Nonempty (fantope d k) := ⟨⟨Mhat, hMhat_fan⟩⟩
  have _ : Nonempty (rankKProjectors d k) := ⟨⟨Phat, hPhat_rk⟩⟩
  have _ : Nonempty (probSimplex L) := ⟨⟨ωhat, hωhat_simp⟩⟩
  have hfan_low : 0 ≤ (⨆ M : fantope d k, worstCaseExplainedVar Sigma M.1) -
      worstCaseExplainedVar Sigma Mhat :=
    sub_nonneg.mpr (le_ciSup (bddAbove_wc_fantope (k := k) hL0 Sigma) ⟨Mhat, hMhat_fan⟩)
  have hrk_low : 0 ≤ (⨆ P : rankKProjectors d k, worstCaseExplainedVar Sigma P.1) -
      worstCaseExplainedVar Sigma Phat :=
    sub_nonneg.mpr (le_ciSup (bddAbove_wc_rankK (k := k) hL0 Sigma) ⟨Phat, hPhat_rk⟩)
  have hsqrt_le_one : Real.sqrt u ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hu_le
  have hu_le_sqrt : u ≤ Real.sqrt u := by
    calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu_nn).symm
      _ ≤ Real.sqrt u := Real.sqrt_le_sqrt (by nlinarith)
  have hrad_le_two : Real.sqrt u + u ≤ 2 := by linarith
  have hrad_le_two_sqrt : Real.sqrt u + u ≤ 2 * Real.sqrt u := by linarith
  have hmax_nn : 0 ≤ maxSourceOpNorm Sigma := maxSourceOpNorm_nonneg hL0 Sigma
  rcases hmax_nn.eq_or_lt with hρ0 | hρ_pos
  · have hzero : ∀ l : Fin L, Sigma l = 0 :=
      eq_zero_of_maxSourceOpNorm_eq_zero hρ0.symm
    have hhat_norm0 : ∀ l : Fin L, Matrix.spectralNorm (SigmaHat l) = 0 := fun l ↦ by
      have hl : Matrix.spectralNorm (Sigma l) = 0 :=
        le_antisymm (hρ0 ▸ spectralNorm_le_maxSourceOpNorm Sigma l) (Matrix.spectralNorm_nonneg _)
      have hop0 := hop l
      rw [hl] at hop0
      simp only [hzero l, sub_zero, mul_zero, zero_mul] at hop0
      exact le_antisymm hop0 (Matrix.spectralNorm_nonneg _)
    have hhat_max0 : maxSourceOpNorm SigmaHat = 0 := by
      rw [maxSourceOpNorm_def]; simp [hhat_norm0]
    have hzero_hat : ∀ l : Fin L, SigmaHat l = 0 :=
      eq_zero_of_maxSourceOpNorm_eq_zero hhat_max0
    have hwc0 : ∀ M, worstCaseExplainedVar Sigma M = 0 := fun M ↦ by
      simp [worstCaseExplainedVar_def, hzero]
    have hwc_hat0 : ∀ M, worstCaseExplainedVar SigmaHat M = 0 := fun M ↦ by
      simp [worstCaseExplainedVar_def, hzero_hat]
    have hτ0 : τ = 0 := by
      simp [τ, stablePcaCert_def, projCertificate_def, hwc_hat0]
    have htr0 : ∀ ω M, traceInner (weightedCov Sigma ω) M = 0 := fun ω M ↦ by
      simp [weightedCov_def, hzero]
    refine ⟨?_, ⟨hfan_low, ?_⟩, ⟨hrk_low, ?_⟩, ?_⟩
    · simp [hhat_max0, ← hρ0]
    · simp [hwc0, ← hρ0]
    · simp [hwc0, hτ0, ← hρ0]
    · simp_rw [htr0]; simp [← hρ0]
  · have hσ1 : 1 ≤ σ ^ 2 := hσ_lb hρ_pos
    let rad : ℝ := Real.sqrt u + u
    let δ : ℝ := C₀ * σ ^ 2 * maxSourceOpNorm Sigma * rad
    have hrad_nn : 0 ≤ rad := add_nonneg (Real.sqrt_nonneg u) hu_nn
    have hδ_nn : 0 ≤ δ := by dsimp only [δ]; positivity
    have hop_max : ∀ l : Fin L, Matrix.spectralNorm (SigmaHat l - Sigma l) ≤ δ := fun l ↦
      (hop l).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (spectralNorm_le_maxSourceOpNorm Sigma l) (by positivity))
        hrad_nn)
    have habs_op : ∀ l : Fin L,
        |Matrix.spectralNorm (SigmaHat l) - Matrix.spectralNorm (Sigma l)| ≤ δ :=
      fun l ↦ (abs_spectralNorm_sub_le (SigmaHat l) (Sigma l)).trans (hop_max l)
    have hρhat_le : maxSourceOpNorm SigmaHat ≤ (1 + 2 * C₀) * σ ^ 2 * maxSourceOpNorm Sigma := by
      have h1 := maxSourceOpNorm_le_of_forall_abs_sub_le hδ_nn habs_op
      have hδ_le : δ ≤ 2 * C₀ * σ ^ 2 * maxSourceOpNorm Sigma := by
        calc δ = C₀ * σ ^ 2 * maxSourceOpNorm Sigma * rad := rfl
          _ ≤ C₀ * σ ^ 2 * maxSourceOpNorm Sigma * 2 :=
            mul_le_mul_of_nonneg_left hrad_le_two (by positivity)
          _ = 2 * C₀ * σ ^ 2 * maxSourceOpNorm Sigma := by ring
      have h2 : maxSourceOpNorm Sigma ≤ σ ^ 2 * maxSourceOpNorm Sigma :=
        le_mul_of_one_le_left hmax_nn hσ1
      linarith
    have hδ_sqrt : 2 * δ * (k : ℝ) ≤
        C₁ * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * Real.sqrt u := by
      have h1 : 2 * δ * (k : ℝ) ≤
          (4 * C₀) * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * Real.sqrt u := by
        calc 2 * δ * (k : ℝ)
          _ = 2 * C₀ * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * rad := by
            dsimp only [δ]; ring
          _ ≤ 2 * C₀ * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * (2 * Real.sqrt u) :=
            mul_le_mul_of_nonneg_left hrad_le_two_sqrt (by positivity)
          _ = (4 * C₀) * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * Real.sqrt u := by ring
      have hcoeff : 4 * C₀ ≤ C₁ := by dsimp only [C₁]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg σ))
            hmax_nn) (Nat.cast_nonneg k)) (Real.sqrt_nonneg u))
    have hs_nn : 0 ≤ s := by
      dsimp only [s]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
      have hlogL : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL.le)
      have hlogdk : 0 ≤ Real.log ((d : ℝ) / (k : ℝ)) :=
        Real.log_nonneg ((one_le_div hk_pos).mpr (by exact_mod_cast hkd.le))
      positivity
    have hs_term : 8 * maxSourceOpNorm SigmaHat * (k : ℝ) * s ≤
        C₁ * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * s := by
      have hC_eq : 8 * (1 + 2 * C₀) = C₁ := by dsimp only [C₁]; ring
      calc 8 * maxSourceOpNorm SigmaHat * (k : ℝ) * s
        _ ≤ 8 * ((1 + 2 * C₀) * σ ^ 2 * maxSourceOpNorm Sigma) * (k : ℝ) * s := by gcongr
        _ = C₁ * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * s := by rw [← hC_eq]; ring
    have hcomb : 2 * δ * (k : ℝ) + 8 * maxSourceOpNorm SigmaHat * (k : ℝ) * s ≤
        C₁ * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * (Real.sqrt u + s) := by linarith
    have hwc_diff : ∀ M ∈ fantope d k,
        |worstCaseExplainedVar SigmaHat M - worstCaseExplainedVar Sigma M| ≤ δ * (k : ℝ) :=
      fun M hM ↦ abs_worstCaseExplainedVar_sub_le_of_forall_opNorm_le hL0 hop_max hM
    have hopt_hat : (⨆ M : fantope d k, worstCaseExplainedVar SigmaHat M.1) -
        worstCaseExplainedVar SigmaHat Mhat ≤ 8 * maxSourceOpNorm SigmaHat * (k : ℝ) * s := by
      simpa only [s, ← mul_div_assoc] using (stablePca_mirrorProx_opt_gap hL hk0 hkd hT hSigmaHat).2
    have hfan_sup : (⨆ M : fantope d k, worstCaseExplainedVar Sigma M.1) ≤
        (⨆ M : fantope d k, worstCaseExplainedVar SigmaHat M.1) + δ * (k : ℝ) := by
      refine ciSup_le fun M ↦ ?_
      have h1 := (abs_sub_le_iff.mp (hwc_diff M.1 M.2)).2
      have h2 := le_ciSup (bddAbove_wc_fantope (k := k) hL0 SigmaHat) M
      linarith
    have hfan_at : worstCaseExplainedVar SigmaHat Mhat ≤
        worstCaseExplainedVar Sigma Mhat + δ * (k : ℝ) := by
      linarith [(abs_sub_le_iff.mp (hwc_diff Mhat hMhat_fan)).1]
    have hfan_gap : (⨆ M : fantope d k, worstCaseExplainedVar Sigma M.1) -
        worstCaseExplainedVar Sigma Mhat ≤
        C₁ * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * (Real.sqrt u + s) := by linarith
    have hproj_hat : (⨆ P : rankKProjectors d k, worstCaseExplainedVar SigmaHat P.1) -
        worstCaseExplainedVar SigmaHat Phat ≤
        8 * maxSourceOpNorm SigmaHat * (k : ℝ) * s + τ := by
      simpa only [s, ← mul_div_assoc] using (stablePcaProjM_opt_gap_le hL hk0 hkd hT hSigmaHat).2
    have hrk_sup : (⨆ P : rankKProjectors d k, worstCaseExplainedVar Sigma P.1) ≤
        (⨆ P : rankKProjectors d k, worstCaseExplainedVar SigmaHat P.1) + δ * (k : ℝ) := by
      refine ciSup_le fun P ↦ ?_
      have h1 := (abs_sub_le_iff.mp
        (hwc_diff P.1 (rankKProjectors_subset_fantope d k P.2))).2
      have h2 := le_ciSup (bddAbove_wc_rankK (k := k) hL0 SigmaHat) P
      linarith
    have hrk_at : worstCaseExplainedVar SigmaHat Phat ≤
        worstCaseExplainedVar Sigma Phat + δ * (k : ℝ) := by
      linarith [(abs_sub_le_iff.mp (hwc_diff Phat (rankKProjectors_subset_fantope d k hPhat_rk))).1]
    have hrk_gap : (⨆ P : rankKProjectors d k, worstCaseExplainedVar Sigma P.1) -
        worstCaseExplainedVar Sigma Phat ≤
        C₁ * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * (Real.sqrt u + s) + τ := by linarith
    have hmix : ∀ M ∈ fantope d k, ∀ ω' ∈ probSimplex L,
        |traceInner (weightedCov SigmaHat ω') M - traceInner (weightedCov Sigma ω') M| ≤
          δ * (k : ℝ) :=
      fun M hM ω' hω' ↦ abs_traceInner_weightedCov_sub_le_of_forall_opNorm_le hop_max hM hω'
    have hsad_hat : (⨆ M : fantope d k, traceInner (weightedCov SigmaHat ωhat) M.1) -
        (⨅ ω' : probSimplex L, traceInner (weightedCov SigmaHat ω'.1) Mhat) ≤
        8 * maxSourceOpNorm SigmaHat * (k : ℝ) * s := by
      simpa only [s, ← mul_div_assoc] using
        (stablePca_mirrorProx_saddle_gap hL hk0 hkd hT hSigmaHat).1
    have hsad_sup : (⨆ M : fantope d k, traceInner (weightedCov Sigma ωhat) M.1) ≤
        (⨆ M : fantope d k, traceInner (weightedCov SigmaHat ωhat) M.1) + δ * (k : ℝ) := by
      refine ciSup_le fun M ↦ ?_
      have h1 := (abs_sub_le_iff.mp (hmix M.1 M.2 ωhat hωhat_simp)).2
      have h2 := le_ciSup (bddAbove_traceInner_fantope SigmaHat ωhat) M
      linarith
    have hsad_inf : (⨅ ω' : probSimplex L, traceInner (weightedCov SigmaHat ω'.1) Mhat) -
        δ * (k : ℝ) ≤ ⨅ ω' : probSimplex L, traceInner (weightedCov Sigma ω'.1) Mhat := by
      refine le_ciInf fun ω' ↦ ?_
      have h1 := (abs_sub_le_iff.mp (hmix Mhat hMhat_fan ω'.1 ω'.2)).1
      have h2 := ciInf_le (bddBelow_traceInner_simplex SigmaHat Mhat) ω'
      linarith
    have hsad_gap : (⨆ M : fantope d k, traceInner (weightedCov Sigma ωhat) M.1) -
        (⨅ ω' : probSimplex L, traceInner (weightedCov Sigma ω'.1) Mhat) ≤
        C₁ * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * (Real.sqrt u + s) := by linarith
    exact ⟨hρhat_le, ⟨hfan_low, hfan_gap⟩, ⟨hrk_low, hrk_gap⟩, hsad_gap⟩

/-- Deterministic single-event eigengap convergence bridge: from the population saddle-point gap,
projection optimality gap, and empirical-scale bound of
`stablePca_opt_and_proj_gap_of_concentration` together with an eigengap `0 < δStar` at an optimal
dual mixture `ωStar ∈ probSimplex L`, derives the Frobenius bounds for `M̂_T - P*`, `P̂_T - M̂_T`,
and `P̂_T - P*` (Theorem 6), the squared certificate bound `τ ^ 2` (Theorem 5), and the fourth-root
bound (Equation (23)). -/
theorem stablePca_eigengap_conv_of_saddle_gap {L d k T : ℕ} (hL : 1 < L) (hk0 : 0 < k)
    (hkd : k < d) (hT : 0 < T) {SigmaHat Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ}
    (hSigmaHat : ∀ l : Fin L, (SigmaHat l).IsSymm)
    (hSigma_psd : ∀ l : Fin L, (Sigma l).PosSemidef)
    {σ u : ℝ} (Crho C₁ : ℝ) (hσ_nn : 0 ≤ σ) (hC₁ : 0 ≤ C₁)
    (hu_nn : 0 ≤ u) (hu_le : u ≤ 1)
    (hσ_lb : 0 < maxSourceOpNorm Sigma → 1 ≤ σ ^ 2)
    {ωStar : Fin L → ℝ} (hωStar : ωStar ∈ probSimplex L)
    (hωStar_opt : ∀ ω' ∈ probSimplex L, dualEigenSum Sigma k ωStar ≤ dualEigenSum Sigma k ω')
    {lam : Fin d → ℝ} {U : Matrix (Fin d) (Fin d) ℝ}
    (heig : Matrix.IsSortedEigenDecomp (weightedCov Sigma ωStar) lam U)
    (hδStar : 0 < lam ⟨k - 1, (Nat.sub_le k 1).trans_lt hkd⟩ - lam ⟨k, hkd⟩)
    (hρ_hat : maxSourceOpNorm SigmaHat ≤ Crho * σ ^ 2 * maxSourceOpNorm Sigma)
    (hsad :
      let ηM := stablePcaStepM SigmaHat k
      let ηω := stablePcaStepOmega SigmaHat k
      let Mhat := stablePcaAvgM SigmaHat k ηM ηω T
      let ωhat := stablePcaAvgOmega SigmaHat k ηM ηω T
      let s := Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) / (T : ℝ)
      (⨆ M : fantope d k, traceInner (weightedCov Sigma ωhat) M.1) -
          (⨅ ω' : probSimplex L, traceInner (weightedCov Sigma ω'.1) Mhat) ≤
        C₁ * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * (Real.sqrt u + s))
    (hproj :
      let ηM := stablePcaStepM SigmaHat k
      let ηω := stablePcaStepOmega SigmaHat k
      let Phat := stablePcaProjM SigmaHat k ηM ηω T
      let τ := stablePcaCert SigmaHat k ηM ηω T
      let s := Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) / (T : ℝ)
      (⨆ P : rankKProjectors d k, worstCaseExplainedVar Sigma P.1) -
          worstCaseExplainedVar Sigma Phat ≤
        C₁ * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * (Real.sqrt u + s) + τ) :
    let ηM := stablePcaStepM SigmaHat k
    let ηω := stablePcaStepOmega SigmaHat k
    let Mhat := stablePcaAvgM SigmaHat k ηM ηω T
    let Phat := stablePcaProjM SigmaHat k ηM ηω T
    let τ := stablePcaCert SigmaHat k ηM ηω T
    let PStar := topKProjector k U
    let δStar := lam ⟨k - 1, (Nat.sub_le k 1).trans_lt hkd⟩ - lam ⟨k, hkd⟩
    let s := Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) / (T : ℝ)
    ‖Mhat - PStar‖ ^ 2 ≤
        (2 * C₁) * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) / δStar * (Real.sqrt u + s) ∧
      ‖Phat - Mhat‖ ^ 2 ≤ ‖Mhat - PStar‖ ^ 2 ∧
      ‖Phat - PStar‖ ^ 2 ≤
        (8 * C₁) * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) / δStar * (Real.sqrt u + s) ∧
      τ ^ 2 ≤
        (8 * Crho ^ 2 * C₁) * σ ^ 6 * (maxSourceOpNorm Sigma) ^ 3 * ((k : ℝ) ^ 2 / δStar) *
          (Real.sqrt u + s) ∧
      (0 ≤ (⨆ P : rankKProjectors d k, worstCaseExplainedVar Sigma P.1) -
          worstCaseExplainedVar Sigma Phat ∧
        (⨆ P : rankKProjectors d k, worstCaseExplainedVar Sigma P.1) -
            worstCaseExplainedVar Sigma Phat ≤
          (C₁ + Real.sqrt (8 * Crho ^ 2 * C₁) + 1) * σ ^ 3 *
            Real.sqrt ((maxSourceOpNorm Sigma) ^ 3 / δStar) * (k : ℝ) *
            (u ^ (1 / 4 : ℝ) + s ^ (1 / 2 : ℝ))) := by
  intro ηM ηω Mhat Phat τ PStar δStar s
  have hL0 : 0 < L := lt_trans Nat.zero_lt_one hL
  let ωhat := stablePcaAvgOmega SigmaHat k ηM ηω T
  have hMhat_fan : Mhat ∈ fantope d k :=
    (stablePcaAvgM_mem_fantope_and_posDef hk0 hkd.le hT hSigmaHat ηM ηω).1
  have hPhat_rk : Phat ∈ rankKProjectors d k :=
    stablePcaProjM_mem_rankKProjectors hkd.le SigmaHat ηM ηω T
  have hωhat_simp : ωhat ∈ probSimplex L :=
    posProbSimplex_subset_probSimplex L
      (stablePcaAvgOmega_mem_posProbSimplex hL0 hT SigmaHat k ηM ηω)
  have _ : Nonempty (fantope d k) := ⟨⟨Mhat, hMhat_fan⟩⟩
  have _ : Nonempty (rankKProjectors d k) := ⟨⟨Phat, hPhat_rk⟩⟩
  have _ : Nonempty (probSimplex L) := ⟨⟨ωhat, hωhat_simp⟩⟩
  have hU : U ∈ Matrix.orthogonalGroup (Fin d) ℝ := (Matrix.isSortedEigenDecomp_iff.mp heig).1
  have hPStar_rk : PStar ∈ rankKProjectors d k := topKProjector_mem_rankKProjectors hkd.le hU
  have hsup_eq : (⨆ M : fantope d k, traceInner (weightedCov Sigma ωhat) M.1) =
      dualEigenSum Sigma k ωhat := by rw [dualEigenSum_def, sSup_image']
  have hdual_ge : traceInner (weightedCov Sigma ωStar) PStar ≤
      ⨆ M : fantope d k, traceInner (weightedCov Sigma ωhat) M.1 := by
    rw [hsup_eq, traceInner_topKProjector_eq_sum_top_eigenvalues heig hkd.le,
      ← dualEigenSum_eq_sum_top_eigenvalues hkd.le heig]
    exact hωStar_opt ωhat hωhat_simp
  have hinf_le : (⨅ ω' : probSimplex L, traceInner (weightedCov Sigma ω'.1) Mhat) ≤
      traceInner (weightedCov Sigma ωStar) Mhat :=
    ciInf_le (bddBelow_traceInner_simplex Sigma Mhat) ⟨ωStar, hωStar⟩
  have hcurv := vu_fantope_curvature_eigengap hk0 hkd heig hMhat_fan
  change (δStar / 2) * ‖PStar - Mhat‖ ^ 2 ≤
    traceInner (weightedCov Sigma ωStar) (PStar - Mhat) at hcurv
  have htr_sub : traceInner (weightedCov Sigma ωStar) (PStar - Mhat) ≤
      C₁ * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * (Real.sqrt u + s) := by
    rw [traceInner_sub_right]; linarith [hsad]
  have hMhat_PStar : ‖Mhat - PStar‖ ^ 2 ≤
      (2 * C₁) * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) / δStar * (Real.sqrt u + s) := by
    rw [norm_sub_rev Mhat PStar]
    have hmul : (δStar / 2) * ‖PStar - Mhat‖ ^ 2 ≤
        C₁ * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * (Real.sqrt u + s) := hcurv.trans htr_sub
    have hdiv := (div_le_div_iff_of_pos_right (by positivity : 0 < δStar / 2)).mpr hmul
    rw [mul_div_cancel_left₀ _ (by positivity : δStar / 2 ≠ 0)] at hdiv
    refine hdiv.trans_eq ?_
    field_simp [hδStar.ne']
  have hPhat_Mhat : ‖Phat - Mhat‖ ^ 2 ≤ ‖Mhat - PStar‖ ^ 2 := by
    rw [norm_sub_rev Mhat PStar]
    exact symmTopKProjector_frobeniusNormSq_le hkd.le (stablePcaAvgM_isHermitian SigmaHat k ηM ηω T)
      hPStar_rk
  have hPhat_PStar : ‖Phat - PStar‖ ^ 2 ≤
      (8 * C₁) * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) / δStar * (Real.sqrt u + s) := by
    have htri : ‖Phat - PStar‖ ≤ ‖Phat - Mhat‖ + ‖Mhat - PStar‖ := by
      have hsplit : Phat - PStar = (Phat - Mhat) + (Mhat - PStar) := by abel
      rw [hsplit]; exact norm_add_le _ _
    have htri2 : ‖Phat - PStar‖ ≤ 2 * ‖Mhat - PStar‖ := by
      have hfn : ‖Phat - Mhat‖ ≤ ‖Mhat - PStar‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hPhat_Mhat
      linarith
    have hsq : ‖Phat - PStar‖ ^ 2 ≤ 4 * ‖Mhat - PStar‖ ^ 2 := by
      calc ‖Phat - PStar‖ ^ 2
        _ ≤ (2 * ‖Mhat - PStar‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri2 2
        _ = 4 * ‖Mhat - PStar‖ ^ 2 := by ring
    calc ‖Phat - PStar‖ ^ 2
      _ ≤ 4 * ‖Mhat - PStar‖ ^ 2 := hsq
      _ ≤ 4 * ((2 * C₁) * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) / δStar *
          (Real.sqrt u + s)) := by gcongr
      _ = (8 * C₁) * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) / δStar * (Real.sqrt u + s) := by ring
  have hτ_abs : |τ| ≤ maxSourceOpNorm SigmaHat * (Mhat - Phat).traceNorm := by
    dsimp only [τ]; rw [stablePcaCert_def, projCertificate_def]
    refine abs_worstCaseExplainedVar_sub_right_le hL0 SigmaHat Mhat Phat fun l ↦ ?_
    rw [← traceInner_sub_right]
    have hsymm_diff : (Mhat - Phat).IsSymm :=
      (isSymm_of_mem_fantope hMhat_fan).sub (isSymm_of_mem_rankKProjectors hPhat_rk)
    exact (abs_traceInner_le_spectralNorm_mul_traceNorm (SigmaHat l) hsymm_diff).trans
      (mul_le_mul_of_nonneg_right (spectralNorm_le_maxSourceOpNorm SigmaHat l)
        (Mhat - Phat).traceNorm_nonneg)
  have hmax_nn : 0 ≤ maxSourceOpNorm Sigma := maxSourceOpNorm_nonneg hL0 Sigma
  have hτ_sq : τ ^ 2 ≤
      (8 * Crho ^ 2 * C₁) * σ ^ 6 * (maxSourceOpNorm Sigma) ^ 3 * ((k : ℝ) ^ 2 / δStar) *
        (Real.sqrt u + s) := by
    have hρhat_nn : 0 ≤ maxSourceOpNorm SigmaHat := maxSourceOpNorm_nonneg hL0 SigmaHat
    have hsq1 : τ ^ 2 ≤ (maxSourceOpNorm SigmaHat) ^ 2 * (Mhat - Phat).traceNorm ^ 2 := by
      simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg τ) hτ_abs 2
    have htr_sq : (Mhat - Phat).traceNorm ^ 2 ≤ 4 * (k : ℝ) * ‖Mhat - Phat‖ ^ 2 :=
      traceNorm_sq_sub_symmTopKProjector_le hkd.le hMhat_fan
    have hMhat_Phat_le : ‖Mhat - Phat‖ ^ 2 ≤
        (2 * C₁) * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) / δStar * (Real.sqrt u + s) := by
      rw [norm_sub_rev]; exact hPhat_Mhat.trans hMhat_PStar
    have htr_bound : (Mhat - Phat).traceNorm ^ 2 ≤
        (8 * C₁) * σ ^ 2 * maxSourceOpNorm Sigma * ((k : ℝ) ^ 2 / δStar) * (Real.sqrt u + s) :=
      htr_sq.trans ((mul_le_mul_of_nonneg_left hMhat_Phat_le (by positivity)).trans_eq (by ring))
    have hρhat_sq : (maxSourceOpNorm SigmaHat) ^ 2 ≤
        Crho ^ 2 * σ ^ 4 * (maxSourceOpNorm Sigma) ^ 2 :=
      (pow_le_pow_left₀ hρhat_nn hρ_hat 2).trans_eq (by ring)
    calc τ ^ 2
      _ ≤ (maxSourceOpNorm SigmaHat) ^ 2 * (Mhat - Phat).traceNorm ^ 2 := hsq1
      _ ≤ (Crho ^ 2 * σ ^ 4 * (maxSourceOpNorm Sigma) ^ 2) *
          ((8 * C₁) * σ ^ 2 * maxSourceOpNorm Sigma * ((k : ℝ) ^ 2 / δStar) *
            (Real.sqrt u + s)) :=
        mul_le_mul hρhat_sq htr_bound (sq_nonneg _) (by positivity)
      _ = (8 * Crho ^ 2 * C₁) * σ ^ 6 * (maxSourceOpNorm Sigma) ^ 3 * ((k : ℝ) ^ 2 / δStar) *
          (Real.sqrt u + s) := by ring
  have hrk_low : 0 ≤ (⨆ P : rankKProjectors d k, worstCaseExplainedVar Sigma P.1) -
      worstCaseExplainedVar Sigma Phat :=
    sub_nonneg.mpr (le_ciSup (bddAbove_wc_rankK (k := k) hL0 Sigma) ⟨Phat, hPhat_rk⟩)
  have hδ_le_ρ : δStar ≤ maxSourceOpNorm Sigma := by
    have hcov_psd : (weightedCov Sigma ωStar).PosSemidef :=
      posSemidef_weightedCov hSigma_psd (mem_probSimplex_iff_coords.mp hωStar).1
    have hlamk_nn : 0 ≤ lam ⟨k, hkd⟩ :=
      eigenvalues_nonneg_of_isSortedEigenDecomp_posSemidef heig hcov_psd ⟨k, hkd⟩
    have hlam_top : lam ⟨k - 1, (Nat.sub_le k 1).trans_lt hkd⟩ ≤
        Matrix.spectralNorm (weightedCov Sigma ωStar) :=
      (le_abs_self _).trans (abs_eigenvalue_le_spectralNorm_of_isSortedEigenDecomp heig _)
    exact (sub_le_self _ hlamk_nn).trans
      (hlam_top.trans (spectralNorm_weightedCov_le_maxSourceOpNorm hL0 Sigma hωStar))
  have hρ_pos : 0 < maxSourceOpNorm Sigma := hδStar.trans_le hδ_le_ρ
  have hσ_one : 1 ≤ σ := by
    have hσ1 : 1 ≤ σ ^ 2 := hσ_lb hρ_pos
    nlinarith [hσ_nn, hσ1]
  have hρ_le_sqrt : maxSourceOpNorm Sigma ≤ Real.sqrt ((maxSourceOpNorm Sigma) ^ 3 / δStar) := by
    have hratio_ge : 1 ≤ Real.sqrt (maxSourceOpNorm Sigma / δStar) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div hδStar).mpr hδ_le_ρ)
    have hsq : Real.sqrt ((maxSourceOpNorm Sigma) ^ 3 / δStar) =
        maxSourceOpNorm Sigma * Real.sqrt (maxSourceOpNorm Sigma / δStar) := by
      have hrew : (maxSourceOpNorm Sigma) ^ 3 / δStar =
          (maxSourceOpNorm Sigma) ^ 2 * (maxSourceOpNorm Sigma / δStar) := by ring
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hρ_pos.le]
    rw [hsq]; exact le_mul_of_one_le_right hρ_pos.le hratio_ge
  have hs_nn : 0 ≤ s := by
    dsimp only [s]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk0
    have hlogL : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast hL.le)
    have hlogdk : 0 ≤ Real.log ((d : ℝ) / (k : ℝ)) :=
      Real.log_nonneg ((one_le_div hk_pos).mpr (by exact_mod_cast hkd.le))
    positivity
  have hgap_triv : (⨆ P : rankKProjectors d k, worstCaseExplainedVar Sigma P.1) -
      worstCaseExplainedVar Sigma Phat ≤ maxSourceOpNorm Sigma * (k : ℝ) := by
    have hsup_le : (⨆ P : rankKProjectors d k, worstCaseExplainedVar Sigma P.1) ≤
        maxSourceOpNorm Sigma * (k : ℝ) := by
      refine ciSup_le fun P ↦ ?_
      exact (worstCaseExplainedVar_le Sigma P.1 ⟨0, hL0⟩).trans
        ((le_abs_self _).trans ((abs_traceInner_le_spectralNorm_mul_of_mem_fantope _
          (rankKProjectors_subset_fantope d k P.2)).trans
          (mul_le_mul_of_nonneg_right (spectralNorm_le_maxSourceOpNorm Sigma ⟨0, hL0⟩)
            (Nat.cast_nonneg k))))
    have hPhat_nn : 0 ≤ worstCaseExplainedVar Sigma Phat := by
      have _ : Nonempty (Fin L) := Fin.pos_iff_nonempty.mp hL0
      rw [worstCaseExplainedVar_def]
      exact le_ciInf fun l ↦
        traceInner_nonneg_of_posSemidef (hSigma_psd l) (posSemidef_of_mem_rankKProjectors hPhat_rk)
    linarith
  have hfourth := gap_fourth_root_of_bounds Crho C₁ hC₁ hσ_one hmax_nn hδStar (Nat.cast_nonneg k)
    hu_nn hu_le hs_nn hρ_le_sqrt hgap_triv hproj hτ_sq
  exact ⟨hMhat_PStar, hPhat_Mhat, hPhat_PStar, hτ_sq, hrk_low, hfourth⟩

end DeterministicBridges

/-! ### 3. High-Probability Statistical Convergence Theorems -/

section StatisticalConvergenceTheorems

open scoped Matrix.Norms.Frobenius

private lemma subgaussian_opt_proj_event :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {L d k T : ℕ} {n : Fin L → ℕ} {n_min : ℕ}
        {X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ}
        {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} {σ : ℝ},
        SubgaussianSourceSamples μ n X Sigma σ →
        1 < L → 0 < k → k < d → 0 < T → d ≤ n_min → (∀ l : Fin L, n_min ≤ n l) →
        ∀ {t : ℝ}, t ∈ Set.Icc 0 ((n_min : ℝ) - (d : ℝ)) →
          1 - 2 * (L : ℝ) * Real.exp (-t) ≤
            μ.real {ω |
              let SigmaHat := empiricalSourceCov X ω
              let ηM := stablePcaStepM SigmaHat k
              let ηω := stablePcaStepOmega SigmaHat k
              let Mhat := stablePcaAvgM SigmaHat k ηM ηω T
              let ωhat := stablePcaAvgOmega SigmaHat k ηM ηω T
              let Phat := stablePcaProjM SigmaHat k ηM ηω T
              let τ := stablePcaCert SigmaHat k ηM ηω T
              let u := ((d : ℝ) + t) / (n_min : ℝ)
              let s :=
                Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) / (T : ℝ)
              let C₁ := 8 + 16 * C₀
              maxSourceOpNorm SigmaHat ≤ (1 + 2 * C₀) * σ ^ 2 * maxSourceOpNorm Sigma ∧
                (0 ≤ (⨆ M : fantope d k, worstCaseExplainedVar Sigma M.1) -
                    worstCaseExplainedVar Sigma Mhat ∧
                  (⨆ M : fantope d k, worstCaseExplainedVar Sigma M.1) -
                      worstCaseExplainedVar Sigma Mhat ≤
                    C₁ * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * (Real.sqrt u + s)) ∧
                (0 ≤ (⨆ P : rankKProjectors d k, worstCaseExplainedVar Sigma P.1) -
                    worstCaseExplainedVar Sigma Phat ∧
                  (⨆ P : rankKProjectors d k, worstCaseExplainedVar Sigma P.1) -
                      worstCaseExplainedVar Sigma Phat ≤
                    C₁ * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * (Real.sqrt u + s) + τ) ∧
                ((⨆ M : fantope d k, traceInner (weightedCov Sigma ωhat) M.1) -
                    (⨅ ω' : probSimplex L, traceInner (weightedCov Sigma ω'.1) Mhat) ≤
                  C₁ * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) * (Real.sqrt u + s))} := by
  obtain ⟨C₀, hC₀_pos, hconc⟩ := exists_const_subgaussian_obj_val_diff
  refine ⟨C₀, hC₀_pos, ?_⟩
  intro Ω _ μ _ L d k T n n_min X Sigma σ h_sub hL hk0 hkd hT hd_n hn t ht
  have hn_pos : 0 < n_min := lt_of_lt_of_le (lt_trans hk0 hkd) hd_n
  have hn_all : ∀ l : Fin L, 0 < n l := fun l ↦ lt_of_lt_of_le hn_pos (hn l)
  have hu_nn : 0 ≤ ((d : ℝ) + t) / (n_min : ℝ) := by have : 0 ≤ t := ht.1; positivity
  have hu_le : ((d : ℝ) + t) / (n_min : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hn_pos)).mpr (by linarith [ht.2])
  refine (hconc (k := k) h_sub hn hn_pos ht.1).trans (measureReal_mono fun ω hω ↦ ?_)
  exact stablePca_opt_and_proj_gap_of_concentration hL hk0 hkd hT
    (fun l ↦ isSymm_empiricalCov (X l) ω) hC₀_pos hu_nn hu_le
    (h_sub.one_le_sigma_sq_of_maxSourceOpNorm_pos hn_all) hω.1

private lemma subgaussian_eigengap_event :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {L d k T : ℕ} {n : Fin L → ℕ} {n_min : ℕ}
        {X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ}
        {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} {σ : ℝ},
        SubgaussianSourceSamples μ n X Sigma σ →
        1 < L → 0 < k → ∀ (hkd : k < d), 0 < T → d ≤ n_min → (∀ l : Fin L, n_min ≤ n l) →
        ∀ {ωStar : Fin L → ℝ}, ωStar ∈ probSimplex L →
        (∀ ω' ∈ probSimplex L, dualEigenSum Sigma k ωStar ≤ dualEigenSum Sigma k ω') →
        ∀ {lam : Fin d → ℝ} {U : Matrix (Fin d) (Fin d) ℝ},
        Matrix.IsSortedEigenDecomp (weightedCov Sigma ωStar) lam U →
        0 < lam ⟨k - 1, (Nat.sub_le k 1).trans_lt hkd⟩ - lam ⟨k, hkd⟩ →
        ∀ {t : ℝ}, t ∈ Set.Icc 0 ((n_min : ℝ) - (d : ℝ)) →
          1 - 2 * (L : ℝ) * Real.exp (-t) ≤
            μ.real {ω |
              let SigmaHat := empiricalSourceCov X ω
              let ηM := stablePcaStepM SigmaHat k
              let ηω := stablePcaStepOmega SigmaHat k
              let Phat := stablePcaProjM SigmaHat k ηM ηω T
              let τ := stablePcaCert SigmaHat k ηM ηω T
              let PStar := topKProjector k U
              let δStar := lam ⟨k - 1, (Nat.sub_le k 1).trans_lt hkd⟩ - lam ⟨k, hkd⟩
              let u := ((d : ℝ) + t) / (n_min : ℝ)
              let s :=
                Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) / (T : ℝ)
              let Crho := 1 + 2 * C₀
              let C₁ := 8 + 16 * C₀
              ‖Phat - PStar‖ ^ 2 ≤
                  (8 * C₁) * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) / δStar *
                    (Real.sqrt u + s) ∧
                τ ^ 2 ≤
                  (8 * Crho ^ 2 * C₁) * σ ^ 6 * (maxSourceOpNorm Sigma) ^ 3 *
                    ((k : ℝ) ^ 2 / δStar) * (Real.sqrt u + s) ∧
                (0 ≤ (⨆ P : rankKProjectors d k, worstCaseExplainedVar Sigma P.1) -
                    worstCaseExplainedVar Sigma Phat ∧
                  (⨆ P : rankKProjectors d k, worstCaseExplainedVar Sigma P.1) -
                      worstCaseExplainedVar Sigma Phat ≤
                    (C₁ + Real.sqrt (8 * Crho ^ 2 * C₁) + 1) * σ ^ 3 *
                      Real.sqrt ((maxSourceOpNorm Sigma) ^ 3 / δStar) * (k : ℝ) *
                      (u ^ (1 / 4 : ℝ) + s ^ (1 / 2 : ℝ)))} := by
  obtain ⟨C₀, hC₀_pos, hconc⟩ := subgaussian_opt_proj_event
  refine ⟨C₀, hC₀_pos, ?_⟩
  intro Ω _ μ _ L d k T n n_min X Sigma σ h_sub hL hk0 hkd hT hd_n hn
    ωStar hωStar hωStar_opt lam U heig hδStar t ht
  have hn_pos : 0 < n_min := lt_of_lt_of_le (lt_trans hk0 hkd) hd_n
  have hn_all : ∀ l : Fin L, 0 < n l := fun l ↦ lt_of_lt_of_le hn_pos (hn l)
  have hu_nn : 0 ≤ ((d : ℝ) + t) / (n_min : ℝ) := by have : 0 ≤ t := ht.1; positivity
  have hu_le : ((d : ℝ) + t) / (n_min : ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hn_pos)).mpr (by linarith [ht.2])
  refine (hconc h_sub hL hk0 hkd hT hd_n hn ht).trans (measureReal_mono fun ω hω ↦ ?_)
  have heig_conv := stablePca_eigengap_conv_of_saddle_gap hL hk0 hkd hT
    (fun l ↦ isSymm_empiricalCov (X l) ω) (fun l ↦ h_sub.posSemidef_of_pos l (hn_all l))
    (1 + 2 * C₀) (8 + 16 * C₀) h_sub.sigma_nonneg (by positivity) hu_nn hu_le
    (h_sub.one_le_sigma_sq_of_maxSourceOpNorm_pos hn_all) hωStar hωStar_opt heig hδStar
    hω.1 hω.2.2.2 hω.2.2.1.2
  exact ⟨heig_conv.2.2.1, heig_conv.2.2.2.1, heig_conv.2.2.2.2⟩

/-- **Repaired Theorem 2 (`\label{thm: new conv}`)**: under `SubgaussianSourceSamples`
(`\label{cond: subgauss}`), `1 < L`, `0 < k < d`, `0 < T`, `d ≤ n_min ≤ n l`, and
`t ∈ [0, n_min - d]`, there exists a universal constant `C > 0` such that with probability at least
`1 - 2 * L * exp (-t)`, the Fantope-relaxed Mirror-Prox output `Mhat ω` satisfies
`0 ≤ gap ≤ C * σ ^ 2 * maxSourceOpNorm Sigma * k * (√((d + t) / n_min) + √(k log(d/k) log L) / T)`.
-/
theorem exists_const_subgaussian_opt_gap :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {L d k T : ℕ} {n : Fin L → ℕ} {n_min : ℕ}
        {X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ}
        {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} {σ : ℝ},
        SubgaussianSourceSamples μ n X Sigma σ →
        1 < L → 0 < k → k < d → 0 < T → d ≤ n_min → (∀ l : Fin L, n_min ≤ n l) →
        ∀ {t : ℝ}, t ∈ Set.Icc 0 ((n_min : ℝ) - (d : ℝ)) →
          let Mhat : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦
            let SigmaHat := empiricalSourceCov X ω
            stablePcaAvgM SigmaHat k (stablePcaStepM SigmaHat k)
              (stablePcaStepOmega SigmaHat k) T
          1 - 2 * (L : ℝ) * Real.exp (-t) ≤
            μ.real {ω |
              0 ≤ (⨆ M : fantope d k, worstCaseExplainedVar Sigma M.1) -
                  worstCaseExplainedVar Sigma (Mhat ω) ∧
                (⨆ M : fantope d k, worstCaseExplainedVar Sigma M.1) -
                    worstCaseExplainedVar Sigma (Mhat ω) ≤
                  C * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) *
                    (Real.sqrt (((d : ℝ) + t) / (n_min : ℝ)) +
                      Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) /
                        (T : ℝ))} := by
  obtain ⟨C₀, hC₀_pos, hconc⟩ := subgaussian_opt_proj_event
  refine ⟨8 + 16 * C₀, by positivity, ?_⟩
  intro Ω _ μ _ L d k T n n_min X Sigma σ h_sub hL hk0 hkd hT hd_n hn t ht
  exact (hconc h_sub hL hk0 hkd hT hd_n hn ht).trans (measureReal_mono fun ω hω ↦ hω.2.1)

/-- **Repaired Theorem 3 (`\label{thm: global conv rates alg}`)**: under the conditions of
`exists_const_subgaussian_opt_gap`, there exists a universal constant `C > 0` such that with
probability at least `1 - 2 * L * exp (-t)`, the projected rank-`k` output `Phat ω` and
certificate `τ ω` satisfy `0 ≤ gap ≤ C * σ ^ 2 * maxSourceOpNorm Sigma * k * (√((d + t) / n_min) +
√(k log(d/k) log L) / T) + τ ω`. -/
theorem exists_const_subgaussian_proj_opt_gap :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {L d k T : ℕ} {n : Fin L → ℕ} {n_min : ℕ}
        {X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ}
        {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} {σ : ℝ},
        SubgaussianSourceSamples μ n X Sigma σ →
        1 < L → 0 < k → k < d → 0 < T → d ≤ n_min → (∀ l : Fin L, n_min ≤ n l) →
        ∀ {t : ℝ}, t ∈ Set.Icc 0 ((n_min : ℝ) - (d : ℝ)) →
          let Phat : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦
            let SigmaHat := empiricalSourceCov X ω
            stablePcaProjM SigmaHat k (stablePcaStepM SigmaHat k)
              (stablePcaStepOmega SigmaHat k) T
          let τ : Ω → ℝ := fun ω ↦
            let SigmaHat := empiricalSourceCov X ω
            stablePcaCert SigmaHat k (stablePcaStepM SigmaHat k)
              (stablePcaStepOmega SigmaHat k) T
          1 - 2 * (L : ℝ) * Real.exp (-t) ≤
            μ.real {ω |
              0 ≤ (⨆ P : rankKProjectors d k, worstCaseExplainedVar Sigma P.1) -
                  worstCaseExplainedVar Sigma (Phat ω) ∧
                (⨆ P : rankKProjectors d k, worstCaseExplainedVar Sigma P.1) -
                    worstCaseExplainedVar Sigma (Phat ω) ≤
                  C * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) *
                    (Real.sqrt (((d : ℝ) + t) / (n_min : ℝ)) +
                      Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) /
                        (T : ℝ)) + τ ω} := by
  obtain ⟨C₀, hC₀_pos, hconc⟩ := subgaussian_opt_proj_event
  refine ⟨8 + 16 * C₀, by positivity, ?_⟩
  intro Ω _ μ _ L d k T n n_min X Sigma σ h_sub hL hk0 hkd hT hd_n hn t ht
  exact (hconc h_sub hL hk0 hkd hT hd_n hn ht).trans (measureReal_mono fun ω hω ↦ hω.2.2.1)

/-- **Repaired Theorem 5 (`\label{thm: conv for tau}`)**: under the conditions of
`exists_const_subgaussian_proj_opt_gap` together with an optimal dual mixture
`ωStar ∈ probSimplex L` exhibiting an eigengap `δStar = lam ⟨k - 1, _⟩ - lam ⟨k, hkd⟩ > 0`, there
exists a universal constant `C > 0` such that with probability at least `1 - 2 * L * exp (-t)`,
`(τ ω) ^ 2 ≤ C * σ ^ 6 * (maxSourceOpNorm Sigma) ^ 3 * (k ^ 2 / δStar) *
(√((d + t) / n_min) + √(k log(d/k) log L) / T)`. -/
theorem exists_const_subgaussian_cert_sq_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {L d k T : ℕ} {n : Fin L → ℕ} {n_min : ℕ}
        {X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ}
        {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} {σ : ℝ},
        SubgaussianSourceSamples μ n X Sigma σ →
        1 < L → 0 < k → ∀ (hkd : k < d), 0 < T → d ≤ n_min → (∀ l : Fin L, n_min ≤ n l) →
        ∀ {ωStar : Fin L → ℝ}, ωStar ∈ probSimplex L →
        (∀ ω' ∈ probSimplex L, dualEigenSum Sigma k ωStar ≤ dualEigenSum Sigma k ω') →
        ∀ {lam : Fin d → ℝ} {U : Matrix (Fin d) (Fin d) ℝ},
        Matrix.IsSortedEigenDecomp (weightedCov Sigma ωStar) lam U →
        0 < lam ⟨k - 1, (Nat.sub_le k 1).trans_lt hkd⟩ - lam ⟨k, hkd⟩ →
        ∀ {t : ℝ}, t ∈ Set.Icc 0 ((n_min : ℝ) - (d : ℝ)) →
          let δStar : ℝ := lam ⟨k - 1, (Nat.sub_le k 1).trans_lt hkd⟩ - lam ⟨k, hkd⟩
          let τ : Ω → ℝ := fun ω ↦
            let SigmaHat := empiricalSourceCov X ω
            stablePcaCert SigmaHat k (stablePcaStepM SigmaHat k)
              (stablePcaStepOmega SigmaHat k) T
          1 - 2 * (L : ℝ) * Real.exp (-t) ≤
            μ.real {ω |
              (τ ω) ^ 2 ≤
                C * σ ^ 6 * (maxSourceOpNorm Sigma) ^ 3 * ((k : ℝ) ^ 2 / δStar) *
                  (Real.sqrt (((d : ℝ) + t) / (n_min : ℝ)) +
                    Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) /
                      (T : ℝ))} := by
  obtain ⟨C₀, hC₀_pos, hev⟩ := subgaussian_eigengap_event
  refine ⟨8 * (1 + 2 * C₀) ^ 2 * (8 + 16 * C₀), by positivity, ?_⟩
  intro Ω _ μ _ L d k T n n_min X Sigma σ h_sub hL hk0 hkd hT hd_n hn
    ωStar hωStar hωStar_opt lam U heig hδStar t ht
  exact (hev h_sub hL hk0 hkd hT hd_n hn hωStar hωStar_opt heig hδStar ht).trans
    (measureReal_mono fun ω hω ↦ hω.2.1)

/-- **Repaired Theorem 6 (`\label{thm: point convergence}`)**: under the eigengap assumptions of
`exists_const_subgaussian_cert_sq_le`, let `PStar = topKProjector k U` be the unique optimal
rank-`k` projector. There exists a universal constant `C > 0` such that with probability at least
`1 - 2 * L * exp (-t)`,
`‖Phat ω - PStar‖ ^ 2 ≤ C * σ ^ 2 * maxSourceOpNorm Sigma * k / δStar *
(√((d + t) / n_min) + √(k log(d/k) log L) / T)`. -/
theorem exists_const_subgaussian_proj_point_conv :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {L d k T : ℕ} {n : Fin L → ℕ} {n_min : ℕ}
        {X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ}
        {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} {σ : ℝ},
        SubgaussianSourceSamples μ n X Sigma σ →
        1 < L → 0 < k → ∀ (hkd : k < d), 0 < T → d ≤ n_min → (∀ l : Fin L, n_min ≤ n l) →
        ∀ {ωStar : Fin L → ℝ}, ωStar ∈ probSimplex L →
        (∀ ω' ∈ probSimplex L, dualEigenSum Sigma k ωStar ≤ dualEigenSum Sigma k ω') →
        ∀ {lam : Fin d → ℝ} {U : Matrix (Fin d) (Fin d) ℝ},
        Matrix.IsSortedEigenDecomp (weightedCov Sigma ωStar) lam U →
        0 < lam ⟨k - 1, (Nat.sub_le k 1).trans_lt hkd⟩ - lam ⟨k, hkd⟩ →
        ∀ {t : ℝ}, t ∈ Set.Icc 0 ((n_min : ℝ) - (d : ℝ)) →
          let δStar : ℝ := lam ⟨k - 1, (Nat.sub_le k 1).trans_lt hkd⟩ - lam ⟨k, hkd⟩
          let Phat : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦
            let SigmaHat := empiricalSourceCov X ω
            stablePcaProjM SigmaHat k (stablePcaStepM SigmaHat k)
              (stablePcaStepOmega SigmaHat k) T
          let PStar : Matrix (Fin d) (Fin d) ℝ := topKProjector k U
          1 - 2 * (L : ℝ) * Real.exp (-t) ≤
            μ.real {ω |
              ‖Phat ω - PStar‖ ^ 2 ≤
                C * σ ^ 2 * maxSourceOpNorm Sigma * (k : ℝ) / δStar *
                  (Real.sqrt (((d : ℝ) + t) / (n_min : ℝ)) +
                    Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) /
                      (T : ℝ))} := by
  obtain ⟨C₀, hC₀_pos, hev⟩ := subgaussian_eigengap_event
  refine ⟨8 * (8 + 16 * C₀), by positivity, ?_⟩
  intro Ω _ μ _ L d k T n n_min X Sigma σ h_sub hL hk0 hkd hT hd_n hn
    ωStar hωStar hωStar_opt lam U heig hδStar t ht
  exact (hev h_sub hL hk0 hkd hT hd_n hn hωStar hωStar_opt heig hδStar ht).trans
    (measureReal_mono fun ω hω ↦ hω.1)

/-- **Equation (23) (`\label{eq: conv rate of obj original stablepca}`)**: combining Repaired
Theorems 3 and 5 under the eigengap `0 < δStar`, there exists a universal constant `C > 0` such that
with probability at least `1 - 2 * L * exp (-t)`,
`0 ≤ gap ≤ C * σ ^ 3 * √((maxSourceOpNorm Sigma) ^ 3 / δStar) * k *
(((d + t) / n_min) ^ (1 / 4) + (√(k log(d/k) log L) / T) ^ (1 / 2))`. -/
theorem exists_const_subgaussian_original_opt_gap_fourth_root :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {L d k T : ℕ} {n : Fin L → ℕ} {n_min : ℕ}
        {X : ∀ l : Fin L, Fin (n l) → Ω → Fin d → ℝ}
        {Sigma : Fin L → Matrix (Fin d) (Fin d) ℝ} {σ : ℝ},
        SubgaussianSourceSamples μ n X Sigma σ →
        1 < L → 0 < k → ∀ (hkd : k < d), 0 < T → d ≤ n_min → (∀ l : Fin L, n_min ≤ n l) →
        ∀ {ωStar : Fin L → ℝ}, ωStar ∈ probSimplex L →
        (∀ ω' ∈ probSimplex L, dualEigenSum Sigma k ωStar ≤ dualEigenSum Sigma k ω') →
        ∀ {lam : Fin d → ℝ} {U : Matrix (Fin d) (Fin d) ℝ},
        Matrix.IsSortedEigenDecomp (weightedCov Sigma ωStar) lam U →
        0 < lam ⟨k - 1, (Nat.sub_le k 1).trans_lt hkd⟩ - lam ⟨k, hkd⟩ →
        ∀ {t : ℝ}, t ∈ Set.Icc 0 ((n_min : ℝ) - (d : ℝ)) →
          let Phat : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦
            let SigmaHat := empiricalSourceCov X ω
            stablePcaProjM SigmaHat k (stablePcaStepM SigmaHat k)
              (stablePcaStepOmega SigmaHat k) T
          let δStar : ℝ := lam ⟨k - 1, (Nat.sub_le k 1).trans_lt hkd⟩ - lam ⟨k, hkd⟩
          1 - 2 * (L : ℝ) * Real.exp (-t) ≤
            μ.real {ω |
              0 ≤ (⨆ P : rankKProjectors d k, worstCaseExplainedVar Sigma P.1) -
                  worstCaseExplainedVar Sigma (Phat ω) ∧
                (⨆ P : rankKProjectors d k, worstCaseExplainedVar Sigma P.1) -
                    worstCaseExplainedVar Sigma (Phat ω) ≤
                  C * σ ^ 3 * Real.sqrt ((maxSourceOpNorm Sigma) ^ 3 / δStar) * (k : ℝ) *
                    ((((d : ℝ) + t) / (n_min : ℝ)) ^ (1 / 4 : ℝ) +
                      (Real.sqrt ((k : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) * Real.log (L : ℝ)) /
                        (T : ℝ)) ^ (1 / 2 : ℝ))} := by
  obtain ⟨C₀, hC₀_pos, hev⟩ := subgaussian_eigengap_event
  refine ⟨(8 + 16 * C₀) + Real.sqrt (8 * (1 + 2 * C₀) ^ 2 * (8 + 16 * C₀)) + 1,
    by positivity, ?_⟩
  intro Ω _ μ _ L d k T n n_min X Sigma σ h_sub hL hk0 hkd hT hd_n hn
    ωStar hωStar hωStar_opt lam U heig hδStar t ht
  exact (hev h_sub hL hk0 hkd hT hd_n hn hωStar hωStar_opt heig hδStar ht).trans
    (measureReal_mono fun ω hω ↦ hω.2.2)

end StatisticalConvergenceTheorems

end Papers.arxiv_2505_00940

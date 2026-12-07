module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Vega-Sánchez, V. H. Garzón Pacheco,
   N. V. Orozco Garzón, H. R. Carvajal Mora, F. J. López-Martínez, "Understanding the Role of
   Phase and Position Design in Fluid Reconfigurable Intelligent Surfaces", arXiv:2511.18663
   (v1), https://arxiv.org/abs/2511.18663. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2511_18663.ComparativeBenchmark

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Spatial Correlation and Diversity Advantage Over Compact RIS

Formalization of the spatial correlation and diversity-order benchmark findings (Abstract item (iii)
and Section 5) of J. D. Vega-Sánchez, V. H. Garzón Pacheco, N. V. Orozco Garzón,
H. R. Carvajal Mora, and F. J. López-Martínez, *Understanding the Role of Phase and Position
Design in Fluid Reconfigurable Intelligent Surfaces* (`main.tex`,
`arXiv:2511.18663v1`), proved under standard Lean axioms, together with a joint intended-domain
non-vacuity witness spanning Sections 2–5.

## Main declarations

* **Finding (iii) — Spatial Correlation & Diversity Advantage Over Compact RIS**:
  `allOnesMatrix`, `jakesCorrMatrixComplex_compactRisConfig_zero`,
  `tendsto_jakesCorrMatrixComplex_compactRisConfig_allOnes`,
  `frisUserChannelLaw_allOnes_eq_map_const`, `coherentChannelMag_const_finOne`,
  `variance_coherentChannelMag_correlated`, `variance_correlated_eq_mul_variance_uncorrelated`,
  `variance_uncorrelated_lt_variance_correlated`, `uncorrelated_outage_le_pow`,
  `correlated_outage_eq_scaled`, `uncorrelated_outageProb_le_pow`,
  `correlated_outageProb_eq_scaled_snr`.
* **General-`L` MISO Extensions (Findings (ii) & (iii))**:
  `hasLaw_mulVec_of_iIndepFun_properComplexGaussian`,
  `variance_coherentChannelMag_uncorrelated_miso`,
  `variance_coherentChannelMag_correlated_miso`,
  `variance_correlated_eq_mul_variance_uncorrelated_miso`,
  `variance_uncorrelated_lt_variance_correlated_miso`,
  `integral_coherentSNR_uncorrelated_miso`, `coherentChannelMag_const`, `optChannelMag_const`,
  `correlated_optChannelMag_outageProb_eq_scaled_snr`,
  `uncorrelated_optChannelMag_outageProb_le_pow`.
* **Joint Intended-Domain Non-Vacuity Witness**: `joint_intended_domain_witness`.

## Source correspondence

* `main.tex` (`arXiv:2511.18663v1`):
  - Abstract (ii)–(iii) & Section 5 (Fig. 2c, Fig. 3):
    `jakesCorrMatrixComplex_compactRisConfig_zero`,
    `tendsto_jakesCorrMatrixComplex_compactRisConfig_allOnes`,
    `frisUserChannelLaw_allOnes_eq_map_const`,
    `variance_correlated_eq_mul_variance_uncorrelated`,
    `variance_uncorrelated_lt_variance_correlated`, `uncorrelated_outage_le_pow`,
    `correlated_outage_eq_scaled`, `uncorrelated_outageProb_le_pow`,
    `correlated_outageProb_eq_scaled_snr`, `variance_coherentChannelMag_uncorrelated_miso`,
    `variance_coherentChannelMag_correlated_miso`,
    `variance_correlated_eq_mul_variance_uncorrelated_miso`,
    `variance_uncorrelated_lt_variance_correlated_miso`,
    `integral_coherentSNR_uncorrelated_miso`, `optChannelMag_const`,
    `correlated_optChannelMag_outageProb_eq_scaled_snr`,
    `uncorrelated_optChannelMag_outageProb_le_pow`.

## Formalization notes

* None in Section 5; the repaired Proposition 1 formula (`proposition1_repaired`) used in
  `joint_intended_domain_witness` is documented in
  `Papers/arxiv_2511_18663/PerformanceAnalysis.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_18663

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ComplexOrder ENNReal Matrix NNReal Topology

/-! ### 1. Finding (iii): Spatial Correlation & Diversity Advantage Over Compact RIS -/

/-- `M × M` all-ones correlation matrix representing full spatial correlation (`ρ = 1`). -/
@[expose] def allOnesMatrix (M : ℕ) : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun _ _ ↦ 1

/-- Definitional unfolding of `allOnesMatrix`. -/
lemma allOnesMatrix_def (M : ℕ) : allOnesMatrix M = Matrix.of fun _ _ ↦ 1 := rfl

/-- Entry evaluation of `allOnesMatrix`. -/
@[simp, grind =]
lemma allOnesMatrix_apply (M : ℕ) (a b : Fin M) : allOnesMatrix M a b = 1 := rfl

/-- At zero element spacing `dComp = 0`, the Compact RIS Jakes' correlation matrix degenerates
to the all-ones matrix `allOnesMatrix (Mh * Mv)`. -/
theorem jakesCorrMatrixComplex_compactRisConfig_zero (Mh Mv : ℕ) (lam : ℝ) :
    jakesCorrMatrixComplex lam (compactRisConfig Mh Mv 0) = allOnesMatrix (Mh * Mv) := by
  ext a b
  have hdist : dist (compactRisConfig Mh Mv 0 a) (compactRisConfig Mh Mv 0 b) = 0 := by
    have hle := dist_compactRisConfig_le_mul (Mh := Mh) (Mv := Mv) le_rfl a b
    rw [mul_zero] at hle; exact le_antisymm hle dist_nonneg
  simp [jakesCorrMatrixComplex_apply, jakesCorrMatrix_apply, hdist, Real.besselJ_zero]

/-- As the Compact RIS element spacing `d → 0`, every entry of `jakesCorrMatrixComplex` converges
to the corresponding entry of `allOnesMatrix (Mh * Mv)`. -/
theorem tendsto_jakesCorrMatrixComplex_compactRisConfig_allOnes (Mh Mv : ℕ) (lam : ℝ)
    (a b : Fin (Mh * Mv)) :
    Filter.Tendsto (fun d ↦ jakesCorrMatrixComplex lam (compactRisConfig Mh Mv d) a b)
      (nhds 0) (nhds (allOnesMatrix (Mh * Mv) a b)) := by
  rw [allOnesMatrix_apply]; exact tendsto_jakesCorrMatrixComplex_compactRisConfig Mh Mv lam a b

/-- Under full spatial correlation `allOnesMatrix M`, the proper complex Gaussian channel law
collapses to the pushforward of a single scalar proper complex Gaussian along the constant vector
embedding `c ↦ (fun _ ↦ c 0)`. -/
theorem frisUserChannelLaw_allOnes_eq_map_const (M : ℕ) {A β₂ : ℝ} (hA : 0 ≤ A) (hβ₂ : 0 ≤ β₂) :
    TauCeti.Probability.properComplexGaussianMeasure 0 ((A * β₂ : ℂ) • allOnesMatrix M) =
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (Matrix.of fun _ _ : Fin 1 ↦ ((A * β₂ : ℝ) : ℂ))).map (fun c _ ↦ c 0) := by
  let C₁ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ ((A * β₂ : ℝ) : ℂ)
  have hC₁ : C₁.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i; fin_cases j; simp [C₁], fun x ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Pi.star_apply, C₁, Matrix.of_apply]
    have hstar : star (x 0) * x 0 = ((‖x 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have hterm : star (x 0) * (((A * β₂ : ℝ) : ℂ) * x 0) = (((A * β₂) * ‖x 0‖ ^ 2 : ℝ) : ℂ) := by
      calc star (x 0) * (((A * β₂ : ℝ) : ℂ) * x 0)
            = ((A * β₂ : ℝ) : ℂ) * (star (x 0) * x 0) := by ring
        _ = (((A * β₂) * ‖x 0‖ ^ 2 : ℝ) : ℂ) := by rw [hstar, ← Complex.ofReal_mul (A * β₂)]
    rw [hterm]
    exact RCLike.ofReal_nonneg.mpr (mul_nonneg (mul_nonneg hA hβ₂) (sq_nonneg _))
  let L_rep : Matrix (Fin M) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  have hcov : L_rep * C₁ * L_repᴴ = (A * β₂ : ℂ) • allOnesMatrix M := by
    ext i j; simp [L_rep, C₁, allOnesMatrix, Matrix.mul_apply]
  have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : Fin 1 → ℂ) hC₁
    L_rep 0
  rw [show (fun c : Fin 1 → ℂ ↦ L_rep *ᵥ c + 0) = fun c : Fin 1 → ℂ ↦ fun _ : Fin M ↦ c 0 by
      ext c m; simp [L_rep, Matrix.mulVec, dotProduct],
    Matrix.mulVec_zero, add_zero, hcov] at haff
  exact haff.symm

/-- In the fully correlated Compact RIS limit (`h_m = h_0, g_m = g_0` for all `m`),
`coherentChannelMag` equals `M * (‖h_0‖ * ‖g_0‖)`. -/
theorem coherentChannelMag_const_finOne (M : ℕ) (h₀ g₀ : ℂ) :
    coherentChannelMag (fun _ : Fin M ↦ h₀)
      (Matrix.of fun (_ : Fin M) (_ : Fin 1) ↦ g₀) (fun _ ↦ 1) = (M : ℝ) * (‖h₀‖ * ‖g₀‖) := by
  rw [coherentChannelMag_finOne]; simp [Matrix.of_apply]

/-- Variance of `coherentChannelMag` for $L = 1$ in the fully correlated Compact RIS limit
(`h_corr ω m = h₀ ω`, `G_corr ω m 0 = g₀ ω`). -/
theorem variance_coherentChannelMag_correlated {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ} {A β₁ β₂ : ℝ} (hA : 0 < A) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) {h_corr : Ω → Fin M → ℂ} {G_corr : Ω → Matrix (Fin M) (Fin 1) ℂ}
    {h₀ g₀ : Ω → ℂ} (h_eq : ∀ ω m, h_corr ω m = h₀ ω) (g_eq : ∀ ω m, G_corr ω m 0 = g₀ ω)
    (h0_indep : (fun ω ↦ ‖h₀ ω‖) ⟂ᵢ[P] (fun ω ↦ ‖g₀ ω‖))
    (hh0_law : HasLaw (fun ω ↦ ‖h₀ ω‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₂)) P)
    (hg0_law : HasLaw (fun ω ↦ ‖g₀ ω‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₁)) P) :
    variance (fun ω ↦ coherentChannelMag (h_corr ω) (G_corr ω) (fun _ ↦ 1)) P =
      (M : ℝ) ^ 2 * (A * β₁ * (A * β₂) * (1 - Real.pi ^ 2 / 16)) := by
  have hmag : (fun ω ↦ coherentChannelMag (h_corr ω) (G_corr ω) (fun _ ↦ 1)) =
      fun ω ↦ (M : ℝ) * (‖h₀ ω‖ * ‖g₀ ω‖) := by
    ext ω; rw [coherentChannelMag_finOne]
    simp_rw [h_eq, g_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hmag, variance_const_mul, variance_prod_nakagami_one P hA hβ₁ hβ₂ h0_indep hh0_law hg0_law]

/-- Variance inflation under full spatial correlation: the variance of `coherentChannelMag` in
the fully correlated Compact RIS limit equals `M` times the variance in the uncorrelated regime. -/
theorem variance_correlated_eq_mul_variance_uncorrelated {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ} {A β₁ β₂ : ℝ} (hA : 0 < A) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) {h : Ω → Fin M → ℂ} {G : Ω → Matrix (Fin M) (Fin 1) ℂ}
    (h_indep_G : IndepFun h G P) (hh_indep : iIndepFun (fun m ω ↦ h ω m) P)
    (hG_indep : iIndepFun (fun m ω ↦ G ω m 0) P)
    (hh_meas : ∀ m : Fin M, AEMeasurable (fun ω ↦ h ω m) P)
    (hG_meas : ∀ m : Fin M, AEMeasurable (fun ω ↦ G ω m 0) P)
    (hh_law : ∀ m : Fin M,
      HasLaw (fun ω ↦ ‖h ω m‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₂)) P)
    (hG_law : ∀ m : Fin M,
      HasLaw (fun ω ↦ ‖G ω m 0‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₁)) P)
    {h_corr : Ω → Fin M → ℂ} {G_corr : Ω → Matrix (Fin M) (Fin 1) ℂ} {h₀ g₀ : Ω → ℂ}
    (h_eq : ∀ ω m, h_corr ω m = h₀ ω) (g_eq : ∀ ω m, G_corr ω m 0 = g₀ ω)
    (h0_indep : (fun ω ↦ ‖h₀ ω‖) ⟂ᵢ[P] (fun ω ↦ ‖g₀ ω‖))
    (hh0_law : HasLaw (fun ω ↦ ‖h₀ ω‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₂)) P)
    (hg0_law : HasLaw (fun ω ↦ ‖g₀ ω‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₁)) P) :
    variance (fun ω ↦ coherentChannelMag (h_corr ω) (G_corr ω) (fun _ ↦ 1)) P =
      (M : ℝ) * variance (fun ω ↦ coherentChannelMag (h ω) (G ω) (fun _ ↦ 1)) P := by
  rw [variance_coherentChannelMag_correlated P hA hβ₁ hβ₂ h_eq g_eq h0_indep hh0_law hg0_law,
    variance_coherentChannelMag_uncorrelated P hA hβ₁ hβ₂ h_indep_G hh_indep hG_indep
      hh_meas hG_meas hh_law hG_law]; ring

/-- For `M ≥ 2`, the variance of `coherentChannelMag` in the fully correlated Compact RIS limit is
strictly larger than in the uncorrelated regime. -/
theorem variance_uncorrelated_lt_variance_correlated {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ} (hM : 2 ≤ M) {A β₁ β₂ : ℝ} (hA : 0 < A)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) {h : Ω → Fin M → ℂ} {G : Ω → Matrix (Fin M) (Fin 1) ℂ}
    (h_indep_G : IndepFun h G P) (hh_indep : iIndepFun (fun m ω ↦ h ω m) P)
    (hG_indep : iIndepFun (fun m ω ↦ G ω m 0) P)
    (hh_meas : ∀ m : Fin M, AEMeasurable (fun ω ↦ h ω m) P)
    (hG_meas : ∀ m : Fin M, AEMeasurable (fun ω ↦ G ω m 0) P)
    (hh_law : ∀ m : Fin M,
      HasLaw (fun ω ↦ ‖h ω m‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₂)) P)
    (hG_law : ∀ m : Fin M,
      HasLaw (fun ω ↦ ‖G ω m 0‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₁)) P)
    {h_corr : Ω → Fin M → ℂ} {G_corr : Ω → Matrix (Fin M) (Fin 1) ℂ} {h₀ g₀ : Ω → ℂ}
    (h_eq : ∀ ω m, h_corr ω m = h₀ ω) (g_eq : ∀ ω m, G_corr ω m 0 = g₀ ω)
    (h0_indep : (fun ω ↦ ‖h₀ ω‖) ⟂ᵢ[P] (fun ω ↦ ‖g₀ ω‖))
    (hh0_law : HasLaw (fun ω ↦ ‖h₀ ω‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₂)) P)
    (hg0_law : HasLaw (fun ω ↦ ‖g₀ ω‖) (TauCeti.Probability.nakagamiMeasure 1 (A * β₁)) P) :
    variance (fun ω ↦ coherentChannelMag (h ω) (G ω) (fun _ ↦ 1)) P <
      variance (fun ω ↦ coherentChannelMag (h_corr ω) (G_corr ω) (fun _ ↦ 1)) P := by
  rw [variance_correlated_eq_mul_variance_uncorrelated P hA hβ₁ hβ₂ h_indep_G hh_indep hG_indep
      hh_meas hG_meas hh_law hG_law h_eq g_eq h0_indep hh0_law hg0_law,
    variance_coherentChannelMag_uncorrelated P hA hβ₁ hβ₂ h_indep_G hh_indep hG_indep
      hh_meas hG_meas hh_law hG_law]
  have hpi4 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hvar_pos : 0 < (M : ℝ) * (A * β₁ * (A * β₂) * (1 - Real.pi ^ 2 / 16)) := by
    have hM1 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hsub : 0 < 1 - Real.pi ^ 2 / 16 := by linarith
    positivity
  have hM_gt : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  nlinarith

/-- Diversity order $M$ in the uncorrelated regime: for $L = 1$ and $M$ independent element pairs
`(h_m, g_m)` with identical single-element outage probability
`p = P.real {ω | ‖h₀ ω‖ * ‖g₀ ω‖ < τ}`, the coherent channel magnitude outage probability is
bounded above by `p ^ M`. -/
theorem uncorrelated_outage_le_pow {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ}
    {h : Ω → Fin M → ℂ} {G : Ω → Matrix (Fin M) (Fin 1) ℂ} {h₀ g₀ : Ω → ℂ} (τ : ℝ)
    (h_indep : iIndepFun (fun m ω ↦ ‖h ω m‖ * ‖G ω m 0‖) P)
    (h_ident : ∀ m : Fin M,
      IdentDistrib (fun ω ↦ ‖h ω m‖ * ‖G ω m 0‖) (fun ω ↦ ‖h₀ ω‖ * ‖g₀ ω‖) P P) :
    P.real {ω | coherentChannelMag (h ω) (G ω) (fun _ ↦ 1) < τ} ≤
      (P.real {ω | ‖h₀ ω‖ * ‖g₀ ω‖ < τ}) ^ M := by
  have hsub : {ω | coherentChannelMag (h ω) (G ω) (fun _ ↦ 1) < τ} ⊆
      ⋂ m ∈ (Finset.univ : Finset (Fin M)), (fun ω ↦ ‖h ω m‖ * ‖G ω m 0‖) ⁻¹' Set.Iio τ := by
    intro ω hω; rw [Set.mem_ofPred_eq, coherentChannelMag_finOne] at hω
    simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_preimage, Set.mem_Iio]
    exact fun m ↦ (Finset.single_le_sum (f := fun k ↦ ‖h ω k‖ * ‖G ω k 0‖)
      (fun k _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ m)).trans_lt hω
  have hprod_id : ∏ m ∈ (Finset.univ : Finset (Fin M)),
        P.real ((fun ω ↦ ‖h ω m‖ * ‖G ω m 0‖) ⁻¹' Set.Iio τ) =
      ∏ _m ∈ (Finset.univ : Finset (Fin M)), P.real {ω | ‖h₀ ω‖ * ‖g₀ ω‖ < τ} := by
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    rw [measureReal_def, (h_ident m).measure_mem_eq measurableSet_Iio, ← measureReal_def]; rfl
  calc P.real {ω | coherentChannelMag (h ω) (G ω) (fun _ ↦ 1) < τ}
      ≤ P.real (⋂ m ∈ (Finset.univ : Finset (Fin M)),
          (fun ω ↦ ‖h ω m‖ * ‖G ω m 0‖) ⁻¹' Set.Iio τ) := measureReal_mono hsub
    _ = ∏ m ∈ (Finset.univ : Finset (Fin M)),
          P.real ((fun ω ↦ ‖h ω m‖ * ‖G ω m 0‖) ⁻¹' Set.Iio τ) := by
        rw [measureReal_def,
          h_indep.measure_inter_preimage_eq_mul Finset.univ (fun _ _ ↦ measurableSet_Iio),
          ENNReal.toReal_prod]; rfl
    _ = (P.real {ω | ‖h₀ ω‖ * ‖g₀ ω‖ < τ}) ^ M := by
        rw [hprod_id, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Diversity order $1$ in the fully correlated Compact RIS limit: when `h_corr ω m = h₀ ω` and
`G_corr ω m 0 = g₀ ω` for all `m`, the coherent channel magnitude outage event at threshold `τ`
equals the single-element outage event at scaled threshold `τ / M`. -/
theorem correlated_outage_eq_scaled {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {M : ℕ} (hM : 0 < M)
    {h_corr : Ω → Fin M → ℂ} {G_corr : Ω → Matrix (Fin M) (Fin 1) ℂ}
    {h₀ g₀ : Ω → ℂ} (τ : ℝ) (h_eq : ∀ ω m, h_corr ω m = h₀ ω)
    (g_eq : ∀ ω m, G_corr ω m 0 = g₀ ω) :
    P.real {ω | coherentChannelMag (h_corr ω) (G_corr ω) (fun _ ↦ 1) < τ} =
      P.real {ω | ‖h₀ ω‖ * ‖g₀ ω‖ < τ / (M : ℝ)} := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM; congr 1; ext ω
  simp only [Set.mem_ofPred_eq, coherentChannelMag_finOne, h_eq, g_eq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ⟨fun h ↦ (lt_div_iff₀' hM_pos).mpr h, fun h ↦ (lt_div_iff₀' hM_pos).mp h⟩

/-- Rate-based `outageProb` diversity order $M$ in the uncorrelated regime (`L = 1`). -/
theorem uncorrelated_outageProb_le_pow {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M : ℕ} {γBar R : ℝ} (hγ : 0 < γBar)
    {h : Ω → Fin M → ℂ} {G : Ω → Matrix (Fin M) (Fin 1) ℂ} {h₀ g₀ : Ω → ℂ}
    (h_indep : iIndepFun (fun m ω ↦ ‖h ω m‖ * ‖G ω m 0‖) P)
    (h_ident : ∀ m : Fin M,
      IdentDistrib (fun ω ↦ ‖h ω m‖ * ‖G ω m 0‖) (fun ω ↦ ‖h₀ ω‖ * ‖g₀ ω‖) P P) :
    outageProb P (fun ω ↦ coherentChannelMag (h ω) (G ω) (fun _ ↦ 1)) γBar R ≤
      (outageProb P (fun ω ↦ ‖h₀ ω‖ * ‖g₀ ω‖) γBar R) ^ M := by
  rw [outageProb_eq_measureReal_Iio P (Filter.Eventually.of_forall fun _ ↦
      coherentChannelMag_nonneg _ _ _) hγ,
    outageProb_eq_measureReal_Iio P (Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (norm_nonneg _) (norm_nonneg _)) hγ]
  exact uncorrelated_outage_le_pow P (outageThreshold R γBar) h_indep h_ident

/-- Rate-based `outageProb` diversity order $1$ in the fully correlated Compact RIS limit:
increasing `M` acts solely as an `M^2` SNR power scaling `γBar ↦ γBar * M^2` on a single-element
product link. -/
theorem correlated_outageProb_eq_scaled_snr {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {M : ℕ} (hM : 0 < M) {γBar R : ℝ} (hγ : 0 < γBar)
    {h_corr : Ω → Fin M → ℂ} {G_corr : Ω → Matrix (Fin M) (Fin 1) ℂ} {h₀ g₀ : Ω → ℂ}
    (h_eq : ∀ ω m, h_corr ω m = h₀ ω) (g_eq : ∀ ω m, G_corr ω m 0 = g₀ ω) :
    outageProb P (fun ω ↦ coherentChannelMag (h_corr ω) (G_corr ω) (fun _ ↦ 1)) γBar R =
      outageProb P (fun ω ↦ ‖h₀ ω‖ * ‖g₀ ω‖) (γBar * (M : ℝ) ^ 2) R := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  rw [outageProb_eq_measureReal_Iio P (Filter.Eventually.of_forall fun _ ↦
      coherentChannelMag_nonneg _ _ _) hγ,
    outageProb_eq_measureReal_Iio P (Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity : 0 < γBar * (M : ℝ) ^ 2),
    correlated_outage_eq_scaled P hM (outageThreshold R γBar) h_eq g_eq]
  congr 2; ext ω
  simp only [outageThreshold_def, div_mul_eq_div_div, Real.sqrt_div' _ (sq_nonneg (M : ℝ)),
    Real.sqrt_sq hM_pos.le]

/-! ### 2. Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness (`M = 4` elements in `2 × 2` subareas on a `4 × 4`
grid, `L = 2` BS antennas, `Q = 2` mixture components, `A = 1 > 0`, `β₁ = 1 > 0`, `β₂ = 1 > 0`,
`lam = 3 > 0`, `γBar = 10 > 0`, `R = 1 > 0`): simultaneously inhabits `IsFeasiblePositionConfig`
for Conventional RIS and a distinct FRIS configuration, `IsProbabilityMeasure` for
`frisUserChannelLaw`, `bsFrisColumnLaw`, and `nakagamiMixtureMeasure 2 uniformSimplexTwo`, and
`proposition1_repaired` with `0 < outageProb < 1`. -/
theorem joint_intended_domain_witness :
    ∃ (A β₁ β₂ lam γBar R : ℝ) (p_conv p_fris : Fin (2 * 2) → EuclideanSpace ℝ (Fin 2))
      (m Ω : Fin 2 → ℝ) (P : Measure ((Fin (4 * 4) → ℂ) × (Fin 2 → Fin (4 * 4) → ℂ) × ℝ))
      (h_grid : (Fin (4 * 4) → ℂ) × (Fin 2 → Fin (4 * 4) → ℂ) × ℝ → Fin (4 * 4) → ℂ)
      (G_grid : (Fin (4 * 4) → ℂ) × (Fin 2 → Fin (4 * 4) → ℂ) × ℝ →
        Matrix (Fin (4 * 4)) (Fin 2) ℂ)
      (Z : (Fin (4 * 4) → ℂ) × (Fin 2 → Fin (4 * 4) → ℂ) × ℝ → ℝ),
      0 < A ∧ 0 < β₁ ∧ 0 < β₂ ∧ 0 < lam ∧ 0 < γBar ∧ 0 < R ∧ A = elementArea 1 1 ∧
      IsFeasiblePositionConfig (subareaByIndex 2 2 2 2 1 1) 1 p_conv ∧
      IsFeasiblePositionConfig (subareaByIndex 2 2 2 2 1 1) 1 p_fris ∧
      p_fris ≠ p_conv ∧ IsProbabilityMeasure P ∧
      HasLaw h_grid (frisUserChannelLaw A β₂ lam (gridPointByIndex 4 4 1 1)) P ∧
      (∀ l : Fin 2, HasLaw (fun ω n ↦ G_grid ω n l)
        (bsFrisColumnLaw A β₁ lam (gridPointByIndex 4 4 1 1)) P) ∧
      IsProbabilityMeasure (frisUserChannelLaw A β₂ lam p_conv) ∧
      IsProbabilityMeasure (frisUserChannelLaw A β₂ lam p_fris) ∧
      IsProbabilityMeasure (bsFrisColumnLaw A β₁ lam p_conv) ∧
      IsProbabilityMeasure (bsFrisColumnLaw A β₁ lam p_fris) ∧
      IsProbabilityMeasure (nakagamiMixtureMeasure 2 uniformSimplexTwo m Ω) ∧
      (∀ i : Fin 2, 0 < m i ∧ 0 < Ω i) ∧
      HasLaw Z (nakagamiMixtureMeasure 2 uniformSimplexTwo m Ω) P ∧
      outageProb P Z γBar R =
        repairedOutageProbExpr 2 (fun i ↦ (uniformSimplexTwo.weights i : ℝ)) m Ω R γBar ∧
      0 < outageProb P Z γBar R ∧ outageProb P Z γBar R < 1 := by
  let A : ℝ := elementArea 1 1; let p_conv := conventionalRisConfig 2 2 2 2 1 1
  let p_fris : Fin (2 * 2) → EuclideanSpace ℝ (Fin 2) :=
    fun m ↦ gridPoint2D 1 1 (((m : ℕ) / 2) * 2) (((m : ℕ) % 2) * 2)
  let m : Fin 2 → ℝ := fun _ ↦ 1; let Ω : Fin 2 → ℝ := ![1, 2]
  let μ_h := frisUserChannelLaw A 1 3 (gridPointByIndex 4 4 1 1)
  let μ_g := bsFrisColumnLaw A 1 3 (gridPointByIndex 4 4 1 1)
  let μ_z := nakagamiMixtureMeasure 2 uniformSimplexTwo m Ω
  have hmΩ : ∀ i : Fin 2, 0 < m i ∧ 0 < Ω i := fun i ↦ by fin_cases i <;> simp [m, Ω]
  let _ : IsProbabilityMeasure μ_z :=
    isProbabilityMeasure_nakagamiMixtureMeasure 2 uniformSimplexTwo m Ω hmΩ
  let P := μ_h.prod ((Measure.pi fun _ : Fin 2 ↦ μ_g).prod μ_z)
  let h_grid : (Fin (4 * 4) → ℂ) × (Fin 2 → Fin (4 * 4) → ℂ) × ℝ → Fin (4 * 4) → ℂ := fun ω ↦ ω.1
  let G_grid : (Fin (4 * 4) → ℂ) × (Fin 2 → Fin (4 * 4) → ℂ) × ℝ →
      Matrix (Fin (4 * 4)) (Fin 2) ℂ := fun ω ↦ Matrix.of fun n l ↦ ω.2.1 l n
  let Z : (Fin (4 * 4) → ℂ) × (Fin 2 → Fin (4 * 4) → ℂ) × ℝ → ℝ := fun ω ↦ ω.2.2
  have hh_law : HasLaw h_grid μ_h P :=
    ⟨measurable_fst.aemeasurable, by simp [h_grid, P, Measure.map_fst_prod]⟩
  have hG_law : ∀ l : Fin 2, HasLaw (fun ω n ↦ G_grid ω n l) μ_g P := fun l ↦ by
    refine ⟨((measurable_pi_apply l).comp (measurable_fst.comp measurable_snd)).aemeasurable, ?_⟩
    rw [show (fun ω : (Fin (4 * 4) → ℂ) × (Fin 2 → Fin (4 * 4) → ℂ) × ℝ ↦
        fun n ↦ G_grid ω n l) = (fun cols : Fin 2 → Fin (4 * 4) → ℂ ↦ cols l) ∘
          (Prod.fst ∘ Prod.snd) from rfl,
      ← Measure.map_map (measurable_pi_apply l) (measurable_fst.comp measurable_snd),
      ← Measure.map_map measurable_fst measurable_snd]
    simp [P, Measure.map_snd_prod, Measure.map_fst_prod,
      (measurePreserving_eval (fun _ : Fin 2 ↦ μ_g) l).map_eq]
  have hZ_law : HasLaw Z μ_z P := ⟨(measurable_snd.comp measurable_snd).aemeasurable, by
    rw [show Z = Prod.snd ∘ Prod.snd from rfl, ← Measure.map_map measurable_snd measurable_snd]
    simp [P, Measure.map_snd_prod]⟩
  have hop_eq : outageProb P Z 10 1 =
      repairedOutageProbExpr 2 (fun i ↦ (uniformSimplexTwo.weights i : ℝ)) m Ω 1 10 :=
    proposition1_repaired zero_le_one (by norm_num) hmΩ hZ_law
  have hop_eval : repairedOutageProbExpr 2 (fun i ↦ (uniformSimplexTwo.weights i : ℝ)) m Ω 1 10 =
      1 - ((1 / 2) * Real.exp (-(1 / 10)) + (1 / 2) * Real.exp (-(1 / 20))) := by
    rw [repairedOutageProbExpr_def, Fin.sum_univ_two,
      show m 0 * ((2 : ℝ) ^ (1 : ℝ) - 1) / (Ω 0 * 10) = 1 / 10 by
        simp only [m, Ω, Matrix.cons_val_zero, Real.rpow_one]; norm_num,
      show m 1 * ((2 : ℝ) ^ (1 : ℝ) - 1) / (Ω 1 * 10) = 1 / 20 by
        simp only [m, Ω, Matrix.cons_val_one, Matrix.cons_val_zero, Real.rpow_one]; norm_num]
    dsimp only [m]; rw [Real.upperIncompleteGamma_one_left (by norm_num),
      Real.upperIncompleteGamma_one_left (by norm_num),
      Real.Gamma_one, uniformSimplexTwo_apply 0, uniformSimplexTwo_apply 1]; ring
  refine ⟨A, 1, 1, 3, 10, 1, p_conv, p_fris, m, Ω, P, h_grid, G_grid, Z,
    by simp [A, elementArea_def], zero_lt_one, zero_lt_one, by norm_num, by norm_num, zero_lt_one,
    rfl, isFeasiblePositionConfig_conventionalRis_witness, isFeasiblePositionConfig_fris_witness,
    fris_witness_ne_conventionalRis_witness, inferInstance, hh_law, hG_law,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hmΩ, hZ_law, hop_eq, ?_, ?_⟩
  · rw [hop_eq, hop_eval]; linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 10 : ℝ) < 0),
      Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 20 : ℝ) < 0)]
  · rw [hop_eq, hop_eval]; linarith [Real.exp_pos (-(1 / 10 : ℝ)), Real.exp_pos (-(1 / 20 : ℝ))]

/-! ### 3. General-L MISO Extensions of Finding (ii) and Finding (iii) -/

/-- A complex linear combination `G *ᵥ w` of independent `𝒞𝒩(0, C)` columns `G · l` follows
`𝒞𝒩(0, (∑ l, ‖w l‖²) • C)` for arbitrary `M, L : ℕ` and PSD `C`. -/
theorem hasLaw_mulVec_of_iIndepFun_properComplexGaussian {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M L : ℕ} {C : Matrix (Fin M) (Fin M) ℂ}
    (hC : C.PosSemidef) {G : Ω → Matrix (Fin M) (Fin L) ℂ}
    (hG_indep : iIndepFun (fun l ω m ↦ G ω m l) P)
    (hG_law : ∀ l : Fin L, HasLaw (fun ω m ↦ G ω m l)
      (TauCeti.Probability.properComplexGaussianMeasure 0 C) P)
    (w : Fin L → ℂ) :
    HasLaw (fun ω ↦ G ω *ᵥ w)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        (((∑ l : Fin L, ‖w l‖ ^ 2 : ℝ) : ℂ) • C)) P := by
  rcases Nat.eq_zero_or_pos L with rfl | _
  · have hzero : (fun ω ↦ G ω *ᵥ w) = fun _ ↦ (0 : Fin M → ℂ) := by
      ext ω m; simp [Matrix.mulVec, dotProduct]
    rw [hzero]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, Complex.ofReal_zero, zero_smul,
      TauCeti.Probability.properComplexGaussianMeasure_zero]
    exact ⟨aemeasurable_const, by simp⟩
  let e := TauCeti.complexToRealEuclidean (Fin M)
  let Y : Fin L → Ω → EuclideanSpace ℝ (Fin M ⊕ Fin M) :=
    fun l ω ↦ e (w l • fun m ↦ G ω m l)
  have hY_law : ∀ l : Fin L, HasLaw (Y l)
      (multivariateGaussian 0 (TauCeti.Probability.complexGaussianRealCovariance
        (((‖w l‖ ^ 2 : ℝ) : ℂ) • C))) P := fun l ↦ by
    have haff := (hG_law l).affine_properComplexGaussianMeasure hC
      (w l • (1 : Matrix (Fin M) (Fin M) ℂ)) 0
    have hLmat : (w l • (1 : Matrix (Fin M) (Fin M) ℂ)) * C *
        (w l • (1 : Matrix (Fin M) (Fin M) ℂ))ᴴ = (((‖w l‖ ^ 2 : ℝ) : ℂ) • C) := by
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.mul_smul, Matrix.mul_one, smul_smul, Complex.star_def,
        mul_comm ((starRingEnd ℂ) (w l)), Complex.mul_conj', ← Complex.ofReal_pow]
    have hfun : (fun ω ↦ (w l • (1 : Matrix (Fin M) (Fin M) ℂ)) *ᵥ (fun m ↦ G ω m l) + 0) =
        fun ω ↦ w l • fun m ↦ G ω m l := by
      ext ω m; simp [Matrix.smul_mulVec]
    rw [hLmat, hfun, Matrix.mulVec_zero, add_zero] at haff
    simpa [Y, e] using haff.complexToRealEuclidean_properComplexGaussianMeasure
  have hY_g : ∀ l : Fin L, HasGaussianLaw (Y l) P := fun l ↦
    ⟨(hY_law l).aemeasurable, by rw [(hY_law l).map_eq]; infer_instance⟩
  have hY_indep : iIndepFun Y P :=
    hG_indep.comp (fun l col ↦ e (w l • col))
      fun l ↦ (e.continuous.measurable.comp (measurable_const_smul (w l)))
  have hsum_g : HasGaussianLaw (fun ω ↦ ∑ l : Fin L, Y l ω) P :=
    hY_indep.hasGaussianLaw_fun_sum hY_g
  have heZ : (fun ω ↦ e (G ω *ᵥ w)) = fun ω ↦ ∑ l : Fin L, Y l ω := by
    ext ω i
    have hvec : G ω *ᵥ w = ∑ l : Fin L, w l • fun m ↦ G ω m l := by
      ext m; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hvec, map_sum]
  have hZ_g : HasGaussianLaw (fun ω ↦ e (G ω *ᵥ w)) P := by rw [heZ]; exact hsum_g
  have : IsGaussian (P.map (fun ω ↦ e (G ω *ᵥ w))) := hZ_g.isGaussian_map
  have hcov_sum : TauCeti.covMatrix (P.map (fun ω ↦ e (G ω *ᵥ w))) =
      TauCeti.Probability.complexGaussianRealCovariance
        (((∑ l : Fin L, ‖w l‖ ^ 2 : ℝ) : ℂ) • C) := by
    ext s₁ s₂
    rw [TauCeti.covMatrix_apply]
    have hm1 : AEMeasurable (fun z : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦ z s₁)
        (P.map (fun ω ↦ e (G ω *ᵥ w))) :=
      (EuclideanSpace.proj (𝕜 := ℝ) s₁).continuous.measurable.aemeasurable
    have hm2 : AEMeasurable (fun z : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦ z s₂)
        (P.map (fun ω ↦ e (G ω *ᵥ w))) :=
      (EuclideanSpace.proj (𝕜 := ℝ) s₂).continuous.measurable.aemeasurable
    have hlaw_eZ : HasLaw (fun ω ↦ e (G ω *ᵥ w)) (P.map (fun ω ↦ e (G ω *ᵥ w))) P :=
      ⟨hZ_g.aemeasurable, rfl⟩
    have heZ_pt : ∀ ω s, (e (G ω *ᵥ w)).ofLp s = ∑ l : Fin L, Y l ω s := fun ω s ↦ by
      rw [congrFun heZ ω]; simp
    rw [← hlaw_eZ.covariance_fun_comp hm1 hm2]
    simp_rw [heZ_pt]
    have hcoord_lp : ∀ (l : Fin L) (s : Fin M ⊕ Fin M), MemLp (fun ω ↦ Y l ω s) 2 P :=
      fun l s ↦ (EuclideanSpace.proj (𝕜 := ℝ) s).comp_memLp' (hY_g l).memLp_two
    rw [covariance_fun_sum_fun_sum (fun l ↦ hcoord_lp l s₁) (fun l ↦ hcoord_lp l s₂)]
    have hoff : ∀ l₁ l₂ : Fin L, l₁ ≠ l₂ →
        cov[fun ω ↦ Y l₁ ω s₁, fun ω ↦ Y l₂ ω s₂; P] = 0 := fun l₁ l₂ hne ↦
      ((hY_indep.indepFun hne).comp (EuclideanSpace.proj (𝕜 := ℝ) s₁).continuous.measurable
        (EuclideanSpace.proj (𝕜 := ℝ) s₂).continuous.measurable).covariance_eq_zero
        (hcoord_lp l₁ s₁) (hcoord_lp l₂ s₂)
    have hdiag : ∑ l : Fin L, ∑ l' : Fin L, cov[fun ω ↦ Y l ω s₁, fun ω ↦ Y l' ω s₂; P] =
        ∑ l : Fin L, cov[fun ω ↦ Y l ω s₁, fun ω ↦ Y l ω s₂; P] := by
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_eq_single l
        (fun l' _ hne ↦ hoff l l' hne.symm) (fun h ↦ absurd (Finset.mem_univ l) h)
    rw [hdiag]
    have hterm : ∀ l : Fin L, cov[fun ω ↦ Y l ω s₁, fun ω ↦ Y l ω s₂; P] =
        ‖w l‖ ^ 2 * TauCeti.Probability.complexGaussianRealCovariance C s₁ s₂ := fun l ↦ by
      have hm1' : AEMeasurable (fun z : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦ z s₁)
          (multivariateGaussian 0 (TauCeti.Probability.complexGaussianRealCovariance
            (((‖w l‖ ^ 2 : ℝ) : ℂ) • C))) :=
        (EuclideanSpace.proj (𝕜 := ℝ) s₁).continuous.measurable.aemeasurable
      have hm2' : AEMeasurable (fun z : EuclideanSpace ℝ (Fin M ⊕ Fin M) ↦ z s₂)
          (multivariateGaussian 0 (TauCeti.Probability.complexGaussianRealCovariance
            (((‖w l‖ ^ 2 : ℝ) : ℂ) • C))) :=
        (EuclideanSpace.proj (𝕜 := ℝ) s₂).continuous.measurable.aemeasurable
      rw [(hY_law l).covariance_fun_comp hm1' hm2']
      have hpos_l : (TauCeti.Probability.complexGaussianRealCovariance
          (((‖w l‖ ^ 2 : ℝ) : ℂ) • C)).PosSemidef := by
        rw [TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff]
        rw [show (((‖w l‖ ^ 2 : ℝ) : ℂ) • C) = (‖w l‖ ^ 2 : ℝ) • C by ext i j; simp]
        exact hC.smul (sq_nonneg _)
      rw [← TauCeti.covMatrix_apply,
        TauCeti.Probability.covMatrix_multivariateGaussian 0 hpos_l]
      cases s₁ <;> cases s₂ <;>
        simp [TauCeti.Probability.complexGaussianRealCovariance_inl_inl,
          TauCeti.Probability.complexGaussianRealCovariance_inl_inr,
          TauCeti.Probability.complexGaussianRealCovariance_inr_inl,
          TauCeti.Probability.complexGaussianRealCovariance_inr_inr,
          Complex.ofReal_re, Complex.ofReal_im, -Complex.ofReal_pow] <;> ring
    simp_rw [hterm, ← Finset.sum_mul]
    cases s₁ <;> cases s₂ <;>
      simp [TauCeti.Probability.complexGaussianRealCovariance_inl_inl,
        TauCeti.Probability.complexGaussianRealCovariance_inl_inr,
        TauCeti.Probability.complexGaussianRealCovariance_inr_inl,
        TauCeti.Probability.complexGaussianRealCovariance_inr_inr,
        Complex.ofReal_re, Complex.ofReal_im, -Complex.ofReal_pow] <;> ring
  have hmean : ∫ z, z ∂(P.map (fun ω ↦ e (G ω *ᵥ w))) = 0 := by
    rw [show (∫ z, z ∂(P.map (fun ω ↦ e (G ω *ᵥ w)))) =
        ∫ z, id z ∂(P.map (fun ω ↦ e (G ω *ᵥ w))) from rfl,
      integral_map hZ_g.aemeasurable aestronglyMeasurable_id]
    dsimp only [id_eq]
    rw [heZ, integral_finsetSum Finset.univ fun l _ ↦ (hY_g l).integrable]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [show (∫ a, Y l a ∂P) = ∫ a, id (Y l a) ∂P from rfl,
      ← integral_map (hY_law l).aemeasurable aestronglyMeasurable_id,
      (hY_law l).map_eq]
    dsimp only [id_eq]
    exact integral_id_multivariateGaussian
  have he_eq : P.map (fun ω ↦ e (G ω *ᵥ w)) =
      multivariateGaussian (e 0) (TauCeti.Probability.complexGaussianRealCovariance
        (((∑ l : Fin L, ‖w l‖ ^ 2 : ℝ) : ℂ) • C)) := by
    have h0 : e 0 = 0 := map_zero e
    rw [h0, ← hmean, ← hcov_sum]
    exact TauCeti.Probability.eq_multivariateGaussian_covMatrix _
  have hae_Z : AEMeasurable (fun ω ↦ G ω *ᵥ w) P := by
    have hcomp : (fun ω ↦ G ω *ᵥ w) = e.symm ∘ (fun ω ↦ e (G ω *ᵥ w)) := by
      ext ω m; exact (e.symm_apply_apply (G ω *ᵥ w)).symm ▸ rfl
    rw [hcomp]
    exact e.symm.continuous.measurable.comp_aemeasurable hZ_g.aemeasurable
  refine ⟨hae_Z, ?_⟩
  rw [TauCeti.Probability.properComplexGaussianMeasure_def, ← he_eq,
    e.symm.continuous.measurable.aemeasurable.map_map_of_aemeasurable hZ_g.aemeasurable]
  congr 1; ext ω m; exact congrFun (e.symm_apply_apply (G ω *ᵥ w)).symm m

private lemma coherentChannelMag_eq_finOne_mulVec {M L : ℕ} (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    coherentChannelMag h G w =
      coherentChannelMag h (Matrix.of fun m (_ : Fin 1) ↦ (G *ᵥ w) m) (fun _ ↦ 1) := by
  simp [coherentChannelMag_def, Matrix.mulVec, dotProduct]

private lemma coherentSNR_eq_finOne_mulVec {M L : ℕ} (γBar : ℝ) (h : Fin M → ℂ)
    (G : Matrix (Fin M) (Fin L) ℂ) (w : Fin L → ℂ) :
    coherentSNR γBar h G w =
      coherentSNR γBar h (Matrix.of fun m (_ : Fin 1) ↦ (G *ᵥ w) m) (fun _ ↦ 1) := by
  rw [coherentSNR_def, coherentSNR_def, coherentChannelMag_eq_finOne_mulVec]

/-- General-`L` MISO variance of `coherentChannelMag` in the uncorrelated Rayleigh regime for any
unit-norm beamforming vector `∑ l, ‖w l‖² = 1`. -/
theorem variance_coherentChannelMag_uncorrelated_miso {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M L : ℕ} {A β₁ β₂ : ℝ} (hA : 0 < A) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) {h : Ω → Fin M → ℂ} {G : Ω → Matrix (Fin M) (Fin L) ℂ}
    (h_indep_G : IndepFun h G P)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0
      ((A * β₂ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P)
    (hG_indep : iIndepFun (fun l ω m ↦ G ω m l) P)
    (hG_law : ∀ l : Fin L, HasLaw (fun ω m ↦ G ω m l)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((A * β₁ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P)
    {w : Fin L → ℂ} (hw : ∑ l : Fin L, ‖w l‖ ^ 2 = 1) :
    variance (fun ω ↦ coherentChannelMag (h ω) (G ω) w) P =
      (M : ℝ) * (A * β₁ * (A * β₂) * (1 - Real.pi ^ 2 / 16)) := by
  let projMat : Matrix (Fin M) (Fin L) ℂ → Matrix (Fin M) (Fin 1) ℂ :=
    fun M0 ↦ Matrix.of fun m (_ : Fin 1) ↦ (M0 *ᵥ w) m
  let G' : Ω → Matrix (Fin M) (Fin 1) ℂ := fun ω ↦ projMat (G ω)
  have h1m : (1 : Matrix (Fin M) (Fin M) ℂ).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self (1 : Matrix (Fin M) (Fin M) ℂ)
  have hcov1 : ((A * β₁ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := by
    rw [show ((A * β₁ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) = (A * β₁ : ℝ) • 1 by ext i j; simp]
    exact h1m.smul (mul_pos hA hβ₁).le
  have hmulvec : HasLaw (fun ω ↦ G ω *ᵥ w) (TauCeti.Probability.properComplexGaussianMeasure 0
      ((A * β₁ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P := by
    have hlaw := hasLaw_mulVec_of_iIndepFun_properComplexGaussian P hcov1 hG_indep hG_law w
    simpa [hw] using hlaw
  have hG' : HasLaw (fun ω m ↦ G' ω m 0) (TauCeti.Probability.properComplexGaussianMeasure 0
      ((A * β₁ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P := by
    simpa [G', projMat] using hmulvec
  have hproj_meas : Measurable projMat := by
    refine Measurable.of_eval_matrix projMat fun m _ ↦ ?_
    dsimp only [projMat, Matrix.of_apply, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun l _ ↦
      Measurable.mul (f := fun M0 : Matrix (Fin M) (Fin L) ℂ ↦ M0 m l)
        ((measurable_pi_apply l).comp (measurable_pi_apply m)) measurable_const
  have h_indep_G' : IndepFun h G' P := h_indep_G.comp measurable_id hproj_meas
  simp_rw [coherentChannelMag_eq_finOne_mulVec (h _) (G _) w]
  exact variance_coherentChannelMag_uncorrelated_of_gaussianLaw P hA hβ₁ hβ₂ h_indep_G' hh hG'

/-- General-`L` MISO $O(M^2)$ coherent expected SNR scaling in the uncorrelated Rayleigh regime for
any unit-norm beamforming vector `∑ l, ‖w l‖² = 1`. -/
theorem integral_coherentSNR_uncorrelated_miso {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M L : ℕ} {A β₁ β₂ : ℝ} (hA : 0 < A) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (γBar : ℝ) {h : Ω → Fin M → ℂ} {G : Ω → Matrix (Fin M) (Fin L) ℂ}
    (h_indep_G : IndepFun h G P)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0
      ((A * β₂ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P)
    (hG_indep : iIndepFun (fun l ω m ↦ G ω m l) P)
    (hG_law : ∀ l : Fin L, HasLaw (fun ω m ↦ G ω m l)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((A * β₁ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P)
    {w : Fin L → ℂ} (hw : ∑ l : Fin L, ‖w l‖ ^ 2 = 1) :
    ∫ ω, coherentSNR γBar (h ω) (G ω) w ∂P =
      γBar * (A * β₁ * (A * β₂)) * ((M : ℝ) + (M : ℝ) * ((M : ℝ) - 1) * Real.pi ^ 2 / 16) := by
  let projMat : Matrix (Fin M) (Fin L) ℂ → Matrix (Fin M) (Fin 1) ℂ :=
    fun M0 ↦ Matrix.of fun m (_ : Fin 1) ↦ (M0 *ᵥ w) m
  let G' : Ω → Matrix (Fin M) (Fin 1) ℂ := fun ω ↦ projMat (G ω)
  have h1m : (1 : Matrix (Fin M) (Fin M) ℂ).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self (1 : Matrix (Fin M) (Fin M) ℂ)
  have hcov1 : ((A * β₁ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosSemidef := by
    rw [show ((A * β₁ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) = (A * β₁ : ℝ) • 1 by ext i j; simp]
    exact h1m.smul (mul_pos hA hβ₁).le
  have hmulvec : HasLaw (fun ω ↦ G ω *ᵥ w) (TauCeti.Probability.properComplexGaussianMeasure 0
      ((A * β₁ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P := by
    have hlaw := hasLaw_mulVec_of_iIndepFun_properComplexGaussian P hcov1 hG_indep hG_law w
    simpa [hw] using hlaw
  have hG' : HasLaw (fun ω m ↦ G' ω m 0) (TauCeti.Probability.properComplexGaussianMeasure 0
      ((A * β₁ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P := by
    simpa [G', projMat] using hmulvec
  have hproj_meas : Measurable projMat := by
    refine Measurable.of_eval_matrix projMat fun m _ ↦ ?_
    dsimp only [projMat, Matrix.of_apply, Matrix.mulVec, dotProduct]
    exact Finset.measurable_sum _ fun l _ ↦
      Measurable.mul (f := fun M0 : Matrix (Fin M) (Fin L) ℂ ↦ M0 m l)
        ((measurable_pi_apply l).comp (measurable_pi_apply m)) measurable_const
  have h_indep_G' : IndepFun h G' P := h_indep_G.comp measurable_id hproj_meas
  simp_rw [coherentSNR_eq_finOne_mulVec γBar (h _) (G _) w]
  exact integral_coherentSNR_uncorrelated_of_gaussianLaw P hA hβ₁ hβ₂ γBar h_indep_G' hh hG'

/-- General-`L` MISO variance of `coherentChannelMag` in the fully correlated Compact RIS limit
(`h_corr ω m = h₀ ω`, `G_corr ω m l = g₀ ω l`) for any unit-norm beamforming vector
`∑ l, ‖w l‖² = 1`. -/
theorem variance_coherentChannelMag_correlated_miso {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M L : ℕ} {A β₁ β₂ : ℝ} (hA : 0 < A) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) {h_corr : Ω → Fin M → ℂ} {G_corr : Ω → Matrix (Fin M) (Fin L) ℂ}
    {h₀ : Ω → ℂ} {g₀ : Ω → Fin L → ℂ}
    (h_eq : ∀ ω m, h_corr ω m = h₀ ω) (g_eq : ∀ ω m l, G_corr ω m l = g₀ ω l)
    (h_indep_g : IndepFun h₀ g₀ P)
    (hh0_law : HasLaw (fun ω (_ : Fin 1) ↦ h₀ ω)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((A * β₂ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P)
    (hg0_indep : iIndepFun (fun l ω ↦ g₀ ω l) P)
    (hg0_law : ∀ l : Fin L, HasLaw (fun ω (_ : Fin 1) ↦ g₀ ω l)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((A * β₁ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P)
    {w : Fin L → ℂ} (hw : ∑ l : Fin L, ‖w l‖ ^ 2 = 1) :
    variance (fun ω ↦ coherentChannelMag (h_corr ω) (G_corr ω) w) P =
      (M : ℝ) ^ 2 * (A * β₁ * (A * β₂) * (1 - Real.pi ^ 2 / 16)) := by
  have hmag : (fun ω ↦ coherentChannelMag (h_corr ω) (G_corr ω) w) =
      fun ω ↦ (M : ℝ) * (‖h₀ ω‖ * ‖∑ l : Fin L, g₀ ω l * w l‖) := by
    ext ω
    have hh : h_corr ω = fun _ ↦ h₀ ω := funext (h_eq ω)
    have hG : G_corr ω = Matrix.of fun _ l ↦ g₀ ω l := by ext m l; exact g_eq ω m l
    rw [hh, hG]
    simp [coherentChannelMag_def, Matrix.mulVec, dotProduct, Finset.sum_const, nsmul_eq_mul]
  let G₀ : Ω → Matrix (Fin 1) (Fin L) ℂ := fun ω ↦ Matrix.of fun _ l ↦ g₀ ω l
  have h1m : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self (1 : Matrix (Fin 1) (Fin 1) ℂ)
  have hcov1 : ((A * β₁ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)).PosSemidef := by
    rw [show ((A * β₁ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) = (A * β₁ : ℝ) • 1 by ext i j; simp]
    exact h1m.smul (mul_pos hA hβ₁).le
  have hG0_indep : iIndepFun (fun l ω m ↦ G₀ ω m l) P :=
    hg0_indep.comp (fun _ (c : ℂ) (_ : Fin 1) ↦ c)
      (fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_id)
  have hG0_law : ∀ l : Fin L, HasLaw (fun ω m ↦ G₀ ω m l)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((A * β₁ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P := fun l ↦ by
    simpa [G₀] using hg0_law l
  have hmulvec : HasLaw (fun ω ↦ G₀ ω *ᵥ w)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((A * β₁ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P := by
    have hlaw := hasLaw_mulVec_of_iIndepFun_properComplexGaussian P hcov1 hG0_indep hG0_law w
    simpa [hw] using hlaw
  have hh0_norm : HasLaw (fun ω ↦ ‖h₀ ω‖)
      (TauCeti.Probability.nakagamiMeasure 1 (A * β₂)) P := by
    have hh0' : HasLaw (fun ω (_ : Fin 1) ↦ h₀ ω)
        (TauCeti.Probability.properComplexGaussianMeasure 0
          (((A * β₂ : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P := by
      simpa [Complex.ofReal_mul] using hh0_law
    simpa using hasLaw_norm_eval_properComplexGaussianMeasure_one P (mul_pos hA hβ₂) hh0' 0
  have hgw_norm : HasLaw (fun ω ↦ ‖∑ l : Fin L, g₀ ω l * w l‖)
      (TauCeti.Probability.nakagamiMeasure 1 (A * β₁)) P := by
    have hm' : HasLaw (fun ω ↦ G₀ ω *ᵥ w)
        (TauCeti.Probability.properComplexGaussianMeasure 0
          (((A * β₁ : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P := by
      simpa [Complex.ofReal_mul] using hmulvec
    have hnorm := hasLaw_norm_eval_properComplexGaussianMeasure_one P (mul_pos hA hβ₁) hm' 0
    simpa [G₀, Matrix.mulVec, dotProduct] using hnorm
  have hindep_norm : (fun ω ↦ ‖h₀ ω‖) ⟂ᵢ[P] (fun ω ↦ ‖∑ l : Fin L, g₀ ω l * w l‖) := by
    have hmeas : Measurable (fun x : Fin L → ℂ ↦ ‖∑ l : Fin L, x l * w l‖) :=
      (Finset.measurable_sum _ fun l _ ↦
        (measurable_pi_apply l).mul measurable_const).norm
    exact h_indep_g.comp continuous_norm.measurable hmeas
  rw [hmag, variance_const_mul,
    variance_prod_nakagami_one P hA hβ₁ hβ₂ hindep_norm hh0_norm hgw_norm]

/-- General-`L` MISO variance inflation under full spatial correlation: for any unit-norm
beamformer `w` (`∑ l, ‖w l‖² = 1`), the variance of `coherentChannelMag` in the fully correlated
Compact RIS limit equals `M` times the variance in the uncorrelated regime. -/
theorem variance_correlated_eq_mul_variance_uncorrelated_miso {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M L : ℕ} {A β₁ β₂ : ℝ} (hA : 0 < A) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) {h : Ω → Fin M → ℂ} {G : Ω → Matrix (Fin M) (Fin L) ℂ}
    (h_indep_G : IndepFun h G P)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0
      ((A * β₂ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P)
    (hG_indep : iIndepFun (fun l ω m ↦ G ω m l) P)
    (hG_law : ∀ l : Fin L, HasLaw (fun ω m ↦ G ω m l)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((A * β₁ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P)
    {h_corr : Ω → Fin M → ℂ} {G_corr : Ω → Matrix (Fin M) (Fin L) ℂ}
    {h₀ : Ω → ℂ} {g₀ : Ω → Fin L → ℂ}
    (h_eq : ∀ ω m, h_corr ω m = h₀ ω) (g_eq : ∀ ω m l, G_corr ω m l = g₀ ω l)
    (h_indep_g : IndepFun h₀ g₀ P)
    (hh0_law : HasLaw (fun ω (_ : Fin 1) ↦ h₀ ω)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((A * β₂ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P)
    (hg0_indep : iIndepFun (fun l ω ↦ g₀ ω l) P)
    (hg0_law : ∀ l : Fin L, HasLaw (fun ω (_ : Fin 1) ↦ g₀ ω l)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((A * β₁ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P)
    {w : Fin L → ℂ} (hw : ∑ l : Fin L, ‖w l‖ ^ 2 = 1) :
    variance (fun ω ↦ coherentChannelMag (h_corr ω) (G_corr ω) w) P =
      (M : ℝ) * variance (fun ω ↦ coherentChannelMag (h ω) (G ω) w) P := by
  rw [variance_coherentChannelMag_correlated_miso P hA hβ₁ hβ₂ h_eq g_eq h_indep_g hh0_law
      hg0_indep hg0_law hw,
    variance_coherentChannelMag_uncorrelated_miso P hA hβ₁ hβ₂ h_indep_G hh hG_indep hG_law hw]
  ring

/-- General-`L` MISO strict variance inflation for `M ≥ 2` and any unit-norm beamformer `w`. -/
theorem variance_uncorrelated_lt_variance_correlated_miso {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M L : ℕ} (hM : 2 ≤ M) {A β₁ β₂ : ℝ} (hA : 0 < A)
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) {h : Ω → Fin M → ℂ} {G : Ω → Matrix (Fin M) (Fin L) ℂ}
    (h_indep_G : IndepFun h G P)
    (hh : HasLaw h (TauCeti.Probability.properComplexGaussianMeasure 0
      ((A * β₂ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P)
    (hG_indep : iIndepFun (fun l ω m ↦ G ω m l) P)
    (hG_law : ∀ l : Fin L, HasLaw (fun ω m ↦ G ω m l)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((A * β₁ : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))) P)
    {h_corr : Ω → Fin M → ℂ} {G_corr : Ω → Matrix (Fin M) (Fin L) ℂ}
    {h₀ : Ω → ℂ} {g₀ : Ω → Fin L → ℂ}
    (h_eq : ∀ ω m, h_corr ω m = h₀ ω) (g_eq : ∀ ω m l, G_corr ω m l = g₀ ω l)
    (h_indep_g : IndepFun h₀ g₀ P)
    (hh0_law : HasLaw (fun ω (_ : Fin 1) ↦ h₀ ω)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((A * β₂ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P)
    (hg0_indep : iIndepFun (fun l ω ↦ g₀ ω l) P)
    (hg0_law : ∀ l : Fin L, HasLaw (fun ω (_ : Fin 1) ↦ g₀ ω l)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((A * β₁ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) P)
    {w : Fin L → ℂ} (hw : ∑ l : Fin L, ‖w l‖ ^ 2 = 1) :
    variance (fun ω ↦ coherentChannelMag (h ω) (G ω) w) P <
      variance (fun ω ↦ coherentChannelMag (h_corr ω) (G_corr ω) w) P := by
  rw [variance_correlated_eq_mul_variance_uncorrelated_miso P hA hβ₁ hβ₂ h_indep_G hh hG_indep
      hG_law h_eq g_eq h_indep_g hh0_law hg0_indep hg0_law hw,
    variance_coherentChannelMag_uncorrelated_miso P hA hβ₁ hβ₂ h_indep_G hh hG_indep hG_law hw]
  have hpi4 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hM1 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hM_gt : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 1 < M)
  have hsub : 0 < 1 - Real.pi ^ 2 / 16 := by linarith
  have hvar_pos : 0 < (M : ℝ) * (A * β₁ * (A * β₂) * (1 - Real.pi ^ 2 / 16)) := by positivity
  nlinarith

/-- Exact evaluation of `coherentChannelMag` for general `L` and `w` in the fully correlated
Compact RIS limit `h_m = h_0, g_{m,l} = g_0 l`. -/
theorem coherentChannelMag_const {M L : ℕ} (h₀ : ℂ) (g₀ : Fin L → ℂ) (w : Fin L → ℂ) :
    coherentChannelMag (fun _ : Fin M ↦ h₀) (Matrix.of fun (_ : Fin M) (l : Fin L) ↦ g₀ l) w =
      (M : ℝ) * (‖h₀‖ * ‖∑ l : Fin L, g₀ l * w l‖) := by
  simp [coherentChannelMag_def, Matrix.mulVec, dotProduct, Finset.sum_const, nsmul_eq_mul]

/-- Exact closed form of `(P2)`-optimized `optChannelMag` for arbitrary `L : ℕ` and `0 ≤ P_max` in
the fully correlated Compact RIS limit `h_m = h_0, g_{m,l} = g_0 l`. -/
theorem optChannelMag_const {M L : ℕ} {P_max : ℝ} (_hP : 0 ≤ P_max) (h₀ : ℂ) (g₀ : Fin L → ℂ) :
    optChannelMag P_max (fun _ : Fin M ↦ h₀)
        (Matrix.of fun (_ : Fin M) (l : Fin L) ↦ g₀ l) =
      (M : ℝ) * Real.sqrt P_max * (‖h₀‖ * ‖WithLp.toLp 2 g₀‖) := by
  rw [optChannelMag_def]
  have hub : ∀ z ∈ (fun w : EuclideanSpace ℂ (Fin L) ↦
        coherentChannelMag (fun _ : Fin M ↦ h₀)
          (Matrix.of fun (_ : Fin M) (l : Fin L) ↦ g₀ l) w.ofLp) ''
        Metric.closedBall 0 (Real.sqrt P_max),
      z ≤ (M : ℝ) * Real.sqrt P_max * (‖h₀‖ * ‖WithLp.toLp 2 g₀‖) := by
    rintro z ⟨w, hw, rfl⟩
    dsimp only
    rw [coherentChannelMag_const]
    have hdot : ‖∑ l : Fin L, g₀ l * w l‖ ≤ ‖WithLp.toLp 2 g₀‖ * ‖w‖ := by
      have hcs := norm_inner_le_norm (𝕜 := ℂ)
        (WithLp.toLp 2 (star g₀) : EuclideanSpace ℂ (Fin L)) w
      have hinner : inner ℂ (WithLp.toLp 2 (star g₀) : EuclideanSpace ℂ (Fin L)) w =
          ∑ l : Fin L, g₀ l * w l := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_star]
        exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
      have hnorm : ‖(WithLp.toLp 2 (star g₀) : EuclideanSpace ℂ (Fin L))‖ =
          ‖WithLp.toLp 2 g₀‖ := by
        simp [EuclideanSpace.norm_eq]
      rw [hinner, hnorm] at hcs
      exact hcs
    have hw_norm : ‖w‖ ≤ Real.sqrt P_max := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw
    have hmul : ‖∑ l : Fin L, g₀ l * w l‖ ≤ Real.sqrt P_max * ‖WithLp.toLp 2 g₀‖ :=
      hdot.trans (by nlinarith [norm_nonneg (WithLp.toLp 2 g₀)])
    calc (M : ℝ) * (‖h₀‖ * ‖∑ l : Fin L, g₀ l * w l‖)
        ≤ (M : ℝ) * (‖h₀‖ * (Real.sqrt P_max * ‖WithLp.toLp 2 g₀‖)) := by
          gcongr
      _ = (M : ℝ) * Real.sqrt P_max * (‖h₀‖ * ‖WithLp.toLp 2 g₀‖) := by ring
  have hmem : (M : ℝ) * Real.sqrt P_max * (‖h₀‖ * ‖WithLp.toLp 2 g₀‖) ∈
      (fun w : EuclideanSpace ℂ (Fin L) ↦
        coherentChannelMag (fun _ : Fin M ↦ h₀)
          (Matrix.of fun (_ : Fin M) (l : Fin L) ↦ g₀ l) w.ofLp) ''
        Metric.closedBall 0 (Real.sqrt P_max) := by
    by_cases hg0 : ‖WithLp.toLp 2 g₀‖ = 0
    · refine ⟨0, by simp [Metric.mem_closedBall, Real.sqrt_nonneg], ?_⟩
      simp [coherentChannelMag_const, hg0]
    · have hg0_pos : 0 < ‖WithLp.toLp 2 g₀‖ :=
        lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg0)
      let c : ℝ := Real.sqrt P_max / ‖WithLp.toLp 2 g₀‖
      let w0 : EuclideanSpace ℂ (Fin L) := (c : ℂ) • WithLp.toLp 2 (star g₀)
      have hc_nn : 0 ≤ c := div_nonneg (Real.sqrt_nonneg _) hg0_pos.le
      have hw0_norm : ‖w0‖ = Real.sqrt P_max := by
        dsimp [w0]
        simp only [norm_smul, Real.norm_of_nonneg hc_nn]
        rw [show ‖(WithLp.toLp 2 (star g₀) : EuclideanSpace ℂ (Fin L))‖ = ‖WithLp.toLp 2 g₀‖ by
            simp [EuclideanSpace.norm_eq],
          div_mul_cancel₀ _ hg0_pos.ne']
      refine ⟨w0, by simpa [Metric.mem_closedBall, dist_zero_right] using hw0_norm.le, ?_⟩
      dsimp only
      rw [coherentChannelMag_const]
      have hdot0 : ∑ l : Fin L, g₀ l * w0 l = ((Real.sqrt P_max * ‖WithLp.toLp 2 g₀‖ : ℝ) : ℂ) := by
        have hsum : ∑ l : Fin L, g₀ l * w0 l =
            (c : ℂ) * ∑ l : Fin L, ((‖g₀ l‖ ^ 2 : ℝ) : ℂ) := by
          simp only [w0, PiLp.smul_apply, smul_eq_mul, Pi.star_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [show g₀ l * ((c : ℂ) * star (g₀ l)) = (c : ℂ) * (g₀ l * star (g₀ l)) by ring,
            Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
        rw [hsum, ← Complex.ofReal_sum, ← Complex.ofReal_mul]
        congr 1
        have hsq : ∑ l : Fin L, ‖g₀ l‖ ^ 2 = ‖WithLp.toLp 2 g₀‖ ^ 2 := by
          rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        rw [hsq, show c * ‖WithLp.toLp 2 g₀‖ ^ 2 = Real.sqrt P_max * ‖WithLp.toLp 2 g₀‖ by
          dsimp [c]; field_simp [hg0_pos.ne']]
      rw [hdot0, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (norm_nonneg _))]
      ring
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)

/-- General-`L` MISO diversity-order `1` collapse under optimal `(P2)` beamforming and phase shifts
(`optChannelMag`): for arbitrary `L : ℕ`, `0 < M`, `0 ≤ P_max`, and `0 < γBar`, increasing `M` in
the fully correlated Compact RIS limit acts solely as an `M^2` SNR power scaling on a single
element MISO link `√P_max · ‖h_0‖ · ‖g_0‖₂`. -/
theorem correlated_optChannelMag_outageProb_eq_scaled_snr {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {M L : ℕ} (hM : 0 < M) {P_max γBar R : ℝ} (hP : 0 ≤ P_max) (hγ : 0 < γBar)
    {h_corr : Ω → Fin M → ℂ} {G_corr : Ω → Matrix (Fin M) (Fin L) ℂ}
    {h₀ : Ω → ℂ} {g₀ : Ω → Fin L → ℂ}
    (h_eq : ∀ ω m, h_corr ω m = h₀ ω) (g_eq : ∀ ω m l, G_corr ω m l = g₀ ω l) :
    outageProb P (fun ω ↦ optChannelMag P_max (h_corr ω) (G_corr ω)) γBar R =
      outageProb P (fun ω ↦ Real.sqrt P_max * (‖h₀ ω‖ * ‖WithLp.toLp 2 (g₀ ω)‖))
        (γBar * (M : ℝ) ^ 2) R := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h_op : ∀ ω, optChannelMag P_max (h_corr ω) (G_corr ω) =
      (M : ℝ) * (Real.sqrt P_max * (‖h₀ ω‖ * ‖WithLp.toLp 2 (g₀ ω)‖)) := fun ω ↦ by
    have hh : h_corr ω = fun _ ↦ h₀ ω := funext (h_eq ω)
    have hG : G_corr ω = Matrix.of fun _ l ↦ g₀ ω l := by ext m l; exact g_eq ω m l
    rw [hh, hG, optChannelMag_const hP]; ring
  rw [outageProb_eq_measureReal_Iio P (Filter.Eventually.of_forall fun _ ↦
      optChannelMag_nonneg _ _ _) hγ,
    outageProb_eq_measureReal_Iio P (Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      (by positivity : 0 < γBar * (M : ℝ) ^ 2)]
  congr 1; ext ω
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h_op ω, outageThreshold_def, outageThreshold_def,
    div_mul_eq_div_div, Real.sqrt_div' _ (sq_nonneg (M : ℝ)), Real.sqrt_sq hM_pos.le]
  exact ⟨fun h ↦ (lt_div_iff₀' hM_pos).mpr h, fun h ↦ (lt_div_iff₀' hM_pos).mp h⟩

/-- General-`L` MISO diversity-order `M` upper bound under optimal `(P2)` beamforming and phase
shifts (`optChannelMag 1`) in the uncorrelated Rayleigh regime (`0 < L`): for any unit-norm
beamformer `w` (`‖w‖ ≤ 1`), `optChannelMag 1` achieves outage probability at most `p ^ M`, where
`p` is the single-element outage probability of `‖h_m‖ * ‖(G *ᵥ w)_m‖`. -/
theorem uncorrelated_optChannelMag_outageProb_le_pow {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {M L : ℕ} {γBar R : ℝ} (hγ : 0 < γBar)
    {h : Ω → Fin M → ℂ} {G : Ω → Matrix (Fin M) (Fin L) ℂ}
    {w : EuclideanSpace ℂ (Fin L)} (hw : ‖w‖ ≤ 1)
    {h₀ g₀ : Ω → ℂ}
    (h_indep : iIndepFun (fun m ω ↦ ‖h ω m‖ * ‖(G ω *ᵥ w.ofLp) m‖) P)
    (h_ident : ∀ m : Fin M,
      IdentDistrib (fun ω ↦ ‖h ω m‖ * ‖(G ω *ᵥ w.ofLp) m‖) (fun ω ↦ ‖h₀ ω‖ * ‖g₀ ω‖) P P) :
    outageProb P (fun ω ↦ optChannelMag 1 (h ω) (G ω)) γBar R ≤
      (outageProb P (fun ω ↦ ‖h₀ ω‖ * ‖g₀ ω‖) γBar R) ^ M := by
  have hle_coh : outageProb P (fun ω ↦ optChannelMag 1 (h ω) (G ω)) γBar R ≤
      outageProb P (fun ω ↦ coherentChannelMag (h ω) (G ω) w.ofLp) γBar R := by
    rw [outageProb_def, outageProb_def]
    refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
    have hsq : γBar * (coherentChannelMag (h ω) (G ω) w.ofLp) ^ 2 ≤
        γBar * (optChannelMag 1 (h ω) (G ω)) ^ 2 := by
      have hφ := coherentSNR_attained γBar (h ω) (G ω) w.ofLp
      have hle := receivedSNR_le_sq_optChannelMag hγ.le zero_le_one (h ω)
        (fun m ↦ -(star (h ω m)).arg - ((G ω *ᵥ w.ofLp) m).arg) (G ω)
        (by nlinarith [norm_nonneg w, hw])
      rw [hφ, coherentSNR_def] at hle
      exact hle
    have hpos : 0 < 1 + γBar * (coherentChannelMag (h ω) (G ω) w.ofLp) ^ 2 := by positivity
    exact lt_of_le_of_lt (Real.logb_le_logb_of_le one_lt_two hpos (by linarith)) hω
  refine hle_coh.trans ?_
  let G' : Ω → Matrix (Fin M) (Fin 1) ℂ := fun ω ↦ Matrix.of fun m _ ↦ (G ω *ᵥ w.ofLp) m
  have heq : (fun ω ↦ coherentChannelMag (h ω) (G ω) w.ofLp) =
      fun ω ↦ coherentChannelMag (h ω) (G' ω) (fun _ ↦ 1) := by
    ext ω; exact coherentChannelMag_eq_finOne_mulVec (h ω) (G ω) w.ofLp
  rw [heq]
  exact uncorrelated_outageProb_le_pow P hγ (G := G') h_indep h_ident

end Papers.arxiv_2511_18663

end

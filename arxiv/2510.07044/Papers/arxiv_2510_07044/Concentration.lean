module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendrik Bernd Zarucha, Peter Jung, Giuseppe
   Caire, "Robustness of Covariance Estimators with Application in Activity Detection",
   arXiv:2510.07044 (v2), https://arxiv.org/abs/2510.07044. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07044.Defs
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic

import PaperLib.Probability.Concentration.GaussianLinearForm
import PaperLib.Probability.Concentration.SubWeibullBernstein
import PaperLib.Probability.Distributions.GaussianSum
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms

/-!
# Sample Covariance Concentration and Gaussian Signal-Plus-Noise Law

This module proves the Frobenius-norm Bernstein concentration inequality for the sample covariance
matrix $\frac{1}{K} Y Y^H$ of mutually independent centered proper complex Gaussian columns,
together with the proper complex Gaussian marginal law and mutual column independence of the
signal-plus-noise measurement model $Y = A \sqrt{\mathrm{diag}(x)} H + E$ in `arXiv:2510.07044v2`.

## Main declarations

* `Papers.arxiv_2510_07044.maxDiagRe`, `Papers.arxiv_2510_07044.le_maxDiagRe`,
  `Papers.arxiv_2510_07044.re_diag_pos_of_posDef`, `Papers.arxiv_2510_07044.maxDiagRe_pos`:
  maximum real diagonal entry $\max_{m \in [M]} \mathrm{Re}(\Sigma'_{m, m})$ of an $M \times M$
  complex matrix and its strict positivity on Hermitian positive-definite matrices.
* `Papers.arxiv_2510_07044.exists_sampleCov_concentration_constant`: existence of an explicit
  universal constant $c > 0$ governing the high-probability Frobenius-norm concentration of
  $\frac{1}{K} Y Y^H$ around $\Sigma'$ for independent $\mathcal{CN}(0, \Sigma')$ columns.
* `Papers.arxiv_2510_07044.hasLaw_and_iIndepFun_measurement_cols`: centered proper complex
  Gaussian law $\mathcal{CN}(0, \mathcal{A}(x) + \Sigma)$ and mutual independence across columns of
  $Y = A \sqrt{\mathrm{diag}(x)} H + E$.

## Source correspondence

* `Sections/proof_concentration_argument.tex`:
  `\label{Subsection:concentration_argument}`, `\label{Lemma:concentration}`.
* `Sections/result_activity_detection.tex`:
  `\label{Theorem:ad_errors}` (signal-plus-noise measurement model).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_07044

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ComplexOrder ENNReal Matrix MatrixOrder NNReal Topology

/-! ### 1. Maximum Diagonal Entry of a Hermitian Positive-Definite Matrix -/

/-- The maximum real part $\max_{m \in [M]} \mathrm{Re}(\Sigma'_{m, m})$ of the diagonal entries of
an $M \times M$ complex matrix (`M > 0`). For Hermitian matrices, all diagonal entries are real, so
this equals $\sup_{m \in [M]} \Sigma'_{m, m}$. -/
def maxDiagRe {M : ℕ} [NeZero M] (Sigma' : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun m : Fin M ↦ (Sigma' m m).re

theorem maxDiagRe_def {M : ℕ} [NeZero M] (Sigma' : Matrix (Fin M) (Fin M) ℂ) :
    maxDiagRe Sigma' =
      Finset.univ.sup' Finset.univ_nonempty fun m : Fin M ↦ (Sigma' m m).re := by rfl

/-- Every diagonal real part `(Sigma' m m).re` is bounded above by `maxDiagRe Sigma'`. -/
theorem le_maxDiagRe {M : ℕ} [NeZero M] (Sigma' : Matrix (Fin M) (Fin M) ℂ) (m : Fin M) :
    (Sigma' m m).re ≤ maxDiagRe Sigma' :=
  Finset.le_sup' (fun m' : Fin M ↦ (Sigma' m' m').re) (Finset.mem_univ m)

@[simp]
theorem maxDiagRe_le_iff {M : ℕ} [NeZero M] {Sigma' : Matrix (Fin M) (Fin M) ℂ} {b : ℝ} :
    maxDiagRe Sigma' ≤ b ↔ ∀ m : Fin M, (Sigma' m m).re ≤ b := by
  simp [maxDiagRe_def]

/-- Every diagonal entry of a Hermitian positive-definite complex matrix has strictly positive real
part. -/
theorem re_diag_pos_of_posDef {M : ℕ} {Sigma' : Matrix (Fin M) (Fin M) ℂ}
    (hSigma' : Sigma'.PosDef) (m : Fin M) :
    0 < (Sigma' m m).re := by
  have hdiag : 0 < Sigma' m m := hSigma'.diag_pos
  have hre : ((Sigma' m m).re : ℂ) = Sigma' m m := by
    simpa using congr_fun hSigma'.isHermitian.coe_re_diag m
  exact Complex.zero_lt_real.mp (hre.symm ▸ hdiag)

/-- For any nonempty dimension `M` and Hermitian positive-definite `Sigma'`, `maxDiagRe Sigma'` is
strictly positive. -/
theorem maxDiagRe_pos {M : ℕ} [NeZero M] {Sigma' : Matrix (Fin M) (Fin M) ℂ}
    (hSigma' : Sigma'.PosDef) :
    0 < maxDiagRe Sigma' :=
  lt_of_lt_of_le (re_diag_pos_of_posDef hSigma' 0) (le_maxDiagRe Sigma' 0)

/-! ### 2. Sub-Weibull Closure Helpers for Complex Gaussian Products -/

private lemma hasSubWeibullTail_neg {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {c K r : ℝ} (hX : HasSubWeibullTail X μ c K r) :
    HasSubWeibullTail (fun ω ↦ -X ω) μ c K r := by
  rw [hasSubWeibullTail_iff] at hX ⊢
  refine ⟨hX.1, hX.2.1, hX.2.2.1, fun t ht ↦ ?_⟩
  simpa only [abs_neg] using hX.2.2.2 t ht

private lemma hasSubWeibullTail_add_exp_one_scale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {c₁ c₂ K : ℝ}
    (hX : HasSubWeibullTail X μ c₁ K 1) (hY : HasSubWeibullTail Y μ c₂ K 1) :
    HasSubWeibullTail (fun ω ↦ X ω + Y ω) μ (c₁ + c₂) (2 * K) 1 := by
  rw [hasSubWeibullTail_iff] at hX hY ⊢
  obtain ⟨hc₁, hK, _, hX_tail⟩ := hX
  obtain ⟨hc₂, _, _, hY_tail⟩ := hY
  refine ⟨add_pos hc₁ hc₂, by positivity, zero_lt_one, fun t ht ↦ ?_⟩
  have hsub : {ω | t ≤ |X ω + Y ω|} ⊆ {ω | t / 2 ≤ |X ω|} ∪ {ω | t / 2 ≤ |Y ω|} := by
    intro ω hω
    simp only [mem_ofPred_eq, mem_union] at hω ⊢
    by_contra hnot
    push Not at hnot
    linarith [abs_add_le (X ω) (Y ω)]
  have hexp : -((t / 2) / K) ^ (1 : ℝ) = -(t / (2 * K)) ^ (1 : ℝ) := by
    rw [Real.rpow_one, Real.rpow_one]; ring
  calc μ {ω | t ≤ |X ω + Y ω|}
      ≤ μ ({ω | t / 2 ≤ |X ω|} ∪ {ω | t / 2 ≤ |Y ω|}) := measure_mono hsub
    _ ≤ μ {ω | t / 2 ≤ |X ω|} + μ {ω | t / 2 ≤ |Y ω|} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (c₁ * Real.exp (-((t / 2) / K) ^ (1 : ℝ))) +
          ENNReal.ofReal (c₂ * Real.exp (-((t / 2) / K) ^ (1 : ℝ))) :=
        add_le_add (hX_tail (t / 2) (by positivity)) (hY_tail (t / 2) (by positivity))
    _ = ENNReal.ofReal ((c₁ + c₂) * Real.exp (-(t / (2 * K)) ^ (1 : ℝ))) := by
        rw [hexp, ← ENNReal.ofReal_add (mul_nonneg hc₁.le (Real.exp_nonneg _))
          (mul_nonneg hc₂.le (Real.exp_nonneg _)), add_mul]

private lemma hasSubWeibullTail_sub_exp_one_scale {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} {c₁ c₂ K : ℝ}
    (hX : HasSubWeibullTail X μ c₁ K 1) (hY : HasSubWeibullTail Y μ c₂ K 1) :
    HasSubWeibullTail (fun ω ↦ X ω - Y ω) μ (c₁ + c₂) (2 * K) 1 := by
  simpa only [sub_eq_add_neg] using
    hasSubWeibullTail_add_exp_one_scale hX (hasSubWeibullTail_neg hY)

private lemma hasSubWeibullTail_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0} {B : ℝ}
    (hLaw : HasLaw X (gaussianReal 0 v) P) (hv_pos : 0 < (v : ℝ))
    (hv_le : (v : ℝ) ≤ B / 2) (hB : 0 < B) :
    HasSubWeibullTail X P 2 (Real.sqrt B) 2 := by
  have hsg : HasSubgaussianMGF X v P := hLaw.hasSubgaussianMGF_gaussianReal_zero
  rw [hasSubWeibullTail_iff_measureReal]
  refine ⟨by norm_num, Real.sqrt_pos.mpr hB, by norm_num, fun t ht ↦ ?_⟩
  have hsub : {ω | t ≤ |X ω|} ⊆ {ω | t ≤ X ω} ∪ {ω | t ≤ -X ω} :=
    fun _ hω ↦ by simpa only [mem_ofPred_eq, mem_union, le_abs] using hω
  have hexp_le : -t ^ 2 / (2 * (v : ℝ)) ≤ -(t / Real.sqrt B) ^ (2 : ℝ) := by
    rw [Real.rpow_two, div_pow, Real.sq_sqrt hB.le, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith))
  calc P.real {ω | t ≤ |X ω|}
      ≤ P.real {ω | t ≤ X ω} + P.real {ω | t ≤ -X ω} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ Real.exp (-t ^ 2 / (2 * (v : ℝ))) + Real.exp (-t ^ 2 / (2 * (v : ℝ))) :=
        add_le_add (hsg.measure_ge_le ht) (hsg.neg.measure_ge_le ht)
    _ ≤ 2 * Real.exp (-(t / Real.sqrt B) ^ (2 : ℝ)) := by
        linarith [Real.exp_le_exp.mpr hexp_le]

private lemma hasLaw_re_eval_properComplexGaussian {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → Fin M → ℂ} {Sigma' : Matrix (Fin M) (Fin M) ℂ}
    (hSigma' : Sigma'.PosSemidef)
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0 Sigma') P) (m : Fin M) :
    HasLaw (fun ω ↦ (Z ω m).re) (gaussianReal 0 ((Sigma' m m).re / 2).toNNReal) P := by
  have hdot := hZ.re_dotProduct_properComplexGaussianMeasure hSigma' (Pi.single m 1)
  have hmean : (star (Pi.single m (1 : ℂ)) ⬝ᵥ (0 : Fin M → ℂ)).re = 0 := by simp
  have hvar : (star (Pi.single m (1 : ℂ)) ⬝ᵥ Sigma' *ᵥ Pi.single m (1 : ℂ)).re =
      (Sigma' m m).re := by simp
  have hfun : (fun ω ↦ (star (Pi.single m (1 : ℂ)) ⬝ᵥ Z ω).re) = fun ω ↦ (Z ω m).re := by
    funext ω; simp
  rwa [hmean, hvar, hfun] at hdot

private lemma hasLaw_im_eval_properComplexGaussian {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → Fin M → ℂ} {Sigma' : Matrix (Fin M) (Fin M) ℂ}
    (hSigma' : Sigma'.PosSemidef)
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0 Sigma') P) (m : Fin M) :
    HasLaw (fun ω ↦ (Z ω m).im) (gaussianReal 0 ((Sigma' m m).re / 2).toNNReal) P := by
  have hdot := hZ.re_dotProduct_properComplexGaussianMeasure hSigma' (Pi.single m Complex.I)
  have hmean : (star (Pi.single m Complex.I) ⬝ᵥ (0 : Fin M → ℂ)).re = 0 := by simp
  have hvar : (star (Pi.single m Complex.I) ⬝ᵥ Sigma' *ᵥ Pi.single m Complex.I).re =
      (Sigma' m m).re := by simp
  have hfun : (fun ω ↦ (star (Pi.single m Complex.I) ⬝ᵥ Z ω).re) = fun ω ↦ (Z ω m).im := by
    funext ω; simp
  rwa [hmean, hvar, hfun] at hdot

private lemma hasSubWeibullTail_re_im_mul_conj {M : ℕ} [NeZero M] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → Fin M → ℂ}
    {Sigma' : Matrix (Fin M) (Fin M) ℂ} (hSigma' : Sigma'.PosDef)
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0 Sigma') P)
    (m₁ m₂ : Fin M) :
    HasSubWeibullTail (fun ω ↦ (Z ω m₁ * star (Z ω m₂)).re) P 8 (2 * maxDiagRe Sigma') 1 ∧
      HasSubWeibullTail (fun ω ↦ (Z ω m₁ * star (Z ω m₂)).im) P 8 (2 * maxDiagRe Sigma') 1 := by
  set B : ℝ := maxDiagRe Sigma'
  have hB : 0 < B := maxDiagRe_pos hSigma'
  have hcoord_sw : ∀ m : Fin M,
      HasSubWeibullTail (fun ω ↦ (Z ω m).re) P 2 (Real.sqrt B) 2 ∧
        HasSubWeibullTail (fun ω ↦ (Z ω m).im) P 2 (Real.sqrt B) 2 := by
    intro m
    have hd_pos : 0 < (Sigma' m m).re / 2 := half_pos (re_diag_pos_of_posDef hSigma' m)
    have hd_le : (Sigma' m m).re / 2 ≤ B / 2 := by linarith [le_maxDiagRe Sigma' m]
    set v : ℝ≥0 := ((Sigma' m m).re / 2).toNNReal
    have hv_coe : (v : ℝ) = (Sigma' m m).re / 2 := Real.coe_toNNReal _ hd_pos.le
    exact ⟨hasSubWeibullTail_of_hasLaw_gaussianReal
        (hasLaw_re_eval_properComplexGaussian hSigma'.posSemidef hZ m)
        (by linarith) (by linarith) hB,
      hasSubWeibullTail_of_hasLaw_gaussianReal
        (hasLaw_im_eval_properComplexGaussian hSigma'.posSemidef hZ m)
        (by linarith) (by linarith) hB⟩
  obtain ⟨hre₁, him₁⟩ := hcoord_sw m₁
  obtain ⟨hre₂, him₂⟩ := hcoord_sw m₂
  have hprod (U V : Ω → ℝ) (hU : HasSubWeibullTail U P 2 (Real.sqrt B) 2)
      (hV : HasSubWeibullTail V P 2 (Real.sqrt B) 2) :
      HasSubWeibullTail (fun ω ↦ U ω * V ω) P 4 B 1 := by
    have hm := hU.mul hV
    rw [Real.mul_self_sqrt hB.le, show (2 : ℝ) + 2 = 4 by norm_num,
      show (2 : ℝ) * 2 / 4 = 1 by norm_num] at hm
    exact hm
  have h_re_eq : (fun ω ↦ (Z ω m₁ * star (Z ω m₂)).re) =
      fun ω ↦ (Z ω m₁).re * (Z ω m₂).re + (Z ω m₁).im * (Z ω m₂).im := by
    funext ω; simp [Complex.mul_re]
  have h_im_eq : (fun ω ↦ (Z ω m₁ * star (Z ω m₂)).im) =
      fun ω ↦ (Z ω m₁).im * (Z ω m₂).re - (Z ω m₁).re * (Z ω m₂).im := by
    funext ω
    simp only [Complex.mul_im, RCLike.star_def, Complex.conj_re, Complex.conj_im]
    ring
  rw [h_re_eq, h_im_eq]
  have h44 : (4 : ℝ) + 4 = 8 := by norm_num
  exact ⟨h44 ▸ hasSubWeibullTail_add_exp_one_scale (hprod _ _ hre₁ hre₂) (hprod _ _ him₁ him₂),
    h44 ▸ hasSubWeibullTail_sub_exp_one_scale (hprod _ _ him₁ hre₂) (hprod _ _ hre₁ him₂)⟩

private lemma integral_re_im_mul_conj_properComplexGaussian {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → Fin M → ℂ} {Sigma' : Matrix (Fin M) (Fin M) ℂ}
    (hSigma' : Sigma'.PosSemidef)
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0 Sigma') P)
    (m₁ m₂ : Fin M) :
    (∫ ω, (Z ω m₁ * star (Z ω m₂)).re ∂P) = (Sigma' m₁ m₂).re ∧
      (∫ ω, (Z ω m₁ * star (Z ω m₂)).im ∂P) = (Sigma' m₁ m₂).im := by
  let g : (Fin M → ℂ) → ℂ := fun z ↦ z m₁ * star (z m₂)
  have hg_meas : Measurable g := by fun_prop
  have hg_int_law : Integrable g (P.map Z) := by
    rw [hZ.map_eq]
    have hi :=
      TauCeti.Probability.integrable_mul_conj_sub_properComplexGaussianMeasure 0 Sigma' m₁ m₂
    simpa only [Pi.zero_apply, sub_zero] using hi
  have hg_int : Integrable (fun ω ↦ Z ω m₁ * star (Z ω m₂)) P :=
    (integrable_map_measure hg_meas.aestronglyMeasurable hZ.aemeasurable).mp hg_int_law
  have hg_eq : (∫ ω, Z ω m₁ * star (Z ω m₂) ∂P) = Sigma' m₁ m₂ := by
    change (∫ ω, g (Z ω) ∂P) = Sigma' m₁ m₂
    rw [← integral_map hZ.aemeasurable hg_meas.aestronglyMeasurable, hZ.map_eq]
    have hm :=
      TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0 hSigma' m₁ m₂
    simpa only [g, Pi.zero_apply, sub_zero] using hm
  refine ⟨?_, ?_⟩
  · have hre := Complex.reCLM.integral_comp_comm hg_int
    change (∫ ω, (Z ω m₁ * star (Z ω m₂)).re ∂P) = (∫ ω, Z ω m₁ * star (Z ω m₂) ∂P).re at hre
    rw [hre, hg_eq]
  · have him := Complex.imCLM.integral_comp_comm hg_int
    change (∫ ω, (Z ω m₁ * star (Z ω m₂)).im ∂P) = (∫ ω, Z ω m₁ * star (Z ω m₂) ∂P).im at him
    rw [him, hg_eq]

/-! ### 3. Sample Covariance Bernstein Concentration Inequality -/

private lemma bernstein_exponent_lower_bound {M K : ℕ} [NeZero M] [NeZero K]
    {B ξ : ℝ} (hB : 0 < B) (hξ : 0 < ξ) :
    let t : ℝ := (K : ℝ) * ξ / (Real.sqrt 2 * (M : ℝ))
    let V : ℝ := (K : ℝ) * (256 * B ^ 2)
    let M₀ : ℝ := 4 * B
    let μ : ℝ := min (9 * ξ ^ 2 / (128 * (M : ℝ) ^ 2 * B ^ 2))
      (3 * ξ / (8 * Real.sqrt 2 * (M : ℝ) * B))
    (1 / 144 : ℝ) * (K : ℝ) * μ ≤ t ^ 2 / (2 * (V + M₀ * t)) := by
  intro t V M₀ μ
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hsqrt2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have ht : 0 < t := by positivity
  have hV : 0 < V := by positivity
  have hM₀ : 0 < M₀ := by positivity
  have ht_sq : t ^ 2 = (K : ℝ) ^ 2 * ξ ^ 2 / (2 * (M : ℝ) ^ 2) := by
    dsimp [t]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
  rcases le_or_gt (M₀ * t) V with hle | hgt
  · have hdiv : t ^ 2 / (4 * V) ≤ t ^ 2 / (2 * (V + M₀ * t)) :=
      div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
    have hid : t ^ 2 / (4 * V) =
        (1 / 144 : ℝ) * (K : ℝ) * (9 * ξ ^ 2 / (128 * (M : ℝ) ^ 2 * B ^ 2)) := by
      rw [ht_sq]; dsimp [V]; field_simp; ring
    exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans (hid ▸ hdiv)
  · have hdiv : t ^ 2 / (4 * (M₀ * t)) ≤ t ^ 2 / (2 * (V + M₀ * t)) :=
      div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
    have hid : t ^ 2 / (4 * (M₀ * t)) =
        (1 / 6 : ℝ) * (K : ℝ) * (3 * ξ / (8 * Real.sqrt 2 * (M : ℝ) * B)) := by
      dsimp [t, M₀]; field_simp; ring
    have hμ_nn : 0 ≤ μ := le_min (by positivity) (by positivity)
    calc (1 / 144 : ℝ) * (K : ℝ) * μ
        ≤ (1 / 6 : ℝ) * (K : ℝ) * μ := by nlinarith
      _ ≤ (1 / 6 : ℝ) * (K : ℝ) * (3 * ξ / (8 * Real.sqrt 2 * (M : ℝ) * B)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = t ^ 2 / (4 * (M₀ * t)) := hid.symm
      _ ≤ t ^ 2 / (2 * (V + M₀ * t)) := hdiv

private lemma frobenius_sampleCov_sub_le_of_entry_sum_le {M K : ℕ} [NeZero M] [NeZero K]
    (Y_mat : Matrix (Fin M) (Fin K) ℂ) (Sigma' : Matrix (Fin M) (Fin M) ℂ)
    {ξ : ℝ} (hξ : 0 < ξ)
    (hR : ∀ m₁ m₂ : Fin M,
      |∑ k : Fin K, ((Y_mat m₁ k * star (Y_mat m₂ k)).re - (Sigma' m₁ m₂).re)| ≤
        (K : ℝ) * ξ / (Real.sqrt 2 * (M : ℝ)))
    (hI : ∀ m₁ m₂ : Fin M,
      |∑ k : Fin K, ((Y_mat m₁ k * star (Y_mat m₂ k)).im - (Sigma' m₁ m₂).im)| ≤
        (K : ℝ) * ξ / (Real.sqrt 2 * (M : ℝ))) :
    (open scoped Matrix.Norms.Frobenius in ‖Matrix.sampleCovariance Y_mat - Sigma'‖) ≤ ξ := by
  open scoped Matrix.Norms.Frobenius in
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hK : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  set D : Matrix (Fin M) (Fin M) ℂ := Matrix.sampleCovariance Y_mat - Sigma'
  have hentry_sq : ∀ m₁ m₂ : Fin M, Complex.normSq (D m₁ m₂) ≤ ξ ^ 2 / (M : ℝ) ^ 2 := by
    intro m₁ m₂
    have hD_apply : D m₁ m₂ =
        ((1 / (K : ℝ) : ℝ) : ℂ) * (∑ k : Fin K, Y_mat m₁ k * star (Y_mat m₂ k)) -
          Sigma' m₁ m₂ := by
      simp [D, Matrix.sampleCovariance_apply, Matrix.sub_apply, Complex.real_smul]
    have hD_re : (D m₁ m₂).re =
        (1 / (K : ℝ)) *
          ∑ k : Fin K, ((Y_mat m₁ k * star (Y_mat m₂ k)).re - (Sigma' m₁ m₂).re) := by
      rw [hD_apply, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.re_sum, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hD_im : (D m₁ m₂).im =
        (1 / (K : ℝ)) *
          ∑ k : Fin K, ((Y_mat m₁ k * star (Y_mat m₂ k)).im - (Sigma' m₁ m₂).im) := by
      rw [hD_apply, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, Complex.im_sum, Finset.sum_sub_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hre_abs : |(D m₁ m₂).re| ≤ ξ / (Real.sqrt 2 * (M : ℝ)) := by
      rw [hD_re, abs_mul, abs_of_pos (one_div_pos.mpr hK)]
      exact (mul_le_mul_of_nonneg_left (hR m₁ m₂) (by positivity)).trans_eq (by field_simp)
    have him_abs : |(D m₁ m₂).im| ≤ ξ / (Real.sqrt 2 * (M : ℝ)) := by
      rw [hD_im, abs_mul, abs_of_pos (one_div_pos.mpr hK)]
      exact (mul_le_mul_of_nonneg_left (hI m₁ m₂) (by positivity)).trans_eq (by field_simp)
    have hre_sq : (D m₁ m₂).re ^ 2 ≤ (ξ / (Real.sqrt 2 * (M : ℝ))) ^ 2 := by
      rw [← sq_abs ((D m₁ m₂).re)]; exact pow_le_pow_left₀ (abs_nonneg _) hre_abs 2
    have him_sq : (D m₁ m₂).im ^ 2 ≤ (ξ / (Real.sqrt 2 * (M : ℝ))) ^ 2 := by
      rw [← sq_abs ((D m₁ m₂).im)]; exact pow_le_pow_left₀ (abs_nonneg _) him_abs 2
    have hsum_sq : 2 * (ξ / (Real.sqrt 2 * (M : ℝ))) ^ 2 = ξ ^ 2 / (M : ℝ) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]; field_simp
    rw [Complex.normSq_apply]
    linarith [sq (D m₁ m₂).re, sq (D m₁ m₂).im]
  have hnorm_sq : ‖D‖ ^ 2 ≤ ξ ^ 2 := by
    rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
    calc ∑ m₁ : Fin M, ∑ m₂ : Fin M, Complex.normSq (D m₁ m₂)
        ≤ ∑ _m₁ : Fin M, ∑ _m₂ : Fin M, (ξ ^ 2 / (M : ℝ) ^ 2) :=
          Finset.sum_le_sum fun m₁ _ ↦ Finset.sum_le_sum fun m₂ _ ↦ hentry_sq m₁ m₂
      _ = ξ ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
  nlinarith [norm_nonneg D]

/-- **Sample covariance Frobenius-norm concentration**: there exists a universal constant $c > 0$
such that whenever the $K$ columns of $Y \in \mathbb{C}^{M \times K}$ are mutually independent
centered proper complex Gaussian random vectors $\mathcal{CN}(0, \Sigma')$ with
$\Sigma' \in \mathbb{HPD}^M$, we have $\left\|\frac{1}{K} Y Y^H - \Sigma'\right\|_F \le \xi$ for
every $\xi > 0$ with probability at least
$$1 - M(M + 1) \exp\left(-c K \min\left\{\frac{9 \xi^2}{128 M^2 (\max_m \Sigma'_{m,m})^2},
  \frac{3 \xi}{8 \sqrt{2} M \max_m \Sigma'_{m,m}}\right\}\right).$$ -/
theorem exists_sampleCov_concentration_constant :
    ∃ c : ℝ, 0 < c ∧
      ∀ {M K : ℕ} [NeZero M] [NeZero K]
        {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (Y : Ω → Matrix (Fin M) (Fin K) ℂ)
        {Sigma' : Matrix (Fin M) (Fin M) ℂ}, Sigma'.PosDef →
        (∀ k : Fin K,
          ProbabilityTheory.HasLaw (fun ω ↦ (Y ω).col k)
            (TauCeti.Probability.properComplexGaussianMeasure 0 Sigma') P) →
        ProbabilityTheory.iIndepFun (fun (k : Fin K) ω ↦ (Y ω).col k) P →
        ∀ {ξ : ℝ}, 0 < ξ →
        1 - (M : ℝ) * ((M : ℝ) + 1) * Real.exp (-c * (K : ℝ) *
          min (9 * ξ ^ 2 / (128 * (M : ℝ) ^ 2 * maxDiagRe Sigma' ^ 2))
              (3 * ξ / (8 * Real.sqrt 2 * (M : ℝ) * maxDiagRe Sigma'))) ≤
          P.real {ω | (open scoped Matrix.Norms.Frobenius in
            ‖Matrix.sampleCovariance (Y ω) - Sigma'‖) ≤ ξ} := by
  refine ⟨1 / 432, by norm_num, ?_⟩
  intro M K _ _ Ω _ P _ Y Sigma' hSigma' hLaw hIndep ξ hξ
  -- Replace the columns of `Y` by genuinely measurable a.e.-equal representatives.
  let gCol : Fin K → Ω → Fin M → ℂ := fun k ↦ (hLaw k).aemeasurable.mk (fun ω ↦ (Y ω).col k)
  have hgCol_meas : ∀ k : Fin K, Measurable (gCol k) :=
    fun k ↦ (hLaw k).aemeasurable.measurable_mk
  have hgCol_ae : ∀ k : Fin K, (fun ω ↦ (Y ω).col k) =ᵐ[P] gCol k :=
    fun k ↦ (hLaw k).aemeasurable.ae_eq_mk
  let Y' : Ω → Matrix (Fin M) (Fin K) ℂ := fun ω m k ↦ gCol k ω m
  have hY_ae : Y =ᵐ[P] Y' :=
    (ae_all_iff.mpr hgCol_ae).mono fun ω hω ↦ Matrix.ext fun m k ↦ congr_fun (hω k) m
  have hLaw' : ∀ k : Fin K,
      HasLaw (gCol k) (TauCeti.Probability.properComplexGaussianMeasure 0 Sigma') P :=
    fun k ↦ (hLaw k).congr (hgCol_ae k).symm
  have hIndep' : iIndepFun gCol P := hIndep.congr hgCol_ae
  have hprob_eq :
      P.real {ω | (open scoped Matrix.Norms.Frobenius in
          ‖Matrix.sampleCovariance (Y' ω) - Sigma'‖) ≤ ξ} =
        P.real {ω | (open scoped Matrix.Norms.Frobenius in
          ‖Matrix.sampleCovariance (Y ω) - Sigma'‖) ≤ ξ} :=
    measureReal_congr (hY_ae.symm.mono fun _ hω ↦ by simp [hω])
  rw [← hprob_eq]
  set B : ℝ := maxDiagRe Sigma'
  have hB : 0 < B := maxDiagRe_pos hSigma'
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  set μ : ℝ := min (9 * ξ ^ 2 / (128 * (M : ℝ) ^ 2 * B ^ 2))
    (3 * ξ / (8 * Real.sqrt 2 * (M : ℝ) * B))
  set z : ℝ := (1 / 432 : ℝ) * (K : ℝ) * μ
  -- Trivial regime where `1 - M * (M + 1) * exp(-z) < 0`.
  by_cases hz_small : Real.exp z < 2
  · have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr (NeZero.pos M)
    have hMM1 : (2 : ℝ) ≤ (M : ℝ) * ((M : ℝ) + 1) := by nlinarith
    have hexp_gt : 1 < (M : ℝ) * ((M : ℝ) + 1) * Real.exp (-z) := by
      have hmul := mul_lt_mul_of_pos_right (hz_small.trans_le hMM1) (Real.exp_pos (-z))
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
    have hz_eq : -(1 / 432 : ℝ) * (K : ℝ) * μ = -z := by dsimp [z]; ring
    rw [hz_eq]
    exact (by linarith : 1 - (M : ℝ) * ((M : ℝ) + 1) * Real.exp (-z) ≤ 0).trans measureReal_nonneg
  push Not at hz_small
  -- Entrywise centered real and imaginary summands and their Bernstein tail bounds.
  set t : ℝ := (K : ℝ) * ξ / (Real.sqrt 2 * (M : ℝ))
  have ht_pos : 0 < t := by positivity
  set v₀ : ℝ≥0 := Real.toNNReal (256 * B ^ 2)
  set V : ℝ≥0 := (K : ℝ≥0) * v₀
  set M₀ : ℝ≥0 := Real.toNNReal (4 * B)
  let R_entry : Fin M → Fin M → Fin K → Ω → ℝ :=
    fun m₁ m₂ k ω ↦ (gCol k ω m₁ * star (gCol k ω m₂)).re - (Sigma' m₁ m₂).re
  let I_entry : Fin M → Fin M → Fin K → Ω → ℝ :=
    fun m₁ m₂ k ω ↦ (gCol k ω m₁ * star (gCol k ω m₂)).im - (Sigma' m₁ m₂).im
  have hgCol_entry_meas : ∀ (m : Fin M) (k : Fin K), Measurable (fun ω ↦ gCol k ω m) :=
    fun m k ↦ (measurable_pi_apply m).comp (hgCol_meas k)
  have hexp_bound : 2 * Real.exp (-t ^ 2 / (2 * ((V : ℝ) + (M₀ : ℝ) * t))) ≤
      2 * Real.exp (-3 * z) := by
    have hV_coe : (V : ℝ) = (K : ℝ) * (256 * B ^ 2) := by
      simp [V, v₀, Real.coe_toNNReal _ (by positivity : 0 ≤ 256 * B ^ 2)]
    have hM₀_coe : (M₀ : ℝ) = 4 * B := Real.coe_toNNReal _ (by positivity : 0 ≤ 4 * B)
    have hbern_lb := bernstein_exponent_lower_bound (M := M) (K := K) hB hξ
    dsimp only at hbern_lb
    have h3z : -3 * z = -((1 / 144 : ℝ) * (K : ℝ) * μ) := by dsimp [z]; ring
    rw [hV_coe, hM₀_coe, h3z, neg_div]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hbern_lb)) zero_le_two
  have hsum_tail (f : (Fin M → ℂ) → ℝ) (hf_meas : Measurable f) (μ_f : ℝ)
      (hsw : ∀ k : Fin K, HasSubWeibullTail (fun ω ↦ f (gCol k ω)) P 8 (2 * B) 1)
      (hint : ∀ k : Fin K, (∫ ω, f (gCol k ω) ∂P) = μ_f) :
      P.real {ω | t < |∑ k : Fin K, (f (gCol k ω) - μ_f)|} ≤ 2 * Real.exp (-3 * z) := by
    let W_k : Fin K → Ω → ℝ := fun k ω ↦ f (gCol k ω) - μ_f
    have hW_indep : iIndepFun W_k P :=
      hIndep'.comp (fun _ v ↦ f v - μ_f) (fun _ ↦ hf_meas.sub measurable_const)
    have hv₀_eq : Real.toNNReal (8 * 8 * (2 * B) ^ 2) = v₀ := by dsimp [v₀]; congr 1; ring
    have hM₀_eq : Real.toNNReal (2 * (2 * B)) = M₀ := by dsimp [M₀]; congr 1; ring
    have hW_meas : ∀ k : Fin K, AEMeasurable (W_k k) P :=
      fun k ↦ ((hf_meas.comp (hgCol_meas k)).sub measurable_const).aemeasurable
    have hW_mean : ∀ k : Fin K, P[W_k k] = 0 := by
      intro k
      have hm_k : Measurable (fun ω ↦ f (gCol k ω)) := hf_meas.comp (hgCol_meas k)
      change (∫ ω, (f (gCol k ω) - μ_f) ∂P) = 0
      rw [integral_sub ((hsw k).integrable hm_k.aemeasurable) (integrable_const _),
        hint k, integral_const]
      simp
    have hW_bern : ∀ k : Fin K, HasBernsteinMomentBound (W_k k) v₀ M₀ P := by
      intro k
      have hm_k : Measurable (fun ω ↦ f (gCol k ω)) := hf_meas.comp (hgCol_meas k)
      have hb := (hsw k).hasBernsteinMomentBound_sub_mean hm_k.aemeasurable le_rfl
      change HasBernsteinMomentBound (fun ω ↦ f (gCol k ω) - ∫ x, f (gCol k x) ∂P)
        (Real.toNNReal (8 * 8 * (2 * B) ^ 2)) (Real.toNNReal (2 * (2 * B))) P at hb
      rwa [hint k, hv₀_eq, hM₀_eq] at hb
    have hV_sum : (∑ _k : Fin K, v₀) ≤ V := by simp [V]
    exact (measureReal_mono (ofPred_subset_ofPred.mpr fun _ hω ↦ le_of_lt hω)).trans
      ((hW_indep.measureReal_abs_sum_ge_le_of_hasBernsteinMomentBound (s := Finset.univ)
        (v := fun _ ↦ v₀) (V := V) (M := M₀)
        (fun k _ ↦ hW_meas k) (fun k _ ↦ hW_mean k) (fun k _ ↦ hW_bern k)
        hV_sum ht_pos.le).trans hexp_bound)
  have htail_entry : ∀ m₁ m₂ : Fin M,
      P.real {ω | t < |∑ k : Fin K, R_entry m₁ m₂ k ω|} ≤ 2 * Real.exp (-3 * z) ∧
        P.real {ω | t < |∑ k : Fin K, I_entry m₁ m₂ k ω|} ≤ 2 * Real.exp (-3 * z) := fun m₁ m₂ ↦
    ⟨hsum_tail (fun v ↦ (v m₁ * star (v m₂)).re) (by fun_prop) (Sigma' m₁ m₂).re
        (fun k ↦ (hasSubWeibullTail_re_im_mul_conj hSigma' (hLaw' k) m₁ m₂).1)
        (fun k ↦ (integral_re_im_mul_conj_properComplexGaussian hSigma'.posSemidef
          (hLaw' k) m₁ m₂).1),
      hsum_tail (fun v ↦ (v m₁ * star (v m₂)).im) (by fun_prop) (Sigma' m₁ m₂).im
        (fun k ↦ (hasSubWeibullTail_re_im_mul_conj hSigma' (hLaw' k) m₁ m₂).2)
        (fun k ↦ (integral_re_im_mul_conj_properComplexGaussian hSigma'.posSemidef
          (hLaw' k) m₁ m₂).2)⟩
  -- Union bound over all `M^2` real and `M^2` imaginary entry sums.
  let E_R : Fin M × Fin M → Set Ω := fun p ↦ {ω | t < |∑ k : Fin K, R_entry p.1 p.2 k ω|}
  let E_I : Fin M × Fin M → Set Ω := fun p ↦ {ω | t < |∑ k : Fin K, I_entry p.1 p.2 k ω|}
  let E_bad : Set Ω := (⋃ p ∈ (Finset.univ : Finset (Fin M × Fin M)), E_R p) ∪
    (⋃ p ∈ (Finset.univ : Finset (Fin M × Fin M)), E_I p)
  have hER_meas : ∀ p : Fin M × Fin M, MeasurableSet (E_R p) := fun p ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (Finset.measurable_sum Finset.univ fun k _ ↦ by
        have h1 := hgCol_entry_meas p.1 k; have h2 := hgCol_entry_meas p.2 k
        dsimp [R_entry]; fun_prop))
  have hEI_meas : ∀ p : Fin M × Fin M, MeasurableSet (E_I p) := fun p ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp
      (Finset.measurable_sum Finset.univ fun k _ ↦ by
        have h1 := hgCol_entry_meas p.1 k; have h2 := hgCol_entry_meas p.2 k
        dsimp [I_entry]; fun_prop))
  have hEbad_meas : MeasurableSet E_bad :=
    (Finset.measurableSet_biUnion _ fun p _ ↦ hER_meas p).union
      (Finset.measurableSet_biUnion _ fun p _ ↦ hEI_meas p)
  have hEbad_le : P.real E_bad ≤ (M : ℝ) * ((M : ℝ) + 1) * Real.exp (-z) := by
    have hcard_sum (E_sub : Fin M × Fin M → Set Ω)
        (hb : ∀ p : Fin M × Fin M, P.real (E_sub p) ≤ 2 * Real.exp (-3 * z)) :
        P.real (⋃ p ∈ (Finset.univ : Finset (Fin M × Fin M)), E_sub p) ≤
          (M : ℝ) ^ 2 * (2 * Real.exp (-3 * z)) := by
      refine (measureReal_biUnion_finset_le Finset.univ E_sub).trans ?_
      calc ∑ p : Fin M × Fin M, P.real (E_sub p)
          ≤ ∑ _p : Fin M × Fin M, (2 * Real.exp (-3 * z)) := Finset.sum_le_sum fun p _ ↦ hb p
        _ = (M : ℝ) ^ 2 * (2 * Real.exp (-3 * z)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul]; ring
    have h4exp : 4 * Real.exp (-2 * z) ≤ 1 := by
      have hsq : 4 ≤ Real.exp (2 * z) := by
        rw [show 2 * z = z + z by ring, Real.exp_add]; nlinarith [Real.exp_pos z]
      have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg (-2 * z))
      rwa [← Real.exp_add, show 2 * z + -2 * z = 0 by ring, Real.exp_zero] at hmul
    have h3z_split : Real.exp (-3 * z) = Real.exp (-2 * z) * Real.exp (-z) := by
      rw [← Real.exp_add]; congr 1; ring
    have hM_sq : (M : ℝ) ^ 2 ≤ (M : ℝ) * ((M : ℝ) + 1) := by nlinarith
    calc P.real E_bad
        ≤ P.real (⋃ p ∈ (Finset.univ : Finset (Fin M × Fin M)), E_R p) +
            P.real (⋃ p ∈ (Finset.univ : Finset (Fin M × Fin M)), E_I p) :=
          measureReal_union_le _ _
      _ ≤ (M : ℝ) ^ 2 * (2 * Real.exp (-3 * z)) + (M : ℝ) ^ 2 * (2 * Real.exp (-3 * z)) :=
          add_le_add (hcard_sum E_R fun p ↦ (htail_entry p.1 p.2).1)
            (hcard_sum E_I fun p ↦ (htail_entry p.1 p.2).2)
      _ = (4 * Real.exp (-2 * z)) * ((M : ℝ) ^ 2 * Real.exp (-z)) := by rw [h3z_split]; ring
      _ ≤ 1 * ((M : ℝ) * ((M : ℝ) + 1) * Real.exp (-z)) :=
          mul_le_mul h4exp (mul_le_mul_of_nonneg_right hM_sq (Real.exp_nonneg _))
            (by positivity) zero_le_one
      _ = (M : ℝ) * ((M : ℝ) + 1) * Real.exp (-z) := one_mul _
  have hcompl_sub : E_badᶜ ⊆
      {ω | (open scoped Matrix.Norms.Frobenius in
        ‖Matrix.sampleCovariance (Y' ω) - Sigma'‖) ≤ ξ} := by
    intro ω hω
    simp only [E_bad, mem_compl_iff, mem_union, Finset.mem_univ, iUnion_true, mem_iUnion, E_R, E_I,
      mem_ofPred_eq, not_or, not_exists, not_lt, Prod.forall] at hω
    exact frobenius_sampleCov_sub_le_of_entry_sum_le (Y' ω) Sigma' hξ hω.1 hω.2
  have hz_eq : -(1 / 432 : ℝ) * (K : ℝ) * μ = -z := by dsimp [z]; ring
  rw [hz_eq]
  calc 1 - (M : ℝ) * ((M : ℝ) + 1) * Real.exp (-z)
      ≤ 1 - P.real E_bad := sub_le_sub_left hEbad_le 1
    _ = P.real E_badᶜ := (probReal_compl_eq_one_sub hEbad_meas).symm
    _ ≤ P.real {ω | (open scoped Matrix.Norms.Frobenius in
          ‖Matrix.sampleCovariance (Y' ω) - Sigma'‖) ≤ ξ} :=
        measureReal_mono hcompl_sub

/-! ### 4. Gaussian Signal-Plus-Noise Measurement Law and Column Independence -/

private lemma measurable_matrix_col {m n : ℕ} (k : Fin n) :
    Measurable fun M_mat : Matrix (Fin m) (Fin n) ℂ ↦ M_mat.col k := by
  unfold Matrix.col
  fun_prop

private lemma measurable_matrix_cols {m n : ℕ} :
    Measurable fun M_mat : Matrix (Fin m) (Fin n) ℂ ↦ fun k : Fin n ↦ M_mat.col k :=
  Measurable.of_eval fun k ↦ measurable_matrix_col k

private lemma measurable_mulVec_const {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℂ) :
    Measurable fun v : Fin n → ℂ ↦ B *ᵥ v := by
  unfold Matrix.mulVec dotProduct
  fun_prop

private lemma complexGaussianRealCovariance_add {M : ℕ} (S₁ S₂ : Matrix (Fin M) (Fin M) ℂ) :
    TauCeti.Probability.complexGaussianRealCovariance (S₁ + S₂) =
      TauCeti.Probability.complexGaussianRealCovariance S₁ +
        TauCeti.Probability.complexGaussianRealCovariance S₂ := by
  ext i j
  cases i <;> cases j <;>
    simp only [Matrix.add_apply, TauCeti.Probability.complexGaussianRealCovariance_inl_inl,
      TauCeti.Probability.complexGaussianRealCovariance_inl_inr,
      TauCeti.Probability.complexGaussianRealCovariance_inr_inl,
      TauCeti.Probability.complexGaussianRealCovariance_inr_inr, Complex.add_re, Complex.add_im] <;>
    ring

private lemma hasLaw_add_properComplexGaussianMeasure_zero {M : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {U V : Ω → Fin M → ℂ} {S₁ S₂ : Matrix (Fin M) (Fin M) ℂ}
    (hUV : IndepFun U V P)
    (hU : HasLaw U (TauCeti.Probability.properComplexGaussianMeasure 0 S₁) P)
    (hV : HasLaw V (TauCeti.Probability.properComplexGaussianMeasure 0 S₂) P)
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    HasLaw (fun ω ↦ U ω + V ω)
      (TauCeti.Probability.properComplexGaussianMeasure 0 (S₁ + S₂)) P := by
  let φ := TauCeti.complexToRealEuclidean (Fin M)
  have hφ0 : φ 0 = 0 := map_zero φ
  have hU_real : HasLaw (fun ω ↦ φ (U ω))
      (multivariateGaussian 0 (TauCeti.Probability.complexGaussianRealCovariance S₁)) P := by
    simpa [φ, hφ0] using hU.complexToRealEuclidean_properComplexGaussianMeasure
  have hV_real : HasLaw (fun ω ↦ φ (V ω))
      (multivariateGaussian 0 (TauCeti.Probability.complexGaussianRealCovariance S₂)) P := by
    simpa [φ, hφ0] using hV.complexToRealEuclidean_properComplexGaussianMeasure
  have hUV_real : IndepFun (fun ω ↦ φ (U ω)) (fun ω ↦ φ (V ω)) P :=
    hUV.comp φ.continuous.measurable φ.continuous.measurable
  have hsum_real : HasLaw (fun ω ↦ φ (U ω) + φ (V ω))
      (multivariateGaussian 0
        (TauCeti.Probability.complexGaussianRealCovariance (S₁ + S₂))) P := by
    rw [complexGaussianRealCovariance_add]
    exact hUV_real.hasLaw_add_multivariateGaussian_zero hU_real hV_real
      ((TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff S₁).mpr hS₁)
      ((TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff S₂).mpr hS₂)
  have hpush := (hasLaw_map φ.symm.continuous.measurable.aemeasurable).comp hsum_real
  have hfun : φ.symm ∘ (fun ω ↦ φ (U ω) + φ (V ω)) = fun ω ↦ U ω + V ω := by
    funext ω; simp [Function.comp_apply, ← map_add, φ.symm_apply_apply]
  rw [TauCeti.Probability.properComplexGaussianMeasure_def, hφ0]
  simpa [φ, hfun] using hpush

private lemma iIndepFun_pair_cols_of_indepFun_matrices {M N K : ℕ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {H : Ω → Matrix (Fin N) (Fin K) ℂ} {E : Ω → Matrix (Fin M) (Fin K) ℂ}
    (hH_ae : ∀ k : Fin K, AEMeasurable (fun ω ↦ (H ω).col k) P)
    (hIndepH : iIndepFun (fun (k : Fin K) ω ↦ (H ω).col k) P)
    (hE_ae : ∀ k : Fin K, AEMeasurable (fun ω ↦ (E ω).col k) P)
    (hIndepE : iIndepFun (fun (k : Fin K) ω ↦ (E ω).col k) P)
    (hHE : IndepFun H E P) :
    iIndepFun (fun (k : Fin K) ω ↦ ((H ω).col k, (E ω).col k)) P := by
  let colsH : Ω → Fin K → Fin N → ℂ := fun ω k ↦ (H ω).col k
  let colsE : Ω → Fin K → Fin M → ℂ := fun ω k ↦ (E ω).col k
  have hcolsH_ae : AEMeasurable colsH P := aemeasurable_pi_iff.mpr hH_ae
  have hcolsE_ae : AEMeasurable colsE P := aemeasurable_pi_iff.mpr hE_ae
  have hHE_cols : IndepFun colsH colsE P :=
    hHE.comp measurable_matrix_cols measurable_matrix_cols
  have hpair_ae : ∀ k : Fin K, AEMeasurable (fun ω ↦ ((H ω).col k, (E ω).col k)) P :=
    fun k ↦ (hH_ae k).prodMk (hE_ae k)
  rw [iIndepFun_iff_map_fun_eq_pi_map hpair_ae]
  have hpiH : P.map colsH = Measure.pi fun k : Fin K ↦ P.map (fun ω ↦ (H ω).col k) :=
    (iIndepFun_iff_map_fun_eq_pi_map hH_ae).mp hIndepH
  have hpiE : P.map colsE = Measure.pi fun k : Fin K ↦ P.map (fun ω ↦ (E ω).col k) :=
    (iIndepFun_iff_map_fun_eq_pi_map hE_ae).mp hIndepE
  have hprod_cols : P.map (fun ω ↦ (colsH ω, colsE ω)) = (P.map colsH).prod (P.map colsE) :=
    (indepFun_iff_map_prod_eq_prod_map_map hcolsH_ae hcolsE_ae).mp hHE_cols
  have hprod_k : ∀ k : Fin K,
      P.map (fun ω ↦ ((H ω).col k, (E ω).col k)) =
        (P.map (fun ω ↦ (H ω).col k)).prod (P.map (fun ω ↦ (E ω).col k)) := fun k ↦
    (indepFun_iff_map_prod_eq_prod_map_map (hH_ae k) (hE_ae k)).mp
      (hHE_cols.comp (measurable_pi_apply k) (measurable_pi_apply k))
  let e := (MeasurableEquiv.arrowProdEquivProdArrow (Fin N → ℂ) (Fin M → ℂ) (Fin K)).symm
  have h_eq_comp : (fun ω (k : Fin K) ↦ ((H ω).col k, (E ω).col k)) =
      e ∘ (fun ω ↦ (colsH ω, colsE ω)) := rfl
  have h_mp := (measurePreserving_arrowProdEquivProdArrow (Fin N → ℂ) (Fin M → ℂ) (Fin K)
    (fun k ↦ P.map (fun ω ↦ (H ω).col k))
    (fun k ↦ P.map (fun ω ↦ (E ω).col k))).symm.map_eq
  rw [h_eq_comp, ← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
    (hcolsH_ae.prodMk hcolsE_ae), hprod_cols, hpiH, hpiE]
  change ((Measure.pi fun k ↦ P.map (fun ω ↦ (H ω).col k)).prod
      (Measure.pi fun k ↦ P.map (fun ω ↦ (E ω).col k))).map e = _
  rw [h_mp]
  simp_rw [hprod_k]

/-- **Gaussian signal-plus-noise measurement law**: if $H \in \mathbb{C}^{N \times K}$ has mutually
independent $\mathcal{CN}(0, I_N)$ columns, $E \in \mathbb{C}^{M \times K}$ has mutually
independent $\mathcal{CN}(0, \Sigma)$ columns ($\Sigma \in \mathbb{HPD}^M$) with $H$ and $E$
independent, $x \in \mathbb{R}_+^N$, and $Y = A \sqrt{\mathrm{diag}(x)} H + E$, then the columns of
$Y$ are mutually independent with marginal law $\mathcal{CN}(0, \mathcal{A}(x) + \Sigma)$. -/
theorem hasLaw_and_iIndepFun_measurement_cols
    {M N K : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (A : Matrix (Fin M) (Fin N) ℂ)
    {Sigma : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosDef)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ nonnegVecSet N)
    {H : Ω → Matrix (Fin N) (Fin K) ℂ}
    (hLawH : ∀ k : Fin K,
      ProbabilityTheory.HasLaw (fun ω ↦ (H ω).col k)
        (TauCeti.Probability.properComplexGaussianMeasure 0 1) P)
    (hIndepH : ProbabilityTheory.iIndepFun (fun (k : Fin K) ω ↦ (H ω).col k) P)
    {E : Ω → Matrix (Fin M) (Fin K) ℂ}
    (hLawE : ∀ k : Fin K,
      ProbabilityTheory.HasLaw (fun ω ↦ (E ω).col k)
        (TauCeti.Probability.properComplexGaussianMeasure 0 Sigma) P)
    (hIndepE : ProbabilityTheory.iIndepFun (fun (k : Fin K) ω ↦ (E ω).col k) P)
    (hHE : ProbabilityTheory.IndepFun H E P)
    {Y : Ω → Matrix (Fin M) (Fin K) ℂ}
    (hY : ∀ ω, Y ω = A * sqrtDiag x * H ω + E ω) :
    (∀ k : Fin K,
      ProbabilityTheory.HasLaw (fun ω ↦ (Y ω).col k)
        (TauCeti.Probability.properComplexGaussianMeasure 0
          (codebookOp A (realVecToComplex x) + Sigma)) P) ∧
    ProbabilityTheory.iIndepFun (fun (k : Fin K) ω ↦ (Y ω).col k) P := by
  set B : Matrix (Fin M) (Fin N) ℂ := A * sqrtDiag x
  have hcol_eq : ∀ (k : Fin K) (ω : Ω),
      (Y ω).col k = B *ᵥ (H ω).col k + (E ω).col k := by
    intro k ω; ext m; simp [hY ω, B, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  refine ⟨fun k ↦ ?_, ?_⟩
  · have hsig_raw := (hLawH k).affine_properComplexGaussianMeasure Matrix.PosSemidef.one B 0
    have hB_cov : B * (1 : Matrix (Fin N) (Fin N) ℂ) * Bᴴ = codebookOp A (realVecToComplex x) := by
      rw [Matrix.mul_one]; exact mul_sqrtDiag_mul_conjTranspose A hx
    simp only [Matrix.mulVec_zero, add_zero, hB_cov] at hsig_raw
    have hind_k : IndepFun (fun ω ↦ B *ᵥ (H ω).col k) (fun ω ↦ (E ω).col k) P :=
      hHE.comp ((measurable_mulVec_const B).comp (measurable_matrix_col k))
        (measurable_matrix_col k)
    have hsum := hasLaw_add_properComplexGaussianMeasure_zero hind_k hsig_raw (hLawE k)
      (posSemidef_codebookOp A hx) hSigma.posSemidef
    simpa only [funext (hcol_eq k)] using hsum
  · have hpair := iIndepFun_pair_cols_of_indepFun_matrices
      (fun k ↦ (hLawH k).aemeasurable) hIndepH
      (fun k ↦ (hLawE k).aemeasurable) hIndepE hHE
    have hcomp := hpair.comp
      (fun (_ : Fin K) (p : (Fin N → ℂ) × (Fin M → ℂ)) ↦ B *ᵥ p.1 + p.2)
      (fun _ ↦ ((measurable_mulVec_const B).comp measurable_fst).add measurable_snd)
    convert hcomp using 1
    funext k ω
    exact hcol_eq k ω

end Papers.arxiv_2510_07044

end

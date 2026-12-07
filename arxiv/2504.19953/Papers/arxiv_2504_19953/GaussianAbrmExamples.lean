module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinghui Chen, Edward Furman, X. Sheldon
   Lin, "Static marginal expected shortfall: Systemic risk measurement under dependence
   uncertainty", arXiv:2504.19953 (v2), https://arxiv.org/abs/2504.19953. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19953.Examples

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Normal Additive Background Risk Model Examples and Constrained Bound Refutations

Formalization of the two-risk standard normal Additive Background Risk Model ($\mathrm{ABRM}$)
analysis from Section 3.1 (`\label{two normal example}`) of Chen, Furman, and Lin,
*Static marginal expected shortfall: Systemic risk measurement under dependence uncertainty*
(`arXiv:2504.19953v2`), strictly under standard Lean axioms.

## Main declarations

* `twoNormalAbrm_abrmRisk_comonotone`, `twoNormalAbrm_factorContUpperBound_diag`:
  realization of the conditional comonotone normal $\mathrm{ABRM}$ coupling via `abrmRisk` on
  `N(0, 1) × N(0, 1)`, matching `twoNormalAbrmUpperCoeff`, and attainment of
  `factorContUpperBound = unconstrainedContUpperBound` on the diagonal `b₁ = b₂`.
* `twoNormalAbrm_abrmRisk_antimonotone`, `twoNormalAbrm_depUncertaintySpread_eq_abrm`:
  realization of the conditional antimonotone normal $\mathrm{ABRM}$ coupling (`b₁ + b₂ ≠ 0`) and
  wiring of the conditional spread formula.
* `example31_antimonotone_cancel_degenerate`: collapse of `aggRisk` to `0` (`cdf = 1 ≠ p`,
  `mesRisk = 0`) when `b₂ = -b₁` and `Z₂ = -Z₁`.
* `example31_factorContUpperBound_gt_paper`, `example31_factorContLowerBound_neg`:
  explicit $Y$-dependent $(Z_1, Z_2)$ couplings at `b₁ = 4 / 5, b₂ = -4 / 5, p = 3 / 4` showing
  `factorContUpperBound > twoNormalAbrmUpperCoeff * ES_p` and `factorContLowerBound < 0`.

## Source correspondence

* Section 3.1 (`\label{two normal example}` and Table 1) of
  `MES_under_dependence_uncertainty_v4.tex` (`arXiv:2504.19953v2`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_19953

/-! ### 1. Gaussian Product and Pushforward Helpers -/

private lemma prodGaussian_map_toLp :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun ω : ℝ × ℝ ↦ WithLp.toLp 2 ![ω.1, ω.2]) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let π : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1
  have hpi : π.map (fun x : Fin 2 → ℝ ↦ (x 0, x 1)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) :=
    (measurePreserving_piFinTwo (fun _ : Fin 2 ↦ gaussianReal 0 1)).map_eq
  have hm1 : Measurable (fun x : Fin 2 → ℝ ↦ (x 0, x 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hm2 : Measurable (fun ω : ℝ × ℝ ↦ WithLp.toLp 2 ![ω.1, ω.2]) :=
    (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop)
  have hcomp : (fun ω : ℝ × ℝ ↦ WithLp.toLp 2 ![ω.1, ω.2]) ∘ (fun x : Fin 2 → ℝ ↦ (x 0, x 1)) =
      WithLp.toLp 2 := by
    ext x i; fin_cases i <;> rfl
  rw [← hpi, Measure.map_map hm2 hm1, hcomp,
    TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
  rfl

private lemma prodGaussian_map_linear (L : Matrix (Fin 2) (Fin 2) ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun ω : ℝ × ℝ ↦ WithLp.toLp 2 ![L 0 0 * ω.1 + L 0 1 * ω.2, L 1 0 * ω.1 + L 1 1 * ω.2]) =
      multivariateGaussian (bivariateNormalMean 0 0) (L * L.transpose) := by
  let φ₀ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun ω ↦ WithLp.toLp 2 ![ω.1, ω.2]
  have hφ₀_m : Measurable φ₀ :=
    (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> fun_prop)
  let ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ L.toEuclideanLin v + 0
  have hψ_m : Measurable ψ := by fun_prop
  have hcomp : (fun ω : ℝ × ℝ ↦
      WithLp.toLp 2 ![L 0 0 * ω.1 + L 0 1 * ω.2, L 1 0 * ω.1 + L 1 1 * ω.2]) = ψ ∘ φ₀ := by
    ext ω i
    fin_cases i <;>
      simp [ψ, φ₀, Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hm : L.toEuclideanLin (0 : EuclideanSpace ℝ (Fin 2)) + 0 = bivariateNormalMean 0 0 := by
    ext i; fin_cases i <;> simp [bivariateNormalMean_apply]
  have hcov : L * (1 : Matrix (Fin 2) (Fin 2) ℝ) * L.transpose = L * L.transpose := by
    rw [Matrix.mul_one]
  rw [hcomp, ← Measure.map_map hψ_m hφ₀_m, prodGaussian_map_toLp,
    TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L 0, hm, hcov]

private lemma mesRisk_comp_measurable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) {φ : Ω → Ω'} (hφ : Measurable φ) {X S : Ω' → ℝ}
    (hX : Measurable X) (hS : Measurable S) (p : ℝ) :
    mesRisk P p (X ∘ φ) (S ∘ φ) = mesRisk (P.map φ) p X S := by
  have hvar : rvValueAtRisk (P.map φ) p S = rvValueAtRisk P p (S ∘ φ) := by
    rw [rvValueAtRisk_apply, rvValueAtRisk_apply, Measure.map_map hS hφ]
  have hB : MeasurableSet (S ⁻¹' Set.Ioi (rvValueAtRisk (P.map φ) p S)) :=
    measurableSet_Ioi.preimage hS
  rw [mesRisk_apply, mesRisk_apply, hvar, integral_cond_eq_inv_mul_setIntegral,
    integral_cond_eq_inv_mul_setIntegral, ← hvar, map_measureReal_apply hφ hB,
    setIntegral_map hB hX.aestronglyMeasurable hφ.aemeasurable]
  rfl

private lemma prodGaussian_map_flip_pred (q : ℝ → Prop) [DecidablePred q]
    (hq : MeasurableSet {y : ℝ | q y}) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun ω : ℝ × ℝ ↦ (ω.1, if q ω.1 then ω.2 else -ω.2)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let P0 := gaussianReal 0 1
  let φ : ℝ × ℝ → ℝ × ℝ := fun ω ↦ (ω.1, if q ω.1 then ω.2 else -ω.2)
  have hφ_m : Measurable φ := measurable_fst.prodMk
    (Measurable.ite (hq.preimage measurable_fst) measurable_snd measurable_snd.neg)
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hφ_m hs, Measure.prod_apply (hs.preimage hφ_m), Measure.prod_apply hs]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : q y
  · have heq : Prod.mk y ⁻¹' (φ ⁻¹' s) = Prod.mk y ⁻¹' s := by
      ext z; simp [φ, hy]
    rw [heq]
  · have heq : Prod.mk y ⁻¹' (φ ⁻¹' s) = (fun z : ℝ ↦ -z) ⁻¹' (Prod.mk y ⁻¹' s) := by
      ext z; simp [φ, hy]
    have hsym : P0.map (fun z : ℝ ↦ -z) = P0 := by
      simpa [P0] using gaussianReal_map_neg (μ := 0) (v := 1)
    rw [heq, ← Measure.map_apply measurable_neg (measurable_prodMk_left hs), hsym]

private lemma prodGaussian_real_prod (A B : Set ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).real (A ×ˢ B) =
      (gaussianReal 0 1).real A * (gaussianReal 0 1).real B := by
  simp only [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]

/-! ### 2. Conditional Comonotone and Antimonotone ABRM Realizations -/

/-- **Example 3.1 (conditional comonotone $\mathrm{ABRM}$ realization)**: for two standard normal
$\mathrm{ABRM}$ risks $X_i(y, z) = b_i y + \sqrt{1 - b_i^2} z$ (`|b₁|, |b₂| < 1`) with
independent $Y, Z \sim N(0, 1)$, the joint law of $(X_0, X_0 + X_1)$ matches the bivariate normal
law with correlation `twoNormalAbrmUpperCoeff b₁ b₂`, satisfies $F_S(\mathrm{VaR}_p(S)) = p$,
belongs to `factorContMesSet H 0 p`, and evaluates to
`twoNormalAbrmUpperCoeff b₁ b₂ * esRisk (gaussianReal 0 1) p id`. -/
theorem twoNormalAbrm_abrmRisk_comonotone {b₁ b₂ p : ℝ} (h₁ : |b₁| < 1) (h₂ : |b₂| < 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let P := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let b : Fin 2 → ℝ := ![b₁, b₂]
    let σ : Fin 2 → ℝ := ![√(1 - b₁ ^ 2), √(1 - b₂ ^ 2)]
    let Z : Fin 2 → ℝ → ℝ := fun _ z ↦ z
    let X : Fin 2 → ℝ × ℝ → ℝ := fun i ω ↦ abrmRisk b σ id Z i ω.1 ω.2
    let H : Fin 2 → Measure (ℝ × ℝ) := fun i ↦ P.map (fun ω ↦ (X i ω, ω.1))
    let σS := √(2 * (1 + b₁ * b₂ + √((1 - b₁ ^ 2) * (1 - b₂ ^ 2))))
    (∀ i, (H i).map (fun x : ℝ × ℝ ↦ WithLp.toLp 2 ![x.1, x.2]) =
      multivariateGaussian (bivariateNormalMean 0 0) (bivariateNormalCov 1 1 (b i))) ∧
    (∀ i, P.map (X i) = gaussianReal 0 1) ∧
    P.map (fun ω ↦ WithLp.toLp 2 ![X 0 ω, aggRisk X ω]) =
      multivariateGaussian (bivariateNormalMean 0 0)
        (bivariateNormalCov 1 σS (twoNormalAbrmUpperCoeff b₁ b₂)) ∧
    cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p ∧
    mesRisk P p (X 0) (aggRisk X) ∈ factorContMesSet H 0 p ∧
    mesRisk P p (X 0) (aggRisk X) =
      twoNormalAbrmUpperCoeff b₁ b₂ * esRisk (gaussianReal 0 1) p id := by
  intro P b σ Z X H σS
  have hb₁ : 0 < 1 - b₁ ^ 2 := by nlinarith [abs_lt.mp h₁]
  have hb₂ : 0 < 1 - b₂ ^ 2 := by nlinarith [abs_lt.mp h₂]
  set s₁ := √(1 - b₁ ^ 2)
  set s₂ := √(1 - b₂ ^ 2)
  have hs₁_sq : s₁ ^ 2 = 1 - b₁ ^ 2 := Real.sq_sqrt hb₁.le
  have hs₂_sq : s₂ ^ 2 = 1 - b₂ ^ 2 := Real.sq_sqrt hb₂.le
  have hX_m : ∀ i : Fin 2, Measurable (X i) := fun i ↦ by
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl <;>
      dsimp [X, abrmRisk_apply, Z] <;> fun_prop
  have hH_law : ∀ i : Fin 2,
      (H i).map (fun x : ℝ × ℝ ↦ WithLp.toLp 2 ![x.1, x.2]) =
        multivariateGaussian (bivariateNormalMean 0 0) (bivariateNormalCov 1 1 (b i)) := by
    intro i
    have hm1 : Measurable (fun ω : ℝ × ℝ ↦ (X i ω, ω.1)) := (hX_m i).prodMk measurable_fst
    have hm2 : Measurable (fun x : ℝ × ℝ ↦ WithLp.toLp 2 ![x.1, x.2]) :=
      (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun k ↦ by fin_cases k <;> fun_prop)
    rw [show H i = P.map (fun ω ↦ (X i ω, ω.1)) from rfl, Measure.map_map hm2 hm1]
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
    · let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![b₁, s₁], ![1, 0]]
      have heq : (fun x : ℝ × ℝ ↦ WithLp.toLp 2 ![x.1, x.2]) ∘ (fun ω ↦ (X 0 ω, ω.1)) =
          fun ω : ℝ × ℝ ↦
            WithLp.toLp 2 ![L 0 0 * ω.1 + L 0 1 * ω.2, L 1 0 * ω.1 + L 1 1 * ω.2] := by
        ext ω k; fin_cases k <;> simp [L, X, abrmRisk_apply, b, Z, σ, s₁]
      have hcov : L * L.transpose = bivariateNormalCov 1 1 (b 0) := by
        ext j k; fin_cases j <;> fin_cases k <;>
          simp [L, bivariateNormalCov_apply, Matrix.mul_apply, Fin.sum_univ_two, b]
        nlinarith [hs₁_sq]
      rw [heq, prodGaussian_map_linear L, hcov]
    · let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![b₂, s₂], ![1, 0]]
      have heq : (fun x : ℝ × ℝ ↦ WithLp.toLp 2 ![x.1, x.2]) ∘ (fun ω ↦ (X 1 ω, ω.1)) =
          fun ω : ℝ × ℝ ↦
            WithLp.toLp 2 ![L 0 0 * ω.1 + L 0 1 * ω.2, L 1 0 * ω.1 + L 1 1 * ω.2] := by
        ext ω k; fin_cases k <;> simp [L, X, abrmRisk_apply, b, Z, σ, s₂]
      have hcov : L * L.transpose = bivariateNormalCov 1 1 (b 1) := by
        ext j k; fin_cases j <;> fin_cases k <;>
          simp [L, bivariateNormalCov_apply, Matrix.mul_apply, Fin.sum_univ_two, b]
        nlinarith [hs₂_sq]
      rw [heq, prodGaussian_map_linear L, hcov]
  have hX_map : ∀ i : Fin 2, P.map (X i) = gaussianReal 0 1 := fun i ↦ by
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
    · simpa [X, abrmRisk_apply, Z, σ, b, s₁] using
        TauCeti.Probability.gaussianReal_map_linear_combination b₁ s₁ (by linarith [hs₁_sq])
    · simpa [X, abrmRisk_apply, Z, σ, b, s₂] using
        TauCeti.Probability.gaussianReal_map_linear_combination b₂ s₂ (by linarith [hs₂_sq])
  have hmul : s₁ * s₂ = √((1 - b₁ ^ 2) * (1 - b₂ ^ 2)) :=
    (Real.sqrt_mul hb₁.le (1 - b₂ ^ 2)).symm
  have hsum_sq : (b₁ + b₂) ^ 2 + (s₁ + s₂) ^ 2 =
      2 * (1 + b₁ * b₂ + √((1 - b₁ ^ 2) * (1 - b₂ ^ 2))) := by
    rw [add_sq b₁, add_sq s₁, hs₁_sq, hs₂_sq, ← hmul]; ring
  have hvar_pos : 0 < 2 * (1 + b₁ * b₂ + √((1 - b₁ ^ 2) * (1 - b₂ ^ 2))) := by
    have h2 : 0 < (s₁ + s₂) ^ 2 := by positivity
    linarith [sq_nonneg (b₁ + b₂)]
  have hσS_sq : σS ^ 2 = 2 * (1 + b₁ * b₂ + √((1 - b₁ ^ 2) * (1 - b₂ ^ 2))) :=
    Real.sq_sqrt hvar_pos.le
  have hσS_pos : 0 < σS := Real.sqrt_pos.mpr hvar_pos
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![b₁, s₁], ![b₁ + b₂, s₁ + s₂]]
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun ω ↦ WithLp.toLp 2 ![X 0 ω, aggRisk X ω]
  have hφ_eq : φ = fun ω : ℝ × ℝ ↦
      WithLp.toLp 2 ![L 0 0 * ω.1 + L 0 1 * ω.2, L 1 0 * ω.1 + L 1 1 * ω.2] := by
    ext ω k; fin_cases k
    · simp [φ, L, X, abrmRisk_apply, b, Z, σ, s₁]
    · simp only [φ, L, aggRisk_apply, Fin.sum_univ_two, X, abrmRisk_apply, Z, σ, s₁, s₂, b,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, id_eq]
      ring
  have hcov_pair : L * L.transpose = bivariateNormalCov 1 σS (twoNormalAbrmUpperCoeff b₁ b₂) := by
    have hcoeff : twoNormalAbrmUpperCoeff b₁ b₂ * σS =
        b₁ * (b₁ + b₂) + s₁ * (s₁ + s₂) := by
      change ((b₁ * (b₁ + b₂) + s₁ * (s₁ + s₂)) / σS) * σS = _
      rw [div_mul_cancel₀ _ hσS_pos.ne']
    have h11 : (b₁ + b₂) * (b₁ + b₂) + (s₁ + s₂) * (s₁ + s₂) = σS ^ 2 := by
      rw [hσS_sq, ← hsum_sq]; ring
    ext j k; fin_cases j <;> fin_cases k
    · simp [L, bivariateNormalCov_apply, Matrix.mul_apply, Fin.sum_univ_two]; linarith [hs₁_sq]
    · simp [L, bivariateNormalCov_apply, Matrix.mul_apply, Fin.sum_univ_two, hcoeff]
    · simp [L, bivariateNormalCov_apply, Matrix.mul_apply, Fin.sum_univ_two, hcoeff]; ring
    · simpa [L, bivariateNormalCov_apply, Matrix.mul_apply, Fin.sum_univ_two] using h11
  have hmap_pair : P.map φ =
      multivariateGaussian (bivariateNormalMean 0 0)
        (bivariateNormalCov 1 σS (twoNormalAbrmUpperCoeff b₁ b₂)) := by
    rw [hφ_eq, prodGaussian_map_linear L, hcov_pair]
  have hφ_m : Measurable φ :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun k ↦ by
      fin_cases k <;> [exact hX_m 0; exact measurable_aggRisk hX_m])
  have hS_law : P.map (aggRisk X) = gaussianReal 0 (NNReal.mk (σS ^ 2) (sq_nonneg σS)) := by
    have hS_eq : aggRisk X = (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ∘ φ := rfl
    rw [hS_eq, ← Measure.map_map (by fun_prop) hφ_m, hmap_pair]
    have hpsd := (twoNormalAbrm_comonotone_mesRisk h₁ h₂ hp).1
    have hme := (measurePreserving_eval_multivariateGaussian
      (μ := bivariateNormalMean 0 0) hpsd (i := (1 : Fin 2))).map_eq
    have hvar_eq : (bivariateNormalCov 1 σS (twoNormalAbrmUpperCoeff b₁ b₂) 1 1).toNNReal =
        NNReal.mk (σS ^ 2) (sq_nonneg σS) := by
      ext; simp [bivariateNormalCov_apply, Real.coe_toNNReal _ (sq_nonneg σS)]
    change (multivariateGaussian (bivariateNormalMean 0 0)
        (bivariateNormalCov 1 σS (twoNormalAbrmUpperCoeff b₁ b₂))).map
        (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) =
      gaussianReal 0 (NNReal.mk (σS ^ 2) (sq_nonneg σS))
    rw [hme, hvar_eq, bivariateNormalMean_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hσS_ne : NNReal.mk (σS ^ 2) (sq_nonneg σS) ≠ 0 := by
    intro h0; exact hσS_pos.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h0))
  have hnull_S : NullSingletonClass (P.map (aggRisk X)) :=
    hS_law ▸ nullSingletonClass_gaussianReal (μ := 0) hσS_ne
  have hcdf : cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p := by
    rw [varRisk_def]
    exact cdf_rvValueAtRisk_eq_of_continuous_cdf (continuous_cdf_of_nullSingletonClass _) hp
  have hmem : mesRisk P p (X 0) (aggRisk X) ∈ factorContMesSet H 0 p :=
    mem_factorContMesSet_iff.mpr
      ⟨ℝ × ℝ, inferInstance, P, inferInstance, X, Prod.fst, hX_m, measurable_fst, fun _ ↦ rfl,
        by simpa [varRisk_def] using hcdf, by rw [mesRisk_def]⟩
  have hmes_eq : mesRisk P p (X 0) (aggRisk X) =
      twoNormalAbrmUpperCoeff b₁ b₂ * esRisk (gaussianReal 0 1) p id := by
    have hcompX : X 0 = (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ∘ φ := rfl
    have hcompS : aggRisk X = (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ∘ φ := rfl
    rw [hcompX, hcompS, mesRisk_comp_measurable P hφ_m (by fun_prop) (by fun_prop) p, hmap_pair,
      (twoNormalAbrm_comonotone_mesRisk h₁ h₂ hp).2]
    have hes_eq : esRisk (gaussianReal 0 1) p id =
        gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) / (1 - p) := by
      rw [esRisk_def, rvExpectedShortfall_def]; dsimp only
      rw [Measure.map_id, rvExpectedShortfall_gaussianReal 0 1 hp]; simp
    rw [hes_eq]
  exact ⟨hH_law, hX_map, hmap_pair, hcdf, hmem, hmes_eq⟩

private lemma unconstrainedContUpperBound_gaussianReal_std_eq {p : ℝ}
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    unconstrainedContUpperBound (fun _ : Fin 2 ↦ gaussianReal 0 1) 0 p =
      esRisk (gaussianReal 0 1) p id := by
  have _ : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  rw [unconstrainedContUpperBound_eq_esRisk_of_continuous_cdf (fun _ ↦ gaussianReal 0 1) 0 hp
    ((memLp_id_gaussianReal 1).integrable le_rfl)
    (fun _ ↦ continuous_cdf_of_nullSingletonClass (gaussianReal 0 1)),
    esRisk_apply, Measure.map_id]

/-- **Example 3.1 diagonal upper bound (`b₁ = b₂`)**: when `b₁ = b₂ = b ∈ (-1, 1)`, the
factor-constrained upper bound `factorContUpperBound H 0 p` coincides with the unconstrained upper
bound `unconstrainedContUpperBound` and equals `esRisk (gaussianReal 0 1) p id`. -/
theorem twoNormalAbrm_factorContUpperBound_diag {b p : ℝ} (hb : |b| < 1)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let P := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let bv : Fin 2 → ℝ := ![b, b]
    let σ : Fin 2 → ℝ := ![√(1 - b ^ 2), √(1 - b ^ 2)]
    let X : Fin 2 → ℝ × ℝ → ℝ := fun i ω ↦ abrmRisk bv σ id (fun _ z ↦ z) i ω.1 ω.2
    let H : Fin 2 → Measure (ℝ × ℝ) := fun i ↦ P.map (fun ω ↦ (X i ω, ω.1))
    factorContUpperBound H 0 p =
      unconstrainedContUpperBound (fun _ : Fin 2 ↦ gaussianReal 0 1) 0 p ∧
    factorContUpperBound H 0 p = esRisk (gaussianReal 0 1) p id ∧
    factorContUpperBound H 0 p = mesRisk P p (X 0) (aggRisk X) := by
  intro P bv σ X H
  obtain ⟨_, hX_map, _, _, hmem, hmes⟩ := twoNormalAbrm_abrmRisk_comonotone hb hb hp
  have hdiag : twoNormalAbrmUpperCoeff b b = 1 := twoNormalAbrmUpperCoeff_diag hb
  have hmes_es : mesRisk P p (X 0) (aggRisk X) = esRisk (gaussianReal 0 1) p id := by
    simpa [hdiag, X, bv, σ] using hmes
  have hX_m : ∀ i : Fin 2, Measurable (X i) := fun i ↦ by
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl <;>
      dsimp [X, abrmRisk_apply] <;> fun_prop
  have hH_fst : (fun i : Fin 2 ↦ (H i).fst) = fun _ ↦ gaussianReal 0 1 := funext fun i ↦ by
    rw [show H i = P.map (fun ω ↦ (X i ω, ω.1)) from rfl, fst_map_prodMk P (hX_m i) measurable_fst]
    exact hX_map i
  have hInt0 : Integrable id (H 0).fst := by
    rw [congrFun hH_fst 0]; exact (memLp_id_gaussianReal 1).integrable le_rfl
  have hle_up : factorContUpperBound H 0 p ≤
      unconstrainedContUpperBound (fun _ : Fin 2 ↦ gaussianReal 0 1) 0 p := by
    have h := factorContUpperBound_le_unconstrainedContUpperBound H 0 hp hInt0 ⟨_, hmem⟩
    rwa [hH_fst] at h
  have hunc_es : unconstrainedContUpperBound (fun _ : Fin 2 ↦ gaussianReal 0 1) 0 p =
      esRisk (gaussianReal 0 1) p id :=
    unconstrainedContUpperBound_gaussianReal_std_eq hp
  have hle_sup : esRisk (gaussianReal 0 1) p id ≤ factorContUpperBound H 0 p := by
    rw [← hmes_es]
    exact le_csSup (factorContMesSet_bddAbove H 0 hp hInt0) hmem
  have hf_eq : factorContUpperBound H 0 p = esRisk (gaussianReal 0 1) p id :=
    le_antisymm (hle_up.trans_eq hunc_es) hle_sup
  exact ⟨hf_eq.trans hunc_es.symm, hf_eq, hf_eq.trans hmes_es.symm⟩

/-- **Example 3.1 (conditional antimonotone $\mathrm{ABRM}$ realization, `b₁ + b₂ ≠ 0`)**:
with `Z₀(z) = z` and `Z₁(z) = -z` on `P = N(0, 1) × N(0, 1)`, `(X_i, Y)` still has factor law
`H i`, `(X₀, X₀ + X₁)` matches the bivariate normal law with correlation
`twoNormalAbrmLowerCoeff b₁ b₂`, `mesRisk P p (X 0) (aggRisk X) ∈ factorContMesSet H 0 p`,
and `mesRisk P p (X 0) (aggRisk X) =
twoNormalAbrmLowerCoeff b₁ b₂ * esRisk (gaussianReal 0 1) p id`. -/
theorem twoNormalAbrm_abrmRisk_antimonotone {b₁ b₂ p : ℝ} (h₁ : |b₁| < 1) (h₂ : |b₂| < 1)
    (hsum : b₁ + b₂ ≠ 0) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let P := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let b : Fin 2 → ℝ := ![b₁, b₂]
    let σ : Fin 2 → ℝ := ![√(1 - b₁ ^ 2), √(1 - b₂ ^ 2)]
    let Z_com : Fin 2 → ℝ → ℝ := fun _ z ↦ z
    let Z_anti : Fin 2 → ℝ → ℝ := ![id, fun z ↦ -z]
    let X : Fin 2 → ℝ × ℝ → ℝ := fun i ω ↦ abrmRisk b σ id Z_anti i ω.1 ω.2
    let H : Fin 2 → Measure (ℝ × ℝ) :=
      fun i ↦ P.map (fun ω ↦ (abrmRisk b σ id Z_com i ω.1 ω.2, ω.1))
    let σS := √(2 * (1 + b₁ * b₂ - √((1 - b₁ ^ 2) * (1 - b₂ ^ 2))))
    (∀ i, P.map (fun ω ↦ (X i ω, ω.1)) = H i) ∧
    P.map (fun ω ↦ WithLp.toLp 2 ![X 0 ω, aggRisk X ω]) =
      multivariateGaussian (bivariateNormalMean 0 0)
        (bivariateNormalCov 1 σS (twoNormalAbrmLowerCoeff b₁ b₂)) ∧
    cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p ∧
    mesRisk P p (X 0) (aggRisk X) ∈ factorContMesSet H 0 p ∧
    mesRisk P p (X 0) (aggRisk X) =
      twoNormalAbrmLowerCoeff b₁ b₂ * esRisk (gaussianReal 0 1) p id := by
  intro P b σ Z_com Z_anti X H σS
  have hb₁ : 0 < 1 - b₁ ^ 2 := by nlinarith [abs_lt.mp h₁]
  have hb₂ : 0 < 1 - b₂ ^ 2 := by nlinarith [abs_lt.mp h₂]
  set s₁ := √(1 - b₁ ^ 2)
  set s₂ := √(1 - b₂ ^ 2)
  have hs₁_sq : s₁ ^ 2 = 1 - b₁ ^ 2 := Real.sq_sqrt hb₁.le
  have hs₂_sq : s₂ ^ 2 = 1 - b₂ ^ 2 := Real.sq_sqrt hb₂.le
  have hX_m : ∀ i : Fin 2, Measurable (X i) := fun i ↦ by
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl <;>
      dsimp [X, abrmRisk_apply, Z_anti] <;> fun_prop
  have hflip : P.map (fun ω : ℝ × ℝ ↦ (ω.1, -ω.2)) = P := by
    simpa only [↓reduceIte] using
      prodGaussian_map_flip_pred (fun _ ↦ False) MeasurableSet.empty
  have hH_eq : ∀ i : Fin 2, P.map (fun ω ↦ (X i ω, ω.1)) = H i := fun i ↦ by
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
    · rfl
    · have hm : Measurable (fun ω : ℝ × ℝ ↦ (abrmRisk b σ id Z_com 1 ω.1 ω.2, ω.1)) := by
        dsimp [abrmRisk_apply, Z_com]; fun_prop
      let ψ : ℝ × ℝ → ℝ × ℝ := fun ω ↦ (ω.1, -ω.2)
      have hψ_m : Measurable ψ := measurable_fst.prodMk measurable_snd.neg
      have heq : (fun ω : ℝ × ℝ ↦ (X 1 ω, ω.1)) =
          (fun ω : ℝ × ℝ ↦ (abrmRisk b σ id Z_com 1 ω.1 ω.2, ω.1)) ∘ ψ := by
        ext ω <;> simp [X, abrmRisk_apply, Z_anti, Z_com, ψ]
      rw [heq, ← Measure.map_map hm hψ_m, hflip]
  have hmul : s₁ * s₂ = √((1 - b₁ ^ 2) * (1 - b₂ ^ 2)) :=
    (Real.sqrt_mul hb₁.le (1 - b₂ ^ 2)).symm
  have hsum_sq : (b₁ + b₂) ^ 2 + (s₁ - s₂) ^ 2 =
      2 * (1 + b₁ * b₂ - √((1 - b₁ ^ 2) * (1 - b₂ ^ 2))) := by
    rw [add_sq b₁, sub_sq s₁, hs₁_sq, hs₂_sq, ← hmul]; ring
  have hvar_pos : 0 < 2 * (1 + b₁ * b₂ - √((1 - b₁ ^ 2) * (1 - b₂ ^ 2))) := by
    have h1 : 0 < (b₁ + b₂) ^ 2 := sq_pos_of_ne_zero hsum
    linarith [sq_nonneg (s₁ - s₂)]
  have hσS_sq : σS ^ 2 = 2 * (1 + b₁ * b₂ - √((1 - b₁ ^ 2) * (1 - b₂ ^ 2))) :=
    Real.sq_sqrt hvar_pos.le
  have hσS_pos : 0 < σS := Real.sqrt_pos.mpr hvar_pos
  let L : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![b₁, s₁], ![b₁ + b₂, s₁ - s₂]]
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) := fun ω ↦ WithLp.toLp 2 ![X 0 ω, aggRisk X ω]
  have hφ_eq : φ = fun ω : ℝ × ℝ ↦
      WithLp.toLp 2 ![L 0 0 * ω.1 + L 0 1 * ω.2, L 1 0 * ω.1 + L 1 1 * ω.2] := by
    ext ω k; fin_cases k
    · simp [φ, L, X, abrmRisk_apply, b, Z_anti, σ, s₁]
    · simp only [φ, L, aggRisk_apply, Fin.sum_univ_two, X, abrmRisk_apply, Z_anti, σ, s₁, s₂, b,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, id_eq]
      ring
  have hcov_pair : L * L.transpose = bivariateNormalCov 1 σS (twoNormalAbrmLowerCoeff b₁ b₂) := by
    have hcoeff : twoNormalAbrmLowerCoeff b₁ b₂ * σS =
        b₁ * (b₁ + b₂) + s₁ * (s₁ - s₂) := by
      change ((b₁ * (b₁ + b₂) + s₁ * (s₁ - s₂)) / σS) * σS = _
      rw [div_mul_cancel₀ _ hσS_pos.ne']
    have h11 : (b₁ + b₂) * (b₁ + b₂) + (s₁ - s₂) * (s₁ - s₂) = σS ^ 2 := by
      rw [hσS_sq, ← hsum_sq]; ring
    ext j k; fin_cases j <;> fin_cases k
    · simp [L, bivariateNormalCov_apply, Matrix.mul_apply, Fin.sum_univ_two]; linarith [hs₁_sq]
    · simp [L, bivariateNormalCov_apply, Matrix.mul_apply, Fin.sum_univ_two, hcoeff]
    · simp [L, bivariateNormalCov_apply, Matrix.mul_apply, Fin.sum_univ_two, hcoeff]; ring
    · simpa [L, bivariateNormalCov_apply, Matrix.mul_apply, Fin.sum_univ_two] using h11
  have hmap_pair : P.map φ =
      multivariateGaussian (bivariateNormalMean 0 0)
        (bivariateNormalCov 1 σS (twoNormalAbrmLowerCoeff b₁ b₂)) := by
    rw [hφ_eq, prodGaussian_map_linear L, hcov_pair]
  have hφ_m : Measurable φ :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun k ↦ by
      fin_cases k <;> [exact hX_m 0; exact measurable_aggRisk hX_m])
  have hS_law : P.map (aggRisk X) = gaussianReal 0 (NNReal.mk (σS ^ 2) (sq_nonneg σS)) := by
    have hS_eq : aggRisk X = (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ∘ φ := rfl
    rw [hS_eq, ← Measure.map_map (by fun_prop) hφ_m, hmap_pair]
    have hpsd := (twoNormalAbrm_antimonotone_mesRisk h₁ h₂ hsum hp).1
    have hme := (measurePreserving_eval_multivariateGaussian
      (μ := bivariateNormalMean 0 0) hpsd (i := (1 : Fin 2))).map_eq
    have hvar_eq : (bivariateNormalCov 1 σS (twoNormalAbrmLowerCoeff b₁ b₂) 1 1).toNNReal =
        NNReal.mk (σS ^ 2) (sq_nonneg σS) := by
      ext; simp [bivariateNormalCov_apply, Real.coe_toNNReal _ (sq_nonneg σS)]
    change (multivariateGaussian (bivariateNormalMean 0 0)
        (bivariateNormalCov 1 σS (twoNormalAbrmLowerCoeff b₁ b₂))).map
        (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) =
      gaussianReal 0 (NNReal.mk (σS ^ 2) (sq_nonneg σS))
    rw [hme, hvar_eq, bivariateNormalMean_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hσS_ne : NNReal.mk (σS ^ 2) (sq_nonneg σS) ≠ 0 := by
    intro h0; exact hσS_pos.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal h0))
  have hnull_S : NullSingletonClass (P.map (aggRisk X)) :=
    hS_law ▸ nullSingletonClass_gaussianReal (μ := 0) hσS_ne
  have hcdf : cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = p := by
    rw [varRisk_def]
    exact cdf_rvValueAtRisk_eq_of_continuous_cdf (continuous_cdf_of_nullSingletonClass _) hp
  have hmem : mesRisk P p (X 0) (aggRisk X) ∈ factorContMesSet H 0 p :=
    mem_factorContMesSet_iff.mpr
      ⟨ℝ × ℝ, inferInstance, P, inferInstance, X, Prod.fst, hX_m, measurable_fst, hH_eq,
        by simpa [varRisk_def] using hcdf, by rw [mesRisk_def]⟩
  have hmes_eq : mesRisk P p (X 0) (aggRisk X) =
      twoNormalAbrmLowerCoeff b₁ b₂ * esRisk (gaussianReal 0 1) p id := by
    have hcompX : X 0 = (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ∘ φ := rfl
    have hcompS : aggRisk X = (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) ∘ φ := rfl
    rw [hcompX, hcompS, mesRisk_comp_measurable P hφ_m (by fun_prop) (by fun_prop) p, hmap_pair,
      (twoNormalAbrm_antimonotone_mesRisk h₁ h₂ hsum hp).2]
    have hes_eq : esRisk (gaussianReal 0 1) p id =
        gaussianPDFReal 0 1 ((gaussianReal 0 1).quantile p) / (1 - p) := by
      rw [esRisk_def, rvExpectedShortfall_def]; dsimp only
      rw [Measure.map_id, rvExpectedShortfall_gaussianReal 0 1 hp]; simp
    rw [hes_eq]
  exact ⟨hH_eq, hmap_pair, hcdf, hmem, hmes_eq⟩

/-- **Example 3.1 spread wiring (`b₁ + b₂ ≠ 0`)**: wiring the realized conditional comonotone
and antimonotone `abrmRisk` evaluations (`twoNormalAbrm_abrmRisk_comonotone`,
`twoNormalAbrm_abrmRisk_antimonotone`) against `[0, unconstrainedContUpperBound]` reproduces the
paper's `p`-invariant spread formula
`1 - twoNormalAbrmUpperCoeff b₁ b₂ + twoNormalAbrmLowerCoeff b₁ b₂`,
simplifying to `b₁` when `0 < b₁ = b₂ < 1`. -/
theorem twoNormalAbrm_depUncertaintySpread_eq_abrm {b₁ b₂ p : ℝ} (h₁ : |b₁| < 1)
    (h₂ : |b₂| < 1) (hsum : b₁ + b₂ ≠ 0) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let P := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let b : Fin 2 → ℝ := ![b₁, b₂]
    let σ : Fin 2 → ℝ := ![√(1 - b₁ ^ 2), √(1 - b₂ ^ 2)]
    let X_com : Fin 2 → ℝ × ℝ → ℝ := fun i ω ↦ abrmRisk b σ id (fun _ z ↦ z) i ω.1 ω.2
    let X_anti : Fin 2 → ℝ × ℝ → ℝ :=
      fun i ω ↦ abrmRisk b σ id ![id, fun z ↦ -z] i ω.1 ω.2
    let M_unc := unconstrainedContUpperBound (fun _ : Fin 2 ↦ gaussianReal 0 1) 0 p
    depUncertaintySpread 0 M_unc
        (mesRisk P p (X_anti 0) (aggRisk X_anti))
        (mesRisk P p (X_com 0) (aggRisk X_com)) =
      1 - twoNormalAbrmUpperCoeff b₁ b₂ + twoNormalAbrmLowerCoeff b₁ b₂ ∧
    (0 < b₁ → b₁ = b₂ →
      depUncertaintySpread 0 M_unc
          (mesRisk P p (X_anti 0) (aggRisk X_anti))
          (mesRisk P p (X_com 0) (aggRisk X_com)) = b₁) := by
  intro P b σ X_com X_anti M_unc
  obtain ⟨_, _, _, _, _, hcom⟩ := twoNormalAbrm_abrmRisk_comonotone h₁ h₂ hp
  obtain ⟨_, _, _, _, hanti⟩ := twoNormalAbrm_abrmRisk_antimonotone h₁ h₂ hsum hp
  have hM : M_unc = esRisk (gaussianReal 0 1) p id :=
    unconstrainedContUpperBound_gaussianReal_std_eq hp
  have hspread : depUncertaintySpread 0 M_unc
      (mesRisk P p (X_anti 0) (aggRisk X_anti))
      (mesRisk P p (X_com 0) (aggRisk X_com)) =
      1 - twoNormalAbrmUpperCoeff b₁ b₂ + twoNormalAbrmLowerCoeff b₁ b₂ := by
    rw [hM, hcom, hanti]
    exact twoNormalAbrm_depUncertaintySpread_eq (twoNormalAbrmLowerCoeff b₁ b₂)
      (twoNormalAbrmUpperCoeff b₁ b₂) hp
  refine ⟨hspread, fun hb0 hbb ↦ ?_⟩
  subst hbb
  rw [hspread, twoNormalAbrmUpperCoeff_diag h₁, twoNormalAbrmLowerCoeff_diag hb0 (abs_lt.mp h₁).2]
  ring

/-! ### 3. Degeneracy at `b₂ = -b₁` and Counterexamples to `M_j^f` and `m_j^f` -/

/-- **Example 3.1 degeneracy at `b₂ = -b₁` (Table 1 Panels C & D)**: under conditional
antimonotonicity `Z₀ = Z, Z₁ = -Z` when `b₂ = -b₁`, the aggregate risk collapses identically to
`aggRisk X = 0`, so `cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = 1 ≠ p` and
`mesRisk P p (X 0) (aggRisk X) = 0`. -/
theorem example31_antimonotone_cancel_degenerate {b p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    let P := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let bv : Fin 2 → ℝ := ![b, -b]
    let σ : Fin 2 → ℝ := ![√(1 - b ^ 2), √(1 - (-b) ^ 2)]
    let X : Fin 2 → ℝ × ℝ → ℝ :=
      fun i ω ↦ abrmRisk bv σ id ![id, fun z ↦ -z] i ω.1 ω.2
    aggRisk X = (fun _ ↦ 0) ∧
    cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = 1 ∧
    cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) ≠ p ∧
    mesRisk P p (X 0) (aggRisk X) = 0 := by
  intro P bv σ X
  have hS : aggRisk X = fun _ ↦ 0 := by
    ext ω
    simp [aggRisk_apply, Fin.sum_univ_two, X, abrmRisk_apply, bv, σ]
    ring
  have hmap : P.map (aggRisk X) = Measure.dirac 0 := by
    rw [hS, Measure.map_const, measure_univ, one_smul]
  have hvar : varRisk P p (aggRisk X) = 0 := by
    rw [varRisk_apply, hmap, Measure.quantile_dirac 0 hp.1 hp.2.le]
  have hcdf : cdf (P.map (aggRisk X)) (varRisk P p (aggRisk X)) = 1 := by
    rw [hvar, hmap, cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]
    simp
  have hmes : mesRisk P p (X 0) (aggRisk X) = 0 := by
    rw [mesRisk_apply, ← varRisk_def, hvar]
    have hemp : aggRisk X ⁻¹' Set.Ioi (0 : ℝ) = ∅ := by
      ext ω; simp [hS]
    rw [hemp, cond_empty, integral_zero_measure]
  exact ⟨hS, hcdf, by linarith [hp.2], hmes⟩

private lemma integral_Ioi_zero_gaussianReal_std :
    ∫ x in Set.Ioi (0 : ℝ), x ∂(gaussianReal 0 1) = gaussianPDFReal 0 1 0 := by
  have hq : (gaussianReal 0 1).quantile (1 / 2) = 0 := by
    rw [TauCeti.Probability.quantile_gaussianReal_zero_one ⟨by norm_num, by norm_num⟩]
    simp [Real.erfInv_zero]
  have hcdf0 : cdf (gaussianReal 0 1) 0 = 1 / 2 :=
    TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hprob_Ioi : (gaussianReal 0 1).real (Set.Ioi 0) = 1 / 2 := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf0]; norm_num
  have hp12 : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hint : Integrable id (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
  have hvar : rvValueAtRisk (gaussianReal 0 1) (1 / 2) id = 0 := by
    rw [rvValueAtRisk_apply, valueAtRisk_apply, Measure.map_id, hq]
  have hmes1 : marginalExpectedShortfall (gaussianReal 0 1) (1 / 2) id id =
      2 * ∫ x in Set.Ioi (0 : ℝ), x ∂(gaussianReal 0 1) := by
    rw [marginalExpectedShortfall_apply, hvar, integral_cond_eq_inv_mul_setIntegral,
      Set.preimage_id, hprob_Ioi]
    norm_num
  have hcdf_id : cdf ((gaussianReal 0 1).map id) (rvValueAtRisk (gaussianReal 0 1) (1 / 2) id) =
      1 / 2 := by
    rw [Measure.map_id, hvar, hcdf0]
  have hmes2 : marginalExpectedShortfall (gaussianReal 0 1) (1 / 2) id id =
      2 * gaussianPDFReal 0 1 0 := by
    rw [marginalExpectedShortfall_self_eq_rvExpectedShortfall hint hp12 hcdf_id,
      rvExpectedShortfall_def]; dsimp only
    rw [Measure.map_id, rvExpectedShortfall_gaussianReal 0 1 hp12, hq]
    norm_num; ring
  linarith

private lemma integral_Iio_zero_gaussianReal_std :
    ∫ x in Set.Iio (0 : ℝ), x ∂(gaussianReal 0 1) = -gaussianPDFReal 0 1 0 := by
  have hsym : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
    ext x; simp
  have h := setIntegral_map (μ := gaussianReal 0 1) (f := id) (g := fun x : ℝ ↦ -x)
    (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi aestronglyMeasurable_id measurable_neg.aemeasurable
  rw [hsym, hpre] at h
  change (∫ x in Set.Ioi (0 : ℝ), x ∂(gaussianReal 0 1)) =
      ∫ x in Set.Iio (0 : ℝ), -x ∂(gaussianReal 0 1) at h
  rw [integral_Ioi_zero_gaussianReal_std, integral_neg] at h
  linarith

private lemma setIntegral_prod_linear_gaussianReal (A B : Set ℝ) (a b : ℝ) :
    ∫ ω : ℝ × ℝ in A ×ˢ B, (a * ω.1 + b * ω.2) ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) =
      a * (∫ y in A, y ∂(gaussianReal 0 1)) * (gaussianReal 0 1).real B +
      b * (gaussianReal 0 1).real A * (∫ z in B, z ∂(gaussianReal 0 1)) := by
  let P0 := gaussianReal 0 1
  have hPA_fin : IsFiniteMeasure (P0.restrict A) := inferInstance
  have hPB_fin : IsFiniteMeasure (P0.restrict B) := inferInstance
  have hint0 : Integrable (fun x : ℝ ↦ x) P0 := (memLp_id_gaussianReal 1).integrable le_rfl
  have hint1 : Integrable (fun ω : ℝ × ℝ ↦ a * ω.1) ((P0.restrict A).prod (P0.restrict B)) :=
    (hint0.restrict.comp_fst (ν := P0.restrict B)).const_mul a
  have hint2 : Integrable (fun ω : ℝ × ℝ ↦ b * ω.2) ((P0.restrict A).prod (P0.restrict B)) :=
    (hint0.restrict.comp_snd (μ := P0.restrict A)).const_mul b
  rw [← Measure.prod_restrict, integral_add hint1 hint2,
    integral_prod (fun ω : ℝ × ℝ ↦ a * ω.1) hint1,
    integral_prod (fun ω : ℝ × ℝ ↦ b * ω.2) hint2]
  simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul]
  rw [integral_const_mul (μ := P0.restrict A) (P0.real B) (fun y ↦ a * y),
    integral_const_mul (μ := P0.restrict A) a (fun y ↦ y),
    integral_const_mul (μ := P0.restrict B) b (fun z ↦ z)]
  dsimp only [P0]
  ring

/-- **Erratum refuting the paper's `M_j^f(p)` formula in Example 3.1**: at `b₁ = 4 / 5`,
`b₂ = -4 / 5`, and `p = 3 / 4`, choosing `Z₁(y, z) = z` and `Z₂(y, z) = if 0 < y then z else -z`
preserves both factor laws `(X_i, Y) ~ H i`, yields `S(y, z) = if 0 < y then (6 / 5) * z else 0`
with `VaR_{3/4}(S) = 0`, `cdf_S(0) = 3 / 4`, and
`mesRisk P (3/4) X₀ S = (14 / 5) * φ(0) > (12 / 5) * φ(Φ⁻¹(3 / 4)) = M_0^{paper}(3 / 4)`,
proving `twoNormalAbrmUpperCoeff (4 / 5) (-4 / 5) * esRisk (gaussianReal 0 1) (3 / 4) id <
factorContUpperBound H 0 (3 / 4)`. -/
theorem example31_factorContUpperBound_gt_paper :
    let P := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let bv : Fin 2 → ℝ := ![4 / 5, -4 / 5]
    let σ : Fin 2 → ℝ := ![√(1 - (4 / 5 : ℝ) ^ 2), √(1 - (-4 / 5 : ℝ) ^ 2)]
    let Z_com : Fin 2 → ℝ → ℝ := fun _ z ↦ z
    let H : Fin 2 → Measure (ℝ × ℝ) :=
      fun i ↦ P.map (fun ω ↦ (abrmRisk bv σ id Z_com i ω.1 ω.2, ω.1))
    let X : Fin 2 → ℝ × ℝ → ℝ :=
      ![fun ω ↦ (4 / 5) * ω.1 + (3 / 5) * ω.2,
        fun ω ↦ (-4 / 5) * ω.1 + (3 / 5) * (if 0 < ω.1 then ω.2 else -ω.2)]
    (∀ i, P.map (fun ω ↦ (X i ω, ω.1)) = H i) ∧
    cdf (P.map (aggRisk X)) (varRisk P (3 / 4) (aggRisk X)) = 3 / 4 ∧
    mesRisk P (3 / 4) (X 0) (aggRisk X) = (14 / 5) * gaussianPDFReal 0 1 0 ∧
    mesRisk P (3 / 4) (X 0) (aggRisk X) ∈ factorContMesSet H 0 (3 / 4) ∧
    twoNormalAbrmUpperCoeff (4 / 5) (-4 / 5) * esRisk (gaussianReal 0 1) (3 / 4) id <
      factorContUpperBound H 0 (3 / 4) := by
  intro P bv σ Z_com H X
  have hs0 : √(1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
    rw [show 1 - (4 / 5 : ℝ) ^ 2 = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs1 : √(1 - (-4 / 5 : ℝ) ^ 2) = 3 / 5 := by
    rw [show 1 - (-4 / 5 : ℝ) ^ 2 = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hX_m : ∀ i : Fin 2, Measurable (X i) := fun i ↦ by
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
    · dsimp [X]; fun_prop
    · dsimp [X]
      exact (measurable_const.mul measurable_fst).add (measurable_const.mul (Measurable.ite
        (measurableSet_Ioi.preimage measurable_fst) measurable_snd measurable_snd.neg))
  have hflip := prodGaussian_map_flip_pred (fun y : ℝ ↦ 0 < y) measurableSet_Ioi
  have hH_eq : ∀ i : Fin 2, P.map (fun ω ↦ (X i ω, ω.1)) = H i := fun i ↦ by
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
    · congr 1; ext ω <;> simp [X, abrmRisk_apply, bv, σ, Z_com, hs0]
    · have hm : Measurable (fun ω : ℝ × ℝ ↦ (abrmRisk bv σ id Z_com 1 ω.1 ω.2, ω.1)) := by
        dsimp [abrmRisk_apply, Z_com]; fun_prop
      let ψ : ℝ × ℝ → ℝ × ℝ := fun ω ↦ (ω.1, if 0 < ω.1 then ω.2 else -ω.2)
      have hψ_m : Measurable ψ := measurable_fst.prodMk (Measurable.ite
        (measurableSet_Ioi.preimage measurable_fst) measurable_snd measurable_snd.neg)
      have heq : (fun ω : ℝ × ℝ ↦ (X 1 ω, ω.1)) =
          (fun ω : ℝ × ℝ ↦ (abrmRisk bv σ id Z_com 1 ω.1 ω.2, ω.1)) ∘ ψ := by
        ext ω <;> simp [X, abrmRisk_apply, bv, σ, Z_com, hs1, ψ]
      rw [heq, ← Measure.map_map hm hψ_m, hflip]
  have hS_eq : ∀ ω : ℝ × ℝ, aggRisk X ω = if 0 < ω.1 then (6 / 5 : ℝ) * ω.2 else 0 := fun ω ↦ by
    simp only [aggRisk_apply, Fin.sum_univ_two, X, Matrix.cons_val_zero, Matrix.cons_val_one]
    split_ifs <;> ring
  have hS_m : Measurable (aggRisk X) := measurable_aggRisk hX_m
  let P0 := gaussianReal 0 1
  have hcdf0 : cdf P0 0 = 1 / 2 := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hIic0 : P0.real (Set.Iic 0) = 1 / 2 := by rw [← cdf_eq_real, hcdf0]
  have hIoi0 : P0.real (Set.Ioi 0) = 1 / 2 := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf0]; norm_num
  have hcdf_S0 : cdf (P.map (aggRisk X)) 0 = 3 / 4 := by
    have hpre : aggRisk X ⁻¹' Set.Iic (0 : ℝ) =
        (Set.Iic 0 ×ˢ Set.univ) ∪ (Set.Ioi 0 ×ˢ Set.Iic 0) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_prod, Set.mem_univ,
        Set.mem_Ioi, and_true, hS_eq]
      split_ifs with h
      · constructor
        · intro hz; exact Or.inr ⟨h, by linarith⟩
        · rintro (h0 | ⟨_, hz⟩); · exact absurd h h0.not_gt
          · linarith
      · exact ⟨fun _ ↦ Or.inl (not_lt.mp h), fun _ ↦ le_rfl⟩
    have hdisj : Disjoint (Set.Iic (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) (Set.Ioi 0 ×ˢ Set.Iic 0) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ h1.1.not_gt h2.1
    rw [cdf_eq_real, map_measureReal_apply hS_m measurableSet_Iic, hpre,
      measureReal_union hdisj (measurableSet_Ioi.prod measurableSet_Iic)]
    dsimp only [P]
    rw [prodGaussian_real_prod, prodGaussian_real_prod, probReal_univ, hIic0, hIoi0]
    norm_num
  have hcdf_neg : ∀ t < (0 : ℝ), cdf (P.map (aggRisk X)) t ≤ 1 / 4 := fun t ht ↦ by
    have hpre : aggRisk X ⁻¹' Set.Iic t = Set.Ioi 0 ×ˢ Set.Iic (5 * t / 6) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_prod, Set.mem_Ioi, hS_eq]
      split_ifs with h
      · exact ⟨fun hz ↦ ⟨h, by linarith⟩, fun ⟨_, hz⟩ ↦ by linarith⟩
      · exact ⟨fun h0 ↦ absurd h0 ht.not_ge, fun ⟨h1, _⟩ ↦ absurd h1 h⟩
    rw [cdf_eq_real, map_measureReal_apply hS_m measurableSet_Iic, hpre]
    change (P0.prod P0).real (Set.Ioi 0 ×ˢ Set.Iic (5 * t / 6)) ≤ 1 / 4
    rw [prodGaussian_real_prod, hIoi0, ← cdf_eq_real]
    have hle : cdf P0 (5 * t / 6) ≤ 1 / 2 := hcdf0 ▸ monotone_cdf P0 (by linarith)
    linarith
  have hvar0 : varRisk P (3 / 4) (aggRisk X) = 0 := by
    rw [varRisk_apply, Measure.quantile_def]
    refine le_antisymm
      (csInf_le (Measure.bddBelow_setOf_le_cdf _ (by norm_num))
        (by rw [Set.mem_ofPred_eq, hcdf_S0]))
      (le_csInf (Measure.nonempty_setOf_le_cdf _ (by norm_num)) fun t ht ↦ ?_)
    by_contra! hlt
    linarith [hcdf_neg t hlt, Set.mem_ofPred_eq ▸ ht]
  have hcdf_var : cdf (P.map (aggRisk X)) (varRisk P (3 / 4) (aggRisk X)) = 3 / 4 := by
    rw [hvar0, hcdf_S0]
  have htail : aggRisk X ⁻¹' Set.Ioi (rvValueAtRisk P (3 / 4) (aggRisk X)) =
      Set.Ioi 0 ×ˢ Set.Ioi 0 := by
    rw [show rvValueAtRisk P (3 / 4) (aggRisk X) = 0 by rw [← varRisk_def, hvar0]]
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_prod, hS_eq]
    split_ifs with h
    · exact ⟨fun hz ↦ ⟨h, by linarith⟩, fun ⟨_, hz⟩ ↦ by linarith⟩
    · exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun ⟨h1, _⟩ ↦ absurd h1 h⟩
  have htail_prob : P.real (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi 0) = 1 / 4 := by
    change (P0.prod P0).real (Set.Ioi 0 ×ˢ Set.Ioi 0) = 1 / 4
    rw [prodGaussian_real_prod, hIoi0]
    norm_num
  have hmes_eq : mesRisk P (3 / 4) (X 0) (aggRisk X) = (14 / 5) * gaussianPDFReal 0 1 0 := by
    rw [mesRisk_apply, htail, integral_cond_eq_inv_mul_setIntegral, htail_prob]
    have hint_prod := setIntegral_prod_linear_gaussianReal (Set.Ioi 0) (Set.Ioi 0) (4 / 5) (3 / 5)
    change (1 / 4 : ℝ)⁻¹ * ∫ ω in Set.Ioi 0 ×ˢ Set.Ioi 0,
        ((4 / 5 : ℝ) * ω.1 + (3 / 5 : ℝ) * ω.2) ∂P = _
    rw [hint_prod, integral_Ioi_zero_gaussianReal_std, hIoi0]
    ring
  have hmem : mesRisk P (3 / 4) (X 0) (aggRisk X) ∈ factorContMesSet H 0 (3 / 4) :=
    mem_factorContMesSet_iff.mpr
      ⟨ℝ × ℝ, inferInstance, P, inferInstance, X, Prod.fst, hX_m, measurable_fst, hH_eq,
        by simpa [varRisk_def] using hcdf_var, by rw [mesRisk_def]⟩
  have hH0_fst : (H 0).fst = P0 := by
    have hm0 : Measurable (fun ω : ℝ × ℝ ↦ abrmRisk bv σ id Z_com 0 ω.1 ω.2) := by
      dsimp [abrmRisk_apply, Z_com]; fun_prop
    rw [show H 0 = P.map (fun ω ↦ (abrmRisk bv σ id Z_com 0 ω.1 ω.2, ω.1)) from rfl,
      fst_map_prodMk P hm0 measurable_fst]
    simpa [abrmRisk_apply, bv, σ, Z_com, hs0] using
      TauCeti.Probability.gaussianReal_map_linear_combination (4 / 5) (3 / 5) (by norm_num)
  have hInt0 : Integrable id (H 0).fst := by
    rw [hH0_fst]; exact (memLp_id_gaussianReal 1).integrable le_rfl
  have hle_sup : mesRisk P (3 / 4) (X 0) (aggRisk X) ≤ factorContUpperBound H 0 (3 / 4) :=
    le_csSup (factorContMesSet_bddAbove H 0 ⟨by norm_num, by norm_num⟩ hInt0) hmem
  have hpaper : twoNormalAbrmUpperCoeff (4 / 5) (-4 / 5) * esRisk P0 (3 / 4) id =
      (12 / 5) * gaussianPDFReal 0 1 (P0.quantile (3 / 4)) := by
    rw [show (-4 / 5 : ℝ) = -(4 / 5) by ring, twoNormalAbrmUpperCoeff_neg (by norm_num), hs0,
      esRisk_def, rvExpectedShortfall_def]
    dsimp only
    rw [Measure.map_id, rvExpectedShortfall_gaussianReal 0 1 ⟨by norm_num, by norm_num⟩]
    simp only [NNReal.coe_one, Real.sqrt_one, one_mul, zero_add]
    ring
  have hpdf_le : gaussianPDFReal 0 1 (P0.quantile (3 / 4)) ≤ gaussianPDFReal 0 1 0 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, TauCeti.Probability.gaussianPDFReal_zero_one]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
      Real.exp_zero, mul_one]
    have hexp : Real.exp (-(P0.quantile (3 / 4) ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sq_nonneg _) zero_le_two))
    simpa using mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr (Real.sqrt_nonneg (2 * Real.pi)))
  have hpdf0_pos : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  exact ⟨hH_eq, hcdf_var, hmes_eq, hmem, by linarith⟩

/-- **Erratum refuting the paper's `m_j^f(p)` formula in Example 3.1**: at `b₁ = 4 / 5`,
`b₂ = -4 / 5`, and `p = 3 / 4`, choosing `Z₁(y, z) = z` and `Z₂(y, z) = if y < 0 then z else -z`
preserves both factor laws `(X_i, Y) ~ H i`, yields `S(y, z) = if y < 0 then (6 / 5) * z else 0`
with `VaR_{3/4}(S) = 0`, `cdf_S(0) = 3 / 4`, and
`mesRisk P (3/4) X₀ S = -(2 / 5) * φ(0) < 0`, proving `factorContLowerBound H 0 (3 / 4) < 0`. -/
theorem example31_factorContLowerBound_neg :
    let P := (gaussianReal 0 1).prod (gaussianReal 0 1)
    let bv : Fin 2 → ℝ := ![4 / 5, -4 / 5]
    let σ : Fin 2 → ℝ := ![√(1 - (4 / 5 : ℝ) ^ 2), √(1 - (-4 / 5 : ℝ) ^ 2)]
    let Z_com : Fin 2 → ℝ → ℝ := fun _ z ↦ z
    let H : Fin 2 → Measure (ℝ × ℝ) :=
      fun i ↦ P.map (fun ω ↦ (abrmRisk bv σ id Z_com i ω.1 ω.2, ω.1))
    let X : Fin 2 → ℝ × ℝ → ℝ :=
      ![fun ω ↦ (4 / 5) * ω.1 + (3 / 5) * ω.2,
        fun ω ↦ (-4 / 5) * ω.1 + (3 / 5) * (if ω.1 < 0 then ω.2 else -ω.2)]
    (∀ i, P.map (fun ω ↦ (X i ω, ω.1)) = H i) ∧
    cdf (P.map (aggRisk X)) (varRisk P (3 / 4) (aggRisk X)) = 3 / 4 ∧
    mesRisk P (3 / 4) (X 0) (aggRisk X) = -(2 / 5) * gaussianPDFReal 0 1 0 ∧
    mesRisk P (3 / 4) (X 0) (aggRisk X) ∈ factorContMesSet H 0 (3 / 4) ∧
    factorContLowerBound H 0 (3 / 4) < 0 := by
  intro P bv σ Z_com H X
  have hs0 : √(1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
    rw [show 1 - (4 / 5 : ℝ) ^ 2 = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs1 : √(1 - (-4 / 5 : ℝ) ^ 2) = 3 / 5 := by
    rw [show 1 - (-4 / 5 : ℝ) ^ 2 = (3 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hX_m : ∀ i : Fin 2, Measurable (X i) := fun i ↦ by
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
    · dsimp [X]; fun_prop
    · dsimp [X]
      exact (measurable_const.mul measurable_fst).add (measurable_const.mul (Measurable.ite
        (measurableSet_Iio.preimage measurable_fst) measurable_snd measurable_snd.neg))
  have hflip := prodGaussian_map_flip_pred (fun y : ℝ ↦ y < 0) measurableSet_Iio
  have hH_eq : ∀ i : Fin 2, P.map (fun ω ↦ (X i ω, ω.1)) = H i := fun i ↦ by
    rcases (by fin_cases i <;> [left; right] <;> rfl : i = 0 ∨ i = 1) with rfl | rfl
    · congr 1; ext ω <;> simp [X, abrmRisk_apply, bv, σ, Z_com, hs0]
    · have hm : Measurable (fun ω : ℝ × ℝ ↦ (abrmRisk bv σ id Z_com 1 ω.1 ω.2, ω.1)) := by
        dsimp [abrmRisk_apply, Z_com]; fun_prop
      let ψ : ℝ × ℝ → ℝ × ℝ := fun ω ↦ (ω.1, if ω.1 < 0 then ω.2 else -ω.2)
      have hψ_m : Measurable ψ := measurable_fst.prodMk (Measurable.ite
        (measurableSet_Iio.preimage measurable_fst) measurable_snd measurable_snd.neg)
      have heq : (fun ω : ℝ × ℝ ↦ (X 1 ω, ω.1)) =
          (fun ω : ℝ × ℝ ↦ (abrmRisk bv σ id Z_com 1 ω.1 ω.2, ω.1)) ∘ ψ := by
        ext ω <;> simp [X, abrmRisk_apply, bv, σ, Z_com, hs1, ψ]
      rw [heq, ← Measure.map_map hm hψ_m, hflip]
  have hS_eq : ∀ ω : ℝ × ℝ, aggRisk X ω = if ω.1 < 0 then (6 / 5 : ℝ) * ω.2 else 0 := fun ω ↦ by
    simp only [aggRisk_apply, Fin.sum_univ_two, X, Matrix.cons_val_zero, Matrix.cons_val_one]
    split_ifs <;> ring
  have hS_m : Measurable (aggRisk X) := measurable_aggRisk hX_m
  let P0 := gaussianReal 0 1
  have hcdf0 : cdf P0 0 = 1 / 2 := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hIio0 : P0.real (Set.Iio 0) = 1 / 2 := by
    have _ : NullSingletonClass P0 := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    rw [measureReal_congr (Iio_ae_eq_Iic' (measure_singleton 0)), ← cdf_eq_real, hcdf0]
  have hIci0 : P0.real (Set.Ici 0) = 1 / 2 := by
    have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ici 0) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.not_gt h1
    have hunion : Set.Iio (0 : ℝ) ∪ Set.Ici 0 = Set.univ := Set.Iio_union_Ici
    have hsum := measureReal_union (μ := P0) hdisj measurableSet_Ici
    rw [hunion, probReal_univ, hIio0] at hsum
    linarith
  have hIoi0 : P0.real (Set.Ioi 0) = 1 / 2 := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, hcdf0]; norm_num
  have hcdf_S0 : cdf (P.map (aggRisk X)) 0 = 3 / 4 := by
    have hpre : aggRisk X ⁻¹' Set.Iic (0 : ℝ) =
        (Set.Ici 0 ×ˢ Set.univ) ∪ (Set.Iio 0 ×ˢ Set.Iic 0) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_prod, Set.mem_univ,
        Set.mem_Ici, Set.mem_Iio, and_true, hS_eq]
      split_ifs with h
      · constructor
        · intro hz; exact Or.inr ⟨h, by linarith⟩
        · rintro (h0 | ⟨_, hz⟩); · exact absurd h h0.not_gt
          · linarith
      · exact ⟨fun _ ↦ Or.inl (not_lt.mp h), fun _ ↦ le_rfl⟩
    have hdisj : Disjoint (Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) (Set.Iio 0 ×ˢ Set.Iic 0) :=
      Set.disjoint_left.mpr fun ω h1 h2 ↦ h1.1.not_gt h2.1
    rw [cdf_eq_real, map_measureReal_apply hS_m measurableSet_Iic, hpre,
      measureReal_union hdisj (measurableSet_Iio.prod measurableSet_Iic)]
    dsimp only [P]
    rw [prodGaussian_real_prod, prodGaussian_real_prod, probReal_univ, hIci0, hIio0,
      ← cdf_eq_real, hcdf0]
    norm_num
  have hcdf_neg : ∀ t < (0 : ℝ), cdf (P.map (aggRisk X)) t ≤ 1 / 4 := fun t ht ↦ by
    have hpre : aggRisk X ⁻¹' Set.Iic t = Set.Iio 0 ×ˢ Set.Iic (5 * t / 6) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_prod, Set.mem_Iio, hS_eq]
      split_ifs with h
      · exact ⟨fun hz ↦ ⟨h, by linarith⟩, fun ⟨_, hz⟩ ↦ by linarith⟩
      · exact ⟨fun h0 ↦ absurd h0 ht.not_ge, fun ⟨h1, _⟩ ↦ absurd h1 h⟩
    rw [cdf_eq_real, map_measureReal_apply hS_m measurableSet_Iic, hpre]
    change (P0.prod P0).real (Set.Iio 0 ×ˢ Set.Iic (5 * t / 6)) ≤ 1 / 4
    rw [prodGaussian_real_prod, hIio0, ← cdf_eq_real]
    have hle : cdf P0 (5 * t / 6) ≤ 1 / 2 := hcdf0 ▸ monotone_cdf P0 (by linarith)
    linarith
  have hvar0 : varRisk P (3 / 4) (aggRisk X) = 0 := by
    rw [varRisk_apply, Measure.quantile_def]
    refine le_antisymm
      (csInf_le (Measure.bddBelow_setOf_le_cdf _ (by norm_num))
        (by rw [Set.mem_ofPred_eq, hcdf_S0]))
      (le_csInf (Measure.nonempty_setOf_le_cdf _ (by norm_num)) fun t ht ↦ ?_)
    by_contra! hlt
    linarith [hcdf_neg t hlt, Set.mem_ofPred_eq ▸ ht]
  have hcdf_var : cdf (P.map (aggRisk X)) (varRisk P (3 / 4) (aggRisk X)) = 3 / 4 := by
    rw [hvar0, hcdf_S0]
  have htail : aggRisk X ⁻¹' Set.Ioi (rvValueAtRisk P (3 / 4) (aggRisk X)) =
      Set.Iio 0 ×ˢ Set.Ioi 0 := by
    rw [show rvValueAtRisk P (3 / 4) (aggRisk X) = 0 by rw [← varRisk_def, hvar0]]
    ext ω
    simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_prod, hS_eq]
    split_ifs with h
    · exact ⟨fun hz ↦ ⟨h, by linarith⟩, fun ⟨_, hz⟩ ↦ by linarith⟩
    · exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun ⟨h1, _⟩ ↦ absurd h1 h⟩
  have htail_prob : P.real (Set.Iio (0 : ℝ) ×ˢ Set.Ioi 0) = 1 / 4 := by
    change (P0.prod P0).real (Set.Iio 0 ×ˢ Set.Ioi 0) = 1 / 4
    rw [prodGaussian_real_prod, hIio0, hIoi0]
    norm_num
  have hmes_eq : mesRisk P (3 / 4) (X 0) (aggRisk X) = -(2 / 5) * gaussianPDFReal 0 1 0 := by
    rw [mesRisk_apply, htail, integral_cond_eq_inv_mul_setIntegral, htail_prob]
    have hint_prod := setIntegral_prod_linear_gaussianReal (Set.Iio 0) (Set.Ioi 0) (4 / 5) (3 / 5)
    change (1 / 4 : ℝ)⁻¹ * ∫ ω in Set.Iio 0 ×ˢ Set.Ioi 0,
        ((4 / 5 : ℝ) * ω.1 + (3 / 5 : ℝ) * ω.2) ∂P = _
    rw [hint_prod, integral_Iio_zero_gaussianReal_std, integral_Ioi_zero_gaussianReal_std,
      hIio0, hIoi0]
    ring
  have hmem : mesRisk P (3 / 4) (X 0) (aggRisk X) ∈ factorContMesSet H 0 (3 / 4) :=
    mem_factorContMesSet_iff.mpr
      ⟨ℝ × ℝ, inferInstance, P, inferInstance, X, Prod.fst, hX_m, measurable_fst, hH_eq,
        by simpa [varRisk_def] using hcdf_var, by rw [mesRisk_def]⟩
  have hH0_fst : (H 0).fst = P0 := by
    have hm0 : Measurable (fun ω : ℝ × ℝ ↦ abrmRisk bv σ id Z_com 0 ω.1 ω.2) := by
      dsimp [abrmRisk_apply, Z_com]; fun_prop
    rw [show H 0 = P.map (fun ω ↦ (abrmRisk bv σ id Z_com 0 ω.1 ω.2, ω.1)) from rfl,
      fst_map_prodMk P hm0 measurable_fst]
    simpa [abrmRisk_apply, bv, σ, Z_com, hs0] using
      TauCeti.Probability.gaussianReal_map_linear_combination (4 / 5) (3 / 5) (by norm_num)
  have hInt0 : Integrable id (H 0).fst := by
    rw [hH0_fst]; exact (memLp_id_gaussianReal 1).integrable le_rfl
  have hle_inf : factorContLowerBound H 0 (3 / 4) ≤ mesRisk P (3 / 4) (X 0) (aggRisk X) :=
    csInf_le (factorContMesSet_bddBelow H 0 ⟨by norm_num, by norm_num⟩ hInt0) hmem
  have hpdf0_pos : 0 < gaussianPDFReal 0 1 0 := gaussianPDFReal_pos 0 1 0 one_ne_zero
  exact ⟨hH_eq, hcdf_var, hmes_eq, hmem, by linarith⟩

end Papers.arxiv_2504_19953

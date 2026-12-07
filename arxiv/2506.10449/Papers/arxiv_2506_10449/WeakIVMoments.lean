module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ezequiel Smucler, Ludovico Lanni, David
   Masip, "A note on the properties of the confidence set for the local average treatment effect
   obtained by inverting the score test", arXiv:2506.10449v1, https://arxiv.org/abs/2506.10449v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Non-Integrability of the Weak-IV Asymptotic Distribution

This module formalizes the Marsaglia (1965) infinite-mean / non-integrability claim immediately
following Theorem 2 (`scoreconfidence.tex`, line 287) of Ezequiel Smucler, Ludovico Lanni, and David
Masip, *"A note on the properties of the confidence set for the local average treatment effect
obtained by inverting the score test"*
(`arXiv:2506.10449`): under weak-instrument asymptotics, the non-normal limiting distribution of
$\widehat{\varphi} - \varphi(P_n)$ does not have a finite mean.

## Main declarations

* `Papers.arxiv_2506_10449.not_integrable_weakIV_limit`: for any positive definite covariance
  matrix $\Sigma_{ab} \in \mathbb{R}^{2 \times 2}$, $c_a \neq 0$, $c_b \in \mathbb{R}$, and
  $Z = (N_a, N_b) \sim \mathcal{N}(0, \Sigma_{ab})$, the weak-IV limiting random variable
  $(c_a N_b - c_b N_a) / (c_a^2 + c_a N_a)$ is not integrable.
* `Papers.arxiv_2506_10449.not_integrable_weakIV_ratio_limit`: equivalent non-integrability
  statement for the ratio form $(N_b + c_b) / (c_a + N_a) - c_b / c_a$, which agrees almost surely
  with $(c_a N_b - c_b N_a) / (c_a^2 + c_a N_a)$.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2506_10449

public section

private lemma posDef_two_entries {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    0 < S 0 0 ∧ 0 < S 0 0 * S 1 1 - S 0 1 ^ 2 ∧ S 1 0 = S 0 1 := by
  have hsym : S 1 0 = S 0 1 := by
    have h := congr_fun (congr_fun hS.1.eq 0) 1
    simpa [Matrix.conjTranspose_apply] using h
  have hs00 : 0 < S 0 0 := by
    have hx : (![1, 0] : Fin 2 → ℝ) ≠ 0 := by
      intro h
      have := congr_fun h 0
      norm_num at this
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hS).2 hx
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hpos
  have hdet : 0 < S 0 0 * S 1 1 - S 0 1 ^ 2 := by
    have hx : (![-S 0 1, S 0 0] : Fin 2 → ℝ) ≠ 0 := by
      intro h
      have h1 := congr_fun h 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1
      linarith
    have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hS).2 hx
    have hcalc : star (![-S 0 1, S 0 0] : Fin 2 → ℝ) ⬝ᵥ S.mulVec ![-S 0 1, S 0 0] =
        S 0 0 * (S 0 0 * S 1 1 - S 0 1 ^ 2) := by
      simp only [star_trivial, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, hsym]
      ring
    rw [hcalc] at hpos
    exact (mul_pos_iff_of_pos_left hs00).mp hpos
  exact ⟨hs00, hdet, hsym⟩

private lemma map_cholesky_prod_gaussianReal {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) :
    let σ₁ : ℝ := √(S 0 0)
    let β : ℝ := S 0 1 / S 0 0
    let σ₂ : ℝ := √((S 0 0 * S 1 1 - S 0 1 ^ 2) / S 0 0)
    let L : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ WithLp.toLp 2 ![σ₁ * p.1, β * σ₁ * p.1 + σ₂ * p.2]
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map L = multivariateGaussian 0 S := by
  intro σ₁ β σ₂ L
  obtain ⟨hs00, hdet, hsym⟩ := posDef_two_entries hS
  have hσ₁_sq : σ₁ ^ 2 = S 0 0 := Real.sq_sqrt hs00.le
  have hσ₂_sq : σ₂ ^ 2 = (S 0 0 * S 1 1 - S 0 1 ^ 2) / S 0 0 :=
    Real.sq_sqrt (div_nonneg hdet.le hs00.le)
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![σ₁, 0; β * σ₁, σ₂]
  have hcov : A * (1 : Matrix (Fin 2) (Fin 2) ℝ) * A.transpose = S := by
    rw [Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.zero_eta,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, add_zero]
      nlinarith [hσ₁_sq]
    · simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.zero_eta,
        Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, add_zero]
      have : σ₁ * (β * σ₁) = β * σ₁ ^ 2 := by ring
      rw [this, hσ₁_sq]
      dsimp only [β]
      field_simp [hs00.ne']
    · simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.zero_eta,
        Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero]
      have : β * σ₁ * σ₁ = β * σ₁ ^ 2 := by ring
      rw [this, hσ₁_sq, hsym]
      dsimp only [β]
      field_simp [hs00.ne']
    · simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.mk_one,
        Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      have : β * σ₁ * (β * σ₁) + σ₂ * σ₂ = β ^ 2 * σ₁ ^ 2 + σ₂ ^ 2 := by ring
      rw [this, hσ₁_sq, hσ₂_sq]
      dsimp only [β]
      field_simp [hs00.ne']
      ring
  have haff := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one A 0
  rw [map_zero, add_zero, hcov, TauCeti.Probability.multivariateGaussian_one_eq_map_pi] at haff
  simp only [PiLp.zero_apply] at haff
  let toVec : ℝ × ℝ → Fin 2 → ℝ := fun p ↦ ![p.1, p.2]
  have htoVec_meas : Measurable toVec := by
    rw [measurable_pi_iff]
    intro i
    fin_cases i
    · exact measurable_fst
    · exact measurable_snd
  have hpi : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map toVec =
      Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 1) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hpre : toVec ⁻¹' Set.univ.pi s = s 0 ×ˢ s 1 := by
      ext ⟨x, y⟩
      simp only [toVec, mem_preimage, mem_univ_pi, mem_prod]
      refine ⟨fun h ↦ ⟨h 0, h 1⟩, fun ⟨hx, hy⟩ i ↦ ?_⟩
      fin_cases i
      · exact hx
      · exact hy
    rw [Measure.map_apply htoVec_meas (MeasurableSet.univ_pi hs), hpre, Measure.prod_prod,
      Fin.prod_univ_two]
  have hlin_meas : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ A.toEuclideanLin v + 0) := by
    fun_prop
  have htoLp_meas : Measurable (WithLp.toLp (2 : ℝ≥0∞) : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2)) :=
    by fun_prop
  have hcomp : (fun v : EuclideanSpace ℝ (Fin 2) ↦ A.toEuclideanLin v + 0) ∘
      (WithLp.toLp 2 ∘ toVec) = L := by
    ext ⟨x, u⟩ i
    fin_cases i <;>
      simp [L, A, toVec, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  rw [← haff, ← hpi, Measure.map_map htoLp_meas htoVec_meas,
    Measure.map_map hlin_meas (htoLp_meas.comp htoVec_meas), hcomp]

private lemma gaussianReal_zero_one_Ioi_one_pos : 0 < gaussianReal 0 1 (Ioi 1) := by
  have hsub : Ioc (1 : ℝ) 2 ⊆ Ioi 1 := Ioc_subset_Ioi_self
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [gaussianReal_apply_eq_integral 0 one_ne_zero (Ioc 1 2),
    ENNReal.ofReal_pos,
    setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun _ ↦ gaussianPDFReal_nonneg 0 1 _)
      (integrable_gaussianPDFReal 0 1).integrableOn]
  have hsupp : Function.support (gaussianPDFReal 0 1) = Set.univ := by
    ext x
    simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
    exact (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
  rw [hsupp, Set.univ_inter, Real.volume_Ioc, ENNReal.ofReal_pos]
  norm_num

private lemma lintegral_abs_mul_add_ge (a d : ℝ) :
    ENNReal.ofReal |a| * gaussianReal 0 1 (Ioi 1) ≤
      ∫⁻ u, ENNReal.ofReal |a * u + d| ∂gaussianReal 0 1 := by
  let μ₀ : Measure ℝ := gaussianReal 0 1
  have hmeas_pos : Measurable (fun u : ℝ ↦ ENNReal.ofReal |a * u + d|) := by fun_prop
  have hneg_eq : ∫⁻ u, ENNReal.ofReal |a * (-u) + d| ∂μ₀ =
      ∫⁻ u, ENNReal.ofReal |a * u + d| ∂μ₀ := by
    have hmap : μ₀.map (fun u : ℝ ↦ -u) = μ₀ := by
      simpa [μ₀] using gaussianReal_map_neg (μ := 0) (v := 1)
    conv_rhs => rw [← hmap]
    rw [lintegral_map hmeas_pos measurable_neg]
  have htwo_le : (2 : ℝ≥0∞) * ∫⁻ u, ENNReal.ofReal |a * u| ∂μ₀ ≤
      (2 : ℝ≥0∞) * ∫⁻ u, ENNReal.ofReal |a * u + d| ∂μ₀ := by
    calc
      (2 : ℝ≥0∞) * ∫⁻ u, ENNReal.ofReal |a * u| ∂μ₀
          = ∫⁻ u, (2 : ℝ≥0∞) * ENNReal.ofReal |a * u| ∂μ₀ :=
            (lintegral_const_mul 2 (by fun_prop)).symm
      _ ≤ ∫⁻ u, (ENNReal.ofReal |a * u + d| + ENNReal.ofReal |a * (-u) + d|) ∂μ₀ := by
            refine lintegral_mono fun u ↦ ?_
            have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
            rw [h2, ← ENNReal.ofReal_mul (by norm_num),
              ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hlin : (2 : ℝ) * (a * u) = (a * u + d) - (a * (-u) + d) := by ring
            have habs : (2 : ℝ) * |a * u| = |(a * u + d) - (a * (-u) + d)| := by
              rw [← hlin, abs_mul (2 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            rw [habs]
            exact abs_sub _ _
      _ = (∫⁻ u, ENNReal.ofReal |a * u + d| ∂μ₀) +
            (∫⁻ u, ENNReal.ofReal |a * (-u) + d| ∂μ₀) := lintegral_add_left hmeas_pos _
      _ = (2 : ℝ≥0∞) * ∫⁻ u, ENNReal.ofReal |a * u + d| ∂μ₀ := by
            rw [hneg_eq, two_mul]
  have hmid : ∫⁻ u, ENNReal.ofReal |a * u| ∂μ₀ ≤
      ∫⁻ u, ENNReal.ofReal |a * u + d| ∂μ₀ := by
    have hinv : (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * ∫⁻ u, ENNReal.ofReal |a * u| ∂μ₀) ≤
        (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞) * ∫⁻ u, ENNReal.ofReal |a * u + d| ∂μ₀) := by
      gcongr
    rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num),
      one_mul, one_mul] at hinv
  refine le_trans ?_ hmid
  have hmul : ∫⁻ u, ENNReal.ofReal |a * u| ∂μ₀ =
      ENNReal.ofReal |a| * ∫⁻ u, ENNReal.ofReal |u| ∂μ₀ := by
    calc
      ∫⁻ u, ENNReal.ofReal |a * u| ∂μ₀
          = ∫⁻ u, ENNReal.ofReal |a| * ENNReal.ofReal |u| ∂μ₀ := by
            refine lintegral_congr fun u ↦ ?_
            rw [abs_mul, ENNReal.ofReal_mul (abs_nonneg a)]
      _ = ENNReal.ofReal |a| * ∫⁻ u, ENNReal.ofReal |u| ∂μ₀ :=
            lintegral_const_mul _ (by fun_prop)
  rw [hmul]
  gcongr
  calc
    μ₀ (Ioi 1) = ∫⁻ _ in Ioi (1 : ℝ), (1 : ℝ≥0∞) ∂μ₀ := by simp
    _ ≤ ∫⁻ u in Ioi (1 : ℝ), ENNReal.ofReal |u| ∂μ₀ := by
          refine setLIntegral_mono' measurableSet_Ioi fun u hu ↦ ?_
          have h1 : (1 : ℝ) ≤ |u| := by
            rw [mem_Ioi] at hu
            rw [abs_of_pos (by linarith)]
            linarith
          simpa using ENNReal.ofReal_le_ofReal h1
    _ ≤ ∫⁻ u, ENNReal.ofReal |u| ∂μ₀ := setLIntegral_le_lintegral _ _

private lemma lintegral_inv_sub_Ioc_eq_top (x₀ : ℝ) :
    ∫⁻ x in Ioc x₀ (x₀ + 1), ENNReal.ofReal (x - x₀)⁻¹ ∂volume = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  let ε : ℝ := Real.exp (-(r : ℝ))
  have hε_pos : 0 < ε := Real.exp_pos _
  have hε_le_one : ε ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr r.coe_nonneg)
  have hsub : Ioc (x₀ + ε) (x₀ + 1) ⊆ Ioc x₀ (x₀ + 1) :=
    Ioc_subset_Ioc_left (by linarith)
  have hint_on : IntegrableOn (fun x : ℝ ↦ (x - x₀)⁻¹) (Ioc (x₀ + ε) (x₀ + 1)) volume := by
    have hcont : ContinuousOn (fun x : ℝ ↦ (x - x₀)⁻¹) (Icc (x₀ + ε) (x₀ + 1)) := by
      refine ContinuousOn.inv₀ (continuous_id.sub continuous_const).continuousOn fun x hx ↦ ?_
      linarith [hx.1]
    exact (hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hval : ∫ x in Ioc (x₀ + ε) (x₀ + 1), (x - x₀)⁻¹ ∂volume = (r : ℝ) := by
    rw [← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_comp_sub_right (fun t : ℝ ↦ t⁻¹) x₀]
    simp only [add_sub_cancel_left]
    rw [integral_inv_of_pos hε_pos zero_lt_one]
    simp [ε]
  calc
    (r : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ = ENNReal.ofReal (∫ x in Ioc (x₀ + ε) (x₀ + 1), (x - x₀)⁻¹ ∂volume) := by rw [hval]
    _ = ∫⁻ x in Ioc (x₀ + ε) (x₀ + 1), ENNReal.ofReal (x - x₀)⁻¹ ∂volume := by
          refine ofReal_integral_eq_lintegral_ofReal hint_on ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact inv_nonneg.mpr (by linarith [hx.1])
    _ ≤ ∫⁻ x in Ioc x₀ (x₀ + 1), ENNReal.ofReal (x - x₀)⁻¹ ∂volume :=
          lintegral_mono_set hsub

private lemma lintegral_inv_abs_add_mul_gaussianReal_eq_top
    {c σ : ℝ} (hσ : 0 < σ) :
    ∫⁻ x, ENNReal.ofReal |c + σ * x|⁻¹ ∂gaussianReal 0 1 = ⊤ := by
  let x₀ : ℝ := -c / σ
  let M : ℝ := max |x₀| |x₀ + 1|
  have hpdf_pos : 0 < gaussianPDF 0 1 M := by
    rw [gaussianPDF, ENNReal.ofReal_pos]
    exact gaussianPDFReal_pos 0 1 M one_ne_zero
  have hσinv_pos : 0 < ENNReal.ofReal σ⁻¹ := ENNReal.ofReal_pos.mpr (inv_pos.mpr hσ)
  have hc_pos : 0 < gaussianPDF 0 1 M * ENNReal.ofReal σ⁻¹ :=
    ENNReal.mul_pos hpdf_pos.ne' hσinv_pos.ne'
  refine top_unique ?_
  calc
    ⊤ = (gaussianPDF 0 1 M * ENNReal.ofReal σ⁻¹) *
          ∫⁻ x in Ioc x₀ (x₀ + 1), ENNReal.ofReal (x - x₀)⁻¹ ∂volume := by
          rw [lintegral_inv_sub_Ioc_eq_top x₀, ENNReal.mul_top hc_pos.ne']
    _ = ∫⁻ x in Ioc x₀ (x₀ + 1),
          gaussianPDF 0 1 M * (ENNReal.ofReal σ⁻¹ * ENNReal.ofReal (x - x₀)⁻¹) ∂volume := by
          rw [← lintegral_const_mul _ (by fun_prop)]
          refine setLIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
          ring
    _ ≤ ∫⁻ x in Ioc x₀ (x₀ + 1),
          gaussianPDF 0 1 x * ENNReal.ofReal |c + σ * x|⁻¹ ∂volume := by
          refine setLIntegral_mono' measurableSet_Ioc fun x hx ↦ ?_
          have hlin : c + σ * x = σ * (x - x₀) := by
            dsimp only [x₀]
            field_simp [hσ.ne']
            ring
          have hpos_diff : 0 < x - x₀ := sub_pos.mpr hx.1
          have habs_eq : |c + σ * x|⁻¹ = σ⁻¹ * (x - x₀)⁻¹ := by
            rw [hlin, abs_mul, abs_of_pos hσ, abs_of_pos hpos_diff, mul_inv]
          rw [habs_eq, ENNReal.ofReal_mul (inv_nonneg.mpr hσ.le)]
          gcongr
          have habs_le : |x| ≤ M := by
            have h1 : x₀ ≤ x := hx.1.le
            have h2 : x ≤ x₀ + 1 := hx.2
            rw [abs_le]
            constructor
            · linarith [neg_abs_le x₀, le_max_left |x₀| |x₀ + 1|]
            · linarith [le_abs_self (x₀ + 1), le_max_right |x₀| |x₀ + 1|]
          have hsq : x ^ 2 ≤ M ^ 2 := by
            have hM : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
            nlinarith [sq_abs x, abs_nonneg x]
          rw [gaussianPDF, gaussianPDF]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          linarith
    _ = ∫⁻ x in Ioc x₀ (x₀ + 1), ENNReal.ofReal |c + σ * x|⁻¹ ∂gaussianReal 0 1 := by
          rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
            setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF 0 1)
              (by fun_prop) measurableSet_Ioc]
          rfl
    _ ≤ ∫⁻ x, ENNReal.ofReal |c + σ * x|⁻¹ ∂gaussianReal 0 1 :=
          setLIntegral_le_lintegral _ _

/-- Under weak-instrument asymptotics with positive definite asymptotic covariance matrix
$\Sigma_{ab}$ and $c_a \neq 0$, the limiting random variable
$(c_a N_b - c_b N_a) / (c_a^2 + c_a N_a)$ does not have a finite expectation. -/
theorem not_integrable_weakIV_limit
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {SigmaAb : Matrix (Fin 2) (Fin 2) ℝ} (hSigma : SigmaAb.PosDef)
    {c_a c_b : ℝ} (hc_a : c_a ≠ 0)
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 SigmaAb) P') :
    ¬ Integrable (fun ω' ↦ (c_a * Z ω' 1 - c_b * Z ω' 0) / (c_a ^ 2 + c_a * Z ω' 0)) P' := by
  intro hint
  obtain ⟨hs00, hdet, _⟩ := posDef_two_entries hSigma
  let σ₁ : ℝ := √(SigmaAb 0 0)
  let β : ℝ := SigmaAb 0 1 / SigmaAb 0 0
  let σ₂ : ℝ := √((SigmaAb 0 0 * SigmaAb 1 1 - SigmaAb 0 1 ^ 2) / SigmaAb 0 0)
  have hσ₁ : 0 < σ₁ := Real.sqrt_pos.mpr hs00
  have hσ₂ : 0 < σ₂ := Real.sqrt_pos.mpr (div_pos hdet hs00)
  let L : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ WithLp.toLp 2 ![σ₁ * p.1, β * σ₁ * p.1 + σ₂ * p.2]
  have hL_meas : Measurable L := by
    refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp ?_
    rw [measurable_pi_iff]
    intro i
    fin_cases i
    · exact measurable_const.mul measurable_fst
    · exact (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  let μ₀ : Measure ℝ := gaussianReal 0 1
  have hmapL : (μ₀.prod μ₀).map L = multivariateGaussian 0 SigmaAb :=
    map_cholesky_prod_gaussianReal hSigma
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun v ↦ (c_a * v 1 - c_b * v 0) / (c_a ^ 2 + c_a * v 0)
  have hf_meas : Measurable f := by
    have h0 : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable
    have h1 : Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable
    exact ((measurable_const.mul h1).sub (measurable_const.mul h0)).div
      (measurable_const.add (measurable_const.mul h0))
  have hf_int_law : Integrable f (multivariateGaussian 0 SigmaAb) := by
    rw [← hZ.map_eq]
    exact (integrable_map_measure hf_meas.aestronglyMeasurable hZ.aemeasurable).mpr hint
  have hfL_int : Integrable (f ∘ L) (μ₀.prod μ₀) := by
    rw [← hmapL] at hf_int_law
    exact (integrable_map_measure hf_meas.aestronglyMeasurable hL_meas.aemeasurable).mp hf_int_law
  have hfin : ∫⁻ p, ENNReal.ofReal |f (L p)| ∂(μ₀.prod μ₀) < ⊤ := by
    simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs] using hfL_int.2
  have htop : ∫⁻ p, ENNReal.ofReal |f (L p)| ∂(μ₀.prod μ₀) = ⊤ := by
    have hprod_meas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal |f (L p)|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hf_meas.comp hL_meas))
    rw [lintegral_prod _ hprod_meas.aemeasurable]
    let K : ℝ≥0∞ := ENNReal.ofReal |c_a|⁻¹ *
      (ENNReal.ofReal |c_a * σ₂| * gaussianReal 0 1 (Ioi 1))
    have hK_pos : 0 < K := by
      refine ENNReal.mul_pos ?_ (ENNReal.mul_pos ?_ gaussianReal_zero_one_Ioi_one_pos.ne').ne'
      · exact (ENNReal.ofReal_pos.mpr (inv_pos.mpr (abs_pos.mpr hc_a))).ne'
      · exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (mul_ne_zero hc_a hσ₂.ne'))).ne'
    refine top_unique ?_
    calc
      ⊤ = K * ∫⁻ x, ENNReal.ofReal |c_a + σ₁ * x|⁻¹ ∂μ₀ := by
            rw [lintegral_inv_abs_add_mul_gaussianReal_eq_top hσ₁, ENNReal.mul_top hK_pos.ne']
      _ = ∫⁻ x, K * ENNReal.ofReal |c_a + σ₁ * x|⁻¹ ∂μ₀ :=
            (lintegral_const_mul K (by fun_prop)).symm
      _ ≤ ∫⁻ x, (∫⁻ u, ENNReal.ofReal |f (L (x, u))| ∂μ₀) ∂μ₀ := by
            refine lintegral_mono fun x ↦ ?_
            have hinner (u : ℝ) :
                ENNReal.ofReal |f (L (x, u))| =
                  (ENNReal.ofReal |c_a|⁻¹ * ENNReal.ofReal |c_a + σ₁ * x|⁻¹) *
                    ENNReal.ofReal |c_a * σ₂ * u + (c_a * β - c_b) * σ₁ * x| := by
              have hnum : c_a * (β * σ₁ * x + σ₂ * u) - c_b * (σ₁ * x) =
                  c_a * σ₂ * u + (c_a * β - c_b) * σ₁ * x := by ring
              have hden : c_a ^ 2 + c_a * (σ₁ * x) = c_a * (c_a + σ₁ * x) := by ring
              have hsimp : f (L (x, u)) =
                  (c_a * σ₂ * u + (c_a * β - c_b) * σ₁ * x) / (c_a * (c_a + σ₁ * x)) := by
                simp only [f, L, Matrix.cons_val_zero, Matrix.cons_val_one, hnum, hden]
              rw [hsimp, abs_div, div_eq_inv_mul, abs_mul, mul_inv,
                ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (abs_nonneg _))
                  (inv_nonneg.mpr (abs_nonneg _))),
                ENNReal.ofReal_mul (inv_nonneg.mpr (abs_nonneg _))]
            simp_rw [hinner]
            rw [lintegral_const_mul _ (by fun_prop)]
            have hbound := lintegral_abs_mul_add_ge (c_a * σ₂) ((c_a * β - c_b) * σ₁ * x)
            calc
              K * ENNReal.ofReal |c_a + σ₁ * x|⁻¹
                  = (ENNReal.ofReal |c_a|⁻¹ * ENNReal.ofReal |c_a + σ₁ * x|⁻¹) *
                      (ENNReal.ofReal |c_a * σ₂| * gaussianReal 0 1 (Ioi 1)) := by
                    dsimp only [K]; ring
              _ ≤ (ENNReal.ofReal |c_a|⁻¹ * ENNReal.ofReal |c_a + σ₁ * x|⁻¹) *
                    ∫⁻ u, ENNReal.ofReal |c_a * σ₂ * u + (c_a * β - c_b) * σ₁ * x| ∂μ₀ := by
                    gcongr
  exact lt_irrefl ⊤ (htop ▸ hfin)

/-- Equivalent ratio-form non-integrability statement for the weak-instrument limiting random
variable $(N_b + c_b) / (c_a + N_a) - c_b / c_a$. -/
theorem not_integrable_weakIV_ratio_limit
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {SigmaAb : Matrix (Fin 2) (Fin 2) ℝ} (hSigma : SigmaAb.PosDef)
    {c_a c_b : ℝ} (hc_a : c_a ≠ 0)
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 SigmaAb) P') :
    ¬ Integrable (fun ω' ↦ (Z ω' 1 + c_b) / (c_a + Z ω' 0) - c_b / c_a) P' := by
  intro hint
  refine not_integrable_weakIV_limit (c_b := c_b) hSigma hc_a hZ (hint.congr ?_)
  obtain ⟨hs00, _, _⟩ := posDef_two_entries hSigma
  let σ₁ : ℝ := √(SigmaAb 0 0)
  let β : ℝ := SigmaAb 0 1 / SigmaAb 0 0
  let σ₂ : ℝ := √((SigmaAb 0 0 * SigmaAb 1 1 - SigmaAb 0 1 ^ 2) / SigmaAb 0 0)
  have hσ₁ : 0 < σ₁ := Real.sqrt_pos.mpr hs00
  let L : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ WithLp.toLp 2 ![σ₁ * p.1, β * σ₁ * p.1 + σ₂ * p.2]
  have hL_meas : Measurable L := by
    refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp ?_
    rw [measurable_pi_iff]
    intro i
    fin_cases i
    · exact measurable_const.mul measurable_fst
    · exact (measurable_const.mul measurable_fst).add (measurable_const.mul measurable_snd)
  let H : Set (EuclideanSpace ℝ (Fin 2)) := {v | c_a + v 0 = 0}
  have hH_meas : MeasurableSet H := by
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin 2) ↦ c_a + v 0) :=
      continuous_const.add (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
    exact (isClosed_singleton.preimage hcont).measurableSet
  have hnull : P' (Z ⁻¹' H) = 0 := by
    have hmapL : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map L =
        multivariateGaussian 0 SigmaAb := map_cholesky_prod_gaussianReal hSigma
    rw [← Measure.map_apply_of_aemeasurable hZ.aemeasurable hH_meas, hZ.map_eq, ← hmapL,
      Measure.map_apply hL_meas hH_meas]
    have hpre : L ⁻¹' H = ({-c_a / σ₁} : Set ℝ) ×ˢ Set.univ := by
      ext ⟨x, u⟩
      simp only [L, H, mem_preimage, mem_ofPred_eq, Matrix.cons_val_zero,
        mem_prod, mem_singleton_iff, mem_univ, and_true]
      constructor
      · intro hx
        field_simp [hσ₁.ne']
        linarith
      · intro hx
        rw [hx]
        field_simp [hσ₁.ne']
        ring
    have _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    rw [hpre, Measure.prod_prod, measure_singleton, zero_mul]
  have hae : ∀ᵐ ω' ∂P', c_a + Z ω' 0 ≠ 0 := by
    rw [ae_iff]
    simpa [H] using hnull
  filter_upwards [hae] with ω' hne
  have hden : c_a ^ 2 + c_a * Z ω' 0 = c_a * (c_a + Z ω' 0) := by ring
  rw [hden]
  field_simp [hc_a, hne]
  ring

end

end Papers.arxiv_2506_10449

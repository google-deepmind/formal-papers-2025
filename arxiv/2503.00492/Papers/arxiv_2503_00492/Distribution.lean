module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Geoga, Paul G. Beckman,
   "Fast nonparametric spectral density estimation from irregularly sampled data",
   arXiv:2503.00492 (v3), https://arxiv.org/abs/2503.00492v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00492.Defs
public import Papers.arxiv_2503_00492.DistributionMoments
public import Papers.arxiv_2503_00492.DistributionCLT
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Standardized and Unstandardized MGF Convergence for Weighted Fourier Sums

This module completes the asymptotic distribution and moment-generating-function analysis of
`weightedFourierSumPos`: it proves the finite-sum sub-Gaussian quadratic exponential tail bound,
establishes the repaired standardized MGF convergence `lemma_dist_mgf` for $t < 1$, and proves
that the unstandardized MGF `tendsto_unstandardized_mgf_one` converges to $1$ whenever
$\|\alpha_n\|_1 \le C$, $\|\alpha_n\|_2 \to 0$, and $|\omega_n| \to \infty$.

## Main declarations

- `Papers.arxiv_2503_00492.lemma_dist_mgf`: convergence of
  $\mathbb{E}[\exp(t \|\alpha_n\|_2^{-2} |H_{\alpha_n}(\omega_n)|^2)]$ to $(1 - t)^{-1}$ for
  $t < 1$ under the CLT regularity hypotheses.
- `Papers.arxiv_2503_00492.tendsto_unstandardized_mgf_one`: convergence of both the
  unstandardized MGF $\mathbb{E}[\exp(t |H_{\alpha_n}(\omega_n)|^2)]$ and
  $(1 - t \|\alpha_n\|_2^2)^{-1}$ to $1$ for every $t \in \mathbb{R}$ when
  $\|\alpha_n\|_1 \le C$, $\|\alpha_n\|_2 \to 0$, and $|\omega_n| \to \infty$.

## Source correspondence

- `main.tex` (`arXiv:2503.00492v3`):
  - Appendix `\label{app:proofs}`: `\label{lemma:dist}`,
    `\label{eq:mvn_qform_mgf}`.
- Related split modules: `DistributionMoments.lean`, `DistributionCounterexamples.lean`,
  `DistributionCLT.lean`.
-/

public section

namespace Papers.arxiv_2503_00492

open scoped Topology NNReal ENNReal RealInnerProductSpace
open MeasureTheory ProbabilityTheory Complex Filter

private lemma integrable_and_integral_exp_mul_norm_sq_sub_mean_le
    {N : ℕ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {Y : Fin N → ℝ → EuclideanSpace ℝ (Fin 2)} {b : Fin N → ℝ}
    (hb : ∀ j, 0 ≤ b j) (hY_cont : ∀ j, Continuous (Y j))
    (hY_bd : ∀ j x, ‖Y j x‖ ≤ b j)
    {s : ℝ} (hs0 : 0 ≤ s) (hsv : 2 * s * (∑ j, b j ^ 2) < 1) :
    Integrable (fun x : Fin N → ℝ ↦ Real.exp (s * ‖∑ j, (Y j (x j) - ∫ y, Y j y ∂μ)‖ ^ 2))
      (Measure.pi fun _ : Fin N ↦ μ) ∧
    ∫ x : Fin N → ℝ, Real.exp (s * ‖∑ j, (Y j (x j) - ∫ y, Y j y ∂μ)‖ ^ 2)
        ∂(Measure.pi fun _ : Fin N ↦ μ) ≤
      (1 - 2 * s * (∑ j, b j ^ 2))⁻¹ := by
  let P : Measure (Fin N → ℝ) := Measure.pi fun _ : Fin N ↦ μ
  let V : ℝ := ∑ j : Fin N, b j ^ 2
  have hV_nn : 0 ≤ V := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let Y' : Fin N → ℝ → EuclideanSpace ℝ (Fin 2) := fun j y ↦ Y j y - ∫ z, Y j z ∂μ
  have hY'_cont (j : Fin N) : Continuous (Y' j) := (hY_cont j).sub continuous_const
  have hY'_bd (j : Fin N) (y : ℝ) : ‖Y' j y‖ ≤ 2 * b j := by
    have hint_y : Integrable (Y j) μ :=
      Integrable.of_bound (hY_cont j).aestronglyMeasurable (b j) (.of_forall (hY_bd j))
    have hmean_bd : ‖∫ z, Y j z ∂μ‖ ≤ b j :=
      (norm_integral_le_integral_norm _).trans
        ((integral_mono hint_y.norm (integrable_const _) (hY_bd j)).trans_eq (by simp))
    calc ‖Y j y - ∫ z, Y j z ∂μ‖ ≤ ‖Y j y‖ + ‖∫ z, Y j z ∂μ‖ := norm_sub_le _ _
      _ ≤ b j + b j := add_le_add (hY_bd j y) hmean_bd
      _ = 2 * b j := by ring
  have hsubg : ∀ u : EuclideanSpace ℝ (Fin 2),
      ∫ x : Fin N → ℝ, Real.exp (√(2 * s) * ⟪∑ j, Y' j (x j), u⟫) ∂P ≤
        Real.exp (s * V * ‖u‖ ^ 2) := by
    intro u
    let c : Fin N → ℝ≥0 := fun j ↦ ⟨b j * ‖u‖, mul_nonneg (hb j) (norm_nonneg u)⟩
    have hcoord (j : Fin N) :
        HasSubgaussianMGF (fun x : Fin N → ℝ ↦ ⟪Y' j (x j), u⟫) (c j ^ 2) P := by
      have hm : AEMeasurable (fun x : Fin N → ℝ ↦ ⟪Y j (x j), u⟫) P :=
        ((continuous_id.inner continuous_const).comp
          ((hY_cont j).comp (continuous_apply j))).aemeasurable
      have hIcc : ∀ᵐ x ∂P, ⟪Y j (x j), u⟫ ∈ Set.Icc (-(b j * ‖u‖)) (b j * ‖u‖) :=
        .of_forall fun x ↦ abs_le.mp <|
          (abs_real_inner_le_norm (Y j (x j)) u).trans
            (mul_le_mul_of_nonneg_right (hY_bd j (x j)) (norm_nonneg u))
      have hsub := hasSubgaussianMGF_of_mem_Icc hm hIcc
      have hnn : ‖b j * ‖u‖ - -(b j * ‖u‖)‖₊ / 2 = c j := by
        apply NNReal.coe_injective
        rw [NNReal.coe_div, NNReal.coe_ofNat, coe_nnNorm, sub_neg_eq_add, ← two_mul,
          Real.norm_of_nonneg (mul_nonneg zero_le_two (mul_nonneg (hb j) (norm_nonneg u)))]
        change 2 * (b j * ‖u‖) / 2 = b j * ‖u‖
        ring
      rw [hnn] at hsub
      have hmean_eq : P[fun x : Fin N → ℝ ↦ ⟪Y j (x j), u⟫] = ⟪∫ z, Y j z ∂μ, u⟫ := by
        have hint_y : Integrable (Y j) μ :=
          Integrable.of_bound (hY_cont j).aestronglyMeasurable (b j) (.of_forall (hY_bd j))
        have hcomp (x : Fin N → ℝ) : ⟪Y j (x j), u⟫ = innerSL ℝ u (Y j (x j)) :=
          (real_inner_comm u (Y j (x j))).trans (innerSL_apply_apply ℝ u (Y j (x j))).symm
        change ∫ x : Fin N → ℝ, ⟪Y j (x j), u⟫ ∂P = _
        simp_rw [hcomp]
        rw [integral_eval_pi j (g := fun y ↦ innerSL ℝ u (Y j y))
            ((innerSL ℝ u).continuous.comp (hY_cont j)),
          (innerSL ℝ u).integral_comp_comm hint_y, innerSL_apply_apply, real_inner_comm]
      refine hsub.congr (.of_forall fun x ↦ ?_)
      simp [Y', hmean_eq, inner_sub_left]
    have hind : iIndepFun (fun (j : Fin N) (x : Fin N → ℝ) ↦ ⟪Y' j (x j), u⟫) P :=
      (iIndepFun_pi (μ := fun _ : Fin N ↦ μ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).comp
        (fun j y ↦ ⟪Y' j y, u⟫) fun j ↦
          ((continuous_id.inner continuous_const).comp (hY'_cont j)).measurable
    have hsum_sub := HasSubgaussianMGF.sum_of_iIndepFun hind (s := Finset.univ) fun j _ ↦ hcoord j
    have hmgf := hsum_sub.mgf_le (√(2 * s))
    simp_rw [mgf] at hmgf
    have heq_fn (x : Fin N → ℝ) : (∑ i, ⟪Y' i (x i), u⟫) = ⟪∑ j, Y' j (x j), u⟫ :=
      (sum_inner Finset.univ (fun j ↦ Y' j (x j)) u).symm
    simp_rw [heq_fn] at hmgf
    refine hmgf.trans_eq ?_
    congr 1
    have hsum_c : ((∑ j : Fin N, c j ^ 2 : ℝ≥0) : ℝ) = V * ‖u‖ ^ 2 := by
      have hc (j : Fin N) : ((c j : ℝ≥0) : ℝ) = b j * ‖u‖ := rfl
      push_cast; simp_rw [hc, mul_pow, ← Finset.sum_mul]; rfl
    rw [hsum_c, Real.sq_sqrt (by positivity)]; ring
  let γ : Measure (ℝ × ℝ) := (gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)
  have hgauss_id (v : EuclideanSpace ℝ (Fin 2)) :
      (∫ w : ℝ × ℝ, Real.exp (√(2 * s) * (w.1 * v 0 + w.2 * v 1)) ∂γ) =
        Real.exp (s * ‖v‖ ^ 2) := by
    have hsplit : (fun w : ℝ × ℝ ↦ Real.exp (√(2 * s) * (w.1 * v 0 + w.2 * v 1))) =
        fun w : ℝ × ℝ ↦ Real.exp ((√(2 * s) * v 0) * w.1) *
          Real.exp ((√(2 * s) * v 1) * w.2) := funext fun w ↦ by rw [← Real.exp_add]; congr 1; ring
    have h1 (c : ℝ) : ∫ z : ℝ, Real.exp (c * z) ∂(gaussianReal (0 : ℝ) 1) =
        Real.exp (c ^ 2 / 2) := by
      simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) c
    dsimp [γ]
    rw [hsplit, integral_prod_mul (f := fun z₁ ↦ Real.exp ((√(2 * s) * v 0) * z₁))
        (g := fun z₂ ↦ Real.exp ((√(2 * s) * v 1) * z₂)),
      h1, h1, ← Real.exp_add]
    congr 1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * s)]; ring
  have hsum_c : Continuous (fun x : Fin N → ℝ ↦ ∑ j : Fin N, Y' j (x j)) := by
    have hterm (j : Fin N) : Continuous (fun x : Fin N → ℝ ↦ Y' j (x j)) :=
      (hY'_cont j).comp (continuous_apply j)
    fun_prop
  have hmeas_F : Measurable (fun p : (Fin N → ℝ) × (ℝ × ℝ) ↦ ENNReal.ofReal (Real.exp (√(2 * s) *
      (p.2.1 * (∑ j, Y' j (p.1 j)) 0 + p.2.2 * (∑ j, Y' j (p.1 j)) 1)))) :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
      (((continuous_fst.comp continuous_snd).mul
        (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp hsum_c).comp continuous_fst)).add
        ((continuous_snd.comp continuous_snd).mul
          (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp hsum_c).comp
            continuous_fst)))))).measurable
  have htonelli :
      (∫⁻ x : Fin N → ℝ, ENNReal.ofReal (Real.exp (s * ‖∑ j, Y' j (x j)‖ ^ 2)) ∂P) ≤
        ENNReal.ofReal ((1 - 2 * s * V)⁻¹) := by
    have hinner (x : Fin N → ℝ) :
        ENNReal.ofReal (Real.exp (s * ‖∑ j, Y' j (x j)‖ ^ 2)) =
          ∫⁻ w : ℝ × ℝ, ENNReal.ofReal (Real.exp (√(2 * s) *
            (w.1 * (∑ j, Y' j (x j)) 0 + w.2 * (∑ j, Y' j (x j)) 1))) ∂γ := by
      have hint_w : Integrable (fun w : ℝ × ℝ ↦
          Real.exp (√(2 * s) * (w.1 * (∑ j, Y' j (x j)) 0 + w.2 * (∑ j, Y' j (x j)) 1))) γ := by
        have hsplit : (fun w : ℝ × ℝ ↦
            Real.exp (√(2 * s) * (w.1 * (∑ j, Y' j (x j)) 0 + w.2 * (∑ j, Y' j (x j)) 1))) =
            fun w : ℝ × ℝ ↦ Real.exp ((√(2 * s) * (∑ j, Y' j (x j)) 0) * w.1) *
              Real.exp ((√(2 * s) * (∑ j, Y' j (x j)) 1) * w.2) :=
          funext fun w ↦ by rw [← Real.exp_add]; congr 1; ring
        rw [hsplit]
        exact (integrable_exp_mul_gaussianReal _).mul_prod (integrable_exp_mul_gaussianReal _)
      rw [← hgauss_id (∑ j, Y' j (x j)),
        ofReal_integral_eq_lintegral_ofReal hint_w (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    simp_rw [hinner]
    rw [lintegral_lintegral_swap hmeas_F.aemeasurable]
    have hbound_w (w : ℝ × ℝ) :
        (∫⁻ x : Fin N → ℝ, ENNReal.ofReal (Real.exp (√(2 * s) *
            (w.1 * (∑ j, Y' j (x j)) 0 + w.2 * (∑ j, Y' j (x j)) 1))) ∂P) ≤
          ENNReal.ofReal (Real.exp (s * V * w.1 ^ 2) * Real.exp (s * V * w.2 ^ 2)) := by
      let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w.1, w.2]
      have hdot (x : Fin N → ℝ) :
          w.1 * (∑ j, Y' j (x j)) 0 + w.2 * (∑ j, Y' j (x j)) 1 = ⟪∑ j, Y' j (x j), u⟫ := by
        simp [u, PiLp.inner_apply, Fin.sum_univ_two]
      have hu_norm : ‖u‖ ^ 2 = w.1 ^ 2 + w.2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u, Real.norm_eq_abs, sq_abs]
      have hint_x : Integrable (fun x : Fin N → ℝ ↦
          Real.exp (√(2 * s) * ⟪∑ j, Y' j (x j), u⟫)) P := by
        refine Integrable.of_bound (Continuous.aestronglyMeasurable (Real.continuous_exp.comp
          (continuous_const.mul (hsum_c.inner continuous_const))))
          (Real.exp (√(2 * s) * ((∑ j : Fin N, 2 * b j) * ‖u‖))) (.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
        exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ hY'_bd j (x j)))
          (norm_nonneg u))
      simp_rw [hdot]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ((hsubg u).trans_eq ?_)
      rw [hu_norm, ← Real.exp_add]; congr 1; ring
    refine (lintegral_mono hbound_w).trans ?_
    have hcond : 2 * (s * V) * 1 < 1 := by linarith
    have hint1 : Integrable (fun z : ℝ ↦ Real.exp ((s * V) * (1 * z ^ 2)))
        (gaussianReal (0 : ℝ) 1) := by
      have hmem := (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff 1 (s * V)).mpr
        hcond
      simpa [integrableExpSet] using hmem
    have hmgf1 : ∫ z : ℝ, Real.exp ((s * V) * z ^ 2) ∂(gaussianReal (0 : ℝ) 1) =
        (1 - 2 * (s * V)) ^ (-(1 / 2 : ℝ)) := by
      simpa [mgf, neg_div] using
        TauCeti.Probability.mgf_mul_sq_gaussianReal (w := (1 : ℝ)) (t := s * V) hcond
    have hint_prod : Integrable (fun w : ℝ × ℝ ↦
        Real.exp (s * V * w.1 ^ 2) * Real.exp (s * V * w.2 ^ 2)) γ := by
      simpa [one_mul] using hint1.mul_prod hint1
    rw [← ofReal_integral_eq_lintegral_ofReal hint_prod (.of_forall fun _ ↦ by positivity)]
    dsimp [γ]
    rw [integral_prod_mul (f := fun z ↦ Real.exp (s * V * z ^ 2))
        (g := fun z ↦ Real.exp (s * V * z ^ 2)),
      hmgf1, ← Real.rpow_add (by linarith)]
    norm_num [Real.rpow_neg_one, mul_assoc]
  have hint_res : Integrable (fun x : Fin N → ℝ ↦ Real.exp (s * ‖∑ j, Y' j (x j)‖ ^ 2)) P := by
    refine ⟨(Real.continuous_exp.comp
      (continuous_const.mul (hsum_c.norm.pow 2))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact htonelli.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_res, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (inv_nonneg.mpr (by linarith)),
    ofReal_integral_eq_lintegral_ofReal hint_res (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact htonelli

private lemma norm_add_sq_le_one_add_mul {a b δ : ℝ} (hδ : 0 < δ) :
    (a + b) ^ 2 ≤ (1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 := by
  have h0 : 0 ≤ δ * ((1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 - (a + b) ^ 2) := by
    have heq : δ * ((1 + δ) * a ^ 2 + (1 + δ⁻¹) * b ^ 2 - (a + b) ^ 2) = (δ * a - b) ^ 2 := by
      field_simp [hδ.ne']; ring
    rw [heq]; exact sq_nonneg _
  nlinarith

private lemma exists_phase_inner_toEuclideanTwo (w : ℂ) (u : EuclideanSpace ℝ (Fin 2)) :
    ∃ ψ : ℝ, ∀ θ : ℝ,
      ⟪toEuclideanTwo (w * Complex.exp ((θ : ℂ) * Complex.I)), u⟫ =
        ‖w‖ * ‖u‖ * Real.cos (θ - ψ) := by
  let z : ℂ := ⟨w.re * u 0 + w.im * u 1, w.re * u 1 - w.im * u 0⟩
  have hnorm_sq : ‖z‖ ^ 2 = (‖w‖ * ‖u‖) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, mul_pow,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two]
    dsimp [z]
    simp only [sq_abs]
    ring
  have hnorm : ‖z‖ = ‖w‖ * ‖u‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hnorm_sq
  have hid (ψ : ℝ) (hcos : z.re = ‖z‖ * Real.cos ψ) (hsin : z.im = ‖z‖ * Real.sin ψ) (θ : ℝ) :
      ⟪toEuclideanTwo (w * Complex.exp ((θ : ℂ) * Complex.I)), u⟫ =
        ‖w‖ * ‖u‖ * Real.cos (θ - ψ) := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [toEuclideanTwo_apply_zero, toEuclideanTwo_apply_one, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add,
      RCLike.inner_apply, conj_trivial]
    calc u 0 * (w.re * Real.cos θ - w.im * Real.sin θ) +
          u 1 * (w.re * Real.sin θ + w.im * Real.cos θ)
        = z.re * Real.cos θ + z.im * Real.sin θ := by dsimp [z]; ring
      _ = ‖z‖ * (Real.cos θ * Real.cos ψ + Real.sin θ * Real.sin ψ) := by
            rw [hcos, hsin]; ring
      _ = ‖w‖ * ‖u‖ * Real.cos (θ - ψ) := by rw [hnorm, Real.cos_sub]
  by_cases hz : z = 0
  · refine ⟨0, fun θ ↦ hid 0 ?_ ?_ θ⟩
    · simp [hz]
    · simp [hz]
  · refine ⟨z.arg, fun θ ↦ hid z.arg ?_ ?_ θ⟩
    · rw [Complex.cos_arg hz, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
    · rw [Complex.sin_arg, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]

private lemma integrable_and_integral_exp_mul_norm_sq_asymptotic_le
    {p : ℝ → ℝ} {a : ℝ} (hp : IsSymmetricSamplingPDF p a)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {N : ℕ} (c : Fin N → ℂ) (hc : ∑ j : Fin N, ‖c j‖ ^ 2 = 1)
    {ω : ℝ} (hω : (integral_exp_cos_samplingPDF_le hp hδ0 hδ1).choose ≤ |ω|)
    {s : ℝ} (hs0 : 0 ≤ s) (hs_lt : (1 + 2 * δ) * s < 1) :
    let μ := volume.withDensity fun x ↦ ENNReal.ofReal (p x)
    let P : Measure (Fin N → ℝ) := Measure.pi fun _ ↦ μ
    let V : (Fin N → ℝ) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      toEuclideanTwo (∑ j : Fin N, c j *
        Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (x j : ℂ)))
    Integrable (fun x : Fin N → ℝ ↦ Real.exp (s * ‖V x‖ ^ 2)) P ∧
    ∫ x : Fin N → ℝ, Real.exp (s * ‖V x‖ ^ 2) ∂P ≤
      Real.exp (((∑ j : Fin N, ‖c j‖) * |samplingCharFun p ω|) ^ 2 / δ) *
        (1 - (1 + 2 * δ) * s)⁻¹ := by
  intro μ P V
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_samplingPDF hp
  have hP : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let Ω₀ := (integral_exp_cos_samplingPDF_le hp hδ0 hδ1).choose
  have hcos_exp := (integral_exp_cos_samplingPDF_le hp hδ0 hδ1).choose_spec ω hω
  let M_mean : ℝ := (∑ j : Fin N, ‖c j‖) * |samplingCharFun p ω|
  let Y : Fin N → ℝ → EuclideanSpace ℝ (Fin 2) := fun j y ↦
    toEuclideanTwo (c j * Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (y : ℂ)))
  have hY_cont (j : Fin N) : Continuous (Y j) := continuous_toEuclideanTwo.comp (by fun_prop)
  have hY_bd (j : Fin N) (y : ℝ) : ‖Y j y‖ = ‖c j‖ := by
    dsimp [Y]
    rw [norm_toEuclideanTwo, norm_mul,
      show 2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (y : ℂ) =
        ((2 * Real.pi * ω * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hV_sum (x : Fin N → ℝ) : V x = ∑ j : Fin N, Y j (x j) := by
    dsimp [V, Y]; rw [toEuclideanTwo_sum]
  have hV_cont : Continuous V := continuous_toEuclideanTwo.comp (by fun_prop)
  let γ : Measure (ℝ × ℝ) := (gaussianReal (0 : ℝ) 1).prod (gaussianReal (0 : ℝ) 1)
  have hgauss_id (v : EuclideanSpace ℝ (Fin 2)) :
      (∫ w : ℝ × ℝ, Real.exp (√(2 * s) * (w.1 * v 0 + w.2 * v 1)) ∂γ) =
        Real.exp (s * ‖v‖ ^ 2) := by
    have hsplit : (fun w : ℝ × ℝ ↦ Real.exp (√(2 * s) * (w.1 * v 0 + w.2 * v 1))) =
        fun w : ℝ × ℝ ↦ Real.exp ((√(2 * s) * v 0) * w.1) *
          Real.exp ((√(2 * s) * v 1) * w.2) :=
      funext fun w ↦ by rw [← Real.exp_add]; congr 1; ring
    have h1 (t : ℝ) : ∫ z : ℝ, Real.exp (t * z) ∂(gaussianReal (0 : ℝ) 1) =
        Real.exp (t ^ 2 / 2) := by
      simpa [mgf] using congrFun (mgf_fun_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0))) t
    dsimp [γ]
    rw [hsplit, integral_prod_mul (f := fun z₁ ↦ Real.exp ((√(2 * s) * v 0) * z₁))
        (g := fun z₂ ↦ Real.exp ((√(2 * s) * v 1) * z₂)),
      h1, h1, ← Real.exp_add]
    congr 1
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * s)]; ring
  have hmeas_F : Measurable (fun q : (Fin N → ℝ) × (ℝ × ℝ) ↦ ENNReal.ofReal (Real.exp (√(2 * s) *
      (q.2.1 * V q.1 0 + q.2.2 * V q.1 1)))) :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul
      (((continuous_fst.comp continuous_snd).mul
        (((EuclideanSpace.proj (0 : Fin 2)).continuous.comp hV_cont).comp continuous_fst)).add
        ((continuous_snd.comp continuous_snd).mul
          (((EuclideanSpace.proj (1 : Fin 2)).continuous.comp hV_cont).comp
            continuous_fst)))))).measurable
  have htonelli :
      (∫⁻ x : Fin N → ℝ, ENNReal.ofReal (Real.exp (s * ‖V x‖ ^ 2)) ∂P) ≤
        ENNReal.ofReal (Real.exp (M_mean ^ 2 / δ) * (1 - (1 + 2 * δ) * s)⁻¹) := by
    have hinner (x : Fin N → ℝ) :
        ENNReal.ofReal (Real.exp (s * ‖V x‖ ^ 2)) =
          ∫⁻ w : ℝ × ℝ, ENNReal.ofReal (Real.exp (√(2 * s) *
            (w.1 * V x 0 + w.2 * V x 1))) ∂γ := by
      have hint_w : Integrable (fun w : ℝ × ℝ ↦
          Real.exp (√(2 * s) * (w.1 * V x 0 + w.2 * V x 1))) γ := by
        have hsplit : (fun w : ℝ × ℝ ↦ Real.exp (√(2 * s) * (w.1 * V x 0 + w.2 * V x 1))) =
            fun w : ℝ × ℝ ↦ Real.exp ((√(2 * s) * V x 0) * w.1) *
              Real.exp ((√(2 * s) * V x 1) * w.2) :=
          funext fun w ↦ by rw [← Real.exp_add]; congr 1; ring
        rw [hsplit]
        exact (integrable_exp_mul_gaussianReal _).mul_prod (integrable_exp_mul_gaussianReal _)
      rw [← hgauss_id (V x),
        ofReal_integral_eq_lintegral_ofReal hint_w (.of_forall fun _ ↦ (Real.exp_pos _).le)]
    simp_rw [hinner]
    rw [lintegral_lintegral_swap hmeas_F.aemeasurable]
    have hbound_w (w : ℝ × ℝ) :
        (∫⁻ x : Fin N → ℝ, ENNReal.ofReal (Real.exp (√(2 * s) *
            (w.1 * V x 0 + w.2 * V x 1))) ∂P) ≤
          ENNReal.ofReal (Real.exp (M_mean ^ 2 / δ) *
            (Real.exp (((1 + 2 * δ) * s / 2) * w.1 ^ 2) *
              Real.exp (((1 + 2 * δ) * s / 2) * w.2 ^ 2))) := by
      let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![w.1, w.2]
      have hu_norm : ‖u‖ ^ 2 = w.1 ^ 2 + w.2 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [u, Real.norm_eq_abs, sq_abs]
      have hdot (x : Fin N → ℝ) :
          w.1 * V x 0 + w.2 * V x 1 = ∑ j : Fin N, ⟪Y j (x j), u⟫ := by
        have h1 : w.1 * V x 0 + w.2 * V x 1 = ⟪V x, u⟫ := by
          simp [u, PiLp.inner_apply, Fin.sum_univ_two]
        rw [h1, hV_sum, sum_inner]
      have hprod_pt (x : Fin N → ℝ) :
          Real.exp (√(2 * s) * (w.1 * V x 0 + w.2 * V x 1)) =
            ∏ j : Fin N, Real.exp (√(2 * s) * ⟪Y j (x j), u⟫) := by
        rw [hdot, Finset.mul_sum, Real.exp_sum]
      have hint_x : Integrable (fun x : Fin N → ℝ ↦
          Real.exp (√(2 * s) * (w.1 * V x 0 + w.2 * V x 1))) P := by
        refine Integrable.of_bound (Continuous.aestronglyMeasurable (Real.continuous_exp.comp
          (continuous_const.mul ((continuous_const.mul
            ((EuclideanSpace.proj (0 : Fin 2)).continuous.comp hV_cont)).add
            (continuous_const.mul
              ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp hV_cont))))))
          (Real.exp (√(2 * s) * ((∑ j : Fin N, ‖c j‖) * ‖u‖))) (.of_forall fun x ↦ ?_)
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
        rw [show w.1 * V x 0 + w.2 * V x 1 = ⟪V x, u⟫ by
          simp [u, PiLp.inner_apply, Fin.sum_univ_two]]
        refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg u))
        rw [hV_sum]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (hY_bd j (x j)).le)
      have hprod_int : ∫ x : Fin N → ℝ, (∏ j : Fin N, Real.exp (√(2 * s) * ⟪Y j (x j), u⟫)) ∂P =
          ∏ j : Fin N, ∫ y : ℝ, Real.exp (√(2 * s) * ⟪Y j y, u⟫) ∂μ :=
        integral_fintype_prod_eq_prod (fun j y ↦ Real.exp (√(2 * s) * ⟪Y j y, u⟫))
      have hj_le (j : Fin N) :
          ∫ y : ℝ, Real.exp (√(2 * s) * ⟪Y j y, u⟫) ∂μ ≤
            Real.exp (√(2 * s) * ‖c j‖ * ‖u‖ * |samplingCharFun p ω| +
              ((1 + δ) / 4) * (2 * s * ‖c j‖ ^ 2 * ‖u‖ ^ 2)) := by
        obtain ⟨ψ, hψ⟩ := exists_phase_inner_toEuclideanTwo (c j) u
        have heq_y : (fun y : ℝ ↦ Real.exp (√(2 * s) * ⟪Y j y, u⟫)) = fun y : ℝ ↦
            Real.exp ((√(2 * s) * ‖c j‖ * ‖u‖) * Real.cos (2 * Real.pi * ω * y - ψ)) := by
          ext y; dsimp [Y]
          rw [show 2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (y : ℂ) =
              ((2 * Real.pi * ω * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
            hψ (2 * Real.pi * ω * y)]
          congr 1; ring
        rw [heq_y]
        refine (hcos_exp (√(2 * s) * ‖c j‖ * ‖u‖) (by positivity) ψ).trans_eq ?_
        congr 1; rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      have hprod_le : (∏ j : Fin N, ∫ y : ℝ, Real.exp (√(2 * s) * ⟪Y j y, u⟫) ∂μ) ≤
          Real.exp (M_mean ^ 2 / δ) *
            (Real.exp (((1 + 2 * δ) * s / 2) * w.1 ^ 2) *
              Real.exp (((1 + 2 * δ) * s / 2) * w.2 ^ 2)) := by
        have h0 (j : Fin N) : 0 ≤ ∫ y : ℝ, Real.exp (√(2 * s) * ⟪Y j y, u⟫) ∂μ :=
          integral_nonneg fun _ ↦ (Real.exp_pos _).le
        calc ∏ j : Fin N, ∫ y : ℝ, Real.exp (√(2 * s) * ⟪Y j y, u⟫) ∂μ
            ≤ ∏ j : Fin N, Real.exp (√(2 * s) * ‖c j‖ * ‖u‖ * |samplingCharFun p ω| +
                ((1 + δ) / 4) * (2 * s * ‖c j‖ ^ 2 * ‖u‖ ^ 2)) := by
                gcongr with j; exact hj_le j
          _ = Real.exp (∑ j : Fin N, (√(2 * s) * ‖c j‖ * ‖u‖ * |samplingCharFun p ω| +
                ((1 + δ) / 4) * (2 * s * ‖c j‖ ^ 2 * ‖u‖ ^ 2))) := (Real.exp_sum _ _).symm
          _ = Real.exp (√(2 * s) * M_mean * ‖u‖ + ((1 + δ) * s / 2) * ‖u‖ ^ 2) := by
                congr 1
                rw [Finset.sum_add_distrib]
                have h1 : ∑ j : Fin N, √(2 * s) * ‖c j‖ * ‖u‖ * |samplingCharFun p ω| =
                    √(2 * s) * M_mean * ‖u‖ := by
                  dsimp [M_mean]
                  rw [show √(2 * s) * ((∑ j : Fin N, ‖c j‖) * |samplingCharFun p ω|) * ‖u‖ =
                      (√(2 * s) * ‖u‖ * |samplingCharFun p ω|) * ∑ j : Fin N, ‖c j‖ by ring,
                    Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ ↦ by ring
                have h2 : ∑ j : Fin N, ((1 + δ) / 4) * (2 * s * ‖c j‖ ^ 2 * ‖u‖ ^ 2) =
                    ((1 + δ) * s / 2) * ‖u‖ ^ 2 := by
                  rw [show ∑ j : Fin N, ((1 + δ) / 4) * (2 * s * ‖c j‖ ^ 2 * ‖u‖ ^ 2) =
                      ((1 + δ) / 4 * (2 * s * ‖u‖ ^ 2)) * ∑ j : Fin N, ‖c j‖ ^ 2 by
                        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
                    hc, mul_one]; ring
                rw [h1, h2]
          _ ≤ Real.exp (M_mean ^ 2 / δ + ((1 + 2 * δ) * s / 2) * ‖u‖ ^ 2) := by
                refine Real.exp_le_exp.mpr ?_
                have hyoung : √(2 * s) * M_mean * ‖u‖ ≤
                    (δ * s / 2) * ‖u‖ ^ 2 + M_mean ^ 2 / δ := by
                  have hsq : 0 ≤ (√(δ * s / 2) * ‖u‖ - M_mean / √δ) ^ 2 := sq_nonneg _
                  have hcross : 2 * (√(δ * s / 2) * ‖u‖) * (M_mean / √δ) =
                      √(2 * s) * M_mean * ‖u‖ := by
                    have hmul_rt : 2 * √(δ * s / 2) / √δ = √(2 * s) := by
                      refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
                      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hδ0.le,
                        Real.sq_sqrt (by positivity)]
                      field_simp [hδ0.ne']
                    calc 2 * (√(δ * s / 2) * ‖u‖) * (M_mean / √δ)
                        = (2 * √(δ * s / 2) / √δ) * M_mean * ‖u‖ := by ring
                      _ = √(2 * s) * M_mean * ‖u‖ := by rw [hmul_rt]
                  rw [sub_sq, mul_pow, div_pow, Real.sq_sqrt (by positivity),
                    Real.sq_sqrt hδ0.le] at hsq
                  linarith
                linarith
          _ = Real.exp (M_mean ^ 2 / δ) *
                (Real.exp (((1 + 2 * δ) * s / 2) * w.1 ^ 2) *
                  Real.exp (((1 + 2 * δ) * s / 2) * w.2 ^ 2)) := by
                rw [hu_norm, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      rw [← ofReal_integral_eq_lintegral_ofReal hint_x (.of_forall fun _ ↦ (Real.exp_pos _).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      simp_rw [hprod_pt, hprod_int]
      exact hprod_le
    refine (lintegral_mono hbound_w).trans ?_
    have hcond : 2 * ((1 + 2 * δ) * s / 2) * 1 < 1 := by linarith
    have hint1 : Integrable (fun z : ℝ ↦ Real.exp (((1 + 2 * δ) * s / 2) * (1 * z ^ 2)))
        (gaussianReal (0 : ℝ) 1) := by
      have hmem := (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff 1
        ((1 + 2 * δ) * s / 2)).mpr hcond
      simpa [integrableExpSet] using hmem
    have hmgf1 : ∫ z : ℝ, Real.exp (((1 + 2 * δ) * s / 2) * z ^ 2) ∂(gaussianReal (0 : ℝ) 1) =
        (1 - (1 + 2 * δ) * s) ^ (-(1 / 2 : ℝ)) := by
      simpa [mgf, neg_div, show 2 * ((1 + 2 * δ) * s / 2) = (1 + 2 * δ) * s by ring] using
        TauCeti.Probability.mgf_mul_sq_gaussianReal (w := (1 : ℝ)) (t := (1 + 2 * δ) * s / 2)
          hcond
    have hint_prod : Integrable (fun w : ℝ × ℝ ↦ Real.exp (M_mean ^ 2 / δ) *
        (Real.exp (((1 + 2 * δ) * s / 2) * w.1 ^ 2) *
          Real.exp (((1 + 2 * δ) * s / 2) * w.2 ^ 2))) γ := by
      simpa [one_mul] using (hint1.mul_prod hint1).const_mul (Real.exp (M_mean ^ 2 / δ))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_prod (.of_forall fun _ ↦ by positivity)]
    dsimp [γ]
    rw [integral_const_mul, integral_prod_mul
        (f := fun z ↦ Real.exp (((1 + 2 * δ) * s / 2) * z ^ 2))
        (g := fun z ↦ Real.exp (((1 + 2 * δ) * s / 2) * z ^ 2)),
      hmgf1, ← Real.rpow_add (by linarith)]
    norm_num [Real.rpow_neg_one]
  have hint_res : Integrable (fun x : Fin N → ℝ ↦ Real.exp (s * ‖V x‖ ^ 2)) P := by
    refine ⟨(Real.continuous_exp.comp
      (continuous_const.mul (hV_cont.norm.pow 2))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact htonelli.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_res, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr (by linarith))),
    ofReal_integral_eq_lintegral_ofReal hint_res (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  exact htonelli

/-- Repaired standardized MGF convergence for all `t < 1`: under the hypotheses of
`lemma_dist_clt`, the MGF of `‖α_n‖₂⁻² |H_{α_n}(ω_n)|²` converges to `(1 - t)⁻¹`. -/
theorem lemma_dist_mgf {p : ℝ → ℝ} {a : ℝ} (hp : IsSymmetricSamplingPDF p a)
    {k : ℕ → ℕ} {α : (n : ℕ) → Fin (k n) → ℂ} {ω : ℕ → ℝ}
    (hnorm_pos : ∀ n, 0 < ∑ j : Fin (k n), ‖α n j‖ ^ 2)
    (hlyap : Tendsto (fun n ↦ (∑ j : Fin (k n), ‖α n j‖ ^ 2) ^ (-(3 / 2 : ℝ)) *
      ∑ j : Fin (k n), ‖α n j‖ ^ 3) atTop (𝓝 0))
    (hω : Tendsto (fun n ↦ |ω n|) atTop atTop)
    (hmean : Tendsto (fun n ↦ (√(∑ j : Fin (k n), ‖α n j‖ ^ 2))⁻¹ *
      (∑ j : Fin (k n), ‖α n j‖) * |samplingCharFun p (ω n)|) atTop (𝓝 0))
    {t : ℝ} (ht : t < 1) :
    Tendsto (fun n ↦ ∫ x : Fin (k n) → ℝ,
      Real.exp (t * (∑ j : Fin (k n), ‖α n j‖ ^ 2)⁻¹ *
        ‖weightedFourierSumPos (k n) x (α n) (ω n)‖ ^ 2)
      ∂(Measure.pi fun _ : Fin (k n) ↦
        volume.withDensity fun y ↦ ENNReal.ofReal (p y)))
      atTop (𝓝 ((1 - t)⁻¹)) := by
  let μ := volume.withDensity fun y ↦ ENNReal.ofReal (p y)
  have : IsProbabilityMeasure μ := isProbabilityMeasure_samplingPDF hp
  let P : (n : ℕ) → Measure (Fin (k n) → ℝ) := fun n ↦ Measure.pi fun _ ↦ μ
  let s2 : ℕ → ℝ := fun n ↦ ∑ j : Fin (k n), ‖α n j‖ ^ 2
  let Z : (n : ℕ) → (Fin (k n) → ℝ) → EuclideanSpace ℝ (Fin 2) := fun n x ↦
    toEuclideanTwo ((√(s2 n) : ℂ)⁻¹ * weightedFourierSumPos (k n) x (α n) (ω n))
  have hZ_cont (n : ℕ) : Continuous (Z n) :=
    continuous_toEuclideanTwo.comp (continuous_const.mul (by
      simp_rw [weightedFourierSumPos_def]; fun_prop))
  let γ₂ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian 0 ((1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hclt := lemma_dist_clt hp hnorm_pos hlyap hω hmean
  have hZ_norm (n : ℕ) (x : Fin (k n) → ℝ) :
      Real.exp (t * ‖Z n x‖ ^ 2) =
        Real.exp (t * (s2 n)⁻¹ * ‖weightedFourierSumPos (k n) x (α n) (ω n)‖ ^ 2) := by
    congr 1; dsimp [Z]
    rw [norm_toEuclideanTwo, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
      Real.sq_sqrt (hnorm_pos n).le]; ring
  change Tendsto (fun n ↦ ∫ x, Real.exp (t * (s2 n)⁻¹ *
    ‖weightedFourierSumPos (k n) x (α n) (ω n)‖ ^ 2) ∂P n) atTop (𝓝 ((1 - t)⁻¹))
  simp_rw [← hZ_norm]
  have hγ_val : ∫ z : EuclideanSpace ℝ (Fin 2), Real.exp (t * ‖z‖ ^ 2) ∂γ₂ = (1 - t)⁻¹ := by
    simpa [γ₂] using mgf_norm_sq_multivariateGaussian_two_smul (v := 1) (t := t)
      zero_le_one (by linarith)
  rw [← hγ_val]
  rcases le_or_gt t 0 with ht0 | ht_pos
  · let F : BoundedContinuousFunction (EuclideanSpace ℝ (Fin 2)) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ Real.exp (t * ‖z‖ ^ 2))
        (by fun_prop) 1 fun z ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg ht0 (sq_nonneg _)
    have hlim := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      hclt.forall_aemeasurable aemeasurable_id).mp hclt F
    dsimp only [F] at hlim
    exact hlim
  · let s : ℝ := (t + 1) / 2
    have hts : t < s := by dsimp [s]; linarith
    have hs1 : s < 1 := by dsimp [s]; linarith
    let δ : ℝ := min (1 / 2) ((1 - s) / (4 * s))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have hδ_le1 : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
    have hδ_bound : (1 + 2 * δ) * s < 1 := by
      have h2δs : 2 * δ * s ≤ (1 - s) / 2 := by
        have h1 : δ ≤ (1 - s) / (4 * s) := min_le_right _ _
        calc 2 * δ * s = (2 * s) * δ := by ring
          _ ≤ (2 * s) * ((1 - s) / (4 * s)) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (1 - s) / 2 := by field_simp [show s ≠ 0 by linarith]; ring
      linarith
    let B : ℝ := Real.exp (1 / δ) * (1 - (1 + 2 * δ) * s)⁻¹
    have hB_pos : 0 < B := mul_pos (Real.exp_pos _) (inv_pos.mpr (by linarith))
    have hunif_s : ∃ N₀ : ℕ, ∀ n ≥ N₀,
        Integrable (fun x ↦ Real.exp (s * ‖Z n x‖ ^ 2)) (P n) ∧
        ∫ x, Real.exp (s * ‖Z n x‖ ^ 2) ∂(P n) ≤ B := by
      let Ω₀ := (integral_exp_cos_samplingPDF_le hp hδ_pos hδ_le1).choose
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
        ((hmean.eventually (gt_mem_nhds zero_lt_one)).and
          (hω.eventually (eventually_ge_atTop Ω₀)))
      refine ⟨N₀, fun n hn ↦ ?_⟩
      obtain ⟨hmean_n, hω_n⟩ := hN₀ n hn
      let c : Fin (k n) → ℂ := fun j ↦ (√(s2 n) : ℂ)⁻¹ * α n j
      have hc_sq : ∑ j : Fin (k n), ‖c j‖ ^ 2 = 1 := by
        have hterm (j : Fin (k n)) : ‖c j‖ ^ 2 = (s2 n)⁻¹ * ‖α n j‖ ^ 2 := by
          dsimp [c]
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            mul_pow, inv_pow, Real.sq_sqrt (hnorm_pos n).le]
        simp_rw [hterm, ← Finset.mul_sum]
        exact inv_mul_cancel₀ (hnorm_pos n).ne'
      have hc_mean : (∑ j : Fin (k n), ‖c j‖) * |samplingCharFun p (ω n)| ≤ 1 := by
        have hterm (j : Fin (k n)) : ‖c j‖ = (√(s2 n))⁻¹ * ‖α n j‖ := by
          dsimp [c]
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        simp_rw [hterm, ← Finset.mul_sum]
        exact hmean_n.le
      obtain ⟨hint_v, hbd_v⟩ := integrable_and_integral_exp_mul_norm_sq_asymptotic_le hp
        hδ_pos hδ_le1 c hc_sq hω_n (by linarith : 0 ≤ s) hδ_bound
      have hZ_eq : (fun x : Fin (k n) → ℝ ↦ toEuclideanTwo (∑ j : Fin (k n), c j *
          Complex.exp (2 * Real.pi * Complex.I * (ω n : ℂ) * (x j : ℂ)))) = Z n := by
        funext x; dsimp [Z, c]
        rw [weightedFourierSumPos_def, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hZ_eq] at hint_v hbd_v
      refine ⟨hint_v, hbd_v.trans ?_⟩
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (inv_nonneg.mpr (by linarith))
      refine div_le_div_of_nonneg_right ?_ hδ_pos.le
      exact pow_le_one₀ (mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (abs_nonneg _))
        hc_mean
    obtain ⟨N₀, hN₀⟩ := hunif_s
    have hγ_s_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (s * ‖z‖ ^ 2)) γ₂ :=
      (mgf_norm_sq_multivariateGaussian (Matrix.PosSemidef.one.smul (by norm_num))
        (by
          have hmat : (1 : Matrix (Fin 2) (Fin 2) ℝ) - (2 * s) • ((1 / 2 : ℝ) •
              (1 : Matrix (Fin 2) (Fin 2) ℝ)) = Matrix.diagonal (fun _ ↦ 1 - s) := by
            ext i j; by_cases hij : i = j <;> simp [hij]; ring
          rw [hmat, Matrix.posDef_diagonal_iff]; exact fun _ ↦ by linarith)).1
    have hγ_s_val : ∫ z : EuclideanSpace ℝ (Fin 2), Real.exp (s * ‖z‖ ^ 2) ∂γ₂ = (1 - s)⁻¹ := by
      simpa [γ₂] using mgf_norm_sq_multivariateGaussian_two_smul (v := 1) (t := s)
        zero_le_one (by linarith)
    have hγ_t_int : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (t * ‖z‖ ^ 2)) γ₂ :=
      (mgf_norm_sq_multivariateGaussian (Matrix.PosSemidef.one.smul (by norm_num))
        (by
          have hmat : (1 : Matrix (Fin 2) (Fin 2) ℝ) - (2 * t) • ((1 / 2 : ℝ) •
              (1 : Matrix (Fin 2) (Fin 2) ℝ)) = Matrix.diagonal (fun _ ↦ 1 - t) := by
            ext i j; by_cases hij : i = j <;> simp [hij]; ring
          rw [hmat, Matrix.posDef_diagonal_iff]; exact fun _ ↦ by linarith)).1
    rw [Metric.tendsto_nhds]
    intro ε hε
    let α_exp : ℝ := s / t - 1
    have hα_pos : 0 < α_exp := sub_pos.mpr ((one_lt_div ht_pos).mpr hts)
    have hlim_M : Tendsto (fun M : ℝ ↦ M ^ (-α_exp) * (B + (1 - s)⁻¹)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hα_pos).mul_const (B + (1 - s)⁻¹)
    obtain ⟨M, hM_err, hM_pos⟩ := ((hlim_M.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).and
      (eventually_gt_atTop (0 : ℝ))).exists
    let F : BoundedContinuousFunction (EuclideanSpace ℝ (Fin 2)) ℝ :=
      BoundedContinuousFunction.ofNormedAddCommGroup (fun z ↦ min (Real.exp (t * ‖z‖ ^ 2)) M)
        (by fun_prop) M fun z ↦ by
          rw [Real.norm_of_nonneg (le_min (Real.exp_pos _).le hM_pos.le)]
          exact min_le_right _ _
    have htail_pt (z : EuclideanSpace ℝ (Fin 2)) :
        0 ≤ Real.exp (t * ‖z‖ ^ 2) - F z ∧
          Real.exp (t * ‖z‖ ^ 2) - F z ≤ M ^ (-α_exp) * Real.exp (s * ‖z‖ ^ 2) := by
      refine ⟨sub_nonneg.mpr (min_le_left _ _), ?_⟩
      rcases le_or_gt (Real.exp (t * ‖z‖ ^ 2)) M with hle | hlt
      · have hF : F z = Real.exp (t * ‖z‖ ^ 2) := min_eq_left hle
        rw [hF, sub_self]; positivity
      · have hF : F z = M := min_eq_right hlt.le
        have hpow : M ^ α_exp ≤ (Real.exp (t * ‖z‖ ^ 2)) ^ α_exp :=
          Real.rpow_le_rpow hM_pos.le hlt.le hα_pos.le
        have hrpow_id : M ^ (-α_exp) * M ^ α_exp = 1 := by
          rw [← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero]
        have hs_eq : t * ‖z‖ ^ 2 * α_exp + t * ‖z‖ ^ 2 = s * ‖z‖ ^ 2 := by
          dsimp [α_exp]; field_simp [ht_pos.ne']; ring
        have hle1 : Real.exp (t * ‖z‖ ^ 2) ≤ M ^ (-α_exp) * Real.exp (s * ‖z‖ ^ 2) := by
          calc Real.exp (t * ‖z‖ ^ 2)
              = M ^ (-α_exp) * M ^ α_exp * Real.exp (t * ‖z‖ ^ 2) := by rw [hrpow_id, one_mul]
            _ ≤ M ^ (-α_exp) * (Real.exp (t * ‖z‖ ^ 2)) ^ α_exp * Real.exp (t * ‖z‖ ^ 2) := by
                gcongr
            _ = M ^ (-α_exp) * (Real.exp (t * ‖z‖ ^ 2 * α_exp) * Real.exp (t * ‖z‖ ^ 2)) := by
                rw [← Real.exp_mul, mul_assoc]
            _ = M ^ (-α_exp) * Real.exp (s * ‖z‖ ^ 2) := by rw [← Real.exp_add, hs_eq]
        linarith
    have hF_lim : Tendsto (fun n ↦ ∫ x, F (Z n x) ∂(P n)) atTop (𝓝 (∫ z, F z ∂γ₂)) :=
      (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
        hclt.forall_aemeasurable aemeasurable_id).mp hclt F
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hF_lim (ε / 3) (by positivity))
    refine eventually_atTop.mpr ⟨max N₀ N₁, fun n hn ↦ ?_⟩
    have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : N₁ ≤ n := le_trans (le_max_right _ _) hn
    have hint_t : Integrable (fun x ↦ Real.exp (t * ‖Z n x‖ ^ 2)) (P n) := by
      have hcont : Continuous (fun x : Fin (k n) → ℝ ↦ Real.exp (t * ‖Z n x‖ ^ 2)) :=
        Real.continuous_exp.comp (continuous_const.mul ((hZ_cont n).norm.pow 2))
      refine (hN₀ n hn0).1.mono' hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hts.le (sq_nonneg _))
    have hint_F : Integrable (fun x ↦ F (Z n x)) (P n) :=
      Integrable.of_bound (F.continuous.comp (hZ_cont n)).aestronglyMeasurable M
        (.of_forall fun x ↦ by
          dsimp [F]; rw [abs_of_nonneg (le_min (Real.exp_pos _).le hM_pos.le)]
          exact min_le_right _ _)
    have herr_n : |∫ x, Real.exp (t * ‖Z n x‖ ^ 2) ∂(P n) - ∫ x, F (Z n x) ∂(P n)| ≤
        M ^ (-α_exp) * B := by
      have hsub : ∫ x, Real.exp (t * ‖Z n x‖ ^ 2) ∂(P n) - ∫ x, F (Z n x) ∂(P n) =
          ∫ x, (Real.exp (t * ‖Z n x‖ ^ 2) - F (Z n x)) ∂(P n) :=
        (integral_sub hint_t hint_F).symm
      have hnn : 0 ≤ ∫ x, (Real.exp (t * ‖Z n x‖ ^ 2) - F (Z n x)) ∂(P n) :=
        integral_nonneg fun x ↦ (htail_pt (Z n x)).1
      have hup : ∫ x, (Real.exp (t * ‖Z n x‖ ^ 2) - F (Z n x)) ∂(P n) ≤ M ^ (-α_exp) * B := by
        calc ∫ x, (Real.exp (t * ‖Z n x‖ ^ 2) - F (Z n x)) ∂(P n)
            ≤ ∫ x, M ^ (-α_exp) * Real.exp (s * ‖Z n x‖ ^ 2) ∂(P n) :=
                integral_mono (hint_t.sub hint_F) ((hN₀ n hn0).1.const_mul _)
                  fun x ↦ (htail_pt (Z n x)).2
          _ = M ^ (-α_exp) * ∫ x, Real.exp (s * ‖Z n x‖ ^ 2) ∂(P n) := integral_const_mul _ _
          _ ≤ M ^ (-α_exp) * B := mul_le_mul_of_nonneg_left (hN₀ n hn0).2 (by positivity)
      rw [hsub, abs_of_nonneg hnn]; exact hup
    have herr_γ : |∫ z, F z ∂γ₂ - ∫ z, Real.exp (t * ‖z‖ ^ 2) ∂γ₂| ≤
        M ^ (-α_exp) * (1 - s)⁻¹ := by
      have hint_Fγ : Integrable (fun z ↦ F z) γ₂ := F.integrable γ₂
      have hsub : ∫ z, Real.exp (t * ‖z‖ ^ 2) ∂γ₂ - ∫ z, F z ∂γ₂ =
          ∫ z, (Real.exp (t * ‖z‖ ^ 2) - F z) ∂γ₂ := (integral_sub hγ_t_int hint_Fγ).symm
      have hnn : 0 ≤ ∫ z, (Real.exp (t * ‖z‖ ^ 2) - F z) ∂γ₂ :=
        integral_nonneg fun z ↦ (htail_pt z).1
      have hup : ∫ z, (Real.exp (t * ‖z‖ ^ 2) - F z) ∂γ₂ ≤ M ^ (-α_exp) * (1 - s)⁻¹ := by
        calc ∫ z, (Real.exp (t * ‖z‖ ^ 2) - F z) ∂γ₂
            ≤ ∫ z, M ^ (-α_exp) * Real.exp (s * ‖z‖ ^ 2) ∂γ₂ :=
                integral_mono (hγ_t_int.sub hint_Fγ) (hγ_s_int.const_mul _)
                  fun z ↦ (htail_pt z).2
          _ = M ^ (-α_exp) * ∫ z, Real.exp (s * ‖z‖ ^ 2) ∂γ₂ := integral_const_mul _ _
          _ = M ^ (-α_exp) * (1 - s)⁻¹ := by rw [hγ_s_val]
      rw [abs_sub_comm, hsub, abs_of_nonneg hnn]; exact hup
    have hmid : |∫ x, F (Z n x) ∂(P n) - ∫ z, F z ∂γ₂| < ε / 3 := by
      simpa [Real.dist_eq] using hN₁ n hn1
    rw [Real.dist_eq]
    calc |∫ x, Real.exp (t * ‖Z n x‖ ^ 2) ∂(P n) - ∫ z, Real.exp (t * ‖z‖ ^ 2) ∂γ₂|
        ≤ |∫ x, Real.exp (t * ‖Z n x‖ ^ 2) ∂(P n) - ∫ x, F (Z n x) ∂(P n)| +
            |∫ x, F (Z n x) ∂(P n) - ∫ z, F z ∂γ₂| +
            |∫ z, F z ∂γ₂ - ∫ z, Real.exp (t * ‖z‖ ^ 2) ∂γ₂| := by
              have := abs_sub_le (∫ x, Real.exp (t * ‖Z n x‖ ^ 2) ∂(P n))
                (∫ x, F (Z n x) ∂(P n)) (∫ z, Real.exp (t * ‖z‖ ^ 2) ∂γ₂)
              have := abs_sub_le (∫ x, F (Z n x) ∂(P n)) (∫ z, F z ∂γ₂)
                (∫ z, Real.exp (t * ‖z‖ ^ 2) ∂γ₂)
              linarith
      _ ≤ M ^ (-α_exp) * B + |∫ x, F (Z n x) ∂(P n) - ∫ z, F z ∂γ₂| +
            M ^ (-α_exp) * (1 - s)⁻¹ := by linarith [herr_n, herr_γ]
      _ < M ^ (-α_exp) * (B + (1 - s)⁻¹) + ε / 3 := by linarith
      _ < ε / 3 + ε / 3 := by linarith
      _ < ε := by linarith

/-- Unstandardized MGF convergence to `1` when `‖α_n‖₁ ≤ C`, `‖α_n‖₂ → 0`, and `|ω_n| → ∞`. -/
theorem tendsto_unstandardized_mgf_one {p : ℝ → ℝ} {a : ℝ} (hp : IsSymmetricSamplingPDF p a)
    {k : ℕ → ℕ} {α : (n : ℕ) → Fin (k n) → ℂ} {ω : ℕ → ℝ} {C : ℝ}
    (hl1 : ∀ n, ∑ j : Fin (k n), ‖α n j‖ ≤ C)
    (hl2 : Tendsto (fun n ↦ ∑ j : Fin (k n), ‖α n j‖ ^ 2) atTop (𝓝 0))
    (hω : Tendsto (fun n ↦ |ω n|) atTop atTop) (t : ℝ) :
    Tendsto (fun n ↦ ∫ x : Fin (k n) → ℝ,
      Real.exp (t * ‖weightedFourierSumPos (k n) x (α n) (ω n)‖ ^ 2)
      ∂(Measure.pi fun _ : Fin (k n) ↦
        volume.withDensity fun y ↦ ENNReal.ofReal (p y)))
      atTop (𝓝 1) ∧
    Tendsto (fun n ↦ (1 - t * ∑ j : Fin (k n), ‖α n j‖ ^ 2)⁻¹) atTop (𝓝 1) := by
  refine ⟨?_, ?_⟩
  · let μ := volume.withDensity fun y ↦ ENNReal.ofReal (p y)
    have : IsProbabilityMeasure μ := isProbabilityMeasure_samplingPDF hp
    let P : (n : ℕ) → Measure (Fin (k n) → ℝ) := fun n ↦ Measure.pi fun _ ↦ μ
    let v : ℕ → ℝ := fun n ↦ ∑ j : Fin (k n), ‖α n j‖ ^ 2
    let Hvec : (n : ℕ) → (Fin (k n) → ℝ) → EuclideanSpace ℝ (Fin 2) := fun n x ↦
      toEuclideanTwo (weightedFourierSumPos (k n) x (α n) (ω n))
    let μvec : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
      toEuclideanTwo ((∑ j : Fin (k n), α n j) * (samplingCharFun p (ω n) : ℂ))
    have hC_nn : 0 ≤ C := (Finset.sum_nonneg fun j _ ↦ norm_nonneg (α 0 j)).trans (hl1 0)
    have hφ : Tendsto (fun n ↦ samplingCharFun p (ω n)) atTop (𝓝 0) :=
      (tendsto_samplingCharFun_cocompact hp).comp (tendsto_cocompact_of_abs_atTop hω)
    have hμ_zero : Tendsto (fun n ↦ ‖μvec n‖) atTop (𝓝 0) :=
      squeeze_zero (g := fun n ↦ C * |samplingCharFun p (ω n)|)
        (fun _ ↦ norm_nonneg _) (fun n ↦ by
          dsimp [μvec]
          rw [norm_toEuclideanTwo, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (abs_nonneg _)).trans
            (mul_le_mul_of_nonneg_right (hl1 n) (abs_nonneg _)))
        (by simpa using hφ.abs.const_mul C)
    have hH_bd (n : ℕ) (x : Fin (k n) → ℝ) :
        ‖weightedFourierSumPos (k n) x (α n) (ω n)‖ ≤ C := by
      rw [weightedFourierSumPos_def]
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)).trans (hl1 n)
      rw [norm_mul, show 2 * (Real.pi : ℂ) * Complex.I * (ω n : ℂ) * (x j : ℂ) =
          ((2 * Real.pi * ω n * x j : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hH_norm (n : ℕ) (x : Fin (k n) → ℝ) :
        ‖Hvec n x‖ = ‖weightedFourierSumPos (k n) x (α n) (ω n)‖ := norm_toEuclideanTwo _
    simp_rw [← hH_norm]
    rcases le_or_gt t 0 with ht0 | ht_pos
    · have hupper : ∀ n, ∫ x, Real.exp (t * ‖Hvec n x‖ ^ 2) ∂(P n) ≤ 1 := fun n ↦ by
        have hint : Integrable (fun x ↦ Real.exp (t * ‖Hvec n x‖ ^ 2)) (P n) :=
          Integrable.of_bound (Continuous.aestronglyMeasurable (Real.continuous_exp.comp
            (continuous_const.mul ((continuous_toEuclideanTwo.comp
              (by simp_rw [weightedFourierSumPos_def]; fun_prop)).norm.pow 2)))) 1
            (.of_forall fun x ↦ by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
              exact mul_nonpos_of_nonpos_of_nonneg ht0 (sq_nonneg _))
        calc ∫ x, Real.exp (t * ‖Hvec n x‖ ^ 2) ∂(P n)
            ≤ ∫ _ : Fin (k n) → ℝ, (1 : ℝ) ∂(P n) :=
                integral_mono hint (integrable_const 1) fun x ↦ Real.exp_le_one_iff.mpr
                  (mul_nonpos_of_nonpos_of_nonneg ht0 (sq_nonneg _))
          _ = 1 := by simp
      have hsq_zero : Tendsto (fun n ↦ ∫ x, ‖Hvec n x‖ ^ 2 ∂(P n)) atTop (𝓝 0) := by
        have hsq_eq (n : ℕ) : ∫ x, ‖Hvec n x‖ ^ 2 ∂(P n) =
            v n * (1 - samplingCharFun p (ω n) ^ 2) +
              ((∑ j : Fin (k n), (α n j).re) ^ 2 + (∑ j : Fin (k n), (α n j).im) ^ 2) *
                samplingCharFun p (ω n) ^ 2 := by
          let R : (Fin (k n) → ℝ) → ℝ := fun x ↦ (weightedFourierSumPos (k n) x (α n) (ω n)).re
          let I : (Fin (k n) → ℝ) → ℝ := fun x ↦ (weightedFourierSumPos (k n) x (α n) (ω n)).im
          have hR_cont : Continuous R := by
            change Continuous fun x : Fin (k n) → ℝ ↦
              (weightedFourierSumPos (k n) x (α n) (ω n)).re
            simp_rw [weightedFourierSumPos_re]; fun_prop
          have hI_cont : Continuous I := by
            change Continuous fun x : Fin (k n) → ℝ ↦
              (weightedFourierSumPos (k n) x (α n) (ω n)).im
            simp_rw [weightedFourierSumPos_im]; fun_prop
          have hR_lp : MemLp R 2 (P n) := memLp_of_bounded
            (.of_forall fun x ↦ abs_le.mp ((Complex.abs_re_le_norm _).trans (hH_bd n x)))
            hR_cont.aestronglyMeasurable 2
          have hI_lp : MemLp I 2 (P n) := memLp_of_bounded
            (.of_forall fun x ↦ abs_le.mp ((Complex.abs_im_le_norm _).trans (hH_bd n x)))
            hI_cont.aestronglyMeasurable 2
          have hpt_sq (x : Fin (k n) → ℝ) : ‖Hvec n x‖ ^ 2 = R x ^ 2 + I x ^ 2 := by
            dsimp [Hvec, R, I]
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp [toEuclideanTwo_apply_zero, toEuclideanTwo_apply_one, Real.norm_eq_abs, sq_abs]
          simp_rw [hpt_sq]
          rw [integral_add ((memLp_two_iff_integrable_sq_norm
              hR_lp.aestronglyMeasurable).mp hR_lp |> fun h ↦ by simpa [sq] using h)
            ((memLp_two_iff_integrable_sq_norm
              hI_lp.aestronglyMeasurable).mp hI_lp |> fun h ↦ by simpa [sq] using h)]
          obtain ⟨hRm, hIm, h00, _, h11⟩ := lemma_dist_moments (k n)
            (fun j (x : Fin (k n) → ℝ) ↦ x j) (α n) p a (ω n) hp
            (iIndepFun_pi fun _ ↦ aemeasurable_id) fun j ↦
              ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
          have hR2 : ∫ x, R x ^ 2 ∂(P n) = cov[R, R; P n] + (∫ x, R x ∂(P n)) ^ 2 := by
            have hc := covariance_eq_sub hR_lp hR_lp
            change cov[R, R; P n] =
              ∫ x, (R x * R x) ∂(P n) - (∫ x, R x ∂(P n)) * (∫ x, R x ∂(P n)) at hc
            have hsq : (fun x ↦ R x * R x) = fun x ↦ R x ^ 2 := funext fun x ↦ (sq (R x)).symm
            rw [hsq, ← sq (∫ x, R x ∂(P n))] at hc
            linarith
          have hI2 : ∫ x, I x ^ 2 ∂(P n) = cov[I, I; P n] + (∫ x, I x ∂(P n)) ^ 2 := by
            have hc := covariance_eq_sub hI_lp hI_lp
            change cov[I, I; P n] =
              ∫ x, (I x * I x) ∂(P n) - (∫ x, I x ∂(P n)) * (∫ x, I x ∂(P n)) at hc
            have hsq : (fun x ↦ I x * I x) = fun x ↦ I x ^ 2 := funext fun x ↦ (sq (I x)).symm
            rw [hsq, ← sq (∫ x, I x ∂(P n))] at hc
            linarith
          rw [hR2, hI2, h00, h11, hRm, hIm]
          simp only [distCovMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
          have hv : ∑ j : Fin (k n), (α n j).re ^ 2 + ∑ j : Fin (k n), (α n j).im ^ 2 = v n := by
            dsimp [v]; rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          linear_combination ((1 - samplingCharFun p (ω n) ^ 2)) * hv
        have hlim_rhs : Tendsto (fun n ↦ v n * (1 - samplingCharFun p (ω n) ^ 2) +
            ((∑ j : Fin (k n), (α n j).re) ^ 2 + (∑ j : Fin (k n), (α n j).im) ^ 2) *
              samplingCharFun p (ω n) ^ 2) atTop (𝓝 0) := by
          have hbd_re_im (n : ℕ) :
              ((∑ j : Fin (k n), (α n j).re) ^ 2 + (∑ j : Fin (k n), (α n j).im) ^ 2) ≤
                2 * C ^ 2 := by
            have hre : |∑ j : Fin (k n), (α n j).re| ≤ C :=
              (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦
                Complex.abs_re_le_norm (α n j)).trans (hl1 n))
            have him : |∑ j : Fin (k n), (α n j).im| ≤ C :=
              (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦
                Complex.abs_im_le_norm (α n j)).trans (hl1 n))
            have hre2 : (∑ j : Fin (k n), (α n j).re) ^ 2 ≤ C ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hre 2
            have him2 : (∑ j : Fin (k n), (α n j).im) ^ 2 ≤ C ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
            linarith
          have h1 : Tendsto (fun n ↦ v n * (1 - samplingCharFun p (ω n) ^ 2)) atTop (𝓝 0) := by
            simpa using hl2.mul (tendsto_const_nhds.sub (hφ.pow 2))
          have h2 : Tendsto (fun n ↦ ((∑ j : Fin (k n), (α n j).re) ^ 2 +
              (∑ j : Fin (k n), (α n j).im) ^ 2) * samplingCharFun p (ω n) ^ 2)
              atTop (𝓝 0) :=
            squeeze_zero (fun _ ↦ by positivity) (fun n ↦
              mul_le_mul_of_nonneg_right (hbd_re_im n) (sq_nonneg _))
              (by simpa using (hφ.pow 2).const_mul (2 * C ^ 2))
          simpa using h1.add h2
        simpa [hsq_eq] using hlim_rhs
      have hlower : ∀ n, 1 + t * ∫ x, ‖Hvec n x‖ ^ 2 ∂(P n) ≤
          ∫ x, Real.exp (t * ‖Hvec n x‖ ^ 2) ∂(P n) := fun n ↦ by
        have hint_sq : Integrable (fun x ↦ 1 + t * ‖Hvec n x‖ ^ 2) (P n) :=
          Integrable.of_bound (Continuous.aestronglyMeasurable (continuous_const.add
            (continuous_const.mul ((continuous_toEuclideanTwo.comp
              (by simp_rw [weightedFourierSumPos_def]; fun_prop)).norm.pow 2)))) (1 + |t| * C ^ 2)
            (.of_forall fun x ↦ by
              have hbx : ‖Hvec n x‖ ≤ C := (hH_norm n x).symm ▸ hH_bd n x
              rw [Real.norm_eq_abs]
              calc |1 + t * ‖Hvec n x‖ ^ 2| ≤ |1| + |t * ‖Hvec n x‖ ^ 2| := abs_add_le _ _
                _ = 1 + |t| * ‖Hvec n x‖ ^ 2 := by rw [abs_one, abs_mul, abs_sq]
                _ ≤ 1 + |t| * C ^ 2 := by gcongr)
        have hint_exp : Integrable (fun x ↦ Real.exp (t * ‖Hvec n x‖ ^ 2)) (P n) :=
          Integrable.of_bound (Continuous.aestronglyMeasurable (Real.continuous_exp.comp
            (continuous_const.mul ((continuous_toEuclideanTwo.comp
              (by simp_rw [weightedFourierSumPos_def]; fun_prop)).norm.pow 2)))) 1
            (.of_forall fun x ↦ by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
              exact mul_nonpos_of_nonpos_of_nonneg ht0 (sq_nonneg _))
        have hint_const_mul : Integrable (fun x ↦ t * ‖Hvec n x‖ ^ 2) (P n) :=
          (hint_sq.sub (integrable_const 1)).congr (.of_forall fun _ ↦ by
            dsimp only [Pi.sub_apply]; ring)
        calc 1 + t * ∫ x, ‖Hvec n x‖ ^ 2 ∂(P n)
            = ∫ x, (1 : ℝ) ∂(P n) + ∫ x, t * ‖Hvec n x‖ ^ 2 ∂(P n) := by
                simp [integral_const_mul]
          _ = ∫ x, (1 + t * ‖Hvec n x‖ ^ 2) ∂(P n) :=
                (integral_add (integrable_const 1) hint_const_mul).symm
          _ ≤ ∫ x, Real.exp (t * ‖Hvec n x‖ ^ 2) ∂(P n) :=
                integral_mono hint_sq hint_exp fun x ↦ by
                  linarith [Real.add_one_le_exp (t * ‖Hvec n x‖ ^ 2)]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa using tendsto_const_nhds.add (hsq_zero.const_mul t))
        tendsto_const_nhds hlower hupper
    · have h4tv : Tendsto (fun n ↦ 4 * t * v n) atTop (𝓝 0) := by
        simpa using hl2.const_mul (4 * t)
      have hev : ∀ᶠ n in atTop,
          1 ≤ ∫ x, Real.exp (t * ‖Hvec n x‖ ^ 2) ∂(P n) ∧
            ∫ x, Real.exp (t * ‖Hvec n x‖ ^ 2) ∂(P n) ≤
              Real.exp (2 * t * ‖μvec n‖ ^ 2) * (1 - 4 * t * v n)⁻¹ := by
        filter_upwards [h4tv.eventually (gt_mem_nhds zero_lt_one)] with n hn
        let Y : Fin (k n) → ℝ → EuclideanSpace ℝ (Fin 2) := fun j y ↦
          toEuclideanTwo (α n j * Complex.exp (2 * Real.pi * Complex.I * (ω n : ℂ) * (y : ℂ)))
        let b : Fin (k n) → ℝ := fun j ↦ ‖α n j‖
        have hb : ∀ j, 0 ≤ b j := fun j ↦ norm_nonneg _
        have hY_cont : ∀ j, Continuous (Y j) := fun j ↦ continuous_toEuclideanTwo.comp (by fun_prop)
        have hY_bd : ∀ j y, ‖Y j y‖ ≤ b j := fun j y ↦ by
          dsimp [Y, b]
          rw [norm_toEuclideanTwo, norm_mul,
            show 2 * (Real.pi : ℂ) * Complex.I * (ω n : ℂ) * (y : ℂ) =
              ((2 * Real.pi * ω n * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
        obtain ⟨hint_c, hbd_c⟩ := integrable_and_integral_exp_mul_norm_sq_sub_mean_le (μ := μ)
          hb hY_cont hY_bd (by linarith : 0 ≤ 2 * t)
          (by dsimp [b]; change 2 * (2 * t) * v n < 1; linarith)
        have hmean_sum : (∑ j : Fin (k n), ∫ y, Y j y ∂μ) = μvec n := by
          have hterm (j : Fin (k n)) :
              ∫ y, Y j y ∂μ = toEuclideanTwo (α n j * (samplingCharFun p (ω n) : ℂ)) :=
            integral_toEuclideanTwo_mul_exp_samplingPDF hp (α n j) (ω n)
          simp_rw [hterm, ← toEuclideanTwo_sum, ← Finset.sum_mul]
          rfl
        have hZ_sum (x : Fin (k n) → ℝ) : (∑ j : Fin (k n), Y j (x j)) = Hvec n x := by
          dsimp [Y, Hvec]; rw [← toEuclideanTwo_sum, weightedFourierSumPos_def]
        have hpt_le (x : Fin (k n) → ℝ) :
            Real.exp (t * ‖Hvec n x‖ ^ 2) ≤ Real.exp (2 * t * ‖μvec n‖ ^ 2) *
              Real.exp ((2 * t) * ‖∑ j, (Y j (x j) - ∫ y, Y j y ∂μ)‖ ^ 2) := by
          have hsum_sub : ∑ j, (Y j (x j) - ∫ y, Y j y ∂μ) = Hvec n x - μvec n := by
            rw [Finset.sum_sub_distrib, hZ_sum, hmean_sum]
          rw [hsum_sub, ← Real.exp_add]
          refine Real.exp_le_exp.mpr ?_
          have htri : ‖Hvec n x‖ ≤ ‖Hvec n x - μvec n‖ + ‖μvec n‖ := by
            simpa using norm_add_le (Hvec n x - μvec n) (μvec n)
          have hsq : ‖Hvec n x‖ ^ 2 ≤ 2 * ‖Hvec n x - μvec n‖ ^ 2 + 2 * ‖μvec n‖ ^ 2 := by
            have := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
              (norm_add_sq_le_one_add_mul (δ := 1) zero_lt_one)
            norm_num at this; exact this
          linarith [mul_le_mul_of_nonneg_left hsq ht_pos.le]
        have hint_t : Integrable (fun x ↦ Real.exp (t * ‖Hvec n x‖ ^ 2)) (P n) := by
          have hcont : Continuous (fun x : Fin (k n) → ℝ ↦ Real.exp (t * ‖Hvec n x‖ ^ 2)) :=
            Real.continuous_exp.comp (continuous_const.mul ((continuous_toEuclideanTwo.comp
              (by simp_rw [weightedFourierSumPos_def]; fun_prop)).norm.pow 2))
          refine (hint_c.const_mul (Real.exp (2 * t * ‖μvec n‖ ^ 2))).mono'
            hcont.aestronglyMeasurable (.of_forall fun x ↦ ?_)
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hpt_le x
        refine ⟨?_, ?_⟩
        · calc (1 : ℝ) = ∫ _ : Fin (k n) → ℝ, (1 : ℝ) ∂(P n) := by simp
            _ ≤ ∫ x, Real.exp (t * ‖Hvec n x‖ ^ 2) ∂(P n) :=
                integral_mono (integrable_const 1) hint_t fun x ↦
                  Real.one_le_exp (mul_nonneg ht_pos.le (sq_nonneg _))
        · calc ∫ x, Real.exp (t * ‖Hvec n x‖ ^ 2) ∂(P n)
              ≤ ∫ x, Real.exp (2 * t * ‖μvec n‖ ^ 2) *
                  Real.exp ((2 * t) * ‖∑ j, (Y j (x j) - ∫ y, Y j y ∂μ)‖ ^ 2) ∂(P n) :=
                  integral_mono hint_t (hint_c.const_mul _) hpt_le
            _ = Real.exp (2 * t * ‖μvec n‖ ^ 2) *
                  ∫ x, Real.exp ((2 * t) * ‖∑ j, (Y j (x j) - ∫ y, Y j y ∂μ)‖ ^ 2) ∂(P n) :=
                  integral_const_mul _ _
            _ ≤ Real.exp (2 * t * ‖μvec n‖ ^ 2) * (1 - 4 * t * v n)⁻¹ := by
                refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
                convert hbd_c using 2; ring
      have hlim_up : Tendsto (fun n ↦ Real.exp (2 * t * ‖μvec n‖ ^ 2) * (1 - 4 * t * v n)⁻¹)
          atTop (𝓝 1) := by
        have h1 : Tendsto (fun n ↦ Real.exp (2 * t * ‖μvec n‖ ^ 2)) atTop (𝓝 1) := by
          simpa only [Function.comp_def, Real.exp_zero] using
            (Real.continuous_exp.tendsto 0).comp (by simpa using (hμ_zero.pow 2).const_mul (2 * t))
        have h2 : Tendsto (fun n ↦ (1 - 4 * t * v n)⁻¹) atTop (𝓝 1) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h4tv).inv₀ (by norm_num)
        simpa using h1.mul h2
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_up
        (hev.mono fun _ h ↦ h.1) (hev.mono fun _ h ↦ h.2)
  · simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hl2.const_mul t)).inv₀ (by norm_num)

end Papers.arxiv_2503_00492

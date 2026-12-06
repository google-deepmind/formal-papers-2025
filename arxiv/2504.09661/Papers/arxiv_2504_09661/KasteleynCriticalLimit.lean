module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09661.KasteleynEvaluation
public import Papers.arxiv_2504_09661.KaufmanSpinorSpectrum

import PaperLib.Probability.ParabolicSPDE.RatioEstimator
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Critical-Curve Sector Reductions and 1D Kaufman–Onsager Limit Helpers

Auxiliary lemmas supporting `KasteleynIsingPartition`: expresses Kasteleyn sector determinants via
Kaufman excitation angles and reduces the 2D Onsager free-energy integral to the continuous 1D
integral of `kaufmanGammaAngle` for all `0 ≤ K₁` and `0 < K₂` (including criticality).
-/

public section

namespace Papers.arxiv_2504_09661

open Real Complex Filter
open scoped Topology

/-- Hyperbolic bridge equating $\sinh(2K_2)(\cosh\gamma(w_1) - \cos w_2)$ with
`onsagerIntegrandHyp K₁ K₂ w₁ w₂`. -/
theorem sinh_two_mul_cosh_kaufmanGammaAngle_sub_cos {K₁ K₂ : ℝ} (hK₂ : 0 < K₂)
    (w₁ w₂ : ℝ) :
    Real.sinh (2 * K₂) *
        (Real.cosh (kaufmanGammaAngle K₁ (dualCoupling K₂) w₁) - Real.cos w₂) =
      onsagerIntegrandHyp K₁ K₂ w₁ w₂ := by
  rw [cosh_kaufmanGammaAngle, cosh_two_mul_dualCoupling_eq_coth hK₂, onsagerIntegrandHyp_def]
  have hsh : Real.sinh (2 * K₂) ≠ 0 := (Real.sinh_pos_iff.mpr (by linarith)).ne'
  have hmul := sinh_two_mul_dualCoupling hK₂
  calc Real.sinh (2 * K₂) *
        (Real.cosh (2 * K₁) * (Real.cosh (2 * K₂) / Real.sinh (2 * K₂)) -
          Real.cos w₁ * Real.sinh (2 * K₁) * Real.sinh (2 * dualCoupling K₂) - Real.cos w₂) =
      Real.cosh (2 * K₁) * Real.cosh (2 * K₂) -
        Real.cos w₁ * Real.sinh (2 * K₁) * (Real.sinh (2 * K₂) * Real.sinh (2 * dualCoupling K₂)) -
        Real.sinh (2 * K₂) * Real.cos w₂ := by field_simp [hsh]
    _ = _ := by rw [hmul]; ring

/-- Sector excitation angle $\cosh$ agreement between `kaufmanSectorGamma` and
`kaufmanGammaAngle` at `kasteleynSectorAngle`. -/
theorem cosh_kaufmanSectorGamma_eq {M : ℕ} (pos : Bool) (K₁ K₂ : ℝ) (r : Fin M) :
    Real.cosh (kaufmanSectorGamma M pos K₁ (dualCoupling K₂) r) =
      Real.cosh (kaufmanGammaAngle K₁ (dualCoupling K₂)
        (kasteleynSectorAngle M (if pos then (-1 : ℂ) else 1) r.val)) := by
  cases pos
  · by_cases hr0 : r.val = 0
    · simp only [kaufmanSectorGamma_def, Bool.false_eq_true, ↓reduceIte, hr0,
        kasteleynSectorAngle_def, Nat.cast_zero, mul_zero, zero_div, cosh_kaufmanGammaAngle,
        Real.cos_zero, show 2 * (K₁ - dualCoupling K₂) = 2 * K₁ - 2 * dualCoupling K₂ by ring,
        Real.cosh_sub]
      ring
    · simp only [kaufmanSectorGamma_def, Bool.false_eq_true, ↓reduceIte, hr0,
        kasteleynSectorAngle_def]
      congr 2; push_cast; ring
  · simp only [kaufmanSectorGamma_def, ↓reduceIte, kasteleynSectorAngle_def,
      show (-1 : ℂ) ≠ 1 by norm_num]
    congr 2; push_cast; ring

/-- Exact squared sector-determinant factorization in terms of `kaufmanSectorGamma`. -/
theorem kasteleynIsingMat_det_re_eq_sq {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (pos : Bool) {s₂ : ℂ} (hs₂ : s₂ = 1 ∨ s₂ = -1) (K₁ : ℝ) {K₂ : ℝ} (hK₂ : 0 < K₂) :
    (2 * Real.cosh K₁ * Real.cosh K₂) ^ (2 * (N * M)) *
        (kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ)
          (if pos then (-1 : ℂ) else 1) s₂).det.re =
      ((2 * Real.sinh (2 * K₂)) ^ (((N * M : ℕ) : ℝ) / 2) *
        ∏ r : Fin M, (2 * (if s₂ = 1 then
          Real.sinh (((N : ℝ) / 2) * kaufmanSectorGamma M pos K₁ (dualCoupling K₂) r)
        else
          Real.cosh (((N : ℝ) / 2) * kaufmanSectorGamma M pos K₁ (dualCoupling K₂) r)))) ^ 2 := by
  have hs₁ : (if pos then (-1 : ℂ) else 1) = 1 ∨ (if pos then (-1 : ℂ) else 1) = -1 := by
    cases pos <;> simp
  rw [det_kasteleynIsingMat hM hN hs₁ hs₂]; simp_rw [← Complex.ofReal_prod, Complex.ofReal_re]
  have hpow : (2 * Real.cosh K₁ * Real.cosh K₂) ^ (2 * (N * M)) =
      ∏ _k ∈ Finset.range M, ∏ _j ∈ Finset.range N, (4 * (Real.cosh K₁ * Real.cosh K₂) ^ 2) := by
    simp only [Finset.prod_const, Finset.card_range, ← pow_mul]
    rw [show 4 * (Real.cosh K₁ * Real.cosh K₂) ^ 2 =
        (2 * Real.cosh K₁ * Real.cosh K₂) ^ 2 by ring, ← pow_mul]
  rw [hpow, ← Finset.prod_mul_distrib]; simp_rw [← Finset.prod_mul_distrib]
  have hhyp :
      ∏ k ∈ Finset.range M, ∏ j ∈ Finset.range N,
        (4 * (Real.cosh K₁ * Real.cosh K₂) ^ 2 *
          onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂)
            (kasteleynSectorAngle M (if pos then (-1 : ℂ) else 1) k)
            (kasteleynSectorAngle N s₂ j)) =
      ∏ r : Fin M, ((2 * Real.sinh (2 * K₂)) ^ N *
        ((2 : ℝ) ^ N * ∏ j ∈ Finset.range N,
          (Real.cosh (kaufmanSectorGamma M pos K₁ (dualCoupling K₂) r) -
            Real.cos (kasteleynSectorAngle N s₂ j)))) := by
    rw [← Fin.prod_univ_eq_prod_range
      (fun k ↦ ∏ j ∈ Finset.range N, (4 * (Real.cosh K₁ * Real.cosh K₂) ^ 2 *
        onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂)
          (kasteleynSectorAngle M (if pos then (-1 : ℂ) else 1) k)
          (kasteleynSectorAngle N s₂ j))) M]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [show (2 * Real.sinh (2 * K₂)) ^ N * ((2 : ℝ) ^ N *
        ∏ j ∈ Finset.range N, (Real.cosh (kaufmanSectorGamma M pos K₁ (dualCoupling K₂) r) -
          Real.cos (kasteleynSectorAngle N s₂ j))) =
        ∏ j ∈ Finset.range N, ((2 * Real.sinh (2 * K₂)) * 2 *
          (Real.cosh (kaufmanSectorGamma M pos K₁ (dualCoupling K₂) r) -
            Real.cos (kasteleynSectorAngle N s₂ j))) by
      rw [← mul_assoc, ← mul_pow,
        show (2 * Real.sinh (2 * K₂) * 2) ^ N =
          ∏ _j ∈ Finset.range N, (2 * Real.sinh (2 * K₂) * 2) by simp,
        ← Finset.prod_mul_distrib]]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [show (4 : ℝ) * (Real.cosh K₁ * Real.cosh K₂) ^ 2 *
          onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) _ _ =
        4 * onsagerIntegrandHyp K₁ K₂ _ _ by
      rw [mul_assoc (4 : ℝ), onsagerIntegrandHyp_eq_tanh],
      cosh_kaufmanSectorGamma_eq, ← sinh_two_mul_cosh_kaufmanGammaAngle_sub_cos hK₂]; ring
  rw [hhyp]
  have hinner : ∀ r : Fin M,
      (2 : ℝ) ^ N * ∏ j ∈ Finset.range N,
          (Real.cosh (kaufmanSectorGamma M pos K₁ (dualCoupling K₂) r) -
            Real.cos (kasteleynSectorAngle N s₂ j)) =
        (2 * (if s₂ = 1 then
          Real.sinh (((N : ℝ) / 2) * kaufmanSectorGamma M pos K₁ (dualCoupling K₂) r)
        else
          Real.cosh (((N : ℝ) / 2) * kaufmanSectorGamma M pos K₁ (dualCoupling K₂) r))) ^ 2 := by
    intro r
    have harg : (N : ℝ) * kaufmanSectorGamma M pos K₁ (dualCoupling K₂) r / 2 =
        ((N : ℝ) / 2) * kaufmanSectorGamma M pos K₁ (dualCoupling K₂) r := by ring
    rcases hs₂ with rfl | rfl
    · simp only [↓reduceIte, kasteleynSectorAngle_def]
      rw [prod_cosh_sub_cos_even N hN, harg]; ring
    · have hne : (-1 : ℂ) ≠ 1 := by norm_num
      simp only [hne, ↓reduceIte, kasteleynSectorAngle_def]
      have hc : ∀ j ∈ Finset.range N,
          Real.cos (Real.pi * (2 * (j : ℝ) + 1) / N) =
            Real.cos ((2 * (j : ℝ) + 1) * Real.pi / N) := fun j _ ↦ by congr 1; ring
      rw [Finset.prod_congr rfl fun j hj ↦ by rw [hc j hj], prod_cosh_sub_cos_odd N hN, harg]
      ring
  simp_rw [hinner]
  have hsh_nn : 0 ≤ 2 * Real.sinh (2 * K₂) :=
    mul_nonneg (by norm_num) (Real.sinh_pos_iff.mpr (by linarith)).le
  have hrpow : ((2 * Real.sinh (2 * K₂)) ^ (((N * M : ℕ) : ℝ) / 2)) ^ 2 =
      (2 * Real.sinh (2 * K₂)) ^ (N * M) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hsh_nn,
      show (((N * M : ℕ) : ℝ) / 2) * (2 : ℕ) = ((N * M : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul, ← hrpow, Finset.prod_pow, ← mul_pow]

/-- Exact square-root sector identity relating Kasteleyn determinants to Kaufman products. -/
theorem kasteleyn_sqrt_sector_eq {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (pos : Bool) {s₂ : ℂ} (hs₂ : s₂ = 1 ∨ s₂ = -1) (K₁ : ℝ) {K₂ : ℝ} (hK₂ : 0 < K₂) :
    (2 * Real.cosh K₁ * Real.cosh K₂) ^ (N * M) *
        Real.sqrt ((kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ)
          (if pos then (-1 : ℂ) else 1) s₂).det.re) =
      |(2 * Real.sinh (2 * K₂)) ^ (((N * M : ℕ) : ℝ) / 2) *
        ∏ r : Fin M, (2 * (if s₂ = 1 then
          Real.sinh (((N : ℝ) / 2) * kaufmanSectorGamma M pos K₁ (dualCoupling K₂) r)
        else
          Real.cosh (((N : ℝ) / 2) * kaufmanSectorGamma M pos K₁ (dualCoupling K₂) r)))| := by
  have hch_pos : 0 ≤ (2 * Real.cosh K₁ * Real.cosh K₂) ^ (N * M) :=
    pow_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.cosh_pos K₁).le)
      (Real.cosh_pos K₂).le) _
  have hsq_lhs : (2 * Real.cosh K₁ * Real.cosh K₂) ^ (2 * (N * M)) *
      (kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ)
        (if pos then (-1 : ℂ) else 1) s₂).det.re =
      (((2 * Real.cosh K₁ * Real.cosh K₂) ^ (N * M)) ^ 2) *
        (kasteleynIsingMat M N (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ)
          (if pos then (-1 : ℂ) else 1) s₂).det.re := by
    rw [← pow_mul, mul_comm (N * M) 2]
  have hsq := congrArg Real.sqrt
    (hsq_lhs.symm.trans (kasteleynIsingMat_det_re_eq_sq hM hN pos hs₂ K₁ hK₂))
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hch_pos, Real.sqrt_sq_eq_abs] at hsq
  exact hsq

/-- One-dimensional shifted Riemann-sum convergence on `[0, 2π]` via
`ProbabilityTheory.tendsto_riemannSum_rect_of_shift`. -/
theorem tendsto_riemannSum_oneD {f : ℝ → ℝ} (hf : Continuous f) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun M : ℕ ↦ (2 * Real.pi / M) *
        ∑ k ∈ Finset.range M, f (((k : ℝ) + θ) * (2 * Real.pi / M)))
      atTop (𝓝 (∫ w in (0 : ℝ)..(2 * Real.pi), f w)) := by
  have hg : ContinuousOn (fun q : ℝ × ℝ ↦ f q.1)
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 1) :=
    (hf.comp continuous_fst).continuousOn
  have hrect := (ProbabilityTheory.tendsto_riemannSum_rect_of_shift (a := (0 : ℝ))
    (b := 2 * Real.pi) (c := (0 : ℝ)) (d := 1) (θ₁ := θ) (θ₂ := 0)
    (by positivity) zero_le_one hθ ⟨le_rfl, zero_le_one⟩ hg).comp
    (tendsto_id.prodMk tendsto_id)
  simp only [Function.comp_def, id_eq, sub_zero, zero_add, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, intervalIntegral.integral_const, smul_eq_mul, one_mul] at hrect
  refine hrect.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ k ∈ Finset.range M, f ((↑k + θ) * (2 * Real.pi / ↑M)) =
      ∑ k ∈ Finset.range M, f (2 * Real.pi * (↑k + θ) / ↑M) :=
    Finset.sum_congr rfl fun k _ ↦ by congr 1; ring
  rw [hsum]; field_simp [hM0]

/-- Continuity of `kaufmanGammaAngle a bDual` on all of `ℝ` (including at criticality). -/
theorem continuous_kaufmanGammaAngle (a bDual : ℝ) :
    Continuous (kaufmanGammaAngle a bDual) := by
  let c : ℝ → ℝ := fun w ↦
    Real.cosh (2 * a) * Real.cosh (2 * bDual) -
      Real.cos w * Real.sinh (2 * a) * Real.sinh (2 * bDual)
  have hc_eq : ∀ w : ℝ, c w = Real.cosh (kaufmanGammaAngle a bDual w) :=
    fun w ↦ (cosh_kaufmanGammaAngle a bDual w).symm
  have heq : kaufmanGammaAngle a bDual = fun w ↦ Real.log (c w + √(c w ^ 2 - 1)) := by
    ext w
    set g : ℝ := kaufmanGammaAngle a bDual w
    have hg_nn : 0 ≤ g := kaufmanGammaAngle_nonneg a bDual w
    have hsh_nn : 0 ≤ Real.sinh g := Real.sinh_nonneg_iff.mpr hg_nn
    have hsh_sq : Real.sinh g ^ 2 = c w ^ 2 - 1 := by
      have h1 := Real.cosh_sq_sub_sinh_sq g
      rw [← hc_eq w] at h1
      linarith
    have hsh_eq : Real.sinh g = √(c w ^ 2 - 1) := by
      rw [← Real.sqrt_sq hsh_nn, hsh_sq]
    have hexp : Real.exp g = c w + √(c w ^ 2 - 1) := by
      rw [← hsh_eq, hc_eq w, Real.cosh_add_sinh]
    rw [← hexp, Real.log_exp]
  rw [heq]
  refine Continuous.log ?_ fun w ↦ ?_
  · dsimp only [c]; fun_prop
  · have hcw : 1 ≤ c w := by rw [hc_eq w]; exact Real.one_le_cosh _
    positivity

private lemma kaufmanGammaAngle_pos_of_mem_Ioo {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 < K₂)
    {w : ℝ} (hw : w ∈ Set.Ioo 0 (2 * Real.pi)) :
    0 < kaufmanGammaAngle K₁ (dualCoupling K₂) w := by
  have hcos : Real.cos w < 1 := by
    rcases le_or_gt w Real.pi with hle | hgt
    · simpa [Real.cos_zero] using
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hw.1.le, hle⟩ hw.1
    · rw [← Real.cos_two_pi_sub w]
      have h0 : 0 < 2 * Real.pi - w := by linarith [hw.2]
      have hpi : 2 * Real.pi - w ≤ Real.pi := by linarith [hgt]
      simpa [Real.cos_zero] using
        Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi⟩ h0
  have hlt1 : 1 < Real.cosh (kaufmanGammaAngle K₁ (dualCoupling K₂) w) := by
    rw [cosh_kaufmanGammaAngle]
    rcases eq_or_lt_of_le hK₁ with rfl | hK₁pos
    · simp only [mul_zero, Real.cosh_zero, one_mul, Real.sinh_zero, zero_mul, sub_zero]
      exact Real.one_lt_cosh.mpr (by linarith [dualCoupling_pos hK₂])
    · have hs1 : 0 < Real.sinh (2 * K₁) := Real.sinh_pos_iff.mpr (by linarith)
      have hs2 : 0 < Real.sinh (2 * dualCoupling K₂) :=
        Real.sinh_pos_iff.mpr (by linarith [dualCoupling_pos hK₂])
      have hmul_lt : Real.cos w * Real.sinh (2 * K₁) * Real.sinh (2 * dualCoupling K₂) <
          Real.sinh (2 * K₁) * Real.sinh (2 * dualCoupling K₂) := by
        nlinarith [mul_pos hs1 hs2]
      have hsub : 1 ≤ Real.cosh (2 * K₁) * Real.cosh (2 * dualCoupling K₂) -
          Real.sinh (2 * K₁) * Real.sinh (2 * dualCoupling K₂) := by
        rw [← Real.cosh_sub]; exact Real.one_le_cosh _
      linarith
  refine lt_of_le_of_ne (kaufmanGammaAngle_nonneg K₁ (dualCoupling K₂) w) fun h0 ↦ ?_
  rw [← h0, Real.cosh_zero] at hlt1
  exact lt_irrefl 1 hlt1

private lemma integral_log_cosh_sub_cos {g : ℝ} (hg : 0 < g) :
    ∫ w in (0 : ℝ)..(2 * Real.pi), Real.log (Real.cosh g - Real.cos w) =
      2 * Real.pi * (g - Real.log 2) := by
  have hpos : ∀ w : ℝ, 0 < Real.cosh g - Real.cos w := fun w ↦ by
    have hch : 1 < Real.cosh g := Real.one_lt_cosh.mpr hg.ne'
    linarith [Real.cos_le_one w]
  have hcont : Continuous fun w : ℝ ↦ Real.log (Real.cosh g - Real.cos w) :=
    Continuous.log (by fun_prop) fun w ↦ (hpos w).ne'
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hL : Tendsto (fun N : ℕ ↦ Real.log 2 + (1 / (N : ℝ)) *
        ∑ j ∈ Finset.range N, Real.log (Real.cosh g - Real.cos ((2 * j + 1) * Real.pi / N)))
      atTop (𝓝 (Real.log 2 + (1 / (2 * Real.pi)) *
        ∫ w in (0 : ℝ)..(2 * Real.pi), Real.log (Real.cosh g - Real.cos w))) := by
    have hR := ((tendsto_riemannSum_oneD hcont hhalf).const_mul (1 / (2 * Real.pi))).const_add
      (Real.log 2)
    refine hR.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    congr 1; rw [← mul_assoc,
      show (1 / (2 * Real.pi)) * (2 * Real.pi / N) = 1 / (N : ℝ) by
        field_simp [Real.pi_ne_zero, hN0]]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 3; ring
  have hR : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * Real.log 4 +
        (2 / (N : ℝ)) * Real.log (Real.cosh ((N : ℝ) * g / 2)))
      atTop (𝓝 g) := by
    have hinv : Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h1 : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * Real.log 4) atTop (𝓝 0) := by
      simpa using hinv.mul_const (Real.log 4)
    have h2 : Tendsto (fun N : ℕ ↦ (2 / (N : ℝ)) * Real.log (Real.cosh ((N : ℝ) * g / 2)))
        atTop (𝓝 g) := by
      have hlog : ∀ N : ℕ, 1 ≤ N → (2 / (N : ℝ)) * Real.log (Real.cosh ((N : ℝ) * g / 2)) =
          g + (2 / (N : ℝ)) * (Real.log (1 + Real.exp (-((N : ℝ) * g))) - Real.log 2) := by
        intro N hN
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hexp : 2 * Real.cosh ((N : ℝ) * g / 2) =
            Real.exp ((N : ℝ) * g / 2) * (1 + Real.exp (-((N : ℝ) * g))) := by
          rw [Real.cosh_eq, mul_add, ← Real.exp_add]; ring_nf
        have hch_pos : 0 < Real.cosh ((N : ℝ) * g / 2) := Real.cosh_pos _
        have h1e_pos : 0 < 1 + Real.exp (-((N : ℝ) * g)) := by positivity
        have hlog2 := congrArg Real.log hexp
        rw [Real.log_mul (by norm_num) hch_pos.ne',
          Real.log_mul (Real.exp_pos _).ne' h1e_pos.ne', Real.log_exp] at hlog2
        have hval : Real.log (Real.cosh ((N : ℝ) * g / 2)) =
            (N : ℝ) * g / 2 + Real.log (1 + Real.exp (-((N : ℝ) * g))) - Real.log 2 := by
          linarith
        rw [hval]; field_simp [hN0]; ring
      have hrem : Tendsto (fun N : ℕ ↦
          (2 / (N : ℝ)) * (Real.log (1 + Real.exp (-((N : ℝ) * g))) - Real.log 2)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun N : ℕ ↦ Real.log (1 + Real.exp (-((N : ℝ) * g))) - Real.log 2)
            atTop (𝓝 (Real.log (1 + 0) - Real.log 2)) := by
          have hexp_t : Tendsto (fun N : ℕ ↦ Real.exp (-((N : ℝ) * g))) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp
              (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hg))
          exact ((tendsto_const_nhds.add hexp_t).log (by norm_num)).sub_const (Real.log 2)
        have h2div : Tendsto (fun N : ℕ ↦ 2 / (N : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (2 : ℝ))).mul
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        simpa using h2div.mul h0
      have hsum : Tendsto (fun N : ℕ ↦ g +
          (2 / (N : ℝ)) * (Real.log (1 + Real.exp (-((N : ℝ) * g))) - Real.log 2))
          atTop (𝓝 g) := by
        simpa using (tendsto_const_nhds (x := g)).add hrem
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact (hlog N hN).symm
    simpa using h1.add h2
  have heq_ev : ∀ᶠ N : ℕ in atTop,
      Real.log 2 + (1 / (N : ℝ)) *
        ∑ j ∈ Finset.range N, Real.log (Real.cosh g - Real.cos ((2 * j + 1) * Real.pi / N)) =
      (1 / (N : ℝ)) * Real.log 4 +
        (2 / (N : ℝ)) * Real.log (Real.cosh ((N : ℝ) * g / 2)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hodd := congrArg Real.log (prod_cosh_sub_cos_odd N hN g)
    have hprod_pos : 0 < ∏ j ∈ Finset.range N,
        (Real.cosh g - Real.cos ((2 * j + 1) * Real.pi / N)) :=
      Finset.prod_pos fun j _ ↦ hpos _
    rw [Real.log_mul (by positivity) hprod_pos.ne', Real.log_pow,
      Real.log_prod fun j _ ↦ (hpos _).ne',
      Real.log_mul (by norm_num) (sq_pos_of_pos (Real.cosh_pos _)).ne', Real.log_pow] at hodd
    have hsum_eq : ∑ j ∈ Finset.range N,
        Real.log (Real.cosh g - Real.cos ((2 * (j : ℝ) + 1) * Real.pi / N)) =
        ∑ j ∈ Finset.range N,
          Real.log (Real.cosh g - Real.cos (Real.pi * (2 * (j : ℝ) + 1) / N)) :=
      Finset.sum_congr rfl fun j _ ↦ by congr 3; ring
    push_cast at hodd
    rw [hsum_eq]
    have hdiv := congrArg ((1 / (N : ℝ)) * ·) hodd
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc] at hdiv
    field_simp [hN0] at hdiv ⊢
    linarith
  have hlim := tendsto_nhds_unique (hL.congr' heq_ev) hR
  field_simp [Real.pi_ne_zero] at hlim ⊢
  linarith

private lemma ae_Ioo_of_Ioc :
    Set.Ioo (0 : ℝ) (2 * Real.pi) ∈
      MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := by
  rw [MeasureTheory.mem_ae_iff, MeasureTheory.Measure.restrict_apply' measurableSet_Ioc]
  have hsub : (Set.Ioo (0 : ℝ) (2 * Real.pi))ᶜ ∩ Set.Ioc (0 : ℝ) (2 * Real.pi) ⊆
      {2 * Real.pi} := by
    intro x ⟨hx2, hx1⟩
    simp only [Set.mem_Ioc, Set.mem_compl_iff, Set.mem_Ioo, not_and, not_lt] at hx1 hx2
    exact le_antisymm hx1.2 (hx2 hx1.1)
  exact MeasureTheory.measure_mono_null hsub
    (Set.Subsingleton.measure_zero Set.subsingleton_singleton _)

/-- Unconditional 1D Kaufman reduction of `onsagerFreeEnergy K₁ K₂` for all `0 ≤ K₁` and
`0 < K₂` (including criticality). -/
theorem onsagerFreeEnergy_eq_kaufmanIntegral {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 < K₂) :
    onsagerFreeEnergy K₁ K₂ =
      (1 / 2 : ℝ) * Real.log (2 * Real.sinh (2 * K₂)) +
        (1 / (4 * Real.pi)) *
          ∫ w₁ in (0 : ℝ)..(2 * Real.pi), kaufmanGammaAngle K₁ (dualCoupling K₂) w₁ := by
  have hsh_pos : 0 < Real.sinh (2 * K₂) := Real.sinh_pos_iff.mpr (by linarith)
  have hcontγ : Continuous (kaufmanGammaAngle K₁ (dualCoupling K₂)) :=
    continuous_kaufmanGammaAngle K₁ (dualCoupling K₂)
  have hae : ∀ᵐ w₁ ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))),
      (∫ w₂ in (0 : ℝ)..(2 * Real.pi), Real.log (onsagerIntegrandHyp K₁ K₂ w₁ w₂)) =
        2 * Real.pi * (Real.log (Real.sinh (2 * K₂)) - Real.log 2 +
          kaufmanGammaAngle K₁ (dualCoupling K₂) w₁) := by
    filter_upwards [ae_Ioo_of_Ioc] with w₁ hw₁
    have hγ_pos : 0 < kaufmanGammaAngle K₁ (dualCoupling K₂) w₁ :=
      kaufmanGammaAngle_pos_of_mem_Ioo hK₁ hK₂ hw₁
    have hsub_pos : ∀ w₂ : ℝ,
        0 < Real.cosh (kaufmanGammaAngle K₁ (dualCoupling K₂) w₁) - Real.cos w₂ := fun w₂ ↦ by
      have hch : 1 < Real.cosh (kaufmanGammaAngle K₁ (dualCoupling K₂) w₁) :=
        Real.one_lt_cosh.mpr hγ_pos.ne'
      linarith [Real.cos_le_one w₂]
    have hpt : ∀ w₂ : ℝ, Real.log (onsagerIntegrandHyp K₁ K₂ w₁ w₂) =
        Real.log (Real.sinh (2 * K₂)) +
          Real.log (Real.cosh (kaufmanGammaAngle K₁ (dualCoupling K₂) w₁) - Real.cos w₂) := by
      intro w₂
      rw [← sinh_two_mul_cosh_kaufmanGammaAngle_sub_cos hK₂,
        Real.log_mul hsh_pos.ne' (hsub_pos w₂).ne']
    simp_rw [hpt]
    have hcont2 : Continuous fun w₂ : ℝ ↦
        Real.log (Real.cosh (kaufmanGammaAngle K₁ (dualCoupling K₂) w₁) - Real.cos w₂) :=
      Continuous.log (by fun_prop) fun w₂ ↦ (hsub_pos w₂).ne'
    rw [intervalIntegral.integral_add intervalIntegrable_const (hcont2.intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      integral_log_cosh_sub_cos hγ_pos]
    ring
  have hint_eq :
      (∫ w₁ in (0 : ℝ)..(2 * Real.pi),
          ∫ w₂ in (0 : ℝ)..(2 * Real.pi), Real.log (onsagerIntegrandHyp K₁ K₂ w₁ w₂)) =
        ∫ w₁ in (0 : ℝ)..(2 * Real.pi),
          2 * Real.pi * (Real.log (Real.sinh (2 * K₂)) - Real.log 2 +
            kaufmanGammaAngle K₁ (dualCoupling K₂) w₁) := by
    rw [intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity)]
    exact MeasureTheory.integral_congr_ae hae
  rw [onsagerFreeEnergy_def, hint_eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (hcontγ.intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    Real.log_mul (by norm_num) hsh_pos.ne']
  field_simp [Real.pi_ne_zero]
  ring

/-- Unconditional equivalence between `onsagerFreeEnergy K₁ K₂` and its $\tanh$-integral form for
all `0 ≤ K₁` and `0 < K₂` (including criticality). -/
theorem onsagerFreeEnergy_eq_tanh_of_pos {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 < K₂) :
    onsagerFreeEnergy K₁ K₂ =
      Real.log (2 * Real.cosh K₁ * Real.cosh K₂) + (1 / (8 * Real.pi ^ 2)) *
        ∫ w₁ in (0 : ℝ)..(2 * Real.pi), ∫ w₂ in (0 : ℝ)..(2 * Real.pi),
          Real.log (onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) w₁ w₂) := by
  have hc1 : 0 < Real.cosh K₁ := Real.cosh_pos K₁
  have hc2 : 0 < Real.cosh K₂ := Real.cosh_pos K₂
  have hc12 : 0 < (Real.cosh K₁ * Real.cosh K₂) ^ 2 := by positivity
  have hsh_pos : 0 < Real.sinh (2 * K₂) := Real.sinh_pos_iff.mpr (by linarith)
  have hcontγ : Continuous (kaufmanGammaAngle K₁ (dualCoupling K₂)) :=
    continuous_kaufmanGammaAngle K₁ (dualCoupling K₂)
  have hae : ∀ᵐ w₁ ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))),
      (∫ w₂ in (0 : ℝ)..(2 * Real.pi),
          Real.log (onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) w₁ w₂)) =
        2 * Real.pi * (Real.log (Real.sinh (2 * K₂)) - Real.log 2 -
          2 * Real.log (Real.cosh K₁ * Real.cosh K₂) +
          kaufmanGammaAngle K₁ (dualCoupling K₂) w₁) := by
    filter_upwards [ae_Ioo_of_Ioc] with w₁ hw₁
    have hγ_pos : 0 < kaufmanGammaAngle K₁ (dualCoupling K₂) w₁ :=
      kaufmanGammaAngle_pos_of_mem_Ioo hK₁ hK₂ hw₁
    have hsub_pos : ∀ w₂ : ℝ,
        0 < Real.cosh (kaufmanGammaAngle K₁ (dualCoupling K₂) w₁) - Real.cos w₂ := fun w₂ ↦ by
      have hch : 1 < Real.cosh (kaufmanGammaAngle K₁ (dualCoupling K₂) w₁) :=
        Real.one_lt_cosh.mpr hγ_pos.ne'
      linarith [Real.cos_le_one w₂]
    have hpt : ∀ w₂ : ℝ,
        Real.log (onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) w₁ w₂) =
          Real.log (Real.sinh (2 * K₂)) - 2 * Real.log (Real.cosh K₁ * Real.cosh K₂) +
            Real.log (Real.cosh (kaufmanGammaAngle K₁ (dualCoupling K₂) w₁) - Real.cos w₂) := by
      intro w₂
      have hmul := onsagerIntegrandHyp_eq_tanh K₁ K₂ w₁ w₂
      have hH : 0 < onsagerIntegrandHyp K₁ K₂ w₁ w₂ := by
        rw [← sinh_two_mul_cosh_kaufmanGammaAngle_sub_cos hK₂]
        exact mul_pos hsh_pos (hsub_pos w₂)
      have hT : 0 < onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) w₁ w₂ := by nlinarith
      have hl := congrArg Real.log hmul
      rw [Real.log_mul hc12.ne' hT.ne', Real.log_pow,
        ← sinh_two_mul_cosh_kaufmanGammaAngle_sub_cos hK₂,
        Real.log_mul hsh_pos.ne' (hsub_pos w₂).ne'] at hl
      push_cast at hl
      linarith
    simp_rw [hpt]
    have hcont2 : Continuous fun w₂ : ℝ ↦
        Real.log (Real.cosh (kaufmanGammaAngle K₁ (dualCoupling K₂) w₁) - Real.cos w₂) :=
      Continuous.log (by fun_prop) fun w₂ ↦ (hsub_pos w₂).ne'
    rw [intervalIntegral.integral_add intervalIntegrable_const (hcont2.intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      integral_log_cosh_sub_cos hγ_pos]
    ring
  have hint_eq :
      (∫ w₁ in (0 : ℝ)..(2 * Real.pi), ∫ w₂ in (0 : ℝ)..(2 * Real.pi),
          Real.log (onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) w₁ w₂)) =
        ∫ w₁ in (0 : ℝ)..(2 * Real.pi),
          2 * Real.pi * (Real.log (Real.sinh (2 * K₂)) - Real.log 2 -
            2 * Real.log (Real.cosh K₁ * Real.cosh K₂) +
            kaufmanGammaAngle K₁ (dualCoupling K₂) w₁) := by
    rw [intervalIntegral.integral_of_le (by positivity),
      intervalIntegral.integral_of_le (by positivity)]
    exact MeasureTheory.integral_congr_ae hae
  rw [onsagerFreeEnergy_eq_kaufmanIntegral hK₁ hK₂, hint_eq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const (hcontγ.intervalIntegrable _ _),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    show 2 * Real.cosh K₁ * Real.cosh K₂ = 2 * (Real.cosh K₁ * Real.cosh K₂) by ring,
    Real.log_mul (by norm_num) (mul_pos hc1 hc2).ne',
    Real.log_mul (by norm_num) hsh_pos.ne']
  field_simp [Real.pi_ne_zero]
  ring

/-- Sector-level thermodynamic limit $\frac{1}{NM}\ln((2\cosh K_1 \cosh K_2)^{NM}
\sqrt{\det A_{\pm 1, -1}}) \to \mathrm{onsagerFreeEnergy}(K_1, K_2)$ valid unconditionally
for all `0 ≤ K₁` and `0 < K₂`. -/
theorem tendsto_sector_freeEnergy_kaufman {K₁ K₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 < K₂)
    (pos : Bool) :
    Tendsto (fun p : ℕ × ℕ ↦
        (1 / ((p.1 : ℝ) * p.2)) * Real.log ((2 * Real.cosh K₁ * Real.cosh K₂) ^ (p.1 * p.2) *
          Real.sqrt ((kasteleynIsingMat p.2 p.1 (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ)
            (if pos then (-1 : ℂ) else 1) (-1)).det.re)))
      (atTop ×ˢ atTop) (𝓝 (onsagerFreeEnergy K₁ K₂)) := by
  let s₁ : ℂ := if pos then (-1 : ℂ) else 1
  let θ₁ : ℝ := if s₁ = 1 then 0 else 1 / 2
  have hθ₁ : θ₁ ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [θ₁]; split_ifs <;> constructor <;> norm_num
  have hsh_pos : 0 < 2 * Real.sinh (2 * K₂) :=
    mul_pos (by norm_num) (Real.sinh_pos_iff.mpr (by linarith))
  let γ : ℝ → ℝ := kaufmanGammaAngle K₁ (dualCoupling K₂)
  have hriem : Tendsto (fun p : ℕ × ℕ ↦
        (1 / (4 * Real.pi)) * ((2 * Real.pi / p.2) * ∑ r ∈ Finset.range p.2,
          γ (((r : ℝ) + θ₁) * (2 * Real.pi / p.2))))
      (atTop ×ˢ atTop) (𝓝 ((1 / (4 * Real.pi)) * ∫ w in (0 : ℝ)..(2 * Real.pi), γ w)) :=
    ((tendsto_riemannSum_oneD (continuous_kaufmanGammaAngle K₁ (dualCoupling K₂)) hθ₁).comp
      tendsto_snd).const_mul (1 / (4 * Real.pi))
  have hrem_nn : ∀ p : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 →
      0 ≤ (1 / ((p.1 : ℝ) * p.2)) * ∑ r : Fin p.2,
        Real.log (1 + Real.exp (-((p.1 : ℝ) * γ (kasteleynSectorAngle p.2 s₁ r.val)))) := by
    intro p _ _
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦ Real.log_nonneg ?_)
    linarith [Real.exp_pos (-((p.1 : ℝ) * γ (kasteleynSectorAngle p.2 s₁ r.val)))]
  have hrem_ub : ∀ p : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 →
      (1 / ((p.1 : ℝ) * p.2)) * ∑ r : Fin p.2,
        Real.log (1 + Real.exp (-((p.1 : ℝ) * γ (kasteleynSectorAngle p.2 s₁ r.val)))) ≤
      Real.log 2 / (p.1 : ℝ) := by
    intro p hN hM
    have hN0 : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hM0 : (p.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hle : ∑ r : Fin p.2,
        Real.log (1 + Real.exp (-((p.1 : ℝ) * γ (kasteleynSectorAngle p.2 s₁ r.val)))) ≤
        (p.2 : ℝ) * Real.log 2 := by
      calc ∑ r : Fin p.2,
            Real.log (1 + Real.exp (-((p.1 : ℝ) * γ (kasteleynSectorAngle p.2 s₁ r.val))))
          ≤ ∑ _r : Fin p.2, Real.log 2 := Finset.sum_le_sum fun r _ ↦ Real.log_le_log
              (by positivity) (by
                have hγ0 : 0 ≤ γ (kasteleynSectorAngle p.2 s₁ r.val) :=
                  kaufmanGammaAngle_nonneg _ _ _
                have hexp : Real.exp (-((p.1 : ℝ) * γ (kasteleynSectorAngle p.2 s₁ r.val))) ≤ 1 :=
                  Real.exp_le_one_iff.mpr (by nlinarith)
                linarith)
        _ = (p.2 : ℝ) * Real.log 2 := by simp
    calc (1 / ((p.1 : ℝ) * p.2)) * _ ≤ (1 / ((p.1 : ℝ) * p.2)) * ((p.2 : ℝ) * Real.log 2) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = Real.log 2 / (p.1 : ℝ) := by field_simp [hN0, hM0]
  have hrem : Tendsto (fun p : ℕ × ℕ ↦
        (1 / ((p.1 : ℝ) * p.2)) * ∑ r : Fin p.2,
          Real.log (1 + Real.exp (-((p.1 : ℝ) * γ (kasteleynSectorAngle p.2 s₁ r.val)))))
      (atTop ×ˢ atTop) (𝓝 0) := by
    have hbound : Tendsto (fun p : ℕ × ℕ ↦ Real.log 2 / (p.1 : ℝ)) (atTop ×ˢ atTop) (𝓝 0) :=
      ((tendsto_const_nhds (x := Real.log 2)).div_atTop tendsto_natCast_atTop_atTop).comp
        tendsto_fst
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_
    · filter_upwards [(eventually_ge_atTop 1).prod_mk (eventually_ge_atTop 1)] with p ⟨hN, hM⟩
      exact hrem_nn p hN hM
    · filter_upwards [(eventually_ge_atTop 1).prod_mk (eventually_ge_atTop 1)] with p ⟨hN, hM⟩
      exact hrem_ub p hN hM
  have htot := ((tendsto_const_nhds (x := (1 / 2 : ℝ) * Real.log (2 * Real.sinh (2 * K₂)))).add
    hriem).add hrem
  rw [add_zero, ← onsagerFreeEnergy_eq_kaufmanIntegral hK₁ hK₂] at htot
  refine htot.congr' ?_
  filter_upwards [(eventually_ge_atTop 1).prod_mk (eventually_ge_atTop 1)] with p ⟨hN, hM⟩
  have hN0 : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM0 : (p.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsqrt := kasteleyn_sqrt_sector_eq hM hN pos (Or.inr rfl) K₁ hK₂
  simp only [show (-1 : ℂ) ≠ 1 by norm_num, ↓reduceIte] at hsqrt
  have hprod_pos : 0 < (2 * Real.sinh (2 * K₂)) ^ (((p.1 * p.2 : ℕ) : ℝ) / 2) *
      ∏ r : Fin p.2, (2 * Real.cosh (((p.1 : ℝ) / 2) *
        kaufmanSectorGamma p.2 pos K₁ (dualCoupling K₂) r)) :=
    mul_pos (Real.rpow_pos_of_pos hsh_pos _)
      (Finset.prod_pos fun r _ ↦ mul_pos (by norm_num) (Real.cosh_pos _))
  rw [hsqrt, abs_of_pos hprod_pos]
  have hcosh_eq : ∀ r : Fin p.2,
      2 * Real.cosh (((p.1 : ℝ) / 2) * kaufmanSectorGamma p.2 pos K₁ (dualCoupling K₂) r) =
        Real.exp (((p.1 : ℝ) / 2) * γ (kasteleynSectorAngle p.2 s₁ r.val)) *
          (1 + Real.exp (-((p.1 : ℝ) * γ (kasteleynSectorAngle p.2 s₁ r.val)))) := by
    intro r
    have hch_base : Real.cosh (kaufmanSectorGamma p.2 pos K₁ (dualCoupling K₂) r) =
        Real.cosh (γ (kasteleynSectorAngle p.2 s₁ r.val)) := by
      dsimp only [γ]
      cases pos
      · by_cases hr0 : r.val = 0
        · simp only [kaufmanSectorGamma_def, Bool.false_eq_true, ↓reduceIte, hr0, s₁,
            kasteleynSectorAngle_def, Nat.cast_zero, mul_zero, zero_div, cosh_kaufmanGammaAngle,
            Real.cos_zero, show 2 * (K₁ - dualCoupling K₂) = 2 * K₁ - 2 * dualCoupling K₂ by ring]
          rw [Real.cosh_sub]; ring
        · simp only [kaufmanSectorGamma_def, Bool.false_eq_true, ↓reduceIte, hr0, s₁,
            kasteleynSectorAngle_def]
          congr 2; push_cast; ring
      · simp only [kaufmanSectorGamma_def, ↓reduceIte, s₁, kasteleynSectorAngle_def,
          show (-1 : ℂ) ≠ 1 by norm_num]
        congr 2; push_cast; ring
    have habs : |kaufmanSectorGamma p.2 pos K₁ (dualCoupling K₂) r| =
        γ (kasteleynSectorAngle p.2 s₁ r.val) := by
      have h1 : Real.cosh |kaufmanSectorGamma p.2 pos K₁ (dualCoupling K₂) r| =
          Real.cosh (γ (kasteleynSectorAngle p.2 s₁ r.val)) := by rwa [Real.cosh_abs]
      have h2 := congrArg Real.arcosh h1
      rwa [Real.arcosh_cosh (abs_nonneg _),
        Real.arcosh_cosh (kaufmanGammaAngle_nonneg _ _ _)] at h2
    have hch : Real.cosh (((p.1 : ℝ) / 2) * kaufmanSectorGamma p.2 pos K₁ (dualCoupling K₂) r) =
        Real.cosh (((p.1 : ℝ) / 2) * γ (kasteleynSectorAngle p.2 s₁ r.val)) := by
      rw [← Real.cosh_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (p.1 : ℝ) / 2), habs]
    rw [hch, Real.cosh_eq, mul_add, ← Real.exp_add]
    ring_nf
  have hlog_eq : Real.log ((2 * Real.sinh (2 * K₂)) ^ (((p.1 * p.2 : ℕ) : ℝ) / 2) *
        ∏ r : Fin p.2, (2 * Real.cosh (((p.1 : ℝ) / 2) *
          kaufmanSectorGamma p.2 pos K₁ (dualCoupling K₂) r))) =
      (((p.1 * p.2 : ℕ) : ℝ) / 2) * Real.log (2 * Real.sinh (2 * K₂)) +
        ∑ r : Fin p.2, (((p.1 : ℝ) / 2) * γ (kasteleynSectorAngle p.2 s₁ r.val) +
          Real.log (1 + Real.exp (-((p.1 : ℝ) * γ (kasteleynSectorAngle p.2 s₁ r.val))))) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos hsh_pos _).ne'
        (Finset.prod_pos fun r _ ↦ mul_pos (by norm_num) (Real.cosh_pos _)).ne',
      Real.log_rpow hsh_pos,
      Real.log_prod fun r _ ↦ (mul_pos (by norm_num) (Real.cosh_pos _)).ne']
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hcosh_eq r, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  rw [hlog_eq, Finset.sum_add_distrib, mul_add, mul_add, ← add_assoc]
  congr 1
  · congr 1
    · push_cast; field_simp [hN0, hM0]
    · rw [Fin.sum_univ_eq_sum_range (fun r ↦ ((p.1 : ℝ) / 2) *
          γ (kasteleynSectorAngle p.2 s₁ r)) p.2, ← Finset.mul_sum,
        show (1 / ((p.1 : ℝ) * p.2)) * (((p.1 : ℝ) / 2) *
            ∑ r ∈ Finset.range p.2, γ (kasteleynSectorAngle p.2 s₁ r)) =
          (1 / (4 * Real.pi)) * ((2 * Real.pi / p.2) *
            ∑ r ∈ Finset.range p.2, γ (kasteleynSectorAngle p.2 s₁ r)) by
          field_simp [hN0, hM0, Real.pi_ne_zero]; ring]
      congr 2; refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 1; dsimp only [θ₁]; rw [kasteleynSectorAngle_def]; split_ifs <;> ring

end Papers.arxiv_2504_09661

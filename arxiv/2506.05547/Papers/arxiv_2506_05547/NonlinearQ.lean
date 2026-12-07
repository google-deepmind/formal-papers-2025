module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. S. Lonardoni, F. Natali, "On the orbital
   stability of periodic snoidal waves for the $\phi^4$-equation", arXiv:2506.05547v4,
   https://arxiv.org/abs/2506.05547v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import Papers.arxiv_2506_05547.Defs
public import Papers.arxiv_2506_05547.SemigroupC0

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# 1D Periodic Sobolev Algebra and Cubic Nonlinearity $Q$ for `arXiv:2506.05547`

This module formalizes the 1D periodic Sobolev embedding $H^1_{\mathrm{per}}([0, L]) \hookrightarrow
C(\mathbb{T}_1, \mathbb{R})$, the bilinear multiplication $H^1_{\mathrm{per}} \times
L^2_{\mathrm{per}} \to L^2_{\mathrm{per}}$, the Banach algebra multiplication on
$H^1_{\mathrm{per}}([0, L])$, and the cubic nonlinearity
$Q(\phi, \psi) = (0, \partial_x(\phi - \phi^3))$ with its domain regularity, growth bound, and
local Lipschitz bound `\eqref{eq7.1.lemma}` (lines 363–390) in
`klein-gordon-cubic4.tex`.

## Main declarations

* `Papers.«arxiv-2506.05547».sobolevH1LInfConst`, `sobolevH1LInfConst_pos`,
  `contRepOfH1`, `contRepOfH1_ae_eq_and_bound`: 1D periodic Sobolev embedding
  $H^1_{\mathrm{per}}([0, L]) \hookrightarrow C(\mathbb{T}_1, \mathbb{R}) \cap L^\infty$.
* `Papers.«arxiv-2506.05547».mulH1L2`, `mulH1L2CLM`, `mulH1L2CLM_apply`, `mulH1L2CLM_comm_H1`,
  `inner_mulH1L2_dxCLM_leibniz`: continuous bilinear $H^1_{\mathrm{per}} \times L^2_{\mathrm{per}}$
  multiplication and weak Leibniz product rule.
* `Papers.«arxiv-2506.05547».mulH1`, `dxCLM_mulH1`, `toLower_mulH1`, `norm_mulH1_le`,
  `mulH1_ae_eq`, `continuous_mulH1`: Banach algebra multiplication on $H^1_{\mathrm{per}}([0, L])$.
* `Papers.«arxiv-2506.05547».nonlinearQ`, `nonlinearQ_def`, `nonlinearQ_lipschitzOn_ball`,
  `continuous_nonlinearQ`, `norm_nonlinearQ_le_of_h1_bound`,
  `nonlinearQ_mem_domain_and_continuous_generator`: cubic nonlinearity $Q$ on
  $X = H^2_{\mathrm{per}, m} \times L^2_{\mathrm{per}, m}$ and its local Lipschitz and domain
  estimates.

## Source correspondence

* `klein-gordon-cubic4.tex`, Lemma 2.2 (`\label{lwpthm1}`,
  lines 363–390): `nonlinearQ`, `nonlinearQ_mem_domain_and_continuous_generator`,
  `nonlinearQ_lipschitzOn_ball`.

## Formalization notes

None in this module; see `Papers.«arxiv-2506.05547».ErrataSemigroup` for Lemma 2.1
(`\label{lemmaC0}`) and `Papers.«arxiv-2506.05547».Errata` for Proposition 3.1 (`\label{prop.WS}`),
Lemma 3.3 (`\label{2eigenvalues}`), and Remark 4.3 (`\label{KF4}`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2506_05547

/-! ### 1. 1D Periodic Sobolev Embedding and Bilinear Multiplication -/

section CubicNonlinearity

private theorem summable_inv_one_add_periodicFreqSq_one {L : ℝ} (hL : 0 < L) :
    Summable fun k : Fin 1 → ℤ ↦ (1 + periodicFreqSq L k)⁻¹ := by
  rw [← (Equiv.piUnique (fun _ : Fin 1 ↦ ℤ)).symm.summable_iff,
    summable_int_iff_summable_nat_and_neg]
  have hnat : Summable fun n : ℕ ↦ (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)⁻¹ := by
    have hdom : Summable fun n : ℕ ↦
        (if n = 0 then (1 : ℝ) else 0) + (L / (2 * Real.pi)) ^ 2 * (1 / (n : ℝ) ^ 2) :=
      (summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp at hn; simp [hn]).add
        ((Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2)).mul_left ((L / (2 * Real.pi)) ^ 2))
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hdom
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
      have hpi : 0 < 2 * Real.pi / L := div_pos (by positivity) hL
      have hlow : (2 * Real.pi / L) ^ 2 * (n : ℝ) ^ 2 ≤ 1 + (2 * Real.pi * (n : ℝ) / L) ^ 2 := by
        have heq : (2 * Real.pi * (n : ℝ) / L) ^ 2 = (2 * Real.pi / L) ^ 2 * (n : ℝ) ^ 2 := by ring
        linarith
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hn.ne', zero_add]
      calc (1 + (2 * Real.pi * (n : ℝ) / L) ^ 2)⁻¹
          ≤ ((2 * Real.pi / L) ^ 2 * (n : ℝ) ^ 2)⁻¹ := inv_anti₀ (by positivity) hlow
        _ = (L / (2 * Real.pi)) ^ 2 * (1 / (n : ℝ) ^ 2) := by
            field_simp [hL.ne', Real.pi_ne_zero, hn0.ne']
  refine ⟨hnat.congr fun n ↦ ?_, hnat.congr fun n ↦ ?_⟩
  · simp [periodicFreqSq_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  · simp [periodicFreqSq_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]; ring

/-- Embedding constant for
$H^1_{\mathrm{per}}([0, L]) \hookrightarrow L^\infty_{\mathrm{per}}([0, L])$. -/
def sobolevH1LInfConst (L : ℝ) : ℝ :=
  Real.sqrt (2 * (∑' k : Fin 1 → ℤ, (1 + periodicFreqSq L k)⁻¹) / L)

/-- Positivity of `sobolevH1LInfConst`. -/
theorem sobolevH1LInfConst_pos (L : ℝ) [hL : Fact (0 < L)] :
    0 < sobolevH1LInfConst L := by
  rw [sobolevH1LInfConst, Real.sqrt_pos]
  have hsum : 0 < ∑' k : Fin 1 → ℤ, (1 + periodicFreqSq L k)⁻¹ :=
    lt_of_lt_of_le (by simp : (0 : ℝ) < (1 + periodicFreqSq (d := 1) L 0)⁻¹)
      ((summable_inv_one_add_periodicFreqSq_one hL.out).le_tsum 0 fun k _ ↦
        inv_nonneg.2 (by simpa using (one_add_periodicFreqSq_pow_pos L 1 k).le))
  exact div_pos (mul_pos zero_lt_two hsum) hL.out

private theorem summable_abs_coeffs_of_one {L : ℝ} [hL : Fact (0 < L)] (u : HPer L 1) :
    Summable (fun k : Fin 1 → ℤ ↦ |torusCosCoeff u.val k| + |torusSinCoeff u.val k|) ∧
      ∑' k : Fin 1 → ℤ, (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) ≤
        sobolevH1LInfConst L * ‖u‖ := by
  have hsum_inv := summable_inv_one_add_periodicFreqSq_one hL.out
  have hquad : ∀ v : HPer L 1,
      Summable (fun k : Fin 1 → ℤ ↦ |torusCosCoeff v.val k| + |torusSinCoeff v.val k|) ∧
        ∑' k : Fin 1 → ℤ, (|torusCosCoeff v.val k| + |torusSinCoeff v.val k|) ≤
          (1 / 2 : ℝ) * ‖v‖ ^ 2 + (∑' k : Fin 1 → ℤ, (1 + periodicFreqSq L k)⁻¹) / L := by
    intro v
    have hpt (k : Fin 1 → ℤ) :
        |torusCosCoeff v.val k| + |torusSinCoeff v.val k| ≤
          (1 / 2 : ℝ) * (L ^ 1 * (1 + periodicFreqSq L k) ^ 1 *
            (torusCosCoeff v.val k ^ 2 + torusSinCoeff v.val k ^ 2)) +
          L⁻¹ * (1 + periodicFreqSq L k)⁻¹ := by
      let w : ℝ := L * (1 + periodicFreqSq L k)
      have hw : 0 < w := mul_pos hL.out (by simpa using one_add_periodicFreqSq_pow_pos L 1 k)
      have hamgm (a : ℝ) : |a| ≤ (w * a ^ 2 + w⁻¹) / 2 := by
        have hsq := two_mul_le_add_sq (Real.sqrt w * |a|) (Real.sqrt w⁻¹)
        rw [mul_pow, Real.sq_sqrt hw.le, sq_abs, Real.sq_sqrt (inv_nonneg.2 hw.le)] at hsq
        have hmul : Real.sqrt w * |a| * Real.sqrt w⁻¹ = |a| := by
          rw [mul_right_comm, ← Real.sqrt_mul hw.le, mul_inv_cancel₀ hw.ne', Real.sqrt_one, one_mul]
        linarith
      have hwinv : w⁻¹ = L⁻¹ * (1 + periodicFreqSq L k)⁻¹ := by dsimp only [w]; rw [mul_inv]
      have hc := hamgm (torusCosCoeff v.val k); have hs := hamgm (torusSinCoeff v.val k)
      rw [pow_one, pow_one]
      have hcomb : |torusCosCoeff v.val k| + |torusSinCoeff v.val k| ≤
          (1 / 2 : ℝ) * (w * (torusCosCoeff v.val k ^ 2 + torusSinCoeff v.val k ^ 2)) + w⁻¹ := by
        linarith
      rwa [hwinv] at hcomb
    have h1 := ((PeriodicSobolev.hasSum_norm_sq v).summable.mul_left (1 / 2 : ℝ))
    have h2 := hsum_inv.mul_left L⁻¹
    have hs := Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt (h1.add h2)
    refine ⟨hs, ?_⟩
    have hts := hs.tsum_le_tsum hpt (h1.add h2)
    rw [Summable.tsum_add h1 h2, tsum_mul_left, tsum_mul_left,
      (PeriodicSobolev.hasSum_norm_sq v).tsum_eq] at hts
    linarith [show L⁻¹ * (∑' k : Fin 1 → ℤ, (1 + periodicFreqSq L k)⁻¹) =
      (∑' k : Fin 1 → ℤ, (1 + periodicFreqSq L k)⁻¹) / L by ring]
  refine ⟨(hquad u).1, ?_⟩
  by_cases hu0 : ‖u‖ = 0
  · have hu : u = 0 := norm_eq_zero.1 hu0; subst hu
    have h0 := (ae_periodicBoxMeasure_iff hL.out).1 (Lp.coeFn_zero ℝ 2 (periodicBoxMeasure 1 L))
    simp only [PeriodicSobolev.val_zero, torusCosCoeff_def, torusSinCoeff_def, smul_eq_mul,
      norm_zero, mul_zero]
    have h0_int (g : UnitAddTorus (Fin 1) → ℝ) :
        ∫ x : UnitAddTorus (Fin 1), g x *
          ((0 : Lp ℝ 2 (periodicBoxMeasure 1 L)) : UnitAddTorus (Fin 1) → ℝ) x = 0 := by
      have hae : (fun x ↦ g x *
          ((0 : Lp ℝ 2 (periodicBoxMeasure 1 L)) : UnitAddTorus (Fin 1) → ℝ) x) =ᵐ[volume] 0 := by
        filter_upwards [h0] with x hx
        rw [hx, Pi.zero_apply, mul_zero]
      rw [integral_congr_ae hae]
      simp only [Pi.zero_apply, integral_zero]
    simp only [h0_int, abs_zero, add_zero, tsum_zero, le_rfl]
  · have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    let C := sobolevH1LInfConst L; have hC_pos : 0 < C := sobolevH1LInfConst_pos L
    let t : ℝ := C / ‖u‖; have ht_pos : 0 < t := div_pos hC_pos hu_pos
    have htu := (hquad (t • u)).2
    have htsum_smul : ∑' k : Fin 1 → ℤ,
        (|torusCosCoeff (t • u).val k| + |torusSinCoeff (t • u).val k|) =
        t * ∑' k : Fin 1 → ℤ, (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) := by
      rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
      rw [PeriodicSobolev.val_smul, torusCosCoeff_smul_periodic hL.out,
        torusSinCoeff_smul_periodic hL.out, abs_mul, abs_mul, abs_of_pos ht_pos]; ring
    rw [htsum_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, div_mul_cancel₀ C hu0] at htu
    have hCsq : C ^ 2 = 2 * (∑' k : Fin 1 → ℤ, (1 + periodicFreqSq L k)⁻¹) / L :=
      Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two (tsum_nonneg fun k ↦
        inv_nonneg.2 (by simpa using (one_add_periodicFreqSq_pow_pos L 1 k).le))) hL.out.le)
    have hhalf : (1 / 2 : ℝ) * C ^ 2 +
        (∑' k : Fin 1 → ℤ, (1 + periodicFreqSq L k)⁻¹) / L = C ^ 2 := by rw [hCsq]; ring
    have hdiv : ∑' k : Fin 1 → ℤ, (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) ≤
        C ^ 2 / t := (le_div_iff₀' ht_pos).2 (by linarith [htu, hhalf])
    rwa [show C ^ 2 / t = C * ‖u‖ by dsimp only [t]; field_simp [hC_pos.ne', hu0]] at hdiv

private theorem neg_mode1_ne_self {k : Fin 1 → ℤ} (hk : k ≠ 0) : -k ≠ k := by
  intro h; apply hk
  have h0 : (-k) 0 = k 0 := congrFun h 0
  simp only [Pi.neg_apply] at h0
  have hk0 : k 0 = 0 := by omega
  ext i; rw [Subsingleton.elim i 0]; exact hk0

private def fourierTermVal {L : ℝ} {m : ℕ} (u : HPer L m) (k : Fin 1 → ℤ) :
    UnitAddTorus (Fin 1) → ℝ :=
  fun x ↦ torusCosCoeff u.val k * (mFourier k x).re - torusSinCoeff u.val k * (mFourier k x).im

private theorem continuous_fourierTermVal {L : ℝ} {m : ℕ} (u : HPer L m) (k : Fin 1 → ℤ) :
    Continuous (fourierTermVal u k) := by
  change Continuous fun x ↦
    torusCosCoeff u.val k * (mFourier k x).re - torusSinCoeff u.val k * (mFourier k x).im
  fun_prop

private theorem norm_fourierTermVal_le {L : ℝ} {m : ℕ} (u : HPer L m) (k : Fin 1 → ℤ)
    (x : UnitAddTorus (Fin 1)) :
    ‖fourierTermVal u k x‖ ≤ |torusCosCoeff u.val k| + |torusSinCoeff u.val k| := by
  dsimp only [fourierTermVal]; rw [Real.norm_eq_abs]
  have hm : ‖mFourier k x‖ ≤ 1 := (UnitAddTorus.norm_mFourier_apply k x).le
  have hre : |(mFourier k x).re| ≤ 1 := (Complex.abs_re_le_norm _).trans hm
  have him : |(mFourier k x).im| ≤ 1 := (Complex.abs_im_le_norm _).trans hm
  calc |torusCosCoeff u.val k * (mFourier k x).re - torusSinCoeff u.val k * (mFourier k x).im|
      ≤ |torusCosCoeff u.val k| * |(mFourier k x).re| +
          |torusSinCoeff u.val k| * |(mFourier k x).im| := by
        rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
    _ ≤ |torusCosCoeff u.val k| * 1 + |torusSinCoeff u.val k| * 1 := by gcongr
    _ = _ := by ring

private theorem torusCoeff_fourierTermVal {L : ℝ} {m : ℕ} (u : HPer L m) (k n : Fin 1 → ℤ) :
    torusCosCoeff (fourierTermVal u k) n =
      (1 / 2 : ℝ) * ((if k = n then torusCosCoeff u.val k else 0) +
        (if -k = n then torusCosCoeff u.val k else 0)) ∧
    torusSinCoeff (fourierTermVal u k) n =
      (1 / 2 : ℝ) * ((if k = n then torusSinCoeff u.val k else 0) -
        (if -k = n then torusSinCoeff u.val k else 0)) := by
  let a := torusCosCoeff u.val k; let b := torusSinCoeff u.val k
  have hint_m (j : Fin 1 → ℤ) : ∫ x : UnitAddTorus (Fin 1), mFourier j x =
      if j = 0 then 1 else 0 := by
    have h := TauCeti.UnitAddTorus.mFourierCoeff_mFourier j 0
    simpa only [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero, mFourier_zero,
      ContinuousMap.one_apply, smul_eq_mul, one_mul, Pi.single_apply, eq_comm] using h
  have hpt (x : UnitAddTorus (Fin 1)) :
      mFourier (-n) x * (fourierTermVal u k x : ℂ) =
        (((a : ℂ) + (b : ℂ) * Complex.I) / 2) * mFourier (k - n) x +
          (((a : ℂ) - (b : ℂ) * Complex.I) / 2) * mFourier (-k - n) x := by
    have hreal : (fourierTermVal u k x : ℂ) =
        (((a : ℂ) + (b : ℂ) * Complex.I) * mFourier k x +
          ((a : ℂ) - (b : ℂ) * Complex.I) * mFourier (-k) x) / 2 := by
      have hconj : mFourier (-k) x = star (mFourier k x) := by rw [mFourier_neg]; rfl
      rw [hconj, Complex.star_def]
      apply Complex.ext
      · simp [fourierTermVal, a, b, Complex.add_re, Complex.sub_re, Complex.mul_re]
      · simp [fourierTermVal, a, b, Complex.add_im, Complex.sub_im, Complex.mul_im]; ring
    rw [hreal, sub_eq_add_neg k n, sub_eq_add_neg (-k) n, mFourier_add, mFourier_add]; ring
  have hint_c :
      ∫ x : UnitAddTorus (Fin 1), mFourier (-n) x * (fourierTermVal u k x : ℂ) =
        (((a : ℂ) + (b : ℂ) * Complex.I) / 2) * (if k = n then 1 else 0) +
          (((a : ℂ) - (b : ℂ) * Complex.I) / 2) * (if -k = n then 1 else 0) := by
    simp_rw [hpt]
    have hi1 : Integrable (fun x : UnitAddTorus (Fin 1) ↦
        (((a : ℂ) + (b : ℂ) * Complex.I) / 2) * mFourier (k - n) x) :=
      (by fun_prop : Continuous _).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hi2 : Integrable (fun x : UnitAddTorus (Fin 1) ↦
        (((a : ℂ) - (b : ℂ) * Complex.I) / 2) * mFourier (-k - n) x) :=
      (by fun_prop : Continuous _).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, hint_m (k - n),
      hint_m (-k - n)]
    simp only [sub_eq_zero]
  have hint_f : Integrable fun x : UnitAddTorus (Fin 1) ↦
      mFourier (-n) x * (fourierTermVal u k x : ℂ) :=
    ((mFourier (-n)).continuous.mul
      (Complex.continuous_ofReal.comp
        (continuous_fourierTermVal u k))).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hre_int : ∫ x, (mFourier (-n) x).re * fourierTermVal u k x =
      (∫ x, mFourier (-n) x * (fourierTermVal u k x : ℂ)).re := by
    simpa [smul_eq_mul] using Complex.reCLM.integral_comp_comm hint_f
  have him_int : ∫ x, (mFourier (-n) x).im * fourierTermVal u k x =
      (∫ x, mFourier (-n) x * (fourierTermVal u k x : ℂ)).im := by
    simpa [smul_eq_mul] using Complex.imCLM.integral_comp_comm hint_f
  have hre : torusCosCoeff (fourierTermVal u k) n =
      ∫ x, (mFourier (-n) x).re * fourierTermVal u k x := by simp [torusCosCoeff_def]
  have him : torusSinCoeff (fourierTermVal u k) n =
      ∫ x, (mFourier (-n) x).im * fourierTermVal u k x := by simp [torusSinCoeff_def]
  refine ⟨?_, ?_⟩
  · rw [hre, hre_int, hint_c]
    by_cases h1 : k = n <;> by_cases h2 : -k = n <;> by_cases h3 : -n = n <;>
      simp [h1, h2, h3, a, b, Complex.add_re, Complex.sub_re, Complex.mul_re] <;> ring
  · rw [him, him_int, hint_c]
    by_cases h1 : k = n <;> by_cases h2 : -k = n <;> by_cases h3 : -n = n <;>
      simp [h1, h2, h3, a, b, Complex.add_im, Complex.sub_im, Complex.mul_im] <;> ring

private theorem torusCoeff_finset_fourierTermVal {L : ℝ} {m : ℕ} (u : HPer L m)
    {S : Finset (Fin 1 → ℤ)} (hsymm : ∀ k, k ∈ S ↔ -k ∈ S) (n : Fin 1 → ℤ) :
    torusCosCoeff (fun x ↦ ∑ k ∈ S, fourierTermVal u k x) n =
      (if n ∈ S then torusCosCoeff u.val n else 0) ∧
    torusSinCoeff (fun x ↦ ∑ k ∈ S, fourierTermVal u k x) n =
      (if n ∈ S then torusSinCoeff u.val n else 0) := by
  have hint (k : Fin 1 → ℤ) : Integrable (fourierTermVal u k) :=
    (continuous_fourierTermVal u k).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hsum_int (T : Finset (Fin 1 → ℤ)) : Integrable (fun x ↦ ∑ k ∈ T, fourierTermVal u k x) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      have heq : (fun x ↦ ∑ k ∈ insert a s, fourierTermVal u k x) =
          fourierTermVal u a + fun x ↦ ∑ k ∈ s, fourierTermVal u k x := by
        ext x; simp [Finset.sum_insert ha]
      rw [heq]; exact (hint a).add ih
  have hsum_coeff : ∀ T : Finset (Fin 1 → ℤ),
      torusCosCoeff (fun x ↦ ∑ k ∈ T, fourierTermVal u k x) n =
        ∑ k ∈ T, torusCosCoeff (fourierTermVal u k) n ∧
      torusSinCoeff (fun x ↦ ∑ k ∈ T, fourierTermVal u k x) n =
        ∑ k ∈ T, torusSinCoeff (fourierTermVal u k) n := by
    intro T; induction T using Finset.induction_on with
    | empty => simp [torusCosCoeff_def, torusSinCoeff_def]
    | @insert a s ha ih =>
      have heq : (fun x ↦ ∑ k ∈ insert a s, fourierTermVal u k x) =
          fourierTermVal u a + fun x ↦ ∑ k ∈ s, fourierTermVal u k x := by
        ext x; simp [Finset.sum_insert ha]
      rw [heq, torusCosCoeff_add (hint a) (hsum_int s) n, torusSinCoeff_add (hint a) (hsum_int s) n,
        ih.1, ih.2, Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨rfl, rfl⟩
  rw [(hsum_coeff S).1, (hsum_coeff S).2]
  have hcos_eq : ∑ k ∈ S, torusCosCoeff (fourierTermVal u k) n =
      ∑ k ∈ S ∩ {n, -n}, torusCosCoeff (fourierTermVal u k) n := by
    symm; refine Finset.sum_subset Finset.inter_subset_left fun k hk hkn ↦ ?_
    simp only [Finset.mem_inter, hk, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hkn
    rw [(torusCoeff_fourierTermVal u k n).1]
    simp [hkn.1, show -k ≠ n from fun h ↦ hkn.2 (neg_eq_iff_eq_neg.mp h)]
  have hsin_eq : ∑ k ∈ S, torusSinCoeff (fourierTermVal u k) n =
      ∑ k ∈ S ∩ {n, -n}, torusSinCoeff (fourierTermVal u k) n := by
    symm; refine Finset.sum_subset Finset.inter_subset_left fun k hk hkn ↦ ?_
    simp only [Finset.mem_inter, hk, true_and, Finset.mem_insert,
      Finset.mem_singleton, not_or] at hkn
    rw [(torusCoeff_fourierTermVal u k n).2]
    simp [hkn.1, show -k ≠ n from fun h ↦ hkn.2 (neg_eq_iff_eq_neg.mp h)]
  rw [hcos_eq, hsin_eq]
  by_cases hnS : n ∈ S
  · have hpair : S ∩ {n, -n} = {n, -n} :=
      Finset.inter_eq_right.2
        (Finset.insert_subset hnS (Finset.singleton_subset_iff.2 ((hsymm n).1 hnS)))
    rw [hpair, ite_eq_left_iff.mpr fun h ↦ absurd hnS h, ite_eq_left_iff.mpr fun h ↦ absurd hnS h]
    by_cases hn0 : n = 0
    · subst hn0
      have h00 : ({(0 : Fin 1 → ℤ), -0} : Finset (Fin 1 → ℤ)) = {0} := by simp
      rw [h00, Finset.sum_singleton, Finset.sum_singleton,
        (torusCoeff_fourierTermVal u 0 0).1, (torusCoeff_fourierTermVal u 0 0).2]
      simp [torusSinCoeff_zero]; ring
    · have hne := (neg_mode1_ne_self hn0).symm
      rw [Finset.sum_pair hne, Finset.sum_pair hne, (torusCoeff_fourierTermVal u n n).1,
        (torusCoeff_fourierTermVal u (-n) n).1, (torusCoeff_fourierTermVal u n n).2,
        (torusCoeff_fourierTermVal u (-n) n).2]
      simp only [↓reduceIte, hne.symm, neg_neg, torusCosCoeff_neg, torusSinCoeff_neg]
      exact ⟨by ring, by ring⟩
  · have hemp : S ∩ {n, -n} = ∅ := by
      ext k; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      intro hk h; rcases h with rfl | rfl
      · exact hnS hk
      · exact hnS ((hsymm n).2 hk)
    simp [hemp, hnS]

/-- Continuous periodic representative of $u \in H^1_{\mathrm{per}}([0, L])$. -/
def contRepOfH1 (L : ℝ) [Fact (0 < L)] (u : HPer L 1) : C(UnitAddTorus (Fin 1), ℝ) :=
  ⟨fun x ↦ ∑' k : Fin 1 → ℤ, fourierTermVal u k x,
    continuous_tsum (continuous_fourierTermVal u)
      (summable_abs_coeffs_of_one u).1 (norm_fourierTermVal_le u)⟩

/-- Almost-everywhere agreement and $L^\infty$ bound for `contRepOfH1`. -/
theorem contRepOfH1_ae_eq_and_bound {L : ℝ} [hL : Fact (0 < L)] (u : HPer L 1) :
    ((u.val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L] contRepOfH1 L u) ∧
      (∀ x : UnitAddTorus (Fin 1), |contRepOfH1 L u x| ≤ sobolevH1LInfConst L * ‖u‖) := by
  obtain ⟨hsum_abs, hsum_bd⟩ := summable_abs_coeffs_of_one u
  have hbd : ∀ x : UnitAddTorus (Fin 1),
      |contRepOfH1 L u x| ≤ sobolevH1LInfConst L * ‖u‖ := fun x ↦ by
    have hsum_x : Summable fun k ↦ ‖fourierTermVal u k x‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ norm_fourierTermVal_le u k x) hsum_abs
    calc |contRepOfH1 L u x|
        = ‖∑' k : Fin 1 → ℤ, fourierTermVal u k x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : Fin 1 → ℤ, ‖fourierTermVal u k x‖ := norm_tsum_le_tsum_norm hsum_x
      _ ≤ ∑' k : Fin 1 → ℤ, (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) :=
          hsum_x.tsum_le_tsum (fun k ↦ norm_fourierTermVal_le u k x) hsum_abs
      _ ≤ sobolevH1LInfConst L * ‖u‖ := hsum_bd
  refine ⟨?_, hbd⟩
  have huCont_memLp : MemLp (contRepOfH1 L u : UnitAddTorus (Fin 1) → ℝ) 2
      (periodicBoxMeasure 1 L) :=
    (contRepOfH1 L u).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hsymm_tend : Tendsto (fun S : Finset (Fin 1 → ℤ) ↦ S ∪ S.image Neg.neg) atTop atTop :=
    tendsto_atTop_mono (fun _ ↦ Finset.subset_union_left) tendsto_id
  have htend_coeff (g : UnitAddTorus (Fin 1) → ℝ) (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1) :
      Tendsto (fun S : Finset (Fin 1 → ℤ) ↦
        ∫ x, g x * ∑ k ∈ S ∪ S.image Neg.neg, fourierTermVal u k x) atTop
        (𝓝 (∫ x, g x * contRepOfH1 L u x)) := by
    refine (tendsto_integral_filter_of_dominated_convergence (l := atTop)
      (fun _ ↦ ∑' k, (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|))
      (Filter.Eventually.of_forall fun S ↦ (hg.mul
        (by dsimp only [fourierTermVal]; fun_prop :
          Continuous fun x ↦ ∑ k ∈ S, fourierTermVal u k x)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun S ↦ ae_of_all _ fun x ↦ by
        rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
        have hsum_S : |∑ k ∈ S, fourierTermVal u k x| ≤
            ∑' k, (|torusCosCoeff u.val k| + |torusSinCoeff u.val k|) :=
          (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ ↦ by
            simpa [Real.norm_eq_abs] using norm_fourierTermVal_le u k x).trans
            (Summable.sum_le_tsum S (fun _ _ ↦ by positivity) hsum_abs))
        exact (mul_le_of_le_one_left (abs_nonneg _) (hb x)).trans hsum_S)
      (integrable_const _)
      (ae_of_all _ fun x ↦ by
        have hsum_x : Summable fun k ↦ fourierTermVal u k x :=
          Summable.of_norm_bounded hsum_abs (fun k ↦ norm_fourierTermVal_le u k x)
        exact (tendsto_const_nhds (x := g x)).mul hsum_x.hasSum)).comp
      hsymm_tend
  have hsymm_mem (S : Finset (Fin 1 → ℤ)) :
      ∀ k, k ∈ S ∪ S.image Neg.neg ↔ -k ∈ S ∪ S.image Neg.neg := fun k ↦ by
    simp only [Finset.mem_union, Finset.mem_image]
    exact ⟨by rintro (hk | ⟨j, hj, hjk⟩)
              · exact Or.inr ⟨k, hk, rfl⟩
              · rw [← hjk, neg_neg]; exact Or.inl hj,
      by rintro (hk | ⟨j, hj, hjk⟩)
         · exact Or.inr ⟨-k, hk, neg_neg k⟩
         · exact Or.inl (neg_inj.1 hjk ▸ hj)⟩
  have hlim (g : UnitAddTorus (Fin 1) → ℝ) (hg : Continuous g) (hb : ∀ x, |g x| ≤ 1)
      (c : ℝ) (hev : ∀ᶠ S : Finset (Fin 1 → ℤ) in atTop,
        ∫ x, g x * ∑ k ∈ S ∪ S.image Neg.neg, fourierTermVal u k x = c) :
      ∫ x, g x * contRepOfH1 L u x = c :=
    tendsto_nhds_unique (htend_coeff g hg hb)
      (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hu_eq_lp : u.val = huCont_memLp.toLp (contRepOfH1 L u : UnitAddTorus (Fin 1) → ℝ) := by
    refine eq_of_torusCoeff_eq_periodic hL.out (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 huCont_memLp.coeFn_toLp)]
      simp only [torusCosCoeff_def, smul_eq_mul]; symm
      refine hlim (fun x ↦ (mFourier (-n) x).re) (by fun_prop) (fun x ↦
        (Complex.abs_re_le_norm _).trans (UnitAddTorus.norm_mFourier_apply (-n) x).le)
        (∫ x, (mFourier (-n) x).re * (u.val : UnitAddTorus (Fin 1) → ℝ) x) ?_
      filter_upwards [eventually_ge_atTop ({n} : Finset (Fin 1 → ℤ))] with S hS
      have hnT : n ∈ S ∪ S.image Neg.neg :=
        Finset.mem_union_left _ (hS (Finset.mem_singleton_self n))
      simpa [torusCosCoeff_def, smul_eq_mul, hnT] using
        (torusCoeff_finset_fourierTermVal u (hsymm_mem S) n).1
    · rw [torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 huCont_memLp.coeFn_toLp)]
      simp only [torusSinCoeff_def, smul_eq_mul]; symm
      refine hlim (fun x ↦ (mFourier (-n) x).im) (by fun_prop) (fun x ↦
        (Complex.abs_im_le_norm _).trans (UnitAddTorus.norm_mFourier_apply (-n) x).le)
        (∫ x, (mFourier (-n) x).im * (u.val : UnitAddTorus (Fin 1) → ℝ) x) ?_
      filter_upwards [eventually_ge_atTop ({n} : Finset (Fin 1 → ℤ))] with S hS
      have hnT : n ∈ S ∪ S.image Neg.neg :=
        Finset.mem_union_left _ (hS (Finset.mem_singleton_self n))
      have hsin := (torusCoeff_finset_fourierTermVal u (hsymm_mem S) n).2
      simp only [torusSinCoeff_def, smul_eq_mul, hnT, ↓reduceIte] at hsin
      exact hsin
  rw [hu_eq_lp]; exact huCont_memLp.coeFn_toLp

private theorem mulH1L2_memLp {L : ℝ} [Fact (0 < L)] (u : HPer L 1) (v : L2Per L) :
    MemLp (fun x ↦ contRepOfH1 L u x * (v.val : UnitAddTorus (Fin 1) → ℝ) x) 2
      (periodicBoxMeasure 1 L) :=
  ((Lp.memLp v.val).norm.const_mul (sobolevH1LInfConst L * ‖u‖)).mono'
    ((contRepOfH1 L u).continuous.aestronglyMeasurable.mul
      (Lp.memLp v.val).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((contRepOfH1_ae_eq_and_bound u).2 x) (abs_nonneg _))

/-- Pointwise multiplication $H^1_{\mathrm{per}}([0, L]) \times L^2_{\mathrm{per}}([0, L]) \to
L^2_{\mathrm{per}}([0, L])$. -/
def mulH1L2 {L : ℝ} [hL : Fact (0 < L)] (u : HPer L 1) (v : L2Per L) : L2Per L :=
  ⟨(mulH1L2_memLp u v).toLp _, memPeriodicSobolev_zero_order hL.out _⟩

/-- Almost-everywhere agreement of `mulH1L2 u v` with `contRepOfH1 L u * v`. -/
theorem mulH1L2_ae_eq {L : ℝ} [Fact (0 < L)] (u : HPer L 1) (v : L2Per L) :
    ((mulH1L2 u v).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L]
      fun x ↦ contRepOfH1 L u x * (v.val : UnitAddTorus (Fin 1) → ℝ) x :=
  (mulH1L2_memLp u v).coeFn_toLp

/-- Almost-everywhere pointwise agreement of `mulH1L2 u v` with `u * v`. -/
theorem mulH1L2_ae_eq_val {L : ℝ} [Fact (0 < L)] (u : HPer L 1) (v : L2Per L) :
    ((mulH1L2 u v).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L]
      fun x ↦ (u.val : UnitAddTorus (Fin 1) → ℝ) x * (v.val : UnitAddTorus (Fin 1) → ℝ) x := by
  filter_upwards [mulH1L2_ae_eq u v, (contRepOfH1_ae_eq_and_bound u).1] with x h1 h2
  rw [h1, h2]

/-- Operator norm bound `‖mulH1L2 u v‖ ≤ sobolevH1LInfConst L * ‖u‖ * ‖v‖`. -/
theorem norm_mulH1L2_le {L : ℝ} [Fact (0 < L)] (u : HPer L 1) (v : L2Per L) :
    ‖mulH1L2 u v‖ ≤ sobolevH1LInfConst L * ‖u‖ * ‖v‖ := by
  rw [← norm_toL2_eq_norm_L2Per (mulH1L2 u v), ← norm_toL2_eq_norm_L2Per v,
    Lp.norm_def, Lp.norm_def]
  have hC : 0 ≤ sobolevH1LInfConst L * ‖u‖ :=
    mul_nonneg (sobolevH1LInfConst_pos L).le (norm_nonneg u)
  have hle : eLpNorm (PeriodicSobolev.toL2 (mulH1L2 u v) : UnitAddTorus (Fin 1) → ℝ) 2
      (periodicBoxMeasure 1 L) ≤
      ENNReal.ofReal (sobolevH1LInfConst L * ‖u‖) *
        eLpNorm (PeriodicSobolev.toL2 v : UnitAddTorus (Fin 1) → ℝ) 2 (periodicBoxMeasure 1 L) := by
    rw [PeriodicSobolev.toL2_apply, eLpNorm_congr_ae (mulH1L2_ae_eq u v)]
    calc eLpNorm (fun x ↦ contRepOfH1 L u x * (v.val : UnitAddTorus (Fin 1) → ℝ) x) 2
          (periodicBoxMeasure 1 L)
        ≤ eLpNorm (fun x ↦ (sobolevH1LInfConst L * ‖u‖) *
            (v.val : UnitAddTorus (Fin 1) → ℝ) x) 2 (periodicBoxMeasure 1 L) :=
          eLpNorm_mono_ae
            ((contRepOfH1 L u).continuous.aestronglyMeasurable.mul
              (Lp.memLp v.val).aestronglyMeasurable)
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC]
              exact mul_le_mul_of_nonneg_right ((contRepOfH1_ae_eq_and_bound u).2 x) (abs_nonneg _))
      _ ≤ ‖sobolevH1LInfConst L * ‖u‖‖ₑ *
            eLpNorm (PeriodicSobolev.toL2 v : UnitAddTorus (Fin 1) → ℝ) 2
              (periodicBoxMeasure 1 L) :=
          (eLpNorm_const_smul_le (c := sobolevH1LInfConst L * ‖u‖)
            (f := (v.val : UnitAddTorus (Fin 1) → ℝ))).trans_eq (by
              rw [PeriodicSobolev.toL2_apply])
      _ = ENNReal.ofReal (sobolevH1LInfConst L * ‖u‖) *
            eLpNorm (PeriodicSobolev.toL2 v : UnitAddTorus (Fin 1) → ℝ) 2
              (periodicBoxMeasure 1 L) := by
          rw [Real.eNorm_of_nonneg hC]
  have htoReal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top (PeriodicSobolev.toL2 v))) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] at htoReal
  exact htoReal

/-- Left additivity of `mulH1L2`. -/
theorem mulH1L2_add_left {L : ℝ} [Fact (0 < L)] (u₁ u₂ : HPer L 1) (v : L2Per L) :
    mulH1L2 (u₁ + u₂) v = mulH1L2 u₁ v + mulH1L2 u₂ v := by
  apply PeriodicSobolev.ext; apply Lp.ext
  filter_upwards [mulH1L2_ae_eq (u₁ + u₂) v, Lp.coeFn_add (mulH1L2 u₁ v).val (mulH1L2 u₂ v).val,
    mulH1L2_ae_eq u₁ v, mulH1L2_ae_eq u₂ v, (contRepOfH1_ae_eq_and_bound (u₁ + u₂)).1,
    (contRepOfH1_ae_eq_and_bound u₁).1, (contRepOfH1_ae_eq_and_bound u₂).1,
    Lp.coeFn_add u₁.val u₂.val] with x h1 h2 h3 h4 hc0 hc1 hc2 hxu
  rw [PeriodicSobolev.val_add, h1, h2, Pi.add_apply, h3, h4, ← hc0, PeriodicSobolev.val_add, hxu,
    Pi.add_apply, hc1, hc2]; ring

/-- Right additivity of `mulH1L2`. -/
theorem mulH1L2_add_right {L : ℝ} [Fact (0 < L)] (u : HPer L 1) (v₁ v₂ : L2Per L) :
    mulH1L2 u (v₁ + v₂) = mulH1L2 u v₁ + mulH1L2 u v₂ := by
  apply PeriodicSobolev.ext; apply Lp.ext
  filter_upwards [mulH1L2_ae_eq u (v₁ + v₂), Lp.coeFn_add (mulH1L2 u v₁).val (mulH1L2 u v₂).val,
    mulH1L2_ae_eq u v₁, mulH1L2_ae_eq u v₂, Lp.coeFn_add v₁.val v₂.val] with x h1 h2 h3 h4 hxv
  rw [PeriodicSobolev.val_add, h1, h2, Pi.add_apply, h3, h4, PeriodicSobolev.val_add, hxv,
    Pi.add_apply]; ring

/-- Left scalar homogeneity of `mulH1L2`. -/
theorem mulH1L2_smul_left {L : ℝ} [Fact (0 < L)] (c : ℝ) (u : HPer L 1) (v : L2Per L) :
    mulH1L2 (c • u) v = c • mulH1L2 u v := by
  apply PeriodicSobolev.ext; apply Lp.ext
  filter_upwards [mulH1L2_ae_eq (c • u) v, Lp.coeFn_smul c (mulH1L2 u v).val,
    mulH1L2_ae_eq u v, (contRepOfH1_ae_eq_and_bound (c • u)).1, (contRepOfH1_ae_eq_and_bound u).1,
    Lp.coeFn_smul c u.val] with x h1 h2 h3 hc0 hc1 hxu
  rw [PeriodicSobolev.val_smul, h1, h2, Pi.smul_apply, smul_eq_mul, h3, ← hc0,
    PeriodicSobolev.val_smul, hxu, Pi.smul_apply, smul_eq_mul, hc1]; ring

/-- Right scalar homogeneity of `mulH1L2`. -/
theorem mulH1L2_smul_right {L : ℝ} [Fact (0 < L)] (c : ℝ) (u : HPer L 1) (v : L2Per L) :
    mulH1L2 u (c • v) = c • mulH1L2 u v := by
  apply PeriodicSobolev.ext; apply Lp.ext
  filter_upwards [mulH1L2_ae_eq u (c • v), Lp.coeFn_smul c (mulH1L2 u v).val,
    mulH1L2_ae_eq u v, Lp.coeFn_smul c v.val] with x h1 h2 h3 hxv
  rw [PeriodicSobolev.val_smul, h1, h2, Pi.smul_apply, smul_eq_mul, h3,
    PeriodicSobolev.val_smul, hxv, Pi.smul_apply, smul_eq_mul]; ring

/-- Continuous bilinear multiplication operator
$H^1_{\mathrm{per}}([0, L]) \times L^2_{\mathrm{per}}([0, L]) \to L^2_{\mathrm{per}}([0, L])$. -/
def mulH1L2CLM (L : ℝ) [Fact (0 < L)] : HPer L 1 →L[ℝ] L2Per L →L[ℝ] L2Per L :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := mulH1L2 u
          map_add' := mulH1L2_add_right u
          map_smul' := fun c v ↦ mulH1L2_smul_right c u v }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ mulH1L2_add_left u₁ u₂ v
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ mulH1L2_smul_left c u v }
    (sobolevH1LInfConst L) norm_mulH1L2_le

/-- Pointwise evaluation of `mulH1L2CLM`. -/
@[simp]
theorem mulH1L2CLM_apply {L : ℝ} [Fact (0 < L)] (u : HPer L 1) (v : L2Per L) :
    mulH1L2CLM L u v = mulH1L2 u v := by
  simp only [mulH1L2CLM]; rfl

/-- Commutativity of `mulH1L2CLM` on
$H^1_{\mathrm{per}}([0, L]) \times H^1_{\mathrm{per}}([0, L])$. -/
theorem mulH1L2CLM_comm_H1 {L : ℝ} [Fact (0 < L)] (u v : HPer L 1) :
    mulH1L2CLM L u (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v) =
      mulH1L2CLM L v (PeriodicSobolev.toLower (by omega : 0 ≤ 1) u) := by
  apply PeriodicSobolev.ext; apply Lp.ext
  filter_upwards [mulH1L2_ae_eq u (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v),
    mulH1L2_ae_eq v (PeriodicSobolev.toLower (by omega : 0 ≤ 1) u),
    (contRepOfH1_ae_eq_and_bound u).1, (contRepOfH1_ae_eq_and_bound v).1] with x h1 h2 hu hv
  rw [mulH1L2CLM_apply, mulH1L2CLM_apply, h1, h2, PeriodicSobolev.val_toLower,
    PeriodicSobolev.val_toLower, ← hu, ← hv, mul_comm]

private theorem continuous_of_sub_bound {E F G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G] (B : E → F → G)
    (hdiff : ∀ u₁ u₂ v₁ v₂, B u₁ v₁ - B u₂ v₂ = B (u₁ - u₂) v₁ + B u₂ (v₁ - v₂))
    {C : ℝ} (hC : 0 < C) (hbd : ∀ u v, ‖B u v‖ ≤ C * ‖u‖ * ‖v‖) :
    Continuous fun p : E × F ↦ B p.1 p.2 := by
  rw [Metric.continuous_iff]; intro ⟨u₀, v₀⟩ ε hε
  let M := ‖u₀‖ + ‖v₀‖ + 1
  let δ := min 1 (ε / (2 * C * M))
  refine ⟨δ, lt_min zero_lt_one (div_pos hε (by positivity)), fun ⟨u₁, v₁⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hdist
  rw [dist_eq_norm, hdiff]
  have hv₁ : ‖v₁‖ ≤ ‖v₀‖ + 1 := by
    linarith [norm_sub_norm_le v₁ v₀, hdist.2.le.trans (min_le_left _ _)]
  have h1 := (norm_add_le (B (u₁ - u₀) v₁) (B u₀ (v₁ - v₀))).trans (add_le_add (hbd _ _) (hbd _ _))
  have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hdist.1.le hC.le) hv₁ (norm_nonneg _)
    (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hdist.2.le (show 0 ≤ C * ‖u₀‖ by positivity)
  have h4 : C * M * δ ≤ ε / 2 := by
    calc C * M * δ ≤ C * M * (ε / (2 * C * M)) := mul_le_mul_of_nonneg_left (min_le_right _ _)
          (by positivity)
      _ = ε / 2 := by field_simp [hC.ne', (show M ≠ 0 by dsimp only [M]; positivity)]
  have h5 : C * δ * (‖v₀‖ + 1) + C * ‖u₀‖ * δ = C * M * δ := by dsimp only [M]; ring
  linarith [half_lt_self hε]

private def trigPoly {L : ℝ} {m : ℕ} (S : Finset (Fin 1 → ℤ)) (u : HPer L m) :
    C(UnitAddTorus (Fin 1), ℝ) :=
  ⟨fun z ↦ ∑ k ∈ S ∪ S.image Neg.neg, fourierTermVal u k z,
    by dsimp only [fourierTermVal]; fun_prop⟩

private theorem freqTrunc_ae_eq_trigPoly {L : ℝ} [hL : Fact (0 < L)] {m : ℕ}
    (S : Finset (Fin 1 → ℤ)) (u : HPer L m) :
    ((PeriodicSobolev.freqTrunc S u).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L]
      trigPoly S u := by
  have hmem : MemLp (trigPoly S u : UnitAddTorus (Fin 1) → ℝ) 2 (periodicBoxMeasure 1 L) :=
    (trigPoly S u).continuous.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hsymm : ∀ k : Fin 1 → ℤ, k ∈ S ∪ S.image Neg.neg ↔ -k ∈ S ∪ S.image Neg.neg := fun k ↦ by
    simp only [Finset.mem_union, Finset.mem_image]
    exact ⟨by rintro (hk | ⟨j, hj, hjk⟩)
              · exact Or.inr ⟨k, hk, rfl⟩
              · rw [← hjk, neg_neg]; exact Or.inl hj,
      by rintro (hk | ⟨j, hj, hjk⟩)
         · exact Or.inr ⟨-k, hk, neg_neg k⟩
         · exact Or.inl (neg_inj.1 hjk ▸ hj)⟩
  have heq : (PeriodicSobolev.freqTrunc S u).val =
      hmem.toLp (trigPoly S u : UnitAddTorus (Fin 1) → ℝ) := by
    refine eq_of_torusCoeff_eq_periodic hL.out (fun n ↦ ?_) (fun n ↦ ?_)
    · rw [torusCosCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hmem.coeFn_toLp),
        PeriodicSobolev.torusCosCoeff_freqTrunc]
      exact (torusCoeff_finset_fourierTermVal u hsymm n).1.symm
    · rw [torusSinCoeff_congr_ae ((ae_periodicBoxMeasure_iff hL.out).1 hmem.coeFn_toLp),
        PeriodicSobolev.torusSinCoeff_freqTrunc]
      exact (torusCoeff_finset_fourierTermVal u hsymm n).2.symm
  rw [heq]; exact hmem.coeFn_toLp

private theorem hasDerivAt_trigPoly_line {L : ℝ} [hL : Fact (0 < L)]
    (S : Finset (Fin 1 → ℤ)) (u : HPer L 1) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ trigPoly S u (fun _ ↦ (s : UnitAddCircle)))
      (L * trigPoly S (dxCLM L 0 u) (fun _ ↦ (t : UnitAddCircle))) t := by
  have hre_im (k : Fin 1 → ℤ) (s : ℝ) :
      (mFourier k (fun _ : Fin 1 ↦ (s : UnitAddCircle))).re =
        Real.cos (2 * Real.pi * (k 0 : ℝ) * s) ∧
      (mFourier k (fun _ : Fin 1 ↦ (s : UnitAddCircle))).im =
        Real.sin (2 * Real.pi * (k 0 : ℝ) * s) := by
    rw [TauCeti.UnitAddTorus.mFourier_coe_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    have harg : (2 * ↑Real.pi * Complex.I * ((k 0 : ℂ) * (s : ℂ))) =
        ((2 * Real.pi * (k 0 : ℝ) * s : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    exact ⟨by simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]; ring,
      by simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring⟩
  have heq : (fun s : ℝ ↦ trigPoly S u (fun _ ↦ (s : UnitAddCircle))) =
      fun s : ℝ ↦ ∑ k ∈ S ∪ S.image Neg.neg,
        (torusCosCoeff u.val k * Real.cos (2 * Real.pi * (k 0 : ℝ) * s) -
          torusSinCoeff u.val k * Real.sin (2 * Real.pi * (k 0 : ℝ) * s)) := by
    ext s; dsimp only [trigPoly, fourierTermVal, ContinuousMap.coe_mk]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [(hre_im k s).1, (hre_im k s).2]
  rw [heq]
  have hsum := HasDerivAt.fun_sum (u := S ∪ S.image Neg.neg) fun k _ ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ 2 * Real.pi * (k 0 : ℝ) * s)
        (2 * Real.pi * (k 0 : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * (k 0 : ℝ))
    exact (((Real.hasDerivAt_cos _).comp t hlin).const_mul (torusCosCoeff u.val k)).sub
      (((Real.hasDerivAt_sin _).comp t hlin).const_mul (torusSinCoeff u.val k))
  simp only [Pi.sub_apply, Function.comp_apply] at hsum
  convert hsum using 1
  change L * ∑ k ∈ S ∪ S.image Neg.neg,
      (torusCosCoeff (dxCLM L 0 u).val k * (mFourier k (fun _ ↦ (t : UnitAddCircle))).re -
        torusSinCoeff (dxCLM L 0 u).val k * (mFourier k (fun _ ↦ (t : UnitAddCircle))).im) = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(hre_im k t).1, (hre_im k t).2, torusCosCoeff_dxCLM, torusSinCoeff_dxCLM]
  field_simp [hL.out.ne']; ring

private theorem integral_unitAddTorus_one_eq_intervalIntegral (f : C(UnitAddTorus (Fin 1), ℝ)) :
    ∫ z : UnitAddTorus (Fin 1), f z =
      ∫ t in (0 : ℝ)..1, f (fun _ ↦ (t : UnitAddCircle)) := by
  let e : UnitAddCircle ≃ᵐ UnitAddTorus (Fin 1) :=
    (MeasurableEquiv.funUnique (Fin 1) UnitAddCircle).symm
  have hmp : MeasurePreserving e volume volume := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
      simp [AddCircle.volume_eq_smul_haarAddCircle]
    rw [hvol]
    exact (MeasureTheory.measurePreserving_funUnique (AddCircle.haarAddCircle) (Fin 1)).symm
  rw [← hmp.integral_comp' (g := f), ← AddCircle.integral_preimage (1 : ℝ) 0 (fun θ ↦ f (e θ)),
    intervalIntegral.integral_of_le zero_le_one]
  simp only [zero_add]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  congr 1

private theorem inner_toL2_eq_L_mul_intervalIntegral {L : ℝ} [hL : Fact (0 < L)]
    (f g : C(UnitAddTorus (Fin 1), ℝ)) (u v : L2Per L)
    (hu : (u.val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L] f)
    (hv : (v.val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L] g) :
    ⟪PeriodicSobolev.toL2 u, PeriodicSobolev.toL2 v⟫_ℝ =
      L * ∫ t in (0 : ℝ)..1, f (fun _ ↦ (t : UnitAddCircle)) * g (fun _ ↦ (t : UnitAddCircle)) := by
  rw [MeasureTheory.L2.inner_def]
  have hae : (fun z ↦ ⟪(PeriodicSobolev.toL2 u : UnitAddTorus (Fin 1) → ℝ) z,
      (PeriodicSobolev.toL2 v : UnitAddTorus (Fin 1) → ℝ) z⟫_ℝ) =ᵐ[periodicBoxMeasure 1 L]
      fun z ↦ f z * g z := by
    filter_upwards [hu, hv] with z hzu hzv
    simp only [PeriodicSobolev.toL2_apply, RCLike.inner_apply, conj_trivial]; rw [hzu, hzv]; ring
  rw [integral_congr_ae hae, integral_periodicBoxMeasure_real hL.out.le, pow_one]
  congr 1
  exact integral_unitAddTorus_one_eq_intervalIntegral ⟨fun z ↦ f z * g z, by fun_prop⟩

/-- Weak Leibniz integration-by-parts identity for `mulH1L2` and `dxCLM`. -/
theorem inner_mulH1L2_dxCLM_leibniz {L : ℝ} [hL : Fact (0 < L)] (u v η : HPer L 1) :
    ⟪PeriodicSobolev.toL2 (mulH1L2 u (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v)),
        PeriodicSobolev.toL2 (dxCLM L 0 η)⟫_ℝ =
      -⟪PeriodicSobolev.toL2 (mulH1L2 v (dxCLM L 0 u) + mulH1L2 u (dxCLM L 0 v)),
        PeriodicSobolev.toL2 η⟫_ℝ := by
  have hline_cont : Continuous (fun t : ℝ ↦ (fun _ : Fin 1 ↦ (t : UnitAddCircle))) :=
    continuous_pi fun _ ↦ AddCircle.continuous_mk' 1
  have htrunc (S : Finset (Fin 1 → ℤ)) :
      let u₁ := PeriodicSobolev.freqTrunc S u
      let v₁ := PeriodicSobolev.freqTrunc S v
      let η₁ := PeriodicSobolev.freqTrunc S η
      ⟪PeriodicSobolev.toL2 (mulH1L2 u₁ (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v₁)),
          PeriodicSobolev.toL2 (dxCLM L 0 η₁)⟫_ℝ =
        -⟪PeriodicSobolev.toL2 (mulH1L2 v₁ (dxCLM L 0 u₁) + mulH1L2 u₁ (dxCLM L 0 v₁)),
          PeriodicSobolev.toL2 η₁⟫_ℝ := by
    intro u₁ v₁ η₁
    let P₁ := trigPoly S u; let P₂ := trigPoly S v; let P₃ := trigPoly S η
    let dP₁ := trigPoly S (dxCLM L 0 u); let dP₂ := trigPoly S (dxCLM L 0 v)
    let dP₃ := trigPoly S (dxCLM L 0 η)
    have hftc : ∫ t in (0 : ℝ)..1,
        (L * dP₁ (fun _ ↦ (t : UnitAddCircle)) * P₂ (fun _ ↦ (t : UnitAddCircle)) *
            P₃ (fun _ ↦ (t : UnitAddCircle)) +
          P₁ (fun _ ↦ (t : UnitAddCircle)) * (L * dP₂ (fun _ ↦ (t : UnitAddCircle))) *
            P₃ (fun _ ↦ (t : UnitAddCircle)) +
          P₁ (fun _ ↦ (t : UnitAddCircle)) * P₂ (fun _ ↦ (t : UnitAddCircle)) *
            (L * dP₃ (fun _ ↦ (t : UnitAddCircle)))) = 0 := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ P₁ (fun _ ↦ (s : UnitAddCircle)) *
            P₂ (fun _ ↦ (s : UnitAddCircle)) * P₃ (fun _ ↦ (s : UnitAddCircle))) _ t :=
        fun t _ ↦ ((hasDerivAt_trigPoly_line S u t).mul (hasDerivAt_trigPoly_line S v t)).mul
          (hasDerivAt_trigPoly_line S η t)
      have hftc_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
      have hper : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) :=
        (AddCircle.coe_period (1 : ℝ)).trans (AddCircle.coe_zero (1 : ℝ)).symm
      simp only [P₁, P₂, P₃, Pi.mul_apply, add_mul] at hftc_eq
      exact hftc_eq.trans (by rw [hper, sub_self])
    have hdx_trunc (w : HPer L 1) :
        dxCLM L 0 (PeriodicSobolev.freqTrunc S w) = PeriodicSobolev.freqTrunc S (dxCLM L 0 w) := by
      apply PeriodicSobolev.ext
      refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
      · rw [torusCosCoeff_dxCLM, PeriodicSobolev.torusSinCoeff_freqTrunc,
          PeriodicSobolev.torusCosCoeff_freqTrunc, torusCosCoeff_dxCLM]; split_ifs <;> ring
      · rw [torusSinCoeff_dxCLM, PeriodicSobolev.torusCosCoeff_freqTrunc,
          PeriodicSobolev.torusSinCoeff_freqTrunc, torusSinCoeff_dxCLM]; split_ifs <;> ring
    have hcont (w : HPer L 1) :
        (contRepOfH1 L (PeriodicSobolev.freqTrunc S w) : UnitAddTorus (Fin 1) → ℝ) =
          trigPoly S w := by
      ext z
      have hae : (contRepOfH1 L (PeriodicSobolev.freqTrunc S w) : UnitAddTorus (Fin 1) → ℝ) =ᵐ[
          volume] trigPoly S w :=
        (ae_periodicBoxMeasure_iff hL.out).1
          ((contRepOfH1_ae_eq_and_bound _).1.symm.trans (freqTrunc_ae_eq_trigPoly S w))
      exact congrFun
        (((contRepOfH1 L _).continuous.ae_eq_iff_eq volume (trigPoly S w).continuous).1 hae) z
    have hη_low : PeriodicSobolev.toL2 η₁ =
        PeriodicSobolev.toL2 (PeriodicSobolev.toLower (by omega : 0 ≤ 1) η₁) :=
      (PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 1) η₁).symm
    have hinner1 := inner_toL2_eq_L_mul_intervalIntegral
      ⟨fun z ↦ P₁ z * P₂ z, by fun_prop⟩ dP₃
      (mulH1L2 u₁ (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v₁)) (dxCLM L 0 η₁)
      (by filter_upwards [mulH1L2_ae_eq u₁ _, freqTrunc_ae_eq_trigPoly S v] with z hz1 hz2
          rw [hz1, hcont u, PeriodicSobolev.val_toLower, hz2]; rfl)
      (by rw [hdx_trunc]; exact freqTrunc_ae_eq_trigPoly S (dxCLM L 0 η))
    have hinner2 := inner_toL2_eq_L_mul_intervalIntegral
      ⟨fun z ↦ P₂ z * dP₁ z, by fun_prop⟩ P₃
      (mulH1L2 v₁ (dxCLM L 0 u₁)) (PeriodicSobolev.toLower (by omega : 0 ≤ 1) η₁)
      (by have hdu := freqTrunc_ae_eq_trigPoly S (dxCLM L 0 u); rw [← hdx_trunc] at hdu
          filter_upwards [mulH1L2_ae_eq v₁ _, hdu] with z hz1 hz2; rw [hz1, hcont v, hz2]; rfl)
      (by rw [PeriodicSobolev.val_toLower]; exact freqTrunc_ae_eq_trigPoly S η)
    have hinner3 := inner_toL2_eq_L_mul_intervalIntegral
      ⟨fun z ↦ P₁ z * dP₂ z, by fun_prop⟩ P₃
      (mulH1L2 u₁ (dxCLM L 0 v₁)) (PeriodicSobolev.toLower (by omega : 0 ≤ 1) η₁)
      (by have hdv := freqTrunc_ae_eq_trigPoly S (dxCLM L 0 v); rw [← hdx_trunc] at hdv
          filter_upwards [mulH1L2_ae_eq u₁ _, hdv] with z hz1 hz2; rw [hz1, hcont u, hz2]; rfl)
      (by rw [PeriodicSobolev.val_toLower]; exact freqTrunc_ae_eq_trigPoly S η)
    dsimp only [ContinuousMap.coe_mk] at hinner1 hinner2 hinner3
    rw [map_add, inner_add_left, hη_low, hinner1, hinner2, hinner3,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    have hi_a : IntervalIntegrable (fun t : ℝ ↦ L * (P₂ (fun _ ↦ (t : UnitAddCircle)) *
        dP₁ (fun _ ↦ (t : UnitAddCircle)) * P₃ (fun _ ↦ (t : UnitAddCircle)))) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hi_b : IntervalIntegrable (fun t : ℝ ↦ L * (P₁ (fun _ ↦ (t : UnitAddCircle)) *
        dP₂ (fun _ ↦ (t : UnitAddCircle)) * P₃ (fun _ ↦ (t : UnitAddCircle)))) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hi_c : IntervalIntegrable (fun t : ℝ ↦ L * (P₁ (fun _ ↦ (t : UnitAddCircle)) *
        P₂ (fun _ ↦ (t : UnitAddCircle)) * dP₃ (fun _ ↦ (t : UnitAddCircle)))) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hsum_int := intervalIntegral.integral_add (hi_a.add hi_b) hi_c
    rw [intervalIntegral.integral_add hi_a hi_b] at hsum_int
    have hzero : ∫ t in (0 : ℝ)..1,
        (L * (P₂ (fun _ ↦ (t : UnitAddCircle)) * dP₁ (fun _ ↦ (t : UnitAddCircle)) *
            P₃ (fun _ ↦ (t : UnitAddCircle))) +
          L * (P₁ (fun _ ↦ (t : UnitAddCircle)) * dP₂ (fun _ ↦ (t : UnitAddCircle)) *
            P₃ (fun _ ↦ (t : UnitAddCircle))) +
          L * (P₁ (fun _ ↦ (t : UnitAddCircle)) * P₂ (fun _ ↦ (t : UnitAddCircle)) *
            dP₃ (fun _ ↦ (t : UnitAddCircle)))) = 0 := by
      convert hftc using 2; ext t; ring
    linarith
  have hsub_l (u₁ u₂ : HPer L 1) (w : L2Per L) :
      mulH1L2 (u₁ - u₂) w = mulH1L2 u₁ w - mulH1L2 u₂ w := by
    apply PeriodicSobolev.ext; apply Lp.ext
    filter_upwards [mulH1L2_ae_eq (u₁ - u₂) w, Lp.coeFn_sub (mulH1L2 u₁ w).val (mulH1L2 u₂ w).val,
      mulH1L2_ae_eq u₁ w, mulH1L2_ae_eq u₂ w, (contRepOfH1_ae_eq_and_bound (u₁ - u₂)).1,
      (contRepOfH1_ae_eq_and_bound u₁).1, (contRepOfH1_ae_eq_and_bound u₂).1,
      Lp.coeFn_sub u₁.val u₂.val] with x h1 h2 h3 h4 hc0 hc1 hc2 hxu
    rw [PeriodicSobolev.val_sub, h1, h2, Pi.sub_apply, h3, h4, ← hc0, PeriodicSobolev.val_sub,
      hxu, Pi.sub_apply, hc1, hc2]; ring
  have hsub_r (w : HPer L 1) (v₁ v₂ : L2Per L) :
      mulH1L2 w (v₁ - v₂) = mulH1L2 w v₁ - mulH1L2 w v₂ := by
    apply PeriodicSobolev.ext; apply Lp.ext
    filter_upwards [mulH1L2_ae_eq w (v₁ - v₂), Lp.coeFn_sub (mulH1L2 w v₁).val (mulH1L2 w v₂).val,
      mulH1L2_ae_eq w v₁, mulH1L2_ae_eq w v₂, Lp.coeFn_sub v₁.val v₂.val] with x h1 h2 h3 h4 hxv
    rw [PeriodicSobolev.val_sub, h1, h2, Pi.sub_apply, h3, h4, PeriodicSobolev.val_sub,
      hxv, Pi.sub_apply]; ring
  have hcont_mul := continuous_of_sub_bound (mulH1L2 (L := L))
    (fun u₁ u₂ v₁ v₂ ↦ by rw [hsub_l, hsub_r]; abel)
    (sobolevH1LInfConst_pos L) norm_mulH1L2_le
  have hu := PeriodicSobolev.tendsto_freqTrunc u
  have hv := PeriodicSobolev.tendsto_freqTrunc v
  have hη := PeriodicSobolev.tendsto_freqTrunc η
  have h1 := ((PeriodicSobolev.toL2.continuous.comp hcont_mul).tendsto _ |>.comp
      (hu.prodMk_nhds ((PeriodicSobolev.toLower (by omega : 0 ≤ 1)).continuous.tendsto _ |>.comp
        hv))).inner (𝕜 := ℝ) ((PeriodicSobolev.toL2 ∘L dxCLM L 0).continuous.tendsto _ |>.comp hη)
  have h2 := ((PeriodicSobolev.toL2.continuous.tendsto _ |>.comp
      ((hcont_mul.tendsto _ |>.comp
          (hv.prodMk_nhds ((dxCLM L 0).continuous.tendsto _ |>.comp hu))).add
        (hcont_mul.tendsto _ |>.comp
          (hu.prodMk_nhds ((dxCLM L 0).continuous.tendsto _ |>.comp hv))))).inner (𝕜 := ℝ)
      (PeriodicSobolev.toL2.continuous.tendsto _ |>.comp hη)).neg
  exact tendsto_nhds_unique (h1.congr fun S ↦ htrunc S) h2

private def constOneHPer (L : ℝ) [Fact (0 < L)] (m : ℕ) : HPer L m :=
  PeriodicSobolev.ofRealFourierCoeffs (fun k ↦ if k = 0 then 1 else 0) 0
    (fun k ↦ by by_cases hk : k = 0 <;> simp [hk]) (fun _ ↦ by simp)
    (summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by simp at hk; simp [hk])

private theorem dxCLM_constOneHPer {L : ℝ} [hL : Fact (0 < L)] :
    dxCLM L 0 (constOneHPer L 1) = 0 := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_dxCLM, PeriodicSobolev.val_zero, torusCosCoeff_zero_periodic hL.out,
      constOneHPer, PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs]; simp
  · rw [torusSinCoeff_dxCLM, PeriodicSobolev.val_zero, torusSinCoeff_zero_periodic hL.out,
      constOneHPer, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs]
    by_cases hk : k = 0 <;> simp [hk]

private def cosModeHPer (L : ℝ) [Fact (0 < L)] (m : ℕ) (k : Fin 1 → ℤ) : HPer L m :=
  let c : (Fin 1 → ℤ) → ℝ := fun j ↦ if j = k ∨ j = -k then 1 else 0
  PeriodicSobolev.ofRealFourierCoeffs c 0
    (fun j ↦ by dsimp only [c]; split_ifs <;> simp_all [neg_eq_iff_eq_neg])
    (fun _ ↦ by simp)
    (summable_of_ne_finset_zero (s := {k, -k}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; simp [c, hj.1, hj.2])

private def sinModeHPer (L : ℝ) [Fact (0 < L)] (m : ℕ) (k : Fin 1 → ℤ) (hk : k ≠ 0) : HPer L m :=
  let hkne := neg_mode1_ne_self hk
  let s : (Fin 1 → ℤ) → ℝ := fun j ↦ if j = k then 1 else if j = -k then -1 else 0
  PeriodicSobolev.ofRealFourierCoeffs 0 s (fun _ ↦ by simp)
    (fun j ↦ by dsimp only [s]; split_ifs <;> simp_all [neg_eq_iff_eq_neg])
    (summable_of_ne_finset_zero (s := {k, -k}) fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; simp [s, hj.1, hj.2])

private theorem memPeriodicSobolev_one_of_weakDeriv_general {L : ℝ} [hL : Fact (0 < L)]
    (w0 h0 : L2Per L)
    (hweak : ∀ η : HPer L 1,
      ⟪PeriodicSobolev.toL2 w0, PeriodicSobolev.toL2 (dxCLM L 0 η)⟫_ℝ =
        -⟪PeriodicSobolev.toL2 h0, PeriodicSobolev.toL2 η⟫_ℝ) :
    MemPeriodicSobolev L 1 w0.val ∧
      ∀ k : Fin 1 → ℤ,
        torusCosCoeff h0.val k = -(2 * Real.pi * (k 0 : ℝ) / L) * torusSinCoeff w0.val k ∧
        torusSinCoeff h0.val k = (2 * Real.pi * (k 0 : ℝ) / L) * torusCosCoeff w0.val k := by
  have hL0 : L ^ 1 ≠ 0 := pow_ne_zero 1 hL.out.ne'
  have hh0_zeroMean : torusCosCoeff h0.val 0 = 0 := by
    have hw := hweak (constOneHPer L 1)
    rw [dxCLM_constOneHPer, map_zero, inner_zero_right] at hw
    have hsum := hasSum_inner_periodicBoxMeasure hL.out h0.val (constOneHPer L 1).val
    simp only [PeriodicSobolev.toL2_apply] at hw
    rw [← hsum.tsum_eq, tsum_eq_single (0 : Fin 1 → ℤ) fun k hk ↦ by
      simp [constOneHPer, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
        PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, hk]] at hw
    simp only [constOneHPer, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
      PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, Pi.zero_apply, ↓reduceIte,
      mul_one, mul_zero, add_zero] at hw
    have hw' : L ^ 1 * torusCosCoeff h0.val 0 = 0 := by linarith
    exact (mul_eq_zero.1 hw').resolve_left hL0
  have hcoeff_rel : ∀ k : Fin 1 → ℤ,
      torusCosCoeff h0.val k = -(2 * Real.pi * (k 0 : ℝ) / L) * torusSinCoeff w0.val k ∧
      torusSinCoeff h0.val k = (2 * Real.pi * (k 0 : ℝ) / L) * torusCosCoeff w0.val k := by
    intro k; by_cases hk : k = 0
    · subst hk; simp [hh0_zeroMean, torusSinCoeff_zero]
    · have hkne := neg_mode1_ne_self hk
      have hmode (η : HPer L 1) (hsupp : ∀ j ∉ ({k, -k} : Finset (Fin 1 → ℤ)),
          torusCosCoeff η.val j = 0 ∧ torusSinCoeff η.val j = 0) :
          L ^ 1 * (torusCosCoeff w0.val k * torusCosCoeff (dxCLM L 0 η).val k +
            torusSinCoeff w0.val k * torusSinCoeff (dxCLM L 0 η).val k +
            (torusCosCoeff w0.val (-k) * torusCosCoeff (dxCLM L 0 η).val (-k) +
              torusSinCoeff w0.val (-k) * torusSinCoeff (dxCLM L 0 η).val (-k))) =
          -(L ^ 1 * (torusCosCoeff h0.val k * torusCosCoeff η.val k +
            torusSinCoeff h0.val k * torusSinCoeff η.val k +
            (torusCosCoeff h0.val (-k) * torusCosCoeff η.val (-k) +
              torusSinCoeff h0.val (-k) * torusSinCoeff η.val (-k)))) := by
        have hw := hweak η; simp only [PeriodicSobolev.toL2_apply] at hw
        have heq :=
          (hasSum_inner_periodicBoxMeasure hL.out w0.val (dxCLM L 0 η).val).tsum_eq.trans
          (hw.trans (hasSum_inner_periodicBoxMeasure hL.out h0.val η.val).neg.tsum_eq.symm)
        rw [tsum_eq_sum (s := {k, -k}) fun j hj ↦ by
              rw [torusCosCoeff_dxCLM, torusSinCoeff_dxCLM, (hsupp j hj).1, (hsupp j hj).2]; ring,
            tsum_eq_sum (s := {k, -k}) fun j hj ↦ by
              rw [(hsupp j hj).1, (hsupp j hj).2]; ring,
            Finset.sum_pair hkne.symm, Finset.sum_pair hkne.symm] at heq
        linarith [heq]
      constructor
      · have hm := hmode (cosModeHPer L 1 k) fun j hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [cosModeHPer, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
            PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, hj.1, hj.2]
        simp only [cosModeHPer, torusCosCoeff_dxCLM, torusSinCoeff_dxCLM,
          PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, Pi.zero_apply, ↓reduceIte,
          true_or, mul_zero, mul_one, neg_zero, zero_add, add_zero, torusCosCoeff_neg,
          torusSinCoeff_neg] at hm
        linarith [mul_left_cancel₀ hL0 (show L ^ 1 *
          (2 * (-(2 * Real.pi * (k 0 : ℝ) / L) * torusSinCoeff w0.val k)) =
          L ^ 1 * (2 * torusCosCoeff h0.val k) by linarith)]
      · have hm := hmode (sinModeHPer L 1 k hk) fun j hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          simp [sinModeHPer, PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
            PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, hj.1, hj.2]
        simp only [sinModeHPer, torusCosCoeff_dxCLM, torusSinCoeff_dxCLM,
          PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs,
          PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs, Pi.zero_apply, ↓reduceIte,
          mul_zero, mul_one, mul_neg, neg_zero, zero_add, add_zero, torusCosCoeff_neg,
          torusSinCoeff_neg] at hm
        linarith [mul_left_cancel₀ hL0 (show L ^ 1 *
          (2 * ((2 * Real.pi * (k 0 : ℝ) / L) * torusCosCoeff w0.val k)) =
          L ^ 1 * (2 * torusSinCoeff h0.val k) by linarith)]
  refine ⟨(memPeriodicSobolev_iff L 1 w0.val).2 ?_, hcoeff_rel⟩
  have hsum_w0 := (memPeriodicSobolev_iff L 0 w0.val).1 w0.mem
  have hsum_h0 := (memPeriodicSobolev_iff L 0 h0.val).1 h0.mem
  refine (hsum_w0.add hsum_h0).of_nonneg_of_le
    (fun k ↦ mul_nonneg (one_add_periodicFreqSq_pow_pos L 1 k).le (by positivity)) fun k ↦ ?_
  have hfreq : periodicFreqSq L k = (2 * Real.pi * (k 0 : ℝ) / L) ^ 2 := by
    simp [periodicFreqSq_def, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  have hsq_sum : torusCosCoeff h0.val k ^ 2 + torusSinCoeff h0.val k ^ 2 =
      periodicFreqSq L k * (torusCosCoeff w0.val k ^ 2 + torusSinCoeff w0.val k ^ 2) := by
    rw [(hcoeff_rel k).1, (hcoeff_rel k).2, hfreq]; ring
  simp only [pow_one, pow_zero, one_mul]
  linarith [show (1 + periodicFreqSq L k) *
      (torusCosCoeff w0.val k ^ 2 + torusSinCoeff w0.val k ^ 2) =
      (torusCosCoeff w0.val k ^ 2 + torusSinCoeff w0.val k ^ 2) +
      (torusCosCoeff h0.val k ^ 2 + torusSinCoeff h0.val k ^ 2) by rw [hsq_sum]; ring]

/-! ### 2. Banach Algebra Multiplication on $H^1_{\mathrm{per}}([0, L])$ -/

/-- Pointwise multiplication on the Banach algebra $H^1_{\mathrm{per}}([0, L])$. -/
def mulH1 {L : ℝ} [Fact (0 < L)] (u v : HPer L 1) : HPer L 1 :=
  let w0 := mulH1L2 u (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v)
  let h0 := mulH1L2 v (dxCLM L 0 u) + mulH1L2 u (dxCLM L 0 v)
  ⟨w0.val, (memPeriodicSobolev_one_of_weakDeriv_general w0 h0 (inner_mulH1L2_dxCLM_leibniz u v)).1⟩

/-- Agreement of `mulH1 u v` in $L^2_{\mathrm{per}}([0, L])$ with `mulH1L2 u (toLower v)`. -/
theorem toLower_mulH1 {L : ℝ} [Fact (0 < L)] (u v : HPer L 1) :
    PeriodicSobolev.toLower (by omega : 0 ≤ 1) (mulH1 u v) =
      mulH1L2 u (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v) := by
  apply PeriodicSobolev.ext; rw [PeriodicSobolev.val_toLower]; rfl

/-- Product rule $\partial_x(u v) = v\,\partial_x u + u\,\partial_x v$ in
$L^2_{\mathrm{per}}([0, L])$. -/
theorem dxCLM_mulH1 {L : ℝ} [hL : Fact (0 < L)] (u v : HPer L 1) :
    dxCLM L 0 (mulH1 u v) = mulH1L2 v (dxCLM L 0 u) + mulH1L2 u (dxCLM L 0 v) := by
  let w0 := mulH1L2 u (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v)
  let h0 := mulH1L2 v (dxCLM L 0 u) + mulH1L2 u (dxCLM L 0 v)
  have hrel := (memPeriodicSobolev_one_of_weakDeriv_general w0 h0
    (inner_mulH1L2_dxCLM_leibniz u v)).2
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · rw [torusCosCoeff_dxCLM, (hrel k).1]; rfl
  · rw [torusSinCoeff_dxCLM, (hrel k).2]; rfl

/-- Norm bound `‖mulH1 u v‖ ≤ Real.sqrt 5 * sobolevH1LInfConst L * ‖u‖ * ‖v‖` in
$H^1_{\mathrm{per}}([0, L])$. -/
theorem norm_mulH1_le {L : ℝ} [Fact (0 < L)] (u v : HPer L 1) :
    ‖mulH1 u v‖ ≤ Real.sqrt 5 * sobolevH1LInfConst L * ‖u‖ * ‖v‖ := by
  let C := sobolevH1LInfConst L; have hC : 0 ≤ C := (sobolevH1LInfConst_pos L).le
  have h0 : ‖PeriodicSobolev.toL2 (mulH1 u v)‖ ≤ C * ‖u‖ * ‖v‖ := by
    rw [← PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 1), toLower_mulH1, norm_toL2_eq_norm_L2Per]
    exact (norm_mulH1L2_le u _).trans
      (mul_le_mul_of_nonneg_left (norm_toLower_apply_le _ v) (mul_nonneg hC (norm_nonneg u)))
  have h1 : ‖PeriodicSobolev.toL2 (dxCLM L 0 (mulH1 u v))‖ ≤ 2 * C * ‖u‖ * ‖v‖ := by
    rw [norm_toL2_eq_norm_L2Per, dxCLM_mulH1]
    calc ‖mulH1L2 v (dxCLM L 0 u) + mulH1L2 u (dxCLM L 0 v)‖
        ≤ ‖mulH1L2 v (dxCLM L 0 u)‖ + ‖mulH1L2 u (dxCLM L 0 v)‖ := norm_add_le _ _
      _ ≤ C * ‖v‖ * ‖dxCLM L 0 u‖ + C * ‖u‖ * ‖dxCLM L 0 v‖ :=
          add_le_add (norm_mulH1L2_le _ _) (norm_mulH1L2_le _ _)
      _ ≤ C * ‖v‖ * ‖u‖ + C * ‖u‖ * ‖v‖ := add_le_add
          (mul_le_mul_of_nonneg_left (norm_dxCLM_apply_le u) (mul_nonneg hC (norm_nonneg v)))
          (mul_le_mul_of_nonneg_left (norm_dxCLM_apply_le v) (mul_nonneg hC (norm_nonneg u)))
      _ = 2 * C * ‖u‖ * ‖v‖ := by ring
  have hsq : ‖mulH1 u v‖ ^ 2 ≤ (Real.sqrt 5 * C * ‖u‖ * ‖v‖) ^ 2 := by
    rw [norm_sq_one_eq_L2_add_periodicGradEnergy, ← norm_toL2_dxCLM_sq_eq_periodicGradEnergy,
      mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    nlinarith [sq_nonneg ‖PeriodicSobolev.toL2 (mulH1 u v)‖,
      sq_nonneg ‖PeriodicSobolev.toL2 (dxCLM L 0 (mulH1 u v))‖,
      norm_nonneg (PeriodicSobolev.toL2 (mulH1 u v)),
      norm_nonneg (PeriodicSobolev.toL2 (dxCLM L 0 (mulH1 u v)))]
  nlinarith [norm_nonneg (mulH1 u v),
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 5) hC) (norm_nonneg u)) (norm_nonneg v)]

/-- Almost-everywhere pointwise agreement of `mulH1 u v` with `u * v`. -/
theorem mulH1_ae_eq {L : ℝ} [Fact (0 < L)] (u v : HPer L 1) :
    ((mulH1 u v).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L]
      fun x ↦ (u.val : UnitAddTorus (Fin 1) → ℝ) x * (v.val : UnitAddTorus (Fin 1) → ℝ) x := by
  change ((mulH1L2 u (PeriodicSobolev.toLower (by omega : 0 ≤ 1) v)).val :
    UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L] _
  filter_upwards [mulH1L2_ae_eq u _, (contRepOfH1_ae_eq_and_bound u).1] with x hx hxu
  rw [hx, PeriodicSobolev.val_toLower, hxu]

/-- Left subtraction distributivity for `mulH1`. -/
theorem mulH1_sub_left {L : ℝ} [Fact (0 < L)] (u₁ u₂ v : HPer L 1) :
    mulH1 (u₁ - u₂) v = mulH1 u₁ v - mulH1 u₂ v := by
  apply PeriodicSobolev.ext; apply Lp.ext
  filter_upwards [mulH1_ae_eq (u₁ - u₂) v, Lp.coeFn_sub (mulH1 u₁ v).val (mulH1 u₂ v).val,
    mulH1_ae_eq u₁ v, mulH1_ae_eq u₂ v, Lp.coeFn_sub u₁.val u₂.val] with x h1 h2 h3 h4 h5
  rw [PeriodicSobolev.val_sub, h1, h2, Pi.sub_apply, h3, h4, PeriodicSobolev.val_sub, h5,
    Pi.sub_apply]; ring

/-- Right subtraction distributivity for `mulH1`. -/
theorem mulH1_sub_right {L : ℝ} [Fact (0 < L)] (u v₁ v₂ : HPer L 1) :
    mulH1 u (v₁ - v₂) = mulH1 u v₁ - mulH1 u v₂ := by
  apply PeriodicSobolev.ext; apply Lp.ext
  filter_upwards [mulH1_ae_eq u (v₁ - v₂), Lp.coeFn_sub (mulH1 u v₁).val (mulH1 u v₂).val,
    mulH1_ae_eq u v₁, mulH1_ae_eq u v₂, Lp.coeFn_sub v₁.val v₂.val] with x h1 h2 h3 h4 h5
  rw [PeriodicSobolev.val_sub, h1, h2, Pi.sub_apply, h3, h4, PeriodicSobolev.val_sub, h5,
    Pi.sub_apply]; ring

/-- Joint continuity of Banach-algebra multiplication on $H^1_{\mathrm{per}}([0, L])$. -/
theorem continuous_mulH1 (L : ℝ) [Fact (0 < L)] :
    Continuous fun p : HPer L 1 × HPer L 1 ↦ mulH1 p.1 p.2 :=
  continuous_of_sub_bound (mulH1 (L := L))
    (fun a₁ a₂ b₁ b₂ ↦ by rw [mulH1_sub_left, mulH1_sub_right]; abel)
    (mul_pos (Real.sqrt_pos.2 (by norm_num)) (sobolevH1LInfConst_pos L)) norm_mulH1_le

/-! ### 3. Cubic Nonlinearity $Q$, Domain Regularity, and Local Lipschitz Estimate -/

/-- Semilinear reaction term $Q(\phi, \psi) = (0, \partial_x(\phi - \phi^3))$ on
$X = H^2_{\mathrm{per}, m}([0, L]) \times L^2_{\mathrm{per}, m}([0, L])$ (Lemma 2.2, line 363). -/
def nonlinearQ (L : ℝ) [Fact (0 < L)] (U : PhaseSpace L) : PhaseSpace L :=
  let φ1 : HPer L 1 := PeriodicSobolev.toLower (by omega : 1 ≤ 2) U.1.1
  let rhs : HPer L 1 := φ1 - mulH1 φ1 (mulH1 φ1 φ1)
  (0, ⟨dxCLM L 0 rhs, (mem_periodicZeroMeanSubspace_iff _).2 (isPeriodicZeroMean_dxCLM rhs)⟩)

/-- Definitional unfolding of `nonlinearQ`. -/
theorem nonlinearQ_def (L : ℝ) [Fact (0 < L)] (U : PhaseSpace L) :
    nonlinearQ L U =
      let φ1 : HPer L 1 := PeriodicSobolev.toLower (by omega : 1 ≤ 2) U.1.1
      let rhs : HPer L 1 := φ1 - mulH1 φ1 (mulH1 φ1 φ1)
      (0, ⟨dxCLM L 0 rhs,
        (mem_periodicZeroMeanSubspace_iff _).2 (isPeriodicZeroMean_dxCLM rhs)⟩) := by
  simp only [nonlinearQ]

/-- Growth bound for `nonlinearQ L U` in terms of `‖PeriodicSobolev.toLower _ U.1.1‖`. -/
theorem norm_nonlinearQ_le_of_h1_bound (L : ℝ) [Fact (0 < L)] (U : PhaseSpace L) :
    let φ1 : HPer L 1 := PeriodicSobolev.toLower (by omega : 1 ≤ 2) U.1.1
    ‖nonlinearQ L U‖ ≤
      (1 + (Real.sqrt 5 * sobolevH1LInfConst L) ^ 2 * ‖φ1‖ ^ 2) * ‖φ1‖ := by
  intro φ1
  let C := Real.sqrt 5 * sobolevH1LInfConst L
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg 5) (sobolevH1LInfConst_pos L).le
  have hnorm : ‖nonlinearQ L U‖ = ‖(nonlinearQ L U).2‖ :=
    max_eq_right (by change ‖(0 : HPerM L 2)‖ ≤ _; rw [norm_zero]; exact norm_nonneg _)
  rw [hnorm, nonlinearQ_def]
  change ‖dxCLM L 0 (φ1 - mulH1 φ1 (mulH1 φ1 φ1))‖ ≤ _
  have hcube : ‖mulH1 φ1 (mulH1 φ1 φ1)‖ ≤ C ^ 2 * ‖φ1‖ ^ 3 := by
    calc ‖mulH1 φ1 (mulH1 φ1 φ1)‖
        ≤ C * ‖φ1‖ * ‖mulH1 φ1 φ1‖ := norm_mulH1_le _ _
      _ ≤ C * ‖φ1‖ * (C * ‖φ1‖ * ‖φ1‖) :=
          mul_le_mul_of_nonneg_left (norm_mulH1_le _ _) (mul_nonneg hC (norm_nonneg _))
      _ = C ^ 2 * ‖φ1‖ ^ 3 := by ring
  calc ‖dxCLM L 0 (φ1 - mulH1 φ1 (mulH1 φ1 φ1))‖
      ≤ ‖φ1 - mulH1 φ1 (mulH1 φ1 φ1)‖ := norm_dxCLM_apply_le _
    _ ≤ ‖φ1‖ + ‖mulH1 φ1 (mulH1 φ1 φ1)‖ := norm_sub_le _ _
    _ ≤ ‖φ1‖ + C ^ 2 * ‖φ1‖ ^ 3 := add_le_add le_rfl hcube
    _ = (1 + C ^ 2 * ‖φ1‖ ^ 2) * ‖φ1‖ := by ring

private def cubicDerivH1 {L : ℝ} [Fact (0 < L)] (φ2 : HPerM L 2) : HPer L 1 :=
  let φ1 : HPer L 1 := PeriodicSobolev.toLower (by omega : 1 ≤ 2) φ2.1
  let dφ1 : HPer L 1 := dxCLM L 1 φ2.1
  mulH1 (mulH1 φ1 φ1) dφ1 + (2 : ℝ) • mulH1 φ1 (mulH1 φ1 dφ1)

private theorem continuous_cubicDerivH1 (L : ℝ) [Fact (0 < L)] :
    Continuous (cubicDerivH1 (L := L)) := by
  have hcm := continuous_mulH1 L
  let f1 : HPerM L 2 → HPer L 1 := fun φ2 ↦ PeriodicSobolev.toLower (by omega : 1 ≤ 2) φ2.1
  let f2 : HPerM L 2 → HPer L 1 := fun φ2 ↦ dxCLM L 1 φ2.1
  have hf1 : Continuous f1 :=
    (PeriodicSobolev.toLower (by omega : 1 ≤ 2)).continuous.comp
      (periodicZeroMeanSubspace 1 L 2).subtypeL.continuous
  have hf2 : Continuous f2 :=
    (dxCLM L 1).continuous.comp (periodicZeroMeanSubspace 1 L 2).subtypeL.continuous
  exact (hcm.comp ((hcm.comp (hf1.prodMk hf1)).prodMk hf2)).add
    ((hcm.comp (hf1.prodMk (hcm.comp (hf1.prodMk hf2)))).const_smul (2 : ℝ))

private theorem dxCLM_toLower_one {L : ℝ} [hL : Fact (0 < L)] (u : HPer L 2) :
    dxCLM L 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) u) =
      PeriodicSobolev.toLower (by omega : 0 ≤ 1) (dxCLM L 1 u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic hL.out (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [torusCosCoeff_dxCLM, PeriodicSobolev.val_toLower]
  · simp only [torusSinCoeff_dxCLM, PeriodicSobolev.val_toLower]

private theorem dxCLM_cubic_eq_toLower_cubicDerivH1 {L : ℝ} [Fact (0 < L)] (φ2 : HPerM L 2) :
    let φ1 : HPer L 1 := PeriodicSobolev.toLower (by omega : 1 ≤ 2) φ2.1
    dxCLM L 0 (mulH1 φ1 (mulH1 φ1 φ1)) =
      PeriodicSobolev.toLower (by omega : 0 ≤ 1) (cubicDerivH1 φ2) := by
  intro φ1
  rw [dxCLM_mulH1, dxCLM_mulH1, dxCLM_toLower_one φ2.1]
  apply PeriodicSobolev.ext; apply Lp.ext
  rw [PeriodicSobolev.val_toLower, cubicDerivH1]
  let dφ0 := PeriodicSobolev.toLower (by omega : 0 ≤ 1) (dxCLM L 1 φ2.1)
  filter_upwards [Lp.coeFn_add (mulH1L2 (mulH1 φ1 φ1) dφ0).val
      (mulH1L2 φ1 (mulH1L2 φ1 dφ0 + mulH1L2 φ1 dφ0)).val,
    mulH1L2_ae_eq (mulH1 φ1 φ1) dφ0,
    mulH1L2_ae_eq φ1 (mulH1L2 φ1 dφ0 + mulH1L2 φ1 dφ0),
    Lp.coeFn_add (mulH1L2 φ1 dφ0).val (mulH1L2 φ1 dφ0).val,
    mulH1L2_ae_eq φ1 dφ0,
    Lp.coeFn_add (mulH1 (mulH1 φ1 φ1) (dxCLM L 1 φ2.1)).val
      ((2 : ℝ) • mulH1 φ1 (mulH1 φ1 (dxCLM L 1 φ2.1))).val,
    Lp.coeFn_smul (2 : ℝ) (mulH1 φ1 (mulH1 φ1 (dxCLM L 1 φ2.1))).val,
    mulH1_ae_eq (mulH1 φ1 φ1) (dxCLM L 1 φ2.1),
    mulH1_ae_eq φ1 (mulH1 φ1 (dxCLM L 1 φ2.1)),
    mulH1_ae_eq φ1 (dxCLM L 1 φ2.1),
    (contRepOfH1_ae_eq_and_bound (mulH1 φ1 φ1)).1,
    (contRepOfH1_ae_eq_and_bound φ1).1] with x ha hb hc hd he hf hg hh hi hj hk hl
  rw [PeriodicSobolev.val_add (mulH1L2 (mulH1 φ1 φ1) dφ0)
      (mulH1L2 φ1 (mulH1L2 φ1 dφ0 + mulH1L2 φ1 dφ0)),
    PeriodicSobolev.val_add (mulH1 (mulH1 φ1 φ1) (dxCLM L 1 φ2.1))
      ((2 : ℝ) • mulH1 φ1 (mulH1 φ1 (dxCLM L 1 φ2.1))),
    ha, Pi.add_apply, hb, hc,
    PeriodicSobolev.val_add (mulH1L2 φ1 dφ0) (mulH1L2 φ1 dφ0),
    hd, Pi.add_apply, he, hf, Pi.add_apply,
    PeriodicSobolev.val_smul (2 : ℝ) (mulH1 φ1 (mulH1 φ1 (dxCLM L 1 φ2.1))),
    hg, Pi.smul_apply, smul_eq_mul, hh, hi, hj, ← hk, ← hl]
  dsimp only [dφ0]; rw [PeriodicSobolev.val_toLower]; ring

/-- Domain invariance $Q(X) \subseteq D(A)$ and continuity of $U \mapsto A(Q(U))$ on $X$. -/
theorem nonlinearQ_mem_domain_and_continuous_generator (L : ℝ) [Fact (0 < L)] :
    ∃ (hmem : ∀ U : PhaseSpace L, nonlinearQ L U ∈ (semigroupGeneratorA L).domain)
      (g : PhaseSpace L → PhaseSpace L), Continuous g ∧
        ∀ U : PhaseSpace L, semigroupGeneratorA L ⟨nonlinearQ L U, hmem U⟩ = g U := by
  have hzm (U : PhaseSpace L) :
      IsPeriodicZeroMean (PeriodicSobolev.toL2 (cubicDerivH1 U.1)) := by
    rw [← PeriodicSobolev.toL2_toLower (by omega : 0 ≤ 1), ← dxCLM_cubic_eq_toLower_cubicDerivH1]
    exact isPeriodicZeroMean_dxCLM _
  let dCubic : PhaseSpace L → HPerM L 1 := fun U ↦
    ⟨cubicDerivH1 U.1, (mem_periodicZeroMeanSubspace_iff _).2 (hzm U)⟩
  have hlift (U : PhaseSpace L) :
      (nonlinearQ L U).2 = toLowerHPerM (by omega : 0 ≤ 1) (dxZeroMeanCLM L 1 U.1 - dCubic U) := by
    ext1; apply PeriodicSobolev.ext
    rw [coe_toLowerHPerM, PeriodicSobolev.val_toLower]
    dsimp only [nonlinearQ, dCubic]
    rw [(dxCLM L 0).map_sub, dxCLM_toLower_one, dxCLM_cubic_eq_toLower_cubicDerivH1,
      Submodule.coe_sub, PeriodicSobolev.val_sub, PeriodicSobolev.val_sub,
      PeriodicSobolev.val_toLower, PeriodicSobolev.val_toLower, coe_dxZeroMeanCLM]
  have hmem : ∀ U : PhaseSpace L, nonlinearQ L U ∈ (semigroupGeneratorA L).domain := fun U ↦ by
    rw [mem_semigroupGeneratorA_domain_iff]
    refine ⟨memPeriodicSobolev_zero Fact.out 3, ?_⟩
    rw [hlift U, coe_toLowerHPerM, PeriodicSobolev.val_toLower]
    exact (dxZeroMeanCLM L 1 U.1 - dCubic U).1.mem
  refine ⟨hmem, fun U ↦ (U.1 - dxInvCLM L 1 (dCubic U), 0), ?_, fun U ↦ ?_⟩
  · have hdc : Continuous dCubic := ((continuous_cubicDerivH1 L).comp continuous_fst).subtype_mk _
    exact (continuous_fst.sub ((dxInvCLM L 1).continuous.comp hdc)).prodMk continuous_const
  · rw [semigroupGeneratorA_apply ⟨nonlinearQ L U, hmem U⟩ 0 (dxZeroMeanCLM L 1 U.1 - dCubic U)
      rfl (by rw [hlift U, coe_toLowerHPerM, PeriodicSobolev.val_toLower])]
    rw [(dxInvCLM L 1).map_sub, dxInvCLM_dxZeroMeanCLM,
      (dxZeroMeanCLM L 2).map_zero, (dxZeroMeanCLM L 1).map_zero, (dxZeroMeanCLM L 0).map_zero]

/-- Local Lipschitz continuity of `nonlinearQ` on bounded balls of $X$
(`\eqref{eq7.1.lemma}`, lines 366–390). -/
theorem nonlinearQ_lipschitzOn_ball (L : ℝ) [Fact (0 < L)] (R : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ U₁ ∈ Metric.closedBall (0 : PhaseSpace L) R,
      ∀ U₂ ∈ Metric.closedBall (0 : PhaseSpace L) R,
        ‖nonlinearQ L U₁ - nonlinearQ L U₂‖ ≤ M * ‖U₁ - U₂‖ := by
  let R₀ := max R 0
  let C := Real.sqrt 5 * sobolevH1LInfConst L
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg 5) (sobolevH1LInfConst_pos L).le
  refine ⟨1 + 3 * C ^ 2 * R₀ ^ 2, by positivity, fun U₁ hU₁ U₂ hU₂ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hU₁ hU₂
  have hφ₁_le : ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) U₁.1.1‖ ≤ R₀ :=
    (norm_toLower_apply_le _ U₁.1.1).trans ((le_max_left _ _).trans (hU₁.trans (le_max_left _ _)))
  have hφ₂_le : ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) U₂.1.1‖ ≤ R₀ :=
    (norm_toLower_apply_le _ U₂.1.1).trans ((le_max_left _ _).trans (hU₂.trans (le_max_left _ _)))
  have hdiff_le : ‖PeriodicSobolev.toLower (by omega : 1 ≤ 2) U₁.1.1 -
      PeriodicSobolev.toLower (by omega : 1 ≤ 2) U₂.1.1‖ ≤ ‖U₁ - U₂‖ := by
    rw [← map_sub]; exact (norm_toLower_apply_le _ (U₁.1 - U₂.1).1).trans (le_max_left _ _)
  let φ₁ : HPer L 1 := PeriodicSobolev.toLower (by omega : 1 ≤ 2) U₁.1.1
  let φ₂ : HPer L 1 := PeriodicSobolev.toLower (by omega : 1 ≤ 2) U₂.1.1
  have hcubic_id : mulH1 φ₁ (mulH1 φ₁ φ₁) - mulH1 φ₂ (mulH1 φ₂ φ₂) =
      mulH1 (φ₁ - φ₂) (mulH1 φ₁ φ₁ + mulH1 φ₁ φ₂ + mulH1 φ₂ φ₂) := by
    apply PeriodicSobolev.ext; apply Lp.ext
    have hφsub : ((φ₁ - φ₂).val : UnitAddTorus (Fin 1) → ℝ) =ᵐ[periodicBoxMeasure 1 L]
        (φ₁.val : UnitAddTorus (Fin 1) → ℝ) - (φ₂.val : UnitAddTorus (Fin 1) → ℝ) := by
      rw [PeriodicSobolev.val_sub]; exact Lp.coeFn_sub _ _
    filter_upwards [Lp.coeFn_sub (mulH1 φ₁ (mulH1 φ₁ φ₁)).val (mulH1 φ₂ (mulH1 φ₂ φ₂)).val,
      mulH1_ae_eq φ₁ (mulH1 φ₁ φ₁), mulH1_ae_eq φ₁ φ₁,
      mulH1_ae_eq φ₂ (mulH1 φ₂ φ₂), mulH1_ae_eq φ₂ φ₂,
      mulH1_ae_eq (φ₁ - φ₂) (mulH1 φ₁ φ₁ + mulH1 φ₁ φ₂ + mulH1 φ₂ φ₂), hφsub,
      Lp.coeFn_add (mulH1 φ₁ φ₁ + mulH1 φ₁ φ₂).val (mulH1 φ₂ φ₂).val,
      Lp.coeFn_add (mulH1 φ₁ φ₁).val (mulH1 φ₁ φ₂).val,
      mulH1_ae_eq φ₁ φ₂] with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    rw [PeriodicSobolev.val_sub (mulH1 φ₁ (mulH1 φ₁ φ₁)) (mulH1 φ₂ (mulH1 φ₂ φ₂)),
      h1, Pi.sub_apply, h2, h3, h4, h5, h6, h7, Pi.sub_apply,
      PeriodicSobolev.val_add (mulH1 φ₁ φ₁ + mulH1 φ₁ φ₂) (mulH1 φ₂ φ₂),
      h8, Pi.add_apply, PeriodicSobolev.val_add (mulH1 φ₁ φ₁) (mulH1 φ₁ φ₂),
      h9, Pi.add_apply, h3, h10, h5]; ring
  have hmul_le (a b : HPer L 1) (ha : ‖a‖ ≤ R₀) (hb : ‖b‖ ≤ R₀) : ‖mulH1 a b‖ ≤ C * R₀ ^ 2 :=
    (norm_mulH1_le a b).trans (by
      have h : C * ‖a‖ * ‖b‖ ≤ C * R₀ * R₀ := by gcongr
      linarith [show C * R₀ * R₀ = C * R₀ ^ 2 by ring])
  have hquad_bd : ‖mulH1 φ₁ φ₁ + mulH1 φ₁ φ₂ + mulH1 φ₂ φ₂‖ ≤ 3 * C * R₀ ^ 2 := by
    calc ‖mulH1 φ₁ φ₁ + mulH1 φ₁ φ₂ + mulH1 φ₂ φ₂‖
        ≤ ‖mulH1 φ₁ φ₁ + mulH1 φ₁ φ₂‖ + ‖mulH1 φ₂ φ₂‖ := norm_add_le _ _
      _ ≤ ‖mulH1 φ₁ φ₁‖ + ‖mulH1 φ₁ φ₂‖ + ‖mulH1 φ₂ φ₂‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ C * R₀ ^ 2 + C * R₀ ^ 2 + C * R₀ ^ 2 :=
          add_le_add (add_le_add (hmul_le _ _ hφ₁_le hφ₁_le) (hmul_le _ _ hφ₁_le hφ₂_le))
            (hmul_le _ _ hφ₂_le hφ₂_le)
      _ = 3 * C * R₀ ^ 2 := by ring
  have hcubic_bd : ‖mulH1 φ₁ (mulH1 φ₁ φ₁) - mulH1 φ₂ (mulH1 φ₂ φ₂)‖ ≤
      3 * C ^ 2 * R₀ ^ 2 * ‖φ₁ - φ₂‖ := by
    rw [hcubic_id]
    exact (norm_mulH1_le _ _).trans ((mul_le_mul_of_nonneg_left hquad_bd
      (mul_nonneg hC (norm_nonneg _))).trans_eq (by ring))
  have hnorm_diff : ‖nonlinearQ L U₁ - nonlinearQ L U₂‖ =
      ‖dxCLM L 0 (φ₁ - mulH1 φ₁ (mulH1 φ₁ φ₁)) - dxCLM L 0 (φ₂ - mulH1 φ₂ (mulH1 φ₂ φ₂))‖ :=
    max_eq_right (by change ‖(0 : HPerM L 2) - 0‖ ≤ _; simp)
  rw [hnorm_diff, ← map_sub,
    show (φ₁ - mulH1 φ₁ (mulH1 φ₁ φ₁)) - (φ₂ - mulH1 φ₂ (mulH1 φ₂ φ₂)) =
      (φ₁ - φ₂) - (mulH1 φ₁ (mulH1 φ₁ φ₁) - mulH1 φ₂ (mulH1 φ₂ φ₂)) by abel]
  have h1 := (norm_dxCLM_apply_le ((φ₁ - φ₂) -
    (mulH1 φ₁ (mulH1 φ₁ φ₁) - mulH1 φ₂ (mulH1 φ₂ φ₂)))).trans ((norm_sub_le _ _).trans
      (add_le_add le_rfl hcubic_bd))
  exact h1.trans ((by ring : ‖φ₁ - φ₂‖ + 3 * C ^ 2 * R₀ ^ 2 * ‖φ₁ - φ₂‖ =
    (1 + 3 * C ^ 2 * R₀ ^ 2) * ‖φ₁ - φ₂‖).le.trans
    (mul_le_mul_of_nonneg_left hdiff_le (by positivity)))

/-- Continuity of the cubic nonlinearity `nonlinearQ L` on $X$. -/
theorem continuous_nonlinearQ (L : ℝ) [Fact (0 < L)] : Continuous (nonlinearQ L) := by
  rw [Metric.continuous_iff]; intro U₀ ε hε
  obtain ⟨M, _, hM⟩ := nonlinearQ_lipschitzOn_ball L (‖U₀‖ + 1)
  have hM1 : 0 < M + 1 := by linarith
  refine ⟨min 1 (ε / (M + 1)), lt_min zero_lt_one (div_pos hε hM1), fun U hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have hU₀ : U₀ ∈ Metric.closedBall (0 : PhaseSpace L) (‖U₀‖ + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]; linarith
  have hU : U ∈ Metric.closedBall (0 : PhaseSpace L) (‖U₀‖ + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith [norm_sub_norm_le U U₀, hdist.le.trans (min_le_left _ _)]
  have h1 := (hM U hU U₀ hU₀).trans
    (mul_le_mul_of_nonneg_right (show M ≤ M + 1 by linarith) (norm_nonneg (U - U₀)))
  have h2 := mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _)) hM1
  rw [mul_div_cancel₀ ε hM1.ne'] at h2; exact h1.trans_lt h2

end CubicNonlinearity

end Papers.arxiv_2506_05547

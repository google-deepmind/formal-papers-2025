module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basheer Joudeh, Boris Škorić, "Numerical
   evaluation of Gaussian mixture entropy", arXiv:2503.14047 (v2),
   https://arxiv.org/abs/2503.14047. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2503_14047.PolyfitEntropy
public import Papers.arxiv_2503_14047.TaylorEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Single-Gaussian Volume Profile (Appendix F) and Table 1 Mixture Witnesses

This module formalizes Appendix F (`\label{app:volume}`, Eq. (50)–(51)), the Section 4 small-$s$
asymptotic discussion, and concrete Section 3 Table 1 Gaussian mixture non-vacuity witnesses of
Basheer Joudeh and Boris Škorić, *"Numerical evaluation of Gaussian mixture entropy"*
(`arXiv:2503.14047v2`):
* **Appendix F radial & $n$-dimensional superlevel volume analysis**:
  `singleGaussianPeak`, `singleGaussianRadialProfile`, `singleGaussianRadialInv`,
  `singleGaussianVolumeProfile`, Jacobian derivation `singleGaussianVolumeKernel_eq`, small-$s$
  asymptotics (`mul_singleGaussianVolumeProfile_two`,
  `tendsto_mul_singleGaussianVolumeProfile_nhdsGT_zero`,
  `tendsto_sq_mul_singleGaussianVolumeProfile_nhdsGT_zero`), and the genuine $n$-dimensional
  superlevel characterization (`superlevel_multivariateGaussianPDFReal_zero_smul_one`,
  `volume_real_superlevel_isotropicGaussian`, and
  `hasDerivAt_volume_real_superlevel_isotropicGaussian`).
* **Section 3 Table 1 concrete Gaussian mixture witnesses (Cases 1a, 1b, and 2a)**:
  concrete weights, means, positive-definite covariances (including the non-diagonal, distinct
  covariances of Case 1b), and joint instantiations of Theorem 1, Eq. (14), Theorem 2, and the
  closed-form component-entropy upper bound.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2503_14047

open Convexity Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Matrix RealInnerProductSpace Topology

/-! ### 1. Appendix F: Volume $V(s)$ for a Single Isotropic Gaussian (`\label{app:volume}`) -/
/-- Peak density $f_{\mathrm{max}} = \frac{1}{(\sigma \sqrt{2\pi})^n}$ of a single $n$-dimensional
isotropic Gaussian $\mathcal{N}_{0, \sigma^2 I_n}$ (Appendix F, line 761). -/
noncomputable def singleGaussianPeak (n : ℕ) (σ : ℝ) : ℝ :=
  1 / (σ * Real.sqrt (2 * Real.pi)) ^ n
/-- Definitional unfolding of `singleGaussianPeak`. -/
theorem singleGaussianPeak_def (n : ℕ) (σ : ℝ) :
    singleGaussianPeak n σ = 1 / (σ * Real.sqrt (2 * Real.pi)) ^ n := by rfl
/-- Strict positivity of `singleGaussianPeak n σ` for $\sigma > 0$. -/
theorem singleGaussianPeak_pos (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    0 < singleGaussianPeak n σ := by
  rw [singleGaussianPeak_def]; positivity
/-- The canonical density `multivariateGaussianPDFReal` of $\mathcal{N}_{0, \sigma^2 I_n}$ at the
origin equals `singleGaussianPeak n σ` for $\sigma > 0$ (Appendix F, line 761). -/
theorem multivariateGaussianPDFReal_zero_smul_one_eq_singleGaussianPeak (n : ℕ) {σ : ℝ}
    (hσ : 0 < σ) :
    multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n))
        ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0 =
      singleGaussianPeak n σ := by
  rw [multivariateGaussianPDFReal_self, Fintype.card_fin, Matrix.det_smul, Fintype.card_fin,
    Matrix.det_one, mul_one, singleGaussianPeak_def, one_div, mul_pow, mul_inv]
  have h2π : (2 * Real.pi) ^ (-(n : ℝ) / 2) = (Real.sqrt (2 * Real.pi) ^ n)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      ← Real.rpow_neg (by positivity)]
    congr 1; ring
  have hσpow : ((σ ^ 2) ^ n) ^ (-(1 : ℝ) / 2) = (σ ^ n)⁻¹ := by
    have hcomm : (σ ^ 2) ^ n = (σ ^ n) ^ (2 : ℕ) := pow_right_comm σ 2 n
    rw [hcomm, ← Real.rpow_natCast (σ ^ n) 2, ← Real.rpow_mul (pow_nonneg hσ.le n),
      show (2 : ℕ) * (-(1 : ℝ) / 2) = -1 by push_cast; ring, Real.rpow_neg_one]
  rw [h2π, hσpow, mul_comm]
/-- Radial density profile $y(r) = \frac{\exp(-r^2 / (2\sigma^2))}{(\sigma \sqrt{2\pi})^n}$ of a
single $n$-dimensional isotropic Gaussian $\mathcal{N}_{0, \sigma^2 I_n}$
(Appendix F, Eq. (50)). -/
noncomputable def singleGaussianRadialProfile (n : ℕ) (σ r : ℝ) : ℝ :=
  Real.exp (-r ^ 2 / (2 * σ ^ 2)) / (σ * Real.sqrt (2 * Real.pi)) ^ n
/-- Definitional unfolding of `singleGaussianRadialProfile`. -/
theorem singleGaussianRadialProfile_def (n : ℕ) (σ r : ℝ) :
    singleGaussianRadialProfile n σ r =
      Real.exp (-r ^ 2 / (2 * σ ^ 2)) / (σ * Real.sqrt (2 * Real.pi)) ^ n := by rfl
/-- Writing `singleGaussianRadialProfile` as `singleGaussianPeak n σ * exp(-r^2 / (2σ^2))`. -/
theorem singleGaussianRadialProfile_eq_mul_singleGaussianPeak (n : ℕ) (σ r : ℝ) :
    singleGaussianRadialProfile n σ r =
      singleGaussianPeak n σ * Real.exp (-r ^ 2 / (2 * σ ^ 2)) := by
  rw [singleGaussianRadialProfile_def, singleGaussianPeak_def]; ring
/-- At $r = 0$, `singleGaussianRadialProfile n σ 0 = singleGaussianPeak n σ`. -/
@[simp, grind =]
theorem singleGaussianRadialProfile_zero (n : ℕ) (σ : ℝ) :
    singleGaussianRadialProfile n σ 0 = singleGaussianPeak n σ := by
  simp [singleGaussianRadialProfile_eq_mul_singleGaussianPeak]
/-- Inverse radial density profile
$y^{\mathrm{inv}}(s) = \sqrt{-2\sigma^2 \ln(s (\sigma \sqrt{2\pi})^n)}$
(Appendix F, Eq. (51)). -/
noncomputable def singleGaussianRadialInv (n : ℕ) (σ s : ℝ) : ℝ :=
  Real.sqrt (-2 * σ ^ 2 * Real.log (s * (σ * Real.sqrt (2 * Real.pi)) ^ n))
/-- Definitional unfolding of `singleGaussianRadialInv`. -/
theorem singleGaussianRadialInv_def (n : ℕ) (σ s : ℝ) :
    singleGaussianRadialInv n σ s =
      Real.sqrt (-2 * σ ^ 2 * Real.log (s * (σ * Real.sqrt (2 * Real.pi)) ^ n)) := by rfl
/-- Nonnegativity of `singleGaussianRadialInv n σ s`. -/
theorem singleGaussianRadialInv_nonneg (n : ℕ) (σ s : ℝ) :
    0 ≤ singleGaussianRadialInv n σ s :=
  Real.sqrt_nonneg _
/-- Expressing `singleGaussianRadialInv n σ s` in terms of `singleGaussianPeak n σ / s`:
$y^{\mathrm{inv}}(s) = \sigma \sqrt{2 \ln(f_{\mathrm{max}} / s)}$ for $\sigma > 0$. -/
theorem singleGaussianRadialInv_eq (n : ℕ) {σ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    singleGaussianRadialInv n σ s =
      σ * Real.sqrt (2 * Real.log (singleGaussianPeak n σ / s)) := by
  have hinv : s * (σ * Real.sqrt (2 * Real.pi)) ^ n = (singleGaussianPeak n σ / s)⁻¹ := by
    rw [singleGaussianPeak_def, one_div, inv_div, div_inv_eq_mul]
  have h_inside :
      -2 * σ ^ 2 * Real.log (s * (σ * Real.sqrt (2 * Real.pi)) ^ n) =
        σ ^ 2 * (2 * Real.log (singleGaussianPeak n σ / s)) := by
    rw [hinv, Real.log_inv]; ring
  rw [singleGaussianRadialInv_def, h_inside, Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
/-- **Appendix F, line 760**: for $\sigma > 0$ and $0 < s \le f_{\mathrm{max}}$,
$y(y^{\mathrm{inv}}(s)) = s$. -/
theorem singleGaussianRadialProfile_inv (n : ℕ) {σ s : ℝ} (hσ : 0 < σ)
    (hs0 : 0 < s) (hs1 : s ≤ singleGaussianPeak n σ) :
    singleGaussianRadialProfile n σ (singleGaussianRadialInv n σ s) = s := by
  have hden : 0 < (σ * Real.sqrt (2 * Real.pi)) ^ n := by positivity
  have hprod_pos : 0 < s * (σ * Real.sqrt (2 * Real.pi)) ^ n := mul_pos hs0 hden
  have hprod_le : s * (σ * Real.sqrt (2 * Real.pi)) ^ n ≤ 1 := by
    rw [singleGaussianPeak_def] at hs1; exact (le_div_iff₀ hden).mp hs1
  have hlog_nonpos : Real.log (s * (σ * Real.sqrt (2 * Real.pi)) ^ n) ≤ 0 :=
    Real.log_nonpos hprod_pos.le hprod_le
  have hrad_nonneg : 0 ≤ -2 * σ ^ 2 * Real.log (s * (σ * Real.sqrt (2 * Real.pi)) ^ n) :=
    mul_nonneg_of_nonpos_of_nonpos (by nlinarith) hlog_nonpos
  have hsq : (singleGaussianRadialInv n σ s) ^ 2 =
      -2 * σ ^ 2 * Real.log (s * (σ * Real.sqrt (2 * Real.pi)) ^ n) := by
    rw [singleGaussianRadialInv_def, Real.sq_sqrt hrad_nonneg]
  have hexp_arg : -(singleGaussianRadialInv n σ s) ^ 2 / (2 * σ ^ 2) =
      Real.log (s * (σ * Real.sqrt (2 * Real.pi)) ^ n) := by
    rw [hsq]
    have hσ2 : 2 * σ ^ 2 ≠ 0 := by positivity
    field_simp [hσ2]
  rw [singleGaussianRadialProfile_def, hexp_arg, Real.exp_log hprod_pos,
    mul_div_cancel_right₀ s hden.ne']
/-- Derivative of the radial Gaussian profile $y'(r) = -y(r) \frac{r}{\sigma^2}$
(Appendix F, lines 751–754). -/
theorem hasDerivAt_singleGaussianRadialProfile (n : ℕ) {σ : ℝ} (hσ : 0 < σ) (r : ℝ) :
    HasDerivAt (singleGaussianRadialProfile n σ)
      (-(singleGaussianRadialProfile n σ r * (r / σ ^ 2))) r := by
  have hquad : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (2 * σ ^ 2)) (-r / σ ^ 2) r := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)) (-((2 : ℕ) * r ^ (2 - 1))) r :=
      (hasDerivAt_pow 2 r).neg
    have h2 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (2 * σ ^ 2))
        (-((2 : ℕ) * r ^ (2 - 1)) / (2 * σ ^ 2)) r := h1.div_const (2 * σ ^ 2)
    refine h2.congr_deriv ?_
    have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
    push_cast; field_simp [hσ2]
  refine ((hquad.exp).div_const ((σ * Real.sqrt (2 * Real.pi)) ^ n)).congr_deriv ?_
  rw [singleGaussianRadialProfile_def]; ring
/-- The unnormalized single-Gaussian volume profile
$V_0(s) = \frac{1}{s} \left(\ln \frac{f_{\mathrm{max}}}{s}\right)^{\frac{n}{2} - 1}$
(Appendix F, Eq. (51) and Section 4, line 585). -/
noncomputable def singleGaussianVolumeProfile (n : ℕ) (σ s : ℝ) : ℝ :=
  (1 / s) * (Real.log (singleGaussianPeak n σ / s)) ^ ((n : ℝ) / 2 - 1)
/-- Definitional unfolding of `singleGaussianVolumeProfile`. -/
theorem singleGaussianVolumeProfile_def (n : ℕ) (σ s : ℝ) :
    singleGaussianVolumeProfile n σ s =
      (1 / s) * (Real.log (singleGaussianPeak n σ / s)) ^ ((n : ℝ) / 2 - 1) := by rfl
/-- **Appendix F, Eq. (51) Jacobian derivation**: at $r = y^{\mathrm{inv}}(s)$ for $\sigma > 0$
and $0 < s < f_{\mathrm{max}}$, the radial volume kernel
$\frac{r^{n-1}}{y(r) \cdot (r / \sigma^2)}$ reduces to
$\sigma^2 (2\sigma^2)^{\frac{n}{2} - 1} \frac{1}{s}
\left(\ln \frac{f_{\mathrm{max}}}{s}\right)^{\frac{n}{2} - 1}$. -/
theorem singleGaussianVolumeKernel_eq (n : ℕ) {σ s : ℝ} (hσ : 0 < σ)
    (hs0 : 0 < s) (hs1 : s < singleGaussianPeak n σ) :
    let r := singleGaussianRadialInv n σ s
    r ^ ((n : ℝ) - 1) / (singleGaussianRadialProfile n σ r * (r / σ ^ 2)) =
      σ ^ 2 * (2 * σ ^ 2) ^ ((n : ℝ) / 2 - 1) * singleGaussianVolumeProfile n σ s := by
  intro r
  set L := Real.log (singleGaussianPeak n σ / s)
  have hdiv_gt : 1 < singleGaussianPeak n σ / s := (one_lt_div hs0).mpr hs1
  have hL_pos : 0 < L := Real.log_pos hdiv_gt
  have hr_eq : r = (2 * σ ^ 2 * L) ^ ((1 : ℝ) / 2) := by
    calc r = σ * Real.sqrt (2 * L) := singleGaussianRadialInv_eq n hσ s
      _ = Real.sqrt (σ ^ 2) * Real.sqrt (2 * L) := by rw [Real.sqrt_sq hσ.le]
      _ = Real.sqrt (2 * σ ^ 2 * L) := by rw [← Real.sqrt_mul (sq_nonneg σ)]; congr 1; ring
      _ = (2 * σ ^ 2 * L) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
  have hr_pos : 0 < r := by rw [hr_eq]; exact Real.rpow_pos_of_pos (by positivity) _
  have hy : singleGaussianRadialProfile n σ r = s :=
    singleGaussianRadialProfile_inv n hσ hs0 hs1.le
  have hr_div : r ^ ((n : ℝ) - 1) / r = r ^ ((n : ℝ) - 2) := by
    nth_rewrite 2 [← Real.rpow_one r]; rw [← Real.rpow_sub hr_pos]; congr 1; ring
  have hr_pow : r ^ ((n : ℝ) - 2) = (2 * σ ^ 2) ^ ((n : ℝ) / 2 - 1) * L ^ ((n : ℝ) / 2 - 1) := by
    rw [hr_eq, ← Real.rpow_mul (by positivity),
      show (1 : ℝ) / 2 * ((n : ℝ) - 2) = (n : ℝ) / 2 - 1 by ring,
      Real.mul_rpow (by positivity) hL_pos.le]
  have halg : r ^ ((n : ℝ) - 1) / (s * (r / σ ^ 2)) =
      σ ^ 2 * (1 / s) * (r ^ ((n : ℝ) - 1) / r) := by
    field_simp [hs0.ne', hr_pos.ne', hσ.ne']
  rw [hy, halg, hr_div, hr_pow, singleGaussianVolumeProfile_def]; dsimp [L]; ring
/-- In dimension $n = 2$, $s \cdot V_0(s) = 1$ for all $s \neq 0$. -/
theorem mul_singleGaussianVolumeProfile_two {σ s : ℝ} (hs : s ≠ 0) :
    s * singleGaussianVolumeProfile 2 σ s = 1 := by
  rw [singleGaussianVolumeProfile_def,
    show ((2 : ℕ) : ℝ) / 2 - 1 = 0 by norm_num, Real.rpow_zero, mul_one, mul_one_div_cancel hs]
/-- **Section 4 Discussion (line 585) — blow-up faster than $1/s$ for $n > 2$**:
as $s \to 0^+$, $s \cdot V_0(s) = (\ln(f_{\mathrm{max}} / s))^{n/2 - 1} \to +\infty$. -/
theorem tendsto_mul_singleGaussianVolumeProfile_nhdsGT_zero {n : ℕ} {σ : ℝ}
    (hn : 2 < n) (hσ : 0 < σ) :
    Tendsto (fun s ↦ s * singleGaussianVolumeProfile n σ s) (𝓝[>] 0) atTop := by
  have hexp : 0 < (n : ℝ) / 2 - 1 := by
    have hn' : (2 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hn; linarith
  have hpeak : 0 < singleGaussianPeak n σ := singleGaussianPeak_pos n hσ
  have hdiv : Tendsto (fun s : ℝ ↦ singleGaussianPeak n σ / s) (𝓝[>] 0) atTop := by
    simp_rw [div_eq_mul_inv]; exact tendsto_inv_nhdsGT_zero.const_mul_atTop hpeak
  have hlim :
      Tendsto (fun s : ℝ ↦ (Real.log (singleGaussianPeak n σ / s)) ^ ((n : ℝ) / 2 - 1))
        (𝓝[>] 0) atTop :=
    (tendsto_rpow_atTop hexp).comp (Real.tendsto_log_atTop.comp hdiv)
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [singleGaussianVolumeProfile_def, ← mul_assoc, mul_one_div_cancel hs.out.ne', one_mul]
/-- **Section 4 Discussion (line 585) — blow-up slower than $1/s^2$**:
for every dimension $n \in \mathbb{N}$ and $\sigma > 0$,
$\lim_{s \to 0^+} s^2 V_0(s) = 0$. -/
theorem tendsto_sq_mul_singleGaussianVolumeProfile_nhdsGT_zero (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun s ↦ s ^ 2 * singleGaussianVolumeProfile n σ s) (𝓝[>] 0) (𝓝 0) := by
  have hpeak : 0 < singleGaussianPeak n σ := singleGaussianPeak_pos n hσ
  have hdiv : Tendsto (fun s : ℝ ↦ singleGaussianPeak n σ / s) (𝓝[>] 0) atTop := by
    simp_rw [div_eq_mul_inv]; exact tendsto_inv_nhdsGT_zero.const_mul_atTop hpeak
  have hlog :
      Tendsto (fun x : ℝ ↦ Real.log x ^ ((n : ℝ) / 2 - 1) / x ^ (1 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_rpow_atTop ((n : ℝ) / 2 - 1) one_pos).tendsto_div_nhds_zero
  have hcomp :
      Tendsto
        (fun s : ℝ ↦
          singleGaussianPeak n σ *
            (Real.log (singleGaussianPeak n σ / s) ^ ((n : ℝ) / 2 - 1) /
              (singleGaussianPeak n σ / s) ^ (1 : ℝ)))
        (𝓝[>] 0) (𝓝 0) := by
    simpa using (hlog.comp hdiv).const_mul (singleGaussianPeak n σ)
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_ne : s ≠ 0 := hs.out.ne'
  have hpeak_ne : singleGaussianPeak n σ ≠ 0 := hpeak.ne'
  rw [singleGaussianVolumeProfile_def, Real.rpow_one]
  field_simp [hs_ne, hpeak_ne]

/-! ### 2. Genuine $n$-Dimensional Measure-Theoretic Appendix F Superlevel Volume & Derivative -/
private lemma inv_smul_one_eq (n : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ =
      (σ ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hσ.ne'),
    one_smul, mul_one]
/-- **Appendix F radial identity in $\mathbb{R}^n$**: the $n$-dimensional isotropic Gaussian
density $\mathcal{N}_{0, \sigma^2 I_n}(\mathbf{x})$ equals `singleGaussianRadialProfile n σ ‖x‖`
for all $\mathbf{x} \in \mathbb{R}^n$ and $\sigma > 0$. -/
theorem multivariateGaussianPDFReal_zero_smul_one_eq_singleGaussianRadialProfile (n : ℕ) {σ : ℝ}
    (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin n)) :
    multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n))
        ((σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) x =
      singleGaussianRadialProfile n σ ‖x‖ := by
  rw [congrFun (multivariateGaussianPDFReal_def 0 ((σ ^ 2) • 1)) x,
    ← multivariateGaussianPDFReal_self 0 ((σ ^ 2) • 1),
    multivariateGaussianPDFReal_zero_smul_one_eq_singleGaussianPeak n hσ,
    singleGaussianRadialProfile_eq_mul_singleGaussianPeak, inv_smul_one_eq n hσ, sub_zero]
  congr 2
  have hlin : ((σ ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).toEuclideanLin x = (σ ^ 2)⁻¹ • x := by
    ext i; simp
  rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq]; ring
/-- **Appendix F superlevel set characterization**: for $\sigma > 0$ and
$0 < s \le f_{\mathrm{max}}$, the superlevel set
$\{\mathbf{x} \in \mathbb{R}^n \mid s \le \mathcal{N}_{0, \sigma^2 I_n}(\mathbf{x})\}$ is the
closed Euclidean ball of radius $y^{\mathrm{inv}}(s)$ centered at the origin. -/
theorem superlevel_multivariateGaussianPDFReal_zero_smul_one (n : ℕ) {σ s : ℝ} (hσ : 0 < σ)
    (hs0 : 0 < s) (hs1 : s ≤ singleGaussianPeak n σ) :
    {x : EuclideanSpace ℝ (Fin n) |
        s ≤ multivariateGaussianPDFReal 0 ((σ ^ 2) • 1) x} =
      Metric.closedBall 0 (singleGaussianRadialInv n σ s) := by
  ext x
  simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  rw [multivariateGaussianPDFReal_zero_smul_one_eq_singleGaussianRadialProfile n hσ x,
    singleGaussianRadialProfile_eq_mul_singleGaussianPeak]
  set fMax : ℝ := singleGaussianPeak n σ
  set R : ℝ := singleGaussianRadialInv n σ s
  have hfMax_pos : 0 < fMax := singleGaussianPeak_pos n hσ
  have hL_nonneg : 0 ≤ Real.log (fMax / s) := Real.log_nonneg ((one_le_div hs0).mpr hs1)
  have hR_nonneg : 0 ≤ R := singleGaussianRadialInv_nonneg n σ s
  have hR_sq : R ^ 2 = 2 * σ ^ 2 * Real.log (fMax / s) := by
    rw [show R = σ * Real.sqrt (2 * Real.log (fMax / s)) from singleGaussianRadialInv_eq n hσ s,
      mul_pow, Real.sq_sqrt (by positivity)]; ring
  have h2σ2_pos : 0 < 2 * σ ^ 2 := by positivity
  calc
    s ≤ fMax * Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2))
        ↔ s / fMax ≤ Real.exp (-‖x‖ ^ 2 / (2 * σ ^ 2)) := (div_le_iff₀' hfMax_pos).symm
    _ ↔ Real.log (s / fMax) ≤ -‖x‖ ^ 2 / (2 * σ ^ 2) := by
        rw [← Real.log_exp (-‖x‖ ^ 2 / (2 * σ ^ 2)),
          Real.log_le_log_iff (div_pos hs0 hfMax_pos) (Real.exp_pos _), Real.log_exp]
    _ ↔ -Real.log (fMax / s) ≤ -‖x‖ ^ 2 / (2 * σ ^ 2) := by rw [← Real.log_inv, inv_div]
    _ ↔ ‖x‖ ^ 2 / (2 * σ ^ 2) ≤ Real.log (fMax / s) := by rw [neg_div, neg_le_neg_iff]
    _ ↔ ‖x‖ ^ 2 ≤ R ^ 2 := by rw [div_le_iff₀ h2σ2_pos, hR_sq, mul_comm (2 * σ ^ 2)]
    _ ↔ ‖x‖ ≤ R := sq_le_sq₀ (norm_nonneg x) hR_nonneg
/-- **Appendix F exact $n$-dimensional superlevel volume**: for $\sigma > 0$ and
$0 < s \le f_{\mathrm{max}}$, the Lebesgue volume of the superlevel set
$\{\mathbf{x} \in \mathbb{R}^n \mid s \le \mathcal{N}_{0, \sigma^2 I_n}(\mathbf{x})\}$ equals
$\frac{(2\pi \sigma^2)^{n/2}}{\Gamma(n/2 + 1)} \left(\ln \frac{f_{\mathrm{max}}}{s}\right)^{n/2}$.
-/
theorem volume_real_superlevel_isotropicGaussian (n : ℕ) {σ s : ℝ} (hσ : 0 < σ)
    (hs0 : 0 < s) (hs1 : s ≤ singleGaussianPeak n σ) :
    volume.real {x : EuclideanSpace ℝ (Fin n) |
        s ≤ multivariateGaussianPDFReal 0 ((σ ^ 2) • 1) x} =
      (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1) *
        (Real.log (singleGaussianPeak n σ / s)) ^ ((n : ℝ) / 2) := by
  rw [superlevel_multivariateGaussianPDFReal_zero_smul_one n hσ hs0 hs1]
  set L : ℝ := Real.log (singleGaussianPeak n σ / s)
  set R : ℝ := singleGaussianRadialInv n σ s
  have hL_nonneg : 0 ≤ L := Real.log_nonneg ((one_le_div hs0).mpr hs1)
  have hR_nonneg : 0 ≤ R := singleGaussianRadialInv_nonneg n σ s
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hball : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 0)) R = Set.univ := by
      ext x; simp [Metric.mem_closedBall, Subsingleton.elim x 0, hR_nonneg]
    have huniv : volume.real (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      have hg := InformationTheory.integral_mul_multivariateGaussianPDFReal
        (0 : EuclideanSpace ℝ (Fin 0))
        (Matrix.PosDef.one : (1 : Matrix (Fin 0) (Fin 0) ℝ).PosDef) 1
      have h1 : ∫ _ : EuclideanSpace ℝ (Fin 0), (1 : ℝ) = 1 := by
        simpa [multivariateGaussianPDFReal_def] using hg
      simpa [integral_const] using h1
    rw [hball, huniv]; simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hG_pos : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hvol : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) =
      ENNReal.ofReal R ^ n *
        ENNReal.ofReal (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) := by
    simpa [Fintype.card_fin] using
      EuclideanSpace.volume_closedBall (Fin n) (0 : EuclideanSpace ℝ (Fin n)) R
  rw [Measure.real, hvol, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR_nonneg, ENNReal.toReal_ofReal (by positivity)]
  have hR_sqrt : R * Real.sqrt Real.pi = Real.sqrt (2 * Real.pi * σ ^ 2 * L) := by
    calc R * Real.sqrt Real.pi
        = σ * Real.sqrt (2 * L) * Real.sqrt Real.pi := by
          dsimp only [R, L]; rw [singleGaussianRadialInv_eq n hσ s]
      _ = Real.sqrt (σ ^ 2) * Real.sqrt (2 * L) * Real.sqrt Real.pi := by rw [Real.sqrt_sq hσ.le]
      _ = Real.sqrt (σ ^ 2 * (2 * L)) * Real.sqrt Real.pi := by rw [← Real.sqrt_mul (sq_nonneg σ)]
      _ = Real.sqrt (σ ^ 2 * (2 * L) * Real.pi) := by rw [← Real.sqrt_mul (by positivity)]
      _ = Real.sqrt (2 * Real.pi * σ ^ 2 * L) := by congr 1; ring
  have hpow : R ^ n * Real.sqrt Real.pi ^ n =
      (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) * L ^ ((n : ℝ) / 2) := by
    rw [← mul_pow, hR_sqrt, Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), show (1 : ℝ) / 2 * (n : ℝ) = (n : ℝ) / 2 by ring,
      Real.mul_rpow (by positivity) hL_nonneg]
  rw [← mul_div_assoc, hpow, mul_div_right_comm]
/-- **Appendix F derivative identity**: for $n \ge 1$, $\sigma > 0$, and
$0 < s < f_{\mathrm{max}}$, the derivative of the superlevel volume
$t \mapsto \mathrm{Vol}(\{t \le \mathcal{N}_{0, \sigma^2 I_n}\})$ at $s$ equals
$-\frac{(2\pi \sigma^2)^{n/2}}{\Gamma(n/2)} V_0(s)$, proving Eq. (51) rigorously in arbitrary
dimension $n \ge 1$. -/
theorem hasDerivAt_volume_real_superlevel_isotropicGaussian {n : ℕ} (hn : 1 ≤ n) {σ s : ℝ}
    (hσ : 0 < σ) (hs0 : 0 < s) (hs1 : s < singleGaussianPeak n σ) :
    HasDerivAt
      (fun t : ℝ ↦ volume.real {x : EuclideanSpace ℝ (Fin n) |
        t ≤ multivariateGaussianPDFReal 0 ((σ ^ 2) • 1) x})
      (-((2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) *
        singleGaussianVolumeProfile n σ s)) s := by
  set fMax : ℝ := singleGaussianPeak n σ
  set C : ℝ := (2 * Real.pi * σ ^ 2) ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2 + 1)
  have hfMax_pos : 0 < fMax := singleGaussianPeak_pos n hσ
  have hev :
      (fun t : ℝ ↦ volume.real {x : EuclideanSpace ℝ (Fin n) |
          t ≤ multivariateGaussianPDFReal 0 ((σ ^ 2) • 1) x}) =ᶠ[𝓝 s]
        fun t : ℝ ↦ C * (Real.log (fMax / t)) ^ ((n : ℝ) / 2) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hs0, hs1⟩] with t ht
    exact volume_real_superlevel_isotropicGaussian n hσ ht.1 ht.2.le
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hlog_ev :
      (fun t : ℝ ↦ Real.log (fMax / t)) =ᶠ[𝓝 s] (fun _ : ℝ ↦ Real.log fMax) - Real.log := by
    filter_upwards [isOpen_Ioi.mem_nhds hs0] with t ht
    exact Real.log_div hfMax_pos.ne' ht.ne'
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (fMax / t)) (-s⁻¹) s := by
    refine HasDerivAt.congr_of_eventuallyEq ?_ hlog_ev
    simpa using (hasDerivAt_const s (Real.log fMax)).sub (Real.hasDerivAt_log hs0.ne')
  have hL_pos : 0 < Real.log (fMax / s) := Real.log_pos ((one_lt_div hs0).mpr hs1)
  have hrpow := hlog.rpow_const (p := (n : ℝ) / 2) (Or.inl hL_pos.ne')
  refine (hrpow.const_mul C).congr_deriv ?_
  have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith
  have hgamma : Real.Gamma ((n : ℝ) / 2 + 1) = ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) :=
    Real.Gamma_add_one hn_pos.ne'
  have hG_ne : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hn_pos).ne'
  rw [singleGaussianVolumeProfile_def]
  dsimp [C, fMax]
  rw [hgamma, one_div]
  field_simp [hn_pos.ne', hG_ne, hs0.ne']

/-! ### 3. Section 3 Table 1 Concrete Gaussian Mixture Witnesses (Cases 1a, 1b, 2a) -/
/-- Concrete simplex weights $\mathbf{p} = (0.2, 0.3, 0.5)^T$ for Table 1 Case 1a
($q = 3, n = 2$, Section 3, line 439). -/
noncomputable def table1Case1aWeights : StdSimplex ℝ≥0 (Fin 3) where
  weights := Finsupp.equivFunOnFinite.symm ![(1 / 5 : ℝ≥0), 3 / 10, 1 / 2]
  nonneg _ := by positivity
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    change (1 / 5 : ℝ≥0) + 3 / 10 + 1 / 2 = 1
    ext; push_cast; norm_num
/-- Concrete component means $\mathbf{w}_1 = (1, 0)^T$, $\mathbf{w}_2 = (-1, 0)^T$,
$\mathbf{w}_3 = (0, 1.5)^T$ for Table 1 Case 1a ($q = 3, n = 2$, Section 3, lines 433–437). -/
noncomputable def table1Case1aMeans : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![0, 3 / 2]]
/-- Concrete component covariances $K_i = I_2$ for Table 1 Case 1a ($q = 3, n = 2$,
Section 3, line 438). -/
def table1Case1aCov : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
/-- Positive definiteness of every component covariance in Table 1 Case 1a. -/
theorem posDef_table1Case1aCov (j : Fin 3) : (table1Case1aCov j).PosDef := Matrix.PosDef.one
/-- Strict positivity of `mixtureSupDensity` for Table 1 Case 1a. -/
theorem table1Case1aSupDensity_pos :
    0 < mixtureSupDensity table1Case1aWeights table1Case1aMeans table1Case1aCov :=
  mixtureSupDensity_pos table1Case1aWeights table1Case1aMeans posDef_table1Case1aCov
/-- **Intended-domain non-vacuity witness (Table 1 Case 1a, $q = 3, n = 2$)**:
instantiating Theorem 2 (`polyfitEntropyApprox_spec`) and Corollary 1 on the concrete 3-component
2D Gaussian mixture from Section 3 Table 1. -/
theorem table1Case1a_polyfitEntropyApprox_spec {r : ℝ} (hr : -3 < r) (C : ℕ) :
    let fMax := mixtureSupDensity table1Case1aWeights table1Case1aMeans table1Case1aCov
    let d := polyfitIntervalCoeff fMax r C
    0 < fMax ∧
      (∀ d' : Fin C → ℝ,
        (∀ d'' : Fin C → ℝ,
          polyfitError 0 fMax (fun s ↦ s ^ r) slogsFun d' ≤
            polyfitError 0 fMax (fun s ↦ s ^ r) slogsFun d'') ↔ d' = d) ∧
      polyfitGramMatrix 0 fMax (fun s ↦ s ^ r) C *ᵥ d =
        polyfitMomentVec 0 fMax (fun s ↦ s ^ r) slogsFun C ∧
      (slogsGramMatrix 0 fMax r C)⁻¹ *ᵥ slogsMomentVec 0 fMax r C = d ∧
      polyfitEntropyApprox table1Case1aWeights table1Case1aMeans table1Case1aCov fMax r C =
        ∫ x : EuclideanSpace ℝ (Fin 2),
          polyfitApprox d
            (multivariateGaussianMixturePDFReal
              table1Case1aWeights table1Case1aMeans table1Case1aCov x) :=
  ⟨table1Case1aSupDensity_pos,
    polyfitEntropyApprox_spec table1Case1aWeights table1Case1aMeans posDef_table1Case1aCov
      table1Case1aSupDensity_pos hr C⟩
/-- Concrete simplex weights $\mathbf{p} = (0.2, 0.3, 0.5)^T$ for Table 1 Case 1b
($q = 3, n = 2$, Section 3, lines 450–451). -/
noncomputable def table1Case1bWeights : StdSimplex ℝ≥0 (Fin 3) := table1Case1aWeights
/-- Concrete component means $\mathbf{w}_1 = (0, 0)^T$, $\mathbf{w}_2 = (-1.5, 1.5)^T$,
$\mathbf{w}_3 = (1.5, 1.5)^T$ for Table 1 Case 1b ($q = 3, n = 2$, Section 3, lines 443–446). -/
noncomputable def table1Case1bMeans : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![-3 / 2, 3 / 2], WithLp.toLp 2 ![3 / 2, 3 / 2]]
/-- Concrete non-diagonal, distinct component covariances $K_1 = \mathrm{diag}(1, 3)$,
$K_2 = \begin{pmatrix} 1 & 0.2 \\ 0.2 & 1 \end{pmatrix}$, and
$K_3 = \begin{pmatrix} 1 & -0.2 \\ -0.2 & 1 \end{pmatrix}$ for Table 1 Case 1b
($q = 3, n = 2$, Section 3, lines 447–449). -/
noncomputable def table1Case1bCov : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![!![1, 0; 0, 3], !![1, 1 / 5; 1 / 5, 1], !![1, -1 / 5; -1 / 5, 1]]
private lemma posDef_two_by_two {a b d : ℝ} (ha : 0 < a) (hdet : b ^ 2 < a * d) :
    (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨?_, fun x hx ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
    have hq : star x ⬝ᵥ (!![a, b; b, d] : Matrix (Fin 2) (Fin 2) ℝ).mulVec x =
        a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [hq]
    have hident : a * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2) =
        (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * x 1 ^ 2 := by ring
    rcases hne with hx0 | hx1
    · have hpos : 0 < (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * x 1 ^ 2 := by
        rcases eq_or_ne (x 1) 0 with h1 | h1
        · rw [h1]; have : 0 < (a * x 0) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx0)
          nlinarith
        · have : 0 < (a * d - b ^ 2) * x 1 ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero h1)
          nlinarith [sq_nonneg (a * x 0 + b * x 1)]
      nlinarith
    · have : 0 < (a * d - b ^ 2) * x 1 ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero hx1)
      nlinarith [sq_nonneg (a * x 0 + b * x 1)]
/-- Positive definiteness of every non-diagonal, distinct component covariance in Table 1
Case 1b. -/
theorem posDef_table1Case1bCov (j : Fin 3) : (table1Case1bCov j).PosDef := by
  fin_cases j <;> exact posDef_two_by_two (by norm_num) (by norm_num)
/-- Strict positivity of `mixtureSupDensity` for Table 1 Case 1b. -/
theorem table1Case1bSupDensity_pos :
    0 < mixtureSupDensity table1Case1bWeights table1Case1bMeans table1Case1bCov :=
  mixtureSupDensity_pos table1Case1bWeights table1Case1bMeans posDef_table1Case1bCov
/-- **Comprehensive intended-domain non-vacuity witness (Table 1 Case 1b, $q = 3, n = 2$,
non-diagonal distinct covariances)**: jointly instantiates exact maximum attainment, Theorem 1
lower bound and Eq. (14) infinite series representation, Theorem 2 full optimality/uniqueness and
integral identity at $r = -2, C = 3$, and the closed-form component-entropy upper bound on Table 1
Case 1b. -/
theorem table1Case1b_nonvacuity :
    let f := multivariateGaussianMixturePDFReal
      table1Case1bWeights table1Case1bMeans table1Case1bCov
    let fMax := mixtureSupDensity table1Case1bWeights table1Case1bMeans table1Case1bCov
    let d := polyfitIntervalCoeff fMax (-2) 3
    (0 < fMax ∧ ∃ x₀ : EuclideanSpace ℝ (Fin 2), f x₀ = fMax) ∧
      (taylorEntropyApprox table1Case1bWeights table1Case1bMeans table1Case1bCov 3 fMax ≤
          InformationTheory.shannonDiffEntropy f ∧
        InformationTheory.shannonDiffEntropy f =
          -Real.log fMax - fMax * ∑' k : ℕ, ∑ a ∈ Finset.range (k + 2),
            (taylorMomentTerm table1Case1bWeights table1Case1bMeans table1Case1bCov fMax (a + 1) /
              ((k : ℝ) + 1)) * (Nat.choose (k + 1) a : ℝ)) ∧
      (Set.range f ⊆ Set.Ioc 0 fMax ∧
        (∀ d' : Fin 3 → ℝ,
          (∀ d'' : Fin 3 → ℝ,
            polyfitError 0 fMax (fun s ↦ s ^ (-2 : ℝ)) slogsFun d' ≤
              polyfitError 0 fMax (fun s ↦ s ^ (-2 : ℝ)) slogsFun d'') ↔ d' = d) ∧
        polyfitGramMatrix 0 fMax (fun s ↦ s ^ (-2 : ℝ)) 3 *ᵥ d =
          polyfitMomentVec 0 fMax (fun s ↦ s ^ (-2 : ℝ)) slogsFun 3 ∧
        (slogsGramMatrix 0 fMax (-2) 3)⁻¹ *ᵥ slogsMomentVec 0 fMax (-2) 3 = d ∧
        polyfitEntropyApprox table1Case1bWeights table1Case1bMeans table1Case1bCov fMax (-2) 3 =
          ∫ x : EuclideanSpace ℝ (Fin 2), polyfitApprox d (f x)) ∧
      InformationTheory.shannonDiffEntropy f ≤
        (∑ j : Fin 3, -(table1Case1bWeights.weights j : ℝ) *
            Real.log (table1Case1bWeights.weights j : ℝ)) +
          ∑ j : Fin 3, (table1Case1bWeights.weights j : ℝ) *
            ((1 / 2 : ℝ) * Real.log (((2 * Real.pi * Real.exp 1) • table1Case1bCov j).det)) := by
  have hK := posDef_table1Case1bCov
  have hfMax_pos := table1Case1bSupDensity_pos
  have hle : ∀ x : EuclideanSpace ℝ (Fin 2),
      multivariateGaussianMixturePDFReal
          table1Case1bWeights table1Case1bMeans table1Case1bCov x ≤
        mixtureSupDensity table1Case1bWeights table1Case1bMeans table1Case1bCov :=
    multivariateGaussianMixturePDFReal_le_mixtureSupDensity
      table1Case1bWeights table1Case1bMeans hK
  have hspec := polyfitEntropyApprox_mixtureSupDensity_spec
    table1Case1bWeights table1Case1bMeans hK (r := -2) (by norm_num) 3
  exact ⟨⟨hfMax_pos, hspec.1⟩,
    ⟨taylorEntropyApprox_le_shannonDiffEntropy
        table1Case1bWeights table1Case1bMeans hK (by norm_num) hfMax_pos hle,
      shannonDiffEntropy_eq_neg_log_sub_tsum
        table1Case1bWeights table1Case1bMeans hK hfMax_pos hle⟩,
    hspec.2,
    shannonDiffEntropy_multivariateGaussianMixturePDFReal_le_closedForm
      table1Case1bWeights table1Case1bMeans hK⟩
/-- Concrete simplex weights $\mathbf{p} = (0.2, 0.3, 0.3, 0.2)^T$ for Table 1 Case 2a
($q = 4, n = 3$, Section 3, line 462). -/
noncomputable def table1Case2aWeights : StdSimplex ℝ≥0 (Fin 4) where
  weights := Finsupp.equivFunOnFinite.symm ![(1 / 5 : ℝ≥0), 3 / 10, 3 / 10, 1 / 5]
  nonneg _ := by positivity
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_four]
    change (1 / 5 : ℝ≥0) + 3 / 10 + 3 / 10 + 1 / 5 = 1
    ext; push_cast; norm_num
/-- Concrete component means $\mathbf{w}_1 = (0, 0, 0)^T$,
$\mathbf{w}_2 = (-1.5, 1.5, -1.5)^T$, $\mathbf{w}_3 = (1.5, 1.5, 1.5)^T$,
$\mathbf{w}_4 = (1, 1, 1)^T$ for Table 1 Case 2a ($q = 4, n = 3$, Section 3, lines 454–460). -/
noncomputable def table1Case2aMeans : Fin 4 → EuclideanSpace ℝ (Fin 3) :=
  ![WithLp.toLp 2 ![0, 0, 0],
    WithLp.toLp 2 ![-3 / 2, 3 / 2, -3 / 2],
    WithLp.toLp 2 ![3 / 2, 3 / 2, 3 / 2],
    WithLp.toLp 2 ![1, 1, 1]]
/-- Concrete component covariances $K_i = I_3$ for Table 1 Case 2a ($q = 4, n = 3$,
Section 3, line 461). -/
def table1Case2aCov : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
/-- Positive definiteness of every component covariance in Table 1 Case 2a. -/
theorem posDef_table1Case2aCov (j : Fin 4) : (table1Case2aCov j).PosDef := Matrix.PosDef.one
/-- Strict positivity of `mixtureSupDensity` for Table 1 Case 2a. -/
theorem table1Case2aSupDensity_pos :
    0 < mixtureSupDensity table1Case2aWeights table1Case2aMeans table1Case2aCov :=
  mixtureSupDensity_pos table1Case2aWeights table1Case2aMeans posDef_table1Case2aCov
/-- **Intended-domain non-vacuity witness (Table 1 Case 2a, $q = 4, n = 3$)**:
instantiating Theorem 2 (`polyfitEntropyApprox_spec`) and Corollary 1 on the concrete 4-component
3D Gaussian mixture from Section 3 Table 1. -/
theorem table1Case2a_polyfitEntropyApprox_spec {r : ℝ} (hr : -3 < r) (C : ℕ) :
    let fMax := mixtureSupDensity table1Case2aWeights table1Case2aMeans table1Case2aCov
    let d := polyfitIntervalCoeff fMax r C
    0 < fMax ∧
      (∀ d' : Fin C → ℝ,
        (∀ d'' : Fin C → ℝ,
          polyfitError 0 fMax (fun s ↦ s ^ r) slogsFun d' ≤
            polyfitError 0 fMax (fun s ↦ s ^ r) slogsFun d'') ↔ d' = d) ∧
      polyfitGramMatrix 0 fMax (fun s ↦ s ^ r) C *ᵥ d =
        polyfitMomentVec 0 fMax (fun s ↦ s ^ r) slogsFun C ∧
      (slogsGramMatrix 0 fMax r C)⁻¹ *ᵥ slogsMomentVec 0 fMax r C = d ∧
      polyfitEntropyApprox table1Case2aWeights table1Case2aMeans table1Case2aCov fMax r C =
        ∫ x : EuclideanSpace ℝ (Fin 3),
          polyfitApprox d
            (multivariateGaussianMixturePDFReal
              table1Case2aWeights table1Case2aMeans table1Case2aCov x) :=
  ⟨table1Case2aSupDensity_pos,
    polyfitEntropyApprox_spec table1Case2aWeights table1Case2aMeans posDef_table1Case2aCov
      table1Case2aSupDensity_pos hr C⟩

end Papers.arxiv_2503_14047

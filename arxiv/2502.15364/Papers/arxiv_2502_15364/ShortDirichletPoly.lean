module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoonbok Lee, Łukasz Pańkowski,
   "Universality of the zeta function in short intervals", arXiv:2502.15364 (v1),
   https://arxiv.org/abs/2502.15364, DOI: https://doi.org/10.1007/s11139-025-01144-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15364.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import PaperLib.Probability.ConfigurationModel.Analytic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Analysis.SpecialFunctions.Complex.Log.Bounds
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Formula
import TauCeti.NumberTheory.LSeries.DirichletEulerLog
import TauCeti.NumberTheory.SumPrimePow

/-!
# Short Dirichlet Polynomial Approximation for $\log \zeta(s)$

Formalization of Section 2 of Yoonbok Lee and Łukasz Pańkowski, *Universality of the zeta
function in short intervals* (`arXiv:2502.15364v1`, *The Ramanujan Journal*, 2025):

* `exists_norm_riemannZetaLog_le_of_zeroFree_rect` (**Lemma 2.1a**, `\label{lemma GS}`):
  $\|\mathcal{L}_\zeta(\sigma + i\xi)\| \ll \log |t| \log(e / (\sigma - \sigma_0))$ on a
  zero-free rectangle $\sigma_0 < \mathrm{Re}(z) \le 1$, $|\mathrm{Im}(z) - t| \le y + 2$.
* `exists_norm_riemannZetaLog_sub_vonMangoldt_sum_le` (**Lemma 2.1b**, `\label{lemma GS}`):
  truncated Perron approximation of $\mathcal{L}_\zeta(\sigma + it)$ by
  $\sum_{1 \le n \le y} \Lambda(n) n^{-\sigma - it} (\log n)^{-1}$ with error
  $O((\log |t|) (\sigma_1 - \sigma_0)^{-2} y^{\sigma_1 - \sigma})$.
* `exists_norm_sum_prime_eulerLog_sub_vonMangoldt_le`,
  `exists_norm_sum_prime_eulerLog_sub_vonMangoldt_le_of_le` (`\eqref{eqn:prime sum difference}`):
  prime-power tail comparison with $-\sum_{p \le Y} \log(1 - p^{-s})$.
* `exists_riemannZetaLog_shortDirichletPoly_of_rh` and
  `exists_riemannZetaLog_shortDirichletPoly`
  (**Lemma 2.2**, `\label{lem:shortDirichletpoly}`, standard Lean axioms):
  conditional short Dirichlet polynomial approximation under explicit `RiemannHypothesis` for
  $Y = (\log T)^A$ with error $O((\log T)^{1 + A(1/2 - \sigma_1)} (\log \log T)^2)$.

## Formalization notes

None.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology ArithmeticFunction.vonMangoldt

namespace Papers.arxiv_2502_15364

/-! ### 0. Elementary Logarithmic and Coordinate Utilities -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 :=
  (Real.le_log_iff_exp_le zero_lt_two).mpr (by
    have h : Real.exp 1 = Real.exp (1 / 2) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2), Real.exp_one_lt_d9])

private lemma inv_log_le_two {y : ℝ} (hy : 2 ≤ y) : (Real.log y)⁻¹ ≤ 2 := by
  rw [inv_le_comm₀ (Real.log_pos (by linarith)) (by norm_num)]
  exact ((by norm_num : (2 : ℝ)⁻¹ ≤ 1 / 2).trans half_le_log_two).trans
    (Real.log_le_log zero_lt_two hy)

private lemma one_le_log_of_three_le {x : ℝ} (hx : 3 ≤ x) : 1 ≤ Real.log x :=
  (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])

private lemma log_four_le_two : Real.log 4 ≤ 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith [Real.log_le_sub_one_of_pos zero_lt_two]

private lemma rpow_one_sub_div_self {y σ : ℝ} (hy : 0 < y) : y ^ (1 - σ) / y = y ^ (-σ) := by
  rw [sub_eq_add_neg, Real.rpow_add hy, Real.rpow_one, mul_comm y, mul_div_cancel_right₀ _ hy.ne']

private lemma ofReal_add_mul_I_re (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).re = a := by simp
private lemma ofReal_add_mul_I_im (a b : ℝ) : ((a : ℂ) + (b : ℂ) * I).im = b := by simp

private lemma summable_add_rpow_neg {p : ℝ} (hp : 1 < p) (m : ℕ) :
    Summable (fun k : ℕ ↦ ((k + m : ℕ) : ℝ) ^ (-p)) :=
  ((summable_nat_add_iff m).mpr (Real.summable_nat_rpow_inv.mpr hp)).congr fun _ ↦
    (Real.rpow_neg (Nat.cast_nonneg _) _).symm

private lemma tsum_add_two_rpow_neg_le {p : ℝ} (hp : 1 < p) :
    (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-p)) ≤ (p - 1)⁻¹ := by
  refine (summable_add_rpow_neg hp 2).tsum_le_of_sum_le fun M ↦ ?_
  calc ∑ k ∈ M, ((k + 2 : ℕ) : ℝ) ^ (-p)
      = ∑ j ∈ M.image (fun k : ℕ ↦ k + 2), (j : ℝ) ^ (-p) :=
        (Finset.sum_image (f := fun j : ℕ ↦ (j : ℝ) ^ (-p))
          (fun _ _ _ _ h ↦ Nat.add_right_cancel h)).symm
    _ ≤ ∑ k ∈ Finset.Icc 2 (M.sup id + 2), (k : ℝ) ^ (-p) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun _ hj ↦ by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
          exact Finset.mem_Icc.mpr ⟨by omega,
            Nat.add_le_add_right (Finset.le_sup (f := id) hk) 2⟩) (fun _ _ _ ↦ by positivity)
    _ ≤ (p - 1)⁻¹ := by
        simpa [div_eq_mul_inv] using
          ProbabilityTheory.ConfigurationModel.sum_Icc_rpow_neg_le_of_one_lt
            hp (by omega : 2 ≤ 2) (M.sup id + 2)

/-! ### 1. Zero-Free Rectangle Bound for `riemannZetaLog` (Lemma 2.1a) -/

/-- On `1 < Re(s)`, `‖Complex.logRiemannZeta s‖ ≤ (s.re - 1)⁻¹`. -/
private lemma norm_logRiemannZeta_le_inv_re_sub_one {s : ℂ} (hs : 1 < s.re) :
    ‖Complex.logRiemannZeta s‖ ≤ (s.re - 1)⁻¹ := by
  let χ : DirichletCharacter ℂ 1 := 1
  rw [Complex.logRiemannZeta_eq_LSeries_eulerLogCoeff]
  have hsum := χ.LSeriesSummable_eulerLogCoeff hs
  have hshift_norm := (summable_nat_add_iff 2).mpr hsum.norm
  have hser : Summable (fun k : ℕ ↦ ((k + 2 : ℕ) : ℝ) ^ (-s.re)) :=
    ((summable_nat_add_iff 2).mpr (Real.summable_nat_rpow_inv.mpr hs)).congr fun k ↦
      (Real.rpow_neg (Nat.cast_nonneg _) _).symm
  rw [LSeries, hsum.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hsum).tsum_eq_zero_add]
  simp only [LSeries.term_zero, zero_add, LSeries.term_of_ne_zero (show (1 : ℕ) ≠ 0 by omega),
    χ.eulerLogCoeff_one, zero_div]
  refine (norm_tsum_le_tsum_norm hshift_norm).trans
    ((hshift_norm.tsum_le_tsum (fun k ↦ ?_) hser).trans (hser.tsum_le_of_sum_le fun M ↦ ?_))
  · rw [LSeries.norm_term_eq, ite_eq_right (by omega), Real.rpow_neg (Nat.cast_nonneg _)]
    exact div_le_of_le_mul₀ (by positivity) (by positivity)
      ((χ.norm_eulerLogCoeff_le_one (k + 2)).trans_eq (inv_mul_cancel₀ (by positivity)).symm)
  · calc ∑ k ∈ M, ((k + 2 : ℕ) : ℝ) ^ (-s.re)
        = ∑ j ∈ M.image (fun k : ℕ ↦ k + 2), (j : ℝ) ^ (-s.re) :=
          (Finset.sum_image (f := fun j : ℕ ↦ (j : ℝ) ^ (-s.re))
            (fun _ _ _ _ h ↦ Nat.add_right_cancel h)).symm
      _ ≤ ∑ k ∈ Finset.Icc 2 (M.sup id + 2), (k : ℝ) ^ (-s.re) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun _ hj ↦ by
            obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
            exact Finset.mem_Icc.mpr ⟨by omega,
              Nat.add_le_add_right (Finset.le_sup (f := id) hk) 2⟩) (fun _ _ _ ↦ by positivity)
      _ ≤ (s.re - 1)⁻¹ := by
          simpa [div_eq_mul_inv] using
            ProbabilityTheory.ConfigurationModel.sum_Icc_rpow_neg_le_of_one_lt
              hs (by omega : 2 ≤ 2) (M.sup id + 2)

/-- On `Re(s) ≥ 2`, `‖Complex.logRiemannZeta s‖ ≤ 1`. -/
private lemma norm_logRiemannZeta_le_one_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    ‖Complex.logRiemannZeta s‖ ≤ 1 :=
  (norm_logRiemannZeta_le_inv_re_sub_one (by linarith)).trans (inv_le_one_of_one_le₀ (by linarith))

/-- Pointwise bound for `‖(ζ'/ζ)(u + iξ)‖` on `σ₀ < u ≤ 2` inside a zero-free rectangle. -/
private lemma exists_norm_logDeriv_riemannZeta_le_of_zeroFree_rect :
    ∃ C : ℝ, 0 < C ∧ ∀ {y t σ₀ u ξ : ℝ}, 2 ≤ y → y + 3 ≤ |t| → 1 / 2 ≤ σ₀ → σ₀ < 1 →
      (∀ z : ℂ, σ₀ < z.re → z.re ≤ 1 → |z.im - t| ≤ y + 2 → riemannZeta z ≠ 0) →
      σ₀ < u → u ≤ 2 → |ξ - t| ≤ y →
      ‖logDeriv riemannZeta ((u : ℂ) + (ξ : ℂ) * I)‖ ≤ C * Real.log |t| / (u - σ₀) := by
  obtain ⟨C₁, hC₁, hpf⟩ := RiemannZeta.exists_norm_logDeriv_riemannZeta_sub_sum_le
  obtain ⟨C₂, hC₂, hcnt⟩ := RiemannZeta.exists_sum_zetaZeroOrder_closedBall_le
  refine ⟨3 * C₁ + 2 * C₂ + 2, by positivity, ?_⟩
  intro y t σ₀ u ξ hy ht hσ₀_lo hσ₀_hi hzf hu_lo hu_hi hξ
  set s : ℂ := (u : ℂ) + (ξ : ℂ) * I; set c : ℂ := (2 : ℂ) + (ξ : ℂ) * I
  have := one_le_log_of_three_le (by linarith : 3 ≤ |t|); have hu_pos := sub_pos.mpr hu_lo
  have hξ_lo : 3 ≤ |ξ| := by have := abs_sub_abs_le_abs_sub t ξ; rw [abs_sub_comm] at this; linarith
  have hlogξ : Real.log (|ξ| + 2) ≤ 2 * Real.log |t| := by
    have h1 : |ξ| ≤ |t| + |ξ - t| := by simpa using abs_add_le t (ξ - t)
    exact (Real.log_le_log (by positivity) (by nlinarith : |ξ| + 2 ≤ |t| ^ 2)).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have hs_ball : s ∈ closedBall c 3 := by
    rw [mem_closedBall, dist_eq_norm, show s - c = ((u - 2 : ℝ) : ℂ) by simp [s, c],
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; linarith
  have hs1 : s ≠ 1 := fun h ↦ by
    have hξ0 : ξ = 0 := by simpa [s] using congrArg Complex.im h
    subst hξ0; norm_num at hξ_lo
  have hζs : riemannZeta s ≠ 0 := by
    rcases le_or_gt u 1 with hle | hgt
    · exact hzf s (by simp [s, hu_lo]) (by simp [s, hle]) (by simp [s]; linarith)
    · exact riemannZeta_ne_zero_of_one_le_re (by simp [s]; linarith)
  have hpole : ‖(s - 1)⁻¹‖ ≤ 1 := by
    rw [norm_inv, inv_le_one_iff₀]; right
    linarith [(by simp [s] : |ξ| = |(s - 1).im|).trans_le (Complex.abs_im_le_norm (s - 1))]
  have hsum_zeros : ‖∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4,
      (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)‖ ≤ (2 * C₂ * Real.log |t|) / (u - σ₀) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
        (g := fun ρ ↦ (RiemannZeta.zetaZeroOrder ρ : ℝ) / (u - σ₀)) fun ρ hρ ↦ ?_).trans ?_)
    · rw [RiemannZeta.mem_zetaZerosInClosedBall] at hρ
      have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, riemannZeta₁_one] at hρ; exact one_ne_zero hρ.2
      have hζρ := (RiemannZeta.riemannZeta₁_eq_zero_iff hρ1).mp hρ.2
      have hρ_lt1 : ρ.re < 1 := by
        by_contra hge; push Not at hge; exact riemannZeta_ne_zero_of_one_le_re hge hζρ
      have hdist : u - σ₀ ≤ ‖s - ρ‖ := by
        by_cases him_box : |ρ.im - t| ≤ y + 2
        · have hρ_le : ρ.re ≤ σ₀ := by
            by_contra hgt; push Not at hgt; exact hzf ρ hgt hρ_lt1.le him_box hζρ
          have hre_le : u - ρ.re ≤ |(s - ρ).re| := by
            rw [show (s - ρ).re = u - ρ.re by simp [s]]; exact le_abs_self _
          exact (by linarith : u - σ₀ ≤ u - ρ.re).trans (hre_le.trans (Complex.abs_re_le_norm _))
        · push Not at him_box; have htri : |ρ.im - t| ≤ |ρ.im - ξ| + |ξ - t| := by
            simpa using abs_add_le (ρ.im - ξ) (ξ - t)
          rw [abs_sub_comm ρ.im ξ] at htri
          have him_le : 2 ≤ |(s - ρ).im| := by
            rw [show (s - ρ).im = ξ - ρ.im by simp [s]]; linarith
          exact (by linarith : u - σ₀ ≤ 2).trans (him_le.trans (Complex.abs_im_le_norm _))
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hu_pos hdist
    · rw [← Finset.sum_div, ← Nat.cast_sum]; gcongr; exact (hcnt ξ).trans (by nlinarith)
  set Z₀ : ℂ := ∑ ρ ∈ RiemannZeta.zetaZerosInClosedBall c 4,
    (RiemannZeta.zetaZeroOrder ρ : ℂ) / (s - ρ)
  set A₀ : ℂ := logDeriv riemannZeta s + (s - 1)⁻¹ - Z₀
  have htri : ‖logDeriv riemannZeta s‖ ≤ ‖A₀‖ + ‖(s - 1)⁻¹‖ + ‖Z₀‖ := by
    rw [show logDeriv riemannZeta s = A₀ - (s - 1)⁻¹ + Z₀ by dsimp [A₀]; ring]
    linarith [norm_add_le (A₀ - (s - 1)⁻¹) Z₀, norm_sub_le A₀ (s - 1)⁻¹]
  have h1 : C₁ * Real.log (|ξ| + 2) ≤ 2 * C₁ * Real.log |t| := by nlinarith
  have hC1_log : 0 ≤ C₁ * Real.log |t| := by positivity
  have hA₀ : ‖A₀‖ ≤ (3 * C₁ * Real.log |t|) / (u - σ₀) :=
    ((hpf ξ s hs_ball hs1 hζs).trans h1).trans (by rw [le_div_iff₀ hu_pos]; nlinarith)
  have hpole' : ‖(s - 1)⁻¹‖ ≤ (2 * Real.log |t|) / (u - σ₀) :=
    hpole.trans (by rw [le_div_iff₀ hu_pos]; nlinarith)
  rw [show (3 * C₁ + 2 * C₂ + 2) * Real.log |t| / (u - σ₀) =
    (3 * C₁ * Real.log |t|) / (u - σ₀) + (2 * Real.log |t|) / (u - σ₀) +
      (2 * C₂ * Real.log |t|) / (u - σ₀) by ring]; linarith

/-- Zero-free rectangle upper bound on `riemannZetaLog`: if $\zeta(z) \ne 0$ on the rectangle
$\{\sigma_0 < \mathrm{Re}(z) \le 1,\ |\mathrm{Im}(z) - t| \le y + 2\}$ where $y \ge 2$,
$|t| \ge y + 3$, and $\frac{1}{2} \le \sigma_0 < 1$, then
$\|\mathcal{L}_\zeta(\sigma + i\xi)\| \le C \log |t| \log(e / (\sigma - \sigma_0))$ for all
$\sigma_0 < \sigma \le 2$ and $|\xi - t| \le y$. -/
theorem exists_norm_riemannZetaLog_le_of_zeroFree_rect : ∃ C : ℝ, 0 < C ∧ ∀ {y t σ₀ σ ξ : ℝ},
      2 ≤ y → y + 3 ≤ |t| → 1 / 2 ≤ σ₀ → σ₀ < 1 →
      (∀ z : ℂ, σ₀ < z.re → z.re ≤ 1 → |z.im - t| ≤ y + 2 → riemannZeta z ≠ 0) →
      σ₀ < σ → σ ≤ 2 → |ξ - t| ≤ y →
      ‖riemannZetaLog ((σ : ℂ) + (ξ : ℂ) * I)‖ ≤
        C * Real.log |t| * Real.log (Real.exp 1 / (σ - σ₀)) := by
  obtain ⟨C₀, hC₀, hld⟩ := exists_norm_logDeriv_riemannZeta_le_of_zeroFree_rect
  refine ⟨C₀ + 4, by positivity, ?_⟩
  intro y t σ₀ σ ξ hy ht hσ₀_lo hσ₀_hi hzf hσ_lo hσ_hi hξ
  rw [riemannZetaLog_def, ofReal_add_mul_I_re, ofReal_add_mul_I_im]
  have := norm_logRiemannZeta_le_one_of_two_le_re (s := (2 : ℂ) + (ξ : ℂ) * I) (by simp)
  have hinv_cont : ContinuousOn (fun u : ℝ ↦ (u - σ₀)⁻¹) (uIcc σ 2) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun u hu h0 ↦ by
      rw [uIcc_of_le hσ_hi] at hu; simp only [Pi.sub_apply, id_eq] at h0; linarith [hu.1]
  have hint_c : IntervalIntegrable
      (fun u : ℝ ↦ logDeriv riemannZeta ((u : ℂ) + (ξ : ℂ) * I)) volume σ 2 := by
    refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_; rw [uIcc_of_le hσ_hi] at hu
    have hw1 : (u : ℂ) + (ξ : ℂ) * I ≠ 1 := fun h ↦ by
      have hξ0 : ξ = 0 := by simpa using congrArg Complex.im h
      subst hξ0; simp at hξ; linarith
    have hζw : riemannZeta ((u : ℂ) + (ξ : ℂ) * I) ≠ 0 := by
      rcases le_or_gt u 1 with hle | hgt
      · exact hzf _ (by simp; linarith [hu.1]) (by simpa using hle) (by simp; linarith)
      · exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
    have han : AnalyticAt ℂ riemannZeta ((u : ℂ) + (ξ : ℂ) * I) := DifferentiableOn.analyticAt
      (fun v (hv : v ∈ ({1} : Set ℂ)ᶜ) ↦ (differentiableAt_riemannZeta hv).differentiableWithinAt)
      (isOpen_compl_singleton.mem_nhds hw1)
    rw [funext (logDeriv_apply riemannZeta)]
    have hline : Continuous fun x : ℝ ↦ (x : ℂ) + (ξ : ℂ) * I := by fun_prop
    exact ((han.deriv.continuousAt.div han.continuousAt hζw).comp
      (f := fun x : ℝ ↦ (x : ℂ) + (ξ : ℂ) * I) (hline.continuousAt (x := u))).continuousWithinAt
  have heval : (∫ u in σ..2, (u - σ₀)⁻¹) = Real.log (2 - σ₀) - Real.log (σ - σ₀) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ ↦ Real.log (x - σ₀))
      (fun u hu ↦ by rw [uIcc_of_le hσ_hi] at hu; simpa using
        ((hasDerivAt_id u).sub_const σ₀).log (by linarith [hu.1] : u - σ₀ ≠ 0))
      hinv_cont.intervalIntegrable
  have hlog_ratio : Real.log (2 - σ₀) - Real.log (σ - σ₀) ≤ Real.log (Real.exp 1 / (σ - σ₀)) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    exact Real.log_le_log (div_pos (by linarith) (by linarith))
      (div_le_div_of_nonneg_right (by linarith [Real.exp_one_gt_d9]) (by linarith))
  have := one_le_log_of_three_le (by linarith : 3 ≤ |t|)
  have hint_bd : ‖∫ u in σ..2, logDeriv riemannZeta ((u : ℂ) + (ξ : ℂ) * I)‖ ≤
      C₀ * Real.log |t| * Real.log (Real.exp 1 / (σ - σ₀)) := by
    have : 0 ≤ C₀ * Real.log |t| := by positivity
    exact (((intervalIntegral.norm_integral_le_integral_norm hσ_hi).trans
      (intervalIntegral.integral_mono_on hσ_hi hint_c.norm
        (hinv_cont.const_mul _).intervalIntegrable fun u hu ↦ by
          simpa only [div_eq_mul_inv] using
            hld hy ht hσ₀_lo hσ₀_hi hzf (by linarith [hu.1]) hu.2 hξ)).trans_eq
      (by rw [intervalIntegral.integral_const_mul, heval])).trans (by gcongr)
  have hexp14 : Real.exp (1 / 4) ≤ 3 / 2 := by
    have h1 : Real.exp 1 = Real.exp (1 / 4) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have h2 : (Real.exp (1 / 4) ^ 2) ^ 2 = Real.exp (1 / 4) ^ 4 := by ring
    have h0 := sq_nonneg (Real.exp (1 / 4) ^ 2); have hpos := Real.exp_pos (1 / 4)
    by_contra hgt; push Not at hgt
    have hx2 : (3 / 2 : ℝ) ^ 2 ≤ Real.exp (1 / 4) ^ 2 := by nlinarith
    have hx4 : (3 / 2 : ℝ) ^ 4 ≤ Real.exp (1 / 4) ^ 4 := by nlinarith
    linarith [Real.exp_one_lt_d9]
  have hlog_ge : 1 / 4 ≤ Real.log (Real.exp 1 / (σ - σ₀)) :=
    ((Real.le_log_iff_exp_le (Real.exp_pos (1 / 4))).mpr (le_refl _)).trans
      (Real.log_le_log (Real.exp_pos (1 / 4))
        (by rw [le_div_iff₀ (by linarith)]; nlinarith [Real.exp_one_gt_d9]))
  have : 1 ≤ 4 * Real.log |t| * Real.log (Real.exp 1 / (σ - σ₀)) := by nlinarith
  have := norm_sub_le (Complex.logRiemannZeta ((2 : ℂ) + (ξ : ℂ) * I))
    (∫ u in σ..2, logDeriv riemannZeta ((u : ℂ) + (ξ : ℂ) * I))
  nlinarith

/-! ### 2. Truncated Perron Contour Shift for `riemannZetaLog` (Lemma 2.1b) -/

/-- Bound `x ^ c ≤ 2 * exp 1 * y ^ (1 - σ)` for `x = ⌊y⌋₊ + 1/2` and `c = 1 - σ + (log y)⁻¹`. -/
private lemma rpow_c_le_two_mul_exp_one {y σ : ℝ} (hy : 2 ≤ y) (hσ_nn : 0 ≤ σ) (hσ_hi : σ ≤ 1) :
    ((⌊y⌋₊ : ℝ) + 1 / 2) ^ (1 - σ + (Real.log y)⁻¹) ≤ 2 * Real.exp 1 * y ^ (1 - σ) := by
  have hlogy_pos := Real.log_pos (by linarith : 1 < y); have := inv_log_le_two hy
  have hx_le : (⌊y⌋₊ : ℝ) + 1 / 2 ≤ (5 / 4 : ℝ) * y := by
    linarith [Nat.floor_le (by linarith : 0 ≤ y)]
  have h54 : (5 / 4 : ℝ) ^ (3 : ℝ) ≤ 2 := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
  have hylog : y ^ (Real.log y)⁻¹ = Real.exp 1 := by
    rw [Real.rpow_def_of_pos (by linarith), mul_inv_cancel₀ hlogy_pos.ne']
  have : 0 ≤ y ^ (1 - σ) * Real.exp 1 := by positivity
  refine (Real.rpow_le_rpow (by positivity) hx_le (by positivity)).trans ?_
  rw [show 1 - σ + (Real.log y)⁻¹ = (1 - σ) + (Real.log y)⁻¹ by ring,
    Real.mul_rpow (by norm_num) (by linarith), Real.rpow_add (x := y) (by linarith), hylog]
  exact (mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans h54)
    (by positivity)).trans_eq (by ring)

/-- Elementary logarithmic lower bound `|log(x / u)| ≥ |x - u| / max x u` for `x, u > 0`. -/
private lemma abs_log_div_ge {x u : ℝ} (hx : 0 < x) (hu : 0 < u) :
    |x - u| / max x u ≤ |Real.log (x / u)| := by
  have h1 : ∀ a b : ℝ, 0 < a → a ≤ b → (b - a) / b ≤ Real.log (b / a) := fun a b ha hab ↦ by
    have hlog := Real.one_sub_inv_le_log_of_pos (x := b / a) (div_pos (ha.trans_le hab) ha)
    rw [inv_div] at hlog; have : 1 - a / b = (b - a) / b := by field_simp [(ha.trans_le hab).ne']
    linarith
  rcases le_total x u with hxu | hux
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxu), max_eq_right hxu,
      ← abs_neg (Real.log (x / u)), ← Real.log_inv, inv_div,
      abs_of_nonneg (Real.log_nonneg ((one_le_div hx).mpr hxu))]; exact h1 x u hx hxu
  · rw [abs_of_nonneg (sub_nonneg.mpr hux), max_eq_left hux,
      abs_of_nonneg (Real.log_nonneg ((one_le_div hu).mpr hux))]; exact h1 u x hu hux

/-- Analyticity of `riemannZetaLog` on `{z | σ₀ < z.re ∧ t - (y + 2) < z.im < t + (y + 2)}`. -/
private lemma differentiableOn_riemannZetaLog_rect {y t σ₀ : ℝ}
    (hy : 2 ≤ y) (ht : y + 3 ≤ |t|) (hσ₀_lo : 1 / 2 ≤ σ₀) (hσ₀_hi : σ₀ < 1)
    (hzf : ∀ z : ℂ, σ₀ < z.re → z.re ≤ 1 → |z.im - t| ≤ y + 2 → riemannZeta z ≠ 0) :
    DifferentiableOn ℂ riemannZetaLog
      {z : ℂ | σ₀ < z.re ∧ t - (y + 2) < z.im ∧ z.im < t + (y + 2)} := by
  refine differentiableOn_riemannZetaLog_of_zeroFree (by linarith) (by linarith) ?_
    (fun z h1 h2 h3 h4 ↦ hzf z h1 h2 (abs_le.mpr ⟨by linarith, by linarith⟩))
  intro h; change σ₀ < (1 : ℂ).re ∧ t - (y + 2) < (1 : ℂ).im ∧ (1 : ℂ).im < t + (y + 2) at h
  simp only [one_im] at h
  have : |t| < y + 2 := abs_lt.mpr ⟨by linarith [h.2.1], by linarith [h.2.2]⟩; linarith

/-- Strip bound `‖riemannZetaLog (u + i(t + v))‖ ≤ 3 * (Ca + 1) * log |t| / (σ₁ - σ₀)`. -/
private lemma norm_riemannZetaLog_strip_le {y t σ₀ σ₁ u v : ℝ}
    (hy : 2 ≤ y) (ht : y + 3 ≤ |t|) (hσ₀_lo : 1 / 2 ≤ σ₀) (hσ₀_hi : σ₀ < 1)
    (hzf : ∀ z : ℂ, σ₀ < z.re → z.re ≤ 1 → |z.im - t| ≤ y + 2 → riemannZeta z ≠ 0)
    (hσ₁_gt : σ₀ < σ₁) (hu_lo : σ₁ ≤ u) (hu_hi : u ≤ 3) (hv : |v| ≤ y) :
    let Ca := exists_norm_riemannZetaLog_le_of_zeroFree_rect.choose
    ‖riemannZetaLog ((u : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ≤
      3 * (Ca + 1) * Real.log |t| / (σ₁ - σ₀) := by
  obtain ⟨hCa, hL21a⟩ := exists_norm_riemannZetaLog_le_of_zeroFree_rect.choose_spec
  set Ca := exists_norm_riemannZetaLog_le_of_zeroFree_rect.choose
  have hσ₁_pos := sub_pos.mpr hσ₁_gt; have := one_le_log_of_three_le (by linarith : 3 ≤ |t|)
  rcases le_or_gt u 2 with hle2 | hgt2
  · have hlog_mono : Real.log (Real.exp 1 / (u - σ₀)) ≤ Real.log (Real.exp 1 / (σ₁ - σ₀)) :=
      Real.log_le_log (div_pos (Real.exp_pos 1) (by linarith))
        (div_le_div_of_nonneg_left (Real.exp_pos 1).le hσ₁_pos (by linarith))
    have : Ca * Real.exp 1 ≤ 3 * (Ca + 1) := by nlinarith [Real.exp_one_lt_d9]
    exact ((hL21a hy ht hσ₀_lo hσ₀_hi hzf (lt_of_lt_of_le hσ₁_gt hu_lo) hle2
      (by rw [add_sub_cancel_left]; exact hv)).trans
      (mul_le_mul_of_nonneg_left (hlog_mono.trans (Real.log_le_self (by positivity)))
        (by positivity))).trans (((by ring : Ca * Real.log |t| * (Real.exp 1 / (σ₁ - σ₀)) =
          (Ca * Real.exp 1) * Real.log |t| / (σ₁ - σ₀)).le).trans (by gcongr))
  · rw [riemannZetaLog_eq_logRiemannZeta (by simp; linarith)]
    exact (norm_logRiemannZeta_le_one_of_two_le_re (by simp; linarith)).trans
      (by rw [le_div_iff₀ hσ₁_pos]; nlinarith)

/-- Tail series bound in Perron's formula for `Λ(n) / (n^s log n)`. -/
private lemma perron_tail_series_bound {y σ t : ℝ} (hy : 2 ≤ y) (hσ_nn : 0 ≤ σ) (hσ_hi : σ ≤ 1) :
    let x : ℝ := (⌊y⌋₊ : ℝ) + 1 / 2; let c : ℝ := 1 - σ + (Real.log y)⁻¹
    let f : ℕ → ℂ := fun n ↦ if n = 0 then 0 else ((ArithmeticFunction.vonMangoldt n : ℂ) /
        ((n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * (Real.log (n : ℝ) : ℂ)))
    LSeriesSummable f (c : ℂ) ∧
      (∑' n : ℕ, ‖f n‖ * ((x / n) ^ c / (Real.pi * y * |Real.log (x / n)|))) ≤
        400 * y ^ (-σ) * Real.log y := by
  intro x c f
  have hlogy_pos := Real.log_pos (by linarith : 1 < y)
  have := half_le_log_two.trans (Real.log_le_log zero_lt_two hy)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hσc : σ + c = 1 + (Real.log y)⁻¹ := by dsimp [c]; ring
  have h1pos : 1 < 1 + (Real.log y)⁻¹ := by linarith [inv_pos.mpr hlogy_pos]
  have hy_fl := Nat.floor_le (by linarith : 0 ≤ y)
  have hyfl2 : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  have hx_pos : 0 < x := by dsimp [x]; linarith
  have hfn_le : ∀ n : ℕ, ‖f n‖ ≤ if n < 2 then 0 else (n : ℝ) ^ (-σ) := fun n ↦ by
    dsimp [f]; split_ifs with hn0 hn2 hn2'
    · simp
    · omega
    · obtain rfl : n = 1 := by omega
      simp
    · push Not at hn2'; have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlogn_pos := Real.log_pos (by exact_mod_cast (show 1 < n by omega) : (1 : ℝ) < n)
      rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, Real.norm_of_nonneg hlogn_pos.le,
        ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, ofReal_add_mul_I_re,
        Real.rpow_neg hn_pos.le]
      have hvm := (div_le_one hlogn_pos).mpr (ArithmeticFunction.vonMangoldt_le_log (n := n))
      rw [div_eq_mul_inv, mul_inv, mul_comm ((n : ℝ) ^ σ)⁻¹, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right (by simpa [div_eq_mul_inv] using hvm)
        (inv_nonneg.mpr (Real.rpow_nonneg hn_pos.le σ))).trans_eq (one_mul _)
  have hLsum : LSeriesSummable f (c : ℂ) := by
    rw [LSeriesSummable, ← summable_norm_iff, ← summable_nat_add_iff 2]
    refine (summable_add_rpow_neg h1pos 2).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    rw [LSeries.norm_term_eq, ite_eq_right (by omega), ofReal_re]
    have h1 := hfn_le (k + 2); rw [ite_eq_right (by omega)] at h1
    refine (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq ?_
    rw [← hσc, Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv, ← mul_inv,
      ← Real.rpow_add (by positivity), ← Real.rpow_neg (Nat.cast_nonneg _)]
  refine ⟨hLsum, ?_⟩
  let N : ℕ := 2 * ⌊y⌋₊ + 1; have hN : N = 2 * ⌊y⌋₊ + 1 := rfl
  let g : ℕ → ℝ := fun n ↦ ‖f n‖ * ((x / n) ^ c / (Real.pi * y * |Real.log (x / n)|))
  have hy1 := rpow_one_sub_div_self (σ := σ) (by linarith : 0 < y)
  have hxc_le := rpow_c_le_two_mul_exp_one hy hσ_nn hσ_hi
  have hupow : ∀ u : ℝ, 0 < u → u ^ (-σ) * (x ^ c / u ^ c) = x ^ c * u ^ (-(σ + c)) := fun u hu ↦ by
    rw [Real.rpow_neg hu.le, Real.rpow_neg hu.le, div_eq_mul_inv, ← mul_assoc,
      mul_comm _ (x ^ c), mul_assoc, ← mul_inv, ← Real.rpow_add hu]
  have hc1_le : 2 * Real.exp 1 / (Real.pi * Real.log 2) ≤ 6 := by
    rw [div_le_iff₀ (mul_pos Real.pi_pos (Real.log_pos one_lt_two))]
    nlinarith [Real.exp_one_lt_d9, Real.two_le_pi, half_le_log_two]
  have hfar : ∀ n : ℕ, 2 ≤ n → Real.log 2 ≤ |Real.log (x / (n : ℝ))| →
      g n ≤ 6 * y ^ (-σ) * (n : ℝ) ^ (-(1 + (Real.log y)⁻¹)) := fun n hn2 hlog_ge ↦ by
    dsimp [g]; have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hfn := hfn_le n; rw [ite_eq_right (by omega)] at hfn
    have hnum_le : x ^ c / (Real.pi * y * |Real.log (x / (n : ℝ))|) ≤
        (2 * Real.exp 1 * y ^ (1 - σ)) / (Real.pi * y * Real.log 2) :=
      div_le_div₀ (by positivity) hxc_le (by positivity)
        (mul_le_mul_of_nonneg_left hlog_ge (by positivity))
    have hcoeff : (2 * Real.exp 1 * y ^ (1 - σ)) / (Real.pi * y * Real.log 2) ≤ 6 * y ^ (-σ) := by
      calc (2 * Real.exp 1 * y ^ (1 - σ)) / (Real.pi * y * Real.log 2)
          = (2 * Real.exp 1 / (Real.pi * Real.log 2)) * (y ^ (1 - σ) / y) := by ring
        _ = (2 * Real.exp 1 / (Real.pi * Real.log 2)) * y ^ (-σ) := by rw [hy1]
        _ ≤ 6 * y ^ (-σ) := mul_le_mul_of_nonneg_right hc1_le (by positivity)
    calc ‖f n‖ * ((x / (n : ℝ)) ^ c / (Real.pi * y * |Real.log (x / (n : ℝ))|))
        ≤ (n : ℝ) ^ (-σ) * ((x ^ c / (Real.pi * y * |Real.log (x / (n : ℝ))|)) / (n : ℝ) ^ c) := by
          rw [Real.div_rpow hx_pos.le hn_pos.le, div_div, mul_comm ((n : ℝ) ^ c), ← div_div]
          exact mul_le_mul_of_nonneg_right hfn (by positivity)
      _ = (x ^ c / (Real.pi * y * |Real.log (x / (n : ℝ))|)) * (n : ℝ) ^ (-(σ + c)) := by
          rw [← mul_div_assoc, mul_comm ((n : ℝ) ^ (-σ)), mul_div_assoc]
          refine congrArg ((x ^ c / (Real.pi * y * |Real.log (x / (n : ℝ))|)) * ·) ?_
          rw [div_eq_mul_inv, Real.rpow_neg hn_pos.le, Real.rpow_neg hn_pos.le, ← mul_inv,
            ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
      _ ≤ (6 * y ^ (-σ)) * (n : ℝ) ^ (-(1 + (Real.log y)⁻¹)) := by
          rw [hσc]; exact mul_le_mul_of_nonneg_right (hnum_le.trans hcoeff) (by positivity)
  have hbound2 : (∑' k : ℕ, ((k + 2 : ℕ) : ℝ) ^ (-(1 + (Real.log y)⁻¹))) ≤ Real.log y := by
    simpa [show 1 + (Real.log y)⁻¹ - 1 = (Real.log y)⁻¹ by ring] using
      tsum_add_two_rpow_neg_le h1pos
  have hharm_half : ∀ M : ℕ, 1 ≤ M →
      (∑ j ∈ range (M + 1), ((j : ℝ) + 1 / 2)⁻¹) ≤ 3 + Real.log (M : ℝ) := fun M hM ↦ by
    have h1 : ∀ j ∈ Finset.Icc 1 M, ((j : ℝ) + 1 / 2)⁻¹ ≤ (j : ℝ)⁻¹ := fun j hj ↦
      inv_anti₀ (Nat.cast_pos.mpr (Finset.mem_Icc.mp hj).1) (by linarith)
    have h2 : (∑ j ∈ Finset.Icc 1 M, (j : ℝ)⁻¹) = (harmonic M : ℝ) := by
      rw [harmonic_eq_sum_Icc]; push_cast; rfl
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos M),
      show Finset.Ico (0 + 1) M.succ = Finset.Icc 1 M by rw [Nat.succ_eq_add_one]; ext; simp]
    have h3 : ((harmonic M : ℚ) : ℝ) ≤ 1 + Real.log M := by
      exact_mod_cast harmonic_le_one_add_log M
    have h0 : ((0 : ℕ) : ℝ) + 1 / 2 = (2 : ℝ)⁻¹ := by norm_num
    linarith [Finset.sum_le_sum h1, h0]
  have hsum_inv_diff : (∑ n ∈ range N, |x - (n : ℝ)|⁻¹) ≤ 20 * Real.log y := by
    rw [show N = (⌊y⌋₊ + 1) + ⌊y⌋₊ by rw [hN]; omega, Finset.sum_range_add]
    have hL : (∑ n ∈ range (⌊y⌋₊ + 1), |x - (n : ℝ)|⁻¹) =
        ∑ j ∈ range (⌊y⌋₊ + 1), ((j : ℝ) + 1 / 2)⁻¹ := by
      rw [← Finset.sum_range_reflect (fun j ↦ ((j : ℝ) + 1 / 2)⁻¹) (⌊y⌋₊ + 1)]
      refine Finset.sum_congr rfl fun n hn ↦ ?_; rw [Finset.mem_range] at hn; congr 1
      have hny : (n : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast (by omega : n ≤ ⌊y⌋₊)
      rw [show ⌊y⌋₊ + 1 - 1 - n = ⌊y⌋₊ - n by omega, Nat.cast_sub (by omega : n ≤ ⌊y⌋₊),
        abs_of_nonneg (by dsimp [x]; linarith)]; dsimp [x]; ring
    have hR : (∑ j ∈ range ⌊y⌋₊, |x - ((⌊y⌋₊ + 1 + j : ℕ) : ℝ)|⁻¹) ≤
        ∑ j ∈ range (⌊y⌋₊ + 1), ((j : ℝ) + 1 / 2)⁻¹ :=
      (Finset.sum_congr rfl fun j _ ↦ by
        congr 1; rw [abs_of_nonpos (by dsimp [x]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])]
        dsimp [x]; push_cast; ring).le.trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_succ _)) fun _ _ _ ↦ by positivity)
    have hlog_fl := Real.log_le_log (by exact_mod_cast (by omega : 0 < ⌊y⌋₊)) hy_fl
    linarith [hharm_half ⌊y⌋₊ (by omega)]
  have hdir_le : (∑ n ∈ range N,
      if n < 2 then (0 : ℝ) else (n : ℝ) ^ (-(1 + (Real.log y)⁻¹))) ≤ Real.log y := by
    rw [show N = 2 + (N - 2) by rw [hN]; omega, Finset.sum_range_add, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [Nat.zero_lt_two, Nat.one_lt_ofNat, ↓reduceIte, zero_add, add_zero]
    rw [show (∑ k ∈ range (N - 2),
        if 2 + k < 2 then (0 : ℝ) else ((2 + k : ℕ) : ℝ) ^ (-(1 + (Real.log y)⁻¹))) =
        ∑ k ∈ range (N - 2), ((k + 2 : ℕ) : ℝ) ^ (-(1 + (Real.log y)⁻¹)) from
      Finset.sum_congr rfl fun k _ ↦ by rw [ite_eq_right (by omega), add_comm 2]]
    exact ((summable_add_rpow_neg h1pos 2).sum_le_tsum (range (N - 2))
      (fun _ _ ↦ by positivity)).trans hbound2
  have hc2_le : 12 * Real.exp 1 / Real.pi ≤ 18 := by
    rw [div_le_iff₀ Real.pi_pos]; nlinarith [Real.exp_one_lt_d9, Real.two_le_pi]
  have hterm : ∀ n ∈ range N, g n ≤
      6 * y ^ (-σ) * (if n < 2 then (0 : ℝ) else (n : ℝ) ^ (-(1 + (Real.log y)⁻¹))) +
      18 * y ^ (-σ) * |x - (n : ℝ)|⁻¹ := fun n hn ↦ by
    rw [Finset.mem_range] at hn; by_cases hn2 : n < 2
    · have hfn := hfn_le n; rw [ite_eq_left hn2] at hfn
      simp only [g, le_antisymm hfn (norm_nonneg _), zero_mul]; positivity
    · simp only [hn2, ↓reduceIte]; push Not at hn2; by_cases hhalf : 2 * n ≤ ⌊y⌋₊
      · refine le_add_of_le_of_nonneg (hfar n hn2 ?_) (by positivity)
        have : (2 * n : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast hhalf
        exact (Real.log_le_log zero_lt_two
          ((le_div_iff₀ (by positivity)).mpr (by dsimp [x]; linarith))).trans (le_abs_self _)
      · push Not at hhalf; dsimp [g]; have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have hfn := hfn_le n; rw [ite_eq_right (by omega)] at hfn
        have hmax : max x (n : ℝ) ≤ 3 * y := by
          have h1 : (n : ℝ) ≤ (2 * ⌊y⌋₊ : ℕ) := by
            exact_mod_cast (show n ≤ 2 * ⌊y⌋₊ by rw [hN] at hn; omega)
          push_cast at h1; exact max_le (by dsimp [x]; linarith) (by linarith)
        have hdiff_ne : x - (n : ℝ) ≠ 0 := fun h ↦ by
          have h2 : (2 : ℝ) * (⌊y⌋₊ : ℝ) + 1 = 2 * (n : ℝ) := by dsimp [x] at h; linarith
          have : 2 * ⌊y⌋₊ + 1 = 2 * n := by exact_mod_cast h2
          omega
        have hy_half_le : y / 2 ≤ (n : ℝ) := by
          have h1 : ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast hhalf
          push_cast at h1; linarith [Nat.lt_floor_add_one y]
        have hnc_le : (n : ℝ) ^ (-(σ + c)) ≤ 2 / y :=
          (Real.rpow_le_rpow_of_nonpos (by positivity) hy_half_le
            (by linarith : -(σ + c) ≤ 0)).trans
            ((Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ y / 2)
              (by linarith : -(σ + c) ≤ -1)).trans_eq
              (by rw [Real.rpow_neg (by positivity), Real.rpow_one, inv_div]))
        have hprod_le : max x (n : ℝ) * (n : ℝ) ^ (-(σ + c)) ≤ 6 :=
          (mul_le_mul hmax hnc_le (by positivity) (by positivity)).trans_eq
            (by field_simp [(by linarith : y ≠ 0)]; norm_num)
        have hker : (x / (n : ℝ)) ^ c / (Real.pi * y * |Real.log (x / (n : ℝ))|) ≤
            (x / (n : ℝ)) ^ c / ((Real.pi * y) * (|x - (n : ℝ)| / max x (n : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (abs_log_div_ge hx_pos hn_pos) (by positivity))
        refine le_add_of_nonneg_of_le (by positivity) ?_
        have hmul : ‖f n‖ * ((x / (n : ℝ)) ^ c / (Real.pi * y * |Real.log (x / (n : ℝ))|)) ≤
            (x ^ c * (n : ℝ) ^ (-(σ + c)) * max x (n : ℝ)) / (Real.pi * y * |x - (n : ℝ)|) := by
          refine (mul_le_mul hfn hker (by positivity) (by positivity)).trans_eq ?_
          rw [Real.div_rpow hx_pos.le hn_pos.le, ← mul_div_assoc, hupow _ hn_pos]
          field_simp [Real.pi_ne_zero, (by linarith : y ≠ 0), abs_ne_zero.mpr hdiff_ne]
        refine hmul.trans ?_; rw [← hy1]
        have hstep : (x ^ c * (n : ℝ) ^ (-(σ + c)) * max x (n : ℝ)) /
            (Real.pi * y * |x - (n : ℝ)|) ≤
            (2 * Real.exp 1 * y ^ (1 - σ) * 6) / (Real.pi * y * |x - (n : ℝ)|) := by
          rw [show x ^ c * (n : ℝ) ^ (-(σ + c)) * max x (n : ℝ) =
            x ^ c * (max x (n : ℝ) * (n : ℝ) ^ (-(σ + c))) by ring]
          exact div_le_div_of_nonneg_right
            (mul_le_mul hxc_le hprod_le (by positivity) (by positivity)) (by positivity)
        exact hstep.trans (((by ring :
          (2 * Real.exp 1 * y ^ (1 - σ) * 6) / (Real.pi * y * |x - (n : ℝ)|) =
          (12 * Real.exp 1 / Real.pi) * (y ^ (1 - σ) / y) * |x - (n : ℝ)|⁻¹).le).trans (by gcongr))
  have h_fin : (∑ n ∈ range N, g n) ≤ 366 * y ^ (-σ) * Real.log y := by
    have hs := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
    have : 0 ≤ y ^ (-σ) := by positivity
    nlinarith [hdir_le, hsum_inv_diff]
  have hdom : ∀ k : ℕ, g (k + N) ≤ 6 * y ^ (-σ) * ((k + N : ℕ) : ℝ) ^ (-(1 + (Real.log y)⁻¹)) :=
    fun k ↦ by
      refine hfar (k + N) (by rw [hN]; omega) ?_
      have hkN_pos : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by positivity
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hnum : x ≤ (1 / 2 : ℝ) * ((k + N : ℕ) : ℝ) := by
        rw [hN]; dsimp [x]; push_cast
        linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) ⌊y⌋₊]
      have hle := Real.log_le_log (div_pos hx_pos hkN_pos) ((div_le_iff₀ hkN_pos).mpr hnum)
      rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at hle
      rw [abs_of_nonpos (by linarith)]; linarith
  have hg_sum : Summable g := (summable_nat_add_iff N).mp
    (((summable_add_rpow_neg h1pos N).mul_left _).of_nonneg_of_le
      (fun _ ↦ by dsimp [g]; positivity) hdom)
  have hsub : (∑' k : ℕ, ((k + N : ℕ) : ℝ) ^ (-(1 + (Real.log y)⁻¹))) ≤ Real.log y :=
    ((summable_add_rpow_neg h1pos N).tsum_le_tsum (fun k ↦ Real.rpow_le_rpow_of_nonpos
      (by positivity) (Nat.cast_le.mpr (by rw [hN]; omega)) (by linarith))
      (summable_add_rpow_neg h1pos 2)).trans hbound2
  have hylog : 0 ≤ y ^ (-σ) * Real.log y := by positivity
  have h_inf : (∑' k : ℕ, g (k + N)) ≤ 20 * y ^ (-σ) * Real.log y := by
    have hle1 : (∑' k : ℕ, g (k + N)) ≤ 6 * y ^ (-σ) * Real.log y :=
      ((((summable_nat_add_iff N).mpr hg_sum).tsum_le_tsum hdom
        ((summable_add_rpow_neg h1pos N).mul_left _)).trans_eq tsum_mul_left).trans (by gcongr)
    nlinarith
  have htot := hg_sum.sum_add_tsum_nat_add N; rw [← htot]; linarith

/-- Vertical reciprocal integral bound `∫ v in (-y)..y, ‖-δ + v * I‖⁻¹ ≤ 2 + 2 * log (y / δ)`. -/
private lemma integral_norm_neg_add_mul_I_inv_le {δ y : ℝ} (hδ : 0 < δ) (hδy : δ ≤ y) :
    (∫ v : ℝ in (-y)..y, ‖((-δ : ℝ) : ℂ) + (v : ℂ) * I‖⁻¹) ≤ 2 + 2 * Real.log (y / δ) := by
  have hint (a b : ℝ) : IntervalIntegrable
      (fun v : ℝ ↦ ‖((-δ : ℝ) : ℂ) + (v : ℂ) * I‖⁻¹) volume a b :=
    (Continuous.inv₀ (by fun_prop) fun v h ↦ by
      rw [norm_eq_zero] at h; have := congrArg Complex.re h; simp at this
      linarith).continuousOn.intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals ((hint (-y) (-δ)).trans (hint (-δ) δ))
    (hint δ y), ← intervalIntegral.integral_add_adjacent_intervals (hint (-y) (-δ)) (hint (-δ) δ)]
  have hmid : (∫ v : ℝ in (-δ)..δ, ‖((-δ : ℝ) : ℂ) + (v : ℂ) * I‖⁻¹) ≤ 2 :=
    ((intervalIntegral.integral_mono_on (by linarith) (hint (-δ) δ) intervalIntegrable_const
      fun v _ ↦ inv_anti₀ hδ ((by simp [abs_of_pos hδ] : δ =
        |(((-δ : ℝ) : ℂ) + (v : ℂ) * I).re|).trans_le (Complex.abs_re_le_norm _))).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hδ.ne']; ring))
  have hright : (∫ v : ℝ in δ..y, ‖((-δ : ℝ) : ℂ) + (v : ℂ) * I‖⁻¹) ≤ Real.log (y / δ) :=
    (intervalIntegral.integral_mono_on hδy (hint δ y)
      ((ContinuousOn.inv₀ continuousOn_id fun v hv h0 ↦ by
        rw [Set.uIcc_of_le hδy] at hv; simp only [id_eq] at h0; linarith [hv.1]).intervalIntegrable)
      fun v hv ↦ inv_anti₀ (hδ.trans_le hv.1) ((by simp [abs_of_pos (hδ.trans_le hv.1)] : v =
          |(((-δ : ℝ) : ℂ) + (v : ℂ) * I).im|).trans_le (Complex.abs_im_le_norm _))).trans_eq
      (integral_inv_of_pos hδ (hδ.trans_le hδy))
  have hleft : (∫ v : ℝ in (-y)..(-δ), ‖((-δ : ℝ) : ℂ) + (v : ℂ) * I‖⁻¹) ≤ Real.log (y / δ) := by
    rw [show (∫ v : ℝ in (-y)..(-δ), ‖((-δ : ℝ) : ℂ) + (v : ℂ) * I‖⁻¹) =
        ∫ v : ℝ in δ..y, ‖((-δ : ℝ) : ℂ) + (v : ℂ) * I‖⁻¹ by
      rw [← intervalIntegral.integral_comp_neg
        (fun v : ℝ ↦ ‖((-δ : ℝ) : ℂ) + (v : ℂ) * I‖⁻¹) (a := δ) (b := y)]
      congr 1 with v; rw [show ((-δ : ℝ) : ℂ) + ((-v : ℝ) : ℂ) * I =
        starRingEnd ℂ (((-δ : ℝ) : ℂ) + (v : ℂ) * I) by simp, norm_conj]]
    exact hright
  linarith

/-- Differentiability of `w ↦ riemannZetaLog (s + w) * (x ^ w / w)` inside the zero-free box. -/
private lemma differentiableAt_perron_shifted {y t σ₀ σ x : ℝ} (hy : 2 ≤ y) (ht : y + 3 ≤ |t|)
    (hσ₀_lo : 1 / 2 ≤ σ₀) (hσ₀_hi : σ₀ < 1)
    (hzf : ∀ z : ℂ, σ₀ < z.re → z.re ≤ 1 → |z.im - t| ≤ y + 2 → riemannZeta z ≠ 0)
    (hx_pos : 0 < x) {w : ℂ} (hw_re : σ₀ < σ + w.re)
    (hw_im1 : -(y + 2) < w.im) (hw_im2 : w.im < y + 2) (hw0 : w ≠ 0) :
    DifferentiableAt ℂ
      (fun u ↦ riemannZetaLog (((σ : ℂ) + (t : ℂ) * I) + u) * ((x : ℂ) ^ u / u)) w := by
  set U : Set ℂ := {z : ℂ | σ₀ < z.re ∧ t - (y + 2) < z.im ∧ z.im < t + (y + 2)}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))
  have hmem : ((σ : ℂ) + (t : ℂ) * I) + w ∈ U := by
    change σ₀ < _ ∧ _ < _ ∧ _ < _
    simp only [add_re, add_im, ofReal_re, mul_re, mul_im, I_re, mul_zero, sub_self, add_zero,
      ofReal_im, I_im, mul_one, zero_add]
    exact ⟨hw_re, by linarith, by linarith⟩
  exact (((differentiableOn_riemannZetaLog_rect hy ht hσ₀_lo hσ₀_hi hzf _ hmem).differentiableAt
    (hU.mem_nhds hmem)).comp w (differentiableAt_id.const_add _)).mul
    (((hasDerivAt_id' w).const_cpow (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))).differentiableAt.div
      differentiableAt_id hw0)

/-- Horizontal segment bound in the truncated Perron contour shift at `Im(w) = ±y`. -/
private lemma perron_horiz_segment_bound {y t σ₀ σ σ₁ x c v : ℝ} (hy : 2 ≤ y) (ht : y + 3 ≤ |t|)
    (hσ₀_lo : 1 / 2 ≤ σ₀) (hσ₀_hi : σ₀ < 1)
    (hzf : ∀ z : ℂ, σ₀ < z.re → z.re ≤ 1 → |z.im - t| ≤ y + 2 → riemannZeta z ≠ 0)
    (hσ_lo : σ₀ < σ) (hσ_hi : σ ≤ 1) (hσ₁_gt : σ₀ < σ₁) (hσ₁_le_mid : σ₁ ≤ (σ + σ₀) / 2)
    (hx_ge_1 : 1 ≤ x) (hc_def : c = 1 - σ + (Real.log y)⁻¹)
    (hxc_le : x ^ c ≤ 2 * Real.exp 1 * y ^ (1 - σ)) (hv : |v| = y) :
    let Ca := exists_norm_riemannZetaLog_le_of_zeroFree_rect.choose
    ‖∫ u : ℝ in (σ₁ - σ)..c, riemannZetaLog (((σ : ℂ) + (t : ℂ) * I) + ((u : ℂ) + (v : ℂ) * I)) *
        ((x : ℂ) ^ ((u : ℂ) + (v : ℂ) * I) / ((u : ℂ) + (v : ℂ) * I))‖ ≤
      (50 * (Ca + 1)) * (Real.log |t| / (σ₁ - σ₀) ^ 2) * y ^ (σ₁ - σ) := by
  set Ca := exists_norm_riemannZetaLog_le_of_zeroFree_rect.choose
  have hCa := exists_norm_riemannZetaLog_le_of_zeroFree_rect.choose_spec.1
  have hx_pos : 0 < x := by linarith
  have hlogy_pos := Real.log_pos (by linarith : 1 < y); have := inv_log_le_two hy
  have := one_le_log_of_three_le (by linarith : 3 ≤ |t|)
  have hσ₁_diff_pos := sub_pos.mpr hσ₁_gt; have : σ₁ - σ₀ < 1 := by linarith
  have hab : σ₁ - σ ≤ c := by rw [hc_def]; have := inv_pos.mpr hlogy_pos; linarith
  let G : ℂ → ℂ := fun w ↦ riemannZetaLog (((σ : ℂ) + (t : ℂ) * I) + w) * ((x : ℂ) ^ w / w)
  have hcont_G : ContinuousOn (fun u : ℝ ↦ G ((u : ℂ) + (v : ℂ) * I)) (Set.uIcc (σ₁ - σ) c) := by
    intro u hu; rw [Set.uIcc_of_le hab] at hu; have hv_bounds : -y ≤ v ∧ v ≤ y := abs_le.mp hv.le
    have hne0 : (u : ℂ) + (v : ℂ) * I ≠ 0 := fun h ↦ by
      have hv0 : v = 0 := by simpa using congrArg Complex.im h
      rw [hv0, abs_zero] at hv; linarith
    refine (differentiableAt_perron_shifted hy ht hσ₀_lo hσ₀_hi hzf hx_pos
      (by simp; linarith [hu.1]) (by simp; linarith [hv_bounds.1])
      (by simp; linarith [hv_bounds.2]) hne0).continuousAt.comp_continuousWithinAt
      (g := G) (f := fun u : ℝ ↦ (u : ℂ) + (v : ℂ) * I)
      (Complex.continuous_ofReal.add continuous_const).continuousWithinAt
  set Mhoriz : ℝ := (18 * (Ca + 1)) * (Real.log |t| / (σ₁ - σ₀) ^ 2) * y ^ (σ₁ - σ)
  have hpt : ∀ u ∈ Set.Icc (σ₁ - σ) c, ‖G ((u : ℂ) + (v : ℂ) * I)‖ ≤ Mhoriz := fun u hu ↦ by
    have hzeta_bd : ‖riemannZetaLog (((σ : ℂ) + (t : ℂ) * I) + ((u : ℂ) + (v : ℂ) * I))‖ ≤
        3 * (Ca + 1) * Real.log |t| / (σ₁ - σ₀) := by
      rw [show ((σ : ℂ) + (t : ℂ) * I) + ((u : ℂ) + (v : ℂ) * I) =
        ((σ + u : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I by push_cast; ring]
      exact norm_riemannZetaLog_strip_le hy ht hσ₀_lo hσ₀_hi hzf hσ₁_gt
        (by linarith [hu.1]) (by rw [hc_def] at hu; linarith [hu.2]) hv.le
    have hker_bd : ‖(x : ℂ) ^ ((u : ℂ) + (v : ℂ) * I) / ((u : ℂ) + (v : ℂ) * I)‖ ≤
        6 * y ^ (σ₁ - σ) := by
      rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, ofReal_add_mul_I_re]
      have hden : y ≤ ‖(u : ℂ) + (v : ℂ) * I‖ := by
        rw [← hv]; exact ((by simp : |v| = |((u : ℂ) + (v : ℂ) * I).im|).trans_le
          (Complex.abs_im_le_norm _))
      have hxu := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ x) hu.2
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ y) (by linarith : -σ ≤ σ₁ - σ)
      have hy1 := rpow_one_sub_div_self (σ := σ) (by linarith : 0 < y)
      have : 2 * Real.exp 1 ≤ 6 := by linarith [Real.exp_one_lt_d9]
      exact ((div_le_div₀ (by positivity) hxu (by linarith) hden).trans
        (div_le_div_of_nonneg_right hxc_le (by linarith))).trans
        ((by rw [mul_div_assoc, hy1] :
          (2 * Real.exp 1 * y ^ (1 - σ)) / y = (2 * Real.exp 1) * y ^ (-σ)).trans_le (by gcongr))
    have hinv_le : (σ₁ - σ₀)⁻¹ ≤ ((σ₁ - σ₀) ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hσ₁_diff_pos) (by nlinarith)
    have hpos : 0 ≤ 18 * (Ca + 1) * Real.log |t| * y ^ (σ₁ - σ) := by positivity
    rw [div_eq_mul_inv] at hzeta_bd
    exact ((by dsimp [G]; rw [norm_mul]; exact (mul_le_mul hzeta_bd hker_bd (by positivity)
      (by positivity)).trans_eq (by ring) :
      ‖G ((u : ℂ) + (v : ℂ) * I)‖ ≤ (18 * (Ca + 1) * Real.log |t| * y ^ (σ₁ - σ)) *
        (σ₁ - σ₀)⁻¹).trans ((mul_le_mul_of_nonneg_left hinv_le hpos).trans_eq
      (by dsimp [Mhoriz]; ring)))
  have hint_le : ‖∫ u : ℝ in (σ₁ - σ)..c, G ((u : ℂ) + (v : ℂ) * I)‖ ≤ (c - (σ₁ - σ)) * Mhoriz :=
    ((intervalIntegral.norm_integral_le_integral_norm hab).trans
      (intervalIntegral.integral_mono_on hab hcont_G.intervalIntegrable.norm
        intervalIntegrable_const hpt)).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul])
  change ‖∫ u : ℝ in (σ₁ - σ)..c, G ((u : ℂ) + (v : ℂ) * I)‖ ≤ _
  have : c - (σ₁ - σ) ≤ 5 / 2 := by rw [hc_def]; linarith
  have : 0 ≤ (Ca + 1) * (Real.log |t| / (σ₁ - σ₀) ^ 2) * y ^ (σ₁ - σ) := by positivity
  dsimp [Mhoriz] at hint_le ⊢; nlinarith

/-- Contour shift of the truncated Perron integral from `c` to `σ₁ - σ` extracting
`riemannZetaLog s`. -/
private lemma perron_rect_contour_shift {y t σ₀ σ : ℝ} (hy : 2 ≤ y) (ht : y + 3 ≤ |t|)
    (hσ₀_lo : 1 / 2 ≤ σ₀) (hσ₀_hi : σ₀ < 1)
    (hzf : ∀ z : ℂ, σ₀ < z.re → z.re ≤ 1 → |z.im - t| ≤ y + 2 → riemannZeta z ≠ 0)
    (hσ_lo : σ₀ < σ) (hσ_hi : σ ≤ 1) :
    let Ca := exists_norm_riemannZetaLog_le_of_zeroFree_rect.choose
    let σ₁ : ℝ := min (σ₀ + (Real.log y)⁻¹) ((σ + σ₀) / 2)
    let x : ℝ := (⌊y⌋₊ : ℝ) + 1 / 2
    let c : ℝ := 1 - σ + (Real.log y)⁻¹
    let s : ℂ := (σ : ℂ) + (t : ℂ) * I
    ‖(((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ v : ℝ in (-y)..y, riemannZetaLog (s + ((c : ℂ) + (v : ℂ) * I)) *
          TauCeti.perronIntegrand x c v) - riemannZetaLog s‖ ≤
      (100 * (Ca + 1)) * (Real.log |t| / (σ₁ - σ₀) ^ 2) * y ^ (σ₁ - σ) := by
  intro Ca σ₁ x c s
  have hCa := exists_norm_riemannZetaLog_le_of_zeroFree_rect.choose_spec.1
  have hlogy_pos := Real.log_pos (by linarith : 1 < y)
  have := one_le_log_of_three_le (by linarith : 3 ≤ |t|)
  have hσ₁_gt : σ₀ < σ₁ := lt_min (by linarith [inv_pos.mpr hlogy_pos]) (by linarith)
  have hσ₁_le_inv : σ₁ - σ₀ ≤ (Real.log y)⁻¹ := by
    dsimp [σ₁]; linarith [min_le_left (σ₀ + (Real.log y)⁻¹) ((σ + σ₀) / 2)]
  have hσ₁_le_mid : σ₁ ≤ (σ + σ₀) / 2 := min_le_right _ _
  have hσ₁_diff_pos := sub_pos.mpr hσ₁_gt; have : σ₁ - σ₀ < 1 := by linarith
  have hδ_ge : σ₁ - σ₀ ≤ σ - σ₁ := by linarith
  have hδ_pos := lt_of_lt_of_le hσ₁_diff_pos hδ_ge
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hx_pos : 0 < x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) ⌊y⌋₊]
  have hx_ge_34y : (3 / 4 : ℝ) * y ≤ x := by dsimp [x]; linarith [Nat.lt_floor_add_one y]
  set zL : ℂ := ((σ₁ - σ : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I; set zR : ℂ := (c : ℂ) + (y : ℂ) * I
  set F : ℂ → ℂ := fun w ↦ riemannZetaLog (s + w) * ((x : ℂ) ^ w / w)
  have hrect : ∀ u v : ℝ, σ₁ - σ ≤ u → u ≤ c → -y ≤ v → v ≤ y →
      ((u : ℂ) + (v : ℂ) * I) ∈ Complex.Rectangle zL zR := fun u v hu1 hu2 hv1 hv2 ↦ by
    rw [Complex.Rectangle, mem_reProdIm, Set.uIcc_of_le (by simp [zL, zR]; linarith),
      Set.uIcc_of_le (by simp [zL, zR]; linarith)]; simp [zL, zR, hu1, hu2, hv1, hv2]
  have hF_diff : ∀ u ∈ Complex.Rectangle zL zR, u ≠ 0 → DifferentiableAt ℂ F u := fun u hu hu0 ↦ by
    rw [Complex.Rectangle, mem_reProdIm, Set.uIcc_of_le (by simp [zL, zR]; linarith),
      Set.uIcc_of_le (by simp [zL, zR]; linarith)] at hu
    simp only [zL, zR, ofReal_add_mul_I_re, ofReal_add_mul_I_im] at hu
    exact differentiableAt_perron_shifted hy ht hσ₀_lo hσ₀_hi hzf hx_pos
      (by linarith [hu.1.1]) (by linarith [hu.2.1]) (by linarith [hu.2.2]) hu0
  have hp_in : (0 : ℂ) ∈ Ioo zL.re zR.re ×ℂ Ioo zL.im zR.im := by
    simp only [zL, zR, mem_reProdIm, Set.mem_Ioo, ofReal_add_mul_I_re, ofReal_add_mul_I_im,
      zero_re, zero_im]; exact ⟨⟨by linarith, hc_pos⟩, ⟨by linarith, by linarith⟩⟩
  let H : ℂ → ℂ := fun w ↦ riemannZetaLog (s + w) * (x : ℂ) ^ w
  have hH_diff : DifferentiableAt ℂ H 0 := by
    set U : Set ℂ := {z : ℂ | σ₀ < z.re ∧ t - (y + 2) < z.im ∧ z.im < t + (y + 2)}
    have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const))
    have hsU : s + (0 : ℂ) ∈ U := by simp only [add_zero]; exact
      ⟨by simp [s]; linarith, by simp [s]; linarith, by simp [s]; linarith⟩
    exact (((differentiableOn_riemannZetaLog_rect hy ht hσ₀_lo hσ₀_hi hzf
      (s + 0) hsU).differentiableAt
      (hU.mem_nhds hsU)).comp (0 : ℂ) (differentiableAt_id.const_add s)).mul
      (((hasDerivAt_id' (0 : ℂ)).const_cpow
        (Or.inl (ofReal_ne_zero.mpr hx_pos.ne'))).differentiableAt)
  have htend :
      Tendsto (fun u : ℂ ↦ F u - riemannZetaLog s * (u - 0)⁻¹) (𝓝[≠] 0) (𝓝 (deriv H 0)) :=
    (hasDerivAt_iff_tendsto_slope_zero.mp hH_diff.hasDerivAt).congr'
      (eventually_nhdsWithin_of_forall fun u hu ↦ by
        simp only [F, H, zero_add, add_zero, sub_zero, Complex.cpow_zero, mul_one, smul_eq_mul]
        field_simp [Set.mem_compl_singleton_iff.mp hu])
  have hcauchy :=
    ExplicitPrimeAbundancy.integral_boundary_rect_eq_of_simple_pole hp_in hF_diff htend
  simp only [zL, zR, ofReal_add_mul_I_re, ofReal_add_mul_I_im] at hcauchy
  rw [show (∫ v : ℝ in (-y)..y, F ((c : ℂ) + (v : ℂ) * I)) =
      ∫ v : ℝ in (-y)..y, riemannZetaLog (s + ((c : ℂ) + (v : ℂ) * I)) *
        TauCeti.perronIntegrand x c v by
    congr 1 with v; simp [F, TauCeti.perronIntegrand_def]] at hcauchy
  set I_vert : ℂ := ∫ v : ℝ in (-y)..y, F (((σ₁ - σ : ℝ) : ℂ) + (v : ℂ) * I)
  set I_top : ℂ := ∫ u : ℝ in (σ₁ - σ)..c, F ((u : ℂ) + (y : ℂ) * I)
  set I_bot : ℂ := ∫ u : ℝ in (σ₁ - σ)..c, F ((u : ℂ) + ((-y : ℝ) : ℂ) * I)
  have hdiff_id : (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ in (-y)..y, riemannZetaLog (s + ((c : ℂ) + (v : ℂ) * I)) *
        TauCeti.perronIntegrand x c v) - riemannZetaLog s =
      (2 * (Real.pi : ℂ) * I)⁻¹ * (I * I_vert + I_top - I_bot) := by
    have h2piI_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    refine mul_left_cancel₀ h2piI_ne ?_
    have h1 : (2 * (Real.pi : ℂ) * I) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ v : ℝ in (-y)..y, riemannZetaLog (s + ((c : ℂ) + (v : ℂ) * I)) *
          TauCeti.perronIntegrand x c v) =
        I * ∫ v : ℝ in (-y)..y, riemannZetaLog (s + ((c : ℂ) + (v : ℂ) * I)) *
          TauCeti.perronIntegrand x c v := by push_cast; field_simp [Real.pi_ne_zero]
    rw [mul_sub, mul_inv_cancel_left₀ h2piI_ne, h1]; linear_combination hcauchy
  have hleft_bd : ‖I_vert‖ ≤ (36 * (Ca + 1)) * (Real.log |t| / (σ₁ - σ₀) ^ 2) * y ^ (σ₁ - σ) := by
    have hcont_F :
        ContinuousOn (fun v : ℝ ↦ F (((σ₁ - σ : ℝ) : ℂ) + (v : ℂ) * I)) (Set.uIcc (-y) y) := by
      intro v hv; rw [Set.uIcc_of_le (by linarith)] at hv
      refine (hF_diff _ (hrect _ _ (le_refl _) (by linarith) hv.1 hv.2) (fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith)).continuousAt.comp_continuousWithinAt
        (g := F) (f := fun v : ℝ ↦ ((σ₁ - σ : ℝ) : ℂ) + (v : ℂ) * I)
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousWithinAt
    set Mvert : ℝ := (3 * (Ca + 1) * Real.log |t| / (σ₁ - σ₀)) * (2 * y ^ (σ₁ - σ))
    have hdom : IntervalIntegrable
        (fun v : ℝ ↦ Mvert * ‖((σ₁ - σ : ℝ) : ℂ) + (v : ℂ) * I‖⁻¹) volume (-y) y :=
      ((Continuous.inv₀ (by fun_prop) fun v h ↦ by
        rw [norm_eq_zero] at h; have := congrArg Complex.re h; simp at this; linarith).const_mul
        _).intervalIntegrable (-y) y
    have hpt : ∀ v ∈ Set.Icc (-y) y,
        ‖F (((σ₁ - σ : ℝ) : ℂ) + (v : ℂ) * I)‖ ≤ Mvert * ‖((σ₁ - σ : ℝ) : ℂ) + (v : ℂ) * I‖⁻¹ :=
      fun v hv ↦ by
        have hz : ‖riemannZetaLog (s + (((σ₁ - σ : ℝ) : ℂ) + (v : ℂ) * I))‖ ≤
            3 * (Ca + 1) * Real.log |t| / (σ₁ - σ₀) := by
          rw [show s + (((σ₁ - σ : ℝ) : ℂ) + (v : ℂ) * I) =
            (σ₁ : ℂ) + ((t + v : ℝ) : ℂ) * I by dsimp [s]; push_cast; ring]
          exact norm_riemannZetaLog_strip_le hy ht hσ₀_lo hσ₀_hi hzf hσ₁_gt
            (le_refl _) (by linarith) (abs_le.mpr hv)
        have hx : ‖(x : ℂ) ^ (((σ₁ - σ : ℝ) : ℂ) + (v : ℂ) * I)‖ ≤ 2 * y ^ (σ₁ - σ) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, ofReal_add_mul_I_re]
          have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hx_ge_34y
            (by linarith : σ₁ - σ ≤ 0)
          have h2 := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 3 / 4)
            (by norm_num) (by linarith : (-1 : ℝ) ≤ σ₁ - σ)
          rw [Real.mul_rpow (by norm_num) (by linarith)] at h1
          rw [Real.rpow_neg (by norm_num), Real.rpow_one] at h2
          nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ y) (σ₁ - σ)]
        rw [norm_mul, norm_div]
        exact (mul_le_mul hz (div_le_div_of_nonneg_right hx (norm_nonneg _))
          (by positivity) (by positivity)).trans_eq (by dsimp [Mvert]; rw [div_eq_mul_inv]; ring)
    have hint_inv : (∫ v : ℝ in (-y)..y, ‖((σ₁ - σ : ℝ) : ℂ) + (v : ℂ) * I‖⁻¹) ≤
        6 / (σ₁ - σ₀) := by
      rw [show (fun v : ℝ ↦ ‖((σ₁ - σ : ℝ) : ℂ) + (v : ℂ) * I‖⁻¹) =
          fun v : ℝ ↦ ‖((-(σ - σ₁) : ℝ) : ℂ) + (v : ℂ) * I‖⁻¹ by ext v; congr 3; push_cast; ring]
      have h1 := integral_norm_neg_add_mul_I_inv_le (δ := σ - σ₁) (y := y) hδ_pos (by linarith)
      have hly : Real.log y ≤ (σ₁ - σ₀)⁻¹ := by
        rw [le_inv_comm₀ hlogy_pos hσ₁_diff_pos]; exact hσ₁_le_inv
      have hlog_yd : Real.log (y / (σ - σ₁)) ≤ 2 / (σ₁ - σ₀) := by
        rw [div_eq_mul_one_div, Real.log_mul (by linarith) (by positivity)]
        have h2 := (Real.log_le_log (by positivity)
          (one_div_le_one_div_of_le hσ₁_diff_pos hδ_ge)).trans (Real.log_le_self (by positivity))
        linarith [show 1 / (σ₁ - σ₀) = (σ₁ - σ₀)⁻¹ by ring,
          show (σ₁ - σ₀)⁻¹ + (σ₁ - σ₀)⁻¹ = 2 / (σ₁ - σ₀) by ring]
      have : 2 ≤ 2 / (σ₁ - σ₀) := by rw [le_div_iff₀ hσ₁_diff_pos]; linarith
      linarith [show 6 / (σ₁ - σ₀) = 2 / (σ₁ - σ₀) + 2 * (2 / (σ₁ - σ₀)) by ring]
    refine (((intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans
      (intervalIntegral.integral_mono_on (by linarith) hcont_F.intervalIntegrable.norm hdom hpt))
      |>.trans_eq (intervalIntegral.integral_const_mul _ _)).trans
      ((mul_le_mul_of_nonneg_left hint_inv (by positivity)).trans_eq ?_)
    dsimp [Mvert]; field_simp [hσ₁_diff_pos.ne']; ring
  have hxc_le := rpow_c_le_two_mul_exp_one hy (by linarith) hσ_hi
  have htop : ‖I_top‖ ≤ (50 * (Ca + 1)) * (Real.log |t| / (σ₁ - σ₀) ^ 2) * y ^ (σ₁ - σ) :=
    perron_horiz_segment_bound hy ht hσ₀_lo hσ₀_hi hzf hσ_lo hσ_hi
      hσ₁_gt hσ₁_le_mid (by linarith : 1 ≤ x) rfl hxc_le (abs_of_pos (by linarith))
  have hbot : ‖I_bot‖ ≤ (50 * (Ca + 1)) * (Real.log |t| / (σ₁ - σ₀) ^ 2) * y ^ (σ₁ - σ) :=
    perron_horiz_segment_bound hy ht hσ₀_lo hσ₀_hi hzf hσ_lo hσ_hi
      hσ₁_gt hσ₁_le_mid (by linarith : 1 ≤ x) rfl hxc_le
      (by rw [abs_neg, abs_of_pos (by linarith)])
  have hpref_le : ‖(2 * (Real.pi : ℂ) * I)⁻¹‖ ≤ 1 / 4 := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, one_div,
      inv_le_inv₀ (by positivity) (by norm_num)]; linarith [Real.two_le_pi]
  rw [hdiff_id, norm_mul]
  have htri : ‖I * I_vert + I_top - I_bot‖ ≤ ‖I_vert‖ + ‖I_top‖ + ‖I_bot‖ := by
    have h1 := norm_sub_le (I * I_vert + I_top) I_bot
    have h2 := norm_add_le (I * I_vert) I_top
    rw [norm_mul, Complex.norm_I, one_mul] at h2; linarith
  have hnonneg : 0 ≤ (Ca + 1) * (Real.log |t| / (σ₁ - σ₀) ^ 2) * y ^ (σ₁ - σ) := by positivity
  exact (mul_le_mul hpref_le (by linarith : ‖I * I_vert + I_top - I_bot‖ ≤
      136 * (Ca + 1) * (Real.log |t| / (σ₁ - σ₀) ^ 2) * y ^ (σ₁ - σ))
    (norm_nonneg _) (by positivity)).trans (by nlinarith)

/-- Short Dirichlet polynomial approximation for `riemannZetaLog` via the von Mangoldt
sum: under the zero-free rectangle hypothesis on $\{\sigma_0 < \mathrm{Re}(z) \le 1,\
|\mathrm{Im}(z) - t| \le y + 2\}$ ($y \ge 2$, $|t| \ge y + 3$, $\frac{1}{2} \le \sigma_0 < 1$) and
for $\sigma_0 < \sigma \le 1$,
$\|\mathcal{L}_\zeta(\sigma + it) - \sum_{1 \le n \le y} \frac{\Lambda(n)}{n^{\sigma + it} \log n}\|
\le C \frac{\log |t|}{(\sigma_1 - \sigma_0)^2} y^{\sigma_1 - \sigma}$ where
$\sigma_1 = \min(\sigma_0 + (\log y)^{-1}, (\sigma + \sigma_0)/2)$. -/
theorem exists_norm_riemannZetaLog_sub_vonMangoldt_sum_le : ∃ C : ℝ, 0 < C ∧ ∀ {y t σ₀ σ : ℝ},
      2 ≤ y → y + 3 ≤ |t| → 1 / 2 ≤ σ₀ → σ₀ < 1 →
      (∀ z : ℂ, σ₀ < z.re → z.re ≤ 1 → |z.im - t| ≤ y + 2 → riemannZeta z ≠ 0) →
      σ₀ < σ → σ ≤ 1 →
      let σ₁ := min (σ₀ + (Real.log y)⁻¹) ((σ + σ₀) / 2);
      ‖riemannZetaLog ((σ : ℂ) + (t : ℂ) * I) - ∑ n ∈ Finset.Icc 1 (Nat.floor y),
          ((ArithmeticFunction.vonMangoldt n : ℂ) /
            ((n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * (Real.log (n : ℝ) : ℂ)))‖ ≤
        C * (Real.log |t| / (σ₁ - σ₀) ^ 2) * y ^ (σ₁ - σ) := by
  set Ca := exists_norm_riemannZetaLog_le_of_zeroFree_rect.choose
  have hCa := exists_norm_riemannZetaLog_le_of_zeroFree_rect.choose_spec.1
  refine ⟨100 * (Ca + 1) + 400, by positivity, ?_⟩
  intro y t σ₀ σ hy ht hσ₀_lo hσ₀_hi hzf hσ_lo hσ_hi σ₁
  set x : ℝ := (⌊y⌋₊ : ℝ) + 1 / 2; set c : ℝ := 1 - σ + (Real.log y)⁻¹
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I; let f : ℕ → ℂ := fun n ↦ if n = 0 then 0 else
    ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ s * (Real.log (n : ℝ) : ℂ)))
  have hlogy_pos := Real.log_pos (by linarith : 1 < y)
  have := one_le_log_of_three_le (by linarith : 3 ≤ |t|)
  have hσ₁_gt : σ₀ < σ₁ := lt_min (by linarith [inv_pos.mpr hlogy_pos]) (by linarith)
  have hσ₁_le_inv : σ₁ - σ₀ ≤ (Real.log y)⁻¹ := by
    dsimp [σ₁]; linarith [min_le_left (σ₀ + (Real.log y)⁻¹) ((σ + σ₀) / 2)]
  have hσ₁_diff_pos := sub_pos.mpr hσ₁_gt
  have : σ₁ - σ₀ < 1 := by have : σ₁ ≤ (σ + σ₀) / 2 := min_le_right _ _; linarith
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hx_pos : 0 < x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) ⌊y⌋₊]
  have hoff : ∀ n : ℕ, f n ≠ 0 → x ≠ (n : ℝ) := fun n _ h ↦ by
    dsimp [x] at h
    have h2 : 2 * ⌊y⌋₊ + 1 = 2 * n := by exact_mod_cast (by linarith : (2 : ℝ) * ⌊y⌋₊ + 1 = 2 * n)
    omega
  obtain ⟨hLsum, htail⟩ := perron_tail_series_bound (t := t) hy (by linarith) hσ_hi
  have hperron := (TauCeti.norm_truncatedPerron_LSeries_sub_sum_le
    hx_pos hc_pos (by linarith : 0 < y) hoff hLsum).trans htail
  have hL_eq : ∀ v : ℝ, LSeries f ((c : ℂ) + (v : ℂ) * I) =
      riemannZetaLog (s + ((c : ℂ) + (v : ℂ) * I)) := fun v ↦ by
    have hre_gt1 : 1 < (s + ((c : ℂ) + (v : ℂ) * I)).re := by
      simp only [s, c, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]; linarith [inv_pos.mpr hlogy_pos]
    rw [riemannZetaLog_eq_logRiemannZeta hre_gt1, Complex.logRiemannZeta_def, LSeries, LSeries]
    refine tsum_congr fun n ↦ ?_; rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn, f, hn, ↓reduceIte]
      rw [div_div, mul_comm ((n : ℂ) ^ s), mul_assoc,
        ← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn), add_comm, ← div_div]
  have hsum_eq : (∑ n ∈ Finset.Ico 1 ⌈x⌉₊, f n) = ∑ n ∈ Finset.Icc 1 (Nat.floor y),
        ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ s * (Real.log (n : ℝ) : ℂ))) := by
    have hceil_eq : ⌈x⌉₊ = ⌊y⌋₊ + 1 := by
      dsimp [x]; rw [Nat.ceil_eq_iff (by omega)]; push_cast; constructor <;> linarith
    rw [hceil_eq, show Finset.Ico 1 (⌊y⌋₊ + 1) = Finset.Icc 1 ⌊y⌋₊ by ext k; simp]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn; simp [f, (show n ≠ 0 by omega)]
  simp_rw [hL_eq] at hperron; rw [hsum_eq] at hperron
  set I_perron : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ v : ℝ in (-y)..y, riemannZetaLog (s + ((c : ℂ) + (v : ℂ) * I)) *
      TauCeti.perronIntegrand x c v
  change ‖I_perron - _‖ ≤ _ at hperron
  have hy_le := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ y) (by linarith : -σ ≤ σ₁ - σ)
  have h1 : Real.log y ≤ (σ₁ - σ₀)⁻¹ := by
    rw [le_inv_comm₀ hlogy_pos hσ₁_diff_pos]; exact hσ₁_le_inv
  have hsq : (σ₁ - σ₀) ^ 2 ≤ σ₁ - σ₀ := by nlinarith
  have hlogy_le : Real.log y ≤ Real.log |t| / (σ₁ - σ₀) ^ 2 :=
    h1.trans ((one_div _).symm.trans_le (by gcongr))
  have h400 : 400 * y ^ (-σ) * Real.log y ≤ 400 * (Real.log |t| / (σ₁ - σ₀) ^ 2) * y ^ (σ₁ - σ) :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hy_le (by norm_num)) hlogy_le
      (by positivity) (by positivity)).trans_eq (by ring)
  have hsh : ‖I_perron - riemannZetaLog s‖ ≤
      (100 * (Ca + 1)) * (Real.log |t| / (σ₁ - σ₀) ^ 2) * y ^ (σ₁ - σ) :=
    perron_rect_contour_shift hy ht hσ₀_lo hσ₀_hi hzf hσ_lo hσ_hi
  rw [norm_sub_rev] at hperron hsh
  have htri := norm_sub_le (riemannZetaLog s - I_perron) (∑ n ∈ Finset.Icc 1 (Nat.floor y),
      ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ s * (Real.log (n : ℝ) : ℂ))) - I_perron)
  rw [sub_sub_sub_cancel_right] at htri
  linarith [show (100 * (Ca + 1) + 400) * (Real.log |t| / (σ₁ - σ₀) ^ 2) * y ^ (σ₁ - σ) =
    (100 * (Ca + 1)) * (Real.log |t| / (σ₁ - σ₀) ^ 2) * y ^ (σ₁ - σ) +
      400 * (Real.log |t| / (σ₁ - σ₀) ^ 2) * y ^ (σ₁ - σ) by ring]

/-! ### 3. Prime-Power Tail Conversion (`\eqref{eqn:prime sum difference}`) -/

/-- Weighted Abel-summation bound `∑_{K ≤ p ≤ M} (log p) / p^α ≤ (8/(α-1)) (K-1)^(1-α)`. -/
private lemma abel_sum_prime_log_rpow_neg_le {K M : ℕ} (hK : 2 ≤ K) {α : ℝ}
    (hα1 : 1 < α) (hα2 : α ≤ 2) :
    (∑ p ∈ (Finset.Icc K M).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ^ α) ≤
      (8 / (α - 1)) * ((K - 1 : ℕ) : ℝ) ^ (1 - α) := by
  by_cases hKM : M < K
  · rw [Finset.Icc_eq_empty_of_lt hKM, Finset.filter_empty, Finset.sum_empty]; positivity
  push Not at hKM
  let c : ℕ → ℝ := fun n ↦ if n.Prime then Real.log (n : ℝ) else 0
  let f : ℝ → ℝ := fun t ↦ t ^ (-α)
  have hK1 : 1 ≤ K - 1 := by omega
  have hK1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hK1
  have hK1_le : ((K - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : K - 1 ≤ M)
  have hc_sum (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = Chebyshev.theta t := by
    rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  have hf_diff : ∀ t ∈ Set.Icc ((K - 1 : ℕ) : ℝ) (M : ℝ), DifferentiableAt ℝ f t := fun t ht ↦
    (Real.hasDerivAt_rpow_const (Or.inl (hK1_pos.trans_le ht.1).ne')).differentiableAt
  have hdf_cont :
      ContinuousOn (fun t : ℝ ↦ -α * t ^ (-α - 1)) (Set.Icc ((K - 1 : ℕ) : ℝ) (M : ℝ)) :=
    continuousOn_const.mul
      (continuousOn_id.rpow_const fun t ht ↦ Or.inl (hK1_pos.trans_le ht.1).ne')
  have hf_int : IntegrableOn (deriv f) (Set.Icc ((K - 1 : ℕ) : ℝ) (M : ℝ)) :=
    hdf_cont.integrableOn_Icc.congr_fun
      (fun t _ ↦ by rw [Real.deriv_rpow_const']) measurableSet_Icc
  have hab := sum_mul_eq_sub_sub_integral_mul c hK1_pos.le hK1_le hf_diff hf_int
  simp only [Nat.floor_natCast] at hab
  have hsub_sum :
      (∑ p ∈ (Finset.Icc K M).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ^ α) =
      ∑ k ∈ Finset.Ioc (K - 1) M, f k * c k := by
    rw [Finset.sum_filter, show Finset.Icc K M = Finset.Ioc (K - 1) M by ext n; simp; omega]
    refine Finset.sum_congr rfl fun n _ ↦ ?_; dsimp [c, f]
    split_ifs <;> [rw [Real.rpow_neg (Nat.cast_nonneg n), inv_mul_eq_div]; simp]
  have hM_pos : (0 : ℝ) < (M : ℝ) := hK1_pos.trans_le hK1_le
  have hM_bd : f (M : ℝ) * ∑ k ∈ Finset.Icc 0 M, c k ≤
      (4 / (α - 1)) * ((K - 1 : ℕ) : ℝ) ^ (1 - α) := by
    rw [show ∑ k ∈ Finset.Icc 0 M, c k = Chebyshev.theta (M : ℝ) by simpa using hc_sum (M : ℝ)]
    have h1 := mul_le_mul_of_nonneg_left
      ((Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg M)).trans
        (mul_le_mul_of_nonneg_right log_four_le_two (Nat.cast_nonneg M)))
      (Real.rpow_nonneg hM_pos.le (-α))
    have h2 : (M : ℝ) ^ (-α) * (2 * (M : ℝ)) = 2 * (M : ℝ) ^ (1 - α) := by
      rw [sub_eq_add_neg, Real.rpow_add hM_pos, Real.rpow_one]; ring
    have h3 : (M : ℝ) ^ (1 - α) ≤ ((K - 1 : ℕ) : ℝ) ^ (1 - α) :=
      Real.rpow_le_rpow_of_nonpos hK1_pos hK1_le (by linarith)
    have h4 : (2 : ℝ) ≤ 4 / (α - 1) := by rw [le_div_iff₀ (by linarith)]; nlinarith
    exact h1.trans (h2.trans_le (by gcongr))
  have hK1_nn : 0 ≤ f ((K - 1 : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 0 (K - 1), c k :=
    mul_nonneg (Real.rpow_nonneg hK1_pos.le _)
      (Finset.sum_nonneg fun i _ ↦ by
        dsimp [c]; split_ifs with hp
        · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
        · exact le_refl 0)
  have hint_lhs : IntegrableOn (fun t ↦ -(deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k))
      (Set.Ioc ((K - 1 : ℕ) : ℝ) (M : ℝ)) :=
    ((integrableOn_mul_sum_Icc c hK1_pos.le hf_int).mono_set Set.Ioc_subset_Icc_self).neg
  have hint_rhs : IntegrableOn (fun t : ℝ ↦ 4 * t ^ (-α))
      (Set.Ioc ((K - 1 : ℕ) : ℝ) (M : ℝ)) :=
    ((continuousOn_const.mul (continuousOn_id.rpow_const fun t (ht : t ∈ Set.Icc _ _) ↦
      Or.inl (hK1_pos.trans_le ht.1).ne')).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hpt : ∀ t ∈ Set.Ioc ((K - 1 : ℕ) : ℝ) (M : ℝ),
      -(deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) ≤ 4 * t ^ (-α) := fun t ht ↦ by
    have ht0 : 0 < t := hK1_pos.trans ht.1
    rw [Real.deriv_rpow_const', hc_sum]
    have hth := (Chebyshev.theta_le_log4_mul_x ht0.le).trans
      (mul_le_mul_of_nonneg_right log_four_le_two ht0.le)
    have hpow : t ^ (-α - 1) * t = t ^ (-α) := by
      conv_rhs => rw [show -α = (-α - 1) + 1 by ring]
      rw [Real.rpow_add ht0, Real.rpow_one]
    have hnonneg : 0 ≤ t ^ (-α - 1) := Real.rpow_nonneg ht0.le _
    calc -(-α * t ^ (-α - 1) * Chebyshev.theta t)
        = α * t ^ (-α - 1) * Chebyshev.theta t := by ring
      _ ≤ α * t ^ (-α - 1) * (2 * t) := mul_le_mul_of_nonneg_left hth (by positivity)
      _ = 2 * α * t ^ (-α) := by rw [← hpow]; ring
      _ ≤ 4 * t ^ (-α) := by gcongr; linarith
  have hint_bd : -∫ t in Set.Ioc ((K - 1 : ℕ) : ℝ) (M : ℝ),
      deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k ≤
      (4 / (α - 1)) * ((K - 1 : ℕ) : ℝ) ^ (1 - α) := by
    rw [← integral_neg]
    refine (setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc hpt).trans ?_
    rw [← intervalIntegral.integral_of_le hK1_le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by linarith, notMem_uIcc_of_lt hK1_pos hM_pos⟩)]
    have hpow_nn : 0 ≤ (M : ℝ) ^ (1 - α) := Real.rpow_nonneg hM_pos.le _
    rw [show 4 * (((M : ℝ) ^ (-α + 1) - ((K - 1 : ℕ) : ℝ) ^ (-α + 1)) / (-α + 1)) =
      (4 / (α - 1)) * (((K - 1 : ℕ) : ℝ) ^ (1 - α) - (M : ℝ) ^ (1 - α)) by
        rw [show -α + 1 = -(α - 1) by ring, show 1 - α = -(α - 1) by ring, div_neg, ← neg_div,
          neg_sub]; ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [hsub_sum, hab, sub_eq_add_neg]
  exact ((add_le_add (sub_le_self _ hK1_nn) hint_bd).trans (add_le_add_left hM_bd _)).trans_eq
    (by ring)

/-- Prime-power decomposition of `∑_{1 ≤ n ≤ M} Λ(n) / (n^s log n)`. -/
private lemma vonMangoldt_sum_eq_double_sum {M : ℕ} (s : ℂ) : (∑ n ∈ Finset.Icc 1 M,
      ((ArithmeticFunction.vonMangoldt n : ℂ) / ((n : ℂ) ^ s * (Real.log (n : ℝ) : ℂ)))) =
      ∑ p ∈ (Finset.Icc 1 M).filter Nat.Prime, ∑ k ∈ Finset.range (Nat.log p M),
        (1 / (((k + 1 : ℕ) : ℂ) * (p : ℂ) ^ (((k + 1 : ℕ) : ℂ) * s))) := by
  rw [Nat.sum_Icc_eq_sum_primesLE_sum_Icc_log (fun n hn ↦ by
    simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn]), Nat.primesLE_eq_filter_Icc_one]
  refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [Finset.mem_filter] at hp
  rw [Finset.range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc,
    show Finset.Ico 1 (Nat.log p M + 1) = Finset.Ico (0 + 1) (Nat.log p M + 1) by simp,
    ← Finset.sum_Ico_add' _ 0 (Nat.log p M) 1]
  have hlog_ne : (Real.log (p : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (by exact_mod_cast hp.2.one_lt)).ne'
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcpow : ((p ^ (k + 1) : ℕ) : ℂ) ^ s = (p : ℂ) ^ (((k + 1 : ℕ) : ℂ) * s) := by
    rw [Nat.cast_pow, Complex.natCast_cpow_natCast_mul]
  rw [ArithmeticFunction.vonMangoldt_apply_pow (by omega),
    ArithmeticFunction.vonMangoldt_apply_prime hp.2, hcpow,
    show Real.log ((p ^ (k + 1) : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * Real.log (p : ℝ) by
      rw [Nat.cast_pow, Real.log_pow],
    Complex.ofReal_mul, Complex.ofReal_natCast]; field_simp [hlog_ne]

/-- Tail bound for `-log(1 - p^(-s)) - ∑_{k < K} 1 / ((k+1) p^{(k+1)s})`. -/
private lemma norm_prime_eulerLog_tail_le {p K : ℕ} (hp : 2 ≤ p) {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖(-Complex.log (1 - (p : ℂ) ^ (-s))) -
        ∑ k ∈ Finset.range K, (1 / (((k + 1 : ℕ) : ℂ) * (p : ℂ) ^ (((k + 1 : ℕ) : ℂ) * s)))‖ ≤
      4 / (((K + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((K + 1 : ℕ) : ℝ) * s.re)) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hnorm : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
  have hp_rpow_le : (p : ℝ) ^ (-s.re) ≤ 3 / 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ p by omega))
      (by linarith : -s.re ≤ -(1 / 2 : ℝ))).trans
      ((Real.rpow_le_rpow_of_nonpos zero_lt_two (by exact_mod_cast hp : (2 : ℝ) ≤ p)
        (by norm_num)).trans (by
          rw [Real.rpow_neg zero_le_two, inv_le_comm₀ (by positivity) (by norm_num)]
          exact le_of_pow_le_pow_left₀ (n := 2) two_ne_zero (by positivity) (by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul zero_le_two]
            norm_num)))
  have hlt1 : ‖(p : ℂ) ^ (-s)‖ < 1 := by linarith
  have hsum_eq :
      ∑ k ∈ Finset.range K, (1 / (((k + 1 : ℕ) : ℂ) * (p : ℂ) ^ (((k + 1 : ℕ) : ℂ) * s))) =
      ∑ j ∈ Finset.Icc 1 K, ((p : ℂ) ^ (-s)) ^ j / (j : ℂ) := by
    rw [Finset.range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc,
      show Finset.Ico 1 (K + 1) = Finset.Ico (0 + 1) (K + 1) by simp,
      ← Finset.sum_Ico_add' _ 0 K 1]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.cpow_nat_mul (p : ℂ) (k + 1) (-s), mul_neg, Complex.cpow_neg,
      one_div, mul_inv, div_eq_mul_inv, mul_comm]
  rw [← clog_inv_one_sub_eq_neg_clog hlt1, hsum_eq]
  refine (Complex.norm_log_one_sub_inv_sub_sum_Icc_le K hlt1).trans ?_
  have hinv : (1 - ‖(p : ℂ) ^ (-s)‖)⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hpow : ‖(p : ℂ) ^ (-s)‖ ^ (K + 1) = ((p : ℝ) ^ (((K + 1 : ℕ) : ℝ) * s.re))⁻¹ := by
    rw [hnorm, ← Real.rpow_natCast ((p : ℝ) ^ (-s.re)), ← Real.rpow_mul hp_pos.le,
      show -s.re * ((K + 1 : ℕ) : ℝ) = -(((K + 1 : ℕ) : ℝ) * s.re) by ring, Real.rpow_neg hp_pos.le]
  rw [hpow]
  calc ((p : ℝ) ^ (((K + 1 : ℕ) : ℝ) * s.re))⁻¹ * (1 - ‖(p : ℂ) ^ (-s)‖)⁻¹ / ((K : ℝ) + 1)
      ≤ ((p : ℝ) ^ (((K + 1 : ℕ) : ℝ) * s.re))⁻¹ * 4 / ((K + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]; gcongr
    _ = 4 / (((K + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((K + 1 : ℕ) : ℝ) * s.re)) := by ring

/-- Prime-power tail conversion between the prime Euler-logarithm sum and the von Mangoldt sum:
for $Y \ge 4$, $\frac{1}{2} < \sigma \le 1$, and $t \in \mathbb{R}$,
$\left\|-\sum_{p \le Y} \log(1 - p^{-(\sigma + it)}) - \sum_{1 \le n \le Y}
  \frac{\Lambda(n)}{n^{\sigma + it} \log n}\right\| \ll
  \frac{Y^{\frac{1}{2} - \sigma}}{(2\sigma - 1)\log Y}$. -/
theorem exists_norm_sum_prime_eulerLog_sub_vonMangoldt_le : ∃ C : ℝ, 0 < C ∧ ∀ {Y σ : ℝ},
      4 ≤ Y → 1 / 2 < σ → σ ≤ 1 → ∀ t : ℝ,
      ‖(∑ p ∈ (Finset.Icc 1 (Nat.floor Y)).filter Nat.Prime,
          -Complex.log (1 - (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)))) -
        ∑ n ∈ Finset.Icc 1 (Nat.floor Y), ((ArithmeticFunction.vonMangoldt n : ℂ) /
            ((n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * (Real.log (n : ℝ) : ℂ)))‖ ≤
        C * (Y ^ (1 / 2 - σ) / ((2 * σ - 1) * Real.log Y)) := by
  refine ⟨72, by norm_num, fun {Y σ} hY hσ_lo hσ_hi t ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I; set M : ℕ := ⌊Y⌋₊
  set P : Finset ℕ := (Finset.Icc 1 M).filter Nat.Prime
  let b : ℕ → ℝ := fun p ↦
    4 / (((Nat.log p M + 1 : ℕ) : ℝ) * (p : ℝ) ^ (((Nat.log p M + 1 : ℕ) : ℝ) * σ))
  have hY_pos : 0 < Y := by linarith
  have hlogy_pos := Real.log_pos (by linarith : 1 < Y)
  have h2σ_pos : 0 < 2 * σ - 1 := by linarith
  have : 2 * σ - 1 ≤ 1 := by linarith
  rw [vonMangoldt_sum_eq_double_sum s, ← Finset.sum_sub_distrib]
  have hterm_all : ∀ p ∈ P, ‖(-Complex.log (1 - (p : ℂ) ^ (-s))) -
      ∑ k ∈ Finset.range (Nat.log p M),
        (1 / (((k + 1 : ℕ) : ℂ) * (p : ℂ) ^ (((k + 1 : ℕ) : ℂ) * s)))‖ ≤ b p := fun p hp ↦ by
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    simpa [s, b] using norm_prime_eulerLog_tail_le hp.2.two_le (s := s) (by simp [s]; linarith)
  have hsum1 : (∑ p ∈ P.filter (fun p ↦ p ^ 2 ≤ M), b p) ≤
      8 * (Y ^ (1 / 2 - σ) / ((2 * σ - 1) * Real.log Y)) := by
    have hterm1 : ∀ p ∈ P.filter (fun p ↦ p ^ 2 ≤ M),
        b p ≤ (4 * Y ^ (-σ) / Real.log Y) * Real.log (p : ℝ) := fun p hp ↦ by
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.1.2.pos
      have hgtY : Y < ((p ^ (Nat.log p M + 1) : ℕ) : ℝ) := by
        have h2 : ((M + 1 : ℕ) : ℝ) ≤ ((p ^ (Nat.log p M + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self hp.1.2.one_lt M)
        push_cast at h2 ⊢; linarith [Nat.lt_floor_add_one Y]
      have hlog_ge : Real.log Y ≤ ((Nat.log p M + 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
        simpa [Nat.cast_pow, Real.log_pow] using Real.log_le_log hY_pos hgtY.le
      have hpow_ge : Y ^ σ ≤ (p : ℝ) ^ (((Nat.log p M + 1 : ℕ) : ℝ) * σ) := by
        simpa [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le] using
          Real.rpow_le_rpow hY_pos.le hgtY.le (by linarith : 0 ≤ σ)
      have hYσ_pos := Real.rpow_pos_of_pos hY_pos σ
      have h1 : b p ≤ 4 * Real.log (p : ℝ) / (Real.log Y * Y ^ σ) := by
        dsimp [b]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul hlog_ge hpow_ge (by positivity) (by positivity))
          (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)
      exact h1.trans_eq (by rw [Real.rpow_neg hY_pos.le]; field_simp [hlogy_pos.ne', hYσ_pos.ne'])
    have htheta_sub : (∑ p ∈ P.filter (fun p ↦ p ^ 2 ≤ M), Real.log (p : ℝ)) ≤
        Chebyshev.theta (Real.sqrt Y) := by
      rw [Chebyshev.theta_eq_sum_Icc]; refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_)
        (fun p hp _ ↦ Real.log_nonneg (by rw [Finset.mem_filter] at hp; exact_mod_cast hp.2.one_le))
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hp
      rw [Finset.mem_filter, Finset.mem_Icc]; refine ⟨⟨Nat.zero_le p, Nat.le_floor ?_⟩, hp.1.2⟩
      rw [Real.le_sqrt (Nat.cast_nonneg p) hY_pos.le]
      have h1 : ((p ^ 2 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hp.2
      have h2 := Nat.floor_le hY_pos.le; push_cast at h1; nlinarith
    have htheta_bd : Chebyshev.theta (Real.sqrt Y) ≤ 2 * Y ^ (1 / 2 : ℝ) := by
      simpa [Real.sqrt_eq_rpow] using (Chebyshev.theta_le_log4_mul_x (Real.sqrt_nonneg Y)).trans
        (mul_le_mul_of_nonneg_right log_four_le_two (Real.sqrt_nonneg Y))
    have := Real.rpow_nonneg hY_pos.le (1 / 2 - σ)
    have hprod : (4 * Y ^ (-σ) / Real.log Y) * (2 * Y ^ (1 / 2 : ℝ)) =
        8 * (Y ^ (1 / 2 - σ) / Real.log Y) := by
      rw [show (4 * Y ^ (-σ) / Real.log Y) * (2 * Y ^ (1 / 2 : ℝ)) =
        8 * ((Y ^ (-σ) * Y ^ (1 / 2 : ℝ)) / Real.log Y) by ring,
        ← Real.rpow_add hY_pos, neg_add_eq_sub]
    refine ((Finset.sum_le_sum hterm1).trans_eq (Finset.mul_sum _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left (htheta_sub.trans htheta_bd) (by positivity)).trans
        (hprod.trans_le (by gcongr; nlinarith)))
  have hsum2 : (∑ p ∈ P.filter (fun p ↦ ¬p ^ 2 ≤ M), b p) ≤
      64 * (Y ^ (1 / 2 - σ) / ((2 * σ - 1) * Real.log Y)) := by
    have hterm2 : ∀ p ∈ P.filter (fun p ↦ ¬p ^ 2 ≤ M),
        b p ≤ (4 / Real.log Y) * (Real.log (p : ℝ) / (p : ℝ) ^ (2 * σ)) := fun p hp ↦ by
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp.1.2.pos
      have hK_eq : Nat.log p M = 1 := by
        have hgt : M < p ^ 2 := by omega
        rw [sq] at hgt; exact Nat.log_eq_one_iff.mpr ⟨hgt, hp.1.2.one_lt, hp.1.1.2⟩
      have hY_lt_p2 : Y < (p : ℝ) ^ 2 := by
        have h1 : ((M + 1 : ℕ) : ℝ) ≤ ((p ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast (show M + 1 ≤ p ^ 2 by omega)
        push_cast at h1; linarith [Nat.lt_floor_add_one Y]
      have hlog_ge : Real.log Y ≤ 2 * Real.log (p : ℝ) := by
        simpa [Real.log_pow] using Real.log_le_log hY_pos hY_lt_p2.le
      dsimp [b]; rw [hK_eq]; push_cast
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog_ge (by positivity))
        (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)
    let K₀ : ℕ := ⌊Real.sqrt Y⌋₊ + 1; have hK₀ : K₀ = ⌊Real.sqrt Y⌋₊ + 1 := rfl
    have hK₀_ge2 : 2 ≤ K₀ := by
      have : 2 ≤ ⌊Real.sqrt Y⌋₊ :=
        Nat.le_floor (by rw [Real.le_sqrt (by norm_num) hY_pos.le]; norm_num; linarith)
      rw [hK₀]; omega
    have hsub_K₀ :
        P.filter (fun p ↦ ¬p ^ 2 ≤ M) ⊆ (Finset.Icc K₀ M).filter Nat.Prime := fun p hp ↦ by
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc] at hp
      rw [Finset.mem_filter, Finset.mem_Icc]; refine ⟨⟨?_, hp.1.1.2⟩, hp.1.2⟩
      by_contra hlt; push Not at hlt; rw [hK₀] at hlt
      have h := mul_self_le_mul_self (Nat.cast_nonneg p)
        ((Nat.le_floor_iff (n := p) (Real.sqrt_nonneg Y)).mp (by omega))
      rw [Real.mul_self_sqrt hY_pos.le, ← sq] at h
      exact hp.2 ((Nat.le_floor_iff hY_pos.le).mpr (by rw [Nat.cast_pow]; exact h))
    have hK₀_pow : ((K₀ - 1 : ℕ) : ℝ) ^ (1 - 2 * σ) ≤ 2 * Y ^ (1 / 2 - σ) := by
      rw [show ((K₀ - 1 : ℕ) : ℝ) = (⌊Real.sqrt Y⌋₊ : ℝ) by rw [hK₀]; simp, Real.sqrt_eq_rpow]
      have h1 : 2 ≤ Real.sqrt Y := by rw [Real.le_sqrt (by norm_num) hY_pos.le]; norm_num; linarith
      have h2 := Nat.lt_floor_add_one (Real.sqrt Y); rw [Real.sqrt_eq_rpow] at h1 h2
      have h3 := Real.rpow_le_rpow_of_nonpos
        (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ))
        (by linarith : (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) ≤ (⌊Y ^ (1 / 2 : ℝ)⌋₊ : ℝ))
        (by linarith : 1 - 2 * σ ≤ 0)
      have h4 : (1 / 2 : ℝ) ^ (1 - 2 * σ) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 1 / 2)
          (by norm_num) (by linarith : (-1 : ℝ) ≤ 1 - 2 * σ)).trans_eq
          (by rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num)
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hY_pos.le _),
        ← Real.rpow_mul hY_pos.le, show (1 / 2 : ℝ) * (1 - 2 * σ) = 1 / 2 - σ by ring] at h3
      have := Real.rpow_nonneg hY_pos.le (1 / 2 - σ)
      have := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (1 - 2 * σ)
      nlinarith
    have habel' : (∑ p ∈ (Finset.Icc K₀ M).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ^ (2 * σ)) ≤
        (8 / (2 * σ - 1)) * (2 * Y ^ (1 / 2 - σ)) :=
      (abel_sum_prime_log_rpow_neg_le hK₀_ge2 (M := M) (α := 2 * σ) (by linarith)
        (by linarith)).trans (mul_le_mul_of_nonneg_left hK₀_pow (by positivity))
    refine (((Finset.sum_le_sum hterm2).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_K₀
      fun p hp _ ↦ mul_nonneg (by positivity) (div_nonneg
        (Real.log_nonneg (by rw [Finset.mem_filter] at hp; exact_mod_cast hp.2.one_le))
        (Real.rpow_nonneg (Nat.cast_nonneg p) _)))).trans_eq (Finset.mul_sum _ _ _).symm).trans
      ((mul_le_mul_of_nonneg_left habel' (by positivity)).trans_eq
        (by field_simp [hlogy_pos.ne', h2σ_pos.ne']; ring))
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm_all)).trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not P (fun p ↦ p ^ 2 ≤ M) _]; linarith

/-- Fixed-abscissa corollary of `exists_norm_sum_prime_eulerLog_sub_vonMangoldt_le` for
$\sigma_1 \le \sigma \le 1$ with fixed $\sigma_1 > \frac{1}{2}$. -/
theorem exists_norm_sum_prime_eulerLog_sub_vonMangoldt_le_of_le {σ₁ : ℝ} (hσ₁ : 1 / 2 < σ₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y σ : ℝ}, 4 ≤ Y → σ₁ ≤ σ → σ ≤ 1 → ∀ t : ℝ,
      ‖(∑ p ∈ (Finset.Icc 1 (Nat.floor Y)).filter Nat.Prime,
          -Complex.log (1 - (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)))) -
        ∑ n ∈ Finset.Icc 1 (Nat.floor Y), ((ArithmeticFunction.vonMangoldt n : ℂ) /
            ((n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * (Real.log (n : ℝ) : ℂ)))‖ ≤
        C * (Y ^ (1 / 2 - σ) / Real.log Y) := by
  obtain ⟨C₀, hC₀, hbase⟩ := exists_norm_sum_prime_eulerLog_sub_vonMangoldt_le
  refine ⟨C₀ / (2 * σ₁ - 1), div_pos hC₀ (by linarith), fun {Y σ} hY hσ_lo hσ_hi t ↦ ?_⟩
  have := Real.log_pos (by linarith : 1 < Y); have : 0 < 2 * σ₁ - 1 := by linarith
  have hinv : (2 * σ - 1)⁻¹ ≤ (2 * σ₁ - 1)⁻¹ := inv_anti₀ (by linarith) (by linarith)
  refine (hbase hY (by linarith) hσ_hi t).trans ?_
  rw [show C₀ * (Y ^ (1 / 2 - σ) / ((2 * σ - 1) * Real.log Y)) =
      (C₀ * (Y ^ (1 / 2 - σ) / Real.log Y)) * (2 * σ - 1)⁻¹ by field_simp,
    show (C₀ / (2 * σ₁ - 1)) * (Y ^ (1 / 2 - σ) / Real.log Y) =
      (C₀ * (Y ^ (1 / 2 - σ) / Real.log Y)) * (2 * σ₁ - 1)⁻¹ by field_simp]
  exact mul_le_mul_of_nonneg_left hinv (by positivity)

/-! ### 4. Conditional Short Dirichlet Polynomial Approximation under RH (Lemma 2.2) -/

/-- Conditional short Dirichlet polynomial approximation for `riemannZetaLog`: assuming the
Riemann Hypothesis, for fixed $\frac{1}{2} < \sigma_1 < 1$, $A > 0$, $\widetilde{T} > 10$, and
$Y = (\log T)^A$,
$\mathcal{L}_\zeta(\sigma + it) = -\sum_{p \le Y} \log(1 - p^{-(\sigma + it)})
  + O((\log T)^{1 + A(\frac{1}{2} - \sigma_1)} (\log \log T)^2)$
uniformly for $\sigma_1 \le \sigma \le 1$ and $T - 1 \le t - \widetilde{T} \le 2T + 1$ as
$T \to \infty$. -/
theorem exists_riemannZetaLog_shortDirichletPoly_of_rh : RiemannHypothesis →
    ∀ {σ₁ A Ttilde : ℝ}, 1 / 2 < σ₁ → σ₁ < 1 → 0 < A → 10 < Ttilde →
    ∃ C T₀ : ℝ, 0 < C ∧ Real.exp 10 ≤ T₀ ∧
    ∀ {T σ t : ℝ}, T₀ ≤ T → σ₁ ≤ σ → σ ≤ 1 → T - 1 ≤ t - Ttilde → t - Ttilde ≤ 2 * T + 1 →
      let Y := (Real.log T) ^ A;
      ‖riemannZetaLog ((σ : ℂ) + (t : ℂ) * I) -
        ∑ p ∈ (Finset.Icc 1 (Nat.floor Y)).filter Nat.Prime,
          -Complex.log (1 - (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)))‖ ≤
        C * (Real.log T) ^ (1 + A * (1 / 2 - σ₁)) * (Real.log (Real.log T)) ^ 2 := by
  intro hRH σ₁ A Ttilde hσ₁_lo hσ₁_hi hA hTt
  obtain ⟨C₁, hC₁, hGS⟩ := exists_norm_riemannZetaLog_sub_vonMangoldt_sum_le
  obtain ⟨C₂, hC₂, htail⟩ := exists_norm_sum_prime_eulerLog_sub_vonMangoldt_le_of_le hσ₁_lo
  let m : ℕ := 2 * ⌈A⌉₊ + 2
  let B₀ : ℝ := max 10 (max ((4 : ℝ) ^ A⁻¹) (Real.exp (2 / (A * (σ₁ - 1 / 2)))))
  let T₀ : ℝ := max (Real.exp B₀) (max ((m : ℝ) ^ m) (4 + Ttilde))
  refine ⟨6 * C₁ * A ^ 2 + C₂ + 1, T₀, by positivity,
    (Real.exp_le_exp.mpr (le_max_left _ _)).trans (le_max_left _ _),
    fun {T σ t} hT hσ_lo hσ_hi ht_lo ht_hi ↦ ?_⟩
  dsimp only
  set Y : ℝ := (Real.log T) ^ A
  have hB₀_le : B₀ ≤ Real.log T := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos B₀)
    ((le_max_left _ _).trans hT))).mpr ((le_max_left _ _).trans hT)
  have := (le_max_left _ _).trans hB₀_le
  have hT_pos : 0 < T := lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans hT)
  have hT1 : 1 ≤ T := by linarith [Real.log_le_sub_one_of_pos hT_pos]
  have hY4 : 4 ≤ Y := (by rw [← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hA.ne',
    Real.rpow_one] : (4 : ℝ) = ((4 : ℝ) ^ A⁻¹) ^ A).trans_le (Real.rpow_le_rpow (by positivity)
      (((le_max_left _ _).trans (le_max_right _ _)).trans hB₀_le) hA.le)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by dsimp [m]; positivity
  have hm_ge_2A : 2 * A ≤ (m : ℝ) := by have := Nat.le_ceil A; dsimp [m]; push_cast; linarith
  have hY_le_T : Y ≤ T := by
    have hm_le : (m : ℝ) ≤ T ^ ((m : ℝ)⁻¹) := by
      simpa [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m),
        mul_inv_cancel₀ hm_pos.ne'] using Real.rpow_le_rpow (by positivity)
        (((le_max_left _ _).trans (le_max_right _ _)).trans hT) (inv_nonneg.mpr hm_pos.le)
    have := Real.log_le_self (Real.rpow_nonneg hT_pos.le ((m : ℝ)⁻¹))
    have := Real.log_nonneg (Real.one_le_rpow hT1 (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹))
    have hlogT_le : Real.log T ≤ T ^ ((2 : ℝ) / (m : ℝ)) := by
      have h1 : Real.log T ≤ (m : ℝ) * T ^ ((m : ℝ)⁻¹) := by
        rw [show Real.log T = (m : ℝ) * Real.log (T ^ ((m : ℝ)⁻¹)) by
          rw [Real.log_rpow hT_pos]; field_simp [hm_pos.ne']]; gcongr
      refine h1.trans ((mul_le_mul_of_nonneg_right hm_le (by positivity)).trans_eq ?_)
      rw [← Real.rpow_add hT_pos]; congr 1; ring
    exact (Real.rpow_le_rpow (by positivity) hlogT_le hA.le).trans
      ((by rw [← Real.rpow_mul hT_pos.le]; congr 1; ring :
        (T ^ ((2 : ℝ) / (m : ℝ))) ^ A = T ^ (2 * A / (m : ℝ))).trans_le
        ((Real.rpow_le_rpow_of_exponent_le hT1 ((div_le_one hm_pos).mpr hm_ge_2A)).trans_eq
          (Real.rpow_one T)))
  have ht_pos : 0 < t := by linarith
  have hlogt_le : Real.log |t| ≤ 2 * Real.log T := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
    exact (Real.log_le_log (abs_pos.mpr ht_pos.ne')
      (by rw [abs_of_pos ht_pos]; nlinarith : |t| ≤ T ^ 2)).trans_eq
      (by rw [Real.log_pow]; norm_num)
  have hlogY_eq : Real.log Y = A * Real.log (Real.log T) := Real.log_rpow (by linarith) A
  have hlogY_ge : 2 / (σ₁ - 1 / 2) ≤ Real.log Y := by
    have hl := (Real.le_log_iff_exp_le (by linarith : 0 < Real.log T)).mpr
      (((le_max_right _ _).trans (le_max_right _ _)).trans hB₀_le)
    rw [hlogY_eq, div_le_iff₀ (by linarith)]; rw [div_le_iff₀ (by positivity)] at hl; linarith
  have hlogY_pos : 0 < Real.log Y := lt_of_lt_of_le (by positivity) hlogY_ge
  have := one_le_log_of_three_le (by linarith : 3 ≤ Real.log T)
  have hσ₁'_eq : min (1 / 2 + (Real.log Y)⁻¹) ((σ + 1 / 2) / 2) = 1 / 2 + (Real.log Y)⁻¹ := by
    refine min_eq_left ?_; have : ((σ₁ - 1 / 2) / 2)⁻¹ = 2 / (σ₁ - 1 / 2) := by
      field_simp [(by linarith : σ₁ - 1 / 2 ≠ 0)]
    have : (Real.log Y)⁻¹ ≤ (σ₁ - 1 / 2) / 2 := by
      rw [inv_le_comm₀ hlogY_pos (by positivity)]; linarith
    linarith
  have hgs := hGS (by linarith : 2 ≤ Y) (by rw [abs_of_pos ht_pos]; linarith) (le_refl _)
    (by norm_num) (fun z hz _ hzim ↦ (riemannHypothesis_iff_ne_zero_of_half_lt_re.mp hRH) z hz
      (fun h ↦ by
        have hzim0 : z.im = 0 := by simpa using congrArg Complex.im h
        rw [hzim0, zero_sub, abs_neg, abs_of_pos ht_pos] at hzim; linarith))
    (by linarith) hσ_hi
  dsimp only at hgs; rw [hσ₁'_eq] at hgs
  have hY_mono : Y ^ (1 / 2 - σ) ≤ (Real.log T) ^ (A * (1 / 2 - σ₁)) :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Y)
      (by linarith : 1 / 2 - σ ≤ 1 / 2 - σ₁)).trans_eq
      (by dsimp [Y]; rw [← Real.rpow_mul (by positivity)])
  have hlogT_split : (Real.log T) ^ (1 + A * (1 / 2 - σ₁)) =
      Real.log T * (Real.log T) ^ (A * (1 / 2 - σ₁)) := by
    rw [Real.rpow_add (by linarith), Real.rpow_one]
  have hgs_bd : C₁ * (Real.log |t| / (1 / 2 + (Real.log Y)⁻¹ - 1 / 2) ^ 2) *
      Y ^ (1 / 2 + (Real.log Y)⁻¹ - σ) ≤
      6 * C₁ * A ^ 2 * (Real.log T) ^ (1 + A * (1 / 2 - σ₁)) * (Real.log (Real.log T)) ^ 2 := by
    rw [show 1 / 2 + (Real.log Y)⁻¹ - 1 / 2 = (Real.log Y)⁻¹ by ring,
      show 1 / 2 + (Real.log Y)⁻¹ - σ = (Real.log Y)⁻¹ + (1 / 2 - σ) by ring,
      Real.rpow_add (by linarith), Real.rpow_def_of_pos (by linarith),
      mul_inv_cancel₀ hlogY_pos.ne', inv_pow, div_inv_eq_mul, hlogY_eq, hlogT_split]
    have : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    exact (by gcongr : C₁ * (Real.log |t| * (A * Real.log (Real.log T)) ^ 2) *
      (Real.exp 1 * Y ^ (1 / 2 - σ)) ≤
      C₁ * ((2 * Real.log T) * (A * Real.log (Real.log T)) ^ 2) *
        (3 * (Real.log T) ^ (A * (1 / 2 - σ₁)))).trans_eq (by ring)
  have htl := htail hY4 (by linarith) hσ_hi t
  have := one_le_log_of_three_le (by linarith : 3 ≤ Y)
  have hlogT_sq : 1 ≤ Real.log T * (Real.log (Real.log T)) ^ 2 := by nlinarith
  have hrpow_nn : 0 ≤ (Real.log T) ^ (A * (1 / 2 - σ₁)) := Real.rpow_nonneg (by linarith) _
  have htl_bd : C₂ * (Y ^ (1 / 2 - σ) / Real.log Y) ≤
      C₂ * (Real.log T) ^ (1 + A * (1 / 2 - σ₁)) * (Real.log (Real.log T)) ^ 2 := by
    have h1 : C₂ * (Y ^ (1 / 2 - σ) / Real.log Y) ≤ C₂ * (Real.log T) ^ (A * (1 / 2 - σ₁)) := by
      simpa [div_one] using (by gcongr : C₂ * (Y ^ (1 / 2 - σ) / Real.log Y) ≤
        C₂ * ((Real.log T) ^ (A * (1 / 2 - σ₁)) / 1))
    refine h1.trans ?_; rw [hlogT_split]
    exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hrpow_nn hlogT_sq) hC₂.le).trans_eq
      (by ring)
  set S_vm : ℂ := ∑ n ∈ Finset.Icc 1 (Nat.floor Y), ((ArithmeticFunction.vonMangoldt n : ℂ) /
      ((n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) * (Real.log (n : ℝ) : ℂ)))
  set S_pr : ℂ := ∑ p ∈ (Finset.Icc 1 (Nat.floor Y)).filter Nat.Prime,
    -Complex.log (1 - (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)))
  have htri : ‖riemannZetaLog ((σ : ℂ) + (t : ℂ) * I) - S_pr‖ ≤
      ‖riemannZetaLog ((σ : ℂ) + (t : ℂ) * I) - S_vm‖ + ‖S_pr - S_vm‖ := by
    rw [← norm_neg (S_pr - S_vm)]; simpa [sub_eq_add_neg, add_assoc] using
      norm_add_le (riemannZetaLog ((σ : ℂ) + (t : ℂ) * I) - S_vm) (S_vm - S_pr)
  have := mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ Real.log T) (1 + A * (1 / 2 - σ₁)))
    (sq_nonneg (Real.log (Real.log T)))
  nlinarith

/-- Conditional short Dirichlet polynomial approximation for `riemannZetaLog`
(**Lemma 2.2**, `\label{lem:shortDirichletpoly}`) under explicit `(hRH : RiemannHypothesis)` and
standard Lean axioms. -/
theorem exists_riemannZetaLog_shortDirichletPoly
    (hRH : RiemannHypothesis)
    {σ₁ A Ttilde : ℝ} (hσ₁_lo : 1 / 2 < σ₁) (hσ₁_hi : σ₁ < 1) (hA : 0 < A) (hTt : 10 < Ttilde) :
    ∃ C T₀ : ℝ, 0 < C ∧ Real.exp 10 ≤ T₀ ∧
    ∀ {T σ t : ℝ}, T₀ ≤ T → σ₁ ≤ σ → σ ≤ 1 → T - 1 ≤ t - Ttilde → t - Ttilde ≤ 2 * T + 1 →
      let Y := (Real.log T) ^ A;
      ‖riemannZetaLog ((σ : ℂ) + (t : ℂ) * I) -
        ∑ p ∈ (Finset.Icc 1 (Nat.floor Y)).filter Nat.Prime,
          -Complex.log (1 - (p : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I)))‖ ≤
        C * (Real.log T) ^ (1 + A * (1 / 2 - σ₁)) * (Real.log (Real.log T)) ^ 2 :=
  exists_riemannZetaLog_shortDirichletPoly_of_rh hRH hσ₁_lo hσ₁_hi hA hTt

end Papers.arxiv_2502_15364

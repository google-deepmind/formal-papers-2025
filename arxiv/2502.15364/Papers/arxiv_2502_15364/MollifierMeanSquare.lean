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
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroDetection
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletMeanValue
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DivisorMeanValue
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFourthMoment
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Hadamard

/-!
# Upper Half-Plane Zero Counting and Mollified Zeta Mean-Square Bounds

This module defines the open upper-half-plane zero-counting function `zetaZeroCountUpper` and
establishes vertical-line mean-square bounds for the mollified Riemann zeta function
$\psi_X(z) = \frac{z - 1}{z + 1}(\zeta(z) M_X(z) - 1)$ across the strip
$\frac{1}{2} \le \mathrm{Re}(z) \le \frac{3}{2}$:

* **Open upper-half-plane zero count (`zetaZerosUpperOpen`, `zetaZeroCountUpper`)**: zeros
  $\rho = \beta + i\gamma$ of $\zeta(s)$ with $\beta > \sigma$ and $0 < \gamma < T$, weighted by
  analytic multiplicity, together with monotonicity and comparison bounds against
  `RiemannZeta.zetaZeroCount`.
* **Vertical-line mean-square bounds (`exists_integral_norm_mollifiedPsi_three_halves_sq_le`,
  `exists_integral_norm_mollifiedPsi_half_sq_le`)**: $L^2$ bounds on $\mathrm{Re}(z) = \frac{3}{2}$
  and $\mathrm{Re}(z) = \frac{1}{2}$ via Dirichlet-polynomial mean values and Ingham's fourth
  moment.
* **Hadamard three-lines strip bound (`exists_integral_norm_mollifiedPsi_strip_sq_le`)**:
  uniform interpolation $\int_{10}^T \|\psi_X(\sigma + i t)\|^2\,\mathrm{d}t \ll
  T^{3/2 - \sigma}(\log T)^4$ for $\frac{1}{2} \le \sigma \le \frac{3}{2}$ and
  $X = \lfloor T^{1/2} \rfloor$.

## Main declarations

* `zetaZerosUpperOpen`, `mem_zetaZerosUpperOpen`, `zetaZeroCountUpper`,
  `card_zetaZerosUpperOpen_le_zetaZeroCountUpper`, `zetaZeroCountUpper_le_zetaZeroCount`
* `mollifiedPsi`, `mollifiedPsi_def`, `analyticAt_mollifiedPsi`, `mollifiedPsi_eq_mul_of_ne`,
  `norm_zeta_mul_mollifier_sub_one_sq_le`, `norm_tsum_mollifierConv_tail_le`
* `exists_integral_norm_mollifiedPsi_three_halves_sq_le`,
  `exists_integral_norm_mollifiedPsi_half_sq_le`,
  `exists_integral_norm_mollifiedPsi_strip_sq_le`

## Source correspondence

* `main.tex`, Section 1 (`\eqref{eqn:zerodensity}`, lines 95–99):
  `zetaZerosUpperOpen` and `zetaZeroCountUpper`.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology Interval

namespace Papers.arxiv_2502_15364

open RiemannZeta PaperLib.RiemannZeta

/-! ### 1. Exact Upper Half-Plane Zero-Counting Function $N(\sigma, T)$ -/

/-- Finite set of distinct zeros $\rho = \beta + i\gamma$ of $\zeta(s)$ in the open upper-half-plane
region $\beta > \sigma$ and $0 < \gamma < T$. -/
@[expose] noncomputable def zetaZerosUpperOpen (σ T : ℝ) : Finset ℂ :=
  (zetaZerosInBox σ T).filter fun ρ ↦ σ < ρ.re ∧ 0 < ρ.im ∧ ρ.im < T

/-- Definitional expansion of `zetaZerosUpperOpen`. -/
theorem zetaZerosUpperOpen_def (σ T : ℝ) :
    zetaZerosUpperOpen σ T =
      (zetaZerosInBox σ T).filter fun ρ ↦ σ < ρ.re ∧ 0 < ρ.im ∧ ρ.im < T := rfl

/-- Membership characterization for `zetaZerosUpperOpen`. -/
@[simp, grind =]
theorem mem_zetaZerosUpperOpen {σ T : ℝ} {ρ : ℂ} :
    ρ ∈ zetaZerosUpperOpen σ T ↔
      riemannZeta ρ = 0 ∧ σ < ρ.re ∧ 0 < ρ.im ∧ ρ.im < T := by
  rw [zetaZerosUpperOpen_def, Finset.mem_filter, mem_zetaZerosInBox]
  refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hζ, hσ, him0, himT⟩ ↦ ⟨⟨hζ, hσ.le, ?_, ?_⟩, hσ, him0, himT⟩⟩
  · by_contra hgt; exact riemannZeta_ne_zero_of_one_le_re (le_of_not_ge hgt) hζ
  · exact abs_le.mpr ⟨by linarith, himT.le⟩

/-- Zero-counting function $N(\sigma, T)$ counting zeros $\rho = \beta + i\gamma$ of $\zeta(s)$ with
$\beta > \sigma$ and $0 < \gamma < T$, weighted by analytic multiplicity. -/
@[expose] noncomputable def zetaZeroCountUpper (σ T : ℝ) : ℕ :=
  ∑ ρ ∈ zetaZerosUpperOpen σ T, zetaZeroOrder ρ

/-- Definitional expansion of `zetaZeroCountUpper`. -/
theorem zetaZeroCountUpper_def (σ T : ℝ) :
    zetaZeroCountUpper σ T = ∑ ρ ∈ zetaZerosUpperOpen σ T, zetaZeroOrder ρ := rfl

/-- Distinct open upper-half-plane zeros are bounded by the multiplicity-weighted count. -/
theorem card_zetaZerosUpperOpen_le_zetaZeroCountUpper (σ T : ℝ) :
    (zetaZerosUpperOpen σ T).card ≤ zetaZeroCountUpper σ T := by
  rw [zetaZeroCountUpper_def, Finset.card_eq_sum_ones]; refine Finset.sum_le_sum fun ρ hρ ↦ ?_
  obtain ⟨hζ, _, him0, _⟩ := mem_zetaZerosUpperOpen.mp hρ
  exact zetaZeroOrder_pos_of_eq_zero hζ (fun h ↦ by rw [h, one_im] at him0; linarith)

/-- `zetaZeroCountUpper σ T` is bounded by the symmetric closed-box count `zetaZeroCount σ T`. -/
theorem zetaZeroCountUpper_le_zetaZeroCount (σ T : ℝ) :
    zetaZeroCountUpper σ T ≤ zetaZeroCount σ T :=
  Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Combined comparison `(zetaZerosUpperOpen σ T).card ≤ zetaZeroCountUpper σ T` and
`zetaZeroCountUpper σ T ≤ zetaZeroCount σ T`. -/
theorem card_zetaZerosUpperOpen_le_and_zetaZeroCountUpper_le (σ T : ℝ) :
    (zetaZerosUpperOpen σ T).card ≤ zetaZeroCountUpper σ T ∧
      zetaZeroCountUpper σ T ≤ zetaZeroCount σ T :=
  ⟨card_zetaZerosUpperOpen_le_zetaZeroCountUpper σ T, zetaZeroCountUpper_le_zetaZeroCount σ T⟩

/-- `zetaZeroCountUpper σ T` vanishes whenever $T \le 0$. -/
@[simp]
theorem zetaZeroCountUpper_eq_zero_of_nonpos (σ : ℝ) {T : ℝ} (hT : T ≤ 0) :
    zetaZeroCountUpper σ T = 0 := by
  rw [zetaZeroCountUpper_def]; refine Finset.sum_eq_zero fun ρ hρ ↦ ?_
  obtain ⟨_, _, him0, himT⟩ := mem_zetaZerosUpperOpen.mp hρ; linarith

/-- `zetaZeroCountUpper σ T` is monotone in $T$. -/
theorem zetaZeroCountUpper_mono_right {σ T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    zetaZeroCountUpper σ T₁ ≤ zetaZeroCountUpper σ T₂ := by
  refine Finset.sum_le_sum_of_subset fun ρ hρ ↦ ?_
  obtain ⟨hζ, hσ, him0, himT⟩ := mem_zetaZerosUpperOpen.mp hρ
  exact mem_zetaZerosUpperOpen.mpr ⟨hζ, hσ, him0, himT.trans_le hT⟩

/-- `zetaZeroCountUpper σ T` is antitone in $\sigma$. -/
theorem zetaZeroCountUpper_anti_left {σ₁ σ₂ T : ℝ} (hσ : σ₁ ≤ σ₂) :
    zetaZeroCountUpper σ₂ T ≤ zetaZeroCountUpper σ₁ T := by
  refine Finset.sum_le_sum_of_subset fun ρ hρ ↦ ?_
  obtain ⟨hζ, hσ₂, him0, himT⟩ := mem_zetaZerosUpperOpen.mp hρ
  exact mem_zetaZerosUpperOpen.mpr ⟨hζ, hσ.trans_lt hσ₂, him0, himT⟩

/-! ### 2. Mollified Zeta Function and Vertical-Line Mean-Square Bounds -/

/-- Auxiliary mollified function $\psi_X(z) = (\zeta_1(z) M_X(z) - (z - 1)) / (z + 1)$. -/
@[expose] noncomputable def mollifiedPsi (X : ℕ) (z : ℂ) : ℂ :=
  (riemannZeta₁ z * mollifierDirichlet X z - (z - 1)) / (z + 1)

/-- Definitional expansion of `mollifiedPsi`. -/
theorem mollifiedPsi_def (X : ℕ) (z : ℂ) :
    mollifiedPsi X z = (riemannZeta₁ z * mollifierDirichlet X z - (z - 1)) / (z + 1) := rfl

private lemma analyticAt_mollifierDirichlet (X : ℕ) (z : ℂ) :
    AnalyticAt ℂ (mollifierDirichlet X) z := by
  have heq : mollifierDirichlet X = fun w : ℂ ↦
      ∑ m ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius m : ℂ) *
        Complex.exp (-w * (Real.log m : ℂ)) := by
    ext w; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1; congr 1
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)), ← Complex.ofReal_natCast,
      ← Complex.ofReal_log (Nat.cast_nonneg m), mul_comm]
  rw [heq]; have hdiff : Differentiable ℂ (fun w : ℂ ↦
      ∑ m ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius m : ℂ) *
        Complex.exp (-w * (Real.log m : ℂ))) :=
    fun w ↦ DifferentiableAt.fun_sum fun m _ ↦
      (Complex.differentiableAt_exp.comp w (differentiableAt_id.neg.mul_const _)).const_mul _
  exact hdiff.analyticAt z

/-- `mollifiedPsi X` is analytic at every complex point `z ≠ -1`. -/
theorem analyticAt_mollifiedPsi (X : ℕ) {z : ℂ} (hz : z ≠ -1) :
    AnalyticAt ℂ (mollifiedPsi X) z := by
  have hnum : AnalyticAt ℂ (fun w ↦ riemannZeta₁ w * mollifierDirichlet X w - (w - 1)) z :=
    ((analyticAt_riemannZeta₁ z).mul (analyticAt_mollifierDirichlet X z)).sub
      ((differentiable_id.sub_const (1 : ℂ)).analyticAt z)
  exact hnum.div ((differentiable_id.add_const (1 : ℂ)).analyticAt z)
    (fun h ↦ hz (eq_neg_of_add_eq_zero_left h))

/-- Away from $z = 1$, $\psi_X(z) = \frac{z - 1}{z + 1}(\zeta(z) M_X(z) - 1)$. -/
theorem mollifiedPsi_eq_mul_of_ne (X : ℕ) {z : ℂ} (hz1 : z ≠ 1) :
    mollifiedPsi X z = ((z - 1) / (z + 1)) * (riemannZeta z * mollifierDirichlet X z - 1) := by
  rw [mollifiedPsi_def, riemannZeta_eq_inv_sub_mul hz1]; field_simp [sub_ne_zero.mpr hz1]

private lemma norm_mollifiedPsi_le_norm_sub_one (X : ℕ) {z : ℂ} (hz : 0 ≤ z.re)
    (hz1 : z ≠ 1) : ‖mollifiedPsi X z‖ ≤ ‖riemannZeta z * mollifierDirichlet X z - 1‖ := by
  have hnem1 : z ≠ -1 := fun h ↦ by rw [h, neg_re, one_re] at hz; linarith
  rw [mollifiedPsi_eq_mul_of_ne X hz1, norm_mul]; have hfac : ‖(z - 1) / (z + 1)‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr (fun h ↦ hnem1 (eq_neg_of_add_eq_zero_left h)))]
    have hsq : ‖z - 1‖ ^ 2 ≤ ‖z + 1‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp; nlinarith
    nlinarith [norm_nonneg (z - 1), norm_nonneg (z + 1)]
  exact mul_le_of_le_one_left (norm_nonneg _) hfac

/-- Pointwise comparison $\|\zeta(z) M_X(z) - 1\|^2 \le 2 \|\psi_X(z)\|^2$ for
$\mathrm{Im}(z) \ge 8$. -/
theorem norm_zeta_mul_mollifier_sub_one_sq_le (X : ℕ) {z : ℂ} (him8 : 8 ≤ z.im) :
    ‖riemannZeta z * mollifierDirichlet X z - 1‖ ^ 2 ≤ 2 * ‖mollifiedPsi X z‖ ^ 2 := by
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, one_im] at him8; linarith
  have hzm1 : z ≠ -1 := fun h ↦ by rw [h, neg_im, one_im, neg_zero] at him8; linarith
  have hzm1_ne : z + 1 ≠ 0 := fun h ↦ hzm1 (eq_neg_of_add_eq_zero_left h)
  have hid : riemannZeta z * mollifierDirichlet X z - 1 =
      ((z + 1) / (z - 1)) * mollifiedPsi X z := by
    rw [mollifiedPsi_eq_mul_of_ne X hz1, ← mul_assoc,
      div_mul_div_cancel₀ (sub_ne_zero.mpr hz1), div_self hzm1_ne, one_mul]
  have hrat : ‖(z + 1) / (z - 1)‖ ^ 2 ≤ 2 := by
    rw [norm_div, div_pow, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, add_zero, sub_re, sub_im, sub_zero]
    have hden : 0 < (z.re - 1) * (z.re - 1) + z.im * z.im := by
      nlinarith [sq_nonneg (z.re - 1)]
    rw [div_le_iff₀ hden]; nlinarith [sq_nonneg (z.re - 3)]
  rw [hid, norm_mul, mul_pow]; exact mul_le_mul_of_nonneg_right hrat (sq_nonneg _)

/-- Dyadic tail bound for the Dirichlet series of `mollifierConv X` on
$\mathrm{Re}(s) \ge \frac{3}{2}$ beyond any cutoff $N \ge 2$. -/
theorem norm_tsum_mollifierConv_tail_le (X : ℕ) {N : ℕ} (hN : 2 ≤ N)
    {s : ℂ} (hs : 3 / 2 ≤ s.re) :
    Summable (fun k : ℕ ↦ LSeries.term (mollifierConv X) s (N + 1 + k)) ∧
      ‖∑' k : ℕ, LSeries.term (mollifierConv X) s (N + 1 + k)‖ ≤
        200 * (N : ℝ) ^ (1 - s.re) * (1 + Real.log N) := by
  obtain ⟨hLsum, _⟩ := LSeries_mollifierConv_eq X (by linarith : 1 < s.re)
  have hsub_sum : Summable (fun k : ℕ ↦ LSeries.term (mollifierConv X) s (N + 1 + k)) :=
    ((summable_nat_add_iff (N + 1)).mpr hLsum).congr fun k ↦ by rw [add_comm (N + 1) k]
  have hterm_le : ∀ n : ℕ, 1 ≤ n →
      ‖LSeries.term (mollifierConv X) s n‖ ≤ (divCount n : ℝ) * (n : ℝ) ^ (-s.re) := by
    intro n hn1; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1; have hn_ne : n ≠ 0 := by omega
    simp only [LSeries.term, hn_ne, ↓reduceIte, norm_div]
    rw [div_eq_mul_inv, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
      ← Real.rpow_neg hn_pos.le]
    have hconv : ‖mollifierConv X n‖ ≤ (divCount n : ℝ) := by
      have h := norm_mollifierConv_le_iterDivCount X n
      rw [iterDivCount_two_eq_card_divisors] at h; exact h
    exact mul_le_mul_of_nonneg_right hconv (Real.rpow_nonneg hn_pos.le _)
  have hpart : ∀ M : ℕ, ∑ k ∈ Finset.range M, ‖LSeries.term (mollifierConv X) s (N + 1 + k)‖ ≤
      200 * (N : ℝ) ^ (1 - s.re) * (1 + Real.log N) := by
    intro M; classical
    have hshift : ∑ k ∈ Finset.range M, ‖LSeries.term (mollifierConv X) s (N + 1 + k)‖ ≤
        ∑ n ∈ Finset.Ioc N (N + M), (divCount n : ℝ) * (n : ℝ) ^ (-s.re) := by
      have himg : Finset.Ioc N (N + M) = (Finset.range M).image (fun k ↦ N + 1 + k) := by
        ext n; simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨n - (N + 1), by omega, by omega⟩,
          fun ⟨k, hk, hkn⟩ ↦ ⟨by omega, by omega⟩⟩
      rw [himg, Finset.sum_image fun a _ b _ hab ↦ by omega]
      exact Finset.sum_le_sum fun k _ ↦ hterm_le (N + 1 + k) (by omega)
    have hcov : Finset.Ioc N (N + M) ⊆
        (Finset.range M).biUnion fun j ↦ Finset.Ioc (2 ^ j * N) (2 ^ (j + 1) * N) := by
      intro n hn; obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ioc.mp hn; have hn_sub : N ≤ n - 1 := by omega
      have hN_pos : 0 < N := by omega
      have hq_pos : 0 < (n - 1) / N := Nat.div_pos hn_sub hN_pos
      have hq_lt : (n - 1) / N < M + 1 := by
        rw [Nat.div_lt_iff_lt_mul hN_pos, Nat.succ_mul]
        have hMN : M ≤ M * N := Nat.le_mul_of_pos_right M hN_pos; omega
      set j := Nat.log 2 ((n - 1) / N); have hj_lt : j < M := by
        have h1 : 2 ^ j ≤ (n - 1) / N := Nat.pow_log_le_self 2 hq_pos.ne'
        have h3 : j < 2 ^ j := Nat.lt_two_pow_self; omega
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
      · have h1 : 2 ^ j * N ≤ ((n - 1) / N) * N :=
          Nat.mul_le_mul_right N (Nat.pow_log_le_self 2 hq_pos.ne')
        have h2 : ((n - 1) / N) * N ≤ n - 1 := Nat.div_mul_le_self (n - 1) N; omega
      · have h1 : n - 1 < 2 ^ (j + 1) * N :=
          (Nat.div_lt_iff_lt_mul hN_pos).mp (Nat.lt_pow_succ_log_self one_lt_two ((n - 1) / N))
        omega
    have hdyad : ∀ j : ℕ, ∑ n ∈ Finset.Ioc (2 ^ j * N) (2 ^ (j + 1) * N),
        (divCount n : ℝ) * (n : ℝ) ^ (-s.re) ≤
          4 * ((j : ℝ) + 2) * ((3 / 4 : ℝ) ^ j) * (N : ℝ) ^ (1 - s.re) * (1 + Real.log N) := by
      intro j; set L : ℕ := 2 ^ j * N
      have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL1
      have h2L : 2 ^ (j + 1) * N = 2 * L := by dsimp only [L]; ring
      rw [h2L]; have hstep1 : ∑ n ∈ Finset.Ioc L (2 * L), (divCount n : ℝ) * (n : ℝ) ^ (-s.re) ≤
          2 * (L : ℝ) ^ (1 - s.re) * (1 + Real.log (2 * L : ℕ)) := by
        calc ∑ n ∈ Finset.Ioc L (2 * L), (divCount n : ℝ) * (n : ℝ) ^ (-s.re)
            ≤ ∑ n ∈ Finset.Ioc L (2 * L), (divCount n : ℝ) * (L : ℝ) ^ (-s.re) :=
              Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_nonpos hL_pos
                  (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).1.le) (by linarith)) (Nat.cast_nonneg _)
          _ = (∑ n ∈ Finset.Ioc L (2 * L), (divCount n : ℝ)) * (L : ℝ) ^ (-s.re) :=
              (Finset.sum_mul ..).symm
          _ ≤ (∑ n ∈ Finset.Icc 1 (2 * L), (divCount n : ℝ)) * (L : ℝ) ^ (-s.re) :=
              mul_le_mul_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
                (fun n hn ↦ Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ioc.mp hn).1; omega,
                  (Finset.mem_Ioc.mp hn).2⟩) fun _ _ _ ↦ Nat.cast_nonneg _) (by positivity)
          _ ≤ ((2 * L : ℕ) * (1 + Real.log (2 * L : ℕ))) * (L : ℝ) ^ (-s.re) :=
              mul_le_mul_of_nonneg_right (sum_divCount_le (2 * L) (by omega)) (by positivity)
          _ = 2 * ((L : ℝ) * (L : ℝ) ^ (-s.re)) * (1 + Real.log (2 * L : ℕ)) := by push_cast; ring
          _ = 2 * (L : ℝ) ^ (1 - s.re) * (1 + Real.log (2 * L : ℕ)) := by
              conv_rhs =>
                rw [show (1 - s.re : ℝ) = -s.re + 1 by ring, Real.rpow_add_one hL_pos.ne']
              ring
      have hL_pow : (L : ℝ) ^ (1 - s.re) ≤ ((3 / 4 : ℝ) ^ j) * (N : ℝ) ^ (1 - s.re) := by
        have hL_cast : (L : ℝ) = (2 : ℝ) ^ j * (N : ℝ) := by dsimp only [L]; push_cast; rfl
        rw [hL_cast, Real.mul_rpow (by positivity) (Nat.cast_nonneg N)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h2j : ((2 : ℝ) ^ j) ^ (1 - s.re) = ((2 : ℝ) ^ (1 - s.re)) ^ j := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm,
            Real.rpow_mul zero_le_two, Real.rpow_natCast]
        rw [h2j]; refine pow_le_pow_left₀ (by positivity) ?_ j
        have h1 := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 1 - s.re ≤ -1 / 2)
        have hsq : ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
        nlinarith [Real.rpow_pos_of_pos zero_lt_two (-1 / 2 : ℝ)]
      have hlog_bd : 1 + Real.log (2 * L : ℕ) ≤ 2 * ((j : ℝ) + 2) * (1 + Real.log N) := by
        have hcast : ((2 * L : ℕ) : ℝ) = (2 : ℝ) ^ (j + 1) * (N : ℝ) := by
          dsimp only [L]; push_cast; ring
        have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega); have hlog2 : Real.log 2 ≤ 1 := by
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
        rw [hcast, Real.log_mul (by positivity) hN_pos.ne', Real.log_pow,
          Nat.cast_add, Nat.cast_one]
        nlinarith
      have hnn : 0 ≤ 1 + Real.log (2 * L : ℕ) := by
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ (2 * L : ℕ) by exact_mod_cast (by omega))]
      calc ∑ n ∈ Finset.Ioc L (2 * L), (divCount n : ℝ) * (n : ℝ) ^ (-s.re)
          ≤ 2 * (L : ℝ) ^ (1 - s.re) * (1 + Real.log (2 * L : ℕ)) := hstep1
        _ ≤ 2 * (((3 / 4 : ℝ) ^ j) * (N : ℝ) ^ (1 - s.re)) *
              (2 * ((j : ℝ) + 2) * (1 + Real.log N)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hL_pow zero_le_two) hlog_bd hnn (by positivity)
        _ = 4 * ((j : ℝ) + 2) * ((3 / 4 : ℝ) ^ j) *
              (N : ℝ) ^ (1 - s.re) * (1 + Real.log N) := by ring
    have hgeom_sum : ∑ j ∈ Finset.range M, 4 * ((j : ℝ) + 2) * ((3 / 4 : ℝ) ^ j) ≤ 200 := by
      have hterm_j : ∀ j : ℕ, ((j : ℝ) + 2) * (3 / 4 : ℝ) ^ j ≤ 6 * (7 / 8 : ℝ) ^ j := by
        intro j; have h1 : (j : ℝ) + 2 ≤ 6 * (7 / 6 : ℝ) ^ j := by
          induction j with
          | zero => norm_num
          | succ m ih =>
            rw [Nat.cast_succ, pow_succ]
            have : (1 : ℝ) ≤ (7 / 6 : ℝ) ^ m := one_le_pow₀ (by norm_num); linarith
        calc ((j : ℝ) + 2) * (3 / 4 : ℝ) ^ j ≤ (6 * (7 / 6 : ℝ) ^ j) * (3 / 4 : ℝ) ^ j :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 6 * ((7 / 6 : ℝ) * (3 / 4 : ℝ)) ^ j := by rw [mul_assoc, ← mul_pow]
          _ = 6 * (7 / 8 : ℝ) ^ j := by norm_num
      have hgeom78 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 7 / 8)
        (by norm_num : (7 / 8 : ℝ) < 1)
      calc ∑ j ∈ Finset.range M, 4 * ((j : ℝ) + 2) * ((3 / 4 : ℝ) ^ j)
          ≤ ∑ j ∈ Finset.range M, 24 * (7 / 8 : ℝ) ^ j :=
            Finset.sum_le_sum fun j _ ↦ by linarith [hterm_j j]
        _ = 24 * ∑ j ∈ Finset.range M, (7 / 8 : ℝ) ^ j := (Finset.mul_sum ..).symm
        _ ≤ 24 * ∑' j : ℕ, (7 / 8 : ℝ) ^ j :=
            mul_le_mul_of_nonneg_left
              (hgeom78.summable.sum_le_tsum _ fun _ _ ↦ by positivity) (by norm_num)
        _ = 24 * (1 - 7 / 8 : ℝ)⁻¹ := by rw [hgeom78.tsum_eq]
        _ ≤ 200 := by norm_num
    have hbiUnion_le : ∀ (S : Finset ℕ) (t : ℕ → Finset ℕ),
        ∑ n ∈ S.biUnion t, (divCount n : ℝ) * (n : ℝ) ^ (-s.re) ≤
          ∑ j ∈ S, ∑ n ∈ t j, (divCount n : ℝ) * (n : ℝ) ^ (-s.re) := by
      intro S t; classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S' ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := S'.biUnion t)
          (f := fun n ↦ (divCount n : ℝ) * (n : ℝ) ^ (-s.re))
        have hnn : 0 ≤ ∑ n ∈ t a ∩ S'.biUnion t, (divCount n : ℝ) * (n : ℝ) ^ (-s.re) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        linarith
    have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    calc ∑ k ∈ Finset.range M, ‖LSeries.term (mollifierConv X) s (N + 1 + k)‖
        ≤ ∑ n ∈ Finset.Ioc N (N + M), (divCount n : ℝ) * (n : ℝ) ^ (-s.re) := hshift
      _ ≤ ∑ n ∈ (Finset.range M).biUnion (fun j ↦ Finset.Ioc (2 ^ j * N) (2 ^ (j + 1) * N)),
            (divCount n : ℝ) * (n : ℝ) ^ (-s.re) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov fun _ _ _ ↦ by positivity
      _ ≤ ∑ j ∈ Finset.range M, ∑ n ∈ Finset.Ioc (2 ^ j * N) (2 ^ (j + 1) * N),
            (divCount n : ℝ) * (n : ℝ) ^ (-s.re) := hbiUnion_le _ _
      _ ≤ ∑ j ∈ Finset.range M,
            4 * ((j : ℝ) + 2) * ((3 / 4 : ℝ) ^ j) * (N : ℝ) ^ (1 - s.re) * (1 + Real.log N) :=
          Finset.sum_le_sum fun j _ ↦ hdyad j
      _ = (∑ j ∈ Finset.range M, 4 * ((j : ℝ) + 2) * ((3 / 4 : ℝ) ^ j)) *
            ((N : ℝ) ^ (1 - s.re) * (1 + Real.log N)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ 200 * ((N : ℝ) ^ (1 - s.re) * (1 + Real.log N)) :=
          mul_le_mul_of_nonneg_right hgeom_sum (by positivity)
      _ = 200 * (N : ℝ) ^ (1 - s.re) * (1 + Real.log N) := by ring
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖LSeries.term (mollifierConv X) s (N + 1 + k)‖) :=
    summable_of_sum_range_le (fun _ ↦ norm_nonneg _) hpart
  exact ⟨hsub_sum,
    (norm_tsum_le_tsum_norm hnorm_sum).trans (hnorm_sum.tsum_le_of_sum_range_le hpart)⟩

private lemma intervalIntegral_shift_le_symm {T v : ℝ} (hT10 : 10 ≤ T) {f : ℝ → ℝ}
    (hf_cont : Continuous f) (hf_nn : ∀ y, 0 ≤ f y) :
    ∫ t in (10 : ℝ)..T, f (t + v) ≤ ∫ y in (-(T + |v|))..(T + |v|), f y := by
  rw [intervalIntegral.integral_comp_add_right f v,
    intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_of_le (by linarith [abs_nonneg v])]
  refine setIntegral_mono_set (hf_cont.continuousOn.integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self) (Eventually.of_forall hf_nn) (Eventually.of_forall fun y hy ↦ ?_)
  simp only [Set.mem_Ioc] at hy ⊢; constructor <;> linarith [neg_abs_le v, le_abs_self v]

/-- Mean-square bound on $\mathrm{Re}(z) = \frac{3}{2}$:
$\int_{10}^T \|\psi_X(\frac{3}{2} + i(t + v))\|^2\,\mathrm{d}t \ll (1 + |v|)(\log T)^4$. -/
theorem exists_integral_norm_mollifiedPsi_three_halves_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T v : ℝ), Real.exp 10 ≤ T →
      ∫ t in (10 : ℝ)..T,
        ‖mollifiedPsi (Nat.floor (T ^ (1 / 2 : ℝ)))
          (((3 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ^ 2 ≤
        C * (1 + |v|) * (Real.log T) ^ 4 := by
  refine ⟨10 ^ 6, by positivity, fun T v hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 10) hT; have hlogT : 10 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 10) hT; rwa [Real.log_exp] at this
  have hT10 : 10 ≤ T := by linarith [Real.add_one_le_exp 10]
  set X : ℕ := Nat.floor (T ^ (1 / 2 : ℝ)); have hsqrt_ge : 4 ≤ T ^ (1 / 2 : ℝ) := by
    have h1 : Real.exp 5 ≤ T ^ (1 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hT_pos]; exact Real.exp_le_exp.mpr (by linarith)
    linarith [Real.add_one_le_exp 5]
  have hX_ge : T ^ (1 / 2 : ℝ) / 2 ≤ (X : ℝ) := by linarith [Nat.lt_floor_add_one (T ^ (1 / 2 : ℝ))]
  have hX1 : 1 ≤ X := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (X : ℝ))
  set N : ℕ := Nat.ceil T; have hN_ge : T ≤ (N : ℝ) := Nat.le_ceil T
  have hN_le : (N : ℝ) ≤ 2 * T := by linarith [Nat.ceil_lt_add_one hT_pos.le]
  have hN2 : 2 ≤ N := by exact_mod_cast (by linarith : (2 : ℝ) ≤ (N : ℝ))
  set a : ℕ → ℂ := fun n ↦ if X < n ∧ n ≤ N then mollifierConv X n * (n : ℂ) ^ (-(3 / 2 : ℂ)) else 0
  set P : ℝ → ℂ := fun y ↦ ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(y : ℂ) * I)
  have hpt_bd : ∀ y : ℝ,
      ‖mollifiedPsi X (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ 2 ≤
        2 * ‖P y‖ ^ 2 + 80000 * T⁻¹ * (1 + Real.log N) ^ 2 := by
    intro y; set s : ℂ := ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * I; have hs_re : s.re = 3 / 2 := by simp [s]
    obtain ⟨hLsum, hLeq⟩ := LSeries_mollifierConv_eq X (by linarith : 1 < s.re)
    obtain ⟨_, htail_bd⟩ := norm_tsum_mollifierConv_tail_le X hN2 (by linarith : 3 / 2 ≤ s.re)
    have hdecomp : riemannZeta s * mollifierDirichlet X s - 1 =
        P y + ∑' k : ℕ, LSeries.term (mollifierConv X) s (N + 1 + k) := by
      have hshift := (hasSum_nat_add_iff' (N + 1)).mpr hLsum.hasSum
      have hfin : ∑ n ∈ Finset.range (N + 1), LSeries.term (mollifierConv X) s n = 1 + P y := by
        have h1_mem : 1 ∈ Finset.range (N + 1) := by
          have : 2 ≤ N := hN2; exact Finset.mem_range.mpr (by omega)
        rw [← Finset.add_sum_erase _ _ h1_mem]
        have ht1 : LSeries.term (mollifierConv X) s 1 = 1 := by
          simp [LSeries.term, mollifierConv_one hX1]
        rw [ht1]; congr 1; dsimp only [P]
        have ha1 : a 1 * ((1 : ℕ) : ℂ) ^ (-(y : ℂ) * I) = 0 := by simp [a, Nat.not_lt.mpr hX1]
        have h1_icc : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_of_lt hN2⟩
        rw [← Finset.add_sum_erase _ _ h1_icc, ha1, zero_add]
        have herase_eq : (Finset.Icc 1 N).erase 1 = Finset.Icc 2 N := by ext n; simp; omega
        have herase_rng : (Finset.range (N + 1)).erase 1 = insert 0 (Finset.Icc 2 N) := by
          ext n; simp; omega
        rw [herase_eq, herase_rng, Finset.sum_insert (by simp)]
        have ht0 : LSeries.term (mollifierConv X) s 0 = 0 := by simp [LSeries.term]
        rw [ht0, zero_add]; refine Finset.sum_congr rfl fun n hn ↦ ?_
        obtain ⟨hn2, hnN⟩ := Finset.mem_Icc.mp hn; have hn_ne : n ≠ 0 := by omega
        by_cases hXn : X < n
        · simp only [LSeries.term, hn_ne, ↓reduceIte, a, hXn, hnN, and_self]
          rw [div_eq_mul_inv, ← Complex.cpow_neg, mul_assoc]; congr 1
          have hns : -s = -(3 / 2 : ℂ) + -(y : ℂ) * I := by dsimp only [s]; push_cast; ring
          rw [hns, Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hn_ne)]
        · simp [LSeries.term, hn_ne, mollifierConv_eq_zero_of_le hn2 (Nat.not_lt.mp hXn), a, hXn]
      rw [hfin] at hshift
      have htsum := (hshift.congr_fun fun k ↦ by rw [add_comm k (N + 1)]).tsum_eq
      change ∑' (b : ℕ), LSeries.term (mollifierConv X) s b =
        riemannZeta s * mollifierDirichlet X s at hLeq
      rw [hLeq] at htsum; linear_combination -htsum
    have hs_ne1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs_re; norm_num at hs_re
    have h1 : ‖mollifiedPsi X s‖ ≤
        ‖P y‖ + ‖∑' k : ℕ, LSeries.term (mollifierConv X) s (N + 1 + k)‖ :=
      (norm_mollifiedPsi_le_norm_sub_one X (by linarith) hs_ne1).trans
        (by rw [hdecomp]; exact norm_add_le _ _)
    have hsq2 : ‖mollifiedPsi X s‖ ^ 2 ≤
        2 * ‖P y‖ ^ 2 + 2 * ‖∑' k : ℕ, LSeries.term (mollifierConv X) s (N + 1 + k)‖ ^ 2 := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖P y‖ - ‖∑' k : ℕ, LSeries.term (mollifierConv X) s (N + 1 + k)‖)]
    have htail_sq : 2 * ‖∑' k : ℕ, LSeries.term (mollifierConv X) s (N + 1 + k)‖ ^ 2 ≤
        80000 * T⁻¹ * (1 + Real.log N) ^ 2 := by
      have htail_bd' : ‖∑' k : ℕ, LSeries.term (mollifierConv X) s (N + 1 + k)‖ ≤
          200 * (N : ℝ) ^ (-1 / 2 : ℝ) * (1 + Real.log N) := by
        simpa only [hs_re, show (1 - (3 / 2 : ℝ)) = -1 / 2 by ring] using htail_bd
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htail_bd' 2
      have hN_inv : ((N : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 ≤ T⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]; norm_num
        rw [Real.rpow_neg_one]; exact inv_anti₀ hT_pos hN_ge
      calc 2 * ‖∑' k : ℕ, LSeries.term (mollifierConv X) s (N + 1 + k)‖ ^ 2
          ≤ 2 * (200 * (N : ℝ) ^ (-1 / 2 : ℝ) * (1 + Real.log N)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq zero_le_two
        _ = 80000 * (((N : ℝ) ^ (-1 / 2 : ℝ)) ^ 2) * (1 + Real.log N) ^ 2 := by ring
        _ ≤ 80000 * T⁻¹ * (1 + Real.log N) ^ 2 := by gcongr
    exact hsq2.trans (by linarith)
  set U : ℝ := T + |v|
  have hU1 : 1 ≤ U := by dsimp only [U]; linarith [abs_nonneg v]
  have hP_cont : Continuous P := by
    refine continuous_finsetSum _ fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn1; omega)
    have heq : (fun y : ℝ ↦ a n * (n : ℂ) ^ (-(y : ℂ) * I)) =
        fun y : ℝ ↦ a n * Complex.exp (-(y : ℂ) * I * (Real.log n : ℂ)) := by
      ext y; rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hn_pos.le, mul_comm (Real.log n : ℂ)]
    rw [heq]; fun_prop
  have hpsi_cont : Continuous (fun t : ℝ ↦
      ‖mollifiedPsi X (((3 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ^ 2) := by
    refine (continuous_pow 2).comp ((continuous_iff_continuousAt.mpr fun t ↦ ?_).norm)
    have hne : (((3 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I) ≠ -1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; norm_num at this
    exact (analyticAt_mollifiedPsi X hne).continuousAt.comp
      (f := fun u : ℝ ↦ ((3 / 2 : ℝ) : ℂ) + ((u + v : ℝ) : ℂ) * I) (by fun_prop)
  have hint_step : ∫ t in (10 : ℝ)..T,
      ‖mollifiedPsi X (((3 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ^ 2 ≤
        2 * (∫ y in (-U)..U, ‖P y‖ ^ 2) + 80000 * (1 + Real.log N) ^ 2 := by
    have hP2_int : IntervalIntegrable (fun t : ℝ ↦ 2 * ‖P (t + v)‖ ^ 2) volume (10 : ℝ) T :=
      (continuous_const.mul ((continuous_pow 2).comp (hP_cont.comp (continuous_id.add
        continuous_const)).norm)).intervalIntegrable (μ := volume) (10 : ℝ) T
    have h1 := intervalIntegral.integral_mono_on hT10
      (hpsi_cont.intervalIntegrable (μ := volume) _ _)
      (hP2_int.add (continuous_const.intervalIntegrable (μ := volume) (10 : ℝ) T))
      fun t _ ↦ hpt_bd (t + v)
    rw [intervalIntegral.integral_add hP2_int intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h1
    have hshift_P := intervalIntegral_shift_le_symm (v := v) hT10
      ((continuous_pow 2).comp hP_cont.norm) (fun _ ↦ sq_nonneg _)
    dsimp only [Function.comp_apply, U] at hshift_P
    have htail_int : (T - 10) * (80000 * T⁻¹ * (1 + Real.log N) ^ 2) ≤
        80000 * (1 + Real.log N) ^ 2 := by
      have hle : (T - 10) * T⁻¹ ≤ 1 := by rw [← div_eq_mul_inv, div_le_one hT_pos]; linarith
      nlinarith [sq_nonneg (1 + Real.log N)]
    linarith
  have hsum_a : ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 ≤ ((X : ℝ) ^ (2 : ℕ))⁻¹ * (1 + Real.log N) ^ 4 := by
    have hle_term : ∀ n ∈ Finset.Icc 1 N,
        ‖a n‖ ^ 2 ≤ ((X : ℝ) ^ (2 : ℕ))⁻¹ * ((divCount n : ℝ) ^ 2 / (n : ℝ)) := by
      intro n hn; have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1; dsimp only [a]; split_ifs with hcond
      · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
        have hX_pos : (0 : ℝ) < X := Nat.cast_pos.mpr hX1
        rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        simp only [neg_re, div_ofNat_re, re_ofNat]
        rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(3 / 2 : ℝ))),
          ← Real.rpow_mul hn_pos.le]; norm_num
        have hconv : ‖mollifierConv X n‖ ^ 2 ≤ (divCount n : ℝ) ^ 2 := by
          refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          have h := norm_mollifierConv_le_iterDivCount X n
          rw [iterDivCount_two_eq_card_divisors] at h; exact h
        have hn3 : ((n : ℝ) ^ (3 : ℕ))⁻¹ ≤ ((X : ℝ) ^ (2 : ℕ))⁻¹ / (n : ℝ) := by
          have hX2 : (X : ℝ) ^ (2 : ℕ) ≤ (n : ℝ) ^ (2 : ℕ) :=
            pow_le_pow_left₀ hX_pos.le (Nat.cast_le.mpr hcond.1.le) 2
          have hr3 : ((n : ℝ) ^ (3 : ℕ))⁻¹ = ((n : ℝ) ^ (2 : ℕ))⁻¹ / (n : ℝ) := by
            field_simp [hn_pos.ne']
          rw [hr3]; exact div_le_div_of_nonneg_right (inv_anti₀ (by positivity) hX2) hn_pos.le
        calc ‖mollifierConv X n‖ ^ 2 * ((n : ℝ) ^ (3 : ℕ))⁻¹
            ≤ (divCount n : ℝ) ^ 2 * (((X : ℝ) ^ (2 : ℕ))⁻¹ / (n : ℝ)) :=
              mul_le_mul hconv hn3 (by positivity) (sq_nonneg _)
          _ = ((X : ℝ) ^ (2 : ℕ))⁻¹ * ((divCount n : ℝ) ^ 2 / (n : ℝ)) := by ring
      · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        positivity
    calc ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
        ≤ ∑ n ∈ Finset.Icc 1 N, ((X : ℝ) ^ (2 : ℕ))⁻¹ * ((divCount n : ℝ) ^ 2 / (n : ℝ)) :=
          Finset.sum_le_sum hle_term
      _ = ((X : ℝ) ^ (2 : ℕ))⁻¹ * ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) ^ 2 / (n : ℝ) :=
          (Finset.mul_sum ..).symm
      _ ≤ ((X : ℝ) ^ (2 : ℕ))⁻¹ * (1 + Real.log N) ^ 4 :=
          mul_le_mul_of_nonneg_left
            (sum_divCount_sq_div_le N (by have := hN2; omega)) (by positivity)
  have hlogN_bd : 1 + Real.log N ≤ 2 * Real.log T := by
    have h1 : Real.log N ≤ Real.log (2 * T) :=
      Real.log_le_log (Nat.cast_pos.mpr (by have := hN2; omega)) hN_le
    rw [Real.log_mul zero_lt_two.ne' hT_pos.ne'] at h1
    linarith [Real.log_le_sub_one_of_pos zero_lt_two]
  have hUN_X2 : (U + (N : ℝ)) * ((X : ℝ) ^ (2 : ℕ))⁻¹ ≤ 12 * (1 + |v|) := by
    have hX2_ge : T / 4 ≤ (X : ℝ) ^ (2 : ℕ) := by
      have hsq := pow_le_pow_left₀ (by positivity) hX_ge 2
      have hT_half : (T ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = T := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
      linarith
    have hUN_le : U + (N : ℝ) ≤ 3 * T * (1 + |v|) := by dsimp only [U]; nlinarith [abs_nonneg v]
    calc (U + (N : ℝ)) * ((X : ℝ) ^ (2 : ℕ))⁻¹
        ≤ (3 * T * (1 + |v|)) * (T / 4)⁻¹ :=
          mul_le_mul hUN_le (inv_anti₀ (by positivity) hX2_ge) (by positivity) (by positivity)
      _ = 12 * (1 + |v|) := by field_simp [hT_pos.ne']; ring
  have hP_int_bd : ∫ y in (-U)..U, ‖P y‖ ^ 2 ≤ 1920 * (1 + |v|) * (Real.log T) ^ 4 := by
    have hlog4 : (1 + Real.log N) ^ 4 ≤ 16 * (Real.log T) ^ 4 := by
      have h := pow_le_pow_left₀ (by positivity) hlogN_bd 4; linarith
    calc ∫ y in (-U)..U, ‖P y‖ ^ 2
        ≤ 10 * (U + (N : ℝ)) * (((X : ℝ) ^ (2 : ℕ))⁻¹ * (1 + Real.log N) ^ 4) :=
          (integral_norm_dirichletSum_sq_le N a hU1).trans
            (mul_le_mul_of_nonneg_left hsum_a (by positivity))
      _ = 10 * ((U + (N : ℝ)) * ((X : ℝ) ^ (2 : ℕ))⁻¹) * (1 + Real.log N) ^ 4 := by ring
      _ ≤ 10 * (12 * (1 + |v|)) * (16 * (Real.log T) ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hUN_X2 (by norm_num))
            hlog4 (by positivity) (by positivity)
      _ = 1920 * (1 + |v|) * (Real.log T) ^ 4 := by ring
  have htail_final : 80000 * (1 + Real.log N) ^ 2 ≤ 320000 * (1 + |v|) * (Real.log T) ^ 4 := by
    have h1 : (1 + Real.log N) ^ 2 ≤ 4 * (Real.log T) ^ 2 := by
      have h := pow_le_pow_left₀ (by positivity) hlogN_bd 2; linarith
    have h2 : (Real.log T) ^ 2 ≤ (Real.log T) ^ 4 := by
      have : 1 ≤ (Real.log T) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (Real.log T)]
    have h3 : 1 ≤ 1 + |v| := by linarith [abs_nonneg v]
    nlinarith
  have hpos : 0 ≤ (1 + |v|) * (Real.log T) ^ 4 := by positivity
  nlinarith

private lemma integral_mul_le_sqrt_mul_sqrt {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf_cont : Continuous f) (hg_cont : Continuous g) {A B : ℝ} (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B)
    (hA : ∫ t in a..b, f t ^ 2 ≤ A) (hB : ∫ t in a..b, g t ^ 2 ≤ B) :
    ∫ t in a..b, f t * g t ≤ Real.sqrt (A * B) := by
  have h_eps : ∀ ε : ℝ, 0 < ε → ∫ t in a..b, f t * g t ≤ Real.sqrt ((A + ε) * (B + ε)) := by
    intro ε hε; set A' : ℝ := A + ε; set B' : ℝ := B + ε; have hA'_pos : 0 < A' := by linarith
    have hB'_pos : 0 < B' := by linarith
    set α : ℝ := Real.sqrt (B' / A')
    have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos hB'_pos hA'_pos)
    have hα_sq : α ^ 2 = B' / A' := Real.sq_sqrt (div_nonneg hB'_pos.le hA'_pos.le)
    have hpt : ∀ t ∈ Set.Icc a b, f t * g t ≤ (α / 2) * f t ^ 2 + (2 * α)⁻¹ * g t ^ 2 := by
      intro t _; have h1 : 2 * α * (f t * g t) ≤ α ^ 2 * f t ^ 2 + g t ^ 2 := by
        nlinarith [sq_nonneg (α * f t - g t)]
      have h2 : f t * g t ≤ (α ^ 2 * f t ^ 2 + g t ^ 2) / (2 * α) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have h3 : (α ^ 2 * f t ^ 2 + g t ^ 2) / (2 * α) =
          (α / 2) * f t ^ 2 + (2 * α)⁻¹ * g t ^ 2 := by
        field_simp [hα_pos.ne']
      linarith
    have hfg_int : IntervalIntegrable (fun t ↦ f t * g t) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) a b
    have hf2_int : IntervalIntegrable (fun t ↦ (α / 2) * f t ^ 2) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) a b
    have hg2_int : IntervalIntegrable (fun t ↦ (2 * α)⁻¹ * g t ^ 2) volume a b :=
      Continuous.intervalIntegrable (by fun_prop) a b
    have hmono := intervalIntegral.integral_mono_on hab hfg_int (hf2_int.add hg2_int) hpt
    rw [intervalIntegral.integral_add hf2_int hg2_int,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have hcomb : (α / 2) * A' + (2 * α)⁻¹ * B' = Real.sqrt (A' * B') := by
      have hsq_eq : ((α / 2) * A' + (2 * α)⁻¹ * B') ^ 2 = A' * B' := by
        have h1 : ((α / 2) * A' + (2 * α)⁻¹ * B') ^ 2 =
            (α ^ 2 / 4) * A' ^ 2 + (1 / 2) * A' * B' + (4 * α ^ 2)⁻¹ * B' ^ 2 := by
          field_simp [hα_pos.ne']; ring
        rw [h1, hα_sq]; field_simp [hA'_pos.ne', hB'_pos.ne']; ring
      rw [← hsq_eq, Real.sqrt_sq (by positivity)]
    have h_quad : (α / 2) * (∫ t in a..b, f t ^ 2) + (2 * α)⁻¹ * (∫ t in a..b, g t ^ 2) ≤
        (α / 2) * A' + (2 * α)⁻¹ * B' :=
      add_le_add (mul_le_mul_of_nonneg_left (hA.trans (by linarith)) (by positivity))
        (mul_le_mul_of_nonneg_left (hB.trans (by linarith)) (by positivity))
    linarith
  have htend : Tendsto (fun ε : ℝ ↦ Real.sqrt ((A + ε) * (B + ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (A * B))) := by
    have hcont : Continuous (fun ε : ℝ ↦ Real.sqrt ((A + ε) * (B + ε))) := by fun_prop
    simpa using (hcont.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall h_eps)

private noncomputable def mollifierSqCoeff (X n : ℕ) : ℂ :=
  ∑ p ∈ (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter (fun p ↦ p.1 * p.2 = n),
    (ArithmeticFunction.moebius p.1 : ℂ) * (ArithmeticFunction.moebius p.2 : ℂ)

private lemma mollifierDirichlet_sq_eq (X : ℕ) (s : ℂ) :
    (mollifierDirichlet X s) ^ 2 =
      ∑ n ∈ Finset.Icc 1 (X ^ 2), mollifierSqCoeff X n * (n : ℂ) ^ (-s) := by
  have hmoll (w : ℂ) : mollifierDirichlet X w =
      ∑ m ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius m : ℂ) * (m : ℂ) ^ (-w) := rfl
  rw [sq, hmoll, Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps : ∀ p ∈ Finset.Icc 1 X ×ˢ Finset.Icc 1 X, p.1 * p.2 ∈ Finset.Icc 1 (X ^ 2) := by
    intro p hp; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    obtain ⟨ha1, haX⟩ := Finset.mem_Icc.mp h1; obtain ⟨hb1, hbX⟩ := Finset.mem_Icc.mp h2
    refine Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
    calc p.1 * p.2 ≤ X * X := Nat.mul_le_mul haX hbX
      _ = X ^ 2 := (sq X).symm
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  dsimp only [mollifierSqCoeff]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hprod : p.1 * p.2 = n := (Finset.mem_filter.mp hp).2
  have hcpow : (p.1 : ℂ) ^ (-s) * (p.2 : ℂ) ^ (-s) = (n : ℂ) ^ (-s) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      ← Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg p.1) (Nat.cast_nonneg p.2) (-s),
      ← Complex.ofReal_mul, ← Nat.cast_mul, hprod, Complex.ofReal_natCast]
  calc ((ArithmeticFunction.moebius p.1 : ℂ) * (p.1 : ℂ) ^ (-s)) *
        ((ArithmeticFunction.moebius p.2 : ℂ) * (p.2 : ℂ) ^ (-s))
      = ((ArithmeticFunction.moebius p.1 : ℂ) * (ArithmeticFunction.moebius p.2 : ℂ)) *
          ((p.1 : ℂ) ^ (-s) * (p.2 : ℂ) ^ (-s)) := by ring
    _ = ((ArithmeticFunction.moebius p.1 : ℂ) * (ArithmeticFunction.moebius p.2 : ℂ)) *
          (n : ℂ) ^ (-s) := by rw [hcpow]

private lemma norm_mollifierSqCoeff_le_divCount (X : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    ‖mollifierSqCoeff X n‖ ≤ (divCount n : ℝ) := by
  dsimp only [mollifierSqCoeff]
  set F := (Finset.Icc 1 X ×ˢ Finset.Icc 1 X).filter (fun p ↦ p.1 * p.2 = n)
  have himg : F.image Prod.fst ⊆ Nat.divisors n := by
    intro d hd; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr ⟨⟨p.2, (Finset.mem_filter.mp hp).2.symm⟩, Nat.ne_of_gt hn⟩
  have hinj : Set.InjOn Prod.fst (F : Set (ℕ × ℕ)) := by
    intro p hp q hq heq; have hp1 : 1 ≤ p.1 :=
      (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
    exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hp1
      (by rw [(Finset.mem_filter.mp hp).2, heq, (Finset.mem_filter.mp hq).2]))
  have hcard : F.card ≤ divCount n := by
    rw [divCount, ← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card himg
  calc ‖∑ p ∈ F, (ArithmeticFunction.moebius p.1 : ℂ) * (ArithmeticFunction.moebius p.2 : ℂ)‖
      ≤ ∑ p ∈ F, ‖(ArithmeticFunction.moebius p.1 : ℂ) * (ArithmeticFunction.moebius p.2 : ℂ)‖ :=
          norm_sum_le _ _
    _ ≤ ∑ _p ∈ F, (1 : ℝ) := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
        have h1 : |(ArithmeticFunction.moebius p.1 : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := p.1)
        have h2 : |(ArithmeticFunction.moebius p.2 : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := p.2)
        nlinarith [abs_nonneg (ArithmeticFunction.moebius p.1 : ℝ),
          abs_nonneg (ArithmeticFunction.moebius p.2 : ℝ)]
    _ = (F.card : ℝ) := by simp
    _ ≤ (divCount n : ℝ) := Nat.cast_le.mpr hcard

/-- Mean-square bound on $\mathrm{Re}(z) = \frac{1}{2}$:
$\int_{10}^T \|\psi_X(\frac{1}{2} + i(t + v))\|^2\,\mathrm{d}t \ll (1 + |v|)^3 T (\log T)^4$. -/
theorem exists_integral_norm_mollifiedPsi_half_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T v : ℝ), Real.exp 10 ≤ T →
      ∫ t in (10 : ℝ)..T,
        ‖mollifiedPsi (Nat.floor (T ^ (1 / 2 : ℝ)))
          (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ^ 2 ≤
        C * (1 + |v|) ^ 3 * T * (Real.log T) ^ 4 := by
  obtain ⟨C₄, hC₄, hfourth⟩ := exists_integral_norm_riemannZeta_pow_four_le
  refine ⟨2 * Real.sqrt (320 * C₄) + 2, by positivity, fun T v hT ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 10) hT; have hlogT : 10 ≤ Real.log T := by
    have := Real.log_le_log (Real.exp_pos 10) hT; rwa [Real.log_exp] at this
  have hlogT1 : 1 ≤ Real.log T := by linarith
  have hT10 : 10 ≤ T := by linarith [Real.add_one_le_exp 10]
  set X : ℕ := Nat.floor (T ^ (1 / 2 : ℝ))
  have hX_le : (X : ℝ) ≤ T ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity); have hX1 : 1 ≤ X := by
    have hsqrt_ge : 4 ≤ T ^ (1 / 2 : ℝ) := by
      have h1 : Real.exp 5 ≤ T ^ (1 / 2 : ℝ) := by
        rw [Real.rpow_def_of_pos hT_pos]; exact Real.exp_le_exp.mpr (by linarith)
      linarith [Real.add_one_le_exp 5]
    have hlt := Nat.lt_floor_add_one (T ^ (1 / 2 : ℝ))
    exact_mod_cast (by linarith : (1 : ℝ) ≤ (X : ℝ))
  have hX2_pos : 0 < X ^ 2 := Nat.pow_pos hX1; have hX2_le_T : ((X ^ 2 : ℕ) : ℝ) ≤ T := by
    have hX_sq := pow_le_pow_left₀ (Nat.cast_nonneg X) hX_le 2
    have hT_half : (T ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num
    push_cast; linarith [hX_sq]
  set U : ℝ := T + |v|
  have hU2 : 2 ≤ U := by dsimp only [U]; linarith [abs_nonneg v]
  have hU1 : 1 ≤ U := by linarith
  have hζ_cont : Continuous (fun y : ℝ ↦ ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖) := by
    refine Continuous.norm (continuous_iff_continuousAt.mpr fun y ↦ ?_)
    have hne : (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    exact (differentiableAt_riemannZeta hne).continuousAt.comp
      (f := fun u : ℝ ↦ ((1 / 2 : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)
  have hζ_4th : ∫ t in (10 : ℝ)..T,
      (‖riemannZeta (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ^ 2) ^ 2 ≤
        C₄ * (1 + |v|) ^ 5 * T * (Real.log T) ^ 4 := by
    have hshift := intervalIntegral_shift_le_symm (v := v) hT10
      (hζ_cont.pow 4) (fun _ ↦ pow_nonneg (norm_nonneg _) 4)
    have hrew : (fun t : ℝ ↦
        (‖riemannZeta (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ^ 2) ^ 2) =
        fun t ↦ ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ^ 4 := by ext t; ring
    rw [hrew]; have hU_le : U ≤ (1 + |v|) * T := by dsimp only [U]; nlinarith [abs_nonneg v]
    have hlogU : Real.log U ≤ (1 + |v|) * Real.log T := by
      have h1 : Real.log U ≤ Real.log ((1 + |v|) * T) := Real.log_le_log (by linarith) hU_le
      rw [Real.log_mul (by positivity) hT_pos.ne'] at h1; have h2 : Real.log (1 + |v|) ≤ |v| := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + |v| by positivity)]
      nlinarith [abs_nonneg v]
    have hlogU4 : (Real.log U) ^ 4 ≤ ((1 + |v|) * Real.log T) ^ 4 :=
      pow_le_pow_left₀ (Real.log_nonneg hU1) hlogU 4
    calc ∫ t in (10 : ℝ)..T, ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ^ 4
        ≤ ∫ y in (-U)..U, ‖riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * I)‖ ^ 4 := by
          convert hshift using 2; ext y; simp
      _ ≤ C₄ * U * (Real.log U) ^ 4 := hfourth U hU2
      _ ≤ C₄ * ((1 + |v|) * T) * ((1 + |v|) * Real.log T) ^ 4 := by gcongr
      _ = C₄ * (1 + |v|) ^ 5 * T * (Real.log T) ^ 4 := by ring
  set b : ℕ → ℂ := fun n ↦ mollifierSqCoeff X n * (n : ℂ) ^ (-(1 / 2 : ℂ))
  set Q : ℝ → ℂ := fun y ↦ ∑ n ∈ Finset.Icc 1 (X ^ 2), b n * (n : ℂ) ^ (-(y : ℂ) * I)
  have hM_sq_eq : ∀ y : ℝ, (mollifierDirichlet X (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 = Q y := by
    intro y; rw [mollifierDirichlet_sq_eq]; refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hexp : -((((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) = -(1 / 2 : ℂ) + -(y : ℂ) * I := by
      push_cast; ring
    dsimp only [b]; rw [hexp, Complex.cpow_add _ _ hn_ne, mul_assoc]
  have hsum_b : ∑ n ∈ Finset.Icc 1 (X ^ 2), ‖b n‖ ^ 2 ≤ (1 + Real.log ((X ^ 2 : ℕ) : ℝ)) ^ 4 := by
    have hle : ∀ n ∈ Finset.Icc 1 (X ^ 2), ‖b n‖ ^ 2 ≤ (divCount n : ℝ) ^ 2 / (n : ℝ) := by
      intro n hn; have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      dsimp only [b]; rw [norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
      simp only [neg_re, div_ofNat_re, one_re]
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))),
        ← Real.rpow_mul hn_pos.le]; norm_num
      rw [Real.rpow_neg_one, ← div_eq_mul_inv]; exact div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (norm_mollifierSqCoeff_le_divCount X hn1) 2) hn_pos.le
    exact (Finset.sum_le_sum hle).trans (sum_divCount_sq_div_le (X ^ 2) hX2_pos)
  have hM_cont : Continuous
      (fun y : ℝ ↦ ‖mollifierDirichlet X (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖) := by
    refine Continuous.norm (continuous_iff_continuousAt.mpr fun _ ↦ ?_)
    exact (analyticAt_mollifierDirichlet X _).continuousAt.comp
      (f := fun u : ℝ ↦ ((1 / 2 : ℝ) : ℂ) + (u : ℂ) * I) (by fun_prop)
  have hM_4th : ∫ t in (10 : ℝ)..T,
      (‖mollifierDirichlet X (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ^ 2) ^ 2 ≤
        320 * (1 + |v|) * T * (Real.log T) ^ 4 := by
    have hQ_cont : Continuous (fun y : ℝ ↦ ‖Q y‖ ^ 2) := by
      have heq : (fun y : ℝ ↦ ‖Q y‖ ^ 2) = fun y : ℝ ↦
          ‖mollifierDirichlet X (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ^ 4 := by
        ext y; rw [← hM_sq_eq, norm_pow]; ring
      rw [heq]; exact hM_cont.pow 4
    have hrew : (fun t : ℝ ↦
        (‖mollifierDirichlet X (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ^ 2) ^ 2) =
        fun t ↦ ‖Q (t + v)‖ ^ 2 := by ext t; rw [← norm_pow, hM_sq_eq]
    have hUX2 : U + ((X ^ 2 : ℕ) : ℝ) ≤ 2 * (1 + |v|) * T := by
      dsimp only [U]; nlinarith [abs_nonneg v]
    have hlogX2 : (1 + Real.log ((X ^ 2 : ℕ) : ℝ)) ^ 4 ≤ 16 * (Real.log T) ^ 4 := by
      have h1 : 1 + Real.log ((X ^ 2 : ℕ) : ℝ) ≤ 2 * Real.log T := by
        have := Real.log_le_log (Nat.cast_pos.mpr hX2_pos) hX2_le_T; linarith
      have hnn : 0 ≤ 1 + Real.log ((X ^ 2 : ℕ) : ℝ) := by
        linarith [Real.log_nonneg (Nat.one_le_cast.mpr hX2_pos)]
      have h4 := pow_le_pow_left₀ hnn h1 4; linarith
    rw [hrew]
    calc ∫ t in (10 : ℝ)..T, ‖Q (t + v)‖ ^ 2
        ≤ ∫ y in (-U)..U, ‖Q y‖ ^ 2 :=
          intervalIntegral_shift_le_symm (v := v) hT10 hQ_cont (fun _ ↦ sq_nonneg _)
      _ ≤ 10 * (U + ((X ^ 2 : ℕ) : ℝ)) * ∑ n ∈ Finset.Icc 1 (X ^ 2), ‖b n‖ ^ 2 :=
          integral_norm_dirichletSum_sq_le (X ^ 2) b hU1
      _ ≤ 10 * (2 * (1 + |v|) * T) * (16 * (Real.log T) ^ 4) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hUX2 (by norm_num))
            (hsum_b.trans hlogX2) (by positivity) (by positivity)
      _ = 320 * (1 + |v|) * T * (Real.log T) ^ 4 := by ring
  have hζ_v2 : Continuous
      (fun t : ℝ ↦ ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ^ 2) :=
    (hζ_cont.comp (continuous_id.add continuous_const)).pow 2
  have hM_v2 : Continuous (fun t : ℝ ↦
      ‖mollifierDirichlet X (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ^ 2) :=
    (hM_cont.comp (continuous_id.add continuous_const)).pow 2
  have hcs := integral_mul_le_sqrt_mul_sqrt hT10 hζ_v2 hM_v2
    (by positivity) (by positivity) hζ_4th hM_4th
  have hcs_simpl : Real.sqrt ((C₄ * (1 + |v|) ^ 5 * T * (Real.log T) ^ 4) *
      (320 * (1 + |v|) * T * (Real.log T) ^ 4)) =
      Real.sqrt (320 * C₄) * (1 + |v|) ^ 3 * T * (Real.log T) ^ 4 := by
    have hprod_eq : (C₄ * (1 + |v|) ^ 5 * T * (Real.log T) ^ 4) *
        (320 * (1 + |v|) * T * (Real.log T) ^ 4) =
        (320 * C₄) * ((1 + |v|) ^ 3 * T * (Real.log T) ^ 4) ^ 2 := by ring
    rw [hprod_eq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]; ring
  rw [hcs_simpl] at hcs; have hpt_bd : ∀ t : ℝ,
      ‖mollifiedPsi X (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ^ 2 ≤
        2 * (‖riemannZeta (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ^ 2 *
          ‖mollifierDirichlet X (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ^ 2) + 2 := by
    intro t; set s : ℂ := ((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I
    have hs_ne1 : s ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp [s] at this
    have hpsi : ‖mollifiedPsi X s‖ ≤ ‖riemannZeta s‖ * ‖mollifierDirichlet X s‖ + 1 := by
      calc ‖mollifiedPsi X s‖ ≤ ‖riemannZeta s * mollifierDirichlet X s - 1‖ :=
            norm_mollifiedPsi_le_norm_sub_one X (by simp [s]) hs_ne1
        _ ≤ ‖riemannZeta s * mollifierDirichlet X s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖riemannZeta s‖ * ‖mollifierDirichlet X s‖ + 1 := by rw [norm_mul, norm_one]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hpsi 2
    nlinarith [sq_nonneg (‖riemannZeta s‖ * ‖mollifierDirichlet X s‖ - 1)]
  have hpsi_cont : Continuous (fun t : ℝ ↦
      ‖mollifiedPsi X (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ^ 2) := by
    refine ((continuous_iff_continuousAt.mpr fun t ↦ ?_).norm).pow 2
    have hne : (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I) ≠ -1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; norm_num at this
    exact (analyticAt_mollifiedPsi X hne).continuousAt.comp
      (f := fun u : ℝ ↦ ((1 / 2 : ℝ) : ℂ) + ((u + v : ℝ) : ℂ) * I) (by fun_prop)
  have hprod_int : IntervalIntegrable
      (fun t : ℝ ↦ 2 * (‖riemannZeta (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ^ 2 *
        ‖mollifierDirichlet X (((1 / 2 : ℝ) : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ^ 2))
      volume (10 : ℝ) T :=
    (continuous_const.mul (hζ_v2.mul hM_v2)).intervalIntegrable (μ := volume) (10 : ℝ) T
  have hint_mono := intervalIntegral.integral_mono_on hT10
    (hpsi_cont.intervalIntegrable (μ := volume) _ _)
    (hprod_int.add (continuous_const.intervalIntegrable (μ := volume) (10 : ℝ) T))
    fun t _ ↦ hpt_bd t
  rw [intervalIntegral.integral_add hprod_int intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    smul_eq_mul] at hint_mono
  have hconst_le : (T - 10) * (2 : ℝ) ≤ 2 * (1 + |v|) ^ 3 * T * (Real.log T) ^ 4 := by
    have h1 : 1 ≤ (1 + |v|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg v])
    have h2 : 1 ≤ (Real.log T) ^ 4 := one_le_pow₀ hlogT1
    have h12 : 1 ≤ (1 + |v|) ^ 3 * (Real.log T) ^ 4 := one_le_mul_of_one_le_of_one_le h1 h2
    nlinarith
  have hrhs_eq : (2 * Real.sqrt (320 * C₄) + 2) * (1 + |v|) ^ 3 * T * (Real.log T) ^ 4 =
      2 * (Real.sqrt (320 * C₄) * (1 + |v|) ^ 3 * T * (Real.log T) ^ 4) +
        2 * (1 + |v|) ^ 3 * T * (Real.log T) ^ 4 := by ring
  linarith

private lemma exp_neg_sq_mul_one_add_abs_pow_le {k : ℕ} (hk : 1 ≤ k) (v : ℝ) :
    Real.exp (-(v ^ 2)) * (1 + |v|) ^ k ≤ ((2 * (k : ℝ)) ^ k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1 : 1 + |v| ≤ 2 * (1 + v ^ 2) := by have := sq_abs v; nlinarith [sq_nonneg (1 - |v|)]
  have h2 : 1 + v ^ 2 ≤ (k : ℝ) * Real.exp (v ^ 2 / (k : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v ^ 2 / (k : ℝ))) hk_pos.le
    have hcancel : (k : ℝ) * (v ^ 2 / (k : ℝ) + 1) = v ^ 2 + (k : ℝ) := by field_simp [hk_pos.ne']
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk; linarith
  have h3 : (1 + |v|) ^ k ≤ (2 * (k : ℝ)) ^ k * Real.exp (v ^ 2) := by
    calc (1 + |v|) ^ k ≤ (2 * ((k : ℝ) * Real.exp (v ^ 2 / (k : ℝ)))) ^ k :=
          pow_le_pow_left₀ (by positivity) (h1.trans (mul_le_mul_of_nonneg_left h2 zero_le_two)) k
      _ = (2 * (k : ℝ)) ^ k * (Real.exp (v ^ 2 / (k : ℝ))) ^ k := by
          rw [mul_pow, mul_pow, mul_pow, mul_assoc]
      _ = (2 * (k : ℝ)) ^ k * Real.exp (v ^ 2) := by
          rw [← Real.exp_nat_mul]; congr 2; field_simp [hk_pos.ne']
  calc Real.exp (-(v ^ 2)) * (1 + |v|) ^ k
      ≤ Real.exp (-(v ^ 2)) * ((2 * (k : ℝ)) ^ k * Real.exp (v ^ 2)) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = (2 * (k : ℝ)) ^ k * (Real.exp (-(v ^ 2)) * Real.exp (v ^ 2)) := by ring
    _ = (2 * (k : ℝ)) ^ k := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

private lemma differentiableOn_mollifiedPsi_paired_integral (X : ℕ) {T : ℝ} (hT10 : 10 ≤ T)
    {g : ℝ → ℂ} (hg_cont : Continuous g) : DifferentiableOn ℂ (fun z : ℂ ↦
      ∫ t in (10 : ℝ)..T, mollifiedPsi X (z + (t : ℂ) * I) * g t)
      {z : ℂ | 0 < z.re} := by
  intro z₀ hz₀; have hz₀_pos : 0 < z₀.re := hz₀; set s : Set ℂ := closedBall z₀ (z₀.re / 2)
  have hs_nhds : s ∈ 𝓝 z₀ := Metric.closedBall_mem_nhds z₀ (half_pos hz₀_pos)
  have hs_re : ∀ z ∈ s, z₀.re / 2 ≤ z.re := fun z hz ↦ by
    rw [mem_closedBall, dist_eq_norm] at hz
    have hre : |z.re - z₀.re| ≤ z₀.re / 2 := (Complex.abs_re_le_norm (z - z₀)).trans hz
    linarith [(abs_le.mp hre).1]
  have hne_m1 : ∀ (z : ℂ) (t : ℝ), z ∈ s → z + (t : ℂ) * I ≠ -1 := fun z t hz h ↦ by
    have := congrArg Complex.re h; simp at this; linarith [hs_re z hz]
  set ψ' : ℂ → ℂ := deriv (mollifiedPsi X)
  have hψ_cont : ContinuousOn (fun p : ℂ × ℝ ↦ mollifiedPsi X (p.1 + (p.2 : ℂ) * I))
      (s ×ˢ Set.Icc (10 : ℝ) T) := fun p hp ↦
    ((analyticAt_mollifiedPsi X (hne_m1 p.1 p.2 hp.1)).continuousAt.comp
      (f := fun q : ℂ × ℝ ↦ q.1 + (q.2 : ℂ) * I) (by fun_prop)).continuousWithinAt
  have hψ'_cont : ContinuousOn (fun p : ℂ × ℝ ↦ ψ' (p.1 + (p.2 : ℂ) * I))
      (s ×ˢ Set.Icc (10 : ℝ) T) := fun p hp ↦
    ((analyticAt_mollifiedPsi X (hne_m1 p.1 p.2 hp.1)).deriv.continuousAt.comp
      (f := fun q : ℂ × ℝ ↦ q.1 + (q.2 : ℂ) * I) (by fun_prop)).continuousWithinAt
  have hF'_joint : ContinuousOn (fun p : ℂ × ℝ ↦ ψ' (p.1 + (p.2 : ℂ) * I) * g p.2)
      (s ×ˢ Set.Icc (10 : ℝ) T) :=
    hψ'_cont.mul (hg_cont.comp continuous_snd).continuousOn
  obtain ⟨M, hM⟩ :=
    ((isCompact_closedBall z₀ (z₀.re / 2)).prod
      isCompact_Icc).exists_bound_of_continuousOn hF'_joint
  have hF_meas : ∀ z ∈ s,
      ContinuousOn (fun t : ℝ ↦ mollifiedPsi X (z + (t : ℂ) * I) * g t) (Set.Icc (10 : ℝ) T) :=
    fun z hz ↦
      (hψ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht ↦ ⟨hz, ht⟩).mul hg_cont.continuousOn
  have hF'_meas : ContinuousOn (fun t : ℝ ↦ ψ' (z₀ + (t : ℂ) * I) * g t) (Set.Icc (10 : ℝ) T) :=
    hF'_joint.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨mem_closedBall_self (by positivity), ht⟩
  have hderiv : HasDerivAt
      (fun z : ℂ ↦ ∫ t in (10 : ℝ)..T, mollifiedPsi X (z + (t : ℂ) * I) * g t)
      (∫ t in (10 : ℝ)..T, ψ' (z₀ + (t : ℂ) * I) * g t) z₀ :=
    (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun z t ↦ mollifiedPsi X (z + (t : ℂ) * I) * g t)
      (F' := fun z t ↦ ψ' (z + (t : ℂ) * I) * g t) (x₀ := z₀) (s := s) (bound := fun _ ↦ M) hs_nhds
      (Filter.eventually_of_mem hs_nhds fun z hz ↦ by
        rw [Set.uIoc_of_le hT10]
        exact ((hF_meas z hz).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
          (μ := volume) measurableSet_Ioc)
      ((hF_meas z₀ (mem_closedBall_self (by positivity))).intervalIntegrable_of_Icc hT10)
      (by rw [Set.uIoc_of_le hT10]
          exact ((hF'_meas.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable
            (μ := volume) measurableSet_Ioc))
      (Eventually.of_forall fun t ht z hz ↦ by
        rw [Set.uIoc_of_le hT10] at ht; exact hM (z, t) ⟨hz, Set.Ioc_subset_Icc_self ht⟩)
      intervalIntegrable_const
      (Eventually.of_forall fun t _ z hz ↦ by
        have han := analyticAt_mollifiedPsi X (hne_m1 z t hz)
        have h1 : HasDerivAt (fun w : ℂ ↦ mollifiedPsi X (w + (t : ℂ) * I))
            (ψ' (z + (t : ℂ) * I)) z := by
          simpa only [Function.comp_def, id_eq, mul_one] using
            han.differentiableAt.hasDerivAt.comp z ((hasDerivAt_id z).add_const ((t : ℂ) * I))
        exact h1.mul_const (g t))).2
  exact hderiv.differentiableAt.differentiableWithinAt

private lemma norm_mollifiedPsi_vertical_line_le {X : ℕ} {T x₀ v C₀ B_base : ℝ}
    (hT10 : 10 ≤ T) (hx₀ : 0 < x₀) (hC₀ : 0 ≤ C₀) (hB_nn : 0 ≤ B_base)
    {k : ℕ} (hk : 1 ≤ k) {g : ℝ → ℂ} (hg_cont : Continuous g) {Iσ : ℝ} (hIσ_nn : 0 ≤ Iσ)
    (hg_sq : ∫ t in (10 : ℝ)..T, ‖g t‖ ^ 2 = Iσ)
    (hL2 : ∫ t in (10 : ℝ)..T,
      ‖mollifiedPsi X ((x₀ : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ ^ 2 ≤
        C₀ * (1 + |v|) ^ k * B_base) :
    ‖∫ t in (10 : ℝ)..T,
      Complex.exp ((((x₀ : ℂ) + (v : ℂ) * I) - 1) ^ 2) *
        mollifiedPsi X (((x₀ : ℂ) + (v : ℂ) * I) + (t : ℂ) * I) * g t‖ ≤
      (Real.exp ((x₀ - 1) ^ 2) * Real.sqrt (C₀ * (2 * (k : ℝ)) ^ k)) *
        Real.sqrt B_base * Real.sqrt Iσ := by
  set z : ℂ := (x₀ : ℂ) + (v : ℂ) * I
  have hexp_norm : ‖Complex.exp ((z - 1) ^ 2)‖ = Real.exp ((x₀ - 1) ^ 2 - v ^ 2) := by
    rw [Complex.norm_exp]; congr 1
    simp only [z, sq, sub_mul, mul_sub, sub_re, add_re, mul_re, add_im, mul_im, ofReal_re,
      ofReal_im, I_re, I_im, one_re, one_im]; ring
  have hψ_cont_v : Continuous (fun t : ℝ ↦
      ‖mollifiedPsi X ((x₀ : ℂ) + ((t + v : ℝ) : ℂ) * I)‖) := by
    refine Continuous.norm (continuous_iff_continuousAt.mpr fun t ↦ ?_)
    have hne : ((x₀ : ℂ) + ((t + v : ℝ) : ℂ) * I) ≠ -1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    exact (analyticAt_mollifiedPsi X hne).continuousAt.comp
      (f := fun u : ℝ ↦ (x₀ : ℂ) + ((u + v : ℝ) : ℂ) * I) (by fun_prop)
  have hcs := integral_mul_le_sqrt_mul_sqrt hT10 hψ_cont_v hg_cont.norm
    (by positivity) hIσ_nn hL2 (by rw [hg_sq])
  have hzw_eq : ∀ t : ℝ, z + (t : ℂ) * I = (x₀ : ℂ) + ((t + v : ℝ) : ℂ) * I := fun t ↦ by
    dsimp only [z]; push_cast; ring
  have hint_norm : ‖∫ t in (10 : ℝ)..T,
      Complex.exp ((z - 1) ^ 2) * mollifiedPsi X (z + (t : ℂ) * I) * g t‖ ≤
      Real.exp ((x₀ - 1) ^ 2 - v ^ 2) * ∫ t in (10 : ℝ)..T,
        ‖mollifiedPsi X ((x₀ : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ * ‖g t‖ := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun t : ℝ ↦ Complex.exp ((z - 1) ^ 2) * mollifiedPsi X (z + (t : ℂ) * I) * g t) hT10
    have hfun : (fun t : ℝ ↦ ‖Complex.exp ((z - 1) ^ 2) * mollifiedPsi X (z + (t : ℂ) * I) * g t‖) =
        fun t ↦ Real.exp ((x₀ - 1) ^ 2 - v ^ 2) *
          (‖mollifiedPsi X ((x₀ : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ * ‖g t‖) := by
      ext t; rw [norm_mul, norm_mul, hexp_norm, hzw_eq t, mul_assoc]
    rw [hfun, intervalIntegral.integral_const_mul] at h1; exact h1
  have hexp_v : Real.exp ((x₀ - 1) ^ 2 - v ^ 2) * Real.sqrt (C₀ * (1 + |v|) ^ k * B_base) ≤
      (Real.exp ((x₀ - 1) ^ 2) * Real.sqrt (C₀ * (2 * (k : ℝ)) ^ k)) * Real.sqrt B_base := by
    have h1 : Real.exp ((x₀ - 1) ^ 2 - v ^ 2) = Real.exp ((x₀ - 1) ^ 2) * Real.exp (-(v ^ 2)) := by
      rw [← Real.exp_add]; congr 1
    have h2 : Real.sqrt (C₀ * (1 + |v|) ^ k * B_base) =
        Real.sqrt (C₀ * (1 + |v|) ^ k) * Real.sqrt B_base := Real.sqrt_mul (by positivity) B_base
    have h3 : Real.exp (-(v ^ 2)) * Real.sqrt (C₀ * (1 + |v|) ^ k) ≤
        Real.sqrt (C₀ * (2 * (k : ℝ)) ^ k) := by
      have hsq_le : (Real.exp (-(v ^ 2)) * Real.sqrt (C₀ * (1 + |v|) ^ k)) ^ 2 ≤
          C₀ * (2 * (k : ℝ)) ^ k := by
        rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
        have he : Real.exp ((2 : ℕ) * -(v ^ 2)) ≤ Real.exp (-(v ^ 2)) :=
          Real.exp_le_exp.mpr (by push_cast; nlinarith [sq_nonneg v])
        have hb := exp_neg_sq_mul_one_add_abs_pow_le hk v
        calc Real.exp ((2 : ℕ) * -(v ^ 2)) * (C₀ * (1 + |v|) ^ k)
            ≤ Real.exp (-(v ^ 2)) * (C₀ * (1 + |v|) ^ k) := by gcongr
          _ = C₀ * (Real.exp (-(v ^ 2)) * (1 + |v|) ^ k) := by ring
          _ ≤ C₀ * (2 * (k : ℝ)) ^ k := by gcongr
      have hrt := Real.sqrt_le_sqrt hsq_le; rwa [Real.sqrt_sq (by positivity)] at hrt
    rw [h1, h2]
    calc Real.exp ((x₀ - 1) ^ 2) * Real.exp (-(v ^ 2)) *
          (Real.sqrt (C₀ * (1 + |v|) ^ k) * Real.sqrt B_base)
        = Real.exp ((x₀ - 1) ^ 2) * (Real.exp (-(v ^ 2)) * Real.sqrt (C₀ * (1 + |v|) ^ k)) *
            Real.sqrt B_base := by ring
      _ ≤ Real.exp ((x₀ - 1) ^ 2) * Real.sqrt (C₀ * (2 * (k : ℝ)) ^ k) * Real.sqrt B_base := by
          gcongr
  calc ‖∫ t in (10 : ℝ)..T, Complex.exp ((z - 1) ^ 2) * mollifiedPsi X (z + (t : ℂ) * I) * g t‖
      ≤ Real.exp ((x₀ - 1) ^ 2 - v ^ 2) * ∫ t in (10 : ℝ)..T,
          ‖mollifiedPsi X ((x₀ : ℂ) + ((t + v : ℝ) : ℂ) * I)‖ * ‖g t‖ := hint_norm
    _ ≤ Real.exp ((x₀ - 1) ^ 2 - v ^ 2) *
          (Real.sqrt (C₀ * (1 + |v|) ^ k * B_base) * Real.sqrt Iσ) := by
        rw [Real.sqrt_mul (by positivity) Iσ] at hcs
        exact mul_le_mul_of_nonneg_left hcs (Real.exp_pos _).le
    _ = (Real.exp ((x₀ - 1) ^ 2 - v ^ 2) * Real.sqrt (C₀ * (1 + |v|) ^ k * B_base)) *
          Real.sqrt Iσ := by ring
    _ ≤ (Real.exp ((x₀ - 1) ^ 2) * Real.sqrt (C₀ * (2 * (k : ℝ)) ^ k)) *
          Real.sqrt B_base * Real.sqrt Iσ :=
        mul_le_mul_of_nonneg_right hexp_v (Real.sqrt_nonneg _)

/-- Hadamard three-lines $L^2$ interpolation for `mollifiedPsi X` across
$\frac{1}{2} \le \mathrm{Re}(z) \le \frac{3}{2}$:
$\int_{10}^T \|\psi_X(\sigma + i t)\|^2\,\mathrm{d}t \ll T^{3/2 - \sigma} (\log T)^4$. -/
theorem exists_integral_norm_mollifiedPsi_strip_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T σ : ℝ), Real.exp 10 ≤ T → 1 / 2 ≤ σ → σ ≤ 3 / 2 →
      ∫ t in (10 : ℝ)..T,
        ‖mollifiedPsi (Nat.floor (T ^ (1 / 2 : ℝ)))
          ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
        C * T ^ (3 / 2 - σ) * (Real.log T) ^ 4 := by
  obtain ⟨C₁, hC₁, hhalf⟩ := exists_integral_norm_mollifiedPsi_half_sq_le
  obtain ⟨C₂, hC₂, hthree⟩ := exists_integral_norm_mollifiedPsi_three_halves_sq_le
  set K₁ : ℝ := Real.exp ((1 / 2 - 1 : ℝ) ^ 2) * Real.sqrt (C₁ * (2 * (3 : ℝ)) ^ 3)
  set K₂ : ℝ := Real.exp ((3 / 2 - 1 : ℝ) ^ 2) * Real.sqrt (C₂ * (2 * (1 : ℝ)) ^ 1)
  refine ⟨(max K₁ K₂) ^ 2 + 1, by positivity, fun T σ hT hσ_lo hσ_hi ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 10) hT
  have hT10 : 10 ≤ T := by linarith [Real.add_one_le_exp 10]
  set X : ℕ := Nat.floor (T ^ (1 / 2 : ℝ))
  set g : ℝ → ℂ := fun t ↦ star (mollifiedPsi X ((σ : ℂ) + (t : ℂ) * I))
  set Iσ : ℝ := ∫ t in (10 : ℝ)..T, ‖mollifiedPsi X ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2
  have hg_cont : Continuous g := by
    refine Continuous.star (continuous_iff_continuousAt.mpr fun t ↦ ?_)
    have hne : ((σ : ℂ) + (t : ℂ) * I) ≠ -1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    exact (analyticAt_mollifiedPsi X hne).continuousAt.comp
      (f := fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * I) (by fun_prop)
  have hIσ_nn : 0 ≤ Iσ := intervalIntegral.integral_nonneg hT10 fun _ _ ↦ sq_nonneg _
  have hg_sq : ∫ t in (10 : ℝ)..T, ‖g t‖ ^ 2 = Iσ :=
    intervalIntegral.integral_congr fun t _ ↦ by simp [g]
  set Φ : ℂ → ℂ := fun z ↦
    ∫ t in (10 : ℝ)..T, Complex.exp ((z - 1) ^ 2) * mollifiedPsi X (z + (t : ℂ) * I) * g t
  have hΦ_eq_mul : Φ = fun z : ℂ ↦
      Complex.exp ((z - 1) ^ 2) * ∫ t in (10 : ℝ)..T, mollifiedPsi X (z + (t : ℂ) * I) * g t := by
    ext z; dsimp only [Φ]; simp_rw [mul_assoc]; exact intervalIntegral.integral_const_mul _ _
  have hΦ_diff : DifferentiableOn ℂ Φ {z : ℂ | 0 < z.re} := by
    rw [hΦ_eq_mul]
    exact ((Complex.differentiable_exp.comp
      ((differentiable_id.sub_const 1).pow 2)).differentiableOn).mul
      (differentiableOn_mollifiedPsi_paired_integral X hT10 hg_cont)
  have hd_cl : DiffContOnCl ℂ Φ (Complex.HadamardThreeLines.verticalStrip (1 / 2) (3 / 2)) := by
    have hsub : Complex.HadamardThreeLines.verticalClosedStrip (1 / 2) (3 / 2) ⊆
        {z : ℂ | 0 < z.re} := fun z hz ↦ by
      simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage,
        Set.mem_Icc] at hz
      simp only [Set.mem_ofPred_eq]; linarith [hz.1]
    have hcl_sub : closure (Complex.HadamardThreeLines.verticalStrip (1 / 2) (3 / 2)) ⊆
        Complex.HadamardThreeLines.verticalClosedStrip (1 / 2) (3 / 2) :=
      IsClosed.closure_subset_iff (isClosed_Icc.preimage Complex.continuous_re) |>.mpr
        (Set.preimage_mono Set.Ioo_subset_Icc_self)
    refine ⟨hΦ_diff.mono ((Set.preimage_mono Set.Ioo_subset_Icc_self).trans hsub),
      hΦ_diff.continuousOn.mono (hcl_sub.trans hsub)⟩
  obtain ⟨Cζ, Aζ, hCζ, hAζ, hstrip_ζ⟩ := exists_norm_riemannZeta₁_le_on_strip (1 / 2) (3 / 2)
  set A_nat : ℕ := Nat.ceil Aζ + 1
  have hA_le : Aζ ≤ (A_nat : ℝ) := (Nat.le_ceil Aζ).trans (by exact_mod_cast Nat.le_succ _)
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
  have hB : BddAbove ((norm ∘ Φ) ''
      Complex.HadamardThreeLines.verticalClosedStrip (1 / 2) (3 / 2)) := by
    set B₀ : ℝ := (T - 10) * (Real.exp (1 / 4) *
      (2 * (Cζ * (2 * Real.sqrt X) * (2 + T) ^ A_nat + (5 / 2 + T))) *
      ((2 * (A_nat : ℝ)) ^ A_nat) * max 1 Mg)
    refine ⟨B₀, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, Set.mem_Icc] at hz
    have hexp_le : ‖Complex.exp ((z - 1) ^ 2)‖ ≤ Real.exp (1 / 4) * Real.exp (-(z.im ^ 2)) := by
      rw [Complex.norm_exp, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hre_sq : (z.re - 1) ^ 2 ≤ 1 / 4 := by nlinarith [hz.1, hz.2]
      have hre_eq : ((z - 1) ^ 2).re = (z.re - 1) ^ 2 - z.im ^ 2 := by
        simp only [sq, sub_mul, mul_sub, sub_re, mul_re, one_re, one_im]; ring
      linarith
    have hpt : ∀ t ∈ Set.uIoc (10 : ℝ) T,
        ‖Complex.exp ((z - 1) ^ 2) * mollifiedPsi X (z + (t : ℂ) * I) * g t‖ ≤
          Real.exp (1 / 4) * (2 * (Cζ * (2 * Real.sqrt X) * (2 + T) ^ A_nat + (5 / 2 + T))) *
            ((2 * (A_nat : ℝ)) ^ A_nat) * max 1 Mg := by
      intro t ht; rw [Set.uIoc_of_le hT10] at ht
      set w : ℂ := z + (t : ℂ) * I
      have hw_im : |w.im| ≤ |z.im| + T := by
        have him : w.im = z.im + t := by simp [w]
        rw [him]; exact (abs_add_le z.im t).trans
          (by linarith [abs_of_pos (by linarith [ht.1] : 0 < t), ht.2])
      have hζ1 : ‖riemannZeta₁ w‖ ≤ Cζ * ((2 + T) ^ A_nat * (1 + |z.im|) ^ A_nat) := by
        have h1 := hstrip_ζ w (by simp [w]; linarith [hz.1]) (by simp [w]; linarith [hz.2])
        have h2 : (2 + |w.im|) ^ Aζ ≤ (2 + |w.im|) ^ (A_nat : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg w.im]) hA_le
        have h4 : (2 + |w.im|) ^ A_nat ≤ ((2 + T) * (1 + |z.im|)) ^ A_nat :=
          pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg z.im]) A_nat
        rw [Real.rpow_natCast] at h2; rw [mul_pow] at h4
        exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h4) hCζ.le)
      have hM : ‖mollifierDirichlet X w‖ ≤ 2 * Real.sqrt X :=
        norm_mollifierDirichlet_le_two_sqrt (by simp [w]; linarith [hz.1])
      have hw1 : ‖w - 1‖ ≤ (5 / 2 + T) * (1 + |z.im|) := by
        have hre : |w.re - 1| ≤ 1 := by
          rw [abs_le]; constructor <;> simp [w] <;> linarith [hz.1, hz.2]
        have hnorm := Complex.norm_le_abs_re_add_abs_im (w - 1)
        simp only [sub_re, one_re, sub_im, one_im, sub_zero] at hnorm
        nlinarith [abs_nonneg z.im]
      have hw_den : (1 / 2 : ℝ) ≤ ‖w + 1‖ := by
        have hre : 3 / 2 ≤ (w + 1).re := by simp [w]; linarith [hz.1]
        have habs : |(w + 1).re| = (w + 1).re := abs_of_pos (by linarith)
        exact (by linarith : (1 / 2 : ℝ) ≤ |(w + 1).re|).trans (Complex.abs_re_le_norm _)
      have hψ_w : ‖mollifiedPsi X w‖ ≤
          2 * (Cζ * (2 * Real.sqrt X) * (2 + T) ^ A_nat + (5 / 2 + T)) * (1 + |z.im|) ^ A_nat := by
        rw [mollifiedPsi_def, norm_div]
        have h1 : (1 + |z.im|) ^ (1 : ℕ) ≤ (1 + |z.im|) ^ A_nat :=
          pow_le_pow_right₀ (by linarith [abs_nonneg z.im]) (by omega)
        rw [pow_one] at h1
        have hnum : ‖riemannZeta₁ w * mollifierDirichlet X w - (w - 1)‖ ≤
            (Cζ * (2 * Real.sqrt X) * (2 + T) ^ A_nat + (5 / 2 + T)) * (1 + |z.im|) ^ A_nat := by
          calc ‖riemannZeta₁ w * mollifierDirichlet X w - (w - 1)‖
              ≤ ‖riemannZeta₁ w‖ * ‖mollifierDirichlet X w‖ + ‖w - 1‖ := by
                simpa [norm_mul] using norm_sub_le (riemannZeta₁ w * mollifierDirichlet X w) (w - 1)
            _ ≤ (Cζ * ((2 + T) ^ A_nat * (1 + |z.im|) ^ A_nat)) * (2 * Real.sqrt X) +
                  (5 / 2 + T) * (1 + |z.im|) ^ A_nat :=
                add_le_add (mul_le_mul hζ1 hM (norm_nonneg _) (by positivity))
                  (hw1.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
            _ = (Cζ * (2 * Real.sqrt X) * (2 + T) ^ A_nat + (5 / 2 + T)) *
                  (1 + |z.im|) ^ A_nat := by ring
        calc ‖riemannZeta₁ w * mollifierDirichlet X w - (w - 1)‖ / ‖w + 1‖
            ≤ ((Cζ * (2 * Real.sqrt X) * (2 + T) ^ A_nat + (5 / 2 + T)) *
                (1 + |z.im|) ^ A_nat) / (1 / 2) :=
              div_le_div₀ (by positivity) hnum (by norm_num) hw_den
          _ = 2 * (Cζ * (2 * Real.sqrt X) * (2 + T) ^ A_nat + (5 / 2 + T)) *
                (1 + |z.im|) ^ A_nat := by ring
      have hg_t : ‖g t‖ ≤ max 1 Mg := (hMg t (Set.Ioc_subset_Icc_self ht)).trans (le_max_right _ _)
      have hexp_poly := exp_neg_sq_mul_one_add_abs_pow_le (show 1 ≤ A_nat by omega) z.im
      rw [norm_mul, norm_mul]
      calc ‖Complex.exp ((z - 1) ^ 2)‖ * ‖mollifiedPsi X w‖ * ‖g t‖
          ≤ (Real.exp (1 / 4) * Real.exp (-(z.im ^ 2))) *
              (2 * (Cζ * (2 * Real.sqrt X) * (2 + T) ^ A_nat + (5 / 2 + T)) *
                (1 + |z.im|) ^ A_nat) * max 1 Mg := by gcongr
        _ = Real.exp (1 / 4) *
              (2 * (Cζ * (2 * Real.sqrt X) * (2 + T) ^ A_nat + (5 / 2 + T))) *
              (Real.exp (-(z.im ^ 2)) * (1 + |z.im|) ^ A_nat) * max 1 Mg := by ring
        _ ≤ Real.exp (1 / 4) *
              (2 * (Cζ * (2 * Real.sqrt X) * (2 + T) ^ A_nat + (5 / 2 + T))) *
              ((2 * (A_nat : ℝ)) ^ A_nat) * max 1 Mg := by gcongr
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (by linarith : 0 ≤ T - 10), mul_comm _ (T - 10)] at hnorm_int
    exact hnorm_int
  have hleft : ∀ z ∈ Complex.re ⁻¹' {(1 / 2 : ℝ)},
      ‖Φ z‖ ≤ K₁ * Real.sqrt (T * (Real.log T) ^ 4) * Real.sqrt Iσ := by
    intro z hz
    have hre : z.re = 1 / 2 := by simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hz
    have hz_eq : z = ((1 / 2 : ℝ) : ℂ) + (z.im : ℂ) * I := by
      apply Complex.ext
      · simpa using hre
      · simp
    rw [hz_eq]
    exact norm_mollifiedPsi_vertical_line_le (x₀ := 1 / 2) (k := 3) (B_base := T * (Real.log T) ^ 4)
      hT10 (by norm_num) hC₁.le (by positivity) (by omega) hg_cont hIσ_nn hg_sq
      (by simpa only [mul_assoc] using hhalf T z.im hT)
  have hright : ∀ z ∈ Complex.re ⁻¹' {(3 / 2 : ℝ)},
      ‖Φ z‖ ≤ K₂ * Real.sqrt ((Real.log T) ^ 4) * Real.sqrt Iσ := by
    intro z hz
    have hre : z.re = 3 / 2 := by simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hz
    have hz_eq : z = ((3 / 2 : ℝ) : ℂ) + (z.im : ℂ) * I := by
      apply Complex.ext
      · simpa using hre
      · simp
    rw [hz_eq]
    dsimp only [Φ, K₂]
    simpa only [X, Nat.cast_one] using
      norm_mollifiedPsi_vertical_line_le (x₀ := (3 / 2 : ℝ)) (k := 1) (B_base := (Real.log T) ^ 4)
        hT10 (by norm_num) hC₂.le (by positivity) (by omega) hg_cont hIσ_nn hg_sq
        (by rw [pow_one]; exact hthree T z.im hT)
  have hmem_strip : (σ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip (1 / 2) (3 / 2) := by
    simp only [Complex.HadamardThreeLines.verticalClosedStrip, Set.mem_preimage, ofReal_re,
      Set.mem_Icc]
    exact ⟨hσ_lo, hσ_hi⟩
  have hhad := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip'
    (by norm_num : (1 / 2 : ℝ) < 3 / 2) hmem_strip hd_cl hB hleft hright
  have hexp1 : 1 - (((σ : ℂ)).re - 1 / 2) / (3 / 2 - 1 / 2) = 3 / 2 - σ := by
    simp only [ofReal_re]; ring
  have hexp2 : (((σ : ℂ)).re - 1 / 2) / (3 / 2 - 1 / 2) = σ - 1 / 2 := by
    simp only [ofReal_re]; ring
  rw [hexp1, hexp2] at hhad
  have hΦ_eval : Iσ ≤ ‖Φ (σ : ℂ)‖ := by
    have hfun : (fun t : ℝ ↦
        Complex.exp (((σ : ℂ) - 1) ^ 2) * mollifiedPsi X ((σ : ℂ) + (t : ℂ) * I) * g t) =
        fun t : ℝ ↦ (((Real.exp ((σ - 1) ^ 2) *
          ‖mollifiedPsi X ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) : ℝ) : ℂ) := by
      ext t
      have hexp_real : Complex.exp (((σ : ℂ) - 1) ^ 2) = ((Real.exp ((σ - 1) ^ 2) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_pow, Complex.ofReal_exp]
      have hmul_conj : mollifiedPsi X ((σ : ℂ) + (t : ℂ) * I) * g t =
          ((‖mollifiedPsi X ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) := by
        dsimp only [g]
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [mul_assoc, hexp_real, hmul_conj, Complex.ofReal_mul]
    have hΦ_eq : Φ (σ : ℂ) = ((Real.exp ((σ - 1) ^ 2) * Iσ : ℝ) : ℂ) := by
      dsimp only [Φ]
      rw [hfun, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
        Complex.ofReal_mul]
    rw [hΦ_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith [Real.one_le_exp (sq_nonneg (σ - 1))]
  set K : ℝ := max K₁ K₂
  have hrhs_le : (K₁ * Real.sqrt (T * (Real.log T) ^ 4) * Real.sqrt Iσ) ^ (3 / 2 - σ) *
      (K₂ * Real.sqrt ((Real.log T) ^ 4) * Real.sqrt Iσ) ^ (σ - 1 / 2) ≤
      K * (T ^ (3 / 2 - σ) * (Real.log T) ^ 4) ^ (1 / 2 : ℝ) * Real.sqrt Iσ := by
    have hK_pow : K ^ (3 / 2 - σ) * K ^ (σ - 1 / 2) = K := by
      rw [← Real.rpow_add (by positivity)]; norm_num
    have hI_pow : Real.sqrt Iσ ^ (3 / 2 - σ) * Real.sqrt Iσ ^ (σ - 1 / 2) = Real.sqrt Iσ := by
      rcases eq_or_lt_of_le (Real.sqrt_nonneg Iσ) with h0 | hpos
      · rcases eq_or_lt_of_le hσ_hi with rfl | hσ_lt
        · norm_num [← h0]
        · rw [← h0, Real.zero_rpow (by linarith), zero_mul]
      · rw [← Real.rpow_add hpos]; norm_num
    have hTL_pow : (Real.sqrt (T * (Real.log T) ^ 4)) ^ (3 / 2 - σ) *
        (Real.sqrt ((Real.log T) ^ 4)) ^ (σ - 1 / 2) =
        (T ^ (3 / 2 - σ) * (Real.log T) ^ 4) ^ (1 / 2 : ℝ) := by
      have hlog4_pos : 0 < (Real.log T) ^ 4 := pow_pos (Real.log_pos (by linarith)) 4
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity), Real.mul_rpow hT_pos.le hlog4_pos.le]
      calc (T ^ ((1 / 2 : ℝ) * (3 / 2 - σ)) * ((Real.log T) ^ 4) ^ ((1 / 2 : ℝ) * (3 / 2 - σ))) *
            ((Real.log T) ^ 4) ^ ((1 / 2 : ℝ) * (σ - 1 / 2))
          = (T ^ (3 / 2 - σ)) ^ (1 / 2 : ℝ) *
              (((Real.log T) ^ 4) ^ ((1 / 2 : ℝ) * (3 / 2 - σ)) *
                ((Real.log T) ^ 4) ^ ((1 / 2 : ℝ) * (σ - 1 / 2))) := by
            rw [← Real.rpow_mul hT_pos.le (3 / 2 - σ) (1 / 2 : ℝ), mul_comm (3 / 2 - σ)]; ring
        _ = (T ^ (3 / 2 - σ)) ^ (1 / 2 : ℝ) * ((Real.log T) ^ 4) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_add hlog4_pos]; congr 2; ring
        _ = (T ^ (3 / 2 - σ) * (Real.log T) ^ 4) ^ (1 / 2 : ℝ) := by
            rw [← Real.mul_rpow (by positivity) hlog4_pos.le]
    have hs1 : (K₁ * Real.sqrt (T * (Real.log T) ^ 4) * Real.sqrt Iσ) ^ (3 / 2 - σ) =
        K₁ ^ (3 / 2 - σ) * (Real.sqrt (T * (Real.log T) ^ 4)) ^ (3 / 2 - σ) *
          Real.sqrt Iσ ^ (3 / 2 - σ) := by
      rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),
        Real.mul_rpow (by positivity) (by positivity)]
    have hs2 : (K₂ * Real.sqrt ((Real.log T) ^ 4) * Real.sqrt Iσ) ^ (σ - 1 / 2) =
        K₂ ^ (σ - 1 / 2) * (Real.sqrt ((Real.log T) ^ 4)) ^ (σ - 1 / 2) *
          Real.sqrt Iσ ^ (σ - 1 / 2) := by
      rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg _),
        Real.mul_rpow (by positivity) (by positivity)]
    rw [hs1, hs2]
    calc (K₁ ^ (3 / 2 - σ) * (Real.sqrt (T * (Real.log T) ^ 4)) ^ (3 / 2 - σ) *
            Real.sqrt Iσ ^ (3 / 2 - σ)) *
          (K₂ ^ (σ - 1 / 2) * (Real.sqrt ((Real.log T) ^ 4)) ^ (σ - 1 / 2) *
            Real.sqrt Iσ ^ (σ - 1 / 2))
        ≤ (K ^ (3 / 2 - σ) * (Real.sqrt (T * (Real.log T) ^ 4)) ^ (3 / 2 - σ) *
            Real.sqrt Iσ ^ (3 / 2 - σ)) *
          (K ^ (σ - 1 / 2) * (Real.sqrt ((Real.log T) ^ 4)) ^ (σ - 1 / 2) *
            Real.sqrt Iσ ^ (σ - 1 / 2)) := by
          have hk1 := Real.rpow_le_rpow (by positivity) (le_max_left K₁ K₂)
            (by linarith : 0 ≤ 3 / 2 - σ)
          have hk2 := Real.rpow_le_rpow (by positivity) (le_max_right K₁ K₂)
            (by linarith : 0 ≤ σ - 1 / 2)
          gcongr
      _ = (K ^ (3 / 2 - σ) * K ^ (σ - 1 / 2)) *
            ((Real.sqrt (T * (Real.log T) ^ 4)) ^ (3 / 2 - σ) *
              (Real.sqrt ((Real.log T) ^ 4)) ^ (σ - 1 / 2)) *
            (Real.sqrt Iσ ^ (3 / 2 - σ) * Real.sqrt Iσ ^ (σ - 1 / 2)) := by ring
      _ = K * (T ^ (3 / 2 - σ) * (Real.log T) ^ 4) ^ (1 / 2 : ℝ) * Real.sqrt Iσ := by
          rw [hK_pow, hTL_pow, hI_pow]
  have hIσ_bound : Iσ ≤ K ^ 2 * T ^ (3 / 2 - σ) * (Real.log T) ^ 4 := by
    have h1 : Iσ ≤ K * (T ^ (3 / 2 - σ) * (Real.log T) ^ 4) ^ (1 / 2 : ℝ) * Real.sqrt Iσ :=
      hΦ_eval.trans (hhad.trans hrhs_le)
    rcases eq_or_lt_of_le (Real.sqrt_nonneg Iσ) with h0 | hpos
    · have hI0 : Iσ = 0 := by have := Real.sq_sqrt hIσ_nn; rw [← h0] at this; linarith
      rw [hI0]; positivity
    · have hI_eq : Iσ = Real.sqrt Iσ * Real.sqrt Iσ := (Real.mul_self_sqrt hIσ_nn).symm
      conv_lhs at h1 => rw [hI_eq]
      have hrt := le_of_mul_le_mul_right h1 hpos
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg Iσ) hrt 2
      rw [Real.sq_sqrt hIσ_nn, mul_pow, ← Real.rpow_natCast
        ((T ^ (3 / 2 - σ) * (Real.log T) ^ 4) ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul (by positivity)] at hsq
      norm_num at hsq; linarith
  calc Iσ ≤ K ^ 2 * T ^ (3 / 2 - σ) * (Real.log T) ^ 4 := hIσ_bound
    _ ≤ ((max K₁ K₂) ^ 2 + 1) * T ^ (3 / 2 - σ) * (Real.log T) ^ 4 := by
        dsimp only [K]; gcongr; linarith

end Papers.arxiv_2502_15364

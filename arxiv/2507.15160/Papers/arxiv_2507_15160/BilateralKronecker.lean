module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "A Resolvent Approach
   to Generalized Lambert Series and $q$-Series Identities", arXiv:2507.15160 (v2),
   https://arxiv.org/abs/2507.15160. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.JacobiTheta.TrigTheta

import PaperLib.NumberTheory.ModularForms.JacobiTheta.JordanKronecker

/-!
# Bilateral Generalized Lambert Series and Kronecker's Theta Identity (Sections 2 & 7)

This module formalizes the Jacobi theta formulas from Section 2 and the bilateral generalized
Lambert definitions and Kronecker-type theta identities from Section 7 of Ronald Orozco López,
*"A Resolvent Approach to Generalized Lambert Series and $q$-Series Identities"*
(`arXiv:2507.15160v2`), under standard Lean axioms.

## Main declarations

* `jacobiTheta₁_series`, `jacobiTheta₁_product`: series and $q$-Pochhammer infinite-product
  representations of the odd Jacobi theta function $\theta_1(z \mid \tau)$ for $\mathrm{Im}\,\tau >
  0$.
* `bilateralGenLambert`, `bilateralGenLambertMehler`, `bilateralGenLambertRogers`: bilateral
  generalized Lambert, bilateral generalized Lambert–Mehler, and bilateral generalized
  Lambert–Rogers series.
* `summable_kroneckerKernel`, `kroneckerKernel_eq`: summability and infinite $q$-Pochhammer
  evaluation of the Kronecker kernel $\sum_{n \in \mathbb{Z}} z^n / (1 - a q^n)$ on
  $0 < \lVert q \rVert < \lVert z \rVert < 1$.
* `kroneckerFunction`, `summable_kroneckerIdentity`, `kroneckerIdentity`: the Kronecker
  function $K_y(z \mid \tau)$ and summability / value of Kronecker's bilateral Lambert
  identity expressing $\sum_{n \in \mathbb{Z}} e^{2niy} / (1 - q^n e^{2iz})$ as
  $(i/2) K_y(z \mid \tau)$.

## Source correspondence

* Section 2 (`main.tex:245–249`): Eq. (6) (`jacobiTheta₁_series`) and Eq. (7)
  (`jacobiTheta₁_product`).
* Section 7.1–7.2 (`main.tex:674–682, 772–778, 823–829`): Definitions 6–8
  (`bilateralGenLambert`, `bilateralGenLambertMehler`, `bilateralGenLambertRogers`).
* Section 7.3 (`main.tex:884–909`): Step 1 Eq. (65)
  (`summable_kroneckerKernel`, `kroneckerKernel_eq`), and Step 2 Eqs. (66)–(67)
  (`kroneckerFunction`, `summable_kroneckerIdentity`, `kroneckerIdentity`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_15160

/-! ### Jacobi theta series and infinite product representations -/

/-- Series representation of the odd Jacobi theta function $\theta_1(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$:
$\theta_1(z \mid \tau) =
  2 \sum_{n=0}^{\infty} (-1)^n e^{2\pi i (2n+1)^2 \tau / 8} \sin((2n+1)z)$. -/
theorem jacobiTheta₁_series {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₁ z τ =
      2 * ∑' n : ℕ,
        (-1 : ℂ) ^ n *
          Complex.exp (2 * Real.pi * Complex.I * (2 * n + 1 : ℂ) ^ 2 * τ / 8) *
          Complex.sin ((2 * n + 1 : ℂ) * z) :=
  jacobiTheta₁_eq_two_mul_tsum_sq hτ z

/-- Infinite $q$-Pochhammer product representation of $\theta_1(z \mid \tau)$ for
$\mathrm{Im}\,\tau > 0$ with $q = e^{2\pi i \tau}$:
$\theta_1(z \mid \tau) =
  2 q^{1/8} \sin z \, (q; q)_\infty (q e^{2iz}; q)_\infty (q e^{-2iz}; q)_\infty$. -/
theorem jacobiTheta₁_product {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    jacobiTheta₁ z τ =
      2 * Complex.exp (2 * Real.pi * Complex.I * τ / 8) * Complex.sin z *
        TauCeti.qPochhammerInf (Complex.exp (2 * Real.pi * Complex.I * τ))
          (Complex.exp (2 * Real.pi * Complex.I * τ)) *
        TauCeti.qPochhammerInf
          (Complex.exp (2 * Real.pi * Complex.I * τ) * Complex.exp (2 * Complex.I * z))
          (Complex.exp (2 * Real.pi * Complex.I * τ)) *
        TauCeti.qPochhammerInf
          (Complex.exp (2 * Real.pi * Complex.I * τ) * Complex.exp (-2 * Complex.I * z))
          (Complex.exp (2 * Real.pi * Complex.I * τ)) :=
  jacobiTheta₁_eq_two_sin_mul_qPochhammerInf hτ z

/-! ### Bilateral generalized Lambert definitions -/

/-- Bilateral generalized Lambert series associated with $\{a_n\}_{n \in \mathbb{Z}}$:
$\sum_{n=-\infty}^{\infty} a_n \frac{x^{n+1}}{x - q^n y} z^n$. -/
@[expose] noncomputable def bilateralGenLambert (a : ℤ → ℂ) (x y z q : ℂ) : ℂ :=
  ∑' n : ℤ, a n * (x ^ (n + 1) / (x - q ^ n * y)) * z ^ n

/-- Bilateral generalized Lambert–Mehler series associated with $\{a_n\}_{n \in \mathbb{Z}}$:
$\sum_{n=-\infty}^{\infty} a_n \frac{x^{n+1}}{x - q^n y} \cdot \frac{z^{n+1}}{z - q^n w} t^n$. -/
@[expose] noncomputable def bilateralGenLambertMehler (a : ℤ → ℂ) (x y z w t q : ℂ) : ℂ :=
  ∑' n : ℤ, a n * (x ^ (n + 1) / (x - q ^ n * y)) * (z ^ (n + 1) / (z - q ^ n * w)) * t ^ n

/-- Bilateral generalized Lambert–Rogers double series associated with $\{a_n\}$ and $\{b_m\}$:
$\sum_{n=-\infty}^{\infty} \sum_{m=-\infty}^{\infty}
  a_n b_m \frac{x^{n+m+1}}{x - q^{n+m} y} t^n s^m$. -/
@[expose] noncomputable def bilateralGenLambertRogers (a b : ℤ → ℂ) (x y t s q : ℂ) : ℂ :=
  ∑' n : ℤ, ∑' m : ℤ,
    a n * b m * (x ^ (n + m + 1) / (x - q ^ (n + m) * y)) * t ^ n * s ^ m

/-! ### Kronecker kernel and Kronecker theta identity -/

/-- Summability of the bilateral Kronecker kernel $\sum_{n \in \mathbb{Z}} z^n / (1 - a q^n)$
for $q \neq 0$, $\lVert q \rVert < \lVert z \rVert < 1$, and $a \neq 0$. -/
theorem summable_kroneckerKernel {q z a : ℂ} (hq0 : q ≠ 0) (hqz : ‖q‖ < ‖z‖)
    (hz1 : ‖z‖ < 1) (ha0 : a ≠ 0) :
    Summable fun n : ℤ ↦ z ^ n / (1 - a * q ^ n) :=
  Complex.summable_zpow_div_one_sub_mul_zpow (norm_pos_iff.mpr hq0) hqz hz1 ha0

/-- Infinite $q$-Pochhammer evaluation of the bilateral Kronecker kernel for $q \neq 0$,
$\lVert q \rVert < \lVert z \rVert < 1$, $a \neq 0$, and $a \notin q^{\mathbb{Z}}$:
$\sum_{n \in \mathbb{Z}} \frac{z^n}{1 - a q^n} =
  \frac{(q; q)_\infty^2 (az, q/(az); q)_\infty}{(a, q/a, z, q/z; q)_\infty}$. -/
theorem kroneckerKernel_eq {q z a : ℂ} (hq0 : q ≠ 0) (hqz : ‖q‖ < ‖z‖) (hz1 : ‖z‖ < 1)
    (ha0 : a ≠ 0) (haq : ∀ n : ℤ, a ≠ q ^ n) :
    (∑' n : ℤ, z ^ n / (1 - a * q ^ n)) =
      TauCeti.qPochhammerInf q q ^ 2 *
        TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (q / (a * z)) q /
        (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (q / a) q *
          TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf (q / z) q) := by
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hq1 : ‖q‖ < 1 := hqz.trans hz1
  have hden : ∀ n : ℤ, 1 - a * q ^ n ≠ 0 := by
    intro n h
    apply haq (-n)
    have hmul : a * q ^ n = 1 := (sub_eq_zero.mp h).symm
    calc a = a * (q ^ n * q ^ (-n)) := by
          rw [← zpow_add₀ hq0, add_neg_cancel, zpow_zero, mul_one]
      _ = (a * q ^ n) * q ^ (-n) := by ring
      _ = q ^ (-n) := by rw [hmul, one_mul]
  have hjk := Complex.tsum_jordan_kronecker hq_pos hqz hz1 ha0 hden
  have hqq : (∏' n : ℕ, (1 - q ^ (n + 1))) = TauCeti.qPochhammerInf q q := by
    rw [TauCeti.qPochhammerInf_def]
    simpa only [mul_one] using TauCeti.tprod_one_sub_pow_mul_eq hq1 (1 : ℂ)
  rw [hjk, hqq, TauCeti.qTheta_eq_qPochhammerInf_mul hq1 (a * z),
    TauCeti.qTheta_eq_qPochhammerInf_mul hq1 a,
    TauCeti.qTheta_eq_qPochhammerInf_mul hq1 z]
  simp only [← div_eq_mul_inv]
  congr 1 <;> ring

/-- The Kronecker theta function
$K_y(z \mid \tau) = \frac{\theta_1'(0 \mid \tau)\,\theta_1(z + y \mid \tau)}
  {\theta_1(z \mid \tau)\,\theta_1(y \mid \tau)}$. -/
@[expose] noncomputable def kroneckerFunction (y z τ : ℂ) : ℂ :=
  deriv (fun w ↦ jacobiTheta₁ w τ) 0 * jacobiTheta₁ (z + y) τ /
    (jacobiTheta₁ z τ * jacobiTheta₁ y τ)

/-- Vanishing of `kroneckerFunction y z τ` when $\theta_1(z + y \mid \tau) = 0$. -/
theorem kroneckerFunction_eq_zero_of_theta_add_eq_zero {y z τ : ℂ}
    (h : jacobiTheta₁ (z + y) τ = 0) :
    kroneckerFunction y z τ = 0 := by
  simp [kroneckerFunction, h]

private lemma ne_zpow_of_jacobiTheta₁_ne_zero {τ z : ℂ} (hτ : 0 < τ.im)
    (hz : jacobiTheta₁ z τ ≠ 0) (n : ℤ) :
    Complex.exp (2 * Complex.I * z) ≠ Complex.exp (2 * Real.pi * Complex.I * τ) ^ n := by
  intro heq
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
  set w : ℂ := Complex.exp (2 * Complex.I * z)
  have hq_norm : ‖q‖ < 1 := by
    rw [Complex.norm_exp]
    have hre : (2 * Real.pi * Complex.I * τ).re = -(2 * Real.pi * τ.im) := by
      simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    rw [hre]
    exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos, hτ])
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have hzero : jacobiTheta₁ z τ = 0 := by
    rw [jacobiTheta₁_eq_mul_qPochhammerInf_exp hτ z]
    rcases le_or_gt n 0 with hn | hn
    · let m : ℕ := (-n).toNat
      have hm : n = -(m : ℤ) := by
        have hm' : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (neg_nonneg.mpr hn)
        omega
      have hwq : w * q ^ m = 1 := by
        rw [heq, hm, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero m hq0)]
      have hpoch : TauCeti.qPochhammerInf w q = 0 := by
        rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq_norm w (m + 1)]
        have hfin : TauCeti.qPochhammer w q (m + 1) = 0 :=
          TauCeti.qPochhammer_eq_zero_iff.mpr ⟨m, Nat.lt_succ_self m, hwq⟩
        rw [hfin, zero_mul]
      rw [hpoch, mul_zero, zero_mul]
    · let m : ℕ := (n - 1).toNat
      have hm : n = ((m + 1 : ℕ) : ℤ) := by
        have hm' : ((n - 1).toNat : ℤ) = n - 1 := Int.toNat_of_nonneg (by omega)
        omega
      have hqw : (q * Complex.exp (-2 * Complex.I * z)) * q ^ m = 1 := by
        have hexp_inv : Complex.exp (-2 * Complex.I * z) = w⁻¹ := by
          rw [← Complex.exp_neg]
          congr 1
          ring
        have hw_pow : w = q ^ (m + 1) := by rw [heq, hm, zpow_natCast]
        rw [hexp_inv, hw_pow]
        calc (q * (q ^ (m + 1))⁻¹) * q ^ m = (q ^ (m + 1)) * (q ^ (m + 1))⁻¹ := by
              rw [pow_succ']
              ring
          _ = 1 := mul_inv_cancel₀ (pow_ne_zero (m + 1) hq0)
      have hpoch : TauCeti.qPochhammerInf (q * Complex.exp (-2 * Complex.I * z)) q = 0 := by
        rw [TauCeti.qPochhammerInf_eq_qPochhammer_mul hq_norm _ (m + 1)]
        have hfin : TauCeti.qPochhammer (q * Complex.exp (-2 * Complex.I * z)) q (m + 1) = 0 :=
          TauCeti.qPochhammer_eq_zero_iff.mpr ⟨m, Nat.lt_succ_self m, hqw⟩
        rw [hfin, zero_mul]
      rw [hpoch, mul_zero]
  exact hz hzero

private lemma kroneckerIdentity_alg {Q A QA W QW AW QAW q8 ez ey : ℂ}
    (hQ : Q ≠ 0) (hA : A ≠ 0) (hQA : QA ≠ 0) (hW : W ≠ 0) (hQW : QW ≠ 0)
    (hq8 : q8 ≠ 0) (hez : ez ≠ 0) (hey : ey ≠ 0) :
    Q ^ 2 * AW * QAW / (A * QA * W * QW) =
      Complex.I / 2 *
        (2 * q8 * Q ^ 3 * (Complex.I * q8 * (ez * ey) * Q * AW * QAW) /
          (Complex.I * q8 * ez * Q * A * QA * (Complex.I * q8 * ey * Q * W * QW))) := by
  field_simp [hQ, hA, hQA, hW, hQW, hq8, hez, hey, Complex.I_ne_zero]

/-- Summability of the bilateral sum in Kronecker's identity for
$0 < \mathrm{Im}\,y < \pi\,\mathrm{Im}\,\tau$. -/
theorem summable_kroneckerIdentity {y z τ : ℂ}
    (hy0 : 0 < y.im) (hyτ : y.im < Real.pi * τ.im) :
    Summable fun n : ℤ ↦ Complex.exp (2 * (n : ℂ) * Complex.I * y) /
      (1 - Complex.exp (2 * Real.pi * Complex.I * τ) ^ n *
        Complex.exp (2 * Complex.I * z)) := by
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
  set wy : ℂ := Complex.exp (2 * Complex.I * y)
  set a : ℂ := Complex.exp (2 * Complex.I * z)
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have ha0 : a ≠ 0 := Complex.exp_ne_zero _
  have hq_re : (2 * Real.pi * Complex.I * τ).re = -(2 * Real.pi * τ.im) := by
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hwy_re : (2 * Complex.I * y).re = -(2 * y.im) := by
    simp [Complex.mul_re]
  have hqz : ‖q‖ < ‖wy‖ := by
    rw [Complex.norm_exp, Complex.norm_exp, hq_re, hwy_re]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hz1 : ‖wy‖ < 1 := by
    rw [Complex.norm_exp, hwy_re]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  refine (summable_kroneckerKernel hq0 hqz hz1 ha0).congr fun n ↦ ?_
  have hexp : Complex.exp (2 * (n : ℂ) * Complex.I * y) = wy ^ n := by
    rw [show (2 : ℂ) * (n : ℂ) * Complex.I * y = (n : ℂ) * (2 * Complex.I * y) by ring,
      Complex.exp_int_mul]
  rw [hexp, mul_comm (q ^ n) a]

/-- Kronecker's bilateral Lambert–theta identity for $\mathrm{Im}\,\tau > 0$,
$0 < \mathrm{Im}\,y < \pi\,\mathrm{Im}\,\tau$, $\theta_1(z \mid \tau) \neq 0$, and
$\theta_1(y \mid \tau) \neq 0$:
$\sum_{n \in \mathbb{Z}} \frac{e^{2niy}}{1 - q^n e^{2iz}} = \frac{i}{2} K_y(z \mid \tau)$,
where $q = e^{2\pi i \tau}$. -/
theorem kroneckerIdentity {y z τ : ℂ} (hτ : 0 < τ.im)
    (hy0 : 0 < y.im) (hyτ : y.im < Real.pi * τ.im)
    (hz_ne : jacobiTheta₁ z τ ≠ 0) (hy_ne : jacobiTheta₁ y τ ≠ 0) :
    (∑' n : ℤ, Complex.exp (2 * (n : ℂ) * Complex.I * y) /
      (1 - Complex.exp (2 * Real.pi * Complex.I * τ) ^ n *
        Complex.exp (2 * Complex.I * z))) =
      Complex.I / 2 * kroneckerFunction y z τ := by
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
  set wy : ℂ := Complex.exp (2 * Complex.I * y)
  set a : ℂ := Complex.exp (2 * Complex.I * z)
  have hq0 : q ≠ 0 := Complex.exp_ne_zero _
  have ha0 : a ≠ 0 := Complex.exp_ne_zero _
  have hq_re : (2 * Real.pi * Complex.I * τ).re = -(2 * Real.pi * τ.im) := by
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have hwy_re : (2 * Complex.I * y).re = -(2 * y.im) := by
    simp [Complex.mul_re]
  have hqz : ‖q‖ < ‖wy‖ := by
    rw [Complex.norm_exp, Complex.norm_exp, hq_re, hwy_re]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hz1 : ‖wy‖ < 1 := by
    rw [Complex.norm_exp, hwy_re]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hq1 : ‖q‖ < 1 := hqz.trans hz1
  have haq : ∀ n : ℤ, a ≠ q ^ n := ne_zpow_of_jacobiTheta₁_ne_zero hτ hz_ne
  have hlhs : (∑' n : ℤ, Complex.exp (2 * (n : ℂ) * Complex.I * y) /
      (1 - q ^ n * a)) = ∑' n : ℤ, wy ^ n / (1 - a * q ^ n) := by
    refine tsum_congr fun n ↦ ?_
    have hexp : Complex.exp (2 * (n : ℂ) * Complex.I * y) = wy ^ n := by
      rw [show (2 : ℂ) * (n : ℂ) * Complex.I * y = (n : ℂ) * (2 * Complex.I * y) by ring,
        Complex.exp_int_mul]
    rw [hexp, mul_comm (q ^ n) a]
  rw [hlhs, kroneckerKernel_eq hq0 hqz hz1 ha0 haq]
  have hz_prod := jacobiTheta₁_eq_mul_qPochhammerInf_exp hτ z
  have hy_prod := jacobiTheta₁_eq_mul_qPochhammerInf_exp hτ y
  have hzy_prod := jacobiTheta₁_eq_mul_qPochhammerInf_exp hτ (z + y)
  have hderiv := deriv_jacobiTheta₁_zero hτ
  have hexp_zy : Complex.exp (2 * Complex.I * (z + y)) = a * wy := by
    rw [show 2 * Complex.I * (z + y) = 2 * Complex.I * z + 2 * Complex.I * y by ring,
      Complex.exp_add]
  have hexp_neg_zy : q * Complex.exp (-2 * Complex.I * (z + y)) = q / (a * wy) := by
    rw [show -2 * Complex.I * (z + y) = -(2 * Complex.I * z + 2 * Complex.I * y) by ring,
      Complex.exp_neg, Complex.exp_add, ← div_eq_mul_inv]
  have hexp_neg_z : q * Complex.exp (-2 * Complex.I * z) = q / a := by
    rw [show -2 * Complex.I * z = -(2 * Complex.I * z) by ring, Complex.exp_neg,
      ← div_eq_mul_inv]
  have hexp_neg_y : q * Complex.exp (-2 * Complex.I * y) = q / wy := by
    rw [show -2 * Complex.I * y = -(2 * Complex.I * y) by ring, Complex.exp_neg,
      ← div_eq_mul_inv]
  have hexp_half_zy : Complex.exp (-Complex.I * (z + y)) =
      Complex.exp (-Complex.I * z) * Complex.exp (-Complex.I * y) := by
    rw [show -Complex.I * (z + y) = -Complex.I * z + -Complex.I * y by ring, Complex.exp_add]
  rw [hexp_neg_z] at hz_prod
  rw [hexp_neg_y] at hy_prod
  rw [hexp_zy, hexp_neg_zy, hexp_half_zy] at hzy_prod
  have h_qq_ne : TauCeti.qPochhammerInf q q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq1 hq1
  have hz_prod_ne :
      Complex.I * Complex.exp (2 * Real.pi * Complex.I * τ / 8) * Complex.exp (-Complex.I * z) *
        TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf a q *
        TauCeti.qPochhammerInf (q / a) q ≠ 0 := by
    simpa only [hz_prod] using hz_ne
  have hy_prod_ne :
      Complex.I * Complex.exp (2 * Real.pi * Complex.I * τ / 8) * Complex.exp (-Complex.I * y) *
        TauCeti.qPochhammerInf q q * TauCeti.qPochhammerInf wy q *
        TauCeti.qPochhammerInf (q / wy) q ≠ 0 := by
    simpa only [hy_prod] using hy_ne
  have h_a_ne : TauCeti.qPochhammerInf a q ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hz_prod_ne)
  have h_qa_ne : TauCeti.qPochhammerInf (q / a) q ≠ 0 := right_ne_zero_of_mul hz_prod_ne
  have h_wy_ne : TauCeti.qPochhammerInf wy q ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hy_prod_ne)
  have h_qwy_ne : TauCeti.qPochhammerInf (q / wy) q ≠ 0 := right_ne_zero_of_mul hy_prod_ne
  have hq8_ne : Complex.exp (2 * Real.pi * Complex.I * τ / 8) ≠ 0 := Complex.exp_ne_zero _
  have hez_ne : Complex.exp (-Complex.I * z) ≠ 0 := Complex.exp_ne_zero _
  have hey_ne : Complex.exp (-Complex.I * y) ≠ 0 := Complex.exp_ne_zero _
  rw [kroneckerFunction, hderiv, hzy_prod, hz_prod, hy_prod]
  exact kroneckerIdentity_alg h_qq_ne h_a_ne h_qa_ne h_wy_ne h_qwy_ne hq8_ne hez_ne hey_ne

end Papers.arxiv_2507_15160

end

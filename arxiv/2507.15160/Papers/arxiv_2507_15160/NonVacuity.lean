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

public import Papers.arxiv_2507_15160.PartialTheta
public import Papers.arxiv_2507_15160.BilateralKronecker
public import PaperLib.Analysis.QCalculus.Basic
public import PaperLib.Analysis.QCalculus.RamanujanPsi

import Papers.arxiv_2507_15160.QHypergeometric
import PaperLib.NumberTheory.ModularForms.JacobiTheta.TrigTheta
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Joint Intended-Domain Non-Vacuity Witnesses

This module provides explicit unconditional joint intended-domain non-vacuity witnesses over
$\mathbb{C}$ on non-zero, non-degenerate parameters for Ronald Orozco López, *"A Resolvent
Approach to Generalized Lambert Series and $q$-Series Identities"* (`arXiv:2507.15160v2`), under
standard Lean axioms.

## Main declarations

* `nonvacuity_partialTheta_and_lambert`: joint non-degenerate witness for the $\lambda$-derivative
  on negative integer powers (`n = -2`), the $k = 2$ Leibniz $q$-product rule, the Partial Theta
  monomial and series identities, generalized Lambert, Mehler, and Rogers formulas, and the
  weighted classical Lambert specialization.
* `nonvacuity_qhypergeometric_identities`: joint non-degenerate witness for Cauchy's $q$-binomial
  theorem, Heine's $q$-Gauss sum, Ramanujan's ${}_1\psi_1$ bilateral summation, and the Cauchy
  generalized Lambert, Lambert–Mehler, and Lambert–Rogers corollaries.
* `nonvacuity_kronecker_identities`: joint non-degenerate witness on the upper half-plane for
  $\theta_1(z \mid \tau) \neq 0$, $\theta_1(y \mid \tau) \neq 0$, the series and infinite-product
  formulas for $\theta_1$, the Kronecker kernel, and Kronecker's bilateral identity.

## Source correspondence

* `nonvacuity_partialTheta_and_lambert`: Sections 1, 3–6 (`PartialTheta.lean`).
* `nonvacuity_qhypergeometric_identities`: Sections 2, 4–6 (`QHypergeometric.lean`).
* `nonvacuity_kronecker_identities`: Sections 2 & 7 (`BilateralKronecker.lean`).
-/

public section

namespace Papers.arxiv_2507_15160

open scoped Nat

/-! ### Private analytic helpers -/

private lemma hasSum_exp_series_nv (w : ℂ) :
    HasSum (fun n : ℕ ↦ (1 / (n ! : ℂ)) * w ^ n) (Complex.exp w) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp w).congr_fun fun n ↦ by ring

private lemma mul_pow_ne_one_of_norm_lt_one {u q : ℂ} (hu : ‖u‖ < 1) (hq : ‖q‖ < 1)
    (k : ℕ) : u * q ^ k ≠ 1 := by
  intro h
  have h1 : (1 : ℝ) = ‖u * q ^ k‖ := by rw [h, norm_one]
  have hle : ‖u * q ^ k‖ ≤ ‖u‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg u) (pow_le_one₀ (norm_nonneg q) hq.le)
  linarith

private lemma exp_neg_ofReal_log_nv {r : ℝ} (hr : 0 < r) :
    Complex.exp (-((Real.log r : ℝ) : ℂ)) = (r : ℂ)⁻¹ := by
  rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hr]

private lemma inv_three_ne_inv_four_zpow_nv (n : ℤ) :
    (1 / 3 : ℂ) ≠ (1 / 4 : ℂ) ^ n := by
  intro h
  have hnorm : ‖(1 / 3 : ℂ)‖ = ‖(1 / 4 : ℂ) ^ n‖ := congrArg norm h
  rw [norm_zpow] at hnorm
  have h3 : ‖(1 / 3 : ℂ)‖ = 1 / 3 := by norm_num
  have h4 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  rw [h3, h4] at hnorm
  cases n with
  | ofNat m =>
    rcases m with _ | _ | m
    · norm_num at hnorm
    · norm_num at hnorm
    · rw [Int.ofNat_eq_natCast, zpow_natCast] at hnorm
      have hle : (1 / 4 : ℝ) ^ (m + 2) ≤ (1 / 4 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num]
  | negSucc m =>
    rw [zpow_negSucc, show ((1 / 4 : ℝ) ^ (m + 1))⁻¹ = (4 : ℝ) ^ (m + 1) by
      rw [one_div, inv_pow, inv_inv]] at hnorm
    have hge : (4 : ℝ) ^ 1 ≤ (4 : ℝ) ^ (m + 1) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    linarith [show (4 : ℝ) ^ 1 = 4 by norm_num]

/-! ### Joint intended-domain non-vacuity witnesses -/

/-- Joint intended-domain non-vacuity witness on non-zero parameters $x = 1, y = 1/3, z = 1/4,
w = 1/5, t = 1/2, s = 1/3, q = 1/2$ ($R = 2, n = 2, n_z = -2, k = 2$) showing that the
$\lambda$-derivative power and product-Leibniz rules, Partial Theta monomial and series
identities, generalized Lambert, Mehler, and Rogers formulas, and the weighted classical Lambert
specialization hold simultaneously. -/
theorem nonvacuity_partialTheta_and_lambert :
    (let x : ℂ := 1
    let y : ℂ := 1 / 3
    let z : ℂ := 1 / 4
    let w : ℂ := 1 / 5
    let t : ℂ := 1 / 2
    let s : ℂ := 1 / 3
    let q : ℂ := 1 / 2
    let a : ℕ → ℂ := fun m ↦ 1 / (m ! : ℂ)
    let f : ℂ → ℂ := Complex.exp
    let R : ℝ := 2
    let n : ℕ := 2
    let nz : ℤ := -2
    let k : ℕ := 2
    let fv : Fin k → ℂ → ℂ := ![Complex.exp, fun u ↦ u ^ 2 + 1]
    (x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ w ≠ 0 ∧ t ≠ 0 ∧ s ≠ 0 ∧ q ≠ 0 ∧ 1 ≤ k) ∧
    (‖y‖ < ‖x‖ ∧ ‖w‖ < ‖z‖ ∧ ‖x * z‖ < R ∧ ‖t * x * z‖ < R ∧ ‖x * t‖ < R ∧ ‖s * x‖ < R ∧
      ‖q‖ < 1 ∧ ‖q ^ n * y‖ < ‖x‖) ∧
    (∀ u : ℂ, ‖u‖ < R → HasSum (fun m ↦ a m * u ^ m) (f u)) ∧
    (lambdaDeriv q (fun u : ℂ ↦ u ^ nz) x = q ^ nz * x ^ (nz - 1)) ∧
    ((lambdaDeriv q)^[n] (fun u ↦ ∏ i : Fin k, fv i u) x =
      q ^ ((k - 1) * n.choose 2) * x ^ ((k - 1) * n) *
        ∏ i : Fin k, (lambdaDeriv q)^[n] (fv i) x) ∧
    (partialTheta y q (fun u ↦ u ^ n) x = x ^ (n + 1) / (x - q ^ n * y)) ∧
    (partialTheta y q f x = ∑' m : ℕ, (y / x) ^ m * f (q ^ m * x)) ∧
    (genLambertSeries a x y z q = ∑' m : ℕ, (y / x) ^ m * f (q ^ m * x * z)) ∧
    (genLambertSeries a x y z q = partialTheta y q (fun u ↦ f (u * z)) x) ∧
    (genLambertMehler a x y z w t q =
      ∑' m : ℕ, ∑' j : ℕ, (w / z) ^ m * (y / x) ^ j * f (q ^ (m + j) * t * x * z)) ∧
    (genLambertMehler a x y z w t q =
      partialTheta y q (fun u ↦ partialTheta w q (fun v ↦ f (t * u * v)) z) x) ∧
    (genLambertRogers a a x y t s q =
      ∑' m : ℕ, (y / x) ^ m * f (q ^ m * t * x) * f (q ^ m * s * x)) ∧
    (genLambertRogers a a x y t s q =
      partialTheta y q (fun u ↦ f (t * u) * f (s * u)) x) ∧
    ((∑' m : ℕ, a (m + 1) * (q ^ (m + 2) / (q - q ^ (m + 1) * q))) =
      weightedClassicalLambert a q)) := by
  intro x y z w t s q a f R n nz k fv
  obtain ⟨hx0, hq0, hk, hy, hw, hxz, htxz, hxt, hsx, hq, hny⟩ :
      x ≠ 0 ∧ q ≠ 0 ∧ 1 ≤ k ∧ ‖y‖ < ‖x‖ ∧ ‖w‖ < ‖z‖ ∧ ‖x * z‖ < R ∧ ‖t * x * z‖ < R ∧
        ‖x * t‖ < R ∧ ‖s * x‖ < R ∧ ‖q‖ < 1 ∧ ‖q ^ n * y‖ < ‖x‖ :=
    ⟨by norm_num [x], by norm_num [q], by norm_num [k], by norm_num [x, y], by norm_num [z, w],
      by norm_num [x, z, R], by norm_num [t, x, z, R], by norm_num [x, t, R],
      by norm_num [s, x, R], by norm_num [q], by norm_num [q, n, y, x]⟩
  have hf : ∀ u : ℂ, ‖u‖ < R → HasSum (fun m ↦ a m * u ^ m) (f u) :=
    fun u _ ↦ hasSum_exp_series_nv u
  refine ⟨⟨hx0, by norm_num [y], by norm_num [z], by norm_num [w], by norm_num [t],
      by norm_num [s], hq0, hk⟩,
    ⟨hy, hw, hxz, htxz, hxt, hsx, hq, hny⟩, hf,
    lambdaDeriv_zpow q nz hx0,
    iterate_lambdaDeriv_prod hk q hq0 fv n hx0,
    partialTheta_monomial y q n hq0 hny,
    partialTheta_eq_tsum y q f hx0 hq0,
    genLambertSeries_eq_tsum a f R hf hy hxz hq,
    genLambertSeries_eq_partialTheta a f R hf hy hxz hq hq0,
    mehler_formula a f R hf hy hw htxz hq,
    genLambertMehler_eq_partialTheta a f R hf hy hw htxz hq hq0,
    rogers_formula a a f f R R hf hf hy hxt hsx hq,
    genLambertRogers_eq_partialTheta a a f f R R hf hf hy hxt hsx hq hq0,
    example_classicalLambert_q a hq0⟩

/-- Joint intended-domain non-vacuity witness on non-zero parameters $q = 1/4, a = 2/3, b = 1/3,
c = 1/6, x = 1, y = 1/8, z = 3/4, w = 1/8, t = 1/2, s = 1/3$ showing that Cauchy's $q$-binomial
theorem, Heine's $q$-Gauss summation, Ramanujan's ${}_1\psi_1$ bilateral summation, and the
Cauchy generalized Lambert, Lambert–Mehler, and Lambert–Rogers corollaries hold
simultaneously. -/
theorem nonvacuity_qhypergeometric_identities :
    (let q : ℂ := 1 / 4
    let a : ℂ := 2 / 3
    let b : ℂ := 1 / 3
    let c : ℂ := 1 / 6
    let x : ℂ := 1
    let y : ℂ := 1 / 8
    let z : ℂ := 3 / 4
    let w : ℂ := 1 / 8
    let t : ℂ := 1 / 2
    let s : ℂ := 1 / 3
    (q ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ w ≠ 0 ∧ t ≠ 0 ∧ s ≠ 0) ∧
    (‖q‖ < 1 ∧ ‖z‖ < 1 ∧ ‖c / (a * b)‖ < 1 ∧ ‖b / a‖ < ‖z‖ ∧ ‖y‖ < ‖x‖ ∧ ‖w‖ < ‖z‖ ∧
      ‖x * z‖ < 1 ∧ ‖t * x * z‖ < 1 ∧ ‖x * t‖ < 1 ∧ ‖s * x‖ < 1) ∧
    (TauCeti.qPochhammerInf c q ≠ 0 ∧ TauCeti.qPochhammerInf b q ≠ 0 ∧
      TauCeti.qPochhammerInf (q / a) q ≠ 0) ∧
    (TauCeti.qPochhammerInf (a * z) q / TauCeti.qPochhammerInf z q =
      ∑' n : ℕ, TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n * z ^ n) ∧
    (QCalculus.phi21 a b c q (c / (a * b)) =
      TauCeti.qPochhammerInf (c / a) q * TauCeti.qPochhammerInf (c / b) q /
        (TauCeti.qPochhammerInf c q * TauCeti.qPochhammerInf (c / (a * b)) q)) ∧
    (QCalculus.psi11 a b q z =
      TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (b / a) q *
        TauCeti.qPochhammerInf (q / (a * z)) q * TauCeti.qPochhammerInf q q /
        (TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf b q *
          TauCeti.qPochhammerInf (q / a) q * TauCeti.qPochhammerInf (b / (a * z)) q)) ∧
    ((∑' n : ℤ, QCalculus.qPochhammerZ a q n / QCalculus.qPochhammerZ b q n * z ^ n) =
      TauCeti.qPochhammerInf (a * z) q * TauCeti.qPochhammerInf (b / a) q *
        TauCeti.qPochhammerInf (q / (a * z)) q * TauCeti.qPochhammerInf q q /
        (TauCeti.qPochhammerInf z q * TauCeti.qPochhammerInf b q *
          TauCeti.qPochhammerInf (q / a) q * TauCeti.qPochhammerInf (b / (a * z)) q)) ∧
    ((∑' n : ℕ, (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n) *
        (x ^ (n + 1) / (x - q ^ n * y)) * z ^ n) =
      (TauCeti.qPochhammerInf (a * x * z) q / TauCeti.qPochhammerInf (x * z) q) *
        QCalculus.phi21 (x * z) q (a * x * z) q (y / x)) ∧
    ((∑' n : ℕ, (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n) *
        (x ^ (n + 1) / (x - q ^ n * y)) * (z ^ (n + 1) / (z - q ^ n * w)) * t ^ n) =
      (TauCeti.qPochhammerInf (a * t * x * z) q / TauCeti.qPochhammerInf (t * x * z) q) *
        ∑' k : ℕ, (w / z) ^ k *
          (TauCeti.qPochhammer (t * x * z) q k / TauCeti.qPochhammer (a * t * x * z) q k) *
          QCalculus.phi21 (q ^ k * t * x * z) q (q ^ k * a * t * x * z) q (y / x)) ∧
    ((∑' n : ℕ, ∑' m : ℕ,
        (TauCeti.qPochhammer a q n / TauCeti.qPochhammer q q n) *
          (TauCeti.qPochhammer b q m / TauCeti.qPochhammer q q m) *
          (x ^ (n + m + 1) / (x - q ^ (n + m) * y)) * t ^ n * s ^ m) =
      (TauCeti.qPochhammerInf (a * t * x) q * TauCeti.qPochhammerInf (b * s * x) q) /
        (TauCeti.qPochhammerInf (t * x) q * TauCeti.qPochhammerInf (s * x) q) *
        QCalculus.phi32 (t * x) (s * x) q (a * t * x) (b * s * x) q (y / x))) := by
  intro q a b c x y z w t s
  obtain ⟨hq0, ha0, hb0, hq, hz, hcab, hbz, hy, hw, hxz, htxz, hxt, hsx⟩ :
      q ≠ 0 ∧ a ≠ 0 ∧ b ≠ 0 ∧ ‖q‖ < 1 ∧ ‖z‖ < 1 ∧ ‖c / (a * b)‖ < 1 ∧
        ‖b / a‖ < ‖z‖ ∧ ‖y‖ < ‖x‖ ∧ ‖w‖ < ‖z‖ ∧ ‖x * z‖ < 1 ∧ ‖t * x * z‖ < 1 ∧
        ‖x * t‖ < 1 ∧ ‖s * x‖ < 1 :=
    ⟨by norm_num [q], by norm_num [a], by norm_num [b], by norm_num [q], by norm_num [z],
      by norm_num [c, a, b], by norm_num [b, a, z], by norm_num [x, y], by norm_num [z, w],
      by norm_num [x, z], by norm_num [t, x, z], by norm_num [x, t], by norm_num [s, x]⟩
  have hc_inf : TauCeti.qPochhammerInf c q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num [c])
  have hb_inf : TauCeti.qPochhammerInf b q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num [b])
  have hqa_inf : TauCeti.qPochhammerInf (q / a) q ≠ 0 :=
    TauCeti.qPochhammerInf_ne_zero_of_norm_lt_one hq (by norm_num [q, a])
  have haxz : ∀ k : ℕ, a * (x * z) * q ^ k ≠ 1 :=
    mul_pow_ne_one_of_norm_lt_one (by norm_num [a, x, z]) hq
  have hatxz : ∀ k : ℕ, a * (t * x * z) * q ^ k ≠ 1 :=
    mul_pow_ne_one_of_norm_lt_one (by norm_num [a, t, x, z]) hq
  have hatx : ∀ k : ℕ, a * (t * x) * q ^ k ≠ 1 :=
    mul_pow_ne_one_of_norm_lt_one (by norm_num [a, t, x]) hq
  have hbsx : ∀ k : ℕ, b * (s * x) * q ^ k ≠ 1 :=
    mul_pow_ne_one_of_norm_lt_one (by norm_num [b, s, x]) hq
  refine ⟨⟨hq0, ha0, hb0, by norm_num [c], by norm_num [x], by norm_num [y],
      by norm_num [z], by norm_num [w], by norm_num [t], by norm_num [s]⟩,
    ⟨hq, hz, hcab, hbz, hy, hw, hxz, htxz, hxt, hsx⟩,
    ⟨hc_inf, hb_inf, hqa_inf⟩,
    qBinomial_eq_tsum a hq hz,
    qGauss_sum hq ha0 hb0 hcab hc_inf,
    ramanujan_psi11 hq0 hq ha0 hbz hz hb_inf hqa_inf,
    ramanujan_psi11_eq_tsum hq0 hq ha0 hbz hz hb_inf hqa_inf,
    cauchy_genLambert a hy hxz hq haxz,
    cauchy_genLambertMehler a hy hw htxz hq hatxz,
    cauchy_genLambertRogers a b hy hxt hsx hq hatx hbsx⟩

/-- Joint intended-domain non-vacuity witness on explicit upper-half-plane parameters
$\tau = i \log 4 / (2\pi)$, $y = i \log 2 / 2$, $z = i \log 3 / 2$ (giving $q = 1/4$,
$e^{2iy} = 1/2$, $e^{2iz} = 1/3$) showing that $\mathrm{Im}\,\tau > 0$,
$0 < \mathrm{Im}\,y < \pi\,\mathrm{Im}\,\tau$, $\theta_1(z \mid \tau) \neq 0$,
$\theta_1(y \mid \tau) \neq 0$, the series and infinite-product formulas for $\theta_1$, the
Kronecker kernel evaluation, and Kronecker's bilateral identity hold simultaneously. -/
theorem nonvacuity_kronecker_identities :
    (let τ : ℂ := Complex.I * ((Real.log 4 : ℝ) : ℂ) / (2 * (Real.pi : ℂ))
    let y : ℂ := Complex.I * ((Real.log 2 : ℝ) : ℂ) / 2
    let z : ℂ := Complex.I * ((Real.log 3 : ℝ) : ℂ) / 2
    let q : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ)
    let wy : ℂ := Complex.exp (2 * Complex.I * y)
    let a : ℂ := Complex.exp (2 * Complex.I * z)
    (τ ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ y ≠ z) ∧
    (0 < τ.im ∧ 0 < y.im ∧ y.im < Real.pi * τ.im ∧ 0 < z.im ∧ z.im < Real.pi * τ.im) ∧
    (q ≠ 0 ∧ ‖q‖ < ‖wy‖ ∧ ‖wy‖ < 1 ∧ a ≠ 0 ∧ ∀ n : ℤ, a ≠ q ^ n) ∧
    (jacobiTheta₁ z τ ≠ 0 ∧ jacobiTheta₁ y τ ≠ 0) ∧
    (jacobiTheta₁ z τ =
      2 * ∑' n : ℕ,
        (-1 : ℂ) ^ n *
          Complex.exp (2 * Real.pi * Complex.I * (2 * n + 1 : ℂ) ^ 2 * τ / 8) *
          Complex.sin ((2 * n + 1 : ℂ) * z)) ∧
    (jacobiTheta₁ z τ =
      2 * Complex.exp (2 * Real.pi * Complex.I * τ / 8) * Complex.sin z *
        TauCeti.qPochhammerInf q q *
        TauCeti.qPochhammerInf (q * a) q *
        TauCeti.qPochhammerInf (q * Complex.exp (-2 * Complex.I * z)) q) ∧
    ((∑' n : ℤ, wy ^ n / (1 - a * q ^ n)) =
      TauCeti.qPochhammerInf q q ^ 2 *
        TauCeti.qPochhammerInf (a * wy) q * TauCeti.qPochhammerInf (q / (a * wy)) q /
        (TauCeti.qPochhammerInf a q * TauCeti.qPochhammerInf (q / a) q *
          TauCeti.qPochhammerInf wy q * TauCeti.qPochhammerInf (q / wy) q)) ∧
    ((∑' n : ℤ, Complex.exp (2 * (n : ℂ) * Complex.I * y) / (1 - q ^ n * a)) =
      Complex.I / 2 * kroneckerFunction y z τ)) := by
  intro τ y z q wy a
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog2_lt : Real.log 2 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlog3_lt : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlog2_ne_log3 : Real.log 2 ≠ Real.log 3 :=
    (Real.log_lt_log (by norm_num) (by norm_num)).ne
  have hτ_im : τ.im = Real.log 4 / (2 * Real.pi) := by
    dsimp only [τ]
    rw [mul_div_assoc, Complex.mul_im, Complex.I_re, Complex.I_im]
    have hre : (((Real.log 4 : ℝ) : ℂ) / (2 * (Real.pi : ℂ))).re = Real.log 4 / (2 * Real.pi) := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hre, zero_mul, one_mul, zero_add]
  have hy_im : y.im = Real.log 2 / 2 := by
    dsimp only [y]
    rw [mul_div_assoc, Complex.mul_im, Complex.I_re, Complex.I_im]
    have hre : (((Real.log 2 : ℝ) : ℂ) / 2).re = Real.log 2 / 2 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hre, zero_mul, one_mul, zero_add]
  have hz_im : z.im = Real.log 3 / 2 := by
    dsimp only [z]
    rw [mul_div_assoc, Complex.mul_im, Complex.I_re, Complex.I_im]
    have hre : (((Real.log 3 : ℝ) : ℂ) / 2).re = Real.log 3 / 2 := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [hre, zero_mul, one_mul, zero_add]
  have hτ_pos : 0 < τ.im := by rw [hτ_im]; positivity
  have hy_pos : 0 < y.im := by rw [hy_im]; positivity
  have hz_pos : 0 < z.im := by rw [hz_im]; positivity
  have hpiτ : Real.pi * τ.im = Real.log 4 / 2 := by
    rw [hτ_im]
    field_simp [Real.pi_ne_zero]
  have hyτ : y.im < Real.pi * τ.im := by rw [hy_im, hpiτ]; linarith
  have hzτ : z.im < Real.pi * τ.im := by rw [hz_im, hpiτ]; linarith
  have hτ_ne : τ ≠ 0 := fun h ↦ by linarith [h ▸ hτ_pos, show (0 : ℂ).im = 0 from rfl]
  have hy_ne0 : y ≠ 0 := fun h ↦ by linarith [h ▸ hy_pos, show (0 : ℂ).im = 0 from rfl]
  have hz_ne0 : z ≠ 0 := fun h ↦ by linarith [h ▸ hz_pos, show (0 : ℂ).im = 0 from rfl]
  have hyz : y ≠ z := fun h ↦ by
    have him : y.im = z.im := congrArg Complex.im h
    rw [hy_im, hz_im] at him
    exact hlog2_ne_log3 (by linarith)
  have hq_val : q = 1 / 4 := by
    dsimp only [q, τ]
    have hexp : 2 * Real.pi * Complex.I *
        (Complex.I * ((Real.log 4 : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) =
        -((Real.log 4 : ℝ) : ℂ) := by
      have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      calc 2 * Real.pi * Complex.I *
            (Complex.I * ((Real.log 4 : ℝ) : ℂ) / (2 * (Real.pi : ℂ)))
          = (Complex.I * Complex.I) * ((Real.log 4 : ℝ) : ℂ) *
              ((2 * (Real.pi : ℂ)) / (2 * (Real.pi : ℂ))) := by ring
        _ = (-1) * ((Real.log 4 : ℝ) : ℂ) * 1 := by
            rw [Complex.I_mul_I, div_self (mul_ne_zero two_ne_zero hpi_c)]
        _ = -((Real.log 4 : ℝ) : ℂ) := by ring
    rw [hexp, exp_neg_ofReal_log_nv (by norm_num)]
    norm_num
  have hwy_val : wy = 1 / 2 := by
    dsimp only [wy, y]
    have hexp : 2 * Complex.I * (Complex.I * ((Real.log 2 : ℝ) : ℂ) / 2) =
        -((Real.log 2 : ℝ) : ℂ) := by
      calc 2 * Complex.I * (Complex.I * ((Real.log 2 : ℝ) : ℂ) / 2)
          = (Complex.I * Complex.I) * ((Real.log 2 : ℝ) : ℂ) := by ring
        _ = -((Real.log 2 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hexp, exp_neg_ofReal_log_nv (by norm_num)]
    norm_num
  have ha_val : a = 1 / 3 := by
    dsimp only [a, z]
    have hexp : 2 * Complex.I * (Complex.I * ((Real.log 3 : ℝ) : ℂ) / 2) =
        -((Real.log 3 : ℝ) : ℂ) := by
      calc 2 * Complex.I * (Complex.I * ((Real.log 3 : ℝ) : ℂ) / 2)
          = (Complex.I * Complex.I) * ((Real.log 3 : ℝ) : ℂ) := by ring
        _ = -((Real.log 3 : ℝ) : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hexp, exp_neg_ofReal_log_nv (by norm_num)]
    norm_num
  have hq0 : q ≠ 0 := by rw [hq_val]; norm_num
  have hqwy : ‖q‖ < ‖wy‖ := by rw [hq_val, hwy_val]; norm_num
  have hwy1 : ‖wy‖ < 1 := by rw [hwy_val]; norm_num
  have ha0 : a ≠ 0 := by rw [ha_val]; norm_num
  have haq : ∀ n : ℤ, a ≠ q ^ n := by
    intro n
    rw [ha_val, hq_val]
    exact inv_three_ne_inv_four_zpow_nv n
  have hz_ne : jacobiTheta₁ z τ ≠ 0 :=
    jacobiTheta₁_ne_zero_of_im_mem_Ioo hτ_pos
      (by rw [abs_of_pos hz_pos]; exact hz_pos)
      (by rw [abs_of_pos hz_pos]; exact hzτ)
  have hy_ne : jacobiTheta₁ y τ ≠ 0 :=
    jacobiTheta₁_ne_zero_of_im_mem_Ioo hτ_pos
      (by rw [abs_of_pos hy_pos]; exact hy_pos)
      (by rw [abs_of_pos hy_pos]; exact hyτ)
  refine ⟨⟨hτ_ne, hy_ne0, hz_ne0, hyz⟩,
    ⟨hτ_pos, hy_pos, hyτ, hz_pos, hzτ⟩,
    ⟨hq0, hqwy, hwy1, ha0, haq⟩,
    ⟨hz_ne, hy_ne⟩,
    jacobiTheta₁_series hτ_pos z,
    jacobiTheta₁_product hτ_pos z,
    kroneckerKernel_eq hq0 hqwy hwy1 ha0 haq,
    kroneckerIdentity hτ_pos hy_pos hyτ hz_ne hy_ne⟩

end Papers.arxiv_2507_15160

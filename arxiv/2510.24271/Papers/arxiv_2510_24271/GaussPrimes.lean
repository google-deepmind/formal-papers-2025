module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. L. Krapivsky, J. M. Luck, "Regularized
   products of Gauss and Eisenstein integers and primes", arXiv:2510.24271,
   https://arxiv.org/abs/2510.24271. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Papers.arxiv_2510_24271.Natural
public import Papers.arxiv_2510_24271.GaussZeta
public import Papers.arxiv_2510_24271.GaussPrimeZeta
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Nonvanishing
import PaperLib.NumberTheory.Zsqrtd.GaussianCounting
import PaperLib.NumberTheory.Zsqrtd.GaussianValuation

/-!
# Regularized Product of Gaussian Primes

This module formalizes the second half of Section 3.2 and Equation (5) of Section 1 of
P. L. Krapivsky and J. M. Luck, *"Regularized products of Gauss and Eisenstein integers and
primes"* (`arXiv:2510.24271`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), building on `Papers.arxiv_2510_24271.GaussPrimeZeta`.

## Source correspondence (`1.tex`)

- **Section 3.2, Artin–Hasse / Möbius–Euler bridge (line 386)**: `hasProd_exp_Z4`,
  `logBoldZ4`, `exp_logBoldZ4`, `hasSum_moebius_div_mul_neg_log_gaussianPrime`,
  `hasSum_moebius_div_mul_logBoldZ4`, `hasProd_exp_moebius_div_log_boldZ4`,
  `hasProd_rpow_moebius_div_boldZ4_re`, `deriv_Z4_eq_neg_tsum`,
  `logDeriv_boldZ4_eq_logDeriv_riemannZeta_add_dirichletBeta`,
  `hasSum_moebius_mul_logDeriv_boldZ4`.
- **Section 1 eq. (5) & Section 3.2 (lines 92–96, 416–432)**: `boldZ4Cont`,
  `gaussPrimeLogDerivReg`, `gaussPrimeRegProdSq_eq`, `gaussPrimeRegProdAbs_eq`
  ($|\Pi_4| = |P_4|^8$), and `gaussPrimeRegProdAbs_eq_gamma`.
-/

public section

namespace Papers.arxiv_2510_24271

open Complex Filter Topology

private def twoPrime : Nat.Primes := ⟨2, Nat.prime_two⟩

private lemma norm_gaussianPrime_pos (z : {z : GaussianInt // Prime z}) :
    (0 : ℝ) < (z.1.norm : ℝ) := by
  exact_mod_cast lt_of_lt_of_le (by decide : (0 : ℤ) < 2)
    (GaussianInt.two_le_norm_of_prime z.2)

private lemma norm_gaussianNorm_cpow (z : {z : GaussianInt // Prime z}) (w : ℂ) :
    ‖(z.1.norm : ℂ) ^ w‖ = (z.1.norm : ℝ) ^ w.re := by
  rw [show (z.1.norm : ℂ) = ((z.1.norm : ℝ) : ℂ) by norm_cast,
    Complex.norm_cpow_eq_rpow_re_of_pos (norm_gaussianPrime_pos z)]

private lemma norm_gaussianPrime_cpow_lt_one (z : {z : GaussianInt // Prime z}) {s : ℂ}
    (hs : 0 < s.re) : ‖(z.1.norm : ℂ) ^ (-s)‖ < 1 := by
  have hz2 : (2 : ℝ) ≤ (z.1.norm : ℝ) := by exact_mod_cast GaussianInt.two_le_norm_of_prime z.2
  rw [norm_gaussianNorm_cpow, neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (neg_lt_zero.mpr hs)

private lemma summable_neg_log_gaussianPrime {s : ℂ} (hs : 1 < s.re) :
    Summable (fun z : {z : GaussianInt // Prime z} ↦
      -Complex.log (1 - (z.1.norm : ℂ) ^ (-s))) := by
  have hnorm : Summable (fun z : {z : GaussianInt // Prime z} ↦ ‖(z.1.norm : ℂ) ^ (-s)‖) := by
    refine (summable_Z4 (by simpa using hs : 1 < (s.re : ℂ).re)).norm.congr fun z ↦ ?_
    rw [norm_gaussianNorm_cpow, norm_gaussianNorm_cpow, neg_re, neg_re, Complex.ofReal_re]
  exact (Summable.of_norm hnorm).clog_one_sub.neg

/-! ### 3. Artin–Hasse / Möbius–Euler bridge and logarithmic derivative -/

/-- Exponential product identity for `Z4 s` on $\mathrm{Re}(s) > 1$:
$\prod_{z \text{ prime}} \exp(\mathrm{Nm}(z)^{-s}) = \exp(Z_4(s))$. -/
theorem hasProd_exp_Z4 {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun z : {z : GaussianInt // Prime z} ↦ Complex.exp ((z.1.norm : ℂ) ^ (-s)))
      (Complex.exp (Z4 s)) := by
  rw [Z4_def]; exact (summable_Z4 hs).hasSum.cexp

/-- Logarithm of the Gaussian prime Euler product $\mathbf{Z}_4(s)$:
$\sum_{z \text{ prime}} -\log(1 - \mathrm{Nm}(z)^{-s})$. -/
noncomputable def logBoldZ4 (s : ℂ) : ℂ :=
  ∑' z : {z : GaussianInt // Prime z}, -Complex.log (1 - (z.1.norm : ℂ) ^ (-s))

/-- Definitional formula for `logBoldZ4`. -/
theorem logBoldZ4_def (s : ℂ) :
    logBoldZ4 s =
      ∑' z : {z : GaussianInt // Prime z}, -Complex.log (1 - (z.1.norm : ℂ) ^ (-s)) := by rfl

/-- Exponential identity $\exp(\mathrm{logBoldZ4}(s)) = \mathbf{Z}_4(s)$ for
$\mathrm{Re}(s) > 1$. -/
theorem exp_logBoldZ4 {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (logBoldZ4 s) = boldZ4 s := by
  rw [logBoldZ4_def, boldZ4_eq_exp_tsum_neg_log hs]

private lemma norm_neg_log_one_sub_le {w : ℂ} {r : ℝ} (hr : r < 1) (hw : ‖w‖ ≤ r) :
    ‖-Complex.log (1 - w)‖ ≤ ‖w‖ / (1 - r) := by
  have hw1 : ‖w‖ < 1 := hw.trans_lt hr
  have hs := Complex.hasSum_taylorSeries_neg_log' hw1
  have h1r : 0 < 1 - r := sub_pos.mpr hr
  have hgeom : Summable (fun k : ℕ ↦ ‖w‖ * ‖w‖ ^ k) :=
    (summable_geometric_of_lt_one (norm_nonneg w) hw1).mul_left _
  have hterm : Summable (fun k : ℕ ↦ ‖w ^ (k + 1) / ((k + 1 : ℕ) : ℂ)‖) := by
    simpa [Nat.cast_add, Nat.cast_one] using hs.summable.norm
  rw [← hs.tsum_eq]
  calc ‖∑' k : ℕ, w ^ (k + 1) / (k + 1 : ℂ)‖
    _ ≤ ∑' k : ℕ, ‖w ^ (k + 1) / ((k + 1 : ℕ) : ℂ)‖ := by
      simpa [Nat.cast_add, Nat.cast_one] using norm_tsum_le_tsum_norm hterm
    _ ≤ ∑' k : ℕ, ‖w‖ * ‖w‖ ^ k := by
      refine hterm.tsum_le_tsum (fun k ↦ ?_) hgeom
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      rw [norm_div, norm_pow, Complex.norm_natCast, pow_succ']
      exact div_le_self (mul_nonneg (norm_nonneg w) (pow_nonneg (norm_nonneg w) _)) hk1
    _ = ‖w‖ / (1 - ‖w‖) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg w) hw1, div_eq_mul_inv]
    _ ≤ ‖w‖ / (1 - r) := div_le_div_of_nonneg_left (norm_nonneg w) h1r (sub_le_sub_left hw 1)

private lemma summable_geom_pnat_sub_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ+ ↦ r ^ ((n : ℕ) - 1)) :=
  (summable_geometric_of_lt_one hr0 hr1).comp_injective fun a b _ ↦
    PNat.coe_inj.mp (by have := a.pos; have := b.pos; omega)

private lemma abs_moebius_norm_le_one (n : ℕ) :
    ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  simpa [Complex.norm_intCast] using
    (Int.cast_le (R := ℝ)).mpr (ArithmeticFunction.abs_moebius_le_one (n := n))

private lemma gaussianNorm_rpow_le_two {z : {z : GaussianInt // Prime z}} {r : ℝ}
    (hr : 0 ≤ r) : (z.1.norm : ℝ) ^ (-r) ≤ (2 : ℝ) ^ (-r) :=
  Real.rpow_le_rpow_of_nonpos zero_lt_two
    (by exact_mod_cast GaussianInt.two_le_norm_of_prime z.2) (neg_nonpos.mpr hr)

private lemma gaussianNorm_rpow_split (z : {z : GaussianInt // Prime z}) {r : ℝ}
    (hr : 0 ≤ r) {m : ℕ} (hm : 1 ≤ m) :
    (z.1.norm : ℝ) ^ (-(m : ℝ) * r) ≤
      (z.1.norm : ℝ) ^ (-r) * ((2 : ℝ) ^ (-r)) ^ (m - 1) := by
  have hz_pos := norm_gaussianPrime_pos z
  have hm_eq : -(m : ℝ) * r = -r + ((m - 1 : ℕ) : ℝ) * (-r) := by
    have : (m : ℝ) = 1 + ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.add_sub_of_le hm).symm
    rw [this]; ring
  rw [hm_eq, Real.rpow_add hz_pos, mul_comm ((m - 1 : ℕ) : ℝ) (-r),
    Real.rpow_mul hz_pos.le, Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.rpow_nonneg hz_pos.le _) (gaussianNorm_rpow_le_two hr) _)
    (Real.rpow_nonneg hz_pos.le _)

private lemma summable_gaussianPrime_moebius_log {s : ℂ} (hs : 1 < s.re) :
    Summable (fun zn : {z : GaussianInt // Prime z} × ℕ+ ↦
      ((ArithmeticFunction.moebius zn.2 : ℂ) / zn.2) *
        (-Complex.log (1 - (zn.1.1.norm : ℂ) ^ (-((zn.2 : ℂ) * s))))) := by
  have hs_pos : 0 < s.re := zero_lt_one.trans hs
  have hr_lt : (2 : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs_pos)
  have h1r : 0 < 1 - (2 : ℝ) ^ (-s.re) := sub_pos.mpr hr_lt
  have hgeom := summable_geom_pnat_sub_one (Real.rpow_nonneg zero_le_two _) hr_lt
  have hz_sum : Summable (fun z : {z : GaussianInt // Prime z} ↦
      (z.1.norm : ℝ) ^ (-s.re) / (1 - (2 : ℝ) ^ (-s.re))) := by
    refine ((summable_Z4 (by simpa using hs : 1 < (s.re : ℂ).re)).norm.div_const
      (1 - (2 : ℝ) ^ (-s.re))).congr fun z ↦ ?_
    rw [norm_gaussianNorm_cpow, neg_re, Complex.ofReal_re]
  have hbound := hz_sum.mul_of_nonneg hgeom
    (fun z ↦ div_nonneg (Real.rpow_nonneg (norm_gaussianPrime_pos z).le _) h1r.le)
    (fun _ ↦ pow_nonneg (Real.rpow_nonneg zero_le_two _) _)
  rw [← summable_norm_iff]
  refine hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨z, n⟩ ↦ ?_
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hz2 : (2 : ℝ) ≤ (z.1.norm : ℝ) := by exact_mod_cast GaussianInt.two_le_norm_of_prime z.2
  have hnorm_w : ‖(z.1.norm : ℂ) ^ (-((n : ℂ) * s))‖ =
      (z.1.norm : ℝ) ^ (-((n : ℕ) : ℝ) * s.re) := by rw [norm_gaussianNorm_cpow]; simp
  have hw_le : ‖(z.1.norm : ℂ) ^ (-((n : ℂ) * s))‖ ≤ (2 : ℝ) ^ (-s.re) := by
    rw [hnorm_w]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)).trans
      (gaussianNorm_rpow_le_two hs_pos.le)
  calc ‖((ArithmeticFunction.moebius n : ℂ) / n) *
        (-Complex.log (1 - (z.1.norm : ℂ) ^ (-((n : ℂ) * s))))‖
    _ = (‖(ArithmeticFunction.moebius n : ℂ)‖ / (n : ℝ)) *
        ‖-Complex.log (1 - (z.1.norm : ℂ) ^ (-((n : ℂ) * s)))‖ := by
      rw [norm_mul, norm_div, Complex.norm_natCast]
    _ ≤ 1 * (‖(z.1.norm : ℂ) ^ (-((n : ℂ) * s))‖ / (1 - (2 : ℝ) ^ (-s.re))) :=
      mul_le_mul ((div_le_one (by linarith)).mpr ((abs_moebius_norm_le_one n).trans hn1))
        (norm_neg_log_one_sub_le hr_lt hw_le) (norm_nonneg _) zero_le_one
    _ ≤ (z.1.norm : ℝ) ^ (-s.re) / (1 - (2 : ℝ) ^ (-s.re)) *
        ((2 : ℝ) ^ (-s.re)) ^ ((n : ℕ) - 1) := by
      rw [one_mul, hnorm_w, div_mul_eq_mul_div, div_le_div_iff_of_pos_right h1r]
      exact gaussianNorm_rpow_split z hs_pos.le n.pos

/-- Joint summability of the Artin–Hasse expansion of $Z_4(s)$ over Gaussian primes and
positive integers $n \ge 1$ for $\mathrm{Re}(s) > 1$. -/
theorem hasSum_moebius_div_mul_neg_log_gaussianPrime {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun zn : {z : GaussianInt // Prime z} × ℕ+ ↦
      ((ArithmeticFunction.moebius zn.2 : ℂ) / zn.2) *
        (-Complex.log (1 - (zn.1.1.norm : ℂ) ^ (-((zn.2 : ℂ) * s))))) (Z4 s) := by
  have hs_pos : 0 < s.re := zero_lt_one.trans hs
  have h_row : ∀ z : {z : GaussianInt // Prime z}, HasSum (fun n : ℕ+ ↦
      ((ArithmeticFunction.moebius n : ℂ) / n) *
        (-Complex.log (1 - (z.1.norm : ℂ) ^ (-((n : ℂ) * s))))) ((z.1.norm : ℂ) ^ (-s)) := by
    intro z
    refine (hasSum_moebius_div_mul_neg_log (norm_gaussianPrime_cpow_lt_one z hs_pos)).congr_fun
      fun n ↦ ?_
    have hpow : ((z.1.norm : ℂ) ^ (-s)) ^ (n : ℕ) = (z.1.norm : ℂ) ^ (-((n : ℂ) * s)) := by
      rw [← Complex.cpow_nat_mul]; congr 1; ring
    rw [hpow]
  have h_outer : HasSum (fun z : {z : GaussianInt // Prime z} ↦ (z.1.norm : ℂ) ^ (-s))
      (Z4 s) := by rw [Z4_def]; exact (summable_Z4 hs).hasSum
  exact (Equiv.sigmaEquivProd {z : GaussianInt // Prime z} ℕ+).hasSum_iff.mp
    (HasSum.sigma_of_hasSum h_outer h_row
      ((Equiv.sigmaEquivProd {z : GaussianInt // Prime z} ℕ+).summable_iff.mpr
        (summable_gaussianPrime_moebius_log hs)))

/-- Möbius–Euler logarithmic identity for `logBoldZ4` ($\mathrm{Re}(s) > 1$):
$$\sum_{n=1}^{\infty} \frac{\mu(n)}{n}\,\mathrm{logBoldZ4}(ns) = Z_4(s).$$ -/
theorem hasSum_moebius_div_mul_logBoldZ4 {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ+ ↦ ((ArithmeticFunction.moebius n : ℂ) / n) *
      logBoldZ4 ((n : ℂ) * s)) (Z4 s) := by
  have hjoint := ((Equiv.prodComm ℕ+ {z : GaussianInt // Prime z}).hasSum_iff).mpr
    (hasSum_moebius_div_mul_neg_log_gaussianPrime hs)
  refine hjoint.prod_fiberwise fun n ↦ ?_
  have hns : 1 < ((n : ℂ) * s).re := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
    rw [show ((n : ℂ) * s).re = (n : ℝ) * s.re by simp]; nlinarith
  rw [logBoldZ4_def]
  exact (summable_neg_log_gaussianPrime hns).hasSum.mul_left
    ((ArithmeticFunction.moebius n : ℂ) / n)

/-- Exponential Möbius–Euler product for $\exp(Z_4(s))$ ($\mathrm{Re}(s) > 1$). -/
theorem hasProd_exp_moebius_div_log_boldZ4 {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun n : ℕ+ ↦ Complex.exp (((ArithmeticFunction.moebius n : ℂ) / n) *
      logBoldZ4 ((n : ℂ) * s))) (Complex.exp (Z4 s)) :=
  (hasSum_moebius_div_mul_logBoldZ4 hs).cexp

private lemma logBoldZ4_ofReal_im_zero {r : ℝ} (hr : 1 < r) :
    (logBoldZ4 (r : ℂ)).im = 0 := by
  rw [logBoldZ4_def]
  have hreal : (fun z : {z : GaussianInt // Prime z} ↦
      -Complex.log (1 - (z.1.norm : ℂ) ^ (-(r : ℂ)))) =
      fun z ↦ ((-Real.log (1 - (z.1.norm : ℝ) ^ (-r)) : ℝ) : ℂ) := by
    ext z
    have hz2 : (2 : ℝ) ≤ (z.1.norm : ℝ) := by exact_mod_cast GaussianInt.two_le_norm_of_prime z.2
    have hpos : 0 < 1 - (z.1.norm : ℝ) ^ (-r) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith))
    have hc : 1 - (z.1.norm : ℂ) ^ (-(r : ℂ)) = ((1 - (z.1.norm : ℝ) ^ (-r) : ℝ) : ℂ) := by
      rw [show (z.1.norm : ℂ) = ((z.1.norm : ℝ) : ℂ) by norm_cast,
        ← Complex.ofReal_neg, ← Complex.ofReal_cpow (norm_gaussianPrime_pos z).le]
      push_cast; rfl
    rw [hc, ← Complex.ofReal_log hpos.le, Complex.ofReal_neg]
  rw [hreal, ← Complex.ofReal_tsum, Complex.ofReal_im]

private lemma boldZ4_re_eq_exp_of_one_lt {r : ℝ} (hr : 1 < r) :
    (boldZ4 (r : ℂ)).re = Real.exp (logBoldZ4 (r : ℂ)).re := by
  rw [← exp_logBoldZ4 (by simpa using hr : 1 < (r : ℂ).re)]
  nth_rw 1 [← Complex.re_add_im (logBoldZ4 (r : ℂ))]
  rw [logBoldZ4_ofReal_im_zero hr, Complex.ofReal_zero, zero_mul, add_zero,
    ← Complex.ofReal_exp, Complex.ofReal_re]

/-- Real Möbius–Euler product formula for $\exp(\mathrm{Re}\,Z_4(s))$ ($s > 1$):
$$\prod_{n=1}^{\infty} \mathbf{Z}_4(ns)^{\mu(n)/n} = \exp(Z_4(s)).$$ -/
theorem hasProd_rpow_moebius_div_boldZ4_re {s : ℝ} (hs : 1 < s) :
    HasProd (fun n : ℕ+ ↦
      (boldZ4 ((n * s : ℝ) : ℂ)).re ^ ((ArithmeticFunction.moebius n : ℝ) / n))
      (Real.exp (Z4 (s : ℂ)).re) := by
  have hsum := hasSum_re (hasSum_moebius_div_mul_logBoldZ4 (by simpa using hs : 1 < (s : ℂ).re))
  have hsum' : HasSum (fun n : ℕ+ ↦
      ((ArithmeticFunction.moebius n : ℝ) / n) *
        Real.log (boldZ4 ((n * s : ℝ) : ℂ)).re) (Z4 (s : ℂ)).re := by
    refine hsum.congr_fun fun n ↦ ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
    have hns : 1 < (n : ℝ) * s := by nlinarith
    have hlog_eq : Real.log (boldZ4 ((n * s : ℝ) : ℂ)).re =
        (logBoldZ4 ((n : ℂ) * (s : ℂ))).re := by
      rw [boldZ4_re_eq_exp_of_one_lt hns, Real.log_exp]; congr 2; push_cast; rfl
    have hcoeff : ((ArithmeticFunction.moebius n : ℂ) / n) =
        (((ArithmeticFunction.moebius n : ℝ) / n : ℝ) : ℂ) := by push_cast; rfl
    have hterm_im : (logBoldZ4 ((n : ℂ) * (s : ℂ))).im = 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]; exact logBoldZ4_ofReal_im_zero hns
    rw [hlog_eq, hcoeff, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      hterm_im, zero_mul, sub_zero]
  refine hsum'.rexp.congr_fun fun n ↦ ?_
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hpos : 0 < (boldZ4 ((n * s : ℝ) : ℂ)).re := by
    rw [boldZ4_re_eq_exp_of_one_lt (by nlinarith)]; exact Real.exp_pos _
  dsimp only [Function.comp_apply]; rw [Real.rpow_def_of_pos hpos, mul_comm]

private lemma summable_log_gaussianPrime {s : ℂ} (hs : 1 < s.re) :
    Summable (fun z : {z : GaussianInt // Prime z} ↦
      (Real.log z.1.norm : ℂ) * (z.1.norm : ℂ) ^ (-s)) := by
  let σ : ℝ := (1 + s.re) / 2
  have hσ : 1 < σ := by dsimp [σ]; linarith
  have hδ : 0 < s.re - σ := by dsimp [σ]; linarith
  have hbase : Summable (fun z : {z : GaussianInt // Prime z} ↦
      (1 / (s.re - σ)) * (z.1.norm : ℝ) ^ (-σ)) := by
    refine ((summable_Z4 (by simpa using hσ : 1 < (σ : ℂ).re)).norm.mul_left
      (1 / (s.re - σ))).congr fun z ↦ ?_
    rw [norm_gaussianNorm_cpow, neg_re, Complex.ofReal_re]
  refine hbase.of_norm_bounded fun z ↦ ?_
  have hz_pos := norm_gaussianPrime_pos z
  have hz2 : (2 : ℝ) ≤ (z.1.norm : ℝ) := by exact_mod_cast GaussianInt.two_le_norm_of_prime z.2
  have hlog_le : Real.log (z.1.norm : ℝ) ≤ (z.1.norm : ℝ) ^ (s.re - σ) / (s.re - σ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hz_pos (s.re - σ))
    rw [Real.log_rpow hz_pos] at h1; exact (le_div_iff₀ hδ).mpr (by linarith)
  rw [norm_mul, norm_gaussianNorm_cpow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith)), neg_re]
  calc Real.log (z.1.norm : ℝ) * (z.1.norm : ℝ) ^ (-s.re)
    _ ≤ ((z.1.norm : ℝ) ^ (s.re - σ) / (s.re - σ)) * (z.1.norm : ℝ) ^ (-s.re) :=
      mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg hz_pos.le _)
    _ = (1 / (s.re - σ)) * (z.1.norm : ℝ) ^ (-σ) := by
      rw [div_mul_eq_mul_div, one_div_mul_eq_div]; congr 1
      rw [← Real.rpow_add hz_pos, show (s.re - σ) + -s.re = -σ by ring]

private lemma summable_norm_log_gaussianPrime {s : ℂ} (hs : 1 < s.re) :
    Summable (fun z : {z : GaussianInt // Prime z} ↦
      Real.log (z.1.norm : ℝ) * (z.1.norm : ℝ) ^ (-s.re)) := by
  refine (summable_log_gaussianPrime hs).norm.congr fun z ↦ ?_
  have hz2 : (2 : ℝ) ≤ (z.1.norm : ℝ) := by exact_mod_cast GaussianInt.two_le_norm_of_prime z.2
  rw [norm_mul, norm_gaussianNorm_cpow, Complex.norm_real,
    Real.norm_of_nonneg (Real.log_nonneg (by linarith)), neg_re]

private noncomputable def gaussPrimeCountOfNorm (n : ℕ) : ℂ :=
  (Nat.card {z : GaussianInt // z ∈ GaussianInt.normShellFinset n ∧ Prime z} : ℂ)

private lemma card_prime_normShell_le_eight (n : ℕ) :
    Nat.card {z : GaussianInt // z ∈ GaussianInt.normShellFinset n ∧ Prime z} ≤ 8 := by
  classical
  let S : Finset GaussianInt := (GaussianInt.normShellFinset n).filter Prime
  have heq : Nat.card {z : GaussianInt // z ∈ GaussianInt.normShellFinset n ∧ Prime z} =
      S.card := by
    let e : {z : GaussianInt // z ∈ GaussianInt.normShellFinset n ∧ Prime z} ≃ S :=
      ⟨fun z ↦ ⟨z.1, Finset.mem_filter.mpr z.2⟩,
       fun z ↦ ⟨z.1, Finset.mem_filter.mp z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [heq]
  rcases S.eq_empty_or_nonempty with hem | ⟨z₀, hz₀⟩
  · simp [hem]
  · rw [Finset.mem_filter, GaussianInt.mem_normShellFinset] at hz₀
    rcases gaussianPrime_classification hz₀.2 with h1 | ⟨q, hq, hq3, hq_assoc⟩ |
      ⟨p, hp, hp1, hp_norm⟩
    · have hnorm2 := associated_one_add_i_iff_norm_eq_two.mp h1
      refine (Finset.card_le_card (s := S) fun w hw ↦ ?_).trans
        (by rw [card_gaussianUnitOrbit_one_add_i]; decide)
      rw [Finset.mem_filter, GaussianInt.mem_normShellFinset] at hw
      exact mem_gaussianUnitOrbit.mpr (associated_one_add_i_iff_norm_eq_two.mpr (by omega)).symm
    · have hnorm_q := (associated_inert_iff_norm_eq_sq hq hq3).mp hq_assoc
      refine (Finset.card_le_card (s := S) fun w hw ↦ ?_).trans
        (by rw [card_gaussianUnitOrbit_of_ne_zero (prime_of_mod_four_eq_three hq hq3).ne_zero]
            decide)
      rw [Finset.mem_filter, GaussianInt.mem_normShellFinset] at hw
      exact mem_gaussianUnitOrbit.mpr
        ((associated_inert_iff_norm_eq_sq hq hq3).mpr (by linarith)).symm
    · obtain ⟨a, b, _, _, hnorm, _, hnot, _⟩ :=
        exists_gaussianPrime_splitting_of_mod_four_eq_one hp hp1
      obtain ⟨_, hmem, hcard⟩ := splitOrbitUnion_eq_norm_eq hp hnorm hnot
      have heqS : GaussianInt.normShellFinset p =
          gaussianUnitOrbit ⟨a, b⟩ ∪ gaussianUnitOrbit (star ⟨a, b⟩) := by
        ext w; rw [GaussianInt.mem_normShellFinset, hmem]
      refine (Finset.card_le_card (Finset.filter_subset _ _)).trans ?_
      rw [show n = p by omega, heqS, hcard]

private def gaussianPrimeNormEquiv (n : ℕ) :
    ((fun z : {z : GaussianInt // Prime z} ↦ z.1.norm.natAbs) ⁻¹' {n}) ≃
      {z : GaussianInt // z ∈ GaussianInt.normShellFinset n ∧ Prime z} where
  toFun z := ⟨z.1.1, GaussianInt.mem_normShellFinset.mpr
    ((GaussianInt.abs_natCast_norm z.1.1).symm.trans (congrArg Int.ofNat z.2)), z.1.2⟩
  invFun z := ⟨⟨z.1, z.2.2⟩, Int.ofNat.inj ((GaussianInt.abs_natCast_norm z.1).trans
    (GaussianInt.mem_normShellFinset.mp z.2.1))⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma tsum_gaussianPrime_norm_fiber (f : ℕ → ℂ)
    (hf : Summable fun z : {z : GaussianInt // Prime z} ↦ f z.1.norm.natAbs) :
    (∑' z : {z : GaussianInt // Prime z}, f z.1.norm.natAbs) =
      ∑' n : ℕ, if n = 0 then 0 else gaussPrimeCountOfNorm n * f n := by
  let g : {z : GaussianInt // Prime z} → ℕ := fun z ↦ z.1.norm.natAbs
  rw [← (hf.hasSum.tsum_fiberwise g).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · have : IsEmpty (g ⁻¹' {0}) := ⟨fun ⟨z, hzn⟩ ↦ by
      have := GaussianInt.two_le_norm_of_prime z.2; change z.1.norm.natAbs = 0 at hzn; omega⟩
    simp
  · have hconst : ∀ z : g ⁻¹' {n}, f z.1.1.norm.natAbs = f n := fun ⟨z, hzn⟩ ↦ by
      change z.1.norm.natAbs = n at hzn; rw [hzn]
    simp_rw [hconst]
    rw [(gaussianPrimeNormEquiv n).tsum_eq (fun _ ↦ f n), tsum_const, nsmul_eq_mul,
      ite_eq_right hn, gaussPrimeCountOfNorm]

/-- Complex derivative of `Z4` on the half-plane $\mathrm{Re}(s) > 1$:
$$Z_4'(s) = -\sum_{z \text{ prime}} (\ln \mathrm{Nm}(z))\,\mathrm{Nm}(z)^{-s}.$$ -/
theorem deriv_Z4_eq_neg_tsum {s : ℂ} (hs : 1 < s.re) :
    deriv Z4 s = -∑' z : {z : GaussianInt // Prime z},
      (Real.log z.1.norm : ℂ) * (z.1.norm : ℂ) ^ (-s) := by
  have habsc : LSeries.abscissaOfAbsConv gaussPrimeCountOfNorm ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_le_const ⟨8, fun n _ ↦ ?_⟩
    dsimp only [gaussPrimeCountOfNorm]; rw [Complex.norm_natCast]
    exact_mod_cast card_prime_normShell_le_eight n
  have habsc_lt : LSeries.abscissaOfAbsConv gaussPrimeCountOfNorm < s.re :=
    habsc.trans_lt (by simpa using (EReal.coe_lt_coe_iff.mpr hs))
  have hZ4_eq : ∀ {w : ℂ}, 1 < w.re → Z4 w = LSeries gaussPrimeCountOfNorm w := by
    intro w hw
    have hfib := tsum_gaussianPrime_norm_fiber (fun n : ℕ ↦ (n : ℂ) ^ (-w))
      ((summable_Z4 hw).congr fun z ↦ by rw [← GaussianInt.abs_natCast_norm z.1]; simp)
    rw [Z4_def, show (∑' z : {z : GaussianInt // Prime z}, (z.1.norm : ℂ) ^ (-w)) =
      ∑' z : {z : GaussianInt // Prime z}, (z.1.norm.natAbs : ℂ) ^ (-w) from
      tsum_congr fun z ↦ by rw [← GaussianInt.abs_natCast_norm z.1]; simp, hfib, LSeries]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [ite_eq_right hn, LSeries.term_of_ne_zero hn, div_eq_mul_inv, Complex.cpow_neg]
  have hev : Z4 =ᶠ[𝓝 s] LSeries gaussPrimeCountOfNorm :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{z : ℂ | 1 < z.re}, (isOpen_lt continuous_const continuous_re).mem_nhds hs,
        fun _ hz ↦ hZ4_eq hz⟩
  rw [hev.deriv_eq, LSeries_deriv habsc_lt, LSeries]
  congr 1
  have hfib := tsum_gaussianPrime_norm_fiber (fun n : ℕ ↦ (Real.log n : ℂ) * (n : ℂ) ^ (-s))
    ((summable_log_gaussianPrime hs).congr fun z ↦ by
      rw [← GaussianInt.abs_natCast_norm z.1]; simp)
  rw [show (∑' z : {z : GaussianInt // Prime z},
      (Real.log z.1.norm : ℂ) * (z.1.norm : ℂ) ^ (-s)) =
      ∑' z : {z : GaussianInt // Prime z}, (Real.log z.1.norm.natAbs : ℂ) *
        (z.1.norm.natAbs : ℂ) ^ (-s) from
      tsum_congr fun z ↦ by rw [← GaussianInt.abs_natCast_norm z.1]; simp, hfib]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
    rw [ite_eq_right hn, LSeries.term_of_ne_zero hn, LSeries.logMul, hlog, div_eq_mul_inv,
      ← Complex.cpow_neg]
    ring

section LogDerivBridge

open scoped LSeries.notation

private lemma LSeries_oddCharModFour_eq_on_re_gt_one {w : ℂ} (hw : 1 < w.re) :
    LSeries ↗DirichletCharacter.oddCharModFour w = dirichletBeta w := by
  rw [dirichletBeta_def, DirichletCharacter.oddCharModFour.LFunction_eq_LSeries hw]

/-- Logarithmic derivative decomposition of `boldZ4` on $\mathrm{Re}(s) > 1$:
$$\frac{\mathbf{Z}_4'(w)}{\mathbf{Z}_4(w)} =
4\left(\frac{\zeta'(w)}{\zeta(w)} + \frac{L_4'(w)}{L_4(w)}\right).$$ -/
theorem logDeriv_boldZ4_eq_logDeriv_riemannZeta_add_dirichletBeta {w : ℂ} (hw : 1 < w.re) :
    deriv boldZ4 w / boldZ4 w =
      4 * (deriv riemannZeta w / riemannZeta w +
        deriv dirichletBeta w / dirichletBeta w) := by
  have hev : boldZ4 =ᶠ[𝓝 w] fun z : ℂ ↦
      riemannZeta z ^ 4 * dirichletBeta z ^ 4 :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{z : ℂ | 1 < z.re}, (isOpen_lt continuous_const continuous_re).mem_nhds hw,
        fun _ hz ↦ boldZ4_eq_riemannZeta_mul_dirichletBeta hz⟩
  have hdz : HasDerivAt riemannZeta (deriv riemannZeta w) w :=
    (differentiableAt_riemannZeta (ne_of_apply_ne Complex.re (by simpa using hw.ne'))).hasDerivAt
  have hdb_diff : DifferentiableAt ℂ dirichletBeta w := by
    rw [show dirichletBeta = DirichletCharacter.oddCharModFour.LFunction from
      funext dirichletBeta_def]
    exact DirichletCharacter.differentiableAt_LFunction _ w
      (Or.inr DirichletCharacter.oddCharModFour_ne_one)
  have hdb : HasDerivAt dirichletBeta (deriv dirichletBeta w) w := hdb_diff.hasDerivAt
  have hdb_bold := hev.hasDerivAt_iff.mpr ((hdz.pow 4).mul (hdb.pow 4))
  have hζ_ne : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hw
  have hL_ne : dirichletBeta w ≠ 0 := fun h0 ↦ by
    have := boldZ4_eq_riemannZeta_mul_dirichletBeta hw
    rw [h0, zero_pow (by decide : 4 ≠ 0), mul_zero] at this
    exact boldZ4_ne_zero hw this
  rw [hdb_bold.deriv, boldZ4_eq_riemannZeta_mul_dirichletBeta hw]
  dsimp only [Pi.pow_apply, Pi.mul_apply]; field_simp [hζ_ne, hL_ne]; ring

private lemma summable_prime_log_cpow_neg {w : ℂ} (hw : 1 < w.re) :
    Summable (fun zk : {z : GaussianInt // Prime z} × ℕ ↦
      (Real.log zk.1.1.norm : ℂ) * (zk.1.1.norm : ℂ) ^ (-((zk.2 + 1 : ℕ) : ℂ) * w)) := by
  have hw_pos : 0 < w.re := zero_lt_one.trans hw
  have hgeom : Summable (fun k : ℕ ↦ ((2 : ℝ) ^ (-w.re)) ^ k) :=
    summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hw_pos))
  have hz_nn (z : {z : GaussianInt // Prime z}) :
      0 ≤ Real.log (z.1.norm : ℝ) * (z.1.norm : ℝ) ^ (-w.re) := by
    have hz2 : (2 : ℝ) ≤ (z.1.norm : ℝ) := by exact_mod_cast GaussianInt.two_le_norm_of_prime z.2
    exact mul_nonneg (Real.log_nonneg (by linarith))
      (Real.rpow_nonneg (norm_gaussianPrime_pos z).le _)
  have hbound := (summable_norm_log_gaussianPrime hw).mul_of_nonneg hgeom hz_nn
    (fun _ ↦ pow_nonneg (Real.rpow_nonneg zero_le_two _) _)
  rw [← summable_norm_iff]
  refine hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨z, k⟩ ↦ ?_
  have hz2 : (2 : ℝ) ≤ (z.1.norm : ℝ) := by exact_mod_cast GaussianInt.two_le_norm_of_prime z.2
  have hnn : 0 ≤ Real.log (z.1.norm : ℝ) := Real.log_nonneg (by linarith)
  have hre : (-((k + 1 : ℕ) : ℂ) * w).re = -((k + 1 : ℕ) : ℝ) * w.re := by simp
  rw [norm_mul, norm_gaussianNorm_cpow, Complex.norm_real, Real.norm_of_nonneg hnn, hre]
  simpa [mul_assoc, Nat.add_sub_cancel] using mul_le_mul_of_nonneg_left
    (gaussianNorm_rpow_split z hw_pos.le (Nat.succ_pos k)) hnn

private lemma hasSum_LSeries_twist_vonMangoldt (χ : ℕ → ℂ) {w val : ℂ}
    (hval : LSeries (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) w = val)
    (hsum : LSeriesSummable (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) w) :
    HasSum (fun pk : Nat.Primes × ℕ ↦
      χ ((pk.1 : ℕ) ^ (pk.2 + 1)) * (Real.log pk.1 : ℂ) *
        ((pk.1 : ℕ) : ℂ) ^ (-((pk.2 + 1 : ℕ) : ℂ) * w)) val := by
  have hsupp : ∀ m : ℕ, m ∉ Set.range (fun q : {m : ℕ // IsPrimePow m} ↦ q.1) →
      LSeries.term (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) w m = 0 := by
    intro m hm
    have hnp : ¬IsPrimePow m := fun h ↦ hm ⟨⟨m, h⟩, rfl⟩
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · simp [LSeries.term_of_ne_zero hm0, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp]
  have hM_has :
      HasSum (LSeries.term (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) w) val := by
    rw [← hval, LSeries]; exact hsum.hasSum
  have hsub := (Subtype.val_injective.hasSum_iff hsupp).mpr hM_has
  refine (Nat.Primes.prodNatEquiv.hasSum_iff.mpr hsub).congr_fun fun ⟨p, k⟩ ↦ ?_
  have hne : (p : ℕ) ^ (k + 1) ≠ 0 := pow_ne_zero _ p.prop.ne_zero
  have hcpow : (((p : ℕ) ^ (k + 1) : ℕ) : ℂ) ^ w =
      (((p : ℕ) : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * w))⁻¹ := by
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul (p : ℕ) (k + 1) w, ← Complex.cpow_neg]
    congr 1; ring
  change _ = LSeries.term (fun m ↦ χ m * (ArithmeticFunction.vonMangoldt m : ℂ)) w
    ((p : ℕ) ^ (k + 1))
  rw [LSeries.term_of_ne_zero hne, ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
    ArithmeticFunction.vonMangoldt_apply_prime p.prop, hcpow, div_eq_mul_inv, inv_inv]

private lemma tsum_fiber_inert_eq {p : ℕ} (hp3 : p % 4 = 3) (w : ℂ)
    (hL_sum : Summable (fun k : ℕ ↦
      4 * (1 + DirichletCharacter.oddCharModFour ((p ^ (k + 1) : ℕ) : ZMod 4)) *
        (Real.log p : ℂ) * (p : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * w))) :
    (∑' k : ℕ, 4 * (1 + DirichletCharacter.oddCharModFour ((p ^ (k + 1) : ℕ) : ZMod 4)) *
        (Real.log p : ℂ) * (p : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * w)) =
      ∑' j : ℕ, 4 * (Real.log ((p : ℝ) ^ 2) : ℂ) *
        (((p ^ 2 : ℕ) : ℂ) ^ (-((j + 1 : ℕ) : ℂ) * w)) := by
  let Fk : ℕ → ℂ := fun k ↦
    4 * (1 + DirichletCharacter.oddCharModFour ((p ^ (k + 1) : ℕ) : ZMod 4)) *
      (Real.log p : ℂ) * (p : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * w)
  have hχ3 (k : ℕ) :
      DirichletCharacter.oddCharModFour ((p ^ (k + 1) : ℕ) : ZMod 4) = (-1 : ℂ) ^ (k + 1) := by
    rw [Nat.cast_pow, map_pow, ← ZMod.natCast_mod p 4, hp3,
      Nat.cast_ofNat, DirichletCharacter.oddCharModFour_three]
  let eo : ℕ × Bool ≃ ℕ :=
    ⟨fun ⟨j, b⟩ ↦ if b then 2 * j + 1 else 2 * j, fun k ↦ (k / 2, decide (k % 2 = 1)),
      fun ⟨j, b⟩ ↦ by cases b <;> simp; omega,
      fun k ↦ by by_cases h : k % 2 = 1 <;> simp [h] <;> omega⟩
  have hL_eo := (eo.hasSum_iff.mpr hL_sum.hasSum).prod_fiberwise fun j ↦ by
    have h := hasSum_fintype (fun b : Bool ↦ Fk (eo (j, b)))
    rwa [Fintype.sum_bool, add_comm] at h
  refine (hL_eo.congr_fun fun j ↦ ?_).tsum_eq.symm
  have h0 : Fk (eo (j, false)) = 0 := by
    have hev : eo (j, false) = 2 * j := rfl
    have hneg1 : (-1 : ℂ) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    rw [hev]; dsimp only [Fk]; rw [hχ3 (2 * j), hneg1]; ring
  have h1 : Fk (eo (j, true)) = 4 * (Real.log ((p : ℝ) ^ 2) : ℂ) *
      (((p ^ 2 : ℕ) : ℂ) ^ (-((j + 1 : ℕ) : ℂ) * w)) := by
    have hod : eo (j, true) = 2 * j + 1 := rfl
    have hneg1 : (-1 : ℂ) ^ (2 * j + 1 + 1) = 1 := by
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega, pow_mul]; norm_num
    have hexp : ((2 : ℕ) : ℂ) * (-((j + 1 : ℕ) : ℂ) * w) =
        -((2 * j + 1 + 1 : ℕ) : ℂ) * w := by
      push_cast; ring
    rw [hod]; dsimp only [Fk]
    rw [hχ3 (2 * j + 1), Real.log_pow, Nat.cast_pow,
      ← Complex.natCast_cpow_natCast_mul p 2 (-((j + 1 : ℕ) : ℂ) * w), hneg1, hexp]
    push_cast; ring
  rw [h0, zero_add, h1]

private lemma hasSum_logDeriv_boldZ4_double {w : ℂ} (hw : 1 < w.re) :
    HasSum (fun zk : {z : GaussianInt // Prime z} × ℕ ↦
      (Real.log zk.1.1.norm : ℂ) * (zk.1.1.norm : ℂ) ^ (-((zk.2 + 1 : ℕ) : ℂ) * w))
      (-(deriv boldZ4 w / boldZ4 w)) := by
  have hev_L : LSeries ↗DirichletCharacter.oddCharModFour =ᶠ[𝓝 w] dirichletBeta :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{z : ℂ | 1 < z.re}, (isOpen_lt continuous_const continuous_re).mem_nhds hw,
        fun _ hz ↦ LSeries_oddCharModFour_eq_on_re_gt_one hz⟩
  have h1_has := hasSum_LSeries_twist_vonMangoldt (fun _ ↦ 1)
    (by simpa [one_mul] using ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw)
    (by simpa [one_mul] using ArithmeticFunction.LSeriesSummable_vonMangoldt hw)
  have hχ_eq : LSeries (fun m ↦ DirichletCharacter.oddCharModFour m *
      (ArithmeticFunction.vonMangoldt m : ℂ)) w =
      -deriv dirichletBeta w / dirichletBeta w := by
    change LSeries ((fun n : ℕ ↦ DirichletCharacter.oddCharModFour n) *
      fun n : ℕ ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) w = _
    rw [DirichletCharacter.oddCharModFour.LSeries_twist_vonMangoldt_eq hw,
      hev_L.deriv_eq, LSeries_oddCharModFour_eq_on_re_gt_one hw]
  have h2_has := hasSum_LSeries_twist_vonMangoldt (fun m ↦ DirichletCharacter.oddCharModFour m)
    hχ_eq (DirichletCharacter.oddCharModFour.LSeriesSummable_twist_vonMangoldt hw)
  let F : Nat.Primes × ℕ → ℂ := fun pk ↦
    4 * (1 + DirichletCharacter.oddCharModFour (((pk.1 : ℕ) ^ (pk.2 + 1) : ℕ) : ZMod 4)) *
      (Real.log pk.1 : ℂ) * ((pk.1 : ℕ) : ℂ) ^ (-((pk.2 + 1 : ℕ) : ℂ) * w)
  have hF_has : HasSum F (-(deriv boldZ4 w / boldZ4 w)) := by
    have hlim : 4 * (-deriv riemannZeta w / riemannZeta w +
        -deriv dirichletBeta w / dirichletBeta w) =
        -(deriv boldZ4 w / boldZ4 w) := by
      rw [logDeriv_boldZ4_eq_logDeriv_riemannZeta_add_dirichletBeta hw]; ring
    refine (hlim ▸ ((h1_has.add h2_has).mul_left 4)).congr_fun fun ⟨p, k⟩ ↦ ?_
    dsimp only [F]; ring
  have hT_sum := summable_prime_log_cpow_neg hw
  have hF_fib := hF_has.tsum_fiberwise Prod.fst
  have hT_fib := hT_sum.hasSum.tsum_fiberwise (fun zk : {z : GaussianInt // Prime z} × ℕ ↦
    gaussianPrimeBase zk.1)
  have h_fib_eq : ∀ p : Nat.Primes,
      (∑' pk : {pk : Nat.Primes × ℕ // pk.1 = p}, F pk.1) =
        ∑' zk : {zk : {z : GaussianInt // Prime z} × ℕ // gaussianPrimeBase zk.1 = p},
          (Real.log zk.1.1.1.norm : ℂ) *
            (zk.1.1.1.norm : ℂ) ^ (-((zk.1.2 + 1 : ℕ) : ℂ) * w) := by
    intro p
    let eL : ℕ ≃ {pk : Nat.Primes × ℕ // pk.1 = p} :=
      ⟨fun k ↦ ⟨(p, k), rfl⟩, fun pk ↦ pk.1.2, fun _ ↦ rfl, fun ⟨⟨_, _⟩, rfl⟩ ↦ rfl⟩
    let eR : (gaussianPrimeBase ⁻¹' {p}) × ℕ ≃
        {zk : {z : GaussianInt // Prime z} × ℕ // gaussianPrimeBase zk.1 = p} :=
      ⟨fun ⟨z, k⟩ ↦ ⟨(z.1, k), z.2⟩, fun ⟨⟨z, k⟩, hz⟩ ↦ ⟨⟨z, hz⟩, k⟩,
        fun ⟨_, _⟩ ↦ rfl, fun ⟨⟨_, _⟩, _⟩ ↦ rfl⟩
    let gR : (gaussianPrimeBase ⁻¹' {p}) × ℕ → {z : GaussianInt // Prime z} × ℕ :=
      fun zk ↦ (zk.1.1, zk.2)
    have hR_sum : Summable (fun zk : (gaussianPrimeBase ⁻¹' {p}) × ℕ ↦
        (Real.log zk.1.1.1.norm : ℂ) *
          (zk.1.1.1.norm : ℂ) ^ (-((zk.2 + 1 : ℕ) : ℂ) * w)) :=
      hT_sum.comp_injective (i := gR) fun _ _ h ↦
        Prod.ext (Subtype.ext (Prod.ext_iff.mp h).1) (Prod.ext_iff.mp h).2
    rw [← eL.tsum_eq, ← eR.tsum_eq]
    have hL_eq : ∀ k : ℕ, eL k = ⟨(p, k), rfl⟩ := fun _ ↦ rfl
    have hR_eq : ∀ z k, eR (z, k) = ⟨(z.1, k), z.2⟩ := fun _ _ ↦ rfl
    simp_rw [hL_eq, hR_eq]
    rw [hR_sum.tsum_prod' (fun z ↦ hR_sum.prod_factor z)]
    rcases p.prop.eq_two_or_odd with hp2 | _
    · have hp_eq : p = twoPrime := Subtype.ext hp2
      have hcard2 : Nat.card (gaussianPrimeBase ⁻¹' {twoPrime}) = 4 :=
        card_gaussianPrimeBase_fiber_two
      have hL_term (k : ℕ) : F (p, k) =
          4 * (Real.log 2 : ℂ) * (2 : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * w) := by
        dsimp only [F]; rw [hp2, pow_succ', Nat.cast_mul, Nat.cast_ofNat, map_mul,
          DirichletCharacter.oddCharModFour_two, zero_mul, add_zero]; norm_num
      have hR_term (z : gaussianPrimeBase ⁻¹' {p}) (k : ℕ) :
          (Real.log z.1.1.norm : ℂ) * (z.1.1.norm : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * w) =
            (Real.log 2 : ℂ) * (2 : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * w) := by
        rw [(norm_eq_of_gaussianPrimeBase z.2).1 hp2]; norm_num
      simp_rw [hL_term, hR_term, tsum_const, hp_eq, hcard2, nsmul_eq_mul, ← tsum_mul_left]
      exact tsum_congr fun k ↦ by ring
    · rcases (by omega : (p : ℕ) % 4 = 1 ∨ (p : ℕ) % 4 = 3) with hp1 | hp3
      · have hL_term (k : ℕ) : F (p, k) =
            8 * (Real.log p : ℂ) * ((p : ℕ) : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * w) := by
          dsimp only [F]
          rw [Nat.cast_pow, map_pow, ← ZMod.natCast_mod (p : ℕ) 4, hp1,
            Nat.cast_one, DirichletCharacter.oddCharModFour_one, one_pow]; ring
        have hR_term (z : gaussianPrimeBase ⁻¹' {p}) (k : ℕ) :
            (Real.log z.1.1.norm : ℂ) * (z.1.1.norm : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * w) =
              (Real.log p : ℂ) * ((p : ℕ) : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * w) := by
          rw [(norm_eq_of_gaussianPrimeBase z.2).2.1 hp1]; norm_num
        simp_rw [hL_term, hR_term, tsum_const, card_gaussianPrimeBase_fiber_mod_four_eq_one hp1,
          nsmul_eq_mul, ← tsum_mul_left]
        exact tsum_congr fun k ↦ by ring
      · have hL_sum : Summable (fun k : ℕ ↦ F (p, k)) :=
          hF_has.summable.comp_injective (i := fun k : ℕ ↦ (p, k))
            fun _ _ h ↦ (Prod.ext_iff.mp h).2
        have hR_term (z : gaussianPrimeBase ⁻¹' {p}) (j : ℕ) :
            (Real.log z.1.1.norm : ℂ) * (z.1.1.norm : ℂ) ^ (-((j + 1 : ℕ) : ℂ) * w) =
              (Real.log (((p : ℕ) : ℝ) ^ 2) : ℂ) *
                ((((p : ℕ) ^ 2 : ℕ) : ℂ) ^ (-((j + 1 : ℕ) : ℂ) * w)) := by
          rw [(norm_eq_of_gaussianPrimeBase z.2).2.2 hp3]; norm_num
        simp_rw [hR_term, tsum_const, card_gaussianPrimeBase_fiber_mod_four_eq_three hp3,
          nsmul_eq_mul, ← tsum_mul_left]
        dsimp only [F] at hL_sum ⊢
        rw [tsum_fiber_inert_eq hp3 w hL_sum]
        exact tsum_congr fun j ↦ by ring
  have hsum_eq : (∑' zk : {z : GaussianInt // Prime z} × ℕ,
      (Real.log zk.1.1.norm : ℂ) * (zk.1.1.norm : ℂ) ^ (-((zk.2 + 1 : ℕ) : ℂ) * w)) =
      -(deriv boldZ4 w / boldZ4 w) := by
    rw [← hT_fib.tsum_eq, ← hF_fib.tsum_eq]; exact (tsum_congr h_fib_eq).symm
  exact hsum_eq ▸ hT_sum.hasSum

private def pnatProdMap (p : ℕ+ × ℕ) : ℕ+ :=
  ⟨(p.1 : ℕ) * (p.2 + 1), mul_pos p.1.pos (Nat.succ_pos _)⟩

private def divisorFiberEquiv (m : ℕ+) :
    {p : ℕ+ × ℕ // pnatProdMap p = m} ≃ (m : ℕ).divisors where
  toFun p := ⟨p.1.1, Nat.mem_divisors.mpr ⟨⟨p.1.2 + 1, by
    simpa [pnatProdMap] using congrArg PNat.val p.2.symm⟩, m.pos.ne'⟩⟩
  invFun d :=
    ⟨(⟨d.1, Nat.pos_of_mem_divisors d.2⟩, (m : ℕ) / d.1 - 1), by
      have hd_dvd := Nat.dvd_of_mem_divisors d.2
      refine PNat.coe_inj.mp ?_
      change d.1 * ((m : ℕ) / d.1 - 1 + 1) = (m : ℕ)
      rw [Nat.sub_add_cancel (Nat.div_pos (Nat.le_of_dvd m.pos hd_dvd)
        (Nat.pos_of_mem_divisors d.2)), Nat.mul_div_cancel' hd_dvd]⟩
  left_inv p := by
    rcases p with ⟨⟨n, k⟩, hp⟩
    have hp_val : (n : ℕ) * (k + 1) = (m : ℕ) := by
      simpa [pnatProdMap] using congrArg PNat.val hp
    refine Subtype.ext (Prod.ext (Subtype.ext rfl) ?_)
    simp [← hp_val, Nat.mul_div_cancel_left _ n.pos]
  right_inv _ := rfl

private lemma hasSum_moebius_mul_pnatProdMap {g : ℕ+ → ℂ}
    (hg : Summable (fun nk : ℕ+ × ℕ ↦
      (ArithmeticFunction.moebius nk.1 : ℂ) * g (pnatProdMap nk))) :
    HasSum (fun nk : ℕ+ × ℕ ↦
      (ArithmeticFunction.moebius nk.1 : ℂ) * g (pnatProdMap nk)) (g 1) := by
  have h_fib := hg.hasSum.tsum_fiberwise pnatProdMap
  have h_fib_val : ∀ m : ℕ+,
      (∑' nk : {nk : ℕ+ × ℕ // pnatProdMap nk = m},
        (ArithmeticFunction.moebius nk.1.1 : ℂ) * g (pnatProdMap nk.1)) =
        if m = 1 then g 1 else 0 := by
    intro m
    rw [← (divisorFiberEquiv m).symm.tsum_eq, tsum_fintype, Finset.univ_eq_attach]
    have hterm (d : (m : ℕ).divisors) :
        (ArithmeticFunction.moebius ((divisorFiberEquiv m).symm d).1.1 : ℂ) *
          g (pnatProdMap ((divisorFiberEquiv m).symm d).1) =
          (ArithmeticFunction.moebius d.1 : ℂ) * g m := by
      rw [((divisorFiberEquiv m).symm d).2]; rfl
    have hdiv : (∑ d ∈ (m : ℕ).divisors, (ArithmeticFunction.moebius d : ℂ)) =
        if m = 1 then 1 else 0 := by
      have hm := congrArg (fun f : ArithmeticFunction ℤ ↦ f (m : ℕ))
        ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hm
      have hcast := congrArg (Int.cast : ℤ → ℂ) hm; push_cast at hcast
      simpa [show (m : ℕ) = 1 ↔ m = 1 by simp] using hcast
    rw [Finset.sum_congr rfl fun d _ ↦ hterm d,
      Finset.sum_attach (m : ℕ).divisors (fun d : ℕ ↦ (ArithmeticFunction.moebius d : ℂ) * g m),
      ← Finset.sum_mul, hdiv]
    split_ifs with hm1 <;> simp [*]
  exact (HasSum.unique (h_fib.congr_fun fun m ↦ (h_fib_val m).symm)
    (hasSum_ite_eq 1 (g 1))) ▸ hg.hasSum

private lemma summable_moebius_gaussianPrime_double {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : ℕ+ × ({z : GaussianInt // Prime z} × ℕ) ↦
      -(ArithmeticFunction.moebius p.1 : ℂ) * (Real.log p.2.1.1.norm : ℂ) *
        (p.2.1.1.norm : ℂ) ^ (-((pnatProdMap (p.1, p.2.2) : ℕ) : ℂ) * s)) := by
  have hs_pos : 0 < s.re := zero_lt_one.trans hs
  have hr_lt : (2 : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs_pos)
  have hgeom1 := summable_geom_pnat_sub_one (Real.rpow_nonneg zero_le_two _) hr_lt
  have hgeom2 : Summable (fun k : ℕ ↦ ((2 : ℝ) ^ (-s.re)) ^ k) :=
    summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) hr_lt
  have hz_nn (z : {z : GaussianInt // Prime z}) :
      0 ≤ Real.log (z.1.norm : ℝ) * (z.1.norm : ℝ) ^ (-s.re) := by
    have hz2 : (2 : ℝ) ≤ (z.1.norm : ℝ) := by exact_mod_cast GaussianInt.two_le_norm_of_prime z.2
    exact mul_nonneg (Real.log_nonneg (by linarith))
      (Real.rpow_nonneg (norm_gaussianPrime_pos z).le _)
  have hbound := hgeom1.mul_of_nonneg ((summable_norm_log_gaussianPrime hs).mul_of_nonneg hgeom2
    hz_nn (fun _ ↦ pow_nonneg (Real.rpow_nonneg zero_le_two _) _))
    (fun _ ↦ pow_nonneg (Real.rpow_nonneg zero_le_two _) _)
    (fun p ↦ mul_nonneg (hz_nn p.1) (pow_nonneg (Real.rpow_nonneg zero_le_two _) _))
  rw [← summable_norm_iff]
  refine hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨n, z, k⟩ ↦ ?_
  have hz2 : (2 : ℝ) ≤ (z.1.norm : ℝ) := by exact_mod_cast GaussianInt.two_le_norm_of_prime z.2
  have hnn : 0 ≤ Real.log (z.1.norm : ℝ) := Real.log_nonneg (by linarith)
  have hle_exp : ((n : ℕ) - 1 + k) + 1 ≤ (pnatProdMap (n, k) : ℕ) := by
    change ((n : ℕ) - 1 + k) + 1 ≤ (n : ℕ) * (k + 1)
    have := n.pos
    calc ((n : ℕ) - 1 + k) + 1 = (n : ℕ) + k := by omega
      _ ≤ (n : ℕ) + (n : ℕ) * k := Nat.add_le_add_left (Nat.le_mul_of_pos_left k n.pos) _
      _ = (n : ℕ) * (k + 1) := by ring
  have hrpow_le : (z.1.norm : ℝ) ^ (-((pnatProdMap (n, k) : ℕ) : ℝ) * s.re) ≤
      (z.1.norm : ℝ) ^ (-s.re) * ((2 : ℝ) ^ (-s.re)) ^ ((n : ℕ) - 1) *
        ((2 : ℝ) ^ (-s.re)) ^ k := by
    have h1 : -((pnatProdMap (n, k) : ℕ) : ℝ) * s.re ≤
        -((((n : ℕ) - 1 + k) + 1 : ℕ) : ℝ) * s.re := by
      have : ((((n : ℕ) - 1 + k) + 1 : ℕ) : ℝ) ≤ ((pnatProdMap (n, k) : ℕ) : ℝ) := by
        exact_mod_cast hle_exp
      nlinarith
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith) h1).trans ?_
    refine (gaussianNorm_rpow_split z hs_pos.le (Nat.succ_pos _)).trans_eq ?_
    rw [Nat.succ_sub_one, pow_add]; ring
  have hre : (-((pnatProdMap (n, k) : ℕ) : ℂ) * s).re =
      -((pnatProdMap (n, k) : ℕ) : ℝ) * s.re := by simp
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, norm_gaussianNorm_cpow,
    hre, norm_neg, mul_assoc]
  calc ‖(ArithmeticFunction.moebius n : ℂ)‖ *
        (Real.log (z.1.norm : ℝ) * (z.1.norm : ℝ) ^ (-((pnatProdMap (n, k) : ℕ) : ℝ) * s.re))
    _ ≤ 1 * (Real.log (z.1.norm : ℝ) * ((z.1.norm : ℝ) ^ (-s.re) *
          ((2 : ℝ) ^ (-s.re)) ^ ((n : ℕ) - 1) * ((2 : ℝ) ^ (-s.re)) ^ k)) :=
      mul_le_mul (abs_moebius_norm_le_one n) (mul_le_mul_of_nonneg_left hrpow_le hnn)
        (by positivity) zero_le_one
    _ = ((2 : ℝ) ^ (-s.re)) ^ ((n : ℕ) - 1) *
          (Real.log (z.1.norm : ℝ) * (z.1.norm : ℝ) ^ (-s.re) *
            ((2 : ℝ) ^ (-s.re)) ^ k) := by ring

/-- Logarithmic-derivative Möbius identity for `Z4` and `boldZ4` on $\mathrm{Re}(s) > 1$:
$$\sum_{n=1}^{\infty} \mu(n)\,\frac{\mathbf{Z}_4'(ns)}{\mathbf{Z}_4(ns)} = Z_4'(s).$$ -/
theorem hasSum_moebius_mul_logDeriv_boldZ4 {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ+ ↦ (ArithmeticFunction.moebius n : ℂ) *
      (deriv boldZ4 ((n : ℂ) * s) / boldZ4 ((n : ℂ) * s))) (deriv Z4 s) := by
  let H : ℕ+ × ({z : GaussianInt // Prime z} × ℕ) → ℂ := fun p ↦
    -(ArithmeticFunction.moebius p.1 : ℂ) * (Real.log p.2.1.1.norm : ℂ) *
      (p.2.1.1.norm : ℂ) ^ (-((pnatProdMap (p.1, p.2.2) : ℕ) : ℂ) * s)
  have hH_sum : Summable H := summable_moebius_gaussianPrime_double hs
  have h_row : ∀ n : ℕ+, HasSum (fun zk : {z : GaussianInt // Prime z} × ℕ ↦ H (n, zk))
      ((ArithmeticFunction.moebius n : ℂ) *
        (deriv boldZ4 ((n : ℂ) * s) / boldZ4 ((n : ℂ) * s))) := by
    intro n
    have hns : 1 < ((n : ℂ) * s).re := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
      rw [show ((n : ℂ) * s).re = (n : ℝ) * s.re by simp]; nlinarith
    have hrow := (hasSum_logDeriv_boldZ4_double hns).mul_left (-(ArithmeticFunction.moebius n : ℂ))
    have hlim : -(ArithmeticFunction.moebius n : ℂ) *
        (-(deriv boldZ4 ((n : ℂ) * s) / boldZ4 ((n : ℂ) * s))) =
        (ArithmeticFunction.moebius n : ℂ) *
          (deriv boldZ4 ((n : ℂ) * s) / boldZ4 ((n : ℂ) * s)) := by ring
    refine (hlim ▸ hrow).congr_fun fun ⟨z, k⟩ ↦ ?_
    have hm : (pnatProdMap (n, k) : ℕ) = (n : ℕ) * (k + 1) := rfl
    dsimp only [H]
    rw [show (-((pnatProdMap (n, k) : ℕ) : ℂ) * s) = -((k + 1 : ℕ) : ℂ) * ((n : ℂ) * s) by
      rw [hm]; push_cast; ring]
    ring
  let e : {z : GaussianInt // Prime z} × (ℕ+ × ℕ) ≃
      ℕ+ × ({z : GaussianInt // Prime z} × ℕ) :=
    ⟨fun ⟨z, n, k⟩ ↦ (n, z, k), fun ⟨n, z, k⟩ ↦ (z, n, k), fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  have he_sum : Summable (H ∘ e) := e.summable_iff.mpr hH_sum
  have h_z_row : ∀ z : {z : GaussianInt // Prime z},
      HasSum (fun nk : ℕ+ × ℕ ↦ (H ∘ e) (z, nk))
        (-(Real.log z.1.norm : ℂ) * (z.1.norm : ℂ) ^ (-s)) := by
    intro z
    have he_eq (nk : ℕ+ × ℕ) : (H ∘ e) (z, nk) = (ArithmeticFunction.moebius nk.1 : ℂ) *
        (-(Real.log z.1.norm : ℂ) * (z.1.norm : ℂ) ^ (-((pnatProdMap nk : ℕ) : ℂ) * s)) := by
      rcases nk with ⟨n, k⟩; change H (n, z, k) = _; dsimp only [H]; ring
    have h := hasSum_moebius_mul_pnatProdMap
      (g := fun m : ℕ+ ↦ -(Real.log z.1.norm : ℂ) * (z.1.norm : ℂ) ^ (-((m : ℕ) : ℂ) * s))
      ((he_sum.prod_factor z).congr he_eq)
    have h1 : (-(Real.log z.1.norm : ℂ) * (z.1.norm : ℂ) ^ (-((1 : ℕ+) : ℕ) * s)) =
        -(Real.log z.1.norm : ℂ) * (z.1.norm : ℂ) ^ (-s) := by simp
    exact (h1 ▸ h).congr_fun he_eq
  have h_outer : HasSum (fun z : {z : GaussianInt // Prime z} ↦
      -(Real.log z.1.norm : ℂ) * (z.1.norm : ℂ) ^ (-s)) (deriv Z4 s) := by
    rw [deriv_Z4_eq_neg_tsum hs, ← tsum_neg]
    convert (summable_log_gaussianPrime hs).neg.hasSum using 2 with z; ring
  have hsigma := HasSum.sigma_of_hasSum h_outer h_z_row
    ((Equiv.sigmaEquivProd {z : GaussianInt // Prime z} (ℕ+ × ℕ)).summable_iff.mpr he_sum)
  exact (e.hasSum_iff.mp
    ((Equiv.sigmaEquivProd {z : GaussianInt // Prime z} (ℕ+ × ℕ)).hasSum_iff.mp
      hsigma)).prod_fiberwise h_row

end LogDerivBridge

/-! ### 4. Analytic continuation and regularized product of Gaussian primes $|\Pi_4| = |P_4|^8$ -/

/-- Analytic continuation of $\mathbf{Z}_4(s)$ to $\mathbb{C} \setminus \{1\}$:
$\mathbf{Z}_4(s) = (\zeta_4(s) / 4)^4$. -/
noncomputable def boldZ4Cont (s : ℂ) : ℂ :=
  (zeta4 s / 4) ^ 4

/-- Definitional formula for `boldZ4Cont`. -/
theorem boldZ4Cont_def (s : ℂ) :
    boldZ4Cont s = (zeta4 s / 4) ^ 4 := by rfl

/-- Agreement of the analytic continuation `boldZ4Cont` with the Euler product `boldZ4` on
$\mathrm{Re}(s) > 1$. -/
theorem boldZ4Cont_eq_boldZ4 {s : ℂ} (hs : 1 < s.re) : boldZ4Cont s = boldZ4 s :=
  (boldZ4_eq_zeta4_div_four_pow hs).symm

/-- Complex differentiability of `boldZ4Cont` away from $s = 1$. -/
theorem differentiableAt_boldZ4Cont {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ boldZ4Cont s := by
  rw [show boldZ4Cont = fun z : ℂ ↦ (zeta4 z / 4) ^ 4 from funext boldZ4Cont_def]
  exact ((differentiableAt_zeta4 hs).div_const 4).pow 4

/-- Special value of `boldZ4Cont` at $s = 0$: $\mathbf{Z}_4(0) = 1 / 256$. -/
theorem boldZ4Cont_zero_eq : boldZ4Cont 0 = 1 / 256 := by
  rw [boldZ4Cont_def, zeta4_zero_eq]; norm_num

/-- Complex derivative of `boldZ4Cont` at $s = 0$:
$\mathbf{Z}_4'(0) = -\zeta_4'(0) / 64$. -/
theorem hasDerivAt_boldZ4Cont_zero :
    HasDerivAt boldZ4Cont (-deriv zeta4 0 / 64) 0 := by
  rw [show boldZ4Cont = fun z : ℂ ↦ (zeta4 z / 4) ^ 4 from funext boldZ4Cont_def]
  have hd : HasDerivAt (fun z : ℂ ↦ zeta4 z / 4) (deriv zeta4 0 / 4) 0 :=
    (differentiableAt_zeta4 (by norm_num : (0 : ℂ) ≠ 1)).hasDerivAt.div_const 4
  have hpow := hd.pow 4
  rw [zeta4_zero_eq] at hpow
  convert hpow using 1; norm_num; ring

/-- Derivative of `boldZ4Cont` at $s = 0$: $\mathbf{Z}_4'(0) = -\zeta_4'(0) / 64$. -/
theorem deriv_boldZ4Cont_zero : deriv boldZ4Cont 0 = -deriv zeta4 0 / 64 :=
  hasDerivAt_boldZ4Cont_zero.deriv

/-- Logarithmic derivative of `boldZ4Cont` at $s = 0$:
$\mathbf{Z}_4'(0) / \mathbf{Z}_4(0) = -4\,\zeta_4'(0)$. -/
theorem logDeriv_boldZ4Cont_zero : deriv boldZ4Cont 0 / boldZ4Cont 0 = -4 * deriv zeta4 0 := by
  rw [deriv_boldZ4Cont_zero, boldZ4Cont_zero_eq]; ring

/-- Zeta-regularized value of $Z_4'(0)$ obtained from the regularized Möbius sum
$\zeta(0)^{-1}$ and the logarithmic derivative $\mathbf{Z}_4'(0) / \mathbf{Z}_4(0)$:
$$Z_4'(0)_{\mathrm{reg}} = \frac{\mathbf{Z}_4'(0)}{\zeta(0)\,\mathbf{Z}_4(0)}.$$ -/
noncomputable def gaussPrimeLogDerivReg : ℂ :=
  deriv boldZ4Cont 0 / (riemannZeta 0 * boldZ4Cont 0)

/-- Definitional formula for `gaussPrimeLogDerivReg`. -/
theorem gaussPrimeLogDerivReg_def :
    gaussPrimeLogDerivReg = deriv boldZ4Cont 0 / (riemannZeta 0 * boldZ4Cont 0) := by rfl

/-- Expression of $Z_4'(0)_{\mathrm{reg}}$ in terms of $\zeta_4$ and $\zeta$:
$Z_4'(0)_{\mathrm{reg}} = \frac{4\,\zeta_4'(0)}{\zeta(0)\,\zeta_4(0)}$. -/
theorem gaussPrimeLogDerivReg_eq_div_zeta4 :
    gaussPrimeLogDerivReg = 4 * deriv zeta4 0 / (riemannZeta 0 * zeta4 0) := by
  rw [gaussPrimeLogDerivReg_def, div_mul_eq_div_div_swap, logDeriv_boldZ4Cont_zero, zeta4_zero_eq]
  ring

/-- Exact relation between the regularized Gaussian prime and Gaussian integer logarithmic
derivatives: $Z_4'(0)_{\mathrm{reg}} = 8\,\zeta_4'(0)$. -/
theorem gaussPrimeLogDerivReg_eq : gaussPrimeLogDerivReg = 8 * deriv zeta4 0 := by
  rw [gaussPrimeLogDerivReg_eq_div_zeta4, riemannZeta_zero_eq, zeta4_zero_eq]; ring

/-- Zeta-regularized squared modulus of the product of all Gaussian primes:
$|\Pi_4|^2 = \exp(-\mathrm{Re}\,Z_4'(0)_{\mathrm{reg}})$. -/
noncomputable def gaussPrimeRegProdSq : ℝ :=
  Real.exp (-gaussPrimeLogDerivReg.re)

/-- Definitional formula for `gaussPrimeRegProdSq`. -/
theorem gaussPrimeRegProdSq_def :
    gaussPrimeRegProdSq = Real.exp (-gaussPrimeLogDerivReg.re) := by rfl

/-- Zeta-regularized modulus of the product of all Gaussian primes:
$|\Pi_4| = \sqrt{|\Pi_4|^2}$. -/
noncomputable def gaussPrimeRegProdAbs : ℝ :=
  Real.sqrt gaussPrimeRegProdSq

/-- Definitional formula for `gaussPrimeRegProdAbs`. -/
theorem gaussPrimeRegProdAbs_def :
    gaussPrimeRegProdAbs = Real.sqrt gaussPrimeRegProdSq := by rfl

/-- Positivity of $|\Pi_4|$. -/
theorem gaussPrimeRegProdAbs_pos : 0 < gaussPrimeRegProdAbs := by
  rw [gaussPrimeRegProdAbs_def, gaussPrimeRegProdSq_def]
  exact Real.sqrt_pos.mpr (Real.exp_pos _)

/-- Squared modulus relation for `gaussPrimeRegProdAbs`:
$|\Pi_4|^2 = \mathrm{gaussPrimeRegProdSq}$. -/
theorem gaussPrimeRegProdAbs_sq : gaussPrimeRegProdAbs ^ 2 = gaussPrimeRegProdSq := by
  rw [gaussPrimeRegProdAbs_def, gaussPrimeRegProdSq_def]
  exact Real.sq_sqrt (Real.exp_pos _).le

/-- Power relation for the squared modulus: $|\Pi_4|^2 = (|P_4|^2)^8$. -/
theorem gaussPrimeRegProdSq_eq : gaussPrimeRegProdSq = gaussIntRegProdSq ^ 8 := by
  rw [gaussPrimeRegProdSq_def, gaussPrimeLogDerivReg_eq, gaussIntRegProdSq_def]
  have hre : -(8 * deriv zeta4 0).re = (8 : ℕ) * (-(deriv zeta4 0).re) := by simp
  rw [hre, Real.exp_nat_mul]

/-- Main theorem: the regularized product of all Gaussian primes equals the eighth power of the
regularized product of all nonzero Gaussian integers, $|\Pi_4| = |P_4|^8$. -/
theorem gaussPrimeRegProdAbs_eq : gaussPrimeRegProdAbs = gaussIntRegProdAbs ^ 8 := by
  have hsq : (gaussIntRegProdAbs ^ 8) ^ 2 = (gaussIntRegProdAbs ^ 2) ^ 8 := by ring
  rw [gaussPrimeRegProdAbs_def, gaussPrimeRegProdSq_eq, ← gaussIntRegProdAbs_sq, ← hsq,
    Real.sqrt_sq (pow_nonneg gaussIntRegProdAbs_pos.le 8)]

/-- Explicit Gamma-function evaluation of the regularized modulus of the product of all Gaussian
primes: $|\Pi_4| = \frac{\Gamma(1/4)^{16}}{256\,\pi^4}$. -/
theorem gaussPrimeRegProdAbs_eq_gamma :
    gaussPrimeRegProdAbs = Real.Gamma (1 / 4) ^ 16 / (256 * Real.pi ^ 4) := by
  rw [gaussPrimeRegProdAbs_eq, gaussIntRegProdAbs_eq, div_pow, mul_pow,
    show (Real.Gamma (1 / 4) ^ 2) ^ 8 = Real.Gamma (1 / 4) ^ 16 by ring,
    show (2 : ℝ) ^ 8 = 256 by norm_num,
    show Real.sqrt Real.pi ^ 8 = (Real.sqrt Real.pi ^ 2) ^ 4 by ring,
    Real.sq_sqrt Real.pi_pos.le]

end Papers.arxiv_2510_24271

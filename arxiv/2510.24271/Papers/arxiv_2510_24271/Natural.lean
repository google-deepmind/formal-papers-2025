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

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import PaperLib.NumberTheory.LSeries.PrimeZeta.Basic
public import PaperLib.NumberTheory.LSeries.PrimeZeta.ExponentialIntegralContinuation

import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Deriv
import PaperLib.NumberTheory.LSeries.AnalyticIdentities

/-!
# Regularized Products of Natural Integers and Primes

This module formalizes Section 1 (natural integer and prime results) and Section 2 of
P. L. Krapivsky and J. M. Luck, *"Regularized products of Gauss and Eisenstein integers and
primes"* (`arXiv:2510.24271`), following the Muñoz García–Pérez-Marco method for the
zeta-regularized product of natural primes using standard Lean axioms.

## Source correspondence (`1.tex`)

- **Section 1, eq. (1)–(3) (`\ref{qpnat}`, lines 66–77)** and **Section 2.1 (`\ref{natural}`,
  lines 118–154)**:
  - `\ref{zeta}`: `riemannZeta_eq_tsum`, `riemannZeta_eq_tsum_pnat`,
    `riemannZeta_eulerProduct_hasProd`, `riemannZeta_eulerProduct_tprod`.
  - `\ref{z0}`: `riemannZeta_zero_eq`, `deriv_riemannZeta_zero_eq`.
  - `\ref{lnpnatural}`, `\ref{euler}`: `naturalIntLogDeriv`, `naturalIntRegProd`,
    `naturalIntRegProdComplex`, `naturalIntRegProd_eq`, `naturalIntRegProdComplex_eq`.
- **Section 2.2 (`\ref{naturalprimes}`, lines 156–239)**:
  - `\ref{ah}` and Möbius characterization: `moebius_apply_eq_neg_one_pow_card`,
    `moebius_apply_eq_zero_of_not_squarefree`, `moebius_apply_eq_ite`,
    `moebius_eq_neg_one_pow_of_prod_primes`, `hasSum_moebius_div_mul_neg_log`,
    `hasProd_exp_neg_moebius_div_mul_log`, `hasSum_moebius_div_mul_neg_real_log`,
    `hasProd_rpow_neg_moebius_div`.
  - `\ref{zdef}`, `\ref{ezprod}`: `hasProd_exp_prime_cpow_neg`,
    `hasSum_uncurry_moebius_div_mul_neg_log_prime`,
    `tsum_moebius_div_mul_neg_log_prime_comm`,
    `hasSum_moebius_div_mul_primeZeta_add_higherPower`,
    `hasProd_exp_moebius_div_mul_primeZeta_add_higherPower`,
    `hasProd_riemannZeta_re_rpow_moebius_div`.
  - Prime zeta logarithmic derivative (`\ref{zpz}`–`\ref{zp}`):
    `deriv_primeZeta_eq_neg_tsum`, `hasSum_moebius_mul_logDeriv_riemannZeta`,
    `deriv_primeZeta_eq_tsum_moebius_logDeriv`, `LSeries_moebius_eq_inv_riemannZeta`,
    `moebiusRegSum`, `naturalPrimeLogDerivReg`, `naturalPrimeLogDerivReg_eq`,
    `naturalPrimeRegProd`, `naturalPrimeRegProd_eq`, `naturalPrimeRegProd_eq_pow_four`.
-/

public section

namespace Papers.arxiv_2510_24271

open Complex Filter Topology
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

/-! ### Section 1 & 2.1: Natural Integers and the Riemann Zeta Function -/

/-- Dirichlet series representation of the Riemann zeta function for $\mathrm{Re}(s) > 1$. -/
theorem riemannZeta_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∑' n : ℕ, 1 / (n + 1 : ℂ) ^ s :=
  zeta_eq_tsum_one_div_nat_add_one_cpow hs

/-- Positive-integer Dirichlet series representation of the Riemann zeta function for
$\mathrm{Re}(s) > 1$. -/
theorem riemannZeta_eq_tsum_pnat {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∑' n : ℕ+, (n : ℂ) ^ (-s) := by
  rw [riemannZeta_eq_tsum hs, ← Equiv.tsum_eq Equiv.pnatEquivNat.symm]
  refine tsum_congr fun n ↦ ?_
  simp [Equiv.pnatEquivNat, one_div, ← Complex.cpow_neg, Nat.cast_add, Nat.cast_one]

/-- Euler product (`HasProd`) of the Riemann zeta function for $\mathrm{Re}(s) > 1$. -/
theorem riemannZeta_eulerProduct_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ (1 - (p : ℂ) ^ (-s))⁻¹) (riemannZeta s) :=
  _root_.riemannZeta_eulerProduct_hasProd hs

/-- Euler product (`∏'`) of the Riemann zeta function for $\mathrm{Re}(s) > 1$. -/
theorem riemannZeta_eulerProduct_tprod {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = ∏' p : Nat.Primes, (1 - (p : ℂ) ^ (-s))⁻¹ :=
  (_root_.riemannZeta_eulerProduct_tprod hs).symm

/-- Value of the Riemann zeta function at $s = 0$: $\zeta(0) = -1/2$. -/
theorem riemannZeta_zero_eq : riemannZeta 0 = -1 / 2 :=
  _root_.riemannZeta_zero

/-- Derivative of the Riemann zeta function at $s = 0$:
$\zeta'(0) = -\frac{1}{2}\ln(2\pi)$. -/
theorem deriv_riemannZeta_zero_eq :
    deriv riemannZeta 0 = -(Real.log (2 * Real.pi) : ℂ) / 2 := by
  have hlog : Complex.log (2 * (Real.pi : ℂ)) = (Real.log (2 * Real.pi) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.ofReal_log (by positivity)]
  rw [_root_.deriv_riemannZeta_zero, hlog]

/-- Zeta-regularized log-product $\zeta'(0)$ of the positive natural integers. -/
@[expose] noncomputable def naturalIntLogDeriv : ℂ :=
  deriv riemannZeta 0

/-- Definitional unfolding for `naturalIntLogDeriv`. -/
theorem naturalIntLogDeriv_def : naturalIntLogDeriv = deriv riemannZeta 0 := rfl

/-- Exact value `naturalIntLogDeriv = -(Real.log (2 * Real.pi) : ℂ) / 2`. -/
theorem naturalIntLogDeriv_eq :
    naturalIntLogDeriv = -(Real.log (2 * Real.pi) : ℂ) / 2 :=
  deriv_riemannZeta_zero_eq

/-- Zeta-regularized product of all positive natural integers,
$P = \exp(-\mathrm{Re}\,\zeta'(0))$. -/
@[expose] noncomputable def naturalIntRegProd : ℝ :=
  Real.exp (-naturalIntLogDeriv.re)

/-- Definitional unfolding for `naturalIntRegProd`. -/
theorem naturalIntRegProd_def :
    naturalIntRegProd = Real.exp (-naturalIntLogDeriv.re) := rfl

/-- Complex zeta-regularized product of all positive natural integers,
$\exp(-\zeta'(0))$. -/
@[expose] noncomputable def naturalIntRegProdComplex : ℂ :=
  Complex.exp (-naturalIntLogDeriv)

/-- Definitional unfolding for `naturalIntRegProdComplex`. -/
theorem naturalIntRegProdComplex_def :
    naturalIntRegProdComplex = Complex.exp (-naturalIntLogDeriv) := rfl

/-- Euler's regularized product formula for the positive natural integers:
$P = \exp(-\zeta'(0)) = \sqrt{2\pi}$. -/
theorem naturalIntRegProd_eq : naturalIntRegProd = Real.sqrt (2 * Real.pi) := by
  rw [naturalIntRegProd_def, naturalIntLogDeriv_eq]
  have harg : -(-(Real.log (2 * Real.pi) : ℂ) / 2).re = Real.log (2 * Real.pi) / 2 := by
    simp; ring
  rw [harg, ← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul]
  have hmul : (2 : ℕ) * (Real.log (2 * Real.pi) / 2) = Real.log (2 * Real.pi) := by
    push_cast; ring
  rw [hmul, Real.exp_log (by positivity)]

/-- Complex form of Euler's regularized product formula:
$\exp(-\zeta'(0)) = \sqrt{2\pi}$. -/
theorem naturalIntRegProdComplex_eq :
    naturalIntRegProdComplex = (Real.sqrt (2 * Real.pi) : ℂ) := by
  rw [naturalIntRegProdComplex_def, naturalIntLogDeriv_eq]
  have hneg : -(-(Real.log (2 * Real.pi) : ℂ) / 2) =
      ((Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hneg, ← Complex.ofReal_exp]
  congr 1
  have hre : naturalIntRegProd = Real.exp (Real.log (2 * Real.pi) / 2) := by
    rw [naturalIntRegProd_def, naturalIntLogDeriv_eq]
    simp; ring
  rw [← hre, naturalIntRegProd_eq]

/-! ### Section 2.2: The Möbius Function and the Artin–Hasse Identity -/

/-- For a squarefree natural number $n$, $\mu(n) = (-1)^{|n.\mathrm{primeFactors}|}$. -/
theorem moebius_apply_eq_neg_one_pow_card {n : ℕ} (h : Squarefree n) :
    ArithmeticFunction.moebius n = (-1 : ℤ) ^ n.primeFactors.card := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree h]
  have hcard : ArithmeticFunction.cardDistinctFactors n = ArithmeticFunction.cardFactors n :=
    (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree h.ne_zero).mpr h
  rw [← hcard, ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors]

/-- For a non-squarefree natural number $n$, $\mu(n) = 0$. -/
theorem moebius_apply_eq_zero_of_not_squarefree {n : ℕ} (h : ¬Squarefree n) :
    ArithmeticFunction.moebius n = 0 :=
  ArithmeticFunction.moebius_eq_zero_of_not_squarefree h

/-- Piece-wise characterization of the Möbius function in terms of `Squarefree` and the
number of distinct prime factors. -/
theorem moebius_apply_eq_ite (n : ℕ) :
    ArithmeticFunction.moebius n =
      if Squarefree n then (-1 : ℤ) ^ n.primeFactors.card else 0 := by
  by_cases h : Squarefree n
  · simp [h, moebius_apply_eq_neg_one_pow_card h]
  · simp [h, moebius_apply_eq_zero_of_not_squarefree h]

/-- If $S$ is a finite set of distinct primes, then
$\mu(\prod_{p \in S} p) = (-1)^{|S|}$. -/
theorem moebius_eq_neg_one_pow_of_prod_primes {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) :
    ArithmeticFunction.moebius (∏ p ∈ S, p) = (-1 : ℤ) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    have hp : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ S, q) :=
      Nat.Coprime.prod_right fun q hq ↦
        (hp.coprime_iff_not_dvd).mpr fun hdvd ↦
          hpS ((Nat.prime_dvd_prime_iff_eq hp (hS' q hq)).mp hdvd ▸ hq)
    rw [Finset.prod_insert hpS, Finset.card_insert_of_notMem hpS,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime hp, ih hS', pow_succ']

private def pnatProdMap (p : ℕ+ × ℕ) : ℕ+ :=
  ⟨(p.1 : ℕ) * (p.2 + 1), mul_pos p.1.pos (Nat.succ_pos _)⟩

private def divisorFiberEquiv (m : ℕ+) :
    {p : ℕ+ × ℕ // pnatProdMap p = m} ≃ (m : ℕ).divisors where
  toFun p := ⟨p.1.1, Nat.mem_divisors.mpr ⟨⟨p.1.2 + 1, by
    simpa [pnatProdMap] using congrArg PNat.val p.2.symm⟩, m.pos.ne'⟩⟩
  invFun d :=
    ⟨(⟨d.1, Nat.pos_of_mem_divisors d.2⟩, (m : ℕ) / d.1 - 1), by
      have hd_pos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
      have hd_dvd : d.1 ∣ (m : ℕ) := Nat.dvd_of_mem_divisors d.2
      have hq_pos : 0 < (m : ℕ) / d.1 := Nat.div_pos (Nat.le_of_dvd m.pos hd_dvd) hd_pos
      refine PNat.coe_inj.mp ?_
      change d.1 * ((m : ℕ) / d.1 - 1 + 1) = (m : ℕ)
      rw [Nat.sub_add_cancel hq_pos, Nat.mul_div_cancel' hd_dvd]⟩
  left_inv p := by
    rcases p with ⟨⟨n, k⟩, hp⟩
    have hp_val : (n : ℕ) * (k + 1) = (m : ℕ) := by
      simpa [pnatProdMap] using congrArg PNat.val hp
    refine Subtype.ext (Prod.ext (Subtype.ext rfl) ?_)
    simp [← hp_val, Nat.mul_div_cancel_left _ n.pos]
  right_inv _ := rfl

private lemma sum_moebius_divisors_eq_ite (m : ℕ+) :
    (∑ d ∈ (m : ℕ).divisors, (ArithmeticFunction.moebius d : ℂ)) =
      if m = 1 then 1 else 0 := by
  have hm := congrArg (fun f : ArithmeticFunction ℤ ↦ f (m : ℕ))
    ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hm
  have hm1 : (m : ℕ) = 1 ↔ m = 1 := by simp
  have hcast := congrArg (Int.cast : ℤ → ℂ) hm
  push_cast at hcast
  simpa [hm1] using hcast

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
    have hterm : ∀ d : (m : ℕ).divisors,
        (ArithmeticFunction.moebius ((divisorFiberEquiv m).symm d).1.1 : ℂ) *
          g (pnatProdMap ((divisorFiberEquiv m).symm d).1) =
          (ArithmeticFunction.moebius d.1 : ℂ) * g m := fun d ↦ by
      rw [((divisorFiberEquiv m).symm d).2]
      rfl
    rw [Finset.sum_congr rfl fun d _ ↦ hterm d,
      Finset.sum_attach (m : ℕ).divisors (fun d : ℕ ↦
        (ArithmeticFunction.moebius d : ℂ) * g m),
      ← Finset.sum_mul, sum_moebius_divisors_eq_ite m]
    split_ifs with hm1
    · subst hm1; simp
    · simp
  have h_ite : HasSum (fun m : ℕ+ ↦ if m = 1 then g 1 else 0) (g 1) := hasSum_ite_eq 1 (g 1)
  exact (HasSum.unique (h_fib.congr_fun fun m ↦ (h_fib_val m).symm) h_ite) ▸ hg.hasSum

private lemma summable_ah_double {x : ℂ} (hx : ‖x‖ < 1) :
    Summable (fun p : ℕ+ × ℕ ↦
      (ArithmeticFunction.moebius p.1 : ℂ) *
        (x ^ (pnatProdMap p : ℕ) / (pnatProdMap p : ℂ))) := by
  have hgeom : Summable (fun k : ℕ ↦ ‖x‖ ^ k) :=
    summable_geometric_of_lt_one (norm_nonneg x) hx
  have hgeom_pnat : Summable (fun n : ℕ+ ↦ ‖x‖ ^ (n : ℕ)) :=
    hgeom.comp_injective PNat.coe_injective
  have hbound : Summable (fun p : ℕ+ × ℕ ↦ ‖x‖ ^ (p.1 : ℕ) * ‖x‖ ^ p.2) :=
    hgeom_pnat.mul_of_nonneg hgeom (fun _ ↦ pow_nonneg (norm_nonneg x) _)
      (fun _ ↦ pow_nonneg (norm_nonneg x) _)
  rw [← summable_norm_iff]
  refine hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨n, k⟩ ↦ ?_
  have hmu : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    simpa [Complex.norm_intCast] using
      (Int.cast_le (R := ℝ)).mpr (ArithmeticFunction.abs_moebius_le_one (n := n))
  have hm1 : (1 : ℝ) ≤ (pnatProdMap (n, k) : ℝ) := by exact_mod_cast (pnatProdMap (n, k)).pos
  have hexp : (n : ℕ) + k ≤ (pnatProdMap (n, k) : ℕ) := by
    dsimp [pnatProdMap]
    calc (n : ℕ) + k
      _ ≤ (n : ℕ) + (n : ℕ) * k := Nat.add_le_add_left (Nat.le_mul_of_pos_left k n.pos) _
      _ = (n : ℕ) * (k + 1) := by ring
  calc ‖(ArithmeticFunction.moebius n : ℂ) *
        (x ^ (pnatProdMap (n, k) : ℕ) / (pnatProdMap (n, k) : ℂ))‖
    _ = ‖(ArithmeticFunction.moebius n : ℂ)‖ *
        (‖x‖ ^ (pnatProdMap (n, k) : ℕ) / (pnatProdMap (n, k) : ℝ)) := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    _ ≤ 1 * (‖x‖ ^ (pnatProdMap (n, k) : ℕ) / 1) :=
      mul_le_mul hmu (div_le_div₀ (pow_nonneg (norm_nonneg x) _) le_rfl zero_lt_one hm1)
        (by positivity) zero_le_one
    _ = ‖x‖ ^ (pnatProdMap (n, k) : ℕ) := by ring
    _ ≤ ‖x‖ ^ ((n : ℕ) + k) := pow_le_pow_of_le_one (norm_nonneg x) hx.le hexp
    _ = ‖x‖ ^ (n : ℕ) * ‖x‖ ^ k := pow_add _ _ _

/-- Logarithmic Artin–Hasse identity for $|x| < 1$:
$$\sum_{n=1}^{\infty} \frac{\mu(n)}{n}\bigl(-\log(1 - x^n)\bigr) = x.$$ -/
theorem hasSum_moebius_div_mul_neg_log {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ+ ↦ ((ArithmeticFunction.moebius n : ℂ) / n) *
      (-Complex.log (1 - x ^ (n : ℕ)))) x := by
  let g : ℕ+ → ℂ := fun m ↦ x ^ (m : ℕ) / (m : ℂ)
  have hF : HasSum (fun p : ℕ+ × ℕ ↦
      (ArithmeticFunction.moebius p.1 : ℂ) * g (pnatProdMap p)) x := by
    have h := hasSum_moebius_mul_pnatProdMap (g := g) (summable_ah_double hx)
    simpa [g] using h
  refine hF.prod_fiberwise fun n ↦ ?_
  have hxn : ‖x ^ (n : ℕ)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx n.pos.ne'
  have hrow := (Complex.hasSum_taylorSeries_neg_log' hxn).mul_left
    ((ArithmeticFunction.moebius n : ℂ) / n)
  refine hrow.congr_fun fun k ↦ ?_
  have hm_val : (pnatProdMap (n, k) : ℕ) = (n : ℕ) * (k + 1) := rfl
  dsimp only [g]
  rw [hm_val, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← pow_mul, div_mul_div_comm]
  ring

/-- Exponential Artin–Hasse identity on the open unit disk $|x| < 1$:
$$\prod_{n=1}^{\infty} \exp\Bigl(-\frac{\mu(n)}{n}\log(1 - x^n)\Bigr) = \exp(x).$$ -/
theorem hasProd_exp_neg_moebius_div_mul_log {x : ℂ} (hx : ‖x‖ < 1) :
    HasProd (fun n : ℕ+ ↦
      Complex.exp (-((ArithmeticFunction.moebius n : ℂ) / n) *
        Complex.log (1 - x ^ (n : ℕ)))) (Complex.exp x) := by
  refine (hasSum_moebius_div_mul_neg_log hx).cexp.congr_fun fun n ↦ ?_
  dsimp only [Function.comp_apply]
  congr 1
  ring

/-- Real logarithmic Artin–Hasse identity for $|x| < 1$. -/
theorem hasSum_moebius_div_mul_neg_real_log {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ+ ↦ ((ArithmeticFunction.moebius n : ℝ) / n) *
      (-Real.log (1 - x ^ (n : ℕ)))) x := by
  have hxC : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hx
  refine (hasSum_re (hasSum_moebius_div_mul_neg_log hxC)).congr_fun fun n ↦ ?_
  have hpow : |x ^ (n : ℕ)| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg x) hx n.pos.ne'
  have hpos : 0 < 1 - x ^ (n : ℕ) := sub_pos.mpr (abs_lt.mp hpow).2
  have hlog : Complex.log (1 - (x : ℂ) ^ (n : ℕ)) =
      (Real.log (1 - x ^ (n : ℕ)) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.ofReal_log hpos.le]
  have hcoeff : ((ArithmeticFunction.moebius n : ℂ) / n) =
      (((ArithmeticFunction.moebius n : ℝ) / n : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hlog, hcoeff, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Real Artin–Hasse product identity for $|x| < 1$:
$$\prod_{n=1}^{\infty} (1 - x^n)^{-\mu(n)/n} = \exp(x).$$ -/
theorem hasProd_rpow_neg_moebius_div {x : ℝ} (hx : |x| < 1) :
    HasProd (fun n : ℕ+ ↦
      (1 - x ^ (n : ℕ)) ^ (-(ArithmeticFunction.moebius n : ℝ) / n)) (Real.exp x) := by
  refine (hasSum_moebius_div_mul_neg_real_log hx).rexp.congr_fun fun n ↦ ?_
  have hpow : |x ^ (n : ℕ)| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg x) hx n.pos.ne'
  have hpos : 0 < 1 - x ^ (n : ℕ) := sub_pos.mpr (abs_lt.mp hpow).2
  dsimp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos hpos]
  congr 1
  ring

/-! ### Section 2.2: Prime Zeta Möbius Euler Product and Logarithmic Derivative -/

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
    _ ≤ ‖w‖ / (1 - r) :=
      div_le_div_of_nonneg_left (norm_nonneg w) h1r (sub_le_sub_left hw 1)

private lemma hasSum_neg_log_one_sub_prime_cpow {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun p : Nat.Primes ↦ -Complex.log (1 - (p : ℂ) ^ (-z)))
      (PaperLib.Complex.primeZeta z + PaperLib.Complex.primeZetaHigherPowerSum z) := by
  have hz_pos : 0 < z.re := zero_lt_one.trans hz
  have hr_lt : (2 : ℝ) ^ (-z.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hz_pos)
  have hsum_log : Summable (fun p : Nat.Primes ↦ -Complex.log (1 - (p : ℂ) ^ (-z))) := by
    refine ((PaperLib.Real.summable_prime_rpow_neg_iff.mpr hz).div_const
      (1 - (2 : ℝ) ^ (-z.re))).of_norm_bounded fun p ↦ ?_
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have hnorm : ‖(p : ℂ) ^ (-z)‖ = (p : ℝ) ^ (-z.re) := by
      rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
    have hle : ‖(p : ℂ) ^ (-z)‖ ≤ (2 : ℝ) ^ (-z.re) :=
      hnorm ▸ Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (neg_nonpos.mpr hz_pos.le)
    simpa [hnorm] using norm_neg_log_one_sub_le hr_lt hle
  have hbound : Summable (fun pk : Nat.Primes × ℕ ↦
      (pk.1 : ℝ) ^ (-z.re) * ((2 : ℝ) ^ (-z.re)) ^ pk.2) :=
    (PaperLib.Real.summable_prime_rpow_neg_iff.mpr hz).mul_of_nonneg
      (summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) hr_lt)
      (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _) (fun _ ↦ pow_nonneg (by positivity) _)
  have hpair : Summable (Function.uncurry fun (p : Nat.Primes) (k : ℕ) ↦
      ((p : ℂ) ^ (-z)) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) := by
    rw [← summable_norm_iff]
    refine hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨p, k⟩ ↦ ?_
    have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    have hnorm : ‖(p : ℂ) ^ (-z)‖ = (p : ℝ) ^ (-z.re) := by
      rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
    have hle : (p : ℝ) ^ (-z.re) ≤ (2 : ℝ) ^ (-z.re) :=
      Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (neg_nonpos.mpr hz_pos.le)
    dsimp only [Function.uncurry]
    rw [norm_div, norm_pow, hnorm, Complex.norm_natCast, pow_succ']
    refine (div_le_self (by positivity) hk1).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hp_pos.le _) hle k)
      (Real.rpow_nonneg hp_pos.le _)
  have h_inner : (fun p : Nat.Primes ↦ -Complex.log (1 - (p : ℂ) ^ (-z))) =
      fun p : Nat.Primes ↦ ∑' k : ℕ, ((p : ℂ) ^ (-z)) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) := by
    ext p
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have hnorm : ‖(p : ℂ) ^ (-z)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
      exact (Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (neg_nonpos.mpr hz_pos.le)).trans_lt
        hr_lt
    simpa only [Nat.cast_add, Nat.cast_one] using
      (Complex.hasSum_taylorSeries_neg_log' hnorm).tsum_eq.symm
  have hcomm := (hpair.tsum_comm' (fun p ↦ hpair.prod_factor p)
    (fun k ↦ hpair.prod_symm.prod_factor k)).symm
  have h_term : ∀ k : ℕ,
      (∑' p : Nat.Primes, ((p : ℂ) ^ (-z)) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) =
        PaperLib.Complex.primeZeta (((k + 1 : ℕ) : ℂ) * z) / ((k + 1 : ℕ) : ℂ) := by
    intro k
    rw [tsum_div_const, PaperLib.Complex.primeZeta_def]
    congr 1
    refine tsum_congr fun p ↦ ?_
    rw [← Complex.cpow_nat_mul]
    congr 1
    push_cast
    ring
  have hsum_all : Summable (fun k : ℕ ↦
      PaperLib.Complex.primeZeta (((k + 1 : ℕ) : ℂ) * z) / ((k + 1 : ℕ) : ℂ)) := by
    rw [← summable_nat_add_iff 1]
    simpa [Nat.add_assoc] using PaperLib.Complex.summable_primeZetaHigherPowerSum (by linarith)
  have h_eq : ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-z)) =
      PaperLib.Complex.primeZeta z + PaperLib.Complex.primeZetaHigherPowerSum z := by
    rw [h_inner, hcomm]
    simp_rw [h_term]
    rw [hsum_all.tsum_eq_zero_add]
    simp [PaperLib.Complex.primeZetaHigherPowerSum_def, Nat.add_assoc]
  exact h_eq ▸ hsum_log.hasSum

/-- Product over primes of $\exp(p^{-s})$ equals $\exp(P(s))$ for $\mathrm{Re}(s) > 1$. -/
theorem hasProd_exp_prime_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ Complex.exp ((p : ℂ) ^ (-s)))
      (Complex.exp (PaperLib.Complex.primeZeta s)) := by
  have hsum : HasSum (fun p : Nat.Primes ↦ (p : ℂ) ^ (-s)) (PaperLib.Complex.primeZeta s) := by
    rw [PaperLib.Complex.primeZeta_def]
    exact (PaperLib.Complex.summable_prime_cpow_neg_iff.mpr hs).hasSum
  exact hsum.cexp

private lemma summable_geom_pnat_sub_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ+ ↦ r ^ ((n : ℕ) - 1)) := by
  refine (summable_geometric_of_lt_one hr0 hr1).comp_injective fun a b hab ↦ ?_
  have ha := a.pos
  have hb := b.pos
  exact PNat.coe_inj.mp (by omega)

private lemma summable_prime_moebius_log {s : ℂ} (hs : 1 < s.re) :
    Summable (fun pn : Nat.Primes × ℕ+ ↦
      ((ArithmeticFunction.moebius pn.2 : ℂ) / pn.2) *
        (-Complex.log (1 - (pn.1 : ℂ) ^ (-((pn.2 : ℂ) * s))))) := by
  have hs_pos : 0 < s.re := zero_lt_one.trans hs
  have hr_lt : (2 : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs_pos)
  have h1r : 0 < 1 - (2 : ℝ) ^ (-s.re) := sub_pos.mpr hr_lt
  have hgeom := summable_geom_pnat_sub_one (Real.rpow_nonneg zero_le_two _) hr_lt
  have hp_sum : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-s.re) / (1 - (2 : ℝ) ^ (-s.re))) :=
    (PaperLib.Real.summable_prime_rpow_neg_iff.mpr hs).div_const _
  have hbound := hp_sum.mul_of_nonneg hgeom (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  rw [← summable_norm_iff]
  refine hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨p, n⟩ ↦ ?_
  have hp_pos : 0 < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
  have hmu : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    simpa [Complex.norm_intCast] using
      (Int.cast_le (R := ℝ)).mpr (ArithmeticFunction.abs_moebius_le_one (n := n))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hnorm_w : ‖(p : ℂ) ^ (-((n : ℂ) * s))‖ = (p : ℝ) ^ (-((n : ℕ) : ℝ) * s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos p.prop.pos]
    simp
  have hw_le : ‖(p : ℂ) ^ (-((n : ℂ) * s))‖ ≤ (2 : ℝ) ^ (-s.re) := by
    rw [hnorm_w]
    have hexp : -((n : ℕ) : ℝ) * s.re ≤ -s.re := by nlinarith
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp).trans
      (Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (neg_nonpos.mpr hs_pos.le))
  have hsplit : (p : ℝ) ^ (-((n : ℕ) : ℝ) * s.re) ≤
      (p : ℝ) ^ (-s.re) * ((2 : ℝ) ^ (-s.re)) ^ ((n : ℕ) - 1) := by
    have hn_split : -((n : ℕ) : ℝ) * s.re =
        -s.re + (((n : ℕ) - 1 : ℕ) : ℝ) * (-s.re) := by
      have : ((n : ℕ) : ℝ) = 1 + (((n : ℕ) - 1 : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_sub_of_le n.pos).symm
      rw [this]; ring
    rw [hn_split, Real.rpow_add hp_pos, mul_comm (((n : ℕ) - 1 : ℕ) : ℝ) (-s.re),
      Real.rpow_mul hp_pos.le, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hp_pos.le _)
      (Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (neg_nonpos.mpr hs_pos.le)) _)
      (Real.rpow_nonneg hp_pos.le _)
  calc ‖((ArithmeticFunction.moebius n : ℂ) / n) *
        (-Complex.log (1 - (p : ℂ) ^ (-((n : ℂ) * s))))‖
    _ = (‖(ArithmeticFunction.moebius n : ℂ)‖ / (n : ℝ)) *
        ‖-Complex.log (1 - (p : ℂ) ^ (-((n : ℂ) * s)))‖ := by
      rw [norm_mul, norm_div, Complex.norm_natCast]
    _ ≤ 1 * (‖(p : ℂ) ^ (-((n : ℂ) * s))‖ / (1 - (2 : ℝ) ^ (-s.re))) :=
      mul_le_mul ((div_le_one (by linarith)).mpr (hmu.trans hn1))
        (norm_neg_log_one_sub_le hr_lt hw_le) (norm_nonneg _) zero_le_one
    _ ≤ (p : ℝ) ^ (-s.re) / (1 - (2 : ℝ) ^ (-s.re)) *
        ((2 : ℝ) ^ (-s.re)) ^ ((n : ℕ) - 1) := by
      rw [one_mul, hnorm_w, div_mul_eq_mul_div, div_le_div_iff_of_pos_right h1r]
      exact hsplit

/-- Joint summability of the Artin–Hasse expansion of $\sum_p p^{-s}$ over primes $p$ and
indices $n \ge 1$ for $\mathrm{Re}(s) > 1$. -/
theorem hasSum_uncurry_moebius_div_mul_neg_log_prime {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun pn : Nat.Primes × ℕ+ ↦
      ((ArithmeticFunction.moebius pn.2 : ℂ) / pn.2) *
        (-Complex.log (1 - (pn.1 : ℂ) ^ (-((pn.2 : ℂ) * s)))))
      (PaperLib.Complex.primeZeta s) := by
  have hs_pos : 0 < s.re := zero_lt_one.trans hs
  have hsum := summable_prime_moebius_log hs
  have h_row : ∀ p : Nat.Primes, HasSum (fun n : ℕ+ ↦
      ((ArithmeticFunction.moebius n : ℂ) / n) *
        (-Complex.log (1 - (p : ℂ) ^ (-((n : ℂ) * s))))) ((p : ℂ) ^ (-s)) := by
    intro p
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.two_le
    have hnorm : ‖(p : ℂ) ^ (-s)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos p.prop.pos, Complex.neg_re]
      exact (Real.rpow_le_rpow_of_nonpos zero_lt_two hp2 (neg_nonpos.mpr hs_pos.le)).trans_lt
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs_pos))
    refine (hasSum_moebius_div_mul_neg_log hnorm).congr_fun fun n ↦ ?_
    have hexp : ((p : ℂ) ^ (-s)) ^ (n : ℕ) = (p : ℂ) ^ (-((n : ℂ) * s)) := by
      rw [← Complex.cpow_nat_mul, mul_neg]
    rw [hexp]
  have h_outer : HasSum (fun p : Nat.Primes ↦ (p : ℂ) ^ (-s)) (PaperLib.Complex.primeZeta s) := by
    rw [PaperLib.Complex.primeZeta_def]
    exact (PaperLib.Complex.summable_prime_cpow_neg_iff.mpr hs).hasSum
  have hsigma : HasSum (fun pn : Σ _ : Nat.Primes, ℕ+ ↦
      ((ArithmeticFunction.moebius pn.2 : ℂ) / pn.2) *
        (-Complex.log (1 - (pn.1 : ℂ) ^ (-((pn.2 : ℂ) * s)))))
      (PaperLib.Complex.primeZeta s) :=
    HasSum.sigma_of_hasSum h_outer h_row
      ((Equiv.sigmaEquivProd Nat.Primes ℕ+).summable_iff.mpr hsum)
  exact (Equiv.sigmaEquivProd Nat.Primes ℕ+).hasSum_iff.mp hsigma

/-- Double-sum interchange for the Artin–Hasse expansion of the prime zeta function for
$\mathrm{Re}(s) > 1$. -/
theorem tsum_moebius_div_mul_neg_log_prime_comm {s : ℂ} (hs : 1 < s.re) :
    (∑' p : Nat.Primes, ∑' n : ℕ+,
      ((ArithmeticFunction.moebius n : ℂ) / n) *
        (-Complex.log (1 - (p : ℂ) ^ (-((n : ℂ) * s))))) =
      ∑' n : ℕ+, ∑' p : Nat.Primes,
        ((ArithmeticFunction.moebius n : ℂ) / n) *
          (-Complex.log (1 - (p : ℂ) ^ (-((n : ℂ) * s)))) := by
  have hpair := summable_prime_moebius_log hs
  exact (hpair.tsum_comm' (fun p ↦ hpair.prod_factor p)
    (fun n ↦ hpair.prod_symm.prod_factor n)).symm

/-- Möbius–Euler logarithmic identity for the prime zeta function ($\mathrm{Re}(s) > 1$):
$$\sum_{n=1}^{\infty} \frac{\mu(n)}{n}\bigl(P(ns) + T(ns)\bigr) = P(s).$$ -/
theorem hasSum_moebius_div_mul_primeZeta_add_higherPower {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ+ ↦ ((ArithmeticFunction.moebius n : ℂ) / n) *
      (PaperLib.Complex.primeZeta ((n : ℂ) * s) +
        PaperLib.Complex.primeZetaHigherPowerSum ((n : ℂ) * s)))
      (PaperLib.Complex.primeZeta s) := by
  have hjoint := ((Equiv.prodComm ℕ+ Nat.Primes).hasSum_iff).mpr
    (hasSum_uncurry_moebius_div_mul_neg_log_prime hs)
  refine hjoint.prod_fiberwise fun n ↦ ?_
  have hns : 1 < ((n : ℂ) * s).re := by
    have hre : ((n : ℂ) * s).re = (n : ℝ) * s.re := by simp
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
    rw [hre]; nlinarith
  exact (hasSum_neg_log_one_sub_prime_cpow hns).mul_left
    ((ArithmeticFunction.moebius n : ℂ) / n)

/-- Exponential Möbius–Euler product for the prime zeta function ($\mathrm{Re}(s) > 1$),
noting that $\exp(P(ns) + T(ns)) = \zeta(ns)$ by
`PaperLib.Complex.exp_primeZeta_add_higherPowerSum`. -/
theorem hasProd_exp_moebius_div_mul_primeZeta_add_higherPower {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun n : ℕ+ ↦ Complex.exp (((ArithmeticFunction.moebius n : ℂ) / n) *
      (PaperLib.Complex.primeZeta ((n : ℂ) * s) +
        PaperLib.Complex.primeZetaHigherPowerSum ((n : ℂ) * s))))
      (Complex.exp (PaperLib.Complex.primeZeta s)) :=
  (hasSum_moebius_div_mul_primeZeta_add_higherPower hs).cexp

private lemma primeZeta_add_higherPowerSum_ofReal_im_zero (r : ℝ) :
    (PaperLib.Complex.primeZeta (r : ℂ) +
      PaperLib.Complex.primeZetaHigherPowerSum (r : ℂ)).im = 0 := by
  have h1 : (PaperLib.Complex.primeZeta (r : ℂ)).im = 0 := by
    rw [PaperLib.Complex.primeZeta_ofReal, Complex.ofReal_im]
  have h2 : (PaperLib.Complex.primeZetaHigherPowerSum (r : ℂ)).im = 0 := by
    rw [PaperLib.Complex.primeZetaHigherPowerSum_def]
    have hreal : (fun k : ℕ ↦ PaperLib.Complex.primeZeta (((k + 2 : ℕ) : ℂ) * (r : ℂ)) /
        ((k + 2 : ℕ) : ℂ)) =
        fun k : ℕ ↦ ((PaperLib.Real.primeZeta (((k + 2 : ℕ) : ℝ) * r) /
          ((k + 2 : ℕ) : ℝ) : ℝ) : ℂ) := by
      ext k
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, PaperLib.Complex.primeZeta_ofReal]
      push_cast; rfl
    rw [hreal, ← Complex.ofReal_tsum, Complex.ofReal_im]
  rw [Complex.add_im, h1, h2, add_zero]

private lemma riemannZeta_re_eq_exp_of_one_lt {r : ℝ} (hr : 1 < r) :
    (riemannZeta (r : ℂ)).re =
      Real.exp (PaperLib.Complex.primeZeta (r : ℂ) +
        PaperLib.Complex.primeZetaHigherPowerSum (r : ℂ)).re := by
  have hrC : 1 < (r : ℂ).re := by simpa using hr
  rw [← PaperLib.Complex.exp_primeZeta_add_higherPowerSum hrC]
  nth_rw 1 [← Complex.re_add_im
    (PaperLib.Complex.primeZeta (r : ℂ) + PaperLib.Complex.primeZetaHigherPowerSum (r : ℂ))]
  rw [primeZeta_add_higherPowerSum_ofReal_im_zero r, Complex.ofReal_zero, zero_mul, add_zero,
    ← Complex.ofReal_exp, Complex.ofReal_re]

/-- Real Möbius–Euler product formula for $\exp(P_{\mathbb{R}}(s))$ ($s > 1$):
$$\prod_{n=1}^{\infty} \zeta(ns)^{\mu(n)/n} = \exp(P_{\mathbb{R}}(s)).$$ -/
theorem hasProd_riemannZeta_re_rpow_moebius_div {s : ℝ} (hs : 1 < s) :
    HasProd (fun n : ℕ+ ↦
      (riemannZeta ((n * s : ℝ) : ℂ)).re ^ ((ArithmeticFunction.moebius n : ℝ) / n))
      (Real.exp (PaperLib.Real.primeZeta s)) := by
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  have hsum := hasSum_re (hasSum_moebius_div_mul_primeZeta_add_higherPower hsC)
  rw [(PaperLib.Real.primeZeta_eq_re_complex s).symm] at hsum
  have hsum' : HasSum (fun n : ℕ+ ↦
      ((ArithmeticFunction.moebius n : ℝ) / n) *
        Real.log (riemannZeta ((n * s : ℝ) : ℂ)).re) (PaperLib.Real.primeZeta s) := by
    refine hsum.congr_fun fun n ↦ ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
    have hns : 1 < (n : ℝ) * s := by nlinarith
    have hlog_eq : Real.log (riemannZeta ((n * s : ℝ) : ℂ)).re =
        (PaperLib.Complex.primeZeta ((n : ℂ) * (s : ℂ)) +
          PaperLib.Complex.primeZetaHigherPowerSum ((n : ℂ) * (s : ℂ))).re := by
      rw [riemannZeta_re_eq_exp_of_one_lt hns, Real.log_exp]
      congr 2 <;> push_cast <;> rfl
    have hcoeff : ((ArithmeticFunction.moebius n : ℂ) / n) =
        (((ArithmeticFunction.moebius n : ℝ) / n : ℝ) : ℂ) := by
      push_cast; rfl
    have hterm_im : (PaperLib.Complex.primeZeta ((n : ℂ) * (s : ℂ)) +
        PaperLib.Complex.primeZetaHigherPowerSum ((n : ℂ) * (s : ℂ))).im = 0 := by
      convert primeZeta_add_higherPowerSum_ofReal_im_zero ((n : ℝ) * s) using 2
      push_cast; rfl
    rw [hlog_eq, hcoeff, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      hterm_im, zero_mul, sub_zero]
  refine hsum'.rexp.congr_fun fun n ↦ ?_
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hns : 1 < (n : ℝ) * s := by nlinarith
  have hpos : 0 < (riemannZeta ((n * s : ℝ) : ℂ)).re := by
    rw [riemannZeta_re_eq_exp_of_one_lt hns]
    exact Real.exp_pos _
  dsimp only [Function.comp_apply]
  rw [Real.rpow_def_of_pos hpos, mul_comm]

/-- Derivative of the complex prime zeta function on $\mathrm{Re}(s) > 1$:
$$P'(s) = -\sum_{p} (\ln p)\, p^{-s}.$$ -/
theorem deriv_primeZeta_eq_neg_tsum {s : ℂ} (hs : 1 < s.re) :
    deriv PaperLib.Complex.primeZeta s =
      -∑' p : Nat.Primes, (Real.log p : ℂ) * (p : ℂ) ^ (-s) := by
  let f : ℕ → ℂ := fun n ↦ if n.Prime then 1 else 0
  have hfun : PaperLib.Complex.primeZeta = LSeries f := by
    ext z
    rw [PaperLib.Complex.primeZeta_eq_tsum_ite, LSeries]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [f, Nat.not_prime_zero]
    · rw [LSeries.term_of_ne_zero hn]
      by_cases hp : n.Prime
      · simp [f, hp, div_eq_mul_inv, ← Complex.cpow_neg]
      · simp [f, hp]
  have habsc : LSeries.abscissaOfAbsConv f ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_le_const ⟨1, fun n _ ↦ ?_⟩
    dsimp only [f]
    split_ifs <;> simp
  have habsc_lt : LSeries.abscissaOfAbsConv f < s.re :=
    habsc.trans_lt (by simpa using (EReal.coe_lt_coe_iff.mpr hs))
  rw [hfun, LSeries_deriv habsc_lt, LSeries]
  congr 1
  have heq : (fun n : ℕ ↦ LSeries.term (LSeries.logMul f) s n) =
      fun n : ℕ ↦ if n.Prime then (Real.log n : ℂ) * (n : ℂ) ^ (-s) else 0 := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Nat.not_prime_zero]
    · rw [LSeries.term_of_ne_zero hn, LSeries.logMul]
      by_cases hp : n.Prime
      · simp only [f, hp, ↓reduceIte, mul_one, div_eq_mul_inv, ← Complex.cpow_neg]
        rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
      · simp [f, hp]
  rw [heq]
  exact (Nat.Primes.tsum_eq_tsum_ite (fun n : ℕ ↦ (Real.log n : ℂ) * (n : ℂ) ^ (-s))).symm

private lemma summable_moebius_vonMangoldt {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : ℕ+ × ℕ ↦
      -(ArithmeticFunction.moebius p.1 : ℂ) *
        LSeries.term (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ)) ((p.1 : ℂ) * s) p.2) := by
  have hs_pos : 0 < s.re := zero_lt_one.trans hs
  have hr_lt : (2 : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs_pos)
  have hΛ : Summable (fun m : ℕ ↦
      ‖LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) s m‖) :=
    (ArithmeticFunction.LSeriesSummable_vonMangoldt hs).norm
  have hgeom := summable_geom_pnat_sub_one (Real.rpow_nonneg zero_le_two _) hr_lt
  have hbound := hgeom.mul_of_nonneg hΛ (fun _ ↦ by positivity) (fun _ ↦ norm_nonneg _)
  rw [← summable_norm_iff]
  refine hbound.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun ⟨n, m⟩ ↦ ?_
  rcases lt_or_ge m 2 with hm2 | hm2
  · have hm_zero : m = 0 ∨ m = 1 := by omega
    rcases hm_zero with rfl | rfl
    · simp
    · simp [ArithmeticFunction.vonMangoldt_apply_one]
  · have hm0 : m ≠ 0 := by omega
    have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
    have hmu : ‖-(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
      simpa [Complex.norm_intCast] using
        (Int.cast_le (R := ℝ)).mpr (ArithmeticFunction.abs_moebius_le_one (n := n))
    have hterm_ns :
        ‖LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) ((n : ℂ) * s) m‖ =
          ‖(ArithmeticFunction.vonMangoldt m : ℂ)‖ * (m : ℝ) ^ (-((n : ℕ) : ℝ) * s.re) := by
      rw [LSeries.term_of_ne_zero hm0, norm_div, Complex.norm_natCast_cpow_of_pos (by omega),
        div_eq_mul_inv, ← Real.rpow_neg hm_pos.le]
      simp [neg_mul]
    have hterm_s :
        ‖LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) s m‖ =
          ‖(ArithmeticFunction.vonMangoldt m : ℂ)‖ * (m : ℝ) ^ (-s.re) := by
      rw [LSeries.term_of_ne_zero hm0, norm_div, Complex.norm_natCast_cpow_of_pos (by omega),
        div_eq_mul_inv, ← Real.rpow_neg hm_pos.le]
    have hsplit : (m : ℝ) ^ (-((n : ℕ) : ℝ) * s.re) ≤
        ((2 : ℝ) ^ (-s.re)) ^ ((n : ℕ) - 1) * (m : ℝ) ^ (-s.re) := by
      have hn_split : -((n : ℕ) : ℝ) * s.re =
          (((n : ℕ) - 1 : ℕ) : ℝ) * (-s.re) + (-s.re) := by
        have : ((n : ℕ) : ℝ) = (((n : ℕ) - 1 : ℕ) : ℝ) + 1 := by
          exact_mod_cast (Nat.sub_add_cancel n.pos).symm
        rw [this]; ring
      rw [hn_split, Real.rpow_add hm_pos, mul_comm (((n : ℕ) - 1 : ℕ) : ℝ) (-s.re),
        Real.rpow_mul hm_pos.le, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.rpow_nonneg hm_pos.le _)
        (Real.rpow_le_rpow_of_nonpos zero_lt_two hm2_r (neg_nonpos.mpr hs_pos.le)) _)
        (Real.rpow_nonneg hm_pos.le _)
    calc ‖-(ArithmeticFunction.moebius n : ℂ) *
          LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) ((n : ℂ) * s) m‖
      _ = ‖-(ArithmeticFunction.moebius n : ℂ)‖ *
          (‖(ArithmeticFunction.vonMangoldt m : ℂ)‖ * (m : ℝ) ^ (-((n : ℕ) : ℝ) * s.re)) := by
        rw [norm_mul, hterm_ns]
      _ ≤ 1 * (‖(ArithmeticFunction.vonMangoldt m : ℂ)‖ *
          (((2 : ℝ) ^ (-s.re)) ^ ((n : ℕ) - 1) * (m : ℝ) ^ (-s.re))) :=
        mul_le_mul hmu (mul_le_mul_of_nonneg_left hsplit (norm_nonneg _))
          (by positivity) zero_le_one
      _ = ((2 : ℝ) ^ (-s.re)) ^ ((n : ℕ) - 1) *
          ‖LSeries.term (fun k ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) s m‖ := by
        rw [hterm_s]; ring

/-- Logarithmic-derivative Möbius identity for the prime zeta function ($\mathrm{Re}(s) > 1$):
$$\sum_{n=1}^{\infty} \mu(n) \frac{\zeta'(ns)}{\zeta(ns)} = P'(s).$$ -/
theorem hasSum_moebius_mul_logDeriv_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ+ ↦ (ArithmeticFunction.moebius n : ℂ) *
      (deriv riemannZeta ((n : ℂ) * s) / riemannZeta ((n : ℂ) * s)))
      (deriv PaperLib.Complex.primeZeta s) := by
  let H : ℕ+ × ℕ → ℂ := fun p ↦ -(ArithmeticFunction.moebius p.1 : ℂ) *
    LSeries.term (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ)) ((p.1 : ℂ) * s) p.2
  have hH_sum : Summable H := summable_moebius_vonMangoldt hs
  have h_row : ∀ n : ℕ+, HasSum (fun m : ℕ ↦ H (n, m))
      ((ArithmeticFunction.moebius n : ℂ) *
        (deriv riemannZeta ((n : ℂ) * s) / riemannZeta ((n : ℂ) * s))) := by
    intro n
    have hns : 1 < ((n : ℂ) * s).re := by
      have hre : ((n : ℂ) * s).re = (n : ℝ) * s.re := by simp
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
      rw [hre]; nlinarith
    have hΛ := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hns
    have hL_has : HasSum (LSeries.term (fun m ↦ (ArithmeticFunction.vonMangoldt m : ℂ))
        ((n : ℂ) * s)) (-deriv riemannZeta ((n : ℂ) * s) / riemannZeta ((n : ℂ) * s)) := by
      rw [← hΛ, LSeries]
      exact (ArithmeticFunction.LSeriesSummable_vonMangoldt hns).hasSum
    have hlim : -(ArithmeticFunction.moebius n : ℂ) *
        (-deriv riemannZeta ((n : ℂ) * s) / riemannZeta ((n : ℂ) * s)) =
        (ArithmeticFunction.moebius n : ℂ) *
          (deriv riemannZeta ((n : ℂ) * s) / riemannZeta ((n : ℂ) * s)) := by ring
    simpa only [hlim] using hL_has.mul_left (-(ArithmeticFunction.moebius n : ℂ))
  let ppEquiv : ℕ+ × {m : ℕ // IsPrimePow m} ≃ Nat.Primes × (ℕ+ × ℕ) :=
    ((Equiv.refl ℕ+).prodCongr Nat.Primes.prodNatEquiv.symm).trans
      ⟨fun ⟨n, p, k⟩ ↦ (p, (n, k)), fun ⟨p, n, k⟩ ↦ (n, p, k),
        fun ⟨_, _, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
  let K : Nat.Primes × (ℕ+ × ℕ) → ℂ := fun q ↦
    (ArithmeticFunction.moebius q.2.1 : ℂ) *
      (-(Real.log q.1 : ℂ) * (q.1 : ℂ) ^ (-((pnatProdMap q.2 : ℕ) : ℂ) * s))
  have hK_eq : ∀ q : Nat.Primes × (ℕ+ × ℕ), K q = H (q.2.1, (ppEquiv.symm q).2.1) := by
    rintro ⟨p, n, k⟩
    have hval : (ppEquiv.symm (p, n, k)).2.1 = (p : ℕ) ^ (k + 1) := rfl
    have hne : (p : ℕ) ^ (k + 1) ≠ 0 := pow_ne_zero _ p.prop.ne_zero
    have hΛ_pow : ArithmeticFunction.vonMangoldt ((p : ℕ) ^ (k + 1)) = Real.log p := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
        ArithmeticFunction.vonMangoldt_apply_prime p.prop]
    have hcpow : (((p : ℕ) ^ (k + 1) : ℕ) : ℂ) ^ ((n : ℂ) * s) =
        (p : ℂ) ^ (((pnatProdMap (n, k) : ℕ) : ℂ) * s) := by
      rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul (p : ℕ) (k + 1) ((n : ℂ) * s)]
      congr 1
      dsimp [pnatProdMap]
      push_cast; ring
    dsimp only [K, H]
    rw [hval, LSeries.term_of_ne_zero hne, hΛ_pow, hcpow, div_eq_mul_inv, ← Complex.cpow_neg,
      ← neg_mul]
    ring
  have h_sub_sum : Summable (fun q : ℕ+ × {m : ℕ // IsPrimePow m} ↦ H (q.1, q.2.1)) :=
    hH_sum.comp_injective fun a b hab ↦ by
      rcases a with ⟨n1, ⟨m1, hm1⟩⟩
      rcases b with ⟨n2, ⟨m2, hm2⟩⟩
      have hn : n1 = n2 := (Prod.ext_iff.mp hab).1
      have hm : m1 = m2 := (Prod.ext_iff.mp hab).2
      subst hn hm; rfl
  have hK_sum : Summable K :=
    ((ppEquiv.symm.summable_iff).mpr h_sub_sum).congr fun q ↦ by
      simpa [ppEquiv] using (hK_eq q).symm
  have hK_slice : ∀ p : Nat.Primes,
      HasSum (fun nk : ℕ+ × ℕ ↦ K (p, nk)) (-(Real.log p : ℂ) * (p : ℂ) ^ (-s)) := fun p ↦ by
    have h := hasSum_moebius_mul_pnatProdMap
      (g := fun m : ℕ+ ↦ -(Real.log p : ℂ) * (p : ℂ) ^ (-((m : ℕ) : ℂ) * s))
      (hK_sum.prod_factor p)
    simpa [K] using h
  have h_primes_sum :
      Summable (fun p : Nat.Primes ↦ -(Real.log p : ℂ) * (p : ℂ) ^ (-s)) :=
    hK_sum.prod.congr fun p ↦ (hK_slice p).tsum_eq
  have h_primes_has : HasSum (fun p : Nat.Primes ↦ -(Real.log p : ℂ) * (p : ℂ) ^ (-s))
      (deriv PaperLib.Complex.primeZeta s) := by
    rw [deriv_primeZeta_eq_neg_tsum hs, ← tsum_neg]
    simp_rw [← neg_mul]
    exact h_primes_sum.hasSum
  have hK_has : HasSum K (deriv PaperLib.Complex.primeZeta s) :=
    (Equiv.sigmaEquivProd Nat.Primes (ℕ+ × ℕ)).hasSum_iff.mp
      (HasSum.sigma_of_hasSum h_primes_has hK_slice
        ((Equiv.sigmaEquivProd Nat.Primes (ℕ+ × ℕ)).summable_iff.mpr hK_sum))
  have h_sub_has : HasSum (fun q : ℕ+ × {m : ℕ // IsPrimePow m} ↦ H (q.1, q.2.1))
      (deriv PaperLib.Complex.primeZeta s) := by
    refine ((ppEquiv.hasSum_iff).mpr hK_has).congr_fun fun q ↦ ?_
    dsimp only [Function.comp_apply]
    convert (hK_eq (ppEquiv q)).symm using 2
    ext <;> simp [ppEquiv]
  have h_tsum_H : ∑' p : ℕ+ × ℕ, H p = deriv PaperLib.Complex.primeZeta s := by
    have hsupp : Function.support H ⊆ Set.range (fun q : ℕ+ × {m : ℕ // IsPrimePow m} ↦
        (q.1, q.2.1)) := by
      rintro ⟨n, m⟩ hm
      by_contra hnr
      apply hm
      have hnp : ¬IsPrimePow m := fun hm' ↦ hnr ⟨(n, ⟨m, hm'⟩), rfl⟩
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [H]
      · simp [H, LSeries.term_of_ne_zero hm0, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp]
    have hinj : Function.Injective (fun q : ℕ+ × {m : ℕ // IsPrimePow m} ↦ (q.1, q.2.1)) :=
      fun a b hab ↦ Prod.ext (Prod.ext_iff.mp hab).1 (Subtype.ext (Prod.ext_iff.mp hab).2)
    rw [← hinj.tsum_eq hsupp]
    exact h_sub_has.tsum_eq
  exact (h_tsum_H ▸ hH_sum.hasSum).prod_fiberwise h_row

/-- `tsum` form of the logarithmic derivative formula for `PaperLib.Complex.primeZeta` on
$\mathrm{Re}(s) > 1$. -/
theorem deriv_primeZeta_eq_tsum_moebius_logDeriv {s : ℂ} (hs : 1 < s.re) :
    deriv PaperLib.Complex.primeZeta s = ∑' n : ℕ+, (ArithmeticFunction.moebius n : ℂ) *
      (deriv riemannZeta ((n : ℂ) * s) / riemannZeta ((n : ℂ) * s)) :=
  (hasSum_moebius_mul_logDeriv_riemannZeta hs).tsum_eq.symm

/-! ### Section 1 & 2.2: Zeta-Regularized Product of Natural Primes -/

/-- Inverse Riemann zeta identity for the Möbius Dirichlet series ($\mathrm{Re}(s) > 1$):
$$\sum_{n=1}^{\infty} \mu(n)\, n^{-s} = \frac{1}{\zeta(s)}.$$ -/
theorem LSeries_moebius_eq_inv_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ ↦ (ArithmeticFunction.moebius n : ℂ)) s = (riemannZeta s)⁻¹ :=
  PaperLib.ArithmeticFunction.LSeries_moebius hs

/-- Zeta-regularized value of $\sum_{n \ge 1} \mu(n)$ obtained by evaluating
$L(\mu, s) = 1/\zeta(s)$ at $s = 0$. -/
@[expose] noncomputable def moebiusRegSum : ℂ :=
  (riemannZeta 0)⁻¹

/-- Definitional unfolding for `moebiusRegSum`. -/
theorem moebiusRegSum_def : moebiusRegSum = (riemannZeta 0)⁻¹ := rfl

/-- Exact value `moebiusRegSum = -2`. -/
theorem moebiusRegSum_eq : moebiusRegSum = -2 := by
  rw [moebiusRegSum_def, riemannZeta_zero_eq]
  norm_num

/-- Zeta-regularized logarithmic derivative $Z'(0) = \zeta'(0)/\zeta(0)^2$ for the natural
primes. -/
@[expose] noncomputable def naturalPrimeLogDerivReg : ℂ :=
  deriv riemannZeta 0 / riemannZeta 0 ^ 2

/-- Definitional unfolding for `naturalPrimeLogDerivReg`. -/
theorem naturalPrimeLogDerivReg_def :
    naturalPrimeLogDerivReg = deriv riemannZeta 0 / riemannZeta 0 ^ 2 := rfl

/-- Factorization of `naturalPrimeLogDerivReg` via the zeta-regularized Möbius sum:
$\frac{\zeta'(0)}{\zeta(0)^2} = \frac{\zeta'(0)}{\zeta(0)}\,\zeta(0)^{-1}$. -/
theorem naturalPrimeLogDerivReg_eq_logDeriv_mul_moebiusRegSum :
    naturalPrimeLogDerivReg = (deriv riemannZeta 0 / riemannZeta 0) * moebiusRegSum := by
  rw [naturalPrimeLogDerivReg_def, moebiusRegSum_def]
  ring

/-- Exact value $Z'(0) = \zeta'(0)/\zeta(0)^2 = -2\ln(2\pi)$. -/
theorem naturalPrimeLogDerivReg_eq :
    naturalPrimeLogDerivReg = -2 * (Real.log (2 * Real.pi) : ℂ) := by
  rw [naturalPrimeLogDerivReg_def, deriv_riemannZeta_zero_eq, riemannZeta_zero_eq]
  ring

/-- Zeta-regularized product of all natural primes,
$\Pi = \exp(-\mathrm{Re}\,Z'(0)_{\mathrm{reg}})$. -/
@[expose] noncomputable def naturalPrimeRegProd : ℝ :=
  Real.exp (-naturalPrimeLogDerivReg.re)

/-- Definitional unfolding for `naturalPrimeRegProd`. -/
theorem naturalPrimeRegProd_def :
    naturalPrimeRegProd = Real.exp (-naturalPrimeLogDerivReg.re) := rfl

/-- Complex zeta-regularized product of all natural primes,
$\exp(-Z'(0)_{\mathrm{reg}})$. -/
@[expose] noncomputable def naturalPrimeRegProdComplex : ℂ :=
  Complex.exp (-naturalPrimeLogDerivReg)

/-- Definitional unfolding for `naturalPrimeRegProdComplex`. -/
theorem naturalPrimeRegProdComplex_def :
    naturalPrimeRegProdComplex = Complex.exp (-naturalPrimeLogDerivReg) := rfl

/-- Muñoz García–Pérez-Marco evaluation of the regularized product of natural primes:
$\Pi = 4\pi^2$. -/
theorem naturalPrimeRegProd_eq : naturalPrimeRegProd = 4 * Real.pi ^ 2 := by
  rw [naturalPrimeRegProd_def, naturalPrimeLogDerivReg_eq]
  have hre : -(-2 * (Real.log (2 * Real.pi) : ℂ)).re =
      Real.log (2 * Real.pi) + Real.log (2 * Real.pi) := by
    simp; ring
  rw [hre, Real.exp_add, Real.exp_log (by positivity)]
  ring

/-- Complex form of the regularized product of natural primes: $\Pi = 4\pi^2$. -/
theorem naturalPrimeRegProdComplex_eq :
    naturalPrimeRegProdComplex = 4 * (Real.pi : ℂ) ^ 2 := by
  rw [naturalPrimeRegProdComplex_def, naturalPrimeLogDerivReg_eq]
  have hneg : -(-2 * (Real.log (2 * Real.pi) : ℂ)) =
      ((2 * Real.log (2 * Real.pi) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hneg, ← Complex.ofReal_exp]
  have hexp : Real.exp (2 * Real.log (2 * Real.pi)) = 4 * Real.pi ^ 2 := by
    have hre : naturalPrimeRegProd = Real.exp (2 * Real.log (2 * Real.pi)) := by
      rw [naturalPrimeRegProd_def, naturalPrimeLogDerivReg_eq]
      simp
    rw [← hre, naturalPrimeRegProd_eq]
  rw [hexp]
  push_cast; ring

/-- Power relation between the regularized products of natural primes and natural integers:
$\Pi = P^4$. -/
theorem naturalPrimeRegProd_eq_pow_four :
    naturalPrimeRegProd = naturalIntRegProd ^ 4 := by
  rw [naturalPrimeRegProd_eq, naturalIntRegProd_eq]
  have hsq : Real.sqrt (2 * Real.pi) ^ 4 = (Real.sqrt (2 * Real.pi) ^ 2) ^ 2 := by ring
  rw [hsq, Real.sq_sqrt (by positivity)]
  ring

/-- Complex form of the power relation $\Pi = P^4$. -/
theorem naturalPrimeRegProdComplex_eq_pow_four :
    naturalPrimeRegProdComplex = naturalIntRegProdComplex ^ 4 := by
  rw [naturalPrimeRegProdComplex_eq, naturalIntRegProdComplex_eq]
  have h := congrArg (Complex.ofReal : ℝ → ℂ) naturalPrimeRegProd_eq_pow_four
  rw [naturalPrimeRegProd_eq, naturalIntRegProd_eq] at h
  push_cast at h
  exact h

end Papers.arxiv_2510_24271

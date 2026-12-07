module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls", arXiv:2502.09136 (v2),
   https://arxiv.org/abs/2502.09136v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09136.GenericQBallRG

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Section 3.2: Non-Generic Universality Classes

Formalizes Section 3.2 of *Oscillons from $Q$-balls* (`arXiv:2502.09136v2`, Eqs. 496–614):
* General `n ≥ 1` universality family `(\partial^2 + 1)\Psi = (n + 1)\Psi |\Psi|^{2n}` solved
  exactly on all of `ℝ^2` by `(\lambda / \cosh(n\lambda x))^{1/n} \exp(i\sqrt{1 - \lambda^2} t)`
  (Eqs. 605–614).
* Sextic universality class (`a_3 = a_4 = 0`, Eq. 497–553) and degenerate generic models
  (`10 a_3^2 + 9 a_4 = 0`): 5th-order hierarchy `(\phi_1, \phi_4, \phi_5)`, secular PDE
  reduction to `(\partial^2 + 1)\Psi = 3\Psi |\Psi|^4`, and exact sextic `Q`-ball.
* Quintic-induced 7th-order universality class (`a_3 = a_4 = a_6 = 0, a_5 = 1`, Eqs. 559–600):
  hierarchy `(\phi_1, \phi_4, \phi_7)` with corrected Eq. (576) coefficient `23/90` (counterexample
  to paper's `29/90`), secular RG equation `2i \partial_{\theta_0} A + \partial^2 A =
  \frac{252}{5}\varepsilon^6 A |A|^6`, equivalence with `(\partial^2 + 1)\Psi = 4\Psi |\Psi|^6`,
  and exact quintic-class `Q`-ball.

## Source correspondence

* `RG_oscillon_long_v9.tex` (`arXiv:2502.09136v2`), Section 3.2, lines 492, 546, Eqs. (496)–(614).

## Formalization Notes

* Eq. (576): coefficient of `A_0^5 |A_0|^2 \exp(5 i \theta)` in `\phi_7` is `23/90`, not `29/90`.
* Line 546: for degenerate generic models (`10 a_3^2 + 9 a_4 = 0`), the fifth-order RG
  coefficient is `-\beta = 10 a_6 + 56 a_3 a_5 / 3 - 284 a_3^4 / 27`, so the focusing sextic PDE
  `(\partial^2 + 1)\Psi = 3\Psi |\Psi|^4` holds only when `0 < -\beta`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2502_09136

/-! ### 1. General $n \ge 1$ Universality Family of Exact $Q$-Balls (Eqs. 605–614) -/

section PowerQBallFamily

/-- Exact stationary `Q`-ball of the `n`-th universality class (`n ≥ 1`):
`\Psi_n(x, t) = (\lambda / \cosh(n \lambda x))^{1/n} \exp(i\sqrt{1 - \lambda^2} t)` (Eq. 613).
Requires `0 ≤ \lambda` when `n` is odd/even for the real `1/n` power to match `rpow`. -/
def powerQBall (n : ℕ) (lam : ℝ) (p : ℝ × ℝ) : ℂ :=
  ((lam ^ ((n : ℝ)⁻¹) * (Real.cosh ((n : ℝ) * lam * p.1)) ^ (-(n : ℝ)⁻¹) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (Real.sqrt (1 - lam ^ 2) * p.2 : ℂ))

theorem powerQBall_def (n : ℕ) (lam : ℝ) (p : ℝ × ℝ) :
    powerQBall n lam p =
      ((lam ^ ((n : ℝ)⁻¹) * (Real.cosh ((n : ℝ) * lam * p.1)) ^ (-(n : ℝ)⁻¹) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.sqrt (1 - lam ^ 2) * p.2 : ℂ)) := rfl

theorem powerQBall_normSq {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) (p : ℝ × ℝ) :
    Complex.normSq (powerQBall n lam p) ^ n =
      lam ^ 2 * (Real.cosh ((n : ℝ) * lam * p.1)) ^ (-2 : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  have hre : (Complex.I * (Real.sqrt (1 - lam ^ 2) * p.2 : ℂ)).re = 0 := by simp
  have hce : Complex.normSq (Complex.exp (Complex.I * (Real.sqrt (1 - lam ^ 2) * p.2 : ℂ))) =
      1 := by
    have hnorm : ‖Complex.exp (Complex.I * (Real.sqrt (1 - lam ^ 2) * p.2 : ℂ))‖ = 1 := by
      rw [Complex.norm_exp, hre, Real.exp_zero]
    rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
  have hbase : Complex.normSq (powerQBall n lam p) =
      (lam ^ ((n : ℝ)⁻¹)) ^ 2 * ((Real.cosh ((n : ℝ) * lam * p.1)) ^ (-(n : ℝ)⁻¹)) ^ 2 := by
    simp only [powerQBall_def, Complex.normSq_mul, Complex.normSq_ofReal, hce, mul_one]
    ring
  rw [hbase, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 n]
  have hpow_lam : (lam ^ ((n : ℝ)⁻¹)) ^ (n * 2) = lam ^ 2 := by
    rw [pow_mul, ← Real.rpow_natCast (lam ^ ((n : ℝ)⁻¹)) n, ← Real.rpow_mul hlam,
      inv_mul_cancel₀ hn0, Real.rpow_one]
  have hcosh_pos : 0 < Real.cosh ((n : ℝ) * lam * p.1) := Real.cosh_pos _
  have hpow_cosh : ((Real.cosh ((n : ℝ) * lam * p.1)) ^ (-(n : ℝ)⁻¹)) ^ (n * 2) =
      (Real.cosh ((n : ℝ) * lam * p.1)) ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast _ (n * 2), ← Real.rpow_mul hcosh_pos.le]
    congr 1
    push_cast
    field_simp [hn0]
  rw [hpow_lam, hpow_cosh]

/-- Exact PDE verification of the general `n ≥ 1` universality class (Eqs. 609–613):
for `0 ≤ \lambda ≤ 1` and `n ≥ 1`, `powerQBall n lam` solves
`(\partial^2 + 1)\Psi = (n + 1)\Psi |\Psi|^{2n}` everywhere on `ℝ^2`. -/
theorem powerQBall_solves_eq {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (p : ℝ × ℝ) :
    kleinGordonOp (powerQBall n lam) p =
      ((n + 1 : ℝ) : ℂ) * powerQBall n lam p * (Complex.normSq (powerQBall n lam p) : ℂ) ^ n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)
  let c := lam ^ ((n : ℝ)⁻¹)
  let a := (n : ℝ) * lam
  let q := -(n : ℝ)⁻¹
  let f : ℝ → ℝ := fun x ↦ c * (Real.cosh (a * x)) ^ q
  have hf : ContDiff ℝ 2 f :=
    (contDiff_const.mul (contDiff_cosh_rpow a q)).of_le (by simp)
  have hdd : deriv (deriv f) p.1 =
      lam ^ 2 * f p.1 - (n + 1 : ℝ) * lam ^ 2 * (Real.cosh (a * p.1)) ^ (-2 : ℝ) * f p.1 := by
    have hd1 : deriv f = fun x ↦ c * deriv (fun y ↦ (Real.cosh (a * y)) ^ q) x := by
      ext x
      have hc := ((contDiff_cosh_rpow a q).differentiable (by decide)) x
      exact (hc.hasDerivAt.const_mul c).deriv
    have hd2 : deriv (deriv f) p.1 =
        c * deriv (deriv (fun y ↦ (Real.cosh (a * y)) ^ q)) p.1 := by
      rw [hd1]
      have hc := ((contDiff_cosh_rpow a q).of_le le_top :
        ContDiff ℝ 2 _).differentiable_deriv_two p.1
      exact (hc.hasDerivAt.const_mul c).deriv
    rw [hd2, secondDeriv_cosh_rpow a q p.1]
    have hq2a2 : q ^ 2 * a ^ 2 = lam ^ 2 := by
      dsimp [q, a]
      field_simp [hn0]
    have hqq1a2 : q * (q - 1) * a ^ 2 = (n + 1 : ℝ) * lam ^ 2 := by
      dsimp [q, a]
      field_simp [hn0]
      ring
    have hcosh_pos : 0 < Real.cosh (a * p.1) := Real.cosh_pos _
    have hrm2 : (Real.cosh (a * p.1)) ^ (q - 2) =
        (Real.cosh (a * p.1)) ^ (-2 : ℝ) * (Real.cosh (a * p.1)) ^ q := by
      rw [← Real.rpow_add hcosh_pos]
      congr 1; ring
    rw [hq2a2, hqq1a2, hrm2]
    simp only [f]
    ring
  have hω : 1 - Real.sqrt (1 - lam ^ 2) ^ 2 = lam ^ 2 := by
    have hnn : 0 ≤ 1 - lam ^ 2 := by nlinarith
    rw [Real.sq_sqrt hnn]; ring
  have hkg := kleinGordonOp_real_mul_cexp_time hf (Real.sqrt (1 - lam ^ 2)) p
  have hsub : (1 - Real.sqrt (1 - lam ^ 2) ^ 2) * f p.1 - deriv (deriv f) p.1 =
      (n + 1 : ℝ) * f p.1 * (lam ^ 2 * (Real.cosh (a * p.1)) ^ (-2 : ℝ)) := by
    rw [hω, hdd]
    ring
  have hns : ((Complex.normSq (powerQBall n lam p) : ℝ) : ℂ) ^ n =
      ((lam ^ 2 * (Real.cosh ((n : ℝ) * lam * p.1)) ^ (-2 : ℝ) : ℝ) : ℂ) := by
    have := congrArg (fun x : ℝ ↦ (x : ℂ)) (powerQBall_normSq hn h0 p)
    simpa using this
  rw [hns,
    show powerQBall n lam = fun r ↦ (f r.1 : ℂ) *
      Complex.exp (Complex.I * (Real.sqrt (1 - lam ^ 2) * r.2 : ℂ)) from rfl]
  rw [hkg, hsub]
  simp only [f, c, a, q]
  push_cast
  ring

end PowerQBallFamily

/-! ### 2. Sextic Universality Class ($a_3 = a_4 = 0$, Eqs. 497–553) -/

section SexticClass

/-- Holomorphic half `A₀ \exp(i\theta)` of the first-order bare field in the sextic hierarchy
(Eq. 514). -/
def sexticPhi1C (q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) : ℂ :=
  A₀ * Complex.exp (Complex.I * (lorentzTheta q p : ℂ))

/-- Real first-order bare field `\phi_1 = A_0 \exp(i\theta) + \text{c.c.}` in the sextic hierarchy
(Eq. 514). -/
def sexticPhi1 (q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) : ℝ :=
  (sexticPhi1C q A₀ p + star (sexticPhi1C q A₀ p)).re

/-- Holomorphic half of the fourth-order bare field `\phi_4` in the sextic hierarchy (Eq. 515). -/
def sexticPhi4C (a₅ q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) : ℂ :=
  -((a₅ : ℂ) / 15) * A₀ ^ 4 * Complex.exp (4 * Complex.I * (lorentzTheta q p : ℂ)) -
    (4 * (a₅ : ℂ) / 3) * A₀ ^ 2 * (Complex.normSq A₀ : ℂ) *
      Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ)) +
    3 * (a₅ : ℂ) * (Complex.normSq A₀ : ℂ) ^ 2

/-- Real fourth-order bare field `\phi_4` in the sextic hierarchy (Eq. 515). -/
def sexticPhi4 (a₅ q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) : ℝ :=
  (sexticPhi4C a₅ q A₀ p + star (sexticPhi4C a₅ q A₀ p)).re

/-- Holomorphic half of the fifth-order bare field `\phi_5` with secular profile `S` in the sextic
hierarchy (Eq. 516). -/
def sexticPhi5C (a₆ q : ℝ) (A₀ : ℂ) (S : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -((a₆ : ℂ) / 24) * A₀ ^ 5 * Complex.exp (5 * Complex.I * (lorentzTheta q p : ℂ)) -
    (5 * (a₆ : ℂ) / 8) * A₀ ^ 3 * (Complex.normSq A₀ : ℂ) *
      Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ)) +
    10 * (a₆ : ℂ) * A₀ * (Complex.normSq A₀ : ℂ) ^ 2 *
      S (lorentzTheta q p, lorentzThetaBar q p) *
      Complex.exp (Complex.I * (lorentzTheta q p : ℂ))

/-- Real fifth-order bare field `\phi_5` with secular profile `S` in the sextic hierarchy
(Eq. 516). -/
def sexticPhi5 (a₆ q : ℝ) (A₀ : ℂ) (S : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  (sexticPhi5C a₆ q A₀ S p + star (sexticPhi5C a₆ q A₀ S p)).re

private lemma contDiff_cexp_lor (k : ℤ) (q : ℝ) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (lorentzTheta q p : ℂ))) := by
  have hθ : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ ((lorentzTheta q p : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_lorentzTheta q)
  have hexp : ContDiff ℝ ⊤
      (fun p : ℝ × ℝ ↦ Complex.exp ((k : ℂ) * Complex.I * (lorentzTheta q p : ℂ))) :=
    Complex.contDiff_exp.comp (contDiff_const.mul hθ)
  exact hexp.of_le le_top

private lemma contDiff_cexp_lor_one (q : ℝ) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) := by
  have h := contDiff_cexp_lor 1 q
  simpa using h

private lemma cexp_lor_star (k : ℤ) (q : ℝ) (p : ℝ × ℝ) :
    star (Complex.exp ((k : ℂ) * Complex.I * (lorentzTheta q p : ℂ))) =
      Complex.exp ((-(k : ℤ) : ℂ) * Complex.I * (lorentzTheta q p : ℂ)) := by
  have h : star ((k : ℂ) * Complex.I * (lorentzTheta q p : ℂ)) =
      (-(k : ℤ) : ℂ) * Complex.I * (lorentzTheta q p : ℂ) := by
    simp [mul_comm]
  change (starRingEnd ℂ) (Complex.exp ((k : ℂ) * Complex.I * (lorentzTheta q p : ℂ))) = _
  rw [← Complex.exp_conj]
  simp

private lemma mul_star_eq_normSq (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  change z * starRingEnd ℂ z = _
  exact Complex.mul_conj z

private lemma sexticPhi1_ofReal (q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) :
    ((sexticPhi1 q A₀ p : ℝ) : ℂ) =
      A₀ * Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) +
        star A₀ * Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) := by
  have h1 : ((sexticPhi1 q A₀ p : ℝ) : ℂ) = sexticPhi1C q A₀ p + star (sexticPhi1C q A₀ p) :=
    Complex.ext (by simp [sexticPhi1]) (by simp [sexticPhi1])
  rw [h1]
  simp only [sexticPhi1C, star_mul]
  rw [show star (Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) =
      Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) by
    simpa using cexp_lor_star 1 q p]
  ring

/-- Fourth-order field satisfies `(\partial^2 + 1) \phi_4 = a_5 \phi_1^4` pointwise (Eq. 510). -/
theorem kleinGordonOp_sexticPhi4 (a₅ q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) :
    kleinGordonOp (sexticPhi4 a₅ q A₀) p = a₅ * (sexticPhi1 q A₀ p) ^ 4 := by
  let t4 (r : ℝ × ℝ) : ℂ :=
    -((a₅ : ℂ) / 15) * A₀ ^ 4 * Complex.exp ((4 : ℤ) * Complex.I * (lorentzTheta q r : ℂ))
  let t2 (r : ℝ × ℝ) : ℂ :=
    -(4 * (a₅ : ℂ) / 3) * A₀ ^ 2 * (Complex.normSq A₀ : ℂ) *
      Complex.exp ((2 : ℤ) * Complex.I * (lorentzTheta q r : ℂ))
  let c0 : ℂ := 3 * (a₅ : ℂ) * (Complex.normSq A₀ : ℂ) ^ 2
  have ht4 : ContDiff ℝ 2 t4 := contDiff_const.mul (contDiff_cexp_lor 4 q)
  have ht2 : ContDiff ℝ 2 t2 := contDiff_const.mul (contDiff_cexp_lor 2 q)
  have hsplit : sexticPhi4C a₅ q A₀ = fun r ↦ t4 r + t2 r + c0 := by
    ext r; simp only [sexticPhi4C, t4, t2, c0]; push_cast; ring
  have hC : kleinGordonOp (sexticPhi4C a₅ q A₀) p =
      (a₅ : ℂ) * A₀ ^ 4 * Complex.exp (4 * Complex.I * (lorentzTheta q p : ℂ)) +
        4 * (a₅ : ℂ) * A₀ ^ 2 * (Complex.normSq A₀ : ℂ) *
          Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ)) + c0 := by
    rw [hsplit, kleinGordonOp_add (ht4.add ht2) contDiff_const p, kleinGordonOp_add ht4 ht2 p]
    simp only [t4, t2, kleinGordonOp_const_mul, kleinGordonOp_cexp_harmonic, kleinGordonOp_const]
    push_cast; ring
  have hre := kleinGordonOp_re_add_conj (u := sexticPhi4C a₅ q A₀)
    (by rw [hsplit]; exact (ht4.add ht2).add contDiff_const) p
  have hreal : (kleinGordonOp (sexticPhi4C a₅ q A₀) p +
      star (kleinGordonOp (sexticPhi4C a₅ q A₀) p)).im = 0 := by
    change (kleinGordonOp (sexticPhi4C a₅ q A₀) p).im +
      (starRingEnd ℂ (kleinGordonOp (sexticPhi4C a₅ q A₀) p)).im = 0
    simp; ring
  have hfull : ((kleinGordonOp (sexticPhi4 a₅ q A₀) p : ℝ) : ℂ) =
      kleinGordonOp (sexticPhi4C a₅ q A₀) p + star (kleinGordonOp (sexticPhi4C a₅ q A₀) p) :=
    Complex.ext hre hreal.symm
  let e1 := Complex.exp (Complex.I * (lorentzTheta q p : ℂ))
  let em1 := Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))
  let e2 := Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ))
  let em2 := Complex.exp ((-2 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))
  let e4 := Complex.exp (4 * Complex.I * (lorentzTheta q p : ℂ))
  let em4 := Complex.exp ((-4 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))
  have he1m1 : e1 * em1 = 1 := by
    dsimp [e1, em1]; rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
  have he1p2 : e1 ^ 2 = e2 := by
    dsimp [e1, e2]; rw [sq, ← Complex.exp_add]; congr 1; ring
  have hem1p2 : em1 ^ 2 = em2 := by
    dsimp [em1, em2]; rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
  have he1p4 : e1 ^ 4 = e4 := by
    dsimp [e1, e4]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hem1p4 : em1 ^ 4 = em4 := by
    dsimp [em1, em4]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hns : A₀ * star A₀ = (Complex.normSq A₀ : ℂ) := mul_star_eq_normSq A₀
  have hphi1 : ((sexticPhi1 q A₀ p : ℝ) : ℂ) = A₀ * e1 + star A₀ * em1 :=
    sexticPhi1_ofReal q A₀ p
  have hstarC : star (kleinGordonOp (sexticPhi4C a₅ q A₀) p) =
      (a₅ : ℂ) * star A₀ ^ 4 * em4 +
        4 * (a₅ : ℂ) * star A₀ ^ 2 * (Complex.normSq A₀ : ℂ) * em2 + c0 := by
    rw [hC]
    have hs4 : star (Complex.exp (4 * Complex.I * (lorentzTheta q p : ℂ))) = em4 := by
      simpa [em4] using cexp_lor_star 4 q p
    have hs2 : star (Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ))) = em2 := by
      simpa [em2] using cexp_lor_star 2 q p
    have hns_s : star (Complex.normSq A₀ : ℂ) = (Complex.normSq A₀ : ℂ) := by simp
    have ha₅s : star (a₅ : ℂ) = (a₅ : ℂ) := by simp
    have hc0s : star c0 = c0 := by simp [c0]
    simp only [star_add, star_mul, star_pow, star_ofNat, hns_s, ha₅s, hc0s]
    rw [hs4, hs2]
    ring
  have hfin : ((kleinGordonOp (sexticPhi4 a₅ q A₀) p : ℝ) : ℂ) =
      ((a₅ * (sexticPhi1 q A₀ p) ^ 4 : ℝ) : ℂ) := by
    push_cast
    rw [hfull, hstarC, hC, hphi1]
    simp only [c0]
    rw [← hns,
      show Complex.exp (4 * Complex.I * (lorentzTheta q p : ℂ)) = e1 ^ 4 from he1p4.symm,
      ← hem1p4,
      show Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ)) = e1 ^ 2 from he1p2.symm,
      ← hem1p2]
    calc
      (a₅ : ℂ) * A₀ ^ 4 * e1 ^ 4 +
          4 * (a₅ : ℂ) * A₀ ^ 2 * (A₀ * star A₀) * e1 ^ 2 +
          3 * (a₅ : ℂ) * (A₀ * star A₀) ^ 2 +
        ((a₅ : ℂ) * star A₀ ^ 4 * em1 ^ 4 +
          4 * (a₅ : ℂ) * star A₀ ^ 2 * (A₀ * star A₀) * em1 ^ 2 +
          3 * (a₅ : ℂ) * (A₀ * star A₀) ^ 2)
        = (a₅ : ℂ) * (A₀ ^ 4 * e1 ^ 4 + 4 * A₀ ^ 3 * star A₀ * (e1 ^ 2 * (e1 * em1)) +
            6 * A₀ ^ 2 * star A₀ ^ 2 * (e1 * em1) ^ 2 +
            4 * A₀ * star A₀ ^ 3 * (em1 ^ 2 * (e1 * em1)) + star A₀ ^ 4 * em1 ^ 4) := by
          rw [he1m1]; ring
      _ = (a₅ : ℂ) * (A₀ * e1 + star A₀ * em1) ^ 4 := by ring
  exact Complex.ofReal_injective hfin

/-- Fifth-order field satisfies `(\partial^2 + 1) \phi_5 = a_6 \phi_1^5` whenever
`rgSecularOp S = 1` (Eq. 511, 517). -/
theorem kleinGordonOp_sexticPhi5 (a₆ q : ℝ) (A₀ : ℂ) {S : ℝ × ℝ → ℂ}
    (hSc : ContDiff ℝ 2 S) (hS : ∀ r, rgSecularOp S r = 1) (p : ℝ × ℝ) :
    kleinGordonOp (sexticPhi5 a₆ q A₀ S) p = a₆ * (sexticPhi1 q A₀ p) ^ 5 := by
  let t5 (r : ℝ × ℝ) : ℂ :=
    -((a₆ : ℂ) / 24) * A₀ ^ 5 * Complex.exp ((5 : ℤ) * Complex.I * (lorentzTheta q r : ℂ))
  let t3 (r : ℝ × ℝ) : ℂ :=
    -(5 * (a₆ : ℂ) / 8) * A₀ ^ 3 * (Complex.normSq A₀ : ℂ) *
      Complex.exp ((3 : ℤ) * Complex.I * (lorentzTheta q r : ℂ))
  let t1 (r : ℝ × ℝ) : ℂ :=
    10 * (a₆ : ℂ) * A₀ * (Complex.normSq A₀ : ℂ) ^ 2 *
      (S (lorentzTheta q r, lorentzThetaBar q r) *
        Complex.exp (Complex.I * (lorentzTheta q r : ℂ)))
  have ht5 : ContDiff ℝ 2 t5 := contDiff_const.mul (contDiff_cexp_lor 5 q)
  have ht3 : ContDiff ℝ 2 t3 := contDiff_const.mul (contDiff_cexp_lor 3 q)
  have ht1 : ContDiff ℝ 2 t1 := by
    have hc : ContDiff ℝ 2 (fun r ↦ (lorentzTheta q r, lorentzThetaBar q r)) :=
      ((contDiff_lorentzTheta q).prodMk (contDiff_lorentzThetaBar q)).of_le (by simp)
    exact contDiff_const.mul ((hSc.comp hc).mul (contDiff_cexp_lor_one q))
  have hsplit : sexticPhi5C a₆ q A₀ S = fun r ↦ t5 r + t3 r + t1 r := by
    ext r; simp only [sexticPhi5C, t5, t3, t1]; push_cast; ring
  have hC : kleinGordonOp (sexticPhi5C a₆ q A₀ S) p =
      (a₆ : ℂ) * A₀ ^ 5 * Complex.exp (5 * Complex.I * (lorentzTheta q p : ℂ)) +
        5 * (a₆ : ℂ) * A₀ ^ 3 * (Complex.normSq A₀ : ℂ) *
          Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ)) +
        10 * (a₆ : ℂ) * A₀ * (Complex.normSq A₀ : ℂ) ^ 2 *
          Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by
    rw [hsplit, kleinGordonOp_add (ht5.add ht3) ht1 p, kleinGordonOp_add ht5 ht3 p]
    have hk5 : kleinGordonOp t5 p =
        (a₆ : ℂ) * A₀ ^ 5 * Complex.exp (5 * Complex.I * (lorentzTheta q p : ℂ)) := by
      simp only [t5, kleinGordonOp_const_mul, kleinGordonOp_cexp_harmonic]
      push_cast; ring
    have hk3 : kleinGordonOp t3 p =
        5 * (a₆ : ℂ) * A₀ ^ 3 * (Complex.normSq A₀ : ℂ) *
          Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ)) := by
      simp only [t3, kleinGordonOp_const_mul, kleinGordonOp_cexp_harmonic]
      push_cast; ring
    have hk1 : kleinGordonOp t1 p =
        10 * (a₆ : ℂ) * A₀ * (Complex.normSq A₀ : ℂ) ^ 2 *
          Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by
      simp only [t1, kleinGordonOp_const_mul]
      rw [kleinGordonOp_mul_cexp_lorentz q hSc p, hS _, one_mul]
    rw [hk5, hk3, hk1]
  have hre := kleinGordonOp_re_add_conj (u := sexticPhi5C a₆ q A₀ S)
    (by rw [hsplit]; exact (ht5.add ht3).add ht1) p
  have hreal : (kleinGordonOp (sexticPhi5C a₆ q A₀ S) p +
      star (kleinGordonOp (sexticPhi5C a₆ q A₀ S) p)).im = 0 := by
    change (kleinGordonOp (sexticPhi5C a₆ q A₀ S) p).im +
      (starRingEnd ℂ (kleinGordonOp (sexticPhi5C a₆ q A₀ S) p)).im = 0
    simp; ring
  have hfull : ((kleinGordonOp (sexticPhi5 a₆ q A₀ S) p : ℝ) : ℂ) =
      kleinGordonOp (sexticPhi5C a₆ q A₀ S) p + star (kleinGordonOp (sexticPhi5C a₆ q A₀ S) p) :=
    Complex.ext hre hreal.symm
  let e1 := Complex.exp (Complex.I * (lorentzTheta q p : ℂ))
  let em1 := Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))
  let e3 := Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ))
  let em3 := Complex.exp ((-3 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))
  let e5 := Complex.exp (5 * Complex.I * (lorentzTheta q p : ℂ))
  let em5 := Complex.exp ((-5 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))
  have he1m1 : e1 * em1 = 1 := by
    dsimp [e1, em1]; rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
  have he1p3 : e1 ^ 3 = e3 := by
    dsimp [e1, e3]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hem1p3 : em1 ^ 3 = em3 := by
    dsimp [em1, em3]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have he1p5 : e1 ^ 5 = e5 := by
    dsimp [e1, e5]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hem1p5 : em1 ^ 5 = em5 := by
    dsimp [em1, em5]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hns : A₀ * star A₀ = (Complex.normSq A₀ : ℂ) := by
    change A₀ * starRingEnd ℂ A₀ = _; exact Complex.mul_conj A₀
  have hphi1 : ((sexticPhi1 q A₀ p : ℝ) : ℂ) = A₀ * e1 + star A₀ * em1 := by
    have h1 : ((sexticPhi1 q A₀ p : ℝ) : ℂ) = sexticPhi1C q A₀ p + star (sexticPhi1C q A₀ p) :=
      Complex.ext (by simp [sexticPhi1]) (by simp [sexticPhi1])
    rw [h1]
    simp only [sexticPhi1C, star_mul, e1, em1]
    rw [show star (Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) =
        Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ)) by
      simpa using cexp_lor_star 1 q p]
    ring
  have hstarC : star (kleinGordonOp (sexticPhi5C a₆ q A₀ S) p) =
      (a₆ : ℂ) * star A₀ ^ 5 * em5 +
        5 * (a₆ : ℂ) * star A₀ ^ 3 * (Complex.normSq A₀ : ℂ) * em3 +
        10 * (a₆ : ℂ) * star A₀ * (Complex.normSq A₀ : ℂ) ^ 2 * em1 := by
    rw [hC]
    have hs5 : star (Complex.exp (5 * Complex.I * (lorentzTheta q p : ℂ))) = em5 := by
      simpa [em5] using cexp_lor_star 5 q p
    have hs3 : star (Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ))) = em3 := by
      simpa [em3] using cexp_lor_star 3 q p
    have hs1 : star (Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) = em1 := by
      simpa [em1] using cexp_lor_star 1 q p
    have hns_s : star (Complex.normSq A₀ : ℂ) = (Complex.normSq A₀ : ℂ) := by simp
    have ha₆s : star (a₆ : ℂ) = (a₆ : ℂ) := by simp
    simp only [star_add, star_mul, star_pow, star_ofNat, hns_s, ha₆s]
    rw [hs5, hs3, hs1]
    ring
  have hfin : ((kleinGordonOp (sexticPhi5 a₆ q A₀ S) p : ℝ) : ℂ) =
      ((a₆ * (sexticPhi1 q A₀ p) ^ 5 : ℝ) : ℂ) := by
    push_cast
    rw [hfull, hstarC, hC, hphi1, ← hns,
      show Complex.exp (5 * Complex.I * (lorentzTheta q p : ℂ)) = e1 ^ 5 from he1p5.symm,
      ← hem1p5,
      show Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ)) = e1 ^ 3 from he1p3.symm,
      ← hem1p3,
      show Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) = e1 from rfl]
    calc
      (a₆ : ℂ) * A₀ ^ 5 * e1 ^ 5 + 5 * (a₆ : ℂ) * A₀ ^ 3 * (A₀ * star A₀) * e1 ^ 3 +
          10 * (a₆ : ℂ) * A₀ * (A₀ * star A₀) ^ 2 * e1 +
        ((a₆ : ℂ) * star A₀ ^ 5 * em1 ^ 5 + 5 * (a₆ : ℂ) * star A₀ ^ 3 * (A₀ * star A₀) * em1 ^ 3 +
          10 * (a₆ : ℂ) * star A₀ * (A₀ * star A₀) ^ 2 * em1)
        = (a₆ : ℂ) * (A₀ ^ 5 * e1 ^ 5 + 5 * A₀ ^ 4 * star A₀ * (e1 ^ 3 * (e1 * em1)) +
            10 * A₀ ^ 3 * star A₀ ^ 2 * (e1 * (e1 * em1) ^ 2) +
            10 * A₀ ^ 2 * star A₀ ^ 3 * (em1 * (e1 * em1) ^ 2) +
            5 * A₀ * star A₀ ^ 4 * (em1 ^ 3 * (e1 * em1)) + star A₀ ^ 5 * em1 ^ 5) := by
          rw [he1m1]; ring
      _ = (a₆ : ℂ) * (A₀ * e1 + star A₀ * em1) ^ 5 := by ring
  exact Complex.ofReal_injective hfin

/-- Rescaled sextic complex field `\Psi(p) = \varepsilon \gamma^{-1} A(\theta, \bar{\theta})
e^{i\theta}` where `\gamma = (3 / (10 a_6))^{1/4}` (Eq. 532). -/
def sexticDressedPsi (ε a₆ q : ℝ) (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((ε * (10 * a₆ / 3) ^ ((1 / 4 : ℝ)) : ℝ) : ℂ) *
    A (lorentzTheta q p, lorentzThetaBar q p) *
    Complex.exp (Complex.I * (lorentzTheta q p : ℂ))

/-- Exact equivalence theorem (Eqs. 527, 532, 536): when `a_6 > 0` and `\varepsilon \ne 0`,
`rgSecularOp A = 10 \varepsilon^4 a_6 A |A|^4` iff
`(\partial^2 + 1)\Psi = 3 \Psi |\Psi|^4`. -/
theorem sexticDressedPsi_iff_rgSecularOp {ε a₆ q : ℝ} (hε : ε ≠ 0) (ha₆ : 0 < a₆)
    {A : ℝ × ℝ → ℂ} (hA : ContDiff ℝ 2 A) :
    (∀ p, kleinGordonOp (sexticDressedPsi ε a₆ q A) p =
      3 * sexticDressedPsi ε a₆ q A p * (Complex.normSq (sexticDressedPsi ε a₆ q A p) : ℂ) ^ 2) ↔
      (∀ r, rgSecularOp A r =
        ((10 * ε ^ 4 * a₆ : ℝ) : ℂ) * A r * (Complex.normSq (A r) : ℂ) ^ 2) := by
  set c := (10 * a₆ / 3) ^ ((1 / 4 : ℝ))
  have hcpos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hc4 : c ^ 4 = 10 * a₆ / 3 := by
    dsimp [c]
    rw [← Real.rpow_natCast ((10 * a₆ / 3) ^ (1 / 4 : ℝ)) 4,
      ← Real.rpow_mul (by positivity)]
    norm_num
  have hfac : ((ε * c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hε hcpos.ne')
  have heq : sexticDressedPsi ε a₆ q A = fun p ↦ ((ε * c : ℝ) : ℂ) *
      (A (lorentzTheta q p, lorentzThetaBar q p) *
        Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) := by
    ext p; simp only [sexticDressedPsi, c]; ring
  have hnorm (p : ℝ × ℝ) :
      (Complex.normSq (sexticDressedPsi ε a₆ q A p) : ℂ) =
        ((ε ^ 2 * c ^ 2 : ℝ) : ℂ) *
          (Complex.normSq (A (lorentzTheta q p, lorentzThetaBar q p)) : ℂ) := by
    simp only [sexticDressedPsi, c, Complex.normSq_mul, Complex.normSq_ofReal]
    have hre : (Complex.I * (lorentzTheta q p : ℂ)).re = 0 := by simp
    have hnorm : ‖Complex.exp (Complex.I * (lorentzTheta q p : ℂ))‖ = 1 := by
      rw [Complex.norm_exp, hre, Real.exp_zero]
    have hce : Complex.normSq (Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    rw [hce, mul_one]; push_cast; ring
  have hleft (p : ℝ × ℝ) :
      kleinGordonOp (sexticDressedPsi ε a₆ q A) p =
        ((ε * c : ℝ) : ℂ) * rgSecularOp A (lorentzTheta q p, lorentzThetaBar q p) *
          Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by
    rw [heq, kleinGordonOp_const_mul, kleinGordonOp_mul_cexp_lorentz q hA p]; ring
  have hright (p : ℝ × ℝ) :
      3 * sexticDressedPsi ε a₆ q A p *
          (Complex.normSq (sexticDressedPsi ε a₆ q A p) : ℂ) ^ 2 =
        ((ε * c : ℝ) : ℂ) *
          (((10 * ε ^ 4 * a₆ : ℝ) : ℂ) * A (lorentzTheta q p, lorentzThetaBar q p) *
            (Complex.normSq (A (lorentzTheta q p, lorentzThetaBar q p)) : ℂ) ^ 2) *
          Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by
    rw [hnorm]
    simp only [sexticDressedPsi, c]
    have hc4c : (3 : ℂ) * ((((10 * a₆ / 3) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ^ 4) = 10 * (a₆ : ℂ) := by
      have := congrArg (fun x : ℝ ↦ (x : ℂ)) hc4
      dsimp [c] at this
      push_cast at this
      linear_combination 3 * this
    push_cast
    calc
      3 * ((ε : ℂ) * (((10 * a₆ / 3) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
          A (lorentzTheta q p, lorentzThetaBar q p) *
          Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) *
          (((ε : ℂ) ^ 2 * (((10 * a₆ / 3) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ^ 2) *
            (Complex.normSq (A (lorentzTheta q p, lorentzThetaBar q p)) : ℂ)) ^ 2
        = ((ε : ℂ) * (((10 * a₆ / 3) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) *
            (((3 : ℂ) * (((10 * a₆ / 3) ^ (1 / 4 : ℝ) : ℝ) : ℂ) ^ 4) * (ε : ℂ) ^ 4 *
              A (lorentzTheta q p, lorentzThetaBar q p) *
              (Complex.normSq (A (lorentzTheta q p, lorentzThetaBar q p)) : ℂ) ^ 2) *
            Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by ring
      _ = (ε : ℂ) * (((10 * a₆ / 3) ^ (1 / 4 : ℝ) : ℝ) : ℂ) *
            (10 * (ε : ℂ) ^ 4 * (a₆ : ℂ) *
              A (lorentzTheta q p, lorentzThetaBar q p) *
              (Complex.normSq (A (lorentzTheta q p, lorentzThetaBar q p)) : ℂ) ^ 2) *
            Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by
          rw [hc4c]; ring
  have hsurj : Function.Surjective (fun p : ℝ × ℝ ↦ (lorentzTheta q p, lorentzThetaBar q p)) := by
    intro r
    refine ⟨(-q * r.1 + Real.sqrt (1 + q ^ 2) * r.2, -Real.sqrt (1 + q ^ 2) * r.1 + q * r.2), ?_⟩
    have hsq : Real.sqrt (1 + q ^ 2) ^ 2 = 1 + q ^ 2 := Real.sq_sqrt (by positivity)
    ext <;> simp [lorentzTheta_apply, lorentzThetaBar_apply, add_comm] <;> ring_nf <;>
      rw [hsq] <;> ring
  constructor
  · intro hPsi r
    obtain ⟨p, hp⟩ := hsurj r
    dsimp only at hp
    have hp0 := hPsi p
    rw [hleft p, hright p, hp] at hp0
    exact mul_left_cancel₀ hfac (mul_right_cancel₀ (Complex.exp_ne_zero _) hp0)
  · intro hA_eq p
    rw [hleft p, hright p, hA_eq (lorentzTheta q p, lorentzThetaBar q p)]

/-- Exact stationary sextic `Q`-ball solution (Eq. 540):
`\Psi(x, t) = (\lambda / \cosh(2\lambda x))^{1/2} \exp(i\sqrt{1-\lambda^2} t)` solves
`(\partial^2 + 1)\Psi = 3\Psi |\Psi|^4`. -/
theorem sexticQBall_solves_eq {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (p : ℝ × ℝ) :
    kleinGordonOp (powerQBall 2 lam) p =
      3 * powerQBall 2 lam p * (Complex.normSq (powerQBall 2 lam p) : ℂ) ^ 2 := by
  convert powerQBall_solves_eq (n := 2) (by norm_num) h0 h1 p using 2
  norm_num

end SexticClass

/-! ### 3. Quintic-Induced 7th-Order Universality Class ($a_3 = a_4 = a_6 = 0, a_5 = 1$,
Eqs. 559–600) -/

section QuinticClass

/-- Holomorphic half of the fourth-order bare field `\phi_4` in the quintic-induced hierarchy
(`a_5 = 1`, Eq. 575). -/
def quinticPhi4C (q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) : ℂ :=
  sexticPhi4C 1 q A₀ p

/-- Real fourth-order bare field `\phi_4` in the quintic-induced hierarchy (`a_5 = 1`, Eq. 575). -/
def quinticPhi4 (q : ℝ) (A₀ : ℂ) (p : ℝ × ℝ) : ℝ :=
  sexticPhi4 1 q A₀ p

/-- Holomorphic half of the seventh-order bare field `\phi_7` in the quintic-induced hierarchy
(repaired Eq. 576, with coefficient `23 / 90` on `A_0^5 |A_0|^2 \exp(5 i\theta)`). -/
def quinticPhi7C (q : ℝ) (A₀ : ℂ) (S : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (1 / 180 : ℂ) * A₀ ^ 7 * Complex.exp (7 * Complex.I * (lorentzTheta q p : ℂ)) +
    (23 / 90 : ℂ) * A₀ ^ 5 * (Complex.normSq A₀ : ℂ) *
      Complex.exp (5 * Complex.I * (lorentzTheta q p : ℂ)) -
    (9 / 10 : ℂ) * A₀ ^ 3 * (Complex.normSq A₀ : ℂ) ^ 2 *
      Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ)) +
    (252 / 5 : ℂ) * A₀ * (Complex.normSq A₀ : ℂ) ^ 3 *
      S (lorentzTheta q p, lorentzThetaBar q p) *
      Complex.exp (Complex.I * (lorentzTheta q p : ℂ))

/-- Real seventh-order bare field `\phi_7` in the quintic-induced hierarchy (repaired Eq. 576). -/
def quinticPhi7 (q : ℝ) (A₀ : ℂ) (S : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  (quinticPhi7C q A₀ S p + star (quinticPhi7C q A₀ S p)).re

/-- Seventh-order PDE identity `(\partial^2 + 1) \phi_7 = 4 \phi_1^3 \phi_4` (Eq. 568)
with the corrected `23 / 90` coefficient. -/
theorem kleinGordonOp_quinticPhi7 (q : ℝ) (A₀ : ℂ) {S : ℝ × ℝ → ℂ}
    (hSc : ContDiff ℝ 2 S) (hS : ∀ r, rgSecularOp S r = 1) (p : ℝ × ℝ) :
    kleinGordonOp (quinticPhi7 q A₀ S) p =
      4 * (sexticPhi1 q A₀ p) ^ 3 * quinticPhi4 q A₀ p := by
  let t7 (r : ℝ × ℝ) : ℂ :=
    (1 / 180 : ℂ) * A₀ ^ 7 * Complex.exp ((7 : ℤ) * Complex.I * (lorentzTheta q r : ℂ))
  let t5 (r : ℝ × ℝ) : ℂ :=
    (23 / 90 : ℂ) * A₀ ^ 5 * (Complex.normSq A₀ : ℂ) *
      Complex.exp ((5 : ℤ) * Complex.I * (lorentzTheta q r : ℂ))
  let t3 (r : ℝ × ℝ) : ℂ :=
    -(9 / 10 : ℂ) * A₀ ^ 3 * (Complex.normSq A₀ : ℂ) ^ 2 *
      Complex.exp ((3 : ℤ) * Complex.I * (lorentzTheta q r : ℂ))
  let t1 (r : ℝ × ℝ) : ℂ :=
    (252 / 5 : ℂ) * A₀ * (Complex.normSq A₀ : ℂ) ^ 3 *
      (S (lorentzTheta q r, lorentzThetaBar q r) *
        Complex.exp (Complex.I * (lorentzTheta q r : ℂ)))
  have ht7 : ContDiff ℝ 2 t7 := contDiff_const.mul (contDiff_cexp_lor 7 q)
  have ht5 : ContDiff ℝ 2 t5 := contDiff_const.mul (contDiff_cexp_lor 5 q)
  have ht3 : ContDiff ℝ 2 t3 := contDiff_const.mul (contDiff_cexp_lor 3 q)
  have ht1 : ContDiff ℝ 2 t1 := by
    have hc : ContDiff ℝ 2 (fun r ↦ (lorentzTheta q r, lorentzThetaBar q r)) :=
      ((contDiff_lorentzTheta q).prodMk (contDiff_lorentzThetaBar q)).of_le (by simp)
    exact contDiff_const.mul ((hSc.comp hc).mul (contDiff_cexp_lor_one q))
  have hsplit : quinticPhi7C q A₀ S = fun r ↦ t7 r + t5 r + t3 r + t1 r := by
    ext r; simp only [quinticPhi7C, t7, t5, t3, t1]; push_cast; ring
  have hC : kleinGordonOp (quinticPhi7C q A₀ S) p =
      -(4 / 15 : ℂ) * A₀ ^ 7 * Complex.exp (7 * Complex.I * (lorentzTheta q p : ℂ)) -
        (92 / 15 : ℂ) * A₀ ^ 5 * (Complex.normSq A₀ : ℂ) *
          Complex.exp (5 * Complex.I * (lorentzTheta q p : ℂ)) +
        (36 / 5 : ℂ) * A₀ ^ 3 * (Complex.normSq A₀ : ℂ) ^ 2 *
          Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ)) +
        (252 / 5 : ℂ) * A₀ * (Complex.normSq A₀ : ℂ) ^ 3 *
          Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by
    rw [hsplit, kleinGordonOp_add ((ht7.add ht5).add ht3) ht1 p,
      kleinGordonOp_add (ht7.add ht5) ht3 p, kleinGordonOp_add ht7 ht5 p]
    have hk7 : kleinGordonOp t7 p =
        -(4 / 15 : ℂ) * A₀ ^ 7 * Complex.exp (7 * Complex.I * (lorentzTheta q p : ℂ)) := by
      simp only [t7, kleinGordonOp_const_mul, kleinGordonOp_cexp_harmonic]; push_cast; ring
    have hk5 : kleinGordonOp t5 p =
        -(92 / 15 : ℂ) * A₀ ^ 5 * (Complex.normSq A₀ : ℂ) *
          Complex.exp (5 * Complex.I * (lorentzTheta q p : ℂ)) := by
      simp only [t5, kleinGordonOp_const_mul, kleinGordonOp_cexp_harmonic]; push_cast; ring
    have hk3 : kleinGordonOp t3 p =
        (36 / 5 : ℂ) * A₀ ^ 3 * (Complex.normSq A₀ : ℂ) ^ 2 *
          Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ)) := by
      simp only [t3, kleinGordonOp_const_mul, kleinGordonOp_cexp_harmonic]; push_cast; ring
    have hk1 : kleinGordonOp t1 p =
        (252 / 5 : ℂ) * A₀ * (Complex.normSq A₀ : ℂ) ^ 3 *
          Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by
      simp only [t1, kleinGordonOp_const_mul]
      rw [kleinGordonOp_mul_cexp_lorentz q hSc p, hS _, one_mul]
    rw [hk7, hk5, hk3, hk1]; ring
  have hre := kleinGordonOp_re_add_conj (u := quinticPhi7C q A₀ S)
    (by rw [hsplit]; exact ((ht7.add ht5).add ht3).add ht1) p
  have hreal : (kleinGordonOp (quinticPhi7C q A₀ S) p +
      star (kleinGordonOp (quinticPhi7C q A₀ S) p)).im = 0 := by
    change (kleinGordonOp (quinticPhi7C q A₀ S) p).im +
      (starRingEnd ℂ (kleinGordonOp (quinticPhi7C q A₀ S) p)).im = 0
    simp; ring
  have hfull : ((kleinGordonOp (quinticPhi7 q A₀ S) p : ℝ) : ℂ) =
      kleinGordonOp (quinticPhi7C q A₀ S) p + star (kleinGordonOp (quinticPhi7C q A₀ S) p) := by
    apply Complex.ext
    · exact hre
    · exact hreal.symm
  let e1 := Complex.exp (Complex.I * (lorentzTheta q p : ℂ))
  let em1 := Complex.exp ((-1 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))
  let e2 := Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ))
  let em2 := Complex.exp ((-2 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))
  let e3 := Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ))
  let em3 := Complex.exp ((-3 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))
  let e4 := Complex.exp (4 * Complex.I * (lorentzTheta q p : ℂ))
  let em4 := Complex.exp ((-4 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))
  let e5 := Complex.exp (5 * Complex.I * (lorentzTheta q p : ℂ))
  let em5 := Complex.exp ((-5 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))
  let e7 := Complex.exp (7 * Complex.I * (lorentzTheta q p : ℂ))
  let em7 := Complex.exp ((-7 : ℤ) * Complex.I * (lorentzTheta q p : ℂ))
  have he1m1 : e1 * em1 = 1 := by
    dsimp [e1, em1]; rw [← Complex.exp_add]; convert Complex.exp_zero using 2; push_cast; ring
  have he_p2 : e1 ^ 2 = e2 := by
    dsimp [e1, e2]; rw [sq, ← Complex.exp_add]; congr 1; ring
  have hem_p2 : em1 ^ 2 = em2 := by
    dsimp [em1, em2]; rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
  have he_p3 : e1 ^ 3 = e3 := by
    dsimp [e1, e3]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hem_p3 : em1 ^ 3 = em3 := by
    dsimp [em1, em3]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have he_p4 : e1 ^ 4 = e4 := by
    dsimp [e1, e4]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hem_p4 : em1 ^ 4 = em4 := by
    dsimp [em1, em4]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have he_p5 : e1 ^ 5 = e5 := by
    dsimp [e1, e5]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hem_p5 : em1 ^ 5 = em5 := by
    dsimp [em1, em5]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have he_p7 : e1 ^ 7 = e7 := by
    dsimp [e1, e7]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hem_p7 : em1 ^ 7 = em7 := by
    dsimp [em1, em7]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hns : A₀ * star A₀ = (Complex.normSq A₀ : ℂ) := mul_star_eq_normSq A₀
  have hphi1 : ((sexticPhi1 q A₀ p : ℝ) : ℂ) = A₀ * e1 + star A₀ * em1 :=
    sexticPhi1_ofReal q A₀ p
  have hphi4 : ((quinticPhi4 q A₀ p : ℝ) : ℂ) =
      -((1 / 15 : ℂ)) * (A₀ ^ 4 * e4 + star A₀ ^ 4 * em4) -
        (4 / 3 : ℂ) * (Complex.normSq A₀ : ℂ) * (A₀ ^ 2 * e2 + star A₀ ^ 2 * em2) +
        6 * (Complex.normSq A₀ : ℂ) ^ 2 := by
    have h1 : ((quinticPhi4 q A₀ p : ℝ) : ℂ) =
        sexticPhi4C 1 q A₀ p + star (sexticPhi4C 1 q A₀ p) :=
      Complex.ext (by simp [quinticPhi4, sexticPhi4]) (by simp [quinticPhi4, sexticPhi4])
    rw [h1]
    simp only [sexticPhi4C, star_add, star_sub, star_mul, star_div₀, star_pow, star_ofNat,
      star_one, Complex.ofReal_one]
    have hns_s : star (Complex.normSq A₀ : ℂ) = (Complex.normSq A₀ : ℂ) := by simp
    have hs4 : star (Complex.exp (4 * Complex.I * (lorentzTheta q p : ℂ))) = em4 := by
      simpa [em4] using cexp_lor_star 4 q p
    have hs2 : star (Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ))) = em2 := by
      simpa [em2] using cexp_lor_star 2 q p
    rw [hns_s, hs4, hs2]
    simp only [star_neg, star_div₀, star_ofNat, star_one]
    ring
  have hstarC : star (kleinGordonOp (quinticPhi7C q A₀ S) p) =
      -(4 / 15 : ℂ) * star A₀ ^ 7 * em7 -
        (92 / 15 : ℂ) * star A₀ ^ 5 * (Complex.normSq A₀ : ℂ) * em5 +
        (36 / 5 : ℂ) * star A₀ ^ 3 * (Complex.normSq A₀ : ℂ) ^ 2 * em3 +
        (252 / 5 : ℂ) * star A₀ * (Complex.normSq A₀ : ℂ) ^ 3 * em1 := by
    rw [hC]
    have hs7 : star (Complex.exp (7 * Complex.I * (lorentzTheta q p : ℂ))) = em7 := by
      simpa [em7] using cexp_lor_star 7 q p
    have hs5 : star (Complex.exp (5 * Complex.I * (lorentzTheta q p : ℂ))) = em5 := by
      simpa [em5] using cexp_lor_star 5 q p
    have hs3 : star (Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ))) = em3 := by
      simpa [em3] using cexp_lor_star 3 q p
    have hs1 : star (Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) = em1 := by
      simpa [em1] using cexp_lor_star 1 q p
    have hns_s : star (Complex.normSq A₀ : ℂ) = (Complex.normSq A₀ : ℂ) := by simp
    simp only [star_add, star_sub, star_neg, star_mul, star_div₀, star_pow, star_ofNat, hns_s]
    rw [hs7, hs5, hs3, hs1]
    ring
  have hfin : ((kleinGordonOp (quinticPhi7 q A₀ S) p : ℝ) : ℂ) =
      ((4 * (sexticPhi1 q A₀ p) ^ 3 * quinticPhi4 q A₀ p : ℝ) : ℂ) := by
    push_cast
    rw [hfull, hstarC, hC, hphi1, hphi4, ← hns]
    have h7' : Complex.exp (7 * Complex.I * (lorentzTheta q p : ℂ)) = e1 ^ 7 := he_p7.symm
    have hm7' : em7 = em1 ^ 7 := hem_p7.symm
    have h5' : Complex.exp (5 * Complex.I * (lorentzTheta q p : ℂ)) = e1 ^ 5 := he_p5.symm
    have hm5' : em5 = em1 ^ 5 := hem_p5.symm
    have h3' : Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ)) = e1 ^ 3 := he_p3.symm
    have hm3' : em3 = em1 ^ 3 := hem_p3.symm
    have h4' : e4 = e1 ^ 4 := he_p4.symm
    have hm4' : em4 = em1 ^ 4 := hem_p4.symm
    have h2' : e2 = e1 ^ 2 := he_p2.symm
    have hm2' : em2 = em1 ^ 2 := hem_p2.symm
    rw [h7', hm7', h5', hm5', h3', hm3', h4', hm4', h2', hm2',
      show Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) = e1 from rfl]
    have hkill : (A₀ * e1 + star A₀ * em1) ^ 3 =
        A₀ ^ 3 * e1 ^ 3 + 3 * A₀ ^ 2 * star A₀ * (e1 ^ 2 * em1) +
          3 * A₀ * star A₀ ^ 2 * (e1 * em1 ^ 2) + star A₀ ^ 3 * em1 ^ 3 := by ring
    have he2m : e1 ^ 2 * em1 = e1 := by
      calc e1 ^ 2 * em1 = e1 * (e1 * em1) := by ring
      _ = e1 := by rw [he1m1, mul_one]
    have he1m2 : e1 * em1 ^ 2 = em1 := by
      calc e1 * em1 ^ 2 = (e1 * em1) * em1 := by ring
      _ = em1 := by rw [he1m1, one_mul]
    rw [hkill, he2m, he1m2]
    have he4_3 : e1 ^ 3 * em1 ^ 4 = em1 := by
      calc e1 ^ 3 * em1 ^ 4 = (e1 * em1) ^ 3 * em1 := by ring
      _ = em1 := by rw [he1m1, one_pow, one_mul]
    have he4_m3 : e1 ^ 4 * em1 ^ 3 = e1 := by
      calc e1 ^ 4 * em1 ^ 3 = e1 * (e1 * em1) ^ 3 := by ring
      _ = e1 := by rw [he1m1, one_pow, mul_one]
    have he3_m2 : e1 ^ 3 * em1 ^ 2 = e1 := by
      calc e1 ^ 3 * em1 ^ 2 = e1 * (e1 * em1) ^ 2 := by ring
      _ = e1 := by rw [he1m1, one_pow, mul_one]
    have he2_m3 : e1 ^ 2 * em1 ^ 3 = em1 := by
      calc e1 ^ 2 * em1 ^ 3 = (e1 * em1) ^ 2 * em1 := by ring
      _ = em1 := by rw [he1m1, one_pow, one_mul]
    have he1_m4 : e1 * em1 ^ 4 = em1 ^ 3 := by
      calc e1 * em1 ^ 4 = (e1 * em1) * em1 ^ 3 := by ring
      _ = em1 ^ 3 := by rw [he1m1, one_mul]
    have he4_m1 : e1 ^ 4 * em1 = e1 ^ 3 := by
      calc e1 ^ 4 * em1 = e1 ^ 3 * (e1 * em1) := by ring
      _ = e1 ^ 3 := by rw [he1m1, mul_one]
    clear_value e1 em1
    linear_combination
      (4 / 5 : ℂ) * A₀ ^ 5 * star A₀ ^ 2 * he4_m1 +
      (4 / 15 : ℂ) * A₀ ^ 4 * star A₀ ^ 3 * he4_m3 +
      (16 / 3 : ℂ) * A₀ ^ 4 * star A₀ ^ 3 * he3_m2 +
      (16 : ℂ) * A₀ ^ 4 * star A₀ ^ 3 * he2m +
      (4 / 15 : ℂ) * A₀ ^ 3 * star A₀ ^ 4 * he4_3 +
      (16 / 3 : ℂ) * A₀ ^ 3 * star A₀ ^ 4 * he2_m3 +
      (16 : ℂ) * A₀ ^ 3 * star A₀ ^ 4 * he1m2 +
      (4 / 5 : ℂ) * A₀ ^ 2 * star A₀ ^ 5 * he1_m4
  exact Complex.ofReal_injective hfin

private lemma contDiff_secularQuadSeed : ContDiff ℝ 2 secularQuadSeed := by
  have h2 : ContDiff ℝ ⊤ (fun r : ℝ × ℝ ↦ (-(1 / 2 : ℂ)) * ((r.2 : ℝ) : ℂ) ^ 2) :=
    contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow 2)
  exact h2.of_le le_top

/-- General counterexample to Eq. (576): for `q = 0, A₀ = 1` and any smooth secular profile `S`
satisfying Eq. (579) (`rgSecularOp S = 1`), replacing `23 / 90` by the paper's `29 / 90` in
`\phi_7` shifts `(\partial^2 + 1)\phi_7(0, 0)` by `-16 / 5`, so
`(\partial^2 + 1)\phi_{7,\text{paper}}(0, 0) \ne 4 \phi_1(0, 0)^3 \phi_4(0, 0)`. -/
theorem erratum_quinticPhi7_coeff_counterexample_of_secular
    {S : ℝ × ℝ → ℂ} (hSc : ContDiff ℝ 2 S) (hS : ∀ r, rgSecularOp S r = 1) :
    let phi7_paper (r : ℝ × ℝ) : ℝ :=
      (((1 / 180 : ℂ) * Complex.exp (7 * Complex.I * (lorentzTheta 0 r : ℂ)) +
          (29 / 90 : ℂ) * Complex.exp (5 * Complex.I * (lorentzTheta 0 r : ℂ)) -
          (9 / 10 : ℂ) * Complex.exp (3 * Complex.I * (lorentzTheta 0 r : ℂ)) +
          (252 / 5 : ℂ) * S (lorentzTheta 0 r, lorentzThetaBar 0 r) *
            Complex.exp (Complex.I * (lorentzTheta 0 r : ℂ))) +
        star ((1 / 180 : ℂ) * Complex.exp (7 * Complex.I * (lorentzTheta 0 r : ℂ)) +
          (29 / 90 : ℂ) * Complex.exp (5 * Complex.I * (lorentzTheta 0 r : ℂ)) -
          (9 / 10 : ℂ) * Complex.exp (3 * Complex.I * (lorentzTheta 0 r : ℂ)) +
          (252 / 5 : ℂ) * S (lorentzTheta 0 r, lorentzThetaBar 0 r) *
            Complex.exp (Complex.I * (lorentzTheta 0 r : ℂ)))).re
    kleinGordonOp phi7_paper (0, 0) ≠
      4 * (sexticPhi1 0 1 (0, 0)) ^ 3 * quinticPhi4 0 1 (0, 0) := by
  intro phi7_paper
  let diffC (r : ℝ × ℝ) : ℂ :=
    (1 / 15 : ℂ) * Complex.exp ((5 : ℤ) * Complex.I * (lorentzTheta 0 r : ℂ))
  let diff (r : ℝ × ℝ) : ℝ := (diffC r + star (diffC r)).re
  have hdiffC : ContDiff ℝ 2 diffC := contDiff_const.mul (contDiff_cexp_lor 5 0)
  have hdiff : ContDiff ℝ 2 diff :=
    Complex.reCLM.contDiff.comp (hdiffC.add (contDiff_conj hdiffC))
  have h7C : ContDiff ℝ 2 (quinticPhi7C 0 1 S) := by
    let t7 (r : ℝ × ℝ) : ℂ :=
      (1 / 180 : ℂ) * 1 ^ 7 * Complex.exp ((7 : ℤ) * Complex.I * (lorentzTheta 0 r : ℂ))
    let t5 (r : ℝ × ℝ) : ℂ :=
      (23 / 90 : ℂ) * 1 ^ 5 * (Complex.normSq (1 : ℂ) : ℂ) *
        Complex.exp ((5 : ℤ) * Complex.I * (lorentzTheta 0 r : ℂ))
    let t3 (r : ℝ × ℝ) : ℂ :=
      -(9 / 10 : ℂ) * 1 ^ 3 * (Complex.normSq (1 : ℂ) : ℂ) ^ 2 *
        Complex.exp ((3 : ℤ) * Complex.I * (lorentzTheta 0 r : ℂ))
    let t1 (r : ℝ × ℝ) : ℂ :=
      (252 / 5 : ℂ) * 1 * (Complex.normSq (1 : ℂ) : ℂ) ^ 3 *
        (S (lorentzTheta 0 r, lorentzThetaBar 0 r) *
          Complex.exp (Complex.I * (lorentzTheta 0 r : ℂ)))
    have ht7 : ContDiff ℝ 2 t7 := contDiff_const.mul (contDiff_cexp_lor 7 0)
    have ht5 : ContDiff ℝ 2 t5 := contDiff_const.mul (contDiff_cexp_lor 5 0)
    have ht3 : ContDiff ℝ 2 t3 := contDiff_const.mul (contDiff_cexp_lor 3 0)
    have ht1 : ContDiff ℝ 2 t1 := by
      have hc : ContDiff ℝ 2 (fun r ↦ (lorentzTheta 0 r, lorentzThetaBar 0 r)) :=
        ((contDiff_lorentzTheta 0).prodMk (contDiff_lorentzThetaBar 0)).of_le le_top
      exact contDiff_const.mul ((hSc.comp hc).mul (contDiff_cexp_lor_one 0))
    have hsplit : quinticPhi7C 0 1 S = fun r ↦ t7 r + t5 r + t3 r + t1 r := by
      ext r; simp only [quinticPhi7C, t7, t5, t3, t1]; push_cast; ring
    rw [hsplit]
    exact ((ht7.add ht5).add ht3).add ht1
  have h7 : ContDiff ℝ 2 (quinticPhi7 0 1 S) :=
    Complex.reCLM.contDiff.comp (h7C.add (contDiff_conj h7C))
  have hsplit_paper : phi7_paper = fun r ↦ quinticPhi7 0 1 S r + diff r := by
    ext r
    have hC : ((1 / 180 : ℂ) * Complex.exp (7 * Complex.I * (lorentzTheta 0 r : ℂ)) +
          (29 / 90 : ℂ) * Complex.exp (5 * Complex.I * (lorentzTheta 0 r : ℂ)) -
          (9 / 10 : ℂ) * Complex.exp (3 * Complex.I * (lorentzTheta 0 r : ℂ)) +
          (252 / 5 : ℂ) * S (lorentzTheta 0 r, lorentzThetaBar 0 r) *
            Complex.exp (Complex.I * (lorentzTheta 0 r : ℂ))) =
        quinticPhi7C 0 1 S r + diffC r := by
      simp only [quinticPhi7C, diffC, Complex.normSq_one, Complex.ofReal_one]
      push_cast
      ring
    dsimp only [phi7_paper, quinticPhi7, diff]
    rw [hC]
    simp only [star_add, Complex.add_re]
    ring
  have hk_diff : kleinGordonOp diff (0, 0) = -(16 / 5 : ℝ) := by
    have hk_C : kleinGordonOp diffC (0, 0) = -(8 / 5 : ℂ) := by
      dsimp only [diffC]
      rw [kleinGordonOp_const_mul, kleinGordonOp_cexp_harmonic 5 0 (0, 0), lorentzTheta_apply]
      norm_num
    rw [show diff = fun r ↦ (diffC r + star (diffC r)).re from rfl,
      kleinGordonOp_re_add_conj (u := diffC) hdiffC (0, 0), hk_C]
    norm_num
  rw [hsplit_paper, kleinGordonOp_add h7 hdiff (0, 0),
    kleinGordonOp_quinticPhi7 0 1 hSc hS (0, 0), hk_diff]
  linarith

/-- Counterexample to Eq. (576): for `q = 0, A₀ = 1` and the canonical quadratic secular seed
`S(\theta, \bar{\theta}) = -\frac{1}{2}\bar{\theta}^2 = -\frac{1}{2} x^2` satisfying
`rgSecularOp S = 1` (Eqs. 379, 579), the paper's `29 / 90` coefficient produces
`(\partial^2 + 1)\phi_{7,\text{paper}}(0, 0) = 496 / 5 \ne 512 / 5 = 4 \phi_1(0, 0)^3 \phi_4(0, 0)`
(off by `-16 / 5`, whereas `23 / 90` satisfies the PDE identically). -/
theorem erratum_quinticPhi7_coeff_counterexample :
    let phi7_paper (r : ℝ × ℝ) : ℝ :=
      (((1 / 180 : ℂ) * Complex.exp (7 * Complex.I * (-r.2 : ℂ)) +
          (29 / 90 : ℂ) * Complex.exp (5 * Complex.I * (-r.2 : ℂ)) -
          (9 / 10 : ℂ) * Complex.exp (3 * Complex.I * (-r.2 : ℂ)) +
          (252 / 5 : ℂ) * (-(1 / 2 : ℂ) * (r.1 : ℂ) ^ 2) *
            Complex.exp (Complex.I * (-r.2 : ℂ))) +
        star ((1 / 180 : ℂ) * Complex.exp (7 * Complex.I * (-r.2 : ℂ)) +
          (29 / 90 : ℂ) * Complex.exp (5 * Complex.I * (-r.2 : ℂ)) -
          (9 / 10 : ℂ) * Complex.exp (3 * Complex.I * (-r.2 : ℂ)) +
          (252 / 5 : ℂ) * (-(1 / 2 : ℂ) * (r.1 : ℂ) ^ 2) *
            Complex.exp (Complex.I * (-r.2 : ℂ)))).re
    kleinGordonOp phi7_paper (0, 0) ≠
      4 * (sexticPhi1 0 1 (0, 0)) ^ 3 * quinticPhi4 0 1 (0, 0) := by
  intro phi7_paper
  have h := erratum_quinticPhi7_coeff_counterexample_of_secular
    contDiff_secularQuadSeed rgSecularOp_secularQuadSeed
  dsimp only at h
  have heq : phi7_paper = fun r : ℝ × ℝ ↦
      (((1 / 180 : ℂ) * Complex.exp (7 * Complex.I * (lorentzTheta 0 r : ℂ)) +
          (29 / 90 : ℂ) * Complex.exp (5 * Complex.I * (lorentzTheta 0 r : ℂ)) -
          (9 / 10 : ℂ) * Complex.exp (3 * Complex.I * (lorentzTheta 0 r : ℂ)) +
          (252 / 5 : ℂ) * secularQuadSeed (lorentzTheta 0 r, lorentzThetaBar 0 r) *
            Complex.exp (Complex.I * (lorentzTheta 0 r : ℂ))) +
        star ((1 / 180 : ℂ) * Complex.exp (7 * Complex.I * (lorentzTheta 0 r : ℂ)) +
          (29 / 90 : ℂ) * Complex.exp (5 * Complex.I * (lorentzTheta 0 r : ℂ)) -
          (9 / 10 : ℂ) * Complex.exp (3 * Complex.I * (lorentzTheta 0 r : ℂ)) +
          (252 / 5 : ℂ) * secularQuadSeed (lorentzTheta 0 r, lorentzThetaBar 0 r) *
            Complex.exp (Complex.I * (lorentzTheta 0 r : ℂ)))).re := by
    ext r
    have ht : lorentzTheta 0 r = -r.2 := by simp [lorentzTheta_apply]
    have htb : lorentzThetaBar 0 r = r.1 := by simp [lorentzThetaBar_apply]
    have hseed : secularQuadSeed (lorentzTheta 0 r, lorentzThetaBar 0 r) =
        -(1 / 2 : ℂ) * (r.1 : ℂ) ^ 2 := by
      change (-(1 / 2 : ℂ)) * ((lorentzThetaBar 0 r : ℝ) : ℂ) ^ 2 = _
      rw [htb]
    rw [hseed, ht]
    dsimp only [phi7_paper]
    simp only [Complex.ofReal_neg]
  rw [heq]
  exact h

/-- Rescaled 7th-order complex field `\Psi(p) = \varepsilon (252 / 20)^{1/6} A(\theta, \bar{\theta})
\exp(i\theta)` (Eq. 592). -/
def quinticDressedPsi (ε q : ℝ) (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((ε * (252 / 20 : ℝ) ^ ((1 / 6 : ℝ)) : ℝ) : ℂ) *
    A (lorentzTheta q p, lorentzThetaBar q p) *
    Complex.exp (Complex.I * (lorentzTheta q p : ℂ))

/-- Exact equivalence theorem (Eqs. 587–596): for `\varepsilon \ne 0`,
`rgSecularOp A = \frac{252}{5}\varepsilon^6 A |A|^6` iff
`(\partial^2 + 1)\Psi = 4\Psi |\Psi|^6`. -/
theorem quinticDressedPsi_iff_rgSecularOp {ε q : ℝ} (hε : ε ≠ 0) {A : ℝ × ℝ → ℂ}
    (hA : ContDiff ℝ 2 A) :
    (∀ p, kleinGordonOp (quinticDressedPsi ε q A) p =
      4 * quinticDressedPsi ε q A p * (Complex.normSq (quinticDressedPsi ε q A p) : ℂ) ^ 3) ↔
      (∀ r, rgSecularOp A r =
        ((252 / 5 * ε ^ 6 : ℝ) : ℂ) * A r * (Complex.normSq (A r) : ℂ) ^ 3) := by
  set c := (252 / 20 : ℝ) ^ ((1 / 6 : ℝ))
  have hcpos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc6 : c ^ 6 = 252 / 20 := by
    dsimp [c]
    rw [← Real.rpow_natCast ((252 / 20 : ℝ) ^ (1 / 6 : ℝ)) 6, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hfac : ((ε * c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hε hcpos.ne')
  have heq : quinticDressedPsi ε q A = fun p ↦ ((ε * c : ℝ) : ℂ) *
      (A (lorentzTheta q p, lorentzThetaBar q p) *
        Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) := by
    ext p; simp only [quinticDressedPsi, c]; ring
  have hnorm (p : ℝ × ℝ) :
      (Complex.normSq (quinticDressedPsi ε q A p) : ℂ) =
        ((ε ^ 2 * c ^ 2 : ℝ) : ℂ) *
          (Complex.normSq (A (lorentzTheta q p, lorentzThetaBar q p)) : ℂ) := by
    simp only [quinticDressedPsi, c, Complex.normSq_mul, Complex.normSq_ofReal]
    have hre : (Complex.I * (lorentzTheta q p : ℂ)).re = 0 := by simp
    have hnorm : ‖Complex.exp (Complex.I * (lorentzTheta q p : ℂ))‖ = 1 := by
      rw [Complex.norm_exp, hre, Real.exp_zero]
    have hce : Complex.normSq (Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    rw [hce, mul_one]; push_cast; ring
  have hleft (p : ℝ × ℝ) :
      kleinGordonOp (quinticDressedPsi ε q A) p =
        ((ε * c : ℝ) : ℂ) * rgSecularOp A (lorentzTheta q p, lorentzThetaBar q p) *
          Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by
    rw [heq, kleinGordonOp_const_mul, kleinGordonOp_mul_cexp_lorentz q hA p]; ring
  have hright (p : ℝ × ℝ) :
      4 * quinticDressedPsi ε q A p *
          (Complex.normSq (quinticDressedPsi ε q A p) : ℂ) ^ 3 =
        ((ε * c : ℝ) : ℂ) *
          (((252 / 5 * ε ^ 6 : ℝ) : ℂ) * A (lorentzTheta q p, lorentzThetaBar q p) *
            (Complex.normSq (A (lorentzTheta q p, lorentzThetaBar q p)) : ℂ) ^ 3) *
          Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by
    rw [hnorm]
    dsimp only [quinticDressedPsi]
    have hc6c : (4 : ℂ) * ((c : ℂ) ^ 6) = 252 / 5 := by
      have := congrArg (fun x : ℝ ↦ (x : ℂ)) hc6
      push_cast at this
      linear_combination 4 * this
    push_cast
    calc
      4 * ((ε : ℂ) * (c : ℂ) * A (lorentzTheta q p, lorentzThetaBar q p) *
          Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) *
          (((ε : ℂ) ^ 2 * (c : ℂ) ^ 2) *
            (Complex.normSq (A (lorentzTheta q p, lorentzThetaBar q p)) : ℂ)) ^ 3
        = ((ε : ℂ) * (c : ℂ)) * (((4 * (c : ℂ) ^ 6) * (ε : ℂ) ^ 6) *
            A (lorentzTheta q p, lorentzThetaBar q p) *
            (Complex.normSq (A (lorentzTheta q p, lorentzThetaBar q p)) : ℂ) ^ 3) *
            Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by ring
      _ = ((ε : ℂ) * (c : ℂ)) * ((252 / 5 : ℂ) * (ε : ℂ) ^ 6 *
            A (lorentzTheta q p, lorentzThetaBar q p) *
            (Complex.normSq (A (lorentzTheta q p, lorentzThetaBar q p)) : ℂ) ^ 3) *
            Complex.exp (Complex.I * (lorentzTheta q p : ℂ)) := by
          rw [hc6c]
  have hsurj : Function.Surjective (fun p : ℝ × ℝ ↦ (lorentzTheta q p, lorentzThetaBar q p)) := by
    intro r
    refine ⟨(-q * r.1 + Real.sqrt (1 + q ^ 2) * r.2, -Real.sqrt (1 + q ^ 2) * r.1 + q * r.2), ?_⟩
    have hsq : Real.sqrt (1 + q ^ 2) ^ 2 = 1 + q ^ 2 := Real.sq_sqrt (by positivity)
    ext <;> simp [lorentzTheta_apply, lorentzThetaBar_apply, add_comm] <;> ring_nf <;>
      rw [hsq] <;> ring
  constructor
  · intro hPsi r
    obtain ⟨p, hp⟩ := hsurj r
    dsimp only at hp
    have hp0 := hPsi p
    rw [hleft p, hright p, hp] at hp0
    exact mul_left_cancel₀ hfac (mul_right_cancel₀ (Complex.exp_ne_zero _) hp0)
  · intro hA_eq p
    rw [hleft p, hright p, hA_eq (lorentzTheta q p, lorentzThetaBar q p)]

theorem quinticQBall_solves_eq {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (p : ℝ × ℝ) :
    kleinGordonOp (powerQBall 3 lam) p =
      4 * powerQBall 3 lam p * (Complex.normSq (powerQBall 3 lam p) : ℂ) ^ 3 := by
  convert powerQBall_solves_eq (n := 3) (by norm_num) h0 h1 p using 2
  norm_num

end QuinticClass

/-! ### 4. Degenerate Generic Models ($10 a_3^2 + 9 a_4 = 0$, lines 492, 546) -/

section DegenerateGenericClass

/-- Under the degeneracy condition `10 a_3^2 + 9 a_4 = 0` (`RG_oscillon_long_v9.tex`, line 492),
the cubic generic RG coefficient `\alpha = \frac{10}{3} a_3^2 + 3 a_4` vanishes identically. -/
theorem genericAlpha_eq_zero_of_degenerate {a₃ a₄ : ℝ} (hdeg : 10 * a₃ ^ 2 + 9 * a₄ = 0) :
    genericAlpha a₃ a₄ = 0 := by
  rw [genericAlpha_def]
  linarith

/-- In a degenerate generic model (`10 a_3^2 + 9 a_4 = 0`, `RG_oscillon_long_v9.tex`, line 492),
the secular forcing coefficient `genericAlpha a₃ a₄` vanishes, so `genericPhi3` with zero
secular profile satisfies `(\partial^2 + 1)\phi_3 = 2 a_3 \phi_1 \phi_2 + a_4 \phi_1^3`
pointwise on `ℝ^2`. -/
theorem kleinGordonOp_genericPhi3_degenerate (a₃ a₄ q : ℝ) (hdeg : 10 * a₃ ^ 2 + 9 * a₄ = 0)
    (A₀ : ℂ) (p : ℝ × ℝ) :
    kleinGordonOp (genericPhi3 a₃ a₄ q A₀ (fun _ ↦ 0)) p =
      2 * a₃ * genericPhi1 q A₀ p * genericPhi2 a₃ q A₀ p + a₄ * (genericPhi1 q A₀ p) ^ 3 := by
  have hα : genericAlpha a₃ a₄ = 0 := genericAlpha_eq_zero_of_degenerate hdeg
  have heq : genericPhi3 a₃ a₄ q A₀ (fun _ ↦ 0) = genericPhi3 a₃ a₄ q A₀ secularQuadSeed := by
    ext r
    have hC : genericPhi3C a₃ a₄ q A₀ (fun _ ↦ 0) r =
        genericPhi3C a₃ a₄ q A₀ secularQuadSeed r := by
      change ((a₃ : ℂ) ^ 2 / 12 - (a₄ : ℂ) / 8) * A₀ ^ 3 *
            Complex.exp (3 * Complex.I * (lorentzTheta q r : ℂ)) +
          (genericAlpha a₃ a₄ : ℂ) * A₀ * (Complex.normSq A₀ : ℂ) * 0 *
            Complex.exp (Complex.I * (lorentzTheta q r : ℂ)) =
        ((a₃ : ℂ) ^ 2 / 12 - (a₄ : ℂ) / 8) * A₀ ^ 3 *
            Complex.exp (3 * Complex.I * (lorentzTheta q r : ℂ)) +
          (genericAlpha a₃ a₄ : ℂ) * A₀ * (Complex.normSq A₀ : ℂ) *
            secularQuadSeed (lorentzTheta q r, lorentzThetaBar q r) *
            Complex.exp (Complex.I * (lorentzTheta q r : ℂ))
      rw [hα]
      simp
    change (genericPhi3C a₃ a₄ q A₀ (fun _ ↦ 0) r +
        star (genericPhi3C a₃ a₄ q A₀ (fun _ ↦ 0) r)).re =
      (genericPhi3C a₃ a₄ q A₀ secularQuadSeed r +
        star (genericPhi3C a₃ a₄ q A₀ secularQuadSeed r)).re
    rw [hC]
  rw [heq]
  exact kleinGordonOp_genericPhi3 a₃ a₄ q A₀ contDiff_secularQuadSeed rgSecularOp_secularQuadSeed p

/-- Fifth-order sextic RG coefficient
`-\beta = 10 a_6 + \frac{56}{3} a_3 a_5 + 9 a_3^2 a_4 - \frac{1}{18} a_3^4 - \frac{3}{8} a_4^2`
governing degenerate generic models (`10 a_3^2 + 9 a_4 = 0`, `RG_oscillon_long_v9.tex`,
line 546). -/
def degenerateSexticCoeff (a₃ a₄ a₅ a₆ : ℝ) : ℝ :=
  10 * a₆ + 56 * a₃ * a₅ / 3 + 9 * a₃ ^ 2 * a₄ - a₃ ^ 4 / 18 - 3 * a₄ ^ 2 / 8

theorem degenerateSexticCoeff_def (a₃ a₄ a₅ a₆ : ℝ) :
    degenerateSexticCoeff a₃ a₄ a₅ a₆ =
      10 * a₆ + 56 * a₃ * a₅ / 3 + 9 * a₃ ^ 2 * a₄ - a₃ ^ 4 / 18 - 3 * a₄ ^ 2 / 8 := rfl

/-- Specialization of `degenerateSexticCoeff` on the degenerate locus `10 a_3^2 + 9 a_4 = 0`:
substituting `a_4 = -\frac{10}{9} a_3^2` yields
`-\beta = 10 a_6 + \frac{56}{3} a_3 a_5 - \frac{284}{27} a_3^4`. -/
theorem degenerateSexticCoeff_of_degenerate {a₃ a₄ a₅ a₆ : ℝ}
    (hdeg : 10 * a₃ ^ 2 + 9 * a₄ = 0) :
    degenerateSexticCoeff a₃ a₄ a₅ a₆ = 10 * a₆ + 56 * a₃ * a₅ / 3 - 284 * a₃ ^ 4 / 27 := by
  have ha4 : a₄ = -(10 / 9 : ℝ) * a₃ ^ 2 := by linarith
  rw [degenerateSexticCoeff_def, ha4]
  ring

/-- Rescaled sextic complex field `\Psi(p) = \varepsilon \gamma^{-1} A(\theta, \bar{\theta})
e^{i\theta}` with `\gamma = (3 / (-\beta))^{1/4}` (`-\beta = degenerateSexticCoeff a₃ a₄ a₅ a₆`)
for degenerate generic models (`RG_oscillon_long_v9.tex`, lines 532, 546). -/
def degenerateSexticDressedPsi (a₃ a₄ a₅ a₆ ε q : ℝ) (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ((ε * (degenerateSexticCoeff a₃ a₄ a₅ a₆ / 3) ^ ((1 / 4 : ℝ)) : ℝ) : ℂ) *
    A (lorentzTheta q p, lorentzThetaBar q p) *
    Complex.exp (Complex.I * (lorentzTheta q p : ℂ))

/-- Exact equivalence theorem for degenerate generic models (`10 a_3^2 + 9 a_4 = 0`,
`RG_oscillon_long_v9.tex`, line 546): whenever `\varepsilon \ne 0` and
`0 < degenerateSexticCoeff a₃ a₄ a₅ a₆`, `A` solves the fifth-order sextic RG PDE
`rgSecularOp A = (-\beta)\varepsilon^4 A |A|^4` iff `degenerateSexticDressedPsi` solves the
focusing sextic PDE `(\partial^2 + 1)\Psi = 3\Psi |\Psi|^4`. -/
theorem degenerateSexticDressedPsi_iff_rgSecularOp {ε a₃ a₄ a₅ a₆ q : ℝ} (hε : ε ≠ 0)
    (hc : 0 < degenerateSexticCoeff a₃ a₄ a₅ a₆) {A : ℝ × ℝ → ℂ} (hA : ContDiff ℝ 2 A) :
    (∀ p, kleinGordonOp (degenerateSexticDressedPsi a₃ a₄ a₅ a₆ ε q A) p =
      3 * degenerateSexticDressedPsi a₃ a₄ a₅ a₆ ε q A p *
        (Complex.normSq (degenerateSexticDressedPsi a₃ a₄ a₅ a₆ ε q A p) : ℂ) ^ 2) ↔
      (∀ r, rgSecularOp A r =
        ((degenerateSexticCoeff a₃ a₄ a₅ a₆ * ε ^ 4 : ℝ) : ℂ) * A r *
          (Complex.normSq (A r) : ℂ) ^ 2) := by
  let a₆' : ℝ := degenerateSexticCoeff a₃ a₄ a₅ a₆ / 10
  have ha₆' : 0 < a₆' := div_pos hc (by norm_num)
  have hpsi : degenerateSexticDressedPsi a₃ a₄ a₅ a₆ ε q A = sexticDressedPsi ε a₆' q A := by
    ext p
    have hmul : degenerateSexticCoeff a₃ a₄ a₅ a₆ = 10 * a₆' := by dsimp [a₆']; ring
    simp only [degenerateSexticDressedPsi, sexticDressedPsi, hmul]
  have hcoeff : degenerateSexticCoeff a₃ a₄ a₅ a₆ * ε ^ 4 = 10 * ε ^ 4 * a₆' := by
    dsimp [a₆']
    ring
  rw [hpsi, hcoeff]
  exact sexticDressedPsi_iff_rgSecularOp hε ha₆' hA

/-- Counterexample to line 546 (`RG_oscillon_long_v9.tex`): for the degenerate parameters
`a_3 = 1, a_4 = -10 / 9, a_5 = a_6 = 0` (`10 a_3^2 + 9 a_4 = 0`), the fifth-order RG
coefficient is `degenerateSexticCoeff 1 (-10 / 9) 0 0 = -284 / 27 < 0`. The smooth nonzero
amplitude `A_sol(\theta, \bar{\theta}) = (81 / 284)^{1/4} e^{i\theta}` satisfies the RG PDE
`rgSecularOp A_sol = (-\beta)\varepsilon^4 A_sol |A_sol|^4` (`\varepsilon = 1`), yet for
every nonzero constant `c \in \mathbb{C}`, `\Psi_c = c A_sol e^{i\theta}` fails the focusing
sextic PDE `(\partial^2 + 1)\Psi = 3\Psi |\Psi|^4` at `(0, 0)`. -/
theorem erratum_line546_degenerate_sign_counterexample :
    let A_sol (r : ℝ × ℝ) : ℂ :=
      (((81 / 284 : ℝ) ^ ((1 / 4 : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * (r.1 : ℂ))
    10 * (1 : ℝ) ^ 2 + 9 * (-10 / 9 : ℝ) = 0 ∧
    degenerateSexticCoeff 1 (-10 / 9) 0 0 = -284 / 27 ∧
    degenerateSexticCoeff 1 (-10 / 9) 0 0 < 0 ∧
    ContDiff ℝ 2 A_sol ∧
    A_sol (0, 0) ≠ 0 ∧
    (∀ r, rgSecularOp A_sol r =
      ((degenerateSexticCoeff 1 (-10 / 9) 0 0 * (1 : ℝ) ^ 4 : ℝ) : ℂ) *
        A_sol r * (Complex.normSq (A_sol r) : ℂ) ^ 2) ∧
    (∀ c : ℂ, c ≠ 0 →
      let Ψ_c (p : ℝ × ℝ) : ℂ :=
        c * A_sol (lorentzTheta 0 p, lorentzThetaBar 0 p) *
          Complex.exp (Complex.I * (lorentzTheta 0 p : ℂ))
      kleinGordonOp Ψ_c (0, 0) ≠
        3 * Ψ_c (0, 0) * (Complex.normSq (Ψ_c (0, 0)) : ℂ) ^ 2) := by
  intro A_sol
  have hdeg : 10 * (1 : ℝ) ^ 2 + 9 * (-10 / 9 : ℝ) = 0 := by norm_num
  have hcval : degenerateSexticCoeff 1 (-10 / 9) 0 0 = -284 / 27 := by
    norm_num [degenerateSexticCoeff]
  have hclt : degenerateSexticCoeff 1 (-10 / 9) 0 0 < 0 := by linarith
  have hAsol_cont : ContDiff ℝ 2 A_sol := by
    have h1 : ContDiff ℝ ⊤ (fun r : ℝ × ℝ ↦ Complex.I * ((r.1 : ℝ) : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)
    exact (contDiff_const.mul (Complex.contDiff_exp.comp h1)).of_le le_top
  have hkpos : 0 < (81 / 284 : ℝ) ^ ((1 / 4 : ℝ)) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hAsol_ne : A_sol (0, 0) ≠ 0 := by
    simp only [A_sol, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    exact Complex.ofReal_ne_zero.mpr hkpos.ne'
  have hpx_fun : partialX A_sol = fun q ↦ Complex.I * A_sol q := by
    ext q
    have hre : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) Complex.I q.1 := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt q.1
        (hasDerivAt_id q.1)).const_mul Complex.I
    have hd : HasDerivAt (fun x : ℝ ↦ A_sol (x, q.2)) (Complex.I * A_sol q) q.1 := by
      refine ((hre.cexp).const_mul (((81 / 284 : ℝ) ^ ((1 / 4 : ℝ)) : ℝ) : ℂ)).congr_deriv ?_
      dsimp [A_sol]
      ring
    simpa [partialX_apply, partialFst_def] using hd.deriv
  have hpt_fun : partialT A_sol = fun _ ↦ 0 := by
    ext q
    simp only [partialT_apply, partialSnd_def]
    exact deriv_const q.2 (A_sol q)
  have hrg_val (r : ℝ × ℝ) : rgSecularOp A_sol r = -3 * A_sol r := by
    have hxx : partialX (partialX A_sol) r = -A_sol r := by
      rw [hpx_fun, partialX_const_mul, hpx_fun]
      calc Complex.I * (Complex.I * A_sol r) = (Complex.I ^ 2) * A_sol r := by ring
        _ = -A_sol r := by rw [Complex.I_sq]; ring
    have htt : partialT (partialT A_sol) r = 0 := by
      rw [hpt_fun]
      exact partialT_const 0 r
    have hx : partialX A_sol r = Complex.I * A_sol r := congrFun hpx_fun r
    rw [rgSecularOp_apply, hxx, htt, hx]
    calc -A_sol r - 0 + 2 * Complex.I * (Complex.I * A_sol r)
        = -A_sol r + 2 * (Complex.I ^ 2) * A_sol r := by ring
      _ = -3 * A_sol r := by rw [Complex.I_sq]; ring
  have hk4 : ((81 / 284 : ℝ) ^ ((1 / 4 : ℝ))) ^ 4 = 81 / 284 := by
    rw [← Real.rpow_natCast ((81 / 284 : ℝ) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hnorm (r : ℝ × ℝ) : (Complex.normSq (A_sol r) : ℂ) ^ 2 = (81 / 284 : ℂ) := by
    have hre : (Complex.I * (r.1 : ℂ)).re = 0 := by simp
    have hn : ‖Complex.exp (Complex.I * (r.1 : ℂ))‖ = 1 := by
      rw [Complex.norm_exp, hre, Real.exp_zero]
    have hce : Complex.normSq (Complex.exp (Complex.I * (r.1 : ℂ))) = 1 := by
      rw [Complex.normSq_eq_norm_sq, hn, one_pow]
    have hns : Complex.normSq (A_sol r) = ((81 / 284 : ℝ) ^ ((1 / 4 : ℝ))) ^ 2 := by
      simp only [A_sol, Complex.normSq_mul, Complex.normSq_ofReal, hce, mul_one]
      ring
    rw [hns]
    have hns2 : (((81 / 284 : ℝ) ^ ((1 / 4 : ℝ))) ^ 2) ^ 2 = 81 / 284 := by
      calc (((81 / 284 : ℝ) ^ ((1 / 4 : ℝ))) ^ 2) ^ 2
          = ((81 / 284 : ℝ) ^ ((1 / 4 : ℝ))) ^ 4 := by ring
        _ = 81 / 284 := hk4
    have := congrArg (fun x : ℝ ↦ (x : ℂ)) hns2
    simpa using this
  have hrg (r : ℝ × ℝ) :
      rgSecularOp A_sol r =
        ((degenerateSexticCoeff 1 (-10 / 9) 0 0 * (1 : ℝ) ^ 4 : ℝ) : ℂ) *
          A_sol r * (Complex.normSq (A_sol r) : ℂ) ^ 2 := by
    rw [hrg_val r, hcval, hnorm r]
    push_cast
    ring
  refine ⟨hdeg, hcval, hclt, hAsol_cont, hAsol_ne, hrg, ?_⟩
  intro c hc Ψ_c heq
  have hΨ_eq : Ψ_c = fun p ↦ c * (A_sol (lorentzTheta 0 p, lorentzThetaBar 0 p) *
      Complex.exp (Complex.I * (lorentzTheta 0 p : ℂ))) := by
    ext p; simp only [Ψ_c]; ring
  have hkg : kleinGordonOp Ψ_c (0, 0) = -3 * Ψ_c (0, 0) := by
    rw [hΨ_eq, kleinGordonOp_const_mul, kleinGordonOp_mul_cexp_lorentz 0 hAsol_cont (0, 0),
      hrg_val]
    dsimp only [Ψ_c]
    ring
  have hΨ0 : Ψ_c (0, 0) ≠ 0 := by
    dsimp only [Ψ_c]
    refine mul_ne_zero (mul_ne_zero hc ?_) (Complex.exp_ne_zero _)
    simpa [lorentzTheta_apply, lorentzThetaBar_apply] using hAsol_ne
  rw [hkg] at heq
  have hcoeff : ((-3 : ℝ) : ℂ) = ((3 * (Complex.normSq (Ψ_c (0, 0))) ^ 2 : ℝ) : ℂ) := by
    push_cast
    apply mul_right_cancel₀ hΨ0
    linear_combination heq
  have hre := Complex.ofReal_injective hcoeff
  nlinarith [sq_nonneg (Complex.normSq (Ψ_c (0, 0)))]

end DegenerateGenericClass

end Papers.arxiv_2502_09136

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Fuchs, "The Fejér-Dirichlet Lift:
   Entire Functions and $ζ$-Factorization Identities", arXiv:2509.12297 (v1),
   https://arxiv.org/abs/2509.12297v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12297.PolylogZeta
public import Papers.arxiv_2509_12297.TangentMatched

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Source Discrepancy Witnesses: Growth and Polylogarithm Roots (`arXiv:2509.12297v1`)

Records compiling witnesses on canonical carriers for the statement and proof discrepancies in
Sections 4.2, 4.6, and 5.1 of `fejer_kernel_lift.tex`
(`arXiv:2509.12297v1`), satisfying all standing assumptions of each section (additional
discrepancies from Sections 4.6, 6.3, and Appendices D--G are recorded in `ErrataDetails.lean`).

## Main declarations

* `thm_analyticity_growth_strip_bound_false`: for every real $q > 1$, `primeIndicator (q : ℂ)`
  admits no global vertical-strip bound $C e^{2\pi |\mathrm{Im}\, z|}$ on $\mathbb{C}$.
* `thm_analyticity_growth_radial_type_false`: at $q = e^{3\pi}$ ($|q| > 1$),
  `primeIndicator (q : ℂ)` does not have radial exponential type at most $2\pi$.
* `cor_reconstruct_zeta_complex_root`: existence of $q, s \in \mathbb{C}$ with $|q| > 1$ and
  $\mathrm{Re}\, s > 1$ where $\mathrm{Li}_s(1/q) - q^{-1} = 0$, proved via Rouché's theorem near
  $w_0 = -0.12 + 0.773\,\mathrm{i}$ at $s = 1 + 10^{-4} + 10\,\mathrm{i}$.
* `cor_reconstruct_zeta_nonreal_ofReal`: at $q = 2$ and $s = 2 + \mathrm{i}$,
  $\mathrm{Im}(\mathrm{Li}_s(1/q) - q^{-1}) \ne 0$.
* `lem_fsharp_growth_proof_step_false`, `lem_fsharp_growth_inequality_false`,
  `lem_fsharp_growth_radial_type_false`: witnesses for the $\Sigma(q)$ step ($q = 2, x = 2$), the
  displayed upper bound ($q = 2, z = 6$), and radial exponential type $\le 2\pi$ ($q = e^{3\pi}$).

## Source correspondence

* `thm:analyticity-growth` (`fejer_kernel_lift.tex` L806, L815; repaired in `PrimeIndicator.lean`).
* `cor:reconstruct-zeta` (`fejer_kernel_lift.tex` L1128–1137; repaired in `PolylogZeta.lean`).
* `lem:fsharp-growth-corrected` (`fejer_kernel_lift.tex` L998, L1000, L1010; repaired in
  `PeriodicNormalizer.lean` and `TangentMatched.lean`).

## Formalization Notes

* In `thm:analyticity-growth`, the corrector $(q - 1) q \cdot q^{-z}$ grows as $q^{|x|}$ as
  $\mathrm{Re}\, z = x \to -\infty$, so the $2\pi$ strip bound holds on half-planes
  $\mathrm{Re}\, z \ge x_0$ and the global radial exponential type is $\max(2\pi, |\log q|)$.
* In `cor:reconstruct-zeta`, $\mathrm{Li}_s(1/q) - q^{-1}$ can vanish when $|q| > 1$ is close to
  $1$ and $\mathrm{Im}\, s$ is large; non-vanishing holds for real $q > 1, s > 1$ and on
  $|q| \ge 1 + (2/3)^{\mathrm{Re}\, s}$ with $\mathrm{Re}\, s > 1$.
* In `lem:fsharp-growth-corrected`, the divisor-sum bound uses $(q(q - 1))^{-1}$ rather than
  $\Sigma(q) = \sum_{i \ge 2} q^{-i} / i^2$, and the global radial type is
  $2\pi + |\log q|$.
-/

public section

namespace Papers.arxiv_2509_12297

open Complex Real Finset Filter Set
open scoped Topology

/-! ### 1. Global Strip Bound and Exponential Type in `thm:analyticity-growth` (L806, L815) -/

private lemma fejerSum_norm_le_one_of_one_lt {q : ℝ} (hq : 1 < q) (z : ℂ) :
    ‖fejerSum (q : ℂ) z‖ ≤ Real.cosh (2 * π * |z.im|) := by
  have hq0 : 0 ≤ q := by linarith
  have hqC : 1 < ‖(q : ℂ)‖ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hq0] using hq
  have h := norm_fejerSum_le_cosh_im hqC z
  have hq1 : ((q : ℂ) - 1) = (((q - 1 : ℝ)) : ℂ) := by push_cast; rfl
  rw [hq1, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hq.le), Complex.norm_real,
    Real.norm_of_nonneg hq0, div_self (sub_ne_zero.mpr hq.ne'), one_mul] at h
  exact h

private lemma primeIndicator_neg_natCast_lower {q : ℝ} (hq : 1 < q) (n : ℕ) :
    (q - 1) * q * q ^ (n : ℝ) - 1 ≤ ‖primeIndicator (q : ℂ) (-(n : ℂ))‖ := by
  have hq0 : 0 < q := by linarith
  have hsum : ‖fejerSum (q : ℂ) (-(n : ℂ))‖ ≤ 1 := by
    have him : (-(n : ℂ)).im = 0 := by simp
    simpa [him] using fejerSum_norm_le_one_of_one_lt hq (-(n : ℂ))
  have hcorr : ‖((q : ℂ) - 1) * (q : ℂ) * (q : ℂ) ^ (-(-(n : ℂ)))‖ = (q - 1) * q * q ^ (n : ℝ) := by
    have hc : ((q : ℂ) - 1) * (q : ℂ) = ((((q - 1) * q : ℝ)) : ℂ) := by push_cast; rfl
    rw [norm_mul, hc, Complex.norm_real, Real.norm_of_nonneg (by positivity [sub_nonneg.mpr hq.le]),
      neg_neg, Complex.norm_cpow_eq_rpow_re_of_pos hq0 (n : ℂ), Complex.natCast_re,
      Real.rpow_natCast]
  rw [primeIndicator_def]
  have htri : ‖((q : ℂ) - 1) * (q : ℂ) * (q : ℂ) ^ (-(-(n : ℂ)))‖ -
      ‖fejerSum (q : ℂ) (-(n : ℂ))‖ ≤
      ‖fejerSum (q : ℂ) (-(n : ℂ)) - ((q : ℂ) - 1) * (q : ℂ) * (q : ℂ) ^ (-(-(n : ℂ)))‖ := by
    simpa [norm_sub_rev] using norm_sub_norm_le
      (((q : ℂ) - 1) * (q : ℂ) * (q : ℂ) ^ (-(-(n : ℂ)))) (fejerSum (q : ℂ) (-(n : ℂ)))
  linarith

/-- Counterexample to the global strip bound in the proof of `thm:analyticity-growth` (L815):
for any real `q > 1` (and in particular `q = exp (3 * π)`), there is no `C > 0` such that
`‖primeIndicator (q : ℂ) z‖ ≤ C * Real.exp (2 * π * |z.im|)` for all `z : ℂ`. -/
theorem thm_analyticity_growth_strip_bound_false {q : ℝ} (hq : 1 < q) :
    1 < ‖(q : ℂ)‖ ∧
      ¬ ∃ C > 0, ∀ z : ℂ, ‖primeIndicator (q : ℂ) z‖ ≤ C * Real.exp (2 * π * |z.im|) := by
  have hq0 : 0 < q := by linarith
  have hqC : 1 < ‖(q : ℂ)‖ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hq0.le] using hq
  refine ⟨hqC, ?_⟩
  rintro ⟨C, _, hbd⟩
  have hpref : 0 < (q - 1) * q := by positivity [sub_pos.mpr hq]
  have htend : Tendsto (fun n : ℕ ↦ q ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hq
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨N, hN⟩ := htend ((C + 1) / ((q - 1) * q) + 1)
  have hlow := primeIndicator_neg_natCast_lower hq N
  have hup := hbd (-(N : ℂ))
  have him : (-(N : ℂ)).im = 0 := by simp
  rw [him, abs_zero, mul_zero, Real.exp_zero, mul_one] at hup
  have hqN : (C + 1) / ((q - 1) * q) + 1 ≤ q ^ (N : ℝ) := by
    rw [Real.rpow_natCast]
    exact hN N le_rfl
  have hmul : C + 1 + (q - 1) * q ≤ (q - 1) * q * q ^ (N : ℝ) := by
    calc C + 1 + (q - 1) * q
      _ = (q - 1) * q * ((C + 1) / ((q - 1) * q) + 1) := by field_simp [hpref.ne']
      _ ≤ (q - 1) * q * q ^ (N : ℝ) := mul_le_mul_of_nonneg_left hqN hpref.le
  linarith

/-- Counterexample to `thm:analyticity-growth` (L806): for `q = Real.exp (3 * π)` (`1 < ‖(q : ℂ)‖`),
`primeIndicator (q : ℂ)` does not have radial exponential type at most `2 * π` (at `z = -n`, it
grows like `exp (3 * π * ‖z‖)`). -/
theorem thm_analyticity_growth_radial_type_false :
    let q : ℝ := Real.exp (3 * π)
    1 < ‖(q : ℂ)‖ ∧ ¬ ∀ ε > 0, ∃ C > 0, ∀ z : ℂ,
      ‖primeIndicator (q : ℂ) z‖ ≤ C * Real.exp ((2 * π + ε) * ‖z‖) := by
  intro q
  have hq2 : 2 ≤ q := by
    dsimp only [q]
    linarith [Real.add_one_le_exp (3 * π), Real.pi_gt_three]
  have hq : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hqC : 1 < ‖(q : ℂ)‖ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hq0.le] using hq
  refine ⟨hqC, fun h ↦ ?_⟩
  obtain ⟨C, _, hbd⟩ := h (π / 2) (by positivity)
  have hpref : 0 < (q - 1) * q := by positivity [sub_pos.mpr hq]
  have htend : Tendsto (fun n : ℕ ↦ Real.exp (π / 2 * (n : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨N, hN⟩ := htend ((C + 1) / ((q - 1) * q) + 1)
  have hlow := primeIndicator_neg_natCast_lower hq N
  have hup := hbd (-(N : ℂ))
  have hnorm : ‖-(N : ℂ)‖ = (N : ℝ) := by simp
  have hqn : q ^ (N : ℝ) = Real.exp (3 * π * (N : ℝ)) := by
    dsimp only [q]
    rw [← Real.exp_mul]
  rw [hnorm] at hup
  rw [hqn] at hlow
  have hexp_split : Real.exp (3 * π * (N : ℝ)) =
      Real.exp ((2 * π + π / 2) * (N : ℝ)) * Real.exp (π / 2 * (N : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hge1 : 1 ≤ Real.exp ((2 * π + π / 2) * (N : ℝ)) := by
    rw [Real.one_le_exp_iff]
    positivity
  have hgeN : (C + 1) / ((q - 1) * q) + 1 ≤ Real.exp (π / 2 * (N : ℝ)) := hN N le_rfl
  have hbig : (C + 1) * Real.exp ((2 * π + π / 2) * (N : ℝ)) + 1 ≤
      (q - 1) * q * Real.exp (3 * π * (N : ℝ)) := by
    have hmul : C + 1 ≤ (q - 1) * q * Real.exp (π / 2 * (N : ℝ)) - (q - 1) * q := by
      have h1 : (q - 1) * q * ((C + 1) / ((q - 1) * q) + 1) = C + 1 + (q - 1) * q := by
        field_simp [hpref.ne']
      linarith [mul_le_mul_of_nonneg_left hgeN hpref.le]
    have h2 : (C + 1) * Real.exp ((2 * π + π / 2) * (N : ℝ)) + (q - 1) * q *
        Real.exp ((2 * π + π / 2) * (N : ℝ)) ≤
        (q - 1) * q * Real.exp (3 * π * (N : ℝ)) := by
      calc (C + 1) * Real.exp ((2 * π + π / 2) * (N : ℝ)) +
            (q - 1) * q * Real.exp ((2 * π + π / 2) * (N : ℝ))
        _ = (C + 1 + (q - 1) * q) * Real.exp ((2 * π + π / 2) * (N : ℝ)) := by ring
        _ ≤ ((q - 1) * q * Real.exp (π / 2 * (N : ℝ))) *
              Real.exp ((2 * π + π / 2) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = (q - 1) * q * Real.exp (3 * π * (N : ℝ)) := by rw [hexp_split]; ring
    have hpref1 : 1 ≤ (q - 1) * q := by nlinarith
    nlinarith
  linarith

/-! ### 2. Complex Zeros of $\mathrm{Li}_s(1/q) - q^{-1}$ in `cor:reconstruct-zeta` (L1128–1137) -/

private lemma abs_log_one_sub_add_sum_le {x : ℝ} (hx : |x| < 1) (m : ℕ) :
    |Real.log (1 - x) + ∑ i ∈ Finset.range m, x ^ (i + 1) / ((i : ℝ) + 1)| ≤
      |x| ^ (m + 1) / (1 - |x|) := by
  simpa [add_comm] using Real.abs_log_sub_add_sum_range_le hx m

private lemma log_seven_near : |Real.log 7 - (1945910 / 10 ^ 6 : ℝ)| ≤ 6 / 10 ^ 6 := by
  have hlog7 : Real.log 7 = 3 * Real.log 2 + Real.log (1 - 1 / 8) := by
    have h7 : (7 : ℝ) = (2 : ℝ) ^ 3 * (1 - 1 / 8) := by norm_num
    rw [h7, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  have htail := abs_log_one_sub_add_sum_le (x := (1 / 8 : ℝ)) (by norm_num) 5
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htail
  have hrem : |(1 / 8 : ℝ)| ^ (5 + 1) / (1 - |(1 / 8 : ℝ)|) < 5 / 10 ^ 6 := by norm_num
  have h2 := Real.log_two_near_10
  rw [abs_le] at htail h2 ⊢
  constructor <;> linarith

private lemma log_eleven_near : |Real.log 11 - (2397895 / 10 ^ 6 : ℝ)| ≤ 1 / 10 ^ 5 := by
  have hlog11 : Real.log 11 = 2 * Real.log 2 + Real.log 3 + Real.log (1 - 1 / 12) := by
    have h11 : (11 : ℝ) = (2 : ℝ) ^ 2 * 3 * (1 - 1 / 12) := by norm_num
    rw [h11, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  have htail := abs_log_one_sub_add_sum_le (x := (1 / 12 : ℝ)) (by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htail
  have hrem : |(1 / 12 : ℝ)| ^ (4 + 1) / (1 - |(1 / 12 : ℝ)|) < 5 / 10 ^ 6 := by norm_num
  have h2 := Real.log_two_near_10
  have h3 := Real.log_three_near_10
  rw [abs_le] at htail h2 h3 ⊢
  constructor <;> linarith

private lemma log_thirteen_near : |Real.log 13 - (2564949 / 10 ^ 6 : ℝ)| ≤ 1 / 10 ^ 5 := by
  have hlog13 : Real.log 13 = 2 * Real.log 2 + Real.log 3 - Real.log (1 - 1 / 13) := by
    have h12 : (12 : ℝ) = (2 : ℝ) ^ 2 * 3 := by norm_num
    have hrat : (1 - 1 / 13 : ℝ) = 12 / 13 := by norm_num
    rw [hrat, Real.log_div (by norm_num) (by norm_num), h12,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have htail := abs_log_one_sub_add_sum_le (x := (1 / 13 : ℝ)) (by norm_num) 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htail
  have hrem : |(1 / 13 : ℝ)| ^ (4 + 1) / (1 - |(1 / 13 : ℝ)|) < 5 / 10 ^ 6 := by norm_num
  have h2 := Real.log_two_near_10
  have h3 := Real.log_three_near_10
  rw [abs_le] at htail h2 h3 ⊢
  constructor <;> linarith

private lemma cexp_neg_pi_div_four_mul_I :
    Complex.exp (-((π / 4 : ℝ) : ℂ) * I) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I := by
  rw [show -((π / 4 : ℝ) : ℂ) * I = ((-(π / 4) : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  push_cast; ring

private noncomputable def unitOctant (r : ℕ) : ℂ :=
  if r = 0 then 1
  else if r = 1 then ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I
  else if r = 2 then -I
  else if r = 3 then -((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I
  else if r = 4 then -1
  else if r = 5 then -((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I
  else if r = 6 then I
  else ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I

private noncomputable def ratOctant (r : ℕ) : ℂ :=
  let s2 : ℂ := (707107 / 1000000 : ℂ)
  if r = 0 then 1 else if r = 1 then s2 - s2 * I
  else if r = 2 then -I else if r = 3 then -s2 - s2 * I
  else if r = 4 then -1 else if r = 5 then -s2 + s2 * I
  else if r = 6 then I else s2 + s2 * I

private lemma cexp_neg_nat_pi_div_four_eq (m : ℕ) :
    Complex.exp (-((m : ℝ) * (π / 4) : ℝ) * I) = unitOctant (m % 8) := by
  have h1 : Complex.exp (-((m : ℝ) * (π / 4) : ℝ) * I) =
      (Complex.exp (-((π / 4 : ℝ) : ℂ) * I)) ^ m := by
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [h1, cexp_neg_pi_div_four_mul_I]
  set z : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I
  have hz2 : z ^ 2 = -I := by
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    dsimp [z]; push_cast; ring_nf
    rw [Complex.I_sq, hsq]; ring
  have hz8 : z ^ 8 = 1 := by
    calc z ^ 8 = (z ^ 2) ^ 4 := by ring
      _ = (-I) ^ 4 := by rw [hz2]
      _ = (I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  have hdiv : m = 8 * (m / 8) + m % 8 := (Nat.div_add_mod m 8).symm
  conv_lhs => rw [hdiv, pow_add, pow_mul, hz8, one_pow, one_mul]
  have hmod : m % 8 < 8 := Nat.mod_lt m (by decide)
  rcases (by omega : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 4 ∨
      m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7) with hr | hr | hr | hr | hr | hr | hr | hr
  · simp [hr, unitOctant]
  · simp [hr, unitOctant, z]
  · simp [hr, unitOctant, hz2]
  · rw [hr]; dsimp [unitOctant]
    calc z ^ 3 = z ^ 2 * z := by ring
      _ = -I * z := by rw [hz2]
      _ = -((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I := by
            dsimp [z]; ring_nf; rw [Complex.I_sq]; ring
  · rw [hr]; dsimp [unitOctant]
    calc z ^ 4 = (z ^ 2) ^ 2 := by ring
      _ = (-I) ^ 2 := by rw [hz2]
      _ = I ^ 2 := by ring
      _ = -1 := Complex.I_sq
  · rw [hr]; dsimp [unitOctant]
    calc z ^ 5 = (z ^ 2) ^ 2 * z := by ring
      _ = (-I) ^ 2 * z := by rw [hz2]
      _ = I ^ 2 * z := by ring
      _ = -((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I := by
            rw [Complex.I_sq]; dsimp [z]; ring
  · rw [hr]; dsimp [unitOctant]
    calc z ^ 6 = (z ^ 2) ^ 3 := by ring
      _ = (-I) ^ 3 := by rw [hz2]
      _ = -(I ^ 2 * I) := by ring
      _ = I := by rw [Complex.I_sq]; ring
  · rw [hr]; dsimp [unitOctant]
    calc z ^ 7 = (z ^ 2) ^ 3 * z := by ring
      _ = (-I) ^ 3 * z := by rw [hz2]
      _ = -(I ^ 2 * I) * z := by ring
      _ = ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * I := by
            rw [Complex.I_sq]; dsimp [z]; ring_nf; rw [Complex.I_sq]; ring

private lemma norm_unitOctant_sub_ratOctant (r : ℕ) (hr : r < 8) :
    ‖unitOctant r - ratOctant r‖ ≤ 2 / 10 ^ 6 := by
  have hsqrt_lo : (1414213 / 10 ^ 6 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_hi : Real.sqrt 2 < (1414215 / 10 ^ 6 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2_abs : |Real.sqrt 2 / 2 - (707107 / 1000000 : ℝ)| ≤ 1 / 10 ^ 6 := by
    rw [abs_le]; constructor <;> linarith
  have herr_pm : ∀ (a b : ℝ), a = 1 ∨ a = -1 → b = 1 ∨ b = -1 →
      ‖((a * (Real.sqrt 2 / 2 - 707107 / 1000000) : ℝ) : ℂ) +
        ((b * (Real.sqrt 2 / 2 - 707107 / 1000000) : ℝ) : ℂ) * I‖ ≤ 2 / 10 ^ 6 := by
    intro a b ha hb
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
    have ha1 : |a| = 1 := by rcases ha with rfl | rfl <;> norm_num
    have hb1 : |b| = 1 := by rcases hb with rfl | rfl <;> norm_num
    rw [ha1, hb1, one_mul]
    linarith
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [unitOctant, ratOctant]
  · refine le_trans (le_of_eq (congrArg norm ?_)) (herr_pm 1 (-1) (Or.inl rfl) (Or.inr rfl))
    dsimp [unitOctant, ratOctant]; push_cast; ring
  · norm_num [unitOctant, ratOctant]
  · refine le_trans (le_of_eq (congrArg norm ?_)) (herr_pm (-1) (-1) (Or.inr rfl) (Or.inr rfl))
    dsimp [unitOctant, ratOctant]; push_cast; ring
  · norm_num [unitOctant, ratOctant]
  · refine le_trans (le_of_eq (congrArg norm ?_)) (herr_pm (-1) 1 (Or.inr rfl) (Or.inl rfl))
    dsimp [unitOctant, ratOctant]; push_cast; ring
  · norm_num [unitOctant, ratOctant]
  · refine le_trans (le_of_eq (congrArg norm ?_)) (herr_pm 1 1 (Or.inl rfl) (Or.inl rfl))
    dsimp [unitOctant, ratOctant]; push_cast; ring

private lemma norm_natCast_cpow_neg_s_sub_le {n : ℕ} (hn2 : 2 ≤ n) (hn16 : n ≤ 16)
    {L : ℝ} (hlog : |Real.log (n : ℝ) - L| ≤ 1 / 10 ^ 5) {m : ℕ} (hm36 : m ≤ 36)
    {c_r s_r : ℝ}
    (hd : |10 * L - (m : ℝ) * (31415925 / 10 ^ 7 : ℝ) / 4| ≤ 2 / 5)
    (hcr : |((ratOctant (m % 8)).re *
        (1 - (10 * L - (m : ℝ) * (31415925 / 10 ^ 7 : ℝ) / 4) ^ 2 / 2)
      + (ratOctant (m % 8)).im * ((10 * L - (m : ℝ) * (31415925 / 10 ^ 7 : ℝ) / 4) -
        (10 * L - (m : ℝ) * (31415925 / 10 ^ 7 : ℝ) / 4) ^ 3 / 6)) - c_r| ≤ 10 / 10 ^ 6)
    (hsr : |((ratOctant (m % 8)).re * ((10 * L - (m : ℝ) * (31415925 / 10 ^ 7 : ℝ) / 4) -
        (10 * L - (m : ℝ) * (31415925 / 10 ^ 7 : ℝ) / 4) ^ 3 / 6) -
      (ratOctant (m % 8)).im *
        (1 - (10 * L - (m : ℝ) * (31415925 / 10 ^ 7 : ℝ) / 4) ^ 2 / 2)) - s_r| ≤
      10 / 10 ^ 6) :
    let s : ℂ := 1 + 1 / 10000 + 10 * I
    ‖(n : ℂ) ^ (-s) - ((c_r : ℂ) - (s_r : ℂ) * I) / (n : ℂ)‖ ≤ (2 / 1000 : ℝ) / (n : ℝ) := by
  intro s
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let σ : ℝ := 1 + 1 / 10000
  let θ : ℝ := 10 * Real.log (n : ℝ)
  have hsplit :
      (n : ℂ) ^ (-s) = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (-((θ : ℝ) : ℂ) * I) := by
    rw [Complex.cpow_def_of_ne_zero hnC, show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log hn_pos.le]
    have hexp : ((Real.log (n : ℝ) : ℝ) : ℂ) * (-s) =
        ((-σ * Real.log (n : ℝ) : ℝ) : ℂ) + (-((θ : ℝ) : ℂ) * I) := by
      dsimp [s, σ, θ]; push_cast; ring
    rw [hexp, Complex.exp_add, Real.rpow_def_of_pos hn_pos]
    push_cast; ring
  have hrpow_diff : |(n : ℝ) ^ (-σ) - (n : ℝ)⁻¹| ≤ (3 / 10000 : ℝ) / (n : ℝ) := by
    have hprod : (n : ℝ) ^ (-σ) = (n : ℝ)⁻¹ * Real.exp (-Real.log (n : ℝ) / 10000) := by
      rw [Real.rpow_def_of_pos hn_pos, ← Real.rpow_neg_one (n : ℝ), Real.rpow_def_of_pos hn_pos,
        ← Real.exp_add]
      congr 1; dsimp [σ]; ring
    have hlog_le : Real.log (n : ℝ) ≤ 3 := by
      have h3 : Real.log (16 : ℝ) ≤ 3 := by
        have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
        rw [h16, Real.log_pow]
        norm_num
        linarith [Real.log_two_lt_d9]
      exact (Real.log_le_log hn_pos (by exact_mod_cast hn16)).trans h3
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have hexp_le1 : Real.exp (-Real.log (n : ℝ) / 10000) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have hexp_ge : 1 - Real.log (n : ℝ) / 10000 ≤ Real.exp (-Real.log (n : ℝ) / 10000) := by
      linarith [Real.add_one_le_exp (-Real.log (n : ℝ) / 10000)]
    have habs : |Real.exp (-Real.log (n : ℝ) / 10000) - 1| ≤ 3 / 10000 := by
      rw [abs_le]; constructor <;> linarith
    rw [hprod, show (n : ℝ)⁻¹ * Real.exp (-Real.log (n : ℝ) / 10000) - (n : ℝ)⁻¹ =
      (n : ℝ)⁻¹ * (Real.exp (-Real.log (n : ℝ) / 10000) - 1) by ring, abs_mul,
      abs_of_pos (inv_pos.mpr hn_pos), ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right habs hn_pos.le
  set d : ℝ := 10 * L - (m : ℝ) * (31415925 / 10 ^ 7 : ℝ) / 4
  let θ₀ : ℝ := (m : ℝ) * (π / 4) + d
  have hpi_err : |π - (31415925 / 10 ^ 7 : ℝ)| ≤ 5 / 10 ^ 7 := by
    rw [abs_le]; constructor <;> linarith [Real.pi_gt_d6, Real.pi_lt_d6]
  have hθ_err : |θ - θ₀| ≤ 105 / 10 ^ 6 := by
    have hdecomp : θ - θ₀ = 10 * (Real.log (n : ℝ) - L) -
        (m : ℝ) * ((π - 31415925 / 10 ^ 7) / 4) := by
      dsimp [θ, θ₀, d]; ring
    rw [hdecomp]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10),
      abs_of_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ (m : ℝ)),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have hmR : (m : ℝ) ≤ 36 := by exact_mod_cast hm36
    calc 10 * |Real.log (n : ℝ) - L| + (m : ℝ) * (|π - 31415925 / 10 ^ 7| / 4)
      _ ≤ 10 * (1 / 10 ^ 5) + 36 * ((5 / 10 ^ 7) / 4) := by gcongr
      _ ≤ 105 / 10 ^ 6 := by norm_num
  let cd : ℂ := ((1 - d ^ 2 / 2 : ℝ) : ℂ) - ((d - d ^ 3 / 6 : ℝ) : ℂ) * I
  let ω : ℂ := Complex.exp (-((m : ℝ) * (π / 4) : ℝ) * I)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp [ω]; rw [show -((m : ℝ) * (π / 4) : ℝ) * I =
      (((-(m : ℝ) * (π / 4)) : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hω_eq : ω = unitOctant (m % 8) := cexp_neg_nat_pi_div_four_eq m
  have hexp_θ : Complex.exp (-((θ : ℝ) : ℂ) * I) =
      ω * Complex.exp (-((θ - (m : ℝ) * (π / 4) : ℝ) : ℂ) * I) := by
    dsimp [ω]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp_d : Complex.exp (-((θ - (m : ℝ) * (π / 4) : ℝ) : ℂ) * I) =
      ((Real.cos (θ - (m : ℝ) * (π / 4)) : ℝ) : ℂ) -
        ((Real.sin (θ - (m : ℝ) * (π / 4)) : ℝ) : ℂ) * I := by
    rw [show -((θ - (m : ℝ) * (π / 4) : ℝ) : ℂ) * I =
      (((-(θ - (m : ℝ) * (π / 4)) : ℝ) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hcos_b : |Real.cos (θ - (m : ℝ) * (π / 4)) - (1 - d ^ 2 / 2)| ≤ 144 / 10 ^ 5 := by
    have hd1 : |d| ≤ 1 := hd.trans (by norm_num)
    have hc1 := Real.abs_cos_sub_cos_le (θ - (m : ℝ) * (π / 4)) d
    have hc2 := Real.cos_bound hd1
    have hdiff : (θ - (m : ℝ) * (π / 4)) - d = θ - θ₀ := by dsimp [θ₀]; ring
    rw [hdiff] at hc1
    have hc3 : |d| ^ 4 * (5 / 96 : ℝ) ≤ (2 / 5 : ℝ) ^ 4 * (5 / 96 : ℝ) := by
      gcongr
    have hc4 : |Real.cos (θ - (m : ℝ) * (π / 4)) - (1 - d ^ 2 / 2)| ≤
        |Real.cos (θ - (m : ℝ) * (π / 4)) - Real.cos d| + |Real.cos d - (1 - d ^ 2 / 2)| :=
      abs_sub_le _ _ _
    linarith [hθ_err]
  have hsin_b : |Real.sin (θ - (m : ℝ) * (π / 4)) - (d - d ^ 3 / 6)| ≤ 21 / 10 ^ 5 := by
    have hd1 : |d| ≤ 1 := hd.trans (by norm_num)
    have hs1 := Real.abs_sin_sub_sin_le (θ - (m : ℝ) * (π / 4)) d
    have hs2 := Real.sin_bound hd1
    have hdiff : (θ - (m : ℝ) * (π / 4)) - d = θ - θ₀ := by dsimp [θ₀]; ring
    rw [hdiff] at hs1
    have hs3 : |d| ^ 5 / (100 : ℝ) ≤ (2 / 5 : ℝ) ^ 5 / (100 : ℝ) := by gcongr
    have hs4 : |Real.sin (θ - (m : ℝ) * (π / 4)) - (d - d ^ 3 / 6)| ≤
        |Real.sin (θ - (m : ℝ) * (π / 4)) - Real.sin d| + |Real.sin d - (d - d ^ 3 / 6)| :=
      abs_sub_le _ _ _
    linarith [hθ_err]
  have hstep1 : ‖Complex.exp (-((θ : ℝ) : ℂ) * I) - ω * cd‖ ≤ 165 / 10 ^ 5 := by
    rw [hexp_θ, ← mul_sub, norm_mul, hω_norm, one_mul, hexp_d]
    dsimp [cd]
    have hre : ‖((Real.cos (θ - (m : ℝ) * (π / 4)) - (1 - d ^ 2 / 2) : ℝ) : ℂ) -
        ((Real.sin (θ - (m : ℝ) * (π / 4)) - (d - d ^ 3 / 6) : ℝ) : ℂ) * I‖ ≤
        |Real.cos (θ - (m : ℝ) * (π / 4)) - (1 - d ^ 2 / 2)| +
          |Real.sin (θ - (m : ℝ) * (π / 4)) - (d - d ^ 3 / 6)| := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
    have heq : (((Real.cos (θ - (m : ℝ) * (π / 4)) : ℝ) : ℂ) -
        ((Real.sin (θ - (m : ℝ) * (π / 4)) : ℝ) : ℂ) * I) -
        (((1 - d ^ 2 / 2 : ℝ) : ℂ) - ((d - d ^ 3 / 6 : ℝ) : ℂ) * I) =
        ((Real.cos (θ - (m : ℝ) * (π / 4)) - (1 - d ^ 2 / 2) : ℝ) : ℂ) -
          ((Real.sin (θ - (m : ℝ) * (π / 4)) - (d - d ^ 3 / 6) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [heq]
    exact hre.trans (by linarith)
  have hcd_norm : ‖cd‖ ≤ 3 / 2 := by
    dsimp [cd]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have hd_sq : d ^ 2 ≤ (2 / 5 : ℝ) ^ 2 := by nlinarith [abs_le.mp hd]
    have hd_abs3 : |d - d ^ 3 / 6| ≤ |d| + |d| ^ 3 / 6 := by
      calc |d - d ^ 3 / 6| ≤ |d| + |d ^ 3 / 6| := abs_sub _ _
        _ = |d| + |d| ^ 3 / 6 := by rw [abs_div, abs_pow]; norm_num
    have h1 : |1 - d ^ 2 / 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
    have h2 : |d| ^ 3 ≤ (2 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ (abs_nonneg d) hd 3
    linarith
  have hstep2 : ‖ω * cd - ratOctant (m % 8) * cd‖ ≤ 3 / 10 ^ 6 := by
    rw [← sub_mul, norm_mul, hω_eq]
    calc ‖unitOctant (m % 8) - ratOctant (m % 8)‖ * ‖cd‖
      _ ≤ (2 / 10 ^ 6) * (3 / 2) := mul_le_mul (norm_unitOctant_sub_ratOctant _ (Nat.mod_lt _
            (by decide))) hcd_norm (norm_nonneg _) (by positivity)
      _ = 3 / 10 ^ 6 := by norm_num
  have hrat_eq : ratOctant (m % 8) * cd =
      (((ratOctant (m % 8)).re * (1 - d ^ 2 / 2) + (ratOctant (m % 8)).im * (d - d ^ 3 / 6) : ℝ) :
        ℂ) -
      (((ratOctant (m % 8)).re * (d - d ^ 3 / 6) - (ratOctant (m % 8)).im * (1 - d ^ 2 / 2) : ℝ) :
        ℂ) * I := by
    conv_lhs => rw [← Complex.re_add_im (ratOctant (m % 8))]
    dsimp only [cd]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hstep3 : ‖ratOctant (m % 8) * cd - ((c_r : ℂ) - (s_r : ℂ) * I)‖ ≤ 20 / 10 ^ 6 := by
    rw [hrat_eq]
    have hsplit_c :
        ((((ratOctant (m % 8)).re * (1 - d ^ 2 / 2) +
            (ratOctant (m % 8)).im * (d - d ^ 3 / 6) : ℝ) : ℂ) -
          (((ratOctant (m % 8)).re * (d - d ^ 3 / 6) -
            (ratOctant (m % 8)).im * (1 - d ^ 2 / 2) : ℝ) : ℂ) * I) -
          ((c_r : ℂ) - (s_r : ℂ) * I) =
        ((((ratOctant (m % 8)).re * (1 - d ^ 2 / 2) +
            (ratOctant (m % 8)).im * (d - d ^ 3 / 6)) - c_r : ℝ) : ℂ) -
        ((((ratOctant (m % 8)).re * (d - d ^ 3 / 6) -
            (ratOctant (m % 8)).im * (1 - d ^ 2 / 2)) - s_r : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [hsplit_c]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    linarith
  have hphase : ‖Complex.exp (-((θ : ℝ) : ℂ) * I) - ((c_r : ℂ) - (s_r : ℂ) * I)‖ ≤
      1673 / 10 ^ 6 := by
    have htri1 := norm_add_le (Complex.exp (-((θ : ℝ) : ℂ) * I) - ω * cd)
      (ω * cd - ratOctant (m % 8) * cd)
    have htri2 := norm_add_le (Complex.exp (-((θ : ℝ) : ℂ) * I) - ratOctant (m % 8) * cd)
      (ratOctant (m % 8) * cd - ((c_r : ℂ) - (s_r : ℂ) * I))
    have he1 : (Complex.exp (-((θ : ℝ) : ℂ) * I) - ω * cd) +
        (ω * cd - ratOctant (m % 8) * cd) =
        Complex.exp (-((θ : ℝ) : ℂ) * I) - ratOctant (m % 8) * cd := by ring
    have he2 : (Complex.exp (-((θ : ℝ) : ℂ) * I) - ratOctant (m % 8) * cd) +
        (ratOctant (m % 8) * cd - ((c_r : ℂ) - (s_r : ℂ) * I)) =
        Complex.exp (-((θ : ℝ) : ℂ) * I) - ((c_r : ℂ) - (s_r : ℂ) * I) := by ring
    rw [he1] at htri1; rw [he2] at htri2
    linarith
  have hmain : ‖(((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (-((θ : ℝ) : ℂ) * I) -
      ((c_r : ℂ) - (s_r : ℂ) * I) / (n : ℂ)‖ ≤
      |(n : ℝ) ^ (-σ) - (n : ℝ)⁻¹| * 1 +
        (n : ℝ)⁻¹ * ‖Complex.exp (-((θ : ℝ) : ℂ) * I) - ((c_r : ℂ) - (s_r : ℂ) * I)‖ := by
    have hrew : (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (-((θ : ℝ) : ℂ) * I) -
        ((c_r : ℂ) - (s_r : ℂ) * I) / (n : ℂ) =
        (((n : ℝ) ^ (-σ) - (n : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp (-((θ : ℝ) : ℂ) * I) +
          (((n : ℝ)⁻¹ : ℝ) : ℂ) *
            (Complex.exp (-((θ : ℝ) : ℂ) * I) - ((c_r : ℂ) - (s_r : ℂ) * I)) := by
      push_cast; rw [div_eq_mul_inv]; ring
    have hexp_norm : ‖Complex.exp (-((θ : ℝ) : ℂ) * I)‖ = 1 := by
      rw [show -((θ : ℝ) : ℂ) * I = (((-θ : ℝ) : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hrew]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp_norm, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  rw [hsplit]
  refine hmain.trans ?_
  calc |(n : ℝ) ^ (-σ) - (n : ℝ)⁻¹| * 1 +
        (n : ℝ)⁻¹ * ‖Complex.exp (-((θ : ℝ) : ℂ) * I) - ((c_r : ℂ) - (s_r : ℂ) * I)‖
    _ ≤ ((3 / 10000 : ℝ) / (n : ℝ)) * 1 + (n : ℝ)⁻¹ * (1673 / 10 ^ 6) := by
          gcongr
    _ = (1973 / 10 ^ 6 : ℝ) / (n : ℝ) := by rw [div_eq_inv_mul]; ring
    _ ≤ (2 / 1000 : ℝ) / (n : ℝ) := div_le_div_of_nonneg_right (by norm_num) hn_pos.le

private noncomputable def cApprox (n : ℕ) : ℝ :=
  match n with
  | 2 => 797110 / 10 ^ 6
  | 3 => -9454 / 10 ^ 6
  | 4 => 270789 / 10 ^ 6
  | 5 => -925341 / 10 ^ 6
  | 6 => 596245 / 10 ^ 6
  | 7 => 819874 / 10 ^ 6
  | 8 => -365345 / 10 ^ 6
  | 9 => -999821 / 10 ^ 6
  | 10 => -510674 / 10 ^ 6
  | 11 => 404534 / 10 ^ 6
  | 12 => 959766 / 10 ^ 6
  | 13 => 869268 / 10 ^ 6
  | 14 => 307848 / 10 ^ 6
  | 15 => -368036 / 10 ^ 6
  | 16 => -853241 / 10 ^ 6
  | _ => 0

private noncomputable def sApprox (n : ℕ) : ℝ :=
  match n with
  | 2 => 603810 / 10 ^ 6
  | 3 => -999955 / 10 ^ 6
  | 4 => 962400 / 10 ^ 6
  | 5 => -376801 / 10 ^ 6
  | 6 => -802779 / 10 ^ 6
  | 7 => 572476 / 10 ^ 6
  | 8 => 930036 / 10 ^ 6
  | 9 => 18896 / 10 ^ 6
  | 10 => -859591 / 10 ^ 6
  | 11 => -913722 / 10 ^ 6
  | 12 => -279866 / 10 ^ 6
  | 13 => 493912 / 10 ^ 6
  | 14 => 951029 / 10 ^ 6
  | 15 => 928949 / 10 ^ 6
  | 16 => 521271 / 10 ^ 6
  | _ => 0

private lemma cpow_neg_s_approx_all (n : ℕ) (hn2 : 2 ≤ n) (hn16 : n ≤ 16) :
    let s : ℂ := 1 + 1 / 10000 + 10 * I
    ‖(n : ℂ) ^ (-s) - ((cApprox n : ℂ) - (sApprox n : ℂ) * I) / (n : ℂ)‖ ≤
      (2 / 1000 : ℝ) / (n : ℝ) := by
  have h2 := Real.log_two_near_10
  have h3 := Real.log_three_near_10
  have h5 := Real.log_five_near_10
  have h7 := log_seven_near
  have h11 := log_eleven_near
  have h13 := log_thirteen_near
  rw [abs_le] at h2 h3 h5 h7 h11 h13
  rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
      n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact norm_natCast_cpow_neg_s_sub_le (n := 2) (by decide) (by decide)
      (L := 693147 / 10 ^ 6) (abs_le.mpr ⟨by linarith, by linarith⟩) (m := 9) (by decide)
      (by norm_num) (by dsimp [ratOctant, cApprox]; norm_num)
      (by dsimp [ratOctant, sApprox]; norm_num)
  · exact norm_natCast_cpow_neg_s_sub_le (n := 3) (by decide) (by decide)
      (L := 1098612 / 10 ^ 6) (abs_le.mpr ⟨by linarith, by linarith⟩) (m := 14) (by decide)
      (by norm_num) (by dsimp [ratOctant, cApprox]; norm_num)
      (by dsimp [ratOctant, sApprox]; norm_num)
  · refine norm_natCast_cpow_neg_s_sub_le (n := 4) (by decide) (by decide)
      (L := 1386294 / 10 ^ 6) ?_ (m := 18) (by decide)
      (by norm_num) (by dsimp [ratOctant, cApprox]; norm_num)
      (by dsimp [ratOctant, sApprox]; norm_num)
    rw [show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num; rw [abs_le]
    constructor <;> linarith
  · exact norm_natCast_cpow_neg_s_sub_le (n := 5) (by decide) (by decide)
      (L := 1609438 / 10 ^ 6) (abs_le.mpr ⟨by linarith, by linarith⟩) (m := 20) (by decide)
      (by norm_num) (by dsimp [ratOctant, cApprox]; norm_num)
      (by dsimp [ratOctant, sApprox]; norm_num)
  · refine norm_natCast_cpow_neg_s_sub_le (n := 6) (by decide) (by decide)
      (L := 1791759 / 10 ^ 6) ?_ (m := 23) (by decide)
      (by norm_num) (by dsimp [ratOctant, cApprox]; norm_num)
      (by dsimp [ratOctant, sApprox]; norm_num)
    rw [show ((6 : ℕ) : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num), abs_le]
    constructor <;> linarith
  · exact norm_natCast_cpow_neg_s_sub_le (n := 7) (by decide) (by decide)
      (L := 1945910 / 10 ^ 6) (abs_le.mpr ⟨by linarith, by linarith⟩) (m := 25) (by decide)
      (by norm_num) (by dsimp [ratOctant, cApprox]; norm_num)
      (by dsimp [ratOctant, sApprox]; norm_num)
  · refine norm_natCast_cpow_neg_s_sub_le (n := 8) (by decide) (by decide)
      (L := 2079442 / 10 ^ 6) ?_ (m := 26) (by decide)
      (by norm_num) (by dsimp [ratOctant, cApprox]; norm_num)
      (by dsimp [ratOctant, sApprox]; norm_num)
    rw [show ((8 : ℕ) : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; norm_num; rw [abs_le]
    constructor <;> linarith
  · refine norm_natCast_cpow_neg_s_sub_le (n := 9) (by decide) (by decide)
      (L := 2197225 / 10 ^ 6) ?_ (m := 28) (by decide)
      (by norm_num) (by dsimp [ratOctant, cApprox]; norm_num)
      (by dsimp [ratOctant, sApprox]; norm_num)
    rw [show ((9 : ℕ) : ℝ) = (3 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num; rw [abs_le]
    constructor <;> linarith
  · refine norm_natCast_cpow_neg_s_sub_le (n := 10) (by decide) (by decide)
      (L := 2302585 / 10 ^ 6) ?_ (m := 29) (by decide)
      (by norm_num) (by dsimp [ratOctant, cApprox]; norm_num)
      (by dsimp [ratOctant, sApprox]; norm_num)
    rw [show ((10 : ℕ) : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), abs_le]
    constructor <;> linarith
  · exact norm_natCast_cpow_neg_s_sub_le (n := 11) (by decide) (by decide)
      (L := 2397895 / 10 ^ 6) (abs_le.mpr ⟨by linarith, by linarith⟩) (m := 31) (by decide)
      (by norm_num) (by dsimp [ratOctant, cApprox]; norm_num)
      (by dsimp [ratOctant, sApprox]; norm_num)
  · refine norm_natCast_cpow_neg_s_sub_le (n := 12) (by decide) (by decide)
      (L := 2484907 / 10 ^ 6) ?_ (m := 32) (by decide)
      (by norm_num) (by dsimp [ratOctant, cApprox]; norm_num)
      (by dsimp [ratOctant, sApprox]; norm_num)
    rw [show ((12 : ℕ) : ℝ) = (2 : ℝ) ^ 2 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num; rw [abs_le]; constructor <;> linarith
  · exact norm_natCast_cpow_neg_s_sub_le (n := 13) (by decide) (by decide)
      (L := 2564949 / 10 ^ 6) (abs_le.mpr ⟨by linarith, by linarith⟩) (m := 33) (by decide)
      (by norm_num) (by dsimp [ratOctant, cApprox]; norm_num)
      (by dsimp [ratOctant, sApprox]; norm_num)
  · refine norm_natCast_cpow_neg_s_sub_le (n := 14) (by decide) (by decide)
      (L := 2639057 / 10 ^ 6) ?_ (m := 34) (by decide)
      (by norm_num) (by dsimp [ratOctant, cApprox]; norm_num)
      (by dsimp [ratOctant, sApprox]; norm_num)
    rw [show ((14 : ℕ) : ℝ) = 2 * 7 by norm_num, Real.log_mul (by norm_num) (by norm_num), abs_le]
    constructor <;> linarith
  · refine norm_natCast_cpow_neg_s_sub_le (n := 15) (by decide) (by decide)
      (L := 2708050 / 10 ^ 6) ?_ (m := 34) (by decide)
      (by norm_num) (by dsimp [ratOctant, cApprox]; norm_num)
      (by dsimp [ratOctant, sApprox]; norm_num)
    rw [show ((15 : ℕ) : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num), abs_le]
    constructor <;> linarith
  · refine norm_natCast_cpow_neg_s_sub_le (n := 16) (by decide) (by decide)
      (L := 2772589 / 10 ^ 6) ?_ (m := 35) (by decide)
      (by norm_num) (by dsimp [ratOctant, cApprox]; norm_num)
      (by dsimp [ratOctant, sApprox]; norm_num)
    rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ 4 by norm_num, Real.log_pow]; norm_num; rw [abs_le]
    constructor <;> linarith

private lemma norm_pow_sub_linear_le {z w : ℂ} {M R : ℝ} (hM : 0 ≤ M) (hz : ‖z‖ ≤ M)
    (hw : ‖w‖ ≤ M) (hzw : ‖z - w‖ ≤ R) (n : ℕ) :
    ‖z ^ n - w ^ n - (n : ℂ) * w ^ (n - 1) * (z - w)‖ ≤
      ((n * (n - 1) : ℕ) : ℝ) / 2 * M ^ (n - 2) * R ^ 2 := by
  induction n with
  | zero => simp
  | succ n =>
    rcases n with _ | m
    · simp
    · change ‖z ^ (m + 2) - w ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * w ^ (m + 1) * (z - w)‖ ≤
          (((m + 2) * (m + 1) : ℕ) : ℝ) / 2 * M ^ m * R ^ 2
      have hid : z ^ (m + 2) - w ^ (m + 2) - ((m + 2 : ℕ) : ℂ) * w ^ (m + 1) * (z - w) =
          (z - w) * ∑ j ∈ Finset.range (m + 2), (z ^ j - w ^ j) * w ^ (m + 1 - j) := by
        have hgeom : z ^ (m + 2) - w ^ (m + 2) =
            (∑ j ∈ Finset.range (m + 2), z ^ j * w ^ (m + 1 - j)) * (z - w) := by
          simpa using (geom_sum₂_mul z w (m + 2)).symm
        have hsum_eq : ((m + 2 : ℕ) : ℂ) * w ^ (m + 1) =
            ∑ _j ∈ Finset.range (m + 2), w ^ (m + 1) := by simp
        rw [hgeom, hsum_eq, ← sub_mul, mul_comm _ (z - w), ← Finset.sum_sub_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hpow : w ^ j * w ^ (m + 1 - j) = w ^ (m + 1) := by
          rw [← pow_add, Nat.add_sub_cancel' hj_le]
        rw [← hpow]; ring
      have hsub_pow : ∀ j : ℕ, ‖z ^ j - w ^ j‖ ≤ (j : ℝ) * M ^ (j - 1) * R := fun j ↦ by
        rcases j with _ | j
        · simp
        · rw [← geom_sum₂_mul z w (j + 1), norm_mul]
          refine mul_le_mul ?_ hzw (norm_nonneg _) (by positivity)
          have hterm : ∀ k ∈ Finset.range (j + 1),
              ‖z ^ k * w ^ (j + 1 - 1 - k)‖ ≤ M ^ j := fun k hk ↦ by
            have hk_le : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [Nat.add_sub_cancel, norm_mul, norm_pow, norm_pow]
            calc ‖z‖ ^ k * ‖w‖ ^ (j - k) ≤ M ^ k * M ^ (j - k) :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz k)
                    (pow_le_pow_left₀ (norm_nonneg w) hw (j - k)) (by positivity) (by positivity)
              _ = M ^ (k + (j - k)) := (pow_add M k (j - k)).symm
              _ = M ^ j := by rw [Nat.add_sub_cancel' hk_le]
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.add_sub_cancel]
          push_cast; rfl
      rw [hid, norm_mul]
      have hsum_le : ‖∑ j ∈ Finset.range (m + 2), (z ^ j - w ^ j) * w ^ (m + 1 - j)‖ ≤
          ∑ j ∈ Finset.range (m + 2), (j : ℝ) * M ^ m * R := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
        have hj_le : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rcases j with _ | j
        · simp
        · rw [norm_mul, norm_pow, Nat.succ_sub_succ_eq_sub]
          calc ‖z ^ (j + 1) - w ^ (j + 1)‖ * ‖w‖ ^ (m - j)
            _ ≤ ((j + 1 : ℕ) : ℝ) * M ^ j * R * M ^ (m - j) :=
                mul_le_mul (by simpa using hsub_pow (j + 1))
                  (pow_le_pow_left₀ (norm_nonneg w) hw (m - j)) (by positivity)
                  (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM j))
                    (by linarith [norm_nonneg (z - w)]))
            _ = ((j + 1 : ℕ) : ℝ) * (M ^ j * M ^ (m - j)) * R := by push_cast; ring
            _ = ((j + 1 : ℕ) : ℝ) * M ^ m * R := by
                rw [← pow_add, Nat.add_sub_cancel' (by omega : j ≤ m)]
      have htri : ∑ j ∈ Finset.range (m + 2), (j : ℝ) =
          (((m + 2) * (m + 1) : ℕ) : ℝ) / 2 := by
        have hnat : 2 * ∑ j ∈ Finset.range (m + 2), j = (m + 2) * (m + 1) := by
          simpa [Nat.add_sub_cancel, mul_comm] using Finset.sum_range_id_mul_two (m + 2)
        have hcast : (((2 * ∑ j ∈ Finset.range (m + 2), j : ℕ) : ℝ)) =
            (((m + 2) * (m + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hcast ⊢
        linarith
      calc ‖z - w‖ * ‖∑ j ∈ Finset.range (m + 2), (z ^ j - w ^ j) * w ^ (m + 1 - j)‖
        _ ≤ R * ((∑ j ∈ Finset.range (m + 2), (j : ℝ)) * M ^ m * R) := by
            refine mul_le_mul hzw (hsum_le.trans_eq ?_) (norm_nonneg _)
              (by linarith [norm_nonneg (z - w)])
            rw [← Finset.sum_mul, ← Finset.sum_mul]
        _ = (((m + 2) * (m + 1) : ℕ) : ℝ) / 2 * M ^ m * R ^ 2 := by rw [htri]; ring

private lemma sum_Icc_two_sixteen {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∑ n ∈ Finset.Icc 2 16, f n =
      f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 +
        f 14 + f 15 + f 16 := by
  have h : Finset.Icc 2 16 =
      (Finset.range 15).map ⟨fun k ↦ k + 2, fun _ _ hk ↦ by dsimp at hk; omega⟩ := by
    decide
  rw [h, Finset.sum_map]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  abel

private lemma norm_cApprox_sub_sApprox_le (n : ℕ) (hn2 : 2 ≤ n) (hn16 : n ≤ 16) :
    ‖(cApprox n : ℂ) - (sApprox n : ℂ) * I‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨
      n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [cApprox, sApprox]

private noncomputable def wApprox (n : ℕ) : ℂ :=
  match n with
  | 0 => 1
  | 1 => (-120000 / 10 ^ 6 : ℂ) + (773000 / 10 ^ 6 : ℂ) * I
  | 2 => (-583129 / 10 ^ 6 : ℂ) + (-185520 / 10 ^ 6 : ℂ) * I
  | 3 => (213382 / 10 ^ 6 : ℂ) + (-428496 / 10 ^ 6 : ℂ) * I
  | 4 => (305622 / 10 ^ 6 : ℂ) + (216364 / 10 ^ 6 : ℂ) * I
  | 5 => (-203924 / 10 ^ 6 : ℂ) + (210282 / 10 ^ 6 : ℂ) * I
  | 6 => (-138077 / 10 ^ 6 : ℂ) + (-182867 / 10 ^ 6 : ℂ) * I
  | 7 => (157926 / 10 ^ 6 : ℂ) + (-84789 / 10 ^ 6 : ℂ) * I
  | 8 => (46591 / 10 ^ 6 : ℂ) + (132251 / 10 ^ 6 : ℂ) * I
  | 9 => (-107821 / 10 ^ 6 : ℂ) + (20145 / 10 ^ 6 : ℂ) * I
  | 10 => (-2633 / 10 ^ 6 : ℂ) + (-85763 / 10 ^ 6 : ℂ) * I
  | 11 => (66611 / 10 ^ 6 : ℂ) + (8256 / 10 ^ 6 : ℂ) * I
  | 12 => (-14375 / 10 ^ 6 : ℂ) + (50500 / 10 ^ 6 : ℂ) * I
  | 13 => (-37311 / 10 ^ 6 : ℂ) + (-17172 / 10 ^ 6 : ℂ) * I
  | 14 => (17751 / 10 ^ 6 : ℂ) + (-26781 / 10 ^ 6 : ℂ) * I
  | 15 => (18571 / 10 ^ 6 : ℂ) + (16935 / 10 ^ 6 : ℂ) * I
  | 16 => (-15320 / 10 ^ 6 : ℂ) + (12323 / 10 ^ 6 : ℂ) * I
  | _ => 0

private lemma wApprox_step {w₀ : ℂ} (hw₀ : ‖w₀‖ ≤ 783 / 1000) {n : ℕ}
    (hn : ‖w₀ ^ n - wApprox n‖ ≤ 5 / 10 ^ 6)
    (hsq : Complex.normSq (wApprox n * w₀ - wApprox (n + 1)) ≤ (1 / 10 ^ 6 : ℝ) ^ 2) :
    ‖w₀ ^ (n + 1) - wApprox (n + 1)‖ ≤ 5 / 10 ^ 6 := by
  have hstep : ‖wApprox n * w₀ - wApprox (n + 1)‖ ≤ 1 / 10 ^ 6 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rwa [Complex.sq_norm]
  have hsplit : w₀ ^ (n + 1) - wApprox (n + 1) =
      (w₀ ^ n - wApprox n) * w₀ + (wApprox n * w₀ - wApprox (n + 1)) := by
    rw [pow_succ]; ring
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  calc ‖w₀ ^ n - wApprox n‖ * ‖w₀‖ + ‖wApprox n * w₀ - wApprox (n + 1)‖
    _ ≤ (5 / 10 ^ 6) * (783 / 1000) + 1 / 10 ^ 6 :=
        add_le_add (mul_le_mul hn hw₀ (norm_nonneg _) (by positivity)) hstep
    _ ≤ 5 / 10 ^ 6 := by norm_num

private lemma norm_w₀_pow_sub_wApprox (n : ℕ) (hn : n ≤ 16) :
    ‖(-12 / 100 + (773 / 1000 : ℂ) * I) ^ n - wApprox n‖ ≤ 5 / 10 ^ 6 := by
  set w₀ : ℂ := -12 / 100 + (773 / 1000 : ℂ) * I
  have hw₀ : ‖w₀‖ ≤ 783 / 1000 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Complex.sq_norm]; dsimp [w₀]; norm_num [Complex.normSq_apply]
  have hw0 : ‖w₀ ^ 0 - wApprox 0‖ ≤ 5 / 10 ^ 6 := by norm_num [wApprox]
  have hw1 := wApprox_step hw₀ hw0 (by dsimp [wApprox, w₀]; norm_num [Complex.normSq_apply])
  have hw2 := wApprox_step hw₀ hw1 (by dsimp [wApprox, w₀]; norm_num [Complex.normSq_apply])
  have hw3 := wApprox_step hw₀ hw2 (by dsimp [wApprox, w₀]; norm_num [Complex.normSq_apply])
  have hw4 := wApprox_step hw₀ hw3 (by dsimp [wApprox, w₀]; norm_num [Complex.normSq_apply])
  have hw5 := wApprox_step hw₀ hw4 (by dsimp [wApprox, w₀]; norm_num [Complex.normSq_apply])
  have hw6 := wApprox_step hw₀ hw5 (by dsimp [wApprox, w₀]; norm_num [Complex.normSq_apply])
  have hw7 := wApprox_step hw₀ hw6 (by dsimp [wApprox, w₀]; norm_num [Complex.normSq_apply])
  have hw8 := wApprox_step hw₀ hw7 (by dsimp [wApprox, w₀]; norm_num [Complex.normSq_apply])
  have hw9 := wApprox_step hw₀ hw8 (by dsimp [wApprox, w₀]; norm_num [Complex.normSq_apply])
  have hw10 := wApprox_step hw₀ hw9 (by dsimp [wApprox, w₀]; norm_num [Complex.normSq_apply])
  have hw11 := wApprox_step hw₀ hw10 (by dsimp [wApprox, w₀]; norm_num [Complex.normSq_apply])
  have hw12 := wApprox_step hw₀ hw11 (by dsimp [wApprox, w₀]; norm_num [Complex.normSq_apply])
  have hw13 := wApprox_step hw₀ hw12 (by dsimp [wApprox, w₀]; norm_num [Complex.normSq_apply])
  have hw14 := wApprox_step hw₀ hw13 (by dsimp [wApprox, w₀]; norm_num [Complex.normSq_apply])
  have hw15 := wApprox_step hw₀ hw14 (by dsimp [wApprox, w₀]; norm_num [Complex.normSq_apply])
  have hw16 := wApprox_step hw₀ hw15 (by dsimp [wApprox, w₀]; norm_num [Complex.normSq_apply])
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
      n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
  · exact hw0
  · exact hw1
  · exact hw2
  · exact hw3
  · exact hw4
  · exact hw5
  · exact hw6
  · exact hw7
  · exact hw8
  · exact hw9
  · exact hw10
  · exact hw11
  · exact hw12
  · exact hw13
  · exact hw14
  · exact hw15
  · exact hw16

/-- Counterexample to `cor:reconstruct-zeta` (L1128–1134): there exist `q, s : ℂ` with
`1 < ‖q‖` and `1 < s.re` where the denominator `Complex.polylog s (1 / q) - q⁻¹` vanishes,
proved via Rouché's theorem around `w₀ = -0.12 + 0.773 i` at `s = 1 + 10⁻⁴ + 10 i`. -/
theorem cor_reconstruct_zeta_complex_root :
    ∃ q s : ℂ, 1 < ‖q‖ ∧ 1 < s.re ∧ Complex.polylog s (1 / q) - q⁻¹ = 0 := by
  let s : ℂ := 1 + 1 / 10000 + 10 * I
  let w₀ : ℂ := -12 / 100 + (773 / 1000 : ℂ) * I
  let R : ℝ := 1 / 100
  let r₀ : ℝ := 783 / 1000
  let r₁ : ℝ := 793 / 1000
  have hw₀_norm : ‖w₀‖ ≤ r₀ := by
    have hsq : ‖w₀‖ ^ 2 = (-12 / 100 : ℝ) ^ 2 + (773 / 1000 : ℝ) ^ 2 := by
      rw [Complex.sq_norm]; dsimp [w₀]; norm_num [Complex.normSq_apply]
    have hle : ‖w₀‖ ^ 2 ≤ r₀ ^ 2 := by rw [hsq]; dsimp [r₀]; norm_num
    exact le_of_sq_le_sq hle (by positivity [r₀])
  have hr₁_lt1 : r₁ < 1 := by norm_num [r₁]
  have hs_re : 1 < s.re := by simp [s]
  have hnorm_lt1 : ∀ z ∈ Metric.closedBall w₀ R, ‖z‖ ≤ r₁ := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 : ‖z‖ ≤ ‖w₀‖ + ‖z - w₀‖ := by simpa using norm_add_le w₀ (z - w₀)
    dsimp [r₁, r₀, R] at *; linarith
  have hnorm_pos : ∀ z ∈ Metric.closedBall w₀ R, 0 < ‖z‖ := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hsq : (77 / 100 : ℝ) ^ 2 ≤ ‖w₀‖ ^ 2 := by
      rw [Complex.sq_norm]; dsimp [w₀]; norm_num [Complex.normSq_apply]
    have hw_lb : (77 / 100 : ℝ) ≤ ‖w₀‖ := le_of_sq_le_sq hsq (norm_nonneg _)
    have h1 : ‖w₀‖ - ‖z - w₀‖ ≤ ‖z‖ := by simpa [norm_sub_rev] using norm_sub_norm_le w₀ (w₀ - z)
    dsimp [R] at *; linarith
  have hpoly_an : AnalyticOnNhd ℂ (fun z ↦ Complex.polylog s z - z) (Metric.closedBall w₀ R) := by
    intro z hz
    have hz1 : ‖z‖ < 1 := (hnorm_lt1 z hz).trans_lt hr₁_lt1
    have hz0 : z ≠ 0 := norm_pos_iff.mp (hnorm_pos z hz)
    have hU : IsOpen ({w : ℂ | ‖w‖ < 1 ∧ w ≠ 0}) :=
      isOpen_lt continuous_norm continuous_const |>.inter isOpen_ne
    have hdiff : DifferentiableOn ℂ (fun w ↦ Complex.polylog s w - w)
        {w : ℂ | ‖w‖ < 1 ∧ w ≠ 0} := fun w hw ↦
      ((Complex.hasDerivAt_polylog s hw.1 hw.2).sub
        (hasDerivAt_id w)).differentiableAt.differentiableWithinAt
    exact (hdiff.analyticOnNhd hU z ⟨hz1, hz0⟩)
  let A : ℂ := -7229 / 10000 - (1441 / 2000 : ℂ) * I
  let L : ℂ → ℂ := fun z ↦ A * (z - w₀)
  let g : ℂ → ℂ := fun z ↦ (Complex.polylog s z - z) - L z
  have hL_an : AnalyticOnNhd ℂ L (Metric.closedBall w₀ R) :=
    analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const)
  have hg_an : AnalyticOnNhd ℂ g (Metric.closedBall w₀ R) := hpoly_an.sub hL_an
  let cPoly : ℕ → ℂ := fun n ↦ ((cApprox n : ℂ) - (sApprox n : ℂ) * I) / (n : ℂ)
  let P_ap : ℂ := ∑ n ∈ Finset.Icc (2 : ℕ) 16, w₀ ^ n * cPoly n
  let dP_ap : ℂ := ∑ n ∈ Finset.Icc (2 : ℕ) 16, (n : ℂ) * w₀ ^ (n - 1) * cPoly n
  let P_ap' : ℂ := ∑ n ∈ Finset.Icc (2 : ℕ) 16, wApprox n * cPoly n
  let dP_ap' : ℂ := ∑ n ∈ Finset.Icc (2 : ℕ) 16, (n : ℂ) * wApprox (n - 1) * cPoly n
  have hP_norm : ‖P_ap‖ ≤ 119 / 10 ^ 5 := by
    have hP_ap'_norm : ‖P_ap'‖ ≤ 111 / 10 ^ 5 := by
      have hsq : ‖P_ap'‖ ^ 2 ≤ (111 / 10 ^ 5 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [P_ap', wApprox, cPoly, cApprox, sApprox]
        rw [sum_Icc_two_sixteen]
        norm_num
      exact le_of_sq_le_sq hsq (by positivity)
    have hdiff : ‖P_ap - P_ap'‖ ≤ 8 / 10 ^ 5 := by
      dsimp only [P_ap, P_ap']
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ n ∈ Finset.Icc (2 : ℕ) 16,
          ‖w₀ ^ n * cPoly n - wApprox n * cPoly n‖ ≤ 5 / 10 ^ 6 := fun n hn ↦ by
        rw [Finset.mem_Icc] at hn
        rw [← sub_mul, norm_mul]
        have hc : ‖cPoly n‖ ≤ 1 := by
          dsimp only [cPoly]
          rw [norm_div, Complex.norm_natCast, div_le_one (Nat.cast_pos.mpr (by omega))]
          have hnum := norm_cApprox_sub_sApprox_le n hn.1 hn.2
          have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
          linarith
        calc ‖w₀ ^ n - wApprox n‖ * ‖cPoly n‖
          _ ≤ (5 / 10 ^ 6) * 1 := mul_le_mul (norm_w₀_pow_sub_wApprox n hn.2) hc
              (norm_nonneg _) (by positivity)
          _ = 5 / 10 ^ 6 := mul_one _
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [sum_Icc_two_sixteen]; norm_num
    have h1 := norm_add_le (P_ap - P_ap') P_ap'
    rw [sub_add_cancel] at h1
    linarith
  have hdP_sub_A : ‖dP_ap - A‖ ≤ 25 / 10 ^ 5 := by
    have hdP_ap'_sub_A : ‖dP_ap' - A‖ ≤ 1 / 10 ^ 4 := by
      have hsq : ‖dP_ap' - A‖ ^ 2 ≤ (1 / 10 ^ 4 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        dsimp only [dP_ap', wApprox, cPoly, cApprox, sApprox, A]
        rw [sum_Icc_two_sixteen]
        norm_num
      exact le_of_sq_le_sq hsq (by positivity)
    have hdiff : ‖dP_ap - dP_ap'‖ ≤ 15 / 10 ^ 5 := by
      dsimp only [dP_ap, dP_ap']
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ n ∈ Finset.Icc (2 : ℕ) 16,
          ‖(n : ℂ) * w₀ ^ (n - 1) * cPoly n - (n : ℂ) * wApprox (n - 1) * cPoly n‖ ≤
            10 / 10 ^ 6 := fun n hn ↦ by
        rw [Finset.mem_Icc] at hn
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have heq : (n : ℂ) * w₀ ^ (n - 1) * cPoly n - (n : ℂ) * wApprox (n - 1) * cPoly n =
            (w₀ ^ (n - 1) - wApprox (n - 1)) * ((cApprox n : ℂ) - (sApprox n : ℂ) * I) := by
          dsimp only [cPoly]
          rw [mul_comm (n : ℂ), mul_assoc, mul_div_cancel₀ _ hn0,
            mul_comm (n : ℂ), mul_assoc, mul_div_cancel₀ _ hn0, sub_mul]
        rw [heq, norm_mul]
        calc ‖w₀ ^ (n - 1) - wApprox (n - 1)‖ * ‖(cApprox n : ℂ) - (sApprox n : ℂ) * I‖
          _ ≤ (5 / 10 ^ 6) * 2 := mul_le_mul (norm_w₀_pow_sub_wApprox (n - 1) (by omega))
              (norm_cApprox_sub_sApprox_le n hn.1 hn.2) (norm_nonneg _) (by positivity)
          _ = 10 / 10 ^ 6 := by norm_num
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [sum_Icc_two_sixteen]; norm_num
    have h1 := norm_add_le (dP_ap - dP_ap') (dP_ap' - A)
    rw [show (dP_ap - dP_ap') + (dP_ap' - A) = dP_ap - A by ring] at h1
    linarith
  have hs_cpow_norm : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ ‖(n : ℂ) ^ s‖ := fun n hn ↦ by
    rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simpa [s] using Real.rpow_le_rpow_of_exponent_le h1 hs_re.le
  have hstrict : ∀ z ∈ Metric.sphere w₀ R, ‖g z‖ < ‖L z‖ := by
    intro z hz
    have hz_cb : z ∈ Metric.closedBall w₀ R := Metric.sphere_subset_closedBall hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hz_r1 : ‖z‖ ≤ r₁ := hnorm_lt1 z hz_cb
    have hz_lt1 : ‖z‖ < 1 := hz_r1.trans_lt hr₁_lt1
    have hL_lb : 1020 / 10 ^ 5 ≤ ‖L z‖ := by
      have hA_lb : (102 / 100 : ℝ) ≤ ‖A‖ := by
        have hsq : (102 / 100 : ℝ) ^ 2 ≤ ‖A‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [A]; norm_num
        exact le_of_sq_le_sq hsq (norm_nonneg _)
      dsimp [L]; rw [norm_mul, hz]; dsimp [R]; linarith
    have hseries : Complex.polylog s z - z =
        (∑ n ∈ Finset.Icc (2 : ℕ) 16, z ^ n / (n : ℂ) ^ s) +
          ∑' k : ℕ, z ^ (k + 17) / ((k + 17 : ℕ) : ℂ) ^ s := by
      have hs_poly := Complex.summable_polylog_term s hz_lt1
      rw [Complex.polylog_def, ← hs_poly.sum_add_tsum_nat_add 16, Finset.sum_range_succ',
        show z ^ (0 + 1) / ((0 : ℕ) + 1 : ℂ) ^ s = z by simp]
      have hfin : ∑ x ∈ Finset.range 15, z ^ (x + 1 + 1) / (((x + 1 : ℕ) : ℂ) + 1) ^ s =
          ∑ n ∈ Finset.Icc (2 : ℕ) 16, z ^ n / (n : ℂ) ^ s := by
        rw [sum_Icc_two_sixteen]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        push_cast; ring
      have htsum : ∑' k : ℕ, z ^ (k + 16 + 1) / (((k + 16 : ℕ) : ℂ) + 1) ^ s =
          ∑' k : ℕ, z ^ (k + 17) / ((k + 17 : ℕ) : ℂ) ^ s :=
        tsum_congr fun k ↦ by
          have hk1 : k + 16 + 1 = k + 17 := by omega
          have hk2 : (((k + 16 : ℕ) : ℂ) + 1) = ((k + 17 : ℕ) : ℂ) := by push_cast; ring
          rw [hk1, hk2]
      rw [hfin, htsum]; ring
    have htail_bd : ‖∑' k : ℕ, z ^ (k + 17) / ((k + 17 : ℕ) : ℂ) ^ s‖ ≤ 555 / 10 ^ 5 := by
      have hsum_tail : Summable (fun k : ℕ ↦ z ^ (k + 17) / ((k + 17 : ℕ) : ℂ) ^ s) := by
        refine ((summable_nat_add_iff 16).mpr (Complex.summable_polylog_term s hz_lt1)).congr
          fun k ↦ ?_
        have hk1 : k + 16 + 1 = k + 17 := by omega
        have hk2 : (((k + 16 : ℕ) : ℂ) + 1) = ((k + 17 : ℕ) : ℂ) := by push_cast; ring
        rw [hk1, hk2]
      have hdom : ∀ k : ℕ, ‖z ^ (k + 17) / ((k + 17 : ℕ) : ℂ) ^ s‖ ≤
          (r₁ ^ 17 / 17) * r₁ ^ k := fun k ↦ by
        rw [norm_div, norm_pow]
        have hk_ge : (17 : ℝ) ≤ ‖((k + 17 : ℕ) : ℂ) ^ s‖ :=
          le_trans (by norm_num) (hs_cpow_norm (k + 17) (by omega))
        calc ‖z‖ ^ (k + 17) / ‖((k + 17 : ℕ) : ℂ) ^ s‖
          _ ≤ r₁ ^ (k + 17) / 17 :=
              div_le_div₀ (by positivity [r₁])
                (pow_le_pow_left₀ (norm_nonneg z) hz_r1 _) (by norm_num) hk_ge
          _ = (r₁ ^ 17 / 17) * r₁ ^ k := by rw [pow_add]; ring
      have hg_sum : Summable (fun k : ℕ ↦ (r₁ ^ 17 / 17) * r₁ ^ k) :=
        (summable_geometric_of_lt_one (by norm_num [r₁]) hr₁_lt1).mul_left _
      refine (norm_tsum_le_tsum_norm hsum_tail.norm).trans
        ((hsum_tail.norm.tsum_le_tsum hdom hg_sum).trans ?_)
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num [r₁]) hr₁_lt1]
      dsimp [r₁]; norm_num
    let P : ℂ → ℂ := fun w ↦ ∑ n ∈ Finset.Icc (2 : ℕ) 16, w ^ n / (n : ℂ) ^ s
    let dP₀ : ℂ := ∑ n ∈ Finset.Icc (2 : ℕ) 16, (n : ℂ) * w₀ ^ (n - 1) / (n : ℂ) ^ s
    have hP₀_bd : ‖P w₀‖ ≤ 268 / 10 ^ 5 := by
      have hdiff : ‖P w₀ - P_ap‖ ≤ 149 / 10 ^ 5 := by
        dsimp [P, P_ap, cPoly]
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ n ∈ Finset.Icc (2 : ℕ) 16,
            ‖w₀ ^ n / (n : ℂ) ^ s -
              w₀ ^ n * (((cApprox n : ℂ) - (sApprox n : ℂ) * I) / (n : ℂ))‖ ≤
              (2 / 1000 : ℝ) * (r₀ ^ n / (n : ℝ)) := fun n hn ↦ by
          rw [Finset.mem_Icc] at hn
          rw [div_eq_mul_inv (w₀ ^ n), ← mul_sub, norm_mul, norm_pow]
          have hc := cpow_neg_s_approx_all n hn.1 hn.2
          dsimp only at hc
          have hinv : ((n : ℂ) ^ s)⁻¹ = (n : ℂ) ^ (-s) :=
            (Complex.cpow_neg (n : ℂ) s).symm
          rw [← hinv, div_eq_mul_inv] at hc
          calc ‖w₀‖ ^ n * ‖((n : ℂ) ^ s)⁻¹ - ((cApprox n : ℂ) - (sApprox n : ℂ) * I) * (n : ℂ)⁻¹‖
            _ ≤ r₀ ^ n * ((2 / 1000 : ℝ) / (n : ℝ)) :=
                mul_le_mul (pow_le_pow_left₀ (norm_nonneg w₀) hw₀_norm n) hc
                  (norm_nonneg _) (by positivity [r₀])
            _ = (2 / 1000 : ℝ) * (r₀ ^ n / (n : ℝ)) := by ring
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.mul_sum, sum_Icc_two_sixteen]
        dsimp [r₀]
        norm_num
      have h1 := norm_add_le (P w₀ - P_ap) P_ap
      rw [sub_add_cancel] at h1
      linarith
    have hdP₀_bd : ‖(dP₀ - A) * (z - w₀)‖ ≤ 10 / 10 ^ 5 := by
      have hdiff : ‖dP₀ - dP_ap‖ ≤ 89 / 10 ^ 4 := by
        dsimp [dP₀, dP_ap, cPoly]
        rw [← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ n ∈ Finset.Icc (2 : ℕ) 16,
            ‖(n : ℂ) * w₀ ^ (n - 1) / (n : ℂ) ^ s -
              (n : ℂ) * w₀ ^ (n - 1) * (((cApprox n : ℂ) - (sApprox n : ℂ) * I) / (n : ℂ))‖ ≤
              (2 / 1000 : ℝ) * r₀ ^ (n - 1) := fun n hn ↦ by
          rw [Finset.mem_Icc] at hn
          rw [div_eq_mul_inv ((n : ℂ) * w₀ ^ (n - 1)), ← mul_sub, norm_mul, norm_mul,
            Complex.norm_natCast, norm_pow]
          have hc := cpow_neg_s_approx_all n hn.1 hn.2
          dsimp only at hc
          have hinv : ((n : ℂ) ^ s)⁻¹ = (n : ℂ) ^ (-s) :=
            (Complex.cpow_neg (n : ℂ) s).symm
          rw [← hinv, div_eq_mul_inv] at hc
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          calc (n : ℝ) * ‖w₀‖ ^ (n - 1) *
                ‖((n : ℂ) ^ s)⁻¹ - ((cApprox n : ℂ) - (sApprox n : ℂ) * I) * (n : ℂ)⁻¹‖
            _ ≤ (n : ℝ) * r₀ ^ (n - 1) * ((2 / 1000 : ℝ) / (n : ℝ)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg w₀) hw₀_norm _) (Nat.cast_nonneg n)) hc
                  (norm_nonneg _) (by positivity [r₀])
            _ = (2 / 1000 : ℝ) * r₀ ^ (n - 1) := by field_simp [hn0]
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.mul_sum, sum_Icc_two_sixteen]
        dsimp [r₀]
        norm_num
      rw [norm_mul, hz]
      have h1 := norm_add_le (dP₀ - dP_ap) (dP_ap - A)
      rw [show (dP₀ - dP_ap) + (dP_ap - A) = dP₀ - A by ring] at h1
      dsimp [R]; linarith
    have hquad_bd : ‖P z - P w₀ - dP₀ * (z - w₀)‖ ≤ 105 / 10 ^ 5 := by
      have hid : P z - P w₀ - dP₀ * (z - w₀) =
          ∑ n ∈ Finset.Icc (2 : ℕ) 16, (z ^ n - w₀ ^ n - (n : ℂ) * w₀ ^ (n - 1) * (z - w₀)) /
            (n : ℂ) ^ s := by
        dsimp [P, dP₀]
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      rw [hid]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ n ∈ Finset.Icc (2 : ℕ) 16,
          ‖(z ^ n - w₀ ^ n - (n : ℂ) * w₀ ^ (n - 1) * (z - w₀)) / (n : ℂ) ^ s‖ ≤
            ((n - 1 : ℕ) : ℝ) / 2 * r₁ ^ (n - 2) * R ^ 2 := fun n hn ↦ by
        rw [Finset.mem_Icc] at hn
        rw [norm_div]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hpow_le := norm_pow_sub_linear_le (by positivity [r₁]) hz_r1
          (hw₀_norm.trans (by dsimp [r₀, r₁]; norm_num)) hz.le n
        have hnum : ((n * (n - 1) : ℕ) : ℝ) / 2 * r₁ ^ (n - 2) * R ^ 2 / (n : ℝ) =
            ((n - 1 : ℕ) : ℝ) / 2 * r₁ ^ (n - 2) * R ^ 2 := by
          rw [Nat.cast_mul]; field_simp [hn_pos.ne']
        calc ‖z ^ n - w₀ ^ n - (n : ℂ) * w₀ ^ (n - 1) * (z - w₀)‖ / ‖(n : ℂ) ^ s‖
          _ ≤ (((n * (n - 1) : ℕ) : ℝ) / 2 * r₁ ^ (n - 2) * R ^ 2) / (n : ℝ) :=
              div_le_div₀ (by dsimp only [r₁, R]; positivity) hpow_le hn_pos
                (hs_cpow_norm n (by omega))
          _ = ((n - 1 : ℕ) : ℝ) / 2 * r₁ ^ (n - 2) * R ^ 2 := hnum
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [sum_Icc_two_sixteen]
      dsimp [r₁, R]
      norm_num
    have hg_split : g z =
        P w₀ + (P z - P w₀ - dP₀ * (z - w₀)) + (dP₀ - A) * (z - w₀) +
          ∑' k : ℕ, z ^ (k + 17) / ((k + 17 : ℕ) : ℂ) ^ s := by
      dsimp [g, L, P]; rw [hseries]; ring
    have hg_bd : ‖g z‖ ≤ 938 / 10 ^ 5 := by
      rw [hg_split]
      refine (norm_add_le _ _).trans ?_
      refine add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add hP₀_bd hquad_bd)) hdP₀_bd)) htail_bd |>.trans (by norm_num)
    linarith
  have hL_zero : ∃ z ∈ Metric.ball w₀ R, L z = 0 := ⟨w₀, Metric.mem_ball_self (by norm_num [R]),
    by simp [L]⟩
  obtain ⟨w, hw_ball, hw_zero⟩ :=
    (TauCeti.rouche_add_exists_eq_zero_iff hL_an hg_an hstrict).mp hL_zero
  have hw_cb : w ∈ Metric.closedBall w₀ R := Metric.ball_subset_closedBall hw_ball
  have hw_pos : 0 < ‖w‖ := hnorm_pos w hw_cb
  have hw_lt1 : ‖w‖ < 1 := (hnorm_lt1 w hw_cb).trans_lt hr₁_lt1
  have hf_zero : Complex.polylog s w - w = 0 := by
    have heq : L w + g w = Complex.polylog s w - w := by dsimp [g]; ring
    rwa [heq] at hw_zero
  refine ⟨w⁻¹, s, ?_, hs_re, ?_⟩
  · rw [norm_inv]; exact one_lt_inv_iff₀.mpr ⟨hw_pos, hw_lt1⟩
  · simpa [one_div, inv_inv] using hf_zero

/-- Witness that `Complex.polylog s (1 / q) - q⁻¹` is not even real for real `q > 1` and
non-real `s` with `Re s > 1` (`q = 2, s = 2 + I`). -/
theorem cor_reconstruct_zeta_nonreal_ofReal :
    let q : ℝ := 2
    let s : ℂ := 2 + I
    1 < q ∧ 1 < s.re ∧ (Complex.polylog s (1 / (q : ℂ)) - (q : ℂ)⁻¹).im ≠ 0 := by
  intro q s
  refine ⟨by norm_num [q], by simp [s], ?_⟩
  have hqC : 1 < ‖(q : ℂ)‖ := by norm_num [q]
  rw [polylog_sub_inv_eq_tsum_add_two s hqC]
  have hs : Summable (fun n : ℕ ↦ (1 / (q : ℂ)) ^ (n + 2) / ((n + 2 : ℂ) ^ s)) := by
    have h := (summable_nat_add_iff 1).mpr
      (Complex.summable_polylog_term s (show ‖1 / (q : ℂ)‖ < 1 by norm_num [q]))
    exact h.congr fun n ↦ by push_cast; ring_nf
  rw [hs.tsum_eq_zero_add, Complex.add_im]
  have h0_eq : ((1 / (q : ℂ)) ^ (0 + 2) / (((0 : ℕ) : ℂ) + 2) ^ s).im =
      ((1 / (q : ℂ)) ^ 2 / ((2 : ℂ) ^ s)).im := by norm_num
  have htsum_eq :
      (∑' b : ℕ, (1 / (q : ℂ)) ^ (b + 1 + 2) / (((b + 1 : ℕ) : ℂ) + 2) ^ s).im =
        (∑' n : ℕ, (1 / (q : ℂ)) ^ (n + 3) / ((n + 3 : ℂ) ^ s)).im :=
    congrArg Complex.im (tsum_congr fun n ↦ by push_cast; ring_nf)
  rw [h0_eq, htsum_eq]
  have hmain : ((1 / (q : ℂ)) ^ 2 / ((2 : ℂ) ^ s)).im ≤ -(1 / 26 : ℝ) := by
    have h2s : (1 / (q : ℂ)) ^ 2 / ((2 : ℂ) ^ s) =
        ((1 / 16 : ℝ) : ℂ) * Complex.exp (-((Real.log 2 : ℝ) : ℂ) * I) := by
      have h20 : (2 : ℂ) ≠ 0 := by norm_num
      have hlog2 : Complex.log (2 : ℂ) = ((Real.log 2 : ℝ) : ℂ) := by simp
      rw [Complex.cpow_def_of_ne_zero h20, hlog2]
      have hexp : ((Real.log 2 : ℝ) : ℂ) * s =
          ((Real.log 2 * 2 : ℝ) : ℂ) + ((Real.log 2 : ℝ) : ℂ) * I := by
        dsimp [s]; push_cast; ring
      have hexp2 : Complex.exp ((Real.log 2 * 2 : ℝ) : ℂ) = 4 := by
        rw [← Complex.ofReal_exp, Real.exp_mul, Real.exp_log (by norm_num)]; norm_num
      rw [hexp, Complex.exp_add, hexp2, div_mul_eq_div_div, div_eq_mul_inv, ← Complex.exp_neg]
      dsimp [q]; norm_num
    rw [h2s, show -((Real.log 2 : ℝ) : ℂ) * I = ((-Real.log 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    have him_eq : (((1 / 16 : ℝ) : ℂ) * (((Real.cos (Real.log 2) : ℝ) : ℂ) +
        ((-Real.sin (Real.log 2) : ℝ) : ℂ) * I)).im = -(1 / 16 : ℝ) * Real.sin (Real.log 2) := by
      simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]
      norm_num
    rw [him_eq]
    have hlog_lo : (693 / 1000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_hi : Real.log 2 ≤ (694 / 1000 : ℝ) := by linarith [Real.log_two_lt_d9]
    have habs1 : |Real.log 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsb := (abs_le.mp (Real.sin_bound habs1)).1
    have hcube : (Real.log 2) ^ 3 ≤ (694 / 1000 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by linarith) hlog_hi 3
    have hpow5 : |Real.log 2| ^ 5 ≤ 1 := pow_le_one₀ (abs_nonneg _) habs1
    linarith
  have htail : |(∑' n : ℕ, (1 / (q : ℂ)) ^ (n + 3) / ((n + 3 : ℂ) ^ s)).im| ≤ 1 / 36 := by
    refine (Complex.abs_im_le_norm _).trans ?_
    have hsum_t : Summable (fun n : ℕ ↦ (1 / (q : ℂ)) ^ (n + 3) / ((n + 3 : ℂ) ^ s)) :=
      (summable_nat_add_iff 1).mpr hs |>.congr fun n ↦ by push_cast; ring_nf
    have hdom : ∀ n : ℕ, ‖(1 / (q : ℂ)) ^ (n + 3) / ((n + 3 : ℂ) ^ s)‖ ≤
        ((1 / 2 : ℝ) ^ 3 / 9) * (1 / 2 : ℝ) ^ n := fun n ↦ by
      rw [norm_div, norm_pow, show (1 / (q : ℂ)) = ((1 / 2 : ℝ) : ℂ) by dsimp [q]; norm_num,
        Complex.norm_real, Real.norm_of_nonneg (by norm_num),
        show (n + 3 : ℂ) = ((n + 3 : ℕ) : ℂ) by push_cast; rfl,
        Complex.norm_natCast_cpow_of_pos (by omega)]
      have hsre : s.re = 2 := by simp [s]
      have hn3 : (9 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) ^ s.re := by
        rw [hsre, Real.rpow_two]
        have h3 : (3 : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 3)
        nlinarith
      calc (1 / 2 : ℝ) ^ (n + 3) / ((n + 3 : ℕ) : ℝ) ^ s.re
        _ ≤ (1 / 2 : ℝ) ^ (n + 3) / 9 :=
            div_le_div_of_nonneg_left (by positivity) (by norm_num) hn3
        _ = ((1 / 2 : ℝ) ^ 3 / 9) * (1 / 2 : ℝ) ^ n := by rw [pow_add]; ring
    have hg : Summable (fun n : ℕ ↦ ((1 / 2 : ℝ) ^ 3 / 9) * (1 / 2 : ℝ) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    refine (norm_tsum_le_tsum_norm hsum_t.norm).trans
      ((hsum_t.norm.tsum_le_tsum hdom hg).trans ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have htail_hi := (abs_le.mp htail).2
  intro h0
  linarith

/-! ### 3. `lem:fsharp-growth-corrected` (L998, L1000, L1010) -/

private lemma fejerMass_two_lt_one_tenth : fejerMass 2 < 1 / 10 := by
  have hsum := summable_fejerMass_term (by norm_num : (1 : ℝ) < 2)
  rw [fejerMass_def, ← hsum.sum_add_tsum_nat_add 4]
  have hhead : ∑ i ∈ Finset.range 4,
      (if i < 2 then (0 : ℝ) else (2 : ℝ) ^ (-(i : ℝ)) / (i : ℝ) ^ 2) = 1 / 16 + 1 / 72 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
  have htail_sum : Summable (fun n : ℕ ↦ (2 : ℝ) ^ (-((n + 4 : ℕ) : ℝ)) / 16) :=
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_right
      (1 / 256 : ℝ)).congr fun n ↦ by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, pow_add]
      norm_num; ring
  have hterm : ∀ n : ℕ,
      (if n + 4 < 2 then (0 : ℝ) else
        (2 : ℝ) ^ (-((n + 4 : ℕ) : ℝ)) / ((n + 4 : ℕ) : ℝ) ^ 2) ≤
        (2 : ℝ) ^ (-((n + 4 : ℕ) : ℝ)) / 16 := fun n ↦ by
    rw [ite_eq_right_iff.mpr (by omega)]
    have hn4 : (16 : ℝ) ≤ ((n + 4 : ℕ) : ℝ) ^ 2 := by
      have : (4 : ℝ) ≤ ((n + 4 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ n + 4)
      nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hn4
  have htail_eq : (∑' n : ℕ, (2 : ℝ) ^ (-((n + 4 : ℕ) : ℝ)) / 16) = 1 / 128 := by
    have hgeom : (∑' n : ℕ, (1 / 2 : ℝ) ^ n * (1 / 256 : ℝ)) = 1 / 128 := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [← hgeom]
    refine tsum_congr fun n ↦ ?_
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, ← inv_pow, pow_add]
    norm_num; ring
  have htail_le : (∑' n : ℕ,
      if n + 4 < 2 then (0 : ℝ) else
        (2 : ℝ) ^ (-((n + 4 : ℕ) : ℝ)) / ((n + 4 : ℕ) : ℝ) ^ 2) ≤
      1 / 128 :=
    ((summable_nat_add_iff 4).mpr hsum |>.tsum_le_tsum hterm htail_sum).trans_eq htail_eq
  linarith

/-- Counterexample to the proof step L1010 of `lem:fsharp-growth-corrected`: at `q = 2, x = 2`,
`rawSumReal 2 2 ≥ 1/4 > 1/10 > fejerMass 2`. -/
theorem lem_fsharp_growth_proof_step_false :
    fejerMass 2 < 1 / 10 ∧ (1 / 10 : ℝ) < 1 / 4 ∧ 1 / 4 ≤ rawSumReal 2 2 := by
  have hraw : rawSumReal 2 2 = 1 / 4 := by
    have hC := ofReal_rawSumReal (by norm_num : (1 : ℝ) < 2) (2 : ℝ)
    have hfejer : fejerSum (2 : ℂ) (2 : ℂ) = 2 * ((2 : ℂ) ^ (-2 : ℂ)) := by
      have hdiv : ((2 : ℕ).divisors.filter fun d ↦ 2 ≤ d) = {2} := by decide
      have hfn := fejerSum_natCast (2 : ℂ) (n := 2) (by decide)
      rw [hdiv, Finset.sum_singleton, show ((2 : ℕ) : ℂ) = 2 by norm_num] at hfn
      rw [hfn]; ring
    rw [fejerSum_def] at hfejer
    have hrawC : rawSum (2 : ℂ) (2 : ℂ) = 1 / 4 := by
      have hmul : (2 : ℂ) * rawSum (2 : ℂ) (2 : ℂ) = 1 / 2 := by
        calc (2 : ℂ) * rawSum (2 : ℂ) (2 : ℂ)
          _ = ((2 : ℂ) - 1) * 2 * rawSum (2 : ℂ) (2 : ℂ) := by ring
          _ = 2 * (2 : ℂ) ^ (-2 : ℂ) := hfejer
          _ = 1 / 2 := by
              rw [show (-2 : ℂ) = -(2 : ℕ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
              norm_num
      have hdiv2 : rawSum (2 : ℂ) (2 : ℂ) = (1 / 2 : ℂ) / 2 :=
        eq_div_of_mul_eq (by norm_num) (by rw [mul_comm]; exact hmul)
      rw [hdiv2]; norm_num
    have hre := congrArg Complex.re hC
    rw [Complex.ofReal_re, show ((2 : ℝ) : ℂ) = (2 : ℂ) by rfl, hrawC] at hre
    norm_num at hre
    exact hre
  exact ⟨fejerMass_two_lt_one_tenth, by norm_num, hraw.ge⟩

/-- Counterexample to the inequality L998 of `lem:fsharp-growth-corrected`: at `q = 2, z = 6`,
`‖sharpIndicator (2 : ℂ) (6 : ℂ)‖ = 3 / 4`, strictly exceeding the stated `Σ(2)` upper bound. -/
theorem lem_fsharp_growth_inequality_false :
    let q : ℝ := 2
    let z : ℂ := 6
    (q - 1) * q * (fejerMass q * Real.cosh (2 * π * |z.im|) +
      q ^ (-z.re) * (1 + Real.log q * Real.cosh (2 * π * |z.im|) / (2 * π))) <
      ‖sharpIndicator (q : ℂ) z‖ ∧ ‖sharpIndicator (q : ℂ) z‖ = 3 / 4 := by
  intro q z
  have hval : sharpIndicator (2 : ℂ) (6 : ℂ) = 3 / 4 := by
    have hdiv : ((6 : ℕ).divisors.filter fun d ↦ 2 ≤ d ∧ d < 6) = {2, 3} := by decide
    have h1 := sharpIndicator_natCast (2 : ℂ) 6
    have h2 := primeIndicator_natCast (2 : ℂ) (n := 6) (by decide)
    rw [hdiv, Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)] at h2
    rw [show ((6 : ℕ) : ℂ) = (6 : ℂ) by norm_num] at h1 h2
    rw [h1, h2]
    simp only [Complex.cpow_neg, Complex.cpow_natCast]
    norm_num
  have hnorm : ‖sharpIndicator (q : ℂ) z‖ = 3 / 4 := by
    dsimp only [q, z]; push_cast; rw [hval]; norm_num
  refine ⟨?_, hnorm⟩
  have him : z.im = 0 := by simp [z]
  have hre : z.re = 6 := by simp [z]
  have hmass : fejerMass 2 < 1 / 10 := fejerMass_two_lt_one_tenth
  have hlog : Real.log 2 / (2 * π) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [Real.log_two_lt_d9, Real.pi_gt_d2]
  have hpow : (2 : ℝ) ^ (-6 : ℝ) = 1 / 64 := by norm_num
  rw [hnorm]
  dsimp only [q]
  rw [him, abs_zero, mul_zero, Real.cosh_zero, mul_one, mul_one, hre, hpow]
  linarith

/-- Counterexample to the exponential type claim L1000 of `lem:fsharp-growth-corrected`: for
`q = Real.exp (3 * π)`, `sharpIndicator (q : ℂ)` does not have radial exponential type
`≤ 2 * π`. -/
theorem lem_fsharp_growth_radial_type_false :
    let q : ℝ := Real.exp (3 * π)
    1 < ‖(q : ℂ)‖ ∧
      ¬ ∀ ε > 0, ∃ C > 0, ∀ z : ℂ,
        ‖sharpIndicator (q : ℂ) z‖ ≤ C * Real.exp ((2 * π + ε) * ‖z‖) := by
  intro q
  have hq2 : 2 ≤ q := by
    dsimp only [q]
    linarith [Real.add_one_le_exp (3 * π), Real.pi_gt_three]
  have hq : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  have hqC : 1 < ‖(q : ℂ)‖ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hq0.le] using hq
  refine ⟨hqC, fun h ↦ ?_⟩
  obtain ⟨C, _, hbd⟩ := h (π / 2) (by positivity)
  have hpref : 0 < (q - 1) * q := by positivity [sub_pos.mpr hq]
  have htend : Tendsto (fun n : ℕ ↦ Real.exp (π / 2 * (n : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  rw [Filter.tendsto_atTop_atTop] at htend
  obtain ⟨N, hN⟩ := htend ((C + 1) / ((q - 1) * q) + 1)
  have hlow := primeIndicator_neg_natCast_lower hq N
  have hup := hbd (-(N : ℂ))
  have hmatch : sharpIndicator (q : ℂ) (-(N : ℂ)) = primeIndicator (q : ℂ) (-(N : ℂ)) := by
    rw [show (-(N : ℂ)) = ((-(N : ℤ) : ℤ) : ℂ) by push_cast; rfl, sharpIndicator_intCast]
  rw [hmatch] at hup
  have hnorm : ‖-(N : ℂ)‖ = (N : ℝ) := by simp
  have hqn : q ^ (N : ℝ) = Real.exp (3 * π * (N : ℝ)) := by
    dsimp only [q]
    rw [← Real.exp_mul]
  rw [hnorm] at hup
  rw [hqn] at hlow
  have hexp_split : Real.exp (3 * π * (N : ℝ)) =
      Real.exp ((2 * π + π / 2) * (N : ℝ)) * Real.exp (π / 2 * (N : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hge1 : 1 ≤ Real.exp ((2 * π + π / 2) * (N : ℝ)) := by
    rw [Real.one_le_exp_iff]
    positivity
  have hgeN : (C + 1) / ((q - 1) * q) + 1 ≤ Real.exp (π / 2 * (N : ℝ)) := hN N le_rfl
  have hbig : (C + 1) * Real.exp ((2 * π + π / 2) * (N : ℝ)) + 1 ≤
      (q - 1) * q * Real.exp (3 * π * (N : ℝ)) := by
    have hmul : C + 1 ≤ (q - 1) * q * Real.exp (π / 2 * (N : ℝ)) - (q - 1) * q := by
      have h1 : (q - 1) * q * ((C + 1) / ((q - 1) * q) + 1) = C + 1 + (q - 1) * q := by
        field_simp [hpref.ne']
      linarith [mul_le_mul_of_nonneg_left hgeN hpref.le]
    have h2 : (C + 1) * Real.exp ((2 * π + π / 2) * (N : ℝ)) + (q - 1) * q *
        Real.exp ((2 * π + π / 2) * (N : ℝ)) ≤
        (q - 1) * q * Real.exp (3 * π * (N : ℝ)) := by
      calc (C + 1) * Real.exp ((2 * π + π / 2) * (N : ℝ)) +
            (q - 1) * q * Real.exp ((2 * π + π / 2) * (N : ℝ))
        _ = (C + 1 + (q - 1) * q) * Real.exp ((2 * π + π / 2) * (N : ℝ)) := by ring
        _ ≤ ((q - 1) * q * Real.exp (π / 2 * (N : ℝ))) *
              Real.exp ((2 * π + π / 2) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ = (q - 1) * q * Real.exp (3 * π * (N : ℝ)) := by rw [hexp_split]; ring
    have hpref1 : 1 ≤ (q - 1) * q := by nlinarith
    nlinarith
  linarith

end Papers.arxiv_2509_12297

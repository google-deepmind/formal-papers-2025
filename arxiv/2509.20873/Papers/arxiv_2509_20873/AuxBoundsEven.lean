module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Creech, Alia Hamieh, Simran Khunger,
   Kaneenika Sinha, Jakob Streipel, Kin Ming Tsang, "Explicit zero-free regions for automorphic
   $L$-functions", arXiv:2509.20873, https://arxiv.org/abs/2509.20873. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20873.Defs
public import Papers.arxiv_2509_20873.ZetaStechkinBounds

/-!
# Explicit Stechkin Difference Bounds for Even Auxiliary $L$-Functions ($n = 0, 2, 4$)

This module establishes explicit upper bounds on the Stechkin differences
$j_{f, 0}(\sigma, 0)$, $j_{f, 2}(\sigma, m t)$ ($m \in \{0, 2\}$), and
$j_{f, 4}(\sigma, m t)$ ($m \in \{0, 2, 4\}$) attached to a holomorphic newform
`f : HeckeRing.GL2.Newform N k` of squarefree positive level `N`, positive even weight `k`,
and trivial nebentypus `f.χ = 1`.

## Main declarations

- `Papers.arxiv_2509_20873.stechkinDiff_zero_bound`
- `Papers.arxiv_2509_20873.stechkinDiff_two_zero_bound`
- `Papers.arxiv_2509_20873.stechkinDiff_two_two_lt_bound`
- `Papers.arxiv_2509_20873.stechkinDiff_two_two_ge_bound`
- `Papers.arxiv_2509_20873.stechkinDiff_two_zero_phi_bound`
- `Papers.arxiv_2509_20873.stechkinDiff_four_zero_bound`
- `Papers.arxiv_2509_20873.stechkinDiff_four_two_lt_bound`
- `Papers.arxiv_2509_20873.stechkinDiff_four_two_ge_bound`
- `Papers.arxiv_2509_20873.stechkinDiff_four_four_lt_bound`
- `Papers.arxiv_2509_20873.stechkinDiff_four_four_ge_bound`

## Source correspondence

Formalizes Section 5 (even indices $n = 0, 2, 4$) of Creech, Hamieh, Khunger, Sinha, Streipel,
and Tsang (`arXiv:2509.20873v1`):

- `\label{lem: j_f0(sigma,0) bound}`: `stechkinDiff_zero_bound` (standard Lean axioms).
- `\label{lem: j_f2(sigma,mt) bound}`: `stechkinDiff_two_zero_bound`,
  `stechkinDiff_two_two_lt_bound`, `stechkinDiff_two_two_ge_bound`.
- `\label{eqn:jf2mt-bound-error-sigma-phi}`: `stechkinDiff_two_zero_phi_bound`.
- `\label{lem: j_f4(sigma,mt) bound}`: `stechkinDiff_four_zero_bound`,
  `stechkinDiff_four_two_lt_bound`, `stechkinDiff_four_two_ge_bound`,
  `stechkinDiff_four_four_lt_bound`, `stechkinDiff_four_four_ge_bound`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2509_20873

open Complex Real PaperLib.LSeries

/-! ### 1. Stechkin Difference Bound for $j_{f, 0}(\sigma, 0)$ -/

/-- Explicit Stechkin difference upper bound for $j_{f, 0}(\sigma, 0)$ on
`1 < σ < Real.goldenRatio`, proved under standard Lean axioms. -/
theorem stechkinDiff_zero_bound {N : ℕ} [NeZero N] {k : ℤ}
    (f : HeckeRing.GL2.Newform N k) {σ : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < Real.goldenRatio) :
    stechkinDiff f 0 σ 0 ≤ 1 / (σ - 1) - 0.601655 := by
  have h0 : auxLFunction f 0 = riemannZeta := funext (auxLFunction_zero f)
  rw [stechkinDiff_eq_neg_re_sub, h0]
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  linarith [zeta_stechkin_m0_phi hσ₁ hσ₂]

/-! ### 2. Internal Operators, Ramified Sums, and Trivial Dirichlet Character Helpers -/

private noncomputable def stechkinOp (g : ℂ → ℂ) (σ y : ℝ) : ℝ :=
  -(logDeriv g ((σ : ℂ) + (y : ℂ) * Complex.I)).re -
    (1 / Real.sqrt 5) * (-(logDeriv g ((Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I)).re)

private noncomputable def digammaDiff (a σ y : ℝ) : ℝ :=
  (Complex.digamma ((σ : ℂ) + (y : ℂ) * Complex.I + (a : ℂ))).re -
    (1 / Real.sqrt 5) *
      (Complex.digamma ((Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I + (a : ℂ))).re

private lemma two_le_of_pos_even {k : ℤ} (hk : 0 < k) (hkeven : Even k) : 2 ≤ k := by
  obtain ⟨r, rfl⟩ := hkeven
  omega

private lemma lt_goldenRatio_of_lt_115 {σ : ℝ} (hσ : σ < 1.15) : σ < Real.goldenRatio := by
  linarith [goldenRatio_bounds.1]

private lemma re_log_div_cpow_sub_one_ofReal (p : ℕ) (u : ℝ) :
    ((Real.log p : ℂ) / ((p : ℂ) ^ (u : ℂ) - 1)).re = Real.log p / ((p : ℝ) ^ u - 1) := by
  have hcpow : (p : ℂ) ^ (u : ℂ) = (((p : ℝ) ^ u : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg p)]
  have heq : (Real.log p : ℂ) / ((p : ℂ) ^ (u : ℂ) - 1) =
      ((Real.log p / ((p : ℝ) ^ u - 1) : ℝ) : ℂ) := by rw [hcpow]; push_cast; rfl
  rw [heq, Complex.ofReal_re]

private lemma abs_re_log_div_cpow_sub_one_le {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    |((Real.log p : ℂ) / ((p : ℂ) ^ s - 1)).re| ≤ Real.log p / ((p : ℝ) ^ s.re - 1) := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hden_pos : 0 < (p : ℝ) ^ s.re - 1 := sub_pos.mpr (Real.one_lt_rpow hp1 hs)
  have hnorm_sub : (p : ℝ) ^ s.re - 1 ≤ ‖(p : ℂ) ^ s - 1‖ := by
    have h1 := norm_sub_norm_le ((p : ℂ) ^ s) 1
    rwa [Complex.norm_natCast_cpow_of_pos hp.pos, norm_one] at h1
  calc |((Real.log p : ℂ) / ((p : ℂ) ^ s - 1)).re|
      ≤ ‖(Real.log p : ℂ) / ((p : ℂ) ^ s - 1)‖ := Complex.abs_re_le_norm _
    _ = Real.log p / ‖(p : ℂ) ^ s - 1‖ := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hp1.le)]
    _ ≤ Real.log p / ((p : ℝ) ^ s.re - 1) :=
        div_le_div_of_nonneg_left (Real.log_nonneg hp1.le) hden_pos hnorm_sub

private lemma ramified_sum_real_eq (N : ℕ) (σ δ : ℝ) :
    (∑ p ∈ N.primeFactors, (Real.log p : ℂ) / ((p : ℂ) ^ ((σ + δ : ℝ) : ℂ) - 1)).re -
      (1 / Real.sqrt 5) *
        (∑ p ∈ N.primeFactors,
          (Real.log p : ℂ) / ((p : ℂ) ^ ((Real.stechkinSigma₁ σ + δ : ℝ) : ℂ) - 1)).re =
      ∑ p ∈ N.primeFactors, Real.log p *
        (1 / ((p : ℝ) ^ (σ + δ) - 1) -
          1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + δ) - 1))) := by
  rw [Complex.re_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [re_log_div_cpow_sub_one_ofReal p (σ + δ),
    re_log_div_cpow_sub_one_ofReal p (Real.stechkinSigma₁ σ + δ), ← one_div_mul_one_div]
  ring

private lemma neg_ramified_sum_stechkin_le (N : ℕ) {σ δ : ℝ} (hσ : 1 < σ) (hδ : 0 ≤ δ) (y : ℝ) :
    -(∑ p ∈ N.primeFactors,
        (Real.log p : ℂ) / ((p : ℂ) ^ (((σ + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1)).re +
      (1 / Real.sqrt 5) *
        (∑ p ∈ N.primeFactors,
          (Real.log p : ℂ) /
            ((p : ℂ) ^ (((Real.stechkinSigma₁ σ + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1)).re ≤
      ∑ p ∈ N.primeFactors, Real.log p *
        (1 / ((p : ℝ) ^ (σ + δ) - 1) +
          1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + δ) - 1))) := by
  rw [Complex.re_sum, Complex.re_sum, ← Finset.sum_neg_distrib, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  set z : ℂ := ((σ + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I
  set z₁ : ℂ := ((Real.stechkinSigma₁ σ + δ : ℝ) : ℂ) + (y : ℂ) * Complex.I
  have h1 := abs_re_log_div_cpow_sub_one_le hpp (s := z) (by simp [z]; linarith)
  have h2 := abs_re_log_div_cpow_sub_one_le hpp (s := z₁)
    (by simp [z₁]; linarith [Real.lt_stechkinSigma₁ σ])
  simp only [z, z₁, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, zero_mul, sub_self, add_zero] at h1 h2
  have hb1 := (neg_le_abs _).trans h1
  have hb2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h2)
    (show (0 : ℝ) ≤ 1 / Real.sqrt 5 by positivity)
  have heq : Real.log p / ((p : ℝ) ^ (σ + δ) - 1) +
      (1 / Real.sqrt 5) * (Real.log p / ((p : ℝ) ^ (Real.stechkinSigma₁ σ + δ) - 1)) =
      Real.log p * (1 / ((p : ℝ) ^ (σ + δ) - 1) +
        1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + δ) - 1))) := by
    rw [← one_div_mul_one_div]; ring
  linarith

private lemma trivChar_stechkin_zero_eq {N : ℕ} [NeZero N] {σ : ℝ} (hσ : 1 < σ) :
    stechkinOp (DirichletCharacter.LFunctionTrivChar N) σ 0 =
      stechkinOp riemannZeta σ 0 - ramifiedSumS N σ := by
  dsimp only [stechkinOp]
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  have h0 := congrArg Complex.re
    (neg_logDeriv_LFunctionTrivChar_eq (N := N) (s := (σ : ℂ)) (by simpa using hσ))
  have h1 := congrArg Complex.re
    (neg_logDeriv_LFunctionTrivChar_eq (N := N) (s := (Real.stechkinSigma₁ σ : ℂ))
      (by simpa using hσ.trans (Real.lt_stechkinSigma₁ σ)))
  simp only [Complex.neg_re, Complex.sub_re] at h0 h1
  have hr := ramified_sum_real_eq N σ 0
  simp only [add_zero] at hr
  rw [h0, h1, ramifiedSumS_apply, ← hr]
  ring

private lemma trivChar_stechkin_le {N : ℕ} [NeZero N] {σ : ℝ} (hσ : 1 < σ) (y : ℝ) :
    stechkinOp (DirichletCharacter.LFunctionTrivChar N) σ y ≤
      stechkinOp riemannZeta σ y + ramifiedSumT1 N σ := by
  dsimp only [stechkinOp]
  have h0 := congrArg Complex.re
    (neg_logDeriv_LFunctionTrivChar_eq (N := N) (s := (σ : ℂ) + (y : ℂ) * Complex.I)
      (by simp [hσ]))
  have h1 := congrArg Complex.re
    (neg_logDeriv_LFunctionTrivChar_eq (N := N)
      (s := (Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I)
      (by simpa using hσ.trans (Real.lt_stechkinSigma₁ σ)))
  simp only [Complex.neg_re, Complex.sub_re] at h0 h1
  have hr := neg_ramified_sum_stechkin_le N hσ le_rfl y
  simp only [add_zero] at hr
  rw [h0, h1, ramifiedSumT1_apply]
  linarith

private lemma re_sum_three_badPrime (N : ℕ) (u y : ℝ) :
    (∑ p ∈ N.primeFactors,
        3 * (Real.log p : ℂ) / ((p : ℂ) ^ ((u : ℂ) + (y : ℂ) * Complex.I + 1) - 1)).re =
      3 * (∑ p ∈ N.primeFactors,
        (Real.log p : ℂ) / ((p : ℂ) ^ (((u + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1)).re := by
  have hsum : (∑ p ∈ N.primeFactors,
        3 * (Real.log p : ℂ) / ((p : ℂ) ^ ((u : ℂ) + (y : ℂ) * Complex.I + 1) - 1)) =
      ((3 : ℝ) : ℂ) * ∑ p ∈ N.primeFactors,
        (Real.log p : ℂ) / ((p : ℂ) ^ (((u + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hexp : (u : ℂ) + (y : ℂ) * Complex.I + 1 = ((u + 1 : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp]; push_cast; ring
  rw [hsum, Complex.re_ofReal_mul]

private lemma badPrime_four_stechkin_zero_eq (N : ℕ) (σ : ℝ) :
    -(∑ p ∈ N.primeFactors, 3 * (Real.log p : ℂ) / ((p : ℂ) ^ ((σ : ℂ) + 1) - 1)).re +
      (1 / Real.sqrt 5) *
        (∑ p ∈ N.primeFactors,
          3 * (Real.log p : ℂ) / ((p : ℂ) ^ ((Real.stechkinSigma₁ σ : ℂ) + 1) - 1)).re =
      -ramifiedSumS1 N σ := by
  have h0 := re_sum_three_badPrime N σ 0
  have h1 := re_sum_three_badPrime N (Real.stechkinSigma₁ σ) 0
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h0 h1
  rw [h0, h1, ramifiedSumS1_apply]
  have hr := ramified_sum_real_eq N σ 1
  have hfac : ∑ p ∈ N.primeFactors, 3 * Real.log p *
      (1 / ((p : ℝ) ^ (σ + 1) - 1) -
        1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1))) =
      3 * ∑ p ∈ N.primeFactors, Real.log p *
        (1 / ((p : ℝ) ^ (σ + 1) - 1) -
          1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hfac, ← hr]; ring

private lemma badPrime_four_stechkin_le (N : ℕ) {σ : ℝ} (hσ : 1 < σ) (y : ℝ) :
    -(∑ p ∈ N.primeFactors,
        3 * (Real.log p : ℂ) / ((p : ℂ) ^ ((σ : ℂ) + (y : ℂ) * Complex.I + 1) - 1)).re +
      (1 / Real.sqrt 5) *
        (∑ p ∈ N.primeFactors,
          3 * (Real.log p : ℂ) /
            ((p : ℂ) ^ ((Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I + 1) - 1)).re ≤
      ramifiedSumR1 N σ := by
  rw [re_sum_three_badPrime N σ y, re_sum_three_badPrime N (Real.stechkinSigma₁ σ) y,
    ramifiedSumR1_apply]
  have hr := neg_ramified_sum_stechkin_le N hσ zero_le_one y
  have hfac : ∑ p ∈ N.primeFactors, 3 * Real.log p *
      (1 / ((p : ℝ) ^ (σ + 1) - 1) +
        1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1))) =
      3 * ∑ p ∈ N.primeFactors, Real.log p *
        (1 / ((p : ℝ) ^ (σ + 1) - 1) +
          1 / (Real.sqrt 5 * ((p : ℝ) ^ (Real.stechkinSigma₁ σ + 1) - 1))) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ by ring
  rw [hfac]; linarith

/-! ### 3. Uniform Sharp Digamma Difference Bounds -/

private lemma digammaDiff_sharp_le {σ a t : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < Real.goldenRatio)
    (ha : 1 / 2 ≤ a) (m : ℕ) :
    digammaDiff a σ ((m : ℝ) * t) ≤
      (Real.stechkinKappa / 2) * Real.log ((Real.goldenRatio + a) ^ 2 + ((m : ℝ) * t) ^ 2) +
        1 / (Real.sqrt 2 * (1 + a) ^ 2) := by
  have hsh := Complex.re_digamma_stechkin_diff_le_sharp_uniform hσ₁ hσ₂ (by linarith) m (t := t)
  set D : ℝ := (Real.goldenRatio + a) ^ 2 + ((m : ℝ) * t) ^ 2
  have hD_pos : 0 < D := by
    have : 0 < Real.goldenRatio + a := by linarith [Real.goldenRatio_pos]
    positivity
  have hnum_le : 1 / (Real.sqrt 5 * Real.sqrt 2) - Real.stechkinKappa * (Real.goldenRatio + a) / 2 ≤
      0 := by
    have hinv : 1 / (Real.sqrt 5 * Real.sqrt 2) ≤ 1 / (2.2360679 * 1.4142135) :=
      one_div_le_one_div_of_le (by norm_num)
        (mul_le_mul sqrt_five_bounds.1.le sqrt_two_bounds.1.le (by norm_num) (by positivity))
    have hprod : 0.55278640 * (1.6180339 + 0.5) ≤ Real.stechkinKappa * (Real.goldenRatio + a) :=
      mul_le_mul stechkinKappa_bounds.1.le (by linarith [goldenRatio_bounds.1]) (by norm_num)
        Real.stechkinKappa_pos.le
    linarith [show (1 : ℝ) / (2.2360679 * 1.4142135) - 0.55278640 * (1.6180339 + 0.5) / 2 ≤ 0 by
      norm_num]
  have hcomb_nonpos :
      1 / (Real.sqrt 5 * Real.sqrt 2 * D) -
        Real.stechkinKappa * ((Real.goldenRatio + a) / (2 * D)) ≤ 0 := by
    have heq : 1 / (Real.sqrt 5 * Real.sqrt 2 * D) -
        Real.stechkinKappa * ((Real.goldenRatio + a) / (2 * D)) =
        (1 / (Real.sqrt 5 * Real.sqrt 2) -
          Real.stechkinKappa * (Real.goldenRatio + a) / 2) / D := by
      field_simp
    rw [heq]; exact div_nonpos_of_nonpos_of_nonneg hnum_le hD_pos.le
  have herr_le : 1 / (Real.sqrt 2 * ((1 + a) ^ 2 + ((m : ℝ) * t) ^ 2)) ≤
      1 / (Real.sqrt 2 * (1 + a) ^ 2) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (Real.sqrt_nonneg 2))
  dsimp only [digammaDiff]
  push_cast
  linarith

private lemma digammaDiff_of_log_le {σ a t a_lo M L : ℝ} {m : ℕ} (hσ₁ : 1 < σ)
    (hσ₂ : σ < Real.goldenRatio) (ha : 1 / 2 ≤ a) (ha_lo : 0 < a_lo) (hle : a_lo ≤ 1 + a)
    (hlog : Real.log ((Real.goldenRatio + a) ^ 2 + ((m : ℝ) * t) ^ 2) ≤ 2 * M + L) (hL_nn : 0 ≤ L) :
    digammaDiff a σ ((m : ℝ) * t) ≤
      Real.stechkinKappa * M + (0.55278641 / 2) * L + 1 / (1.4142135 * a_lo ^ 2) := by
  have hsh := digammaDiff_sharp_le hσ₁ hσ₂ ha m (t := t)
  have hmain := mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ Real.stechkinKappa / 2 by linarith [Real.stechkinKappa_pos])
  have hkap : (Real.stechkinKappa / 2) * L ≤ (0.55278641 / 2) * L :=
    mul_le_mul_of_nonneg_right (by linarith [stechkinKappa_bounds.2]) hL_nn
  have herr : 1 / (Real.sqrt 2 * (1 + a) ^ 2) ≤ 1 / (1.4142135 * a_lo ^ 2) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul sqrt_two_bounds.1.le (by nlinarith) (by positivity) (by positivity))
  linarith

private lemma digammaDiff_scale_le {σ a t S v_hi a_lo L : ℝ} {k : ℤ} {m : ℕ} (hσ₁ : 1 < σ)
    (hσ₂ : σ < Real.goldenRatio) (hk : 2 ≤ k) (ha : 1 / 2 ≤ a) (hS₁ : 1 ≤ S) (htS : |t| ≤ S)
    (hv : Real.goldenRatio + a ≤ v_hi * (k : ℝ)) (ha_lo : 0 < a_lo) (hle : a_lo ≤ 1 + a)
    (hL : Real.log (v_hi ^ 2 + ((m : ℝ) / 2) ^ 2) ≤ L) (hL_nn : 0 ≤ L) :
    digammaDiff a σ ((m : ℝ) * t) ≤
      Real.stechkinKappa * Real.log (k : ℝ) + Real.stechkinKappa * Real.log S +
        (0.55278641 / 2) * L + 1 / (1.4142135 * a_lo ^ 2) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hS_pos : 0 < S := by linarith
  have hpos_v : 0 < Real.goldenRatio + a := by linarith [Real.goldenRatio_pos]
  have hv_pos : 0 < v_hi := by nlinarith
  have harg : (Real.goldenRatio + a) ^ 2 + ((m : ℝ) * t) ^ 2 ≤
      ((k : ℝ) * S) ^ 2 * (v_hi ^ 2 + ((m : ℝ) / 2) ^ 2) := by
    have h1 : (Real.goldenRatio + a) ^ 2 ≤ ((k : ℝ) * S) ^ 2 * v_hi ^ 2 := by
      have hS_sq : 1 ≤ S ^ 2 := by nlinarith
      have ha' : (Real.goldenRatio + a) ^ 2 ≤ (k : ℝ) ^ 2 * v_hi ^ 2 := by nlinarith
      rw [mul_pow]; nlinarith [sq_nonneg (k : ℝ), sq_nonneg v_hi]
    have h2 : ((m : ℝ) * t) ^ 2 ≤ ((k : ℝ) * S) ^ 2 * ((m : ℝ) / 2) ^ 2 := by
      have ht_sq : t ^ 2 ≤ S ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
      have hk1 : (1 : ℝ) ≤ ((k : ℝ) / 2) ^ 2 := by nlinarith
      rw [mul_pow, mul_pow]
      nlinarith [sq_nonneg (m : ℝ), sq_nonneg S, sq_nonneg ((m : ℝ) * S),
        show ((m : ℝ) * S) ^ 2 = (m : ℝ) ^ 2 * S ^ 2 by ring]
    linarith
  have hlog : Real.log ((Real.goldenRatio + a) ^ 2 + ((m : ℝ) * t) ^ 2) ≤
      2 * (Real.log (k : ℝ) + Real.log S) + L := by
    have hl := Real.log_le_log (by positivity) harg
    rw [Real.log_mul (pow_ne_zero 2 (mul_pos hk_pos hS_pos).ne') (by positivity), Real.log_pow,
      Real.log_mul hk_pos.ne' hS_pos.ne'] at hl
    push_cast at hl; linarith
  have h := digammaDiff_of_log_le hσ₁ hσ₂ ha ha_lo hle hlog hL_nn
  linarith

private lemma digammaDiff_m0_le {σ a v_hi a_lo L : ℝ} {k : ℤ} (hσ₁ : 1 < σ)
    (hσ₂ : σ < Real.goldenRatio) (hk : 2 ≤ k) (ha : 1 / 2 ≤ a)
    (hv : Real.goldenRatio + a ≤ v_hi * (k : ℝ)) (ha_lo : 0 < a_lo) (hle : a_lo ≤ 1 + a)
    (hL : Real.log v_hi ≤ L) (hL_nn : 0 ≤ L) :
    digammaDiff a σ 0 ≤
      Real.stechkinKappa * Real.log (k : ℝ) + 0.55278641 * L + 1 / (1.4142135 * a_lo ^ 2) := by
  have hlog : Real.log (v_hi ^ 2 + (((0 : ℕ) : ℝ) / 2) ^ 2) ≤ 2 * L := by
    simp only [Nat.cast_zero, zero_div, zero_pow two_ne_zero, add_zero, Real.log_pow]
    push_cast; linarith
  have h := digammaDiff_scale_le (m := 0) (t := 0) (S := 1) hσ₁ hσ₂ hk ha le_rfl (by norm_num)
    hv ha_lo hle hlog (by linarith)
  simp only [Nat.cast_zero, Real.log_one, mul_zero, add_zero] at h
  linarith

private lemma log_1309017_le : Real.log (1.309017 : ℝ) ≤ 0.27 := by
  linarith [log_lt_of_lt_two_pow_mul_exp (x := (1.309017 : ℝ)) (r := (0.27 : ℝ))
    (by norm_num) 0 (by norm_num) (by norm_num)]

private lemma log_1309017_sq_add_one_le :
    Real.log ((1.309017 : ℝ) ^ 2 + ((2 : ℕ) / 2 : ℝ) ^ 2) ≤ 1 := by
  linarith [log_lt_of_lt_two_pow_mul_exp (x := ((1.309017 : ℝ) ^ 2 + ((2 : ℕ) / 2 : ℝ) ^ 2))
    (r := (1 : ℝ)) (by norm_num) 0 (by norm_num) (by norm_num)]

private lemma log_1309017_sq_add_four_le :
    Real.log ((1.309017 : ℝ) ^ 2 + ((4 : ℕ) / 2 : ℝ) ^ 2) ≤ 1.79176 := by
  have h1 : Real.log ((1.309017 : ℝ) ^ 2 + ((4 : ℕ) / 2 : ℝ) ^ 2) ≤ Real.log (6 : ℝ) :=
    Real.log_le_log (by norm_num) (by norm_num)
  have h6 : Real.log (6 : ℝ) = Real.log 2 + Real.log 3 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith [log_two_bounds.2, log_three_bounds.2]

private lemma log_five_sq_le : Real.log ((2 : ℝ) ^ 2 + ((2 : ℕ) / 2 : ℝ) ^ 2) ≤ 1.609438 := by
  rw [show (2 : ℝ) ^ 2 + ((2 : ℕ) / 2 : ℝ) ^ 2 = 5 by norm_num]
  linarith [Real.log_five_lt_d9]

private lemma log_eight_sq_le : Real.log ((2 : ℝ) ^ 2 + ((4 : ℕ) / 2 : ℝ) ^ 2) ≤ 2.079442 := by
  rw [show (2 : ℝ) ^ 2 + ((4 : ℕ) / 2 : ℝ) ^ 2 = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]
  push_cast; linarith [log_two_bounds.2]

private lemma shift1_params {k : ℤ} (hk : 2 ≤ k) :
    1 / 2 ≤ ((k : ℝ) - 1) ∧ Real.goldenRatio + ((k : ℝ) - 1) ≤ 1.309017 * (k : ℝ) ∧
      2 ≤ 1 + ((k : ℝ) - 1) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hgr := goldenRatio_bounds.2
  exact ⟨by linarith, by nlinarith, by linarith⟩

private lemma shift2_params {k : ℤ} (hk : 2 ≤ k) :
    1 / 2 ≤ 2 * ((k : ℝ) - 1) ∧ Real.goldenRatio + 2 * ((k : ℝ) - 1) ≤ 2 * (k : ℝ) ∧
      3 ≤ 1 + 2 * ((k : ℝ) - 1) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hgr := goldenRatio_bounds.2
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### 4. Symmetric-Power `Sym²` and `Sym⁴` Stechkin Difference Reductions -/

private lemma symmPower_zero_stechkin_le_zero {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 2 ≤ k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {m : ℕ} (hm : 1 ≤ m) {σ : ℝ} (hσ : 1 < σ) (y : ℝ) :
    -((∑' ρ : (f.symmPowerLData m).completedZeroSupport,
          ((f.symmPowerLData m).completedZeroMult ρ : ℝ) *
            (((σ : ℂ) + (y : ℂ) * Complex.I - (ρ : ℂ))⁻¹).re) -
        (1 / Real.sqrt 5) *
          (∑' ρ : (f.symmPowerLData m).completedZeroSupport,
            ((f.symmPowerLData m).completedZeroMult ρ : ℝ) *
              (((Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I - (ρ : ℂ))⁻¹).re)) ≤ 0 := by
  have hp : (f.symmPowerLData m).polarOrder = 0 := by
    have hm0 : m ≠ 0 := by omega
    simp [hm0]
  exact neg_completedZero_stechkin_tsum_le_zero hp
    (f.symmPowerLData_isSelfDual_of_χ_eq_one hχ m).isSelfDualOffZero
    (f.symmPowerLData_hasMeromorphicContinuation hN hk hkeven hχ hm)
    (f.symmPowerLData_hasFunctionalEquation hN hk hkeven hχ hm)
    (f.symmPowerLData_orderLE hN hk hkeven hχ hm)
    (f.symmPowerLData_zero_mem_strip hN hk hkeven hχ hm) hσ y

private lemma symmPower_two_stechkin_le {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {σ : ℝ} (hσ : 1 < σ) (y : ℝ) :
    stechkinOp (lFunction (f.symmPowerLData 2)) σ y ≤
      Real.stechkinKappa * Real.log (N : ℝ) - Real.stechkinKappa * Real.log Real.pi / 2 -
        Real.stechkinKappa * Real.log (2 * Real.pi) +
        (1 / 2 : ℝ) *
          ((Complex.digamma (((σ : ℂ) + (y : ℂ) * Complex.I + 1) / 2)).re -
            (1 / Real.sqrt 5) *
              (Complex.digamma
                (((Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I + 1) / 2)).re) +
        digammaDiff ((k : ℝ) - 1) σ y := by
  dsimp only [stechkinOp, digammaDiff]
  have hk2 := two_le_of_pos_even hk hkeven
  set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  set s₁ : ℂ := (Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I
  have hs : 1 < s.re := by simp [s, hσ]
  have hs₁ : 1 < s₁.re := by simpa [s₁] using hσ.trans (Real.lt_stechkinSigma₁ σ)
  rw [logDeriv_symmPowerLData_lFunction_eq_LSeries hN hk hkeven f hχ (by norm_num) hs,
    logDeriv_symmPowerLData_lFunction_eq_LSeries hN hk hkeven f hχ (by norm_num) hs₁,
    f.neg_re_logDeriv_LSeries_symmPowerCoeff_two_eq_tsum hN hk2 hkeven hχ hs,
    f.neg_re_logDeriv_LSeries_symmPowerCoeff_two_eq_tsum hN hk2 hkeven hχ hs₁]
  have hz := symmPower_zero_stechkin_le_zero hN hk2 hkeven f hχ (m := 2) (by norm_num) hσ y
  have hcast : ((k : ℂ) - 1) = (((k : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Real.stechkinKappa_def]; linarith

private lemma symmPower_four_stechkin_le {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {σ : ℝ} (hσ : 1 < σ) (y : ℝ) :
    stechkinOp (lFunction (f.symmPowerLData 4)) σ y ≤
      2 * Real.stechkinKappa * Real.log (N : ℝ) - Real.stechkinKappa * Real.log Real.pi / 2 -
        2 * Real.stechkinKappa * Real.log (2 * Real.pi) +
        (1 / 2 : ℝ) *
          ((Complex.digamma (((σ : ℂ) + (y : ℂ) * Complex.I) / 2)).re -
            (1 / Real.sqrt 5) *
              (Complex.digamma
                (((Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I) / 2)).re) +
        digammaDiff ((k : ℝ) - 1) σ y + digammaDiff (2 * ((k : ℝ) - 1)) σ y := by
  dsimp only [stechkinOp, digammaDiff]
  have hk2 := two_le_of_pos_even hk hkeven
  set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  set s₁ : ℂ := (Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I
  have hs : 1 < s.re := by simp [s, hσ]
  have hs₁ : 1 < s₁.re := by simpa [s₁] using hσ.trans (Real.lt_stechkinSigma₁ σ)
  rw [logDeriv_symmPowerLData_lFunction_eq_LSeries hN hk hkeven f hχ (by norm_num) hs,
    logDeriv_symmPowerLData_lFunction_eq_LSeries hN hk hkeven f hχ (by norm_num) hs₁,
    f.neg_re_logDeriv_LSeries_symmPowerCoeff_four_eq_tsum hN hk2 hkeven hχ hs,
    f.neg_re_logDeriv_LSeries_symmPowerCoeff_four_eq_tsum hN hk2 hkeven hχ hs₁]
  have hz := symmPower_zero_stechkin_le_zero hN hk2 hkeven f hχ (m := 4) (by norm_num) hσ y
  have hcast1 : ((k : ℂ) - 1) = (((k : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
  have hcast2 : 2 * ((k : ℂ) - 1) = ((2 * ((k : ℝ) - 1) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast2, hcast1, Real.stechkinKappa_def]; linarith

private lemma stechkinDiff_two_eq {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ} (hk : 0 < k)
    (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {σ : ℝ} (hσ : 1 < σ)
    (y : ℝ) :
    stechkinDiff f 2 σ y =
      stechkinOp (DirichletCharacter.LFunctionTrivChar N) σ y +
        stechkinOp (lFunction (f.symmPowerLData 2)) σ y := by
  rw [stechkinDiff_eq_neg_re_sub]; dsimp only [stechkinOp]
  have h0 := congrArg Complex.re (neg_logDeriv_auxLFunction_two hN hk hkeven f hχ
    (s := (σ : ℂ) + (y : ℂ) * Complex.I) (by simp [hσ]))
  have h1 := congrArg Complex.re (neg_logDeriv_auxLFunction_two hN hk hkeven f hχ
    (s := (Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I)
    (by simpa using hσ.trans (Real.lt_stechkinSigma₁ σ)))
  simp only [Complex.neg_re, Complex.sub_re] at h0 h1
  rw [h0, h1]; ring

private lemma stechkinDiff_four_eq {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ} (hk : 0 < k)
    (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1) {σ : ℝ} (hσ : 1 < σ)
    (y : ℝ) :
    stechkinDiff f 4 σ y =
      2 * stechkinOp (DirichletCharacter.LFunctionTrivChar N) σ y +
        3 * stechkinOp (lFunction (f.symmPowerLData 2)) σ y +
        stechkinOp (lFunction (f.symmPowerLData 4)) σ y +
        (-(∑ p ∈ N.primeFactors,
            3 * (Real.log p : ℂ) / ((p : ℂ) ^ ((σ : ℂ) + (y : ℂ) * Complex.I + 1) - 1)).re +
          (1 / Real.sqrt 5) *
            (∑ p ∈ N.primeFactors,
              3 * (Real.log p : ℂ) /
                ((p : ℂ) ^ ((Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I + 1) - 1)).re) := by
  rw [stechkinDiff_eq_neg_re_sub]; dsimp only [stechkinOp]
  have h0 := congrArg Complex.re (neg_logDeriv_auxLFunction_four hN hk hkeven f hχ
    (s := (σ : ℂ) + (y : ℂ) * Complex.I) (by simp [hσ]))
  have h1 := congrArg Complex.re (neg_logDeriv_auxLFunction_four hN hk hkeven f hχ
    (s := (Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I)
    (by simpa using hσ.trans (Real.lt_stechkinSigma₁ σ)))
  simp only [Complex.neg_re, Complex.neg_im, Complex.sub_re, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, neg_zero, zero_mul, sub_zero] at h0 h1
  rw [h0, h1]; ring

private lemma stechkinKappa_log_bounds :
    (0.55278640 : ℝ) * 1.1447298 / 2 ≤ Real.stechkinKappa * Real.log Real.pi / 2 ∧
      (0.55278640 : ℝ) * 1.8378770 ≤ Real.stechkinKappa * Real.log (2 * Real.pi) :=
  ⟨by linarith [mul_le_mul stechkinKappa_bounds.1.le log_pi_bounds.1.le (by norm_num)
        Real.stechkinKappa_pos.le],
    mul_le_mul stechkinKappa_bounds.1.le log_two_pi_bounds.1.le (by norm_num)
      Real.stechkinKappa_pos.le⟩

private lemma stechkinDiff_two_zero_of_bounds {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {σ Z H : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < Real.goldenRatio)
    (hzeta : -(logDeriv riemannZeta (σ : ℂ)).re +
      (1 / Real.sqrt 5) * (logDeriv riemannZeta (Real.stechkinSigma₁ σ : ℂ)).re ≤ Z)
    (hhd : (1 / 2 : ℝ) * ((Complex.digamma (((σ : ℂ) + 1) / 2)).re -
      (1 / Real.sqrt 5) * (Complex.digamma (((Real.stechkinSigma₁ σ : ℂ) + 1) / 2)).re) ≤ H) :
    stechkinDiff f 2 σ 0 ≤
      Real.stechkinKappa * Real.log N + Real.stechkinKappa * Real.log k +
        Z + H - 0.55278640 * 1.1447298 / 2 - 0.55278640 * 1.8378770 +
        0.55278641 * 0.27 + 1 / (1.4142135 * 2 ^ 2) - ramifiedSumS N σ := by
  have hk2 := two_le_of_pos_even hk hkeven
  obtain ⟨ha, hv, hle⟩ := shift1_params hk2
  have h2 := stechkinDiff_two_eq hN hk hkeven f hχ hσ₁ 0
  have htriv := trivChar_stechkin_zero_eq (N := N) hσ₁
  have hsym2 := symmPower_two_stechkin_le hN hk hkeven f hχ hσ₁ 0
  have hdig := digammaDiff_m0_le hσ₁ hσ₂ hk2 ha hv (by norm_num) hle log_1309017_le (by norm_num)
  obtain ⟨hpi, h2pi⟩ := stechkinKappa_log_bounds
  have hz : stechkinOp riemannZeta σ 0 ≤ Z := by
    dsimp only [stechkinOp]; simp only [Complex.ofReal_zero, zero_mul, add_zero]; linarith
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hsym2
  linarith

private lemma stechkinDiff_two_nonzero_of_bounds {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {σ t Z H D : ℝ} {m : ℕ} (hσ₁ : 1 < σ)
    (hzeta : -(logDeriv riemannZeta ((σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I)).re -
      (1 / Real.sqrt 5) *
        (-(logDeriv riemannZeta
          ((Real.stechkinSigma₁ σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I)).re) ≤ Z)
    (hhd : (1 / 2 : ℝ) * ((Complex.digamma
      (((σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I + 1) / 2)).re -
      (1 / Real.sqrt 5) * (Complex.digamma
        (((Real.stechkinSigma₁ σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I + 1) / 2)).re) ≤ H)
    (hdig : digammaDiff ((k : ℝ) - 1) σ ((m : ℝ) * t) ≤ D) :
    stechkinDiff f 2 σ ((m : ℝ) * t) ≤
      Real.stechkinKappa * Real.log N - 0.55278640 * 1.1447298 / 2 -
        0.55278640 * 1.8378770 + Z + H + D + ramifiedSumT1 N σ := by
  have h2 := stechkinDiff_two_eq hN hk hkeven f hχ hσ₁ ((m : ℝ) * t)
  have htriv := trivChar_stechkin_le (N := N) hσ₁ ((m : ℝ) * t)
  have hsym2 := symmPower_two_stechkin_le hN hk hkeven f hχ hσ₁ ((m : ℝ) * t)
  obtain ⟨hpi, h2pi⟩ := stechkinKappa_log_bounds
  have hz : stechkinOp riemannZeta σ ((m : ℝ) * t) ≤ Z := by
    dsimp only [stechkinOp]; push_cast; exact hzeta
  push_cast at hsym2
  linarith

private lemma stechkinDiff_four_nonzero_of_bounds {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {σ t Z H1 H0 D1 D2 : ℝ} {m : ℕ} (hσ₁ : 1 < σ)
    (hzeta : -(logDeriv riemannZeta ((σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I)).re -
      (1 / Real.sqrt 5) *
        (-(logDeriv riemannZeta
          ((Real.stechkinSigma₁ σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I)).re) ≤ Z)
    (hhd1 : (1 / 2 : ℝ) * ((Complex.digamma
      (((σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I + 1) / 2)).re -
      (1 / Real.sqrt 5) * (Complex.digamma
        (((Real.stechkinSigma₁ σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I + 1) / 2)).re) ≤ H1)
    (hhd0 : (1 / 2 : ℝ) * ((Complex.digamma
      (((σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I) / 2)).re -
      (1 / Real.sqrt 5) * (Complex.digamma
        (((Real.stechkinSigma₁ σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I) / 2)).re) ≤ H0)
    (hdig1 : digammaDiff ((k : ℝ) - 1) σ ((m : ℝ) * t) ≤ D1)
    (hdig2 : digammaDiff (2 * ((k : ℝ) - 1)) σ ((m : ℝ) * t) ≤ D2) :
    stechkinDiff f 4 σ ((m : ℝ) * t) ≤
      5 * Real.stechkinKappa * Real.log N - 4 * (0.55278640 * 1.1447298 / 2) -
        5 * (0.55278640 * 1.8378770) + 2 * Z + 3 * H1 + H0 + 4 * D1 + D2 +
        2 * ramifiedSumT1 N σ + ramifiedSumR1 N σ := by
  have h4 := stechkinDiff_four_eq hN hk hkeven f hχ hσ₁ ((m : ℝ) * t)
  have htriv := trivChar_stechkin_le (N := N) hσ₁ ((m : ℝ) * t)
  have hsym2 := symmPower_two_stechkin_le hN hk hkeven f hχ hσ₁ ((m : ℝ) * t)
  have hsym4 := symmPower_four_stechkin_le hN hk hkeven f hχ hσ₁ ((m : ℝ) * t)
  have hbad := badPrime_four_stechkin_le N hσ₁ ((m : ℝ) * t)
  obtain ⟨hpi, h2pi⟩ := stechkinKappa_log_bounds
  have hz : stechkinOp riemannZeta σ ((m : ℝ) * t) ≤ Z := by
    dsimp only [stechkinOp]; push_cast; exact hzeta
  push_cast at hsym2 hsym4
  linarith

/-! ### 5. Stechkin Difference Bounds for $j_{f, 2}(\sigma, m t)$ ($m = 0, 2$) -/

/-- Explicit Stechkin difference upper bound for $j_{f, 2}(\sigma, 0)$ on `1 < σ < 1.15`. -/
theorem stechkinDiff_two_zero_bound {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {σ : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) :
    stechkinDiff f 2 σ 0 ≤
      Real.stechkinKappa * Real.log N + Real.stechkinKappa * Real.log k +
        1 / (σ - 1) - 1.66308 - ramifiedSumS N σ := by
  have h := stechkinDiff_two_zero_of_bounds hN hk hkeven f hχ hσ₁ (lt_goldenRatio_of_lt_115 hσ₂)
    (zeta_stechkin_m0_115 hσ₁ hσ₂) (half_digamma_s1_m0_115 hσ₁ hσ₂)
  linarith [show (-0.82 : ℝ) + (-0.177) - 0.55278640 * 1.1447298 / 2 - 0.55278640 * 1.8378770 +
      0.55278641 * 0.27 + 1 / (1.4142135 * 2 ^ 2) ≤ -1.66308 by norm_num]

/-- Explicit Stechkin difference upper bound for $j_{f, 2}(\sigma, 2 t)$ on `1 < σ < 1.15`
with `|t| < 1`. -/
theorem stechkinDiff_two_two_lt_bound {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {σ t : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) (ht : |t| < 1) :
    stechkinDiff f 2 σ (2 * t) ≤
      Real.stechkinKappa * Real.log N + Real.stechkinKappa * Real.log k +
        (σ - 1) / ((σ - 1) ^ 2 + 4 * t ^ 2) - 0.700692 + ramifiedSumT1 N σ := by
  have hk2 := two_le_of_pos_even hk hkeven
  obtain ⟨ha, hv, hle⟩ := shift1_params hk2
  have hdig := digammaDiff_scale_le (m := 2) (S := 1) hσ₁ (lt_goldenRatio_of_lt_115 hσ₂) hk2 ha
    le_rfl ht.le hv (by norm_num) hle log_1309017_sq_add_one_le (by norm_num)
  have h := stechkinDiff_two_nonzero_of_bounds (m := 2) hN hk hkeven f hχ hσ₁
    (zeta_stechkin_m2_lt hσ₁ hσ₂ ht) (half_digamma_s1_m2_lt hσ₁ hσ₂ ht) hdig
  push_cast at h; simp only [Real.log_one, mul_zero, add_zero] at h
  linarith [show (-0.219 : ℝ) - 0.55278640 * 1.1447298 / 2 - 0.55278640 * 1.8378770 +
      0.115 + (0.55278641 / 2) * 1 + 1 / (1.4142135 * 2 ^ 2) ≤ -0.700692 by norm_num]

/-- Explicit Stechkin difference upper bound for $j_{f, 2}(\sigma, 2 t)$ on `1 < σ < 1.15`
with `1 ≤ |t|`. -/
theorem stechkinDiff_two_two_ge_bound {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {σ t : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) (ht : 1 ≤ |t|) :
    stechkinDiff f 2 σ (2 * t) ≤
      Real.stechkinKappa * Real.log N + Real.stechkinKappa * Real.log k +
        2 * Real.stechkinKappa * Real.log |t| - 0.292925 + ramifiedSumT1 N σ := by
  have hk2 := two_le_of_pos_even hk hkeven
  obtain ⟨ha, hv, hle⟩ := shift1_params hk2
  have hdig := digammaDiff_scale_le (m := 2) (S := |t|) hσ₁ (lt_goldenRatio_of_lt_115 hσ₂) hk2 ha
    ht le_rfl hv (by norm_num) hle log_1309017_sq_add_one_le (by norm_num)
  have h := stechkinDiff_two_nonzero_of_bounds (m := 2) hN hk hkeven f hχ hσ₁
    (zeta_stechkin_m2_ge hσ₁ hσ₂ ht) (half_digamma_s1_m2_ge hσ₁ hσ₂ ht) hdig
  push_cast at h
  linarith [show (0.069 : ℝ) - 0.55278640 * 1.1447298 / 2 - 0.55278640 * 1.8378770 +
      0.327 + (0.55278641 / 2) * 1 + 1 / (1.4142135 * 2 ^ 2) ≤ -0.292925 by norm_num]

/-- Explicit Stechkin difference upper bound for $j_{f, 2}(\sigma, 0)$ on the extended range
`1 < σ < Real.goldenRatio`. -/
theorem stechkinDiff_two_zero_phi_bound {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {σ : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < Real.goldenRatio) :
    stechkinDiff f 2 σ 0 ≤
      Real.stechkinKappa * Real.log N + Real.stechkinKappa * Real.log k +
        1 / (σ - 1) - 1.36737 - ramifiedSumS N σ := by
  have h := stechkinDiff_two_zero_of_bounds hN hk hkeven f hχ hσ₁ hσ₂
    (zeta_stechkin_m0_phi hσ₁ hσ₂) (half_digamma_s1_m0_phi hσ₁ hσ₂)
  linarith [show (-0.601655 : ℝ) + (-0.029) - 0.55278640 * 1.1447298 / 2 -
      0.55278640 * 1.8378770 + 0.55278641 * 0.27 + 1 / (1.4142135 * 2 ^ 2) ≤ -1.36737 by
      norm_num]

/-! ### 6. Stechkin Difference Bounds for $j_{f, 4}(\sigma, m t)$ ($m = 0, 2, 4$) -/

/-- Explicit Stechkin difference upper bound for $j_{f, 4}(\sigma, 0)$ on `1 < σ < 1.15`. -/
theorem stechkinDiff_four_zero_bound {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {σ : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) :
    stechkinDiff f 4 σ 0 ≤
      5 * Real.stechkinKappa * Real.log N + 5 * Real.stechkinKappa * Real.log k +
        2 / (σ - 1) - 5.42237 - 2 * ramifiedSumS N σ - ramifiedSumS1 N σ := by
  have hk2 := two_le_of_pos_even hk hkeven
  obtain ⟨ha1, hv1, hle1⟩ := shift1_params hk2
  obtain ⟨ha2, hv2, hle2⟩ := shift2_params hk2
  have h4 := stechkinDiff_four_eq hN hk hkeven f hχ hσ₁ 0
  have htriv := trivChar_stechkin_zero_eq (N := N) hσ₁
  have hzeta := zeta_stechkin_m0_115 hσ₁ hσ₂
  have hsym2 := symmPower_two_stechkin_le hN hk hkeven f hχ hσ₁ 0
  have hsym4 := symmPower_four_stechkin_le hN hk hkeven f hχ hσ₁ 0
  have hbad := badPrime_four_stechkin_zero_eq N σ
  have hhd1 := half_digamma_s1_m0_115 hσ₁ hσ₂
  have hhd0 := half_digamma_s0_m0_115 hσ₁ hσ₂
  have hdig1 := digammaDiff_m0_le hσ₁ (lt_goldenRatio_of_lt_115 hσ₂) hk2 ha1 hv1
    (by norm_num) hle1 log_1309017_le (by norm_num)
  have hdig2 := digammaDiff_m0_le hσ₁ (lt_goldenRatio_of_lt_115 hσ₂) hk2 ha2 hv2
    (by norm_num) hle2 log_two_bounds.2.le (by norm_num)
  obtain ⟨hpi, h2pi⟩ := stechkinKappa_log_bounds
  have hz : stechkinOp riemannZeta σ 0 ≤ 1 / (σ - 1) - 0.82 := by
    dsimp only [stechkinOp]; simp only [Complex.ofReal_zero, zero_mul, add_zero]; linarith
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at h4 hsym2 hsym4
  have hdiv : 2 * (1 / (σ - 1)) = 2 / (σ - 1) := by ring
  linarith [show 2 * (-0.82 : ℝ) - 4 * (0.55278640 * 1.1447298 / 2) -
      5 * (0.55278640 * 1.8378770) + 3 * (-0.177) + (-0.578) +
      4 * (0.55278641 * 0.27 + 1 / (1.4142135 * 2 ^ 2)) +
      (0.55278641 * 0.69314719 + 1 / (1.4142135 * 3 ^ 2)) ≤ -5.42237 by norm_num]

/-- Explicit Stechkin difference upper bound for $j_{f, 4}(\sigma, 2 t)$ on `1 < σ < 1.15`
with `|t| < 1`. -/
theorem stechkinDiff_four_two_lt_bound {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {σ t : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) (ht : |t| < 1) :
    stechkinDiff f 4 σ (2 * t) ≤
      5 * Real.stechkinKappa * Real.log N + 5 * Real.stechkinKappa * Real.log k +
        2 * (σ - 1) / ((σ - 1) ^ 2 + 4 * t ^ 2) - 2.92759 +
        2 * ramifiedSumT1 N σ + ramifiedSumR1 N σ := by
  have hk2 := two_le_of_pos_even hk hkeven
  obtain ⟨ha1, hv1, hle1⟩ := shift1_params hk2
  obtain ⟨ha2, hv2, hle2⟩ := shift2_params hk2
  have hdig1 := digammaDiff_scale_le (m := 2) (S := 1) hσ₁ (lt_goldenRatio_of_lt_115 hσ₂) hk2 ha1
    le_rfl ht.le hv1 (by norm_num) hle1 log_1309017_sq_add_one_le (by norm_num)
  have hdig2 := digammaDiff_scale_le (m := 2) (S := 1) hσ₁ (lt_goldenRatio_of_lt_115 hσ₂) hk2 ha2
    le_rfl ht.le hv2 (by norm_num) hle2 log_five_sq_le (by norm_num)
  have h := stechkinDiff_four_nonzero_of_bounds (m := 2) hN hk hkeven f hχ hσ₁
    (zeta_stechkin_m2_lt hσ₁ hσ₂ ht) (half_digamma_s1_m2_lt hσ₁ hσ₂ ht)
    (half_digamma_s0_m2_lt hσ₁ hσ₂ ht) hdig1 hdig2
  push_cast at h; simp only [Real.log_one, mul_zero, add_zero] at h
  have hdiv : 2 * ((σ - 1) / ((σ - 1) ^ 2 + 4 * t ^ 2)) =
      2 * (σ - 1) / ((σ - 1) ^ 2 + 4 * t ^ 2) := by ring
  linarith [show 2 * (-0.219 : ℝ) - 4 * (0.55278640 * 1.1447298 / 2) -
      5 * (0.55278640 * 1.8378770) + 3 * 0.115 + 0.125 +
      4 * ((0.55278641 / 2) * 1 + 1 / (1.4142135 * 2 ^ 2)) +
      ((0.55278641 / 2) * 1.609438 + 1 / (1.4142135 * 3 ^ 2)) ≤ -2.92759 by norm_num]

/-- Explicit Stechkin difference upper bound for $j_{f, 4}(\sigma, 2 t)$ on `1 < σ < 1.15`
with `1 ≤ |t|`. -/
theorem stechkinDiff_four_two_ge_bound {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {σ t : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) (ht : 1 ≤ |t|) :
    stechkinDiff f 4 σ (2 * t) ≤
      5 * Real.stechkinKappa * Real.log N + 5 * Real.stechkinKappa * Real.log k +
        8 * Real.stechkinKappa * Real.log |t| - 1.63101 +
        2 * ramifiedSumT1 N σ + ramifiedSumR1 N σ := by
  have hk2 := two_le_of_pos_even hk hkeven
  obtain ⟨ha1, hv1, hle1⟩ := shift1_params hk2
  obtain ⟨ha2, hv2, hle2⟩ := shift2_params hk2
  have hdig1 := digammaDiff_scale_le (m := 2) (S := |t|) hσ₁ (lt_goldenRatio_of_lt_115 hσ₂) hk2 ha1
    ht le_rfl hv1 (by norm_num) hle1 log_1309017_sq_add_one_le (by norm_num)
  have hdig2 := digammaDiff_scale_le (m := 2) (S := |t|) hσ₁ (lt_goldenRatio_of_lt_115 hσ₂) hk2 ha2
    ht le_rfl hv2 (by norm_num) hle2 log_five_sq_le (by norm_num)
  have h := stechkinDiff_four_nonzero_of_bounds (m := 2) hN hk hkeven f hχ hσ₁
    (zeta_stechkin_m2_ge hσ₁ hσ₂ ht) (half_digamma_s1_m2_ge hσ₁ hσ₂ ht)
    (half_digamma_s0_m2_ge hσ₁ hσ₂ ht) hdig1 hdig2
  push_cast at h
  linarith [show 2 * (0.069 : ℝ) - 4 * (0.55278640 * 1.1447298 / 2) -
      5 * (0.55278640 * 1.8378770) + 3 * 0.327 + 0.319 +
      4 * ((0.55278641 / 2) * 1 + 1 / (1.4142135 * 2 ^ 2)) +
      ((0.55278641 / 2) * 1.609438 + 1 / (1.4142135 * 3 ^ 2)) ≤ -1.63101 by norm_num]

/-- Explicit Stechkin difference upper bound for $j_{f, 4}(\sigma, 4 t)$ on `1 < σ < 1.15`
with `|t| < 1`. -/
theorem stechkinDiff_four_four_lt_bound {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {σ t : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) (ht : |t| < 1) :
    stechkinDiff f 4 σ (4 * t) ≤
      5 * Real.stechkinKappa * Real.log N + 5 * Real.stechkinKappa * Real.log k +
        2 * (σ - 1) / ((σ - 1) ^ 2 + 16 * t ^ 2) - 0.0298279 +
        2 * ramifiedSumT1 N σ + ramifiedSumR1 N σ := by
  have hk2 := two_le_of_pos_even hk hkeven
  obtain ⟨ha1, hv1, hle1⟩ := shift1_params hk2
  obtain ⟨ha2, hv2, hle2⟩ := shift2_params hk2
  have hdig1 := digammaDiff_scale_le (m := 4) (S := 1) hσ₁ (lt_goldenRatio_of_lt_115 hσ₂) hk2 ha1
    le_rfl ht.le hv1 (by norm_num) hle1 log_1309017_sq_add_four_le (by norm_num)
  have hdig2 := digammaDiff_scale_le (m := 4) (S := 1) hσ₁ (lt_goldenRatio_of_lt_115 hσ₂) hk2 ha2
    le_rfl ht.le hv2 (by norm_num) hle2 log_eight_sq_le (by norm_num)
  have h := stechkinDiff_four_nonzero_of_bounds (m := 4) hN hk hkeven f hχ hσ₁
    (zeta_stechkin_m4_lt hσ₁ hσ₂ ht) (half_digamma_s1_m4_lt hσ₁ hσ₂ ht)
    (half_digamma_s0_m4_lt hσ₁ hσ₂ ht) hdig1 hdig2
  push_cast at h; simp only [Real.log_one, mul_zero, add_zero] at h
  have hdiv : 2 * ((σ - 1) / ((σ - 1) ^ 2 + 16 * t ^ 2)) =
      2 * (σ - 1) / ((σ - 1) ^ 2 + 16 * t ^ 2) := by ring
  linarith [show 2 * (-0.054 : ℝ) - 4 * (0.55278640 * 1.1447298 / 2) -
      5 * (0.55278640 * 1.8378770) + 3 * 0.275 + 0.297 +
      4 * ((0.55278641 / 2) * 1.79176 + 1 / (1.4142135 * 2 ^ 2)) +
      ((0.55278641 / 2) * 2.079442 + 1 / (1.4142135 * 3 ^ 2)) ≤ -0.0298279 by norm_num]

/-- Explicit Stechkin difference upper bound for $j_{f, 4}(\sigma, 4 t)$ on `1 < σ < 1.15`
with `1 ≤ |t|`. -/
theorem stechkinDiff_four_four_ge_bound {N : ℕ} [NeZero N] (hN : Squarefree N) {k : ℤ}
    (hk : 0 < k) (hkeven : Even k) (f : HeckeRing.GL2.Newform N k) (hχ : f.χ = 1)
    {σ t : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) (ht : 1 ≤ |t|) :
    stechkinDiff f 4 σ (4 * t) ≤
      5 * Real.stechkinKappa * Real.log N + 5 * Real.stechkinKappa * Real.log k +
        8 * Real.stechkinKappa * Real.log |t| - 0.410404 +
        2 * ramifiedSumT1 N σ + ramifiedSumR1 N σ := by
  have hk2 := two_le_of_pos_even hk hkeven
  obtain ⟨ha1, hv1, hle1⟩ := shift1_params hk2
  obtain ⟨ha2, hv2, hle2⟩ := shift2_params hk2
  have hdig1 := digammaDiff_scale_le (m := 4) (S := |t|) hσ₁ (lt_goldenRatio_of_lt_115 hσ₂) hk2 ha1
    ht le_rfl hv1 (by norm_num) hle1 log_1309017_sq_add_four_le (by norm_num)
  have hdig2 := digammaDiff_scale_le (m := 4) (S := |t|) hσ₁ (lt_goldenRatio_of_lt_115 hσ₂) hk2 ha2
    ht le_rfl hv2 (by norm_num) hle2 log_eight_sq_le (by norm_num)
  have h := stechkinDiff_four_nonzero_of_bounds (m := 4) hN hk hkeven f hχ hσ₁
    (zeta_stechkin_m4_ge hσ₁ hσ₂ ht) (half_digamma_s1_m4_ge hσ₁ hσ₂ ht)
    (half_digamma_s0_m4_ge hσ₁ hσ₂ ht) hdig1 hdig2
  push_cast at h
  linarith [show 2 * (0.068 : ℝ) - 4 * (0.55278640 * 1.1447298 / 2) -
      5 * (0.55278640 * 1.8378770) + 3 * 0.354 + 0.337 +
      4 * ((0.55278641 / 2) * 1.79176 + 1 / (1.4142135 * 2 ^ 2)) +
      ((0.55278641 / 2) * 2.079442 + 1 / (1.4142135 * 3 ^ 2)) ≤ -0.410404 by norm_num]

end Papers.arxiv_2509_20873

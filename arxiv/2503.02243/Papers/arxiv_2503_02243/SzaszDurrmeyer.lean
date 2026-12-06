module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naokant Deo, Sandeep Kumar, "Durrmeyer type
   operators linked with Boas-Buck type polynomials", arXiv:2503.02243,
   https://arxiv.org/abs/2503.02243. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02243.Korovkin

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Szasz-Durrmeyer Operator Extension

This module formalizes Section 6 of `arXiv:2503.02243v1`, establishing admissibility, Gamma-Laguerre
moment identities, positivity, monotonicity, linearity, and Bohman-Korovkin uniform convergence on
compact subsets of $[0, \infty)$ for the Szasz-Durrmeyer operators $\mathcal{B}_n^*(f; x)$ linked
with Boas-Buck polynomials. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_02243.SzaszDurrmeyerAdmissible`,
  `Papers.arxiv_2503_02243.szaszDurrmeyerAdmissible_def`,
  `Papers.arxiv_2503_02243.szaszDurrmeyerAdmissible_iff`: half-line admissibility class
  $C_\sigma[0, \infty)$ for $\mathcal{B}_n^*$.
* `Papers.arxiv_2503_02243.szaszDurrmeyerOp_one`,
  `Papers.arxiv_2503_02243.szaszDurrmeyerOp_id`,
  `Papers.arxiv_2503_02243.szaszDurrmeyerOp_sq`: zeroth, first, and second moment identities
  relating $\mathcal{B}_n^*$ to the Verma-Sucu operators $\mathcal{B}_n$.
* `Papers.arxiv_2503_02243.szaszDurrmeyerOp_nonneg`,
  `Papers.arxiv_2503_02243.szaszDurrmeyerOp_mono`: positivity and monotonicity of
  $\mathcal{B}_n^*$ on admissible functions.
* `Papers.arxiv_2503_02243.tendstoUniformlyOn_szaszDurrmeyerOp`: Bohman-Korovkin uniform
  convergence of $\mathcal{B}_n^*(f; x)$ on compact subsets $S \subseteq [0, \infty)$ for
  $f \in C_\sigma[0, \infty)$ with $0 < \sigma \le 2$.

## Source correspondence

* Section 6 (lines 545-550): `SzaszDurrmeyerAdmissible`, `szaszDurrmeyerOp_one`,
  `szaszDurrmeyerOp_id`, `szaszDurrmeyerOp_sq`, `szaszDurrmeyerOp_nonneg`,
  `szaszDurrmeyerOp_mono`, `tendstoUniformlyOn_szaszDurrmeyerOp`.
-/

public section

namespace Papers.arxiv_2503_02243

open scoped Topology NNReal Nat
open Filter MeasureTheory Set

/-! ### Section 6: Szasz-Durrmeyer Extension $\mathcal{B}_n^*(f; x)$ -/

/-- Half-line admissibility predicate for the Szasz-Durrmeyer operators $\mathcal{B}_n^*$:
`f` is `AEStronglyMeasurable` on `(0, ∞)` and satisfies `|f s| ≤ K * (1 + s ^ σ)` on `(0, ∞)`
for some `0 ≤ σ` and `0 ≤ K`. -/
@[expose, nolint defsWithUnderscore] def SzaszDurrmeyerAdmissible (f : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable f (Measure.restrict volume (Ioi 0)) ∧
    ∃ σ K : ℝ, 0 ≤ σ ∧ 0 ≤ K ∧ ∀ s ∈ Ioi (0 : ℝ), |f s| ≤ K * (1 + s ^ σ)

lemma szaszDurrmeyerAdmissible_def (f : ℝ → ℝ) :
    SzaszDurrmeyerAdmissible f =
      (AEStronglyMeasurable f (Measure.restrict volume (Ioi 0)) ∧
        ∃ σ K : ℝ, 0 ≤ σ ∧ 0 ≤ K ∧ ∀ s ∈ Ioi (0 : ℝ), |f s| ≤ K * (1 + s ^ σ)) := by rfl

@[simp, grind =]
lemma szaszDurrmeyerAdmissible_iff (f : ℝ → ℝ) :
    SzaszDurrmeyerAdmissible f ↔
      AEStronglyMeasurable f (Measure.restrict volume (Ioi 0)) ∧
        ∃ σ K : ℝ, 0 ≤ σ ∧ 0 ≤ K ∧ ∀ s ∈ Ioi (0 : ℝ), |f s| ≤ K * (1 + s ^ σ) :=
  Iff.rfl

private lemma szasz_exp_integral_pow {n : ℕ} (hn : 1 ≤ n) (j m : ℕ) :
    IntegrableOn
        (fun s : ℝ ↦ Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * s ^ m)
        (Ioi 0) ∧
      (∫ s in Ioi (0 : ℝ),
          Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * s ^ m) =
        (((j + m)! : ℝ) / (j ! : ℝ)) * (1 / (n : ℝ)) ^ (m + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have ha : (0 : ℝ) < ((j + m + 1 : ℕ) : ℝ) := by positivity
  have hint0 := TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi ha hn_pos
  have heq : EqOn
      (fun s : ℝ ↦ Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * s ^ m)
      (fun s : ℝ ↦ ((n : ℝ) ^ j / (j ! : ℝ)) *
        (s ^ (((j + m + 1 : ℕ) : ℝ) - 1) * Real.exp (-((n : ℝ) * s)))) (Ioi 0) := by
    intro s _
    have hexp : (((j + m + 1 : ℕ) : ℝ) - 1) = ((j + m : ℕ) : ℝ) := by push_cast; ring
    dsimp only; rw [hexp, Real.rpow_natCast, mul_pow, pow_add, neg_mul]; ring
  refine ⟨IntegrableOn.congr_fun (hint0.const_mul ((n : ℝ) ^ j / (j ! : ℝ)))
      heq.symm measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    Real.integral_rpow_mul_exp_neg_mul_Ioi ha hn_pos]
  have hgam : Real.Gamma ((j + m + 1 : ℕ) : ℝ) = ((j + m)! : ℝ) := by
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  rw [hgam, Real.rpow_natCast, show j + m + 1 = (j + m) + 1 by omega,
    pow_add, pow_add, pow_one, one_div, inv_pow]
  field_simp [hn_pos.ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j) : (j ! : ℝ) ≠ 0)]
  rw [pow_succ', ← mul_assoc, mul_one_div_cancel hn_pos.ne', one_mul]

private lemma szasz_exp_integral_zero {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * 1 =
      1 / (n : ℝ) := by
  have h := (szasz_exp_integral_pow hn j 0).2
  simp only [pow_zero, add_zero, zero_add, pow_one] at h
  rw [h, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), one_mul]

private lemma szasz_exp_integral_one {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * s =
      (((j : ℝ) + 1) / (n : ℝ)) * (1 / (n : ℝ)) := by
  have h := (szasz_exp_integral_pow hn j 1).2
  simp only [pow_one, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
  rw [h, one_div, inv_pow]
  field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j) : (j ! : ℝ) ≠ 0)]

private lemma szasz_exp_integral_two {n : ℕ} (hn : 1 ≤ n) (j : ℕ) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * s ^ 2 =
      (((j : ℝ) + 1) * ((j : ℝ) + 2) / (n : ℝ) ^ 2) * (1 / (n : ℝ)) := by
  have h := (szasz_exp_integral_pow hn j 2).2
  have hfac : ((j + 2)! : ℝ) = ((j : ℝ) + 2) * (((j : ℝ) + 1) * (j ! : ℝ)) := by
    rw [show j + 2 = (j + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  rw [h, hfac, one_div, inv_pow]
  field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j) : (j ! : ℝ) ≠ 0)]

private lemma tsum_boasBuckPoly_nx_s (B : BoasBuckSetup) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑' j : ℕ, B.boasBuckPoly j ((n : ℝ) * x) = B.S 1 * B.ξ (B.quadArg n x) := by
  have h := B.hasSum_boasBuckPoly_one (mul_nonneg (Nat.cast_nonneg n) hx)
  rw [show B.S 1 * B.ξ (((n : ℝ) * x) ^ 2 * B.T 1 + ((n : ℝ) * x) * B.U 1 + B.V 1) =
    B.S 1 * B.ξ (B.quadArg n x) by rw [BoasBuckSetup.quadArg_def]; ring_nf] at h
  exact h.tsum_eq

private lemma summable_boasBuckPoly_div_s (B : BoasBuckSetup) (n m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun j : ℕ ↦ B.boasBuckPoly j ((n : ℝ) * x) * ((j : ℝ) / (n : ℝ)) ^ m) :=
  ((B.summable_pow_mul_boasBuckPoly m (mul_nonneg (Nat.cast_nonneg n) hx)).mul_left
    (1 / (n : ℝ) ^ m)).congr fun j ↦ by ring

/-- Zeroth moment of the Szasz-Durrmeyer operator (`e_0(s) = 1`) for `n ≥ 1`, `x ≥ 0`. -/
theorem szaszDurrmeyerOp_one (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    szaszDurrmeyerOp B n (fun _ : ℝ ↦ 1) x = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; have hden := B.denom_pos hn hx
  rw [szaszDurrmeyerOp_def]; simp_rw [szasz_exp_integral_zero hn]
  rw [(B.summable_boasBuckPoly (mul_nonneg hn_pos.le hx)).tsum_mul_right (1 / (n : ℝ)),
    tsum_boasBuckPoly_nx_s B n hx]
  field_simp [hn_pos.ne', hden.ne']; exact div_self hden.ne'

/-- First moment identity relating `szaszDurrmeyerOp` and `vermaSucuOp` (`e_1(s) = s`) for
`n ≥ 1`, `x ≥ 0`. -/
theorem szaszDurrmeyerOp_id (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    szaszDurrmeyerOp B n (fun s : ℝ ↦ s) x =
      vermaSucuOp B n (fun s : ℝ ↦ s) x + 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; have hden := B.denom_pos hn hx
  rw [szaszDurrmeyerOp_def]; simp_rw [szasz_exp_integral_one hn]
  have hs0 := B.summable_boasBuckPoly (mul_nonneg hn_pos.le hx)
  have hsum_a : Summable (fun j : ℕ ↦ B.boasBuckPoly j ((n : ℝ) * x) * ((j : ℝ) / (n : ℝ))) := by
    simpa only [pow_one] using summable_boasBuckPoly_div_s B n 1 hx
  rw [show (fun j : ℕ ↦ B.boasBuckPoly j ((n : ℝ) * x) *
        ((((j : ℝ) + 1) / (n : ℝ)) * (1 / (n : ℝ)))) =
      fun j : ℕ ↦ (1 / (n : ℝ)) * (B.boasBuckPoly j ((n : ℝ) * x) * ((j : ℝ) / (n : ℝ))) +
        (1 / (n : ℝ)) ^ 2 * B.boasBuckPoly j ((n : ℝ) * x) by ext j; ring,
    (hsum_a.mul_left (1 / (n : ℝ))).tsum_add (hs0.mul_left ((1 / (n : ℝ)) ^ 2)),
    tsum_mul_left, tsum_mul_left, tsum_boasBuckPoly_nx_s B n hx,
    mul_add, ← mul_assoc,
    show (n : ℝ) / (B.S 1 * B.ξ (B.quadArg n x)) * (1 / (n : ℝ)) =
      1 / (B.S 1 * B.ξ (B.quadArg n x)) by field_simp [hn_pos.ne'],
    ← vermaSucuOp_def B n (fun s : ℝ ↦ s) x]
  have hS1 : B.S 1 ≠ 0 := left_ne_zero_of_mul hden.ne'
  have hξq : B.ξ (B.quadArg n x) ≠ 0 := right_ne_zero_of_mul hden.ne'
  field_simp [hn_pos.ne', hS1, hξq]

/-- Second moment identity relating `szaszDurrmeyerOp` and `vermaSucuOp` (`e_2(s) = s^2`) for
`n ≥ 1`, `x ≥ 0`. -/
theorem szaszDurrmeyerOp_sq (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    szaszDurrmeyerOp B n (fun s : ℝ ↦ s ^ 2) x =
      vermaSucuOp B n (fun s : ℝ ↦ s ^ 2) x +
        (3 / (n : ℝ)) * vermaSucuOp B n (fun s : ℝ ↦ s) x + 2 / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; have hden := B.denom_pos hn hx
  rw [szaszDurrmeyerOp_def]; simp_rw [szasz_exp_integral_two hn]
  have hs0 := B.summable_boasBuckPoly (mul_nonneg hn_pos.le hx)
  have hsum2 := summable_boasBuckPoly_div_s B n 2 hx
  have hsum1 : Summable (fun j : ℕ ↦ B.boasBuckPoly j ((n : ℝ) * x) * ((j : ℝ) / (n : ℝ))) := by
    simpa only [pow_one] using summable_boasBuckPoly_div_s B n 1 hx
  rw [show (fun j : ℕ ↦ B.boasBuckPoly j ((n : ℝ) * x) *
        ((((j : ℝ) + 1) * ((j : ℝ) + 2) / (n : ℝ) ^ 2) * (1 / (n : ℝ)))) =
      fun j : ℕ ↦ ((1 / (n : ℝ)) * (B.boasBuckPoly j ((n : ℝ) * x) * ((j : ℝ) / (n : ℝ)) ^ 2) +
        (3 / (n : ℝ) ^ 2) * (B.boasBuckPoly j ((n : ℝ) * x) * ((j : ℝ) / (n : ℝ)))) +
        (2 / (n : ℝ) ^ 3) * B.boasBuckPoly j ((n : ℝ) * x) by ext j; ring,
    ((hsum2.mul_left (1 / (n : ℝ))).add (hsum1.mul_left (3 / (n : ℝ) ^ 2))).tsum_add
      (hs0.mul_left (2 / (n : ℝ) ^ 3)),
    (hsum2.mul_left (1 / (n : ℝ))).tsum_add (hsum1.mul_left (3 / (n : ℝ) ^ 2)),
    tsum_mul_left, tsum_mul_left, tsum_mul_left, tsum_boasBuckPoly_nx_s B n hx,
    mul_add, mul_add, ← mul_assoc, ← mul_assoc,
    show (n : ℝ) / (B.S 1 * B.ξ (B.quadArg n x)) * (1 / (n : ℝ)) =
      1 / (B.S 1 * B.ξ (B.quadArg n x)) by field_simp [hn_pos.ne'],
    show (n : ℝ) / (B.S 1 * B.ξ (B.quadArg n x)) * (3 / (n : ℝ) ^ 2) =
      (3 / (n : ℝ)) * (1 / (B.S 1 * B.ξ (B.quadArg n x))) by field_simp [hn_pos.ne'],
    mul_assoc (3 / (n : ℝ)),
    ← vermaSucuOp_def B n (fun s : ℝ ↦ s ^ 2) x, ← vermaSucuOp_def B n (fun s : ℝ ↦ s) x]
  have hS1 : B.S 1 ≠ 0 := left_ne_zero_of_mul hden.ne'
  have hξq : B.ξ (B.quadArg n x) ≠ 0 := right_ne_zero_of_mul hden.ne'
  field_simp [hn_pos.ne', hS1, hξq]

private lemma factorial_add_div_le (j k : ℕ) :
    ((j + k)! : ℝ) / (j ! : ℝ) ≤ ((j : ℝ) + (k : ℝ)) ^ k := by
  induction k with
  | zero => simp [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j) : (j ! : ℝ) ≠ 0)]
  | succ k ih =>
    have hfac : ((j + (k + 1))! : ℝ) / (j ! : ℝ) =
        (((j + k)! : ℝ) / (j ! : ℝ)) * ((j : ℝ) + ((k + 1 : ℕ) : ℝ)) := by
      rw [show j + (k + 1) = (j + k) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    have hstep : ((j : ℝ) + (k : ℝ)) ^ k ≤ ((j : ℝ) + ((k + 1 : ℕ) : ℝ)) ^ k :=
      pow_le_pow_left₀ (by positivity) (by push_cast; linarith) k
    rw [hfac, pow_succ]; exact mul_le_mul (ih.trans hstep) le_rfl (by positivity) (by positivity)

private lemma szasz_integrable_and_summable (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf : SzaszDurrmeyerAdmissible f) {x : ℝ} (hx : 0 ≤ x) :
    (∀ j : ℕ, IntegrableOn
        (fun s : ℝ ↦ Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * f s) (Ioi 0)) ∧
      Summable (fun j : ℕ ↦ B.boasBuckPoly j ((n : ℝ) * x) *
        ∫ s in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * f s) := by
  obtain ⟨hm, σ, K, hσ0, hK0, hgrowth⟩ := hf
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnx : 0 ≤ (n : ℝ) * x := mul_nonneg hn_pos.le hx; set k : ℕ := ⌈σ⌉₊
  have hdom : ∀ s ∈ Ioi (0 : ℝ), |f s| ≤ K * (2 * s ^ 0 + s ^ k) := by
    intro s hs; have hs0 : 0 < s := hs
    have hpow : s ^ σ ≤ 1 + s ^ k := by
      rcases le_or_gt s 1 with hs1 | hs1
      · linarith [Real.rpow_le_one hs0.le hs1 hσ0, pow_nonneg hs0.le k]
      · have hle := Real.rpow_le_rpow_of_exponent_le hs1.le (Nat.le_ceil σ)
        rw [Real.rpow_natCast] at hle; linarith
    have := hgrowth s hs; have : 1 + s ^ σ ≤ 2 * s ^ 0 + s ^ k := by simp; linarith
    nlinarith
  have hdom_pt : ∀ (j : ℕ) (s : ℝ), s ∈ Ioi (0 : ℝ) →
      ‖Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * f s‖ ≤
        K * (2 * (Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * s ^ 0) +
          Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * s ^ k) := by
    intro j s hs; have hs0 : 0 < s := hs
    have hw : 0 ≤ Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    have := mul_le_mul_of_nonneg_left (hdom s hs) hw; linarith [show
      Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * (K * (2 * s ^ 0 + s ^ k)) =
      K * (2 * (Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * s ^ 0) +
        Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * s ^ k) by ring]
  have hint_dom : ∀ j : ℕ, IntegrableOn
      (fun s : ℝ ↦ K * (2 * (Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * s ^ 0) +
        Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * s ^ k)) (Ioi 0) :=
    fun j ↦ (((szasz_exp_integral_pow hn j 0).1.const_mul 2).add
      (szasz_exp_integral_pow hn j k).1).const_mul K
  refine ⟨fun j ↦ (hint_dom j).mono' (by measurability)
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ hdom_pt j s hs), ?_⟩
  set C_dom : ℝ := K * (2 * (1 / (n : ℝ)) + (2 : ℝ) ^ k * (k : ℝ) ^ k * (1 / (n : ℝ)) ^ (k + 1))
  set C_pow : ℝ := K * ((2 : ℝ) ^ k * (1 / (n : ℝ)) ^ (k + 1))
  refine (((B.summable_boasBuckPoly hnx).mul_left C_dom).add
    ((B.summable_pow_mul_boasBuckPoly k hnx).mul_left C_pow)).of_norm_bounded fun j ↦ ?_
  have hpoly_nn : 0 ≤ B.boasBuckPoly j ((n : ℝ) * x) := B.boasBuckPoly_nonneg hnx; have hval_dom :
      (∫ s in Ioi (0 : ℝ), K *
          (2 * (Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * s ^ 0) +
            Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * s ^ k)) =
        K * (2 * (1 / (n : ℝ)) + (((j + k)! : ℝ) / (j ! : ℝ)) * (1 / (n : ℝ)) ^ (k + 1)) := by
    rw [integral_const_mul,
      integral_add ((szasz_exp_integral_pow hn j 0).1.const_mul 2)
        (szasz_exp_integral_pow hn j k).1,
      integral_const_mul, (szasz_exp_integral_pow hn j 0).2, (szasz_exp_integral_pow hn j k).2]
    simp only [add_zero, zero_add, pow_one]
    rw [div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), one_mul]
  have hjk_le : ((j + k)! : ℝ) / (j ! : ℝ) ≤ (2 : ℝ) ^ k * ((j : ℝ) ^ k + (k : ℝ) ^ k) := by
    have hp2 : (max (j : ℝ) (k : ℝ)) ^ k ≤ (j : ℝ) ^ k + (k : ℝ) ^ k := by
      rcases le_total (j : ℝ) (k : ℝ) with hjk | hjk
      · rw [max_eq_right hjk]; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) j) k]
      · rw [max_eq_left hjk]; linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) k) k]
    have hpow := pow_le_pow_left₀ (by positivity)
      (show (j : ℝ) + (k : ℝ) ≤ 2 * max (j : ℝ) (k : ℝ) by
        linarith [le_max_left (j : ℝ) (k : ℝ), le_max_right (j : ℝ) (k : ℝ)]) k
    rw [mul_pow] at hpow
    exact (factorial_add_div_le j k).trans
      (hpow.trans (mul_le_mul_of_nonneg_left hp2 (by positivity)))
  have habs_int :
      |∫ s in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * f s| ≤
        K * (2 * (1 / (n : ℝ)) + (((j + k)! : ℝ) / (j ! : ℝ)) * (1 / (n : ℝ)) ^ (k + 1)) := by
    rw [← hval_dom]
    exact (norm_integral_le_integral_norm _).trans (integral_mono_ae
      (((hint_dom j).mono' (by measurability) ((ae_restrict_mem measurableSet_Ioi).mono
        fun s hs ↦ hdom_pt j s hs)).norm) (hint_dom j)
      ((ae_restrict_mem measurableSet_Ioi).mono fun s hs ↦ hdom_pt j s hs))
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpoly_nn]
  calc B.boasBuckPoly j ((n : ℝ) * x) *
          |∫ s in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * f s|
      ≤ B.boasBuckPoly j ((n : ℝ) * x) * (K * (2 * (1 / (n : ℝ)) +
          ((2 : ℝ) ^ k * ((j : ℝ) ^ k + (k : ℝ) ^ k)) * (1 / (n : ℝ)) ^ (k + 1))) := by
        refine mul_le_mul_of_nonneg_left (habs_int.trans ?_) hpoly_nn; gcongr
    _ = C_dom * B.boasBuckPoly j ((n : ℝ) * x) +
          C_pow * ((j : ℝ) ^ k * B.boasBuckPoly j ((n : ℝ) * x)) := by
        dsimp only [C_dom, C_pow]; ring

/-- Positivity of `szaszDurrmeyerOp` on nonnegative functions. -/
theorem szaszDurrmeyerOp_nonneg (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n)
    {f : ℝ → ℝ} (hf_nn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ f s) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ szaszDurrmeyerOp B n f x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn; rw [szaszDurrmeyerOp_def]
  refine mul_nonneg (div_nonneg hn_pos.le (B.denom_pos hn hx).le) (tsum_nonneg fun j ↦
    mul_nonneg (B.boasBuckPoly_nonneg (mul_nonneg hn_pos.le hx))
      (setIntegral_nonneg measurableSet_Ioi fun s hs ↦ ?_))
  have hs0 : 0 < s := hs; exact mul_nonneg (by positivity) (hf_nn s hs)

/-- Monotonicity of `szaszDurrmeyerOp` on admissible functions. -/
theorem szaszDurrmeyerOp_mono (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n)
    {f g : ℝ → ℝ} (hf : SzaszDurrmeyerAdmissible f) (hg : SzaszDurrmeyerAdmissible g)
    {x : ℝ} (hx : 0 ≤ x) (hfg : ∀ s ∈ Ioi (0 : ℝ), f s ≤ g s) :
    szaszDurrmeyerOp B n f x ≤ szaszDurrmeyerOp B n g x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨hint_f, hsum_f⟩ := szasz_integrable_and_summable B hn hf hx
  obtain ⟨hint_g, hsum_g⟩ := szasz_integrable_and_summable B hn hg hx
  rw [szaszDurrmeyerOp_def, szaszDurrmeyerOp_def]
  refine mul_le_mul_of_nonneg_left (hsum_f.tsum_le_tsum (fun j ↦ ?_) hsum_g)
    (div_nonneg hn_pos.le (B.denom_pos hn hx).le)
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (hint_f j) (hint_g j) measurableSet_Ioi
    fun s hs ↦ ?_) (B.boasBuckPoly_nonneg (mul_nonneg hn_pos.le hx))
  have hs0 : 0 < s := hs; exact mul_le_mul_of_nonneg_left (hfg s hs) (by positivity)

private lemma szaszDurrmeyerOp_linear_comb (B : BoasBuckSetup) {n : ℕ} (hn : 1 ≤ n)
    {f g : ℝ → ℝ} (hf : SzaszDurrmeyerAdmissible f) (hg : SzaszDurrmeyerAdmissible g)
    (a b : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    szaszDurrmeyerOp B n (fun s : ℝ ↦ a * f s + b * g s) x =
      a * szaszDurrmeyerOp B n f x + b * szaszDurrmeyerOp B n g x := by
  obtain ⟨hint_f, hsum_f⟩ := szasz_integrable_and_summable B hn hf hx
  obtain ⟨hint_g, hsum_g⟩ := szasz_integrable_and_summable B hn hg hx
  rw [szaszDurrmeyerOp_def, szaszDurrmeyerOp_def, szaszDurrmeyerOp_def]
  have hterm :
      (fun j : ℕ ↦ B.boasBuckPoly j ((n : ℝ) * x) *
        ∫ s in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) *
          (a * f s + b * g s)) =
      fun j : ℕ ↦
        a * (B.boasBuckPoly j ((n : ℝ) * x) *
          ∫ s in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * f s) +
        b * (B.boasBuckPoly j ((n : ℝ) * x) *
          ∫ s in Ioi (0 : ℝ), Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * g s) := by
    ext j
    have hfun : EqOn
        (fun s : ℝ ↦ Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) *
          (a * f s + b * g s))
        (fun s : ℝ ↦ a * (Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * f s) +
          b * (Real.exp (-(n : ℝ) * s) * (((n : ℝ) * s) ^ j / (j ! : ℝ)) * g s)) (Ioi 0) :=
      fun s _ ↦ by ring
    rw [setIntegral_congr_fun measurableSet_Ioi hfun,
      integral_add ((hint_f j).const_mul a) ((hint_g j).const_mul b),
      integral_const_mul, integral_const_mul]; ring
  rw [hterm, (hsum_f.mul_left a).tsum_add (hsum_g.mul_left b),
    hsum_f.tsum_mul_left a, hsum_g.tsum_mul_left b]; ring

private lemma exists_unif_quad_bound_on_Icc_s {g : ℝ → ℝ} {R ε : ℝ}
    (hg_cont : ContinuousOn g (Icc 0 (R + 1))) (hε : 0 < ε) :
    ∃ K > 0, ∃ δ > 0, (∀ y ∈ Icc (0 : ℝ) (R + 1), |g y| ≤ K) ∧
      ∀ x ∈ Icc (0 : ℝ) (R + 1), ∀ s ∈ Icc (0 : ℝ) (R + 1),
        |g s - g x| ≤ ε + (2 * K / δ ^ 2) * (s - x) ^ 2 := by
  obtain ⟨K₀, hK₀⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := R + 1)).exists_bound_of_continuousOn hg_cont
  set K : ℝ := max K₀ 1
  have hK_bound : ∀ y ∈ Icc (0 : ℝ) (R + 1), |g y| ≤ K := fun y hy ↦ by
    have hb := (hK₀ y hy).trans (le_max_left K₀ 1); rwa [Real.norm_eq_abs] at hb
  have huc := EMetric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0 : ℝ)) (b := R + 1)).uniformContinuousOn_of_continuous hg_cont)
  obtain ⟨δ_e, hδ_e, hδ_uc⟩ := huc (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨δ, hδ0, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ δ_e := by
    rcases eq_top_or_lt_top δ_e with rfl | hδ_top
    · exact ⟨1, zero_lt_one, le_top⟩
    · exact ⟨δ_e.toReal, ENNReal.toReal_pos hδ_e.ne' hδ_top.ne,
        (ENNReal.ofReal_toReal hδ_top.ne).le⟩
  refine ⟨K, lt_of_lt_of_le zero_lt_one (le_max_right _ _), δ, hδ0, hK_bound, fun x hx s hs ↦ ?_⟩
  rcases lt_or_ge |s - x| δ with hlt_sx | hge_sx
  · have hed : edist s x < δ_e := lt_of_lt_of_le (by
      rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ0, Real.dist_eq]; exact hlt_sx) hδ_le
    have hlt := hδ_uc hs hx hed
    rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε, Real.dist_eq] at hlt
    have hnn : 0 ≤ (2 * K / δ ^ 2) * (s - x) ^ 2 := by positivity
    linarith
  · have h1_le : 1 ≤ (s - x) ^ 2 / δ ^ 2 :=
      (one_le_div (sq_pos_of_pos hδ0)).mpr (sq_le_sq.mpr (by rwa [abs_of_pos hδ0]))
    have hmul := mul_le_mul_of_nonneg_left h1_le (by positivity : 0 ≤ 2 * K)
    have hrew : 2 * K * ((s - x) ^ 2 / δ ^ 2) = (2 * K / δ ^ 2) * (s - x) ^ 2 := by ring
    linarith [abs_sub (g s) (g x), hK_bound s hs, hK_bound x hx]

private lemma exists_quad_majorant_on_Icc_s {f : ℝ → ℝ} (hf2 : MemPolyGrowth 2 f)
    {R : ℝ} (hR1 : 1 ≤ R) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ C > 0, ∀ x ∈ Icc (0 : ℝ) R, ∀ s : ℝ, 0 ≤ s → |f s - f x| ≤ ε₀ + C * (s - x) ^ 2 := by
  obtain ⟨hcont, M, hM, hgrowth⟩ := hf2
  obtain ⟨K, hK0, δ, hδ0, hK_bound, hIcc⟩ :=
    exists_unif_quad_bound_on_Icc_s (hcont.mono Icc_subset_Ici_self) hε₀
  set C : ℝ := max (2 * K / δ ^ 2) (M * (1 + (R + 1) ^ 2) + K)
  refine ⟨C, by positivity, fun x hx s hs0 ↦ ?_⟩
  have hx_mem : x ∈ Icc (0 : ℝ) (R + 1) := ⟨hx.1, by linarith [hx.2]⟩
  rcases le_or_gt s (R + 1) with hsR1 | hsR1
  · calc |f s - f x| ≤ ε₀ + (2 * K / δ ^ 2) * (s - x) ^ 2 := hIcc x hx_mem s ⟨hs0, hsR1⟩
      _ ≤ ε₀ + C * (s - x) ^ 2 := by gcongr; exact le_max_left _ _
  · have hR1_pos : (1 : ℝ) ≤ R + 1 := by linarith
    have hsx1 : 1 ≤ s - x := by linarith [hx.2]
    have hsx2 : 1 ≤ (s - x) ^ 2 := one_le_pow₀ hsx1
    have hs_le : s ≤ (R + 1) * (s - x) := by nlinarith [hx.1, hx.2]
    have hs_sq : s ^ 2 ≤ (R + 1) ^ 2 * (s - x) ^ 2 := by nlinarith [hx.1, hx.2]
    have hfg : |f s| ≤ M * (1 + s ^ 2) := by simpa [Real.rpow_two] using hgrowth s hs0
    calc |f s - f x| ≤ |f s| + |f x| := abs_sub _ _
      _ ≤ M * (1 + s ^ 2) + K := add_le_add hfg (hK_bound x hx_mem)
      _ ≤ (M * (1 + (R + 1) ^ 2) + K) * (s - x) ^ 2 := by nlinarith
      _ ≤ C * (s - x) ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      _ ≤ ε₀ + C * (s - x) ^ 2 := by linarith

private lemma SzaszDurrmeyerAdmissible.add {f g : ℝ → ℝ}
    (hf : SzaszDurrmeyerAdmissible f) (hg : SzaszDurrmeyerAdmissible g) :
    SzaszDurrmeyerAdmissible (fun s : ℝ ↦ f s + g s) := by
  obtain ⟨hmf, σ₁, K₁, hσ₁, hK₁, hgf⟩ := hf; obtain ⟨hmg, σ₂, K₂, hσ₂, hK₂, hgg⟩ := hg
  refine ⟨hmf.add hmg, max σ₁ σ₂, 2 * (K₁ + K₂), le_max_of_le_left hσ₁, by positivity,
    fun s hs ↦ ?_⟩
  have hs0 : 0 < s := hs
  have h1 : s ^ σ₁ ≤ 1 + s ^ max σ₁ σ₂ := by
    rcases le_or_gt s 1 with hs1 | hs1
    · linarith [Real.rpow_le_one hs0.le hs1 hσ₁, Real.rpow_nonneg hs0.le (max σ₁ σ₂)]
    · linarith [Real.rpow_le_rpow_of_exponent_le hs1.le (le_max_left σ₁ σ₂)]
  have h2 : s ^ σ₂ ≤ 1 + s ^ max σ₁ σ₂ := by
    rcases le_or_gt s 1 with hs1 | hs1
    · linarith [Real.rpow_le_one hs0.le hs1 hσ₂, Real.rpow_nonneg hs0.le (max σ₁ σ₂)]
    · linarith [Real.rpow_le_rpow_of_exponent_le hs1.le (le_max_right σ₁ σ₂)]
  have hpow_nn := Real.rpow_nonneg hs0.le (max σ₁ σ₂); have h_abs := abs_add_le (f s) (g s)
  have hgf' := hgf s hs; have hgg' := hgg s hs; nlinarith

private lemma SzaszDurrmeyerAdmissible.const_mul (c : ℝ) {f : ℝ → ℝ}
    (hf : SzaszDurrmeyerAdmissible f) : SzaszDurrmeyerAdmissible (fun s : ℝ ↦ c * f s) := by
  obtain ⟨hm, σ, K, hσ, hK, hg⟩ := hf
  refine ⟨hm.const_mul c, σ, |c| * K, hσ, by positivity, fun s hs ↦ ?_⟩
  rw [abs_mul]; nlinarith [hg s hs, abs_nonneg c]

private lemma SzaszDurrmeyerAdmissible.abs {f : ℝ → ℝ} (hf : SzaszDurrmeyerAdmissible f) :
    SzaszDurrmeyerAdmissible (fun s : ℝ ↦ |f s|) :=
  let ⟨hm, σ, K, hσ, hK, hg⟩ := hf
  ⟨hm.norm, σ, K, hσ, hK, fun s hs ↦ by rw [abs_abs]; exact hg s hs⟩

/-- Bohman-Korovkin uniform convergence for the Szasz-Durrmeyer operators $\mathcal{B}_n^*(f; x)$
on compact subsets $S \subseteq [0, \infty)$ for $f \in C_\sigma[0, \infty)$ with $0 < \sigma \le 2$
(Section 6 of `arXiv:2503.02243v1`). -/
theorem tendstoUniformlyOn_szaszDurrmeyerOp (B : BoasBuckSetup)
    (hξ1 : Tendsto (fun t : ℝ ↦ deriv B.ξ t / B.ξ t) atTop (𝓝 1))
    (hξ2 : Tendsto (fun t : ℝ ↦ iteratedDeriv 2 B.ξ t / B.ξ t) atTop (𝓝 1))
    (hT1 : 0 ≤ B.T 1) (hU1 : 0 < B.U 1)
    {S : Set ℝ} (hS_sub : S ⊆ Ici 0) (hS_comp : IsCompact S)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ ≤ 2) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ici 0))
    (hf_growth : ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 0 ≤ x → |f x| ≤ K * (1 + x ^ σ)) :
    TendstoUniformlyOn (fun n : ℕ ↦ szaszDurrmeyerOp B n f) f atTop S := by
  obtain ⟨K_f, hKf0, hKf⟩ := hf_growth
  have hf2 : MemPolyGrowth 2 f := by
    refine ⟨hf_cont, 2 * K_f + 1, by positivity, fun x hx ↦ ?_⟩
    have hx2 : 0 ≤ x ^ (2 : ℝ) := Real.rpow_nonneg hx (2 : ℝ)
    have hpow : x ^ σ ≤ 1 + x ^ (2 : ℝ) := by
      rcases le_or_gt x 1 with hx1 | hx1
      · linarith [Real.rpow_le_one hx hx1 hσ0.le]
      · linarith [Real.rpow_le_rpow_of_exponent_le hx1.le hσ2]
    have h1 := mul_le_mul_of_nonneg_left (show 1 + x ^ σ ≤ 2 * (1 + x ^ (2 : ℝ)) by linarith) hKf0
    linarith [hKf x hx]
  have hadm_f : SzaszDurrmeyerAdmissible f :=
    ⟨(hf_cont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi,
      2, hf2.2.choose, zero_le_two, hf2.2.choose_spec.1.le,
      fun s hs ↦ hf2.2.choose_spec.2 s hs.le⟩
  have hadm_1 : SzaszDurrmeyerAdmissible (fun _ : ℝ ↦ 1) :=
    ⟨aestronglyMeasurable_const, 0, 1, le_rfl, zero_le_one,
      fun s _ ↦ by simp [Real.rpow_zero]⟩
  have hadm_id : SzaszDurrmeyerAdmissible (fun s : ℝ ↦ s) :=
    ⟨continuousOn_id.aestronglyMeasurable measurableSet_Ioi, 1, 1, zero_le_one, zero_le_one,
      fun s hs ↦ by have hs0 : 0 < s := hs; rw [Real.rpow_one, one_mul, abs_of_pos hs0]; linarith⟩
  have hadm_sq : SzaszDurrmeyerAdmissible (fun s : ℝ ↦ s ^ 2) :=
    ⟨(continuous_pow 2).continuousOn.aestronglyMeasurable measurableSet_Ioi,
      2, 1, zero_le_two, zero_le_one,
      fun s _ ↦ by rw [Real.rpow_two, one_mul, abs_sq]; linarith⟩
  obtain ⟨R₀, hR₀⟩ := hS_comp.bddAbove
  set R : ℝ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right _ _
  have hS_Icc : S ⊆ Icc 0 R := fun x hx ↦ ⟨hS_sub hx, (hR₀ hx).trans (le_max_left _ _)⟩
  have h_id_unif := tendstoUniformlyOn_boasBuckDurrmeyerOp_id B hξ1 hT1 hU1
    (S := Icc 0 R) isCompact_Icc Icc_subset_Ici_self
  have h_sq_unif := tendstoUniformlyOn_boasBuckDurrmeyerOp_sq B hξ1 hξ2 hT1 hU1
    (S := Icc 0 R) isCompact_Icc Icc_subset_Ici_self
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set ε₀ : ℝ := ε / 2
  have hε₀ : 0 < ε₀ := half_pos hε
  obtain ⟨C, hC0, hpt⟩ := exists_quad_majorant_on_Icc_s hf2 hR1 hε₀
  set δ : ℝ := ε₀ / C
  have hδ0 : 0 < δ := div_pos hε₀ hC0
  have h1_ev := (Metric.tendstoUniformlyOn_iff.mp h_id_unif)
    (δ / (8 * (R + 1))) (by positivity)
  have h2_ev := (Metric.tendstoUniformlyOn_iff.mp h_sq_unif) (δ / 4) (by positivity)
  have hinv1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hinv2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hinv_id : Tendsto (fun n : ℕ ↦ ((2 : ℝ) / (n : ℝ)) * (δ / (8 * (R + 1)))) atTop (𝓝 0) := by
    simpa using
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).mul_const
        (δ / (8 * (R + 1)))
  filter_upwards [eventually_ge_atTop 2, h1_ev, h2_ev,
    hinv1.eventually (gt_mem_nhds (by positivity : 0 < δ / (4 * R ^ 2))),
    hinv2.eventually (gt_mem_nhds (by positivity : 0 < δ / 4)),
    hinv_id.eventually (gt_mem_nhds (by positivity : 0 < δ / 8))] with
    n hn2 h1_n h2_n hn_r2 hn_2 hn_id x hxS
  have hx : x ∈ Icc (0 : ℝ) R := hS_Icc hxS
  have hx0 : 0 ≤ x := hx.1
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have h_e1 : |boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s) x - x| < δ / (8 * (R + 1)) := by
    have h := h1_n x hx
    rwa [Real.dist_eq, abs_sub_comm] at h
  have h_e2 : |boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s ^ 2) x - x ^ 2| < δ / 4 := by
    have h := h2_n x hx
    rwa [Real.dist_eq, abs_sub_comm] at h
  have hadm_diff : SzaszDurrmeyerAdmissible (fun s : ℝ ↦ f s - f x) := by
    rw [show (fun s : ℝ ↦ f s - f x) = fun s : ℝ ↦ f s + (-f x) * 1 by ext s; ring]
    exact hadm_f.add (hadm_1.const_mul (-f x))
  have hadm_q : SzaszDurrmeyerAdmissible (fun s : ℝ ↦ (s - x) ^ 2) := by
    rw [show (fun s : ℝ ↦ (s - x) ^ 2) = fun s : ℝ ↦ s ^ 2 + ((-2 * x) * s + x ^ 2 * 1) by
      ext s; ring]
    exact hadm_sq.add ((hadm_id.const_mul (-2 * x)).add (hadm_1.const_mul (x ^ 2)))
  have hq_val : szaszDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x =
      (((n : ℝ) - 1) / (n : ℝ)) * (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s ^ 2) x - x ^ 2) +
        (2 / (n : ℝ) - 2 * x) * (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s) x - x) +
        (2 / (n : ℝ) ^ 2 - (1 / (n : ℝ)) * x ^ 2) := by
    rw [show (fun s : ℝ ↦ (s - x) ^ 2) =
          fun s : ℝ ↦ 1 * (s ^ 2 + (-2 * x) * s) + (x ^ 2) * 1 by ext s; ring,
      szaszDurrmeyerOp_linear_comb B hn1
        (hadm_sq.add (hadm_id.const_mul (-2 * x))) hadm_1 1 (x ^ 2) hx0,
      one_mul,
      show (fun s : ℝ ↦ s ^ 2 + -2 * x * s) = fun s : ℝ ↦ 1 * s ^ 2 + (-2 * x) * s by ext s; ring,
      szaszDurrmeyerOp_linear_comb B hn1 hadm_sq hadm_id 1 (-2 * x) hx0,
      one_mul, szaszDurrmeyerOp_sq B hn1 hx0, szaszDurrmeyerOp_id B hn1 hx0,
      szaszDurrmeyerOp_one B hn1 hx0, boasBuckDurrmeyerOp_id_eq_vermaSucuOp B hn1 hx0,
      boasBuckDurrmeyerOp_sq_eq_vermaSucuOp B hn2 hx0]
    have hn_sub1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2; linarith
    field_simp [hn_pos.ne', hn_sub1.ne']; ring
  have hq_le : szaszDurrmeyerOp B n (fun s : ℝ ↦ (s - x) ^ 2) x < δ := by
    have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn2
    have hcoeff1 : |((n : ℝ) - 1) / (n : ℝ)| ≤ 1 := by
      rw [abs_of_pos (div_pos (by linarith) hn_pos), div_le_one hn_pos]; linarith
    have hcoeff2 : |2 / (n : ℝ) - 2 * x| ≤ 2 / (n : ℝ) + 2 * (R + 1) := by
      calc |2 / (n : ℝ) - 2 * x| ≤ |2 / (n : ℝ)| + |2 * x| := abs_sub _ _
        _ = 2 / (n : ℝ) + 2 * x := by
            rw [abs_of_pos (by positivity), abs_of_nonneg (by linarith)]
        _ ≤ 2 / (n : ℝ) + 2 * (R + 1) := by linarith [hx.2]
    have hx2_le : x ^ 2 ≤ R ^ 2 := by nlinarith [hx.1, hx.2]
    have htail_q : |2 / (n : ℝ) ^ 2 - (1 / (n : ℝ)) * x ^ 2| ≤ δ / 4 := by
      have hnonneg_t : 0 ≤ (1 / (n : ℝ)) * x ^ 2 := by positivity
      have hR2_pos : 0 < 4 * R ^ 2 := by positivity
      have hterm_x2 : (1 / (n : ℝ)) * x ^ 2 ≤ δ / 4 := by
        calc (1 / (n : ℝ)) * x ^ 2 ≤ (δ / (4 * R ^ 2)) * R ^ 2 :=
              mul_le_mul hn_r2.le hx2_le (sq_nonneg x) (by positivity)
          _ = δ / 4 := by field_simp [hR2_pos.ne']
      exact abs_le.mpr ⟨by linarith [show (0 : ℝ) < 2 / (n : ℝ) ^ 2 by positivity], by linarith⟩
    have h_p1 : |((n : ℝ) - 1) / (n : ℝ)| *
        |boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s ^ 2) x - x ^ 2| ≤ δ / 4 :=
      (mul_le_mul hcoeff1 h_e2.le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h_p2 : |2 / (n : ℝ) - 2 * x| *
        |boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s) x - x| < δ / 8 + δ / 4 := by
      have hmul := mul_le_mul hcoeff2 h_e1.le (abs_nonneg _) (by positivity)
      have hR1_ne : R + 1 ≠ 0 := by linarith
      have h2R : 2 * (R + 1) * (δ / (8 * (R + 1))) = δ / 4 := by field_simp [hR1_ne]; ring
      nlinarith
    rw [hq_val]
    have hle_abs := le_abs_self
      ((((n : ℝ) - 1) / (n : ℝ)) * (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s ^ 2) x - x ^ 2) +
        (2 / (n : ℝ) - 2 * x) * (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s) x - x) +
        (2 / (n : ℝ) ^ 2 - (1 / (n : ℝ)) * x ^ 2))
    have htri := abs_add_le
      ((((n : ℝ) - 1) / (n : ℝ)) * (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s ^ 2) x - x ^ 2) +
        (2 / (n : ℝ) - 2 * x) * (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s) x - x))
      (2 / (n : ℝ) ^ 2 - (1 / (n : ℝ)) * x ^ 2)
    have htri1 := abs_add_le
      ((((n : ℝ) - 1) / (n : ℝ)) * (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s ^ 2) x - x ^ 2))
      ((2 / (n : ℝ) - 2 * x) * (boasBuckDurrmeyerOp B n (fun s : ℝ ↦ s) x - x))
    rw [abs_mul, abs_mul] at htri1; linarith
  have hmono := szaszDurrmeyerOp_mono B hn1 hadm_diff.abs
    ((hadm_1.const_mul ε₀).add (hadm_q.const_mul C)) hx0
    (fun s hs ↦ by rw [mul_one]; exact hpt x hx s hs.le)
  rw [szaszDurrmeyerOp_linear_comb B hn1 hadm_1 hadm_q ε₀ C hx0,
    szaszDurrmeyerOp_one B hn1 hx0, mul_one] at hmono
  have hlin_sub : szaszDurrmeyerOp B n (fun s : ℝ ↦ f s - f x) x =
      szaszDurrmeyerOp B n f x - f x := by
    rw [show (fun s : ℝ ↦ f s - f x) = fun s : ℝ ↦ 1 * f s + (-f x) * 1 by ext s; ring,
      szaszDurrmeyerOp_linear_comb B hn1 hadm_f hadm_1 1 (-f x) hx0,
      one_mul, szaszDurrmeyerOp_one B hn1 hx0]; ring
  have hle_pos := szaszDurrmeyerOp_mono B hn1 hadm_diff hadm_diff.abs hx0
    fun s _ ↦ le_abs_self (f s - f x)
  have hle_neg := szaszDurrmeyerOp_mono B hn1 (hadm_diff.const_mul (-1)) hadm_diff.abs hx0
    fun s _ ↦ by linarith [neg_le_abs (f s - f x)]
  rw [show (fun s : ℝ ↦ (-1 : ℝ) * (f s - f x)) = fun s : ℝ ↦ (-1) * (f s - f x) + 0 * 1 by
      ext s; ring, szaszDurrmeyerOp_linear_comb B hn1 hadm_diff hadm_1 (-1) 0 hx0,
    zero_mul, add_zero, neg_one_mul] at hle_neg
  have habs_op : |szaszDurrmeyerOp B n f x - f x| ≤
      szaszDurrmeyerOp B n (fun s : ℝ ↦ |f s - f x|) x := by
    rw [← hlin_sub, abs_le]; exact ⟨by linarith, hle_pos⟩
  have hC_lt := mul_lt_mul_of_pos_left hq_le hC0
  have hCδ : C * δ = ε₀ := mul_div_cancel₀ ε₀ hC0.ne'
  have hε_half : ε₀ + ε₀ = ε := by dsimp only [ε₀]; ring
  rw [Real.dist_eq, abs_sub_comm]; linarith

end Papers.arxiv_2503_02243

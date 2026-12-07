module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chee-Khian Sim, "A First Order Algorithm on
   an Optimization Problem with Improved Convergence when Problem is Convex", arXiv:2508.13302,
   https://arxiv.org/abs/2508.13302. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2508_13302.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Key Lyapunov Inequality and Non-Asymptotic Iteration Complexity of Algorithm mFISTA

Formalizes Lemma 4.1 (line 636), its telescoping summation (Equation (26), line 723), Theorem 4.2
(line 731) establishing `\mathcal{O}(n^{-1/2})` complexity in the general nonconvex case and
`\mathcal{O}(n^{-3/2})` complexity in the convex case, and Remark 4.3 (line 775) establishing
`\mathcal{O}(n^{-2})` objective-value convergence and `\mathcal{O}(\epsilon^{-1/2})` iteration
complexity from Chee-Khian Sim, *A First Order Algorithm on an Optimization Problem with Improved
Convergence when Problem is Convex* (`arXiv:2508.13302`, Section 4).

## Main declarations

* `Papers.arxiv_2508_13302.key_inequality`: one-step weighted Lyapunov inequality (Lemma 4.1).
* `Papers.arxiv_2508_13302.sum_key_inequality`: telescoping sum of Lemma 4.1 from `k = 2` to `n`.
* `Papers.arxiv_2508_13302.nonconvex_grad_norm_rate`: Theorem 4.2 `\mathcal{O}(n^{-1/2})`
  gradient residual rate in the general nonconvex setting.
* `Papers.arxiv_2508_13302.convex_grad_norm_rate`: Theorem 4.2 `\mathcal{O}(n^{-3/2})`
  gradient residual rate when `f` is convex on `\Omega`.
* `Papers.arxiv_2508_13302.convex_objective_gap_rate`,
  `Papers.arxiv_2508_13302.convex_objective_gap_iteration_complexity`: Remark 4.3
  `\mathcal{O}(n^{-2})` objective gap rate and `\mathcal{O}(\epsilon^{-1/2})` iteration
  complexity when `f` is convex on `\Omega`.

## Source correspondence

Read against `NonconvexFISTA_Ver6.tex`:

* Lemma 4.1 (line 636), Eq. (20) (line 638): `key_inequality`.
* Eq. (26) (line 723): `sum_key_inequality`.
* Theorem 4.2 (line 731): `nonconvex_grad_norm_rate`, `convex_grad_norm_rate`.
* Remark 4.3 (line 775): `convex_objective_gap_rate`,
  `convex_objective_gap_iteration_complexity`.

## Formalization notes

In `NonconvexFISTA_Ver6.tex`, Lemma 4.1 (line 641) and Equation (26) (line 726) print
`\|y^\ast - y_k\|^2` instead of `\|y^\ast - x_k\|^2` in the coefficient of
`\frac{\underline{m} - L_k}{2} a_{k-1}`. The corrected `\|y^\ast - x_k\|^2` term follows directly
from Equation (24) and Proposition 3.3, and since `\|x_k - y^\ast\| \le 4C` for all `k \ge 1`
(replacing `2C^2` by `8C^2` in Equation (28)), all complexity theorems remain unchanged. See
`README.md` (`## Formalization Notes`) and
`Papers.arxiv_2508_13302.key_inequality_printed_counterexample`.
-/

public section

open Filter Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2508_13302

section FiniteSums

private lemma sum_Icc_two_sub (g : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, (g (k - 1) - g (k - 2)) = g (n - 1) - g 0 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), ih,
      show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega]
    ring

private lemma sum_Icc_two_sub_shift (g : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, (g k - g (k - 1)) = g n - g 1 := by
  have ht := sum_Icc_two_sub (fun m ↦ g (m + 1)) hn
  have hrew : ∀ k ∈ Finset.Icc 2 n, g k - g (k - 1) = g (k - 1 + 1) - g (k - 2 + 1) := by
    intro k hk
    have hk2 := (Finset.mem_Icc.1 hk).1
    rw [show k - 1 + 1 = k by omega, show k - 2 + 1 = k - 1 by omega]
  rw [Finset.sum_congr rfl hrew, ht, show n - 1 + 1 = n by omega, zero_add]

private lemma sum_Icc_div_two_mul (a b c : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.Icc 2 n, (a k / 2) * b k * c k =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 2 n, a k * b k * c k := by
  have hrew : ∑ k ∈ Finset.Icc 2 n, (a k / 2) * b k * c k =
      ∑ k ∈ Finset.Icc 2 n, (a k * b k * c k) / 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrew, ← Finset.sum_div, div_eq_mul_inv, one_div, mul_comm]

private lemma sum_Icc_two_le_sq {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, (k : ℝ) ≤ (n : ℝ) ^ 2 := by
  have hle : ∑ k ∈ Finset.Icc 2 n, (k : ℝ) ≤ ∑ _k ∈ Finset.Icc 2 n, (n : ℝ) :=
    Finset.sum_le_sum fun _ hk ↦ Nat.cast_le.2 (Finset.mem_Icc.1 hk).2
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul] at hle
  have hcard : ((n + 1 - 2 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 (by omega)
  nlinarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]

private lemma six_mul_sum_Icc_two_sq {n : ℕ} (hn : 2 ≤ n) :
    6 * ∑ k ∈ Finset.Icc 2 n, (k : ℝ) ^ 2 =
      (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) - 6 := by
  induction n, hn using Nat.le_induction with
  | base => simp [Finset.Icc_self]; norm_num
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1), mul_add, ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma cube_div_six_le_sum_Icc_two_sq {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 3 / 6 ≤ ∑ k ∈ Finset.Icc 2 n, (k : ℝ) ^ 2 := by
  have h6 := six_mul_sum_Icc_two_sq hn
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
  have h1 : 0 ≤ (n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + (n : ℝ) - 6 := by nlinarith
  linarith [show (n : ℝ) * ((n : ℝ) + 1) * (2 * (n : ℝ) + 1) - 6 =
    (n : ℝ) ^ 3 + ((n : ℝ) ^ 3 + 3 * (n : ℝ) ^ 2 + (n : ℝ) - 6) by ring]

private lemma exists_le_six_mul_div_cube_of_sum_sq_le {g : ℕ → ℝ} (hg : ∀ k, 0 ≤ g k)
    {n : ℕ} (hn : 2 ≤ n) {R : ℝ}
    (hsum : ∑ k ∈ Finset.Icc 2 n, (k : ℝ) ^ 2 * g k ≤ R) :
    ∃ k0 ∈ Finset.Icc 2 n, g k0 ≤ 6 * R / (n : ℝ) ^ 3 := by
  obtain ⟨k0, hk0_mem, hk0_min⟩ := Finset.exists_min_image (Finset.Icc 2 n) g
    (Finset.nonempty_Icc.2 hn)
  have hmin_sum : g k0 * ∑ k ∈ Finset.Icc 2 n, (k : ℝ) ^ 2 ≤
      ∑ k ∈ Finset.Icc 2 n, (k : ℝ) ^ 2 * g k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    calc g k0 * (k : ℝ) ^ 2 ≤ g k * (k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (hk0_min k hk) (sq_nonneg _)
      _ = (k : ℝ) ^ 2 * g k := by ring
  have h1 : g k0 * ((n : ℝ) ^ 3 / 6) ≤ R :=
    (mul_le_mul_of_nonneg_left (cube_div_six_le_sum_Icc_two_sq hn) (hg k0)).trans
      (hmin_sum.trans hsum)
  refine ⟨k0, hk0_mem, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  rw [le_div_iff₀ (by positivity)]
  linarith

private lemma nesterovWeight_sub_one_le {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.nesterovWeight (k - 1) ≤ (k : ℝ) := by
  have h := nesterovWeight_le_one_add (k - 1)
  have hcast : (1 : ℝ) + ((k - 1 : ℕ) : ℝ) = (k : ℝ) := by
    rw [Nat.cast_sub hk, Nat.cast_one]; ring
  linarith

private lemma quarter_sq_le_nesterovWeight_sq {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ 2 / 16 ≤ TauCeti.nesterovWeight (k - 1) ^ 2 := by
  have h := nesterovWeight_ge_quarter_add_one (k - 1)
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
    rw [Nat.cast_sub hk, Nat.cast_one]; ring
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  nlinarith

private lemma rpow_neg_half_sq {x : ℝ} (hx : 0 < x) :
    (x ^ (-(1 : ℝ) / 2)) ^ 2 = x⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  norm_num
  exact Real.rpow_neg_one x

end FiniteSums

section LyapunovAndRates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Lemma 4.1**: One-step weighted Lyapunov inequality for Algorithm mFISTA (`k ≥ 2`)
relative to any reference point `yStar ∈ dom h`. -/
theorem key_inequality {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ} {y₀ : H}
    {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    {k : ℕ} (hk : 2 ≤ k) {yStar : H} (hyStar : h yStar ≠ ⊤) :
    TauCeti.nesterovWeight (k - 1) ^ 2 *
        (TauCeti.compositeObj f h (y k) - TauCeti.compositeObj f h yStar) -
      TauCeti.nesterovWeight (k - 2) ^ 2 *
        (TauCeti.compositeObj f h (y (k - 1)) - TauCeti.compositeObj f h yStar) +
      (Lseq k / 2) * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - y (k - 1)‖ ^ 2 +
      L * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 ≤
      2 * L * (‖TauCeti.nesterovWeight (k - 2) • (y (k - 1) - y (k - 2)) + y (k - 2) - yStar‖ ^ 2 -
          ‖TauCeti.nesterovWeight (k - 1) • (y k - y (k - 1)) + y (k - 1) - yStar‖ ^ 2) +
        ((lowerCurvatureModulus f Ω - Lseq k) / 2) * TauCeti.nesterovWeight (k - 1) *
          ‖yStar - x k‖ ^ 2 +
        (Lseq k / 2) * TauCeti.nesterovWeight (k - 1) * ‖y (k - 1) - yStar‖ ^ 2 := by
  have hk1 : 1 ≤ k := by omega
  set a1 := TauCeti.nesterovWeight (k - 1)
  set a2 := TauCeti.nesterovWeight (k - 2)
  have ha1_pos : 0 < a1 := TauCeti.nesterovWeight_pos (k - 1)
  have ha1_ge1 : 1 ≤ a1 := TauCeti.one_le_nesterovWeight (k - 1)
  have hrec : a1 ^ 2 - a1 = a2 ^ 2 := by
    simpa [a1, a2, show k - 1 = (k - 2) + 1 by omega] using TauCeti.nesterovWeight_sq_sub (k - 2)
  have h20 := convexity_fk_bound hs hp hy₀ hk1 (hs.y_mem_dom hy₀ (k - 1))
  simp only [↓reduceIte, zero_mul, sub_zero] at h20
  have h21_raw := convexity_fk_bound hs hp hy₀ hk1 hyStar
  have h21_tail : -((@ite ℝ (yStar = y (k - 1)) (Classical.propDecidable _) 0
      ((Lseq k - lowerCurvatureModulus f Ω) / 2)) * ‖yStar - x k‖ ^ 2) ≤
      ((lowerCurvatureModulus f Ω - Lseq k) / 2) * ‖yStar - x k‖ ^ 2 := by
    split_ifs
    · have hLk_le := hs.Lseq_le_lowerCurvatureModulus hp hy₀ hk1
      rw [zero_mul, neg_zero]
      exact mul_nonneg (by linarith) (sq_nonneg _)
    · linarith [show -((Lseq k - lowerCurvatureModulus f Ω) / 2 * ‖yStar - x k‖ ^ 2) =
        (lowerCurvatureModulus f Ω - Lseq k) / 2 * ‖yStar - x k‖ ^ 2 by ring]
  have h20_mul := mul_le_mul_of_nonneg_left h20 (sub_nonneg.2 ha1_ge1)
  have hcomb1 : a1 * (perturbedQuad f (Lseq k) (y (k - 1)) (y k) + (h (y k)).toReal -
      perturbedQuad f (Lseq k) (y (k - 1)) yStar - (h yStar).toReal) -
      (a1 - 1) * (perturbedQuad f (Lseq k) (y (k - 1)) (y (k - 1)) + (h (y (k - 1))).toReal -
        perturbedQuad f (Lseq k) (y (k - 1)) yStar - (h yStar).toReal) +
      L * a1 * ‖y k - x k‖ ^ 2 ≤
      2 * L * ((a1 - 1) * (‖y (k - 1) - x k‖ ^ 2 - ‖y (k - 1) - y k‖ ^ 2) +
        (‖x k - yStar‖ ^ 2 - ‖y k - yStar‖ ^ 2)) +
      ((lowerCurvatureModulus f Ω - Lseq k) / 2) * ‖yStar - x k‖ ^ 2 := by
    rw [norm_sub_rev yStar (x k), norm_sub_rev yStar (y k)] at h21_raw
    rw [norm_sub_rev yStar (x k)] at h21_tail
    rw [norm_sub_rev yStar (x k)]
    linarith
  have hcomb2 := mul_le_mul_of_nonneg_left hcomb1 ha1_pos.le
  have hmom := technical_momentum_bound hs hp hy₀ hk (hp.dom_subset hyStar)
  have hL := hp.lip_nonneg
  have hlhs_eq : a1 * (a1 * (perturbedQuad f (Lseq k) (y (k - 1)) (y k) + (h (y k)).toReal -
      perturbedQuad f (Lseq k) (y (k - 1)) yStar - (h yStar).toReal) -
      (a1 - 1) * (perturbedQuad f (Lseq k) (y (k - 1)) (y (k - 1)) + (h (y (k - 1))).toReal -
        perturbedQuad f (Lseq k) (y (k - 1)) yStar - (h yStar).toReal) +
      L * a1 * ‖y k - x k‖ ^ 2) =
      a1 ^ 2 * (TauCeti.compositeObj f h (y k) - TauCeti.compositeObj f h yStar) -
        a2 ^ 2 * (TauCeti.compositeObj f h (y (k - 1)) - TauCeti.compositeObj f h yStar) +
        (Lseq k / 2) * a1 ^ 2 * ‖y k - y (k - 1)‖ ^ 2 -
        (Lseq k / 2) * a1 * ‖y (k - 1) - yStar‖ ^ 2 + L * a1 ^ 2 * ‖y k - x k‖ ^ 2 := by
    simp only [perturbedQuad_def, TauCeti.compositeObj_def, sub_self, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    rw [norm_sub_rev yStar (y (k - 1))]
    linear_combination
      (-(f (y (k - 1)) + (h (y (k - 1))).toReal - f yStar - (h yStar).toReal)) * hrec
  have hrhs_bound : a1 * (2 * L * ((a1 - 1) * (‖y (k - 1) - x k‖ ^ 2 - ‖y (k - 1) - y k‖ ^ 2) +
      (‖x k - yStar‖ ^ 2 - ‖y k - yStar‖ ^ 2)) +
      ((lowerCurvatureModulus f Ω - Lseq k) / 2) * ‖yStar - x k‖ ^ 2) ≤
      2 * L * (‖a2 • (y (k - 1) - y (k - 2)) + y (k - 2) - yStar‖ ^ 2 -
        ‖a1 • (y k - y (k - 1)) + y (k - 1) - yStar‖ ^ 2) +
      ((lowerCurvatureModulus f Ω - Lseq k) / 2) * a1 * ‖yStar - x k‖ ^ 2 := by
    nlinarith [hmom]
  linarith

/-- Telescoping summation of Lemma 4.1 from `k = 2` to `n` (`n ≥ 2`) (Equation (26)). -/
theorem sum_key_inequality {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ} {y₀ : H}
    {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    {n : ℕ} (hn : 2 ≤ n) {yStar : H} (hyStar : h yStar ≠ ⊤) :
    TauCeti.nesterovWeight (n - 1) ^ 2 *
        (TauCeti.compositeObj f h (y n) - TauCeti.compositeObj f h yStar) -
      (TauCeti.compositeObj f h (y 1) - TauCeti.compositeObj f h yStar) +
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 2 n,
        Lseq k * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - y (k - 1)‖ ^ 2 +
      L * ∑ k ∈ Finset.Icc 2 n,
        TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 ≤
      2 * L * (‖(y 1 - y 0) + y 0 - yStar‖ ^ 2 -
          ‖TauCeti.nesterovWeight (n - 1) • (y n - y (n - 1)) + y (n - 1) - yStar‖ ^ 2) +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 2 n,
          (lowerCurvatureModulus f Ω - Lseq k) * TauCeti.nesterovWeight (k - 1) *
            ‖yStar - x k‖ ^ 2 +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 2 n,
          Lseq k * TauCeti.nesterovWeight (k - 1) * ‖y (k - 1) - yStar‖ ^ 2 := by
  have hsum : ∑ k ∈ Finset.Icc 2 n,
      (TauCeti.nesterovWeight (k - 1) ^ 2 *
        (TauCeti.compositeObj f h (y k) - TauCeti.compositeObj f h yStar) -
      TauCeti.nesterovWeight (k - 2) ^ 2 *
        (TauCeti.compositeObj f h (y (k - 1)) - TauCeti.compositeObj f h yStar) +
      (Lseq k / 2) * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - y (k - 1)‖ ^ 2 +
      L * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2) ≤
      ∑ k ∈ Finset.Icc 2 n,
      (2 * L * (‖TauCeti.nesterovWeight (k - 2) • (y (k - 1) - y (k - 2)) + y (k - 2) - yStar‖ ^ 2 -
          ‖TauCeti.nesterovWeight (k - 1) • (y k - y (k - 1)) + y (k - 1) - yStar‖ ^ 2) +
        ((lowerCurvatureModulus f Ω - Lseq k) / 2) * TauCeti.nesterovWeight (k - 1) *
          ‖yStar - x k‖ ^ 2 +
        (Lseq k / 2) * TauCeti.nesterovWeight (k - 1) * ‖y (k - 1) - yStar‖ ^ 2) :=
    Finset.sum_le_sum fun k hk ↦ key_inequality hs hp hy₀ (Finset.mem_Icc.1 hk).1 hyStar
  have htel1 := sum_Icc_two_sub_shift (fun m ↦ TauCeti.nesterovWeight (m - 1) ^ 2 *
    (TauCeti.compositeObj f h (y m) - TauCeti.compositeObj f h yStar)) hn
  simp only [Nat.sub_self, TauCeti.nesterovWeight_zero, one_pow, one_mul, Nat.sub_sub] at htel1
  have htel2 : ∑ k ∈ Finset.Icc 2 n,
      (2 * L * (‖TauCeti.nesterovWeight (k - 2) • (y (k - 1) - y (k - 2)) + y (k - 2) - yStar‖ ^ 2 -
        ‖TauCeti.nesterovWeight (k - 1) • (y k - y (k - 1)) + y (k - 1) - yStar‖ ^ 2)) =
      2 * L * (‖(y 1 - y 0) + y 0 - yStar‖ ^ 2 -
        ‖TauCeti.nesterovWeight (n - 1) • (y n - y (n - 1)) + y (n - 1) - yStar‖ ^ 2) := by
    rw [← Finset.mul_sum]; congr 1
    have ht := sum_Icc_two_sub_shift (fun m ↦
      -‖TauCeti.nesterovWeight (m - 1) • (y m - y (m - 1)) + y (m - 1) - yStar‖ ^ 2) hn
    simp only [Nat.sub_self, TauCeti.nesterovWeight_zero, one_smul, Nat.sub_sub] at ht
    have hrew : ∀ k ∈ Finset.Icc 2 n,
        ‖TauCeti.nesterovWeight (k - 2) • (y (k - 1) - y (k - 2)) + y (k - 2) - yStar‖ ^ 2 -
          ‖TauCeti.nesterovWeight (k - 1) • (y k - y (k - 1)) + y (k - 1) - yStar‖ ^ 2 =
        (-‖TauCeti.nesterovWeight (k - 1) • (y k - y (k - 1)) + y (k - 1) - yStar‖ ^ 2) -
          (-‖TauCeti.nesterovWeight (k - 2) • (y (k - 1) - y (k - 2)) +
            y (k - 2) - yStar‖ ^ 2) := by
      intro k _; ring
    rw [Finset.sum_congr rfl hrew, ht]; ring
  have hmulL : ∑ k ∈ Finset.Icc 2 n, L * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 =
      L * ∑ k ∈ Finset.Icc 2 n, TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 := by
    simp only [mul_assoc, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib] at hsum
  rw [htel1, htel2, sum_Icc_div_two_mul, sum_Icc_div_two_mul, sum_Icc_div_two_mul, hmulL] at hsum
  exact hsum

namespace IsMFISTASeq

variable {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ} {y₀ : H}
  {y x v : ℕ → H} {Lseq : ℕ → ℝ}

/-- Monotonicity at step `k = 1`: `ϕ(y 1) ≤ ϕ(y 0)` since `x 1 = y 0` and `Lseq 1 = 0`. -/
theorem compositeObj_one_le_zero (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤) :
    TauCeti.compositeObj f h (y 1) ≤ TauCeti.compositeObj f h (y 0) := by
  have h0 : h (y 0) ≠ ⊤ := by rwa [hs.1]
  have hb := convexity_fk_bound hs hp hy₀ le_rfl h0
  have hx1 : x 1 = y 0 := hs.2.1.trans hs.1.symm
  have hL1 : Lseq 1 = 0 := hs.2.2.1
  simp only [Nat.sub_self, hx1, ite_true, hL1, perturbedQuad_def, zero_div, zero_mul, add_zero,
    sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    sub_zero] at hb
  have hL := hp.lip_nonneg
  have hnonneg : 0 ≤ L * ‖y 1 - y 0‖ ^ 2 + 2 * L * ‖y 0 - y 1‖ ^ 2 := by positivity
  simp only [TauCeti.compositeObj_def]
  linarith

/-- Uniform distance bound `‖x k - yStar‖ ≤ 4 * C` for all `k ≥ 1` and `yStar ∈ dom h`. -/
theorem norm_x_sub_le_four_mul (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    {k : ℕ} (hk : 1 ≤ k) {yStar : H} (hyStar : h yStar ≠ ⊤) :
    ‖x k - yStar‖ ≤ 4 * C := by
  have hyStar_norm : ‖yStar‖ ≤ C := hp.norm_le_of_ne_top hyStar
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hk)
  cases m with
  | zero =>
    rw [hs.2.1]
    calc ‖y₀ - yStar‖ ≤ ‖y₀‖ + ‖yStar‖ := norm_sub_le _ _
      _ ≤ C + C := add_le_add (hp.norm_le_of_ne_top hy₀) hyStar_norm
      _ ≤ 4 * C := by linarith [hp.bound_pos]
  | succ j =>
    rw [hs.2.2.2.2.2.1 (j + 1) (Nat.succ_pos j)]
    simp only [Nat.add_sub_cancel]
    set β := (TauCeti.nesterovWeight j - 1) / TauCeti.nesterovWeight (j + 1)
    have hβ_nonneg : 0 ≤ β := div_nonneg (sub_nonneg.2 (TauCeti.one_le_nesterovWeight j))
      (TauCeti.nesterovWeight_pos (j + 1)).le
    have hβ_le_one : β ≤ 1 := by
      rw [div_le_one (TauCeti.nesterovWeight_pos (j + 1))]
      linarith [(TauCeti.nesterovWeight_strictMono (Nat.lt_succ_self j)).le]
    have hy1 := hp.norm_le_of_ne_top (hs.y_mem_dom hy₀ (j + 1))
    have hy0 := hp.norm_le_of_ne_top (hs.y_mem_dom hy₀ j)
    have htri1 : ‖y (j + 1) - yStar‖ ≤ ‖y (j + 1)‖ + ‖yStar‖ := norm_sub_le _ _
    have htri2 : ‖y (j + 1) - y j‖ ≤ ‖y (j + 1)‖ + ‖y j‖ := norm_sub_le _ _
    have hdiff1 : ‖y (j + 1) - yStar‖ ≤ 2 * C := by linarith
    have hdiff2 : ‖y (j + 1) - y j‖ ≤ 2 * C := by linarith
    calc ‖Optimization.metricProj Ω (y (j + 1) + β • (y (j + 1) - y j)) - yStar‖
        ≤ ‖(y (j + 1) - yStar) + β • (y (j + 1) - y j)‖ := by
          convert norm_metricProj_sub_le (y (j + 1) + β • (y (j + 1) - y j))
            (hp.dom_subset hyStar) using 2
          abel
      _ ≤ ‖y (j + 1) - yStar‖ + β * ‖y (j + 1) - y j‖ := by
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, Real.norm_of_nonneg hβ_nonneg]
      _ ≤ 2 * C + 1 * (2 * C) := by nlinarith [hp.bound_pos]
      _ = 4 * C := by ring

/-- Residual norm bound
`‖v k‖ ≤ 6 * L * ‖x k - y k‖ + Lseq k * ‖y k - y (k - 1)‖` (Equation (28)). -/
theorem norm_v_le (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖v k‖ ≤ 6 * L * ‖x k - y k‖ + Lseq k * ‖y k - y (k - 1)‖ := by
  have hyk : y k ∈ Ω := hp.dom_subset (hs.y_mem_dom hy₀ k)
  have hxk : x k ∈ Ω := hs.x_mem hp hy₀ hk
  have hLk_nonneg : 0 ≤ Lseq k := hs.Lseq_nonneg hk
  have hLk_le : Lseq k ≤ L := hs.Lseq_le hp hy₀ hk
  have hL := hp.lip_nonneg
  have hv_eq : v k = (gradient f (y k) - gradient f (x k)) +
      (4 * L) • (x k - y k) + Lseq k • ((y (k - 1) - y k) + (y k - x k)) := by
    rw [hs.2.2.2.2.1 k hk]; module
  rw [hv_eq]
  have h1 : ‖(gradient f (y k) - gradient f (x k)) + (4 * L) • (x k - y k) +
      Lseq k • ((y (k - 1) - y k) + (y k - x k))‖ ≤
      ‖gradient f (y k) - gradient f (x k)‖ + ‖(4 * L) • (x k - y k)‖ +
        ‖Lseq k • ((y (k - 1) - y k) + (y k - x k))‖ :=
    (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  have hgrad := hp.norm_gradient_sub_le hyk hxk
  rw [norm_sub_rev (y k) (x k)] at hgrad
  have hsmul1 : ‖(4 * L) • (x k - y k)‖ = 4 * L * ‖x k - y k‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsmul2 : ‖Lseq k • ((y (k - 1) - y k) + (y k - x k))‖ ≤
      Lseq k * (‖y k - y (k - 1)‖ + ‖x k - y k‖) := by
    rw [norm_smul, Real.norm_of_nonneg hLk_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ hLk_nonneg
    calc ‖(y (k - 1) - y k) + (y k - x k)‖ ≤ ‖y (k - 1) - y k‖ + ‖y k - x k‖ := norm_add_le _ _
      _ = ‖y k - y (k - 1)‖ + ‖x k - y k‖ := by
          rw [norm_sub_rev (y (k - 1)) (y k), norm_sub_rev (y k) (x k)]
  nlinarith [norm_nonneg (x k - y k), norm_nonneg (y k - y (k - 1))]

/-- Quadratic residual bound
`‖v k‖ ^ 2 ≤ 2 * L * (36 * L * ‖x k - y k‖ ^ 2 + Lseq k * ‖y k - y (k - 1)‖ ^ 2)`. -/
theorem norm_v_sq_le (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖v k‖ ^ 2 ≤ 2 * L * (36 * L * ‖x k - y k‖ ^ 2 + Lseq k * ‖y k - y (k - 1)‖ ^ 2) := by
  have h1 := hs.norm_v_le hp hy₀ hk
  have hLk_nonneg : 0 ≤ Lseq k := hs.Lseq_nonneg hk
  have hLk_le : Lseq k ≤ L := hs.Lseq_le hp hy₀ hk
  have hL := hp.lip_nonneg
  have hsq1 : ‖v k‖ ^ 2 ≤ (6 * L * ‖x k - y k‖ + Lseq k * ‖y k - y (k - 1)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hsq2 : (6 * L * ‖x k - y k‖ + Lseq k * ‖y k - y (k - 1)‖) ^ 2 ≤
      2 * ((6 * L * ‖x k - y k‖) ^ 2 + (Lseq k * ‖y k - y (k - 1)‖) ^ 2) := by
    nlinarith [sq_nonneg (6 * L * ‖x k - y k‖ - Lseq k * ‖y k - y (k - 1)‖)]
  have hsq3 : (Lseq k * ‖y k - y (k - 1)‖) ^ 2 ≤ L * (Lseq k * ‖y k - y (k - 1)‖ ^ 2) := by
    have hmul : Lseq k ^ 2 ≤ L * Lseq k := by nlinarith
    nlinarith [sq_nonneg ‖y k - y (k - 1)‖]
  nlinarith [sq_nonneg ‖x k - y k‖]

end IsMFISTASeq

private lemma v_one_eq_zero_of_lip_zero {f : H → ℝ} {h : H → EReal} {Ω : Set H} {C : ℝ} {y₀ : H}
    {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω 0 y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω 0 C) (hy₀ : h y₀ ≠ ⊤) :
    ‖v 1‖ = 0 := by
  have hv1 := hs.norm_v_le hp hy₀ le_rfl
  rw [hs.2.2.1] at hv1
  simp only [mul_zero, zero_mul, add_zero] at hv1
  exact le_antisymm hv1 (norm_nonneg _)

private lemma compositeObj_one_sub_le_zero {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ}
    {y₀ : H} {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤) (yStar : H) :
    TauCeti.compositeObj f h (y 1) - TauCeti.compositeObj f h yStar ≤
      TauCeti.compositeObj f h y₀ - TauCeti.compositeObj f h yStar := by
  have h10 := hs.compositeObj_one_le_zero hp hy₀
  rw [hs.1] at h10
  linarith

private lemma convex_sum_key_inequality {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ} {y₀ : H}
    {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    (hconv : ConvexOn ℝ Ω f)
    {n : ℕ} (hn : 2 ≤ n) {yStar : H} (hyStar : h yStar ≠ ⊤) :
    TauCeti.nesterovWeight (n - 1) ^ 2 *
        (TauCeti.compositeObj f h (y n) - TauCeti.compositeObj f h yStar) -
      (TauCeti.compositeObj f h (y 1) - TauCeti.compositeObj f h yStar) +
      L * ∑ k ∈ Finset.Icc 2 n,
        TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 ≤
      2 * L * (‖(y 1 - y 0) + y 0 - yStar‖ ^ 2 -
        ‖TauCeti.nesterovWeight (n - 1) • (y n - y (n - 1)) + y (n - 1) - yStar‖ ^ 2) := by
  have hm0 : lowerCurvatureModulus f Ω = 0 :=
    (lowerCurvatureModulus_eq_zero_iff_convexOn hp.2.1 hp.2.2.1 hp.lip_nonneg
      hp.2.2.2.2.1).2 hconv
  have hLk_zero : ∀ k ∈ Finset.Icc 2 n, Lseq k = 0 := fun k hk ↦
    hs.Lseq_eq_zero_of_convexOn hp hy₀ hconv (by have := (Finset.mem_Icc.1 hk).1; omega)
  have hsum := sum_key_inequality hs hp hy₀ hn hyStar
  have hz1 : ∑ k ∈ Finset.Icc 2 n,
      Lseq k * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - y (k - 1)‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [hLk_zero k hk]
  have hz2 : ∑ k ∈ Finset.Icc 2 n,
      (lowerCurvatureModulus f Ω - Lseq k) * TauCeti.nesterovWeight (k - 1) *
        ‖yStar - x k‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [hm0, hLk_zero k hk]
  have hz3 : ∑ k ∈ Finset.Icc 2 n,
      Lseq k * TauCeti.nesterovWeight (k - 1) * ‖y (k - 1) - yStar‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [hLk_zero k hk]
  rw [hz1, hz2, hz3] at hsum
  linarith

/-- **Theorem 4.2 (Nonconvex rate)**: Under standing assumptions and optimality of `yStar`,
for every `n ≥ 2` there exists `k ∈ {1, ..., n}` with `‖v k‖ = O(n^{-1/2})`. -/
theorem nonconvex_grad_norm_rate {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ} {y₀ : H}
    {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    {yStar : H} (hyStar : h yStar ≠ ⊤)
    (hmin : ∀ z : H, h z ≠ ⊤ → TauCeti.compositeObj f h yStar ≤ TauCeti.compositeObj f h z)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ k ∈ Finset.Icc 1 n,
      ‖v k‖ ≤ 48 * Real.sqrt (3 * L *
        ((TauCeti.compositeObj f h y₀ - TauCeti.compositeObj f h yStar) +
          2 * L * ‖(y 1 - y 0) + y 0 - yStar‖ ^ 2 +
          8 * C ^ 2 * (lowerCurvatureModulus f Ω + L))) *
        ((n : ℝ) ^ (-(1 : ℝ) / 2)) := by
  have hL := hp.lip_nonneg
  have hm_nonneg : 0 ≤ lowerCurvatureModulus f Ω := lowerCurvatureModulus_nonneg f Ω
  have hC := hp.bound_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · exact ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, by simp [v_one_eq_zero_of_lip_zero hs hp hy₀]⟩
  · set B := (TauCeti.compositeObj f h y₀ - TauCeti.compositeObj f h yStar) +
        2 * L * ‖(y 1 - y 0) + y 0 - yStar‖ ^ 2 +
        8 * C ^ 2 * (lowerCurvatureModulus f Ω + L)
    have hgap0 : 0 ≤ TauCeti.compositeObj f h y₀ - TauCeti.compositeObj f h yStar :=
      sub_nonneg.2 (hmin y₀ hy₀)
    have hB_nonneg : 0 ≤ B := by positivity
    have hsum := sum_key_inequality hs hp hy₀ hn hyStar
    have hopt_n : 0 ≤ TauCeti.nesterovWeight (n - 1) ^ 2 *
        (TauCeti.compositeObj f h (y n) - TauCeti.compositeObj f h yStar) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.2 (hmin (y n) (hs.y_mem_dom hy₀ n)))
    have hgap1 := compositeObj_one_sub_le_zero hs hp hy₀ yStar
    have hquad_nonneg : 0 ≤ 2 * L *
        ‖TauCeti.nesterovWeight (n - 1) • (y n - y (n - 1)) + y (n - 1) - yStar‖ ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hrhs1 : ∑ k ∈ Finset.Icc 2 n,
        (lowerCurvatureModulus f Ω - Lseq k) * TauCeti.nesterovWeight (k - 1) *
          ‖yStar - x k‖ ^ 2 ≤
        16 * C ^ 2 * lowerCurvatureModulus f Ω * ∑ k ∈ Finset.Icc 2 n, (k : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.1 hk).1; omega
      have hLk0 := hs.Lseq_nonneg hk1
      have hLkm := hs.Lseq_le_lowerCurvatureModulus hp hy₀ hk1
      have ha_le := nesterovWeight_sub_one_le hk1
      have hx_norm : ‖yStar - x k‖ ^ 2 ≤ 16 * C ^ 2 := by
        rw [norm_sub_rev]
        have hx := hs.norm_x_sub_le_four_mul hp hy₀ hk1 hyStar
        nlinarith [norm_nonneg (x k - yStar)]
      have hterm1 : (lowerCurvatureModulus f Ω - Lseq k) * TauCeti.nesterovWeight (k - 1) ≤
          lowerCurvatureModulus f Ω * (k : ℝ) := by nlinarith [TauCeti.nesterovWeight_pos (k - 1)]
      have hmul := mul_le_mul hterm1 hx_norm (sq_nonneg _)
        (mul_nonneg hm_nonneg (Nat.cast_nonneg k))
      linarith [show (lowerCurvatureModulus f Ω * (k : ℝ)) * (16 * C ^ 2) =
        16 * C ^ 2 * lowerCurvatureModulus f Ω * (k : ℝ) by ring]
    have hrhs2 : ∑ k ∈ Finset.Icc 2 n,
        Lseq k * TauCeti.nesterovWeight (k - 1) * ‖y (k - 1) - yStar‖ ^ 2 ≤
        4 * C ^ 2 * L * ∑ k ∈ Finset.Icc 2 n, (k : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.1 hk).1; omega
      have hy_norm : ‖y (k - 1) - yStar‖ ^ 2 ≤ 4 * C ^ 2 := by
        have htri : ‖y (k - 1) - yStar‖ ≤ 2 * C := by
          linarith [norm_sub_le (y (k - 1)) yStar,
            hp.norm_le_of_ne_top (hs.y_mem_dom hy₀ (k - 1)), hp.norm_le_of_ne_top hyStar]
        nlinarith [norm_nonneg (y (k - 1) - yStar)]
      have hterm2 := mul_le_mul (hs.Lseq_le hp hy₀ hk1) (nesterovWeight_sub_one_le hk1)
        (TauCeti.nesterovWeight_pos (k - 1)).le hL
      have hmul := mul_le_mul hterm2 hy_norm (sq_nonneg _) (mul_nonneg hL (Nat.cast_nonneg k))
      linarith [show (L * (k : ℝ)) * (4 * C ^ 2) = 4 * C ^ 2 * L * (k : ℝ) by ring]
    have hsum_k_sq := sum_Icc_two_le_sq hn
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn; nlinarith
    have hlhs_bound : (1 / 576 : ℝ) * ∑ k ∈ Finset.Icc 2 n,
        (k : ℝ) ^ 2 * (36 * L * ‖x k - y k‖ ^ 2 + Lseq k * ‖y k - y (k - 1)‖ ^ 2) ≤
        B * (n : ℝ) ^ 2 := by
      have hterm : ∀ k ∈ Finset.Icc 2 n,
          (1 / 576 : ℝ) * ((k : ℝ) ^ 2 *
            (36 * L * ‖x k - y k‖ ^ 2 + Lseq k * ‖y k - y (k - 1)‖ ^ 2)) ≤
          (1 / 2 : ℝ) * (Lseq k * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - y (k - 1)‖ ^ 2) +
            L * (TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2) := by
        intro k hk
        have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.1 hk).1; omega
        have ha_sq := quarter_sq_le_nesterovWeight_sq hk1
        have hLk0 := hs.Lseq_nonneg hk1
        rw [norm_sub_rev (x k) (y k)]
        have hmul1 := mul_le_mul_of_nonneg_left ha_sq (show 0 ≤ L * ‖y k - x k‖ ^ 2 by positivity)
        have hmul2 := mul_le_mul_of_nonneg_left ha_sq
          (show 0 ≤ (1 / 2 : ℝ) * (Lseq k * ‖y k - y (k - 1)‖ ^ 2) by positivity)
        have hnonneg2 : 0 ≤ (k : ℝ) ^ 2 * (Lseq k * ‖y k - y (k - 1)‖ ^ 2) := by positivity
        linarith [show (1 / 576 : ℝ) * ((k : ℝ) ^ 2 * (36 * L * ‖y k - x k‖ ^ 2)) =
            (L * ‖y k - x k‖ ^ 2) * ((k : ℝ) ^ 2 / 16) by ring,
          show (L * ‖y k - x k‖ ^ 2) * TauCeti.nesterovWeight (k - 1) ^ 2 =
            L * (TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2) by ring,
          show (1 / 2 : ℝ) * (Lseq k * ‖y k - y (k - 1)‖ ^ 2) * ((k : ℝ) ^ 2 / 16) =
            (1 / 32 : ℝ) * ((k : ℝ) ^ 2 * (Lseq k * ‖y k - y (k - 1)‖ ^ 2)) by ring,
          show (1 / 2 : ℝ) * (Lseq k * ‖y k - y (k - 1)‖ ^ 2) *
            TauCeti.nesterovWeight (k - 1) ^ 2 = (1 / 2 : ℝ) *
            (Lseq k * TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - y (k - 1)‖ ^ 2) by ring]
      have hsum_term := Finset.sum_le_sum hterm
      simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum_term
      have h2a := mul_le_mul_of_nonneg_left hsum_k_sq
        (show 0 ≤ 8 * C ^ 2 * lowerCurvatureModulus f Ω by positivity)
      have h2b := mul_le_mul_of_nonneg_left hsum_k_sq (show 0 ≤ 2 * C ^ 2 * L by positivity)
      have h4b : 0 ≤ 6 * C ^ 2 * L * (n : ℝ) ^ 2 := by positivity
      have h0 : 0 ≤ (TauCeti.compositeObj f h y₀ - TauCeti.compositeObj f h yStar) +
          2 * L * ‖(y 1 - y 0) + y 0 - yStar‖ ^ 2 := by positivity
      have hB_exp : B * (n : ℝ) ^ 2 =
          ((TauCeti.compositeObj f h y₀ - TauCeti.compositeObj f h yStar) +
            2 * L * ‖(y 1 - y 0) + y 0 - yStar‖ ^ 2) * (n : ℝ) ^ 2 +
          8 * C ^ 2 * lowerCurvatureModulus f Ω * (n : ℝ) ^ 2 +
          8 * C ^ 2 * L * (n : ℝ) ^ 2 := by dsimp [B]; ring
      nlinarith
    obtain ⟨k0, hk0_mem, hk0_le⟩ := exists_le_six_mul_div_cube_of_sum_sq_le
      (g := fun k ↦ 36 * L * ‖x k - y k‖ ^ 2 + Lseq k * ‖y k - y (k - 1)‖ ^ 2)
      (fun k ↦ by
        rcases Nat.eq_zero_or_pos k with rfl | hk1
        · simp only [Nat.zero_sub, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, mul_zero, add_zero]; positivity
        · have := hs.Lseq_nonneg hk1; positivity)
      hn (by linarith : ∑ k ∈ Finset.Icc 2 n, (k : ℝ) ^ 2 *
        (36 * L * ‖x k - y k‖ ^ 2 + Lseq k * ‖y k - y (k - 1)‖ ^ 2) ≤ 576 * B * (n : ℝ) ^ 2)
    have hk0_2 : 2 ≤ k0 := (Finset.mem_Icc.1 hk0_mem).1
    have hk0_n : k0 ≤ n := (Finset.mem_Icc.1 hk0_mem).2
    have hquad_k0 : 36 * L * ‖x k0 - y k0‖ ^ 2 + Lseq k0 * ‖y k0 - y (k0 - 1)‖ ^ 2 ≤
        3456 * B / (n : ℝ) := by
      have hsimp : 6 * (576 * B * (n : ℝ) ^ 2) / (n : ℝ) ^ 3 = 3456 * B / (n : ℝ) := by
        field_simp; ring
      linarith
    have hv_sq_bound : ‖v k0‖ ^ 2 ≤
        (48 * Real.sqrt (3 * L * B) * ((n : ℝ) ^ (-(1 : ℝ) / 2))) ^ 2 := by
      have hv_le1 := (hs.norm_v_sq_le hp hy₀ (by omega : 1 ≤ k0)).trans
        (mul_le_mul_of_nonneg_left hquad_k0 (by positivity))
      have hprod : 2 * L * (3456 * B / (n : ℝ)) = 2304 * (3 * L * B) * (n : ℝ)⁻¹ := by
        field_simp; ring
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), rpow_neg_half_sq hn_pos]
      linarith
    exact ⟨k0, Finset.mem_Icc.2 ⟨by omega, hk0_n⟩,
      (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hv_sq_bound⟩

/-- **Theorem 4.2 (Convex rate)**: When `f` is convex on `Ω`, `lowerCurvatureModulus f Ω = 0` and
`Lseq k = 0` for all `k ≥ 1`, improving the gradient residual rate to `O(n^{-3/2})`. -/
theorem convex_grad_norm_rate {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ} {y₀ : H}
    {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    (hconv : ConvexOn ℝ Ω f)
    {yStar : H} (hyStar : h yStar ≠ ⊤)
    (hmin : ∀ z : H, h z ≠ ⊤ → TauCeti.compositeObj f h yStar ≤ TauCeti.compositeObj f h z)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ k ∈ Finset.Icc 1 n,
      ‖v k‖ ≤ 20 * Real.sqrt (6 * L *
        ((TauCeti.compositeObj f h y₀ - TauCeti.compositeObj f h yStar) +
          2 * L * ‖(y 1 - y 0) + y 0 - yStar‖ ^ 2)) *
        ((n : ℝ) ^ (-(3 : ℝ) / 2)) := by
  have hL := hp.lip_nonneg
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  rcases eq_or_lt_of_le hL with rfl | hL_pos
  · exact ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, by simp [v_one_eq_zero_of_lip_zero hs hp hy₀]⟩
  · set B := (TauCeti.compositeObj f h y₀ - TauCeti.compositeObj f h yStar) +
        2 * L * ‖(y 1 - y 0) + y 0 - yStar‖ ^ 2
    have hgap0 : 0 ≤ TauCeti.compositeObj f h y₀ - TauCeti.compositeObj f h yStar :=
      sub_nonneg.2 (hmin y₀ hy₀)
    have hB_nonneg : 0 ≤ B := by positivity
    have hsum_simp := convex_sum_key_inequality hs hp hy₀ hconv hn hyStar
    have hopt_n : 0 ≤ TauCeti.nesterovWeight (n - 1) ^ 2 *
        (TauCeti.compositeObj f h (y n) - TauCeti.compositeObj f h yStar) :=
      mul_nonneg (sq_nonneg _) (sub_nonneg.2 (hmin (y n) (hs.y_mem_dom hy₀ n)))
    have hgap1 := compositeObj_one_sub_le_zero hs hp hy₀ yStar
    have hquad_nonneg : 0 ≤ 2 * L *
        ‖TauCeti.nesterovWeight (n - 1) • (y n - y (n - 1)) + y (n - 1) - yStar‖ ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hlhs_conv : (L / 16) * ∑ k ∈ Finset.Icc 2 n, (k : ℝ) ^ 2 * ‖y k - x k‖ ^ 2 ≤ B := by
      have hterm : ∀ k ∈ Finset.Icc 2 n,
          (L / 16) * ((k : ℝ) ^ 2 * ‖y k - x k‖ ^ 2) ≤
          L * (TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2) := by
        intro k hk
        have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.1 hk).1; omega
        have hmul := mul_le_mul_of_nonneg_left (quarter_sq_le_nesterovWeight_sq hk1)
          (show 0 ≤ L * ‖y k - x k‖ ^ 2 by positivity)
        linarith
      have hsum_term := Finset.sum_le_sum hterm
      simp only [← Finset.mul_sum] at hsum_term
      dsimp [B]
      linarith
    obtain ⟨k0, hk0_mem, hk0_le⟩ := exists_le_six_mul_div_cube_of_sum_sq_le
      (g := fun k ↦ L * ‖y k - x k‖ ^ 2) (fun _ ↦ by positivity) hn (R := 16 * B)
      (by
        have hrew : ∑ k ∈ Finset.Icc 2 n, (k : ℝ) ^ 2 * (L * ‖y k - x k‖ ^ 2) =
            L * ∑ k ∈ Finset.Icc 2 n, (k : ℝ) ^ 2 * ‖y k - x k‖ ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith)
    have hk0_2 : 2 ≤ k0 := (Finset.mem_Icc.1 hk0_mem).1
    have hk0_n : k0 ≤ n := (Finset.mem_Icc.1 hk0_mem).2
    have hdist_k0 : L * ‖y k0 - x k0‖ ^ 2 ≤ 96 * B / (n : ℝ) ^ 3 := by
      have hsimp : 6 * (16 * B) / (n : ℝ) ^ 3 = 96 * B / (n : ℝ) ^ 3 := by ring
      linarith
    have hv_k0 : ‖v k0‖ ≤ 5 * L * ‖y k0 - x k0‖ := by
      have hyk0 : y k0 ∈ Ω := hp.dom_subset (hs.y_mem_dom hy₀ k0)
      have hxk0 : x k0 ∈ Ω := hs.x_mem hp hy₀ (by omega : 1 ≤ k0)
      rw [hs.2.2.2.2.1 k0 (by omega : 1 ≤ k0),
        hs.Lseq_eq_zero_of_convexOn hp hy₀ hconv (by omega : 1 ≤ k0), zero_smul, add_zero]
      calc ‖(gradient f (y k0) - gradient f (x k0)) + (4 * L) • (x k0 - y k0)‖
          ≤ ‖gradient f (y k0) - gradient f (x k0)‖ + ‖(4 * L) • (x k0 - y k0)‖ :=
            norm_add_le _ _
        _ ≤ L * ‖y k0 - x k0‖ + 4 * L * ‖y k0 - x k0‖ := by
            refine add_le_add (hp.norm_gradient_sub_le hyk0 hxk0) ?_
            rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_sub_rev]
        _ = 5 * L * ‖y k0 - x k0‖ := by ring
    have hv_sq_bound : ‖v k0‖ ^ 2 ≤
        (20 * Real.sqrt (6 * L * B) * ((n : ℝ) ^ (-(3 : ℝ) / 2))) ^ 2 := by
      have hrpow : ((n : ℝ) ^ (-(3 : ℝ) / 2)) ^ 2 = ((n : ℝ) ^ 3)⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
      have hv_sq1 : ‖v k0‖ ^ 2 ≤ 25 * L * (L * ‖y k0 - x k0‖ ^ 2) := by
        calc ‖v k0‖ ^ 2 ≤ (5 * L * ‖y k0 - x k0‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hv_k0 2
          _ = 25 * L * (L * ‖y k0 - x k0‖ ^ 2) := by ring
      have hv_sq2 := hv_sq1.trans (mul_le_mul_of_nonneg_left hdist_k0 (by positivity))
      have hprod : 25 * L * (96 * B / (n : ℝ) ^ 3) = 400 * (6 * L * B) * ((n : ℝ) ^ 3)⁻¹ := by
        field_simp; ring
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hrpow]
      linarith
    refine ⟨k0, Finset.mem_Icc.2 ⟨by omega, hk0_n⟩, ?_⟩
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hv_sq_bound

/-- **Remark 4.3**: When `f` is convex on `Ω`, the composite objective gap satisfies
`ϕ(y n) - ϕ(yStar) = O(n^{-2})` for all `n ≥ 2` (yielding `O(ε^{-1/2})` iteration complexity
for function-value accuracy `ϕ(y n) - ϕ(yStar) ≤ ε`). -/
theorem convex_objective_gap_rate {f : H → ℝ} {h : H → EReal} {Ω : Set H} {L C : ℝ} {y₀ : H}
    {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    (hconv : ConvexOn ℝ Ω f)
    {yStar : H} (hyStar : h yStar ≠ ⊤)
    (hmin : ∀ z : H, h z ≠ ⊤ → TauCeti.compositeObj f h yStar ≤ TauCeti.compositeObj f h z)
    {n : ℕ} (hn : 2 ≤ n) :
    TauCeti.compositeObj f h (y n) - TauCeti.compositeObj f h yStar ≤
      16 * ((TauCeti.compositeObj f h y₀ - TauCeti.compositeObj f h yStar) +
        2 * L * ‖(y 1 - y 0) + y 0 - yStar‖ ^ 2) / (n : ℝ) ^ 2 := by
  have hL := hp.lip_nonneg
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hsum := convex_sum_key_inequality hs hp hy₀ hconv hn hyStar
  have hsum_nonneg : 0 ≤ L * ∑ k ∈ Finset.Icc 2 n,
      TauCeti.nesterovWeight (k - 1) ^ 2 * ‖y k - x k‖ ^ 2 :=
    mul_nonneg hL (Finset.sum_nonneg fun _ _ ↦ by positivity)
  have hquad_nonneg : 0 ≤ 2 * L *
      ‖TauCeti.nesterovWeight (n - 1) • (y n - y (n - 1)) + y (n - 1) - yStar‖ ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hgap1 := compositeObj_one_sub_le_zero hs hp hy₀ yStar
  have hgap_n : 0 ≤ TauCeti.compositeObj f h (y n) - TauCeti.compositeObj f h yStar :=
    sub_nonneg.2 (hmin (y n) (hs.y_mem_dom hy₀ n))
  have ha_sq : ((n : ℝ) ^ 2 / 16) *
      (TauCeti.compositeObj f h (y n) - TauCeti.compositeObj f h yStar) ≤
      TauCeti.nesterovWeight (n - 1) ^ 2 *
        (TauCeti.compositeObj f h (y n) - TauCeti.compositeObj f h yStar) :=
    mul_le_mul_of_nonneg_right (quarter_sq_le_nesterovWeight_sq (by omega : 1 ≤ n)) hgap_n
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- **Remark 4.3 (Convex objective-gap iteration complexity)**: When `f` is convex on `Ω`, for
any tolerance `ε ∈ (0, 1)`, every iterate `n ≥ M * ε ^ (-(1 : ℝ) / 2)` satisfies
`ϕ(y n) - ϕ(yStar) ≤ ε`. -/
theorem convex_objective_gap_iteration_complexity {f : H → ℝ} {h : H → EReal} {Ω : Set H}
    {L C : ℝ} {y₀ : H} {y x v : ℕ → H} {Lseq : ℕ → ℝ}
    (hs : IsMFISTASeq f h Ω L y₀ y x v Lseq)
    (hp : IsSmoothCompositeProblem f h Ω L C) (hy₀ : h y₀ ≠ ⊤)
    (hconv : ConvexOn ℝ Ω f)
    {yStar : H} (hyStar : h yStar ≠ ⊤)
    (hmin : ∀ z : H, h z ≠ ⊤ → TauCeti.compositeObj f h yStar ≤ TauCeti.compositeObj f h z) :
    ∃ M > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
      M * ε ^ (-(1 : ℝ) / 2) ≤ (n : ℝ) →
        TauCeti.compositeObj f h (y n) - TauCeti.compositeObj f h yStar ≤ ε := by
  have hL := hp.lip_nonneg
  set B := (TauCeti.compositeObj f h y₀ - TauCeti.compositeObj f h yStar) +
    2 * L * ‖(y 1 - y 0) + y 0 - yStar‖ ^ 2
  have hgap0 : 0 ≤ TauCeti.compositeObj f h y₀ - TauCeti.compositeObj f h yStar :=
    sub_nonneg.2 (hmin y₀ hy₀)
  have hB_nonneg : 0 ≤ B := by positivity
  refine ⟨4 * Real.sqrt B + 2, by positivity, fun ε hε n hMn ↦ ?_⟩
  have hpow_ge1 : 1 ≤ ε ^ (-(1 : ℝ) / 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε.1 hε.2.le (by norm_num)
  have hn_real_ge2 : (2 : ℝ) ≤ (n : ℝ) := by
    have h1 : (2 : ℝ) ≤ (4 * Real.sqrt B + 2) * 1 := by linarith [Real.sqrt_nonneg B]
    exact h1.trans ((mul_le_mul_of_nonneg_left hpow_ge1 (by positivity)).trans hMn)
  have hn : 2 ≤ n := Nat.cast_le.1 (by norm_num at hn_real_ge2 ⊢; exact hn_real_ge2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  refine (convex_objective_gap_rate hs hp hy₀ hconv hyStar hmin hn).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have hle_n : 4 * Real.sqrt B * ε ^ (-(1 : ℝ) / 2) ≤ (n : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith)
      (Real.rpow_nonneg hε.1.le (-(1 : ℝ) / 2))).trans hMn
  have hsq : (4 * Real.sqrt B * ε ^ (-(1 : ℝ) / 2)) ^ 2 ≤ (n : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle_n 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hB_nonneg, rpow_neg_half_sq hε.1] at hsq
  have hmul_eps := mul_le_mul_of_nonneg_left hsq hε.1.le
  have hcancel : ε * (4 ^ 2 * B * ε⁻¹) = 16 * B := by
    rw [mul_comm ε, mul_assoc, inv_mul_cancel₀ hε.1.ne', mul_one]; norm_num
  linarith

end LyapunovAndRates

end Papers.arxiv_2508_13302

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dandan Chen, Tianjian Xu, "On Bilateral
   Multiple Sums and Rogers-Ramanujan Type Identities", arXiv:2510.17209 (v5),
   https://arxiv.org/abs/2510.17209v5, SIGMA 22 (2026), 038, DOI:
   https://doi.org/10.3842/SIGMA.2026.038 (10.3842/SIGMA.2026.038). Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_17209.MainTheoremGeneral

import PaperLib.Analysis.QCalculus.QGauss

/-!
# Parameterized Specializations of Theorem 1.1 ($a = 1$, $a = 2$, and Unit Specialization)

This module formalizes the parameterized specializations of Theorem 1.1 from Sections 1 and 3 of
Chen and Xu (*On Bilateral Multiple Sums and Rogers--Ramanujan Type Identities*,
`arXiv:2510.17209v5`, SIGMA 22 (2026), 038):

1. **Case $a = 1$ (`main_theorem_a_eq_one` and `main_theorem_a_eq_one_qPochhammerZ`)**:
   $\sum_{i, j \in \mathbb{Z}} \frac{x^i y^j q^{i^2 - i j + j^2}}{(x q; q)_i (y q; q)_j} =
   \frac{(q; q)_\infty (-x y q, -q / (x y), q^2; q^2)_\infty}{(x q, y q; q)_\infty}$.
2. **Case $a = 2$ (`thetaA_two_eq`, `thetaA_two_jacobi_split`,
   `main_theorem_a_eq_two`, and `main_theorem_a_eq_two_qPochhammerZ`)**:
   parity splitting of $\Theta_2(q y, x y; q^2) = \sum_{i, j \in \mathbb{Z}} x^j y^{i+j}
   q^{2 i^2 + 2 j^2 + 2 i j + i}$ into two products of Jacobi triple products, yielding the
   two-term $(a = 2)$ bilateral summation formula.
3. **Unit specialization $x = y = 1$ (`tsum_shifted_durfee`, `wang_double_sum_specialization`,
   and `main_theorem_thetaA_unit`)**:
   evaluating the unilateral $(a, a)$ double sum at $x = y = 1$ via diagonal decomposition and
   shifted Euler--Durfee summation to obtain
   $\Theta_a(q, q^2, \dots, q^{a-1}, 1; q^a) =
   \frac{(q^a; q^a)_\infty^a (-q, -q^a, q^{a+1}; q^{a+1})_\infty}{(q; q)_\infty}$.

## Main declarations

* `Papers.arxiv_2510_17209.thetaA_one_eq`,
  `Papers.arxiv_2510_17209.main_theorem_a_eq_one`,
  `Papers.arxiv_2510_17209.main_theorem_a_eq_one_qPochhammerZ`.
* `Papers.arxiv_2510_17209.thetaA_two_eq`,
  `Papers.arxiv_2510_17209.thetaA_two_jacobi_split`,
  `Papers.arxiv_2510_17209.main_theorem_a_eq_two`,
  `Papers.arxiv_2510_17209.main_theorem_a_eq_two_qPochhammerZ`.
* `Papers.arxiv_2510_17209.tsum_shifted_durfee`,
  `Papers.arxiv_2510_17209.wang_double_sum_specialization`,
  `Papers.arxiv_2510_17209.main_theorem_thetaA_unit`.

## Source correspondence

Corresponds to `sigma26-038.tex` (`arXiv:2510.17209v5`, SIGMA 22
(2026), 038):

* Section 1 (`\section{Introduction}`), Theorem 1.1:
  - Equation (1.8): `main_theorem_a_eq_one`,
    `main_theorem_a_eq_one_qPochhammerZ`.
  - Equation (1.9): `main_theorem_a_eq_two`,
    `main_theorem_a_eq_two_qPochhammerZ`.
  - Equation (1.10): `main_theorem_thetaA_unit`.
* Section 3 (`\section{The proof of Theorem \ref{main-theorem} and Corollary \ref{cor}}`):
  - Evaluation of $\Theta_1(x y; q)$: `thetaA_one_eq`.
  - Equation (3.2) and parity splitting of $\Theta_2(q y, x y; q^2)$:
    `thetaA_two_eq`, `thetaA_two_jacobi_split`.
  - Equation (3.3) (specialization of Wang's double-sum identity `\label{wang-3.1}`):
    `tsum_shifted_durfee`, `wang_double_sum_specialization`.
-/

public section

namespace Papers.arxiv_2510_17209

open scoped BigOperators
open Complex TauCeti QCalculus

/-! ### 1. Specialization $a = 1$ (Theorem 1.1, Equation (1.8)) -/

section CaseAOne

private lemma int_even_succ_mul (m : ℤ) : Even ((m + 1) * m) := by
  simpa [add_sub_cancel_right] using Int.even_mul_pred_self (m + 1)

private lemma exp_a_one_eq (i j : ℤ) :
    1 * (i * (i - 1) / 2) + 1 * ((j + 1) * j / 2) + (j - i) * ((j - i) - 1) / 2 =
      i ^ 2 - i * j + j ^ 2 := by
  have h1 : 2 * (i * (i - 1) / 2) = i * (i - 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_pred_self i).two_dvd
  have h2 : 2 * ((j + 1) * j / 2) = (j + 1) * j :=
    Int.mul_ediv_cancel' (int_even_succ_mul j).two_dvd
  have h3 : 2 * ((j - i) * ((j - i) - 1) / 2) = (j - i) * ((j - i) - 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_pred_self (j - i)).two_dvd
  linarith

/-- Evaluation of $\Theta_1(x y; q)$ via the Jacobi triple product identity: for
$\lVert q \rVert < 1$, $q \ne 0$, $x \ne 0$, and $y \ne 0$,
$\Theta_1(x y; q) = (-x y q, -q / (x y), q^2; q^2)_\infty$. -/
theorem thetaA_one_eq {x y q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    thetaA 1 (thetaAArgs 1 x y q) q =
      qPochhammerInf (-x * y * q) (q ^ 2) * qPochhammerInf (-q / (x * y)) (q ^ 2) *
        qPochhammerInf (q ^ 2) (q ^ 2) := by
  change (∑' n : Fin 1 → ℤ, q ^ thetaAQuad 1 n * ∏ l : Fin 1, thetaAArgs 1 x y q l ^ n l) = _
  rw [← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero
  have hjtp := tsum_jacobi_triple_product_pos hq2 (mul_ne_zero (mul_ne_zero hx0 hy0) hq0)
  have harg1 : -(x * y * q) = -x * y * q := by ring
  have harg2 : -(q ^ 2) / (x * y * q) = -q / (x * y) := by
    field_simp [hx0, hy0, hq0]
  rw [harg1, harg2] at hjtp
  have hterm : ∀ n : ℤ,
      q ^ thetaAQuad 1 ((Equiv.funUnique (Fin 1) ℤ).symm n) *
          (∏ l : Fin 1, thetaAArgs 1 x y q l ^ ((Equiv.funUnique (Fin 1) ℤ).symm n) l) =
        (q ^ 2) ^ (n * (n - 1) / 2) * (x * y * q) ^ n := fun n ↦ by
    have hquad : thetaAQuad 1 ((Equiv.funUnique (Fin 1) ℤ).symm n) = n ^ 2 := by
      have h2 := two_mul_thetaAQuad 1 ((Equiv.funUnique (Fin 1) ℤ).symm n)
      rw [Fin.sum_univ_one, Fin.sum_univ_one] at h2
      change 2 * thetaAQuad 1 ((Equiv.funUnique (Fin 1) ℤ).symm n) = n ^ 2 + n ^ 2 at h2
      linarith
    have harg : (∏ l : Fin 1, thetaAArgs 1 x y q l ^ ((Equiv.funUnique (Fin 1) ℤ).symm n) l) =
        (x * y) ^ n := by
      simp [thetaAArgs_apply]
    rw [hquad, harg]
    have hnsq : n ^ 2 = 2 * (n * (n - 1) / 2) + n := by
      have h2 := Int.mul_ediv_cancel' (Int.even_mul_pred_self n).two_dvd
      linarith
    rw [hnsq, zpow_add₀ hq0, zpow_mul, zpow_ofNat, mul_zpow (x * y) q]
    ring
  simp_rw [hterm]
  rw [hjtp]
  ring

/-- Bilateral double-sum identity for $a = 1$ in pole-cleared `invQPochhammerZ` form: for
$\lVert q \rVert < 1$, $q \ne 0$, $x \ne 0$, $y \ne 0$, $x q^{m+1} \ne 1$ for all
$m \in \mathbb{N}$, and $y q^{m+1} \ne 1$ for all $m \in \mathbb{N}$,
$\sum_{i, j \in \mathbb{Z}} x^i y^j q^{i^2 - i j + j^2}
\,\mathrm{invQPochhammerZ}(x q, q, i)\,\mathrm{invQPochhammerZ}(y q, q, j) =
\frac{(q; q)_\infty (-x y q, -q / (x y), q^2; q^2)_\infty}{(x q, y q; q)_\infty}$. -/
theorem main_theorem_a_eq_one {x y q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx_pole : ∀ m : ℕ, x * q ^ (m + 1) ≠ 1) (hy_pole : ∀ m : ℕ, y * q ^ (m + 1) ≠ 1) :
    (∑' p : ℤ × ℤ,
        x ^ p.1 * y ^ p.2 * q ^ (p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2) *
          (invQPochhammerZ (x * q) q p.1 * invQPochhammerZ (y * q) q p.2)) =
      (qPochhammerInf q q *
          (qPochhammerInf (-x * y * q) (q ^ 2) * qPochhammerInf (-q / (x * y)) (q ^ 2) *
            qPochhammerInf (q ^ 2) (q ^ 2))) /
        (qPochhammerInf (x * q) q * qPochhammerInf (y * q) q) := by
  have hgen := main_theorem_general (a := 1) Nat.one_pos hq hq0 hx0 hy0
    (fun m ↦ by simpa using hx_pole m) (fun m ↦ by simpa using hy_pole m)
  simp only [pow_one, Nat.reduceSubDiff, pow_zero, mul_one, Nat.cast_one, one_mul] at hgen
  have hexp_all : ∀ p : ℤ × ℤ,
      p.1 * (p.1 - 1) / 2 + (p.2 + 1) * p.2 / 2 + (p.2 - p.1) * (p.2 - p.1 - 1) / 2 =
        p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 := fun p ↦ by
    simpa [one_mul] using exp_a_one_eq p.1 p.2
  simp_rw [hexp_all] at hgen
  rw [hgen, thetaA_one_eq hq hq0 hx0 hy0]
  ring

/-- Guarded `qPochhammerZ` quotient form of the $a = 1$ bilateral double-sum identity under
two-sided pole avoidance $x q^m \ne 1$ and $y q^m \ne 1$ ($m \in \mathbb{Z}$). -/
theorem main_theorem_a_eq_one_qPochhammerZ {x y q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx_pole : ∀ m : ℤ, x * q ^ m ≠ 1) (hy_pole : ∀ m : ℤ, y * q ^ m ≠ 1) :
    (∑' p : ℤ × ℤ,
        x ^ p.1 * y ^ p.2 * q ^ (p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2) /
          (qPochhammerZ (x * q) q p.1 * qPochhammerZ (y * q) q p.2)) =
      (qPochhammerInf q q *
          (qPochhammerInf (-x * y * q) (q ^ 2) * qPochhammerInf (-q / (x * y)) (q ^ 2) *
            qPochhammerInf (q ^ 2) (q ^ 2))) /
        (qPochhammerInf (x * q) q * qPochhammerInf (y * q) q) := by
  have hshift : ∀ {w : ℂ}, (∀ m : ℤ, w * q ^ m ≠ 1) → ∀ m : ℤ, (w * q) * q ^ m ≠ 1 :=
    fun {w} hw m ↦ by
      have hpow : (w * q) * q ^ m = w * q ^ (1 + m) := by rw [zpow_add₀ hq0, zpow_one]; ring
      rw [hpow]; exact hw (1 + m)
  rw [← main_theorem_a_eq_one hq hq0 hx0 hy0
    (fun m ↦ by simpa only [zpow_natCast] using hx_pole ((m + 1 : ℕ) : ℤ))
    (fun m ↦ by simpa only [zpow_natCast] using hy_pole ((m + 1 : ℕ) : ℤ))]
  refine tsum_congr fun p ↦ ?_
  rw [div_eq_mul_inv, mul_inv,
    invQPochhammerZ_eq_inv_qPochhammerZ hq0 (hshift hx_pole) p.1,
    invQPochhammerZ_eq_inv_qPochhammerZ hq0 (hshift hy_pole) p.2]

end CaseAOne

/-! ### 2. Specialization $a = 2$ (Equation (3.2) and Theorem 1.1, Equation (1.9)) -/

section CaseATwo

private def fin2PairEquiv : (ℤ × ℤ) ≃ (Fin 2 → ℤ) where
  toFun p := ![p.1, p.2]
  invFun n := (n 0, n 1)
  left_inv p := by ext <;> rfl
  right_inv n := by
    ext i
    fin_cases i <;> rfl

private lemma thetaAQuad_fin2 (p : ℤ × ℤ) :
    thetaAQuad 2 (fin2PairEquiv p) = p.1 ^ 2 + p.2 ^ 2 + p.1 * p.2 := by
  have h2 := two_mul_thetaAQuad 2 (fin2PairEquiv p)
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at h2
  change 2 * thetaAQuad 2 (fin2PairEquiv p) = (p.1 + p.2) ^ 2 + (p.1 ^ 2 + p.2 ^ 2) at h2
  refine mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) ?_
  calc 2 * thetaAQuad 2 (fin2PairEquiv p)
      = (p.1 + p.2) ^ 2 + (p.1 ^ 2 + p.2 ^ 2) := h2
    _ = 2 * (p.1 ^ 2 + p.2 ^ 2 + p.1 * p.2) := by ring

/-- Double Laurent series representation of $\Theta_2(q y, x y; q^2)$: for $q \ne 0$ and
$y \ne 0$,
$\Theta_2(q y, x y; q^2) = \sum_{i, j \in \mathbb{Z}} x^j y^{i+j} q^{2 i^2 + 2 j^2 + 2 i j + i}$. -/
theorem thetaA_two_eq {x y q : ℂ} (hq0 : q ≠ 0) (hy0 : y ≠ 0) :
    thetaA 2 (thetaAArgs 2 x y q) (q ^ 2) =
      ∑' p : ℤ × ℤ,
        x ^ p.2 * y ^ (p.1 + p.2) * q ^ (2 * p.1 ^ 2 + 2 * p.2 ^ 2 + 2 * p.1 * p.2 + p.1) := by
  change (∑' n : Fin 2 → ℤ,
    (q ^ 2) ^ thetaAQuad 2 n * ∏ l : Fin 2, thetaAArgs 2 x y q l ^ n l) = _
  rw [← fin2PairEquiv.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hprod : (∏ l : Fin 2, thetaAArgs 2 x y q l ^ (fin2PairEquiv p) l) =
      (q * y) ^ p.1 * (x * y) ^ p.2 := by
    simp [thetaAArgs_apply, fin2PairEquiv, Fin.prod_univ_two]
  rw [thetaAQuad_fin2, hprod, mul_zpow, mul_zpow, zpow_add₀ hy0, ← zpow_natCast q 2, ← zpow_mul]
  have hq_mul : q ^ ((2 : ℕ) * (p.1 ^ 2 + p.2 ^ 2 + p.1 * p.2)) *
      (q ^ p.1 * y ^ p.1 * (x ^ p.2 * y ^ p.2)) =
      q ^ (((2 : ℕ) : ℤ) * (p.1 ^ 2 + p.2 ^ 2 + p.1 * p.2) + p.1) *
        (x ^ p.2 * (y ^ p.1 * y ^ p.2)) := by
    rw [zpow_add₀ hq0]
    ring
  rw [hq_mul]
  have hexp : ((2 : ℕ) : ℤ) * (p.1 ^ 2 + p.2 ^ 2 + p.1 * p.2) + p.1 =
      2 * p.1 ^ 2 + 2 * p.2 ^ 2 + 2 * p.1 * p.2 + p.1 := by norm_num; ring
  rw [hexp]
  ring

private def paritySplitEquiv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun
    | Sum.inl (k, j) => (k - j, 2 * j)
    | Sum.inr (k, j) => (k - j, 2 * j + 1)
  invFun p :=
    if p.2 % 2 = 0 then Sum.inl (p.1 + p.2 / 2, p.2 / 2)
    else Sum.inr (p.1 + (p.2 - 1) / 2, (p.2 - 1) / 2)
  left_inv x := by
    rcases x with ⟨k, j⟩ | ⟨k, j⟩
    · simp
    · simp
  right_inv p := by
    by_cases hm : p.2 % 2 = 0
    · simp only [hm, ↓reduceIte]
      ext <;> dsimp <;> omega
    · simp only [hm, ↓reduceIte]
      ext <;> dsimp <;> omega

private lemma summable_thetaA_two_terms {x y q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    Summable fun p : ℤ × ℤ ↦
      x ^ p.2 * y ^ (p.1 + p.2) * q ^ (2 * p.1 ^ 2 + 2 * p.2 ^ 2 + 2 * p.1 * p.2 + p.1) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero
  have hth := (summable_norm_thetaA (a := 2) (x := thetaAArgs 2 x y q) hq2 (fun l ↦ by
    fin_cases l <;> simp [thetaAArgs_apply, hq0, hx0, hy0])).of_norm
  have hcomp := (fin2PairEquiv.summable_iff).mpr hth
  refine hcomp.congr fun p ↦ ?_
  dsimp only [Function.comp_apply]
  have hprod : (∏ l : Fin 2, thetaAArgs 2 x y q l ^ (fin2PairEquiv p) l) =
      (q * y) ^ p.1 * (x * y) ^ p.2 := by
    simp [thetaAArgs_apply, fin2PairEquiv, Fin.prod_univ_two]
  rw [thetaAQuad_fin2, hprod, mul_zpow, mul_zpow, zpow_add₀ hy0, ← zpow_natCast q 2, ← zpow_mul]
  have hq_mul : q ^ ((2 : ℕ) * (p.1 ^ 2 + p.2 ^ 2 + p.1 * p.2)) *
      (q ^ p.1 * y ^ p.1 * (x ^ p.2 * y ^ p.2)) =
      q ^ (((2 : ℕ) : ℤ) * (p.1 ^ 2 + p.2 ^ 2 + p.1 * p.2) + p.1) *
        (x ^ p.2 * (y ^ p.1 * y ^ p.2)) := by
    rw [zpow_add₀ hq0]
    ring
  rw [hq_mul]
  have hexp : ((2 : ℕ) : ℤ) * (p.1 ^ 2 + p.2 ^ 2 + p.1 * p.2) + p.1 =
      2 * p.1 ^ 2 + 2 * p.2 ^ 2 + 2 * p.1 * p.2 + p.1 := by norm_num; ring
  rw [hexp]
  ring

private lemma thetaA_two_even_branch {x y q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    (∑' p : ℤ × ℤ,
        x ^ (paritySplitEquiv (Sum.inl p)).2 *
          y ^ ((paritySplitEquiv (Sum.inl p)).1 + (paritySplitEquiv (Sum.inl p)).2) *
          q ^ (2 * (paritySplitEquiv (Sum.inl p)).1 ^ 2 +
            2 * (paritySplitEquiv (Sum.inl p)).2 ^ 2 +
            2 * (paritySplitEquiv (Sum.inl p)).1 * (paritySplitEquiv (Sum.inl p)).2 +
            (paritySplitEquiv (Sum.inl p)).1)) =
      (qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (-y * q ^ 3) (q ^ 4) *
          qPochhammerInf (-q / y) (q ^ 4)) *
        (qPochhammerInf (q ^ 12) (q ^ 12) * qPochhammerInf (-x ^ 2 * y * q ^ 5) (q ^ 12) *
          qPochhammerInf (-q ^ 7 / (x ^ 2 * y)) (q ^ 12)) := by
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hq12 : ‖q ^ 12‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hA1 : Summable fun k : ℤ ↦ ‖y ^ k * q ^ (2 * k ^ 2 + k)‖ := by
    refine (summable_norm_jacobi_triple_product hq4 (mul_ne_zero hy0 (pow_ne_zero 3 hq0))).congr
      fun k ↦ ?_
    have hk : 2 * k ^ 2 + k = 4 * (k * (k - 1) / 2) + 3 * k := by
      have h2 := Int.mul_ediv_cancel' (Int.even_mul_pred_self k).two_dvd; linarith
    rw [hk, zpow_add₀ hq0, zpow_mul, zpow_ofNat, zpow_mul, zpow_ofNat, mul_zpow]
    simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]; ring
  have hA2 : Summable fun j : ℤ ↦ ‖(x ^ 2 * y) ^ j * q ^ (6 * j ^ 2 - j)‖ := by
    refine (summable_norm_jacobi_triple_product hq12
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx0) hy0) (pow_ne_zero 5 hq0))).congr fun j ↦ ?_
    have hj : 6 * j ^ 2 - j = 12 * (j * (j - 1) / 2) + 5 * j := by
      have h2 := Int.mul_ediv_cancel' (Int.even_mul_pred_self j).two_dvd; linarith
    rw [hj, zpow_add₀ hq0, zpow_mul, zpow_ofNat, zpow_mul, zpow_ofNat, mul_zpow]
    simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]; ring
  have hJ_A1 : (∑' k : ℤ, y ^ k * q ^ (2 * k ^ 2 + k)) =
      qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (-y * q ^ 3) (q ^ 4) *
        qPochhammerInf (-q / y) (q ^ 4) := by
    have hjtp := tsum_jacobi_triple_product_pos hq4 (mul_ne_zero hy0 (pow_ne_zero 3 hq0))
    have h1 : -(y * q ^ 3) = -y * q ^ 3 := by ring
    have h2 : -(q ^ 4) / (y * q ^ 3) = -q / y := by field_simp [hy0, hq0]
    rw [h1, h2] at hjtp
    rw [← hjtp]
    refine tsum_congr fun k ↦ ?_
    have hk : 2 * k ^ 2 + k = 4 * (k * (k - 1) / 2) + 3 * k := by
      have h2' := Int.mul_ediv_cancel' (Int.even_mul_pred_self k).two_dvd; linarith
    rw [hk, zpow_add₀ hq0, zpow_mul, zpow_ofNat, zpow_mul, zpow_ofNat, mul_zpow]; ring
  have hJ_A2 : (∑' j : ℤ, (x ^ 2 * y) ^ j * q ^ (6 * j ^ 2 - j)) =
      qPochhammerInf (q ^ 12) (q ^ 12) * qPochhammerInf (-x ^ 2 * y * q ^ 5) (q ^ 12) *
        qPochhammerInf (-q ^ 7 / (x ^ 2 * y)) (q ^ 12) := by
    have hjtp := tsum_jacobi_triple_product_pos hq12
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx0) hy0) (pow_ne_zero 5 hq0))
    have h1 : -(x ^ 2 * y * q ^ 5) = -x ^ 2 * y * q ^ 5 := by ring
    have h2 : -(q ^ 12) / (x ^ 2 * y * q ^ 5) = -q ^ 7 / (x ^ 2 * y) := by
      field_simp [hx0, hy0, hq0]
    rw [h1, h2] at hjtp
    rw [← hjtp]
    refine tsum_congr fun j ↦ ?_
    have hj : 6 * j ^ 2 - j = 12 * (j * (j - 1) / 2) + 5 * j := by
      have h2' := Int.mul_ediv_cancel' (Int.even_mul_pred_self j).two_dvd; linarith
    rw [hj, zpow_add₀ hq0, zpow_mul, zpow_ofNat, zpow_mul, zpow_ofNat, mul_zpow, mul_zpow, mul_zpow]
    ring
  rw [← hJ_A1, ← hJ_A2, tsum_mul_tsum_of_summable_norm hA1 hA2]
  refine tsum_congr fun p ↦ ?_
  dsimp only [paritySplitEquiv, Equiv.coe_fn_mk]
  have h1 : p.1 - p.2 + 2 * p.2 = p.1 + p.2 := by ring
  have h2 : 2 * (p.1 - p.2) ^ 2 + 2 * (2 * p.2) ^ 2 + 2 * (p.1 - p.2) * (2 * p.2) + (p.1 - p.2) =
      (2 * p.1 ^ 2 + p.1) + (6 * p.2 ^ 2 - p.2) := by ring
  rw [h1, h2, zpow_mul, zpow_ofNat, mul_zpow, zpow_add₀ hy0, zpow_add₀ hq0]
  ring

private lemma thetaA_two_odd_branch {x y q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    (∑' p : ℤ × ℤ,
        x ^ (paritySplitEquiv (Sum.inr p)).2 *
          y ^ ((paritySplitEquiv (Sum.inr p)).1 + (paritySplitEquiv (Sum.inr p)).2) *
          q ^ (2 * (paritySplitEquiv (Sum.inr p)).1 ^ 2 +
            2 * (paritySplitEquiv (Sum.inr p)).2 ^ 2 +
            2 * (paritySplitEquiv (Sum.inr p)).1 * (paritySplitEquiv (Sum.inr p)).2 +
            (paritySplitEquiv (Sum.inr p)).1)) =
      (x * q) *
        (qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (-y * q) (q ^ 4) *
          qPochhammerInf (-q ^ 3 / y) (q ^ 4)) *
        (qPochhammerInf (q ^ 12) (q ^ 12) * qPochhammerInf (-x ^ 2 * y * q ^ 11) (q ^ 12) *
          qPochhammerInf (-q / (x ^ 2 * y)) (q ^ 12)) := by
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hq12 : ‖q ^ 12‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hB1 : Summable fun k : ℤ ↦ ‖y ^ k * q ^ (2 * k ^ 2 + 3 * k)‖ := by
    refine (summable_norm_jacobi_triple_product hq4 (mul_ne_zero hy0 (pow_ne_zero 5 hq0))).congr
      fun k ↦ ?_
    have hk : 2 * k ^ 2 + 3 * k = 4 * (k * (k - 1) / 2) + 5 * k := by
      have h2 := Int.mul_ediv_cancel' (Int.even_mul_pred_self k).two_dvd; linarith
    rw [hk, zpow_add₀ hq0, zpow_mul, zpow_ofNat, zpow_mul, zpow_ofNat, mul_zpow]
    simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]; ring
  have hB2 : Summable fun j : ℤ ↦ ‖(x ^ 2 * y) ^ j * q ^ (6 * j ^ 2 + 5 * j)‖ := by
    refine (summable_norm_jacobi_triple_product hq12
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx0) hy0) (pow_ne_zero 11 hq0))).congr fun j ↦ ?_
    have hj : 6 * j ^ 2 + 5 * j = 12 * (j * (j - 1) / 2) + 11 * j := by
      have h2 := Int.mul_ediv_cancel' (Int.even_mul_pred_self j).two_dvd; linarith
    rw [hj, zpow_add₀ hq0, zpow_mul, zpow_ofNat, zpow_mul, zpow_ofNat, mul_zpow]
    simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]; ring
  have hJ_B1 : (∑' k : ℤ, y ^ k * q ^ (2 * k ^ 2 + 3 * k)) =
      qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (-y * q ^ 5) (q ^ 4) *
        qPochhammerInf (-q⁻¹ / y) (q ^ 4) := by
    have hjtp := tsum_jacobi_triple_product_pos hq4 (mul_ne_zero hy0 (pow_ne_zero 5 hq0))
    have h1 : -(y * q ^ 5) = -y * q ^ 5 := by ring
    have h2 : -(q ^ 4) / (y * q ^ 5) = -q⁻¹ / y := by field_simp [hy0, hq0]
    rw [h1, h2] at hjtp
    rw [← hjtp]
    refine tsum_congr fun k ↦ ?_
    have hk : 2 * k ^ 2 + 3 * k = 4 * (k * (k - 1) / 2) + 5 * k := by
      have h2' := Int.mul_ediv_cancel' (Int.even_mul_pred_self k).two_dvd; linarith
    rw [hk, zpow_add₀ hq0, zpow_mul, zpow_ofNat, zpow_mul, zpow_ofNat, mul_zpow]; ring
  have hJ_B2 : (∑' j : ℤ, (x ^ 2 * y) ^ j * q ^ (6 * j ^ 2 + 5 * j)) =
      qPochhammerInf (q ^ 12) (q ^ 12) * qPochhammerInf (-x ^ 2 * y * q ^ 11) (q ^ 12) *
        qPochhammerInf (-q / (x ^ 2 * y)) (q ^ 12) := by
    have hjtp := tsum_jacobi_triple_product_pos hq12
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hx0) hy0) (pow_ne_zero 11 hq0))
    have h1 : -(x ^ 2 * y * q ^ 11) = -x ^ 2 * y * q ^ 11 := by ring
    have h2 : -(q ^ 12) / (x ^ 2 * y * q ^ 11) = -q / (x ^ 2 * y) := by
      field_simp [hx0, hy0, hq0]
    rw [h1, h2] at hjtp
    rw [← hjtp]
    refine tsum_congr fun j ↦ ?_
    have hj : 6 * j ^ 2 + 5 * j = 12 * (j * (j - 1) / 2) + 11 * j := by
      have h2' := Int.mul_ediv_cancel' (Int.even_mul_pred_self j).two_dvd; linarith
    rw [hj, zpow_add₀ hq0, zpow_mul, zpow_ofNat, zpow_mul, zpow_ofNat, mul_zpow, mul_zpow, mul_zpow]
    ring
  have hshift1 : qPochhammerInf (-y * q) (q ^ 4) =
      (1 + y * q) * qPochhammerInf (-y * q ^ 5) (q ^ 4) := by
    have hs := qPochhammerInf_eq_mul_shift hq4 (-y * q)
    have ha : -y * q * q ^ 4 = -y * q ^ 5 := by ring
    rw [ha] at hs
    calc qPochhammerInf (-y * q) (q ^ 4)
        = (1 - -y * q) * qPochhammerInf (-y * q ^ 5) (q ^ 4) := hs
      _ = (1 + y * q) * qPochhammerInf (-y * q ^ 5) (q ^ 4) := by ring
  have hshift2 : (y * q) * qPochhammerInf (-q⁻¹ / y) (q ^ 4) =
      (1 + y * q) * qPochhammerInf (-q ^ 3 / y) (q ^ 4) := by
    have hs := qPochhammerInf_eq_mul_shift hq4 (-q⁻¹ / y)
    have ha : -q⁻¹ / y * q ^ 4 = -q ^ 3 / y := by field_simp [hy0, hq0]
    rw [ha] at hs
    rw [hs]
    field_simp [hy0, hq0]
    ring
  have hsum_eq : (∑' p : ℤ × ℤ,
        x ^ (paritySplitEquiv (Sum.inr p)).2 *
          y ^ ((paritySplitEquiv (Sum.inr p)).1 + (paritySplitEquiv (Sum.inr p)).2) *
          q ^ (2 * (paritySplitEquiv (Sum.inr p)).1 ^ 2 +
            2 * (paritySplitEquiv (Sum.inr p)).2 ^ 2 +
            2 * (paritySplitEquiv (Sum.inr p)).1 * (paritySplitEquiv (Sum.inr p)).2 +
            (paritySplitEquiv (Sum.inr p)).1)) =
      (x * y * q ^ 2) *
        (qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (-y * q ^ 5) (q ^ 4) *
          qPochhammerInf (-q⁻¹ / y) (q ^ 4)) *
        (qPochhammerInf (q ^ 12) (q ^ 12) * qPochhammerInf (-x ^ 2 * y * q ^ 11) (q ^ 12) *
          qPochhammerInf (-q / (x ^ 2 * y)) (q ^ 12)) := by
    rw [← hJ_B1, ← hJ_B2, mul_assoc (x * y * q ^ 2), tsum_mul_tsum_of_summable_norm hB1 hB2,
      ← tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    dsimp only [paritySplitEquiv, Equiv.coe_fn_mk]
    have h1 : p.1 - p.2 + (2 * p.2 + 1) = p.1 + p.2 + 1 := by ring
    have h2 : 2 * (p.1 - p.2) ^ 2 + 2 * (2 * p.2 + 1) ^ 2 +
        2 * (p.1 - p.2) * (2 * p.2 + 1) + (p.1 - p.2) =
        2 + (2 * p.1 ^ 2 + 3 * p.1) + (6 * p.2 ^ 2 + 5 * p.2) := by ring
    rw [h1, h2, zpow_add₀ hx0, zpow_one, zpow_mul, zpow_ofNat, mul_zpow,
      zpow_add₀ hy0, zpow_add₀ hy0, zpow_one, zpow_add₀ hq0, zpow_add₀ hq0, zpow_ofNat]
    ring
  rw [hsum_eq]
  have hprod_y :
      (y * q) * (qPochhammerInf (-y * q ^ 5) (q ^ 4) * qPochhammerInf (-q⁻¹ / y) (q ^ 4)) =
      qPochhammerInf (-y * q) (q ^ 4) * qPochhammerInf (-q ^ 3 / y) (q ^ 4) := by
    have h1 : (1 + y * q) * ((y * q) * (qPochhammerInf (-y * q ^ 5) (q ^ 4) *
        qPochhammerInf (-q⁻¹ / y) (q ^ 4))) =
        (1 + y * q) * (qPochhammerInf (-y * q) (q ^ 4) * qPochhammerInf (-q ^ 3 / y) (q ^ 4)) := by
      calc (1 + y * q) * ((y * q) * (qPochhammerInf (-y * q ^ 5) (q ^ 4) *
              qPochhammerInf (-q⁻¹ / y) (q ^ 4)))
          = ((1 + y * q) * qPochhammerInf (-y * q ^ 5) (q ^ 4)) *
              ((y * q) * qPochhammerInf (-q⁻¹ / y) (q ^ 4)) := by ring
        _ = qPochhammerInf (-y * q) (q ^ 4) *
              ((1 + y * q) * qPochhammerInf (-q ^ 3 / y) (q ^ 4)) := by rw [← hshift1, hshift2]
        _ = _ := by ring
    by_cases h1y : 1 + y * q = 0
    · have hyq : y * q = -1 := eq_neg_of_add_eq_zero_right h1y
      have harg1 : -y * q = 1 := by rw [neg_mul, hyq, neg_neg]
      have harg2 : -q⁻¹ / y = 1 := by
        have hy_eq : y = -q⁻¹ := by
          calc y = y * q * q⁻¹ := by field_simp [hq0]
            _ = (-1) * q⁻¹ := by rw [hyq]
            _ = -q⁻¹ := by ring
        rw [hy_eq, div_self (neg_ne_zero.mpr (inv_ne_zero hq0))]
      rw [harg1, harg2, qPochhammerInf_one_left, mul_zero, mul_zero, zero_mul]
    · exact mul_left_cancel₀ h1y h1
  calc (x * y * q ^ 2) *
        (qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (-y * q ^ 5) (q ^ 4) *
          qPochhammerInf (-q⁻¹ / y) (q ^ 4)) *
        (qPochhammerInf (q ^ 12) (q ^ 12) * qPochhammerInf (-x ^ 2 * y * q ^ 11) (q ^ 12) *
          qPochhammerInf (-q / (x ^ 2 * y)) (q ^ 12))
      = (x * q) *
          (qPochhammerInf (q ^ 4) (q ^ 4) *
            ((y * q) * (qPochhammerInf (-y * q ^ 5) (q ^ 4) *
              qPochhammerInf (-q⁻¹ / y) (q ^ 4)))) *
          (qPochhammerInf (q ^ 12) (q ^ 12) * qPochhammerInf (-x ^ 2 * y * q ^ 11) (q ^ 12) *
            qPochhammerInf (-q / (x ^ 2 * y)) (q ^ 12)) := by ring
    _ = _ := by rw [hprod_y]; ring

/-- Parity splitting of $\Theta_2(q y, x y; q^2)$ into two products of Jacobi triple products
for $\lVert q \rVert < 1$, $q \ne 0$, $x \ne 0$, and $y \ne 0$. -/
theorem thetaA_two_jacobi_split {x y q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx0 : x ≠ 0)
    (hy0 : y ≠ 0) :
    thetaA 2 (thetaAArgs 2 x y q) (q ^ 2) =
      (qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (-y * q ^ 3) (q ^ 4) *
          qPochhammerInf (-q / y) (q ^ 4)) *
        (qPochhammerInf (q ^ 12) (q ^ 12) * qPochhammerInf (-x ^ 2 * y * q ^ 5) (q ^ 12) *
          qPochhammerInf (-q ^ 7 / (x ^ 2 * y)) (q ^ 12)) +
      (x * q) *
        (qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (-y * q) (q ^ 4) *
          qPochhammerInf (-q ^ 3 / y) (q ^ 4)) *
        (qPochhammerInf (q ^ 12) (q ^ 12) * qPochhammerInf (-x ^ 2 * y * q ^ 11) (q ^ 12) *
          qPochhammerInf (-q / (x ^ 2 * y)) (q ^ 12)) := by
  have hsum_split := (paritySplitEquiv.summable_iff).mpr (summable_thetaA_two_terms hq hq0 hx0 hy0)
  have hsplit_eq :
      (∑' z : (ℤ × ℤ) ⊕ (ℤ × ℤ),
          x ^ (paritySplitEquiv z).2 * y ^ ((paritySplitEquiv z).1 + (paritySplitEquiv z).2) *
            q ^ (2 * (paritySplitEquiv z).1 ^ 2 + 2 * (paritySplitEquiv z).2 ^ 2 +
              2 * (paritySplitEquiv z).1 * (paritySplitEquiv z).2 + (paritySplitEquiv z).1)) =
        (∑' p : ℤ × ℤ,
          x ^ (paritySplitEquiv (Sum.inl p)).2 *
            y ^ ((paritySplitEquiv (Sum.inl p)).1 + (paritySplitEquiv (Sum.inl p)).2) *
            q ^ (2 * (paritySplitEquiv (Sum.inl p)).1 ^ 2 +
              2 * (paritySplitEquiv (Sum.inl p)).2 ^ 2 +
              2 * (paritySplitEquiv (Sum.inl p)).1 * (paritySplitEquiv (Sum.inl p)).2 +
              (paritySplitEquiv (Sum.inl p)).1)) +
        (∑' p : ℤ × ℤ,
          x ^ (paritySplitEquiv (Sum.inr p)).2 *
            y ^ ((paritySplitEquiv (Sum.inr p)).1 + (paritySplitEquiv (Sum.inr p)).2) *
            q ^ (2 * (paritySplitEquiv (Sum.inr p)).1 ^ 2 +
              2 * (paritySplitEquiv (Sum.inr p)).2 ^ 2 +
              2 * (paritySplitEquiv (Sum.inr p)).1 * (paritySplitEquiv (Sum.inr p)).2 +
              (paritySplitEquiv (Sum.inr p)).1)) :=
    (hsum_split.comp_injective Sum.inl_injective).tsum_sum
      (hsum_split.comp_injective Sum.inr_injective)
  rw [thetaA_two_eq hq0 hy0, ← paritySplitEquiv.tsum_eq, hsplit_eq,
    thetaA_two_even_branch hq hq0 hx0 hy0, thetaA_two_odd_branch hq hq0 hx0 hy0]

private lemma exp_a_two_eq (i j : ℤ) :
    2 * (i * (i - 1) / 2) + 2 * ((j + 1) * j / 2) + (j - i) * ((j - i) - 1) / 2 =
      (3 * i ^ 2 + 3 * j ^ 2 - 2 * i * j - i + j) / 2 := by
  have h1 : 2 * (i * (i - 1) / 2) = i * (i - 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_pred_self i).two_dvd
  have h2 : 2 * ((j + 1) * j / 2) = (j + 1) * j :=
    Int.mul_ediv_cancel' (int_even_succ_mul j).two_dvd
  obtain ⟨r, hr⟩ := (Int.even_mul_pred_self (j - i)).two_dvd
  have h3 : (j - i) * ((j - i) - 1) / 2 = r := by omega
  have h4 : 3 * i ^ 2 + 3 * j ^ 2 - 2 * i * j - i + j =
      2 * (i * (i - 1) + (j + 1) * j + r) := by
    linear_combination hr
  rw [h1, h2, h3, h4, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]

/-- Bilateral double-sum identity for $a = 2$ in pole-cleared `invQPochhammerZ` form: for
$\lVert q \rVert < 1$, $q \ne 0$, $x \ne 0$, $y \ne 0$, $x q^{2(m+1)} \ne 1$ for all
$m \in \mathbb{N}$, and $y q^{2(m+1)} \ne 1$ for all $m \in \mathbb{N}$,
$\sum_{i, j \in \mathbb{Z}} x^i y^j q^{(3 i^2 + 3 j^2 - 2 i j - i + j) / 2}
\,\mathrm{invQPochhammerZ}(x q^2, q^2, i)\,\mathrm{invQPochhammerZ}(y q^2, q^2, j) =
\frac{(q; q)_\infty}{(x q^2, y q^2, q^2; q^2)_\infty}
\bigl((q^4, -y q^3, -q / y; q^4)_\infty (q^{12}, -x^2 y q^5, -q^7 / (x^2 y); q^{12})_\infty +
x q (q^4, -y q, -q^3 / y; q^4)_\infty
(q^{12}, -x^2 y q^{11}, -q / (x^2 y); q^{12})_\infty\bigr)$. -/
theorem main_theorem_a_eq_two {x y q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx_pole : ∀ m : ℕ, x * q ^ (2 * (m + 1)) ≠ 1)
    (hy_pole : ∀ m : ℕ, y * q ^ (2 * (m + 1)) ≠ 1) :
    (∑' p : ℤ × ℤ,
        x ^ p.1 * y ^ p.2 *
          q ^ ((3 * p.1 ^ 2 + 3 * p.2 ^ 2 - 2 * p.1 * p.2 - p.1 + p.2) / 2) *
          (invQPochhammerZ (x * q ^ 2) (q ^ 2) p.1 *
            invQPochhammerZ (y * q ^ 2) (q ^ 2) p.2)) =
      (qPochhammerInf q q /
          (qPochhammerInf (x * q ^ 2) (q ^ 2) * qPochhammerInf (y * q ^ 2) (q ^ 2) *
            qPochhammerInf (q ^ 2) (q ^ 2))) *
        ((qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (-y * q ^ 3) (q ^ 4) *
            qPochhammerInf (-q / y) (q ^ 4)) *
          (qPochhammerInf (q ^ 12) (q ^ 12) * qPochhammerInf (-x ^ 2 * y * q ^ 5) (q ^ 12) *
            qPochhammerInf (-q ^ 7 / (x ^ 2 * y)) (q ^ 12)) +
        (x * q) *
          (qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (-y * q) (q ^ 4) *
            qPochhammerInf (-q ^ 3 / y) (q ^ 4)) *
          (qPochhammerInf (q ^ 12) (q ^ 12) * qPochhammerInf (-x ^ 2 * y * q ^ 11) (q ^ 12) *
            qPochhammerInf (-q / (x ^ 2 * y)) (q ^ 12))) := by
  have hgen := main_theorem_general (a := 2) (by decide) hq hq0 hx0 hy0
    (fun m ↦ by simpa using hx_pole m) (fun m ↦ by simpa using hy_pole m)
  simp only [Nat.reduceSubDiff, pow_one, Nat.cast_ofNat] at hgen
  simp_rw [exp_a_two_eq] at hgen
  rw [hgen, thetaA_two_jacobi_split hq hq0 hx0 hy0]

/-- Guarded `qPochhammerZ` quotient form of the $a = 2$ bilateral double-sum identity under
two-sided pole avoidance $x (q^2)^m \ne 1$ and $y (q^2)^m \ne 1$ ($m \in \mathbb{Z}$). -/
theorem main_theorem_a_eq_two_qPochhammerZ {x y q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx_pole : ∀ m : ℤ, x * (q ^ 2) ^ m ≠ 1) (hy_pole : ∀ m : ℤ, y * (q ^ 2) ^ m ≠ 1) :
    (∑' p : ℤ × ℤ,
        x ^ p.1 * y ^ p.2 *
          q ^ ((3 * p.1 ^ 2 + 3 * p.2 ^ 2 - 2 * p.1 * p.2 - p.1 + p.2) / 2) /
          (qPochhammerZ (x * q ^ 2) (q ^ 2) p.1 * qPochhammerZ (y * q ^ 2) (q ^ 2) p.2)) =
      (qPochhammerInf q q /
          (qPochhammerInf (x * q ^ 2) (q ^ 2) * qPochhammerInf (y * q ^ 2) (q ^ 2) *
            qPochhammerInf (q ^ 2) (q ^ 2))) *
        ((qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (-y * q ^ 3) (q ^ 4) *
            qPochhammerInf (-q / y) (q ^ 4)) *
          (qPochhammerInf (q ^ 12) (q ^ 12) * qPochhammerInf (-x ^ 2 * y * q ^ 5) (q ^ 12) *
            qPochhammerInf (-q ^ 7 / (x ^ 2 * y)) (q ^ 12)) +
        (x * q) *
          (qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (-y * q) (q ^ 4) *
            qPochhammerInf (-q ^ 3 / y) (q ^ 4)) *
          (qPochhammerInf (q ^ 12) (q ^ 12) * qPochhammerInf (-x ^ 2 * y * q ^ 11) (q ^ 12) *
            qPochhammerInf (-q / (x ^ 2 * y)) (q ^ 12))) := by
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hshift : ∀ {w : ℂ}, (∀ m : ℤ, w * (q ^ 2) ^ m ≠ 1) →
      ∀ m : ℤ, (w * q ^ 2) * (q ^ 2) ^ m ≠ 1 := fun {w} hw m ↦ by
    have hpow : (w * q ^ 2) * (q ^ 2) ^ m = w * (q ^ 2) ^ (1 + m) := by
      rw [zpow_add₀ hq20, zpow_one]; ring
    rw [hpow]; exact hw (1 + m)
  rw [← main_theorem_a_eq_two hq hq0 hx0 hy0
    (fun m ↦ by simpa only [zpow_natCast, ← pow_mul] using hx_pole ((m + 1 : ℕ) : ℤ))
    (fun m ↦ by simpa only [zpow_natCast, ← pow_mul] using hy_pole ((m + 1 : ℕ) : ℤ))]
  refine tsum_congr fun p ↦ ?_
  rw [div_eq_mul_inv, mul_inv,
    invQPochhammerZ_eq_inv_qPochhammerZ hq20 (hshift hx_pole) p.1,
    invQPochhammerZ_eq_inv_qPochhammerZ hq20 (hshift hy_pole) p.2]

end CaseATwo

/-! ### 3. Unit Specialization $x = y = 1$ (Equation (3.3) and Theorem 1.1, Equation (1.10)) -/

section UnitSpecialization

/-- Shifted Euler--Durfee summation identity: for $\lVert q \rVert < 1$ and any $m \in \mathbb{N}$,
$\sum_{k = 0}^\infty \frac{q^{k (k + m)}}{(q; q)_k (q; q)_{m + k}} = \frac{1}{(q; q)_\infty}$. -/
theorem tsum_shifted_durfee {q : ℂ} (hq : ‖q‖ < 1) (m : ℕ) :
    (∑' k : ℕ, q ^ (k * (k + m)) / (qPochhammer q q k * qPochhammer q q (m + k))) =
      (qPochhammerInf q q)⁻¹ := by
  have hdurfee := tsum_durfee_mul_qPochhammerInf hq (q ^ (m + 1))
  have hq_ne : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hsum : (∑' k : ℕ, q ^ (k * (k + m)) / (qPochhammer q q k * qPochhammer q q (m + k))) *
      qPochhammerInf q q = 1 := by
    rw [← tsum_mul_right, ← hdurfee]
    refine tsum_congr fun k ↦ ?_
    have hsplit := qPochhammerInf_eq_qPochhammer_mul hq q (m + k)
    have hqp_ne : qPochhammer q q (m + k) ≠ 0 := qPochhammer_self_ne_zero_of_norm_lt_one hq (m + k)
    have hpow1 : q ^ (m + 1) * q ^ k = q * q ^ (m + k) := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    have hpow2 : q ^ (k * (k - 1)) * (q ^ (m + 1)) ^ k = q ^ (k * (k + m)) := by
      rw [← pow_mul, ← pow_add]
      congr 1
      have h1 : k * (k - 1) + (m + 1) * k = k * (k + m) := by
        cases k with
        | zero => simp
        | succ k => simp; ring
      exact h1
    rw [hpow1, hsplit, hpow2]
    field_simp [hqp_ne]
  exact eq_inv_of_mul_eq_one_left hsum

private def diagSplitEquiv : ℤ × ℕ ≃ ℕ × ℕ where
  toFun p := if 0 ≤ p.1 then (p.2, p.2 + p.1.toNat) else (p.2 + (-p.1).toNat, p.2)
  invFun q := ((q.2 : ℤ) - (q.1 : ℤ), min q.1 q.2)
  left_inv p := by
    by_cases hp : 0 ≤ p.1
    · simp only [hp, ↓reduceIte]
      refine Prod.ext ?_ ?_ <;> omega
    · simp only [hp, ↓reduceIte]
      refine Prod.ext ?_ ?_ <;> omega
  right_inv q := by
    by_cases hq : q.1 ≤ q.2
    · have hp : 0 ≤ (q.2 : ℤ) - (q.1 : ℤ) := by omega
      simp only [hp, ↓reduceIte]
      refine Prod.ext ?_ ?_ <;> omega
    · have hp : ¬ (0 ≤ (q.2 : ℤ) - (q.1 : ℤ)) := by omega
      simp only [hp, ↓reduceIte]
      refine Prod.ext ?_ ?_ <;> omega

private lemma diag_exp_nonneg (a n m : ℕ) :
    (a : ℤ) * ((n : ℤ) * ((n : ℤ) - 1) / 2) +
        (a : ℤ) * (((n + m : ℕ) + 1) * (n + m : ℕ) / 2) +
        (((n + m : ℕ) : ℤ) - (n : ℤ)) * ((((n + m : ℕ) : ℤ) - (n : ℤ)) - 1) / 2 =
      ((a * (n * (n + m)) : ℕ) : ℤ) +
        (((m : ℤ) * ((m : ℤ) - 1) / 2) + (a : ℤ) * (((m : ℤ) + 1) * (m : ℤ) / 2)) := by
  have h1 : 2 * ((n : ℤ) * ((n : ℤ) - 1) / 2) = (n : ℤ) * ((n : ℤ) - 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_pred_self _).two_dvd
  have h2 : 2 * ((((n + m : ℕ) : ℤ) + 1) * ((n + m : ℕ) : ℤ) / 2) =
      (((n + m : ℕ) : ℤ) + 1) * ((n + m : ℕ) : ℤ) :=
    Int.mul_ediv_cancel' (int_even_succ_mul _).two_dvd
  have h3 : 2 * ((((n + m : ℕ) : ℤ) - (n : ℤ)) * ((((n + m : ℕ) : ℤ) - (n : ℤ)) - 1) / 2) =
      (((n + m : ℕ) : ℤ) - (n : ℤ)) * ((((n + m : ℕ) : ℤ) - (n : ℤ)) - 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_pred_self _).two_dvd
  have h4 : 2 * ((m : ℤ) * ((m : ℤ) - 1) / 2) = (m : ℤ) * ((m : ℤ) - 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_pred_self _).two_dvd
  have h5 : 2 * (((m : ℤ) + 1) * (m : ℤ) / 2) = ((m : ℤ) + 1) * (m : ℤ) :=
    Int.mul_ediv_cancel' (int_even_succ_mul _).two_dvd
  refine mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) ?_
  calc (2 : ℤ) *
        ((a : ℤ) * ((n : ℤ) * ((n : ℤ) - 1) / 2) +
          (a : ℤ) * (((n + m : ℕ) + 1) * (n + m : ℕ) / 2) +
          (((n + m : ℕ) : ℤ) - (n : ℤ)) * ((((n + m : ℕ) : ℤ) - (n : ℤ)) - 1) / 2)
      = (a : ℤ) * (2 * ((n : ℤ) * ((n : ℤ) - 1) / 2)) +
          (a : ℤ) * (2 * ((((n + m : ℕ) : ℤ) + 1) * ((n + m : ℕ) : ℤ) / 2)) +
          (2 * ((((n + m : ℕ) : ℤ) - (n : ℤ)) * ((((n + m : ℕ) : ℤ) - (n : ℤ)) - 1) / 2)) := by
          push_cast; ring
    _ = (a : ℤ) * ((n : ℤ) * ((n : ℤ) - 1)) +
          (a : ℤ) * ((((n + m : ℕ) : ℤ) + 1) * ((n + m : ℕ) : ℤ)) +
          (((n + m : ℕ) : ℤ) - (n : ℤ)) * ((((n + m : ℕ) : ℤ) - (n : ℤ)) - 1) := by
          rw [h1, h2, h3]
    _ = 2 * ((a * (n * (n + m)) : ℕ) : ℤ) +
          (((m : ℤ) * ((m : ℤ) - 1)) + (a : ℤ) * (((m : ℤ) + 1) * (m : ℤ))) := by
          push_cast; ring
    _ = 2 * ((a * (n * (n + m)) : ℕ) : ℤ) +
          ((2 * ((m : ℤ) * ((m : ℤ) - 1) / 2)) +
            (a : ℤ) * (2 * (((m : ℤ) + 1) * (m : ℤ) / 2))) := by
          rw [h4, h5]
    _ = (2 : ℤ) *
          (((a * (n * (n + m)) : ℕ) : ℤ) +
            (((m : ℤ) * ((m : ℤ) - 1) / 2) + (a : ℤ) * (((m : ℤ) + 1) * (m : ℤ) / 2))) := by
          ring

private lemma diag_exp_neg (a n m : ℕ) :
    (a : ℤ) * (((n + m : ℕ) : ℤ) * (((n + m : ℕ) : ℤ) - 1) / 2) +
        (a : ℤ) * (((n : ℤ) + 1) * (n : ℤ) / 2) +
        ((n : ℤ) - ((n + m : ℕ) : ℤ)) * (((n : ℤ) - ((n + m : ℕ) : ℤ)) - 1) / 2 =
      ((a * (n * (n + m)) : ℕ) : ℤ) +
        (((-(m : ℤ)) * ((-(m : ℤ)) - 1) / 2) + (a : ℤ) * (((-(m : ℤ)) + 1) * (-(m : ℤ)) / 2)) := by
  have h1 : 2 * (((n + m : ℕ) : ℤ) * (((n + m : ℕ) : ℤ) - 1) / 2) =
      ((n + m : ℕ) : ℤ) * (((n + m : ℕ) : ℤ) - 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_pred_self _).two_dvd
  have h2 : 2 * (((n : ℤ) + 1) * (n : ℤ) / 2) = ((n : ℤ) + 1) * (n : ℤ) :=
    Int.mul_ediv_cancel' (int_even_succ_mul _).two_dvd
  have h3 : 2 * (((n : ℤ) - ((n + m : ℕ) : ℤ)) * (((n : ℤ) - ((n + m : ℕ) : ℤ)) - 1) / 2) =
      ((n : ℤ) - ((n + m : ℕ) : ℤ)) * (((n : ℤ) - ((n + m : ℕ) : ℤ)) - 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_pred_self _).two_dvd
  have h4 : 2 * ((-(m : ℤ)) * ((-(m : ℤ)) - 1) / 2) = (-(m : ℤ)) * ((-(m : ℤ)) - 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_pred_self _).two_dvd
  have h5 : 2 * (((-(m : ℤ)) + 1) * (-(m : ℤ)) / 2) = ((-(m : ℤ)) + 1) * (-(m : ℤ)) :=
    Int.mul_ediv_cancel' (int_even_succ_mul _).two_dvd
  refine mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) ?_
  calc (2 : ℤ) *
        ((a : ℤ) * (((n + m : ℕ) : ℤ) * (((n + m : ℕ) : ℤ) - 1) / 2) +
          (a : ℤ) * (((n : ℤ) + 1) * (n : ℤ) / 2) +
          ((n : ℤ) - ((n + m : ℕ) : ℤ)) * (((n : ℤ) - ((n + m : ℕ) : ℤ)) - 1) / 2)
      = (a : ℤ) * (2 * (((n + m : ℕ) : ℤ) * (((n + m : ℕ) : ℤ) - 1) / 2)) +
          (a : ℤ) * (2 * (((n : ℤ) + 1) * (n : ℤ) / 2)) +
          (2 * (((n : ℤ) - ((n + m : ℕ) : ℤ)) * (((n : ℤ) - ((n + m : ℕ) : ℤ)) - 1) / 2)) := by
          ring
    _ = (a : ℤ) * (((n + m : ℕ) : ℤ) * (((n + m : ℕ) : ℤ) - 1)) +
          (a : ℤ) * (((n : ℤ) + 1) * (n : ℤ)) +
          ((n : ℤ) - ((n + m : ℕ) : ℤ)) * (((n : ℤ) - ((n + m : ℕ) : ℤ)) - 1) := by
          rw [h1, h2, h3]
    _ = 2 * ((a * (n * (n + m)) : ℕ) : ℤ) +
          (((-(m : ℤ)) * ((-(m : ℤ)) - 1)) + (a : ℤ) * (((-(m : ℤ)) + 1) * (-(m : ℤ)))) := by
          push_cast; ring
    _ = 2 * ((a * (n * (n + m)) : ℕ) : ℤ) +
          ((2 * ((-(m : ℤ)) * ((-(m : ℤ)) - 1) / 2)) +
            (a : ℤ) * (2 * (((-(m : ℤ)) + 1) * (-(m : ℤ)) / 2))) := by
          rw [h4, h5]
    _ = (2 : ℤ) *
          (((a * (n * (n + m)) : ℕ) : ℤ) +
            (((-(m : ℤ)) * ((-(m : ℤ)) - 1) / 2) +
              (a : ℤ) * (((-(m : ℤ)) + 1) * (-(m : ℤ)) / 2))) := by
          ring

private lemma norm_qPochhammerInf_le_exp {w qa : ℂ} (hqa : ‖qa‖ < 1) :
    ‖qPochhammerInf w qa‖ ≤ Real.exp (‖w‖ / (1 - ‖qa‖)) := by
  have hfin : ∀ N : ℕ, ‖qPochhammer w qa N‖ ≤ Real.exp (‖w‖ / (1 - ‖qa‖)) := fun N ↦ by
    have hstep : ‖qPochhammer w qa N‖ ≤ Real.exp (‖w‖ * ∑ j ∈ Finset.range N, ‖qa‖ ^ j) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [qPochhammer_succ, norm_mul, Finset.sum_range_succ, mul_add, Real.exp_add]
        have h1 : ‖1 - w * qa ^ N‖ ≤ 1 + ‖w‖ * ‖qa‖ ^ N := by
          calc ‖1 - w * qa ^ N‖ ≤ ‖(1 : ℂ)‖ + ‖w * qa ^ N‖ := norm_sub_le _ _
            _ = 1 + ‖w‖ * ‖qa‖ ^ N := by rw [norm_one, norm_mul, norm_pow]
        have h2 : 1 + ‖w‖ * ‖qa‖ ^ N ≤ Real.exp (‖w‖ * ‖qa‖ ^ N) := by
          linarith [Real.add_one_le_exp (‖w‖ * ‖qa‖ ^ N)]
        exact mul_le_mul ih (h1.trans h2) (norm_nonneg _) (Real.exp_pos _).le
    refine hstep.trans (Real.exp_le_exp.mpr ?_)
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ∑ j ∈ Finset.range N, ‖qa‖ ^ j
        ≤ ∑' j : ℕ, ‖qa‖ ^ j :=
          (summable_geometric_of_lt_one (norm_nonneg _) hqa).sum_le_tsum (Finset.range N)
            fun _ _ ↦ pow_nonneg (norm_nonneg _) _
      _ = (1 - ‖qa‖)⁻¹ := tsum_geometric_of_lt_one (norm_nonneg _) hqa
  exact isClosed_Iic.mem_of_tendsto (tendsto_qPochhammer hqa w).norm
    (Filter.Eventually.of_forall hfin)

private lemma norm_inv_qPochhammer_self_le {qa : ℂ} (hqa : ‖qa‖ < 1) (n : ℕ) :
    ‖qPochhammer qa qa n‖⁻¹ ≤ 2 * Real.exp (‖qa‖ / (1 - ‖qa‖)) / ‖qPochhammerInf qa qa‖ := by
  have hinf_pos : 0 < ‖qPochhammerInf qa qa‖ :=
    norm_pos_iff.mpr (qPochhammerInf_ne_zero_of_norm_lt_one hqa hqa)
  have hfin_pos : 0 < ‖qPochhammer qa qa n‖ :=
    norm_pos_iff.mpr (qPochhammer_self_ne_zero_of_norm_lt_one hqa n)
  have hsplit := congrArg norm (qPochhammerInf_eq_qPochhammer_mul hqa qa n)
  rw [norm_mul] at hsplit
  have htail : ‖qPochhammerInf (qa * qa ^ n) qa‖ ≤ 2 * Real.exp (‖qa‖ / (1 - ‖qa‖)) := by
    have h1 := norm_qPochhammerInf_le_exp (w := qa * qa ^ n) hqa
    have h2 : ‖qa * qa ^ n‖ / (1 - ‖qa‖) ≤ ‖qa‖ / (1 - ‖qa‖) := by
      refine div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hqa.le)
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hqa.le)
    have h3 : Real.exp (‖qa‖ / (1 - ‖qa‖)) ≤ 2 * Real.exp (‖qa‖ / (1 - ‖qa‖)) := by
      linarith [Real.exp_pos (‖qa‖ / (1 - ‖qa‖))]
    exact h1.trans ((Real.exp_le_exp.mpr h2).trans h3)
  have hbound : ‖qPochhammerInf qa qa‖ ≤
      ‖qPochhammer qa qa n‖ * (2 * Real.exp (‖qa‖ / (1 - ‖qa‖))) := by
    rw [hsplit]
    exact mul_le_mul_of_nonneg_left htail hfin_pos.le
  rw [inv_eq_one_div, div_le_div_iff₀ hfin_pos hinf_pos]
  linarith

private lemma unit_sum_exp_eq (a : ℕ) (k : ℤ) :
    (k * (k - 1) / 2) + (a : ℤ) * ((k + 1) * k / 2) =
      ((a + 1 : ℕ) : ℤ) * (k * (k - 1) / 2) + (a : ℤ) * k := by
  have h1 : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_pred_self k).two_dvd
  have h2 : 2 * ((k + 1) * k / 2) = (k + 1) * k :=
    Int.mul_ediv_cancel' (int_even_succ_mul k).two_dvd
  refine mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) ?_
  calc (2 : ℤ) * ((k * (k - 1) / 2) + (a : ℤ) * ((k + 1) * k / 2))
      = (2 * (k * (k - 1) / 2)) + (a : ℤ) * (2 * ((k + 1) * k / 2)) := by ring
    _ = k * (k - 1) + (a : ℤ) * ((k + 1) * k) := by rw [h1, h2]
    _ = ((a + 1 : ℕ) : ℤ) * (k * (k - 1)) + 2 * ((a : ℤ) * k) := by push_cast; ring
    _ = ((a + 1 : ℕ) : ℤ) * (2 * (k * (k - 1) / 2)) + 2 * ((a : ℤ) * k) := by rw [h1]
    _ = (2 : ℤ) * (((a + 1 : ℕ) : ℤ) * (k * (k - 1) / 2) + (a : ℤ) * k) := by ring

/-- Unilateral double-sum evaluation into a single Jacobi triple product quotient: for $a \ge 1$
and $\lVert q \rVert < 1$,
$\sum_{i, j \ge 0} \frac{q^{a \binom{i}{2} + a \binom{j+1}{2} + \binom{j-i}{2}}}
{(q^a; q^a)_i (q^a; q^a)_j} =
\frac{(-q, -q^a, q^{a+1}; q^{a+1})_\infty}{(q^a; q^a)_\infty}$. -/
theorem wang_double_sum_specialization {a : ℕ} (ha : 0 < a) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ,
        q ^ ((a : ℤ) * ((p.1 : ℤ) * ((p.1 : ℤ) - 1) / 2) +
            (a : ℤ) * (((p.2 : ℤ) + 1) * (p.2 : ℤ) / 2) +
            ((p.2 : ℤ) - (p.1 : ℤ)) * (((p.2 : ℤ) - (p.1 : ℤ)) - 1) / 2) /
          (qPochhammer (q ^ a) (q ^ a) p.1 * qPochhammer (q ^ a) (q ^ a) p.2)) =
      (qPochhammerInf (-q) (q ^ (a + 1)) * qPochhammerInf (-q ^ a) (q ^ (a + 1)) *
          qPochhammerInf (q ^ (a + 1)) (q ^ (a + 1))) /
        qPochhammerInf (q ^ a) (q ^ a) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hprod1 : qPochhammerInf (0 : ℂ) ((0 : ℂ) ^ (a + 1)) = 1 :=
      qPochhammerInf_zero_left _
    have hprod2 : qPochhammerInf (-(0 : ℂ) ^ a) ((0 : ℂ) ^ (a + 1)) = 1 := by
      rw [zero_pow ha.ne', neg_zero, qPochhammerInf_zero_left]
    rw [neg_zero, hprod1, hprod2, zero_pow ha.ne', qPochhammerInf_zero_left, one_mul,
      div_one, tsum_eq_single (0, 0)]
    · simp
    · intro p hp
      have hexp_ne : (a : ℤ) * ((p.1 : ℤ) * ((p.1 : ℤ) - 1) / 2) +
          (a : ℤ) * (((p.2 : ℤ) + 1) * (p.2 : ℤ) / 2) +
          ((p.2 : ℤ) - (p.1 : ℤ)) * (((p.2 : ℤ) - (p.1 : ℤ)) - 1) / 2 ≠ 0 := by
        have h1 : 2 * ((p.1 : ℤ) * ((p.1 : ℤ) - 1) / 2) = (p.1 : ℤ) * ((p.1 : ℤ) - 1) :=
          Int.mul_ediv_cancel' (Int.even_mul_pred_self _).two_dvd
        have h2 : 2 * (((p.2 : ℤ) + 1) * (p.2 : ℤ) / 2) = ((p.2 : ℤ) + 1) * (p.2 : ℤ) :=
          Int.mul_ediv_cancel' (int_even_succ_mul _).two_dvd
        have h3 : 2 * (((p.2 : ℤ) - (p.1 : ℤ)) * (((p.2 : ℤ) - (p.1 : ℤ)) - 1) / 2) =
            ((p.2 : ℤ) - (p.1 : ℤ)) * (((p.2 : ℤ) - (p.1 : ℤ)) - 1) :=
          Int.mul_ediv_cancel' (Int.even_mul_pred_self _).two_dvd
        rcases p with ⟨i, j⟩
        have hne : i ≠ 0 ∨ j ≠ 0 := by
          by_contra h
          push Not at h
          exact hp (Prod.ext h.1 h.2)
        have hnonneg1 : 0 ≤ (i : ℤ) * ((i : ℤ) - 1) := by
          rcases i with _ | i
          · simp
          · push_cast; nlinarith
        have hnonneg2 : 0 ≤ ((j : ℤ) + 1) * (j : ℤ) := by nlinarith
        have hnonneg3 : 0 ≤ ((j : ℤ) - (i : ℤ)) * (((j : ℤ) - (i : ℤ)) - 1) := by
          rcases lt_trichotomy ((j : ℤ) - (i : ℤ)) 0 with hlt | heq | hgt
          · nlinarith
          · rw [heq]; simp
          · have : 1 ≤ (j : ℤ) - (i : ℤ) := by omega
            nlinarith
        rcases hne with hi | hj
        · by_cases hi1 : i = 1
          · subst hi1
            rcases j with _ | j
            · simp only [Nat.cast_zero, Nat.cast_one, sub_self, mul_zero, zero_add,
                zero_sub, Int.zero_ediv, neg_mul, one_mul]
              have : (-1 : ℤ) * (-1 - 1) / 2 = 1 := by decide
              omega
            · have : 2 ≤ ((j + 1 : ℕ) + 1) * ((j + 1 : ℕ) : ℤ) := by push_cast; nlinarith
              nlinarith
          · have : 2 ≤ (i : ℤ) * ((i : ℤ) - 1) := by
              have hi2 : (2 : ℤ) ≤ (i : ℤ) := by exact_mod_cast (show 2 ≤ i by omega)
              nlinarith
            nlinarith
        · have : 2 ≤ ((j : ℤ) + 1) * (j : ℤ) := by
            have hj1 : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast (show 1 ≤ j by omega)
            nlinarith
          nlinarith
      rw [zero_zpow _ hexp_ne, zero_div]
  have hqa : ‖q ^ a‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq ha.ne'
  have hqa1 : ‖q ^ (a + 1)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero a)
  have hqa0 : q ^ a ≠ 0 := pow_ne_zero a hq0
  have hqa_inf_ne : qPochhammerInf (q ^ a) (q ^ a) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hqa hqa
  rw [← diagSplitEquiv.tsum_eq]
  have hterm_eq : ∀ r : ℤ × ℕ,
      q ^ ((a : ℤ) * (((diagSplitEquiv r).1 : ℤ) * (((diagSplitEquiv r).1 : ℤ) - 1) / 2) +
          (a : ℤ) * ((((diagSplitEquiv r).2 : ℤ) + 1) * ((diagSplitEquiv r).2 : ℤ) / 2) +
          (((diagSplitEquiv r).2 : ℤ) - ((diagSplitEquiv r).1 : ℤ)) *
            ((((diagSplitEquiv r).2 : ℤ) - ((diagSplitEquiv r).1 : ℤ)) - 1) / 2) /
        (qPochhammer (q ^ a) (q ^ a) (diagSplitEquiv r).1 *
          qPochhammer (q ^ a) (q ^ a) (diagSplitEquiv r).2) =
      q ^ ((r.1 * (r.1 - 1) / 2) + (a : ℤ) * ((r.1 + 1) * r.1 / 2)) *
        ((q ^ a) ^ (r.2 * (r.2 + r.1.natAbs)) /
          (qPochhammer (q ^ a) (q ^ a) r.2 * qPochhammer (q ^ a) (q ^ a) (r.1.natAbs + r.2))) := by
    intro ⟨k, n⟩
    dsimp only [diagSplitEquiv, Equiv.coe_fn_mk]
    split_ifs with hk
    · have hm : k.toNat = k.natAbs := by omega
      have hpos : ((k.natAbs : ℕ) : ℤ) = k := by omega
      rw [hm, diag_exp_nonneg a n k.natAbs, hpos, zpow_add₀ hq0, zpow_natCast, pow_mul,
        mul_comm (qPochhammer (q ^ a) (q ^ a) n), add_comm n k.natAbs]
      ring
    · have hm : (-k).toNat = k.natAbs := by omega
      have hneg : -((k.natAbs : ℕ) : ℤ) = k := by omega
      rw [hm, diag_exp_neg a n k.natAbs, hneg, zpow_add₀ hq0, zpow_natCast, pow_mul,
        add_comm n k.natAbs]
      ring
  simp_rw [hterm_eq]
  have hk_sum : Summable fun k : ℤ ↦
      ‖q ^ ((k * (k - 1) / 2) + (a : ℤ) * ((k + 1) * k / 2))‖ := by
    refine (summable_norm_jacobi_triple_product hqa1 hqa0).congr fun k ↦ ?_
    rw [unit_sum_exp_eq a k, zpow_add₀ hq0, zpow_mul, zpow_natCast, zpow_mul, zpow_natCast]
    simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  let B : ℝ := 2 * Real.exp (‖q ^ a‖ / (1 - ‖q ^ a‖)) / ‖qPochhammerInf (q ^ a) (q ^ a)‖
  have hn_sum : Summable fun n : ℕ ↦ B ^ 2 * ‖q ^ a‖ ^ n :=
    (summable_geometric_of_lt_one (norm_nonneg _) hqa).mul_left (B ^ 2)
  have hpair_sum : Summable fun r : ℤ × ℕ ↦
      q ^ ((r.1 * (r.1 - 1) / 2) + (a : ℤ) * ((r.1 + 1) * r.1 / 2)) *
        ((q ^ a) ^ (r.2 * (r.2 + r.1.natAbs)) /
          (qPochhammer (q ^ a) (q ^ a) r.2 * qPochhammer (q ^ a) (q ^ a) (r.1.natAbs + r.2))) := by
    refine (Summable.mul_of_nonneg hk_sum hn_sum
      (fun _ ↦ norm_nonneg _)
      (fun n ↦ mul_nonneg (sq_nonneg B) (pow_nonneg (norm_nonneg _) n))).of_norm_bounded fun r ↦ ?_
    rw [norm_mul, norm_div, norm_mul, norm_pow, div_eq_mul_inv, mul_inv]
    have h1 : ‖qPochhammer (q ^ a) (q ^ a) r.2‖⁻¹ ≤ B :=
      norm_inv_qPochhammer_self_le hqa r.2
    have h2 : ‖qPochhammer (q ^ a) (q ^ a) (r.1.natAbs + r.2)‖⁻¹ ≤ B :=
      norm_inv_qPochhammer_self_le hqa (r.1.natAbs + r.2)
    have hpow : ‖q ^ a‖ ^ (r.2 * (r.2 + r.1.natAbs)) ≤ ‖q ^ a‖ ^ r.2 := by
      refine pow_le_pow_of_le_one (norm_nonneg _) hqa.le ?_
      rcases r with ⟨k, _ | n⟩
      · simp
      · exact Nat.le_mul_of_pos_right _ (by omega)
    have hB_nonneg : 0 ≤ B := by
      dsimp only [B]; positivity
    have h12 : ‖qPochhammer (q ^ a) (q ^ a) r.2‖⁻¹ *
        ‖qPochhammer (q ^ a) (q ^ a) (r.1.natAbs + r.2)‖⁻¹ ≤ B ^ 2 := by
      rw [sq]; exact mul_le_mul h1 h2 (inv_nonneg.mpr (norm_nonneg _)) hB_nonneg
    calc ‖q ^ ((r.1 * (r.1 - 1) / 2) + (a : ℤ) * ((r.1 + 1) * r.1 / 2))‖ *
          (‖q ^ a‖ ^ (r.2 * (r.2 + r.1.natAbs)) *
            (‖qPochhammer (q ^ a) (q ^ a) r.2‖⁻¹ *
              ‖qPochhammer (q ^ a) (q ^ a) (r.1.natAbs + r.2)‖⁻¹))
        ≤ ‖q ^ ((r.1 * (r.1 - 1) / 2) + (a : ℤ) * ((r.1 + 1) * r.1 / 2))‖ *
          (‖q ^ a‖ ^ r.2 * B ^ 2) := by
          gcongr
      _ = ‖q ^ ((r.1 * (r.1 - 1) / 2) + (a : ℤ) * ((r.1 + 1) * r.1 / 2))‖ *
          (B ^ 2 * ‖q ^ a‖ ^ r.2) := by ring
  rw [hpair_sum.tsum_prod]
  conv_lhs =>
    arg 1; ext k
    dsimp only
    rw [tsum_mul_left, tsum_shifted_durfee hqa]
  rw [tsum_mul_right]
  have hjtp := tsum_jacobi_triple_product_pos hqa1 hqa0
  have h1 : -(q ^ a) = -q ^ a := by ring
  have h2 : -(q ^ (a + 1)) / q ^ a = -q := by
    rw [pow_succ', neg_div, mul_div_cancel_right₀ _ hqa0]
  rw [h1, h2] at hjtp
  have hsum_k : (∑' k : ℤ, q ^ ((k * (k - 1) / 2) + (a : ℤ) * ((k + 1) * k / 2))) =
      qPochhammerInf (q ^ (a + 1)) (q ^ (a + 1)) * qPochhammerInf (-q ^ a) (q ^ (a + 1)) *
        qPochhammerInf (-q) (q ^ (a + 1)) := by
    rw [← hjtp]
    refine tsum_congr fun k ↦ ?_
    rw [unit_sum_exp_eq a k, zpow_add₀ hq0, zpow_mul, zpow_natCast, zpow_mul, zpow_natCast]
  rw [hsum_k, inv_eq_one_div]
  ring

/-- Closed-form infinite-product evaluation of $\Theta_a(q, q^2, \dots, q^{a-1}, 1; q^a)$ for
$a \ge 1$, $\lVert q \rVert < 1$, and $q \ne 0$:
$\Theta_a(q, q^2, \dots, q^{a-1}, 1; q^a) =
\frac{(q^a; q^a)_\infty^a (-q, -q^a, q^{a+1}; q^{a+1})_\infty}{(q; q)_\infty}$. -/
theorem main_theorem_thetaA_unit {a : ℕ} (ha : 0 < a) {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    thetaA a (thetaAArgs a 1 1 q) (q ^ a) =
      (qPochhammerInf (q ^ a) (q ^ a) ^ a *
          (qPochhammerInf (-q) (q ^ (a + 1)) * qPochhammerInf (-q ^ a) (q ^ (a + 1)) *
            qPochhammerInf (q ^ (a + 1)) (q ^ (a + 1)))) /
        qPochhammerInf q q := by
  have hqa : ‖q ^ a‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq ha.ne'
  have hqa0 : q ^ a ≠ 0 := pow_ne_zero a hq0
  have hq_ne : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hqa_ne : qPochhammerInf (q ^ a) (q ^ a) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hqa hqa
  have hgen := main_theorem_general_of_norm_le_one ha hq hq0 one_ne_zero one_ne_zero
    (by simp) (by simp)
  simp only [one_zpow, one_mul] at hgen
  have hbilat_eq :
      (∑' p : ℤ × ℤ,
          q ^ ((a : ℤ) * (p.1 * (p.1 - 1) / 2) + (a : ℤ) * ((p.2 + 1) * p.2 / 2) +
            (p.2 - p.1) * ((p.2 - p.1) - 1) / 2) *
          (invQPochhammerZ (q ^ a) (q ^ a) p.1 * invQPochhammerZ (q ^ a) (q ^ a) p.2)) =
      (∑' p : ℕ × ℕ,
          q ^ ((a : ℤ) * ((p.1 : ℤ) * ((p.1 : ℤ) - 1) / 2) +
              (a : ℤ) * (((p.2 : ℤ) + 1) * (p.2 : ℤ) / 2) +
              ((p.2 : ℤ) - (p.1 : ℤ)) * (((p.2 : ℤ) - (p.1 : ℤ)) - 1) / 2) /
            (qPochhammer (q ^ a) (q ^ a) p.1 * qPochhammer (q ^ a) (q ^ a) p.2)) := by
    let emb : ℕ × ℕ → ℤ × ℤ := fun p ↦ ((p.1 : ℤ), (p.2 : ℤ))
    have hemb : Function.Injective emb := fun p₁ p₂ h ↦ by
      simp only [emb, Prod.mk.injEq, Nat.cast_inj] at h
      exact Prod.ext h.1 h.2
    have hsupp : Function.support (fun p : ℤ × ℤ ↦
        q ^ ((a : ℤ) * (p.1 * (p.1 - 1) / 2) + (a : ℤ) * ((p.2 + 1) * p.2 / 2) +
          (p.2 - p.1) * ((p.2 - p.1) - 1) / 2) *
        (invQPochhammerZ (q ^ a) (q ^ a) p.1 * invQPochhammerZ (q ^ a) (q ^ a) p.2)) ⊆
        Set.range emb := by
      rw [Function.support_subset_iff']
      intro p hp
      simp only [Set.mem_range, emb, not_exists] at hp
      by_cases hp1 : 0 ≤ p.1
      · have hp2 : p.2 < 0 := by
          by_contra h2
          exact hp (p.1.toNat, p.2.toNat) (Prod.ext (by omega) (by omega))
        rw [invQPochhammerZ_self_of_neg hqa0 hp2]
        ring
      · have hp1' : p.1 < 0 := by omega
        rw [invQPochhammerZ_self_of_neg hqa0 hp1']
        ring
    rw [← hemb.tsum_eq hsupp]
    refine tsum_congr fun p ↦ ?_
    simp only [emb, invQPochhammerZ_natCast]
    ring
  rw [hbilat_eq, wang_double_sum_specialization ha hq] at hgen
  have hden : qPochhammerInf (q ^ a) (q ^ a) * qPochhammerInf (q ^ a) (q ^ a) *
      qPochhammerInf (q ^ a) (q ^ a) ^ (a - 1) =
      qPochhammerInf (q ^ a) (q ^ a) ^ (a + 1) := by
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    ring
  rw [hden] at hgen
  calc thetaA a (thetaAArgs a 1 1 q) (q ^ a)
      = (qPochhammerInf (q ^ a) (q ^ a) ^ (a + 1) / qPochhammerInf q q) *
          ((qPochhammerInf q q / qPochhammerInf (q ^ a) (q ^ a) ^ (a + 1)) *
            thetaA a (thetaAArgs a 1 1 q) (q ^ a)) := by
          field_simp [hq_ne, hqa_ne]
    _ = (qPochhammerInf (q ^ a) (q ^ a) ^ (a + 1) / qPochhammerInf q q) *
          ((qPochhammerInf (-q) (q ^ (a + 1)) * qPochhammerInf (-q ^ a) (q ^ (a + 1)) *
              qPochhammerInf (q ^ (a + 1)) (q ^ (a + 1))) /
            qPochhammerInf (q ^ a) (q ^ a)) := by rw [← hgen]
    _ = _ := by
          rw [pow_succ]
          field_simp [hq_ne, hqa_ne]

end UnitSpecialization

end Papers.arxiv_2510_17209

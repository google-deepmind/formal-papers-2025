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

public import Papers.arxiv_2510_17209.ThetaSpecializations
public import Papers.arxiv_2510_17209.ModularEtaProducts

import PaperLib.Analysis.QCalculus.AnalyticBailey
import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.NumberTheory.QSeries.A2Bailey

/-!
# Multi-Sum Rogers--Ramanujan Type Identities (Corollary 1.2) and Non-Vacuity Witnesses

This module formalizes all six multi-sum Rogers--Ramanujan type identities of Corollary 1.2
(`\label{cor}`, equations (1.11)–(1.16)) together with equation (3.6) from
Sections 1 and 3 of Chen and Xu (*On Bilateral Multiple Sums and Rogers--Ramanujan Type
Identities*, `arXiv:2510.17209v5`, SIGMA 22 (2026), 038), plus concrete non-vacuity witnesses:

1. **Double sum of index $(1, 1)$ (`cor_double_sum_one_one`, equation (1.11))**:
   $\sum_{i, j \ge 0} \frac{q^{i^2 - i j + j^2}}{(q; q)_i (q; q)_j} =
   \frac{(-q, -q, q^2; q^2)_\infty}{(q; q)_\infty}$.
2. **Andrews's reciprocal product expansion (`andrews_inv_qPochhammer_mul`, Andrews 1981, p. 20)
   and triple sum (`cor_triple_sum_one_one_one`, equation (1.12))**:
   $\sum_{i, j, k \ge 0} \frac{q^{i^2 + j^2 + k^2 + i k + j k}}{(q; q)_i (q; q)_j (q; q)_k} =
   \frac{(-q, -q, q^2; q^2)_\infty}{(q; q)_\infty}$.
3. **General $\ell$-fold multi-sum (`multiSumQuadForm` and `cor_multi_sum_general`, equation
   (1.13))**:
   for every $\ell \ge 4$,
   $\sum_{n_1, \dots, n_\ell \ge 0} \frac{q^{Q(n_1, \dots, n_\ell)}}
   {(q; q)_{n_1} \cdots (q; q)_{n_\ell}} = \frac{(-q, -q, q^2; q^2)_\infty}{(q; q)_\infty}$.
4. **Double sum of index $(2, 2)$ (`cor_double_sum_two_two`, equation (1.14))**:
   combining Theorem 1.1 (1.9) at $x = y = 1$ with equation (3.4) (`qpochhammer_dissection_level12`)
   to obtain
   $\sum_{i, j \ge 0}
   \frac{q^{\frac{3}{2} i^2 + \frac{3}{2} j^2 - i j - \frac{1}{2} i + \frac{1}{2} j}}
   {(q^2; q^2)_i (q^2; q^2)_j} = \frac{(q^3, q^3, q^6; q^6)_\infty}{(q; q)_\infty}$.
5. **Double sum of index $(3, 3)$ and triple theta identity (`cor_double_sum_three_three`,
   equation (1.15), and `thetaA_three_unit_eq`, equation (3.6))**:
   $\sum_{i, j \ge 0} \frac{q^{2 i^2 + 2 j^2 - i j - i + j}}{(q^3; q^3)_i (q^3; q^3)_j} =
   \frac{(q^2; q^2)_\infty^2}{(q; q)_\infty (q^3; q^3)_\infty}$.
6. **Double sum of index $(5, 5)$ (`cor_double_sum_five_five`, equation (1.16))**:
   $\sum_{i, j \ge 0} \frac{q^{3 i^2 + 3 j^2 - i j - 2 i + 2 j}}{(q^5; q^5)_i (q^5; q^5)_j} =
   \frac{(q^2; q^2)_\infty^2 (q^3; q^3)_\infty (q^{12}; q^{12})_\infty}
   {(q; q)_\infty (q^4; q^4)_\infty (q^5; q^5)_\infty (q^6; q^6)_\infty}$.

## Main declarations

* `Papers.arxiv_2510_17209.cor_double_sum_one_one`,
  `Papers.arxiv_2510_17209.andrews_inv_qPochhammer_mul`,
  `Papers.arxiv_2510_17209.cor_triple_sum_one_one_one`.
* `Papers.arxiv_2510_17209.multiSumQuadForm`,
  `Papers.arxiv_2510_17209.cor_multi_sum_general`.
* `Papers.arxiv_2510_17209.cor_double_sum_two_two`,
  `Papers.arxiv_2510_17209.cor_double_sum_three_three`,
  `Papers.arxiv_2510_17209.thetaA_three_unit_eq`,
  `Papers.arxiv_2510_17209.cor_double_sum_five_five`.

## Source correspondence

Corresponds to `sigma26-038.tex` (`arXiv:2510.17209v5`, SIGMA 22
(2026), 038):

* Corollary 1.2:
  - Equation (1.11): `cor_double_sum_one_one`.
  - Equation (1.12): `andrews_inv_qPochhammer_mul`, `cor_triple_sum_one_one_one`.
  - Equation (1.13): `tailNatSum`, `multiSumQuadForm`, `cor_multi_sum_general`.
  - Equation (1.14): `cor_double_sum_two_two`.
  - Equation (1.15): `cor_double_sum_three_three`.
  - Equation (1.16): `cor_double_sum_five_five`.
* Section 3 (`\section{The proof of Theorem \ref{main-theorem} and Corollary \ref{cor}}`):
  - Equation (3.6): `thetaA_three_unit_eq`.
-/

public section

namespace Papers.arxiv_2510_17209

open scoped BigOperators
open Complex TauCeti QCalculus

/-! ### 1. Double Sum of Index $(1, 1)$ (Corollary 1.2, Equation (1.11)) -/

section IndexOneOne

private lemma exp_cor_eq (a : ℤ) (i j : ℕ) :
    2 * (a * ((i : ℤ) * ((i : ℤ) - 1) / 2) +
        a * (((j : ℤ) + 1) * (j : ℤ) / 2) +
        ((j : ℤ) - (i : ℤ)) * (((j : ℤ) - (i : ℤ)) - 1) / 2) =
      (a + 1) * (i : ℤ) ^ 2 + (a + 1) * (j : ℤ) ^ 2 - 2 * (i : ℤ) * (j : ℤ) -
        (a - 1) * (i : ℤ) + (a - 1) * (j : ℤ) := by
  have h1 : 2 * ((i : ℤ) * ((i : ℤ) - 1) / 2) = (i : ℤ) * ((i : ℤ) - 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_pred_self _).two_dvd
  have h2 : 2 * (((j : ℤ) + 1) * (j : ℤ) / 2) = ((j : ℤ) + 1) * (j : ℤ) := by
    have hev : Even (((j : ℤ) + 1) * (j : ℤ)) := by
      simpa [add_sub_cancel_right] using Int.even_mul_pred_self ((j : ℤ) + 1)
    exact Int.mul_ediv_cancel' hev.two_dvd
  have h3 : 2 * (((j : ℤ) - (i : ℤ)) * (((j : ℤ) - (i : ℤ)) - 1) / 2) =
      ((j : ℤ) - (i : ℤ)) * (((j : ℤ) - (i : ℤ)) - 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_pred_self _).two_dvd
  linear_combination a * h1 + a * h2 + h3

private lemma exp_cor11_eq (i j : ℕ) :
    (1 : ℤ) * ((i : ℤ) * ((i : ℤ) - 1) / 2) +
        (1 : ℤ) * (((j : ℤ) + 1) * (j : ℤ) / 2) +
        ((j : ℤ) - (i : ℤ)) * (((j : ℤ) - (i : ℤ)) - 1) / 2 =
      ((i ^ 2 + j ^ 2 : ℕ) : ℤ) - (i : ℤ) * (j : ℤ) := by
  have h := exp_cor_eq 1 i j
  push_cast
  linarith

/-- Rogers--Ramanujan type double-sum identity of index $(1, 1)$: for $\lVert q \rVert < 1$,
$\sum_{i, j \ge 0} \frac{q^{i^2 - i j + j^2}}{(q; q)_i (q; q)_j} =
\frac{(-q, -q, q^2; q^2)_\infty}{(q; q)_\infty}$. -/
theorem cor_double_sum_one_one {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ,
        q ^ (((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℤ) - (p.1 : ℤ) * (p.2 : ℤ)) /
          (qPochhammer q q p.1 * qPochhammer q q p.2)) =
      (qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-q) (q ^ 2) *
          qPochhammerInf (q ^ 2) (q ^ 2)) /
        qPochhammerInf q q := by
  have hw := wang_double_sum_specialization (a := 1) Nat.one_pos hq
  simp only [Nat.cast_one, pow_one] at hw
  simp_rw [exp_cor11_eq] at hw
  exact hw

end IndexOneOne

/-! ### 2. Andrews's Identity, Triple Sum (1.12), and General $\ell$-Sum (1.13) -/

section MultiSumOne

private lemma andrews_inv_qPochhammer_mul_of_le {q : ℂ} (hq0 : q ≠ 0)
    (hq_sub : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) {i j : ℕ} (hij : i ≤ j) :
    (qPochhammer q q i * qPochhammer q q j)⁻¹ =
      ∑ k ∈ Finset.range (i + 1),
        q ^ ((i - k) * (j - k)) *
          (qPochhammer q q k * qPochhammer q q (i - k) * qPochhammer q q (j - k))⁻¹ := by
  have hsum := QSeries.A2Bailey.sum_invQPoch_three hq0 hq_sub i ((j : ℤ) - (i : ℤ))
  have hrhs : QSeries.A2Bailey.invQPoch q i *
      QSeries.A2Bailey.invQPoch q ((i : ℤ) + ((j : ℤ) - (i : ℤ))) =
      (qPochhammer q q i * qPochhammer q q j)⁻¹ := by
    have hji : (i : ℤ) + ((j : ℤ) - (i : ℤ)) = (j : ℤ) := by ring
    rw [hji, QSeries.A2Bailey.invQPoch_natCast, QSeries.A2Bailey.invQPoch_natCast, mul_inv]
  rw [hrhs, ← Finset.sum_range_reflect] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  rw [Nat.add_sub_cancel]
  have hsub1 : (i : ℤ) - ((i - k : ℕ) : ℤ) = (k : ℤ) := by omega
  have hsub2 : ((i - k : ℕ) : ℤ) + ((j : ℤ) - (i : ℤ)) = ((j - k : ℕ) : ℤ) := by omega
  have hexp : ((i - k : ℕ) : ℤ) * (((i - k : ℕ) : ℤ) + ((j : ℤ) - (i : ℤ))) =
      (((i - k) * (j - k) : ℕ) : ℤ) := by
    rw [hsub2]; push_cast; ring
  rw [hexp, zpow_natCast, hsub1, hsub2, QSeries.A2Bailey.invQPoch_natCast,
    QSeries.A2Bailey.invQPoch_natCast, QSeries.A2Bailey.invQPoch_natCast, mul_inv, mul_inv]
  ring

/-- Andrews's reciprocal $q$-shifted factorial product identity: for $q \ne 0$ with
$1 - q^{n+1} \ne 0$ for all $n \in \mathbb{N}$ and all $i, j \in \mathbb{N}$,
$\frac{1}{(q; q)_i (q; q)_j} = \sum_{k = 0}^{\min(i, j)}
\frac{q^{(i - k)(j - k)}}{(q; q)_k (q; q)_{i - k} (q; q)_{j - k}}$. -/
theorem andrews_inv_qPochhammer_mul {q : ℂ} (hq0 : q ≠ 0)
    (hq_sub : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0) (i j : ℕ) :
    (qPochhammer q q i * qPochhammer q q j)⁻¹ =
      ∑ k ∈ Finset.range (min i j + 1),
        q ^ ((i - k) * (j - k)) *
          (qPochhammer q q k * qPochhammer q q (i - k) * qPochhammer q q (j - k))⁻¹ := by
  rcases le_or_gt i j with hij | hji
  · rw [min_eq_left hij]
    exact andrews_inv_qPochhammer_mul_of_le hq0 hq_sub hij
  · rw [min_eq_right hji.le, mul_comm (qPochhammer q q i)]
    rw [andrews_inv_qPochhammer_mul_of_le hq0 hq_sub hji.le]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.mul_comm (j - k) (i - k)]
    ring

/-- Rogers--Ramanujan type triple-sum identity of index $(1, 1, 1)$: for $\lVert q \rVert < 1$,
$\sum_{i, j, k \ge 0} \frac{q^{i^2 + j^2 + k^2 + i k + j k}}{(q; q)_i (q; q)_j (q; q)_k} =
\frac{(-q, -q, q^2; q^2)_\infty}{(q; q)_\infty}$. -/
theorem cor_triple_sum_one_one_one {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' t : ℕ × ℕ × ℕ,
        q ^ (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 + t.1 * t.2.2 + t.2.1 * t.2.2) /
          (qPochhammer q q t.1 * qPochhammer q q t.2.1 * qPochhammer q q t.2.2)) =
      (qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-q) (q ^ 2) *
          qPochhammerInf (q ^ 2) (q ^ 2)) /
        qPochhammerInf q q := by
  by_cases hq0 : q = 0
  · subst hq0
    have hprod1 : qPochhammerInf (0 : ℂ) ((0 : ℂ) ^ 2) = 1 := qPochhammerInf_zero_left _
    have hprod2 : qPochhammerInf ((0 : ℂ) ^ 2) ((0 : ℂ) ^ 2) = 1 := by
      rw [zero_pow two_ne_zero]; exact qPochhammerInf_zero_left _
    rw [neg_zero, hprod1, hprod2, qPochhammerInf_zero_left, mul_one, mul_one, div_one,
      tsum_eq_single (0, 0, 0)]
    · simp
    · intro t ht
      have hexp : t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 + t.1 * t.2.2 + t.2.1 * t.2.2 ≠ 0 := by
        rcases t with ⟨i, j, k⟩
        have hne : i ≠ 0 ∨ j ≠ 0 ∨ k ≠ 0 := by
          by_contra h; push Not at h; exact ht (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))
        rcases hne with hi | hj | hk <;> positivity
      rw [zero_pow hexp, zero_div]
  have hq_sub : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0 := fun n h ↦ by
    have hlt : ‖q ^ (n + 1)‖ < 1 := by
      rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero n)
    have heq : q ^ (n + 1) = 1 := (sub_eq_zero.mp h).symm
    rw [heq, norm_one] at hlt
    exact lt_irrefl 1 hlt
  have hq_ne : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  let B : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖
  have hB_nonneg : 0 ≤ B := by dsimp only [B]; positivity
  have htriple_sum : Summable fun t : ℕ × ℕ × ℕ ↦
      q ^ (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 + t.1 * t.2.2 + t.2.1 * t.2.2) /
        (qPochhammer q q t.1 * qPochhammer q q t.2.1 * qPochhammer q q t.2.2) := by
    have hgeom : Summable fun t : ℕ × ℕ × ℕ ↦
        (B * ‖q‖ ^ t.1) * ((B * ‖q‖ ^ t.2.1) * (B * ‖q‖ ^ t.2.2)) :=
      ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left B).mul_of_nonneg
        (((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left B).mul_of_nonneg
          ((summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left B)
          (fun _ ↦ mul_nonneg hB_nonneg (pow_nonneg (norm_nonneg _) _))
          (fun _ ↦ mul_nonneg hB_nonneg (pow_nonneg (norm_nonneg _) _)))
        (fun _ ↦ mul_nonneg hB_nonneg (pow_nonneg (norm_nonneg _) _))
        (fun _ ↦ mul_nonneg (mul_nonneg hB_nonneg (pow_nonneg (norm_nonneg _) _))
          (mul_nonneg hB_nonneg (pow_nonneg (norm_nonneg _) _)))
    refine hgeom.of_norm_bounded fun t ↦ ?_
    rw [norm_div, norm_mul, norm_mul, norm_pow, div_eq_mul_inv, mul_inv, mul_inv]
    have h1 : ‖qPochhammer q q t.1‖⁻¹ ≤ B := by
      simpa [B, norm_inv] using QCalculus.norm_inv_qPochhammer_le hq hq_ne t.1
    have h2 : ‖qPochhammer q q t.2.1‖⁻¹ ≤ B := by
      simpa [B, norm_inv] using QCalculus.norm_inv_qPochhammer_le hq hq_ne t.2.1
    have h3 : ‖qPochhammer q q t.2.2‖⁻¹ ≤ B := by
      simpa [B, norm_inv] using QCalculus.norm_inv_qPochhammer_le hq hq_ne t.2.2
    have hpow : ‖q‖ ^ (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 + t.1 * t.2.2 + t.2.1 * t.2.2) ≤
        ‖q‖ ^ (t.1 + t.2.1 + t.2.2) := by
      refine pow_le_pow_of_le_one (norm_nonneg _) hq.le ?_
      have hi : t.1 ≤ t.1 ^ 2 := Nat.le_self_pow two_ne_zero t.1
      have hj : t.2.1 ≤ t.2.1 ^ 2 := Nat.le_self_pow two_ne_zero t.2.1
      have hk : t.2.2 ≤ t.2.2 ^ 2 := Nat.le_self_pow two_ne_zero t.2.2
      omega
    calc ‖q‖ ^ (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 + t.1 * t.2.2 + t.2.1 * t.2.2) *
          (‖qPochhammer q q t.1‖⁻¹ * ‖qPochhammer q q t.2.1‖⁻¹ * ‖qPochhammer q q t.2.2‖⁻¹)
        ≤ ‖q‖ ^ (t.1 + t.2.1 + t.2.2) * (B * B * B) := by gcongr
      _ = (B * ‖q‖ ^ t.1) * ((B * ‖q‖ ^ t.2.1) * (B * ‖q‖ ^ t.2.2)) := by
          rw [pow_add, pow_add]; ring
  rw [← cor_double_sum_one_one hq]
  have h11_expand : (∑' p : ℕ × ℕ,
        q ^ (((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℤ) - (p.1 : ℤ) * (p.2 : ℤ)) /
          (qPochhammer q q p.1 * qPochhammer q q p.2)) =
      ∑' p : ℕ × ℕ, ∑' k : ℕ,
        if k ≤ min p.1 p.2 then
          q ^ (((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℤ) - (p.1 : ℤ) * (p.2 : ℤ)) *
            q ^ ((p.1 - k) * (p.2 - k)) /
            (qPochhammer q q (p.1 - k) * qPochhammer q q (p.2 - k) * qPochhammer q q k)
        else 0 := by
    refine tsum_congr fun p ↦ ?_
    rw [div_eq_mul_inv, andrews_inv_qPochhammer_mul hq0 hq_sub p.1 p.2, Finset.mul_sum,
      tsum_eq_sum (s := Finset.range (min p.1 p.2 + 1)) (fun k hk ↦ by
        simp only [Finset.mem_range, Nat.lt_succ_iff] at hk
        simp only [hk, ↓reduceIte])]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_range, Nat.lt_succ_iff] at hk
    simp only [hk, ↓reduceIte, div_eq_mul_inv]
    ring
  rw [h11_expand]
  let shift : ℕ × ℕ × ℕ → (ℕ × ℕ) × ℕ := fun t ↦ ((t.1 + t.2.2, t.2.1 + t.2.2), t.2.2)
  have hshift_inj : Function.Injective shift := fun t₁ t₂ h ↦ by
    simp only [shift, Prod.mk.injEq] at h
    exact Prod.ext (by omega) (Prod.ext (by omega) h.2)
  let G : (ℕ × ℕ) × ℕ → ℂ := fun z ↦
    if z.2 ≤ min z.1.1 z.1.2 then
      q ^ (((z.1.1 ^ 2 + z.1.2 ^ 2 : ℕ) : ℤ) - (z.1.1 : ℤ) * (z.1.2 : ℤ)) *
        q ^ ((z.1.1 - z.2) * (z.1.2 - z.2)) /
        (qPochhammer q q (z.1.1 - z.2) * qPochhammer q q (z.1.2 - z.2) * qPochhammer q q z.2)
    else 0
  have hG_zero : ∀ z : (ℕ × ℕ) × ℕ, z ∉ Set.range shift → G z = 0 := by
    intro z hz
    simp only [Set.mem_range, shift, not_exists] at hz
    have hnot : ¬ (z.2 ≤ min z.1.1 z.1.2) := by
      intro hle
      exact hz (z.1.1 - z.2, z.1.2 - z.2, z.2)
        (Prod.ext (Prod.ext (Nat.sub_add_cancel (le_trans hle (min_le_left _ _)))
          (Nat.sub_add_cancel (le_trans hle (min_le_right _ _)))) rfl)
    dsimp only [G]
    simp only [hnot, ↓reduceIte]
  have hG_supp : Function.support G ⊆ Set.range shift :=
    Function.support_subset_iff'.mpr hG_zero
  have hG_comp : ∀ t : ℕ × ℕ × ℕ,
      G (shift t) =
        q ^ (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 + t.1 * t.2.2 + t.2.1 * t.2.2) /
          (qPochhammer q q t.1 * qPochhammer q q t.2.1 * qPochhammer q q t.2.2) := by
    intro t
    dsimp only [G, shift]
    have hle : t.2.2 ≤ min (t.1 + t.2.2) (t.2.1 + t.2.2) :=
      le_min (Nat.le_add_left _ _) (Nat.le_add_left _ _)
    simp only [hle, ↓reduceIte, Nat.add_sub_cancel]
    congr 1
    rw [← zpow_natCast q (t.1 * t.2.1), ← zpow_add₀ hq0,
      ← zpow_natCast q (t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 + t.1 * t.2.2 + t.2.1 * t.2.2)]
    congr 1
    push_cast
    ring
  have hsum_pair : Summable G :=
    (hshift_inj.summable_iff hG_zero).mp (htriple_sum.congr fun t ↦ (hG_comp t).symm)
  change _ = ∑' p : ℕ × ℕ, ∑' k : ℕ, G (p, k)
  rw [← hsum_pair.tsum_prod, ← hshift_inj.tsum_eq hG_supp]
  exact (tsum_congr hG_comp).symm

/-- Tail sum $S_m(n) = \sum_{r \ge m} n_r$ used in the $\ell$-variable multi-sum quadratic form
$Q(n_1, \dots, n_\ell)$. -/
@[expose] def tailNatSum {l : ℕ} (n : Fin l → ℕ) (m : ℕ) : ℕ :=
  ∑ r : Fin l, if m ≤ r.val then n r else 0

/-- The $\ell$-variable quadratic form $Q(n_1, \dots, n_\ell)$ for $\ell \ge 3$:
$Q(n_1, \dots, n_\ell) = (n_1 + n_3 + \cdots + n_\ell)^2 -
(n_1 + n_3 + \cdots + n_\ell)(n_2 + n_3 + \cdots + n_\ell) +
(n_2 + n_3 + \cdots + n_\ell)^2 +
\sum_{i = 4}^\ell (n_1 + n_i + \cdots + n_\ell)(n_2 + n_i + \cdots + n_\ell) + n_1 n_2$. -/
@[expose] def multiSumQuadForm (l : ℕ) (n : Fin l → ℕ) : ℤ :=
  if h : 3 ≤ l then
    let a : ℤ := (n ⟨0, by omega⟩ : ℤ) + (tailNatSum n 2 : ℤ)
    let b : ℤ := (n ⟨1, by omega⟩ : ℤ) + (tailNatSum n 2 : ℤ)
    a ^ 2 - a * b + b ^ 2 +
      (∑ i ∈ Finset.Ico 3 l,
        ((n ⟨0, by omega⟩ : ℤ) + (tailNatSum n i : ℤ)) *
          ((n ⟨1, by omega⟩ : ℤ) + (tailNatSum n i : ℤ))) +
      (n ⟨0, by omega⟩ : ℤ) * (n ⟨1, by omega⟩ : ℤ)
  else 0

private lemma tailNatSum_snoc_of_ge_two {l : ℕ} (hl : 2 ≤ l) (m : Fin (l + 1) → ℕ) (k : ℕ)
    (hk : 2 ≤ k) (hkl : k ≤ l) :
    let n : Fin l → ℕ := fun r ↦
      if r.val = 0 then m ⟨0, Nat.succ_pos l⟩ + m (Fin.last l)
      else if r.val = 1 then m ⟨1, by omega⟩ + m (Fin.last l)
      else m r.castSucc
    tailNatSum n k + m (Fin.last l) = tailNatSum m k := by
  intro n
  dsimp only [tailNatSum]
  rw [Fin.sum_univ_castSucc]
  have hlast : k ≤ (Fin.last l).val := by simpa using hkl
  simp only [hlast, ↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hr : k ≤ r.val
  · have hr0 : r.val ≠ 0 := by omega
    have hr1 : r.val ≠ 1 := by omega
    simp [n, hr, hr0, hr1]
  · simp [hr]

private lemma multiSumQuadForm_three (n : Fin 3 → ℕ) :
    multiSumQuadForm 3 n =
      ((n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 + n 0 * n 2 + n 1 * n 2 : ℕ) : ℤ) := by
  dsimp only [multiSumQuadForm, tailNatSum]
  simp only [le_refl, ↓reduceDIte, Finset.Ico_self, Finset.sum_empty, add_zero, Fin.sum_univ_three]
  simp only [Fin.val_zero, Nat.not_ofNat_le_one, ↓reduceIte, Fin.val_one, Fin.val_two]
  push_cast
  ring

private lemma multiSumQuadForm_succ {l : ℕ} (hl : 3 ≤ l) (m : Fin (l + 1) → ℕ) :
    let n : Fin l → ℕ := fun r ↦
      if r.val = 0 then m ⟨0, Nat.succ_pos l⟩ + m (Fin.last l)
      else if r.val = 1 then m ⟨1, by omega⟩ + m (Fin.last l)
      else m r.castSucc
    multiSumQuadForm (l + 1) m =
      multiSumQuadForm l n + (m ⟨0, Nat.succ_pos l⟩ : ℤ) * (m ⟨1, by omega⟩ : ℤ) := by
  intro n
  have hn0 : (n ⟨0, by omega⟩ : ℤ) = (m ⟨0, Nat.succ_pos l⟩ : ℤ) + (m (Fin.last l) : ℤ) := by
    simp [n]
  have hn1 : (n ⟨1, by omega⟩ : ℤ) = (m ⟨1, by omega⟩ : ℤ) + (m (Fin.last l) : ℤ) := by
    simp [n]
  have htail2 : (tailNatSum m 2 : ℤ) = (tailNatSum n 2 : ℤ) + (m (Fin.last l) : ℤ) := by
    exact_mod_cast (tailNatSum_snoc_of_ge_two (by omega) m 2 (le_refl 2) (by omega)).symm
  have htail_ge3 : ∀ i : ℕ, 3 ≤ i → i ≤ l →
      (tailNatSum m i : ℤ) = (tailNatSum n i : ℤ) + (m (Fin.last l) : ℤ) := fun i hi hil ↦ by
    exact_mod_cast (tailNatSum_snoc_of_ge_two (by omega) m i (by omega) hil).symm
  have htail_l : tailNatSum m l = m (Fin.last l) := by
    dsimp only [tailNatSum]
    rw [Fin.sum_univ_castSucc]
    have h0 : ∀ r : Fin l, ¬ (l ≤ r.val) := fun r ↦ Nat.not_le.mpr r.isLt
    simp [h0]
  dsimp only [multiSumQuadForm]
  have hl1 : 3 ≤ l + 1 := by omega
  simp only [hl, hl1, ↓reduceDIte]
  rw [Finset.sum_Ico_succ_top hl, htail_l, hn0, hn1, htail2]
  have hsum_ico : (∑ i ∈ Finset.Ico 3 l,
        ((m ⟨0, Nat.succ_pos l⟩ : ℤ) + (tailNatSum m i : ℤ)) *
          ((m ⟨1, by omega⟩ : ℤ) + (tailNatSum m i : ℤ))) =
      ∑ i ∈ Finset.Ico 3 l,
        ((m ⟨0, Nat.succ_pos l⟩ : ℤ) + (m (Fin.last l) : ℤ) + (tailNatSum n i : ℤ)) *
          ((m ⟨1, by omega⟩ : ℤ) + (m (Fin.last l) : ℤ) + (tailNatSum n i : ℤ)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Ico] at hi
    rw [htail_ge3 i hi.1 hi.2.le]
    ring
  rw [hsum_ico]
  ring

private theorem cor_multi_sum_of_ge_three :
    ∀ {l : ℕ} (_hl : 3 ≤ l) {q : ℂ} (_hq : ‖q‖ < 1),
      (∑' n : Fin l → ℕ,
          q ^ multiSumQuadForm l n / ∏ r : Fin l, qPochhammer q q (n r)) =
        (qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-q) (q ^ 2) *
            qPochhammerInf (q ^ 2) (q ^ 2)) /
          qPochhammerInf q q
  | 0, hl, _, _ => by omega
  | 1, hl, _, _ => by omega
  | 2, hl, _, _ => by omega
  | 3, _, q, hq => by
    let e3 : ℕ × ℕ × ℕ ≃ (Fin 3 → ℕ) :=
      { toFun := fun t ↦ ![t.1, t.2.1, t.2.2]
        invFun := fun n ↦ (n 0, n 1, n 2)
        left_inv := fun ⟨_, _, _⟩ ↦ rfl
        right_inv := fun n ↦ by ext i; fin_cases i <;> rfl }
    rw [← cor_triple_sum_one_one_one hq, ← e3.tsum_eq]
    refine tsum_congr fun t ↦ ?_
    have hq3 : multiSumQuadForm 3 (e3 t) =
        ((t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 + t.1 * t.2.2 + t.2.1 * t.2.2 : ℕ) : ℤ) := by
      simpa [e3] using multiSumQuadForm_three (e3 t)
    have hp3 : (∏ r : Fin 3, qPochhammer q q (e3 t r)) =
        qPochhammer q q t.1 * qPochhammer q q t.2.1 * qPochhammer q q t.2.2 := by
      simp [e3, Fin.prod_univ_three, mul_assoc]
    rw [hq3, hp3, zpow_natCast]
  | k + 4, hl, q, hq => by
    set l : ℕ := k + 3
    have hl_ge3 : 3 ≤ l := Nat.le_add_left 3 k
    have hl1 : 3 ≤ l + 1 := hl
    by_cases hq0 : q = 0
    · subst hq0
      have hprod1 : qPochhammerInf (0 : ℂ) ((0 : ℂ) ^ 2) = 1 := qPochhammerInf_zero_left _
      have hprod02 : qPochhammerInf ((0 : ℂ) ^ 2) ((0 : ℂ) ^ 2) = 1 := by
        rw [zero_pow two_ne_zero]; exact qPochhammerInf_zero_left _
      rw [neg_zero, hprod1, hprod02, qPochhammerInf_zero_left, mul_one, mul_one, div_one,
        tsum_eq_single (fun _ ↦ 0)]
      · simp [multiSumQuadForm, tailNatSum]
      · intro n hn
        have hexp : multiSumQuadForm (l + 1) n ≠ 0 := by
          dsimp only [multiSumQuadForm]
          simp only [hl1, ↓reduceDIte]
          have hne : ∃ r : Fin (l + 1), n r ≠ 0 := by
            by_contra h; push Not at h; exact hn (funext h)
          have hnonneg_sum : 0 ≤ ∑ i ∈ Finset.Ico 3 (l + 1),
              ((n ⟨0, Nat.succ_pos l⟩ : ℤ) + (tailNatSum n i : ℤ)) *
                ((n ⟨1, by omega⟩ : ℤ) + (tailNatSum n i : ℤ)) :=
            Finset.sum_nonneg fun _ _ ↦ by positivity
          have hsq0 : (n ⟨0, Nat.succ_pos l⟩ : ℤ) ≤ (n ⟨0, Nat.succ_pos l⟩ : ℤ) ^ 2 := by
            exact_mod_cast Nat.le_self_pow two_ne_zero (n ⟨0, Nat.succ_pos l⟩)
          have hsq1 : (n ⟨1, by omega⟩ : ℤ) ≤ (n ⟨1, by omega⟩ : ℤ) ^ 2 := by
            exact_mod_cast Nat.le_self_pow two_ne_zero (n ⟨1, by omega⟩)
          have hsqt : (tailNatSum n 2 : ℤ) ≤ (tailNatSum n 2 : ℤ) ^ 2 := by
            exact_mod_cast Nat.le_self_pow two_ne_zero (tailNatSum n 2)
          have hquad_ge : (n ⟨0, Nat.succ_pos l⟩ : ℤ) + (n ⟨1, by omega⟩ : ℤ) +
              (tailNatSum n 2 : ℤ) ≤
              ((n ⟨0, Nat.succ_pos l⟩ : ℤ) + (tailNatSum n 2 : ℤ)) ^ 2 -
              ((n ⟨0, Nat.succ_pos l⟩ : ℤ) + (tailNatSum n 2 : ℤ)) *
                ((n ⟨1, by omega⟩ : ℤ) + (tailNatSum n 2 : ℤ)) +
              ((n ⟨1, by omega⟩ : ℤ) + (tailNatSum n 2 : ℤ)) ^ 2 +
              (n ⟨0, Nat.succ_pos l⟩ : ℤ) * (n ⟨1, by omega⟩ : ℤ) := by
            nlinarith [mul_nonneg (Int.natCast_nonneg (n ⟨0, Nat.succ_pos l⟩))
                (Int.natCast_nonneg (tailNatSum n 2)),
              mul_nonneg (Int.natCast_nonneg (n ⟨1, by omega⟩))
                (Int.natCast_nonneg (tailNatSum n 2))]
          obtain ⟨r, hr⟩ := hne
          have hpos_sum : 0 < (n ⟨0, Nat.succ_pos l⟩ : ℤ) + (n ⟨1, by omega⟩ : ℤ) +
              (tailNatSum n 2 : ℤ) := by
            by_cases hr2 : 2 ≤ r.val
            · have ht2 : 1 ≤ tailNatSum n 2 := by
                have hle := Finset.single_le_sum
                  (f := fun s : Fin (l + 1) ↦ if 2 ≤ s.val then n s else 0)
                  (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r)
                simp only [hr2, ↓reduceIte] at hle
                change n r ≤ tailNatSum n 2 at hle
                omega
              omega
            · have hr01 : r.val = 0 ∨ r.val = 1 := by omega
              rcases hr01 with hr0 | hr1
              · have hnr : n r = n ⟨0, Nat.succ_pos l⟩ := congrArg n (Fin.ext hr0)
                omega
              · have hnr : n r = n ⟨1, by omega⟩ := congrArg n (Fin.ext hr1)
                omega
          linarith
        rw [zero_zpow _ hexp, zero_div]
    have hq_sub : ∀ n : ℕ, 1 - q ^ (n + 1) ≠ 0 := fun n h ↦ by
      have hlt : ‖q ^ (n + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero n)
      have heq : q ^ (n + 1) = 1 := (sub_eq_zero.mp h).symm
      rw [heq, norm_one] at hlt
      exact lt_irrefl 1 hlt
    rw [← cor_multi_sum_of_ge_three hl_ge3 hq]
    let emb : (Fin (l + 1) → ℕ) → (Fin l → ℕ) × ℕ := fun m ↦
      (fun r ↦
        if r.val = 0 then m ⟨0, Nat.succ_pos l⟩ + m (Fin.last l)
        else if r.val = 1 then m ⟨1, by omega⟩ + m (Fin.last l)
        else m r.castSucc,
       m (Fin.last l))
    have hemb : Function.Injective emb := fun m₁ m₂ h ↦ by
      simp only [emb, Prod.mk.injEq] at h
      ext r
      refine Fin.lastCases ?_ (fun i ↦ ?_) r
      · exact h.2
      · have hi := congrFun h.1 i
        by_cases hi0 : i.val = 0
        · simp only [hi0, ↓reduceIte] at hi
          have hfin : i.castSucc = ⟨0, Nat.succ_pos l⟩ := Fin.ext hi0
          rw [hfin]; omega
        · by_cases hi1 : i.val = 1
          · simp only [hi1, Nat.one_ne_zero, ↓reduceIte] at hi
            have hfin : i.castSucc = ⟨1, by omega⟩ := Fin.ext hi1
            rw [hfin]; omega
          · simp only [hi0, hi1, ↓reduceIte] at hi
            exact hi
    have hmem0_l : (⟨0, by omega⟩ : Fin l) ∉
        insert (⟨1, by omega⟩ : Fin l)
          (Finset.univ.filter (fun r : Fin l ↦ 2 ≤ r.val)) := by
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      omega
    have hmem1_l : (⟨1, by omega⟩ : Fin l) ∉
        Finset.univ.filter (fun r : Fin l ↦ 2 ≤ r.val) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hexpand_l : (∑' n : Fin l → ℕ,
          q ^ multiSumQuadForm l n / ∏ r : Fin l, qPochhammer q q (n r)) =
        ∑' n : Fin l → ℕ, ∑' k : ℕ,
          if k ≤ min (n ⟨0, by omega⟩) (n ⟨1, by omega⟩) then
            q ^ (multiSumQuadForm l n +
                ((n ⟨0, by omega⟩ - k) * (n ⟨1, by omega⟩ - k) : ℕ)) /
              (qPochhammer q q (n ⟨0, by omega⟩ - k) * qPochhammer q q (n ⟨1, by omega⟩ - k) *
                qPochhammer q q k *
                ∏ r ∈ Finset.univ.filter (fun r : Fin l ↦ 2 ≤ r.val), qPochhammer q q (n r))
          else 0 := by
      refine tsum_congr fun n ↦ ?_
      have hprod_split : (∏ r : Fin l, qPochhammer q q (n r)) =
          (qPochhammer q q (n ⟨0, by omega⟩) * qPochhammer q q (n ⟨1, by omega⟩)) *
            ∏ r ∈ Finset.univ.filter (fun r : Fin l ↦ 2 ≤ r.val), qPochhammer q q (n r) := by
        have huniv : (Finset.univ : Finset (Fin l)) =
            insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩
              (Finset.univ.filter (fun r : Fin l ↦ 2 ≤ r.val))) := by
          ext r
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
            Fin.ext_iff, true_iff]
          omega
        conv_lhs => rw [huniv]
        rw [Finset.prod_insert hmem0_l, Finset.prod_insert hmem1_l, mul_assoc]
      rw [hprod_split, div_eq_mul_inv, mul_inv,
        andrews_inv_qPochhammer_mul hq0 hq_sub (n ⟨0, by omega⟩) (n ⟨1, by omega⟩),
        Finset.sum_mul, Finset.mul_sum,
        tsum_eq_sum (s := Finset.range (min (n ⟨0, by omega⟩) (n ⟨1, by omega⟩) + 1))
          (fun k hk ↦ by
            simp only [Finset.mem_range, Nat.lt_succ_iff] at hk
            simp only [hk, ↓reduceIte])]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_range, Nat.lt_succ_iff] at hk
      simp only [hk, ↓reduceIte, zpow_add₀ hq0, zpow_natCast, div_eq_mul_inv, mul_inv]
      ring
    have hq_ne : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
    let B : ℝ := (1 + ‖q‖) * Real.exp (‖q‖ / (1 - ‖q‖)) / ‖qPochhammerInf q q‖
    have hB_nonneg : 0 ≤ B := by dsimp only [B]; positivity
    have h1d_geom : Summable fun m : ℕ ↦ B * ‖q‖ ^ m :=
      (summable_geometric_of_lt_one (norm_nonneg _) hq).mul_left B
    have hfin_geom : Summable fun m : Fin (l + 1) → ℕ ↦ ∏ r : Fin (l + 1), B * ‖q‖ ^ (m r) := by
      have hrec : ∀ (d : ℕ), Summable fun u : Fin d → ℕ ↦ ∏ r : Fin d, B * ‖q‖ ^ (u r) := by
        intro d
        induction d with
        | zero => exact (hasSum_fintype _).summable
        | succ d ih =>
          have hprod := ih.mul_of_nonneg h1d_geom
            (fun _ ↦ Finset.prod_nonneg fun _ _ ↦
              mul_nonneg hB_nonneg (pow_nonneg (norm_nonneg _) _))
            (fun _ ↦ mul_nonneg hB_nonneg (pow_nonneg (norm_nonneg _) _))
          let es : (Fin d → ℕ) × ℕ ≃ (Fin (d + 1) → ℕ) :=
            (Equiv.prodComm (Fin d → ℕ) ℕ).trans (Fin.snocEquiv (fun _ : Fin (d + 1) ↦ ℕ))
          have hcomp : Summable ((fun u : Fin (d + 1) → ℕ ↦
              ∏ r : Fin (d + 1), B * ‖q‖ ^ (u r)) ∘ es) := by
            refine hprod.congr fun p ↦ ?_
            dsimp only [Function.comp_apply, es, Equiv.trans_apply, Equiv.prodComm_apply,
              Prod.swap_prod_mk]
            rw [Fin.prod_univ_castSucc]
            simp [Fin.snocEquiv, Fin.snoc_castSucc, Fin.snoc_last]
          exact es.summable_iff.mp hcomp
      exact hrec (l + 1)
    have hsum_m : Summable fun m : Fin (l + 1) → ℕ ↦
        q ^ multiSumQuadForm (l + 1) m / ∏ r : Fin (l + 1), qPochhammer q q (m r) := by
      refine hfin_geom.of_norm_bounded fun m ↦ ?_
      rw [norm_div, norm_zpow, norm_prod, div_eq_mul_inv, ← Finset.prod_inv_distrib,
        Finset.prod_mul_distrib]
      have hinv_le : (∏ r : Fin (l + 1), ‖qPochhammer q q (m r)‖⁻¹) ≤ ∏ _r : Fin (l + 1), B := by
        gcongr with r _
        simpa [B, norm_inv] using QCalculus.norm_inv_qPochhammer_le hq hq_ne (m r)
      have hpow_le : ‖q‖ ^ multiSumQuadForm (l + 1) m ≤ ∏ r : Fin (l + 1), ‖q‖ ^ (m r) := by
        have hprod_eq : (∏ r : Fin (l + 1), ‖q‖ ^ (m r)) = ‖q‖ ^ (∑ r : Fin (l + 1), m r) := by
          rw [Finset.prod_pow_eq_pow_sum]
        rw [hprod_eq, ← zpow_natCast ‖q‖]
        refine zpow_le_zpow_right_of_le_one₀ (norm_pos_iff.mpr hq0) hq.le ?_
        dsimp only [multiSumQuadForm]
        simp only [hl1, ↓reduceDIte]
        have hsum_cast : ((∑ r : Fin (l + 1), m r : ℕ) : ℤ) =
            (m ⟨0, Nat.succ_pos l⟩ : ℤ) + (m ⟨1, by omega⟩ : ℤ) + (tailNatSum m 2 : ℤ) := by
          dsimp only [tailNatSum]
          have huniv : (Finset.univ : Finset (Fin (l + 1))) =
              insert ⟨0, Nat.succ_pos l⟩ (insert ⟨1, by omega⟩
                (Finset.univ.filter (fun r : Fin (l + 1) ↦ 2 ≤ r.val))) := by
            ext r
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
              Fin.ext_iff, true_iff]
            omega
          have hmem0_s : (⟨0, Nat.succ_pos l⟩ : Fin (l + 1)) ∉
              insert (⟨1, by omega⟩ : Fin (l + 1))
                (Finset.univ.filter (fun r : Fin (l + 1) ↦ 2 ≤ r.val)) := by
            simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
            omega
          have hmem1_s : (⟨1, by omega⟩ : Fin (l + 1)) ∉
              Finset.univ.filter (fun r : Fin (l + 1) ↦ 2 ≤ r.val) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          conv_lhs => rw [huniv]
          rw [Finset.sum_insert hmem0_s, Finset.sum_insert hmem1_s, ← Finset.sum_filter]
          push_cast; ring
        rw [hsum_cast]
        have hnonneg_sum : 0 ≤ ∑ i ∈ Finset.Ico 3 (l + 1),
            ((m ⟨0, Nat.succ_pos l⟩ : ℤ) + (tailNatSum m i : ℤ)) *
              ((m ⟨1, by omega⟩ : ℤ) + (tailNatSum m i : ℤ)) :=
          Finset.sum_nonneg fun _ _ ↦ by positivity
        have hsq0 : (m ⟨0, Nat.succ_pos l⟩ : ℤ) ≤ (m ⟨0, Nat.succ_pos l⟩ : ℤ) ^ 2 := by
          exact_mod_cast Nat.le_self_pow two_ne_zero (m ⟨0, Nat.succ_pos l⟩)
        have hsq1 : (m ⟨1, by omega⟩ : ℤ) ≤ (m ⟨1, by omega⟩ : ℤ) ^ 2 := by
          exact_mod_cast Nat.le_self_pow two_ne_zero (m ⟨1, by omega⟩)
        have hsqt : (tailNatSum m 2 : ℤ) ≤ (tailNatSum m 2 : ℤ) ^ 2 := by
          exact_mod_cast Nat.le_self_pow two_ne_zero (tailNatSum m 2)
        have hquad_ge : (m ⟨0, Nat.succ_pos l⟩ : ℤ) + (m ⟨1, by omega⟩ : ℤ) +
            (tailNatSum m 2 : ℤ) ≤
            ((m ⟨0, Nat.succ_pos l⟩ : ℤ) + (tailNatSum m 2 : ℤ)) ^ 2 -
            ((m ⟨0, Nat.succ_pos l⟩ : ℤ) + (tailNatSum m 2 : ℤ)) *
              ((m ⟨1, by omega⟩ : ℤ) + (tailNatSum m 2 : ℤ)) +
            ((m ⟨1, by omega⟩ : ℤ) + (tailNatSum m 2 : ℤ)) ^ 2 +
            (m ⟨0, Nat.succ_pos l⟩ : ℤ) * (m ⟨1, by omega⟩ : ℤ) := by
          nlinarith [mul_nonneg (Int.natCast_nonneg (m ⟨0, Nat.succ_pos l⟩))
              (Int.natCast_nonneg (tailNatSum m 2)),
            mul_nonneg (Int.natCast_nonneg (m ⟨1, by omega⟩))
              (Int.natCast_nonneg (tailNatSum m 2))]
        linarith
      calc ‖q‖ ^ multiSumQuadForm (l + 1) m * ∏ r : Fin (l + 1), ‖qPochhammer q q (m r)‖⁻¹
          ≤ (∏ r : Fin (l + 1), ‖q‖ ^ (m r)) * (∏ _r : Fin (l + 1), B) :=
            mul_le_mul hpow_le hinv_le (Finset.prod_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _))
              (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
        _ = (∏ _r : Fin (l + 1), B) * (∏ r : Fin (l + 1), ‖q‖ ^ (m r)) := by ring
    let F : (Fin l → ℕ) × ℕ → ℂ := fun p ↦
      if p.2 ≤ min (p.1 ⟨0, by omega⟩) (p.1 ⟨1, by omega⟩) then
        q ^ (multiSumQuadForm l p.1 +
            ((p.1 ⟨0, by omega⟩ - p.2) * (p.1 ⟨1, by omega⟩ - p.2) : ℕ)) /
          (qPochhammer q q (p.1 ⟨0, by omega⟩ - p.2) * qPochhammer q q (p.1 ⟨1, by omega⟩ - p.2) *
            qPochhammer q q p.2 *
            ∏ r ∈ Finset.univ.filter (fun r : Fin l ↦ 2 ≤ r.val), qPochhammer q q (p.1 r))
      else 0
    have hF_emb : ∀ m : Fin (l + 1) → ℕ,
        F (emb m) = q ^ multiSumQuadForm (l + 1) m / ∏ r : Fin (l + 1), qPochhammer q q (m r) := by
      intro m
      dsimp only [F, emb]
      have h1ne0 : (1 : ℕ) ≠ 0 := one_ne_zero
      have hle : m (Fin.last l) ≤
          min (m ⟨0, Nat.succ_pos l⟩ + m (Fin.last l)) (m ⟨1, by omega⟩ + m (Fin.last l)) :=
        le_min (Nat.le_add_left _ _) (Nat.le_add_left _ _)
      simp only [h1ne0, ↓reduceIte, hle, Nat.add_sub_cancel]
      have hquad := multiSumQuadForm_succ hl_ge3 m
      dsimp only at hquad
      rw [Nat.cast_mul, ← hquad]
      congr 1
      rw [Fin.prod_univ_castSucc]
      have huniv : (Finset.univ : Finset (Fin l)) =
          insert ⟨0, by omega⟩ (insert ⟨1, by omega⟩
            (Finset.univ.filter (fun r : Fin l ↦ 2 ≤ r.val))) := by
        ext r
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
          Fin.ext_iff, true_iff]
        omega
      conv_rhs => rw [huniv]
      rw [Finset.prod_insert hmem0_l, Finset.prod_insert hmem1_l]
      have h0 : (⟨0, by omega⟩ : Fin l).castSucc = ⟨0, Nat.succ_pos l⟩ := rfl
      have h1 : (⟨1, by omega⟩ : Fin l).castSucc = ⟨1, by omega⟩ := rfl
      have hfilter : (∏ r ∈ Finset.univ.filter (fun r : Fin l ↦ 2 ≤ r.val),
            qPochhammer q q (if r.val = 0 then m ⟨0, Nat.succ_pos l⟩ + m (Fin.last l)
              else if r.val = 1 then m ⟨1, by omega⟩ + m (Fin.last l)
              else m r.castSucc)) =
          ∏ r ∈ Finset.univ.filter (fun r : Fin l ↦ 2 ≤ r.val), qPochhammer q q (m r.castSucc) := by
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        rw [Finset.mem_filter] at hr
        have hr0 : r.val ≠ 0 := by omega
        have hr1 : r.val ≠ 1 := by omega
        simp [hr0, hr1]
      rw [h0, h1, hfilter]
      ring
    have hF_zero : ∀ p : (Fin l → ℕ) × ℕ, p ∉ Set.range emb → F p = 0 := by
      intro p hp
      simp only [Set.mem_range, emb, not_exists] at hp
      have hnot : ¬ (p.2 ≤ min (p.1 ⟨0, by omega⟩) (p.1 ⟨1, by omega⟩)) := by
        intro hle
        let m : Fin (l + 1) → ℕ := Fin.lastCases p.2 fun r ↦
          if r.val = 0 then p.1 ⟨0, by omega⟩ - p.2
          else if r.val = 1 then p.1 ⟨1, by omega⟩ - p.2
          else p.1 r
        have hmlast : m (Fin.last l) = p.2 := Fin.lastCases_last
        have hm0 : m ⟨0, Nat.succ_pos l⟩ = p.1 ⟨0, by omega⟩ - p.2 := by
          have : (⟨0, Nat.succ_pos l⟩ : Fin (l + 1)) = (⟨0, by omega⟩ : Fin l).castSucc := rfl
          rw [this, show m _ = _ from Fin.lastCases_castSucc _]; simp
        have hm1 : m ⟨1, by omega⟩ = p.1 ⟨1, by omega⟩ - p.2 := by
          have : (⟨1, by omega⟩ : Fin (l + 1)) = (⟨1, by omega⟩ : Fin l).castSucc := rfl
          rw [this, show m _ = _ from Fin.lastCases_castSucc _]; simp
        refine hp m (Prod.ext (funext fun r ↦ ?_) hmlast)
        by_cases hr0 : r.val = 0
        · have hr_eq : r = ⟨0, by omega⟩ := Fin.ext hr0
          rw [hr_eq]
          dsimp only
          rw [ite_eq_left rfl, hm0, hmlast, Nat.sub_add_cancel (le_trans hle (min_le_left _ _))]
        · by_cases hr1 : r.val = 1
          · have hr_eq : r = ⟨1, by omega⟩ := Fin.ext hr1
            rw [hr_eq]
            dsimp only
            rw [ite_eq_right one_ne_zero, ite_eq_left rfl, hm1, hmlast,
              Nat.sub_add_cancel (le_trans hle (min_le_right _ _))]
          · dsimp only
            rw [ite_eq_right hr0, ite_eq_right hr1]
            rw [show m r.castSucc = _ from Fin.lastCases_castSucc r]
            simp only [hr0, hr1, ↓reduceIte]
      dsimp only [F]
      simp only [hnot, ↓reduceIte]
    have hF_supp : Function.support F ⊆ Set.range emb :=
      Function.support_subset_iff'.mpr hF_zero
    have hF_sum : Summable F :=
      (hemb.summable_iff hF_zero).mp (hsum_m.congr fun m ↦ (hF_emb m).symm)
    rw [hexpand_l]
    change _ = ∑' n : Fin l → ℕ, ∑' k : ℕ, F (n, k)
    rw [← hF_sum.tsum_prod, ← hemb.tsum_eq hF_supp]
    exact (tsum_congr hF_emb).symm

/-- General $\ell$-fold multi-sum Rogers--Ramanujan type identity: for every integer $\ell \ge 4$
and $\lVert q \rVert < 1$,
$\sum_{n_1, \dots, n_\ell \ge 0} \frac{q^{Q(n_1, \dots, n_\ell)}}
{(q; q)_{n_1} \cdots (q; q)_{n_\ell}} = \frac{(-q, -q, q^2; q^2)_\infty}{(q; q)_\infty}$. -/
theorem cor_multi_sum_general {l : ℕ} (hl : 4 ≤ l) {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' n : Fin l → ℕ,
        q ^ multiSumQuadForm l n / ∏ r : Fin l, qPochhammer q q (n r)) =
      (qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-q) (q ^ 2) *
          qPochhammerInf (q ^ 2) (q ^ 2)) /
        qPochhammerInf q q :=
  cor_multi_sum_of_ge_three (by omega) hq

end MultiSumOne

/-! ### 3. Double Sums of Indices $(2, 2)$, $(3, 3)$, and $(5, 5)$ (Equations (1.14)–(1.16)) -/

section HigherIndices

private lemma qPochhammerInf_neg_q_split_four {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (-q) (q ^ 2) =
      qPochhammerInf (-q) (q ^ 4) * qPochhammerInf (-q ^ 3) (q ^ 4) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero
  have h := qPochhammerInf_eq_mul_even_odd (-q) hq2
  rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring, show -q * q ^ 2 = -q ^ 3 by ring] at h

private lemma qPochhammerInf_q2_sq_neg {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 2) (q ^ 2) =
      qPochhammerInf q q * qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2) := by
  rw [qPochhammerInf_sq_eq_mul_neg q hq, qPochhammerInf_eq_mul_even_odd (-q) hq,
    show -q * q = -q ^ 2 by ring]
  ring

private lemma qPochhammerInf_q4_eq_mul_neg {q : ℂ} (hq : ‖q‖ < 1) :
    qPochhammerInf (q ^ 4) (q ^ 4) =
      qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero
  have h := qPochhammerInf_sq_eq_mul_neg (q ^ 2) hq2
  rwa [show (q ^ 2) ^ 2 = q ^ 4 by ring] at h

/-- Rogers--Ramanujan type double-sum identity of index $(2, 2)$: for $\lVert q \rVert < 1$,
$\sum_{i, j \ge 0}
\frac{q^{(3 i^2 + 3 j^2 - 2 i j - i + j) / 2}}
{(q^2; q^2)_i (q^2; q^2)_j} = \frac{(q^3, q^3, q^6; q^6)_\infty}{(q; q)_\infty}$. -/
theorem cor_double_sum_two_two {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ,
        q ^ ((3 * (p.1 : ℤ) ^ 2 + 3 * (p.2 : ℤ) ^ 2 - 2 * (p.1 : ℤ) * (p.2 : ℤ) -
            (p.1 : ℤ) + (p.2 : ℤ)) / 2) /
          (qPochhammer (q ^ 2) (q ^ 2) p.1 * qPochhammer (q ^ 2) (q ^ 2) p.2)) =
      (qPochhammerInf (q ^ 3) (q ^ 6) * qPochhammerInf (q ^ 3) (q ^ 6) *
          qPochhammerInf (q ^ 6) (q ^ 6)) /
        qPochhammerInf q q := by
  by_cases hq0 : q = 0
  · subst hq0
    have h03 : qPochhammerInf ((0 : ℂ) ^ 3) ((0 : ℂ) ^ 6) = 1 := by
      rw [zero_pow (by decide)]; exact qPochhammerInf_zero_left _
    have h06 : qPochhammerInf ((0 : ℂ) ^ 6) ((0 : ℂ) ^ 6) = 1 := by
      rw [zero_pow (by decide)]; exact qPochhammerInf_zero_left _
    rw [h03, h06, qPochhammerInf_zero_left, mul_one, mul_one, div_one, tsum_eq_single (0, 0)]
    · simp
    · intro p hp
      have hexp : (3 * (p.1 : ℤ) ^ 2 + 3 * (p.2 : ℤ) ^ 2 - 2 * (p.1 : ℤ) * (p.2 : ℤ) -
          (p.1 : ℤ) + (p.2 : ℤ)) / 2 ≠ 0 := by
        have hge2 : 2 ≤ 3 * (p.1 : ℤ) ^ 2 + 3 * (p.2 : ℤ) ^ 2 -
            2 * (p.1 : ℤ) * (p.2 : ℤ) - (p.1 : ℤ) + (p.2 : ℤ) := by
          by_cases hj0 : p.2 = 0
          · have hi_ne : p.1 ≠ 0 := fun hi0 ↦ hp (Prod.ext hi0 hj0)
            have hi1 : (1 : ℤ) ≤ (p.1 : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hi_ne
            have hnn : 0 ≤ (3 * (p.1 : ℤ) + 2) * ((p.1 : ℤ) - 1) :=
              mul_nonneg (by linarith) (by linarith)
            rw [hj0, Nat.cast_zero]
            linarith [show 3 * (p.1 : ℤ) ^ 2 - (p.1 : ℤ) =
              2 + (3 * (p.1 : ℤ) + 2) * ((p.1 : ℤ) - 1) by ring]
          · have hj1 : (1 : ℤ) ≤ (p.2 : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hj0
            have hsq : 0 ≤ ((p.1 : ℤ) - (p.2 : ℤ)) ^ 2 := sq_nonneg _
            have hi_nn : 0 ≤ (p.1 : ℤ) * (2 * (p.1 : ℤ) - 1) := by
              by_cases hi0 : p.1 = 0
              · simp [hi0]
              · have hi1 : (1 : ℤ) ≤ (p.1 : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hi0
                exact mul_nonneg (by linarith) (by linarith)
            have hj_ge3 : 3 ≤ (p.2 : ℤ) * (2 * (p.2 : ℤ) + 1) := by
              have hnn : 0 ≤ (2 * (p.2 : ℤ) + 3) * ((p.2 : ℤ) - 1) :=
                mul_nonneg (by linarith) (by linarith)
              linarith [show (p.2 : ℤ) * (2 * (p.2 : ℤ) + 1) =
                3 + (2 * (p.2 : ℤ) + 3) * ((p.2 : ℤ) - 1) by ring]
            linarith [show 3 * (p.1 : ℤ) ^ 2 + 3 * (p.2 : ℤ) ^ 2 -
                2 * (p.1 : ℤ) * (p.2 : ℤ) - (p.1 : ℤ) + (p.2 : ℤ) =
              ((p.1 : ℤ) - (p.2 : ℤ)) ^ 2 + (p.1 : ℤ) * (2 * (p.1 : ℤ) - 1) +
                (p.2 : ℤ) * (2 * (p.2 : ℤ) + 1) by ring]
        omega
      rw [zero_zpow _ hexp, zero_div]
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero
  have hq2_0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hq_ne : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hq2_ne : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have hpole : ∀ m : ℕ, (1 : ℂ) * q ^ (2 * (m + 1)) ≠ 1 := by
    intro m h
    rw [one_mul] at h
    have hnorm := congrArg norm h
    rw [norm_pow, norm_one] at hnorm
    have hlt : ‖q‖ ^ (2 * (m + 1)) < 1 := pow_lt_one₀ (norm_nonneg _) hq (by positivity)
    linarith
  have h2 := main_theorem_a_eq_two hq hq0 one_ne_zero one_ne_zero hpole hpole
  simp only [_root_.one_zpow, one_mul, one_pow, div_one] at h2
  have hbilat_eq :
      (∑' p : ℤ × ℤ,
          q ^ ((3 * p.1 ^ 2 + 3 * p.2 ^ 2 - 2 * p.1 * p.2 - p.1 + p.2) / 2) *
          (invQPochhammerZ (q ^ 2) (q ^ 2) p.1 * invQPochhammerZ (q ^ 2) (q ^ 2) p.2)) =
      (∑' p : ℕ × ℕ,
          q ^ ((3 * (p.1 : ℤ) ^ 2 + 3 * (p.2 : ℤ) ^ 2 - 2 * (p.1 : ℤ) * (p.2 : ℤ) -
              (p.1 : ℤ) + (p.2 : ℤ)) / 2) /
            (qPochhammer (q ^ 2) (q ^ 2) p.1 * qPochhammer (q ^ 2) (q ^ 2) p.2)) := by
    let emb : ℕ × ℕ → ℤ × ℤ := fun p ↦ ((p.1 : ℤ), (p.2 : ℤ))
    have hemb : Function.Injective emb := fun p₁ p₂ h ↦ by
      simp only [emb, Prod.mk.injEq, Nat.cast_inj] at h; exact Prod.ext h.1 h.2
    have hsupp : Function.support (fun p : ℤ × ℤ ↦
        q ^ ((3 * p.1 ^ 2 + 3 * p.2 ^ 2 - 2 * p.1 * p.2 - p.1 + p.2) / 2) *
        (invQPochhammerZ (q ^ 2) (q ^ 2) p.1 * invQPochhammerZ (q ^ 2) (q ^ 2) p.2)) ⊆
        Set.range emb := by
      rw [Function.support_subset_iff']
      intro p hp
      simp only [Set.mem_range, emb, not_exists] at hp
      by_cases hp1 : 0 ≤ p.1
      · have hp2 : p.2 < 0 := by
          by_contra h2
          exact hp (p.1.toNat, p.2.toNat) (Prod.ext (by omega) (by omega))
        rw [invQPochhammerZ_self_of_neg hq2_0 hp2]; ring
      · rw [invQPochhammerZ_self_of_neg hq2_0 (by omega)]; ring
    rw [← hemb.tsum_eq hsupp]
    refine tsum_congr fun p ↦ ?_
    simp only [emb, invQPochhammerZ_natCast, div_eq_mul_inv]
    ring
  have h2_simp :
      (∑' p : ℤ × ℤ,
          q ^ ((3 * p.1 ^ 2 + 3 * p.2 ^ 2 - 2 * p.1 * p.2 - p.1 + p.2) / 2) *
          (invQPochhammerZ (q ^ 2) (q ^ 2) p.1 * invQPochhammerZ (q ^ 2) (q ^ 2) p.2)) =
      qPochhammerInf q q /
          (qPochhammerInf (q ^ 2) (q ^ 2) * qPochhammerInf (q ^ 2) (q ^ 2) *
            qPochhammerInf (q ^ 2) (q ^ 2)) *
        (qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (-q ^ 3) (q ^ 4) *
            qPochhammerInf (-q) (q ^ 4) *
          (qPochhammerInf (q ^ 12) (q ^ 12) * qPochhammerInf (-q ^ 5) (q ^ 12) *
            qPochhammerInf (-q ^ 7) (q ^ 12)) +
          q * (qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (-q) (q ^ 4) *
            qPochhammerInf (-q ^ 3) (q ^ 4)) *
          (qPochhammerInf (q ^ 12) (q ^ 12) * qPochhammerInf (-q ^ 11) (q ^ 12) *
            qPochhammerInf (-q) (q ^ 12))) := by
    simpa only [neg_mul, one_mul] using h2
  have h12 := qpochhammer_dissection_level12 hq
  have hprod_id :
      (qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (-q ^ 3) (q ^ 4) *
          qPochhammerInf (-q) (q ^ 4)) *
        (qPochhammerInf (q ^ 12) (q ^ 12) * qPochhammerInf (-q ^ 5) (q ^ 12) *
          qPochhammerInf (-q ^ 7) (q ^ 12)) +
      q *
        (qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (-q) (q ^ 4) *
          qPochhammerInf (-q ^ 3) (q ^ 4)) *
        (qPochhammerInf (q ^ 12) (q ^ 12) * qPochhammerInf (-q ^ 11) (q ^ 12) *
          qPochhammerInf (-q) (q ^ 12)) =
      (qPochhammerInf (q ^ 3) (q ^ 6) * qPochhammerInf (q ^ 3) (q ^ 6) *
          qPochhammerInf (q ^ 6) (q ^ 6)) *
        qPochhammerInf (q ^ 2) (q ^ 2) ^ 3 /
        qPochhammerInf q q ^ 2 := by
    have hprod_4 : qPochhammerInf (q ^ 4) (q ^ 4) *
        (qPochhammerInf (-q) (q ^ 4) * qPochhammerInf (-q ^ 3) (q ^ 4)) =
        qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 / qPochhammerInf q q := by
      rw [← qPochhammerInf_neg_q_split_four hq, qPochhammerInf_q4_eq_mul_neg hq, eq_div_iff hq_ne]
      rw [qPochhammerInf_q2_sq_neg hq]; ring
    have hfactor :
        (qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (-q ^ 3) (q ^ 4) *
            qPochhammerInf (-q) (q ^ 4)) *
          (qPochhammerInf (q ^ 12) (q ^ 12) * qPochhammerInf (-q ^ 5) (q ^ 12) *
            qPochhammerInf (-q ^ 7) (q ^ 12)) +
        q *
          (qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (-q) (q ^ 4) *
            qPochhammerInf (-q ^ 3) (q ^ 4)) *
          (qPochhammerInf (q ^ 12) (q ^ 12) * qPochhammerInf (-q ^ 11) (q ^ 12) *
            qPochhammerInf (-q) (q ^ 12)) =
        (qPochhammerInf (q ^ 4) (q ^ 4) *
            (qPochhammerInf (-q) (q ^ 4) * qPochhammerInf (-q ^ 3) (q ^ 4))) *
          (qPochhammerInf (-q ^ 5) (q ^ 12) * qPochhammerInf (-q ^ 7) (q ^ 12) *
              qPochhammerInf (q ^ 12) (q ^ 12) +
            q * (qPochhammerInf (-q) (q ^ 12) * qPochhammerInf (-q ^ 11) (q ^ 12) *
              qPochhammerInf (q ^ 12) (q ^ 12))) := by ring
    rw [hfactor, hprod_4, h12]
    have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
    have hq6_ne : qPochhammerInf (q ^ 6) (q ^ 6) ≠ 0 := by
      have hq6 : ‖q ^ 6‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
      exact qPochhammerInf_ne_zero_of_norm_lt_one hq6 hq6
    have hq3_split : qPochhammerInf (q ^ 3) (q ^ 3) =
        qPochhammerInf (q ^ 3) (q ^ 6) * qPochhammerInf (q ^ 6) (q ^ 6) := by
      have h := qPochhammerInf_eq_mul_even_odd (q ^ 3) hq3
      rwa [show q ^ 3 * q ^ 3 = q ^ 6 by ring, show (q ^ 3) ^ 2 = q ^ 6 by ring] at h
    rw [hq3_split]
    field_simp [hq_ne, hq6_ne]
  rw [hbilat_eq] at h2_simp
  rw [h2_simp, hprod_id]
  field_simp [hq_ne, hq2_ne]

private lemma exp_cor33_eq (i j : ℕ) :
    ((3 : ℕ) : ℤ) * ((i : ℤ) * ((i : ℤ) - 1) / 2) +
        ((3 : ℕ) : ℤ) * (((j : ℤ) + 1) * (j : ℤ) / 2) +
        ((j : ℤ) - (i : ℤ)) * (((j : ℤ) - (i : ℤ)) - 1) / 2 =
      ((2 * i ^ 2 + 2 * j ^ 2 + j : ℕ) : ℤ) - (i : ℤ) * (j : ℤ) - (i : ℤ) := by
  have h := exp_cor_eq 3 i j
  push_cast
  linarith

/-- Rogers--Ramanujan type double-sum identity of index $(3, 3)$: for $\lVert q \rVert < 1$,
$\sum_{i, j \ge 0} \frac{q^{2 i^2 + 2 j^2 - i j - i + j}}{(q^3; q^3)_i (q^3; q^3)_j} =
\frac{(q^2; q^2)_\infty^2}{(q; q)_\infty (q^3; q^3)_\infty}$. -/
theorem cor_double_sum_three_three {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ,
        q ^ (((2 * p.1 ^ 2 + 2 * p.2 ^ 2 + p.2 : ℕ) : ℤ) - (p.1 : ℤ) * (p.2 : ℤ) - (p.1 : ℤ)) /
          (qPochhammer (q ^ 3) (q ^ 3) p.1 * qPochhammer (q ^ 3) (q ^ 3) p.2)) =
      qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 /
        (qPochhammerInf q q * qPochhammerInf (q ^ 3) (q ^ 3)) := by
  have hw := wang_double_sum_specialization (a := 3) (by decide) hq
  simp_rw [exp_cor33_eq] at hw
  rw [hw]
  have hq_ne : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hq3_ne : qPochhammerInf (q ^ 3) (q ^ 3) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq3 hq3
  have hnum : qPochhammerInf (-q) (q ^ (3 + 1)) * qPochhammerInf (-q ^ 3) (q ^ (3 + 1)) *
      qPochhammerInf (q ^ (3 + 1)) (q ^ (3 + 1)) =
      qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 / qPochhammerInf q q := by
    have h31 : (3 : ℕ) + 1 = 4 := rfl
    rw [h31, ← qPochhammerInf_neg_q_split_four hq, qPochhammerInf_q4_eq_mul_neg hq,
      eq_div_iff hq_ne, qPochhammerInf_q2_sq_neg hq]
    ring
  rw [hnum]
  field_simp [hq_ne, hq3_ne]

/-- Closed-form evaluation of the triple quadratic theta series at unit parameters: for
$\lVert q \rVert < 1$ and $q \ne 0$,
$\Theta_3(q, q^2, 1; q^3) = \frac{(q^3; q^3)_\infty^3 (q^2; q^2)_\infty^2}{(q; q)_\infty^2}$. -/
theorem thetaA_three_unit_eq {q : ℂ} (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    thetaA 3 (thetaAArgs 3 1 1 q) (q ^ 3) =
      (qPochhammerInf (q ^ 3) (q ^ 3) ^ 3 * qPochhammerInf (q ^ 2) (q ^ 2) ^ 2) /
        qPochhammerInf q q ^ 2 := by
  have hunit := main_theorem_thetaA_unit (a := 3) (by decide) hq hq0
  have hw := wang_double_sum_specialization (a := 3) (by decide) hq
  simp_rw [exp_cor33_eq] at hw
  rw [cor_double_sum_three_three hq] at hw
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hq3_ne : qPochhammerInf (q ^ 3) (q ^ 3) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq3 hq3
  have hq_ne : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hnum : qPochhammerInf (-q) (q ^ (3 + 1)) * qPochhammerInf (-q ^ 3) (q ^ (3 + 1)) *
      qPochhammerInf (q ^ (3 + 1)) (q ^ (3 + 1)) =
      qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 / qPochhammerInf q q := by
    calc qPochhammerInf (-q) (q ^ (3 + 1)) * qPochhammerInf (-q ^ 3) (q ^ (3 + 1)) *
          qPochhammerInf (q ^ (3 + 1)) (q ^ (3 + 1))
        = ((qPochhammerInf (-q) (q ^ (3 + 1)) * qPochhammerInf (-q ^ 3) (q ^ (3 + 1)) *
              qPochhammerInf (q ^ (3 + 1)) (q ^ (3 + 1))) /
            qPochhammerInf (q ^ 3) (q ^ 3)) * qPochhammerInf (q ^ 3) (q ^ 3) := by
          field_simp [hq3_ne]
      _ = (qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 /
            (qPochhammerInf q q * qPochhammerInf (q ^ 3) (q ^ 3))) *
          qPochhammerInf (q ^ 3) (q ^ 3) := by rw [← hw]
      _ = _ := by field_simp [hq_ne, hq3_ne]
  rw [hunit, hnum]
  field_simp [hq_ne]

private lemma exp_cor55_eq (i j : ℕ) :
    ((5 : ℕ) : ℤ) * ((i : ℤ) * ((i : ℤ) - 1) / 2) +
        ((5 : ℕ) : ℤ) * (((j : ℤ) + 1) * (j : ℤ) / 2) +
        ((j : ℤ) - (i : ℤ)) * (((j : ℤ) - (i : ℤ)) - 1) / 2 =
      ((3 * i ^ 2 + 3 * j ^ 2 + 2 * j : ℕ) : ℤ) - (i : ℤ) * (j : ℤ) - 2 * (i : ℤ) := by
  have h := exp_cor_eq 5 i j
  push_cast
  linarith

/-- Rogers--Ramanujan type double-sum identity of index $(5, 5)$: for $\lVert q \rVert < 1$,
$\sum_{i, j \ge 0} \frac{q^{3 i^2 + 3 j^2 - i j - 2 i + 2 j}}{(q^5; q^5)_i (q^5; q^5)_j} =
\frac{(q^2; q^2)_\infty^2 (q^3; q^3)_\infty (q^{12}; q^{12})_\infty}
{(q; q)_\infty (q^4; q^4)_\infty (q^5; q^5)_\infty (q^6; q^6)_\infty}$. -/
theorem cor_double_sum_five_five {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' p : ℕ × ℕ,
        q ^ (((3 * p.1 ^ 2 + 3 * p.2 ^ 2 + 2 * p.2 : ℕ) : ℤ) - (p.1 : ℤ) * (p.2 : ℤ) -
            2 * (p.1 : ℤ)) /
          (qPochhammer (q ^ 5) (q ^ 5) p.1 * qPochhammer (q ^ 5) (q ^ 5) p.2)) =
      (qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 * qPochhammerInf (q ^ 3) (q ^ 3) *
          qPochhammerInf (q ^ 12) (q ^ 12)) /
        (qPochhammerInf q q * qPochhammerInf (q ^ 4) (q ^ 4) *
          qPochhammerInf (q ^ 5) (q ^ 5) * qPochhammerInf (q ^ 6) (q ^ 6)) := by
  have hw := wang_double_sum_specialization (a := 5) (by decide) hq
  simp_rw [exp_cor55_eq] at hw
  rw [hw]
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hq4 : ‖q ^ 4‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hq6 : ‖q ^ 6‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hq12 : ‖q ^ 12‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hq_ne : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  have hq3_ne : qPochhammerInf (q ^ 3) (q ^ 3) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq3 hq3
  have hq4_ne : qPochhammerInf (q ^ 4) (q ^ 4) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq4 hq4
  have hq5_ne : qPochhammerInf (q ^ 5) (q ^ 5) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq5 hq5
  have hq6_ne : qPochhammerInf (q ^ 6) (q ^ 6) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq6 hq6
  have hq12_ne : qPochhammerInf (q ^ 12) (q ^ 12) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq12 hq12
  have hcube : qPochhammerInf (-q) (q ^ 2) =
      qPochhammerInf (-q) (q ^ 6) * qPochhammerInf (-q ^ 3) (q ^ 6) *
        qPochhammerInf (-q ^ 5) (q ^ 6) := by
    have h := qPochhammerInf_eq_mul_cube (-q) hq2
    have hpow : (q ^ 2) ^ 3 = q ^ 6 := by ring
    have harg1 : -q * q ^ 2 = -q ^ 3 := by ring
    have harg2 : -q * (q ^ 2) ^ 2 = -q ^ 5 := by ring
    rwa [hpow, harg1, harg2] at h
  have hq6_sq : qPochhammerInf (q ^ 6) (q ^ 6) =
      qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (-q ^ 3) (q ^ 6) *
        qPochhammerInf (-q ^ 6) (q ^ 6) := by
    have hsq := qPochhammerInf_sq_eq_mul_neg (q ^ 3) hq3
    have heo := qPochhammerInf_eq_mul_even_odd (-q ^ 3) hq3
    have hpow : (q ^ 3) ^ 2 = q ^ 6 := by ring
    have harg : -q ^ 3 * q ^ 3 = -q ^ 6 := by ring
    rw [hpow] at hsq
    rw [hpow, harg] at heo
    rw [hsq, heo]
    ring
  have hq12_sq : qPochhammerInf (q ^ 12) (q ^ 12) =
      qPochhammerInf (q ^ 6) (q ^ 6) * qPochhammerInf (-q ^ 6) (q ^ 6) := by
    have h := qPochhammerInf_sq_eq_mul_neg (q ^ 6) hq6
    have hpow : (q ^ 6) ^ 2 = q ^ 12 := by ring
    rwa [hpow] at h
  have hneg3_ne : qPochhammerInf (-q ^ 3) (q ^ 6) ≠ 0 := by
    have hnorm : ‖-q ^ 3‖ < 1 := by simpa using hq3
    exact qPochhammerInf_ne_zero_of_norm_lt_one hq6 hnorm
  have h51 : (5 : ℕ) + 1 = 6 := rfl
  rw [h51]
  have hrel : (qPochhammerInf (-q) (q ^ 6) * qPochhammerInf (-q ^ 5) (q ^ 6) *
        qPochhammerInf (q ^ 6) (q ^ 6)) *
      (qPochhammerInf q q * qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (q ^ 6) (q ^ 6)) =
      qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 * qPochhammerInf (q ^ 3) (q ^ 3) *
        qPochhammerInf (q ^ 12) (q ^ 12) := by
    calc (qPochhammerInf (-q) (q ^ 6) * qPochhammerInf (-q ^ 5) (q ^ 6) *
            qPochhammerInf (q ^ 6) (q ^ 6)) *
          (qPochhammerInf q q * qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (q ^ 6) (q ^ 6))
        = (qPochhammerInf (-q) (q ^ 6) * qPochhammerInf (-q ^ 3) (q ^ 6) *
              qPochhammerInf (-q ^ 5) (q ^ 6)) *
            (qPochhammerInf q q * qPochhammerInf (-q ^ 2) (q ^ 2)) *
            qPochhammerInf (q ^ 2) (q ^ 2) *
            (qPochhammerInf (q ^ 6) (q ^ 6) ^ 2 / qPochhammerInf (-q ^ 3) (q ^ 6)) := by
          rw [qPochhammerInf_q4_eq_mul_neg hq]
          field_simp [hneg3_ne]
      _ = (qPochhammerInf q q * qPochhammerInf (-q) (q ^ 2) * qPochhammerInf (-q ^ 2) (q ^ 2)) *
            qPochhammerInf (q ^ 2) (q ^ 2) *
            (qPochhammerInf (q ^ 6) (q ^ 6) ^ 2 / qPochhammerInf (-q ^ 3) (q ^ 6)) := by
          rw [← hcube]; ring
      _ = qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 *
            (qPochhammerInf (q ^ 6) (q ^ 6) ^ 2 / qPochhammerInf (-q ^ 3) (q ^ 6)) := by
          rw [← qPochhammerInf_q2_sq_neg hq, ← sq]
      _ = qPochhammerInf (q ^ 2) (q ^ 2) ^ 2 *
            (qPochhammerInf (q ^ 3) (q ^ 3) * qPochhammerInf (q ^ 12) (q ^ 12)) := by
          congr 1
          rw [div_eq_iff hneg3_ne, hq12_sq]
          have hmul6 : qPochhammerInf (q ^ 3) (q ^ 3) *
              (qPochhammerInf (q ^ 6) (q ^ 6) * qPochhammerInf (-q ^ 6) (q ^ 6)) *
              qPochhammerInf (-q ^ 3) (q ^ 6) =
              qPochhammerInf (q ^ 6) (q ^ 6) ^ 2 := by
            rw [hq6_sq]; ring
          exact hmul6.symm
      _ = _ := by ring
  calc (qPochhammerInf (-q) (q ^ 6) * qPochhammerInf (-q ^ 5) (q ^ 6) *
          qPochhammerInf (q ^ 6) (q ^ 6)) /
        qPochhammerInf (q ^ 5) (q ^ 5)
      = ((qPochhammerInf (-q) (q ^ 6) * qPochhammerInf (-q ^ 5) (q ^ 6) *
            qPochhammerInf (q ^ 6) (q ^ 6)) *
          (qPochhammerInf q q * qPochhammerInf (q ^ 4) (q ^ 4) * qPochhammerInf (q ^ 6) (q ^ 6))) /
        (qPochhammerInf q q * qPochhammerInf (q ^ 4) (q ^ 4) *
          qPochhammerInf (q ^ 5) (q ^ 5) * qPochhammerInf (q ^ 6) (q ^ 6)) := by
        field_simp [hq_ne, hq4_ne, hq5_ne, hq6_ne]
    _ = _ := by rw [hrel]

end HigherIndices

/-! ### 4. Non-Vacuity Witnesses at $q = 1/2$ -/

section NonVacuityWitnesses

/-- Non-vacuity witness at $q = 1/2$ for the index-$(1, 1)$ Rogers--Ramanujan type double sum:
$\sum_{i, j \ge 0} \frac{(1/2)^{i^2 - i j + j^2}}{(1/2; 1/2)_i (1/2; 1/2)_j} \ne 0$. -/
theorem cor_double_sum_one_one_witness :
    let q : ℂ := (1 / 2 : ℝ)
    (∑' p : ℕ × ℕ,
        q ^ (((p.1 ^ 2 + p.2 ^ 2 : ℕ) : ℤ) - (p.1 : ℤ) * (p.2 : ℤ)) /
          (qPochhammer q q p.1 * qPochhammer q q p.2)) ≠ 0 := by
  intro q
  have hq : ‖q‖ < 1 := by norm_num [q]
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero
  rw [cor_double_sum_one_one hq]
  have h1 : qPochhammerInf (-q) (q ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq2 (by simpa using hq)
  have h2 : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2
  have h3 : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h1 h1) h2) h3

/-- Non-vacuity witness at $q = 1/2$ for the index-$(2, 2)$ Rogers--Ramanujan type double sum. -/
theorem cor_double_sum_two_two_witness :
    let q : ℂ := (1 / 2 : ℝ)
    (∑' p : ℕ × ℕ,
        q ^ ((3 * (p.1 : ℤ) ^ 2 + 3 * (p.2 : ℤ) ^ 2 - 2 * (p.1 : ℤ) * (p.2 : ℤ) -
            (p.1 : ℤ) + (p.2 : ℤ)) / 2) /
          (qPochhammer (q ^ 2) (q ^ 2) p.1 * qPochhammer (q ^ 2) (q ^ 2) p.2)) ≠ 0 := by
  intro q
  have hq : ‖q‖ < 1 := by norm_num [q]
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  have hq6 : ‖q ^ 6‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  rw [cor_double_sum_two_two hq]
  have h36 : qPochhammerInf (q ^ 3) (q ^ 6) ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq6 hq3
  have h66 : qPochhammerInf (q ^ 6) (q ^ 6) ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq6 hq6
  have h11 : qPochhammerInf q q ≠ 0 := qPochhammerInf_ne_zero_of_norm_lt_one hq hq
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h36 h36) h66) h11

/-- Non-vacuity witness at $q = 1/2$ for the index-$(3, 3)$ Rogers--Ramanujan type double sum. -/
theorem cor_double_sum_three_three_witness :
    let q : ℂ := (1 / 2 : ℝ)
    (∑' p : ℕ × ℕ,
        q ^ (((2 * p.1 ^ 2 + 2 * p.2 ^ 2 + p.2 : ℕ) : ℤ) - (p.1 : ℤ) * (p.2 : ℤ) - (p.1 : ℤ)) /
          (qPochhammer (q ^ 3) (q ^ 3) p.1 * qPochhammer (q ^ 3) (q ^ 3) p.2)) ≠ 0 := by
  intro q
  have hq : ‖q‖ < 1 := by norm_num [q]
  have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq two_ne_zero
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by decide)
  rw [cor_double_sum_three_three hq]
  exact div_ne_zero (pow_ne_zero 2 (qPochhammerInf_ne_zero_of_norm_lt_one hq2 hq2))
    (mul_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
      (qPochhammerInf_ne_zero_of_norm_lt_one hq3 hq3))

/-- Non-vacuity witness at $q = 1/2$ for the index-$(5, 5)$ Rogers--Ramanujan type double sum. -/
theorem cor_double_sum_five_five_witness :
    let q : ℂ := (1 / 2 : ℝ)
    (∑' p : ℕ × ℕ,
        q ^ (((3 * p.1 ^ 2 + 3 * p.2 ^ 2 + 2 * p.2 : ℕ) : ℤ) - (p.1 : ℤ) * (p.2 : ℤ) -
            2 * (p.1 : ℤ)) /
          (qPochhammer (q ^ 5) (q ^ 5) p.1 * qPochhammer (q ^ 5) (q ^ 5) p.2)) ≠ 0 := by
  intro q
  have hq : ‖q‖ < 1 := by norm_num [q]
  have hpow_ne : ∀ k : ℕ, 0 < k → qPochhammerInf (q ^ k) (q ^ k) ≠ 0 := fun k hk ↦ by
    have hqk : ‖q ^ k‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hk.ne'
    exact qPochhammerInf_ne_zero_of_norm_lt_one hqk hqk
  rw [cor_double_sum_five_five hq]
  refine div_ne_zero ?_ ?_
  · exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero 2 (hpow_ne 2 two_pos)) (hpow_ne 3 (by decide)))
      (hpow_ne 12 (by decide))
  · exact mul_ne_zero
      (mul_ne_zero (mul_ne_zero (qPochhammerInf_ne_zero_of_norm_lt_one hq hq)
        (hpow_ne 4 (by decide))) (hpow_ne 5 (by decide)))
      (hpow_ne 6 (by decide))

/-- Non-vacuity witness on the compactified modular curve $X_1(24)$: the level-$24$ generalized
Dedekind eta quotient $\frac{\eta_{24, 1} \eta_{24, 10} \eta_{24, 11}}
{\eta_{24, 3} \eta_{24, 6} \eta_{24, 9}}$ descends to a nonzero meromorphic modular function on
$X_1(24)$. -/
theorem level24_eta_meromorphic_witness :
    generalizedEtaMeromorphic 24 level24EtaExpFirst robinsModularityCond_level24_first ≠ 0 :=
  generalizedEtaMeromorphic_ne_zero 24 level24EtaExpFirst robinsModularityCond_level24_first

end NonVacuityWitnesses

end Papers.arxiv_2510_17209

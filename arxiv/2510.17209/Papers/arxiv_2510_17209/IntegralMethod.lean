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

public import Papers.arxiv_2510_17209.BilateralEuler
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.NumberTheory.Additive.RogersRamanujan.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Algebra.BigOperators.ZPow

/-!
# Multivariable Theta Function $\Theta_a$, Product Splitting, and Circle Extraction

This module formalizes the analytic and algebraic ingredients used in the circle-integral proof of
Theorem 1.1 of Chen and Xu (*On Bilateral Multiple Sums and Rogers--Ramanujan Type Identities*,
`arXiv:2510.17209v5`, SIGMA 22 (2026), 038):

1. **Multivariable quadratic theta series $\Theta_a$**: `thetaA a x q` defined as
   $\Theta_a(x_1, \dots, x_a; q) = \sum_{n_1, \dots, n_a \in \mathbb{Z}}
   q^{\sum_{l=1}^a n_l^2 + \sum_{1 \le l < m \le a} n_l n_m} \prod_{l=1}^a x_l^{n_l}$,
   together with its quadratic-form identities and absolute convergence for $\lVert q \rVert < 1$.
2. **Product splitting**:
   $\frac{(z, q/z; q)_\infty}{(z, q^a/z; q^a)_\infty} =
   \prod_{l=1}^{a-1} (z q^l, q^{a-l}/z; q^a)_\infty$.
3. **Circle constant-term extraction**: Fourier character orthogonality on the circle
   $\lvert z \rvert = r$ and term-by-term integration of Laurent series
   $\int_0^1 f(r e^{2\pi i \theta})\,d\theta = [z^0] f(z)$.

## Main declarations

* `Papers.arxiv_2510_17209.thetaAQuad`, `Papers.arxiv_2510_17209.thetaA`,
  `Papers.arxiv_2510_17209.thetaAArgs`, `Papers.arxiv_2510_17209.summable_norm_thetaA`.
* `Papers.arxiv_2510_17209.qPochhammerInf_div_base_pow`.
* `Papers.arxiv_2510_17209.circleParam`,
  `Papers.arxiv_2510_17209.integral_circleParam_zpow`,
  `Papers.arxiv_2510_17209.integral_tsum_circle`.

## Source correspondence

Corresponds to `sigma26-038.tex` (`arXiv:2510.17209v5`, SIGMA 22
(2026), 038):

* Section 1 (`\section{Introduction}`, definition of $\Theta_a$ after `\label{main-result-a}`):
  `thetaAQuad`, `thetaA`, `thetaAArgs`, `summable_norm_thetaA`.
* Section 2.1 (`\subsection{Some fundamental identities and the integral method}`, contour
  constant-term extraction $\oint f(z)\,\frac{dz}{2\pi i z} = [z^0] f(z)$):
  `circleParam`, `integral_circleParam_zpow`, `integral_tsum_circle`.
* Section 3 (`\section{The proof of Theorem \ref{main-theorem} and Corollary \ref{cor}}`):
  - Equation (3.1): `qPochhammerInf_div_base_pow`.
  - Quadratic-form identity in the proof of Theorem 1.1: `thetaAQuad_eq_choose_sum`.
-/

public section

namespace Papers.arxiv_2510_17209

open scoped BigOperators Real
open Complex TauCeti QCalculus MeasureTheory intervalIntegral

/-! ### 1. Multivariable Quadratic Theta Function $\Theta_a$ -/

section ThetaA

/-- The quadratic form
$Q_a(n_1, \dots, n_a) = \sum_{l=1}^a n_l^2 + \sum_{1 \le l < m \le a} n_l n_m$
in the exponent of the multivariable quadratic theta series $\Theta_a(x_1, \dots, x_a; q)$. -/
@[expose] def thetaAQuad (a : ℕ) (n : Fin a → ℤ) : ℤ :=
  (∑ l : Fin a, (n l) ^ 2) + ∑ l : Fin a, ∑ m ∈ Finset.Ioi l, n l * n m

/-- Doubling identity:
$2 Q_a(n_1, \dots, n_a) = \left(\sum_{l=1}^a n_l\right)^2 + \sum_{l=1}^a n_l^2$. -/
theorem two_mul_thetaAQuad : ∀ (a : ℕ) (n : Fin a → ℤ),
    2 * thetaAQuad a n = (∑ l : Fin a, n l) ^ 2 + ∑ l : Fin a, (n l) ^ 2
  | 0, _ => by simp [thetaAQuad]
  | a + 1, n => by
    have hioi_last : Finset.Ioi (Fin.last a) = ∅ := by
      ext m; simp [Fin.le_last]
    have hioi_cast : ∀ l : Fin a,
        (∑ m ∈ Finset.Ioi l.castSucc, n l.castSucc * n m) =
          (∑ m ∈ Finset.Ioi l, n l.castSucc * n m.castSucc) + n l.castSucc * n (Fin.last a) := by
      intro l
      have hset : Finset.Ioi l.castSucc =
          insert (Fin.last a) ((Finset.Ioi l).map Fin.castSuccEmb) := by
        ext m
        refine Fin.lastCases ?_ (fun k ↦ ?_) m
        · simp [Fin.castSucc_lt_last]
        · simp [Fin.castSucc_lt_castSucc_iff, Fin.le_last]
      rw [hset, Finset.sum_insert (by simp), Finset.sum_map, add_comm]
      rfl
    have hrec : thetaAQuad (a + 1) n =
        thetaAQuad a (n ∘ Fin.castSucc) +
          (∑ l : Fin a, n l.castSucc) * n (Fin.last a) + (n (Fin.last a)) ^ 2 := by
      dsimp only [thetaAQuad, Function.comp_apply]
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hioi_last, Finset.sum_empty, add_zero]
      simp_rw [hioi_cast, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
    rw [hrec, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have ih := two_mul_thetaAQuad a (n ∘ Fin.castSucc)
    dsimp only [Function.comp_apply] at ih
    linarith [ih]

/-- Lower bound $\sum_{l=1}^a n_l^2 \le 2 Q_a(n_1, \dots, n_a)$. -/
theorem sum_sq_le_two_mul_thetaAQuad (a : ℕ) (n : Fin a → ℤ) :
    (∑ l : Fin a, (n l) ^ 2) ≤ 2 * thetaAQuad a n := by
  rw [two_mul_thetaAQuad]
  linarith [sq_nonneg (∑ l : Fin a, n l)]

/-- Binomial-coefficient decomposition of $Q_a$:
$Q_a(n_1, \dots, n_a) = \binom{S}{2} + S + \sum_{l=1}^a \binom{n_l}{2}$
where $S = \sum_{l=1}^a n_l$. -/
theorem thetaAQuad_eq_choose_sum (a : ℕ) (n : Fin a → ℤ) :
    thetaAQuad a n =
      (∑ l : Fin a, n l) * ((∑ l : Fin a, n l) - 1) / 2 +
        (∑ l : Fin a, n l) +
        ∑ l : Fin a, (n l) * (n l - 1) / 2 := by
  have hS : 2 * ((∑ l : Fin a, n l) * ((∑ l : Fin a, n l) - 1) / 2) =
      (∑ l : Fin a, n l) * ((∑ l : Fin a, n l) - 1) :=
    Int.mul_ediv_cancel' (Int.even_mul_pred_self _).two_dvd
  have hl : ∀ l : Fin a, 2 * ((n l) * (n l - 1) / 2) = (n l) * (n l - 1) := fun l ↦
    Int.mul_ediv_cancel' (Int.even_mul_pred_self _).two_dvd
  have hsum : 2 * (∑ l : Fin a, (n l) * (n l - 1) / 2) = ∑ l : Fin a, (n l) * (n l - 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ hl l
  have hdiff : (∑ l : Fin a, (n l) * (n l - 1)) = (∑ l : Fin a, (n l) ^ 2) - ∑ l : Fin a, n l := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have h2 := two_mul_thetaAQuad a n
  linarith

/-- The multivariable quadratic theta function $\Theta_a(x_1, \dots, x_a; q)$:
$\Theta_a(x_1, \dots, x_a; q) := \sum_{n_1, \dots, n_a \in \mathbb{Z}}
q^{n_1^2 + \cdots + n_a^2 + \sum_{1 \le l < m \le a} n_l n_m} x_1^{n_1} \cdots x_a^{n_a}$. -/
@[expose] noncomputable def thetaA (a : ℕ) (x : Fin a → ℂ) (q : ℂ) : ℂ :=
  ∑' n : Fin a → ℤ, q ^ thetaAQuad a n * ∏ l : Fin a, x l ^ n l

/-- The specialization tuple $(q y, q^2 y, \dots, q^{a-1} y, x y) \in \mathbb{C}^a$ for
$\Theta_a$. -/
@[expose] noncomputable def thetaAArgs (a : ℕ) (x y q : ℂ) : Fin a → ℂ :=
  fun l ↦ if l.val + 1 < a then q ^ (l.val + 1) * y else x * y

/-- Coordinate evaluation of `thetaAArgs`. -/
theorem thetaAArgs_apply (a : ℕ) (x y q : ℂ) (l : Fin a) :
    thetaAArgs a x y q l = if l.val + 1 < a then q ^ (l.val + 1) * y else x * y :=
  rfl

/-- Equivalence splitting a tuple in `Fin (b + 1) → ℤ` into its initial `Fin b → ℤ` prefix and
last coordinate. -/
@[expose] def snocTupleEquiv (b : ℕ) : (Fin b → ℤ) × ℤ ≃ (Fin (b + 1) → ℤ) where
  toFun p := Fin.snoc p.1 p.2
  invFun n := (fun l ↦ n l.castSucc, n (Fin.last b))
  left_inv p := by ext <;> simp [Fin.snoc_castSucc, Fin.snoc_last]
  right_inv n := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp [Fin.snoc_last]
    · simp [Fin.snoc_castSucc]

/-- Evaluation of `snocTupleEquiv`. -/
@[simp, grind =]
theorem snocTupleEquiv_apply (b : ℕ) (p : (Fin b → ℤ) × ℤ) :
    snocTupleEquiv b p = Fin.snoc p.1 p.2 :=
  rfl

/-- Evaluation of `(snocTupleEquiv b).symm`. -/
@[simp, grind =]
theorem snocTupleEquiv_symm_apply (b : ℕ) (n : Fin (b + 1) → ℤ) :
    (snocTupleEquiv b).symm n = (fun l ↦ n l.castSucc, n (Fin.last b)) :=
  rfl

private lemma summable_pi_mul_of_nonneg :
    ∀ (a : ℕ) (g : Fin a → ℤ → ℝ),
      (∀ l m, 0 ≤ g l m) →
      (∀ l, Summable (g l)) →
      Summable fun n : Fin a → ℤ ↦ ∏ l : Fin a, g l (n l)
  | 0, _, _, _ => ⟨1, hasSum_single default fun b hb ↦ absurd (Subsingleton.elim b default) hb⟩
  | a + 1, g, hnonneg, hsum => by
    have ih := summable_pi_mul_of_nonneg a (fun l ↦ g l.castSucc)
      (fun l m ↦ hnonneg l.castSucc m) (fun l ↦ hsum l.castSucc)
    have hprod := Summable.mul_of_nonneg ih (hsum (Fin.last a))
      (fun n ↦ Finset.prod_nonneg fun l _ ↦ hnonneg l.castSucc (n l))
      (fun m ↦ hnonneg (Fin.last a) m)
    have hcomp : Summable ((fun n : Fin (a + 1) → ℤ ↦ ∏ l : Fin (a + 1), g l (n l)) ∘
        snocTupleEquiv a) := by
      refine hprod.congr fun p ↦ ?_
      dsimp only [Function.comp_apply, snocTupleEquiv, Equiv.coe_fn_mk]
      rw [Fin.prod_univ_castSucc]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    exact ((snocTupleEquiv a).summable_iff).mp hcomp

/-- Absolute summability of the defining series of $\Theta_a(x_1, \dots, x_a; q)$ for
$\lVert q \rVert < 1$ and $x_l \ne 0$. -/
theorem summable_norm_thetaA {a : ℕ} {x : Fin a → ℂ} {q : ℂ} (hq : ‖q‖ < 1)
    (hx : ∀ l : Fin a, x l ≠ 0) :
    Summable fun n : Fin a → ℤ ↦ ‖q ^ thetaAQuad a n * ∏ l : Fin a, x l ^ n l‖ := by
  by_cases hq0 : q = 0
  · subst hq0
    have hdom : Summable fun n : Fin a → ℤ ↦
        if thetaAQuad a n = 0 then ‖∏ l : Fin a, x l ^ n l‖ else 0 := by
      have hfin : Set.Finite {n : Fin a → ℤ | thetaAQuad a n = 0} := by
        refine (Set.Finite.pi fun _ : Fin a ↦ Set.finite_Icc (-1 : ℤ) 1).subset fun n hn ↦ ?_
        rw [Set.mem_ofPred_eq] at hn
        intro l _
        have hle := sum_sq_le_two_mul_thetaAQuad a n
        rw [hn, mul_zero] at hle
        have hsq : (n l) ^ 2 ≤ 0 :=
          le_trans (Finset.single_le_sum (fun m _ ↦ sq_nonneg (n m)) (Finset.mem_univ l)) hle
        have hsq0 : (n l) ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
        have hnl0 : n l = 0 := sq_eq_zero_iff.mp hsq0
        rw [Set.mem_Icc, hnl0]
        norm_num
      exact summable_of_ne_finset_zero (s := hfin.toFinset) fun n hn ↦ by
        rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
        exact ite_eq_right hn
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
    rw [norm_mul]
    split_ifs with h
    · simp [h]
    · rw [zero_zpow _ h, norm_zero, zero_mul]
  let r : ℝ := Real.sqrt ‖q‖
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_lt : r < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hq)
  have hr_sq : r ^ 2 = ‖q‖ := Real.sq_sqrt (norm_nonneg _)
  have h1d : ∀ l : Fin a, Summable fun m : ℤ ↦ r ^ (m ^ 2) * ‖x l‖ ^ m := fun l ↦ by
    have hx_norm_ne : ‖x l‖ ≠ 0 := norm_ne_zero_iff.mpr (hx l)
    have hq_norm_ne : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq0
    have hr_ne : r ≠ 0 := by
      intro h; rw [h, zero_pow two_ne_zero] at hr_sq; exact hq_norm_ne hr_sq.symm
    have hjtp := summable_norm_jacobi_triple_product (by simpa using hq : ‖‖q‖‖ < 1)
      (mul_ne_zero hr_ne hx_norm_ne)
    refine hjtp.congr fun m ↦ ?_
    have hm_sq : m ^ 2 = 2 * (m * (m - 1) / 2) + m := by
      have h2 := Int.mul_ediv_cancel' (Int.even_mul_pred_self m).two_dvd
      linarith
    simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg q), abs_of_nonneg hr_nonneg, abs_of_nonneg (norm_nonneg (x l))]
    rw [hm_sq, zpow_add₀ hr_ne, zpow_mul, zpow_ofNat, hr_sq, mul_zpow]
    ring
  have hpi := summable_pi_mul_of_nonneg a (fun l m ↦ r ^ (m ^ 2) * ‖x l‖ ^ m)
    (fun l m ↦ mul_nonneg (zpow_nonneg hr_nonneg _) (zpow_nonneg (norm_nonneg _) _)) h1d
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hpi
  rw [norm_mul, norm_zpow, norm_prod]
  simp only [norm_zpow, Finset.prod_mul_distrib]
  have hq_pow : ‖q‖ ^ thetaAQuad a n ≤ ∏ l : Fin a, r ^ ((n l) ^ 2) := by
    rw [← hr_sq, ← zpow_ofNat r 2, ← zpow_mul]
    have hprod_eq : (∏ l : Fin a, r ^ ((n l) ^ 2)) = r ^ (∑ l : Fin a, (n l) ^ 2) := by
      by_cases hr0 : r = 0
      · rw [hr0, zero_pow two_ne_zero] at hr_sq
        exact absurd hr_sq.symm (norm_ne_zero_iff.mpr hq0)
      · exact Finset.prod_zpow_eq_zpow_sum_of_isUnit Finset.univ (Ne.isUnit hr0) _
    rw [hprod_eq]
    exact zpow_le_zpow_right_of_le_one₀ (lt_of_le_of_ne hr_nonneg (fun h ↦ by
      rw [← h, zero_pow two_ne_zero] at hr_sq; exact hq0 (norm_eq_zero.mp hr_sq.symm)))
      hr_lt.le (sum_sq_le_two_mul_thetaAQuad a n)
  exact mul_le_mul_of_nonneg_right hq_pow
    (Finset.prod_nonneg fun l _ ↦ zpow_nonneg (norm_nonneg _) _)

end ThetaA

/-! ### 2. Product Splitting Lemma (Equation (3.1)) -/

section ProductSplitting

/-- Base-power product splitting for bilateral $q$-Pochhammer products: for $a \ge 1$,
$\lVert q \rVert < 1$, $(z; q^a)_\infty \ne 0$, and $(q^a / z; q^a)_\infty \ne 0$,
$\frac{(z, q/z; q)_\infty}{(z, q^a/z; q^a)_\infty} =
\prod_{l=1}^{a-1} (z q^l, q^{a-l}/z; q^a)_\infty$. -/
theorem qPochhammerInf_div_base_pow {z q : ℂ} (hq : ‖q‖ < 1) {a : ℕ} (ha : 0 < a)
    (hz_ne : qPochhammerInf z (q ^ a) ≠ 0) (hqz_ne : qPochhammerInf (q ^ a / z) (q ^ a) ≠ 0) :
    (qPochhammerInf z q * qPochhammerInf (q / z) q) /
        (qPochhammerInf z (q ^ a) * qPochhammerInf (q ^ a / z) (q ^ a)) =
      ∏ l ∈ Finset.Ico 1 a,
        (qPochhammerInf (z * q ^ l) (q ^ a) * qPochhammerInf (q ^ (a - l) / z) (q ^ a)) := by
  obtain ⟨b, ha_eq⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  rw [Nat.succ_eq_add_one] at ha_eq
  subst ha_eq
  have hz_split : qPochhammerInf z q =
      qPochhammerInf z (q ^ (b + 1)) *
        ∏ l ∈ Finset.Ico 1 (b + 1), qPochhammerInf (z * q ^ l) (q ^ (b + 1)) := by
    rw [PaperLib.QCalculus.qPochhammerInf_eq_prod_range z hq (b + 1) (Nat.succ_pos b),
      Finset.prod_range_succ', pow_zero, mul_one, mul_comm]
    congr 1
    refine Finset.prod_bij (fun (l : ℕ) _ ↦ l + 1) ?_ ?_ ?_ ?_
    · intro l hl; rw [Finset.mem_range] at hl; rw [Finset.mem_Ico]; omega
    · intro l₁ _ l₂ _ h; omega
    · intro m hm; rw [Finset.mem_Ico] at hm
      exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro l _; rfl
  have hqz_split : qPochhammerInf (q / z) q =
      qPochhammerInf (q ^ (b + 1) / z) (q ^ (b + 1)) *
        ∏ l ∈ Finset.Ico 1 (b + 1), qPochhammerInf (q ^ ((b + 1) - l) / z) (q ^ (b + 1)) := by
    rw [PaperLib.QCalculus.qPochhammerInf_eq_prod_range (q / z) hq (b + 1) (Nat.succ_pos b),
      ← Finset.prod_range_reflect
        (fun l ↦ qPochhammerInf ((q / z) * q ^ l) (q ^ (b + 1))) (b + 1),
      Finset.prod_range_succ', Nat.sub_zero, Nat.add_sub_cancel, mul_comm]
    congr 1
    · congr 1; rw [div_mul_eq_mul_div, ← pow_succ']
    · refine Finset.prod_bij (fun (l : ℕ) _ ↦ l + 1) ?_ ?_ ?_ ?_
      · intro l hl; rw [Finset.mem_range] at hl; rw [Finset.mem_Ico]; omega
      · intro l₁ _ l₂ _ h; omega
      · intro m hm; rw [Finset.mem_Ico] at hm
        exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro l hl
        rw [Finset.mem_range] at hl
        congr 1
        rw [div_mul_eq_mul_div, mul_comm q, ← pow_succ]
        congr 2; omega
  rw [hz_split, hqz_split, Finset.prod_mul_distrib]
  have hden : qPochhammerInf z (q ^ (b + 1)) * qPochhammerInf (q ^ (b + 1) / z) (q ^ (b + 1)) ≠ 0 :=
    mul_ne_zero hz_ne hqz_ne
  rw [div_eq_iff hden]
  ring

end ProductSplitting

/-! ### 3. Circle Contour Integration and Constant-Term Extraction (Section 2.1) -/

section CircleIntegral

/-- Parametrization $z(\theta) = r e^{2\pi i \theta}$ ($\theta \in [0, 1]$) of the positively
oriented circle of radius $r > 0$ centered at the origin. -/
@[expose] noncomputable def circleParam (r : ℝ) (θ : ℝ) : ℂ :=
  (r : ℂ) * cexp (2 * π * I * (θ : ℂ))

/-- Nonvanishing of `circleParam r θ` for $r > 0$. -/
lemma circleParam_ne_zero {r : ℝ} (hr : 0 < r) (θ : ℝ) : circleParam r θ ≠ 0 :=
  mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)

/-- Norm of `circleParam r θ` equals $r$ for $r > 0$. -/
lemma norm_circleParam {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖circleParam r θ‖ = r := by
  dsimp only [circleParam]
  have hre : (2 * (π : ℂ) * I * (θ : ℂ)).re = 0 := by simp
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Complex.norm_exp, hre,
    Real.exp_zero, mul_one]

/-- Orthogonality of Fourier modes on $[0, 1]$:
$\int_0^1 (r e^{2\pi i \theta})^n\, d\theta = [n = 0]$. -/
theorem integral_circleParam_zpow (r : ℝ) (n : ℤ) :
    (∫ θ in (0 : ℝ)..(1 : ℝ), (circleParam r θ) ^ n) = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn; simp
  · have hfn : ∀ θ : ℝ, (circleParam r θ) ^ n =
        (r : ℂ) ^ n * cexp (2 * π * I * (n : ℂ) * (θ : ℂ)) := fun θ ↦ by
      dsimp only [circleParam]
      rw [mul_zpow, ← Complex.exp_int_mul]
      congr 2; ring
    simp_rw [hfn]
    have hc_ne : (2 * (π : ℂ) * I * (n : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
      · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Int.cast_ne_zero.mpr hn
    let F : ℝ → ℂ := fun θ ↦
      ((r : ℂ) ^ n / (2 * π * I * (n : ℂ))) * cexp (2 * π * I * (n : ℂ) * (θ : ℂ))
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (1 : ℝ),
        HasDerivAt F ((r : ℂ) ^ n * cexp (2 * π * I * (n : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * (π : ℂ) * I * (n : ℂ) * (t : ℂ))
          (2 * (π : ℂ) * I * (n : ℂ)) θ := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (2 * (π : ℂ) * I * (n : ℂ))
      have hexp := (Complex.hasDerivAt_exp (2 * (π : ℂ) * I * (n : ℂ) * (θ : ℂ))).comp θ hlin
      have hmul := hexp.const_mul ((r : ℂ) ^ n / (2 * (π : ℂ) * I * (n : ℂ)))
      have hval : ((r : ℂ) ^ n / (2 * (π : ℂ) * I * (n : ℂ))) *
          (cexp (2 * (π : ℂ) * I * (n : ℂ) * (θ : ℂ)) * (2 * (π : ℂ) * I * (n : ℂ))) =
          (r : ℂ) ^ n * cexp (2 * (π : ℂ) * I * (n : ℂ) * (θ : ℂ)) := by
        field_simp [hc_ne]
      rwa [hval] at hmul
    rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by continuity) 0 1)]
    dsimp only [F]
    have hexp1 : cexp (2 * (π : ℂ) * I * (n : ℂ)) = 1 := by
      have harg : 2 * (π : ℂ) * I * (n : ℂ) = (n : ℂ) * (2 * π * I) := by ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [hexp1]
    ring

/-- Constant-term extraction along the circle $\lvert z \rvert = r > 0$: for any
absolutely convergent Laurent series $\sum_{i \in \iota} a_i z^{k_i}$ on $\lvert z \rvert = r$,
$\int_0^1 \left(\sum_{i \in \iota} a_i (r e^{2\pi i \theta})^{k_i}\right) d\theta =
\sum_{i \in \iota,\, k_i = 0} a_i$. -/
theorem integral_tsum_circle {ι : Type*} [Countable ι] (a : ι → ℂ) (k : ι → ℤ)
    {r : ℝ} (hr : 0 < r) (hsum : Summable fun i : ι ↦ ‖a i‖ * r ^ (k i)) :
    (∫ θ in (0 : ℝ)..(1 : ℝ), ∑' i : ι, a i * (circleParam r θ) ^ (k i)) =
      ∑' i : ι, if k i = 0 then a i else 0 := by
  have hbound : ∀ (i : ι) (θ : ℝ),
      ‖a i * (circleParam r θ) ^ (k i)‖ ≤ ‖a i‖ * r ^ (k i) := fun i θ ↦ by
    rw [norm_mul, norm_zpow, norm_circleParam hr θ]
  have hterm_sum : ∀ θ : ℝ, Summable fun i : ι ↦ a i * (circleParam r θ) ^ (k i) := fun θ ↦
    Summable.of_norm_bounded hsum (fun i ↦ hbound i θ)
  have hcomm := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := (1 : ℝ))
    (fun i _ ↦ ‖a i‖ * r ^ (k i))
    (fun i ↦ Continuous.aestronglyMeasurable (by
      have hc : Continuous fun θ : ℝ ↦ circleParam r θ := by
        dsimp only [circleParam]; continuity
      exact continuous_const.mul
        (hc.zpow₀ _ fun θ ↦ Or.inl (circleParam_ne_zero hr θ))))
    (fun i ↦ ae_of_all _ fun θ _ ↦ hbound i θ)
    (ae_of_all _ fun _ _ ↦ hsum)
    intervalIntegrable_const
    (ae_of_all _ fun θ _ ↦ (hterm_sum θ).hasSum)
  rw [← hcomm.tsum_eq]
  refine tsum_congr fun i ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_circleParam_zpow r (k i)]
  split_ifs <;> ring

end CircleIntegral

end Papers.arxiv_2510_17209

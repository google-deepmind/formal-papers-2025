module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Pérez-Díaz, Li-Yong Shen, Xin-Yu Wang,
   R. Magdalena-Benedicto, "Infinity Branches and Asymptotic Analysis of Algebraic Space Curves:
   New Techniques and Applications", arXiv:2503.03390v1, https://arxiv.org/abs/2503.03390v1.
   Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.MvPolynomial.Dehomogenization

import Mathlib.RingTheory.PowerSeries.Inverse
import Papers.arxiv_2503_03390.Defs

/-!
# Triangular Algebraic Core for Implicit Space Asymptote Computation

This module develops the polynomial-reversal and formal power-series algebraic core for
Subsection 3.2 (*New efficient method for the computation of asymptotes*) of
Sonia Pérez-Díaz, Li-Yong Shen, Xin-Yu Wang, and R. Magdalena-Benedicto (*Infinity Branches and
Asymptotic Analysis of Algebraic Space Curves: New Techniques and Applications*,
`arXiv:2503.03390`).

Given homogeneous polynomials `H₂` of degree `d₂` and `H₁` of degree `d₂ + 1` in `(x₁, x₂, x₄)`,
we define `liftHomogPoly H₁ H₂ = x₃ H₂(x₁, x₂, x₄) - H₁(x₁, x₂, x₄)` and establish an exact
coefficient reversal identity connecting `triangularPoly H₁ H₂ k n m a b` to the formal power
series `PowerSeries.mk bTrunc * h2Series H₂ k aTrunc - h1Series H₁ k aTrunc`.

## Main declarations

* `liftHomogPoly`, `isHomogeneous_liftHomogPoly`, `truncPolyX2`, `truncPolyX3`,
  `triangularPoly`, `triangularPoly_eq`, `h2Series`, `h1Series`.
* `coeff_triangularPoly_eq_zero_of_gt`, `natDegree_triangularPoly_le`,
  `coeff_triangularPoly_eq_powerSeries`, `coeff_h2Series_congr`, `coeff_h1Series_congr`,
  `coeff_h2Series_trunc`, `coeff_h1Series_trunc`.
* `lambdaCoeff`, `rhoLead`, `rhoRhs`, `rhoLead_congr`, `rhoRhs_congr`.
* `lemma_L_final_extended`, `lemma_L_final`, `existsUnique_powerSeries_quotient`,
  `forall_lambdaCoeff_eq_zero_iff`, `triangular_solution_eq_powerSeries_coeff`,
  `existsUnique_triangular_solution`.
* `remark_R_final_rational_numerator`, `remark_R_final_lambda0_invariant`,
  `remark_R_infpoint3_b0_iff`.

## Source correspondence

From `SpacialCurves-Method.tex` (`arXiv:2503.03390`):
* Lemma 1: `lemma_L_final` and its `m`-parameter generalization `lemma_L_final_extended`.
* Remark 5: `remark_R_final_rational_numerator`, `remark_R_final_lambda0_invariant`.
* Remark 6 item 2: `remark_R_infpoint3_b0_iff`.
* Corollary 2 algebraic triangular core: `existsUnique_triangular_solution`,
  `triangular_solution_eq_powerSeries_coeff`, `forall_lambdaCoeff_eq_zero_iff`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2503_03390

/-! ### Homogeneous Lift Polynomial and Truncated Substitutions -/

/-- Homogeneous degree-`(d₂ + 1)` lift polynomial
`F₃(x₁, x₂, x₃, x₄) = x₃ H₂(x₁, x₂, x₄) - H₁(x₁, x₂, x₄)` in `ℂ[x₁, x₂, x₃, x₄]`. -/
@[nolint defsWithUnderscore]
noncomputable def liftHomogPoly (H₁ H₂ : MvPolynomial (Fin 3) ℂ) : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 2 * MvPolynomial.rename ![0, 1, 3] H₂ - MvPolynomial.rename ![0, 1, 3] H₁

theorem liftHomogPoly_def (H₁ H₂ : MvPolynomial (Fin 3) ℂ) :
    liftHomogPoly H₁ H₂ =
      MvPolynomial.X 2 * MvPolynomial.rename ![0, 1, 3] H₂ - MvPolynomial.rename ![0, 1, 3] H₁ := by
  rw [liftHomogPoly]

/-- If `H₂` is homogeneous of degree `d₂` and `H₁` is homogeneous of degree `d₂ + 1`, then
`liftHomogPoly H₁ H₂` is homogeneous of degree `d₂ + 1`. -/
theorem isHomogeneous_liftHomogPoly {H₁ H₂ : MvPolynomial (Fin 3) ℂ} {d₂ : ℕ}
    (hH₁ : H₁.IsHomogeneous (d₂ + 1)) (hH₂ : H₂.IsHomogeneous d₂) :
    (liftHomogPoly H₁ H₂).IsHomogeneous (d₂ + 1) := by
  rw [liftHomogPoly_def]
  have hX : (MvPolynomial.X (2 : Fin 4) : MvPolynomial (Fin 4) ℂ).IsHomogeneous 1 :=
    MvPolynomial.isHomogeneous_X ℂ 2
  have hmul :
      (MvPolynomial.X (2 : Fin 4) * MvPolynomial.rename ![0, 1, 3] H₂).IsHomogeneous (d₂ + 1) := by
    rw [Nat.add_comm]
    exact hX.mul (hH₂.rename_isHomogeneous (f := ![0, 1, 3]))
  exact hmul.sub (hH₁.rename_isHomogeneous (f := ![0, 1, 3]))

/-- Homogenized truncation polynomial `∑_{j=0}^{n+k} a_j t^{n+k-j}` for the `x₂`-coordinate. -/
@[nolint defsWithUnderscore]
noncomputable def truncPolyX2 (k n : ℕ) (a : ℕ → ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (n + k + 1), Polynomial.C (a j) * Polynomial.X ^ (n + k - j)

theorem truncPolyX2_def (k n : ℕ) (a : ℕ → ℂ) :
    truncPolyX2 k n a =
      ∑ j ∈ Finset.range (n + k + 1), Polynomial.C (a j) * Polynomial.X ^ (n + k - j) := by
  rw [truncPolyX2]

/-- Homogenized truncation polynomial `∑_{i=0}^{k+m} b_i t^{k+m-i}` for the `x₃`-coordinate. -/
@[nolint defsWithUnderscore]
noncomputable def truncPolyX3 (k m : ℕ) (b : ℕ → ℂ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (k + m + 1), Polynomial.C (b i) * Polynomial.X ^ (k + m - i)

theorem truncPolyX3_def (k m : ℕ) (b : ℕ → ℂ) :
    truncPolyX3 k m b =
      ∑ i ∈ Finset.range (k + m + 1), Polynomial.C (b i) * Polynomial.X ^ (k + m - i) := by
  rw [truncPolyX3]

/-- Univariate polynomial substitution
`F₃(t^{n+k}, ∑_{j=0}^{n+k} a_j t^{n+k-j}, t^{n-m} ∑_{i=0}^{k+m} b_i t^{k+m-i}, t^n)`
underlying Lemma 1 (`m = 0`) and Corollary 2 (general `m ≤ n`). -/
@[nolint defsWithUnderscore]
noncomputable def triangularPoly (H₁ H₂ : MvPolynomial (Fin 3) ℂ) (k n m : ℕ)
    (a b : ℕ → ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval
    ![Polynomial.X ^ (n + k), truncPolyX2 k n a,
      Polynomial.X ^ (n - m) * truncPolyX3 k m b, Polynomial.X ^ n]
    (liftHomogPoly H₁ H₂)

theorem triangularPoly_def (H₁ H₂ : MvPolynomial (Fin 3) ℂ) (k n m : ℕ) (a b : ℕ → ℂ) :
    triangularPoly H₁ H₂ k n m a b =
      MvPolynomial.aeval
        ![Polynomial.X ^ (n + k), truncPolyX2 k n a,
          Polynomial.X ^ (n - m) * truncPolyX3 k m b, Polynomial.X ^ n]
        (liftHomogPoly H₁ H₂) := by
  rw [triangularPoly]

/-- Explicit expansion of `triangularPoly` in terms of `H₂` and `H₁`. -/
theorem triangularPoly_eq (H₁ H₂ : MvPolynomial (Fin 3) ℂ) (k n m : ℕ) (a b : ℕ → ℂ) :
    triangularPoly H₁ H₂ k n m a b =
      Polynomial.X ^ (n - m) * truncPolyX3 k m b *
        MvPolynomial.aeval ![Polynomial.X ^ (n + k), truncPolyX2 k n a, Polynomial.X ^ n] H₂ -
      MvPolynomial.aeval ![Polynomial.X ^ (n + k), truncPolyX2 k n a, Polynomial.X ^ n] H₁ := by
  rw [triangularPoly_def, liftHomogPoly_def, map_sub, map_mul, MvPolynomial.aeval_X,
    MvPolynomial.aeval_rename, MvPolynomial.aeval_rename]
  have hcomp :
      (![Polynomial.X ^ (n + k), truncPolyX2 k n a,
          Polynomial.X ^ (n - m) * truncPolyX3 k m b, Polynomial.X ^ n] : Fin 4 → Polynomial ℂ) ∘
        ![0, 1, 3] =
      ![Polynomial.X ^ (n + k), truncPolyX2 k n a, Polynomial.X ^ n] := by
    funext i; fin_cases i <;> rfl
  rw [hcomp]; rfl

/-- Formal power series `H₂(1, ∑_{j ≥ 0} a_j w^j, w^k)` in `ℂ⟦w⟧`. -/
@[nolint defsWithUnderscore]
noncomputable def h2Series (H₂ : MvPolynomial (Fin 3) ℂ) (k : ℕ) (a : ℕ → ℂ) : PowerSeries ℂ :=
  MvPolynomial.aeval ![1, PowerSeries.mk a, PowerSeries.X ^ k] H₂

theorem h2Series_def (H₂ : MvPolynomial (Fin 3) ℂ) (k : ℕ) (a : ℕ → ℂ) :
    h2Series H₂ k a = MvPolynomial.aeval ![1, PowerSeries.mk a, PowerSeries.X ^ k] H₂ := by
  rw [h2Series]

/-- Formal power series `H₁(1, ∑_{j ≥ 0} a_j w^j, w^k)` in `ℂ⟦w⟧`. -/
@[nolint defsWithUnderscore]
noncomputable def h1Series (H₁ : MvPolynomial (Fin 3) ℂ) (k : ℕ) (a : ℕ → ℂ) : PowerSeries ℂ :=
  MvPolynomial.aeval ![1, PowerSeries.mk a, PowerSeries.X ^ k] H₁

theorem h1Series_def (H₁ : MvPolynomial (Fin 3) ℂ) (k : ℕ) (a : ℕ → ℂ) :
    h1Series H₁ k a = MvPolynomial.aeval ![1, PowerSeries.mk a, PowerSeries.X ^ k] H₁ := by
  rw [h1Series]

/-! ### Exact Polynomial Reversal and Truncation Stabilization -/

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  simp

private lemma eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (t : ℂ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t := by
  change Polynomial.evalRingHom t (∑ i ∈ s, f i) = ∑ i ∈ s, Polynomial.evalRingHom t (f i)
  exact map_sum (Polynomial.evalRingHom t) f s

private lemma algHom_aeval {σ A B : Type*} [CommSemiring A] [CommSemiring B]
    [Algebra ℂ A] [Algebra ℂ B] (φ : A →ₐ[ℂ] B) (w : σ → A) (p : MvPolynomial σ ℂ) :
    φ (MvPolynomial.aeval w p) = MvPolynomial.aeval (φ ∘ w) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p i ihp => simp [ihp]

private noncomputable def revPoly (N : ℕ) (p : Polynomial ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (N + 1), Polynomial.C (p.coeff j) * Polynomial.X ^ (N - j)

private lemma coeff_revPoly (N : ℕ) (p : Polynomial ℂ) (d : ℕ) :
    (revPoly N p).coeff d = if d ≤ N then p.coeff (N - d) else 0 := by
  rw [revPoly, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hd
  · rw [Finset.sum_eq_single (N - d)]
    · simp [Nat.sub_sub_self hd]
    · intro j hj hne
      have hle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hneq : d ≠ N - j := by omega
      simp [hneq]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hneq : d ≠ N - j := by omega
    simp [hneq]

private lemma coeff_revPoly_sub (N : ℕ) (p : Polynomial ℂ) {s : ℕ} (hs : s ≤ N) :
    (revPoly N p).coeff (N - s) = p.coeff s := by
  rw [coeff_revPoly, ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.sub_le N s) h), Nat.sub_sub_self hs]

private lemma coeff_revPoly_of_gt (N : ℕ) (p : Polynomial ℂ) {d : ℕ} (hd : N < d) :
    (revPoly N p).coeff d = 0 := by
  rw [coeff_revPoly, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hd))]

private lemma revPoly_sum {ι : Type*} (s : Finset ι) (N : ℕ) (f : ι → Polynomial ℂ) :
    revPoly N (∑ i ∈ s, f i) = ∑ i ∈ s, revPoly N (f i) := by
  ext d
  rw [coeff_revPoly, coeff_finset_sum, coeff_finset_sum]
  split_ifs with hd
  · simp [coeff_revPoly, hd]
  · simp [coeff_revPoly, hd]

private lemma revPoly_C_mul (N : ℕ) (c : ℂ) (p : Polynomial ℂ) :
    revPoly N (Polynomial.C c * p) = Polynomial.C c * revPoly N p := by
  ext d
  simp only [Polynomial.coeff_C_mul, coeff_revPoly, mul_ite, mul_zero]

private lemma coeff_mul_eq_zero_of_gt {N₁ N₂ : ℕ} {p₁ p₂ : Polynomial ℂ}
    (hp₁ : ∀ r > N₁, p₁.coeff r = 0) (hp₂ : ∀ r > N₂, p₂.coeff r = 0) :
    ∀ r > N₁ + N₂, (p₁ * p₂).coeff r = 0 := by
  intro r hr
  rw [Polynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hsum : x.1 + x.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases h1 : N₁ < x.1
  · simp [hp₁ x.1 h1]
  · simp [hp₂ x.2 (by omega)]

private lemma revPoly_mul {N₁ N₂ : ℕ} {p₁ p₂ : Polynomial ℂ}
    (hp₁ : ∀ r > N₁, p₁.coeff r = 0) (hp₂ : ∀ r > N₂, p₂.coeff r = 0) :
    revPoly (N₁ + N₂) (p₁ * p₂) = revPoly N₁ p₁ * revPoly N₂ p₂ := by
  ext d
  by_cases hd : d ≤ N₁ + N₂
  · rw [coeff_revPoly, ite_eq_left_iff.mpr (fun h ↦ absurd hd h),
      Polynomial.coeff_mul, Polynomial.coeff_mul]
    set s := N₁ + N₂ - d
    have hL :
        ∑ x ∈ Finset.HasAntidiagonal.antidiagonal s, p₁.coeff x.1 * p₂.coeff x.2 =
          ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal s).filter (fun x ↦ x.1 ≤ N₁ ∧ x.2 ≤ N₂),
            p₁.coeff x.1 * p₂.coeff x.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot ↦ ?_
      simp only [Finset.mem_filter, hx, true_and, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · simp [hp₁ x.1 h1]
      · simp [hp₂ x.2 h2]
    have hR :
        ∑ y ∈ Finset.HasAntidiagonal.antidiagonal d,
            (revPoly N₁ p₁).coeff y.1 * (revPoly N₂ p₂).coeff y.2 =
          ∑ y ∈ (Finset.HasAntidiagonal.antidiagonal d).filter (fun y ↦ y.1 ≤ N₁ ∧ y.2 ≤ N₂),
            (revPoly N₁ p₁).coeff y.1 * (revPoly N₂ p₂).coeff y.2 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun y hy hnot ↦ ?_
      simp only [Finset.mem_filter, hy, true_and, not_and_or, not_le] at hnot
      rcases hnot with h1 | h2
      · simp [coeff_revPoly_of_gt N₁ p₁ h1]
      · simp [coeff_revPoly_of_gt N₂ p₂ h2]
    rw [hL, hR]
    refine Finset.sum_bij (fun x _ ↦ (N₁ - x.1, N₂ - x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx ⊢
      omega
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx₁ hx₂
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext (by omega) (by omega)
    · intro y hy
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hy
      refine ⟨(N₁ - y.1, N₂ - y.2), ?_, Prod.ext (by omega) (by omega)⟩
      simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    · intro x hx
      simp only [Finset.mem_filter] at hx
      rw [coeff_revPoly_sub N₁ p₁ hx.2.1, coeff_revPoly_sub N₂ p₂ hx.2.2]
  · rw [coeff_revPoly, ite_eq_right_iff.mpr (fun h ↦ absurd h hd)]
    symm
    exact coeff_mul_eq_zero_of_gt
      (fun r hr ↦ coeff_revPoly_of_gt N₁ p₁ hr)
      (fun r hr ↦ coeff_revPoly_of_gt N₂ p₂ hr) d (not_le.mp hd)

private lemma revPoly_pow_and_deg {N : ℕ} {p : Polynomial ℂ}
    (hp : ∀ r > N, p.coeff r = 0) (e : ℕ) :
    (∀ r > N * e, (p ^ e).coeff r = 0) ∧ revPoly (N * e) (p ^ e) = (revPoly N p) ^ e := by
  induction e with
  | zero =>
    refine ⟨fun r hr ↦ ?_, by simp [revPoly]⟩
    rw [pow_zero, Polynomial.coeff_one, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  | succ e ih =>
    rw [pow_succ, pow_succ, Nat.mul_succ]
    exact ⟨coeff_mul_eq_zero_of_gt ih.1 hp, by rw [revPoly_mul ih.1 hp, ih.2]⟩

private lemma revPoly_monomial_prod {σ : Type*} {L : ℕ} {w : σ → Polynomial ℂ}
    (hw : ∀ i, ∀ r > L, (w i).coeff r = 0) (s : σ →₀ ℕ) :
    (∀ r > L * s.sum (fun _ e ↦ e), (s.prod fun i e ↦ w i ^ e).coeff r = 0) ∧
      revPoly (L * s.sum (fun _ e ↦ e)) (s.prod fun i e ↦ w i ^ e) =
        s.prod fun i e ↦ revPoly L (w i) ^ e := by
  induction s using Finsupp.induction with
  | zero =>
    refine ⟨fun r hr ↦ ?_, by simp [revPoly]⟩
    simp only [Finsupp.sum_zero_index, mul_zero, Finsupp.prod_zero_index] at hr ⊢
    rw [Polynomial.coeff_one, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  | single_add i e s hi he ih =>
    have hsum : (Finsupp.single i e + s).sum (fun _ k ↦ k) = e + s.sum (fun _ k ↦ k) := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    have hprod : ∀ f : σ → Polynomial ℂ,
        (Finsupp.single i e + s).prod (fun j k ↦ f j ^ k) =
          f i ^ e * s.prod (fun j k ↦ f j ^ k) := fun f ↦ by
      rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
        Finsupp.prod_single_index (h := fun j k ↦ f j ^ k) (pow_zero _)]
    have hpow := revPoly_pow_and_deg (hw i) e
    rw [hsum, mul_add, hprod w, hprod (fun j ↦ revPoly L (w j))]
    exact ⟨coeff_mul_eq_zero_of_gt hpow.1 ih.1, by rw [revPoly_mul hpow.1 ih.1, hpow.2, ih.2]⟩

private lemma revPoly_aeval_homogeneous {σ : Type*} {F : MvPolynomial σ ℂ} {D L : ℕ}
    (hF : F.IsHomogeneous D) (w : σ → Polynomial ℂ)
    (hw : ∀ i, ∀ r > L, (w i).coeff r = 0) :
    revPoly (L * D) (MvPolynomial.aeval w F) = MvPolynomial.aeval (fun i ↦ revPoly L (w i)) F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, revPoly_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hdeg : s.sum (fun _ e ↦ e) = D := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hF (MvPolynomial.mem_support_iff.mp hs)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial,
    Polynomial.algebraMap_eq, revPoly_C_mul, ← hdeg, (revPoly_monomial_prod hw s).2]

private noncomputable def truncPolyForward (N : ℕ) (c : ℕ → ℂ) : Polynomial ℂ :=
  ∑ j ∈ Finset.range (N + 1), Polynomial.C (c j) * Polynomial.X ^ j

private lemma coeff_truncPolyForward (N : ℕ) (c : ℕ → ℂ) (r : ℕ) :
    (truncPolyForward N c).coeff r = if r ≤ N then c r else 0 := by
  rw [truncPolyForward, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hr
  · rw [Finset.sum_eq_single r]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)) hnot
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hneq : r ≠ j := by omega
    simp [hneq]

private lemma coe_truncPolyForward (N : ℕ) (c : ℕ → ℂ) :
    (truncPolyForward N c : PowerSeries ℂ) = PowerSeries.mk (fun j ↦ if j ≤ N then c j else 0) := by
  ext r; rw [Polynomial.coeff_coe, coeff_truncPolyForward, PowerSeries.coeff_mk]

private lemma revPoly_X_pow {N k : ℕ} (hk : k ≤ N) :
    revPoly N (Polynomial.X ^ k : Polynomial ℂ) = Polynomial.X ^ (N - k) := by
  ext d
  rw [coeff_revPoly, Polynomial.coeff_X_pow, Polynomial.coeff_X_pow]
  split_ifs <;> first | rfl | omega

private lemma triangularPoly_eq_revPoly {H₁ H₂ : MvPolynomial (Fin 3) ℂ} {d₂ k n m : ℕ}
    (hH₁ : H₁.IsHomogeneous (d₂ + 1)) (hH₂ : H₂.IsHomogeneous d₂) (hm : m ≤ n)
    (a b : ℕ → ℂ) :
    triangularPoly H₁ H₂ k n m a b =
      revPoly ((n + k) * (d₂ + 1))
        (MvPolynomial.aeval
          ![1, truncPolyForward (n + k) a, truncPolyForward (k + m) b, Polynomial.X ^ k]
          (liftHomogPoly H₁ H₂)) := by
  let w : Fin 4 → Polynomial ℂ :=
    ![1, truncPolyForward (n + k) a, truncPolyForward (k + m) b, Polynomial.X ^ k]
  have hw : ∀ i : Fin 4, ∀ r > n + k, (w i).coeff r = 0 := by
    intro i r hr
    fin_cases i
    · change (1 : Polynomial ℂ).coeff r = 0
      rw [Polynomial.coeff_one, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    · change (truncPolyForward (n + k) a).coeff r = 0
      rw [coeff_truncPolyForward, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    · change (truncPolyForward (k + m) b).coeff r = 0
      rw [coeff_truncPolyForward, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    · change (Polynomial.X ^ k : Polynomial ℂ).coeff r = 0
      rw [Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h ↦ by omega)]
  have hrev := revPoly_aeval_homogeneous (isHomogeneous_liftHomogPoly hH₁ hH₂) w hw
  have htuple :
      (fun i : Fin 4 ↦ revPoly (n + k) (w i)) =
        ![Polynomial.X ^ (n + k), truncPolyX2 k n a,
          Polynomial.X ^ (n - m) * truncPolyX3 k m b, Polynomial.X ^ n] := by
    funext i
    fin_cases i
    · simpa [w] using revPoly_X_pow (N := n + k) (k := 0) (Nat.zero_le _)
    · change revPoly (n + k) (truncPolyForward (n + k) a) = truncPolyX2 k n a
      rw [revPoly, truncPolyX2_def]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hle : j ≤ n + k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [coeff_truncPolyForward, ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
    · change revPoly (n + k) (truncPolyForward (k + m) b) =
        Polynomial.X ^ (n - m) * truncPolyX3 k m b
      rw [revPoly, truncPolyX3_def, Finset.mul_sum,
        ← Finset.sum_subset (Finset.range_mono (by omega : k + m + 1 ≤ n + k + 1))]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hle : i ≤ k + m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [coeff_truncPolyForward, ite_eq_left_iff.mpr (fun h ↦ absurd hle h),
          show n + k - i = (n - m) + (k + m - i) by omega, pow_add]
        ring
      · intro i _ hnot
        simp only [Finset.mem_range] at hnot
        rw [coeff_truncPolyForward, ite_eq_right_iff.mpr (fun h ↦ by omega), map_zero, zero_mul]
    · simpa [w, Nat.add_sub_cancel] using revPoly_X_pow (Nat.le_add_left k n)
  rw [triangularPoly_def, ← htuple, hrev]

/-- Every coefficient of `triangularPoly` above degree `(n + k) * (d₂ + 1)` vanishes. -/
theorem coeff_triangularPoly_eq_zero_of_gt {H₁ H₂ : MvPolynomial (Fin 3) ℂ} {d₂ k n m : ℕ}
    (hH₁ : H₁.IsHomogeneous (d₂ + 1)) (hH₂ : H₂.IsHomogeneous d₂) (hm : m ≤ n)
    (a b : ℕ → ℂ) {d : ℕ} (hd : (n + k) * (d₂ + 1) < d) :
    (triangularPoly H₁ H₂ k n m a b).coeff d = 0 := by
  rw [triangularPoly_eq_revPoly hH₁ hH₂ hm a b]
  exact coeff_revPoly_of_gt _ _ hd

/-- The natural degree of `triangularPoly` is at most `(n + k) * (d₂ + 1)`. -/
theorem natDegree_triangularPoly_le {H₁ H₂ : MvPolynomial (Fin 3) ℂ} {d₂ k n m : ℕ}
    (hH₁ : H₁.IsHomogeneous (d₂ + 1)) (hH₂ : H₂.IsHomogeneous d₂) (hm : m ≤ n)
    (a b : ℕ → ℂ) :
    (triangularPoly H₁ H₂ k n m a b).natDegree ≤ (n + k) * (d₂ + 1) :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hd ↦
    coeff_triangularPoly_eq_zero_of_gt hH₁ hH₂ hm a b hd

/-- Exact reversal and truncation identity: for every `s ≤ (n + k) * (d₂ + 1)`, the
`((n + k) * (d₂ + 1) - s)`-th coefficient of `triangularPoly` equals the `s`-th coefficient of
`PowerSeries.mk bTrunc * h2Series H₂ k aTrunc - h1Series H₁ k aTrunc`. -/
theorem coeff_triangularPoly_eq_powerSeries {H₁ H₂ : MvPolynomial (Fin 3) ℂ} {d₂ k n m s : ℕ}
    (hH₁ : H₁.IsHomogeneous (d₂ + 1)) (hH₂ : H₂.IsHomogeneous d₂) (hm : m ≤ n)
    (a b : ℕ → ℂ) (hs : s ≤ (n + k) * (d₂ + 1)) :
    (triangularPoly H₁ H₂ k n m a b).coeff ((n + k) * (d₂ + 1) - s) =
      PowerSeries.coeff s
        (PowerSeries.mk (fun i ↦ if i ≤ k + m then b i else 0) *
            h2Series H₂ k (fun j ↦ if j ≤ n + k then a j else 0) -
          h1Series H₁ k (fun j ↦ if j ≤ n + k then a j else 0)) := by
  rw [triangularPoly_eq_revPoly hH₁ hH₂ hm a b, coeff_revPoly_sub _ _ hs, ← Polynomial.coeff_coe]
  let φ : Polynomial ℂ →ₐ[ℂ] PowerSeries ℂ := Polynomial.coeToPowerSeries.algHom ℂ
  have hcoe : ∀ p : Polynomial ℂ, (p : PowerSeries ℂ) = φ p := fun p ↦ by
    simp [φ, Polynomial.coeToPowerSeries.algHom_apply]
  rw [hcoe, algHom_aeval]
  have hvec :
      φ ∘ (![1, truncPolyForward (n + k) a, truncPolyForward (k + m) b, Polynomial.X ^ k] :
        Fin 4 → Polynomial ℂ) =
      ![1, PowerSeries.mk (fun j ↦ if j ≤ n + k then a j else 0),
        PowerSeries.mk (fun i ↦ if i ≤ k + m then b i else 0), PowerSeries.X ^ k] := by
    funext i
    fin_cases i
    · simp [φ]
    · simpa [← hcoe] using coe_truncPolyForward (n + k) a
    · simpa [← hcoe] using coe_truncPolyForward (k + m) b
    · simp [φ, ← hcoe]
  rw [hvec, liftHomogPoly_def, map_sub, map_mul, MvPolynomial.aeval_X,
    MvPolynomial.aeval_rename, MvPolynomial.aeval_rename, h2Series_def, h1Series_def]
  have hcomp :
      (![1, PowerSeries.mk (fun j ↦ if j ≤ n + k then a j else 0),
          PowerSeries.mk (fun i ↦ if i ≤ k + m then b i else 0), PowerSeries.X ^ k] :
        Fin 4 → PowerSeries ℂ) ∘ ![0, 1, 3] =
      ![1, PowerSeries.mk (fun j ↦ if j ≤ n + k then a j else 0), PowerSeries.X ^ k] := by
    funext i; fin_cases i <;> rfl
  rw [hcomp]; rfl

private lemma coeff_aeval_powerSeries_congr {σ : Type*} (H : MvPolynomial σ ℂ) (s : ℕ)
    {u v : σ → PowerSeries ℂ}
    (huv : ∀ i, ∀ r ≤ s, PowerSeries.coeff r (u i) = PowerSeries.coeff r (v i)) :
    ∀ r ≤ s, PowerSeries.coeff r (MvPolynomial.aeval u H) =
      PowerSeries.coeff r (MvPolynomial.aeval v H) := by
  induction H using MvPolynomial.induction_on with
  | C c => intro r _; simp
  | add p q ihp ihq => intro r hr; simp only [map_add, ihp r hr, ihq r hr]
  | mul_X p i ihp =>
    intro r hr
    simp only [map_mul, MvPolynomial.aeval_X, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hsum : x.1 + x.2 = r := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    rw [ihp x.1 (by omega), huv i x.2 (by omega)]

/-- The `s`-th coefficient of `h2Series H₂ k a` depends only on `a 0, ..., a s`. -/
theorem coeff_h2Series_congr (H₂ : MvPolynomial (Fin 3) ℂ) (k s : ℕ) {a a' : ℕ → ℂ}
    (ha : ∀ r ≤ s, a' r = a r) :
    PowerSeries.coeff s (h2Series H₂ k a') = PowerSeries.coeff s (h2Series H₂ k a) := by
  rw [h2Series_def, h2Series_def]
  refine coeff_aeval_powerSeries_congr H₂ s (fun i r hr ↦ ?_) s le_rfl
  fin_cases i
  · rfl
  · simp [ha r hr]
  · rfl

/-- The `s`-th coefficient of `h1Series H₁ k a` depends only on `a 0, ..., a s`. -/
theorem coeff_h1Series_congr (H₁ : MvPolynomial (Fin 3) ℂ) (k s : ℕ) {a a' : ℕ → ℂ}
    (ha : ∀ r ≤ s, a' r = a r) :
    PowerSeries.coeff s (h1Series H₁ k a') = PowerSeries.coeff s (h1Series H₁ k a) := by
  rw [h1Series_def, h1Series_def]
  refine coeff_aeval_powerSeries_congr H₁ s (fun i r hr ↦ ?_) s le_rfl
  fin_cases i
  · rfl
  · simp [ha r hr]
  · rfl

/-- Truncation stabilization for `h2Series`: for `s ≤ n + k`, truncating `a` at index `n + k`
does not change the `s`-th coefficient. -/
theorem coeff_h2Series_trunc (H₂ : MvPolynomial (Fin 3) ℂ) (k n : ℕ) (a : ℕ → ℂ)
    {s : ℕ} (hs : s ≤ n + k) :
    PowerSeries.coeff s (h2Series H₂ k (fun j ↦ if j ≤ n + k then a j else 0)) =
      PowerSeries.coeff s (h2Series H₂ k a) :=
  coeff_h2Series_congr H₂ k s fun _ hr ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hr.trans hs) h

/-- Truncation stabilization for `h1Series`: for `s ≤ n + k`, truncating `a` at index `n + k`
does not change the `s`-th coefficient. -/
theorem coeff_h1Series_trunc (H₁ : MvPolynomial (Fin 3) ℂ) (k n : ℕ) (a : ℕ → ℂ)
    {s : ℕ} (hs : s ≤ n + k) :
    PowerSeries.coeff s (h1Series H₁ k (fun j ↦ if j ≤ n + k then a j else 0)) =
      PowerSeries.coeff s (h1Series H₁ k a) :=
  coeff_h1Series_congr H₁ k s fun _ hr ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hr.trans hs) h

/-! ### Triangular System Functionals and Lemma 1 -/

/-- The `j`-th descending coefficient `Λ_j` of `triangularPoly` starting from degree
`μ = (n + k) * (d₂ + 1) - j₀`. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaCoeff (H₁ H₂ : MvPolynomial (Fin 3) ℂ) (d₂ k n m j₀ : ℕ)
    (a b : ℕ → ℂ) (j : ℕ) : ℂ :=
  (triangularPoly H₁ H₂ k n m a b).coeff ((n + k) * (d₂ + 1) - j₀ - j)

theorem lambdaCoeff_def (H₁ H₂ : MvPolynomial (Fin 3) ℂ) (d₂ k n m j₀ : ℕ)
    (a b : ℕ → ℂ) (j : ℕ) :
    lambdaCoeff H₁ H₂ d₂ k n m j₀ a b j =
      (triangularPoly H₁ H₂ k n m a b).coeff ((n + k) * (d₂ + 1) - j₀ - j) := by
  rw [lambdaCoeff]

/-- Leading pivot coefficient `ρ(a₀, ..., a_{j₀}) = [w^{j₀}] h2Series H₂ k a`. -/
@[nolint defsWithUnderscore]
noncomputable def rhoLead (H₂ : MvPolynomial (Fin 3) ℂ) (k j₀ : ℕ) (a : ℕ → ℂ) : ℂ :=
  PowerSeries.coeff j₀ (h2Series H₂ k a)

theorem rhoLead_def (H₂ : MvPolynomial (Fin 3) ℂ) (k j₀ : ℕ) (a : ℕ → ℂ) :
    rhoLead H₂ k j₀ a = PowerSeries.coeff j₀ (h2Series H₂ k a) := by
  rw [rhoLead]

/-- Right-hand side functional `ρ_j(a₀, ..., a_{j₀+j}, b₀, ..., b_{j-1})` in the `j`-th
triangular equation `Λ_j = b_j * ρ - ρ_j`. -/
@[nolint defsWithUnderscore]
noncomputable def rhoRhs (H₁ H₂ : MvPolynomial (Fin 3) ℂ) (k j₀ : ℕ)
    (a b : ℕ → ℂ) (j : ℕ) : ℂ :=
  PowerSeries.coeff (j₀ + j) (h1Series H₁ k a) -
    ∑ i ∈ Finset.range j, b i * PowerSeries.coeff (j₀ + j - i) (h2Series H₂ k a)

theorem rhoRhs_def (H₁ H₂ : MvPolynomial (Fin 3) ℂ) (k j₀ : ℕ) (a b : ℕ → ℂ) (j : ℕ) :
    rhoRhs H₁ H₂ k j₀ a b j =
      PowerSeries.coeff (j₀ + j) (h1Series H₁ k a) -
        ∑ i ∈ Finset.range j, b i * PowerSeries.coeff (j₀ + j - i) (h2Series H₂ k a) := by
  rw [rhoRhs]

/-- Locality of `rhoLead`: it depends only on `a 0, ..., a j₀`. -/
theorem rhoLead_congr (H₂ : MvPolynomial (Fin 3) ℂ) (k j₀ : ℕ) {a a' : ℕ → ℂ}
    (ha : ∀ s ≤ j₀, a' s = a s) :
    rhoLead H₂ k j₀ a' = rhoLead H₂ k j₀ a := by
  rw [rhoLead_def, rhoLead_def]
  exact coeff_h2Series_congr H₂ k j₀ ha

/-- Locality of `rhoRhs`: it depends only on `a 0, ..., a (j₀ + j)` and `b 0, ..., b (j - 1)`. -/
theorem rhoRhs_congr (H₁ H₂ : MvPolynomial (Fin 3) ℂ) (k j₀ : ℕ) {a a' b b' : ℕ → ℂ}
    {j : ℕ} (ha : ∀ s ≤ j₀ + j, a' s = a s) (hb : ∀ i < j, b' i = b i) :
    rhoRhs H₁ H₂ k j₀ a' b' j = rhoRhs H₁ H₂ k j₀ a b j := by
  rw [rhoRhs_def, rhoRhs_def, coeff_h1Series_congr H₁ k (j₀ + j) ha]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hij : i < j := Finset.mem_range.mp hi
  rw [hb i hij, coeff_h2Series_congr H₂ k (j₀ + j - i) (fun r hr ↦ ha r (by omega))]

private lemma coeff_mul_eq_sum_range_of_vanish {f g : PowerSeries ℂ} {j₀ j : ℕ}
    (hg : ∀ s < j₀, PowerSeries.coeff s g = 0) :
    PowerSeries.coeff (j₀ + j) (f * g) =
      (∑ i ∈ Finset.range j, PowerSeries.coeff i f * PowerSeries.coeff (j₀ + j - i) g) +
        PowerSeries.coeff j f * PowerSeries.coeff j₀ g := by
  rw [PowerSeries.coeff_mul]
  have hbij :
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (j₀ + j),
          PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 g =
        ∑ i ∈ Finset.range (j₀ + j + 1),
          PowerSeries.coeff i f * PowerSeries.coeff (j₀ + j - i) g := by
    refine Finset.sum_bij (fun x _ ↦ x.1) ?_ ?_ ?_ ?_
    · intro x hx
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      exact Finset.mem_range.mpr (by omega)
    · intro x₁ hx₁ x₂ hx₂ h
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx₁
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hx₂
      exact Prod.ext h (by omega)
    · intro i hi
      have hle : i ≤ j₀ + j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact ⟨(i, j₀ + j - i),
        Finset.HasAntidiagonal.mem_antidiagonal.mpr (Nat.add_sub_of_le hle), rfl⟩
    · intro x hx
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      rw [show x.2 = j₀ + j - x.1 by omega]
  rw [hbij, ← Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ j₀ + j + 1))]
  · rw [Finset.sum_range_succ, Nat.add_sub_cancel]
  · intro i hi hnot
    simp only [Finset.mem_range] at hi hnot
    rw [hg _ (by omega), mul_zero]

private lemma poly_eq_sum_desc (p : Polynomial ℂ) (μ : ℕ) (hvan : ∀ d > μ, p.coeff d = 0) :
    p = ∑ j ∈ Finset.range (μ + 1), Polynomial.C (p.coeff (μ - j)) * Polynomial.X ^ (μ - j) := by
  have hinv : revPoly μ (revPoly μ p) = p := by
    ext d
    rw [coeff_revPoly]
    split_ifs with hd
    · exact coeff_revPoly_sub μ p hd
    · exact (hvan d (not_le.mp hd)).symm
  conv_lhs => rw [← hinv, revPoly]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hle : j ≤ μ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [coeff_revPoly, ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]

/-- Extended form of Lemma 1 covering both `m = 0` (Lemma 1) and general
`m : ℕ` (Corollary 2): for every `n ≥ j₀ + m`, setting `μ = (n + k) * (d₂ + 1) - j₀`, we have
`k + m ≤ μ`, all coefficients of `triangularPoly` above degree `μ` vanish, and each of the first
`k + m + 1` descending coefficients `Λ_j` has the exact lower-triangular linear form
`b j * rhoLead H₂ k j₀ a - rhoRhs H₁ H₂ k j₀ a b j` with local dependence on `a` and `b`. -/
theorem lemma_L_final_extended {H₁ H₂ : MvPolynomial (Fin 3) ℂ} {d₂ k n m j₀ : ℕ}
    (hH₁ : H₁.IsHomogeneous (d₂ + 1)) (hH₂ : H₂.IsHomogeneous d₂)
    (a b : ℕ → ℂ)
    (hh2 : ∀ s < j₀, PowerSeries.coeff s (h2Series H₂ k a) = 0)
    (hh1 : ∀ s < j₀, PowerSeries.coeff s (h1Series H₁ k a) = 0)
    (hn : j₀ + m ≤ n) :
    let μ := (n + k) * (d₂ + 1) - j₀
    k + m ≤ μ ∧
      (∀ d > μ, (triangularPoly H₁ H₂ k n m a b).coeff d = 0) ∧
      triangularPoly H₁ H₂ k n m a b =
        ∑ j ∈ Finset.range (μ + 1),
          Polynomial.C (lambdaCoeff H₁ H₂ d₂ k n m j₀ a b j) * Polynomial.X ^ (μ - j) ∧
      (∀ j ≤ k + m,
        lambdaCoeff H₁ H₂ d₂ k n m j₀ a b j =
          b j * rhoLead H₂ k j₀ a - rhoRhs H₁ H₂ k j₀ a b j) ∧
      (∀ a', (∀ s ≤ j₀, a' s = a s) → rhoLead H₂ k j₀ a' = rhoLead H₂ k j₀ a) ∧
      (∀ j a' b', (∀ s ≤ j₀ + j, a' s = a s) → (∀ i < j, b' i = b i) →
        rhoRhs H₁ H₂ k j₀ a' b' j = rhoRhs H₁ H₂ k j₀ a b j) := by
  set M := (n + k) * (d₂ + 1)
  set μ := M - j₀
  have hm : m ≤ n := by omega
  have hnk_le_M : n + k ≤ M := by
    simpa [M] using Nat.le_mul_of_pos_right (n + k) (Nat.succ_pos d₂)
  have hkm_le_μ : k + m ≤ μ := by omega
  have hvan : ∀ d > μ, (triangularPoly H₁ H₂ k n m a b).coeff d = 0 := by
    intro d hd
    by_cases hM : M < d
    · exact coeff_triangularPoly_eq_zero_of_gt hH₁ hH₂ hm a b hM
    · set s := M - d
      have hsM : s ≤ M := Nat.sub_le M d
      have hd_eq : d = M - s := (Nat.sub_sub_self (not_lt.mp hM)).symm
      rw [hd_eq, coeff_triangularPoly_eq_powerSeries hH₁ hH₂ hm a b hsM, map_sub,
        coeff_h1Series_trunc H₁ k n a (by omega), hh1 s (by omega), sub_zero,
        PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have hsum : x.1 + x.2 = s := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      rw [coeff_h2Series_trunc H₂ k n a (by omega), hh2 x.2 (by omega), mul_zero]
  have hpoly :
      triangularPoly H₁ H₂ k n m a b =
        ∑ j ∈ Finset.range (μ + 1),
          Polynomial.C (lambdaCoeff H₁ H₂ d₂ k n m j₀ a b j) * Polynomial.X ^ (μ - j) := by
    simpa only [lambdaCoeff_def, μ, M] using
      poly_eq_sum_desc (triangularPoly H₁ H₂ k n m a b) μ hvan
  have htri : ∀ j ≤ k + m,
      lambdaCoeff H₁ H₂ d₂ k n m j₀ a b j =
        b j * rhoLead H₂ k j₀ a - rhoRhs H₁ H₂ k j₀ a b j := by
    intro j hj
    have hsnk : j₀ + j ≤ n + k := by omega
    rw [lambdaCoeff_def, Nat.sub_sub,
      coeff_triangularPoly_eq_powerSeries hH₁ hH₂ hm a b (hsnk.trans hnk_le_M), map_sub,
      coeff_h1Series_trunc H₁ k n a hsnk]
    have hh2_trunc : ∀ s < j₀,
        PowerSeries.coeff s (h2Series H₂ k (fun j ↦ if j ≤ n + k then a j else 0)) = 0 :=
      fun s hs ↦ by rw [coeff_h2Series_trunc H₂ k n a (by omega)]; exact hh2 s hs
    rw [coeff_mul_eq_sum_range_of_vanish hh2_trunc]
    have hsum_eq :
        ∑ i ∈ Finset.range j,
            PowerSeries.coeff i (PowerSeries.mk (fun i ↦ if i ≤ k + m then b i else 0)) *
              PowerSeries.coeff (j₀ + j - i)
                (h2Series H₂ k (fun r ↦ if r ≤ n + k then a r else 0)) =
          ∑ i ∈ Finset.range j, b i * PowerSeries.coeff (j₀ + j - i) (h2Series H₂ k a) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hij : i < j := Finset.mem_range.mp hi
      rw [PowerSeries.coeff_mk, ite_eq_left_iff.mpr (fun h ↦ by omega),
        coeff_h2Series_trunc H₂ k n a (by omega)]
    rw [hsum_eq, PowerSeries.coeff_mk, ite_eq_left_iff.mpr (fun h ↦ absurd hj h),
      coeff_h2Series_trunc H₂ k n a (by omega), rhoLead_def, rhoRhs_def]
    ring
  exact ⟨hkm_le_μ, hvan, hpoly, htri,
    fun _ ha ↦ rhoLead_congr H₂ k j₀ ha,
    fun _ _ _ ha hb ↦ rhoRhs_congr H₁ H₂ k j₀ ha hb⟩

/-- Lemma 1 (`m = 0`): for `n ≥ j₀`, `triangularPoly H₁ H₂ k n 0 a b` has degree at
most `μ = (n + k) * (d₂ + 1) - j₀ ≥ k` and its first `k + 1` descending coefficients satisfy
`Λ_j = b_j * ρ(a₀, ..., a_{j₀}) - ρ_j(a₀, ..., a_{j₀+j}, b₀, ..., b_{j-1})`. -/
theorem lemma_L_final {H₁ H₂ : MvPolynomial (Fin 3) ℂ} {d₂ k n j₀ : ℕ}
    (hH₁ : H₁.IsHomogeneous (d₂ + 1)) (hH₂ : H₂.IsHomogeneous d₂)
    (a b : ℕ → ℂ)
    (hh2 : ∀ s < j₀, PowerSeries.coeff s (h2Series H₂ k a) = 0)
    (hh1 : ∀ s < j₀, PowerSeries.coeff s (h1Series H₁ k a) = 0)
    (hn : j₀ ≤ n) :
    let μ := (n + k) * (d₂ + 1) - j₀
    k ≤ μ ∧
      (∀ d > μ, (triangularPoly H₁ H₂ k n 0 a b).coeff d = 0) ∧
      triangularPoly H₁ H₂ k n 0 a b =
        ∑ j ∈ Finset.range (μ + 1),
          Polynomial.C (lambdaCoeff H₁ H₂ d₂ k n 0 j₀ a b j) * Polynomial.X ^ (μ - j) ∧
      (∀ j ≤ k,
        lambdaCoeff H₁ H₂ d₂ k n 0 j₀ a b j =
          b j * rhoLead H₂ k j₀ a - rhoRhs H₁ H₂ k j₀ a b j) ∧
      (∀ a', (∀ s ≤ j₀, a' s = a s) → rhoLead H₂ k j₀ a' = rhoLead H₂ k j₀ a) ∧
      (∀ j a' b', (∀ s ≤ j₀ + j, a' s = a s) → (∀ i < j, b' i = b i) →
        rhoRhs H₁ H₂ k j₀ a' b' j = rhoRhs H₁ H₂ k j₀ a b j) := by
  simpa only [Nat.add_zero] using
    lemma_L_final_extended hH₁ hH₂ a b hh2 hh1 (m := 0) (by simpa using hn)

/-- Existential form of Lemma 1: whenever `h2Series H₂ k a ≠ 0` and its order
does not exceed the vanishing order of `h1Series H₁ k a`, there exist `j₀, n₀ : ℕ` with nonzero
pivot `rhoLead H₂ k j₀ a ≠ 0` such that the triangular expansion holds for all `n ≥ n₀` and all
coefficient sequences `b`. -/
theorem lemma_L_final_exists {H₁ H₂ : MvPolynomial (Fin 3) ℂ} {d₂ k : ℕ}
    (hH₁ : H₁.IsHomogeneous (d₂ + 1)) (hH₂ : H₂.IsHomogeneous d₂)
    (a : ℕ → ℂ)
    (hh2_ne : h2Series H₂ k a ≠ 0)
    (hord : ∀ s, (∀ r < s, PowerSeries.coeff r (h2Series H₂ k a) = 0) →
      PowerSeries.coeff s (h2Series H₂ k a) = 0 → PowerSeries.coeff s (h1Series H₁ k a) = 0) :
    ∃ j₀ n₀ : ℕ,
      rhoLead H₂ k j₀ a ≠ 0 ∧
      (∀ s < j₀, PowerSeries.coeff s (h2Series H₂ k a) = 0) ∧
      (∀ s < j₀, PowerSeries.coeff s (h1Series H₁ k a) = 0) ∧
      ∀ n ≥ n₀, ∀ b : ℕ → ℂ,
        let μ := (n + k) * (d₂ + 1) - j₀
        k ≤ μ ∧
          (∀ d > μ, (triangularPoly H₁ H₂ k n 0 a b).coeff d = 0) ∧
          triangularPoly H₁ H₂ k n 0 a b =
            ∑ j ∈ Finset.range (μ + 1),
              Polynomial.C (lambdaCoeff H₁ H₂ d₂ k n 0 j₀ a b j) * Polynomial.X ^ (μ - j) ∧
          (∀ j ≤ k,
            lambdaCoeff H₁ H₂ d₂ k n 0 j₀ a b j =
              b j * rhoLead H₂ k j₀ a - rhoRhs H₁ H₂ k j₀ a b j) := by
  classical
  have hex : ∃ s : ℕ, PowerSeries.coeff s (h2Series H₂ k a) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hh2_ne (PowerSeries.ext fun s ↦ by simpa using hall s)
  let j₀ := Nat.find hex
  have hlead : rhoLead H₂ k j₀ a ≠ 0 := by
    rw [rhoLead_def]
    exact Nat.find_spec hex
  have hh2 : ∀ s < j₀, PowerSeries.coeff s (h2Series H₂ k a) = 0 := fun s hs ↦
    not_not.mp (Nat.find_min hex hs)
  have hh1 : ∀ s < j₀, PowerSeries.coeff s (h1Series H₁ k a) = 0 := fun s hs ↦
    hord s (fun r hr ↦ hh2 r (hr.trans hs)) (hh2 s hs)
  refine ⟨j₀, j₀, hlead, hh2, hh1, fun n hn b ↦ ?_⟩
  rcases lemma_L_final hH₁ hH₂ a b hh2 hh1 hn with ⟨h1, h2, h3, h4, -, -⟩
  exact ⟨h1, h2, h3, h4⟩

/-! ### Formal Power Series Quotient and Unique Triangular Solution -/

private lemma existsUnique_powerSeries_quotient_aux {K : Type*} [Field K]
    {f g : PowerSeries K} {j₀ : ℕ}
    (hlead : PowerSeries.coeff j₀ g ≠ 0)
    (hg : ∀ s < j₀, PowerSeries.coeff s g = 0)
    (hf : ∀ s < j₀, PowerSeries.coeff s f = 0) :
    ∃! ψ : PowerSeries K, ψ * g = f := by
  let u : PowerSeries K := PowerSeries.mk fun j ↦ PowerSeries.coeff (j₀ + j) g
  let v : PowerSeries K := PowerSeries.mk fun j ↦ PowerSeries.coeff (j₀ + j) f
  have hu_fac : PowerSeries.X ^ j₀ * u = g := by
    apply PowerSeries.ext; intro s; rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hs
    · rw [PowerSeries.coeff_mk, Nat.add_sub_of_le hs]
    · exact (hg s (not_le.mp hs)).symm
  have hv_fac : PowerSeries.X ^ j₀ * v = f := by
    apply PowerSeries.ext; intro s; rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hs
    · rw [PowerSeries.coeff_mk, Nat.add_sub_of_le hs]
    · exact (hf s (not_le.mp hs)).symm
  have hu_c0 : PowerSeries.constantCoeff u = PowerSeries.coeff j₀ g := by
    simp [u]
  let cUnit : Kˣ := Units.mk0 (PowerSeries.constantCoeff u) (by rw [hu_c0]; exact hlead)
  let uInv : PowerSeries K := u.invOfUnit cUnit
  have hu_mul : u * uInv = 1 := u.mul_invOfUnit cUnit rfl
  have hinv_mul : uInv * u = 1 := by rw [mul_comm, hu_mul]
  have hsol : (v * uInv) * g = f := by
    rw [← hu_fac, mul_left_comm, mul_assoc, hinv_mul, mul_one, hv_fac]
  refine ⟨v * uInv, hsol, fun ψ hψ ↦ ?_⟩
  have hX : PowerSeries.X ^ j₀ * (ψ * u) = PowerSeries.X ^ j₀ * v := by
    rw [mul_left_comm, hu_fac, hψ, hv_fac]
  have hψu : ψ * u = v := by
    apply PowerSeries.ext; intro s
    have h := congrArg (PowerSeries.coeff (s + j₀)) hX
    rw [PowerSeries.coeff_X_pow_mul, PowerSeries.coeff_X_pow_mul] at h
    exact h
  calc ψ = ψ * (u * uInv) := by rw [hu_mul, mul_one]
    _ = (ψ * u) * uInv := by rw [mul_assoc]
    _ = v * uInv := by rw [hψu]

/-- Under the vanishing-order hypotheses `ord(h₂) = j₀` and `ord(h₁) ≥ j₀`, there exists a unique
formal power series `ψ ∈ ℂ⟦w⟧` solving `ψ * h2Series H₂ k a = h1Series H₁ k a`. -/
theorem existsUnique_powerSeries_quotient {H₁ H₂ : MvPolynomial (Fin 3) ℂ} {k j₀ : ℕ}
    {a : ℕ → ℂ} (hlead : rhoLead H₂ k j₀ a ≠ 0)
    (hh2 : ∀ s < j₀, PowerSeries.coeff s (h2Series H₂ k a) = 0)
    (hh1 : ∀ s < j₀, PowerSeries.coeff s (h1Series H₁ k a) = 0) :
    ∃! ψ : PowerSeries ℂ, ψ * h2Series H₂ k a = h1Series H₁ k a :=
  existsUnique_powerSeries_quotient_aux (by rwa [← rhoLead_def]) hh2 hh1

/-- A sequence `b` solves the first `k + m + 1` triangular equations `Λ_j = 0` if and only if
`b j = PowerSeries.coeff j ψ` for every `j ≤ k + m`, where `ψ` is the formal quotient
`h1Series H₁ k a / h2Series H₂ k a`. -/
theorem forall_lambdaCoeff_eq_zero_iff {H₁ H₂ : MvPolynomial (Fin 3) ℂ}
    {d₂ k n m j₀ : ℕ} {a b : ℕ → ℂ} {ψ : PowerSeries ℂ}
    (hH₁ : H₁.IsHomogeneous (d₂ + 1)) (hH₂ : H₂.IsHomogeneous d₂)
    (hlead : rhoLead H₂ k j₀ a ≠ 0)
    (hh2 : ∀ s < j₀, PowerSeries.coeff s (h2Series H₂ k a) = 0)
    (hh1 : ∀ s < j₀, PowerSeries.coeff s (h1Series H₁ k a) = 0)
    (hn : j₀ + m ≤ n)
    (hψ : ψ * h2Series H₂ k a = h1Series H₁ k a) :
    (∀ j ≤ k + m, lambdaCoeff H₁ H₂ d₂ k n m j₀ a b j = 0) ↔
      ∀ j ≤ k + m, b j = PowerSeries.coeff j ψ := by
  have htri := (lemma_L_final_extended hH₁ hH₂ a b hh2 hh1 hn).2.2.2.1
  have hψ_eq : ∀ j : ℕ,
      PowerSeries.coeff (j₀ + j) (h1Series H₁ k a) =
        (∑ i ∈ Finset.range j,
          PowerSeries.coeff i ψ * PowerSeries.coeff (j₀ + j - i) (h2Series H₂ k a)) +
        PowerSeries.coeff j ψ * rhoLead H₂ k j₀ a := fun j ↦ by
    rw [← hψ, coeff_mul_eq_sum_range_of_vanish hh2, rhoLead_def]
  constructor
  · intro hb j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      have h0 := hb j hj
      rw [htri j hj, rhoRhs_def, hψ_eq j] at h0
      have hsum :
          ∑ i ∈ Finset.range j, b i * PowerSeries.coeff (j₀ + j - i) (h2Series H₂ k a) =
            ∑ i ∈ Finset.range j,
              PowerSeries.coeff i ψ * PowerSeries.coeff (j₀ + j - i) (h2Series H₂ k a) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hij : i < j := Finset.mem_range.mp hi
          rw [ih i hij (by omega)]
      rw [hsum] at h0
      have hmul : (b j - PowerSeries.coeff j ψ) * rhoLead H₂ k j₀ a = 0 := by
        linear_combination h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hlead)
  · intro hb j hj
    rw [htri j hj, rhoRhs_def, hψ_eq j, hb j hj]
    have hsum :
        ∑ i ∈ Finset.range j, b i * PowerSeries.coeff (j₀ + j - i) (h2Series H₂ k a) =
          ∑ i ∈ Finset.range j,
            PowerSeries.coeff i ψ * PowerSeries.coeff (j₀ + j - i) (h2Series H₂ k a) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hij : i < j := Finset.mem_range.mp hi
        rw [hb i (by omega)]
    rw [hsum]; ring

/-- Any solution `b` of the first `k + m + 1` triangular equations agrees on `0, ..., k + m` with
the coefficients of the formal quotient `ψ = h1Series / h2Series`. -/
theorem triangular_solution_eq_powerSeries_coeff {H₁ H₂ : MvPolynomial (Fin 3) ℂ}
    {d₂ k n m j₀ : ℕ} {a b : ℕ → ℂ} {ψ : PowerSeries ℂ}
    (hH₁ : H₁.IsHomogeneous (d₂ + 1)) (hH₂ : H₂.IsHomogeneous d₂)
    (hlead : rhoLead H₂ k j₀ a ≠ 0)
    (hh2 : ∀ s < j₀, PowerSeries.coeff s (h2Series H₂ k a) = 0)
    (hh1 : ∀ s < j₀, PowerSeries.coeff s (h1Series H₁ k a) = 0)
    (hn : j₀ + m ≤ n)
    (hψ : ψ * h2Series H₂ k a = h1Series H₁ k a)
    (hb : ∀ j ≤ k + m, lambdaCoeff H₁ H₂ d₂ k n m j₀ a b j = 0) :
    ∀ j ≤ k + m, b j = PowerSeries.coeff j ψ :=
  (forall_lambdaCoeff_eq_zero_iff hH₁ hH₂ hlead hh2 hh1 hn hψ).mp hb

/-- Existence and uniqueness of the finite coefficient tuple `bStar : Fin (k + m + 1) → ℂ`
solving the triangular system `Λ_j = 0` (`j = 0, ..., k + m`) for every extension `b : ℕ → ℂ`. -/
theorem existsUnique_triangular_solution {H₁ H₂ : MvPolynomial (Fin 3) ℂ} {d₂ k n m j₀ : ℕ}
    {a : ℕ → ℂ} (hH₁ : H₁.IsHomogeneous (d₂ + 1)) (hH₂ : H₂.IsHomogeneous d₂)
    (hlead : rhoLead H₂ k j₀ a ≠ 0)
    (hh2 : ∀ s < j₀, PowerSeries.coeff s (h2Series H₂ k a) = 0)
    (hh1 : ∀ s < j₀, PowerSeries.coeff s (h1Series H₁ k a) = 0)
    (hn : j₀ + m ≤ n) :
    ∃! bStar : Fin (k + m + 1) → ℂ,
      ∀ b : ℕ → ℂ, (∀ j : Fin (k + m + 1), b j.1 = bStar j) →
        ∀ j ≤ k + m, lambdaCoeff H₁ H₂ d₂ k n m j₀ a b j = 0 := by
  obtain ⟨ψ, hψ, -⟩ := existsUnique_powerSeries_quotient hlead hh2 hh1
  refine ⟨fun j ↦ PowerSeries.coeff j.1 ψ, fun b hb ↦ ?_, fun bStar hbStar ↦ ?_⟩
  · exact (forall_lambdaCoeff_eq_zero_iff hH₁ hH₂ hlead hh2 hh1 hn hψ).mpr
      fun j hj ↦ hb ⟨j, Nat.lt_succ_of_le hj⟩
  · let bExt : ℕ → ℂ := fun i ↦ if h : i < k + m + 1 then bStar ⟨i, h⟩ else 0
    have hbExt : ∀ j : Fin (k + m + 1), bExt j.1 = bStar j := fun j ↦ by
      dsimp only [bExt]
      split_ifs with h
      · rfl
      · exact absurd j.2 h
    have hsol :=
      triangular_solution_eq_powerSeries_coeff hH₁ hH₂ hlead hh2 hh1 hn hψ (hbStar bExt hbExt)
    funext j
    simpa [hbExt j] using hsol j.1 (Nat.lt_succ_iff.mp j.2)

/-! ### Remarks 5 and 6 -/

/-- Remark 5 (item 1): for every `t ≠ 0`, `triangularPoly H₁ H₂ k n 0 a b` evaluated
at `t` equals `t ^ (n * (d₂ + 1))` times the affine lift polynomial
`f₃(t^k, ∑_{j=0}^{n+k} a_j t^{k-j}, ∑_{i=0}^{k} b_i t^{k-i})`, where
`h₁ = dehomogenize 2 H₁` and `h₂ = dehomogenize 2 H₂`. -/
theorem remark_R_final_rational_numerator {H₁ H₂ : MvPolynomial (Fin 3) ℂ} {d₂ k n : ℕ}
    (hH₁ : H₁.IsHomogeneous (d₂ + 1)) (hH₂ : H₂.IsHomogeneous d₂)
    (a b : ℕ → ℂ) {t : ℂ} (ht : t ≠ 0) :
    t ^ (n * (d₂ + 1)) *
        ((∑ i ∈ Finset.range (k + 1), b i * t ^ (k - i)) *
            MvPolynomial.eval
              ![t ^ k, ∑ j ∈ Finset.range (n + k + 1), a j * t ^ ((k : ℤ) - j)]
              (TauCeti.dehomogenize 2 H₂) -
          MvPolynomial.eval
            ![t ^ k, ∑ j ∈ Finset.range (n + k + 1), a j * t ^ ((k : ℤ) - j)]
            (TauCeti.dehomogenize 2 H₁)) =
      (triangularPoly H₁ H₂ k n 0 a b).eval t := by
  let v : Fin 3 → ℂ := ![t ^ (n + k), (truncPolyX2 k n a).eval t, t ^ n]
  have hv_div :
      (fun j : Fin 2 ↦ v ((2 : Fin 3).succAbove j) / v 2) =
        ![t ^ k, ∑ j ∈ Finset.range (n + k + 1), a j * t ^ ((k : ℤ) - j)] := by
    funext j
    fin_cases j
    · change t ^ (n + k) / t ^ n = t ^ k
      rw [pow_add, mul_div_cancel_left₀ _ (pow_ne_zero n ht)]
    · change (truncPolyX2 k n a).eval t / t ^ n =
        ∑ j ∈ Finset.range (n + k + 1), a j * t ^ ((k : ℤ) - j)
      rw [truncPolyX2_def, eval_finset_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hle : j ≤ n + k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        mul_div_assoc]
      congr 1
      rw [← zpow_natCast t (n + k - j), ← zpow_natCast t n, ← zpow_sub₀ ht]
      congr 1; omega
  have hdeh : ∀ {d : ℕ} {H : MvPolynomial (Fin 3) ℂ}, H.IsHomogeneous d →
      (t ^ n) ^ d *
          MvPolynomial.eval
            ![t ^ k, ∑ j ∈ Finset.range (n + k + 1), a j * t ^ ((k : ℤ) - j)]
            (TauCeti.dehomogenize 2 H) =
        MvPolynomial.eval v H := by
    intro d H hH
    have h := TauCeti.eval_dehomogenize_div (2 : Fin 3) hH v (pow_ne_zero n ht)
    rw [hv_div] at h
    rw [h]
    change (t ^ n) ^ d * ((t ^ n)⁻¹ ^ d * MvPolynomial.eval v H) = MvPolynomial.eval v H
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero n ht), one_pow, one_mul]
  have heval_aeval : ∀ H : MvPolynomial (Fin 3) ℂ,
      (MvPolynomial.aeval ![Polynomial.X ^ (n + k), truncPolyX2 k n a, Polynomial.X ^ n] H).eval t =
        MvPolynomial.eval v H := by
    intro H
    induction H using MvPolynomial.induction_on with
    | C c => simp
    | add p q ihp ihq => simp [ihp, ihq]
    | mul_X p i ihp => fin_cases i <;> simp [v, ihp]
  have hx3 : (truncPolyX3 k 0 b).eval t = ∑ i ∈ Finset.range (k + 1), b i * t ^ (k - i) := by
    rw [truncPolyX3_def, eval_finset_sum]; simp
  rw [triangularPoly_eq, Nat.sub_zero, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, hx3,
    heval_aeval H₂, heval_aeval H₁, ← hdeh hH₂, ← hdeh hH₁, pow_mul]
  ring

/-- Remark 5 (item 2): modifying `a s` for `s > j₀` leaves `Λ₀` unchanged. -/
theorem remark_R_final_lambda0_invariant {H₁ H₂ : MvPolynomial (Fin 3) ℂ} {d₂ k n m j₀ : ℕ}
    (hH₁ : H₁.IsHomogeneous (d₂ + 1)) (hH₂ : H₂.IsHomogeneous d₂)
    (hm : m ≤ n) (hj₀ : j₀ ≤ n + k) {a a' : ℕ → ℂ} (b : ℕ → ℂ)
    (ha : ∀ s ≤ j₀, a' s = a s) :
    lambdaCoeff H₁ H₂ d₂ k n m j₀ a' b 0 = lambdaCoeff H₁ H₂ d₂ k n m j₀ a b 0 := by
  have hj₀M : j₀ ≤ (n + k) * (d₂ + 1) :=
    hj₀.trans (Nat.le_mul_of_pos_right (n + k) (Nat.succ_pos d₂))
  rw [lambdaCoeff_def, lambdaCoeff_def, Nat.sub_zero,
    coeff_triangularPoly_eq_powerSeries hH₁ hH₂ hm a' b hj₀M,
    coeff_triangularPoly_eq_powerSeries hH₁ hH₂ hm a b hj₀M,
    map_sub, map_sub,
    coeff_h1Series_trunc H₁ k n a' hj₀, coeff_h1Series_trunc H₁ k n a hj₀,
    coeff_h1Series_congr H₁ k j₀ ha]
  congr 1
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hsum : x.1 + x.2 = j₀ := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hx2 : x.2 ≤ j₀ := by omega
  rw [coeff_h2Series_trunc H₂ k n a' (hx2.trans hj₀),
    coeff_h2Series_trunc H₂ k n a (hx2.trans hj₀),
    coeff_h2Series_congr H₂ k x.2 (fun r hr ↦ ha r (hr.trans hx2))]

/-- Remark 6 (item 2): under the hypotheses of Lemma 1, `b₀`
solves `Λ₀(b₀) = 0` if and only if `b₀ = PowerSeries.coeff 0 ψ`, the constant term `m₃` of the
formal quotient `ψ = h₁ / h₂`. -/
theorem remark_R_infpoint3_b0_iff {H₁ H₂ : MvPolynomial (Fin 3) ℂ} {d₂ k n j₀ : ℕ}
    {a b : ℕ → ℂ} {ψ : PowerSeries ℂ}
    (hH₁ : H₁.IsHomogeneous (d₂ + 1)) (hH₂ : H₂.IsHomogeneous d₂)
    (hlead : rhoLead H₂ k j₀ a ≠ 0)
    (hh2 : ∀ s < j₀, PowerSeries.coeff s (h2Series H₂ k a) = 0)
    (hh1 : ∀ s < j₀, PowerSeries.coeff s (h1Series H₁ k a) = 0)
    (hn : j₀ ≤ n)
    (hψ : ψ * h2Series H₂ k a = h1Series H₁ k a) :
    lambdaCoeff H₁ H₂ d₂ k n 0 j₀ a b 0 = 0 ↔ b 0 = PowerSeries.coeff 0 ψ := by
  have htri0 := (lemma_L_final hH₁ hH₂ a b hh2 hh1 hn).2.2.2.1 0 (Nat.zero_le k)
  have hψ0 : PowerSeries.coeff j₀ (h1Series H₁ k a) =
      PowerSeries.coeff 0 ψ * rhoLead H₂ k j₀ a := by
    have h := coeff_mul_eq_sum_range_of_vanish (f := ψ) (j := 0) hh2
    rw [hψ] at h
    simpa [rhoLead_def] using h
  rw [htri0, rhoRhs_def, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.add_zero, hψ0,
    ← sub_mul, mul_eq_zero, or_iff_left hlead, sub_eq_zero]

end Papers.arxiv_2503_03390

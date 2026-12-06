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

public import Papers.arxiv_2503_03390.Defs
public import Papers.arxiv_2503_03390.ParamCurve
public import Papers.arxiv_2503_03390.TriangularCore

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_03390.PuiseuxEval
import TauCeti.RingTheory.LaurentSeries.Basic
import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval

/-!
# Counterexample to Theorem 3 and Remark 6 (Item 1)

This module provides a compiling, genuine-carrier counterexample under standard Lean axioms to
Theorem 3 and Remark 6 (item 1) of Sonia Pérez-Díaz, Li-Yong Shen,
Xin-Yu Wang, and R. Magdalena-Benedicto (*Infinity Branches and Asymptotic Analysis of Algebraic
Space Curves: New Techniques and Applications*, `arXiv:2503.03390`):

The irreducible real algebraic space curve `V(x₂³ - x₁ x₂² - 1, x₃ - x₁ x₂ + x₂²)` satisfies
`IsPrime`, `IsAlgebraicSpaceCurve`, `IsValidX3Projection`, and `HasAllInfinityPointsStandard`,
yet admits a convergent infinity branch `ce1Branch` with `deg(B_p) = 1` (`truncNonneg φ₂ = 0`)
and `deg(B) = 2 > 1`; no parametric curve `(t, q₂(t), q₃(t))` with `deg(q₃) ≤ 1` approaches
`ce1Branch`, and the `k = 1` triangular system outputs `(t, 0, 0)`, which does not approach
`ce1Branch`. Additional counterexamples for Lemma 1, Corollary 2, and
Examples 1, 4, and 5 live in `Papers.arxiv_2503_03390.ErrataExamples`.
-/

public section

open Filter Topology Bornology
open scoped LaurentSeries

namespace Papers.arxiv_2503_03390

/-! ### Private Algebraic Helpers -/

private lemma mem_spaceCurveLocus_pair {f g : MvPolynomial (Fin 3) ℂ} {x : Fin 3 → ℂ} :
    x ∈ spaceCurveLocus (Ideal.span {f, g}) ↔
      MvPolynomial.eval x f = 0 ∧ MvPolynomial.eval x g = 0 := by
  rw [mem_spaceCurveLocus]
  constructor
  · intro h; exact ⟨h f (Ideal.subset_span (by simp)), h g (Ideal.subset_span (by simp))⟩
  · rintro ⟨hf, hg⟩ p hp
    rcases Ideal.mem_span_pair.mp hp with ⟨a, b, rfl⟩
    simp [hf, hg]

private lemma le_degreeOf_one_of_eval₂_coeff_ne (p : MvPolynomial (Fin 2) ℂ) {d : ℕ}
    (h : (MvPolynomial.eval₂ Polynomial.C ![0, Polynomial.X] p).coeff d ≠ 0) :
    d ≤ MvPolynomial.degreeOf 1 p := by
  by_contra hlt
  have hlt' : MvPolynomial.degreeOf 1 p < d := Nat.lt_of_not_ge hlt
  apply h
  rw [MvPolynomial.eval₂_eq', ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [Polynomial.lcoeff_apply, Fin.prod_univ_two]
  have hm1 : m 1 < d := (MvPolynomial.degreeOf_lt_iff (Nat.zero_lt_of_lt hlt')).mp hlt' m hm
  by_cases h0 : m 0 = 0
  · simp [h0, ne_of_gt hm1]
  · simp [zero_pow h0]

/-! ### Part 1: Counterexample to Theorem 3 and Remark 6 Item 1 -/

/-- First defining polynomial `x₂³ - x₁ x₂² - 1` of the counterexample space curve. -/
@[nolint defsWithUnderscore]
noncomputable def ce1F1 : MvPolynomial (Fin 3) ℂ :=
  (MvPolynomial.X 1) ^ 3 - MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 2 - 1

/-- Second defining polynomial `x₃ - x₁ x₂ + x₂²` of the counterexample space curve. -/
@[nolint defsWithUnderscore]
noncomputable def ce1F2 : MvPolynomial (Fin 3) ℂ :=
  MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1 + (MvPolynomial.X 1) ^ 2

/-- Defining ideal `⟨x₂³ - x₁ x₂² - 1, x₃ - x₁ x₂ + x₂²⟩` in `ℂ[x₁, x₂, x₃]`. -/
@[nolint defsWithUnderscore]
noncomputable def ce1Ideal : Ideal (MvPolynomial (Fin 3) ℂ) :=
  Ideal.span {ce1F1, ce1F2}

/-- Plane projection polynomial `f^p(x₁, x₂) = x₂³ - x₁ x₂² - 1`. -/
@[nolint defsWithUnderscore]
noncomputable def ce1Fp : MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.X 1) ^ 3 - MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 2 - 1

/-- Lift numerator `h₁(x₁, x₂) = x₁ x₂ - x₂²`. -/
@[nolint defsWithUnderscore]
noncomputable def ce1H1 : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 0 * MvPolynomial.X 1 - (MvPolynomial.X 1) ^ 2

/-- Lift denominator `h₂(x₁, x₂) = 1`. -/
@[nolint defsWithUnderscore]
noncomputable def ce1H2 : MvPolynomial (Fin 2) ℂ := 1

/-- Elimination polynomial `x₃³ + x₁ x₃ + 1` in `(x₁, x₃)`. -/
@[nolint defsWithUnderscore]
noncomputable def ce1ElimX3 : MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.X 1) ^ 3 + MvPolynomial.X 0 * MvPolynomial.X 1 + 1

theorem ce1F1_def :
    ce1F1 = (MvPolynomial.X 1) ^ 3 - MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 2 - 1 := by
  rw [ce1F1]

theorem ce1F2_def :
    ce1F2 = MvPolynomial.X 2 - MvPolynomial.X 0 * MvPolynomial.X 1 + (MvPolynomial.X 1) ^ 2 := by
  rw [ce1F2]

theorem ce1Ideal_def : ce1Ideal = Ideal.span {ce1F1, ce1F2} := by rw [ce1Ideal]

theorem ce1Fp_def :
    ce1Fp = (MvPolynomial.X 1) ^ 3 - MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 2 - 1 := by
  rw [ce1Fp]

theorem ce1H1_def : ce1H1 = MvPolynomial.X 0 * MvPolynomial.X 1 - (MvPolynomial.X 1) ^ 2 := by
  rw [ce1H1]

theorem ce1H2_def : ce1H2 = 1 := by rw [ce1H2]

theorem ce1ElimX3_def :
    ce1ElimX3 = (MvPolynomial.X 1) ^ 3 + MvPolynomial.X 0 * MvPolynomial.X 1 + 1 := by
  rw [ce1ElimX3]

private lemma ce1_mem_ideal_x2x3 :
    MvPolynomial.X (1 : Fin 3) * MvPolynomial.X 2 + 1 ∈ ce1Ideal := by
  rw [ce1Ideal_def, Ideal.mem_span_pair]
  exact ⟨-1, MvPolynomial.X 1, by rw [ce1F1_def, ce1F2_def]; ring⟩

private lemma ce1_mem_ideal_x1_sub :
    MvPolynomial.X (0 : Fin 3) - (MvPolynomial.X 1 - (MvPolynomial.X 2) ^ 2) ∈ ce1Ideal := by
  rw [ce1Ideal_def, Ideal.mem_span_pair]
  exact ⟨-(MvPolynomial.X 0 - MvPolynomial.X 1),
    (MvPolynomial.X 0 - MvPolynomial.X 1) * MvPolynomial.X 1 + MvPolynomial.X 2,
    by rw [ce1F1_def, ce1F2_def]; ring⟩

private lemma ce1_elimX3_mem_ideal :
    MvPolynomial.rename ![0, 2] ce1ElimX3 ∈ ce1Ideal := by
  have h := ce1Ideal.add_mem (ce1Ideal.mul_mem_left (MvPolynomial.X 2) ce1_mem_ideal_x1_sub)
    ce1_mem_ideal_x2x3
  have heq : MvPolynomial.rename ![(0 : Fin 3), 2] ce1ElimX3 =
      MvPolynomial.X 2 * (MvPolynomial.X 0 - (MvPolynomial.X 1 - (MvPolynomial.X 2) ^ 2)) +
        (MvPolynomial.X 1 * MvPolynomial.X 2 + 1) := by
    simp only [ce1ElimX3_def, map_add, map_mul, map_pow, map_one, MvPolynomial.rename_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  rw [heq]; exact h

/-- `ce1Ideal` is a prime ideal (so `V(ce1Ideal)` is irreducible), realized as the kernel of
`x₁ ↦ -T⁻¹ - T², x₂ ↦ -T⁻¹, x₃ ↦ T` into `LaurentPolynomial ℂ`. -/
theorem ce1_isPrime : ce1Ideal.IsPrime := by
  let ψ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] LaurentPolynomial ℂ :=
    MvPolynomial.aeval
      ![-LaurentPolynomial.T (-1) - LaurentPolynomial.T 2,
        -LaurentPolynomial.T (-1), LaurentPolynomial.T 1]
  have hker_le : ce1Ideal ≤ RingHom.ker ψ.toRingHom := by
    rw [ce1Ideal_def, Ideal.span_le]
    rintro p (rfl | rfl)
    · change ψ ce1F1 = 0
      simp only [ce1F1_def, ψ, map_sub, map_mul, map_pow, map_one, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have h3 : (LaurentPolynomial.T (-1) : LaurentPolynomial ℂ) ^ 2 *
          LaurentPolynomial.T 2 = 1 := by
        rw [sq, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]; norm_num
      linear_combination h3
    · change ψ ce1F2 = 0
      simp only [ce1F2_def, ψ, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      have h1 : (LaurentPolynomial.T (-1) : LaurentPolynomial ℂ) * LaurentPolynomial.T 2 =
          LaurentPolynomial.T 1 := by rw [← LaurentPolynomial.T_add]; norm_num
      linear_combination -h1
  have hker_eq : ce1Ideal = RingHom.ker ψ.toRingHom := by
    refine le_antisymm hker_le fun p hp ↦ ?_
    change ψ p = 0 at hp
    let σ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
      MvPolynomial.aeval ![MvPolynomial.X 1 - (MvPolynomial.X 2) ^ 2,
        MvPolynomial.X 1, MvPolynomial.X 2]
    have hsub_mem : ∀ q : MvPolynomial (Fin 3) ℂ, q - σ q ∈ ce1Ideal := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c => simp [σ, ce1Ideal.zero_mem]
      | add f g ihf ihg =>
        rw [show (f + g) - σ (f + g) = (f - σ f) + (g - σ g) by simp [map_add]; ring]
        exact ce1Ideal.add_mem ihf ihg
      | mul_X f i ihf =>
        rw [show f * MvPolynomial.X i - σ (f * MvPolynomial.X i) =
          (f - σ f) * MvPolynomial.X i + σ f * (MvPolynomial.X i - σ (MvPolynomial.X i)) by
          simp [map_mul]; ring]
        refine ce1Ideal.add_mem (ce1Ideal.mul_mem_right _ ihf) (ce1Ideal.mul_mem_left _ ?_)
        fin_cases i
        · simpa [σ] using ce1_mem_ideal_x1_sub
        · simp [σ, ce1Ideal.zero_mem]
        · simp [σ, ce1Ideal.zero_mem]
    have hvar0 : ∀ q : MvPolynomial (Fin 3) ℂ, ∀ m ∈ (σ q).support, m 0 = 0 := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c =>
        intro m hm
        simp only [σ, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq] at hm
        have hne := MvPolynomial.mem_support_iff.mp hm
        rw [MvPolynomial.coeff_C] at hne
        split_ifs at hne with h0
        · subst h0; rfl
        · exact absurd rfl hne
      | add f g ihf ihg =>
        intro m hm; rw [map_add] at hm
        rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hf | hg
        · exact ihf m hf
        · exact ihg m hg
      | mul_X f i ihf =>
        intro m hm; rw [map_mul] at hm
        obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hm)
        have h2 : m₂ 0 = 0 := by
          fin_cases i
          · simp only [Fin.zero_eta, Fin.isValue, σ, MvPolynomial.aeval_X,
              Matrix.cons_val_zero, sub_eq_add_neg] at hm₂
            rcases Finset.mem_union.mp (MvPolynomial.support_add hm₂) with h | h
            · rw [MvPolynomial.support_X] at h
              rcases Finset.mem_singleton.mp h with rfl; simp
            · rw [MvPolynomial.support_neg, MvPolynomial.X_pow_eq_monomial,
                MvPolynomial.support_monomial] at h
              simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at h
              subst h; simp
          · simp only [Fin.mk_one, Fin.isValue, σ, MvPolynomial.aeval_X, Matrix.cons_val_one,
              Matrix.cons_val_zero, MvPolynomial.support_X, Finset.mem_singleton] at hm₂
            subst hm₂; simp
          · simp only [Fin.reduceFinMk, Fin.isValue, σ, MvPolynomial.aeval_X,
              Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, MvPolynomial.support_X,
              Finset.mem_singleton] at hm₂
            subst hm₂; simp
        simp [ihf m₁ hm₁, h2]
    set q := σ p
    set d := q.totalDegree
    let g : Polynomial ℂ :=
      ∑ m ∈ q.support,
        Polynomial.C (q.coeff m * (-1) ^ (m 1)) * Polynomial.X ^ (m 2 + d - m 1)
    have hg_mod :
        (MvPolynomial.X 2) ^ d * q - Polynomial.aeval (MvPolynomial.X 2) g ∈ ce1Ideal := by
      have hexp : (MvPolynomial.X 2) ^ d * q - Polynomial.aeval (MvPolynomial.X 2) g =
          ∑ m ∈ q.support,
            ((MvPolynomial.X 2) ^ d * MvPolynomial.monomial m (q.coeff m) -
              MvPolynomial.C (q.coeff m * (-1) ^ (m 1)) *
                (MvPolynomial.X 2) ^ (m 2 + d - m 1)) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← q.as_sum]
        congr 1; simp [g, map_sum, MvPolynomial.algebraMap_eq]
      rw [hexp]
      refine ce1Ideal.sum_mem fun m hm ↦ ?_
      have hm0 : m 0 = 0 := hvar0 p m hm
      have hm1 : m 1 ≤ d := by
        have hle : m 1 ≤ m.sum (fun _ e ↦ e) := by
          by_cases h1 : (1 : Fin 3) ∈ m.support
          · exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h1
          · rw [Finsupp.notMem_support_iff.mp h1]; exact Nat.zero_le _
        exact hle.trans (MvPolynomial.le_totalDegree hm)
      have hdvd : (MvPolynomial.X (1 : Fin 3) * MvPolynomial.X 2 + 1) ∣
          ((MvPolynomial.X 1 * MvPolynomial.X 2) ^ (m 1) -
            ((-1 : MvPolynomial (Fin 3) ℂ) ^ (m 1))) := by
        simpa [sub_neg_eq_add] using
          sub_dvd_pow_sub_pow (MvPolynomial.X (1 : Fin 3) * MvPolynomial.X 2)
            (-1 : MvPolynomial (Fin 3) ℂ) (m 1)
      rcases hdvd with ⟨u, hu⟩
      have hterm :
          (MvPolynomial.X 2) ^ d * MvPolynomial.monomial m (q.coeff m) -
            MvPolynomial.C (q.coeff m * (-1) ^ (m 1)) * (MvPolynomial.X 2) ^ (m 2 + d - m 1) =
          MvPolynomial.C (q.coeff m) * (MvPolynomial.X 2) ^ (m 2 + d - m 1) *
            ((MvPolynomial.X 1 * MvPolynomial.X 2) ^ (m 1) -
              ((-1 : MvPolynomial (Fin 3) ℂ) ^ (m 1))) := by
        rw [MvPolynomial.monomial_eq,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Fin.prod_univ_three, hm0, pow_zero, one_mul, mul_pow,
          MvPolynomial.C_mul, MvPolynomial.C_pow, MvPolynomial.C_neg, MvPolynomial.C_1]
        have hpow : (MvPolynomial.X (2 : Fin 3) : MvPolynomial (Fin 3) ℂ) ^ d *
            (MvPolynomial.X 2) ^ (m 2) =
            (MvPolynomial.X 2) ^ (m 2 + d - m 1) * (MvPolynomial.X 2) ^ (m 1) := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        linear_combination MvPolynomial.C (q.coeff m) * (MvPolynomial.X 1) ^ (m 1) * hpow
      rw [hterm, hu, ← mul_assoc]
      exact ce1Ideal.mul_mem_right u (ce1Ideal.mul_mem_left _ ce1_mem_ideal_x2x3)
    have hψ_q : ψ q = 0 := by
      have h0 : ψ (p - q) = 0 := hker_le (hsub_mem p)
      rw [map_sub, hp, zero_sub, neg_eq_zero] at h0; exact h0
    have hψ_g : ψ (Polynomial.aeval (MvPolynomial.X 2) g) = 0 := by
      have h0 : ψ ((MvPolynomial.X 2) ^ d * q - Polynomial.aeval (MvPolynomial.X 2) g) = 0 :=
        hker_le hg_mod
      rw [map_sub, map_mul, hψ_q, mul_zero, zero_sub, neg_eq_zero] at h0; exact h0
    have hg0 : g = 0 := by
      have hcomp : ψ.comp (Polynomial.aeval (MvPolynomial.X (2 : Fin 3))) =
          Polynomial.toLaurentAlg := by
        apply Polynomial.algHom_ext
        simp [ψ, Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X]
      have htol : Polynomial.toLaurent g = 0 := by
        simpa [Polynomial.toLaurentAlg_apply, ← AlgHom.comp_apply, hcomp] using hψ_g
      exact Polynomial.toLaurent_eq_zero.mp htol
    rw [hg0, map_zero, sub_zero] at hg_mod
    have hunit_dvd : (MvPolynomial.X (1 : Fin 3) * MvPolynomial.X 2 + 1) ∣
        ((1 : MvPolynomial (Fin 3) ℂ) - (-(MvPolynomial.X 1 * MvPolynomial.X 2)) ^ d) := by
      simpa [sub_neg_eq_add, add_comm] using
        sub_dvd_pow_sub_pow (1 : MvPolynomial (Fin 3) ℂ) (-(MvPolynomial.X 1 * MvPolynomial.X 2)) d
    rcases hunit_dvd with ⟨v, hv⟩
    have hq_mem : q ∈ ce1Ideal := by
      have hdecomp : q = ((1 : MvPolynomial (Fin 3) ℂ) -
          (-(MvPolynomial.X 1 * MvPolynomial.X 2)) ^ d) * q +
          (-MvPolynomial.X 1) ^ d * ((MvPolynomial.X 2) ^ d * q) := by
        rw [← mul_assoc, ← mul_pow, neg_mul]; ring
      rw [hdecomp, hv]
      exact ce1Ideal.add_mem
        (ce1Ideal.mul_mem_right _ (ce1Ideal.mul_mem_right v ce1_mem_ideal_x2x3))
        (ce1Ideal.mul_mem_left _ hg_mod)
    rw [show p = (p - q) + q by ring]
    exact ce1Ideal.add_mem (hsub_mem p) hq_mem
  rw [hker_eq]
  exact RingHom.ker_isPrime ψ.toRingHom

/-- `(ce1Fp, ce1H1, ce1H2)` is a valid `x₃`-projection of `V(ce1Ideal)`. -/
theorem ce1_isValidX3Projection : IsValidX3Projection ce1Ideal ce1Fp ce1H1 ce1H2 := by
  rw [isValidX3Projection_iff, ce1Ideal_def]
  constructor
  · intro x hx
    rw [mem_spaceCurveLocus_pair] at hx
    rw [mem_planeCurveLocus]
    refine ⟨by simpa [ce1Fp_def, ce1F1_def] using hx.1, ?_⟩
    have h2 := hx.2
    simp only [ce1F2_def, ce1H1_def, ce1H2_def, map_add, map_sub, map_mul, map_pow, map_one,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at h2 ⊢
    linear_combination h2
  · intro x hfp _ hlft
    rw [mem_planeCurveLocus] at hfp
    rw [mem_spaceCurveLocus_pair]
    refine ⟨by simpa [ce1Fp_def, ce1F1_def] using hfp, ?_⟩
    simp only [ce1F2_def, ce1H1_def, ce1H2_def, map_add, map_sub, map_mul, map_pow, map_one,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at hlft ⊢
    linear_combination hlft

/-- `ce1Ideal` satisfies `IsAlgebraicSpaceCurve`. -/
theorem ce1_isAlgebraicSpaceCurve : IsAlgebraicSpaceCurve ce1Ideal := by
  rw [isAlgebraicSpaceCurve_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ ![(-(((n : ℂ) + 1) ^ 3 + 1)) / ((n : ℂ) + 1),
        -((n : ℂ) + 1)⁻¹, (n : ℂ) + 1]) ?_ ?_
    · intro m n hmn
      have h2 := congrFun hmn 2
      simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
      exact Nat.cast_injective (add_right_cancel h2)
    · intro n
      have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      rw [ce1Ideal_def, mem_spaceCurveLocus_pair]
      simp only [ce1F1_def, ce1F2_def, map_add, map_sub, map_mul, map_pow, map_one,
        MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      constructor <;> field_simp [hne] <;> ring
  · intro c hsub
    have hmem : (![c, 0, 0] : Fin 3 → ℂ) ∈ spaceCurveLocus ce1Ideal := hsub rfl
    rw [ce1Ideal_def, mem_spaceCurveLocus_pair] at hmem
    have h1 := hmem.1
    simp only [ce1F1_def, map_sub, map_mul, map_pow, map_one, MvPolynomial.eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h1
    norm_num at h1
  · refine ⟨ce1Fp, ?_, ?_⟩
    · rw [show MvPolynomial.rename ![0, 1] ce1Fp = ce1F1 by simp [ce1Fp_def, ce1F1_def],
        ce1Ideal_def]
      exact Ideal.subset_span (by simp)
    · have h3 : 3 ≤ MvPolynomial.degreeOf 1 ce1Fp := by
        apply le_degreeOf_one_of_eval₂_coeff_ne ce1Fp
        rw [show MvPolynomial.eval₂ Polynomial.C ![0, Polynomial.X] ce1Fp =
          Polynomial.X ^ 3 - 1 by rw [← MvPolynomial.coe_eval₂Hom]; simp [ce1Fp_def]]
        simp [Polynomial.coeff_one]
      omega
  · refine ⟨ce1ElimX3, ce1_elimX3_mem_ideal, ?_⟩
    have h3 : 3 ≤ MvPolynomial.degreeOf 1 ce1ElimX3 := by
      apply le_degreeOf_one_of_eval₂_coeff_ne ce1ElimX3
      rw [show MvPolynomial.eval₂ Polynomial.C ![0, Polynomial.X] ce1ElimX3 =
        Polynomial.X ^ 3 + 1 by rw [← MvPolynomial.coe_eval₂Hom]; simp [ce1ElimX3_def]]
      simp [Polynomial.coeff_one]
    omega

/-- Every point at infinity of the projective closure of `ce1Ideal` has the standard form
`(1 : m₂ : m₃ : 0)` (specifically, only `(1 : 0 : 0 : 0)` and `(1 : 1 : 0 : 0)`). -/
theorem ce1_hasAllInfinityPointsStandard : HasAllInfinityPointsStandard ce1Ideal := by
  rw [hasAllInfinityPointsStandard_iff]
  intro L hL v hv hv_ne hv3 hv0
  rw [mem_projectiveClosure_iff] at hL
  let F1 : MvPolynomial (Fin 4) ℂ :=
    (MvPolynomial.X 1) ^ 3 - MvPolynomial.X 0 * (MvPolynomial.X 1) ^ 2 - (MvPolynomial.X 3) ^ 3
  let F3 : MvPolynomial (Fin 4) ℂ :=
    (MvPolynomial.X 2) ^ 3 + MvPolynomial.X 0 * MvPolynomial.X 2 * MvPolynomial.X 3 +
      (MvPolynomial.X 3) ^ 3
  have hX := MvPolynomial.isHomogeneous_X ℂ (σ := Fin 4)
  have hX1p3 : ((MvPolynomial.X (1 : Fin 4) : MvPolynomial (Fin 4) ℂ) ^ 3).IsHomogeneous 3 := by
    simpa using (hX 1).pow 3
  have hX0X1p2 : (MvPolynomial.X (0 : Fin 4) *
      (MvPolynomial.X 1 : MvPolynomial (Fin 4) ℂ) ^ 2).IsHomogeneous 3 := by
    simpa using (hX 0).mul ((hX 1).pow 2)
  have hX3p3 : ((MvPolynomial.X (3 : Fin 4) : MvPolynomial (Fin 4) ℂ) ^ 3).IsHomogeneous 3 := by
    simpa using (hX 3).pow 3
  have hX2p3 : ((MvPolynomial.X (2 : Fin 4) : MvPolynomial (Fin 4) ℂ) ^ 3).IsHomogeneous 3 := by
    simpa using (hX 2).pow 3
  have hX0X2X3 : (MvPolynomial.X (0 : Fin 4) * MvPolynomial.X 2 *
      (MvPolynomial.X 3 : MvPolynomial (Fin 4) ℂ)).IsHomogeneous 3 := by
    simpa using ((hX 0).mul (hX 2)).mul (hX 3)
  have hF1_hom : F1.IsHomogeneous 3 := (hX1p3.sub hX0X1p2).sub hX3p3
  have hF3_hom : F3.IsHomogeneous 3 := (hX2p3.add hX0X2X3).add hX3p3
  have hdeh0 : TauCeti.dehomogenize (3 : Fin 4) (MvPolynomial.X 0 : MvPolynomial (Fin 4) ℂ) =
      MvPolynomial.X 0 := by
    rw [TauCeti.dehomogenize_X]; rfl
  have hdeh1 : TauCeti.dehomogenize (3 : Fin 4) (MvPolynomial.X 1 : MvPolynomial (Fin 4) ℂ) =
      MvPolynomial.X 1 := by
    rw [TauCeti.dehomogenize_X]; rfl
  have hdeh2 : TauCeti.dehomogenize (3 : Fin 4) (MvPolynomial.X 2 : MvPolynomial (Fin 4) ℂ) =
      MvPolynomial.X 2 := by
    rw [TauCeti.dehomogenize_X]; rfl
  have hdeh3 :
      TauCeti.dehomogenize (3 : Fin 4) (MvPolynomial.X 3 : MvPolynomial (Fin 4) ℂ) = 1 := by
    rw [TauCeti.dehomogenize_X]; rfl
  have hF1_deh : TauCeti.dehomogenize (3 : Fin 4) F1 ∈ ce1Ideal := by
    have heq : TauCeti.dehomogenize (3 : Fin 4) F1 = ce1F1 := by
      simp only [F1, ce1F1_def, map_sub, map_mul, map_pow, hdeh0, hdeh1, hdeh3, one_pow]
    rw [heq, ce1Ideal_def]; exact Ideal.subset_span (by simp)
  have hF3_deh : TauCeti.dehomogenize (3 : Fin 4) F3 ∈ ce1Ideal := by
    have heq : TauCeti.dehomogenize (3 : Fin 4) F3 = MvPolynomial.rename ![0, 2] ce1ElimX3 := by
      simp only [F3, ce1ElimX3_def, map_add, map_mul, map_pow, map_one, hdeh0, hdeh2, hdeh3,
        one_pow, mul_one, MvPolynomial.rename_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [heq]; exact ce1_elimX3_mem_ideal
  have hv1 : v 1 = 0 := by
    have h := hL 3 F1 hF1_hom hF1_deh v hv
    simp only [F1, map_sub, map_mul, map_pow, MvPolynomial.eval_X, hv0, hv3, zero_mul,
      zero_pow (by norm_num : 3 ≠ 0), sub_zero] at h
    exact eq_zero_of_pow_eq_zero h
  have hv2 : v 2 = 0 := by
    have h := hL 3 F3 hF3_hom hF3_deh v hv
    simp only [F3, map_add, map_mul, map_pow, MvPolynomial.eval_X, hv0, hv3, zero_mul,
      zero_pow (by norm_num : 3 ≠ 0), add_zero] at h
    exact eq_zero_of_pow_eq_zero h
  apply hv_ne; ext i; fin_cases i <;> assumption

/-! #### Explicit Convergent Puiseux Branch `ce1Branch` on `ce1Ideal` -/

private noncomputable def ce1UCoeff : ℕ → ℂ
  | 0 => Complex.I
  | n + 1 =>
    (Complex.I / 2) *
      (∑ j ∈ Finset.Ico 1 (n + 1),
        (if _ : j < n + 1 then ce1UCoeff j else 0) *
        (if _ : n + 1 - j < n + 1 then ce1UCoeff (n + 1 - j) else 0)) -
    (Complex.I / 2) *
      if 2 ≤ n then
        ∑ j ∈ Finset.range (n - 1), ∑ k ∈ Finset.range (n - 1 - j),
          (if _ : j < n + 1 then ce1UCoeff j else 0) *
          (if _ : k < n + 1 then ce1UCoeff k else 0) *
          (if _ : n - 2 - j - k < n + 1 then ce1UCoeff (n - 2 - j - k) else 0)
      else 0

private lemma ce1UCoeff_zero : ce1UCoeff 0 = Complex.I := by rw [ce1UCoeff]

private lemma ce1UCoeff_succ (n : ℕ) :
    ce1UCoeff (n + 1) =
      (Complex.I / 2) * (∑ j ∈ Finset.Ico 1 (n + 1), ce1UCoeff j * ce1UCoeff (n + 1 - j)) -
      (Complex.I / 2) *
        if 2 ≤ n then
          ∑ j ∈ Finset.range (n - 1), ∑ k ∈ Finset.range (n - 1 - j),
            ce1UCoeff j * ce1UCoeff k * ce1UCoeff (n - 2 - j - k)
        else 0 := by
  rw [ce1UCoeff]
  congr 1
  · congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Ico] at hj
    rw [dite_eq_left hj.2, dite_eq_left (by omega)]
  · congr 1; split_ifs with hn
    · refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_range] at hj hk
      rw [dite_eq_left (by omega), dite_eq_left (by omega), dite_eq_left (by omega)]
    · rfl

private noncomputable def ce1U : PowerSeries ℂ := PowerSeries.mk ce1UCoeff

private lemma ce1U_eq : ce1U ^ 2 + 1 = PowerSeries.X ^ 3 * ce1U ^ 3 := by
  ext n
  cases n with
  | zero =>
    rw [map_add, sq, PowerSeries.coeff_mul, PowerSeries.coeff_one, PowerSeries.coeff_X_pow_mul']
    simp [ce1U, ce1UCoeff_zero]
  | succ n =>
    rw [map_add, sq, PowerSeries.coeff_mul, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)), add_zero,
      PowerSeries.coeff_X_pow_mul',
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i ce1U * PowerSeries.coeff j ce1U)]
    have hsplit :
        ∑ j ∈ Finset.range (n + 2),
            PowerSeries.coeff j ce1U * PowerSeries.coeff (n + 1 - j) ce1U =
          2 * Complex.I * ce1UCoeff (n + 1) +
            ∑ j ∈ Finset.Ico 1 (n + 1), ce1UCoeff j * ce1UCoeff (n + 1 - j) := by
      rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
      simp only [ce1U, PowerSeries.coeff_mk, Nat.sub_zero, ce1UCoeff_zero]; ring
    rw [hsplit, ce1UCoeff_succ]
    have hcube : ∀ m : ℕ, PowerSeries.coeff m (ce1U ^ 3) =
        ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1 - j),
          ce1UCoeff j * ce1UCoeff k * ce1UCoeff (m - j - k) := by
      intro m
      rw [show (ce1U : PowerSeries ℂ) ^ 3 = ce1U * (ce1U * ce1U) by ring, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ PowerSeries.coeff i ce1U * PowerSeries.coeff j (ce1U * ce1U))]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i l ↦ PowerSeries.coeff i ce1U * PowerSeries.coeff l ce1U),
        Finset.mul_sum, show (m - j).succ = m + 1 - j by omega]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [ce1U, mul_assoc]
    have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
    split_ifs with h3 h2
    · rw [hcube (n + 1 - 3), show n + 1 - 3 + 1 = n - 1 by omega, show n + 1 - 3 = n - 2 by omega]
      linear_combination (∑ j ∈ Finset.Ico 1 (n + 1), ce1UCoeff j * ce1UCoeff (n + 1 - j) -
        ∑ j ∈ Finset.range (n - 1), ∑ k ∈ Finset.range (n - 1 - j),
          ce1UCoeff j * ce1UCoeff k * ce1UCoeff (n - 2 - j - k)) * hI2
    · omega
    · omega
    · linear_combination
        (∑ j ∈ Finset.Ico 1 (n + 1), ce1UCoeff j * ce1UCoeff (n + 1 - j)) * hI2

private lemma catalan_sum_range (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), catalan j * catalan (m - j) = catalan (m + 1) := by
  rw [catalan_succ',
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ catalan i * catalan j)]

private lemma catalan_le_succ (n : ℕ) : catalan n ≤ catalan (n + 1) := by
  rw [← catalan_sum_range n, Finset.sum_range_succ, Nat.sub_self, catalan_zero, mul_one]
  exact Nat.le_add_left _ _

private lemma ce1UCoeff_norm_bound :
    ∀ n : ℕ, ‖ce1UCoeff n‖ ≤
      (if n = 0 then (1 : ℝ) else (1 / 4 : ℝ) * (catalan (n - 1) : ℝ)) * (2 : ℝ) ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [ce1UCoeff_zero]
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hunif : ∀ r < n + 1, ‖ce1UCoeff r‖ ≤ (catalan r : ℝ) * (2 : ℝ) ^ r := by
        intro r hr
        have h := ih r hr
        cases r with
        | zero => simpa [catalan_zero] using h
        | succ r =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h
          have hle : (catalan r : ℝ) ≤ (catalan (r + 1) : ℝ) :=
            Nat.cast_le.mpr (catalan_le_succ r)
          have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (r + 1) := by positivity
          have hc0 : (0 : ℝ) ≤ (catalan r : ℝ) := Nat.cast_nonneg _
          nlinarith
      rw [ce1UCoeff_succ]
      have hhalf : ‖(Complex.I / 2 : ℂ)‖ = 1 / 2 := by
        rw [norm_div, Complex.norm_I, Complex.norm_ofNat]
      have hterm1 :
          ‖(Complex.I / 2) * ∑ j ∈ Finset.Ico 1 (n + 1),
              ce1UCoeff j * ce1UCoeff (n + 1 - j)‖ ≤
            (1 / 32 : ℝ) * (catalan n : ℝ) * (2 : ℝ) ^ (n + 1) := by
        rw [norm_mul, hhalf]
        have hsum :
            ‖∑ j ∈ Finset.Ico 1 (n + 1), ce1UCoeff j * ce1UCoeff (n + 1 - j)‖ ≤
              (1 / 16 : ℝ) * (2 : ℝ) ^ (n + 1) *
                ∑ j ∈ Finset.Ico 1 (n + 1), (catalan (j - 1) : ℝ) * (catalan (n - j) : ℝ) := by
          refine (norm_sum_le _ _).trans ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun j hj ↦ ?_
          simp only [Finset.mem_Ico] at hj
          have h1 := ih j hj.2
          have h2 := ih (n + 1 - j) (by omega)
          have hj0 : j ≠ 0 := by omega
          have hj1 : n + 1 - j ≠ 0 := by omega
          have hj2 : n + 1 - j - 1 = n - j := by omega
          simp only [hj0, ↓reduceIte] at h1
          simp only [hj1, ↓reduceIte, hj2] at h2
          rw [norm_mul]
          have hpow : (2 : ℝ) ^ j * (2 : ℝ) ^ (n + 1 - j) = (2 : ℝ) ^ (n + 1) := by
            rw [← pow_add, Nat.add_sub_of_le (le_of_lt hj.2)]
          have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          calc ‖ce1UCoeff j‖ * ‖ce1UCoeff (n + 1 - j)‖
              ≤ ((1 / 4 : ℝ) * (catalan (j - 1) : ℝ) * (2 : ℝ) ^ j) *
                  ((1 / 4 : ℝ) * (catalan (n - j) : ℝ) * (2 : ℝ) ^ (n + 1 - j)) := hmul
            _ = (1 / 16 : ℝ) * ((2 : ℝ) ^ j * (2 : ℝ) ^ (n + 1 - j)) *
                  ((catalan (j - 1) : ℝ) * (catalan (n - j) : ℝ)) := by ring
            _ = (1 / 16 : ℝ) * (2 : ℝ) ^ (n + 1) *
                  ((catalan (j - 1) : ℝ) * (catalan (n - j) : ℝ)) := by rw [hpow]
        have hcat :
            ∑ j ∈ Finset.Ico 1 (n + 1), (catalan (j - 1) : ℝ) * (catalan (n - j) : ℝ) ≤
              (catalan n : ℝ) := by
          cases n with
          | zero => simp [catalan_zero]
          | succ m =>
            have hshift :
                ∑ j ∈ Finset.Ico 1 (m + 2), (catalan (j - 1) : ℝ) * (catalan (m + 1 - j) : ℝ) =
                  ∑ i ∈ Finset.range (m + 1), (catalan i : ℝ) * (catalan (m - i) : ℝ) := by
              refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
              · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega
              · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Ico] at hj₁ hj₂; omega
              · intro i hi; refine ⟨i + 1, ?_, by omega⟩
                simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega
              · intro j hj; simp only [Finset.mem_Ico] at hj
                rw [show m + 1 - j = m - (j - 1) by omega]
            rw [hshift, show (∑ i ∈ Finset.range (m + 1), (catalan i : ℝ) * (catalan (m - i) : ℝ)) =
              ((∑ i ∈ Finset.range (m + 1), catalan i * catalan (m - i) : ℕ) : ℝ) by push_cast; rfl,
              catalan_sum_range m]
        have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by positivity
        nlinarith
      have hterm2 :
          ‖(Complex.I / 2) *
              (if 2 ≤ n then ∑ j ∈ Finset.range (n - 1), ∑ k ∈ Finset.range (n - 1 - j),
                ce1UCoeff j * ce1UCoeff k * ce1UCoeff (n - 2 - j - k) else 0)‖ ≤
            (1 / 16 : ℝ) * (catalan n : ℝ) * (2 : ℝ) ^ (n + 1) := by
        split_ifs with hn
        · rw [norm_mul, hhalf]
          set m := n - 2
          have hm1 : n - 1 = m + 1 := by omega
          have hsum :
              ‖∑ j ∈ Finset.range (n - 1), ∑ k ∈ Finset.range (n - 1 - j),
                  ce1UCoeff j * ce1UCoeff k * ce1UCoeff (n - 2 - j - k)‖ ≤
                (2 : ℝ) ^ m *
                  ((∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1 - j),
                    catalan j * catalan k * catalan (m - j - k) : ℕ) : ℝ) := by
            rw [hm1]; push_cast
            refine (norm_sum_le _ _).trans ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun j hj ↦ (norm_sum_le _ _).trans ?_
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun k hk ↦ ?_
            simp only [Finset.mem_range] at hj hk
            have h1 := hunif j (by omega)
            have h2 := hunif k (by omega)
            have h3 := hunif (m - j - k) (by omega)
            rw [norm_mul, norm_mul]
            have hpow : (2 : ℝ) ^ j * (2 : ℝ) ^ k * (2 : ℝ) ^ (m - j - k) = (2 : ℝ) ^ m := by
              rw [← pow_add, ← pow_add, show j + k + (m - j - k) = m by omega]
            have hmul := mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) h3
              (norm_nonneg _) (by positivity)
            calc ‖ce1UCoeff j‖ * ‖ce1UCoeff k‖ * ‖ce1UCoeff (m - j - k)‖
                ≤ ((catalan j : ℝ) * (2 : ℝ) ^ j * ((catalan k : ℝ) * (2 : ℝ) ^ k)) *
                    ((catalan (m - j - k) : ℝ) * (2 : ℝ) ^ (m - j - k)) := hmul
              _ = ((2 : ℝ) ^ j * (2 : ℝ) ^ k * (2 : ℝ) ^ (m - j - k)) *
                    ((catalan j : ℝ) * (catalan k : ℝ) * (catalan (m - j - k) : ℝ)) := by ring
              _ = (2 : ℝ) ^ m *
                    ((catalan j : ℝ) * (catalan k : ℝ) * (catalan (m - j - k) : ℝ)) := by
                  rw [hpow]
          have hcat3 :
              ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1 - j),
                  catalan j * catalan k * catalan (m - j - k) ≤ catalan n := by
            have hinner :
                ∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1 - j),
                    catalan j * catalan k * catalan (m - j - k) =
                  ∑ j ∈ Finset.range (m + 1), catalan j * catalan (m + 1 - j) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              rw [show m + 1 - j = (m - j) + 1 by omega, ← catalan_sum_range (m - j),
                Finset.mul_sum]
              exact Finset.sum_congr rfl fun k _ ↦ by ring
            have hle :
                ∑ j ∈ Finset.range (m + 1), catalan j * catalan (m + 1 - j) ≤
                  ∑ j ∈ Finset.range (m + 1 + 1), catalan j * catalan (m + 1 - j) := by
              rw [Finset.sum_range_succ (fun j ↦ catalan j * catalan (m + 1 - j)) (m + 1)]
              exact Nat.le_add_right _ _
            rw [hinner, show n = m + 2 by omega, ← catalan_sum_range (m + 1)]
            exact hle
          have hcat3R : ((∑ j ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1 - j),
              catalan j * catalan k * catalan (m - j - k) : ℕ) : ℝ) ≤ (catalan n : ℝ) :=
            Nat.cast_le.mpr hcat3
          have hpow3 : (2 : ℝ) ^ (n + 1) = 8 * (2 : ℝ) ^ m := by
            rw [show n + 1 = 3 + m by omega, pow_add]; norm_num
          have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
          rw [hpow3]; nlinarith
        · rw [mul_zero, norm_zero]; positivity
      have htri := norm_sub_le
        ((Complex.I / 2) * ∑ j ∈ Finset.Ico 1 (n + 1), ce1UCoeff j * ce1UCoeff (n + 1 - j))
        ((Complex.I / 2) * if 2 ≤ n then ∑ j ∈ Finset.range (n - 1),
          ∑ k ∈ Finset.range (n - 1 - j),
            ce1UCoeff j * ce1UCoeff k * ce1UCoeff (n - 2 - j - k) else 0)
      have hpos : (0 : ℝ) ≤ (catalan n : ℝ) * (2 : ℝ) ^ (n + 1) := by positivity
      nlinarith

private lemma ce1U_onOpenDisc : ce1U.OnOpenDisc (1 / 16 : ℝ) := by
  apply PowerSeries.IsRestricted.onOpenDisc
  rw [PowerSeries.isRestricted_iff']
  have hlim : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine squeeze_zero (fun _ ↦ mul_nonneg (norm_nonneg _) (by positivity)) (fun n ↦ ?_) hlim
  have hcat_le : (catalan n : ℝ) ≤ (4 : ℝ) ^ n := by
    have hnat : catalan n ≤ 4 ^ n := by
      have h1 : catalan n ≤ (n + 1) * catalan n := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
      rw [succ_mul_catalan_eq_centralBinom] at h1
      have h2 : n.centralBinom ≤ 2 ^ (2 * n) := by
        rw [Nat.centralBinom_eq_two_mul_choose]
        exact Nat.choose_le_two_pow (2 * n) n
      exact h1.trans (by simpa [pow_mul] using h2)
    exact_mod_cast hnat
  have hcoeff : ‖PowerSeries.coeff n ce1U‖ ≤ (8 : ℝ) ^ n := by
    simp only [ce1U, PowerSeries.coeff_mk]
    have h := ce1UCoeff_norm_bound n
    have hle :
        (if n = 0 then (1 : ℝ) else (1 / 4 : ℝ) * (catalan (n - 1) : ℝ)) ≤ (catalan n : ℝ) := by
      cases n with
      | zero => simp [catalan_zero]
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        have hm : (catalan m : ℝ) ≤ (catalan (m + 1) : ℝ) := Nat.cast_le.mpr (catalan_le_succ m)
        linarith [Nat.cast_nonneg (α := ℝ) (catalan m)]
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
    calc ‖ce1UCoeff n‖ ≤ (catalan n : ℝ) * (2 : ℝ) ^ n := h.trans (by nlinarith)
      _ ≤ (4 : ℝ) ^ n * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hcat_le hpos
      _ = (8 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  calc ‖PowerSeries.coeff n ce1U‖ * (1 / 16 : ℝ) ^ n
      ≤ (8 : ℝ) ^ n * (1 / 16 : ℝ) ^ n := mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = ((8 : ℝ) * (1 / 16 : ℝ)) ^ n := (mul_pow ..).symm
    _ = (1 / 2 : ℝ) ^ n := by norm_num

private noncomputable def ce1G2 : PowerSeries ℂ := PowerSeries.X ^ 3 * ce1U

private noncomputable def ce1G3 : PowerSeries ℂ :=
  PowerSeries.X * ce1U - PowerSeries.X ^ 4 * ce1U ^ 2

private lemma ce1G2_onOpenDisc : ce1G2.OnOpenDisc (1 / 16 : ℝ) :=
  (PowerSeries.onOpenDisc_X.pow 3).mul ce1U_onOpenDisc

private lemma ce1G3_onOpenDisc : ce1G3.OnOpenDisc (1 / 16 : ℝ) :=
  (PowerSeries.onOpenDisc_X.mul ce1U_onOpenDisc).sub
    ((PowerSeries.onOpenDisc_X.pow 4).mul (ce1U_onOpenDisc.pow 2))

private lemma radius_pos_of_onOpenDisc {g : PowerSeries ℂ} {R : ℝ} (hR : 0 < R)
    (hg : g.OnOpenDisc R) : 0 < g.radius :=
  PowerSeries.radius_pos_iff.mpr ⟨R / 2, half_pos hR,
    (PowerSeries.onOpenDisc_iff.mp hg) (R / 2) (half_pos hR) (half_lt_self hR)⟩

/-- Convergent Puiseux series `φ₂(t) = i t^{3/2} - (1/2) t³ + ...` for `ce1Branch`. -/
@[nolint defsWithUnderscore]
noncomputable def ce1Phi2 : TauCeti.puiseuxField ℂ :=
  TauCeti.puiseuxField.levelEmbedding ℂ 2 (HahnSeries.ofPowerSeries ℤ ℂ ce1G2)

/-- Convergent Puiseux series `φ₃(t) = i t^{1/2} + ...` for `ce1Branch`. -/
@[nolint defsWithUnderscore]
noncomputable def ce1Phi3 : TauCeti.puiseuxField ℂ :=
  TauCeti.puiseuxField.levelEmbedding ℂ 2 (HahnSeries.ofPowerSeries ℤ ℂ ce1G3)

/-- Explicit convergent spatial infinity branch of `ce1Ideal` with `deg(B_p) = 1 < 2 = deg(B)`. -/
@[nolint defsWithUnderscore]
noncomputable def ce1Branch : SpaceInfinityBranch where
  φ₂ := ce1Phi2
  φ₃ := ce1Phi3
  hconv₂ := (isConvergentAtZero_iff _).mpr
    ⟨2, ce1G2, radius_pos_of_onOpenDisc (by norm_num) ce1G2_onOpenDisc, rfl⟩
  hconv₃ := (isConvergentAtZero_iff _).mpr
    ⟨2, ce1G3, radius_pos_of_onOpenDisc (by norm_num) ce1G3_onOpenDisc, rfl⟩

theorem ce1Branch_φ₂ : ce1Branch.φ₂ = ce1Phi2 := by rw [ce1Branch]

theorem ce1Branch_φ₃ : ce1Branch.φ₃ = ce1Phi3 := by rw [ce1Branch]

/-- `ce1Branch` is a genuine spatial infinity branch of `V(ce1Ideal)`. -/
theorem ce1_branch_mem : IsSpaceInfinityBranchOf ce1Ideal ce1Branch := by
  rw [isSpaceInfinityBranchOf_iff]
  refine ⟨256, by norm_num, fun z hz ↦ ?_⟩
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num : (0 : ℝ) < 256) hz)
  set w : ℂ := invRoot 2 z
  have hw2 : w ^ 2 = z⁻¹ := by simpa [w] using invRoot_pow 2 hz_ne
  have hzw2 : z * w ^ 2 = 1 := by rw [hw2, mul_inv_cancel₀ hz_ne]
  have hw_lt : ‖w‖ < (1 / 16 : ℝ) := by
    have hnorm : ‖w‖ ^ 2 = ‖z‖⁻¹ := by simpa [w] using norm_invRoot_pow 2 hz_ne
    have hpow : ‖w‖ ^ 2 < (1 / 16 : ℝ) ^ 2 := by
      rw [hnorm, show (1 / 16 : ℝ) ^ 2 = (256 : ℝ)⁻¹ by norm_num]
      exact inv_strictAnti₀ (by norm_num) hz
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hpow
  let ev := PowerSeries.OnOpenDisc.evalAtHom ℂ hw_lt
  have hevX : ev ⟨PowerSeries.X, PowerSeries.OnOpenDisc.mem_subring.mpr PowerSeries.onOpenDisc_X⟩ =
      w := by rw [PowerSeries.OnOpenDisc.evalAtHom_apply]; exact PowerSeries.evalAt_X w
  set uVal : ℂ := ce1U.evalAt w
  have hevU : ev ⟨ce1U, PowerSeries.OnOpenDisc.mem_subring.mpr ce1U_onOpenDisc⟩ = uVal :=
    PowerSeries.OnOpenDisc.evalAtHom_apply hw_lt _
  have hU_rel : uVal ^ 2 + 1 = w ^ 3 * uVal ^ 3 := by
    have h := congrArg ev (Subtype.ext ce1U_eq :
      (⟨ce1U, PowerSeries.OnOpenDisc.mem_subring.mpr ce1U_onOpenDisc⟩ :
          PowerSeries.OnOpenDisc.subring ℂ (1 / 16 : ℝ)) ^ 2 + 1 =
        ⟨PowerSeries.X, PowerSeries.OnOpenDisc.mem_subring.mpr PowerSeries.onOpenDisc_X⟩ ^ 3 *
          ⟨ce1U, PowerSeries.OnOpenDisc.mem_subring.mpr ce1U_onOpenDisc⟩ ^ 3)
    simpa only [map_add, map_mul, map_pow, map_one, hevX, hevU] using h
  have hg2_val : ce1G2.evalAt w = w ^ 3 * uVal := by
    have h := congrArg ev (Subtype.ext rfl :
      (⟨ce1G2, PowerSeries.OnOpenDisc.mem_subring.mpr ce1G2_onOpenDisc⟩ :
          PowerSeries.OnOpenDisc.subring ℂ (1 / 16 : ℝ)) =
        ⟨PowerSeries.X, PowerSeries.OnOpenDisc.mem_subring.mpr PowerSeries.onOpenDisc_X⟩ ^ 3 *
          ⟨ce1U, PowerSeries.OnOpenDisc.mem_subring.mpr ce1U_onOpenDisc⟩)
    simpa only [ev, PowerSeries.OnOpenDisc.evalAtHom_apply, map_mul, map_pow, hevX, hevU] using h
  have hg3_val : ce1G3.evalAt w = w * uVal - w ^ 4 * uVal ^ 2 := by
    have h := congrArg ev (Subtype.ext rfl :
      (⟨ce1G3, PowerSeries.OnOpenDisc.mem_subring.mpr ce1G3_onOpenDisc⟩ :
          PowerSeries.OnOpenDisc.subring ℂ (1 / 16 : ℝ)) =
        ⟨PowerSeries.X, PowerSeries.OnOpenDisc.mem_subring.mpr PowerSeries.onOpenDisc_X⟩ *
          ⟨ce1U, PowerSeries.OnOpenDisc.mem_subring.mpr ce1U_onOpenDisc⟩ -
        ⟨PowerSeries.X, PowerSeries.OnOpenDisc.mem_subring.mpr PowerSeries.onOpenDisc_X⟩ ^ 4 *
          ⟨ce1U, PowerSeries.OnOpenDisc.mem_subring.mpr ce1U_onOpenDisc⟩ ^ 2)
    simpa only [ev, PowerSeries.OnOpenDisc.evalAtHom_apply, map_sub, map_mul, map_pow, hevX,
      hevU] using h
  have hr2 : branchEval ce1Branch.φ₂ z = w * uVal := by
    rw [branchEval_def, evalAtInv_eq_evalAt ce1Branch.hconv₂ rfl z, hg2_val]
    linear_combination (w * uVal) * hzw2
  have hr3 : branchEval ce1Branch.φ₃ z = z * (w * uVal) - (w * uVal) ^ 2 := by
    rw [branchEval_def, evalAtInv_eq_evalAt ce1Branch.hconv₃ rfl z, hg3_val]
    linear_combination -((w * uVal) ^ 2) * hzw2
  rw [ce1Ideal_def, mem_spaceCurveLocus_pair]
  simp only [ce1F1_def, ce1F2_def, spaceBranchCoords_def, map_add, map_sub, map_mul, map_pow,
    map_one, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, hr2, hr3]
  exact ⟨by linear_combination -uVal ^ 2 * hzw2 - hU_rel, by ring⟩

/-- All non-negative-exponent terms of `r₂(z)` vanish: `truncNonneg ce1Branch.φ₂ = 0`. -/
theorem ce1_truncNonneg_phi2 : truncNonneg ce1Branch.φ₂ = 0 := by
  apply puiseuxField_ext; intro q
  rw [puiseuxCoeff_truncNonneg, puiseuxCoeff_zero]
  split_ifs with hq
  · by_cases hd : q.den ∣ (2 : ℕ+)
    · let k : ℤ := q.num * ((2 : ℕ) / q.den : ℤ)
      have hqk : ((k : ℚ) / (2 : ℕ+)) = q := by
        have hmul : q.den * (2 / q.den) = 2 := Nat.mul_div_cancel' hd
        have hnum : (q.num : ℚ) = q * q.den := by
          rw [eq_comm, ← eq_div_iff (Nat.cast_ne_zero.mpr q.den_nz)]; exact (Rat.num_div_den q).symm
        rw [div_eq_iff (by norm_num : ((2 : ℕ+) : ℚ) ≠ 0)]
        dsimp only [k]
        rw [Int.cast_mul, hnum, show (((2 : ℕ) / q.den : ℤ) : ℚ) = ((2 / q.den : ℕ) : ℚ) by
          norm_cast, mul_assoc, ← Nat.cast_mul, hmul]; norm_num
      rw [← hqk, ce1Branch_φ₂, ce1Phi2, puiseuxCoeff_levelEmbedding_intCast_div]
      rw [← hqk] at hq
      cases hk : k with
      | ofNat m =>
        change (HahnSeries.ofPowerSeries ℤ ℂ ce1G2).coeff (m : ℤ) = 0
        rw [HahnSeries.ofPowerSeries_apply_coeff, ce1G2, PowerSeries.coeff_X_pow_mul']
        rw [hk] at hq
        have hq' : (m : ℚ) / 2 ≤ 1 := by
          simpa only [Int.ofNat_eq_natCast, Int.cast_natCast, PNat.val_ofNat,
            Nat.cast_ofNat] using hq
        have hm : m ≤ 2 := by exact_mod_cast (by linarith : (m : ℚ) ≤ 2)
        exact ite_eq_right_iff.mpr fun h ↦ by omega
      | negSucc m =>
        exact TauCeti.LaurentSeries.mem_range_ofPowerSeries_iff.mp ⟨ce1G2, rfl⟩ _
          (Int.negSucc_lt_zero m)
    · exact puiseuxCoeff_levelEmbedding_of_not_dvd 2 _ hd
  · rfl

/-- The projected plane branch `ce1Branch.toPlane` has degree `k = deg(B_p) = 1`. -/
theorem ce1_planeBranchDegree : planeBranchDegree ce1Branch.toPlane = 1 := by
  rw [planeBranchDegree_def, SpaceInfinityBranch.toPlane_φ₂, ce1_truncNonneg_phi2]
  have hdvd : ramificationIndex (0 : TauCeti.puiseuxField ℂ) ∣ 1 :=
    mem_range_levelEmbedding_iff_ramificationIndex_dvd.mp ⟨0, map_zero _⟩
  exact PNat.eq (Nat.dvd_one.mp (PNat.dvd_iff.mp hdvd))

/-- The `t^{1/2}` (`z^{1/2}`) coefficient of `ce1Branch.φ₃` is `i ≠ 0`. -/
theorem ce1_phi3_half_coeff : puiseuxCoeff ce1Branch.φ₃ (1 / 2) = Complex.I := by
  rw [show (1 / 2 : ℚ) = ((1 : ℤ) : ℚ) / (2 : ℕ+) by norm_num, ce1Branch_φ₃, ce1Phi3,
    puiseuxCoeff_levelEmbedding_intCast_div]
  change (HahnSeries.ofPowerSeries ℤ ℂ ce1G3).coeff ((1 : ℕ) : ℤ) = Complex.I
  rw [HahnSeries.ofPowerSeries_apply_coeff, ce1G3, map_sub, PowerSeries.coeff_X_pow_mul',
    ite_eq_right_iff.mpr (fun h ↦ by omega), sub_zero, PowerSeries.coeff_succ_X_mul]
  simp [ce1U, ce1UCoeff_zero]

/-- The spatial branch `ce1Branch` has degree `deg(B) = 2 > 1 = deg(B_p)`, directly disproving
Remark 6 item 1 (`deg(q₃) ≤ k = deg(B_p)`). -/
theorem ce1_branchDegree : branchDegree ce1Branch = 2 := by
  apply PNat.eq
  rw [branchDegree_def, ce1_truncNonneg_phi2]
  have h1 : ramificationIndex (0 : TauCeti.puiseuxField ℂ) = 1 := by
    simpa [planeBranchDegree_def, ce1_truncNonneg_phi2] using ce1_planeBranchDegree
  have h2_dvd : 2 ∣ (ramificationIndex (truncNonneg ce1Branch.φ₃) : ℕ) := by
    have hne : puiseuxCoeff (truncNonneg ce1Branch.φ₃) (1 / 2) ≠ 0 := by
      rw [puiseuxCoeff_truncNonneg, ite_eq_left_iff.mpr (by norm_num), ce1_phi3_half_coeff]
      exact Complex.I_ne_zero
    simpa using den_dvd_ramificationIndex hne
  have hdvd_2 : (ramificationIndex (truncNonneg ce1Branch.φ₃) : ℕ) ∣ 2 :=
    PNat.dvd_iff.mp ((ramificationIndex_truncNonneg_dvd ce1Branch.φ₃).trans
      (mem_range_levelEmbedding_iff_ramificationIndex_dvd.mp ⟨_, rfl⟩))
  rw [h1, Nat.dvd_antisymm hdvd_2 h2_dvd]; norm_num

/-- No parametric space curve `(t, q₂(t), q₃(t))` with `deg(q₃) ≤ 1 = deg(B_p)` can approach
`ce1Branch`, directly disproving Theorem 3 and Remark 6 item 1
under all standing assumptions of the paper. -/
theorem ce1_not_approachesAt_linear (q₂ q₃ : Polynomial ℂ) (hq₃ : q₃.natDegree ≤ 1) :
    ¬ ApproachesAt (paramCurveIdeal 1 q₂ q₃) ce1Branch := by
  intro happ
  obtain ⟨⟨x₀, hx₀⟩, htend⟩ := (approachesAt_iff _ _).mp happ
  set b₀ : ℂ := q₃.coeff 1
  set b₁ : ℂ := q₃.coeff 0
  have hq3_eval : ∀ t : ℂ, q₃.eval t = b₀ * t + b₁ := fun t ↦ by
    have heq : q₃ = Polynomial.C b₀ * Polynomial.X + Polynomial.C b₁ := by
      ext d; rcases d with _ | _ | d
      · simp [b₁]
      · simp [b₀]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    rw [heq]; simp
  have hne_euc : (spaceCurveEuclidean (paramCurveIdeal 1 q₂ q₃)).Nonempty :=
    ⟨WithLp.toLp 2 x₀, by simpa [mem_spaceCurveEuclidean] using hx₀⟩
  have hCpos : 0 < 1 + ‖b₀‖ := by positivity
  have hinf_bound : ∀ z : ℂ,
      ‖branchEval ce1Branch.φ₃ z - (b₀ * z + b₁)‖ ≤
        (1 + ‖b₀‖) * Metric.infDist (branchPoint ce1Branch z)
          (spaceCurveEuclidean (paramCurveIdeal 1 q₂ q₃)) := by
    intro z
    rw [← div_le_iff₀' hCpos, Metric.le_infDist hne_euc]
    intro x hx
    rw [mem_spaceCurveEuclidean, spaceCurveLocus_paramCurveIdeal] at hx
    obtain ⟨t, ht⟩ := hx
    have hx0 : x 0 = t := by simpa using (congrFun ht 0).symm
    have hx2 : x 2 = b₀ * t + b₁ := by simpa [hq3_eval t] using (congrFun ht 2).symm
    have hd0 : ‖z - t‖ ≤ dist (branchPoint ce1Branch z) x := by
      rw [dist_eq_norm]; simpa [hx0] using PiLp.norm_apply_le (branchPoint ce1Branch z - x) 0
    have hd2 : ‖branchEval ce1Branch.φ₃ z - (b₀ * t + b₁)‖ ≤ dist (branchPoint ce1Branch z) x := by
      rw [dist_eq_norm]; simpa [hx2] using PiLp.norm_apply_le (branchPoint ce1Branch z - x) 2
    rw [div_le_iff₀' hCpos, show branchEval ce1Branch.φ₃ z - (b₀ * z + b₁) =
      (branchEval ce1Branch.φ₃ z - (b₀ * t + b₁)) - b₀ * (z - t) by ring]
    calc ‖(branchEval ce1Branch.φ₃ z - (b₀ * t + b₁)) - b₀ * (z - t)‖
        ≤ ‖branchEval ce1Branch.φ₃ z - (b₀ * t + b₁)‖ + ‖b₀‖ * ‖z - t‖ :=
          (norm_sub_le _ _).trans (by rw [norm_mul])
      _ ≤ dist (branchPoint ce1Branch z) x + ‖b₀‖ * dist (branchPoint ce1Branch z) x := by gcongr
      _ = (1 + ‖b₀‖) * dist (branchPoint ce1Branch z) x := by ring
  let seq : ℕ → ℂ := fun n ↦ ((n + 1 : ℕ) : ℂ)
  have hseq_norm : Tendsto (fun n ↦ ‖seq n‖) atTop atTop := by
    have h1 : (fun n : ℕ ↦ ‖seq n‖) = fun n : ℕ ↦ (n : ℝ) + 1 := by
      ext n
      dsimp only [seq]
      rw [Complex.norm_natCast]
      push_cast; rfl
    rw [h1]
    exact Filter.tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop
  let gLin : PowerSeries ℂ := PowerSeries.C b₀ + PowerSeries.C b₁ * PowerSeries.X
  let ψ : TauCeti.puiseuxField ℂ :=
    TauCeti.puiseuxField.levelEmbedding ℂ 1 (HahnSeries.ofPowerSeries ℤ ℂ gLin)
  have hψ_conv : IsConvergentAtZero ψ :=
    (isConvergentAtZero_iff _).mpr ⟨1, gLin, radius_pos_of_onOpenDisc one_pos
      ((PowerSeries.onOpenDisc_C b₀).add
        ((PowerSeries.onOpenDisc_C b₁).mul PowerSeries.onOpenDisc_X)),
      rfl⟩
  have hψ_eval : ∀ n : ℕ, branchEval ψ (seq n) = b₀ * seq n + b₁ := fun n ↦ by
    have hne : seq n ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h1le : (1 : ℝ) ≤ ‖seq n‖ := by
      dsimp only [seq]; rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos n
    have hlt : ‖(seq n)⁻¹‖ < (2 : ℝ) := by
      rw [norm_inv]; exact lt_of_le_of_lt (inv_le_one_of_one_le₀ h1le) (by norm_num)
    rw [branchEval_def, evalAtInv_eq_evalAt hψ_conv rfl (seq n), invRoot_one hne,
      PowerSeries.OnOpenDisc.evalAt_add (PowerSeries.onOpenDisc_C b₀)
        ((PowerSeries.onOpenDisc_C b₁).mul PowerSeries.onOpenDisc_X) hlt,
      PowerSeries.OnOpenDisc.evalAt_mul (PowerSeries.onOpenDisc_C b₁) PowerSeries.onOpenDisc_X hlt,
      PowerSeries.evalAt_C, PowerSeries.evalAt_C, PowerSeries.evalAt_X]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [mul_add, mul_left_comm, mul_inv_cancel₀ hne, mul_one, mul_comm (seq n) b₀]
  have hdiff_zero :
      Tendsto (fun n ↦ branchEval ce1Branch.φ₃ (seq n) - branchEval ψ (seq n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun n ↦ (1 + ‖b₀‖) * Metric.infDist (branchPoint ce1Branch (seq n))
        (spaceCurveEuclidean (paramCurveIdeal 1 q₂ q₃))) atTop (𝓝 ((1 + ‖b₀‖) * 0)) :=
      (htend.comp (tendsto_norm_atTop_iff_cobounded.mp hseq_norm)).const_mul (1 + ‖b₀‖)
    rw [mul_zero] at hlim
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ by rw [hψ_eval n]; exact hinf_bound _) hlim
  have hcoeff := congrArg (fun f ↦ puiseuxCoeff f (1 / 2))
    (tendsto_branchEval_sub_zero_of_seq ce1Branch.hconv₃ hψ_conv hseq_norm hdiff_zero)
  rw [puiseuxCoeff_truncNonneg, puiseuxCoeff_truncNonneg,
    ite_eq_left_iff.mpr (by norm_num), ite_eq_left_iff.mpr (by norm_num),
    ce1_phi3_half_coeff, puiseuxCoeff_levelEmbedding_of_not_dvd 1 _ (by norm_num)] at hcoeff
  exact Complex.I_ne_zero hcoeff

/-- Running Theorem 3 at level `k = deg(B_p) = 1` on `ce1Ideal` with the plane
asymptote `a = 0` (`H₁ = x₁ x₂ - x₂²`, `H₂ = x₄`) uniquely outputs `(b₀, b₁) = (0, 0)`, i.e. the
line `(t, 0, 0)`, which fails to approach `ce1Branch`. -/
theorem ce1_triangular_solution_fails {n : ℕ} (hn : 1 ≤ n) (b : ℕ → ℂ) :
    (let H₁ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 * MvPolynomial.X 1 - (MvPolynomial.X 1) ^ 2
    let H₂ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 2
    ((∀ j ≤ 1, lambdaCoeff H₁ H₂ 1 1 n 0 1 (fun _ ↦ 0) b j = 0) ↔ b 0 = 0 ∧ b 1 = 0) ∧
      ¬ ApproachesAt (paramCurveIdeal 1 0 0) ce1Branch) := by
  dsimp only
  set H₁ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 * MvPolynomial.X 1 - (MvPolynomial.X 1) ^ 2
  set H₂ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 2
  have hX := MvPolynomial.isHomogeneous_X ℂ (σ := Fin 3)
  have hH₁ : H₁.IsHomogeneous 2 := ((hX 0).mul (hX 1)).sub (by simpa using (hX 1).pow 2)
  have hh2 : h2Series H₂ 1 (fun _ ↦ 0) = PowerSeries.X := by simp [h2Series_def, H₂]
  have hh1 : h1Series H₁ 1 (fun _ ↦ 0) = 0 := by
    have hmk : PowerSeries.mk (fun _ : ℕ ↦ (0 : ℂ)) = 0 := by ext s; simp
    simp [h1Series_def, H₁, hmk]
  refine ⟨?_, ce1_not_approachesAt_linear 0 0 (by simp)⟩
  rw [forall_lambdaCoeff_eq_zero_iff (d₂ := 1) (m := 0) (ψ := 0) hH₁ (hX 2)
    (by rw [rhoLead_def, hh2]; simp) (fun s hs ↦ by rw [hh2, Nat.lt_one_iff.mp hs]; simp)
    (fun s _ ↦ by rw [hh1, map_zero]) (by omega) (by rw [zero_mul, hh1])]
  constructor
  · intro h; exact ⟨by simpa using h 0 (by omega), by simpa using h 1 (by omega)⟩
  · rintro ⟨h0, h1⟩ j hj; interval_cases j <;> simpa

/-- The projected plane branch `ce1Branch.toPlane` is a genuine infinity branch of `V(ce1Fp)`. -/
theorem ce1_toPlane_mem : IsPlaneInfinityBranchOf ce1Fp ce1Branch.toPlane := by
  obtain ⟨M, hM, hmem⟩ := (isSpaceInfinityBranchOf_iff ce1Ideal ce1Branch).mp ce1_branch_mem
  obtain ⟨hfwd, -⟩ :=
    (isValidX3Projection_iff ce1Ideal ce1Fp ce1H1 ce1H2).mp ce1_isValidX3Projection
  refine (isPlaneInfinityBranchOf_iff ce1Fp ce1Branch.toPlane).mpr ⟨M, hM, fun z hz ↦ ?_⟩
  simpa [planeBranchCoords_def, spaceBranchCoords_def] using (hfwd _ (hmem z hz)).1

/-- Even with the full level-`1` Puiseux coefficients `a j = puiseuxCoeff ce1Branch.toPlane.φ₂ j`
(rather than truncating to `0`), the `k = deg(B_p) = 1` triangular system on `ce1Ideal` uniquely
outputs `(b₀, b₁) = (0, 0)`, which fails to approach `ce1Branch`. -/
theorem ce1_triangular_solution_fails_true_coeffs {n : ℕ} (hn : 1 ≤ n) (b : ℕ → ℂ) :
    (let H₁ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 * MvPolynomial.X 1 - (MvPolynomial.X 1) ^ 2
    let H₂ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 2
    let a : ℕ → ℂ := fun j ↦ puiseuxCoeff ce1Branch.toPlane.φ₂ (j : ℚ)
    ((∀ j ≤ 1, lambdaCoeff H₁ H₂ 1 1 n 0 1 a b j = 0) ↔ b 0 = 0 ∧ b 1 = 0) ∧
      ¬ ApproachesAt (paramCurveIdeal 1 0 0) ce1Branch) := by
  dsimp only
  set H₁ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 * MvPolynomial.X 1 - (MvPolynomial.X 1) ^ 2
  set H₂ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 2
  set a : ℕ → ℂ := fun j ↦ puiseuxCoeff ce1Branch.toPlane.φ₂ (j : ℚ)
  have ha0 : a 0 = 0 := by
    have h0 := congrArg (fun φ ↦ puiseuxCoeff φ 0) ce1_truncNonneg_phi2
    simpa [a, puiseuxCoeff_truncNonneg] using h0
  have ha1 : a 1 = 0 := by
    have h1 := congrArg (fun φ ↦ puiseuxCoeff φ 1) ce1_truncNonneg_phi2
    simpa [a, puiseuxCoeff_truncNonneg] using h1
  have ha2 : a 2 = 0 := by
    have hq : (2 : ℚ) = ((4 : ℤ) : ℚ) / (2 : ℕ+) := by norm_num
    rw [show a 2 = puiseuxCoeff ce1Branch.toPlane.φ₂ (2 : ℚ) from rfl,
      SpaceInfinityBranch.toPlane_φ₂, ce1Branch_φ₂, ce1Phi2, hq,
      puiseuxCoeff_levelEmbedding_intCast_div]
    change (HahnSeries.ofPowerSeries ℤ ℂ ce1G2).coeff ((4 : ℕ) : ℤ) = 0
    rw [HahnSeries.ofPowerSeries_apply_coeff, ce1G2, PowerSeries.coeff_X_pow_mul']
    have h1 : ce1U.coeff 1 = 0 := by
      rw [ce1U, PowerSeries.coeff_mk, ce1UCoeff_succ 0]
      simp
    simpa using h1
  have hX := MvPolynomial.isHomogeneous_X ℂ (σ := Fin 3)
  have hH₁ : H₁.IsHomogeneous 2 := ((hX 0).mul (hX 1)).sub (by simpa using (hX 1).pow 2)
  have hh2 : h2Series H₂ 1 a = PowerSeries.X := by simp [h2Series_def, H₂]
  have hh1_eq : h1Series H₁ 1 a = PowerSeries.mk a - PowerSeries.mk a ^ 2 := by
    simp [h1Series_def, H₁]
  have hsq : ∀ n ≤ 2, PowerSeries.coeff n (PowerSeries.mk a ^ 2) = 0 := by
    intro n hn
    rw [sq, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hfst : x.1 ≤ 2 := by omega
    interval_cases x.1
    · simp [ha0]
    · simp [ha1]
    · simp [ha2]
  have hc0 : PowerSeries.coeff 0 (h1Series H₁ 1 a) = 0 := by
    rw [hh1_eq, map_sub, PowerSeries.coeff_mk, hsq 0 (by omega), ha0, sub_zero]
  have hc1 : PowerSeries.coeff 1 (h1Series H₁ 1 a) = 0 := by
    rw [hh1_eq, map_sub, PowerSeries.coeff_mk, hsq 1 (by omega), ha1, sub_zero]
  have hc2 : PowerSeries.coeff 2 (h1Series H₁ 1 a) = 0 := by
    rw [hh1_eq, map_sub, PowerSeries.coeff_mk, hsq 2 (by omega), ha2, sub_zero]
  have hlem := (lemma_L_final hH₁ (hX 2) a b
    (fun s hs ↦ by rw [hh2, Nat.lt_one_iff.mp hs]; simp)
    (fun s hs ↦ by rw [Nat.lt_one_iff.mp hs]; exact hc0) hn).2.2.2.1
  have hlam0 : lambdaCoeff H₁ H₂ 1 1 n 0 1 a b 0 = b 0 := by
    rw [hlem 0 (by omega), rhoLead_def, rhoRhs_def, hh2]
    simp [hc1]
  have hlam1 : lambdaCoeff H₁ H₂ 1 1 n 0 1 a b 1 = b 1 := by
    rw [hlem 1 (by omega), rhoLead_def, rhoRhs_def, hh2]
    simp [hc2, PowerSeries.coeff_X]
  refine ⟨?_, ce1_not_approachesAt_linear 0 0 (by simp)⟩
  constructor
  · intro h
    exact ⟨by simpa [hlam0] using h 0 (by omega), by simpa [hlam1] using h 1 (by omega)⟩
  · rintro ⟨h0, h1⟩ j hj
    interval_cases j
    · simpa [hlam0] using h0
    · simpa [hlam1] using h1

end Papers.arxiv_2503_03390

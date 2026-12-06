module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Debarre, Chen Jiang, "Numerical
   invariants of hyper-Kähler manifolds", arXiv:2506.04177v1, https://arxiv.org/abs/2506.04177.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Complex.Hyperkahler.BinomialRiemannRoch
public import PaperLib.Geometry.Complex.Hyperkahler.CharacteristicSystem

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Involution Symmetry, Centered Expansions, and Real Roots of the HRR Polynomial

This module formalizes Section 2 of Debarre--Jiang (`arXiv:2506.04177v1`):
- **Proposition 2.1 (`\label{prop15}`)**: affine involution symmetries
  $Q_{RR, X}(-T - 4) = (-1)^n Q_{RR, X}(T)$ and $P_{RR, X}(-T - 2 n_X) = (-1)^n P_{RR, X}(T)$,
  their equivalence under rescaling $Q_{RR, X}(T) = P_{RR, X}(m_X T)$, and the negative rational
  root $-n_X$ when $n$ is odd.
- **Remark 2.2 (`\label{rema22}`, `\eqref{jc}`)**: centered expansion of $P_{RR, X}(T)$ in powers
  $(T + n_X)^{n - 2j}$, degree-$(n - 2)$ remainder bounds, sub-leading coefficient formulas, and
  recovery of $c_X$, $m_X$, and $A_X$ from the top two coefficients of $P_{RR, X}$.
- **Corollary 2.3 (`\label{coro23}`, `\eqref{prr3}`)**: explicit cubic formula for $P_{RR, X}(T)$
  when $n = 3$.
- **Remark 2.4 (`\label{en2}`)**: fourfold ($n = 2$) formula $Q_{RR, X}(T) = A_X(T^2 + 4T) + 3$,
  positivity of the discriminant $4 A_X (4 A_X - 3) > 0$, and distinct negative real roots.
- **Remark 2.5**: sixfold ($n = 3$) factorization $Q_{RR, X}(T) = (T + 2)(A_X(T^2 + 4T) + 2)$,
  criterion $A_X \ge 1 / 2$ for reality of all complex roots, and equivalence of $A_X > 1 / 2$
  with the coefficient inequality $\frac{6 a_3 a_1}{2 a_2^2} < 1$.
-/

public section

namespace Papers.arxiv_2506_04177

open ComplexManifold PaperLib PaperLib.ComplexManifold Polynomial TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold TensorProduct

/-! ### 1. Proposition 2.1: affine involution symmetry of $Q_{RR, X}$ and $P_{RR, X}$ -/

section Proposition21

/-- Equivalence of the $Q_{RR}$ and $P_{RR}$ symmetry relations under $Q(T) = P(m_X T)$ for
$m_X \neq 0$ and $n_X = 2 m_X$. -/
theorem qrr_symm_iff_hrr_symm {P Q : ℚ[X]} {mX : ℚ} (hm : mX ≠ 0)
    (hQ : Q = P.comp (Polynomial.C mX * Polynomial.X)) (n : ℕ) :
    Q.comp (-Polynomial.X - 4) = (-1 : ℚ) ^ n • Q ↔
      P.comp (-Polynomial.X - Polynomial.C (2 * (2 * mX))) = (-1 : ℚ) ^ n • P := by
  have hinter : (Polynomial.C mX * Polynomial.X).comp (-Polynomial.X - 4) =
      (-Polynomial.X - Polynomial.C (2 * (2 * mX))).comp (Polynomial.C mX * Polynomial.X) := by
    simp only [mul_comp, sub_comp, neg_comp, C_comp, X_comp]
    have h4 : Polynomial.C (2 * (2 * mX)) = 4 * Polynomial.C mX := by
      have h4' : (2 * (2 * mX) : ℚ) = 4 * mX := by ring
      rw [h4', C_mul, C_ofNat]
    rw [h4]
    ring
  have hinv_r : (Polynomial.C mX * Polynomial.X).comp (Polynomial.C mX⁻¹ * Polynomial.X) =
      Polynomial.X := by
    rw [mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hm, C_1, one_mul]
  constructor
  · intro hsym
    have h1 : (P.comp (-Polynomial.X - Polynomial.C (2 * (2 * mX)))).comp
        (Polynomial.C mX * Polynomial.X) = ((-1 : ℚ) ^ n • P).comp
          (Polynomial.C mX * Polynomial.X) := by
      calc (P.comp (-Polynomial.X - Polynomial.C (2 * (2 * mX)))).comp
              (Polynomial.C mX * Polynomial.X)
          = P.comp ((-Polynomial.X - Polynomial.C (2 * (2 * mX))).comp
              (Polynomial.C mX * Polynomial.X)) := comp_assoc _ _ _
        _ = P.comp ((Polynomial.C mX * Polynomial.X).comp (-Polynomial.X - 4)) := by rw [← hinter]
        _ = Q.comp (-Polynomial.X - 4) := by rw [hQ, comp_assoc]
        _ = (-1 : ℚ) ^ n • Q := hsym
        _ = ((-1 : ℚ) ^ n • P).comp (Polynomial.C mX * Polynomial.X) := by
              rw [hQ]; simp [smul_eq_C_mul, mul_comp]
    have h2 := congrArg (·.comp (Polynomial.C mX⁻¹ * Polynomial.X)) h1
    simpa only [comp_assoc, hinv_r, comp_X] using h2
  · intro hsym
    rw [hQ, comp_assoc, hinter, ← comp_assoc, hsym]
    simp [smul_eq_C_mul, mul_comp]

section CharacteristicSymmetry

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
  {h : IsCompactHyperkahler E X}
  {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
  {cX : ℚ} {P_RR : ℚ[X]} {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
  {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)} {mX A_X : ℚ} {Q_RR : ℚ[X]}

/-- Proposition 2.1 (`\label{prop15}`, `\eqref{symm}`): the rational polynomial $Q_{RR, X}(T)$
satisfies $Q_{RR, X}(-T - 4) = (-1)^n Q_{RR, X}(T)$. -/
theorem qrr_comp_neg_X_sub_four
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR) :
    Q_RR.comp (-Polynomial.X - 4) = (-1 : ℚ) ^ (hyperkahlerHalfDim E) • Q_RR := by
  set n := hyperkahlerHalfDim E
  have hn : Module.finrank ℂ E = 2 * n := (two_mul_hyperkahlerHalfDim_eq_finrank h).symm
  have hmap : Q_RR.map (algebraMap ℚ ℝ) = qrrPolyOfCh E X n chEven :=
    hc.qRR_map_real_eq
  have hreal := qrrPolyOfCh_comp_neg_X_sub_four E X hn chEven
  apply Polynomial.map_injective (algebraMap ℚ ℝ) (RingHom.injective (algebraMap ℚ ℝ))
  have hlhs : (Q_RR.comp (-Polynomial.X - 4)).map (algebraMap ℚ ℝ) =
      (qrrPolyOfCh E X n chEven).comp (-Polynomial.X - 4) := by
    rw [Polynomial.map_comp, hmap]
    congr 1
    simp
  have hrhs : ((-1 : ℚ) ^ n • Q_RR).map (algebraMap ℚ ℝ) =
      (-1 : ℝ) ^ n • qrrPolyOfCh E X n chEven := by
    rw [smul_eq_C_mul, smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C, hmap]
    simp
  rw [hlhs, hrhs, hreal]

/-- Proposition 2.1 (`\label{prop15}`, `\eqref{symmp}`): the Huybrechts--Riemann--Roch polynomial
satisfies $P_{RR, X}(-T - 2 n_X) = (-1)^n P_{RR, X}(T)$ where $n_X = 2 m_X$. -/
theorem hrr_comp_neg_X_sub_two_mul_nX
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR) :
    P_RR.comp (-Polynomial.X - Polynomial.C (2 * (2 * mX))) =
      (-1 : ℚ) ^ (hyperkahlerHalfDim E) • P_RR :=
  (qrr_symm_iff_hrr_symm hc.mX_pos.ne' hc.qRR_eq_comp
    (hyperkahlerHalfDim E)).mp (qrr_comp_neg_X_sub_four hc)

/-- When $n$ is odd, $-n_X = -2 m_X$ is a strictly negative rational root of $P_{RR, X}(T)$. -/
theorem hrr_isRoot_neg_nX_of_odd
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (hodd : Odd (hyperkahlerHalfDim E)) :
    P_RR.IsRoot (-(2 * mX)) ∧ -(2 * mX) < 0 :=
  ⟨isRoot_neg_of_comp_neg_X_sub_two_mul_eq_of_odd hodd (hrr_comp_neg_X_sub_two_mul_nX hc),
    neg_lt_zero.mpr (mul_pos two_pos hc.mX_pos)⟩

end CharacteristicSymmetry

end Proposition21

/-! ### 2. Remark 2.2 and Corollary 2.3: centered expansions and the $n = 3$ cubic formula -/

section Remark22AndCorollary23

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
  {h : IsCompactHyperkahler E X}
  {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
  {cX : ℚ} {P_RR : ℚ[X]} {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
  {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)} {mX A_X : ℚ} {Q_RR : ℚ[X]}

/-- Remark 2.2 (`\label{rema22}`): $P_{RR, X}(T)$ is a $\mathbb{Q}$-linear combination of
$(T + n_X)^{n - 2j}$ for $0 \le j \le \lfloor n / 2 \rfloor$. -/
theorem hrr_exists_sum_X_add_nX_pow
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR) :
    ∃ d : ℕ → ℚ, P_RR =
      ∑ j ∈ Finset.range (hyperkahlerHalfDim E / 2 + 1),
        Polynomial.C (d j) *
          (Polynomial.X + Polynomial.C (2 * mX)) ^ (hyperkahlerHalfDim E - 2 * j) :=
  exists_sum_X_add_C_pow_of_comp_neg_X_sub_two_mul_eq hc.isHyperkahlerHRR.1
    (hrr_comp_neg_X_sub_two_mul_nX hc)

/-- Remark 2.2 (`\eqref{jc}`): for $n \ge 2$, subtracting $\frac{c_X}{(2n)!}(T + n_X)^n$ from
$P_{RR, X}(T)$ leaves a polynomial of degree at most $n - 2$. -/
theorem hrr_sub_leading_X_add_nX_natDegree_le
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (hn : 2 ≤ hyperkahlerHalfDim E) :
    (P_RR - Polynomial.C (cX / ((2 * hyperkahlerHalfDim E).factorial : ℚ)) *
      (Polynomial.X + Polynomial.C (2 * mX)) ^ (hyperkahlerHalfDim E)).natDegree ≤
      hyperkahlerHalfDim E - 2 := by
  rw [← hc.isHyperkahlerHRR.2.1]
  exact natDegree_sub_leading_le_of_comp_neg_X_sub_two_mul_eq hn hc.isHyperkahlerHRR.1
    (hrr_comp_neg_X_sub_two_mul_nX hc)

/-- Remark 2.2 (`\eqref{jc}`): for $n = 1$, $P_{RR, X}(T) = \frac{c_X}{2!}(T + n_X)$. -/
theorem hrr_eq_leading_X_add_nX_of_halfDim_one
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (hn : hyperkahlerHalfDim E = 1) :
    P_RR = Polynomial.C (cX / 2) * (Polynomial.X + Polynomial.C (2 * mX)) := by
  have h1 := eq_C_mul_X_add_C_pow_of_comp_neg_X_sub_two_mul_eq_of_le_one (by omega)
    hc.isHyperkahlerHRR.1 (hrr_comp_neg_X_sub_two_mul_nX hc)
  rw [hc.isHyperkahlerHRR.2.1, hn] at h1
  simpa [Nat.factorial] using h1

/-- Sub-leading coefficient of $P_{RR, X}$: $a_{n - 1} = n \, n_X \, a_n =
\frac{n \, (2 m_X) \, c_X}{(2n)!}$. -/
theorem hrr_coeff_sub_one
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR) :
    P_RR.coeff (hyperkahlerHalfDim E - 1) =
      (hyperkahlerHalfDim E : ℚ) * (2 * mX) *
        (cX / ((2 * hyperkahlerHalfDim E).factorial : ℚ)) := by
  have hn : 1 ≤ hyperkahlerHalfDim E := hyperkahlerHalfDim_pos h
  rw [coeff_sub_one_of_comp_neg_X_sub_two_mul_eq hn hc.isHyperkahlerHRR.1
    (hrr_comp_neg_X_sub_two_mul_nX hc), hc.isHyperkahlerHRR.2.1]

/-- Sub-leading coefficient of $Q_{RR, X}$ (`\eqref{jc}`): $[T^{n - 1}] Q_{RR, X}(T) = 2 n A_X$. -/
theorem qrr_coeff_sub_one
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR) :
    Q_RR.coeff (hyperkahlerHalfDim E - 1) = 2 * (hyperkahlerHalfDim E : ℚ) * A_X := by
  have hn : 1 ≤ hyperkahlerHalfDim E := hyperkahlerHalfDim_pos h
  have hdeg : Q_RR.natDegree ≤ hyperkahlerHalfDim E := (qrrPoly_natDegree_eq hc).le
  rw [coeff_sub_one_of_comp_neg_X_sub_four_eq hn hdeg (qrr_comp_neg_X_sub_four hc),
    qrrPoly_leadingCoeff hc]

/-- Remark 2.2 (`\eqref{jc}`): for $n \ge 2$, $\deg\bigl(Q_{RR, X}(T) - A_X(T^n + 2n T^{n-1})\bigr)
\le n - 2$. -/
theorem qrr_sub_top_two_natDegree_le
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (hn : 2 ≤ hyperkahlerHalfDim E) :
    (Q_RR - Polynomial.C A_X *
      (Polynomial.X ^ (hyperkahlerHalfDim E) +
        Polynomial.C (2 * (hyperkahlerHalfDim E : ℚ)) *
          Polynomial.X ^ (hyperkahlerHalfDim E - 1))).natDegree ≤
      hyperkahlerHalfDim E - 2 := by
  set n := hyperkahlerHalfDim E
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rcases le_or_gt k n with hkn | hkn
  · rcases (by omega : k = n ∨ k = n - 1) with rfl | rfl
    · rw [coeff_sub, qrrPoly_leadingCoeff hc, coeff_C_mul, coeff_add, coeff_X_pow_self,
        coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (by omega), mul_zero, add_zero, mul_one,
        sub_self]
    · rw [coeff_sub, qrr_coeff_sub_one hc, coeff_C_mul, coeff_add, coeff_X_pow,
        ite_eq_right_iff.mpr (by omega), zero_add, coeff_C_mul, coeff_X_pow_self, mul_one]
      change 2 * (n : ℚ) * A_X - A_X * (2 * (n : ℚ)) = 0
      ring
  · have hQ0 : Q_RR.coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [qrrPoly_natDegree_eq hc]; exact hkn)
    rw [coeff_sub, hQ0, coeff_C_mul, coeff_add, coeff_X_pow, ite_eq_right_iff.mpr (by omega),
      coeff_C_mul, coeff_X_pow, ite_eq_right_iff.mpr (by omega)]
    ring

/-- Remark 2.2: the top two coefficients $a_n$ and $a_{n - 1}$ of $P_{RR, X}$ uniquely determine
$c_X$, $m_X$, and $A_X$. -/
theorem hrr_top_two_coeffs_determine_invariants
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR) :
    cX = ((2 * hyperkahlerHalfDim E).factorial : ℚ) * P_RR.coeff (hyperkahlerHalfDim E) ∧
      mX = P_RR.coeff (hyperkahlerHalfDim E - 1) /
        (2 * (hyperkahlerHalfDim E : ℚ) * P_RR.coeff (hyperkahlerHalfDim E)) ∧
      A_X = P_RR.coeff (hyperkahlerHalfDim E) * mX ^ (hyperkahlerHalfDim E) := by
  set n := hyperkahlerHalfDim E
  have hn_pos : 0 < n := hyperkahlerHalfDim_pos h
  have hfac : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc_pos : 0 < cX := hc.isFujikiConstant.1
  have han : P_RR.coeff n = cX / ((2 * n).factorial : ℚ) := hc.isHyperkahlerHRR.2.1
  have han_ne : P_RR.coeff n ≠ 0 := by rw [han]; exact div_ne_zero hc_pos.ne' hfac
  have han1 : P_RR.coeff (n - 1) = (n : ℚ) * (2 * mX) * P_RR.coeff n := by
    rw [hrr_coeff_sub_one hc, ← han]
  refine ⟨?_, ?_, ?_⟩
  · rw [han]; field_simp
  · rw [han1]
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    field_simp
  · have hcX_eq : cX = ((2 * n).factorial : ℚ) * A_X / mX ^ n := hc.cX_eq
    have hm_ne : mX ^ n ≠ 0 := pow_ne_zero n hc.mX_pos.ne'
    rw [han, hcX_eq]
    field_simp

/-- Corollary 2.3 (`\label{coro23}`, `\eqref{prr3}`): when $n = 3$, setting $n_X = 2 m_X$,
$$P_{RR, X}(T) = \frac{c_X}{720}(T + n_X)^3 + \Bigl(\frac{4}{n_X} - \frac{c_X}{720} n_X^2\Bigr)
(T + n_X).$$ -/
theorem hrr_eq_cubic_of_halfDim_three
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (hdim : hyperkahlerHalfDim E = 3) :
    let nX : ℚ := 2 * mX
    P_RR = Polynomial.C (cX / 720) * (Polynomial.X + Polynomial.C nX) ^ 3 +
      Polynomial.C (4 / nX - (cX / 720) * nX ^ 2) * (Polynomial.X + Polynomial.C nX) := by
  intro nX
  have hdeg3 : P_RR.natDegree ≤ 3 := hdim ▸ hc.isHyperkahlerHRR.1
  have hsym3 : P_RR.comp (-Polynomial.X - Polynomial.C (2 * nX)) = (-1 : ℚ) ^ 3 • P_RR :=
    hdim ▸ hrr_comp_neg_X_sub_two_mul_nX hc
  have hexp := eq_sum_X_add_C_pow_of_comp_neg_X_sub_two_mul_eq hdeg3 hsym3
  rw [show 3 / 2 + 1 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one] at hexp
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.mul_one, show 3 - 2 = 1 by decide, pow_one] at hexp
  have hd0 : (P_RR.comp (Polynomial.X - Polynomial.C nX)).coeff 3 = cX / 720 := by
    have htop : (P_RR - Polynomial.C (P_RR.coeff 3) * (Polynomial.X + Polynomial.C nX) ^ 3).coeff
        3 = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
          (natDegree_sub_leading_le_of_comp_neg_X_sub_two_mul_eq (by decide) hdeg3 hsym3)
          (by decide))
    have hmon : ((Polynomial.X + Polynomial.C nX) ^ 3).coeff 3 = 1 := by
      have hm := (monic_X_add_C nX).pow 3
      have hd : ((Polynomial.X + Polynomial.C nX) ^ 3).natDegree = 3 := by
        rw [(monic_X_add_C nX).natDegree_pow, natDegree_X_add_C, mul_one]
      simpa [hd] using hm.coeff_natDegree
    rw [coeff_sub, coeff_C_mul, hmon, mul_one, sub_eq_zero] at htop
    have hc3 : P_RR.coeff 3 = cX / 720 := by
      have hcoeff := hc.isHyperkahlerHRR.2.1
      rw [hdim] at hcoeff
      simpa [Nat.factorial] using hcoeff
    let d0 := (P_RR.comp (Polynomial.X - Polynomial.C nX)).coeff 3
    let d1 := (P_RR.comp (Polynomial.X - Polynomial.C nX)).coeff 1
    have hc1_3 : ((Polynomial.X + Polynomial.C nX)).coeff 3 = 0 :=
      coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X_add_C]; decide)
    have hexp3 := congrArg (·.coeff 3) hexp
    rw [coeff_add, coeff_C_mul, hmon, mul_one, coeff_C_mul, hc1_3, mul_zero, add_zero] at hexp3
    exact hexp3.symm.trans hc3
  let d1 := (P_RR.comp (Polynomial.X - Polynomial.C nX)).coeff 1
  have hev0 : P_RR.eval 0 = 4 := by
    have h0 := hc.isHyperkahlerHRR.2.2.1
    rw [hdim] at h0
    norm_num at h0 ⊢
    exact h0
  have hev_exp := congrArg (·.eval 0) hexp
  rw [hd0, hev0] at hev_exp
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, zero_add] at hev_exp
  have hnX_ne : nX ≠ 0 := mul_ne_zero two_ne_zero hc.mX_pos.ne'
  have hd1 : d1 = 4 / nX - (cX / 720) * nX ^ 2 := by
    field_simp [hnX_ne] at hev_exp ⊢
    linarith
  rw [hd0, show (P_RR.comp (Polynomial.X - Polynomial.C nX)).coeff 1 = d1 from rfl, hd1] at hexp
  exact hexp

end Remark22AndCorollary23

/-! ### 3. Remarks 2.4 and 2.5: real roots in dimensions $4$ ($n = 2$) and $6$ ($n = 3$) -/

section RealRootsRemarks

section AlgebraicFormulas

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
  {h : IsCompactHyperkahler E X}
  {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
  {cX : ℚ} {P_RR : ℚ[X]} {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
  {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)} {mX A_X : ℚ} {Q_RR : ℚ[X]}

/-- Remark 2.4 (`\label{en2}`): when $n = 2$, $Q_{RR, X}(T) = A_X(T^2 + 4T) + 3$. -/
theorem qrr_eq_of_halfDim_two
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (hdim : hyperkahlerHalfDim E = 2) :
    Q_RR = Polynomial.C A_X * (Polynomial.X ^ 2 + 4 * Polynomial.X) + 3 := by
  have hdeg : Q_RR.natDegree ≤ 2 := by rw [qrrPoly_natDegree_eq hc, hdim]
  have hrem := qrr_sub_top_two_natDegree_le hc (by omega : 2 ≤ hyperkahlerHalfDim E)
  rw [hdim] at hrem
  simp only [show 2 - 1 = 1 by decide, show 2 - 2 = 0 by decide, pow_one, Nat.cast_ofNat] at hrem
  have h4 : Polynomial.C ((2 : ℚ) * 2) = (4 : ℚ[X]) := by
    rw [show (2 : ℚ) * 2 = 4 by norm_num, C_ofNat]
  rw [h4] at hrem
  have hconst := eq_C_of_natDegree_le_zero hrem
  have hev := congrArg (·.eval 0) hconst
  have h0 : Q_RR.eval 0 = 3 := by
    have hz := qrrPoly_eval_zero hc
    rw [hdim] at hz
    norm_num at hz ⊢
    exact hz
  simp only [eval_sub, eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_ofNat, h0] at hev
  have hc0 : (Q_RR - Polynomial.C A_X * (Polynomial.X ^ 2 + 4 * Polynomial.X)).coeff 0 = 3 := by
    linarith
  rw [hc0, C_ofNat] at hconst
  linear_combination hconst

/-- Remark 2.5: when $n = 3$, $Q_{RR, X}(T) = (T + 2)(A_X(T^2 + 4T) + 2)$. -/
theorem qrr_eq_of_halfDim_three
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (hdim : hyperkahlerHalfDim E = 3) :
    Q_RR = (Polynomial.X + 2) *
      (Polynomial.C A_X * (Polynomial.X ^ 2 + 4 * Polynomial.X) + 2) := by
  have hdeg3 : Q_RR.natDegree ≤ 3 := by rw [qrrPoly_natDegree_eq hc, hdim]
  have hsym3 : Q_RR.comp (-Polynomial.X - Polynomial.C (2 * (2 : ℚ))) = (-1 : ℚ) ^ 3 • Q_RR := by
    have hs := hdim ▸ qrr_comp_neg_X_sub_four hc
    have h4 : (-Polynomial.X - Polynomial.C (2 * (2 : ℚ))) = -Polynomial.X - 4 := by
      have h4' : (2 * (2 : ℚ)) = 4 := by ring
      rw [h4', C_ofNat]
    rwa [h4]
  have hexp := eq_sum_X_add_C_pow_of_comp_neg_X_sub_two_mul_eq hdeg3 hsym3
  rw [show 3 / 2 + 1 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one] at hexp
  simp only [Nat.mul_zero, Nat.sub_zero, Nat.mul_one, show 3 - 2 = 1 by decide, pow_one,
    C_ofNat] at hexp
  let d0 := (Q_RR.comp (Polynomial.X - 2)).coeff 3
  let d1 := (Q_RR.comp (Polynomial.X - 2)).coeff 1
  have hmon3 : ((Polynomial.X + 2 : ℚ[X]) ^ 3).coeff 3 = 1 := by
    have hm : ((Polynomial.X + C (2 : ℚ)) ^ 3).Monic := (monic_X_add_C 2).pow 3
    have hd : ((Polynomial.X + C (2 : ℚ)) ^ 3).natDegree = 3 := by
      rw [(monic_X_add_C 2).natDegree_pow, natDegree_X_add_C, mul_one]
    have hc3 := hm.coeff_natDegree
    rw [hd] at hc3
    simpa [C_ofNat] using hc3
  have hlin3 : (Polynomial.X + 2 : ℚ[X]).coeff 3 = 0 := by
    rw [← C_ofNat (R := ℚ) 2]
    exact coeff_eq_zero_of_natDegree_lt (by rw [natDegree_X_add_C]; decide)
  have hd0 : d0 = A_X := by
    have hexp3 := congrArg (·.coeff 3) hexp
    change Q_RR.coeff 3 =
      (Polynomial.C d0 * (Polynomial.X + 2) ^ 3 + Polynomial.C d1 * (Polynomial.X + 2)).coeff 3
      at hexp3
    rw [coeff_add, coeff_C_mul, hmon3, mul_one, coeff_C_mul, hlin3, mul_zero, add_zero] at hexp3
    have hlead := qrrPoly_leadingCoeff hc
    rw [hdim] at hlead
    exact hexp3.symm.trans hlead
  have hev0 : Q_RR.eval 0 = 4 := by
    have hz := qrrPoly_eval_zero hc
    rw [hdim] at hz
    norm_num at hz ⊢
    exact hz
  have hev_exp := congrArg (·.eval 0) hexp
  change Q_RR.eval 0 =
    (Polynomial.C d0 * (Polynomial.X + 2) ^ 3 + Polynomial.C d1 * (Polynomial.X + 2)).eval 0
    at hev_exp
  rw [hd0, hev0] at hev_exp
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_ofNat, zero_add] at hev_exp
  have hd1 : d1 = 2 - 4 * A_X := by linarith
  change Q_RR = Polynomial.C d0 * (Polynomial.X + 2) ^ 3 + Polynomial.C d1 * (Polynomial.X + 2)
    at hexp
  rw [hd0, hd1] at hexp
  rw [hexp]
  simp only [C_sub, C_mul, C_ofNat]
  ring

/-- Remark 2.5: when $n = 3$, all complex roots of $Q_{RR, X}(T)$ are real if and only if the
discriminant $16 A_X^2 - 8 A_X = 8 A_X (2 A_X - 1)$ is nonnegative, i.e. $A_X \ge 1 / 2$. -/
theorem qrr_halfDim_three_all_complex_roots_real_iff
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (hdim : hyperkahlerHalfDim E = 3) :
    ((∀ z : ℂ, (Q_RR.map (algebraMap ℚ ℂ)).IsRoot z → z.im = 0) ↔
      0 ≤ 8 * A_X * (2 * A_X - 1)) ∧
    (0 ≤ 8 * A_X * (2 * A_X - 1) ↔ (1 / 2 : ℚ) ≤ A_X) := by
  have hA_pos : 0 < A_X := hc.aX_pos
  have hdisc_iff : 0 ≤ 8 * A_X * (2 * A_X - 1) ↔ (1 / 2 : ℚ) ≤ A_X := by
    constructor <;> intro h1 <;> nlinarith
  refine ⟨?_, hdisc_iff⟩
  rw [hdisc_iff, qrr_eq_of_halfDim_three hc hdim]
  constructor
  · intro hall
    by_contra hlt
    push Not at hlt
    have hnum_pos : (0 : ℝ) < (2 - 4 * (A_X : ℝ)) / (A_X : ℝ) := by
      have hA_real : (0 : ℝ) < (A_X : ℝ) := by exact_mod_cast hA_pos
      have hlt_real : (A_X : ℝ) < 1 / 2 := by
        have h1 := Rat.cast_lt (K := ℝ).mpr hlt
        push_cast at h1
        exact h1
      exact div_pos (by linarith) hA_real
    let t : ℝ := Real.sqrt ((2 - 4 * (A_X : ℝ)) / (A_X : ℝ))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr hnum_pos
    have ht_sq : t ^ 2 = (2 - 4 * (A_X : ℝ)) / (A_X : ℝ) := Real.sq_sqrt hnum_pos.le
    let z : ℂ := (-2 : ℂ) + (t : ℂ) * Complex.I
    have hroot :
        (((Polynomial.X + 2) *
          (Polynomial.C A_X * (Polynomial.X ^ 2 + 4 * Polynomial.X) + 2) : ℚ[X]).map
            (algebraMap ℚ ℂ)).IsRoot z := by
      rw [IsRoot.def]
      simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C,
        Polynomial.map_X, Polynomial.map_ofNat, eq_ratCast, eval_mul, eval_add, eval_pow, eval_C,
        eval_X, eval_ofNat]
      have hz_quad : z ^ 2 + 4 * z = -4 - (t : ℂ) ^ 2 := by
        simp only [z]
        ring_nf
        rw [Complex.I_sq]
        ring
      have hAt : (A_X : ℂ) * (t : ℂ) ^ 2 = 2 - 4 * (A_X : ℂ) := by
        have hA_ne : (A_X : ℝ) ≠ 0 := by exact_mod_cast hA_pos.ne'
        have hr : (A_X : ℝ) * t ^ 2 = 2 - 4 * (A_X : ℝ) := by
          rw [ht_sq]; field_simp
        exact_mod_cast hr
      rw [hz_quad]
      linear_combination (z + 2) * (-hAt)
    have him := hall z hroot
    have hzim : z.im = t := by simp [z]
    linarith
  · intro hge z hroot
    rw [IsRoot.def] at hroot
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C,
      Polynomial.map_X, Polynomial.map_ofNat, eq_ratCast, eval_mul, eval_add, eval_pow, eval_C,
      eval_X, eval_ofNat, mul_eq_zero] at hroot
    rcases hroot with hz1 | hz2
    · have hz : z = -2 := by linear_combination hz1
      rw [hz]; simp
    · have hnum_nonneg : (0 : ℝ) ≤ (4 * (A_X : ℝ) - 2) / (A_X : ℝ) := by
        have hA_real : (0 : ℝ) < (A_X : ℝ) := by exact_mod_cast hA_pos
        have hge_real : (1 / 2 : ℝ) ≤ (A_X : ℝ) := by
          have h1 := Rat.cast_le (K := ℝ).mpr hge
          push_cast at h1
          exact h1
        exact div_nonneg (by linarith) hA_real.le
      let s : ℝ := Real.sqrt ((4 * (A_X : ℝ) - 2) / (A_X : ℝ))
      have hs_sq : (A_X : ℝ) * s ^ 2 = 4 * (A_X : ℝ) - 2 := by
        have hA_ne : (A_X : ℝ) ≠ 0 := by exact_mod_cast hA_pos.ne'
        rw [Real.sq_sqrt hnum_nonneg]; field_simp
      have hs_sqC : (A_X : ℂ) * (s : ℂ) ^ 2 = 4 * (A_X : ℂ) - 2 := by exact_mod_cast hs_sq
      have hfac : (A_X : ℂ) * ((z + 2 - s) * (z + 2 + s)) = 0 := by
        linear_combination hz2 - hs_sqC
      have hA_neC : (A_X : ℂ) ≠ 0 := by exact_mod_cast hA_pos.ne'
      rcases mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hA_neC) with hsub | hadd
      · have hz : z = (s : ℂ) - 2 := by linear_combination hsub
        rw [hz]; simp
      · have hz : z = -(s : ℂ) - 2 := by linear_combination hadd
        rw [hz]; simp

/-- Remark 2.5: when $n = 3$, the inequality $A_X > 1 / 2$ is equivalent to the Beckmann--Song
coefficient inequality $\frac{2 \cdot 3 \, a_3 \, a_1}{(3 - 1) \, a_2^2} < 1$. -/
theorem ax_gt_half_iff_coeff_ratio_lt_one
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (hdim : hyperkahlerHalfDim E = 3) :
    (1 / 2 : ℚ) < A_X ↔
      (2 * 3 * P_RR.coeff 3 * P_RR.coeff 1) / ((3 - 1) * P_RR.coeff 2 ^ 2) < 1 := by
  have hm_pos : 0 < mX := hc.mX_pos
  have hA_pos : 0 < A_X := hc.aX_pos
  have hQ_eq := qrr_eq_of_halfDim_three hc hdim
  have hcomp := hc.qRR_eq_comp
  have hdeg3 : P_RR.natDegree ≤ 3 := hdim ▸ hc.isHyperkahlerHRR.1
  have hcoeff_rel : ∀ k ≤ 3, Q_RR.coeff k = P_RR.coeff k * mX ^ k := by
    intro k hk
    rw [hcomp]
    conv_lhs =>
      rw [as_sum_range_C_mul_X_pow' P_RR (lt_of_le_of_lt hdeg3 (Nat.lt_succ_self 3)), sum_comp]
    rw [finsetSum_coeff, Finset.sum_eq_single k]
    · simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
        coeff_C_mul_X_pow]
      simp
    · intro i _ hik
      simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
        coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr fun heq ↦ absurd heq.symm hik
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
  have hpoly : (Polynomial.X + 2) *
      (Polynomial.C A_X * (Polynomial.X ^ 2 + 4 * Polynomial.X) + 2) =
      Polynomial.C A_X * Polynomial.X ^ 3 + Polynomial.C (6 * A_X) * Polynomial.X ^ 2 +
        Polynomial.C (8 * A_X + 2) * Polynomial.X + 4 := by
    apply Polynomial.funext; intro t
    simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X, eval_ofNat]
    ring
  have hQ3 : Q_RR.coeff 3 = A_X := by
    rw [hQ_eq, hpoly]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_ofNat_succ]; norm_num
  have hQ2 : Q_RR.coeff 2 = 6 * A_X := by
    rw [hQ_eq, hpoly]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_ofNat_succ]; norm_num
  have hQ1 : Q_RR.coeff 1 = 8 * A_X + 2 := by
    rw [hQ_eq, hpoly]
    simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_ofNat_succ]; norm_num
  have ha3 : P_RR.coeff 3 = A_X / mX ^ 3 := by
    have h3 := (hcoeff_rel 3 (by decide)).symm.trans hQ3
    exact eq_div_of_mul_eq (pow_ne_zero 3 hm_pos.ne') h3
  have ha2 : P_RR.coeff 2 = (6 * A_X) / mX ^ 2 := by
    have h2 := (hcoeff_rel 2 (by decide)).symm.trans hQ2
    exact eq_div_of_mul_eq (pow_ne_zero 2 hm_pos.ne') h2
  have ha1 : P_RR.coeff 1 = (8 * A_X + 2) / mX := by
    have h1 := (hcoeff_rel 1 (by decide)).symm.trans hQ1
    rw [pow_one] at h1
    exact eq_div_of_mul_eq hm_pos.ne' h1
  have hrat : (2 * 3 * P_RR.coeff 3 * P_RR.coeff 1) / ((3 - 1) * P_RR.coeff 2 ^ 2) =
      (4 * A_X + 1) / (6 * A_X) := by
    rw [ha3, ha2, ha1]
    have hm_ne : mX ≠ 0 := hm_pos.ne'
    have hA_ne : A_X ≠ 0 := hA_pos.ne'
    field_simp
    ring
  rw [hrat, div_lt_one (by positivity)]
  constructor <;> intro h1 <;> linarith

/-- Remark 2.4 (`\label{en2}`): on any compact hyper-Kähler fourfold (`hyperkahlerHalfDim E = 2`)
satisfying `3 / 4 < A_X` (which holds by `[DHMV, Lemma 4.1]` / `[Guan, Main Theorem]`, giving
either $A_X = 25 / 32$ or $5 / 6 \le A_X \le 131 / 144$), the discriminant $4 A_X (4 A_X - 3)$ of
$Q_{RR, X}(T) = A_X(T^2 + 4T) + 3$ is strictly positive, and $Q_{RR, X}$ splits over $\mathbb{R}$
into two distinct strictly negative real roots. -/
theorem fourfold_qrr_discriminant_pos_and_distinct_neg_real_roots
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (hdim : hyperkahlerHalfDim E = 2) (hA_gt : (3 / 4 : ℚ) < A_X) :
    0 < 4 * A_X * (4 * A_X - 3) ∧
      ∃ r₁ r₂ : ℝ, r₁ < r₂ ∧ r₂ < 0 ∧
        Q_RR.map (algebraMap ℚ ℝ) =
          Polynomial.C (A_X : ℝ) * (Polynomial.X - Polynomial.C r₁) *
            (Polynomial.X - Polynomial.C r₂) := by
  have hdisc : 0 < 4 * A_X * (4 * A_X - 3) := by nlinarith [hA_gt]
  refine ⟨hdisc, ?_⟩
  have hA_real : (3 / 4 : ℝ) < (A_X : ℝ) := by
    have h1 := Rat.cast_lt (K := ℝ).mpr hA_gt
    push_cast at h1
    exact h1
  have hA_pos : (0 : ℝ) < (A_X : ℝ) := by linarith
  have hrad_pos : 0 < (4 * (A_X : ℝ) - 3) / (A_X : ℝ) :=
    div_pos (by linarith) hA_pos
  have hrad_lt4 : (4 * (A_X : ℝ) - 3) / (A_X : ℝ) < 4 := by
    rw [div_lt_iff₀ hA_pos]; linarith
  let δ : ℝ := Real.sqrt ((4 * (A_X : ℝ) - 3) / (A_X : ℝ))
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hrad_pos
  have hδ_lt2 : δ < 2 := by
    have h4 : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
    rw [h4]
    exact Real.sqrt_lt_sqrt hrad_pos.le hrad_lt4
  have hδ_sq : (A_X : ℝ) * δ ^ 2 = 4 * (A_X : ℝ) - 3 := by
    rw [Real.sq_sqrt hrad_pos.le]; field_simp [hA_pos.ne']
  refine ⟨-2 - δ, -2 + δ, by linarith, by linarith, ?_⟩
  rw [qrr_eq_of_halfDim_two hc hdim]
  apply Polynomial.funext
  intro t
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_ofNat, eq_ratCast, eval_add, eval_mul, eval_sub, eval_pow,
    eval_C, eval_X, eval_ofNat]
  linear_combination hδ_sq

end AlgebraicFormulas

end RealRootsRemarks

end Papers.arxiv_2506_04177

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinlong Tang, Guoce Xin, "Meeting a
   Challenge raised by Ekhad and Zeilberger related to Stern's Triangle", arXiv:2506.13375,
   https://arxiv.org/abs/2506.13375. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.LaurentSeries
public import Papers.arxiv_2506_13375.QuadraticSeries
public import Papers.arxiv_2506_13375.RationalReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_13375.ConditionalTransferMatrix
import TauCeti.Algebra.Polynomial.Laurent.Basic
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# Partial Fraction Decomposition of $H(x, t)$ and Constant-Term Extraction

This module formalizes the $x$-partial-fraction decomposition of the bivariate generating series
$H(x, t) \in (\mathbb{Q}[x, x^{-1}])[\![t]\!] \subset (\mathbb{Q}[x, x^{-1}])(\!(t)\!)$, the
evaluation of $\mathrm{CT}_x [x^j H(x, t)] = U_j(t) + V_j(t)$ for $j \le 0$, the repaired
constant-term formula for $\mathrm{CT}_{x, t}[t^{-9986 + i} x^j H(x, t)]$, the folded
$U_j / V_0$-coefficient representation of $\omega(10000)$, the uniqueness of the sequence $v_k$,
and two source discrepancy counterexamples, proved in Lean with standard axioms.

## Main declarations

* `Papers.«arxiv-2506.13375».omegaSeq_10000_eq_foldedSum`: folded constant-term sum for
  $\omega(10000)$ combining the conditional transfer matrix reduction with the rational reduction.
* `Papers.«arxiv-2506.13375».liftLaurentSeries`, `Papers.«arxiv-2506.13375».ctXSeries`:
  the coefficient-lifting ring homomorphism $\mathbb{Q}(\!(t)\!) \to
  (\mathbb{Q}[x, x^{-1}])(\!(t)\!)$ and the $\mathbb{Q}$-linear $x$-constant-term operator
  $(\mathbb{Q}[x, x^{-1}])(\!(t)\!) \to \mathbb{Q}(\!(t)\!)$, together with scalar extraction
  and commutativity with $\mathrm{CT}_t$.
* `Papers.«arxiv-2506.13375».varX`, `Papers.«arxiv-2506.13375».varT`,
  `Papers.«arxiv-2506.13375».litDenom460`, `Papers.«arxiv-2506.13375».erratum_H_line460_sign`,
  `Papers.«arxiv-2506.13375».erratum_H_line460_sign_nonvacuous`:
  the factored literature denominator $(x - t) A(t) (x - X)(x - X^{-1})(t x - 1)$ and Erratum 2
  showing that the negative sign in the source formula produces $-H(x, t)$.
* `Papers.«arxiv-2506.13375».pfdC1`–`pfdC4`, `Papers.«arxiv-2506.13375».invXSubT`,
  `Papers.«arxiv-2506.13375».invOneSubTX`, `Papers.«arxiv-2506.13375».invXSubX`,
  `Papers.«arxiv-2506.13375».invOneSubXX`,
  `Papers.«arxiv-2506.13375».seriesH_partial_fraction`: partial-fraction coefficients
  $C_1, C_2, C_3, C_4 \in \mathbb{Q}(\!(t)\!)$, inverse kernel series, and the exact
  partial-fraction identity for $(t^2 - 3 t + 1) H(x, t)$.
* `Papers.«arxiv-2506.13375».ctXSeries_T_mul_seriesH`: evaluation
  $\mathrm{CT}_x [x^j H(x, t)] = U_j(t) + V_j(t)$ for all $j \le 0$.
* `Papers.«arxiv-2506.13375».ctXT_single_T_mul_seriesH_eq_uCoeff_add_vCoeff`,
  `Papers.«arxiv-2506.13375».erratum_eq_ij_sign`,
  `Papers.«arxiv-2506.13375».omegaSeq_10000_eq_foldedUVSum`: repaired coefficient identity
  $u_{j, 9986 - i} + v_{9986 - i + j}$, Erratum 4 counterexample at $(i, j) = (0, -9986)$, and
  the folded representation of $\omega(10000)$.
* `Papers.«arxiv-2506.13375».vCoeff_unique`, `Papers.«arxiv-2506.13375».vCoeff_one`,
  `Papers.«arxiv-2506.13375».vCoeff_two`: uniqueness of $v_k$ from its initial data and 5th-order
  linear recurrence, plus explicit values $v_1 = -11/4$ and $v_2 = -23/4$.

## Source correspondence

* Section 4.1 (`stern_s_triangle6.tex`, lines 376-450, `\eqref{eq:omega}`):
  `omegaSeq_10000_eq_foldedSum`.
* Section 4.2 (`stern_s_triangle6.tex`, lines 458-481, `\eqref{eq:partial_fraction}`,
  `\eqref{eq:CT_result}`): `liftLaurentSeries`, `ctXSeries`, `varX`, `varT`, `litDenom460`,
  `litDenom460_eq`, `varX_sq_eq_litDenom460_mul_seriesH`, `pfdC1`–`pfdC4`, `invXSubT`,
  `invOneSubTX`, `invXSubX`, `invOneSubXX`, `denomHSeries_eq_pfd_factors`,
  `seriesH_partial_fraction`, `ctXSeries_T_mul_invXSubT`–`ctXSeries_T_mul_invOneSubXX`,
  `ctXSeries_T_mul_seriesH`, `ctXT_single_T_mul_seriesH_eq_coeff_seriesU_add_seriesV`.
* Section 4.2 (`stern_s_triangle6.tex`, lines 511-525, `\eqref{eq:ij}`): `ctT_shift_seriesV`,
  `ctXT_single_T_mul_seriesH_eq_uCoeff_add_vCoeff`, `omegaSeq_10000_eq_foldedUVSum`,
  `vCoeff_unique`, `vCoeff_one`, `vCoeff_two`.

-/

public section

namespace Papers.arxiv_2506_13375

/-! ### Folded constant-term representation of $\omega(10000)$ -/

/-- Folded constant-term expression for $\omega(10000)$ over $0 \le i \le 4$ and
$-9986 + i \le j \le 0$. -/
theorem omegaSeq_10000_eq_foldedSum :
    (omegaSeq 10000 : ℚ) =
      ∑ i ∈ Finset.Icc (0 : ℕ) 4, ∑ j ∈ Finset.Icc (-9986 + (i : ℤ)) 0,
        (foldedCoeffA i j : ℚ) *
          ctXT (HahnSeries.single (-9986 + (i : ℤ)) (LaurentPolynomial.T j) *
            (seriesH : LaurentSeries (LaurentPolynomial ℚ))) := by
  have h := congr_arg ((↑) : ℤ → ℚ) omegaSeq_10000_eq_constTerm_transferMatrixB
  push_cast at h
  exact h.trans constTerm_transferMatrixB_9986_eq_foldedSum

/-! ### Coefficient lifting and $x$-constant-term operators -/

/-- Ring embedding $\mathbb{Q}(\!(t)\!) \to (\mathbb{Q}[x, x^{-1}])(\!(t)\!)$ viewing each
$t$-coefficient as a constant Laurent polynomial in $x$. -/
noncomputable def liftLaurentSeries :
    LaurentSeries ℚ →+* LaurentSeries (LaurentPolynomial ℚ) where
  toFun f := f.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ).toAddMonoidHom
  map_one' := by
    change (1 : LaurentSeries ℚ).map
      (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ).toMonoidWithZeroHom = 1
    exact HahnSeries.map_one _
  map_mul' f g := by
    change (f * g).map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ).toNonUnitalRingHom =
      f.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ).toNonUnitalRingHom *
      g.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ).toNonUnitalRingHom
    exact HahnSeries.map_mul _
  map_zero' := by
    change (0 : LaurentSeries ℚ).map
      (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ).toZeroHom = 0
    exact HahnSeries.map_zero _
  map_add' f g := HahnSeries.map_add _

/-- Definitional unfolding of `liftLaurentSeries`. -/
theorem liftLaurentSeries_def :
    ⇑liftLaurentSeries = fun f : LaurentSeries ℚ ↦
      f.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ).toAddMonoidHom := by rfl

/-- Evaluation of `liftLaurentSeries` on a series $f \in \mathbb{Q}(\!(t)\!)$. -/
theorem liftLaurentSeries_apply (f : LaurentSeries ℚ) :
    liftLaurentSeries f =
      f.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ).toAddMonoidHom := by rfl

/-- Coefficientwise action of `liftLaurentSeries`. -/
@[simp, grind =] theorem coeff_liftLaurentSeries (f : LaurentSeries ℚ) (n : ℤ) :
    (liftLaurentSeries f).coeff n = LaurentPolynomial.C (f.coeff n) := by
  rw [liftLaurentSeries_apply, HahnSeries.map_coeff]
  rfl

/-- Action of `liftLaurentSeries` on a monomial `HahnSeries.single k q`. -/
theorem liftLaurentSeries_single (k : ℤ) (q : ℚ) :
    liftLaurentSeries (HahnSeries.single k q) =
      HahnSeries.single k (LaurentPolynomial.C q) := by
  ext n
  rw [coeff_liftLaurentSeries, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

/-- Action of `liftLaurentSeries` on $t \in \mathbb{Q}(\!(t)\!)$. -/
theorem liftLaurentSeries_laurentT :
    liftLaurentSeries laurentT = HahnSeries.single (1 : ℤ) (1 : LaurentPolynomial ℚ) := by
  rw [laurentT_def, liftLaurentSeries_single, map_one]

private lemma liftLaurentSeries_coe_powerSeries (f : PowerSeries ℚ) :
    liftLaurentSeries (f : LaurentSeries ℚ) =
      ((f.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ) :
        PowerSeries (LaurentPolynomial ℚ)) : LaurentSeries (LaurentPolynomial ℚ)) := by
  ext n
  rw [coeff_liftLaurentSeries, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs with hn
  · simp
  · rw [PowerSeries.coeff_map]

/-- The $\mathbb{Q}$-linear $x$-constant-term operator
$\mathrm{CT}_x : (\mathbb{Q}[x, x^{-1}])(\!(t)\!) \to \mathbb{Q}(\!(t)\!)$ acting
coefficientwise in $t$. -/
noncomputable def ctXSeries : LaurentSeries (LaurentPolynomial ℚ) →ₗ[ℚ] LaurentSeries ℚ where
  toFun F := F.map (constTerm ℚ).toAddMonoidHom
  map_add' F G := HahnSeries.map_add _
  map_smul' q F := by
    ext n
    rw [HahnSeries.map_coeff, HahnSeries.coeff_smul, RingHom.id_apply, HahnSeries.coeff_smul,
      HahnSeries.map_coeff]
    exact (constTerm ℚ).map_smul q (F.coeff n)

/-- Definitional unfolding of `ctXSeries`. -/
theorem ctXSeries_def :
    ⇑ctXSeries = fun F : LaurentSeries (LaurentPolynomial ℚ) ↦
      F.map (constTerm ℚ).toAddMonoidHom := by rfl

/-- Evaluation of `ctXSeries` on $F \in (\mathbb{Q}[x, x^{-1}])(\!(t)\!)$. -/
theorem ctXSeries_apply (F : LaurentSeries (LaurentPolynomial ℚ)) :
    ctXSeries F = F.map (constTerm ℚ).toAddMonoidHom := by rfl

/-- Coefficientwise action of `ctXSeries`. -/
@[simp, grind =] theorem coeff_ctXSeries (F : LaurentSeries (LaurentPolynomial ℚ)) (n : ℤ) :
    (ctXSeries F).coeff n = constTerm ℚ (F.coeff n) := by
  rw [ctXSeries_apply, HahnSeries.map_coeff]
  rfl

/-- Action of `ctXSeries` on a monomial `HahnSeries.single k p`. -/
theorem ctXSeries_single (k : ℤ) (p : LaurentPolynomial ℚ) :
    ctXSeries (HahnSeries.single k p) = HahnSeries.single k (constTerm ℚ p) := by
  ext n
  rw [coeff_ctXSeries, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

/-- Scalar-in-$t$ linearity of `ctXSeries` under left multiplication by a lifted series from
$\mathbb{Q}(\!(t)\!)$. -/
theorem ctXSeries_liftLaurentSeries_mul (c : LaurentSeries ℚ)
    (F : LaurentSeries (LaurentPolynomial ℚ)) :
    ctXSeries (liftLaurentSeries c * F) = c * ctXSeries F := by
  ext n
  rw [coeff_ctXSeries, HahnSeries.coeff_mul, HahnSeries.coeff_mul, map_sum (constTerm ℚ)]
  refine Eq.trans (Finset.sum_congr rfl fun ij _ ↦ ?_)
    (Eq.symm (Finset.sum_subset (fun ij hij ↦ ?_) (fun ij hij hnot ↦ ?_)))
  · rw [coeff_liftLaurentSeries, constTerm_apply, LaurentPolynomial.coeff_C_mul, coeff_ctXSeries,
      constTerm_apply]
  · rw [Finset.mem_antidiagonal] at hij ⊢
    refine ⟨?_, ?_, hij.2.2⟩
    · rw [HahnSeries.mem_support, coeff_liftLaurentSeries]
      intro hc0
      apply hij.1
      simpa using congr_arg (fun p : LaurentPolynomial ℚ ↦ p.coeff 0) hc0
    · rw [HahnSeries.mem_support]
      intro hF0
      apply hij.2.1
      rw [coeff_ctXSeries, hF0, map_zero]
  · rw [Finset.mem_antidiagonal] at hij hnot
    have hcF : c.coeff ij.1 = 0 ∨ (ctXSeries F).coeff ij.2 = 0 := by
      by_contra hboth
      push Not at hboth
      exact hnot ⟨(HahnSeries.mem_support _ _).mpr hboth.1,
        (HahnSeries.mem_support _ _).mpr hboth.2, hij.2.2⟩
    rcases hcF with hc0 | hF0
    · rw [hc0, zero_mul]
    · rw [hF0, mul_zero]

/-- Bivariate constant term $\mathrm{CT}_{x, t}$ equals the $t^0$-coefficient of `ctXSeries`. -/
theorem ctXT_eq_coeff_ctXSeries (F : LaurentSeries (LaurentPolynomial ℚ)) :
    ctXT F = (ctXSeries F).coeff 0 := by
  rw [ctXT_apply, coeff_ctXSeries]

/-- Reduction of $\mathrm{CT}_{x, t}[t^k x^j H(x, t)]$ to $\mathrm{CT}_t[t^k \cdot
\mathrm{CT}_x(x^j H(x, t))]$. -/
theorem ctXT_single_T_mul_seriesH_eq_coeff_ctXSeries (k j : ℤ) :
    ctXT (HahnSeries.single k (LaurentPolynomial.T j) *
      (seriesH : LaurentSeries (LaurentPolynomial ℚ))) =
    (HahnSeries.single k 1 *
      ctXSeries (HahnSeries.single 0 (LaurentPolynomial.T j) *
        (seriesH : LaurentSeries (LaurentPolynomial ℚ)))).coeff 0 := by
  have hsplit : HahnSeries.single k (LaurentPolynomial.T j) =
      liftLaurentSeries (HahnSeries.single k 1) *
        HahnSeries.single (0 : ℤ) (LaurentPolynomial.T j) := by
    rw [liftLaurentSeries_single, map_one, HahnSeries.single_mul_single, add_zero, one_mul]
  rw [hsplit, mul_assoc, ctXT_eq_coeff_ctXSeries, ctXSeries_liftLaurentSeries_mul]

/-! ### Factored denominator of $H(x, t)$ and Erratum 2 -/

/-- The Laurent variable $x$ viewed in $(\mathbb{Q}[x, x^{-1}])(\!(t)\!)$. -/
noncomputable def varX : LaurentSeries (LaurentPolynomial ℚ) :=
  HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1)

/-- Definitional unfolding of `varX`. -/
theorem varX_def : varX = HahnSeries.single (0 : ℤ) (LaurentPolynomial.T 1) := by rfl

/-- The formal indeterminate $t$ viewed in $(\mathbb{Q}[x, x^{-1}])(\!(t)\!)$. -/
noncomputable def varT : LaurentSeries (LaurentPolynomial ℚ) :=
  (HahnSeries.single 1 1 : LaurentSeries (LaurentPolynomial ℚ))

/-- Definitional unfolding of `varT`. -/
theorem varT_def : varT = (HahnSeries.single 1 1 : LaurentSeries (LaurentPolynomial ℚ)) := by rfl

private lemma liftLaurentSeries_laurentT_eq_varT : liftLaurentSeries laurentT = varT := by
  rw [liftLaurentSeries_laurentT, varT_def]

private lemma varX_mul_inv :
    varX * HahnSeries.single (0 : ℤ) (LaurentPolynomial.T (-1)) = 1 := by
  rw [varX_def, HahnSeries.single_mul_single, add_zero, ← LaurentPolynomial.T_add,
    add_neg_cancel, LaurentPolynomial.T_zero]
  rfl

private lemma varX_sq_mul_inv :
    varX ^ 2 * HahnSeries.single (0 : ℤ) (LaurentPolynomial.T (-2)) = 1 := by
  rw [sq, varX_def, HahnSeries.single_mul_single, HahnSeries.single_mul_single, add_zero,
    add_zero, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
  norm_num

private lemma coe_denomHSeries :
    (denomHSeries : LaurentSeries (LaurentPolynomial ℚ)) =
      -(HahnSeries.single (0 : ℤ) (LaurentPolynomial.T (-1)) * varT - 1) *
        (varX * varT - 1) *
        (liftLaurentSeries laurentA * varX + liftLaurentSeries laurentB +
          liftLaurentSeries laurentA * HahnSeries.single (0 : ℤ) (LaurentPolynomial.T (-1))) := by
  have hA : liftLaurentSeries laurentA = varT ^ 3 - 3 * varT ^ 2 + varT := by
    rw [laurentA_eq]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, liftLaurentSeries_laurentT_eq_varT]
  have hB : liftLaurentSeries laurentB =
      2 * varT ^ 3 - 6 * varT ^ 2 + 5 * varT - 1 := by
    rw [laurentB_eq]
    simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
      liftLaurentSeries_laurentT_eq_varT]
  rw [denomHSeries_def]
  simp only [PowerSeries.coe_mul, PowerSeries.coe_neg, PowerSeries.coe_sub, PowerSeries.coe_add,
    PowerSeries.coe_one, PowerSeries.coe_pow, PowerSeries.coe_C, PowerSeries.coe_X,
    HahnSeries.C_apply, map_ofNat]
  rw [← varX_def, ← varT_def, hA, hB]

/-- Factored denominator $(x - t) A(t) (x - X)(x - X^{-1})(t x - 1)$ appearing in the
partial-fraction formula for $H(x, t)$. -/
noncomputable def litDenom460 : LaurentSeries (LaurentPolynomial ℚ) :=
  (varX - varT) * liftLaurentSeries laurentA * (varX - liftLaurentSeries laurentX) *
    (varX - liftLaurentSeries laurentX⁻¹) * (varT * varX - 1)

/-- Definitional unfolding of `litDenom460`. -/
theorem litDenom460_def : litDenom460 =
    (varX - varT) * liftLaurentSeries laurentA * (varX - liftLaurentSeries laurentX) *
      (varX - liftLaurentSeries laurentX⁻¹) * (varT * varX - 1) := by rfl

private lemma laurentA_mul_laurentX_add_inv :
    laurentA * (laurentX + laurentX⁻¹) = -laurentB := by
  have hq := congr_arg (· * laurentX⁻¹) laurentX_quad
  rw [zero_mul, add_mul, add_mul, mul_assoc laurentA (laurentX ^ 2), sq, mul_assoc laurentX,
    mul_inv_cancel₀ laurentX_ne_zero, mul_one, mul_assoc laurentB,
    mul_inv_cancel₀ laurentX_ne_zero, mul_one] at hq
  calc laurentA * (laurentX + laurentX⁻¹)
      = (laurentA * laurentX + laurentB + laurentA * laurentX⁻¹) - laurentB := by ring
    _ = -laurentB := by rw [hq, zero_sub]

/-- Factorization identity relating `litDenom460` and $x^2 \cdot \mathrm{denomHSeries}$. -/
theorem litDenom460_eq :
    litDenom460 = varX ^ 2 * (denomHSeries : LaurentSeries (LaurentPolynomial ℚ)) := by
  rw [litDenom460_def, coe_denomHSeries]
  set invX : LaurentSeries (LaurentPolynomial ℚ) :=
    HahnSeries.single (0 : ℤ) (LaurentPolynomial.T (-1))
  have hinvX : varX * invX = 1 := varX_mul_inv
  have hquad : liftLaurentSeries laurentA * (varX - liftLaurentSeries laurentX) *
      (varX - liftLaurentSeries laurentX⁻¹) =
      varX * (liftLaurentSeries laurentA * varX + liftLaurentSeries laurentB +
        liftLaurentSeries laurentA * invX) := by
    have hXinv : liftLaurentSeries laurentX * liftLaurentSeries laurentX⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ laurentX_ne_zero, map_one]
    have hAB : liftLaurentSeries laurentA *
        (liftLaurentSeries laurentX + liftLaurentSeries laurentX⁻¹) =
        -liftLaurentSeries laurentB := by
      rw [← map_add, ← map_mul, laurentA_mul_laurentX_add_inv, map_neg]
    calc liftLaurentSeries laurentA * (varX - liftLaurentSeries laurentX) *
          (varX - liftLaurentSeries laurentX⁻¹)
        = liftLaurentSeries laurentA * varX ^ 2 -
            (liftLaurentSeries laurentA *
              (liftLaurentSeries laurentX + liftLaurentSeries laurentX⁻¹)) * varX +
            liftLaurentSeries laurentA *
              (liftLaurentSeries laurentX * liftLaurentSeries laurentX⁻¹) := by ring
      _ = liftLaurentSeries laurentA * varX ^ 2 + liftLaurentSeries laurentB * varX +
            liftLaurentSeries laurentA * 1 := by rw [hAB, hXinv]; ring
      _ = liftLaurentSeries laurentA * varX ^ 2 + liftLaurentSeries laurentB * varX +
            liftLaurentSeries laurentA * (varX * invX) := by rw [hinvX]
      _ = varX * (liftLaurentSeries laurentA * varX + liftLaurentSeries laurentB +
            liftLaurentSeries laurentA * invX) := by ring
  have hlin : varX * -(invX * varT - 1) = varX - varT := by
    calc varX * -(invX * varT - 1) = varX - (varX * invX) * varT := by ring
      _ = varX - varT := by rw [hinvX, one_mul]
  calc (varX - varT) * liftLaurentSeries laurentA * (varX - liftLaurentSeries laurentX) *
        (varX - liftLaurentSeries laurentX⁻¹) * (varT * varX - 1)
      = (varX - varT) *
          (liftLaurentSeries laurentA * (varX - liftLaurentSeries laurentX) *
            (varX - liftLaurentSeries laurentX⁻¹)) * (varT * varX - 1) := by ring
    _ = (varX * -(invX * varT - 1)) *
          (varX * (liftLaurentSeries laurentA * varX + liftLaurentSeries laurentB +
            liftLaurentSeries laurentA * invX)) * (varX * varT - 1) := by
        rw [hquad, hlin]; ring
    _ = varX ^ 2 * (-(invX * varT - 1) * (varX * varT - 1) *
          (liftLaurentSeries laurentA * varX + liftLaurentSeries laurentB +
            liftLaurentSeries laurentA * invX)) := by ring

/-- Multiplicative relation $x^2 = \mathrm{litDenom460} \cdot H(x, t)$. -/
theorem varX_sq_eq_litDenom460_mul_seriesH :
    varX ^ 2 = litDenom460 * (seriesH : LaurentSeries (LaurentPolynomial ℚ)) := by
  rw [litDenom460_eq, mul_assoc, ← PowerSeries.coe_mul, denomHSeries_mul_seriesH,
    PowerSeries.coe_one, mul_one]

/-- Erratum counterexample for the factored formula for $H(x, t)$: any series $H_{\mathrm{lit}}$
satisfying $\mathrm{litDenom460} \cdot H_{\mathrm{lit}} = -x^2$ equals $-H(x, t)$ and has
constant term $-1$ rather than $1$. -/
theorem erratum_H_line460_sign (H_lit : LaurentSeries (LaurentPolynomial ℚ))
    (h_lit : litDenom460 * H_lit = -varX ^ 2) :
    H_lit = -(seriesH : LaurentSeries (LaurentPolynomial ℚ)) ∧
      (H_lit.coeff 0).coeff 0 = -1 ∧
      ((seriesH : LaurentSeries (LaurentPolynomial ℚ)).coeff 0).coeff 0 = 1 ∧
      H_lit ≠ (seriesH : LaurentSeries (LaurentPolynomial ℚ)) ∧
      (denomHSeries : LaurentSeries (LaurentPolynomial ℚ)) * H_lit = -1 := by
  set invX2 : LaurentSeries (LaurentPolynomial ℚ) :=
    HahnSeries.single (0 : ℤ) (LaurentPolynomial.T (-2))
  have hinvX2 : varX ^ 2 * invX2 = 1 := varX_sq_mul_inv
  have hden : (denomHSeries : LaurentSeries (LaurentPolynomial ℚ)) * H_lit = -1 := by
    have hmul := congr_arg (invX2 * ·) h_lit
    rw [litDenom460_eq, ← mul_assoc, ← mul_assoc, mul_comm invX2 (varX ^ 2), hinvX2, one_mul,
      mul_neg, mul_comm invX2 (varX ^ 2), hinvX2] at hmul
    exact hmul
  have hHlit : H_lit = -(seriesH : LaurentSeries (LaurentPolynomial ℚ)) := by
    have hmul := congr_arg ((seriesH : LaurentSeries (LaurentPolynomial ℚ)) * ·) hden
    rw [← mul_assoc, ← PowerSeries.coe_mul, seriesH_mul_denomHSeries, PowerSeries.coe_one,
      one_mul, mul_neg, mul_one] at hmul
    exact hmul
  have hH0 : ((seriesH : LaurentSeries (LaurentPolynomial ℚ)).coeff 0).coeff 0 = 1 := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, LaurentSeries.coeff_coe_powerSeries,
      PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_seriesH, LaurentPolynomial.coeff_one]
    norm_num
  have hlit0 : (H_lit.coeff 0).coeff 0 = -1 := by
    rw [hHlit, HahnSeries.coeff_neg, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, hH0]
  have hne : H_lit ≠ (seriesH : LaurentSeries (LaurentPolynomial ℚ)) := by
    intro heq
    have hc := congr_arg (fun F : LaurentSeries (LaurentPolynomial ℚ) ↦ (F.coeff 0).coeff 0) heq
    rw [hlit0, hH0] at hc
    norm_num at hc
  exact ⟨hHlit, hlit0, hH0, hne, hden⟩

/-- Unconditional existence witness for the hypothesis of `erratum_H_line460_sign`. -/
theorem erratum_H_line460_sign_nonvacuous :
    ∃ H_lit : LaurentSeries (LaurentPolynomial ℚ), litDenom460 * H_lit = -varX ^ 2 :=
  ⟨-(seriesH : LaurentSeries (LaurentPolynomial ℚ)),
    by rw [mul_neg, ← varX_sq_eq_litDenom460_mul_seriesH]⟩

/-! ### Partial fraction coefficients, inverse kernels, and decomposition of $H(x, t)$ -/

/-- First partial-fraction coefficient $C_1 = X t / ((1 - t^2)(X - t)(X t - 1))$. -/
noncomputable def pfdC1 : LaurentSeries ℚ :=
  (laurentX * laurentT) /
    ((1 - laurentT ^ 2) * (laurentX - laurentT) * (laurentX * laurentT - 1))

/-- Definitional unfolding of `pfdC1`. -/
theorem pfdC1_def : pfdC1 = (laurentX * laurentT) /
    ((1 - laurentT ^ 2) * (laurentX - laurentT) * (laurentX * laurentT - 1)) := by rfl

/-- Second partial-fraction coefficient $C_2 = X / ((1 - t^2)(X - t)(X t - 1))$. -/
noncomputable def pfdC2 : LaurentSeries ℚ :=
  laurentX / ((1 - laurentT ^ 2) * (laurentX - laurentT) * (laurentX * laurentT - 1))

/-- Definitional unfolding of `pfdC2`. -/
theorem pfdC2_def : pfdC2 =
    laurentX / ((1 - laurentT ^ 2) * (laurentX - laurentT) * (laurentX * laurentT - 1)) := by
  rfl

/-- Third partial-fraction coefficient $C_3 = X^3 / (t (X - t)(X^2 - 1)(X t - 1))$. -/
noncomputable def pfdC3 : LaurentSeries ℚ :=
  laurentX ^ 3 /
    (laurentT * (laurentX - laurentT) * (laurentX ^ 2 - 1) * (laurentX * laurentT - 1))

/-- Definitional unfolding of `pfdC3`. -/
theorem pfdC3_def : pfdC3 = laurentX ^ 3 /
    (laurentT * (laurentX - laurentT) * (laurentX ^ 2 - 1) * (laurentX * laurentT - 1)) := by rfl

/-- Fourth partial-fraction coefficient $C_4 = X^2 / (t (X - t)(X^2 - 1)(X t - 1))$. -/
noncomputable def pfdC4 : LaurentSeries ℚ :=
  laurentX ^ 2 /
    (laurentT * (laurentX - laurentT) * (laurentX ^ 2 - 1) * (laurentX * laurentT - 1))

/-- Definitional unfolding of `pfdC4`. -/
theorem pfdC4_def : pfdC4 = laurentX ^ 2 /
    (laurentT * (laurentX - laurentT) * (laurentX ^ 2 - 1) * (laurentX * laurentT - 1)) := by rfl

/-- Formal series inverse $(x - t)^{-1} = x^{-1} (1 - x^{-1} t)^{-1}$ in
$(\mathbb{Q}[x, x^{-1}])(\!(t)\!)$. -/
noncomputable def invXSubT : LaurentSeries (LaurentPolynomial ℚ) :=
  HahnSeries.single 0 (LaurentPolynomial.T (-1)) *
    ((PowerSeries.invOfUnit
      (1 - PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X) 1 :
      PowerSeries (LaurentPolynomial ℚ)) : LaurentSeries (LaurentPolynomial ℚ))

/-- Definitional unfolding of `invXSubT`. -/
theorem invXSubT_def : invXSubT =
    HahnSeries.single 0 (LaurentPolynomial.T (-1)) *
      ((PowerSeries.invOfUnit
        (1 - PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X) 1 :
        PowerSeries (LaurentPolynomial ℚ)) : LaurentSeries (LaurentPolynomial ℚ)) := by rfl

/-- Formal series inverse $(1 - t x)^{-1}$ in $(\mathbb{Q}[x, x^{-1}])(\!(t)\!)$. -/
noncomputable def invOneSubTX : LaurentSeries (LaurentPolynomial ℚ) :=
  ((PowerSeries.invOfUnit
    (1 - PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X) 1 :
    PowerSeries (LaurentPolynomial ℚ)) : LaurentSeries (LaurentPolynomial ℚ))

/-- Definitional unfolding of `invOneSubTX`. -/
theorem invOneSubTX_def : invOneSubTX =
    ((PowerSeries.invOfUnit
      (1 - PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X) 1 :
      PowerSeries (LaurentPolynomial ℚ)) : LaurentSeries (LaurentPolynomial ℚ)) := by rfl

/-- Formal series inverse $(x - X(t))^{-1} = x^{-1} (1 - x^{-1} X(t))^{-1}$ in
$(\mathbb{Q}[x, x^{-1}])(\!(t)\!)$. -/
noncomputable def invXSubX : LaurentSeries (LaurentPolynomial ℚ) :=
  HahnSeries.single 0 (LaurentPolynomial.T (-1)) *
    ((PowerSeries.invOfUnit
      (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
        (seriesX.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ) :
          PowerSeries (LaurentPolynomial ℚ))) 1 :
      PowerSeries (LaurentPolynomial ℚ)) : LaurentSeries (LaurentPolynomial ℚ))

/-- Definitional unfolding of `invXSubX`. -/
theorem invXSubX_def : invXSubX =
    HahnSeries.single 0 (LaurentPolynomial.T (-1)) *
      ((PowerSeries.invOfUnit
        (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
          (seriesX.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ) :
            PowerSeries (LaurentPolynomial ℚ))) 1 :
        PowerSeries (LaurentPolynomial ℚ)) : LaurentSeries (LaurentPolynomial ℚ)) := by rfl

/-- Formal series inverse $(1 - x X(t))^{-1}$ in $(\mathbb{Q}[x, x^{-1}])(\!(t)\!)$. -/
noncomputable def invOneSubXX : LaurentSeries (LaurentPolynomial ℚ) :=
  ((PowerSeries.invOfUnit
    (1 - PowerSeries.C (LaurentPolynomial.T 1) *
      (seriesX.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ) :
        PowerSeries (LaurentPolynomial ℚ))) 1 :
    PowerSeries (LaurentPolynomial ℚ)) : LaurentSeries (LaurentPolynomial ℚ))

/-- Definitional unfolding of `invOneSubXX`. -/
theorem invOneSubXX_def : invOneSubXX =
    ((PowerSeries.invOfUnit
      (1 - PowerSeries.C (LaurentPolynomial.T 1) *
        (seriesX.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ) :
          PowerSeries (LaurentPolynomial ℚ))) 1 :
      PowerSeries (LaurentPolynomial ℚ)) : LaurentSeries (LaurentPolynomial ℚ)) := by rfl

private lemma constantCoeff_map_seriesX :
    PowerSeries.constantCoeff
      (seriesX.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ)) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map, coeff_zero_seriesX,
    map_zero]

private lemma coe_map_seriesX_eq_liftX :
    ((seriesX.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ) :
      PowerSeries (LaurentPolynomial ℚ)) : LaurentSeries (LaurentPolynomial ℚ)) =
      liftLaurentSeries laurentX := by
  rw [laurentX_def, liftLaurentSeries_coe_powerSeries]

/-- Multiplicative inverse identity $(x - t) \cdot \mathrm{invXSubT} = 1$. -/
theorem varX_sub_varT_mul_invXSubT : (varX - varT) * invXSubT = 1 := by
  have hc : PowerSeries.constantCoeff
      (1 - PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X) =
      ((1 : (LaurentPolynomial ℚ)ˣ) : LaurentPolynomial ℚ) := by
    rw [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
      mul_zero, sub_zero]
    rfl
  have hmul : ((1 - PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X :
        PowerSeries (LaurentPolynomial ℚ)) : LaurentSeries (LaurentPolynomial ℚ)) *
      ((PowerSeries.invOfUnit
        (1 - PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X) 1 :
        PowerSeries (LaurentPolynomial ℚ)) : LaurentSeries (LaurentPolynomial ℚ)) = 1 := by
    rw [← PowerSeries.coe_mul, PowerSeries.mul_invOfUnit _ 1 hc, PowerSeries.coe_one]
  have hfac : varX - varT =
      varX * ((1 - PowerSeries.C (LaurentPolynomial.T (-1)) * PowerSeries.X :
        PowerSeries (LaurentPolynomial ℚ)) : LaurentSeries (LaurentPolynomial ℚ)) := by
    simp only [PowerSeries.coe_sub, PowerSeries.coe_one, PowerSeries.coe_mul, PowerSeries.coe_C,
      PowerSeries.coe_X, HahnSeries.C_apply, ← varT_def]
    calc varX - varT
        = varX * 1 - (varX * HahnSeries.single 0 (LaurentPolynomial.T (-1))) * varT := by
          rw [varX_mul_inv, mul_one, one_mul]
      _ = varX * (1 - HahnSeries.single 0 (LaurentPolynomial.T (-1)) * varT) := by ring
  rw [invXSubT_def, hfac, mul_left_comm, mul_assoc varX, hmul, mul_one, mul_comm, varX_mul_inv]

/-- Multiplicative inverse identity $(1 - t x) \cdot \mathrm{invOneSubTX} = 1$. -/
theorem one_sub_varT_mul_varX_mul_invOneSubTX : (1 - varT * varX) * invOneSubTX = 1 := by
  have hc : PowerSeries.constantCoeff
      (1 - PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X) =
      ((1 : (LaurentPolynomial ℚ)ˣ) : LaurentPolynomial ℚ) := by
    rw [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
      mul_zero, sub_zero]
    rfl
  have hmul : ((1 - PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X :
        PowerSeries (LaurentPolynomial ℚ)) : LaurentSeries (LaurentPolynomial ℚ)) *
      invOneSubTX = 1 := by
    rw [invOneSubTX_def, ← PowerSeries.coe_mul, PowerSeries.mul_invOfUnit _ 1 hc,
      PowerSeries.coe_one]
  have hfac : (1 - varT * varX : LaurentSeries (LaurentPolynomial ℚ)) =
      ((1 - PowerSeries.C (LaurentPolynomial.T 1) * PowerSeries.X :
        PowerSeries (LaurentPolynomial ℚ)) : LaurentSeries (LaurentPolynomial ℚ)) := by
    simp only [PowerSeries.coe_sub, PowerSeries.coe_one, PowerSeries.coe_mul, PowerSeries.coe_C,
      PowerSeries.coe_X, HahnSeries.C_apply, ← varX_def, ← varT_def]
    ring
  rw [hfac, hmul]

/-- Multiplicative inverse identity $(x - X(t)) \cdot \mathrm{invXSubX} = 1$. -/
theorem varX_sub_liftX_mul_invXSubX :
    (varX - liftLaurentSeries laurentX) * invXSubX = 1 := by
  have hc : PowerSeries.constantCoeff
      (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
        (seriesX.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ))) =
      ((1 : (LaurentPolynomial ℚ)ˣ) : LaurentPolynomial ℚ) := by
    rw [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, constantCoeff_map_seriesX,
      mul_zero, sub_zero]
    rfl
  have hmul : ((1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
        (seriesX.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ)) :
        PowerSeries (LaurentPolynomial ℚ)) : LaurentSeries (LaurentPolynomial ℚ)) *
      ((PowerSeries.invOfUnit
        (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
          (seriesX.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ))) 1 :
        PowerSeries (LaurentPolynomial ℚ)) : LaurentSeries (LaurentPolynomial ℚ)) = 1 := by
    rw [← PowerSeries.coe_mul, PowerSeries.mul_invOfUnit _ 1 hc, PowerSeries.coe_one]
  have hfac : varX - liftLaurentSeries laurentX =
      varX * ((1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
        (seriesX.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ)) :
        PowerSeries (LaurentPolynomial ℚ)) : LaurentSeries (LaurentPolynomial ℚ)) := by
    simp only [PowerSeries.coe_sub, PowerSeries.coe_one, PowerSeries.coe_mul, PowerSeries.coe_C,
      HahnSeries.C_apply, coe_map_seriesX_eq_liftX]
    calc varX - liftLaurentSeries laurentX
        = varX * 1 -
            (varX * HahnSeries.single 0 (LaurentPolynomial.T (-1))) *
              liftLaurentSeries laurentX := by
          rw [varX_mul_inv, mul_one, one_mul]
      _ = varX * (1 - HahnSeries.single 0 (LaurentPolynomial.T (-1)) *
            liftLaurentSeries laurentX) := by ring
  rw [invXSubX_def, hfac, mul_left_comm, mul_assoc varX, hmul, mul_one, mul_comm, varX_mul_inv]

/-- Multiplicative inverse identity $(1 - x X(t)) \cdot \mathrm{invOneSubXX} = 1$. -/
theorem one_sub_varX_mul_liftX_mul_invOneSubXX :
    (1 - varX * liftLaurentSeries laurentX) * invOneSubXX = 1 := by
  have hc : PowerSeries.constantCoeff
      (1 - PowerSeries.C (LaurentPolynomial.T 1) *
        (seriesX.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ))) =
      ((1 : (LaurentPolynomial ℚ)ˣ) : LaurentPolynomial ℚ) := by
    rw [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, constantCoeff_map_seriesX,
      mul_zero, sub_zero]
    rfl
  have hmul : ((1 - PowerSeries.C (LaurentPolynomial.T 1) *
        (seriesX.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ)) :
        PowerSeries (LaurentPolynomial ℚ)) : LaurentSeries (LaurentPolynomial ℚ)) *
      invOneSubXX = 1 := by
    rw [invOneSubXX_def, ← PowerSeries.coe_mul, PowerSeries.mul_invOfUnit _ 1 hc,
      PowerSeries.coe_one]
  have hfac : 1 - varX * liftLaurentSeries laurentX =
      ((1 - PowerSeries.C (LaurentPolynomial.T 1) *
        (seriesX.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ)) :
        PowerSeries (LaurentPolynomial ℚ)) : LaurentSeries (LaurentPolynomial ℚ)) := by
    simp only [PowerSeries.coe_sub, PowerSeries.coe_one, PowerSeries.coe_mul, PowerSeries.coe_C,
      HahnSeries.C_apply, coe_map_seriesX_eq_liftX, ← varX_def]
  rw [hfac, hmul]

/-- Complete linear factorization of `denomHSeries` in $(\mathbb{Q}[x, x^{-1}])(\!(t)\!)$:
$\mathrm{denomHSeries} = x^{-2} t (t^2 - 3 t + 1) X^{-1} (x - t)(1 - t x)(x - X)(1 - x X)$. -/
theorem denomHSeries_eq_pfd_factors :
    (denomHSeries : LaurentSeries (LaurentPolynomial ℚ)) =
      HahnSeries.single 0 (LaurentPolynomial.T (-2)) *
        liftLaurentSeries (laurentT * (laurentT ^ 2 - 3 * laurentT + 1) * laurentX⁻¹) *
        (varX - varT) * (1 - varT * varX) * (varX - liftLaurentSeries laurentX) *
        (1 - varX * liftLaurentSeries laurentX) := by
  set invX2 : LaurentSeries (LaurentPolynomial ℚ) :=
    HahnSeries.single (0 : ℤ) (LaurentPolynomial.T (-2))
  have h1 : varX ^ 2 * (denomHSeries : LaurentSeries (LaurentPolynomial ℚ)) = litDenom460 :=
    litDenom460_eq.symm
  have h2 := congr_arg (invX2 * ·) h1
  rw [← mul_assoc, mul_comm invX2 (varX ^ 2), varX_sq_mul_inv, one_mul, litDenom460_def] at h2
  rw [h2]
  have hXinv : liftLaurentSeries laurentX⁻¹ * liftLaurentSeries laurentX = 1 := by
    rw [← map_mul, inv_mul_cancel₀ laurentX_ne_zero, map_one]
  have hA : liftLaurentSeries laurentA =
      liftLaurentSeries (laurentT * (laurentT ^ 2 - 3 * laurentT + 1)) := by
    rw [laurentA_eq_mul]
  have hf1 : varX - liftLaurentSeries laurentX⁻¹ =
      liftLaurentSeries laurentX⁻¹ * -(1 - varX * liftLaurentSeries laurentX) := by
    calc varX - liftLaurentSeries laurentX⁻¹
        = varX * (liftLaurentSeries laurentX⁻¹ * liftLaurentSeries laurentX) -
            liftLaurentSeries laurentX⁻¹ := by rw [hXinv, mul_one]
      _ = liftLaurentSeries laurentX⁻¹ * -(1 - varX * liftLaurentSeries laurentX) := by ring
  rw [hA, hf1]
  simp only [map_mul]
  ring

/-- Partial-fraction decomposition of $(t^2 - 3 t + 1) H(x, t)$ in
$(\mathbb{Q}[x, x^{-1}])(\!(t)\!)$. -/
theorem seriesH_partial_fraction :
    liftLaurentSeries (laurentT ^ 2 - 3 * laurentT + 1) *
      (seriesH : LaurentSeries (LaurentPolynomial ℚ)) =
    liftLaurentSeries pfdC1 * invXSubT + liftLaurentSeries pfdC2 * invOneSubTX +
      liftLaurentSeries pfdC3 * invXSubX + liftLaurentSeries pfdC4 * invOneSubXX := by
  set D : LaurentSeries ℚ :=
    (1 - laurentT ^ 2) * laurentT * (laurentX - laurentT) * (laurentX ^ 2 - 1) *
      (laurentX * laurentT - 1)
  have h1t2 : (1 : LaurentSeries ℚ) - laurentT ^ 2 ≠ 0 := by
    intro h
    apply laurentT_sq_sub_one_ne_zero
    calc laurentT ^ 2 - 1 = -((1 : LaurentSeries ℚ) - laurentT ^ 2) := by ring
      _ = 0 := by rw [h, neg_zero]
  have hD_ne : D ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1t2 laurentT_ne_zero)
      laurentX_sub_laurentT_ne_zero) laurentX_sq_sub_one_ne_zero)
      laurentX_mul_laurentT_sub_one_ne_zero
  have hDC1 : D * pfdC1 = laurentT * (laurentX ^ 2 - 1) * (laurentX * laurentT) := by
    rw [pfdC1_def, div_eq_mul_inv, mul_comm (laurentX * laurentT)]
    have hfac : D = ((1 - laurentT ^ 2) * (laurentX - laurentT) * (laurentX * laurentT - 1)) *
        (laurentT * (laurentX ^ 2 - 1)) := by dsimp [D]; ring
    have hne : (1 - laurentT ^ 2) * (laurentX - laurentT) * (laurentX * laurentT - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h1t2 laurentX_sub_laurentT_ne_zero)
        laurentX_mul_laurentT_sub_one_ne_zero
    rw [hfac]
    calc (((1 - laurentT ^ 2) * (laurentX - laurentT) * (laurentX * laurentT - 1)) *
            (laurentT * (laurentX ^ 2 - 1))) *
            (((1 - laurentT ^ 2) * (laurentX - laurentT) * (laurentX * laurentT - 1))⁻¹ *
              (laurentX * laurentT))
        = (((1 - laurentT ^ 2) * (laurentX - laurentT) * (laurentX * laurentT - 1)) *
            ((1 - laurentT ^ 2) * (laurentX - laurentT) * (laurentX * laurentT - 1))⁻¹) *
            (laurentT * (laurentX ^ 2 - 1) * (laurentX * laurentT)) := by ring
      _ = laurentT * (laurentX ^ 2 - 1) * (laurentX * laurentT) := by
          rw [mul_inv_cancel₀ hne, one_mul]
  have hDC2 : D * pfdC2 = laurentT * (laurentX ^ 2 - 1) * laurentX := by
    rw [pfdC2_def, div_eq_mul_inv, mul_comm laurentX]
    have hfac : D = ((1 - laurentT ^ 2) * (laurentX - laurentT) * (laurentX * laurentT - 1)) *
        (laurentT * (laurentX ^ 2 - 1)) := by dsimp [D]; ring
    have hne : (1 - laurentT ^ 2) * (laurentX - laurentT) * (laurentX * laurentT - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h1t2 laurentX_sub_laurentT_ne_zero)
        laurentX_mul_laurentT_sub_one_ne_zero
    rw [hfac]
    calc (((1 - laurentT ^ 2) * (laurentX - laurentT) * (laurentX * laurentT - 1)) *
            (laurentT * (laurentX ^ 2 - 1))) *
            (((1 - laurentT ^ 2) * (laurentX - laurentT) * (laurentX * laurentT - 1))⁻¹ *
              laurentX)
        = (((1 - laurentT ^ 2) * (laurentX - laurentT) * (laurentX * laurentT - 1)) *
            ((1 - laurentT ^ 2) * (laurentX - laurentT) * (laurentX * laurentT - 1))⁻¹) *
            (laurentT * (laurentX ^ 2 - 1) * laurentX) := by ring
      _ = laurentT * (laurentX ^ 2 - 1) * laurentX := by
          rw [mul_inv_cancel₀ hne, one_mul]
  have hDC3 : D * pfdC3 = (1 - laurentT ^ 2) * laurentX ^ 3 := by
    rw [pfdC3_def, div_eq_mul_inv, mul_comm (laurentX ^ 3)]
    have hfac : D = (laurentT * (laurentX - laurentT) * (laurentX ^ 2 - 1) *
        (laurentX * laurentT - 1)) * (1 - laurentT ^ 2) := by dsimp [D]; ring
    have hne : laurentT * (laurentX - laurentT) * (laurentX ^ 2 - 1) *
        (laurentX * laurentT - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero laurentT_ne_zero laurentX_sub_laurentT_ne_zero)
        laurentX_sq_sub_one_ne_zero) laurentX_mul_laurentT_sub_one_ne_zero
    rw [hfac]
    calc ((laurentT * (laurentX - laurentT) * (laurentX ^ 2 - 1) * (laurentX * laurentT - 1)) *
            (1 - laurentT ^ 2)) *
            ((laurentT * (laurentX - laurentT) * (laurentX ^ 2 - 1) *
              (laurentX * laurentT - 1))⁻¹ * laurentX ^ 3)
        = ((laurentT * (laurentX - laurentT) * (laurentX ^ 2 - 1) * (laurentX * laurentT - 1)) *
            (laurentT * (laurentX - laurentT) * (laurentX ^ 2 - 1) *
              (laurentX * laurentT - 1))⁻¹) * ((1 - laurentT ^ 2) * laurentX ^ 3) := by ring
      _ = (1 - laurentT ^ 2) * laurentX ^ 3 := by rw [mul_inv_cancel₀ hne, one_mul]
  have hDC4 : D * pfdC4 = (1 - laurentT ^ 2) * laurentX ^ 2 := by
    rw [pfdC4_def, div_eq_mul_inv, mul_comm (laurentX ^ 2)]
    have hfac : D = (laurentT * (laurentX - laurentT) * (laurentX ^ 2 - 1) *
        (laurentX * laurentT - 1)) * (1 - laurentT ^ 2) := by dsimp [D]; ring
    have hne : laurentT * (laurentX - laurentT) * (laurentX ^ 2 - 1) *
        (laurentX * laurentT - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero laurentT_ne_zero laurentX_sub_laurentT_ne_zero)
        laurentX_sq_sub_one_ne_zero) laurentX_mul_laurentT_sub_one_ne_zero
    rw [hfac]
    calc ((laurentT * (laurentX - laurentT) * (laurentX ^ 2 - 1) * (laurentX * laurentT - 1)) *
            (1 - laurentT ^ 2)) *
            ((laurentT * (laurentX - laurentT) * (laurentX ^ 2 - 1) *
              (laurentX * laurentT - 1))⁻¹ * laurentX ^ 2)
        = ((laurentT * (laurentX - laurentT) * (laurentX ^ 2 - 1) * (laurentX * laurentT - 1)) *
            (laurentT * (laurentX - laurentT) * (laurentX ^ 2 - 1) *
              (laurentX * laurentT - 1))⁻¹) * ((1 - laurentT ^ 2) * laurentX ^ 2) := by ring
      _ = (1 - laurentT ^ 2) * laurentX ^ 2 := by rw [mul_inv_cancel₀ hne, one_mul]
  set invX2 : LaurentSeries (LaurentPolynomial ℚ) :=
    HahnSeries.single (0 : ℤ) (LaurentPolynomial.T (-2))
  set U : LaurentSeries (LaurentPolynomial ℚ) :=
    liftLaurentSeries D * (denomHSeries : LaurentSeries (LaurentPolynomial ℚ)) * varX ^ 2 *
      liftLaurentSeries laurentX
  set Uinv : LaurentSeries (LaurentPolynomial ℚ) :=
    liftLaurentSeries D⁻¹ * (seriesH : LaurentSeries (LaurentPolynomial ℚ)) * invX2 *
      liftLaurentSeries laurentX⁻¹
  have hUinv : Uinv * U = 1 := by
    have hD1 : liftLaurentSeries D⁻¹ * liftLaurentSeries D = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hD_ne, map_one]
    have hX1 : liftLaurentSeries laurentX⁻¹ * liftLaurentSeries laurentX = 1 := by
      rw [← map_mul, inv_mul_cancel₀ laurentX_ne_zero, map_one]
    have hH1 : (seriesH : LaurentSeries (LaurentPolynomial ℚ)) *
        (denomHSeries : LaurentSeries (LaurentPolynomial ℚ)) = 1 := by
      rw [← PowerSeries.coe_mul, seriesH_mul_denomHSeries, PowerSeries.coe_one]
    have hX2 : invX2 * varX ^ 2 = 1 := by rw [mul_comm]; exact varX_sq_mul_inv
    calc Uinv * U
        = (liftLaurentSeries D⁻¹ * liftLaurentSeries D) *
            ((seriesH : LaurentSeries (LaurentPolynomial ℚ)) *
              (denomHSeries : LaurentSeries (LaurentPolynomial ℚ))) *
            (invX2 * varX ^ 2) *
            (liftLaurentSeries laurentX⁻¹ * liftLaurentSeries laurentX) := by
          dsimp [U, Uinv]; ring
      _ = 1 := by rw [hD1, hH1, hX2, hX1, one_mul, one_mul, one_mul]
  have hU_M :
      ((denomHSeries : LaurentSeries (LaurentPolynomial ℚ)) * varX ^ 2 *
        liftLaurentSeries laurentX) =
      liftLaurentSeries (laurentT * (laurentT ^ 2 - 3 * laurentT + 1)) *
        (varX - varT) * (1 - varT * varX) * (varX - liftLaurentSeries laurentX) *
        (1 - varX * liftLaurentSeries laurentX) := by
    have hX1 : liftLaurentSeries laurentX⁻¹ * liftLaurentSeries laurentX = 1 := by
      rw [← map_mul, inv_mul_cancel₀ laurentX_ne_zero, map_one]
    have hX2 : invX2 * varX ^ 2 = 1 := by rw [mul_comm]; exact varX_sq_mul_inv
    rw [denomHSeries_eq_pfd_factors]
    simp only [map_mul]
    calc _
        = (invX2 * varX ^ 2) * (liftLaurentSeries laurentX⁻¹ * liftLaurentSeries laurentX) *
            (liftLaurentSeries laurentT * liftLaurentSeries (laurentT ^ 2 - 3 * laurentT + 1)) *
            (varX - varT) * (1 - varT * varX) * (varX - liftLaurentSeries laurentX) *
            (1 - varX * liftLaurentSeries laurentX) := by dsimp only [invX2]; ring
      _ = _ := by rw [hX2, hX1, one_mul, one_mul]
  have hLHS :
      U * (liftLaurentSeries (laurentT ^ 2 - 3 * laurentT + 1) *
        (seriesH : LaurentSeries (LaurentPolynomial ℚ))) =
      liftLaurentSeries (D * (laurentT ^ 2 - 3 * laurentT + 1) * laurentX) * varX ^ 2 := by
    have hDH : (denomHSeries : LaurentSeries (LaurentPolynomial ℚ)) *
        (seriesH : LaurentSeries (LaurentPolynomial ℚ)) = 1 := by
      rw [← PowerSeries.coe_mul, denomHSeries_mul_seriesH, PowerSeries.coe_one]
    dsimp [U]
    calc (liftLaurentSeries D * (denomHSeries : LaurentSeries (LaurentPolynomial ℚ)) * varX ^ 2 *
            liftLaurentSeries laurentX) *
            (liftLaurentSeries (laurentT ^ 2 - 3 * laurentT + 1) *
              (seriesH : LaurentSeries (LaurentPolynomial ℚ)))
        = (liftLaurentSeries D * liftLaurentSeries (laurentT ^ 2 - 3 * laurentT + 1) *
            liftLaurentSeries laurentX) * varX ^ 2 *
            ((denomHSeries : LaurentSeries (LaurentPolynomial ℚ)) *
              (seriesH : LaurentSeries (LaurentPolynomial ℚ))) := by ring
      _ = liftLaurentSeries (D * (laurentT ^ 2 - 3 * laurentT + 1) * laurentX) * varX ^ 2 := by
          rw [hDH, mul_one, ← map_mul, ← map_mul]
  have hterm1 :
      U * (liftLaurentSeries pfdC1 * invXSubT) =
      liftLaurentSeries (laurentT * (laurentT ^ 2 - 3 * laurentT + 1)) *
        liftLaurentSeries (laurentT * (laurentX ^ 2 - 1) * (laurentX * laurentT)) *
        (1 - varT * varX) * (varX - liftLaurentSeries laurentX) *
        (1 - varX * liftLaurentSeries laurentX) := by
    dsimp [U]
    rw [mul_assoc (liftLaurentSeries D),
      mul_assoc (liftLaurentSeries D) _ (liftLaurentSeries laurentX), hU_M]
    calc _
        = liftLaurentSeries (laurentT * (laurentT ^ 2 - 3 * laurentT + 1)) *
            (liftLaurentSeries D * liftLaurentSeries pfdC1) * ((varX - varT) * invXSubT) *
            (1 - varT * varX) * (varX - liftLaurentSeries laurentX) *
            (1 - varX * liftLaurentSeries laurentX) := by ring
      _ = _ := by
          rw [← map_mul (liftLaurentSeries), hDC1, varX_sub_varT_mul_invXSubT, mul_one]
  have hterm2 :
      U * (liftLaurentSeries pfdC2 * invOneSubTX) =
      liftLaurentSeries (laurentT * (laurentT ^ 2 - 3 * laurentT + 1)) *
        liftLaurentSeries (laurentT * (laurentX ^ 2 - 1) * laurentX) *
        (varX - varT) * (varX - liftLaurentSeries laurentX) *
        (1 - varX * liftLaurentSeries laurentX) := by
    dsimp [U]
    rw [mul_assoc (liftLaurentSeries D),
      mul_assoc (liftLaurentSeries D) _ (liftLaurentSeries laurentX), hU_M]
    calc _
        = liftLaurentSeries (laurentT * (laurentT ^ 2 - 3 * laurentT + 1)) *
            (liftLaurentSeries D * liftLaurentSeries pfdC2) *
            ((1 - varT * varX) * invOneSubTX) * (varX - varT) *
            (varX - liftLaurentSeries laurentX) * (1 - varX * liftLaurentSeries laurentX) := by
          ring
      _ = _ := by
          rw [← map_mul (liftLaurentSeries), hDC2, one_sub_varT_mul_varX_mul_invOneSubTX, mul_one]
  have hterm3 :
      U * (liftLaurentSeries pfdC3 * invXSubX) =
      liftLaurentSeries (laurentT * (laurentT ^ 2 - 3 * laurentT + 1)) *
        liftLaurentSeries ((1 - laurentT ^ 2) * laurentX ^ 3) *
        (varX - varT) * (1 - varT * varX) * (1 - varX * liftLaurentSeries laurentX) := by
    dsimp [U]
    rw [mul_assoc (liftLaurentSeries D),
      mul_assoc (liftLaurentSeries D) _ (liftLaurentSeries laurentX), hU_M]
    calc _
        = liftLaurentSeries (laurentT * (laurentT ^ 2 - 3 * laurentT + 1)) *
            (liftLaurentSeries D * liftLaurentSeries pfdC3) *
            ((varX - liftLaurentSeries laurentX) * invXSubX) * (varX - varT) *
            (1 - varT * varX) * (1 - varX * liftLaurentSeries laurentX) := by ring
      _ = _ := by
          rw [← map_mul (liftLaurentSeries), hDC3, varX_sub_liftX_mul_invXSubX, mul_one]
  have hterm4 :
      U * (liftLaurentSeries pfdC4 * invOneSubXX) =
      liftLaurentSeries (laurentT * (laurentT ^ 2 - 3 * laurentT + 1)) *
        liftLaurentSeries ((1 - laurentT ^ 2) * laurentX ^ 2) *
        (varX - varT) * (1 - varT * varX) * (varX - liftLaurentSeries laurentX) := by
    dsimp [U]
    rw [mul_assoc (liftLaurentSeries D),
      mul_assoc (liftLaurentSeries D) _ (liftLaurentSeries laurentX), hU_M]
    calc _
        = liftLaurentSeries (laurentT * (laurentT ^ 2 - 3 * laurentT + 1)) *
            (liftLaurentSeries D * liftLaurentSeries pfdC4) *
            ((1 - varX * liftLaurentSeries laurentX) * invOneSubXX) * (varX - varT) *
            (1 - varT * varX) * (varX - liftLaurentSeries laurentX) := by ring
      _ = _ := by
          rw [← map_mul (liftLaurentSeries), hDC4, one_sub_varX_mul_liftX_mul_invOneSubXX, mul_one]
  have hpoly : U * (liftLaurentSeries (laurentT ^ 2 - 3 * laurentT + 1) *
        (seriesH : LaurentSeries (LaurentPolynomial ℚ))) =
      U * (liftLaurentSeries pfdC1 * invXSubT + liftLaurentSeries pfdC2 * invOneSubTX +
        liftLaurentSeries pfdC3 * invXSubX + liftLaurentSeries pfdC4 * invOneSubXX) := by
    rw [mul_add, mul_add, mul_add, hLHS, hterm1, hterm2, hterm3, hterm4]
    have hD_exp : D * (laurentT ^ 2 - 3 * laurentT + 1) * laurentX =
        laurentT * (laurentT ^ 2 - 3 * laurentT + 1) *
          ((1 - laurentT ^ 2) * (laurentX - laurentT) * (laurentX ^ 2 - 1) *
            (laurentX * laurentT - 1) * laurentX) := by dsimp [D]; ring
    rw [hD_exp]
    simp only [map_mul, map_sub, map_add, map_one, map_pow, map_ofNat,
      liftLaurentSeries_laurentT_eq_varT]
    ring
  have hfinal := congr_arg (Uinv * ·) hpoly
  rwa [← mul_assoc, hUinv, one_mul, ← mul_assoc, hUinv, one_mul] at hfinal

/-! ### Constant-term extraction in $x$ for $j \le 0$ -/

private noncomputable def geomSeriesT (s : ℤ) : PowerSeries (LaurentPolynomial ℚ) :=
  PowerSeries.mk fun n ↦ LaurentPolynomial.T ((n : ℤ) * s)

private lemma mul_geomSeriesT (s : ℤ) :
    (1 - PowerSeries.C (LaurentPolynomial.T s) * PowerSeries.X) * geomSeriesT s = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero =>
    rw [mul_comm (PowerSeries.C _) PowerSeries.X, mul_assoc, PowerSeries.coeff_zero_X_mul,
      sub_zero]
    simp [geomSeriesT, LaurentPolynomial.T_zero]
  | succ d =>
    rw [mul_comm (PowerSeries.C _) PowerSeries.X, mul_assoc, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul]
    simp only [geomSeriesT, PowerSeries.coeff_mk, ← LaurentPolynomial.T_add, PowerSeries.coeff_one,
      Nat.succ_ne_zero, ↓reduceIte]
    have hexp : ((d + 1 : ℕ) : ℤ) * s = s + (d : ℤ) * s := by push_cast; ring
    rw [hexp, sub_self]

private lemma invOfUnit_one_sub_T_mul_X (s : ℤ) :
    PowerSeries.invOfUnit (1 - PowerSeries.C (LaurentPolynomial.T s) * PowerSeries.X) 1 =
      geomSeriesT s := by
  have hc : PowerSeries.constantCoeff
      (1 - PowerSeries.C (LaurentPolynomial.T s) * PowerSeries.X) =
      ((1 : (LaurentPolynomial ℚ)ˣ) : LaurentPolynomial ℚ) := by
    rw [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X,
      mul_zero, sub_zero]
    rfl
  calc PowerSeries.invOfUnit (1 - PowerSeries.C (LaurentPolynomial.T s) * PowerSeries.X) 1
      = PowerSeries.invOfUnit (1 - PowerSeries.C (LaurentPolynomial.T s) * PowerSeries.X) 1 *
          ((1 - PowerSeries.C (LaurentPolynomial.T s) * PowerSeries.X) * geomSeriesT s) := by
        rw [mul_geomSeriesT s, mul_one]
    _ = (PowerSeries.invOfUnit (1 - PowerSeries.C (LaurentPolynomial.T s) * PowerSeries.X) 1 *
          (1 - PowerSeries.C (LaurentPolynomial.T s) * PowerSeries.X)) * geomSeriesT s :=
        (mul_assoc _ _ _).symm
    _ = geomSeriesT s := by rw [PowerSeries.invOfUnit_mul _ 1 hc, one_mul]

/-- Constant term in $x$ of $x^j (x - t)^{-1}$ vanishes for all $j \le 0$. -/
theorem ctXSeries_T_mul_invXSubT {j : ℤ} (hj : j ≤ 0) :
    ctXSeries (HahnSeries.single 0 (LaurentPolynomial.T j) * invXSubT) = 0 := by
  ext k
  rw [coeff_ctXSeries, HahnSeries.coeff_zero, invXSubT_def, ← mul_assoc,
    HahnSeries.single_mul_single, add_zero, invOfUnit_one_sub_T_mul_X (-1),
    HahnSeries.coeff_single_mul, sub_zero, PowerSeries.coeff_coe]
  split_ifs with hk
  · rw [mul_zero, map_zero]
  · rw [constTerm_apply, geomSeriesT, PowerSeries.coeff_mk, ← LaurentPolynomial.T_add,
      ← LaurentPolynomial.T_add, LaurentPolynomial.T_apply]
    have hne : j + -1 + (k.natAbs : ℤ) * -1 ≠ 0 := by omega
    exact ite_eq_right hne

/-- Constant term in $x$ of $x^j (1 - t x)^{-1}$ equals $t^{-j}$ for all $j \le 0$. -/
theorem ctXSeries_T_mul_invOneSubTX {j : ℤ} (hj : j ≤ 0) :
    ctXSeries (HahnSeries.single 0 (LaurentPolynomial.T j) * invOneSubTX) =
      laurentT ^ (-j) := by
  ext k
  rw [coeff_ctXSeries, invOneSubTX_def, invOfUnit_one_sub_T_mul_X 1,
    HahnSeries.coeff_single_mul, sub_zero, PowerSeries.coeff_coe, laurentT_zpow,
    HahnSeries.coeff_single]
  split_ifs with hk1 hk2
  · exfalso; omega
  · rw [mul_zero, map_zero]
  · rw [geomSeriesT, PowerSeries.coeff_mk, mul_one, ← LaurentPolynomial.T_add, constTerm_apply,
      LaurentPolynomial.T_apply]
    have hnat : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg (not_lt.mp hk1)
    rw [hnat]
    exact ite_eq_left (by omega)
  · rw [geomSeriesT, PowerSeries.coeff_mk, mul_one, ← LaurentPolynomial.T_add, constTerm_apply,
      LaurentPolynomial.T_apply]
    have hnat : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg (not_lt.mp hk1)
    rw [hnat]
    exact ite_eq_right (by omega)

private lemma coeff_invOneSubTm1X_pos_eq_zero :
    ∀ (n : ℕ) (m : ℤ), 0 < m →
      ((PowerSeries.invOfUnit
        (1 - PowerSeries.C (LaurentPolynomial.T (-1)) *
          (seriesX.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ))) 1 :
        PowerSeries (LaurentPolynomial ℚ)).coeff n).coeff m = 0 := by
  set φ : PowerSeries (LaurentPolynomial ℚ) :=
    seriesX.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ)
  set ψ : PowerSeries (LaurentPolynomial ℚ) :=
    PowerSeries.invOfUnit (1 - PowerSeries.C (LaurentPolynomial.T (-1)) * φ) 1
  have hc : PowerSeries.constantCoeff (1 - PowerSeries.C (LaurentPolynomial.T (-1)) * φ) =
      ((1 : (LaurentPolynomial ℚ)ˣ) : LaurentPolynomial ℚ) := by
    rw [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C]
    dsimp only [φ]
    rw [constantCoeff_map_seriesX, mul_zero, sub_zero]
    rfl
  have hmul : (1 - PowerSeries.C (LaurentPolynomial.T (-1)) * φ) * ψ = 1 :=
    PowerSeries.mul_invOfUnit _ 1 hc
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      intro m hm
      have h0 : ψ.coeff 0 = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff]
        dsimp only [ψ]
        rw [PowerSeries.constantCoeff_invOfUnit]
        simp
      rw [h0, LaurentPolynomial.coeff_one, ite_eq_right (by omega)]
    | succ d =>
      intro m hm
      have hd := congr_arg (PowerSeries.coeff (d + 1)) hmul
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero d), sub_eq_zero, mul_assoc, PowerSeries.coeff_C_mul] at hd
      rw [hd, LaurentPolynomial.coeff_T_mul, PowerSeries.coeff_mul, AddMonoidAlgebra.coeff_sum,
        Finset.sum_apply']
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      by_cases ha : ab.1 = 0
      · have hφ0 : φ.coeff ab.1 = 0 := by
          dsimp only [φ]
          rw [ha, PowerSeries.coeff_map, coeff_zero_seriesX, map_zero]
        rw [hφ0, zero_mul, AddMonoidAlgebra.coeff_zero]
        rfl
      · have hφa : φ.coeff ab.1 = LaurentPolynomial.C (seriesX.coeff ab.1) := by
          dsimp only [φ]
          rw [PowerSeries.coeff_map]
        rw [hφa, LaurentPolynomial.coeff_C_mul, ih ab.2 (by omega) (m - (-1)) (by omega), mul_zero]

/-- Constant term in $x$ of $x^j (x - X(t))^{-1}$ vanishes for all $j \le 0$. -/
theorem ctXSeries_T_mul_invXSubX {j : ℤ} (hj : j ≤ 0) :
    ctXSeries (HahnSeries.single 0 (LaurentPolynomial.T j) * invXSubX) = 0 := by
  ext k
  rw [coeff_ctXSeries, HahnSeries.coeff_zero, invXSubX_def, ← mul_assoc,
    HahnSeries.single_mul_single, add_zero, HahnSeries.coeff_single_mul, sub_zero,
    PowerSeries.coeff_coe]
  split_ifs with hk
  · rw [mul_zero, map_zero]
  · rw [constTerm_apply, ← LaurentPolynomial.T_add, LaurentPolynomial.coeff_T_mul, zero_sub]
    exact coeff_invOneSubTm1X_pos_eq_zero k.natAbs (-(j + -1)) (by omega)

private lemma coeff_invOneSubT1X :
    ∀ (n : ℕ) (d : ℤ),
      ((PowerSeries.invOfUnit
        (1 - PowerSeries.C (LaurentPolynomial.T 1) *
          (seriesX.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ))) 1 :
        PowerSeries (LaurentPolynomial ℚ)).coeff n).coeff d =
      if d < 0 then 0 else (seriesX ^ d.natAbs).coeff n := by
  set φ : PowerSeries (LaurentPolynomial ℚ) :=
    seriesX.map (LaurentPolynomial.C : ℚ →+* LaurentPolynomial ℚ)
  set ψ : PowerSeries (LaurentPolynomial ℚ) :=
    PowerSeries.invOfUnit (1 - PowerSeries.C (LaurentPolynomial.T 1) * φ) 1
  have hc : PowerSeries.constantCoeff (1 - PowerSeries.C (LaurentPolynomial.T 1) * φ) =
      ((1 : (LaurentPolynomial ℚ)ˣ) : LaurentPolynomial ℚ) := by
    rw [map_sub, map_one, map_mul, PowerSeries.constantCoeff_C]
    dsimp only [φ]
    rw [constantCoeff_map_seriesX, mul_zero, sub_zero]
    rfl
  have hmul : (1 - PowerSeries.C (LaurentPolynomial.T 1) * φ) * ψ = 1 :=
    PowerSeries.mul_invOfUnit _ 1 hc
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      intro d
      have h0 : ψ.coeff 0 = 1 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff]
        dsimp only [ψ]
        rw [PowerSeries.constantCoeff_invOfUnit]
        simp
      rw [h0, LaurentPolynomial.coeff_one]
      by_cases hd0 : d < 0
      · rw [ite_eq_right (by omega), ite_eq_left hd0]
      · by_cases hdz : d = 0
        · subst hdz; simp
        · rw [ite_eq_right hdz, ite_eq_right hd0]
          have hpos : 0 < d.natAbs := by omega
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
          rw [hm, pow_succ, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
            ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_zero_seriesX, mul_zero]
    | succ e =>
      intro d
      have he := congr_arg (PowerSeries.coeff (e + 1)) hmul
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one,
        ite_eq_right (Nat.succ_ne_zero e), sub_eq_zero, mul_assoc, PowerSeries.coeff_C_mul] at he
      rw [he, LaurentPolynomial.coeff_T_mul, PowerSeries.coeff_mul, AddMonoidAlgebra.coeff_sum,
        Finset.sum_apply']
      have hsum_eq :
          (∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (e + 1),
            (φ.coeff ab.1 * ψ.coeff ab.2).coeff (d - 1)) =
          ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal (e + 1),
            seriesX.coeff ab.1 *
              (if d - 1 < 0 then 0 else (seriesX ^ (d - 1).natAbs).coeff ab.2) := by
        refine Finset.sum_congr rfl fun ab hab ↦ ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        have hφa : φ.coeff ab.1 = LaurentPolynomial.C (seriesX.coeff ab.1) := by
          dsimp only [φ]
          rw [PowerSeries.coeff_map]
        rw [hφa, LaurentPolynomial.coeff_C_mul]
        by_cases ha : ab.1 = 0
        · rw [ha, coeff_zero_seriesX, zero_mul, zero_mul]
        · rw [ih ab.2 (by omega) (d - 1)]
      rw [hsum_eq]
      by_cases hd0 : d < 0
      · rw [ite_eq_left hd0]
        refine Finset.sum_eq_zero fun ab _ ↦ ?_
        rw [ite_eq_left (by omega : d - 1 < 0), mul_zero]
      · rw [ite_eq_right hd0]
        by_cases hdeq : d = 0
        · subst hdeq
          have hr : (seriesX ^ (0 : ℤ).natAbs).coeff (e + 1) = 0 := by
            simp [PowerSeries.coeff_one]
          rw [hr]
          refine Finset.sum_eq_zero fun ab _ ↦ ?_
          rw [ite_eq_left (by omega : (0 : ℤ) - 1 < 0), mul_zero]
        · have hd1 : ¬(d - 1 < 0) := by omega
          simp only [ite_eq_right hd1]
          have hpow : d.natAbs = (d - 1).natAbs + 1 := by omega
          rw [hpow, pow_succ', PowerSeries.coeff_mul]

/-- Constant term in $x$ of $x^j (1 - x X(t))^{-1}$ equals $X(t)^{-j}$ for all $j \le 0$. -/
theorem ctXSeries_T_mul_invOneSubXX {j : ℤ} (hj : j ≤ 0) :
    ctXSeries (HahnSeries.single 0 (LaurentPolynomial.T j) * invOneSubXX) =
      laurentX ^ (-j) := by
  ext k
  have hpow :
      laurentX ^ (-j) = ((seriesX ^ (-j).natAbs : PowerSeries ℚ) : LaurentSeries ℚ) := by
    have hj_nat : -j = ((-j).natAbs : ℤ) := by omega
    conv_lhs => rw [hj_nat]
    rw [zpow_natCast, laurentX_def, PowerSeries.coe_pow]
  rw [coeff_ctXSeries, invOneSubXX_def, HahnSeries.coeff_single_mul, sub_zero,
    PowerSeries.coeff_coe, hpow, PowerSeries.coeff_coe]
  split_ifs with hk
  · rw [mul_zero, map_zero]
  · rw [constTerm_apply, LaurentPolynomial.coeff_T_mul, zero_sub, coeff_invOneSubT1X,
      ite_eq_right (by omega)]

/-- Constant-term identity $\mathrm{CT}_x [x^j H(x, t)] = U_j(t) + V_j(t)$ for all $j \le 0$. -/
theorem ctXSeries_T_mul_seriesH {j : ℤ} (hj : j ≤ 0) :
    ctXSeries (HahnSeries.single 0 (LaurentPolynomial.T j) *
      (seriesH : LaurentSeries (LaurentPolynomial ℚ))) = seriesU j + seriesV j := by
  have hpfd := congr_arg (HahnSeries.single (0 : ℤ) (LaurentPolynomial.T j) * ·)
    seriesH_partial_fraction
  have hct := congr_arg ctXSeries hpfd
  have hL :
      ctXSeries (HahnSeries.single 0 (LaurentPolynomial.T j) *
        (liftLaurentSeries (laurentT ^ 2 - 3 * laurentT + 1) *
          (seriesH : LaurentSeries (LaurentPolynomial ℚ)))) =
      (laurentT ^ 2 - 3 * laurentT + 1) *
        ctXSeries (HahnSeries.single 0 (LaurentPolynomial.T j) *
          (seriesH : LaurentSeries (LaurentPolynomial ℚ))) := by
    rw [mul_left_comm, ctXSeries_liftLaurentSeries_mul]
  have hR :
      ctXSeries (HahnSeries.single 0 (LaurentPolynomial.T j) *
        (liftLaurentSeries pfdC1 * invXSubT + liftLaurentSeries pfdC2 * invOneSubTX +
          liftLaurentSeries pfdC3 * invXSubX + liftLaurentSeries pfdC4 * invOneSubXX)) =
      pfdC2 * laurentT ^ (-j) + pfdC4 * laurentX ^ (-j) := by
    rw [mul_add, mul_add, mul_add, map_add, map_add, map_add,
      mul_left_comm (HahnSeries.single (0 : ℤ) (LaurentPolynomial.T j : LaurentPolynomial ℚ)),
      mul_left_comm (HahnSeries.single (0 : ℤ) (LaurentPolynomial.T j : LaurentPolynomial ℚ)),
      mul_left_comm (HahnSeries.single (0 : ℤ) (LaurentPolynomial.T j : LaurentPolynomial ℚ)),
      mul_left_comm (HahnSeries.single (0 : ℤ) (LaurentPolynomial.T j : LaurentPolynomial ℚ)),
      ctXSeries_liftLaurentSeries_mul, ctXSeries_liftLaurentSeries_mul,
      ctXSeries_liftLaurentSeries_mul, ctXSeries_liftLaurentSeries_mul,
      ctXSeries_T_mul_invXSubT hj, ctXSeries_T_mul_invOneSubTX hj,
      ctXSeries_T_mul_invXSubX hj, ctXSeries_T_mul_invOneSubXX hj,
      mul_zero, mul_zero, zero_add, add_zero]
  rw [hL, hR] at hct
  have hfac_ne : laurentT ^ 2 - 3 * laurentT + 1 ≠ 0 := laurentT_sq_sub_three_mul_add_one_ne_zero
  have hV : pfdC2 * laurentT ^ (-j) / (laurentT ^ 2 - 3 * laurentT + 1) = seriesV j := by
    rw [pfdC2_def, seriesV_apply]
    have hden1 : (1 - laurentT ^ 2) * (laurentX - laurentT) * (laurentX * laurentT - 1) ≠ 0 := by
      have h1t2 : (1 : LaurentSeries ℚ) - laurentT ^ 2 ≠ 0 := by
        intro h
        apply laurentT_sq_sub_one_ne_zero
        calc laurentT ^ 2 - 1 = -((1 : LaurentSeries ℚ) - laurentT ^ 2) := by ring
          _ = 0 := by rw [h, neg_zero]
      exact mul_ne_zero (mul_ne_zero h1t2 laurentX_sub_laurentT_ne_zero)
        laurentX_mul_laurentT_sub_one_ne_zero
    have hden2 : (laurentT ^ 2 - 3 * laurentT + 1) * (laurentX - laurentT) *
        (laurentX * laurentT - 1) * (laurentT ^ 2 - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hfac_ne laurentX_sub_laurentT_ne_zero)
        laurentX_mul_laurentT_sub_one_ne_zero) laurentT_sq_sub_one_ne_zero
    rw [div_mul_eq_mul_div, div_div, div_eq_div_iff (mul_ne_zero hden1 hfac_ne) hden2]
    ring
  have hU : pfdC4 * laurentX ^ (-j) / (laurentT ^ 2 - 3 * laurentT + 1) = seriesU j := by
    rw [pfdC4_def, seriesU_apply]
    have hden1 : laurentT * (laurentX - laurentT) * (laurentX ^ 2 - 1) *
        (laurentX * laurentT - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero laurentT_ne_zero laurentX_sub_laurentT_ne_zero)
        laurentX_sq_sub_one_ne_zero) laurentX_mul_laurentT_sub_one_ne_zero
    have hden2 : laurentT * (laurentT ^ 2 - 3 * laurentT + 1) * (laurentX - laurentT) *
        (laurentX ^ 2 - 1) * (laurentX * laurentT - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero laurentT_ne_zero hfac_ne)
        laurentX_sub_laurentT_ne_zero) laurentX_sq_sub_one_ne_zero)
        laurentX_mul_laurentT_sub_one_ne_zero
    have hXexp : laurentX ^ 2 * laurentX ^ (-j) = laurentX ^ (2 - j) := by
      rw [← zpow_natCast, ← zpow_add₀ laurentX_ne_zero]
      congr 1
    rw [div_mul_eq_mul_div, div_div, div_eq_div_iff (mul_ne_zero hden1 hfac_ne) hden2, hXexp]
    ring
  have hdiv := congr_arg (· / (laurentT ^ 2 - 3 * laurentT + 1)) hct
  rw [mul_div_cancel_left₀ _ hfac_ne, add_div, hV, hU, add_comm] at hdiv
  exact hdiv

/-! ### Repaired bivariate coefficient extraction, Erratum 4, and uniqueness of $v_k$ -/

/-- Decomposition $\mathrm{CT}_{x, t}[t^{-9986 + i} x^j H(x, t)] =
\mathrm{CT}_t[t^{-9986 + i} U_j(t)] + \mathrm{CT}_t[t^{-9986 + i} V_j(t)]$ for $j \le 0$. -/
theorem ctXT_single_T_mul_seriesH_eq_coeff_seriesU_add_seriesV (i : ℤ) {j : ℤ} (hj : j ≤ 0) :
    ctXT (HahnSeries.single (-9986 + i) (LaurentPolynomial.T j) *
      (seriesH : LaurentSeries (LaurentPolynomial ℚ))) =
    (HahnSeries.single (-9986 + i) 1 * seriesU j).coeff 0 +
      (HahnSeries.single (-9986 + i) 1 * seriesV j).coeff 0 := by
  rw [ctXT_single_T_mul_seriesH_eq_coeff_ctXSeries, ctXSeries_T_mul_seriesH hj, mul_add,
    HahnSeries.coeff_add]

/-- Shift identity $\mathrm{CT}_t[t^k V_j(t)] = \mathrm{CT}_t[t^{k - j} V_0(t)]$ for all
$k, j \in \mathbb{Z}$. -/
theorem ctT_shift_seriesV (k j : ℤ) :
    (HahnSeries.single k 1 * seriesV j).coeff 0 =
      (HahnSeries.single (k - j) 1 * seriesV 0).coeff 0 := by
  rw [seriesV_eq_zpow_mul_zero j, laurentT_zpow, ← mul_assoc, HahnSeries.single_mul_single,
    one_mul, sub_eq_add_neg]

/-- Repaired bivariate constant-term formula $\mathrm{CT}_{x, t}[t^{-9986 + i} x^j H(x, t)] =
u_{j, 9986 - i} + v_{9986 - i + j}$ for all $i, j \in \mathbb{Z}$ with $j \le 0$. -/
theorem ctXT_single_T_mul_seriesH_eq_uCoeff_add_vCoeff (i j : ℤ) (hj : j ≤ 0) :
    ctXT (HahnSeries.single (-9986 + i) (LaurentPolynomial.T j) *
      (seriesH : LaurentSeries (LaurentPolynomial ℚ))) =
    uCoeff j (9986 - i) + vCoeff (9986 - i + j) := by
  rw [ctXT_single_T_mul_seriesH_eq_coeff_seriesU_add_seriesV i hj, ctT_shift_seriesV,
    HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, one_mul, one_mul, uCoeff_apply,
    vCoeff_apply]
  have h1 : (0 : ℤ) - (-9986 + i) = 9986 - i := by ring
  have h2 : (0 : ℤ) - (-9986 + i - j) = 9986 - i + j := by ring
  rw [h1, h2]

/-- Erratum counterexample for the bivariate constant-term coefficient formula at
$(i, j) = (0, -9986)$: the true constant term equals $9987$, whereas the literal signs
$u_{j, -9986 + i} + v_{-9986 + i - j}$ evaluate to $-1$. -/
theorem erratum_eq_ij_sign :
    let lhs := ctXT (HahnSeries.single (-9986 + (0 : ℤ)) (LaurentPolynomial.T (-9986)) *
      (seriesH : LaurentSeries (LaurentPolynomial ℚ)))
    let rhsLit := uCoeff (-9986) (-9986 + 0) + vCoeff (-9986 + 0 - (-9986))
    lhs = 9987 ∧ rhsLit = -1 ∧ lhs ≠ rhsLit := by
  have hlhs :
      ctXT (HahnSeries.single (-9986 + (0 : ℤ)) (LaurentPolynomial.T (-9986)) *
        (seriesH : LaurentSeries (LaurentPolynomial ℚ))) = 9987 := by
    rw [add_zero, ctXT_apply, HahnSeries.coeff_single_mul, zero_sub, neg_neg,
      show (9986 : ℤ) = ((9986 : ℕ) : ℤ) from rfl, LaurentSeries.coeff_coe_powerSeries,
      ← hCoeff_def, mul_comm, constTerm_hCoeff_mul_T_neg_self]
    norm_num
  have hrhs : uCoeff (-9986) (-9986 + 0) + vCoeff (-9986 + 0 - (-9986)) = -1 := by
    have hu : uCoeff (-9986) (-9986 + 0) = 0 := uCoeff_lt (by norm_num)
    have hv : vCoeff (-9986 + 0 - (-9986)) = -1 := by
      rw [show (-9986 + 0 - (-9986) : ℤ) = 0 by ring, vCoeff_zero]
    rw [hu, hv]; norm_num
  refine ⟨hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

/-- Headline folded representation of $\omega(10000)$ in terms of the coefficients $a_{i, j}$,
$u_{j, 9986 - i}$, and $v_{9986 - i + j}$. -/
theorem omegaSeq_10000_eq_foldedUVSum :
    (omegaSeq 10000 : ℚ) =
      ∑ i ∈ Finset.Icc (0 : ℕ) 4, ∑ j ∈ Finset.Icc (-9986 + (i : ℤ)) 0,
        (foldedCoeffA i j : ℚ) * (uCoeff j (9986 - (i : ℤ)) + vCoeff (9986 - (i : ℤ) + j)) := by
  rw [omegaSeq_10000_eq_foldedSum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ ?_
  rw [ctXT_single_T_mul_seriesH_eq_uCoeff_add_vCoeff (i : ℤ) j (Finset.mem_Icc.mp hj).2]

/-- Uniqueness of the sequence $v_k = [t^k] V_0(t)$ from its vanishing below $-1$, its initial
polar value $v_{-1} = -1/2$, and its 5th-order linear recurrence for $k \ge 0$. -/
theorem vCoeff_unique (w : ℤ → ℚ)
    (hlt : ∀ k : ℤ, k < -1 → w k = 0)
    (hm1 : w (-1) = -1 / 2)
    (hrec : ∀ k : ℤ, 0 ≤ k →
      -2 * w k + 4 * w (k - 1) + 3 * w (k - 2) - 5 * w (k - 3) -
        w (k - 4) + w (k - 5) = 0) :
    w = vCoeff := by
  have hnat : ∀ n : ℕ, w (n : ℤ) = vCoeff (n : ℤ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hshift : ∀ d : ℕ, 1 ≤ d → w ((n : ℤ) - (d : ℤ)) = vCoeff ((n : ℤ) - (d : ℤ)) := by
        intro d hd
        by_cases hlt1 : (n : ℤ) - (d : ℤ) < -1
        · rw [hlt _ hlt1, vCoeff_lt_neg_one hlt1]
        · by_cases heq1 : (n : ℤ) - (d : ℤ) = -1
          · rw [heq1, hm1, vCoeff_neg_one]
          · have hnn : 0 ≤ (n : ℤ) - (d : ℤ) := by omega
            have hnat_eq : (n : ℤ) - (d : ℤ) = ((n - d : ℕ) : ℤ) := by omega
            rw [hnat_eq]
            exact ih (n - d) (by omega)
      have hw := hrec (n : ℤ) (Int.natCast_nonneg n)
      have hv := vCoeff_recurrence (k := (n : ℤ)) (Int.natCast_nonneg n)
      have hs1 := hshift 1 (by omega)
      have hs2 := hshift 2 (by omega)
      have hs3 := hshift 3 (by omega)
      have hs4 := hshift 4 (by omega)
      have hs5 := hshift 5 (by omega)
      norm_num at hs1 hs2 hs3 hs4 hs5
      linarith
  ext k
  by_cases hlt1 : k < -1
  · rw [hlt k hlt1, vCoeff_lt_neg_one hlt1]
  · by_cases heq1 : k = -1
    · rw [heq1, hm1, vCoeff_neg_one]
    · lift k to ℕ using (by omega)
      exact hnat k

/-- Explicit value $v_1 = -11 / 4$. -/
@[simp, grind =] theorem vCoeff_one : vCoeff 1 = -11 / 4 := by
  have hrec := vCoeff_recurrence (k := 1) (by norm_num)
  have h0 : vCoeff (1 - 1) = -1 := by rw [sub_self, vCoeff_zero]
  have hm1 : vCoeff (1 - 2) = -1 / 2 := by rw [show (1 - 2 : ℤ) = -1 by norm_num, vCoeff_neg_one]
  have hm2 : vCoeff (1 - 3) = 0 := vCoeff_lt_neg_one (by norm_num)
  have hm3 : vCoeff (1 - 4) = 0 := vCoeff_lt_neg_one (by norm_num)
  have hm4 : vCoeff (1 - 5) = 0 := vCoeff_lt_neg_one (by norm_num)
  rw [h0, hm1, hm2, hm3, hm4] at hrec
  linarith

/-- Explicit value $v_2 = -23 / 4$. -/
@[simp, grind =] theorem vCoeff_two : vCoeff 2 = -23 / 4 := by
  have hrec := vCoeff_recurrence (k := 2) (by norm_num)
  have h1 : vCoeff (2 - 1) = -11 / 4 := by rw [show (2 - 1 : ℤ) = 1 by norm_num, vCoeff_one]
  have h0 : vCoeff (2 - 2) = -1 := by rw [sub_self, vCoeff_zero]
  have hm1 : vCoeff (2 - 3) = -1 / 2 := by rw [show (2 - 3 : ℤ) = -1 by norm_num, vCoeff_neg_one]
  have hm2 : vCoeff (2 - 4) = 0 := vCoeff_lt_neg_one (by norm_num)
  have hm3 : vCoeff (2 - 5) = 0 := vCoeff_lt_neg_one (by norm_num)
  rw [h1, h0, hm1, hm2, hm3] at hrec
  linarith

end Papers.arxiv_2506_13375

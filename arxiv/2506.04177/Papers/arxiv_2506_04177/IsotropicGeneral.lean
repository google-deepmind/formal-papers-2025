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

public import PaperLib.Algebra.Polynomial.FiniteDifference
public import PaperLib.Geometry.Complex.Hyperkahler.BinomialRiemannRoch
public import Papers.arxiv_2506_04177.Coefficients
public import Papers.arxiv_2506_04177.Symmetry

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The HRR Polynomial in the Presence of an Isotropic Class (General Dimension)

This module formalizes the general-$2n$ theory at the beginning of Section 4 of Debarre--Jiang
(`arXiv:2506.04177v1`):
- Integrality of the normalized middle intersection number
  $a(\mathbf{m}) = \frac{1}{n!} \int_X \ell^n \smile \mathbf{m}^n \in \mathbb{Z}$ when
  $q_X(\ell) = 0$ (`[DHMV, Lemma 2.2]`, proved here under standard Lean axioms via finite
  differences of $t \mapsto P_{RR, X}(q_X(t \ell + \mathbf{m}))$).
- Equation `\eqref{cxa}`: $c_X q_X(\ell, \mathbf{m})^n = a(\mathbf{m})(2n - 1)!!$, and positivity
  $a(\mathbf{m}) > 0$ when $q_X(\ell, \mathbf{m}) > 0$ (and converse $q_X(\ell, \mathbf{m}) > 0$
  from $a(\mathbf{m}) > 0$ when $n$ is odd).
- Equation `\eqref{mxroot}` and $C_n$ upper bound on $m_X^n$ for $n > 1$:
  $a(\mathbf{m}) \, m_X^n < 2^n \, n! \, q_X(\ell, \mathbf{m})^n$ and $m_X^n < 2^n C_n$.
- **Lemma 4.1 (`\label{le1}`)**: $n! \, q_X(\ell, \mathbf{m})^n \mid a(\mathbf{m}) C_n$, and
  $n! \, 2^n \, q_X(\ell, \mathbf{m})^n \mid a(\mathbf{m}) C_n$ when $q_X$ is not even.
- **Lemma 4.2 (`\label{le2}`)**:
  $a(\mathbf{m}) \bigl(\frac{q_X(\mathbf{m}) + n_X}{2 q_X(\ell, \mathbf{m})} -
  \frac{n - 1}{2}\bigr) \in \mathbb{Z}$, hence $n_X \in \mathbb{Z} +
  \frac{2 q_X(\ell, \mathbf{m})}{a(\mathbf{m})} \mathbb{Z}$, and $n_X \in \mathbb{Z}$ whenever
  $a(\mathbf{m}) \in \{1, 2\}$.
-/

public section
noncomputable section

namespace Papers.arxiv_2506_04177

open ComplexManifold Polynomial TauCeti
open scoped ContDiff Manifold TauCeti.ComplexManifold TensorProduct

/-! ### 1. Integer-valued polynomial finite-difference helper -/

section IntValuedPolynomials

/-- If `P ∈ ℚ[X]` has degree `≤ d` and `P(t) ∈ ℤ` for all `t : ℤ`, then `d! * P.coeff d ∈ ℤ`. -/
theorem factorial_mul_coeff_int_of_eval_int {d : ℕ} {P : ℚ[X]} (hdeg : P.natDegree ≤ d)
    (hP : ∀ t : ℤ, ∃ z : ℤ, P.eval (t : ℚ) = (z : ℚ)) :
    ∃ z : ℤ, (d.factorial : ℚ) * P.coeff d = (z : ℚ) := by
  classical
  have hdiff := Polynomial.backwardDiff_iter_eval_eq_factorial_mul_coeff hdeg (0 : ℚ)
  rw [backwardDiff_iter_eq_sum_range_ring] at hdiff
  let c : ℕ → ℤ := fun j ↦ Classical.choose (hP (-(j : ℤ)))
  have hc : ∀ j : ℕ, P.eval ((0 : ℚ) - (j : ℚ) * 1) = (c j : ℚ) := fun j ↦ by
    have hspec := Classical.choose_spec (hP (-(j : ℤ)))
    have harg : (0 : ℚ) - (j : ℚ) * 1 = ((-(j : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rwa [harg]
  refine ⟨∑ j ∈ Finset.range (d + 1), (-1 : ℤ) ^ j * (d.choose j : ℤ) * c j, ?_⟩
  rw [← hdiff]
  push_cast
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hc j]

private theorem coeff_pow_linear_top (A B : ℚ) (n : ℕ) :
    ((Polynomial.C A * Polynomial.X + Polynomial.C B) ^ n).coeff n = A ^ n := by
  rw [add_pow, finsetSum_coeff, Finset.sum_eq_single n]
  · rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one,
      mul_pow, ← C_pow, coeff_C_mul_X_pow]
    simp
  · intro k hk hkn
    rw [Finset.mem_range] at hk
    have hterm : (Polynomial.C A * Polynomial.X) ^ k * Polynomial.C B ^ (n - k) *
        ((n.choose k : ℕ) : ℚ[X]) =
        Polynomial.C (A ^ k * B ^ (n - k) * (n.choose k : ℚ)) * Polynomial.X ^ k := by
      rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast]
      simp only [C_mul, C_pow]; ring
    rw [hterm, coeff_C_mul_X_pow]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hkn
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hmem

private theorem coeff_pow_linear_sub_one (A B : ℚ) {n : ℕ} (hn : 1 ≤ n) :
    ((Polynomial.C A * Polynomial.X + Polynomial.C B) ^ n).coeff (n - 1) =
      (n : ℚ) * A ^ (n - 1) * B := by
  rw [add_pow, finsetSum_coeff, Finset.sum_eq_single (n - 1)]
  · have hsub : n - (n - 1) = 1 := by omega
    have hch : n.choose (n - 1) = n := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      simp
    have hterm : (Polynomial.C A * Polynomial.X) ^ (n - 1) *
        Polynomial.C B ^ (n - (n - 1)) * ((n.choose (n - 1) : ℕ) : ℚ[X]) =
        Polynomial.C ((n : ℚ) * A ^ (n - 1) * B) * Polynomial.X ^ (n - 1) := by
      rw [hsub, pow_one, hch, mul_pow, ← C_pow, ← C_eq_natCast]
      simp only [C_mul, C_pow]; ring
    rw [hterm, coeff_C_mul_X_pow]
    simp
  · intro k hk hne
    rw [Finset.mem_range] at hk
    have hterm : (Polynomial.C A * Polynomial.X) ^ k * Polynomial.C B ^ (n - k) *
        ((n.choose k : ℕ) : ℚ[X]) =
        Polynomial.C (A ^ k * B ^ (n - k) * (n.choose k : ℚ)) * Polynomial.X ^ k := by
      rw [mul_pow, ← C_pow, ← C_pow, ← C_eq_natCast]
      simp only [C_mul, C_pow]; ring
    rw [hterm, coeff_C_mul_X_pow]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
  · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

private theorem comp_linear_natDegree_le {P : ℚ[X]} {n : ℕ} (hdeg : P.natDegree ≤ n) (A B : ℚ) :
    (P.comp (Polynomial.C A * Polynomial.X + Polynomial.C B)).natDegree ≤ n := by
  refine natDegree_comp_le.trans ?_
  have hlin : (Polynomial.C A * Polynomial.X + Polynomial.C B).natDegree ≤ 1 :=
    natDegree_add_le_of_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (natDegree_C B).le
  exact (Nat.mul_le_mul_left _ hlin).trans (by simpa using hdeg)

private theorem comp_linear_coeff_top {P : ℚ[X]} {n : ℕ} (hdeg : P.natDegree ≤ n) (A B : ℚ) :
    (P.comp (Polynomial.C A * Polynomial.X + Polynomial.C B)).coeff n = P.coeff n * A ^ n := by
  conv_lhs =>
    rw [as_sum_range_C_mul_X_pow' P (lt_of_le_of_lt hdeg (Nat.lt_succ_self n)), sum_comp]
  rw [finsetSum_coeff, Finset.sum_eq_single n]
  · simp only [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul, coeff_pow_linear_top]
  · intro k hk hkn
    rw [Finset.mem_range] at hk
    simp only [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul]
    have hilt : ((Polynomial.C A * Polynomial.X + Polynomial.C B) ^ k).natDegree < n := by
      refine lt_of_le_of_lt (natDegree_pow_le.trans ?_) (by omega : k * 1 < n)
      exact Nat.mul_le_mul_left k
        (natDegree_add_le_of_le ((natDegree_C_mul_le _ _).trans natDegree_X_le) (natDegree_C B).le)
    rw [coeff_eq_zero_of_natDegree_lt hilt, mul_zero]
  · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hmem

end IntValuedPolynomials

/-! ### 2. Normalized isotropic intersection number $a(\mathbf{m})$ and `[DHMV, Lemma 2.2]` -/

section IsotropicIntersection

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]

/-- Equivalence $\int_X \ell^{2n} = 0 \iff q_X(\ell) = 0$ on a compact hyper-Kähler manifold. -/
theorem integralH2TopPow_eq_zero_iff_integralNorm_eq_zero
    (h : IsCompactHyperkahler E X)
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) {cX : ℚ}
    (hc : IsFujikiConstant E X h.finrank_pos L cX)
    (ℓ : (TopCat.of X).integralCohomology 2) :
    integralH2TopPow E X h.finrank_pos ℓ = 0 ↔
      L.integralNorm (hL.equivIntegralCohomology ℓ) = 0 := by
  have hfuj := hc.eval_equiv hL ℓ
  have hc_ne : cX ≠ 0 := hc.1.ne'
  have hn_ne : hyperkahlerHalfDim E ≠ 0 := (hyperkahlerHalfDim_pos h).ne'
  constructor
  · intro htop
    rw [htop, Int.cast_zero] at hfuj
    have hpow0 : (L.integralNorm (hL.equivIntegralCohomology ℓ) : ℚ) ^ hyperkahlerHalfDim E = 0 :=
      (mul_eq_zero.mp hfuj.symm).resolve_left hc_ne
    have hq0 : (L.integralNorm (hL.equivIntegralCohomology ℓ) : ℚ) = 0 := by
      by_contra hne
      exact pow_ne_zero (hyperkahlerHalfDim E) hne hpow0
    exact_mod_cast hq0
  · intro hnorm
    rw [hnorm, Int.cast_zero, zero_pow hn_ne, mul_zero] at hfuj
    exact_mod_cast hfuj

/-- Normalized middle intersection number $a(\mathbf{m}) = (\int_X \ell^n \smile \mathbf{m}^n) /
n!$ (integer division, proved exact when $q_X(\ell) = 0$ in `factorial_dvd_isotropic_cupProd`). -/
def isotropicMiddleIndex (h : IsCompactHyperkahler E X)
    (ℓ m : (TopCat.of X).integralCohomology 2) : ℤ :=
  integralH2CupProd E X h.finrank_pos
    (show hyperkahlerHalfDim E + hyperkahlerHalfDim E = Module.finrank ℂ E by
      have := two_mul_hyperkahlerHalfDim_eq_finrank h; omega) ℓ m /
    ((hyperkahlerHalfDim E).factorial : ℤ)

/-- Definitional formula for `isotropicMiddleIndex`. -/
theorem isotropicMiddleIndex_def (h : IsCompactHyperkahler E X)
    (ℓ m : (TopCat.of X).integralCohomology 2) :
    isotropicMiddleIndex h ℓ m =
      integralH2CupProd E X h.finrank_pos
        (show hyperkahlerHalfDim E + hyperkahlerHalfDim E = Module.finrank ℂ E by
          have := two_mul_hyperkahlerHalfDim_eq_finrank h; omega) ℓ m /
        ((hyperkahlerHalfDim E).factorial : ℤ) := (rfl)

/-- `[DHMV, Lemma 2.2]` proved under standard Lean axioms: when $q_X(\ell) = 0$, $n!$ divides
$\int_X \ell^n \smile \mathbf{m}^n$, so $\int_X \ell^n \smile \mathbf{m}^n = a(\mathbf{m}) \, n!$.
-/
theorem factorial_dvd_isotropic_cupProd
    (h : IsCompactHyperkahler E X)
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) {cX : ℚ}
    (hc : IsFujikiConstant E X h.finrank_pos L cX) {P_RR : ℚ[X]}
    (hP : IsHyperkahlerHRR E X L cX P_RR)
    {ℓ m : (TopCat.of X).integralCohomology 2}
    (hℓ : L.integralNorm (hL.equivIntegralCohomology ℓ) = 0) :
    (((hyperkahlerHalfDim E).factorial : ℤ) ∣
      integralH2CupProd E X h.finrank_pos
        (show hyperkahlerHalfDim E + hyperkahlerHalfDim E = Module.finrank ℂ E by
          have := two_mul_hyperkahlerHalfDim_eq_finrank h; omega) ℓ m) ∧
    integralH2CupProd E X h.finrank_pos
      (show hyperkahlerHalfDim E + hyperkahlerHalfDim E = Module.finrank ℂ E by
        have := two_mul_hyperkahlerHalfDim_eq_finrank h; omega) ℓ m =
      isotropicMiddleIndex h ℓ m * ((hyperkahlerHalfDim E).factorial : ℤ) := by
  set n := hyperkahlerHalfDim E
  have hn1 : 1 ≤ n := hyperkahlerHalfDim_pos h
  let ℓL := hL.equivIntegralCohomology ℓ
  let mL := hL.equivIntegralCohomology m
  let b : ℚ := L.integralForm ℓL mL
  let q₀ : ℚ := L.integralNorm mL
  let Pt : ℚ[X] := P_RR.comp (Polynomial.C (2 * b) * Polynomial.X + Polynomial.C q₀)
  have hPt_deg : Pt.natDegree ≤ n := comp_linear_natDegree_le hP.1 (2 * b) q₀
  have hPt_int : ∀ t : ℤ, ∃ z : ℤ, Pt.eval (t : ℚ) = (z : ℚ) := fun t ↦ by
    have hnorm : (L.integralNorm (hL.equivIntegralCohomology (t • ℓ + m)) : ℚ) =
        2 * b * (t : ℚ) + q₀ := by
      have heq : hL.equivIntegralCohomology (t • ℓ + m) = t • ℓL + mL := by simp [ℓL, mL]
      rw [heq, L.integralNorm_add, L.integralNorm_zsmul, hℓ, mul_zero, zero_add]
      simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat, b, q₀]
      ring
    obtain ⟨z, hz⟩ := hP.2.2.2 (t • ℓ + m) (hL.equivIntegralCohomology (t • ℓ + m))
      (hL.coe_equivIntegralCohomology _)
    refine ⟨z, ?_⟩
    simp only [Pt, eval_comp, eval_add, eval_mul, eval_C, eval_X]
    rw [← hnorm]
    exact hz
  obtain ⟨a, ha⟩ := factorial_mul_coeff_int_of_eval_int hPt_deg hPt_int
  have hcoeff : Pt.coeff n = (cX / ((2 * n).factorial : ℚ)) * (2 : ℚ) ^ n * b ^ n := by
    rw [comp_linear_coeff_top hP.1, hP.2.1, mul_pow]; ring
  have hfuj := fujiki_cupProd_isotropic (m := m) h hL hc hℓ
  rw [doubleFactorial_two_mul_sub_one_eq n hn1] at hfuj
  let I : ℤ := integralH2CupProd E X h.finrank_pos
    (show n + n = Module.finrank ℂ E by have := two_mul_hyperkahlerHalfDim_eq_finrank h; omega) ℓ m
  change cX * b ^ n = ((I : ℚ) / (n.factorial : ℚ)) *
    (((2 * n).factorial : ℚ) / (2 ^ n * (n.factorial : ℚ))) at hfuj
  have hfac2 : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac1 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2p : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have ha_eq : (I : ℚ) = (a : ℚ) * (n.factorial : ℚ) := by
    rw [hcoeff] at ha
    have h1 : (n.factorial : ℚ) * ((cX * b ^ n) * (2 : ℚ) ^ n / ((2 * n).factorial : ℚ)) =
        (a : ℚ) := by linear_combination ha
    rw [hfuj] at h1
    field_simp at h1
    linarith
  have hI : I = a * (n.factorial : ℤ) := by exact_mod_cast ha_eq
  have hdvd : (n.factorial : ℤ) ∣ I := ⟨a, by rw [hI, mul_comm]⟩
  refine ⟨hdvd, ?_⟩
  rw [isotropicMiddleIndex_def]
  change I = (I / (n.factorial : ℤ)) * (n.factorial : ℤ)
  exact (Int.ediv_mul_cancel hdvd).symm

/-- Exact middle intersection formula $\int_X \ell^n \smile \mathbf{m}^n = a(\mathbf{m}) \, n!$ for
an isotropic class $\ell$. -/
theorem integralH2CupProd_eq_isotropicMiddleIndex_mul_factorial
    (h : IsCompactHyperkahler E X)
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) {cX : ℚ}
    (hc : IsFujikiConstant E X h.finrank_pos L cX) {P_RR : ℚ[X]}
    (hP : IsHyperkahlerHRR E X L cX P_RR)
    {ℓ m : (TopCat.of X).integralCohomology 2}
    (hℓ : L.integralNorm (hL.equivIntegralCohomology ℓ) = 0) :
    integralH2CupProd E X h.finrank_pos
      (show hyperkahlerHalfDim E + hyperkahlerHalfDim E = Module.finrank ℂ E by
        have := two_mul_hyperkahlerHalfDim_eq_finrank h; omega) ℓ m =
      isotropicMiddleIndex h ℓ m * ((hyperkahlerHalfDim E).factorial : ℤ) :=
  (factorial_dvd_isotropic_cupProd (m := m) h hL hc hP hℓ).2

/-- Equation `\eqref{cxa}`: $c_X q_X(\ell, \mathbf{m})^n = a(\mathbf{m}) (2n - 1)!!$ for any
isotropic class $\ell$. -/
theorem fujikiConst_mul_pairing_pow_eq
    (h : IsCompactHyperkahler E X)
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) {cX : ℚ}
    (hc : IsFujikiConstant E X h.finrank_pos L cX) {P_RR : ℚ[X]}
    (hP : IsHyperkahlerHRR E X L cX P_RR)
    {ℓ m : (TopCat.of X).integralCohomology 2}
    (hℓ : L.integralNorm (hL.equivIntegralCohomology ℓ) = 0) :
    cX * (L.integralForm (hL.equivIntegralCohomology ℓ) (hL.equivIntegralCohomology m) : ℚ) ^
        (hyperkahlerHalfDim E) =
      (isotropicMiddleIndex h ℓ m : ℚ) * ((2 * hyperkahlerHalfDim E - 1).doubleFactorial : ℚ) := by
  have hfuj := fujiki_cupProd_isotropic (m := m) h hL hc hℓ
  have hdiv := (factorial_dvd_isotropic_cupProd (m := m) h hL hc hP hℓ).2
  rw [hfuj, hdiv, Int.cast_mul, Int.cast_natCast]
  have hfac : ((hyperkahlerHalfDim E).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- When $q_X(\ell, \mathbf{m}) > 0$ and $q_X(\ell) = 0$, we have $a(\mathbf{m}) \ge 1$. -/
theorem isotropicMiddleIndex_pos_of_pairing_pos
    (h : IsCompactHyperkahler E X)
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) {cX : ℚ}
    (hc : IsFujikiConstant E X h.finrank_pos L cX) {P_RR : ℚ[X]}
    (hP : IsHyperkahlerHRR E X L cX P_RR)
    {ℓ m : (TopCat.of X).integralCohomology 2}
    (hℓ : L.integralNorm (hL.equivIntegralCohomology ℓ) = 0)
    (hpair : 0 < L.integralForm (hL.equivIntegralCohomology ℓ) (hL.equivIntegralCohomology m)) :
    0 < isotropicMiddleIndex h ℓ m := by
  have heq := fujikiConst_mul_pairing_pow_eq (m := m) h hL hc hP hℓ
  have hpairQ : (0 : ℚ) <
      (L.integralForm (hL.equivIntegralCohomology ℓ) (hL.equivIntegralCohomology m) : ℚ) := by
    exact_mod_cast hpair
  have hlhs_pos : 0 < cX *
      (L.integralForm (hL.equivIntegralCohomology ℓ) (hL.equivIntegralCohomology m) : ℚ) ^
        (hyperkahlerHalfDim E) :=
    mul_pos hc.1 (pow_pos hpairQ _)
  rw [heq] at hlhs_pos
  have hdf_pos : (0 : ℚ) < ((2 * hyperkahlerHalfDim E - 1).doubleFactorial : ℚ) :=
    Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  have haQ : (0 : ℚ) < (isotropicMiddleIndex h ℓ m : ℚ) :=
    pos_of_mul_pos_left hlhs_pos hdf_pos.le
  exact_mod_cast haQ

/-- Conversely, when $n$ is odd, $q_X(\ell) = 0$, and $a(\mathbf{m}) > 0$, the pairing
$q_X(\ell, \mathbf{m})$ is automatically strictly positive. -/
theorem pairing_pos_of_odd_of_isotropicMiddleIndex_pos
    (h : IsCompactHyperkahler E X) (hodd : Odd (hyperkahlerHalfDim E))
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) {cX : ℚ}
    (hc : IsFujikiConstant E X h.finrank_pos L cX) {P_RR : ℚ[X]}
    (hP : IsHyperkahlerHRR E X L cX P_RR)
    {ℓ m : (TopCat.of X).integralCohomology 2}
    (hℓ : L.integralNorm (hL.equivIntegralCohomology ℓ) = 0)
    (ha : 0 < isotropicMiddleIndex h ℓ m) :
    0 < L.integralForm (hL.equivIntegralCohomology ℓ) (hL.equivIntegralCohomology m) := by
  have heq := fujikiConst_mul_pairing_pow_eq (m := m) h hL hc hP hℓ
  have hdf_pos : (0 : ℚ) < ((2 * hyperkahlerHalfDim E - 1).doubleFactorial : ℚ) :=
    Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  have haQ : (0 : ℚ) < (isotropicMiddleIndex h ℓ m : ℚ) := by exact_mod_cast ha
  have hrhs_pos : 0 < cX *
      (L.integralForm (hL.equivIntegralCohomology ℓ) (hL.equivIntegralCohomology m) : ℚ) ^
        (hyperkahlerHalfDim E) := by
    rw [heq]; exact mul_pos haQ hdf_pos
  have hpow_pos : 0 <
      (L.integralForm (hL.equivIntegralCohomology ℓ) (hL.equivIntegralCohomology m) : ℚ) ^
        (hyperkahlerHalfDim E) :=
    pos_of_mul_pos_right hrhs_pos hc.1.le
  by_contra hle
  push Not at hle
  have hleQ : (L.integralForm (hL.equivIntegralCohomology ℓ) (hL.equivIntegralCohomology m) : ℚ) ≤
      0 := by exact_mod_cast hle
  have hpow_nonpos :
      (L.integralForm (hL.equivIntegralCohomology ℓ) (hL.equivIntegralCohomology m) : ℚ) ^
        (hyperkahlerHalfDim E) ≤ 0 :=
    Odd.pow_nonpos hodd hleQ
  linarith

end IsotropicIntersection

/-! ### 3. Equation `\eqref{mxroot}`, Lemma 4.1 (`\label{le1}`), and Lemma 4.2 (`\label{le2}`) -/

section BoundsAndLemmas

/-- Equation `\eqref{mxroot}` (rational power form) and universal $C_n$ bound when $A_X < 1$ and
$q_X(\ell, \mathbf{m}) > 0$:
$a(\mathbf{m}) \, m_X^n < 2^n \, n! \, q_X(\ell, \mathbf{m})^n$ and $m_X^n < 2^n C_n$. -/
theorem mX_pow_lt_bounds
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    {h : IsCompactHyperkahler E X}
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    {cX : ℚ} {P_RR : ℚ[X]} {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
    {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)} {mX A_X : ℚ} {Q_RR : ℚ[X]}
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    (hA1 : A_X < 1)
    {ℓ m : (TopCat.of X).integralCohomology 2}
    (hℓ : L.integralNorm (hc.isBeauvilleFujikiLattice.equivIntegralCohomology ℓ) = 0)
    (hpair : 0 < L.integralForm (hc.isBeauvilleFujikiLattice.equivIntegralCohomology ℓ)
      (hc.isBeauvilleFujikiLattice.equivIntegralCohomology m)) :
    (isotropicMiddleIndex h ℓ m : ℚ) * mX ^ (hyperkahlerHalfDim E) <
      (2 : ℚ) ^ (hyperkahlerHalfDim E) * ((hyperkahlerHalfDim E).factorial : ℚ) *
        (L.integralForm (hc.isBeauvilleFujikiLattice.equivIntegralCohomology ℓ)
          (hc.isBeauvilleFujikiLattice.equivIntegralCohomology m) : ℚ) ^ (hyperkahlerHalfDim E) ∧
    mX ^ (hyperkahlerHalfDim E) <
      (2 : ℚ) ^ (hyperkahlerHalfDim E) * (squareDiffGcd (hyperkahlerHalfDim E) : ℚ) := by
  set n := hyperkahlerHalfDim E
  have hn1 : 1 ≤ n := hyperkahlerHalfDim_pos h
  have hc_pos : 0 < cX := hc.isFujikiConstant.1
  have hm_pos : 0 < mX := hc.mX_pos
  have hcX_eq := hc.cX_eq
  change cX = ((2 * n).factorial : ℚ) * A_X / mX ^ n at hcX_eq
  have hm_pow_eq : mX ^ n = ((2 * n).factorial : ℚ) * A_X / cX := by
    have hm_ne : mX ^ n ≠ 0 := pow_ne_zero n hm_pos.ne'
    have hc_ne : cX ≠ 0 := hc_pos.ne'
    have hA_ne : A_X ≠ 0 := hc.aX_pos.ne'
    rw [hcX_eq]; field_simp
  have hm_pow_lt : mX ^ n < ((2 * n).factorial : ℚ) / cX := by
    rw [hm_pow_eq]
    have hfac_pos : (0 : ℚ) < ((2 * n).factorial : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    exact div_lt_div_of_pos_right (by nlinarith) hc_pos
  refine ⟨?_, ?_⟩
  · have hcxa := fujikiConst_mul_pairing_pow_eq (m := m) h hc.isBeauvilleFujikiLattice
      hc.isFujikiConstant hc.isHyperkahlerHRR hℓ
    rw [doubleFactorial_two_mul_sub_one_eq n hn1] at hcxa
    have ha_pos : (0 : ℚ) < (isotropicMiddleIndex h ℓ m : ℚ) := by
      exact_mod_cast isotropicMiddleIndex_pos_of_pairing_pos h hc.isBeauvilleFujikiLattice
        hc.isFujikiConstant hc.isHyperkahlerHRR hℓ hpair
    have hmul := mul_lt_mul_of_pos_left hm_pow_lt ha_pos
    have hrhs : (isotropicMiddleIndex h ℓ m : ℚ) * (((2 * n).factorial : ℚ) / cX) =
        (2 : ℚ) ^ n * (n.factorial : ℚ) *
          (L.integralForm (hc.isBeauvilleFujikiLattice.equivIntegralCohomology ℓ)
            (hc.isBeauvilleFujikiLattice.equivIntegralCohomology m) : ℚ) ^ n := by
      have hc_ne : cX ≠ 0 := hc_pos.ne'
      have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have h2_ne : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
      field_simp at hcxa ⊢
      linarith
    rwa [hrhs] at hmul
  · have hge := fujikiConst_ge_lowerBound h hc.isBeauvilleFujikiLattice hc.isFujikiConstant
      hc.isHyperkahlerHRR
    have hden_pos : 0 < (2 : ℚ) ^ n * (squareDiffGcd n : ℚ) :=
      mul_pos (by positivity) (Nat.cast_pos.mpr (squareDiffGcd_pos n))
    have hle_div : ((2 * n).factorial : ℚ) / cX ≤ (2 : ℚ) ^ n * (squareDiffGcd n : ℚ) := by
      rw [div_le_iff₀ hc_pos]
      have hge' := (div_le_iff₀ hden_pos).mp hge
      linarith
    exact lt_of_lt_of_le hm_pow_lt hle_div

/-- Lemma 4.1 (`\label{le1}`): for any isotropic class $\ell$ and class $\mathbf{m}$,
$(n! : \mathbb{Z}) \, q_X(\ell, \mathbf{m})^n \mid a(\mathbf{m}) \, C_n$, and if $q_X$ is not even,
$(n! : \mathbb{Z}) \, 2^n \, q_X(\ell, \mathbf{m})^n \mid a(\mathbf{m}) \, C_n$. -/
theorem lemma41_dvd_isotropicMiddleIndex_mul_squareDiffGcd
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    (h : IsCompactHyperkahler E X)
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) {cX : ℚ}
    (hc : IsFujikiConstant E X h.finrank_pos L cX) {P_RR : ℚ[X]}
    (hP : IsHyperkahlerHRR E X L cX P_RR)
    {ℓ m : (TopCat.of X).integralCohomology 2}
    (hℓ : L.integralNorm (hL.equivIntegralCohomology ℓ) = 0) :
    let n := hyperkahlerHalfDim E
    let b := L.integralForm (hL.equivIntegralCohomology ℓ) (hL.equivIntegralCohomology m)
    (((n.factorial : ℤ) * b ^ n) ∣ isotropicMiddleIndex h ℓ m * (squareDiffGcd n : ℤ)) ∧
      (¬ L.IsEven →
        ((n.factorial : ℤ) * (2 : ℤ) ^ n * b ^ n) ∣
          isotropicMiddleIndex h ℓ m * (squareDiffGcd n : ℤ)) := by
  intro n b
  have hn1 : 1 ≤ n := hyperkahlerHalfDim_pos h
  have hcxa := fujikiConst_mul_pairing_pow_eq (m := m) h hL hc hP hℓ
  rw [doubleFactorial_two_mul_sub_one_eq n hn1] at hcxa
  change cX * (b : ℚ) ^ n = (isotropicMiddleIndex h ℓ m : ℚ) *
    (((2 * n).factorial : ℚ) / (2 ^ n * (n.factorial : ℚ))) at hcxa
  have hfac2 : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac1 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2p : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  refine ⟨?_, fun hodd ↦ ?_⟩
  · obtain ⟨z, hz⟩ := hrr_coeff_mul_two_pow_mul_squareDiffGcd_int hL hP (le_refl n)
    rw [hP.2.1] at hz
    have hmul : (isotropicMiddleIndex h ℓ m : ℚ) * (squareDiffGcd n : ℚ) =
        (z : ℚ) * ((n.factorial : ℚ) * (b : ℚ) ^ n) := by
      have h1 := congrArg (· * ((b : ℚ) ^ n * (n.factorial : ℚ))) hz
      have h2 : cX / ((2 * n).factorial : ℚ) * ((2 : ℚ) ^ n * (squareDiffGcd n : ℚ)) *
          ((b : ℚ) ^ n * (n.factorial : ℚ)) =
          (cX * (b : ℚ) ^ n) * ((2 : ℚ) ^ n * (n.factorial : ℚ)) *
            (squareDiffGcd n : ℚ) / ((2 * n).factorial : ℚ) := by ring
      rw [h2, hcxa] at h1
      field_simp at h1
      linarith
    have hint : isotropicMiddleIndex h ℓ m * (squareDiffGcd n : ℤ) =
        z * ((n.factorial : ℤ) * b ^ n) := by exact_mod_cast hmul
    exact ⟨z, by rw [hint, mul_comm]⟩
  · obtain ⟨z, hz⟩ := hrr_coeff_mul_squareDiffGcd_int_of_not_isEven hL hodd hP (le_refl n)
    rw [hP.2.1] at hz
    have hmul : (isotropicMiddleIndex h ℓ m : ℚ) * (squareDiffGcd n : ℚ) =
        (z : ℚ) * ((n.factorial : ℚ) * (2 : ℚ) ^ n * (b : ℚ) ^ n) := by
      have h1 := congrArg (· * ((b : ℚ) ^ n * (2 : ℚ) ^ n * (n.factorial : ℚ))) hz
      have h2 : cX / ((2 * n).factorial : ℚ) * (squareDiffGcd n : ℚ) *
          ((b : ℚ) ^ n * (2 : ℚ) ^ n * (n.factorial : ℚ)) =
          (cX * (b : ℚ) ^ n) * ((2 : ℚ) ^ n * (n.factorial : ℚ)) *
            (squareDiffGcd n : ℚ) / ((2 * n).factorial : ℚ) := by ring
      rw [h2, hcxa] at h1
      field_simp at h1
      linarith
    have hint : isotropicMiddleIndex h ℓ m * (squareDiffGcd n : ℤ) =
        z * ((n.factorial : ℤ) * (2 : ℤ) ^ n * b ^ n) := by exact_mod_cast hmul
    exact ⟨z, by rw [hint, mul_comm]⟩

/-- Lemma 4.2 (`\label{le2}`): when $q_X(\ell) = 0$ and $q_X(\ell, \mathbf{m}) \neq 0$,
$$a(\mathbf{m}) \Bigl(\frac{q_X(\mathbf{m}) + n_X}{2 \, q_X(\ell, \mathbf{m})} -
\frac{n - 1}{2}\Bigr) \in \mathbb{Z}.$$
Moreover, when $a(\mathbf{m}) \neq 0$, $n_X \in \mathbb{Z} +
\frac{2 \, q_X(\ell, \mathbf{m})}{a(\mathbf{m})} \mathbb{Z}$, so $n_X \in \mathbb{Z}$ whenever
$a(\mathbf{m}) \in \{1, 2\}$. -/
theorem lemma42_subleading_integrality
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    {h : IsCompactHyperkahler E X}
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    {cX : ℚ} {P_RR : ℚ[X]} {c₂ : deRhamCohomology 𝓘(ℝ, E) X 4}
    {chEven : (k : ℕ) → deRhamCohomology 𝓘(ℝ, E) X (4 * k)} {mX A_X : ℚ} {Q_RR : ℚ[X]}
    (hc : IsHyperkahlerCharacteristic E X h L cX P_RR c₂ chEven mX A_X Q_RR)
    {ℓ m : (TopCat.of X).integralCohomology 2}
    (hℓ : L.integralNorm (hc.isBeauvilleFujikiLattice.equivIntegralCohomology ℓ) = 0)
    (hb_ne : L.integralForm (hc.isBeauvilleFujikiLattice.equivIntegralCohomology ℓ)
      (hc.isBeauvilleFujikiLattice.equivIntegralCohomology m) ≠ 0) :
    let n := hyperkahlerHalfDim E
    let b : ℤ := L.integralForm (hc.isBeauvilleFujikiLattice.equivIntegralCohomology ℓ)
      (hc.isBeauvilleFujikiLattice.equivIntegralCohomology m)
    let qm : ℤ := L.integralNorm (hc.isBeauvilleFujikiLattice.equivIntegralCohomology m)
    let a : ℤ := isotropicMiddleIndex h ℓ m
    let nX : ℚ := 2 * mX
    (∃ z : ℤ, (a : ℚ) * (((qm : ℚ) + nX) / (2 * (b : ℚ)) - ((n : ℚ) - 1) / 2) = (z : ℚ)) ∧
      (a ≠ 0 → ∃ u v : ℤ, nX = (u : ℚ) + (2 * (b : ℚ) / (a : ℚ)) * (v : ℚ)) ∧
      ((a = 1 ∨ a = 2) → ∃ k : ℤ, nX = (k : ℚ)) := by
  intro n b qm a nX
  have hn1 : 1 ≤ n := hyperkahlerHalfDim_pos h
  have hbQ_ne : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb_ne
  have hfac2 : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac1 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hfac_sub : ((n - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac_rel : (n.factorial : ℚ) = (n : ℚ) * ((n - 1).factorial : ℚ) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [hk, Nat.factorial_succ]; simp [mul_comm]
  have hcxa := fujikiConst_mul_pairing_pow_eq (m := m) h hc.isBeauvilleFujikiLattice
    hc.isFujikiConstant hc.isHyperkahlerHRR hℓ
  rw [doubleFactorial_two_mul_sub_one_eq n hn1] at hcxa
  change cX * (b : ℚ) ^ n = (a : ℚ) * (((2 * n).factorial : ℚ) / (2 ^ n * (n.factorial : ℚ)))
    at hcxa
  let lin : ℚ[X] := Polynomial.C (2 * (b : ℚ)) * Polynomial.X + Polynomial.C (qm : ℚ)
  let Pt : ℚ[X] := P_RR.comp lin
  let Gt : ℚ[X] := Pt - Polynomial.C (a : ℚ) * risingBinomPoly n
  have hPt_top : Pt.coeff n = (a : ℚ) / (n.factorial : ℚ) := by
    rw [comp_linear_coeff_top hc.isHyperkahlerHRR.1, hc.isHyperkahlerHRR.2.1, mul_pow]
    have h2p : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    have hb_pow : (b : ℚ) ^ n ≠ 0 := pow_ne_zero n hbQ_ne
    have h1 : (cX * (b : ℚ) ^ n) * (2 : ℚ) ^ n =
        (a : ℚ) * ((2 * n).factorial : ℚ) / (n.factorial : ℚ) := by
      rw [hcxa]; field_simp
    calc cX / ((2 * n).factorial : ℚ) * (2 ^ n * (b : ℚ) ^ n)
        = ((cX * (b : ℚ) ^ n) * (2 : ℚ) ^ n) / ((2 * n).factorial : ℚ) := by ring
      _ = ((a : ℚ) * ((2 * n).factorial : ℚ) / (n.factorial : ℚ)) /
            ((2 * n).factorial : ℚ) := by rw [h1]
      _ = (a : ℚ) / (n.factorial : ℚ) := by field_simp
  have hGt_deg : Gt.natDegree ≤ n - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with hnk | hgt
    · have hkn : k = n := by omega
      subst hkn
      rw [coeff_sub, hPt_top, coeff_C_mul, risingBinomPoly_coeff_top, div_eq_mul_inv, sub_self]
    · have hkn : n < k := by omega
      rw [coeff_sub,
        coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt (comp_linear_natDegree_le hc.isHyperkahlerHRR.1 _ _) hkn),
        coeff_eq_zero_of_natDegree_lt
          (lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans (risingBinomPoly_natDegree_le n)) hkn),
        sub_zero]
  have hPt_sub1 : Pt.coeff (n - 1) =
      (a : ℚ) * ((qm : ℚ) + nX) / (2 * (b : ℚ) * ((n - 1).factorial : ℚ)) := by
    let Lead : ℚ[X] :=
      Polynomial.C (cX / ((2 * n).factorial : ℚ)) * (Polynomial.X + Polynomial.C nX) ^ n
    have hLead_comp : Lead.comp lin = Polynomial.C (cX / ((2 * n).factorial : ℚ)) *
        (Polynomial.C (2 * (b : ℚ)) * Polynomial.X + Polynomial.C ((qm : ℚ) + nX)) ^ n := by
      simp only [Lead, mul_comp, C_comp, pow_comp, add_comp, X_comp]
      congr 2; simp only [lin, C_add]; ring
    have hrem_zero : ((P_RR - Lead).comp lin).coeff (n - 1) = 0 := by
      rcases eq_or_lt_of_le hn1 with hn_eq1 | hn_gt1
      · have h1 := hrr_eq_leading_X_add_nX_of_halfDim_one hc hn_eq1.symm
        have hzero : P_RR - Lead = 0 := by
          simp only [Lead, ← hn_eq1, pow_one, Nat.mul_one, show (2 : ℕ).factorial = 2 by rfl]
          rw [h1]
          dsimp only [nX]
          norm_num
        rw [hzero, zero_comp, coeff_zero]
      · have hrem_deg := comp_linear_natDegree_le
          (hrr_sub_leading_X_add_nX_natDegree_le hc hn_gt1) (2 * (b : ℚ)) (qm : ℚ)
        exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hrem_deg (by omega))
    have hPt_eq_Lead : Pt.coeff (n - 1) = (Lead.comp lin).coeff (n - 1) := by
      have hsub : Pt - Lead.comp lin = (P_RR - Lead).comp lin := sub_comp.symm
      have hc0 := congrArg (·.coeff (n - 1)) hsub
      rw [coeff_sub, hrem_zero] at hc0
      exact sub_eq_zero.mp hc0
    rw [hPt_eq_Lead, hLead_comp, coeff_C_mul, coeff_pow_linear_sub_one _ _ hn1, mul_pow]
    have hpow_split : (2 : ℚ) ^ n * (b : ℚ) ^ n =
        (2 * (b : ℚ)) * ((2 : ℚ) ^ (n - 1) * (b : ℚ) ^ (n - 1)) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [hk]; simp only [Nat.succ_sub_one, pow_succ']; ring
    have hcX_sub : cX * ((2 : ℚ) ^ (n - 1) * (b : ℚ) ^ (n - 1)) =
        (a : ℚ) * ((2 * n).factorial : ℚ) / (2 * (b : ℚ) * (n.factorial : ℚ)) := by
      have h1 : (cX * (b : ℚ) ^ n) * (2 : ℚ) ^ n =
          (a : ℚ) * ((2 * n).factorial : ℚ) / (n.factorial : ℚ) := by
        have h2p : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
        rw [hcxa]; field_simp
      have hrew : (cX * (b : ℚ) ^ n) * (2 : ℚ) ^ n =
          (2 * (b : ℚ)) * (cX * ((2 : ℚ) ^ (n - 1) * (b : ℚ) ^ (n - 1))) := by
        calc (cX * (b : ℚ) ^ n) * (2 : ℚ) ^ n
            = cX * ((2 : ℚ) ^ n * (b : ℚ) ^ n) := by ring
          _ = (2 * (b : ℚ)) * (cX * ((2 : ℚ) ^ (n - 1) * (b : ℚ) ^ (n - 1))) := by
                rw [hpow_split]; ring
      rw [hrew] at h1
      field_simp at h1 ⊢
      linarith
    calc cX / ((2 * n).factorial : ℚ) * ((n : ℚ) * (2 ^ (n - 1) * (b : ℚ) ^ (n - 1)) *
            ((qm : ℚ) + nX))
        = (cX * (2 ^ (n - 1) * (b : ℚ) ^ (n - 1))) * (n : ℚ) * ((qm : ℚ) + nX) /
            ((2 * n).factorial : ℚ) := by ring
      _ = ((a : ℚ) * ((2 * n).factorial : ℚ) / (2 * (b : ℚ) * (n.factorial : ℚ))) *
            (n : ℚ) * ((qm : ℚ) + nX) / ((2 * n).factorial : ℚ) := by rw [hcX_sub]
      _ = (a : ℚ) * ((qm : ℚ) + nX) / (2 * (b : ℚ) * ((n - 1).factorial : ℚ)) := by
            rw [hfac_rel]
            have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp
  have hGt_int : ∀ t : ℤ, ∃ z : ℤ, Gt.eval (t : ℚ) = (z : ℚ) := fun t ↦ by
    have hnorm :
        (L.integralNorm (hc.isBeauvilleFujikiLattice.equivIntegralCohomology (t • ℓ + m)) : ℚ) =
        2 * (b : ℚ) * (t : ℚ) + (qm : ℚ) := by
      have heq : hc.isBeauvilleFujikiLattice.equivIntegralCohomology (t • ℓ + m) =
          t • hc.isBeauvilleFujikiLattice.equivIntegralCohomology ℓ +
            hc.isBeauvilleFujikiLattice.equivIntegralCohomology m := by simp
      rw [heq, L.integralNorm_add, L.integralNorm_zsmul, hℓ, mul_zero, zero_add]
      simp only [map_zsmul, LinearMap.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
        Int.cast_ofNat, b, qm]
      ring
    obtain ⟨z₁, hz₁⟩ := hc.isHyperkahlerHRR.2.2.2 (t • ℓ + m)
      (hc.isBeauvilleFujikiLattice.equivIntegralCohomology (t • ℓ + m))
      (hc.isBeauvilleFujikiLattice.coe_equivIntegralCohomology _)
    obtain ⟨z₂, hz₂⟩ := risingBinomPoly_eval_int n t
    refine ⟨z₁ - a * z₂, ?_⟩
    have hPt_ev : Pt.eval (t : ℚ) = (z₁ : ℚ) := by
      simp only [Pt, lin, eval_comp, eval_add, eval_mul, eval_C, eval_X]
      rw [← hnorm]
      exact hz₁
    simp only [Gt, eval_sub, eval_mul, eval_C, hPt_ev, hz₂, Int.cast_sub, Int.cast_mul]
  obtain ⟨z, hz⟩ := factorial_mul_coeff_int_of_eval_int hGt_deg hGt_int
  have hz_eq : (a : ℚ) * (((qm : ℚ) + nX) / (2 * (b : ℚ)) - ((n : ℚ) - 1) / 2) = (z : ℚ) := by
    rw [show Gt = Pt - Polynomial.C (a : ℚ) * risingBinomPoly n from rfl, coeff_sub, hPt_sub1,
      coeff_C_mul, risingBinomPoly_coeff_sub_one hn1] at hz
    field_simp at hz ⊢
    linarith
  refine ⟨⟨z, hz_eq⟩, fun ha_ne ↦ ?_, fun ha12 ↦ ?_⟩
  · have haQ_ne : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha_ne
    refine ⟨((n : ℤ) - 1) * b - qm, z, ?_⟩
    push_cast
    field_simp at hz_eq ⊢
    linarith
  · rcases ha12 with ha1 | ha2
    · refine ⟨((n : ℤ) - 1) * b - qm + 2 * b * z, ?_⟩
      rw [ha1, Int.cast_one, one_mul] at hz_eq
      push_cast
      field_simp at hz_eq
      linarith
    · refine ⟨((n : ℤ) - 1) * b - qm + b * z, ?_⟩
      rw [ha2, Int.cast_ofNat] at hz_eq
      push_cast
      field_simp at hz_eq
      linarith

end BoundsAndLemmas

end Papers.arxiv_2506_04177

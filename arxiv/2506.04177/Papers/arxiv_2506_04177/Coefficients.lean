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
public import PaperLib.Geometry.Complex.Hyperkahler.Invariants
public import Papers.arxiv_2506_04177.SquareDiffGcd

import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Denominators and Lower Bounds for HRR Coefficients and Fujiki Constants

This module formalizes the remaining results of Section 3 of Debarre--Jiang (`arXiv:2506.04177v1`),
establishing denominator bounds on the coefficients of the Huybrechts--Riemann--Roch polynomial
$P_{RR,X}$ and the Fujiki constant $c_X$ (Proposition 3.1), the explicit cases $n = 2, 3$ and
universal lower bound $c_X \ge (2n)! / (2^n C_n)$, and Remark 3.2 via iterated finite
differences.

## Main declarations

* `Papers.«arxiv-2506.04177».hrr_coeff_mul_integralNorm_pow_mem_int`: lattice-level divisibility
  $C_n \, q_X(x)^i \, a_i \in \mathbb{Z}$ for every $x \in L$ and $i \le n$.
* `Papers.«arxiv-2506.04177».hrr_coeff_mem_div_even`,
  `Papers.«arxiv-2506.04177».hrr_coeff_mul_two_pow_mul_squareDiffGcd_int`,
  `Papers.«arxiv-2506.04177».hrr_coeff_mem_div_of_not_isEven`,
  `Papers.«arxiv-2506.04177».hrr_coeff_mul_squareDiffGcd_int_of_not_isEven`:
  Proposition 3.1 coefficient membership $a_i \in \frac{1}{2^i C_n} \mathbb{Z}$ (and
  $a_i \in \frac{1}{C_n} \mathbb{Z}$ when $q_X$ is odd).
* `Papers.«arxiv-2506.04177».fujikiConst_mem_div_even`,
  `Papers.«arxiv-2506.04177».fujikiConst_mem_div_of_not_isEven`:
  $c_X \in \frac{(2n)!}{2^n C_n} \mathbb{Z}$ (and $\frac{(2n)!}{C_n} \mathbb{Z}$ when $q_X$ is
  odd).
* `Papers.«arxiv-2506.04177».fujikiConst_half_int_of_halfDim_two`,
  `Papers.«arxiv-2506.04177».fujikiConst_fortyEight_int_of_halfDim_three`,
  `Papers.«arxiv-2506.04177».fujikiConst_ge_lowerBound`: explicit cases $c_X \in \frac{1}{2}
  \mathbb{Z}$ ($n = 2$), $c_X \in \frac{1}{48} \mathbb{Z}$ ($n = 3$), and the lower bound
  $c_X \ge \frac{(2n)!}{2^n C_n}$.
* `Papers.«arxiv-2506.04177».hrr_leadingCoeff_of_eval_large_even_int`,
  `Papers.«arxiv-2506.04177».fujikiConst_dvd_doubleFactorial_of_all_large_even_repr`:
  Remark 3.2 showing $c_X \in (2n - 1)!! \mathbb{Z}$ when $q_X$ represents all sufficiently
  large even integers.
-/

public section

namespace Papers.arxiv_2506_04177

open ComplexManifold Polynomial TauCeti
open scoped ContDiff Manifold TensorProduct

section LatticePolynomialDivisibility

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X]

/-- Evaluating the Huybrechts--Riemann--Roch polynomial at `(r ^ 2 : ℤ) * L.integralNorm x`
yields an integer for every `x : L` and `r : ℤ`. -/
theorem hrr_eval_zsmul_int
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) {cX : ℚ} {P_RR : ℚ[X]}
    (hP : IsHyperkahlerHRR E X L cX P_RR) (x : L) (r : ℤ) :
    ∃ k : ℤ, P_RR.eval (((r ^ 2 : ℤ) : ℚ) * (L.integralNorm x : ℚ)) = (k : ℚ) := by
  let α : (TopCat.of X).integralCohomology 2 := hL.equivIntegralCohomology.symm (r • x)
  have hmap : ((r • x : L) : ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2) =
      integralH2ToRat X α := by
    have hcoe : ((hL.equivIntegralCohomology α : L) : ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2) =
        integralH2ToRat X α := hL.coe_equivIntegralCohomology α
    rwa [show hL.equivIntegralCohomology α = r • x from LinearEquiv.apply_symm_apply _ _] at hcoe
  obtain ⟨k, hk⟩ := hP.2.2.2 α (r • x) hmap
  refine ⟨k, ?_⟩
  have hnorm : (L.integralNorm (r • x) : ℚ) = ((r ^ 2 : ℤ) : ℚ) * (L.integralNorm x : ℚ) := by
    rw [L.integralNorm_zsmul]
    push_cast
    rfl
  rwa [← hnorm]

/-- Lattice-level divisibility for Proposition 3.1: for every `x : L` and `i ≤ n`,
`C_n * q_X(x) ^ i * a_i ∈ ℤ`. -/
theorem hrr_coeff_mul_integralNorm_pow_mem_int
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) {cX : ℚ} {P_RR : ℚ[X]}
    (hP : IsHyperkahlerHRR E X L cX P_RR) (x : L) {i : ℕ}
    (hi : i ≤ hyperkahlerHalfDim E) :
    ∃ z : ℤ, ((squareDiffGcd (hyperkahlerHalfDim E) : ℤ) : ℚ) *
      (L.integralNorm x : ℚ) ^ i * P_RR.coeff i = (z : ℚ) :=
  squareDiffVandermondeDiv hP.1 (hrr_eval_zsmul_int hL hP x) ⟨i, Nat.lt_succ_of_le hi⟩

end LatticePolynomialDivisibility

section Proposition31

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X]

/-- Proposition 3.1 (product form): for every `i ≤ n`,
`P_RR.coeff i * (2 ^ i * C_n) ∈ ℤ`. -/
theorem hrr_coeff_mul_two_pow_mul_squareDiffGcd_int
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) {cX : ℚ} {P_RR : ℚ[X]}
    (hP : IsHyperkahlerHRR E X L cX P_RR) {i : ℕ}
    (hi : i ≤ hyperkahlerHalfDim E) :
    ∃ z : ℤ, P_RR.coeff i * ((2 : ℚ) ^ i *
      (squareDiffGcd (hyperkahlerHalfDim E) : ℚ)) = (z : ℚ) := by
  set n := hyperkahlerHalfDim E
  have hfor : ∀ x : L, ∃ m : ℤ,
      P_RR.coeff i * (L.integralNorm x : ℚ) ^ i * (squareDiffGcd n : ℚ) = (m : ℚ) := by
    intro x
    obtain ⟨z, hz⟩ := hrr_coeff_mul_integralNorm_pow_mem_int hL hP x hi
    refine ⟨z, ?_⟩
    simpa [n, mul_assoc, mul_comm, mul_left_comm] using hz
  obtain ⟨m, hm⟩ := L.rat_mul_two_pow_mul_int_of_forall_integralNorm hL.2.2.1 i hfor
  exact ⟨m, by simpa [mul_assoc] using hm⟩

/-- Proposition 3.1 (even case): for each `i ≤ n`, the coefficient `a_i` of `P_RR` belongs to
`1 / (2 ^ i * C_n) * ℤ`. -/
theorem hrr_coeff_mem_div_even
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) {cX : ℚ} {P_RR : ℚ[X]}
    (hP : IsHyperkahlerHRR E X L cX P_RR) {i : ℕ}
    (hi : i ≤ hyperkahlerHalfDim E) :
    ∃ z : ℤ, P_RR.coeff i =
      (z : ℚ) / ((2 : ℚ) ^ i * (squareDiffGcd (hyperkahlerHalfDim E) : ℚ)) := by
  obtain ⟨z, hz⟩ := hrr_coeff_mul_two_pow_mul_squareDiffGcd_int hL hP hi
  have hden : (2 : ℚ) ^ i * (squareDiffGcd (hyperkahlerHalfDim E) : ℚ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero)
      (Nat.cast_ne_zero.mpr (squareDiffGcd_pos _).ne')
  exact ⟨z, eq_div_of_mul_eq hden hz⟩

/-- Proposition 3.1 (odd-lattice product form): when `¬ L.IsEven`, `P_RR.coeff i * C_n ∈ ℤ`
for every `i ≤ n`. -/
theorem hrr_coeff_mul_squareDiffGcd_int_of_not_isEven
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) (hodd : ¬ L.IsEven) {cX : ℚ} {P_RR : ℚ[X]}
    (hP : IsHyperkahlerHRR E X L cX P_RR) {i : ℕ}
    (hi : i ≤ hyperkahlerHalfDim E) :
    ∃ z : ℤ, P_RR.coeff i * (squareDiffGcd (hyperkahlerHalfDim E) : ℚ) = (z : ℚ) := by
  set n := hyperkahlerHalfDim E
  have hfor : ∀ x : L, ∃ m : ℤ,
      P_RR.coeff i * (L.integralNorm x : ℚ) ^ i * (squareDiffGcd n : ℚ) = (m : ℚ) := by
    intro x
    obtain ⟨z, hz⟩ := hrr_coeff_mul_integralNorm_pow_mem_int hL hP x hi
    refine ⟨z, ?_⟩
    simpa [n, mul_assoc, mul_comm, mul_left_comm] using hz
  exact L.rat_mul_int_of_forall_integralNorm_of_not_isEven hL.2.2.1 hodd i hfor

/-- Proposition 3.1 (odd-lattice case): when `¬ L.IsEven`, `P_RR.coeff i ∈ (1 / C_n) * ℤ` for
every `i ≤ n`. -/
theorem hrr_coeff_mem_div_of_not_isEven
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) (hodd : ¬ L.IsEven) {cX : ℚ} {P_RR : ℚ[X]}
    (hP : IsHyperkahlerHRR E X L cX P_RR) {i : ℕ}
    (hi : i ≤ hyperkahlerHalfDim E) :
    ∃ z : ℤ, P_RR.coeff i = (z : ℚ) / (squareDiffGcd (hyperkahlerHalfDim E) : ℚ) := by
  obtain ⟨z, hz⟩ := hrr_coeff_mul_squareDiffGcd_int_of_not_isEven hL hodd hP hi
  have hden : (squareDiffGcd (hyperkahlerHalfDim E) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (squareDiffGcd_pos _).ne'
  exact ⟨z, eq_div_of_mul_eq hden hz⟩

/-- Proposition 3.1 (Fujiki constant): `cX ∈ ((2n)! / (2 ^ n * C_n)) * ℤ`. -/
theorem fujikiConst_mem_div_even
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) {cX : ℚ} {P_RR : ℚ[X]}
    (hP : IsHyperkahlerHRR E X L cX P_RR) :
    ∃ z : ℤ, cX = (z : ℚ) * (((2 * hyperkahlerHalfDim E).factorial : ℚ) /
      ((2 : ℚ) ^ (hyperkahlerHalfDim E) * (squareDiffGcd (hyperkahlerHalfDim E) : ℚ))) := by
  set n := hyperkahlerHalfDim E
  obtain ⟨z, hz⟩ := hrr_coeff_mem_div_even hL hP (le_refl n)
  refine ⟨z, ?_⟩
  have hfac : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc : cX / ((2 * n).factorial : ℚ) =
      (z : ℚ) / ((2 : ℚ) ^ n * (squareDiffGcd n : ℚ)) := by
    rw [← hP.2.1, hz]
  field_simp at hc ⊢
  linarith

/-- Proposition 3.1 (Fujiki constant, odd lattice): when `¬ L.IsEven`,
`cX ∈ ((2n)! / C_n) * ℤ`. -/
theorem fujikiConst_mem_div_of_not_isEven
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) (hodd : ¬ L.IsEven) {cX : ℚ} {P_RR : ℚ[X]}
    (hP : IsHyperkahlerHRR E X L cX P_RR) :
    ∃ z : ℤ, cX = (z : ℚ) * (((2 * hyperkahlerHalfDim E).factorial : ℚ) /
      (squareDiffGcd (hyperkahlerHalfDim E) : ℚ)) := by
  set n := hyperkahlerHalfDim E
  obtain ⟨z, hz⟩ := hrr_coeff_mem_div_of_not_isEven hL hodd hP (le_refl n)
  refine ⟨z, ?_⟩
  have hfac : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc : cX / ((2 * n).factorial : ℚ) = (z : ℚ) / (squareDiffGcd n : ℚ) := by
    rw [← hP.2.1, hz]
  field_simp at hc ⊢
  linarith

end Proposition31

section ExplicitDenominatorsAndLowerBound

section DimSpecific
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X]

/-- Explicit Section 3 corollary for dimension `4` (`n = 2`): `cX ∈ (1 / 2) * ℤ`. -/
theorem fujikiConst_half_int_of_halfDim_two
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) {cX : ℚ} {P_RR : ℚ[X]}
    (hP : IsHyperkahlerHRR E X L cX P_RR) (hdim : hyperkahlerHalfDim E = 2) :
    ∃ z : ℤ, cX = (z : ℚ) / 2 := by
  obtain ⟨z, hz⟩ := fujikiConst_mem_div_even hL hP
  refine ⟨z, ?_⟩
  rw [hdim, squareDiffGcd_two] at hz
  rw [hz]
  norm_num [Nat.factorial]
  ring

/-- Explicit Section 3 corollary for dimension `6` (`n = 3`): `cX ∈ (1 / 48) * ℤ`. -/
theorem fujikiConst_fortyEight_int_of_halfDim_three
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) {cX : ℚ} {P_RR : ℚ[X]}
    (hP : IsHyperkahlerHRR E X L cX P_RR) (hdim : hyperkahlerHalfDim E = 3) :
    ∃ z : ℤ, cX = (z : ℚ) / 48 := by
  obtain ⟨z, hz⟩ := fujikiConst_mem_div_even hL hP
  refine ⟨z, ?_⟩
  rw [hdim, squareDiffGcd_three] at hz
  rw [hz]
  norm_num [Nat.factorial]
  ring

/-- Universal lower bound `cX ≥ (2n)! / (2 ^ n * C_n)` assuming `0 < cX`. -/
theorem fujikiConst_ge_lowerBound_of_pos
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) {cX : ℚ} {P_RR : ℚ[X]}
    (hc : 0 < cX) (hP : IsHyperkahlerHRR E X L cX P_RR) :
    (((2 * hyperkahlerHalfDim E).factorial : ℚ) /
      ((2 : ℚ) ^ (hyperkahlerHalfDim E) * (squareDiffGcd (hyperkahlerHalfDim E) : ℚ))) ≤ cX := by
  set n := hyperkahlerHalfDim E
  obtain ⟨z, hz⟩ := fujikiConst_mem_div_even hL hP
  have hden_pos : 0 < (2 : ℚ) ^ n * (squareDiffGcd n : ℚ) :=
    mul_pos (by positivity) (Nat.cast_pos.mpr (squareDiffGcd_pos n))
  have hstep_pos : 0 < ((2 * n).factorial : ℚ) / ((2 : ℚ) ^ n * (squareDiffGcd n : ℚ)) :=
    div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) hden_pos
  have hz_pos : (0 : ℚ) < (z : ℚ) := by
    nlinarith [hz, hc, hstep_pos]
  have hz_int_pos : 0 < z := by exact_mod_cast hz_pos
  have hz_ge_one : (1 : ℚ) ≤ (z : ℚ) := by exact_mod_cast hz_int_pos
  calc (((2 * n).factorial : ℚ) / ((2 : ℚ) ^ n * (squareDiffGcd n : ℚ)))
      = 1 * (((2 * n).factorial : ℚ) / ((2 : ℚ) ^ n * (squareDiffGcd n : ℚ))) := (one_mul _).symm
    _ ≤ (z : ℚ) * (((2 * n).factorial : ℚ) / ((2 : ℚ) ^ n * (squareDiffGcd n : ℚ))) :=
        mul_le_mul_of_nonneg_right hz_ge_one hstep_pos.le
    _ = cX := hz.symm

end DimSpecific

/-- Universal lower bound `cX ≥ (2n)! / (2 ^ n * C_n)` from `IsFujikiConstant`. -/
theorem fujikiConst_ge_lowerBound
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
    (h : IsCompactHyperkahler E X)
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) {cX : ℚ}
    (hc : IsFujikiConstant E X h.finrank_pos L cX) {P_RR : ℚ[X]}
    (hP : IsHyperkahlerHRR E X L cX P_RR) :
    (((2 * hyperkahlerHalfDim E).factorial : ℚ) /
      ((2 : ℚ) ^ (hyperkahlerHalfDim E) * (squareDiffGcd (hyperkahlerHalfDim E) : ℚ))) ≤ cX :=
  fujikiConst_ge_lowerBound_of_pos hL hc.1 hP

end ExplicitDenominatorsAndLowerBound

section Remark32

/-- Finite-difference leading-coefficient integrality (Remark 3.2): if `P ∈ ℚ[X]` has
`P.natDegree ≤ n` and takes integer values at `2 * k` for all `k ≥ N`, then
`P.coeff n ∈ (1 / (n! * 2 ^ n)) * ℤ`. -/
theorem hrr_leadingCoeff_of_eval_large_even_int {n : ℕ} {P : ℚ[X]} (hdeg : P.natDegree ≤ n)
    (hP : ∃ N : ℤ, ∀ k : ℤ, N ≤ k → ∃ z : ℤ, P.eval ((2 * k : ℤ) : ℚ) = (z : ℚ)) :
    ∃ z : ℤ, P.coeff n = (z : ℚ) / ((n.factorial : ℚ) * (2 : ℚ) ^ n) := by
  classical
  obtain ⟨N, hN⟩ := hP
  let Q : ℚ[X] := P.comp (Polynomial.C (2 : ℚ) * Polynomial.X)
  have hQ_deg : Q.natDegree ≤ n := by
    refine natDegree_comp_le.trans ?_
    have hlin : (Polynomial.C (2 : ℚ) * Polynomial.X).natDegree ≤ 1 :=
      (natDegree_C_mul_le _ _).trans natDegree_X_le
    exact (Nat.mul_le_mul_left _ hlin).trans (by simpa using hdeg)
  have hQ_coeff : Q.coeff n = P.coeff n * (2 : ℚ) ^ n := by
    conv_lhs =>
      rw [show Q = P.comp (Polynomial.C (2 : ℚ) * Polynomial.X) from rfl,
        as_sum_range_C_mul_X_pow' P (Nat.lt_succ_of_le hdeg), sum_comp]
    rw [finsetSum_coeff, Finset.sum_eq_single n]
    · simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
        coeff_C_mul_X_pow]
      simp
    · intro i hi hni
      rw [Finset.mem_range] at hi
      simp only [mul_comp, C_comp, pow_comp, X_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
        coeff_C_mul_X_pow]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hni
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hmem
  let m : ℤ := N + (n : ℤ)
  have hdiff_eq := Polynomial.backwardDiff_iter_eval_eq_factorial_mul_coeff hQ_deg (m : ℚ)
  rw [backwardDiff_iter_eq_sum_range_ring] at hdiff_eq
  let c : ℕ → ℤ := fun j ↦
    if hj : j ≤ n then Classical.choose (hN (m - (j : ℤ)) (by omega)) else 0
  have hc_eval : ∀ j ∈ Finset.range (n + 1),
      Q.eval ((m : ℚ) - (j : ℚ) * 1) = (c j : ℚ) := by
    intro j hj
    have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hspec := Classical.choose_spec (hN (m - (j : ℤ)) (by omega))
    have hc_eq : c j = Classical.choose (hN (m - (j : ℤ)) (by omega)) := by
      simp only [c, hj_le, ↓reduceDIte]
    rw [hc_eq, ← hspec]
    have harg : (2 : ℚ) * ((m : ℚ) - (j : ℚ) * 1) = ((2 * (m - (j : ℤ)) : ℤ) : ℚ) := by
      push_cast; ring
    simp only [Q, eval_comp, eval_mul, eval_C, eval_X, harg]
  let Z : ℤ := ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * (n.choose j : ℤ) * c j
  have hZ : (n.factorial : ℚ) * Q.coeff n = (Z : ℚ) := by
    rw [← hdiff_eq]
    simp only [Z, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hc_eval j hj]
  refine ⟨Z, ?_⟩
  rw [hQ_coeff] at hZ
  have hden : (n.factorial : ℚ) * (2 : ℚ) ^ n ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (pow_ne_zero _ two_ne_zero)
  refine eq_div_of_mul_eq hden ?_
  linarith

section LargeEvenRepr

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X]

/-- Remark 3.2 (`\label{rem12}`): if `q_X` represents all sufficiently large even integers,
then `cX ∈ (2n - 1)!! * ℤ`. -/
theorem fujikiConst_dvd_doubleFactorial_of_all_large_even_repr
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) {cX : ℚ} {P_RR : ℚ[X]}
    (hP : IsHyperkahlerHRR E X L cX P_RR) (hn : 1 ≤ hyperkahlerHalfDim E)
    (hrepr : ∃ N : ℤ, ∀ k : ℤ, N ≤ k → ∃ x : L, L.integralNorm x = 2 * k) :
    ∃ z : ℤ, cX = (z : ℚ) * (((2 * hyperkahlerHalfDim E - 1).doubleFactorial : ℕ) : ℚ) := by
  set n := hyperkahlerHalfDim E
  obtain ⟨N, hN⟩ := hrepr
  have hP_even : ∃ M : ℤ, ∀ k : ℤ, M ≤ k →
      ∃ z : ℤ, P_RR.eval ((2 * k : ℤ) : ℚ) = (z : ℚ) := by
    refine ⟨N, fun k hk ↦ ?_⟩
    obtain ⟨x, hx⟩ := hN k hk
    let α : (TopCat.of X).integralCohomology 2 := hL.equivIntegralCohomology.symm x
    have hmap : (x : ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2) = integralH2ToRat X α := by
      have hcoe :
          ((hL.equivIntegralCohomology α : L) : ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2) =
          integralH2ToRat X α := hL.coe_equivIntegralCohomology α
      rwa [show hL.equivIntegralCohomology α = x from LinearEquiv.apply_symm_apply _ _] at hcoe
    obtain ⟨z, hz⟩ := hP.2.2.2 α x hmap
    refine ⟨z, ?_⟩
    have hxQ : (L.integralNorm x : ℚ) = ((2 * k : ℤ) : ℚ) := by exact_mod_cast hx
    rwa [← hxQ]
  obtain ⟨z, hz⟩ := hrr_leadingCoeff_of_eval_large_even_int hP.1 hP_even
  refine ⟨z, ?_⟩
  rw [doubleFactorial_two_mul_sub_one_eq n hn]
  have hfac2 : ((2 * n).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfac1 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2p : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have hcoeff : cX / ((2 * n).factorial : ℚ) = (z : ℚ) / ((n.factorial : ℚ) * (2 : ℚ) ^ n) := by
    rw [← hP.2.1, hz]
  field_simp at hcoeff ⊢
  linarith

/-- Remark 3.2 (`\label{rem12}`) specialized to a compact hyper-Kähler manifold `h`. -/
theorem IsCompactHyperkahler.fujikiConst_dvd_doubleFactorial_of_all_large_even_repr
    [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
    (h : IsCompactHyperkahler E X)
    {L : IntegralLattice (ℚ ⊗[ℤ] (TopCat.of X).integralCohomology 2)}
    (hL : IsBeauvilleFujikiLattice X L) {cX : ℚ} {P_RR : ℚ[X]}
    (hP : IsHyperkahlerHRR E X L cX P_RR)
    (hrepr : ∃ N : ℤ, ∀ k : ℤ, N ≤ k → ∃ x : L, L.integralNorm x = 2 * k) :
    ∃ z : ℤ, cX = (z : ℚ) * (((2 * hyperkahlerHalfDim E - 1).doubleFactorial : ℕ) : ℚ) :=
  Papers.arxiv_2506_04177.fujikiConst_dvd_doubleFactorial_of_all_large_even_repr
    hL hP (hyperkahlerHalfDim_pos h) hrepr

end LargeEvenRepr

end Remark32

end Papers.arxiv_2506_04177

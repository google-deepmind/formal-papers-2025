module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Walter D. van Suijlekom,
   "Quadratic Forms, Real Zeros and Echoes of the Spectral Action", arXiv:2511.23257v1,
   https://arxiv.org/abs/2511.23257, DOI: https://doi.org/10.1007/s00220-025-05493-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23257.ToeplitzAlgebra

import PaperLib.LinearAlgebra.Matrix.BlockEigenvalue
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Toeplitz GNS Functional, Unitary Shift, and Carathéodory–Fejér Root Unimodularity

Formalizes Proposition 2.1 parts (3)–(4) (Eq. (1), lines 854–895), the GNS proof of
Proposition 2.2 / Corollary 1.1 (lines 792–798, 898–906), root
simplicity, and Remark 2.3 (lines 908–910) from Alain Connes and Walter D. van
Suijlekom, *Quadratic Forms, Real Zeros and Echoes of the Spectral Action* (`arXiv:2511.23257v1`,
`Araki-final-oct25.tex`).

Building on the $*$-ideal `J = Ideal.span {P_ξ.toLaurent}` and monomial quotient basis from
`ToeplitzAlgebra.lean`, we construct the unique `J`-annihilating linear functional `φ_T` matching
the Toeplitz moments `c_{-k}` for `|k| ≤ n`, establish its positivity on `f^* f`, equip the
`n`-dimensional quotient with its GNS inner product and unitary shift `M_X`, deduce that every root
of `P_ξ` is simple and unimodular (`‖z‖ = 1`), prove the Carathéodory–Fejér common-zero
characterization for arbitrary rank `r`, and supply concrete positive and sharpness witnesses.

## Main declarations

- `toeplitzQuotientFunctional`, `toeplitzLaurentFunctional`, `toeplitzLaurentFunctional_unique`,
  `toeplitzLaurentFunctional_T_of_abs_le`: unique `J`-annihilating linear functional matching all
  moments `φ (-k)` for `|k| ≤ n` (Proposition 2.1 (3)).
- `toeplitzLaurentFunctional_circleStar_mul_self_nonneg_complex`,
  `toeplitzLaurentFunctional_circleStar_mul_self_nonneg`,
  `toeplitzLaurentFunctional_circleStar_mul_self_im`,
  `toeplitzLaurentFunctional_circleStar_mul_self_eq_zero_iff`: positivity and quotient
  non-degeneracy of `ψ(f^* f)` (Proposition 2.1 (4)).
- `toeplitzGnsPairing`, `toeplitzGnsShift`, `toeplitzGnsPairing_shift`: GNS Hermitian inner
  product and unitary shift operator on `LaurentPolynomial ℂ ⧸ J`.
- `norm_eq_one_of_isRoot_toeplitzKernelPoly`,
  `rootMultiplicity_eq_one_of_isRoot_toeplitzKernelPoly`,
  `norm_eq_one_of_isRoot_realToeplitzKernelPoly`: unimodularity and simplicity of all roots of
  `toeplitzKernelPoly ξ` (Corollary 1.1 and Proposition 2.2).
- `mem_ker_vandermonde_toeplitz_iff`, `commonZeroSet_ker_vandermonde_toeplitz`,
  `exists_ker_isRoot_of_rank_lt`: exact common-zero locus `{z_1, …, z_r} ⊆ S^1` and off-circle
  root existence when `r < n` for any Carathéodory–Fejér Vandermonde decomposition (Remark 2.3).
- `toeplitzAllOnes2_witness`, `toeplitzCosine3_witness`,
  `toeplitzAllOnes3_rank_one_counterexample`: `2 × 2` and `3 × 3` positive witnesses and rank-1
  higher-corank sharpness counterexample.

## Source correspondence

- `Araki-final-oct25.tex`, Section 2 (lines 792–798, 854–910):
  - Proposition 2.1 (3) & proof (lines 854–857, 876): `toeplitzQuotientFunctional`,
    `toeplitzLaurentFunctional`, `toeplitzLaurentFunctional_unique`.
  - Proposition 2.1 (4) & proof (lines 858–860, 877–895):
    `toeplitzLaurentFunctional_T_of_abs_le`,
    `toeplitzLaurentFunctional_circleStar_mul_self_nonneg`,
    `toeplitzLaurentFunctional_circleStar_mul_self_eq_zero_iff`.
  - Corollary 1.1 (lines 792–798) & Proposition 2.2 (lines 898–906):
    `toeplitzGnsPairing`, `toeplitzGnsShift`, `toeplitzGnsPairing_shift`,
    `norm_eq_one_of_isRoot_toeplitzKernelPoly`,
    `rootMultiplicity_eq_one_of_isRoot_toeplitzKernelPoly`,
    `norm_eq_one_of_isRoot_realToeplitzKernelPoly`.
  - Remark 2.3 (lines 908–910): `mem_ker_vandermonde_toeplitz_iff`,
    `commonZeroSet_ker_vandermonde_toeplitz`, `exists_ker_isRoot_of_rank_lt`,
    `toeplitzAllOnes3_rank_one_counterexample`.
-/

public section

open Complex ComplexConjugate Finset Polynomial LaurentPolynomial Matrix TauCeti
open scoped ComplexOrder Matrix

namespace Papers.arxiv_2511_23257

/-! ### Unique positive `$*$`-linear functional on `LaurentPolynomial ℂ` -/

section GnsFunctional

variable {n : ℕ} {φ : ℤ → ℂ} {ξ : Fin (n + 1) → ℂ}

/-- The unique `ℂ`-linear functional on `LaurentPolynomial ℂ ⧸ (P_ξ)` sending `[T j]` (`0 ≤ j < n`)
to `φ (-j)`. -/
noncomputable def toeplitzQuotientFunctional
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef) (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0) :
    (LaurentPolynomial ℂ ⧸
      Ideal.span ({(toeplitzKernelPoly ξ).toLaurent} : Set (LaurentPolynomial ℂ))) →ₗ[ℂ] ℂ :=
  let hdeg := natDegree_toeplitzKernelPoly hpsd hrank hξ hξ_ne
  let hP0 : (toeplitzKernelPoly ξ).coeff 0 ≠ 0 := by
    rw [coeff_toeplitzKernelPoly, dite_eq_left (Nat.zero_lt_succ n)]
    exact toeplitzKernel_zero_ne_zero hpsd hrank hξ hξ_ne
  (toeplitzQuotientBasis hdeg hP0).constr ℂ fun j : Fin n ↦ φ (-(j : ℤ))

/-- The unique `ℂ`-linear functional `ψ : LaurentPolynomial ℂ →ₗ[ℂ] ℂ` vanishing on
`J = Ideal.span {(toeplitzKernelPoly ξ).toLaurent}` and satisfying `ψ (T j) = φ (-j)` for all
`0 ≤ j < n`. -/
noncomputable def toeplitzLaurentFunctional
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef) (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0) :
    LaurentPolynomial ℂ →ₗ[ℂ] ℂ :=
  (toeplitzQuotientFunctional hpsd hrank hξ hξ_ne).comp
    (Ideal.Quotient.mkₐ ℂ
      (Ideal.span ({(toeplitzKernelPoly ξ).toLaurent} : Set (LaurentPolynomial ℂ)))).toLinearMap

/-- Definitional unfolding of `toeplitzLaurentFunctional` through the quotient functional. -/
theorem toeplitzLaurentFunctional_def
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef) (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0) (f : LaurentPolynomial ℂ) :
    toeplitzLaurentFunctional hpsd hrank hξ hξ_ne f =
      toeplitzQuotientFunctional hpsd hrank hξ hξ_ne (Ideal.Quotient.mk _ f) := by rfl

@[simp]
theorem toeplitzLaurentFunctional_eq_zero_of_mem
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef) (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0) {f : LaurentPolynomial ℂ}
    (hf : f ∈ Ideal.span ({(toeplitzKernelPoly ξ).toLaurent} : Set (LaurentPolynomial ℂ))) :
    toeplitzLaurentFunctional hpsd hrank hξ hξ_ne f = 0 := by
  rw [toeplitzLaurentFunctional_def, Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero]

@[simp, grind =]
theorem toeplitzLaurentFunctional_T_fin
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef) (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0) (j : Fin n) :
    toeplitzLaurentFunctional hpsd hrank hξ hξ_ne (LaurentPolynomial.T (j : ℤ)) =
      φ (-(j : ℤ)) := by
  rw [toeplitzLaurentFunctional_def, toeplitzQuotientFunctional]
  have hdeg := natDegree_toeplitzKernelPoly hpsd hrank hξ hξ_ne
  have hP0 : (toeplitzKernelPoly ξ).coeff 0 ≠ 0 := by
    rw [coeff_toeplitzKernelPoly, dite_eq_left (Nat.zero_lt_succ n)]
    exact toeplitzKernel_zero_ne_zero hpsd hrank hξ hξ_ne
  rw [← toeplitzQuotientBasis_apply hdeg hP0 j, Module.Basis.constr_basis]

/-- **Proposition 2.1 (3) (Uniqueness of the `J`-annihilating functional, line 854).**
Any `ℂ`-linear functional `ψ : LaurentPolynomial ℂ →ₗ[ℂ] ℂ` vanishing on
`Ideal.span {(toeplitzKernelPoly ξ).toLaurent}` with `ψ (T j) = φ (-j)` for all `j : Fin n`
coincides with `toeplitzLaurentFunctional`. -/
theorem toeplitzLaurentFunctional_unique
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef) (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0)
    {ψ : LaurentPolynomial ℂ →ₗ[ℂ] ℂ}
    (hJ : ∀ f ∈ Ideal.span ({(toeplitzKernelPoly ξ).toLaurent} : Set (LaurentPolynomial ℂ)),
      ψ f = 0)
    (hT : ∀ j : Fin n, ψ (LaurentPolynomial.T (j : ℤ)) = φ (-(j : ℤ))) :
    ψ = toeplitzLaurentFunctional hpsd hrank hξ hξ_ne := by
  have hdeg := natDegree_toeplitzKernelPoly hpsd hrank hξ hξ_ne
  have hP0 : (toeplitzKernelPoly ξ).coeff 0 ≠ 0 := by
    rw [coeff_toeplitzKernelPoly, dite_eq_left (Nat.zero_lt_succ n)]
    exact toeplitzKernel_zero_ne_zero hpsd hrank hξ hξ_ne
  apply LinearMap.ext; intro f
  obtain ⟨c, hc⟩ := exists_poly_lt_deg_sub_mem_span hdeg hP0 f
  have hlin (L : LaurentPolynomial ℂ →ₗ[ℂ] ℂ)
      (hL : L (f - ∑ j : Fin n, LaurentPolynomial.C (c j) * LaurentPolynomial.T (j : ℤ)) = 0) :
      L f = ∑ j : Fin n, c j * L (LaurentPolynomial.T (j : ℤ)) := by
    rw [map_sub, sub_eq_zero, map_sum] at hL
    rw [hL]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]
  rw [hlin ψ (hJ _ hc), hlin _ (toeplitzLaurentFunctional_eq_zero_of_mem hpsd hrank hξ hξ_ne hc)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [hT j, toeplitzLaurentFunctional_T_fin]

/-- **Full moment matching on `[-n, n]` (Section 2, line 887).** The functional
`toeplitzLaurentFunctional` satisfies `ψ (T k) = φ (-k)` for every `k` with `-(n : ℤ) ≤ k ≤ n`. -/
theorem toeplitzLaurentFunctional_T_of_abs_le
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef) (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0)
    {k : ℤ} (hk_lo : -(n : ℤ) ≤ k) (hk_hi : k ≤ n) :
    toeplitzLaurentFunctional hpsd hrank hξ hξ_ne (LaurentPolynomial.T k) = φ (-k) := by
  let ψ := toeplitzLaurentFunctional hpsd hrank hξ hξ_ne
  let J : Ideal (LaurentPolynomial ℂ) :=
    Ideal.span ({(toeplitzKernelPoly ξ).toLaurent} : Set (LaurentPolynomial ℂ))
  have h0_ne := toeplitzKernel_zero_ne_zero hpsd hrank hξ hξ_ne
  have hlast_ne := toeplitzKernel_last_ne_zero hpsd hrank hξ hξ_ne
  have hTn : ψ (LaurentPolynomial.T (n : ℤ)) = φ (-(n : ℤ)) := by
    have hP0 := toeplitzLaurentFunctional_eq_zero_of_mem hpsd hrank hξ hξ_ne (Ideal.subset_span rfl)
    rw [toLaurent_toeplitzKernelPoly, map_sum, Fin.sum_univ_castSucc] at hP0
    have hrow0 := congrFun hξ 0
    simp only [Matrix.mulVec, dotProduct, toeplitzMatrix_apply, Pi.zero_apply, Fin.val_zero,
      Nat.cast_zero, zero_sub] at hrow0
    rw [Fin.sum_univ_castSucc] at hrow0
    have hsum_eq : ∑ i : Fin n, ψ (LaurentPolynomial.C (ξ i.castSucc) *
        LaurentPolynomial.T ((i.castSucc : Fin (n + 1)) : ℤ)) =
        ∑ i : Fin n, φ (-((i.castSucc : Fin (n + 1)) : ℤ)) * ξ i.castSucc :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul, Fin.val_castSucc,
          toeplitzLaurentFunctional_T_fin hpsd hrank hξ hξ_ne i, mul_comm]
    rw [hsum_eq, ← LaurentPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul, Fin.val_last] at hP0
    simp only [Fin.val_last] at hrow0
    exact mul_left_cancel₀ hlast_ne (by linear_combination hP0 - hrow0)
  have hnonneg : ∀ m : ℕ, m ≤ n → ψ (LaurentPolynomial.T (m : ℤ)) = φ (-(m : ℤ)) :=
    fun m hm ↦ (lt_or_eq_of_le hm).elim
      (fun hlt ↦ toeplitzLaurentFunctional_T_fin hpsd hrank hξ hξ_ne ⟨m, hlt⟩)
      (fun heq ↦ heq ▸ hTn)
  have hneg : ∀ m : ℕ, m ≤ n → ψ (LaurentPolynomial.T (-(m : ℤ))) = φ (m : ℤ) := by
    intro m; induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm; cases m with
      | zero => simpa using hnonneg 0 (Nat.zero_le n)
      | succ m =>
          have hψ0 := toeplitzLaurentFunctional_eq_zero_of_mem hpsd hrank hξ hξ_ne
            (Ideal.mul_mem_left J (LaurentPolynomial.T (-((m + 1 : ℕ) : ℤ)))
              (Ideal.subset_span rfl))
          rw [toLaurent_toeplitzKernelPoly, Finset.mul_sum, map_sum, Fin.sum_univ_succ] at hψ0
          have hrow := congrFun hξ ⟨m + 1, by omega⟩
          simp only [Matrix.mulVec, dotProduct, toeplitzMatrix_apply, Pi.zero_apply] at hrow
          rw [Fin.sum_univ_succ] at hrow
          have hterm0 : ψ (LaurentPolynomial.T (-((m + 1 : ℕ) : ℤ)) *
              (LaurentPolynomial.C (ξ 0) * LaurentPolynomial.T ((0 : Fin (n + 1)) : ℤ))) =
              ξ 0 * ψ (LaurentPolynomial.T (-((m + 1 : ℕ) : ℤ))) := by
            have hrew0 : LaurentPolynomial.T (-((m + 1 : ℕ) : ℤ)) *
                (LaurentPolynomial.C (ξ 0) * LaurentPolynomial.T ((0 : Fin (n + 1)) : ℤ)) =
                ξ 0 • LaurentPolynomial.T (-((m + 1 : ℕ) : ℤ)) := by
              rw [LaurentPolynomial.smul_eq_C_mul]
              simp only [Fin.val_zero, Nat.cast_zero, LaurentPolynomial.T_zero, mul_one]; ring
            rw [hrew0, map_smul, smul_eq_mul]
          have htail : ∑ i : Fin n, ψ (LaurentPolynomial.T (-((m + 1 : ℕ) : ℤ)) *
              (LaurentPolynomial.C (ξ i.succ) *
                LaurentPolynomial.T ((i.succ : Fin (n + 1)) : ℤ))) =
              ∑ i : Fin n, φ ((((⟨m + 1, by omega⟩ : Fin (n + 1)) : ℤ)) -
                ((i.succ : Fin (n + 1)) : ℤ)) * ξ i.succ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hrew : LaurentPolynomial.T (-((m + 1 : ℕ) : ℤ)) *
                (LaurentPolynomial.C (ξ i.succ) *
                  LaurentPolynomial.T ((i.succ : Fin (n + 1)) : ℤ)) =
                ξ i.succ • LaurentPolynomial.T (((i.succ : Fin (n + 1)) : ℤ) -
                  ((m + 1 : ℕ) : ℤ)) := by
              rw [LaurentPolynomial.smul_eq_C_mul, LaurentPolynomial.T_sub]; ring
            rw [hrew, map_smul, smul_eq_mul]
            have hval : ψ (LaurentPolynomial.T (((i.succ : Fin (n + 1)) : ℤ) -
                ((m + 1 : ℕ) : ℤ))) =
                φ (((m + 1 : ℕ) : ℤ) - ((i.succ : Fin (n + 1)) : ℤ)) := by
              by_cases hle : m ≤ (i : ℕ)
              · rw [show ((i.succ : Fin (n + 1)) : ℤ) - ((m + 1 : ℕ) : ℤ) =
                    (((i : ℕ) - m : ℕ) : ℤ) by simp only [Fin.val_succ]; omega,
                  hnonneg ((i : ℕ) - m) (by omega)]
                congr 1; simp only [Fin.val_succ]; omega
              · rw [show ((i.succ : Fin (n + 1)) : ℤ) - ((m + 1 : ℕ) : ℤ) =
                    -(((m - (i : ℕ) : ℕ) : ℤ)) by simp only [Fin.val_succ]; omega,
                  ih (m - (i : ℕ)) (by omega) (by omega)]
                congr 1; simp only [Fin.val_succ]; omega
            rw [hval, mul_comm]
          rw [hterm0, htail] at hψ0
          rw [show φ ((((⟨m + 1, by omega⟩ : Fin (n + 1)) : ℤ)) - ((0 : Fin (n + 1)) : ℤ)) =
              φ ((m + 1 : ℕ) : ℤ) by simp] at hrow
          exact mul_left_cancel₀ h0_ne (by linear_combination hψ0 - hrow)
  obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact hnonneg m (by omega)
  · simpa [neg_neg] using hneg m (by omega)

private lemma toeplitzLaurentFunctional_circleStar_mul_eq_quadratic
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef) (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0) (c d : Fin n → ℂ) :
    toeplitzLaurentFunctional hpsd hrank hξ hξ_ne
      (circleStar (∑ i : Fin n, LaurentPolynomial.C (c i) * LaurentPolynomial.T (i : ℤ)) *
        (∑ j : Fin n, LaurentPolynomial.C (d j) * LaurentPolynomial.T (j : ℤ))) =
      star (Fin.snoc c 0) ⬝ᵥ toeplitzMatrix (n + 1) φ *ᵥ Fin.snoc d 0 := by
  let ψ := toeplitzLaurentFunctional hpsd hrank hξ hξ_ne
  rw [map_sum, Finset.sum_mul, map_sum]
  have hlhs : ∑ i : Fin n, ψ (circleStar (LaurentPolynomial.C (c i) *
      LaurentPolynomial.T (i : ℤ)) *
      ∑ j : Fin n, LaurentPolynomial.C (d j) * LaurentPolynomial.T (j : ℤ)) =
      ∑ i : Fin n, ∑ j : Fin n, conj (c i) * (φ ((i : ℤ) - (j : ℤ)) * d j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hterm : circleStar (LaurentPolynomial.C (c i) * LaurentPolynomial.T (i : ℤ)) *
        (LaurentPolynomial.C (d j) * LaurentPolynomial.T (j : ℤ)) =
        (conj (c i) * d j) • LaurentPolynomial.T ((j : ℤ) - (i : ℤ)) := by
      rw [circleStar_C_mul_T, LaurentPolynomial.smul_eq_C_mul, map_mul, LaurentPolynomial.T_sub]
      ring
    rw [hterm, map_smul, smul_eq_mul,
      toeplitzLaurentFunctional_T_of_abs_le hpsd hrank hξ hξ_ne (by omega) (by omega),
      show -((j : ℤ) - (i : ℤ)) = (i : ℤ) - (j : ℤ) by ring]
    ring
  rw [hlhs]
  simp only [dotProduct, Matrix.mulVec, toeplitzMatrix_apply, Pi.star_apply, RCLike.star_def,
    Finset.mul_sum]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_last, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_last, mul_zero, add_zero, Fin.snoc_castSucc, Fin.val_castSucc]

private lemma toeplitzLaurentFunctional_circleStar_mul_congr
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef) (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0)
    {f₁ f₂ g₁ g₂ : LaurentPolynomial ℂ}
    (hf : f₁ - f₂ ∈ Ideal.span ({(toeplitzKernelPoly ξ).toLaurent} : Set (LaurentPolynomial ℂ)))
    (hg : g₁ - g₂ ∈ Ideal.span ({(toeplitzKernelPoly ξ).toLaurent} : Set (LaurentPolynomial ℂ))) :
    toeplitzLaurentFunctional hpsd hrank hξ hξ_ne (circleStar f₁ * g₁) =
      toeplitzLaurentFunctional hpsd hrank hξ hξ_ne (circleStar f₂ * g₂) := by
  let J : Ideal (LaurentPolynomial ℂ) :=
    Ideal.span ({(toeplitzKernelPoly ξ).toLaurent} : Set (LaurentPolynomial ℂ))
  have hdiff : circleStar f₁ * g₁ - circleStar f₂ * g₂ ∈ J := by
    rw [show circleStar f₁ * g₁ - circleStar f₂ * g₂ =
        circleStar (f₁ - f₂) * g₁ + circleStar f₂ * (g₁ - g₂) by rw [map_sub]; ring]
    exact Ideal.add_mem J
      (Ideal.mul_mem_right g₁ J
        (circleStar_mem_ideal_toeplitzKernelPoly hpsd.isHermitian hrank hξ hξ_ne hf))
      (Ideal.mul_mem_left J (circleStar f₂) hg)
  exact sub_eq_zero.mp (by
    rw [← map_sub]; exact toeplitzLaurentFunctional_eq_zero_of_mem hpsd hrank hξ hξ_ne hdiff)

/-- **Quadratic form representation of `ψ(f^* f)` (complex order).** For every
`f : LaurentPolynomial ℂ`, `ψ (circleStar f * f) ≥ 0` in the complex partial order. -/
theorem toeplitzLaurentFunctional_circleStar_mul_self_nonneg_complex
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef) (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0) (f : LaurentPolynomial ℂ) :
    0 ≤ toeplitzLaurentFunctional hpsd hrank hξ hξ_ne (circleStar f * f) := by
  have hdeg := natDegree_toeplitzKernelPoly hpsd hrank hξ hξ_ne
  have hP0 : (toeplitzKernelPoly ξ).coeff 0 ≠ 0 := by
    rw [coeff_toeplitzKernelPoly, dite_eq_left (Nat.zero_lt_succ n)]
    exact toeplitzKernel_zero_ne_zero hpsd hrank hξ hξ_ne
  obtain ⟨c, hc⟩ := exists_poly_lt_deg_sub_mem_span hdeg hP0 f
  rw [toeplitzLaurentFunctional_circleStar_mul_congr hpsd hrank hξ hξ_ne hc hc,
    toeplitzLaurentFunctional_circleStar_mul_eq_quadratic hpsd hrank hξ hξ_ne c c]
  exact hpsd.dotProduct_mulVec_nonneg (Fin.snoc c 0)

/-- **Proposition 2.1 (4) (Positivity, real part, line 858).** For every
`f : LaurentPolynomial ℂ`, `0 ≤ (ψ (circleStar f * f)).re`. -/
theorem toeplitzLaurentFunctional_circleStar_mul_self_nonneg
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef) (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0) (f : LaurentPolynomial ℂ) :
    0 ≤ (toeplitzLaurentFunctional hpsd hrank hξ hξ_ne (circleStar f * f)).re :=
  (Complex.nonneg_iff.mp
    (toeplitzLaurentFunctional_circleStar_mul_self_nonneg_complex hpsd hrank hξ hξ_ne f)).1

/-- **Positivity (vanishing imaginary part).** For every `f : LaurentPolynomial ℂ`,
`(ψ (circleStar f * f)).im = 0`. -/
theorem toeplitzLaurentFunctional_circleStar_mul_self_im
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef) (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0) (f : LaurentPolynomial ℂ) :
    (toeplitzLaurentFunctional hpsd hrank hξ hξ_ne (circleStar f * f)).im = 0 :=
  ((Complex.nonneg_iff.mp
    (toeplitzLaurentFunctional_circleStar_mul_self_nonneg_complex hpsd hrank hξ hξ_ne f)).2).symm

/-- **Strict positivity on the quotient `A / J`.** One has `ψ (circleStar f * f) = 0` if and only
if `f ∈ Ideal.span {(toeplitzKernelPoly ξ).toLaurent}`. -/
theorem toeplitzLaurentFunctional_circleStar_mul_self_eq_zero_iff
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef) (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0) (f : LaurentPolynomial ℂ) :
    toeplitzLaurentFunctional hpsd hrank hξ hξ_ne (circleStar f * f) = 0 ↔
      f ∈ Ideal.span ({(toeplitzKernelPoly ξ).toLaurent} : Set (LaurentPolynomial ℂ)) := by
  let J : Ideal (LaurentPolynomial ℂ) :=
    Ideal.span ({(toeplitzKernelPoly ξ).toLaurent} : Set (LaurentPolynomial ℂ))
  have hdeg := natDegree_toeplitzKernelPoly hpsd hrank hξ hξ_ne
  have hP0 : (toeplitzKernelPoly ξ).coeff 0 ≠ 0 := by
    rw [coeff_toeplitzKernelPoly, dite_eq_left (Nat.zero_lt_succ n)]
    exact toeplitzKernel_zero_ne_zero hpsd hrank hξ hξ_ne
  constructor
  · intro hzero
    obtain ⟨c, hc⟩ := exists_poly_lt_deg_sub_mem_span hdeg hP0 f
    rw [toeplitzLaurentFunctional_circleStar_mul_congr hpsd hrank hξ hξ_ne hc hc,
      toeplitzLaurentFunctional_circleStar_mul_eq_quadratic hpsd hrank hξ hξ_ne c c] at hzero
    obtain ⟨α, hα⟩ := exists_smul_eq_of_mem_ker_rank_n hrank hξ hξ_ne
      (hpsd.dotProduct_mulVec_zero_iff.mp hzero)
    have hlast_eq := congrFun hα (Fin.last n)
    simp only [Fin.snoc_last, Pi.smul_apply, smul_eq_mul] at hlast_eq
    have hα0 : α = 0 :=
      (mul_eq_zero.mp hlast_eq.symm).resolve_right (toeplitzKernel_last_ne_zero hpsd hrank hξ hξ_ne)
    have hc0 : c = 0 := by ext j; simpa [hα0] using congrFun hα j.castSucc
    simpa [hc0] using hc
  · intro hf
    exact toeplitzLaurentFunctional_eq_zero_of_mem hpsd hrank hξ hξ_ne
      (Ideal.mul_mem_left J (circleStar f) hf)

end GnsFunctional

/-! ### GNS Hermitian inner product, unitary shift, and root unimodularity & simplicity -/

section GnsUnitaryRoots

variable {n : ℕ} {φ : ℤ → ℂ} {ξ : Fin (n + 1) → ℂ}

/-- The GNS Hermitian pairing `⟪[f], [g]⟫ = ψ (circleStar f * g)` on the `n`-dimensional quotient
space `LaurentPolynomial ℂ ⧸ Ideal.span {(toeplitzKernelPoly ξ).toLaurent}`. -/
noncomputable def toeplitzGnsPairing
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef) (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0)
    (u v : LaurentPolynomial ℂ ⧸
      Ideal.span ({(toeplitzKernelPoly ξ).toLaurent} : Set (LaurentPolynomial ℂ))) : ℂ :=
  Quotient.liftOn₂ u v
    (fun f g ↦ toeplitzLaurentFunctional hpsd hrank hξ hξ_ne (circleStar f * g))
    (fun _ _ _ _ hf hg ↦ toeplitzLaurentFunctional_circleStar_mul_congr hpsd hrank hξ hξ_ne
      ((Submodule.quotientRel_def _).mp hf) ((Submodule.quotientRel_def _).mp hg))

@[simp, grind =]
theorem toeplitzGnsPairing_mk
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef) (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0) (f g : LaurentPolynomial ℂ) :
    toeplitzGnsPairing hpsd hrank hξ hξ_ne (Ideal.Quotient.mk _ f) (Ideal.Quotient.mk _ g) =
      toeplitzLaurentFunctional hpsd hrank hξ hξ_ne (circleStar f * g) := by rfl

/-- Conjugate linearity of `toeplitzGnsPairing` in the first argument. -/
theorem toeplitzGnsPairing_smul_left
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef) (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0) (a : ℂ)
    (u v : LaurentPolynomial ℂ ⧸
      Ideal.span ({(toeplitzKernelPoly ξ).toLaurent} : Set (LaurentPolynomial ℂ))) :
    toeplitzGnsPairing hpsd hrank hξ hξ_ne (a • u) v =
      conj a * toeplitzGnsPairing hpsd hrank hξ hξ_ne u v := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [← mk_smul_laurent, toeplitzGnsPairing_mk, toeplitzGnsPairing_mk, circleStar_smul,
    smul_mul_assoc, map_smul, smul_eq_mul]

/-- Linearity of `toeplitzGnsPairing` in the second argument. -/
theorem toeplitzGnsPairing_smul_right
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef) (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0) (a : ℂ)
    (u v : LaurentPolynomial ℂ ⧸
      Ideal.span ({(toeplitzKernelPoly ξ).toLaurent} : Set (LaurentPolynomial ℂ))) :
    toeplitzGnsPairing hpsd hrank hξ hξ_ne u (a • v) =
      a * toeplitzGnsPairing hpsd hrank hξ hξ_ne u v := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [← mk_smul_laurent, toeplitzGnsPairing_mk, toeplitzGnsPairing_mk, mul_smul_comm, map_smul,
    smul_eq_mul]

/-- Additivity of `toeplitzGnsPairing` in the second argument. -/
theorem toeplitzGnsPairing_add_right
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef) (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0)
    (u v₁ v₂ : LaurentPolynomial ℂ ⧸
      Ideal.span ({(toeplitzKernelPoly ξ).toLaurent} : Set (LaurentPolynomial ℂ))) :
    toeplitzGnsPairing hpsd hrank hξ hξ_ne u (v₁ + v₂) =
      toeplitzGnsPairing hpsd hrank hξ hξ_ne u v₁ +
        toeplitzGnsPairing hpsd hrank hξ hξ_ne u v₂ := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨g₁, rfl⟩ := Ideal.Quotient.mk_surjective v₁
  obtain ⟨g₂, rfl⟩ := Ideal.Quotient.mk_surjective v₂
  rw [← map_add, toeplitzGnsPairing_mk, toeplitzGnsPairing_mk, toeplitzGnsPairing_mk, mul_add,
    map_add]

/-- Non-degeneracy of the GNS inner product `toeplitzGnsPairing` on `LaurentPolynomial ℂ ⧸ J`. -/
theorem toeplitzGnsPairing_self_eq_zero_iff
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef) (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0)
    (u : LaurentPolynomial ℂ ⧸
      Ideal.span ({(toeplitzKernelPoly ξ).toLaurent} : Set (LaurentPolynomial ℂ))) :
    toeplitzGnsPairing hpsd hrank hξ hξ_ne u u = 0 ↔ u = 0 := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  rw [toeplitzGnsPairing_mk, toeplitzLaurentFunctional_circleStar_mul_self_eq_zero_iff,
    Ideal.Quotient.eq_zero_iff_mem]

/-- The GNS shift operator `M_X([g]) = [T 1 * g]` on `LaurentPolynomial ℂ ⧸ (P_ξ)`. -/
noncomputable def toeplitzGnsShift (ξ : Fin (n + 1) → ℂ) :
    (LaurentPolynomial ℂ ⧸
      Ideal.span ({(toeplitzKernelPoly ξ).toLaurent} : Set (LaurentPolynomial ℂ))) →ₗ[ℂ]
    (LaurentPolynomial ℂ ⧸
      Ideal.span ({(toeplitzKernelPoly ξ).toLaurent} : Set (LaurentPolynomial ℂ))) :=
  LinearMap.mulLeft ℂ (Ideal.Quotient.mk _ (LaurentPolynomial.T 1))

@[simp, grind =]
theorem toeplitzGnsShift_mk (ξ : Fin (n + 1) → ℂ) (f : LaurentPolynomial ℂ) :
    toeplitzGnsShift ξ (Ideal.Quotient.mk _ f) =
      Ideal.Quotient.mk _ (LaurentPolynomial.T 1 * f) := by
  rw [toeplitzGnsShift, LinearMap.mulLeft_apply, ← map_mul]

/-- **Unitarity of the GNS shift `M_X` (Proposition 2.2, line 904).**
Multiplication by `T 1` preserves the GNS Hermitian pairing: `⟪M_X u, M_X v⟫ = ⟪u, v⟫` for all
`u, v ∈ LaurentPolynomial ℂ ⧸ J`. -/
theorem toeplitzGnsPairing_shift
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef) (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0)
    (u v : LaurentPolynomial ℂ ⧸
      Ideal.span ({(toeplitzKernelPoly ξ).toLaurent} : Set (LaurentPolynomial ℂ))) :
    toeplitzGnsPairing hpsd hrank hξ hξ_ne (toeplitzGnsShift ξ u) (toeplitzGnsShift ξ v) =
      toeplitzGnsPairing hpsd hrank hξ hξ_ne u v := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective u
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective v
  rw [toeplitzGnsShift_mk, toeplitzGnsShift_mk, toeplitzGnsPairing_mk, toeplitzGnsPairing_mk]
  have hcancel : circleStar (LaurentPolynomial.T 1 * f) * (LaurentPolynomial.T 1 * g) =
      circleStar f * g := by
    rw [map_mul, circleStar_T]
    calc LaurentPolynomial.T (-1 : ℤ) * circleStar f * (LaurentPolynomial.T 1 * g)
        = (LaurentPolynomial.T (-1 : ℤ) * LaurentPolynomial.T 1) * (circleStar f * g) := by ring
      _ = circleStar f * g := by
          rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero, one_mul]
  rw [hcancel]

private lemma gnsShift_mk_factor_eq_smul {z : ℂ} {Q : Polynomial ℂ}
    (hQ : toeplitzKernelPoly ξ = (Polynomial.X - Polynomial.C z) * Q) :
    let J := Ideal.span ({(toeplitzKernelPoly ξ).toLaurent} : Set (LaurentPolynomial ℂ))
    toeplitzGnsShift ξ (Ideal.Quotient.mk J Q.toLaurent) =
      z • Ideal.Quotient.mk J Q.toLaurent := by
  intro J
  have hsub : LaurentPolynomial.T 1 * Q.toLaurent - LaurentPolynomial.C z * Q.toLaurent ∈ J := by
    rw [show LaurentPolynomial.T 1 * Q.toLaurent - LaurentPolynomial.C z * Q.toLaurent =
        (toeplitzKernelPoly ξ).toLaurent by
      rw [hQ, map_mul, map_sub, Polynomial.toLaurent_X, Polynomial.toLaurent_C, sub_mul]]
    exact Ideal.subset_span rfl
  have hmk0 : Ideal.Quotient.mk J (LaurentPolynomial.T 1 * Q.toLaurent) =
      Ideal.Quotient.mk J (LaurentPolynomial.C z * Q.toLaurent) :=
    sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hsub)
  rw [toeplitzGnsShift_mk, hmk0, ← LaurentPolynomial.smul_eq_C_mul, mk_smul_laurent]

private lemma mk_toLaurent_factor_ne_zero
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef) (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0) {z : ℂ} {Q : Polynomial ℂ}
    (hQ : toeplitzKernelPoly ξ = (Polynomial.X - Polynomial.C z) * Q) :
    Ideal.Quotient.mk
      (Ideal.span ({(toeplitzKernelPoly ξ).toLaurent} : Set (LaurentPolynomial ℂ)))
      Q.toLaurent ≠ 0 := by
  have hP_ne := toeplitzKernelPoly_ne_zero hpsd hrank hξ hξ_ne
  have hP0 : (toeplitzKernelPoly ξ).coeff 0 ≠ 0 := by
    rw [coeff_toeplitzKernelPoly, dite_eq_left (Nat.zero_lt_succ n)]
    exact toeplitzKernel_zero_ne_zero hpsd hrank hξ hξ_ne
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hP_ne (by rw [hQ, h0, mul_zero])
  intro hu0
  have hdvd : toeplitzKernelPoly ξ ∣ Q :=
    (toLaurent_mem_span_iff_dvd hP0 Q).mp (Ideal.Quotient.eq_zero_iff_mem.mp hu0)
  have hle := Polynomial.natDegree_le_of_dvd hdvd hQ_ne
  have hdeg_eq : (toeplitzKernelPoly ξ).natDegree =
      (Polynomial.X - Polynomial.C z).natDegree + Q.natDegree := by
    rw [hQ, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z) hQ_ne]
  rw [Polynomial.natDegree_X_sub_C] at hdeg_eq; omega

/-- **Corollary 1.1 (lines 792–798) and Proposition 2.2
(lines 898–906).** If `T = toeplitzMatrix (n + 1) φ` is a Hermitian positive semidefinite Toeplitz
matrix of rank `n` and `ξ ≠ 0` lies in `ker T`, then every complex root `z` of
`toeplitzKernelPoly ξ` lies on the unit circle (`‖z‖ = 1`). -/
theorem norm_eq_one_of_isRoot_toeplitzKernelPoly {n : ℕ} {φ : ℤ → ℂ}
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef)
    (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    {ξ : Fin (n + 1) → ℂ} (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0)
    {z : ℂ} (hz : (toeplitzKernelPoly ξ).IsRoot z) : ‖z‖ = 1 := by
  let J : Ideal (LaurentPolynomial ℂ) :=
    Ideal.span ({(toeplitzKernelPoly ξ).toLaurent} : Set (LaurentPolynomial ℂ))
  obtain ⟨Q, hQ⟩ := Polynomial.dvd_iff_isRoot.mpr hz
  let u : LaurentPolynomial ℂ ⧸ J := Ideal.Quotient.mk J Q.toLaurent
  have hu_ne : u ≠ 0 := mk_toLaurent_factor_ne_zero hpsd hrank hξ hξ_ne hQ
  have hunit := toeplitzGnsPairing_shift hpsd hrank hξ hξ_ne u u
  rw [gnsShift_mk_factor_eq_smul hQ, toeplitzGnsPairing_smul_left,
    toeplitzGnsPairing_smul_right] at hunit
  have hpair_ne : toeplitzGnsPairing hpsd hrank hξ hξ_ne u u ≠ 0 :=
    fun h0 ↦ hu_ne ((toeplitzGnsPairing_self_eq_zero_iff hpsd hrank hξ hξ_ne u).mp h0)
  have hcz : z * conj z = 1 := mul_right_cancel₀ hpair_ne (by linear_combination hunit)
  have hsq : ‖z‖ ^ 2 = 1 := by
    have hre := congrArg Complex.re hcz
    rwa [Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.one_re] at hre
  nlinarith [norm_nonneg z]

/-- **Simplicity of roots of Toeplitz kernel polynomials.** Under the hypotheses of
`norm_eq_one_of_isRoot_toeplitzKernelPoly`, every complex root `z` of `toeplitzKernelPoly ξ` is
simple (`(toeplitzKernelPoly ξ).rootMultiplicity z = 1`). -/
theorem rootMultiplicity_eq_one_of_isRoot_toeplitzKernelPoly {n : ℕ} {φ : ℤ → ℂ}
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef)
    (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    {ξ : Fin (n + 1) → ℂ} (hξ : toeplitzMatrix (n + 1) φ *ᵥ ξ = 0) (hξ_ne : ξ ≠ 0)
    {z : ℂ} (hz : (toeplitzKernelPoly ξ).IsRoot z) :
    (toeplitzKernelPoly ξ).rootMultiplicity z = 1 := by
  let J : Ideal (LaurentPolynomial ℂ) :=
    Ideal.span ({(toeplitzKernelPoly ξ).toLaurent} : Set (LaurentPolynomial ℂ))
  have hP_ne := toeplitzKernelPoly_ne_zero hpsd hrank hξ hξ_ne
  have hge1 : 1 ≤ (toeplitzKernelPoly ξ).rootMultiplicity z :=
    (Polynomial.rootMultiplicity_pos hP_ne).mpr hz
  have hnot_ge2 : ¬ (2 ≤ (toeplitzKernelPoly ξ).rootMultiplicity z) := by
    intro hge2
    obtain ⟨R, hR⟩ := (Polynomial.le_rootMultiplicity_iff hP_ne).mp hge2
    let Q : Polynomial ℂ := (Polynomial.X - Polynomial.C z) * R
    have hP_eq : toeplitzKernelPoly ξ = (Polynomial.X - Polynomial.C z) * Q := by
      rw [hR, sq, mul_assoc]
    let u : LaurentPolynomial ℂ ⧸ J := Ideal.Quotient.mk J Q.toLaurent
    let v : LaurentPolynomial ℂ ⧸ J := Ideal.Quotient.mk J R.toLaurent
    have hu_ne : u ≠ 0 := mk_toLaurent_factor_ne_zero hpsd hrank hξ hξ_ne hP_eq
    have hUv : toeplitzGnsShift ξ v = z • v + u := by
      have hQ_laur : Q.toLaurent =
          LaurentPolynomial.T 1 * R.toLaurent - LaurentPolynomial.C z * R.toLaurent := by
        simp [Q, map_mul, map_sub, sub_mul]
      rw [toeplitzGnsShift_mk, show LaurentPolynomial.T 1 * R.toLaurent =
          LaurentPolynomial.C z * R.toLaurent + Q.toLaurent by linear_combination -hQ_laur,
        map_add, ← LaurentPolynomial.smul_eq_C_mul, mk_smul_laurent]
    have hunit := toeplitzGnsPairing_shift hpsd hrank hξ hξ_ne u v
    rw [gnsShift_mk_factor_eq_smul hP_eq, hUv, toeplitzGnsPairing_add_right,
      toeplitzGnsPairing_smul_left, toeplitzGnsPairing_smul_left,
      toeplitzGnsPairing_smul_right] at hunit
    have hnorm := norm_eq_one_of_isRoot_toeplitzKernelPoly hpsd hrank hξ hξ_ne hz
    have hcz : conj z * z = 1 := by rw [mul_comm, Complex.mul_conj', hnorm]; simp
    have hzero_prod : conj z * toeplitzGnsPairing hpsd hrank hξ hξ_ne u u = 0 := by
      linear_combination hunit - toeplitzGnsPairing hpsd hrank hξ hξ_ne u v * hcz
    have hcz_ne : conj z ≠ 0 := fun h0 ↦ by
      have hz0 : z = 0 := by simpa using congrArg conj h0
      rw [hz0, norm_zero] at hnorm; exact zero_ne_one hnorm
    exact hu_ne ((toeplitzGnsPairing_self_eq_zero_iff hpsd hrank hξ hξ_ne u).mp
      ((mul_eq_zero.mp hzero_prod).resolve_left hcz_ne))
  omega

/-- **Real symmetric specialization of Prop. 2.2 / Cor. 1.1.**
If `T = toeplitzMatrix (n + 1) φ` is a real symmetric positive semidefinite Toeplitz matrix of rank
`n` and `a : Fin (n + 1) → ℝ` is a nonzero vector in `ker T`, then every complex root `z` of
`P(z) = ∑_{j=0}^n (a j : ℂ) z^j` is simple and lies on the unit circle (`‖z‖ = 1`). -/
theorem norm_eq_one_of_isRoot_realToeplitzKernelPoly {n : ℕ} {φ : ℤ → ℝ}
    (hpsd : (toeplitzMatrix (n + 1) φ).PosSemidef)
    (hrank : (toeplitzMatrix (n + 1) φ).rank = n)
    {a : Fin (n + 1) → ℝ} (ha : toeplitzMatrix (n + 1) φ *ᵥ a = 0) (ha_ne : a ≠ 0)
    {z : ℂ} (hz : (toeplitzKernelPoly (fun j ↦ (a j : ℂ))).IsRoot z) :
    ‖z‖ = 1 ∧ (toeplitzKernelPoly (fun j ↦ (a j : ℂ))).rootMultiplicity z = 1 := by
  have hmap_eq : (toeplitzMatrix (n + 1) φ).map Complex.ofReal =
      toeplitzMatrix (n + 1) (fun k ↦ (φ k : ℂ)) := by ext i j; simp [Matrix.map_apply]
  have hpsdC : (toeplitzMatrix (n + 1) (fun k ↦ (φ k : ℂ))).PosSemidef :=
    hmap_eq ▸ hpsd.map_ofReal
  have hrankC : (toeplitzMatrix (n + 1) (fun k ↦ (φ k : ℂ))).rank = n := by
    rw [← hmap_eq, show (toeplitzMatrix (n + 1) φ).map Complex.ofReal =
      (toeplitzMatrix (n + 1) φ).map Complex.ofRealHom from rfl, Matrix.rank_map, hrank]
  have hξC : toeplitzMatrix (n + 1) (fun k ↦ (φ k : ℂ)) *ᵥ (fun j ↦ (a j : ℂ)) = 0 := by
    ext i; have hrow := congrFun ha i
    simp only [Matrix.mulVec, dotProduct, toeplitzMatrix_apply, Pi.zero_apply] at hrow ⊢
    rw [show ∑ j : Fin (n + 1), (φ ((i : ℤ) - (j : ℤ)) : ℂ) * (a j : ℂ) =
        ((∑ j : Fin (n + 1), φ ((i : ℤ) - (j : ℤ)) * a j : ℝ) : ℂ) by push_cast; rfl,
      hrow, Complex.ofReal_zero]
  have hξC_ne : (fun j : Fin (n + 1) ↦ (a j : ℂ)) ≠ 0 := fun h0 ↦
    ha_ne (by ext j; exact Complex.ofReal_eq_zero.mp (congrFun h0 j))
  exact ⟨norm_eq_one_of_isRoot_toeplitzKernelPoly hpsdC hrankC hξC hξC_ne hz,
    rootMultiplicity_eq_one_of_isRoot_toeplitzKernelPoly hpsdC hrankC hξC hξC_ne hz⟩

end GnsUnitaryRoots

/-! ### Remark 2.3: arbitrary rank Carathéodory–Fejér decomposition and common zeros -/

section CaratheodoryFejerRemark

private lemma vandermonde_toeplitz_eq_vecMulVec {n r : ℕ} (α : Fin r → ℝ) {z : Fin r → ℂ}
    (hz : ∀ m, ‖z m‖ = 1) :
    let v : Fin r → Fin (n + 1) → ℂ := fun m j ↦ (conj (z m)) ^ (j : ℕ)
    toeplitzMatrix (n + 1) (fun k ↦ ∑ m : Fin r, (α m : ℂ) * (z m) ^ (-k)) =
      ∑ m : Fin r, (α m : ℂ) • Matrix.vecMulVec (v m) (star (v m)) := by
  intro v; ext i j
  simp only [toeplitzMatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, RCLike.star_def, smul_eq_mul, v]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hconj : conj (z m) = (z m)⁻¹ := (Complex.inv_eq_conj (hz m)).symm
  have hz_ne : z m ≠ 0 := fun h0 ↦ by
    have hm := hz m; rw [h0, norm_zero] at hm; exact one_ne_zero hm.symm
  rw [map_pow, conj_conj, hconj, inv_pow, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_neg,
    ← zpow_add₀ hz_ne]
  congr 2; omega

private lemma vandermonde_toeplitz_posSemidef {n r : ℕ} {α : Fin r → ℝ} {z : Fin r → ℂ}
    (hα : ∀ m, 0 < α m) (hz : ∀ m, ‖z m‖ = 1) :
    (toeplitzMatrix (n + 1) (fun k ↦ ∑ m : Fin r, (α m : ℂ) * (z m) ^ (-k))).PosSemidef := by
  rw [vandermonde_toeplitz_eq_vecMulVec α hz]
  exact Matrix.posSemidef_sum Finset.univ fun m _ ↦
    (Matrix.posSemidef_vecMulVec_self_star _).smul (Complex.nonneg_iff.mpr ⟨(hα m).le, rfl⟩)

/-- **Kernel membership via Carathéodory–Fejér Vandermonde nodes (Remark 2.3,
lines 908–910).** For any Toeplitz matrix `T = T_{n+1}(φ)` with Vandermonde decomposition
`φ(k) = ∑_{m=1}^r α_m z_m^{-k}` (`T = ∑_{m=1}^r α_m v(\overline{z_m}) v(\overline{z_m})^*`)
where `α_m > 0` and `‖z_m‖ = 1`, a vector `ξ ∈ ℂ^{n+1}` lies in `ker T` if and only if
`P_ξ(z_m) = 0` for all `m : Fin r`. -/
theorem mem_ker_vandermonde_toeplitz_iff {n r : ℕ} {α : Fin r → ℝ} {z : Fin r → ℂ}
    (hα : ∀ m, 0 < α m) (hz : ∀ m, ‖z m‖ = 1) (ξ : Fin (n + 1) → ℂ) :
    toeplitzMatrix (n + 1) (fun k ↦ ∑ m : Fin r, (α m : ℂ) * (z m) ^ (-k)) *ᵥ ξ = 0 ↔
      ∀ m : Fin r, (toeplitzKernelPoly ξ).IsRoot (z m) := by
  let T := toeplitzMatrix (n + 1) (fun k ↦ ∑ m : Fin r, (α m : ℂ) * (z m) ^ (-k))
  let v : Fin r → Fin (n + 1) → ℂ := fun m j ↦ (conj (z m)) ^ (j : ℕ)
  have hT_eq : T = ∑ m : Fin r, (α m : ℂ) • Matrix.vecMulVec (v m) (star (v m)) :=
    vandermonde_toeplitz_eq_vecMulVec α hz
  have hT_psd : T.PosSemidef := vandermonde_toeplitz_posSemidef hα hz
  have hdot (m : Fin r) : star (v m) ⬝ᵥ ξ = (toeplitzKernelPoly ξ).eval (z m) := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, v, map_pow, conj_conj,
      eval_toeplitzKernelPoly]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hdot_symm (m : Fin r) : star ξ ⬝ᵥ v m = star ((toeplitzKernelPoly ξ).eval (z m)) := by
    calc star ξ ⬝ᵥ v m = v m ⬝ᵥ star ξ := dotProduct_comm _ _
      _ = star (star (v m) ⬝ᵥ ξ) := by rw [star_dotProduct, star_star, dotProduct_comm]
      _ = star ((toeplitzKernelPoly ξ).eval (z m)) := by rw [hdot m]
  have hquad : star ξ ⬝ᵥ T *ᵥ ξ =
      ∑ m : Fin r, ((α m * ‖(toeplitzKernelPoly ξ).eval (z m)‖ ^ 2 : ℝ) : ℂ) := by
    rw [hT_eq]
    simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, Matrix.vecMulVec_mulVec, op_smul_eq_smul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [hdot m, hdot_symm m, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul]
  rw [← hT_psd.dotProduct_mulVec_zero_iff, hquad]
  constructor
  · intro h0 m
    have hre0 : ∑ j : Fin r, α j * ‖(toeplitzKernelPoly ξ).eval (z j)‖ ^ 2 = 0 := by
      have hre := congrArg Complex.re h0
      simpa only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] using hre
    have hm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      mul_nonneg (hα j).le (sq_nonneg _)).mp hre0 m (Finset.mem_univ m)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hm0).resolve_left (hα m).ne'))
  · intro hroots
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [Polynomial.IsRoot.def.mp (hroots m), norm_zero, sq, mul_zero, mul_zero, Complex.ofReal_zero]

/-- **Common zero locus of `ker T` in the Vandermonde decomposition (Remark 2.3,
lines 908–910).** When `r ≤ n` and the unit-modulus nodes `z : Fin r → ℂ` are pairwise distinct,
the common zero set `⋂_{ξ ∈ ker T} {w : ℂ | P_ξ(w) = 0}` equals `Set.range z` and therefore lies
entirely on the unit circle. -/
theorem commonZeroSet_ker_vandermonde_toeplitz {n r : ℕ} (hr : r ≤ n) {α : Fin r → ℝ}
    {z : Fin r → ℂ} (hα : ∀ m, 0 < α m) (hz : ∀ m, ‖z m‖ = 1) :
    let T := toeplitzMatrix (n + 1) (fun k ↦ ∑ m : Fin r, (α m : ℂ) * (z m) ^ (-k))
    ({w : ℂ | ∀ ξ : Fin (n + 1) → ℂ, T *ᵥ ξ = 0 → (toeplitzKernelPoly ξ).IsRoot w} =
      Set.range z) ∧
      ∀ w : ℂ, (∀ ξ : Fin (n + 1) → ℂ, T *ᵥ ξ = 0 → (toeplitzKernelPoly ξ).IsRoot w) →
        ‖w‖ = 1 := by
  intro T
  have hset : {w : ℂ | ∀ ξ : Fin (n + 1) → ℂ, T *ᵥ ξ = 0 → (toeplitzKernelPoly ξ).IsRoot w} =
      Set.range z := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · intro hw
      let Q : Polynomial ℂ := ∏ m : Fin r, (Polynomial.X - Polynomial.C (z m))
      have hQ_deg : Q.natDegree ≤ n := by
        have hsum_deg := Polynomial.natDegree_prod_le Finset.univ
          (fun m : Fin r ↦ Polynomial.X - Polynomial.C (z m))
        have hsum_r : ∑ m : Fin r, (Polynomial.X - Polynomial.C (z m)).natDegree = r := by simp
        exact hsum_deg.trans (hsum_r.symm ▸ hr)
      let ξ : Fin (n + 1) → ℂ := fun j ↦ Q.coeff (j : ℕ)
      have hP_eq : toeplitzKernelPoly ξ = Q := by
        ext k; rw [coeff_toeplitzKernelPoly]
        split_ifs with hk
        · rfl
        · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ_deg (by omega))).symm
      have hQ_roots : ∀ m : Fin r, (toeplitzKernelPoly ξ).IsRoot (z m) := fun m ↦ by
        rw [hP_eq, Polynomial.IsRoot, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ m) (by simp)
      have hker : T *ᵥ ξ = 0 := (mem_ker_vandermonde_toeplitz_iff hα hz ξ).mpr hQ_roots
      have hQw : Q.eval w = 0 := by simpa [hP_eq, Polynomial.IsRoot] using hw ξ hker
      rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hQw
      rcases hQw with ⟨m, _, hm⟩
      exact ⟨m, (sub_eq_zero.mp (by simpa using hm)).symm⟩
    · rintro ⟨m, rfl⟩ ξ hξ
      exact (mem_ker_vandermonde_toeplitz_iff hα hz ξ).mp hξ m
  refine ⟨hset, fun w hw ↦ ?_⟩
  rcases show w ∈ Set.range z from hset ▸ hw with ⟨m, rfl⟩
  exact hz m

/-- **Off-circle zeros when `r < n` (Remark 2.3, lines 908–910).** If `r < n`, then for
any complex number `w₀` there exists a nonzero vector `ξ ∈ ker T` whose kernel polynomial
`toeplitzKernelPoly ξ` vanishes at `w₀` (as well as at all Vandermonde nodes `z m`). -/
theorem exists_ker_isRoot_of_rank_lt {n r : ℕ} (hr : r < n) {α : Fin r → ℝ} {z : Fin r → ℂ}
    (hα : ∀ m, 0 < α m) (hz : ∀ m, ‖z m‖ = 1) (w₀ : ℂ) :
    let T := toeplitzMatrix (n + 1) (fun k ↦ ∑ m : Fin r, (α m : ℂ) * (z m) ^ (-k))
    ∃ ξ : Fin (n + 1) → ℂ, ξ ≠ 0 ∧ T *ᵥ ξ = 0 ∧ (toeplitzKernelPoly ξ).IsRoot w₀ := by
  intro T
  let Q : Polynomial ℂ :=
    (Polynomial.X - Polynomial.C w₀) * ∏ m : Fin r, (Polynomial.X - Polynomial.C (z m))
  have hQ_ne : Q ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero w₀)
      (Finset.prod_ne_zero_iff.mpr fun m _ ↦ Polynomial.X_sub_C_ne_zero (z m))
  have hQ_deg : Q.natDegree ≤ n := by
    have hprod_deg : (∏ m : Fin r, (Polynomial.X - Polynomial.C (z m))).natDegree ≤ r := by
      have h1 := Polynomial.natDegree_prod_le Finset.univ
        (fun m : Fin r ↦ Polynomial.X - Polynomial.C (z m))
      have h2 : ∑ m : Fin r, (Polynomial.X - Polynomial.C (z m)).natDegree = r := by simp
      exact h1.trans_eq h2
    have h1 := Polynomial.natDegree_mul_le (p := Polynomial.X - Polynomial.C w₀)
      (q := ∏ m : Fin r, (Polynomial.X - Polynomial.C (z m)))
    rw [Polynomial.natDegree_X_sub_C] at h1
    change Q.natDegree ≤ 1 + _ at h1; omega
  let ξ : Fin (n + 1) → ℂ := fun j ↦ Q.coeff (j : ℕ)
  have hP_eq : toeplitzKernelPoly ξ = Q := by
    ext k; rw [coeff_toeplitzKernelPoly]
    split_ifs with hk
    · rfl
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hQ_deg (by omega))).symm
  refine ⟨ξ, fun h0 ↦ hQ_ne ?_, ?_, ?_⟩
  · rw [← hP_eq]; simp [toeplitzKernelPoly_def, h0]
  · refine (mem_ker_vandermonde_toeplitz_iff hα hz ξ).mpr fun m ↦ ?_
    rw [hP_eq, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ m) (by simp))
  · rw [hP_eq, Polynomial.IsRoot, Polynomial.eval_mul]; exact mul_eq_zero_of_left (by simp) _

end CaratheodoryFejerRemark

/-! ### Positive witnesses and corank-one sharpness counterexample -/

section Witnesses

private lemma allOnes_toeplitz_props (N : ℕ) [NeZero N] :
    (toeplitzMatrix N (fun _ : ℤ ↦ (1 : ℂ))).PosSemidef ∧
      (toeplitzMatrix N (fun _ : ℤ ↦ (1 : ℂ))).rank = 1 := by
  let u : Fin N → ℂ := fun _ ↦ 1
  have hT : toeplitzMatrix N (fun _ : ℤ ↦ (1 : ℂ)) = Matrix.vecMulVec u (star u) := by
    ext i j; simp [u, Matrix.vecMulVec_apply]
  have hrank1 : (Matrix.vecMulVec u (star u)).rank = 1 := by
    have hle := Matrix.rank_vecMulVec_le u (star u)
    have hne0 : (Matrix.vecMulVec u (star u)).rank ≠ 0 := fun h0 ↦ by
      have hrg : LinearMap.range (Matrix.vecMulVec u (star u)).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp (by simpa [Matrix.rank] using h0)
      have hmem : (Matrix.vecMulVec u (star u)) *ᵥ Pi.single 0 1 ∈
          LinearMap.range (Matrix.vecMulVec u (star u)).mulVecLin := ⟨Pi.single 0 1, rfl⟩
      rw [hrg, Submodule.mem_bot] at hmem
      simpa [Matrix.mulVec_single, Matrix.vecMulVec_apply, u] using congrFun hmem 0
    omega
  exact ⟨hT ▸ Matrix.posSemidef_vecMulVec_self_star u, hT ▸ hrank1⟩

/-- **Positive witness (`2 × 2` rank-1 Toeplitz matrix).** For `φ(k) = 1`, `T_2(φ)` is positive
semidefinite of rank `1`, `ξ = ![1, -1]` lies in `ker T_2(φ)`, and `P_ξ(z) = 1 - z` has unique
simple unimodular root `z = 1`. -/
theorem toeplitzAllOnes2_witness :
    let φ : ℤ → ℂ := fun _ ↦ 1
    let ξ : Fin 2 → ℂ := ![1, -1]
    (toeplitzMatrix 2 φ).PosSemidef ∧ (toeplitzMatrix 2 φ).rank = 1 ∧
      toeplitzMatrix 2 φ *ᵥ ξ = 0 ∧ ξ ≠ 0 ∧ (toeplitzKernelPoly ξ).IsRoot 1 ∧
      ∀ z : ℂ, (toeplitzKernelPoly ξ).IsRoot z → ‖z‖ = 1 := by
  intro φ ξ
  obtain ⟨hpsd, hrank⟩ := allOnes_toeplitz_props 2
  have hξ : toeplitzMatrix 2 φ *ᵥ ξ = 0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, φ, ξ]
  have hξ_ne : ξ ≠ 0 := fun h ↦ by simpa [ξ] using congrFun h 0
  have hroot1 : (toeplitzKernelPoly ξ).IsRoot 1 := by
    simp [Polynomial.IsRoot, eval_toeplitzKernelPoly, Fin.sum_univ_two, ξ]
  exact ⟨hpsd, hrank, hξ, hξ_ne, hroot1,
    fun z hz ↦ norm_eq_one_of_isRoot_toeplitzKernelPoly hpsd hrank hξ hξ_ne hz⟩

/-- **Positive witness (`3 × 3` rank-2 Toeplitz matrix).** For `φ(0) = 2`, `φ(±1) = 0`,
`φ(±2) = -2`, `T_3(φ)` is positive semidefinite of rank `2`, `ξ = ![1, 0, 1]` lies in `ker T_3(φ)`,
and `P_ξ(z) = 1 + z^2` has simple unimodular roots `±I`. -/
theorem toeplitzCosine3_witness :
    let φ : ℤ → ℂ := fun k ↦ if k = 0 then 2 else if k.natAbs = 2 then -2 else 0
    let ξ : Fin 3 → ℂ := ![1, 0, 1]
    (toeplitzMatrix 3 φ).PosSemidef ∧ (toeplitzMatrix 3 φ).rank = 2 ∧
      toeplitzMatrix 3 φ *ᵥ ξ = 0 ∧ ξ ≠ 0 ∧ (toeplitzKernelPoly ξ).IsRoot Complex.I ∧
      (toeplitzKernelPoly ξ).IsRoot (-Complex.I) ∧
      ∀ z : ℂ, (toeplitzKernelPoly ξ).IsRoot z → ‖z‖ = 1 := by
  intro φ ξ
  let u₁ : Fin 3 → ℂ := ![1, Complex.I, -1]; let u₂ : Fin 3 → ℂ := ![1, -Complex.I, -1]
  have hT_eq : toeplitzMatrix 3 φ =
      Matrix.vecMulVec u₁ (star u₁) + Matrix.vecMulVec u₂ (star u₂) := by
    ext i j
    simp only [toeplitzMatrix_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    fin_cases i <;> fin_cases j <;> simp [φ, u₁, u₂] <;> ring
  have hpsd : (toeplitzMatrix 3 φ).PosSemidef :=
    hT_eq ▸ (Matrix.posSemidef_vecMulVec_self_star u₁).add
      (Matrix.posSemidef_vecMulVec_self_star u₂)
  have hξ : toeplitzMatrix 3 φ *ᵥ ξ = 0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, φ, ξ]
  have hξ_ne : ξ ≠ 0 := fun h ↦ by simpa [ξ] using congrFun h 0
  have hrank : (toeplitzMatrix 3 φ).rank = 2 := by
    have hker_dim : Module.finrank ℂ (LinearMap.ker (toeplitzMatrix 3 φ).mulVecLin) = 1 := by
      have hξ_mem : ξ ∈ LinearMap.ker (toeplitzMatrix 3 φ).mulVecLin := by
        simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using hξ
      have hξ_sub_ne : (⟨ξ, hξ_mem⟩ : LinearMap.ker (toeplitzMatrix 3 φ).mulVecLin) ≠ 0 :=
        fun h ↦ hξ_ne (congrArg Subtype.val h)
      refine (finrank_eq_one_iff_of_ne_zero' ⟨ξ, hξ_mem⟩ hξ_sub_ne).mpr fun v ↦ ?_
      have hv0 := congrFun v.2 0; have hv1 := congrFun v.2 1
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        toeplitzMatrix_apply, Pi.zero_apply, φ] at hv0 hv1; norm_num at hv0 hv1
      refine ⟨(v : Fin 3 → ℂ) 0, Subtype.ext <| funext fun j ↦ ?_⟩
      fin_cases j <;> simp [ξ, hv1]; linear_combination hv0 / 2
    have hrn := LinearMap.finrank_range_add_finrank_ker (toeplitzMatrix 3 φ).mulVecLin
    simp only [Module.finrank_fin_fun, show Module.finrank ℂ (LinearMap.range
      (toeplitzMatrix 3 φ).mulVecLin) = (toeplitzMatrix 3 φ).rank from rfl] at hrn; omega
  exact ⟨hpsd, hrank, hξ, hξ_ne,
    by simp [Polynomial.IsRoot, eval_toeplitzKernelPoly, Fin.sum_univ_three, ξ],
    by simp [Polynomial.IsRoot, eval_toeplitzKernelPoly, Fin.sum_univ_three, ξ],
    fun z hz ↦ norm_eq_one_of_isRoot_toeplitzKernelPoly hpsd hrank hξ hξ_ne hz⟩

/-- **Sharpness counterexample for higher corank (`3 × 3` rank-1 all-ones Toeplitz matrix).**
For `φ(k) = 1` and `n = 2`, `T_3(φ)` is positive semidefinite of rank `1 < 2`. The vector
`ξ = ![1, -3, 2]` lies in `ker T_3(φ)` yet `P_ξ(z) = 1 - 3z + 2z^2` has root `1 / 2` off the unit
circle (`‖(1 / 2 : ℂ)‖ ≠ 1`). Meanwhile, every common zero of all polynomials
`toeplitzKernelPoly v` (`v ∈ ker T_3(φ)`) equals `1` and therefore lies on the unit circle. -/
theorem toeplitzAllOnes3_rank_one_counterexample :
    let φ : ℤ → ℂ := fun _ ↦ 1
    let ξ : Fin 3 → ℂ := ![1, -3, 2]
    (toeplitzMatrix 3 φ).PosSemidef ∧ (toeplitzMatrix 3 φ).rank = 1 ∧
      toeplitzMatrix 3 φ *ᵥ ξ = 0 ∧ ξ ≠ 0 ∧ (toeplitzKernelPoly ξ).IsRoot (1 / 2 : ℂ) ∧
      ‖(1 / 2 : ℂ)‖ ≠ 1 ∧ ∀ z : ℂ,
        (∀ v : Fin 3 → ℂ, toeplitzMatrix 3 φ *ᵥ v = 0 → (toeplitzKernelPoly v).IsRoot z) →
          ‖z‖ = 1 := by
  intro φ ξ
  obtain ⟨hpsd, hrank⟩ := allOnes_toeplitz_props 3
  have hξ : toeplitzMatrix 3 φ *ᵥ ξ = 0 := by
    ext i; fin_cases i <;>
      (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, φ, ξ]; norm_num)
  have hξ_ne : ξ ≠ 0 := fun h ↦ by simpa [ξ] using congrFun h 0
  have hroot_half : (toeplitzKernelPoly ξ).IsRoot (1 / 2 : ℂ) := by
    rw [Polynomial.IsRoot, eval_toeplitzKernelPoly, Fin.sum_univ_three]; simp only [ξ]; norm_num
  refine ⟨hpsd, hrank, hξ, hξ_ne, hroot_half, by norm_num, fun z hcommon ↦ ?_⟩
  let v₀ : Fin 3 → ℂ := ![1, -1, 0]
  have hv₀ : toeplitzMatrix 3 φ *ᵥ v₀ = 0 := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, φ, v₀]
  have hz0 := hcommon v₀ hv₀
  rw [Polynomial.IsRoot, eval_toeplitzKernelPoly, Fin.sum_univ_three] at hz0
  simp only [v₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one, zero_mul, add_zero] at hz0
  rw [show z = 1 by linear_combination -hz0, norm_one]

end Witnesses

end Papers.arxiv_2511_23257

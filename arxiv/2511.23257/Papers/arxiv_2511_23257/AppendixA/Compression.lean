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

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Papers.arxiv_2511_23257.AppendixA.SchwartzKernel
public import Papers.arxiv_2511_23257.FiniteGeneral

/-!
# Appendix A: Compression `μ(1)` and Anti-Periodic Diagonalization (`arXiv:2511.23257v1`)

Formalization of the `3 × 3` compression `μ(1)` of `μ` on `{-1, 0, 1}` together with its
eigenvalues, eigenvectors, and real algebraic polynomials `P_1^±(s)` connected to
`lagrangeKernelPoly (diracSpec 1)`, followed by the anti-periodic Hilbert basis `{e_k}_{k ∈ ℤ}`
of `L²([0, 1])`, the exact diagonalization and self-adjointness of `muOp`, Rayleigh bounds, and
the two-dimensional extremal eigenspaces at `8 / 3` and `-8 / 5` in Appendix A of Alain Connes
and Walter D. van Suijlekom, *Quadratic Forms, Real Zeros and Echoes of the Spectral Action*
(`arXiv:2511.23257v1`, `Araki-final-oct25.tex`, lines 1657–1683).

## Main declarations

- **Compression `μ(1)` and `P_1^±(s)`**: `mu1`, `mu1_apply`, `mu1_eq_muEntry`, `mu1EigMax`,
  `mu1EigMid`, `mu1EigMin`, `mu1VecMax`, `mu1VecMid`, `mu1VecMin`, `mu1Vec_ne_zero`,
  `mu1Eig_strictMono`, `mu1_mulVec_max`, `mu1_mulVec_mid`, `mu1_mulVec_min`,
  `det_smul_one_sub_mu1`, `fin3EquivIccIntOne`, `thmPoly1`, `thmPoly1_eq_lagrangeKernelPoly`,
  `thmPoly1_ofReal_eq_lagrangeKernelPoly`, `polyP1Plus`, `polyP1Minus`, `thmPoly1_mu1VecMax`,
  `lagrangeKernelPoly_mu1VecMax`, `thmPoly1_mu1VecMin`, `lagrangeKernelPoly_mu1VecMin`,
  `polyP1Plus_eq_zero_imp_im_eq_zero`, `exists_real_root_polyP1Plus`,
  `polyP1Minus_eq_zero_imp_im_eq_zero`, `exists_real_root_polyP1Minus`,
  `isAlgebraic_of_polyP1Plus_eq_zero`, `isAlgebraic_of_polyP1Minus_eq_zero`.
- **Anti-periodic basis and diagonalization of `muOp`**: `antiPeriodicModeLp`,
  `coeFn_antiPeriodicModeLp`, `antiPeriodicBasis`, `coe_antiPeriodicBasis`, `muEig`, `muEig_def`,
  `muOp_antiPeriodicModeLp`, `isSelfAdjoint_muOp`, `muEig_le_max`, `min_le_muEig`,
  `muEig_eq_max_iff`, `muEig_eq_min_iff`, `inner_muOp_self_eq_tsum`, `re_inner_muOp_bounds`.
- **Extremal eigenspaces (`8 / 3` and `-8 / 5`)**: `ofReal_cos_eq_exp`, `fPlusFun`, `fMinusFun`,
  `gPlusFun`, `gMinusFun`, `fPlusLp`, `fMinusLp`, `gPlusLp`, `gMinusLp`, `muOp_fPlusLp`,
  `muOp_fMinusLp`, `linearIndependent_fPlus_fMinus`, `muOp_eq_max_smul_iff`,
  `re_inner_muOp_eq_max_iff`, `finrank_eigenspace_muOp_max`, `muOp_gPlusLp`, `muOp_gMinusLp`,
  `linearIndependent_gPlus_gMinus`, `muOp_eq_min_smul_iff`, `re_inner_muOp_eq_min_iff`,
  `finrank_eigenspace_muOp_min`, `isGreatest_muOp_realEigenvalues`,
  `isLeast_muOp_realEigenvalues`.

## Source correspondence

Coverage of `Araki-final-oct25.tex`, Appendix A (
lines 1657–1683):
- Compression `μ(1)` on `{-1, 0, 1}`, row eigenvectors, and polynomials `P_1^±` (`lines 1657–1676`,
  Eq. (21)): `mu1`, `mu1EigMax`, `mu1EigMid`, `mu1EigMin`, `mu1VecMax`, `mu1VecMid`,
  `mu1VecMin`, `mu1_mulVec_max`, `mu1_mulVec_mid`, `mu1_mulVec_min`, `det_smul_one_sub_mu1`,
  `fin3EquivIccIntOne`, `thmPoly1`, `thmPoly1_eq_lagrangeKernelPoly`, `polyP1Plus`, `polyP1Minus`,
  `thmPoly1_mu1VecMax`, `lagrangeKernelPoly_mu1VecMax`, `thmPoly1_mu1VecMin`,
  `lagrangeKernelPoly_mu1VecMin`, `polyP1Plus_eq_zero_imp_im_eq_zero`,
  `polyP1Minus_eq_zero_imp_im_eq_zero`, `isAlgebraic_of_polyP1Plus_eq_zero`,
  `isAlgebraic_of_polyP1Minus_eq_zero`.
- Anti-periodic modes and extremal eigenspaces (`Fact A.4 (i)`–`(ii)`, `lines 1677–1683`):
  `antiPeriodicModeLp`, `antiPeriodicBasis`, `muEig`, `muOp_antiPeriodicModeLp`,
  `isSelfAdjoint_muOp`, `re_inner_muOp_bounds`, `fPlusLp`, `fMinusLp`, `gPlusLp`, `gMinusLp`,
  `muOp_eq_max_smul_iff`, `muOp_eq_min_smul_iff`, `finrank_eigenspace_muOp_max`,
  `finrank_eigenspace_muOp_min`, `isGreatest_muOp_realEigenvalues`,
  `isLeast_muOp_realEigenvalues`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate InnerProductSpace Matrix

namespace Papers.arxiv_2511_23257.AppendixA

/-! ### Part 5: `3 × 3` compression `μ(1)`, eigenvalues, eigenvectors, and `P_1^±(s)` -/

/-- The `3 × 3` compression `μ(1)` of `μ` on `{-1, 0, 1}`. -/
@[expose] def mu1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then (if i = 1 then 2 else 1 / 2) else -1

/-- Definitional entry formula for `mu1`. -/
theorem mu1_apply (i j : Fin 3) :
    mu1 i j = if i = j then (if i = 1 then 2 else 1 / 2) else -1 := rfl

/-- `mu1` agrees entrywise with `muEntry` on `{-1, 0, 1}`. -/
theorem mu1_eq_muEntry (i j : Fin 3) : mu1 i j = muEntry ((i : ℤ) - 1) ((j : ℤ) - 1) := by
  fin_cases i <;> fin_cases j <;> simp [mu1, muEntry_def]

/-- Maximal eigenvalue `(√57 + 3) / 4` of `μ(1)`. -/
@[expose] def mu1EigMax : ℝ := (Real.sqrt 57 + 3) / 4
/-- Definitional formula for `mu1EigMax`. -/
theorem mu1EigMax_def : mu1EigMax = (Real.sqrt 57 + 3) / 4 := rfl

/-- Middle eigenvalue `3 / 2` of `μ(1)`. -/
@[expose] def mu1EigMid : ℝ := 3 / 2
/-- Definitional formula for `mu1EigMid`. -/
theorem mu1EigMid_def : mu1EigMid = 3 / 2 := rfl

/-- Minimal eigenvalue `(3 - √57) / 4` of `μ(1)`. -/
@[expose] def mu1EigMin : ℝ := (3 - Real.sqrt 57) / 4
/-- Definitional formula for `mu1EigMin`. -/
theorem mu1EigMin_def : mu1EigMin = (3 - Real.sqrt 57) / 4 := rfl

/-- Exact eigenvector of `μ(1)` for the maximal eigenvalue `mu1EigMax`. -/
@[expose] def mu1VecMax : Fin 3 → ℝ := ![1, -(3 - Real.sqrt 57) / (Real.sqrt 57 - 9), 1]
/-- Definitional formula for `mu1VecMax`. -/
theorem mu1VecMax_def : mu1VecMax = ![1, -(3 - Real.sqrt 57) / (Real.sqrt 57 - 9), 1] := rfl

/-- Exact eigenvector of `μ(1)` for the middle eigenvalue `mu1EigMid`. -/
@[expose] def mu1VecMid : Fin 3 → ℝ := ![-1, 0, 1]
/-- Definitional formula for `mu1VecMid`. -/
theorem mu1VecMid_def : mu1VecMid = ![-1, 0, 1] := rfl

/-- Exact eigenvector of `μ(1)` for the minimal eigenvalue `mu1EigMin`. -/
@[expose] def mu1VecMin : Fin 3 → ℝ := ![1, -(-Real.sqrt 57 - 3) / (Real.sqrt 57 + 9), 1]
/-- Definitional formula for `mu1VecMin`. -/
theorem mu1VecMin_def : mu1VecMin = ![1, -(-Real.sqrt 57 - 3) / (Real.sqrt 57 + 9), 1] := rfl

private lemma sqrt57_sq : Real.sqrt 57 ^ 2 = 57 := Real.sq_sqrt (by norm_num)

private lemma seven_lt_sqrt57 : 7 < Real.sqrt 57 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt57_lt_eight : Real.sqrt 57 < 8 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Each displayed eigenvector of `μ(1)` is nonzero. -/
theorem mu1Vec_ne_zero : mu1VecMax ≠ 0 ∧ mu1VecMid ≠ 0 ∧ mu1VecMin ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · have h0 := congrFun h 0; simp [mu1VecMax] at h0
  · have h0 := congrFun h 0; simp [mu1VecMid] at h0
  · have h0 := congrFun h 0; simp [mu1VecMin] at h0

/-- Ordering of the three eigenvalues of `μ(1)`: `mu1EigMin < mu1EigMid < mu1EigMax`. -/
theorem mu1Eig_strictMono : mu1EigMin < mu1EigMid ∧ mu1EigMid < mu1EigMax := by
  have h1 := seven_lt_sqrt57
  constructor <;> simp only [mu1EigMin, mu1EigMid, mu1EigMax] <;> linarith

/-- Verification of the maximal eigenvector `μ(1) v_+ = ((√57 + 3) / 4) v_+`. -/
theorem mu1_mulVec_max : mu1 *ᵥ mu1VecMax = mu1EigMax • mu1VecMax := by
  have hne : Real.sqrt 57 - 9 ≠ 0 := by linarith [sqrt57_lt_eight]
  have hsq : Real.sqrt 57 ^ 2 = 57 := sqrt57_sq
  ext i; fin_cases i <;>
    simp only [mu1_apply, mu1VecMax_def, mu1EigMax_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Pi.smul_apply, smul_eq_mul] <;>
    norm_num <;> field_simp <;> nlinarith [hsq]

/-- Verification of the middle eigenvector `μ(1) v_0 = (3 / 2) v_0`. -/
theorem mu1_mulVec_mid : mu1 *ᵥ mu1VecMid = mu1EigMid • mu1VecMid := by
  ext i; fin_cases i <;>
    simp only [mu1_apply, mu1VecMid_def, mu1EigMid_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Pi.smul_apply, smul_eq_mul] <;>
    norm_num

/-- Verification of the minimal eigenvector `μ(1) v_- = ((3 - √57) / 4) v_-`. -/
theorem mu1_mulVec_min : mu1 *ᵥ mu1VecMin = mu1EigMin • mu1VecMin := by
  have hne : Real.sqrt 57 + 9 ≠ 0 := by linarith [seven_lt_sqrt57]
  have hsq : Real.sqrt 57 ^ 2 = 57 := sqrt57_sq
  ext i; fin_cases i <;>
    simp only [mu1_apply, mu1VecMin_def, mu1EigMin_def, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Pi.smul_apply, smul_eq_mul] <;>
    norm_num <;> field_simp <;> nlinarith [hsq]

/-- Characteristic polynomial factorization of `μ(1)` over `ℝ`. -/
theorem det_smul_one_sub_mu1 (t : ℝ) :
    (t • (1 : Matrix (Fin 3) (Fin 3) ℝ) - mu1).det =
      (t - mu1EigMax) * (t - mu1EigMid) * (t - mu1EigMin) := by
  rw [Matrix.det_fin_three]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, mu1_apply,
    mu1EigMax, mu1EigMid, mu1EigMin]
  norm_num [Fin.ext_iff]
  linear_combination (2 * t - 3) / 32 * sqrt57_sq

/-- Canonical order-preserving equivalence `Fin 3 ≃ IccInt 1` sending `k ↦ k - 1`. -/
@[expose] def fin3EquivIccIntOne : Fin 3 ≃ IccInt 1 where
  toFun k := ⟨(k : ℤ) - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun j := ⟨(j.1 + 1).toNat, by have hj := Finset.mem_Icc.mp j.2; omega⟩
  left_inv k := by fin_cases k <;> rfl
  right_inv j := by
    rcases j with ⟨j, hj⟩
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    norm_num at hj1 hj2
    interval_cases j <;> exact Subtype.ext rfl

/-- Lagrange interpolation polynomial `∑_{k=0}^2 ξ_k ∏_{j ≠ k} ((j - 1) - s)` on `{-1, 0, 1}`. -/
@[expose] def thmPoly1 (ξ : Fin 3 → ℂ) (s : ℂ) : ℂ :=
  ∑ k : Fin 3, ξ k * ∏ j ∈ Finset.univ.erase k, (((j : ℤ) - 1 : ℂ) - s)

/-- Definitional formula for `thmPoly1`. -/
theorem thmPoly1_def (ξ : Fin 3 → ℂ) (s : ℂ) :
    thmPoly1 ξ s = ∑ k : Fin 3, ξ k * ∏ j ∈ Finset.univ.erase k, (((j : ℤ) - 1 : ℂ) - s) := rfl

/-- `thmPoly1` coincides with `lagrangeKernelPoly (diracSpec 1)` under `fin3EquivIccIntOne`. -/
theorem thmPoly1_eq_lagrangeKernelPoly (ξ : IccInt 1 → ℝ) (s : ℂ) :
    thmPoly1 (fun k ↦ (ξ (fin3EquivIccIntOne k) : ℂ)) s =
      lagrangeKernelPoly (diracSpec 1) ξ s := by
  rw [thmPoly1_def, lagrangeKernelPoly_def]
  refine Fintype.sum_equiv fin3EquivIccIntOne _ _ fun k ↦ ?_
  congr 1
  refine Finset.prod_bij (fun j _ ↦ fin3EquivIccIntOne j)
    (fun j hj ↦ Finset.mem_erase.mpr
      ⟨fin3EquivIccIntOne.injective.ne (Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ fin3EquivIccIntOne.injective h)
    (fun j' hj' ↦ ⟨fin3EquivIccIntOne.symm j',
      Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_erase.mp hj').1
        (by simpa using congrArg fin3EquivIccIntOne h), Finset.mem_univ _⟩,
      fin3EquivIccIntOne.apply_symm_apply j'⟩)
    (fun j _ ↦ by
      rw [diracSpec_apply]
      change (((j : ℤ) - 1 : ℂ) - s) = (((fin3EquivIccIntOne j : IccInt 1) : ℤ) : ℂ) - s
      dsimp [fin3EquivIccIntOne]; push_cast; rfl)

/-- Re-indexing form of `thmPoly1_eq_lagrangeKernelPoly` for `Fin 3 → ℝ`. -/
theorem thmPoly1_ofReal_eq_lagrangeKernelPoly (v : Fin 3 → ℝ) (s : ℂ) :
    thmPoly1 (fun k ↦ (v k : ℂ)) s =
      lagrangeKernelPoly (diracSpec 1) (v ∘ fin3EquivIccIntOne.symm) s := by
  simpa using thmPoly1_eq_lagrangeKernelPoly (v ∘ fin3EquivIccIntOne.symm) s

/-- Polynomial `P_1^+(s) = 3(√57 - 7) s^2 - √57 + 3`. -/
@[expose] def polyP1Plus (s : ℂ) : ℂ := 3 * (Real.sqrt 57 - 7) * s ^ 2 - Real.sqrt 57 + 3

/-- Definitional formula for `polyP1Plus`. -/
theorem polyP1Plus_def (s : ℂ) :
    polyP1Plus s = 3 * (Real.sqrt 57 - 7) * s ^ 2 - Real.sqrt 57 + 3 := rfl

/-- Polynomial `P_1^-(s) = 3(√57 + 7) s^2 - √57 - 3`. -/
@[expose] def polyP1Minus (s : ℂ) : ℂ := 3 * (Real.sqrt 57 + 7) * s ^ 2 - Real.sqrt 57 - 3

/-- Definitional formula for `polyP1Minus`. -/
theorem polyP1Minus_def (s : ℂ) :
    polyP1Minus s = 3 * (Real.sqrt 57 + 7) * s ^ 2 - Real.sqrt 57 - 3 := rfl

private lemma thmPoly1_eval_symm (b s : ℂ) : thmPoly1 ![1, b, 1] s = (2 + b) * s ^ 2 - b := by
  rw [thmPoly1_def, Fin.sum_univ_three]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    show Finset.univ.erase (0 : Fin 3) = {1, 2} by decide,
    show Finset.univ.erase (1 : Fin 3) = {0, 2} by decide,
    show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide,
    Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
  norm_num; ring

/-- `P_1^+(s)` is a nonzero scalar multiple of `thmPoly1` evaluated at `mu1VecMax`. -/
theorem thmPoly1_mu1VecMax (s : ℂ) :
    (Real.sqrt 57 - 9 : ℂ) ≠ 0 ∧
      (Real.sqrt 57 - 9 : ℂ) * thmPoly1 (fun i ↦ (mu1VecMax i : ℂ)) s = polyP1Plus s := by
  have hne : (Real.sqrt 57 - 9 : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith [sqrt57_lt_eight] : Real.sqrt 57 - 9 ≠ 0)
  refine ⟨hne, ?_⟩
  have hv : (fun i ↦ (mu1VecMax i : ℂ)) =
      ![1, (-(3 - (Real.sqrt 57 : ℂ)) / (Real.sqrt 57 - 9)), 1] := by
    ext i; fin_cases i <;> simp [mu1VecMax]
  rw [hv, thmPoly1_eval_symm, polyP1Plus_def]; field_simp; ring

/-- `P_1^+(s)` is a nonzero scalar multiple of `lagrangeKernelPoly (diracSpec 1)` evaluated at the
re-indexed maximal eigenvector `mu1VecMax`. -/
theorem lagrangeKernelPoly_mu1VecMax (s : ℂ) :
    (Real.sqrt 57 - 9 : ℂ) ≠ 0 ∧
      (Real.sqrt 57 - 9 : ℂ) *
        lagrangeKernelPoly (diracSpec 1) (mu1VecMax ∘ fin3EquivIccIntOne.symm) s =
          polyP1Plus s := by
  simpa [thmPoly1_ofReal_eq_lagrangeKernelPoly] using thmPoly1_mu1VecMax s

/-- `P_1^-(s)` is a nonzero scalar multiple of `thmPoly1` evaluated at `mu1VecMin`. -/
theorem thmPoly1_mu1VecMin (s : ℂ) :
    (Real.sqrt 57 + 9 : ℂ) ≠ 0 ∧
      (Real.sqrt 57 + 9 : ℂ) * thmPoly1 (fun i ↦ (mu1VecMin i : ℂ)) s = polyP1Minus s := by
  have hne : (Real.sqrt 57 + 9 : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith [seven_lt_sqrt57] : Real.sqrt 57 + 9 ≠ 0)
  refine ⟨hne, ?_⟩
  have hv : (fun i ↦ (mu1VecMin i : ℂ)) =
      ![1, (-(-(Real.sqrt 57 : ℂ) - 3) / (Real.sqrt 57 + 9)), 1] := by
    ext i; fin_cases i <;> simp [mu1VecMin]
  rw [hv, thmPoly1_eval_symm, polyP1Minus_def]; field_simp; ring

/-- `P_1^-(s)` is a nonzero scalar multiple of `lagrangeKernelPoly (diracSpec 1)` evaluated at the
re-indexed minimal eigenvector `mu1VecMin`. -/
theorem lagrangeKernelPoly_mu1VecMin (s : ℂ) :
    (Real.sqrt 57 + 9 : ℂ) ≠ 0 ∧
      (Real.sqrt 57 + 9 : ℂ) *
        lagrangeKernelPoly (diracSpec 1) (mu1VecMin ∘ fin3EquivIccIntOne.symm) s =
          polyP1Minus s := by
  simpa [thmPoly1_ofReal_eq_lagrangeKernelPoly] using thmPoly1_mu1VecMin s

private lemma complex_sq_eq_real_pos_imp_im_zero {r : ℝ} (hr : 0 < r) {s : ℂ}
    (hs : s ^ 2 = (r : ℂ)) : s.im = 0 := by
  have hfact : (s - (Real.sqrt r : ℂ)) * (s + (Real.sqrt r : ℂ)) = 0 := by
    have hsq : (Real.sqrt r : ℂ) ^ 2 = (r : ℂ) := by rw [← Complex.ofReal_pow, Real.sq_sqrt hr.le]
    linear_combination hs - hsq
  rcases mul_eq_zero.mp hfact with h1 | h2
  · simp [sub_eq_zero.mp h1]
  · simp [eq_neg_of_add_eq_zero_left h2]

/-- All complex roots of `P_1^+(s)` are real. -/
theorem polyP1Plus_eq_zero_imp_im_eq_zero {s : ℂ} (hs : polyP1Plus s = 0) : s.im = 0 := by
  have h1 : 0 < Real.sqrt 57 - 7 := by linarith [seven_lt_sqrt57]
  have h2 : 0 < Real.sqrt 57 - 3 := by linarith [seven_lt_sqrt57]
  let r : ℝ := (Real.sqrt 57 - 3) / (3 * (Real.sqrt 57 - 7))
  have hr : 0 < r := div_pos h2 (by positivity)
  have hden : (3 * (Real.sqrt 57 - 7) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : 3 * (Real.sqrt 57 - 7) ≠ 0)
  refine complex_sq_eq_real_pos_imp_im_zero hr ?_
  rw [polyP1Plus_def] at hs
  push_cast [r]; rw [eq_div_iff hden, mul_comm]; linear_combination hs

/-- `P_1^+(s)` has a real root. -/
theorem exists_real_root_polyP1Plus : ∃ s : ℝ, polyP1Plus s = 0 := by
  have h1 : 0 < Real.sqrt 57 - 7 := by linarith [seven_lt_sqrt57]
  have h2 : 0 < Real.sqrt 57 - 3 := by linarith [seven_lt_sqrt57]
  let r : ℝ := (Real.sqrt 57 - 3) / (3 * (Real.sqrt 57 - 7))
  refine ⟨Real.sqrt r, ?_⟩
  rw [polyP1Plus_def, ← Complex.ofReal_pow, Real.sq_sqrt (div_pos h2 (by positivity)).le]
  have hd : (3 * ((Real.sqrt 57 : ℂ) - 7)) ≠ 0 := by
    exact_mod_cast (by positivity : 3 * (Real.sqrt 57 - 7) ≠ 0)
  push_cast [r]; rw [mul_div_cancel₀ _ hd]; ring

/-- All complex roots of `P_1^-(s)` are real. -/
theorem polyP1Minus_eq_zero_imp_im_eq_zero {s : ℂ} (hs : polyP1Minus s = 0) : s.im = 0 := by
  have h1 : 0 < Real.sqrt 57 + 7 := by linarith [seven_lt_sqrt57]
  have h2 : 0 < Real.sqrt 57 + 3 := by linarith [seven_lt_sqrt57]
  let r : ℝ := (Real.sqrt 57 + 3) / (3 * (Real.sqrt 57 + 7))
  have hr : 0 < r := div_pos h2 (by positivity)
  have hden : (3 * (Real.sqrt 57 + 7) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : 3 * (Real.sqrt 57 + 7) ≠ 0)
  refine complex_sq_eq_real_pos_imp_im_zero hr ?_
  rw [polyP1Minus_def] at hs
  push_cast [r]; rw [eq_div_iff hden, mul_comm]; linear_combination hs

/-- `P_1^-(s)` has a real root. -/
theorem exists_real_root_polyP1Minus : ∃ s : ℝ, polyP1Minus s = 0 := by
  have h1 : 0 < Real.sqrt 57 + 7 := by linarith [seven_lt_sqrt57]
  have h2 : 0 < Real.sqrt 57 + 3 := by linarith [seven_lt_sqrt57]
  let r : ℝ := (Real.sqrt 57 + 3) / (3 * (Real.sqrt 57 + 7))
  refine ⟨Real.sqrt r, ?_⟩
  rw [polyP1Minus_def, ← Complex.ofReal_pow, Real.sq_sqrt (div_pos h2 (by positivity)).le]
  have hd : (3 * ((Real.sqrt 57 : ℂ) + 7)) ≠ 0 := by
    exact_mod_cast (by positivity : 3 * (Real.sqrt 57 + 7) ≠ 0)
  push_cast [r]; rw [mul_div_cancel₀ _ hd]; ring

private lemma isAlgebraic_of_sq_sqrt57 {s : ℂ}
    (hs : (Real.sqrt 57 : ℂ) ^ 2 * (3 * s ^ 2 - 1) ^ 2 = (21 * s ^ 2 - 3) ^ 2) :
    IsAlgebraic ℚ s := by
  let p : Polynomial ℚ := 3 * Polynomial.X ^ 4 - 9 * Polynomial.X ^ 2 + 2
  refine ⟨p, fun hp ↦ by have h0 := congrArg (Polynomial.eval 0) hp; norm_num [p] at h0, ?_⟩
  have hsq : (Real.sqrt 57 : ℂ) ^ 2 = 57 := by
    rw [← Complex.ofReal_pow, sqrt57_sq, Complex.ofReal_ofNat]
  rw [hsq] at hs
  have hae : Polynomial.aeval s p = 3 * s ^ 4 - 9 * s ^ 2 + 2 := by
    simp [p, map_ofNat]
  have h24 : (24 : ℂ) * Polynomial.aeval s p = 0 := by
    rw [hae]; linear_combination hs
  exact (mul_eq_zero.mp h24).resolve_left (by norm_num)

/-- Every complex root of `P_1^+(s)` is algebraic over `ℚ`. -/
theorem isAlgebraic_of_polyP1Plus_eq_zero {s : ℂ} (hs : polyP1Plus s = 0) : IsAlgebraic ℚ s := by
  refine isAlgebraic_of_sq_sqrt57 ?_
  have h1 : (Real.sqrt 57 : ℂ) * (3 * s ^ 2 - 1) = 21 * s ^ 2 - 3 := by
    rw [polyP1Plus_def] at hs; linear_combination hs
  calc (Real.sqrt 57 : ℂ) ^ 2 * (3 * s ^ 2 - 1) ^ 2
      = ((Real.sqrt 57 : ℂ) * (3 * s ^ 2 - 1)) ^ 2 := by ring
    _ = (21 * s ^ 2 - 3) ^ 2 := by rw [h1]

/-- Every complex root of `P_1^-(s)` is algebraic over `ℚ`. -/
theorem isAlgebraic_of_polyP1Minus_eq_zero {s : ℂ} (hs : polyP1Minus s = 0) : IsAlgebraic ℚ s := by
  refine isAlgebraic_of_sq_sqrt57 ?_
  have h1 : (Real.sqrt 57 : ℂ) * (3 * s ^ 2 - 1) = -(21 * s ^ 2 - 3) := by
    rw [polyP1Minus_def] at hs; linear_combination hs
  calc (Real.sqrt 57 : ℂ) ^ 2 * (3 * s ^ 2 - 1) ^ 2
      = ((Real.sqrt 57 : ℂ) * (3 * s ^ 2 - 1)) ^ 2 := by ring
    _ = (-(21 * s ^ 2 - 3)) ^ 2 := by rw [h1]
    _ = (21 * s ^ 2 - 3) ^ 2 := by ring

/-! ### Part 6: Anti-periodic basis, spectral diagonalization of `muOp`, and extremal spaces -/

/-- The anti-periodic modes `e_k(x) = exp(i (2k + 1) π x)` in `L²([0, 1])`. -/
def antiPeriodicModeLp (k : ℤ) : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (memLp_exp_unitIcc (Real.pi + 2 * Real.pi * k)).toLp _

/-- Pointwise almost-everywhere formula for `antiPeriodicModeLp k`. -/
theorem coeFn_antiPeriodicModeLp (k : ℤ) :
    (antiPeriodicModeLp k : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)]
      fun x ↦ Complex.exp (Complex.I * (2 * (k : ℂ) + 1) * Real.pi * x) := by
  filter_upwards [(memLp_exp_unitIcc (Real.pi + 2 * Real.pi * k)).coeFn_toLp] with x hx
  rw [antiPeriodicModeLp, hx]; congr 1; push_cast; ring

/-- The anti-periodic modes `{e_k}_{k ∈ ℤ}` form a Hilbert basis of `L²([0, 1])`. -/
def antiPeriodicBasis : HilbertBasis ℤ ℂ (Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :=
  HilbertBasis.mkOfOrthogonalEqBot (v := antiPeriodicModeLp) (orthonormal_exp_unitIcc Real.pi)
    (orthogonal_exp_unitIcc_eq_bot Real.pi)

@[simp]
theorem coe_antiPeriodicBasis : ⇑antiPeriodicBasis = antiPeriodicModeLp :=
  HilbertBasis.coe_mkOfOrthogonalEqBot (v := antiPeriodicModeLp) _ _

/-- Eigenvalue `λ_k = 8 / (4 - (2k + 1)^2)` of `muOp` on `e_k`. -/
@[expose] def muEig (k : ℤ) : ℝ := 8 / (4 - (2 * (k : ℝ) + 1) ^ 2)

/-- Definitional formula for `muEig`. -/
theorem muEig_def (k : ℤ) : muEig k = 8 / (4 - (2 * (k : ℝ) + 1) ^ 2) := rfl

/-- `muOp` is diagonal in the anti-periodic basis: `muOp e_k = (8 / (4 - (2k + 1)^2)) • e_k`. -/
theorem muOp_antiPeriodicModeLp (k : ℤ) :
    muOp (antiPeriodicModeLp k) = (muEig k : ℂ) • antiPeriodicModeLp k := by
  refine Lp.ext ?_
  filter_upwards [coeFn_muOp (antiPeriodicModeLp k),
    Lp.coeFn_smul (muEig k : ℂ) (antiPeriodicModeLp k),
    coeFn_antiPeriodicModeLp k, ae_restrict_mem measurableSet_Icc] with x hx_op hx_smul hx_e hx_mem
  rw [hx_op, hx_smul, Pi.smul_apply, smul_eq_mul, hx_e]
  have hpi := Real.pi_ne_zero
  have ha1 : (Real.pi + 2 * Real.pi * k : ℝ) ≠ 2 * Real.pi := fun h ↦ by
    have h1 : (1 + 2 * k : ℤ) = 2 := by
      exact_mod_cast mul_left_cancel₀ hpi
        (by linarith : Real.pi * (1 + 2 * (k : ℝ)) = Real.pi * 2)
    omega
  have ha2 : (Real.pi + 2 * Real.pi * k : ℝ) ≠ -(2 * Real.pi) := fun h ↦ by
    have h1 : (1 + 2 * k : ℤ) = -2 := by
      exact_mod_cast mul_left_cancel₀ hpi
        (by linarith : Real.pi * (1 + 2 * (k : ℝ)) = Real.pi * (-2))
    omega
  have hint_m : ∫ y in (0 : ℝ)..1, muKernel x y * (antiPeriodicModeLp k : ℝ → ℂ) y =
      ∫ y in (0 : ℝ)..1, muKernel x y *
        Complex.exp (Complex.I * (Real.pi + 2 * Real.pi * k : ℝ) * y) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_set Ioc_ae_eq_Icc, setIntegral_congr_set Ioc_ae_eq_Icc]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_antiPeriodicModeLp k] with y hy
    rw [hy]; congr 2; push_cast; ring
  have hexp_anti : Complex.exp (Complex.I * (Real.pi + 2 * Real.pi * k : ℝ)) = -1 := by
    rw [show Complex.I * (Real.pi + 2 * Real.pi * k : ℝ) =
        Real.pi * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hden : (4 : ℂ) - (2 * (k : ℂ) + 1) ^ 2 ≠ 0 := by
    have h4 : (4 - (2 * k + 1) ^ 2 : ℤ) ≠ 0 := by
      intro h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : (2 * k + 1) ^ 2 = 2 ^ 2) with h1 | h1 <;>
        omega
    exact_mod_cast h4
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi
  have h4pi : 4 * (Real.pi : ℂ) ^ 2 - ((Real.pi : ℂ) + 2 * Real.pi * k) ^ 2 ≠ 0 := by
    rw [show 4 * (Real.pi : ℂ) ^ 2 - ((Real.pi : ℂ) + 2 * Real.pi * k) ^ 2 =
        (Real.pi : ℂ) ^ 2 * (4 - (2 * k + 1) ^ 2) by ring]
    exact mul_ne_zero (pow_ne_zero 2 hpiC) hden
  rw [hint_m, integral_muKernel_mul_exp_of_ne ha1 ha2 hx_mem.1 hx_mem.2, hexp_anti,
    add_neg_cancel, mul_zero, zero_mul, add_zero, muEig_def]
  push_cast
  have hexp_eq : Complex.exp (Complex.I * ((Real.pi : ℂ) + 2 * Real.pi * k) * x) =
      Complex.exp (Complex.I * (2 * (k : ℂ) + 1) * Real.pi * x) := by congr 1; ring
  rw [hexp_eq]; congr 1
  rw [show 4 * (Real.pi : ℂ) ^ 2 - ((Real.pi : ℂ) + 2 * Real.pi * k) ^ 2 =
      (Real.pi : ℂ) ^ 2 * (4 - (2 * k + 1) ^ 2) by ring]
  field_simp

private lemma inner_antiPeriodicBasis_muOp (k : ℤ)
    (f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    inner ℂ (antiPeriodicBasis k) (muOp f) =
      (muEig k : ℂ) * inner ℂ (antiPeriodicBasis k) f := by
  have h_in := ((antiPeriodicBasis.hasSum_repr f).mapL muOp).mapL
    (innerSL ℂ (antiPeriodicBasis k))
  have heq : (fun j : ℤ ↦ innerSL ℂ (antiPeriodicBasis k)
      (muOp (antiPeriodicBasis.repr f j • antiPeriodicBasis j))) =
      fun j : ℤ ↦ if j = k then (muEig k : ℂ) * inner ℂ (antiPeriodicBasis k) f else 0 := by
    ext j
    rw [antiPeriodicBasis.repr_apply_apply, innerSL_apply_apply, map_smul, coe_antiPeriodicBasis,
      muOp_antiPeriodicModeLp, inner_smul_right, inner_smul_right, ← coe_antiPeriodicBasis,
      orthonormal_iff_ite.mp antiPeriodicBasis.orthonormal k j]
    rcases eq_or_ne j k with rfl | hjk <;> [simp [mul_comm]; simp [hjk, hjk.symm]]
  rw [← innerSL_apply_apply ℂ, ← h_in.tsum_eq, heq, tsum_ite_eq]

/-- `muOp` is a self-adjoint operator on `L²([0, 1])`. -/
theorem isSelfAdjoint_muOp : IsSelfAdjoint muOp := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g
  change inner ℂ (muOp f) g = inner ℂ f (muOp g)
  rw [← antiPeriodicBasis.tsum_inner_mul_inner (muOp f) g,
    ← antiPeriodicBasis.tsum_inner_mul_inner f (muOp g)]
  congr 1; ext k
  have hL : inner ℂ (muOp f) (antiPeriodicBasis k) =
      (muEig k : ℂ) * inner ℂ f (antiPeriodicBasis k) := by
    rw [← inner_conj_symm (muOp f) (antiPeriodicBasis k), inner_antiPeriodicBasis_muOp, map_mul,
      Complex.conj_ofReal, inner_conj_symm]
  rw [hL, inner_antiPeriodicBasis_muOp]; ring

private lemma muEig_neg_of_tail {k : ℤ} (hk : 2 ≤ k ∨ k ≤ -3) :
    -(8 / 5 : ℝ) < muEig k ∧ muEig k < 0 := by
  have hsq : (25 : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 2 := by
    rcases hk with h | h
    · have : (5 : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast (by omega : 5 ≤ 2 * k + 1)
      nlinarith
    · have : 2 * (k : ℝ) + 1 ≤ -5 := by exact_mod_cast (by omega : 2 * k + 1 ≤ -5)
      nlinarith
  rw [muEig_def]
  have hlt : 4 - (2 * (k : ℝ) + 1) ^ 2 < 0 := by linarith
  refine ⟨?_, div_neg_of_pos_of_neg (by norm_num) hlt⟩
  rw [← sub_pos]
  have h5 : (5 : ℝ) ≠ 0 := by norm_num
  have heq : 8 / (4 - (2 * (k : ℝ) + 1) ^ 2) - -(8 / 5) =
      8 * (5 + (4 - (2 * (k : ℝ) + 1) ^ 2)) / (5 * (4 - (2 * (k : ℝ) + 1) ^ 2)) := by
    rw [sub_neg_eq_add, div_add_div _ _ hlt.ne h5,
      div_eq_div_iff (mul_ne_zero hlt.ne h5) (mul_ne_zero h5 hlt.ne)]; ring
  rw [heq]; exact div_pos_of_neg_of_neg (by nlinarith) (by linarith)

private lemma muEig_cases (k : ℤ) :
    k = 0 ∨ k = -1 ∨ k = 1 ∨ k = -2 ∨ (2 ≤ k ∨ k ≤ -3) := by omega

/-- Upper bound `muEig k ≤ 8 / 3` for all `k : ℤ`. -/
theorem muEig_le_max (k : ℤ) : muEig k ≤ 8 / 3 := by
  rcases muEig_cases k with rfl | rfl | rfl | rfl | hk <;>
    first | (norm_num [muEig_def]; done) | exact (muEig_neg_of_tail hk).2.le.trans (by norm_num)

/-- Lower bound `-(8 / 5) ≤ muEig k` for all `k : ℤ`. -/
theorem min_le_muEig (k : ℤ) : -(8 / 5 : ℝ) ≤ muEig k := by
  rcases muEig_cases k with rfl | rfl | rfl | rfl | hk <;>
    first | (norm_num [muEig_def]; done) | exact (muEig_neg_of_tail hk).1.le

/-- `muEig k = 8 / 3` if and only if `k = 0` or `k = -1`. -/
theorem muEig_eq_max_iff (k : ℤ) : muEig k = 8 / 3 ↔ k = 0 ∨ k = -1 := by
  rcases muEig_cases k with rfl | rfl | rfl | rfl | hk <;>
    first | (norm_num [muEig_def]; done) |
      (have h := (muEig_neg_of_tail hk).2; constructor <;> [intro heq; intro h'] <;>
        [linarith; omega])

/-- `muEig k = -(8 / 5)` if and only if `k = 1` or `k = -2`. -/
theorem muEig_eq_min_iff (k : ℤ) : muEig k = -(8 / 5 : ℝ) ↔ k = 1 ∨ k = -2 := by
  rcases muEig_cases k with rfl | rfl | rfl | rfl | hk <;>
    first | (norm_num [muEig_def]; done) |
      (have h := (muEig_neg_of_tail hk).1; constructor <;> [intro heq; intro h'] <;>
        [linarith; omega])

/-- Spectral expansion `⟪f, muOp f⟫ = ∑' k, λ_k ‖⟪e_k, f⟫‖^2`. -/
theorem inner_muOp_self_eq_tsum (f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    inner ℂ f (muOp f) =
      ∑' k : ℤ, (muEig k : ℂ) * ((‖inner ℂ (antiPeriodicBasis k) f‖ ^ 2 : ℝ) : ℂ) := by
  rw [← antiPeriodicBasis.tsum_inner_mul_inner f (muOp f)]
  congr 1; ext k
  rw [inner_antiPeriodicBasis_muOp, ← inner_conj_symm f (antiPeriodicBasis k),
    mul_left_comm, Complex.conj_mul', Complex.ofReal_pow]

private lemma summable_norm_sq_inner (f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    Summable fun k : ℤ ↦ ‖inner ℂ (antiPeriodicBasis k) f‖ ^ 2 := by
  have hs := Complex.reCLM.summable (antiPeriodicBasis.summable_inner_mul_inner f f)
  convert hs using 1; ext k
  rw [← inner_conj_symm f (antiPeriodicBasis k), Complex.conj_mul', Complex.reCLM_apply,
    ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma tsum_norm_sq_inner (f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    ∑' k : ℤ, ‖inner ℂ (antiPeriodicBasis k) f‖ ^ 2 = ‖f‖ ^ 2 := by
  have h := congrArg Complex.re (antiPeriodicBasis.tsum_inner_mul_inner f f)
  rw [← RCLike.re_to_complex (x := inner ℂ f f), inner_self_eq_norm_sq, ← Complex.reCLM_apply,
    Complex.reCLM.map_tsum (antiPeriodicBasis.summable_inner_mul_inner f f)] at h
  convert h using 1; congr 1; ext k
  rw [← inner_conj_symm f (antiPeriodicBasis k), Complex.conj_mul', Complex.reCLM_apply,
    ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma summable_muEig_mul_norm_sq (f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    Summable fun k : ℤ ↦ muEig k * ‖inner ℂ (antiPeriodicBasis k) f‖ ^ 2 := by
  refine Summable.of_norm_bounded (g := fun k : ℤ ↦ (8 / 3 : ℝ) *
      ‖inner ℂ (antiPeriodicBasis k) f‖ ^ 2) ((summable_norm_sq_inner f).mul_left _) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_sq]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [min_le_muEig k], muEig_le_max k⟩)
    (sq_nonneg _)

private lemma re_inner_muOp_eq_tsum (f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    (inner ℂ f (muOp f)).re = ∑' k : ℤ, muEig k * ‖inner ℂ (antiPeriodicBasis k) f‖ ^ 2 := by
  rw [inner_muOp_self_eq_tsum]
  have hs := Complex.ofRealCLM.summable (summable_muEig_mul_norm_sq f)
  have heq : (fun k : ℤ ↦ (muEig k : ℂ) * ((‖inner ℂ (antiPeriodicBasis k) f‖ ^ 2 : ℝ) : ℂ)) =
      fun k : ℤ ↦ Complex.ofRealCLM (muEig k * ‖inner ℂ (antiPeriodicBasis k) f‖ ^ 2) := by
    ext k; simp [Complex.ofRealCLM_apply]
  rw [heq, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hs]; rfl

/-- Rayleigh bounds `-(8 / 5) ‖f‖^2 ≤ Re ⟪f, muOp f⟫ ≤ (8 / 3) ‖f‖^2`. -/
theorem re_inner_muOp_bounds (f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    -(8 / 5 : ℝ) * ‖f‖ ^ 2 ≤ (inner ℂ f (muOp f)).re ∧
      (inner ℂ f (muOp f)).re ≤ (8 / 3 : ℝ) * ‖f‖ ^ 2 := by
  rw [re_inner_muOp_eq_tsum, ← tsum_norm_sq_inner f, ← tsum_mul_left, ← tsum_mul_left]
  refine ⟨Summable.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right (min_le_muEig k)
      (sq_nonneg _)) ((summable_norm_sq_inner f).mul_left _) (summable_muEig_mul_norm_sq f),
    Summable.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_right (muEig_le_max k) (sq_nonneg _))
      (summable_muEig_mul_norm_sq f) ((summable_norm_sq_inner f).mul_left _)⟩

/-- Extremal eigenfunction `f^+(x) = sin(π x)` for `8 / 3`. -/
@[expose] def fPlusFun (x : ℝ) : ℝ := Real.sin (Real.pi * x)
/-- Definitional formula for `fPlusFun`. -/
theorem fPlusFun_def (x : ℝ) : fPlusFun x = Real.sin (Real.pi * x) := rfl

/-- Extremal eigenfunction `f^-(x) = cos(π x)` for `8 / 3`. -/
@[expose] def fMinusFun (x : ℝ) : ℝ := Real.cos (Real.pi * x)
/-- Definitional formula for `fMinusFun`. -/
theorem fMinusFun_def (x : ℝ) : fMinusFun x = Real.cos (Real.pi * x) := rfl

/-- Extremal eigenfunction `g^+(x) = sin(3π x)` for `-8 / 5`. -/
@[expose] def gPlusFun (x : ℝ) : ℝ := Real.sin (3 * Real.pi * x)
/-- Definitional formula for `gPlusFun`. -/
theorem gPlusFun_def (x : ℝ) : gPlusFun x = Real.sin (3 * Real.pi * x) := rfl

/-- Extremal eigenfunction `g^-(x) = cos(3π x)` for `-8 / 5`. -/
@[expose] def gMinusFun (x : ℝ) : ℝ := Real.cos (3 * Real.pi * x)
/-- Definitional formula for `gMinusFun`. -/
theorem gMinusFun_def (x : ℝ) : gMinusFun x = Real.cos (3 * Real.pi * x) := rfl

private instance instIsFiniteMeasureRestrictUnitIcc :
    IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  exact ENNReal.one_lt_top

private lemma memLp_realUnitIcc {φ : ℝ → ℝ} (hφ : Continuous φ) (hM : ∀ x, |φ x| ≤ 1) :
    MemLp (fun x : ℝ ↦ (φ x : ℂ)) 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  MemLp.of_bound (Complex.continuous_ofReal.comp hφ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x ↦ by simpa using hM x)

/-- `f^+` in `L²([0, 1])`. -/
def fPlusLp : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (memLp_realUnitIcc (φ := fPlusFun) (by unfold fPlusFun; fun_prop)
    fun _ ↦ Real.abs_sin_le_one _).toLp _

/-- `f^-` in `L²([0, 1])`. -/
def fMinusLp : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (memLp_realUnitIcc (φ := fMinusFun) (by unfold fMinusFun; fun_prop)
    fun _ ↦ Real.abs_cos_le_one _).toLp _

/-- `g^+` in `L²([0, 1])`. -/
def gPlusLp : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (memLp_realUnitIcc (φ := gPlusFun) (by unfold gPlusFun; fun_prop)
    fun _ ↦ Real.abs_sin_le_one _).toLp _

/-- `g^-` in `L²([0, 1])`. -/
def gMinusLp : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
  (memLp_realUnitIcc (φ := gMinusFun) (by unfold gMinusFun; fun_prop)
    fun _ ↦ Real.abs_cos_le_one _).toLp _

private lemma realTrig_lp_eq_sin {ω : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) (hM : ∀ x, |φ x| ≤ 1)
    (hω : ∀ x : ℝ, (φ x : ℂ) = (Complex.exp (Complex.I * ω * x) -
      Complex.exp (-Complex.I * ω * x)) / (2 * Complex.I))
    {k₁ k₂ : ℤ} (hk1 : (2 * (k₁ : ℝ) + 1) * Real.pi = ω)
    (hk2 : (2 * (k₂ : ℝ) + 1) * Real.pi = -ω) :
    (memLp_realUnitIcc hφ hM).toLp _ =
      (1 / (2 * Complex.I)) • (antiPeriodicModeLp k₁ - antiPeriodicModeLp k₂) := by
  refine Lp.ext ?_
  filter_upwards [(memLp_realUnitIcc hφ hM).coeFn_toLp,
    Lp.coeFn_smul (1 / (2 * Complex.I)) (antiPeriodicModeLp k₁ - antiPeriodicModeLp k₂),
    Lp.coeFn_sub (antiPeriodicModeLp k₁) (antiPeriodicModeLp k₂),
    coeFn_antiPeriodicModeLp k₁, coeFn_antiPeriodicModeLp k₂] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.sub_apply, h4, h5, hω x]
  have e1 : Complex.I * (2 * (k₁ : ℂ) + 1) * Real.pi * x = Complex.I * ω * x := by
    have := congrArg Complex.ofReal hk1; push_cast at this; linear_combination Complex.I * x * this
  have e2 : Complex.I * (2 * (k₂ : ℂ) + 1) * Real.pi * x = -Complex.I * ω * x := by
    have := congrArg Complex.ofReal hk2; push_cast at this; linear_combination Complex.I * x * this
  rw [e1, e2]; ring

private lemma realTrig_lp_eq_cos {ω : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ) (hM : ∀ x, |φ x| ≤ 1)
    (hω : ∀ x : ℝ, (φ x : ℂ) = (Complex.exp (Complex.I * ω * x) +
      Complex.exp (-Complex.I * ω * x)) / 2)
    {k₁ k₂ : ℤ} (hk1 : (2 * (k₁ : ℝ) + 1) * Real.pi = ω)
    (hk2 : (2 * (k₂ : ℝ) + 1) * Real.pi = -ω) :
    (memLp_realUnitIcc hφ hM).toLp _ =
      (1 / 2 : ℂ) • (antiPeriodicModeLp k₁ + antiPeriodicModeLp k₂) := by
  refine Lp.ext ?_
  filter_upwards [(memLp_realUnitIcc hφ hM).coeFn_toLp,
    Lp.coeFn_smul (1 / 2 : ℂ) (antiPeriodicModeLp k₁ + antiPeriodicModeLp k₂),
    Lp.coeFn_add (antiPeriodicModeLp k₁) (antiPeriodicModeLp k₂),
    coeFn_antiPeriodicModeLp k₁, coeFn_antiPeriodicModeLp k₂] with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, Pi.add_apply, h4, h5, hω x]
  have e1 : Complex.I * (2 * (k₁ : ℂ) + 1) * Real.pi * x = Complex.I * ω * x := by
    have := congrArg Complex.ofReal hk1; push_cast at this; linear_combination Complex.I * x * this
  have e2 : Complex.I * (2 * (k₂ : ℂ) + 1) * Real.pi * x = -Complex.I * ω * x := by
    have := congrArg Complex.ofReal hk2; push_cast at this; linear_combination Complex.I * x * this
  rw [e1, e2]; ring

/-- Complex exponential representation `(Real.cos θ : ℂ) = (exp (i θ) + exp (-i θ)) / 2`. -/
theorem ofReal_cos_eq_exp (θ : ℝ) :
    (Real.cos θ : ℂ) = (Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ)) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos, show -(θ : ℂ) * Complex.I = -Complex.I * θ by ring,
    show (θ : ℂ) * Complex.I = Complex.I * θ by ring]

private lemma fPlusLp_eq :
    fPlusLp = (1 / (2 * Complex.I)) • (antiPeriodicModeLp 0 - antiPeriodicModeLp (-1)) := by
  rw [fPlusLp]
  exact realTrig_lp_eq_sin (ω := Real.pi) (φ := fPlusFun) (k₁ := 0) (k₂ := -1)
    (by unfold fPlusFun; fun_prop) (fun _ ↦ Real.abs_sin_le_one _) (fun x ↦ by
      rw [fPlusFun_def, ofReal_sin_eq_exp]; congr 2 <;> [congr 1; congr 1] <;> push_cast <;> ring)
    (by norm_num) (by norm_num)

private lemma fMinusLp_eq :
    fMinusLp = (1 / 2 : ℂ) • (antiPeriodicModeLp 0 + antiPeriodicModeLp (-1)) := by
  rw [fMinusLp]
  exact realTrig_lp_eq_cos (ω := Real.pi) (φ := fMinusFun) (k₁ := 0) (k₂ := -1)
    (by unfold fMinusFun; fun_prop) (fun _ ↦ Real.abs_cos_le_one _) (fun x ↦ by
      rw [fMinusFun_def, ofReal_cos_eq_exp]; congr 2 <;> [congr 1; congr 1] <;> push_cast <;> ring)
    (by norm_num) (by norm_num)

private lemma gPlusLp_eq :
    gPlusLp = (1 / (2 * Complex.I)) • (antiPeriodicModeLp 1 - antiPeriodicModeLp (-2)) := by
  rw [gPlusLp]
  exact realTrig_lp_eq_sin (ω := 3 * Real.pi) (φ := gPlusFun) (k₁ := 1) (k₂ := -2)
    (by unfold gPlusFun; fun_prop) (fun _ ↦ Real.abs_sin_le_one _) (fun x ↦ by
      rw [gPlusFun_def, ofReal_sin_eq_exp]; congr 2 <;> [congr 1; congr 1] <;> push_cast <;> ring)
    (by norm_num) (by norm_num)

private lemma gMinusLp_eq :
    gMinusLp = (1 / 2 : ℂ) • (antiPeriodicModeLp 1 + antiPeriodicModeLp (-2)) := by
  rw [gMinusLp]
  exact realTrig_lp_eq_cos (ω := 3 * Real.pi) (φ := gMinusFun) (k₁ := 1) (k₂ := -2)
    (by unfold gMinusFun; fun_prop) (fun _ ↦ Real.abs_cos_le_one _) (fun x ↦ by
      rw [gMinusFun_def, ofReal_cos_eq_exp]; congr 2 <;> [congr 1; congr 1] <;> push_cast <;> ring)
    (by norm_num) (by norm_num)

private lemma twoMode_eigenspace_suite {k₁ k₂ : ℤ} (hk12 : k₁ ≠ k₂) {lam : ℝ}
    (hlam : ∀ k : ℤ, muEig k = lam ↔ k = k₁ ∨ k = k₂)
    (hbd : (∀ k : ℤ, muEig k ≤ lam) ∨ (∀ k : ℤ, lam ≤ muEig k))
    {sLp cLp : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))}
    (hsLp : sLp = (1 / (2 * Complex.I)) • (antiPeriodicModeLp k₁ - antiPeriodicModeLp k₂))
    (hcLp : cLp = (1 / 2 : ℂ) • (antiPeriodicModeLp k₁ + antiPeriodicModeLp k₂)) :
    (muOp sLp = (lam : ℂ) • sLp ∧ muOp cLp = (lam : ℂ) • cLp) ∧
      LinearIndependent ℂ ![sLp, cLp] ∧
      (∀ f, muOp f = (lam : ℂ) • f ↔ f ∈ Submodule.span ℂ {sLp, cLp}) ∧
      (∀ f, (inner ℂ f (muOp f)).re = lam * ‖f‖ ^ 2 ↔ f ∈ Submodule.span ℂ {sLp, cLp}) ∧
      Module.finrank ℂ (Module.End.eigenspace
        (muOp : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℂ]
          Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) (lam : ℂ)) = 2 := by
  have hl1 : muEig k₁ = lam := (hlam k₁).mpr (Or.inl rfl)
  have hl2 : muEig k₂ = lam := (hlam k₂).mpr (Or.inr rfl)
  have hms : muOp sLp = (lam : ℂ) • sLp := by
    rw [hsLp, map_smul, map_sub, muOp_antiPeriodicModeLp, muOp_antiPeriodicModeLp, hl1, hl2,
      ← smul_sub, smul_comm]
  have hmc : muOp cLp = (lam : ℂ) • cLp := by
    rw [hcLp, map_smul, map_add, muOp_antiPeriodicModeLp, muOp_antiPeriodicModeLp, hl1, hl2,
      ← smul_add, smul_comm]
  have hli : LinearIndependent ℂ ![sLp, cLp] := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at ha
    have h1 := congrArg (inner ℂ (antiPeriodicBasis k₁)) ha
    have h2 := congrArg (inner ℂ (antiPeriodicBasis k₂)) ha
    simp only [inner_add_right, inner_smul_right, inner_zero_right, hsLp, hcLp, inner_sub_right,
      ← coe_antiPeriodicBasis, orthonormal_iff_ite.mp antiPeriodicBasis.orthonormal,
      hk12, hk12.symm, ↓reduceIte] at h1 h2
    have ha0 : a 0 = 0 := by
      have hsub : a 0 * (1 / (2 * Complex.I)) - a 0 * (-(1 / (2 * Complex.I))) = 0 := by
        linear_combination h1 - h2
      have h2' : a 0 / Complex.I = 0 := by
        convert hsub using 1; field_simp; ring
      exact (div_eq_zero_iff.mp h2').resolve_right Complex.I_ne_zero
    have ha1 : a 1 = 0 := by
      have : a 1 * (1 / 2) = 0 := by linear_combination h1 - (1 / (2 * Complex.I)) * ha0
      exact (mul_eq_zero.mp this).resolve_right (by norm_num)
    intro i; fin_cases i <;> [exact ha0; exact ha1]
  have hspan_eq : Submodule.span ℂ ({sLp, cLp} : Set _) =
      Submodule.span ℂ ({antiPeriodicModeLp k₁, antiPeriodicModeLp k₂} : Set _) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro x (rfl | rfl)
      · rw [hsLp]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _
          (Submodule.subset_span (Or.inl rfl)) (Submodule.subset_span (Or.inr rfl)))
      · rw [hcLp]; exact Submodule.smul_mem _ _ (Submodule.add_mem _
          (Submodule.subset_span (Or.inl rfl)) (Submodule.subset_span (Or.inr rfl)))
    · have hk1_eq : antiPeriodicModeLp k₁ = Complex.I • sLp + cLp := by
        rw [hsLp, hcLp, smul_smul]
        have h1 : Complex.I * (1 / (2 * Complex.I)) = (1 / 2 : ℂ) := by field_simp
        rw [h1]; module
      have hk2_eq : antiPeriodicModeLp k₂ = (-Complex.I) • sLp + cLp := by
        rw [hsLp, hcLp, smul_smul]
        have h1 : -Complex.I * (1 / (2 * Complex.I)) = -(1 / 2 : ℂ) := by field_simp
        rw [h1]; module
      rintro x (rfl | rfl)
      · rw [hk1_eq]; exact Submodule.add_mem _ (Submodule.smul_mem _ _
          (Submodule.subset_span (Or.inl rfl))) (Submodule.subset_span (Or.inr rfl))
      · rw [hk2_eq]; exact Submodule.add_mem _ (Submodule.smul_mem _ _
          (Submodule.subset_span (Or.inl rfl))) (Submodule.subset_span (Or.inr rfl))
  have hmem_of_zero : ∀ f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)),
      (∀ k : ℤ, k ≠ k₁ → k ≠ k₂ → inner ℂ (antiPeriodicBasis k) f = 0) →
        f ∈ Submodule.span ℂ ({sLp, cLp} : Set _) := by
    intro f hf
    rw [hspan_eq]
    have hrep := antiPeriodicBasis.hasSum_repr f
    have hsum : HasSum (fun k : ℤ ↦ antiPeriodicBasis.repr f k • antiPeriodicBasis k)
        (∑ k ∈ ({k₁, k₂} : Finset ℤ), antiPeriodicBasis.repr f k • antiPeriodicBasis k) := by
      refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [antiPeriodicBasis.repr_apply_apply, hf k hk.1 hk.2, zero_smul]
    rw [hrep.unique hsum]
    refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [coe_antiPeriodicBasis]
    rcases hk with rfl | rfl <;> [exact Submodule.subset_span (Or.inl rfl);
      exact Submodule.subset_span (Or.inr rfl)]
  have heig_iff : ∀ f, muOp f = (lam : ℂ) • f ↔ f ∈ Submodule.span ℂ ({sLp, cLp} : Set _) := by
    intro f; constructor
    · intro hf
      refine hmem_of_zero f fun k hk1 hk2 ↦ ?_
      have hi := congrArg (inner ℂ (antiPeriodicBasis k)) hf
      rw [inner_antiPeriodicBasis_muOp, inner_smul_right] at hi
      have hne : (muEig k : ℂ) - (lam : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_sub, Complex.ofReal_ne_zero]
        intro h; exact (hlam k).mp (sub_eq_zero.mp h) |>.elim hk1 hk2
      exact mul_left_cancel₀ hne (by linear_combination hi)
    · intro hf
      rw [Submodule.mem_span_pair] at hf
      rcases hf with ⟨a, b, rfl⟩
      rw [map_add, map_smul, map_smul, hms, hmc, smul_comm a, smul_comm b, ← smul_add]
  have hray_iff : ∀ f, (inner ℂ f (muOp f)).re = lam * ‖f‖ ^ 2 ↔
      f ∈ Submodule.span ℂ ({sLp, cLp} : Set _) := by
    intro f; constructor
    · intro hf
      rw [re_inner_muOp_eq_tsum, ← tsum_norm_sq_inner f, ← tsum_mul_left] at hf
      refine hmem_of_zero f fun k hk1 hk2 ↦ ?_
      have hne : muEig k ≠ lam := fun h ↦ ((hlam k).mp h).elim hk1 hk2
      rcases hbd with hle | hge
      · have hs : Summable fun j : ℤ ↦
            (lam - muEig j) * ‖inner ℂ (antiPeriodicBasis j) f‖ ^ 2 :=
          ((summable_norm_sq_inner f).mul_left lam).sub (summable_muEig_mul_norm_sq f) |>.congr
            fun j ↦ by ring
        have hz : ∑' j : ℤ, (lam - muEig j) * ‖inner ℂ (antiPeriodicBasis j) f‖ ^ 2 = 0 := by
          rw [show (fun j : ℤ ↦ (lam - muEig j) * ‖inner ℂ (antiPeriodicBasis j) f‖ ^ 2) =
              fun j ↦ lam * ‖inner ℂ (antiPeriodicBasis j) f‖ ^ 2 -
                muEig j * ‖inner ℂ (antiPeriodicBasis j) f‖ ^ 2 by ext j; ring,
            Summable.tsum_sub ((summable_norm_sq_inner f).mul_left lam)
              (summable_muEig_mul_norm_sq f), hf, sub_self]
        have hpos : ∀ j : ℤ, 0 ≤ (lam - muEig j) * ‖inner ℂ (antiPeriodicBasis j) f‖ ^ 2 :=
          fun j ↦ mul_nonneg (sub_nonneg.mpr (hle j)) (sq_nonneg _)
        have hk0 := congrFun ((hasSum_zero_iff_of_nonneg hpos).mp (hz ▸ hs.hasSum)) k
        rcases mul_eq_zero.mp hk0 with h | h
        · exact absurd (sub_eq_zero.mp h).symm hne
        · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
      · have hs : Summable fun j : ℤ ↦
            (muEig j - lam) * ‖inner ℂ (antiPeriodicBasis j) f‖ ^ 2 :=
          (summable_muEig_mul_norm_sq f).sub ((summable_norm_sq_inner f).mul_left lam) |>.congr
            fun j ↦ by ring
        have hz : ∑' j : ℤ, (muEig j - lam) * ‖inner ℂ (antiPeriodicBasis j) f‖ ^ 2 = 0 := by
          rw [show (fun j : ℤ ↦ (muEig j - lam) * ‖inner ℂ (antiPeriodicBasis j) f‖ ^ 2) =
              fun j ↦ muEig j * ‖inner ℂ (antiPeriodicBasis j) f‖ ^ 2 -
                lam * ‖inner ℂ (antiPeriodicBasis j) f‖ ^ 2 by ext j; ring,
            Summable.tsum_sub (summable_muEig_mul_norm_sq f)
              ((summable_norm_sq_inner f).mul_left lam), hf, sub_self]
        have hpos : ∀ j : ℤ, 0 ≤ (muEig j - lam) * ‖inner ℂ (antiPeriodicBasis j) f‖ ^ 2 :=
          fun j ↦ mul_nonneg (sub_nonneg.mpr (hge j)) (sq_nonneg _)
        have hk0 := congrFun ((hasSum_zero_iff_of_nonneg hpos).mp (hz ▸ hs.hasSum)) k
        rcases mul_eq_zero.mp hk0 with h | h
        · exact absurd (sub_eq_zero.mp h) hne
        · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
    · intro hf
      rw [(heig_iff f).mpr hf, inner_smul_right, Complex.mul_re,
        ← RCLike.re_to_complex (x := inner ℂ f f), inner_self_eq_norm_sq,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hfin : Module.finrank ℂ (Module.End.eigenspace
      (muOp : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℂ]
        Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) (lam : ℂ)) = 2 := by
    have heig_sub : Module.End.eigenspace
        (muOp : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℂ]
          Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) (lam : ℂ) =
        Submodule.span ℂ (Set.range ![sLp, cLp]) := by
      have hr : Set.range ![sLp, cLp] = ({sLp, cLp} : Set _) := by
        ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      rw [hr]; ext f; exact Module.End.mem_eigenspace_iff.trans (heig_iff f)
    rw [heig_sub, finrank_span_eq_card hli, Fintype.card_fin]
  exact ⟨⟨hms, hmc⟩, hli, heig_iff, hray_iff, hfin⟩

private lemma twoMode_max :
    (muOp fPlusLp = ((8 / 3 : ℝ) : ℂ) • fPlusLp ∧
      muOp fMinusLp = ((8 / 3 : ℝ) : ℂ) • fMinusLp) ∧
      LinearIndependent ℂ ![fPlusLp, fMinusLp] ∧
      (∀ f, muOp f = ((8 / 3 : ℝ) : ℂ) • f ↔ f ∈ Submodule.span ℂ {fPlusLp, fMinusLp}) ∧
      (∀ f, (inner ℂ f (muOp f)).re = (8 / 3 : ℝ) * ‖f‖ ^ 2 ↔
        f ∈ Submodule.span ℂ {fPlusLp, fMinusLp}) ∧
      Module.finrank ℂ (Module.End.eigenspace
        (muOp : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℂ]
          Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) ((8 / 3 : ℝ) : ℂ)) = 2 :=
  twoMode_eigenspace_suite (by norm_num : (0 : ℤ) ≠ -1) muEig_eq_max_iff (Or.inl muEig_le_max)
    fPlusLp_eq fMinusLp_eq

private lemma twoMode_min :
    (muOp gPlusLp = ((-(8 / 5) : ℝ) : ℂ) • gPlusLp ∧
      muOp gMinusLp = ((-(8 / 5) : ℝ) : ℂ) • gMinusLp) ∧
      LinearIndependent ℂ ![gPlusLp, gMinusLp] ∧
      (∀ f, muOp f = ((-(8 / 5) : ℝ) : ℂ) • f ↔ f ∈ Submodule.span ℂ {gPlusLp, gMinusLp}) ∧
      (∀ f, (inner ℂ f (muOp f)).re = -(8 / 5 : ℝ) * ‖f‖ ^ 2 ↔
        f ∈ Submodule.span ℂ {gPlusLp, gMinusLp}) ∧
      Module.finrank ℂ (Module.End.eigenspace
        (muOp : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℂ]
          Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) ((-(8 / 5) : ℝ) : ℂ)) = 2 :=
  twoMode_eigenspace_suite (by norm_num : (1 : ℤ) ≠ -2) muEig_eq_min_iff (Or.inr min_le_muEig)
    gPlusLp_eq gMinusLp_eq

/-- `f^+` is an eigenfunction of `muOp` with eigenvalue `8 / 3`. -/
theorem muOp_fPlusLp : muOp fPlusLp = ((8 / 3 : ℝ) : ℂ) • fPlusLp := twoMode_max.1.1

/-- `f^-` is an eigenfunction of `muOp` with eigenvalue `8 / 3`. -/
theorem muOp_fMinusLp : muOp fMinusLp = ((8 / 3 : ℝ) : ℂ) • fMinusLp := twoMode_max.1.2

/-- `f^+` and `f^-` are linearly independent in `L²([0, 1])`. -/
theorem linearIndependent_fPlus_fMinus : LinearIndependent ℂ ![fPlusLp, fMinusLp] := twoMode_max.2.1

/-- `muOp f = (8 / 3) f` iff `f` lies in the span of `{f^+, f^-}`. -/
theorem muOp_eq_max_smul_iff (f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    muOp f = ((8 / 3 : ℝ) : ℂ) • f ↔ f ∈ Submodule.span ℂ ({fPlusLp, fMinusLp} : Set _) :=
  twoMode_max.2.2.1 f

/-- `Re ⟪f, muOp f⟫ = (8 / 3) ‖f‖^2` iff `f` lies in the span of `{f^+, f^-}`. -/
theorem re_inner_muOp_eq_max_iff (f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    (inner ℂ f (muOp f)).re = (8 / 3 : ℝ) * ‖f‖ ^ 2 ↔
      f ∈ Submodule.span ℂ ({fPlusLp, fMinusLp} : Set _) := twoMode_max.2.2.2.1 f

/-- The `8 / 3`-eigenspace of `muOp` has dimension `2`. -/
theorem finrank_eigenspace_muOp_max :
    Module.finrank ℂ (Module.End.eigenspace
      (muOp : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℂ]
        Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) ((8 / 3 : ℝ) : ℂ)) = 2 :=
  twoMode_max.2.2.2.2

/-- `g^+` is an eigenfunction of `muOp` with eigenvalue `-8 / 5`. -/
theorem muOp_gPlusLp : muOp gPlusLp = ((-(8 / 5) : ℝ) : ℂ) • gPlusLp := twoMode_min.1.1

/-- `g^-` is an eigenfunction of `muOp` with eigenvalue `-8 / 5`. -/
theorem muOp_gMinusLp : muOp gMinusLp = ((-(8 / 5) : ℝ) : ℂ) • gMinusLp := twoMode_min.1.2

/-- `g^+` and `g^-` are linearly independent in `L²([0, 1])`. -/
theorem linearIndependent_gPlus_gMinus : LinearIndependent ℂ ![gPlusLp, gMinusLp] := twoMode_min.2.1

/-- `muOp f = (-8 / 5) f` iff `f` lies in the span of `{g^+, g^-}`. -/
theorem muOp_eq_min_smul_iff (f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    muOp f = ((-(8 / 5) : ℝ) : ℂ) • f ↔ f ∈ Submodule.span ℂ ({gPlusLp, gMinusLp} : Set _) :=
  twoMode_min.2.2.1 f

/-- `Re ⟪f, muOp f⟫ = (-8 / 5) ‖f‖^2` iff `f` lies in the span of `{g^+, g^-}`. -/
theorem re_inner_muOp_eq_min_iff (f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    (inner ℂ f (muOp f)).re = -(8 / 5 : ℝ) * ‖f‖ ^ 2 ↔
      f ∈ Submodule.span ℂ ({gPlusLp, gMinusLp} : Set _) := twoMode_min.2.2.2.1 f

/-- The `-8 / 5`-eigenspace of `muOp` has dimension `2`. -/
theorem finrank_eigenspace_muOp_min :
    Module.finrank ℂ (Module.End.eigenspace
      (muOp : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) →ₗ[ℂ]
        Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) ((-(8 / 5) : ℝ) : ℂ)) = 2 :=
  twoMode_min.2.2.2.2

/-- `8 / 3` is the greatest real eigenvalue of `muOp`. -/
theorem isGreatest_muOp_realEigenvalues :
    IsGreatest {lam : ℝ | ∃ f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)),
      f ≠ 0 ∧ muOp f = (lam : ℂ) • f} (8 / 3) := by
  refine ⟨⟨fPlusLp, ?_, muOp_fPlusLp⟩, ?_⟩
  · intro h; have h0 := linearIndependent_fPlus_fMinus.ne_zero 0
    simp only [Matrix.cons_val_zero] at h0; exact h0 h
  · rintro lam ⟨f, hf0, hf⟩
    have h1 := (re_inner_muOp_bounds f).2
    rw [hf, inner_smul_right, Complex.mul_re, ← RCLike.re_to_complex (x := inner ℂ f f),
      inner_self_eq_norm_sq, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h1
    exact (mul_le_mul_iff_left₀ (sq_pos_of_pos (norm_pos_iff.mpr hf0))).mp h1

/-- `-8 / 5` is the least real eigenvalue of `muOp`. -/
theorem isLeast_muOp_realEigenvalues :
    IsLeast {lam : ℝ | ∃ f : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)),
      f ≠ 0 ∧ muOp f = (lam : ℂ) • f} (-(8 / 5)) := by
  refine ⟨⟨gPlusLp, ?_, muOp_gPlusLp⟩, ?_⟩
  · intro h; have h0 := linearIndependent_gPlus_gMinus.ne_zero 0
    simp only [Matrix.cons_val_zero] at h0; exact h0 h
  · rintro lam ⟨f, hf0, hf⟩
    have h1 := (re_inner_muOp_bounds f).1
    rw [hf, inner_smul_right, Complex.mul_re, ← RCLike.re_to_complex (x := inner ℂ f f),
      inner_self_eq_norm_sq, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h1
    exact (mul_le_mul_iff_left₀ (sq_pos_of_pos (norm_pos_iff.mpr hf0))).mp h1

end Papers.arxiv_2511_23257.AppendixA
end

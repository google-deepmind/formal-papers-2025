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

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2511_23257.AppendixB.CaseN1
public import Papers.arxiv_2511_23257.FiniteGeneral

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Appendix B.3: Matrix Decomposition & Kernel Positivity for `N = 2` Even (`arXiv:2511.23257v1`)

Formalization of the `5 × 5` matrix family `μ(a, b, y, z, t)`, its parity block decomposition
`σ(a, b, y, z, t) ⊕ α(a, b, y, z, t)`, the kernel subspace `K(u, v, w)`, and the four positivity
conditions (both weak PSD and strict `dim ker(μ) = 1`) from Appendix B.3 of Alain Connes and
Walter D. van Suijlekom, *Quadratic Forms, Real Zeros and Echoes of the Spectral Action*
(`arXiv:2511.23257v1`, `Araki-final-oct25.tex`, lines 1844–1909).

The reduction of the four strict positivity conditions lives in
`AppendixB/CaseN2EvenReduce.lean`, and the resulting `N = 2` even real-zeros theorems and
counterexamples live in `AppendixB/CaseN2EvenRealZeros.lean`.

## Main declarations

- **Matrix family, symmetry `J`, and parity decomposition**: `mu5`, `fin5EquivIcc2`,
  `mu5_eq_specActionMatrix`, `symJ5`, `symJ5_sq`, `symJ5_mul_mu5`, `evenXi5`, `oddEta5`,
  `lagrange5`, `lagrange5_expand`, `evenBasis5`, `oddBasis5`, `orthogU5`, `sigma5`, `alpha5`,
  `mu5_posSemidef_iff`, `mu5_mulVec_decomp`, `finrank_ker_mu5`.
- **Kernel subspace `K(u, v, w)` and four positivity conditions**: `ySolK`, `zSolK`, `tSolK`,
  `sigma5_mulVec_eq_zero_iff_K`, `cond1TraceAlpha`, `cond2DetAlpha`, `cond3TraceSigma`,
  `cond4MinorsSigma`, `det_alpha5_eq_mul_minorsSum3_sigma5`, `posSemidef_mu5_of_K_iff`,
  `strictPos_mu5_of_K_iff`.

## Source correspondence

Corresponds to `Araki-final-oct25.tex`, lines 1844–1909.
-/

public section

noncomputable section

open Complex Matrix
open scoped Real

namespace Papers.arxiv_2511_23257.AppendixB

open Papers.arxiv_2511_23257

/-! ### 1. Matrix family `μ(a, b, y, z, t)`, `J`, and parity block decomposition -/

/-- The `5 × 5` real symmetric matrix `μ(a, b, y, z, t)` from Appendix B.3 (lines 1848–1855). -/
@[expose] def mu5 (a b y z t : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => t + z     | 0, 1 => b - a       | 0, 2 => b / 2 | 0, 3 => (a + b) / 3
    | 0, 4 => b / 2
    | 1, 0 => b - a     | 1, 1 => t + y       | 1, 2 => a     | 1, 3 => a
    | 1, 4 => (a + b) / 3
    | 2, 0 => b / 2     | 2, 1 => a           | 2, 2 => t     | 2, 3 => a
    | 2, 4 => b / 2
    | 3, 0 => (a+b) / 3 | 3, 1 => a           | 3, 2 => a     | 3, 3 => t + y
    | 3, 4 => b - a
    | 4, 0 => b / 2     | 4, 1 => (a + b) / 3 | 4, 2 => b / 2 | 4, 3 => b - a
    | _, _ => t + z

/-- Definitional formula for `mu5`. -/
theorem mu5_def (a b y z t : ℝ) :
    mu5 a b y z t = Matrix.of fun i j ↦ match i.1, j.1 with
      | 0, 0 => t + z     | 0, 1 => b - a       | 0, 2 => b / 2 | 0, 3 => (a + b) / 3
      | 0, 4 => b / 2
      | 1, 0 => b - a     | 1, 1 => t + y       | 1, 2 => a     | 1, 3 => a
      | 1, 4 => (a + b) / 3
      | 2, 0 => b / 2     | 2, 1 => a           | 2, 2 => t     | 2, 3 => a
      | 2, 4 => b / 2
      | 3, 0 => (a+b) / 3 | 3, 1 => a           | 3, 2 => a     | 3, 3 => t + y
      | 3, 4 => b - a
      | 4, 0 => b / 2     | 4, 1 => (a + b) / 3 | 4, 2 => b / 2 | 4, 3 => b - a
      | _, _ => t + z := rfl

/-- `mu5 a b y z t` is symmetric. -/
theorem mu5_transpose (a b y z t : ℝ) : (mu5 a b y z t)ᵀ = mu5 a b y z t := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- `mu5 a b y z t` is Hermitian. -/
theorem mu5_isHermitian (a b y z t : ℝ) : (mu5 a b y z t).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (mu5_transpose a b y z t)

/-- Index equivalence `Fin 5 ≃ IccInt 2` (`k ↦ k - 2`). -/
@[expose] def fin5EquivIcc2 : Fin 5 ≃ IccInt 2 where
  toFun k := ⟨(k : ℤ) - 2, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  invFun x := ⟨(x.1 + 2).toNat, by have hx := Finset.mem_Icc.mp x.2; omega⟩
  left_inv k := by ext; simp
  right_inv x := by ext; have hx := Finset.mem_Icc.mp x.2; simp; omega

/-- Every `mu5 a b y z t` is the `N = 2` spectral-action matrix `specActionMatrix (diracSpec 2)`
for `aVec = ![t + z, t + y, t, t + y, t + z]` and `bVec = ![-b, -a, 0, a, b]`. -/
theorem mu5_eq_specActionMatrix (a b y z t : ℝ) :
    (mu5 a b y z t).submatrix fin5EquivIcc2.symm fin5EquivIcc2.symm =
      specActionMatrix (diracSpec 2)
        (![t + z, t + y, t, t + y, t + z] ∘ fin5EquivIcc2.symm)
        (![-b, -a, 0, a, b] ∘ fin5EquivIcc2.symm) := by
  ext x w
  have hx : ∃ i : Fin 5, fin5EquivIcc2 i = x := ⟨fin5EquivIcc2.symm x, by simp⟩
  have hw : ∃ j : Fin 5, fin5EquivIcc2 j = w := ⟨fin5EquivIcc2.symm w, by simp⟩
  obtain ⟨i, rfl⟩ := hx; obtain ⟨j, rfl⟩ := hw
  simp only [Matrix.submatrix_apply, fin5EquivIcc2.symm_apply_apply, specActionMatrix_apply,
    Function.comp_apply, diracSpec_apply]
  fin_cases i <;> fin_cases j <;> simp [mu5, fin5EquivIcc2] <;> norm_num <;> ring

/-- Parity reflection operator `J` (`e_j ↦ e_{-j}`) on `Fin 5` (lines 1858–1867). -/
@[expose] def symJ5 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ if i.1 + j.1 = 4 then 1 else 0

/-- Definitional formula for `symJ5`. -/
theorem symJ5_def : symJ5 = Matrix.of fun i j : Fin 5 ↦ if i.1 + j.1 = 4 then 1 else 0 := rfl

@[simp, grind =]
theorem symJ5_apply (i j : Fin 5) : symJ5 i j = if i.1 + j.1 = 4 then 1 else 0 := rfl

/-- `J ^ 2 = 1`. -/
theorem symJ5_sq : symJ5 ^ 2 = 1 := by
  rw [sq]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_five, symJ5_apply]

private lemma symJ5_mul_apply (A : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) :
    (symJ5 * A) i j = A ⟨4 - i.1, by omega⟩ j := by
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_five, symJ5_apply]

private lemma mul_symJ5_apply (A : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) :
    (A * symJ5) i j = A i ⟨4 - j.1, by omega⟩ := by
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_five, symJ5_apply]

/-- `J` commutes with `mu5 a b y z t`. -/
theorem symJ5_mul_mu5 (a b y z t : ℝ) :
    symJ5 * mu5 a b y z t = mu5 a b y z t * symJ5 := by
  ext i j; rw [symJ5_mul_apply, mul_symJ5_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-- Coordinates of `u e_1 + v e_2 + w e_3` on `{-2, -1, 0, 1, 2}` (lines 1870–1872). -/
@[expose] def evenXi5 (u v w : ℝ) : Fin 5 → ℝ :=
  ![w / Real.sqrt 2, v / Real.sqrt 2, u, v / Real.sqrt 2, w / Real.sqrt 2]

theorem evenXi5_def (u v w : ℝ) :
    evenXi5 u v w = ![w / Real.sqrt 2, v / Real.sqrt 2, u, v / Real.sqrt 2, w / Real.sqrt 2] :=
  rfl

@[simp, grind =]
theorem evenXi5_apply (u v w : ℝ) (i : Fin 5) :
    evenXi5 u v w i =
      ![w / Real.sqrt 2, v / Real.sqrt 2, u, v / Real.sqrt 2, w / Real.sqrt 2] i := rfl

/-- Coordinates of `u n_1 + v n_2` on `{-2, -1, 0, 1, 2}` (line 1885). -/
@[expose] def oddEta5 (u v : ℝ) : Fin 5 → ℝ :=
  ![u / Real.sqrt 2, v / Real.sqrt 2, 0, -v / Real.sqrt 2, -u / Real.sqrt 2]

theorem oddEta5_def (u v : ℝ) :
    oddEta5 u v = ![u / Real.sqrt 2, v / Real.sqrt 2, 0, -v / Real.sqrt 2, -u / Real.sqrt 2] :=
  rfl

@[simp, grind =]
theorem oddEta5_apply (u v : ℝ) (i : Fin 5) :
    oddEta5 u v i =
      ![u / Real.sqrt 2, v / Real.sqrt 2, 0, -v / Real.sqrt 2, -u / Real.sqrt 2] i := rfl

/-- Exact Lagrange kernel polynomial `∑_k ξ_k ∏_{j ≠ k} (s - 2π j)` for `j, k ∈ {-2..2}`. -/
@[expose] def lagrange5 (ξ : Fin 5 → ℝ) (s : ℂ) : ℂ :=
  ∑ k : Fin 5, (ξ k : ℂ) * ∏ j ∈ Finset.univ.erase k, (s - 2 * Real.pi * ((j : ℤ) - 2))

theorem lagrange5_def (ξ : Fin 5 → ℝ) (s : ℂ) :
    lagrange5 ξ s =
      ∑ k : Fin 5, (ξ k : ℂ) * ∏ j ∈ Finset.univ.erase k, (s - 2 * Real.pi * ((j : ℤ) - 2)) := rfl

@[simp, grind =]
theorem lagrange5_apply (ξ : Fin 5 → ℝ) (s : ℂ) :
    lagrange5 ξ s =
      ∑ k : Fin 5, (ξ k : ℂ) * ∏ j ∈ Finset.univ.erase k, (s - 2 * Real.pi * ((j : ℤ) - 2)) := rfl

/-- Expanded five-term formula for `lagrange5 ξ s`. -/
theorem lagrange5_expand (ξ : Fin 5 → ℝ) (s : ℂ) :
    lagrange5 ξ s =
      (ξ 0 : ℂ) * ((s + 2 * Real.pi) * s * (s - 2 * Real.pi) * (s - 4 * Real.pi)) +
      (ξ 1 : ℂ) * ((s + 4 * Real.pi) * s * (s - 2 * Real.pi) * (s - 4 * Real.pi)) +
      (ξ 2 : ℂ) * ((s + 4 * Real.pi) * (s + 2 * Real.pi) * (s - 2 * Real.pi) * (s - 4 * Real.pi)) +
      (ξ 3 : ℂ) * ((s + 4 * Real.pi) * (s + 2 * Real.pi) * s * (s - 4 * Real.pi)) +
      (ξ 4 : ℂ) * ((s + 4 * Real.pi) * (s + 2 * Real.pi) * s * (s - 2 * Real.pi)) := by
  have e0 : Finset.univ.erase (0 : Fin 5) = {1, 2, 3, 4} := by decide
  have e1 : Finset.univ.erase (1 : Fin 5) = {0, 2, 3, 4} := by decide
  have e2 : Finset.univ.erase (2 : Fin 5) = {0, 1, 3, 4} := by decide
  have e3 : Finset.univ.erase (3 : Fin 5) = {0, 1, 2, 4} := by decide
  have e4 : Finset.univ.erase (4 : Fin 5) = {0, 1, 2, 3} := by decide
  rw [lagrange5_def, Fin.sum_univ_five, e0, e1, e2, e3, e4]
  simp only [Fin.isValue, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.prod_insert, Finset.prod_singleton, Fin.coe_ofNat_eq_mod,
    Nat.zero_mod, Nat.cast_zero, Nat.one_mod, Nat.cast_one, Nat.mod_succ, Nat.cast_ofNat]
  ring

/-- Orthonormal basis `[e_1, e_2, e_3]` of the even subspace `E = {ξ | J ξ = ξ}`
(lines 1870–1872). -/
@[expose] def evenBasis5 : Matrix (Fin 5) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 2, 0 => 1
    | 1, 1 | 3, 1 => 1 / Real.sqrt 2
    | 0, 2 | 4, 2 => 1 / Real.sqrt 2
    | _, _ => 0

/-- `evenBasis5 *ᵥ ![u, v, w] = evenXi5 u v w`. -/
theorem evenBasis5_mulVec (u v w : ℝ) : evenBasis5 *ᵥ ![u, v, w] = evenXi5 u v w := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, evenBasis5] <;> ring

/-- Orthonormal basis `[n_1, n_2]` of the odd subspace `N = {η | J η = -η}` (line 1885). -/
@[expose] def oddBasis5 : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1 / Real.sqrt 2  | 4, 0 => -1 / Real.sqrt 2
    | 1, 1 => 1 / Real.sqrt 2  | 3, 1 => -1 / Real.sqrt 2
    | _, _ => 0

/-- `oddBasis5 *ᵥ ![u, v] = oddEta5 u v`. -/
theorem oddBasis5_mulVec (u v : ℝ) : oddBasis5 *ᵥ ![u, v] = oddEta5 u v := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, oddBasis5] <;> ring

/-- Full `5 × 5` orthogonal basis change `[e_1, e_2, e_3, n_1, n_2]`. -/
@[expose] def orthogU5 : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match j.1 with
    | 0 => evenBasis5 i 0 | 1 => evenBasis5 i 1 | 2 => evenBasis5 i 2
    | 3 => oddBasis5 i 0  | _ => oddBasis5 i 1

private lemma sqrt2_sq_eq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
private lemma sqrt2_mul_self_eq : Real.sqrt 2 * Real.sqrt 2 = 2 :=
  Real.mul_self_sqrt (by norm_num)
private lemma sqrt2_ne0 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'

private lemma sqrt2_pow_three : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
  rw [pow_succ, sqrt2_sq_eq]

private lemma sqrt2_pow_four : Real.sqrt 2 ^ 4 = 4 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sqrt2_sq_eq]; norm_num

private lemma inv_sqrt2_eq : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
  rw [eq_div_iff two_ne_zero, inv_mul_eq_iff_eq_mul₀ sqrt2_ne0, sqrt2_mul_self_eq]

private lemma div_sqrt2_eq (x : ℝ) : x / Real.sqrt 2 = x * Real.sqrt 2 / 2 := by
  rw [div_eq_mul_inv, inv_sqrt2_eq, mul_div_assoc']

private lemma div_three_sqrt2_eq (x : ℝ) : x / (3 * Real.sqrt 2) = x * Real.sqrt 2 / 6 := by
  rw [div_eq_mul_inv, mul_inv, inv_sqrt2_eq]; ring

private lemma inv_sqrt2_mul_inv_sqrt2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
  rw [one_div_mul_one_div, ← sq, sqrt2_sq_eq]

private lemma orthogU5_col0 (i : Fin 5) : orthogU5 i 0 = ![0, 0, 1, 0, 0] i := by
  fin_cases i <;> rfl

private lemma orthogU5_col1 (i : Fin 5) :
    orthogU5 i 1 = ![0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0] i := by
  fin_cases i <;> rfl

private lemma orthogU5_col2 (i : Fin 5) :
    orthogU5 i 2 = ![1 / Real.sqrt 2, 0, 0, 0, 1 / Real.sqrt 2] i := by
  fin_cases i <;> rfl

private lemma orthogU5_col3 (i : Fin 5) :
    orthogU5 i 3 = ![1 / Real.sqrt 2, 0, 0, 0, -1 / Real.sqrt 2] i := by
  fin_cases i <;> rfl

private lemma orthogU5_col4 (i : Fin 5) :
    orthogU5 i 4 = ![0, 1 / Real.sqrt 2, 0, -1 / Real.sqrt 2, 0] i := by
  fin_cases i <;> rfl

private lemma orthogU5_row0 (j : Fin 5) :
    orthogU5 0 j = ![0, 0, 1 / Real.sqrt 2, 1 / Real.sqrt 2, 0] j := by
  fin_cases j <;> rfl

private lemma orthogU5_row1 (j : Fin 5) :
    orthogU5 1 j = ![0, 1 / Real.sqrt 2, 0, 0, 1 / Real.sqrt 2] j := by
  fin_cases j <;> rfl

private lemma orthogU5_row2 (j : Fin 5) : orthogU5 2 j = ![1, 0, 0, 0, 0] j := by
  fin_cases j <;> rfl

private lemma orthogU5_row3 (j : Fin 5) :
    orthogU5 3 j = ![0, 1 / Real.sqrt 2, 0, 0, -1 / Real.sqrt 2] j := by
  fin_cases j <;> rfl

private lemma orthogU5_row4 (j : Fin 5) :
    orthogU5 4 j = ![0, 0, 1 / Real.sqrt 2, -1 / Real.sqrt 2, 0] j := by
  fin_cases j <;> rfl

/-- `orthogU5` is orthogonal: `Uᵀ U = 1` and `U Uᵀ = 1`. -/
theorem orthogU5_orthog : orthogU5ᵀ * orthogU5 = 1 ∧ orthogU5 * orthogU5ᵀ = 1 := by
  have hinv := inv_sqrt2_mul_inv_sqrt2
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_five]
    simp only [Matrix.transpose_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp [orthogU5_col0, orthogU5_col1, orthogU5_col2, orthogU5_col3, orthogU5_col4] <;>
      ring_nf <;> norm_num [hinv]
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_five]
    simp only [Matrix.transpose_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;>
      simp [orthogU5_row0, orthogU5_row1, orthogU5_row2, orthogU5_row3, orthogU5_row4] <;>
      ring_nf <;> norm_num [hinv]

/-- Restriction `σ(a, b, y, z, t)` of `μ(a, b, y, z, t)` to `E` (lines 1875–1881). -/
@[expose] def sigma5 (a b y z t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  mat3 t (Real.sqrt 2 * a) (b / Real.sqrt 2)
    (Real.sqrt 2 * a) (a + y + t) (-(2 / 3) * (a - 2 * b))
    (b / Real.sqrt 2) (-(2 / 3) * (a - 2 * b)) (b / 2 + z + t)

/-- Definitional formula for `sigma5`. -/
theorem sigma5_def (a b y z t : ℝ) :
    sigma5 a b y z t =
      mat3 t (Real.sqrt 2 * a) (b / Real.sqrt 2)
        (Real.sqrt 2 * a) (a + y + t) (-(2 / 3) * (a - 2 * b))
        (b / Real.sqrt 2) (-(2 / 3) * (a - 2 * b)) (b / 2 + z + t) := rfl

/-- `sigma5 a b y z t` is symmetric. -/
theorem sigma5_transpose (a b y z t : ℝ) : (sigma5 a b y z t)ᵀ = sigma5 a b y z t := by
  simp [sigma5_def]

/-- Restriction `α(a, b, y, z, t)` of `μ(a, b, y, z, t)` to `N` (lines 1889–1894). -/
@[expose] def alpha5 (a b y z t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 ((2 * z - b) / 2 + t) (-(2 / 3) * (2 * a - b))
    (-(2 / 3) * (2 * a - b)) (-a + t + y)

/-- Definitional formula for `alpha5`. -/
theorem alpha5_def (a b y z t : ℝ) :
    alpha5 a b y z t =
      mat2 ((2 * z - b) / 2 + t) (-(2 / 3) * (2 * a - b))
        (-(2 / 3) * (2 * a - b)) (-a + t + y) := rfl

/-- `alpha5 a b y z t` is symmetric. -/
theorem alpha5_transpose (a b y z t : ℝ) : (alpha5 a b y z t)ᵀ = alpha5 a b y z t := by
  simp [alpha5_def]

private def blockSigmaAlpha (a b y z t : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => sigma5 a b y z t 0 0 | 0, 1 => sigma5 a b y z t 0 1 | 0, 2 => sigma5 a b y z t 0 2
    | 1, 0 => sigma5 a b y z t 1 0 | 1, 1 => sigma5 a b y z t 1 1 | 1, 2 => sigma5 a b y z t 1 2
    | 2, 0 => sigma5 a b y z t 2 0 | 2, 1 => sigma5 a b y z t 2 1 | 2, 2 => sigma5 a b y z t 2 2
    | 3, 3 => alpha5 a b y z t 0 0 | 3, 4 => alpha5 a b y z t 0 1
    | 4, 3 => alpha5 a b y z t 1 0 | 4, 4 => alpha5 a b y z t 1 1
    | _, _ => 0

private lemma blockSigmaAlpha_eq_of (a b y z t : ℝ) (i j : Fin 5) :
    blockSigmaAlpha a b y z t i j =
      (![![sigma5 a b y z t 0 0, sigma5 a b y z t 0 1, sigma5 a b y z t 0 2, 0, 0],
         ![sigma5 a b y z t 1 0, sigma5 a b y z t 1 1, sigma5 a b y z t 1 2, 0, 0],
         ![sigma5 a b y z t 2 0, sigma5 a b y z t 2 1, sigma5 a b y z t 2 2, 0, 0],
         ![0, 0, 0, alpha5 a b y z t 0 0, alpha5 a b y z t 0 1],
         ![0, 0, 0, alpha5 a b y z t 1 0, alpha5 a b y z t 1 1]] : Fin 5 → Fin 5 → ℝ) i j := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma mu5_mulVec_col0 (a b y z t : ℝ) :
    mu5 a b y z t *ᵥ ![0, 0, 1, 0, 0] = ![b / 2, a, t, a, b / 2] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, mu5]

private lemma mu5_mulVec_col1 (a b y z t : ℝ) :
    mu5 a b y z t *ᵥ ![0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0] =
      ![(4 * b - 2 * a) / (3 * Real.sqrt 2), (a + y + t) / Real.sqrt 2,
        Real.sqrt 2 * a, (a + y + t) / Real.sqrt 2, (4 * b - 2 * a) / (3 * Real.sqrt 2)] := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, mu5, inv_sqrt2_eq, div_sqrt2_eq,
      div_three_sqrt2_eq] <;> ring_nf

private lemma mu5_mulVec_col2 (a b y z t : ℝ) :
    mu5 a b y z t *ᵥ ![1 / Real.sqrt 2, 0, 0, 0, 1 / Real.sqrt 2] =
      ![(b / 2 + z + t) / Real.sqrt 2, (4 * b - 2 * a) / (3 * Real.sqrt 2),
        b / Real.sqrt 2, (4 * b - 2 * a) / (3 * Real.sqrt 2), (b / 2 + z + t) / Real.sqrt 2] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, mu5] <;> ring

private lemma mu5_mulVec_col3 (a b y z t : ℝ) :
    mu5 a b y z t *ᵥ ![1 / Real.sqrt 2, 0, 0, 0, -1 / Real.sqrt 2] =
      ![((2 * z - b) / 2 + t) / Real.sqrt 2, (2 * b - 4 * a) / (3 * Real.sqrt 2), 0,
        -((2 * b - 4 * a) / (3 * Real.sqrt 2)), -(((2 * z - b) / 2 + t) / Real.sqrt 2)] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, mu5] <;> ring

private lemma mu5_mulVec_col4 (a b y z t : ℝ) :
    mu5 a b y z t *ᵥ ![0, 1 / Real.sqrt 2, 0, -1 / Real.sqrt 2, 0] =
      ![(2 * b - 4 * a) / (3 * Real.sqrt 2), (-a + t + y) / Real.sqrt 2, 0,
        -((-a + t + y) / Real.sqrt 2), -((2 * b - 4 * a) / (3 * Real.sqrt 2))] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, mu5] <;> ring

private lemma mul_entry_eq_dotProduct_col (A B C : Matrix (Fin 5) (Fin 5) ℝ) (i j : Fin 5) :
    (Aᵀ * B * C) i j = dotProduct (fun k ↦ A k i) (B *ᵥ (fun k ↦ C k j)) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_apply, Matrix.mulVec, dotProduct]; rfl

private lemma orthogU5_col0_fun : (fun k ↦ orthogU5 k 0) = ![0, 0, 1, 0, 0] :=
  funext orthogU5_col0
private lemma orthogU5_col1_fun :
    (fun k ↦ orthogU5 k 1) = ![0, 1 / Real.sqrt 2, 0, 1 / Real.sqrt 2, 0] :=
  funext orthogU5_col1
private lemma orthogU5_col2_fun :
    (fun k ↦ orthogU5 k 2) = ![1 / Real.sqrt 2, 0, 0, 0, 1 / Real.sqrt 2] :=
  funext orthogU5_col2
private lemma orthogU5_col3_fun :
    (fun k ↦ orthogU5 k 3) = ![1 / Real.sqrt 2, 0, 0, 0, -1 / Real.sqrt 2] :=
  funext orthogU5_col3
private lemma orthogU5_col4_fun :
    (fun k ↦ orthogU5 k 4) = ![0, 1 / Real.sqrt 2, 0, -1 / Real.sqrt 2, 0] :=
  funext orthogU5_col4

/-- Block diagonalization `Uᵀ μ U = diag(σ, α)` (lines 1873–1894). -/
private lemma orthogU5_conj_mu5 (a b y z t : ℝ) :
    orthogU5ᵀ * mu5 a b y z t * orthogU5 = blockSigmaAlpha a b y z t := by
  have hs := sqrt2_sq_eq
  ext i j
  rw [mul_entry_eq_dotProduct_col, blockSigmaAlpha_eq_of]
  fin_cases j
  · dsimp; rw [orthogU5_col0_fun, mu5_mulVec_col0]
    fin_cases i <;>
      simp [dotProduct, Fin.sum_univ_five, orthogU5_col0, orthogU5_col1, orthogU5_col2,
        orthogU5_col3, orthogU5_col4, sigma5, inv_sqrt2_eq, div_sqrt2_eq] <;>
      ring_nf
  · dsimp; rw [orthogU5_col1_fun, mu5_mulVec_col1]
    fin_cases i <;>
      simp [dotProduct, Fin.sum_univ_five, orthogU5_col0, orthogU5_col1, orthogU5_col2,
        orthogU5_col3, orthogU5_col4, sigma5, inv_sqrt2_eq, div_sqrt2_eq, div_three_sqrt2_eq] <;>
      ring_nf <;> norm_num [hs] <;> ring
  · dsimp; rw [orthogU5_col2_fun, mu5_mulVec_col2]
    fin_cases i <;>
      simp [dotProduct, Fin.sum_univ_five, orthogU5_col0, orthogU5_col1, orthogU5_col2,
        orthogU5_col3, orthogU5_col4, sigma5, inv_sqrt2_eq, div_sqrt2_eq, div_three_sqrt2_eq] <;>
      ring_nf <;> norm_num [hs] <;> ring
  · dsimp; rw [orthogU5_col3_fun, mu5_mulVec_col3]
    fin_cases i <;>
      simp [dotProduct, Fin.sum_univ_five, orthogU5_col0, orthogU5_col1, orthogU5_col2,
        orthogU5_col3, orthogU5_col4, alpha5, inv_sqrt2_eq, div_sqrt2_eq, div_three_sqrt2_eq] <;>
      ring_nf <;> norm_num [hs] <;> ring
  · dsimp; rw [orthogU5_col4_fun, mu5_mulVec_col4]
    fin_cases i <;>
      simp [dotProduct, Fin.sum_univ_five, orthogU5_col0, orthogU5_col1, orthogU5_col2,
        orthogU5_col3, orthogU5_col4, alpha5, inv_sqrt2_eq, div_sqrt2_eq, div_three_sqrt2_eq] <;>
      ring_nf <;> norm_num [hs] <;> ring

private lemma evenBasis5_col_eq (j : Fin 3) (k : Fin 5) :
    evenBasis5 k j = orthogU5 k ⟨j.1, by omega⟩ := by
  fin_cases j <;> fin_cases k <;> rfl

private lemma oddBasis5_col_eq (j : Fin 2) (k : Fin 5) :
    oddBasis5 k j = orthogU5 k ⟨j.1 + 3, by omega⟩ := by
  fin_cases j <;> fin_cases k <;> rfl

private lemma blockSigmaAlpha_topLeft (a b y z t : ℝ) (i j : Fin 3) :
    blockSigmaAlpha a b y z t ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = sigma5 a b y z t i j := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma blockSigmaAlpha_botRight (a b y z t : ℝ) (i j : Fin 2) :
    blockSigmaAlpha a b y z t ⟨i.1 + 3, by omega⟩ ⟨j.1 + 3, by omega⟩ = alpha5 a b y z t i j := by
  fin_cases i <;> fin_cases j <;> rfl

private lemma blockSigmaAlpha_topRight (a b y z t : ℝ) (i : Fin 3) (j : Fin 2) :
    blockSigmaAlpha a b y z t ⟨i.1, by omega⟩ ⟨j.1 + 3, by omega⟩ = 0 := by
  fin_cases i <;> fin_cases j <;> rfl

/-- `evenBasis5ᵀ * μ * evenBasis5 = σ`. -/
theorem evenBasis5_conj_mu5 (a b y z t : ℝ) :
    evenBasis5ᵀ * mu5 a b y z t * evenBasis5 = sigma5 a b y z t := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ M ⟨i.1, by omega⟩ ⟨j.1, by omega⟩)
    (orthogU5_conj_mu5 a b y z t)
  rw [blockSigmaAlpha_topLeft] at h
  rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_apply, Matrix.transpose_apply, evenBasis5_col_eq,
    Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [evenBasis5_col_eq]

/-- `oddBasis5ᵀ * μ * oddBasis5 = α`. -/
theorem oddBasis5_conj_mu5 (a b y z t : ℝ) :
    oddBasis5ᵀ * mu5 a b y z t * oddBasis5 = alpha5 a b y z t := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ M ⟨i.1 + 3, by omega⟩ ⟨j.1 + 3, by omega⟩)
    (orthogU5_conj_mu5 a b y z t)
  rw [blockSigmaAlpha_botRight] at h
  rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_apply, Matrix.transpose_apply, oddBasis5_col_eq,
    Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [oddBasis5_col_eq]

/-- Off-diagonal orthogonality `evenBasis5ᵀ * μ * oddBasis5 = 0`. -/
theorem evenBasis5_mu5_oddBasis5 (a b y z t : ℝ) :
    evenBasis5ᵀ * mu5 a b y z t * oddBasis5 = 0 := by
  ext i j
  have h := congrArg (fun M : Matrix (Fin 5) (Fin 5) ℝ ↦ M ⟨i.1, by omega⟩ ⟨j.1 + 3, by omega⟩)
    (orthogU5_conj_mu5 a b y z t)
  rw [blockSigmaAlpha_topRight] at h
  rw [Matrix.zero_apply, ← h, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_apply,
    Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.transpose_apply, Matrix.transpose_apply, evenBasis5_col_eq,
    Matrix.mul_apply, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [oddBasis5_col_eq]

private lemma dotProduct_blockSigmaAlpha (a b y z t : ℝ) (x : Fin 5 → ℝ) :
    star x ⬝ᵥ (blockSigmaAlpha a b y z t *ᵥ x) =
      star ![x 0, x 1, x 2] ⬝ᵥ (sigma5 a b y z t *ᵥ ![x 0, x 1, x 2]) +
        star ![x 3, x 4] ⬝ᵥ (alpha5 a b y z t *ᵥ ![x 3, x 4]) := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_five, Fin.sum_univ_three,
    Fin.sum_univ_two, blockSigmaAlpha_eq_of, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- `μ(a, b, y, z, t)` is positive semidefinite iff both `σ(a, b, y, z, t)` and
`α(a, b, y, z, t)` are positive semidefinite. -/
theorem mu5_posSemidef_iff (a b y z t : ℝ) :
    (mu5 a b y z t).PosSemidef ↔ (sigma5 a b y z t).PosSemidef ∧ (alpha5 a b y z t).PosSemidef := by
  have hunit : IsUnit orthogU5 :=
    (Matrix.isUnit_iff_isUnit_det _).mpr <| isUnit_iff_ne_zero.mpr fun h0 ↦ by
      have := congrArg Matrix.det orthogU5_orthog.1
      rw [Matrix.det_mul, Matrix.det_transpose, h0, mul_zero, Matrix.det_one] at this
      norm_num at this
  have hconj : (mu5 a b y z t).PosSemidef ↔ (blockSigmaAlpha a b y z t).PosSemidef := by
    rw [← orthogU5_conj_mu5]
    have h := (hunit.posSemidef_star_left_conjugate_iff (x := mu5 a b y z t)).symm
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [hconj, Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec,
    Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.isHermitian_iff_isSymm,
    Matrix.isHermitian_iff_isSymm, Matrix.isHermitian_iff_isSymm]
  have hsymB : (blockSigmaAlpha a b y z t)ᵀ = blockSigmaAlpha a b y z t := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  constructor
  · rintro ⟨_, hq⟩
    refine ⟨⟨sigma5_transpose _ _ _ _ _, fun x3 ↦ ?_⟩,
        ⟨alpha5_transpose _ _ _ _ _, fun x2 ↦ ?_⟩⟩
    · have h1 := hq ![x3 0, x3 1, x3 2, 0, 0]
      rw [dotProduct_blockSigmaAlpha] at h1
      have hx3 : ![x3 0, x3 1, x3 2] = x3 := by ext i; fin_cases i <;> rfl
      simpa [hx3] using h1
    · have h1 := hq ![0, 0, 0, x2 0, x2 1]
      rw [dotProduct_blockSigmaAlpha] at h1
      have hx2 : ![x2 0, x2 1] = x2 := by ext i; fin_cases i <;> rfl
      simpa [hx2] using h1
  · rintro ⟨⟨_, hs⟩, ⟨_, ha⟩⟩
    exact ⟨hsymB, fun x ↦ by
      rw [dotProduct_blockSigmaAlpha]
      exact add_nonneg (hs ![x 0, x 1, x 2]) (ha ![x 3, x 4])⟩

private lemma orthogU5_mulVec_vec (ξE : Fin 3 → ℝ) (ξN : Fin 2 → ℝ) :
    orthogU5 *ᵥ ![ξE 0, ξE 1, ξE 2, ξN 0, ξN 1] =
      evenBasis5 *ᵥ ξE + oddBasis5 *ᵥ ξN := by
  ext i
  rw [Pi.add_apply, Matrix.mulVec, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, dotProduct,
    Fin.sum_univ_five, Fin.sum_univ_three, Fin.sum_univ_two]
  have he0 : evenBasis5 i 0 = orthogU5 i 0 := evenBasis5_col_eq 0 i
  have he1 : evenBasis5 i 1 = orthogU5 i 1 := evenBasis5_col_eq 1 i
  have he2 : evenBasis5 i 2 = orthogU5 i 2 := evenBasis5_col_eq 2 i
  have ho0 : oddBasis5 i 0 = orthogU5 i 3 := oddBasis5_col_eq 0 i
  have ho1 : oddBasis5 i 1 = orthogU5 i 4 := oddBasis5_col_eq 1 i
  rw [he0, he1, he2, ho0, ho1]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma blockSigmaAlpha_mulVec_vec (a b y z t : ℝ) (ξE : Fin 3 → ℝ) (ξN : Fin 2 → ℝ) :
    blockSigmaAlpha a b y z t *ᵥ ![ξE 0, ξE 1, ξE 2, ξN 0, ξN 1] =
      ![(sigma5 a b y z t *ᵥ ξE) 0, (sigma5 a b y z t *ᵥ ξE) 1, (sigma5 a b y z t *ᵥ ξE) 2,
        (alpha5 a b y z t *ᵥ ξN) 0, (alpha5 a b y z t *ᵥ ξN) 1] := by
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_three, Fin.sum_univ_two,
      blockSigmaAlpha_eq_of]

private lemma mulVec_orthogU5_block (a b y z t : ℝ) (w : Fin 5 → ℝ) :
    blockSigmaAlpha a b y z t *ᵥ w = 0 ↔
      sigma5 a b y z t *ᵥ ![w 0, w 1, w 2] = 0 ∧ alpha5 a b y z t *ᵥ ![w 3, w 4] = 0 := by
  have hw : w = ![w 0, w 1, w 2, w 3, w 4] := by ext i; fin_cases i <;> rfl
  have hvec := blockSigmaAlpha_mulVec_vec a b y z t ![w 0, w 1, w 2] ![w 3, w 4]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hvec
  constructor
  · intro h
    nth_rw 1 [hw] at h
    rw [hvec] at h
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_⟩
    · fin_cases i <;> [exact congrFun h 0; exact congrFun h 1; exact congrFun h 2]
    · fin_cases i <;> [exact congrFun h 3; exact congrFun h 4]
  · rintro ⟨h1, h2⟩
    nth_rw 1 [hw]
    rw [hvec, h1, h2]
    ext i; fin_cases i <;> rfl

/-- Action of `μ(a, b, y, z, t)` on `evenBasis5 *ᵥ ξE + oddBasis5 *ᵥ ξN`. -/
theorem mu5_mulVec_decomp (a b y z t : ℝ) (ξE : Fin 3 → ℝ) (ξN : Fin 2 → ℝ) :
    mu5 a b y z t *ᵥ (evenBasis5 *ᵥ ξE + oddBasis5 *ᵥ ξN) =
      evenBasis5 *ᵥ (sigma5 a b y z t *ᵥ ξE) + oddBasis5 *ᵥ (alpha5 a b y z t *ᵥ ξN) := by
  rw [← orthogU5_mulVec_vec ξE ξN, ← orthogU5_mulVec_vec (sigma5 a b y z t *ᵥ ξE)
    (alpha5 a b y z t *ᵥ ξN), ← blockSigmaAlpha_mulVec_vec a b y z t ξE ξN,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  calc mu5 a b y z t * orthogU5
      = (orthogU5 * orthogU5ᵀ) * mu5 a b y z t * orthogU5 := by
        rw [orthogU5_orthog.2, Matrix.one_mul]
    _ = orthogU5 * (orthogU5ᵀ * mu5 a b y z t * orthogU5) := by simp only [Matrix.mul_assoc]
    _ = orthogU5 * blockSigmaAlpha a b y z t := by rw [orthogU5_conj_mu5]

/-- `finrank (ker μ) = finrank (ker σ) + finrank (ker α)`. -/
theorem finrank_ker_mu5 (a b y z t : ℝ) :
    Module.finrank ℝ (LinearMap.ker (mu5 a b y z t).mulVecLin) =
      Module.finrank ℝ (LinearMap.ker (sigma5 a b y z t).mulVecLin) +
        Module.finrank ℝ (LinearMap.ker (alpha5 a b y z t).mulVecLin) := by
  have e1 : LinearMap.ker (mu5 a b y z t).mulVecLin ≃ₗ[ℝ]
      LinearMap.ker (blockSigmaAlpha a b y z t).mulVecLin :=
    { toFun := fun v ↦ ⟨orthogU5ᵀ *ᵥ v.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        calc blockSigmaAlpha a b y z t *ᵥ (orthogU5ᵀ *ᵥ v.1)
            = (orthogU5ᵀ * mu5 a b y z t * orthogU5) *ᵥ (orthogU5ᵀ *ᵥ v.1) := by
              rw [orthogU5_conj_mu5]
          _ = orthogU5ᵀ *ᵥ (mu5 a b y z t *ᵥ ((orthogU5 * orthogU5ᵀ) *ᵥ v.1)) := by
              simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
          _ = orthogU5ᵀ *ᵥ (mu5 a b y z t *ᵥ v.1) := by
              rw [orthogU5_orthog.2, Matrix.one_mulVec]
          _ = 0 := by
              have hv : mu5 a b y z t *ᵥ v.1 = 0 := by
                have h := LinearMap.mem_ker.mp v.2
                rwa [Matrix.mulVecLin_apply] at h
              rw [hv, Matrix.mulVec_zero]⟩
      invFun := fun w ↦ ⟨orthogU5 *ᵥ w.1, by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
        have hw : blockSigmaAlpha a b y z t *ᵥ w.1 = 0 := by
          have h := LinearMap.mem_ker.mp w.2
          rwa [Matrix.mulVecLin_apply] at h
        calc mu5 a b y z t *ᵥ (orthogU5 *ᵥ w.1)
            = (orthogU5 * orthogU5ᵀ) *ᵥ (mu5 a b y z t *ᵥ (orthogU5 *ᵥ w.1)) := by
              rw [orthogU5_orthog.2, Matrix.one_mulVec]
          _ = orthogU5 *ᵥ ((orthogU5ᵀ * mu5 a b y z t * orthogU5) *ᵥ w.1) := by
              simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
          _ = orthogU5 *ᵥ (blockSigmaAlpha a b y z t *ᵥ w.1) := by rw [orthogU5_conj_mu5]
          _ = 0 := by rw [hw, Matrix.mulVec_zero]⟩
      map_add' := fun x y ↦ Subtype.ext (by simp [Matrix.mulVec_add])
      map_smul' := fun r x ↦ Subtype.ext (by simp [Matrix.mulVec_smul])
      left_inv := fun v ↦ Subtype.ext (by
        dsimp; rw [Matrix.mulVec_mulVec, orthogU5_orthog.2, Matrix.one_mulVec])
      right_inv := fun w ↦ Subtype.ext (by
        dsimp; rw [Matrix.mulVec_mulVec, orthogU5_orthog.1, Matrix.one_mulVec]) }
  have e2 : LinearMap.ker (blockSigmaAlpha a b y z t).mulVecLin ≃ₗ[ℝ]
      LinearMap.ker (sigma5 a b y z t).mulVecLin × LinearMap.ker (alpha5 a b y z t).mulVecLin :=
    { toFun := fun w ↦
        have h := (mulVec_orthogU5_block a b y z t w.1).mp (LinearMap.mem_ker.mp w.2)
        (⟨![w.1 0, w.1 1, w.1 2], h.1⟩, ⟨![w.1 3, w.1 4], h.2⟩)
      invFun := fun p ↦ ⟨![p.1.1 0, p.1.1 1, p.1.1 2, p.2.1 0, p.2.1 1],
        (mulVec_orthogU5_block a b y z t _).mpr ⟨p.1.2, p.2.2⟩⟩
      map_add' := fun x y ↦ by ext i <;> fin_cases i <;> rfl
      map_smul' := fun r x ↦ by ext i <;> fin_cases i <;> rfl
      left_inv := fun w ↦ Subtype.ext (by ext i; fin_cases i <;> rfl)
      right_inv := fun p ↦ Prod.ext
        (Subtype.ext (by ext i; fin_cases i <;> rfl))
        (Subtype.ext (by ext i; fin_cases i <;> rfl)) }
  rw [LinearEquiv.finrank_eq (e1.trans e2), Module.finrank_prod]

/-! ### 2. Kernel subspace `K(u, v, w)` and the four positivity conditions (lines 1896–1909) -/

/-- `y`-coordinate of `K(u, v, w)` (line 1899). -/
@[expose] def ySolK (a b u v w : ℝ) : ℝ :=
  b * w * (3 * Real.sqrt 2 * v - 8 * u) / (6 * u * v) -
    a * (3 * Real.sqrt 2 * u ^ 2 + 3 * u * v - 2 * u * w - 3 * Real.sqrt 2 * v ^ 2) / (3 * u * v)

/-- `z`-coordinate of `K(u, v, w)` (line 1900). -/
@[expose] def zSolK (a b u v w : ℝ) : ℝ :=
  a * v * (2 * u + 3 * Real.sqrt 2 * w) / (3 * u * w) -
    b * (3 * Real.sqrt 2 * u ^ 2 + 8 * u * v + 3 * u * w - 3 * Real.sqrt 2 * w ^ 2) / (6 * u * w)

/-- `t`-coordinate of `K(u, v, w)` (line 1900). -/
@[expose] def tSolK (a b u v w : ℝ) : ℝ :=
  -(Real.sqrt 2 * a * v) / u - b * w / (Real.sqrt 2 * u)

/-- For `u ≠ 0, v ≠ 0, w ≠ 0`, `σ(a, b, y, z, t) *ᵥ ![u, v, w] = 0` iff `(y, z, t)` lies in
`K(u, v, w)`. -/
theorem sigma5_mulVec_eq_zero_iff_K {a b y z t u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    sigma5 a b y z t *ᵥ ![u, v, w] = 0 ↔
      y = ySolK a b u v w ∧ z = zSolK a b u v w ∧ t = tSolK a b u v w := by
  have hs := sqrt2_sq_eq; have h3 := sqrt2_pow_three; have hs0 := sqrt2_ne0
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sigma5, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mat3_apply_zero_zero, mat3_apply_zero_one, mat3_apply_zero_two,
      mat3_apply_one_zero, mat3_apply_one_one, mat3_apply_one_two, mat3_apply_two_zero,
      mat3_apply_two_one, mat3_apply_two_two, Pi.zero_apply] at h0 h1 h2
    have h0' : Real.sqrt 2 * u * t + 2 * a * v + b * w = 0 := by
      have hmul := congrArg (· * Real.sqrt 2) h0
      rw [zero_mul] at hmul
      field_simp [hs0] at hmul; ring_nf at hmul ⊢; simp only [hs] at hmul; linarith
    have ht : t = tSolK a b u v w := by
      rw [tSolK]; field_simp [hs0, hu]; simp only [hs]; linarith
    have hy : y = ySolK a b u v w := by
      rw [ySolK]; field_simp [hs0, hu, hv]
      have h1' := h1; rw [ht, tSolK] at h1'
      field_simp [hs0, hu] at h1'
      have h1'' := congrArg (· * (3 * Real.sqrt 2)) h1'
      simp only [mul_zero] at h1''
      ring_nf at h1'' ⊢; simp only [hs, h3] at h1'' ⊢; linarith
    have hz : z = zSolK a b u v w := by
      rw [zSolK]; field_simp [hs0, hu, hw]
      have h2' := h2; rw [ht, tSolK] at h2'
      field_simp [hs0, hu] at h2'
      have h2'' := congrArg (· * (3 * Real.sqrt 2)) h2'
      simp only [mul_zero] at h2''
      ring_nf at h2'' ⊢; simp only [hs, h3] at h2'' ⊢; linarith
    exact ⟨hy, hz, ht⟩
  · rintro ⟨rfl, rfl, rfl⟩
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sigma5, ySolK, zSolK, tSolK] <;>
      field_simp [hs0, hu, hv, hw] <;> ring_nf <;> simp [hs] <;> ring

/-- Positivity condition (1): trace of `α` (line 1904). -/
@[expose] def cond1TraceAlpha (a b u v w : ℝ) : ℝ :=
  -(3 * Real.sqrt 2 * a * u + 6 * a * v - 2 * a * w + 4 * b * w) / (3 * v) -
    (-4 * a * v + 3 * Real.sqrt 2 * b * u + 8 * b * v + 6 * b * w) / (6 * w)

/-- Positivity condition (2): determinant of `α` (line 1906). -/
@[expose] def cond2DetAlpha (a b u v w : ℝ) : ℝ :=
  (-2 * a ^ 2 * v * (Real.sqrt 2 * u + 2 * (v + w)) +
    a * b * (3 * u ^ 2 + Real.sqrt 2 * u * (7 * v + 2 * w) + 8 * v ^ 2 + 6 * v * w - 2 * w ^ 2) +
    2 * b ^ 2 * w * (Real.sqrt 2 * u + 2 * (v + w))) / (3 * v * w)

/-- Positivity condition (3): trace of `σ` (line 1907). -/
@[expose] def cond3TraceSigma (a b u v w : ℝ) : ℝ :=
  (2 * a * (-3 * u ^ 2 * w + Real.sqrt 2 * u * (v ^ 2 + w ^ 2) - 3 * v ^ 2 * w) -
    b * (3 * u ^ 2 * v + 4 * Real.sqrt 2 * u * (v ^ 2 + w ^ 2) + 3 * v * w ^ 2)) /
    (3 * Real.sqrt 2 * u * v * w)

/-- Positivity condition (4): sum of `2 × 2` principal minors of `σ` (line 1908). -/
@[expose] def cond4MinorsSigma (a b u v w : ℝ) : ℝ :=
  -((u ^ 2 + v ^ 2 + w ^ 2) *
    (2 * Real.sqrt 2 * a ^ 2 * v + a * b * (Real.sqrt 2 * (w - 4 * v) - 3 * u) -
      2 * Real.sqrt 2 * b ^ 2 * w)) / (3 * u * v * w)

/-- `cond1TraceAlpha` equals `(alpha5 a b (ySolK ...) (zSolK ...) (tSolK ...)).trace`. -/
theorem trace_alpha5_K {a b u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    (alpha5 a b (ySolK a b u v w) (zSolK a b u v w) (tSolK a b u v w)).trace =
      cond1TraceAlpha a b u v w := by
  have hs := sqrt2_sq_eq; have hs0 := sqrt2_ne0
  simp only [alpha5, trace_mat2, ySolK, zSolK, tSolK, cond1TraceAlpha]
  field_simp [hs0, hu, hv, hw]; ring_nf; simp [hs]; ring

/-- `cond2DetAlpha` equals `(alpha5 a b (ySolK ...) (zSolK ...) (tSolK ...)).det`. -/
theorem det_alpha5_K {a b u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    (alpha5 a b (ySolK a b u v w) (zSolK a b u v w) (tSolK a b u v w)).det =
      cond2DetAlpha a b u v w := by
  have hs := sqrt2_sq_eq; have h3 := sqrt2_pow_three; have h4 := sqrt2_pow_four
  have hs0 := sqrt2_ne0
  simp only [alpha5, det_mat2, ySolK, zSolK, tSolK, cond2DetAlpha]
  field_simp [hs0, hu, hv, hw]; ring_nf; simp [hs, h3, h4]; ring

/-- `cond3TraceSigma` equals `(sigma5 a b (ySolK ...) (zSolK ...) (tSolK ...)).trace`. -/
theorem trace_sigma5_K {a b u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    (sigma5 a b (ySolK a b u v w) (zSolK a b u v w) (tSolK a b u v w)).trace =
      cond3TraceSigma a b u v w := by
  have hs := sqrt2_sq_eq; have hs0 := sqrt2_ne0
  simp only [sigma5, trace_mat3, ySolK, zSolK, tSolK, cond3TraceSigma]
  field_simp [hs0, hu, hv, hw]; ring_nf; simp [hs]; ring

/-- `cond4MinorsSigma` equals `minorsSum3 (sigma5 a b (ySolK ...) (zSolK ...) (tSolK ...))`. -/
theorem minorsSum3_sigma5_K {a b u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    minorsSum3 (sigma5 a b (ySolK a b u v w) (zSolK a b u v w) (tSolK a b u v w)) =
      cond4MinorsSigma a b u v w := by
  have hs := sqrt2_sq_eq; have h3 := sqrt2_pow_three; have h4 := sqrt2_pow_four
  have hs0 := sqrt2_ne0
  simp only [sigma5, minorsSum3_mat3, ySolK, zSolK, tSolK, cond4MinorsSigma]
  field_simp [hs0, hu, hv, hw]; ring_nf; simp [hs, h3, h4]; ring

/-- Key quadratic-form proportionality identity:
`(u² + v² + w²) * cond2DetAlpha = u * (u + √2 v + √2 w) * cond4MinorsSigma`. -/
theorem det_alpha5_eq_mul_minorsSum3_sigma5 {a b u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hw : w ≠ 0) :
    (u ^ 2 + v ^ 2 + w ^ 2) * cond2DetAlpha a b u v w =
      u * (u + Real.sqrt 2 * v + Real.sqrt 2 * w) * cond4MinorsSigma a b u v w := by
  have hs := sqrt2_sq_eq
  simp only [cond2DetAlpha, cond4MinorsSigma]
  field_simp [hu, hv, hw]; ring_nf; simp [hs]; ring

private lemma two_le_finrank_ker_of_vec {A : Matrix (Fin 3) (Fin 3) ℝ}
    {v1 v2 : Fin 3 → ℝ} (hv1 : v1 ∈ LinearMap.ker A.mulVecLin)
    (hv2 : v2 ∈ LinearMap.ker A.mulVecLin)
    (hinj : ∀ c : Fin 2 → ℝ, c 0 • v1 + c 1 • v2 = 0 → c = 0) :
    2 ≤ Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
  let f : (Fin 2 → ℝ) →ₗ[ℝ] LinearMap.ker A.mulVecLin :=
    { toFun := fun c ↦ c 0 • ⟨v1, hv1⟩ + c 1 • ⟨v2, hv2⟩
      map_add' := fun c d ↦ Subtype.ext (by simp [add_smul]; abel)
      map_smul' := fun r c ↦ Subtype.ext (by
        simp only [Pi.smul_apply, smul_eq_mul, Submodule.coe_add, Submodule.coe_smul,
          RingHom.id_apply]
        ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring) }
  have hf_inj : Function.Injective f := (injective_iff_map_eq_zero f).mpr fun c hc ↦
    hinj c (congrArg Subtype.val hc)
  simpa using LinearMap.finrank_le_finrank_of_injective hf_inj

private lemma finrank_ker_posSemidef_mat3_eq_one_iff {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hsym : Aᵀ = A) (hdet : A.det = 0) :
    (A.PosSemidef ∧ Module.finrank ℝ (LinearMap.ker A.mulVecLin) = 1) ↔
      0 < A.trace ∧ 0 < minorsSum3 A := by
  have h10 : A 1 0 = A 0 1 := by
    simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 1) hsym
  have h20 : A 2 0 = A 0 2 := by
    simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 2) hsym
  have h21 : A 2 1 = A 1 2 := by
    simpa using congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 1 2) hsym
  constructor
  · rintro ⟨hpsd, hker⟩
    have hpos := posSemidef_mat3_iff.mp hpsd
    have hdiag : ∀ i : Fin 3, 0 ≤ A i i := fun i ↦ by
      have hi := hpsd.dotProduct_mulVec_nonneg (Pi.single i 1)
      fin_cases i <;>
        simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_three] using hi
    have hsub_nonneg : ∀ k : Fin 3, 0 ≤ (A.submatrix k.succAbove k.succAbove).det := fun k ↦
      (hpsd.submatrix k.succAbove).det_nonneg
    have hmin_pos : 0 < minorsSum3 A := by
      refine lt_of_le_of_ne hpos.2.2.1 fun h0 ↦ ?_
      have h0' := h0.symm
      rw [minorsSum3_eq_sum_principal,
        Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hsub_nonneg k] at h0'
      have hm0 : A 0 0 * A 1 1 = A 0 1 ^ 2 := by
        have h2 := h0' 2 (Finset.mem_univ 2); rw [det_fin2] at h2
        simp only [Matrix.submatrix_apply, Fin.succAbove] at h2
        norm_num at h2; rw [h10] at h2; linarith
      have hm1 : A 0 0 * A 2 2 = A 0 2 ^ 2 := by
        have h1 := h0' 1 (Finset.mem_univ 1); rw [det_fin2] at h1
        simp only [Matrix.submatrix_apply, Fin.succAbove] at h1
        norm_num at h1; rw [h20] at h1; linarith
      have hm2 : A 1 1 * A 2 2 = A 1 2 ^ 2 := by
        have h0s := h0' 0 (Finset.mem_univ 0); rw [det_fin2] at h0s
        simp only [Matrix.submatrix_apply, Fin.succAbove] at h0s
        norm_num at h0s; rw [h21] at h0s; linarith
      by_cases ha0 : 0 < A 0 0
      · have hv1 : ![-A 0 1, A 0 0, 0] ∈ LinearMap.ker A.mulVecLin := by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hpsd.dotProduct_mulVec_zero_iff]
          simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, h10, h20, h21]; nlinarith
        have hv2 : ![-A 0 2, 0, A 0 0] ∈ LinearMap.ker A.mulVecLin := by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hpsd.dotProduct_mulVec_zero_iff]
          simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, h10, h20, h21]; nlinarith
        have hge2 := two_le_finrank_ker_of_vec hv1 hv2 fun c hc ↦ by
          have h1c := congrFun hc 1; have h2c := congrFun hc 2
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.isValue,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_zero, Matrix.head_cons,
            Matrix.tail_cons, mul_zero, add_zero, zero_add] at h1c h2c
          have hc0 : c 0 = 0 := (mul_eq_zero.mp h1c).resolve_right ha0.ne'
          have hc1 : c 1 = 0 := (mul_eq_zero.mp h2c).resolve_right ha0.ne'
          ext j; fin_cases j <;> simp [hc0, hc1]
        omega
      · by_cases ha1 : 0 < A 1 1
        · have hv1 : ![A 1 1, -A 0 1, 0] ∈ LinearMap.ker A.mulVecLin := by
            rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hpsd.dotProduct_mulVec_zero_iff]
            simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
              Matrix.tail_cons, h10, h20, h21]; nlinarith
          have hv2 : ![0, -A 1 2, A 1 1] ∈ LinearMap.ker A.mulVecLin := by
            rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hpsd.dotProduct_mulVec_zero_iff]
            simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
              Matrix.tail_cons, h10, h20, h21]; nlinarith
          have hge2 := two_le_finrank_ker_of_vec hv1 hv2 fun c hc ↦ by
            have h0c := congrFun hc 0; have h2c := congrFun hc 2
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.isValue,
              Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
              mul_zero, add_zero, zero_add] at h0c h2c
            have hc0 : c 0 = 0 := (mul_eq_zero.mp h0c).resolve_right ha1.ne'
            have hc1 : c 1 = 0 := (mul_eq_zero.mp h2c).resolve_right ha1.ne'
            ext j; fin_cases j <;> simp [hc0, hc1]
          omega
        · by_cases ha2 : 0 < A 2 2
          · have hv1 : ![A 2 2, 0, -A 0 2] ∈ LinearMap.ker A.mulVecLin := by
              rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hpsd.dotProduct_mulVec_zero_iff]
              simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
                Matrix.tail_cons, h10, h20, h21]; nlinarith
            have hv2 : ![0, A 2 2, -A 1 2] ∈ LinearMap.ker A.mulVecLin := by
              rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, ← hpsd.dotProduct_mulVec_zero_iff]
              simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
                Matrix.tail_cons, h10, h20, h21]; nlinarith
            have hge2 := two_le_finrank_ker_of_vec hv1 hv2 fun c hc ↦ by
              have h0c := congrFun hc 0; have h1c := congrFun hc 1
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fin.isValue,
                Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add] at h0c h1c
              have hc0 : c 0 = 0 := (mul_eq_zero.mp h0c).resolve_right ha2.ne'
              have hc1 : c 1 = 0 := (mul_eq_zero.mp h1c).resolve_right ha2.ne'
              ext j; fin_cases j <;> simp [hc0, hc1]
            omega
          · have h00 : A 0 0 = 0 := le_antisymm (not_lt.mp ha0) (hdiag 0)
            have h11 : A 1 1 = 0 := le_antisymm (not_lt.mp ha1) (hdiag 1)
            have h22 : A 2 2 = 0 := le_antisymm (not_lt.mp ha2) (hdiag 2)
            have h01 : A 0 1 = 0 := by nlinarith [hm0]
            have h02 : A 0 2 = 0 := by nlinarith [hm1]
            have h12 : A 1 2 = 0 := by nlinarith [hm2]
            have hA0 : A = 0 := by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [h00, h11, h22, h01, h02, h12, h10, h20, h21]
            rw [hA0, Matrix.mulVecLin_zero, LinearMap.ker_zero, finrank_top,
              Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hker
            omega
    have htr_pos : 0 < A.trace := by
      refine lt_of_le_of_ne hpos.2.1 fun h0 ↦ ?_
      have htr_eq : A.trace = A 0 0 + A 1 1 + A 2 2 := by simp [Matrix.trace, Fin.sum_univ_three]
      have h00 : A 0 0 = 0 := by linarith [hdiag 0, hdiag 1, hdiag 2]
      have h11 : A 1 1 = 0 := by linarith [hdiag 0, hdiag 1, hdiag 2]
      have h22 : A 2 2 = 0 := by linarith [hdiag 0, hdiag 1, hdiag 2]
      rw [minorsSum3_def, h00, h11, h22, h10, h20, h21] at hmin_pos
      nlinarith [sq_nonneg (A 0 1), sq_nonneg (A 0 2), sq_nonneg (A 1 2)]
    exact ⟨htr_pos, hmin_pos⟩
  · rintro ⟨htr, hmin⟩
    have hpsd : A.PosSemidef := posSemidef_mat3_iff.mpr ⟨hsym, htr.le, hmin.le, hdet.ge⟩
    refine ⟨hpsd, ?_⟩
    have hge1 : 1 ≤ Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
      obtain ⟨v, hv_ne, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      exact Submodule.one_le_finrank_iff.mpr
        ((Submodule.ne_bot_iff _).mpr ⟨v, LinearMap.mem_ker.mpr hv, hv_ne⟩)
    have hle1 : Module.finrank ℝ (LinearMap.ker A.mulVecLin) ≤ 1 := by
      rw [minorsSum3_eq_sum_principal] at hmin
      have hk_ex : ∃ k : Fin 3, 0 < (A.submatrix k.succAbove k.succAbove).det := by
        by_contra hnone; push Not at hnone
        exact absurd (Finset.sum_nonpos fun k _ ↦ hnone k) hmin.not_ge
      obtain ⟨k, hk⟩ := hk_ex
      by_contra hgt
      have hge2 : 2 ≤ Module.finrank ℝ (LinearMap.ker A.mulVecLin) := Nat.lt_of_not_ge hgt
      let φ : LinearMap.ker A.mulVecLin →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦ x.1 k
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      have hrk := LinearMap.finrank_range_add_finrank_ker φ
      have hrange : Module.finrank ℝ (LinearMap.range φ) ≤ 1 := by
        simpa using Submodule.finrank_le (LinearMap.range φ)
      have hkerφ : 0 < Module.finrank ℝ (LinearMap.ker φ) := by omega
      obtain ⟨⟨⟨w, hw⟩, hwk⟩, hw_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hkerφ
      have hw0 : w ≠ 0 := fun h ↦ hw_ne (Subtype.ext (Subtype.ext h))
      have hwk0 : w k = 0 := LinearMap.mem_ker.mp hwk
      let w2 : Fin 2 → ℝ := fun j ↦ w (k.succAbove j)
      have hw2_ne : w2 ≠ 0 := fun h ↦ hw0 (funext fun i ↦ by
        rcases eq_or_ne i k with rfl | hik
        · exact hwk0
        · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hik
          exact congrFun h j)
      have hw2_ker : (A.submatrix k.succAbove k.succAbove) *ᵥ w2 = 0 := by
        ext i
        have hwi := congrFun (LinearMap.mem_ker.mp hw) (k.succAbove i)
        rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at hwi
        have hsum : (∑ j : Fin 3, A (k.succAbove i) j * w j) =
            A (k.succAbove i) k * w k +
              ∑ j : Fin 2, A (k.succAbove i) (k.succAbove j) * w (k.succAbove j) :=
          Fin.sum_univ_succAbove (fun j ↦ A (k.succAbove i) j * w j) k
        rw [hsum, hwk0, mul_zero, zero_add] at hwi
        simpa [Matrix.mulVec, dotProduct, w2, Matrix.submatrix_apply] using hwi
      exact hk.ne' (Matrix.exists_mulVec_eq_zero_iff.mp ⟨w2, hw2_ne, hw2_ker⟩)
    omega

/-- In `K(u, v, w)` (`u, v, w ≠ 0`), `μ.PosSemidef` is equivalent to the four weak positivity
conditions `cond1 ≥ 0 ∧ cond2 ≥ 0 ∧ cond3 ≥ 0 ∧ cond4 ≥ 0` (lines 1904–1909). -/
theorem posSemidef_mu5_of_K_iff {a b u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    (mu5 a b (ySolK a b u v w) (zSolK a b u v w) (tSolK a b u v w)).PosSemidef ↔
      0 ≤ cond1TraceAlpha a b u v w ∧ 0 ≤ cond2DetAlpha a b u v w ∧
        0 ≤ cond3TraceSigma a b u v w ∧ 0 ≤ cond4MinorsSigma a b u v w := by
  set y := ySolK a b u v w
  set z := zSolK a b u v w
  set t := tSolK a b u v w
  have hker : sigma5 a b y z t *ᵥ ![u, v, w] = 0 :=
    (sigma5_mulVec_eq_zero_iff_K hu hv hw).mpr ⟨rfl, rfl, rfl⟩
  have hne : (![u, v, w] : Fin 3 → ℝ) ≠ 0 := fun h ↦ hu (by simpa using congrFun h 0)
  have hdet : (sigma5 a b y z t).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨![u, v, w], hne, hker⟩
  rw [mu5_posSemidef_iff, posSemidef_mat3_iff, posSemidef_mat2_iff_trace_det,
    trace_alpha5_K hu hv hw, det_alpha5_K hu hv hw, trace_sigma5_K hu hv hw,
    minorsSum3_sigma5_K hu hv hw, hdet]
  simp only [sigma5_transpose, alpha5_transpose, le_refl, and_true, true_and]
  tauto

/-- In `K(u, v, w)` (`u, v, w ≠ 0`), `μ.PosSemidef ∧ finrank (ker μ) = 1` is equivalent to the
four strict positivity conditions `cond1 > 0 ∧ cond2 > 0 ∧ cond3 > 0 ∧ cond4 > 0`. -/
theorem strictPos_mu5_of_K_iff {a b u v w : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0) :
    ((mu5 a b (ySolK a b u v w) (zSolK a b u v w) (tSolK a b u v w)).PosSemidef ∧
        Module.finrank ℝ (LinearMap.ker
          (mu5 a b (ySolK a b u v w) (zSolK a b u v w) (tSolK a b u v w)).mulVecLin) = 1) ↔
      0 < cond1TraceAlpha a b u v w ∧ 0 < cond2DetAlpha a b u v w ∧
        0 < cond3TraceSigma a b u v w ∧ 0 < cond4MinorsSigma a b u v w := by
  set y := ySolK a b u v w
  set z := zSolK a b u v w
  set t := tSolK a b u v w
  have hker : sigma5 a b y z t *ᵥ ![u, v, w] = 0 :=
    (sigma5_mulVec_eq_zero_iff_K hu hv hw).mpr ⟨rfl, rfl, rfl⟩
  have hne : (![u, v, w] : Fin 3 → ℝ) ≠ 0 := fun h ↦ hu (by simpa using congrFun h 0)
  have hdet : (sigma5 a b y z t).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨![u, v, w], hne, hker⟩
  have hs1 : 1 ≤ Module.finrank ℝ (LinearMap.ker (sigma5 a b y z t).mulVecLin) :=
    Submodule.one_le_finrank_iff.mpr ((Submodule.ne_bot_iff _).mpr
      ⟨![u, v, w], LinearMap.mem_ker.mpr hker, hne⟩)
  have h10 : alpha5 a b y z t 1 0 = alpha5 a b y z t 0 1 := by
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) (alpha5_transpose a b y z t)
  have hal_iff : (alpha5 a b y z t).PosSemidef ∧
      Module.finrank ℝ (LinearMap.ker (alpha5 a b y z t).mulVecLin) = 0 ↔
      0 < (alpha5 a b y z t).trace ∧ 0 < (alpha5 a b y z t).det := by
    constructor
    · rintro ⟨ha, hka⟩
      have hps := posSemidef_mat2_iff.mp ha
      have hker0 : LinearMap.ker (alpha5 a b y z t).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp hka
      have hdet_ne : (alpha5 a b y z t).det ≠ 0 := fun h0 ↦ by
        obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
        have hmem : v ∈ (⊥ : Submodule ℝ (Fin 2 → ℝ)) :=
          hker0 ▸ LinearMap.mem_ker.mpr hv0
        rw [Submodule.mem_bot] at hmem
        exact hv_ne hmem
      have hdet_pos : 0 < (alpha5 a b y z t).det := lt_of_le_of_ne hps.2.2.2 hdet_ne.symm
      rw [det_fin2, h10] at hdet_pos
      have h00 : 0 < alpha5 a b y z t 0 0 := lt_of_le_of_ne hps.2.1 fun h0 ↦ by
        rw [← h0, zero_mul] at hdet_pos; nlinarith [sq_nonneg (alpha5 a b y z t 0 1)]
      have h11 : 0 < alpha5 a b y z t 1 1 := lt_of_le_of_ne hps.2.2.1 fun h0 ↦ by
        rw [← h0, mul_zero] at hdet_pos; nlinarith [sq_nonneg (alpha5 a b y z t 0 1)]
      exact ⟨by rw [Matrix.trace, Fin.sum_univ_two]; exact add_pos h00 h11,
        by rw [det_fin2, h10]; exact hdet_pos⟩
    · rintro ⟨htr, hdetA⟩
      have hps := posSemidef_mat2_iff_trace_det.mpr ⟨alpha5_transpose a b y z t, htr.le, hdetA.le⟩
      have h00 : 0 < alpha5 a b y z t 0 0 := by
        have hpsd2 := posSemidef_mat2_iff.mp hps
        rw [det_fin2, h10] at hdetA
        by_contra h0
        have h00eq : alpha5 a b y z t 0 0 = 0 := le_antisymm (not_lt.mp h0) hpsd2.2.1
        rw [h00eq, zero_mul] at hdetA; nlinarith [sq_nonneg (alpha5 a b y z t 0 1)]
      have hpd : (alpha5 a b y z t).PosDef :=
        posDef_mat2_iff.mpr ⟨alpha5_transpose a b y z t, h00, hdetA⟩
      have hker0 : LinearMap.ker (alpha5 a b y z t).mulVecLin = ⊥ := by
        rw [Submodule.eq_bot_iff]
        intro v hv
        by_contra hv0
        have hpos := hpd.dotProduct_mulVec_pos hv0
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
        simp [hv] at hpos
      exact ⟨hps, Submodule.finrank_eq_zero.mpr hker0⟩
  rw [mu5_posSemidef_iff, finrank_ker_mu5]
  constructor
  · rintro ⟨⟨hs, ha⟩, hfin⟩
    have hks : Module.finrank ℝ (LinearMap.ker (sigma5 a b y z t).mulVecLin) = 1 := by omega
    have hka : Module.finrank ℝ (LinearMap.ker (alpha5 a b y z t).mulVecLin) = 0 := by omega
    have hs_pos :=
      (finrank_ker_posSemidef_mat3_eq_one_iff (sigma5_transpose a b y z t) hdet).mp ⟨hs, hks⟩
    have ha_pos := hal_iff.mp ⟨ha, hka⟩
    rw [← trace_alpha5_K hu hv hw, ← det_alpha5_K hu hv hw, ← trace_sigma5_K hu hv hw,
      ← minorsSum3_sigma5_K hu hv hw]
    exact ⟨ha_pos.1, ha_pos.2, hs_pos.1, hs_pos.2⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rw [← trace_alpha5_K hu hv hw] at h1
    rw [← det_alpha5_K hu hv hw] at h2
    rw [← trace_sigma5_K hu hv hw] at h3
    rw [← minorsSum3_sigma5_K hu hv hw] at h4
    have ⟨hs, hks⟩ :=
      (finrank_ker_posSemidef_mat3_eq_one_iff (sigma5_transpose a b y z t) hdet).mpr ⟨h3, h4⟩
    have ⟨ha, hka⟩ := hal_iff.mpr ⟨h1, h2⟩
    exact ⟨⟨hs, ha⟩, by rw [hks, hka]⟩

end Papers.arxiv_2511_23257.AppendixB
end

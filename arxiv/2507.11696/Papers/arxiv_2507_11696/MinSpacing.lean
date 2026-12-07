module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alice C. Quillen, Nathan Skerrett,
Damian R. Sowinski, and Abobakar Sediq Miakhel, "Notions of Adiabatic Drift in the Quantized
Harper model", arXiv:2507.11696 (v2), https://arxiv.org/abs/2507.11696.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_11696.Degeneracy
public import Papers.arxiv_2507_11696.Determinants

import Mathlib.Analysis.Complex.Trigonometric
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Zero-Eigenvalue Multiplicity and Minimum-Spacing Characteristic Polynomial Expansion

This module formalizes the multiplicity-`2` zero-eigenvalue theorem for `4 ∣ N` and the
transfer-matrix polynomial expansion of `p_{ĥ}(λ_* + δ)` for `ĥ(1, 0, ε)` from Appendices A.8
and A.9 of Quillen, Skerrett, Sowinski, and Miakhel (arXiv:2507.11696v2). Exact coefficient
evaluations (`d_0`, `d_{N-2}`, `c_0`, `c_2`, `c_4`, `c_N`, `c_{N-1}`, `c_{N-2}`), leading-balance
scalings, and counterexamples are formalized in
`Papers.arxiv_2507_11696.MinSpacingAsymptotics`. All proofs use only standard Lean axioms.

## Main declarations

- Zero multiplicity (`4 ∣ N`): `zero_mem_spectrum_real_harperOp_of_dvd_four`,
  `card_eigenvaluesInc_harperOp_zero_eq_two_of_dvd_four`,
  `minEigGap_harperOp_eq_zero_of_dvd_four`, `card_eigenvaluesInc_harperOp_eight_zero_eq_two`.
- Perturbation matrices: `matC`, `projZero`, `matD`, even/odd `ℕ` and `ℤ` powers, and sandwich
  identities (`matD_mul_matC_*_mul_matD`).
- Polynomial model and expansion: `matCPoly`, `projZeroPoly`, `minSpacingTruncPoly`,
  `minSpacingPolyD`, `minSpacingCoeffC`, `minSpacingCoeffL`, `minSpacingCoeffD`,
  `eval_minSpacingTruncPoly_eq_trace`, `eval_minSpacingTruncPoly_zero_eq_det`,
  `natDegree_minSpacingTruncPoly_le`, `eval_minSpacingTruncPoly_eq_sum`, and
  `minSpacingCoeff_odd_eq_zero`.

## Source correspondence

Appendices A.8 (`ap:det`, `th:zeros`) and A.9 (`ap:min_spacing`: `eqn:detM1`, `eqn:plambda`,
`eqn:C_def`, `eqn:D_j_def`, repaired `eqn:CDs`, `eqn:plambda2`, odd coefficient vanishing).
See `Papers/arxiv_2507_11696/README.md` (`## Formalization Notes`) for documented repairs.
-/

public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2507_11696

/-! ### Zero-Eigenvalue Multiplicity for `4 ∣ N` -/

/-- Whenever `4 ∣ N` (`N ≠ 0`), `0` belongs to the real spectrum of `ĥ(a, 0, ε)` for all real
parameters `a` and `ε`. -/
theorem zero_mem_spectrum_real_harperOp_of_dvd_four {N : ℕ} [NeZero N] (hN : 4 ∣ N) (a ε : ℝ) :
    (0 : ℝ) ∈ spectrum ℝ (harperOp N a 0 ε) := by
  rw [← spectrum.algebraMap_mem_iff ℂ, map_zero, spectrum.mem_iff, map_zero, zero_sub,
    Matrix.isUnit_iff_isUnit_det, Matrix.det_neg, Fintype.card_fin,
    det_harperOp_zero_eq_zero_of_dvd_four hN a ε, mul_zero]
  exact not_isUnit_zero

/-- Whenever `4 ∣ N` (`N ≠ 0`) and `a ≠ 0`, the quantized Harper operator `ĥ(a, 0, ε)` has
eigenvalue `0` with exact multiplicity `2` for every real `ε`. -/
theorem card_eigenvaluesInc_harperOp_zero_eq_two_of_dvd_four {N : ℕ} [NeZero N] (hN : 4 ∣ N)
    {a : ℝ} (ha : a ≠ 0) (ε : ℝ) : (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦
      (isHermitian_harperOp N a 0 ε).eigenvaluesInc j = 0).card = 2 := by
  set hH := isHermitian_harperOp N a 0 ε
  have hEven : Even N := hN.elim fun q _ ↦ ⟨2 * q, by omega⟩
  obtain ⟨k, hk⟩ := Set.mem_range.mp (hH.spectrum_real_eq_range_eigenvalues ▸
    zero_mem_spectrum_real_harperOp_of_dvd_four hN a ε)
  let j₀ := ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm k).rev
  have hj₀ : hH.eigenvaluesInc j₀ = 0 := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def,
      ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH j₀.rev]
    dsimp [j₀]; rw [Fin.rev_rev, Equiv.apply_symm_apply, hk]
  have hne : j₀ ≠ j₀.rev := fun h ↦ by
    obtain ⟨m, _⟩ := hEven; have := Fintype.card_fin N
    have := Fin.val_rev j₀; have := j₀.isLt; have := congrArg Fin.val h; omega
  exact le_antisymm (card_eigenvaluesInc_harperOp_eq_le_two N ha 0) (Finset.one_lt_card.mpr
    ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩, j₀.rev, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [eigenvaluesInc_harperOp_rev_of_even hEven a 0 ε j₀, hj₀,
        neg_zero]⟩, hne⟩)

/-- Whenever `4 ∣ N` (`N ≠ 0`) and `a ≠ 0`, the minimum nearest-neighbor eigenvalue gap
`minEigGap` of `ĥ(a, 0, ε)` is `0` for every real `ε`. -/
theorem minEigGap_harperOp_eq_zero_of_dvd_four {N : ℕ} [NeZero N] (hN : 4 ∣ N) {a : ℝ}
    (ha : a ≠ 0) (ε : ℝ) : minEigGap (isHermitian_harperOp N a 0 ε) = 0 := by
  set hH := isHermitian_harperOp N a 0 ε
  obtain ⟨j₁, hj₁, j₂, hj₂, hne⟩ := Finset.one_lt_card.mp
    ((card_eigenvaluesInc_harperOp_zero_eq_two_of_dvd_four hN ha ε).symm ▸ Nat.one_lt_two)
  let hfc : Fintype.card (Fin N) = N := Fintype.card_fin N; let k₁ : Fin N := Fin.cast hfc j₁
  have hgap : nearestEigGap hH k₁ ≤ 0 := by
    have hle := nearestEigGap_le hH fun h ↦ hne (Fin.cast_injective hfc h).symm
    rwa [show Fin.cast hfc.symm k₁ = j₁ from Fin.ext rfl,
      show Fin.cast hfc.symm (Fin.cast hfc j₂) = j₂ from Fin.ext rfl,
      (Finset.mem_filter.mp hj₁).2, (Finset.mem_filter.mp hj₂).2, sub_self, abs_zero] at hle
  rw [minEigGap_def, dite_eq_left ⟨k₁, Finset.mem_univ _⟩]
  exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ k₁)).trans hgap)
    (Finset.le_inf' ⟨k₁, Finset.mem_univ _⟩ _ fun j _ ↦ nearestEigGap_nonneg hH j)

/-- Concrete intended-domain witness (`N = 8`, `a = 1`, `ε = 1 / 2`): `ĥ(1, 0, 1 / 2)` on
`ℂ^8` has eigenvalue `0` with multiplicity `2`. -/
theorem card_eigenvaluesInc_harperOp_eight_zero_eq_two :
    (Finset.univ.filter fun j : Fin (Fintype.card (Fin 8)) ↦
      (isHermitian_harperOp 8 1 0 (1 / 2)).eigenvaluesInc j = 0).card = 2 :=
  card_eigenvaluesInc_harperOp_zero_eq_two_of_dvd_four ⟨2, rfl⟩ one_ne_zero (1 / 2)

/-! ### Perturbation Matrices `Ĉ`, `D̂_j` and Power Identities -/

/-- Off-diagonal `2 × 2` transfer matrix `Ĉ(ε)` with top row `(0, -ε^2 / 4)` and bottom row
`(1, 0)`. -/
noncomputable def matC (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := transferStep 0 (-((ε : ℂ) ^ 2 / 4))

/-- Definitional equation for `matC`. -/
theorem matC_def (ε : ℝ) : matC ε = transferStep 0 (-((ε : ℂ) ^ 2 / 4)) := by rfl

/-- Entrywise evaluation of `matC`. -/
@[simp, grind =]
theorem matC_apply (ε : ℝ) (r c : Fin 2) : matC ε r c = match r, c with
    | 0, 0 => 0 | 0, 1 => -((ε : ℂ) ^ 2 / 4) | 1, 0 => 1 | 1, 1 => 0 := by
  rw [matC_def, transferStep_apply]; fin_cases r <;> fin_cases c <;> rfl

/-- Rank-one `(0, 0)` projection matrix `z |0⟩⟨0|` on `ℂ^2`. -/
def projZero (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r c : Fin 2 ↦ if r = 0 ∧ c = 0 then z else 0

/-- Definitional equation for `projZero`. -/
theorem projZero_def (z : ℂ) :
    projZero z = Matrix.of fun r c : Fin 2 ↦ if r = 0 ∧ c = 0 then z else 0 := by rfl

/-- Entrywise evaluation of `projZero`. -/
@[simp, grind =]
theorem projZero_apply (z : ℂ) (r c : Fin 2) :
    projZero z r c = if r = 0 ∧ c = 0 then z else 0 := by rw [projZero_def]; rfl

/-- Diagonal-shift `2 × 2` matrix `D̂_j = (λ_* - cos(2π j / N)) |0⟩⟨0|`. -/
noncomputable def matD (N : ℕ) (lamStar : ℝ) (j : Fin N) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun r c : Fin 2 ↦
    if r = 0 ∧ c = 0 then ((lamStar - Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) else 0

/-- Definitional equation for `matD`. -/
theorem matD_def (N : ℕ) (lamStar : ℝ) (j : Fin N) :
    matD N lamStar j = Matrix.of fun r c : Fin 2 ↦ if r = 0 ∧ c = 0 then
      ((lamStar - Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) else 0 := by rfl

/-- Entrywise evaluation of `matD`. -/
@[simp, grind =]
theorem matD_apply (N : ℕ) (lamStar : ℝ) (j : Fin N) (r c : Fin 2) :
    matD N lamStar j r c = if r = 0 ∧ c = 0 then
      ((lamStar - Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) else 0 := by rw [matD_def]; rfl

/-- The square `matC ε ^ 2` is the scalar matrix `-((ε / 2)^2) • 1`. -/
theorem matC_sq (ε : ℝ) :
    matC ε ^ 2 = -(((ε : ℂ) / 2) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [sq]; ext r c
  fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Even natural powers of `matC ε`: `matC ε ^ (2 * k) = ((-1)^k * (ε / 2)^(2 * k)) • 1`. -/
theorem matC_pow_even (ε : ℝ) (k : ℕ) : matC ε ^ (2 * k) =
    ((-1 : ℂ) ^ k * ((ε : ℂ) / 2) ^ (2 * k)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [pow_mul, matC_sq, smul_pow, one_pow]; congr 1; rw [← neg_one_mul, mul_pow, ← pow_mul]

/-- Odd natural powers of `matC ε`:
`matC ε ^ (2 * k + 1) = ((-1)^k * (ε / 2)^(2 * k)) • matC ε`. -/
theorem matC_pow_odd (ε : ℝ) (k : ℕ) :
    matC ε ^ (2 * k + 1) = ((-1 : ℂ) ^ k * ((ε : ℂ) / 2) ^ (2 * k)) • matC ε := by
  rw [pow_succ, matC_pow_even, Matrix.smul_mul, Matrix.one_mul]

private noncomputable def matCUnit {ε : ℝ} (hε : ε ≠ 0) : (Matrix (Fin 2) (Fin 2) ℂ)ˣ :=
  have hεC : ((ε : ℂ) / 2) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (div_ne_zero (Complex.ofReal_ne_zero.mpr hε) two_ne_zero)
  ⟨matC ε, (-(((ε : ℂ) / 2) ^ 2)⁻¹) • matC ε,
    by simp [← sq, matC_sq, smul_smul, hεC], by simp [← sq, matC_sq, smul_smul, hεC]⟩

/-- For `ε ≠ 0`, the `2 × 2` matrix `matC ε` is invertible. -/
theorem isUnit_matC {ε : ℝ} (hε : ε ≠ 0) : IsUnit (matC ε) := ⟨matCUnit hε, rfl⟩

private lemma matC_zpow_eq_unit {ε : ℝ} (hε : ε ≠ 0) (z : ℤ) : matC ε ^ z =
    ((matCUnit hε ^ z : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  cases z with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, Units.val_pow_eq_pow_val]; rfl
  | negSucc m =>
    rw [zpow_negSucc, zpow_negSucc]; refine Matrix.inv_eq_left_inv ?_
    change (((matCUnit hε ^ (m + 1))⁻¹ : (Matrix (Fin 2) (Fin 2) ℂ)ˣ) :
        Matrix (Fin 2) (Fin 2) ℂ) * (matCUnit hε : Matrix (Fin 2) (Fin 2) ℂ) ^ (m + 1) = 1
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_mul_cancel, Units.val_one]

/-- For `ε ≠ 0` and any `k : ℤ`, `matC ε ^ (2 * k) = ((-1)^k * (ε / 2)^(2 * k)) • 1`. -/
theorem matC_zpow_even {ε : ℝ} (hε : ε ≠ 0) (k : ℤ) : matC ε ^ (2 * k) =
    ((-1 : ℂ) ^ k * ((ε : ℂ) / 2) ^ (2 * k)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hε2 : (ε : ℂ) / 2 ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr hε) two_ne_zero
  cases k with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, show (2 : ℤ) * (m : ℤ) = ((2 * m : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, zpow_natCast, zpow_natCast, matC_pow_even]
  | negSucc m =>
    set n : ℕ := m + 1; have hpow : (2 : ℤ) * -(n : ℤ) = Int.negSucc (2 * n - 1) := by omega
    rw [show Int.negSucc m = -(n : ℤ) from rfl, hpow, zpow_negSucc,
      show 2 * n - 1 + 1 = 2 * n by omega, matC_pow_even]
    refine Matrix.inv_eq_left_inv ?_
    rw [← hpow, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_mul_mul_comm,
      ← zpow_natCast (-1 : ℂ) n, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_add_cancel,
      zpow_zero, one_mul, ← zpow_natCast ((ε : ℂ) / 2) (2 * n), ← zpow_add₀ hε2,
      show 2 * -(n : ℤ) + ((2 * n : ℕ) : ℤ) = 0 by push_cast; ring, zpow_zero, one_smul]

/-- Repaired odd integer power identity (`ε ≠ 0`, `k : ℤ`):
`matC ε ^ (2 * k + 1) = ((-1)^k * (ε / 2)^(2 * k)) • matC ε`. -/
theorem matC_zpow_odd {ε : ℝ} (hε : ε ≠ 0) (k : ℤ) :
    matC ε ^ (2 * k + 1) = ((-1 : ℂ) ^ k * ((ε : ℂ) / 2) ^ (2 * k)) • matC ε := by
  rw [matC_zpow_eq_unit hε, zpow_add, zpow_one, Units.val_mul, ← matC_zpow_eq_unit hε,
    matC_zpow_even hε k, Matrix.smul_mul, Matrix.one_mul]; rfl

/-- Sandwiching `matC ε` between rank-one `(0, 0)` projections gives `0`. -/
theorem projZero_mul_matC_mul_projZero (z w : ℂ) (ε : ℝ) :
    projZero z * matC ε * projZero w = 0 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply]

/-- Sandwiching `matC ε` between `matD N lamStar j` and `matD N lamStar j'` gives `0`. -/
theorem matD_mul_matC_mul_matD (N : ℕ) (lamStar ε : ℝ) (j j' : Fin N) :
    matD N lamStar j * matC ε * matD N lamStar j' = 0 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply]

/-- Sandwiching odd natural powers `matC ε ^ (2 * k + 1)` between `matD` matrices gives `0`. -/
theorem matD_mul_matC_pow_odd_mul_matD (N : ℕ) (lamStar ε : ℝ) (j j' : Fin N) (k : ℕ) :
    matD N lamStar j * matC ε ^ (2 * k + 1) * matD N lamStar j' = 0 := by
  rw [matC_pow_odd, Matrix.mul_smul, Matrix.smul_mul, matD_mul_matC_mul_matD, smul_zero]

/-- Sandwiching odd integer powers `matC ε ^ (2 * k + 1)` (`ε ≠ 0`) between `matD` matrices
gives `0`. -/
theorem matD_mul_matC_zpow_odd_mul_matD (N : ℕ) (lamStar : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (j j' : Fin N) (k : ℤ) : matD N lamStar j * matC ε ^ (2 * k + 1) * matD N lamStar j' = 0 := by
  rw [matC_zpow_odd hε, Matrix.mul_smul, Matrix.smul_mul, matD_mul_matC_mul_matD, smul_zero]

/-- Sandwiching any even natural power `matC ε ^ (2 * k)` between `matD` matrices scales
`matD N lamStar j * matD N lamStar j'` by `(-1)^k * (ε / 2)^(2 * k)`. -/
theorem matD_mul_matC_pow_even_mul_matD (N : ℕ) (lamStar ε : ℝ) (j j' : Fin N) (k : ℕ) :
    matD N lamStar j * matC ε ^ (2 * k) * matD N lamStar j' =
      ((-1 : ℂ) ^ k * ((ε : ℂ) / 2) ^ (2 * k)) • (matD N lamStar j * matD N lamStar j') := by
  rw [matC_pow_even, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

/-- Sandwiching any even integer power `matC ε ^ (2 * k)` (`ε ≠ 0`) between `matD` matrices
scales `matD N lamStar j * matD N lamStar j'` by `(-1)^k * (ε / 2)^(2 * k)`. -/
theorem matD_mul_matC_zpow_even_mul_matD (N : ℕ) (lamStar : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (j j' : Fin N) (k : ℤ) : matD N lamStar j * matC ε ^ (2 * k) * matD N lamStar j' =
      ((-1 : ℂ) ^ k * ((ε : ℂ) / 2) ^ (2 * k)) • (matD N lamStar j * matD N lamStar j') := by
  rw [matC_zpow_even hε, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]

/-! ### Truncated Characteristic Polynomial Model over `ℝ[X]` -/

/-- Polynomial `2 × 2` perturbation matrix `Ĉ(X)` over `ℝ[X]` with `(0, 1)` entry `-(1/4) X^2`
and `(1, 0)` entry `1`. -/
noncomputable def matCPoly : Matrix (Fin 2) (Fin 2) ℝ[X] :=
  transferStep 0 (-(Polynomial.C (1 / 4 : ℝ) * Polynomial.X ^ 2))

/-- Definitional equation for `matCPoly`. -/
theorem matCPoly_def :
    matCPoly = transferStep 0 (-(Polynomial.C (1 / 4 : ℝ) * Polynomial.X ^ 2)) := by rfl

/-- Entrywise evaluation of `matCPoly`. -/
@[simp, grind =]
theorem matCPoly_apply (r c : Fin 2) : matCPoly r c = match r, c with
    | 0, 0 => 0 | 0, 1 => -(Polynomial.C (1 / 4 : ℝ) * Polynomial.X ^ 2) | 1, 0 => 1
    | 1, 1 => 0 := by rw [matCPoly_def, transferStep_apply]; fin_cases r <;> fin_cases c <;> rfl

/-- Rank-one `(0, 0)` constant polynomial matrix `r |0⟩⟨0|` over `ℝ[X]`. -/
noncomputable def projZeroPoly (r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ[X] :=
  Matrix.of fun a b : Fin 2 ↦ if a = 0 ∧ b = 0 then Polynomial.C r else 0

/-- Definitional equation for `projZeroPoly`. -/
theorem projZeroPoly_def (r : ℝ) : projZeroPoly r =
    Matrix.of fun a b : Fin 2 ↦ if a = 0 ∧ b = 0 then Polynomial.C r else 0 := by rfl

/-- Entrywise evaluation of `projZeroPoly`. -/
@[simp, grind =]
theorem projZeroPoly_apply (r : ℝ) (a b : Fin 2) :
    projZeroPoly r a b = if a = 0 ∧ b = 0 then Polynomial.C r else 0 := by
  rw [projZeroPoly_def]; rfl

private lemma projZeroPoly_eq_smul (r : ℝ) :
    projZeroPoly r = Polynomial.C r • projZeroPoly 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp

/-- Truncated characteristic polynomial in `ε` (`X`) for the near-degenerate pair
`(jStar, jStar')` at shift `δ` around `λ_* = cos(2π jStar / N)`. -/
noncomputable def minSpacingTruncPoly (N : ℕ) (jStar jStar' : Fin N) (δ : ℝ) : ℝ[X] :=
  Matrix.trace (transferDescProd (fun j ↦ if hj : j < N then
      if (⟨j, hj⟩ : Fin N) = jStar ∨ (⟨j, hj⟩ : Fin N) = jStar' then projZeroPoly δ + matCPoly
      else projZeroPoly (Real.cos (2 * Real.pi * (jStar : ℝ) / N) -
        Real.cos (2 * Real.pi * ((⟨j, hj⟩ : Fin N) : ℝ) / N)) + matCPoly
    else 1) N) - Polynomial.C ((2 : ℝ) ^ (1 - (N : ℤ))) * Polynomial.X ^ N

/-- Definitional equation for `minSpacingTruncPoly`. -/
theorem minSpacingTruncPoly_def (N : ℕ) (jStar jStar' : Fin N) (δ : ℝ) :
    minSpacingTruncPoly N jStar jStar' δ =
      Matrix.trace (transferDescProd (fun j ↦ if hj : j < N then
          if (⟨j, hj⟩ : Fin N) = jStar ∨ (⟨j, hj⟩ : Fin N) = jStar' then
            projZeroPoly δ + matCPoly
          else projZeroPoly (Real.cos (2 * Real.pi * (jStar : ℝ) / N) -
            Real.cos (2 * Real.pi * ((⟨j, hj⟩ : Fin N) : ℝ) / N)) + matCPoly
        else 1) N) - Polynomial.C ((2 : ℝ) ^ (1 - (N : ℤ))) * Polynomial.X ^ N := by rfl

private lemma eval_matCPoly (ε : ℝ) :
    matCPoly.map (Complex.ofRealHom.comp (Polynomial.evalRingHom ε)) = matC ε := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [Polynomial.coe_evalRingHom]; ring

private lemma eval_projZeroPoly (x ε : ℝ) :
    (projZeroPoly x).map (Complex.ofRealHom.comp (Polynomial.evalRingHom ε)) =
      projZero (x : ℂ) := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [Polynomial.coe_evalRingHom]

/-- Evaluating `minSpacingTruncPoly N jStar jStar' δ` at `ε` recovers the exact `matC`/`matD`
transfer-trace expression. -/
theorem eval_minSpacingTruncPoly_eq_trace (N : ℕ) (jStar jStar' : Fin N) (δ ε : ℝ) :
    (((minSpacingTruncPoly N jStar jStar' δ).eval ε : ℝ) : ℂ) =
      Matrix.trace (transferDescProd (fun j ↦ if hj : j < N then
          if (⟨j, hj⟩ : Fin N) = jStar ∨ (⟨j, hj⟩ : Fin N) = jStar' then
            projZero (δ : ℂ) + matC ε
          else matD N (Real.cos (2 * Real.pi * (jStar : ℝ) / N)) ⟨j, hj⟩ + matC ε
        else 1) N) - ((2 : ℝ) ^ (1 - (N : ℤ)) : ℂ) * (ε : ℂ) ^ N := by
  rw [minSpacingTruncPoly_def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_zpow, Complex.ofReal_ofNat, Complex.ofReal_pow]
  congr 1; let φ : ℝ[X] →+* ℂ := Complex.ofRealHom.comp (Polynomial.evalRingHom ε)
  change φ (Matrix.trace _) = _; rw [AddMonoidHom.map_trace φ, map_transferDescProd]; congr 1
  refine transferDescProd_congr fun j hj ↦ ?_; simp only [hj, ↓reduceDIte]
  split_ifs <;> [rw [Matrix.map_add _ φ.map_add, eval_projZeroPoly, eval_matCPoly];
    (rw [Matrix.map_add _ φ.map_add, eval_projZeroPoly, eval_matCPoly]; congr 1)]

/-- At `δ = 0`, whenever `cos(2π jStar / N) = cos(2π jStar' / N)` (`N ≠ 0`), evaluating
`minSpacingTruncPoly N jStar jStar' 0` at `ε` gives the exact characteristic polynomial value
`det(λ_* I - ĥ(1, 0, ε))` at `λ_* = cos(2π jStar / N)`. -/
theorem eval_minSpacingTruncPoly_zero_eq_det {N : ℕ} [NeZero N] {jStar jStar' : Fin N}
    (hcos : Real.cos (2 * Real.pi * (jStar : ℝ) / N) =
      Real.cos (2 * Real.pi * (jStar' : ℝ) / N))
    (ε : ℝ) :
    (((minSpacingTruncPoly N jStar jStar' 0).eval ε : ℝ) : ℂ) =
      (((Real.cos (2 * Real.pi * (jStar : ℝ) / N) : ℝ) : ℂ) •
        (1 : Matrix (Fin N) (Fin N) ℂ) - harperOp N 1 0 ε).det := by
  set lamStar : ℝ := Real.cos (2 * Real.pi * (jStar : ℝ) / N)
  rw [eval_minSpacingTruncPoly_eq_trace, det_sub_harperOp_fourier_trace N ε lamStar]; congr 1
  · congr 1; refine transferDescProd_congr fun j hj ↦ ?_; simp only [hj, ↓reduceDIte]
    split_ifs with hpair
    · rw [sub_eq_zero.mpr (hpair.elim
        (fun h ↦ congrArg (fun x : Fin N ↦ Real.cos (2 * Real.pi * (x : ℝ) / N)) h.symm)
        (fun h ↦ hcos.trans (congrArg (fun x : Fin N ↦
          Real.cos (2 * Real.pi * (x : ℝ) / N)) h.symm)))]
      ext r c; fin_cases r <;> fin_cases c <;> simp
    · ext r c; fin_cases r <;> fin_cases c <;> simp [lamStar]
  · rw [div_pow, show ((2 : ℝ) : ℂ) = 2 by norm_num,
      zpow_sub₀ (by norm_num : (2 : ℂ) ≠ 0), zpow_one, zpow_natCast]
    field_simp [pow_ne_zero N (by norm_num : (2 : ℂ) ≠ 0)]

/-- Quadratic-in-`δ` component polynomial of `minSpacingTruncPoly N jStar jStar' δ`. -/
noncomputable def minSpacingPolyD (N : ℕ) (jStar jStar' : Fin N) : ℝ[X] :=
  if jStar = jStar' then 0 else Matrix.trace (transferDescProd (fun j ↦ if hj : j < N then
    if (⟨j, hj⟩ : Fin N) = jStar ∨ (⟨j, hj⟩ : Fin N) = jStar' then projZeroPoly 1
    else projZeroPoly (Real.cos (2 * Real.pi * (jStar : ℝ) / N) -
      Real.cos (2 * Real.pi * ((⟨j, hj⟩ : Fin N) : ℝ) / N)) + matCPoly else 1) N)

/-- Definitional equation for `minSpacingPolyD`. -/
theorem minSpacingPolyD_def (N : ℕ) (jStar jStar' : Fin N) :
    minSpacingPolyD N jStar jStar' =
      if jStar = jStar' then 0 else Matrix.trace (transferDescProd (fun j ↦ if hj : j < N then
        if (⟨j, hj⟩ : Fin N) = jStar ∨ (⟨j, hj⟩ : Fin N) = jStar' then projZeroPoly 1
        else projZeroPoly (Real.cos (2 * Real.pi * (jStar : ℝ) / N) -
          Real.cos (2 * Real.pi * ((⟨j, hj⟩ : Fin N) : ℝ) / N)) + matCPoly else 1) N) := by rfl

/-- Constant-in-`δ` coefficient `c_k` of `ε^k` in `minSpacingTruncPoly N jStar jStar' 0`. -/
noncomputable def minSpacingCoeffC (N : ℕ) (jStar jStar' : Fin N) (k : ℕ) : ℝ :=
  (minSpacingTruncPoly N jStar jStar' 0).coeff k

/-- Unapplied definitional equation for `minSpacingCoeffC`. -/
theorem minSpacingCoeffC_def : minSpacingCoeffC = fun N jStar jStar' k ↦
    (minSpacingTruncPoly N jStar jStar' 0).coeff k := by funext N jStar jStar' k; rfl

/-- Evaluation of `minSpacingCoeffC`. -/
@[simp, grind =]
theorem minSpacingCoeffC_apply (N : ℕ) (jStar jStar' : Fin N) (k : ℕ) :
    minSpacingCoeffC N jStar jStar' k = (minSpacingTruncPoly N jStar jStar' 0).coeff k := by rfl

/-- Linear-in-`δ` coefficient `l_k` of `δ ε^k` in `minSpacingTruncPoly N jStar jStar' δ`. -/
noncomputable def minSpacingCoeffL (N : ℕ) (jStar jStar' : Fin N) (k : ℕ) : ℝ :=
  ((minSpacingTruncPoly N jStar jStar' 1).coeff k -
    (minSpacingTruncPoly N jStar jStar' (-1)).coeff k) / 2

/-- Unapplied definitional equation for `minSpacingCoeffL`. -/
theorem minSpacingCoeffL_def : minSpacingCoeffL = fun N jStar jStar' k ↦
    ((minSpacingTruncPoly N jStar jStar' 1).coeff k -
      (minSpacingTruncPoly N jStar jStar' (-1)).coeff k) / 2 := by funext N jStar jStar' k; rfl

/-- Evaluation of `minSpacingCoeffL`. -/
@[simp, grind =]
theorem minSpacingCoeffL_apply (N : ℕ) (jStar jStar' : Fin N) (k : ℕ) :
    minSpacingCoeffL N jStar jStar' k = ((minSpacingTruncPoly N jStar jStar' 1).coeff k -
      (minSpacingTruncPoly N jStar jStar' (-1)).coeff k) / 2 := by rfl

/-- Quadratic-in-`δ` coefficient `d_k` of `δ^2 ε^k` in `minSpacingTruncPoly N jStar jStar' δ`. -/
noncomputable def minSpacingCoeffD (N : ℕ) (jStar jStar' : Fin N) (k : ℕ) : ℝ :=
  (minSpacingPolyD N jStar jStar').coeff k

/-- Unapplied definitional equation for `minSpacingCoeffD`. -/
theorem minSpacingCoeffD_def : minSpacingCoeffD = fun N jStar jStar' k ↦
    (minSpacingPolyD N jStar jStar').coeff k := by funext N jStar jStar' k; rfl

/-- Evaluation of `minSpacingCoeffD`. -/
@[simp, grind =]
theorem minSpacingCoeffD_apply (N : ℕ) (jStar jStar' : Fin N) (k : ℕ) :
    minSpacingCoeffD N jStar jStar' k = (minSpacingPolyD N jStar jStar').coeff k := by rfl

/-! ### Subset-Sum Automaton and Polynomial Expansion -/

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simpa only [Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff ℝ k) f s

private lemma fin_val_one {N : ℕ} [NeZero N] (hN : 2 ≤ N) : ((1 : Fin N) : ℕ) = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

/-- Local `2 × 2` matrix step placing `projZeroPoly 1` at `j ∈ S` and `matCPoly` at `j ∉ S`. -/
noncomputable def unitStep (N : ℕ) (S : Finset (Fin N)) (j : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ[X] :=
  if hj : j < N then if (⟨j, hj⟩ : Fin N) ∈ S then projZeroPoly 1 else matCPoly else 1

/-- Definitional equation for `unitStep`. -/
theorem unitStep_def (N : ℕ) (S : Finset (Fin N)) (j : ℕ) :
    unitStep N S j =
      if hj : j < N then if (⟨j, hj⟩ : Fin N) ∈ S then projZeroPoly 1 else matCPoly else 1 := by
  rfl

/-- Trace polynomial over `ℝ[X]` placing `projZeroPoly 1` at `j ∈ S` and `matCPoly` at
`j ∉ S`. -/
noncomputable def unitTracePoly (N : ℕ) (S : Finset (Fin N)) : ℝ[X] :=
  Matrix.trace (transferDescProd (unitStep N S) N)

/-- Definitional equation for `unitTracePoly`. -/
theorem unitTracePoly_def (N : ℕ) (S : Finset (Fin N)) :
    unitTracePoly N S = Matrix.trace (transferDescProd (unitStep N S) N) := by rfl

private def belowFin (N n : ℕ) : Finset (Fin N) := Finset.univ.filter fun x : Fin N ↦ (x : ℕ) < n

private noncomputable abbrev fCos (N : ℕ) (j : Fin N) : ℝ :=
  Real.cos (2 * Real.pi * (j : ℝ) / N)

private lemma coeff_C_mul_X_pow_self (a : ℝ) (n : ℕ) :
    (Polynomial.C a * Polynomial.X ^ n).coeff n = a := by
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]

private lemma transferDescProd_stepAB {N : ℕ} (a b : Fin N → ℝ) :
    ∀ n ≤ N, transferDescProd (fun j ↦ if hj : j < N then
        projZeroPoly (a ⟨j, hj⟩) + Polynomial.C (b ⟨j, hj⟩) • matCPoly else 1) n =
      ∑ S ∈ (belowFin N n).powerset, Polynomial.C ((∏ i ∈ S, a i) *
        (∏ i ∈ belowFin N n \ S, b i)) • transferDescProd (unitStep N S) n := by
  intro n; induction n with
  | zero => intro _; simp [show belowFin N 0 = ∅ from by ext x; simp [belowFin]]
  | succ m ih =>
    intro hmN; have hm_lt : m < N := Nat.lt_of_succ_le hmN; let xm : Fin N := ⟨m, hm_lt⟩
    have hbm : belowFin N (m + 1) = insert xm (belowFin N m) := by
      ext x; simp only [belowFin, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
        true_and, Fin.ext_iff, xm]; omega
    have hnot : xm ∉ belowFin N m := by simp [belowFin, xm]
    rw [hbm, Finset.sum_powerset_insert hnot, transferDescProd_succ, ih (by omega),
      dite_eq_left hm_lt, add_comm (projZeroPoly (a xm)), Matrix.add_mul,
      projZeroPoly_eq_smul (a xm), Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun S hS ↦ ?_
    · have hx : xm ∉ S := fun h ↦ hnot (Finset.mem_powerset.mp hS h)
      rw [Finset.insert_sdiff_of_notMem _ hx, Finset.prod_insert (by simp [hnot]),
        transferDescProd_succ]
      simp only [unitStep, hm_lt, ↓reduceDIte, show (⟨m, hm_lt⟩ : Fin N) = xm from rfl, hx,
        ↓reduceIte, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]; congr 2; ring
    · have hx : xm ∉ S := fun h ↦ hnot (Finset.mem_powerset.mp hS h)
      have hrest : transferDescProd (unitStep N (insert xm S)) m =
          transferDescProd (unitStep N S) m := transferDescProd_congr fun j hj ↦ by
        simp [unitStep, show j < N by omega, show (⟨j, by omega⟩ : Fin N) ≠ xm from
          fun h ↦ Nat.ne_of_lt hj (congrArg Fin.val h)]
      rw [Finset.prod_insert hx, Finset.insert_sdiff_insert,
        Finset.sdiff_insert_of_notMem hnot, transferDescProd_succ, hrest]
      simp only [unitStep, hm_lt, ↓reduceDIte, show (⟨m, hm_lt⟩ : Fin N) = xm from rfl,
        Finset.mem_insert_self, ↓reduceIte, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← map_mul]; congr 2; ring

private lemma trace_stepAB_eq_sum_unitTracePoly {N : ℕ} (a b : Fin N → ℝ) :
    Matrix.trace (transferDescProd (fun j ↦ if hj : j < N then
        projZeroPoly (a ⟨j, hj⟩) + Polynomial.C (b ⟨j, hj⟩) • matCPoly else 1) N) =
      ∑ S : Finset (Fin N),
        Polynomial.C ((∏ i ∈ S, a i) * (∏ i ∈ Sᶜ, b i)) * unitTracePoly N S := by
  rw [transferDescProd_stepAB a b N le_rfl, Matrix.trace_sum,
    show belowFin N N = Finset.univ from by ext x; simp [belowFin], Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [show (Finset.univ : Finset (Fin N)) \ S = Sᶜ from by ext x; simp,
    Matrix.trace_smul, smul_eq_mul, unitTracePoly]

/-- Subset-sum expansion of `minSpacingTruncPoly N jStar jStar' δ`. -/
theorem minSpacingTruncPoly_eq_sum_unitTracePoly (N : ℕ) (jStar jStar' : Fin N) (δ : ℝ) :
    minSpacingTruncPoly N jStar jStar' δ =
      (∑ S : Finset (Fin N), Polynomial.C (∏ i ∈ S,
          if i = jStar ∨ i = jStar' then δ else
            Real.cos (2 * Real.pi * (jStar : ℝ) / N) - Real.cos (2 * Real.pi * (i : ℝ) / N)) *
          unitTracePoly N S) -
        Polynomial.C ((2 : ℝ) ^ (1 - (N : ℤ))) * Polynomial.X ^ N := by
  let a (i : Fin N) : ℝ := if i = jStar ∨ i = jStar' then δ else
    Real.cos (2 * Real.pi * (jStar : ℝ) / N) - Real.cos (2 * Real.pi * (i : ℝ) / N)
  have htr := trace_stepAB_eq_sum_unitTracePoly a (fun _ ↦ 1)
  simp only [Finset.prod_const_one, mul_one, map_one, one_smul] at htr
  rw [minSpacingTruncPoly_def, ← htr]; congr 2
  refine transferDescProd_congr fun j hj ↦ ?_; simp only [hj, ↓reduceDIte, a]; split_ifs <;> rfl

/-- Subset-sum expansion of `minSpacingPolyD N jStar jStar'` when `jStar ≠ jStar'`. -/
theorem minSpacingPolyD_eq_sum_unitTracePoly {N : ℕ} {jStar jStar' : Fin N}
    (hne : jStar ≠ jStar') :
    minSpacingPolyD N jStar jStar' =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ jStar ∈ S ∧ jStar' ∈ S),
        Polynomial.C (∏ i ∈ S.filter (fun i : Fin N ↦ i ≠ jStar ∧ i ≠ jStar'),
          (Real.cos (2 * Real.pi * (jStar : ℝ) / N) - Real.cos (2 * Real.pi * (i : ℝ) / N))) *
          unitTracePoly N S := by
  let u (i : Fin N) :=
    Real.cos (2 * Real.pi * (jStar : ℝ) / N) - Real.cos (2 * Real.pi * (i : ℝ) / N)
  let a (i : Fin N) := if i = jStar ∨ i = jStar' then (1 : ℝ) else u i
  let b (i : Fin N) := if i = jStar ∨ i = jStar' then (0 : ℝ) else 1
  rw [minSpacingPolyD_def, ite_eq_right hne, transferDescProd_congr (G := fun j ↦
      if hj : j < N then projZeroPoly (a ⟨j, hj⟩) + Polynomial.C (b ⟨j, hj⟩) • matCPoly else 1)
      (fun j hj ↦ by simp only [hj, ↓reduceDIte, a, b, u]; split_ifs <;> simp),
    trace_stepAB_eq_sum_unitTracePoly a b, Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ ↦ ?_; by_cases hb : jStar ∈ S ∧ jStar' ∈ S
  · rw [ite_eq_left hb, Finset.prod_eq_one fun i hi ↦ ite_eq_right fun h ↦
        (Finset.mem_compl.mp hi) (h.elim (· ▸ hb.1) (· ▸ hb.2)), mul_one]
    congr 2; rw [Finset.prod_filter]; refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [a]; split_ifs with h1 h2 <;> first | rfl | exfalso; tauto
  · obtain ⟨x, hxSc, hx⟩ : ∃ x ∈ Sᶜ, x = jStar ∨ x = jStar' := by
      by_cases h1 : jStar ∈ S
      · exact ⟨jStar', Finset.mem_compl.mpr fun h2 ↦ hb ⟨h1, h2⟩, Or.inr rfl⟩
      · exact ⟨jStar, Finset.mem_compl.mpr h1, Or.inl rfl⟩
    rw [ite_eq_right hb, Finset.prod_eq_zero hxSc (ite_eq_left (α := ℝ) hx),
      mul_zero, map_zero, zero_mul]

private lemma coeff_minSpacingTruncPoly_eq_add_delta (N : ℕ) (jStar jStar' : Fin N) (δ : ℝ)
    (k : ℕ) : (minSpacingTruncPoly N jStar jStar' δ).coeff k =
      minSpacingCoeffC N jStar jStar' k + δ * minSpacingCoeffL N jStar jStar' k +
        δ ^ 2 * minSpacingCoeffD N jStar jStar' k := by
  let u (i : Fin N) :=
    Real.cos (2 * Real.pi * (jStar : ℝ) / N) - Real.cos (2 * Real.pi * (i : ℝ) / N)
  let P (S : Finset (Fin N)) := S.filter fun i ↦ i = jStar ∨ i = jStar'
  let p (S : Finset (Fin N)) := ∏ i ∈ S.filter fun i ↦ ¬(i = jStar ∨ i = jStar'), u i
  have hP_le (S : Finset (Fin N)) : (P S).card ≤ 2 :=
    (Finset.card_le_card fun i hi ↦ by
      simpa [P] using (Finset.mem_filter.mp hi).2).trans Finset.card_le_two
  have hP_two (S : Finset (Fin N)) :
      (P S).card = 2 ↔ jStar ≠ jStar' ∧ jStar ∈ S ∧ jStar' ∈ S := by
    refine ⟨fun hc ↦ ?_, fun ⟨hne, h1, h2⟩ ↦ le_antisymm (hP_le S)
      ((Finset.card_pair hne).symm.le.trans (Finset.card_le_card fun i hi ↦ ?_))⟩
    · obtain ⟨x, y, hxy, hPxy⟩ := Finset.card_eq_two.mp hc
      have hx := Finset.mem_filter.mp (hPxy ▸ Finset.mem_insert_self x {y})
      have hy := Finset.mem_filter.mp
        (hPxy ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
      rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
      exacts [absurd rfl hxy, ⟨hxy, hx.1, hy.1⟩, ⟨hxy.symm, hy.1, hx.1⟩, absurd rfl hxy]
    · rcases Finset.mem_insert.mp hi with rfl | h
      · exact Finset.mem_filter.mpr ⟨h1, Or.inl rfl⟩
      · obtain rfl := Finset.mem_singleton.mp h; exact Finset.mem_filter.mpr ⟨h2, Or.inr rfl⟩
  have hprod (S : Finset (Fin N)) (x : ℝ) :
      (∏ i ∈ S, if i = jStar ∨ i = jStar' then x else u i) =
        (if (P S).card = 0 then p S else 0) + x * (if (P S).card = 1 then p S else 0) +
          x ^ 2 * (if (P S).card = 2 then p S else 0) := by
    have hsplit := (Finset.prod_filter_mul_prod_filter_not S (fun i ↦ i = jStar ∨ i = jStar')
      (fun i ↦ if i = jStar ∨ i = jStar' then x else u i)).symm
    rw [Finset.prod_congr rfl (fun i hi ↦ ite_eq_left (Finset.mem_filter.mp hi).2),
      Finset.prod_const, Finset.prod_congr rfl (fun i hi ↦
        ite_eq_right (Finset.mem_filter.mp hi).2)] at hsplit
    have hnc := hP_le S; interval_cases (P S).card <;> simp [hsplit, p]
  let cSum (r : ℕ) : ℝ :=
    ∑ S : Finset (Fin N), (if (P S).card = r then p S else 0) * (unitTracePoly N S).coeff k
  have hc (x : ℝ) : (minSpacingTruncPoly N jStar jStar' x).coeff k = cSum 0 + x * cSum 1 +
      x ^ 2 * cSum 2 - (Polynomial.C ((2 : ℝ) ^ (1 - (N : ℤ))) * Polynomial.X ^ N).coeff k := by
    rw [minSpacingTruncPoly_eq_sum_unitTracePoly, Polynomial.coeff_sub, coeff_finset_sum]
    simp only [Polynomial.coeff_C_mul, cSum]
    rw [Finset.sum_congr rfl (fun S _ ↦ by
      rw [show (∏ i ∈ S, if i = jStar ∨ i = jStar' then x else u i) = _ from hprod S x,
        add_mul, add_mul, mul_assoc, mul_assoc]),
      Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hD : cSum 2 = minSpacingCoeffD N jStar jStar' k := by
    rw [minSpacingCoeffD_apply]; by_cases hne : jStar = jStar'
    · subst hne; simp [cSum, minSpacingPolyD_def, hP_two]
    · rw [minSpacingPolyD_eq_sum_unitTracePoly hne, coeff_finset_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ ↦ ?_; rw [Polynomial.coeff_C_mul]
      by_cases hb : jStar ∈ S ∧ jStar' ∈ S
      · rw [ite_eq_left hb, ite_eq_left ((hP_two S).mpr ⟨hne, hb⟩)]; simp [p, not_or, u]
      · rw [ite_eq_right hb, ite_eq_right (fun h ↦ hb ((hP_two S).mp h).2), zero_mul]
  rw [hc δ, hD, minSpacingCoeffC_apply, minSpacingCoeffL_apply, hc 0, hc 1, hc (-1)]; ring

private lemma transferDescProd_succ_right {R : Type*} [CommRing R]
    (F : ℕ → Matrix (Fin 2) (Fin 2) R) (m : ℕ) :
    transferDescProd F (m + 1) = transferDescProd (fun j ↦ F (j + 1)) m * F 0 := by
  induction m with | zero => simp | succ l ih =>
    rw [transferDescProd_succ, ih, ← Matrix.mul_assoc,
      ← transferDescProd_succ (fun j ↦ F (j + 1)) l]

private lemma trace_transferDescProd_shift_one {N : ℕ} [NeZero N]
    (g : Fin N → Matrix (Fin 2) (Fin 2) ℝ[X]) :
    Matrix.trace (transferDescProd (fun j ↦ if hj : j < N then g ⟨j, hj⟩ else 1) N) =
      Matrix.trace (transferDescProd (fun j ↦ if hj : j < N then g (⟨j, hj⟩ + 1) else 1) N) := by
  have hNpos : 0 < N := NeZero.pos N
  by_cases hN1 : N = 1
  · subst hN1; congr 1; exact transferDescProd_congr fun j hj ↦ by
      simp only [hj, ↓reduceDIte]; exact congrArg g (Subsingleton.elim _ _)
  · set M : ℕ := N - 1; have hNM : N = M + 1 := by omega
    have hstep (f : ℕ → Matrix (Fin 2) (Fin 2) ℝ[X]) :
        transferDescProd f N = transferDescProd f (M + 1) := by rw [← hNM]
    rw [hstep, hstep, transferDescProd_succ_right, Matrix.trace_mul_comm, transferDescProd_succ]
    have h1val := fin_val_one (N := N) (by omega); have hMlt : M < N := by omega
    have hM1 : (⟨M, hMlt⟩ : Fin N) + 1 = ⟨0, hNpos⟩ :=
      Fin.ext (by rw [Fin.val_add, h1val]; dsimp; rw [← hNM, Nat.mod_self])
    have hrest : transferDescProd (fun j ↦ if hj : j + 1 < N then g ⟨j + 1, hj⟩ else 1) M =
        transferDescProd (fun j ↦ if hj : j < N then g (⟨j, hj⟩ + 1) else 1) M :=
      transferDescProd_congr fun j hj ↦ by
        have hjeq : (⟨j + 1, by omega⟩ : Fin N) = ⟨j, by omega⟩ + 1 :=
          Fin.ext (by rw [Fin.val_add, h1val]; exact (Nat.mod_eq_of_lt (by omega)).symm)
        simp only [show j + 1 < N by omega, show j < N by omega, ↓reduceDIte, hjeq]
    simp only [hMlt, hNpos, ↓reduceDIte, hM1, hrest]

/-- Cyclic shift invariance of `unitTracePoly N S`. -/
theorem unitTracePoly_shift {N : ℕ} [NeZero N] (S : Finset (Fin N)) (s₀ : Fin N) :
    unitTracePoly N S = unitTracePoly N (Finset.univ.filter fun x : Fin N ↦ x + s₀ ∈ S) := by
  have hmod (r : ℕ) : ((r • (1 : Fin N) : Fin N) : ℕ) = r % N := by
    induction r with
    | zero => simp
    | succ m ih => rw [succ_nsmul, Fin.val_add, ih, Fin.val_one', ← Nat.add_mod]
  have hnsmul : (s₀ : ℕ) • (1 : Fin N) = s₀ :=
    Fin.ext ((hmod s₀).trans (Nat.mod_eq_of_lt s₀.isLt))
  have hsh (r : ℕ) : Matrix.trace (transferDescProd (fun j ↦ if hj : j < N then
        (if ⟨j, hj⟩ ∈ S then projZeroPoly 1 else matCPoly) else 1) N) =
      Matrix.trace (transferDescProd (fun j ↦ if hj : j < N then
        (if ⟨j, hj⟩ + r • (1 : Fin N) ∈ S then projZeroPoly 1 else matCPoly) else 1) N) := by
    induction r with
    | zero => simp
    | succ m ih =>
      rw [ih, trace_transferDescProd_shift_one
        (fun x : Fin N ↦ if x + m • (1 : Fin N) ∈ S then projZeroPoly 1 else matCPoly)]
      congr 1; refine transferDescProd_congr fun j hj ↦ ?_
      simp only [hj, ↓reduceDIte, succ_nsmul, add_assoc, add_comm (1 : Fin N)]
  rw [unitTracePoly, unitTracePoly]
  refine (congrArg Matrix.trace (transferDescProd_congr fun j hj ↦ ?_)).trans
    ((hsh (s₀ : ℕ)).trans (congrArg Matrix.trace (transferDescProd_congr fun j hj ↦ ?_))) <;>
    simp [unitStep, hj, hnsmul]

/-- Cardinality preservation of `S` under cyclic shift by `s₀`. -/
theorem card_shift_filter {N : ℕ} [NeZero N] (S : Finset (Fin N)) (s₀ : Fin N) :
    (Finset.univ.filter fun x : Fin N ↦ x + s₀ ∈ S).card = S.card :=
  Finset.card_bij (fun x _ ↦ x + s₀) (fun _ hx ↦ (Finset.mem_filter.mp hx).2)
    (fun _ _ _ _ h ↦ add_right_cancel h) fun y hy ↦
      ⟨y - s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [sub_add_cancel]⟩,
        sub_add_cancel y s₀⟩

/-- Number of indices `x < n` outside `S`. -/
def countC {N : ℕ} (S : Finset (Fin N)) (n : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin N ↦ (x : ℕ) < n ∧ x ∉ S).card

/-- Definitional equation for `countC`. -/
theorem countC_def {N : ℕ} (S : Finset (Fin N)) (n : ℕ) :
    countC S n = (Finset.univ.filter fun x : Fin N ↦ (x : ℕ) < n ∧ x ∉ S).card := by rfl

/-- Step recurrence for `countC S (n + 1)`. -/
theorem countC_succ {N : ℕ} (S : Finset (Fin N)) {n : ℕ} (hn : n < N) :
    countC S (n + 1) = countC S n + if (⟨n, hn⟩ : Fin N) ∈ S then 0 else 1 := by
  let xn : Fin N := ⟨n, hn⟩
  have hlt (x : Fin N) : (x : ℕ) < n + 1 ↔ (x : ℕ) < n ∨ x = xn := by
    rw [Nat.lt_succ_iff_lt_or_eq, Fin.ext_iff]
  by_cases hmem : xn ∈ S
  · rw [countC, countC, ite_eq_left hmem, add_zero]; congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlt]
    exact ⟨fun ⟨h, hx⟩ ↦ ⟨h.elim id (fun e ↦ absurd (e ▸ hmem) hx), hx⟩,
      fun ⟨h, hx⟩ ↦ ⟨Or.inl h, hx⟩⟩
  · rw [countC, countC, ite_eq_right hmem, ← Finset.card_insert_of_notMem (by simp [xn, hmem] :
      xn ∉ Finset.univ.filter fun x : Fin N ↦ (x : ℕ) < n ∧ x ∉ S)]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hlt]
    exact ⟨fun ⟨h, hx⟩ ↦ h.elim (fun e ↦ Or.inr ⟨e, hx⟩) Or.inl,
      fun h ↦ h.elim (fun e ↦ ⟨Or.inr e, e ▸ hmem⟩) fun ⟨e, hx⟩ ↦ ⟨Or.inl e, hx⟩⟩

private lemma matCPoly_mul_self : matCPoly * matCPoly =
    (Polynomial.C (-1 / 4 : ℝ) * Polynomial.X ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ[X]) := by
  ext a b n; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply] <;> split_ifs <;> ring

private lemma transferDescProd_unitStep_of_zero_mem {N : ℕ} [NeZero N] {S : Finset (Fin N)}
    (h0 : (0 : Fin N) ∈ S) : ∀ n, 1 ≤ n → n ≤ N → transferDescProd (unitStep N S) n =
      if ∀ i ∈ S, (i : ℕ) < n → Even (countC S (i : ℕ)) then
        (Polynomial.C ((-1 / 4 : ℝ) ^ (countC S n / 2)) * Polynomial.X ^ (2 * (countC S n / 2))) •
          (if Even (countC S n) then projZeroPoly 1 else matCPoly * projZeroPoly 1) else 0 := by
  intro n hn1; induction n with
  | zero => omega
  | succ m ih =>
    intro hmN; by_cases hm0 : m = 0
    · subst hm0; have h0N : 0 < N := NeZero.pos N
      have hc1 : countC S 1 = 0 := Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun x _ h ↦ h.2 ((Fin.ext (Nat.lt_one_iff.mp h.1) : x = 0) ▸ h0))
      rw [transferDescProd_succ, transferDescProd_zero, Matrix.mul_one,
        ite_eq_left fun i _ hi1 ↦ by simp [show (i : ℕ) = 0 by omega, countC], hc1]
      simp [unitStep, h0N, h0]
    · have hm_lt : m < N := by omega
      rw [transferDescProd_succ, ih (by omega) (by omega)]
      let xm : Fin N := ⟨m, hm_lt⟩; simp only [unitStep, hm_lt, ↓reduceDIte]
      change (if xm ∈ S then projZeroPoly 1 else matCPoly) * _ = _
      by_cases hprev : ∀ i ∈ S, (i : ℕ) < m → Even (countC S (i : ℕ))
      · rw [ite_eq_left hprev]; set c := countC S m
        by_cases hxm : xm ∈ S
        · rw [ite_eq_left hxm]; by_cases hevc : Even c
          · have hnext : ∀ i ∈ S, (i : ℕ) < m + 1 → Even (countC S (i : ℕ)) := fun i hi hilt ↦
              (Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hilt)).elim (· ▸ hevc) (hprev i hi)
            rw [ite_eq_left hevc, ite_eq_left hnext, countC_succ S hm_lt, ite_eq_left hxm,
              add_zero, ite_eq_left hevc, Matrix.mul_smul,
              show projZeroPoly 1 * projZeroPoly 1 = projZeroPoly 1 by
                ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply]]
          · rw [ite_eq_right hevc, ite_eq_right fun h ↦ hevc (h xm hxm (Nat.lt_succ_self m)),
              Matrix.mul_smul, show projZeroPoly 1 * (matCPoly * projZeroPoly 1) = 0 by
                ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply], smul_zero]
        · have hnext : ∀ i ∈ S, (i : ℕ) < m + 1 → Even (countC S (i : ℕ)) := fun i hi hilt ↦
            (Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hilt)).elim
              (fun h ↦ absurd ((Fin.ext h : i = xm) ▸ hi) hxm) (hprev i hi)
          rw [ite_eq_right hxm, ite_eq_left hnext, countC_succ S hm_lt, ite_eq_right hxm]
          rcases Nat.even_or_odd c with ⟨q, hq⟩ | ⟨q, _⟩
          · rw [ite_eq_left ⟨q, hq⟩, ite_eq_right (by rw [Nat.even_iff]; omega),
              show (c + 1) / 2 = c / 2 by omega, Matrix.mul_smul]
          · rw [ite_eq_right (by rw [Nat.even_iff]; omega), ite_eq_left ⟨q + 1, by omega⟩,
              show (c + 1) / 2 = c / 2 + 1 by omega, Matrix.mul_smul, ← Matrix.mul_assoc,
              matCPoly_mul_self, Matrix.smul_mul, Matrix.one_mul, smul_smul,
              pow_succ (-1 / 4 : ℝ), show 2 * (c / 2 + 1) = 2 * (c / 2) + 2 by omega,
              pow_add Polynomial.X, map_mul]
            congr 1; ring
      · rw [ite_eq_right hprev, Matrix.mul_zero,
          ite_eq_right fun h ↦ hprev fun i hi hilt ↦ h i hi (Nat.lt_succ_of_lt hilt)]

/-- Exact monomial formula for `unitTracePoly N S` when `(0 : Fin N) ∈ S`. -/
theorem unitTracePoly_of_zero_mem {N : ℕ} [NeZero N] {S : Finset (Fin N)}
    (h0 : (0 : Fin N) ∈ S) : unitTracePoly N S =
      if (∀ i ∈ S, Even (countC S (i : ℕ))) ∧ Even (N - S.card) then
        Polynomial.C ((-1 / 4 : ℝ) ^ ((N - S.card) / 2)) * Polynomial.X ^ (N - S.card)
      else 0 := by
  have hcs : countC S N = N - S.card := by
    rw [countC, show (Finset.univ.filter fun x : Fin N ↦ (x : ℕ) < N ∧ x ∉ S) = Sᶜ from
      by ext x; simp, Finset.card_compl, Fintype.card_fin]
  rw [unitTracePoly, transferDescProd_unitStep_of_zero_mem h0 N (NeZero.pos N) le_rfl, hcs]
  by_cases hall : ∀ i ∈ S, Even (countC S (i : ℕ))
  · rw [ite_eq_left (fun i hi _ ↦ hall i hi)]
    by_cases hEvS : Even (N - S.card)
    · obtain ⟨q, hq⟩ := hEvS
      rw [ite_eq_left ⟨q, hq⟩, ite_eq_left ⟨hall, ⟨q, hq⟩⟩, Matrix.trace_smul,
        show Matrix.trace (projZeroPoly 1) = 1 by rw [Matrix.trace, Fin.sum_univ_two]; simp,
        smul_eq_mul, mul_one, show 2 * ((N - S.card) / 2) = N - S.card by omega]
    · rw [ite_eq_right hEvS, ite_eq_right (fun h ↦ hEvS h.2), Matrix.trace_smul,
        show Matrix.trace (matCPoly * projZeroPoly 1) = 0 by
          rw [Matrix.trace, Fin.sum_univ_two]; simp [Matrix.mul_apply], smul_zero]
  · rw [ite_eq_right (fun h ↦ hall fun i hi ↦ h i hi i.isLt), ite_eq_right (fun h ↦ hall h.1),
      Matrix.trace_zero]

/-- Closed-form evaluation of `unitTracePoly N ∅`. -/
theorem unitTracePoly_empty (N : ℕ) : unitTracePoly N ∅ =
    if Even N then Polynomial.C (2 * (-1 / 4 : ℝ) ^ (N / 2)) * Polynomial.X ^ N else 0 := by
  have hpe (q : ℕ) : matCPoly ^ (2 * q) = (Polynomial.C ((-1 / 4 : ℝ) ^ q) *
      Polynomial.X ^ (2 * q)) • (1 : Matrix (Fin 2) (Fin 2) ℝ[X]) := by
    induction q with | zero => simp | succ m ih =>
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_add, ih, sq, matCPoly_mul_self,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        pow_succ (-1 / 4 : ℝ), pow_add Polynomial.X, map_mul]
      congr 1; ring
  have hpow : transferDescProd (unitStep N ∅) N = matCPoly ^ N := by
    have hc (n : ℕ) : transferDescProd (fun _ ↦ matCPoly) n = matCPoly ^ n := by
      induction n with | zero => simp | succ l ih => rw [transferDescProd_succ, ih, pow_succ']
    rw [← hc N]; exact transferDescProd_congr fun j hj ↦ by simp [unitStep, hj]
  rw [unitTracePoly, hpow]; split_ifs with hEven
  · obtain ⟨q, hq⟩ := hEven
    rw [show N / 2 = q by omega, show N = 2 * q by omega, hpe q, Matrix.trace_smul,
      Matrix.trace_one, Fintype.card_fin]
    simp only [smul_eq_mul, Nat.cast_ofNat, map_mul, map_ofNat]; ring
  · obtain ⟨q, rfl⟩ := Nat.not_even_iff_odd.mp hEven
    rw [pow_succ, hpe q, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
      show Matrix.trace matCPoly = 0 by rw [Matrix.trace, Fin.sum_univ_two]; simp, smul_zero]

/-- Vanishing of `(unitTracePoly N S).coeff k` when `N - S.card ≠ k` or `Odd k`. -/
theorem coeff_unitTracePoly_eq_zero {N : ℕ} [NeZero N] (S : Finset (Fin N)) {k : ℕ}
    (hk : N - S.card ≠ k ∨ Odd k) : (unitTracePoly N S).coeff k = 0 := by
  have hterm : unitTracePoly N S = 0 ∨ (Even (N - S.card) ∧
      ∃ α : ℝ, unitTracePoly N S = Polynomial.C α * Polynomial.X ^ (N - S.card)) := by
    by_cases hS : S = ∅
    · subst hS; rw [unitTracePoly_empty]
      split_ifs with hev <;> [exact Or.inr ⟨by simpa using hev, _, rfl⟩; exact Or.inl rfl]
    · obtain ⟨s₀, hs₀⟩ := Finset.nonempty_iff_ne_empty.mpr hS
      have h0 : (0 : Fin N) ∈ Finset.univ.filter fun x : Fin N ↦ x + s₀ ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ 0, by simpa using hs₀⟩
      rw [unitTracePoly_shift S s₀, unitTracePoly_of_zero_mem h0, card_shift_filter]
      split_ifs with hc <;> [exact Or.inr ⟨hc.2, _, rfl⟩; exact Or.inl rfl]
  rcases hterm with h0 | ⟨hev, α, hform⟩
  · rw [h0, Polynomial.coeff_zero]
  · rw [hform, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    simp [hk.elim (fun h ↦ h.symm) fun ho heq ↦ absurd (heq ▸ hev) (Nat.not_even_iff_odd.mpr ho)]

/-- Coefficient formula for `minSpacingTruncPoly N jStar jStar' δ` at degree `k ≠ N`. -/
theorem coeff_minSpacingTruncPoly_of_ne {N : ℕ} (jStar jStar' : Fin N)
    (δ : ℝ) {k : ℕ} (hk : k ≠ N) : (minSpacingTruncPoly N jStar jStar' δ).coeff k =
      ∑ S : Finset (Fin N), (∏ i ∈ S,
        if i = jStar ∨ i = jStar' then δ else
          Real.cos (2 * Real.pi * (jStar : ℝ) / N) - Real.cos (2 * Real.pi * (i : ℝ) / N)) *
        (unitTracePoly N S).coeff k := by
  rw [minSpacingTruncPoly_eq_sum_unitTracePoly, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow, ite_eq_right hk, mul_zero, sub_zero, coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul]

/-- The natural degree of `minSpacingTruncPoly N jStar jStar' δ` is at most `N`. -/
theorem natDegree_minSpacingTruncPoly_le (N : ℕ) (jStar jStar' : Fin N) (δ : ℝ) :
    (minSpacingTruncPoly N jStar jStar' δ).natDegree ≤ N := by
  have : NeZero N := ⟨Nat.ne_zero_of_lt jStar.isLt⟩
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro n hn
  rw [coeff_minSpacingTruncPoly_of_ne jStar jStar' δ (by omega)]
  exact Finset.sum_eq_zero fun S _ ↦ by
    rw [coeff_unitTracePoly_eq_zero S (Or.inl (by omega)), mul_zero]

/-- For every `δ, ε : ℝ`, `(minSpacingTruncPoly N jStar jStar' δ).eval ε` expands as
`∑_{k=0}^N (c_k ε^k + δ l_k ε^k + δ^2 d_k ε^k)`. -/
theorem eval_minSpacingTruncPoly_eq_sum (N : ℕ) (jStar jStar' : Fin N) (δ ε : ℝ) :
    (minSpacingTruncPoly N jStar jStar' δ).eval ε =
      ∑ k ∈ Finset.range (N + 1), (minSpacingCoeffC N jStar jStar' k * ε ^ k +
        δ * minSpacingCoeffL N jStar jStar' k * ε ^ k +
        δ ^ 2 * minSpacingCoeffD N jStar jStar' k * ε ^ k) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
    (natDegree_minSpacingTruncPoly_le N jStar jStar' δ))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [coeff_minSpacingTruncPoly_eq_add_delta]; ring

/-- For every odd exponent `k < N`, both `minSpacingCoeffC N jStar jStar' k` and
`minSpacingCoeffD N jStar jStar' k` vanish. -/
theorem minSpacingCoeff_odd_eq_zero (N : ℕ) (jStar jStar' : Fin N) {k : ℕ}
    (hk : Odd k) (hlt : k < N) :
    minSpacingCoeffC N jStar jStar' k = 0 ∧ minSpacingCoeffD N jStar jStar' k = 0 := by
  have : NeZero N := ⟨Nat.ne_zero_of_lt jStar.isLt⟩; constructor
  · rw [minSpacingCoeffC_apply, coeff_minSpacingTruncPoly_of_ne jStar jStar' 0 (by omega)]
    exact Finset.sum_eq_zero fun S _ ↦ by
      rw [coeff_unitTracePoly_eq_zero S (Or.inr hk), mul_zero]
  · rw [minSpacingCoeffD_apply]; by_cases heq : jStar = jStar'
    · simp [minSpacingPolyD_def, heq]
    · rw [minSpacingPolyD_eq_sum_unitTracePoly heq, coeff_finset_sum]
      exact Finset.sum_eq_zero fun S _ ↦ by
        rw [Polynomial.coeff_C_mul, coeff_unitTracePoly_eq_zero S (Or.inr hk), mul_zero]

end Papers.arxiv_2507_11696

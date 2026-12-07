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

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2507_11696.Symmetries
public import Papers.arxiv_2507_11696.TransferMatrix

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Eigenvalue Multiplicity Bounds, Distinctness, and Generalized Potentials

This module formalizes Appendices A.6 (`ap:degen`) and A.7 (`ap:other`) of Quillen, Skerrett,
Sowinski, and Miakhel (arXiv:2507.11696v2): simple spectrum of Hermitian tridiagonal matrices
with nonzero subdiagonal, the Cauchy interlacing multiplicity bound `≤ 2` and multiplicity-`2`
eigenvalue inheritance for the quantized shifted Harper operator `ĥ(a, b, ε)`, Molinari's
Rolle/intermediate-value real-root separation theorem, strict distinctness and non-crossing of
the eigenvalues of `ĥ(a, b, ε)` whenever `b` is not an integer multiple of `π / N`, and the
extension of spectral shift, distinctness, parity-reflection, and commutator symmetries to
generalized Harper operators `k̂(a, b, ε) = a cos(p̂ - b) + ε V(Ẑ, Ẑ†)` with polynomial clock
potentials. All proofs use only standard Lean axioms.

## Main declarations

- `eigenvaluesInc_injective_of_isHermitian_tridiagonal`: any Hermitian tridiagonal matrix with
  nonzero subdiagonal entries has strictly simple eigenvalues.
- `harperPrincipalSubmatrix`, `harperFourierPrincipalSubmatrix`,
  `eigenvaluesInc_harperPrincipalSubmatrix_injective`,
  `eigenvaluesInc_harperFourierPrincipalSubmatrix_injective`,
  `interlaces_harperPrincipalSubmatrix`, `card_eigenvaluesInc_harperOp_eq_le_two`,
  `card_eigenvaluesInc_harperOp_eq_le_two_of_mul_ne_zero`,
  `exists_harperPrincipalSubmatrix_eigenvalue_of_card_two`: principal `(N - 1) × (N - 1)`
  submatrices of `ĥ(a, b, ε)`, Cauchy interlacing, multiplicity bound `≤ 2`, and inheritance
  of multiplicity-`2` eigenvalues.
- `nodup_roots_sub_C_and_card_eq_of_roots_pm_two`: Rolle and intermediate-value real-root
  separation for monic real polynomials with `n` real roots at `±2`.
- `eigenvaluesInc_harperOp_injective`, `eigenvaluesInc_harperOp_injective_of_a_ne_zero`,
  `eigenvaluesInc_harperOp_strictMono`, `eigenvaluesInc_harperOp_strictMono_of_mem_Ioo`,
  `minEigGap_harperOp_pos`, `rotorEigenvalue_injective`: distinctness of eigenvalues,
  non-crossing on open intervals `(k π / N, (k + 1) π / N)`, positive minimum spacing, and
  free-rotor non-degeneracy when `b` is not a multiple of `π / N`.
- `clockPolyPotential`, `trigPolyPotential`, `genHarperOp`,
  `exists_clockPolyPotential_eq_trigPolyPotential`, `isHermitian_trigPolyPotential`,
  `exists_real_diagonal_of_isHermitian_clockPolyPotential`, `isHermitian_genHarperOp`,
  `spectrum_real_genHarperOp_two_pi_mul_div`, `spectrum_real_genHarperOp_add_two_pi_mul_div`,
  `eigenvaluesInc_genHarperOp_injective`, `spectrum_real_genHarperOp_neg_b`,
  `spectrum_real_genHarperOp_add_two_pi_div_eq_and_neg`,
  `spectrum_real_genHarperOp_odd_pi_div_add`,
  `commute_parityOp_mul_conjTranspose_clockOp_genHarperOp_pi_div`,
  `commute_parityOp_mul_clockOp_zpow_even_genHarperOp`,
  `commute_parityOp_mul_clockOp_zpow_odd_genHarperOp`: generalized polynomial potentials
  `V(Ẑ, Ẑ†)` and their spectral and commutator symmetries.

## Source correspondence

- Appendix A.6 (`ap:degen`): Cauchy interlacing multiplicity bound `≤ 2`, inheritance of
  multiplicity-`2` eigenvalues by the `(N - 1) × (N - 1)` principal submatrix, `th:distinct`,
  free-rotor consistency at `ε = 0`, and non-crossing on `(k π / N, (k + 1) π / N)`.
- Appendix A.7 (`ap:other`): `eqn:khat`, trigonometric polynomial potentials in
  `cos φ̂` and `sin φ̂`, and extensions of `th:A1`, `th:h0r`, `th:distinct`, `th:bmb`, `th:A6`,
  `th:hhalf`, `th:PZ_com`, `th:sym1`, and `th:sym2` to `k̂(a, b, ε)`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Matrix InnerProductSpace Polynomial

namespace Papers.arxiv_2507_11696

/-! ### Tridiagonal Simple Spectrum and Cauchy Interlacing Multiplicity Bounds -/

private lemma eq_zero_of_mulVec_eq_smul_of_tridiagonal {m : ℕ}
    {B : Matrix (Fin m) (Fin m) ℂ} (hB : B.IsHermitian)
    (hzero : ∀ i j : Fin m, (i : ℕ) + 1 < (j : ℕ) → B i j = 0)
    (hsub : ∀ j : Fin m, (hj : (j : ℕ) + 1 < m) → B ⟨(j : ℕ) + 1, hj⟩ j ≠ 0)
    {μ : ℂ} {v : Fin m → ℂ} (hv : B *ᵥ v = μ • v) (hm : 0 < m)
    (hv0 : v ⟨0, hm⟩ = 0) : v = 0 := by
  have hcoord : ∀ k : ℕ, (hk : k < m) → v ⟨k, hk⟩ = 0 := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk; cases k with
      | zero => exact hv0
      | succ j =>
        let j' : Fin m := ⟨j, by omega⟩; let j1 : Fin m := ⟨j + 1, hk⟩
        have hvj : v j' = 0 := ih j (Nat.lt_succ_self j) (by omega)
        have hrow := congrFun hv j'
        rw [Pi.smul_apply, smul_eq_mul, hvj, mul_zero, Matrix.mulVec, dotProduct] at hrow
        have hsum : ∑ r : Fin m, B j' r * v r = B j' j1 * v j1 := by
          refine Finset.sum_eq_single j1 ?_ (fun h ↦ absurd (Finset.mem_univ j1) h)
          intro r _ hr
          by_cases hle : (r : ℕ) ≤ j
          · rw [ih (r : ℕ) (by omega) r.isLt, mul_zero]
          · have hne : (r : ℕ) ≠ j + 1 := fun hval ↦ hr (Fin.ext hval)
            have hgt : j + 1 < (r : ℕ) := by omega
            rw [hzero j' r hgt, zero_mul]
        rw [hsum] at hrow
        have hher : B j' j1 = star (B j1 j') := by
          simpa only [Matrix.conjTranspose_apply] using (congrFun (congrFun hB.eq j') j1).symm
        exact (mul_eq_zero.mp hrow).resolve_left (hher ▸ star_ne_zero.mpr (hsub j' hk))
  ext i; exact hcoord (i : ℕ) i.isLt

/-- Every Hermitian `m × m` complex matrix `B` that vanishes strictly above the first
superdiagonal (hence also strictly below the first subdiagonal) and has nonzero subdiagonal
entries has strictly distinct ascending eigenvalues. -/
theorem eigenvaluesInc_injective_of_isHermitian_tridiagonal {m : ℕ}
    {B : Matrix (Fin m) (Fin m) ℂ} (hB : B.IsHermitian)
    (hzero : ∀ i j : Fin m, (i : ℕ) + 1 < (j : ℕ) → B i j = 0)
    (hsub : ∀ j : Fin m, (hj : (j : ℕ) + 1 < m) → B ⟨(j : ℕ) + 1, hj⟩ j ≠ 0) :
    Function.Injective hB.eigenvaluesInc := by
  intro i₁ i₂ heq; by_contra hne
  have hm : 0 < m := by simpa only [Fintype.card_fin] using Fin.pos i₁
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin m)))
  let k₁ : Fin m := e i₁.rev; let k₂ : Fin m := e i₂.rev
  have hk_ne : k₁ ≠ k₂ := fun hk ↦ hne (Fin.rev_injective (e.injective hk))
  have heig₁ : hB.eigenvalues k₁ = hB.eigenvaluesInc i₁ :=
    (Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hB i₁.rev).trans
      (Matrix.IsHermitian.eigenvaluesInc_def hB i₁).symm
  have heig₂ : hB.eigenvalues k₂ = hB.eigenvaluesInc i₂ :=
    (Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hB i₂.rev).trans
      (Matrix.IsHermitian.eigenvaluesInc_def hB i₂).symm
  set μ : ℂ := (hB.eigenvalues k₁ : ℂ)
  let u : EuclideanSpace ℂ (Fin m) := hB.eigenvectorBasis k₁
  let w : EuclideanSpace ℂ (Fin m) := hB.eigenvectorBasis k₂
  have hu : B *ᵥ u.ofLp = μ • u.ofLp := by
    ext r; simpa only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, u, μ] using
      congrFun (hB.mulVec_eigenvectorBasis k₁) r
  have hw : B *ᵥ w.ofLp = μ • w.ofLp := by
    have h := hB.mulVec_eigenvectorBasis k₂; rw [heig₂, ← heq, ← heig₁] at h
    ext r; simpa only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, w, μ] using congrFun h r
  let z₀ : Fin m := ⟨0, hm⟩
  let v : EuclideanSpace ℂ (Fin m) := w.ofLp z₀ • u - u.ofLp z₀ • w
  have hv_mul : B *ᵥ v.ofLp = μ • v.ofLp := by
    change B *ᵥ (w.ofLp z₀ • u.ofLp - u.ofLp z₀ • w.ofLp) =
      μ • (w.ofLp z₀ • u.ofLp - u.ofLp z₀ • w.ofLp)
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hu, hw,
      smul_comm (w.ofLp z₀) μ, smul_comm (u.ofLp z₀) μ, smul_sub]
  have hv0 : v.ofLp z₀ = 0 := by change w.ofLp z₀ * u.ofLp z₀ - u.ofLp z₀ * w.ofLp z₀ = 0; ring
  have hv_lp : v = 0 := by
    ext r
    exact congrFun (eq_zero_of_mulVec_eq_smul_of_tridiagonal hB hzero hsub hv_mul hm hv0) r
  have horth := hB.eigenvectorBasis.orthonormal
  have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, horth.1 k₁]; norm_num
  have hwz₀ : w.ofLp z₀ = 0 := by
    have hinner : ⟪u, v⟫_ℂ = 0 := by rw [hv_lp, inner_zero_right]
    dsimp only [v] at hinner
    rwa [inner_sub_right, inner_smul_right, inner_smul_right, huu, horth.2 hk_ne, mul_one,
      mul_zero, sub_zero] at hinner
  have hw_lp : w = 0 := by
    ext r
    exact congrFun (eq_zero_of_mulVec_eq_smul_of_tridiagonal hB hzero hsub hw hm hwz₀) r
  have hwnorm : ‖w‖ = 1 := horth.1 k₂
  rw [hw_lp, norm_zero] at hwnorm; norm_num at hwnorm

private def tailIndexEmb (N : ℕ) : Fin (N - 1) ↪ Fin N :=
  ⟨fun i : Fin (N - 1) ↦ ⟨(i : ℕ) + 1, by omega⟩,
    fun i j h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩

/-- Principal `(N - 1) × (N - 1)` submatrix of `ĥ(a, b, ε)` obtained by deleting the top row
and leftmost column (`0`-th row and column) in the conventional basis. -/
noncomputable def harperPrincipalSubmatrix (N : ℕ) (a b ε : ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ :=
  (harperOp N a b ε).submatrix
    (fun i : Fin (N - 1) ↦ ⟨(i : ℕ) + 1, by omega⟩)
    (fun i : Fin (N - 1) ↦ ⟨(i : ℕ) + 1, by omega⟩)

/-- Definitional equation for `harperPrincipalSubmatrix`. -/
theorem harperPrincipalSubmatrix_def (N : ℕ) (a b ε : ℝ) :
    harperPrincipalSubmatrix N a b ε =
      (harperOp N a b ε).submatrix
        (fun i : Fin (N - 1) ↦ ⟨(i : ℕ) + 1, by omega⟩)
        (fun i : Fin (N - 1) ↦ ⟨(i : ℕ) + 1, by omega⟩) := by
  rfl

/-- Entrywise evaluation of `harperPrincipalSubmatrix`. -/
@[simp, grind =]
theorem harperPrincipalSubmatrix_apply (N : ℕ) (a b ε : ℝ) (i j : Fin (N - 1)) :
    harperPrincipalSubmatrix N a b ε i j =
      harperOp N a b ε ⟨(i : ℕ) + 1, by omega⟩ ⟨(j : ℕ) + 1, by omega⟩ := by
  rfl

/-- The `(N - 1) × (N - 1)` principal submatrix of `ĥ(a, b, ε)` is Hermitian. -/
theorem isHermitian_harperPrincipalSubmatrix (N : ℕ) (a b ε : ℝ) :
    (harperPrincipalSubmatrix N a b ε).IsHermitian :=
  (isHermitian_harperOp N a b ε).submatrix (tailIndexEmb N)

private lemma periodicTridiag_tail_submatrix_zero {N : ℕ} (α : Fin N → ℂ) (β : ℂ)
    (i j : Fin (N - 1)) (hij : (i : ℕ) + 1 < (j : ℕ)) :
    periodicTridiag N α β ⟨(i : ℕ) + 1, by omega⟩ ⟨(j : ℕ) + 1, by omega⟩ = 0 := by
  have hne : (⟨(i : ℕ) + 1, by omega⟩ : Fin N) ≠ ⟨(j : ℕ) + 1, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  rw [periodicTridiag_def]
  simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, Matrix.smul_apply,
    Matrix.conjTranspose_apply, shiftOp_apply, smul_eq_mul]
  have hs1 : ¬((i : ℕ) = (j : ℕ) + 1) := by omega
  have hs2 : ¬((j : ℕ) = (i : ℕ) + 1) := by omega
  simp [hs1, hs2]

private lemma periodicTridiag_tail_submatrix_subdiag {N : ℕ} (α : Fin N → ℂ) (β : ℂ)
    (j : Fin (N - 1)) (hj : (j : ℕ) + 1 < N - 1) :
    periodicTridiag N α β ⟨((⟨(j : ℕ) + 1, hj⟩ : Fin (N - 1)) : ℕ) + 1, by omega⟩
        ⟨(j : ℕ) + 1, by omega⟩ = β := by
  rw [periodicTridiag_def]
  simp [Matrix.add_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, shiftOp_apply,
    smul_eq_mul]

/-- For `a ≠ 0`, the `(N - 1) × (N - 1)` conventional-basis principal submatrix of
`ĥ(a, b, ε)` is tridiagonal with nonzero off-diagonal entries `(a / 2) e^{±ib}`, hence has
strictly distinct eigenvalues. -/
theorem eigenvaluesInc_harperPrincipalSubmatrix_injective {N : ℕ} {a : ℝ} (ha : a ≠ 0)
    (b ε : ℝ) :
    Function.Injective (isHermitian_harperPrincipalSubmatrix N a b ε).eigenvaluesInc := by
  refine eigenvaluesInc_injective_of_isHermitian_tridiagonal
    (isHermitian_harperPrincipalSubmatrix N a b ε) (fun i j hij ↦ ?_) (fun j hj ↦ ?_)
  · rw [harperPrincipalSubmatrix_apply, harperOp_eq_periodicTridiag]
    exact periodicTridiag_tail_submatrix_zero _ _ i j hij
  · rw [harperPrincipalSubmatrix_apply, harperOp_eq_periodicTridiag,
      periodicTridiag_tail_submatrix_subdiag _ _ j hj]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero ha two_ne_zero))
      (Complex.exp_ne_zero _)

/-- Principal `(N - 1) × (N - 1)` submatrix of the Fourier-transformed Harper operator
`Q_FT† * ĥ(a, b, ε) * Q_FT` obtained by deleting the top row and leftmost column. -/
noncomputable def harperFourierPrincipalSubmatrix (N : ℕ) (a b ε : ℝ) :
    Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ :=
  ((qftMatrix N)ᴴ * harperOp N a b ε * qftMatrix N).submatrix
    (fun i : Fin (N - 1) ↦ ⟨(i : ℕ) + 1, by omega⟩)
    (fun i : Fin (N - 1) ↦ ⟨(i : ℕ) + 1, by omega⟩)

/-- Definitional equation for `harperFourierPrincipalSubmatrix`. -/
theorem harperFourierPrincipalSubmatrix_def (N : ℕ) (a b ε : ℝ) :
    harperFourierPrincipalSubmatrix N a b ε =
      ((qftMatrix N)ᴴ * harperOp N a b ε * qftMatrix N).submatrix
        (fun i : Fin (N - 1) ↦ ⟨(i : ℕ) + 1, by omega⟩)
        (fun i : Fin (N - 1) ↦ ⟨(i : ℕ) + 1, by omega⟩) := by rfl

/-- Entrywise evaluation of `harperFourierPrincipalSubmatrix`. -/
@[simp, grind =]
theorem harperFourierPrincipalSubmatrix_apply (N : ℕ) (a b ε : ℝ) (i j : Fin (N - 1)) :
    harperFourierPrincipalSubmatrix N a b ε i j =
      ((qftMatrix N)ᴴ * harperOp N a b ε * qftMatrix N)
        ⟨(i : ℕ) + 1, by omega⟩ ⟨(j : ℕ) + 1, by omega⟩ := by rfl

/-- The `(N - 1) × (N - 1)` Fourier-basis principal submatrix of `ĥ(a, b, ε)` is Hermitian. -/
theorem isHermitian_harperFourierPrincipalSubmatrix (N : ℕ) (a b ε : ℝ) :
    (harperFourierPrincipalSubmatrix N a b ε).IsHermitian :=
  (Matrix.isHermitian_conjTranspose_mul_mul (qftMatrix N)
    (isHermitian_harperOp N a b ε)).submatrix (tailIndexEmb N)

/-- For `ε ≠ 0`, the `(N - 1) × (N - 1)` Fourier-basis principal submatrix of `ĥ(a, b, ε)` is
a real symmetric tridiagonal matrix with nonzero off-diagonal entries `ε / 2`, hence has
strictly distinct eigenvalues. -/
theorem eigenvaluesInc_harperFourierPrincipalSubmatrix_injective (N : ℕ) (a b : ℝ) {ε : ℝ}
    (hε : ε ≠ 0) :
    Function.Injective
      (isHermitian_harperFourierPrincipalSubmatrix N a b ε).eigenvaluesInc := by
  by_cases hN : N = 0
  · subst hN; intro i; exact Fin.elim0 i
  · have : NeZero N := ⟨hN⟩
    refine eigenvaluesInc_injective_of_isHermitian_tridiagonal
      (isHermitian_harperFourierPrincipalSubmatrix N a b ε) (fun i j hij ↦ ?_) (fun j hj ↦ ?_)
    · rw [harperFourierPrincipalSubmatrix_apply,
        conjTranspose_qftMatrix_mul_harperOp_mul_qftMatrix]
      exact periodicTridiag_tail_submatrix_zero _ _ i j hij
    · rw [harperFourierPrincipalSubmatrix_apply,
        conjTranspose_qftMatrix_mul_harperOp_mul_qftMatrix,
        periodicTridiag_tail_submatrix_subdiag _ _ j hj]
      exact Complex.ofReal_ne_zero.mpr (div_ne_zero hε two_ne_zero)

/-- Cauchy interlacing between the ascending eigenvalues of `harperPrincipalSubmatrix N a b ε`
and those of `harperOp N a b ε`. -/
theorem interlaces_harperPrincipalSubmatrix (N : ℕ) (a b ε : ℝ) :
    Matrix.Interlaces (isHermitian_harperPrincipalSubmatrix N a b ε)
      (isHermitian_harperOp N a b ε) :=
  Matrix.Interlaces.submatrix (isHermitian_harperOp N a b ε) (tailIndexEmb N)

/-- Cauchy interlacing between the ascending eigenvalues of
`harperFourierPrincipalSubmatrix N a b ε` and those of `harperOp N a b ε` (`N ≠ 0`). -/
theorem interlaces_harperFourierPrincipalSubmatrix (N : ℕ) [NeZero N] (a b ε : ℝ) :
    Matrix.Interlaces (isHermitian_harperFourierPrincipalSubmatrix N a b ε)
      (isHermitian_harperOp N a b ε) :=
  (Matrix.Interlaces.submatrix
    (Matrix.isHermitian_conjTranspose_mul_mul (qftMatrix N) (isHermitian_harperOp N a b ε))
    (tailIndexEmb N)).trans
    (Matrix.Interlaces.conjTranspose_mul_mul (isHermitian_harperOp N a b ε)
      (qftMatrix_conjTranspose_mul_self N))

private lemma interlaces_fin_pred_squeeze {N : ℕ}
    {B : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ} {A : Matrix (Fin N) (Fin N) ℂ}
    {hB : B.IsHermitian} {hA : A.IsHermitian} (hInt : Matrix.Interlaces hB hA) {lam : ℝ}
    (k : Fin (Fintype.card (Fin (N - 1)))) {j₀ j₁ : Fin (Fintype.card (Fin N))}
    (hj₀ : (j₀ : ℕ) = (k : ℕ)) (hj₁ : (j₁ : ℕ) = (k : ℕ) + 1)
    (heq₀ : hA.eigenvaluesInc j₀ = lam) (heq₁ : hA.eigenvaluesInc j₁ = lam) :
    hB.eigenvaluesInc k = lam := by
  have hcardN : Fintype.card (Fin N) = N := Fintype.card_fin N
  have hcardB : Fintype.card (Fin (N - 1)) = N - 1 := Fintype.card_fin (N - 1)
  have hlo : lam ≤ hB.eigenvaluesInc k := by
    have h := hInt.le_eigenvaluesInc k
    rwa [show Fin.castLE hInt.card_le k = j₀ from Fin.ext hj₀.symm, heq₀] at h
  have hhi : hB.eigenvaluesInc k ≤ lam := by
    have h := hInt.eigenvaluesInc_le k
    have hidx : (⟨(k : ℕ) + (Fintype.card (Fin N) - Fintype.card (Fin (N - 1))),
        by omega⟩ : Fin (Fintype.card (Fin N))) = j₁ :=
      Fin.ext (by change (k : ℕ) + _ = (j₁ : ℕ); have := k.isLt; omega)
    rwa [hidx, heq₁] at h
  linarith

/-- General Cauchy-interlacing inheritance: if an `N × N` Hermitian matrix `A` is interlaced by
an `(N - 1) × (N - 1)` Hermitian matrix `B` and `lam` occurs at least twice among the
eigenvalues of `A`, then `lam` is also an eigenvalue of `B`. -/
theorem exists_eigenvalue_of_interlaces_fin_pred {N : ℕ}
    {B : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hB : B.IsHermitian) (hA : A.IsHermitian) (hInt : Matrix.Interlaces hB hA) {lam : ℝ}
    (hmult : 2 ≤ (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦
      hA.eigenvaluesInc j = lam).card) :
    ∃ k : Fin (Fintype.card (Fin (N - 1))), hB.eigenvaluesInc k = lam := by
  set S := Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦ hA.eigenvaluesInc j = lam
  have hcardN := Fintype.card_fin N; have hcardB := Fintype.card_fin (N - 1)
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let jmin := S.min' hne; let jmax := S.max' hne
  have hjmin_eq : hA.eigenvaluesInc jmin = lam := (Finset.mem_filter.mp (S.min'_mem hne)).2
  have hjmax_eq : hA.eigenvaluesInc jmax = lam := (Finset.mem_filter.mp (S.max'_mem hne)).2
  have hlt_minmax : (jmin : ℕ) + 1 ≤ (jmax : ℕ) := by
    by_contra hle
    have hsub : S ⊆ ({jmin} : Finset _) := fun j hj ↦ by
      have h1 := Fin.le_def.mp (S.min'_le j hj); have h2 := Fin.le_def.mp (S.le_max' j hj)
      rw [Finset.mem_singleton, Fin.ext_iff]; omega
    have := (Finset.card_le_card hsub).trans_eq (Finset.card_singleton jmin); omega
  let j1 : Fin (Fintype.card (Fin N)) := ⟨(jmin : ℕ) + 1, by have := jmax.isLt; omega⟩
  have hj1_eq : hA.eigenvaluesInc j1 = lam := le_antisymm
    ((hA.eigenvaluesInc_mono (Fin.le_def.mpr hlt_minmax)).trans hjmax_eq.le)
    (hjmin_eq.ge.trans (hA.eigenvaluesInc_mono (Fin.le_def.mpr (Nat.le_succ _))))
  refine ⟨⟨(jmin : ℕ), by have := jmax.isLt; omega⟩,
    interlaces_fin_pred_squeeze hInt _ rfl rfl hjmin_eq hj1_eq⟩

/-- General Cauchy-interlacing multiplicity bound `≤ 2`: if an `N × N` Hermitian matrix `A` is
interlaced by an `(N - 1) × (N - 1)` Hermitian matrix `B` with simple spectrum, then every real
eigenvalue of `A` has multiplicity at most `2`. -/
theorem card_eigenvaluesInc_eq_le_two_of_interlaces_fin_pred {N : ℕ}
    {B : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hB : B.IsHermitian) (hA : A.IsHermitian) (hInt : Matrix.Interlaces hB hA)
    (hinj : Function.Injective hB.eigenvaluesInc) (lam : ℝ) :
    (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦
      hA.eigenvaluesInc j = lam).card ≤ 2 := by
  set S := Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦ hA.eigenvaluesInc j = lam
  by_contra hgt; push Not at hgt
  have hcardN := Fintype.card_fin N; have hcardB := Fintype.card_fin (N - 1)
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let jmin := S.min' hne; let jmax := S.max' hne
  have hjmin_eq : hA.eigenvaluesInc jmin = lam := (Finset.mem_filter.mp (S.min'_mem hne)).2
  have hjmax_eq : hA.eigenvaluesInc jmax = lam := (Finset.mem_filter.mp (S.max'_mem hne)).2
  have hspan : (jmin : ℕ) + 2 ≤ (jmax : ℕ) := by
    by_contra hlt
    have hsub : S ⊆ ({jmin, jmax} : Finset _) := fun j hj ↦ by
      have h1 := Fin.le_def.mp (S.min'_le j hj); have h2 := Fin.le_def.mp (S.le_max' j hj)
      rw [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]; omega
    have := (Finset.card_le_card hsub).trans Finset.card_le_two; omega
  let j1 : Fin (Fintype.card (Fin N)) := ⟨(jmin : ℕ) + 1, by have := jmax.isLt; omega⟩
  let j2 : Fin (Fintype.card (Fin N)) := ⟨(jmin : ℕ) + 2, by have := jmax.isLt; omega⟩
  have hj1_eq : hA.eigenvaluesInc j1 = lam := le_antisymm
    ((hA.eigenvaluesInc_mono (Fin.le_def.mpr (by dsimp [j1]; omega))).trans hjmax_eq.le)
    (hjmin_eq.ge.trans (hA.eigenvaluesInc_mono (Fin.le_def.mpr (Nat.le_succ _))))
  have hj2_eq : hA.eigenvaluesInc j2 = lam := le_antisymm
    ((hA.eigenvaluesInc_mono (Fin.le_def.mpr hspan)).trans hjmax_eq.le)
    (hjmin_eq.ge.trans (hA.eigenvaluesInc_mono (Fin.le_def.mpr (by dsimp [j2]; omega))))
  let k₁ : Fin (Fintype.card (Fin (N - 1))) := ⟨(jmin : ℕ), by have := jmax.isLt; omega⟩
  let k₂ : Fin (Fintype.card (Fin (N - 1))) := ⟨(jmin : ℕ) + 1, by have := jmax.isLt; omega⟩
  have hk₁ := interlaces_fin_pred_squeeze hInt k₁ rfl rfl hjmin_eq hj1_eq
  have hk₂ := interlaces_fin_pred_squeeze hInt k₂ rfl rfl hj1_eq hj2_eq
  have hval := congrArg Fin.val (hinj (hk₁.trans hk₂.symm))
  dsimp [k₁, k₂] at hval; omega

/-- For `a ≠ 0`, every eigenvalue of the quantized shifted Harper operator `ĥ(a, b, ε)` has
multiplicity at most `2`. -/
theorem card_eigenvaluesInc_harperOp_eq_le_two (N : ℕ) {a b ε : ℝ} (ha : a ≠ 0) (lam : ℝ) :
    (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦
      (isHermitian_harperOp N a b ε).eigenvaluesInc j = lam).card ≤ 2 :=
  card_eigenvaluesInc_eq_le_two_of_interlaces_fin_pred
    (isHermitian_harperPrincipalSubmatrix N a b ε) (isHermitian_harperOp N a b ε)
    (interlaces_harperPrincipalSubmatrix N a b ε)
    (eigenvaluesInc_harperPrincipalSubmatrix_injective ha b ε) lam

/-- For `ε ≠ 0`, every eigenvalue of the quantized shifted Harper operator `ĥ(a, b, ε)` has
multiplicity at most `2` (proved via the Fourier-basis principal submatrix). -/
theorem card_eigenvaluesInc_harperOp_eq_le_two_of_eps_ne_zero (N : ℕ) {a b ε : ℝ} (hε : ε ≠ 0)
    (lam : ℝ) :
    (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦
      (isHermitian_harperOp N a b ε).eigenvaluesInc j = lam).card ≤ 2 := by
  by_cases hN : N = 0
  · subst hN; simp
  · have : NeZero N := ⟨hN⟩
    exact card_eigenvaluesInc_eq_le_two_of_interlaces_fin_pred
      (isHermitian_harperFourierPrincipalSubmatrix N a b ε) (isHermitian_harperOp N a b ε)
      (interlaces_harperFourierPrincipalSubmatrix N a b ε)
      (eigenvaluesInc_harperFourierPrincipalSubmatrix_injective N a b hε) lam

/-- For `a * ε ≠ 0`, every eigenvalue of `ĥ(a, b, ε)` has multiplicity at most `2`. -/
theorem card_eigenvaluesInc_harperOp_eq_le_two_of_mul_ne_zero (N : ℕ) {a b ε : ℝ}
    (haε : a * ε ≠ 0) (lam : ℝ) :
    (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦
      (isHermitian_harperOp N a b ε).eigenvaluesInc j = lam).card ≤ 2 :=
  card_eigenvaluesInc_harperOp_eq_le_two N (left_ne_zero_of_mul haε) lam

/-- Multiplicity-`2` eigenvalue inheritance: if `lam` has multiplicity at least `2` in
`ĥ(a, b, ε)`, then the `(N - 1) × (N - 1)` principal submatrix
`harperPrincipalSubmatrix N a b ε` inherits `lam` as an eigenvalue. -/
theorem exists_harperPrincipalSubmatrix_eigenvalue_of_card_two {N : ℕ} {a b ε lam : ℝ}
    (hmult : 2 ≤ (Finset.univ.filter fun j : Fin (Fintype.card (Fin N)) ↦
      (isHermitian_harperOp N a b ε).eigenvaluesInc j = lam).card) :
    ∃ k : Fin (Fintype.card (Fin (N - 1))),
      (isHermitian_harperPrincipalSubmatrix N a b ε).eigenvaluesInc k = lam :=
  exists_eigenvalue_of_interlaces_fin_pred
    (isHermitian_harperPrincipalSubmatrix N a b ε) (isHermitian_harperOp N a b ε)
    (interlaces_harperPrincipalSubmatrix N a b ε) hmult

/-! ### Rolle/IVT Real-Root Separation and Distinct Eigenvalues -/

private lemma monic_and_natDegree_sub_C {f : ℝ[X]} (hf : f.Monic) (hpos : 1 ≤ f.natDegree)
    (c : ℝ) : (f - Polynomial.C c).Monic ∧ (f - Polynomial.C c).natDegree = f.natDegree := by
  have hgt0 : 0 < f.natDegree := Nat.lt_of_lt_of_le Nat.zero_lt_one hpos
  have hf_deg : Polynomial.degree (Polynomial.C c) < f.degree := by
    rw [Polynomial.degree_eq_natDegree hf.ne_zero]
    exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hgt0)
  refine ⟨hf.sub_of_left hf_deg, ?_⟩
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  simpa only [Polynomial.natDegree_C] using hgt0

private lemma sum_rootMultiplicity_of_subset {p : ℝ[X]} {T : Finset ℝ}
    (hsub : p.roots.toFinset ⊆ T) :
    ∑ x ∈ T, p.rootMultiplicity x = p.roots.card := by
  simp_rw [← Polynomial.count_roots]
  rw [← Finset.sum_subset hsub]
  · exact Multiset.toFinset_sum_count_eq p.roots
  · intro x _ hx
    exact Multiset.count_eq_zero.mpr (fun hm ↦ hx (Multiset.mem_toFinset.mpr hm))

private lemma sum_rootMultiplicity_le_natDegree (p : ℝ[X]) (U : Finset ℝ) :
    ∑ x ∈ U, p.rootMultiplicity x ≤ p.natDegree := by
  have h1 : ∑ x ∈ U, p.rootMultiplicity x ≤
      ∑ x ∈ U ∪ p.roots.toFinset, p.rootMultiplicity x :=
    Finset.sum_le_sum_of_subset Finset.subset_union_left
  rw [sum_rootMultiplicity_of_subset Finset.subset_union_right] at h1
  exact h1.trans (Polynomial.card_roots' p)

/-- Rolle and intermediate-value real-root separation theorem: if `f : ℝ[X]` is monic of degree
`n ≥ 1` and both `f - 2` and `f + 2` split completely into `n` real roots counted with
multiplicity, then for every `-2 < y < 2` the polynomial `f - C y` has `n` distinct real
roots. -/
theorem nodup_roots_sub_C_and_card_eq_of_roots_pm_two {f : ℝ[X]} (hf : f.Monic)
    (hpos : 1 ≤ f.natDegree)
    (hplus : (f - Polynomial.C 2).roots.card = f.natDegree)
    (hminus : (f + Polynomial.C 2).roots.card = f.natDegree) {y : ℝ}
    (hy1 : -2 < y) (hy2 : y < 2) :
    (f - Polynomial.C y).roots.Nodup ∧
      (f - Polynomial.C y).roots.toFinset.card = f.natDegree := by
  set n := f.natDegree
  set gp : ℝ[X] := f - Polynomial.C 2
  set gm : ℝ[X] := f + Polynomial.C 2
  have hgm_eq : gm = f - Polynomial.C (-2) := by
    simp only [gm, Polynomial.C_neg, sub_neg_eq_add]
  have hgp_mon : gp.Monic := (monic_and_natDegree_sub_C hf hpos 2).1
  have hgm_mon : gm.Monic := hgm_eq ▸ (monic_and_natDegree_sub_C hf hpos (-2)).1
  set S : Finset ℝ := gp.roots.toFinset ∪ gm.roots.toFinset
  set m := S.card
  have hsum_plus : ∑ r ∈ S, gp.rootMultiplicity r = n :=
    (sum_rootMultiplicity_of_subset Finset.subset_union_left).trans hplus
  have hsum_minus : ∑ r ∈ S, gm.rootMultiplicity r = n :=
    (sum_rootMultiplicity_of_subset Finset.subset_union_right).trans hminus
  have hsum_both : ∑ r ∈ S, (gp.rootMultiplicity r + gm.rootMultiplicity r) = 2 * n := by
    rw [Finset.sum_add_distrib, hsum_plus, hsum_minus, two_mul]
  have hm_pos : 1 ≤ m := by
    have hne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsum_both
      omega
    exact Finset.card_pos.mpr hne
  have hS_prop : ∀ r ∈ S,
      (f.eval r = 2 ∨ f.eval r = -2) ∧
        1 ≤ gp.rootMultiplicity r + gm.rootMultiplicity r ∧
        (Polynomial.derivative f).rootMultiplicity r =
          (gp.rootMultiplicity r + gm.rootMultiplicity r) - 1 := by
    intro r hr
    rcases Finset.mem_union.mp hr with hrp | hrm
    · have hroot_p : gp.IsRoot r :=
        (Polynomial.mem_roots hgp_mon.ne_zero).mp (Multiset.mem_toFinset.mp hrp)
      have heval : f.eval r = 2 := by
        have h0 : (f - Polynomial.C 2).eval r = 0 := hroot_p
        simp only [Polynomial.eval_sub, Polynomial.eval_C] at h0; linarith
      have hnot_m : ¬gm.IsRoot r := fun hm0 ↦ by
        have h0 : (f + Polynomial.C 2).eval r = 0 := hm0
        simp only [Polynomial.eval_add, Polynomial.eval_C, heval] at h0; norm_num at h0
      have hm_zero : gm.rootMultiplicity r = 0 := Polynomial.rootMultiplicity_eq_zero hnot_m
      have hp_pos : 0 < gp.rootMultiplicity r :=
        (Polynomial.rootMultiplicity_pos hgp_mon.ne_zero).mpr hroot_p
      have hderiv_mult := Polynomial.derivative_rootMultiplicity_of_root hroot_p
      rw [show Polynomial.derivative gp = Polynomial.derivative f by simp [gp]] at hderiv_mult
      exact ⟨Or.inl heval, by omega, by rw [hm_zero, add_zero, hderiv_mult]⟩
    · have hroot_m : gm.IsRoot r :=
        (Polynomial.mem_roots hgm_mon.ne_zero).mp (Multiset.mem_toFinset.mp hrm)
      have heval : f.eval r = -2 := by
        have h0 : (f + Polynomial.C 2).eval r = 0 := hroot_m
        simp only [Polynomial.eval_add, Polynomial.eval_C] at h0; linarith
      have hnot_p : ¬gp.IsRoot r := fun hp0 ↦ by
        have h0 : (f - Polynomial.C 2).eval r = 0 := hp0
        simp only [Polynomial.eval_sub, Polynomial.eval_C, heval] at h0; norm_num at h0
      have hp_zero : gp.rootMultiplicity r = 0 := Polynomial.rootMultiplicity_eq_zero hnot_p
      have hm_pos' : 0 < gm.rootMultiplicity r :=
        (Polynomial.rootMultiplicity_pos hgm_mon.ne_zero).mpr hroot_m
      have hderiv_mult := Polynomial.derivative_rootMultiplicity_of_root hroot_m
      rw [show Polynomial.derivative gm = Polynomial.derivative f by simp [gm]] at hderiv_mult
      exact ⟨Or.inr heval, by omega, by rw [hp_zero, zero_add, hderiv_mult]⟩
  have hsum_deriv_S : (∑ r ∈ S, (Polynomial.derivative f).rootMultiplicity r) + m = 2 * n := by
    rw [show m = ∑ _r ∈ S, 1 by simp [m], ← Finset.sum_add_distrib, ← hsum_both]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨_, hge1, hdm⟩ := hS_prop r hr
    omega
  have hderiv_ne : Polynomial.derivative f ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : ℝ[X] ↦ p.coeff (n - 1)) h0
    have hlead : f.coeff n = 1 := hf.leadingCoeff
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
      show n - 1 + 1 = n by omega, hlead, one_mul] at hc
    exact (by exact_mod_cast (show n - 1 + 1 ≠ 0 by omega) : ((n - 1 : ℕ) + 1 : ℝ) ≠ 0) hc
  have hderiv_deg : (Polynomial.derivative f).natDegree ≤ n - 1 :=
    Polynomial.natDegree_derivative_le f
  let x : Fin m ↪o ℝ := S.orderEmbOfFin rfl
  have hx_mem : ∀ i : Fin m, x i ∈ S := fun i ↦ S.orderEmbOfFin_mem rfl i
  set Isame : Finset (Fin (m - 1)) :=
    Finset.univ.filter fun j : Fin (m - 1) ↦
      f.eval (x ⟨(j : ℕ), by omega⟩) = f.eval (x ⟨(j : ℕ) + 1, by omega⟩)
  set Ialt : Finset (Fin (m - 1)) :=
    Finset.univ.filter fun j : Fin (m - 1) ↦
      f.eval (x ⟨(j : ℕ), by omega⟩) ≠ f.eval (x ⟨(j : ℕ) + 1, by omega⟩)
  have hpart : Isame.card + Ialt.card = m - 1 := by
    have hdisj : Disjoint Isame Ialt := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      exact (Finset.mem_filter.mp hj2).2 (Finset.mem_filter.mp hj1).2
    have hunion : Isame ∪ Ialt = Finset.univ := by
      ext j
      simp only [Isame, Ialt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      exact em _
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hIoo_disj : ∀ {j₁ j₂ : Fin (m - 1)} {z : ℝ},
      z ∈ Set.Ioo (x ⟨(j₁ : ℕ), by omega⟩) (x ⟨(j₁ : ℕ) + 1, by omega⟩) →
      z ∈ Set.Ioo (x ⟨(j₂ : ℕ), by omega⟩) (x ⟨(j₂ : ℕ) + 1, by omega⟩) → j₁ = j₂ := by
    intro j₁ j₂ z hz₁ hz₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : x ⟨(j₁ : ℕ) + 1, by omega⟩ ≤ x ⟨(j₂ : ℕ), by omega⟩ :=
        x.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt))
      linarith [hz₁.2, hz₂.1]
    · have hle : x ⟨(j₂ : ℕ) + 1, by omega⟩ ≤ x ⟨(j₁ : ℕ), by omega⟩ :=
        x.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hgt))
      linarith [hz₂.2, hz₁.1]
  have hIoo_not_mem_S : ∀ (j : Fin (m - 1)) {z : ℝ},
      z ∈ Set.Ioo (x ⟨(j : ℕ), by omega⟩) (x ⟨(j : ℕ) + 1, by omega⟩) → z ∉ S := by
    intro j z hz hzS
    obtain ⟨i, rfl⟩ : z ∈ Set.range x := by rwa [Finset.range_orderEmbOfFin]
    have h1 : (⟨(j : ℕ), by omega⟩ : Fin m) < i := x.strictMono.lt_iff_lt.mp hz.1
    have h2 : i < (⟨(j : ℕ) + 1, by omega⟩ : Fin m) := x.strictMono.lt_iff_lt.mp hz.2
    change (j : ℕ) < (i : ℕ) at h1
    change (i : ℕ) < (j : ℕ) + 1 at h2
    omega
  have hrolle : ∀ j ∈ Isame, ∃ ξ ∈ Set.Ioo (x ⟨(j : ℕ), by omega⟩) (x ⟨(j : ℕ) + 1, by omega⟩),
      (Polynomial.derivative f).IsRoot ξ := by
    intro j hj
    have hlt : x ⟨(j : ℕ), by omega⟩ < x ⟨(j : ℕ) + 1, by omega⟩ :=
      x.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))
    obtain ⟨ξ, hξ_mem, hξ_deriv⟩ :=
      exists_deriv_eq_zero hlt f.continuous.continuousOn (Finset.mem_filter.mp hj).2
    rw [Polynomial.deriv] at hξ_deriv
    exact ⟨ξ, hξ_mem, hξ_deriv⟩
  classical
  let ξ : Fin (m - 1) → ℝ := fun j ↦
    if hj : j ∈ Isame then Classical.choose (hrolle j hj) else 0
  have hξ_spec : ∀ j (hj : j ∈ Isame),
      ξ j ∈ Set.Ioo (x ⟨(j : ℕ), by omega⟩) (x ⟨(j : ℕ) + 1, by omega⟩) ∧
        (Polynomial.derivative f).IsRoot (ξ j) := fun j hj ↦ by
    simpa only [ξ, hj, ↓reduceDIte] using Classical.choose_spec (hrolle j hj)
  have hξ_inj : Set.InjOn ξ Isame := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    have hz₁ := (hξ_spec j₁ hj₁).1
    rw [heq] at hz₁
    exact hIoo_disj hz₁ (hξ_spec j₂ hj₂).1
  have hdisj_S_ξ : Disjoint S (Isame.image ξ) := by
    rw [Finset.disjoint_right]
    intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    exact hIoo_not_mem_S j (hξ_spec j hj).1
  have hderiv_bound :
      (∑ r ∈ S, (Polynomial.derivative f).rootMultiplicity r) + Isame.card ≤ n - 1 := by
    have htot := sum_rootMultiplicity_le_natDegree (Polynomial.derivative f) (S ∪ Isame.image ξ)
    rw [Finset.sum_union hdisj_S_ξ] at htot
    have himg : Isame.card ≤
        ∑ z ∈ Isame.image ξ, (Polynomial.derivative f).rootMultiplicity z := by
      calc Isame.card
          = (Isame.image ξ).card := (Finset.card_image_of_injOn hξ_inj).symm
        _ = ∑ _z ∈ Isame.image ξ, 1 := by simp
        _ ≤ ∑ z ∈ Isame.image ξ, (Polynomial.derivative f).rootMultiplicity z := by
            refine Finset.sum_le_sum fun z hz ↦ ?_
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
            exact (Polynomial.rootMultiplicity_pos hderiv_ne).mpr (hξ_spec j hj).2
    omega
  have hn_le_alt : n ≤ Ialt.card := by omega
  rcases monic_and_natDegree_sub_C hf hpos y with ⟨hfy_mon, hfy_deg⟩
  have hivt : ∀ j ∈ Ialt, ∃ r ∈ Set.Ioo (x ⟨(j : ℕ), by omega⟩) (x ⟨(j : ℕ) + 1, by omega⟩),
      (f - Polynomial.C y).IsRoot r := by
    intro j hj
    have hle : x ⟨(j : ℕ), by omega⟩ ≤ x ⟨(j : ℕ) + 1, by omega⟩ :=
      (x.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self _))).le
    have hne_ev : f.eval (x ⟨(j : ℕ), by omega⟩) ≠ f.eval (x ⟨(j : ℕ) + 1, by omega⟩) :=
      (Finset.mem_filter.mp hj).2
    rcases (hS_prop _ (hx_mem ⟨(j : ℕ), by omega⟩)).1 with ha2 | han2 <;>
      rcases (hS_prop _ (hx_mem ⟨(j : ℕ) + 1, by omega⟩)).1 with hb2 | hbn2
    · exact absurd (ha2.trans hb2.symm) hne_ev
    · have hy_mem : y ∈ Set.Ioo (f.eval (x ⟨(j : ℕ) + 1, by omega⟩))
          (f.eval (x ⟨(j : ℕ), by omega⟩)) := by rw [hbn2, ha2]; exact ⟨hy1, hy2⟩
      obtain ⟨r, hr_mem, hr_ev⟩ :=
        intermediate_value_Ioo' hle f.continuous.continuousOn hy_mem
      refine ⟨r, hr_mem, ?_⟩
      simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C, hr_ev, sub_self]
    · have hy_mem : y ∈ Set.Ioo (f.eval (x ⟨(j : ℕ), by omega⟩))
          (f.eval (x ⟨(j : ℕ) + 1, by omega⟩)) := by rw [han2, hb2]; exact ⟨hy1, hy2⟩
      obtain ⟨r, hr_mem, hr_ev⟩ :=
        intermediate_value_Ioo hle f.continuous.continuousOn hy_mem
      refine ⟨r, hr_mem, ?_⟩
      simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_C, hr_ev, sub_self]
    · exact absurd (han2.trans hbn2.symm) hne_ev
  let rt : Fin (m - 1) → ℝ := fun j ↦
    if hj : j ∈ Ialt then Classical.choose (hivt j hj) else 0
  have hrt_spec : ∀ j (hj : j ∈ Ialt),
      rt j ∈ Set.Ioo (x ⟨(j : ℕ), by omega⟩) (x ⟨(j : ℕ) + 1, by omega⟩) ∧
        (f - Polynomial.C y).IsRoot (rt j) := fun j hj ↦ by
    simpa only [rt, hj, ↓reduceDIte] using Classical.choose_spec (hivt j hj)
  have hrt_inj : Set.InjOn rt Ialt := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    have hz₁ := (hrt_spec j₁ hj₁).1
    rw [heq] at hz₁
    exact hIoo_disj hz₁ (hrt_spec j₂ hj₂).1
  have hrt_sub : Ialt.image rt ⊆ (f - Polynomial.C y).roots.toFinset := fun z hz ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hfy_mon.ne_zero).mpr (hrt_spec j hj).2)
  have hcard_low : n ≤ (f - Polynomial.C y).roots.toFinset.card :=
    hn_le_alt.trans
      ((Finset.card_image_of_injOn hrt_inj).symm.le.trans (Finset.card_le_card hrt_sub))
  have hcard_mid : (f - Polynomial.C y).roots.toFinset.card ≤ (f - Polynomial.C y).roots.card :=
    Multiset.toFinset_card_le _
  have hcard_high : (f - Polynomial.C y).roots.card ≤ n := by
    simpa only [hfy_deg] using Polynomial.card_roots' (f - Polynomial.C y)
  have htoFinset_eq : (f - Polynomial.C y).roots.toFinset.card = n := by omega
  have hroots_eq : (f - Polynomial.C y).roots.card = n := by omega
  refine ⟨?_, htoFinset_eq⟩
  rw [Multiset.nodup_iff_count_le_one]
  intro z
  by_cases hz : z ∈ (f - Polynomial.C y).roots.toFinset
  · have hsum_eq :
        ∑ w ∈ (f - Polynomial.C y).roots.toFinset, (f - Polynomial.C y).roots.count w =
          ∑ _w ∈ (f - Polynomial.C y).roots.toFinset, 1 := by
      rw [Multiset.toFinset_sum_count_eq, Finset.sum_const, smul_eq_mul, mul_one, htoFinset_eq,
        hroots_eq]
    have hge1 : ∀ w ∈ (f - Polynomial.C y).roots.toFinset,
        1 ≤ (f - Polynomial.C y).roots.count w := fun w hw ↦
      Multiset.one_le_count_iff_mem.mpr (Multiset.mem_toFinset.mp hw)
    exact ((Finset.sum_eq_sum_iff_of_le hge1).mp hsum_eq.symm z hz).symm.le
  · have h0 : (f - Polynomial.C y).roots.count z = 0 :=
      Multiset.count_eq_zero.mpr (fun hm ↦ hz (Multiset.mem_toFinset.mpr hm))
    omega

/-- Real scalar multiples of Hermitian complex matrices remain Hermitian. -/
theorem isHermitian_ofReal_smul {n : Type*} {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (r : ℝ) : ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq, Complex.star_def,
    Complex.conj_ofReal]

/-- Diagonal matrices with real entries are Hermitian over `ℂ`. -/
theorem isHermitian_real_diagonal (N : ℕ) (v : Fin N → ℝ) :
    (Matrix.diagonal fun j : Fin N ↦ (v j : ℂ)).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [Matrix.conjTranspose_apply, hij, Ne.symm hij]

private lemma multiset_eigenvalues_eq_eigenvaluesInc {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) :
    Multiset.map hA.eigenvalues Finset.univ.val =
      Multiset.map hA.eigenvaluesInc Finset.univ.val := by
  let e : Fin (Fintype.card (Fin N)) ≃ Fin N :=
    (Fin.revPerm).trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N))))
  have huniv : Multiset.map e Finset.univ.val = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv e)
  rw [← huniv, Multiset.map_map]
  refine Multiset.map_congr rfl fun i _ ↦ ?_
  simp only [Function.comp_apply, e, Equiv.trans_apply, Fin.revPerm_apply]
  rw [Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hA,
    Matrix.IsHermitian.eigenvaluesInc_def]

private lemma eigenvaluesInc_injective_of_ofReal_smul {N : ℕ} {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) {c : ℝ}
    (hinj : Function.Injective (isHermitian_ofReal_smul hA c).eigenvaluesInc) :
    Function.Injective hA.eigenvaluesInc := by
  have hchar : ((c : ℂ) • A).charpoly =
      ∏ i : Fin N, (Polynomial.X - Polynomial.C (((c * hA.eigenvalues i : ℝ) : ℂ))) := by
    let U : Matrix (Fin N) (Fin N) ℂ := hA.eigenvectorUnitary
    have hU_mul : (star U : Matrix (Fin N) (Fin N) ℂ) * U = 1 :=
      Unitary.coe_star_mul_self hA.eigenvectorUnitary
    have hspec : A = U * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) * star U := by
      simpa only [Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
    have hsmul : (c : ℂ) • A =
        U * Matrix.diagonal (fun i : Fin N ↦ ((c * hA.eigenvalues i : ℝ) : ℂ)) * star U := by
      conv_lhs => rw [hspec]
      rw [← Matrix.smul_mul, ← Matrix.mul_smul]
      congr 2; ext i j
      simp only [Matrix.smul_apply, Matrix.diagonal_apply, Function.comp_apply, smul_eq_mul,
        Complex.ofReal_mul]
      split_ifs
      · rfl
      · ring
    rw [hsmul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU_mul, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  set hCA := isHermitian_ofReal_smul hA c
  have hpoly_eq :
      ∏ i : Fin N, (Polynomial.X - Polynomial.C (hCA.eigenvalues i)) =
        ∏ i : Fin N, (Polynomial.X - Polynomial.C (c * hA.eigenvalues i)) := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) (RingHom.injective (algebraMap ℝ ℂ))
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Complex.coe_algebraMap]
    exact hCA.charpoly_eq.symm.trans hchar
  have hmon1 : (∏ i : Fin N, (Polynomial.X - Polynomial.C (hCA.eigenvalues i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  have hmon2 : (∏ i : Fin N, (Polynomial.X - Polynomial.C (c * hA.eigenvalues i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  have hroots1 :
      (∏ i : Fin N, (Polynomial.X - Polynomial.C (hCA.eigenvalues i))).roots =
        Multiset.map hCA.eigenvalues Finset.univ.val := by
    rw [Polynomial.roots_prod _ _ hmon1.ne_zero]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hroots2 :
      (∏ i : Fin N, (Polynomial.X - Polynomial.C (c * hA.eigenvalues i))).roots =
        Multiset.map (fun x ↦ c * x) (Multiset.map hA.eigenvalues Finset.univ.val) := by
    rw [Polynomial.roots_prod _ _ hmon2.ne_zero, Multiset.map_map]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]; rfl
  have hmset :
      Multiset.map hCA.eigenvaluesInc Finset.univ.val =
        Multiset.map (fun i ↦ c * hA.eigenvaluesInc i) Finset.univ.val := by
    rw [← multiset_eigenvalues_eq_eigenvaluesInc hCA, ← hroots1, hpoly_eq, hroots2,
      multiset_eigenvalues_eq_eigenvaluesInc hA, Multiset.map_map]; rfl
  have hnodup_CA : (Multiset.map hCA.eigenvaluesInc Finset.univ.val).Nodup :=
    Finset.univ.nodup.map hinj
  rw [hmset] at hnodup_CA
  intro i₁ i₂ heq
  exact (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mp hnodup_CA
    i₁ (Finset.mem_univ i₁) i₂ (Finset.mem_univ i₂) (by rw [heq])

/-- Roots of `diagTransferPoly N v - C (2 cos(N b))` coincide with the ascending eigenvalues
of `2 (cos(p̂ - b) + diag(v))` for every `N ≠ 0`. -/
theorem roots_diagTransferPoly_sub_two_cos (N : ℕ) [NeZero N] (b : ℝ) (v : Fin N → ℝ) :
    (diagTransferPoly N v - Polynomial.C (2 * Real.cos (N * b))).roots =
      Multiset.map
        (isHermitian_ofReal_smul
          ((isHermitian_cosShiftedMomentumOp N b).add (isHermitian_real_diagonal N v)) 2
          |>.eigenvaluesInc)
        Finset.univ.val := by
  set K := cosShiftedMomentumOp N b + Matrix.diagonal fun j : Fin N ↦ (v j : ℂ)
  have hK : K.IsHermitian :=
    (isHermitian_cosShiftedMomentumOp N b).add (isHermitian_real_diagonal N v)
  set hM := isHermitian_ofReal_smul hK 2
  have h2smul : (2 : ℕ) • K = ((2 : ℝ) : ℂ) • K := by ext i j; simp [nsmul_eq_mul]
  have hpoly : diagTransferPoly N v - Polynomial.C (2 * Real.cos (N * b)) =
      ∏ i : Fin N, (Polynomial.X - Polynomial.C (hM.eigenvalues i)) := by
    apply Polynomial.map_injective (algebraMap ℝ ℂ) (RingHom.injective (algebraMap ℝ ℂ))
    rw [← charpoly_two_smul_cosShiftedMomentumOp_add_diagonal N b v, h2smul, hM.charpoly_eq]
    simp only [Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Complex.coe_algebraMap]
  have hmon : (∏ i : Fin N, (Polynomial.X - Polynomial.C (hM.eigenvalues i))).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  rw [hpoly, Polynomial.roots_prod _ _ hmon.ne_zero]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  exact multiset_eigenvalues_eq_eigenvaluesInc hM

private lemma cos_mul_strict_bounds_of_ne_pi_div {N : ℕ} [NeZero N] {b : ℝ}
    (hb : ∀ k : ℤ, b ≠ k * Real.pi / N) :
    -1 < Real.cos (N * b) ∧ Real.cos (N * b) < 1 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine ⟨lt_of_le_of_ne (Real.neg_one_le_cos (N * b)) fun hneg ↦ ?_,
    lt_of_le_of_ne (Real.cos_le_one (N * b)) fun hpos ↦ ?_⟩
  · have hcos : Real.cos (N * b) = Real.cos Real.pi := by rw [Real.cos_pi, ← hneg]
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hcos
    · refine hb (1 - 2 * k) ?_; rw [eq_div_iff hNne]; push_cast; linarith
    · refine hb (2 * k - 1) ?_; rw [eq_div_iff hNne]; push_cast; linarith
  · have hcos : Real.cos (N * b) = Real.cos 0 := by rw [Real.cos_zero, hpos]
    obtain ⟨k, hk | hk⟩ := Real.cos_eq_cos_iff.mp hcos
    · refine hb (-2 * k) ?_; rw [eq_div_iff hNne]; push_cast; linarith
    · refine hb (2 * k) ?_; rw [eq_div_iff hNne]; push_cast; linarith

/-- For any real diagonal potential `v : Fin N → ℝ` and any offset `b` that is not an integer
multiple of `π / N`, the Hermitian operator `cos(p̂ - b) + diag(v)` has strictly distinct
ascending eigenvalues. -/
theorem eigenvaluesInc_cosShiftedMomentumOp_add_diagonal_injective (N : ℕ) {b : ℝ}
    (hb : ∀ k : ℤ, b ≠ k * Real.pi / N) (v : Fin N → ℝ) :
    Function.Injective
      ((isHermitian_cosShiftedMomentumOp N b).add
        (isHermitian_real_diagonal N v)).eigenvaluesInc := by
  by_cases hN : N = 0
  · subst hN; intro i; exact Fin.elim0 i
  · have : NeZero N := ⟨hN⟩
    have hN1 : 1 ≤ (diagTransferPoly N v).natDegree := by
      rw [natDegree_diagTransferPoly]; exact Nat.pos_of_ne_zero hN
    have hplus : (diagTransferPoly N v - Polynomial.C 2).roots.card =
        (diagTransferPoly N v).natDegree := by
      have h0 := congrArg Multiset.card (roots_diagTransferPoly_sub_two_cos N 0 v)
      simp only [mul_zero, Real.cos_zero, mul_one, Multiset.card_map, Finset.card_val,
        Finset.card_univ] at h0
      rw [natDegree_diagTransferPoly]; simpa only [Fintype.card_fin] using h0
    have hminus : (diagTransferPoly N v + Polynomial.C 2).roots.card =
        (diagTransferPoly N v).natDegree := by
      have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
      have hpi := congrArg Multiset.card (roots_diagTransferPoly_sub_two_cos N (Real.pi / N) v)
      rw [mul_div_cancel₀ Real.pi hNne, Real.cos_pi, mul_neg_one, Polynomial.C_neg,
        sub_neg_eq_add] at hpi
      simp only [Multiset.card_map, Finset.card_val, Finset.card_univ] at hpi
      rw [natDegree_diagTransferPoly]; simpa only [Fintype.card_fin] using hpi
    rcases cos_mul_strict_bounds_of_ne_pi_div hb with ⟨hcos1, hcos2⟩
    have hnodup := (nodup_roots_sub_C_and_card_eq_of_roots_pm_two
      (monic_diagTransferPoly N v) hN1 hplus hminus
      (y := 2 * Real.cos (N * b)) (by linarith) (by linarith)).1
    rw [roots_diagTransferPoly_sub_two_cos N b v] at hnodup
    have hinj2 : Function.Injective
        (isHermitian_ofReal_smul
          ((isHermitian_cosShiftedMomentumOp N b).add (isHermitian_real_diagonal N v)) 2
          |>.eigenvaluesInc) := fun i₁ i₂ heq ↦
      (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mp hnodup
        i₁ (Finset.mem_univ i₁) i₂ (Finset.mem_univ i₂) heq
    exact eigenvaluesInc_injective_of_ofReal_smul _ hinj2

private lemma eigenvaluesInc_ofReal_smul_add_real_diagonal_injective (N : ℕ) {a b : ℝ}
    (hb : ∀ k : ℤ, b ≠ k * Real.pi / N) (ha : a ≠ 0) (u : Fin N → ℝ)
    {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (heq : H = (a : ℂ) • cosShiftedMomentumOp N b + Matrix.diagonal fun j : Fin N ↦ (u j : ℂ)) :
    Function.Injective hH.eigenvaluesInc := by
  let w : Fin N → ℝ := fun j ↦ u j / a
  set K := cosShiftedMomentumOp N b + Matrix.diagonal fun j : Fin N ↦ (w j : ℂ)
  have hK : K.IsHermitian :=
    (isHermitian_cosShiftedMomentumOp N b).add (isHermitian_real_diagonal N w)
  have hH_eq : H = (a : ℂ) • K := by
    rw [heq]; ext i j
    simp only [K, w, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs
    · push_cast
      have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
      field_simp [haC]
    · simp
  have hback : ((a⁻¹ : ℝ) : ℂ) • H = K := by
    rw [hH_eq, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ ha, Complex.ofReal_one,
      one_smul]
  have hinj_scaled : Function.Injective (isHermitian_ofReal_smul hH a⁻¹).eigenvaluesInc := by
    rw [Matrix.IsHermitian.eigenvaluesInc_congr hback (isHermitian_ofReal_smul hH a⁻¹) hK]
    exact eigenvaluesInc_cosShiftedMomentumOp_add_diagonal_injective N hb w
  exact eigenvaluesInc_injective_of_ofReal_smul hH hinj_scaled

/-- Whenever `b` is not an integer multiple of `π / N` and `a ≠ 0`, the quantized shifted
Harper operator `ĥ(a, b, ε)` has strictly distinct eigenvalues for every `ε : ℝ` (including
the free-rotor case `ε = 0`). -/
theorem eigenvaluesInc_harperOp_injective_of_a_ne_zero (N : ℕ) {a b : ℝ}
    (hb : ∀ k : ℤ, b ≠ k * Real.pi / N) (ha : a ≠ 0) (ε : ℝ) :
    Function.Injective (isHermitian_harperOp N a b ε).eigenvaluesInc :=
  eigenvaluesInc_ofReal_smul_add_real_diagonal_injective N hb ha
    (fun j ↦ ε * Real.cos (2 * Real.pi * (j : ℝ) / N)) (isHermitian_harperOp N a b ε) (by
      rw [harperOp_def, cosAngleOp_eq_diagonal]; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp)

/-- If `b` is not an integer multiple of `π / N` and `a * ε ≠ 0`, then the eigenvalues of the
quantized shifted Harper operator `ĥ(a, b, ε)` are strictly distinct. -/
theorem eigenvaluesInc_harperOp_injective (N : ℕ) {a b ε : ℝ}
    (hb : ∀ k : ℤ, b ≠ k * Real.pi / N) (haε : a * ε ≠ 0) :
    Function.Injective (isHermitian_harperOp N a b ε).eigenvaluesInc :=
  eigenvaluesInc_harperOp_injective_of_a_ne_zero N hb (left_ne_zero_of_mul haε) ε

/-- If `b` is not an integer multiple of `π / N` and `a * ε ≠ 0`, then the ascending eigenvalue
map of `ĥ(a, b, ε)` is strictly increasing. -/
theorem eigenvaluesInc_harperOp_strictMono (N : ℕ) {a b ε : ℝ}
    (hb : ∀ k : ℤ, b ≠ k * Real.pi / N) (haε : a * ε ≠ 0) :
    StrictMono (isHermitian_harperOp N a b ε).eigenvaluesInc :=
  (isHermitian_harperOp N a b ε).eigenvaluesInc_mono.strictMono_of_injective
    (eigenvaluesInc_harperOp_injective N hb haε)

/-- If `b` is not an integer multiple of `π / N` and `a ≠ 0`, then the ascending eigenvalue map
of `ĥ(a, b, ε)` is strictly increasing for every `ε : ℝ`. -/
theorem eigenvaluesInc_harperOp_strictMono_of_a_ne_zero (N : ℕ) {a b : ℝ}
    (hb : ∀ k : ℤ, b ≠ k * Real.pi / N) (ha : a ≠ 0) (ε : ℝ) :
    StrictMono (isHermitian_harperOp N a b ε).eigenvaluesInc :=
  (isHermitian_harperOp N a b ε).eigenvaluesInc_mono.strictMono_of_injective
    (eigenvaluesInc_harperOp_injective_of_a_ne_zero N hb ha ε)

/-- Energy levels of `ĥ(a, b, ε)` (`a * ε ≠ 0`, `N ≠ 0`) are strictly separated and do not
cross at any offset `b` in the open interval `(k π / N, (k + 1) π / N)`. -/
theorem eigenvaluesInc_harperOp_strictMono_of_mem_Ioo (N : ℕ) [NeZero N] {a b ε : ℝ} (k : ℤ)
    (hb : b ∈ Set.Ioo ((k : ℝ) * Real.pi / N) (((k : ℝ) + 1) * Real.pi / N))
    (haε : a * ε ≠ 0) :
    StrictMono (isHermitian_harperOp N a b ε).eigenvaluesInc := by
  refine eigenvaluesInc_harperOp_strictMono N (fun m hm ↦ ?_) haε
  have hstep_pos : 0 < Real.pi / (N : ℝ) :=
    div_pos Real.pi_pos (Nat.cast_pos.mpr (NeZero.pos N))
  rw [hm] at hb
  have h1 : (k : ℝ) * (Real.pi / N) < (m : ℝ) * (Real.pi / N) := by
    simpa only [mul_div_assoc] using hb.1
  have h2 : (m : ℝ) * (Real.pi / N) < ((k : ℝ) + 1) * (Real.pi / N) := by
    simpa only [mul_div_assoc] using hb.2
  have hm1 : k < m := by exact_mod_cast lt_of_mul_lt_mul_right h1 hstep_pos.le
  have hm2 : m < k + 1 := by exact_mod_cast lt_of_mul_lt_mul_right h2 hstep_pos.le
  omega

/-- For `2 ≤ N`, `a * ε ≠ 0`, and `b` not an integer multiple of `π / N`, the minimum
nearest-neighbor eigenvalue spacing `minEigGap` of `ĥ(a, b, ε)` is strictly positive. -/
theorem minEigGap_harperOp_pos {N : ℕ} (hN : 2 ≤ N) {a b ε : ℝ}
    (hb : ∀ k : ℤ, b ≠ k * Real.pi / N) (haε : a * ε ≠ 0) :
    0 < minEigGap (isHermitian_harperOp N a b ε) := by
  have huniv : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  rw [minEigGap_def]
  simp only [huniv, ↓reduceDIte, Finset.lt_inf'_iff]
  intro j _
  rw [nearestEigGap_pos_iff hN]
  intro k hkj heq
  exact hkj ((Fin.cast_injective _) (eigenvaluesInc_harperOp_injective N hb haε heq))

/-- Free-rotor non-degeneracy (`ε = 0`): for `a ≠ 0` and `b` not an integer multiple of
`π / N`, the free-rotor eigenvalues `E_k(b) = a cos(2π k / N - b)` (`k : Fin N`) are pairwise
distinct. -/
theorem rotorEigenvalue_injective (N : ℕ) {a b : ℝ}
    (hb : ∀ k : ℤ, b ≠ k * Real.pi / N) (ha : a ≠ 0) :
    Function.Injective (rotorEigenvalue N a b) := by
  by_cases hN : N = 0
  · subst hN; intro j; exact Fin.elim0 j
  · have : NeZero N := ⟨hN⟩
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    intro j k heq
    rw [rotorEigenvalue_def, rotorEigenvalue_def, mul_eq_mul_left_iff] at heq
    obtain ⟨m, hm | hm⟩ := Real.cos_eq_cos_iff.mp (heq.resolve_right ha)
    · have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have h1 : 2 * Real.pi * ((k : ℝ) / N) = 2 * Real.pi * ((m : ℝ) + (j : ℝ) / N) := by
        linear_combination hm
      have h2 : (k : ℝ) / N = (m : ℝ) + (j : ℝ) / N := mul_left_cancel₀ hpi h1
      have h3 : (k : ℝ) - (j : ℝ) = (m : ℝ) * (N : ℝ) := by
        have hmul := congrArg (· * (N : ℝ)) h2
        field_simp [hNne] at hmul; linarith
      have hlt1 : -(N : ℝ) < (k : ℝ) - (j : ℝ) := by
        have : (j : ℝ) < N := Nat.cast_lt.mpr j.isLt
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg _; linarith
      have hlt2 : (k : ℝ) - (j : ℝ) < N := by
        have : (k : ℝ) < N := Nat.cast_lt.mpr k.isLt
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg _; linarith
      have hm1 : (-1 : ℤ) < m := by exact_mod_cast (show (-1 : ℝ) < m by nlinarith)
      have hm2 : m < (1 : ℤ) := by exact_mod_cast (show (m : ℝ) < 1 by nlinarith)
      have hm0 : m = 0 := by omega
      subst hm0
      exact Fin.ext (by exact_mod_cast (show (j : ℝ) = (k : ℝ) by simp at h3; linarith))
    · exfalso
      refine hb ((j : ℤ) + (k : ℤ) - m * (N : ℤ)) ?_
      have h2b : 2 * b = 2 * Real.pi * ((j : ℝ) + (k : ℝ)) / N - 2 * (m : ℝ) * Real.pi := by
        linear_combination -hm
      rw [eq_div_iff hNne]
      have hmul := congrArg (· * (N : ℝ)) h2b
      have hsimp : (2 * Real.pi * ((j : ℝ) + (k : ℝ)) / N - 2 * (m : ℝ) * Real.pi) * N =
          2 * (((j : ℝ) + (k : ℝ) - (m : ℝ) * (N : ℝ)) * Real.pi) := by
        field_simp [hNne]
      rw [hsimp] at hmul
      push_cast
      linarith

/-! ### Generalized Polynomial Potentials `V(Ẑ, Ẑ†)` and Symmetries -/

/-- Polynomial clock potential `V(Ẑ, Ẑ†) = ∑_{(m,n)} P_{m,n} Ẑ^m (Ẑ†)^n` evaluated at
`(clockOp N, (clockOp N)ᴴ)` for a bivariate complex polynomial `P : MvPolynomial (Fin 2) ℂ`. -/
noncomputable def clockPolyPotential (N : ℕ) (P : MvPolynomial (Fin 2) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ d ∈ P.support, P.coeff d • (clockOp N ^ d 0 * (clockOp N)ᴴ ^ d 1)

/-- Definitional equation for `clockPolyPotential`. -/
theorem clockPolyPotential_def (N : ℕ) (P : MvPolynomial (Fin 2) ℂ) :
    clockPolyPotential N P =
      ∑ d ∈ P.support, P.coeff d • (clockOp N ^ d 0 * (clockOp N)ᴴ ^ d 1) := by
  rfl

/-- Trigonometric polynomial potential
`Q(cos φ̂, sin φ̂) = ∑_{(m,n)} Q_{m,n} (cos φ̂)^m (sin φ̂)^n` evaluated at
`(cosAngleOp N, sinAngleOp N)` for a bivariate real polynomial `Q : MvPolynomial (Fin 2) ℝ`. -/
noncomputable def trigPolyPotential (N : ℕ) (Q : MvPolynomial (Fin 2) ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ d ∈ Q.support, (Q.coeff d : ℂ) • (cosAngleOp N ^ d 0 * sinAngleOp N ^ d 1)

/-- Definitional equation for `trigPolyPotential`. -/
theorem trigPolyPotential_def (N : ℕ) (Q : MvPolynomial (Fin 2) ℝ) :
    trigPolyPotential N Q =
      ∑ d ∈ Q.support, (Q.coeff d : ℂ) • (cosAngleOp N ^ d 0 * sinAngleOp N ^ d 1) := by
  rfl

/-- Generalized quantized shifted Harper operator
`k̂(a, b, ε) = a cos(p̂ - b) + ε V(Ẑ, Ẑ†)` with polynomial clock potential `V(Ẑ, Ẑ†)`. -/
noncomputable def genHarperOp (N : ℕ) (a b ε : ℝ) (P : MvPolynomial (Fin 2) ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (a : ℂ) • cosShiftedMomentumOp N b + (ε : ℂ) • clockPolyPotential N P

/-- Definitional equation for `genHarperOp`. -/
theorem genHarperOp_def (N : ℕ) (a b ε : ℝ) (P : MvPolynomial (Fin 2) ℂ) :
    genHarperOp N a b ε P =
      (a : ℂ) • cosShiftedMomentumOp N b + (ε : ℂ) • clockPolyPotential N P := by
  rfl

private lemma diagonal_pow {N : ℕ} (d : Fin N → ℂ) (m : ℕ) :
    (Matrix.diagonal d) ^ m = Matrix.diagonal fun j : Fin N ↦ d j ^ m := by
  induction m with
  | zero => ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  | succ m ih => rw [pow_succ, ih, Matrix.diagonal_mul_diagonal]; rfl

private lemma sinAngleOp_eq_diagonal (N : ℕ) :
    sinAngleOp N =
      Matrix.diagonal fun j : Fin N ↦ ((Real.sin (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) := by
  rw [sinAngleOp_def, conjTranspose_clockOp_eq_diagonal, clockOp_def]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij
    rw [inv_pow, omega_def, ← Complex.exp_nat_mul, ← Complex.exp_neg,
      show ((i : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (N : ℂ)) =
        ((2 * Real.pi * (i : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -(((2 * Real.pi * (i : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
        -((2 * Real.pi * (i : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by ring]
    have hexp :
        Complex.exp (((2 * Real.pi * (i : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) -
          Complex.exp (-((2 * Real.pi * (i : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I) =
          2 * Complex.I * Complex.sin ((2 * Real.pi * (i : ℝ) / (N : ℝ) : ℝ) : ℂ) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
    rw [hexp, ← Complex.ofReal_sin]
    have h2I : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [h2I]
  · simp

private lemma clockPolyPotential_eq_diagonal (N : ℕ) (P : MvPolynomial (Fin 2) ℂ) :
    clockPolyPotential N P =
      Matrix.diagonal fun j : Fin N ↦
        MvPolynomial.aeval ![omega N ^ (j : ℕ), (omega N)⁻¹ ^ (j : ℕ)] P := by
  rw [clockPolyPotential_def, conjTranspose_clockOp_eq_diagonal, clockOp_def]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, diagonal_pow,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Algebra.algebraMap_self, RingHom.id_apply]
  · simp [hij]

private lemma trigPolyPotential_eq_diagonal (N : ℕ) (Q : MvPolynomial (Fin 2) ℝ) :
    trigPolyPotential N Q =
      Matrix.diagonal fun j : Fin N ↦
        ((MvPolynomial.aeval
          ![Real.cos (2 * Real.pi * (j : ℝ) / N),
            Real.sin (2 * Real.pi * (j : ℝ) / N)] Q : ℝ) : ℂ) := by
  rw [trigPolyPotential_def, cosAngleOp_eq_diagonal, sinAngleOp_eq_diagonal]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, diagonal_pow,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Fin.prod_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Algebra.algebraMap_self, RingHom.id_apply, Complex.ofReal_sum, Complex.ofReal_mul,
      Complex.ofReal_pow]
  · simp [hij]

/-- Off-diagonal entries of `clockPolyPotential` vanish in the conventional angle basis. -/
@[simp, grind =]
theorem clockPolyPotential_apply_of_ne (N : ℕ) (P : MvPolynomial (Fin 2) ℂ) {i j : Fin N}
    (hij : i ≠ j) :
    clockPolyPotential N P i j = 0 := by
  rw [clockPolyPotential_eq_diagonal, Matrix.diagonal_apply_ne _ hij]

/-- Off-diagonal entries of `trigPolyPotential` vanish in the conventional angle basis. -/
@[simp, grind =]
theorem trigPolyPotential_apply_of_ne (N : ℕ) (Q : MvPolynomial (Fin 2) ℝ) {i j : Fin N}
    (hij : i ≠ j) :
    trigPolyPotential N Q i j = 0 := by
  rw [trigPolyPotential_eq_diagonal, Matrix.diagonal_apply_ne _ hij]

/-- Every real polynomial potential `Q(cos φ̂, sin φ̂)` in the trigonometric operators
`cos φ̂ = (Ẑ + Ẑ†) / 2` and `sin φ̂ = (Ẑ - Ẑ†) / (2 i)` is expressible as a complex
polynomial potential `V(Ẑ, Ẑ†)` in `Ẑ` and `Ẑ†`. -/
theorem exists_clockPolyPotential_eq_trigPolyPotential (N : ℕ) (Q : MvPolynomial (Fin 2) ℝ) :
    ∃ P : MvPolynomial (Fin 2) ℂ, trigPolyPotential N Q = clockPolyPotential N P := by
  let cosP : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X 0 + MvPolynomial.X 1)
  let sinP : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.C (1 / (2 * Complex.I)) * (MvPolynomial.X 0 - MvPolynomial.X 1)
  refine ⟨MvPolynomial.aeval ![cosP, sinP] (MvPolynomial.map (algebraMap ℝ ℂ) Q), ?_⟩
  rw [trigPolyPotential_eq_diagonal, clockPolyPotential_eq_diagonal]
  congr 1; ext j
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_map_algebraMap]
  have h0 : MvPolynomial.aeval ![omega N ^ (j : ℕ), (omega N)⁻¹ ^ (j : ℕ)] cosP =
      ((Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) := by
    have hdiag : cosAngleOp N j j = ((Real.cos (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) := by
      rw [cosAngleOp_eq_diagonal, Matrix.diagonal_apply_eq]
    rw [cosAngleOp_def, conjTranspose_clockOp_eq_diagonal, clockOp_def] at hdiag
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply_eq,
      smul_eq_mul] at hdiag
    simpa [cosP] using hdiag
  have h1 : MvPolynomial.aeval ![omega N ^ (j : ℕ), (omega N)⁻¹ ^ (j : ℕ)] sinP =
      ((Real.sin (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) := by
    have hdiag : sinAngleOp N j j = ((Real.sin (2 * Real.pi * (j : ℝ) / N) : ℝ) : ℂ) := by
      rw [sinAngleOp_eq_diagonal, Matrix.diagonal_apply_eq]
    rw [sinAngleOp_def, conjTranspose_clockOp_eq_diagonal, clockOp_def] at hdiag
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      smul_eq_mul] at hdiag
    simpa [sinP] using hdiag
  have hvec :
      (fun i : Fin 2 ↦
        MvPolynomial.aeval ![omega N ^ (j : ℕ), (omega N)⁻¹ ^ (j : ℕ)] (![cosP, sinP] i)) =
      (fun i : Fin 2 ↦
        algebraMap ℝ ℂ
          (![Real.cos (2 * Real.pi * (j : ℝ) / N),
            Real.sin (2 * Real.pi * (j : ℝ) / N)] i)) := by
    ext i; fin_cases i
    · simpa [Complex.coe_algebraMap] using h0
    · simpa [Complex.coe_algebraMap] using h1
  rw [hvec]
  exact MvPolynomial.comp_aeval_apply
    ![Real.cos (2 * Real.pi * (j : ℝ) / N), Real.sin (2 * Real.pi * (j : ℝ) / N)]
    (Algebra.ofId ℝ ℂ) Q

/-- Every real polynomial potential `Q(cos φ̂, sin φ̂)` in the Hermitian angle operators
`cos φ̂` and `sin φ̂` is Hermitian. -/
theorem isHermitian_trigPolyPotential (N : ℕ) (Q : MvPolynomial (Fin 2) ℝ) :
    (trigPolyPotential N Q).IsHermitian := by
  rw [trigPolyPotential_eq_diagonal]
  exact isHermitian_real_diagonal N _

/-- Every Hermitian clock-polynomial potential `V(Ẑ, Ẑ†)` is diagonal with real entries in the
conventional angle basis. -/
theorem exists_real_diagonal_of_isHermitian_clockPolyPotential (N : ℕ)
    {P : MvPolynomial (Fin 2) ℂ} (hP : (clockPolyPotential N P).IsHermitian) :
    ∃ v : Fin N → ℝ, clockPolyPotential N P = Matrix.diagonal fun j : Fin N ↦ (v j : ℂ) := by
  refine ⟨fun j ↦ (clockPolyPotential N P j j).re, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij; rw [Matrix.diagonal_apply_eq]
    have hself := congrFun (congrFun hP.eq i) i
    rw [Matrix.conjTranspose_apply, RCLike.star_def] at hself
    exact (Complex.conj_eq_iff_re.mp hself).symm
  · rw [clockPolyPotential_apply_of_ne N P hij, Matrix.diagonal_apply_ne _ hij]

/-- Whenever the polynomial potential `V(Ẑ, Ẑ†)` is Hermitian, the generalized shifted Harper
operator `k̂(a, b, ε)` is Hermitian. -/
theorem isHermitian_genHarperOp (N : ℕ) (a b ε : ℝ) {P : MvPolynomial (Fin 2) ℂ}
    (hP : (clockPolyPotential N P).IsHermitian) :
    (genHarperOp N a b ε P).IsHermitian :=
  (isHermitian_ofReal_smul (isHermitian_cosShiftedMomentumOp N b) a).add
    (isHermitian_ofReal_smul hP ε)

/-- Specializing `genHarperOp` to `P(Z₀, Z₁) = (1 / 2) (Z₀ + Z₁)` recovers `harperOp`. -/
theorem genHarperOp_cosPoly_eq_harperOp (N : ℕ) (a b ε : ℝ) :
    genHarperOp N a b ε
      (MvPolynomial.C (1 / 2 : ℂ) * (MvPolynomial.X 0 + MvPolynomial.X 1)) =
      harperOp N a b ε := by
  rw [genHarperOp_def, harperOp_def, clockPolyPotential_eq_diagonal, cosAngleOp_def,
    conjTranspose_clockOp_eq_diagonal, clockOp_def]
  congr 2; ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with hij
  · subst hij; simp
  · simp

private lemma clockOp_zpow_eq_diagonal (N : ℕ) (k : ℤ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k =
      Matrix.diagonal fun j : Fin N ↦ (omega N ^ (j : ℕ)) ^ k := by
  cases k with
  | ofNat m =>
    change (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (m : ℤ) =
      Matrix.diagonal fun j : Fin N ↦ (omega N ^ (j : ℕ)) ^ (m : ℤ)
    simp only [zpow_natCast, clockOp_def, diagonal_pow]
  | negSucc m =>
    have hpow : (clockOp N ^ (m + 1))⁻¹ = (clockOp N)ᴴ ^ (m + 1) := by
      refine Matrix.inv_eq_left_inv ?_
      induction (m + 1) with
      | zero => simp
      | succ r ih =>
        rw [pow_succ, pow_succ', Matrix.mul_assoc, ← Matrix.mul_assoc (clockOp N)ᴴ (clockOp N),
          clockOp_conjTranspose_mul_self, Matrix.one_mul, ih]
    rw [zpow_negSucc, hpow, conjTranspose_clockOp_eq_diagonal, diagonal_pow]
    congr 1; ext j; simp only [zpow_negSucc, inv_pow]

private lemma clockOp_zpow_neg_mul_clockPolyPotential_mul_clockOp_zpow (N : ℕ)
    (P : MvPolynomial (Fin 2) ℂ) (k : ℤ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) * clockPolyPotential N P *
        (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k =
      clockPolyPotential N P := by
  have hcomm : Commute ((clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k))
      (clockPolyPotential N P) := by
    rw [Commute, SemiconjBy, clockOp_zpow_eq_diagonal, clockPolyPotential_eq_diagonal,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext j; ring
  have hcancel : (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) *
      (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k = 1 := by
    simpa only [neg_neg] using clockOp_zpow_mul_neg N (-k)
  rw [hcomm.eq, Matrix.mul_assoc, hcancel, Matrix.mul_one]

/-- Clock-power conjugation shifts the parameter `b` of `k̂(a, b, ε)` by `2π k / N`:
`Ẑ⁻ᵏ * k̂(a, r + 2π k / N, ε) * Ẑᵏ = k̂(a, r, ε)`. -/
theorem clockOp_zpow_neg_mul_genHarperOp_add_two_pi_mul_div (N : ℕ) (a r ε : ℝ)
    (P : MvPolynomial (Fin 2) ℂ) (k : ℤ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-k) *
        genHarperOp N a (r + 2 * Real.pi * k / N) ε P *
        (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k =
      genHarperOp N a r ε P := by
  rw [genHarperOp_def, genHarperOp_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    clockOp_zpow_neg_mul_cosShiftedMomentumOp_mul_clockOp_zpow,
    clockOp_zpow_neg_mul_clockPolyPotential_mul_clockOp_zpow]

private lemma clockOp_zpow_unitary (N : ℕ) (k : ℤ) :
    ((clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k)ᴴ *
      (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ k = 1 := by
  rw [clockOp_zpow_conjTranspose]
  simpa only [neg_neg] using clockOp_zpow_mul_neg N (-k)

/-- Real-spectrum invariance of `k̂(a, b, ε)` under parameter shifts `b ↦ r + 2π k / N`. -/
theorem spectrum_real_genHarperOp_add_two_pi_mul_div (N : ℕ) (a r ε : ℝ)
    (P : MvPolynomial (Fin 2) ℂ) (k : ℤ) :
    spectrum ℝ (genHarperOp N a (r + 2 * Real.pi * k / N) ε P) =
      spectrum ℝ (genHarperOp N a r ε P) := by
  rw [← clockOp_zpow_neg_mul_genHarperOp_add_two_pi_mul_div N a r ε P k,
    ← clockOp_zpow_conjTranspose]
  exact (spectrum_real_unitary_conj (clockOp_zpow_unitary N k)).symm

/-- Real-spectrum invariance of `k̂(a, 2π k / N, ε)` relative to `k̂(a, 0, ε)`. -/
theorem spectrum_real_genHarperOp_two_pi_mul_div (N : ℕ) (a ε : ℝ)
    (P : MvPolynomial (Fin 2) ℂ) (k : ℤ) :
    spectrum ℝ (genHarperOp N a (2 * Real.pi * k / N) ε P) =
      spectrum ℝ (genHarperOp N a 0 ε P) := by
  simpa only [zero_add] using spectrum_real_genHarperOp_add_two_pi_mul_div N a 0 ε P k

/-- For any Hermitian polynomial potential `V(Ẑ, Ẑ†)`, `a ≠ 0`, and `b` not an integer
multiple of `π / N`, the eigenvalues of `k̂(a, b, ε)` are strictly distinct. -/
theorem eigenvaluesInc_genHarperOp_injective (N : ℕ) {a b : ℝ} (ε : ℝ)
    {P : MvPolynomial (Fin 2) ℂ} (hP : (clockPolyPotential N P).IsHermitian)
    (hb : ∀ k : ℤ, b ≠ k * Real.pi / N) (ha : a ≠ 0) :
    Function.Injective (isHermitian_genHarperOp N a b ε hP).eigenvaluesInc := by
  obtain ⟨v, hv⟩ := exists_real_diagonal_of_isHermitian_clockPolyPotential N hP
  exact eigenvaluesInc_ofReal_smul_add_real_diagonal_injective N hb ha (fun j ↦ ε * v j)
    (isHermitian_genHarperOp N a b ε hP) (by
      rw [genHarperOp_def, hv]; ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp)

/-- Specialization of `eigenvaluesInc_genHarperOp_injective` under `a * ε ≠ 0`. -/
theorem eigenvaluesInc_genHarperOp_injective_of_mul_ne_zero (N : ℕ) {a b ε : ℝ}
    {P : MvPolynomial (Fin 2) ℂ} (hP : (clockPolyPotential N P).IsHermitian)
    (hb : ∀ k : ℤ, b ≠ k * Real.pi / N) (haε : a * ε ≠ 0) :
    Function.Injective (isHermitian_genHarperOp N a b ε hP).eigenvaluesInc :=
  eigenvaluesInc_genHarperOp_injective N ε hP hb (left_ne_zero_of_mul haε)

private lemma parityOp_mul_clockPolyPotential_mul_parityOp {N : ℕ}
    {P : MvPolynomial (Fin 2) ℂ} (hcomm : Commute (clockPolyPotential N P) (parityOp N)) :
    parityOp N * clockPolyPotential N P * parityOp N = clockPolyPotential N P := by
  rw [Matrix.mul_assoc, hcomm.eq, ← Matrix.mul_assoc, parityOp_mul_self, Matrix.one_mul]

/-- When `V(Ẑ, Ẑ†)` commutes with the parity operator `P̂`, parity conjugation negates the
offset `b` of `k̂(a, b, ε)`: `P̂ * k̂(a, b, ε) * P̂ = k̂(a, -b, ε)`. -/
theorem parityOp_mul_genHarperOp_mul_parityOp (N : ℕ) (a b ε : ℝ)
    {P : MvPolynomial (Fin 2) ℂ} (hcomm : Commute (clockPolyPotential N P) (parityOp N)) :
    parityOp N * genHarperOp N a b ε P * parityOp N = genHarperOp N a (-b) ε P := by
  rw [genHarperOp_def, genHarperOp_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    parityOp_mul_cosShiftedMomentumOp_mul_parityOp,
    parityOp_mul_clockPolyPotential_mul_parityOp hcomm]

private lemma commute_of_mul_self_eq_one {N : ℕ} {V H : Matrix (Fin N) (Fin N) ℂ}
    (hV : V * V = 1) (hconj : V * H * V = H) : Commute V H := by
  rw [Commute, SemiconjBy]
  calc V * H = (V * H * V) * V := by simp only [Matrix.mul_assoc, hV, Matrix.mul_one]
    _ = H * V := by rw [hconj]

/-- When `V(Ẑ, Ẑ†)` commutes with `P̂`, the real spectrum of `k̂(a, b, ε)` is invariant under
sign flip `b ↦ -b`. -/
theorem spectrum_real_genHarperOp_neg_b (N : ℕ) (a b ε : ℝ) {P : MvPolynomial (Fin 2) ℂ}
    (hcomm : Commute (clockPolyPotential N P) (parityOp N)) :
    spectrum ℝ (genHarperOp N a b ε P) = spectrum ℝ (genHarperOp N a (-b) ε P) := by
  have hU : (parityOp N)ᴴ * parityOp N = 1 := by rw [parityOp_conjTranspose, parityOp_mul_self]
  have hconj :
      (parityOp N)ᴴ * genHarperOp N a b ε P * parityOp N = genHarperOp N a (-b) ε P := by
    rw [parityOp_conjTranspose, parityOp_mul_genHarperOp_mul_parityOp N a b ε hcomm]
  rw [← hconj]; exact (spectrum_real_unitary_conj hU).symm

/-- Combined shift `b ↦ r + 2π / N` and sign-flip `b ↦ -r` real-spectrum invariance for
`k̂(a, b, ε)` when `V(Ẑ, Ẑ†)` commutes with `P̂`. -/
theorem spectrum_real_genHarperOp_add_two_pi_div_eq_and_neg (N : ℕ) (a r ε : ℝ)
    {P : MvPolynomial (Fin 2) ℂ} (hcomm : Commute (clockPolyPotential N P) (parityOp N)) :
    spectrum ℝ (genHarperOp N a (r + 2 * Real.pi / N) ε P) =
        spectrum ℝ (genHarperOp N a r ε P) ∧
      spectrum ℝ (genHarperOp N a (r + 2 * Real.pi / N) ε P) =
        spectrum ℝ (genHarperOp N a (-r) ε P) := by
  have hshift : spectrum ℝ (genHarperOp N a (r + 2 * Real.pi / N) ε P) =
      spectrum ℝ (genHarperOp N a r ε P) := by
    simpa only [Int.cast_one, mul_one] using
      spectrum_real_genHarperOp_add_two_pi_mul_div N a r ε P 1
  exact ⟨hshift, hshift.trans (spectrum_real_genHarperOp_neg_b N a r ε hcomm)⟩

/-- Half-step reflection conjugation around `b = π / N` for `k̂(a, b, ε)` when `V(Ẑ, Ẑ†)`
commutes with `P̂`: `P̂ * Ẑ† * k̂(a, π / N + δ, ε) * (Ẑ * P̂) = k̂(a, π / N - δ, ε)`. -/
theorem parityOp_mul_conjTranspose_clockOp_mul_genHarperOp_pi_div_add (N : ℕ) (a δ ε : ℝ)
    {P : MvPolynomial (Fin 2) ℂ} (hcomm : Commute (clockPolyPotential N P) (parityOp N)) :
    parityOp N * (clockOp N)ᴴ * genHarperOp N a (Real.pi / N + δ) ε P *
        (clockOp N * parityOp N) =
      genHarperOp N a (Real.pi / N - δ) ε P := by
  have harg : -Real.pi / (N : ℝ) + δ + 2 * Real.pi * ((1 : ℤ) : ℝ) / (N : ℝ) =
      Real.pi / (N : ℝ) + δ := by push_cast; ring
  have hZ : (clockOp N)ᴴ * genHarperOp N a (Real.pi / N + δ) ε P * clockOp N =
      genHarperOp N a (-Real.pi / N + δ) ε P := by
    have h := clockOp_zpow_neg_mul_genHarperOp_add_two_pi_mul_div N a (-Real.pi / N + δ) ε P 1
    rwa [harg, zpow_neg_one, clockOp_inv_eq_conjTranspose, zpow_one] at h
  calc parityOp N * (clockOp N)ᴴ * genHarperOp N a (Real.pi / N + δ) ε P *
          (clockOp N * parityOp N)
      = parityOp N * ((clockOp N)ᴴ * genHarperOp N a (Real.pi / N + δ) ε P * clockOp N) *
          parityOp N := by simp only [Matrix.mul_assoc]
    _ = genHarperOp N a (-(-Real.pi / N + δ)) ε P := by
          rw [hZ, parityOp_mul_genHarperOp_mul_parityOp N a _ ε hcomm]
    _ = genHarperOp N a (Real.pi / N - δ) ε P := by congr 1; ring

/-- Odd half-step real-spectrum reflection around `(2 k + 1) π / N` for `k̂(a, b, ε)` when
`V(Ẑ, Ẑ†)` commutes with `P̂`. -/
theorem spectrum_real_genHarperOp_odd_pi_div_add (N : ℕ) (a δ ε : ℝ) (k : ℤ)
    {P : MvPolynomial (Fin 2) ℂ} (hcomm : Commute (clockPolyPotential N P) (parityOp N)) :
    spectrum ℝ (genHarperOp N a ((2 * k + 1) * Real.pi / N + δ) ε P) =
      spectrum ℝ (genHarperOp N a (Real.pi / N - δ) ε P) := by
  have harg : (2 * (k : ℝ) + 1) * Real.pi / (N : ℝ) + δ =
      (Real.pi / (N : ℝ) + δ) + 2 * Real.pi * (k : ℝ) / (N : ℝ) := by ring
  have hU : (clockOp N * parityOp N)ᴴ * (clockOp N * parityOp N) = 1 := by
    rw [Matrix.conjTranspose_mul, parityOp_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (clockOp N)ᴴ (clockOp N), clockOp_conjTranspose_mul_self,
      Matrix.one_mul, parityOp_mul_self]
  have hconj : (clockOp N * parityOp N)ᴴ * genHarperOp N a (Real.pi / N + δ) ε P *
      (clockOp N * parityOp N) = genHarperOp N a (Real.pi / N - δ) ε P := by
    rw [Matrix.conjTranspose_mul, parityOp_conjTranspose]
    exact parityOp_mul_conjTranspose_clockOp_mul_genHarperOp_pi_div_add N a δ ε hcomm
  rw [harg, spectrum_real_genHarperOp_add_two_pi_mul_div, ← hconj]
  exact (spectrum_real_unitary_conj hU).symm

private lemma clockOp_zpow_mul_parityOp (N : ℕ) (m : ℤ) :
    (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ m * parityOp N =
      parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-m) := by
  calc (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ m * parityOp N
      = (parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-m) * parityOp N) *
          parityOp N := by rw [parityOp_mul_clockOp_zpow_mul_parityOp, neg_neg]
    _ = parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-m) := by
          rw [Matrix.mul_assoc, parityOp_mul_self, Matrix.mul_one]

private lemma parityOp_mul_clockOp_zpow_sq (N : ℕ) (m : ℤ) :
    (parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ m) *
      (parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ m) = 1 := by
  calc (parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ m) *
        (parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ m)
      = (parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ m * parityOp N) *
          (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ m := by simp only [Matrix.mul_assoc]
    _ = (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-m) *
          (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ m := by
          rw [parityOp_mul_clockOp_zpow_mul_parityOp]
    _ = 1 := by simpa only [neg_neg] using clockOp_zpow_mul_neg N (-m)

/-- At `b = π / N`, `P̂ * Ẑ†` commutes with `k̂(a, π / N, ε)` whenever `V(Ẑ, Ẑ†)` commutes
with `P̂`. -/
theorem commute_parityOp_mul_conjTranspose_clockOp_genHarperOp_pi_div (N : ℕ) (a ε : ℝ)
    {P : MvPolynomial (Fin 2) ℂ} (hcomm : Commute (clockPolyPotential N P) (parityOp N)) :
    Commute (parityOp N * (clockOp N)ᴴ) (genHarperOp N a (Real.pi / N) ε P) := by
  have hsq : (parityOp N * (clockOp N)ᴴ) * (parityOp N * (clockOp N)ᴴ) = 1 := by
    have h := parityOp_mul_clockOp_zpow_sq N (-1)
    rwa [zpow_neg_one, clockOp_inv_eq_conjTranspose] at h
  have hflip : clockOp N * parityOp N = parityOp N * (clockOp N)ᴴ := by
    have h := clockOp_zpow_mul_parityOp N 1
    rwa [zpow_one, zpow_neg_one, clockOp_inv_eq_conjTranspose] at h
  have hconj := parityOp_mul_conjTranspose_clockOp_mul_genHarperOp_pi_div_add N a 0 ε hcomm
  simp only [add_zero, sub_zero, hflip] at hconj
  exact commute_of_mul_self_eq_one hsq hconj

/-- Symmetry commutator at even multiples of `π / N` for `k̂(a, b, ε)` when `V(Ẑ, Ẑ†)`
commutes with `P̂`: `[P̂ * Ẑ^(-2k), k̂(a, 2π k / N, ε)] = 0`. -/
theorem commute_parityOp_mul_clockOp_zpow_even_genHarperOp (N : ℕ) (a ε : ℝ) (k : ℤ)
    {P : MvPolynomial (Fin 2) ℂ} (hcomm : Commute (clockPolyPotential N P) (parityOp N)) :
    Commute (parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-2 * k))
      (genHarperOp N a (2 * Real.pi * k / N) ε P) := by
  set Z : Matrix (Fin N) (Fin N) ℂ := clockOp N
  set V : Matrix (Fin N) (Fin N) ℂ := parityOp N * Z ^ (-2 * k)
  set H : Matrix (Fin N) (Fin N) ℂ := genHarperOp N a (2 * Real.pi * k / N) ε P
  have hV : Z ^ k * parityOp N * Z ^ (-k) = V := by
    rw [clockOp_zpow_mul_parityOp, Matrix.mul_assoc, ← clockOp_zpow_add,
      show -k + -k = -2 * k by ring]
  have hP0 : parityOp N * genHarperOp N a 0 ε P * parityOp N = genHarperOp N a 0 ε P := by
    simpa only [neg_zero] using parityOp_mul_genHarperOp_mul_parityOp N a 0 ε hcomm
  have hZZ : Z ^ (-k) * H * Z ^ k = genHarperOp N a 0 ε P := by
    simpa only [Z, H, zero_add] using
      clockOp_zpow_neg_mul_genHarperOp_add_two_pi_mul_div N a 0 ε P k
  have hconj : V * H * V = H := by
    calc V * H * V
        = Z ^ k * (parityOp N * (Z ^ (-k) * H * Z ^ k) * parityOp N) * Z ^ (-k) := by
            rw [← hV]; simp only [Matrix.mul_assoc]
      _ = (Z ^ k * Z ^ (-k)) * H * (Z ^ k * Z ^ (-k)) := by
            rw [hZZ, hP0, ← hZZ]; simp only [Matrix.mul_assoc]
      _ = H := by rw [clockOp_zpow_mul_neg, Matrix.one_mul, Matrix.mul_one]
  exact commute_of_mul_self_eq_one (parityOp_mul_clockOp_zpow_sq N (-2 * k)) hconj

/-- Symmetry commutator at odd multiples of `π / N` for `k̂(a, b, ε)` when `V(Ẑ, Ẑ†)`
commutes with `P̂`: `[P̂ * Ẑ^(-(2k+1)), k̂(a, π (2k + 1) / N, ε)] = 0`. -/
theorem commute_parityOp_mul_clockOp_zpow_odd_genHarperOp (N : ℕ) (a ε : ℝ) (k : ℤ)
    {P : MvPolynomial (Fin 2) ℂ} (hcomm : Commute (clockPolyPotential N P) (parityOp N)) :
    Commute (parityOp N * (clockOp N : Matrix (Fin N) (Fin N) ℂ) ^ (-(2 * k + 1)))
      (genHarperOp N a (Real.pi * (2 * k + 1) / N) ε P) := by
  set Z : Matrix (Fin N) (Fin N) ℂ := clockOp N
  set W : Matrix (Fin N) (Fin N) ℂ := parityOp N * Z ^ (-(2 * k + 1))
  set H : Matrix (Fin N) (Fin N) ℂ := genHarperOp N a (Real.pi * (2 * k + 1) / N) ε P
  have harg : Real.pi * (2 * (k : ℝ) + 1) / (N : ℝ) =
      Real.pi / (N : ℝ) + 2 * Real.pi * (k : ℝ) / (N : ℝ) := by ring
  have hZZ : Z ^ (-k) * H * Z ^ k = genHarperOp N a (Real.pi / N) ε P := by
    dsimp only [Z, H]; rw [harg]
    exact clockOp_zpow_neg_mul_genHarperOp_add_two_pi_mul_div N a (Real.pi / N) ε P k
  have hPpi : parityOp N * Zᴴ * genHarperOp N a (Real.pi / N) ε P * (Z * parityOp N) =
      genHarperOp N a (Real.pi / N) ε P := by
    simpa only [Z, add_zero, sub_zero] using
      parityOp_mul_conjTranspose_clockOp_mul_genHarperOp_pi_div_add N a 0 ε hcomm
  have hZk1 : Z ^ k * Z = Z ^ (k + 1) := by rw [clockOp_zpow_add, zpow_one]
  have hZk_adj : Z ^ (-k) * Zᴴ = Z ^ (-k + -1) := by
    rw [clockOp_zpow_add, zpow_neg_one, clockOp_inv_eq_conjTranspose]
  have hL : Z ^ k * parityOp N * Zᴴ * Z ^ (-k) = W := by
    rw [clockOp_zpow_mul_parityOp, Matrix.mul_assoc (parityOp N), hZk_adj, Matrix.mul_assoc,
      ← clockOp_zpow_add, show -k + -1 + -k = -(2 * k + 1) by ring]
  have hR : Z ^ k * Z * parityOp N * Z ^ (-k) = W := by
    rw [hZk1, clockOp_zpow_mul_parityOp, Matrix.mul_assoc, ← clockOp_zpow_add,
      show -(k + 1) + -k = -(2 * k + 1) by ring]
  have hconj : W * H * W = H := by
    calc W * H * W
        = (Z ^ k * parityOp N * Zᴴ * Z ^ (-k)) * H *
            (Z ^ k * Z * parityOp N * Z ^ (-k)) := by rw [hL, hR]
      _ = Z ^ k * (parityOp N * Zᴴ * (Z ^ (-k) * H * Z ^ k) * (Z * parityOp N)) *
            Z ^ (-k) := by simp only [Matrix.mul_assoc]
      _ = (Z ^ k * Z ^ (-k)) * H * (Z ^ k * Z ^ (-k)) := by
            rw [hZZ, hPpi, ← hZZ]; simp only [Matrix.mul_assoc]
      _ = H := by rw [clockOp_zpow_mul_neg, Matrix.one_mul, Matrix.mul_one]
  exact commute_of_mul_self_eq_one (parityOp_mul_clockOp_zpow_sq N (-(2 * k + 1))) hconj

end Papers.arxiv_2507_11696

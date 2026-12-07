module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Szilárd Szalay, "The three kinds of
   three-qubit entanglement", arXiv:2511.07617 (v3), https://arxiv.org/abs/2511.07617v3, DOI:
   https://doi.org/10.22331/q-2026-10-22-2242. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07617.Defs

import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Reduced States, Local Unitary Invariants, and Polynomial Identities

Proves Hermiticity, positive semidefiniteness, trace identities, and local unitary covariance for
`densityOp`, `reduced₁`, and `reduced₂`; $\mathrm{LU}$-invariance of `invI₀`, `invI`, `invI₄`, and
`invI₅`; subsystem-index independence of `invI₄`; the $2 \times 2$ Cayley--Hamilton trace-cube
identity; and the invariant formulas for `concurrence`, `wMeasure`, and `threeTangle`.

## Main declarations

- Reduced states & traces: `densityOp_isHermitian`, `densityOp_posSemidef`,
  `reduced₁_isHermitian`, `reduced₁_posSemidef`, `reduced₂_posSemidef`, `reduced₂_isHermitian`,
  `norm_sq_eq_invI₀`, `trace_densityOp`, `trace_reduced₁`, `trace_reduced₁_eq_invI₀`,
  `trace_reduced₂`, `trace_reduced₂_eq_invI₀`, `reduced₁_apply`, `reduced₁_zero_apply`,
  `reduced₁_one_apply`, `reduced₁_two_apply`, `reduced₂_apply`
- Trace-cube identity: `matrix_fin_two_trace_cube_identity`
- Local unitary covariance & invariants: `densityOp_localAction`, `reduced₁_localAction_unitary`,
  `reduced₂_localAction_unitary`, `invI₀_lu_invariant`, `invI_lu_invariant`, `invI₄_lu_invariant`,
  `cayleyHyperdet_localAction`, `invI₅_lu_invariant`, `invI₄_independent`
- Entanglement measure invariant identities & discrepancy refutation: `concurrence_sq_eq_invs`,
  `concurrence_sq_eq_linearEntropy`, `concurrence_sq_eq_four_det`,
  `concurrence_eq_sqrt_linearEntropy`, `concurrence_eq_two_sqrt_det`, `wMeasure_sq_eq_invs`,
  `threeTangle_sq_eq_invs`, `threeTangle_sq_ne_four_invI₅_psiGHZ`,
  `exists_norm_one_threeTangle_sq_ne_four_invI₅`

## Source correspondence

Corresponds to `3qbW.tex` (`arXiv:2511.07617v3`), Section 2
(lines 225--235, 372--403, 482--548) and Appendix A.2 (lines 1112--1120), proved under standard
Lean axioms.

## Formalization notes

Statement discrepancy (`3qbW.tex:543`, `\eqref{eq:invsbyI}`): the source text writes
$\tau^2 = 4 I_5$, whereas lines 402 and 516 define $\tau = 4|\mathrm{Det}(\psi)|$ and
$I_5 = |\mathrm{Det}(\psi)|^2$, so the exact identity is $\tau^2 = 16 I_5$
(`threeTangle_sq_eq_invs`), with the factor-$4$ variant refuted on `psiGHZ` by
`threeTangle_sq_ne_four_invI₅_psiGHZ`.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Kronecker Matrix

namespace Papers.arxiv_2511_07617

/-! ### 1. Density Operators and Reduced State Properties -/

/-- The rank-one density operator `densityOp ψ` is Hermitian. -/
theorem densityOp_isHermitian (ψ : ThreeQubitVec) : (densityOp ψ).IsHermitian := by
  rw [densityOp_def]; exact Matrix.pureStateDensity_isHermitian ψ

/-- The rank-one density operator `densityOp ψ` is positive semidefinite. -/
theorem densityOp_posSemidef (ψ : ThreeQubitVec) : (densityOp ψ).PosSemidef := by
  rw [densityOp_def]; exact Matrix.pureStateDensity_posSemidef ψ

/-- The single-qubit reduced operator `reduced₁ a ψ` is Hermitian. -/
theorem reduced₁_isHermitian (a : Fin 3) (ψ : ThreeQubitVec) : (reduced₁ a ψ).IsHermitian := by
  rw [reduced₁_def]; exact (densityOp_isHermitian ψ).marginal

/-- The single-qubit reduced operator `reduced₁ a ψ` is positive semidefinite. -/
theorem reduced₁_posSemidef (a : Fin 3) (ψ : ThreeQubitVec) : (reduced₁ a ψ).PosSemidef := by
  rw [reduced₁_def]; exact (densityOp_posSemidef ψ).marginal

/-- The two-qubit reduced operator `reduced₂ a ψ` is positive semidefinite. -/
theorem reduced₂_posSemidef (a : Fin 3) (ψ : ThreeQubitVec) : (reduced₂ a ψ).PosSemidef := by
  rw [reduced₂_def]
  exact ((Matrix.posSemidef_sitePerm_iff a (densityOp ψ)).mpr
    (densityOp_posSemidef ψ)).partialTraceRight

/-- The two-qubit reduced operator `reduced₂ a ψ` is Hermitian. -/
theorem reduced₂_isHermitian (a : Fin 3) (ψ : ThreeQubitVec) : (reduced₂ a ψ).IsHermitian :=
  (reduced₂_posSemidef a ψ).isHermitian

/-- The norm squared `‖ψ‖ ^ 2` equals the degree-2 invariant `invI₀ ψ`. -/
theorem norm_sq_eq_invI₀ (ψ : ThreeQubitVec) : ‖ψ‖ ^ 2 = invI₀ ψ := by
  rw [invI₀_def, densityOp_def, Matrix.trace_pureStateDensity, RCLike.ofReal_re]

/-- The trace of `densityOp ψ` equals `(invI₀ ψ : ℂ)`. -/
theorem trace_densityOp (ψ : ThreeQubitVec) : (densityOp ψ).trace = (invI₀ ψ : ℂ) := by
  rw [densityOp_def, Matrix.trace_pureStateDensity, norm_sq_eq_invI₀]; rfl

/-- The trace of `reduced₁ a ψ` equals `(invI₀ ψ : ℂ)`. -/
theorem trace_reduced₁ (a : Fin 3) (ψ : ThreeQubitVec) :
    (reduced₁ a ψ).trace = (invI₀ ψ : ℂ) := by
  rw [reduced₁_def, Matrix.trace_marginal, trace_densityOp]

/-- The real part of the trace of `reduced₁ a ψ` equals `invI₀ ψ`. -/
theorem trace_reduced₁_eq_invI₀ (a : Fin 3) (ψ : ThreeQubitVec) :
    RCLike.re (reduced₁ a ψ).trace = invI₀ ψ := by
  rw [trace_reduced₁]; exact Complex.ofReal_re _

/-- The trace of `reduced₂ a ψ` equals `(invI₀ ψ : ℂ)`. -/
theorem trace_reduced₂ (a : Fin 3) (ψ : ThreeQubitVec) :
    (reduced₂ a ψ).trace = (invI₀ ψ : ℂ) := by
  rw [reduced₂_def, Matrix.trace_partialTraceRight, ← trace_densityOp]
  convert Matrix.trace_sitePerm a (densityOp ψ)

/-- The real part of the trace of `reduced₂ a ψ` equals `invI₀ ψ`. -/
theorem trace_reduced₂_eq_invI₀ (a : Fin 3) (ψ : ThreeQubitVec) :
    RCLike.re (reduced₂ a ψ).trace = invI₀ ψ := by
  rw [trace_reduced₂]; exact Complex.ofReal_re _

/-- Entrywise expansion of the single-qubit reduced operator `reduced₁ a ψ`. -/
theorem reduced₁_apply (a : Fin 3) (ψ : ThreeQubitVec) (i j : Fin 2) :
    reduced₁ a ψ i j = ∑ τ : ({k : Fin 3 // k ≠ a} → Fin 2),
      ψ.ofLp ((Matrix.piSplitRight a (fun _ ↦ Fin 2)).symm (τ, i)) *
        star (ψ.ofLp ((Matrix.piSplitRight a (fun _ ↦ Fin 2)).symm (τ, j))) := by
  rw [reduced₁_def, Matrix.marginal_apply]; simp only [densityOp_apply]

private lemma piSplitRight_zero_symm (τ : {k : Fin 3 // k ≠ 0} → Fin 2) (i : Fin 2) :
    (Matrix.piSplitRight (0 : Fin 3) (fun _ ↦ Fin 2)).symm (τ, i) =
      idx₃ i (τ ⟨1, by decide⟩) (τ ⟨2, by decide⟩) := by ext x; fin_cases x <;> simp

private lemma piSplitRight_one_symm (τ : {k : Fin 3 // k ≠ 1} → Fin 2) (j : Fin 2) :
    (Matrix.piSplitRight (1 : Fin 3) (fun _ ↦ Fin 2)).symm (τ, j) =
      idx₃ (τ ⟨0, by decide⟩) j (τ ⟨2, by decide⟩) := by ext x; fin_cases x <;> simp

private lemma piSplitRight_two_symm (τ : {k : Fin 3 // k ≠ 2} → Fin 2) (k : Fin 2) :
    (Matrix.piSplitRight (2 : Fin 3) (fun _ ↦ Fin 2)).symm (τ, k) =
      idx₃ (τ ⟨0, by decide⟩) (τ ⟨1, by decide⟩) k := by ext x; fin_cases x <;> simp

private def subtypeNeZeroEquiv : ({k : Fin 3 // k ≠ 0} → Fin 2) ≃ Fin 2 × Fin 2 :=
  ⟨fun τ ↦ (τ ⟨1, by decide⟩, τ ⟨2, by decide⟩), fun p k ↦ if k.1 = 1 then p.1 else p.2,
   fun τ ↦ by ext ⟨k, hk⟩; fin_cases k <;> (first | exact absurd rfl hk | simp), fun _ ↦ rfl⟩

private def subtypeNeOneEquiv : ({k : Fin 3 // k ≠ 1} → Fin 2) ≃ Fin 2 × Fin 2 :=
  ⟨fun τ ↦ (τ ⟨0, by decide⟩, τ ⟨2, by decide⟩), fun p k ↦ if k.1 = 0 then p.1 else p.2,
   fun τ ↦ by ext ⟨k, hk⟩; fin_cases k <;> (first | exact absurd rfl hk | simp), fun _ ↦ rfl⟩

private def subtypeNeTwoEquiv : ({k : Fin 3 // k ≠ 2} → Fin 2) ≃ Fin 2 × Fin 2 :=
  ⟨fun τ ↦ (τ ⟨0, by decide⟩, τ ⟨1, by decide⟩), fun p k ↦ if k.1 = 0 then p.1 else p.2,
   fun τ ↦ by ext ⟨k, hk⟩; fin_cases k <;> (first | exact absurd rfl hk | simp), fun _ ↦ rfl⟩

private def finThreeFunEquiv : (Fin 3 → Fin 2) ≃ Fin 2 × Fin 2 × Fin 2 where
  toFun σ := (σ 0, σ 1, σ 2)
  invFun p := idx₃ p.1 p.2.1 p.2.2
  left_inv σ := by ext x; fin_cases x <;> rfl
  right_inv _ := rfl

private lemma finThreeFunEquiv_symm_apply (p : Fin 2 × Fin 2 × Fin 2) :
    finThreeFunEquiv.symm p = idx₃ p.1 p.2.1 p.2.2 := rfl

/-- Explicit computational-basis entries of the first qubit's reduced state `reduced₁ 0 ψ`. -/
theorem reduced₁_zero_apply (ψ : ThreeQubitVec) (i i' : Fin 2) :
    reduced₁ 0 ψ i i' =
      ∑ m : Fin 2, ∑ n : Fin 2, ψ.ofLp (idx₃ i m n) * star (ψ.ofLp (idx₃ i' m n)) := by
  rw [reduced₁_apply]; simp_rw [piSplitRight_zero_symm]
  rw [← Equiv.sum_comp subtypeNeZeroEquiv.symm, Fintype.sum_prod_type]; rfl

/-- Explicit computational-basis entries of the second qubit's reduced state `reduced₁ 1 ψ`. -/
theorem reduced₁_one_apply (ψ : ThreeQubitVec) (j j' : Fin 2) :
    reduced₁ 1 ψ j j' =
      ∑ l : Fin 2, ∑ n : Fin 2, ψ.ofLp (idx₃ l j n) * star (ψ.ofLp (idx₃ l j' n)) := by
  rw [reduced₁_apply]; simp_rw [piSplitRight_one_symm]
  rw [← Equiv.sum_comp subtypeNeOneEquiv.symm, Fintype.sum_prod_type]; rfl

/-- Explicit computational-basis entries of the third qubit's reduced state `reduced₁ 2 ψ`. -/
theorem reduced₁_two_apply (ψ : ThreeQubitVec) (k k' : Fin 2) :
    reduced₁ 2 ψ k k' =
      ∑ l : Fin 2, ∑ m : Fin 2, ψ.ofLp (idx₃ l m k) * star (ψ.ofLp (idx₃ l m k')) := by
  rw [reduced₁_apply]; simp_rw [piSplitRight_two_symm]
  rw [← Equiv.sum_comp subtypeNeTwoEquiv.symm, Fintype.sum_prod_type]; rfl

/-- Entrywise expansion of the two-qubit reduced operator `reduced₂ a ψ`. -/
theorem reduced₂_apply (a : Fin 3) (ψ : ThreeQubitVec)
    (p q : {j : Fin 3 // j ≠ a} → Fin 2) :
    reduced₂ a ψ p q = ∑ k : Fin 2,
      ψ.ofLp ((Matrix.piSplitRight a (fun _ ↦ Fin 2)).symm (p, k)) *
        star (ψ.ofLp ((Matrix.piSplitRight a (fun _ ↦ Fin 2)).symm (q, k))) := by
  rw [reduced₂_def, Matrix.partialTraceRight_apply]
  simp only [Matrix.sitePerm_apply, densityOp_apply]

/-! ### 2. Two-by-Two Cayley–Hamilton Identity -/

private lemma matrix_fin_two_cayley_hamilton (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A ^ 2 - A.trace • A + A.det • 1 = 0 := by
  rw [Matrix.sq_eq_trace_smul_sub_det_smul_one_fin_two]; abel

/-- The `2 × 2` trace-cube identity
`2 * tr(A) * tr(A ^ 2) - (2 / 3) * tr(A) ^ 3 = (4 / 3) * tr(A ^ 3)`. -/
theorem matrix_fin_two_trace_cube_identity (A : Matrix (Fin 2) (Fin 2) ℂ) :
    2 * A.trace * (A ^ 2).trace - (2 / 3 : ℂ) * A.trace ^ 3 = (4 / 3 : ℂ) * (A ^ 3).trace := by
  have htr2 : (A ^ 2).trace = A.trace ^ 2 - 2 * A.det := by
    have hch := congrArg Matrix.trace (matrix_fin_two_cayley_hamilton A)
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, Matrix.trace_zero, smul_eq_mul] at hch
    linear_combination hch
  have htr3 : (A ^ 3).trace = A.trace * (A ^ 2).trace - A.det * A.trace := by
    simpa [pow_succ, pow_one, pow_zero] using Matrix.trace_pow_add_two_fin_two A 1
  linear_combination -(4 / 3 : ℂ) * htr3 + ((2 / 3 : ℂ) * A.trace) * htr2

private lemma isHermitian_trace_eq_re {m : Type*} [Fintype m] {A : Matrix m m ℂ}
    (hA : A.IsHermitian) : A.trace = (RCLike.re A.trace : ℂ) :=
  (RCLike.conj_eq_iff_re.mp (by rw [← RCLike.star_def, ← Matrix.trace_conjTranspose, hA.eq])).symm

private lemma reduced₁_trace_cube_real (a : Fin 3) (ψ : ThreeQubitVec) :
    2 * invI₀ ψ * invI a ψ - (2 / 3 : ℝ) * invI₀ ψ ^ 3 =
      (4 / 3 : ℝ) * RCLike.re (reduced₁ a ψ ^ 3).trace := by
  have hch := matrix_fin_two_trace_cube_identity (reduced₁ a ψ)
  have htr2 : (reduced₁ a ψ ^ 2).trace = (invI a ψ : ℂ) := by
    rw [invI_def]; exact isHermitian_trace_eq_re ((reduced₁_isHermitian a ψ).pow 2)
  have htr3 : (reduced₁ a ψ ^ 3).trace = (RCLike.re (reduced₁ a ψ ^ 3).trace : ℂ) :=
    isHermitian_trace_eq_re ((reduced₁_isHermitian a ψ).pow 3)
  rw [trace_reduced₁ a ψ, htr2, htr3] at hch
  exact Complex.ofReal_injective (by push_cast; exact hch)

/-! ### 3. Local Actions, Unitary Covariance, and LU-Invariance of `I₀, I_a, I₄, I₅` -/

private lemma unitary_conjTranspose_mul_self {n : Type*} [DecidableEq n] [Fintype n]
    (U : Matrix.unitaryGroup n ℂ) : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 :=
  Unitary.coe_star_mul_self U

/-- The density operator of `localAction A ψ` is
`Matrix.piIsometry A * densityOp ψ * (Matrix.piIsometry A)ᴴ`. -/
theorem densityOp_localAction (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec) :
    densityOp (localAction A ψ) =
      Matrix.piIsometry A * densityOp ψ * (Matrix.piIsometry A)ᴴ := by
  ext σ₁ σ₂
  simp only [densityOp_apply, localAction_apply, Matrix.mul_apply, Matrix.piIsometry_apply,
    Matrix.piIsometry_conjTranspose, Matrix.conjTranspose_apply, star_sum, star_mul, star_prod,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Local unitary covariance of the single-qubit reduced operator `reduced₁ a ψ`. -/
theorem reduced₁_localAction_unitary (a : Fin 3)
    (U : Fin 3 → Matrix.unitaryGroup (Fin 2) ℂ) (ψ : ThreeQubitVec) :
    let Um : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦ (U j : Matrix (Fin 2) (Fin 2) ℂ)
    reduced₁ a (localAction Um ψ) = Um a * reduced₁ a ψ * (Um a)ᴴ := by
  intro Um
  have hU : ∀ j : Fin 3, (Um j)ᴴ * Um j = 1 := fun j ↦ unitary_conjTranspose_mul_self (U j)
  rw [reduced₁_def, densityOp_localAction, Matrix.marginal_piIsometry_conj Um hU a (densityOp ψ),
    ← reduced₁_def]

private lemma sitePerm_piIsometry (a : Fin 3) (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.sitePerm a (Matrix.piIsometry A) =
      Matrix.piIsometry (fun j : {j : Fin 3 // j ≠ a} ↦ A j.1) ⊗ₖ A a := by
  ext ⟨τ, x⟩ ⟨ν, y⟩
  simp only [Matrix.sitePerm_apply, Matrix.piIsometry_apply, Matrix.kroneckerMap_apply]
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ a, Matrix.piSplitRight_symm_apply_self,
    Matrix.piSplitRight_symm_apply_self, mul_comm (A a x y)]
  congr 1; exact Finset.prod_congr rfl fun j _ ↦ by
    rw [Matrix.piSplitRight_symm_apply_ne j.2, Matrix.piSplitRight_symm_apply_ne j.2]

private lemma partialTraceRight_one_kronecker_conj {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {U : Matrix n n ℂ} (hU : Uᴴ * U = 1)
    (Y : Matrix (m × n) (m × n) ℂ) :
    (((1 : Matrix m m ℂ) ⊗ₖ U) * Y * ((1 : Matrix m m ℂ) ⊗ₖ Uᴴ)).partialTraceRight =
      Y.partialTraceRight := by
  ext p q
  simp only [Matrix.partialTraceRight_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero, Fintype.sum_prod_type]
  have hterm (k : n) : (∑ x₂ : m, ∑ y₂ : n, if x₂ = q then
        (∑ x₁ : m, ∑ y₁ : n, if p = x₁ then U k y₁ * Y (x₁, y₁) (x₂, y₂) else 0) *
          Uᴴ y₂ k else 0) = ∑ y₁ : n, ∑ y₂ : n, (Uᴴ y₂ k * U k y₁) * Y (p, y₁) (q, y₂) := by
    rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hinner (y₂ : n) :
        (∑ x₁ : m, ∑ y₁ : n, if p = x₁ then U k y₁ * Y (x₁, y₁) (q, y₂) else 0) * Uᴴ y₂ k =
          ∑ y₁ : n, (Uᴴ y₂ k * U k y₁) * Y (p, y₁) (q, y₂) := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [hinner]; exact Finset.sum_comm
  trans ∑ k : n, ∑ y₁ : n, ∑ y₂ : n, (Uᴴ y₂ k * U k y₁) * Y (p, y₁) (q, y₂)
  · exact Finset.sum_congr rfl fun k _ ↦ hterm k
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y₁ _ ↦ ?_; rw [Finset.sum_comm]
  have hUsum (y₂ : n) : (∑ k : n, Uᴴ y₂ k * U k y₁) = if y₂ = y₁ then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hU y₂) y₁
  simp only [← Finset.sum_mul, hUsum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

/-- Local unitary covariance of the two-qubit reduced operator `reduced₂ a ψ`. -/
theorem reduced₂_localAction_unitary (a : Fin 3)
    (U : Fin 3 → Matrix.unitaryGroup (Fin 2) ℂ) (ψ : ThreeQubitVec) :
    let Um : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦ (U j : Matrix (Fin 2) (Fin 2) ℂ)
    let Wne := Matrix.piIsometry (fun j : {j : Fin 3 // j ≠ a} ↦ Um j.1)
    reduced₂ a (localAction Um ψ) = Wne * reduced₂ a ψ * Wneᴴ := by
  intro Um Wne
  have hUa : (Um a)ᴴ * Um a = 1 := unitary_conjTranspose_mul_self (U a)
  rw [reduced₂_def, densityOp_localAction, Matrix.sitePerm_mul, Matrix.sitePerm_mul,
    Matrix.sitePerm_conjTranspose, sitePerm_piIsometry]
  have hsplit : Wne ⊗ₖ Um a =
      (Wne ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * ((1 : Matrix _ _ ℂ) ⊗ₖ Um a) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hsplitH : (Wne ⊗ₖ Um a)ᴴ =
      ((1 : Matrix _ _ ℂ) ⊗ₖ (Um a)ᴴ) * (Wneᴴ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hsplitH]; nth_rw 1 [hsplit]; simp only [Matrix.mul_assoc]
  rw [Matrix.partialTraceRight_kronecker_one_mul]; simp only [← Matrix.mul_assoc]
  rw [Matrix.partialTraceRight_mul_kronecker_one, partialTraceRight_one_kronecker_conj hUa,
    ← reduced₂_def, Matrix.mul_assoc]

private lemma unitary_conj_pow_trace {n : Type*} [DecidableEq n] [Fintype n]
    {U M : Matrix n n ℂ} (hU : Uᴴ * U = 1) : ∀ k : ℕ, ((U * M * Uᴴ) ^ k).trace = (M ^ k).trace
  | 0 => by simp
  | k + 1 => by
    have hpow : ∀ m : ℕ, (U * M * Uᴴ) ^ (m + 1) = U * M ^ (m + 1) * Uᴴ := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ _ (m + 1), ih, pow_succ M (m + 1)]
        calc (U * M ^ (m + 1) * Uᴴ) * (U * M * Uᴴ)
            = U * M ^ (m + 1) * (Uᴴ * U) * M * Uᴴ := by simp only [Matrix.mul_assoc]
          _ = U * (M ^ (m + 1) * M) * Uᴴ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hpow k, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

/-- `invI₀` is invariant under local unitary equivalence. -/
theorem invI₀_lu_invariant {ψ φ : ThreeQubitVec} (h : LUEquiv ψ φ) : invI₀ ψ = invI₀ φ := by
  obtain ⟨U, rfl⟩ := (lUEquiv_iff ψ φ).mp h
  let Um : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦ (U j : Matrix (Fin 2) (Fin 2) ℂ)
  have hiso : (Matrix.piIsometry Um)ᴴ * Matrix.piIsometry Um = 1 :=
    Matrix.conjTranspose_mul_piIsometry_of_isometry Um fun j ↦ unitary_conjTranspose_mul_self (U j)
  rw [invI₀_def, invI₀_def, densityOp_localAction, Matrix.trace_mul_cycle, hiso, Matrix.one_mul]

/-- Each degree-4 purity invariant `invI a` is invariant under local unitary equivalence. -/
theorem invI_lu_invariant (a : Fin 3) {ψ φ : ThreeQubitVec} (h : LUEquiv ψ φ) :
    invI a ψ = invI a φ := by
  obtain ⟨U, rfl⟩ := (lUEquiv_iff ψ φ).mp h
  rw [invI_def, invI_def, reduced₁_localAction_unitary,
    unitary_conj_pow_trace (unitary_conjTranspose_mul_self (U a)) 2]

/-- The degree-6 Kempe invariant `invI₄ a` is invariant under local unitary equivalence. -/
theorem invI₄_lu_invariant (a : Fin 3) {ψ φ : ThreeQubitVec} (h : LUEquiv ψ φ) :
    invI₄ a ψ = invI₄ a φ := by
  obtain ⟨U, rfl⟩ := (lUEquiv_iff ψ φ).mp h
  let Um : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦ (U j : Matrix (Fin 2) (Fin 2) ℂ)
  let Wne := Matrix.piIsometry (fun j : {j : Fin 3 // j ≠ a} ↦ Um j.1)
  have hiso : Wneᴴ * Wne = 1 :=
    Matrix.conjTranspose_mul_piIsometry_of_isometry _ fun j ↦ unitary_conjTranspose_mul_self (U j.1)
  have hkron :
      Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦ reduced₁ j.1 (localAction Um φ)) =
        Wne * Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦ reduced₁ j.1 φ) * Wneᴴ := by
    have h1 : (fun j : {j : Fin 3 // j ≠ a} ↦ reduced₁ j.1 (localAction Um φ)) =
        fun j ↦ Um j.1 * reduced₁ j.1 φ * (Um j.1)ᴴ := by
      ext j p q; rw [reduced₁_localAction_unitary]
    have hW : Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦ Um j.1) = Wne := by
      ext σ τ; dsimp only [Wne]; rw [Matrix.piKronecker_apply, Matrix.piIsometry_apply]
    have hWH : Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦ (Um j.1)ᴴ) = Wneᴴ := by
      ext σ τ; simp [Wne, Matrix.piKronecker_apply, Matrix.piIsometry_apply, star_prod]
    rw [h1, ← Matrix.piKronecker_mul, ← Matrix.piKronecker_mul, hW, hWH]
  have htr₁ : (reduced₂ a (localAction Um φ) * Matrix.piKronecker
        (fun j : {j : Fin 3 // j ≠ a} ↦ reduced₁ j.1 (localAction Um φ))).trace =
      (reduced₂ a φ *
        Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦ reduced₁ j.1 φ)).trace := by
    rw [reduced₂_localAction_unitary, hkron]
    calc (Wne * reduced₂ a φ * Wneᴴ *
          (Wne * Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦ reduced₁ j.1 φ) *
            Wneᴴ)).trace
      _ = (Wne * (reduced₂ a φ * (Wneᴴ * Wne) *
            Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦ reduced₁ j.1 φ)) *
            Wneᴴ).trace := by simp only [Matrix.mul_assoc]
      _ = (reduced₂ a φ *
            Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦ reduced₁ j.1 φ)).trace := by
          rw [hiso, Matrix.mul_one, Matrix.trace_mul_cycle, hiso, Matrix.one_mul]
  rw [invI₄_def, invI₄_def, htr₁]
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [reduced₁_localAction_unitary,
    unitary_conj_pow_trace (unitary_conjTranspose_mul_self (U j.1)) 3]

/-! ### 4. Hyperdeterminant Transformation and `LU`-Invariance of `I₅` -/

private lemma sum_two_epsilon (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    (∑ a : Fin 2, ∑ a' : Fin 2, ∑ b : Fin 2, ∑ b' : Fin 2,
      epsilon a a' * (epsilon b b' * f a a' b b')) =
    (f 0 1 0 1 - f 0 1 1 0) - (f 1 0 0 1 - f 1 0 1 0) := by
  simp [Fin.sum_univ_two]; ring

private lemma sum_three_epsilon (g : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    (∑ l : Fin 2, ∑ l' : Fin 2, ∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
      epsilon l l' * (epsilon m m' * (epsilon n n' * g l l' m m' n n'))) =
    (g 0 1 0 1 0 1 - g 0 1 0 1 1 0 - (g 0 1 1 0 0 1 - g 0 1 1 0 1 0)) -
      (g 1 0 0 1 0 1 - g 1 0 0 1 1 0 - (g 1 0 1 0 0 1 - g 1 0 1 0 1 0)) := by
  simp [Fin.sum_univ_two]; ring

private lemma ofReal_norm_sq (z : ℂ) : ((‖z‖ : ℝ) : ℂ) ^ 2 = z * star z := by
  rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, RCLike.star_def]

private lemma sum_pull_fin2_5 (g : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ) :
    (∑ a, ∑ b, ∑ c, ∑ d, ∑ l, g a b c d l) = ∑ l, ∑ a, ∑ b, ∑ c, ∑ d, g a b c d l := by
  trans ∑ a, ∑ b, ∑ c, ∑ l, ∑ d, g a b c d l
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  trans ∑ a, ∑ b, ∑ l, ∑ c, ∑ d, g a b c d l
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  trans ∑ a, ∑ l, ∑ b, ∑ c, ∑ d, g a b c d l
  · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  exact Finset.sum_comm

private lemma quadTensor_zero_matrix_form (ψ : ThreeQubitVec) :
    quarticForm ψ = 2 * (Matrix.of fun i i' ↦ (quadTensor 0 ψ).ofLp (i, i')).det := by
  have hm (i i' j j' k k' l l' : Fin 2) :
      (∑ m : Fin 2, ∑ m' : Fin 2, ∑ n : Fin 2, ∑ n' : Fin 2,
        epsilon i i' * epsilon j j' * epsilon k k' * epsilon l l' * epsilon m m' * epsilon n n' *
          ψ.ofLp (idx₃ l m n) * ψ.ofLp (idx₃ i m' n') *
          ψ.ofLp (idx₃ l' j k) * ψ.ofLp (idx₃ i' j' k')) =
      epsilon i i' * epsilon l l' * (quadTensor 0 ψ).ofLp (l, i) *
        (epsilon j j' * epsilon k k' * ψ.ofLp (idx₃ l' j k) * ψ.ofLp (idx₃ i' j' k')) := by
    rw [quadTensor_zero_apply]; simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hq : quarticForm ψ = ∑ i : Fin 2, ∑ i' : Fin 2, ∑ l : Fin 2, ∑ l' : Fin 2,
      epsilon i i' * epsilon l l' * (quadTensor 0 ψ).ofLp (l, i) *
        (quadTensor 0 ψ).ofLp (l', i') := by
    rw [quarticForm_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
    trans ∑ j : Fin 2, ∑ j' : Fin 2, ∑ k : Fin 2, ∑ k' : Fin 2, ∑ l : Fin 2, ∑ l' : Fin 2,
        epsilon i i' * epsilon l l' * (quadTensor 0 ψ).ofLp (l, i) *
          (epsilon j j' * epsilon k k' * ψ.ofLp (idx₃ l' j k) * ψ.ofLp (idx₃ i' j' k'))
    · exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦
        Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦
        Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun l' _ ↦ hm i i' j j' k k' l l'
    rw [sum_pull_fin2_5]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [sum_pull_fin2_5]; refine Finset.sum_congr rfl fun l' _ ↦ ?_
    simp only [← Finset.mul_sum]; congr 1; rw [quadTensor_zero_apply]
  have hsym : (quadTensor 0 ψ).ofLp (0, 1) = (quadTensor 0 ψ).ofLp (1, 0) := by
    simp only [quadTensor_zero_apply, mul_assoc, sum_two_epsilon]; ring
  rw [hq]; simp only [mul_assoc, sum_two_epsilon, Matrix.det_fin_two, Matrix.of_apply, hsym]; ring

private lemma quarticForm_eq_neg_two_mul_cayleyHyperdet (ψ : ThreeQubitVec) :
    quarticForm ψ = -2 * cayleyHyperdet ψ := by
  rw [quadTensor_zero_matrix_form ψ, cayleyHyperdet_def, Matrix.det_fin_two]
  simp only [Matrix.of_apply, quadTensor_zero_apply]; simp_rw [mul_assoc, sum_two_epsilon]; ring

private lemma localAction_idx₃ (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec)
    (i j k : Fin 2) :
    (localAction A ψ).ofLp (idx₃ i j k) = ∑ a : Fin 2, ∑ b : Fin 2, ∑ c : Fin 2,
      A 0 i a * A 1 j b * A 2 k c * ψ.ofLp (idx₃ a b c) := by
  rw [localAction_apply, ← Equiv.sum_comp finThreeFunEquiv.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
  rw [finThreeFunEquiv_symm_apply, Fin.prod_univ_three]; rfl

private lemma localAction_mul (A B : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec) :
    localAction A (localAction B ψ) = localAction (fun a ↦ A a * B a) ψ := by
  ext σ; rw [localAction_def, localAction_def, localAction_def,
    Matrix.mulVec_mulVec, Matrix.piIsometry_mul]

private lemma quadTensor_zero_localAction (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ)
    (ψ : ThreeQubitVec) :
    (Matrix.of fun i i' ↦ (quadTensor 0 (localAction A ψ)).ofLp (i, i')) =
      ((A 1).det * (A 2).det) •
        (A 0 * (Matrix.of fun i i' ↦ (quadTensor 0 ψ).ofLp (i, i')) * (A 0)ᵀ) := by
  have hs0 (M : Matrix (Fin 2) (Fin 2) ℂ) (φ : ThreeQubitVec) (i j k : Fin 2) :
      (localAction (singleLocalOp 0 M) φ).ofLp (idx₃ i j k) =
        ∑ a : Fin 2, M i a * φ.ofLp (idx₃ a j k) := by
    rw [localAction_idx₃]; simp [Fin.sum_univ_two, Matrix.one_apply]
  have hs1 (M : Matrix (Fin 2) (Fin 2) ℂ) (φ : ThreeQubitVec) (i j k : Fin 2) :
      (localAction (singleLocalOp 1 M) φ).ofLp (idx₃ i j k) =
        ∑ b : Fin 2, M j b * φ.ofLp (idx₃ i b k) := by
    rw [localAction_idx₃]; simp [Fin.sum_univ_two, Matrix.one_apply]
  have hs2 (M : Matrix (Fin 2) (Fin 2) ℂ) (φ : ThreeQubitVec) (i j k : Fin 2) :
      (localAction (singleLocalOp 2 M) φ).ofLp (idx₃ i j k) =
        ∑ c : Fin 2, M k c * φ.ofLp (idx₃ i j c) := by
    rw [localAction_idx₃]; simp [Fin.sum_univ_two, Matrix.one_apply]
  have hA : localAction A ψ = localAction (singleLocalOp 0 (A 0))
      (localAction (singleLocalOp 1 (A 1)) (localAction (singleLocalOp 2 (A 2)) ψ)) := by
    rw [localAction_mul, localAction_mul]; congr 1; funext a; fin_cases a <;> simp
  have h0 (M : Matrix (Fin 2) (Fin 2) ℂ) (φ : ThreeQubitVec) :
      (Matrix.of fun i i' ↦ (quadTensor 0 (localAction (singleLocalOp 0 M) φ)).ofLp (i, i')) =
        M * (Matrix.of fun i i' ↦ (quadTensor 0 φ).ofLp (i, i')) * Mᵀ := by
    ext i i'; simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
      quadTensor_zero_apply]; simp_rw [mul_assoc, sum_two_epsilon, hs0, Fin.sum_univ_two]; ring
  have h1 (M : Matrix (Fin 2) (Fin 2) ℂ) (φ : ThreeQubitVec) :
      (Matrix.of fun i i' ↦ (quadTensor 0 (localAction (singleLocalOp 1 M) φ)).ofLp (i, i')) =
        M.det • (Matrix.of fun i i' ↦ (quadTensor 0 φ).ofLp (i, i')) := by
    ext i i'; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, quadTensor_zero_apply,
      Matrix.det_fin_two]; simp_rw [mul_assoc, sum_two_epsilon, hs1, Fin.sum_univ_two]; ring
  have h2 (M : Matrix (Fin 2) (Fin 2) ℂ) (φ : ThreeQubitVec) :
      (Matrix.of fun i i' ↦ (quadTensor 0 (localAction (singleLocalOp 2 M) φ)).ofLp (i, i')) =
        M.det • (Matrix.of fun i i' ↦ (quadTensor 0 φ).ofLp (i, i')) := by
    ext i i'; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, quadTensor_zero_apply,
      Matrix.det_fin_two]; simp_rw [mul_assoc, sum_two_epsilon, hs2, Fin.sum_univ_two]; ring
  rw [hA, h0, h1, h2, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul]

private lemma quarticForm_localAction (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec) :
    quarticForm (localAction A ψ) =
      (A 0).det ^ 2 * (A 1).det ^ 2 * (A 2).det ^ 2 * quarticForm ψ := by
  rw [quadTensor_zero_matrix_form (localAction A ψ), quadTensor_zero_localAction A ψ,
    Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    quadTensor_zero_matrix_form ψ]; ring

/-- Local linear transformation law for Cayley's hyperdeterminant `cayleyHyperdet`. -/
theorem cayleyHyperdet_localAction (A : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ) (ψ : ThreeQubitVec) :
    cayleyHyperdet (localAction A ψ) =
      (A 0).det ^ 2 * (A 1).det ^ 2 * (A 2).det ^ 2 * cayleyHyperdet ψ := by
  have h := quarticForm_localAction A ψ
  rw [quarticForm_eq_neg_two_mul_cayleyHyperdet, quarticForm_eq_neg_two_mul_cayleyHyperdet] at h
  linear_combination -h / 2

/-- The degree-8 invariant `invI₅` is invariant under local unitary equivalence. -/
theorem invI₅_lu_invariant {ψ φ : ThreeQubitVec} (h : LUEquiv ψ φ) : invI₅ ψ = invI₅ φ := by
  obtain ⟨U, rfl⟩ := (lUEquiv_iff ψ φ).mp h
  have hdet (j : Fin 3) : ‖((U j : Matrix (Fin 2) (Fin 2) ℂ)).det‖ = 1 := by
    have hmul := congrArg Matrix.det (unitary_conjTranspose_mul_self (U j))
    rw [Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_one] at hmul
    have hsq : ‖((U j : Matrix (Fin 2) (Fin 2) ℂ)).det‖ ^ 2 = 1 := by
      have hre := congrArg RCLike.re hmul
      rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hre
      exact_mod_cast hre
    nlinarith [norm_nonneg ((U j : Matrix (Fin 2) (Fin 2) ℂ)).det]
  rw [invI₅_def, invI₅_def, cayleyHyperdet_localAction]
  simp only [norm_mul, norm_pow, hdet, one_pow, one_mul]

/-! ### 5. Permutations and Bipartite Concurrence Identities -/

private def swap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def swap02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2

private lemma idx₃_comp_swap01 (i j k : Fin 2) : idx₃ i j k ∘ swap01 = idx₃ j i k := by
  ext x; fin_cases x <;> rfl

private lemma idx₃_comp_swap02 (i j k : Fin 2) : idx₃ i j k ∘ swap02 = idx₃ k j i := by
  ext x; fin_cases x <;> rfl

private lemma invI₀_eq_sum_idx₃ (ψ : ThreeQubitVec) :
    ((invI₀ ψ : ℝ) : ℂ) =
      ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
        ψ.ofLp (idx₃ i j k) * star (ψ.ofLp (idx₃ i j k)) := by
  rw [← trace_densityOp, Matrix.trace]; simp only [Matrix.diag_apply, densityOp_apply]
  rw [← Equiv.sum_comp finThreeFunEquiv.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Fintype.sum_prod_type]; rfl

private lemma invI₀_permAction (π : Equiv.Perm (Fin 3)) (ψ : ThreeQubitVec) :
    invI₀ (permAction π ψ) = invI₀ ψ := by
  rw [← norm_sq_eq_invI₀, ← norm_sq_eq_invI₀, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  simp only [permAction_apply]
  exact Equiv.sum_comp (Equiv.piCongrLeft' (fun _ ↦ Fin 2) π.symm) (fun σ ↦ ‖ψ.ofLp σ‖ ^ 2)

private lemma invI_eq_sum (a : Fin 3) (ψ : ThreeQubitVec) :
    ((invI a ψ : ℝ) : ℂ) =
      ∑ i : Fin 2, ∑ i' : Fin 2, reduced₁ a ψ i i' * reduced₁ a ψ i' i := by
  rw [invI_def, ← isHermitian_trace_eq_re ((reduced₁_isHermitian a ψ).pow 2), sq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

private lemma reduced₁_swap01 (ψ : ThreeQubitVec) :
    reduced₁ 0 (permAction swap01 ψ) = reduced₁ 1 ψ ∧
      reduced₁ 1 (permAction swap01 ψ) = reduced₁ 0 ψ ∧
      reduced₁ 2 (permAction swap01 ψ) = reduced₁ 2 ψ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext p q <;> simp only [reduced₁_zero_apply, reduced₁_one_apply,
    reduced₁_two_apply, permAction_apply, idx₃_comp_swap01]
  rw [Finset.sum_comm]

private lemma reduced₁_swap02 (ψ : ThreeQubitVec) :
    reduced₁ 0 (permAction swap02 ψ) = reduced₁ 2 ψ ∧
      reduced₁ 1 (permAction swap02 ψ) = reduced₁ 1 ψ ∧
      reduced₁ 2 (permAction swap02 ψ) = reduced₁ 0 ψ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext p q <;> simp only [reduced₁_zero_apply, reduced₁_one_apply,
    reduced₁_two_apply, permAction_apply, idx₃_comp_swap02] <;> rw [Finset.sum_comm]

private lemma quadTensor_one_eq_swap01 (ψ : ThreeQubitVec) :
    quadTensor 1 ψ = quadTensor 0 (permAction swap01 ψ) := by
  ext ⟨j, j'⟩; rw [quadTensor_one_apply, quadTensor_zero_apply]
  simp_rw [mul_assoc, sum_two_epsilon, permAction_apply, idx₃_comp_swap01]

private lemma quadTensor_two_eq_swap02 (ψ : ThreeQubitVec) :
    quadTensor 2 ψ = quadTensor 0 (permAction swap02 ψ) := by
  ext ⟨k, k'⟩; rw [quadTensor_two_apply, quadTensor_zero_apply]
  simp_rw [mul_assoc, sum_two_epsilon, permAction_apply, idx₃_comp_swap02]; ring

private lemma quadTensor_zero_complex_sum (ψ : ThreeQubitVec) :
    (∑ i : Fin 2, ∑ i' : Fin 2,
      (quadTensor 0 ψ).ofLp (i, i') * star ((quadTensor 0 ψ).ofLp (i, i'))) =
    ((invI₀ ψ : ℝ) : ℂ) ^ 2 + (invI 0 ψ : ℂ) - (invI 1 ψ : ℂ) - (invI 2 ψ : ℂ) := by
  have hpoly : ∀ f : Fin 2 → Fin 2 → Fin 2 → ℂ,
      (∑ i : Fin 2, ∑ i' : Fin 2,
        ((f i 0 0 * f i' 1 1 - f i 0 1 * f i' 1 0) -
          (f i 1 0 * f i' 0 1 - f i 1 1 * f i' 0 0)) *
        star ((f i 0 0 * f i' 1 1 - f i 0 1 * f i' 1 0) -
          (f i 1 0 * f i' 0 1 - f i 1 1 * f i' 0 0))) =
      (∑ i : Fin 2, ∑ m : Fin 2, ∑ n : Fin 2, f i m n * star (f i m n)) ^ 2 +
        (∑ i : Fin 2, ∑ i' : Fin 2, (∑ m : Fin 2, ∑ n : Fin 2, f i m n * star (f i' m n)) *
          (∑ m : Fin 2, ∑ n : Fin 2, f i' m n * star (f i m n))) -
        (∑ m : Fin 2, ∑ m' : Fin 2, (∑ i : Fin 2, ∑ n : Fin 2, f i m n * star (f i m' n)) *
          (∑ i : Fin 2, ∑ n : Fin 2, f i m' n * star (f i m n))) -
        (∑ n : Fin 2, ∑ n' : Fin 2, (∑ i : Fin 2, ∑ m : Fin 2, f i m n * star (f i m n')) *
          (∑ i : Fin 2, ∑ m : Fin 2, f i m n' * star (f i m n))) := by
    intro f; simp only [Fin.sum_univ_two, star_sub, star_mul]; ring
  have hf := hpoly (fun i m n ↦ ψ.ofLp (idx₃ i m n))
  simp_rw [quadTensor_zero_apply, mul_assoc, sum_two_epsilon]
  rw [hf, ← invI₀_eq_sum_idx₃, invI_eq_sum 0 ψ, invI_eq_sum 1 ψ, invI_eq_sum 2 ψ]
  simp only [reduced₁_zero_apply, reduced₁_one_apply, reduced₁_two_apply]

private lemma norm_sq_quadTensor_zero (ψ : ThreeQubitVec) :
    ‖quadTensor 0 ψ‖ ^ 2 = invI₀ ψ ^ 2 + invI 0 ψ - invI 1 ψ - invI 2 ψ := by
  have hnorm : ((‖quadTensor 0 ψ‖ ^ 2 : ℝ) : ℂ) =
      ∑ i : Fin 2, ∑ i' : Fin 2,
        (quadTensor 0 ψ).ofLp (i, i') * star ((quadTensor 0 ψ).ofLp (i, i')) := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; push_cast
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ofReal_norm_sq _
  rw [quadTensor_zero_complex_sum] at hnorm; exact_mod_cast hnorm

private lemma norm_sq_quadTensor_one (ψ : ThreeQubitVec) :
    ‖quadTensor 1 ψ‖ ^ 2 = invI₀ ψ ^ 2 + invI 1 ψ - invI 0 ψ - invI 2 ψ := by
  rw [quadTensor_one_eq_swap01, norm_sq_quadTensor_zero, invI₀_permAction]
  have h1 := reduced₁_swap01 ψ; simp only [invI_def, h1.1, h1.2.1, h1.2.2]

private lemma norm_sq_quadTensor_two (ψ : ThreeQubitVec) :
    ‖quadTensor 2 ψ‖ ^ 2 = invI₀ ψ ^ 2 + invI 2 ψ - invI 0 ψ - invI 1 ψ := by
  rw [quadTensor_two_eq_swap02, norm_sq_quadTensor_zero, invI₀_permAction]
  have h2 := reduced₁_swap02 ψ; simp only [invI_def, h2.1, h2.2.1, h2.2.2]; ring

/-- Bipartite concurrence squared in terms of `invI₀` and `invI`. -/
theorem concurrence_sq_eq_invs (a : Fin 3) (ψ : ThreeQubitVec) :
    concurrence a ψ ^ 2 = 2 * (invI₀ ψ ^ 2 - invI a ψ) := by
  rw [concurrence_def, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
  fin_cases a <;> dsimp
  · rw [otherPair_zero, norm_sq_quadTensor_one, norm_sq_quadTensor_two]; ring
  · rw [otherPair_one, norm_sq_quadTensor_zero, norm_sq_quadTensor_two]; ring
  · rw [otherPair_two, norm_sq_quadTensor_zero, norm_sq_quadTensor_one]; ring

/-- Bipartite concurrence squared as twice the linear entropy of `reduced₁ a ψ`. -/
theorem concurrence_sq_eq_linearEntropy (a : Fin 3) (ψ : ThreeQubitVec) :
    concurrence a ψ ^ 2 =
      2 * (RCLike.re (reduced₁ a ψ).trace ^ 2 - RCLike.re (reduced₁ a ψ ^ 2).trace) := by
  rw [concurrence_sq_eq_invs, trace_reduced₁_eq_invI₀, invI_def]

/-- Bipartite concurrence squared equals `4 * RCLike.re (reduced₁ a ψ).det`. -/
theorem concurrence_sq_eq_four_det (a : Fin 3) (ψ : ThreeQubitVec) :
    concurrence a ψ ^ 2 = 4 * RCLike.re (reduced₁ a ψ).det := by
  have hch := congrArg Matrix.trace (matrix_fin_two_cayley_hamilton (reduced₁ a ψ))
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, Matrix.trace_zero, smul_eq_mul] at hch
  have hre := congrArg RCLike.re (show 2 * (reduced₁ a ψ).det =
    (reduced₁ a ψ).trace ^ 2 - (reduced₁ a ψ ^ 2).trace by linear_combination hch)
  rw [trace_reduced₁ a ψ] at hre; rw [concurrence_sq_eq_invs]
  linarith [show 2 * RCLike.re (reduced₁ a ψ).det = invI₀ ψ ^ 2 - invI a ψ by
    simpa [invI_def, sq] using hre]

/-- Bipartite concurrence in terms of the linear entropy of `reduced₁ a ψ`. -/
theorem concurrence_eq_sqrt_linearEntropy (a : Fin 3) (ψ : ThreeQubitVec) :
    concurrence a ψ = Real.sqrt
      (2 * (RCLike.re (reduced₁ a ψ).trace ^ 2 - RCLike.re (reduced₁ a ψ ^ 2).trace)) := by
  rw [← concurrence_sq_eq_linearEntropy, Real.sqrt_sq (by rw [concurrence_def]; positivity)]

/-- Bipartite concurrence as `2 * Real.sqrt (RCLike.re (reduced₁ a ψ).det)`. -/
theorem concurrence_eq_two_sqrt_det (a : Fin 3) (ψ : ThreeQubitVec) :
    concurrence a ψ = 2 * Real.sqrt (RCLike.re (reduced₁ a ψ).det) := by
  have hnn : 0 ≤ concurrence a ψ := by rw [concurrence_def]; positivity
  rw [← Real.sqrt_sq hnn, concurrence_sq_eq_four_det, show (4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-! ### 6. Subsystem Independence of `I₄`, `W`-Measure Identity, and Three-Tangle Identity -/

private def tr₁₂ (a : Fin 3) (ψ : ThreeQubitVec) : ℂ :=
  (reduced₂ a ψ * Matrix.piKronecker (fun j : {j : Fin 3 // j ≠ a} ↦ reduced₁ j.1 ψ)).trace

private lemma tr₁₂_eq_via (a b c : Fin 3) (hb : b ≠ a) (hc : c ≠ a)
    (hbc : (⟨b, hb⟩ : {j : Fin 3 // j ≠ a}) ≠ ⟨c, hc⟩)
    (hu : (Finset.univ : Finset {j : Fin 3 // j ≠ a}) = {⟨b, hb⟩, ⟨c, hc⟩})
    (e : ({j : Fin 3 // j ≠ a} → Fin 2) ≃ Fin 2 × Fin 2)
    (heb : ∀ p : Fin 2 × Fin 2, e.symm p ⟨b, hb⟩ = p.1)
    (hec : ∀ p : Fin 2 × Fin 2, e.symm p ⟨c, hc⟩ = p.2) (ψ : ThreeQubitVec) :
    tr₁₂ a ψ = ∑ p₁ : Fin 2, ∑ q₁ : Fin 2, ∑ p₂ : Fin 2, ∑ q₂ : Fin 2,
      (∑ r : Fin 2,
        ψ.ofLp ((Matrix.piSplitRight a (fun _ ↦ Fin 2)).symm (e.symm (p₁, q₁), r)) *
          star (ψ.ofLp ((Matrix.piSplitRight a (fun _ ↦ Fin 2)).symm (e.symm (p₂, q₂), r)))) *
      reduced₁ b ψ p₂ p₁ * reduced₁ c ψ q₂ q₁ := by
  rw [tr₁₂, Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, reduced₂_apply,
    Matrix.piKronecker_apply, hu, Finset.prod_pair hbc]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    simp only [heb, hec, mul_assoc]

private lemma tr₁₂_zero_eq (ψ : ThreeQubitVec) :
    tr₁₂ 0 ψ = ∑ j₁ : Fin 2, ∑ k₁ : Fin 2, ∑ j₂ : Fin 2, ∑ k₂ : Fin 2,
      (∑ i : Fin 2, ψ.ofLp (idx₃ i j₁ k₁) * star (ψ.ofLp (idx₃ i j₂ k₂))) *
        reduced₁ 1 ψ j₂ j₁ * reduced₁ 2 ψ k₂ k₁ := by
  have h := tr₁₂_eq_via 0 1 2 (by decide) (by decide) (by decide) (by decide)
    subtypeNeZeroEquiv (fun _ ↦ rfl) (fun _ ↦ rfl) ψ
  simp only [piSplitRight_zero_symm] at h; exact h

private lemma tr₁₂_one_eq (ψ : ThreeQubitVec) :
    tr₁₂ 1 ψ = ∑ i₁ : Fin 2, ∑ k₁ : Fin 2, ∑ i₂ : Fin 2, ∑ k₂ : Fin 2,
      (∑ j : Fin 2, ψ.ofLp (idx₃ i₁ j k₁) * star (ψ.ofLp (idx₃ i₂ j k₂))) *
        reduced₁ 0 ψ i₂ i₁ * reduced₁ 2 ψ k₂ k₁ := by
  have h := tr₁₂_eq_via 1 0 2 (by decide) (by decide) (by decide) (by decide)
    subtypeNeOneEquiv (fun _ ↦ rfl) (fun _ ↦ rfl) ψ
  simp only [piSplitRight_one_symm] at h; exact h

private lemma tr₁₂_two_eq (ψ : ThreeQubitVec) :
    tr₁₂ 2 ψ = ∑ i₁ : Fin 2, ∑ j₁ : Fin 2, ∑ i₂ : Fin 2, ∑ j₂ : Fin 2,
      (∑ k : Fin 2, ψ.ofLp (idx₃ i₁ j₁ k) * star (ψ.ofLp (idx₃ i₂ j₂ k))) *
        reduced₁ 0 ψ i₂ i₁ * reduced₁ 1 ψ j₂ j₁ := by
  have h := tr₁₂_eq_via 2 0 1 (by decide) (by decide) (by decide) (by decide)
    subtypeNeTwoEquiv (fun _ ↦ rfl) (fun _ ↦ rfl) ψ
  simp only [piSplitRight_two_symm] at h; exact h

private lemma sum_comm4 {α : Type*} [AddCommMonoid α] (f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → α) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ b, ∑ a, ∑ d, ∑ c, f a b c d := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum4_congr_ring {f g : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ}
    (h : ∀ a b c d, f a b c d = g a b c d) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ a, ∑ b, ∑ c, ∑ d, g a b c d :=
  Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ h a b c d

private lemma tr₁₂_one_swap01 (ψ : ThreeQubitVec) : tr₁₂ 1 (permAction swap01 ψ) = tr₁₂ 0 ψ := by
  have h := reduced₁_swap01 ψ
  rw [tr₁₂_one_eq, tr₁₂_zero_eq, h.1, h.2.2]; simp only [permAction_apply, idx₃_comp_swap01]

private lemma tr₁₂_two_swap01 (ψ : ThreeQubitVec) : tr₁₂ 2 (permAction swap01 ψ) = tr₁₂ 2 ψ := by
  have h := reduced₁_swap01 ψ; rw [tr₁₂_two_eq, tr₁₂_two_eq, h.1, h.2.1, sum_comm4]
  simp only [permAction_apply, idx₃_comp_swap01]; exact sum4_congr_ring fun _ _ _ _ ↦ by ring

private lemma tr₁₂_two_swap02 (ψ : ThreeQubitVec) : tr₁₂ 2 (permAction swap02 ψ) = tr₁₂ 0 ψ := by
  have h := reduced₁_swap02 ψ; rw [tr₁₂_two_eq, tr₁₂_zero_eq, h.1, h.2.1, sum_comm4]
  simp only [permAction_apply, idx₃_comp_swap02]; exact sum4_congr_ring fun _ _ _ _ ↦ by ring

private lemma tr₁₂_one_swap02 (ψ : ThreeQubitVec) : tr₁₂ 1 (permAction swap02 ψ) = tr₁₂ 1 ψ := by
  have h := reduced₁_swap02 ψ; rw [tr₁₂_one_eq, tr₁₂_one_eq, h.1, h.2.2, sum_comm4]
  simp only [permAction_apply, idx₃_comp_swap02]; exact sum4_congr_ring fun _ _ _ _ ↦ by ring

private lemma invI₄_eq_via (a b c : Fin 3) (hb : b ≠ a) (hc : c ≠ a)
    (hbc : (⟨b, hb⟩ : {j : Fin 3 // j ≠ a}) ≠ ⟨c, hc⟩)
    (hu : (Finset.univ : Finset {j : Fin 3 // j ≠ a}) = {⟨b, hb⟩, ⟨c, hc⟩}) (ψ : ThreeQubitVec) :
    invI₄ a ψ = 3 * RCLike.re (tr₁₂ a ψ) -
      RCLike.re (reduced₁ b ψ ^ 3).trace - RCLike.re (reduced₁ c ψ ^ 3).trace := by
  rw [invI₄_def, ← tr₁₂, hu, Finset.sum_pair hbc]; ring

private lemma fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

private lemma norm_sq_cubicTensor_perm (π : Equiv.Perm (Fin 3))
    (e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2 × Fin 2)) (ψ : ThreeQubitVec)
    (hpt : ∀ i j k : Fin 2, (cubicTensor (permAction π ψ)).ofLp (idx₃ i j k) =
      (cubicTensor ψ).ofLp (idx₃ (e (i, j, k)).1 (e (i, j, k)).2.1 (e (i, j, k)).2.2)) :
    ‖cubicTensor (permAction π ψ)‖ ^ 2 = ‖cubicTensor ψ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Equiv.sum_comp finThreeFunEquiv.symm, ← Equiv.sum_comp finThreeFunEquiv.symm]
  simp_rw [finThreeFunEquiv_symm_apply]
  simp_rw [show ∀ p : Fin 2 × Fin 2 × Fin 2, ‖(cubicTensor (permAction π ψ)).ofLp
      (idx₃ p.1 p.2.1 p.2.2)‖ ^ 2 = ‖(cubicTensor ψ).ofLp
      (idx₃ (e p).1 (e p).2.1 (e p).2.2)‖ ^ 2 from fun ⟨i, j, k⟩ ↦ by rw [hpt]]
  exact Equiv.sum_comp e (fun p : _ ↦ ‖(cubicTensor ψ).ofLp (idx₃ p.1 p.2.1 p.2.2)‖ ^ 2)

private lemma norm_sq_cubicTensor_swap01 (ψ : ThreeQubitVec) :
    ‖cubicTensor (permAction swap01 ψ)‖ ^ 2 = ‖cubicTensor ψ‖ ^ 2 := by
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2 × Fin 2) :=
    ⟨fun p ↦ (p.2.1, p.1, p.2.2), fun p ↦ (p.2.1, p.1, p.2.2), fun ⟨_, _, _⟩ ↦ rfl,
     fun ⟨_, _, _⟩ ↦ rfl⟩
  refine norm_sq_cubicTensor_perm swap01 e ψ fun i j k ↦ ?_
  rw [cubicTensor_apply, cubicTensor_apply]; simp only [Finset.sum_neg_distrib, mul_assoc]
  rw [sum_three_epsilon, sum_three_epsilon]
  simp only [permAction_apply, idx₃_comp_swap01]; dsimp only [e]; simp only [Equiv.coe_fn_mk]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    rcases fin2_cases k with rfl | rfl <;> ring

private lemma norm_sq_cubicTensor_swap02 (ψ : ThreeQubitVec) :
    ‖cubicTensor (permAction swap02 ψ)‖ ^ 2 = ‖cubicTensor ψ‖ ^ 2 := by
  let e : (Fin 2 × Fin 2 × Fin 2) ≃ (Fin 2 × Fin 2 × Fin 2) :=
    ⟨fun p ↦ (p.2.2, p.2.1, p.1), fun p ↦ (p.2.2, p.2.1, p.1), fun ⟨_, _, _⟩ ↦ rfl,
     fun ⟨_, _, _⟩ ↦ rfl⟩
  refine norm_sq_cubicTensor_perm swap02 e ψ fun i j k ↦ ?_
  rw [cubicTensor_apply, cubicTensor_apply]; simp only [Finset.sum_neg_distrib, mul_assoc]
  rw [sum_three_epsilon, sum_three_epsilon]
  simp only [permAction_apply, idx₃_comp_swap02]; dsimp only [e]; simp only [Equiv.coe_fn_mk]
  rcases fin2_cases i with rfl | rfl <;> rcases fin2_cases j with rfl | rfl <;>
    rcases fin2_cases k with rfl | rfl <;> ring

private lemma cubicTensor_eq_quadTensor_sub (ψ : ThreeQubitVec) (i j k : Fin 2) :
    (cubicTensor ψ).ofLp (idx₃ i j k) =
      (quadTensor 0 ψ).ofLp (i, 1) * ψ.ofLp (idx₃ 0 j k) -
        (quadTensor 0 ψ).ofLp (i, 0) * ψ.ofLp (idx₃ 1 j k) := by
  rw [cubicTensor_apply]; simp only [Finset.sum_neg_distrib, mul_assoc]
  rw [sum_three_epsilon, quadTensor_zero_apply, quadTensor_zero_apply]
  simp only [mul_assoc, sum_two_epsilon]; ring

private lemma quadTensor_zero_gram (ψ : ThreeQubitVec) (l r : Fin 2) :
    (∑ i : Fin 2, (quadTensor 0 ψ).ofLp (i, l) * star ((quadTensor 0 ψ).ofLp (i, r))) =
      (reduced₁ 0 ψ).trace * reduced₁ 0 ψ l r -
      (∑ n : Fin 2, ∑ n' : Fin 2, reduced₁ 2 ψ n n' *
        ∑ m' : Fin 2, ψ.ofLp (idx₃ l m' n') * star (ψ.ofLp (idx₃ r m' n))) -
      (∑ m : Fin 2, ∑ m' : Fin 2, reduced₁ 1 ψ m m' *
        ∑ n' : Fin 2, ψ.ofLp (idx₃ l m' n') * star (ψ.ofLp (idx₃ r m n'))) +
      (reduced₁ 0 ψ ^ 2) l r := by
  simp_rw [quadTensor_zero_apply, mul_assoc, sum_two_epsilon]
  simp only [Matrix.trace, Matrix.diag_apply, sq, Matrix.mul_apply, reduced₁_zero_apply,
    reduced₁_one_apply, reduced₁_two_apply]
  fin_cases l <;> fin_cases r <;> simp only [Fin.sum_univ_two, star_sub, star_mul] <;> ring

private lemma norm_sq_cubicTensor_base (ψ : ThreeQubitVec) :
    ‖cubicTensor ψ‖ ^ 2 =
      invI₀ ψ ^ 3 - invI₀ ψ * (invI 1 ψ + invI 2 ψ) +
        RCLike.re (tr₁₂ 1 ψ) + RCLike.re (tr₁₂ 2 ψ) - RCLike.re (reduced₁ 0 ψ ^ 3).trace := by
  let G : Fin 2 → Fin 2 → ℂ := fun l r ↦
    ∑ i : Fin 2, (quadTensor 0 ψ).ofLp (i, l) * star ((quadTensor 0 ψ).ofLp (i, r))
  have hnorm : ((‖cubicTensor ψ‖ ^ 2 : ℝ) : ℂ) = ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : Fin 2,
      (cubicTensor ψ).ofLp (idx₃ i j k) * star ((cubicTensor ψ).ofLp (idx₃ i j k)) := by
    rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp finThreeFunEquiv.symm, Fintype.sum_prod_type]
    push_cast; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ofReal_norm_sq _
  have hmul (a b c d : ℂ) : (a * b - c * d) * star (a * b - c * d) =
      (a * star a) * (b * star b) - (a * star c) * (b * star d) -
        (c * star a) * (d * star b) + (c * star c) * (d * star d) := by
    simp only [star_sub, star_mul]; ring
  have hjk (i : Fin 2) : (∑ j : Fin 2, ∑ k : Fin 2,
      (cubicTensor ψ).ofLp (idx₃ i j k) * star ((cubicTensor ψ).ofLp (idx₃ i j k))) =
      (quadTensor 0 ψ).ofLp (i, 1) * star ((quadTensor 0 ψ).ofLp (i, 1)) * reduced₁ 0 ψ 0 0 -
        (quadTensor 0 ψ).ofLp (i, 1) * star ((quadTensor 0 ψ).ofLp (i, 0)) * reduced₁ 0 ψ 0 1 -
        (quadTensor 0 ψ).ofLp (i, 0) * star ((quadTensor 0 ψ).ofLp (i, 1)) * reduced₁ 0 ψ 1 0 +
        (quadTensor 0 ψ).ofLp (i, 0) * star ((quadTensor 0 ψ).ofLp (i, 0)) * reduced₁ 0 ψ 1 1 := by
    simp_rw [cubicTensor_eq_quadTensor_sub, hmul]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← reduced₁_zero_apply]
  have hsum : ((‖cubicTensor ψ‖ ^ 2 : ℝ) : ℂ) = (G 0 0 + G 1 1) * (reduced₁ 0 ψ).trace -
      ∑ l : Fin 2, ∑ l' : Fin 2, reduced₁ 0 ψ l' l * G l l' := by
    rw [hnorm]; simp_rw [hjk]
    simp only [Fin.sum_univ_two, G, Matrix.trace, Matrix.diag_apply]; ring
  have hdiag : G 0 0 + G 1 1 =
      ((invI₀ ψ : ℝ) : ℂ) ^ 2 + (invI 0 ψ : ℂ) - (invI 1 ψ : ℂ) - (invI 2 ψ : ℂ) := by
    rw [← quadTensor_zero_complex_sum ψ, Finset.sum_comm]; simp only [G, Fin.sum_univ_two]
  have hgram : (∑ l : Fin 2, ∑ l' : Fin 2, reduced₁ 0 ψ l' l * G l l') =
      (invI₀ ψ : ℂ) * (invI 0 ψ : ℂ) - tr₁₂ 1 ψ - tr₁₂ 2 ψ + (reduced₁ 0 ψ ^ 3).trace := by
    simp_rw [show ∀ l l', G l l' = _ from quadTensor_zero_gram ψ, mul_add, mul_sub,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ht1 : (∑ l, ∑ l', reduced₁ 0 ψ l' l * ((reduced₁ 0 ψ).trace * reduced₁ 0 ψ l l')) =
        (invI₀ ψ : ℂ) * (invI 0 ψ : ℂ) := by
      rw [invI_eq_sum 0 ψ, ← trace_reduced₁ 0 ψ]; simp only [Fin.sum_univ_two]; ring
    have ht2 : (∑ l, ∑ l', reduced₁ 0 ψ l' l * ∑ n, ∑ n', reduced₁ 2 ψ n n' *
        ∑ m', ψ.ofLp (idx₃ l m' n') * star (ψ.ofLp (idx₃ l' m' n))) = tr₁₂ 1 ψ := by
      rw [tr₁₂_one_eq]; simp only [Fin.sum_univ_two]; ring
    have ht3 : (∑ l, ∑ l', reduced₁ 0 ψ l' l * ∑ m, ∑ m', reduced₁ 1 ψ m m' *
        ∑ n', ψ.ofLp (idx₃ l m' n') * star (ψ.ofLp (idx₃ l' m n'))) = tr₁₂ 2 ψ := by
      rw [tr₁₂_two_eq]; simp only [Fin.sum_univ_two]; ring
    have ht4 : (∑ l, ∑ l', reduced₁ 0 ψ l' l * (reduced₁ 0 ψ ^ 2) l l') =
        (reduced₁ 0 ψ ^ 3).trace := by
      rw [pow_succ' (reduced₁ 0 ψ) 2, Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply]; exact Finset.sum_comm
    rw [ht1, ht2, ht3, ht4]
  have hsum2 : ((‖cubicTensor ψ‖ ^ 2 : ℝ) : ℂ) =
      ((invI₀ ψ ^ 3 - invI₀ ψ * (invI 1 ψ + invI 2 ψ) : ℝ) : ℂ) +
        tr₁₂ 1 ψ + tr₁₂ 2 ψ - (reduced₁ 0 ψ ^ 3).trace := by
    rw [hsum, hdiag, trace_reduced₁ 0 ψ, hgram]; push_cast; ring
  simpa only [RCLike.re_to_complex, Complex.add_re, Complex.sub_re, Complex.ofReal_re] using
    congrArg RCLike.re hsum2

private lemma norm_sq_cubicTensor_one (ψ : ThreeQubitVec) :
    ‖cubicTensor ψ‖ ^ 2 =
      invI₀ ψ ^ 3 - invI₀ ψ * (invI 0 ψ + invI 2 ψ) +
        RCLike.re (tr₁₂ 0 ψ) + RCLike.re (tr₁₂ 2 ψ) - RCLike.re (reduced₁ 1 ψ ^ 3).trace := by
  have h := norm_sq_cubicTensor_base (permAction swap01 ψ); have hs := reduced₁_swap01 ψ
  rw [norm_sq_cubicTensor_swap01, invI₀_permAction, show invI 1 (permAction swap01 ψ) = invI 0 ψ
      by simp only [invI_def, hs.2.1], show invI 2 (permAction swap01 ψ) = invI 2 ψ by
      simp only [invI_def, hs.2.2], tr₁₂_one_swap01, tr₁₂_two_swap01, hs.1] at h
  exact h

private lemma norm_sq_cubicTensor_two (ψ : ThreeQubitVec) :
    ‖cubicTensor ψ‖ ^ 2 =
      invI₀ ψ ^ 3 - invI₀ ψ * (invI 0 ψ + invI 1 ψ) +
        RCLike.re (tr₁₂ 0 ψ) + RCLike.re (tr₁₂ 1 ψ) - RCLike.re (reduced₁ 2 ψ ^ 3).trace := by
  have h := norm_sq_cubicTensor_base (permAction swap02 ψ); have hs := reduced₁_swap02 ψ
  rw [norm_sq_cubicTensor_swap02, invI₀_permAction, show invI 1 (permAction swap02 ψ) = invI 1 ψ
      by simp only [invI_def, hs.2.1], show invI 2 (permAction swap02 ψ) = invI 0 ψ by
      simp only [invI_def, hs.2.2], tr₁₂_two_swap02, tr₁₂_one_swap02, hs.1] at h
  linarith

/-- The degree-6 Kempe invariant `invI₄ a ψ` is independent of the omitted qubit index `a`. -/
theorem invI₄_independent (a b : Fin 3) (ψ : ThreeQubitVec) : invI₄ a ψ = invI₄ b ψ := by
  have h0 := norm_sq_cubicTensor_base ψ; have h1 := norm_sq_cubicTensor_one ψ
  have h2 := norm_sq_cubicTensor_two ψ; have hch0 := reduced₁_trace_cube_real 0 ψ
  have hch1 := reduced₁_trace_cube_real 1 ψ; have hch2 := reduced₁_trace_cube_real 2 ψ
  have he0 := invI₄_eq_via 0 1 2 (by decide) (by decide) (by decide) (by decide) ψ
  have he1 := invI₄_eq_via 1 0 2 (by decide) (by decide) (by decide) (by decide) ψ
  have he2 := invI₄_eq_via 2 0 1 (by decide) (by decide) (by decide) (by decide) ψ
  have h01 : invI₄ 0 ψ = invI₄ 1 ψ := by linarith
  have h02 : invI₄ 0 ψ = invI₄ 2 ψ := by linarith
  fin_cases a <;> fin_cases b <;>
    (first | rfl | exact h01 | exact h02 | exact h01.symm | exact h02.symm |
      exact h01.symm.trans h02 | exact h02.symm.trans h01)

/-- The $\mathrm{W}$-measure squared in terms of the algebraically independent LU-invariants. -/
theorem wMeasure_sq_eq_invs (a : Fin 3) (ψ : ThreeQubitVec) :
    wMeasure ψ ^ 2 =
      (8 / 3 : ℝ) * invI₄ a ψ + (10 / 3 : ℝ) * invI₀ ψ ^ 3 -
        2 * invI₀ ψ * (invI 0 ψ + invI 1 ψ + invI 2 ψ) := by
  rw [invI₄_independent a 0 ψ, wMeasure_def]
  have h0 := norm_sq_cubicTensor_base ψ; have h1 := norm_sq_cubicTensor_one ψ
  have h2 := norm_sq_cubicTensor_two ψ; have hch0 := reduced₁_trace_cube_real 0 ψ
  have hch1 := reduced₁_trace_cube_real 1 ψ; have hch2 := reduced₁_trace_cube_real 2 ψ
  have he0 := invI₄_eq_via 0 1 2 (by decide) (by decide) (by decide) (by decide) ψ
  linarith

/-- The degree-8 three-tangle squared equals `16 * invI₅ ψ` (repairing the factor `4` typo in
`3qbW.tex:543`). -/
theorem threeTangle_sq_eq_invs (ψ : ThreeQubitVec) : threeTangle ψ ^ 2 = 16 * invI₅ ψ := by
  rw [threeTangle_def, quarticForm_eq_neg_two_mul_cayleyHyperdet, invI₅_def]
  rw [norm_mul, norm_neg, Complex.norm_ofNat]; ring

private lemma psiGHZ_apply (i j k : Fin 2) :
    psiGHZ.ofLp (idx₃ i j k) = if i = j ∧ j = k then ((Real.sqrt 2 : ℂ)⁻¹) else 0 := by
  rw [psiGHZ_def]; simp only [WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
    ket₃_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [funext_iff, Fin.forall_fin_succ]

/-- Counterexample refuting `threeTangle ψ ^ 2 = 4 * invI₅ ψ` (`3qbW.tex:543`) on `psiGHZ`. -/
theorem threeTangle_sq_ne_four_invI₅_psiGHZ : threeTangle psiGHZ ^ 2 ≠ 4 * invI₅ psiGHZ := by
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hdet : cayleyHyperdet psiGHZ = (1 / 4 : ℂ) := by
    rw [cayleyHyperdet_def]; simp only [psiGHZ_apply]; norm_num; rw [← sq, hsq]; norm_num
  rw [threeTangle_sq_eq_invs, invI₅_def, hdet]; norm_num

/-- Existential witness that the literal factor-`4` equation `3qbW.tex:543` fails on a normalized
three-qubit state vector. -/
theorem exists_norm_one_threeTangle_sq_ne_four_invI₅ :
    ∃ ψ : ThreeQubitVec, QuantumInformation.IsNormalizedState ψ ∧
      threeTangle ψ ^ 2 ≠ 4 * invI₅ ψ := by
  refine ⟨psiGHZ, ?_, threeTangle_sq_ne_four_invI₅_psiGHZ⟩
  rw [QuantumInformation.isNormalizedState_iff]
  have hsq : ‖psiGHZ‖ ^ 2 = 1 := by
    rw [norm_sq_eq_invI₀, ← Complex.ofReal_inj, invI₀_eq_sum_idx₃]
    simp only [Fin.sum_univ_two, psiGHZ_apply]; norm_num
    have h2 : (Real.sqrt 2 : ℂ)⁻¹ ^ 2 = (1 / 2 : ℂ) := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← sq, h2]; norm_num
  nlinarith [norm_nonneg psiGHZ]

end Papers.arxiv_2511_07617

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jifeng Ge, Juan Zhang, "Three-precision
   iterative refinement with parameter regularization and prediction for solving large sparse
   linear systems", arXiv:2501.04229v5, https://arxiv.org/abs/2501.04229. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NumericalRange
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting

import PaperLib.NumericalAnalysis.LinearAlgebra.Sylvester

/-!
# Convergence of the General Alternating-Direction Implicit (GADI) Framework

Formalizes the GADI matrix splitting iteration (`gadiH`, `gadiS`, `gadiHalfStep`, `gadiStep`, and
`gadiIterMatrix`), its exact algebraic error recurrence and accretive Cayley similarity identity,
and the convergence theorem under accretive matrix splittings for square matrices over `ℝ` and `ℂ`
(`[RCLike 𝕜]`).

## Main declarations

* `Papers.arxiv_2501_04229.gadiH`, `Papers.arxiv_2501_04229.gadiS`,
  `Papers.arxiv_2501_04229.gadiIterMatrix`, `Papers.arxiv_2501_04229.gadiHalfStep`,
  `Papers.arxiv_2501_04229.gadiStep`: core GADI splitting factors, iteration matrix, half-step,
  and full step.
* `Papers.arxiv_2501_04229.gadiH_mul_gadiS_sub_smul_add`,
  `Papers.arxiv_2501_04229.one_sub_smul_inv_gadiS_mul_inv_gadiH_mul_add`,
  `Papers.arxiv_2501_04229.gadiStep_eq_gadiIterMatrix_mulVec_add`,
  `Papers.arxiv_2501_04229.gadiStep_fixed_eq`,
  `Papers.arxiv_2501_04229.gadiStep_iterate_sub`,
  `Papers.arxiv_2501_04229.gadiIterMatrix_conj_accretiveCayley`: algebraic splitting, fixed-point,
  error-recurrence, and accretive Cayley similarity identities.
* `Papers.arxiv_2501_04229.isUnit_gadiH_of_isAccretive`,
  `Papers.arxiv_2501_04229.isUnit_gadiS_of_isAccretive`,
  `Papers.arxiv_2501_04229.isUnit_gadiH_of_isStrictlyAccretive`,
  `Papers.arxiv_2501_04229.isUnit_gadiS_of_isStrictlyAccretive`,
  `Papers.arxiv_2501_04229.l2_opNorm_accretiveCayley_inv_smul_le_one_of_isAccretive`,
  `Papers.arxiv_2501_04229.l2_opNorm_accretiveCayley_inv_smul_lt_one_of_isStrictlyAccretive`,
  `Papers.arxiv_2501_04229.isUnit_add_of_accretive_splitting`: invertibility and Cayley
  contraction bounds for accretive splittings.
* `Papers.arxiv_2501_04229.l2_opNorm_gadiS_mul_gadiIterMatrix_mul_inv_lt_one`,
  `Papers.arxiv_2501_04229.tendsto_gadiIterMatrix_pow_nhds_zero`,
  `Papers.arxiv_2501_04229.tendsto_gadiStep_iterate`,
  `Papers.arxiv_2501_04229.tendsto_gadiStep_iterate_of_mulVec_eq`,
  `Papers.arxiv_2501_04229.spectralRadius_gadiIterMatrix_lt_one`,
  `Papers.arxiv_2501_04229.spectralRadius_map_gadiIterMatrix_lt_one`: GADI convergence and
  spectral-radius bounds under accretive splittings (`M` and `N` accretive with at least one
  strictly accretive) for `0 < α` and `ω ∈ [0, 2)`.
* `Papers.arxiv_2501_04229.exists_not_isUnit_gadiH_of_arbitrary_splitting`,
  `Papers.arxiv_2501_04229.exists_divergent_gadi_of_arbitrary_splitting`,
  `Papers.arxiv_2501_04229.exists_divergent_gadi_of_arbitrary_splitting_real`: `2 × 2`
  counterexamples showing that arbitrary nonsingular splittings `A = M + N` without accretiveness
  need not have invertible GADI factors or convergent iterations.

## Source correspondence

* `docsiamart.tex`, Section 1.4 (`lines 399–404`) and Section 2.1
  (`lines 421–445`).

## Formalization Notes

* **Note 1 (Theorem 2.1)** (`docsiamart.tex`, Section 2.1, `lines 425–445`): the restated
  convergence theorem assumes only `A = M + N` without specifying accretiveness of the splitting
  matrices `M` and `N` (nor invertibility of `A`, `α • 1 + M`, and `α • 1 + N`). Without the
  accretive splitting hypothesis (`M` and `N` accretive with at least one strictly accretive),
  `gadiH M α` can be singular (`exists_not_isUnit_gadiH_of_arbitrary_splitting`) and even when `A`,
  `gadiH M α`, and `gadiS N α` are all invertible, the GADI iteration can have spectral radius `> 1`
  and diverge (`exists_divergent_gadi_of_arbitrary_splitting`). The repaired convergence results
  above hold under the accretive splitting hypothesis.
-/

public section

namespace Papers.arxiv_2501_04229

open Filter Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ENNReal NNReal

/-! ### Core GADI Definitions and APIs -/

section GadiFactors

variable {ι R : Type*} [DecidableEq ι] [Semiring R]

/-- The first GADI factor `H = α • 1 + M` associated with `M` and shift `α`. -/
def gadiH (M : Matrix ι ι R) (α : R) : Matrix ι ι R := α • 1 + M

/-- Definitional expansion of `gadiH`. -/
theorem gadiH_def (M : Matrix ι ι R) (α : R) : gadiH M α = α • 1 + M := by rfl

/-- Entrywise formula for `gadiH`. -/
@[simp, grind =]
theorem gadiH_apply (M : Matrix ι ι R) (α : R) (i j : ι) :
    gadiH M α i j = (if i = j then α else 0) + M i j := by
  rw [gadiH_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]

/-- At shift `α = 0`, `gadiH M 0` equals `M`. -/
@[simp, grind =]
theorem gadiH_zero_right (M : Matrix ι ι R) : gadiH M 0 = M := by simp [gadiH_def]

/-- On the zero matrix, `gadiH 0 α` equals `α • 1`. -/
@[simp, grind =]
theorem gadiH_zero_left (α : R) : gadiH (0 : Matrix ι ι R) α = α • 1 := by simp [gadiH_def]

/-- The second GADI factor `S = α • 1 + N` associated with `N` and shift `α`. -/
def gadiS (N : Matrix ι ι R) (α : R) : Matrix ι ι R := α • 1 + N

/-- Definitional expansion of `gadiS`. -/
theorem gadiS_def (N : Matrix ι ι R) (α : R) : gadiS N α = α • 1 + N := by rfl

/-- Entrywise formula for `gadiS`. -/
@[simp, grind =]
theorem gadiS_apply (N : Matrix ι ι R) (α : R) (i j : ι) :
    gadiS N α i j = (if i = j then α else 0) + N i j := by
  rw [gadiS_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
    mul_one, mul_zero]

/-- At shift `α = 0`, `gadiS N 0` equals `N`. -/
@[simp, grind =]
theorem gadiS_zero_right (N : Matrix ι ι R) : gadiS N 0 = N := by simp [gadiS_def]

/-- On the zero matrix, `gadiS 0 α` equals `α • 1`. -/
@[simp, grind =]
theorem gadiS_zero_left (α : R) : gadiS (0 : Matrix ι ι R) α = α • 1 := by simp [gadiS_def]

end GadiFactors

section GadiCore

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The GADI iteration matrix
`(α • 1 + N)⁻¹ * (α • 1 + M)⁻¹ * (α ^ 2 • 1 + M * N - ((1 - ω) * α) • (M + N))`. -/
noncomputable def gadiIterMatrix (M N : Matrix ι ι R) (α ω : R) : Matrix ι ι R :=
  (α • 1 + N)⁻¹ * (α • 1 + M)⁻¹ * (α ^ 2 • 1 + M * N - ((1 - ω) * α) • (M + N))

/-- Definitional expansion of `gadiIterMatrix`. -/
theorem gadiIterMatrix_def (M N : Matrix ι ι R) (α ω : R) :
    gadiIterMatrix M N α ω =
      (α • 1 + N)⁻¹ * (α • 1 + M)⁻¹ * (α ^ 2 • 1 + M * N - ((1 - ω) * α) • (M + N)) := by rfl

/-- Entrywise evaluation of `gadiIterMatrix`. -/
theorem gadiIterMatrix_apply (M N : Matrix ι ι R) (α ω : R) (i j : ι) :
    gadiIterMatrix M N α ω i j =
      ((α • 1 + N)⁻¹ * (α • 1 + M)⁻¹ *
        (α ^ 2 • 1 + M * N - ((1 - ω) * α) • (M + N))) i j := by rfl

/-- At `ω = 1`, `gadiIterMatrix` simplifies to
`(α • 1 + N)⁻¹ * (α • 1 + M)⁻¹ * (α ^ 2 • 1 + M * N)`. -/
@[simp, grind =]
theorem gadiIterMatrix_one_right (M N : Matrix ι ι R) (α : R) :
    gadiIterMatrix M N α 1 = (α • 1 + N)⁻¹ * (α • 1 + M)⁻¹ * (α ^ 2 • 1 + M * N) := by
  simp [gadiIterMatrix_def]

/-- Expression for `gadiIterMatrix` in terms of `gadiH` and `gadiS`. -/
theorem gadiIterMatrix_eq_inv_gadiS_mul_inv_gadiH (M N : Matrix ι ι R) (α ω : R) :
    gadiIterMatrix M N α ω =
      (gadiS N α)⁻¹ * (gadiH M α)⁻¹ * (α ^ 2 • 1 + M * N - ((1 - ω) * α) • (M + N)) := by rfl

/-- The half-step update `(α • 1 + M)⁻¹ *ᵥ ((α • 1 - N) *ᵥ x + b)` of the GADI iteration. -/
noncomputable def gadiHalfStep (M N : Matrix ι ι R) (α : R) (b x : ι → R) : ι → R :=
  (α • 1 + M)⁻¹ *ᵥ ((α • 1 - N) *ᵥ x + b)

/-- Definitional expansion of `gadiHalfStep`. -/
theorem gadiHalfStep_def (M N : Matrix ι ι R) (α : R) (b x : ι → R) :
    gadiHalfStep M N α b x = (α • 1 + M)⁻¹ *ᵥ ((α • 1 - N) *ᵥ x + b) := by rfl

/-- Entrywise evaluation of `gadiHalfStep`. -/
theorem gadiHalfStep_apply (M N : Matrix ι ι R) (α : R) (b x : ι → R) (i : ι) :
    gadiHalfStep M N α b x i = ((α • 1 + M)⁻¹ *ᵥ ((α • 1 - N) *ᵥ x + b)) i := by rfl

/-- Evaluating `gadiHalfStep` at `x = 0` yields `(α • 1 + M)⁻¹ *ᵥ b`. -/
@[simp, grind =]
theorem gadiHalfStep_zero_vec (M N : Matrix ι ι R) (α : R) (b : ι → R) :
    gadiHalfStep M N α b 0 = (α • 1 + M)⁻¹ *ᵥ b := by simp [gadiHalfStep_def]

/-- One full GADI step
`(α • 1 + N)⁻¹ *ᵥ ((N - ((1 - ω) * α) • 1) *ᵥ x + ((2 - ω) * α) • gadiHalfStep M N α b x)`. -/
noncomputable def gadiStep (M N : Matrix ι ι R) (α ω : R) (b x : ι → R) : ι → R :=
  (α • 1 + N)⁻¹ *ᵥ ((N - ((1 - ω) * α) • 1) *ᵥ x + ((2 - ω) * α) • gadiHalfStep M N α b x)

/-- Definitional expansion of `gadiStep`. -/
theorem gadiStep_def (M N : Matrix ι ι R) (α ω : R) (b x : ι → R) :
    gadiStep M N α ω b x =
      (α • 1 + N)⁻¹ *ᵥ
        ((N - ((1 - ω) * α) • 1) *ᵥ x + ((2 - ω) * α) • gadiHalfStep M N α b x) := by rfl

/-- Entrywise evaluation of `gadiStep`. -/
theorem gadiStep_apply (M N : Matrix ι ι R) (α ω : R) (b x : ι → R) (i : ι) :
    gadiStep M N α ω b x i =
      ((α • 1 + N)⁻¹ *ᵥ
        ((N - ((1 - ω) * α) • 1) *ᵥ x + ((2 - ω) * α) • gadiHalfStep M N α b x)) i := by rfl

/-- Evaluating `gadiStep` at `x = 0` scales the two-step preconditioned right-hand side. -/
@[simp, grind =]
theorem gadiStep_zero_vec (M N : Matrix ι ι R) (α ω : R) (b : ι → R) :
    gadiStep M N α ω b 0 =
      ((2 - ω) * α) • (((α • 1 + N)⁻¹ * (α • 1 + M)⁻¹) *ᵥ b) := by
  simp [gadiStep_def, mulVec_smul]

/-! ### Algebraic Splitting, Fixed-Point, and Accretive Cayley Identities -/

private lemma gadi_step_matrix_identity (M N : Matrix ι ι R) (α ω : R) :
    (α • 1 + M) * (N - ((1 - ω) * α) • 1) + ((2 - ω) * α) • (α • 1 - N) =
      α ^ 2 • 1 + M * N - ((1 - ω) * α) • (M + N) := by
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, smul_mul_assoc, Matrix.one_mul,
    mul_smul_comm, Matrix.mul_one, mul_smul_comm, Matrix.mul_one, smul_sub, smul_smul, smul_smul]
  have h1 : α • N - ((2 - ω) * α) • N = -(((1 - ω) * α) • N) := by
    rw [← neg_smul, sub_eq_add_neg, ← neg_smul, ← add_smul]
    congr 1
    ring
  have h2 : -(((1 - ω) * α * α) • (1 : Matrix ι ι R)) + (((2 - ω) * α * α) • 1) =
      α ^ 2 • (1 : Matrix ι ι R) := by
    rw [← neg_smul, ← add_smul]
    congr 1
    ring
  rw [smul_add]
  calc
    α • N - ((1 - ω) * α * α) • 1 + (M * N - ((1 - ω) * α) • M) +
        (((2 - ω) * α * α) • 1 - ((2 - ω) * α) • N)
      = (α • N - ((2 - ω) * α) • N) +
          (-(((1 - ω) * α * α) • (1 : Matrix ι ι R)) + ((2 - ω) * α * α) • 1) +
          M * N - ((1 - ω) * α) • M := by abel
    _ = -(((1 - ω) * α) • N) + α ^ 2 • 1 + M * N - ((1 - ω) * α) • M := by rw [h1, h2]
    _ = α ^ 2 • 1 + M * N - (((1 - ω) * α) • M + ((1 - ω) * α) • N) := by abel

/-- Fundamental splitting polynomial identity for the GADI factors:
`(α • 1 + M) * (α • 1 + N) - ((2 - ω) * α) • (M + N) =
α ^ 2 • 1 + M * N - ((1 - ω) * α) • (M + N)`. -/
theorem gadiH_mul_gadiS_sub_smul_add (M N : Matrix ι ι R) (α ω : R) :
    (α • 1 + M) * (α • 1 + N) - ((2 - ω) * α) • (M + N) =
      α ^ 2 • 1 + M * N - ((1 - ω) * α) • (M + N) := by
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, smul_mul_assoc, smul_mul_assoc,
    Matrix.one_mul, Matrix.one_mul, mul_smul_comm, Matrix.mul_one, smul_smul, ← sq]
  have hlin : α • N + α • M - ((2 - ω) * α) • (M + N) = -(((1 - ω) * α) • (M + N)) := by
    rw [add_comm (α • N) (α • M), ← smul_add, sub_eq_add_neg, ← neg_smul, ← add_smul,
      ← neg_smul]
    congr 1
    ring
  calc
    α ^ 2 • (1 : Matrix ι ι R) + α • N + (α • M + M * N) - ((2 - ω) * α) • (M + N)
      = α ^ 2 • 1 + M * N + (α • N + α • M - ((2 - ω) * α) • (M + N)) := by abel
    _ = α ^ 2 • 1 + M * N - ((1 - ω) * α) • (M + N) := by rw [hlin, ← sub_eq_add_neg]

/-- When `gadiH M α` and `gadiS N α` are invertible,
`1 - ((2 - ω) * α) • ((gadiS N α)⁻¹ * (gadiH M α)⁻¹ * (M + N)) = gadiIterMatrix M N α ω`. -/
theorem one_sub_smul_inv_gadiS_mul_inv_gadiH_mul_add {M N : Matrix ι ι R} {α ω : R}
    (hH : IsUnit (gadiH M α)) (hS : IsUnit (gadiS N α)) :
    1 - ((2 - ω) * α) • ((gadiS N α)⁻¹ * (gadiH M α)⁻¹ * (M + N)) =
      gadiIterMatrix M N α ω := by
  have hdetH : IsUnit (gadiH M α).det := (gadiH M α).isUnit_iff_isUnit_det.mp hH
  have hdetS : IsUnit (gadiS N α).det := (gadiS N α).isUnit_iff_isUnit_det.mp hS
  have hleft : (gadiS N α)⁻¹ * (gadiH M α)⁻¹ * (gadiH M α * gadiS N α) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc (gadiS N α)⁻¹, nonsing_inv_mul _ hdetH,
      Matrix.mul_one, nonsing_inv_mul _ hdetS]
  calc
    1 - ((2 - ω) * α) • ((gadiS N α)⁻¹ * (gadiH M α)⁻¹ * (M + N))
      = (gadiS N α)⁻¹ * (gadiH M α)⁻¹ * (gadiH M α * gadiS N α) -
          (gadiS N α)⁻¹ * (gadiH M α)⁻¹ * (((2 - ω) * α) • (M + N)) := by
        rw [hleft, Matrix.mul_smul]
    _ = (gadiS N α)⁻¹ * (gadiH M α)⁻¹ * (gadiH M α * gadiS N α - ((2 - ω) * α) • (M + N)) := by
        rw [← Matrix.mul_sub]
    _ = gadiIterMatrix M N α ω := by
        rw [gadiH_def, gadiS_def, gadiH_mul_gadiS_sub_smul_add, gadiIterMatrix_def]

/-- Affine form of one GADI step when `gadiH M α` is invertible:
`gadiStep M N α ω b x = gadiIterMatrix M N α ω *ᵥ x +
((2 - ω) * α) • (((gadiS N α)⁻¹ * (gadiH M α)⁻¹) *ᵥ b)`. -/
theorem gadiStep_eq_gadiIterMatrix_mulVec_add {M N : Matrix ι ι R} {α ω : R}
    (hH : IsUnit (gadiH M α)) (b x : ι → R) :
    gadiStep M N α ω b x =
      gadiIterMatrix M N α ω *ᵥ x +
        ((2 - ω) * α) • (((gadiS N α)⁻¹ * (gadiH M α)⁻¹) *ᵥ b) := by
  have hdetH : IsUnit (gadiH M α).det := (gadiH M α).isUnit_iff_isUnit_det.mp hH
  have hHinv : (gadiH M α)⁻¹ * gadiH M α = 1 := nonsing_inv_mul _ hdetH
  have hinner : (N - ((1 - ω) * α) • 1) *ᵥ x +
      ((2 - ω) * α) • ((gadiH M α)⁻¹ *ᵥ ((α • 1 - N) *ᵥ x + b)) =
      ((gadiH M α)⁻¹ * (α ^ 2 • 1 + M * N - ((1 - ω) * α) • (M + N))) *ᵥ x +
        ((2 - ω) * α) • ((gadiH M α)⁻¹ *ᵥ b) := by
    rw [mulVec_add, smul_add, ← add_assoc]
    congr 1
    calc
      (N - ((1 - ω) * α) • 1) *ᵥ x + ((2 - ω) * α) • ((gadiH M α)⁻¹ *ᵥ ((α • 1 - N) *ᵥ x))
        = (((gadiH M α)⁻¹ * gadiH M α) * (N - ((1 - ω) * α) • 1)) *ᵥ x +
            ((gadiH M α)⁻¹ * (((2 - ω) * α) • (α • 1 - N))) *ᵥ x := by
          rw [hHinv, Matrix.one_mul, ← mulVec_smul, ← smul_mulVec, mulVec_mulVec]
      _ = ((gadiH M α)⁻¹ * (gadiH M α * (N - ((1 - ω) * α) • 1) +
            ((2 - ω) * α) • (α • 1 - N))) *ᵥ x := by
          rw [Matrix.mul_assoc, ← add_mulVec, ← Matrix.mul_add]
      _ = ((gadiH M α)⁻¹ * (α ^ 2 • 1 + M * N - ((1 - ω) * α) • (M + N))) *ᵥ x := by
          rw [gadiH_def, gadi_step_matrix_identity]
  rw [gadiStep_def, gadiHalfStep_def, show α • 1 + M = gadiH M α from rfl,
    show α • 1 + N = gadiS N α from rfl, hinner, mulVec_add, mulVec_mulVec, mulVec_smul,
    mulVec_mulVec, ← Matrix.mul_assoc, gadiIterMatrix_eq_inv_gadiS_mul_inv_gadiH]

/-- Any solution of `(M + N) *ᵥ x = b` is a fixed point of `gadiStep M N α ω b` whenever
`gadiH M α` and `gadiS N α` are invertible. -/
theorem gadiStep_fixed_eq {M N : Matrix ι ι R} {α ω : R}
    (hH : IsUnit (gadiH M α)) (hS : IsUnit (gadiS N α))
    {b x : ι → R} (hbx : (M + N) *ᵥ x = b) :
    gadiStep M N α ω b x = x := by
  rw [gadiStep_eq_gadiIterMatrix_mulVec_add hH b x, ← hbx, mulVec_mulVec,
    ← one_sub_smul_inv_gadiS_mul_inv_gadiH_mul_add hH hS, sub_mulVec, one_mulVec,
    smul_mulVec, sub_add_cancel]

/-- Exact GADI error recurrence: when `A = M + N` and `A`, `gadiH M α`, `gadiS N α` are all
invertible, `(gadiStep M N α ω b)^[k] x₀ - A⁻¹ *ᵥ b =
(gadiIterMatrix M N α ω) ^ k *ᵥ (x₀ - A⁻¹ *ᵥ b)`. -/
theorem gadiStep_iterate_sub {A M N : Matrix ι ι R} {α ω : R}
    (hsum : A = M + N) (hA : IsUnit A) (hH : IsUnit (gadiH M α)) (hS : IsUnit (gadiS N α))
    (b x₀ : ι → R) (k : ℕ) :
    (gadiStep M N α ω b)^[k] x₀ - A⁻¹ *ᵥ b =
      (gadiIterMatrix M N α ω) ^ k *ᵥ (x₀ - A⁻¹ *ᵥ b) := by
  have hdetA : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA
  have hsol : (M + N) *ᵥ (A⁻¹ *ᵥ b) = b := by
    rw [← hsum, mulVec_mulVec, mul_nonsing_inv A hdetA, one_mulVec]
  have hfix : gadiStep M N α ω b (A⁻¹ *ᵥ b) = A⁻¹ *ᵥ b := gadiStep_fixed_eq hH hS hsol
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', ← mulVec_mulVec, ← ih]
    conv_lhs => rw [← hfix]
    rw [gadiStep_eq_gadiIterMatrix_mulVec_add hH b,
      gadiStep_eq_gadiIterMatrix_mulVec_add hH b, add_sub_add_right_eq_sub, ← mulVec_sub]

end GadiCore

section GadiCayley

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

private lemma isUnit_smul_one {c : K} (hc : c ≠ 0) : IsUnit (c • (1 : Matrix ι ι K)) :=
  isUnit_iff_exists_inv.mpr ⟨c⁻¹ • 1, by
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hc, one_smul, Matrix.one_mul]⟩

private lemma inv_smul_matrix_field {c : K} (hc : c ≠ 0) (X : Matrix ι ι K) :
    (c • X)⁻¹ = c⁻¹ • X⁻¹ := by
  by_cases hX : IsUnit X
  · exact Matrix.inv_eq_right_inv (by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hc, one_smul,
        mul_nonsing_inv X (X.isUnit_iff_isUnit_det.mp hX)])
  · have hnotX : ¬ IsUnit X.det := mt X.isUnit_iff_isUnit_det.mpr hX
    have hdet0 : X.det = 0 := by by_contra hne; exact hnotX (Ne.isUnit hne)
    have hnotcX : ¬ IsUnit (c • X).det := by rw [det_smul, hdet0, mul_zero]; exact not_isUnit_zero
    rw [nonsing_inv_apply_not_isUnit X hnotX, nonsing_inv_apply_not_isUnit (c • X) hnotcX,
      smul_zero]

/-- Similarity between the GADI iteration matrix and a convex-type combination of the accretive
Cayley transforms of `α⁻¹ • M` and `α⁻¹ • N`: over a field `K` with `(2 : K) ≠ 0`, `α ≠ 0`, and
invertible `gadiH M α` and `gadiS N α`,
`gadiS N α * gadiIterMatrix M N α ω * (gadiS N α)⁻¹ =
(ω / 2) • 1 + (1 - ω / 2) • (accretiveCayley (α⁻¹ • M) * accretiveCayley (α⁻¹ • N))`. -/
theorem gadiIterMatrix_conj_accretiveCayley {M N : Matrix ι ι K} {α ω : K}
    (h2 : (2 : K) ≠ 0) (hα : α ≠ 0) (hH : IsUnit (gadiH M α)) (hS : IsUnit (gadiS N α)) :
    gadiS N α * gadiIterMatrix M N α ω * (gadiS N α)⁻¹ =
      (ω / 2) • 1 + (1 - ω / 2) • (accretiveCayley (α⁻¹ • M) * accretiveCayley (α⁻¹ • N)) := by
  let M' : Matrix ι ι K := α⁻¹ • M
  let N' : Matrix ι ι K := α⁻¹ • N
  have hH_eq : gadiH M α = α • (1 + M') := by
    simp only [M', gadiH_def, smul_add, smul_smul, mul_inv_cancel₀ hα, one_smul]
  have hS_eq : gadiS N α = α • (1 + N') := by
    simp only [N', gadiS_def, smul_add, smul_smul, mul_inv_cancel₀ hα, one_smul]
  have hM'_fac : 1 + M' = α⁻¹ • gadiH M α := by
    rw [hH_eq, smul_smul, inv_mul_cancel₀ hα, one_smul]
  have hN'_fac : 1 + N' = α⁻¹ • gadiS N α := by
    rw [hS_eq, smul_smul, inv_mul_cancel₀ hα, one_smul]
  have hM'_unit : IsUnit (1 + M') := by
    rw [hM'_fac, ← Matrix.one_mul (gadiH M α), ← smul_mul_assoc]
    exact (isUnit_smul_one (inv_ne_zero hα)).mul hH
  have hN'_unit : IsUnit (1 + N') := by
    rw [hN'_fac, ← Matrix.one_mul (gadiS N α), ← smul_mul_assoc]
    exact (isUnit_smul_one (inv_ne_zero hα)).mul hS
  have hdetM' : IsUnit (1 + M').det := (1 + M').isUnit_iff_isUnit_det.mp hM'_unit
  have hdetN' : IsUnit (1 + N').det := (1 + N').isUnit_iff_isUnit_det.mp hN'_unit
  have hdetS : IsUnit (gadiS N α).det := (gadiS N α).isUnit_iff_isUnit_det.mp hS
  have hinvH : (gadiH M α)⁻¹ = α⁻¹ • (1 + M')⁻¹ := by
    rw [hH_eq, inv_smul_matrix_field hα]
  have hinvS : (gadiS N α)⁻¹ = α⁻¹ • (1 + N')⁻¹ := by
    rw [hS_eq, inv_smul_matrix_field hα]
  have hM_eq : M = α • M' := by simp [M', smul_smul, mul_inv_cancel₀ hα]
  have hN_eq : N = α • N' := by simp [N', smul_smul, mul_inv_cancel₀ hα]
  have hnum : α ^ 2 • 1 + M * N - ((1 - ω) * α) • (M + N) =
      α ^ 2 • (1 + M' * N' - (1 - ω) • (M' + N')) := by
    have hMN_eq : M * N = α ^ 2 • (M' * N') := by
      calc
        M * N = (α • M') * (α • N') := by rw [← hM_eq, ← hN_eq]
        _ = α ^ 2 • (M' * N') := by rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← sq]
    have hadd_eq : ((1 - ω) * α) • (M + N) = α ^ 2 • ((1 - ω) • (M' + N')) := by
      calc
        ((1 - ω) * α) • (M + N) = ((1 - ω) * α) • (α • M' + α • N') := by rw [← hM_eq, ← hN_eq]
        _ = ((1 - ω) * α) • (α • (M' + N')) := by rw [← smul_add]
        _ = (((1 - ω) * α) * α) • (M' + N') := by rw [smul_smul]
        _ = (α ^ 2 * (1 - ω)) • (M' + N') := by rw [show (1 - ω) * α * α = α ^ 2 * (1 - ω) by ring]
        _ = α ^ 2 • ((1 - ω) • (M' + N')) := by rw [← smul_smul]
    rw [hMN_eq, hadd_eq, ← smul_add, ← smul_sub]
  have hlhs : gadiS N α * gadiIterMatrix M N α ω * (gadiS N α)⁻¹ =
      (1 + M')⁻¹ * (1 + M' * N' - (1 - ω) • (M' + N')) * (1 + N')⁻¹ := by
    calc
      gadiS N α * gadiIterMatrix M N α ω * (gadiS N α)⁻¹
        = (gadiS N α * (gadiS N α)⁻¹) * (gadiH M α)⁻¹ *
            (α ^ 2 • 1 + M * N - ((1 - ω) * α) • (M + N)) * (gadiS N α)⁻¹ := by
          rw [gadiIterMatrix_eq_inv_gadiS_mul_inv_gadiH]; simp only [Matrix.mul_assoc]
      _ = (α⁻¹ • (1 + M')⁻¹) * (α ^ 2 • (1 + M' * N' - (1 - ω) • (M' + N'))) *
            (α⁻¹ • (1 + N')⁻¹) := by
          rw [mul_nonsing_inv _ hdetS, Matrix.one_mul, hinvH, hinvS, hnum]
      _ = (1 + M')⁻¹ * (1 + M' * N' - (1 - ω) • (M' + N')) * (1 + N')⁻¹ := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
          rw [show α⁻¹ * (α ^ 2 * α⁻¹) = 1 by field_simp [hα], one_smul]
  have hid : (1 : Matrix ι ι K) = (1 + M')⁻¹ * ((1 + M') * (1 + N')) * (1 + N')⁻¹ := by
    calc
      (1 : Matrix ι ι K) = ((1 + M')⁻¹ * (1 + M')) * ((1 + N') * (1 + N')⁻¹) := by
          rw [nonsing_inv_mul _ hdetM', mul_nonsing_inv _ hdetN', Matrix.mul_one]
      _ = (1 + M')⁻¹ * ((1 + M') * (1 + N')) * (1 + N')⁻¹ := by simp only [Matrix.mul_assoc]
  have hmid : (ω / 2) • ((1 + M') * (1 + N')) + (1 - ω / 2) • ((1 - M') * (1 - N')) =
      1 + M' * N' - (1 - ω) • (M' + N') := by
    have hp : (1 + M') * (1 + N') = 1 + (M' + N') + M' * N' := by noncomm_ring
    have hm : (1 - M') * (1 - N') = 1 - (M' + N') + M' * N' := by noncomm_ring
    have hc1 : ω / 2 + (1 - ω / 2) = 1 := by ring
    have hc2 : ω / 2 - (1 - ω / 2) = -(1 - ω) := by field_simp [h2]; ring
    have hsum : (ω / 2) • ((1 + M') * (1 + N')) + (1 - ω / 2) • ((1 - M') * (1 - N')) =
        (ω / 2 + (1 - ω / 2)) • (1 : Matrix ι ι K) +
          (ω / 2 + (1 - ω / 2)) • (M' * N') +
          (ω / 2 - (1 - ω / 2)) • (M' + N') := by
      rw [hp, hm]
      simp only [smul_add, smul_sub, add_smul, sub_smul]
      abel
    rw [hsum, hc1, hc2, one_smul, one_smul, neg_smul, ← sub_eq_add_neg, add_sub_assoc]
  rw [hlhs, accretiveCayley_eq_inv_mul M', accretiveCayley_def N']
  symm
  calc
    (ω / 2) • (1 : Matrix ι ι K) +
        (1 - ω / 2) • ((1 + M')⁻¹ * (1 - M') * ((1 - N') * (1 + N')⁻¹))
      = (1 + M')⁻¹ * ((ω / 2) • ((1 + M') * (1 + N'))) * (1 + N')⁻¹ +
          (1 + M')⁻¹ * ((1 - ω / 2) • ((1 - M') * (1 - N'))) * (1 + N')⁻¹ := by
        nth_rw 1 [hid]
        simp only [Matrix.mul_assoc, smul_mul_assoc, mul_smul_comm]
    _ = (1 + M')⁻¹ * ((ω / 2) • ((1 + M') * (1 + N')) +
          (1 - ω / 2) • ((1 - M') * (1 - N'))) * (1 + N')⁻¹ := by
        rw [← Matrix.add_mul, ← Matrix.mul_add]
    _ = (1 + M')⁻¹ * (1 + M' * N' - (1 - ω) • (M' + N')) * (1 + N')⁻¹ := by rw [hmid]

end GadiCayley

/-! ### Accretive-Splitting Convergence Theorem -/

section AccretiveConvergence

variable {ι 𝕜 : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]

private lemma smul_of_nonneg_re_inner {M : Matrix ι ι 𝕜} {c : ℝ}
    (x : EuclideanSpace 𝕜 ι) :
    RCLike.re ⟪x, ((c : 𝕜) • M).toEuclideanLin x⟫_𝕜 =
      c * RCLike.re ⟪x, M.toEuclideanLin x⟫_𝕜 := by
  rw [map_smul, LinearMap.smul_apply, inner_smul_right, ← RCLike.real_smul_eq_coe_mul,
    RCLike.smul_re]

/-- Scaling an accretive matrix by a nonnegative real number preserves accretiveness. -/
theorem isAccretive_smul_of_nonneg {M : Matrix ι ι 𝕜} (hM : M.IsAccretive) {c : ℝ} (hc : 0 ≤ c) :
    ((c : 𝕜) • M).IsAccretive := by
  rw [isAccretive_iff]
  intro x
  rw [smul_of_nonneg_re_inner]
  exact mul_nonneg hc (isAccretive_iff.mp hM x)

/-- Scaling a strictly accretive matrix by a positive real number preserves strict
accretiveness. -/
theorem isStrictlyAccretive_smul_of_pos {M : Matrix ι ι 𝕜} (hM : M.IsStrictlyAccretive)
    {c : ℝ} (hc : 0 < c) : ((c : 𝕜) • M).IsStrictlyAccretive := by
  rw [isStrictlyAccretive_iff]
  intro x hx
  rw [smul_of_nonneg_re_inner]
  exact mul_pos hc (isStrictlyAccretive_iff.mp hM x hx)

/-- Under an accretive splitting (`M` and `N` accretive with at least one strictly accretive),
`M + N` is invertible (`IsUnit (M + N)`). -/
theorem isUnit_add_of_accretive_splitting {M N : Matrix ι ι 𝕜}
    (hMN : (M.IsStrictlyAccretive ∧ N.IsAccretive) ∨
      (M.IsAccretive ∧ N.IsStrictlyAccretive)) : IsUnit (M + N) := by
  rcases hMN with ⟨hM, hN⟩ | ⟨hM, hN⟩
  · exact (hM.add_isAccretive hN).isUnit
  · exact (hM.add_isStrictlyAccretive hN).isUnit

/-- If `M` is accretive and `0 < α`, then `gadiH M (α : 𝕜)` is invertible. -/
theorem isUnit_gadiH_of_isAccretive {M : Matrix ι ι 𝕜} (hM : M.IsAccretive) {α : ℝ} (hα : 0 < α) :
    IsUnit (gadiH M (α : 𝕜)) := by
  have hscaled : (((α⁻¹ : ℝ) : 𝕜) • M).IsAccretive :=
    isAccretive_smul_of_nonneg hM (inv_nonneg.mpr hα.le)
  have h1 : IsUnit (1 + ((α⁻¹ : ℝ) : 𝕜) • M) :=
    (isAccretive_iff_isUnit_one_add_and_l2_opNorm_accretiveCayley_le_one.mp hscaled).1
  have hfac : gadiH M (α : 𝕜) = ((α : 𝕜) • (1 : Matrix ι ι 𝕜)) * (1 + ((α⁻¹ : ℝ) : 𝕜) • M) := by
    rw [gadiH_def, smul_mul_assoc, Matrix.one_mul, smul_add, smul_smul]
    simp [RCLike.ofReal_ne_zero.mpr hα.ne']
  rw [hfac]
  exact (isUnit_smul_one (RCLike.ofReal_ne_zero.mpr hα.ne')).mul h1

/-- If `N` is accretive and `0 < α`, then `gadiS N (α : 𝕜)` is invertible. -/
theorem isUnit_gadiS_of_isAccretive {N : Matrix ι ι 𝕜} (hN : N.IsAccretive) {α : ℝ} (hα : 0 < α) :
    IsUnit (gadiS N (α : 𝕜)) := by
  rw [gadiS_def, ← gadiH_def]
  exact isUnit_gadiH_of_isAccretive hN hα

/-- If `M` is strictly accretive and `0 < α`, then `gadiH M (α : 𝕜)` is invertible. -/
theorem isUnit_gadiH_of_isStrictlyAccretive {M : Matrix ι ι 𝕜} (hM : M.IsStrictlyAccretive)
    {α : ℝ} (hα : 0 < α) : IsUnit (gadiH M (α : 𝕜)) :=
  isUnit_gadiH_of_isAccretive hM.isAccretive hα

/-- If `N` is strictly accretive and `0 < α`, then `gadiS N (α : 𝕜)` is invertible. -/
theorem isUnit_gadiS_of_isStrictlyAccretive {N : Matrix ι ι 𝕜} (hN : N.IsStrictlyAccretive)
    {α : ℝ} (hα : 0 < α) : IsUnit (gadiS N (α : 𝕜)) :=
  isUnit_gadiS_of_isAccretive hN.isAccretive hα

/-- If `M` is accretive and `0 < α`, then `‖accretiveCayley ((α⁻¹ : 𝕜) • M)‖ ≤ 1`. -/
theorem l2_opNorm_accretiveCayley_inv_smul_le_one_of_isAccretive {M : Matrix ι ι 𝕜}
    (hM : M.IsAccretive) {α : ℝ} (hα : 0 < α) :
    ‖accretiveCayley ((α⁻¹ : 𝕜) • M)‖ ≤ 1 := by
  have hscaled : ((α⁻¹ : 𝕜) • M).IsAccretive := by
    simpa using isAccretive_smul_of_nonneg hM (inv_nonneg.mpr hα.le)
  exact (isAccretive_iff_isUnit_one_add_and_l2_opNorm_accretiveCayley_le_one.mp hscaled).2

/-- If `M` is strictly accretive and `0 < α`, then `‖accretiveCayley ((α⁻¹ : 𝕜) • M)‖ < 1`. -/
theorem l2_opNorm_accretiveCayley_inv_smul_lt_one_of_isStrictlyAccretive {M : Matrix ι ι 𝕜}
    (hM : M.IsStrictlyAccretive) {α : ℝ} (hα : 0 < α) :
    ‖accretiveCayley ((α⁻¹ : 𝕜) • M)‖ < 1 := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNonempty
  · rw [Subsingleton.elim (accretiveCayley ((α⁻¹ : 𝕜) • M)) 0, norm_zero]; exact zero_lt_one
  · have hscaled : ((α⁻¹ : 𝕜) • M).IsStrictlyAccretive := by
      simpa using isStrictlyAccretive_smul_of_pos hM (inv_pos.mpr hα)
    exact (isStrictlyAccretive_iff_isUnit_one_add_and_l2_opNorm_accretiveCayley_lt_one.mp
      hscaled).2

/-- **GADI similarity contraction bound**: under an accretive splitting (`M` and `N` accretive with
at least one strictly accretive), `0 < α`, and `0 ≤ ω < 2`, the `gadiS N (α : 𝕜)`-conjugate of
`gadiIterMatrix M N (α : 𝕜) (ω : 𝕜)` has Euclidean operator norm strictly less than `1`. -/
theorem l2_opNorm_gadiS_mul_gadiIterMatrix_mul_inv_lt_one {M N : Matrix ι ι 𝕜} {α ω : ℝ}
    (hMN : (M.IsStrictlyAccretive ∧ N.IsAccretive) ∨
      (M.IsAccretive ∧ N.IsStrictlyAccretive))
    (hα : 0 < α) (hω0 : 0 ≤ ω) (hω2 : ω < 2) :
    ‖gadiS N (α : 𝕜) * gadiIterMatrix M N (α : 𝕜) (ω : 𝕜) * (gadiS N (α : 𝕜))⁻¹‖ < 1 := by
  have hM_acc : M.IsAccretive := hMN.elim (fun h ↦ h.1.isAccretive) (fun h ↦ h.1)
  have hN_acc : N.IsAccretive := hMN.elim (fun h ↦ h.2) (fun h ↦ h.2.isAccretive)
  let U : Matrix ι ι 𝕜 := accretiveCayley ((α : 𝕜)⁻¹ • M)
  let V : Matrix ι ι 𝕜 := accretiveCayley ((α : 𝕜)⁻¹ • N)
  have hUV_lt : ‖U * V‖ < 1 := by
    refine (norm_mul_le U V).trans_lt ?_
    rcases hMN with ⟨hM, hN⟩ | ⟨hM, hN⟩
    · have hU := l2_opNorm_accretiveCayley_inv_smul_lt_one_of_isStrictlyAccretive hM hα
      have hV := l2_opNorm_accretiveCayley_inv_smul_le_one_of_isAccretive hN hα
      exact (mul_le_of_le_one_right (norm_nonneg U) hV).trans_lt hU
    · have hU := l2_opNorm_accretiveCayley_inv_smul_le_one_of_isAccretive hM hα
      have hV := l2_opNorm_accretiveCayley_inv_smul_lt_one_of_isStrictlyAccretive hN hα
      exact (mul_le_of_le_one_left (norm_nonneg V) hU).trans_lt hV
  have hconj := gadiIterMatrix_conj_accretiveCayley (M := M) (N := N) (α := (α : 𝕜))
    (ω := (ω : 𝕜)) two_ne_zero (RCLike.ofReal_ne_zero.mpr hα.ne')
    (isUnit_gadiH_of_isAccretive hM_acc hα) (isUnit_gadiS_of_isAccretive hN_acc hα)
  have hone_le : ‖(1 : Matrix ι ι 𝕜)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by simp
  have hw1 : ((ω : 𝕜) / 2) = (((ω / 2 : ℝ) : 𝕜)) := by push_cast; ring
  have hw2 : (1 - (ω : 𝕜) / 2) = (((1 - ω / 2 : ℝ) : 𝕜)) := by push_cast; ring
  have hnorm1 : ‖(ω : 𝕜) / 2‖ = ω / 2 := by
    rw [hw1, RCLike.norm_ofReal, abs_of_nonneg (by linarith)]
  have hnorm2 : ‖1 - (ω : 𝕜) / 2‖ = 1 - ω / 2 := by
    rw [hw2, RCLike.norm_ofReal, abs_of_nonneg (by linarith)]
  rw [hconj]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, hnorm1, hnorm2]
  have hfirst : (ω / 2) * ‖(1 : Matrix ι ι 𝕜)‖ ≤ ω / 2 :=
    mul_le_of_le_one_right (by linarith) hone_le
  have hsecond : (1 - ω / 2) * ‖U * V‖ < 1 - ω / 2 := by
    nlinarith [hUV_lt]
  linarith

private lemma tendsto_pow_atTop_nhds_zero_of_isUnit_l2_opNorm_conj_lt_one
    {S T : Matrix ι ι 𝕜} (hS : IsUnit S) (hq : ‖S * T * S⁻¹‖ < 1) :
    Tendsto (fun k : ℕ ↦ T ^ k) atTop (nhds 0) := by
  have hdetS : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS
  set B : Matrix ι ι 𝕜 := S * T * S⁻¹
  have hB_pow : ∀ m : ℕ, B ^ m = S * T ^ m * S⁻¹ := fun m ↦ by
    induction m with
    | zero => simp [mul_nonsing_inv S hdetS]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ, show (S * T ^ m * S⁻¹) * (S * T * S⁻¹) =
        S * T ^ m * (S⁻¹ * S) * T * S⁻¹ by simp only [Matrix.mul_assoc],
        nonsing_inv_mul S hdetS, Matrix.mul_one, Matrix.mul_assoc S (T ^ m) T]
  have hpow_conj : ∀ m : ℕ, T ^ m = S⁻¹ * B ^ m * S := fun m ↦ by
    rw [hB_pow m]
    exact (show T ^ m = (S⁻¹ * S) * T ^ m * (S⁻¹ * S) by
      rw [nonsing_inv_mul S hdetS, Matrix.one_mul, Matrix.mul_one]).trans
        (by simp only [Matrix.mul_assoc])
  rw [← tendsto_add_atTop_iff_nat 1, tendsto_zero_iff_norm_tendsto_zero]
  have hupper : ∀ m : ℕ, ‖T ^ (m + 1)‖ ≤ (‖S⁻¹‖ * ‖S‖) * ‖B‖ ^ (m + 1) := fun m ↦ by
    rw [hpow_conj (m + 1)]
    refine ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _))).trans ?_
    have hb : (‖S⁻¹‖ * ‖B ^ (m + 1)‖) * ‖S‖ ≤ (‖S⁻¹‖ * ‖B‖ ^ (m + 1)) * ‖S‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (norm_pow_le' B (Nat.succ_pos m)) (norm_nonneg _)) (norm_nonneg _)
    exact hb.trans_eq (by ring)
  have hzero_rhs : Tendsto (fun m : ℕ ↦ (‖S⁻¹‖ * ‖S‖) * ‖B‖ ^ (m + 1)) atTop (nhds 0) := by
    simpa using ((tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg B) hq)).const_mul (‖S⁻¹‖ * ‖S‖)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero_rhs
    (fun _ ↦ norm_nonneg _) hupper

/-- **GADI matrix-power convergence**: under an accretive splitting (`M` and `N` accretive with
at least one strictly accretive), `0 < α`, and `0 ≤ ω < 2`, `(gadiIterMatrix M N (α : 𝕜)
(ω : 𝕜)) ^ k → 0` as `k → ∞`. -/
theorem tendsto_gadiIterMatrix_pow_nhds_zero {M N : Matrix ι ι 𝕜} {α ω : ℝ}
    (hMN : (M.IsStrictlyAccretive ∧ N.IsAccretive) ∨
      (M.IsAccretive ∧ N.IsStrictlyAccretive))
    (hα : 0 < α) (hω0 : 0 ≤ ω) (hω2 : ω < 2) :
    Tendsto (fun k : ℕ ↦ gadiIterMatrix M N (α : 𝕜) (ω : 𝕜) ^ k) atTop (nhds 0) :=
  have hN : N.IsAccretive := hMN.elim (fun h ↦ h.2) (fun h ↦ h.2.isAccretive)
  tendsto_pow_atTop_nhds_zero_of_isUnit_l2_opNorm_conj_lt_one (isUnit_gadiS_of_isAccretive hN hα)
    (l2_opNorm_gadiS_mul_gadiIterMatrix_mul_inv_lt_one hMN hα hω0 hω2)

/-- **GADI iteration convergence to `(M + N)⁻¹ *ᵥ b`**: under an accretive splitting (`M` and `N`
accretive with at least one strictly accretive), `0 < α`, and `0 ≤ ω < 2`, the GADI iterates
`(gadiStep M N (α : 𝕜) (ω : 𝕜) b)^[k] x₀` converge to `(M + N)⁻¹ *ᵥ b` for every right-hand
side `b` and initial guess `x₀`. -/
theorem tendsto_gadiStep_iterate {M N : Matrix ι ι 𝕜} {α ω : ℝ}
    (hMN : (M.IsStrictlyAccretive ∧ N.IsAccretive) ∨
      (M.IsAccretive ∧ N.IsStrictlyAccretive))
    (hα : 0 < α) (hω0 : 0 ≤ ω) (hω2 : ω < 2) (b x₀ : ι → 𝕜) :
    Tendsto (fun k : ℕ ↦ (gadiStep M N (α : 𝕜) (ω : 𝕜) b)^[k] x₀) atTop
      (nhds ((M + N)⁻¹ *ᵥ b)) := by
  have hM : M.IsAccretive := hMN.elim (fun h ↦ h.1.isAccretive) (fun h ↦ h.1)
  have hN : N.IsAccretive := hMN.elim (fun h ↦ h.2) (fun h ↦ h.2.isAccretive)
  have hA : IsUnit (M + N) := isUnit_add_of_accretive_splitting hMN
  have hH : IsUnit (gadiH M (α : 𝕜)) := isUnit_gadiH_of_isAccretive hM hα
  have hS : IsUnit (gadiS N (α : 𝕜)) := isUnit_gadiS_of_isAccretive hN hα
  rw [← tendsto_sub_nhds_zero_iff]
  simp_rw [gadiStep_iterate_sub (A := M + N) rfl hA hH hS b x₀]
  have hcont : Continuous (fun T : Matrix ι ι 𝕜 ↦ T *ᵥ (x₀ - (M + N)⁻¹ *ᵥ b)) := by
    refine continuous_pi fun i ↦ ?_
    simp only [mulVec, dotProduct]
    fun_prop
  simpa only [Function.comp_def, zero_mulVec] using
    (hcont.tendsto 0).comp (tendsto_gadiIterMatrix_pow_nhds_zero hMN hα hω0 hω2)

/-- **GADI convergence to the solution of `A *ᵥ x = b`**: when `A = M + N` with `M` and `N`
accretive and at least one strictly accretive, `0 < α`, `0 ≤ ω < 2`, and `A *ᵥ x = b`, the GADI
iterates `(gadiStep M N (α : 𝕜) (ω : 𝕜) b)^[k] x₀` converge to `x`. -/
theorem tendsto_gadiStep_iterate_of_mulVec_eq {A M N : Matrix ι ι 𝕜} {α ω : ℝ}
    (hsum : A = M + N)
    (hMN : (M.IsStrictlyAccretive ∧ N.IsAccretive) ∨
      (M.IsAccretive ∧ N.IsStrictlyAccretive))
    (hα : 0 < α) (hω0 : 0 ≤ ω) (hω2 : ω < 2) {b x : ι → 𝕜} (hAx : A *ᵥ x = b)
    (x₀ : ι → 𝕜) :
    Tendsto (fun k : ℕ ↦ (gadiStep M N (α : 𝕜) (ω : 𝕜) b)^[k] x₀) atTop (nhds x) := by
  have hA : IsUnit (M + N) := isUnit_add_of_accretive_splitting hMN
  have hx_eq : (M + N)⁻¹ *ᵥ b = x := by
    rw [← hAx, hsum, mulVec_mulVec, nonsing_inv_mul _ ((M + N).isUnit_iff_isUnit_det.mp hA),
      one_mulVec]
  simpa only [hx_eq] using tendsto_gadiStep_iterate hMN hα hω0 hω2 b x₀

end AccretiveConvergence

section SpectralRadiusBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **GADI spectral radius bound over `ℂ`**: under an accretive splitting (`M` and `N` accretive
with at least one strictly accretive), `0 < α`, and `0 ≤ ω < 2`,
`spectralRadius ℂ (gadiIterMatrix M N (α : ℂ) (ω : ℂ)) < 1`. -/
theorem spectralRadius_gadiIterMatrix_lt_one {M N : Matrix ι ι ℂ} {α ω : ℝ}
    (hMN : (M.IsStrictlyAccretive ∧ N.IsAccretive) ∨
      (M.IsAccretive ∧ N.IsStrictlyAccretive))
    (hα : 0 < α) (hω0 : 0 ≤ ω) (hω2 : ω < 2) :
    spectralRadius ℂ (gadiIterMatrix M N (α : ℂ) (ω : ℂ)) < 1 := by
  have hN : N.IsAccretive := hMN.elim (fun h ↦ h.2) (fun h ↦ h.2.isAccretive)
  have h4 : ∃ S : Matrix ι ι ℂ, IsUnit S ∧
      ‖S * gadiIterMatrix M N (α : ℂ) (ω : ℂ) * S⁻¹‖ < 1 :=
    ⟨gadiS N (α : ℂ), isUnit_gadiS_of_isAccretive hN hα,
      l2_opNorm_gadiS_mul_gadiIterMatrix_mul_inv_lt_one hMN hα hω0 hω2⟩
  exact ((tendsto_pow_atTop_nhds_zero_tfae _).out 3 4).mpr h4

/-- **GADI spectral radius bound for real matrices**: under an accretive splitting of real matrices
`M, N : Matrix ι ι ℝ` (`M` and `N` accretive with at least one strictly accretive), `0 < α`, and
`0 ≤ ω < 2`, the complexified iteration matrix satisfies
`spectralRadius ℂ ((gadiIterMatrix M N α ω).map (algebraMap ℝ ℂ)) < 1`. -/
theorem spectralRadius_map_gadiIterMatrix_lt_one {M N : Matrix ι ι ℝ} {α ω : ℝ}
    (hMN : (M.IsStrictlyAccretive ∧ N.IsAccretive) ∨
      (M.IsAccretive ∧ N.IsStrictlyAccretive))
    (hα : 0 < α) (hω0 : 0 ≤ ω) (hω2 : ω < 2) :
    spectralRadius ℂ ((gadiIterMatrix M N α ω).map (algebraMap ℝ ℂ)) < 1 := by
  let f := algebraMap ℝ ℂ
  let T : Matrix ι ι ℝ := gadiIterMatrix M N α ω
  have hpow : ∀ k : ℕ, (T.map f) ^ k = (T ^ k).map f := fun k ↦
    (map_pow f.mapMatrix T k).symm
  have hcont : Continuous (fun A : Matrix ι ι ℝ ↦ A.map f) :=
    continuous_matrix fun i j ↦
      Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
  have ht0 := (hcont.tendsto 0).comp (tendsto_gadiIterMatrix_pow_nhds_zero (𝕜 := ℝ) hMN hα hω0 hω2)
  have htend : Tendsto (fun k : ℕ ↦ (T.map f) ^ k) atTop (nhds 0) := by
    simpa only [Function.comp_def, hpow, RCLike.ofReal_real_eq_id, id_eq,
      Matrix.map_zero (f := f) (RingHom.map_zero f)] using ht0
  exact ((tendsto_pow_atTop_nhds_zero_tfae (T.map f)).out 1 3).mp htend

end SpectralRadiusBounds

/-! ### Note 1 (Theorem 2.1) Counterexamples on `Fin 2` -/

section Note1Counterexamples

/-- **Theorem 2.1 discrepancy counterexample (singular GADI factor)**: over any `[RCLike 𝕜]`,
`M = -1` and `N = (2 : 𝕜) • 1` split `A = M + N = 1` (`IsUnit A`) with `α = 1 > 0`, yet
`gadiH M (α : 𝕜) = 0` is not invertible. -/
theorem exists_not_isUnit_gadiH_of_arbitrary_splitting {𝕜 : Type*} [RCLike 𝕜] :
    ∃ A M N : Matrix (Fin 2) (Fin 2) 𝕜, ∃ α : ℝ,
      0 < α ∧ A = M + N ∧ IsUnit A ∧ ¬ IsUnit (gadiH M (α : 𝕜)) := by
  refine ⟨1, -1, (2 : 𝕜) • 1, 1, one_pos, ?_, isUnit_one, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; simp; norm_num
    · simp [hij]
  · rw [show gadiH (-1 : Matrix (Fin 2) (Fin 2) 𝕜) ((1 : ℝ) : 𝕜) = 0 by simp [gadiH_def]]
    exact not_isUnit_zero

private lemma smul_one_pow {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (c : R) (m : ℕ) : ((c • (1 : Matrix ι ι R)) ^ m) = (c ^ m) • 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.one_mul, pow_succ]

/-- **Theorem 2.1 discrepancy counterexample (divergent iteration with invertible factors)**: on
`Matrix (Fin 2) (Fin 2) ℂ`, `M = (-3 : ℂ) • 1` and `N = (4 : ℂ) • 1` split `A = M + N = 1`
(`IsUnit A`) with `α = 1 > 0`, `ω = 1 ∈ [0, 2)`, and invertible GADI factors `gadiH M 1` and
`gadiS N 1`, yet `gadiIterMatrix M N 1 1 = (11 / 10 : ℂ) • 1`,
`1 < spectralRadius ℂ (gadiIterMatrix M N 1 1)`, and the GADI iterates starting from
`fun _ ↦ (1 : ℂ)` with right-hand side `0` do not converge to `0`. -/
theorem exists_divergent_gadi_of_arbitrary_splitting :
    ∃ A M N : Matrix (Fin 2) (Fin 2) ℂ, ∃ α ω : ℝ,
      0 < α ∧ 0 ≤ ω ∧ ω < 2 ∧ A = M + N ∧ IsUnit A ∧
      IsUnit (gadiH M (α : ℂ)) ∧ IsUnit (gadiS N (α : ℂ)) ∧
      gadiIterMatrix M N (α : ℂ) (ω : ℂ) = (11 / 10 : ℂ) • 1 ∧
      1 < spectralRadius ℂ (gadiIterMatrix M N (α : ℂ) (ω : ℂ)) ∧
      ¬ Tendsto (fun k : ℕ ↦ (gadiStep M N (α : ℂ) (ω : ℂ) 0)^[k] (fun _ ↦ 1)) atTop
        (nhds 0) := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := (-3 : ℂ) • 1
  let N : Matrix (Fin 2) (Fin 2) ℂ := (4 : ℂ) • 1
  let A : Matrix (Fin 2) (Fin 2) ℂ := 1
  have hsum : A = M + N := by
    dsimp only [A, M, N]
    rw [← add_smul]
    norm_num
  have hH_eq : gadiH M (1 : ℂ) = (-2 : ℂ) • 1 := by
    dsimp only [M]
    rw [gadiH_def, ← add_smul]
    norm_num
  have hS_eq : gadiS N (1 : ℂ) = (5 : ℂ) • 1 := by
    dsimp only [N]
    rw [gadiS_def, ← add_smul]
    norm_num
  have hH_unit : IsUnit (gadiH M (1 : ℂ)) := by
    rw [hH_eq]
    exact isUnit_smul_one (by norm_num)
  have hS_unit : IsUnit (gadiS N (1 : ℂ)) := by
    rw [hS_eq]
    exact isUnit_smul_one (by norm_num)
  have hT_eq : gadiIterMatrix M N (1 : ℂ) (1 : ℂ) = (11 / 10 : ℂ) • 1 := by
    rw [gadiIterMatrix_one_right, ← gadiS_def, ← gadiH_def, hH_eq, hS_eq,
      inv_smul_matrix_field (by norm_num), inv_smul_matrix_field (by norm_num), inv_one]
    dsimp only [M, N]
    simp only [one_pow, one_smul, smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.one_mul]
    nth_rw 1 [← one_smul ℂ (1 : Matrix (Fin 2) (Fin 2) ℂ)]
    rw [← add_smul, smul_smul]
    norm_num
  have hspec : (11 / 10 : ℂ) ∈ spectrum ℂ (gadiIterMatrix M N (1 : ℂ) (1 : ℂ)) := by
    rw [hT_eq, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, sub_self]
    exact not_isUnit_zero
  have hrho : 1 < spectralRadius ℂ (gadiIterMatrix M N (1 : ℂ) (1 : ℂ)) := by
    have hle : (‖(11 / 10 : ℂ)‖₊ : ℝ≥0∞) ≤
        spectralRadius ℂ (gadiIterMatrix M N (1 : ℂ) (1 : ℂ)) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ _) ↦ (‖k‖₊ : ℝ≥0∞)) (11 / 10 : ℂ) hspec
    have hlt : (1 : ℝ≥0∞) < (‖(11 / 10 : ℂ)‖₊ : ℝ≥0∞) := by
      have hnn : (1 : ℝ) < ‖(11 / 10 : ℂ)‖ := by norm_num
      exact_mod_cast hnn
    exact hlt.trans_le hle
  have hdiv :
      ¬ Tendsto (fun k : ℕ ↦ (gadiStep M N (1 : ℂ) (1 : ℂ) 0)^[k] (fun _ ↦ 1))
        atTop (nhds 0) := by
    intro htend
    have herr : ∀ k : ℕ,
        (gadiStep M N (1 : ℂ) (1 : ℂ) 0)^[k] (fun _ ↦ 1) =
          ((11 / 10 : ℂ) ^ k) • (fun _ : Fin 2 ↦ (1 : ℂ)) := fun k ↦ by
      have hsub := gadiStep_iterate_sub (ω := 1) hsum isUnit_one hH_unit hS_unit 0 (fun _ ↦ 1) k
      rw [mulVec_zero, sub_zero, sub_zero, hT_eq, smul_one_pow, smul_mulVec, one_mulVec] at hsub
      exact hsub
    have hcoord : Tendsto (fun k : ℕ ↦ (11 / 10 : ℂ) ^ k) atTop (nhds 0) := by
      have ht0 := ((continuous_apply (0 : Fin 2)).tendsto (0 : Fin 2 → ℂ)).comp htend
      simpa [Function.comp_def, herr] using ht0
    have hlt1 := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hcoord
    norm_num at hlt1
  refine ⟨A, M, N, 1, 1, one_pos, zero_le_one, one_lt_two, hsum, isUnit_one, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simpa only [Complex.ofReal_one] using
    (by first | exact hH_unit | exact hS_unit | exact hT_eq | exact hrho | exact hdiv)

/-- **Theorem 2.1 discrepancy counterexample (divergent real iteration with invertible factors)**:
on `Matrix (Fin 2) (Fin 2) ℝ`, `M = (-3 : ℝ) • 1` and `N = (4 : ℝ) • 1` split `A = M + N = 1`
(`IsUnit A`) with `α = 1 > 0`, `ω = 1 ∈ [0, 2)`, and invertible GADI factors `gadiH M 1` and
`gadiS N 1`, yet `gadiIterMatrix M N 1 1 = (11 / 10 : ℝ) • 1`,
`1 < spectralRadius ℂ ((gadiIterMatrix M N 1 1).map (algebraMap ℝ ℂ))`, and the GADI iterates
starting from `fun _ ↦ (1 : ℝ)` with right-hand side `0` do not converge to `0`. -/
theorem exists_divergent_gadi_of_arbitrary_splitting_real :
    ∃ A M N : Matrix (Fin 2) (Fin 2) ℝ, ∃ α ω : ℝ,
      0 < α ∧ 0 ≤ ω ∧ ω < 2 ∧ A = M + N ∧ IsUnit A ∧
      IsUnit (gadiH M α) ∧ IsUnit (gadiS N α) ∧
      gadiIterMatrix M N α ω = (11 / 10 : ℝ) • 1 ∧
      1 < spectralRadius ℂ ((gadiIterMatrix M N α ω).map (algebraMap ℝ ℂ)) ∧
      ¬ Tendsto (fun k : ℕ ↦ (gadiStep M N α ω 0)^[k] (fun _ ↦ 1)) atTop (nhds 0) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := (-3 : ℝ) • 1
  let N : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hsum : A = M + N := by
    dsimp only [A, M, N]
    rw [← add_smul]
    norm_num
  have hH_eq : gadiH M (1 : ℝ) = (-2 : ℝ) • 1 := by
    dsimp only [M]
    rw [gadiH_def, ← add_smul]
    norm_num
  have hS_eq : gadiS N (1 : ℝ) = (5 : ℝ) • 1 := by
    dsimp only [N]
    rw [gadiS_def, ← add_smul]
    norm_num
  have hH_unit : IsUnit (gadiH M (1 : ℝ)) := by
    rw [hH_eq]
    exact isUnit_smul_one (by norm_num)
  have hS_unit : IsUnit (gadiS N (1 : ℝ)) := by
    rw [hS_eq]
    exact isUnit_smul_one (by norm_num)
  have hT_eq : gadiIterMatrix M N (1 : ℝ) (1 : ℝ) = (11 / 10 : ℝ) • 1 := by
    rw [gadiIterMatrix_one_right, ← gadiS_def, ← gadiH_def, hH_eq, hS_eq,
      inv_smul_matrix_field (by norm_num), inv_smul_matrix_field (by norm_num), inv_one]
    dsimp only [M, N]
    simp only [one_pow, one_smul, smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.one_mul]
    nth_rw 1 [← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ)]
    rw [← add_smul, smul_smul]
    norm_num
  have hmap_eq : ((gadiIterMatrix M N (1 : ℝ) (1 : ℝ)).map (algebraMap ℝ ℂ)) =
      (11 / 10 : ℂ) • 1 := by
    rw [hT_eq]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hspec : (11 / 10 : ℂ) ∈
      spectrum ℂ ((gadiIterMatrix M N (1 : ℝ) (1 : ℝ)).map (algebraMap ℝ ℂ)) := by
    rw [hmap_eq, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, sub_self]
    exact not_isUnit_zero
  have hrho :
      1 < spectralRadius ℂ ((gadiIterMatrix M N (1 : ℝ) (1 : ℝ)).map (algebraMap ℝ ℂ)) := by
    have hle : (‖(11 / 10 : ℂ)‖₊ : ℝ≥0∞) ≤
        spectralRadius ℂ ((gadiIterMatrix M N (1 : ℝ) (1 : ℝ)).map (algebraMap ℝ ℂ)) := by
      rw [spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ _) ↦ (‖k‖₊ : ℝ≥0∞)) (11 / 10 : ℂ) hspec
    have hlt : (1 : ℝ≥0∞) < (‖(11 / 10 : ℂ)‖₊ : ℝ≥0∞) := by
      have hnn : (1 : ℝ) < ‖(11 / 10 : ℂ)‖ := by norm_num
      exact_mod_cast hnn
    exact hlt.trans_le hle
  have hdiv :
      ¬ Tendsto (fun k : ℕ ↦ (gadiStep M N (1 : ℝ) (1 : ℝ) 0)^[k] (fun _ ↦ 1))
        atTop (nhds 0) := by
    intro htend
    have herr : ∀ k : ℕ,
        (gadiStep M N (1 : ℝ) (1 : ℝ) 0)^[k] (fun _ ↦ 1) =
          ((11 / 10 : ℝ) ^ k) • (fun _ : Fin 2 ↦ (1 : ℝ)) := fun k ↦ by
      have hsub := gadiStep_iterate_sub (ω := 1) hsum isUnit_one hH_unit hS_unit 0 (fun _ ↦ 1) k
      rw [mulVec_zero, sub_zero, sub_zero, hT_eq, smul_one_pow, smul_mulVec, one_mulVec] at hsub
      exact hsub
    have hcoord : Tendsto (fun k : ℕ ↦ (11 / 10 : ℝ) ^ k) atTop (nhds 0) := by
      have ht0 := ((continuous_apply (0 : Fin 2)).tendsto (0 : Fin 2 → ℝ)).comp htend
      simpa [Function.comp_def, herr] using ht0
    have hlt1 := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp hcoord
    norm_num at hlt1
  exact ⟨A, M, N, 1, 1, one_pos, zero_le_one, one_lt_two, hsum, isUnit_one, hH_unit, hS_unit,
    hT_eq, hrho, hdiv⟩

end Note1Counterexamples

end Papers.arxiv_2501_04229

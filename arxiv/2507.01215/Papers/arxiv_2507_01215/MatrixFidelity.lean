module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert L. Kosut, Daniel A. Lidar, Herschel
   Rabitz, "A Fundamental Bound for Robust Quantum Gate Control", arXiv:2507.01215 (v2),
   https://arxiv.org/abs/2507.01215. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Fidelity
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Frobenius Norms, Pure-State Density Matrices, and Uhlmann Fidelity

Foundational matrix-norm interfaces (`frobeniusNorm` alongside the induced `ℓ²` operator norm) and
pure-state / Stinespring reductions of Uhlmann fidelity on canonical `Mathlib`, `TauCeti`, and
`PaperLib` complex matrix and unit-sphere carriers.

## Main declarations

* `Papers.arxiv_2507_01215.frobeniusNorm`: canonical Frobenius norm on complex matrices via
  `Matrix.frobeniusSeminormedAddCommGroup`, paired with its trace, unitary-invariance,
  submultiplicativity, Kronecker, and operator-norm comparison API.
* `Papers.arxiv_2507_01215.pureStateDensity`, `Papers.arxiv_2507_01215.uhlmannFidelity`:
  rank-one pure-state density matrices `|ψ⟩⟨ψ|` on `Metric.sphere (0 : EuclideanSpace ℂ n) 1` and
  Uhlmann fidelity `Tr √(√ρ σ √ρ)` with pure-state and Stinespring reductions
  (`uhlmannFidelity_pure_right`, `uhlmannFidelity_pure_pure`,
  `isDensityMatrix_partialTraceRight_conj`).

## Source correspondence

Corresponds to `arXiv:2507.01215v2` (`final.tex`):
* Section 1.2 & Section 3.1: matrix norms (`‖·‖`, `‖·‖_F`, `‖·‖_*`) and
  Uhlmann state fidelity `\label{eq:Uhl fid}` together with its pure-state and CPTP partial-trace
  reductions.

## Formalization notes

None in this module (see `Papers/arxiv_2507_01215/README.md` for equation notes).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_01215

open Matrix Metric Set Complex
open scoped ComplexOrder InnerProductSpace Kronecker MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. Frobenius norm interface alongside the induced `ℓ²` operator norm -/

section Norms

/-- Canonical Frobenius norm `‖A‖_F = √(Tr(Aᴴ A))` on `m × n` complex matrices, delegating directly
to `Matrix.frobeniusSeminormedAddCommGroup` while keeping `Matrix.Norms.L2Operator` active as the
default `‖·‖` operator norm. -/
def frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  @norm (Matrix m n ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A

theorem frobeniusNorm_def {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNorm A = @norm (Matrix m n ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A := by
  rfl

@[simp]
theorem frobeniusNorm_zero {m n : Type*} [Fintype m] [Fintype n] :
    frobeniusNorm (0 : Matrix m n ℂ) = 0 := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℂ)
  exact norm_zero

@[simp]
theorem frobeniusNorm_neg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNorm (-A) = frobeniusNorm A := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℂ)
  exact norm_neg A

/-- The Frobenius norm of any complex matrix is nonnegative. -/
theorem frobeniusNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    0 ≤ frobeniusNorm A := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℂ)
  exact norm_nonneg A

@[simp]
theorem frobeniusNorm_eq_zero_iff {m n : Type*} [Fintype m] [Fintype n] {A : Matrix m n ℂ} :
    frobeniusNorm A = 0 ↔ A = 0 := by
  let _ := Matrix.frobeniusNormedAddCommGroup (m := m) (n := n) (α := ℂ)
  exact norm_eq_zero

/-- Triangle inequality for `frobeniusNorm` on complex matrices. -/
theorem frobeniusNorm_add_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobeniusNorm (A + B) ≤ frobeniusNorm A + frobeniusNorm B := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℂ)
  exact norm_add_le A B

/-- Symmetry `frobeniusNorm (A - B) = frobeniusNorm (B - A)` of Frobenius distance. -/
theorem frobeniusNorm_sub_comm {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℂ) :
    frobeniusNorm (A - B) = frobeniusNorm (B - A) := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℂ)
  exact norm_sub_rev A B

@[simp]
theorem frobeniusNorm_smul {m n : Type*} [Fintype m] [Fintype n] (c : ℂ) (A : Matrix m n ℂ) :
    frobeniusNorm (c • A) = ‖c‖ * frobeniusNorm A := by
  let _ := Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := ℂ)
  let _ := Matrix.frobeniusNormedSpace (R := ℂ) (m := m) (n := n) (α := ℂ)
  exact norm_smul c A

@[simp]
theorem frobeniusNorm_conjTranspose {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNorm Aᴴ = frobeniusNorm A :=
  Matrix.frobenius_norm_conjTranspose A

/-- The squared Frobenius norm equals `∑ i, ∑ j, ‖A i j‖ ^ 2`. -/
theorem frobeniusNorm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNorm A ^ 2 = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  simpa [frobeniusNorm_def, Complex.normSq_eq_norm_sq] using
    Matrix.frobenius_norm_sq_eq_sum_normSq A

/-- The squared Frobenius norm equals `Re Tr(Aᴴ A)`. -/
theorem frobeniusNorm_sq_eq_re_trace {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    frobeniusNorm A ^ 2 = (Aᴴ * A).trace.re := by
  rw [frobeniusNorm_sq_eq_sum_sq]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, Finset.sum_comm (γ := m)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Left multiplication by `A` is bounded in Frobenius norm by `‖A‖ * frobeniusNorm B`. -/
theorem frobeniusNorm_mul_le_opNorm_mul {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq p] (A : Matrix m p ℂ) (B : Matrix p n ℂ) :
    frobeniusNorm (A * B) ≤ ‖A‖ * frobeniusNorm B := by
  have hsq : frobeniusNorm (A * B) ^ 2 ≤ (‖A‖ * frobeniusNorm B) ^ 2 := by
    rw [frobeniusNorm_sq_eq_sum_sq, Finset.sum_comm]
    calc
      ∑ j : n, ∑ i : m, ‖(A * B) i j‖ ^ 2
          = ∑ j : n, ‖(EuclideanSpace.equiv m ℂ).symm (A *ᵥ fun k ↦ B k j)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [EuclideanSpace.norm_sq_eq]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : n, (‖A‖ * ‖(WithLp.toLp 2 fun k ↦ B k j : EuclideanSpace ℂ p)‖) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            exact pow_le_pow_left₀ (norm_nonneg _)
              (A.l2_opNorm_mulVec (WithLp.toLp 2 fun k ↦ B k j)) 2
      _ = ‖A‖ ^ 2 * ∑ j : n, ∑ k : p, ‖B k j‖ ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
      _ = (‖A‖ * frobeniusNorm B) ^ 2 := by
            rw [Finset.sum_comm, ← frobeniusNorm_sq_eq_sum_sq, mul_pow]
  exact (sq_le_sq₀ (frobeniusNorm_nonneg _)
    (mul_nonneg (norm_nonneg A) (frobeniusNorm_nonneg B))).mp hsq

/-- Right multiplication by `B` is bounded in Frobenius norm by `frobeniusNorm A * ‖B‖`. -/
theorem frobeniusNorm_mul_le_mul_opNorm {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (A : Matrix m p ℂ) (B : Matrix p n ℂ) :
    frobeniusNorm (A * B) ≤ frobeniusNorm A * ‖B‖ := by
  classical
  rw [← frobeniusNorm_conjTranspose (A * B), conjTranspose_mul]
  calc
    frobeniusNorm (Bᴴ * Aᴴ) ≤ ‖Bᴴ‖ * frobeniusNorm Aᴴ :=
      frobeniusNorm_mul_le_opNorm_mul Bᴴ Aᴴ
    _ = frobeniusNorm A * ‖B‖ := by
      rw [l2_opNorm_conjTranspose, frobeniusNorm_conjTranspose, mul_comm]

/-- The Frobenius norm of the identity matrix on `n` is `√(card n)`. -/
@[simp]
theorem frobeniusNorm_one {n : Type*} [Fintype n] [DecidableEq n] :
    frobeniusNorm (1 : Matrix n n ℂ) = Real.sqrt (Fintype.card n) := by
  have hsq : frobeniusNorm (1 : Matrix n n ℂ) ^ 2 = (Fintype.card n : ℝ) := by
    rw [frobeniusNorm_sq_eq_re_trace]
    simp
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg _), hsq]

/-- Standard inequality `‖A‖_F ≤ √(card n) ‖A‖` relating Frobenius and induced `2`-norms. -/
theorem frobeniusNorm_le_sqrt_card_mul_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) :
    frobeniusNorm A ≤ Real.sqrt (Fintype.card n) * ‖A‖ := by
  simpa [mul_comm] using frobeniusNorm_mul_le_opNorm_mul A (1 : Matrix n n ℂ)

/-- The induced `2`-norm is bounded by the Frobenius norm: `‖A‖ ≤ frobeniusNorm A`. -/
theorem l2_opNorm_le_frobeniusNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) :
    ‖A‖ ≤ frobeniusNorm A := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobeniusNorm_nonneg A) fun x ↦ ?_
  set T := (toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans LinearMap.toContinuousLinearMap A
  have hsq : ‖T x‖ ^ 2 ≤ (frobeniusNorm A * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, frobeniusNorm_sq_eq_sum_sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    let row_i : EuclideanSpace ℂ n := WithLp.toLp 2 fun k ↦ star (A i k)
    have hinner : T x i = ⟪row_i, x⟫_ℂ := by
      simp only [LinearEquiv.trans_apply, LinearMap.coe_toContinuousLinearMap', ofLp_toLpLin,
        toLin'_apply, mulVec, dotProduct, RCLike.star_def, PiLp.inner_apply, RCLike.inner_apply,
        RingHomCompTriple.comp_apply, RingHom.id_apply, T, row_i]
      exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have hcs : ‖T x i‖ ≤ ‖row_i‖ * ‖x‖ := by
      rw [hinner]
      exact norm_inner_le_norm row_i x
    have hrow_sq : ‖row_i‖ ^ 2 = ∑ k : n, ‖A i k‖ ^ 2 := by
      simp [row_i, EuclideanSpace.norm_sq_eq]
    calc
      ‖(T x).ofLp i‖ ^ 2 ≤ (‖row_i‖ * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hcs 2
      _ = (∑ k : n, ‖A i k‖ ^ 2) * ‖x‖ ^ 2 := by
        rw [mul_pow, hrow_sq]
  exact (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (frobeniusNorm_nonneg A) (norm_nonneg x))).mp hsq

/-- Submultiplicativity of the Frobenius norm on complex matrices. -/
theorem frobeniusNorm_mul_le {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (A : Matrix m p ℂ) (B : Matrix p n ℂ) :
    frobeniusNorm (A * B) ≤ frobeniusNorm A * frobeniusNorm B := by
  classical
  exact (frobeniusNorm_mul_le_opNorm_mul A B).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_le_frobeniusNorm A) (frobeniusNorm_nonneg B))

/-- Left multiplication by a unitary matrix preserves the Frobenius norm. -/
@[simp]
theorem frobeniusNorm_unitary_mul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (A : Matrix m n ℂ) :
    frobeniusNorm (U * A) = frobeniusNorm A := by
  have hsq : frobeniusNorm (U * A) ^ 2 = frobeniusNorm A ^ 2 := by
    rw [frobeniusNorm_sq_eq_re_trace, frobeniusNorm_sq_eq_re_trace, conjTranspose_mul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A,
      show Uᴴ * U = 1 from by simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff'.mp hU),
      Matrix.one_mul]
  rw [← Real.sqrt_sq (frobeniusNorm_nonneg (U * A)), ← Real.sqrt_sq (frobeniusNorm_nonneg A), hsq]

/-- Right multiplication by a unitary matrix preserves the Frobenius norm. -/
@[simp]
theorem frobeniusNorm_mul_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    frobeniusNorm (A * U) = frobeniusNorm A := by
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hU
  rw [← frobeniusNorm_conjTranspose (A * U), conjTranspose_mul,
    frobeniusNorm_unitary_mul hUstar, frobeniusNorm_conjTranspose]

/-- Left multiplication by a unitary matrix preserves the induced `2`-norm. -/
@[scoped simp]
theorem l2_opNorm_unitary_mul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (A : Matrix m n ℂ) :
    ‖U * A‖ = ‖A‖ := by
  have hsq : ‖U * A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [sq, sq, ← l2_opNorm_conjTranspose_mul_self, ← l2_opNorm_conjTranspose_mul_self,
      conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U A,
      show Uᴴ * U = 1 from by simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff'.mp hU),
      Matrix.one_mul]
  rw [← Real.sqrt_sq (norm_nonneg (U * A)), ← Real.sqrt_sq (norm_nonneg A), hsq]

/-- Right multiplication by a unitary matrix preserves the induced `2`-norm. -/
@[scoped simp]
theorem l2_opNorm_mul_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℂ) {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    ‖A * U‖ = ‖A‖ := by
  classical
  have hUstar : Uᴴ ∈ Matrix.unitaryGroup n ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hU
  rw [← l2_opNorm_conjTranspose (A * U), conjTranspose_mul,
    l2_opNorm_unitary_mul hUstar, l2_opNorm_conjTranspose]

/-- Every unitary matrix on a nonempty index set has induced `2`-norm equal to `1`. -/
@[scoped simp]
theorem l2_opNorm_of_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    ‖U‖ = 1 := by
  simpa using l2_opNorm_unitary_mul hU (1 : Matrix n n ℂ)

/-- Submultiplicativity of the induced `2`-norm under Kronecker products:
`‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖`. -/
theorem l2_opNorm_kronecker_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    ‖A ⊗ₖ B‖ ≤ ‖A‖ * ‖B‖ := by
  have h1 : ‖A ⊗ₖ (1 : Matrix n n ℂ)‖ ≤ ‖A‖ := by
    rw [← l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
    have hsq : ‖toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix n n ℂ)) x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type_right]
      calc
        ∑ k : n, ∑ i : m, ‖(toEuclideanCLM (𝕜 := ℂ) (A ⊗ₖ (1 : Matrix n n ℂ)) x).ofLp (i, k)‖ ^ 2
            = ∑ k : n, ‖(EuclideanSpace.equiv m ℂ).symm (A *ᵥ fun j ↦ x.ofLp (j, k))‖ ^ 2 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              congr 2
              simp [Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Matrix.one_apply]
        _ ≤ ∑ k : n, (‖A‖ * ‖(WithLp.toLp 2 fun j ↦ x.ofLp (j, k) : EuclideanSpace ℂ m)‖) ^ 2 := by
              refine Finset.sum_le_sum fun k _ ↦
                pow_le_pow_left₀ (norm_nonneg _)
                  (A.l2_opNorm_mulVec (WithLp.toLp 2 fun j ↦ x.ofLp (j, k))) 2
        _ = (‖A‖ * ‖x‖) ^ 2 := by
              simp_rw [mul_pow, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
              rw [Fintype.sum_prod_type_right]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp hsq
  have h2 : ‖(1 : Matrix m m ℂ) ⊗ₖ B‖ ≤ ‖B‖ := by
    rw [← l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ ?_
    have hsq : ‖toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix m m ℂ) ⊗ₖ B) x‖ ^ 2 ≤ (‖B‖ * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      calc
        ∑ i : m, ∑ k : n, ‖(toEuclideanCLM (𝕜 := ℂ) ((1 : Matrix m m ℂ) ⊗ₖ B) x).ofLp (i, k)‖ ^ 2
            = ∑ i : m, ‖(EuclideanSpace.equiv n ℂ).symm (B *ᵥ fun l ↦ x.ofLp (i, l))‖ ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [EuclideanSpace.norm_sq_eq]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              congr 2
              simp [Fintype.sum_prod_type, Matrix.mulVec, dotProduct, Matrix.one_apply]
        _ ≤ ∑ i : m, (‖B‖ * ‖(WithLp.toLp 2 fun l ↦ x.ofLp (i, l) : EuclideanSpace ℂ n)‖) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦
                pow_le_pow_left₀ (norm_nonneg _)
                  (B.l2_opNorm_mulVec (WithLp.toLp 2 fun l ↦ x.ofLp (i, l))) 2
        _ = (‖B‖ * ‖x‖) ^ 2 := by
              simp_rw [mul_pow, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
              rw [Fintype.sum_prod_type]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg B) (norm_nonneg x))).mp hsq
  have hfac : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ B) := by
    rw [← mul_kronecker_mul, mul_one, one_mul]
  rw [hfac]
  exact (l2_opNorm_mul _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _))

/-- The Kronecker product of two unitary matrices is unitary. -/
theorem kronecker_mem_unitaryGroup {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] {U : Matrix m m ℂ} {V : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup m ℂ) (hV : V ∈ Matrix.unitaryGroup n ℂ) :
    U ⊗ₖ V ∈ Matrix.unitaryGroup (m × n) ℂ := by
  rw [mem_unitaryGroup_iff] at hU hV ⊢
  simp only [star_eq_conjTranspose] at hU hV ⊢
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, hU, hV, one_kronecker_one]

end Norms

/-! ### 2. Pure states, density matrices, and Uhlmann fidelity -/

section PureStatesAndUhlmann

/-- The rank-one density matrix `|ψ⟩⟨ψ|` of a normalized pure state `ψ` on `EuclideanSpace ℂ n`. -/
def pureStateDensity {n : Type*} [Fintype n]
    (ψ : sphere (0 : EuclideanSpace ℂ n) 1) : Matrix n n ℂ :=
  Matrix.vecMulVec (ψ : EuclideanSpace ℂ n).ofLp (star (ψ : EuclideanSpace ℂ n).ofLp)

theorem pureStateDensity_def {n : Type*} [Fintype n]
    (ψ : sphere (0 : EuclideanSpace ℂ n) 1) :
    pureStateDensity ψ =
      Matrix.vecMulVec (ψ : EuclideanSpace ℂ n).ofLp (star (ψ : EuclideanSpace ℂ n).ofLp) := by
  rfl

@[simp]
theorem pureStateDensity_apply {n : Type*} [Fintype n]
    (ψ : sphere (0 : EuclideanSpace ℂ n) 1) (i j : n) :
    pureStateDensity ψ i j =
      (ψ : EuclideanSpace ℂ n).ofLp i * star ((ψ : EuclideanSpace ℂ n).ofLp j) := by
  rfl

/-- Every pure-state projector `|ψ⟩⟨ψ|` of a unit vector `ψ` is a density matrix (`ρ ≥ 0` and
`Tr ρ = 1`). -/
theorem isDensityMatrix_pureStateDensity {n : Type*} [Fintype n]
    (ψ : sphere (0 : EuclideanSpace ℂ n) 1) :
    (pureStateDensity ψ).IsDensityMatrix := by
  rw [Matrix.isDensityMatrix_iff]
  refine ⟨?_, ?_⟩
  · have hfac : pureStateDensity ψ =
        Matrix.replicateCol (Fin 1) (ψ : EuclideanSpace ℂ n).ofLp *
          (Matrix.replicateCol (Fin 1) (ψ : EuclideanSpace ℂ n).ofLp)ᴴ := by
      ext i j
      simp [pureStateDensity_apply, Matrix.mul_apply]
    rw [hfac]
    exact Matrix.posSemidef_self_mul_conjTranspose _
  · have hnorm : ‖(ψ : EuclideanSpace ℂ n)‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp ψ.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    apply Complex.ext
    · simp only [Matrix.trace, Matrix.diag_apply, pureStateDensity_apply, Complex.re_sum, star_def,
        Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, Complex.one_re]
      exact hnorm
    · simp [Matrix.trace, Matrix.diag_apply, pureStateDensity_apply, Complex.mul_conj]

/-- Trace against a pure-state projector recovers the inner product expectation `⟨ψ, A ψ⟩`. -/
theorem trace_mul_pureStateDensity {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (ψ : sphere (0 : EuclideanSpace ℂ n) 1) :
    (A * pureStateDensity ψ).trace =
      ⟪(ψ : EuclideanSpace ℂ n), A.toEuclideanLin (ψ : EuclideanSpace ℂ n)⟫_ℂ := by
  have hlin : (A.toEuclideanLin (ψ : EuclideanSpace ℂ n)).ofLp =
      A *ᵥ (ψ : EuclideanSpace ℂ n).ofLp := rfl
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureStateDensity_apply,
    PiLp.inner_apply, RCLike.inner_apply, hlin, Matrix.mulVec, dotProduct, Finset.sum_mul,
    star_def]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Uhlmann fidelity `𝓕(ρ, σ) = ‖√ρ √σ‖₁ = Re Tr √(√ρ σ √ρ)` between `n × n` complex matrices,
defined via the canonical `Matrix.rootFidelity`. -/
abbrev uhlmannFidelity {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) : ℝ :=
  Matrix.rootFidelity ρ σ

theorem uhlmannFidelity_def {n : Type*} [Fintype n] [DecidableEq n] (ρ σ : Matrix n n ℂ) :
    uhlmannFidelity ρ σ = Matrix.rootFidelity ρ σ :=
  rfl

/-- For positive semidefinite `σ`, Uhlmann fidelity equals `Re Tr √(√ρ σ √ρ)`. -/
theorem uhlmannFidelity_eq_re_trace_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {ρ σ : Matrix n n ℂ} (hσ : σ.PosSemidef) :
    uhlmannFidelity ρ σ = (CFC.sqrt (CFC.sqrt ρ * σ * CFC.sqrt ρ)).trace.re :=
  hσ.rootFidelity_eq_re_trace_sqrt

/-- When the second state is a pure state `|ψ⟩⟨ψ|` and `ρ` is positive semidefinite, Uhlmann
fidelity reduces to `√(Re ⟨ψ, ρ ψ⟩)`. -/
theorem uhlmannFidelity_pure_right {n : Type*} [Fintype n] [DecidableEq n] {ρ : Matrix n n ℂ}
    (hρ : ρ.PosSemidef) (ψ : sphere (0 : EuclideanSpace ℂ n) 1) :
    uhlmannFidelity ρ (pureStateDensity ψ) =
      Real.sqrt (⟪(ψ : EuclideanSpace ℂ n), ρ.toEuclideanLin (ψ : EuclideanSpace ℂ n)⟫_ℂ).re := by
  rw [uhlmannFidelity_eq_re_trace_sqrt (isDensityMatrix_pureStateDensity ψ).posSemidef]
  set w : EuclideanSpace ℂ n := (CFC.sqrt ρ).toEuclideanLin (ψ : EuclideanSpace ℂ n)
  set r : ℝ := ‖w‖
  set P : Matrix n n ℂ := CFC.sqrt ρ * pureStateDensity ψ * CFC.sqrt ρ
  have hsqrtH : (CFC.sqrt ρ).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hP_eq : P = Matrix.vecMulVec w.ofLp (star w.ofLp) := by
    ext i j
    have hwi : w.ofLp i = ∑ l : n, CFC.sqrt ρ i l * (ψ : EuclideanSpace ℂ n).ofLp l := by
      simp [w, Matrix.mulVec, dotProduct]
    have hwj : star (w.ofLp j) =
        ∑ k : n, star ((ψ : EuclideanSpace ℂ n).ofLp k) * CFC.sqrt ρ k j := by
      have h1 : w.ofLp j = ∑ k : n, CFC.sqrt ρ j k * (ψ : EuclideanSpace ℂ n).ofLp k := by
        simp [w, Matrix.mulVec, dotProduct]
      rw [h1, star_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_mul', mul_comm]
      have hkj : star (CFC.sqrt ρ j k) = CFC.sqrt ρ k j := by
        simpa using congr_fun₂ hsqrtH.eq k j
      rw [hkj]
    simp only [P, pureStateDensity_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      hwi, hwj, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hP_psd : P.PosSemidef := by
    simpa [P, hsqrtH.eq] using
      (isDensityMatrix_pureStateDensity ψ).posSemidef.conjTranspose_mul_mul_same (CFC.sqrt ρ)
  have hP_tr : P.trace = (r ^ 2 : ℂ) := by
    rw [hP_eq]
    have hsum : ∑ x : n, ‖w.ofLp x‖ ^ 2 = r ^ 2 := (EuclideanSpace.norm_sq_eq w).symm
    apply Complex.ext
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Complex.re_sum, star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hsum]
      norm_cast
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        Complex.im_sum, star_def, Complex.mul_conj, Complex.ofReal_im, Finset.sum_const_zero]
      norm_cast
  have hP_sq : P * P = (r ^ 2 : ℂ) • P := by
    rw [hP_eq]
    have hsum : (∑ k : n, star (w.ofLp k) * w.ofLp k) = (r ^ 2 : ℂ) := by
      have hnorm : ∑ k : n, ‖w.ofLp k‖ ^ 2 = r ^ 2 := (EuclideanSpace.norm_sq_eq w).symm
      apply Complex.ext
      · simp only [Complex.re_sum, star_def, mul_comm (_ : ℂ), Complex.mul_conj,
          Complex.ofReal_re, Complex.normSq_eq_norm_sq, hnorm]
        norm_cast
      · simp only [Complex.im_sum, star_def, mul_comm (_ : ℂ), Complex.mul_conj,
          Complex.ofReal_im, Finset.sum_const_zero]
        norm_cast
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
      smul_eq_mul]
    calc
      ∑ k : n, w.ofLp i * star (w.ofLp k) * (w.ofLp k * star (w.ofLp j))
          = (∑ k : n, star (w.ofLp k) * w.ofLp k) * (w.ofLp i * star (w.ofLp j)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = (r ^ 2 : ℂ) * (w.ofLp i * star (w.ofLp j)) := by rw [hsum]
  have hr_sq : r ^ 2 =
      (⟪(ψ : EuclideanSpace ℂ n), ρ.toEuclideanLin (ψ : EuclideanSpace ℂ n)⟫_ℂ).re := by
    have hw_inner : ⟪w, w⟫_ℂ =
        ⟪(ψ : EuclideanSpace ℂ n), ρ.toEuclideanLin (ψ : EuclideanSpace ℂ n)⟫_ℂ := by
      have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin (CFC.sqrt ρ) (1 : Matrix n n ℂ)
        (ψ : EuclideanSpace ℂ n)
      have h1id : (1 : Matrix n n ℂ).toEuclideanLin w = w := by simp
      have hprod : (CFC.sqrt ρ)ᴴ * (1 : Matrix n n ℂ) * CFC.sqrt ρ = ρ := by
        rw [Matrix.mul_one, hsqrtH.eq, CFC.sqrt_mul_sqrt_self ρ hρ.nonneg]
      calc
        ⟪w, w⟫_ℂ = ⟪w, (1 : Matrix n n ℂ).toEuclideanLin w⟫_ℂ := by
          exact congr_arg (⟪w, ·⟫_ℂ) h1id.symm
        _ = ⟪(ψ : EuclideanSpace ℂ n),
              ((CFC.sqrt ρ)ᴴ * (1 : Matrix n n ℂ) * CFC.sqrt ρ).toEuclideanLin
                (ψ : EuclideanSpace ℂ n)⟫_ℂ := h1
        _ = ⟪(ψ : EuclideanSpace ℂ n), ρ.toEuclideanLin (ψ : EuclideanSpace ℂ n)⟫_ℂ := by
          rw [hprod]
    have hnorm_w : r ^ 2 = (⟪w, w⟫_ℂ).re := by
      simpa [r] using (norm_sq_eq_re_inner (𝕜 := ℂ) w)
    rw [hnorm_w, hw_inner]
  change (CFC.sqrt P).trace.re = _
  rcases eq_or_lt_of_le (show 0 ≤ r from norm_nonneg w) with hr0 | hrpos
  · have hw0 : w = 0 := norm_eq_zero.mp hr0.symm
    have hP0 : P = 0 := by simp [hP_eq, hw0]
    rw [hP0, CFC.sqrt_zero, Matrix.trace_zero, Complex.zero_re, ← hr_sq, ← hr0]
    simp
  · set S : Matrix n n ℂ := ((r⁻¹ : ℝ) : ℂ) • P
    have hS_nonneg : 0 ≤ S := by
      rw [Matrix.nonneg_iff_posSemidef]
      simpa [S, Complex.real_smul] using hP_psd.smul (inv_nonneg.mpr hrpos.le)
    have hS_sq : S * S = P := by
      simp only [S, Matrix.smul_mul, Matrix.mul_smul, hP_sq, smul_smul]
      have hrc : ((r⁻¹ : ℝ) : ℂ) * (((r⁻¹ : ℝ) : ℂ) * (r ^ 2 : ℂ)) = 1 := by
        norm_cast
        field_simp [hrpos.ne']
      rw [hrc, one_smul]
    have hsqrtP : CFC.sqrt P = S :=
      (CFC.sqrt_eq_iff P S hP_psd.nonneg hS_nonneg).mpr hS_sq
    rw [hsqrtP, ← hr_sq, Real.sqrt_sq hrpos.le]
    simp only [S, Matrix.trace_smul, hP_tr, smul_eq_mul]
    have hrr : ((r⁻¹ : ℝ) : ℂ) * (r ^ 2 : ℂ) = (r : ℂ) := by
      norm_cast
      field_simp [hrpos.ne']
    rw [hrr, Complex.ofReal_re]

/-- Between two pure states `|φ⟩⟨φ|` and `|ψ⟩⟨ψ|`, Uhlmann fidelity reduces to `|⟨ψ, φ⟩|`. -/
theorem uhlmannFidelity_pure_pure {n : Type*} [Fintype n] [DecidableEq n]
    (φ ψ : sphere (0 : EuclideanSpace ℂ n) 1) :
    uhlmannFidelity (pureStateDensity φ) (pureStateDensity ψ) =
      ‖⟪(ψ : EuclideanSpace ℂ n), (φ : EuclideanSpace ℂ n)⟫_ℂ‖ := by
  have hφ : ∑ i : n, ‖(φ : EuclideanSpace ℂ n).ofLp i‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, mem_sphere_zero_iff_norm.mp φ.2, one_pow]
  have hψ : ∑ i : n, ‖(ψ : EuclideanSpace ℂ n).ofLp i‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq, mem_sphere_zero_iff_norm.mp ψ.2, one_pow]
  rw [uhlmannFidelity_def, pureStateDensity_def, pureStateDensity_def,
    Matrix.rootFidelity_vecMulVec hφ hψ]
  have hdot : star (φ : EuclideanSpace ℂ n).ofLp ⬝ᵥ (ψ : EuclideanSpace ℂ n).ofLp =
      star ⟪(ψ : EuclideanSpace ℂ n), (φ : EuclideanSpace ℂ n)⟫_ℂ := by
    simp [dotProduct, PiLp.inner_apply, RCLike.inner_apply, RCLike.star_def]
  rw [hdot, norm_star]

/-- Stinespring reduced system evolution `ρ_in ↦ Tr_B(U (ρ_in ⊗ |ψ_B⟩⟨ψ_B|) Uᴴ)` for a decoupled
initial bath state `ψ_B` preserves density matrices (`PosSemidef` and unit trace). -/
theorem isDensityMatrix_partialTraceRight_conj {nS nB : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nS] [DecidableEq nB] {U : Matrix (nS × nB) (nS × nB) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (nS × nB) ℂ) {ρ_in : Matrix nS nS ℂ}
    (hρ : ρ_in.IsDensityMatrix) (ψB : sphere (0 : EuclideanSpace ℂ nB) 1) :
    ((U * (ρ_in ⊗ₖ pureStateDensity ψB) * Uᴴ).partialTraceRight).IsDensityMatrix := by
  have hB : (pureStateDensity ψB).IsDensityMatrix := isDensityMatrix_pureStateDensity ψB
  have hprod : (ρ_in ⊗ₖ pureStateDensity ψB).IsDensityMatrix := by
    rw [Matrix.isDensityMatrix_iff] at hρ hB ⊢
    exact ⟨hρ.1.kronecker hB.1, by rw [Matrix.trace_kronecker, hρ.2, hB.2, mul_one]⟩
  have hUU : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using (mem_unitaryGroup_iff'.mp hU)
  have hconj : (U * (ρ_in ⊗ₖ pureStateDensity ψB) * Uᴴ).IsDensityMatrix :=
    hprod.conj_of_conjTranspose_mul_self hUU
  rw [Matrix.isDensityMatrix_iff] at hconj ⊢
  exact ⟨hconj.1.partialTraceRight, by rw [Matrix.trace_partialTraceRight, hconj.2]⟩

end PureStatesAndUhlmann

end Papers.arxiv_2507_01215

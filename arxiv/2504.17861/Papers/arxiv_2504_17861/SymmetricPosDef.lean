module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malihe Nobakht Kooshkghazi, Salman
   Ahmadi-Asl, Hamidreza Afshin, "Efficient iterative techniques for solving tensor problems
   with the T-product", arXiv:2504.17861v1, https://arxiv.org/abs/2504.17861. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2504_17861.TensorStructures
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# T-Symmetric Positive Definite Tensor Equations and Conjugate Gradient Iteration

Section 3 of *Efficient iterative techniques for solving tensor problems with the T-product*
(`arXiv:2504.17861v1`), formalizing the first-frontal-slice trace objective and right-hand
directional derivative on third-order tensors, the quadratic variational characterization of
`C ⋆ X = D` for T-symmetric positive definite `C`, the tensor conjugate gradient algorithm
(Algorithm 2) with exact 1D line-search minimization and descent properties, the Hestenes–Stiefel
orthogonality invariants, finite-step exact convergence in at most `n * l * n₃` iterations, and
multi-slice non-diagonal T-SPD benchmarks under standard Lean axioms.

## Main declarations

- **First-slice objective and directional derivative**: `firstSliceObj`, `tDirectionalDeriv`,
  `hasDerivWithinAt_firstSliceObj_iff_tendsto`, `tDirectionalDeriv_eq_of_hasDerivWithinAt`,
  `tDirectionalDeriv_eq_of_tendsto`.
- **Quadratic variational functional and directional derivative**: `spdQuadMap`,
  `spdQuadMap_add_smul`, `tendsto_slope_spdQuadMap`,
  `tDirectionalDeriv_spdQuadMap_of_isTSymmetric`, `tDirectionalDeriv_spdQuadMap`,
  `tProd_eq_iff_isMin_spdQuadMap`, `firstSliceObj_spdQuadMap_lt_of_ne`.
- **Tensor conjugate gradient iteration and invariants**: `Algo1State`, `algo1StepSize`,
  `algo1ConjCoeff`, `algo1Init`, `algo1Step`, `algo1Iter`, `algo1Iter_R_eq`, `algo1Iter_R_succ`,
  `algo1StepSize_isMin_spdQuadMap`, `algo1Iter_firstSliceTrace_P_R`,
  `tDirectionalDeriv_spdQuadMap_algo1Iter`, `algo1Iter_X_succ_eq_norm_sq`.
- **Orthogonality, finite-step convergence, counterexample, and benchmark**:
  `algo1Iter_isPairwiseOrthogonal`, `algo1Iter_isFiniteOrthogonal_of_R_ne_zero`,
  `algo1Iter_converges_at_most_dim`, `errata_thm34_counterexample`, `benchmark_spd_2x2x3`.

## Source correspondence

- `Revised-Final.tex`:
  - Section 3, Definition 3.1 (lines 312–317): `firstSliceObj`,
    `tDirectionalDeriv`, `hasDerivWithinAt_firstSliceObj_iff_tendsto`,
    `tDirectionalDeriv_eq_of_hasDerivWithinAt`, `tDirectionalDeriv_eq_of_tendsto`.
  - Section 3, Lemma 3.2 (lines 318–343): `spdQuadMap`, `spdQuadMap_add_smul`,
    `tendsto_slope_spdQuadMap`, `tDirectionalDeriv_spdQuadMap_of_isTSymmetric`,
    `tDirectionalDeriv_spdQuadMap`, `tDirectionalDeriv_spdQuadMap_eq_frontalSlice_zero_trace`.
  - Section 3, Lemma 3.3 (Eq. (3.1), lines 344–384):
    `spdQuadMap_sub_of_tProd_eq`, `firstSliceObj_spdQuadMap_sub_of_tProd_eq`,
    `tProd_eq_iff_isMin_spdQuadMap`, `tProd_eq_iff_isMin_spdQuadMap_frontalSlice_zero`,
    `firstSliceObj_spdQuadMap_lt_of_ne`.
  - Section 3, Algorithm 2 (lines 438–459 & 509–515): `Algo1State`,
    `algo1StepSize`, `algo1ConjCoeff`, `algo1Init`, `algo1Step`, `algo1Iter`,
    `algo1StepSize_isMin_spdQuadMap`, `tDirectionalDeriv_spdQuadMap_algo1Iter`,
    `algo1Iter_X_succ_eq_norm_sq`.
  - Section 3, Theorem 3.4 & Eq. (3.3) (lines 460–508):
    `algo1Iter_P_mem_span_R`, `algo1Iter_firstSliceTrace_P_R`,
    `algo1Iter_isPairwiseOrthogonal`, `algo1Iter_isFiniteOrthogonal_of_R_ne_zero`,
    `algo1Iter_converges_at_most_dim`.

## Formalization Notes

- In `arXiv:2504.17861v1`, Theorem 3.4 (lines 460–462) indexes the sequences `{R_k}_{k=1}^∞` and
  `{P_k}_{k=1}^∞` over all positive integers while Section 2, Definition 2.15 (lines 304–306)
  defines orthogonal and `C`-orthogonal tensor sequences to consist of nonzero tensors. Because
  `ℝ^{n × l × n₃}` has finite dimension `n * l * n₃`, no infinite sequence of nonzero pairwise
  orthogonal (or `C`-orthogonal) tensors exists (`errata_thm34_counterexample`), and for
  `X₁ = C⁻¹ ⋆ D` all residuals vanish from the initial step. The inductive proof in lines 463–508
  establishes unconditional pairwise orthogonality on `ℕ` (`algo1Iter_isPairwiseOrthogonal`) and
  nonzero orthogonality on every active prefix before termination
  (`algo1Iter_isFiniteOrthogonal_of_R_ne_zero`), which implies exact finite-step convergence in at
  most `n * l * n₃` steps (`algo1Iter_converges_at_most_dim`).
-/

public section

open scoped BigOperators Matrix Kronecker InnerProductSpace ComplexOrder Topology

namespace Papers.arxiv_2504_17861

/-! ### Section 3.1: First-slice scalar objective and right-hand directional derivative -/

/-- Scalar objective `F(X) = Tr((f(X))^{(1)})` evaluating the trace of the first frontal slice of a
tensor-valued map `f : ℝ^{n × l × n₃} → ℝ^{l × l × n₃}`. -/
def firstSliceObj {n l n₃ : ℕ}
    (f : Tensor3 ℝ n l n₃ → Tensor3 ℝ l l n₃) (X : Tensor3 ℝ n l n₃) : ℝ :=
  firstSliceTrace (f X)
/-- Unfolding equation for `firstSliceObj`. -/
theorem firstSliceObj_def {n l n₃ : ℕ}
    (f : Tensor3 ℝ n l n₃ → Tensor3 ℝ l l n₃) (X : Tensor3 ℝ n l n₃) :
    firstSliceObj f X = firstSliceTrace (f X) := by rfl
/-- For `n₃ ≠ 0`, `firstSliceObj f X` equals the matrix trace `(frontalSlice (f X) 0).trace`. -/
@[simp] theorem firstSliceObj_eq_frontalSlice_zero_trace {n l n₃ : ℕ} [NeZero n₃]
    (f : Tensor3 ℝ n l n₃ → Tensor3 ℝ l l n₃) (X : Tensor3 ℝ n l n₃) :
    firstSliceObj f X = (frontalSlice (f X) 0).trace := by
  rw [firstSliceObj_def, firstSliceTrace_eq_trace_zero]

/-- Right-hand directional derivative of `X ↦ firstSliceObj f X` at `X` along `P`, defined as the
right-hand derivative `derivWithin (fun t ↦ firstSliceObj f (X + t • P)) (Set.Ioi 0) 0`. -/
noncomputable def tDirectionalDeriv {n l n₃ : ℕ}
    (f : Tensor3 ℝ n l n₃ → Tensor3 ℝ l l n₃) (X P : Tensor3 ℝ n l n₃) : ℝ :=
  derivWithin (fun t : ℝ ↦ firstSliceObj f (X + t • P)) (Set.Ioi 0) 0
/-- Unfolding equation for `tDirectionalDeriv`. -/
theorem tDirectionalDeriv_def {n l n₃ : ℕ}
    (f : Tensor3 ℝ n l n₃ → Tensor3 ℝ l l n₃) (X P : Tensor3 ℝ n l n₃) :
    tDirectionalDeriv f X P =
      derivWithin (fun t : ℝ ↦ firstSliceObj f (X + t • P)) (Set.Ioi 0) 0 := by rfl

/-- Equivalence between `HasDerivWithinAt` on `(0, ∞)` at `0` and convergence of the right-hand
difference quotient `(firstSliceObj f (X + t • P) - firstSliceObj f X) / t` as `t → 0⁺`. -/
theorem hasDerivWithinAt_firstSliceObj_iff_tendsto {n l n₃ : ℕ}
    (f : Tensor3 ℝ n l n₃ → Tensor3 ℝ l l n₃) (X P : Tensor3 ℝ n l n₃) (d : ℝ) :
    HasDerivWithinAt (fun t : ℝ ↦ firstSliceObj f (X + t • P)) d (Set.Ioi 0) 0 ↔
      Filter.Tendsto
        (fun t : ℝ ↦ (firstSliceObj f (X + t • P) - firstSliceObj f X) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds d) := by
  have h0 : (0 : ℝ) ∉ Set.Ioi (0 : ℝ) := lt_irrefl 0
  rw [hasDerivWithinAt_iff_tendsto_slope' h0]
  have hslope :
      slope (fun t : ℝ ↦ firstSliceObj f (X + t • P)) 0 =
        fun t : ℝ ↦ (firstSliceObj f (X + t • P) - firstSliceObj f X) / t := by
    ext t
    rw [slope_def_field, sub_zero, zero_smul, add_zero]
  rw [hslope]

/-- Right-hand difference-quotient limit extracted from `HasDerivWithinAt` on `(0, ∞)` at `0`. -/
theorem tendsto_firstSliceObj_slope_of_hasDerivWithinAt {n l n₃ : ℕ}
    {f : Tensor3 ℝ n l n₃ → Tensor3 ℝ l l n₃} {X P : Tensor3 ℝ n l n₃} {d : ℝ}
    (h : HasDerivWithinAt (fun t : ℝ ↦ firstSliceObj f (X + t • P)) d (Set.Ioi 0) 0) :
    Filter.Tendsto
      (fun t : ℝ ↦ (firstSliceObj f (X + t • P) - firstSliceObj f X) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds d) :=
  (hasDerivWithinAt_firstSliceObj_iff_tendsto f X P d).mp h

/-- Evaluation of `tDirectionalDeriv f X P` from `HasDerivWithinAt` on `(0, ∞)` at `0` via unique
differentiability of `Set.Ioi (0 : ℝ)` at `0`. -/
theorem tDirectionalDeriv_eq_of_hasDerivWithinAt {n l n₃ : ℕ}
    {f : Tensor3 ℝ n l n₃ → Tensor3 ℝ l l n₃} {X P : Tensor3 ℝ n l n₃} {d : ℝ}
    (h : HasDerivWithinAt (fun t : ℝ ↦ firstSliceObj f (X + t • P)) d (Set.Ioi 0) 0) :
    tDirectionalDeriv f X P = d := by
  rw [tDirectionalDeriv_def]
  exact h.derivWithin (uniqueDiffWithinAt_Ioi (0 : ℝ))

/-- Evaluation of `tDirectionalDeriv f X P` directly from the right-hand difference-quotient limit
as `t → 0⁺`. -/
theorem tDirectionalDeriv_eq_of_tendsto {n l n₃ : ℕ}
    {f : Tensor3 ℝ n l n₃ → Tensor3 ℝ l l n₃} {X P : Tensor3 ℝ n l n₃} {d : ℝ}
    (h : Filter.Tendsto
      (fun t : ℝ ↦ (firstSliceObj f (X + t • P) - firstSliceObj f X) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds d)) :
    tDirectionalDeriv f X P = d :=
  tDirectionalDeriv_eq_of_hasDerivWithinAt
    ((hasDerivWithinAt_firstSliceObj_iff_tendsto f X P d).mpr h)

/-! ### Section 3.2: Quadratic tensor map and directional derivative formula -/

/-- Tensor-valued quadratic map `f(X) = (1/2) (Xᵀ ⋆ C) ⋆ X - Xᵀ ⋆ D` associated with the linear
tensor equation `C ⋆ X = D`. -/
noncomputable def spdQuadMap {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (D X : Tensor3 ℝ n l n₃) : Tensor3 ℝ l l n₃ :=
  (1 / 2 : ℝ) • tProd (tProd (tTranspose X) C) X - tProd (tTranspose X) D
/-- Unfolding equation for `spdQuadMap`. -/
theorem spdQuadMap_def {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (D X : Tensor3 ℝ n l n₃) :
    spdQuadMap C D X =
      (1 / 2 : ℝ) • tProd (tProd (tTranspose X) C) X - tProd (tTranspose X) D := by rfl

/-- Exact polynomial expansion of `spdQuadMap C D (X + t • P)` in powers of `t`. -/
theorem spdQuadMap_add_smul {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (D X P : Tensor3 ℝ n l n₃) (t : ℝ) :
    spdQuadMap C D (X + t • P) =
      spdQuadMap C D X +
        (t / 2) • (tProd (tProd (tTranspose X) C) P + tProd (tProd (tTranspose P) C) X) -
        t • tProd (tTranspose P) D +
        (t ^ 2 / 2) • tProd (tProd (tTranspose P) C) P := by
  rw [spdQuadMap_def, spdQuadMap_def, tTranspose_add, tTranspose_smul, add_tProd, smul_tProd,
    add_tProd, smul_tProd, add_tProd, smul_tProd, tProd_add, tProd_add, tProd_smul, tProd_smul,
    smul_add, smul_smul]
  ext i j k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Scalar quadratic expansion of `firstSliceObj (spdQuadMap C D) (X + t • P)` for T-symmetric
`C`. -/
theorem firstSliceObj_spdQuadMap_add_smul {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmetric C) (D X P : Tensor3 ℝ n l n₃) (t : ℝ) :
    firstSliceObj (spdQuadMap C D) (X + t • P) =
      firstSliceObj (spdQuadMap C D) X +
        t * firstSliceTrace (tProd (tTranspose (tProd C X - D)) P) +
        (t ^ 2 / 2) * firstSliceTrace (tProd (tProd (tTranspose P) C) P) := by
  have hCt : tTranspose C = C := isTSymmetric_iff.mp hC
  have hPD : firstSliceTrace (tProd (tTranspose P) D) =
      firstSliceTrace (tProd (tTranspose D) P) := by
    rw [← firstSliceTrace_tTranspose (tProd (tTranspose P) D), tTranspose_tProd,
      tTranspose_tTranspose]
  have hlin :
      firstSliceTrace (tProd (tTranspose (tProd C X - D)) P) =
        firstSliceTrace (tProd (tProd (tTranspose X) C) P) -
          firstSliceTrace (tProd (tTranspose P) D) := by
    rw [tTranspose_sub, tTranspose_tProd, hCt, sub_tProd, firstSliceTrace_sub, hPD]
  rw [firstSliceObj_def, firstSliceObj_def, spdQuadMap_add_smul, firstSliceTrace_add,
    firstSliceTrace_sub, firstSliceTrace_add, firstSliceTrace_smul, firstSliceTrace_add,
    firstSliceTrace_smul, firstSliceTrace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ← hC.firstSliceTrace_quad_comm X P, hlin]
  ring

/-- Two-sided derivative `HasDerivAt` of `t ↦ firstSliceObj (spdQuadMap C D) (X + t • P)` at any
`t : ℝ` for T-symmetric `C`. -/
theorem hasDerivAt_firstSliceObj_spdQuadMap {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmetric C) (D X P : Tensor3 ℝ n l n₃) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ firstSliceObj (spdQuadMap C D) (X + s • P))
      (firstSliceTrace (tProd (tTranspose (tProd C X - D)) P) +
        t * firstSliceTrace (tProd (tProd (tTranspose P) C) P)) t := by
  let a := firstSliceObj (spdQuadMap C D) X
  let b := firstSliceTrace (tProd (tTranspose (tProd C X - D)) P)
  let c := firstSliceTrace (tProd (tProd (tTranspose P) C) P)
  have hfun : (fun s : ℝ ↦ firstSliceObj (spdQuadMap C D) (X + s • P)) =
      fun s : ℝ ↦ a + s * b + s * s * (c / 2) := by
    ext s
    rw [firstSliceObj_spdQuadMap_add_smul hC D X P s]
    ring
  rw [hfun]
  have hd1 : HasDerivAt (fun s : ℝ ↦ a + s * b) (0 + 1 * b) t :=
    (hasDerivAt_const t a).add ((hasDerivAt_id t).mul_const b)
  have hd2 : HasDerivAt (fun s : ℝ ↦ s * s * (c / 2)) ((1 * t + t * 1) * (c / 2)) t :=
    ((hasDerivAt_id t).mul (hasDerivAt_id t)).mul_const (c / 2)
  convert hd1.add hd2 using 1
  ring

/-- Right-hand difference-quotient limit of `firstSliceObj (spdQuadMap C D)` at `X` along `P` for
T-symmetric `C`. -/
theorem tendsto_slope_spdQuadMap {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmetric C) (D X P : Tensor3 ℝ n l n₃) :
    Filter.Tendsto
      (fun t : ℝ ↦
        (firstSliceObj (spdQuadMap C D) (X + t • P) - firstSliceObj (spdQuadMap C D) X) / t)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (firstSliceTrace (tProd (tTranspose (tProd C X - D)) P))) := by
  have hd0 : HasDerivAt (fun s : ℝ ↦ firstSliceObj (spdQuadMap C D) (X + s • P))
      (firstSliceTrace (tProd (tTranspose (tProd C X - D)) P)) 0 := by
    simpa using hasDerivAt_firstSliceObj_spdQuadMap hC D X P 0
  exact tendsto_firstSliceObj_slope_of_hasDerivWithinAt hd0.hasDerivWithinAt

/-- Directional derivative of `spdQuadMap C D` at `X` along an arbitrary tensor `P` for
T-symmetric `C`. -/
theorem tDirectionalDeriv_spdQuadMap_of_isTSymmetric {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmetric C) (D X P : Tensor3 ℝ n l n₃) :
    tDirectionalDeriv (spdQuadMap C D) X P =
      firstSliceTrace (tProd (tTranspose (tProd C X - D)) P) :=
  tDirectionalDeriv_eq_of_tendsto (tendsto_slope_spdQuadMap hC D X P)

/-- Directional derivative of `spdQuadMap C D` at `X` along a unit-Frobenius-norm direction `P`
(`‖P‖ = 1`) for T-symmetric positive definite `C`. -/
theorem tDirectionalDeriv_spdQuadMap {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C)
    (D X : Tensor3 ℝ n l n₃) {P : Tensor3 ℝ n l n₃} (hP : ‖P‖ = 1) :
    tDirectionalDeriv (spdQuadMap C D) X P =
      firstSliceTrace (tProd (tTranspose (tProd C X - D)) P) := by
  have hP_ne : P ≠ 0 := by
    rintro rfl
    simp at hP
  have hn₃ : 0 < n₃ := by
    by_contra h0
    have hn0 : n₃ = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    exact (hC.inner_tProd_pos hP_ne).ne' (by simp [tInner_eq_sum])
  let _ : NeZero n₃ := ⟨hn₃.ne'⟩
  rw [firstSliceTrace_eq_trace_zero]
  refine tDirectionalDeriv_eq_of_tendsto ?_
  simpa [firstSliceTrace_eq_trace_zero] using tendsto_slope_spdQuadMap hC.isTSymmetric D X P

/-- Frontal-slice-`0` matrix trace form of `tDirectionalDeriv_spdQuadMap` when `n₃ ≠ 0`. -/
theorem tDirectionalDeriv_spdQuadMap_eq_frontalSlice_zero_trace {n l n₃ : ℕ} [NeZero n₃]
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C)
    (D X : Tensor3 ℝ n l n₃) {P : Tensor3 ℝ n l n₃} (hP : ‖P‖ = 1) :
    tDirectionalDeriv (spdQuadMap C D) X P =
      (frontalSlice (tProd (tTranspose (tProd C X - D)) P) 0).trace := by
  rw [tDirectionalDeriv_spdQuadMap hC D X hP, firstSliceTrace_eq_trace_zero]

/-! ### Section 3.3: Variational characterization of T-SPD tensor equations -/

/-- Tensor-level difference identity for `spdQuadMap C D Y - spdQuadMap C D X` when `C` is
T-symmetric and `C ⋆ X = D`. -/
theorem spdQuadMap_sub_of_tProd_eq {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmetric C) {D X : Tensor3 ℝ n l n₃}
    (hCX : tProd C X = D) (Y : Tensor3 ℝ n l n₃) :
    spdQuadMap C D Y - spdQuadMap C D X =
      (1 / 2 : ℝ) • tProd (tProd (tTranspose (Y - X)) C) (Y - X) +
        (1 / 2 : ℝ) • (tProd (tTranspose D) Y - tProd (tTranspose Y) D) := by
  have hCt : tTranspose C = C := isTSymmetric_iff.mp hC
  have hDt : tProd (tTranspose X) C = tTranspose D := by
    rw [← hCX, tTranspose_tProd, hCt]
  rw [spdQuadMap_def, spdQuadMap_def, tTranspose_sub, sub_tProd, tProd_sub, sub_tProd, sub_tProd,
    ← tProd_assoc (tTranspose Y) C X, ← tProd_assoc (tTranspose X) C X, hCX, hDt]
  ext i j k
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Scalar objective difference between `Y` and `X` under `spdQuadMap C D` equals
`(1/2) firstSliceTrace (((Y - X)ᵀ ⋆ C) ⋆ (Y - X))` when `C` is T-symmetric and `C ⋆ X = D`. -/
theorem firstSliceObj_spdQuadMap_sub_of_tProd_eq {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmetric C) {D X : Tensor3 ℝ n l n₃}
    (hCX : tProd C X = D) (Y : Tensor3 ℝ n l n₃) :
    firstSliceObj (spdQuadMap C D) Y - firstSliceObj (spdQuadMap C D) X =
      (1 / 2 : ℝ) * firstSliceTrace (tProd (tProd (tTranspose (Y - X)) C) (Y - X)) := by
  have hskew :
      firstSliceTrace (tProd (tTranspose D) Y - tProd (tTranspose Y) D) = 0 := by
    rw [firstSliceTrace_sub, ← firstSliceTrace_tTranspose (tProd (tTranspose Y) D),
      tTranspose_tProd, tTranspose_tTranspose, sub_self]
  rw [firstSliceObj_def, firstSliceObj_def, ← firstSliceTrace_sub,
    spdQuadMap_sub_of_tProd_eq hC hCX Y, firstSliceTrace_add, firstSliceTrace_smul,
    firstSliceTrace_smul, hskew, smul_eq_mul, smul_zero, add_zero]

/-- Variational equivalence for T-symmetric positive definite `C`: `X` solves `C ⋆ X = D` if and
only if `X` globally minimizes `Y ↦ firstSliceObj (spdQuadMap C D) Y`. -/
theorem tProd_eq_iff_isMin_spdQuadMap {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C) (D X : Tensor3 ℝ n l n₃) :
    tProd C X = D ↔
      ∀ Y : Tensor3 ℝ n l n₃,
        firstSliceObj (spdQuadMap C D) X ≤ firstSliceObj (spdQuadMap C D) Y := by
  constructor
  · intro hCX Y
    have hdiff := firstSliceObj_spdQuadMap_sub_of_tProd_eq hC.isTSymmetric hCX Y
    have hnn : 0 ≤ (1 / 2 : ℝ) * firstSliceTrace (tProd (tProd (tTranspose (Y - X)) C) (Y - X)) :=
      mul_nonneg (by positivity) (hC.firstSliceTrace_quad_nonneg (Y - X))
    linarith
  · intro hmin
    have hentry : ∀ (i₁ : Fin n) (i₂ : Fin l) (i₃ : Fin n₃), (tProd C X - D) (i₁, i₂, i₃) = 0 := by
      intro i₁ i₂ i₃
      let E : Tensor3 ℝ n l n₃ := basisTensor3 i₁ i₂ i₃
      let b : ℝ := firstSliceTrace (tProd (tTranspose (tProd C X - D)) E)
      let c : ℝ := firstSliceTrace (tProd (tProd (tTranspose E) C) E)
      have hc_nonneg : 0 ≤ c := hC.firstSliceTrace_quad_nonneg E
      have hquad : ∀ t : ℝ, 0 ≤ t * b + (t ^ 2 / 2) * c := fun t ↦ by
        have hle := hmin (X + t • E)
        rw [firstSliceObj_spdQuadMap_add_smul hC.isTSymmetric D X E t] at hle
        linarith
      have hb0 : b = 0 := by
        have hspec := hquad (-b / (c + 1))
        have hc1 : (0 : ℝ) < c + 1 := by linarith
        have hc1_ne : c + 1 ≠ 0 := hc1.ne'
        have hscale : 0 ≤ 2 * (c + 1) ^ 2 * ((-b / (c + 1)) * b + ((-b / (c + 1)) ^ 2 / 2) * c) :=
          mul_nonneg (by positivity) hspec
        have hid :
            2 * (c + 1) ^ 2 * ((-b / (c + 1)) * b + ((-b / (c + 1)) ^ 2 / 2) * c) =
              -(b ^ 2 * (c + 2)) := by
          field_simp [hc1_ne]
          ring
        rw [hid] at hscale
        have hsq : b ^ 2 ≤ 0 := by nlinarith
        exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg b))
      have hb_eq : b = (tProd C X - D) (i₁, i₂, i₃) := by
        change firstSliceTrace (tProd (tTranspose (tProd C X - D)) E) = _
        rw [← inner_eq_firstSliceTrace, inner_basisTensor3_left]
      exact hb_eq ▸ hb0
    have hsub : tProd C X - D = 0 := tensor3_ext hentry
    exact sub_eq_zero.mp hsub

/-- Frontal-slice-`0` matrix trace form of `tProd_eq_iff_isMin_spdQuadMap` when `n₃ ≠ 0`. -/
theorem tProd_eq_iff_isMin_spdQuadMap_frontalSlice_zero {n l n₃ : ℕ} [NeZero n₃]
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C) (D X : Tensor3 ℝ n l n₃) :
    tProd C X = D ↔
      ∀ Y : Tensor3 ℝ n l n₃,
        (frontalSlice (spdQuadMap C D X) 0).trace ≤
          (frontalSlice (spdQuadMap C D Y) 0).trace := by
  simp_rw [← firstSliceObj_eq_frontalSlice_zero_trace]
  exact tProd_eq_iff_isMin_spdQuadMap hC D X

/-- Strict global uniqueness of the quadratic minimizer for T-SPD `C`: if `C ⋆ X = D`, every
`Y ≠ X` has strictly larger objective value `firstSliceObj (spdQuadMap C D) X <
firstSliceObj (spdQuadMap C D) Y`. -/
theorem firstSliceObj_spdQuadMap_lt_of_ne {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C) {D X : Tensor3 ℝ n l n₃}
    (hCX : tProd C X = D) {Y : Tensor3 ℝ n l n₃} (hYX : Y ≠ X) :
    firstSliceObj (spdQuadMap C D) X < firstSliceObj (spdQuadMap C D) Y := by
  have hdiff := firstSliceObj_spdQuadMap_sub_of_tProd_eq hC.isTSymmetric hCX Y
  have hpos : 0 < firstSliceTrace (tProd (tProd (tTranspose (Y - X)) C) (Y - X)) :=
    hC.firstSliceTrace_quad_pos (sub_ne_zero.mpr hYX)
  linarith

/-! ### Section 3.4: Tensor conjugate gradient algorithm, exact line search, and descent -/

/-- Iteration state `(X, R, P)` of the tensor conjugate gradient method for `C ⋆ X = D`, storing
the current iterate `X`, residual `R`, and conjugate search direction `P`. -/
@[ext]
structure Algo1State (n l n₃ : ℕ) where
  /-- Current approximate solution tensor `X_k`. -/
  X : Tensor3 ℝ n l n₃
  /-- Current residual tensor `R_k = D - C ⋆ X_k`. -/
  R : Tensor3 ℝ n l n₃
  /-- Current conjugate search direction tensor `P_k`. -/
  P : Tensor3 ℝ n l n₃

/-- Exact line-search step size `t_k = Tr((P_kᵀ ⋆ R_k)^{(1)}) / Tr(((P_kᵀ ⋆ C) ⋆ P_k)^{(1)})`. -/
noncomputable def algo1StepSize {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (st : Algo1State n l n₃) : ℝ :=
  firstSliceTrace (tProd (tTranspose st.P) st.R) /
    firstSliceTrace (tProd (tProd (tTranspose st.P) C) st.P)

/-- Unfolding equation for `algo1StepSize`. -/
theorem algo1StepSize_def {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (st : Algo1State n l n₃) :
    algo1StepSize C st =
      firstSliceTrace (tProd (tTranspose st.P) st.R) /
        firstSliceTrace (tProd (tProd (tTranspose st.P) C) st.P) := by rfl

/-- Inner-product form of `algo1StepSize`: `⟪R, P⟫_ℝ / ⟪C ⋆ P, P⟫_ℝ`. -/
theorem algo1StepSize_eq_inner {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (st : Algo1State n l n₃) :
    algo1StepSize C st = ⟪st.R, st.P⟫_ℝ / ⟪tProd C st.P, st.P⟫_ℝ := by
  rw [algo1StepSize_def C st, ← inner_eq_firstSliceTrace st.R st.P,
    firstSliceTrace_quad_eq_inner C st.P]

/-- Conjugate-direction update coefficient
`α_k = -(Tr(((P_kᵀ ⋆ C) ⋆ R_{k+1})^{(1)}) / Tr(((P_kᵀ ⋆ C) ⋆ P_k)^{(1)}))`. -/
noncomputable def algo1ConjCoeff {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (P R_next : Tensor3 ℝ n l n₃) : ℝ :=
  -(firstSliceTrace (tProd (tProd (tTranspose P) C) R_next) /
    firstSliceTrace (tProd (tProd (tTranspose P) C) P))

/-- Unfolding equation for `algo1ConjCoeff`. -/
theorem algo1ConjCoeff_def {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (P R_next : Tensor3 ℝ n l n₃) :
    algo1ConjCoeff C P R_next =
      -(firstSliceTrace (tProd (tProd (tTranspose P) C) R_next) /
        firstSliceTrace (tProd (tProd (tTranspose P) C) P)) := by rfl

/-- Inner-product form of `algo1ConjCoeff`: `-(⟪C ⋆ R_next, P⟫_ℝ / ⟪C ⋆ P, P⟫_ℝ)`. -/
theorem algo1ConjCoeff_eq_inner {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (P R_next : Tensor3 ℝ n l n₃) :
    algo1ConjCoeff C P R_next = -(⟪tProd C R_next, P⟫_ℝ / ⟪tProd C P, P⟫_ℝ) := by
  rw [algo1ConjCoeff_def, firstSliceTrace_quad_eq_inner, firstSliceTrace_quad_eq_inner]

/-- Vanishing of `algo1ConjCoeff C P 0` when the next residual is zero. -/
@[simp] theorem algo1ConjCoeff_zero_right {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (P : Tensor3 ℝ n l n₃) :
    algo1ConjCoeff C P 0 = 0 := by
  rw [algo1ConjCoeff_def, tProd_zero, firstSliceTrace_zero, zero_div, neg_zero]

/-- Initial state `⟨X₁, R₁, R₁⟩` with `R₁ = D - C ⋆ X₁` for the T-SPD conjugate gradient
algorithm. -/
noncomputable def algo1Init {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (D X₁ : Tensor3 ℝ n l n₃) : Algo1State n l n₃ :=
  let R₁ := D - tProd C X₁
  ⟨X₁, R₁, R₁⟩

/-- Unfolding equation for `algo1Init`. -/
theorem algo1Init_def {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (D X₁ : Tensor3 ℝ n l n₃) :
    algo1Init C D X₁ = ⟨X₁, D - tProd C X₁, D - tProd C X₁⟩ := by rfl

/-- Initial iterate field `(algo1Init C D X₁).X = X₁`. -/
@[simp, grind =] theorem algo1Init_X {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (D X₁ : Tensor3 ℝ n l n₃) :
    (algo1Init C D X₁).X = X₁ := by rfl

/-- Initial residual field `(algo1Init C D X₁).R = D - C ⋆ X₁`. -/
@[simp, grind =] theorem algo1Init_R {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (D X₁ : Tensor3 ℝ n l n₃) :
    (algo1Init C D X₁).R = D - tProd C X₁ := by rfl

/-- Initial direction field `(algo1Init C D X₁).P = D - C ⋆ X₁`. -/
@[simp, grind =] theorem algo1Init_P {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (D X₁ : Tensor3 ℝ n l n₃) :
    (algo1Init C D X₁).P = D - tProd C X₁ := by rfl

/-- Single conjugate gradient step updating `(X, R, P)` to `(X', R', P')`. -/
noncomputable def algo1Step {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (D : Tensor3 ℝ n l n₃) (st : Algo1State n l n₃) :
    Algo1State n l n₃ :=
  let t := algo1StepSize C st
  let X' := st.X + t • st.P
  let R' := D - tProd C X'
  let P' := R' + algo1ConjCoeff C st.P R' • st.P
  ⟨X', R', P'⟩

/-- Unfolding equation for `algo1Step`. -/
theorem algo1Step_def {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (D : Tensor3 ℝ n l n₃) (st : Algo1State n l n₃) :
    algo1Step C D st =
      let t := algo1StepSize C st
      let X' := st.X + t • st.P
      let R' := D - tProd C X'
      let P' := R' + algo1ConjCoeff C st.P R' • st.P
      ⟨X', R', P'⟩ := by rfl

/-- Updated iterate `(algo1Step C D st).X = st.X + algo1StepSize C st • st.P`. -/
@[simp, grind =] theorem algo1Step_X {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (D : Tensor3 ℝ n l n₃) (st : Algo1State n l n₃) :
    (algo1Step C D st).X = st.X + algo1StepSize C st • st.P := by rfl

/-- Updated residual `(algo1Step C D st).R = D - C ⋆ (algo1Step C D st).X`. -/
@[simp, grind =] theorem algo1Step_R {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (D : Tensor3 ℝ n l n₃) (st : Algo1State n l n₃) :
    (algo1Step C D st).R = D - tProd C (algo1Step C D st).X := by rfl

/-- Updated search direction `(algo1Step C D st).P`. -/
@[simp, grind =] theorem algo1Step_P {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (D : Tensor3 ℝ n l n₃) (st : Algo1State n l n₃) :
    (algo1Step C D st).P =
      (algo1Step C D st).R + algo1ConjCoeff C st.P (algo1Step C D st).R • st.P := by rfl

/-- Subtraction form of the direction update `(algo1Step C D st).P` matching the algorithmic
pseudocode formula `R_k - (Tr((P_{k-1}ᵀ ⋆ C ⋆ R_k)^{(1)}) / Tr((P_{k-1}ᵀ ⋆ C ⋆ P_{k-1})^{(1)}))
P_{k-1}`. -/
theorem algo1Step_P_eq_sub {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (D : Tensor3 ℝ n l n₃) (st : Algo1State n l n₃) :
    (algo1Step C D st).P =
      (algo1Step C D st).R -
        (firstSliceTrace (tProd (tProd (tTranspose st.P) C) (algo1Step C D st).R) /
          firstSliceTrace (tProd (tProd (tTranspose st.P) C) st.P)) • st.P := by
  rw [algo1Step_P, algo1ConjCoeff_def, neg_smul, sub_eq_add_neg]

/-- `ℕ`-indexed sequence of T-SPD conjugate gradient states starting from initial guess `X₁`
(`k = 0` corresponds to the `1`-indexed initial state `(X₁, R₁, P₁)`). -/
noncomputable def algo1Iter {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (D X₁ : Tensor3 ℝ n l n₃) : ℕ → Algo1State n l n₃
  | 0 => algo1Init C D X₁
  | k + 1 => algo1Step C D (algo1Iter C D X₁ k)

/-- Evaluation of `algo1Iter` at `k = 0`. -/
@[simp, grind =] theorem algo1Iter_zero {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (D X₁ : Tensor3 ℝ n l n₃) :
    algo1Iter C D X₁ 0 = algo1Init C D X₁ := by rfl

/-- Step recurrence of `algo1Iter` at `k + 1`. -/
@[simp, grind =] theorem algo1Iter_succ {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (D X₁ : Tensor3 ℝ n l n₃) (k : ℕ) :
    algo1Iter C D X₁ (k + 1) = algo1Step C D (algo1Iter C D X₁ k) := by rfl

/-- Exact residual identity `R_k = D - C ⋆ X_k` at every iteration `k : ℕ`. -/
theorem algo1Iter_R_eq {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (D X₁ : Tensor3 ℝ n l n₃) (k : ℕ) :
    (algo1Iter C D X₁ k).R = D - tProd C (algo1Iter C D X₁ k).X := by
  cases k <;> rfl

/-- Two-term residual recurrence `R_{k+1} = R_k - t_k • (C ⋆ P_k)` at every iteration `k : ℕ`. -/
theorem algo1Iter_R_succ {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (D X₁ : Tensor3 ℝ n l n₃) (k : ℕ) :
    (algo1Iter C D X₁ (k + 1)).R =
      (algo1Iter C D X₁ k).R -
        algo1StepSize C (algo1Iter C D X₁ k) • tProd C (algo1Iter C D X₁ k).P := by
  rw [algo1Iter_R_eq C D X₁ (k + 1), algo1Iter_succ, algo1Step_X, tProd_add, tProd_smul,
    algo1Iter_R_eq C D X₁ k, sub_add_eq_sub_sub]

/-- Zero-residual stopping soundness: if `‖(algo1Iter C D X₁ k).R‖ = 0`, then `X_k` solves
`C ⋆ X_k = D` exactly. -/
theorem tProd_algo1Iter_X_eq_of_norm_R_eq_zero {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} {D X₁ : Tensor3 ℝ n l n₃} {k : ℕ}
    (hR : ‖(algo1Iter C D X₁ k).R‖ = 0) :
    tProd C (algo1Iter C D X₁ k).X = D := by
  have hR0 : (algo1Iter C D X₁ k).R = 0 := norm_eq_zero.mp hR
  rw [algo1Iter_R_eq] at hR0
  exact (sub_eq_zero.mp hR0).symm

/-- Line-search polynomial expansion `g(t) = firstSliceObj (spdQuadMap C D) (st.X + t • st.P)` in
terms of the residual `st.R = D - C ⋆ st.X`. -/
theorem firstSliceObj_spdQuadMap_lineSearch_eq {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmetric C) {D : Tensor3 ℝ n l n₃}
    {st : Algo1State n l n₃} (hR : st.R = D - tProd C st.X) (t : ℝ) :
    firstSliceObj (spdQuadMap C D) (st.X + t • st.P) =
      firstSliceObj (spdQuadMap C D) st.X -
        t * firstSliceTrace (tProd (tTranspose st.P) st.R) +
        (1 / 2 : ℝ) * t ^ 2 * firstSliceTrace (tProd (tProd (tTranspose st.P) C) st.P) := by
  have hCX : tProd C st.X - D = -st.R := by rw [hR, neg_sub]
  have hRP : firstSliceTrace (tProd (tTranspose st.R) st.P) =
      firstSliceTrace (tProd (tTranspose st.P) st.R) := by
    rw [← firstSliceTrace_tTranspose (tProd (tTranspose st.R) st.P), tTranspose_tProd,
      tTranspose_tTranspose]
  rw [firstSliceObj_spdQuadMap_add_smul hC D st.X st.P t, hCX, tTranspose_neg, neg_tProd,
    firstSliceTrace_neg, hRP]
  ring

/-- Derivative `g'(t) = -Tr((Pᵀ ⋆ R)^{(1)}) + t Tr(((Pᵀ ⋆ C) ⋆ P)^{(1)})` of the 1D line-search
function, vanishing at `t = algo1StepSize C st` when `C` is T-SPD. -/
theorem hasDerivAt_spdQuadMap_lineSearch_stepSize {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C) {D : Tensor3 ℝ n l n₃}
    {st : Algo1State n l n₃} (hR : st.R = D - tProd C st.X) :
    HasDerivAt (fun t : ℝ ↦ firstSliceObj (spdQuadMap C D) (st.X + t • st.P))
      0 (algo1StepSize C st) := by
  have hd := hasDerivAt_firstSliceObj_spdQuadMap hC.isTSymmetric D st.X st.P (algo1StepSize C st)
  have hCX : tProd C st.X - D = -st.R := by rw [hR, neg_sub]
  have hRP : firstSliceTrace (tProd (tTranspose st.R) st.P) =
      firstSliceTrace (tProd (tTranspose st.P) st.R) := by
    rw [← firstSliceTrace_tTranspose (tProd (tTranspose st.R) st.P), tTranspose_tProd,
      tTranspose_tTranspose]
  have hzero :
      firstSliceTrace (tProd (tTranspose (tProd C st.X - D)) st.P) +
          algo1StepSize C st * firstSliceTrace (tProd (tProd (tTranspose st.P) C) st.P) = 0 := by
    rw [hCX, tTranspose_neg, neg_tProd, firstSliceTrace_neg, hRP, algo1StepSize_def]
    by_cases hP : st.P = 0
    · simp [hP]
    · have hc : firstSliceTrace (tProd (tProd (tTranspose st.P) C) st.P) ≠ 0 :=
        (hC.firstSliceTrace_quad_pos hP).ne'
      field_simp [hc]
      ring
  exact hzero ▸ hd

/-- Exact 1D line-search optimality: for T-SPD `C` and any state `st` with `st.R = D - C ⋆ st.X`,
`algo1StepSize C st` globally minimizes `t ↦ firstSliceObj (spdQuadMap C D) (st.X + t • st.P)`
over all `t ∈ ℝ` (and in particular over `t > 0`). -/
theorem algo1StepSize_isMin_spdQuadMap {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C) {D : Tensor3 ℝ n l n₃}
    {st : Algo1State n l n₃} (hR : st.R = D - tProd C st.X) (t : ℝ) :
    firstSliceObj (spdQuadMap C D) (st.X + algo1StepSize C st • st.P) ≤
      firstSliceObj (spdQuadMap C D) (st.X + t • st.P) := by
  by_cases hP : st.P = 0
  · simp [hP]
  · let b := firstSliceTrace (tProd (tTranspose st.P) st.R)
    let c := firstSliceTrace (tProd (tProd (tTranspose st.P) C) st.P)
    have hc_pos : 0 < c := hC.firstSliceTrace_quad_pos hP
    have hc_ne : c ≠ 0 := hc_pos.ne'
    rw [firstSliceObj_spdQuadMap_lineSearch_eq hC.isTSymmetric hR (algo1StepSize C st),
      firstSliceObj_spdQuadMap_lineSearch_eq hC.isTSymmetric hR t]
    change firstSliceObj (spdQuadMap C D) st.X - (b / c) * b + (1 / 2 : ℝ) * (b / c) ^ 2 * c ≤
      firstSliceObj (spdQuadMap C D) st.X - t * b + (1 / 2 : ℝ) * t ^ 2 * c
    have hsq :
        (firstSliceObj (spdQuadMap C D) st.X - t * b + (1 / 2 : ℝ) * t ^ 2 * c) -
            (firstSliceObj (spdQuadMap C D) st.X - (b / c) * b +
              (1 / 2 : ℝ) * (b / c) ^ 2 * c) =
          (1 / 2 : ℝ) * c * (t - b / c) ^ 2 := by
      field_simp [hc_ne]
      ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * c * (t - b / c) ^ 2 := by positivity
    linarith

/-- Exact 1D line-search minimization along every iterate `st = algo1Iter C D X₁ k`. -/
theorem algo1Iter_stepSize_isMin_spdQuadMap {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C) (D X₁ : Tensor3 ℝ n l n₃) (k : ℕ) (t : ℝ) :
    firstSliceObj (spdQuadMap C D)
        ((algo1Iter C D X₁ k).X +
          algo1StepSize C (algo1Iter C D X₁ k) • (algo1Iter C D X₁ k).P) ≤
      firstSliceObj (spdQuadMap C D) ((algo1Iter C D X₁ k).X + t • (algo1Iter C D X₁ k).P) :=
  algo1StepSize_isMin_spdQuadMap hC (algo1Iter_R_eq C D X₁ k) t

/-- One-step `C`-conjugacy `⟪C ⋆ st.P, (algo1Step C D st).P⟫_ℝ = 0` for T-SPD `C`. -/
theorem algo1Step_cOrthogonal_prev {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C) (D : Tensor3 ℝ n l n₃)
    (st : Algo1State n l n₃) :
    ⟪tProd C st.P, (algo1Step C D st).P⟫_ℝ = 0 := by
  by_cases hP : st.P = 0
  · simp [hP]
  · have hc_ne : ⟪tProd C st.P, st.P⟫_ℝ ≠ 0 := (hC.inner_tProd_pos hP).ne'
    rw [algo1Step_P, inner_add_right, real_inner_smul_right, algo1ConjCoeff_eq_inner]
    have hsymm : ⟪tProd C (algo1Step C D st).R, st.P⟫_ℝ =
        ⟪tProd C st.P, (algo1Step C D st).R⟫_ℝ := by
      rw [hC.isTSymmetric.inner_tProd_comm, real_inner_comm]
    rw [hsymm]
    field_simp [hc_ne]
    ring

/-! ### Section 3.5: Hestenes–Stiefel invariants, repaired orthogonality, and exact convergence -/

/-- If the residual `(algo1Iter C D X₁ k).R` vanishes, then the search direction
`(algo1Iter C D X₁ k).P` also vanishes. -/
theorem algo1Iter_P_eq_zero_of_R_eq_zero {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} {D X₁ : Tensor3 ℝ n l n₃} {k : ℕ}
    (hR : (algo1Iter C D X₁ k).R = 0) :
    (algo1Iter C D X₁ k).P = 0 := by
  cases k with
  | zero => exact hR
  | succ m =>
    rw [algo1Iter_succ, algo1Step_P]
    rw [algo1Iter_succ] at hR
    rw [hR, algo1ConjCoeff_zero_right, zero_smul, add_zero]

/-- Stationarity of `algo1Iter`: once `(algo1Iter C D X₁ k).R = 0`, all subsequent states `m ≥ k`
equal `algo1Iter C D X₁ k`. -/
theorem algo1Iter_eq_of_R_eq_zero {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} {D X₁ : Tensor3 ℝ n l n₃} {k : ℕ}
    (hR : (algo1Iter C D X₁ k).R = 0) {m : ℕ} (hkm : k ≤ m) :
    algo1Iter C D X₁ m = algo1Iter C D X₁ k := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ j _ ih =>
    have hRj : (algo1Iter C D X₁ j).R = 0 := by rw [ih, hR]
    have hPj : (algo1Iter C D X₁ j).P = 0 := algo1Iter_P_eq_zero_of_R_eq_zero hRj
    rw [algo1Iter_succ]
    ext1
    · rw [algo1Step_X, hPj, smul_zero, add_zero, ih]
    · rw [algo1Step_R, algo1Step_X, hPj, smul_zero, add_zero, ← algo1Iter_R_eq, hRj, hR]
    · rw [algo1Step_P, hPj, smul_zero, add_zero, algo1Step_R, algo1Step_X, hPj, smul_zero,
        add_zero, ← algo1Iter_R_eq, hRj, algo1Iter_P_eq_zero_of_R_eq_zero hR]

/-- Krylov-residual span membership: `(algo1Iter C D X₁ k).P` belongs to the real linear span of
`{(algo1Iter C D X₁ j).R | j ≤ k}`. -/
theorem algo1Iter_P_mem_span_R {n l n₃ : ℕ}
    (C : Tensor3 ℝ n n n₃) (D X₁ : Tensor3 ℝ n l n₃) (k : ℕ) :
    (algo1Iter C D X₁ k).P ∈
      Submodule.span ℝ ((fun j : Fin (k + 1) ↦ (algo1Iter C D X₁ j).R) '' Set.univ) := by
  induction k with
  | zero => exact Submodule.subset_span ⟨0, Set.mem_univ _, rfl⟩
  | succ m ih =>
    rw [algo1Iter_succ, algo1Step_P]
    refine Submodule.add_mem _ (Submodule.subset_span ⟨Fin.last (m + 1), Set.mem_univ _, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.span_mono ?_ ih))
    rintro _ ⟨j, -, rfl⟩
    exact ⟨j.castSucc, Set.mem_univ _, rfl⟩

/-- Combined Hestenes–Stiefel inductive invariant up to iteration `k` for T-SPD `C`:
(1) residuals `R_0, ..., R_k` are pairwise orthogonal,
(2) search directions `P_0, ..., P_k` are pairwise `C`-orthogonal,
(3) `P_j` is orthogonal to `R_i` for `j < i ≤ k`, and
(4) `⟪P_i, R_i⟫_ℝ = ⟪R_i, R_i⟫_ℝ` for `i ≤ k`. -/
private theorem algo1Iter_hs_invariants {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C) (D X₁ : Tensor3 ℝ n l n₃) :
    ∀ k : ℕ,
      (∀ i j : ℕ, i < j → j ≤ k →
        ⟪(algo1Iter C D X₁ i).R, (algo1Iter C D X₁ j).R⟫_ℝ = 0) ∧
      (∀ i j : ℕ, i < j → j ≤ k →
        ⟪tProd C (algo1Iter C D X₁ i).P, (algo1Iter C D X₁ j).P⟫_ℝ = 0) ∧
      (∀ i j : ℕ, j < i → i ≤ k →
        ⟪(algo1Iter C D X₁ j).P, (algo1Iter C D X₁ i).R⟫_ℝ = 0) ∧
      (∀ i : ℕ, i ≤ k →
        ⟪(algo1Iter C D X₁ i).P, (algo1Iter C D X₁ i).R⟫_ℝ =
          ⟪(algo1Iter C D X₁ i).R, (algo1Iter C D X₁ i).R⟫_ℝ) := by
  let st := algo1Iter C D X₁
  suffices ∀ k : ℕ,
      (∀ i j : ℕ, i < j → j ≤ k → ⟪(st i).R, (st j).R⟫_ℝ = 0) ∧
      (∀ i j : ℕ, i < j → j ≤ k → ⟪tProd C (st i).P, (st j).P⟫_ℝ = 0) ∧
      (∀ i j : ℕ, j < i → i ≤ k → ⟪(st j).P, (st i).R⟫_ℝ = 0) ∧
      (∀ i : ℕ, i ≤ k → ⟪(st i).P, (st i).R⟫_ℝ = ⟪(st i).R, (st i).R⟫_ℝ) from this
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ _ hij hj ↦ by omega, fun _ _ hij hj ↦ by omega, fun _ _ hji hi ↦ by omega, ?_⟩
    intro i hi
    rcases Nat.le_zero.mp hi with rfl
    rfl
  | succ k ih =>
    rcases ih with ⟨hRR, hPP, hPR_lt, hPR_eq⟩
    have hR_next : ∀ i ≤ k, ⟪(st i).R, (st (k + 1)).R⟫_ℝ = 0 := by
      intro i hik
      rw [show (st (k + 1)).R = (st k).R - algo1StepSize C (st k) • tProd C (st k).P from
        algo1Iter_R_succ C D X₁ k, inner_sub_right, real_inner_smul_right]
      rcases lt_or_eq_of_le hik with hik_lt | rfl
      · have h1 : ⟪(st i).R, (st k).R⟫_ℝ = 0 := hRR i k hik_lt le_rfl
        have h2 : ⟪(st i).R, tProd C (st k).P⟫_ℝ = 0 := by
          cases i with
          | zero =>
            change ⟪(st 0).P, tProd C (st k).P⟫_ℝ = 0
            rw [← hC.isTSymmetric.inner_tProd_comm]
            exact hPP 0 k hik_lt le_rfl
          | succ m =>
            have hR_decomp :
                (st (m + 1)).R =
                  (st (m + 1)).P - algo1ConjCoeff C (st m).P (st (m + 1)).R • (st m).P := by
              change (st (m + 1)).R =
                ((st (m + 1)).R + algo1ConjCoeff C (st m).P (st (m + 1)).R • (st m).P) - _
              rw [add_sub_cancel_right]
            rw [hR_decomp, inner_sub_left, real_inner_smul_left,
              ← hC.isTSymmetric.inner_tProd_comm (st (m + 1)).P,
              ← hC.isTSymmetric.inner_tProd_comm (st m).P,
              hPP (m + 1) k hik_lt le_rfl, hPP m k (by omega) le_rfl]
            ring
        rw [h1, h2]; ring
      · by_cases hRk : (st i).R = 0
        · rw [hRk, inner_zero_left, inner_zero_left]; ring
        · have hPR_i := hPR_eq i le_rfl
          have hPi : (st i).P ≠ 0 := fun hP0 ↦ by
            rw [hP0, inner_zero_left] at hPR_i
            exact hRk (inner_self_eq_zero.mp hPR_i.symm)
          have hc_ne : ⟪tProd C (st i).P, (st i).P⟫_ℝ ≠ 0 := (hC.inner_tProd_pos hPi).ne'
          have hRC : ⟪(st i).R, tProd C (st i).P⟫_ℝ = ⟪tProd C (st i).P, (st i).P⟫_ℝ := by
            cases i with
            | zero => change ⟪(st 0).P, tProd C (st 0).P⟫_ℝ = _; rw [real_inner_comm]
            | succ m =>
              have hR_decomp :
                  (st (m + 1)).R =
                    (st (m + 1)).P - algo1ConjCoeff C (st m).P (st (m + 1)).R • (st m).P := by
                change (st (m + 1)).R =
                  ((st (m + 1)).R + algo1ConjCoeff C (st m).P (st (m + 1)).R • (st m).P) - _
                rw [add_sub_cancel_right]
              rw [hR_decomp, inner_sub_left, real_inner_smul_left,
                ← hC.isTSymmetric.inner_tProd_comm (st m).P (st (m + 1)).P,
                hPP m (m + 1) (Nat.lt_succ_self m) le_rfl, mul_zero, sub_zero, real_inner_comm]
          rw [algo1StepSize_eq_inner, real_inner_comm (st i).P (st i).R, hPR_i, hRC]
          field_simp [hc_ne]; ring
    have hPR_next : ∀ j ≤ k, ⟪(st j).P, (st (k + 1)).R⟫_ℝ = 0 := by
      intro j hjk
      induction j with
      | zero => exact hR_next 0 (Nat.zero_le k)
      | succ m ihm =>
        have hPm : (st (m + 1)).P =
            (st (m + 1)).R + algo1ConjCoeff C (st m).P (st (m + 1)).R • (st m).P := by rfl
        rw [hPm, inner_add_left, real_inner_smul_left, hR_next (m + 1) hjk, ihm (by omega),
          mul_zero, add_zero]
    have hPR_eq_next : ⟪(st (k + 1)).P, (st (k + 1)).R⟫_ℝ =
        ⟪(st (k + 1)).R, (st (k + 1)).R⟫_ℝ := by
      have hPk1 : (st (k + 1)).P =
          (st (k + 1)).R + algo1ConjCoeff C (st k).P (st (k + 1)).R • (st k).P := by rfl
      rw [hPk1, inner_add_left, real_inner_smul_left, hPR_next k le_rfl, mul_zero, add_zero]
    have hPP_next : ∀ j ≤ k, ⟪tProd C (st j).P, (st (k + 1)).P⟫_ℝ = 0 := by
      intro j hjk
      rcases lt_or_eq_of_le hjk with hjk_lt | rfl
      · have hPk1 : (st (k + 1)).P =
            (st (k + 1)).R + algo1ConjCoeff C (st k).P (st (k + 1)).R • (st k).P := by rfl
        rw [hPk1, inner_add_right, real_inner_smul_right, hPP j k hjk_lt le_rfl, mul_zero, add_zero]
        by_cases hRj : (st j).R = 0
        · rw [algo1Iter_P_eq_zero_of_R_eq_zero hRj, tProd_zero, inner_zero_left]
        · have hPR_j := hPR_eq j (by omega)
          have hPj : (st j).P ≠ 0 := fun hP0 ↦ by
            rw [hP0, inner_zero_left] at hPR_j
            exact hRj (inner_self_eq_zero.mp hPR_j.symm)
          have ht_pos : 0 < algo1StepSize C (st j) := by
            rw [algo1StepSize_eq_inner, real_inner_comm (st j).P (st j).R, hPR_j]
            exact div_pos (real_inner_self_pos.mpr hRj) (hC.inner_tProd_pos hPj)
          have hstep_R :
              algo1StepSize C (st j) • tProd C (st j).P = (st j).R - (st (j + 1)).R := by
            have hr := algo1Iter_R_succ C D X₁ j
            change (st (j + 1)).R = (st j).R - algo1StepSize C (st j) • tProd C (st j).P at hr
            rw [hr, sub_sub_cancel]
          have hmul :
              algo1StepSize C (st j) * ⟪tProd C (st j).P, (st (k + 1)).R⟫_ℝ = 0 := by
            rw [← real_inner_smul_left, hstep_R, inner_sub_left, hR_next j (by omega),
              hR_next (j + 1) (by omega), sub_zero]
          exact (mul_eq_zero.mp hmul).resolve_left ht_pos.ne'
      · exact algo1Step_cOrthogonal_prev hC D (st j)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j hij hj
      rcases lt_or_eq_of_le hj with hjk | rfl
      · exact hRR i j hij (Nat.lt_succ_iff.mp hjk)
      · exact hR_next i (Nat.lt_succ_iff.mp hij)
    · intro i j hij hj
      rcases lt_or_eq_of_le hj with hjk | rfl
      · exact hPP i j hij (Nat.lt_succ_iff.mp hjk)
      · exact hPP_next i (Nat.lt_succ_iff.mp hij)
    · intro i j hji hi
      rcases lt_or_eq_of_le hi with hik | rfl
      · exact hPR_lt i j hji (Nat.lt_succ_iff.mp hik)
      · exact hPR_next j (Nat.lt_succ_iff.mp hji)
    · intro i hi
      rcases lt_or_eq_of_le hi with hik | rfl
      · exact hPR_eq i (Nat.lt_succ_iff.mp hik)
      · exact hPR_eq_next

/-- Hestenes–Stiefel trace identity `Tr((P_kᵀ ⋆ R_k)^{(1)}) = Tr((R_kᵀ ⋆ R_k)^{(1)})` for T-SPD `C`
across all iterations `k : ℕ`. -/
theorem algo1Iter_firstSliceTrace_P_R {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C) (D X₁ : Tensor3 ℝ n l n₃) (k : ℕ) :
    firstSliceTrace (tProd (tTranspose (algo1Iter C D X₁ k).P) (algo1Iter C D X₁ k).R) =
      firstSliceTrace (tProd (tTranspose (algo1Iter C D X₁ k).R) (algo1Iter C D X₁ k).R) := by
  rw [← inner_eq_firstSliceTrace, ← inner_eq_firstSliceTrace, real_inner_comm]
  exact (algo1Iter_hs_invariants hC D X₁ k).2.2.2 k le_rfl

/-- Norm-squared form `Tr((P_kᵀ ⋆ R_k)^{(1)}) = ‖R_k‖ ^ 2` for T-SPD `C` across all `k : ℕ`. -/
theorem algo1Iter_firstSliceTrace_P_R_eq_norm_sq {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C) (D X₁ : Tensor3 ℝ n l n₃) (k : ℕ) :
    firstSliceTrace (tProd (tTranspose (algo1Iter C D X₁ k).P) (algo1Iter C D X₁ k).R) =
      ‖(algo1Iter C D X₁ k).R‖ ^ 2 := by
  rw [algo1Iter_firstSliceTrace_P_R hC D X₁ k, firstSliceTrace_tTranspose_tProd_self]

/-- Equivalence `(algo1Iter C D X₁ k).R = 0 ↔ (algo1Iter C D X₁ k).P = 0` for T-SPD `C`. -/
theorem algo1Iter_R_eq_zero_iff_P_eq_zero {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C) (D X₁ : Tensor3 ℝ n l n₃) (k : ℕ) :
    (algo1Iter C D X₁ k).R = 0 ↔ (algo1Iter C D X₁ k).P = 0 := by
  refine ⟨algo1Iter_P_eq_zero_of_R_eq_zero, fun hP ↦ ?_⟩
  have hnorm := (algo1Iter_firstSliceTrace_P_R_eq_norm_sq hC D X₁ k).symm
  rw [hP, tTranspose_zero, zero_tProd, firstSliceTrace_zero] at hnorm
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)

/-- Exact directional derivative along the conjugate direction `P_k` at `X_k` equals `-‖R_k‖ ^ 2`
for T-SPD `C` across all `k : ℕ`. -/
theorem tDirectionalDeriv_spdQuadMap_algo1Iter {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C) (D X₁ : Tensor3 ℝ n l n₃) (k : ℕ) :
    tDirectionalDeriv (spdQuadMap C D) (algo1Iter C D X₁ k).X (algo1Iter C D X₁ k).P =
      -‖(algo1Iter C D X₁ k).R‖ ^ 2 := by
  have hCX : tProd C (algo1Iter C D X₁ k).X - D = -(algo1Iter C D X₁ k).R := by
    rw [algo1Iter_R_eq, neg_sub]
  have hRP :
      firstSliceTrace (tProd (tTranspose (algo1Iter C D X₁ k).R) (algo1Iter C D X₁ k).P) =
        firstSliceTrace (tProd (tTranspose (algo1Iter C D X₁ k).P) (algo1Iter C D X₁ k).R) := by
    rw [← firstSliceTrace_tTranspose
      (tProd (tTranspose (algo1Iter C D X₁ k).R) (algo1Iter C D X₁ k).P),
      tTranspose_tProd, tTranspose_tTranspose]
  rw [tDirectionalDeriv_spdQuadMap_of_isTSymmetric hC.isTSymmetric, hCX, tTranspose_neg,
    neg_tProd, firstSliceTrace_neg, hRP, algo1Iter_firstSliceTrace_P_R_eq_norm_sq hC]

/-- Nonpositivity of the directional derivative along `P_k` at `X_k` for T-SPD `C`. -/
theorem tDirectionalDeriv_spdQuadMap_algo1Iter_nonpos {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C) (D X₁ : Tensor3 ℝ n l n₃) (k : ℕ) :
    tDirectionalDeriv (spdQuadMap C D) (algo1Iter C D X₁ k).X (algo1Iter C D X₁ k).P ≤ 0 := by
  rw [tDirectionalDeriv_spdQuadMap_algo1Iter hC]
  exact neg_nonpos.mpr (sq_nonneg _)

/-- Strict descent along `P_k` at `X_k` whenever the current residual `R_k` is nonzero. -/
theorem tDirectionalDeriv_spdQuadMap_algo1Iter_neg {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C) {D X₁ : Tensor3 ℝ n l n₃} {k : ℕ}
    (hR : (algo1Iter C D X₁ k).R ≠ 0) :
    tDirectionalDeriv (spdQuadMap C D) (algo1Iter C D X₁ k).X (algo1Iter C D X₁ k).P < 0 := by
  rw [tDirectionalDeriv_spdQuadMap_algo1Iter hC]
  exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr hR))

/-- Norm-squared iterate update formula
`X_{k+1} = X_k + (‖R_k‖ ^ 2 / Tr(((P_kᵀ ⋆ C) ⋆ P_k)^{(1)})) • P_k` for T-SPD `C`. -/
theorem algo1Iter_X_succ_eq_norm_sq {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C) (D X₁ : Tensor3 ℝ n l n₃) (k : ℕ) :
    (algo1Iter C D X₁ (k + 1)).X =
      (algo1Iter C D X₁ k).X +
        (‖(algo1Iter C D X₁ k).R‖ ^ 2 /
          firstSliceTrace
            (tProd (tProd (tTranspose (algo1Iter C D X₁ k).P) C)
              (algo1Iter C D X₁ k).P)) •
          (algo1Iter C D X₁ k).P := by
  rw [algo1Iter_succ, algo1Step_X, algo1StepSize_def,
    algo1Iter_firstSliceTrace_P_R_eq_norm_sq hC]

/-- Unconditional pairwise orthogonality of `{R_k}_{k ∈ ℕ}` and pairwise `C`-orthogonality of
`{P_k}_{k ∈ ℕ}` for T-SPD `C` and any initial tensor `X₁`. -/
theorem algo1Iter_isPairwiseOrthogonal {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C) (D X₁ : Tensor3 ℝ n l n₃) :
    IsPairwiseTOrthogonal (fun k ↦ (algo1Iter C D X₁ k).R) ∧
      IsPairwiseTCOrthogonal C (fun k ↦ (algo1Iter C D X₁ k).P) := by
  rw [isPairwiseTOrthogonal_iff, isPairwiseTCOrthogonal_iff]
  constructor
  · intro j k hjk
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact (algo1Iter_hs_invariants hC D X₁ k).1 j k hlt le_rfl
    · exact absurd rfl hjk
    · rw [real_inner_comm]
      exact (algo1Iter_hs_invariants hC D X₁ j).1 k j hgt le_rfl
  · intro j k hjk
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · exact (algo1Iter_hs_invariants hC D X₁ k).2.1 j k hlt le_rfl
    · exact absurd rfl hjk
    · rw [real_inner_comm, ← hC.isTSymmetric.inner_tProd_comm]
      exact (algo1Iter_hs_invariants hC D X₁ j).2.1 k j hgt le_rfl

/-- Active-prefix nonzero orthogonality and `C`-orthogonality: on any prefix `0, ..., m - 1` where
all residuals are nonzero, `{R_i}_{i < m}` is a finite orthogonal sequence of nonzero tensors and
`{P_i}_{i < m}` is a finite `C`-orthogonal sequence of nonzero tensors. -/
theorem algo1Iter_isFiniteOrthogonal_of_R_ne_zero {m n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C) (D X₁ : Tensor3 ℝ n l n₃)
    (hR : ∀ i : Fin m, (algo1Iter C D X₁ i).R ≠ 0) :
    IsFiniteOrthogonalTensorSeq (fun i : Fin m ↦ (algo1Iter C D X₁ i).R) ∧
      IsFiniteCOrthogonalTensorSeq C (fun i : Fin m ↦ (algo1Iter C D X₁ i).P) := by
  obtain ⟨hRR, hPP⟩ := algo1Iter_isPairwiseOrthogonal hC D X₁
  rw [isPairwiseTOrthogonal_iff] at hRR
  rw [isPairwiseTCOrthogonal_iff] at hPP
  rw [isFiniteOrthogonalTensorSeq_iff, isFiniteCOrthogonalTensorSeq_iff]
  refine ⟨⟨hR, fun j k hjk ↦ hRR j k (Fin.val_ne_of_ne hjk)⟩,
    ⟨fun i ↦ mt (algo1Iter_R_eq_zero_iff_P_eq_zero hC D X₁ i).mpr (hR i),
      fun j k hjk ↦ hPP j k (Fin.val_ne_of_ne hjk)⟩⟩

/-- Exact finite-step termination of the T-SPD conjugate gradient method: for T-SPD `C`, any right
hand side `D`, and any initial guess `X₁`, the residual vanishes and `C ⋆ X_N = D` holds in at
most `N = n * l * n₃` steps. -/
theorem algo1Iter_converges_at_most_dim {n l n₃ : ℕ}
    {C : Tensor3 ℝ n n n₃} (hC : IsTSymmPosDef C) (D X₁ : Tensor3 ℝ n l n₃) :
    (algo1Iter C D X₁ (n * l * n₃)).R = 0 ∧
      tProd C (algo1Iter C D X₁ (n * l * n₃)).X = D := by
  have hRN : (algo1Iter C D X₁ (n * l * n₃)).R = 0 := by
    by_contra hne
    have hall : ∀ i : Fin (n * l * n₃ + 1), (algo1Iter C D X₁ i).R ≠ 0 := by
      intro i hi0
      have hstat := algo1Iter_eq_of_R_eq_zero hi0 (Nat.le_of_lt_succ i.isLt)
      exact hne (by rw [hstat, hi0])
    have hfin := (algo1Iter_isFiniteOrthogonal_of_R_ne_zero hC D X₁ hall).1
    have hle := card_le_of_isFiniteOrthogonalTensorSeq _ hfin
    omega
  refine ⟨hRN, ?_⟩
  have hReq := algo1Iter_R_eq C D X₁ (n * l * n₃)
  rw [hRN] at hReq
  exact (sub_eq_zero.mp hReq.symm).symm

/-! ### Section 3.6: Concrete multi-slice T-SPD counterexample and `2 × 2 × 3` benchmark -/

/-- Row-sum vanishing `∑ m, F_n(k, m) = 0` for every nonzero frequency index `k ≠ 0` of the
unnormalized DFT matrix `dftMatrix n`. -/
private lemma sum_dftMatrix_row_eq_zero {n : ℕ} [NeZero n] {k : Fin n} (hk : k ≠ 0) :
    ∑ m : Fin n, dftMatrix n k m = 0 := by
  have h := congrFun (congrFun (dftMatrix_mul_conjTranspose_self n) k) 0
  have h0 : ∀ m : Fin n, (dftMatrix n)ᴴ m 0 = 1 := fun m ↦ by
    rw [Matrix.conjTranspose_apply, dftMatrix_apply]
    simp
  simp only [Matrix.mul_apply, h0, mul_one, Matrix.smul_apply, Matrix.one_apply, hk, ↓reduceIte,
    smul_zero] at h
  exact h

/-- Positive definiteness of the `2 × 2` Hermitian matrix with diagonal `a > 1` and off-diagonal
`1`. -/
private lemma posDef_two_by_two_diag_offDiag {a : ℝ} (ha : 1 < a) :
    (Matrix.of fun i j : Fin 2 ↦ if i = j then (a : ℂ) else 1).PosDef := by
  let B : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
  have hdecomp :
      (Matrix.of fun i j : Fin 2 ↦ if i = j then (a : ℂ) else 1) =
        ((a - 1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + Bᴴ * B := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply]
  rw [hdecomp]
  exact (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (sub_pos.mpr ha))).add_posSemidef
    (Matrix.posSemidef_conjTranspose_mul_self B)

/-- Concrete non-diagonal `2 × 2 × 2` T-symmetric positive definite tensor with frontal slice `0`
equal to `[[3, 1], [1, 3]]` and frontal slice `1` equal to `[[1, 0], [0, 1]]`. -/
def spdCounterexampleC : Tensor3 ℝ 2 2 2 :=
  tensor3OfSlices fun k ↦
    if (k : ℕ) = 0 then Matrix.of fun i j ↦ if i = j then 3 else 1
    else Matrix.of fun i j ↦ if i = j then 1 else 0
/-- Unfolding equation for `spdCounterexampleC`. -/
theorem spdCounterexampleC_def :
    spdCounterexampleC =
      tensor3OfSlices fun k ↦
        if (k : ℕ) = 0 then Matrix.of fun i j ↦ if i = j then 3 else 1
        else Matrix.of fun i j ↦ if i = j then 1 else 0 := by rfl

/-- Concrete nonzero `2 × 2 × 2` right-hand side tensor `D`. -/
def spdCounterexampleD : Tensor3 ℝ 2 2 2 :=
  tensor3OfFn fun i j k ↦ ((i : ℕ) + (j : ℕ) + (k : ℕ) + 1 : ℝ)
/-- Unfolding equation for `spdCounterexampleD`. -/
theorem spdCounterexampleD_def :
    spdCounterexampleD =
      tensor3OfFn fun i j k ↦ ((i : ℕ) + (j : ℕ) + (k : ℕ) + 1 : ℝ) := by rfl

/-- `spdCounterexampleC` is T-symmetric positive definite. -/
theorem isTSymmPosDef_spdCounterexampleC : IsTSymmPosDef spdCounterexampleC := by
  rw [isTSymmPosDef_iff]
  refine ⟨?_, ?_⟩
  · rw [isTSymmetric_iff]
    ext i j k
    rw [tTranspose_apply, spdCounterexampleC_def, tensor3OfSlices_apply, tensor3OfSlices_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  · intro k
    rw [fft3Real_def, frontalSlice_fft3_eq_sum, Fin.sum_univ_two]
    by_cases hk : k = 0
    · subst hk
      have hd0 : dftMatrix 2 0 0 = 1 := by rw [dftMatrix_apply]; simp
      have hd1 : dftMatrix 2 0 1 = 1 := by rw [dftMatrix_apply]; simp
      have hmat :
          dftMatrix 2 0 0 • frontalSlice (toComplex3 spdCounterexampleC) 0 +
              dftMatrix 2 0 1 • frontalSlice (toComplex3 spdCounterexampleC) 1 =
            Matrix.of fun i j : Fin 2 ↦ if i = j then (4 : ℂ) else 1 := by
        rw [hd0, hd1, one_smul, one_smul]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [spdCounterexampleC_def] <;> norm_num
      rw [hmat]
      exact posDef_two_by_two_diag_offDiag (by norm_num)
    · have hk1 : k = 1 := by omega
      subst hk1
      have hd0 : dftMatrix 2 1 0 = 1 := by rw [dftMatrix_apply]; simp
      have hsum := sum_dftMatrix_row_eq_zero (n := 2) (k := 1) (by decide)
      rw [Fin.sum_univ_two, hd0] at hsum
      have hd1 : dftMatrix 2 1 1 = -1 := by linear_combination hsum
      have hmat :
          dftMatrix 2 1 0 • frontalSlice (toComplex3 spdCounterexampleC) 0 +
              dftMatrix 2 1 1 • frontalSlice (toComplex3 spdCounterexampleC) 1 =
            Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℂ) else 1 := by
        rw [hd0, hd1, one_smul]
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [spdCounterexampleC_def] <;> norm_num
      rw [hmat]
      exact posDef_two_by_two_diag_offDiag (by norm_num)

/-- Concrete `2 × 2 × 2` T-SPD counterexample refuting infinite nonzero orthogonality of the
conjugate gradient residual and direction sequences for every initial guess `X₁`, and exhibiting
immediate `k = 0` vanishing when initialized at `X₁ = C⁻¹ ⋆ D`. -/
theorem errata_thm34_counterexample :
    IsTSymmPosDef spdCounterexampleC ∧
      frontalSlice spdCounterexampleC 0 0 1 ≠ 0 ∧
      frontalSlice spdCounterexampleC 1 ≠ 0 ∧
      spdCounterexampleD ≠ 0 ∧
      (∀ X₁ : Tensor3 ℝ 2 2 2,
        ¬ IsOrthogonalTensorSeq (fun k ↦ (algo1Iter spdCounterexampleC spdCounterexampleD X₁ k).R) ∧
          ¬ IsCOrthogonalTensorSeq spdCounterexampleC
              (fun k ↦ (algo1Iter spdCounterexampleC spdCounterexampleD X₁ k).P)) ∧
      (∃ X₁ : Tensor3 ℝ 2 2 2,
        ∀ k : ℕ,
          (algo1Iter spdCounterexampleC spdCounterexampleD X₁ k).R = 0 ∧
            (algo1Iter spdCounterexampleC spdCounterexampleD X₁ k).P = 0) := by
  have hC := isTSymmPosDef_spdCounterexampleC
  refine ⟨hC, ?_, ?_, ?_, ?_, ?_⟩
  · rw [frontalSlice_apply, spdCounterexampleC_def, tensor3OfSlices_apply]
    norm_num
  · intro h0
    have h10 := congrFun (congrFun h0 0) 0
    rw [frontalSlice_apply, spdCounterexampleC_def, tensor3OfSlices_apply] at h10
    norm_num at h10
  · intro hD0
    have h000 : spdCounterexampleD (0, 0, 0) = 0 := by rw [hD0]; rfl
    rw [spdCounterexampleD_def, tensor3OfFn_apply] at h000
    norm_num at h000
  · intro X₁
    exact ⟨not_isOrthogonalTensorSeq _, not_isCOrthogonalTensorSeq hC _⟩
  · refine ⟨tProd (tInv spdCounterexampleC) spdCounterexampleD, fun k ↦ ?_⟩
    have hR0 : (algo1Iter spdCounterexampleC spdCounterexampleD
        (tProd (tInv spdCounterexampleC) spdCounterexampleD) 0).R = 0 := by
      rw [algo1Iter_zero, algo1Init_R, tProd_assoc, hC.isTInvertible.tProd_tInv, tIdentity_tProd,
        sub_self]
    have hstat := algo1Iter_eq_of_R_eq_zero hR0 (Nat.zero_le k)
    have hRk : (algo1Iter spdCounterexampleC spdCounterexampleD
        (tProd (tInv spdCounterexampleC) spdCounterexampleD) k).R = 0 := by
      rw [hstat, hR0]
    exact ⟨hRk, algo1Iter_P_eq_zero_of_R_eq_zero hRk⟩

/-- Non-diagonal 3-slice T-symmetric positive definite `2 × 2 × 3` tensor with frontal slice `0`
equal to `[[4, 1], [1, 4]]` and frontal slices `1, 2` equal to `[[1, 0], [0, 1]]`. -/
def benchmarkSPD2x2x3C : Tensor3 ℝ 2 2 3 :=
  tensor3OfSlices fun k ↦
    if (k : ℕ) = 0 then Matrix.of fun i j ↦ if i = j then 4 else 1
    else Matrix.of fun i j ↦ if i = j then 1 else 0
/-- Unfolding equation for `benchmarkSPD2x2x3C`. -/
theorem benchmarkSPD2x2x3C_def :
    benchmarkSPD2x2x3C =
      tensor3OfSlices fun k ↦
        if (k : ℕ) = 0 then Matrix.of fun i j ↦ if i = j then 4 else 1
        else Matrix.of fun i j ↦ if i = j then 1 else 0 := by rfl

/-- Concrete nonzero `2 × 2 × 3` right-hand side tensor `D`. -/
def benchmarkSPD2x2x3D : Tensor3 ℝ 2 2 3 :=
  tensor3OfFn fun i j k ↦ ((i : ℕ) + 2 * (j : ℕ) + (k : ℕ) + 1 : ℝ)
/-- Unfolding equation for `benchmarkSPD2x2x3D`. -/
theorem benchmarkSPD2x2x3D_def :
    benchmarkSPD2x2x3D =
      tensor3OfFn fun i j k ↦ ((i : ℕ) + 2 * (j : ℕ) + (k : ℕ) + 1 : ℝ) := by rfl

/-- Multi-slice (`2 × 2 × 3`) intended-domain verification of `IsTSymmPosDef` and exact 12-step
conjugate gradient convergence from `X₁ = 0`. -/
theorem benchmark_spd_2x2x3 :
    IsTSymmPosDef benchmarkSPD2x2x3C ∧
      frontalSlice benchmarkSPD2x2x3C 1 ≠ 0 ∧
      (algo1Iter benchmarkSPD2x2x3C benchmarkSPD2x2x3D 0 0).R ≠ 0 ∧
      tProd benchmarkSPD2x2x3C (algo1Iter benchmarkSPD2x2x3C benchmarkSPD2x2x3D 0 12).X =
        benchmarkSPD2x2x3D := by
  have hC : IsTSymmPosDef benchmarkSPD2x2x3C := by
    rw [isTSymmPosDef_iff]
    refine ⟨?_, ?_⟩
    · rw [isTSymmetric_iff]
      ext i j k
      rw [tTranspose_apply, benchmarkSPD2x2x3C_def, tensor3OfSlices_apply, tensor3OfSlices_apply]
      fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
    · intro k
      have hs12 :
          frontalSlice (toComplex3 benchmarkSPD2x2x3C) 2 =
            frontalSlice (toComplex3 benchmarkSPD2x2x3C) 1 := by
        ext i j
        rw [frontalSlice_apply, frontalSlice_apply, toComplex3_apply, toComplex3_apply,
          benchmarkSPD2x2x3C_def, tensor3OfSlices_apply, tensor3OfSlices_apply]
        fin_cases i <;> fin_cases j <;> rfl
      rw [fft3Real_def, frontalSlice_fft3_eq_sum, Fin.sum_univ_three, hs12, add_assoc, ← add_smul]
      by_cases hk : k = 0
      · subst hk
        have hd0 : dftMatrix 3 0 0 = 1 := by rw [dftMatrix_apply]; simp
        have hd1 : dftMatrix 3 0 1 = 1 := by rw [dftMatrix_apply]; simp
        have hd2 : dftMatrix 3 0 2 = 1 := by rw [dftMatrix_apply]; simp
        have hmat :
            dftMatrix 3 0 0 • frontalSlice (toComplex3 benchmarkSPD2x2x3C) 0 +
                (dftMatrix 3 0 1 + dftMatrix 3 0 2) •
                  frontalSlice (toComplex3 benchmarkSPD2x2x3C) 1 =
              Matrix.of fun i j : Fin 2 ↦ if i = j then (6 : ℂ) else 1 := by
          rw [hd0, hd1, hd2, one_smul]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [benchmarkSPD2x2x3C_def] <;> norm_num
        rw [hmat]
        exact posDef_two_by_two_diag_offDiag (by norm_num)
      · have hd0 : dftMatrix 3 k 0 = 1 := by rw [dftMatrix_apply]; simp
        have hsum := sum_dftMatrix_row_eq_zero (n := 3) hk
        rw [Fin.sum_univ_three, hd0] at hsum
        have hd12 : dftMatrix 3 k 1 + dftMatrix 3 k 2 = -1 := by linear_combination hsum
        have hmat :
            dftMatrix 3 k 0 • frontalSlice (toComplex3 benchmarkSPD2x2x3C) 0 +
                (dftMatrix 3 k 1 + dftMatrix 3 k 2) •
                  frontalSlice (toComplex3 benchmarkSPD2x2x3C) 1 =
              Matrix.of fun i j : Fin 2 ↦ if i = j then (3 : ℂ) else 1 := by
          rw [hd0, hd12, one_smul]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [benchmarkSPD2x2x3C_def] <;> norm_num
        rw [hmat]
        exact posDef_two_by_two_diag_offDiag (by norm_num)
  refine ⟨hC, ?_, ?_, ?_⟩
  · intro h0
    have h10 := congrFun (congrFun h0 0) 0
    rw [frontalSlice_apply, benchmarkSPD2x2x3C_def, tensor3OfSlices_apply] at h10
    norm_num at h10
  · intro hR0
    rw [algo1Iter_zero, algo1Init_R, tProd_zero, sub_zero] at hR0
    have h000 : benchmarkSPD2x2x3D (0, 0, 0) = 0 := by rw [hR0]; rfl
    rw [benchmarkSPD2x2x3D_def, tensor3OfFn_apply] at h000
    norm_num at h000
  · exact (algo1Iter_converges_at_most_dim hC benchmarkSPD2x2x3D 0).2

end Papers.arxiv_2504_17861

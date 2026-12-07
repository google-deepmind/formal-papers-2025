module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabia Asghar, Qiyao Peng, Fred Vermolen,
   Cornelis Vuik, "On the Inversion of Polynomials of Discrete Laplace Matrices",
   arXiv:2511.19724 (arXiv:2511.19724v2), https://arxiv.org/abs/2511.19724, DOI:
   https://doi.org/10.1016/j.rinam.2026.100686. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19724.Dirichlet2D

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Time-Dependent Diffusion and Higher-Order Parabolic Discretizations via Eigenvalue Expansion

This module formalizes Section 4.4 (`Time Dependent Problems`, lines 586–663) of `Manuscript.tex`
(`arXiv:2511.19724v2`) inside `Papers.arxiv_2511_19724`:

1. **Semi-discrete parabolic ODE (`u'(t) + A u(t) = 0`)**: spectral solution `semiDiscreteHeatSol`,
   initial-data recovery `u(0) = u0`, componentwise `HasDerivAt`, and `weightedDot w` stability.
2. **Backward Euler integration (`(I + Δt A)^τ u^τ = u^0`)**: multi-step recursion, polynomial form
   `aeval A ((1 + C dt * X) ^ τ)` and binomial sum, eigenpair and scalar binomial identities,
   closed-form `backwardEulerSol`, `backwardEuler_solve_iff` (and SPD form), `weightedDot w` and
   `meanDot` entrywise inverses, energy non-increase, and `τ → ∞` decay to zero.
3. **Trapezoidal (Crank–Nicolson) integration**: factor commutativity, multi-step recursion,
   closed-form `crankNicolsonSol`, `crankNicolson_solve_iff`, unconditional `weightedDot w`
   stability, and `τ → ∞` decay to zero.
4. **1D and 2D second- and fourth-order PDE specializations**: 1D Dirichlet heat (`u_t - u_{xx}=0`),
   2D Dirichlet heat (`u_t - Δu = 0`) on `Fin N × Fin N` via `dirichlet2DGridMat`, and 2D
   fourth-order parabolic (`u_t - Δu + Δ²u = 0`) with `A + A ^ 2 = aeval A (X + X ^ 2)`, plus a
   `Fin 2` (`n = 2`, `h = 1 / 3`, `dt = 1 / 1000`, `u0 = 1`) non-vacuity witness.

## Main declarations

* `semiDiscreteHeatSol`, `semiDiscreteHeatSol_zero`, `hasDerivAt_semiDiscreteHeatSol`,
  `weightedDot_semiDiscreteHeatSol_le`.
* `backwardEuler_pow_mulVec_eq_init`, `backwardEuler_pow_eq_aeval`, `backwardEuler_pow_eq_sum`,
  `mulVec_backwardEuler_pow_of_mulVec_eq_smul`, `one_add_mul_pow_eq_sum`, `backwardEulerSol`,
  `posDef_backwardEuler_pow`, `backwardEuler_solve_iff`, `backwardEuler_solve_iff_of_pos`,
  `backwardEuler_pow_inv_apply`, `backwardEuler_pow_inv_apply_meanDot`,
  `weightedDot_backwardEulerSol_le`, `tendsto_backwardEulerSol_atTop`.
* `commute_crankNicolson_factors`, `crankNicolson_pow_mulVec_eq_init`, `crankNicolsonSol`,
  `crankNicolson_solve_iff`, `weightedDot_crankNicolsonSol_le`, `tendsto_crankNicolsonSol_atTop`.
* `dirichlet1D_heat_backwardEuler_ones_iff`, `dirichlet1D_heat_crankNicolson_ones_iff`,
  `tendsto_dirichlet1D_heat_atTop`, `dirichlet2D_heat_backwardEuler_ones_iff`,
  `dirichlet2D_heat_backwardEuler_inv_apply`, `tendsto_dirichlet2D_heat_atTop`,
  `dirichlet2D_fourthOrder_aeval`, `dirichlet2D_fourthOrder_backwardEuler_pow_eq_aeval`,
  `dirichlet2D_fourthOrder_backwardEuler_ones_iff`,
  `dirichlet2D_fourthOrder_backwardEuler_inv_apply`, `tendsto_dirichlet2D_fourthOrder_atTop`,
  `timeDependent_fin2_witness`.

## Source correspondence

* `Manuscript.tex` (`arXiv:2511.19724v2`, Section 4.4, `L586–663`):
  * Semi-discrete ODE (`L588–601`): `semiDiscreteHeatSol`, `semiDiscreteHeatSol_zero`,
    `hasDerivAt_semiDiscreteHeatSol`, `weightedDot_semiDiscreteHeatSol_le`.
  * Backward Euler (`L602–630`, `L642`): `backwardEuler_pow_mulVec_eq_init`,
    `backwardEuler_pow_eq_aeval`, `backwardEuler_pow_eq_sum`, `one_add_mul_pow_eq_sum`,
    `backwardEulerSol`, `backwardEuler_solve_iff`, `backwardEuler_pow_inv_apply`,
    `backwardEuler_pow_inv_apply_meanDot`, `tendsto_backwardEulerSol_atTop`.
  * Crank–Nicolson (`L631–635`): `crankNicolson_pow_mulVec_eq_init`, `crankNicolsonSol`,
    `crankNicolson_solve_iff`, `weightedDot_crankNicolsonSol_le`, `tendsto_crankNicolsonSol_atTop`.
  * 1D/2D second- and fourth-order PDEs (`L638–656`): `dirichlet1D_heat_backwardEuler_ones_iff`,
    `dirichlet2D_heat_backwardEuler_ones_iff`, `dirichlet2D_fourthOrder_backwardEuler_ones_iff`,
    `timeDependent_fin2_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_19724

open Matrix Polynomial

/-! ### 1. Orthonormal Parseval Helpers and Semi-Discrete Parabolic ODE -/

section SemiDiscreteODE

private lemma eq_sum_weightedDot_smul {n : Type*} [Fintype n] {w : ℝ} (hw : 0 < w)
    {v : n → n → ℝ} (hv_norm : ∀ j, weightedDot w (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0)) (b : n → ℝ) :
    b = ∑ j : n, weightedDot w b (v j) • v j := by
  have hv_ne : ∀ j, v j ≠ 0 := fun j hj0 ↦ by
    have h1 := hv_norm j
    rw [hj0, weightedDot_def, dotProduct_zero, mul_zero] at h1
    exact zero_ne_one h1
  refine (eq_sum_betaCoeff_smul hw hv_ne hv_orth b).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [betaCoeff_def, hv_norm j, div_one]

private lemma weightedDot_sum_smul_orthonormal {n : Type*} [Fintype n] {w : ℝ} {v : n → n → ℝ}
    (hv_norm : ∀ j, weightedDot w (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0)) (c d : n → ℝ) :
    weightedDot w (∑ j : n, c j • v j) (∑ k : n, d k • v k) = ∑ j : n, c j * d j := by
  rw [weightedDot_sum_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [weightedDot_comm, weightedDot_sum_left, Finset.sum_eq_single j]
  · rw [weightedDot_smul_left, weightedDot_smul_right, hv_norm j, mul_one, mul_comm]
  · intro k _ hkj
    rw [weightedDot_smul_left, weightedDot_smul_right, hv_orth hkj, mul_zero, mul_zero]
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

private lemma weightedDot_multiplier_sum_le {n : Type*} [Fintype n] {w : ℝ} (hw : 0 < w)
    {v : n → n → ℝ} (hv_norm : ∀ j, weightedDot w (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0))
    {μ : n → ℝ} (hμ : ∀ j, |μ j| ≤ 1) (u0 : n → ℝ) :
    weightedDot w (∑ j : n, (μ j * weightedDot w u0 (v j)) • v j)
        (∑ j : n, (μ j * weightedDot w u0 (v j)) • v j) ≤ weightedDot w u0 u0 := by
  rw [weightedDot_sum_smul_orthonormal hv_norm hv_orth]
  have hu0 : weightedDot w u0 u0 = ∑ j : n, weightedDot w u0 (v j) * weightedDot w u0 (v j) := by
    conv_lhs => rw [eq_sum_weightedDot_smul hw hv_norm hv_orth u0]
    exact weightedDot_sum_smul_orthonormal hv_norm hv_orth _ _
  rw [hu0]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hμ j)
  have hsq : μ j * μ j ≤ 1 := by nlinarith
  nlinarith [mul_self_nonneg (weightedDot w u0 (v j))]

private lemma tendsto_sum_zero {α ι : Type*} (l : Filter α) (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ j ∈ s, Filter.Tendsto (f j) l (nhds 0)) :
    Filter.Tendsto (fun x ↦ ∑ j ∈ s, f j x) l (nhds 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      simpa only [add_zero] using
        (hf a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Continuous-time spectral solution `u(t) = ∑ j, (exp(-t λ_j) (u_0, v_j)_w) • v_j` of
`u'(t) + A u(t) = 0`. -/
noncomputable def semiDiscreteHeatSol {n : Type*} [Fintype n] (w : ℝ) (v : n → n → ℝ)
    (lam : n → ℝ) (u0 : n → ℝ) (t : ℝ) : n → ℝ :=
  ∑ j : n, (Real.exp (-t * lam j) * weightedDot w u0 (v j)) • v j

/-- Definitional unfolding of `semiDiscreteHeatSol`. -/
theorem semiDiscreteHeatSol_def {n : Type*} [Fintype n] (w : ℝ) (v : n → n → ℝ)
    (lam u0 : n → ℝ) : semiDiscreteHeatSol w v lam u0 =
      fun t ↦ ∑ j : n, (Real.exp (-t * lam j) * weightedDot w u0 (v j)) • v j := by
  rfl

/-- Evaluation formula for `semiDiscreteHeatSol` at time `t`. -/
@[simp, grind =]
theorem semiDiscreteHeatSol_apply {n : Type*} [Fintype n] (w : ℝ) (v : n → n → ℝ)
    (lam u0 : n → ℝ) (t : ℝ) : semiDiscreteHeatSol w v lam u0 t =
      ∑ j : n, (Real.exp (-t * lam j) * weightedDot w u0 (v j)) • v j := by
  rfl

/-- Initial condition recovery `semiDiscreteHeatSol w v lam u0 0 = u0` for a
`weightedDot w`-orthonormal family `v`. -/
theorem semiDiscreteHeatSol_zero {n : Type*} [Fintype n] {w : ℝ} (hw : 0 < w) {v : n → n → ℝ}
    (hv_norm : ∀ j, weightedDot w (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0)) (lam u0 : n → ℝ) :
    semiDiscreteHeatSol w v lam u0 0 = u0 := by
  rw [semiDiscreteHeatSol_apply]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  exact (eq_sum_weightedDot_smul hw hv_norm hv_orth u0).symm

/-- Componentwise ODE `u_i'(t) = -(A *ᵥ u(t))_i` (`u'(t) + A u(t) = 0`) for `semiDiscreteHeatSol`
whenever `A *ᵥ v j = lam j • v j`. -/
theorem hasDerivAt_semiDiscreteHeatSol {n : Type*} [Fintype n] {A : Matrix n n ℝ} (w : ℝ)
    {v : n → n → ℝ} {lam : n → ℝ} (heig : ∀ j, A *ᵥ v j = lam j • v j)
    (u0 : n → ℝ) (t : ℝ) (i : n) :
    HasDerivAt (fun s ↦ semiDiscreteHeatSol w v lam u0 s i)
      (-(A *ᵥ semiDiscreteHeatSol w v lam u0 t) i) t := by
  have hfun : (fun s ↦ semiDiscreteHeatSol w v lam u0 s i) =
      fun s ↦ ∑ j : n, (Real.exp (-s * lam j) * weightedDot w u0 (v j)) * v j i := by
    ext s
    simp only [semiDiscreteHeatSol_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  have hterm : ∀ j ∈ (Finset.univ : Finset n),
      HasDerivAt (fun s ↦ (Real.exp (-s * lam j) * weightedDot w u0 (v j)) * v j i)
        (-(lam j * Real.exp (-t * lam j) * weightedDot w u0 (v j) * v j i)) t := by
    intro j _
    have hlin : HasDerivAt (fun s : ℝ ↦ -s * lam j) (-1 * lam j) t :=
      ((hasDerivAt_id' t).neg).mul_const (lam j)
    convert ((hlin.exp.mul_const (weightedDot w u0 (v j))).mul_const (v j i)) using 1
    ring
  have hAu : -(A *ᵥ semiDiscreteHeatSol w v lam u0 t) i =
      ∑ j : n, -(lam j * Real.exp (-t * lam j) * weightedDot w u0 (v j) * v j i) := by
    rw [semiDiscreteHeatSol_apply, mulVec_sum, Finset.sum_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mulVec_smul, heig j, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [hAu]
  exact HasDerivAt.fun_sum hterm

/-- Energy non-increase in `weightedDot w` for `semiDiscreteHeatSol` (`0 ≤ t`, `0 ≤ lam j`). -/
theorem weightedDot_semiDiscreteHeatSol_le {n : Type*} [Fintype n] {w : ℝ} (hw : 0 < w)
    {v : n → n → ℝ} (hv_norm : ∀ j, weightedDot w (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0))
    {lam : n → ℝ} (hlam : ∀ j, 0 ≤ lam j) (u0 : n → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    weightedDot w (semiDiscreteHeatSol w v lam u0 t) (semiDiscreteHeatSol w v lam u0 t) ≤
      weightedDot w u0 u0 := by
  rw [semiDiscreteHeatSol_apply]
  refine weightedDot_multiplier_sum_le hw hv_norm hv_orth (fun j ↦ ?_) u0
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith [hlam j]

end SemiDiscreteODE

/-! ### 2. Backward Euler Time Integration -/

section BackwardEuler

/-- Multi-step Backward Euler recursion: `(1 + dt • A) *ᵥ u (s + 1) = u s` for `s < τ` implies
`((1 + dt • A) ^ τ) *ᵥ u τ = u 0`. -/
theorem backwardEuler_pow_mulVec_eq_init {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] {A : Matrix n n R} {dt : R} {u : ℕ → n → R} {τ : ℕ}
    (hstep : ∀ s < τ, (1 + dt • A) *ᵥ u (s + 1) = u s) :
    ((1 + dt • A) ^ τ) *ᵥ u τ = u 0 := by
  induction τ with
  | zero => simp
  | succ τ ih =>
      rw [pow_succ, ← mulVec_mulVec, hstep τ (Nat.lt_succ_self τ)]
      exact ih fun s hs ↦ hstep s (Nat.lt_succ_of_lt hs)

/-- Matrix-polynomial form `(1 + dt • A) ^ τ = aeval A ((1 + C dt * X) ^ τ)`. -/
theorem backwardEuler_pow_eq_aeval {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (A : Matrix n n R) (dt : R) (τ : ℕ) :
    (1 + dt • A) ^ τ = Polynomial.aeval A ((1 + Polynomial.C dt * Polynomial.X) ^ τ) := by
  rw [map_pow, map_add, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul]

/-- Binomial matrix-polynomial expansion `(1 + dt • A) ^ τ = ∑ i ≤ τ, (choose τ i * dt^i) • A^i`. -/
theorem backwardEuler_pow_eq_sum {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (dt : ℝ) (τ : ℕ) :
    (1 + dt • A) ^ τ = ∑ i ∈ Finset.range (τ + 1), ((τ.choose i : ℝ) * dt ^ i) • A ^ i := by
  rw [add_comm (1 : Matrix n n ℝ) (dt • A), Commute.add_pow (Commute.one_right (dt • A)) τ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_pow, Matrix.mul_one, smul_pow, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

/-- Eigenpair preservation `((1 + dt • A) ^ τ) *ᵥ v = ((1 + dt * lam) ^ τ) • v`. -/
theorem mulVec_backwardEuler_pow_of_mulVec_eq_smul {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] {A : Matrix n n R} {v : n → R} {lam : R}
    (heig : A *ᵥ v = lam • v) (dt : R) (τ : ℕ) :
    ((1 + dt • A) ^ τ) *ᵥ v = ((1 + dt * lam) ^ τ) • v := by
  rw [backwardEuler_pow_eq_aeval, mulVec_aeval_of_mulVec_eq_smul heig]
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]

/-- Scalar binomial expansion of `(1 + dt * lam) ^ τ`. -/
theorem one_add_mul_pow_eq_sum (dt lam : ℝ) (τ : ℕ) :
    (1 + dt * lam) ^ τ = ∑ i ∈ Finset.range (τ + 1), (τ.choose i : ℝ) * dt ^ i * lam ^ i := by
  rw [add_comm 1 (dt * lam), add_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_pow, mul_one, mul_pow]
  ring

/-- Closed-form spectral Backward Euler solution `∑ j, ((u_0, v_j)_w / (1 + dt * λ_j)^τ) • v_j`. -/
noncomputable def backwardEulerSol {n : Type*} [Fintype n] (w : ℝ) (v : n → n → ℝ)
    (lam : n → ℝ) (dt : ℝ) (u0 : n → ℝ) (τ : ℕ) : n → ℝ :=
  ∑ j : n, (weightedDot w u0 (v j) / (1 + dt * lam j) ^ τ) • v j

/-- Definitional unfolding of `backwardEulerSol`. -/
theorem backwardEulerSol_def {n : Type*} [Fintype n] (w : ℝ) (v : n → n → ℝ)
    (lam : n → ℝ) (dt : ℝ) (u0 : n → ℝ) : backwardEulerSol w v lam dt u0 =
      fun τ ↦ ∑ j : n, (weightedDot w u0 (v j) / (1 + dt * lam j) ^ τ) • v j := by
  rfl

/-- Evaluation formula for `backwardEulerSol` at time step `τ`. -/
@[simp, grind =]
theorem backwardEulerSol_apply {n : Type*} [Fintype n] (w : ℝ) (v : n → n → ℝ)
    (lam : n → ℝ) (dt : ℝ) (u0 : n → ℝ) (τ : ℕ) : backwardEulerSol w v lam dt u0 τ =
      ∑ j : n, (weightedDot w u0 (v j) / (1 + dt * lam j) ^ τ) • v j := by
  rfl

/-- Positive definiteness of `((1 + dt • A) ^ τ)` for SPD `A` and `0 ≤ dt`. -/
theorem posDef_backwardEuler_pow {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.PosDef) {dt : ℝ} (hdt : 0 ≤ dt) (τ : ℕ) :
    ((1 + dt • A) ^ τ).PosDef := by
  rw [backwardEuler_pow_eq_aeval]
  refine (posDef_aeval_iff_eigenvalues_pos hA.isHermitian _).mpr fun i ↦ ?_
  have hlam : 0 < hA.isHermitian.eigenvalues i := hA.eigenvalues_pos i
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  exact pow_pos (by nlinarith) τ

/-- Unique solution equivalence `((1 + dt • A) ^ τ) *ᵥ x = u0 ↔ x = backwardEulerSol ...`. -/
theorem backwardEuler_solve_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {w : ℝ} (hw : 0 < w) {v : n → n → ℝ}
    (hv_norm : ∀ j, weightedDot w (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0))
    {lam : n → ℝ} (heig : ∀ j, A *ᵥ v j = lam j • v j)
    {dt : ℝ} (hden : ∀ j, 1 + dt * lam j ≠ 0) (u0 : n → ℝ) (τ : ℕ) (x : n → ℝ) :
    ((1 + dt • A) ^ τ) *ᵥ x = u0 ↔ x = backwardEulerSol w v lam dt u0 τ := by
  rw [backwardEulerSol_apply]
  exact solve_eq_iff_of_weightedDot_orthonormal hw hv_norm hv_orth
    (fun j ↦ mulVec_backwardEuler_pow_of_mulVec_eq_smul (heig j) dt τ)
    (fun j ↦ pow_ne_zero τ (hden j)) u0 x

/-- Positive-eigenvalue specialization of `backwardEuler_solve_iff` for `0 ≤ dt` and `0 < lam j`. -/
theorem backwardEuler_solve_iff_of_pos {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {w : ℝ} (hw : 0 < w) {v : n → n → ℝ}
    (hv_norm : ∀ j, weightedDot w (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0))
    {lam : n → ℝ} (heig : ∀ j, A *ᵥ v j = lam j • v j) (hlam : ∀ j, 0 < lam j)
    {dt : ℝ} (hdt : 0 ≤ dt) (u0 : n → ℝ) (τ : ℕ) (x : n → ℝ) :
    ((1 + dt • A) ^ τ) *ᵥ x = u0 ↔ x = backwardEulerSol w v lam dt u0 τ :=
  backwardEuler_solve_iff hw hv_norm hv_orth heig (fun j ↦ by nlinarith [hlam j]) u0 τ x

/-- Entrywise inverse of `(1 + dt • A) ^ τ` for a `weightedDot w`-orthonormal eigenbasis. -/
theorem backwardEuler_pow_inv_apply {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {w : ℝ} (hw : 0 < w) {v : n → n → ℝ}
    (hv_norm : ∀ j, weightedDot w (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0))
    {lam : n → ℝ} (heig : ∀ j, A *ᵥ v j = lam j • v j)
    {dt : ℝ} (hden : ∀ j, 1 + dt * lam j ≠ 0) (τ : ℕ) (i k : n) :
    (((1 + dt • A) ^ τ)⁻¹) i k = ∑ j : n, (v j k / (w * (1 + dt * lam j) ^ τ)) * v j i :=
  inv_apply_eq_sum_of_weightedDot_orthonormal hw hv_norm hv_orth
    (fun j ↦ mulVec_backwardEuler_pow_of_mulVec_eq_smul (heig j) dt τ)
    (fun j ↦ pow_ne_zero τ (hden j)) i k

/-- Specialization of `backwardEuler_pow_inv_apply` to `meanDot` (`w = |n|`). -/
theorem backwardEuler_pow_inv_apply_meanDot {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} {v : n → n → ℝ} (hv_norm : ∀ j, meanDot (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ meanDot (v i) (v j) = 0))
    {lam : n → ℝ} (heig : ∀ j, A *ᵥ v j = lam j • v j)
    {dt : ℝ} (hden : ∀ j, 1 + dt * lam j ≠ 0) (τ : ℕ) (i k : n) :
    (((1 + dt • A) ^ τ)⁻¹) i k =
      ∑ j : n, (v j k / ((Fintype.card n : ℝ) * (1 + dt * lam j) ^ τ)) * v j i := by
  have hw_norm : ∀ j, weightedDot (Fintype.card n : ℝ) (v j) (v j) = 1 := fun j ↦ by
    simpa only [meanDot_def] using hv_norm j
  have hw_orth : Pairwise (fun a b ↦ weightedDot (Fintype.card n : ℝ) (v a) (v b) = 0) :=
    fun a b hab ↦ by simpa only [meanDot_def] using hv_orth hab
  exact backwardEuler_pow_inv_apply (by positivity) hw_norm hw_orth heig hden τ i k

/-- Unconditional `weightedDot w` energy non-increase for `backwardEulerSol` (`0 ≤ dt`, `0 ≤ λ`). -/
theorem weightedDot_backwardEulerSol_le {n : Type*} [Fintype n] {w : ℝ} (hw : 0 < w)
    {v : n → n → ℝ} (hv_norm : ∀ j, weightedDot w (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0))
    {lam : n → ℝ} (hlam : ∀ j, 0 ≤ lam j) {dt : ℝ} (hdt : 0 ≤ dt) (u0 : n → ℝ) (τ : ℕ) :
    weightedDot w (backwardEulerSol w v lam dt u0 τ) (backwardEulerSol w v lam dt u0 τ) ≤
      weightedDot w u0 u0 := by
  have hrew : backwardEulerSol w v lam dt u0 τ =
      ∑ j : n, ((1 / (1 + dt * lam j) ^ τ) * weightedDot w u0 (v j)) • v j := by
    rw [backwardEulerSol_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [one_div_mul_eq_div]
  rw [hrew]
  refine weightedDot_multiplier_sum_le hw hv_norm hv_orth (fun j ↦ ?_) u0
  have h1 : 1 ≤ (1 + dt * lam j) ^ τ := one_le_pow₀ (by nlinarith [hlam j])
  rw [abs_of_pos (by positivity)]
  exact div_le_one_of_le₀ h1 (by positivity)

/-- Asymptotic decay `backwardEulerSol w v lam dt u0 τ i → 0` as `τ → ∞` (`0 < dt`, `0 < λ_j`). -/
theorem tendsto_backwardEulerSol_atTop {n : Type*} [Fintype n] (w : ℝ) (v : n → n → ℝ)
    {lam : n → ℝ} (hlam : ∀ j, 0 < lam j) {dt : ℝ} (hdt : 0 < dt) (u0 : n → ℝ) (i : n) :
    Filter.Tendsto (fun τ : ℕ ↦ backwardEulerSol w v lam dt u0 τ i) Filter.atTop (nhds 0) := by
  have hfun : (fun τ : ℕ ↦ backwardEulerSol w v lam dt u0 τ i) =
      fun τ ↦ ∑ j : n, ((1 / (1 + dt * lam j)) ^ τ * weightedDot w u0 (v j)) * v j i := by
    ext τ
    simp only [backwardEulerSol_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [one_div, inv_pow, div_eq_inv_mul]
  rw [hfun]
  refine tendsto_sum_zero Filter.atTop Finset.univ fun j _ ↦ ?_
  have hgt : 1 < 1 + dt * lam j := by nlinarith [hlam j]
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    ((div_lt_one (by linarith)).mpr hgt)
  simpa only [zero_mul] using (hpow.mul_const (weightedDot w u0 (v j))).mul_const (v j i)

end BackwardEuler

/-! ### 3. Trapezoidal (Crank–Nicolson) Time Integration -/

section CrankNicolson

/-- Commutativity of the Crank–Nicolson factors `1 + c • A` and `1 - c • A`. -/
theorem commute_crankNicolson_factors {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] (A : Matrix n n R) (c : R) :
    Commute ((1 : Matrix n n R) + c • A) ((1 : Matrix n n R) - c • A) :=
  Commute.add_left (Commute.one_left _)
    (Commute.sub_right (Commute.one_right _) ((Commute.refl A).smul_left c |>.smul_right c))

/-- Multi-step Crank–Nicolson recursion `((1 + (dt/2)•A)^τ) *ᵥ u τ = ((1 - (dt/2)•A)^τ) *ᵥ u 0`. -/
theorem crankNicolson_pow_mulVec_eq_init {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {dt : ℝ} {u : ℕ → n → ℝ} {τ : ℕ}
    (hstep : ∀ s < τ, (1 + (dt / 2) • A) *ᵥ u (s + 1) = (1 - (dt / 2) • A) *ᵥ u s) :
    ((1 + (dt / 2) • A) ^ τ) *ᵥ u τ = ((1 - (dt / 2) • A) ^ τ) *ᵥ u 0 := by
  let L : Matrix n n ℝ := 1 + (dt / 2) • A
  let M : Matrix n n ℝ := 1 - (dt / 2) • A
  have hcomm : Commute L M := commute_crankNicolson_factors A (dt / 2)
  change (L ^ τ) *ᵥ u τ = (M ^ τ) *ᵥ u 0
  induction τ with
  | zero => simp
  | succ τ ih =>
      calc
        (L ^ (τ + 1)) *ᵥ u (τ + 1)
            = (L ^ τ) *ᵥ (L *ᵥ u (τ + 1)) := by rw [pow_succ, mulVec_mulVec]
        _ = (L ^ τ) *ᵥ (M *ᵥ u τ) := by rw [hstep τ (Nat.lt_succ_self τ)]
        _ = (M * L ^ τ) *ᵥ u τ := by rw [mulVec_mulVec, (hcomm.pow_left τ).eq]
        _ = M *ᵥ ((M ^ τ) *ᵥ u 0) := by
            rw [← mulVec_mulVec, ih fun s hs ↦ hstep s (Nat.lt_succ_of_lt hs)]
        _ = (M ^ (τ + 1)) *ᵥ u 0 := by rw [mulVec_mulVec, ← pow_succ']

/-- Closed-form spectral Crank–Nicolson solution at time step `τ`. -/
noncomputable def crankNicolsonSol {n : Type*} [Fintype n] (w : ℝ) (v : n → n → ℝ)
    (lam : n → ℝ) (dt : ℝ) (u0 : n → ℝ) (τ : ℕ) : n → ℝ :=
  ∑ j : n, (((1 - dt * lam j / 2) / (1 + dt * lam j / 2)) ^ τ * weightedDot w u0 (v j)) • v j

/-- Definitional unfolding of `crankNicolsonSol`. -/
theorem crankNicolsonSol_def {n : Type*} [Fintype n] (w : ℝ) (v : n → n → ℝ)
    (lam : n → ℝ) (dt : ℝ) (u0 : n → ℝ) : crankNicolsonSol w v lam dt u0 = fun τ ↦
      ∑ j : n,
        (((1 - dt * lam j / 2) / (1 + dt * lam j / 2)) ^ τ * weightedDot w u0 (v j)) • v j := by
  rfl

/-- Evaluation formula for `crankNicolsonSol` at time step `τ`. -/
@[simp, grind =]
theorem crankNicolsonSol_apply {n : Type*} [Fintype n] (w : ℝ) (v : n → n → ℝ)
    (lam : n → ℝ) (dt : ℝ) (u0 : n → ℝ) (τ : ℕ) : crankNicolsonSol w v lam dt u0 τ =
      ∑ j : n,
        (((1 - dt * lam j / 2) / (1 + dt * lam j / 2)) ^ τ * weightedDot w u0 (v j)) • v j := by
  rfl

/-- Equivalence characterizing solutions of the `τ`-step Crank–Nicolson system via
`crankNicolsonSol`. -/
theorem crankNicolson_solve_iff {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {w : ℝ} (hw : 0 < w) {v : n → n → ℝ}
    (hv_norm : ∀ j, weightedDot w (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0))
    {lam : n → ℝ} (heig : ∀ j, A *ᵥ v j = lam j • v j)
    {dt : ℝ} (hden : ∀ j, 1 + dt * lam j / 2 ≠ 0) (u0 : n → ℝ) (τ : ℕ) (x : n → ℝ) :
    ((1 + (dt / 2) • A) ^ τ) *ᵥ x = ((1 - (dt / 2) • A) ^ τ) *ᵥ u0 ↔
      x = crankNicolsonSol w v lam dt u0 τ := by
  have heig_L : ∀ j, ((1 + (dt / 2) • A) ^ τ) *ᵥ v j = ((1 + dt * lam j / 2) ^ τ) • v j :=
    fun j ↦ by
      simpa only [div_mul_eq_mul_div] using
        mulVec_backwardEuler_pow_of_mulVec_eq_smul (heig j) (dt / 2) τ
  have heig_M : ∀ j, ((1 - (dt / 2) • A) ^ τ) *ᵥ v j = ((1 - dt * lam j / 2) ^ τ) • v j :=
    fun j ↦ by
      have hsub : (1 : Matrix n n ℝ) - (dt / 2) • A = 1 + (-(dt / 2)) • A := by
        rw [neg_smul, sub_eq_add_neg]
      have h := mulVec_backwardEuler_pow_of_mulVec_eq_smul (heig j) (-(dt / 2)) τ
      have hsc : 1 + -(dt / 2) * lam j = 1 - dt * lam j / 2 := by ring
      rwa [← hsub, hsc] at h
  have hden_pow : ∀ j, (1 + dt * lam j / 2) ^ τ ≠ 0 := fun j ↦ pow_ne_zero τ (hden j)
  have hrhs_exp : ((1 - (dt / 2) • A) ^ τ) *ᵥ u0 =
      ∑ k : n, ((1 - dt * lam k / 2) ^ τ * weightedDot w u0 (v k)) • v k := by
    conv_lhs => rw [eq_sum_weightedDot_smul hw hv_norm hv_orth u0]
    rw [mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mulVec_smul, heig_M k, smul_smul, mul_comm]
  rw [solve_eq_iff_of_weightedDot_orthonormal hw hv_norm hv_orth heig_L hden_pow,
    crankNicolsonSol_apply]
  refine Iff.of_eq (congrArg (x = ·) (Finset.sum_congr rfl fun j _ ↦ ?_))
  have hdot : weightedDot w (((1 - (dt / 2) • A) ^ τ) *ᵥ u0) (v j) =
      (1 - dt * lam j / 2) ^ τ * weightedDot w u0 (v j) := by
    rw [hrhs_exp, weightedDot_sum_left, Finset.sum_eq_single j]
    · rw [weightedDot_smul_left, hv_norm j, mul_one]
    · intro k _ hkj
      rw [weightedDot_smul_left, hv_orth hkj, mul_zero]
    · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
  rw [hdot, div_pow, div_mul_eq_mul_div]

/-- Unconditional `weightedDot w` stability of `crankNicolsonSol` for `0 ≤ dt` and `0 ≤ lam j`. -/
theorem weightedDot_crankNicolsonSol_le {n : Type*} [Fintype n] {w : ℝ} (hw : 0 < w)
    {v : n → n → ℝ} (hv_norm : ∀ j, weightedDot w (v j) (v j) = 1)
    (hv_orth : Pairwise (fun i j ↦ weightedDot w (v i) (v j) = 0))
    {lam : n → ℝ} (hlam : ∀ j, 0 ≤ lam j) {dt : ℝ} (hdt : 0 ≤ dt) (u0 : n → ℝ) (τ : ℕ) :
    weightedDot w (crankNicolsonSol w v lam dt u0 τ) (crankNicolsonSol w v lam dt u0 τ) ≤
      weightedDot w u0 u0 := by
  rw [crankNicolsonSol_apply]
  refine weightedDot_multiplier_sum_le hw hv_norm hv_orth (fun j ↦ ?_) u0
  let s : ℝ := dt * lam j / 2
  have hs : 0 ≤ s := div_nonneg (mul_nonneg hdt (hlam j)) zero_le_two
  have hden_pos : 0 < 1 + s := by linarith
  have habs_div : |(1 - s) / (1 + s)| ≤ 1 := by
    rw [abs_div, abs_of_pos hden_pos]
    exact (div_le_one hden_pos).mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) habs_div

/-- Asymptotic decay `crankNicolsonSol w v lam dt u0 τ i → 0` as `τ → ∞` (`0 < dt`, `0 < λ_j`). -/
theorem tendsto_crankNicolsonSol_atTop {n : Type*} [Fintype n] (w : ℝ) (v : n → n → ℝ)
    {lam : n → ℝ} (hlam : ∀ j, 0 < lam j) {dt : ℝ} (hdt : 0 < dt) (u0 : n → ℝ) (i : n) :
    Filter.Tendsto (fun τ : ℕ ↦ crankNicolsonSol w v lam dt u0 τ i) Filter.atTop (nhds 0) := by
  have hfun : (fun τ : ℕ ↦ crankNicolsonSol w v lam dt u0 τ i) = fun τ ↦
      ∑ j : n, (((1 - dt * lam j / 2) / (1 + dt * lam j / 2)) ^ τ *
        weightedDot w u0 (v j)) * v j i := by
    ext τ
    simp only [crankNicolsonSol_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun]
  refine tendsto_sum_zero Filter.atTop Finset.univ fun j _ ↦ ?_
  let s : ℝ := dt * lam j / 2
  have hs : 0 < s := div_pos (mul_pos hdt (hlam j)) zero_lt_two
  have hden_pos : 0 < 1 + s := by linarith
  have habs_lt : |(1 - s) / (1 + s)| < 1 := by
    rw [abs_div, abs_of_pos hden_pos]
    exact (div_lt_one hden_pos).mpr (abs_lt.mpr ⟨by linarith, by linarith⟩)
  have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs_lt
  simpa only [zero_mul] using (hpow.mul_const (weightedDot w u0 (v j))).mul_const (v j i)

end CrankNicolson

/-! ### 4. Concrete 1D and 2D Second- and Fourth-Order Parabolic Specializations -/

section ConcretePDEs

/-- Backward Euler solution characterization for the 1D Dirichlet heat equation (`u0 = 1`). -/
theorem dirichlet1D_heat_backwardEuler_ones_iff (n : ℕ) {h : ℝ} (hh : h = 1 / ((n : ℝ) + 1))
    {dt : ℝ} (hdt : 0 < dt) (τ : ℕ) (x : Fin n → ℝ) :
    ((1 + dt • Matrix.dirichletLaplacian1D n h) ^ τ) *ᵥ x = (fun _ ↦ 1) ↔
      x = backwardEulerSol ((n : ℝ) + 1) (dirichlet1DProjectedMode n h)
        (dirichlet1DEig n h) dt (fun _ ↦ 1) τ :=
  backwardEuler_solve_iff_of_pos (by positivity)
    (weightedDot_dirichlet1DProjectedMode_self n hh)
    (pairwise_weightedDot_dirichlet1DProjectedMode n hh)
    (mulVec_dirichletLaplacian1D_projectedMode n hh)
    (fun j ↦ (dirichlet1DEig_pos_and_lt n hh j).1) hdt.le (fun _ ↦ 1) τ x

/-- Crank–Nicolson solution characterization for the 1D Dirichlet heat equation (`u0 = 1`). -/
theorem dirichlet1D_heat_crankNicolson_ones_iff (n : ℕ) {h : ℝ} (hh : h = 1 / ((n : ℝ) + 1))
    {dt : ℝ} (hdt : 0 < dt) (τ : ℕ) (x : Fin n → ℝ) :
    ((1 + (dt / 2) • Matrix.dirichletLaplacian1D n h) ^ τ) *ᵥ x =
        ((1 - (dt / 2) • Matrix.dirichletLaplacian1D n h) ^ τ) *ᵥ (fun _ ↦ 1) ↔
      x = crankNicolsonSol ((n : ℝ) + 1) (dirichlet1DProjectedMode n h)
        (dirichlet1DEig n h) dt (fun _ ↦ 1) τ :=
  crankNicolson_solve_iff (by positivity)
    (weightedDot_dirichlet1DProjectedMode_self n hh)
    (pairwise_weightedDot_dirichlet1DProjectedMode n hh)
    (mulVec_dirichletLaplacian1D_projectedMode n hh)
    (fun j ↦ by linarith [mul_pos hdt (dirichlet1DEig_pos_and_lt n hh j).1]) (fun _ ↦ 1) τ x

/-- Asymptotic `τ → ∞` decay for 1D Backward Euler and Crank–Nicolson heat solutions (`u0 = 1`). -/
theorem tendsto_dirichlet1D_heat_atTop (n : ℕ) {h : ℝ} (hh : h = 1 / ((n : ℝ) + 1))
    {dt : ℝ} (hdt : 0 < dt) (i : Fin n) :
    Filter.Tendsto
        (fun τ : ℕ ↦ backwardEulerSol ((n : ℝ) + 1) (dirichlet1DProjectedMode n h)
          (dirichlet1DEig n h) dt (fun _ ↦ 1) τ i) Filter.atTop (nhds 0) ∧
      Filter.Tendsto
        (fun τ : ℕ ↦ crankNicolsonSol ((n : ℝ) + 1) (dirichlet1DProjectedMode n h)
          (dirichlet1DEig n h) dt (fun _ ↦ 1) τ i) Filter.atTop (nhds 0) :=
  ⟨tendsto_backwardEulerSol_atTop ((n : ℝ) + 1) (dirichlet1DProjectedMode n h)
      (fun j ↦ (dirichlet1DEig_pos_and_lt n hh j).1) hdt (fun _ ↦ 1) i,
    tendsto_crankNicolsonSol_atTop ((n : ℝ) + 1) (dirichlet1DProjectedMode n h)
      (fun j ↦ (dirichlet1DEig_pos_and_lt n hh j).1) hdt (fun _ ↦ 1) i⟩

/-- Closed-form Backward Euler solution for the 2D Dirichlet heat equation (`u0 = 1`). -/
theorem dirichlet2D_heat_backwardEuler_ones_iff (N : ℕ) {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1))
    {dt : ℝ} (hdt : 0 < dt) (τ : ℕ) (x : Fin N × Fin N → ℝ) :
    ((1 + dt • dirichlet2DGridMat N h) ^ τ) *ᵥ x = (fun _ ↦ 1) ↔
      x = backwardEulerSol (((N : ℝ) + 1) ^ 2) (dirichlet2DProjectedMode N h)
        (dirichlet2DEig N h) dt (fun _ ↦ 1) τ :=
  backwardEuler_solve_iff_of_pos (by positivity) (weightedDot_dirichlet2DProjectedMode_self N hh)
    (pairwise_weightedDot_dirichlet2DProjectedMode N hh)
    (mulVec_dirichlet2DGridMat_projectedMode N hh) (fun j ↦ (dirichlet2DEig_pos_and_lt N hh j).1)
    hdt.le (fun _ ↦ 1) τ x

/-- Entrywise inverse of `((1 + dt • A) ^ τ)` for the 2D discrete Dirichlet Laplacian `A`. -/
theorem dirichlet2D_heat_backwardEuler_inv_apply (N : ℕ) {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1))
    {dt : ℝ} (hdt : 0 ≤ dt) (τ : ℕ) (i k : Fin N × Fin N) :
    (((1 + dt • dirichlet2DGridMat N h) ^ τ)⁻¹) i k =
      ∑ j : Fin N × Fin N,
        (dirichlet2DProjectedMode N h j k /
          ((((N : ℝ) + 1) ^ 2) * (1 + dt * dirichlet2DEig N h j) ^ τ)) *
          dirichlet2DProjectedMode N h j i :=
  backwardEuler_pow_inv_apply (by positivity) (weightedDot_dirichlet2DProjectedMode_self N hh)
    (pairwise_weightedDot_dirichlet2DProjectedMode N hh)
    (mulVec_dirichlet2DGridMat_projectedMode N hh)
    (fun j ↦ by nlinarith [(dirichlet2DEig_pos_and_lt N hh j).1]) τ i k

/-- Asymptotic `τ → ∞` decay to zero for the 2D Dirichlet heat Backward Euler solution. -/
theorem tendsto_dirichlet2D_heat_atTop (N : ℕ) {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1))
    {dt : ℝ} (hdt : 0 < dt) (i : Fin N × Fin N) :
    Filter.Tendsto
      (fun τ : ℕ ↦ backwardEulerSol (((N : ℝ) + 1) ^ 2) (dirichlet2DProjectedMode N h)
        (dirichlet2DEig N h) dt (fun _ ↦ 1) τ i) Filter.atTop (nhds 0) :=
  tendsto_backwardEulerSol_atTop (((N : ℝ) + 1) ^ 2) (dirichlet2DProjectedMode N h)
    (fun j ↦ (dirichlet2DEig_pos_and_lt N hh j).1) hdt (fun _ ↦ 1) i

/-- Polynomial identity `A + A ^ 2 = aeval A (X + X ^ 2)` for `u_t - Δu + Δ²u = 0`. -/
theorem dirichlet2D_fourthOrder_aeval {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    A + A ^ 2 = Polynomial.aeval A (Polynomial.X + Polynomial.X ^ 2 : Polynomial ℝ) := by
  rw [map_add, map_pow, Polynomial.aeval_X]

/-- Polynomial form `(1 + dt • (A + A ^ 2)) ^ τ = aeval A ((1 + C dt * (X + X ^ 2)) ^ τ)`. -/
theorem dirichlet2D_fourthOrder_backwardEuler_pow_eq_aeval {n : Type*} [Fintype n]
    [DecidableEq n] (A : Matrix n n ℝ) (dt : ℝ) (τ : ℕ) :
    (1 + dt • (A + A ^ 2)) ^ τ = Polynomial.aeval A
      ((1 + Polynomial.C dt * (Polynomial.X + Polynomial.X ^ 2 : Polynomial ℝ)) ^ τ) := by
  rw [map_pow, map_add, map_one, map_mul, Polynomial.aeval_C, ← dirichlet2D_fourthOrder_aeval,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, Matrix.one_mul]

private lemma mulVec_fourthOrder_dirichlet2DProjectedMode (N : ℕ) {h : ℝ}
    (hh : h = 1 / ((N : ℝ) + 1)) (j : Fin N × Fin N) :
    let A := dirichlet2DGridMat N h
    (A + A ^ 2) *ᵥ dirichlet2DProjectedMode N h j =
      (dirichlet2DEig N h j + dirichlet2DEig N h j ^ 2) • dirichlet2DProjectedMode N h j := by
  intro A
  rw [dirichlet2D_fourthOrder_aeval,
    mulVec_aeval_of_mulVec_eq_smul (mulVec_dirichlet2DGridMat_projectedMode N hh j)]
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]

/-- Closed-form Backward Euler solution for the 2D fourth-order parabolic equation
`u_t - Δu + Δ²u = 0` (`u0 = 1`), with amplification factors `(1 + dt * (λ_j + λ_j²))^τ`. -/
theorem dirichlet2D_fourthOrder_backwardEuler_ones_iff (N : ℕ) {h : ℝ}
    (hh : h = 1 / ((N : ℝ) + 1)) {dt : ℝ} (hdt : 0 < dt) (τ : ℕ) (x : Fin N × Fin N → ℝ) :
    let A := dirichlet2DGridMat N h
    ((1 + dt • (A + A ^ 2)) ^ τ) *ᵥ x = (fun _ ↦ 1) ↔
      x = backwardEulerSol (((N : ℝ) + 1) ^ 2) (dirichlet2DProjectedMode N h)
        (fun j ↦ dirichlet2DEig N h j + dirichlet2DEig N h j ^ 2) dt (fun _ ↦ 1) τ := by
  intro A
  exact backwardEuler_solve_iff_of_pos (by positivity)
    (weightedDot_dirichlet2DProjectedMode_self N hh)
    (pairwise_weightedDot_dirichlet2DProjectedMode N hh)
    (mulVec_fourthOrder_dirichlet2DProjectedMode N hh)
    (fun j ↦ by have := (dirichlet2DEig_pos_and_lt N hh j).1; positivity) hdt.le (fun _ ↦ 1) τ x

/-- Entrywise inverse of `((1 + dt • (A + A ^ 2)) ^ τ)` for the 2D fourth-order parabolic PDE. -/
theorem dirichlet2D_fourthOrder_backwardEuler_inv_apply (N : ℕ) {h : ℝ}
    (hh : h = 1 / ((N : ℝ) + 1)) {dt : ℝ} (hdt : 0 ≤ dt) (τ : ℕ) (i k : Fin N × Fin N) :
    let A := dirichlet2DGridMat N h
    (((1 + dt • (A + A ^ 2)) ^ τ : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ)⁻¹) i k =
      ∑ j : Fin N × Fin N,
        (dirichlet2DProjectedMode N h j k /
          ((((N : ℝ) + 1) ^ 2) *
            (1 + dt * (dirichlet2DEig N h j + dirichlet2DEig N h j ^ 2)) ^ τ)) *
          dirichlet2DProjectedMode N h j i := by
  intro A
  exact backwardEuler_pow_inv_apply (by positivity)
    (weightedDot_dirichlet2DProjectedMode_self N hh)
    (pairwise_weightedDot_dirichlet2DProjectedMode N hh)
    (mulVec_fourthOrder_dirichlet2DProjectedMode N hh)
    (fun j ↦ by
      have hpos := (dirichlet2DEig_pos_and_lt N hh j).1
      have hsum : 0 < dirichlet2DEig N h j + dirichlet2DEig N h j ^ 2 := by positivity
      nlinarith) τ i k

/-- Asymptotic `τ → ∞` decay to zero for the 2D fourth-order parabolic Backward Euler solution. -/
theorem tendsto_dirichlet2D_fourthOrder_atTop (N : ℕ) {h : ℝ} (hh : h = 1 / ((N : ℝ) + 1))
    {dt : ℝ} (hdt : 0 < dt) (i : Fin N × Fin N) :
    Filter.Tendsto
      (fun τ : ℕ ↦ backwardEulerSol (((N : ℝ) + 1) ^ 2) (dirichlet2DProjectedMode N h)
        (fun j ↦ dirichlet2DEig N h j + dirichlet2DEig N h j ^ 2) dt (fun _ ↦ 1) τ i)
      Filter.atTop (nhds 0) :=
  tendsto_backwardEulerSol_atTop (((N : ℝ) + 1) ^ 2) (dirichlet2DProjectedMode N h)
    (fun j ↦ by have := (dirichlet2DEig_pos_and_lt N hh j).1; positivity) hdt (fun _ ↦ 1) i

end ConcretePDEs

/-! ### 5. Non-Vacuity Witness (`n = 2, h = 1 / 3, dt = 1 / 1000`) -/

section Witness

/-- Concrete `Fin 2` non-vacuity witness (`n = 2`, `h = 1 / 3`, `dt = 1 / 1000`, `u0 = 1`)
verifying positive definiteness and single-step Backward Euler (`1000 / 1009`) and Crank–Nicolson
(`1991 / 2009`) spectral evaluations. -/
theorem timeDependent_fin2_witness :
    (∀ τ : ℕ, ((1 + (1 / 1000 : ℝ) • Matrix.dirichletLaplacian1D 2 (1 / 3)) ^ τ).PosDef) ∧
      backwardEulerSol 3 (dirichlet1DProjectedMode 2 (1 / 3))
          (dirichlet1DEig 2 (1 / 3)) (1 / 1000) (fun _ ↦ 1) 1 = (fun _ ↦ 1000 / 1009) ∧
      crankNicolsonSol 3 (dirichlet1DProjectedMode 2 (1 / 3))
          (dirichlet1DEig 2 (1 / 3)) (1 / 1000) (fun _ ↦ 1) 1 = (fun _ ↦ 1991 / 2009) := by
  have hh : (1 / 3 : ℝ) = 1 / (((2 : ℕ) : ℝ) + 1) := by norm_num
  have hh_ne : (1 / 3 : ℝ) ≠ 0 := by norm_num
  have hdt : (0 : ℝ) < 1 / 1000 := by norm_num
  have hpd : ∀ τ : ℕ,
      ((1 + (1 / 1000 : ℝ) • Matrix.dirichletLaplacian1D 2 (1 / 3)) ^ τ).PosDef :=
    fun τ ↦ posDef_backwardEuler_pow (Matrix.posDef_dirichletLaplacian1D 2 hh_ne) hdt.le τ
  have hbe_eq : ((1 + (1 / 1000 : ℝ) • Matrix.dirichletLaplacian1D 2 (1 / 3)) ^ 1) *ᵥ
      (fun _ : Fin 2 ↦ (1000 / 1009 : ℝ)) = (fun _ ↦ 1) := by
    ext i
    fin_cases i <;>
      norm_num [pow_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply]
  have hcn_eq : ((1 + ((1 / 1000 : ℝ) / 2) • Matrix.dirichletLaplacian1D 2 (1 / 3)) ^ 1) *ᵥ
        (fun _ : Fin 2 ↦ (1991 / 2009 : ℝ)) =
      ((1 - ((1 / 1000 : ℝ) / 2) • Matrix.dirichletLaplacian1D 2 (1 / 3)) ^ 1) *ᵥ
        (fun _ ↦ 1) := by
    ext i
    fin_cases i <;>
      norm_num [pow_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply]
  have hbe := (dirichlet1D_heat_backwardEuler_ones_iff 2 hh hdt 1
    (fun _ ↦ 1000 / 1009)).mp hbe_eq
  have hcn := (dirichlet1D_heat_crankNicolson_ones_iff 2 hh hdt 1
    (fun _ ↦ 1991 / 2009)).mp hcn_eq
  have h3 : (((2 : ℕ) : ℝ) + 1) = 3 := by norm_num
  rw [h3] at hbe hcn
  exact ⟨hpd, hbe.symm, hcn.symm⟩

end Witness

end Papers.arxiv_2511_19724

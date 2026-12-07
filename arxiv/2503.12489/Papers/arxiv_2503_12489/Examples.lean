module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Shakouri, Henk J. van Waarde, M. Kanat
   Camlibel, "A new perspective on Willems' fundamental lemma: Universality of persistently
   exciting inputs", arXiv:2503.12489 (v2), https://arxiv.org/abs/2503.12489v2, DOI:
   https://doi.org/10.1109/LCSYS.2025.3576276. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_12489.MainResults

/-!
# Numerical and Analytic Examples

This module formalizes the three illustrative examples from Shakouri, van Waarde, and Camlibel
(`arXiv:2503.12489v2`):

1. **Example 2 (`\label{ex:1}`, Section II)**: a `2`-state SISO system `(A, B, C, D)` with
   `A = [[0, 1], [0, 0]]`, `B = [[0], [1]]`, `C = [[1, 0]]`, `D = 0` and length-`3` input
   `u = (1, 0, 0)`: `(A, B)` is controllable (`example1_isControllable`), for every initial state
   `x₀ ∈ ℝ²` the depth-`1` input-output Hankel span recovers the entire `1`-restricted behavior
   (`example1_ioHankelSpan_eq_ltiBehavior`), yet `u` is not persistently exciting of order `3`
   (`example1_not_isPersistentlyExciting`).
2. **Example 7 (`\label{ex:sec:V-2}`, Section V, Table 2)**: the `n = 3, m = 2, L = 1, T = 8`
   input signal from Table 2 is not persistently exciting of order `4`
   (`exampleV2_not_isPersistentlyExciting`), and admits a controllable `(A, B)` and state
   trajectory `x_[0,7]` whose stacked input-state Hankel matrix has rank strictly less than `5`
   (`exampleV2_exists_rank_deficient_trajectory`).
3. **Example 8 (`\label{ex:sec:V-1}`, Section V, Table 1, Figure 1)**: the `n = 1, m = 2, L = 2,
   T = 7` input signal from Table 1 is not persistently exciting of order `3`
   (`exampleV1_not_isPersistentlyExciting`), the red-dot system `a = -0.9262, b₁ = -0.3273,
   b₂ = -0.3356` is controllable (`exampleV1_redDot_isControllable`), there exists a controllable
   pair `(A, B)` and trajectory `x_[0,5]` with rank strictly less than `5`
   (`exampleV1_exists_rank_deficient_trajectory`), and in contrast to the single-input case
   `m = 1`, controllable multi-input pairs such as `a = 0, b = [1, 0]` yield full row rank `5`
   (`exampleV1_full_rank_witness`).

## Main declarations

- `Papers.arxiv_2503_12489.example1A`, `Papers.arxiv_2503_12489.example1B`,
  `Papers.arxiv_2503_12489.example1C`, `Papers.arxiv_2503_12489.example1D`,
  `Papers.arxiv_2503_12489.example1Input`, `Papers.arxiv_2503_12489.example1_isControllable`,
  `Papers.arxiv_2503_12489.example1_ioHankelSpan_eq_ltiBehavior`,
  `Papers.arxiv_2503_12489.example1_not_isPersistentlyExciting`.
- `Papers.arxiv_2503_12489.exampleV2Input`,
  `Papers.arxiv_2503_12489.exampleV2_not_isPersistentlyExciting`,
  `Papers.arxiv_2503_12489.exampleV2_exists_rank_deficient_trajectory`.
- `Papers.arxiv_2503_12489.exampleV1Input`,
  `Papers.arxiv_2503_12489.exampleV1_not_isPersistentlyExciting`,
  `Papers.arxiv_2503_12489.exampleV1_redDot_isControllable`,
  `Papers.arxiv_2503_12489.exampleV1_exists_rank_deficient_trajectory`,
  `Papers.arxiv_2503_12489.exampleV1_full_rank_witness`.

## Source correspondence

- `root.tex`, Section II:
  `example1A`, `example1B`, `example1C`, `example1D`, `example1Input`,
  `example1_isControllable`, `example1_ioHankelSpan_eq_ltiBehavior`,
  `example1_not_isPersistentlyExciting`.
- `root.tex`, Section V (`\label{ex:sec:V-2}`, Table 2):
  `exampleV2Input`, `exampleV2_not_isPersistentlyExciting`,
  `exampleV2_exists_rank_deficient_trajectory`.
- `root.tex`, Section V (`\label{ex:sec:V-1}`, Table 1, Fig. 1):
  `exampleV1Input`, `exampleV1_not_isPersistentlyExciting`, `exampleV1_redDot_isControllable`,
  `exampleV1_exists_rank_deficient_trajectory`, `exampleV1_full_rank_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_12489

open Matrix PaperLib.Matrix

/-! ### Example 2: Non-necessity of persistency of excitation for a system -/

section Example1

/-- State transition matrix `A = [[0, 1], [0, 0]]` in Example `\label{ex:1}`. -/
def example1A : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Input matrix `B = [[0], [1]]` in Example `\label{ex:1}`. -/
def example1B : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 1 then 1 else 0

/-- Output matrix `C = [[1, 0]]` in Example `\label{ex:1}`. -/
def example1C : Matrix (Fin 1) (Fin 2) ℝ :=
  Matrix.of fun _ j ↦ if j = 0 then 1 else 0

/-- Feedthrough matrix `D = 0` in Example `\label{ex:1}`. -/
def example1D : Matrix (Fin 1) (Fin 1) ℝ := 0

/-- Length-`3` input signal `u(0) = 1, u(1) = u(2) = 0` in Example `\label{ex:1}`. -/
def example1Input : Fin 3 → Fin 1 → ℝ :=
  fun t _ ↦ if t = 0 then 1 else 0

/-- The system `(example1A, example1B)` in Example `\label{ex:1}` is controllable. -/
theorem example1_isControllable : IsControllable example1A example1B := by
  have h1 : example1A = upperShiftMatrix 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [example1A, upperShiftMatrix_apply]
  have h2 : example1B = Matrix.replicateCol (Fin 1) (lastCoordVec 2 (by omega)) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [example1B, lastCoordVec_def]
  have hJ : jordanShiftMatrix 2 0 = upperShiftMatrix 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h1, h2, ← hJ]
  exact isControllable_jordanShiftMatrix (by omega) 0

/-- For every initial condition `x₀ : Fin 2 → ℝ`, the depth-`1` input-output Hankel span of
`(example1Input, y)` in Example `\label{ex:1}` equals `ltiBehavior example1A example1B example1C
example1D 1`. -/
theorem example1_ioHankelSpan_eq_ltiBehavior (x₀ : Fin 2 → ℝ) :
    let u_ext : ℕ → Fin 1 → ℝ := fun t ↦ if ht : t < 3 then example1Input ⟨t, ht⟩ else 0
    let y : Fin 3 → Fin 1 → ℝ :=
      fun t ↦ ltiOutput example1A example1B example1C example1D x₀ u_ext t
    ioHankelSpan 1 (by omega) example1Input y =
      ltiBehavior example1A example1B example1C example1D 1 := by
  intro u_ext y
  refine le_antisymm ?_ ?_
  · refine ioHankelSpan_le_ltiBehavior ?_ (by omega)
    exact stackTraj_mem_ltiBehavior_iff.mpr ⟨x₀, fun k ↦ by
      simp only [y, ltiOutput_apply]
      rfl⟩
  · rintro ⟨u_s, y_s⟩ _
    rw [mem_ioHankelSpan_iff]
    let α : ℝ := u_s (0, 0)
    let β : ℝ := y_s (0, 0)
    let g : Fin 3 → ℝ := ![α, 0, β - x₀ 0 * α]
    have hy0 : y 0 0 = x₀ 0 := by
      simp [y, ltiOutput_apply, example1C, example1D, Matrix.mulVec, dotProduct]
    have hy2 : y 2 0 = 1 := by
      simp [y, ltiOutput_apply, controlTrajectory_succ, controlTrajectory_zero, example1A,
        example1B, example1C, example1D, u_ext, example1Input, Matrix.mulVec, dotProduct]
    refine ⟨g, ?_, ?_⟩
    · ext ⟨i, a⟩
      fin_cases i
      fin_cases a
      simp [Matrix.mulVec, dotProduct, g, α, example1Input]
    · ext ⟨i, a⟩
      fin_cases i
      fin_cases a
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hankelMatrix_apply, g, hy0, hy2, β, α]

/-- The input signal `example1Input` in Example `\label{ex:1}` is not persistently exciting of
order `3`. -/
theorem example1_not_isPersistentlyExciting : ¬ IsPersistentlyExciting 3 example1Input := by
  intro hPE
  have hb := hPE.length_bound
  simp at hb

end Example1

/-! ### Example 7: Multi-input signal of length `8` (Table 2) -/

section ExampleV2

/-- Input signal `u : Fin 8 → Fin 2 → ℝ` given in Table 2 of Example `\label{ex:sec:V-2}`. -/
def exampleV2Input : Fin 8 → Fin 2 → ℝ :=
  ![![-0.46, 1.86], ![-1.09, -0.87], ![0.90, -1.42], ![1.38, 1.06],
    ![1.24, 1.60], ![1.54, -1.94], ![0.22, 1.11], ![-1.68, -1.03]]

/-- `exampleV2Input` is not persistently exciting of order `n + L = 3 + 1 = 4`. -/
theorem exampleV2_not_isPersistentlyExciting : ¬ IsPersistentlyExciting 4 exampleV2Input := by
  intro hPE
  have hb := hPE.length_bound
  simp [Fintype.card_fin] at hb

/-- By Lemma `\label{lem:henk}`, there exists a controllable pair `(A, B)` of dimensions `(3, 2)`
and a state trajectory `x_[0,7]` whose stacked input-state Hankel matrix has rank strictly less
than `5`. -/
theorem exampleV2_exists_rank_deficient_trajectory :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 2) ℝ)
      (x : Fin 8 → Fin 3 → ℝ),
      IsControllable A B ∧
      (stackTraj exampleV2Input, stackTraj x) ∈
        ltiBehavior A B (1 : Matrix (Fin 3) (Fin 3) ℝ) (0 : Matrix (Fin 3) (Fin 2) ℝ) 8 ∧
      (stateInputHankelMatrix 1 (by omega) exampleV2Input x).rank < 5 := by
  obtain ⟨A, B, x, v, w, hctrl, hx, hw_ne, horth⟩ :=
    exists_rank_deficient_state_of_not_isPersistentlyExciting (n := 3) (m := 2) (T := 8) (L := 1)
      (by omega) (by omega) (by omega) (by omega) exampleV2Input
      exampleV2_not_isPersistentlyExciting
  refine ⟨A, B, x, hctrl, by simpa using hx, ?_⟩
  have hcomb_ne : Sum.elim v (fun q : Fin 1 × Fin 3 ↦ w q.2) ≠ 0 := by
    intro h0
    apply hw_ne
    ext r
    exact congrFun h0 (Sum.inr (0, r))
  have hlt := rank_lt_card_of_vecMul_eq_zero hcomb_ne horth
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hlt
  omega

end ExampleV2

/-! ### Example 8: Single-state multi-input system (Table 1 & Fig. 1) -/

section ExampleV1

/-- Input signal `u : Fin 7 → Fin 2 → ℝ` given in Table 1 of Example `\label{ex:sec:V-1}`. -/
def exampleV1Input : Fin 7 → Fin 2 → ℝ :=
  ![![-1.24, 0.67], ![0.35, 0.70], ![-0.56, 0.48], ![1.24, -1.92],
    ![-1.66, 1.90], ![0.61, -1.08], ![-0.39, -1.51]]

/-- `exampleV1Input` is not persistently exciting of order `n + L = 1 + 2 = 3`. -/
theorem exampleV1_not_isPersistentlyExciting : ¬ IsPersistentlyExciting 3 exampleV1Input := by
  intro hPE
  have hb := hPE.length_bound
  simp [Fintype.card_fin] at hb

/-- The red-dot system `a = -0.9262`, `b = [-0.3273, -0.3356]` in Example `\label{ex:sec:V-1}` is
controllable. -/
theorem exampleV1_redDot_isControllable :
    IsControllable (Matrix.of fun _ _ : Fin 1 ↦ (-0.9262 : ℝ))
      (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (-0.3273 : ℝ) else -0.3356) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -0.9262
  let B : Matrix (Fin 1) (Fin 2) ℝ :=
    Matrix.of fun _ j ↦ if j = 0 then (-0.3273 : ℝ) else -0.3356
  rw [isControllable_iff, Submodule.eq_top_iff']
  intro x
  have hmem0 := pow_mul_mulVec_mem_reachableSubmodule (A := A) (B := B) 0
    (fun j : Fin 2 ↦ if j = 0 then (-0.3273 : ℝ)⁻¹ * x 0 else 0)
  have heq : ((A ^ 0 * B) *ᵥ fun j : Fin 2 ↦ if j = 0 then (-0.3273 : ℝ)⁻¹ * x 0 else 0) = x := by
    ext i
    fin_cases i
    norm_num [A, B, Matrix.mulVec, dotProduct]
    ring
  rwa [heq] at hmem0

/-- By Lemma `\label{lem:henk}`, there exists a controllable pair `(A, B)` of dimensions `(1, 2)`
and a trajectory `x_[0,5]` for `exampleV1Input` whose stacked input-state Hankel matrix has rank
strictly less than `5`. -/
theorem exampleV1_exists_rank_deficient_trajectory :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (B : Matrix (Fin 1) (Fin 2) ℝ)
      (x : Fin 6 → Fin 1 → ℝ),
      IsControllable A B ∧
      (stackTraj (fun t : Fin 6 ↦ exampleV1Input ⟨(t : ℕ), by omega⟩), stackTraj x) ∈
        ltiBehavior A B (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 2) ℝ) 6 ∧
      (stateInputHankelMatrix 2 (by omega) exampleV1Input x).rank < 5 := by
  obtain ⟨A, B, x, v, w, hctrl, hx, hw_ne, horth⟩ :=
    exists_rank_deficient_state_of_not_isPersistentlyExciting (n := 1) (m := 2) (T := 7) (L := 2)
      (by omega) (by omega) (by omega) (by omega) exampleV1Input
      exampleV1_not_isPersistentlyExciting
  refine ⟨A, B, x, hctrl, hx, ?_⟩
  have hcomb_ne : Sum.elim v (fun q : Fin 1 × Fin 1 ↦ w q.2) ≠ 0 := by
    intro h0
    apply hw_ne
    ext r
    exact congrFun h0 (Sum.inr (0, r))
  have hlt := rank_lt_card_of_vecMul_eq_zero hcomb_ne horth
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hlt
  omega

/-- Contrast with the single-input case: for the controllable multi-input
system `a = 0, b = [1, 0]` starting at `x(0) = 0`, the stacked input-state Hankel matrix for
`exampleV1Input` has full row rank `5`. -/
theorem exampleV1_full_rank_witness :
    let A : Matrix (Fin 1) (Fin 1) ℝ := 0
    let B : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
    let x : Fin 6 → Fin 1 → ℝ :=
      fun t _ ↦ if (t : ℕ) = 0 then 0 else exampleV1Input ⟨(t : ℕ) - 1, by omega⟩ 0
    IsControllable A B ∧
      (stackTraj (fun t : Fin 6 ↦ exampleV1Input ⟨(t : ℕ), by omega⟩), stackTraj x) ∈
        ltiBehavior A B (1 : Matrix (Fin 1) (Fin 1) ℝ) (0 : Matrix (Fin 1) (Fin 2) ℝ) 6 ∧
      (stateInputHankelMatrix 2 (by omega) exampleV1Input x).rank = 5 := by
  intro A B x
  refine ⟨?_, ?_, ?_⟩
  · rw [isControllable_iff, Submodule.eq_top_iff']
    intro z
    have hmem0 := pow_mul_mulVec_mem_reachableSubmodule (A := A) (B := B) 0
      (fun j : Fin 2 ↦ if j = 0 then z 0 else 0)
    have heq : ((A ^ 0 * B) *ᵥ fun j : Fin 2 ↦ if j = 0 then z 0 else 0) = z := by
      ext i
      fin_cases i
      simp [A, B, Matrix.mulVec, dotProduct]
    rwa [heq] at hmem0
  · refine stackTraj_mem_ltiBehavior_iff.mpr ⟨0, fun t ↦ ?_⟩
    rcases t with ⟨t, ht⟩
    cases t with
    | zero =>
      ext i
      fin_cases i
      simp [x, ltiOutput_apply]
    | succ t =>
      ext i
      fin_cases i
      simp [A, B, x, ltiOutput_apply, controlTrajectory_succ, Matrix.mulVec, dotProduct,
        show t < 6 by omega, show t + 1 < 6 by omega]
  · let M := stateInputHankelMatrix 2 (by omega) exampleV1Input x
    have hinj : Function.Injective M.vecMul := by
      rw [show M.vecMul = M.vecMulLinear from rfl,
        ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      rw [Matrix.vecMulLinear_apply] at hv
      have h0 := congrFun hv 0
      have h1 := congrFun hv 1
      have h2 := congrFun hv 2
      have h3 := congrFun hv 3
      have h4 := congrFun hv 4
      norm_num [M, Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
        Fin.sum_univ_two, Fin.sum_univ_one, stateInputHankelMatrix_apply_inl,
        stateInputHankelMatrix_apply_inr, hankelMatrix_apply, Pi.zero_apply, x,
        exampleV1Input] at h0 h1 h2 h3 h4
      ext s
      rcases s with ⟨i, a⟩ | ⟨k, r⟩
      · fin_cases i <;> fin_cases a <;>
          simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply] <;> linarith
      · fin_cases k
        fin_cases r
        simp only [Fin.zero_eta, Pi.zero_apply]
        linarith
    have hker_bot : LinearMap.ker Mᵀ.mulVecLin = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      apply hinj
      dsimp only
      rw [Matrix.zero_vecMul, ← Matrix.mulVec_transpose, ← mulVecLin_apply]
      exact hv
    have hrn := LinearMap.finrank_range_add_finrank_ker Mᵀ.mulVecLin
    rw [hker_bot, finrank_bot, add_zero, Module.finrank_fintype_fun_eq_card] at hrn
    have htr : M.rank = Module.finrank ℝ (LinearMap.range Mᵀ.mulVecLin) := by
      rw [← Matrix.rank_transpose, Matrix.rank]
    simp only [M, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hrn htr ⊢
    omega

end ExampleV1

end Papers.arxiv_2503_12489

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rolando Rubilar-Torrealba, Lisandro Fermin, and Soledad Torres, "Modeling Maximum drawdown Records
with Piecewise Deterministic Markov Processe in Capital Markets", arXiv:2503.23221 (v1),
https://arxiv.org/abs/2503.23221. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Matrix Exponential ODE Solvers and PDMP Generator Matrices (`arXiv:2503.23221`, §3)

Provides entrywise differentiation of the real matrix exponential `t ↦ NormedSpace.exp (t • A)`,
Duhamel's variation-of-parameters formula for forced linear ODE systems
`\partial_t y(t) = A y(t) + b(t)`, closed-form solutions for constant and affine-coupled forcing,
and diagonal-dominance / irreducibility invertibility criteria for PDMP moment generator matrices
`pdmpLinearMatrix lam Q w = Λ Q diag(w) - Λ` (`B = Λ Q (I - M) - Λ` and
`H = Λ Q (I - 2M + M₂) - Λ`).
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators Matrix NNReal Topology

namespace Papers.arxiv_2503_23221

/-! ### 1. Entrywise Derivative and Semigroup Identities for Matrix Exponentials -/

section MatrixExpCalculus

private noncomputable def matrixOpExp {K : Type*} [Fintype K] [DecidableEq K]
    (M : Matrix K K ℝ) : Matrix K K ℝ :=
  open scoped Matrix.Norms.Operator in NormedSpace.exp M

section
open scoped Matrix.Norms.Operator

private noncomputable def matrixEntryOpCLM {K : Type*} [Fintype K]
    (i j : K) : Matrix K K ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun N ↦ N i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun N ↦ by
      rw [Real.norm_eq_abs, one_mul]
      exact Matrix.norm_apply_le_linfty_opNorm N i j)

end

@[simp]
private lemma matrixEntryOpCLM_apply {K : Type*} [Fintype K]
    (i j : K) (N : Matrix K K ℝ) : matrixEntryOpCLM i j N = N i j := rfl

private lemma matrixOpExp_eq {K : Type*} [Fintype K] [DecidableEq K]
    (M : Matrix K K ℝ) : matrixOpExp M = NormedSpace.exp M := by
  open scoped Matrix.Norms.Operator in
  have hsum_op := NormedSpace.expSeries_hasSum_exp_of_mem_ball' (𝕂 := ℝ) M
    ((NormedSpace.expSeries_radius_eq_top ℝ (Matrix K K ℝ)).symm ▸ edist_lt_top _ _)
  have hsum_pi :
      HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) • M ^ n) (matrixOpExp M) := by
    change HasSum (fun n : ℕ ↦ fun i j ↦ (((Nat.factorial n : ℝ)⁻¹) • M ^ n) i j)
      (fun i j ↦ matrixOpExp M i j)
    rw [Pi.hasSum]
    intro i
    rw [Pi.hasSum]
    intro j
    open scoped Matrix.Norms.Operator in
    have hmap := hsum_op.map (matrixEntryOpCLM i j).toAddMonoidHom
      (matrixEntryOpCLM i j).continuous
    convert hmap using 1
    · ext n
      rfl
    · rfl
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℝ)]
  exact hsum_pi.tsum_eq.symm

/-- Entrywise derivative of the matrix exponential `u ↦ exp(u • A)` on `ℝ`:
`(d/du) (exp(u • A))_{ij} = (A * exp(t • A))_{ij}` at `u = t`. -/
theorem hasDerivAt_matrix_exp_entry {K : Type*} [Fintype K] [DecidableEq K]
    (A : Matrix K K ℝ) (t : ℝ) (i j : K) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A) i j)
      ((A * NormedSpace.exp (t • A)) i j) t := by
  open scoped Matrix.Norms.Operator in
  have h1 := (matrixEntryOpCLM i j).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t)
  have h2 : HasDerivAt (fun u : ℝ ↦ matrixOpExp (u • A) i j)
      ((A * matrixOpExp (t • A)) i j) t := by
    convert h1 using 1
    · ext u
      rfl
    · rfl
  simpa only [matrixOpExp_eq] using h2

/-- Entrywise continuity of `u ↦ exp(u • A)` on `ℝ`. -/
lemma continuous_matrix_exp_entry {K : Type*} [Fintype K] [DecidableEq K]
    (A : Matrix K K ℝ) (i j : K) :
    Continuous (fun u : ℝ ↦ NormedSpace.exp (u • A) i j) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_matrix_exp_entry A t i j).continuousAt

/-- Semigroup identity `exp((s + t) • A) = exp(s • A) * exp(t • A)` for real matrices. -/
theorem matrix_exp_smul_add {K : Type*} [Fintype K] [DecidableEq K]
    (A : Matrix K K ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • A) = NormedSpace.exp (s • A) * NormedSpace.exp (t • A) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute (s • A) (t • A)
    ((Commute.refl A).smul_left s |>.smul_right t)

private lemma matrix_exp_smul_mul_neg {K : Type*} [Fintype K] [DecidableEq K]
    (A : Matrix K K ℝ) (t : ℝ) :
    NormedSpace.exp (t • A) * NormedSpace.exp ((-t) • A) = 1 := by
  rw [← matrix_exp_smul_add, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

/-- Commutativity `Commute A (exp(t • A))` for real matrices. -/
theorem commute_matrix_exp_smul {K : Type*} [Fintype K] [DecidableEq K]
    (A : Matrix K K ℝ) (t : ℝ) :
    Commute A (NormedSpace.exp (t • A)) :=
  (Commute.smul_right (Commute.refl A) t).exp_right

end MatrixExpCalculus

/-! ### 2. Duhamel Variation-of-Parameters and Constant/Coupled Linear ODE Solvers -/

section DuhamelSolver

private lemma intervalIntegrable_exp_mulVec {K : Type*} [Fintype K] [DecidableEq K]
    (A : Matrix K K ℝ) (b : ℝ → K → ℝ)
    (hb : ∀ i, ContinuousOn (fun s ↦ b s i) (Set.Ici 0)) {t : ℝ} (ht : 0 ≤ t) (i : K) :
    IntervalIntegrable (fun s ↦ (NormedSpace.exp ((t - s) • A) *ᵥ b s) i) volume 0 t := by
  refine ContinuousOn.intervalIntegrable_of_Icc ht ?_
  simp only [Matrix.mulVec, dotProduct]
  exact continuousOn_finsetSum Finset.univ fun k _ ↦
    ((continuous_matrix_exp_entry A i k).comp (continuous_const.sub continuous_id)).continuousOn.mul
      ((hb k).mono Set.Icc_subset_Ici_self)

/-- **Duhamel's variation-of-parameters formula** for any finite-dimensional linear ODE system
`\partial_t y(t) = A y(t) + b(t)` on `[0, \infty)` with continuous forcing `b` and initial state
`y(0) = y₀`:
`y(t) = exp(t A) y₀ + \int_0^t exp((t - s) A) b(s) \, ds`. -/
theorem linear_ode_duhamel_sol {K : Type*} [Fintype K] [DecidableEq K]
    (A : Matrix K K ℝ) (b : ℝ → K → ℝ)
    (hb : ∀ i, ContinuousOn (fun s ↦ b s i) (Set.Ici 0))
    (y : ℝ → K → ℝ) (y₀ : K → ℝ) (hy0 : y 0 = y₀)
    (hy_cont : ∀ i, ContinuousOn (fun s ↦ y s i) (Set.Ici 0))
    (hy_deriv : ∀ t > 0, ∀ i, HasDerivAt (fun u ↦ y u i) ((A *ᵥ y t + b t) i) t)
    {t : ℝ} (ht : 0 ≤ t) (i : K) :
    y t i = (NormedSpace.exp (t • A) *ᵥ y₀) i +
      ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • A) *ᵥ b s) i := by
  let E : ℝ → Matrix K K ℝ := fun s ↦ NormedSpace.exp ((-s) • A)
  have hE_deriv : ∀ s : ℝ, ∀ p q : K,
      HasDerivAt (fun u ↦ E u p q) (((-A) * E s) p q) s := by
    intro s p q
    have h1 := (hasDerivAt_matrix_exp_entry A (-s) p q).comp s (hasDerivAt_neg s)
    convert h1 using 1
    · ext u
      rfl
    · rw [Matrix.neg_mul, Matrix.neg_apply, mul_neg_one]
  have hE_cont : ∀ p q : K, Continuous (fun s ↦ E s p q) := fun p q ↦
    (continuous_matrix_exp_entry A p q).comp continuous_neg
  let w : ℝ → K → ℝ := fun s p ↦ (E s *ᵥ y s) p
  have hw_cont : ∀ p, ContinuousOn (fun s ↦ w s p) (Set.Icc 0 t) := by
    intro p
    simp only [w, Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum Finset.univ fun k _ ↦
      (hE_cont p k).continuousOn.mul ((hy_cont k).mono Set.Icc_subset_Ici_self)
  have hw_deriv : ∀ p, ∀ s ∈ Set.Ioo (0 : ℝ) t,
      HasDerivAt (fun u ↦ w u p) ((E s *ᵥ b s) p) s := by
    intro p s hs
    have hsum : HasDerivAt (fun u ↦ ∑ k : K, E u p k * y u k)
        (∑ k : K, (((-A) * E s) p k * y s k + E s p k * (A *ᵥ y s + b s) k)) s :=
      HasDerivAt.fun_sum fun k _ ↦ (hE_deriv s p k).mul (hy_deriv s hs.1 k)
    convert hsum using 1
    · ext u
      rfl
    · have hcomm : (-A) * E s + E s * A = 0 := by
        have hc : A * E s = E s * A := commute_matrix_exp_smul A (-s)
        rw [Matrix.neg_mul, hc, neg_add_cancel]
      have hvec : (E s *ᵥ b s) p =
          (((-A * E s) + E s * A) *ᵥ y s + E s *ᵥ b s) p := by
        rw [hcomm, Matrix.zero_mulVec, zero_add]
      rw [hvec]
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.add_apply,
        Matrix.mul_apply, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum,
        Finset.sum_add_distrib, mul_assoc]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun x i ↦ E s p i * (A i x * y s x)), add_assoc]
  have hint_able : ∀ p, IntervalIntegrable (fun s ↦ (E s *ᵥ b s) p) volume 0 t := by
    intro p
    refine ContinuousOn.intervalIntegrable_of_Icc ht ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum Finset.univ fun k _ ↦
      (hE_cont p k).continuousOn.mul ((hb k).mono Set.Icc_subset_Ici_self)
  have hftc : ∀ p, (∫ s in (0 : ℝ)..t, (E s *ᵥ b s) p) = (E t *ᵥ y t) p - y₀ p := by
    intro p
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht (hw_cont p) (hw_deriv p)
      (hint_able p)]
    have hw0 : w 0 p = y₀ p := by
      simp [w, E, hy0]
    rw [hw0]
  have hexp_split : ∀ s : ℝ,
      (NormedSpace.exp ((t - s) • A) *ᵥ b s) i =
        ∑ k : K, NormedSpace.exp (t • A) i k * (E s *ᵥ b s) k := by
    intro s
    have hsub : NormedSpace.exp ((t - s) • A) = NormedSpace.exp (t • A) * E s := by
      rw [sub_eq_add_neg]
      exact matrix_exp_smul_add A t (-s)
    rw [hsub, ← Matrix.mulVec_mulVec]
    rfl
  have hint_sum :
      (∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • A) *ᵥ b s) i) =
        ∑ k : K, NormedSpace.exp (t • A) i k * ∫ s in (0 : ℝ)..t, (E s *ᵥ b s) k := by
    simp_rw [hexp_split]
    rw [intervalIntegral.integral_finsetSum fun k _ ↦ (hint_able k).const_mul _]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact intervalIntegral.integral_const_mul _ _
  rw [hint_sum]
  simp_rw [hftc, mul_sub, Finset.sum_sub_distrib]
  have h1 : (∑ k : K, NormedSpace.exp (t • A) i k * (E t *ᵥ y t) k) = y t i := by
    have hmul : NormedSpace.exp (t • A) * E t = 1 := matrix_exp_smul_mul_neg A t
    change (NormedSpace.exp (t • A) *ᵥ (E t *ᵥ y t)) i = y t i
    rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]
  have h2 : (∑ k : K, NormedSpace.exp (t • A) i k * y₀ k) =
      (NormedSpace.exp (t • A) *ᵥ y₀) i := rfl
  rw [h1, h2]
  ring

private lemma intervalIntegral_exp_const {K : Type*} [Fintype K] [DecidableEq K]
    (A : Matrix K K ℝ) (hA : IsUnit A) (c : K → ℝ) (t : ℝ) (i : K) :
    (∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • A) *ᵥ c) i) =
      ((NormedSpace.exp (t • A) - 1) *ᵥ (A⁻¹ *ᵥ c)) i := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hinv_mul : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  let F : ℝ → ℝ := fun s ↦ -(((A⁻¹ * NormedSpace.exp ((t - s) • A)) *ᵥ c) i)
  have hF_deriv : ∀ s : ℝ,
      HasDerivAt F ((NormedSpace.exp ((t - s) • A) *ᵥ c) i) s := by
    intro s
    have hE : ∀ p q : K, HasDerivAt (fun u ↦ NormedSpace.exp ((t - u) • A) p q)
        (((-A) * NormedSpace.exp ((t - s) • A)) p q) s := by
      intro p q
      have h1 := (hasDerivAt_matrix_exp_entry A (t - s) p q).comp s
        ((hasDerivAt_const s t).sub (hasDerivAt_id s))
      convert h1 using 1
      · ext u
        rfl
      · rw [Matrix.neg_mul, Matrix.neg_apply]
        ring
    have hsum : HasDerivAt (fun u ↦ -∑ k : K, ∑ l : K,
        A⁻¹ i k * NormedSpace.exp ((t - u) • A) k l * c l)
        (-∑ k : K, ∑ l : K,
          A⁻¹ i k * (((-A) * NormedSpace.exp ((t - s) • A)) k l) * c l) s :=
      (HasDerivAt.fun_sum fun k _ ↦ HasDerivAt.fun_sum fun l _ ↦
        ((hE k l).const_mul (A⁻¹ i k)).mul_const (c l)).neg
    have hmat : A⁻¹ * ((-A) * NormedSpace.exp ((t - s) • A)) =
        -NormedSpace.exp ((t - s) • A) := by
      rw [Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, hinv_mul, Matrix.one_mul]
    have hmat_entry : ∀ l : K,
        (∑ k : K, A⁻¹ i k * ((-A) * NormedSpace.exp ((t - s) • A)) k l) =
          -NormedSpace.exp ((t - s) • A) i l := by
      intro l
      rw [← Matrix.mul_apply, hmat, Matrix.neg_apply]
    convert hsum using 1
    · ext u
      simp only [F, Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    · calc (NormedSpace.exp ((t - s) • A) *ᵥ c) i
          = ∑ l : K, NormedSpace.exp ((t - s) • A) i l * c l := rfl
        _ = ∑ l : K, -(-NormedSpace.exp ((t - s) • A) i l) * c l :=
            Finset.sum_congr rfl fun l _ ↦ by ring
        _ = ∑ l : K, -(∑ k : K, A⁻¹ i k * ((-A) * NormedSpace.exp ((t - s) • A)) k l) * c l :=
            Finset.sum_congr rfl fun l _ ↦ by rw [hmat_entry l]
        _ = -∑ k : K, ∑ l : K,
              A⁻¹ i k * (((-A) * NormedSpace.exp ((t - s) • A)) k l) * c l := by
            simp_rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
            rw [Finset.sum_comm]
  have hint_c : IntervalIntegrable (fun s ↦ (NormedSpace.exp ((t - s) • A) *ᵥ c) i)
      volume 0 t := by
    refine Continuous.intervalIntegrable ?_ 0 t
    change Continuous (fun s ↦ ∑ k : K, NormedSpace.exp ((t - s) • A) i k * c k)
    exact continuous_finsetSum Finset.univ fun k _ ↦
      ((continuous_matrix_exp_entry A i k).comp (continuous_const.sub continuous_id)).mul
        continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF_deriv s) hint_c]
  have hmul_inv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hcomm_inv : A⁻¹ * NormedSpace.exp (t • A) = NormedSpace.exp (t • A) * A⁻¹ := by
    calc A⁻¹ * NormedSpace.exp (t • A)
        = (A⁻¹ * NormedSpace.exp (t • A)) * (A * A⁻¹) := by rw [hmul_inv, Matrix.mul_one]
      _ = A⁻¹ * (NormedSpace.exp (t • A) * A) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = A⁻¹ * (A * NormedSpace.exp (t • A)) * A⁻¹ := by
            rw [(commute_matrix_exp_smul A t).eq]
      _ = (A⁻¹ * A) * NormedSpace.exp (t • A) * A⁻¹ := by simp only [Matrix.mul_assoc]
      _ = NormedSpace.exp (t • A) * A⁻¹ := by rw [hinv_mul, Matrix.one_mul]
  have ht_self : (t - t) • A = 0 := by rw [sub_self, zero_smul]
  have ht0 : (t - 0) • A = t • A := by rw [sub_zero]
  have hFt : F t = -((A⁻¹ *ᵥ c) i) := by
    simp only [F, ht_self, NormedSpace.exp_zero, Matrix.mul_one]
  have hF0 : F 0 = -(((NormedSpace.exp (t • A) * A⁻¹) *ᵥ c) i) := by
    simp only [F, ht0, hcomm_inv]
  rw [hFt, hF0, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec_mulVec]
  ring

/-- **Constant-forcing linear ODE solution**: when `\partial_t y(t) = A y(t) + c` on
`[0, \infty)` with `y(0) = y₀` and `IsUnit A`,
`y(t) = exp(t A) y₀ + (exp(t A) - I) A⁻¹ c`. -/
theorem linear_ode_const_sol {K : Type*} [Fintype K] [DecidableEq K]
    (A : Matrix K K ℝ) (hA : IsUnit A) (c y₀ : K → ℝ)
    (y : ℝ → K → ℝ) (hy0 : y 0 = y₀)
    (hy_cont : ∀ i, ContinuousOn (fun s ↦ y s i) (Set.Ici 0))
    (hy_deriv : ∀ t > 0, ∀ i, HasDerivAt (fun u ↦ y u i) ((A *ᵥ y t + c) i) t)
    {t : ℝ} (ht : 0 ≤ t) :
    y t = NormedSpace.exp (t • A) *ᵥ y₀ +
      (NormedSpace.exp (t • A) - 1) *ᵥ (A⁻¹ *ᵥ c) := by
  ext i
  rw [linear_ode_duhamel_sol A (fun _ ↦ c) (fun _ ↦ continuousOn_const) y y₀ hy0 hy_cont
    hy_deriv ht i, intervalIntegral_exp_const A hA c t i]
  rfl

/-- **Affine-plus-forcing linear ODE solution**: when `\partial_t y(t) = A y(t) + c + b(t)` on
`[0, \infty)` with `y(0) = y₀`, continuous `b`, and `IsUnit A`,
`y(t) = exp(t A) y₀ + (exp(t A) - I) A⁻¹ c + \int_0^t exp((t - s) A) b(s) \, ds`. -/
theorem linear_ode_affine_duhamel_sol {K : Type*} [Fintype K] [DecidableEq K]
    (A : Matrix K K ℝ) (hA : IsUnit A) (c : K → ℝ) (b : ℝ → K → ℝ)
    (hb : ∀ i, ContinuousOn (fun s ↦ b s i) (Set.Ici 0))
    (y : ℝ → K → ℝ) (y₀ : K → ℝ) (hy0 : y 0 = y₀)
    (hy_cont : ∀ i, ContinuousOn (fun s ↦ y s i) (Set.Ici 0))
    (hy_deriv : ∀ t > 0, ∀ i, HasDerivAt (fun u ↦ y u i) ((A *ᵥ y t + (c + b t)) i) t)
    {t : ℝ} (ht : 0 ≤ t) (i : K) :
    y t i = (NormedSpace.exp (t • A) *ᵥ y₀) i +
      ((NormedSpace.exp (t • A) - 1) *ᵥ (A⁻¹ *ᵥ c)) i +
      ∫ s in (0 : ℝ)..t, (NormedSpace.exp ((t - s) • A) *ᵥ b s) i := by
  have hduh := linear_ode_duhamel_sol A (fun s ↦ c + b s)
    (fun j ↦ continuousOn_const.add (hb j)) y y₀ hy0 hy_cont hy_deriv ht i
  have hint_c := intervalIntegrable_exp_mulVec A (fun _ ↦ c) (fun _ ↦ continuousOn_const) ht i
  have hint_b := intervalIntegrable_exp_mulVec A b hb ht i
  have hadd : (fun s ↦ (NormedSpace.exp ((t - s) • A) *ᵥ (c + b s)) i) =
      fun s ↦ (NormedSpace.exp ((t - s) • A) *ᵥ c) i +
        (NormedSpace.exp ((t - s) • A) *ᵥ b s) i := by
    ext s
    rw [Matrix.mulVec_add, Pi.add_apply]
  rw [hduh, hadd, intervalIntegral.integral_add hint_c hint_b,
    intervalIntegral_exp_const A hA c t i, add_assoc]

end DuhamelSolver

/-! ### 3. General PDMP Linear System Matrices `Λ Q diag(w) - Λ` and Invertibility -/

section PDMPMatrices

/-- General PDMP linear system matrix `Λ Q diag(w) - Λ` for weights `w : K → ℝ` (yielding
`B = Λ Q (I - M) - Λ` when `w_j = 1 - μ_j` and `H = Λ Q (I - 2M + M₂) - Λ` when
`w_j = 1 - 2 μ_j + μ_{2,j}`). -/
@[expose] def pdmpLinearMatrix {K : Type*} [Fintype K] [DecidableEq K]
    (lam : K → ℝ) (Q : Matrix K K ℝ) (w : K → ℝ) : Matrix K K ℝ :=
  Matrix.diagonal lam * Q * Matrix.diagonal w - Matrix.diagonal lam

/-- Definitional unfolding of `Papers.arxiv_2503_23221.pdmpLinearMatrix`. -/
theorem pdmpLinearMatrix_def {K : Type*} [Fintype K] [DecidableEq K]
    (lam : K → ℝ) (Q : Matrix K K ℝ) (w : K → ℝ) :
    pdmpLinearMatrix lam Q w =
      Matrix.diagonal lam * Q * Matrix.diagonal w - Matrix.diagonal lam := rfl

/-- Entrywise evaluation of `Papers.arxiv_2503_23221.pdmpLinearMatrix`. -/
@[simp, grind =]
theorem pdmpLinearMatrix_apply {K : Type*} [Fintype K] [DecidableEq K]
    (lam : K → ℝ) (Q : Matrix K K ℝ) (w : K → ℝ) (i j : K) :
    pdmpLinearMatrix lam Q w i j =
      lam i * Q i j * w j - if i = j then lam i else 0 := by
  simp only [pdmpLinearMatrix_def, Matrix.sub_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_ite_eq']

/-- Action of `pdmpLinearMatrix lam Q w` on the constant vector `1`:
`(pdmpLinearMatrix lam Q w *ᵥ 1)_i = - λ_i ∑_j Q_{ij} (1 - w_j)` whenever `Q` is
row-stochastic. -/
theorem pdmpLinearMatrix_mulVec_one {K : Type*} [Fintype K] [DecidableEq K]
    (lam : K → ℝ) {Q : Matrix K K ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ K) (w : K → ℝ) (i : K) :
    (pdmpLinearMatrix lam Q w *ᵥ fun _ ↦ 1) i = -(lam i * ∑ j : K, Q i j * (1 - w j)) := by
  simp only [Matrix.mulVec, dotProduct, mul_one, pdmpLinearMatrix_apply, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hsum : (∑ j : K, Q i j) = 1 := Matrix.sum_row_of_mem_rowStochastic hQ i
  calc (∑ j : K, lam i * Q i j * w j) - lam i
      = lam i * (∑ j : K, Q i j * w j) - lam i * (∑ j : K, Q i j) := by
          rw [hsum, mul_one, Finset.mul_sum]
          refine congrArg (· - lam i) (Finset.sum_congr rfl fun j _ ↦ by ring)
    _ = -(lam i * ∑ j : K, Q i j * (1 - w j)) := by
          rw [← mul_sub, ← Finset.sum_sub_distrib, ← mul_neg, ← Finset.sum_neg_distrib]
          exact congrArg (lam i * ·) (Finset.sum_congr rfl fun j _ ↦ by ring)

private lemma pdmpLinearMatrix_maxRow_prop {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    {lam : K → ℝ} (hlam : ∀ i, 0 < lam i)
    {Q : Matrix K K ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    {w : K → ℝ} (hw : ∀ j, w j ∈ Set.Icc (0 : ℝ) 1)
    {x : K → ℝ} (hx_ne : x ≠ 0) (hx_eq : pdmpLinearMatrix lam Q w *ᵥ x = 0) :
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|)
    ∀ i : K, |x i| = M → ∀ j : K, 0 < Q i j → |x j| = M ∧ w j = 1 := by
  intro M i hi j hij
  have hrow : (pdmpLinearMatrix lam Q w *ᵥ x) i = 0 := congrFun hx_eq i
  simp only [Matrix.mulVec, dotProduct, pdmpLinearMatrix_apply, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hrow
  have hxi_eq : x i = ∑ l : K, Q i l * w l * x l := by
    have h1 : lam i * x i = lam i * ∑ l : K, Q i l * w l * x l := by
      rw [Finset.mul_sum]
      have h2 : (∑ l : K, lam i * Q i l * w l * x l) =
          ∑ l : K, lam i * (Q i l * w l * x l) :=
        Finset.sum_congr rfl fun l _ ↦ by ring
      linarith
    exact mul_left_cancel₀ (hlam i).ne' h1
  have hnonneg_term : ∀ l : K, 0 ≤ Q i l * (M - w l * |x l|) := fun l ↦ by
    refine mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hQ) (sub_nonneg.mpr ?_)
    calc w l * |x l| ≤ 1 * M :=
          mul_le_mul (hw l).2 (Finset.le_sup' (fun k ↦ |x k|) (Finset.mem_univ l))
            (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  have hsum_eq : ∑ l : K, Q i l * (M - w l * |x l|) = 0 := by
    have hle_sum : M ≤ ∑ l : K, Q i l * w l * |x l| := by
      calc M = |x i| := hi.symm
        _ = |∑ l : K, Q i l * w l * x l| := congrArg abs hxi_eq
        _ ≤ ∑ l : K, |Q i l * w l * x l| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ l : K, Q i l * w l * |x l| := by
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hQ)
              (hw l).1)]
    have hsum_M : (∑ l : K, Q i l * M) = M := by
      rw [← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic hQ i, one_mul]
    have hnonpos : ∑ l : K, Q i l * (M - w l * |x l|) ≤ 0 := by
      have hrew : (∑ l : K, Q i l * (M - w l * |x l|)) =
          (∑ l : K, Q i l * M) - ∑ l : K, Q i l * w l * |x l| := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l _ ↦ by ring
      linarith
    exact le_antisymm hnonpos (Finset.sum_nonneg fun l _ ↦ hnonneg_term l)
  have hj_zero : Q i j * (M - w j * |x j|) = 0 :=
    Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ hnonneg_term l) |>.mp hsum_eq
      j (Finset.mem_univ j)
  have hprod_eq : w j * |x j| = M := by
    have hsub0 : M - w j * |x j| = 0 := (mul_eq_zero.mp hj_zero).resolve_left hij.ne'
    linarith
  have hM_pos : 0 < M := by
    by_contra hM_nonpos
    push Not at hM_nonpos
    apply hx_ne
    ext k
    exact abs_eq_zero.mp (le_antisymm
      ((Finset.le_sup' (fun m ↦ |x m|) (Finset.mem_univ k)).trans hM_nonpos) (abs_nonneg _))
  have hwj_eq : w j = 1 := by
    by_contra hne
    have hlt1 : w j < 1 := lt_of_le_of_ne (hw j).2 hne
    have h1 : w j * |x j| ≤ w j * M :=
      mul_le_mul_of_nonneg_left (Finset.le_sup' (fun k ↦ |x k|) (Finset.mem_univ j)) (hw j).1
    have h2 : w j * M < 1 * M := mul_lt_mul_of_pos_right hlt1 hM_pos
    linarith
  have hxj_eq : |x j| = M := by
    rw [hwj_eq, one_mul] at hprod_eq
    exact hprod_eq
  exact ⟨hxj_eq, hwj_eq⟩

/-- Strict diagonal dominance invertibility of `pdmpLinearMatrix lam Q w`: if `λ_i > 0`, `Q` is
row-stochastic, `w_j ∈ [0, 1]`, and every row satisfies `∑_j Q_{ij} (1 - w_j) > 0`, then
`pdmpLinearMatrix lam Q w` is invertible. -/
theorem isUnit_pdmpLinearMatrix_of_rowSum_pos {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    {lam : K → ℝ} (hlam : ∀ i, 0 < lam i)
    {Q : Matrix K K ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    {w : K → ℝ} (hw : ∀ j, w j ∈ Set.Icc (0 : ℝ) 1)
    (hpos : ∀ i, 0 < ∑ j : K, Q i j * (1 - w j)) :
    IsUnit (pdmpLinearMatrix lam Q w) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  by_contra hdet
  obtain ⟨x, hx_ne, hx_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨i_max, -, hi_max⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ |x i|)
  have hstep1 := pdmpLinearMatrix_maxRow_prop hlam hQ hw hx_ne hx_eq i_max hi_max.symm
  have hzero : (∑ j : K, Q i_max j * (1 - w j)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : Q i_max j = 0
    · rw [hij, zero_mul]
    · have hpos_q : 0 < Q i_max j :=
        lt_of_le_of_ne (Matrix.nonneg_of_mem_rowStochastic hQ) (Ne.symm hij)
      rw [(hstep1 j hpos_q).2, sub_self, mul_zero]
  linarith [hpos i_max]

/-- Irreducible invertibility of `pdmpLinearMatrix lam Q w`: if `λ_i > 0`, `Q` is row-stochastic
and irreducible, `w_j ∈ [0, 1]` for all `j`, and `w_{j₀} < 1` for at least one regime `j₀`, then
`pdmpLinearMatrix lam Q w` is invertible. -/
theorem isUnit_pdmpLinearMatrix_of_irreducible {K : Type*} [Fintype K] [DecidableEq K]
    {lam : K → ℝ} (hlam : ∀ i, 0 < lam i)
    {Q : Matrix K K ℝ} (hQ : Q ∈ Matrix.rowStochastic ℝ K) (hQ_irr : Matrix.IsIrreducible Q)
    {w : K → ℝ} (hw : ∀ j, w j ∈ Set.Icc (0 : ℝ) 1) (hj₀ : ∃ j₀, w j₀ < 1) :
    IsUnit (pdmpLinearMatrix lam Q w) := by
  obtain ⟨j₀, hj₀_lt⟩ := hj₀
  have hnonempty : Nonempty K := ⟨j₀⟩
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  by_contra hdet
  obtain ⟨x, hx_ne, hx_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|)
  have hstep1 : ∀ i : K, |x i| = M → ∀ j : K, 0 < Q i j → |x j| = M ∧ w j = 1 :=
    pdmpLinearMatrix_maxRow_prop hlam hQ hw hx_ne hx_eq
  have hQ_pow_nonneg : ∀ n : ℕ, ∀ a b : K, 0 ≤ (Q ^ n) a b := by
    intro n
    induction n with
    | zero =>
      intro a b
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ m ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ ↦
        mul_nonneg (ih a l) (Matrix.nonneg_of_mem_rowStochastic hQ)
  have hstep_pow : ∀ k : ℕ, ∀ i : K, |x i| = M → ∀ j : K,
      0 < (Q ^ (k + 1)) i j → |x j| = M ∧ w j = 1 := by
    intro k
    induction k with
    | zero =>
      intro i hi j hij
      rw [zero_add, pow_one] at hij
      exact hstep1 i hi j hij
    | succ m ih =>
      intro i hi j hij
      rw [pow_succ, Matrix.mul_apply] at hij
      obtain ⟨l, _, hl⟩ := Finset.sum_pos_iff_of_nonneg (fun l _ ↦ mul_nonneg
        (hQ_pow_nonneg (m + 1) i l) (Matrix.nonneg_of_mem_rowStochastic hQ)) |>.mp hij
      exact hstep1 l (ih i hi l
        (pos_of_mul_pos_left hl (Matrix.nonneg_of_mem_rowStochastic hQ))).1 j
        (pos_of_mul_pos_right hl (hQ_pow_nonneg (m + 1) i l))
  obtain ⟨i_max, -, hi_max⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ |x i|)
  obtain ⟨k, hk_pos, hk_pow⟩ :=
    (Matrix.isIrreducible_iff_exists_pow_pos
      (fun a b ↦ Matrix.nonneg_of_mem_rowStochastic hQ)).mp hQ_irr i_max j₀
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk_pos.ne'
  have hj₀_one := (hstep_pow m i_max hi_max.symm j₀ hk_pow).2
  linarith

end PDMPMatrices

end Papers.arxiv_2503_23221

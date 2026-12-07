module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaewook J. Suh, Shiqian Ma, "An Adaptive
   and Parameter-Free Nesterov's Accelerated Gradient Method for Convex Optimization",
   arXiv:2505.11670, https://arxiv.org/abs/2505.11670v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11670.Smoothness
public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Generalized AdaNAG (`AdaNAG-G`), Asymptotic Step Sizes, and Parameter Families

Formalizes Section 6 and Appendix D of Suh and Ma (`arXiv:2505.11670v1`) on real inner product
spaces, reusing `TauCeti.chambolleDossalWeight` and `Smoothness.lean`: parameter weights
(`adaNAGGA`, `adaNAGGB`, `adaNAGGRs`, `adaNAGGRho`, `adaNAGGRL`), `AdaNAG-G` iterates
(`adaNAGGState`, `adaNAGGX`, `adaNAGGY`, `adaNAGGZ`, `adaNAGGS`, `adaNAGGL`), guarded
admissibility (`AdaNAGGAdmissible`), Lyapunov and step-size bounds (`adaNAGG_lyapunov_step`,
`adaNAGG_lyapunov_init`, `adaNAGG_stepsize_lowerbound`), repaired main convergence
(`adaNAGG_convergence`, `adaNAGG_convergence_weak`), product divergence and asymptotic `liminf`
(`chambolleDossalWeight_prod_tendsto_atTop`, `adaNAGG_asymptotic_stepsize_liminf`), and the
polynomial (`adaNAGG_poly_convergence`, `adaNAGG_12_convergence`) and square-root
(`adaNAGG_sqrt_convergence`) parameter families. All results use standard Lean axioms.
-/

public section

noncomputable section

open Asymptotics Filter Finset Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2505_11670

section Sequences
variable (τ α : ℕ → ℝ) (B₀ : ℝ)
/-- Generalized AdaNAG Lyapunov weight `A_k = α_{k+1} * τ_{k+1} * (τ_{k+1} - 1)`. -/
def adaNAGGA (k : ℕ) : ℝ := α (k + 1) * τ (k + 1) * (τ (k + 1) - 1)
/-- Definitional unfolding of `adaNAGGA`. -/
theorem adaNAGGA_def (k : ℕ) : adaNAGGA τ α k = α (k + 1) * τ (k + 1) * (τ (k + 1) - 1) := by rfl
/-- Positivity of `adaNAGGA τ α k` when `0 < α (k + 1)` and `1 < τ (k + 1)`. -/
theorem adaNAGGA_pos {τ α : ℕ → ℝ} {k : ℕ} (ha : 0 < α (k + 1)) (ht : 1 < τ (k + 1)) :
    0 < adaNAGGA τ α k := mul_pos (mul_pos ha (zero_lt_one.trans ht)) (sub_pos.mpr ht)
/-- Generalized AdaNAG Lyapunov weight sequence `B_k`. -/
def adaNAGGB : ℕ → ℝ
  | 0 => B₀
  | k + 1 => α (k + 1) ^ 2 * τ (k + 1) ^ 2 * ((τ (k + 1) - 1) ^ 2 / (α k * τ k ^ 2) - 1)
/-- Initial weight `adaNAGGB τ α B₀ 0 = B₀`. -/
@[simp] theorem adaNAGGB_zero : adaNAGGB τ α B₀ 0 = B₀ := by rfl
/-- Successor formula for `adaNAGGB`. -/
@[simp] theorem adaNAGGB_succ (k : ℕ) : adaNAGGB τ α B₀ (k + 1) =
    α (k + 1) ^ 2 * τ (k + 1) ^ 2 * ((τ (k + 1) - 1) ^ 2 / (α k * τ k ^ 2) - 1) := by rfl
/-- Recursive characterization of `adaNAGGB`. -/
theorem adaNAGGB_def (k : ℕ) : adaNAGGB τ α B₀ k = Nat.casesOn k B₀ fun m ↦
    α (m + 1) ^ 2 * τ (m + 1) ^ 2 * ((τ (m + 1) - 1) ^ 2 / (α m * τ m ^ 2) - 1) := by
  cases k <;> rfl
/-- Step-size expansion factor `r_k^s = (A_{k-1} + α_k τ_k) / A_k` with `A_{-1} = 0`. -/
def adaNAGGRs : ℕ → ℝ
  | 0 => α 0 * τ 0 / adaNAGGA τ α 0
  | k + 1 => (adaNAGGA τ α k + α (k + 1) * τ (k + 1)) / adaNAGGA τ α (k + 1)
/-- At `k = 0`, `adaNAGGRs τ α 0 = α 0 * τ 0 / adaNAGGA τ α 0`. -/
@[simp] theorem adaNAGGRs_zero : adaNAGGRs τ α 0 = α 0 * τ 0 / adaNAGGA τ α 0 := by rfl
/-- At `k + 1`, `adaNAGGRs τ α (k + 1)`. -/
@[simp] theorem adaNAGGRs_succ (k : ℕ) :
    adaNAGGRs τ α (k + 1) = (adaNAGGA τ α k + α (k + 1) * τ (k + 1)) / adaNAGGA τ α (k + 1) :=
  by rfl
/-- Recursive characterization of `adaNAGGRs`. -/
theorem adaNAGGRs_def (k : ℕ) : adaNAGGRs τ α k = Nat.casesOn k (α 0 * τ 0 / adaNAGGA τ α 0)
    fun m ↦ (adaNAGGA τ α m + α (m + 1) * τ (m + 1)) / adaNAGGA τ α (m + 1) := by cases k <;> rfl
/-- Numerator simplification `A_k + α_{k+1} τ_{k+1} = α_{k+1} τ_{k+1}^2`. -/
theorem adaNAGGA_add_alpha_mul_tau (k : ℕ) :
    adaNAGGA τ α k + α (k + 1) * τ (k + 1) = α (k + 1) * τ (k + 1) ^ 2 := by
  rw [adaNAGGA_def]; ring
/-- Product factorization of `adaNAGGRs τ α (k + 1)`. -/
theorem adaNAGGRs_succ_eq (k : ℕ) : adaNAGGRs τ α (k + 1) =
    (α (k + 1) / α (k + 2)) * (τ (k + 1) ^ 2 / (τ (k + 2) * (τ (k + 2) - 1))) := by
  rw [adaNAGGRs_succ, adaNAGGA_add_alpha_mul_tau, adaNAGGA_def, mul_assoc (α (k + 2)),
    div_eq_mul_inv, mul_inv]; ring
/-- Positivity of `adaNAGGRs τ α k`. -/
theorem adaNAGGRs_pos {τ α : ℕ → ℝ} (ha : ∀ j, 0 < α j) (ht : ∀ j, 1 < τ j) (k : ℕ) :
    0 < adaNAGGRs τ α k := by
  cases k with
  | zero => exact div_pos (mul_pos (ha 0) (zero_lt_one.trans (ht 0))) (adaNAGGA_pos (ha 1) (ht 1))
  | succ m =>
    rw [adaNAGGRs_succ, adaNAGGA_add_alpha_mul_tau]
    exact div_pos (mul_pos (ha _) (sq_pos_of_pos (zero_lt_one.trans (ht _))))
      (adaNAGGA_pos (ha _) (ht _))
/-- Parameter ratio `ρ_k = (B_{k+1} + α_{k+1}² τ_{k+1}²) / A_k`. -/
def adaNAGGRho (k : ℕ) : ℝ :=
  (adaNAGGB τ α B₀ (k + 1) + α (k + 1) ^ 2 * τ (k + 1) ^ 2) / adaNAGGA τ α k
/-- Definitional unfolding of `adaNAGGRho`. -/
theorem adaNAGGRho_def (k : ℕ) : adaNAGGRho τ α B₀ k =
    (adaNAGGB τ α B₀ (k + 1) + α (k + 1) ^ 2 * τ (k + 1) ^ 2) / adaNAGGA τ α k := by rfl
/-- Simplified expression for `B_{k+1} + α_{k+1}² τ_{k+1}²`. -/
theorem adaNAGGB_succ_add_sq {τ α : ℕ → ℝ} {B₀ : ℝ} {k : ℕ} (ha : α k ≠ 0) (ht : τ k ≠ 0) :
    adaNAGGB τ α B₀ (k + 1) + α (k + 1) ^ 2 * τ (k + 1) ^ 2 =
      adaNAGGA τ α k ^ 2 / (α k * τ k ^ 2) := by
  rw [adaNAGGB_succ, adaNAGGA_def]; field_simp [ha, ht]; ring
/-- Simplified formula for `adaNAGGRho`. -/
theorem adaNAGGRho_eq {τ α : ℕ → ℝ} {B₀ : ℝ} {k : ℕ} (ha : α k ≠ 0) (ht : τ k ≠ 0) :
    adaNAGGRho τ α B₀ k = adaNAGGA τ α k / (α k * τ k ^ 2) := by
  rw [adaNAGGRho_def, adaNAGGB_succ_add_sq ha ht]
  by_cases hA : adaNAGGA τ α k = 0 <;> [simp [hA]; field_simp [hA]]
/-- Positivity of `adaNAGGRho τ α B₀ k`. -/
theorem adaNAGGRho_pos {τ α : ℕ → ℝ} {B₀ : ℝ} (ha : ∀ j, 0 < α j) (ht : ∀ j, 1 < τ j) (k : ℕ) :
    0 < adaNAGGRho τ α B₀ k := by
  rw [adaNAGGRho_eq (ha k).ne' (zero_lt_one.trans (ht k)).ne']
  exact div_pos (adaNAGGA_pos (ha _) (ht _))
    (mul_pos (ha k) (sq_pos_of_pos (zero_lt_one.trans (ht k))))
/-- Step-size comparison `adaNAGGRs τ α k ≤ (adaNAGGRho τ α B₀ k)⁻¹`. -/
theorem adaNAGGRs_le_inv_adaNAGGRho {τ α : ℕ → ℝ} {B₀ : ℝ} (ha : ∀ j, 0 < α j)
    (ht : ∀ j, 1 < τ j) (k : ℕ) : adaNAGGRs τ α k ≤ (adaNAGGRho τ α B₀ k)⁻¹ := by
  rw [adaNAGGRho_eq (ha k).ne' (zero_lt_one.trans (ht k)).ne', inv_div]
  cases k with
  | zero =>
    exact (adaNAGGRs_zero τ α) ▸ div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith [ht 0]) (ha 0).le) (adaNAGGA_pos (ha 1) (ht 1)).le
  | succ m => rw [adaNAGGRs_succ, adaNAGGA_add_alpha_mul_tau]
/-- Curvature step-size factor `r_k^L = (A_k / B_k + ρ_k)⁻¹`. -/
def adaNAGGRL (k : ℕ) : ℝ := (adaNAGGA τ α k / adaNAGGB τ α B₀ k + adaNAGGRho τ α B₀ k)⁻¹
/-- Definitional unfolding of `adaNAGGRL`. -/
theorem adaNAGGRL_def (k : ℕ) :
    adaNAGGRL τ α B₀ k = (adaNAGGA τ α k / adaNAGGB τ α B₀ k + adaNAGGRho τ α B₀ k)⁻¹ := by rfl
/-- Positivity of `adaNAGGRL τ α B₀ k` when `0 < B_k`. -/
theorem adaNAGGRL_pos {τ α : ℕ → ℝ} {B₀ : ℝ} (ha : ∀ j, 0 < α j) (ht : ∀ j, 1 < τ j)
    {k : ℕ} (hB : 0 < adaNAGGB τ α B₀ k) : 0 < adaNAGGRL τ α B₀ k :=
  inv_pos.mpr (add_pos (div_pos (adaNAGGA_pos (ha _) (ht _)) hB) (adaNAGGRho_pos ha ht k))
/-- Standing admissibility conditions for `AdaNAG-G`, guarded by `1 < τ k` and `0 < B_k`. -/
def AdaNAGGAdmissible (r : ℝ) : Prop :=
  0 < r ∧ (∀ k : ℕ, 0 < α k ∧ α k ≤ 1) ∧ (∀ k : ℕ, 1 < τ k) ∧ (∀ k : ℕ, 0 < adaNAGGB τ α B₀ k) ∧
    (∀ k : ℕ, 1 ≤ τ k ^ 2 / (τ (k + 1) * (τ (k + 1) - 1))) ∧
    (∀ k : ℕ, r / α (k + 1) ≤ adaNAGGRL τ α B₀ k)
/-- Definitional unfolding of `AdaNAGGAdmissible`. -/
theorem adaNAGGAdmissible_def (r : ℝ) : AdaNAGGAdmissible τ α B₀ r =
    (0 < r ∧ (∀ k : ℕ, 0 < α k ∧ α k ≤ 1) ∧ (∀ k : ℕ, 1 < τ k) ∧
      (∀ k : ℕ, 0 < adaNAGGB τ α B₀ k) ∧
      (∀ k : ℕ, 1 ≤ τ k ^ 2 / (τ (k + 1) * (τ (k + 1) - 1))) ∧
      (∀ k : ℕ, r / α (k + 1) ≤ adaNAGGRL τ α B₀ k)) := by rfl
/-- Characterization of `AdaNAGGAdmissible`. -/
theorem adaNAGGAdmissible_iff {τ α : ℕ → ℝ} {B₀ r : ℝ} : AdaNAGGAdmissible τ α B₀ r ↔
    0 < r ∧ (∀ k : ℕ, 0 < α k ∧ α k ≤ 1) ∧ (∀ k : ℕ, 1 < τ k) ∧ (∀ k : ℕ, 0 < adaNAGGB τ α B₀ k) ∧
      (∀ k : ℕ, 1 ≤ τ k ^ 2 / (τ (k + 1) * (τ (k + 1) - 1))) ∧
      (∀ k : ℕ, r / α (k + 1) ≤ adaNAGGRL τ α B₀ k) := Iff.rfl

namespace AdaNAGGAdmissible
variable {τ α : ℕ → ℝ} {B₀ r : ℝ}
/-- Strict positivity `0 < r`. -/
theorem r_pos (h : AdaNAGGAdmissible τ α B₀ r) : 0 < r := h.1
/-- Strict positivity `0 < α k`. -/
theorem alpha_pos (h : AdaNAGGAdmissible τ α B₀ r) (k : ℕ) : 0 < α k := (h.2.1 k).1
/-- Upper bound `α k ≤ 1`. -/
theorem alpha_le_one (h : AdaNAGGAdmissible τ α B₀ r) (k : ℕ) : α k ≤ 1 := (h.2.1 k).2
/-- Lower bound `1 < τ k`. -/
theorem one_lt_tau (h : AdaNAGGAdmissible τ α B₀ r) (k : ℕ) : 1 < τ k := h.2.2.1 k
/-- Positivity `0 < B k`. -/
theorem B_pos (h : AdaNAGGAdmissible τ α B₀ r) (k : ℕ) : 0 < adaNAGGB τ α B₀ k := h.2.2.2.1 k
/-- Growth condition `1 ≤ τ k ^ 2 / (τ (k + 1) * (τ (k + 1) - 1))`. -/
theorem tau_growth (h : AdaNAGGAdmissible τ α B₀ r) (k : ℕ) :
    1 ≤ τ k ^ 2 / (τ (k + 1) * (τ (k + 1) - 1)) := h.2.2.2.2.1 k
/-- Lower bound `r / α (k + 1) ≤ adaNAGGRL τ α B₀ k`. -/
theorem rL_ge (h : AdaNAGGAdmissible τ α B₀ r) (k : ℕ) :
    r / α (k + 1) ≤ adaNAGGRL τ α B₀ k := h.2.2.2.2.2 k
/-- Positivity `0 < A_k`. -/
theorem A_pos (h : AdaNAGGAdmissible τ α B₀ r) (k : ℕ) : 0 < adaNAGGA τ α k :=
  adaNAGGA_pos (h.alpha_pos (k + 1)) (h.one_lt_tau (k + 1))
/-- Positivity `0 < τ k`. -/
theorem tau_pos (h : AdaNAGGAdmissible τ α B₀ r) (k : ℕ) : 0 < τ k :=
  zero_lt_one.trans (h.one_lt_tau k)
/-- Strict positivity of the initial step size `s₀` for admissible parameters and `0 < L₀`. -/
theorem s0_pos (h : AdaNAGGAdmissible τ α B₀ r) {L₀ : ℝ} (hL₀ : 0 < L₀) :
    0 < (adaNAGGA τ α 0 / (α 0 * τ 0)) * (r / α 1) / L₀ :=
  div_pos (mul_pos (div_pos (h.A_pos 0) (mul_pos (h.alpha_pos 0) (h.tau_pos 0)))
    (div_pos h.r_pos (h.alpha_pos 1))) hL₀
private theorem rho_lt_and_A_div_B_le (h : AdaNAGGAdmissible τ α B₀ r) (k : ℕ) :
    adaNAGGRho τ α B₀ k < α (k + 1) / r ∧ adaNAGGA τ α k / adaNAGGB τ α B₀ k ≤ α (k + 1) / r := by
  have hAB := div_pos (h.A_pos k) (h.B_pos k); have hinv := h.rL_ge k
  have hρ := adaNAGGRho_pos (B₀ := B₀) h.alpha_pos h.one_lt_tau k
  rw [adaNAGGRL_def, le_inv_comm₀ (div_pos h.r_pos (h.alpha_pos _)) (add_pos hAB hρ),
    inv_div] at hinv
  exact ⟨by linarith only [hinv, hAB], by linarith only [hinv, hρ]⟩
/-- Bound `α k * τ k ^ 2 < (τ (k + 1) - 1) ^ 2` forced by `0 < B (k + 1)`. -/
theorem alpha_mul_tau_sq_lt_tau_sub_one_sq (h : AdaNAGGAdmissible τ α B₀ r) (k : ℕ) :
    α k * τ k ^ 2 < (τ (k + 1) - 1) ^ 2 := by
  have hB := h.B_pos (k + 1); rw [adaNAGGB_succ] at hB
  refine (one_lt_div (mul_pos (h.alpha_pos k) (sq_pos_of_pos (h.tau_pos k)))).mp ?_
  by_contra! hle
  linarith only [hB, mul_nonpos_of_nonneg_of_nonpos (mul_pos (sq_pos_of_pos (h.alpha_pos (k + 1)))
    (sq_pos_of_pos (h.tau_pos (k + 1)))).le (sub_nonpos.mpr hle)]
/-- Strict inequality `r < (τ (k + 1) - 1) / τ (k + 1)`. -/
theorem r_lt_tau_sub_one_div_tau (h : AdaNAGGAdmissible τ α B₀ r) (k : ℕ) :
    r < (τ (k + 1) - 1) / τ (k + 1) := by
  have ha1 := h.alpha_pos (k + 1); have ht1 := h.one_lt_tau (k + 1)
  have hρ := (h.rho_lt_and_A_div_B_le k).1
  rw [adaNAGGRho_eq (h.alpha_pos k).ne' (h.tau_pos k).ne', adaNAGGA_def,
    div_lt_iff₀ (mul_pos (h.alpha_pos k) (sq_pos_of_pos (h.tau_pos k)))] at hρ
  have h2 := mul_lt_mul_of_pos_left (hρ.trans (mul_lt_mul_of_pos_left
    (h.alpha_mul_tau_sq_lt_tau_sub_one_sq k) (div_pos ha1 h.r_pos))) h.r_pos
  have heq : r * ((α (k + 1) / r) * (τ (k + 1) - 1) ^ 2) =
      (τ (k + 1) - 1) * (α (k + 1) * (τ (k + 1) - 1)) := by field_simp [h.r_pos.ne']
  exact (lt_div_iff₀ (h.tau_pos (k + 1))).mpr (lt_of_mul_lt_mul_right
    (by linarith only [h2, heq] : r * τ (k + 1) * (α (k + 1) * (τ (k + 1) - 1)) <
      (τ (k + 1) - 1) * (α (k + 1) * (τ (k + 1) - 1))) (mul_pos ha1 (sub_pos.mpr ht1)).le)
/-- Strict upper bound `r < 1`. -/
theorem r_lt_one (h : AdaNAGGAdmissible τ α B₀ r) : r < 1 :=
  (h.r_lt_tau_sub_one_div_tau 0).trans
    ((div_lt_one (h.tau_pos 1)).mpr (by linarith only [h.one_lt_tau 1]))
/-- Lower bound `r * adaNAGGA τ α k ≤ adaNAGGB τ α B₀ k`. -/
theorem r_mul_A_le_B (h : AdaNAGGAdmissible τ α B₀ r) (k : ℕ) :
    r * adaNAGGA τ α k ≤ adaNAGGB τ α B₀ k := by
  have hAB := (h.rho_lt_and_A_div_B_le k).2.trans
    (div_le_div_of_nonneg_right (h.alpha_le_one _) h.r_pos.le)
  rw [div_le_div_iff₀ (h.B_pos k) h.r_pos] at hAB; linarith only [hAB]
/-- Lower bound `r * adaNAGGA τ α k ≤ min (adaNAGGA τ α k) (adaNAGGB τ α B₀ k)`. -/
theorem r_mul_A_le_min_A_B (h : AdaNAGGAdmissible τ α B₀ r) (k : ℕ) :
    r * adaNAGGA τ α k ≤ min (adaNAGGA τ α k) (adaNAGGB τ α B₀ k) :=
  le_min (by nlinarith [h.r_lt_one, h.A_pos k]) (h.r_mul_A_le_B k)
/-- Lower bound `r * (α (k + 1) * τ (k + 1)^2) < adaNAGGA τ α k`. -/
theorem r_mul_alpha_tau_sq_lt_A (h : AdaNAGGAdmissible τ α B₀ r) (k : ℕ) :
    r * (α (k + 1) * τ (k + 1) ^ 2) < adaNAGGA τ α k := by
  have h1 := (lt_div_iff₀ (h.tau_pos (k + 1))).mp (h.r_lt_tau_sub_one_div_tau k)
  rw [adaNAGGA_def]; nlinarith [mul_pos (h.alpha_pos (k + 1)) (h.tau_pos (k + 1))]
/-- Uniform positive lower bound `r ^ 3 < adaNAGGA τ α k` for all `k`. -/
theorem r_cube_lt_A (h : AdaNAGGAdmissible τ α B₀ r) (k : ℕ) : r ^ 3 < adaNAGGA τ α k := by
  have hρ := (h.rho_lt_and_A_div_B_le (k + 1)).1; have ha2 := h.alpha_pos (k + 2)
  have ht2 := h.one_lt_tau (k + 2)
  rw [adaNAGGRho_eq (h.alpha_pos _).ne' (h.tau_pos _).ne', adaNAGGA_def,
    div_lt_iff₀ (mul_pos (h.alpha_pos (k + 1)) (sq_pos_of_pos (h.tau_pos (k + 1))))] at hρ
  have hτ_lb := (lt_div_iff₀ (zero_lt_one.trans ht2)).mp (h.r_lt_tau_sub_one_div_tau (k + 1))
  have hprod_lb : r < τ (k + 2) * (τ (k + 2) - 1) := by
    have := lt_mul_of_one_lt_right h.r_pos ht2; nlinarith [zero_lt_one.trans ht2]
  have hm := mul_lt_mul_of_pos_left ((mul_lt_mul_of_pos_left hprod_lb ha2).trans_eq (by ring)
    |>.trans hρ) (div_pos h.r_pos ha2)
  have heq : (r / α (k + 2)) * (α (k + 1 + 1) / r * (α (k + 1) * τ (k + 1) ^ 2)) =
      α (k + 1) * τ (k + 1) ^ 2 := by
    rw [show k + 1 + 1 = k + 2 by rfl]; field_simp [ha2.ne', h.r_pos.ne']
  have heq2 : (r / α (k + 2)) * (α (k + 2) * r) = r ^ 2 := by field_simp [ha2.ne']
  exact (show r ^ 3 = r * r ^ 2 by ring).symm ▸ (mul_lt_mul_of_pos_left
    (by linarith only [hm, heq, heq2] : r ^ 2 < α (k + 1) * τ (k + 1) ^ 2) h.r_pos).trans
    (h.r_mul_alpha_tau_sq_lt_A k)
end AdaNAGGAdmissible
end Sequences

section Algorithm
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
section
variable (f : E → ℝ) (g : E → E) (τ α : ℕ → ℝ) (s₀ B₀ : ℝ) (x₀ : E)
/-- Coupled state `(x_k, z_k, s_k)` for generalized adaptive Nesterov acceleration. -/
def adaNAGGState : ℕ → E × E × ℝ
  | 0 => (x₀, x₀, s₀)
  | k + 1 =>
    let p := adaNAGGState k
    let xNext := (1 - 1 / τ (k + 1)) • (p.1 - p.2.2 • g p.1) +
      (1 / τ (k + 1)) • (p.2.1 - (p.2.2 * α k * τ k) • g p.1)
    (xNext, p.2.1 - (p.2.2 * α k * τ k) • g p.1,
      adaMinInv (adaNAGGRs τ α k * p.2.2) (adaNAGGRL τ α B₀ k) (stepLipEst f g p.1 xNext))
/-- Primal iterate `x_k` of `AdaNAG-G`. -/
def adaNAGGX (k : ℕ) : E := (adaNAGGState f g τ α s₀ B₀ x₀ k).1
/-- Dual/anchor iterate `z_k` of `AdaNAG-G`. -/
def adaNAGGZ (k : ℕ) : E := (adaNAGGState f g τ α s₀ B₀ x₀ k).2.1
/-- Adaptive step size `s_k` of `AdaNAG-G`. -/
def adaNAGGS (k : ℕ) : ℝ := (adaNAGGState f g τ α s₀ B₀ x₀ k).2.2
/-- Intermediate gradient step `y_{k+1} = x_k - s_k • g (x_k)` of `AdaNAG-G`. -/
def adaNAGGY (k : ℕ) : E :=
  adaNAGGX f g τ α s₀ B₀ x₀ k - adaNAGGS f g τ α s₀ B₀ x₀ k • g (adaNAGGX f g τ α s₀ B₀ x₀ k)
/-- Local curvature estimator `L_{k+1} = stepLipEst f g x_k x_{k+1}` of `AdaNAG-G`. -/
def adaNAGGL (k : ℕ) : ℝ :=
  stepLipEst f g (adaNAGGX f g τ α s₀ B₀ x₀ k) (adaNAGGX f g τ α s₀ B₀ x₀ (k + 1))
/-- Definitional unfolding of `adaNAGGState`. -/
theorem adaNAGGState_def (k : ℕ) : adaNAGGState f g τ α s₀ B₀ x₀ k =
    Nat.casesOn k (x₀, x₀, s₀) fun m ↦
      let p := adaNAGGState f g τ α s₀ B₀ x₀ m
      let xNext := (1 - 1 / τ (m + 1)) • (p.1 - p.2.2 • g p.1) +
        (1 / τ (m + 1)) • (p.2.1 - (p.2.2 * α m * τ m) • g p.1)
      (xNext, p.2.1 - (p.2.2 * α m * τ m) • g p.1,
        adaMinInv (adaNAGGRs τ α m * p.2.2) (adaNAGGRL τ α B₀ m) (stepLipEst f g p.1 xNext)) := by
  cases k <;> rfl
/-- Definitional unfolding of `adaNAGGX`. -/
theorem adaNAGGX_def (k : ℕ) :
    adaNAGGX f g τ α s₀ B₀ x₀ k = (adaNAGGState f g τ α s₀ B₀ x₀ k).1 := by rfl
/-- Definitional unfolding of `adaNAGGZ`. -/
theorem adaNAGGZ_def (k : ℕ) :
    adaNAGGZ f g τ α s₀ B₀ x₀ k = (adaNAGGState f g τ α s₀ B₀ x₀ k).2.1 := by rfl
/-- Definitional unfolding of `adaNAGGS`. -/
theorem adaNAGGS_def (k : ℕ) :
    adaNAGGS f g τ α s₀ B₀ x₀ k = (adaNAGGState f g τ α s₀ B₀ x₀ k).2.2 := by rfl
/-- Definitional unfolding of `adaNAGGY`. -/
theorem adaNAGGY_def (k : ℕ) : adaNAGGY f g τ α s₀ B₀ x₀ k =
    adaNAGGX f g τ α s₀ B₀ x₀ k -
      adaNAGGS f g τ α s₀ B₀ x₀ k • g (adaNAGGX f g τ α s₀ B₀ x₀ k) := by rfl
/-- Definitional unfolding of `adaNAGGL`. -/
theorem adaNAGGL_def (k : ℕ) : adaNAGGL f g τ α s₀ B₀ x₀ k =
    stepLipEst f g (adaNAGGX f g τ α s₀ B₀ x₀ k) (adaNAGGX f g τ α s₀ B₀ x₀ (k + 1)) := by rfl
/-- Initial primal point `x_0 = x₀`. -/
@[simp] theorem adaNAGGX_zero : adaNAGGX f g τ α s₀ B₀ x₀ 0 = x₀ := by rfl
/-- Initial anchor point `z_0 = x₀`. -/
@[simp] theorem adaNAGGZ_zero : adaNAGGZ f g τ α s₀ B₀ x₀ 0 = x₀ := by rfl
/-- Initial step size `s_0 = s₀`. -/
@[simp] theorem adaNAGGS_zero : adaNAGGS f g τ α s₀ B₀ x₀ 0 = s₀ := by rfl
/-- Anchor recurrence `z_{k+1} = z_k - (s_k * α_k * τ_k) • g (x_k)`. -/
@[simp] theorem adaNAGGZ_succ (k : ℕ) : adaNAGGZ f g τ α s₀ B₀ x₀ (k + 1) =
    adaNAGGZ f g τ α s₀ B₀ x₀ k -
      (adaNAGGS f g τ α s₀ B₀ x₀ k * α k * τ k) • g (adaNAGGX f g τ α s₀ B₀ x₀ k) := by rfl
/-- Primal recurrence `x_{k+1} = (1 - 1 / τ_{k+1}) • y_{k+1} + (1 / τ_{k+1}) • z_{k+1}`. -/
@[simp] theorem adaNAGGX_succ (k : ℕ) : adaNAGGX f g τ α s₀ B₀ x₀ (k + 1) =
    (1 - 1 / τ (k + 1)) • adaNAGGY f g τ α s₀ B₀ x₀ k +
      (1 / τ (k + 1)) • adaNAGGZ f g τ α s₀ B₀ x₀ (k + 1) := by rfl
/-- Step-size recurrence `s_{k+1} = adaMinInv (r_k^s * s_k) (r_k^L) L_{k+1}`. -/
@[simp] theorem adaNAGGS_succ (k : ℕ) : adaNAGGS f g τ α s₀ B₀ x₀ (k + 1) =
    adaMinInv (adaNAGGRs τ α k * adaNAGGS f g τ α s₀ B₀ x₀ k) (adaNAGGRL τ α B₀ k)
      (adaNAGGL f g τ α s₀ B₀ x₀ k) := by rfl
end
/-- Nonnegativity of `adaNAGGL` for convex differentiable `f`. -/
theorem adaNAGGL_nonneg {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) (τ α : ℕ → ℝ) (s₀ B₀ : ℝ) (x₀ : E)
    (k : ℕ) : 0 ≤ adaNAGGL f g τ α s₀ B₀ x₀ k := stepLipEst_nonneg hconv hd _ _
/-- Strict positivity of `adaNAGGS` for all `k : ℕ`. -/
theorem adaNAGGS_pos {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) {τ α : ℕ → ℝ} {s₀ B₀ : ℝ} (hs₀ : 0 < s₀)
    (ha : ∀ j, 0 < α j) (ht : ∀ j, 1 < τ j) (hB : ∀ j, 0 < adaNAGGB τ α B₀ j) (x₀ : E) (k : ℕ) :
    0 < adaNAGGS f g τ α s₀ B₀ x₀ k := by
  induction k with
  | zero => exact hs₀
  | succ m ih =>
    rw [adaNAGGS_succ]
    exact adaMinInv_pos (mul_pos (adaNAGGRs_pos ha ht m) ih)
      (adaNAGGRL_pos ha ht (hB m)) (adaNAGGL_nonneg hconv hd τ α s₀ B₀ x₀ m)
end Algorithm

section LyapunovAndStepsize
section
variable {E : Type*} [NormedAddCommGroup E] (τ α : ℕ → ℝ) (s₀ B₀ : ℝ) (g : E → E) (x₀ xStar : E)
/-- Initial Lyapunov potential `V_{-1}` at `k = -1`. -/
def adaNAGGLyapInit : ℝ :=
  (1 / 2) * ‖x₀ - xStar‖ ^ 2 + (1 / 2) * s₀ ^ 2 * (B₀ + α 0 ^ 2 * τ 0 ^ 2) * ‖g x₀‖ ^ 2
/-- Definitional unfolding of `adaNAGGLyapInit`. -/
theorem adaNAGGLyapInit_def : adaNAGGLyapInit τ α s₀ B₀ g x₀ xStar =
    (1 / 2) * ‖x₀ - xStar‖ ^ 2 + (1 / 2) * s₀ ^ 2 * (B₀ + α 0 ^ 2 * τ 0 ^ 2) * ‖g x₀‖ ^ 2 := by rfl
end
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Lyapunov potential `V_k` for `AdaNAG-G`. -/
def adaNAGGLyap (f : E → ℝ) (g : E → E) (τ α : ℕ → ℝ) (s₀ B₀ : ℝ) (x₀ xStar : E) (k : ℕ) : ℝ :=
  adaNAGGS f g τ α s₀ B₀ x₀ (k + 1) * adaNAGGA τ α k *
      (f (adaNAGGX f g τ α s₀ B₀ x₀ k) - f xStar) +
    (1 / 2) * adaNAGGS f g τ α s₀ B₀ x₀ k ^ 2 * adaNAGGB τ α B₀ k *
      ‖g (adaNAGGX f g τ α s₀ B₀ x₀ k)‖ ^ 2 +
    (1 / 2) * ‖adaNAGGZ f g τ α s₀ B₀ x₀ (k + 1) - xStar‖ ^ 2
/-- Definitional unfolding of `adaNAGGLyap`. -/
theorem adaNAGGLyap_def (f : E → ℝ) (g : E → E) (τ α : ℕ → ℝ) (s₀ B₀ : ℝ) (x₀ xStar : E)
    (k : ℕ) : adaNAGGLyap f g τ α s₀ B₀ x₀ xStar k =
      adaNAGGS f g τ α s₀ B₀ x₀ (k + 1) * adaNAGGA τ α k *
          (f (adaNAGGX f g τ α s₀ B₀ x₀ k) - f xStar) +
        (1 / 2) * adaNAGGS f g τ α s₀ B₀ x₀ k ^ 2 * adaNAGGB τ α B₀ k *
          ‖g (adaNAGGX f g τ α s₀ B₀ x₀ k)‖ ^ 2 +
        (1 / 2) * ‖adaNAGGZ f g τ α s₀ B₀ x₀ (k + 1) - xStar‖ ^ 2 := by rfl
/-- Nonnegativity of `adaNAGGLyap` at any minimizer `xStar`. -/
theorem adaNAGGLyap_nonneg {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z) {τ α : ℕ → ℝ} {s₀ B₀ : ℝ} (hs₀ : 0 < s₀)
    (ha : ∀ j, 0 < α j) (ht : ∀ j, 1 < τ j) (hB : ∀ j, 0 < adaNAGGB τ α B₀ j) (x₀ : E)
    {xStar : E} (hmin : IsMinOn f univ xStar) (k : ℕ) :
    0 ≤ adaNAGGLyap f g τ α s₀ B₀ x₀ xStar k := by
  rw [adaNAGGLyap_def]; have := adaNAGGS_pos hconv hd hs₀ ha ht hB x₀ (k + 1)
  have := adaNAGGA_pos (ha (k + 1)) (ht (k + 1))
  have := sub_nonneg.mpr (hmin (mem_univ (adaNAGGX f g τ α s₀ B₀ x₀ k))); have := hB k; positivity
private theorem adaNAGG_x_sub_z {f : E → ℝ} {g : E → E} {τ α : ℕ → ℝ} {s₀ B₀ : ℝ} {x₀ : E}
    {k : ℕ} (ht : 1 < τ (k + 1)) :
    adaNAGGX f g τ α s₀ B₀ x₀ (k + 1) - adaNAGGZ f g τ α s₀ B₀ x₀ (k + 1) =
      -(τ (k + 1) - 1) • (adaNAGGX f g τ α s₀ B₀ x₀ (k + 1) - adaNAGGX f g τ α s₀ B₀ x₀ k +
        adaNAGGS f g τ α s₀ B₀ x₀ k • g (adaNAGGX f g τ α s₀ B₀ x₀ k)) := by
  rw [adaNAGGX_succ, adaNAGGY_def]
  set y := adaNAGGX f g τ α s₀ B₀ x₀ k -
    adaNAGGS f g τ α s₀ B₀ x₀ k • g (adaNAGGX f g τ α s₀ B₀ x₀ k)
  set z := adaNAGGZ f g τ α s₀ B₀ x₀ (k + 1)
  have h1 : (1 - 1 / τ (k + 1)) • y + (1 / τ (k + 1)) • z - z =
      (τ (k + 1) - 1) • (y - ((1 - 1 / τ (k + 1)) • y + (1 / τ (k + 1)) • z)) := by
    rw [show y - ((1 - 1 / τ (k + 1)) • y + (1 / τ (k + 1)) • z) = (1 / τ (k + 1)) • (y - z)
      by module, smul_smul, show (τ (k + 1) - 1) * (1 / τ (k + 1)) = 1 - 1 / τ (k + 1) by
      field_simp [(zero_lt_one.trans ht).ne']]; module
  rw [h1]; dsimp [y]; module
private theorem quad_form_nonneg {a b d : ℝ} {u v : E} (ha : 0 < a) (hdisc : b ^ 2 ≤ a * d) :
    0 ≤ a * ‖u‖ ^ 2 - 2 * b * ⟪u, v⟫_ℝ + d * ‖v‖ ^ 2 := by
  have hsq : ‖a • u - b • v‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 - 2 * a * b * ⟪u, v⟫_ℝ + b ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]; ring
  exact nonneg_of_mul_nonneg_right (by
    nlinarith [sq_nonneg ‖a • u - b • v‖, mul_nonneg (sub_nonneg.mpr hdisc) (sq_nonneg ‖v‖)]) ha
/-- Single-step Lyapunov decrease for locally smooth convex `f`, guarded at `L_{k+1} = 0`. -/
theorem adaNAGG_lyapunov_step {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hf : IsLocallySmooth f g) {τ α : ℕ → ℝ} {s₀ B₀ : ℝ} (hs₀ : 0 < s₀) (ha : ∀ j, 0 < α j)
    (ht : ∀ j, 1 < τ j) (hB : ∀ j, 0 < adaNAGGB τ α B₀ j) (x₀ : E) {xStar : E}
    (hmin : IsMinOn f univ xStar) (k : ℕ) :
    adaNAGGLyap f g τ α s₀ B₀ x₀ xStar (k + 1) - adaNAGGLyap f g τ α s₀ B₀ x₀ xStar k ≤
      -(1 / 2) * (if adaNAGGL f g τ α s₀ B₀ x₀ k = 0 then
          adaNAGGS f g τ α s₀ B₀ x₀ k ^ 2 * adaNAGGB τ α B₀ k
        else min (adaNAGGS f g τ α s₀ B₀ x₀ k ^ 2 * adaNAGGB τ α B₀ k)
          ((adaNAGGS f g τ α s₀ B₀ x₀ (k + 1) / adaNAGGL f g τ α s₀ B₀ x₀ k) * adaNAGGA τ α k)) *
        ‖g (adaNAGGX f g τ α s₀ B₀ x₀ k)‖ ^ 2 := by
  set xk := adaNAGGX f g τ α s₀ B₀ x₀ k; set xk1 := adaNAGGX f g τ α s₀ B₀ x₀ (k + 1)
  set zk1 := adaNAGGZ f g τ α s₀ B₀ x₀ (k + 1); set sk := adaNAGGS f g τ α s₀ B₀ x₀ k
  set sk1 := adaNAGGS f g τ α s₀ B₀ x₀ (k + 1); set sk2 := adaNAGGS f g τ α s₀ B₀ x₀ (k + 2)
  set Lk1 := adaNAGGL f g τ α s₀ B₀ x₀ k; set Ak := adaNAGGA τ α k
  set Ak1 := adaNAGGA τ α (k + 1)
  set Bk := adaNAGGB τ α B₀ k; set Bk1 := adaNAGGB τ α B₀ (k + 1); set ρk := adaNAGGRho τ α B₀ k
  have hsk_pos : 0 < sk := adaNAGGS_pos hconv hf.hasFDerivAt hs₀ ha ht hB x₀ k
  have hsk1_pos : 0 < sk1 := adaNAGGS_pos hconv hf.hasFDerivAt hs₀ ha ht hB x₀ (k + 1)
  have hAk_pos : 0 < Ak := adaNAGGA_pos (ha (k + 1)) (ht (k + 1))
  have hAk1_pos : 0 < Ak1 := adaNAGGA_pos (ha (k + 2)) (ht (k + 2))
  have hBk_pos : 0 < Bk := hB k; have hρk_pos : 0 < ρk := adaNAGGRho_pos (B₀ := B₀) ha ht k
  have hρle : ρk * sk1 ≤ sk := by
    have hineq_b : sk1 ≤ ρk⁻¹ * sk :=
      (adaMinInv_le_left _ _ _).trans
        (mul_le_mul_of_nonneg_right (adaNAGGRs_le_inv_adaNAGGRho (B₀ := B₀) ha ht k) hsk_pos.le)
    have hm := mul_le_mul_of_nonneg_left hineq_b hρk_pos.le
    rwa [mul_inv_cancel_left₀ hρk_pos.ne'] at hm
  have hineq_a : sk2 * Ak1 ≤ sk1 * (Ak + α (k + 1) * τ (k + 1)) := by
    have hm : sk2 * Ak1 ≤ (adaNAGGRs τ α (k + 1) * sk1) * Ak1 :=
      mul_le_mul_of_nonneg_right (adaMinInv_le_left _ _ _) hAk1_pos.le
    rwa [adaNAGGRs_succ, div_mul_eq_mul_div, div_mul_cancel₀ _ hAk1_pos.ne', mul_comm _ sk1] at hm
  have hterm1 : (sk1 * (Ak + α (k + 1) * τ (k + 1)) - sk2 * Ak1) * (f xStar - f xk1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hineq_a) (sub_nonpos.mpr (hmin (mem_univ xk1)))
  have hterm2 : sk1 * α (k + 1) * τ (k + 1) * (f xk1 - f xStar - ⟪g xk1, xk1 - xStar⟫_ℝ) ≤ 0 := by
    have htan := hconv.add_inner_le_of_hasFDerivAt (hf.hasFDerivAt xk1) xStar
    rw [← neg_sub xk1 xStar, inner_neg_right] at htan
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg hsk1_pos.le (ha _).le)
      (zero_lt_one.trans (ht _)).le) (by linarith only [htan])
  have hz_diff : (1 / 2 : ℝ) * ‖adaNAGGZ f g τ α s₀ B₀ x₀ (k + 2) - xStar‖ ^ 2 -
      (1 / 2 : ℝ) * ‖zk1 - xStar‖ ^ 2 = -(sk1 * α (k + 1) * τ (k + 1)) * ⟪g xk1, zk1 - xStar⟫_ℝ +
        (1 / 2) * sk1 ^ 2 * (α (k + 1) ^ 2 * τ (k + 1) ^ 2) * ‖g xk1‖ ^ 2 := by
    rw [adaNAGGZ_succ, sub_right_comm, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, real_inner_smul_right, real_inner_comm (zk1 - xStar)]; ring
  have hxz_inner : sk1 * α (k + 1) * τ (k + 1) * ⟪g xk1, xk1 - zk1⟫_ℝ =
      sk1 * Ak * ⟪g xk1, xk - xk1⟫_ℝ - sk * sk1 * Ak * ⟪g xk1, g xk⟫_ℝ := by
    rw [adaNAGG_x_sub_z (ht (k + 1)), real_inner_smul_right, inner_add_right,
      real_inner_smul_right, ← neg_sub xk xk1, inner_neg_right]
    dsimp [Ak]; rw [adaNAGGA_def]; ring
  have hbase_diff : adaNAGGLyap f g τ α s₀ B₀ x₀ xStar (k + 1) -
      adaNAGGLyap f g τ α s₀ B₀ x₀ xStar k ≤ sk1 * Ak * (f xk1 - f xk + ⟪g xk1, xk - xk1⟫_ℝ) +
        (1 / 2) * sk1 ^ 2 * (Bk1 + α (k + 1) ^ 2 * τ (k + 1) ^ 2) * ‖g xk1‖ ^ 2 -
        (1 / 2) * sk ^ 2 * Bk * ‖g xk‖ ^ 2 - sk * sk1 * Ak * ⟪g xk1, g xk⟫_ℝ := by
    have hV : adaNAGGLyap f g τ α s₀ B₀ x₀ xStar (k + 1) - adaNAGGLyap f g τ α s₀ B₀ x₀ xStar k =
        (sk2 * Ak1 * (f xk1 - f xStar) - sk1 * Ak * (f xk - f xStar)) +
          ((1 / 2) * sk1 ^ 2 * Bk1 * ‖g xk1‖ ^ 2 - (1 / 2) * sk ^ 2 * Bk * ‖g xk‖ ^ 2) +
          ((1 / 2) * ‖adaNAGGZ f g τ α s₀ B₀ x₀ (k + 2) - xStar‖ ^ 2 -
            (1 / 2) * ‖zk1 - xStar‖ ^ 2) := by rw [adaNAGGLyap_def, adaNAGGLyap_def]; ring
    rw [← sub_sub_sub_cancel_right xk1 zk1 xStar, inner_sub_right] at hxz_inner
    linarith only [hV, hz_diff, hterm1, hterm2, hxz_inner]
  have hρeq : Bk1 + α (k + 1) ^ 2 * τ (k + 1) ^ 2 = ρk * Ak := by
    dsimp [ρk]; rw [adaNAGGRho_def, div_mul_cancel₀ _ hAk_pos.ne']
  by_cases hgrad : g xk = g xk1
  · have hLk1_zero : Lk1 = 0 := stepLipEst_of_grad_eq hgrad
    simp only [hLk1_zero, ↓reduceIte]
    have h2 : (1 / 2) * sk1 ^ 2 * (Bk1 + α (k + 1) ^ 2 * τ (k + 1) ^ 2) * ‖g xk1‖ ^ 2 -
        (1 / 2) * sk ^ 2 * Bk * ‖g xk‖ ^ 2 - sk * sk1 * Ak * ⟪g xk1, g xk⟫_ℝ =
        (1 / 2) * sk1 * Ak * (ρk * sk1 - sk) * ‖g xk‖ ^ 2 -
          (1 / 2) * sk ^ 2 * Bk * ‖g xk‖ ^ 2 - (1 / 2) * sk * sk1 * Ak * ‖g xk‖ ^ 2 := by
      rw [← hgrad, real_inner_self_eq_norm_sq, hρeq]; ring
    have hbreg : sk1 * Ak * (f xk1 - f xk + ⟪g xk1, xk - xk1⟫_ℝ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hsk1_pos.le hAk_pos.le)
        (bregmanDenom_def f g xk xk1 ▸ bregmanDenom_nonpos hconv hf.hasFDerivAt xk xk1)
    have hρterm : (1 / 2) * sk1 * Ak * (ρk * sk1 - sk) * ‖g xk‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hρle)) (sq_nonneg ‖g xk‖)
    have hpos3 : (0 : ℝ) ≤ (1 / 2) * sk * sk1 * Ak * ‖g xk‖ ^ 2 := by positivity
    rw [show -(1 / 2 : ℝ) * (sk ^ 2 * Bk) * ‖g xk‖ ^ 2 = -(1 / 2 * sk ^ 2 * Bk * ‖g xk‖ ^ 2) by
      ring]; linarith only [hbase_diff, h2, hbreg, hρterm, hpos3]
  · obtain ⟨_, hLk1_pos, hLk1_eq⟩ := stepLipEst_spec_of_grad_ne hconv hf hgrad
    change 0 < Lk1 at hLk1_pos
    change f xk1 - f xk + ⟪g xk1, xk - xk1⟫_ℝ + ‖g xk - g xk1‖ ^ 2 / (2 * Lk1) = 0 at hLk1_eq
    simp only [hLk1_pos.ne', ↓reduceIte]
    have hineq_c : sk1 * Lk1 ≤ adaNAGGRL τ α B₀ k :=
      adaMinInv_mul_le (opt₁ := adaNAGGRs τ α k * sk) hLk1_pos
    have ha_pos : 0 < 1 - ρk * sk1 * Lk1 := by
      have h1 := mul_lt_mul_of_pos_left (hineq_c.trans_lt ((adaNAGGRL_def ..) ▸ inv_strictAnti₀
        hρk_pos (by linarith only [div_pos hAk_pos hBk_pos]))) hρk_pos
      rw [mul_inv_cancel₀ hρk_pos.ne'] at h1; linarith only [h1]
    have hc_pos : 0 < sk1 * Ak / (2 * Lk1) := by positivity
    set Q := (1 - ρk * sk1 * Lk1) * ‖g xk1‖ ^ 2 - 2 * (1 - sk * Lk1) * ⟪g xk1, g xk⟫_ℝ +
      (1 + (Bk / Ak) * (sk ^ 2 / sk1) * Lk1) * ‖g xk‖ ^ 2
    have hQ_eq : sk1 * Ak * (f xk1 - f xk + ⟪g xk1, xk - xk1⟫_ℝ) +
          (1 / 2) * sk1 ^ 2 * (Bk1 + α (k + 1) ^ 2 * τ (k + 1) ^ 2) * ‖g xk1‖ ^ 2 -
          (1 / 2) * sk ^ 2 * Bk * ‖g xk‖ ^ 2 - sk * sk1 * Ak * ⟪g xk1, g xk⟫_ℝ =
        -(sk1 * Ak / (2 * Lk1)) * Q := by
      rw [show f xk1 - f xk + ⟪g xk1, xk - xk1⟫_ℝ = -‖g xk - g xk1‖ ^ 2 / (2 * Lk1) by
        rw [neg_div]; exact eq_neg_of_add_eq_zero_left hLk1_eq]
      dsimp [Q]; rw [norm_sub_sq_real, real_inner_comm (g xk) (g xk1), hρeq]
      field_simp [hLk1_pos.ne', hsk1_pos.ne', hAk_pos.ne']; ring
    have hQ_le : -(sk1 * Ak / (2 * Lk1)) * Q ≤
        -(1 / 2) * min (sk ^ 2 * Bk) ((sk1 / Lk1) * Ak) * ‖g xk‖ ^ 2 := by
      by_cases hsl : sk * Lk1 ≤ 1
      · have hdisc : (1 - sk * Lk1) ^ 2 ≤ (1 - ρk * sk1 * Lk1) * 1 := by
          nlinarith only [hsl, mul_nonneg hsk_pos.le hLk1_pos.le,
            mul_le_mul_of_nonneg_right hρle hLk1_pos.le]
        have hmul := mul_le_mul_of_nonpos_left
          (by dsimp [Q]; linarith only [quad_form_nonneg (u := g xk1) (v := g xk) ha_pos hdisc] :
            (Bk / Ak) * (sk ^ 2 / sk1) * Lk1 * ‖g xk‖ ^ 2 ≤ Q) (neg_nonpos.mpr hc_pos.le)
        have hterm_eq :
            -(sk1 * Ak / (2 * Lk1)) * ((Bk / Ak) * (sk ^ 2 / sk1) * Lk1 * ‖g xk‖ ^ 2) =
            -(1 / 2) * (sk ^ 2 * Bk) * ‖g xk‖ ^ 2 := by
          field_simp [hLk1_pos.ne', hAk_pos.ne', hsk1_pos.ne']
        linarith only [mul_le_mul_of_nonneg_right (min_le_left (sk ^ 2 * Bk) ((sk1 / Lk1) * Ak))
          (sq_nonneg ‖g xk‖), hmul, hterm_eq]
      · push Not at hsl
        have hinv := (le_inv_comm₀ (mul_pos hsk1_pos hLk1_pos)
          (add_pos (div_pos hAk_pos hBk_pos) hρk_pos)).mp
          (by simpa [adaNAGGRL_def] using hineq_c : sk1 * Lk1 ≤ (Ak / Bk + ρk)⁻¹)
        have hBA : 1 ≤ (Bk / Ak) * ((sk1 * Lk1)⁻¹ - ρk) := by
          have hm := mul_le_mul_of_nonneg_left
            (by linarith only [hinv] : Ak / Bk ≤ (sk1 * Lk1)⁻¹ - ρk) (div_pos hBk_pos hAk_pos).le
          rwa [show (Bk / Ak) * (Ak / Bk) = 1 by field_simp [hAk_pos.ne', hBk_pos.ne']] at hm
        have had : (1 - sk * Lk1) ^ 2 ≤
            (1 - ρk * sk1 * Lk1) * ((Bk / Ak) * (sk ^ 2 / sk1) * Lk1) := by
          have hid : (1 - ρk * sk1 * Lk1) * ((Bk / Ak) * (sk ^ 2 / sk1) * Lk1) =
              (Bk / Ak) * ((sk1 * Lk1)⁻¹ - ρk) * (sk * Lk1) ^ 2 := by
            field_simp [hAk_pos.ne', hsk1_pos.ne', hLk1_pos.ne']
          linarith only [hid, show (1 - sk * Lk1) ^ 2 ≤ (sk * Lk1) ^ 2 by nlinarith only [hsl],
            mul_le_mul_of_nonneg_right hBA (sq_nonneg (sk * Lk1))]
        have hmul := mul_le_mul_of_nonpos_left
          (by dsimp [Q]; linarith only [quad_form_nonneg (u := g xk1) (v := g xk) ha_pos had] :
            1 * ‖g xk‖ ^ 2 ≤ Q) (neg_nonpos.mpr hc_pos.le)
        linarith only [mul_le_mul_of_nonneg_right (min_le_right (sk ^ 2 * Bk) ((sk1 / Lk1) * Ak))
          (sq_nonneg ‖g xk‖), hmul, show -(sk1 * Ak / (2 * Lk1)) * (1 * ‖g xk‖ ^ 2) =
            -(1 / 2) * ((sk1 / Lk1) * Ak) * ‖g xk‖ ^ 2 by ring]
    linarith only [hbase_diff, hQ_eq, hQ_le]
/-- Nonincreasing property `V_{k+1} ≤ V_k` for all `k ≥ 0`. -/
theorem adaNAGG_lyapunov_succ_le {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hf : IsLocallySmooth f g) {τ α : ℕ → ℝ} {s₀ B₀ : ℝ} (hs₀ : 0 < s₀) (ha : ∀ j, 0 < α j)
    (ht : ∀ j, 1 < τ j) (hB : ∀ j, 0 < adaNAGGB τ α B₀ j) (x₀ : E) {xStar : E}
    (hmin : IsMinOn f univ xStar) (k : ℕ) :
    adaNAGGLyap f g τ α s₀ B₀ x₀ xStar (k + 1) ≤ adaNAGGLyap f g τ α s₀ B₀ x₀ xStar k := by
  have := (adaNAGGS_pos hconv hf.hasFDerivAt hs₀ ha ht hB x₀ k).le
  have := (adaNAGGS_pos hconv hf.hasFDerivAt hs₀ ha ht hB x₀ (k + 1)).le
  have := adaNAGGL_nonneg hconv hf.hasFDerivAt τ α s₀ B₀ x₀ k
  have := (adaNAGGA_pos (ha (k + 1)) (ht (k + 1))).le; have := (hB k).le
  have hpos : 0 ≤ (if adaNAGGL f g τ α s₀ B₀ x₀ k = 0 then
        adaNAGGS f g τ α s₀ B₀ x₀ k ^ 2 * adaNAGGB τ α B₀ k else
        min (adaNAGGS f g τ α s₀ B₀ x₀ k ^ 2 * adaNAGGB τ α B₀ k)
          ((adaNAGGS f g τ α s₀ B₀ x₀ (k + 1) / adaNAGGL f g τ α s₀ B₀ x₀ k) *
            adaNAGGA τ α k)) * ‖g (adaNAGGX f g τ α s₀ B₀ x₀ k)‖ ^ 2 := by
    split_ifs <;> positivity
  linarith only [adaNAGG_lyapunov_step hconv hf hs₀ ha ht hB x₀ hmin k, hpos]
/-- Monotonicity `V_k ≤ V_0` for all `k : ℕ`. -/
theorem adaNAGG_lyapunov_le_zero {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hf : IsLocallySmooth f g) {τ α : ℕ → ℝ} {s₀ B₀ : ℝ} (hs₀ : 0 < s₀) (ha : ∀ j, 0 < α j)
    (ht : ∀ j, 1 < τ j) (hB : ∀ j, 0 < adaNAGGB τ α B₀ j) (x₀ : E) {xStar : E}
    (hmin : IsMinOn f univ xStar) (k : ℕ) :
    adaNAGGLyap f g τ α s₀ B₀ x₀ xStar k ≤ adaNAGGLyap f g τ α s₀ B₀ x₀ xStar 0 := by
  induction k with
  | zero => exact le_rfl
  | succ m ih => exact (adaNAGG_lyapunov_succ_le hconv hf hs₀ ha ht hB x₀ hmin m).trans ih
/-- Initial Lyapunov inequality at `k = 0` in terms of `V_{-1}` and the Bregman gap at `x₀`. -/
theorem adaNAGG_lyapunov_init {f : E → ℝ} {g : E → E} {τ α : ℕ → ℝ} {s₀ B₀ : ℝ}
    (ha : ∀ j, 0 < α j) (ht : ∀ j, 1 < τ j) (x₀ : E) {xStar : E} (hmin : IsMinOn f univ xStar) :
    adaNAGGLyap f g τ α s₀ B₀ x₀ xStar 0 ≤ adaNAGGLyapInit τ α s₀ B₀ g x₀ xStar +
      s₀ * α 0 * τ 0 * (f x₀ - f xStar - ⟪g x₀, x₀ - xStar⟫_ℝ) := by
  rw [adaNAGGLyap_def, adaNAGGLyapInit_def, zero_add, adaNAGGX_zero, adaNAGGS_zero,
    adaNAGGZ_succ, adaNAGGZ_zero, adaNAGGX_zero, adaNAGGS_zero, adaNAGGB_zero]
  have hs1_le : adaNAGGS f g τ α s₀ B₀ x₀ 1 ≤ (α 0 * τ 0 * s₀) / adaNAGGA τ α 0 := by
    rw [adaNAGGS_succ, adaNAGGS_zero, adaNAGGRs_zero]
    exact (adaMinInv_le_left ..).trans_eq (by ring)
  have hsub_nn : 0 ≤ s₀ * α 0 * τ 0 - adaNAGGS f g τ α s₀ B₀ x₀ 1 * adaNAGGA τ α 0 :=
    sub_nonneg.mpr (((le_div_iff₀ (adaNAGGA_pos (ha 1) (ht 1))).mp hs1_le).trans_eq (by ring))
  have hz1 : (1 / 2 : ℝ) * ‖(x₀ - (s₀ * α 0 * τ 0) • g x₀) - xStar‖ ^ 2 -
      (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 = -(s₀ * α 0 * τ 0) * ⟪g x₀, x₀ - xStar⟫_ℝ +
        (1 / 2) * s₀ ^ 2 * (α 0 ^ 2 * τ 0 ^ 2) * ‖g x₀‖ ^ 2 := by
    rw [sub_right_comm, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm (x₀ - xStar)]; ring
  linarith only
    [mul_nonpos_of_nonneg_of_nonpos hsub_nn (sub_nonpos.mpr (hmin (mem_univ x₀))), hz1]
/-- Global `L`-smooth convex initial bound `V_0 ≤ V_{-1} - s₀ α_0 τ_0 / (2 L) * ‖g x₀‖^2`. -/
theorem adaNAGG_lyapunov_init_lipschitzGrad {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {τ α : ℕ → ℝ} {s₀ B₀ : ℝ} (hs₀ : 0 ≤ s₀) (ha : ∀ j, 0 < α j) (ht : ∀ j, 1 < τ j)
    (x₀ : E) {xStar : E} (hmin : IsMinOn f univ xStar) :
    adaNAGGLyap f g τ α s₀ B₀ x₀ xStar 0 ≤ adaNAGGLyapInit τ α s₀ B₀ g x₀ xStar -
      (s₀ * α 0 * τ 0 / (2 * L)) * ‖g x₀‖ ^ 2 := by
  have hbreg := smooth_convex_bregman_ineq hL hconv hsmooth xStar x₀
  rw [hsmooth.grad_eq_zero_of_isMin hmin, zero_sub, norm_neg, ← neg_sub x₀ xStar,
    inner_neg_right] at hbreg
  have hmul := mul_le_mul_of_nonneg_left (show f x₀ - f xStar - ⟪g x₀, x₀ - xStar⟫_ℝ ≤
      -(1 / (2 * L)) * ‖g x₀‖ ^ 2 by linarith only [hbreg])
    (mul_nonneg (mul_nonneg hs₀ (ha 0).le) (zero_lt_one.trans (ht 0)).le)
  linarith only [adaNAGG_lyapunov_init (f := f) (g := g) (s₀ := s₀) (B₀ := B₀) ha ht x₀ hmin,
    hmul, show s₀ * α 0 * τ 0 * (-(1 / (2 * L)) * ‖g x₀‖ ^ 2) =
      -(s₀ * α 0 * τ 0 / (2 * L)) * ‖g x₀‖ ^ 2 by ring]
/-- Recursive inverse-maximum step-size lower bound `(r / α_k) * recInvMin Lseq k ≤ s_k`. -/
theorem adaNAGG_stepsize_lowerbound_recInvMin {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hd : ∀ z : E, HasFDerivAt f (innerSL ℝ (g z)) z)
    {τ α : ℕ → ℝ} {B₀ r L₀ : ℝ} (hadm : AdaNAGGAdmissible τ α B₀ r) (hL₀ : 0 < L₀) (x₀ : E) :
    let s₀ := (adaNAGGA τ α 0 / (α 0 * τ 0)) * (r / α 1) / L₀
    let Lseq : ℕ → ℝ := fun j ↦ Nat.casesOn j L₀ fun m ↦ adaNAGGL f g τ α s₀ B₀ x₀ m
    ∀ k : ℕ, 1 ≤ k → (r / α k) * recInvMin Lseq k ≤ adaNAGGS f g τ α s₀ B₀ x₀ k := by
  intro s₀ Lseq k hk; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hdiv : ∀ n : ℕ, adaNAGGL f g τ α s₀ B₀ x₀ n ≠ 0 →
      (r / α (n + 1)) * adaMinInv (recInvMin Lseq n) 1 (adaNAGGL f g τ α s₀ B₀ x₀ n) ≤
        adaNAGGRL τ α B₀ n / adaNAGGL f g τ α s₀ B₀ x₀ n := fun n hne ↦
    ((mul_le_mul_of_nonneg_left (adaMinInv_le_div hne)
      (div_pos hadm.r_pos (hadm.alpha_pos _)).le).trans_eq (by rw [mul_one_div])).trans
      (div_le_div_of_nonneg_right (hadm.rL_ge n) (adaNAGGL_nonneg hconv hd τ α s₀ B₀ x₀ n))
  induction m with
  | zero =>
    rw [zero_add, adaNAGGS_succ, adaNAGGS_zero, adaNAGGRs_zero, recInvMin_succ, recInvMin_zero]
    refine le_adaMinInv_of_le ((mul_le_mul_of_nonneg_left (adaMinInv_le_left ..)
      (div_pos hadm.r_pos (hadm.alpha_pos 1)).le).trans_eq ?_)
      (fun hne ↦ by have h := hdiv 0 hne; rwa [recInvMin_zero] at h)
    dsimp [s₀, Lseq]
    field_simp [(hadm.A_pos 0).ne', (hadm.alpha_pos 0).ne', (hadm.tau_pos 0).ne']
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 by rfl, adaNAGGS_succ, recInvMin_succ]
    refine le_adaMinInv_of_le ?_ (hdiv (m + 1))
    have hgrowth : α (m + 1) / α (m + 2) ≤ adaNAGGRs τ α (m + 1) := (adaNAGGRs_succ_eq ..) ▸
      le_mul_of_one_le_right
        (div_pos (hadm.alpha_pos _) (hadm.alpha_pos _)).le (hadm.tau_growth _)
    have hrec_nn : 0 ≤ recInvMin Lseq (m + 1) := (recInvMin_pos hL₀ (m + 1) fun j _ ↦ by
      cases j <;> [exact hL₀.le; exact adaNAGGL_nonneg hconv hd τ α s₀ B₀ x₀ _]).le
    exact ((mul_le_mul_of_nonneg_left (adaMinInv_le_left ..)
      (div_pos hadm.r_pos (hadm.alpha_pos _)).le).trans_eq
      (by field_simp [(hadm.alpha_pos (m + 1)).ne'])).trans
      (mul_le_mul hgrowth (ih (by omega)) (mul_nonneg (div_pos hadm.r_pos (hadm.alpha_pos _)).le
        hrec_nn) (adaNAGGRs_pos hadm.alpha_pos hadm.one_lt_tau _).le)
/-- Step-size lower bound `s_k ≥ (r / α_k) * (1 / L)` for `k ≥ 1` when `0 < L₀ ≤ L`. -/
theorem adaNAGG_stepsize_lowerbound_of_le {L L₀ : ℝ} (hL : 0 < L) (hL₀ : 0 < L₀) (hL₀L : L₀ ≤ L)
    {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {τ α : ℕ → ℝ} {B₀ r : ℝ} (hadm : AdaNAGGAdmissible τ α B₀ r) (x₀ : E) :
    let s₀ := (adaNAGGA τ α 0 / (α 0 * τ 0)) * (r / α 1) / L₀
    ∀ k : ℕ, 1 ≤ k → (r / α k) * (1 / L) ≤ adaNAGGS f g τ α s₀ B₀ x₀ k := by
  intro s₀ k hk
  let Lseq : ℕ → ℝ := fun j ↦ Nat.casesOn j L₀ fun m ↦ adaNAGGL f g τ α s₀ B₀ x₀ m
  have hinv := one_div_le_recInvMin (Lseq := Lseq) hL₀ hL k
    (fun j _ ↦ by cases j <;> [exact hL₀.le; exact adaNAGGL_nonneg hconv hsmooth.hasFDerivAt ..])
    (fun j _ ↦ by
      cases j <;> [exact hL₀L; exact stepLipEst_le_of_hasLipschitzGrad hL hconv hsmooth ..])
  exact (mul_le_mul_of_nonneg_left hinv (div_pos hadm.r_pos (hadm.alpha_pos k)).le).trans
    (adaNAGG_stepsize_lowerbound_recInvMin hconv hsmooth.hasFDerivAt hadm hL₀ x₀ k hk)
/-- Specialization of `adaNAGG_stepsize_lowerbound_of_le` to `initialGuessL0 g x₀ x₀Tilde`. -/
theorem adaNAGG_stepsize_lowerbound {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {τ α : ℕ → ℝ} {B₀ r : ℝ} (hadm : AdaNAGGAdmissible τ α B₀ r) {x₀ x₀Tilde : E}
    (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) :
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    let s₀ := (adaNAGGA τ α 0 / (α 0 * τ 0)) * (r / α 1) / L₀
    ∀ k : ℕ, 1 ≤ k → (r / α k) * (1 / L) ≤ adaNAGGS f g τ α s₀ B₀ x₀ k :=
  adaNAGG_stepsize_lowerbound_of_le hL hL₀
    (initialGuessL0_le_of_hasLipschitzGrad hsmooth x₀ x₀Tilde) hconv hsmooth hadm x₀
end LyapunovAndStepsize

section Convergence
section
variable {E : Type*} [NormedAddCommGroup E]
section
variable (τ α : ℕ → ℝ) (s₀ B₀ L : ℝ) (g : E → E) (x₀ xStar : E)
/-- Repaired initial energy constant `R` (`τ₀` in place of `θ₀, θ₂`, sharp `- s₀ α₀ τ₀ / L`). -/
def adaNAGGConst : ℝ :=
  ‖x₀ - xStar‖ ^ 2 + (s₀ ^ 2 * (B₀ + α 0 ^ 2 * τ 0 ^ 2) - s₀ * α 0 * τ 0 / L) * ‖g x₀‖ ^ 2
/-- Definitional unfolding of `adaNAGGConst`. -/
theorem adaNAGGConst_def : adaNAGGConst τ α s₀ B₀ L g x₀ xStar = ‖x₀ - xStar‖ ^ 2 +
    (s₀ ^ 2 * (B₀ + α 0 ^ 2 * τ 0 ^ 2) - s₀ * α 0 * τ 0 / L) * ‖g x₀‖ ^ 2 := by rfl
/-- Weak initial energy constant with `- s₀ * α 0 * τ 0 / (2 * L)`. -/
def adaNAGGConstWeak : ℝ :=
  ‖x₀ - xStar‖ ^ 2 + (s₀ ^ 2 * (B₀ + α 0 ^ 2 * τ 0 ^ 2) - s₀ * α 0 * τ 0 / (2 * L)) * ‖g x₀‖ ^ 2
/-- Definitional unfolding of `adaNAGGConstWeak`. -/
theorem adaNAGGConstWeak_def : adaNAGGConstWeak τ α s₀ B₀ L g x₀ xStar = ‖x₀ - xStar‖ ^ 2 +
    (s₀ ^ 2 * (B₀ + α 0 ^ 2 * τ 0 ^ 2) - s₀ * α 0 * τ 0 / (2 * L)) * ‖g x₀‖ ^ 2 := by rfl
end
/-- Sharp-vs-weak comparison `adaNAGGConst ≤ adaNAGGConstWeak`. -/
theorem adaNAGGConst_le_adaNAGGConstWeak {τ α : ℕ → ℝ} {s₀ B₀ L : ℝ} (hs₀ : 0 ≤ s₀)
    (ha₀ : 0 ≤ α 0) (ht₀ : 0 ≤ τ 0) (hL : 0 < L) (g : E → E) (x₀ xStar : E) :
    adaNAGGConst τ α s₀ B₀ L g x₀ xStar ≤ adaNAGGConstWeak τ α s₀ B₀ L g x₀ xStar := by
  rw [adaNAGGConst_def, adaNAGGConstWeak_def]
  nlinarith [sq_nonneg ‖g x₀‖,
    div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hs₀ ha₀) ht₀) hL (by linarith : L ≤ 2 * L)]
/-- Guarded minimum squared gradient norm `min_{i ∈ Icc 1 k} ‖g (x i)‖^2` (`0` at `k = 0`). -/
def adaNAGGMinGradSq (g : E → E) (x : ℕ → E) (k : ℕ) : ℝ :=
  if hk : 0 < k then (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) (fun i ↦ ‖g (x i)‖ ^ 2)
  else 0
/-- Characterization of `adaNAGGMinGradSq` for `0 < k`. -/
@[simp] theorem adaNAGGMinGradSq_of_pos (g : E → E) (x : ℕ → E) {k : ℕ} (hk : 0 < k) :
    adaNAGGMinGradSq g x k =
      (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) (fun i ↦ ‖g (x i)‖ ^ 2) := by
  rw [adaNAGGMinGradSq]; split_ifs; rfl
end

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
private theorem adaNAGG_lyap_le_half_const {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {τ α : ℕ → ℝ} {s₀ B₀ : ℝ} (hs₀ : 0 < s₀) (ha : ∀ j, 0 < α j) (ht : ∀ j, 1 < τ j)
    (hB : ∀ j, 0 < adaNAGGB τ α B₀ j) (x₀ : E) {xStar : E} (hmin : IsMinOn f univ xStar)
    (k : ℕ) :
    adaNAGGLyap f g τ α s₀ B₀ x₀ xStar k ≤ (1 / 2) * adaNAGGConst τ α s₀ B₀ L g x₀ xStar := by
  have hk0 := adaNAGG_lyapunov_le_zero hconv (IsLocallySmooth.of_hasLipschitzGrad hsmooth) hs₀ ha
    ht hB x₀ hmin k
  have h0 := adaNAGG_lyapunov_init_lipschitzGrad (B₀ := B₀) hL hconv hsmooth hs₀.le ha ht x₀ hmin
  rw [adaNAGGConst_def]; rw [adaNAGGLyapInit_def] at h0
  linarith only [hk0, h0, show (1 / 2 : ℝ) * (‖x₀ - xStar‖ ^ 2 +
      (s₀ ^ 2 * (B₀ + α 0 ^ 2 * τ 0 ^ 2) - s₀ * α 0 * τ 0 / L) * ‖g x₀‖ ^ 2) =
      1 / 2 * ‖x₀ - xStar‖ ^ 2 + 1 / 2 * s₀ ^ 2 * (B₀ + α 0 ^ 2 * τ 0 ^ 2) * ‖g x₀‖ ^ 2 -
      s₀ * α 0 * τ 0 / (2 * L) * ‖g x₀‖ ^ 2 by ring]
private theorem sum_Icc_one_succ (u : ℕ → ℝ) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 (m + 1), u i = u 1 + ∑ i ∈ Finset.Icc 1 m, u (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_Icc_succ_top (by omega)]; ring
/-- Generalized convergence of `AdaNAG-G` for `0 < L₀ ≤ L`, with repaired `τ₀` and sharp
constant `adaNAGGConst`. -/
theorem adaNAGG_convergence_of_le {L L₀ : ℝ} (hL : 0 < L) (hL₀ : 0 < L₀) (hL₀L : L₀ ≤ L)
    {f : E → ℝ} {g : E → E} (hconv : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) {τ α : ℕ → ℝ} {B₀ r : ℝ}
    (hadm : AdaNAGGAdmissible τ α B₀ r) (x₀ : E) {xStar : E} (hmin : IsMinOn f univ xStar) :
    let s₀ := (adaNAGGA τ α 0 / (α 0 * τ 0)) * (r / α 1) / L₀
    let x := adaNAGGX f g τ α s₀ B₀ x₀; let s := adaNAGGS f g τ α s₀ B₀ x₀
    let R := adaNAGGConst τ α s₀ B₀ L g x₀ xStar
    (∀ k : ℕ, r / L ≤ s (k + 1) * α (k + 1)) ∧
    (∀ k : ℕ, f (x k) - f xStar ≤ (1 / (2 * s (k + 1) * adaNAGGA τ α k)) * R) ∧
    (fun k : ℕ ↦ f (x k) - f xStar) =O[atTop] (fun k : ℕ ↦ L / (α k * τ k ^ 2)) ∧
    (∀ k : ℕ, ∀ hk : 0 < k, (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
      (fun i ↦ ‖g (x i)‖ ^ 2) ≤
        L ^ 2 * R / (r ^ 2 * ∑ i ∈ Finset.Icc 1 k, min (adaNAGGA τ α i) (adaNAGGB τ α B₀ i))) ∧
    (fun k : ℕ ↦ adaNAGGMinGradSq g x k) =O[atTop]
      (fun k : ℕ ↦ L ^ 2 / ∑ i ∈ Finset.Icc 1 k, α i * τ i ^ 2) := by
  intro s₀ x s R; have hf := IsLocallySmooth.of_hasLipschitzGrad hsmooth
  have hs₀ : 0 < s₀ := hadm.s0_pos hL₀
  have hs_pos := adaNAGGS_pos hconv hsmooth.hasFDerivAt hs₀ hadm.alpha_pos hadm.one_lt_tau
    hadm.B_pos x₀
  have hlyap_bd := adaNAGG_lyap_le_half_const hL hconv hsmooth hs₀ hadm.alpha_pos hadm.one_lt_tau
    hadm.B_pos x₀ hmin
  have hR_nn : 0 ≤ R := by
    linarith only [hlyap_bd 0,
      adaNAGGLyap_nonneg hconv hsmooth.hasFDerivAt hs₀ hadm.alpha_pos hadm.one_lt_tau
        hadm.B_pos x₀ hmin 0]
  have hsa : ∀ k : ℕ, r / L ≤ s (k + 1) * α (k + 1) := fun k ↦ by
    have hm := mul_le_mul_of_nonneg_right (adaNAGG_stepsize_lowerbound_of_le hL hL₀ hL₀L hconv
      hsmooth hadm x₀ (k + 1) (by omega)) (hadm.alpha_pos (k + 1)).le
    rwa [div_mul_eq_mul_div, div_mul_cancel₀ _ (hadm.alpha_pos (k + 1)).ne', mul_one_div] at hm
  have hsub : ∀ k : ℕ,
      f (x k) - f xStar ≤ (1 / (2 * s (k + 1) * adaNAGGA τ α k)) * R := fun k ↦ by
    have hVk := hlyap_bd k; rw [adaNAGGLyap_def] at hVk
    have := hs_pos k; have := hs_pos (k + 1); have := hadm.B_pos k; have := hadm.A_pos k
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith only [hVk, (by positivity : (0 : ℝ) ≤ (1 / 2) * s k ^ 2 * adaNAGGB τ α B₀ k *
      ‖g (x k)‖ ^ 2 + (1 / 2) * ‖adaNAGGZ f g τ α s₀ B₀ x₀ (k + 1) - xStar‖ ^ 2)]
  have hf_bigO : (fun k : ℕ ↦ f (x k) - f xStar) =O[atTop] (fun k : ℕ ↦ L / (α k * τ k ^ 2)) := by
    refine IsBigO.of_bound (R / (2 * r)) (Eventually.of_forall fun k ↦ ?_)
    have hατ : 0 < α k * τ k ^ 2 := mul_pos (hadm.alpha_pos k) (sq_pos_of_pos (hadm.tau_pos k))
    have hτ_le : (τ (k + 1) - 1) ^ 2 ≤ τ (k + 1) * (τ (k + 1) - 1) := by
      nlinarith [hadm.one_lt_tau (k + 1)]
    have hm := mul_le_mul (hsa k) ((hadm.alpha_mul_tau_sq_lt_tau_sub_one_sq k).le.trans hτ_le)
      hατ.le (mul_pos (hs_pos (k + 1)) (hadm.alpha_pos _)).le
    have hden : 2 * (r / L * (α k * τ k ^ 2)) ≤ 2 * s (k + 1) * adaNAGGA τ α k := by
      rw [adaNAGGA_def]; linarith only [hm, show 2 * s (k + 1) *
        (α (k + 1) * τ (k + 1) * (τ (k + 1) - 1)) =
        2 * (s (k + 1) * α (k + 1) * (τ (k + 1) * (τ (k + 1) - 1))) by ring]
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hmin (mem_univ _))),
      Real.norm_of_nonneg (div_pos hL hατ).le]
    exact (hsub k).trans ((mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le
      (mul_pos two_pos (mul_pos (div_pos hadm.r_pos hL) hατ)) hden) hR_nn).trans_eq
      (by field_simp [hadm.r_pos.ne', hL.ne', hατ.ne']))
  let M : ℕ → ℝ := fun i ↦ min (adaNAGGA τ α i) (adaNAGGB τ α B₀ i)
  let V := adaNAGGLyap f g τ α s₀ B₀ x₀ xStar; let Lk := adaNAGGL f g τ α s₀ B₀ x₀
  have hM_pos : ∀ i, 0 < M i := fun i ↦ lt_min (hadm.A_pos i) (hadm.B_pos i)
  have hsum_bd :
      ∀ k : ℕ, 0 < k → (∑ i ∈ Finset.Icc 1 k, M i * ‖g (x i)‖ ^ 2) ≤ L ^ 2 * R / r ^ 2 := by
    intro k hk
    have hstep : ∀ i : ℕ, 1 ≤ i →
        (1 / 2 : ℝ) * (r ^ 2 / L ^ 2) * M i * ‖g (x i)‖ ^ 2 ≤ V i - V (i + 1) := fun i hi ↦ by
      have hlyap := adaNAGG_lyapunov_step hconv hf hs₀ hadm.alpha_pos hadm.one_lt_tau hadm.B_pos
        x₀ hmin i
      have hs_i : r / L ≤ s i := ((mul_le_mul_of_nonneg_right (le_div_self hadm.r_pos.le
        (hadm.alpha_pos i) (hadm.alpha_le_one i)) (one_div_nonneg.mpr hL.le)).trans_eq'
        (by ring)).trans
          (adaNAGG_stepsize_lowerbound_of_le hL hL₀ hL₀L hconv hsmooth hadm x₀ i hi)
      have hs_i1 : r / L ≤ s (i + 1) := by
        have := hadm.alpha_le_one (i + 1); have := (hs_pos (i + 1)).le; nlinarith [hsa i]
      have h1 : (r ^ 2 / L ^ 2) * M i ≤ s i ^ 2 * adaNAGGB τ α B₀ i :=
        mul_le_mul ((div_pow r L 2) ▸ pow_le_pow_left₀ (div_pos hadm.r_pos hL).le hs_i 2)
          (min_le_right _ _) (hM_pos i).le (sq_nonneg _)
      have hcoeff : (r ^ 2 / L ^ 2) * M i ≤
          if Lk i = 0 then s i ^ 2 * adaNAGGB τ α B₀ i
          else min (s i ^ 2 * adaNAGGB τ α B₀ i) ((s (i + 1) / Lk i) * adaNAGGA τ α i) := by
        split_ifs with hL0
        · exact h1
        · have hLi : 0 < Lk i := lt_of_le_of_ne
            (adaNAGGL_nonneg hconv hsmooth.hasFDerivAt τ α s₀ B₀ x₀ i) (Ne.symm hL0)
          have hr2 : r ^ 2 / L ^ 2 ≤ (r / L) / L := by
            rw [div_div, ← sq]; exact div_le_div_of_nonneg_right
              (by nlinarith [hadm.r_pos, hadm.r_lt_one]) (sq_nonneg L)
          exact le_min h1 (mul_le_mul (hr2.trans (div_le_div₀ (hs_pos (i + 1)).le hs_i1 hLi
            (stepLipEst_le_of_hasLipschitzGrad hL hconv hsmooth _ _))) (min_le_left _ _)
            (hM_pos i).le (div_nonneg (hs_pos (i + 1)).le hLi.le))
      nlinarith [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖g (x i)‖)]
    have htele : ∑ i ∈ Finset.Icc 1 k, (V i - V (i + 1)) = V 1 - V (k + 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih (by omega)]; ring
    have hVk1 := adaNAGGLyap_nonneg hconv hsmooth.hasFDerivAt hs₀ hadm.alpha_pos
      hadm.one_lt_tau hadm.B_pos x₀ hmin (k + 1)
    have hsum_le : (1 / 2 : ℝ) * (r ^ 2 / L ^ 2) * ∑ i ∈ Finset.Icc 1 k, M i * ‖g (x i)‖ ^ 2 ≤
        (1 / 2) * R := by
      rw [Finset.mul_sum]; exact (Finset.sum_le_sum fun i hi ↦ (hstep i
        (Finset.mem_Icc.mp hi).1).trans_eq' (by ring)).trans
          (htele ▸ by linarith only [hlyap_bd 1, hVk1])
    exact ((le_div_iff₀' (mul_pos (by norm_num) (div_pos (sq_pos_of_pos hadm.r_pos)
      (sq_pos_of_pos hL)))).mpr hsum_le).trans_eq (by field_simp [hadm.r_pos.ne', hL.ne'])
  have hgrad_min : ∀ k : ℕ, ∀ hk : 0 < k,
      (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) (fun i ↦ ‖g (x i)‖ ^ 2) ≤
        L ^ 2 * R / (r ^ 2 * ∑ i ∈ Finset.Icc 1 k, M i) := fun k hk ↦ by
    have hm_le : (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) (fun i ↦ ‖g (x i)‖ ^ 2) *
          ∑ i ∈ Finset.Icc 1 k, M i ≤ ∑ i ∈ Finset.Icc 1 k, M i * ‖g (x i)‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦
        (mul_le_mul_of_nonneg_right (Finset.inf'_le (fun j ↦ ‖g (x j)‖ ^ 2) hi)
          (hM_pos i).le).trans_eq (mul_comm _ _)
    exact ((le_div_iff₀ (Finset.sum_pos (fun i _ ↦ hM_pos i)
      (Finset.nonempty_Icc.mpr hk))).mpr (hm_le.trans (hsum_bd k hk))).trans_eq (by ring)
  have hgrad_bigO : (fun k : ℕ ↦ adaNAGGMinGradSq g x k) =O[atTop]
      (fun k : ℕ ↦ L ^ 2 / ∑ i ∈ Finset.Icc 1 k, α i * τ i ^ 2) := by
    let c : ℝ := min r (r ^ 3 / (α 1 * τ 1 ^ 2))
    have hc_pos : 0 < c := lt_min hadm.r_pos (div_pos (pow_pos hadm.r_pos 3)
      (mul_pos (hadm.alpha_pos 1) (sq_pos_of_pos (hadm.tau_pos 1))))
    refine IsBigO.of_bound (R / (r ^ 3 * c)) (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    rw [adaNAGGMinGradSq_of_pos g x hk]
    have hατ_sum_pos : 0 < ∑ i ∈ Finset.Icc 1 k, α i * τ i ^ 2 := Finset.sum_pos
      (fun i _ ↦ mul_pos (hadm.alpha_pos i) (sq_pos_of_pos (hadm.tau_pos i)))
      (Finset.nonempty_Icc.mpr hk)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hA_sum : c * ∑ i ∈ Finset.Icc 1 (m + 1), α i * τ i ^ 2 ≤
        ∑ i ∈ Finset.Icc 1 (m + 1), adaNAGGA τ α i := by
      rw [sum_Icc_one_succ (fun i ↦ α i * τ i ^ 2) m, Finset.sum_Icc_succ_top (by omega), mul_add]
      have h1 := ((le_div_iff₀ (mul_pos (hadm.alpha_pos 1) (sq_pos_of_pos (hadm.tau_pos 1)))).mp
        (min_le_right r (r ^ 3 / (α 1 * τ 1 ^ 2)))).trans (hadm.r_cube_lt_A (m + 1)).le
      have h2 : c * ∑ i ∈ Finset.Icc 1 m, α (i + 1) * τ (i + 1) ^ 2 ≤
          ∑ i ∈ Finset.Icc 1 m, adaNAGGA τ α i := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_pos (hadm.alpha_pos _)
            (sq_pos_of_pos (hadm.tau_pos _))).le).trans (hadm.r_mul_alpha_tau_sq_lt_A i).le
      linarith only [h1, h2]
    have hmin_sum : r * (c * ∑ i ∈ Finset.Icc 1 (m + 1), α i * τ i ^ 2) ≤
        ∑ i ∈ Finset.Icc 1 (m + 1), M i :=
      ((mul_le_mul_of_nonneg_left hA_sum hadm.r_pos.le).trans_eq (Finset.mul_sum _ _ _)).trans
        (Finset.sum_le_sum fun i _ ↦ hadm.r_mul_A_le_min_A_B i)
    rw [Real.norm_of_nonneg (Finset.le_inf' _ _ fun _ _ ↦ sq_nonneg _),
      Real.norm_of_nonneg (div_nonneg (sq_nonneg L) hατ_sum_pos.le)]
    exact (hgrad_min (m + 1) hk).trans
      ((div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg L) hR_nn)
        (mul_pos (sq_pos_of_pos hadm.r_pos) (mul_pos (mul_pos hadm.r_pos hc_pos) hατ_sum_pos))
        (mul_le_mul_of_nonneg_left (hmin_sum.trans_eq' (by ring)) (sq_nonneg r))).trans_eq
        (by field_simp [hadm.r_pos.ne', hc_pos.ne', hατ_sum_pos.ne']))
  exact ⟨hsa, hsub, hf_bigO, hgrad_min, hgrad_bigO⟩
/-- Main convergence theorem for `AdaNAG-G` specialized to `L₀ = initialGuessL0 g x₀ x₀Tilde`. -/
theorem adaNAGG_convergence {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {τ α : ℕ → ℝ} {B₀ r : ℝ} (hadm : AdaNAGGAdmissible τ α B₀ r)
    {x₀ x₀Tilde xStar : E} (hmin : IsMinOn f univ xStar)
    (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) :
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    let s₀ := (adaNAGGA τ α 0 / (α 0 * τ 0)) * (r / α 1) / L₀
    let x := adaNAGGX f g τ α s₀ B₀ x₀; let s := adaNAGGS f g τ α s₀ B₀ x₀
    let R := adaNAGGConst τ α s₀ B₀ L g x₀ xStar
    (∀ k : ℕ, r / L ≤ s (k + 1) * α (k + 1)) ∧
    (∀ k : ℕ, f (x k) - f xStar ≤ (1 / (2 * s (k + 1) * adaNAGGA τ α k)) * R) ∧
    (fun k : ℕ ↦ f (x k) - f xStar) =O[atTop] (fun k : ℕ ↦ L / (α k * τ k ^ 2)) ∧
    (∀ k : ℕ, ∀ hk : 0 < k, (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
      (fun i ↦ ‖g (x i)‖ ^ 2) ≤
        L ^ 2 * R / (r ^ 2 * ∑ i ∈ Finset.Icc 1 k, min (adaNAGGA τ α i) (adaNAGGB τ α B₀ i))) ∧
    (fun k : ℕ ↦ adaNAGGMinGradSq g x k) =O[atTop]
      (fun k : ℕ ↦ L ^ 2 / ∑ i ∈ Finset.Icc 1 k, α i * τ i ^ 2) :=
  adaNAGG_convergence_of_le hL hL₀ (initialGuessL0_le_of_hasLipschitzGrad hsmooth x₀ x₀Tilde)
    hconv hsmooth hadm x₀ hmin
/-- Weak-constant form of `adaNAGG_convergence` with `- s₀ α₀ τ₀ / (2 L)` (`τ₀` repaired). -/
theorem adaNAGG_convergence_weak {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {τ α : ℕ → ℝ} {B₀ r : ℝ} (hadm : AdaNAGGAdmissible τ α B₀ r)
    {x₀ x₀Tilde xStar : E} (hmin : IsMinOn f univ xStar)
    (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) :
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    let s₀ := (adaNAGGA τ α 0 / (α 0 * τ 0)) * (r / α 1) / L₀
    let x := adaNAGGX f g τ α s₀ B₀ x₀; let s := adaNAGGS f g τ α s₀ B₀ x₀
    let Rw := adaNAGGConstWeak τ α s₀ B₀ L g x₀ xStar
    (∀ k : ℕ, f (x k) - f xStar ≤ (1 / (2 * s (k + 1) * adaNAGGA τ α k)) * Rw) ∧
    (∀ k : ℕ, ∀ hk : 0 < k, (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
      (fun i ↦ ‖g (x i)‖ ^ 2) ≤
        L ^ 2 * Rw /
          (r ^ 2 * ∑ i ∈ Finset.Icc 1 k, min (adaNAGGA τ α i) (adaNAGGB τ α B₀ i))) := by
  intro L₀ s₀ x s Rw
  obtain ⟨_, hsub, _, hgrad, _⟩ := adaNAGG_convergence hL hconv hsmooth hadm hmin hL₀
  have hs₀ : 0 < s₀ := hadm.s0_pos hL₀
  have hle := adaNAGGConst_le_adaNAGGConstWeak (B₀ := B₀) hs₀.le (hadm.alpha_pos 0).le
    (hadm.tau_pos 0).le hL g x₀ xStar
  refine ⟨fun k ↦ (hsub k).trans ?_, fun k hk ↦ (hgrad k hk).trans ?_⟩
  · have := adaNAGGS_pos hconv hsmooth.hasFDerivAt hs₀ hadm.alpha_pos hadm.one_lt_tau
      hadm.B_pos x₀ (k + 1); have := hadm.A_pos k
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (sq_nonneg L)) (mul_pos
      (sq_pos_of_pos hadm.r_pos) (Finset.sum_pos (fun i _ ↦ lt_min (hadm.A_pos i) (hadm.B_pos i))
        (Finset.nonempty_Icc.mpr hk))).le
end Convergence

section AsymptoticStepsize
/-- Bernoulli-type lower bound `1 + ∑ a_i ≤ ∏ (1 + a_i)` for nonnegative sequences. -/
theorem one_add_sum_le_prod_one_add {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) (s : Finset ℕ) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    rw [Finset.sum_insert his, Finset.prod_insert his]
    have hsum : 0 ≤ ∑ j ∈ s, a j := Finset.sum_nonneg fun j _ ↦ ha j
    exact (by nlinarith [ha i, hsum] : 1 + (a i + ∑ j ∈ s, a j) ≤
      (1 + a i) * (1 + ∑ j ∈ s, a j)).trans (mul_le_mul_of_nonneg_left ih (by linarith [ha i]))
/-- Shifted harmonic sum identity comparing `range (N + m)` with `Ico 1 N`. -/
theorem sum_range_one_div_eq_add_Ico (m : ℕ) :
    ∀ N : ℕ, 1 ≤ N → (∑ i ∈ Finset.range (m + 1), (1 : ℝ) / ((i : ℝ) + 1)) +
        ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / ((k : ℝ) + (m : ℝ) + 1) =
      ∑ i ∈ Finset.range (N + m), (1 : ℝ) / ((i : ℝ) + 1) := by
  intro N hN; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hN
  induction d with
  | zero => simp [add_comm]
  | succ d ih =>
    rw [show d + 1 + 1 = (d + 1) + 1 by rfl, Finset.sum_Ico_succ_top (by omega), ← add_assoc,
      ih (by omega), show d + 1 + 1 + m = (d + 1 + m) + 1 by omega, Finset.sum_range_succ]
    push_cast; ring
/-- Ratio identity for shifted `TauCeti.chambolleDossalWeight`. -/
theorem chambolleDossalWeight_ratio_eq {p : ℝ} (hp : 0 < p) (m k : ℕ) :
    let τ : ℕ → ℝ := fun j ↦ TauCeti.chambolleDossalWeight p (j + m)
    τ k ^ 2 / (τ (k + 1) * (τ (k + 1) - 1)) =
      1 + ((p - 2) * ((k : ℝ) + m + p + 1) + 1) /
        (((k : ℝ) + m + 1) * ((k : ℝ) + m + p + 1)) := by
  intro τ; dsimp only [τ]
  rw [TauCeti.chambolleDossalWeight_def, TauCeti.chambolleDossalWeight_def,
    show ((k + 1 + m : ℕ) : ℝ) = (k : ℝ) + m + 1 by push_cast; ring,
    show ((k + m : ℕ) : ℝ) = (k : ℝ) + m by push_cast; ring]
  field_simp [hp.ne', (by positivity : (k : ℝ) + m + 1 ≠ 0),
    (by positivity : (k : ℝ) + m + 1 + p ≠ 0)]; ring
/-- Product divergence for `τ_k = TauCeti.chambolleDossalWeight p (k + m)` when `2 < p`. -/
theorem chambolleDossalWeight_prod_tendsto_atTop {p : ℝ} (hp : 2 < p) (m : ℕ) :
    let τ : ℕ → ℝ := fun j ↦ TauCeti.chambolleDossalWeight p (j + m)
    Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.Ico 1 N, τ k ^ 2 / (τ (k + 1) * (τ (k + 1) - 1)))
      atTop atTop := by
  intro τ; have hp0 : 0 < p := by linarith
  let a : ℕ → ℝ := fun k ↦ (p - 2) / ((k : ℝ) + m + 1)
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ div_nonneg (by linarith) (by positivity)
  have hterm : ∀ k : ℕ, 1 + a k ≤ τ k ^ 2 / (τ (k + 1) * (τ (k + 1) - 1)) := fun k ↦ by
    rw [chambolleDossalWeight_ratio_eq hp0 m k]
    have hden1 : (0 : ℝ) < (k : ℝ) + m + 1 := by positivity
    have hden2 : (0 : ℝ) < (k : ℝ) + m + p + 1 := by positivity
    linarith [(div_le_div_iff₀ hden1 (mul_pos hden1 hden2)).mpr
      (by nlinarith [hden1] : (p - 2) * (((k : ℝ) + m + 1) * ((k : ℝ) + m + p + 1)) ≤
        ((p - 2) * ((k : ℝ) + m + p + 1) + 1) * ((k : ℝ) + m + 1))]
  have hprod_lb : ∀ N : ℕ, 1 ≤ N →
      1 + (p - 2) * ((∑ i ∈ Finset.range (N + m), (1 : ℝ) / ((i : ℝ) + 1)) -
        ∑ i ∈ Finset.range (m + 1), (1 : ℝ) / ((i : ℝ) + 1)) ≤
        ∏ k ∈ Finset.Ico 1 N, τ k ^ 2 / (τ (k + 1) * (τ (k + 1) - 1)) := fun N hN ↦ by
    have h1 := (one_add_sum_le_prod_one_add ha_nn (Finset.Ico 1 N)).trans
      (Finset.prod_le_prod₀ (fun k _ ↦ by linarith [ha_nn k]) fun k _ ↦ hterm k)
    have hcon : ∑ k ∈ Finset.Ico 1 N, a k =
        (p - 2) * ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / ((k : ℝ) + (m : ℝ) + 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [a]; ring
    have hsum_eq : ∑ k ∈ Finset.Ico 1 N, (1 : ℝ) / ((k : ℝ) + (m : ℝ) + 1) =
        (∑ i ∈ Finset.range (N + m), (1 : ℝ) / ((i : ℝ) + 1)) -
          ∑ i ∈ Finset.range (m + 1), (1 : ℝ) / ((i : ℝ) + 1) := by
      linarith only [sum_range_one_div_eq_add_Ico m N hN]
    rw [hcon, hsum_eq] at h1; exact h1
  exact tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, hprod_lb⟩)
    (tendsto_const_nhds.add_atTop
      (((Real.tendsto_sum_range_one_div_nat_succ_atTop.comp (tendsto_add_atTop_nat m)).atTop_add
        tendsto_const_nhds).const_mul_atTop (by linarith)))
private theorem prod_Ico_alpha_div {α : ℕ → ℝ} (ha : ∀ j, α j ≠ 0) (N : ℕ) :
    ∀ d : ℕ, ∏ m ∈ Finset.Ico N (N + d), (α m / α (m + 1)) = α N / α (N + d) := by
  intro d; induction d with
  | zero => simp [div_self (ha N)]
  | succ d ih =>
    rw [← add_assoc, Finset.prod_Ico_succ_top (by omega), ih]; field_simp [ha _, ha _]
private theorem prod_Ico_one_split (g : ℕ → ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∀ d : ℕ, ∏ m ∈ Finset.Ico 1 (N + d), g m =
      (∏ m ∈ Finset.Ico 1 N, g m) * (∏ m ∈ Finset.Ico N (N + d), g m) := by
  intro d; induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.prod_Ico_succ_top (by omega),
      Finset.prod_Ico_succ_top (by omega), ih]; ring
section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- Eventual step-size lower bound: for every `ε > 0`, eventually `(rBar - ε) / L ≤ s (k + 1)`. -/
theorem adaNAGG_asymptotic_stepsize_eventually {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {τ α : ℕ → ℝ} {s₀ B₀ r : ℝ} (hs₀ : 0 < s₀) (hadm : AdaNAGGAdmissible τ α B₀ r)
    (x₀ : E) {rBar : ℝ} (hrBar : Tendsto (fun k ↦ adaNAGGRL τ α B₀ k) atTop (𝓝 rBar))
    (hRs : ∃ N : ℕ, ∀ k ≥ N, 1 ≤ adaNAGGRs τ α k)
    (hprod : Tendsto (fun M : ℕ ↦ ∏ k ∈ Finset.Ico 1 M, τ k ^ 2 / (τ (k + 1) * (τ (k + 1) - 1)))
      atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, (rBar - ε) / L ≤ adaNAGGS f g τ α s₀ B₀ x₀ (k + 1) := by
  let s := adaNAGGS f g τ α s₀ B₀ x₀
  rcases le_or_gt (rBar - ε) 0 with hle | hpos
  · exact Eventually.of_forall fun k ↦ (div_nonpos_of_nonpos_of_nonneg hle hL.le).trans
      (adaNAGGS_pos hconv hsmooth.hasFDerivAt hs₀ hadm.alpha_pos hadm.one_lt_tau
        hadm.B_pos x₀ (k + 1)).le
  · obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hrBar) ε hε; obtain ⟨N₂, hN₂⟩ := hRs
    let N : ℕ := max 1 (max N₁ N₂); have hN_ge1 : 1 ≤ N := le_max_left _ _
    have hN_rL : ∀ k ≥ N, rBar - ε ≤ adaNAGGRL τ α B₀ k := fun k hk ↦ by
      have hd := (hN₁ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)).le
      rw [Real.dist_eq, abs_le] at hd; linarith only [hd.1]
    have hN_rs : ∀ k ≥ N, 1 ≤ adaNAGGRs τ α k := fun k hk ↦
      hN₂ k (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
    have hpersist : ∀ M ≥ N, (rBar - ε) / L ≤ s M → ∀ m ≥ M, (rBar - ε) / L ≤ s m := by
      intro M hMN hM m hm; induction m, hm using Nat.le_induction with
      | base => exact hM
      | succ m hm ih =>
        refine le_adaMinInv_of_le (((mul_le_mul_of_nonneg_right (hN_rs m (le_trans hMN hm))
          (div_nonneg hpos.le hL.le)).trans_eq' (one_mul _)).trans (mul_le_mul_of_nonneg_left ih
          (adaNAGGRs_pos hadm.alpha_pos hadm.one_lt_tau m).le)) fun hne ↦
          div_le_div₀ (adaNAGGRL_pos hadm.alpha_pos hadm.one_lt_tau (hadm.B_pos m)).le
            (hN_rL m (le_trans hMN hm)) (lt_of_le_of_ne
              (adaNAGGL_nonneg hconv hsmooth.hasFDerivAt τ α s₀ B₀ x₀ m) (Ne.symm hne))
            (stepLipEst_le_of_hasLipschitzGrad hL hconv hsmooth _ _)
    have hex : ∃ M ≥ N, (rBar - ε) / L ≤ s M := by
      by_contra! hcon
      have hact : ∀ m ≥ N, s (m + 1) = adaNAGGRs τ α m * s m := fun m hm ↦ by
        have hm1 : s (m + 1) < (rBar - ε) / L := hcon (m + 1) (by omega)
        change adaMinInv (adaNAGGRs τ α m * s m) (adaNAGGRL τ α B₀ m)
          (adaNAGGL f g τ α s₀ B₀ x₀ m) = _
        by_cases hL0 : adaNAGGL f g τ α s₀ B₀ x₀ m = 0
        · rw [hL0, adaMinInv_zero]
        · have hdiv := div_le_div₀
            (adaNAGGRL_pos hadm.alpha_pos hadm.one_lt_tau (hadm.B_pos m)).le (hN_rL m hm)
            (lt_of_le_of_ne (adaNAGGL_nonneg hconv hsmooth.hasFDerivAt τ α s₀ B₀ x₀ m)
              (Ne.symm hL0)) (stepLipEst_le_of_hasLipschitzGrad hL hconv hsmooth _ _)
          have hm1' : min (adaNAGGRs τ α m * s m)
              (adaNAGGRL τ α B₀ m / adaNAGGL f g τ α s₀ B₀ x₀ m) < (rBar - ε) / L := by
            simpa [s, adaNAGGS_succ, adaMinInv_of_ne_zero hL0] using hm1
          rw [adaMinInv_of_ne_zero hL0]
          exact min_eq_left
            (le_of_not_gt fun hlt ↦ by linarith only [hm1', hdiv, min_eq_right hlt.le])
      have hiter : ∀ d : ℕ, s (N + d) = (∏ m ∈ Finset.Ico N (N + d), adaNAGGRs τ α m) * s N := by
        intro d; induction d with
        | zero => simp
        | succ d ih =>
          rw [← add_assoc, hact (N + d) (by omega), ih, Finset.prod_Ico_succ_top (by omega)]; ring
      let gτ : ℕ → ℝ := fun k ↦ τ k ^ 2 / (τ (k + 1) * (τ (k + 1) - 1))
      have hgτ_pos : ∀ k, 0 < gτ k := fun k ↦ div_pos (sq_pos_of_pos (hadm.tau_pos k))
        (mul_pos (hadm.tau_pos (k + 1)) (sub_pos.mpr (hadm.one_lt_tau (k + 1))))
      let P₀ : ℝ := ∏ k ∈ Finset.Ico 1 N, gτ k
      have hP₀_pos : 0 < P₀ := Finset.prod_pos fun k _ ↦ hgτ_pos k
      have hsN_pos := adaNAGGS_pos hconv hsmooth.hasFDerivAt hs₀ hadm.alpha_pos
        hadm.one_lt_tau hadm.B_pos x₀ N
      have hs_lb : ∀ d : ℕ, (α N * s N / P₀) * ∏ k ∈ Finset.Ico 1 (N + d), gτ k ≤ s (N + d) := by
        intro d; rw [hiter d]
        have hfac : ∏ m ∈ Finset.Ico N (N + d), adaNAGGRs τ α m =
            (∏ m ∈ Finset.Ico N (N + d), (α m / α (m + 1))) *
              ∏ m ∈ Finset.Ico N (N + d), gτ m := by
          rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun m hm ↦ ?_
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
            (Nat.ne_of_gt (hN_ge1.trans (Finset.mem_Ico.mp hm).1))
          exact adaNAGGRs_succ_eq τ α j
        have hP_eq : ∏ k ∈ Finset.Ico N (N + d), gτ k = (∏ k ∈ Finset.Ico 1 (N + d), gτ k) / P₀ :=
          (prod_Ico_one_split gτ hN_ge1 d) ▸ (mul_div_cancel_left₀ _ hP₀_pos.ne').symm
        rw [hfac, prod_Ico_alpha_div (fun j ↦ (hadm.alpha_pos j).ne') N d, hP_eq]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_div_self (hadm.alpha_pos N).le (hadm.alpha_pos _) (hadm.alpha_le_one _))
          (div_nonneg (Finset.prod_nonneg fun k _ ↦ (hgτ_pos k).le) hP₀_pos.le))
          hsN_pos.le).trans_eq' (by ring)
      have htend : Tendsto (fun d : ℕ ↦ s (N + d)) atTop atTop :=
        tendsto_atTop_mono hs_lb (((hprod.comp (tendsto_add_atTop_nat N)).congr fun d ↦ by
          dsimp [gτ]; rw [add_comm N d]).const_mul_atTop
          (div_pos (mul_pos (hadm.alpha_pos N) hsN_pos) hP₀_pos))
      obtain ⟨d, hd⟩ := eventually_atTop.mp (htend.eventually_ge_atTop ((rBar - ε) / L))
      exact absurd (hd d le_rfl) (not_le.mpr (hcon (N + d) (by omega)))
    obtain ⟨M, hMN, hM⟩ := hex
    exact eventually_atTop.mpr ⟨M, fun k hk ↦ hpersist M hMN hM (k + 1) (by omega)⟩
private theorem eventually_shift_succ {p : ℕ → Prop} (h : ∀ᶠ k in atTop, p (k + 1)) :
    ∀ᶠ k in atTop, p k := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  exact eventually_atTop.mpr ⟨N + 1, fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); exact hN m (by omega)⟩
private theorem ereal_liminf_ge_of_eventually {s : ℕ → ℝ} {L rBar : ℝ} (hL : 0 < L)
    (h : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ k in atTop, (rBar - ε) / L ≤ s k) :
    ((rBar / L : ℝ) : EReal) ≤ Filter.liminf (fun k : ℕ ↦ (s k : EReal)) atTop := by
  rw [le_liminf_iff]; intro b hb
  cases b using EReal.rec with
  | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact absurd hb (not_lt.mpr le_top)
  | coe c =>
    have hc : c < rBar / L := EReal.coe_lt_coe_iff.mp hb
    refine (h (mul_pos (mul_pos (sub_pos.mpr hc) hL) (by norm_num : (0 : ℝ) < 1 / 2))).mono
      fun k hk ↦ EReal.coe_lt_coe_iff.mpr (lt_of_lt_of_le (by
        rw [lt_div_iff₀ hL]; field_simp [hL.ne']; linarith only [(lt_div_iff₀ hL).mp hc]) hk)
private theorem real_liminf_ge_of_eventually {s : ℕ → ℝ} {L rBar : ℝ} (hL : 0 < L)
    (h : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ k in atTop, (rBar - ε) / L ≤ s k)
    (hcob : IsCoboundedUnder (· ≥ ·) atTop s) : rBar / L ≤ Filter.liminf s atTop := by
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hle := Filter.le_liminf_of_le hcob (h (mul_pos hδ hL))
  linarith only [hle, show rBar / L - δ = (rBar - δ * L) / L by field_simp [hL.ne']]
/-- Unconditional `EReal` `liminf` bound for `AdaNAG-G` step sizes. -/
theorem adaNAGG_asymptotic_stepsize_ereal_liminf {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {τ α : ℕ → ℝ} {s₀ B₀ r : ℝ} (hs₀ : 0 < s₀) (hadm : AdaNAGGAdmissible τ α B₀ r)
    (x₀ : E) {rBar : ℝ} (hrBar : Tendsto (fun k ↦ adaNAGGRL τ α B₀ k) atTop (𝓝 rBar))
    (hRs : ∃ N : ℕ, ∀ k ≥ N, 1 ≤ adaNAGGRs τ α k)
    (hprod : Tendsto (fun M : ℕ ↦ ∏ k ∈ Finset.Ico 1 M, τ k ^ 2 / (τ (k + 1) * (τ (k + 1) - 1)))
      atTop atTop) :
    ((rBar / L : ℝ) : EReal) ≤
      Filter.liminf (fun k : ℕ ↦ (adaNAGGS f g τ α s₀ B₀ x₀ (k + 1) : EReal)) atTop :=
  ereal_liminf_ge_of_eventually hL fun hε ↦
    adaNAGG_asymptotic_stepsize_eventually hL hconv hsmooth hs₀ hadm x₀ hrBar hRs hprod hε
/-- Real-valued `liminf` bound `rBar / L ≤ Filter.liminf (fun k ↦ s (k + 1)) atTop`
under `IsCoboundedUnder (· ≥ ·)`. -/
theorem adaNAGG_asymptotic_stepsize_liminf {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {τ α : ℕ → ℝ} {s₀ B₀ r : ℝ} (hs₀ : 0 < s₀) (hadm : AdaNAGGAdmissible τ α B₀ r)
    (x₀ : E) {rBar : ℝ} (hrBar : Tendsto (fun k ↦ adaNAGGRL τ α B₀ k) atTop (𝓝 rBar))
    (hRs : ∃ N : ℕ, ∀ k ≥ N, 1 ≤ adaNAGGRs τ α k)
    (hprod : Tendsto (fun M : ℕ ↦ ∏ k ∈ Finset.Ico 1 M, τ k ^ 2 / (τ (k + 1) * (τ (k + 1) - 1)))
      atTop atTop)
    (hcob : IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ adaNAGGS f g τ α s₀ B₀ x₀ (k + 1))) :
    rBar / L ≤ Filter.liminf (fun k ↦ adaNAGGS f g τ α s₀ B₀ x₀ (k + 1)) atTop :=
  real_liminf_ge_of_eventually hL (fun hε ↦
    adaNAGG_asymptotic_stepsize_eventually hL hconv hsmooth hs₀ hadm x₀ hrBar hRs hprod hε) hcob
/-- Asymptotic `liminf` lower bound `1 / (3 * L)` when `r_k^L → 1 / 3` and the product
diverges. -/
theorem asymptotic_liminf_one_third {L : ℝ} (hL : 0 < L) {f : E → ℝ} {g : E → E}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {τ α : ℕ → ℝ} {s₀ B₀ r : ℝ} (hs₀ : 0 < s₀) (hadm : AdaNAGGAdmissible τ α B₀ r) (x₀ : E)
    (hrBar : Tendsto (fun k ↦ adaNAGGRL τ α B₀ k) atTop (𝓝 (1 / 3)))
    (hRs : ∃ N : ℕ, ∀ k ≥ N, 1 ≤ adaNAGGRs τ α k)
    (hprod : Tendsto (fun M : ℕ ↦ ∏ k ∈ Finset.Ico 1 M, τ k ^ 2 / (τ (k + 1) * (τ (k + 1) - 1)))
      atTop atTop) :
    let s := adaNAGGS f g τ α s₀ B₀ x₀
    ((1 / (3 * L) : ℝ) : EReal) ≤ Filter.liminf (fun k : ℕ ↦ (s k : EReal)) atTop ∧
      (IsCoboundedUnder (· ≥ ·) atTop s → 1 / (3 * L) ≤ Filter.liminf s atTop) := by
  intro s
  have hev : ∀ {ε : ℝ}, 0 < ε → ∀ᶠ k in atTop, (1 / 3 - ε) / L ≤ s k := fun {ε} hε ↦
    eventually_shift_succ (adaNAGG_asymptotic_stepsize_eventually hL hconv hsmooth hs₀ hadm x₀
      hrBar hRs hprod hε)
  have hlim_eq : (1 / 3 : ℝ) / L = 1 / (3 * L) := by ring
  exact ⟨hlim_eq ▸ ereal_liminf_ge_of_eventually hL hev,
    fun hcob ↦ hlim_eq ▸ real_liminf_ge_of_eventually hL hev hcob⟩
end
end AsymptoticStepsize

end Papers.arxiv_2505_11670

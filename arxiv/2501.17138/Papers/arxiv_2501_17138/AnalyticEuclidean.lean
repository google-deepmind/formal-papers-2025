module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giovani Peruzzo, "Useful trick to compute
   correlation functions of composite operators", arXiv:2501.17138 (v3),
   https://arxiv.org/abs/2501.17138. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Analytic Euclidean Path-Integral Formulation on a Finite Lattice
Main declarations: `compositePowerOp`, `actionB`, `sourcedActionB`, `ZAnal`, `WAnal`,
`ZBAnal`, `WBAnal`, `Z'BAnal`, `W'BAnal`, `ZModAnal`, `WModAnal`,
`ward_identity_W'B_anal`, `master_equation_from_ward`, `master_equation_from_gaussian`,
`phi4_nonvacuity_master_equation`, `gaussian_collapse_phi2`, under standard Lean axioms.
Source: Sections 2–4 & Appendix A of `arXiv:2501.17138v3` (Eqs. (105), (152), (175), (192),
(228), (332), (394), (405), (415), (417), (421)–(422), Fig. 7); errata at line 184 & Eq. (192).
-/

public section
namespace Papers.arxiv_2501_17138
open MeasureTheory Real Set Filter ProbabilityTheory
open scoped ContDiff BigOperators Topology

section Actions
/-- Local composite operator `O(x) = (φ x)^n / n!` on a finite Euclidean lattice. -/
noncomputable def compositePowerOp {V : Type*} (n : ℕ) (φ : V → ℝ) (x : V) : ℝ :=
  φ x ^ n / (Nat.factorial n : ℝ)
theorem compositePowerOp_def {V : Type*} (n : ℕ) :
    compositePowerOp (V := V) n = fun φ x ↦ φ x ^ n / (Nat.factorial n : ℝ) := by rfl
@[simp] theorem compositePowerOp_apply {V : Type*} (n : ℕ) (φ : V → ℝ) (x : V) :
    compositePowerOp n φ x = φ x ^ n / (Nat.factorial n : ℝ) := by rfl
theorem compositePowerOp_two {V : Type*} (φ : V → ℝ) (x : V) :
    compositePowerOp 2 φ x = φ x ^ 2 / 2 := by simp
variable {V : Type*} [Fintype V] (S : (V → ℝ) → ℝ) (O : (V → ℝ) → V → ℝ)
/-- Auxiliary-field Euclidean action `S_B` coupling `B` to `O` via `α`. -/
noncomputable def actionB (α : ℝ) (φ B : V → ℝ) : ℝ := S φ + ∑ x, (B x ^ 2 / 2 - α * B x * O φ x)
theorem actionB_def (α : ℝ) :
    actionB S O α = fun φ B ↦ S φ + ∑ x, (B x ^ 2 / 2 - α * B x * O φ x) := by rfl
@[simp] theorem actionB_apply (α : ℝ) (φ B : V → ℝ) :
    actionB S O α φ B = S φ + ∑ x, (B x ^ 2 / 2 - α * B x * O φ x) := by rfl
/-- Sourced auxiliary-field action `S'_B = S_B + ∑ x, ρ x * O φ x`. -/
noncomputable def sourcedActionB (ρ : V → ℝ) (α : ℝ) (φ B : V → ℝ) : ℝ :=
  actionB S O α φ B + ∑ x, ρ x * O φ x
theorem sourcedActionB_def (ρ : V → ℝ) (α : ℝ) :
    sourcedActionB S O ρ α = fun φ B ↦ actionB S O α φ B + ∑ x, ρ x * O φ x := by rfl
@[simp] theorem sourcedActionB_apply (ρ : V → ℝ) (α : ℝ) (φ B : V → ℝ) :
    sourcedActionB S O ρ α φ B = actionB S O α φ B + ∑ x, ρ x * O φ x := by rfl
theorem sourcedActionB_zero_rho (α : ℝ) (φ B : V → ℝ) :
    sourcedActionB S O 0 α φ B = actionB S O α φ B := by simp
theorem sourcedActionB_zero_alpha (ρ φ B : V → ℝ) : sourcedActionB S O ρ 0 φ B =
    (S φ + ∑ x, ρ x * O φ x) + ∑ x, B x ^ 2 / 2 := by
  simp only [sourcedActionB_apply, actionB_apply, zero_mul, sub_zero]; ring
end Actions

section EulerLagrange
variable {V : Type*} [Fintype V] [DecidableEq V] (S : (V → ℝ) → ℝ) (O : (V → ℝ) → V → ℝ)
private theorem sum_update_split (f : V → ℝ → ℝ) (g : V → ℝ) (x : V) (t : ℝ) :
    (∑ y : V, f y (Function.update g x t y)) = f x t + ∑ y ∈ Finset.univ.erase x, f y (g y) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), Function.update_self]; congr 1
  exact Finset.sum_congr rfl fun y h ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase h)]
/-- Derivative of `b ↦ actionB S O α φ (Function.update B x b)` at `B x` is `B x - α * O φ x`. -/
theorem hasDerivAt_actionB_update (α : ℝ) (φ B : V → ℝ) (x : V) : HasDerivAt
    (fun b : ℝ ↦ actionB S O α φ (Function.update B x b)) (B x - α * O φ x) (B x) := by
  rw [show (fun b : ℝ ↦ actionB S O α φ (Function.update B x b)) = fun b ↦ S φ + ((b ^ 2 / 2 -
      α * b * O φ x) + ∑ y ∈ Finset.univ.erase x, (B y ^ 2 / 2 - α * B y * O φ y)) from
    funext fun _ ↦ by
      simp only [actionB_apply]; rw [sum_update_split (fun y t ↦ t ^ 2 / 2 - α * t * O φ y)]]
  exact (((((hasDerivAt_pow 2 (B x)).div_const 2).sub (((hasDerivAt_id (B x)).const_mul
    α).mul_const (O φ x))).congr_deriv (by simp)).add_const _).const_add _
/-- Coordinate derivative `δ S_B / δ B(x)` equals `B x - α * O φ x`. -/
theorem deriv_actionB_update (α : ℝ) (φ B : V → ℝ) (x : V) : deriv (fun b : ℝ ↦
    actionB S O α φ (Function.update B x b)) (B x) = B x - α * O φ x :=
  (hasDerivAt_actionB_update S O α φ B x).deriv
/-- Corrected Euler-Lagrange equation: `δ S_B / δ B(x) = 0 ↔ B(x) = + α * O(x)`. -/
theorem deriv_actionB_update_eq_zero_iff (α : ℝ) (φ B : V → ℝ) (x : V) : deriv (fun b : ℝ ↦
    actionB S O α φ (Function.update B x b)) (B x) = 0 ↔ B x = α * O φ x := by
  rw [deriv_actionB_update, sub_eq_zero]
/-- Derivative of `S'_B` with respect to `B(x)`. -/
theorem hasDerivAt_sourcedActionB_B_update (ρ : V → ℝ) (α : ℝ) (φ B : V → ℝ) (x : V) : HasDerivAt
    (fun b : ℝ ↦ sourcedActionB S O ρ α φ (Function.update B x b)) (B x - α * O φ x) (B x) := by
  simpa only [sourcedActionB_apply] using (hasDerivAt_actionB_update S O α φ B x).add_const _
/-- Derivative of `S'_B` with respect to `ρ(x)` is `O φ x`. -/
theorem hasDerivAt_sourcedActionB_rho_update (ρ : V → ℝ) (α : ℝ) (φ B : V → ℝ) (x : V) :
    HasDerivAt (fun r : ℝ ↦ sourcedActionB S O (Function.update ρ x r) α φ B) (O φ x) (ρ x) := by
  rw [show (fun r ↦ sourcedActionB S O (Function.update ρ x r) α φ B) = fun r ↦ actionB S O α φ B
      + (r * O φ x + ∑ y ∈ Finset.univ.erase x, ρ y * O φ y) from funext fun _ ↦ by
    simp only [sourcedActionB_apply]; rw [sum_update_split (fun y t ↦ t * O φ y)]]
  exact ((((hasDerivAt_id (ρ x)).mul_const _).congr_deriv (one_mul _)).add_const _).const_add _
/-- Classical Ward identity for `S'_B`: `δS'_B/δB(x) = B(x) - α * δS'_B/δρ(x)`. -/
theorem sourcedActionB_classical_ward (ρ : V → ℝ) (α : ℝ) (φ B : V → ℝ) (x : V) :
    deriv (fun b : ℝ ↦ sourcedActionB S O ρ α φ (Function.update B x b)) (B x) =
      B x - α * deriv (fun r ↦ sourcedActionB S O (Function.update ρ x r) α φ B) (ρ x) := by
  rw [(hasDerivAt_sourcedActionB_B_update S O ρ α φ B x).deriv,
    (hasDerivAt_sourcedActionB_rho_update S O ρ α φ B x).deriv]
/-- Counterexample refuting the negative-sign claim `B x = -(α * O φ x)` for `S_B`. -/
theorem errata_eom_sign_counterexample :
    ¬ (∀ B : Fin 1 → ℝ, (deriv (fun b : ℝ ↦ actionB (fun _ ↦ (0 : ℝ)) (fun _ _ ↦ (1 : ℝ)) 1
        (fun _ ↦ 0) (Function.update B 0 b)) (B 0) = 0) ↔ B 0 = -(1 * (1 : ℝ))) := by
  intro h; linarith [(h (fun _ ↦ 1)).mp (by rw [deriv_actionB_update_eq_zero_iff]; norm_num)]
end EulerLagrange

section PathIntegrals
variable {V : Type*} [Fintype V] (S : (V → ℝ) → ℝ) (O : (V → ℝ) → V → ℝ)
/-- Unnormalized generating functional `Z_0[Jφ, ρ]`. -/
noncomputable def unnormZ (Jφ ρ : V → ℝ) : ℝ :=
  ∫ φ, exp (-(S φ + ∑ x, Jφ x * φ x + ∑ x, ρ x * O φ x))
theorem unnormZ_def : unnormZ S O =
    fun Jφ ρ ↦ ∫ φ, exp (-(S φ + ∑ x, Jφ x * φ x + ∑ x, ρ x * O φ x)) := by rfl
@[simp] theorem unnormZ_apply (Jφ ρ : V → ℝ) :
    unnormZ S O Jφ ρ = ∫ φ, exp (-(S φ + ∑ x, Jφ x * φ x + ∑ x, ρ x * O φ x)) := by rfl
/-- Partition function `∫ φ, exp(-S φ)`. -/
noncomputable def partitionS : ℝ := ∫ φ, exp (-S φ)
theorem partitionS_def : partitionS S = ∫ φ, exp (-S φ) := by rfl
/-- Normalized generating functional `Z[Jφ, ρ]`. -/
noncomputable def ZAnal (Jφ ρ : V → ℝ) : ℝ := unnormZ S O Jφ ρ / partitionS S
theorem Z_anal_def : ZAnal S O = fun Jφ ρ ↦ unnormZ S O Jφ ρ / partitionS S := by rfl
@[simp] theorem Z_anal_apply (Jφ ρ : V → ℝ) :
    ZAnal S O Jφ ρ = unnormZ S O Jφ ρ / partitionS S := by rfl
/-- Connected generating functional `W[Jφ, ρ] = -log Z[Jφ, ρ]`. -/
noncomputable def WAnal (Jφ ρ : V → ℝ) : ℝ := -log (ZAnal S O Jφ ρ)
theorem W_anal_def : WAnal S O = fun Jφ ρ ↦ -log (ZAnal S O Jφ ρ) := by rfl
@[simp] theorem W_anal_apply (Jφ ρ : V → ℝ) :
    WAnal S O Jφ ρ = -log (ZAnal S O Jφ ρ) := by rfl
/-- Auxiliary-field partition function `∫ φ B, exp(-S_B)`. -/
noncomputable def partitionB (α : ℝ) : ℝ := ∫ φ, ∫ B, exp (-actionB S O α φ B)
theorem partitionB_def (α : ℝ) : partitionB S O α = ∫ φ, ∫ B, exp (-actionB S O α φ B) := by rfl
/-- Unnormalized auxiliary-field generating functional `Z_{B,0}[Jφ, JB, α]`. -/
noncomputable def unnormZB (Jφ JB : V → ℝ) (α : ℝ) : ℝ :=
  ∫ φ, ∫ B, exp (-(actionB S O α φ B + ∑ x, Jφ x * φ x + ∑ x, JB x * B x))
theorem unnormZB_def : unnormZB S O = fun Jφ JB α ↦
    ∫ φ, ∫ B, exp (-(actionB S O α φ B + ∑ x, Jφ x * φ x + ∑ x, JB x * B x)) := by rfl
@[simp] theorem unnormZB_apply (Jφ JB : V → ℝ) (α : ℝ) : unnormZB S O Jφ JB α =
    ∫ φ, ∫ B, exp (-(actionB S O α φ B + ∑ x, Jφ x * φ x + ∑ x, JB x * B x)) := by rfl
/-- Normalized auxiliary-field generating functional `Z_B[Jφ, JB, α]`. -/
noncomputable def ZBAnal (Jφ JB : V → ℝ) (α : ℝ) : ℝ := unnormZB S O Jφ JB α / partitionB S O α
theorem ZB_anal_def :
    ZBAnal S O = fun Jφ JB α ↦ unnormZB S O Jφ JB α / partitionB S O α := by rfl
@[simp] theorem ZB_anal_apply (Jφ JB : V → ℝ) (α : ℝ) :
    ZBAnal S O Jφ JB α = unnormZB S O Jφ JB α / partitionB S O α := by rfl
/-- Connected auxiliary-field generating functional `W_B[Jφ, JB, α]`. -/
noncomputable def WBAnal (Jφ JB : V → ℝ) (α : ℝ) : ℝ := -log (ZBAnal S O Jφ JB α)
theorem WB_anal_def : WBAnal S O = fun Jφ JB α ↦ -log (ZBAnal S O Jφ JB α) := by rfl
@[simp] theorem WB_anal_apply (Jφ JB : V → ℝ) (α : ℝ) :
    WBAnal S O Jφ JB α = -log (ZBAnal S O Jφ JB α) := by rfl
/-- Extended unnormalized auxiliary-field generating functional `Z'_{B,0}[Jφ, JB, ρ, α]`. -/
noncomputable def unnormZ'B (Jφ JB ρ : V → ℝ) (α : ℝ) : ℝ :=
  ∫ φ, ∫ B, exp (-(sourcedActionB S O ρ α φ B + ∑ x, Jφ x * φ x + ∑ x, JB x * B x))
theorem unnormZ'B_def : unnormZ'B S O = fun Jφ JB ρ α ↦
    ∫ φ, ∫ B, exp (-(sourcedActionB S O ρ α φ B + ∑ x, Jφ x * φ x + ∑ x, JB x * B x)) := by rfl
@[simp] theorem unnormZ'B_apply (Jφ JB ρ : V → ℝ) (α : ℝ) : unnormZ'B S O Jφ JB ρ α =
    ∫ φ, ∫ B, exp (-(sourcedActionB S O ρ α φ B + ∑ x, Jφ x * φ x + ∑ x, JB x * B x)) := by rfl
/-- Extended normalized auxiliary-field generating functional `Z'_B[Jφ, JB, ρ, α]`. -/
noncomputable def Z'BAnal (Jφ JB ρ : V → ℝ) (α : ℝ) : ℝ :=
  unnormZ'B S O Jφ JB ρ α / partitionB S O α
theorem Z'B_anal_def :
    Z'BAnal S O = fun Jφ JB ρ α ↦ unnormZ'B S O Jφ JB ρ α / partitionB S O α := by rfl
@[simp] theorem Z'B_anal_apply (Jφ JB ρ : V → ℝ) (α : ℝ) :
    Z'BAnal S O Jφ JB ρ α = unnormZ'B S O Jφ JB ρ α / partitionB S O α := by rfl
/-- Extended connected auxiliary-field generating functional `W'_B[Jφ, JB, ρ, α]`. -/
noncomputable def W'BAnal (Jφ JB ρ : V → ℝ) (α : ℝ) : ℝ := -log (Z'BAnal S O Jφ JB ρ α)
theorem W'B_anal_def : W'BAnal S O = fun Jφ JB ρ α ↦ -log (Z'BAnal S O Jφ JB ρ α) := by rfl
@[simp] theorem W'B_anal_apply (Jφ JB ρ : V → ℝ) (α : ℝ) :
    W'BAnal S O Jφ JB ρ α = -log (Z'BAnal S O Jφ JB ρ α) := by rfl
/-- Modified effective action `S_mod = S - (α^2 / 2) ∑ O^2`. -/
noncomputable def modifiedAction (α : ℝ) (φ : V → ℝ) : ℝ := S φ - α ^ 2 / 2 * ∑ x, O φ x ^ 2
theorem modifiedAction_def (α : ℝ) :
    modifiedAction S O α = fun φ ↦ S φ - α ^ 2 / 2 * ∑ x, O φ x ^ 2 := by rfl
@[simp] theorem modifiedAction_apply (α : ℝ) (φ : V → ℝ) :
    modifiedAction S O α φ = S φ - α ^ 2 / 2 * ∑ x, O φ x ^ 2 := by rfl
/-- Partition function `∫ φ, exp(-S_mod)`. -/
noncomputable def partitionMod (α : ℝ) : ℝ := ∫ φ, exp (-modifiedAction S O α φ)
theorem partitionMod_def (α : ℝ) :
    partitionMod S O α = ∫ φ, exp (-modifiedAction S O α φ) := by rfl
/-- Unnormalized generating functional of the modified effective action. -/
noncomputable def unnormZMod (Jφ ρ : V → ℝ) (α : ℝ) : ℝ :=
  ∫ φ, exp (-(modifiedAction S O α φ + ∑ x, Jφ x * φ x + ∑ x, ρ x * O φ x))
theorem unnormZMod_def : unnormZMod S O = fun Jφ ρ α ↦
    ∫ φ, exp (-(modifiedAction S O α φ + ∑ x, Jφ x * φ x + ∑ x, ρ x * O φ x)) := by rfl
@[simp] theorem unnormZMod_apply (Jφ ρ : V → ℝ) (α : ℝ) : unnormZMod S O Jφ ρ α =
    ∫ φ, exp (-(modifiedAction S O α φ + ∑ x, Jφ x * φ x + ∑ x, ρ x * O φ x)) := by rfl
/-- Normalized generating functional of the modified effective action. -/
noncomputable def ZModAnal (Jφ ρ : V → ℝ) (α : ℝ) : ℝ :=
  unnormZMod S O Jφ ρ α / partitionMod S O α
theorem ZMod_anal_def :
    ZModAnal S O = fun Jφ ρ α ↦ unnormZMod S O Jφ ρ α / partitionMod S O α := by rfl
@[simp] theorem ZMod_anal_apply (Jφ ρ : V → ℝ) (α : ℝ) :
    ZModAnal S O Jφ ρ α = unnormZMod S O Jφ ρ α / partitionMod S O α := by rfl
/-- Connected generating functional of the modified effective action. -/
noncomputable def WModAnal (Jφ ρ : V → ℝ) (α : ℝ) : ℝ := -log (ZModAnal S O Jφ ρ α)
theorem WMod_anal_def : WModAnal S O = fun Jφ ρ α ↦ -log (ZModAnal S O Jφ ρ α) := by rfl
@[simp] theorem WMod_anal_apply (Jφ ρ : V → ℝ) (α : ℝ) :
    WModAnal S O Jφ ρ α = -log (ZModAnal S O Jφ ρ α) := by rfl
theorem unnormZ'B_zero_rho (Jφ JB : V → ℝ) (α : ℝ) :
    unnormZ'B S O Jφ JB 0 α = unnormZB S O Jφ JB α := by simp
theorem Z'B_anal_zero_rho (Jφ JB : V → ℝ) (α : ℝ) :
    Z'BAnal S O Jφ JB 0 α = ZBAnal S O Jφ JB α := by simp
/-- Boundary specialization `W'_B[Jφ, JB, 0, α] = W_B[Jφ, JB, α]`. -/
theorem W'B_anal_zero_rho (Jφ JB : V → ℝ) (α : ℝ) :
    W'BAnal S O Jφ JB 0 α = WBAnal S O Jφ JB α := by simp
end PathIntegrals

section GaussianElimination
variable {V : Type*} [Fintype V] (S : (V → ℝ) → ℝ) (O : (V → ℝ) → V → ℝ)
/-- One-dimensional shifted Gaussian integral `∫ b, exp(-(b^2/2 - c*b))`. -/
theorem integral_exp_neg_sq_half_sub_mul (c : ℝ) :
    ∫ b : ℝ, exp (-(b ^ 2 / 2 - c * b)) = √(2 * π) * exp (c ^ 2 / 2) := by
  rw [show (fun b : ℝ ↦ exp (-(b ^ 2 / 2 - c * b))) = fun b ↦ exp (c ^ 2 / 2) *
      exp (-(1 / 2 : ℝ) * (b - c) ^ 2) from funext fun _ ↦ by rw [← exp_add]; congr 1; ring,
    integral_const_mul, integral_sub_right_eq_self (fun b : ℝ ↦ exp (-(1 / 2 : ℝ) * b ^ 2)) c,
    integral_gaussian, mul_comm, show π / (1 / 2 : ℝ) = 2 * π by ring]
/-- Finite-product shifted Gaussian integral over `V → ℝ`. -/
theorem integral_exp_neg_sum_sq_half_sub_mul (c : V → ℝ) :
    ∫ B : V → ℝ, exp (-∑ x, (B x ^ 2 / 2 - c x * B x)) =
      √(2 * π) ^ Fintype.card V * exp ((1 / 2 : ℝ) * ∑ x, c x ^ 2) := by
  rw [show (fun B : V → ℝ ↦ exp (-∑ x, (B x ^ 2 / 2 - c x * B x))) = fun B ↦ ∏ x, exp
      (-(B x ^ 2 / 2 - c x * B x)) from funext fun _ ↦ by rw [← Finset.sum_neg_distrib, exp_sum],
    integral_fintype_prod_volume_eq_prod (fun x (b : ℝ) ↦ exp (-(b ^ 2 / 2 - c x * b)))]
  simp_rw [integral_exp_neg_sq_half_sub_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, ← exp_sum, Finset.mul_sum]
  congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Closed-form Gaussian integral over `B` in the sourced auxiliary action `S'_B`. -/
theorem integral_B_exp_neg_sourcedActionB (Jφ JB ρ : V → ℝ) (α : ℝ) (φ : V → ℝ) :
    (∫ B, exp (-(sourcedActionB S O ρ α φ B + ∑ x, Jφ x * φ x + ∑ x, JB x * B x))) =
      √(2 * π) ^ Fintype.card V * exp ((1 / 2 : ℝ) * ∑ x, JB x ^ 2) *
        exp (-(modifiedAction S O α φ + ∑ x, Jφ x * φ x + ∑ x, (ρ x + α * JB x) * O φ x)) := by
  have hpt (B : V → ℝ) : -(sourcedActionB S O ρ α φ B + ∑ x, Jφ x * φ x + ∑ x, JB x * B x) =
      -(S φ + ∑ x, Jφ x * φ x + ∑ x, ρ x * O φ x) +
      -∑ x, (B x ^ 2 / 2 - (α * O φ x - JB x) * B x) := by
    simp only [sourcedActionB_apply, actionB_apply]
    linarith [show ∑ x, (B x ^ 2 / 2 - α * B x * O φ x) + ∑ x, JB x * B x =
      ∑ x, (B x ^ 2 / 2 - (α * O φ x - JB x) * B x) by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  simp_rw [hpt, exp_add, integral_const_mul, integral_exp_neg_sum_sq_half_sub_mul]
  rw [mul_left_comm, ← exp_add, mul_assoc (√(2 * π) ^ Fintype.card V), ← exp_add]; congr 2
  simp only [modifiedAction_apply, sub_sq, mul_pow, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, add_mul, mul_assoc, ← Finset.mul_sum]
  simp_rw [mul_comm (O φ _) (JB _)]; ring
/-- Counterexample showing `∫ B, exp(-S_B)` depends non-trivially on `φ`. -/
theorem errata_partitionB_normalization_counterexample :
    let S : (Fin 1 → ℝ) → ℝ := fun φ ↦ φ 0 ^ 2 / 2
    let O : (Fin 1 → ℝ) → Fin 1 → ℝ := compositePowerOp 2
    (∫ B : Fin 1 → ℝ, exp (-actionB S O 1 (fun _ ↦ 0) B)) ≠
      (∫ B : Fin 1 → ℝ, exp (-actionB S O 1 (fun _ ↦ 1) B)) := by
  intro S O heq
  have h0 := integral_B_exp_neg_sourcedActionB S O 0 0 0 1 (fun _ ↦ 0)
  have h1 := integral_B_exp_neg_sourcedActionB S O 0 0 0 1 (fun _ ↦ 1)
  simp only [sourcedActionB_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, S, O,
    modifiedAction_apply, Fintype.card_fin, pow_one, mul_zero, mul_one, compositePowerOp_two,
    Fin.sum_univ_one] at h0 h1
  rw [h0, h1, mul_assoc, mul_assoc, ← exp_add, ← exp_add] at heq
  exact absurd (exp_injective (mul_left_cancel₀ (by positivity : √(2 * π) ≠ 0) heq)) (by norm_num)
/-- Gaussian elimination on `unnormZ'B`. -/
theorem unnormZ'B_eq_gaussian_eliminated (Jφ JB ρ : V → ℝ) (α : ℝ) : unnormZ'B S O Jφ JB ρ α =
    √(2 * π) ^ Fintype.card V * exp ((1 / 2 : ℝ) * ∑ x, JB x ^ 2) *
      unnormZMod S O Jφ (ρ + α • JB) α := by
  rw [unnormZ'B_apply]; simp_rw [integral_B_exp_neg_sourcedActionB, integral_const_mul]; rfl
/-- Factorization of `partitionB` into the Gaussian `B`-prefactor times `partitionMod`. -/
theorem partitionB_eq (α : ℝ) :
    partitionB S O α = √(2 * π) ^ Fintype.card V * partitionMod S O α := by
  simpa [unnormZ'B_apply, sourcedActionB_zero_rho, partitionB_def, unnormZMod_apply,
    partitionMod_def] using unnormZ'B_eq_gaussian_eliminated S O 0 0 0 α
/-- Exact Gaussian elimination formula for `Z'_B`. -/
theorem Z'B_anal_eq (Jφ JB ρ : V → ℝ) (α : ℝ) : Z'BAnal S O Jφ JB ρ α =
    exp ((1 / 2 : ℝ) * ∑ x, JB x ^ 2) * ZModAnal S O Jφ (ρ + α • JB) α := by
  rw [Z'B_anal_apply, unnormZ'B_eq_gaussian_eliminated, partitionB_eq, ZMod_anal_apply]
  field_simp [(by positivity : √(2 * π) ^ Fintype.card V ≠ 0)]
/-- Closed-form Gaussian identity: `W'_B = -(1 / 2) ∑ (JB x)^2 + W_mod(Jφ, ρ + α • JB, α)`. -/
theorem W'B_anal_eq (Jφ JB ρ : V → ℝ) (α : ℝ) (hnum : 0 < unnormZMod S O Jφ (ρ + α • JB) α)
    (hden : 0 < partitionMod S O α) : W'BAnal S O Jφ JB ρ α =
      -(1 / 2 : ℝ) * ∑ x, JB x ^ 2 + WModAnal S O Jφ (ρ + α • JB) α := by
  rw [W'B_anal_apply, Z'B_anal_eq, ZMod_anal_apply,
    log_mul (exp_ne_zero _) (div_pos hnum hden).ne', log_exp, ← ZMod_anal_apply, WMod_anal_apply]
  ring
theorem Z'B_anal_zero_alpha (Jφ ρ : V → ℝ) : Z'BAnal S O Jφ 0 ρ 0 = ZAnal S O Jφ ρ := by
  rw [Z'B_anal_eq]; simp [partitionMod_def, partitionS_def]
theorem W'B_anal_zero_alpha (Jφ ρ : V → ℝ) : W'BAnal S O Jφ 0 ρ 0 = WAnal S O Jφ ρ := by
  rw [W'B_anal_apply, Z'B_anal_zero_alpha, W_anal_apply]
/-- One-dimensional Gaussian IBP identity `∫ b, (b - c) * exp(-(b^2/2 - c*b)) = 0`. -/
theorem schwingerDyson_B_ibp_single (c : ℝ) :
    ∫ b : ℝ, (b - c) * exp (-(b ^ 2 / 2 - c * b)) = 0 := by
  have hc := integral_neg_eq_self (fun b : ℝ ↦ b * exp (-(1 / 2 : ℝ) * b ^ 2)) volume
  simp only [neg_mul, neg_sq, integral_neg] at hc
  have h0 : ∫ b : ℝ, b * exp (-(1 / 2 : ℝ) * b ^ 2) = 0 := by
    simp only [neg_mul] at hc ⊢; linarith
  rw [show (fun b : ℝ ↦ (b - c) * exp (-(b ^ 2 / 2 - c * b))) = fun b ↦ exp (c ^ 2 / 2) *
      ((b - c) * exp (-(1 / 2 : ℝ) * (b - c) ^ 2)) from funext fun _ ↦ by
      rw [← mul_assoc, mul_comm (exp (c ^ 2 / 2)), mul_assoc, ← exp_add]; congr 2; ring,
    integral_const_mul, integral_sub_right_eq_self (fun b : ℝ ↦ b * exp (-(1 / 2 : ℝ) * b ^ 2)) c,
    h0, mul_zero]
end GaussianElimination

section WardAndMasterEquation
private theorem isOpen_forall_abs_lt {E V : Type*} [TopologicalSpace E] [Finite V]
    {f : E → V → ℝ} (hf : Continuous f) (c : ℝ) : IsOpen {p | ∀ x, |f p x| < c} := by
  rw [show {p : E | ∀ x, |f p x| < c} = ⋂ x : V, {p | |f p x| < c} by ext; simp]
  exact isOpen_iInter_of_finite fun x ↦ isOpen_Iio.preimage ((continuous_apply x).comp hf).abs
/-- Open parameter domain `expMomentDomain` for `(Jφ, ρ, α)`. -/
def expMomentDomain (V : Type*) (δ η : ℝ) : Set ((V → ℝ) × (V → ℝ) × ℝ) :=
  {p | (∀ x, |p.1 x| < η) ∧ (∀ x, |p.2.1 x| < η) ∧ |p.2.2| < δ}
@[simp] theorem mem_expMomentDomain {V : Type*} {δ η : ℝ} {p : (V → ℝ) × (V → ℝ) × ℝ} :
    p ∈ expMomentDomain V δ η ↔
      (∀ x, |p.1 x| < η) ∧ (∀ x, |p.2.1 x| < η) ∧ |p.2.2| < δ := Iff.rfl
/-- `expMomentDomain` is open when `V` is finite. -/
theorem isOpen_expMomentDomain {V : Type*} [Finite V] (δ η : ℝ) :
    IsOpen (expMomentDomain V δ η) :=
  (isOpen_forall_abs_lt (f := fun p : (V → ℝ) × (V → ℝ) × ℝ ↦ p.1) (by fun_prop) η).inter <|
    (isOpen_forall_abs_lt (f := fun p : (V → ℝ) × (V → ℝ) × ℝ ↦ p.2.1) (by fun_prop) η).inter <|
      isOpen_Iio.preimage (f := fun p : (V → ℝ) × (V → ℝ) × ℝ ↦ |p.2.2|) (by fun_prop)
/-- Extended open parameter domain `extMomentDomain` for `(Jφ, JB, ρ, α)`. -/
def extMomentDomain (V : Type*) (δ η : ℝ) : Set ((V → ℝ) × (V → ℝ) × (V → ℝ) × ℝ) :=
  {q | (∀ x, |q.1 x| < η) ∧ (∀ x, |q.2.2.1 x + q.2.2.2 * q.2.1 x| < η) ∧ |q.2.2.2| < δ}
@[simp] theorem mem_extMomentDomain {V : Type*} {δ η : ℝ} {q : (V → ℝ) × (V → ℝ) × (V → ℝ) × ℝ} :
    q ∈ extMomentDomain V δ η ↔
      (∀ x, |q.1 x| < η) ∧ (∀ x, |q.2.2.1 x + q.2.2.2 * q.2.1 x| < η) ∧ |q.2.2.2| < δ := Iff.rfl
/-- `extMomentDomain` is open when `V` is finite. -/
theorem isOpen_extMomentDomain {V : Type*} [Finite V] (δ η : ℝ) :
    IsOpen (extMomentDomain V δ η) :=
  (isOpen_forall_abs_lt (f := fun q : (V → ℝ) × (V → ℝ) × (V → ℝ) × ℝ ↦ q.1) (by fun_prop)
    η).inter <| (isOpen_forall_abs_lt (f := fun q : (V → ℝ) × (V → ℝ) × (V → ℝ) × ℝ ↦
      fun x ↦ q.2.2.1 x + q.2.2.2 * q.2.1 x) (by fun_prop) η).inter <|
    isOpen_Iio.preimage (f := fun q : (V → ℝ) × (V → ℝ) × (V → ℝ) × ℝ ↦ |q.2.2.2|) (by fun_prop)
private theorem cd_fst {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {U : Set (E₁ × E₂)} (hU : IsOpen U)
    {H : E₁ × E₂ → ℝ} (hH : ContDiffOn ℝ ∞ H U) {x : E₁} {y : E₂} (h : (x, y) ∈ U) :
    ContDiffAt ℝ ∞ (fun x' ↦ H (x', y)) x :=
  (hH.contDiffAt (hU.mem_nhds h)).comp x (f := fun x' ↦ (x', y)) (by fun_prop)
private theorem cd_snd {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {U : Set (E₁ × E₂)} (hU : IsOpen U)
    {H : E₁ × E₂ → ℝ} (hH : ContDiffOn ℝ ∞ H U) {x : E₁} {y : E₂} (h : (x, y) ∈ U) :
    ContDiffAt ℝ ∞ (fun y' ↦ H (x, y')) y :=
  (hH.contDiffAt (hU.mem_nhds h)).comp y (f := fun y' ↦ (x, y')) (by fun_prop)
private theorem iteratedDeriv_exp_eq (n : ℕ) : iteratedDeriv n exp = exp := by
  induction n with | zero => simp | succ n ih => rw [iteratedDeriv_succ', Real.deriv_exp, ih]
private noncomputable def zModKernel (V : Type*) [Fintype V]
    (p : (V → ℝ) × (V → ℝ) × ℝ) (q : ℝ × (V → ℝ) × (V → ℝ)) : ℝ :=
  exp (-q.1 + (p.2.2 ^ 2 / 2) * ∑ x, q.2.2 x ^ 2 - ∑ x, p.1 x * q.2.1 x - ∑ x, p.2.1 x * q.2.2 x)
private theorem norm_iteratedFDeriv_zModKernel_le {V : Type*} [Fintype V] {δ η : ℝ} (hδ : 0 < δ)
    {p : (V → ℝ) × (V → ℝ) × ℝ} (hp : p ∈ expMomentDomain V δ η) (q : ℝ × (V → ℝ) × (V → ℝ))
    (i : ℕ) : let M := ∑ x : V, (|q.2.1 x| + |q.2.2 x|)
    ‖iteratedFDeriv ℝ i (fun p' ↦ zModKernel V p' q) p‖ ≤ (Nat.factorial i : ℝ) * (2 + δ) ^ i *
      ((1 + M) ^ (2 * i) * exp (-q.1 + (δ ^ 2 / 2) * ∑ x, q.2.2 x ^ 2 + η * M)) := by
  intro M; rcases q with ⟨s, u, v⟩; dsimp only; have hM : 0 ≤ M := by positivity
  let L0 : ((V → ℝ) × (V → ℝ) × ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun p' ↦ -(∑ x, p'.1 x * u x + ∑ x, p'.2.1 x * v x)
      map_add' := fun _ _ ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
      map_smul' := fun _ _ ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_assoc,
          ← Finset.mul_sum, RingHom.id_apply]; ring }
  let L := L0.mkContinuous M fun p' ↦ by
    have h1 (w b : V → ℝ) (hw : ∀ x, |w x| ≤ ‖p'‖) : |∑ x, w x * b x| ≤ ‖p'‖ * ∑ x, |b x| := by
      rw [Finset.mul_sum]; exact (Finset.abs_sum_le_sum_abs _ _).trans <|
        Finset.sum_le_sum fun x _ ↦ (abs_mul _ _).trans_le <|
          mul_le_mul_of_nonneg_right (hw x) (abs_nonneg _)
    change |-(∑ x, p'.1 x * u x + ∑ x, p'.2.1 x * v x)| ≤ M * ‖p'‖
    rw [abs_neg, show M * ‖p'‖ = ‖p'‖ * ∑ x, |u x| + ‖p'‖ * ∑ x, |v x| by
      simp only [M, Finset.sum_add_distrib]; ring]
    exact (abs_add_le _ _).trans (add_le_add
      (h1 _ _ fun x ↦ (norm_le_pi_norm p'.1 x).trans (norm_fst_le p'))
      (h1 _ _ fun x ↦ (norm_le_pi_norm p'.2.1 x).trans
        ((norm_fst_le p'.2).trans (norm_snd_le p'))))
  let pα : ((V → ℝ) × (V → ℝ) × ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ (V → ℝ) ℝ).comp (ContinuousLinearMap.snd ℝ (V → ℝ) ((V → ℝ) × ℝ))
  have hpα : ‖pα‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p' ↦ by
    simpa [pα] using (norm_snd_le p'.2).trans (norm_snd_le p')
  let c : ℝ := (1 / 2 : ℝ) * ∑ x, v x ^ 2
  have h2c : 2 * c ≤ M ^ 2 := by
    simpa [c, sq_abs] using (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun x ↦ |v x|) fun _ _ ↦ abs_nonneg _).trans (pow_le_pow_left₀ (by positivity)
      (Finset.sum_le_sum fun _ _ ↦ le_add_of_nonneg_left (abs_nonneg _)) 2)
  rw [show (fun p' ↦ zModKernel V p' (s, u, v)) = exp ∘ fun p' ↦ (-s + L p') + c * pα p' ^ 2 from
    funext fun p' ↦ by simp only [Function.comp_apply, zModKernel, L, L0, pα,
      LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd']; dsimp [c]; congr 1; ring]
  have hp_mem := mem_expMomentDomain.mp hp
  have hp_exp : (-s + L p) + c * pα p ^ 2 ≤ -s + (δ ^ 2 / 2) * ∑ x, v x ^ 2 + η * M := by
    have hneg (w b : V → ℝ) (hw : ∀ x, |w x| < η) : -∑ x, w x * b x ≤ ∑ x, η * |b x| := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_le_sum fun x _ ↦ ((neg_le_abs _).trans_eq
        (abs_mul _ _)).trans (mul_le_mul_of_nonneg_right (hw x).le (abs_nonneg _))
    have hL_bd : L p ≤ η * M := by
      change -(∑ x, p.1 x * u x + ∑ x, p.2.1 x * v x) ≤ η * ∑ x, (|u x| + |v x|)
      simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      linarith [hneg p.1 u hp_mem.1, hneg p.2.1 v hp_mem.2.1]
    have hα2 : pα p ^ 2 ≤ δ ^ 2 := by nlinarith [abs_lt.mp hp_mem.2.2, show pα p = p.2.2 from rfl]
    linarith [hL_bd, mul_le_mul_of_nonneg_left hα2 (by positivity : 0 ≤ c),
      show c * δ ^ 2 = (δ ^ 2 / 2) * ∑ x, v x ^ 2 by dsimp [c]; ring]
  let D : ℝ := (2 + δ) * (1 + M) ^ 2; have hD1 : 1 ≤ D := by nlinarith
  refine (norm_iteratedFDeriv_comp_le (n := i) (N := (⊤ : ℕ∞ω)) contDiff_exp
    (by fun_prop : ContDiff ℝ (⊤ : ℕ∞ω) fun p' ↦ (-s + L p') + c * pα p' ^ 2) le_top p
    (C := exp (-s + (δ ^ 2 / 2) * ∑ x, v x ^ 2 + η * M)) (D := D)
    (fun j _ ↦ by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_eq,
      norm_of_nonneg (exp_pos _).le]; exact exp_le_exp.mpr hp_exp)
    (fun j _ _ ↦ ?_)).trans_eq (by simp only [D, mul_pow, ← pow_mul]; ring)
  have hq_norm (k : ℕ) : ‖iteratedFDeriv ℝ k ((fun α : ℝ ↦ c * α ^ 2) ∘ pα) p‖ ≤
      c * ((Nat.descFactorial 2 k : ℝ) * |pα p| ^ (2 - k)) := by
    rw [ContinuousLinearMap.iteratedFDeriv_comp_right pα (contDiff_const.mul (contDiff_id.pow 2) :
      ContDiff ℝ (↑k) fun α : ℝ ↦ c * α ^ 2) p (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Finset.prod_const, Finset.card_fin,
      iteratedDeriv_const_mul (c := c) (f := fun α : ℝ ↦ α ^ 2) (by fun_prop), iteratedDeriv_pow,
      norm_mul, norm_of_nonneg (by positivity : 0 ≤ c), norm_mul,
      norm_of_nonneg (Nat.cast_nonneg _), norm_pow, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg _) hpα)).trans_eq (by ring)
  rw [show (fun p' ↦ (-s + L p') + c * pα p' ^ 2) =
      (fun p' ↦ -s + L p') + ((fun α : ℝ ↦ c * α ^ 2) ∘ pα) from rfl,
    congrFun (iteratedFDeriv_add (i := j) (by fun_prop : ContDiff ℝ ↑j fun p' ↦ -s + L p')
      (by fun_prop : ContDiff ℝ ↑j ((fun α : ℝ ↦ c * α ^ 2) ∘ pα))) p, Pi.add_apply]
  rcases j with _ | _ | k
  · omega
  · have h1L : ‖iteratedFDeriv ℝ 1 (fun p' ↦ -s + L p') p‖ ≤ M := by
      rw [norm_iteratedFDeriv_one, (L.hasFDerivAt.const_add (-s)).fderiv]
      exact LinearMap.mkContinuous_norm_le _ hM _
    have h1Q : c * ((Nat.descFactorial 2 1 : ℝ) * |pα p| ^ (2 - 1)) ≤ δ * M ^ 2 := by
      rw [show (Nat.descFactorial 2 1 : ℝ) = 2 by norm_num, show (2 - 1 : ℕ) = 1 by decide, pow_one]
      have hpαp : |pα p| ≤ δ := hp_mem.2.2.le
      nlinarith [mul_le_mul h2c hpαp (abs_nonneg (pα p)) (by positivity)]
    rw [pow_one]; exact (norm_add_le _ _).trans
      ((add_le_add h1L ((hq_norm 1).trans h1Q)).trans (by dsimp [D]; nlinarith))
  · have h2le : (Nat.descFactorial 2 (k + 2) : ℝ) * |pα p| ^ (2 - (k + 2)) ≤ 2 := by
      rcases k with _ | k <;> simp
    rw [show k + 1 + 1 = k + 2 from rfl, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      show (fun y ↦ fderiv ℝ (fun y' ↦ -s + L y') y) = fun _ ↦ L from funext fun _ ↦
        (L.hasFDerivAt.const_add (-s)).fderiv,
      iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply, map_zero, zero_add]
    have hDj : D ≤ D ^ (k + 2) := by simpa using pow_le_pow_right₀ hD1 (by omega : 1 ≤ k + 2)
    refine (hq_norm (k + 2)).trans ((mul_le_mul_of_nonneg_left h2le (by positivity : 0 ≤ c)).trans
      (by dsimp only [D] at hDj ⊢; nlinarith))
private theorem hasDerivAt_update_eq_fderiv {W : Type*} [DecidableEq W] [Finite W]
    {f : (W → ℝ) → ℝ} {v : W → ℝ} (hf : DifferentiableAt ℝ f v) (x : W) :
    HasDerivAt (fun t : ℝ ↦ f (Function.update v x t)) (fderiv ℝ f v (Pi.single x 1)) (v x) := by
  let _ : Fintype W := Fintype.ofFinite W
  rw [show (fun t : ℝ ↦ f (Function.update v x t)) = f ∘ fun t ↦ v + (t - v x) • Pi.single x 1
    from congrArg (f ∘ ·) (funext fun t ↦ funext fun y ↦ by by_cases hy : y = x <;> simp [hy])]
  exact (by simpa using hf.hasFDerivAt : HasFDerivAt f (fderiv ℝ f v) _).comp_hasDerivAt (v x)
    (by simpa using ((((hasFDerivAt_id (v x)).sub_const (v x)).smul_const
      (Pi.single x (1 : ℝ) : W → ℝ)).const_add v).hasDerivAt)
/-- Iterated directional derivative `∂_{xs 0} ⋯ ∂_{xs (r-1)} F y`. -/
noncomputable def directionalDeriv {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (xs : Fin r → V) (F : (V → ℝ) → ℝ) (y : V → ℝ) : ℝ :=
  iteratedFDeriv ℝ r F y (fun i ↦ Pi.single (xs i) 1)
theorem directionalDeriv_def {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (xs : Fin r → V)
    (F : (V → ℝ) → ℝ) : directionalDeriv xs F =
      fun y ↦ iteratedFDeriv ℝ r F y (fun i ↦ Pi.single (xs i) 1) := by rfl
@[simp] theorem directionalDeriv_zero {V : Type*} [Fintype V] [DecidableEq V]
    (xs : Fin 0 → V) (F : (V → ℝ) → ℝ) (y : V → ℝ) : directionalDeriv xs F y = F y := by
  simp [directionalDeriv]
/-- Inductive expansion of `directionalDeriv` in terms of the first coordinate direction. -/
theorem directionalDeriv_succ {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ} (xs : Fin (r + 1) → V)
    {F : (V → ℝ) → ℝ} {y : V → ℝ} (hF : ContDiffAt ℝ (↑(r + 1)) F y) : directionalDeriv xs F y =
      fderiv ℝ (directionalDeriv (Fin.tail xs) F) y (Pi.single (xs 0) 1) := by
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin r ↦ V → ℝ) ℝ
    (fun i ↦ Pi.single (Fin.tail xs i) 1)
  rw [show directionalDeriv (Fin.tail xs) F = ev ∘ iteratedFDeriv ℝ r F from rfl,
    (ev.hasFDerivAt.comp y (hF.differentiableAt_iteratedFDeriv
      (by exact_mod_cast Nat.lt_succ_self r)).hasFDerivAt).fderiv]; rfl
private theorem directionalDeriv_congr_eventuallyEq {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (xs : Fin r → V) {F₁ F₂ : (V → ℝ) → ℝ} {y : V → ℝ} (h : F₁ =ᶠ[𝓝 y] F₂) :
    directionalDeriv xs F₁ y = directionalDeriv xs F₂ y := by
  simp only [directionalDeriv, (h.iteratedFDeriv ℝ r).eq_of_nhds]
private theorem directionalDeriv_add {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (xs : Fin r → V) {f g : (V → ℝ) → ℝ} {y : V → ℝ} (hf : ContDiffAt ℝ (↑r) f y)
    (hg : ContDiffAt ℝ (↑r) g y) : directionalDeriv xs (fun z ↦ f z + g z) y =
      directionalDeriv xs f y + directionalDeriv xs g y := by
  simp only [directionalDeriv, show (fun z ↦ f z + g z) = f + g from rfl,
    iteratedFDeriv_add_apply hf hg, add_apply]
private theorem fderiv_prod_fst {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {K : E₁ × E₂ → ℝ} {x : E₁} {y : E₂}
    (hK : DifferentiableAt ℝ K (x, y)) (v : E₁) :
    fderiv ℝ (fun x' ↦ K (x', y)) x v = fderiv ℝ K (x, y) (v, 0) := by
  simpa [Function.comp_def] using congrArg (fun (L : E₁ →L[ℝ] ℝ) ↦ L v)
    (hK.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))).fderiv
private theorem fderiv_prod_snd {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {K : E₁ × E₂ → ℝ} {x : E₁} {y : E₂}
    (hK : DifferentiableAt ℝ K (x, y)) (w : E₂) :
    fderiv ℝ (fun y' ↦ K (x, y')) y w = fderiv ℝ K (x, y) (0, w) := by
  simpa [Function.comp_def] using congrArg (fun (L : E₂ →L[ℝ] ℝ) ↦ L w)
    (hK.hasFDerivAt.comp y ((hasFDerivAt_const x y).prodMk (hasFDerivAt_id y))).fderiv
private theorem contDiffOn_fderiv_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {H : E → ℝ} (hH : ContDiffOn ℝ ∞ H U) (v : E) :
    ContDiffOn ℝ ∞ (fun p ↦ fderiv ℝ H p v) U :=
  (hH.fderiv_of_isOpen hU (by simp)).continuousLinearMap_comp (ContinuousLinearMap.apply ℝ ℝ v)
private theorem contDiffOn_directionalDeriv {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (xs : Fin r → V) {s : Set (V → ℝ)} (hs : IsOpen s) {F : (V → ℝ) → ℝ}
    (hF : ContDiffOn ℝ ∞ F s) : ContDiffOn ℝ ∞ (directionalDeriv xs F) s := by
  induction r with
  | zero => exact hF.congr fun y _ ↦ (directionalDeriv_zero xs _ _).symm
  | succ r ih =>
    exact (contDiffOn_fderiv_apply hs (ih (Fin.tail xs)) (Pi.single (xs 0) 1)).congr
      fun y hy ↦ directionalDeriv_succ xs ((hF.contDiffAt (hs.mem_nhds hy)).of_le (by simp))
private theorem directionalDeriv_comp_smul {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (xs : Fin r → V) (α : ℝ) {F : (V → ℝ) → ℝ} {s : Set (V → ℝ)} (hs : IsOpen s)
    (hF : ContDiffOn ℝ ∞ F s) {y : V → ℝ} (hy : α • y ∈ s) :
    directionalDeriv xs (fun z ↦ F (α • z)) y = α ^ r * directionalDeriv xs F (α • y) := by
  induction r generalizing y with
  | zero => simp
  | succ r ih =>
    have hcd := hF.contDiffAt (hs.mem_nhds hy)
    rw [directionalDeriv_succ xs (show ContDiffAt ℝ (↑(r + 1)) (fun z ↦ F (α • z)) y from
      (hcd.comp y (f := fun z : V → ℝ ↦ α • z) (by fun_prop)).of_le (by simp)),
      directionalDeriv_succ xs (hcd.of_le (by simp))]
    have hev : directionalDeriv (Fin.tail xs) (fun w ↦ F (α • w)) =ᶠ[𝓝 y]
        fun z ↦ α ^ r * directionalDeriv (Fin.tail xs) F (α • z) := by
      filter_upwards [(by fun_prop : Continuous fun z ↦ α • z).tendsto y (hs.mem_nhds hy)]
        with z hz; exact ih (Fin.tail xs) hz
    have hG := ((contDiffOn_directionalDeriv (Fin.tail xs) hs hF).contDiffAt
      (hs.mem_nhds hy)).differentiableAt (by simp)
    have hfd := (hG.hasFDerivAt.comp y
      (α • ContinuousLinearMap.id ℝ (V → ℝ)).hasFDerivAt).const_mul (α ^ r)
    rw [hev.fderiv_eq, show fderiv ℝ
      (fun z ↦ α ^ r * directionalDeriv (Fin.tail xs) F (α • z)) y = _ from hfd.fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      map_smul, smul_eq_mul, pow_succ]; ring
private theorem contDiffOn_directionalDeriv_param {E₁ V : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [Fintype V] [DecidableEq V] {r : ℕ} (xs : Fin r → V)
    {U : Set (E₁ × (V → ℝ))} (hU : IsOpen U) {H : E₁ × (V → ℝ) → ℝ} (hH : ContDiffOn ℝ ∞ H U) :
    ContDiffOn ℝ ∞ (fun p : E₁ × (V → ℝ) ↦ directionalDeriv xs (fun y ↦ H (p.1, y)) p.2) U := by
  induction r with
  | zero => exact hH.congr fun p _ ↦ (directionalDeriv_zero xs _ _).symm
  | succ r ih =>
    have hK := ih (Fin.tail xs)
    refine (contDiffOn_fderiv_apply hU hK ((0 : E₁), Pi.single (xs 0) 1)).congr fun p hp ↦ ?_
    rw [directionalDeriv_succ xs ((cd_snd hU hH hp).of_le (by simp)),
      ← fderiv_prod_snd ((hK.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))]
private theorem fderiv_directionalDeriv_comm {E₁ V : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [Fintype V] [DecidableEq V] {r : ℕ} (xs : Fin r → V)
    {U : Set (E₁ × (V → ℝ))} (hU : IsOpen U) {H : E₁ × (V → ℝ) → ℝ} (hH : ContDiffOn ℝ ∞ H U)
    (x : E₁) (y : V → ℝ) (hxy : (x, y) ∈ U) (v : E₁) :
    fderiv ℝ (fun x' ↦ directionalDeriv xs (fun y' ↦ H (x', y')) y) x v =
      directionalDeriv xs (fun y' ↦ fderiv ℝ (fun x' ↦ H (x', y')) x v) y := by
  induction r generalizing H y with
  | zero => simp
  | succ r ih =>
    let K : E₁ × (V → ℝ) → ℝ := fun p ↦ directionalDeriv (Fin.tail xs) (fun y' ↦ H (p.1, y')) p.2
    have hK := contDiffOn_directionalDeriv_param (Fin.tail xs) hU hH
    have hK_at := hK.contDiffAt (hU.mem_nhds hxy)
    have hL_ev : (fun x' ↦ directionalDeriv xs (fun y' ↦ H (x', y')) y) =ᶠ[𝓝 x]
        fun x' ↦ fderiv ℝ K (x', y) ((0 : E₁), Pi.single (xs 0) 1) := by
      filter_upwards [(by fun_prop : Continuous fun x' ↦ (x', y)).tendsto x (hU.mem_nhds hxy)]
        with x' hx'
      rw [directionalDeriv_succ xs ((cd_snd hU hH hx').of_le (by simp)),
        ← fderiv_prod_snd ((hK.contDiffAt (hU.mem_nhds hx')).differentiableAt (by simp))]
    have hR_ev : (fun y' ↦ fderiv ℝ K (x, y') (v, (0 : V → ℝ))) =ᶠ[𝓝 y]
        directionalDeriv (Fin.tail xs) (fun z ↦ fderiv ℝ (fun x' ↦ H (x', z)) x v) := by
      filter_upwards [(by fun_prop : Continuous fun y' ↦ (x, y')).tendsto y (hU.mem_nhds hxy)]
        with y' hy'
      rw [← fderiv_prod_fst ((hK.contDiffAt (hU.mem_nhds hy')).differentiableAt (by simp))]
      exact ih (Fin.tail xs) hH y' hy'
    have hH_fd : ContDiffOn ℝ ∞ (fun p : E₁ × (V → ℝ) ↦ fderiv ℝ (fun x' ↦ H (x', p.2)) p.1 v)
        U := (contDiffOn_fderiv_apply hU hH (v, 0)).congr fun p hp ↦
      fderiv_prod_fst ((hH.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)) v
    have hclm (u : E₁ × (V → ℝ)) : HasFDerivAt (fun p ↦ fderiv ℝ K p u)
        ((ContinuousLinearMap.apply ℝ ℝ u).comp (fderiv ℝ (fderiv ℝ K) (x, y))) (x, y) :=
      (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp (x, y)
        ((hK_at.fderiv_right (m := (1 : ℕ∞ω)) (by simp)).differentiableAt (by simp)).hasFDerivAt
    rw [hL_ev.fderiv_eq, fderiv_prod_fst (hclm _).differentiableAt, (hclm _).fderiv]
    change fderiv ℝ (fderiv ℝ K) (x, y) (v, 0) ((0 : E₁), Pi.single (xs 0) 1) = _
    rw [hK_at.isSymmSndFDerivAt (by simp) (v, 0) ((0 : E₁), Pi.single (xs 0) 1),
      ← show fderiv ℝ (fun y' ↦ fderiv ℝ K (x, y') (v, 0)) y (Pi.single (xs 0) 1) =
        fderiv ℝ (fderiv ℝ K) (x, y) ((0 : E₁), Pi.single (xs 0) 1) (v, 0) by
        rw [fderiv_prod_snd (hclm _).differentiableAt, (hclm _).fderiv]; rfl,
      hR_ev.fderiv_eq, ← directionalDeriv_succ xs ((cd_snd hU hH_fd hxy).of_le (by simp))]
private theorem fderiv_directionalDeriv_comm_self {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (xs : Fin r → V) {s : Set (V → ℝ)} (hs : IsOpen s) {F : (V → ℝ) → ℝ} (hF : ContDiffOn ℝ ∞ F s)
    {y : V → ℝ} (hy : y ∈ s) (v : V → ℝ) :
    fderiv ℝ (directionalDeriv xs F) y v = directionalDeriv xs (fun z ↦ fderiv ℝ F z v) y := by
  let H : (V → ℝ) × (V → ℝ) → ℝ := F ∘ fun p ↦ p.1 + p.2
  have hcomm := fderiv_directionalDeriv_comm xs (hs.preimage (by fun_prop)) (hF.comp (f := fun p :
    (V → ℝ) × (V → ℝ) ↦ p.1 + p.2) (by fun_prop) fun _ h ↦ h) 0 y (by simpa using hy) v
  have hL : (fun x' ↦ directionalDeriv xs (fun y' ↦ H (x', y')) y) =
      fun x' ↦ directionalDeriv xs F (x' + y) := by
    ext x'; simp only [directionalDeriv, H, Function.comp_apply]
    rw [show (fun y' ↦ F (x' + y')) = fun y' ↦ F (y' + x') from funext fun _ ↦ congrArg F
      (add_comm _ _), iteratedFDeriv_comp_add_right r x' y, add_comm y x']
  have hR : (fun y' ↦ fderiv ℝ (fun x' ↦ H (x', y')) 0 v) = fun y' ↦ fderiv ℝ F y' v := by
    ext y'; simpa [H] using congrArg (fun (L : (V → ℝ) →L[ℝ] ℝ) ↦ L v)
      (fderiv_comp_add_right (f := F) (x := 0) y')
  dsimp only [H] at hL hR; rw [hL, hR] at hcomm
  have h0 : fderiv ℝ (fun x' ↦ directionalDeriv xs F (x' + y)) 0 v =
      fderiv ℝ (directionalDeriv xs F) y v := by
    simpa using congrArg (fun (L : (V → ℝ) →L[ℝ] ℝ) ↦ L v)
      (fderiv_comp_add_right (f := directionalDeriv xs F) (x := 0) y)
  exact h0.symm.trans hcomm
/-- Abstract Ward-identity reduction for all derivative orders `r ≥ 1`. -/
theorem ward_implies_directionalDeriv {V : Type*} [Fintype V] [DecidableEq V]
    {U : Set ((V → ℝ) × (V → ℝ) × ℝ)} (hU : IsOpen U) {F : (V → ℝ) → (V → ℝ) → ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ (fun p : (V → ℝ) × (V → ℝ) × ℝ ↦ F p.1 p.2.1 p.2.2) U)
    (hward : ∀ (JB ρ : V → ℝ) (α : ℝ), (JB, ρ, α) ∈ U → ∀ x : V,
      fderiv ℝ (fun JB' ↦ F JB' ρ α) JB (Pi.single x 1) =
        -(JB x) + α * fderiv ℝ (fun ρ' ↦ F JB ρ' α) ρ (Pi.single x 1))
    {r : ℕ} (hr : 1 ≤ r) (xs : Fin r → V) {JB ρ : V → ℝ} {α : ℝ} (hmem : (JB, ρ, α) ∈ U) :
    directionalDeriv xs (fun JB' ↦ F JB' ρ α) JB = (if r = 1 then -(JB (xs ⟨0, hr⟩)) else
      if h2 : r = 2 then -(if xs ⟨0, hr⟩ = xs ⟨1, by omega⟩ then 1 else 0) else 0) +
      α ^ r * directionalDeriv xs (fun ρ' ↦ F JB ρ' α) ρ := by
  let Uα : Set ((V → ℝ) × (V → ℝ)) := {p | (p.1, p.2, α) ∈ U}
  have hUα : IsOpen Uα := hU.preimage (by fun_prop)
  have hFα : ContDiffOn ℝ ∞ (fun p : (V → ℝ) × (V → ℝ) ↦ F p.1 p.2 α) Uα :=
    hF.comp (f := fun p : (V → ℝ) × (V → ℝ) ↦ (p.1, p.2, α)) (by fun_prop) fun _ h ↦ h
  induction r generalizing JB ρ with
  | zero => omega
  | succ r ih =>
    have hsl := cd_fst hUα hFα hmem; have hsl_ρ := cd_snd hUα hFα hmem
    rw [directionalDeriv_succ xs (hsl.of_le (by simp))]
    rcases r with _ | r0
    · rw [directionalDeriv_succ xs (hsl_ρ.of_le (by simp)),
        show directionalDeriv (Fin.tail xs) (fun JB' ↦ F JB' ρ α) = fun JB' ↦ F JB' ρ α from
          funext fun _ ↦ directionalDeriv_zero _ _ _,
        show directionalDeriv (Fin.tail xs) (fun ρ' ↦ F JB ρ' α) = fun ρ' ↦ F JB ρ' α from
          funext fun _ ↦ directionalDeriv_zero _ _ _]
      simpa using hward JB ρ α hmem (xs 0)
    · have hr0 : 1 ≤ r0 + 1 := by omega
      have hsm_d : DifferentiableAt ℝ (fun z ↦ directionalDeriv (Fin.tail xs)
          (fun ρ' ↦ F z ρ' α) ρ) JB := (cd_fst hUα (contDiffOn_directionalDeriv_param
        (Fin.tail xs) hUα hFα) hmem).differentiableAt (by simp)
      have hev_nhd : ∀ᶠ z in 𝓝 JB, (z, ρ, α) ∈ U :=
        (by fun_prop : Continuous fun z ↦ (z, ρ, α)).tendsto JB (hU.mem_nhds hmem)
      have hderiv_step : fderiv ℝ (directionalDeriv (Fin.tail xs) (fun JB' ↦ F JB' ρ α)) JB
          (Pi.single (xs 0) 1) = (if h2 : r0 + 2 = 2 then
            -(if xs ⟨0, hr⟩ = xs ⟨1, by omega⟩ then 1 else 0) else 0) + α ^ (r0 + 1) *
            fderiv ℝ (fun z ↦ directionalDeriv (Fin.tail xs) (fun ρ' ↦ F z ρ' α) ρ) JB
              (Pi.single (xs 0) 1) := by
        by_cases h0 : r0 = 0
        · subst h0
          have hev : directionalDeriv (Fin.tail xs) (fun JB' ↦ F JB' ρ α) =ᶠ[𝓝 JB] fun z ↦
              -(z (xs 1)) + α * directionalDeriv (Fin.tail xs) (fun ρ' ↦ F z ρ' α) ρ := by
            filter_upwards [hev_nhd] with z hz; simpa [Fin.tail] using ih hr0 (Fin.tail xs) hz
          have hfd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V ↦ ℝ)
            (xs 1)).hasFDerivAt.neg).add (hsm_d.hasFDerivAt.const_mul α)
          rw [hev.fderiv_eq, show fderiv ℝ (fun z ↦ -(z (xs 1)) + α * directionalDeriv
            (Fin.tail xs) (fun ρ' ↦ F z ρ' α) ρ) JB = _ from hfd.fderiv]
          simp [Pi.single_apply, eq_comm]
        · let c₀ : ℝ := if h2 : r0 + 1 = 2 then
            -(if (Fin.tail xs) ⟨0, hr0⟩ = (Fin.tail xs) ⟨1, by omega⟩ then 1 else 0) else 0
          have hev : directionalDeriv (Fin.tail xs) (fun JB' ↦ F JB' ρ α) =ᶠ[𝓝 JB] fun z ↦
              c₀ + α ^ (r0 + 1) * directionalDeriv (Fin.tail xs) (fun ρ' ↦ F z ρ' α) ρ := by
            filter_upwards [hev_nhd] with z hz; simpa [c₀, h0] using ih hr0 (Fin.tail xs) hz
          rw [hev.fderiv_eq, ((hsm_d.hasFDerivAt.const_mul (α ^ (r0 + 1))).const_add c₀).fderiv]
          simp [h0]
      have hev_ρ : (fun ρ' ↦ fderiv ℝ (fun z ↦ F z ρ' α) JB (Pi.single (xs 0) 1)) =ᶠ[𝓝 ρ]
          fun ρ' ↦ -(JB (xs 0)) + α * fderiv ℝ (fun r ↦ F JB r α) ρ' (Pi.single (xs 0) 1) := by
        filter_upwards [(by fun_prop : Continuous fun ρ' ↦ (JB, ρ', α)).tendsto ρ
          (hU.mem_nhds hmem)] with ρ' hρ'; exact hward JB ρ' α hρ' (xs 0)
      have hρ_open : IsOpen {ρ' | (JB, ρ', α) ∈ U} := hU.preimage (by fun_prop)
      have hρ_cd : ContDiffOn ℝ ∞ (fun ρ' ↦ F JB ρ' α) {ρ' | (JB, ρ', α) ∈ U} :=
        hFα.comp (f := fun ρ' ↦ (JB, ρ')) (by fun_prop) fun _ h ↦ h
      have hfd_sl := (contDiffOn_fderiv_apply hρ_open hρ_cd (Pi.single (xs 0) 1)).contDiffAt
        (hρ_open.mem_nhds hmem)
      rw [hderiv_step, fderiv_directionalDeriv_comm (Fin.tail xs) hUα hFα JB ρ hmem
        (Pi.single (xs 0) 1), directionalDeriv_congr_eventuallyEq (Fin.tail xs) hev_ρ,
        directionalDeriv_add (Fin.tail xs) (contDiffAt_const : ContDiffAt ℝ (↑(r0 + 1)) _ ρ)
          ((contDiffAt_const.mul hfd_sl).of_le (by simp)),
        show directionalDeriv (Fin.tail xs) (fun _ ↦ -(JB (xs 0))) ρ = 0 by
          simp [directionalDeriv, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r0)], zero_add,
        show directionalDeriv (Fin.tail xs)
            (fun ρ' ↦ α * fderiv ℝ (fun r ↦ F JB r α) ρ' (Pi.single (xs 0) 1)) ρ =
            α * directionalDeriv (Fin.tail xs)
              (fun ρ' ↦ fderiv ℝ (fun r ↦ F JB r α) ρ' (Pi.single (xs 0) 1)) ρ by
          simpa [directionalDeriv, Pi.smul_def] using
            congrFun (congrArg DFunLike.coe
              (iteratedFDeriv_const_smul_apply (hfd_sl.of_le (by simp)) (a := α)))
              (fun i ↦ Pi.single (Fin.tail xs i) 1),
        ← fderiv_directionalDeriv_comm_self (Fin.tail xs) hρ_open hρ_cd hmem (Pi.single (xs 0) 1),
        ← directionalDeriv_succ xs (hsl_ρ.of_le (by simp))]
      simp only [show r0 + 2 ≠ 1 by omega, ↓reduceIte]; ring
private theorem master_lhs_reduction {V : Type*} [Fintype V] [DecidableEq V]
    (S : (V → ℝ) → ℝ) (O : (V → ℝ) → V → ℝ) {r : ℕ} (hr : 1 ≤ r) (xs : Fin r → V)
    {c : ℝ} {g : ℝ → ℝ} (hg : ContDiffAt ℝ ∞ g 0)
    (hev : (fun α ↦ directionalDeriv xs (fun JB ↦ WBAnal S O 0 JB α) 0) =ᶠ[𝓝 0]
      fun α ↦ c + α ^ r * g α) : (Nat.factorial r : ℝ)⁻¹ * iteratedDeriv r (fun α ↦
      (-1 : ℝ) ^ (r - 1) * directionalDeriv xs (fun JB ↦ WBAnal S O 0 JB α) 0) 0 =
      (-1 : ℝ) ^ (r - 1) * g 0 := by
  have hcd : ContDiffAt ℝ (↑r) (fun α ↦ directionalDeriv xs (fun JB ↦ WBAnal S O 0 JB α) 0) 0 :=
    ((contDiffAt_const.add
      ((by fun_prop : ContDiffAt ℝ ∞ (fun α : ℝ ↦ α ^ r) 0).mul hg)).of_le
      (by simp)).congr_of_eventuallyEq hev
  have hpow : (Nat.factorial r : ℝ)⁻¹ * iteratedDeriv r (fun α ↦ c + α ^ r * g α) 0 = g 0 := by
    rw [iteratedDeriv_const_add (by omega : 0 < r), iteratedDeriv_fun_mul
      (by fun_prop : ContDiffAt ℝ (↑r) (fun α : ℝ ↦ α ^ r) 0) (hg.of_le (by simp)),
      Finset.sum_eq_single r (fun k hk _ ↦ by rw [iteratedDeriv_pow,
        zero_pow (Nat.sub_ne_zero_of_lt (by have := Finset.mem_range.mp hk; omega)),
        mul_zero, mul_zero, zero_mul])
        (fun h ↦ (h (Finset.mem_range.mpr (Nat.lt_succ_self r))).elim)]
    simp only [iteratedDeriv_pow, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one,
      Nat.choose_self, Nat.cast_one, one_mul, iteratedDeriv_zero]
    exact inv_mul_cancel_left₀ (by positivity) _
  rw [iteratedDeriv_const_mul (c := (-1 : ℝ) ^ (r - 1)) hcd, mul_left_comm,
    hev.iteratedDeriv_eq r, hpow]
private theorem contDiffAt_directionalDeriv_slice {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (xs : Fin r → V) {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) (G : (V → ℝ) → (V → ℝ) → ℝ → ℝ)
    (hG : ContDiffOn ℝ ∞ (fun p : (V → ℝ) × (V → ℝ) × ℝ ↦ G p.1 p.2.1 p.2.2)
      (expMomentDomain V δ η)) :
    ContDiffAt ℝ ∞ (fun α : ℝ ↦ directionalDeriv xs (fun ρ ↦ G 0 ρ α) 0) 0 := by
  let U' : Set (ℝ × (V → ℝ)) := {q | ((0 : V → ℝ), q.2, q.1) ∈ expMomentDomain V δ η}
  have hU' : IsOpen U' := (isOpen_expMomentDomain δ η).preimage (by fun_prop)
  exact ((contDiffOn_directionalDeriv_param xs hU' (hG.comp (f := fun q : ℝ × (V → ℝ) ↦
    (0, q.2, q.1)) (by fun_prop) fun _ h ↦ h)).comp (s := {α : ℝ | (α, (0 : V → ℝ)) ∈ U'})
    (f := fun α : ℝ ↦ (α, (0 : V → ℝ))) (by fun_prop) fun _ h ↦ h).contDiffAt
    ((hU'.preimage (by fun_prop : Continuous fun α : ℝ ↦ (α, (0 : V → ℝ)))).mem_nhds
      (by simp [U', hδ, hη]))

section ExpSmooth
variable {V : Type*} [Fintype V] (S : (V → ℝ) → ℝ) (O : (V → ℝ) → V → ℝ)
  (hS : Measurable S) (hO : ∀ x, Measurable (fun φ ↦ O φ x)) {δ η : ℝ} (hδ : 0 < δ)
  (hη : 0 < η) (hint : ∀ k : ℕ, Integrable (fun φ : V → ℝ ↦
    (1 + ∑ x, (|φ x| + |O φ x|)) ^ k *
      exp (-S φ + (δ ^ 2 / 2) * ∑ x, O φ x ^ 2 + η * ∑ x, (|φ x| + |O φ x|))))
include hS hO hδ hη hint
omit hη in
/-- Smoothness (`ContDiffOn ℝ ∞`) of `unnormZMod` on `expMomentDomain V δ η`. -/
theorem contDiffOn_unnormZMod : ContDiffOn ℝ ∞
    (fun p : (V → ℝ) × (V → ℝ) × ℝ ↦ unnormZMod S O p.1 p.2.1 p.2.2) (expMomentDomain V δ η) := by
  let G : ((V → ℝ) × (V → ℝ) × ℝ) × (ℝ × (V → ℝ) × (V → ℝ)) → ℝ := fun pq ↦ zModKernel V pq.1 pq.2
  have hG : ContDiff ℝ ⊤ G := by dsimp only [G, zModKernel]; fun_prop
  let L_inl := ContinuousLinearMap.inl ℝ ((V → ℝ) × (V → ℝ) × ℝ) (ℝ × (V → ℝ) × (V → ℝ))
  let aff (q : ℝ × (V → ℝ) × (V → ℝ)) : ((V → ℝ) × (V → ℝ) × ℝ) →ᴬ[ℝ] _ :=
    { toFun := fun p ↦ (p, q), linear := L_inl.toLinearMap,
      map_vadd' := fun _ _ ↦ by simp [L_inl, vadd_eq_add], cont := by fun_prop }
  let ser (p : (V → ℝ) × (V → ℝ) × ℝ) (φ : V → ℝ) (i : ℕ) :=
    (iteratedFDeriv ℝ i G (p, (S φ, φ, O φ))).compContinuousLinearMap fun _ ↦ L_inl
  have hcomp (φ) : HasFTaylorSeriesUpToOn ∞
      (fun p' ↦ zModKernel V p' (S φ, φ, O φ)) (ser · φ) Set.univ := by
    have h0 := (((hG.ftaylorSeries).hasFTaylorSeriesUpToOn Set.univ).comp_continuousAffineMap
      (aff (S φ, φ, O φ))).of_le (m := ∞) (by simp)
    rw [Set.preimage_univ] at h0
    exact h0.congr_series fun k _ p' _ ↦ by
      change (ftaylorSeries ℝ G (p', (S φ, φ, O φ)) k).compContinuousLinearMap (fun _ ↦ L_inl) = _
      dsimp only [ser]; rw [hG.ftaylorSeries.eq_iteratedFDeriv (by simp)]
  refine (hasFTaylorSeriesUpToOn_integral_of_le_bound (isOpen_expMomentDomain δ η)
    (fun p _ i _ ↦ ((ContinuousMultilinearMap.compContinuousLinearMapL _).continuous.comp
      ((hG.continuous_iteratedFDeriv (by simp)).comp
        (Continuous.prodMk_right p))).comp_aestronglyMeasurable
      (hS.prodMk (measurable_id.prodMk (measurable_pi_iff.mpr hO))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun φ p hp i _ ↦ by
      change ‖ser p φ i‖ ≤ _
      rw [(hasFTaylorSeriesUpToOn_univ_iff.mp (hcomp φ)).eq_iteratedFDeriv (by simp) p]
      exact norm_iteratedFDeriv_zModKernel_le hδ hp _ i)
    (fun i _ ↦ (hint (2 * i)).const_mul ((Nat.factorial i : ℝ) * (2 + δ) ^ i))
    (Filter.Eventually.of_forall fun φ ↦ (hcomp φ).mono (Set.subset_univ _))).contDiffOn.congr
    fun _ _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      simp only [modifiedAction_apply, zModKernel]; congr 1; ring)
omit hη in
/-- Integrability of the modified-action Boltzmann weight on `expMomentDomain`. -/
theorem integrable_zModKernel {Jφ ρ : V → ℝ} {α : ℝ} (hp : (Jφ, ρ, α) ∈ expMomentDomain V δ η) :
    Integrable (fun φ : V → ℝ ↦
      exp (-(modifiedAction S O α φ + ∑ x, Jφ x * φ x + ∑ x, ρ x * O φ x))) := by
  rw [show (fun φ : V → ℝ ↦ exp (-(modifiedAction S O α φ + ∑ x, Jφ x * φ x +
      ∑ x, ρ x * O φ x))) = fun φ ↦ zModKernel V (Jφ, ρ, α) (S φ, φ, O φ) from funext
      fun φ ↦ by simp only [modifiedAction_apply, zModKernel]; congr 1; ring]
  refine (hint 0).mono' ((by simp only [zModKernel]; fun_prop :
    Continuous fun q ↦ zModKernel V (Jφ, ρ, α) q).comp_aestronglyMeasurable
    (hS.prodMk (measurable_id.prodMk (measurable_pi_iff.mpr hO))).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun φ ↦ by
      simpa [norm_iteratedFDeriv_zero] using norm_iteratedFDeriv_zModKernel_le hδ hp _ 0)
omit hη in
/-- Strict positivity of `unnormZMod` on `expMomentDomain`. -/
theorem unnormZMod_pos {Jφ ρ : V → ℝ} {α : ℝ} (hp : (Jφ, ρ, α) ∈ expMomentDomain V δ η) :
    0 < unnormZMod S O Jφ ρ α := by
  rw [unnormZMod_apply, integral_pos_iff_support_of_nonneg (fun _ ↦ (exp_pos _).le)
      (integrable_zModKernel S O hS hO hδ hint hp),
    Function.support_eq_iff (s := Set.univ).mpr ⟨fun _ _ ↦ (exp_pos _).ne', by simp⟩]
  exact isOpen_univ.measure_pos _ Set.univ_nonempty
/-- Strict positivity of `partitionMod` for `|α| < δ`. -/
theorem partitionMod_pos {α : ℝ} (hα : |α| < δ) : 0 < partitionMod S O α := by
  simpa [partitionMod_def, unnormZMod_apply] using
    unnormZMod_pos S O hS hO hδ hint (by simp [hη, hα] : (0, 0, α) ∈ expMomentDomain V δ η)
/-- Smoothness (`ContDiffOn ℝ ∞`) of `WModAnal` on `expMomentDomain V δ η`. -/
theorem contDiffOn_WMod_anal : ContDiffOn ℝ ∞
    (fun p : (V → ℝ) × (V → ℝ) × ℝ ↦ WModAnal S O p.1 p.2.1 p.2.2) (expMomentDomain V δ η) := by
  have hnum := contDiffOn_unnormZMod S O hS hO hδ hint
  have hden : ContDiffOn ℝ ∞ (fun p : (V → ℝ) × (V → ℝ) × ℝ ↦ partitionMod S O p.2.2)
      (expMomentDomain V δ η) := (hnum.comp (f := fun p : (V → ℝ) × (V → ℝ) × ℝ ↦
    ((0 : V → ℝ), (0 : V → ℝ), p.2.2)) (by fun_prop) fun _ hp ↦ by
      simp [hη, (mem_expMomentDomain.mp hp).2.2]).congr fun _ _ ↦ by
    simp [partitionMod_def, unnormZMod_apply]
  have hZ : ContDiffOn ℝ ∞ (fun p : (V → ℝ) × (V → ℝ) × ℝ ↦ ZModAnal S O p.1 p.2.1 p.2.2)
      (expMomentDomain V δ η) := (hnum.div hden fun p hp ↦ (partitionMod_pos S O hS hO hδ hη hint
        (mem_expMomentDomain.mp hp).2.2).ne').congr fun _ _ ↦ by simp
  exact ((hZ.log fun p hp ↦ (div_pos (unnormZMod_pos S O hS hO hδ hint hp)
    (partitionMod_pos S O hS hO hδ hη hint (mem_expMomentDomain.mp hp).2.2)).ne').neg).congr
    fun _ _ ↦ by simp
/-- Smoothness (`ContDiffOn ℝ ∞`) of `W'BAnal` on `extMomentDomain V δ η`. -/
theorem contDiffOn_W'B_anal : ContDiffOn ℝ ∞
    (fun q : (V → ℝ) × (V → ℝ) × (V → ℝ) × ℝ ↦ W'BAnal S O q.1 q.2.1 q.2.2.1 q.2.2.2)
    (extMomentDomain V δ η) := by
  have hmap : MapsTo (fun q : (V → ℝ) × (V → ℝ) × (V → ℝ) × ℝ ↦
      (q.1, q.2.2.1 + q.2.2.2 • q.2.1, q.2.2.2)) (extMomentDomain V δ η) (expMomentDomain V δ η) :=
    fun _ hq ↦ let h := mem_extMomentDomain.mp hq; ⟨h.1, h.2.1, h.2.2⟩
  refine (((by fun_prop : ContDiffOn ℝ ∞ (fun q : (V → ℝ) × (V → ℝ) × (V → ℝ) × ℝ ↦
      -(1 / 2 : ℝ) * ∑ x, q.2.1 x ^ 2) (extMomentDomain V δ η)).add
      ((contDiffOn_WMod_anal S O hS hO hδ hη hint).comp (by fun_prop) hmap))).congr fun q hq ↦
    W'B_anal_eq S O q.1 q.2.1 q.2.2.1 q.2.2.2 (unnormZMod_pos S O hS hO hδ hint (hmap hq))
      (partitionMod_pos S O hS hO hδ hη hint (mem_extMomentDomain.mp hq).2.2)
/-- Continuity boundary limit of `W'_B` as `ρ → 0`. -/
theorem tendsto_W'B_anal_zero_rho {Jφ JB : V → ℝ} {α : ℝ}
    (hmem : (Jφ, JB, 0, α) ∈ extMomentDomain V δ η) : Tendsto (fun p : (V → ℝ) × ℝ ↦
      W'BAnal S O Jφ JB p.1 p.2) (𝓝 (0, α)) (𝓝 (WBAnal S O Jφ JB α)) := by
  have ht := ((contDiffOn_W'B_anal S O hS hO hδ hη hint).continuousOn.continuousAt
    ((isOpen_extMomentDomain δ η).mem_nhds hmem)).tendsto.comp
    (by fun_prop : ContinuousAt (fun p : (V → ℝ) × ℝ ↦ (Jφ, JB, p.1, p.2)) (0, α)).tendsto
  rw [Function.comp_def] at ht; rwa [W'B_anal_zero_rho] at ht
/-- Continuity boundary limit of `W'_B` as `(JB, α) → (0, 0)`. -/
theorem tendsto_W'B_anal_zero_alpha {Jφ ρ : V → ℝ}
    (hmem : (Jφ, 0, ρ, 0) ∈ extMomentDomain V δ η) : Tendsto (fun p : (V → ℝ) × ℝ ↦
      W'BAnal S O Jφ p.1 ρ p.2) (𝓝 (0, 0)) (𝓝 (WAnal S O Jφ ρ)) := by
  have ht := ((contDiffOn_W'B_anal S O hS hO hδ hη hint).continuousOn.continuousAt
    ((isOpen_extMomentDomain δ η).mem_nhds hmem)).tendsto.comp
    (by fun_prop : ContinuousAt (fun p : (V → ℝ) × ℝ ↦ (Jφ, p.1, ρ, p.2)) (0, 0)).tendsto
  rw [Function.comp_def] at ht; rwa [W'B_anal_zero_alpha] at ht
/-- Exact analytic Fréchet Ward identity: `-(JB x) = ∂_{JB x} W'_B - α * ∂_{ρ x} W'_B`. -/
theorem ward_identity_W'B_anal_fderiv [DecidableEq V] {Jφ JB ρ : V → ℝ} {α : ℝ}
    (hmem : (Jφ, JB, ρ, α) ∈ extMomentDomain V δ η) (x : V) :
    -(JB x) = fderiv ℝ (fun JB' ↦ W'BAnal S O Jφ JB' ρ α) JB (Pi.single x 1) -
      α * fderiv ℝ (fun ρ' ↦ W'BAnal S O Jφ JB ρ' α) ρ (Pi.single x 1) := by
  have hm := mem_extMomentDomain.mp hmem
  have hG_cd : ContDiffAt ℝ ∞ (fun p : (V → ℝ) × (V → ℝ) × ℝ ↦ WModAnal S O p.1 p.2.1 p.2.2)
      (Jφ, ρ + α • JB, α) := (contDiffOn_WMod_anal S O hS hO hδ hη hint).contDiffAt
    ((isOpen_expMomentDomain δ η).mem_nhds ⟨hm.1, hm.2.1, hm.2.2⟩)
  have hG_diff : DifferentiableAt ℝ (fun r ↦ WModAnal S O Jφ r α) (ρ + α • JB) := by
    simpa only [Function.comp_def] using (hG_cd.differentiableAt (by simp)).comp (ρ + α • JB)
      (by fun_prop : DifferentiableAt ℝ (fun r : V → ℝ ↦ (Jφ, r, α)) (ρ + α • JB))
  have hW' {JB' ρ'} (hq : (Jφ, JB', ρ', α) ∈ extMomentDomain V δ η) : W'BAnal S O Jφ JB' ρ' α =
      -(1 / 2 : ℝ) * ∑ y, JB' y ^ 2 + WModAnal S O Jφ (ρ' + α • JB') α :=
    let h := mem_extMomentDomain.mp hq
    W'B_anal_eq S O Jφ JB' ρ' α (unnormZMod_pos S O hS hO hδ hint ⟨h.1, h.2.1, h.2.2⟩)
      (partitionMod_pos S O hS hO hδ hη hint h.2.2)
  have hopen := (isOpen_extMomentDomain δ η).mem_nhds hmem
  have hJB_ev : (fun JB' ↦ W'BAnal S O Jφ JB' ρ α) =ᶠ[𝓝 JB]
      fun JB' ↦ -(1 / 2 : ℝ) * ∑ y, JB' y ^ 2 + WModAnal S O Jφ (ρ + α • JB') α :=
    Filter.Eventually.mono
      ((by fun_prop : Continuous fun JB' ↦ (Jφ, JB', ρ, α)).continuousAt.preimage_mem_nhds hopen)
      fun _ h ↦ hW' h
  have hρ_ev : (fun ρ' ↦ W'BAnal S O Jφ JB ρ' α) =ᶠ[𝓝 ρ]
      fun ρ' ↦ -(1 / 2 : ℝ) * ∑ y, JB y ^ 2 + WModAnal S O Jφ (ρ' + α • JB) α :=
    Filter.Eventually.mono
      ((by fun_prop : Continuous fun ρ' ↦ (Jφ, JB, ρ', α)).continuousAt.preimage_mem_nhds hopen)
      fun _ h ↦ hW' h
  have h1' := ((HasFDerivAt.fun_sum (u := Finset.univ) fun y _ ↦ (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : V ↦ ℝ) y).hasFDerivAt.pow 2).const_mul (-(1 / 2 : ℝ))).add
    (hG_diff.hasFDerivAt.comp JB ((α • ContinuousLinearMap.id ℝ (V → ℝ)).hasFDerivAt.const_add ρ))
  have h2' := (hG_diff.hasFDerivAt.comp ρ ((ContinuousLinearMap.id ℝ
    (V → ℝ)).hasFDerivAt.add_const (α • JB))).const_add (-(1 / 2 : ℝ) * ∑ y, JB y ^ 2)
  rw [hJB_ev.fderiv_eq, hρ_ev.fderiv_eq, show fderiv ℝ (fun JB' ↦ -(1 / 2 : ℝ) * ∑ y, JB' y ^ 2 +
      WModAnal S O Jφ (ρ + α • JB') α) JB = _ from h1'.fderiv, show fderiv ℝ (fun ρ' ↦
      -(1 / 2 : ℝ) * ∑ y, JB y ^ 2 + WModAnal S O Jφ (ρ' + α • JB) α) ρ = _ from h2'.fderiv]
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ContinuousLinearMap.map_smul, Nat.reduceSub, pow_one, nsmul_eq_mul, Nat.cast_ofNat]; ring
/-- Coordinate-derivative form of the analytic Ward identity for `W'_B`. -/
theorem ward_identity_W'B_anal [DecidableEq V] {Jφ JB ρ : V → ℝ} {α : ℝ}
    (hmem : (Jφ, JB, ρ, α) ∈ extMomentDomain V δ η) (x : V) :
    -(JB x) = deriv (fun j ↦ W'BAnal S O Jφ (Function.update JB x j) ρ α) (JB x) -
      α * deriv (fun r ↦ W'BAnal S O Jφ JB (Function.update ρ x r) α) (ρ x) := by
  have hcd := ((contDiffOn_W'B_anal S O hS hO hδ hη hint).contDiffAt
    ((isOpen_extMomentDomain δ η).mem_nhds hmem)).differentiableAt (by simp)
  have hd1 : DifferentiableAt ℝ (fun JB' ↦ W'BAnal S O Jφ JB' ρ α) JB := by
    simpa only [Function.comp_def] using
      hcd.comp JB (by fun_prop : DifferentiableAt ℝ (fun JB' : V → ℝ ↦ (Jφ, JB', ρ, α)) JB)
  have hd2 : DifferentiableAt ℝ (fun ρ' ↦ W'BAnal S O Jφ JB ρ' α) ρ := by
    simpa only [Function.comp_def] using
      hcd.comp ρ (by fun_prop : DifferentiableAt ℝ (fun ρ' : V → ℝ ↦ (Jφ, JB, ρ', α)) ρ)
  rw [(hasDerivAt_update_eq_fderiv hd1 x).deriv, (hasDerivAt_update_eq_fderiv hd2 x).deriv]
  exact ward_identity_W'B_anal_fderiv S O hS hO hδ hη hint hmem x
/-- Analytic Master Equation proved from a supplied `W'_B` Ward identity on `extMomentDomain`. -/
theorem master_equation_from_ward_hyp [DecidableEq V] {r : ℕ} (hr : 1 ≤ r) (xs : Fin r → V)
    (hward : ∀ (JB ρ : V → ℝ) (α : ℝ), (0, JB, ρ, α) ∈ extMomentDomain V δ η → ∀ x : V,
      fderiv ℝ (fun JB' ↦ W'BAnal S O 0 JB' ρ α) JB (Pi.single x 1) =
        -(JB x) + α * fderiv ℝ (fun ρ' ↦ W'BAnal S O 0 JB ρ' α) ρ (Pi.single x 1)) :
    (Nat.factorial r : ℝ)⁻¹ * iteratedDeriv r (fun α ↦ (-1 : ℝ) ^ (r - 1) *
      directionalDeriv xs (fun JB ↦ WBAnal S O 0 JB α) 0) 0 =
      (-1 : ℝ) ^ (r - 1) * directionalDeriv xs (fun ρ ↦ WAnal S O 0 ρ) 0 := by
  let U : Set ((V → ℝ) × (V → ℝ) × ℝ) := {p | (0, p.1, p.2.1, p.2.2) ∈ extMomentDomain V δ η}
  have hU : IsOpen U := (isOpen_extMomentDomain δ η).preimage (by fun_prop)
  have hF : ContDiffOn ℝ ∞ (fun p : (V → ℝ) × (V → ℝ) × ℝ ↦ W'BAnal S O 0 p.1 p.2.1 p.2.2) U :=
    (contDiffOn_W'B_anal S O hS hO hδ hη hint).comp
      (f := fun p : (V → ℝ) × (V → ℝ) × ℝ ↦ (0, p.1, p.2.1, p.2.2)) (by fun_prop) fun _ h ↦ h
  have hev : (fun α ↦ directionalDeriv xs (fun JB ↦ WBAnal S O 0 JB α) 0) =ᶠ[𝓝 0]
      fun α ↦ (if r = 1 then 0 else if h2 : r = 2 then
        -(if xs ⟨0, hr⟩ = xs ⟨1, by omega⟩ then 1 else 0) else 0) +
        α ^ r * directionalDeriv xs (fun ρ ↦ W'BAnal S O 0 0 ρ α) 0 := by
    filter_upwards [(by fun_prop : Continuous fun α : ℝ ↦ ((0 : V → ℝ), (0 : V → ℝ), α)).tendsto 0
      (hU.mem_nhds (by simp [U, hδ, hη]))] with α hα
    have hfun : (fun JB ↦ W'BAnal S O 0 JB 0 α) = fun JB ↦ WBAnal S O 0 JB α :=
      funext fun JB ↦ W'B_anal_zero_rho S O 0 JB α
    simpa [hfun] using ward_implies_directionalDeriv hU hF hward hr xs hα
  have hg_cd := contDiffAt_directionalDeriv_slice xs hδ hη (fun Jφ ρ α ↦ W'BAnal S O Jφ 0 ρ α)
    ((contDiffOn_W'B_anal S O hS hO hδ hη hint).comp
      (f := fun p : (V → ℝ) × (V → ℝ) × ℝ ↦ (p.1, (0 : V → ℝ), p.2.1, p.2.2)) (by fun_prop)
      fun p hp ↦ ⟨(mem_expMomentDomain.mp hp).1, by simpa using (mem_expMomentDomain.mp hp).2.1,
        (mem_expMomentDomain.mp hp).2.2⟩)
  rw [master_lhs_reduction S O hr xs hg_cd hev,
    show (fun ρ ↦ W'BAnal S O 0 0 ρ 0) = fun ρ ↦ WAnal S O 0 ρ from
      funext fun ρ ↦ W'B_anal_zero_alpha S O 0 ρ]
/-- Analytic Master Equation proved via the Ward identity and `ward_implies_directionalDeriv`. -/
theorem master_equation_from_ward [DecidableEq V] {r : ℕ} (hr : 1 ≤ r) (xs : Fin r → V) :
    (Nat.factorial r : ℝ)⁻¹ * iteratedDeriv r (fun α ↦ (-1 : ℝ) ^ (r - 1) *
      directionalDeriv xs (fun JB ↦ WBAnal S O 0 JB α) 0) 0 =
      (-1 : ℝ) ^ (r - 1) * directionalDeriv xs (fun ρ ↦ WAnal S O 0 ρ) 0 :=
  master_equation_from_ward_hyp S O hS hO hδ hη hint hr xs fun JB ρ α hm x ↦ by
    linarith [ward_identity_W'B_anal_fderiv S O hS hO hδ hη hint hm x]
/-- Direct proof of the analytic Master Equation via exact Gaussian elimination. -/
theorem master_equation_from_gaussian [DecidableEq V] {r : ℕ} (hr : 1 ≤ r) (xs : Fin r → V) :
    (Nat.factorial r : ℝ)⁻¹ * iteratedDeriv r (fun α ↦ (-1 : ℝ) ^ (r - 1) *
      directionalDeriv xs (fun JB ↦ WBAnal S O 0 JB α) 0) 0 =
      (-1 : ℝ) ^ (r - 1) * directionalDeriv xs (fun ρ ↦ WAnal S O 0 ρ) 0 := by
  let c := directionalDeriv xs (fun JB : V → ℝ ↦ -(1 / 2 : ℝ) * ∑ x, JB x ^ 2) 0
  have hev : (fun α ↦ directionalDeriv xs (fun JB ↦ WBAnal S O 0 JB α) 0) =ᶠ[𝓝 0]
      fun α ↦ c + α ^ r * directionalDeriv xs (fun ρ ↦ WModAnal S O 0 ρ α) 0 := by
    filter_upwards [Metric.ball_mem_nhds 0 hδ] with α hα
    have hα' : |α| < δ := by simpa [Real.dist_eq] using hα
    have hs_open : IsOpen {ρ : V → ℝ | (0, ρ, α) ∈ expMomentDomain V δ η} :=
      (isOpen_expMomentDomain δ η).preimage (by fun_prop)
    have hW_cd : ContDiffOn ℝ ∞ (fun ρ ↦ WModAnal S O 0 ρ α)
        {ρ | (0, ρ, α) ∈ expMomentDomain V δ η} :=
      (contDiffOn_WMod_anal S O hS hO hδ hη hint).comp (f := fun ρ ↦ (0, ρ, α))
        (by fun_prop) fun _ h ↦ h
    have hJB_ev : (fun JB ↦ WBAnal S O 0 JB α) =ᶠ[𝓝 0]
        fun JB ↦ -(1 / 2 : ℝ) * ∑ x, JB x ^ 2 + WModAnal S O 0 (α • JB) α := by
      filter_upwards [(by fun_prop : Continuous fun JB : V → ℝ ↦
        ((0 : V → ℝ), JB, (0 : V → ℝ), α)).tendsto 0 ((isOpen_extMomentDomain δ η).mem_nhds
        (by simp [hη, hα']))] with JB hJB
      have hJB' := mem_extMomentDomain.mp hJB
      rw [← W'B_anal_zero_rho, W'B_anal_eq S O 0 JB 0 α
        (unnormZMod_pos S O hS hO hδ hint ⟨hJB'.1, hJB'.2.1, hJB'.2.2⟩)
        (partitionMod_pos S O hS hO hδ hη hint hJB'.2.2)]; simp
    have hy0 : α • (0 : V → ℝ) ∈ {ρ | (0, ρ, α) ∈ expMomentDomain V δ η} := by
      simpa only [smul_zero] using (by simp [hη, hα'] : (0 : V → ℝ) ∈ _)
    have hsm_cd : ContDiffAt ℝ (↑r) (fun JB : V → ℝ ↦ WModAnal S O 0 (α • JB) α) 0 :=
      ((hW_cd.contDiffAt (hs_open.mem_nhds hy0)).comp 0
        (by fun_prop : ContDiffAt ℝ ∞ (fun JB : V → ℝ ↦ α • JB) 0)).of_le (by simp)
    rw [directionalDeriv_congr_eventuallyEq xs hJB_ev, directionalDeriv_add xs
      (by fun_prop : ContDiffAt ℝ (↑r) (fun JB : V → ℝ ↦ -(1 / 2 : ℝ) * ∑ x, JB x ^ 2) 0) hsm_cd,
      directionalDeriv_comp_smul xs α hs_open hW_cd (y := 0) hy0, smul_zero]
  rw [master_lhs_reduction S O hr xs (contDiffAt_directionalDeriv_slice xs hδ hη (WModAnal S O)
    (contDiffOn_WMod_anal S O hS hO hδ hη hint)) hev]
  have hg0 : (fun ρ : V → ℝ ↦ WModAnal S O 0 ρ 0) = fun ρ ↦ WAnal S O 0 ρ := funext fun ρ ↦ by
    simp [WMod_anal_apply, ZMod_anal_apply, W_anal_apply, Z_anal_apply, unnormZMod_apply,
      unnormZ_apply, partitionMod_def, partitionS_def, modifiedAction_apply]
  change (-1 : ℝ) ^ (r - 1) * directionalDeriv xs (fun ρ ↦ WModAnal S O 0 ρ 0) 0 = _; rw [hg0]
end ExpSmooth
end WardAndMasterEquation

section Phi4Witness
/-- Finite-lattice 2-site `λφ⁴` Euclidean action with mass `m` and coupling `lam`. -/
noncomputable def phi4Action (m lam : ℝ) (φ : Fin 2 → ℝ) : ℝ :=
  ∑ x, (m ^ 2 / 2 * φ x ^ 2 + lam / 24 * φ x ^ 4) + (φ 0 - φ 1) ^ 2 / 2
theorem phi4Action_def (m lam : ℝ) : phi4Action m lam = fun φ ↦
    ∑ x, (m ^ 2 / 2 * φ x ^ 2 + lam / 24 * φ x ^ 4) + (φ 0 - φ 1) ^ 2 / 2 := by rfl
@[simp] theorem phi4Action_apply (m lam : ℝ) (φ : Fin 2 → ℝ) : phi4Action m lam φ =
    ∑ x, (m ^ 2 / 2 * φ x ^ 2 + lam / 24 * φ x ^ 4) + (φ 0 - φ 1) ^ 2 / 2 := by rfl
/-- Polynomial exponential-moment integrability for 2-site `λφ⁴` (`0 < lam`, `δ < √(lam / 3)`). -/
theorem phi4_integrable_exp_moments (m lam : ℝ) (hlam : 0 < lam) {δ η : ℝ} (hδ : 0 < δ)
    (hδ_bd : δ < √(lam / 3)) (hη : 0 < η) (k : ℕ) :
    Integrable (fun φ : Fin 2 → ℝ ↦ (1 + ∑ x, (|φ x| + |compositePowerOp 2 φ x|)) ^ k *
      exp (-phi4Action m lam φ + (δ ^ 2 / 2) * ∑ x, compositePowerOp 2 φ x ^ 2 +
        η * ∑ x, (|φ x| + |compositePowerOp 2 φ x|))) := by
  have hδ2 : δ ^ 2 < lam / 3 := by
    rw [← sq_sqrt (by positivity : 0 ≤ lam / 3)]
    exact sq_lt_sq' (by linarith [sqrt_nonneg (lam / 3)]) hδ_bd
  set c₄ : ℝ := lam / 24 - δ ^ 2 / 8; have hc4 : 0 < c₄ := by dsimp [c₄]; linarith
  set B : ℝ := (k : ℝ) + η + 1; set C : ℝ := exp (η / 2 + B ^ 2 / (4 * c₄))
  have hprod : Integrable (fun φ : Fin 2 → ℝ ↦ ∏ x : Fin 2, (C * exp (-(1 : ℝ) * φ x ^ 2)))
      volume := by
    rw [volume_pi]
    exact Integrable.fintype_prod fun _ ↦ (integrable_exp_neg_mul_sq zero_lt_one).const_mul C
  refine (hprod.const_mul (4 ^ k : ℝ)).mono' ((by
    simp only [phi4Action_apply, compositePowerOp_two]
    fun_prop : Continuous _).aestronglyMeasurable) (Filter.Eventually.of_forall fun φ ↦ ?_)
  have hpt (t : ℝ) : 1 + (|t| + |t ^ 2 / 2|) ≤ 2 * exp (t ^ 2) := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2)]
    nlinarith [sq_abs t, sq_nonneg (|t| - 1), add_one_le_exp (t ^ 2)]
  have hpoly : (1 + ∑ x, (|φ x| + |compositePowerOp 2 φ x|)) ^ k ≤
      4 ^ k * ∏ x, exp ((k : ℝ) * φ x ^ 2) := by
    have hsum_le : 1 + ∑ x, (|φ x| + |compositePowerOp 2 φ x|) ≤ ∏ x, (2 * exp (φ x ^ 2)) := by
      have hp0 := hpt (φ 0); have hp1 := hpt (φ 1)
      simp only [Fin.sum_univ_two, Fin.prod_univ_two, compositePowerOp_two] at *
      nlinarith [abs_nonneg (φ 0), abs_nonneg (φ 1),
        abs_nonneg (φ 0 ^ 2 / 2), abs_nonneg (φ 1 ^ 2 / 2)]
    refine (pow_le_pow_left₀ (by positivity) hsum_le k).trans_eq ?_
    simp only [Fin.prod_univ_two, mul_pow, ← exp_nat_mul]
    rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k by rw [← mul_pow]; norm_num]; ring
  have hsite (t : ℝ) : (k : ℝ) * t ^ 2 + η * (|t| + |t ^ 2 / 2|) - c₄ * t ^ 4 ≤
      (η / 2 + B ^ 2 / (4 * c₄)) - (1 : ℝ) * t ^ 2 := by
    rw [abs_of_nonneg (by positivity : 0 ≤ t ^ 2 / 2)]
    have hηt := mul_le_mul_of_nonneg_left (by nlinarith [sq_abs t, sq_nonneg (|t| - 1)] :
      |t| ≤ (1 + t ^ 2) / 2) hη.le
    have hbd : B * t ^ 2 - c₄ * t ^ 4 = B ^ 2 / (4 * c₄) - c₄ * (t ^ 2 - B / (2 * c₄)) ^ 2 := by
      field_simp [hc4.ne']; ring
    have hsq : 0 ≤ c₄ * (t ^ 2 - B / (2 * c₄)) ^ 2 := by positivity
    dsimp [B] at hbd; linarith
  have hexp_le : -phi4Action m lam φ + (δ ^ 2 / 2) * ∑ x, compositePowerOp 2 φ x ^ 2 +
      η * ∑ x, (|φ x| + |compositePowerOp 2 φ x|) ≤
      ∑ x, (η * (|φ x| + |φ x ^ 2 / 2|) - c₄ * φ x ^ 4) := by
    simp only [phi4Action_apply, compositePowerOp_two, Fin.sum_univ_two, c₄]
    linarith [show 0 ≤ m ^ 2 / 2 * φ 0 ^ 2 by positivity,
      show 0 ≤ m ^ 2 / 2 * φ 1 ^ 2 by positivity, show 0 ≤ (φ 0 - φ 1) ^ 2 / 2 by positivity]
  rw [norm_of_nonneg (by positivity)]
  refine (mul_le_mul hpoly (exp_le_exp.mpr hexp_le) (exp_pos _).le (by positivity)).trans ?_
  rw [exp_sum, mul_assoc, ← Finset.prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  refine mul_le_mul
    (by dsimp [C]; rw [← exp_add, ← exp_add]; exact exp_le_exp.mpr (by linarith [hsite (φ 0)]))
    (by dsimp [C]; rw [← exp_add, ← exp_add]; exact exp_le_exp.mpr (by linarith [hsite (φ 1)]))
    (by positivity) (by positivity)
/-- Joint non-vacuity instantiation of the Master Equation on 2-site `λφ⁴` theory. -/
theorem phi4_nonvacuity_master_equation (m lam : ℝ) (hlam : 0 < lam) {r : ℕ} (hr : 1 ≤ r)
    (xs : Fin r → Fin 2) :
    (Nat.factorial r : ℝ)⁻¹ * iteratedDeriv r (fun α ↦ (-1 : ℝ) ^ (r - 1) *
      directionalDeriv xs (fun JB ↦ WBAnal (phi4Action m lam) (compositePowerOp 2) 0 JB α) 0) 0 =
      (-1 : ℝ) ^ (r - 1) *
        directionalDeriv xs (fun ρ ↦ WAnal (phi4Action m lam) (compositePowerOp 2) 0 ρ) 0 := by
  have hδ : 0 < √(lam / 3) / 2 := half_pos (sqrt_pos.mpr (by positivity))
  exact master_equation_from_ward (phi4Action m lam) (compositePowerOp 2)
    (Continuous.measurable (by rw [phi4Action_def]; fun_prop))
    (fun _ ↦ Continuous.measurable (by simp only [compositePowerOp_two]; fun_prop)) hδ zero_lt_one
    (phi4_integrable_exp_moments m lam hlam hδ (half_lt_self (by positivity)) zero_lt_one) hr xs
end Phi4Witness

section GaussianCollapse
/-- Standard product Gaussian measure `N(0, I)` on `V → ℝ`. -/
noncomputable def stdGaussianPi (V : Type*) [Fintype V] : Measure (V → ℝ) :=
  Measure.pi fun _ : V ↦ gaussianReal 0 1
theorem stdGaussianPi_def (V : Type*) [Fintype V] :
    stdGaussianPi V = Measure.pi fun _ : V ↦ gaussianReal 0 1 := by rfl
/-- Second moment matrix of `stdGaussianPi V`: `∫ B, B x * B y = δ_{x, y}`. -/
theorem integral_eval_mul_eval_stdGaussianPi {V : Type*} [Fintype V] [DecidableEq V] (x y : V) :
    ∫ B : V → ℝ, B x * B y ∂(stdGaussianPi V) = if x = y then 1 else 0 := by
  by_cases hxy : x = y
  · subst hxy
    have hv : Var[id; gaussianReal 0 1] = 1 := by simp
    rw [variance_eq_sub (memLp_id_gaussianReal 2)] at hv
    have h2 : ∫ t : ℝ, t ^ 2 ∂(gaussianReal 0 1) = 1 := by
      simpa [integral_id_gaussianReal] using hv
    have hrew : (fun B : V → ℝ ↦ B x * B x) = fun B ↦ ∏ z, if z = x then B z ^ 2 else 1 :=
      funext fun B ↦ by
        rw [Finset.prod_eq_single x (fun _ _ hz ↦ by simp [hz]) (by simp)]; simp [sq]
    rw [hrew, stdGaussianPi_def,
      integral_fintype_prod_eq_prod (fun z (t : ℝ) ↦ if z = x then t ^ 2 else 1),
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      Finset.prod_eq_single x (fun _ _ hz ↦ by simp [hz]) (by simp)]
    simpa using h2
  · have hrew : (fun B : V → ℝ ↦ B x * B y) =
        fun B ↦ ∏ z, if z = x then B z else if z = y then B z else 1 := funext fun B ↦ by
      rw [Finset.prod_eq_mul_prod_sdiff_singleton x _ (by simp), ite_eq_left_iff.mpr fun h ↦
        (h rfl).elim, Finset.prod_eq_single y (fun z hz hzy ↦ by
          have hzx : z ≠ x := by simpa using (Finset.mem_sdiff.mp hz).2
          simp [hzx, hzy])
          (fun h ↦ (h (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [Ne.symm hxy]⟩)).elim)]
      simp [Ne.symm hxy]
    rw [hrew, stdGaussianPi_def,
      integral_fintype_prod_eq_prod (fun z (t : ℝ) ↦ if z = x then t else if z = y then t else 1),
      ite_eq_right_iff.mpr fun h ↦ (hxy h).elim]
    exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [integral_id_gaussianReal])
/-- Gaussian collapse identity for quadratic composite operators under `stdGaussianPi V`. -/
theorem gaussian_collapse_phi2 {V : Type*} [Fintype V] (α : ℝ) (φ : V → ℝ) :
    ∫ B : V → ℝ, (∑ x, (α / 2) * B x * φ x ^ 2) *
        (∑ y, (α / 2) * B y * φ y ^ 2) ∂(stdGaussianPi V) = ∑ x, (α ^ 2 / 4) * φ x ^ 4 := by
  classical
  have hint (x y : V) : Integrable (fun B : V → ℝ ↦
      ((α / 2) * B x * φ x ^ 2) * ((α / 2) * B y * φ y ^ 2)) (stdGaussianPi V) := by
    have hmp (z : V) : MemLp (fun B : V → ℝ ↦ B z) 2 (stdGaussianPi V) :=
      (memLp_id_gaussianReal 2).comp_measurePreserving (measurePreserving_eval _ z)
    convert ((hmp x).integrable_mul (hmp y)).const_mul ((α / 2) ^ 2 * φ x ^ 2 * φ y ^ 2)
      using 1; ext B; simp only [Pi.mul_apply]; ring
  rw [show (fun B : V → ℝ ↦ (∑ x, (α / 2) * B x * φ x ^ 2) * (∑ y, (α / 2) * B y * φ y ^ 2)) =
      fun B ↦ ∑ x, ∑ y, ((α / 2) * B x * φ x ^ 2) * ((α / 2) * B y * φ y ^ 2) from
      funext fun B ↦ by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..,
    integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦ hint x y]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [integral_finsetSum _ fun y _ ↦ hint x y]
  simp_rw [show ∀ y (B : V → ℝ), ((α / 2) * B x * φ x ^ 2) * ((α / 2) * B y * φ y ^ 2) =
      ((α / 2) ^ 2 * φ x ^ 2 * φ y ^ 2) * (B x * B y) from fun _ _ ↦ by ring,
    integral_const_mul, integral_eval_mul_eval_stdGaussianPi x]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
/-- Gaussian collapse identity on `stdGaussian (EuclideanSpace ℝ V)`. -/
theorem gaussian_collapse_phi2_stdGaussian {V : Type*} [Fintype V] (α : ℝ) (φ : V → ℝ) :
    ∫ B : EuclideanSpace ℝ V, (∑ x, (α / 2) * B x * φ x ^ 2) *
        (∑ y, (α / 2) * B y * φ y ^ 2) ∂(stdGaussian (EuclideanSpace ℝ V)) =
      ∑ x, (α ^ 2 / 4) * φ x ^ 4 := by
  rw [← map_pi_eq_stdGaussian, integral_map (Measurable.aemeasurable (WithLp.measurable_toLp 2 _))
    (by fun_prop : Continuous _).aestronglyMeasurable]
  exact gaussian_collapse_phi2 α φ
end GaussianCollapse
end Papers.arxiv_2501_17138

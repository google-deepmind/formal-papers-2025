module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zepeng Wang and Juan Peypouquet, "Fast convex optimization via inertial systems with
asymptotically vanishing viscosity and Hessian-driven damping", arXiv:2506.21730v2 (2025-07-17),
https://arxiv.org/abs/2506.21730. Original paper copyright (c) 2025 Zepeng Wang and Juan
Peypouquet, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements, definitions, and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
/-!
# Inertial Gradient Algorithms: Definitions and Lyapunov Energy

This module formalizes under standard Lean axioms the core definitions, constructive iterates,
discrete velocity recurrence, discrete Lyapunov energy, and one-step Lyapunov difference inequality
for the inertial gradient algorithms with asymptotically vanishing viscosity and Hessian-driven
damping on real Hilbert spaces from Section 1 and Section 3.1 of Zepeng Wang and Juan Peypouquet,
*"Fast convex optimization via inertial systems with asymptotically vanishing viscosity and
Hessian-driven damping"* (`arXiv:2506.21730v2`, `2025-07-17`).

Discretizing the inertial dynamics with Hessian-driven damping at step parameter `h ∈ (0, 1 / √L]`
and discrete velocity `v_k = (x_{k + 1} - x_k) / h` yields the accelerated gradient method `(AGM)`
(`y_{k + 1} = x_k - h^2 • ∇f(x_k)`,
`x_{k + 1} = y_{k + 1} + (k / (k + α)) • (y_{k + 1} - y_k)`
`  + ((k / (k + α)) * (γ - 1)) • (y_{k + 1} - x_k)`), which specializes at `γ = 1` and `s = h^2` to
Nesterov's accelerated gradient method `(NAG)`. Using the Lyapunov sequence `E_k`, we prove the
suboptimality bounds, the one-step energy difference inequality, and a 1D strict-inequality
counterexample refuting equality under all standing hypotheses.

## Main declarations

* `Papers.arxiv_2506_21730.IsAGMSeq`, `Papers.arxiv_2506_21730.IsNAGSeq`,
  `Papers.arxiv_2506_21730.isAGMSeq_one_iff_isNAGSeq`,
  `Papers.arxiv_2506_21730.agmVelocity`, `Papers.arxiv_2506_21730.agmState`,
  `Papers.arxiv_2506_21730.agmX`, `Papers.arxiv_2506_21730.agmY`,
  `Papers.arxiv_2506_21730.isAGMSeq_agmX_agmY`, `Papers.arxiv_2506_21730.agmX_two`,
  `Papers.arxiv_2506_21730.agmVelocity_agmX_one`,
  `Papers.arxiv_2506_21730.agm_velocity_recurrence`.
* `Papers.arxiv_2506_21730.agmPhi`, `Papers.arxiv_2506_21730.agmPhi_sub_eq`,
  `Papers.arxiv_2506_21730.agmPsi`, `Papers.arxiv_2506_21730.agmEnergy`,
  `Papers.arxiv_2506_21730.apply_agm_y_succ_le`, `Papers.arxiv_2506_21730.sub_le_agmPsi`,
  `Papers.arxiv_2506_21730.sub_le_agmEnergy_div`,
  `Papers.arxiv_2506_21730.agmEnergy_succ_sub_le`,
  `Papers.arxiv_2506_21730.erratum_agmEnergy_succ_sub_ne`.

## Source correspondence

Read against `main.tex` (`arXiv:2506.21730v2`, `2025-07-17`):

* Section 1, `(NAG)` (lines 77–84): `IsNAGSeq`, `isAGMSeq_one_iff_isNAGSeq`.
* Section 3, Eq. (3.1), `(AGM)`, Eq. (3.4) (lines 299–325, 373–378): `agmVelocity`, `IsAGMSeq`,
  `agmState`, `agmX`, `agmY`, `isAGMSeq_agmX_agmY`, `agmX_two`, `agmVelocity_agmX_one`,
  `agm_velocity_recurrence`, `agmPhi_sub_eq`.
* Section 3.1, Eq. (3.2), Remark 3.1, Proposition 3.1 (lines 335–426): `agmPhi`, `agmPsi`,
  `agmEnergy`, `apply_agm_y_succ_le`, `sub_le_agmPsi`, `sub_le_agmEnergy_div`,
  `agmEnergy_succ_sub_le`, `erratum_agmEnergy_succ_sub_ne` (see `README.md`, Formalization Notes).
-/
public section

noncomputable section

namespace Papers.arxiv_2506_21730

open Filter Set Topology
open scoped Asymptotics RealInnerProductSpace

/-! ### Inertial gradient sequences `(AGM)` and `(NAG)`, velocity, and constructive iterates -/

section Iterates

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Two sequences `x y : ℕ → H` form an accelerated gradient method `(AGM)` trajectory with
viscosity parameter `α`, Hessian-damping parameter `γ`, step parameter `h`, and vector field `g`
when for every `k ≥ 1`, `y_{k + 1} = x_k - h^2 • g(x_k)` and
`x_{k + 1} = y_{k + 1} + (k / (k + α)) • (y_{k + 1} - y_k)`
`  + ((k / (k + α)) * (γ - 1)) • (y_{k + 1} - x_k)`. -/
def IsAGMSeq (α γ h : ℝ) (g : H → H) (x y : ℕ → H) : Prop :=
  (∀ k ≥ 1, y (k + 1) = x k - h ^ 2 • g (x k)) ∧
    ∀ k ≥ 1, x (k + 1) = y (k + 1) + ((k : ℝ) / ((k : ℝ) + α)) • (y (k + 1) - y k) +
      ((k : ℝ) / ((k : ℝ) + α) * (γ - 1)) • (y (k + 1) - x k)
/-- Defining formula for `Papers.arxiv_2506_21730.IsAGMSeq`. -/
theorem isAGMSeq_def (α γ h : ℝ) (g : H → H) (x y : ℕ → H) :
    IsAGMSeq α γ h g x y =
      ((∀ k ≥ 1, y (k + 1) = x k - h ^ 2 • g (x k)) ∧
        ∀ k ≥ 1, x (k + 1) = y (k + 1) + ((k : ℝ) / ((k : ℝ) + α)) • (y (k + 1) - y k) +
          ((k : ℝ) / ((k : ℝ) + α) * (γ - 1)) • (y (k + 1) - x k)) := by rfl
@[simp, grind =] theorem isAGMSeq_iff {α γ h : ℝ} {g : H → H} {x y : ℕ → H} :
    IsAGMSeq α γ h g x y ↔
      (∀ k ≥ 1, y (k + 1) = x k - h ^ 2 • g (x k)) ∧
        ∀ k ≥ 1, x (k + 1) = y (k + 1) + ((k : ℝ) / ((k : ℝ) + α)) • (y (k + 1) - y k) +
          ((k : ℝ) / ((k : ℝ) + α) * (γ - 1)) • (y (k + 1) - x k) := Iff.rfl

/-- Two sequences `x y : ℕ → H` form a Nesterov accelerated gradient `(NAG)` trajectory with
damping parameter `α`, step size `s`, and vector field `g` when for every `k ≥ 1`,
`y_{k + 1} = x_k - s • g(x_k)` and `x_{k + 1} = y_{k + 1} + (k / (k + α)) • (y_{k + 1} - y k)`. -/
def IsNAGSeq (α s : ℝ) (g : H → H) (x y : ℕ → H) : Prop :=
  (∀ k ≥ 1, y (k + 1) = x k - s • g (x k)) ∧
    ∀ k ≥ 1, x (k + 1) = y (k + 1) + ((k : ℝ) / ((k : ℝ) + α)) • (y (k + 1) - y k)
/-- Defining formula for `Papers.arxiv_2506_21730.IsNAGSeq`. -/
theorem isNAGSeq_def (α s : ℝ) (g : H → H) (x y : ℕ → H) :
    IsNAGSeq α s g x y =
      ((∀ k ≥ 1, y (k + 1) = x k - s • g (x k)) ∧
        ∀ k ≥ 1, x (k + 1) = y (k + 1) + ((k : ℝ) / ((k : ℝ) + α)) • (y (k + 1) - y k)) := by rfl
@[simp, grind =] theorem isNAGSeq_iff {α s : ℝ} {g : H → H} {x y : ℕ → H} :
    IsNAGSeq α s g x y ↔
      (∀ k ≥ 1, y (k + 1) = x k - s • g (x k)) ∧
        ∀ k ≥ 1, x (k + 1) = y (k + 1) + ((k : ℝ) / ((k : ℝ) + α)) • (y (k + 1) - y k) :=
  Iff.rfl
/-- At `γ = 1`, `(AGM)` with step parameter `h` coincides with Nesterov's `(NAG)` method at step
size `h ^ 2`. -/
@[grind =] theorem isAGMSeq_one_iff_isNAGSeq {α h : ℝ} {g : H → H} {x y : ℕ → H} :
    IsAGMSeq α 1 h g x y ↔ IsNAGSeq α (h ^ 2) g x y := by simp [isAGMSeq_iff, isNAGSeq_iff]

/-- Discrete velocity `v_k = h⁻¹ • (x (k + 1) - x k)` of an iterate sequence `x : ℕ → H`. -/
def agmVelocity (h : ℝ) (x : ℕ → H) (k : ℕ) : H := h⁻¹ • (x (k + 1) - x k)
/-- Defining formula for `Papers.arxiv_2506_21730.agmVelocity`. -/
theorem agmVelocity_def (h : ℝ) (x : ℕ → H) (k : ℕ) :
    agmVelocity h x k = h⁻¹ • (x (k + 1) - x k) := by rfl
@[simp, grind =] theorem agmVelocity_zero_step (x : ℕ → H) (k : ℕ) : agmVelocity 0 x k = 0 := by
  simp [agmVelocity_def]
@[simp] theorem agmVelocity_const (h : ℝ) (c : H) (k : ℕ) : agmVelocity h (fun _ ↦ c) k = 0 := by
  simp [agmVelocity_def]

/-- Constructive `(x_k, y_k)` state recursion for `(AGM)` starting at `x_1 = x₁` and
`y_1 = x₁ - (γ * h ^ 2) • g x₁` (with index `0` set equal to index `1`). -/
def agmState (α γ h : ℝ) (g : H → H) (x₁ : H) : ℕ → H × H
  | 0 => (x₁, x₁ - (γ * h ^ 2) • g x₁)
  | 1 => (x₁, x₁ - (γ * h ^ 2) • g x₁)
  | k + 2 =>
    let p := agmState α γ h g x₁ (k + 1)
    let yNext := p.1 - h ^ 2 • g p.1
    let q := ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + α)
    (yNext + q • (yNext - p.2) + (q * (γ - 1)) • (yNext - p.1), yNext)
@[simp, grind =] theorem agmState_zero (α γ h : ℝ) (g : H → H) (x₁ : H) :
    agmState α γ h g x₁ 0 = (x₁, x₁ - (γ * h ^ 2) • g x₁) := by rfl
@[simp, grind =] theorem agmState_one (α γ h : ℝ) (g : H → H) (x₁ : H) :
    agmState α γ h g x₁ 1 = (x₁, x₁ - (γ * h ^ 2) • g x₁) := by rfl
/-- Defining formula for `Papers.arxiv_2506_21730.agmState` at `k + 2`. -/
theorem agmState_def (α γ h : ℝ) (g : H → H) (x₁ : H) (k : ℕ) :
    agmState α γ h g x₁ (k + 2) =
      let p := agmState α γ h g x₁ (k + 1)
      let yNext := p.1 - h ^ 2 • g p.1
      let q := ((k + 1 : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) + α)
      (yNext + q • (yNext - p.2) + (q * (γ - 1)) • (yNext - p.1), yNext) := by rfl

/-- Primal iterate sequence `x_k` generated by `agmState`. -/
def agmX (α γ h : ℝ) (g : H → H) (x₁ : H) (k : ℕ) : H := (agmState α γ h g x₁ k).1
/-- Defining formula for `Papers.arxiv_2506_21730.agmX`. -/
theorem agmX_def (α γ h : ℝ) (g : H → H) (x₁ : H) (k : ℕ) :
    agmX α γ h g x₁ k = (agmState α γ h g x₁ k).1 := by rfl
/-- Auxiliary gradient-step sequence `y_k` generated by `agmState`. -/
def agmY (α γ h : ℝ) (g : H → H) (x₁ : H) (k : ℕ) : H := (agmState α γ h g x₁ k).2
/-- Defining formula for `Papers.arxiv_2506_21730.agmY`. -/
theorem agmY_def (α γ h : ℝ) (g : H → H) (x₁ : H) (k : ℕ) :
    agmY α γ h g x₁ k = (agmState α γ h g x₁ k).2 := by rfl
@[simp, grind =] theorem agmX_one (α γ h : ℝ) (g : H → H) (x₁ : H) : agmX α γ h g x₁ 1 = x₁ := by
  rfl
@[simp, grind =] theorem agmY_one (α γ h : ℝ) (g : H → H) (x₁ : H) :
    agmY α γ h g x₁ 1 = x₁ - (γ * h ^ 2) • g x₁ := by rfl
/-- `(agmX α γ h g x₁, agmY α γ h g x₁)` satisfies `IsAGMSeq` for all `α γ h : ℝ`. -/
theorem isAGMSeq_agmX_agmY (α γ h : ℝ) (g : H → H) (x₁ : H) :
    IsAGMSeq α γ h g (agmX α γ h g x₁) (agmY α γ h g x₁) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩ <;> · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl
/-- At `k = 1`, the primal iterate satisfies `agmX α γ h g x₁ 2 = x₁ - h ^ 2 • g x₁`. -/
theorem agmX_two (α γ h : ℝ) (g : H → H) (x₁ : H) : agmX α γ h g x₁ 2 = x₁ - h ^ 2 • g x₁ := by
  rw [agmX_def, show (2 : ℕ) = 0 + 2 from rfl, agmState_def, agmState_one]; dsimp only; module
/-- For `h ≠ 0`, `y_1 = x₁ - (γ * h ^ 2) • g x₁` realizes initial velocity `v_1 = -h • g x₁`. -/
theorem agmVelocity_agmX_one (α γ : ℝ) {h : ℝ} (hh : h ≠ 0) (g : H → H) (x₁ : H) :
    agmVelocity h (agmX α γ h g x₁) 1 = -h • g x₁ := by
  rw [agmVelocity_def, agmX_two, agmX_one, sub_sub_cancel_left, smul_neg, sq, mul_smul,
    inv_smul_smul₀ hh, neg_smul]

/-- Second-order discrete velocity-gradient recurrence for `(AGM)`: for `0 < α`, `h ≠ 0`, and
`k ≥ 1`,
`(v_{k + 1} - v_k) + h • (g(x_{k + 1}) - g(x_k))`
`  = -(α / (k + 1)) • v_{k + 1} - (γ + α / (k + 1)) • (h • g(x_{k + 1}))`. -/
theorem agm_velocity_recurrence {α γ h : ℝ} {g : H → H} {x y : ℕ → H}
    (hα : 0 < α) (hh : h ≠ 0) (hagm : IsAGMSeq α γ h g x y) {k : ℕ} (hk : 1 ≤ k) :
    (agmVelocity h x (k + 1) - agmVelocity h x k) + h • (g (x (k + 1)) - g (x k)) =
      -(α / ((k : ℝ) + 1)) • agmVelocity h x (k + 1) -
        (γ + α / ((k : ℝ) + 1)) • (h • g (x (k + 1))) := by
  rcases isAGMSeq_iff.mp hagm with ⟨hy, hx⟩
  have hx2 := hx (k + 1) (by omega)
  push_cast at hx2
  rw [hy (k + 1) (by omega), hy k hk] at hx2
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hkα_ne : (k : ℝ) + 1 + α ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hv1 : x (k + 2) - x (k + 1) = h • agmVelocity h x (k + 1) := by
    rw [agmVelocity_def, smul_inv_smul₀ hh]
  have hv0 : x (k + 1) - x k = h • agmVelocity h x k := by
    rw [agmVelocity_def, smul_inv_smul₀ hh]
  have hrel : (((k : ℝ) + 1 + α) * h) • agmVelocity h x (k + 1) =
      (((k : ℝ) + 1) * h) • agmVelocity h x k -
        (((k : ℝ) + 1) * h ^ 2) • (g (x (k + 1)) - g (x k)) -
        ((((k : ℝ) + 1) * γ + α) * h ^ 2) • g (x (k + 1)) := by
    have hmul := congr_arg (fun z : H ↦ ((k : ℝ) + 1 + α) • (z - x (k + 1))) hx2
    rw [show ((k : ℝ) + 1 + α) • (x (k + 2) - x (k + 1)) =
      (((k : ℝ) + 1 + α) * h) • agmVelocity h x (k + 1) by rw [hv1, mul_smul]] at hmul
    refine hmul.trans ?_
    have hq1 : ((k : ℝ) + 1 + α) * (((k : ℝ) + 1) / ((k : ℝ) + 1 + α)) = (k : ℝ) + 1 :=
      mul_div_cancel₀ _ hkα_ne
    rw [show x (k + 1) - h ^ 2 • g (x (k + 1)) - (x k - h ^ 2 • g (x k)) =
          (x (k + 1) - x k) - h ^ 2 • (g (x (k + 1)) - g (x k)) by module, hv0,
      show x (k + 1) - h ^ 2 • g (x (k + 1)) - x (k + 1) = -(h ^ 2 • g (x (k + 1))) by module]
    simp only [smul_sub, smul_add, smul_neg, smul_smul, ← mul_assoc]
    rw [hq1]; module
  have hscale := congr_arg (fun z : H ↦ (((k : ℝ) + 1) * h)⁻¹ • z) hrel
  have hc0 : (((k : ℝ) + 1) * h)⁻¹ * (((k : ℝ) + 1 + α) * h) = 1 + α / ((k : ℝ) + 1) := by
    field_simp
  have hc1 : (((k : ℝ) + 1) * h)⁻¹ * (((k : ℝ) + 1) * h) = 1 := by field_simp
  have hc2 : (((k : ℝ) + 1) * h)⁻¹ * (((k : ℝ) + 1) * h ^ 2) = h := by field_simp
  have hc3 : (((k : ℝ) + 1) * h)⁻¹ * ((((k : ℝ) + 1) * γ + α) * h ^ 2) =
      (γ + α / ((k : ℝ) + 1)) * h := by field_simp
  simp only [smul_sub, smul_smul, hc0, hc1, hc2, hc3, one_smul] at hscale
  calc (agmVelocity h x (k + 1) - agmVelocity h x k) + h • (g (x (k + 1)) - g (x k))
      = (1 + α / ((k : ℝ) + 1)) • agmVelocity h x (k + 1) -
          (α / ((k : ℝ) + 1)) • agmVelocity h x (k + 1) - agmVelocity h x k +
          h • (g (x (k + 1)) - g (x k)) := by module
    _ = -(α / ((k : ℝ) + 1)) • agmVelocity h x (k + 1) -
          (γ + α / ((k : ℝ) + 1)) • (h • g (x (k + 1))) := by
        rw [hscale, mul_smul]; module

end Iterates

/-! ### Discrete Lyapunov energy `E_k`, suboptimality bounds, one-step difference, and
strict-inequality counterexample -/

section Lyapunov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Combined velocity-gradient vector `φ_k = v_k + h • ∇f(x_k)` in the discrete `(AGM)` Lyapunov
functional. -/
def agmPhi (h : ℝ) (f : H → ℝ) (x : ℕ → H) (k : ℕ) : H :=
  agmVelocity h x k + h • gradient f (x k)
/-- Defining formula for `Papers.arxiv_2506_21730.agmPhi`. -/
theorem agmPhi_def (h : ℝ) (f : H → ℝ) (x : ℕ → H) (k : ℕ) :
    agmPhi h f x k = agmVelocity h x k + h • gradient f (x k) := by rfl
@[simp, grind =] theorem agmPhi_zero_step (f : H → ℝ) (x : ℕ → H) (k : ℕ) :
    agmPhi 0 f x k = 0 := by simp [agmPhi_def]

/-- Gradient-penalized suboptimality `ψ_k = f(x_k) - f^* - (h^2 / 2) ‖∇f(x_k)‖^2`. -/
def agmPsi (h fStar : ℝ) (f : H → ℝ) (x : ℕ → H) (k : ℕ) : ℝ :=
  f (x k) - fStar - h ^ 2 / 2 * ‖gradient f (x k)‖ ^ 2
/-- Defining formula for `Papers.arxiv_2506_21730.agmPsi`. -/
theorem agmPsi_def (h fStar : ℝ) (f : H → ℝ) (x : ℕ → H) (k : ℕ) :
    agmPsi h fStar f x k = f (x k) - fStar - h ^ 2 / 2 * ‖gradient f (x k)‖ ^ 2 := by rfl
@[simp, grind =] theorem agmPsi_zero_step (fStar : ℝ) (f : H → ℝ) (x : ℕ → H) (k : ℕ) :
    agmPsi 0 fStar f x k = f (x k) - fStar := by simp [agmPsi_def]

/-- Discrete Lyapunov energy sequence
`E_k = (1 / 2) ‖φ_k‖^2 + γ * ((1 - ω) * ψ_k + ω * (f(y_{k + 1}) - f^*))` for `(AGM)`. -/
def agmEnergy (γ ω h fStar : ℝ) (f : H → ℝ) (x y : ℕ → H) (k : ℕ) : ℝ :=
  1 / 2 * ‖agmPhi h f x k‖ ^ 2 +
    γ * ((1 - ω) * agmPsi h fStar f x k + ω * (f (y (k + 1)) - fStar))
/-- Defining formula for `Papers.arxiv_2506_21730.agmEnergy`. -/
theorem agmEnergy_def (γ ω h fStar : ℝ) (f : H → ℝ) (x y : ℕ → H) (k : ℕ) :
    agmEnergy γ ω h fStar f x y k =
      1 / 2 * ‖agmPhi h f x k‖ ^ 2 +
        γ * ((1 - ω) * agmPsi h fStar f x k + ω * (f (y (k + 1)) - fStar)) := by rfl
@[simp, grind =] theorem agmEnergy_zero_omega (γ h fStar : ℝ) (f : H → ℝ) (x y : ℕ → H) (k : ℕ) :
    agmEnergy γ 0 h fStar f x y k =
      1 / 2 * ‖agmPhi h f x k‖ ^ 2 + γ * agmPsi h fStar f x k := by simp [agmEnergy_def]
@[simp, grind =] theorem agmEnergy_one_omega (γ h fStar : ℝ) (f : H → ℝ) (x y : ℕ → H) (k : ℕ) :
    agmEnergy γ 1 h fStar f x y k =
      1 / 2 * ‖agmPhi h f x k‖ ^ 2 + γ * (f (y (k + 1)) - fStar) := by simp [agmEnergy_def]
@[simp, grind =] theorem agmEnergy_zero_gamma (ω h fStar : ℝ) (f : H → ℝ) (x y : ℕ → H) (k : ℕ) :
    agmEnergy 0 ω h fStar f x y k = 1 / 2 * ‖agmPhi h f x k‖ ^ 2 := by simp [agmEnergy_def]

private lemma mul_sq_le_one_of_le_one_div_sqrt {L h : ℝ} (hL : 0 < L) (hh0 : 0 ≤ h)
    (hhL : h ≤ 1 / Real.sqrt L) : L * h ^ 2 ≤ 1 := by
  have hsq : h ^ 2 ≤ (1 / Real.sqrt L) ^ 2 := pow_le_pow_left₀ hh0 hhL 2
  rw [div_pow, one_pow, Real.sq_sqrt hL.le] at hsq
  simpa [mul_inv_cancel₀ hL.ne'] using mul_le_mul_of_nonneg_left hsq hL.le

private lemma apply_y_succ_le_exact {L α γ h : ℝ} {f : H → ℝ} {x y : ℕ → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hagm : IsAGMSeq α γ h (gradient f) x y) {k : ℕ} (hk : 1 ≤ k) :
    f (y (k + 1)) ≤ f (x k) - h ^ 2 * (1 - L * h ^ 2 / 2) * ‖gradient f (x k)‖ ^ 2 := by
  have hdesc := hsmooth.apply_le_add_inner_add_div_norm_sq (x k) (y (k + 1))
  have hdiff : y (k + 1) - x k = -(h ^ 2 • gradient f (x k)) := by
    rw [(isAGMSeq_iff.mp hagm).1 k hk]; abel
  rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_of_nonneg (sq_nonneg h), mul_pow] at hdesc
  linarith [hdesc]

/-- For an `L`-smooth function (`0 < L`) and `0 ≤ h ≤ 1 / √L`, the gradient step
`y_{k + 1} = x_k - h^2 • ∇f(x_k)` in `(AGM)` satisfies
`f(y_{k + 1}) ≤ f(x_k) - (h^2 / 2) ‖∇f(x_k)‖^2` for all `k ≥ 1`. -/
theorem apply_agm_y_succ_le {L α γ h : ℝ} {f : H → ℝ} {x y : ℕ → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hh0 : 0 ≤ h) (hhL : h ≤ 1 / Real.sqrt L)
    (hagm : IsAGMSeq α γ h (gradient f) x y) {k : ℕ} (hk : 1 ≤ k) :
    f (y (k + 1)) ≤ f (x k) - h ^ 2 / 2 * ‖gradient f (x k)‖ ^ 2 := by
  have hLh := mul_sq_le_one_of_le_one_div_sqrt hL hh0 hhL
  have hex := apply_y_succ_le_exact hsmooth hagm hk
  have hm := mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ 1 - L * h ^ 2 / 2)
    (by positivity : 0 ≤ h ^ 2 * ‖gradient f (x k)‖ ^ 2)
  linarith [show (1 - L * h ^ 2 / 2) * (h ^ 2 * ‖gradient f (x k)‖ ^ 2) =
    h ^ 2 * (1 - L * h ^ 2 / 2) * ‖gradient f (x k)‖ ^ 2 by ring]

/-- Under `L`-smoothness (`0 < L`) and `0 ≤ h ≤ 1 / √L`, the `(AGM)` iterate gap satisfies
`f(y_{k + 1}) - f^* ≤ ψ_k` for all `k ≥ 1`. -/
theorem sub_le_agmPsi {L α γ h fStar : ℝ} {f : H → ℝ} {x y : ℕ → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hh0 : 0 ≤ h) (hhL : h ≤ 1 / Real.sqrt L)
    (hagm : IsAGMSeq α γ h (gradient f) x y) {k : ℕ} (hk : 1 ≤ k) :
    f (y (k + 1)) - fStar ≤ agmPsi h fStar f x k := by
  rw [agmPsi_def]; linarith [apply_agm_y_succ_le hsmooth hL hh0 hhL hagm hk]

/-- Under `L`-smoothness (`0 < L`), `0 ≤ h ≤ 1 / √L`, `0 < γ`, and `ω ≤ 1`, the `(AGM)`
objective gap satisfies `f(y_{k + 1}) - f^* ≤ E_k / γ` for all `k ≥ 1`. -/
theorem sub_le_agmEnergy_div {L α γ ω h fStar : ℝ} {f : H → ℝ} {x y : ℕ → H}
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f)) (hL : 0 < L)
    (hγ : 0 < γ) (hω1 : ω ≤ 1) (hh0 : 0 ≤ h) (hhL : h ≤ 1 / Real.sqrt L)
    (hagm : IsAGMSeq α γ h (gradient f) x y) {k : ℕ} (hk : 1 ≤ k) :
    f (y (k + 1)) - fStar ≤ agmEnergy γ ω h fStar f x y k / γ := by
  rw [le_div_iff₀ hγ, agmEnergy_def]
  have hpsi := sub_le_agmPsi (fStar := fStar) hsmooth hL hh0 hhL hagm hk
  have hm := mul_le_mul_of_nonneg_left hpsi (sub_nonneg.2 hω1)
  have hcomb : f (y (k + 1)) - fStar ≤
      (1 - ω) * agmPsi h fStar f x k + ω * (f (y (k + 1)) - fStar) := by linarith
  have hmγ := mul_le_mul_of_nonneg_left hcomb hγ.le
  linarith [(by positivity : 0 ≤ 1 / 2 * ‖agmPhi h f x k‖ ^ 2)]

/-- One-step difference identity for the combined velocity-gradient vector `φ_k = v_k + h • ∇f(x_k)`
along an `(AGM)` trajectory: for `0 < α`, `h ≠ 0`, and `k ≥ 1`,
`φ_{k + 1} - φ_k = -(α / (k + 1)) • φ_{k + 1} - (γ * h) • ∇f(x_{k + 1})`. -/
theorem agmPhi_sub_eq {α γ h : ℝ} {f : H → ℝ} {x y : ℕ → H}
    (hα : 0 < α) (hh : h ≠ 0) (hagm : IsAGMSeq α γ h (gradient f) x y) {k : ℕ} (hk : 1 ≤ k) :
    agmPhi h f x (k + 1) - agmPhi h f x k =
      -(α / ((k : ℝ) + 1)) • agmPhi h f x (k + 1) - (γ * h) • gradient f (x (k + 1)) := by
  have hrec := agm_velocity_recurrence hα hh hagm hk
  have hlhs : agmPhi h f x (k + 1) - agmPhi h f x k =
      (agmVelocity h x (k + 1) - agmVelocity h x k) +
        h • (gradient f (x (k + 1)) - gradient f (x k)) := by
    rw [agmPhi_def, agmPhi_def, smul_sub]; abel
  rw [hlhs, hrec, agmPhi_def]
  simp only [smul_add, neg_smul, smul_smul]
  module

private lemma half_norm_agmPhi_succ_sub {α γ h : ℝ} {f : H → ℝ} {x y : ℕ → H}
    (hα : 0 < α) (hh : h ≠ 0) (hagm : IsAGMSeq α γ h (gradient f) x y) {k : ℕ} (hk : 1 ≤ k) :
    1 / 2 * ‖agmPhi h f x (k + 1)‖ ^ 2 - 1 / 2 * ‖agmPhi h f x k‖ ^ 2 =
      -(α / ((k : ℝ) + 1)) * (1 + (α / 2) / ((k : ℝ) + 1)) * ‖agmPhi h f x (k + 1)‖ ^ 2 -
        γ * h * (((k : ℝ) + α + 1) / ((k : ℝ) + 1)) *
          ⟪gradient f (x (k + 1)), agmVelocity h x (k + 1)⟫ -
        γ * h ^ 2 * (1 + γ / 2 + α / ((k : ℝ) + 1)) * ‖gradient f (x (k + 1))‖ ^ 2 := by
  set φ1 := agmPhi h f x (k + 1)
  set φ0 := agmPhi h f x k
  set g1 := gradient f (x (k + 1))
  set v1 := agmVelocity h x (k + 1)
  set a := α / ((k : ℝ) + 1)
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have ha1 : 1 + a = ((k : ℝ) + α + 1) / ((k : ℝ) + 1) := by dsimp only [a]; field_simp; ring
  have ha2 : (α / 2) / ((k : ℝ) + 1) = a / 2 := by dsimp only [a]; ring
  have hdiff : φ1 - φ0 = -(a • φ1 + (γ * h) • g1) := by
    change agmPhi h f x (k + 1) - agmPhi h f x k =
      -(a • agmPhi h f x (k + 1) + (γ * h) • gradient f (x (k + 1)))
    rw [agmPhi_sub_eq hα hh hagm hk]; module
  have hexp0 := norm_sub_sq_real φ1 (φ1 - φ0)
  rw [sub_sub_cancel] at hexp0
  have hin1 : ⟪φ1, g1⟫ = ⟪g1, v1⟫ + h * ‖g1‖ ^ 2 := by
    dsimp only [φ1, v1, g1]
    rw [agmPhi_def, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      real_inner_comm v1 g1]
  have hin_diff : ⟪φ1, φ1 - φ0⟫ = -a * ‖φ1‖ ^ 2 - γ * h * ⟪g1, v1⟫ - γ * h ^ 2 * ‖g1‖ ^ 2 := by
    rw [hdiff, inner_neg_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hin1]; ring
  have hnorm_diff : ‖φ1 - φ0‖ ^ 2 =
      a ^ 2 * ‖φ1‖ ^ 2 + 2 * a * γ * h * ⟪g1, v1⟫ +
        (2 * a * γ + γ ^ 2) * h ^ 2 * ‖g1‖ ^ 2 := by
    rw [hdiff, norm_neg, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, hin1]; ring
  rw [hexp0, hin_diff, hnorm_diff, ← ha1, ha2]; ring

/-- **One-step Lyapunov energy difference inequality for `(AGM)`.** For a convex `L`-smooth
objective `f : H → ℝ` (`0 < L`) and `(AGM)` iterates with `0 < α`, `0 ≤ γ`, `0 < h ≤ 1 / √L`, and
`0 ≤ ω ≤ 1`, the energy difference `E_{k + 1} - E_k` (`k ≥ 1`) is bounded above by
`-(α / (k + 1)) (1 + (α / 2) / (k + 1)) ‖v_{k + 1} + h • ∇f(x_{k + 1})‖^2`
`  - γ h^2 (1 - γ / 2) ‖∇f(x_{k + 1})‖^2 + ω γ (f(x_{k + 1}) - f(y_{k + 1}))`
`  - ω γ h ((k + α + 1) / (k + 1)) ⟪∇f(x_{k + 1}), v_{k + 1}⟫`
`  - ω γ h^2 (1 + γ + α / (k + 1) - L h^2 / 2) ‖∇f(x_{k + 1})‖^2`. -/
theorem agmEnergy_succ_sub_le {L α γ ω h fStar : ℝ} {f : H → ℝ} {x y : ℕ → H}
    (hf_conv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hL : 0 < L) (hα : 0 < α) (hγ : 0 ≤ γ) (hh0 : 0 < h) (hhL : h ≤ 1 / Real.sqrt L)
    (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1) (hagm : IsAGMSeq α γ h (gradient f) x y) {k : ℕ} (hk : 1 ≤ k) :
    agmEnergy γ ω h fStar f x y (k + 1) - agmEnergy γ ω h fStar f x y k ≤
      -(α / ((k : ℝ) + 1)) * (1 + (α / 2) / ((k : ℝ) + 1)) *
          ‖agmVelocity h x (k + 1) + h • gradient f (x (k + 1))‖ ^ 2 -
        γ * h ^ 2 * (1 - γ / 2) * ‖gradient f (x (k + 1))‖ ^ 2 +
        ω * γ * (f (x (k + 1)) - f (y (k + 1))) -
        ω * γ * h * (((k : ℝ) + α + 1) / ((k : ℝ) + 1)) *
          ⟪gradient f (x (k + 1)), agmVelocity h x (k + 1)⟫ -
        ω * γ * h ^ 2 * (1 + γ + α / ((k : ℝ) + 1) - L * h ^ 2 / 2) *
          ‖gradient f (x (k + 1))‖ ^ 2 := by
  have hh_ne : h ≠ 0 := hh0.ne'
  have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
  have hphi_diff := half_norm_agmPhi_succ_sub hα hh_ne hagm hk
  have hbreg := TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman hL hf_conv hsmooth.hasFDerivAt
    hsmooth.apply_le_add_inner_add_div_norm_sq (x (k + 1)) (x k)
  have hxk_sub : x k - x (k + 1) = -(h • agmVelocity h x k) := by
    rw [agmVelocity_def, smul_inv_smul₀ hh_ne]; abel
  rw [hxk_sub, inner_neg_right, real_inner_smul_right,
    norm_sub_rev (gradient f (x k)) (gradient f (x (k + 1)))] at hbreg
  have hLh := mul_sq_le_one_of_le_one_div_sqrt hL hh0.le hhL
  have hh2_le : h ^ 2 / 2 ≤ 1 / (2 * L) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hfx_diff : f (x (k + 1)) - f (x k) ≤
      h * ⟪gradient f (x (k + 1)), agmVelocity h x k⟫ -
        h ^ 2 / 2 * ‖gradient f (x (k + 1)) - gradient f (x k)‖ ^ 2 := by
    linarith [mul_le_mul_of_nonneg_right hh2_le
      (sq_nonneg ‖gradient f (x (k + 1)) - gradient f (x k)‖)]
  have hvk_eq : agmVelocity h x k =
      (1 + α / ((k : ℝ) + 1)) • agmVelocity h x (k + 1) +
        h • (gradient f (x (k + 1)) - gradient f (x k)) +
        ((γ + α / ((k : ℝ) + 1)) * h) • gradient f (x (k + 1)) := by
    have hrec := agm_velocity_recurrence hα hh_ne hagm hk
    calc agmVelocity h x k
        = agmVelocity h x (k + 1) -
            ((agmVelocity h x (k + 1) - agmVelocity h x k) +
              h • (gradient f (x (k + 1)) - gradient f (x k))) +
            h • (gradient f (x (k + 1)) - gradient f (x k)) := by abel
      _ = _ := by rw [hrec, mul_smul]; module
  have hgsub_id : 2 * ⟪gradient f (x (k + 1)), gradient f (x (k + 1)) - gradient f (x k)⟫ -
      ‖gradient f (x (k + 1)) - gradient f (x k)‖ ^ 2 =
      ‖gradient f (x (k + 1))‖ ^ 2 - ‖gradient f (x k)‖ ^ 2 := by
    have hns := norm_sub_sq_real (gradient f (x (k + 1)))
      (gradient f (x (k + 1)) - gradient f (x k))
    rw [sub_sub_cancel] at hns; linarith
  have ha1 : 1 + α / ((k : ℝ) + 1) = ((k : ℝ) + α + 1) / ((k : ℝ) + 1) := by field_simp; ring
  have hpsi_diff : agmPsi h fStar f x (k + 1) - agmPsi h fStar f x k ≤
      (((k : ℝ) + α + 1) / ((k : ℝ) + 1)) * h *
          ⟪gradient f (x (k + 1)), agmVelocity h x (k + 1)⟫ +
        (γ + α / ((k : ℝ) + 1)) * h ^ 2 * ‖gradient f (x (k + 1))‖ ^ 2 := by
    rw [agmPsi_def, agmPsi_def]
    rw [hvk_eq, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, ha1] at hfx_diff
    have hquad : h * (h * ⟪gradient f (x (k + 1)), gradient f (x (k + 1)) - gradient f (x k)⟫) -
        h ^ 2 / 2 * ‖gradient f (x (k + 1)) - gradient f (x k)‖ ^ 2 =
        h ^ 2 / 2 * ‖gradient f (x (k + 1))‖ ^ 2 - h ^ 2 / 2 * ‖gradient f (x k)‖ ^ 2 := by
      calc h * (h * ⟪gradient f (x (k + 1)), gradient f (x (k + 1)) - gradient f (x k)⟫) -
            h ^ 2 / 2 * ‖gradient f (x (k + 1)) - gradient f (x k)‖ ^ 2
          = h ^ 2 / 2 * (2 * ⟪gradient f (x (k + 1)), gradient f (x (k + 1)) - gradient f (x k)⟫ -
              ‖gradient f (x (k + 1)) - gradient f (x k)‖ ^ 2) := by ring
        _ = _ := by rw [hgsub_id]; ring
    linarith
  have hfy_diff : f (y (k + 2)) - f (y (k + 1)) ≤
      f (x (k + 1)) - f (y (k + 1)) -
        h ^ 2 * (1 - L * h ^ 2 / 2) * ‖gradient f (x (k + 1))‖ ^ 2 := by
    linarith [apply_y_succ_le_exact hsmooth hagm (k := k + 1) (by omega)]
  have hm1 := mul_le_mul_of_nonneg_left hpsi_diff (mul_nonneg (sub_nonneg.2 hω1) hγ)
  have hm2 := mul_le_mul_of_nonneg_left hfy_diff (mul_nonneg hω0 hγ)
  have hEdiff : agmEnergy γ ω h fStar f x y (k + 1) - agmEnergy γ ω h fStar f x y k =
      (1 / 2 * ‖agmPhi h f x (k + 1)‖ ^ 2 - 1 / 2 * ‖agmPhi h f x k‖ ^ 2) +
        (1 - ω) * γ * (agmPsi h fStar f x (k + 1) - agmPsi h fStar f x k) +
        ω * γ * (f (y (k + 2)) - f (y (k + 1))) := by rw [agmEnergy_def, agmEnergy_def]; ring
  rw [hEdiff, hphi_diff, agmPhi_def]
  linarith

private lemma gradient_half_sq_real (z : ℝ) : gradient (fun t : ℝ ↦ 1 / 2 * t ^ 2) z = z := by
  have hfd := (TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ)).hasFDerivAt z
  have hgrad : HasGradientAt (fun t : ℝ ↦ 1 / 2 * t ^ 2) z z := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfun : (fun t : ℝ ↦ 1 / 2 * t ^ 2) = fun t : ℝ ↦ ‖t‖ ^ 2 / 2 := by ext t; simp; ring
    have hd : InnerProductSpace.toDual ℝ ℝ z = innerSL ℝ (id z) := by ext; simp
    rwa [hfun, hd]
  exact hgrad.gradient

/-- **Counterexample to equality in the one-step Lyapunov difference formula.** On `H = ℝ` with
the smooth convex `1`-smooth quadratic `f(z) = (1 / 2) z^2` (`f^* = 0`) and `(AGM)` parameters
`α = 1`, `γ = 1`, `h = 1 / 2 ≤ 1 / √1`, `ω = 0`, and `x_1 = 1`, all standing and local hypotheses
of the one-step Lyapunov bound hold at `k = 1`, yet `E_2 - E_1 = -17 / 128` is strictly less than
(and hence unequal to) the right-hand side `-14 / 128`. -/
theorem erratum_agmEnergy_succ_sub_ne :
    let f : ℝ → ℝ := fun z ↦ 1 / 2 * z ^ 2
    let x := agmX 1 1 (1 / 2) (gradient f) 1
    let y := agmY 1 1 (1 / 2) (gradient f) 1
    let rhs :=
      -(1 / ((1 : ℝ) + 1)) * (1 + ((1 : ℝ) / 2) / ((1 : ℝ) + 1)) *
          ‖agmVelocity (1 / 2) x 2 + (1 / 2 : ℝ) • gradient f (x 2)‖ ^ 2 -
        1 * (1 / 2 : ℝ) ^ 2 * (1 - 1 / 2) * ‖gradient f (x 2)‖ ^ 2 +
        0 * 1 * (f (x 2) - f (y 2)) -
        0 * 1 * (1 / 2) * (((1 : ℝ) + 1 + 1) / ((1 : ℝ) + 1)) *
          ⟪gradient f (x 2), agmVelocity (1 / 2) x 2⟫ -
        0 * 1 * (1 / 2 : ℝ) ^ 2 * (1 + 1 + 1 / ((1 : ℝ) + 1) - 1 * (1 / 2 : ℝ) ^ 2 / 2) *
          ‖gradient f (x 2)‖ ^ 2
    ContDiff ℝ ⊤ f ∧ IsLeast (range f) 0 ∧
      ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f (gradient f) ∧
      IsAGMSeq 1 1 (1 / 2) (gradient f) x y ∧
      agmEnergy 1 0 (1 / 2) 0 f x y 2 - agmEnergy 1 0 (1 / 2) 0 f x y 1 < rhs ∧
      agmEnergy 1 0 (1 / 2) 0 f x y 2 - agmEnergy 1 0 (1 / 2) 0 f x y 1 ≠ rhs := by
  intro f x y rhs
  have hsmooth_inf : ContDiff ℝ ⊤ f := contDiff_const.mul (contDiff_id.pow 2)
  have hleast : IsLeast (range f) 0 :=
    ⟨⟨0, by simp [f]⟩, by rintro _ ⟨z, rfl⟩; dsimp only [f]; positivity⟩
  have hfeq : f = fun z : ℝ ↦ (1 : ℝ) / 2 * ‖z‖ ^ 2 := by ext z; simp [f]
  have hgeq : gradient f = id := funext gradient_half_sq_real
  have hsc : StrongConvexOn univ 1 f := hfeq ▸ TauCeti.strongConvexOn_half_mul_norm_sq 1
  have hconv : ConvexOn ℝ univ f := (hsc.strictConvexOn zero_lt_one).convexOn
  have hsmooth : TauCeti.HasLipschitzGrad 1 f (gradient f) := by
    rw [hgeq]; convert TauCeti.hasLipschitzGrad_half_norm_sq (E := ℝ) using 1; ext z; simp [f]; ring
  have hagm : IsAGMSeq 1 1 (1 / 2) (gradient f) x y :=
    isAGMSeq_agmX_agmY 1 1 (1 / 2) (gradient f) 1
  have hx1 : x 1 = 1 := rfl
  have hx2 : x 2 = 3 / 4 := by dsimp only [x]; rw [agmX_two, hgeq]; norm_num
  have hx3 : x 3 = 7 / 16 := by
    dsimp only [x]
    rw [agmX_def, show (3 : ℕ) = 1 + 2 from rfl, agmState_def,
      show (1 + 1 : ℕ) = 0 + 2 from rfl, agmState_def, agmState_one, hgeq]; norm_num
  have hv1 : agmVelocity (1 / 2) x 1 = -1 / 2 := by rw [agmVelocity_def, hx2, hx1]; norm_num
  have hv2 : agmVelocity (1 / 2) x 2 = -5 / 8 := by rw [agmVelocity_def, hx3, hx2]; norm_num
  have hE1 : agmEnergy 1 0 (1 / 2) 0 f x y 1 = 3 / 8 := by
    rw [agmEnergy_zero_omega, agmPhi_def, agmPsi_def, hv1, hx1, hgeq]; simp [f]; norm_num
  have hE2 : agmEnergy 1 0 (1 / 2) 0 f x y 2 = 31 / 128 := by
    rw [agmEnergy_zero_omega, agmPhi_def, agmPsi_def, hv2, hx2, hgeq]; simp [f]; norm_num
  have hrhs : rhs = -14 / 128 := by dsimp only [rhs]; rw [hv2, hx2, hgeq]; simp [f]; norm_num
  have hlt : agmEnergy 1 0 (1 / 2) 0 f x y 2 - agmEnergy 1 0 (1 / 2) 0 f x y 1 < rhs := by
    rw [hE1, hE2, hrhs]; norm_num
  exact ⟨hsmooth_inf, hleast, hconv, hsmooth, hagm, hlt, hlt.ne⟩

end Lyapunov

end Papers.arxiv_2506_21730

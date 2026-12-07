module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Juan Carlos Cortés, "On the
   dual valued generalized hypergeometric function and its special cases", arXiv:2507.19501
   (v1), https://arxiv.org/abs/2507.19501. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_19501.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Calculus of Dual-Valued Functions

This module formalizes Section 3 (`The calculus of dual valued functions`) of Dwivedi and Cortés,
*On the dual valued generalized hypergeometric function and its special cases*
(`arXiv:2507.19501v1`), over Mathlib's `DualNumber ℝ` (`ℝ[ε]`).

## Main declarations

* `Papers.«arxiv-2507.19501».dualDeriv`: dual derivative
  `\frac{d}{d\widehat{x}} F(\widehat{x}) = \frac{\partial}{\partial x_1} F(x_1 + \varepsilon x_2)`.
* `Papers.«arxiv-2507.19501».IsDualDiffAt`: local dual-differentiability predicate for dual-valued
  functions `DualNumber ℝ → DualNumber ℝ`.
* `Papers.«arxiv-2507.19501».iteratedDualDeriv`: `r`-th iterated dual derivative.
* `Papers.«arxiv-2507.19501».dualThetaOp`: dual Euler differential operator
  `\widehat{\theta} = \widehat{x} \frac{d}{d\widehat{x}}`.
* `Papers.«arxiv-2507.19501».dualDeriv_pow`: dual derivative of `x ^ k` (Example 3.1).
* `Papers.«arxiv-2507.19501».dualDeriv_linear_add`, `Papers.«arxiv-2507.19501».dualDeriv_mul`,
  `Papers.«arxiv-2507.19501».dualDeriv_div`, `Papers.«arxiv-2507.19501».dualDeriv_comp_dualLift`:
  algebraic differentiation rules (Theorem 3.1).
* `Papers.«arxiv-2507.19501».IsDualAntiderivOn`: dual antiderivative predicate on subsets of
  `DualNumber ℝ`, with elementary antiderivative formulas, linearity, and integration by parts.

## Source correspondence

* Section 3 (`The calculus of dual valued functions`, `arXiv:2507.19501v1`):
  - Eqs. (3.1)–(3.2): `dualDeriv`, `IsDualDiffAt`, `isDualDiffAt_dualLift`, `dualDeriv_dualLift`,
    `iteratedDualDeriv`, `dualThetaOp`.
  - Example 3.1: `dualDeriv_pow`, `dualDeriv_pow_of_pos`.
  - Elementary dual derivatives: `dualDeriv_dualExp`, `dualDeriv_dualLift_sin`,
    `dualDeriv_dualLift_cos`, `dualDeriv_dualLift_tan`, `dualDeriv_dualLift_cot`,
    `dualDeriv_dualLift_sec`, `dualDeriv_dualLift_csc`, `dualDeriv_dualLog`.
  - Theorem 3.1 (Eq. (3.3)): `dualDeriv_linear_add`, `dualDeriv_linear_sub`,
    `dualDeriv_mul`, `dualDeriv_div`, `dualDeriv_comp_dualLift`, `dualDeriv_dualLift_comp`.
  - Dual antiderivatives: `IsDualAntiderivOn`, `isDualAntiderivOn_pow`,
    `isDualAntiderivOn_dualExp`, `isDualAntiderivOn_sin`, `isDualAntiderivOn_cos`,
    `isDualAntiderivOn_tan`, `isDualAntiderivOn_cot`, `isDualAntiderivOn_sec`,
    `isDualAntiderivOn_csc`, `isDualAntiderivOn_linear_add`, `isDualAntiderivOn_linear_sub`,
    `isDualAntiderivOn_mul_by_parts`.
-/

public section

namespace Papers.arxiv_2507_19501

open Real TrivSqZeroExt
open scoped DualNumber Topology

/-! ### 1. Dual Derivative, Dual-Differentiability, and Euler Operator -/

/-- Dual derivative
`\frac{d}{d\widehat{x}} F(\widehat{x}) = \frac{\partial}{\partial x_1} F(x_1 + \varepsilon x_2)`
of a dual-valued function `F : DualNumber ℝ → DualNumber ℝ` at `x = inl x.fst + inr x.snd`. -/
@[expose] noncomputable def dualDeriv (F : DualNumber ℝ → DualNumber ℝ) (x : DualNumber ℝ) :
    DualNumber ℝ :=
  inl (deriv (fun t ↦ (F (inl t + inr x.snd)).fst) x.fst) +
    inr (deriv (fun t ↦ (F (inl t + inr x.snd)).snd) x.fst)

theorem dualDeriv_def (F : DualNumber ℝ → DualNumber ℝ) (x : DualNumber ℝ) :
    dualDeriv F x =
      inl (deriv (fun t ↦ (F (inl t + inr x.snd)).fst) x.fst) +
        inr (deriv (fun t ↦ (F (inl t + inr x.snd)).snd) x.fst) :=
  rfl

/-- Real part of `dualDeriv F x`. -/
@[simp]
theorem dualDeriv_fst (F : DualNumber ℝ → DualNumber ℝ) (x : DualNumber ℝ) :
    (dualDeriv F x).fst = deriv (fun t ↦ (F (inl t + inr x.snd)).fst) x.fst := by
  simp [dualDeriv]

/-- Dual part of `dualDeriv F x`. -/
@[simp]
theorem dualDeriv_snd (F : DualNumber ℝ → DualNumber ℝ) (x : DualNumber ℝ) :
    (dualDeriv F x).snd = deriv (fun t ↦ (F (inl t + inr x.snd)).snd) x.fst := by
  simp [dualDeriv]

/-- Local congruence of `dualDeriv` along the real-part fiber `t ↦ inl t + inr x.snd`. -/
theorem dualDeriv_congr_eventuallyEq {F G : DualNumber ℝ → DualNumber ℝ} {x : DualNumber ℝ}
    (h : ∀ᶠ t in 𝓝 x.fst, F (inl t + inr x.snd) = G (inl t + inr x.snd)) :
    dualDeriv F x = dualDeriv G x := by
  have h1 : (fun t ↦ (F (inl t + inr x.snd)).fst) =ᶠ[𝓝 x.fst]
      (fun t ↦ (G (inl t + inr x.snd)).fst) := h.mono fun _ ht ↦ congrArg fst ht
  have h2 : (fun t ↦ (F (inl t + inr x.snd)).snd) =ᶠ[𝓝 x.fst]
      (fun t ↦ (G (inl t + inr x.snd)).snd) := h.mono fun _ ht ↦ congrArg snd ht
  apply TrivSqZeroExt.ext
  · rw [dualDeriv_fst, dualDeriv_fst]
    exact h1.deriv_eq
  · rw [dualDeriv_snd, dualDeriv_snd]
    exact h2.deriv_eq

/-- Pointwise congruence of `dualDeriv`. -/
theorem dualDeriv_congr {F G : DualNumber ℝ → DualNumber ℝ} (h : ∀ y, F y = G y)
    (x : DualNumber ℝ) : dualDeriv F x = dualDeriv G x :=
  dualDeriv_congr_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ h _)

/-- Dual-differentiability of `F : DualNumber ℝ → DualNumber ℝ` at `x`: locally near `x.fst` along
`t ↦ inl t + inr x.snd`, `F` admits a Taylor expansion `inl (u t) + inr (v t + x.snd * deriv u t)`
with `u` twice differentiable at `x.fst` and `v` differentiable at `x.fst`. -/
@[expose] def IsDualDiffAt (F : DualNumber ℝ → DualNumber ℝ) (x : DualNumber ℝ) : Prop :=
  ∃ u v : ℝ → ℝ,
    (∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ u t) ∧
    DifferentiableAt ℝ (deriv u) x.fst ∧
    DifferentiableAt ℝ v x.fst ∧
    ∀ᶠ t in 𝓝 x.fst, F (inl t + inr x.snd) = inl (u t) + inr (v t + x.snd * deriv u t)

theorem isDualDiffAt_iff (F : DualNumber ℝ → DualNumber ℝ) (x : DualNumber ℝ) :
    IsDualDiffAt F x ↔
      ∃ u v : ℝ → ℝ,
        (∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ u t) ∧
        DifferentiableAt ℝ (deriv u) x.fst ∧
        DifferentiableAt ℝ v x.fst ∧
        ∀ᶠ t in 𝓝 x.fst, F (inl t + inr x.snd) = inl (u t) + inr (v t + x.snd * deriv u t) :=
  Iff.rfl

/-- Local congruence of `IsDualDiffAt` along the real-part fiber. -/
theorem isDualDiffAt_congr_eventuallyEq {F G : DualNumber ℝ → DualNumber ℝ} {x : DualNumber ℝ}
    (h : ∀ᶠ t in 𝓝 x.fst, F (inl t + inr x.snd) = G (inl t + inr x.snd)) :
    IsDualDiffAt F x ↔ IsDualDiffAt G x := by
  constructor <;> rintro ⟨u, v, hu, hu', hv, hFG⟩
  · refine ⟨u, v, hu, hu', hv, ?_⟩
    filter_upwards [h, hFG] with t h1 h2
    exact h1.symm.trans h2
  · refine ⟨u, v, hu, hu', hv, ?_⟩
    filter_upwards [h, hFG] with t h1 h2
    exact h1.trans h2

/-- Every twice-differentiable real function `f : ℝ → ℝ` lifts via `dualLift` to a
dual-differentiable function at `x`. -/
theorem isDualDiffAt_dualLift {f : ℝ → ℝ} {x : DualNumber ℝ}
    (hf : ∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ f t)
    (hf' : DifferentiableAt ℝ (deriv f) x.fst) :
    IsDualDiffAt (dualLift f) x := by
  refine ⟨f, fun _ ↦ 0, hf, hf', differentiableAt_const 0, Filter.Eventually.of_forall fun t ↦ ?_⟩
  ext <;> simp [dualLift_def]

/-- First-order Taylor formula for the dual derivative of a lifted function (eq. (3.1)):
`\frac{d}{d\widehat{x}} f(\widehat{x}) = f'(x_1) + \varepsilon x_2 f''(x_1)`. -/
theorem dualDeriv_dualLift {f : ℝ → ℝ} {x : DualNumber ℝ}
    (hf : ∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ f t)
    (hf' : DifferentiableAt ℝ (deriv f) x.fst) :
    dualDeriv (dualLift f) x = inl (deriv f x.fst) + inr (x.snd * deriv (deriv f) x.fst) := by
  have _ := hf
  ext
  · simp [dualLift_def]
  · simp only [dualDeriv_snd, dualLift_snd, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl,
      snd_inr, zero_add]
    exact deriv_const_mul x.snd hf'

/-- Equivalent form `dualDeriv (dualLift f) x = dualLift (deriv f) x`. -/
theorem dualDeriv_dualLift_eq_dualLift_deriv {f : ℝ → ℝ} {x : DualNumber ℝ}
    (hf : ∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ f t)
    (hf' : DifferentiableAt ℝ (deriv f) x.fst) :
    dualDeriv (dualLift f) x = dualLift (deriv f) x :=
  dualDeriv_dualLift hf hf'

/-- Any constant dual function is dual-differentiable everywhere. -/
theorem isDualDiffAt_const (c : DualNumber ℝ) (x : DualNumber ℝ) :
    IsDualDiffAt (fun _ ↦ c) x := by
  refine ⟨fun _ ↦ c.fst, fun _ ↦ c.snd,
    Filter.Eventually.of_forall fun _ ↦ differentiableAt_const _,
    ?_, differentiableAt_const _, Filter.Eventually.of_forall fun t ↦ ?_⟩
  · simp [differentiableAt_const]
  · ext <;> simp

/-- The dual derivative of a constant dual function vanishes. -/
theorem dualDeriv_const (c : DualNumber ℝ) (x : DualNumber ℝ) :
    dualDeriv (fun _ ↦ c) x = 0 := by
  ext <;> simp [dualDeriv]

/-- The identity function on `DualNumber ℝ` is dual-differentiable everywhere. -/
theorem isDualDiffAt_id (x : DualNumber ℝ) : IsDualDiffAt id x := by
  refine (isDualDiffAt_congr_eventuallyEq (G := dualLift id)
    (Filter.Eventually.of_forall fun t ↦ (dualLift_id (inl t + inr x.snd)).symm)).mpr ?_
  exact isDualDiffAt_dualLift (Filter.Eventually.of_forall fun _ ↦ differentiableAt_id)
    (by simp [differentiableAt_const])

/-- The dual derivative of the identity function is `1`. -/
theorem dualDeriv_id (x : DualNumber ℝ) : dualDeriv id x = 1 := by
  ext <;> simp [dualDeriv]

/-- The `r`-th iterated dual derivative `\frac{d^r}{d\widehat{x}^r} F(\widehat{x})`. -/
@[expose] noncomputable def iteratedDualDeriv :
    ℕ → (DualNumber ℝ → DualNumber ℝ) → DualNumber ℝ → DualNumber ℝ
  | 0, F, x => F x
  | r + 1, F, x => dualDeriv (iteratedDualDeriv r F) x

@[simp]
theorem iteratedDualDeriv_zero (F : DualNumber ℝ → DualNumber ℝ) (x : DualNumber ℝ) :
    iteratedDualDeriv 0 F x = F x :=
  rfl

@[simp]
theorem iteratedDualDeriv_succ (r : ℕ) (F : DualNumber ℝ → DualNumber ℝ) (x : DualNumber ℝ) :
    iteratedDualDeriv (r + 1) F x = dualDeriv (iteratedDualDeriv r F) x :=
  rfl

theorem iteratedDualDeriv_one (F : DualNumber ℝ → DualNumber ℝ) (x : DualNumber ℝ) :
    iteratedDualDeriv 1 F x = dualDeriv F x :=
  rfl

/-- Dual Euler differential operator
`\widehat{\theta} F(\widehat{x}) = \widehat{x} \frac{d}{d\widehat{x}} F(\widehat{x})`. -/
@[expose] noncomputable def dualThetaOp (F : DualNumber ℝ → DualNumber ℝ) (x : DualNumber ℝ) :
    DualNumber ℝ :=
  x * dualDeriv F x

theorem dualThetaOp_def (F : DualNumber ℝ → DualNumber ℝ) (x : DualNumber ℝ) :
    dualThetaOp F x = x * dualDeriv F x :=
  rfl

@[simp]
theorem dualThetaOp_fst (F : DualNumber ℝ → DualNumber ℝ) (x : DualNumber ℝ) :
    (dualThetaOp F x).fst = x.fst * (dualDeriv F x).fst :=
  dual_fst_mul x (dualDeriv F x)

@[simp]
theorem dualThetaOp_snd (F : DualNumber ℝ → DualNumber ℝ) (x : DualNumber ℝ) :
    (dualThetaOp F x).snd = x.fst * (dualDeriv F x).snd + x.snd * (dualDeriv F x).fst :=
  dual_snd_mul x (dualDeriv F x)

/-! ### 2. Power Function (Example 3.1) and Elementary Dual Derivatives -/

/-- Every natural-number power `x ↦ x ^ k` is dual-differentiable on `DualNumber ℝ`. -/
theorem isDualDiffAt_pow (k : ℕ) (x : DualNumber ℝ) : IsDualDiffAt (fun y ↦ y ^ k) x := by
  refine ⟨fun t ↦ t ^ k, fun _ ↦ 0,
    Filter.Eventually.of_forall fun t ↦ differentiableAt_id.pow k, ?_,
    differentiableAt_const 0, Filter.Eventually.of_forall fun t ↦ ?_⟩
  · have hderiv : deriv (fun s : ℝ ↦ s ^ k) = fun s : ℝ ↦ (k : ℝ) * s ^ (k - 1) := by
      ext s
      simp
    rw [hderiv]
    exact (differentiableAt_id.pow (k - 1)).const_mul (k : ℝ)
  · ext
    · simp
    · simp only [dual_snd_pow, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr,
        zero_add]
      simp
      ring

/-- Example 3.1:
`\frac{d}{d\widehat{x}} (\widehat{x})^k = k (\widehat{x})^{k - 1}` for `k : ℕ`. -/
theorem dualDeriv_pow (k : ℕ) (x : DualNumber ℝ) :
    dualDeriv (fun y ↦ y ^ k) x = (k : DualNumber ℝ) * x ^ (k - 1) := by
  cases k with
  | zero =>
    simpa using dualDeriv_const 1 x
  | succ k =>
    ext
    · simp [Nat.cast_add_one]
    · simp only [dualDeriv_snd, dual_snd_pow, fst_add, fst_inl, fst_inr, add_zero, snd_add,
        snd_inl, snd_inr, zero_add, Nat.add_sub_cancel, dual_snd_mul, dual_fst_pow]
      have hfst : ((k + 1 : ℕ) : DualNumber ℝ).fst = (k + 1 : ℝ) := by norm_cast
      have hsnd : ((k + 1 : ℕ) : DualNumber ℝ).snd = 0 := by norm_cast
      rw [hfst, hsnd, zero_mul, add_zero]
      have hd1 : HasDerivAt (fun t : ℝ ↦ ((k + 1 : ℕ) : ℝ) * t ^ k)
          (((k + 1 : ℕ) : ℝ) * ((k : ℝ) * x.fst ^ (k - 1))) x.fst := by
        simpa using (hasDerivAt_pow k x.fst).const_mul ((k + 1 : ℕ) : ℝ)
      rw [(hd1.mul_const x.snd).deriv]
      push_cast
      ring

/-- Example 3.1 for positive exponents `k ≥ 1`. -/
theorem dualDeriv_pow_of_pos {k : ℕ} (hk : 1 ≤ k) (x : DualNumber ℝ) :
    dualDeriv (fun y ↦ y ^ k) x = (k : DualNumber ℝ) * x ^ (k - 1) := by
  have _ := hk
  exact dualDeriv_pow k x

private theorem dualLift_congr_eventuallyEq {f g : ℝ → ℝ} {x : DualNumber ℝ}
    (h : f =ᶠ[𝓝 x.fst] g) : dualLift f x = dualLift g x := by
  ext <;> simp [dualLift_def, h.self_of_nhds, h.deriv_eq]

private theorem dualLift_add {g h : ℝ → ℝ} {x : DualNumber ℝ}
    (hg : DifferentiableAt ℝ g x.fst) (hh : DifferentiableAt ℝ h x.fst) :
    dualLift (fun t ↦ g t + h t) x = dualLift g x + dualLift h x := by
  ext
  · simp [dualLift_def]
  · simp only [dualLift_snd, dual_snd_add]
    rw [deriv_fun_add hg hh]
    ring

private theorem dualLift_sub {g h : ℝ → ℝ} {x : DualNumber ℝ}
    (hg : DifferentiableAt ℝ g x.fst) (hh : DifferentiableAt ℝ h x.fst) :
    dualLift (fun t ↦ g t - h t) x = dualLift g x - dualLift h x := by
  ext
  · simp [dualLift_def]
  · simp only [dualLift_snd, dual_snd_sub]
    rw [deriv_fun_sub hg hh]
    ring

private theorem dualLift_neg (g : ℝ → ℝ) (x : DualNumber ℝ) :
    dualLift (fun t ↦ -g t) x = -dualLift g x := by
  ext <;> simp [dualLift_def]

private theorem dualLift_mul {g h : ℝ → ℝ} {x : DualNumber ℝ}
    (hg : DifferentiableAt ℝ g x.fst) (hh : DifferentiableAt ℝ h x.fst) :
    dualLift (fun t ↦ g t * h t) x = dualLift g x * dualLift h x := by
  ext
  · simp [dualLift_def]
  · simp only [dualLift_snd, dual_snd_mul, dualLift_fst]
    rw [deriv_fun_mul hg hh]
    ring

private theorem dualLift_sq {g : ℝ → ℝ} {x : DualNumber ℝ} (hg : DifferentiableAt ℝ g x.fst) :
    dualLift (fun t ↦ g t ^ 2) x = (dualLift g x) ^ 2 := by
  simpa [sq] using dualLift_mul hg hg

private theorem dualLift_inv {g : ℝ → ℝ} {x : DualNumber ℝ}
    (hg : DifferentiableAt ℝ g x.fst) (hg0 : g x.fst ≠ 0) :
    dualLift (fun t ↦ (g t)⁻¹) x = (dualLift g x)⁻¹ := by
  ext
  · simp [dualLift_def]
  · simp only [dualLift_snd, dual_snd_inv, dualLift_fst]
    rw [deriv_fun_inv'' hg hg0]
    field_simp [hg0]

private lemma hasDerivAt_tan_of_cos_ne_zero {t : ℝ} (ht : Real.cos t ≠ 0) :
    HasDerivAt Real.tan ((Real.cos t)⁻¹ ^ 2) t := by
  have h1 : HasDerivAt (fun s ↦ Real.sin s / Real.cos s)
      ((Real.cos t * Real.cos t - Real.sin t * (-Real.sin t)) / Real.cos t ^ 2) t :=
    (Real.hasDerivAt_sin t).div (Real.hasDerivAt_cos t) ht
  have h2 : (Real.cos t * Real.cos t - Real.sin t * (-Real.sin t)) / Real.cos t ^ 2 =
      (Real.cos t)⁻¹ ^ 2 := by
    have htrig : Real.cos t * Real.cos t - Real.sin t * (-Real.sin t) = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq t]
    rw [htrig]
    field_simp [ht]
  rw [h2] at h1
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ Real.tan_eq_sin_div_cos s)

private lemma hasDerivAt_cot_of_sin_ne_zero {t : ℝ} (ht : Real.sin t ≠ 0) :
    HasDerivAt (fun s ↦ Real.cos s / Real.sin s) (-((Real.sin t)⁻¹ ^ 2)) t := by
  have h1 : HasDerivAt (fun s ↦ Real.cos s / Real.sin s)
      ((-Real.sin t * Real.sin t - Real.cos t * Real.cos t) / Real.sin t ^ 2) t :=
    (Real.hasDerivAt_cos t).div (Real.hasDerivAt_sin t) ht
  have h2 : (-Real.sin t * Real.sin t - Real.cos t * Real.cos t) / Real.sin t ^ 2 =
      -((Real.sin t)⁻¹ ^ 2) := by
    have htrig : -Real.sin t * Real.sin t - Real.cos t * Real.cos t = -1 := by
      nlinarith [Real.sin_sq_add_cos_sq t]
    rw [htrig]
    field_simp [ht]
  rwa [h2] at h1

private lemma hasDerivAt_sec_of_cos_ne_zero {t : ℝ} (ht : Real.cos t ≠ 0) :
    HasDerivAt (fun s ↦ (Real.cos s)⁻¹) ((Real.cos t)⁻¹ * Real.tan t) t := by
  have h1 : HasDerivAt (fun s ↦ (Real.cos s)⁻¹) (-(-Real.sin t) / Real.cos t ^ 2) t :=
    (Real.hasDerivAt_cos t).inv ht
  have h2 : -(-Real.sin t) / Real.cos t ^ 2 = (Real.cos t)⁻¹ * Real.tan t := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [ht]
  rwa [h2] at h1

private lemma hasDerivAt_csc_of_sin_ne_zero {t : ℝ} (ht : Real.sin t ≠ 0) :
    HasDerivAt (fun s ↦ (Real.sin s)⁻¹) (-((Real.sin t)⁻¹ * (Real.cos t / Real.sin t))) t := by
  have h1 : HasDerivAt (fun s ↦ (Real.sin s)⁻¹) (-(Real.cos t) / Real.sin t ^ 2) t :=
    (Real.hasDerivAt_sin t).inv ht
  have h2 : -(Real.cos t) / Real.sin t ^ 2 = -((Real.sin t)⁻¹ * (Real.cos t / Real.sin t)) := by
    field_simp [ht]
  rwa [h2] at h1

/-- Elementary dual derivative formula 1:
`\frac{d}{d\widehat{x}} e^{\widehat{x}} = e^{\widehat{x}}`. -/
theorem dualDeriv_dualExp (x : DualNumber ℝ) : dualDeriv dualExp x = dualExp x := by
  have heq : dualDeriv dualExp x = dualDeriv (dualLift Real.exp) x :=
    dualDeriv_congr (fun y ↦ (dualLift_exp_eq y).symm) x
  rw [heq, dualDeriv_dualLift_eq_dualLift_deriv
    (Filter.Eventually.of_forall fun _ ↦ Real.differentiableAt_exp)
    (by rw [Real.deriv_exp]; exact Real.differentiableAt_exp), Real.deriv_exp, dualLift_exp_eq]

/-- Elementary dual derivative formula 2:
`\frac{d}{d\widehat{x}} \sin(\widehat{x}) = \cos(\widehat{x})`. -/
theorem dualDeriv_dualLift_sin (x : DualNumber ℝ) :
    dualDeriv (dualLift Real.sin) x = dualLift Real.cos x := by
  rw [dualDeriv_dualLift_eq_dualLift_deriv
    (Filter.Eventually.of_forall fun _ ↦ Real.differentiableAt_sin)
    (by rw [Real.deriv_sin]; exact Real.differentiableAt_cos), Real.deriv_sin]

/-- Elementary dual derivative formula 3:
`\frac{d}{d\widehat{x}} \cos(\widehat{x}) = -\sin(\widehat{x})`. -/
theorem dualDeriv_dualLift_cos (x : DualNumber ℝ) :
    dualDeriv (dualLift Real.cos) x = -dualLift Real.sin x := by
  rw [dualDeriv_dualLift_eq_dualLift_deriv
    (Filter.Eventually.of_forall fun _ ↦ Real.differentiableAt_cos)
    (by rw [Real.deriv_cos']; exact Real.differentiableAt_sin.neg), Real.deriv_cos', dualLift_neg]

/-- Elementary dual derivative formula 4:
`\frac{d}{d\widehat{x}} \tan(\widehat{x}) = \sec^2(\widehat{x})` for `\cos x_1 \neq 0`. -/
theorem dualDeriv_dualLift_tan {x : DualNumber ℝ} (hx : Real.cos x.fst ≠ 0) :
    dualDeriv (dualLift Real.tan) x = (dualLift (fun t ↦ (Real.cos t)⁻¹) x) ^ 2 := by
  have hcos : ∀ᶠ t in 𝓝 x.fst, Real.cos t ≠ 0 :=
    Real.continuous_cos.continuousAt.eventually_ne hx
  have hf : ∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ Real.tan t :=
    hcos.mono fun _ ht ↦ (hasDerivAt_tan_of_cos_ne_zero ht).differentiableAt
  have hd : deriv Real.tan =ᶠ[𝓝 x.fst] fun t ↦ (Real.cos t)⁻¹ ^ 2 :=
    hcos.mono fun _ ht ↦ (hasDerivAt_tan_of_cos_ne_zero ht).deriv
  have hf' : DifferentiableAt ℝ (deriv Real.tan) x.fst :=
    ((Real.differentiableAt_cos.inv hx).pow 2).congr_of_eventuallyEq hd
  have hlift : dualLift (deriv Real.tan) x = dualLift (fun t ↦ (Real.cos t)⁻¹ ^ 2) x :=
    dualLift_congr_eventuallyEq hd
  rw [dualDeriv_dualLift_eq_dualLift_deriv hf hf', hlift,
    dualLift_sq (g := fun t ↦ (Real.cos t)⁻¹) (Real.differentiableAt_cos.inv hx)]

/-- Elementary dual derivative formula 5:
`\frac{d}{d\widehat{x}} \cot(\widehat{x}) = -\csc^2(\widehat{x})` for `\sin x_1 \neq 0`. -/
theorem dualDeriv_dualLift_cot {x : DualNumber ℝ} (hx : Real.sin x.fst ≠ 0) :
    dualDeriv (dualLift (fun t ↦ Real.cos t / Real.sin t)) x =
      -(dualLift (fun t ↦ (Real.sin t)⁻¹) x) ^ 2 := by
  have hsin : ∀ᶠ t in 𝓝 x.fst, Real.sin t ≠ 0 :=
    Real.continuous_sin.continuousAt.eventually_ne hx
  have hf : ∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ (fun s ↦ Real.cos s / Real.sin s) t :=
    hsin.mono fun _ ht ↦ (hasDerivAt_cot_of_sin_ne_zero ht).differentiableAt
  have hd : deriv (fun s ↦ Real.cos s / Real.sin s) =ᶠ[𝓝 x.fst]
      fun t ↦ -((Real.sin t)⁻¹ ^ 2) :=
    hsin.mono fun _ ht ↦ (hasDerivAt_cot_of_sin_ne_zero ht).deriv
  have hf' : DifferentiableAt ℝ (deriv (fun s ↦ Real.cos s / Real.sin s)) x.fst :=
    ((Real.differentiableAt_sin.inv hx).pow 2).neg.congr_of_eventuallyEq hd
  have hlift : dualLift (deriv (fun s ↦ Real.cos s / Real.sin s)) x =
      dualLift (fun t ↦ -((Real.sin t)⁻¹ ^ 2)) x :=
    dualLift_congr_eventuallyEq hd
  rw [dualDeriv_dualLift_eq_dualLift_deriv hf hf', hlift,
    dualLift_neg, dualLift_sq (g := fun t ↦ (Real.sin t)⁻¹) (Real.differentiableAt_sin.inv hx)]

/-- Elementary dual derivative formula 6:
`\frac{d}{d\widehat{x}} \sec(\widehat{x}) = \sec(\widehat{x}) \tan(\widehat{x})`
for `\cos x_1 \neq 0`. -/
theorem dualDeriv_dualLift_sec {x : DualNumber ℝ} (hx : Real.cos x.fst ≠ 0) :
    dualDeriv (dualLift (fun t ↦ (Real.cos t)⁻¹)) x =
      dualLift (fun t ↦ (Real.cos t)⁻¹) x * dualLift Real.tan x := by
  have hcos : ∀ᶠ t in 𝓝 x.fst, Real.cos t ≠ 0 :=
    Real.continuous_cos.continuousAt.eventually_ne hx
  have hf : ∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ (fun s ↦ (Real.cos s)⁻¹) t :=
    hcos.mono fun _ ht ↦ (hasDerivAt_sec_of_cos_ne_zero ht).differentiableAt
  have hd : deriv (fun s ↦ (Real.cos s)⁻¹) =ᶠ[𝓝 x.fst]
      fun t ↦ (Real.cos t)⁻¹ * Real.tan t :=
    hcos.mono fun _ ht ↦ (hasDerivAt_sec_of_cos_ne_zero ht).deriv
  have htan : DifferentiableAt ℝ Real.tan x.fst :=
    (hasDerivAt_tan_of_cos_ne_zero hx).differentiableAt
  have hf' : DifferentiableAt ℝ (deriv (fun s ↦ (Real.cos s)⁻¹)) x.fst :=
    ((Real.differentiableAt_cos.inv hx).mul htan).congr_of_eventuallyEq hd
  have hlift : dualLift (deriv (fun s ↦ (Real.cos s)⁻¹)) x =
      dualLift (fun t ↦ (Real.cos t)⁻¹ * Real.tan t) x :=
    dualLift_congr_eventuallyEq hd
  rw [dualDeriv_dualLift_eq_dualLift_deriv hf hf', hlift,
    dualLift_mul (g := fun t ↦ (Real.cos t)⁻¹) (Real.differentiableAt_cos.inv hx) htan]

/-- Elementary dual derivative formula 7:
`\frac{d}{d\widehat{x}} \csc(\widehat{x}) = -\csc(\widehat{x}) \cot(\widehat{x})`
for `\sin x_1 \neq 0`. -/
theorem dualDeriv_dualLift_csc {x : DualNumber ℝ} (hx : Real.sin x.fst ≠ 0) :
    dualDeriv (dualLift (fun t ↦ (Real.sin t)⁻¹)) x =
      -(dualLift (fun t ↦ (Real.sin t)⁻¹) x *
        dualLift (fun t ↦ Real.cos t / Real.sin t) x) := by
  have hsin : ∀ᶠ t in 𝓝 x.fst, Real.sin t ≠ 0 :=
    Real.continuous_sin.continuousAt.eventually_ne hx
  have hf : ∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ (fun s ↦ (Real.sin s)⁻¹) t :=
    hsin.mono fun _ ht ↦ (hasDerivAt_csc_of_sin_ne_zero ht).differentiableAt
  have hd : deriv (fun s ↦ (Real.sin s)⁻¹) =ᶠ[𝓝 x.fst]
      fun t ↦ -((Real.sin t)⁻¹ * (Real.cos t / Real.sin t)) :=
    hsin.mono fun _ ht ↦ (hasDerivAt_csc_of_sin_ne_zero ht).deriv
  have hcot : DifferentiableAt ℝ (fun s ↦ Real.cos s / Real.sin s) x.fst :=
    (hasDerivAt_cot_of_sin_ne_zero hx).differentiableAt
  have hf' : DifferentiableAt ℝ (deriv (fun s ↦ (Real.sin s)⁻¹)) x.fst :=
    ((Real.differentiableAt_sin.inv hx).mul hcot).neg.congr_of_eventuallyEq hd
  have hlift : dualLift (deriv (fun s ↦ (Real.sin s)⁻¹)) x =
      dualLift (fun t ↦ -((Real.sin t)⁻¹ * (Real.cos t / Real.sin t))) x :=
    dualLift_congr_eventuallyEq hd
  rw [dualDeriv_dualLift_eq_dualLift_deriv hf hf', hlift, dualLift_neg,
    dualLift_mul (g := fun t ↦ (Real.sin t)⁻¹) (Real.differentiableAt_sin.inv hx) hcot]

/-- Elementary dual derivative formula 8:
`\frac{d}{d\widehat{x}} \log(\widehat{x}) = \widehat{x}^{-1}` for `x_1 > 0`. -/
theorem dualDeriv_dualLog {x : DualNumber ℝ} (hx : 0 < x.fst) :
    dualDeriv dualLog x = x⁻¹ := by
  have heq : dualDeriv dualLog x = dualDeriv (dualLift Real.log) x :=
    dualDeriv_congr (fun y ↦ (dualLift_log_eq y).symm) x
  have hpos : ∀ᶠ t in 𝓝 x.fst, 0 < t := Ioi_mem_nhds hx
  have hf : ∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ Real.log t :=
    hpos.mono fun _ ht ↦ Real.differentiableAt_log ht.ne'
  have hd : deriv Real.log =ᶠ[𝓝 x.fst] fun t : ℝ ↦ t⁻¹ :=
    Filter.Eventually.of_forall fun t ↦ Real.deriv_log t
  have hf' : DifferentiableAt ℝ (deriv Real.log) x.fst :=
    ((differentiableAt_id : DifferentiableAt ℝ (fun t : ℝ ↦ t) x.fst).inv
      hx.ne').congr_of_eventuallyEq hd
  have hlift : dualLift (deriv Real.log) x = dualLift (fun t : ℝ ↦ t⁻¹) x :=
    dualLift_congr_eventuallyEq hd
  rw [heq, dualDeriv_dualLift_eq_dualLift_deriv hf hf', hlift,
    dualLift_inv (g := fun t : ℝ ↦ t)
      (differentiableAt_id : DifferentiableAt ℝ (fun t : ℝ ↦ t) x.fst) hx.ne']
  exact congrArg Inv.inv (dualLift_id x)

/-! ### 3. Algebraic Rules for Dual Differentiation (Theorem 3.1) -/

private lemma isDualDiffAt_eval {F : DualNumber ℝ → DualNumber ℝ} {x : DualNumber ℝ}
    {u v : ℝ → ℝ}
    (hF : ∀ᶠ t in 𝓝 x.fst, F (inl t + inr x.snd) = inl (u t) + inr (v t + x.snd * deriv u t)) :
    F x = inl (u x.fst) + inr (v x.fst + x.snd * deriv u x.fst) := by
  calc
    F x = F (inl x.fst + inr x.snd) := congrArg F (dual_eq_inl_add_inr x)
    _ = inl (u x.fst) + inr (v x.fst + x.snd * deriv u x.fst) := hF.self_of_nhds

private lemma dualDeriv_of_decomp {F : DualNumber ℝ → DualNumber ℝ} {x : DualNumber ℝ}
    {u v : ℝ → ℝ} (hu' : DifferentiableAt ℝ (deriv u) x.fst)
    (hv : DifferentiableAt ℝ v x.fst)
    (hF : ∀ᶠ t in 𝓝 x.fst, F (inl t + inr x.snd) = inl (u t) + inr (v t + x.snd * deriv u t)) :
    dualDeriv F x = inl (deriv u x.fst) + inr (deriv v x.fst + x.snd * deriv (deriv u) x.fst) := by
  have h1 : (fun t ↦ (F (inl t + inr x.snd)).fst) =ᶠ[𝓝 x.fst] fun t ↦ u t := by
    filter_upwards [hF] with t ht
    simpa using congrArg fst ht
  have h2 : (fun t ↦ (F (inl t + inr x.snd)).snd) =ᶠ[𝓝 x.fst]
      fun t ↦ v t + x.snd * deriv u t := by
    filter_upwards [hF] with t ht
    simpa using congrArg snd ht
  ext
  · rw [dualDeriv_fst, h1.deriv_eq]
    simp
  · rw [dualDeriv_snd, h2.deriv_eq, deriv_fun_add hv (hu'.const_mul x.snd),
      deriv_const_mul x.snd hu']
    simp

/-- Real-linear combinations `c₁ F + c₂ G` preserve dual-differentiability. -/
theorem IsDualDiffAt.linear_add {F G : DualNumber ℝ → DualNumber ℝ} {x : DualNumber ℝ}
    (c₁ c₂ : ℝ) (hF : IsDualDiffAt F x) (hG : IsDualDiffAt G x) :
    IsDualDiffAt (fun y ↦ inl c₁ * F y + inl c₂ * G y) x := by
  rcases hF with ⟨u₁, v₁, hu₁, hu₁', hv₁, hF⟩
  rcases hG with ⟨u₂, v₂, hu₂, hu₂', hv₂, hG⟩
  refine ⟨fun t ↦ c₁ * u₁ t + c₂ * u₂ t, fun t ↦ c₁ * v₁ t + c₂ * v₂ t,
    (hu₁.and hu₂).mono fun _ ⟨h1, h2⟩ ↦ (h1.const_mul c₁).add (h2.const_mul c₂), ?_,
    (hv₁.const_mul c₁).add (hv₂.const_mul c₂), ?_⟩
  · have hd : deriv (fun t ↦ c₁ * u₁ t + c₂ * u₂ t) =ᶠ[𝓝 x.fst]
        fun t ↦ c₁ * deriv u₁ t + c₂ * deriv u₂ t :=
      (hu₁.and hu₂).mono fun t ⟨h1, h2⟩ ↦ by
        rw [deriv_fun_add (h1.const_mul c₁) (h2.const_mul c₂),
          deriv_const_mul c₁ h1, deriv_const_mul c₂ h2]
    exact ((hu₁'.const_mul c₁).add (hu₂'.const_mul c₂)).congr_of_eventuallyEq hd
  · refine (hu₁.and (hu₂.and (hF.and hG))).mono fun t ⟨h1, h2, hFt, hGt⟩ ↦ ?_
    have hdt : deriv (fun s ↦ c₁ * u₁ s + c₂ * u₂ s) t = c₁ * deriv u₁ t + c₂ * deriv u₂ t := by
      rw [deriv_fun_add (h1.const_mul c₁) (h2.const_mul c₂),
        deriv_const_mul c₁ h1, deriv_const_mul c₂ h2]
    dsimp only
    rw [hFt, hGt, hdt]
    ext <;> simp ; ring

/-- Real-linear differences `c₁ F - c₂ G` preserve dual-differentiability. -/
theorem IsDualDiffAt.linear_sub {F G : DualNumber ℝ → DualNumber ℝ} {x : DualNumber ℝ}
    (c₁ c₂ : ℝ) (hF : IsDualDiffAt F x) (hG : IsDualDiffAt G x) :
    IsDualDiffAt (fun y ↦ inl c₁ * F y - inl c₂ * G y) x := by
  have h := hF.linear_add c₁ (-c₂) hG
  refine (isDualDiffAt_congr_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).mp h
  ext <;> simp <;> ring

/-- Sum of two dual-differentiable functions is dual-differentiable. -/
theorem IsDualDiffAt.add {F G : DualNumber ℝ → DualNumber ℝ} {x : DualNumber ℝ}
    (hF : IsDualDiffAt F x) (hG : IsDualDiffAt G x) :
    IsDualDiffAt (fun y ↦ F y + G y) x := by
  simpa using hF.linear_add 1 1 hG

/-- Difference of two dual-differentiable functions is dual-differentiable. -/
theorem IsDualDiffAt.sub {F G : DualNumber ℝ → DualNumber ℝ} {x : DualNumber ℝ}
    (hF : IsDualDiffAt F x) (hG : IsDualDiffAt G x) :
    IsDualDiffAt (fun y ↦ F y - G y) x := by
  simpa using hF.linear_sub 1 1 hG

/-- Negation of a dual-differentiable function is dual-differentiable. -/
theorem IsDualDiffAt.neg {F : DualNumber ℝ → DualNumber ℝ} {x : DualNumber ℝ}
    (hF : IsDualDiffAt F x) : IsDualDiffAt (fun y ↦ -F y) x := by
  simpa using (isDualDiffAt_const 0 x).sub hF

/-- Product of two dual-differentiable functions is dual-differentiable. -/
theorem IsDualDiffAt.mul {F G : DualNumber ℝ → DualNumber ℝ} {x : DualNumber ℝ}
    (hF : IsDualDiffAt F x) (hG : IsDualDiffAt G x) :
    IsDualDiffAt (fun y ↦ F y * G y) x := by
  rcases hF with ⟨u₁, v₁, hu₁, hu₁', hv₁, hF⟩
  rcases hG with ⟨u₂, v₂, hu₂, hu₂', hv₂, hG⟩
  have hu₁x := hu₁.self_of_nhds
  have hu₂x := hu₂.self_of_nhds
  refine ⟨fun t ↦ u₁ t * u₂ t, fun t ↦ u₁ t * v₂ t + v₁ t * u₂ t,
    (hu₁.and hu₂).mono fun _ ⟨h1, h2⟩ ↦ h1.mul h2, ?_,
    (hu₁x.mul hv₂).add (hv₁.mul hu₂x), ?_⟩
  · have hd : deriv (fun t ↦ u₁ t * u₂ t) =ᶠ[𝓝 x.fst]
        fun t ↦ deriv u₁ t * u₂ t + u₁ t * deriv u₂ t :=
      (hu₁.and hu₂).mono fun t ⟨h1, h2⟩ ↦ deriv_fun_mul h1 h2
    exact ((hu₁'.mul hu₂x).add (hu₁x.mul hu₂')).congr_of_eventuallyEq hd
  · refine (hu₁.and (hu₂.and (hF.and hG))).mono fun t ⟨h1, h2, hFt, hGt⟩ ↦ ?_
    dsimp only
    rw [hFt, hGt, deriv_fun_mul h1 h2]
    ext <;> simp ; ring

/-- Quotient `dualDiv (F y) (G y)` is dual-differentiable whenever `F` and `G` are
dual-differentiable at `x` and `(G x).fst ≠ 0`. -/
theorem IsDualDiffAt.div {F G : DualNumber ℝ → DualNumber ℝ} {x : DualNumber ℝ}
    (hF : IsDualDiffAt F x) (hG : IsDualDiffAt G x) (hG0 : (G x).fst ≠ 0) :
    IsDualDiffAt (fun y ↦ dualDiv (F y) (G y)) x := by
  rcases hF with ⟨u₁, v₁, hu₁, hu₁', hv₁, hF⟩
  rcases hG with ⟨u₂, v₂, hu₂, hu₂', hv₂, hG⟩
  have hu₁x := hu₁.self_of_nhds
  have hu₂x := hu₂.self_of_nhds
  have hu₂0 : u₂ x.fst ≠ 0 := by
    have hGx := isDualDiffAt_eval hG
    simpa [hGx] using hG0
  have hu₂_ne : ∀ᶠ t in 𝓝 x.fst, u₂ t ≠ 0 := hu₂x.continuousAt.eventually_ne hu₂0
  refine ⟨fun t ↦ u₁ t / u₂ t, fun t ↦ (v₁ t * u₂ t - u₁ t * v₂ t) / u₂ t ^ 2,
    (hu₁.and (hu₂.and hu₂_ne)).mono fun _ ⟨h1, h2, h0⟩ ↦ h1.div h2 h0, ?_,
    ((hv₁.mul hu₂x).sub (hu₁x.mul hv₂)).div (hu₂x.pow 2) (pow_ne_zero 2 hu₂0), ?_⟩
  · have hd : deriv (fun t ↦ u₁ t / u₂ t) =ᶠ[𝓝 x.fst]
        fun t ↦ (deriv u₁ t * u₂ t - u₁ t * deriv u₂ t) / u₂ t ^ 2 :=
      (hu₁.and (hu₂.and hu₂_ne)).mono fun t ⟨h1, h2, h0⟩ ↦ deriv_fun_div h1 h2 h0
    exact (((hu₁'.mul hu₂x).sub (hu₁x.mul hu₂')).div (hu₂x.pow 2)
      (pow_ne_zero 2 hu₂0)).congr_of_eventuallyEq hd
  · refine (hu₁.and (hu₂.and (hu₂_ne.and (hF.and hG)))).mono fun t ⟨h1, h2, h0, hFt, hGt⟩ ↦ ?_
    dsimp only
    rw [hFt, hGt, deriv_fun_div h1 h2 h0]
    ext
    · simp
    · simp only [dual_snd_div, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr,
        zero_add]
      field_simp [h0]
      ring

/-- Composition `dualLift f ∘ G` is dual-differentiable when `G` is dual-differentiable at `x`
and `f : ℝ → ℝ` is twice differentiable at `(G x).fst`. -/
theorem IsDualDiffAt.comp_dualLift {f : ℝ → ℝ} {G : DualNumber ℝ → DualNumber ℝ}
    {x : DualNumber ℝ} (hG : IsDualDiffAt G x)
    (hf : ∀ᶠ s in 𝓝 (G x).fst, DifferentiableAt ℝ f s)
    (hf' : DifferentiableAt ℝ (deriv f) (G x).fst) :
    IsDualDiffAt (fun y ↦ dualLift f (G y)) x := by
  rcases hG with ⟨u₂, v₂, hu₂, hu₂', hv₂, hG⟩
  have hu₂x := hu₂.self_of_nhds
  have hGx : (G x).fst = u₂ x.fst := by
    have := isDualDiffAt_eval hG
    simp [this]
  rw [hGx] at hf hf'
  have hfu₂ : ∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ f (u₂ t) :=
    hu₂x.continuousAt.eventually hf
  have hdf_comp : DifferentiableAt ℝ (fun t ↦ deriv f (u₂ t)) x.fst :=
    hf'.comp x.fst hu₂x
  refine ⟨fun t ↦ f (u₂ t), fun t ↦ deriv f (u₂ t) * v₂ t,
    (hfu₂.and hu₂).mono fun t ⟨h1, h2⟩ ↦ h1.comp t h2, ?_, hdf_comp.mul hv₂, ?_⟩
  · have hd : deriv (fun t ↦ f (u₂ t)) =ᶠ[𝓝 x.fst] fun t ↦ deriv f (u₂ t) * deriv u₂ t :=
      (hfu₂.and hu₂).mono fun t ⟨h1, h2⟩ ↦ deriv_comp t h1 h2
    exact (hdf_comp.mul hu₂').congr_of_eventuallyEq hd
  · refine (hfu₂.and (hu₂.and hG)).mono fun t ⟨h1, h2, hGt⟩ ↦ ?_
    have hcomp_d : deriv (fun s ↦ f (u₂ s)) t = deriv f (u₂ t) * deriv u₂ t :=
      deriv_comp t h1 h2
    dsimp only
    rw [hGt, hcomp_d]
    ext
    · simp [dualLift_def]
    · simp only [dualLift_snd, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr,
        zero_add]
      ring

/-- Theorem 3.1 (eq. (3.3), addition):
`\frac{d}{d\widehat{x}} (c_1 F + c_2 G)(\widehat{x}) = c_1 F'(\widehat{x}) + c_2 G'(\widehat{x})`.
-/
theorem dualDeriv_linear_add {F G : DualNumber ℝ → DualNumber ℝ} {x : DualNumber ℝ}
    (c₁ c₂ : ℝ) (hF : IsDualDiffAt F x) (hG : IsDualDiffAt G x) :
    dualDeriv (fun y ↦ inl c₁ * F y + inl c₂ * G y) x =
      inl c₁ * dualDeriv F x + inl c₂ * dualDeriv G x := by
  rcases hF with ⟨u₁, v₁, hu₁, hu₁', hv₁, hF⟩
  rcases hG with ⟨u₂, v₂, hu₂, hu₂', hv₂, hG⟩
  have hu₁x := hu₁.self_of_nhds
  have hu₂x := hu₂.self_of_nhds
  rw [dualDeriv_of_decomp hu₁' hv₁ hF, dualDeriv_of_decomp hu₂' hv₂ hG]
  have hd_u : deriv (fun t ↦ c₁ * u₁ t + c₂ * u₂ t) =ᶠ[𝓝 x.fst]
      fun t ↦ c₁ * deriv u₁ t + c₂ * deriv u₂ t :=
    (hu₁.and hu₂).mono fun t ⟨h1, h2⟩ ↦ by
      rw [deriv_fun_add (h1.const_mul c₁) (h2.const_mul c₂),
        deriv_const_mul c₁ h1, deriv_const_mul c₂ h2]
  have hu' : DifferentiableAt ℝ (deriv (fun t ↦ c₁ * u₁ t + c₂ * u₂ t)) x.fst :=
    ((hu₁'.const_mul c₁).add (hu₂'.const_mul c₂)).congr_of_eventuallyEq hd_u
  have hlin : ∀ᶠ t in 𝓝 x.fst,
      (fun y ↦ inl c₁ * F y + inl c₂ * G y) (inl t + inr x.snd) =
        inl (c₁ * u₁ t + c₂ * u₂ t) +
          inr ((c₁ * v₁ t + c₂ * v₂ t) +
            x.snd * deriv (fun s ↦ c₁ * u₁ s + c₂ * u₂ s) t) := by
    refine (hd_u.and (hF.and hG)).mono fun t ⟨hdt, hFt, hGt⟩ ↦ ?_
    dsimp only
    rw [hFt, hGt, hdt]
    ext <;> simp; ring
  rw [dualDeriv_of_decomp hu' ((hv₁.const_mul c₁).add (hv₂.const_mul c₂)) hlin,
    hd_u.self_of_nhds, hd_u.deriv_eq]
  ext
  · simp
  · simp only [snd_add, snd_inl, snd_inr, zero_add, dual_snd_mul, fst_inl]
    rw [deriv_add (hv₁.const_mul c₁) (hv₂.const_mul c₂),
      deriv_const_mul c₁ hv₁, deriv_const_mul c₂ hv₂,
      deriv_fun_add (hu₁'.const_mul c₁) (hu₂'.const_mul c₂),
      deriv_const_mul c₁ hu₁', deriv_const_mul c₂ hu₂']
    ring

/-- Theorem 3.1 (eq. (3.3), subtraction):
`\frac{d}{d\widehat{x}} (c_1 F - c_2 G)(\widehat{x}) = c_1 F'(\widehat{x}) - c_2 G'(\widehat{x})`.
-/
theorem dualDeriv_linear_sub {F G : DualNumber ℝ → DualNumber ℝ} {x : DualNumber ℝ}
    (c₁ c₂ : ℝ) (hF : IsDualDiffAt F x) (hG : IsDualDiffAt G x) :
    dualDeriv (fun y ↦ inl c₁ * F y - inl c₂ * G y) x =
      inl c₁ * dualDeriv F x - inl c₂ * dualDeriv G x := by
  have h := dualDeriv_linear_add c₁ (-c₂) hF hG
  have heq : dualDeriv (fun y ↦ inl c₁ * F y + inl (-c₂) * G y) x =
      dualDeriv (fun y ↦ inl c₁ * F y - inl c₂ * G y) x := by
    refine dualDeriv_congr (fun y ↦ ?_) x
    ext <;> simp <;> ring
  rw [heq] at h
  rw [h]
  ext <;> simp <;> ring

/-- Additivity of `dualDeriv` for dual-differentiable functions. -/
theorem dualDeriv_add {F G : DualNumber ℝ → DualNumber ℝ} {x : DualNumber ℝ}
    (hF : IsDualDiffAt F x) (hG : IsDualDiffAt G x) :
    dualDeriv (fun y ↦ F y + G y) x = dualDeriv F x + dualDeriv G x := by
  simpa using dualDeriv_linear_add 1 1 hF hG

/-- Subtractivity of `dualDeriv` for dual-differentiable functions. -/
theorem dualDeriv_sub {F G : DualNumber ℝ → DualNumber ℝ} {x : DualNumber ℝ}
    (hF : IsDualDiffAt F x) (hG : IsDualDiffAt G x) :
    dualDeriv (fun y ↦ F y - G y) x = dualDeriv F x - dualDeriv G x := by
  simpa using dualDeriv_linear_sub 1 1 hF hG

/-- Negation rule for `dualDeriv`. -/
theorem dualDeriv_neg {F : DualNumber ℝ → DualNumber ℝ} {x : DualNumber ℝ}
    (hF : IsDualDiffAt F x) :
    dualDeriv (fun y ↦ -F y) x = -dualDeriv F x := by
  have h := dualDeriv_sub (isDualDiffAt_const 0 x) hF
  have heq : dualDeriv (fun y ↦ (0 : DualNumber ℝ) - F y) x = dualDeriv (fun y ↦ -F y) x :=
    dualDeriv_congr (fun y ↦ zero_sub (F y)) x
  rw [heq, dualDeriv_const, zero_sub] at h
  exact h

/-- Theorem 3.1 (product rule):
`\frac{d}{d\widehat{x}} (F(\widehat{x}) G(\widehat{x})) =`
`F'(\widehat{x}) G(\widehat{x}) + F(\widehat{x}) G'(\widehat{x})`. -/
theorem dualDeriv_mul {F G : DualNumber ℝ → DualNumber ℝ} {x : DualNumber ℝ}
    (hF : IsDualDiffAt F x) (hG : IsDualDiffAt G x) :
    dualDeriv (fun y ↦ F y * G y) x = dualDeriv F x * G x + F x * dualDeriv G x := by
  rcases hF with ⟨u₁, v₁, hu₁, hu₁', hv₁, hF⟩
  rcases hG with ⟨u₂, v₂, hu₂, hu₂', hv₂, hG⟩
  have hu₁x := hu₁.self_of_nhds
  have hu₂x := hu₂.self_of_nhds
  have hFx := isDualDiffAt_eval hF
  have hGx := isDualDiffAt_eval hG
  rw [dualDeriv_of_decomp hu₁' hv₁ hF, dualDeriv_of_decomp hu₂' hv₂ hG, hFx, hGx]
  have hd_u : deriv (fun t ↦ u₁ t * u₂ t) =ᶠ[𝓝 x.fst]
      fun t ↦ deriv u₁ t * u₂ t + u₁ t * deriv u₂ t :=
    (hu₁.and hu₂).mono fun t ⟨h1, h2⟩ ↦ deriv_fun_mul h1 h2
  have hu' : DifferentiableAt ℝ (deriv (fun t ↦ u₁ t * u₂ t)) x.fst :=
    ((hu₁'.mul hu₂x).add (hu₁x.mul hu₂')).congr_of_eventuallyEq hd_u
  have hprod : ∀ᶠ t in 𝓝 x.fst,
      (fun y ↦ F y * G y) (inl t + inr x.snd) =
        inl (u₁ t * u₂ t) +
          inr ((u₁ t * v₂ t + v₁ t * u₂ t) +
            x.snd * deriv (fun s ↦ u₁ s * u₂ s) t) := by
    refine (hd_u.and (hF.and hG)).mono fun t ⟨hdt, hFt, hGt⟩ ↦ ?_
    dsimp only
    rw [hFt, hGt, hdt]
    ext <;> simp; ring
  rw [dualDeriv_of_decomp hu' ((hu₁x.mul hv₂).add (hv₁.mul hu₂x)) hprod,
    hd_u.self_of_nhds, hd_u.deriv_eq]
  have hsum : HasDerivAt (fun t ↦ deriv u₁ t * u₂ t + u₁ t * deriv u₂ t)
      ((deriv (deriv u₁) x.fst * u₂ x.fst + deriv u₁ x.fst * deriv u₂ x.fst) +
        (deriv u₁ x.fst * deriv u₂ x.fst + u₁ x.fst * deriv (deriv u₂) x.fst)) x.fst :=
    (hu₁'.hasDerivAt.mul hu₂x.hasDerivAt).add (hu₁x.hasDerivAt.mul hu₂'.hasDerivAt)
  ext
  · simp
  · simp only [snd_add, snd_inl, snd_inr, zero_add, dual_snd_mul, fst_add, fst_inl, fst_inr,
      add_zero]
    rw [deriv_add (hu₁x.mul hv₂) (hv₁.mul hu₂x), deriv_mul hu₁x hv₂, deriv_mul hv₁ hu₂x, hsum.deriv]
    ring

/-- Theorem 3.1 (quotient rule):
`\frac{d}{d\widehat{x}} \frac{F(\widehat{x})}{G(\widehat{x})} =`
`\frac{F'(\widehat{x}) G(\widehat{x}) - F(\widehat{x}) G'(\widehat{x})}{[G(\widehat{x})]^2}`
for `G(x_1) \neq 0`. -/
theorem dualDeriv_div {F G : DualNumber ℝ → DualNumber ℝ} {x : DualNumber ℝ}
    (hF : IsDualDiffAt F x) (hG : IsDualDiffAt G x) (hG0 : (G x).fst ≠ 0) :
    dualDeriv (fun y ↦ dualDiv (F y) (G y)) x =
      dualDiv (dualDeriv F x * G x - F x * dualDeriv G x) (G x ^ 2) := by
  have hdiv : ∀ᶠ t in 𝓝 x.fst,
      F (inl t + inr x.snd) =
        (fun y ↦ dualDiv (F y) (G y) * G y) (inl t + inr x.snd) := by
    rcases hG with ⟨u₂, _, hu₂, _, _, hG⟩
    have hu₂0 : u₂ x.fst ≠ 0 := by
      have hGx := isDualDiffAt_eval hG
      simpa [hGx] using hG0
    refine ((hu₂.self_of_nhds.continuousAt.eventually_ne hu₂0).and hG).mono fun t ⟨h0, hGt⟩ ↦ ?_
    have hGt0 : (G (inl t + inr x.snd)).fst ≠ 0 := by
      rw [hGt]
      simpa using h0
    exact (div_mul_cancel_of_fst_ne_zero _ hGt0).symm
  have hprod := dualDeriv_mul (hF.div hG hG0) hG
  rw [← dualDeriv_congr_eventuallyEq hdiv] at hprod
  have hnum : dualDeriv (fun y ↦ dualDiv (F y) (G y)) x * G x ^ 2 =
      dualDeriv F x * G x - F x * dualDeriv G x := by
    have h1 : dualDeriv (fun y ↦ dualDiv (F y) (G y)) x * G x =
        dualDeriv F x - dualDiv (F x) (G x) * dualDeriv G x := by
      rw [hprod]
      ring
    calc
      dualDeriv (fun y ↦ dualDiv (F y) (G y)) x * G x ^ 2
        = (dualDeriv (fun y ↦ dualDiv (F y) (G y)) x * G x) * G x := by rw [sq, mul_assoc]
      _ = (dualDeriv F x - dualDiv (F x) (G x) * dualDeriv G x) * G x := by rw [h1]
      _ = dualDeriv F x * G x - (dualDiv (F x) (G x) * G x) * dualDeriv G x := by ring
      _ = dualDeriv F x * G x - F x * dualDeriv G x := by
          rw [div_mul_cancel_of_fst_ne_zero (F x) hG0]
  have hG2 : (G x ^ 2).fst ≠ 0 := by
    simp [pow_ne_zero 2 hG0]
  rw [← hnum]
  exact (mul_div_cancel_of_fst_ne_zero _ hG2).symm

/-- Theorem 3.1 (chain rule):
`\frac{d}{d\widehat{x}} f(G(\widehat{x})) =`
`f'(G(\widehat{x})) \frac{d}{d\widehat{x}} G(\widehat{x})`. -/
theorem dualDeriv_comp_dualLift {f : ℝ → ℝ} {G : DualNumber ℝ → DualNumber ℝ}
    {x : DualNumber ℝ} (hG : IsDualDiffAt G x)
    (hf : ∀ᶠ s in 𝓝 (G x).fst, DifferentiableAt ℝ f s)
    (hf' : DifferentiableAt ℝ (deriv f) (G x).fst) :
    dualDeriv (fun y ↦ dualLift f (G y)) x =
      dualLift (deriv f) (G x) * dualDeriv G x := by
  rcases hG with ⟨u₂, v₂, hu₂, hu₂', hv₂, hG⟩
  have hu₂x := hu₂.self_of_nhds
  have hGx := isDualDiffAt_eval hG
  have hGxfst : (G x).fst = u₂ x.fst := by simp [hGx]
  rw [hGxfst] at hf hf'
  have hfu₂ : ∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ f (u₂ t) :=
    hu₂x.continuousAt.eventually hf
  have hdf_comp : DifferentiableAt ℝ (fun t ↦ deriv f (u₂ t)) x.fst :=
    hf'.comp x.fst hu₂x
  have hd_u : deriv (fun t ↦ f (u₂ t)) =ᶠ[𝓝 x.fst] fun t ↦ deriv f (u₂ t) * deriv u₂ t :=
    (hfu₂.and hu₂).mono fun t ⟨h1, h2⟩ ↦ deriv_comp t h1 h2
  have hu' : DifferentiableAt ℝ (deriv (fun t ↦ f (u₂ t))) x.fst :=
    (hdf_comp.mul hu₂').congr_of_eventuallyEq hd_u
  have hcomp : ∀ᶠ t in 𝓝 x.fst,
      (fun y ↦ dualLift f (G y)) (inl t + inr x.snd) =
        inl (f (u₂ t)) + inr (deriv f (u₂ t) * v₂ t +
          x.snd * deriv (fun s ↦ f (u₂ s)) t) := by
    refine (hd_u.and hG).mono fun t ⟨hdt, hGt⟩ ↦ ?_
    dsimp only
    rw [hGt, hdt]
    ext
    · simp [dualLift_def]
    · simp only [dualLift_snd, fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr,
        zero_add]
      ring
  rw [dualDeriv_of_decomp hu' (hdf_comp.mul hv₂) hcomp,
    dualDeriv_of_decomp hu₂' hv₂ hG, hGx, hd_u.self_of_nhds, hd_u.deriv_eq]
  ext
  · simp [mul_comm]
  · simp only [snd_add, snd_inl, snd_inr, zero_add, dual_snd_mul, dualLift_fst, dualLift_snd,
      fst_add, fst_inl, fst_inr, add_zero]
    have hd_chain : deriv (fun t ↦ deriv f (u₂ t)) x.fst =
        deriv (deriv f) (u₂ x.fst) * deriv u₂ x.fst := deriv_comp x.fst hf' hu₂x
    rw [deriv_mul hdf_comp hv₂, deriv_fun_mul hdf_comp hu₂', hd_chain]
    ring

/-- Chain rule specialized to the composition `dualLift f ∘ dualLift g` of two lifted functions. -/
theorem dualDeriv_dualLift_comp {f g : ℝ → ℝ} {x : DualNumber ℝ}
    (hg : ∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ g t)
    (hg' : DifferentiableAt ℝ (deriv g) x.fst)
    (hf : ∀ᶠ s in 𝓝 (g x.fst), DifferentiableAt ℝ f s)
    (hf' : DifferentiableAt ℝ (deriv f) (g x.fst)) :
    dualDeriv (fun y ↦ dualLift f (dualLift g y)) x =
      dualLift (deriv f) (dualLift g x) * dualDeriv (dualLift g) x :=
  dualDeriv_comp_dualLift (isDualDiffAt_dualLift hg hg')
    (by simpa [dualLift_fst] using hf) (by simpa [dualLift_fst] using hf')

/-! ### 4. Dual Antiderivatives, Elementary Integrals, and Integration by Parts -/

/-- `f` is a dual antiderivative of `F` on `U ⊆ DualNumber ℝ` if
`\frac{d}{d\widehat{x}} f(\widehat{x}) = F(\widehat{x})` for all `\widehat{x} \in U`. -/
@[expose] def IsDualAntiderivOn (F f : DualNumber ℝ → DualNumber ℝ) (U : Set (DualNumber ℝ)) :
    Prop :=
  ∀ x ∈ U, dualDeriv f x = F x

theorem isDualAntiderivOn_iff (F f : DualNumber ℝ → DualNumber ℝ) (U : Set (DualNumber ℝ)) :
    IsDualAntiderivOn F f U ↔ ∀ x ∈ U, dualDeriv f x = F x :=
  Iff.rfl

/-- Adding an integration constant `C : DualNumber ℝ` preserves a dual antiderivative. -/
theorem IsDualAntiderivOn.add_const {F f : DualNumber ℝ → DualNumber ℝ}
    {U : Set (DualNumber ℝ)} (h : IsDualAntiderivOn F f U) (C : DualNumber ℝ) :
    IsDualAntiderivOn F (fun x ↦ f x + C) U := by
  intro x hx
  have hd : dualDeriv (fun y ↦ f y + C) x = dualDeriv f x := by
    ext <;> simp [dualDeriv]
  rw [hd, h x hx]

/-- Dual power antiderivative:
`\int (\widehat{x})^k \, d\widehat{x} = \frac{(\widehat{x})^{k+1}}{k+1} + C`. -/
theorem isDualAntiderivOn_pow (k : ℕ) (C : DualNumber ℝ) :
    IsDualAntiderivOn (fun x ↦ x ^ k)
      (fun x ↦ x ^ (k + 1) * inl ((k + 1 : ℝ)⁻¹) + C) Set.univ := by
  refine IsDualAntiderivOn.add_const (fun x _ ↦ ?_) C
  have hmul : (fun y : DualNumber ℝ ↦ y ^ (k + 1) * inl ((k + 1 : ℝ)⁻¹)) =
      fun y ↦ inl ((k + 1 : ℝ)⁻¹) * y ^ (k + 1) := by
    ext y <;> simp [mul_comm]
  rw [hmul]
  have hlin := dualDeriv_linear_add ((k + 1 : ℝ)⁻¹) 0
    (isDualDiffAt_pow (k + 1) x) (isDualDiffAt_const 0 x)
  have heq : dualDeriv (fun y ↦ inl ((k + 1 : ℝ)⁻¹) * y ^ (k + 1) + inl 0 * (0 : DualNumber ℝ)) x =
      dualDeriv (fun y ↦ inl ((k + 1 : ℝ)⁻¹) * y ^ (k + 1)) x :=
    dualDeriv_congr (fun y ↦ by simp) x
  rw [heq, dualDeriv_pow (k + 1) x, dualDeriv_const, mul_zero, add_zero, Nat.add_sub_cancel] at hlin
  rw [hlin]
  have hk : (k + 1 : ℝ) ≠ 0 := Nat.cast_add_one_ne_zero k
  have hcast : ((k + 1 : ℕ) : DualNumber ℝ) = inl (k + 1 : ℝ) := by norm_cast
  rw [hcast, ← mul_assoc, ← inl_mul, inv_mul_cancel₀ hk, inl_one, one_mul]

/-- Dual exponential antiderivative: `\int e^{\widehat{x}} \, d\widehat{x} = e^{\widehat{x}} + C`.
-/
theorem isDualAntiderivOn_dualExp (C : DualNumber ℝ) :
    IsDualAntiderivOn dualExp (fun x ↦ dualExp x + C) Set.univ :=
  IsDualAntiderivOn.add_const (fun x _ ↦ dualDeriv_dualExp x) C

/-- Dual sine antiderivative: `\int \sin(\widehat{x}) \, d\widehat{x} = -\cos(\widehat{x}) + C`.
-/
theorem isDualAntiderivOn_sin (C : DualNumber ℝ) :
    IsDualAntiderivOn (dualLift Real.sin) (fun x ↦ -dualLift Real.cos x + C) Set.univ := by
  refine IsDualAntiderivOn.add_const (fun x _ ↦ ?_) C
  rw [dualDeriv_neg (isDualDiffAt_dualLift
    (Filter.Eventually.of_forall fun _ ↦ Real.differentiableAt_cos)
    (by rw [Real.deriv_cos']; exact Real.differentiableAt_sin.neg)),
    dualDeriv_dualLift_cos, neg_neg]

/-- Dual cosine antiderivative: `\int \cos(\widehat{x}) \, d\widehat{x} = \sin(\widehat{x}) + C`.
-/
theorem isDualAntiderivOn_cos (C : DualNumber ℝ) :
    IsDualAntiderivOn (dualLift Real.cos) (fun x ↦ dualLift Real.sin x + C) Set.univ :=
  IsDualAntiderivOn.add_const (fun x _ ↦ dualDeriv_dualLift_sin x) C

private lemma isDualDiffAt_dualLog_comp_dualLift {g : ℝ → ℝ} {x : DualNumber ℝ}
    (hg : ∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ g t)
    (hg' : DifferentiableAt ℝ (deriv g) x.fst)
    (hpos : 0 < g x.fst) :
    IsDualDiffAt (fun y ↦ dualLog (dualLift g y)) x := by
  have hpos_nhds : ∀ᶠ s in 𝓝 (dualLift g x).fst, 0 < s := by
    rw [dualLift_fst]
    exact Ioi_mem_nhds hpos
  have hlog : ∀ᶠ s in 𝓝 (dualLift g x).fst, DifferentiableAt ℝ Real.log s :=
    hpos_nhds.mono fun _ hs ↦ Real.differentiableAt_log hs.ne'
  have hd : deriv Real.log =ᶠ[𝓝 (dualLift g x).fst] fun s : ℝ ↦ s⁻¹ :=
    Filter.Eventually.of_forall fun s ↦ Real.deriv_log s
  have h0 : (dualLift g x).fst ≠ 0 := by
    rw [dualLift_fst]
    exact hpos.ne'
  have hlog' : DifferentiableAt ℝ (deriv Real.log) (dualLift g x).fst :=
    ((differentiableAt_id : DifferentiableAt ℝ (fun s : ℝ ↦ s) (dualLift g x).fst).inv
      h0).congr_of_eventuallyEq hd
  have hcongr : ∀ᶠ t in 𝓝 x.fst,
      dualLog (dualLift g (inl t + inr x.snd)) =
        (fun y ↦ dualLift Real.log (dualLift g y)) (inl t + inr x.snd) :=
    Filter.Eventually.of_forall fun t ↦ (dualLift_log_eq (dualLift g (inl t + inr x.snd))).symm
  rw [isDualDiffAt_congr_eventuallyEq (G := fun y ↦ dualLift Real.log (dualLift g y)) hcongr]
  exact (isDualDiffAt_dualLift hg hg').comp_dualLift hlog hlog'

private lemma dualDeriv_dualLog_comp_dualLift {g : ℝ → ℝ} {x : DualNumber ℝ}
    (hg : ∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ g t)
    (hg' : DifferentiableAt ℝ (deriv g) x.fst)
    (hpos : 0 < g x.fst) :
    dualDeriv (fun y ↦ dualLog (dualLift g y)) x =
      (dualLift g x)⁻¹ * dualDeriv (dualLift g) x := by
  have hpos_nhds : ∀ᶠ s in 𝓝 (dualLift g x).fst, 0 < s := by
    rw [dualLift_fst]
    exact Ioi_mem_nhds hpos
  have hlog : ∀ᶠ s in 𝓝 (dualLift g x).fst, DifferentiableAt ℝ Real.log s :=
    hpos_nhds.mono fun _ hs ↦ Real.differentiableAt_log hs.ne'
  have hd : deriv Real.log =ᶠ[𝓝 (dualLift g x).fst] fun s : ℝ ↦ s⁻¹ :=
    Filter.Eventually.of_forall fun s ↦ Real.deriv_log s
  have h0 : (dualLift g x).fst ≠ 0 := by
    rw [dualLift_fst]
    exact hpos.ne'
  have hlog' : DifferentiableAt ℝ (deriv Real.log) (dualLift g x).fst :=
    ((differentiableAt_id : DifferentiableAt ℝ (fun s : ℝ ↦ s) (dualLift g x).fst).inv
      h0).congr_of_eventuallyEq hd
  have heq : dualDeriv (fun y ↦ dualLog (dualLift g y)) x =
      dualDeriv (fun y ↦ dualLift Real.log (dualLift g y)) x :=
    dualDeriv_congr (fun y ↦ (dualLift_log_eq _).symm) x
  have hlift : dualLift (deriv Real.log) (dualLift g x) =
      dualLift (fun s : ℝ ↦ s⁻¹) (dualLift g x) :=
    dualLift_congr_eventuallyEq hd
  have hinv : dualLift (fun s : ℝ ↦ s⁻¹) (dualLift g x) = (dualLift g x)⁻¹ := by
    rw [dualLift_inv (g := fun s : ℝ ↦ s)
      (differentiableAt_id : DifferentiableAt ℝ (fun s : ℝ ↦ s) (dualLift g x).fst) h0]
    exact congrArg Inv.inv (dualLift_id (dualLift g x))
  rw [heq, dualDeriv_comp_dualLift (isDualDiffAt_dualLift hg hg') hlog hlog', hlift, hinv]

/-- Dual tangent antiderivative:
`\int \tan(\widehat{x}) \, d\widehat{x} = \log(\sec(\widehat{x})) + C` on `\{\cos x_1 > 0\}`. -/
theorem isDualAntiderivOn_tan (C : DualNumber ℝ) :
    IsDualAntiderivOn (dualLift Real.tan)
      (fun x ↦ dualLog (dualLift (fun t ↦ (Real.cos t)⁻¹) x) + C) {x | 0 < Real.cos x.fst} := by
  refine IsDualAntiderivOn.add_const (fun x hx ↦ ?_) C
  rw [Set.mem_ofPred_eq] at hx
  have hx0 : Real.cos x.fst ≠ 0 := hx.ne'
  have hcos : ∀ᶠ t in 𝓝 x.fst, Real.cos t ≠ 0 :=
    Real.continuous_cos.continuousAt.eventually_ne hx0
  set sec : ℝ → ℝ := fun t ↦ (Real.cos t)⁻¹
  have hsec_diff : ∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ sec t :=
    hcos.mono fun _ ht ↦ (hasDerivAt_sec_of_cos_ne_zero ht).differentiableAt
  have hsec_d : deriv sec =ᶠ[𝓝 x.fst] fun t ↦ (Real.cos t)⁻¹ * Real.tan t :=
    hcos.mono fun _ ht ↦ (hasDerivAt_sec_of_cos_ne_zero ht).deriv
  have hsec_diff' : DifferentiableAt ℝ (deriv sec) x.fst :=
    ((Real.differentiableAt_cos.inv hx0).mul
      (hasDerivAt_tan_of_cos_ne_zero hx0).differentiableAt).congr_of_eventuallyEq hsec_d
  rw [dualDeriv_dualLog_comp_dualLift hsec_diff hsec_diff' (inv_pos.mpr hx),
    dualDeriv_dualLift_sec hx0, ← mul_assoc,
    inv_mul_of_fst_ne_zero (by rw [dualLift_fst]; exact inv_ne_zero hx0), one_mul]

/-- Dual cotangent antiderivative:
`\int \cot(\widehat{x}) \, d\widehat{x} = -\log(\csc(\widehat{x})) + C` on `\{\sin x_1 > 0\}`. -/
theorem isDualAntiderivOn_cot (C : DualNumber ℝ) :
    IsDualAntiderivOn (dualLift (fun t ↦ Real.cos t / Real.sin t))
      (fun x ↦ -dualLog (dualLift (fun t ↦ (Real.sin t)⁻¹) x) + C) {x | 0 < Real.sin x.fst} := by
  refine IsDualAntiderivOn.add_const (fun x hx ↦ ?_) C
  rw [Set.mem_ofPred_eq] at hx
  have hx0 : Real.sin x.fst ≠ 0 := hx.ne'
  have hsin : ∀ᶠ t in 𝓝 x.fst, Real.sin t ≠ 0 :=
    Real.continuous_sin.continuousAt.eventually_ne hx0
  set csc : ℝ → ℝ := fun t ↦ (Real.sin t)⁻¹
  have hcsc_diff : ∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ csc t :=
    hsin.mono fun _ ht ↦ (hasDerivAt_csc_of_sin_ne_zero ht).differentiableAt
  have hcsc_d : deriv csc =ᶠ[𝓝 x.fst]
      fun t ↦ -((Real.sin t)⁻¹ * (Real.cos t / Real.sin t)) :=
    hsin.mono fun _ ht ↦ (hasDerivAt_csc_of_sin_ne_zero ht).deriv
  have hcsc_diff' : DifferentiableAt ℝ (deriv csc) x.fst :=
    ((Real.differentiableAt_sin.inv hx0).mul
      (hasDerivAt_cot_of_sin_ne_zero hx0).differentiableAt).neg.congr_of_eventuallyEq hcsc_d
  rw [dualDeriv_neg (isDualDiffAt_dualLog_comp_dualLift hcsc_diff hcsc_diff' (inv_pos.mpr hx)),
    dualDeriv_dualLog_comp_dualLift hcsc_diff hcsc_diff' (inv_pos.mpr hx),
    dualDeriv_dualLift_csc hx0, mul_neg, ← mul_assoc,
    inv_mul_of_fst_ne_zero (by rw [dualLift_fst]; exact inv_ne_zero hx0), one_mul, neg_neg]

/-- Dual secant antiderivative:
`\int \sec(\widehat{x}) \, d\widehat{x} = \log(\sec(\widehat{x}) + \tan(\widehat{x})) + C`. -/
theorem isDualAntiderivOn_sec (C : DualNumber ℝ) :
    IsDualAntiderivOn (dualLift (fun t ↦ (Real.cos t)⁻¹))
      (fun x ↦ dualLog (dualLift (fun t ↦ (Real.cos t)⁻¹ + Real.tan t) x) + C)
      {x | Real.cos x.fst ≠ 0 ∧ 0 < (Real.cos x.fst)⁻¹ + Real.tan x.fst} := by
  refine IsDualAntiderivOn.add_const (fun x hx ↦ ?_) C
  rw [Set.mem_ofPred_eq] at hx
  rcases hx with ⟨hx0, hxpos⟩
  have hcos : ∀ᶠ t in 𝓝 x.fst, Real.cos t ≠ 0 :=
    Real.continuous_cos.continuousAt.eventually_ne hx0
  set sec : ℝ → ℝ := fun t ↦ (Real.cos t)⁻¹
  set g : ℝ → ℝ := fun t ↦ sec t + Real.tan t
  have hsec_diff : ∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ sec t :=
    hcos.mono fun _ ht ↦ (hasDerivAt_sec_of_cos_ne_zero ht).differentiableAt
  have htan_diff : ∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ Real.tan t :=
    hcos.mono fun _ ht ↦ (hasDerivAt_tan_of_cos_ne_zero ht).differentiableAt
  have hg_diff : ∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ g t :=
    (hsec_diff.and htan_diff).mono fun _ ⟨h1, h2⟩ ↦ h1.add h2
  have hg_d : deriv g =ᶠ[𝓝 x.fst] fun t ↦ (Real.cos t)⁻¹ * Real.tan t + (Real.cos t)⁻¹ ^ 2 :=
    hcos.mono fun _ ht ↦
      ((hasDerivAt_sec_of_cos_ne_zero ht).add (hasDerivAt_tan_of_cos_ne_zero ht)).deriv
  have hg_diff' : DifferentiableAt ℝ (deriv g) x.fst :=
    (((Real.differentiableAt_cos.inv hx0).mul htan_diff.self_of_nhds).add
      ((Real.differentiableAt_cos.inv hx0).pow 2)).congr_of_eventuallyEq hg_d
  have hg_split : ∀ᶠ t in 𝓝 x.fst,
      dualLift g (inl t + inr x.snd) =
        (fun y ↦ dualLift sec y + dualLift Real.tan y) (inl t + inr x.snd) :=
    (hsec_diff.and htan_diff).mono fun t ⟨h1, h2⟩ ↦ by
      dsimp only
      exact dualLift_add (x := inl t + inr x.snd) (by simpa using h1) (by simpa using h2)
  have hg_deriv : dualDeriv (dualLift g) x = dualLift sec x * dualLift g x := by
    rw [dualDeriv_congr_eventuallyEq (G := fun y ↦ dualLift sec y + dualLift Real.tan y) hg_split,
      dualDeriv_add (isDualDiffAt_dualLift hsec_diff
        (((Real.differentiableAt_cos.inv hx0).mul htan_diff.self_of_nhds).congr_of_eventuallyEq
          (hcos.mono fun _ ht ↦ (hasDerivAt_sec_of_cos_ne_zero ht).deriv)))
      (isDualDiffAt_dualLift htan_diff
        (((Real.differentiableAt_cos.inv hx0).pow 2).congr_of_eventuallyEq
          (hcos.mono fun _ ht ↦ (hasDerivAt_tan_of_cos_ne_zero ht).deriv))),
      dualDeriv_dualLift_sec hx0, dualDeriv_dualLift_tan hx0,
      dualLift_add hsec_diff.self_of_nhds htan_diff.self_of_nhds]
    ring
  rw [dualDeriv_dualLog_comp_dualLift hg_diff hg_diff' hxpos, hg_deriv, mul_left_comm,
    inv_mul_of_fst_ne_zero (by rw [dualLift_fst]; exact hxpos.ne'), mul_one]

/-- Dual cosecant antiderivative:
`\int \csc(\widehat{x}) \, d\widehat{x} = \log(\csc(\widehat{x}) - \cot(\widehat{x})) + C`. -/
theorem isDualAntiderivOn_csc (C : DualNumber ℝ) :
    IsDualAntiderivOn (dualLift (fun t ↦ (Real.sin t)⁻¹))
      (fun x ↦ dualLog (dualLift (fun t ↦ (Real.sin t)⁻¹ - Real.cos t / Real.sin t) x) + C)
      {x | Real.sin x.fst ≠ 0 ∧ 0 < (Real.sin x.fst)⁻¹ - Real.cos x.fst / Real.sin x.fst} := by
  refine IsDualAntiderivOn.add_const (fun x hx ↦ ?_) C
  rw [Set.mem_ofPred_eq] at hx
  rcases hx with ⟨hx0, hxpos⟩
  have hsin : ∀ᶠ t in 𝓝 x.fst, Real.sin t ≠ 0 :=
    Real.continuous_sin.continuousAt.eventually_ne hx0
  set csc : ℝ → ℝ := fun t ↦ (Real.sin t)⁻¹
  set cot : ℝ → ℝ := fun t ↦ Real.cos t / Real.sin t
  set g : ℝ → ℝ := fun t ↦ csc t - cot t
  have hcsc_diff : ∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ csc t :=
    hsin.mono fun _ ht ↦ (hasDerivAt_csc_of_sin_ne_zero ht).differentiableAt
  have hcot_diff : ∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ cot t :=
    hsin.mono fun _ ht ↦ (hasDerivAt_cot_of_sin_ne_zero ht).differentiableAt
  have hg_diff : ∀ᶠ t in 𝓝 x.fst, DifferentiableAt ℝ g t :=
    (hcsc_diff.and hcot_diff).mono fun _ ⟨h1, h2⟩ ↦ h1.sub h2
  have hg_d : deriv g =ᶠ[𝓝 x.fst]
      fun t ↦ -((Real.sin t)⁻¹ * (Real.cos t / Real.sin t)) - -((Real.sin t)⁻¹ ^ 2) :=
    hsin.mono fun _ ht ↦
      ((hasDerivAt_csc_of_sin_ne_zero ht).sub (hasDerivAt_cot_of_sin_ne_zero ht)).deriv
  have hg_diff' : DifferentiableAt ℝ (deriv g) x.fst :=
    (((Real.differentiableAt_sin.inv hx0).mul hcot_diff.self_of_nhds).neg.sub
      ((Real.differentiableAt_sin.inv hx0).pow 2).neg).congr_of_eventuallyEq hg_d
  have hg_split : ∀ᶠ t in 𝓝 x.fst,
      dualLift g (inl t + inr x.snd) =
        (fun y ↦ dualLift csc y - dualLift cot y) (inl t + inr x.snd) :=
    (hcsc_diff.and hcot_diff).mono fun t ⟨h1, h2⟩ ↦ by
      dsimp only
      exact dualLift_sub (x := inl t + inr x.snd) (by simpa using h1) (by simpa using h2)
  have hg_deriv : dualDeriv (dualLift g) x = dualLift csc x * dualLift g x := by
    rw [dualDeriv_congr_eventuallyEq (G := fun y ↦ dualLift csc y - dualLift cot y) hg_split,
      dualDeriv_sub (isDualDiffAt_dualLift hcsc_diff
        (((Real.differentiableAt_sin.inv hx0).mul hcot_diff.self_of_nhds).neg.congr_of_eventuallyEq
          (hsin.mono fun _ ht ↦ (hasDerivAt_csc_of_sin_ne_zero ht).deriv)))
      (isDualDiffAt_dualLift hcot_diff
        (((Real.differentiableAt_sin.inv hx0).pow 2).neg.congr_of_eventuallyEq
          (hsin.mono fun _ ht ↦ (hasDerivAt_cot_of_sin_ne_zero ht).deriv))),
      dualDeriv_dualLift_csc hx0, dualDeriv_dualLift_cot hx0,
      dualLift_sub hcsc_diff.self_of_nhds hcot_diff.self_of_nhds]
    ring
  rw [dualDeriv_dualLog_comp_dualLift hg_diff hg_diff' hxpos, hg_deriv, mul_left_comm,
    inv_mul_of_fst_ne_zero (by rw [dualLift_fst]; exact hxpos.ne'), mul_one]

/-- Linearity (addition) of dual antiderivatives:
`\int (c_1 F + c_2 G)(\widehat{x}) \, d\widehat{x} =`
`c_1 \int F(\widehat{x}) \, d\widehat{x} + c_2 \int G(\widehat{x}) \, d\widehat{x}`. -/
theorem isDualAntiderivOn_linear_add {F G f g : DualNumber ℝ → DualNumber ℝ}
    {U : Set (DualNumber ℝ)} (c₁ c₂ : ℝ)
    (hf : ∀ x ∈ U, IsDualDiffAt f x) (hg : ∀ x ∈ U, IsDualDiffAt g x)
    (hF : IsDualAntiderivOn F f U) (hG : IsDualAntiderivOn G g U) :
    IsDualAntiderivOn (fun x ↦ inl c₁ * F x + inl c₂ * G x)
      (fun x ↦ inl c₁ * f x + inl c₂ * g x) U := by
  intro x hx
  rw [dualDeriv_linear_add c₁ c₂ (hf x hx) (hg x hx), hF x hx, hG x hx]

/-- Linearity (subtraction) of dual antiderivatives:
`\int (c_1 F - c_2 G)(\widehat{x}) \, d\widehat{x} =`
`c_1 \int F(\widehat{x}) \, d\widehat{x} - c_2 \int G(\widehat{x}) \, d\widehat{x}`. -/
theorem isDualAntiderivOn_linear_sub {F G f g : DualNumber ℝ → DualNumber ℝ}
    {U : Set (DualNumber ℝ)} (c₁ c₂ : ℝ)
    (hf : ∀ x ∈ U, IsDualDiffAt f x) (hg : ∀ x ∈ U, IsDualDiffAt g x)
    (hF : IsDualAntiderivOn F f U) (hG : IsDualAntiderivOn G g U) :
    IsDualAntiderivOn (fun x ↦ inl c₁ * F x - inl c₂ * G x)
      (fun x ↦ inl c₁ * f x - inl c₂ * g x) U := by
  intro x hx
  rw [dualDeriv_linear_sub c₁ c₂ (hf x hx) (hg x hx), hF x hx, hG x hx]

/-- Integration by parts for dual antiderivatives:
`\int (F(\widehat{x}) g(\widehat{x})) \, d\widehat{x} =`
`F(\widehat{x}) G(\widehat{x}) - \int (F'(\widehat{x}) G(\widehat{x})) \, d\widehat{x}`,
where `G' = g` and `H' = F' \cdot G` on `U`. -/
theorem isDualAntiderivOn_mul_by_parts {F g G H : DualNumber ℝ → DualNumber ℝ}
    {U : Set (DualNumber ℝ)}
    (hF : ∀ x ∈ U, IsDualDiffAt F x) (hG : ∀ x ∈ U, IsDualDiffAt G x)
    (hH : ∀ x ∈ U, IsDualDiffAt H x)
    (hGg : IsDualAntiderivOn g G U)
    (hHFG : IsDualAntiderivOn (fun x ↦ dualDeriv F x * G x) H U) :
    IsDualAntiderivOn (fun x ↦ F x * g x) (fun x ↦ F x * G x - H x) U := by
  intro x hx
  rw [dualDeriv_sub ((hF x hx).mul (hG x hx)) (hH x hx),
    dualDeriv_mul (hF x hx) (hG x hx), hGg x hx, hHFG x hx]
  ring

end Papers.arxiv_2507_19501

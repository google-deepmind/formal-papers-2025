module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Barker, Le Xuan Dong, Vu Trong
   Luong, Nguyen Duong Toan, "Traveling waves in nonclassical diffusion equations",
   arXiv:2510.22349, https://arxiv.org/abs/2510.22349. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.CenterManifoldReduction.WeightedSpace.Basic
public import Papers.arxiv_2510_22349.GreensKernel

import PaperLib.Dynamics.CenterManifoldReduction.WeightedSpace.HyperbolicGreen
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Section 3 (Part II): Weighted Invertibility of the Linear Profile Operator `L`

This module formalizes the weighted Banach space invertibility of the third-order linear
differential operator `L = c d³/dt³ + D d²/dt² - c d/dt - β` from Section 3 of Barker, Dong, Luong,
and Toan, "Traveling waves in nonclassical diffusion equations" (`arXiv:2510.22349`):

1. **Exponentially weighted spaces**: `B_mu`, `MemBC3_mu`, `BC3_mu` (normed by the weighted `C^3`
   supremum norm via `BC3_mu.toJet`), and the bounded linear operator
   `diffOpWeighted : BC3_mu μ →ₗ[ℝ] B_mu μ` (`diffOpWeightedL : BC3_mu μ →L[ℝ] B_mu μ`).
2. **Invertibility and boundedness on `B_μ`**: via factorization of `L` into three first-order
   hyperbolic operators and exponential dichotomies, `diffOp_bijective_weighted` proves that
   `diffOpWeighted c D β μ` is bijective whenever `0 ≤ μ < min |Re λ|`, with bounded linear
   inverse `diffOpInvWeighted` (`diffOpInvWeighted_bounded`, `diffOpInvWeightedL`).
3. **Green's function convolution representation**: when `charPoly c D β` has three distinct real
   roots `λ₁ < λ₂ < 0 < λ₃`, `diffOpInvWeighted_eq_greenConvolution` identifies
   `(diffOpInvWeighted c D β μ _ _ h)(t) = ∫ s, greenKernel c λ₁ λ₂ λ₃ (t - s) * h s`.

## Main declarations

* `Papers.arxiv_2510_22349.B_mu`, `Papers.arxiv_2510_22349.MemBC3_mu`,
  `Papers.arxiv_2510_22349.BC3_mu`, `Papers.arxiv_2510_22349.BC3_mu.toJet`,
  `Papers.arxiv_2510_22349.memBCk_three_memBC3_mu`,
  `Papers.arxiv_2510_22349.diffOpWeighted`, `Papers.arxiv_2510_22349.diffOpWeightedL`.
* `Papers.arxiv_2510_22349.spectralGap_lt_abs_re`, `Papers.arxiv_2510_22349.spectralGap_zero`,
  `Papers.arxiv_2510_22349.spectralGap_of_three_roots`.
* `Papers.arxiv_2510_22349.diffOp_bijective_weighted`,
  `Papers.arxiv_2510_22349.diffOpInvWeighted`,
  `Papers.arxiv_2510_22349.diffOpInvWeightedL`,
  `Papers.arxiv_2510_22349.diffOpInvWeighted_left_inv`,
  `Papers.arxiv_2510_22349.diffOpInvWeighted_right_inv`,
  `Papers.arxiv_2510_22349.diffOpInvWeighted_bounded`,
  `Papers.arxiv_2510_22349.diffOpInvWeighted_eq_greenConvolution`.

## Source correspondence

* Section 3 (*Main Results*, lines 712–727 and lines 811–869),
  `Traveling_waves_in_nonclassical_diffusion_equations.tex`:
  * Weighted Banach spaces `B_μ`, `BC^3_μ`, bijectivity and bounded invertibility of `L`:
    `B_mu`, `MemBC3_mu`, `BC3_mu`, `diffOpWeighted`, `diffOpWeightedL`,
    `diffOp_bijective_weighted`, `diffOpInvWeighted`, `diffOpInvWeightedL`,
    `diffOpInvWeighted_bounded`.
  * Green's function representation of `L⁻¹`: `diffOpInvWeighted_eq_greenConvolution`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_22349

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Interval Topology

/-! ### 5. Weighted spaces `B_μ`, `BC^3_μ`, and invertibility of `L` -/

section WeightedInvertibility

open scoped BoundedContinuousFunction

/-- Exponentially weighted continuous function space `B_μ = C_μ(ℝ, ℝ)`
  (`Dynamics.ExpWeightedMap`). -/
abbrev B_mu (μ : ℝ) : Type := Dynamics.ExpWeightedMap μ ℝ

/-- Membership predicate for `BC^3_μ(ℝ)`: `ϕ` is `C^3` and `ϕ, ϕ', ϕ'', ϕ'''` all belong to
`Dynamics.MemExpWeighted μ`. -/
@[expose] def MemBC3_mu (μ : ℝ) (ϕ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 3 ϕ ∧
  Dynamics.MemExpWeighted μ ϕ ∧
  Dynamics.MemExpWeighted μ (deriv ϕ) ∧
  Dynamics.MemExpWeighted μ (iteratedDeriv 2 ϕ) ∧
  Dynamics.MemExpWeighted μ (iteratedDeriv 3 ϕ)

/-- Definitional expansion of `MemBC3_mu`. -/
theorem memBC3_mu_def (μ : ℝ) (ϕ : ℝ → ℝ) :
    MemBC3_mu μ ϕ = (ContDiff ℝ 3 ϕ ∧
      Dynamics.MemExpWeighted μ ϕ ∧
      Dynamics.MemExpWeighted μ (deriv ϕ) ∧
      Dynamics.MemExpWeighted μ (iteratedDeriv 2 ϕ) ∧
      Dynamics.MemExpWeighted μ (iteratedDeriv 3 ϕ)) :=
  rfl

/-- Characterization of `MemBC3_mu`. -/
@[simp, grind =]
theorem memBC3_mu_iff (μ : ℝ) (ϕ : ℝ → ℝ) :
    MemBC3_mu μ ϕ ↔ ContDiff ℝ 3 ϕ ∧
      Dynamics.MemExpWeighted μ ϕ ∧
      Dynamics.MemExpWeighted μ (deriv ϕ) ∧
      Dynamics.MemExpWeighted μ (iteratedDeriv 2 ϕ) ∧
      Dynamics.MemExpWeighted μ (iteratedDeriv 3 ϕ) :=
  Iff.rfl

lemma memBC3_mu_zero (μ : ℝ) : MemBC3_mu μ (0 : ℝ → ℝ) := by
  refine ⟨contDiff_zero_fun, Dynamics.memExpWeighted_zero μ, ?_, ?_, ?_⟩
  · have h1 : deriv (0 : ℝ → ℝ) = 0 := funext fun x ↦ deriv_const x (0 : ℝ)
    rw [h1]; exact Dynamics.memExpWeighted_zero μ
  · have h2 : iteratedDeriv 2 (0 : ℝ → ℝ) = 0 := funext fun _ ↦ by simp
    rw [h2]; exact Dynamics.memExpWeighted_zero μ
  · have h3 : iteratedDeriv 3 (0 : ℝ → ℝ) = 0 := funext fun _ ↦ by simp
    rw [h3]; exact Dynamics.memExpWeighted_zero μ

lemma memBC3_mu_neg {μ : ℝ} {ϕ : ℝ → ℝ} (h : MemBC3_mu μ ϕ) :
    MemBC3_mu μ (-ϕ) := by
  refine ⟨h.1.neg, h.2.1.neg, ?_, ?_, ?_⟩
  · simpa [deriv_neg] using h.2.2.1.neg
  · have h2 : iteratedDeriv 2 (-ϕ) = -iteratedDeriv 2 ϕ := funext fun x ↦ iteratedDeriv_neg 2 ϕ x
    rw [h2]; exact h.2.2.2.1.neg
  · have h3 : iteratedDeriv 3 (-ϕ) = -iteratedDeriv 3 ϕ := funext fun x ↦ iteratedDeriv_neg 3 ϕ x
    rw [h3]; exact h.2.2.2.2.neg

lemma memBC3_mu_add {μ : ℝ} {ϕ ψ : ℝ → ℝ}
    (hϕ : MemBC3_mu μ ϕ) (hψ : MemBC3_mu μ ψ) : MemBC3_mu μ (ϕ + ψ) := by
  refine ⟨hϕ.1.add hψ.1, hϕ.2.1.add hψ.2.1, ?_, ?_, ?_⟩
  · have h1 : deriv (ϕ + ψ) = deriv ϕ + deriv ψ :=
      funext fun x ↦ deriv_add (hϕ.1.differentiable (by norm_num) x)
        (hψ.1.differentiable (by norm_num) x)
    rw [h1]; exact hϕ.2.2.1.add hψ.2.2.1
  · have h2 : iteratedDeriv 2 (ϕ + ψ) = iteratedDeriv 2 ϕ + iteratedDeriv 2 ψ :=
      funext fun x ↦ iteratedDeriv_add (hϕ.1.contDiffAt.of_le (by norm_num))
        (hψ.1.contDiffAt.of_le (by norm_num))
    rw [h2]; exact hϕ.2.2.2.1.add hψ.2.2.2.1
  · have h3 : iteratedDeriv 3 (ϕ + ψ) = iteratedDeriv 3 ϕ + iteratedDeriv 3 ψ :=
      funext fun x ↦ iteratedDeriv_add hϕ.1.contDiffAt hψ.1.contDiffAt
    rw [h3]; exact hϕ.2.2.2.2.add hψ.2.2.2.2

private lemma iteratedDeriv_two_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → F) (x : ℝ) : iteratedDeriv 2 g x = deriv (deriv g) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma iteratedDeriv_three_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : ℝ → F) (x : ℝ) : iteratedDeriv 3 g x = deriv (iteratedDeriv 2 g) x :=
  congrFun (@iteratedDeriv_succ ℝ _ F _ _ 2 g) x

lemma memBC3_mu_smul {μ : ℝ} (a : ℝ) {ϕ : ℝ → ℝ} (hϕ : MemBC3_mu μ ϕ) :
    MemBC3_mu μ (a • ϕ) := by
  have h1 : deriv (a • ϕ) = a • deriv ϕ :=
    funext fun x ↦ deriv_const_smul a (hϕ.1.differentiable (by norm_num) x)
  have h2 : iteratedDeriv 2 (a • ϕ) = a • iteratedDeriv 2 ϕ :=
    funext fun _ ↦ iteratedDeriv_const_smul_field a ϕ
  have h3 : iteratedDeriv 3 (a • ϕ) = a • iteratedDeriv 3 ϕ :=
    funext fun _ ↦ iteratedDeriv_const_smul_field a ϕ
  exact ⟨hϕ.1.const_smul a, hϕ.2.1.smul a,
    h1 ▸ hϕ.2.2.1.smul a, h2 ▸ hϕ.2.2.2.1.smul a, h3 ▸ hϕ.2.2.2.2.smul a⟩

/-- Weighted space `BC^3_μ(ℝ)` of `C^3` functions whose derivatives up to order `3` have
exponential growth rate at most `μ`. -/
@[expose] def BC3_mu (μ : ℝ) : Type := {ϕ : ℝ → ℝ // MemBC3_mu μ ϕ}

/-- Construct an element of `BC3_mu μ` from a function and a `MemBC3_mu μ` proof. -/
@[expose] def BC3_mu.mk (μ : ℝ) (ϕ : ℝ → ℝ) (hϕ : MemBC3_mu μ ϕ) : BC3_mu μ := ⟨ϕ, hϕ⟩

instance (μ : ℝ) : FunLike (BC3_mu μ) ℝ ℝ where
  coe u := u.1
  coe_injective u v h := by cases u; cases v; congr

instance (μ : ℝ) : ContinuousMapClass (BC3_mu μ) ℝ ℝ where
  map_continuous u := u.2.1.continuous

/-- Extensionality for `BC3_mu μ`. -/
@[ext]
theorem BC3_mu.ext {μ : ℝ} {u v : BC3_mu μ} (h : ∀ t : ℝ, u t = v t) : u = v :=
  DFunLike.ext u v h

/-- Coercion of `BC3_mu.mk` equals the underlying function. -/
@[simp]
theorem BC3_mu.coe_mk (μ : ℝ) (ϕ : ℝ → ℝ) (hϕ : MemBC3_mu μ ϕ) :
    ⇑(BC3_mu.mk μ ϕ hϕ) = ϕ :=
  rfl

/-- Pointwise evaluation of `BC3_mu.mk`. -/
@[simp, grind =]
theorem BC3_mu.mk_apply (μ : ℝ) (ϕ : ℝ → ℝ) (hϕ : MemBC3_mu μ ϕ) (t : ℝ) :
    BC3_mu.mk μ ϕ hϕ t = ϕ t :=
  rfl

instance (μ : ℝ) : Zero (BC3_mu μ) := ⟨⟨0, memBC3_mu_zero μ⟩⟩
instance (μ : ℝ) : Neg (BC3_mu μ) := ⟨fun u ↦ ⟨-u, memBC3_mu_neg u.2⟩⟩
instance (μ : ℝ) : Add (BC3_mu μ) := ⟨fun u v ↦ ⟨u + v, memBC3_mu_add u.2 v.2⟩⟩
instance (μ : ℝ) : Sub (BC3_mu μ) := ⟨fun u v ↦ ⟨u - v,
  sub_eq_add_neg (u : ℝ → ℝ) v ▸ memBC3_mu_add u.2 (memBC3_mu_neg v.2)⟩⟩
instance (μ : ℝ) : SMul ℝ (BC3_mu μ) := ⟨fun a u ↦ ⟨a • u, memBC3_mu_smul a u.2⟩⟩

/-- Pointwise evaluation of `0` in `BC3_mu μ`. -/
theorem BC3_mu.zero_apply (μ : ℝ) (t : ℝ) : (0 : BC3_mu μ) t = 0 := rfl
@[simp, grind =] theorem BC3_mu.neg_apply {μ : ℝ} (u : BC3_mu μ) (t : ℝ) : (-u) t = -u t := rfl
@[simp, grind =] theorem BC3_mu.add_apply {μ : ℝ} (u v : BC3_mu μ) (t : ℝ) :
    (u + v) t = u t + v t := rfl
@[simp, grind =] theorem BC3_mu.sub_apply {μ : ℝ} (u v : BC3_mu μ) (t : ℝ) :
    (u - v) t = u t - v t := rfl
@[simp, grind =] theorem BC3_mu.smul_apply {μ : ℝ} (a : ℝ) (u : BC3_mu μ) (t : ℝ) :
    (a • u) t = a * u t := rfl

instance (μ : ℝ) : AddCommGroup (BC3_mu μ) where
  add_assoc u v w := by ext t; simp [add_assoc]
  zero_add u := by ext t; change (0 : BC3_mu μ) t + u t = u t; rw [BC3_mu.zero_apply, zero_add]
  add_zero u := by ext t; change u t + (0 : BC3_mu μ) t = u t; rw [BC3_mu.zero_apply, add_zero]
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel u := by
    ext t; change (-u) t + u t = (0 : BC3_mu μ) t
    rw [BC3_mu.neg_apply, BC3_mu.zero_apply, neg_add_cancel]
  add_comm u v := by ext t; simp [add_comm]
  sub_eq_add_neg u v := by ext t; simp [sub_eq_add_neg]

instance (μ : ℝ) : Module ℝ (BC3_mu μ) where
  one_smul u := by ext t; simp
  mul_smul a b u := by ext t; simp [mul_assoc]
  smul_zero a := by
    ext t; change a * (0 : BC3_mu μ) t = (0 : BC3_mu μ) t
    rw [BC3_mu.zero_apply, mul_zero]
  smul_add a u v := by ext t; simp [mul_add]
  add_smul a b u := by ext t; simp [add_mul]
  zero_smul u := by
    ext t; change (0 : ℝ) * u t = (0 : BC3_mu μ) t
    rw [BC3_mu.zero_apply, zero_mul]

/-- Embedding of `BC3_mu μ` into `B_mu μ`. -/
def BC3_mu.toB_mu {μ : ℝ} (u : BC3_mu μ) : B_mu μ :=
  ⟨u, u.2.2.1.1, u.2.2.1.2⟩

/-- Pointwise evaluation of `BC3_mu.toB_mu`. -/
@[simp, grind =]
theorem BC3_mu.toB_mu_apply {μ : ℝ} (u : BC3_mu μ) (t : ℝ) : u.toB_mu t = u t := by rfl

/-- First-derivative component of `u : BC3_mu μ` in `B_mu μ`. -/
def BC3_mu.derivBmu {μ : ℝ} (u : BC3_mu μ) : B_mu μ :=
  ⟨deriv u, u.2.2.2.1.1, u.2.2.2.1.2⟩

/-- Pointwise evaluation of `BC3_mu.derivBmu`. -/
@[simp, grind =]
theorem BC3_mu.derivBmu_apply {μ : ℝ} (u : BC3_mu μ) (t : ℝ) :
    u.derivBmu t = deriv u t := by rfl

/-- Second-derivative component of `u : BC3_mu μ` in `B_mu μ`. -/
def BC3_mu.iteratedDeriv2Bmu {μ : ℝ} (u : BC3_mu μ) : B_mu μ :=
  ⟨iteratedDeriv 2 u, u.2.2.2.2.1.1, u.2.2.2.2.1.2⟩

/-- Pointwise evaluation of `BC3_mu.iteratedDeriv2Bmu`. -/
@[simp, grind =]
theorem BC3_mu.iteratedDeriv2Bmu_apply {μ : ℝ} (u : BC3_mu μ) (t : ℝ) :
    u.iteratedDeriv2Bmu t = iteratedDeriv 2 u t := by rfl

/-- Third-derivative component of `u : BC3_mu μ` in `B_mu μ`. -/
def BC3_mu.iteratedDeriv3Bmu {μ : ℝ} (u : BC3_mu μ) : B_mu μ :=
  ⟨iteratedDeriv 3 u, u.2.2.2.2.2.1, u.2.2.2.2.2.2⟩

/-- Pointwise evaluation of `BC3_mu.iteratedDeriv3Bmu`. -/
@[simp, grind =]
theorem BC3_mu.iteratedDeriv3Bmu_apply {μ : ℝ} (u : BC3_mu μ) (t : ℝ) :
    u.iteratedDeriv3Bmu t = iteratedDeriv 3 u t := by rfl

/-- Linear jet embedding `u ↦ (u, u', u'', u''')` from `BC3_mu μ` into `Fin 4 → B_mu μ`. -/
noncomputable def BC3_mu.toJet (μ : ℝ) : BC3_mu μ →ₗ[ℝ] (Fin 4 → B_mu μ) where
  toFun u := ![u.toB_mu, u.derivBmu, u.iteratedDeriv2Bmu, u.iteratedDeriv3Bmu]
  map_add' u v := by
    ext i t
    fin_cases i
    · change (u + v) t = u t + v t; rfl
    · change deriv (⇑u + ⇑v) t = deriv u t + deriv v t
      exact deriv_add (u.2.1.differentiable (by norm_num) t) (v.2.1.differentiable (by norm_num) t)
    · change iteratedDeriv 2 (⇑u + ⇑v) t = iteratedDeriv 2 u t + iteratedDeriv 2 v t
      exact iteratedDeriv_add (u.2.1.contDiffAt.of_le (by norm_num))
        (v.2.1.contDiffAt.of_le (by norm_num))
    · change iteratedDeriv 3 (⇑u + ⇑v) t = iteratedDeriv 3 u t + iteratedDeriv 3 v t
      exact iteratedDeriv_add u.2.1.contDiffAt v.2.1.contDiffAt
  map_smul' a u := by
    ext i t
    fin_cases i
    · change (a • u) t = a * u t; rfl
    · change deriv (a • ⇑u) t = a * deriv u t
      exact deriv_const_smul a (u.2.1.differentiable (by norm_num) t)
    · change iteratedDeriv 2 (a • ⇑u) t = a * iteratedDeriv 2 u t
      exact iteratedDeriv_const_smul_field a (u : ℝ → ℝ)
    · change iteratedDeriv 3 (a • ⇑u) t = a * iteratedDeriv 3 u t
      exact iteratedDeriv_const_smul_field a (u : ℝ → ℝ)

theorem BC3_mu.toJet_injective {μ : ℝ} : Function.Injective (BC3_mu.toJet μ) := by
  intro u v huv
  ext t
  exact congrArg (fun x : Fin 4 → B_mu μ ↦ x 0 t) huv

noncomputable instance (μ : ℝ) : NormedAddCommGroup (BC3_mu μ) :=
  NormedAddCommGroup.induced (BC3_mu μ) (Fin 4 → B_mu μ) (BC3_mu.toJet μ) BC3_mu.toJet_injective

noncomputable instance (μ : ℝ) : NormedSpace ℝ (BC3_mu μ) where
  norm_smul_le a u := by
    change ‖BC3_mu.toJet μ (a • u)‖ ≤ ‖a‖ * ‖BC3_mu.toJet μ u‖
    rw [map_smul, norm_smul]

/-- Definition of the `BC^3_μ` norm as `max_{0 ≤ j ≤ 3} ‖iteratedDeriv j u‖_μ`. -/
theorem BC3_mu.norm_def {μ : ℝ} (u : BC3_mu μ) : ‖u‖ = ‖BC3_mu.toJet μ u‖ := rfl

theorem BC3_mu.norm_toB_mu_le {μ : ℝ} (u : BC3_mu μ) : ‖u.toB_mu‖ ≤ ‖u‖ :=
  norm_le_pi_norm (BC3_mu.toJet μ u) 0

theorem BC3_mu.norm_derivBmu_le {μ : ℝ} (u : BC3_mu μ) : ‖u.derivBmu‖ ≤ ‖u‖ :=
  norm_le_pi_norm (BC3_mu.toJet μ u) 1

theorem BC3_mu.norm_iteratedDeriv2Bmu_le {μ : ℝ} (u : BC3_mu μ) :
    ‖u.iteratedDeriv2Bmu‖ ≤ ‖u‖ :=
  norm_le_pi_norm (BC3_mu.toJet μ u) 2

theorem BC3_mu.norm_iteratedDeriv3Bmu_le {μ : ℝ} (u : BC3_mu μ) :
    ‖u.iteratedDeriv3Bmu‖ ≤ ‖u‖ :=
  norm_le_pi_norm (BC3_mu.toJet μ u) 3

theorem BC3_mu.norm_le_iff {μ : ℝ} (u : BC3_mu μ) {r : ℝ} (hr : 0 ≤ r) :
    ‖u‖ ≤ r ↔ ‖u.toB_mu‖ ≤ r ∧ ‖u.derivBmu‖ ≤ r ∧
      ‖u.iteratedDeriv2Bmu‖ ≤ r ∧ ‖u.iteratedDeriv3Bmu‖ ≤ r := by
  rw [BC3_mu.norm_def, pi_norm_le_iff_of_nonneg hr]
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun h i ↦ ?_⟩
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

/-- Any function in `BC^k` for `k ≥ 3` belongs to `MemBC3_mu μ` for `μ ≥ 0`. -/
lemma memBCk_three_memBC3_mu {μ : ℝ} (hμ : 0 ≤ μ) {ϕ : ℝ → ℝ} (hϕ : MemBCk 3 ϕ) :
    MemBC3_mu μ ϕ := by
  have hmem : ∀ j ≤ 3, Dynamics.MemExpWeighted μ (iteratedDeriv j ϕ) := by
    intro j hj
    obtain ⟨C, hC⟩ := hϕ.2 j hj
    refine ⟨(hϕ.1.continuous_iteratedDeriv j (by exact_mod_cast hj)), C, fun t ↦ ?_⟩
    have hexp : Real.exp (-μ * |t|) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg t])
    have hnorm : ‖iteratedDeriv j ϕ t‖ ≤ C := hC ⟨t, rfl⟩
    nlinarith [norm_nonneg (iteratedDeriv j ϕ t), Real.exp_pos (-μ * |t|)]
  refine ⟨hϕ.1, by simpa using hmem 0 (by norm_num), ?_, hmem 2 (by norm_num), hmem 3 le_rfl⟩
  simpa [iteratedDeriv_one] using hmem 1 (by norm_num)

/-- The differential operator `L = c d³/dt³ + D d²/dt² - c d/dt - β` as a linear map
`BC3_mu μ →ₗ[ℝ] B_mu μ`. -/
noncomputable def diffOpWeighted (c D β μ : ℝ) : BC3_mu μ →ₗ[ℝ] B_mu μ where
  toFun u :=
    let hw0 : Dynamics.MemExpWeighted μ
        (c • iteratedDeriv 3 u + D • iteratedDeriv 2 u - c • deriv u - β • (u : ℝ → ℝ)) :=
      (((u.2.2.2.2.2.smul c).add (u.2.2.2.2.1.smul D)).sub (u.2.2.2.1.smul c)).sub
        (u.2.2.1.smul β)
    have heq : (c • iteratedDeriv 3 u + D • iteratedDeriv 2 u - c • deriv u - β • (u : ℝ → ℝ)) =
        diffOp c D β u := funext fun t ↦ by simp [diffOp_apply]
    ⟨diffOp c D β u, heq ▸ hw0.1, heq ▸ hw0.2⟩
  map_add' u v := by
    ext t
    simp only [Dynamics.ExpWeightedMap.coe_mk, Dynamics.ExpWeightedMap.add_apply, diffOp_apply,
      BC3_mu.add_apply]
    have h1 : deriv (⇑u + ⇑v) t = deriv u t + deriv v t :=
      deriv_add (u.2.1.differentiable (by norm_num) t) (v.2.1.differentiable (by norm_num) t)
    have h2 : iteratedDeriv 2 (⇑u + ⇑v) t = iteratedDeriv 2 u t + iteratedDeriv 2 v t :=
      iteratedDeriv_add (u.2.1.contDiffAt.of_le (by norm_num))
        (v.2.1.contDiffAt.of_le (by norm_num))
    have h3 : iteratedDeriv 3 (⇑u + ⇑v) t = iteratedDeriv 3 u t + iteratedDeriv 3 v t :=
      iteratedDeriv_add u.2.1.contDiffAt v.2.1.contDiffAt
    change c * iteratedDeriv 3 (⇑u + ⇑v) t + D * iteratedDeriv 2 (⇑u + ⇑v) t -
        c * deriv (⇑u + ⇑v) t - β * (u t + v t) = _
    rw [h1, h2, h3]
    ring
  map_smul' a u := by
    ext t
    simp only [Dynamics.ExpWeightedMap.coe_mk, RingHom.id_apply,
      Dynamics.ExpWeightedMap.smul_apply, smul_eq_mul, diffOp_apply, BC3_mu.smul_apply]
    have h1 : deriv (a • ⇑u) t = a * deriv u t :=
      deriv_const_smul a (u.2.1.differentiable (by norm_num) t)
    have h2 : iteratedDeriv 2 (a • ⇑u) t = a * iteratedDeriv 2 u t :=
      iteratedDeriv_const_smul_field a (u : ℝ → ℝ)
    have h3 : iteratedDeriv 3 (a • ⇑u) t = a * iteratedDeriv 3 u t :=
      iteratedDeriv_const_smul_field a (u : ℝ → ℝ)
    change c * iteratedDeriv 3 (a • ⇑u) t + D * iteratedDeriv 2 (a • ⇑u) t -
        c * deriv (a • ⇑u) t - β * (a * u t) = _
    rw [h1, h2, h3]
    ring

/-- Pointwise evaluation of `diffOpWeighted`. -/
@[simp, grind =]
theorem diffOpWeighted_apply (c D β μ : ℝ) (u : BC3_mu μ) (t : ℝ) :
    diffOpWeighted c D β μ u t = diffOp c D β u t := by
  rfl

/-- `diffOpWeighted` is bounded with respect to the `BC^3_μ` norm. -/
theorem diffOpWeighted_bounded (c D β μ : ℝ) (u : BC3_mu μ) :
    ‖diffOpWeighted c D β μ u‖ ≤ (|c| + |D| + |c| + |β|) * ‖u‖ := by
  have heq : diffOpWeighted c D β μ u =
      c • u.iteratedDeriv3Bmu + D • u.iteratedDeriv2Bmu - c • u.derivBmu - β • u.toB_mu := by
    ext t
    simp only [diffOpWeighted_apply, diffOp_apply, Dynamics.ExpWeightedMap.sub_apply,
      Dynamics.ExpWeightedMap.add_apply, Dynamics.ExpWeightedMap.smul_apply, smul_eq_mul,
      BC3_mu.iteratedDeriv3Bmu_apply, BC3_mu.iteratedDeriv2Bmu_apply,
      BC3_mu.derivBmu_apply, BC3_mu.toB_mu_apply]
  rw [heq]
  have h3 := u.norm_iteratedDeriv3Bmu_le
  have h2 := u.norm_iteratedDeriv2Bmu_le
  have h1 := u.norm_derivBmu_le
  have h0 := u.norm_toB_mu_le
  have htri : ‖c • u.iteratedDeriv3Bmu + D • u.iteratedDeriv2Bmu - c • u.derivBmu - β • u.toB_mu‖ ≤
      ‖c • u.iteratedDeriv3Bmu‖ + ‖D • u.iteratedDeriv2Bmu‖ + ‖c • u.derivBmu‖ +
        ‖β • u.toB_mu‖ := by
    linarith [norm_sub_le (c • u.iteratedDeriv3Bmu + D • u.iteratedDeriv2Bmu - c • u.derivBmu)
        (β • u.toB_mu),
      norm_sub_le (c • u.iteratedDeriv3Bmu + D • u.iteratedDeriv2Bmu) (c • u.derivBmu),
      norm_add_le (c • u.iteratedDeriv3Bmu) (D • u.iteratedDeriv2Bmu)]
  calc ‖c • u.iteratedDeriv3Bmu + D • u.iteratedDeriv2Bmu - c • u.derivBmu - β • u.toB_mu‖
      ≤ ‖c • u.iteratedDeriv3Bmu‖ + ‖D • u.iteratedDeriv2Bmu‖ + ‖c • u.derivBmu‖ +
          ‖β • u.toB_mu‖ := htri
    _ = |c| * ‖u.iteratedDeriv3Bmu‖ + |D| * ‖u.iteratedDeriv2Bmu‖ +
          |c| * ‖u.derivBmu‖ + |β| * ‖u.toB_mu‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ |c| * ‖u‖ + |D| * ‖u‖ + |c| * ‖u‖ + |β| * ‖u‖ := by gcongr
    _ = (|c| + |D| + |c| + |β|) * ‖u‖ := by ring

/-- `diffOpWeighted` as a bounded continuous linear operator `BC3_mu μ →L[ℝ] B_mu μ`. -/
noncomputable def diffOpWeightedL (c D β μ : ℝ) : BC3_mu μ →L[ℝ] B_mu μ :=
  (diffOpWeighted c D β μ).mkContinuous (|c| + |D| + |c| + |β|)
    (diffOpWeighted_bounded c D β μ)

/-- Evaluation of `diffOpWeightedL` agrees with `diffOpWeighted`. -/
@[simp, grind =]
theorem diffOpWeightedL_apply (c D β μ : ℝ) (u : BC3_mu μ) :
    diffOpWeightedL c D β μ u = diffOpWeighted c D β μ u := by
  rfl

private lemma exp_mulCLM (ρ : ℂ) (t : ℝ) (w : ℂ) :
    NormedSpace.exp (t • ContinuousLinearMap.mul ℝ ℂ ρ) w = Complex.exp ((t : ℂ) * ρ) * w := by
  let A : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ ρ
  let ψ : ℝ → ℂ := fun u ↦ NormedSpace.exp (u • (-A)) (Complex.exp ((u : ℂ) * ρ) * w)
  have hcomm (u : ℝ) : Commute (u • (-A)) A := by
    ext z; simp [A]
  have hψ : ∀ u : ℝ, HasDerivAt ψ 0 u := fun u ↦ by
    have hexpA := hasDerivAt_exp_smul_const' (-A) u
    have hcexp : HasDerivAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * ρ) * w)
        (ρ * (Complex.exp ((u : ℂ) * ρ) * w)) u := by
      have hg : HasDerivAt (fun z : ℂ ↦ z * ρ) (1 * ρ) (u : ℂ) :=
        (hasDerivAt_id (u : ℂ)).mul_const ρ
      have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (z * ρ))
          (Complex.exp ((u : ℂ) * ρ) * (1 * ρ)) (u : ℂ) :=
        ((Complex.hasDerivAt_exp ((u : ℂ) * ρ)).comp (u : ℂ) hg).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      have h2 := h1.comp_ofReal.mul_const w
      convert h2 using 1
      ring
    refine (hexpA.clm_apply hcexp).congr_deriv ?_
    have hcomm_apply : NormedSpace.exp (u • (-A)) (ρ * (Complex.exp ((u : ℂ) * ρ) * w)) =
        A (NormedSpace.exp (u • (-A)) (Complex.exp ((u : ℂ) * ρ) * w)) := by
      change NormedSpace.exp (u • (-A)) (A (Complex.exp ((u : ℂ) * ρ) * w)) = _
      rw [← mul_apply_eq_comp, (hcomm u).exp_left.eq, mul_apply_eq_comp]
    rw [hcomm_apply]
    simp [A]
  have hconst : ψ t = ψ 0 :=
    is_const_of_deriv_eq_zero (fun u ↦ (hψ u).differentiableAt) (fun u ↦ (hψ u).deriv) t 0
  have hback : NormedSpace.exp (t • A) (ψ t) = Complex.exp ((t : ℂ) * ρ) * w := by
    simp only [ψ, smul_neg, ← neg_smul, ← ContinuousLinearMap.exp_add_smul_apply,
      add_neg_cancel, zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
  rw [← hback, hconst]
  simp [ψ, A]

private lemma norm_exp_mulCLM (ρ : ℂ) (t : ℝ) (w : ℂ) :
    ‖NormedSpace.exp (t • ContinuousLinearMap.mul ℝ ℂ ρ) w‖ = Real.exp (ρ.re * t) * ‖w‖ := by
  rw [exp_mulCLM, norm_mul, Complex.norm_exp]
  simp [mul_comm]


private lemma clm_zero_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (u α : ℝ) (y : E) :
    ‖NormedSpace.exp (u • A) ((0 : E →L[ℝ] E) y)‖ ≤
      1 * Real.exp (-α * u) * ‖y‖ := by
  rw [zero_apply, map_zero, norm_zero]
  positivity

private lemma clm_id_sub_id_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (u α : ℝ) (y : E) :
    ‖NormedSpace.exp (u • A) (y - ContinuousLinearMap.id ℝ E y)‖ ≤
      1 * Real.exp (-α * u) * ‖y‖ := by
  rw [ContinuousLinearMap.id_apply, sub_self, map_zero, norm_zero]
  positivity

private noncomputable def firstOrderInvCLM (ρ : ℂ) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hρ : μ < |ρ.re|) :
    Dynamics.ExpWeightedMap μ ℂ →L[ℝ] Dynamics.ExpWeightedMap μ ℂ :=
  if hpos : 0 < ρ.re then
    Dynamics.hyperbolicGreenCLM (ContinuousLinearMap.mul ℝ ℂ ρ) 0 (Kh := 1) (α := ρ.re)
      zero_le_one (fun _ _ _ ↦ clm_zero_norm_le _ _ _ _)
      (fun t _ w ↦ by simp [norm_exp_mulCLM]) hμ₀ (by rwa [abs_of_pos hpos] at hρ)
  else
    Dynamics.hyperbolicGreenCLM (ContinuousLinearMap.mul ℝ ℂ ρ) (ContinuousLinearMap.id ℝ ℂ)
      (Kh := 1) (α := -ρ.re) zero_le_one
      (fun t _ w ↦ by simp [norm_exp_mulCLM])
      (fun _ _ _ ↦ clm_id_sub_id_norm_le (ContinuousLinearMap.mul ℝ ℂ ρ) _ _ _)
      hμ₀ (by rwa [abs_of_nonpos (not_lt.mp hpos)] at hρ)

private lemma hasDerivAt_firstOrderInvCLM (ρ : ℂ) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hρ : μ < |ρ.re|)
    (g : Dynamics.ExpWeightedMap μ ℂ) (t : ℝ) :
    HasDerivAt (firstOrderInvCLM ρ hμ₀ hρ g) (ρ * firstOrderInvCLM ρ hμ₀ hρ g t + g t) t := by
  dsimp only [firstOrderInvCLM]
  split_ifs with hpos
  · exact (Dynamics.hasDerivAt_hyperbolicGreenCLM (ContinuousLinearMap.mul ℝ ℂ ρ) 0
      zero_le_one (fun _ _ _ ↦ clm_zero_norm_le _ _ _ _)
      (fun t _ w ↦ by simp [norm_exp_mulCLM])
      hμ₀ (by rwa [abs_of_pos hpos] at hρ) g t).congr_deriv (by simp)
  · exact (Dynamics.hasDerivAt_hyperbolicGreenCLM (ContinuousLinearMap.mul ℝ ℂ ρ)
      (ContinuousLinearMap.id ℝ ℂ) zero_le_one
      (fun t _ w ↦ by simp [norm_exp_mulCLM])
      (fun _ _ _ ↦ clm_id_sub_id_norm_le (ContinuousLinearMap.mul ℝ ℂ ρ) _ _ _)
      hμ₀ (by rwa [abs_of_nonpos (not_lt.mp hpos)] at hρ) g t).congr_deriv (by simp)

private lemma norm_firstOrderInvCLM_le (ρ : ℂ) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hρ : μ < |ρ.re|) :
    ‖firstOrderInvCLM ρ hμ₀ hρ‖ ≤ 2 / (|ρ.re| - μ) := by
  dsimp only [firstOrderInvCLM]
  split_ifs with hpos
  · rw [abs_of_pos hpos]
    simpa using Dynamics.norm_hyperbolicGreenCLM_le (ContinuousLinearMap.mul ℝ ℂ ρ) 0
      zero_le_one (fun _ _ _ ↦ clm_zero_norm_le _ _ _ _)
      (fun t _ w ↦ by simp [norm_exp_mulCLM])
      hμ₀ (by rwa [abs_of_pos hpos] at hρ)
  · rw [abs_of_nonpos (not_lt.mp hpos)]
    simpa using Dynamics.norm_hyperbolicGreenCLM_le (ContinuousLinearMap.mul ℝ ℂ ρ)
      (ContinuousLinearMap.id ℝ ℂ) zero_le_one
      (fun t _ w ↦ by simp [norm_exp_mulCLM])
      (fun _ _ _ ↦ clm_id_sub_id_norm_le (ContinuousLinearMap.mul ℝ ℂ ρ) _ _ _)
      hμ₀ (by rwa [abs_of_nonpos (not_lt.mp hpos)] at hρ)

private lemma eq_zero_of_firstOrderOp_eq_zero {ρ : ℂ} {μ : ℝ} (hμ₀ : 0 ≤ μ) (hρ : μ < |ρ.re|)
    {v : ℝ → ℂ} (hv_w : Dynamics.MemExpWeighted μ v)
    (hv_eq : ∀ t : ℝ, HasDerivAt v (ρ * v t) t) (t : ℝ) : v t = 0 := by
  let v_map : Dynamics.ExpWeightedMap μ ℂ := ⟨v, hv_w.1, hv_w.2⟩
  have hzero : v_map = 0 := by
    by_cases hpos : 0 < ρ.re
    · have hiff := (Dynamics.eq_hyperbolicGreenCLM_iff (ContinuousLinearMap.mul ℝ ℂ ρ) 0
        (Kh := 1) (α := ρ.re) zero_le_one (fun _ _ _ ↦ clm_zero_norm_le _ _ _ _)
        (fun t _ w ↦ by simp [norm_exp_mulCLM])
        (Commute.zero_right _) hμ₀ (by rwa [abs_of_pos hpos] at hρ) 0 v_map).1
        (fun s ↦ by simpa [v_map] using hv_eq s)
      simpa using hiff
    · have hiff := (Dynamics.eq_hyperbolicGreenCLM_iff (ContinuousLinearMap.mul ℝ ℂ ρ)
        (ContinuousLinearMap.id ℝ ℂ) (Kh := 1) (α := -ρ.re) zero_le_one
        (fun t _ w ↦ by simp [norm_exp_mulCLM])
        (fun _ _ _ ↦ clm_id_sub_id_norm_le (ContinuousLinearMap.mul ℝ ℂ ρ) _ _ _)
        (Commute.one_right _) hμ₀ (by rwa [abs_of_nonpos (not_lt.mp hpos)] at hρ) 0 v_map).1
        (fun s ↦ by simpa [v_map] using hv_eq s)
      simpa using hiff
  exact congrArg (fun m : Dynamics.ExpWeightedMap μ ℂ ↦ m t) hzero

private lemma memExpWeighted_complex_mul {μ : ℝ} (c : ℂ) {γ : ℝ → ℂ}
    (h : Dynamics.MemExpWeighted μ γ) : Dynamics.MemExpWeighted μ (fun t ↦ c * γ t) := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨continuous_const.mul h.1, ‖c‖ * C, fun t ↦ ?_⟩
  rw [norm_mul]
  calc Real.exp (-μ * |t|) * (‖c‖ * ‖γ t‖)
      = ‖c‖ * (Real.exp (-μ * |t|) * ‖γ t‖) := by ring
    _ ≤ ‖c‖ * C := mul_le_mul_of_nonneg_left (hC t) (norm_nonneg c)

private lemma contDiff_and_memExpWeighted_of_hasDerivAt {μ : ℝ} (ρ : ℂ)
    {u g : ℝ → ℂ} (hu : ∀ t : ℝ, HasDerivAt u (ρ * u t + g t) t)
    (hu_w : Dynamics.MemExpWeighted μ u) :
    ∀ k : ℕ, ContDiff ℝ k g → (∀ j ≤ k, Dynamics.MemExpWeighted μ (iteratedDeriv j g)) →
      ContDiff ℝ (k + 1) u ∧ ∀ j ≤ k + 1, Dynamics.MemExpWeighted μ (iteratedDeriv j u) := by
  have hdiff : Differentiable ℝ u := fun t ↦ (hu t).differentiableAt
  have hderiv_eq : deriv u = fun t ↦ ρ * u t + g t := funext fun t ↦ (hu t).deriv
  intro k
  induction k with
  | zero =>
    intro hg_cd hg_w
    refine ⟨contDiff_succ_iff_deriv.2 ⟨hdiff, fun hω ↦ absurd hω (by decide), ?_⟩, fun j hj ↦ ?_⟩
    · rw [hderiv_eq]
      exact ((contDiff_const (c := ρ)).mul (contDiff_zero.2 hu_w.1)).add hg_cd
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
      · simpa using hu_w
      · rw [iteratedDeriv_one, hderiv_eq]
        exact (memExpWeighted_complex_mul ρ hu_w).add (by simpa using hg_w 0 le_rfl)
  | succ k ih =>
    intro hg_cd hg_w
    obtain ⟨hu_k, hu_kw⟩ := ih (hg_cd.of_le (by exact_mod_cast Nat.le_succ k))
      (fun j hj ↦ hg_w j (hj.trans (Nat.le_succ k)))
    refine ⟨contDiff_succ_iff_deriv.2 ⟨hdiff, fun hω ↦ absurd hω WithTop.coe_ne_top, ?_⟩,
      fun j hj ↦ ?_⟩
    · rw [hderiv_eq]
      exact ((contDiff_const (c := ρ)).mul hu_k).add hg_cd
    · rcases Nat.le_succ_iff.mp hj with hj' | rfl
      · exact hu_kw j hj'
      · have hfun : deriv u = (fun t ↦ ρ • u t) + g := by ext t; simp [hderiv_eq]
        have hcd_mul : ContDiff ℝ (k + 1) (fun t ↦ ρ • u t) := hu_k.const_smul ρ
        have hiter : iteratedDeriv (k + 2) u =
            (fun t ↦ ρ * iteratedDeriv (k + 1) u t) + iteratedDeriv (k + 1) g := by
          ext t
          have hsm : iteratedDeriv (k + 1) (fun x ↦ ρ • u x) t = ρ * iteratedDeriv (k + 1) u t :=
            iteratedDeriv_const_smul_field ρ u
          rw [iteratedDeriv_succ', hfun,
            iteratedDeriv_add (hcd_mul.contDiffAt (x := t)) (hg_cd.contDiffAt (x := t)), hsm]
          rfl
        rw [hiter]
        exact (memExpWeighted_complex_mul ρ (hu_kw (k + 1) le_rfl)).add (hg_w (k + 1) le_rfl)

private noncomputable def firstOrderOp (ρ : ℂ) (v : ℝ → ℂ) (t : ℝ) : ℂ :=
  deriv v t - ρ * v t

private lemma firstOrderOp_three_eq {c D β : ℝ} {ρ₁ ρ₂ ρ₃ : ℂ}
    (hfac : ∀ lam : ℂ, charPoly c D β lam = (c : ℂ) * (lam - ρ₁) * (lam - ρ₂) * (lam - ρ₃))
    {v : ℝ → ℂ} (hv : ContDiff ℝ 3 v) (t : ℝ) :
    (c : ℂ) * firstOrderOp ρ₁ (firstOrderOp ρ₂ (firstOrderOp ρ₃ v)) t =
      (c : ℂ) * iteratedDeriv 3 v t + (D : ℂ) * iteratedDeriv 2 v t -
        (c : ℂ) * deriv v t - (β : ℂ) * v t := by
  have hv0 : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hv1 : Differentiable ℝ (deriv v) :=
    ((contDiff_succ_iff_deriv (n := (2 : ℕ))).mp hv).2.2.differentiable (by decide)
  have hv2 : Differentiable ℝ (iteratedDeriv 2 v) :=
    hv.differentiable_iteratedDeriv 2 (by norm_num)
  have hd3 : ∀ x, deriv (firstOrderOp ρ₃ v) x = iteratedDeriv 2 v x - ρ₃ * deriv v x := fun x ↦ by
    have hd_v1 : HasDerivAt (deriv v) (iteratedDeriv 2 v x) x := by
      rw [iteratedDeriv_two_eq]
      exact (hv1 x).hasDerivAt
    exact (hd_v1.sub ((hv0 x).hasDerivAt.const_mul ρ₃)).deriv
  have hop2 : firstOrderOp ρ₂ (firstOrderOp ρ₃ v) =
      fun x ↦ iteratedDeriv 2 v x - (ρ₂ + ρ₃) * deriv v x + ρ₂ * ρ₃ * v x := by
    ext x
    simp only [firstOrderOp, hd3 x]
    ring
  have hd2 : deriv (firstOrderOp ρ₂ (firstOrderOp ρ₃ v)) t =
      iteratedDeriv 3 v t - (ρ₂ + ρ₃) * iteratedDeriv 2 v t + ρ₂ * ρ₃ * deriv v t := by
    rw [hop2]
    have hd_v2 : HasDerivAt (iteratedDeriv 2 v) (iteratedDeriv 3 v t) t := by
      rw [iteratedDeriv_three_eq]
      exact (hv2 t).hasDerivAt
    have hd_v1' : HasDerivAt (deriv v) (iteratedDeriv 2 v t) t := by
      rw [iteratedDeriv_two_eq]
      exact (hv1 t).hasDerivAt
    have h12 : HasDerivAt (fun x ↦ iteratedDeriv 2 v x - (ρ₂ + ρ₃) * deriv v x)
        (iteratedDeriv 3 v t - (ρ₂ + ρ₃) * iteratedDeriv 2 v t) t :=
      hd_v2.sub (hd_v1'.const_mul (ρ₂ + ρ₃))
    exact (h12.add ((hv0 t).hasDerivAt.const_mul (ρ₂ * ρ₃))).deriv
  have h0 : charPoly c D β 0 = (c : ℂ) * (0 - ρ₁) * (0 - ρ₂) * (0 - ρ₃) := hfac 0
  have h1 : charPoly c D β 1 = (c : ℂ) * (1 - ρ₁) * (1 - ρ₂) * (1 - ρ₃) := hfac 1
  have hm1 : charPoly c D β (-1) = (c : ℂ) * (-1 - ρ₁) * (-1 - ρ₂) * (-1 - ρ₃) := hfac (-1)
  simp only [charPoly_apply] at h0 h1 hm1
  have hD_eq : (D : ℂ) = -(c : ℂ) * (ρ₁ + ρ₂ + ρ₃) := by
    linear_combination (h1 + hm1) / 2 - h0
  have hc_eq : (c : ℂ) = -(c : ℂ) * (ρ₁ * ρ₂ + ρ₁ * ρ₃ + ρ₂ * ρ₃) := by
    linear_combination -(h1 - hm1) / 2
  have hterm : (c : ℂ) * deriv v t =
      -(c : ℂ) * (ρ₁ * ρ₂ + ρ₁ * ρ₃ + ρ₂ * ρ₃) * deriv v t := by
    conv_lhs => rw [hc_eq]
  have hβ_eq : (β : ℂ) = (c : ℂ) * (ρ₁ * ρ₂ * ρ₃) := by
    linear_combination -h0
  change (c : ℂ) * (deriv (firstOrderOp ρ₂ (firstOrderOp ρ₃ v)) t -
    ρ₁ * firstOrderOp ρ₂ (firstOrderOp ρ₃ v) t) = _
  rw [hd2, hop2, hterm, hD_eq, hβ_eq]
  ring

/-- Spectral gap helper: if `0 ≤ μ < μ₀` where `μ₀` is the spectral gap from `charPoly_rootCount`,
then `μ < |lam.re|` for every root `lam` of `charPoly c D β`. -/
lemma spectralGap_lt_abs_re {c D β μ μ₀ : ℝ}
    (hgap : ∀ lam : ℂ, charPoly c D β lam = 0 → μ₀ ≤ |lam.re|)
    (hμ : μ < μ₀) (lam : ℂ) (hlam : charPoly c D β lam = 0) :
    μ < |lam.re| :=
  lt_of_lt_of_le hμ (hgap lam hlam)

/-- At `μ = 0`, every root `lam` of `charPoly c D β` satisfies `0 < |lam.re|` whenever
`0 < c`, `0 < D`, and `0 < β`. -/
lemma spectralGap_zero {c D β : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    (lam : ℂ) (hlam : charPoly c D β lam = 0) :
    0 < |lam.re| := by
  obtain ⟨_, _, μ₀, hμ₀, hgap⟩ := charPoly_rootCount hc hD hβ
  exact lt_of_lt_of_le hμ₀ (hgap lam hlam)

private lemma diffOpWeighted_injective {c D β μ : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    (hμ₀ : 0 ≤ μ) (hμ : ∀ lam : ℂ, charPoly c D β lam = 0 → μ < |lam.re|) :
    Function.Injective (diffOpWeighted c D β μ) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  obtain ⟨_, ⟨lam_pos, ρ₂, ρ₃, _, _, _, hfac, _⟩, _⟩ := charPoly_rootCount hc hD hβ
  let ρ₁ : ℂ := (lam_pos : ℂ)
  have hρ₁_root : charPoly c D β ρ₁ = 0 := by rw [hfac ρ₁]; simp [ρ₁]
  have hρ₂_root : charPoly c D β ρ₂ = 0 := by rw [hfac ρ₂]; simp
  have hρ₃_root : charPoly c D β ρ₃ = 0 := by rw [hfac ρ₃]; simp
  have hgap₁ : μ < |ρ₁.re| := hμ ρ₁ hρ₁_root
  have hgap₂ : μ < |ρ₂.re| := hμ ρ₂ hρ₂_root
  have hgap₃ : μ < |ρ₃.re| := hμ ρ₃ hρ₃_root
  let ufn : ℝ → ℝ := u
  let v : ℝ → ℂ := fun t ↦ (ufn t : ℂ)
  have hv_cd : ContDiff ℝ 3 v := Complex.ofRealCLM.contDiff.comp u.2.1
  have hv_w : Dynamics.MemExpWeighted μ v := by
    obtain ⟨C, hC⟩ := u.2.2.1.2
    refine ⟨Complex.continuous_ofReal.comp u.2.1.continuous, C, fun t ↦ ?_⟩
    calc Real.exp (-μ * |t|) * ‖v t‖
        = Real.exp (-μ * |t|) * |u t| := by dsimp [v, ufn]; rw [Complex.norm_real, Real.norm_eq_abs]
      _ ≤ C := hC t
  have hderiv1 : ∀ t, deriv v t = ((deriv ufn t : ℝ) : ℂ) := fun t ↦ by
    have h : HasDerivAt v (Complex.ofRealCLM (deriv ufn t)) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (u.2.1.differentiable (by norm_num) t).hasDerivAt
    exact h.deriv
  have hu1_cd2 : ContDiff ℝ 2 (deriv ufn) :=
    ((contDiff_succ_iff_deriv (n := (2 : ℕ))).mp u.2.1).2.2
  have hderiv2 : ∀ t, iteratedDeriv 2 v t = ((iteratedDeriv 2 ufn t : ℝ) : ℂ) := fun t ↦ by
    rw [iteratedDeriv_two_eq, iteratedDeriv_two_eq, funext hderiv1]
    have h : HasDerivAt (fun x ↦ ((deriv ufn x : ℝ) : ℂ))
        (Complex.ofRealCLM (deriv (deriv ufn) t)) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (hu1_cd2.differentiable (by norm_num) t).hasDerivAt
    exact h.deriv
  have hderiv3 : ∀ t, iteratedDeriv 3 v t = ((iteratedDeriv 3 ufn t : ℝ) : ℂ) := fun t ↦ by
    rw [iteratedDeriv_three_eq, iteratedDeriv_three_eq, funext hderiv2]
    have hu2 := u.2.1.differentiable_iteratedDeriv 2 (by norm_num)
    have h : HasDerivAt (fun x ↦ ((iteratedDeriv 2 ufn x : ℝ) : ℂ))
        (Complex.ofRealCLM (deriv (iteratedDeriv 2 ufn) t)) t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hu2 t).hasDerivAt
    exact h.deriv
  have hcont_v1 : Continuous (deriv v) := by
    rw [funext hderiv1]
    exact Complex.continuous_ofReal.comp u.2.2.2.1.1
  have hv1_w : Dynamics.MemExpWeighted μ (deriv v) := by
    obtain ⟨C, hC⟩ := u.2.2.2.1.2
    refine ⟨hcont_v1, C, fun t ↦ ?_⟩
    calc Real.exp (-μ * |t|) * ‖deriv v t‖
        = Real.exp (-μ * |t|) * ‖deriv ufn t‖ := by rw [hderiv1 t, Complex.norm_real]
      _ ≤ C := hC t
  have hcont_v2 : Continuous (iteratedDeriv 2 v) := by
    rw [funext hderiv2]
    exact Complex.continuous_ofReal.comp u.2.2.2.2.1.1
  have hv2_w : Dynamics.MemExpWeighted μ (iteratedDeriv 2 v) := by
    obtain ⟨C, hC⟩ := u.2.2.2.2.1.2
    refine ⟨hcont_v2, C, fun t ↦ ?_⟩
    calc Real.exp (-μ * |t|) * ‖iteratedDeriv 2 v t‖
        = Real.exp (-μ * |t|) * ‖iteratedDeriv 2 ufn t‖ := by
          rw [hderiv2 t, Complex.norm_real]
      _ ≤ C := hC t
  let w₂ := firstOrderOp ρ₃ v
  let w₁ := firstOrderOp ρ₂ w₂
  have hw₂_w : Dynamics.MemExpWeighted μ w₂ :=
    hv1_w.sub (memExpWeighted_complex_mul ρ₃ hv_w)
  have hw₁_w : Dynamics.MemExpWeighted μ w₁ := by
    have hdw₂ : deriv w₂ = fun t ↦ iteratedDeriv 2 v t - ρ₃ * deriv v t := funext fun t ↦ by
      have hv0d := hv_cd.differentiable (by norm_num) t
      have hv1d := ((contDiff_succ_iff_deriv (n := (2 : ℕ))).mp hv_cd).2.2.differentiable
        (by decide) t
      have hd3 : deriv w₂ t = iteratedDeriv 2 v t - ρ₃ * deriv v t := by
        rw [iteratedDeriv_two_eq]
        exact (hv1d.hasDerivAt.sub (hv0d.hasDerivAt.const_mul ρ₃)).deriv
      exact hd3
    have hdw₂_w : Dynamics.MemExpWeighted μ (deriv w₂) := by
      rw [hdw₂]; exact hv2_w.sub (memExpWeighted_complex_mul ρ₃ hv1_w)
    exact hdw₂_w.sub (memExpWeighted_complex_mul ρ₂ hw₂_w)
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hv1_cd2 : ContDiff ℝ 2 (deriv v) :=
    ((contDiff_succ_iff_deriv (n := (2 : ℕ))).mp hv_cd).2.2
  have hw₁_zero : ∀ t, w₁ t = 0 := by
    have hw₁_cd : ContDiff ℝ 1 w₁ := by
      have hw₂_cd : ContDiff ℝ 2 w₂ :=
        hv1_cd2.sub (contDiff_const.mul (hv_cd.of_le (by norm_num)))
      have h2 : ContDiff ℝ 1 (deriv w₂) :=
        ((contDiff_succ_iff_deriv (n := (1 : ℕ))).mp hw₂_cd).2.2
      exact h2.sub (contDiff_const.mul (hw₂_cd.of_le (by norm_num)))
    refine eq_zero_of_firstOrderOp_eq_zero hμ₀ hgap₁ hw₁_w (fun t ↦ ?_)
    have hop : (c : ℂ) * firstOrderOp ρ₁ w₁ t = 0 := by
      have hv0 : v t = (ufn t : ℂ) := rfl
      rw [firstOrderOp_three_eq hfac hv_cd t, hderiv1 t, hderiv2 t, hderiv3 t, hv0]
      have hut : diffOpWeighted c D β μ u t = 0 := by rw [hu]; rfl
      simp only [diffOpWeighted_apply, diffOp_apply] at hut
      exact_mod_cast hut
    have hsub : deriv w₁ t - ρ₁ * w₁ t = 0 := (mul_eq_zero.mp hop).resolve_left hcC
    have hd : HasDerivAt w₁ (deriv w₁ t) t := (hw₁_cd.differentiable one_ne_zero t).hasDerivAt
    rwa [sub_eq_zero.mp hsub] at hd
  have hw₂_zero : ∀ t, w₂ t = 0 := by
    have hw₂_cd : ContDiff ℝ 1 w₂ :=
      (hv1_cd2.of_le (by norm_num)).sub (contDiff_const.mul (hv_cd.of_le (by norm_num)))
    refine eq_zero_of_firstOrderOp_eq_zero hμ₀ hgap₂ hw₂_w (fun t ↦ ?_)
    have hsub : deriv w₂ t - ρ₂ * w₂ t = 0 := hw₁_zero t
    have hd : HasDerivAt w₂ (deriv w₂ t) t := (hw₂_cd.differentiable one_ne_zero t).hasDerivAt
    rwa [sub_eq_zero.mp hsub] at hd
  have hv_zero : ∀ t, v t = 0 := by
    refine eq_zero_of_firstOrderOp_eq_zero hμ₀ hgap₃ hv_w (fun t ↦ ?_)
    have hsub : deriv v t - ρ₃ * v t = 0 := hw₂_zero t
    have hd : HasDerivAt v (deriv v t) t := (hv_cd.differentiable (by norm_num) t).hasDerivAt
    rwa [sub_eq_zero.mp hsub] at hd
  ext t
  exact Complex.ofReal_eq_zero.mp (hv_zero t)

private lemma iteratedDeriv_succ_of_hasDerivAt_linear (ρ : ℂ) {u g : ℝ → ℂ}
    (hu : ∀ t : ℝ, HasDerivAt u (ρ * u t + g t) t) (k m : ℕ) (hm : m ≤ k)
    (hucd : ContDiff ℝ k u) (hgcd : ContDiff ℝ k g) (t : ℝ) :
    iteratedDeriv (m + 1) u t = ρ * iteratedDeriv m u t + iteratedDeriv m g t := by
  have hfun : deriv u = (fun x ↦ ρ • u x) + g := funext fun x ↦ (hu x).deriv
  have hsm : iteratedDeriv m (fun x ↦ ρ • u x) t = ρ * iteratedDeriv m u t :=
    iteratedDeriv_const_smul_field ρ u
  rw [iteratedDeriv_succ', hfun,
    iteratedDeriv_add ((hucd.const_smul ρ).of_le (by exact_mod_cast hm)).contDiffAt
      ((hgcd.of_le (by exact_mod_cast hm)).contDiffAt), hsm]

private lemma exp_neg_mul_norm_iteratedDeriv_succ_le {μ : ℝ} (ρ : ℂ) {u g : ℝ → ℂ}
    (hu : ∀ t : ℝ, HasDerivAt u (ρ * u t + g t) t) (k m : ℕ) (hm : m ≤ k)
    (hucd : ContDiff ℝ k u) (hgcd : ContDiff ℝ k g) {M_u M_g : ℝ}
    (hMu : ∀ t : ℝ, Real.exp (-μ * |t|) * ‖iteratedDeriv m u t‖ ≤ M_u)
    (hMg : ∀ t : ℝ, Real.exp (-μ * |t|) * ‖iteratedDeriv m g t‖ ≤ M_g) (t : ℝ) :
    Real.exp (-μ * |t|) * ‖iteratedDeriv (m + 1) u t‖ ≤ ‖ρ‖ * M_u + M_g := by
  rw [iteratedDeriv_succ_of_hasDerivAt_linear ρ hu k m hm hucd hgcd t]
  have htri : ‖ρ * iteratedDeriv m u t + iteratedDeriv m g t‖ ≤
      ‖ρ‖ * ‖iteratedDeriv m u t‖ + ‖iteratedDeriv m g t‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_mul])
  have hexp : 0 ≤ Real.exp (-μ * |t|) := (Real.exp_pos _).le
  calc Real.exp (-μ * |t|) * ‖ρ * iteratedDeriv m u t + iteratedDeriv m g t‖
      ≤ Real.exp (-μ * |t|) * (‖ρ‖ * ‖iteratedDeriv m u t‖ + ‖iteratedDeriv m g t‖) := by gcongr
    _ = ‖ρ‖ * (Real.exp (-μ * |t|) * ‖iteratedDeriv m u t‖) +
          Real.exp (-μ * |t|) * ‖iteratedDeriv m g t‖ := by ring
    _ ≤ ‖ρ‖ * M_u + M_g := by
        gcongr
        · exact hMu t
        · exact hMg t

private lemma diffOpWeighted_surjective_with_bound {c D β μ : ℝ}
    (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    (hμ₀ : 0 ≤ μ) (hμ : ∀ lam : ℂ, charPoly c D β lam = 0 → μ < |lam.re|) :
    ∃ C > 0, ∀ h : B_mu μ, ∃ u : BC3_mu μ,
      diffOpWeighted c D β μ u = h ∧ ‖u‖ ≤ C * ‖h‖ := by
  obtain ⟨_, ⟨lam_pos, ρ₂, ρ₃, _, _, _, hfac, _⟩, _⟩ := charPoly_rootCount hc hD hβ
  let ρ₁ : ℂ := (lam_pos : ℂ)
  have hgap₁ : μ < |ρ₁.re| := hμ ρ₁ (by rw [hfac ρ₁]; simp [ρ₁])
  have hgap₂ : μ < |ρ₂.re| := hμ ρ₂ (by rw [hfac ρ₂]; simp)
  have hgap₃ : μ < |ρ₃.re| := hμ ρ₃ (by rw [hfac ρ₃]; simp)
  let T₁ := firstOrderInvCLM ρ₁ hμ₀ hgap₁
  let T₂ := firstOrderInvCLM ρ₂ hμ₀ hgap₂
  let T₃ := firstOrderInvCLM ρ₃ hμ₀ hgap₃
  let K₁ : ℝ := 2 / (|ρ₁.re| - μ)
  let K₂ : ℝ := 2 / (|ρ₂.re| - μ)
  let K₃ : ℝ := 2 / (|ρ₃.re| - μ)
  have hK₁ : 0 < K₁ := div_pos two_pos (sub_pos.mpr hgap₁)
  have hK₂ : 0 < K₂ := div_pos two_pos (sub_pos.mpr hgap₂)
  have hK₃ : 0 < K₃ := div_pos two_pos (sub_pos.mpr hgap₃)
  let C₃₀ : ℝ := K₃
  let C₃₁ : ℝ := ‖ρ₃‖ * C₃₀ + 1
  let C₂₀ : ℝ := K₂ * C₃₀
  let C₂₁ : ℝ := ‖ρ₂‖ * C₂₀ + C₃₀
  let C₂₂ : ℝ := ‖ρ₂‖ * C₂₁ + C₃₁
  let C₁₀ : ℝ := K₁ * C₂₀
  let C₁₁ : ℝ := ‖ρ₁‖ * C₁₀ + C₂₀
  let C₁₂ : ℝ := ‖ρ₁‖ * C₁₁ + C₂₁
  let C₁₃ : ℝ := ‖ρ₁‖ * C₁₂ + C₂₂
  let Ctot : ℝ := (1 / c) * max C₁₀ (max C₁₁ (max C₁₂ C₁₃))
  have hC₁₀ : 0 < C₁₀ := by positivity
  have hCtot : 0 < Ctot := by
    refine mul_pos (one_div_pos.mpr hc) (lt_of_lt_of_le hC₁₀ (le_max_left _ _))
  refine ⟨Ctot, hCtot, fun h ↦ ?_⟩
  let hC : Dynamics.ExpWeightedMap μ ℂ :=
    ⟨fun t ↦ (h t : ℂ), Complex.continuous_ofReal.comp h.continuous_toFun, by
      obtain ⟨M, hM⟩ := h.bdd_weighted'
      refine ⟨M, fun t ↦ ?_⟩
      calc Real.exp (-μ * |t|) * ‖(h t : ℂ)‖
          = Real.exp (-μ * |t|) * ‖h.toFun t‖ := by rw [Complex.norm_real]; rfl
        _ ≤ M := hM t⟩
  have hhC_norm : ‖hC‖ ≤ ‖h‖ := Dynamics.ExpWeightedMap.norm_le.2 fun t ↦ by
    simpa [hC] using h.exp_neg_mul_norm_apply_le t
  let u₃ := T₃ hC
  let u₂ := T₂ u₃
  let u₁ := T₁ u₂
  have hu₃_cd : ContDiff ℝ 1 u₃ ∧ ∀ j ≤ 1, Dynamics.MemExpWeighted μ (iteratedDeriv j u₃) :=
    contDiff_and_memExpWeighted_of_hasDerivAt ρ₃ (hasDerivAt_firstOrderInvCLM ρ₃ hμ₀ hgap₃ hC)
      u₃.memExpWeighted 0 (contDiff_zero.2 hC.continuous_toFun)
      (fun j hj ↦ by obtain rfl := Nat.le_zero.mp hj; simpa using hC.memExpWeighted)
  have hu₂_cd : ContDiff ℝ 2 u₂ ∧ ∀ j ≤ 2, Dynamics.MemExpWeighted μ (iteratedDeriv j u₂) :=
    contDiff_and_memExpWeighted_of_hasDerivAt ρ₂ (hasDerivAt_firstOrderInvCLM ρ₂ hμ₀ hgap₂ u₃)
      u₂.memExpWeighted 1 hu₃_cd.1 hu₃_cd.2
  have hu₁_cd : ContDiff ℝ 3 u₁ ∧ ∀ j ≤ 3, Dynamics.MemExpWeighted μ (iteratedDeriv j u₁) :=
    contDiff_and_memExpWeighted_of_hasDerivAt ρ₁ (hasDerivAt_firstOrderInvCLM ρ₁ hμ₀ hgap₁ u₂)
      u₁.memExpWeighted 2 hu₂_cd.1 hu₂_cd.2
  let ϕ : ℝ → ℝ := fun t ↦ (1 / c) * (u₁ t).re
  have hϕ_cd : ContDiff ℝ 3 ϕ :=
    contDiff_const.mul (Complex.reCLM.contDiff.comp hu₁_cd.1)
  have hre_iter : ∀ j ≤ 3, ∀ t : ℝ,
      iteratedDeriv j (fun x ↦ (u₁ x).re) t = (iteratedDeriv j u₁ t).re := by
    intro j hj
    induction j with
    | zero => intro t; rfl
    | succ k ih =>
      intro t
      have hk : k < 3 := Nat.lt_of_succ_le hj
      have hfun : iteratedDeriv k (fun x ↦ (u₁ x).re) = fun x ↦ (iteratedDeriv k u₁ x).re :=
        funext (ih hk.le)
      rw [iteratedDeriv_succ, hfun, iteratedDeriv_succ]
      change deriv (⇑Complex.reCLM ∘ iteratedDeriv k u₁) t =
        Complex.reCLM (deriv (iteratedDeriv k u₁) t)
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t
        (hu₁_cd.1.differentiable_iteratedDeriv k (by exact_mod_cast hk) t).hasDerivAt).deriv
  have hiter_re : ∀ j ≤ 3, ∀ t : ℝ, iteratedDeriv j ϕ t = (1 / c) * (iteratedDeriv j u₁ t).re := by
    intro j hj t
    have hsm : iteratedDeriv j ((1 / c) • fun x ↦ (u₁ x).re) t =
        (1 / c) • iteratedDeriv j (fun x ↦ (u₁ x).re) t :=
      iteratedDeriv_const_smul_field (1 / c) (fun x ↦ (u₁ x).re)
    exact hsm.trans (congrArg (fun z ↦ (1 / c) * z) (hre_iter j hj t))
  have hϕ_w : ∀ j ≤ 3, Dynamics.MemExpWeighted μ (iteratedDeriv j ϕ) := by
    intro j hj
    obtain ⟨M, hM⟩ := (hu₁_cd.2 j hj).2
    refine ⟨hϕ_cd.continuous_iteratedDeriv j (by exact_mod_cast hj), (1 / c) * M, fun t ↦ ?_⟩
    rw [hiter_re j hj t, Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr hc)]
    have hre : |(iteratedDeriv j u₁ t).re| ≤ ‖iteratedDeriv j u₁ t‖ := Complex.abs_re_le_norm _
    calc Real.exp (-μ * |t|) * ((1 / c) * |(iteratedDeriv j u₁ t).re|)
        ≤ Real.exp (-μ * |t|) * ((1 / c) * ‖iteratedDeriv j u₁ t‖) := by gcongr
      _ = (1 / c) * (Real.exp (-μ * |t|) * ‖iteratedDeriv j u₁ t‖) := by ring
      _ ≤ (1 / c) * M := by gcongr; exact hM t
  have hmem : MemBC3_mu μ ϕ :=
    ⟨hϕ_cd, by simpa using hϕ_w 0 (by norm_num),
      by simpa [iteratedDeriv_one] using hϕ_w 1 (by norm_num),
      hϕ_w 2 (by norm_num), hϕ_w 3 le_rfl⟩
  let u : BC3_mu μ := ⟨ϕ, hmem⟩
  refine ⟨u, ?_, ?_⟩
  · ext t
    have hop1 : ∀ x, firstOrderOp ρ₁ u₁ x = u₂ x := fun x ↦ by
      dsimp only [firstOrderOp, u₁, T₁]
      rw [(hasDerivAt_firstOrderInvCLM ρ₁ hμ₀ hgap₁ u₂ x).deriv]
      ring
    have hop2 : ∀ x, firstOrderOp ρ₂ u₂ x = u₃ x := fun x ↦ by
      dsimp only [firstOrderOp, u₂, T₂]
      rw [(hasDerivAt_firstOrderInvCLM ρ₂ hμ₀ hgap₂ u₃ x).deriv]
      ring
    have hop3 : firstOrderOp ρ₃ u₃ t = (h t : ℂ) := by
      dsimp only [firstOrderOp, u₃, T₃]
      rw [(hasDerivAt_firstOrderInvCLM ρ₃ hμ₀ hgap₃ hC t).deriv]
      change ρ₃ * T₃ hC t + (h t : ℂ) - ρ₃ * T₃ hC t = (h t : ℂ)
      ring
    have hop1_fn : firstOrderOp ρ₁ (u₁ : ℝ → ℂ) = u₂ := funext hop1
    have hop2_fn : firstOrderOp ρ₂ (u₂ : ℝ → ℂ) = u₃ := funext hop2
    have hfac' : ∀ lam : ℂ,
        charPoly c D β lam = (c : ℂ) * (lam - ρ₃) * (lam - ρ₂) * (lam - ρ₁) :=
      fun lam ↦ by rw [hfac lam]; ring
    have hode : (c : ℂ) * iteratedDeriv 3 u₁ t + (D : ℂ) * iteratedDeriv 2 u₁ t -
        (c : ℂ) * deriv u₁ t - (β : ℂ) * u₁ t = (c : ℂ) * (h t : ℂ) := by
      have h3 := firstOrderOp_three_eq hfac' hu₁_cd.1 t
      rw [hop1_fn, hop2_fn, hop3] at h3
      exact h3.symm
    have hre_ode := congrArg Complex.re hode
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hre_ode
    rw [diffOpWeighted_apply, diffOp_apply]
    change c * iteratedDeriv 3 ϕ t + D * iteratedDeriv 2 ϕ t - c * deriv ϕ t - β * ϕ t = h t
    have h0_re : ϕ t = (1 / c) * (u₁ t).re := rfl
    have h1_re : deriv ϕ t = (1 / c) * (deriv u₁ t).re := by
      rw [← iteratedDeriv_one, hiter_re 1 (by norm_num) t, iteratedDeriv_one]
    rw [h0_re, h1_re, hiter_re 2 (by norm_num) t, hiter_re 3 le_rfl t]
    have hcne : c ≠ 0 := hc.ne'
    calc c * ((1 / c) * (iteratedDeriv 3 u₁ t).re) + D * ((1 / c) * (iteratedDeriv 2 u₁ t).re) -
          c * ((1 / c) * (deriv u₁ t).re) - β * ((1 / c) * (u₁ t).re)
        = (1 / c) * (c * (iteratedDeriv 3 u₁ t).re + D * (iteratedDeriv 2 u₁ t).re -
            c * (deriv u₁ t).re - β * (u₁ t).re) := by ring
      _ = (1 / c) * (c * h t) := by rw [hre_ode]
      _ = h t := by field_simp
  · have hn3 : ‖u₃‖ ≤ C₃₀ * ‖h‖ := (T₃.le_opNorm hC).trans
      (mul_le_mul (norm_firstOrderInvCLM_le ρ₃ hμ₀ hgap₃) hhC_norm (norm_nonneg _) hK₃.le)
    have hn2 : ‖u₂‖ ≤ C₂₀ * ‖h‖ := ((T₂.le_opNorm u₃).trans
      (mul_le_mul (norm_firstOrderInvCLM_le ρ₂ hμ₀ hgap₂) hn3 (norm_nonneg _) hK₂.le)).trans_eq
      (by dsimp [C₂₀]; ring)
    have hn1 : ‖u₁‖ ≤ C₁₀ * ‖h‖ := ((T₁.le_opNorm u₂).trans
      (mul_le_mul (norm_firstOrderInvCLM_le ρ₁ hμ₀ hgap₁) hn2 (norm_nonneg _) hK₁.le)).trans_eq
      (by dsimp [C₁₀]; ring)
    have hb_hC : ∀ t : ℝ, Real.exp (-μ * |t|) * ‖iteratedDeriv 0 (hC : ℝ → ℂ) t‖ ≤ 1 * ‖h‖ :=
      fun t ↦ by simpa only [iteratedDeriv_zero, one_mul] using
        (hC.exp_neg_mul_norm_apply_le t).trans hhC_norm
    have hb30 : ∀ t : ℝ, Real.exp (-μ * |t|) * ‖iteratedDeriv 0 (u₃ : ℝ → ℂ) t‖ ≤ C₃₀ * ‖h‖ :=
      fun t ↦ by simpa only [iteratedDeriv_zero] using (u₃.exp_neg_mul_norm_apply_le t).trans hn3
    have hb31 : ∀ t : ℝ, Real.exp (-μ * |t|) * ‖iteratedDeriv 1 (u₃ : ℝ → ℂ) t‖ ≤ C₃₁ * ‖h‖ :=
      fun t ↦ (exp_neg_mul_norm_iteratedDeriv_succ_le ρ₃
        (hasDerivAt_firstOrderInvCLM ρ₃ hμ₀ hgap₃ hC) 0 0 le_rfl
        (contDiff_zero.2 u₃.continuous_toFun) (contDiff_zero.2 hC.continuous_toFun)
        hb30 hb_hC t).trans_eq (by dsimp [C₃₁]; ring)
    have hb20 : ∀ t : ℝ, Real.exp (-μ * |t|) * ‖iteratedDeriv 0 (u₂ : ℝ → ℂ) t‖ ≤ C₂₀ * ‖h‖ :=
      fun t ↦ by simpa only [iteratedDeriv_zero] using (u₂.exp_neg_mul_norm_apply_le t).trans hn2
    have hb21 : ∀ t : ℝ, Real.exp (-μ * |t|) * ‖iteratedDeriv 1 (u₂ : ℝ → ℂ) t‖ ≤ C₂₁ * ‖h‖ :=
      fun t ↦ (exp_neg_mul_norm_iteratedDeriv_succ_le ρ₂
        (hasDerivAt_firstOrderInvCLM ρ₂ hμ₀ hgap₂ u₃) 1 0 (by norm_num)
        (hu₂_cd.1.of_le (by norm_num)) hu₃_cd.1 hb20 hb30 t).trans_eq (by dsimp [C₂₁]; ring)
    have hb22 : ∀ t : ℝ, Real.exp (-μ * |t|) * ‖iteratedDeriv 2 (u₂ : ℝ → ℂ) t‖ ≤ C₂₂ * ‖h‖ :=
      fun t ↦ (exp_neg_mul_norm_iteratedDeriv_succ_le ρ₂
        (hasDerivAt_firstOrderInvCLM ρ₂ hμ₀ hgap₂ u₃) 1 1 le_rfl
        (hu₂_cd.1.of_le (by norm_num)) hu₃_cd.1 hb21 hb31 t).trans_eq (by dsimp [C₂₂]; ring)
    have hb10 : ∀ t : ℝ, Real.exp (-μ * |t|) * ‖iteratedDeriv 0 (u₁ : ℝ → ℂ) t‖ ≤ C₁₀ * ‖h‖ :=
      fun t ↦ by simpa only [iteratedDeriv_zero] using (u₁.exp_neg_mul_norm_apply_le t).trans hn1
    have hb11 : ∀ t : ℝ, Real.exp (-μ * |t|) * ‖iteratedDeriv 1 (u₁ : ℝ → ℂ) t‖ ≤ C₁₁ * ‖h‖ :=
      fun t ↦ (exp_neg_mul_norm_iteratedDeriv_succ_le ρ₁
        (hasDerivAt_firstOrderInvCLM ρ₁ hμ₀ hgap₁ u₂) 2 0 (by norm_num)
        (hu₁_cd.1.of_le (by norm_num)) hu₂_cd.1 hb10 hb20 t).trans_eq (by dsimp [C₁₁]; ring)
    have hb12 : ∀ t : ℝ, Real.exp (-μ * |t|) * ‖iteratedDeriv 2 (u₁ : ℝ → ℂ) t‖ ≤ C₁₂ * ‖h‖ :=
      fun t ↦ (exp_neg_mul_norm_iteratedDeriv_succ_le ρ₁
        (hasDerivAt_firstOrderInvCLM ρ₁ hμ₀ hgap₁ u₂) 2 1 (by norm_num)
        (hu₁_cd.1.of_le (by norm_num)) hu₂_cd.1 hb11 hb21 t).trans_eq (by dsimp [C₁₂]; ring)
    have hb13 : ∀ t : ℝ, Real.exp (-μ * |t|) * ‖iteratedDeriv 3 (u₁ : ℝ → ℂ) t‖ ≤ C₁₃ * ‖h‖ :=
      fun t ↦ (exp_neg_mul_norm_iteratedDeriv_succ_le ρ₁
        (hasDerivAt_firstOrderInvCLM ρ₁ hμ₀ hgap₁ u₂) 2 2 le_rfl
        (hu₁_cd.1.of_le (by norm_num)) hu₂_cd.1 hb12 hb22 t).trans_eq (by dsimp [C₁₃]; ring)
    have hcomp : ∀ j ≤ 3, ∀ (M_j : ℝ),
        (∀ t : ℝ, Real.exp (-μ * |t|) * ‖iteratedDeriv j (u₁ : ℝ → ℂ) t‖ ≤ M_j * ‖h‖) →
        M_j ≤ max C₁₀ (max C₁₁ (max C₁₂ C₁₃)) →
        ∀ t : ℝ, Real.exp (-μ * |t|) * ‖iteratedDeriv j (u : ℝ → ℝ) t‖ ≤ Ctot * ‖h‖ := by
      intro j hj M_j hbd hM t
      change Real.exp (-μ * |t|) * |iteratedDeriv j ϕ t| ≤ Ctot * ‖h‖
      rw [hiter_re j hj t, abs_mul, abs_of_pos (one_div_pos.mpr hc)]
      have hre : |(iteratedDeriv j u₁ t).re| ≤ ‖iteratedDeriv j u₁ t‖ := Complex.abs_re_le_norm _
      calc Real.exp (-μ * |t|) * ((1 / c) * |(iteratedDeriv j u₁ t).re|)
          ≤ (1 / c) * (Real.exp (-μ * |t|) * ‖iteratedDeriv j u₁ t‖) := by
              rw [show Real.exp (-μ * |t|) * ((1 / c) * |(iteratedDeriv j u₁ t).re|) =
                (1 / c) * (Real.exp (-μ * |t|) * |(iteratedDeriv j u₁ t).re|) by ring]
              gcongr
        _ ≤ (1 / c) * (M_j * ‖h‖) :=
              mul_le_mul_of_nonneg_left (hbd t) (one_div_pos.mpr hc).le
        _ ≤ (1 / c) * (max C₁₀ (max C₁₁ (max C₁₂ C₁₃)) * ‖h‖) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM (norm_nonneg h))
                (one_div_pos.mpr hc).le
        _ = Ctot * ‖h‖ := by dsimp [Ctot]; ring
    rw [BC3_mu.norm_le_iff u (mul_nonneg hCtot.le (norm_nonneg h))]
    refine ⟨Dynamics.ExpWeightedMap.norm_le.2 fun t ↦ by
        simpa only [BC3_mu.toB_mu_apply, iteratedDeriv_zero] using
          hcomp 0 (by norm_num) C₁₀ hb10 (le_max_left _ _) t,
      Dynamics.ExpWeightedMap.norm_le.2 fun t ↦ by
        simpa only [BC3_mu.derivBmu_apply, iteratedDeriv_one] using
          hcomp 1 (by norm_num) C₁₁ hb11 (le_trans (le_max_left _ _) (le_max_right _ _)) t,
      Dynamics.ExpWeightedMap.norm_le.2 fun t ↦ by
        simpa only [BC3_mu.iteratedDeriv2Bmu_apply] using
          hcomp 2 (by norm_num) C₁₂ hb12
            (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) t,
      Dynamics.ExpWeightedMap.norm_le.2 fun t ↦ by
        simpa only [BC3_mu.iteratedDeriv3Bmu_apply] using
          hcomp 3 le_rfl C₁₃ hb13
            (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) t⟩

/-- Weighted bijectivity of `L = c d³/dt³ + D d²/dt² - c d/dt - β`: for `c > 0`, `D > 0`,
`β > 0`, and `0 ≤ μ` strictly below the spectral gap `μ₀`, `diffOpWeighted c D β μ` is a
bijection from `BC3_mu μ` onto `B_mu μ`. -/
theorem diffOp_bijective_weighted {c D β μ : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    (hμ₀ : 0 ≤ μ) (hμ : ∀ lam : ℂ, charPoly c D β lam = 0 → μ < |lam.re|) :
    Function.Bijective (diffOpWeighted c D β μ) := by
  refine ⟨diffOpWeighted_injective hc hD hβ hμ₀ hμ, fun h ↦ ?_⟩
  obtain ⟨_, _, hsurj⟩ := diffOpWeighted_surjective_with_bound hc hD hβ hμ₀ hμ
  obtain ⟨u, hu, _⟩ := hsurj h
  exact ⟨u, hu⟩

/-- Linear inverse `L⁻¹ : B_μ →ₗ[ℝ] BC^3_μ` of `diffOpWeighted c D β μ` for `0 ≤ μ < μ₀`. -/
noncomputable def diffOpInvWeighted (c D β μ : ℝ) (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    (hμ₀ : 0 ≤ μ) (hμ : ∀ lam : ℂ, charPoly c D β lam = 0 → μ < |lam.re|) :
    B_mu μ →ₗ[ℝ] BC3_mu μ :=
  (LinearEquiv.ofBijective (diffOpWeighted c D β μ)
    (diffOp_bijective_weighted hc hD hβ hμ₀ hμ)).symm.toLinearMap

/-- Left inverse property `L⁻¹ (L u) = u`. -/
@[simp]
theorem diffOpInvWeighted_left_inv {c D β μ : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    (hμ₀ : 0 ≤ μ) (hμ : ∀ lam : ℂ, charPoly c D β lam = 0 → μ < |lam.re|)
    (u : BC3_mu μ) :
    diffOpInvWeighted c D β μ hc hD hβ hμ₀ hμ (diffOpWeighted c D β μ u) = u :=
  (LinearEquiv.ofBijective (diffOpWeighted c D β μ)
    (diffOp_bijective_weighted hc hD hβ hμ₀ hμ)).symm_apply_apply u

/-- Right inverse property `L (L⁻¹ h) = h`. -/
@[simp]
theorem diffOpInvWeighted_right_inv {c D β μ : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    (hμ₀ : 0 ≤ μ) (hμ : ∀ lam : ℂ, charPoly c D β lam = 0 → μ < |lam.re|)
    (h : B_mu μ) :
    diffOpWeighted c D β μ (diffOpInvWeighted c D β μ hc hD hβ hμ₀ hμ h) = h :=
  (LinearEquiv.ofBijective (diffOpWeighted c D β μ)
    (diffOp_bijective_weighted hc hD hβ hμ₀ hμ)).apply_symm_apply h

/-- Weighted boundedness of `L⁻¹ : B_μ → BC^3_μ`:
`∃ C > 0, ∀ h : B_μ, ‖L⁻¹ h‖_{BC^3_μ} ≤ C * ‖h‖_μ`, controlling derivatives `0 ≤ j ≤ 3`. -/
theorem diffOpInvWeighted_bounded {c D β μ : ℝ} (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    (hμ₀ : 0 ≤ μ) (hμ : ∀ lam : ℂ, charPoly c D β lam = 0 → μ < |lam.re|) :
    ∃ C > 0, ∀ h : B_mu μ,
      ‖diffOpInvWeighted c D β μ hc hD hβ hμ₀ hμ h‖ ≤ C * ‖h‖ := by
  obtain ⟨C, hC, hsurj⟩ := diffOpWeighted_surjective_with_bound hc hD hβ hμ₀ hμ
  refine ⟨C, hC, fun h ↦ ?_⟩
  obtain ⟨u, rfl, hu⟩ := hsurj h
  rwa [diffOpInvWeighted_left_inv]

/-- Bounded continuous linear inverse `L⁻¹ : B_μ →L[ℝ] BC^3_μ` of `diffOpWeightedL`. -/
noncomputable def diffOpInvWeightedL (c D β μ : ℝ) (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    (hμ₀ : 0 ≤ μ) (hμ : ∀ lam : ℂ, charPoly c D β lam = 0 → μ < |lam.re|) :
    B_mu μ →L[ℝ] BC3_mu μ :=
  (diffOpInvWeighted c D β μ hc hD hβ hμ₀ hμ).mkContinuous
    (Classical.choose (diffOpInvWeighted_bounded hc hD hβ hμ₀ hμ))
    (Classical.choose_spec (diffOpInvWeighted_bounded hc hD hβ hμ₀ hμ)).2

/-- Evaluation of `diffOpInvWeightedL` agrees with `diffOpInvWeighted`. -/
@[simp, grind =]
theorem diffOpInvWeightedL_apply (c D β μ : ℝ) (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    (hμ₀ : 0 ≤ μ) (hμ : ∀ lam : ℂ, charPoly c D β lam = 0 → μ < |lam.re|) (h : B_mu μ) :
    diffOpInvWeightedL c D β μ hc hD hβ hμ₀ hμ h =
      diffOpInvWeighted c D β μ hc hD hβ hμ₀ hμ h := by
  rfl

/-- Spectral gap check for three distinct real roots `λ₁ < λ₂ < 0 < λ₃` and `μ < min (-λ₂) λ₃`. -/
lemma spectralGap_of_three_roots {c D β μ lam₁ lam₂ lam₃ : ℝ} (hc : 0 < c)
    (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃)
    (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0)
    (hμ : μ < min (-lam₂) lam₃) (lam : ℂ) (hlam : charPoly c D β lam = 0) :
    μ < |lam.re| := by
  have hfac := (charPoly_eq_of_three_roots h₁₂ (h₂₀.trans h₀₃) hr₁ hr₂ hr₃).1 lam
  rw [hfac] at hlam
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  simp only [mul_eq_zero, hcC, false_or, sub_eq_zero] at hlam
  have hμ2 : μ < -lam₂ := lt_of_lt_of_le hμ (min_le_left _ _)
  have hμ3 : μ < lam₃ := lt_of_lt_of_le hμ (min_le_right _ _)
  rcases hlam with (rfl | rfl) | rfl
  · simp only [Complex.ofReal_re, abs_of_neg (h₁₂.trans h₂₀)]; linarith
  · simp only [Complex.ofReal_re, abs_of_neg h₂₀]; exact hμ2
  · simp only [Complex.ofReal_re, abs_of_pos h₀₃]; exact hμ3

private lemma exp_smul_id_real (r t x : ℝ) :
    NormedSpace.exp (t • (r • ContinuousLinearMap.id ℝ ℝ)) x = Real.exp (r * t) * x := by
  rw [← smul_assoc, smul_eq_mul]
  have h := ((t * r) • ContinuousLinearMap.id ℝ ℝ).exp_apply_of_apply_eq_smul
    (by simp : ((t * r) • ContinuousLinearMap.id ℝ ℝ) x = (t * r) • x)
  rw [h, smul_eq_mul, mul_comm t r, Real.exp_eq_exp_ℝ]

private lemma abs_exp_smul_id_real (r t x : ℝ) :
    |NormedSpace.exp (t • (r • ContinuousLinearMap.id ℝ ℝ)) x| = Real.exp (r * t) * |x| := by
  rw [exp_smul_id_real, abs_mul, Real.abs_exp]

private noncomputable def realGreenOp (r : ℝ) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hr : μ < |r|) :
    B_mu μ →L[ℝ] B_mu μ :=
  let Ah : ℝ →L[ℝ] ℝ := r • ContinuousLinearMap.id ℝ ℝ
  if hpos : 0 < r then
    Dynamics.hyperbolicGreenCLM Ah 0 (Kh := 1) (α := r) zero_le_one
      (fun _ _ _ ↦ clm_zero_norm_le _ _ _ _)
      (fun u _ x ↦ by simp [Ah, abs_exp_smul_id_real])
      hμ₀ (by rwa [abs_of_pos hpos] at hr)
  else
    Dynamics.hyperbolicGreenCLM Ah (ContinuousLinearMap.id ℝ ℝ) (Kh := 1) (α := -r) zero_le_one
      (fun u _ x ↦ by simp [Ah, abs_exp_smul_id_real])
      (fun _ _ _ ↦ clm_id_sub_id_norm_le (r • ContinuousLinearMap.id ℝ ℝ) _ _ _)
      hμ₀ (by rwa [abs_of_nonpos (not_lt.mp hpos)] at hr)

private lemma realGreenOp_hasDerivAt (r : ℝ) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hr : μ < |r|)
    (h : B_mu μ) (x : ℝ) :
    HasDerivAt (realGreenOp r hμ₀ hr h) (r * realGreenOp r hμ₀ hr h x + h x) x := by
  dsimp only [realGreenOp]
  split_ifs with hpos
  · exact (Dynamics.hasDerivAt_hyperbolicGreenCLM
      (r • ContinuousLinearMap.id ℝ ℝ) 0 zero_le_one (fun _ _ _ ↦ clm_zero_norm_le _ _ _ _)
      (fun u _ y ↦ by simp [abs_exp_smul_id_real])
      hμ₀ (by rwa [abs_of_pos hpos] at hr) h x).congr_deriv (by simp)
  · exact (Dynamics.hasDerivAt_hyperbolicGreenCLM
      (r • ContinuousLinearMap.id ℝ ℝ) (ContinuousLinearMap.id ℝ ℝ) zero_le_one
      (fun u _ y ↦ by simp [abs_exp_smul_id_real])
      (fun _ _ _ ↦ clm_id_sub_id_norm_le (r • ContinuousLinearMap.id ℝ ℝ) _ _ _)
      hμ₀ (by rwa [abs_of_nonpos (not_lt.mp hpos)] at hr) h x).congr_deriv (by simp)

private lemma realGreenOp_eq_of_neg {r : ℝ} (hr0 : r < 0) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hr : μ < |r|)
    (h : B_mu μ) (x : ℝ) :
    realGreenOp r hμ₀ hr h x = ∫ s : ℝ in Set.Iic x, Real.exp (r * (x - s)) * h s := by
  dsimp only [realGreenOp]
  split_ifs with hpos
  · exfalso; linarith
  · simp [Dynamics.hyperbolicGreenCLM_apply, Dynamics.hyperbolicGreenIntegral_def, exp_smul_id_real]

private lemma realGreenOp_eq_of_pos {r : ℝ} (hr0 : 0 < r) {μ : ℝ} (hμ₀ : 0 ≤ μ) (hr : μ < |r|)
    (h : B_mu μ) (x : ℝ) :
    realGreenOp r hμ₀ hr h x = -∫ s : ℝ in Set.Ioi x, Real.exp (r * (x - s)) * h s := by
  dsimp only [realGreenOp]
  split_ifs
  simp [Dynamics.hyperbolicGreenCLM_apply, Dynamics.hyperbolicGreenIntegral_def, exp_smul_id_real]

/-- Green's function representation of `L⁻¹`: when `Δ(λ)` has three distinct real roots
`λ₁ < λ₂ < 0 < λ₃` and `0 ≤ μ < min (-λ₂) λ₃`, for every `h : B_μ` and `t : ℝ`,
`(L⁻¹ h)(t) = ∫_{-∞}^∞ G(t - s) h(s) ds`. -/
theorem diffOpInvWeighted_eq_greenConvolution {c D β μ lam₁ lam₂ lam₃ : ℝ}
    (hc : 0 < c) (hD : 0 < D) (hβ : 0 < β)
    (h₁₂ : lam₁ < lam₂) (h₂₀ : lam₂ < 0) (h₀₃ : 0 < lam₃)
    (hr₁ : charPoly c D β (lam₁ : ℂ) = 0)
    (hr₂ : charPoly c D β (lam₂ : ℂ) = 0)
    (hr₃ : charPoly c D β (lam₃ : ℂ) = 0)
    (hμ₀ : 0 ≤ μ) (hμ : μ < min (-lam₂) lam₃)
    (h : B_mu μ) (t : ℝ) :
    diffOpInvWeighted c D β μ hc hD hβ hμ₀
      (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ) h t =
      ∫ s : ℝ, greenKernel c lam₁ lam₂ lam₃ (t - s) * h s := by
  have h₂₃ : lam₂ < lam₃ := h₂₀.trans h₀₃
  have h₁₃ : lam₁ < lam₃ := h₁₂.trans h₂₃
  have h₁₀ : lam₁ < 0 := h₁₂.trans h₂₀
  have hgap₁ : μ < |lam₁| := by
    rw [abs_of_neg h₁₀]; linarith [lt_of_lt_of_le hμ (min_le_left (-lam₂) lam₃)]
  have hgap₂ : μ < |lam₂| := by
    rw [abs_of_neg h₂₀]; exact lt_of_lt_of_le hμ (min_le_left _ _)
  have hgap₃ : μ < |lam₃| := by
    rw [abs_of_pos h₀₃]; exact lt_of_lt_of_le hμ (min_le_right _ _)
  let T₁ := realGreenOp lam₁ hμ₀ hgap₁
  let T₂ := realGreenOp lam₂ hμ₀ hgap₂
  let T₃ := realGreenOp lam₃ hμ₀ hgap₃
  let A₁ := greenCoeff₁ c lam₁ lam₂ lam₃
  let A₂ := greenCoeff₂ c lam₁ lam₂ lam₃
  let A₃ := greenCoeff₃ c lam₁ lam₂ lam₃
  let w : ℝ → ℝ := fun x ↦ -A₁ * T₁ h x - A₂ * T₂ h x - A₃ * T₃ h x
  have hconv : w t = ∫ s : ℝ, greenKernel c lam₁ lam₂ lam₃ (t - s) * h s := by
    have hM : ∀ s : ℝ, ‖h s‖ ≤ ‖h‖ * Real.exp (μ * |s|) :=
      fun s ↦ (h.norm_apply_le_exp_mul_norm s).trans_eq (mul_comm _ _)
    have hint1 : IntegrableOn (fun s ↦ Real.exp (lam₁ * (t - s)) * h s) (Set.Iic t) := by
      have hs : ∀ u ≥ 0, ∀ x : ℝ,
          ‖NormedSpace.exp (u • (lam₁ • ContinuousLinearMap.id ℝ ℝ))
            (ContinuousLinearMap.id ℝ ℝ x)‖ ≤ 1 * Real.exp (-(-lam₁) * u) * ‖x‖ :=
        fun u _ x ↦ by simp [abs_exp_smul_id_real]
      change IntegrableOn (fun s ↦ Real.exp (lam₁ * (t - s)) * h.toFun s) (Set.Iic t)
      simpa [exp_smul_id_real] using Dynamics.integrableOn_hyperbolicGreen_stable zero_le_one hs
        hμ₀ (by rwa [abs_of_neg h₁₀] at hgap₁) h.continuous_toFun hM t
    have hint2 : IntegrableOn (fun s ↦ Real.exp (lam₂ * (t - s)) * h s) (Set.Iic t) := by
      have hs : ∀ u ≥ 0, ∀ x : ℝ,
          ‖NormedSpace.exp (u • (lam₂ • ContinuousLinearMap.id ℝ ℝ))
            (ContinuousLinearMap.id ℝ ℝ x)‖ ≤ 1 * Real.exp (-(-lam₂) * u) * ‖x‖ :=
        fun u _ x ↦ by simp [abs_exp_smul_id_real]
      change IntegrableOn (fun s ↦ Real.exp (lam₂ * (t - s)) * h.toFun s) (Set.Iic t)
      simpa [exp_smul_id_real] using Dynamics.integrableOn_hyperbolicGreen_stable zero_le_one hs
        hμ₀ (by rwa [abs_of_neg h₂₀] at hgap₂) h.continuous_toFun hM t
    have hint3 : IntegrableOn (fun s ↦ Real.exp (lam₃ * (t - s)) * h s) (Set.Ioi t) := by
      have hu : ∀ u ≤ 0, ∀ x : ℝ,
          ‖NormedSpace.exp (u • (lam₃ • ContinuousLinearMap.id ℝ ℝ))
            (x - (0 : ℝ →L[ℝ] ℝ) x)‖ ≤ 1 * Real.exp (lam₃ * u) * ‖x‖ :=
        fun u _ x ↦ by simp [abs_exp_smul_id_real]
      change IntegrableOn (fun s ↦ Real.exp (lam₃ * (t - s)) * h.toFun s) (Set.Ioi t)
      simpa [exp_smul_id_real] using Dynamics.integrableOn_hyperbolicGreen_unstable zero_le_one hu
        hμ₀ (by rwa [abs_of_pos h₀₃] at hgap₃) h.continuous_toFun hM t
    have hint_left : IntegrableOn (fun s ↦ greenKernel c lam₁ lam₂ lam₃ (t - s) * h s)
        (Set.Iic t) := by
      refine IntegrableOn.congr_fun ((hint1.const_mul A₁).add (hint2.const_mul A₂)).neg
        (fun s hs ↦ ?_) measurableSet_Iic
      have hts : 0 ≤ t - s := sub_nonneg.mpr (Set.mem_Iic.mp hs)
      simp only [greenKernel_apply, not_lt.mpr hts, ↓reduceIte, Pi.neg_apply, Pi.add_apply]
      ring
    have hint_right : IntegrableOn (fun s ↦ greenKernel c lam₁ lam₂ lam₃ (t - s) * h s)
        (Set.Ioi t) := by
      refine IntegrableOn.congr_fun (hint3.const_mul A₃) (fun s hs ↦ ?_) measurableSet_Ioi
      have hts : t - s < 0 := sub_neg.mpr (Set.mem_Ioi.mp hs)
      simp only [greenKernel_apply, hts, ↓reduceIte]
      ring
    have hsplit : ∫ s : ℝ, greenKernel c lam₁ lam₂ lam₃ (t - s) * h s =
        (∫ s : ℝ in Set.Iic t, greenKernel c lam₁ lam₂ lam₃ (t - s) * h s) +
        ∫ s : ℝ in Set.Ioi t, greenKernel c lam₁ lam₂ lam₃ (t - s) * h s := by
      rw [← setIntegral_union (@Iic_disjoint_Ioi ℝ _ t t le_rfl) measurableSet_Ioi
        hint_left hint_right, Set.Iic_union_Ioi, setIntegral_univ]
    have hIic : ∫ s : ℝ in Set.Iic t, greenKernel c lam₁ lam₂ lam₃ (t - s) * h s =
        -A₁ * T₁ h t - A₂ * T₂ h t := by
      have hIic0 : (∫ s : ℝ in Set.Iic t, greenKernel c lam₁ lam₂ lam₃ (t - s) * h s) =
          ∫ s : ℝ in Set.Iic t,
            -(A₁ * (Real.exp (lam₁ * (t - s)) * h s)) - A₂ * (Real.exp (lam₂ * (t - s)) * h s) :=
        setIntegral_congr_fun measurableSet_Iic fun s hs ↦ by
          have hts : 0 ≤ t - s := sub_nonneg.mpr (Set.mem_Iic.mp hs)
          simp only [greenKernel_apply, not_lt.mpr hts, ↓reduceIte]
          ring
      have hIic1 : (∫ s : ℝ in Set.Iic t, Real.exp (lam₁ * (t - s)) * h s) = T₁ h t :=
        (realGreenOp_eq_of_neg h₁₀ hμ₀ hgap₁ h t).symm
      have hIic2 : (∫ s : ℝ in Set.Iic t, Real.exp (lam₂ * (t - s)) * h s) = T₂ h t :=
        (realGreenOp_eq_of_neg h₂₀ hμ₀ hgap₂ h t).symm
      have hIic3 : (∫ s : ℝ in Set.Iic t,
          -(A₁ * (Real.exp (lam₁ * (t - s)) * h s)) - A₂ * (Real.exp (lam₂ * (t - s)) * h s)) =
          (∫ s : ℝ in Set.Iic t, -(A₁ * (Real.exp (lam₁ * (t - s)) * h s))) -
          ∫ s : ℝ in Set.Iic t, A₂ * (Real.exp (lam₂ * (t - s)) * h s) :=
        integral_sub (hint1.const_mul A₁).neg (hint2.const_mul A₂)
      rw [hIic0, hIic3, integral_neg, integral_const_mul, integral_const_mul, hIic1, hIic2]
      ring
    have hIoi : ∫ s : ℝ in Set.Ioi t, greenKernel c lam₁ lam₂ lam₃ (t - s) * h s =
        -A₃ * T₃ h t := by
      have hIoi1 : (∫ s : ℝ in Set.Ioi t, greenKernel c lam₁ lam₂ lam₃ (t - s) * h s) =
          ∫ s : ℝ in Set.Ioi t, A₃ * (Real.exp (lam₃ * (t - s)) * h s) :=
        setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
          have hts : t - s < 0 := sub_neg.mpr (Set.mem_Ioi.mp hs)
          simp only [greenKernel_apply, hts, ↓reduceIte, mul_assoc]
          rfl
      rw [hIoi1, integral_const_mul, realGreenOp_eq_of_pos h₀₃ hμ₀ hgap₃ h t]
      ring
    rw [hsplit, hIic, hIoi]
    ring
  have hdT₁ : ∀ x, HasDerivAt (T₁ h) (lam₁ * T₁ h x + h x) x :=
    realGreenOp_hasDerivAt lam₁ hμ₀ hgap₁ h
  have hdT₂ : ∀ x, HasDerivAt (T₂ h) (lam₂ * T₂ h x + h x) x :=
    realGreenOp_hasDerivAt lam₂ hμ₀ hgap₂ h
  have hdT₃ : ∀ x, HasDerivAt (T₃ h) (lam₃ * T₃ h x + h x) x :=
    realGreenOp_hasDerivAt lam₃ hμ₀ hgap₃ h
  have hsum0 : A₁ + A₂ + A₃ = 0 := greenCoeff_sum_zero hc.ne' h₁₂.ne h₁₃.ne h₂₃.ne
  have hsum1 : lam₁ * A₁ + lam₂ * A₂ + lam₃ * A₃ = 0 :=
    greenCoeff_mul_sum_zero hc.ne' h₁₂.ne h₁₃.ne h₂₃.ne
  have hsum2 : -(lam₁ ^ 2 * A₁ + lam₂ ^ 2 * A₂ + lam₃ ^ 2 * A₃) = 1 / c :=
    greenCoeff_sq_sum hc.ne' h₁₂.ne h₁₃.ne h₂₃.ne
  have hdw1 : ∀ x, HasDerivAt w
      (-A₁ * lam₁ * T₁ h x - A₂ * lam₂ * T₂ h x - A₃ * lam₃ * T₃ h x) x := fun x ↦ by
    have hd := (((hdT₁ x).const_mul (-A₁)).sub ((hdT₂ x).const_mul A₂)).sub
      ((hdT₃ x).const_mul A₃)
    have hfn : w =ᶠ[nhds x] fun y ↦ -A₁ * T₁ h y - A₂ * T₂ h y - A₃ * T₃ h y :=
      Filter.Eventually.of_forall fun _ ↦ rfl
    exact (hd.congr_of_eventuallyEq hfn).congr_deriv (by linear_combination -h x * hsum0)
  have hdw1_eq : deriv w =
      fun x ↦ -A₁ * lam₁ * T₁ h x - A₂ * lam₂ * T₂ h x - A₃ * lam₃ * T₃ h x :=
    funext fun x ↦ (hdw1 x).deriv
  have hdw2 : ∀ x, HasDerivAt (deriv w)
      (-A₁ * lam₁ ^ 2 * T₁ h x - A₂ * lam₂ ^ 2 * T₂ h x - A₃ * lam₃ ^ 2 * T₃ h x) x := fun x ↦ by
    rw [hdw1_eq]
    have hd := (((hdT₁ x).const_mul (-A₁ * lam₁)).sub ((hdT₂ x).const_mul (A₂ * lam₂))).sub
      ((hdT₃ x).const_mul (A₃ * lam₃))
    have hfn : (fun y ↦ -A₁ * lam₁ * T₁ h y - A₂ * lam₂ * T₂ h y - A₃ * lam₃ * T₃ h y) =ᶠ[nhds x]
        fun y ↦ (-A₁ * lam₁) * T₁ h y - (A₂ * lam₂) * T₂ h y - (A₃ * lam₃) * T₃ h y :=
      Filter.Eventually.of_forall fun y ↦ by ring
    exact (hd.congr_of_eventuallyEq hfn).congr_deriv (by linear_combination -h x * hsum1)
  have hdw2_eq : iteratedDeriv 2 w =
      fun x ↦ -A₁ * lam₁ ^ 2 * T₁ h x - A₂ * lam₂ ^ 2 * T₂ h x - A₃ * lam₃ ^ 2 * T₃ h x :=
    funext fun x ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, (hdw2 x).deriv]
  have hdw3 : ∀ x, HasDerivAt (iteratedDeriv 2 w)
      (-A₁ * lam₁ ^ 3 * T₁ h x - A₂ * lam₂ ^ 3 * T₂ h x - A₃ * lam₃ ^ 3 * T₃ h x +
        (1 / c) * h x) x := fun x ↦ by
    rw [hdw2_eq]
    have hd := (((hdT₁ x).const_mul (-A₁ * lam₁ ^ 2)).sub
      ((hdT₂ x).const_mul (A₂ * lam₂ ^ 2))).sub ((hdT₃ x).const_mul (A₃ * lam₃ ^ 2))
    have hfn : (fun y ↦ -A₁ * lam₁ ^ 2 * T₁ h y - A₂ * lam₂ ^ 2 * T₂ h y -
        A₃ * lam₃ ^ 2 * T₃ h y) =ᶠ[nhds x]
        fun y ↦ (-A₁ * lam₁ ^ 2) * T₁ h y - (A₂ * lam₂ ^ 2) * T₂ h y -
          (A₃ * lam₃ ^ 2) * T₃ h y :=
      Filter.Eventually.of_forall fun y ↦ by ring
    exact (hd.congr_of_eventuallyEq hfn).congr_deriv (by linear_combination h x * hsum2)
  have hdw3_eq : iteratedDeriv 3 w = fun x ↦
      -A₁ * lam₁ ^ 3 * T₁ h x - A₂ * lam₂ ^ 3 * T₂ h x - A₃ * lam₃ ^ 3 * T₃ h x +
        (1 / c) * h x :=
    funext fun x ↦ by rw [iteratedDeriv_succ, (hdw3 x).deriv]
  have hw_cd : ContDiff ℝ 3 w := by
    have hcont3 : Continuous (iteratedDeriv 3 w) := by
      rw [hdw3_eq]
      exact (((continuous_const.mul (T₁ h).continuous_toFun).sub
        (continuous_const.mul (T₂ h).continuous_toFun)).sub
        (continuous_const.mul (T₃ h).continuous_toFun)).add
        (continuous_const.mul h.continuous_toFun)
    have hcd2 : ContDiff ℝ (1 : ℕ) (iteratedDeriv 2 w) := by
      refine contDiff_one_iff_deriv.2 ⟨fun x ↦ (hdw3 x).differentiableAt, ?_⟩
      have h3 : deriv (iteratedDeriv 2 w) = iteratedDeriv 3 w := by
        conv_rhs => rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
      rw [h3]; exact hcont3
    have hcd1 : ContDiff ℝ (2 : ℕ) (deriv w) := by
      refine (contDiff_succ_iff_deriv (n := (1 : ℕ))).2
        ⟨fun x ↦ (hdw2 x).differentiableAt, fun hω ↦ absurd hω (by decide), ?_⟩
      have h2 : deriv (deriv w) = iteratedDeriv 2 w := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      rw [h2]; exact hcd2
    exact (contDiff_succ_iff_deriv (n := (2 : ℕ))).2
      ⟨fun x ↦ (hdw1 x).differentiableAt, fun hω ↦ absurd hω (by decide), hcd1⟩
  have hw_w : Dynamics.MemExpWeighted μ w := by
    change Dynamics.MemExpWeighted μ
      ((-A₁) • (T₁ h : ℝ → ℝ) - A₂ • (T₂ h : ℝ → ℝ) - A₃ • (T₃ h : ℝ → ℝ))
    exact (((T₁ h).memExpWeighted.smul (-A₁)).sub ((T₂ h).memExpWeighted.smul A₂)).sub
      ((T₃ h).memExpWeighted.smul A₃)
  have hdw1_w : Dynamics.MemExpWeighted μ (deriv w) := by
    rw [hdw1_eq]
    change Dynamics.MemExpWeighted μ
      ((-A₁ * lam₁) • (T₁ h : ℝ → ℝ) - (A₂ * lam₂) • (T₂ h : ℝ → ℝ) -
        (A₃ * lam₃) • (T₃ h : ℝ → ℝ))
    exact (((T₁ h).memExpWeighted.smul (-A₁ * lam₁)).sub
      ((T₂ h).memExpWeighted.smul (A₂ * lam₂))).sub
      ((T₃ h).memExpWeighted.smul (A₃ * lam₃))
  have hdw2_w : Dynamics.MemExpWeighted μ (iteratedDeriv 2 w) := by
    rw [hdw2_eq]
    change Dynamics.MemExpWeighted μ
      ((-A₁ * lam₁ ^ 2) • (T₁ h : ℝ → ℝ) - (A₂ * lam₂ ^ 2) • (T₂ h : ℝ → ℝ) -
        (A₃ * lam₃ ^ 2) • (T₃ h : ℝ → ℝ))
    exact (((T₁ h).memExpWeighted.smul (-A₁ * lam₁ ^ 2)).sub
      ((T₂ h).memExpWeighted.smul (A₂ * lam₂ ^ 2))).sub
      ((T₃ h).memExpWeighted.smul (A₃ * lam₃ ^ 2))
  have hdw3_w : Dynamics.MemExpWeighted μ (iteratedDeriv 3 w) := by
    rw [hdw3_eq]
    change Dynamics.MemExpWeighted μ
      ((-A₁ * lam₁ ^ 3) • (T₁ h : ℝ → ℝ) - (A₂ * lam₂ ^ 3) • (T₂ h : ℝ → ℝ) -
        (A₃ * lam₃ ^ 3) • (T₃ h : ℝ → ℝ) + (1 / c) • (h : ℝ → ℝ))
    exact ((((T₁ h).memExpWeighted.smul (-A₁ * lam₁ ^ 3)).sub
      ((T₂ h).memExpWeighted.smul (A₂ * lam₂ ^ 3))).sub
      ((T₃ h).memExpWeighted.smul (A₃ * lam₃ ^ 3))).add (h.memExpWeighted.smul (1 / c))
  let w_bc : BC3_mu μ := ⟨w, hw_cd, hw_w, hdw1_w, hdw2_w, hdw3_w⟩
  have hLw : diffOpWeighted c D β μ w_bc = h := by
    ext x
    have hR₁ : charPolyReal c D β lam₁ = 0 :=
      Complex.ofReal_injective (by rw [← charPoly_ofReal, hr₁, Complex.ofReal_zero])
    have hR₂ : charPolyReal c D β lam₂ = 0 :=
      Complex.ofReal_injective (by rw [← charPoly_ofReal, hr₂, Complex.ofReal_zero])
    have hR₃ : charPolyReal c D β lam₃ = 0 :=
      Complex.ofReal_injective (by rw [← charPoly_ofReal, hr₃, Complex.ofReal_zero])
    simp only [charPolyReal_apply] at hR₁ hR₂ hR₃
    have hdw1_x : deriv w x = -A₁ * lam₁ * T₁ h x - A₂ * lam₂ * T₂ h x - A₃ * lam₃ * T₃ h x :=
      congrFun hdw1_eq x
    have hdw2_x : iteratedDeriv 2 w x =
        -A₁ * lam₁ ^ 2 * T₁ h x - A₂ * lam₂ ^ 2 * T₂ h x - A₃ * lam₃ ^ 2 * T₃ h x :=
      congrFun hdw2_eq x
    have hdw3_x : iteratedDeriv 3 w x =
        -A₁ * lam₁ ^ 3 * T₁ h x - A₂ * lam₂ ^ 3 * T₂ h x - A₃ * lam₃ ^ 3 * T₃ h x +
          (1 / c) * h x :=
      congrFun hdw3_eq x
    rw [diffOpWeighted_apply, diffOp_apply]
    change c * iteratedDeriv 3 w x + D * iteratedDeriv 2 w x - c * deriv w x - β * w x = h x
    rw [hdw1_x, hdw2_x, hdw3_x]
    have hcne : c ≠ 0 := hc.ne'
    calc c * (-A₁ * lam₁ ^ 3 * T₁ h x - A₂ * lam₂ ^ 3 * T₂ h x - A₃ * lam₃ ^ 3 * T₃ h x +
            (1 / c) * h x) +
          D * (-A₁ * lam₁ ^ 2 * T₁ h x - A₂ * lam₂ ^ 2 * T₂ h x - A₃ * lam₃ ^ 2 * T₃ h x) -
          c * (-A₁ * lam₁ * T₁ h x - A₂ * lam₂ * T₂ h x - A₃ * lam₃ * T₃ h x) -
          β * (-A₁ * T₁ h x - A₂ * T₂ h x - A₃ * T₃ h x)
        = -A₁ * (c * lam₁ ^ 3 + D * lam₁ ^ 2 - c * lam₁ - β) * T₁ h x -
          A₂ * (c * lam₂ ^ 3 + D * lam₂ ^ 2 - c * lam₂ - β) * T₂ h x -
          A₃ * (c * lam₃ ^ 3 + D * lam₃ ^ 2 - c * lam₃ - β) * T₃ h x +
          (c * (1 / c)) * h x := by ring
      _ = h x := by rw [hR₁, hR₂, hR₃]; simp [hcne]
  have hinv_eq : diffOpInvWeighted c D β μ hc hD hβ hμ₀
      (spectralGap_of_three_roots hc h₁₂ h₂₀ h₀₃ hr₁ hr₂ hr₃ hμ) h = w_bc := by
    conv_lhs => rw [← hLw]
    exact diffOpInvWeighted_left_inv hc hD hβ hμ₀ _ w_bc
  rw [hinv_eq, ← hconv]
  rfl

end WeightedInvertibility

end Papers.arxiv_2510_22349

end

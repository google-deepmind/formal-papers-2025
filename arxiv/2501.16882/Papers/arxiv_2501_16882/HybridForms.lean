module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Burman, Peter Hansbo, Mats G. Larson,
   "Hybridized Augmented Lagrangian Methods for Contact Problems", arXiv:2501.16882 (v1),
   https://arxiv.org/abs/2501.16882. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_16882.ContactConstraints

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Hybridized Nitsche Operators, Variational Forms, and Augmented Lagrangian

This module defines the hybridized two-body contact product displacement spaces, finite element
submodules, Nitsche boundary stress operators, active elastic and boundary variational forms, and
the augmented Lagrangian energy functional together with its directional Gâteaux derivative under
standard Lean axioms.

## Main declarations

* Scenarios & displacement spaces: `HybridCase`, `ProductDisp`, `mkProductDisp`,
  `discreteProductSubmodule`, `discreteProductLinearEquiv`, `nitschePenalty`.
* Jump & Nitsche stress operators: `jumpDisp`, `jumpDispCLM`, `nitscheStressDeriv`,
  `nitscheNormalStress`, `nitscheStressOp`, `nitscheStressOp_equality_eq_add`.
* Elastic, forcing, and boundary forms: `activeFormA`, `activeEnergyNormSq`, `activeEnergyNorm`,
  `abs_activeFormA_le`, `activeEnergyNorm_add_le`, `activeEnergyNormSq_add_le`, `formL`,
  `activeDualNormSq`, `abs_formL_le_activeDualNorm_mul_activeEnergyNorm`, `formBi`, `formB`,
  `formCi`, `formC`, `stressSeminormSq`, `stressSeminorm`, `formA`, `augmentedLagrangian`,
  `hasDerivAt_augmentedLagrangian_line`.

## Source correspondence

Corresponds to `contact-hybrid-arXiv.tex` (`arXiv:2501.16882v1`):
* Section 2.2 (eqs. (22)--(25), lines 202--301):
  `ProductDisp`, `discreteProductSubmodule`, `nitschePenalty`, `nitscheNormalStress`,
  `nitscheStressOp`, `augmentedLagrangian`.
* Section 2.3 (eqs. (33), (34)--(42), lines 306--348):
  `HybridCase`, `activeFormA`, `formL`, `formBi`, `formB`, `formCi`, `formC`,
  `nitscheStressDeriv`, `formA`, `hasDerivAt_augmentedLagrangian_line`.
* Section 3.1 (eq. (45), lines 352--377):
  `activeEnergyNormSq`, `activeEnergyNorm`, `abs_activeFormA_le`.

## Formalization notes

In `arXiv:2501.16882v1` Section 2.2:
* lines 206--222 and lines 288--291 define `V_0` as `\IR^d`-valued displacement fields
  (`W = V_0 \oplus V_1 \oplus V_2`) while lines 288--291 couple only through the scalar normal
  displacement jump `[v_n]_0` in Case 1 (`a_0 = 0`, `l_0 = 0`); unless `V_{h,0}` is restricted to
  normal displacement (or a tangential stabilizing form is added), tangential components of `v_0`
  lie in the kernel of `[v_n]_i` and preclude uniqueness (counterexample in
  `ContactCounterexamples.lean`).
* line 280 writes `\frac12 \gamma_0^{-1} \| \sigma_n (\bfv_i)) \|^2` with an extraneous closing
  parenthesis; the mathematical formula is unaffected.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_16882

open Filter MeasureTheory Metric Module Set Submodule WithLp
open scoped ENNReal InnerProductSpace NNReal Topology

/-! ### 1. Active Scenarios, Product Displacement Spaces, and Discrete Submodules -/

/-- Selector for the active index set `I_a`: `case1` (`I_a = {1, 2}`, auxiliary interstitial
hybrid space with `a₀ = 0, l₀ = 0`) and `case2` (`I_a = {0, 1, 2}`, physical modeling hybrid
space). -/
inductive HybridCase : Type
  | case1
  | case2
  deriving DecidableEq, Repr

/-- Product displacement space `W = V₀ ⊕ V₁ ⊕ V₂` endowed with the `ℓ²` product norm/inner
product. -/
abbrev ProductDisp (V₀ : Type*) (V : Fin 2 → Type*) : Type _ :=
  WithLp 2 (V₀ × PiLp 2 V)

/-- Constructor for elements of `ProductDisp V₀ V` from a hybrid component `v₀ : V₀` and body
components `vBody : ∀ i : Fin 2, V i`. -/
@[expose]
def mkProductDisp {V₀ : Type*} {V : Fin 2 → Type*} (v₀ : V₀) (vBody : ∀ i : Fin 2, V i) :
    ProductDisp V₀ V :=
  WithLp.toLp 2 (v₀, WithLp.toLp 2 vBody)

/-- Definitional unfolding of `mkProductDisp`. -/
theorem mkProductDisp_def {V₀ : Type*} {V : Fin 2 → Type*} (v₀ : V₀)
    (vBody : ∀ i : Fin 2, V i) :
    mkProductDisp v₀ vBody = WithLp.toLp 2 (v₀, WithLp.toLp 2 vBody) := rfl

/-- Hybrid component projection of `mkProductDisp`. -/
@[simp, grind =]
theorem mkProductDisp_fst {V₀ : Type*} {V : Fin 2 → Type*} (v₀ : V₀)
    (vBody : ∀ i : Fin 2, V i) : (mkProductDisp v₀ vBody).fst = v₀ := rfl

/-- Body component projection of `mkProductDisp` at index `i : Fin 2`. -/
@[simp, grind =]
theorem mkProductDisp_snd {V₀ : Type*} {V : Fin 2 → Type*} (v₀ : V₀)
    (vBody : ∀ i : Fin 2, V i) (i : Fin 2) : (mkProductDisp v₀ vBody).snd i = vBody i := rfl

/-- Extensionality for `ProductDisp V₀ V`. -/
@[ext]
theorem productDisp_ext {V₀ : Type*} {V : Fin 2 → Type*} {v w : ProductDisp V₀ V}
    (hfst : v.fst = w.fst) (hsnd : ∀ i : Fin 2, v.snd i = w.snd i) : v = w := by
  apply WithLp.ofLp_injective 2
  exact Prod.ext hfst (PiLp.ext hsnd)

/-- Product finite element submodule `W_h = V_{h,0} ⊕ V_{h,1} ⊕ V_{h,2}` inside
`ProductDisp V₀ V`. -/
@[expose]
def discreteProductSubmodule {V₀ : Type*} {V : Fin 2 → Type*}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i)) :
    Submodule ℝ (ProductDisp V₀ V) where
  carrier := {v | v.fst ∈ Vh₀ ∧ ∀ i : Fin 2, v.snd i ∈ Vh i}
  add_mem' hv hw := ⟨Vh₀.add_mem hv.1 hw.1, fun i ↦ (Vh i).add_mem (hv.2 i) (hw.2 i)⟩
  zero_mem' := ⟨Vh₀.zero_mem, fun i ↦ (Vh i).zero_mem⟩
  smul_mem' c _ hv := ⟨Vh₀.smul_mem c hv.1, fun i ↦ (Vh i).smul_mem c (hv.2 i)⟩

/-- Definitional characterization of membership in `discreteProductSubmodule`. -/
@[simp, grind =]
theorem mem_discreteProductSubmodule {V₀ : Type*} {V : Fin 2 → Type*}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    {v : ProductDisp V₀ V} :
    v ∈ discreteProductSubmodule Vh₀ Vh ↔ v.fst ∈ Vh₀ ∧ ∀ i : Fin 2, v.snd i ∈ Vh i :=
  Iff.rfl

/-- Constructor membership in `discreteProductSubmodule`. -/
theorem mkProductDisp_mem_discreteProductSubmodule {V₀ : Type*} {V : Fin 2 → Type*}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    {v₀ : V₀} (hv₀ : v₀ ∈ Vh₀) {vBody : ∀ i : Fin 2, V i} (hvBody : ∀ i, vBody i ∈ Vh i) :
    mkProductDisp v₀ vBody ∈ discreteProductSubmodule Vh₀ Vh :=
  ⟨hv₀, hvBody⟩

/-- Linear equivalence between `discreteProductSubmodule Vh₀ Vh` and the product
`Vh₀ × (∀ i : Fin 2, Vh i)`. -/
@[expose]
def discreteProductLinearEquiv {V₀ : Type*} {V : Fin 2 → Type*}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i)) :
    discreteProductSubmodule Vh₀ Vh ≃ₗ[ℝ] (Vh₀ × ∀ i : Fin 2, Vh i) where
  toFun v := (⟨v.1.fst, v.2.1⟩, fun i ↦ ⟨v.1.snd i, v.2.2 i⟩)
  invFun p := ⟨mkProductDisp p.1.1 (fun i ↦ (p.2 i).1), ⟨p.1.2, fun i ↦ (p.2 i).2⟩⟩
  left_inv v := by ext i <;> rfl
  right_inv p := by ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finite-dimensionality of `discreteProductSubmodule Vh₀ Vh` when `Vh₀` and each `Vh i` are
finite-dimensional. -/
scoped instance instFiniteDimensionalDiscreteProductSubmodule {V₀ : Type*} {V : Fin 2 → Type*}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    [FiniteDimensional ℝ Vh₀] [∀ i, FiniteDimensional ℝ (Vh i)] :
    FiniteDimensional ℝ (discreteProductSubmodule Vh₀ Vh) :=
  (discreteProductLinearEquiv Vh₀ Vh).symm.finiteDimensional

/-- Mesh-scaled Nitsche penalty parameter `γ_i = γ₀ * h_i⁻¹`. -/
@[expose]
def nitschePenalty (γ₀ hᵢ : ℝ) : ℝ := γ₀ * hᵢ⁻¹

/-- Definitional unfolding of `nitschePenalty`. -/
theorem nitschePenalty_def (γ₀ hᵢ : ℝ) : nitschePenalty γ₀ hᵢ = γ₀ * hᵢ⁻¹ := rfl

/-! ### 2. Boundary Stress Form `c` -/

section FormC

variable {V₀ : Type*} {V : Fin 2 → Type*}
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
  {α : Fin 2 → Type*} [∀ i, MeasurableSpace (α i)] (μC : ∀ i, Measure (α i))

/-- Boundary stress bilinear form `c_i(v, w) = γ₀⁻¹ * h_i * ⟪σ_n(v_i), σ_n(w_i)⟫_ℝ`. -/
@[expose]
def formCi (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (γ₀ : ℝ) (h : Fin 2 → ℝ) (i : Fin 2) (v w : ProductDisp V₀ V) : ℝ :=
  γ₀⁻¹ * meshBoundaryInner (h i) (-(1 / 2)) (σn i (v.snd i)) (σn i (w.snd i))

/-- Definitional unfolding of `formCi`. -/
theorem formCi_def (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (γ₀ : ℝ) (h : Fin 2 → ℝ) (i : Fin 2) (v w : ProductDisp V₀ V) :
    formCi μC σn γ₀ h i v w = γ₀⁻¹ * h i * inner ℝ (σn i (v.snd i)) (σn i (w.snd i)) := by
  rw [formCi, meshBoundaryInner_neg_half, mul_assoc]

/-- Total boundary stress bilinear form `c(v, w) = ∑_{i=1}^2 c_i(v, w)`. -/
@[expose]
def formC (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (γ₀ : ℝ) (h : Fin 2 → ℝ) (v w : ProductDisp V₀ V) : ℝ :=
  ∑ i : Fin 2, formCi μC σn γ₀ h i v w

/-- Definitional unfolding of `formC`. -/
theorem formC_def (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (γ₀ : ℝ) (h : Fin 2 → ℝ) (v w : ProductDisp V₀ V) :
    formC μC σn γ₀ h v w = ∑ i : Fin 2, formCi μC σn γ₀ h i v w := rfl

/-- Symmetry of `formC`. -/
theorem formC_symm (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (γ₀ : ℝ) (h : Fin 2 → ℝ) (v w : ProductDisp V₀ V) :
    formC μC σn γ₀ h v w = formC μC σn γ₀ h w v := by
  simp only [formC, formCi_def, real_inner_comm]

/-- Squared boundary stress seminorm `‖v‖_c^2 = c(v, v)`. -/
@[expose]
def stressSeminormSq (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (γ₀ : ℝ) (h : Fin 2 → ℝ) (v : ProductDisp V₀ V) : ℝ :=
  formC μC σn γ₀ h v v

/-- Definitional unfolding of `stressSeminormSq`. -/
theorem stressSeminormSq_def (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (γ₀ : ℝ) (h : Fin 2 → ℝ) (v : ProductDisp V₀ V) :
    stressSeminormSq μC σn γ₀ h v =
      ∑ i : Fin 2, γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i (v.snd i)) := by
  simp only [stressSeminormSq, formC, formCi_def, meshBoundaryNormSq_neg_half,
    real_inner_self_eq_norm_sq, mul_assoc]

/-- Definitional `formC` identity for `stressSeminormSq`. -/
theorem stressSeminormSq_eq_formC (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (γ₀ : ℝ) (h : Fin 2 → ℝ) (v : ProductDisp V₀ V) :
    stressSeminormSq μC σn γ₀ h v = formC μC σn γ₀ h v v := rfl

/-- Boundary stress seminorm `‖v‖_c = √(c(v, v))`. -/
@[expose]
def stressSeminorm (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (γ₀ : ℝ) (h : Fin 2 → ℝ) (v : ProductDisp V₀ V) : ℝ :=
  Real.sqrt (stressSeminormSq μC σn γ₀ h v)

/-- Definitional unfolding of `stressSeminorm`. -/
theorem stressSeminorm_def (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (γ₀ : ℝ) (h : Fin 2 → ℝ) (v : ProductDisp V₀ V) :
    stressSeminorm μC σn γ₀ h v = Real.sqrt (stressSeminormSq μC σn γ₀ h v) := rfl

/-- Nonnegativity of `stressSeminormSq` when `0 ≤ γ₀` and `∀ i, 0 ≤ h i`. -/
theorem stressSeminormSq_nonneg {γ₀ : ℝ} (hγ : 0 ≤ γ₀) {h : Fin 2 → ℝ} (hh : ∀ i, 0 ≤ h i)
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i)) (v : ProductDisp V₀ V) :
    0 ≤ stressSeminormSq μC σn γ₀ h v := by
  rw [stressSeminormSq_def]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (inv_nonneg.mpr hγ) (meshBoundaryNormSq_nonneg (hh i) _ _)

/-- Squaring `stressSeminorm` recovers `stressSeminormSq` when `0 ≤ γ₀` and `∀ i, 0 ≤ h i`. -/
theorem stressSeminorm_sq {γ₀ : ℝ} (hγ : 0 ≤ γ₀) {h : Fin 2 → ℝ} (hh : ∀ i, 0 ≤ h i)
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i)) (v : ProductDisp V₀ V) :
    stressSeminorm μC σn γ₀ h v ^ 2 = stressSeminormSq μC σn γ₀ h v :=
  Real.sq_sqrt (stressSeminormSq_nonneg μC hγ hh σn v)

/-- `stressSeminorm` is nonnegative. -/
theorem stressSeminorm_nonneg (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (γ₀ : ℝ) (h : Fin 2 → ℝ) (v : ProductDisp V₀ V) :
    0 ≤ stressSeminorm μC σn γ₀ h v :=
  Real.sqrt_nonneg _

end FormC

/-! ### 3. Nitsche Stress Operators, Active Forms, and Augmented Lagrangian -/

section FormCGroup

variable {V₀ : Type*} {V : Fin 2 → Type*}
  [NormedAddCommGroup V₀]
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  {α : Fin 2 → Type*} [∀ i, MeasurableSpace (α i)] (μC : ∀ i, Measure (α i))

/-- Left zero evaluation of `formC`. -/
@[simp, grind =]
theorem formC_zero_left (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (γ₀ : ℝ) (h : Fin 2 → ℝ) (w : ProductDisp V₀ V) :
    formC μC σn γ₀ h 0 w = 0 := by
  simp [formC, formCi_def]

/-- Right zero evaluation of `formC`. -/
@[simp, grind =]
theorem formC_zero_right (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (γ₀ : ℝ) (h : Fin 2 → ℝ) (v : ProductDisp V₀ V) :
    formC μC σn γ₀ h v 0 = 0 := by
  simp [formC, formCi_def]

/-- Left additivity of `formC`. -/
theorem formC_add_left (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (γ₀ : ℝ) (h : Fin 2 → ℝ) (v₁ v₂ w : ProductDisp V₀ V) :
    formC μC σn γ₀ h (v₁ + v₂) w = formC μC σn γ₀ h v₁ w + formC μC σn γ₀ h v₂ w := by
  simp only [formC, formCi_def, WithLp.add_snd, PiLp.add_apply, map_add, inner_add_left, mul_add,
    Finset.sum_add_distrib]

/-- Right additivity of `formC`. -/
theorem formC_add_right (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (γ₀ : ℝ) (h : Fin 2 → ℝ) (v w₁ w₂ : ProductDisp V₀ V) :
    formC μC σn γ₀ h v (w₁ + w₂) = formC μC σn γ₀ h v w₁ + formC μC σn γ₀ h v w₂ := by
  simp only [formC, formCi_def, WithLp.add_snd, PiLp.add_apply, map_add, inner_add_right, mul_add,
    Finset.sum_add_distrib]

/-- Left subtraction of `formC`. -/
theorem formC_sub_left (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (γ₀ : ℝ) (h : Fin 2 → ℝ) (v₁ v₂ w : ProductDisp V₀ V) :
    formC μC σn γ₀ h (v₁ - v₂) w = formC μC σn γ₀ h v₁ w - formC μC σn γ₀ h v₂ w := by
  simp only [formC, formCi_def, WithLp.sub_snd, PiLp.sub_apply, map_sub, inner_sub_left, mul_sub,
    Finset.sum_sub_distrib]

/-- Right subtraction of `formC`. -/
theorem formC_sub_right (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (γ₀ : ℝ) (h : Fin 2 → ℝ) (v w₁ w₂ : ProductDisp V₀ V) :
    formC μC σn γ₀ h v (w₁ - w₂) = formC μC σn γ₀ h v w₁ - formC μC σn γ₀ h v w₂ := by
  simp only [formC, formCi_def, WithLp.sub_snd, PiLp.sub_apply, map_sub, inner_sub_right, mul_sub,
    Finset.sum_sub_distrib]

end FormCGroup

section VariationalForms

variable {V₀ : Type*} {V : Fin 2 → Type*}
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
  [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
  {α : Fin 2 → Type*} [∀ i, MeasurableSpace (α i)] (μC : ∀ i, Measure (α i))

/-- Left scalar multiplication of `formC`. -/
theorem formC_smul_left (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (γ₀ : ℝ) (h : Fin 2 → ℝ) (c : ℝ) (v w : ProductDisp V₀ V) :
    formC μC σn γ₀ h (c • v) w = c * formC μC σn γ₀ h v w := by
  simp only [formC, formCi_def, WithLp.smul_snd, PiLp.smul_apply, map_smul,
    real_inner_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Right scalar multiplication of `formC`. -/
theorem formC_smul_right (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (γ₀ : ℝ) (h : Fin 2 → ℝ) (c : ℝ) (v w : ProductDisp V₀ V) :
    formC μC σn γ₀ h v (c • w) = c * formC μC σn γ₀ h v w := by
  simp only [formC, formCi_def, WithLp.smul_snd, PiLp.smul_apply, map_smul,
    real_inner_smul_right, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Normal displacement jump `[v_n]_i = jumpHybrid i v.fst - jumpBody i (v.snd i)` in `L²(μC i)`.
-/
@[expose]
def jumpDisp (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (i : Fin 2) (v : ProductDisp V₀ V) : Lp ℝ 2 (μC i) :=
  jumpHybrid i v.fst - jumpBody i (v.snd i)

/-- Definitional unfolding of `jumpDisp`. -/
theorem jumpDisp_def (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i)) (i : Fin 2) (v : ProductDisp V₀ V) :
    jumpDisp μC jumpHybrid jumpBody i v = jumpHybrid i v.fst - jumpBody i (v.snd i) := rfl

/-- `jumpDisp` vanishes at `0`. -/
@[simp, grind =]
theorem jumpDisp_zero (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i)) (i : Fin 2) :
    jumpDisp μC jumpHybrid jumpBody i 0 = 0 := by
  simp [jumpDisp]

/-- Additivity of `jumpDisp`. -/
theorem jumpDisp_add (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i)) (i : Fin 2)
    (v w : ProductDisp V₀ V) :
    jumpDisp μC jumpHybrid jumpBody i (v + w) =
      jumpDisp μC jumpHybrid jumpBody i v + jumpDisp μC jumpHybrid jumpBody i w := by
  simp only [jumpDisp, WithLp.add_fst, WithLp.add_snd, PiLp.add_apply, map_add]; abel

/-- Subtraction of `jumpDisp`. -/
theorem jumpDisp_sub (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i)) (i : Fin 2)
    (v w : ProductDisp V₀ V) :
    jumpDisp μC jumpHybrid jumpBody i (v - w) =
      jumpDisp μC jumpHybrid jumpBody i v - jumpDisp μC jumpHybrid jumpBody i w := by
  simp only [jumpDisp, WithLp.sub_fst, WithLp.sub_snd, PiLp.sub_apply, map_sub]; abel

/-- Scalar multiplication of `jumpDisp`. -/
theorem jumpDisp_smul (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i)) (i : Fin 2)
    (c : ℝ) (v : ProductDisp V₀ V) :
    jumpDisp μC jumpHybrid jumpBody i (c • v) =
      c • jumpDisp μC jumpHybrid jumpBody i v := by
  simp only [jumpDisp, WithLp.smul_fst, WithLp.smul_snd, PiLp.smul_apply, map_smul, smul_sub]

/-- `jumpDisp` packaged as a continuous linear map `ProductDisp V₀ V →L[ℝ] Lp ℝ 2 (μC i)`. -/
@[expose]
def jumpDispCLM (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i)) (i : Fin 2) :
    ProductDisp V₀ V →L[ℝ] Lp ℝ 2 (μC i) where
  toFun := jumpDisp μC jumpHybrid jumpBody i
  map_add' := jumpDisp_add μC jumpHybrid jumpBody i
  map_smul' := jumpDisp_smul μC jumpHybrid jumpBody i
  cont := by
    have h1 : Continuous fun v : ProductDisp V₀ V ↦ jumpHybrid i v.fst :=
      (jumpHybrid i).continuous.comp (WithLp.fstL 2 ℝ V₀ (PiLp 2 V)).continuous
    have h2 : Continuous fun v : ProductDisp V₀ V ↦ jumpBody i (v.snd i) :=
      (jumpBody i).continuous.comp
        ((PiLp.proj (𝕜 := ℝ) 2 V i).continuous.comp (WithLp.sndL 2 ℝ V₀ (PiLp 2 V)).continuous)
    exact h1.sub h2

/-- Evaluation of `jumpDispCLM`. -/
@[simp, grind =]
theorem jumpDispCLM_apply (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i)) (i : Fin 2) (v : ProductDisp V₀ V) :
    jumpDispCLM μC jumpHybrid jumpBody i v = jumpDisp μC jumpHybrid jumpBody i v := rfl

/-- Linearized Nitsche normal stress derivative
`DS_i(w) = σ_n(w_i) - γ₀ * h_i⁻¹ * [w_n]_i` as a linear map
`ProductDisp V₀ V →ₗ[ℝ] Lp ℝ 2 (μC i)`. -/
@[expose]
def nitscheStressDeriv (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (γ₀ : ℝ) (h : Fin 2 → ℝ) (i : Fin 2) :
    ProductDisp V₀ V →ₗ[ℝ] Lp ℝ 2 (μC i) where
  toFun w := σn i (w.snd i) - nitschePenalty γ₀ (h i) • jumpDisp μC jumpHybrid jumpBody i w
  map_add' w₁ w₂ := by
    simp only [WithLp.add_snd, PiLp.add_apply, map_add,
      jumpDisp_add μC jumpHybrid jumpBody i w₁ w₂, smul_add]
    abel
  map_smul' c w := by
    simp only [WithLp.smul_snd, PiLp.smul_apply, map_smul,
      jumpDisp_smul μC jumpHybrid jumpBody i c w, smul_comm c, RingHom.id_apply, smul_sub]

/-- Definitional unfolding of `nitscheStressDeriv`. -/
theorem nitscheStressDeriv_def (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (γ₀ : ℝ) (h : Fin 2 → ℝ) (i : Fin 2) (w : ProductDisp V₀ V) :
    nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i w =
      σn i (w.snd i) - nitschePenalty γ₀ (h i) • jumpDisp μC jumpHybrid jumpBody i w := rfl

/-- Nitsche normal stress `Σ_{n,i}(v) = σ_n(v_i) - γ₀ * h_i⁻¹ * ([v_n]_i - ρ_{i,0})` in
`Lp ℝ 2 (μC i)`. -/
@[expose]
def nitscheNormalStress (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ) (i : Fin 2)
    (v : ProductDisp V₀ V) : Lp ℝ 2 (μC i) :=
  σn i (v.snd i) - nitschePenalty γ₀ (h i) • (jumpDisp μC jumpHybrid jumpBody i v - ρ i)

/-- Definitional unfolding of `nitscheNormalStress`. -/
theorem nitscheNormalStress_def (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ) (i : Fin 2)
    (v : ProductDisp V₀ V) :
    nitscheNormalStress μC σn jumpHybrid jumpBody ρ γ₀ h i v =
      σn i (v.snd i) - nitschePenalty γ₀ (h i) • (jumpDisp μC jumpHybrid jumpBody i v - ρ i) :=
  rfl

/-- Affine decomposition of `nitscheNormalStress`:
`Σ_{n,i}(v) - Σ_{n,i}(w) = DS_i(v - w)`. -/
theorem nitscheNormalStress_sub_eq_deriv (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ) (i : Fin 2)
    (v w : ProductDisp V₀ V) :
    nitscheNormalStress μC σn jumpHybrid jumpBody ρ γ₀ h i v -
        nitscheNormalStress μC σn jumpHybrid jumpBody ρ γ₀ h i w =
      nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i (v - w) := by
  simp only [nitscheNormalStress, nitscheStressDeriv_def, smul_sub]
  rw [WithLp.sub_snd, PiLp.sub_apply, map_sub, jumpDisp_sub μC jumpHybrid jumpBody i v w, smul_sub]
  abel

/-- Shift decomposition `nitscheNormalStress ... (v + t • w) = nitscheNormalStress ... v +
t • nitscheStressDeriv ... w`. -/
theorem nitscheNormalStress_add_smul (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ) (i : Fin 2)
    (v w : ProductDisp V₀ V) (t : ℝ) :
    nitscheNormalStress μC σn jumpHybrid jumpBody ρ γ₀ h i (v + t • w) =
      nitscheNormalStress μC σn jumpHybrid jumpBody ρ γ₀ h i v +
        t • nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i w := by
  have h1 := nitscheNormalStress_sub_eq_deriv μC σn jumpHybrid jumpBody ρ γ₀ h i (v + t • w) v
  rw [add_sub_cancel_left, map_smul] at h1
  exact eq_add_of_sub_eq' h1

/-- Unified Nitsche boundary stress operator `S_i(v) = lpConstraintOp (mode i) (Σ_{n,i}(v))`. -/
@[expose]
def nitscheStressOp (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) (i : Fin 2) (v : ProductDisp V₀ V) : Lp ℝ 2 (μC i) :=
  lpConstraintOp (mode i) (nitscheNormalStress μC σn jumpHybrid jumpBody ρ γ₀ h i v)

/-- Definitional unfolding of `nitscheStressOp`. -/
theorem nitscheStressOp_def (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) (i : Fin 2) (v : ProductDisp V₀ V) :
    nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i v =
      lpConstraintOp (mode i) (nitscheNormalStress μC σn jumpHybrid jumpBody ρ γ₀ h i v) := rfl

/-- When `mode i = .equality`, `nitscheStressOp` is affine: `S_i(v) = S_i(0) + DS_i(v)`. -/
theorem nitscheStressOp_equality_eq_add (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) {i : Fin 2} (hmode : mode i = .equality)
    (v : ProductDisp V₀ V) :
    nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i v =
      nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i 0 +
        nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i v := by
  simp only [nitscheStressOp, hmode, lpConstraintOp_equality]
  have hsub := nitscheNormalStress_sub_eq_deriv μC σn jumpHybrid jumpBody ρ γ₀ h i v 0
  rw [sub_zero] at hsub
  exact eq_add_of_sub_eq' hsub

/-- Active elastic bilinear form `a(v, w) = ∑_{i ∈ I_a} a_i(v_i, w_i)`. -/
@[expose]
def activeFormA (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ) (v w : ProductDisp V₀ V) : ℝ :=
  match hc with
  | .case1 => ∑ i : Fin 2, aBody i (v.snd i) (w.snd i)
  | .case2 => a₀ v.fst w.fst + ∑ i : Fin 2, aBody i (v.snd i) (w.snd i)

/-- Definitional unfolding of `activeFormA`. -/
theorem activeFormA_def (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ) (v w : ProductDisp V₀ V) :
    activeFormA hc a₀ aBody v w =
      match hc with
      | .case1 => ∑ i : Fin 2, aBody i (v.snd i) (w.snd i)
      | .case2 => a₀ v.fst w.fst + ∑ i : Fin 2, aBody i (v.snd i) (w.snd i) := rfl

/-- Specialization of `activeFormA` to `HybridCase.case1`. -/
@[simp, grind =]
theorem activeFormA_case1 (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ) (v w : ProductDisp V₀ V) :
    activeFormA .case1 a₀ aBody v w = ∑ i : Fin 2, aBody i (v.snd i) (w.snd i) := rfl

/-- Specialization of `activeFormA` to `HybridCase.case2`. -/
@[simp, grind =]
theorem activeFormA_case2 (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ) (v w : ProductDisp V₀ V) :
    activeFormA .case2 a₀ aBody v w =
      a₀ v.fst w.fst + ∑ i : Fin 2, aBody i (v.snd i) (w.snd i) := rfl

/-- Left zero evaluation of `activeFormA`. -/
@[simp, grind =]
theorem activeFormA_zero_left (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ) (w : ProductDisp V₀ V) :
    activeFormA hc a₀ aBody 0 w = 0 := by
  cases hc <;> simp

/-- Right zero evaluation of `activeFormA`. -/
@[simp, grind =]
theorem activeFormA_zero_right (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ) (v : ProductDisp V₀ V) :
    activeFormA hc a₀ aBody v 0 = 0 := by
  cases hc <;> simp

/-- Left additivity of `activeFormA`. -/
theorem activeFormA_add_left (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ) (v₁ v₂ w : ProductDisp V₀ V) :
    activeFormA hc a₀ aBody (v₁ + v₂) w =
      activeFormA hc a₀ aBody v₁ w + activeFormA hc a₀ aBody v₂ w := by
  cases hc
  · simp [Finset.sum_add_distrib]
  · simp [Finset.sum_add_distrib]; ring

/-- Right additivity of `activeFormA`. -/
theorem activeFormA_add_right (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ) (v w₁ w₂ : ProductDisp V₀ V) :
    activeFormA hc a₀ aBody v (w₁ + w₂) =
      activeFormA hc a₀ aBody v w₁ + activeFormA hc a₀ aBody v w₂ := by
  cases hc
  · simp [Finset.sum_add_distrib]
  · simp [Finset.sum_add_distrib]; ring

/-- Left subtraction of `activeFormA`. -/
theorem activeFormA_sub_left (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ) (v₁ v₂ w : ProductDisp V₀ V) :
    activeFormA hc a₀ aBody (v₁ - v₂) w =
      activeFormA hc a₀ aBody v₁ w - activeFormA hc a₀ aBody v₂ w := by
  cases hc
  · simp [Finset.sum_sub_distrib]
  · simp [Finset.sum_sub_distrib]; ring

/-- Right subtraction of `activeFormA`. -/
theorem activeFormA_sub_right (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ) (v w₁ w₂ : ProductDisp V₀ V) :
    activeFormA hc a₀ aBody v (w₁ - w₂) =
      activeFormA hc a₀ aBody v w₁ - activeFormA hc a₀ aBody v w₂ := by
  cases hc
  · simp [Finset.sum_sub_distrib]
  · simp [Finset.sum_sub_distrib]; ring

/-- Left scalar multiplication of `activeFormA`. -/
theorem activeFormA_smul_left (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ) (c : ℝ) (v w : ProductDisp V₀ V) :
    activeFormA hc a₀ aBody (c • v) w = c * activeFormA hc a₀ aBody v w := by
  cases hc
  · simp only [activeFormA_case1, WithLp.smul_snd, PiLp.smul_apply, map_smul, smul_apply,
      smul_eq_mul, Finset.mul_sum]
  · simp only [activeFormA_case2, WithLp.smul_fst, WithLp.smul_snd, PiLp.smul_apply, map_smul,
      smul_apply, smul_eq_mul, mul_add]
    rw [Finset.mul_sum]

/-- Right scalar multiplication of `activeFormA`. -/
theorem activeFormA_smul_right (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ) (c : ℝ) (v w : ProductDisp V₀ V) :
    activeFormA hc a₀ aBody v (c • w) = c * activeFormA hc a₀ aBody v w := by
  cases hc
  · simp only [activeFormA_case1, WithLp.smul_snd, PiLp.smul_apply, map_smul, smul_eq_mul,
      Finset.mul_sum]
  · simp only [activeFormA_case2, WithLp.smul_fst, WithLp.smul_snd, PiLp.smul_apply, map_smul,
      smul_eq_mul, mul_add]
    rw [Finset.mul_sum]

/-- Symmetry of `activeFormA` when `a₀` (in `case2`) and `aBody` are symmetric. -/
theorem activeFormA_symm (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (ha₀_symm : hc = .case2 → ∀ u v : V₀, a₀ u v = a₀ v u)
    (haBody_symm : ∀ i u v, aBody i u v = aBody i v u)
    (v w : ProductDisp V₀ V) :
    activeFormA hc a₀ aBody v w = activeFormA hc a₀ aBody w v := by
  cases hc
  · simp [haBody_symm]
  · simp [ha₀_symm rfl, haBody_symm]

/-- Squared active energy seminorm `‖v‖_a^2 = a(v, v)`. -/
@[expose]
def activeEnergyNormSq (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ) (v : ProductDisp V₀ V) : ℝ :=
  activeFormA hc a₀ aBody v v

/-- Definitional unfolding of `activeEnergyNormSq`. -/
theorem activeEnergyNormSq_def (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ) (v : ProductDisp V₀ V) :
    activeEnergyNormSq hc a₀ aBody v = activeFormA hc a₀ aBody v v := rfl

/-- Active energy seminorm `‖v‖_a = √(a(v, v))`. -/
@[expose]
def activeEnergyNorm (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ) (v : ProductDisp V₀ V) : ℝ :=
  Real.sqrt (activeEnergyNormSq hc a₀ aBody v)

/-- Definitional unfolding of `activeEnergyNorm`. -/
theorem activeEnergyNorm_def (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ) (v : ProductDisp V₀ V) :
    activeEnergyNorm hc a₀ aBody v = Real.sqrt (activeEnergyNormSq hc a₀ aBody v) := rfl

/-- Nonnegativity of `activeEnergyNormSq` under positive semidefinite active forms. -/
theorem activeEnergyNormSq_nonneg (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (ha₀_nonneg : hc = .case2 → ∀ u : V₀, 0 ≤ a₀ u u)
    (haBody_nonneg : ∀ i u, 0 ≤ aBody i u u) (v : ProductDisp V₀ V) :
    0 ≤ activeEnergyNormSq hc a₀ aBody v := by
  rw [activeEnergyNormSq_def]
  cases hc
  · rw [activeFormA_case1]; exact Finset.sum_nonneg fun i _ ↦ haBody_nonneg i _
  · rw [activeFormA_case2]
    exact add_nonneg (ha₀_nonneg rfl _) (Finset.sum_nonneg fun i _ ↦ haBody_nonneg i _)

/-- `activeEnergyNorm` is nonnegative. -/
theorem activeEnergyNorm_nonneg (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ) (v : ProductDisp V₀ V) :
    0 ≤ activeEnergyNorm hc a₀ aBody v :=
  Real.sqrt_nonneg _

/-- Squaring `activeEnergyNorm` recovers `activeEnergyNormSq` when positive semidefinite. -/
theorem activeEnergyNorm_sq (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (ha₀_nonneg : hc = .case2 → ∀ u : V₀, 0 ≤ a₀ u u)
    (haBody_nonneg : ∀ i u, 0 ≤ aBody i u u) (v : ProductDisp V₀ V) :
    activeEnergyNorm hc a₀ aBody v ^ 2 = activeEnergyNormSq hc a₀ aBody v :=
  Real.sq_sqrt (activeEnergyNormSq_nonneg hc a₀ aBody ha₀_nonneg haBody_nonneg v)

/-- Cauchy--Schwarz inequality for any symmetric positive semidefinite bilinear form on
`ProductDisp V₀ V`. -/
theorem cauchy_schwarz_of_symm_bilin {B : ProductDisp V₀ V → ProductDisp V₀ V → ℝ}
    (hadd_l : ∀ x y z, B (x + y) z = B x z + B y z)
    (hadd_r : ∀ x y z, B x (y + z) = B x y + B x z)
    (hsmul_l : ∀ c x y, B (c • x) y = c * B x y)
    (hsmul_r : ∀ c x y, B x (c • y) = c * B x y)
    (hsymm : ∀ x y, B x y = B y x)
    (hnonneg : ∀ x, 0 ≤ B x x)
    (v w : ProductDisp V₀ V) :
    |B v w| ≤ Real.sqrt (B v v) * Real.sqrt (B w w) := by
  have hdisc : B v w ^ 2 ≤ B v v * B w w := by
    by_cases hw0 : B w w = 0
    · have hexp : ∀ t : ℝ, B (v + t • w) (v + t • w) =
          B v v + 2 * t * B v w + t ^ 2 * B w w := fun t ↦ by
        simp only [hadd_l, hadd_r, hsmul_l, hsmul_r, hsymm w v]; ring
      have hlin : ∀ t : ℝ, 0 ≤ B v v + 2 * t * B v w := fun t ↦ by
        have ht := hnonneg (v + t • w); rw [hexp, hw0, mul_zero, add_zero] at ht; exact ht
      have hbv : B v w = 0 := by
        by_contra hne
        have hbad := hlin (-(B v v + 1) / (2 * B v w))
        have hmul : 2 * (-(B v v + 1) / (2 * B v w)) * B v w = -(B v v + 1) := by
          field_simp [hne]
        linarith [hnonneg v]
      rw [hbv, hw0]; norm_num
    · have hw_pos : 0 < B w w := lt_of_le_of_ne (hnonneg w) (Ne.symm hw0)
      have hquad := hnonneg (B w w • v + (-B v w) • w)
      simp only [hadd_l, hadd_r, hsmul_l, hsmul_r, hsymm w v] at hquad
      have hnonneg_diff : 0 ≤ B w w * (B v v * B w w - B v w ^ 2) := by linarith
      linarith [nonneg_of_mul_nonneg_right hnonneg_diff hw_pos]
  rw [← Real.sqrt_mul (hnonneg v)]
  have hsqrt := Real.sqrt_le_sqrt hdisc
  rw [Real.sqrt_sq_eq_abs] at hsqrt
  exact hsqrt

/-- Cauchy--Schwarz inequality for `activeFormA` when `a₀` (in `case2`) and `aBody` are
symmetric and positive semidefinite. -/
theorem abs_activeFormA_le (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (ha₀_symm : hc = .case2 → ∀ u v : V₀, a₀ u v = a₀ v u)
    (ha₀_nonneg : hc = .case2 → ∀ u : V₀, 0 ≤ a₀ u u)
    (haBody_symm : ∀ i u v, aBody i u v = aBody i v u)
    (haBody_nonneg : ∀ i u, 0 ≤ aBody i u u)
    (v w : ProductDisp V₀ V) :
    |activeFormA hc a₀ aBody v w| ≤
      activeEnergyNorm hc a₀ aBody v * activeEnergyNorm hc a₀ aBody w :=
  cauchy_schwarz_of_symm_bilin
    (activeFormA_add_left hc a₀ aBody) (activeFormA_add_right hc a₀ aBody)
    (activeFormA_smul_left hc a₀ aBody) (activeFormA_smul_right hc a₀ aBody)
    (activeFormA_symm hc a₀ aBody ha₀_symm haBody_symm)
    (activeEnergyNormSq_nonneg hc a₀ aBody ha₀_nonneg haBody_nonneg) v w

/-- Triangle inequality for `activeEnergyNorm` when `a₀` (in `case2`) and `aBody` are symmetric
and positive semidefinite. -/
theorem activeEnergyNorm_add_le (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (ha₀_symm : hc = .case2 → ∀ u v : V₀, a₀ u v = a₀ v u)
    (ha₀_nonneg : hc = .case2 → ∀ u : V₀, 0 ≤ a₀ u u)
    (haBody_symm : ∀ i u v, aBody i u v = aBody i v u)
    (haBody_nonneg : ∀ i u, 0 ≤ aBody i u u)
    (v w : ProductDisp V₀ V) :
    activeEnergyNorm hc a₀ aBody (v + w) ≤
      activeEnergyNorm hc a₀ aBody v + activeEnergyNorm hc a₀ aBody w := by
  refine le_of_sq_le_sq ?_ (add_nonneg (activeEnergyNorm_nonneg _ _ _ _)
    (activeEnergyNorm_nonneg _ _ _ _))
  rw [activeEnergyNorm_sq hc a₀ aBody ha₀_nonneg haBody_nonneg (v + w),
    activeEnergyNormSq_def, activeFormA_add_left, activeFormA_add_right, activeFormA_add_right,
    activeFormA_symm hc a₀ aBody ha₀_symm haBody_symm w v, add_sq,
    activeEnergyNorm_sq hc a₀ aBody ha₀_nonneg haBody_nonneg v,
    activeEnergyNorm_sq hc a₀ aBody ha₀_nonneg haBody_nonneg w,
    activeEnergyNormSq_def, activeEnergyNormSq_def]
  have hcs := (le_abs_self (activeFormA hc a₀ aBody v w)).trans
    (abs_activeFormA_le hc a₀ aBody ha₀_symm ha₀_nonneg haBody_symm haBody_nonneg v w)
  linarith

/-- Triangle inequality for `activeEnergyNormSq`:
`‖v + w‖_a^2 ≤ 2 * ‖v‖_a^2 + 2 * ‖w‖_a^2`. -/
theorem activeEnergyNormSq_add_le (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (ha₀_symm : hc = .case2 → ∀ u v : V₀, a₀ u v = a₀ v u)
    (ha₀_nonneg : hc = .case2 → ∀ u : V₀, 0 ≤ a₀ u u)
    (haBody_symm : ∀ i u v, aBody i u v = aBody i v u)
    (haBody_nonneg : ∀ i u, 0 ≤ aBody i u u)
    (v w : ProductDisp V₀ V) :
    activeEnergyNormSq hc a₀ aBody (v + w) ≤
      2 * activeEnergyNormSq hc a₀ aBody v + 2 * activeEnergyNormSq hc a₀ aBody w := by
  have htri := activeEnergyNorm_add_le hc a₀ aBody ha₀_symm ha₀_nonneg haBody_symm haBody_nonneg v w
  have hsq : activeEnergyNorm hc a₀ aBody (v + w) ^ 2 ≤
      (activeEnergyNorm hc a₀ aBody v + activeEnergyNorm hc a₀ aBody w) ^ 2 :=
    pow_le_pow_left₀ (activeEnergyNorm_nonneg _ _ _ _) htri 2
  rw [activeEnergyNorm_sq hc a₀ aBody ha₀_nonneg haBody_nonneg (v + w)] at hsq
  have h2 : (activeEnergyNorm hc a₀ aBody v + activeEnergyNorm hc a₀ aBody w) ^ 2 ≤
      2 * activeEnergyNorm hc a₀ aBody v ^ 2 + 2 * activeEnergyNorm hc a₀ aBody w ^ 2 := by
    nlinarith [sq_nonneg (activeEnergyNorm hc a₀ aBody v - activeEnergyNorm hc a₀ aBody w)]
  rw [activeEnergyNorm_sq hc a₀ aBody ha₀_nonneg haBody_nonneg v,
    activeEnergyNorm_sq hc a₀ aBody ha₀_nonneg haBody_nonneg w] at h2
  exact hsq.trans h2

/-- Negation invariance `‖-v‖_a^2 = ‖v‖_a^2`. -/
theorem activeEnergyNormSq_neg (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ) (v : ProductDisp V₀ V) :
    activeEnergyNormSq hc a₀ aBody (-v) = activeEnergyNormSq hc a₀ aBody v := by
  cases hc <;> simp [activeEnergyNormSq]

/-- External forcing linear functional `l(v) = l₀(v₀) + ∑_{i=1}^2 l_i(v_i)`. -/
@[expose]
def formL (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (v : ProductDisp V₀ V) : ℝ :=
  l₀ v.fst + ∑ i : Fin 2, lBody i (v.snd i)

/-- Definitional unfolding of `formL`. -/
theorem formL_def (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (v : ProductDisp V₀ V) :
    formL l₀ lBody v = l₀ v.fst + ∑ i : Fin 2, lBody i (v.snd i) := rfl

/-- `formL` vanishes at `0`. -/
@[simp, grind =]
theorem formL_zero (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i)) :
    formL l₀ lBody 0 = 0 := by
  simp [formL]

/-- Additivity of `formL`. -/
theorem formL_add (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (v w : ProductDisp V₀ V) :
    formL l₀ lBody (v + w) = formL l₀ lBody v + formL l₀ lBody w := by
  simp only [formL, WithLp.add_fst, WithLp.add_snd, PiLp.add_apply, map_add,
    Finset.sum_add_distrib]
  ring

/-- Scalar homogeneity of `formL`. -/
theorem formL_smul (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (c : ℝ) (v : ProductDisp V₀ V) :
    formL l₀ lBody (c • v) = c * formL l₀ lBody v := by
  simp only [formL, WithLp.smul_fst, WithLp.smul_snd, PiLp.smul_apply, map_smul,
    smul_eq_mul, ← Finset.mul_sum]
  ring

/-- Squared active dual norm `∑_{i ∈ I_a} ‖l_i‖^2`. -/
@[expose]
def activeDualNormSq (hc : HybridCase) (l₀ : StrongDual ℝ V₀)
    (lBody : ∀ i : Fin 2, StrongDual ℝ (V i)) : ℝ :=
  match hc with
  | .case1 => ∑ i : Fin 2, ‖lBody i‖ ^ 2
  | .case2 => ‖l₀‖ ^ 2 + ∑ i : Fin 2, ‖lBody i‖ ^ 2

/-- Definitional unfolding of `activeDualNormSq`. -/
theorem activeDualNormSq_def (hc : HybridCase) (l₀ : StrongDual ℝ V₀)
    (lBody : ∀ i : Fin 2, StrongDual ℝ (V i)) :
    activeDualNormSq hc l₀ lBody =
      match hc with
      | .case1 => ∑ i : Fin 2, ‖lBody i‖ ^ 2
      | .case2 => ‖l₀‖ ^ 2 + ∑ i : Fin 2, ‖lBody i‖ ^ 2 := rfl

/-- Nonnegativity of `activeDualNormSq`. -/
theorem activeDualNormSq_nonneg (hc : HybridCase) (l₀ : StrongDual ℝ V₀)
    (lBody : ∀ i : Fin 2, StrongDual ℝ (V i)) :
    0 ≤ activeDualNormSq hc l₀ lBody := by
  cases hc
  · exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  · exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Bound `|formL l₀ lBody v| ≤ √(activeDualNormSq hc l₀ lBody / α_coer) * ‖v‖_a` under
coercivity on the active indices `I_a` (with `l₀ = 0` in `case1`). -/
theorem abs_formL_le_activeDualNorm_mul_activeEnergyNorm (hc : HybridCase)
    (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ) (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    {α_coer : ℝ} (hα : 0 < α_coer)
    (hl₀_case1 : hc = .case1 → l₀ = 0)
    (ha₀_coer : hc = .case2 → ∀ v₀ : V₀, α_coer * ‖v₀‖ ^ 2 ≤ a₀ v₀ v₀)
    (haBody_coer : ∀ i vᵢ, α_coer * ‖vᵢ‖ ^ 2 ≤ aBody i vᵢ vᵢ)
    (v : ProductDisp V₀ V) :
    |formL l₀ lBody v| ≤
      Real.sqrt (activeDualNormSq hc l₀ lBody / α_coer) * activeEnergyNorm hc a₀ aBody v := by
  have hsum_cs :
      |∑ i : Fin 2, lBody i (v.snd i)| ≤
        Real.sqrt (∑ i : Fin 2, ‖lBody i‖ ^ 2) * Real.sqrt (∑ i : Fin 2, ‖v.snd i‖ ^ 2) := by
    have hle1 : |∑ i : Fin 2, lBody i (v.snd i)| ≤ ∑ i : Fin 2, ‖lBody i‖ * ‖v.snd i‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      simpa [Real.norm_eq_abs] using (lBody i).le_opNorm (v.snd i)
    exact hle1.trans (Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 2))
      (fun i ↦ ‖lBody i‖) (fun i ↦ ‖v.snd i‖))
  cases hc
  · have hl0 : l₀ = 0 := hl₀_case1 rfl
    have hbody_norm :
        α_coer * ∑ i : Fin 2, ‖v.snd i‖ ^ 2 ≤ activeEnergyNormSq .case1 a₀ aBody v := by
      rw [activeEnergyNormSq_def, activeFormA_case1, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ haBody_coer i (v.snd i)
    have hsqrt_v :
        Real.sqrt (∑ i : Fin 2, ‖v.snd i‖ ^ 2) ≤
          activeEnergyNorm .case1 a₀ aBody v / Real.sqrt α_coer := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hα),
        ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact Real.sqrt_le_sqrt (by linarith)
    calc
      |formL l₀ lBody v| = |∑ i : Fin 2, lBody i (v.snd i)| := by
        simp [formL, hl0]
      _ ≤ Real.sqrt (∑ i : Fin 2, ‖lBody i‖ ^ 2) * Real.sqrt (∑ i : Fin 2, ‖v.snd i‖ ^ 2) :=
        hsum_cs
      _ ≤ Real.sqrt (∑ i : Fin 2, ‖lBody i‖ ^ 2) *
          (activeEnergyNorm .case1 a₀ aBody v / Real.sqrt α_coer) :=
        mul_le_mul_of_nonneg_left hsqrt_v (Real.sqrt_nonneg _)
      _ = Real.sqrt (activeDualNormSq .case1 l₀ lBody / α_coer) *
          activeEnergyNorm .case1 a₀ aBody v := by
        rw [activeDualNormSq_def, Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        ring
  · have hpair_cs :
        |formL l₀ lBody v| ≤
          Real.sqrt (‖l₀‖ ^ 2 + ∑ i : Fin 2, ‖lBody i‖ ^ 2) *
            Real.sqrt (‖v.fst‖ ^ 2 + ∑ i : Fin 2, ‖v.snd i‖ ^ 2) := by
      have htri : |formL l₀ lBody v| ≤
          ‖l₀‖ * ‖v.fst‖ + Real.sqrt (∑ i : Fin 2, ‖lBody i‖ ^ 2) *
            Real.sqrt (∑ i : Fin 2, ‖v.snd i‖ ^ 2) := by
        rw [formL]
        calc
          |l₀ v.fst + ∑ i : Fin 2, lBody i (v.snd i)| ≤
              |l₀ v.fst| + |∑ i : Fin 2, lBody i (v.snd i)| := abs_add_le _ _
          _ ≤ ‖l₀‖ * ‖v.fst‖ + Real.sqrt (∑ i : Fin 2, ‖lBody i‖ ^ 2) *
              Real.sqrt (∑ i : Fin 2, ‖v.snd i‖ ^ 2) := by
            gcongr
            simpa [Real.norm_eq_abs] using l₀.le_opNorm v.fst
      have h2cs :
          ‖l₀‖ * ‖v.fst‖ + Real.sqrt (∑ i : Fin 2, ‖lBody i‖ ^ 2) *
              Real.sqrt (∑ i : Fin 2, ‖v.snd i‖ ^ 2) ≤
            Real.sqrt (‖l₀‖ ^ 2 + ∑ i : Fin 2, ‖lBody i‖ ^ 2) *
              Real.sqrt (‖v.fst‖ ^ 2 + ∑ i : Fin 2, ‖v.snd i‖ ^ 2) := by
        refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have hs1 : Real.sqrt (∑ i : Fin 2, ‖lBody i‖ ^ 2) ^ 2 = ∑ i : Fin 2, ‖lBody i‖ ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        have hs2 : Real.sqrt (∑ i : Fin 2, ‖v.snd i‖ ^ 2) ^ 2 = ∑ i : Fin 2, ‖v.snd i‖ ^ 2 :=
          Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        nlinarith [sq_nonneg (‖l₀‖ * Real.sqrt (∑ i : Fin 2, ‖v.snd i‖ ^ 2) -
          Real.sqrt (∑ i : Fin 2, ‖lBody i‖ ^ 2) * ‖v.fst‖), hs1, hs2]
      exact htri.trans h2cs
    have hfull_coer :
        α_coer * (‖v.fst‖ ^ 2 + ∑ i : Fin 2, ‖v.snd i‖ ^ 2) ≤
          activeEnergyNormSq .case2 a₀ aBody v := by
      rw [activeEnergyNormSq_def, activeFormA_case2, mul_add, Finset.mul_sum]
      exact add_le_add (ha₀_coer rfl v.fst)
        (Finset.sum_le_sum fun i _ ↦ haBody_coer i (v.snd i))
    have hsqrt_v :
        Real.sqrt (‖v.fst‖ ^ 2 + ∑ i : Fin 2, ‖v.snd i‖ ^ 2) ≤
          activeEnergyNorm .case2 a₀ aBody v / Real.sqrt α_coer := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hα), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by linarith)
    calc
      |formL l₀ lBody v| ≤
          Real.sqrt (‖l₀‖ ^ 2 + ∑ i : Fin 2, ‖lBody i‖ ^ 2) *
            Real.sqrt (‖v.fst‖ ^ 2 + ∑ i : Fin 2, ‖v.snd i‖ ^ 2) := hpair_cs
      _ ≤ Real.sqrt (‖l₀‖ ^ 2 + ∑ i : Fin 2, ‖lBody i‖ ^ 2) *
          (activeEnergyNorm .case2 a₀ aBody v / Real.sqrt α_coer) :=
        mul_le_mul_of_nonneg_left hsqrt_v (Real.sqrt_nonneg _)
      _ = Real.sqrt (activeDualNormSq .case2 l₀ lBody / α_coer) *
          activeEnergyNorm .case2 a₀ aBody v := by
        rw [activeDualNormSq_def, Real.sqrt_div (by positivity)]
        ring

/-- Interface Nitsche form on boundary `i`:
`b_i(v, w) = γ₀⁻¹ * h_i * ⟪S_i(v), DS_i(w)⟫_ℝ`. -/
@[expose]
def formBi (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) (i : Fin 2) (v w : ProductDisp V₀ V) : ℝ :=
  γ₀⁻¹ * meshBoundaryInner (h i) (-(1 / 2))
    (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i v)
    (nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i w)

/-- Unfolding of `formBi` in terms of `meshBoundaryInner`. -/
theorem formBi_eq_meshBoundaryInner (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) (i : Fin 2) (v w : ProductDisp V₀ V) :
    formBi μC σn jumpHybrid jumpBody ρ γ₀ h mode i v w =
      γ₀⁻¹ * meshBoundaryInner (h i) (-(1 / 2))
        (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i v)
        (nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i w) := rfl

/-- Definitional unfolding of `formBi`. -/
theorem formBi_def (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) (i : Fin 2) (v w : ProductDisp V₀ V) :
    formBi μC σn jumpHybrid jumpBody ρ γ₀ h mode i v w =
      γ₀⁻¹ * h i * inner ℝ (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i v)
        (nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i w) := by
  rw [formBi, meshBoundaryInner_neg_half, mul_assoc]

/-- Right additivity of `formBi`. -/
theorem formBi_add_right (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) (i : Fin 2) (v w₁ w₂ : ProductDisp V₀ V) :
    formBi μC σn jumpHybrid jumpBody ρ γ₀ h mode i v (w₁ + w₂) =
      formBi μC σn jumpHybrid jumpBody ρ γ₀ h mode i v w₁ +
        formBi μC σn jumpHybrid jumpBody ρ γ₀ h mode i v w₂ := by
  simp only [formBi_def, map_add, inner_add_right]; ring

/-- Right subtraction of `formBi`. -/
theorem formBi_sub_right (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) (i : Fin 2) (v w₁ w₂ : ProductDisp V₀ V) :
    formBi μC σn jumpHybrid jumpBody ρ γ₀ h mode i v (w₁ - w₂) =
      formBi μC σn jumpHybrid jumpBody ρ γ₀ h mode i v w₁ -
        formBi μC σn jumpHybrid jumpBody ρ γ₀ h mode i v w₂ := by
  simp only [formBi_def, map_sub, inner_sub_right]; ring

/-- Right scalar multiplication of `formBi`. -/
theorem formBi_smul_right (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) (i : Fin 2) (c : ℝ) (v w : ProductDisp V₀ V) :
    formBi μC σn jumpHybrid jumpBody ρ γ₀ h mode i v (c • w) =
      c * formBi μC σn jumpHybrid jumpBody ρ γ₀ h mode i v w := by
  simp only [formBi_def, map_smul, real_inner_smul_right]; ring

/-- Total interface Nitsche form `b(v, w) = ∑_{i=1}^2 b_i(v, w)`. -/
@[expose]
def formB (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) (v w : ProductDisp V₀ V) : ℝ :=
  ∑ i : Fin 2, formBi μC σn jumpHybrid jumpBody ρ γ₀ h mode i v w

/-- Definitional unfolding of `formB`. -/
theorem formB_def (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) (v w : ProductDisp V₀ V) :
    formB μC σn jumpHybrid jumpBody ρ γ₀ h mode v w =
      ∑ i : Fin 2, formBi μC σn jumpHybrid jumpBody ρ γ₀ h mode i v w := rfl

/-- Right additivity of `formB`. -/
theorem formB_add_right (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) (v w₁ w₂ : ProductDisp V₀ V) :
    formB μC σn jumpHybrid jumpBody ρ γ₀ h mode v (w₁ + w₂) =
      formB μC σn jumpHybrid jumpBody ρ γ₀ h mode v w₁ +
        formB μC σn jumpHybrid jumpBody ρ γ₀ h mode v w₂ := by
  simp only [formB, formBi_add_right, Finset.sum_add_distrib]

/-- Right subtraction of `formB`. -/
theorem formB_sub_right (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) (v w₁ w₂ : ProductDisp V₀ V) :
    formB μC σn jumpHybrid jumpBody ρ γ₀ h mode v (w₁ - w₂) =
      formB μC σn jumpHybrid jumpBody ρ γ₀ h mode v w₁ -
        formB μC σn jumpHybrid jumpBody ρ γ₀ h mode v w₂ := by
  simp only [formB, formBi_sub_right, Finset.sum_sub_distrib]

/-- Right scalar multiplication of `formB`. -/
theorem formB_smul_right (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) (c : ℝ) (v w : ProductDisp V₀ V) :
    formB μC σn jumpHybrid jumpBody ρ γ₀ h mode v (c • w) =
      c * formB μC σn jumpHybrid jumpBody ρ γ₀ h mode v w := by
  simp only [formB, formBi_smul_right, Finset.mul_sum]

/-- Total hybrid Nitsche optimality form `A(v, w) = a(v, w) + b(v, w) - c(v, w)`. -/
@[expose]
def formA (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) (v w : ProductDisp V₀ V) : ℝ :=
  activeFormA hc a₀ aBody v w +
    formB μC σn jumpHybrid jumpBody ρ γ₀ h mode v w -
    formC μC σn γ₀ h v w

/-- Definitional unfolding of `formA`. -/
theorem formA_def (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) (v w : ProductDisp V₀ V) :
    formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode v w =
      activeFormA hc a₀ aBody v w +
        formB μC σn jumpHybrid jumpBody ρ γ₀ h mode v w -
        formC μC σn γ₀ h v w := rfl

/-- Right additivity of `formA`. -/
theorem formA_add_right (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) (v w₁ w₂ : ProductDisp V₀ V) :
    formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode v (w₁ + w₂) =
      formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode v w₁ +
        formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode v w₂ := by
  rw [formA_def, activeFormA_add_right, formB_add_right, formC_add_right, formA_def, formA_def]
  ring

/-- Right subtraction of `formA`. -/
theorem formA_sub_right (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) (v w₁ w₂ : ProductDisp V₀ V) :
    formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode v (w₁ - w₂) =
      formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode v w₁ -
        formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode v w₂ := by
  rw [formA_def, activeFormA_sub_right, formB_sub_right, formC_sub_right, formA_def, formA_def]
  ring

/-- Right scalar multiplication of `formA`. -/
theorem formA_smul_right (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) (c : ℝ) (v w : ProductDisp V₀ V) :
    formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode v (c • w) =
      c * formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode v w := by
  rw [formA_def, activeFormA_smul_right, formB_smul_right, formC_smul_right, formA_def]
  ring

/-- Hybrid augmented Lagrangian energy functional:
`L_A(v) = (1 / 2) * a(v, v) - l(v) + ∑ i, (1 / 2) * γ₀⁻¹ * ‖S_i(v)‖_{H_h^{-1/2}}^2
  - (1 / 2) * ‖v‖_c^2`. -/
@[expose]
def augmentedLagrangian (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) (v : ProductDisp V₀ V) : ℝ :=
  (1 / 2 : ℝ) * activeEnergyNormSq hc a₀ aBody v - formL l₀ lBody v +
    ∑ i : Fin 2,
      ((1 / 2 : ℝ) * γ₀⁻¹ *
          meshBoundaryNormSq (h i) (-(1 / 2))
            (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i v) -
        (1 / 2 : ℝ) * γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i (v.snd i)))

/-- Definitional unfolding of `augmentedLagrangian`. -/
theorem augmentedLagrangian_def (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode) (v : ProductDisp V₀ V) :
    augmentedLagrangian μC hc a₀ aBody l₀ lBody σn jumpHybrid jumpBody ρ γ₀ h mode v =
      (1 / 2 : ℝ) * activeEnergyNormSq hc a₀ aBody v - formL l₀ lBody v +
        ∑ i : Fin 2,
          ((1 / 2 : ℝ) * γ₀⁻¹ *
              meshBoundaryNormSq (h i) (-(1 / 2))
                (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i v) -
            (1 / 2 : ℝ) * γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i (v.snd i))) :=
  rfl

/-- Directional Gâteaux derivative of `augmentedLagrangian` along any line `t ↦ v + t • w`:
for symmetric `a₀, aBody`, `HasDerivAt (fun t ↦ L_A(v + t • w)) (A(v + t₀ • w, w) - l(w)) t₀`.
-/
theorem hasDerivAt_augmentedLagrangian_line (hc : HybridCase) (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ)
    (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (μC i))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (μC i))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (μC i))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (μC i)) (γ₀ : ℝ) (h : Fin 2 → ℝ)
    (mode : Fin 2 → ConstraintMode)
    (ha₀_symm : hc = .case2 → ∀ x y : V₀, a₀ x y = a₀ y x)
    (haBody_symm : ∀ i x y, aBody i x y = aBody i y x)
    (v w : ProductDisp V₀ V) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        augmentedLagrangian μC hc a₀ aBody l₀ lBody σn jumpHybrid jumpBody ρ γ₀ h mode
          (v + t • w))
      (formA μC hc a₀ aBody σn jumpHybrid jumpBody ρ γ₀ h mode (v + t₀ • w) w -
        formL l₀ lBody w)
      t₀ := by
  have ha_deriv :
      HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * activeEnergyNormSq hc a₀ aBody (v + t • w))
        (activeFormA hc a₀ aBody (v + t₀ • w) w) t₀ := by
    have hfun : (fun t : ℝ ↦ (1 / 2 : ℝ) * activeEnergyNormSq hc a₀ aBody (v + t • w)) =
        fun t : ℝ ↦
          ((1 / 2 : ℝ) * activeEnergyNormSq hc a₀ aBody v +
            t * activeFormA hc a₀ aBody v w) +
          (1 / 2 : ℝ) * activeEnergyNormSq hc a₀ aBody w * t ^ 2 := by
      ext t
      rw [activeEnergyNormSq_def, activeFormA_add_left, activeFormA_add_right,
        activeFormA_add_right, activeFormA_smul_left, activeFormA_smul_right,
        activeFormA_smul_left, activeFormA_smul_right,
        activeFormA_symm hc a₀ aBody ha₀_symm haBody_symm w v,
        activeEnergyNormSq_def, activeEnergyNormSq_def]
      ring
    rw [hfun]
    have h1 : HasDerivAt
        (fun t : ℝ ↦
          (1 / 2 : ℝ) * activeEnergyNormSq hc a₀ aBody v +
            t * activeFormA hc a₀ aBody v w)
        (1 * activeFormA hc a₀ aBody v w) t₀ :=
      ((hasDerivAt_id t₀).mul_const (activeFormA hc a₀ aBody v w)).const_add
        ((1 / 2 : ℝ) * activeEnergyNormSq hc a₀ aBody v)
    have h2 : HasDerivAt
        (fun t : ℝ ↦ (1 / 2 : ℝ) * activeEnergyNormSq hc a₀ aBody w * t ^ 2)
        ((1 / 2 : ℝ) * activeEnergyNormSq hc a₀ aBody w * ((2 : ℕ) * t₀ ^ (2 - 1))) t₀ :=
      (hasDerivAt_pow 2 t₀).const_mul ((1 / 2 : ℝ) * activeEnergyNormSq hc a₀ aBody w)
    refine (h1.add h2).congr_deriv ?_
    rw [activeFormA_add_left, activeFormA_smul_left, activeEnergyNormSq_def]; simp; ring
  have hl_deriv :
      HasDerivAt (fun t : ℝ ↦ formL l₀ lBody (v + t • w)) (formL l₀ lBody w) t₀ := by
    have hfun : (fun t : ℝ ↦ formL l₀ lBody (v + t • w)) =
        fun t : ℝ ↦ formL l₀ lBody v + t * formL l₀ lBody w := by
      ext t; rw [formL_add, formL_smul]
    rw [hfun]
    exact (((hasDerivAt_id t₀).mul_const (formL l₀ lBody w)).const_add
      (formL l₀ lBody v)).congr_deriv (by simp)
  have hb_deriv (i : Fin 2) :
      HasDerivAt
        (fun t : ℝ ↦
          (1 / 2 : ℝ) * γ₀⁻¹ *
            meshBoundaryNormSq (h i) (-(1 / 2))
              (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i (v + t • w)))
        (formBi μC σn jumpHybrid jumpBody ρ γ₀ h mode i (v + t₀ • w) w) t₀ := by
    let f := nitscheNormalStress μC σn jumpHybrid jumpBody ρ γ₀ h i v
    let g := nitscheStressDeriv μC σn jumpHybrid jumpBody γ₀ h i w
    have hfun : (fun t : ℝ ↦
        (1 / 2 : ℝ) * γ₀⁻¹ *
          meshBoundaryNormSq (h i) (-(1 / 2))
            (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i (v + t • w))) =
        fun t : ℝ ↦ (γ₀⁻¹ * h i) * ((1 / 2 : ℝ) * ‖lpConstraintOp (mode i) (f + t • g)‖ ^ 2) := by
      ext t
      rw [nitscheStressOp_def, nitscheNormalStress_add_smul, meshBoundaryNormSq_neg_half]
      ring
    rw [hfun, formBi_def]
    exact ((hasDerivAt_half_norm_lpConstraintOp_sq (mode i) f g t₀).const_mul
      (γ₀⁻¹ * h i)).congr_deriv
      (by simp only [f, g, ← nitscheNormalStress_add_smul, ← nitscheStressOp_def])
  have hc_deriv (i : Fin 2) :
      HasDerivAt
        (fun t : ℝ ↦
          (1 / 2 : ℝ) * γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i ((v + t • w).snd i)))
        (formCi μC σn γ₀ h i (v + t₀ • w) w) t₀ := by
    have hfun : (fun t : ℝ ↦
        (1 / 2 : ℝ) * γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i ((v + t • w).snd i))) =
        fun t : ℝ ↦
          (1 / 2 : ℝ) * γ₀⁻¹ * h i *
            ((‖σn i (v.snd i)‖ ^ 2 + 2 * t * inner ℝ (σn i (v.snd i)) (σn i (w.snd i))) +
              t ^ 2 * ‖σn i (w.snd i)‖ ^ 2) := by
      ext t
      simp only [meshBoundaryNormSq_neg_half, WithLp.add_snd, WithLp.smul_snd, PiLp.add_apply,
        PiLp.smul_apply, map_add, map_smul, norm_add_sq_real, real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hfun, formCi_def]
    have h1 : HasDerivAt
        (fun t : ℝ ↦
          ‖σn i (v.snd i)‖ ^ 2 + 2 * t * inner ℝ (σn i (v.snd i)) (σn i (w.snd i)))
        (2 * 1 * inner ℝ (σn i (v.snd i)) (σn i (w.snd i))) t₀ := by
      have hh := ((hasDerivAt_id t₀).const_mul 2 |>.mul_const
        (inner ℝ (σn i (v.snd i)) (σn i (w.snd i)))).const_add (‖σn i (v.snd i)‖ ^ 2)
      simpa only [id_eq] using hh
    have h2 : HasDerivAt
        (fun t : ℝ ↦ t ^ 2 * ‖σn i (w.snd i)‖ ^ 2)
        (((2 : ℕ) * t₀ ^ (2 - 1)) * ‖σn i (w.snd i)‖ ^ 2) t₀ :=
      (hasDerivAt_pow 2 t₀).mul_const (‖σn i (w.snd i)‖ ^ 2)
    have hquad : HasDerivAt
        (fun t : ℝ ↦
          (‖σn i (v.snd i)‖ ^ 2 + 2 * t * inner ℝ (σn i (v.snd i)) (σn i (w.snd i))) +
            t ^ 2 * ‖σn i (w.snd i)‖ ^ 2)
        (2 * inner ℝ (σn i (v.snd i)) (σn i (w.snd i)) +
          2 * t₀ * ‖σn i (w.snd i)‖ ^ 2) t₀ :=
      (h1.add h2).congr_deriv (by simp)
    refine (hquad.const_mul ((1 / 2 : ℝ) * γ₀⁻¹ * h i)).congr_deriv ?_
    simp only [WithLp.add_snd, WithLp.smul_snd, PiLp.add_apply, PiLp.smul_apply, map_add, map_smul,
      inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have hsum := HasDerivAt.sum (fun i (_ : i ∈ Finset.univ) ↦ (hb_deriv i).sub (hc_deriv i))
  have htot := ((ha_deriv.sub hl_deriv).add hsum)
  have hfun_tot :
      (fun t : ℝ ↦
        augmentedLagrangian μC hc a₀ aBody l₀ lBody σn jumpHybrid jumpBody ρ γ₀ h mode
          (v + t • w)) =
      (((fun t ↦ (1 / 2 : ℝ) * activeEnergyNormSq hc a₀ aBody (v + t • w)) -
          fun t ↦ formL l₀ lBody (v + t • w)) +
        ∑ i,
          ((fun t ↦
              (1 / 2 : ℝ) * γ₀⁻¹ *
                meshBoundaryNormSq (h i) (-(1 / 2))
                  (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i (v + t • w))) -
            fun t ↦
              (1 / 2 : ℝ) * γ₀⁻¹ *
                meshBoundaryNormSq (h i) (-(1 / 2)) (σn i ((v + t • w).snd i)))) := by
    ext t
    simp only [augmentedLagrangian_def, Pi.add_apply, Pi.sub_apply, Finset.sum_apply,
      Finset.sum_sub_distrib, mul_assoc]
  rw [hfun_tot]
  refine htot.congr_deriv ?_
  simp only [formA_def, formB_def, formC_def, Finset.sum_sub_distrib]; ring

end VariationalForms

end Papers.arxiv_2501_16882

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Onur Ayberk Çakmak, Özgür Sarıoğlu,
   "Chern-Simons potentials of higher-dimensional Pontryagin densities", arXiv:2505.07461 (v3),
   https://arxiv.org/abs/2505.07461. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Geometry.Manifold.DifferentialForm.Closed
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Assoc

/-!
# Algebra- and Matrix-Valued Smooth Differential Forms

This module establishes the associative wedge-product calculus and graded cyclic trace identities
for smooth differential forms with values in a finite-dimensional associative normed algebra (such
as real or complex matrices `Matrix ι ι ℝ` and `Matrix ι ι ℂ`) on a smooth manifold `M`.

## Main declarations

* `Papers.arxiv_2505_07461.CyclicTrace` and `Papers.arxiv_2505_07461.ComplexCyclicTrace`:
  continuous cyclic trace functionals on normed `ℝ`- and `ℂ`-algebras, instantiated canonically on
  square matrices (`matrixCyclicTrace`, `complexMatrixCyclicTrace`).
* `Papers.arxiv_2505_07461.castForm`: degree transport along propositional degree equalities.
* `Papers.arxiv_2505_07461.formWedge`: associative bilinear wedge product on algebra-valued
  smooth differential forms (`formWedge_assoc`, `mextDerivₗ_formWedge`).
* `Papers.arxiv_2505_07461.formPow`: iterated wedge powers `α^{∧ m}` of a smooth form.
* `Papers.arxiv_2505_07461.trForm_wedge_comm`: graded cyclic symmetry
  `\mathrm{Tr}(α ∧ β) = (-1)^{k l} \mathrm{Tr}(β ∧ α)`.
* `Papers.arxiv_2505_07461.trForm_formPow_oneForm_even_eq_zero`: vanishing of
  `\mathrm{Tr}(ω^{2n})` for any `1`-form `ω` and `n ≥ 1`.
* `Papers.arxiv_2505_07461.trForm_formPow_skew_odd_eq_zero`: vanishing of `\mathrm{Tr}(R^n)` for
  odd `n` when `R` is skew-symmetric under a trace-preserving anti-automorphism.

## Source correspondence

* Section 1: odd-power vanishing for skew-symmetric curvature forms vs. generic affine connections.
* Section 2 (Eqs. (2.1), (2.2), (2.5)): matrix-valued differential-form wedge powers, vanishing of
  `\mathrm{Tr}(\omega^{2n})`, and graded cyclic equivalence of traces.
-/

@[expose] public section

noncomputable section

open TauCeti
open scoped ContDiff Manifold Matrix.Norms.Frobenius

namespace Papers.arxiv_2505_07461

/-! ### 1. Cyclic Trace Functionals on Normed Algebras and Matrices -/

/-- A continuous real-linear trace functional on a normed `ℝ`-algebra satisfying cyclicity
`\mathrm{Tr}(a b) = \mathrm{Tr}(b a)`. -/
@[ext]
structure CyclicTrace (A : Type*) [NormedRing A] [NormedAlgebra ℝ A] where
  /-- The underlying continuous `ℝ`-linear trace functional. -/
  tr : A →L[ℝ] ℝ
  /-- Cyclicity of the trace under algebra multiplication. -/
  tr_mul_comm : ∀ a b : A, tr (a * b) = tr (b * a)

/-- A continuous complex-linear trace functional on a normed `ℂ`-algebra satisfying cyclicity
`\mathrm{Tr}(a b) = \mathrm{Tr}(b a)`. -/
@[ext]
structure ComplexCyclicTrace (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] where
  /-- The underlying continuous `ℂ`-linear trace functional. -/
  tr : A →L[ℂ] ℂ
  /-- Cyclicity of the trace under algebra multiplication. -/
  tr_mul_comm : ∀ a b : A, tr (a * b) = tr (b * a)

/-- Canonical cyclic trace on real square matrices `Matrix ι ι ℝ`. -/
def matrixCyclicTrace (ι : Type*) [Fintype ι] [DecidableEq ι] :
    CyclicTrace (Matrix ι ι ℝ) where
  tr := (Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap
  tr_mul_comm a b := Matrix.trace_mul_comm a b

@[simp]
theorem matrixCyclicTrace_tr_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Matrix ι ι ℝ) :
    (matrixCyclicTrace ι).tr a = Matrix.trace a :=
  rfl

/-- Canonical complex-linear cyclic trace on complex square matrices `Matrix ι ι ℂ`. -/
def complexMatrixCyclicTrace (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ComplexCyclicTrace (Matrix ι ι ℂ) where
  tr := (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap
  tr_mul_comm a b := Matrix.trace_mul_comm a b

@[simp]
theorem complexMatrixCyclicTrace_tr_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : Matrix ι ι ℂ) :
    (complexMatrixCyclicTrace ι).tr a = Matrix.trace a :=
  rfl

/-! ### 2. Degree Transport and Wedge Product on Algebra-Valued Smooth Forms -/

section Forms

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Transport a smooth differential form across a propositional equality of degrees. -/
def castForm {k l : ℕ} (h : k = l) (α : SmoothForm I M F k) : SmoothForm I M F l :=
  LinearEquiv.cast (R := ℝ) (M := fun q ↦ SmoothForm I M F q) h α

@[simp]
theorem castForm_rfl {k : ℕ} (α : SmoothForm I M F k) :
    castForm rfl α = α :=
  rfl

@[simp]
theorem castForm_castForm {k l m : ℕ} (h₁ : k = l) (h₂ : l = m) (α : SmoothForm I M F k) :
    castForm h₂ (castForm h₁ α) = castForm (h₁.trans h₂) α := by
  subst h₁; subst h₂; rfl

@[simp]
theorem castForm_apply {k l : ℕ} (h : k = l) (α : SmoothForm I M F k) (x : M)
    (v : Fin l → TangentSpace I x) :
    (castForm h α).1 x v = α.1 x (v ∘ Fin.cast h) := by
  subst h; rfl

@[simp]
theorem castForm_zero {k l : ℕ} (h : k = l) :
    castForm h (0 : SmoothForm I M F k) = 0 := by
  subst h; rfl

@[simp]
theorem castForm_add {k l : ℕ} (h : k = l) (α β : SmoothForm I M F k) :
    castForm h (α + β) = castForm h α + castForm h β := by
  subst h; rfl

@[simp]
theorem castForm_sub {k l : ℕ} (h : k = l) (α β : SmoothForm I M F k) :
    castForm h (α - β) = castForm h α - castForm h β := by
  subst h; rfl

@[simp]
theorem castForm_neg {k l : ℕ} (h : k = l) (α : SmoothForm I M F k) :
    castForm h (-α) = -castForm h α := by
  subst h; rfl

@[simp]
theorem castForm_smul {S : Type*} [Monoid S] [DistribMulAction S F]
    [ContinuousConstSMul S F] [SMulCommClass ℝ S F] {k l : ℕ} (h : k = l) (c : S)
    (α : SmoothForm I M F k) :
    castForm h (c • α) = c • castForm h α := by
  subst h; rfl

@[simp]
theorem mextDerivₗ_castForm {k l : ℕ} (h : k = l) (α : SmoothForm I M F k) :
    mextDerivₗ I l (castForm h α) =
      castForm (congrArg (· + 1) h) (mextDerivₗ I k α) :=
  SmoothForm.mextDerivₗ_cast h α

/-- Applying exterior differentiation twice to a smooth form yields zero (`d^2 = 0`). -/
@[simp]
theorem mextDerivₗ_twice {k : ℕ} (α : SmoothForm I M F k) :
    mextDerivₗ I (k + 1) (mextDerivₗ I k α) = 0 := by
  ext x v
  simp [mextDerivₗ_apply, SmoothForm.mextDeriv_mextDeriv]

end Forms

section AlgebraWedge

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Bilinear wedge product of smooth differential forms with values in a normed `ℝ`-algebra `A`. -/
def formWedge {k l : ℕ} :
    SmoothForm I M A k →ₗ[ℝ] SmoothForm I M A l →ₗ[ℝ] SmoothForm I M A (k + l) :=
  SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ A)

theorem formWedge_def {k l : ℕ} (α : SmoothForm I M A k) (β : SmoothForm I M A l) :
    formWedge α β = SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ A) α β :=
  rfl

@[simp]
theorem formWedge_castForm_left {k k' l : ℕ} (h : k = k') (α : SmoothForm I M A k)
    (β : SmoothForm I M A l) :
    formWedge (castForm h α) β = castForm (congrArg (· + l) h) (formWedge α β) := by
  subst h; rfl

@[simp]
theorem formWedge_castForm_right {k l l' : ℕ} (h : l = l') (α : SmoothForm I M A k)
    (β : SmoothForm I M A l) :
    formWedge α (castForm h β) = castForm (congrArg (k + ·) h) (formWedge α β) := by
  subst h; rfl

/-- Associativity of the algebra-valued wedge product up to degree transport. -/
theorem formWedge_assoc {k l m : ℕ} (α : SmoothForm I M A k) (β : SmoothForm I M A l)
    (γ : SmoothForm I M A m) :
    castForm (Nat.add_assoc k l m) (formWedge (formWedge α β) γ) =
      formWedge α (formWedge β γ) := by
  ext x v
  rw [castForm_apply, formWedge_def, formWedge_def, formWedge_def, formWedge_def]
  exact SmoothForm.wedgeWith_assoc_apply (ContinuousLinearMap.mul ℝ A)
    (ContinuousLinearMap.mul ℝ A) (ContinuousLinearMap.mul ℝ A)
    (ContinuousLinearMap.mul ℝ A) (fun a b c ↦ mul_assoc a b c) α β γ x
    (v ∘ Fin.cast (Nat.add_assoc k l m))

/-- Graded Leibniz rule `d(α ∧ β) = dα ∧ β + (-1)^k α ∧ dβ` for algebra-valued forms. -/
theorem mextDerivₗ_formWedge {k l : ℕ} (α : SmoothForm I M A k) (β : SmoothForm I M A l) :
    mextDerivₗ I (k + l) (formWedge α β) =
      castForm (by omega) (formWedge (mextDerivₗ I k α) β) +
        (-1 : ℝ) ^ k • castForm (by omega) (formWedge α (mextDerivₗ I l β)) :=
  SmoothForm.mextDerivₗ_wedgeWith (ContinuousLinearMap.mul ℝ A) α β

/-- Scalar compatibility of `formWedge` on the left. -/
@[simp]
theorem formWedge_smul_left {S : Type*} [Monoid S] [DistribMulAction S A]
    [ContinuousConstSMul S A] [SMulCommClass ℝ S A] [IsScalarTower S A A]
    {k l : ℕ} (c : S) (α : SmoothForm I M A k) (β : SmoothForm I M A l) :
    formWedge (c • α) β = c • formWedge α β :=
  SmoothForm.wedgeWith_smul_left_of_map_smul _ (fun a b ↦ smul_mul_assoc c a b) α β

/-- Scalar compatibility of `formWedge` on the right. -/
@[simp]
theorem formWedge_smul_right {S : Type*} [Monoid S] [DistribMulAction S A]
    [ContinuousConstSMul S A] [SMulCommClass ℝ S A] [SMulCommClass S A A]
    {k l : ℕ} (c : S) (α : SmoothForm I M A k) (β : SmoothForm I M A l) :
    formWedge α (c • β) = c • formWedge α β :=
  SmoothForm.wedgeWith_smul_right_of_map_smul _ (fun a b ↦ mul_smul_comm c a b) α β

theorem formWedge_zero_left {k l : ℕ} (β : SmoothForm I M A l) :
    formWedge (0 : SmoothForm I M A k) β = 0 := by
  rw [map_zero, LinearMap.zero_apply]

@[simp]
theorem formWedge_zero_right {k l : ℕ} (α : SmoothForm I M A k) :
    formWedge α (0 : SmoothForm I M A l) = 0 :=
  map_zero _

theorem formWedge_add_left {k l : ℕ} (α₁ α₂ : SmoothForm I M A k) (β : SmoothForm I M A l) :
    formWedge (α₁ + α₂) β = formWedge α₁ β + formWedge α₂ β := by
  rw [map_add, LinearMap.add_apply]

theorem formWedge_add_right {k l : ℕ} (α : SmoothForm I M A k) (β₁ β₂ : SmoothForm I M A l) :
    formWedge α (β₁ + β₂) = formWedge α β₁ + formWedge α β₂ :=
  map_add _ β₁ β₂

theorem formWedge_sub_left {k l : ℕ} (α₁ α₂ : SmoothForm I M A k) (β : SmoothForm I M A l) :
    formWedge (α₁ - α₂) β = formWedge α₁ β - formWedge α₂ β := by
  rw [map_sub, LinearMap.sub_apply]

theorem formWedge_sub_right {k l : ℕ} (α : SmoothForm I M A k) (β₁ β₂ : SmoothForm I M A l) :
    formWedge α (β₁ - β₂) = formWedge α β₁ - formWedge α β₂ :=
  map_sub _ β₁ β₂

theorem formWedge_neg_left {k l : ℕ} (α : SmoothForm I M A k) (β : SmoothForm I M A l) :
    formWedge (-α) β = -formWedge α β := by
  rw [map_neg, LinearMap.neg_apply]

@[simp]
theorem formWedge_neg_right {k l : ℕ} (α : SmoothForm I M A k) (β : SmoothForm I M A l) :
    formWedge α (-β) = -formWedge α β :=
  map_neg _ β

/-- The constant `1` smooth `0`-form with values in `A`. -/
def constOneForm : SmoothForm I M A 0 :=
  SmoothForm.ofFunction ⟨fun _ ↦ (1 : A), contMDiff_const⟩

@[simp]
theorem constOneForm_apply (x : M) (v : Fin 0 → TangentSpace I x) :
    (constOneForm : SmoothForm I M A 0).1 x v = 1 := by
  have h0 : v = 0 := Subsingleton.elim v 0
  subst h0
  exact congrFun (SmoothForm.ofFunction_apply_zero ⟨fun _ ↦ (1 : A), contMDiff_const⟩) x

/-- Wedging with the constant `1` `0`-form on the right acts as the identity. -/
@[simp]
theorem formWedge_constOneForm_right {k : ℕ} (α : SmoothForm I M A k) :
    formWedge α (constOneForm : SmoothForm I M A 0) = α := by
  ext x v
  rw [formWedge_def, SmoothForm.wedgeWith_apply_zero_right, constOneForm_apply,
    ContinuousLinearMap.mul_apply', mul_one]

/-- Wedging with the constant `1` `0`-form on the left acts as the identity. -/
@[simp]
theorem formWedge_constOneForm_left {k : ℕ} (α : SmoothForm I M A k) :
    castForm (zero_add k) (formWedge (constOneForm : SmoothForm I M A 0) α) = α := by
  ext x v
  rw [castForm_apply, formWedge_def, SmoothForm.wedgeWith_flip,
    SmoothForm.wedgeWith_apply_zero_right, constOneForm_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', one_mul]
  simp only [zero_mul, pow_zero, one_smul]
  congr 1

/-- Iterated wedge power `α^{∧ m}` of a smooth `A`-valued `k`-form, having degree `k * m`. -/
def formPow {k : ℕ} (α : SmoothForm I M A k) : (m : ℕ) → SmoothForm I M A (k * m)
  | 0 => constOneForm
  | m + 1 => formWedge (formPow α m) α

@[simp]
theorem formPow_zero {k : ℕ} (α : SmoothForm I M A k) :
    formPow α 0 = constOneForm :=
  rfl

@[simp]
theorem formPow_succ {k : ℕ} (α : SmoothForm I M A k) (m : ℕ) :
    formPow α (m + 1) = formWedge (formPow α m) α :=
  rfl

/-- First wedge power `α^{∧ 1}` equals `α` after degree transport. -/
theorem formPow_one {k : ℕ} (α : SmoothForm I M A k) :
    castForm (mul_one k) (formPow α 1) = α := by
  ext x v
  rw [castForm_apply, formPow_succ, formPow_zero]
  have hL := congrArg (fun φ : SmoothForm I M A k ↦ φ.1 x v)
    (formWedge_constOneForm_left (I := I) (M := M) α)
  rw [castForm_apply] at hL
  refine Eq.trans ?_ hL
  congr 1

/-- Second wedge power `α^{∧ 2}` equals `α ∧ α` up to degree transport (`k + k = k * 2`). -/
theorem formPow_two {k : ℕ} (α : SmoothForm I M A k) :
    formPow α 2 = castForm (by ring) (formWedge α α) := by
  have h1 : formPow α 1 = castForm (mul_one k).symm α := by
    calc
      formPow α 1 = castForm (mul_one k).symm (castForm (mul_one k) (formPow α 1)) := by
        rw [castForm_castForm, castForm_rfl]
      _ = castForm (mul_one k).symm α := by rw [formPow_one]
  change formWedge (formPow α 1) α = _
  rw [h1, formWedge_castForm_left]

/-- The exterior derivative of the constant `1` `0`-form vanishes (`d 1 = 0`). -/
@[simp]
theorem mextDerivₗ_constOneForm :
    mextDerivₗ I 0 (constOneForm : SmoothForm I M A 0) = 0 := by
  ext x v
  have hv : v = ![v 0] := by
    ext i
    fin_cases i
    rfl
  let φ : RoughForm I M A 0 := (constOneForm : SmoothForm I M A 0).1
  have hcoe : φ = RoughForm.ofFunction I (fun _ : M ↦ (1 : A)) := by
    rw [RoughForm.eq_ofFunction φ]
    simp [φ, constOneForm_apply]
  rw [hv, mextDerivₗ_apply]
  change mextDeriv φ x ![v 0] = 0
  rw [hcoe, mextDeriv_ofFunction_apply, mfderiv_const]
  rfl

/-! ### 3. Trace on Differential Forms and Graded Cyclic Symmetry -/

/-- Apply a cyclic trace `τ : CyclicTrace A` coefficientwise to an `A`-valued smooth form. -/
def trForm (τ : CyclicTrace A) {k : ℕ} (α : SmoothForm I M A k) : SmoothForm I M ℝ k :=
  SmoothForm.mapCoeff τ.tr α

theorem trForm_def (τ : CyclicTrace A) {k : ℕ} (α : SmoothForm I M A k) :
    trForm τ α = SmoothForm.mapCoeff τ.tr α :=
  rfl

@[simp]
theorem trForm_zero (τ : CyclicTrace A) (k : ℕ) :
    trForm τ (0 : SmoothForm I M A k) = 0 :=
  map_zero _

@[simp]
theorem trForm_add (τ : CyclicTrace A) {k : ℕ} (α β : SmoothForm I M A k) :
    trForm τ (α + β) = trForm τ α + trForm τ β :=
  map_add _ α β

@[simp]
theorem trForm_sub (τ : CyclicTrace A) {k : ℕ} (α β : SmoothForm I M A k) :
    trForm τ (α - β) = trForm τ α - trForm τ β :=
  map_sub _ α β

@[simp]
theorem trForm_neg (τ : CyclicTrace A) {k : ℕ} (α : SmoothForm I M A k) :
    trForm τ (-α) = -trForm τ α :=
  map_neg _ α

@[simp]
theorem trForm_smul (τ : CyclicTrace A) {k : ℕ} (c : ℝ) (α : SmoothForm I M A k) :
    trForm τ (c • α) = c • trForm τ α :=
  map_smul _ c α

@[simp]
theorem trForm_castForm (τ : CyclicTrace A) {k l : ℕ} (h : k = l) (α : SmoothForm I M A k) :
    trForm τ (castForm h α) = castForm h (trForm τ α) :=
  SmoothForm.mapCoeff_cast h τ.tr α

/-- Exterior differentiation commutes with taking the trace:
`d(\mathrm{Tr}(α)) = \mathrm{Tr}(dα)`. -/
@[simp]
theorem mextDerivₗ_trForm (τ : CyclicTrace A) {k : ℕ} (α : SmoothForm I M A k) :
    mextDerivₗ I k (trForm τ α) = trForm τ (mextDerivₗ I k α) :=
  SmoothForm.mextDerivₗ_mapCoeff τ.tr α

/-- Continuous bilinear pairing `(a, b) ↦ τ.tr (a * b)` induced by a cyclic trace. -/
private def traceMulBilin (τ : CyclicTrace A) : A →L[ℝ] A →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ A A ℝ τ.tr).comp (ContinuousLinearMap.mul ℝ A)

/-- **Graded cyclic symmetry of trace on differential forms**:
`\mathrm{Tr}(α ∧ β) = (-1)^{k l} \mathrm{Tr}(β ∧ α)` for a `k`-form `α` and `l`-form `β`. -/
theorem trForm_wedge_comm (τ : CyclicTrace A) {k l : ℕ}
    (α : SmoothForm I M A k) (β : SmoothForm I M A l) :
    trForm τ (formWedge α β) =
      (-1 : ℝ) ^ (k * l) • castForm (Nat.add_comm l k) (trForm τ (formWedge β α)) := by
  rw [trForm_def, trForm_def, formWedge_def, formWedge_def]
  have h1 : SmoothForm.mapCoeff τ.tr (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ A) α β) =
      SmoothForm.wedgeWith (traceMulBilin τ) α β := by
    simpa only [SmoothForm.mapCoeff_id, LinearMap.id_apply] using
      SmoothForm.mapCoeff_wedgeWith (ContinuousLinearMap.mul ℝ A) (traceMulBilin τ)
        (ContinuousLinearMap.id ℝ A) (ContinuousLinearMap.id ℝ A) τ.tr (fun _ _ ↦ rfl) α β
  have h2 : SmoothForm.mapCoeff τ.tr (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ A) β α) =
      SmoothForm.wedgeWith (traceMulBilin τ) β α := by
    simpa only [SmoothForm.mapCoeff_id, LinearMap.id_apply] using
      SmoothForm.mapCoeff_wedgeWith (ContinuousLinearMap.mul ℝ A) (traceMulBilin τ)
        (ContinuousLinearMap.id ℝ A) (ContinuousLinearMap.id ℝ A) τ.tr (fun _ _ ↦ rfl) β α
  rw [h1, h2]
  ext x v
  simp only [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    castForm_apply]
  exact SmoothForm.wedgeWith_comm (traceMulBilin τ) (fun a b ↦ τ.tr_mul_comm a b) α β x v

/-- **Triple cyclic shift identity** for traces of wedge products:
`\mathrm{Tr}((α ∧ β) ∧ γ) = (-1)^{k (l + m)} \mathrm{Tr}((β ∧ γ) ∧ α)`. -/
theorem trForm_wedge_cycle (τ : CyclicTrace A) {k l m : ℕ}
    (α : SmoothForm I M A k) (β : SmoothForm I M A l) (γ : SmoothForm I M A m) :
    trForm τ (formWedge (formWedge α β) γ) =
      (-1 : ℝ) ^ (k * (l + m)) •
        castForm (by omega) (trForm τ (formWedge (formWedge β γ) α)) := by
  have hassoc1 : trForm τ (formWedge (formWedge α β) γ) =
      castForm (Nat.add_assoc k l m).symm (trForm τ (formWedge α (formWedge β γ))) := by
    rw [← formWedge_assoc, trForm_castForm, castForm_castForm, castForm_rfl]
  rw [hassoc1, trForm_wedge_comm τ α (formWedge β γ), castForm_smul, castForm_castForm]

/-- Re-associating `α ∧ α^{∧ m} = α^{∧ (m + 1)}` up to degree transport. -/
theorem formWedge_self_formPow {k : ℕ} (α : SmoothForm I M A k) (m : ℕ) :
    castForm (by ring) (formWedge α (formPow α m)) = formPow α (m + 1) := by
  induction m with
  | zero =>
    ext x v
    rw [castForm_apply, formPow_succ, formPow_zero, formWedge_constOneForm_right]
    have hL := congrArg (fun φ : SmoothForm I M A k ↦ φ.1 x (v ∘ Fin.cast (by omega)))
      (formWedge_constOneForm_left (I := I) (M := M) α)
    rw [castForm_apply] at hL
    refine Eq.trans ?_ hL.symm
    congr 1
  | succ m ih =>
    conv_rhs => rw [formPow_succ, ← ih, formWedge_castForm_left]
    ext x v
    rw [castForm_apply, castForm_apply, formWedge_def, formWedge_def, formWedge_def]
    exact (SmoothForm.wedgeWith_assoc_apply (ContinuousLinearMap.mul ℝ A)
      (ContinuousLinearMap.mul ℝ A) (ContinuousLinearMap.mul ℝ A)
      (ContinuousLinearMap.mul ℝ A) (fun a b c ↦ mul_assoc a b c) α (formPow α m) α x
      (v ∘ Fin.cast (by ring))).symm

/-- **Vanishing of `\mathrm{Tr}(ω^{2n})`** (Section 2, Eq. (2.2)): for any `1`-form `conn` and any
`n ≥ 1`, `\mathrm{Tr}(conn^{∧ 2n}) = 0` by graded cyclic symmetry (`2n - 1` is odd). -/
theorem trForm_formPow_oneForm_even_eq_zero (τ : CyclicTrace A)
    (conn : SmoothForm I M A 1) {n : ℕ} (hn : 1 ≤ n) :
    trForm τ (formPow conn (2 * n)) = 0 := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * n = (m + 1) + 1 := ⟨2 * n - 2, by omega⟩
  have hm_odd : Odd (m + 1) := ⟨n - 1, by omega⟩
  have hcast_eq : trForm τ (formPow conn (2 * n)) =
      castForm (congrArg (1 * ·) hm.symm) (trForm τ (formPow conn ((m + 1) + 1))) := by
    generalize 2 * n = d at hm ⊢
    subst hm
    rfl
  rw [hcast_eq, formPow_succ]
  have hcomm := trForm_wedge_comm τ (formPow conn (m + 1)) conn
  have hexp : (-1 : ℝ) ^ ((1 * (m + 1)) * 1) = -1 := by
    rw [one_mul, mul_one]
    exact hm_odd.neg_one_pow
  have hcast : castForm (Nat.add_comm 1 (1 * (m + 1)))
      (trForm τ (formWedge conn (formPow conn (m + 1)))) =
      trForm τ (formWedge (formPow conn (m + 1)) conn) := by
    rw [← trForm_castForm, formWedge_self_formPow conn (m + 1), formPow_succ]
  rw [hexp, neg_one_smul, hcast] at hcomm
  have h2 : (2 : ℝ) • trForm τ (formWedge (formPow conn (m + 1)) conn) = 0 := by
    rw [two_smul]
    nth_rw 1 [hcomm]
    exact neg_add_cancel _
  rw [(smul_eq_zero.mp h2).resolve_left two_ne_zero, castForm_zero]

/-- **Vanishing of odd Pontryagin densities for skew-symmetric curvature forms** (Section 1):
if `T : A →L[ℝ] A` is a continuous trace-preserving anti-automorphism (`T(1) = 1`,
`T(a b) = T(b) T(a)`, `\mathrm{Tr}(T a) = \mathrm{Tr}(a)`) and `R` is a `2`-form satisfying
`T(R) = -R` (as holds for the curvature of a metric-compatible connection), then
`\mathrm{Tr}(R^{∧ n}) = 0` for every odd `n`. -/
theorem trForm_formPow_skew_odd_eq_zero (τ : CyclicTrace A) (T : A →L[ℝ] A)
    (hT_one : T 1 = 1) (hT_mul : ∀ a b : A, T (a * b) = T b * T a)
    (hT_tr : ∀ a : A, τ.tr (T a) = τ.tr a)
    (R : SmoothForm I M A 2) (hR : SmoothForm.mapCoeff T R = -R)
    {n : ℕ} (hn : Odd n) :
    trForm τ (formPow R n) = 0 := by
  have hmap_wedge : ∀ {k l : ℕ} (α : SmoothForm I M A k) (β : SmoothForm I M A l),
      SmoothForm.mapCoeff T (formWedge α β) =
        (-1 : ℝ) ^ (k * l) •
          castForm (Nat.add_comm l k)
            (formWedge (SmoothForm.mapCoeff T β) (SmoothForm.mapCoeff T α)) := by
    intro k l α β
    have h1 : SmoothForm.mapCoeff T (formWedge α β) =
        SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ A).flip
          (SmoothForm.mapCoeff T α) (SmoothForm.mapCoeff T β) :=
      SmoothForm.mapCoeff_wedgeWith (ContinuousLinearMap.mul ℝ A)
        (ContinuousLinearMap.mul ℝ A).flip T T T (fun a b ↦ hT_mul a b) α β
    rw [h1]
    ext x v
    rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      castForm_apply, SmoothForm.wedgeWith_flip, ContinuousLinearMap.flip_flip, formWedge_def]
  have hpow_T : ∀ m : ℕ, SmoothForm.mapCoeff T (formPow R m) = (-1 : ℝ) ^ m • formPow R m := by
    intro m
    induction m with
    | zero =>
      ext x v
      have hv : v = Fin.elim0 := funext fun i ↦ i.elim0
      subst hv
      rw [formPow_zero, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
        pow_zero, one_smul]
      have h1 : (constOneForm : SmoothForm I M A 0).1 x Fin.elim0 = (1 : A) :=
        constOneForm_apply x Fin.elim0
      rw [h1, hT_one]
    | succ m ih =>
      rw [formPow_succ, hmap_wedge, ih, hR]
      have heven : (-1 : ℝ) ^ (Nat.mul 2 m * 2) = 1 := by
        change (-1 : ℝ) ^ ((2 * m) * 2) = 1
        exact Even.neg_one_pow ⟨2 * m, by ring⟩
      rw [heven, one_smul, ← neg_one_smul ℝ R, formWedge_smul_left, formWedge_smul_right,
        castForm_smul, castForm_smul, formWedge_self_formPow R m, smul_smul, pow_succ]
      congr 1
      ring
  have htr_T : trForm τ (SmoothForm.mapCoeff T (formPow R n)) = trForm τ (formPow R n) := by
    ext x v
    simp [trForm, hT_tr]
  rw [hpow_T n, trForm_smul, hn.neg_one_pow, neg_one_smul] at htr_T
  have h2 : (2 : ℝ) • trForm τ (formPow R n) = 0 := by
    rw [two_smul]
    nth_rw 1 [← htr_T]
    exact neg_add_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end AlgebraWedge

end Papers.arxiv_2505_07461

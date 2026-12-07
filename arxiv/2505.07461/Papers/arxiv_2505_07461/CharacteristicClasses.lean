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

public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2505_07461.PontryaginDensity
import Mathlib.Data.Finset.NatAntidiagonal
import TauCeti.LinearAlgebra.Matrix.Determinant.FinFour

/-!
# Total Pontryagin Class, Determinant Identities, and Chern Character Closedness

This module establishes the closedness of the complex and real Chern characters of a connection
curvature `2`-form, constructs the commutative graded `ℝ`-algebra `EvenSmoothForm I M` of
even-degree real differential forms, defines the total Pontryagin class
`\mathcal{P}(R) = \det(I + R / (2\pi))` of a matrix-valued `2`-form, proves the index-contraction
formula for `p_1(R)`, and establishes the `4 × 4` skew-symmetric Cayley-Pfaffian-Newton
determinant identities expanding `\mathcal{P}(R) = 1 + p_1(R) + p_2(R)` with
`p_2(R) = (16 \pi^4)^{-1} \det R`.

## Main declarations

* `Papers.arxiv_2505_07461.complexTrForm_wedge_comm`: graded cyclic symmetry of complex traces
  on algebra-valued smooth differential forms.
* `Papers.arxiv_2505_07461.mextDerivₗ_complexTrForm_curvaturePow`,
  `Papers.arxiv_2505_07461.mextDerivₗ_chernCharacter`,
  `Papers.arxiv_2505_07461.mextDerivₗ_chernCharacter_two`, and
  `Papers.arxiv_2505_07461.mextDerivₗ_chernCharacterTwoReal`: Chern-Weil closedness of complex
  and real Chern characters.
* `Papers.arxiv_2505_07461.EvenSmoothForm`: the commutative graded `ℝ`-algebra
  `\bigoplus_{m \ge 0} \Omega^{2m}(M, \mathbb{R})` of even-degree smooth differential forms.
* `Papers.arxiv_2505_07461.matrixEntryForm` and
  `Papers.arxiv_2505_07461.pontryaginClassOne_eq_sum_matrixEntryForm`: matrix-entry `2`-forms
  `R^{ab}` and the index-contraction identity `p_1(R) = -(8\pi^2)^{-1} \sum_{a,b} R^{ab} \wedge
  R_{ba}`.
* `Papers.arxiv_2505_07461.det_skew_fin_four` and
  `Papers.arxiv_2505_07461.det_one_add_skew_fin_four`: `4 × 4` skew-symmetric determinant
  identities over any commutative `ℝ`-algebra.
* `Papers.arxiv_2505_07461.totalPontryaginClass`,
  `Papers.arxiv_2505_07461.detCurvatureForm4`,
  `Papers.arxiv_2505_07461.pontryaginClassTwo_eq_detCurvatureForm4`,
  `Papers.arxiv_2505_07461.totalPontryaginClass_eq_sum_four`, and
  `Papers.arxiv_2505_07461.totalPontryaginClass_fourManifold`: total Pontryagin class expansion
  `\mathcal{P}(R) = 1 + p_1(R) + p_2(R)` and its `4`-manifold reduction `1 + p_1(R)`.

## Source correspondence

* Section 1 (`\label{totPc}`, Eq. (1.1)): total Pontryagin class
  `\mathcal{P}(F) = \det(I + F / (2\pi))`.
* Section 1 (`\label{sumPcs}`, Eq. (1.2), and line 153): expansion
  `\mathcal{P}(R) = 1 + p_1(R) + p_2(R)` and vanishing of `p_2(R)` in `D = 4`.
* Section 1 (`\label{eq:Pcs12}`, Eq. (1.3)): index-contraction identity
  `p_1(R) = -(8\pi^2)^{-1} R^{ab} \wedge R_{ba}` and determinant identity
  `p_2(R) = (16\pi^4)^{-1} \det R`.
* Section 1 (`\label{defChs}`, Eqs. (1.4)-(1.6)): closedness
  `d \mathrm{ch}_k(F) = 0` and `d \mathrm{ch}_2(F) = 0`.
-/

public section

noncomputable section

open TauCeti
open scoped ContDiff Manifold Matrix.Norms.Frobenius

namespace Papers.arxiv_2505_07461

/-! ### 1. Closedness of Complex and Real Chern Characters -/

section ChernClosedness

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

private theorem complexTrForm_eq_mapCoeff {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (τℂ : ComplexCyclicTrace B) {k : ℕ} (α : SmoothForm I M B k) :
    complexTrForm τℂ α = SmoothForm.mapCoeff (τℂ.tr.restrictScalars ℝ) α :=
  rfl

private theorem chernCharacter_eq_smul {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (τℂ : ComplexCyclicTrace B) (F : SmoothForm I M B 2) (k : ℕ) :
    chernCharacter τℂ F k =
      (((k.factorial : ℂ)⁻¹) * (Complex.I / (2 * (Real.pi : ℂ))) ^ k) •
        complexTrForm τℂ (formPow F k) :=
  rfl

private def complexTraceMulBilin {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (τℂ : ComplexCyclicTrace B) : B →L[ℝ] B →L[ℝ] ℂ :=
  (ContinuousLinearMap.compL ℝ B B ℂ (τℂ.tr.restrictScalars ℝ)).comp
    (ContinuousLinearMap.mul ℝ B)

/-- Exterior differentiation commutes with applying a complex cyclic trace functional. -/
@[simp]
theorem mextDerivₗ_complexTrForm {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (τℂ : ComplexCyclicTrace B) {k : ℕ} (α : SmoothForm I M B k) :
    mextDerivₗ I k (complexTrForm τℂ α) = complexTrForm τℂ (mextDerivₗ I k α) :=
  SmoothForm.mextDerivₗ_mapCoeff (τℂ.tr.restrictScalars ℝ) α

/-- Degree transport commutes with applying a complex cyclic trace functional. -/
@[simp]
theorem complexTrForm_castForm {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (τℂ : ComplexCyclicTrace B) {k l : ℕ} (h : k = l) (α : SmoothForm I M B k) :
    complexTrForm τℂ (castForm h α) = castForm h (complexTrForm τℂ α) :=
  SmoothForm.mapCoeff_cast h (τℂ.tr.restrictScalars ℝ) α

/-- Subtraction distributes through `complexTrForm`. -/
@[simp]
theorem complexTrForm_sub {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (τℂ : ComplexCyclicTrace B) {k : ℕ} (α β : SmoothForm I M B k) :
    complexTrForm τℂ (α - β) = complexTrForm τℂ α - complexTrForm τℂ β :=
  map_sub (SmoothForm.mapCoeff (τℂ.tr.restrictScalars ℝ)) α β

/-- Graded cyclic symmetry of a complex cyclic trace on differential forms:
`\mathrm{Tr}(\alpha \wedge \beta) = (-1)^{k l} \mathrm{Tr}(\beta \wedge \alpha)`. -/
theorem complexTrForm_wedge_comm {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (τℂ : ComplexCyclicTrace B) {k l : ℕ}
    (α : SmoothForm I M B k) (β : SmoothForm I M B l) :
    complexTrForm τℂ (formWedge α β) =
      (-1 : ℝ) ^ (k * l) •
        castForm (Nat.add_comm l k) (complexTrForm τℂ (formWedge β α)) := by
  rw [complexTrForm_eq_mapCoeff, complexTrForm_eq_mapCoeff, formWedge_def, formWedge_def]
  have h1 :
      SmoothForm.mapCoeff (τℂ.tr.restrictScalars ℝ)
          (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ B) α β) =
        SmoothForm.wedgeWith (complexTraceMulBilin τℂ) α β := by
    simpa only [SmoothForm.mapCoeff_id, LinearMap.id_apply] using
      SmoothForm.mapCoeff_wedgeWith (ContinuousLinearMap.mul ℝ B) (complexTraceMulBilin τℂ)
        (ContinuousLinearMap.id ℝ B) (ContinuousLinearMap.id ℝ B) (τℂ.tr.restrictScalars ℝ)
        (fun _ _ ↦ rfl) α β
  have h2 :
      SmoothForm.mapCoeff (τℂ.tr.restrictScalars ℝ)
          (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ B) β α) =
        SmoothForm.wedgeWith (complexTraceMulBilin τℂ) β α := by
    simpa only [SmoothForm.mapCoeff_id, LinearMap.id_apply] using
      SmoothForm.mapCoeff_wedgeWith (ContinuousLinearMap.mul ℝ B) (complexTraceMulBilin τℂ)
        (ContinuousLinearMap.id ℝ B) (ContinuousLinearMap.id ℝ B) (τℂ.tr.restrictScalars ℝ)
        (fun _ _ ↦ rfl) β α
  rw [h1, h2]
  ext x v
  simp only [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    castForm_apply]
  exact SmoothForm.wedgeWith_comm (complexTraceMulBilin τℂ)
    (fun a b ↦ τℂ.tr_mul_comm a b) α β x v

/-- Chern-Weil closedness of complex curvature-power traces: for any connection `1`-form `conn`
with values in a normed `ℂ`-algebra `B` and any `k : ℕ`,
`d \mathrm{Tr}(F^{\wedge k}) = 0` where `F = curvatureForm conn`. -/
theorem mextDerivₗ_complexTrForm_curvaturePow {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (τℂ : ComplexCyclicTrace B) (conn : SmoothForm I M B 1) (k : ℕ) :
    mextDerivₗ I (2 * k) (complexTrForm τℂ (formPow (curvatureForm conn) k)) = 0 := by
  rw [mextDerivₗ_complexTrForm, mextDerivₗ_formPow_curvatureForm, complexTrForm_sub,
    complexTrForm_castForm, complexTrForm_castForm,
    complexTrForm_wedge_comm τℂ (formPow (curvatureForm conn) k) conn]
  have heven : (-1 : ℝ) ^ ((2 * k) * 1) = 1 :=
    Even.neg_one_pow ⟨k, by ring⟩
  rw [heven, one_smul, castForm_castForm, sub_self]

/-- Closedness of the `k`-th complex Chern character `d \mathrm{ch}_k(F) = 0` of the curvature
`F = curvatureForm conn` of a smooth connection `1`-form `conn`. -/
theorem mextDerivₗ_chernCharacter {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (τℂ : ComplexCyclicTrace B) (conn : SmoothForm I M B 1) (k : ℕ) :
    mextDerivₗ I (2 * k) (chernCharacter τℂ (curvatureForm conn) k) = 0 := by
  rw [chernCharacter_eq_smul, SmoothForm.mextDerivₗ_smul,
    mextDerivₗ_complexTrForm_curvaturePow, smul_zero]

/-- Closedness of the second complex Chern character `d \mathrm{ch}_2(F) = 0` for the curvature
`F = curvatureForm conn` of any smooth connection `1`-form `conn`. -/
theorem mextDerivₗ_chernCharacter_two {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (τℂ : ComplexCyclicTrace B) (conn : SmoothForm I M B 1) :
    mextDerivₗ I 4 (chernCharacter τℂ (curvatureForm conn) 2) = 0 :=
  mextDerivₗ_chernCharacter τℂ conn 2

/-- Closedness of the real-valued second Chern character `d \mathrm{ch}_{2,\mathbb{R}}(R) = 0`
for the curvature `R = curvatureForm conn` of any smooth connection `1`-form `conn`. -/
theorem mextDerivₗ_chernCharacterTwoReal {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    mextDerivₗ I 4 (chernCharacterTwoReal τ (curvatureForm conn)) = 0 := by
  rw [chernCharacterTwoReal_eq_csPotential3, map_smul, mextDerivₗ_twice, smul_zero]

/-- Closedness of the first Pontryagin `4`-form `d p_1(R) = 0` for the curvature
`R = curvatureForm conn` of any smooth connection `1`-form `conn`. -/
theorem mextDerivₗ_pontryaginClassOne {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    mextDerivₗ I 4 (pontryaginClassOne τ (curvatureForm conn)) = 0 := by
  rw [← chernCharacterTwoReal_eq_pontryaginClassOne, mextDerivₗ_chernCharacterTwoReal]

end ChernClosedness

/-! ### 2. Commutative Graded Algebra of Even Smooth Differential Forms -/

section EvenSmoothForms

/-- The commutative graded `ℝ`-algebra `\bigoplus_{m \ge 0} \Omega^{2m}(M, \mathbb{R})` of
even-degree real smooth differential forms on `M`, equipped with the exterior wedge product. -/
@[ext]
structure EvenSmoothForm {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M] where
  /-- The underlying finitely supported graded family of even-degree smooth forms. -/
  toDFinsupp : Π₀ m : ℕ, SmoothForm I M ℝ (2 * m)

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

private theorem formWedge_even_comm {i j : ℕ}
    (α : SmoothForm I M ℝ (2 * i)) (β : SmoothForm I M ℝ (2 * j)) :
    formWedge α β = castForm (Nat.add_comm (2 * j) (2 * i)) (formWedge β α) := by
  ext x v
  rw [castForm_apply, formWedge_def, formWedge_def]
  have hcomm := SmoothForm.wedgeWith_comm (ContinuousLinearMap.mul ℝ ℝ)
    (fun a b : ℝ ↦ mul_comm a b) α β x v
  have heven : (-1 : ℝ) ^ ((2 * i) * (2 * j)) = 1 :=
    Even.neg_one_pow ⟨2 * i * j, by ring⟩
  rw [heven, one_smul] at hcomm
  exact hcomm

private theorem castForm_sum {ι' F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k l : ℕ} (h : k = l) (s : Finset ι') (f : ι' → SmoothForm I M F k) :
    castForm h (∑ i ∈ s, f i) = ∑ i ∈ s, castForm h (f i) := by
  subst h
  rfl

namespace EvenSmoothForm

/-- Degree-`2 * m` Cauchy wedge component `\sum_{a + b = m} x_a \wedge y_b` of two finitely
supported families of even-degree smooth forms. -/
def cauchyWedgeComp (x y : Π₀ k : ℕ, SmoothForm I M ℝ (2 * k)) (m : ℕ) :
    SmoothForm I M ℝ (2 * m) :=
  ∑ p ∈ (Finset.antidiagonal m).attach,
    castForm (by have := Finset.mem_antidiagonal.mp p.2; omega)
      (formWedge (x p.1.1) (y p.1.2))

private theorem cauchyWedgeComp_support (x y : Π₀ k : ℕ, SmoothForm I M ℝ (2 * k))
    (sx : { s : Multiset ℕ // ∀ i, i ∈ s ∨ x i = 0 })
    (sy : { s : Multiset ℕ // ∀ j, j ∈ s ∨ y j = 0 }) (m : ℕ) :
    m ∈ (sx.1.product sy.1).map (fun p ↦ p.1 + p.2) ∨ cauchyWedgeComp x y m = 0 := by
  by_cases hm : m ∈ (sx.1.product sy.1).map (fun p ↦ p.1 + p.2)
  · exact Or.inl hm
  · refine Or.inr (Finset.sum_eq_zero fun p _ ↦ ?_)
    have hp : p.1.1 + p.1.2 = m := Finset.mem_antidiagonal.mp p.2
    rcases sx.2 p.1.1 with hx | hx
    · rcases sy.2 p.1.2 with hy | hy
      · exfalso
        apply hm
        rw [← hp]
        exact Multiset.mem_map_of_mem (fun q : ℕ × ℕ ↦ q.1 + q.2)
          (Multiset.mem_product.mpr ⟨hx, hy⟩)
      · rw [hy, formWedge_zero_right, castForm_zero]
    · rw [hx, formWedge_zero_left, castForm_zero]

instance instZero : Zero (EvenSmoothForm I M) := ⟨⟨0⟩⟩

instance instOne : One (EvenSmoothForm I M) :=
  ⟨⟨DFinsupp.single (β := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) 0 constOneForm⟩⟩

instance instAdd : Add (EvenSmoothForm I M) := ⟨fun x y ↦ ⟨x.1 + y.1⟩⟩
instance instNeg : Neg (EvenSmoothForm I M) := ⟨fun x ↦ ⟨-x.1⟩⟩
instance instSub : Sub (EvenSmoothForm I M) := ⟨fun x y ↦ ⟨x.1 - y.1⟩⟩
instance instSMulNat : SMul ℕ (EvenSmoothForm I M) := ⟨fun n x ↦ ⟨n • x.1⟩⟩
instance instSMulInt : SMul ℤ (EvenSmoothForm I M) := ⟨fun z x ↦ ⟨z • x.1⟩⟩
instance instSMulReal : SMul ℝ (EvenSmoothForm I M) := ⟨fun r x ↦ ⟨r • x.1⟩⟩

instance instMul : Mul (EvenSmoothForm I M) where
  mul x y :=
    ⟨{ toFun := cauchyWedgeComp x.1 y.1
       support' := x.1.support'.bind fun sx ↦ y.1.support'.map fun sy ↦
         ⟨(sx.1.product sy.1).map (fun p ↦ p.1 + p.2),
           by exact cauchyWedgeComp_support x.1 y.1 sx sy⟩ }⟩

private theorem toDFinsupp_mul_apply (x y : EvenSmoothForm I M) (m : ℕ) :
    (x * y).toDFinsupp m =
      ∑ p ∈ (Finset.antidiagonal m).attach,
        castForm (by have := Finset.mem_antidiagonal.mp p.2; omega)
          (formWedge (x.toDFinsupp p.1.1) (y.toDFinsupp p.1.2)) := by
  rfl

private theorem mul_comm_aux (x y : EvenSmoothForm I M) : x * y = y * x := by
  refine EvenSmoothForm.ext (DFinsupp.ext fun m ↦ ?_)
  rw [toDFinsupp_mul_apply, toDFinsupp_mul_apply]
  let e : { p : ℕ × ℕ // p ∈ Finset.antidiagonal m } ≃
      { p : ℕ × ℕ // p ∈ Finset.antidiagonal m } :=
    { toFun := fun p ↦ ⟨(p.1.2, p.1.1), Finset.mem_antidiagonal.mpr
        ((add_comm p.1.2 p.1.1).trans (Finset.mem_antidiagonal.mp p.2))⟩
      invFun := fun p ↦ ⟨(p.1.2, p.1.1), Finset.mem_antidiagonal.mpr
        ((add_comm p.1.2 p.1.1).trans (Finset.mem_antidiagonal.mp p.2))⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  refine Finset.sum_equiv e (fun _ ↦ by simp only [Finset.mem_attach]) fun p _ ↦ ?_
  dsimp [e]
  rw [formWedge_even_comm (x.toDFinsupp p.1.1) (y.toDFinsupp p.1.2), castForm_castForm]

private theorem one_mul_aux (x : EvenSmoothForm I M) : 1 * x = x := by
  refine EvenSmoothForm.ext (DFinsupp.ext fun m ↦ ?_)
  rw [toDFinsupp_mul_apply]
  have hmem : (0, m) ∈ Finset.antidiagonal m := Finset.mem_antidiagonal.mpr (zero_add m)
  rw [Finset.sum_eq_single ⟨(0, m), hmem⟩]
  · change castForm (zero_add (2 * m))
      (formWedge
        ((DFinsupp.single (β := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) 0 constOneForm) 0)
        (x.toDFinsupp m)) = x.toDFinsupp m
    rw [DFinsupp.single_eq_same]
    exact formWedge_constOneForm_left (x.toDFinsupp m)
  · intro p _ hp
    have hp0 : p.1.1 ≠ 0 := by
      intro h0
      apply hp
      apply Subtype.ext
      apply Prod.ext h0
      have hm := Finset.mem_antidiagonal.mp p.2
      dsimp at hm ⊢
      omega
    change castForm _
      (formWedge
        ((DFinsupp.single (β := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) 0 constOneForm) p.1.1)
        (x.toDFinsupp p.1.2)) = 0
    rw [DFinsupp.single_eq_of_ne hp0, formWedge_zero_left, castForm_zero]
  · intro hnot
    exact (hnot (Finset.mem_attach _ _)).elim

private theorem left_distrib_aux (x y z : EvenSmoothForm I M) :
    x * (y + z) = x * y + x * z := by
  refine EvenSmoothForm.ext (DFinsupp.ext fun m ↦ ?_)
  simp only [toDFinsupp_mul_apply]
  change ∑ p ∈ (Finset.antidiagonal m).attach,
      castForm _ (formWedge (x.1 p.1.1) (y.1 p.1.2 + z.1 p.1.2)) =
    (∑ p ∈ (Finset.antidiagonal m).attach, _) + ∑ p ∈ (Finset.antidiagonal m).attach, _
  simp_rw [formWedge_add_right, castForm_add]
  exact Finset.sum_add_distrib

private theorem right_distrib_aux (x y z : EvenSmoothForm I M) :
    (x + y) * z = x * z + y * z := by
  refine EvenSmoothForm.ext (DFinsupp.ext fun m ↦ ?_)
  simp only [toDFinsupp_mul_apply]
  change ∑ p ∈ (Finset.antidiagonal m).attach,
      castForm _ (formWedge (x.1 p.1.1 + y.1 p.1.1) (z.1 p.1.2)) =
    (∑ p ∈ (Finset.antidiagonal m).attach, _) + ∑ p ∈ (Finset.antidiagonal m).attach, _
  simp_rw [formWedge_add_left, castForm_add]
  exact Finset.sum_add_distrib

private theorem zero_mul_aux (x : EvenSmoothForm I M) : 0 * x = 0 := by
  refine EvenSmoothForm.ext (DFinsupp.ext fun m ↦ ?_)
  rw [toDFinsupp_mul_apply]
  exact Finset.sum_eq_zero fun p _ ↦ by
    change castForm _ (formWedge 0 (x.toDFinsupp p.1.2)) = 0
    rw [formWedge_zero_left, castForm_zero]

private theorem mul_zero_aux (x : EvenSmoothForm I M) : x * 0 = 0 := by
  refine EvenSmoothForm.ext (DFinsupp.ext fun m ↦ ?_)
  rw [toDFinsupp_mul_apply]
  exact Finset.sum_eq_zero fun p _ ↦ by
    change castForm _ (formWedge (x.toDFinsupp p.1.1) 0) = 0
    rw [formWedge_zero_right, castForm_zero]

private theorem single_mul_single (a b : ℕ)
    (α : SmoothForm I M ℝ (2 * a)) (β : SmoothForm I M ℝ (2 * b)) :
    (⟨DFinsupp.single (β := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) a α⟩ : EvenSmoothForm I M) *
      ⟨DFinsupp.single (β := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) b β⟩ =
    ⟨DFinsupp.single (β := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) (a + b)
      (castForm (Nat.mul_add 2 a b).symm (formWedge α β))⟩ := by
  refine EvenSmoothForm.ext (DFinsupp.ext fun m ↦ ?_)
  rw [toDFinsupp_mul_apply]
  by_cases hab : a + b = m
  · subst hab
    have hmem : (a, b) ∈ Finset.antidiagonal (a + b) := Finset.mem_antidiagonal.mpr rfl
    rw [DFinsupp.single_eq_same, Finset.sum_eq_single ⟨(a, b), hmem⟩]
    · change castForm _
        (formWedge
          ((DFinsupp.single (β := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) a α) a)
          ((DFinsupp.single (β := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) b β) b)) = _
      rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same]
    · intro p _ hp
      change castForm _
        (formWedge
          ((DFinsupp.single (β := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) a α) p.1.1)
          ((DFinsupp.single (β := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) b β) p.1.2)) = 0
      by_cases ha : p.1.1 = a
      · have hb : p.1.2 ≠ b := fun hb ↦ hp (Subtype.ext (Prod.ext ha hb))
        rw [DFinsupp.single_eq_of_ne hb, formWedge_zero_right, castForm_zero]
      · rw [DFinsupp.single_eq_of_ne ha, formWedge_zero_left, castForm_zero]
    · intro hnot
      exact (hnot (Finset.mem_attach _ _)).elim
  · rw [DFinsupp.single_eq_of_ne (Ne.symm hab)]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hp : p.1.1 + p.1.2 = m := Finset.mem_antidiagonal.mp p.2
    change castForm _
      (formWedge
        ((DFinsupp.single (β := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) a α) p.1.1)
        ((DFinsupp.single (β := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) b β) p.1.2)) = 0
    by_cases ha : p.1.1 = a
    · have hb : p.1.2 ≠ b := by omega
      rw [DFinsupp.single_eq_of_ne hb, formWedge_zero_right, castForm_zero]
    · rw [DFinsupp.single_eq_of_ne ha, formWedge_zero_left, castForm_zero]

private theorem single_mul_assoc (a b c : ℕ)
    (α : SmoothForm I M ℝ (2 * a)) (β : SmoothForm I M ℝ (2 * b))
    (γ : SmoothForm I M ℝ (2 * c)) :
    (⟨DFinsupp.single (β := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) a α⟩ : EvenSmoothForm I M) *
      ⟨DFinsupp.single b β⟩ * ⟨DFinsupp.single c γ⟩ =
    ⟨DFinsupp.single a α⟩ * (⟨DFinsupp.single b β⟩ * ⟨DFinsupp.single c γ⟩) := by
  rw [single_mul_single, single_mul_single, single_mul_single, single_mul_single]
  apply EvenSmoothForm.ext
  have hsingle : ∀ {i j : ℕ} (hij : i = j) (φ : SmoothForm I M ℝ (2 * i))
      (ψ : SmoothForm I M ℝ (2 * j)),
      castForm (congrArg (2 * ·) hij) φ = ψ →
      DFinsupp.single (β := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) i φ =
        DFinsupp.single j ψ := by
    intro i j hij φ ψ hφ
    subst hij
    exact congrArg (DFinsupp.single i) hφ
  refine hsingle (add_assoc a b c) _ _ ?_
  rw [formWedge_castForm_left, formWedge_castForm_right, castForm_castForm,
    castForm_castForm, castForm_castForm, ← formWedge_assoc, castForm_castForm]

private theorem mul_assoc_aux (x y z : EvenSmoothForm I M) : x * y * z = x * (y * z) := by
  have hz_step : ∀ (a b : ℕ) (α : SmoothForm I M ℝ (2 * a)) (β : SmoothForm I M ℝ (2 * b))
      (z₀ : Π₀ k : ℕ, SmoothForm I M ℝ (2 * k)),
      (⟨DFinsupp.single a α⟩ : EvenSmoothForm I M) * ⟨DFinsupp.single b β⟩ * ⟨z₀⟩ =
        ⟨DFinsupp.single a α⟩ * (⟨DFinsupp.single b β⟩ * ⟨z₀⟩) := by
    intro a b α β z₀
    refine DFinsupp.induction
      (p := fun w ↦
        (⟨DFinsupp.single a α⟩ : EvenSmoothForm I M) * ⟨DFinsupp.single b β⟩ * ⟨w⟩ =
          ⟨DFinsupp.single a α⟩ * (⟨DFinsupp.single b β⟩ * ⟨w⟩))
      z₀ ?_ fun c γ z' _ _ ihz ↦ ?_
    · change _ * (0 : EvenSmoothForm I M) = _ * (_ * (0 : EvenSmoothForm I M))
      rw [mul_zero_aux, mul_zero_aux, mul_zero_aux]
    · change _ * ((⟨DFinsupp.single c γ⟩ : EvenSmoothForm I M) + ⟨z'⟩) =
        _ * (_ * ((⟨DFinsupp.single c γ⟩ : EvenSmoothForm I M) + ⟨z'⟩))
      rw [left_distrib_aux, left_distrib_aux, left_distrib_aux, single_mul_assoc, ihz]
  have hy_step : ∀ (a : ℕ) (α : SmoothForm I M ℝ (2 * a))
      (y₀ : Π₀ k : ℕ, SmoothForm I M ℝ (2 * k)),
      (⟨DFinsupp.single a α⟩ : EvenSmoothForm I M) * ⟨y₀⟩ * z =
        ⟨DFinsupp.single a α⟩ * (⟨y₀⟩ * z) := by
    intro a α y₀
    refine DFinsupp.induction
      (p := fun w ↦
        (⟨DFinsupp.single a α⟩ : EvenSmoothForm I M) * ⟨w⟩ * z =
          ⟨DFinsupp.single a α⟩ * (⟨w⟩ * z))
      y₀ ?_ fun b β y' _ _ ihy ↦ ?_
    · change (_ * (0 : EvenSmoothForm I M)) * z = _ * ((0 : EvenSmoothForm I M) * z)
      rw [mul_zero_aux, zero_mul_aux, mul_zero_aux]
    · change (_ * ((⟨DFinsupp.single b β⟩ : EvenSmoothForm I M) + ⟨y'⟩)) * z =
        _ * (((⟨DFinsupp.single b β⟩ : EvenSmoothForm I M) + ⟨y'⟩) * z)
      rw [left_distrib_aux, right_distrib_aux, right_distrib_aux, left_distrib_aux,
        hz_step a b α β z.1, ihy]
  rcases x with ⟨x₀⟩
  refine DFinsupp.induction
    (p := fun w ↦ (⟨w⟩ : EvenSmoothForm I M) * y * z = ⟨w⟩ * (y * z))
    x₀ ?_ fun a α x' _ _ ihx ↦ ?_
  · change (0 : EvenSmoothForm I M) * y * z = (0 : EvenSmoothForm I M) * (y * z)
    rw [zero_mul_aux, zero_mul_aux, zero_mul_aux]
  · change (⟨DFinsupp.single a α⟩ + ⟨x'⟩) * y * z =
      (⟨DFinsupp.single a α⟩ + ⟨x'⟩) * (y * z)
    rw [right_distrib_aux, right_distrib_aux, right_distrib_aux, hy_step a α y.1, ihx]

instance instCommRing : CommRing (EvenSmoothForm I M) :=
  { Function.Injective.addCommGroup toDFinsupp (fun _ _ h ↦ EvenSmoothForm.ext h)
      rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) with
    left_distrib := fun x y z ↦ by exact left_distrib_aux x y z
    right_distrib := fun x y z ↦ by exact right_distrib_aux x y z
    zero_mul := fun x ↦ by exact zero_mul_aux x
    mul_zero := fun x ↦ by exact mul_zero_aux x
    mul_assoc := fun x y z ↦ by exact mul_assoc_aux x y z
    one_mul := fun x ↦ by exact one_mul_aux x
    mul_one := fun x ↦ by exact (mul_comm_aux x 1).trans (one_mul_aux x)
    mul_comm := fun x y ↦ by exact mul_comm_aux x y }

instance instModuleReal : Module ℝ (EvenSmoothForm I M) :=
  Function.Injective.module ℝ
    { toFun := toDFinsupp, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ EvenSmoothForm.ext h) (fun _ _ ↦ rfl)

private theorem smul_one_mul_eq_smul (r : ℝ) (x : EvenSmoothForm I M) :
    (r • (1 : EvenSmoothForm I M)) * x = r • x := by
  refine EvenSmoothForm.ext (DFinsupp.ext fun m ↦ ?_)
  rw [toDFinsupp_mul_apply]
  have hmem : (0, m) ∈ Finset.antidiagonal m := Finset.mem_antidiagonal.mpr (zero_add m)
  rw [Finset.sum_eq_single ⟨(0, m), hmem⟩]
  · change castForm (zero_add (2 * m))
      (formWedge
        (r • (DFinsupp.single (β := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) 0 constOneForm 0))
        (x.toDFinsupp m)) = r • x.toDFinsupp m
    rw [DFinsupp.single_eq_same, formWedge_smul_left, castForm_smul,
      formWedge_constOneForm_left]
  · intro p _ hp
    have hp0 : p.1.1 ≠ 0 := by
      intro h0
      apply hp
      apply Subtype.ext
      apply Prod.ext h0
      have hm := Finset.mem_antidiagonal.mp p.2
      dsimp at hm ⊢
      omega
    change castForm _
      (formWedge
        (r • (DFinsupp.single (β := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) 0 constOneForm p.1.1))
        (x.toDFinsupp p.1.2)) = 0
    rw [DFinsupp.single_eq_of_ne hp0, smul_zero, formWedge_zero_left, castForm_zero]
  · intro hnot
    exact (hnot (Finset.mem_attach _ _)).elim

instance instAlgebraReal : Algebra ℝ (EvenSmoothForm I M) :=
  Algebra.ofModule
    (fun r x y ↦ by
      rw [← smul_one_mul_eq_smul r x, ← smul_one_mul_eq_smul r (x * y), mul_assoc])
    (fun r x y ↦ by
      rw [mul_comm x (r • y), ← smul_one_mul_eq_smul r y, mul_assoc, mul_comm y x,
        smul_one_mul_eq_smul r (x * y)])

/-- Embed a homogeneous smooth differential form of degree `2 * m` into `EvenSmoothForm I M`. -/
def ofDegree (m : ℕ) : SmoothForm I M ℝ (2 * m) →ₗ[ℝ] EvenSmoothForm I M where
  toFun α := ⟨DFinsupp.lsingle (R := ℝ) (M := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) m α⟩
  map_add' α β := EvenSmoothForm.ext
    (map_add (DFinsupp.lsingle (R := ℝ) (M := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) m) α β)
  map_smul' c α := EvenSmoothForm.ext
    (map_smul (DFinsupp.lsingle (R := ℝ) (M := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) m) c α)

/-- Project an element of `EvenSmoothForm I M` onto its degree-`2 * m` homogeneous component. -/
def component (m : ℕ) : EvenSmoothForm I M →ₗ[ℝ] SmoothForm I M ℝ (2 * m) where
  toFun x := DFinsupp.lapply (R := ℝ) (M := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) m x.toDFinsupp
  map_add' x y := map_add (DFinsupp.lapply m) x.toDFinsupp y.toDFinsupp
  map_smul' c x := map_smul (DFinsupp.lapply m) c x.toDFinsupp

/-- Projecting `ofDegree m α` onto degree `m` recovers `α`. -/
@[simp]
theorem component_ofDegree_self (m : ℕ) (α : SmoothForm I M ℝ (2 * m)) :
    component m (ofDegree m α) = α := by
  change (DFinsupp.single (β := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) m α) m = α
  exact DFinsupp.single_eq_same

/-- Projecting `ofDegree n α` onto a distinct degree `m` (`n ≠ m`) yields `0`. -/
theorem component_ofDegree_of_ne {m n : ℕ} (h : n ≠ m) (α : SmoothForm I M ℝ (2 * n)) :
    component m (ofDegree n α) = 0 := by
  change (DFinsupp.single (β := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) n α) m = 0
  exact DFinsupp.single_eq_of_ne h.symm

/-- Two even smooth forms are equal if and only if all of their homogeneous components agree. -/
theorem ext_component {x y : EvenSmoothForm I M}
    (h : ∀ m : ℕ, component m x = component m y) : x = y :=
  EvenSmoothForm.ext (DFinsupp.ext h)

/-- Embedding the constant `1` `0`-form in degree `0` gives the multiplicative identity `1` of
`EvenSmoothForm I M`. -/
theorem ofDegree_zero_constOneForm :
    ofDegree (I := I) (M := M) 0 constOneForm = 1 := by
  apply EvenSmoothForm.ext
  exact DFinsupp.lsingle_apply (R := ℝ) (M := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) 0 constOneForm

/-- Multiplication of homogeneous even-degree differential forms in `EvenSmoothForm I M` is given
by their wedge product in summed degree. -/
theorem ofDegree_mul_ofDegree (a b : ℕ)
    (α : SmoothForm I M ℝ (2 * a)) (β : SmoothForm I M ℝ (2 * b)) :
    ofDegree a α * ofDegree b β =
      ofDegree (a + b) (castForm (Nat.mul_add 2 a b).symm (formWedge α β)) := by
  change (⟨DFinsupp.lsingle (R := ℝ) (M := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) a α⟩ :
      EvenSmoothForm I M) *
    ⟨DFinsupp.lsingle (R := ℝ) (M := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) b β⟩ =
    ⟨DFinsupp.lsingle (R := ℝ) (M := fun k : ℕ ↦ SmoothForm I M ℝ (2 * k)) (a + b) _⟩
  rw [DFinsupp.lsingle_apply, DFinsupp.lsingle_apply, DFinsupp.lsingle_apply]
  exact single_mul_single a b α β

/-- Squaring a homogeneous `4`-form (`m = 2`) in `EvenSmoothForm I M` equals the degree-`8`
(`m = 4`) wedge square. -/
theorem ofDegree_two_sq (α : SmoothForm I M ℝ 4) :
    (ofDegree 2 α) ^ 2 = ofDegree 4 (formWedge α α) := by
  rw [sq, ofDegree_mul_ofDegree 2 2 α α, castForm_rfl]

end EvenSmoothForm

end EvenSmoothForms

/-! ### 3. Matrix Entry Extraction and Index-Contraction Identity for `p_1(R)` -/

section MatrixForms

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]

private def toNormedCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : F →ₗ[ℝ] ℝ) : F →L[ℝ] ℝ :=
  f.toContinuousLinearMap

private theorem toNormedCLM_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (f : F →ₗ[ℝ] ℝ) (x : F) :
       toNormedCLM f x = f x := by
  rw [toNormedCLM, LinearMap.coe_toContinuousLinearMap']

/-- Continuous `ℝ`-linear functional extracting the `(a, b)` entry of a real square matrix
with respect to the Frobenius norm topology. -/
def matrixEntryCLM {ι : Type*} [Fintype ι] (a b : ι) :
    @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Matrix ι ι ℝ)
      (inferInstance : NormedAddCommGroup (Matrix ι ι ℝ)).toUniformSpace.toTopologicalSpace _
      ℝ _ _ _ _ :=
  toNormedCLM (F := Matrix ι ι ℝ)
    { toFun := fun A ↦ A a b
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp]
theorem matrixEntryCLM_apply {ι : Type*} [Fintype ι] (a b : ι) (A : Matrix ι ι ℝ) :
    matrixEntryCLM a b A = A a b := by
  exact toNormedCLM_apply _ A

/-- Extract the `(a, b)` scalar smooth form entry `R^{a b}` from a real matrix-valued smooth
differential form `R`. -/
def matrixEntryForm {ι : Type*} [Fintype ι] {k : ℕ}
    (R : SmoothForm I M (Matrix ι ι ℝ) k) (a b : ι) : SmoothForm I M ℝ k :=
  SmoothForm.mapCoeff (matrixEntryCLM a b) R

theorem matrixEntryForm_def {ι : Type*} [Fintype ι] {k : ℕ}
    (R : SmoothForm I M (Matrix ι ι ℝ) k) (a b : ι) :
    matrixEntryForm R a b = SmoothForm.mapCoeff (matrixEntryCLM a b) R := by
  rfl

@[simp]
theorem matrixEntryForm_apply {ι : Type*} [Fintype ι] {k : ℕ}
    (R : SmoothForm I M (Matrix ι ι ℝ) k) (a b : ι) (x : M)
    (v : Fin k → TangentSpace I x) :
    (matrixEntryForm R a b).1 x v = (R.1 x v) a b := by
  rw [matrixEntryForm_def, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    matrixEntryCLM_apply]

@[simp]
theorem matrixEntryForm_castForm {ι : Type*} [Fintype ι] {k l : ℕ} (h : k = l)
    (R : SmoothForm I M (Matrix ι ι ℝ) k) (a b : ι) :
    matrixEntryForm (castForm h R) a b = castForm h (matrixEntryForm R a b) := by
  rw [matrixEntryForm_def, matrixEntryForm_def]
  exact SmoothForm.mapCoeff_cast h (matrixEntryCLM a b) R

private theorem smoothForm_sum_apply {ι' F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : ℕ} (s : Finset ι') (f : ι' → SmoothForm I M F k) (x : M)
    (v : Fin k → TangentSpace I x) :
    (∑ i ∈ s, f i).1 x v = ∑ i ∈ s, (f i).1 x v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact congrArg ((f j).1 x v + ·) ih

/-- The `(a, c)` matrix entry of a matrix-valued wedge product `α ∧ β` expands as the contracted
wedge sum `\sum_b \alpha^{a b} \wedge \beta^{b c}`. -/
theorem matrixEntryForm_formWedge {ι : Type*} [Fintype ι] [DecidableEq ι] {k l : ℕ}
    (α : SmoothForm I M (Matrix ι ι ℝ) k) (β : SmoothForm I M (Matrix ι ι ℝ) l) (a c : ι) :
    matrixEntryForm (formWedge α β) a c =
      ∑ b : ι, formWedge (matrixEntryForm α a b) (matrixEntryForm β b c) := by
  ext x v
  rw [matrixEntryForm_apply, smoothForm_sum_apply, formWedge_def, SmoothForm.wedgeWith_apply]
  simp only [formWedge_def, SmoothForm.wedgeWith_apply, matrixEntryForm_apply,
    ContinuousLinearMap.mul_apply']
  rw [Matrix.smul_apply, Matrix.sum_apply, Finset.smul_sum]
  simp only [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Matrix.smul_apply, Matrix.mul_apply, Finset.smul_sum, Finset.smul_sum]

/-- The matrix trace of a matrix-valued smooth form equals the sum of its diagonal entry forms. -/
theorem trForm_matrix_eq_sum_diag {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    (α : SmoothForm I M (Matrix ι ι ℝ) k) :
    trForm (matrixCyclicTrace ι) α = ∑ a : ι, matrixEntryForm α a a := by
  ext x v
  rw [trForm_def, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
    matrixCyclicTrace_tr_apply, Matrix.trace, smoothForm_sum_apply]
  simp only [Matrix.diag_apply, matrixEntryForm_apply]

/-- Matrix trace of a wedge product `α ∧ β` expands in matrix entries as
`\mathrm{Tr}(\alpha \wedge \beta) = \sum_{a, b} \alpha^{a b} \wedge \beta^{b a}`. -/
theorem trForm_matrix_formWedge {ι : Type*} [Fintype ι] [DecidableEq ι] {k l : ℕ}
    (α : SmoothForm I M (Matrix ι ι ℝ) k) (β : SmoothForm I M (Matrix ι ι ℝ) l) :
    trForm (matrixCyclicTrace ι) (formWedge α β) =
      ∑ a : ι, ∑ b : ι, formWedge (matrixEntryForm α a b) (matrixEntryForm β b a) := by
  rw [trForm_matrix_eq_sum_diag]
  exact Finset.sum_congr rfl fun a _ ↦ matrixEntryForm_formWedge α β a a

private theorem pontryaginClassOne_eq_smul_trForm {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (τ : CyclicTrace A) (R : SmoothForm I M A 2) :
    pontryaginClassOne τ R = (-(1 / (8 * Real.pi ^ 2))) • trForm τ (formWedge R R) :=
  rfl

/-- Index-contraction identity for the first Pontryagin `4`-form of a matrix-valued `2`-form `R`:
`p_1(R) = -\frac{1}{8\pi^2} \sum_{a, b} R^{a b} \wedge R_{b a}`. -/
theorem pontryaginClassOne_eq_sum_matrixEntryForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : SmoothForm I M (Matrix ι ι ℝ) 2) :
    pontryaginClassOne (matrixCyclicTrace ι) R =
      (-(1 / (8 * Real.pi ^ 2))) •
        ∑ a : ι, ∑ b : ι, formWedge (matrixEntryForm R a b) (matrixEntryForm R b a) := by
  rw [pontryaginClassOne_eq_smul_trForm, trForm_matrix_formWedge]

/-! ### 4. `4 × 4` Skew-Symmetric Cayley-Pfaffian-Newton Determinant Identities -/

private theorem skew_diag_eq_zero {S : Type*} [CommRing S] [Algebra ℝ S]
    {n : Type*} {X : Matrix n n S} (hskew : X.transpose = -X) (i : n) :
    X i i = 0 := by
  have hi : X i i = -X i i := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hskew i) i
  have h2 : (2 : ℝ) • X i i = 0 := by
    rw [two_smul]
    nth_rw 1 [hi]
    exact neg_add_cancel (X i i)
  calc
    X i i = ((1 / 2 : ℝ) * 2) • X i i := by norm_num
    _ = (1 / 2 : ℝ) • ((2 : ℝ) • X i i) := mul_smul (1 / 2 : ℝ) 2 (X i i)
    _ = 0 := by rw [h2, smul_zero]

private theorem skew_apply_swap {S : Type*} [CommRing S]
    {n : Type*} {X : Matrix n n S} (hskew : X.transpose = -X) (i j : n) :
    X j i = -X i j := by
  simpa [Matrix.transpose_apply] using congrFun (congrFun hskew i) j

private theorem eight_mul_det_skew_fin_four {S : Type*} [CommRing S]
    (X : Matrix (Fin 4) (Fin 4) S)
    (hdiag : ∀ i : Fin 4, X i i = 0)
    (hskew : ∀ i j : Fin 4, X j i = -X i j) :
    (8 : S) * Matrix.det X =
      (Matrix.trace (X * X)) ^ 2 - 2 * Matrix.trace (X * X * (X * X)) := by
  have htr2 :
      Matrix.trace (X * X) =
        -(2 * (X 0 1 ^ 2 + X 0 2 ^ 2 + X 0 3 ^ 2 +
          X 1 2 ^ 2 + X 1 3 ^ 2 + X 2 3 ^ 2)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four]
    rw [hdiag 0, hdiag 1, hdiag 2, hdiag 3,
      hskew 0 1, hskew 0 2, hskew 0 3, hskew 1 2, hskew 1 3, hskew 2 3]
    ring
  have htr4 :
      Matrix.trace (X * X * (X * X)) =
        ∑ i : Fin 4, ∑ j : Fin 4, (X * X) i j * (X * X) j i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Matrix.det_fin_four, htr2, htr4]
  simp only [Fin.sum_univ_four, Matrix.mul_apply]
  rw [hdiag 0, hdiag 1, hdiag 2, hdiag 3,
    hskew 0 1, hskew 0 2, hskew 0 3, hskew 1 2, hskew 1 3, hskew 2 3]
  ring

private theorem two_mul_det_one_add_skew_fin_four {S : Type*} [CommRing S]
    (X : Matrix (Fin 4) (Fin 4) S)
    (hdiag : ∀ i : Fin 4, X i i = 0)
    (hskew : ∀ i j : Fin 4, X j i = -X i j) :
    (2 : S) * Matrix.det (1 + X) =
      2 - Matrix.trace (X * X) + 2 * Matrix.det X := by
  have htr2 :
      Matrix.trace (X * X) =
        -(2 * (X 0 1 ^ 2 + X 0 2 ^ 2 + X 0 3 ^ 2 +
          X 1 2 ^ 2 + X 1 3 ^ 2 + X 2 3 ^ 2)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_four]
    rw [hdiag 0, hdiag 1, hdiag 2, hdiag 3,
      hskew 0 1, hskew 0 2, hskew 0 3, hskew 1 2, hskew 1 3, hskew 2 3]
    ring
  rw [Matrix.det_fin_four (1 + X), Matrix.det_fin_four X, htr2]
  simp only [Matrix.add_apply, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ite_true, ite_false]
  rw [hdiag 0, hdiag 1, hdiag 2, hdiag 3,
    hskew 0 1, hskew 0 2, hskew 0 3, hskew 1 2, hskew 1 3, hskew 2 3]
  ring

private theorem eight_smul_eq_mul {S : Type*} [CommRing S] [Algebra ℝ S] (y : S) :
    (8 : ℝ) • y = (8 : S) * y := by
  rw [Algebra.smul_def, map_ofNat]

private theorem two_smul_eq_mul {S : Type*} [CommRing S] [Algebra ℝ S] (y : S) :
    (2 : ℝ) • y = (2 : S) * y := by
  rw [Algebra.smul_def, map_ofNat]

/-- For any `4 × 4` skew-symmetric matrix `X` over a commutative `ℝ`-algebra `S`,
`\det X = \frac{1}{8}\big((\mathrm{Tr}(X^2))^2 - 2\,\mathrm{Tr}(X^4)\big)`. -/
theorem det_skew_fin_four {S : Type*} [CommRing S] [Algebra ℝ S]
    (X : Matrix (Fin 4) (Fin 4) S) (hskew : X.transpose = -X) :
    Matrix.det X =
      (1 / 8 : ℝ) •
        ((Matrix.trace (X * X)) ^ 2 - (2 : ℝ) • Matrix.trace (X * X * (X * X))) := by
  have h8 : (8 : ℝ) • Matrix.det X =
      (Matrix.trace (X * X)) ^ 2 - (2 : ℝ) • Matrix.trace (X * X * (X * X)) := by
    rw [eight_smul_eq_mul, two_smul_eq_mul]
    exact eight_mul_det_skew_fin_four X (skew_diag_eq_zero hskew) (skew_apply_swap hskew)
  have h := congrArg ((1 / 8 : ℝ) • ·) h8
  rw [smul_smul, show (1 / 8 : ℝ) * 8 = 1 by norm_num, one_smul] at h
  exact h

/-- For any `4 × 4` skew-symmetric matrix `X` over a commutative `ℝ`-algebra `S`,
`\det(1 + X) = 1 - \frac{1}{2}\,\mathrm{Tr}(X^2) + \det X`. -/
theorem det_one_add_skew_fin_four {S : Type*} [CommRing S] [Algebra ℝ S]
    (X : Matrix (Fin 4) (Fin 4) S) (hskew : X.transpose = -X) :
    Matrix.det (1 + X) =
      1 - (1 / 2 : ℝ) • Matrix.trace (X * X) + Matrix.det X := by
  have h2 : (2 : ℝ) • Matrix.det (1 + X) =
      (2 : ℝ) • (1 : S) - Matrix.trace (X * X) + (2 : ℝ) • Matrix.det X := by
    rw [two_smul_eq_mul, two_smul_eq_mul, two_smul_eq_mul, mul_one]
    exact two_mul_det_one_add_skew_fin_four X (skew_diag_eq_zero hskew) (skew_apply_swap hskew)
  have h := congrArg ((1 / 2 : ℝ) • ·) h2
  rw [smul_smul, smul_add, smul_sub, smul_smul, smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, one_smul, one_smul] at h
  exact h

/-! ### 5. Total Pontryagin Class and `4 × 4` Curvature Expansion -/

/-- Embed a real matrix-valued `2`-form `R` as a matrix over `EvenSmoothForm I M` concentrated
in homogeneous degree `2` (`m = 1`). -/
def curvatureEvenMatrix {ι : Type*} [Fintype ι]
    (R : SmoothForm I M (Matrix ι ι ℝ) 2) : Matrix ι ι (EvenSmoothForm I M) :=
  Matrix.of fun a b ↦ EvenSmoothForm.ofDegree 1 (matrixEntryForm R a b)

theorem curvatureEvenMatrix_def {ι : Type*} [Fintype ι]
    (R : SmoothForm I M (Matrix ι ι ℝ) 2) :
    curvatureEvenMatrix R =
      Matrix.of fun a b ↦ EvenSmoothForm.ofDegree 1 (matrixEntryForm R a b) := by
  rfl

@[simp]
theorem curvatureEvenMatrix_apply {ι : Type*} [Fintype ι]
    (R : SmoothForm I M (Matrix ι ι ℝ) 2) (a b : ι) :
    curvatureEvenMatrix R a b = EvenSmoothForm.ofDegree 1 (matrixEntryForm R a b) := by
  rfl

/-- The total Pontryagin class `\mathcal{P}(R) = \det(I + R / (2\pi))` of a matrix-valued
curvature `2`-form `R`, valued in the commutative algebra `EvenSmoothForm I M`. -/
def totalPontryaginClass {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : SmoothForm I M (Matrix ι ι ℝ) 2) : EvenSmoothForm I M :=
  Matrix.det (1 + ((1 / (2 * Real.pi)) : ℝ) • curvatureEvenMatrix R)

theorem totalPontryaginClass_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : SmoothForm I M (Matrix ι ι ℝ) 2) :
    totalPontryaginClass R =
      Matrix.det (1 + ((1 / (2 * Real.pi)) : ℝ) • curvatureEvenMatrix R) := by
  rfl

/-- The top determinant `8`-form `\det R` of a `4 × 4` matrix-valued `2`-form `R`, obtained as
the degree-`8` (`m = 4`) component of `\det(curvatureEvenMatrix R)`. -/
def detCurvatureForm4
    (R : SmoothForm I M (Matrix (Fin 4) (Fin 4) ℝ) 2) : SmoothForm I M ℝ 8 :=
  EvenSmoothForm.component 4 (Matrix.det (curvatureEvenMatrix R))

theorem detCurvatureForm4_def
    (R : SmoothForm I M (Matrix (Fin 4) (Fin 4) ℝ) 2) :
    detCurvatureForm4 R =
      EvenSmoothForm.component 4 (Matrix.det (curvatureEvenMatrix R)) := by
  rfl

private def evenMatrixOfDegree {ι : Type*} [Fintype ι] (m : ℕ)
    (Φ : SmoothForm I M (Matrix ι ι ℝ) (2 * m)) : Matrix ι ι (EvenSmoothForm I M) :=
  Matrix.of fun a b ↦ EvenSmoothForm.ofDegree m (matrixEntryForm Φ a b)

private theorem evenMatrixOfDegree_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (m₁ m₂ : ℕ)
    (Φ₁ : SmoothForm I M (Matrix ι ι ℝ) (2 * m₁))
    (Φ₂ : SmoothForm I M (Matrix ι ι ℝ) (2 * m₂)) :
    evenMatrixOfDegree m₁ Φ₁ * evenMatrixOfDegree m₂ Φ₂ =
      evenMatrixOfDegree (m₁ + m₂)
        (castForm (Nat.mul_add 2 m₁ m₂).symm (formWedge Φ₁ Φ₂)) := by
  ext a c
  simp only [Matrix.mul_apply, evenMatrixOfDegree, Matrix.of_apply,
    EvenSmoothForm.ofDegree_mul_ofDegree]
  rw [← map_sum, ← castForm_sum, ← matrixEntryForm_formWedge, matrixEntryForm_castForm]

private theorem trace_evenMatrixOfDegree {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ℕ)
    (Φ : SmoothForm I M (Matrix ι ι ℝ) (2 * m)) :
    Matrix.trace (evenMatrixOfDegree m Φ) =
      EvenSmoothForm.ofDegree m (trForm (matrixCyclicTrace ι) Φ) := by
  simp only [Matrix.trace, Matrix.diag_apply, evenMatrixOfDegree, Matrix.of_apply]
  rw [← map_sum, ← trForm_matrix_eq_sum_diag]

private theorem curvatureEvenMatrix_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : SmoothForm I M (Matrix ι ι ℝ) 2) :
    curvatureEvenMatrix R * curvatureEvenMatrix R =
      evenMatrixOfDegree 2 (formWedge R R) := by
  rw [curvatureEvenMatrix_def]
  exact (evenMatrixOfDegree_mul 1 1 R R).trans (by rw [castForm_rfl])

private theorem trace_curvatureEvenMatrix_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : SmoothForm I M (Matrix ι ι ℝ) 2) :
    Matrix.trace (curvatureEvenMatrix R * curvatureEvenMatrix R) =
      EvenSmoothForm.ofDegree 2 (trForm (matrixCyclicTrace ι) (formWedge R R)) := by
  rw [curvatureEvenMatrix_mul_self, trace_evenMatrixOfDegree]

private theorem formPow_four_twoForm {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (R : SmoothForm I M A 2) :
    formPow R 4 = formWedge (formWedge R R) (formWedge R R) := by
  have h2 : formPow R 2 = formWedge R R := by
    rw [formPow_two, castForm_rfl]
  have h3 : formPow R 3 = formWedge (formWedge R R) R := by
    change formPow R (2 + 1) = _
    rw [formPow_succ, h2]
  change formPow R (3 + 1) = _
  rw [formPow_succ, h3]
  have hassoc := formWedge_assoc (formWedge R R) R R
  rw [castForm_rfl] at hassoc
  exact hassoc

private theorem trace_curvatureEvenMatrix_pow_four {ι : Type*} [Fintype ι] [DecidableEq ι]
    (R : SmoothForm I M (Matrix ι ι ℝ) 2) :
    Matrix.trace ((curvatureEvenMatrix R * curvatureEvenMatrix R) *
        (curvatureEvenMatrix R * curvatureEvenMatrix R)) =
      EvenSmoothForm.ofDegree 4 (trForm (matrixCyclicTrace ι) (formPow R 4)) := by
  rw [curvatureEvenMatrix_mul_self, evenMatrixOfDegree_mul 2 2, trace_evenMatrixOfDegree,
    castForm_rfl, formPow_four_twoForm]

private theorem curvatureEvenMatrix_transpose_of_skew {ι : Type*} [Fintype ι]
    (R : SmoothForm I M (Matrix ι ι ℝ) 2)
    (hR : ∀ a b : ι, matrixEntryForm R b a = -matrixEntryForm R a b) :
    (curvatureEvenMatrix R).transpose = -curvatureEvenMatrix R := by
  ext a b
  simp only [Matrix.transpose_apply, Matrix.neg_apply, curvatureEvenMatrix_apply,
    hR a b, map_neg]

private theorem det_curvatureEvenMatrix_eq_ofDegree_four
    (R : SmoothForm I M (Matrix (Fin 4) (Fin 4) ℝ) 2)
    (hR : ∀ a b : Fin 4, matrixEntryForm R b a = -matrixEntryForm R a b) :
    Matrix.det (curvatureEvenMatrix R) =
      EvenSmoothForm.ofDegree 4
        ((1 / 8 : ℝ) •
          (formWedge (trForm (matrixCyclicTrace (Fin 4)) (formWedge R R))
              (trForm (matrixCyclicTrace (Fin 4)) (formWedge R R)) -
            (2 : ℝ) • trForm (matrixCyclicTrace (Fin 4)) (formPow R 4))) := by
  rw [det_skew_fin_four (curvatureEvenMatrix R) (curvatureEvenMatrix_transpose_of_skew R hR),
    trace_curvatureEvenMatrix_sq, EvenSmoothForm.ofDegree_two_sq,
    trace_curvatureEvenMatrix_pow_four, ← map_smul, ← map_sub, ← map_smul]

private theorem pontryaginClassTwo_eq_smul {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (τ : CyclicTrace A) (R : SmoothForm I M A 2) :
    pontryaginClassTwo τ R =
      (1 / (128 * Real.pi ^ 4)) •
        (formWedge (trForm τ (formWedge R R)) (trForm τ (formWedge R R)) -
          (2 : ℝ) • trForm τ (formPow R 4)) :=
  rfl

/-- Determinant formula for the second Pontryagin `8`-form of a skew-symmetric `4 × 4`
matrix-valued `2`-form `R`: `p_2(R) = \frac{1}{16\pi^4} \det R`. -/
theorem pontryaginClassTwo_eq_detCurvatureForm4
    (R : SmoothForm I M (Matrix (Fin 4) (Fin 4) ℝ) 2)
    (hR : ∀ a b : Fin 4, matrixEntryForm R b a = -matrixEntryForm R a b) :
    pontryaginClassTwo (matrixCyclicTrace (Fin 4)) R =
      (1 / (16 * Real.pi ^ 4)) • detCurvatureForm4 R := by
  rw [detCurvatureForm4_def, det_curvatureEvenMatrix_eq_ofDegree_four R hR,
    EvenSmoothForm.component_ofDegree_self, smul_smul, pontryaginClassTwo_eq_smul]
  congr 1
  ring

/-- Expansion of the total Pontryagin class `\mathcal{P}(R) = 1 + p_1(R) + p_2(R)` in
`EvenSmoothForm I M` for any skew-symmetric `4 × 4` matrix-valued `2`-form `R`. -/
theorem totalPontryaginClass_eq_sum_four
    (R : SmoothForm I M (Matrix (Fin 4) (Fin 4) ℝ) 2)
    (hR : ∀ a b : Fin 4, matrixEntryForm R b a = -matrixEntryForm R a b) :
    totalPontryaginClass R =
      EvenSmoothForm.ofDegree 0 constOneForm +
        EvenSmoothForm.ofDegree 2 (pontryaginClassOne (matrixCyclicTrace (Fin 4)) R) +
        EvenSmoothForm.ofDegree 4 (pontryaginClassTwo (matrixCyclicTrace (Fin 4)) R) := by
  let c : ℝ := 1 / (2 * Real.pi)
  have hYskew : (c • curvatureEvenMatrix R).transpose = -(c • curvatureEvenMatrix R) := by
    rw [Matrix.transpose_smul, curvatureEvenMatrix_transpose_of_skew R hR, smul_neg]
  rw [totalPontryaginClass_def]
  change Matrix.det (1 + c • curvatureEvenMatrix R) = _
  rw [det_one_add_skew_fin_four (c • curvatureEvenMatrix R) hYskew]
  have hY2 :
      -((1 / 2 : ℝ) •
          Matrix.trace ((c • curvatureEvenMatrix R) * (c • curvatureEvenMatrix R))) =
        EvenSmoothForm.ofDegree 2 (pontryaginClassOne (matrixCyclicTrace (Fin 4)) R) := by
    rw [← neg_smul, smul_mul_smul_comm, Matrix.trace_smul, trace_curvatureEvenMatrix_sq,
      smul_smul, ← map_smul, pontryaginClassOne_eq_smul_trForm]
    congr 2
    dsimp [c]
    ring
  have hYdet :
      Matrix.det (c • curvatureEvenMatrix R) =
        EvenSmoothForm.ofDegree 4 (pontryaginClassTwo (matrixCyclicTrace (Fin 4)) R) := by
    have hdet_eq :
        Matrix.det (curvatureEvenMatrix R) =
          EvenSmoothForm.ofDegree 4 (detCurvatureForm4 R) := by
      rw [detCurvatureForm4_def, det_curvatureEvenMatrix_eq_ofDegree_four R hR,
        EvenSmoothForm.component_ofDegree_self]
    rw [Matrix.det_smul_of_tower, Fintype.card_fin, hdet_eq, ← map_smul,
      pontryaginClassTwo_eq_detCurvatureForm4 R hR]
    congr 2
    dsimp [c]
    ring
  rw [sub_eq_add_neg, hY2, hYdet, EvenSmoothForm.ofDegree_zero_constOneForm]

/-- On a `4`-dimensional manifold (`Module.finrank ℝ E = 4`), the degree-`8` class `p_2(R)`
vanishes identically and the total Pontryagin class reduces to `\mathcal{P}(R) = 1 + p_1(R)`. -/
theorem totalPontryaginClass_fourManifold
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 4)
    (R : SmoothForm I M (Matrix (Fin 4) (Fin 4) ℝ) 2)
    (hR : ∀ a b : Fin 4, matrixEntryForm R b a = -matrixEntryForm R a b) :
    totalPontryaginClass R =
      EvenSmoothForm.ofDegree 0 constOneForm +
        EvenSmoothForm.ofDegree 2 (pontryaginClassOne (matrixCyclicTrace (Fin 4)) R) := by
  rw [totalPontryaginClass_eq_sum_four R hR,
    pontryaginClassTwo_eq_zero_of_finrank_eq_four hdim, map_zero, add_zero]

end MatrixForms

end Papers.arxiv_2505_07461

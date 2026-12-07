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

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
public import Papers.arxiv_2505_07461.AlgebraForm

/-!
# Curvature Forms, Pontryagin Densities, Chern Characters, and $D=4$ Transgression

This module defines the curvature `2`-form `R = dω + ω ∧ ω` of an algebra-valued connection
`1`-form `ω`, proves the Bianchi identity `dR = R ∧ ω - ω ∧ R`, establishes closedness
`d \mathrm{Tr}(R^n) = 0` of the normalized Pontryagin densities `\mathcal{P}_{2n}`, relates
`\mathcal{P}_{2n}` to the Chern characters `\mathrm{ch}_n(R)`, proves the `D = 4` Pontryagin
class identities for `p_1(R)` and `p_2(R)`, and establishes the `D = 4` Chern-Simons transgression
`\mathcal{P}_4 = d \mathcal{K}_3`.

## Main declarations

* `Papers.arxiv_2505_07461.curvatureForm`: curvature `2`-form `dω + ω ∧ ω`.
* `Papers.arxiv_2505_07461.mextDerivₗ_curvatureForm`: Bianchi identity `dR = R ∧ ω - ω ∧ R`.
* `Papers.arxiv_2505_07461.pontryaginDensity`: normalized Pontryagin density
  `\mathcal{P}_{2n} = \mathrm{Tr}(R^{∧ n})`.
* `Papers.arxiv_2505_07461.mextDerivₗ_pontryaginDensity`: Chern-Weil closedness
  `d \mathcal{P}_{2n} = 0` for all `n ≥ 1`.
* `Papers.arxiv_2505_07461.chernCharacter`: `k`-th complex Chern character
  `\mathrm{ch}_k(F) = \frac{1}{k!} \mathrm{Tr}((\mathrm{i} F / (2\pi))^k)`.
* `Papers.arxiv_2505_07461.pontryaginClassOne` and `Papers.arxiv_2505_07461.pontryaginClassTwo`:
  `D = 4` Pontryagin classes `p_1(R)` and `p_2(R)`, and vanishing of `p_2(R)` on `4`-manifolds.
* `Papers.arxiv_2505_07461.csPotential3` and `Papers.arxiv_2505_07461.mextDerivₗ_csPotential3`:
  `D = 4` Chern-Simons potential `\mathcal{K}_3(\omega) = \mathrm{Tr}(\omega \wedge d\omega +
  \frac{2}{3} \omega^3)` satisfying `d \mathcal{K}_3(\omega) = \mathcal{P}_4(\omega)`.

## Source correspondence

* Section 1: total Pontryagin
  class, `p_1(R)`, `p_2(R)`, Chern characters, closedness, and `D = 4` Chern-Simons potential.
* Section 2: normalized Pontryagin density
  `\mathcal{P}_{2n} = \mathrm{Tr}(R^n)`.

## Formalization Notes

* Eq. (1.7) writes `\mathrm{ch}_2(F) = d \mathcal{K}_3(A)` with
  `\mathcal{K}_3(A) = \mathrm{Tr}(A \wedge dA + \frac{2}{3} A^3)` (Eq. (1.8)), omitting the
  factor `-1 / (8 \pi^2)` relating `\mathrm{ch}_2(F)` to `\mathcal{P}_4(A) = \mathrm{Tr}(F^2) =
  d \mathcal{K}_3(A)`. Both `mextDerivₗ_csPotential3` (`d \mathcal{K}_3(\omega) = \mathcal{P}_4`)
  and `chernCharacterTwoReal_eq_csPotential3` (`\mathrm{ch}_2 = -(8\pi^2)^{-1} d \mathcal{K}_3`)
  are proved here.
-/

@[expose] public section

noncomputable section

open TauCeti
open scoped ContDiff Manifold Matrix.Norms.Frobenius

namespace Papers.arxiv_2505_07461

/-! ### 1. Curvature 2-Form and Bianchi Identity -/

section Curvature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The curvature `2`-form `R = dω + ω ∧ ω` of an algebra-valued connection `1`-form `ω`. -/
def curvatureForm (conn : SmoothForm I M A 1) : SmoothForm I M A 2 :=
  mextDerivₗ I 1 conn + formWedge conn conn

theorem curvatureForm_def (conn : SmoothForm I M A 1) :
    curvatureForm conn = mextDerivₗ I 1 conn + formWedge conn conn :=
  rfl

/-- **Bianchi identity**: `dR = R ∧ ω - ω ∧ R` for `R = dω + ω ∧ ω`. -/
theorem mextDerivₗ_curvatureForm (conn : SmoothForm I M A 1) :
    mextDerivₗ I 2 (curvatureForm conn) =
      castForm (show 2 + 1 = 3 by omega) (formWedge (curvatureForm conn) conn) -
        castForm (show 1 + 2 = 3 by omega) (formWedge conn (curvatureForm conn)) := by
  rw [curvatureForm_def, map_add, mextDerivₗ_twice, zero_add]
  change mextDerivₗ I (1 + 1) (formWedge conn conn) = _
  rw [mextDerivₗ_formWedge]
  have hpow : (-1 : ℝ) ^ (1 : ℕ) = -1 := pow_one (-1 : ℝ)
  rw [hpow, neg_one_smul, formWedge_add_left, formWedge_add_right, castForm_add, castForm_add,
    ← sub_eq_add_neg]
  have hassoc :
      castForm (show 1 + 1 + 1 = 3 by omega) (formWedge (formWedge conn conn) conn) =
        castForm (show 1 + (1 + 1) = 3 by omega) (formWedge conn (formWedge conn conn)) := by
    rw [← formWedge_assoc, castForm_castForm]
  rw [hassoc]
  abel

/-- Exterior derivative of an iterated wedge power of a `2`-form `R`:
`d(R^{∧ (m + 1)}) = cast (d(R^{∧ m}) ∧ R) + cast (R^{∧ m} ∧ dR)`. -/
theorem mextDerivₗ_formPow_twoForm (R : SmoothForm I M A 2) (m : ℕ) :
    mextDerivₗ I (2 * (m + 1)) (formPow R (m + 1)) =
      castForm (show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega)
          (formWedge (mextDerivₗ I (2 * m) (formPow R m)) R) +
        castForm (show 2 * m + (2 + 1) = 2 * (m + 1) + 1 by omega)
          (formWedge (formPow R m) (mextDerivₗ I 2 R)) := by
  have hdeg : mextDerivₗ I (2 * (m + 1)) (formPow R (m + 1)) =
      castForm (show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega)
        (mextDerivₗ I (2 * m + 2) (formWedge (formPow R m) R)) := by
    rw [formPow_succ, ← mextDerivₗ_castForm (show 2 * m + 2 = 2 * (m + 1) by omega)]
    congr 1
  rw [hdeg, mextDerivₗ_formWedge]
  have heven : (-1 : ℝ) ^ (2 * m) = 1 := Even.neg_one_pow ⟨m, by ring⟩
  rw [heven, one_smul, castForm_add, castForm_castForm, castForm_castForm]

private theorem commutator_step_cast (conn : SmoothForm I M A 1) (m : ℕ) :
    (castForm (show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega)
        (formWedge
          (castForm (show 2 * m + 1 = 2 * m + 1 by omega)
            (formWedge (formPow (curvatureForm conn) m) conn))
          (curvatureForm conn)) -
      castForm (show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega)
        (formWedge
          (castForm (show 1 + 2 * m = 2 * m + 1 by omega)
            (formWedge conn (formPow (curvatureForm conn) m)))
          (curvatureForm conn))) +
    (castForm (show 2 * m + (2 + 1) = 2 * (m + 1) + 1 by omega)
        (formWedge (formPow (curvatureForm conn) m)
          (castForm (show 2 + 1 = 3 by omega) (formWedge (curvatureForm conn) conn))) -
      castForm (show 2 * m + (2 + 1) = 2 * (m + 1) + 1 by omega)
        (formWedge (formPow (curvatureForm conn) m)
          (castForm (show 1 + 2 = 3 by omega) (formWedge conn (curvatureForm conn))))) =
    castForm (show 2 * (m + 1) + 1 = 2 * (m + 1) + 1 by omega)
        (formWedge (formPow (curvatureForm conn) (m + 1)) conn) -
      castForm (show 1 + 2 * (m + 1) = 2 * (m + 1) + 1 by omega)
        (formWedge conn (formPow (curvatureForm conn) (m + 1))) := by
  rw [formWedge_castForm_left, formWedge_castForm_left, formWedge_castForm_right,
    formWedge_castForm_right, castForm_castForm, castForm_castForm, castForm_castForm,
    castForm_castForm, formPow_succ, ← formWedge_assoc, ← formWedge_assoc,
    castForm_castForm, castForm_castForm]
  have h1 :
      castForm (show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by omega)
          (formWedge (formWedge (formPow (curvatureForm conn) m) (curvatureForm conn)) conn) =
        castForm (show 2 * (m + 1) + 1 = 2 * (m + 1) + 1 by omega)
          (formWedge (formWedge (formPow (curvatureForm conn) m) (curvatureForm conn)) conn) := rfl
  have h2 :
      castForm (show 1 + 2 * m + 2 = 2 * (m + 1) + 1 by omega)
          (formWedge (formWedge conn (formPow (curvatureForm conn) m)) (curvatureForm conn)) =
        castForm (show 1 + (2 * m + 2) = 2 * (m + 1) + 1 by omega)
          (formWedge conn (formWedge (formPow (curvatureForm conn) m) (curvatureForm conn))) := by
    rw [← formWedge_assoc, castForm_castForm]
  have h3 :
      castForm (show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega)
          (formWedge (formWedge (formPow (curvatureForm conn) m) conn) (curvatureForm conn)) =
        castForm (show 2 * m + (1 + 2) = 2 * (m + 1) + 1 by omega)
          (formWedge (formPow (curvatureForm conn) m) (formWedge conn (curvatureForm conn))) := by
    rw [← formWedge_assoc, castForm_castForm]
  rw [h1, h2, h3]
  abel

/-- For `R = curvatureForm conn`, `d(R^{∧ m}) = R^{∧ m} ∧ ω - ω ∧ R^{∧ m}` up to degree cast. -/
theorem mextDerivₗ_formPow_curvatureForm (conn : SmoothForm I M A 1) (m : ℕ) :
    mextDerivₗ I (2 * m) (formPow (curvatureForm conn) m) =
      castForm (show 2 * m + 1 = 2 * m + 1 by omega)
          (formWedge (formPow (curvatureForm conn) m) conn) -
        castForm (show 1 + 2 * m = 2 * m + 1 by omega)
          (formWedge conn (formPow (curvatureForm conn) m)) := by
  induction m with
  | zero =>
    have h0 : mextDerivₗ I (2 * 0) (formPow (curvatureForm conn) 0) = 0 := by
      change mextDerivₗ I 0 (constOneForm : SmoothForm I M A 0) = 0
      exact mextDerivₗ_constOneForm
    rw [h0]
    ext x v
    have hL := congrArg (fun φ : SmoothForm I M A 1 ↦ φ.1 x (v ∘ Fin.cast (by omega)))
      (formWedge_constOneForm_left (I := I) (M := M) conn)
    rw [castForm_apply] at hL
    have hL' : (formWedge (constOneForm : SmoothForm I M A 0) conn).1 x (v ∘ Fin.cast (by omega)) =
        conn.1 x (v ∘ Fin.cast (by omega)) := by
      refine Eq.trans ?_ hL
      congr 1
    change (0 : SmoothForm I M A (2 * 0 + 1)).1 x v =
      (castForm (show 2 * 0 + 1 = 2 * 0 + 1 by omega)
          (formWedge (formPow (curvatureForm conn) 0) conn)).1 x v -
        (castForm (show 1 + 2 * 0 = 2 * 0 + 1 by omega)
          (formWedge conn (formPow (curvatureForm conn) 0))).1 x v
    rw [castForm_apply, castForm_apply, formPow_zero, formWedge_constOneForm_right, hL']
    simp
  | succ m ih =>
    rw [mextDerivₗ_formPow_twoForm, ih, mextDerivₗ_curvatureForm]
    rw [formWedge_sub_left, formWedge_sub_right, castForm_sub, castForm_sub]
    exact commutator_step_cast conn m

/-! ### 2. Normalized Pontryagin Density and Chern-Weil Closedness -/

/-- The normalized Pontryagin density `\mathcal{P}_{2n} = \mathrm{Tr}(R^{∧ n})` of degree `2n`
(Section 2, Eq. (2.2)). -/
def pontryaginDensity (τ : CyclicTrace A) (conn : SmoothForm I M A 1) (n : ℕ) :
    SmoothForm I M ℝ (2 * n) :=
  trForm τ (formPow (curvatureForm conn) n)

theorem pontryaginDensity_def (τ : CyclicTrace A) (conn : SmoothForm I M A 1) (n : ℕ) :
    pontryaginDensity τ conn n = trForm τ (formPow (curvatureForm conn) n) :=
  rfl

/-- **Chern-Weil closedness** (`d \mathcal{P}_{2n} = 0`, Section 1, Eq. (1.6)):
for any connection `1`-form `conn` and any `n : ℕ`, the exterior derivative of the normalized
Pontryagin density `\mathcal{P}_{2n}` vanishes identically. -/
theorem mextDerivₗ_pontryaginDensity (τ : CyclicTrace A) (conn : SmoothForm I M A 1) (n : ℕ) :
    mextDerivₗ I (2 * n) (pontryaginDensity τ conn n) = 0 := by
  rw [pontryaginDensity_def, mextDerivₗ_trForm, mextDerivₗ_formPow_curvatureForm, trForm_sub,
    trForm_castForm, trForm_castForm, trForm_wedge_comm τ (formPow (curvatureForm conn) n) conn]
  have heven : (-1 : ℝ) ^ ((2 * n) * 1) = 1 :=
    Even.neg_one_pow ⟨n, by ring⟩
  rw [heven, one_smul, castForm_castForm, sub_self]

/-! ### 3. Chern Characters and Normalization Bridge -/

/-- Apply a complex cyclic trace `τℂ : ComplexCyclicTrace B` coefficientwise to a `B`-valued
smooth form. -/
def complexTrForm {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (τℂ : ComplexCyclicTrace B) {k : ℕ} (α : SmoothForm I M B k) : SmoothForm I M ℂ k :=
  SmoothForm.mapCoeff (τℂ.tr.restrictScalars ℝ) α

/-- The `k`-th Chern character
`\mathrm{ch}_k(F) = \frac{1}{k!} \mathrm{Tr}((\mathrm{i} F / (2\pi))^k)`
(Section 1, Eq. (1.4)). -/
def chernCharacter {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (τℂ : ComplexCyclicTrace B) (F : SmoothForm I M B 2) (k : ℕ) :
    SmoothForm I M ℂ (2 * k) :=
  (((k.factorial : ℂ)⁻¹) * (Complex.I / (2 * (Real.pi : ℂ))) ^ k) •
    complexTrForm τℂ (formPow F k)

/-- Relation between the `n`-th Chern character and `\mathrm{Tr}(F^{∧ n})`
(Section 2, Eq. (2.2)):
`\left(\frac{2\pi}{\mathrm{i}}\right)^n n!\,\mathrm{ch}_n(F) = \mathrm{Tr}(F^{∧ n})`. -/
theorem chernCharacter_scaled_eq_tr {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (τℂ : ComplexCyclicTrace B) (F : SmoothForm I M B 2) (n : ℕ) :
    (((2 * (Real.pi : ℂ)) / Complex.I) ^ n * (n.factorial : ℂ)) •
        chernCharacter τℂ F n =
      complexTrForm τℂ (formPow F n) := by
  rw [chernCharacter, smul_smul]
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  have hfac : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h1 : ((2 * (Real.pi : ℂ)) / Complex.I) * (Complex.I / (2 * (Real.pi : ℂ))) = 1 :=
    (div_mul_div_cancel₀ hI).trans (div_self hpi)
  have h2 : (n.factorial : ℂ) * (n.factorial : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hfac
  have hprod :
      (((2 * (Real.pi : ℂ)) / Complex.I) ^ n * (n.factorial : ℂ)) *
        (((n.factorial : ℂ)⁻¹) * (Complex.I / (2 * (Real.pi : ℂ))) ^ n) = 1 := by
    calc
      (((2 * (Real.pi : ℂ)) / Complex.I) ^ n * (n.factorial : ℂ)) *
          (((n.factorial : ℂ)⁻¹) * (Complex.I / (2 * (Real.pi : ℂ))) ^ n)
        = (((2 * (Real.pi : ℂ)) / Complex.I) * (Complex.I / (2 * (Real.pi : ℂ)))) ^ n *
            ((n.factorial : ℂ) * (n.factorial : ℂ)⁻¹) := by
          rw [mul_pow]
          ring
      _ = 1 ^ n * 1 := by rw [h1, h2]
      _ = 1 := by simp
  rw [hprod, one_smul]

/-- Explicit `D = 4` formula for the second Chern character
(Section 1, Eq. (1.5)):
`\mathrm{ch}_2(R) = -\frac{1}{8\pi^2} \mathrm{Tr}(R \wedge R)`. -/
theorem chernCharacter_two_eq {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    (τℂ : ComplexCyclicTrace B) (R : SmoothForm I M B 2) :
    chernCharacter τℂ R 2 =
      (-(1 / (8 * (Real.pi : ℂ) ^ 2))) • complexTrForm τℂ (formWedge R R) := by
  have hpow2 : formPow R 2 = formWedge R R := by
    rw [formPow_two, castForm_rfl]
  rw [chernCharacter, hpow2]
  congr 1
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hfac2 : ((2 : ℕ).factorial : ℂ) = 2 := by norm_num
  rw [hfac2]
  calc
    (2 : ℂ)⁻¹ * (Complex.I / (2 * (Real.pi : ℂ))) ^ 2
      = (2 : ℂ)⁻¹ * (Complex.I ^ 2 / (4 * (Real.pi : ℂ) ^ 2)) := by ring
    _ = (2 : ℂ)⁻¹ * ((-1) / (4 * (Real.pi : ℂ) ^ 2)) := by rw [hI2]
    _ = -(1 / (8 * (Real.pi : ℂ) ^ 2)) := by ring

/-! ### 4. `D = 4` Pontryagin Classes `p_1(R)`, `p_2(R)` and Vanishing in Dimension 4 -/

/-- First Pontryagin form `p_1(R) = -\frac{1}{8\pi^2} \mathrm{Tr}(R \wedge R)`
(Section 1, Eq. (1.3)). -/
def pontryaginClassOne (τ : CyclicTrace A) (R : SmoothForm I M A 2) : SmoothForm I M ℝ 4 :=
  (-(1 / (8 * Real.pi ^ 2))) • trForm τ (formWedge R R)

/-- Second Pontryagin form
`p_2(R) = \frac{1}{128\pi^4}\big((\mathrm{Tr}(R \wedge R))^2 - 2\,\mathrm{Tr}(R^{∧ 4})\big)`
(Section 1, Eq. (1.3)). -/
def pontryaginClassTwo (τ : CyclicTrace A) (R : SmoothForm I M A 2) : SmoothForm I M ℝ 8 :=
  (1 / (128 * Real.pi ^ 4)) •
    (formWedge (trForm τ (formWedge R R)) (trForm τ (formWedge R R)) -
      (2 : ℝ) • trForm τ (formPow R 4))

/-- On a `4`-dimensional manifold (`Module.finrank ℝ E = 4`), any `8`-form (and in particular
`p_2(R)`) vanishes identically (Section 1, line 153). -/
theorem pontryaginClassTwo_eq_zero_of_finrank_eq_four
    [FiniteDimensional ℝ E] (hdim : Module.finrank ℝ E = 4)
    (τ : CyclicTrace A) (R : SmoothForm I M A 2) :
    pontryaginClassTwo τ R = 0 := by
  ext x v
  have hlt : Module.finrank ℝ (TangentSpace I x) < 8 := by
    change Module.finrank ℝ E < 8
    omega
  rw [ContinuousAlternatingMap.eq_zero_of_finrank_lt ((pontryaginClassTwo τ R).1 x) hlt]
  simp

/-- Real-valued second Chern character
`\mathrm{ch}_{2,\mathbb{R}}(R) = -\frac{1}{8\pi^2} \mathrm{Tr}(R \wedge R)`
coinciding with `p_1(R)` (Section 1, Eq. (1.5)). -/
def chernCharacterTwoReal (τ : CyclicTrace A) (R : SmoothForm I M A 2) : SmoothForm I M ℝ 4 :=
  (-(1 / (8 * Real.pi ^ 2))) • trForm τ (formWedge R R)

theorem chernCharacterTwoReal_eq_pontryaginClassOne (τ : CyclicTrace A) (R : SmoothForm I M A 2) :
    chernCharacterTwoReal τ R = pontryaginClassOne τ R :=
  rfl

/-! ### 5. `D = 4` Chern-Simons Potential `\mathcal{K}_3` -/

/-- The `3`-form Chern-Simons potential
`\mathcal{K}_3(\omega) = \mathrm{Tr}\big(\omega \wedge d\omega + \frac{2}{3}\omega^{∧ 3}\big)`
in `D = 4` (Section 1, Eq. (1.8), and Table 3 `D = 4`). -/
def csPotential3 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) : SmoothForm I M ℝ 3 :=
  trForm τ (formWedge conn (mextDerivₗ I 1 conn) + ((2 / 3 : ℝ)) • formPow conn 3)

private theorem trForm_dconn_conn_conn (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    trForm τ (formWedge (formWedge (mextDerivₗ I 1 conn) conn) conn) =
      trForm τ (formWedge (mextDerivₗ I 1 conn) (formWedge conn conn)) := by
  rw [← formWedge_assoc, trForm_castForm, castForm_rfl]

private theorem trForm_conn_dconn_conn (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    trForm τ (formWedge (formWedge conn (mextDerivₗ I 1 conn)) conn) =
      -trForm τ (formWedge (mextDerivₗ I 1 conn) (formWedge conn conn)) := by
  rw [trForm_wedge_cycle τ conn (mextDerivₗ I 1 conn) conn]
  have hodd3 : (-1 : ℝ) ^ (1 * (2 + 1)) = -1 := Odd.neg_one_pow ⟨1, by ring⟩
  rw [hodd3, neg_one_smul, ← formWedge_assoc, trForm_castForm]

private theorem trForm_conn_conn_dconn (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    trForm τ (formWedge (formWedge conn conn) (mextDerivₗ I 1 conn)) =
      trForm τ (formWedge (mextDerivₗ I 1 conn) (formWedge conn conn)) := by
  rw [trForm_wedge_comm τ (formWedge conn conn) (mextDerivₗ I 1 conn)]
  have heven4 : (-1 : ℝ) ^ ((1 + 1) * 2) = 1 := Even.neg_one_pow ⟨2, by ring⟩
  rw [heven4, one_smul, castForm_rfl]

private theorem trForm_mextDerivₗ_oneForm_cube (τ : CyclicTrace A)
    (conn : SmoothForm I M A 1) :
    trForm τ (mextDerivₗ I (1 * 3) (formPow conn 3)) =
      (3 : ℝ) • trForm τ (formWedge (mextDerivₗ I 1 conn) (formWedge conn conn)) := by
  have hpow2 : formPow conn 2 = formWedge conn conn := by
    rw [formPow_two, castForm_rfl]
  have hpow3 : formPow conn 3 = formWedge (formWedge conn conn) conn := by
    change formPow conn (2 + 1) = _
    rw [formPow_succ, hpow2]
  have hdeg3 : mextDerivₗ I (1 * 3) (formPow conn 3) =
      castForm (show ((1 + 1) + 1) + 1 = 1 * 3 + 1 by omega)
        (mextDerivₗ I ((1 + 1) + 1) (formWedge (formWedge conn conn) conn)) := by
    rw [hpow3, ← mextDerivₗ_castForm (show (1 + 1) + 1 = 1 * 3 by omega)]
    congr 1
  have hleib2 : mextDerivₗ I (1 + 1) (formWedge conn conn) =
      castForm (show (1 + 1) + 1 = (1 + 1) + 1 by omega) (formWedge (mextDerivₗ I 1 conn) conn) +
        (-1 : ℝ) ^ (1 : ℕ) •
          castForm (show 1 + (1 + 1) = (1 + 1) + 1 by omega)
            (formWedge conn (mextDerivₗ I 1 conn)) :=
    mextDerivₗ_formWedge conn conn
  rw [hdeg3, mextDerivₗ_formWedge, hleib2]
  have heven2 : (-1 : ℝ) ^ (1 + 1) = 1 := Even.neg_one_pow ⟨1, rfl⟩
  have hodd1 : (-1 : ℝ) ^ (1 : ℕ) = -1 := pow_one (-1 : ℝ)
  rw [heven2, one_smul, hodd1, neg_one_smul]
  rw [formWedge_add_left, formWedge_neg_left, formWedge_castForm_left, formWedge_castForm_left,
    castForm_add, castForm_add, castForm_neg, castForm_castForm, castForm_castForm,
    castForm_castForm,
    trForm_add, trForm_castForm, trForm_castForm, trForm_add, trForm_neg, trForm_castForm,
    trForm_castForm]
  rw [trForm_dconn_conn_conn, trForm_conn_dconn_conn, trForm_conn_conn_dconn,
    castForm_neg, neg_neg]
  rw [castForm_add, castForm_castForm, ← two_smul ℝ _]
  have h3 : ∀ ψ : SmoothForm I M ℝ 4, (2 : ℝ) • ψ + ψ = (3 : ℝ) • ψ := fun ψ ↦ by
    calc
      (2 : ℝ) • ψ + ψ = (2 : ℝ) • ψ + (1 : ℝ) • ψ := by rw [one_smul]
      _ = ((2 : ℝ) + 1) • ψ := (add_smul 2 1 ψ).symm
      _ = (3 : ℝ) • ψ := by norm_num
  exact h3 _

/-- **Transgression theorem in `D = 4`** (Table 3 `D = 4` and Section 1, Eq. (1.7)–(1.8)):
`d \mathcal{K}_3(\omega) = \mathcal{P}_4(\omega) = \mathrm{Tr}(R \wedge R)`. -/
theorem mextDerivₗ_csPotential3 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    mextDerivₗ I 3 (csPotential3 τ conn) = pontryaginDensity τ conn 2 := by
  rw [csPotential3, mextDerivₗ_trForm, map_add, map_smul]
  have hw2 : mextDerivₗ I 3 (formWedge conn (mextDerivₗ I 1 conn)) =
      castForm (show (1 + 1) + 2 = 3 + 1 by omega)
        (formWedge (mextDerivₗ I 1 conn) (mextDerivₗ I 1 conn)) := by
    change mextDerivₗ I (1 + 2) (formWedge conn (mextDerivₗ I 1 conn)) = _
    rw [mextDerivₗ_formWedge, mextDerivₗ_twice, formWedge_zero_right (A := A), castForm_zero,
      smul_zero, add_zero]
  rw [hw2]
  have hcast1 :
      castForm (show (1 + 1) + 2 = 3 + 1 by omega)
        (formWedge (mextDerivₗ I 1 conn) (mextDerivₗ I 1 conn)) =
      formWedge (mextDerivₗ I 1 conn) (mextDerivₗ I 1 conn) := by
    ext x v
    rw [castForm_apply]
    congr 1
  rw [hcast1, trForm_add, trForm_smul, trForm_mextDerivₗ_oneForm_cube, smul_smul]
  have htwo : (2 / 3 : ℝ) * 3 = 2 := by norm_num
  rw [htwo]
  have hR2 :
      formPow (curvatureForm conn) 2 = formWedge (curvatureForm conn) (curvatureForm conn) := by
    rw [formPow_two, castForm_rfl]
  rw [pontryaginDensity_def, hR2, curvatureForm_def, formWedge_add_left,
    formWedge_add_right, formWedge_add_right, trForm_add, trForm_add, trForm_add]
  have hsymm : trForm τ (formWedge (formWedge conn conn) (mextDerivₗ I 1 conn)) =
      trForm τ (formWedge (mextDerivₗ I 1 conn) (formWedge conn conn)) := by
    rw [trForm_wedge_comm τ (formWedge conn conn) (mextDerivₗ I 1 conn)]
    have heven4 : (-1 : ℝ) ^ ((1 + 1) * 2) = 1 := Even.neg_one_pow ⟨2, by ring⟩
    rw [heven4, one_smul, castForm_rfl]
  have hvanish : trForm τ (formWedge (formWedge conn conn) (formWedge conn conn)) = 0 := by
    have hpow2 : formPow conn 2 = formWedge conn conn := by
      rw [formPow_two, castForm_rfl]
    have h4 : formWedge (formWedge conn conn) (formWedge conn conn) =
        castForm (show 1 * (2 * 2) = (1 + 1) + (1 + 1) by omega) (formPow conn (2 * 2)) := by
      have h4_eq : formPow conn (2 * 2) =
          formWedge (formWedge (formWedge conn conn) conn) conn := by
        change formPow conn (3 + 1) = _
        rw [formPow_succ]
        change formWedge (formPow conn (2 + 1)) conn = _
        rw [formPow_succ, hpow2]
      rw [h4_eq, formWedge_assoc]
    rw [h4, trForm_castForm, trForm_formPow_oneForm_even_eq_zero τ conn (by omega), castForm_zero]
  rw [hsymm, hvanish, add_zero, two_smul]
  exact (add_assoc _ _ _).symm

/-- Exact relation between the real second Chern character and `csPotential3`
(clarifying Section 1, Eq. (1.7)–(1.8)):
`\mathrm{ch}_{2,\mathbb{R}}(\omega) = -\frac{1}{8\pi^2} d \mathcal{K}_3(\omega)`. -/
theorem chernCharacterTwoReal_eq_csPotential3 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    chernCharacterTwoReal τ (curvatureForm conn) =
      (-(1 / (8 * Real.pi ^ 2))) • mextDerivₗ I 3 (csPotential3 τ conn) := by
  have hR2 :
      formPow (curvatureForm conn) 2 = formWedge (curvatureForm conn) (curvatureForm conn) := by
    rw [formPow_two, castForm_rfl]
  rw [mextDerivₗ_csPotential3, pontryaginDensity_def, hR2, chernCharacterTwoReal]

end Curvature

end Papers.arxiv_2505_07461

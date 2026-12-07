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

public import Papers.arxiv_2505_07461.CharacteristicClasses
public import Papers.arxiv_2505_07461.Transgression

/-!
# Explicit Higher-Dimensional Chern-Simons Potentials and Sector Identities

This module formalizes the explicit Chern-Simons potentials `\mathcal{K}_5`, `\mathcal{K}_7`,
`\mathcal{K}_9`, and `\mathcal{K}_{11}` in even dimensions `D = 6, 8, 10, 12`, relates each
potential explicitly to the binary-word transgression form `\mathcal{K}_{2n-1}` (showing exact
agreement in `D = 6, 8` and explicit exact-form differences in `D = 10, 12`), proves the
corresponding transgression theorems `\mathrm{d}\mathcal{K}_{2n-1} = \mathcal{P}_{2n}` under
standard Lean axioms, establishes the `D = 12`, `\{\bar{4}, 2\}` matrix identity and four-term
total-derivative redundancy relation, and completes the sector-by-sector `D = 8` derivation
including the expansion of `\mathcal{P}_8` and matrix-index cyclic equivalence.

## Main declarations

* `Papers.arxiv_2505_07461.csPotential5`, `Papers.arxiv_2505_07461.csPotential7`,
  `Papers.arxiv_2505_07461.csPotential9`, and `Papers.arxiv_2505_07461.csPotential11`:
  explicit Chern-Simons `(D - 1)`-form potentials in dimensions `D = 6, 8, 10, 12`.
* `Papers.arxiv_2505_07461.csPotential5_eq_csTransgressionForm`,
  `Papers.arxiv_2505_07461.csPotential7_eq_csTransgressionForm`,
  `Papers.arxiv_2505_07461.csPotential9_eq_csTransgressionForm_add_exact`, and
  `Papers.arxiv_2505_07461.csPotential11_eq_csTransgressionForm_add_exact`: exact comparison
  between the explicit potentials and `csTransgressionForm`, exhibiting the exact-form gauge
  differences in `D = 10` and `D = 12`.
* `Papers.arxiv_2505_07461.mextDerivₗ_csPotential5`,
  `Papers.arxiv_2505_07461.mextDerivₗ_csPotential7`,
  `Papers.arxiv_2505_07461.mextDerivₗ_csPotential9`, and
  `Papers.arxiv_2505_07461.mextDerivₗ_csPotential11`: transgression identities
  `\mathrm{d}\mathcal{K}_{D-1} = \mathcal{P}_D` for `D = 6, 8, 10, 12`.
* `Papers.arxiv_2505_07461.d12_sector_4_2_deriv_rel` and
  `Papers.arxiv_2505_07461.d12_sector_4_2_row1`: four-term total-derivative redundancy relation
  and first-row matrix identity in the `D = 12`, `\{\bar{4}, 2\}` sector.
* `Papers.arxiv_2505_07461.appB_P8_expansion`, `Papers.arxiv_2505_07461.appB_sector_4_0`,
  `Papers.arxiv_2505_07461.appB_sector_3_1`, `Papers.arxiv_2505_07461.appB_sector_2_2`,
  `Papers.arxiv_2505_07461.appB_sector_1_3`,
  `Papers.arxiv_2505_07461.appB_index_shift_entrywise`, and
  `Papers.arxiv_2505_07461.appB_index_equivalence`: complete `D = 8` sector-by-sector
  calculation, expansion of `\mathcal{P}_8`, and Lorentz/matrix-index cyclic shift equivalence.

## Source correspondence

* Section 3 (`\label{eq:D12_ex}`, Table 3 `\label{tab:summary}`):
  `D = 12`, `\{\bar{4}, 2\}` matrix equation and total-derivative redundancy relation, and
  explicit Chern-Simons potentials for `D = 6, 8, 10, 12`.
* Section 4 (lines 719–720): Chern-Simons potentials in dimension `D` are defined up to addition
  of an exact `(D - 1)`-form, realized explicitly for `D = 10` and `D = 12`.
* Appendix A:
  illustrative `D = 8` expansion of `\mathcal{P}_8`, index-restored cyclic shifts in
  `P^{\{\bar{3}, 1\}}`, and sector-by-sector integration-by-parts identities.

## Formalization Notes

None.
-/

public section

noncomputable section

open TauCeti
open scoped ContDiff Manifold Matrix.Norms.Frobenius

namespace Papers.arxiv_2505_07461

/-! ### 1. Explicit Chern-Simons Potentials in Dimensions 6, 8, 10, and 12 -/

section ExplicitPotentials

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Explicit `5`-form Chern-Simons potential `\mathcal{K}_5(\omega)` for the `6`-dimensional
Pontryagin density `\mathcal{P}_6(\omega)`. -/
def csPotential5 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) : SmoothForm I M ℝ 5 :=
  let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  trForm τ (formWedge conn
    (formPow dω 2 +
      (3 / 2 : ℝ) • formWedge dω (formPow conn 2) +
      (3 / 5 : ℝ) • formPow conn 4))

/-- Explicit formula for `csPotential5`. -/
theorem csPotential5_def (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    csPotential5 τ conn =
      let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
      trForm τ (formWedge conn
        (formPow dω 2 +
          (3 / 2 : ℝ) • formWedge dω (formPow conn 2) +
          (3 / 5 : ℝ) • formPow conn 4)) := by
  rfl

/-- Explicit `7`-form Chern-Simons potential `\mathcal{K}_7(\omega)` for the `8`-dimensional
Pontryagin density `\mathcal{P}_8(\omega)`. -/
def csPotential7 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) : SmoothForm I M ℝ 7 :=
  let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  trForm τ (formWedge conn
    (formPow dω 3 +
      (8 / 5 : ℝ) • formWedge (formPow dω 2) (formPow conn 2) +
      (4 / 5 : ℝ) • formWedge (formWedge dω (formPow conn 2)) dω +
      (2 : ℝ) • formWedge dω (formPow conn 4) +
      (4 / 7 : ℝ) • formPow conn 6))

/-- Explicit formula for `csPotential7`. -/
theorem csPotential7_def (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    csPotential7 τ conn =
      let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
      trForm τ (formWedge conn
        (formPow dω 3 +
          (8 / 5 : ℝ) • formWedge (formPow dω 2) (formPow conn 2) +
          (4 / 5 : ℝ) • formWedge (formWedge dω (formPow conn 2)) dω +
          (2 : ℝ) • formWedge dω (formPow conn 4) +
          (4 / 7 : ℝ) • formPow conn 6)) := by
  rfl

/-- Explicit `9`-form Chern-Simons potential `\mathcal{K}_9(\omega)` for the `10`-dimensional
Pontryagin density `\mathcal{P}_{10}(\omega)`. -/
def csPotential9 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) : SmoothForm I M ℝ 9 :=
  let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  trForm τ (formWedge conn
    (formPow dω 4 +
      (5 / 3 : ℝ) • formWedge (formPow dω 3) (formPow conn 2) +
      (5 / 3 : ℝ) • formWedge (formWedge (formPow dω 2) (formPow conn 2)) dω +
      (15 / 7 : ℝ) • formWedge (formPow dω 2) (formPow conn 4) +
      (5 / 7 : ℝ) • formWedge (formWedge dω (formPow conn 4)) dω +
      (10 / 7 : ℝ) • formWedge (formWedge (formWedge dω (formPow conn 2)) dω) (formPow conn 2) +
      (5 / 2 : ℝ) • formWedge dω (formPow conn 6) +
      (5 / 9 : ℝ) • formPow conn 8))

/-- Explicit formula for `csPotential9`. -/
theorem csPotential9_def (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    csPotential9 τ conn =
      let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
      trForm τ (formWedge conn
        (formPow dω 4 +
          (5 / 3 : ℝ) • formWedge (formPow dω 3) (formPow conn 2) +
          (5 / 3 : ℝ) • formWedge (formWedge (formPow dω 2) (formPow conn 2)) dω +
          (15 / 7 : ℝ) • formWedge (formPow dω 2) (formPow conn 4) +
          (5 / 7 : ℝ) • formWedge (formWedge dω (formPow conn 4)) dω +
          (10 / 7 : ℝ) •
            formWedge (formWedge (formWedge dω (formPow conn 2)) dω) (formPow conn 2) +
          (5 / 2 : ℝ) • formWedge dω (formPow conn 6) +
          (5 / 9 : ℝ) • formPow conn 8)) := by
  rfl

/-- Explicit `11`-form Chern-Simons potential `\mathcal{K}_{11}(\omega)` for the `12`-dimensional
Pontryagin density `\mathcal{P}_{12}(\omega)`. -/
def csPotential11 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) : SmoothForm I M ℝ 11 :=
  let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  trForm τ (formWedge conn
    (formPow dω 5 +
      (12 / 7 : ℝ) • formWedge (formPow dω 4) (formPow conn 2) +
      (12 / 7 : ℝ) • formWedge (formWedge (formPow dω 3) (formPow conn 2)) dω +
      (6 / 7 : ℝ) • formWedge (formWedge (formPow dω 2) (formPow conn 2)) (formPow dω 2) +
      (9 / 4 : ℝ) • formWedge (formPow dω 3) (formPow conn 4) +
      (9 / 4 : ℝ) • formWedge (formWedge (formPow dω 2) (formPow conn 4)) dω -
      (3 / 4 : ℝ) • formWedge (formWedge dω (formPow conn 4)) (formPow dω 2) +
      (3 : ℝ) • formWedge (formWedge (formWedge (formPow dω 2) (formPow conn 2)) dω)
        (formPow conn 2) +
      (3 / 4 : ℝ) • formWedge
        (formWedge (formWedge (formWedge dω (formPow conn 2)) dω) (formPow conn 2)) dω +
      (8 / 3 : ℝ) • formWedge (formPow dω 2) (formPow conn 6) +
      (2 / 3 : ℝ) • formWedge (formWedge dω (formPow conn 6)) dω +
      (2 : ℝ) • formWedge (formWedge (formWedge dω (formPow conn 5)) dω) conn +
      (4 / 3 : ℝ) • formWedge (formWedge (formWedge dω (formPow conn 3)) dω) (formPow conn 3) +
      (3 : ℝ) • formWedge dω (formPow conn 8) +
      (6 / 11 : ℝ) • formPow conn 10))

/-- Explicit formula for `csPotential11`. -/
theorem csPotential11_def (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    csPotential11 τ conn =
      let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
      trForm τ (formWedge conn
        (formPow dω 5 +
          (12 / 7 : ℝ) • formWedge (formPow dω 4) (formPow conn 2) +
          (12 / 7 : ℝ) • formWedge (formWedge (formPow dω 3) (formPow conn 2)) dω +
          (6 / 7 : ℝ) • formWedge (formWedge (formPow dω 2) (formPow conn 2)) (formPow dω 2) +
          (9 / 4 : ℝ) • formWedge (formPow dω 3) (formPow conn 4) +
          (9 / 4 : ℝ) • formWedge (formWedge (formPow dω 2) (formPow conn 4)) dω -
          (3 / 4 : ℝ) • formWedge (formWedge dω (formPow conn 4)) (formPow dω 2) +
          (3 : ℝ) • formWedge (formWedge (formWedge (formPow dω 2) (formPow conn 2)) dω)
            (formPow conn 2) +
          (3 / 4 : ℝ) • formWedge
            (formWedge (formWedge (formWedge dω (formPow conn 2)) dω) (formPow conn 2)) dω +
          (8 / 3 : ℝ) • formWedge (formPow dω 2) (formPow conn 6) +
          (2 / 3 : ℝ) • formWedge (formWedge dω (formPow conn 6)) dω +
          (2 : ℝ) • formWedge (formWedge (formWedge dω (formPow conn 5)) dω) conn +
          (4 / 3 : ℝ) •
            formWedge (formWedge (formWedge dω (formPow conn 3)) dω) (formPow conn 3) +
          (3 : ℝ) • formWedge dω (formPow conn 8) +
          (6 / 11 : ℝ) • formPow conn 10)) := by
  rfl

/-! ### 2. Normalization, Exact Differences, and Transgression Theorems -/

@[irreducible]
private def wAtom {a b : ℕ} (α : SmoothForm I M A a) (β : SmoothForm I M A b) :
    SmoothForm I M A (a + b) :=
  formWedge α β

local infixl:70 " ⋆ " => wAtom

@[irreducible]
private def tAtom (τ : CyclicTrace A) {k : ℕ} (α : SmoothForm I M A k) :
    SmoothForm I M ℝ k :=
  trForm τ α

private theorem formWedge_eq_wAtom {a b : ℕ} (α : SmoothForm I M A a) (β : SmoothForm I M A b) :
    formWedge α β = α ⋆ β := by
  unfold wAtom; rfl

private theorem trForm_eq_tAtom (τ : CyclicTrace A) {k : ℕ} (α : SmoothForm I M A k) :
    trForm τ α = tAtom τ α := by
  unfold tAtom; rfl

private theorem wAtom_right_one {a b : ℕ} (α : SmoothForm I M A a)
    (β : SmoothForm I M A b) (γ : SmoothForm I M A 1) :
    α ⋆ (β ⋆ γ) = α ⋆ β ⋆ γ := by
  unfold wAtom; rw [← formWedge_assoc, castForm_rfl]

private theorem wAtom_right_two {a b : ℕ} (α : SmoothForm I M A a)
    (β : SmoothForm I M A b) (γ : SmoothForm I M A 2) :
    α ⋆ (β ⋆ γ) = α ⋆ β ⋆ γ := by
  unfold wAtom; rw [← formWedge_assoc, castForm_rfl]

private theorem wAtom_constOneForm_right {a : ℕ} (α : SmoothForm I M A a) :
    α ⋆ (constOneForm : SmoothForm I M A 0) = α := by
  unfold wAtom; exact formWedge_constOneForm_right α

private theorem csLetterForm_false_two (conn : SmoothForm I M A 1) :
    csLetterForm conn false = (mextDerivₗ I 1 conn : SmoothForm I M A 2) :=
  csLetterForm_false conn

private theorem csWordForm_push_wAtom {m : ℕ} (conn : SmoothForm I M A 1)
    (w : Vector Bool m) (b : Bool) :
    csWordForm conn (w.push b) =
      castForm (by omega) (csWordForm conn w ⋆ csLetterForm conn b) := by
  rw [csWordForm_push, formWedge_eq_wAtom]

private theorem csLetterForm_true_wAtom (conn : SmoothForm I M A 1) :
    csLetterForm conn true = conn ⋆ conn := by
  rw [csLetterForm_true, formWedge_eq_wAtom]

private theorem formPow_succ_wAtom {k : ℕ} (α : SmoothForm I M A k) (m : ℕ) :
    formPow α (m + 1) = formPow α m ⋆ α := by
  rw [formPow_succ, formWedge_eq_wAtom]

private theorem wAtom_constOneForm_left {a : ℕ} (α : SmoothForm I M A a) :
    castForm (zero_add a) ((constOneForm : SmoothForm I M A 0) ⋆ α) = α := by
  unfold wAtom; exact formWedge_constOneForm_left α

private theorem wAtom_formPow_zero_1 (conn : SmoothForm I M A 1) :
    formPow conn 0 ⋆ conn = conn := by
  rw [formPow_zero]
  exact (castForm_rfl _).symm.trans (wAtom_constOneForm_left conn)

private theorem wAtom_formPow_zero_2 (α : SmoothForm I M A 2) :
    formPow α 0 ⋆ α = α := by
  rw [formPow_zero]
  exact (castForm_rfl _).symm.trans (wAtom_constOneForm_left α)

private theorem wAtom_add_right {a b : ℕ} (α : SmoothForm I M A a) (β₁ β₂ : SmoothForm I M A b) :
    α ⋆ (β₁ + β₂) = α ⋆ β₁ + α ⋆ β₂ := by
  unfold wAtom; exact formWedge_add_right α β₁ β₂

private theorem wAtom_sub_right {a b : ℕ} (α : SmoothForm I M A a) (β₁ β₂ : SmoothForm I M A b) :
    α ⋆ (β₁ - β₂) = α ⋆ β₁ - α ⋆ β₂ := by
  unfold wAtom; exact formWedge_sub_right α β₁ β₂

private theorem wAtom_add_left {a b : ℕ} (α₁ α₂ : SmoothForm I M A a) (β : SmoothForm I M A b) :
    (α₁ + α₂) ⋆ β = α₁ ⋆ β + α₂ ⋆ β := by
  unfold wAtom; exact formWedge_add_left α₁ α₂ β

private theorem wAtom_sub_left {a b : ℕ} (α₁ α₂ : SmoothForm I M A a) (β : SmoothForm I M A b) :
    (α₁ - α₂) ⋆ β = α₁ ⋆ β - α₂ ⋆ β := by
  unfold wAtom; exact formWedge_sub_left α₁ α₂ β

private theorem wAtom_smul_right {a b : ℕ} (c : ℝ) (α : SmoothForm I M A a)
    (β : SmoothForm I M A b) :
    α ⋆ (c • β) = c • (α ⋆ β) := by
  unfold wAtom; exact formWedge_smul_right c α β

private theorem tAtom_add (τ : CyclicTrace A) {k : ℕ} (α β : SmoothForm I M A k) :
    tAtom τ (α + β) = tAtom τ α + tAtom τ β := by
  unfold tAtom; exact trForm_add τ α β

private theorem tAtom_sub (τ : CyclicTrace A) {k : ℕ} (α β : SmoothForm I M A k) :
    tAtom τ (α - β) = tAtom τ α - tAtom τ β := by
  unfold tAtom; exact trForm_sub τ α β

private theorem tAtom_smul (τ : CyclicTrace A) {k : ℕ} (c : ℝ) (α : SmoothForm I M A k) :
    tAtom τ (c • α) = c • tAtom τ α := by
  unfold tAtom; exact trForm_smul τ c α

private theorem allBoolWords_zero_sum {M₀ : Type*} [AddCommMonoid M₀]
    (f : Vector Bool 0 → M₀) :
    ((allBoolWords 0).map f).sum = f #v[] := by
  simp [allBoolWords_zero]

private theorem allBoolWords_succ_sum {M₀ : Type*} [AddCommMonoid M₀] (m : ℕ)
    (f : Vector Bool (m + 1) → M₀) :
    ((allBoolWords (m + 1)).map f).sum =
      ((allBoolWords m).map fun w ↦ f (w.push false) + f (w.push true)).sum := by
  rw [allBoolWords_succ]
  induction allBoolWords m with
  | nil => simp
  | cons w ws ih => simp [ih, add_assoc]

private theorem wAtom_assoc {a b c : ℕ} (α : SmoothForm I M A a)
    (β : SmoothForm I M A b) (γ : SmoothForm I M A c) :
    (α ⋆ β) ⋆ γ = castForm (Nat.add_assoc a b c).symm (α ⋆ (β ⋆ γ)) := by
  unfold wAtom; rw [← formWedge_assoc, castForm_castForm, castForm_rfl]

private theorem tAtom_castForm {k l : ℕ} (h : k = l) (τ : CyclicTrace A)
    (α : SmoothForm I M A k) :
    tAtom τ (castForm h α) = castForm h (tAtom τ α) := by
  subst h; rfl

private theorem tAtom_rot_even {a b : ℕ} (hb : Even b) (τ : CyclicTrace A)
    (α : SmoothForm I M A a) (β : SmoothForm I M A b) :
    tAtom τ (α ⋆ β) = castForm (Nat.add_comm b a) (tAtom τ (β ⋆ α)) := by
  unfold tAtom wAtom; rw [trForm_wedge_comm, (hb.mul_left a).neg_one_pow, one_smul]

private theorem tAtom_rot_conn {a : ℕ} (τ : CyclicTrace A)
    (α : SmoothForm I M A a) (conn : SmoothForm I M A 1)
    (hdeg : 1 + a = a + 1 := by omega) (hpar : Even (a * 1) := by decide) :
    tAtom τ (α ⋆ conn) = castForm hdeg (tAtom τ (conn ⋆ α)) := by
  unfold tAtom wAtom; rw [trForm_wedge_comm, hpar.neg_one_pow, one_smul]

private theorem tAtom_rot_conn_odd {a : ℕ} (τ : CyclicTrace A)
    (α : SmoothForm I M A a) (conn : SmoothForm I M A 1)
    (hdeg : 1 + a = a + 1 := by omega) (hpar : Odd (a * 1) := by decide) :
    tAtom τ (α ⋆ conn) = -castForm hdeg (tAtom τ (conn ⋆ α)) := by
  unfold tAtom wAtom; rw [trForm_wedge_comm, hpar.neg_one_pow, neg_smul, one_smul]

private theorem tAtom_rot_dconn {a : ℕ} (τ : CyclicTrace A)
    (α : SmoothForm I M A a) (dω : SmoothForm I M A 2) :
    tAtom τ (α ⋆ dω) = castForm (by omega) (tAtom τ (dω ⋆ α)) :=
  tAtom_rot_even ⟨1, rfl⟩ τ α dω

private theorem tAtom_rot_conn2 {a : ℕ} (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (α : SmoothForm I M A a) :
    tAtom τ (α ⋆ conn ⋆ conn) = castForm (by omega) (tAtom τ (conn ⋆ conn ⋆ α)) := by
  rw [← wAtom_right_one]; exact tAtom_rot_even ⟨1, rfl⟩ τ α (conn ⋆ conn)

private theorem tAtom_rot_conn4 {a : ℕ} (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (α : SmoothForm I M A a) :
    tAtom τ (α ⋆ conn ⋆ conn ⋆ conn ⋆ conn) =
      castForm (by omega) (tAtom τ (conn ⋆ conn ⋆ conn ⋆ conn ⋆ α)) := by
  have h1 : α ⋆ conn ⋆ conn ⋆ conn ⋆ conn =
      castForm (by omega) (α ⋆ (conn ⋆ conn ⋆ conn ⋆ conn)) := by
    rw [← wAtom_right_one, wAtom_assoc, wAtom_assoc, castForm_castForm]
    simp only [wAtom_right_one]
  rw [h1, tAtom_castForm, tAtom_rot_even ⟨2, rfl⟩ τ α _, castForm_castForm]

private theorem tAtom_rot_dconn2 {a : ℕ} (τ : CyclicTrace A) (dω : SmoothForm I M A 2)
    (α : SmoothForm I M A a) :
    tAtom τ (α ⋆ dω ⋆ dω) = castForm (by omega) (tAtom τ (dω ⋆ dω ⋆ α)) := by
  rw [← wAtom_right_two]; exact tAtom_rot_even ⟨2, rfl⟩ τ α (dω ⋆ dω)

private theorem tAtom_rot_dconn3 {a : ℕ} (τ : CyclicTrace A) (dω : SmoothForm I M A 2)
    (α : SmoothForm I M A a) :
    tAtom τ (α ⋆ dω ⋆ dω ⋆ dω) = castForm (by omega) (tAtom τ (dω ⋆ dω ⋆ dω ⋆ α)) := by
  have h1 : α ⋆ dω ⋆ dω ⋆ dω = castForm (by omega) (α ⋆ (dω ⋆ dω ⋆ dω)) := by
    rw [← wAtom_right_two, wAtom_assoc]; simp only [wAtom_right_two]
  rw [h1, tAtom_castForm, tAtom_rot_even ⟨3, rfl⟩ τ α _, castForm_castForm]

private theorem mextDerivₗ_formPow_dconn_two (dω : SmoothForm I M A 2)
    (hdω : mextDerivₗ I 2 dω = 0) :
    ∀ m : ℕ, mextDerivₗ I (2 * m) (formPow dω m) = 0
  | 0 => mextDerivₗ_constOneForm
  | m + 1 => by
    change mextDerivₗ I (2 * m + 2) (formWedge (formPow dω m) dω) = 0
    rw [mextDerivₗ_formWedge_even_left ⟨m, by ring⟩, mextDerivₗ_formPow_dconn_two dω hdω m,
      hdω, formWedge_zero_left, formWedge_zero_right, castForm_zero, add_zero]

private theorem expand_csTransgressionForm (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (m : ℕ) :
    csTransgressionForm τ conn (m + 1) =
      castForm (show 1 + 2 * m = 2 * (m + 1) - 1 by omega)
        ((allBoolWords m).map fun w ↦
          (((m + 1 : ℕ) : ℝ) / (((m + 1) + countTrue w : ℕ) : ℝ)) •
            tAtom τ (conn ⋆ csWordForm conn w)).sum := by
  rw [csTransgressionForm_succ_def]
  simp only [formWedge_eq_wAtom, trForm_eq_tAtom]

private theorem csPotential5_lhs_expand (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    csPotential5 τ conn =
      tAtom τ (conn ⋆ dω ⋆ dω) + (3 / 2 : ℝ) • tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn) +
        (3 / 5 : ℝ) • tAtom τ (conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
  rw [csPotential5_def]; dsimp only
  simp only [formWedge_eq_wAtom, trForm_eq_tAtom, formPow_succ_wAtom, wAtom_formPow_zero_1,
    wAtom_formPow_zero_2, wAtom_add_right, wAtom_smul_right, tAtom_add, tAtom_smul,
    wAtom_right_one, wAtom_right_two]

/-- In dimension `D = 6`, the explicit Chern-Simons potential `csPotential5` coincides identically
with `csTransgressionForm τ conn 3`. -/
theorem csPotential5_eq_csTransgressionForm (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    csPotential5 τ conn = csTransgressionForm τ conn 3 := by
  rw [csPotential5_lhs_expand, expand_csTransgressionForm]
  simp only [allBoolWords_succ_sum, allBoolWords_zero_sum, countTrue_push, countTrue_empty,
    ↓reduceIte, csWordForm_push_wAtom, csLetterForm_false_two, csLetterForm_true_wAtom,
    csWordForm_empty, wAtom_constOneForm_right, castForm_rfl, wAtom_right_one, wAtom_right_two]
  set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  have h10 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ dω) = tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn) := by
    symm; rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_two]
  rw [h10]; clear_value dω; norm_num; module

private theorem csPotential7_lhs_expand (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    csPotential7 τ conn =
      tAtom τ (conn ⋆ dω ⋆ dω ⋆ dω) +
        (8 / 5 : ℝ) • tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn) +
        (4 / 5 : ℝ) • tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω) +
        (2 : ℝ) • tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) +
        (4 / 7 : ℝ) • tAtom τ (conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
  rw [csPotential7_def]; dsimp only
  simp only [formWedge_eq_wAtom, trForm_eq_tAtom, formPow_succ_wAtom, wAtom_formPow_zero_1,
    wAtom_formPow_zero_2, wAtom_add_right, wAtom_smul_right, tAtom_add, tAtom_smul,
    wAtom_right_one, wAtom_right_two]

/-- In dimension `D = 8`, the explicit Chern-Simons potential `csPotential7` coincides identically
with `csTransgressionForm τ conn 4`. -/
theorem csPotential7_eq_csTransgressionForm (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    csPotential7 τ conn = csTransgressionForm τ conn 4 := by
  rw [csPotential7_lhs_expand, expand_csTransgressionForm]
  simp only [allBoolWords_succ_sum, allBoolWords_zero_sum, countTrue_push, countTrue_empty,
    ↓reduceIte, csWordForm_push_wAtom, csLetterForm_false_two, csLetterForm_true_wAtom,
    csWordForm_empty, wAtom_constOneForm_right, castForm_rfl, wAtom_right_one, wAtom_right_two]
  set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  have h100 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ dω ⋆ dω) =
      tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn) := by
    symm; rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_two]
  have h101 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn) =
      tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    symm; rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h110 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω) =
      tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one]
    rw [tAtom_rot_conn τ _ conn, castForm_rfl]; simp only [wAtom_right_one]
  rw [h100, h101, h110]; clear_value dω; norm_num; module

private theorem mextDerivₗ_tr_dconnSq_connFour (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    mextDerivₗ I 8 (trForm τ (formWedge (formPow dω 2) (formPow conn 4))) =
      tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω) -
        tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ dω) := by
  dsimp only
  change mextDerivₗ I (2 * 2 + 1 * 4)
    (trForm τ (formWedge (formPow (mextDerivₗ I 1 conn : SmoothForm I M A 2) 2)
      (formPow conn 4))) = _
  rw [d_tr_wedge, mextDerivₗ_formPow_dconn_two _ (mextDerivₗ_twice conn) 2, formWedge_zero_left,
    trForm_zero, castForm_zero, zero_add, (by decide : Even (2 * 2)).neg_one_pow, one_smul,
    mextDerivₗ_formPow_conn_four conn]
  set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  simp only [formWedge_eq_wAtom, trForm_eq_tAtom, castForm_rfl, formPow_succ_wAtom,
    wAtom_formPow_zero_1, wAtom_formPow_zero_2, wAtom_add_right, wAtom_sub_right, tAtom_add,
    tAtom_sub, wAtom_right_one, wAtom_right_two]
  have hcanc : tAtom τ (dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ dω) =
      tAtom τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h2 : tAtom τ (dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn) =
      tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ dω) := by
    symm; rw [tAtom_rot_dconn2 τ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h3 : tAtom τ (dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn) =
      tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω) := by
    rw [tAtom_rot_conn τ _ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  rw [hcanc, h2, h3]; abel

private theorem csPotential9_lhs_expand (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    csPotential9 τ conn =
      tAtom τ (conn ⋆ dω ⋆ dω ⋆ dω ⋆ dω) +
        (5 / 3 : ℝ) • tAtom τ (conn ⋆ dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn) +
        (5 / 3 : ℝ) • tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω) +
        (15 / 7 : ℝ) • tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) +
        (5 / 7 : ℝ) • tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω) +
        (10 / 7 : ℝ) • tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn) +
        (5 / 2 : ℝ) • tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) +
        (5 / 9 : ℝ) • tAtom τ (conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
  rw [csPotential9_def]; dsimp only
  simp only [formWedge_eq_wAtom, trForm_eq_tAtom, formPow_succ_wAtom, wAtom_formPow_zero_1,
    wAtom_formPow_zero_2, wAtom_add_right, wAtom_smul_right, tAtom_add, tAtom_smul,
    wAtom_right_one, wAtom_right_two]

/-- In dimension `D = 10`, `csPotential9` differs from `csTransgressionForm τ conn 5` by the
explicit exact `9`-form `(5 / 6) d \mathrm{Tr}((d\omega)^2 \wedge \omega^4)`. -/
theorem csPotential9_eq_csTransgressionForm_add_exact (τ : CyclicTrace A)
    (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    csPotential9 τ conn =
      csTransgressionForm τ conn 5 +
        (5 / 6 : ℝ) • mextDerivₗ I 8 (trForm τ (formWedge (formPow dω 2) (formPow conn 4))) := by
  dsimp only
  rw [csPotential9_lhs_expand, expand_csTransgressionForm, mextDerivₗ_tr_dconnSq_connFour]
  simp only [allBoolWords_succ_sum, allBoolWords_zero_sum, countTrue_push, countTrue_empty,
    ↓reduceIte, csWordForm_push_wAtom, csLetterForm_false_two, csLetterForm_true_wAtom,
    csWordForm_empty, wAtom_constOneForm_right, castForm_rfl, wAtom_right_one, wAtom_right_two]
  set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  have h1000 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ dω ⋆ dω ⋆ dω) =
      tAtom τ (conn ⋆ dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn) := by
    symm; rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_two]
  have h1001 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn) =
      tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    symm; rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h1010 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω) =
      tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn) := by
    symm; rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h1100 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ dω) =
      tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_dconn2 τ dω, castForm_rfl]; simp only [wAtom_right_one]
    rw [tAtom_rot_conn τ _ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h1011 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) =
      tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    symm; rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h1101 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn) =
      tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    symm; rw [tAtom_rot_conn4 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h1110 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω) =
      tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one]
    rw [tAtom_rot_conn τ _ conn, castForm_rfl]; simp only [wAtom_right_one]
  rw [h1000, h1001, h1010, h1100, h1011, h1101, h1110]; clear_value dω; norm_num; module

private theorem mextDerivₗ_tr_dconnCube_connFour (τ : CyclicTrace A)
    (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    mextDerivₗ I 10 (trForm τ (formWedge (formPow dω 3) (formPow conn 4))) =
      tAtom τ (conn ⋆ dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω) -
        tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ dω ⋆ dω) := by
  dsimp only
  change mextDerivₗ I (2 * 3 + 1 * 4)
    (trForm τ (formWedge (formPow (mextDerivₗ I 1 conn : SmoothForm I M A 2) 3)
      (formPow conn 4))) = _
  rw [d_tr_wedge, mextDerivₗ_formPow_dconn_two _ (mextDerivₗ_twice conn) 3, formWedge_zero_left,
    trForm_zero, castForm_zero, zero_add, (by decide : Even (2 * 3)).neg_one_pow, one_smul,
    mextDerivₗ_formPow_conn_four conn]
  set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  simp only [formWedge_eq_wAtom, trForm_eq_tAtom, castForm_rfl, formPow_succ_wAtom,
    wAtom_formPow_zero_1, wAtom_formPow_zero_2, wAtom_add_right, wAtom_sub_right, tAtom_add,
    tAtom_sub, wAtom_right_one, wAtom_right_two]
  have hcanc : tAtom τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ dω) =
      tAtom τ (dω ⋆ dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h2 : tAtom τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn) =
      tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ dω ⋆ dω) := by
    symm; rw [tAtom_rot_dconn3 τ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h3 : tAtom τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn) =
      tAtom τ (conn ⋆ dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω) := by
    rw [tAtom_rot_conn τ _ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  rw [hcanc, h2, h3]; abel

private theorem mextDerivₗ_tr_dconnSq_connSix_tAtom (τ : CyclicTrace A)
    (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    mextDerivₗ I 10 (trForm τ (formWedge (formPow dω 2) (formPow conn 6))) =
      tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω) -
        tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ dω) +
        tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn) -
        tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn) := by
  dsimp only
  change mextDerivₗ I (2 * 2 + 1 * 6)
    (trForm τ (formWedge (formPow (mextDerivₗ I 1 conn : SmoothForm I M A 2) 2)
      (formPow conn 6))) = _
  rw [d_tr_wedge, mextDerivₗ_formPow_dconn_two _ (mextDerivₗ_twice conn) 2, formWedge_zero_left,
    trForm_zero, castForm_zero, zero_add, (by decide : Even (2 * 2)).neg_one_pow, one_smul,
    mextDerivₗ_formPow_conn_six conn]
  set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  simp only [formWedge_eq_wAtom, trForm_eq_tAtom, castForm_rfl, formPow_succ_wAtom,
    wAtom_formPow_zero_1, wAtom_formPow_zero_2, wAtom_add_right, wAtom_sub_right, tAtom_add,
    tAtom_sub, wAtom_right_one, wAtom_right_two]
  have hcanc : tAtom τ (dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω) =
      tAtom τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h2 : tAtom τ (dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) =
      tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ dω) := by
    symm; rw [tAtom_rot_dconn2 τ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h3 : tAtom τ (dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn) =
      tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_conn τ _ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h4 : tAtom τ (dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn) =
      tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
    rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
    rw [tAtom_rot_conn τ _ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h5 : tAtom τ (dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn) =
      tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω) := by
    rw [tAtom_rot_conn τ _ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  rw [hcanc, h2, h3, h4, h5]; abel

private theorem csTransgressionForm_six_eq_tAtom (τ : CyclicTrace A)
    (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    csTransgressionForm τ conn 6 =
      tAtom τ (conn ⋆ dω ⋆ dω ⋆ dω ⋆ dω ⋆ dω) +
      (12 / 7 : ℝ) • tAtom τ (conn ⋆ dω ⋆ dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn) +
      (6 / 7 : ℝ) • tAtom τ (conn ⋆ dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω) +
      (6 / 7 : ℝ) • tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ dω) +
      (6 / 7 : ℝ) • tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ dω ⋆ dω) +
      (9 / 4 : ℝ) • tAtom τ (conn ⋆ dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) +
      (3 / 4 : ℝ) • tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω) +
      (3 / 4 : ℝ) • tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ dω) +
      (3 / 2 : ℝ) • tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn) +
      (3 / 4 : ℝ) • tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω) +
      (3 / 2 : ℝ) • tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn) +
      (8 / 3 : ℝ) • tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) +
      (2 / 3 : ℝ) • tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω) +
      (2 : ℝ) • tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn) +
      (4 / 3 : ℝ) • tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn) +
      (3 : ℝ) • tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) +
      (6 / 11 : ℝ) •
        tAtom τ (conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
  dsimp only; rw [expand_csTransgressionForm]
  simp only [allBoolWords_succ_sum, allBoolWords_zero_sum, countTrue_push, countTrue_empty,
    ↓reduceIte, csWordForm_push_wAtom, csLetterForm_false_two, csLetterForm_true_wAtom,
    csWordForm_empty, wAtom_constOneForm_right, castForm_rfl, wAtom_right_one, wAtom_right_two]
  set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  have h10000 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ dω ⋆ dω ⋆ dω ⋆ dω) =
      tAtom τ (conn ⋆ dω ⋆ dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn) := by
    symm; rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_two]
  have h10001 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn) =
      tAtom τ (conn ⋆ dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    symm; rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h11000 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ dω ⋆ dω) =
      tAtom τ (conn ⋆ dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_dconn3 τ dω, castForm_rfl]; simp only [wAtom_right_one]
    rw [tAtom_rot_conn τ _ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h10010 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω) =
      tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn) := by
    symm; rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h10100 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ dω) =
      tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn) := by
    symm; rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h10011 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) =
      tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    symm; rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h11001 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn) =
      tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    symm; rw [tAtom_rot_conn4 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h11100 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ dω) =
      tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_dconn2 τ dω, castForm_rfl]; simp only [wAtom_right_one]
    rw [tAtom_rot_conn τ _ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h11010 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω) =
      tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn) := by
    rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
    rw [tAtom_rot_conn τ _ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h10101 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn) =
      tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn) := by
    rw [tAtom_rot_conn2 τ conn, castForm_rfl]
    simpa only [wAtom_right_one, wAtom_right_two] using h11010
  have h01011 : tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) =
      tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn) := by
    rw [tAtom_rot_conn2 τ conn, castForm_rfl]
    simpa only [wAtom_right_one, wAtom_right_two] using h10101
  have h10110 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω) =
      tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
    rw [tAtom_rot_conn τ _ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h01101 : tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn) =
      tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_conn2 τ conn, castForm_rfl]
    simpa only [wAtom_right_one, wAtom_right_two] using h10110
  have h10111 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) =
      tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    symm; rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h11011 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) =
      tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    symm; rw [tAtom_rot_conn4 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h11101 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn) =
      tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    rw [← h11011]; symm; rw [tAtom_rot_conn2 τ conn, castForm_rfl]
    simp only [wAtom_right_one, wAtom_right_two]
  have h11110 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω) =
      tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one]
    rw [tAtom_rot_conn τ _ conn, castForm_rfl]; simp only [wAtom_right_one]
  rw [h10000, h10001, h11000, h10010, h10100, h10011, h11001, h11100,
    h11010, h10101, h01011, h10110, h01101, h10111, h11011, h11101, h11110]
  clear_value dω; norm_num; module

/-- In dimension `D = 12`, `csPotential11` differs from `csTransgressionForm τ conn 6` by the
explicit exact `11`-form
`(6 / 7) d \mathrm{Tr}((d\omega)^3 \wedge \omega^4) +
  (3 / 2) d \mathrm{Tr}((d\omega)^2 \wedge \omega^6)`. -/
theorem csPotential11_eq_csTransgressionForm_add_exact (τ : CyclicTrace A)
    (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    csPotential11 τ conn =
      csTransgressionForm τ conn 6 +
        (6 / 7 : ℝ) • mextDerivₗ I 10 (trForm τ (formWedge (formPow dω 3) (formPow conn 4))) +
        (3 / 2 : ℝ) • mextDerivₗ I 10 (trForm τ (formWedge (formPow dω 2) (formPow conn 6))) := by
  dsimp only
  rw [csPotential11_def, csTransgressionForm_six_eq_tAtom, mextDerivₗ_tr_dconnCube_connFour,
    mextDerivₗ_tr_dconnSq_connSix_tAtom]
  dsimp only
  set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  simp only [formWedge_eq_wAtom, trForm_eq_tAtom, formPow_succ_wAtom, wAtom_formPow_zero_1,
    wAtom_formPow_zero_2, wAtom_add_right, wAtom_sub_right, wAtom_smul_right, tAtom_add, tAtom_sub,
    tAtom_smul, wAtom_right_one, wAtom_right_two]
  clear_value dω; norm_num; module

/-- Transgression theorem in dimension `D = 6`: the exterior derivative of `csPotential5` equals
the `6`-dimensional Pontryagin density `\mathcal{P}_6(\omega)`. -/
theorem mextDerivₗ_csPotential5 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    mextDerivₗ I 5 (csPotential5 τ conn) = pontryaginDensity τ conn 3 := by
  rw [csPotential5_eq_csTransgressionForm]
  exact (mextDerivₗ_csTransgressionForm τ conn (n := 3) (by omega)).trans (castForm_rfl _)

/-- Transgression theorem in dimension `D = 8`: the exterior derivative of `csPotential7` equals
the `8`-dimensional Pontryagin density `\mathcal{P}_8(\omega)`. -/
theorem mextDerivₗ_csPotential7 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    mextDerivₗ I 7 (csPotential7 τ conn) = pontryaginDensity τ conn 4 := by
  rw [csPotential7_eq_csTransgressionForm]
  exact (mextDerivₗ_csTransgressionForm τ conn (n := 4) (by omega)).trans (castForm_rfl _)

/-- Transgression theorem in dimension `D = 10`: the exterior derivative of `csPotential9` equals
the `10`-dimensional Pontryagin density `\mathcal{P}_{10}(\omega)`. -/
theorem mextDerivₗ_csPotential9 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    mextDerivₗ I 9 (csPotential9 τ conn) = pontryaginDensity τ conn 5 := by
  rw [csPotential9_eq_csTransgressionForm_add_exact, map_add, map_smul, mextDerivₗ_twice,
    smul_zero, add_zero]
  exact (mextDerivₗ_csTransgressionForm τ conn (n := 5) (by omega)).trans (castForm_rfl _)

/-- Transgression theorem in dimension `D = 12`: the exterior derivative of `csPotential11` equals
the `12`-dimensional Pontryagin density `\mathcal{P}_{12}(\omega)`. -/
theorem mextDerivₗ_csPotential11 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    mextDerivₗ I 11 (csPotential11 τ conn) = pontryaginDensity τ conn 6 := by
  rw [csPotential11_eq_csTransgressionForm_add_exact, map_add, map_add, map_smul, map_smul,
    mextDerivₗ_twice, mextDerivₗ_twice, smul_zero, smul_zero, add_zero, add_zero]
  exact (mextDerivₗ_csTransgressionForm τ conn (n := 6) (by omega)).trans (castForm_rfl _)

/-! ### 3. Twelve-Dimensional `\{\bar{4}, 2\}` Sector Redundancy and Matrix Identity -/

/-- Four-term total-derivative redundancy relation in the `12`-dimensional `\{\bar{4}, 2\}` sector:
`-d[\omega \wedge (d\omega)^2 \wedge \omega^4 \wedge d\omega] +
  d[\omega \wedge d\omega \wedge \omega^4 \wedge (d\omega)^2] -
  d[\omega \wedge (d\omega)^2 \wedge \omega^2 \wedge d\omega \wedge \omega^2] +
  d[\omega \wedge d\omega \wedge \omega^2 \wedge (d\omega)^2 \wedge \omega^2] = 0`. -/
theorem d12_sector_4_2_deriv_rel (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn;
    -mextDerivₗ I 11
        (trForm τ (formWedge conn (formWedge (formWedge (formPow dω 2) (formPow conn 4)) dω))) +
      mextDerivₗ I 11
        (trForm τ (formWedge conn (formWedge (formWedge dω (formPow conn 4)) (formPow dω 2)))) -
      mextDerivₗ I 11
        (trForm τ
          (formWedge conn
            (formWedge (formWedge (formWedge (formPow dω 2) (formPow conn 2)) dω)
              (formPow conn 2)))) +
      mextDerivₗ I 11
        (trForm τ
          (formWedge conn
            (formWedge (formWedge (formWedge dω (formPow conn 2)) (formPow dω 2))
              (formPow conn 2)))) = 0 := by
  dsimp only
  set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  have hm := mextDerivₗ_tr_dconnSq_connSix_tAtom τ conn
  dsimp only at hm
  have hm' :
      mextDerivₗ I 10 (trForm τ (formWedge (formPow dω 2) (formPow conn 6))) =
        tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω) -
          tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ dω) +
          tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn) -
          tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn) := hm
  have hdiff :
      trForm τ (formWedge conn (formWedge (formWedge (formPow dω 2) (formPow conn 4)) dω)) -
        trForm τ (formWedge conn (formWedge (formWedge dω (formPow conn 4)) (formPow dω 2))) +
        trForm τ (formWedge conn (formWedge
          (formWedge (formWedge (formPow dω 2) (formPow conn 2)) dω) (formPow conn 2))) -
        trForm τ (formWedge conn (formWedge
          (formWedge (formWedge dω (formPow conn 2)) (formPow dω 2)) (formPow conn 2))) =
      mextDerivₗ I 10 (trForm τ (formWedge (formPow dω 2) (formPow conn 6))) := by
    rw [hm']
    simp only [formWedge_eq_wAtom, trForm_eq_tAtom, formPow_succ_wAtom, wAtom_formPow_zero_1,
      wAtom_formPow_zero_2, wAtom_right_one, wAtom_right_two]
  have h0 := congrArg (-mextDerivₗ I 11 ·) hdiff
  rw [mextDerivₗ_twice, neg_zero, map_sub, map_add, map_sub] at h0
  clear_value dω
  rw [← h0]
  abel

private theorem d12_hr2 (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (dω : SmoothForm I M A 2) :
    tAtom τ (conn ⋆ dω ⋆ dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn) =
      -tAtom τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn) := by
  rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  rw [tAtom_rot_conn_odd τ _ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  rw [tAtom_rot_dconn3 τ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]

private theorem d12_hr4 (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (dω : SmoothForm I M A 2) :
    tAtom τ (conn ⋆ dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ dω) =
      -tAtom τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn) := by
  rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  rw [tAtom_rot_conn_odd τ _ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  rw [tAtom_rot_dconn3 τ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]

private theorem d12_hr6 (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (dω : SmoothForm I M A 2) :
    tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω) =
      -tAtom τ (dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn) := by
  rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  rw [tAtom_rot_conn_odd τ _ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  rw [tAtom_rot_dconn2 τ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]

private theorem d12_hr7 (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (dω : SmoothForm I M A 2) :
    tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ dω) =
      -tAtom τ (dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ dω ⋆ conn) := by
  have h := tAtom_rot_conn_odd τ (dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ dω) conn
  rw [castForm_rfl] at h; simp only [wAtom_right_one, wAtom_right_two] at h
  rw [h, neg_neg]

private theorem d12_hr8 (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (dω : SmoothForm I M A 2) :
    tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ dω) =
      tAtom τ (dω ⋆ dω ⋆ conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn) := by
  rw [tAtom_rot_dconn2 τ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]

private theorem d12_hr11 (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (dω : SmoothForm I M A 2) :
    tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ dω ⋆ dω) =
      tAtom τ (dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn) := by
  rw [tAtom_rot_dconn2 τ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]

private theorem d12_du1 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    mextDerivₗ I 11 (trForm τ (formWedge conn (formWedge (formPow dω 3) (formPow conn 4)))) =
      (2 : ℝ) • tAtom τ (dω ⋆ dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) +
      tAtom τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn) -
      tAtom τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn) -
      tAtom τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn) := by
  dsimp only; change mextDerivₗ I (1 + (2 * 3 + 1 * 4)) _ = _
  rw [d_tr_wedge, (by decide : Odd 1).neg_one_pow, neg_smul, one_smul,
    mextDerivₗ_formWedge_even_left ⟨3, by ring⟩,
    mextDerivₗ_formPow_dconn_two _ (mextDerivₗ_twice conn) 3, formWedge_zero_left, castForm_zero,
    zero_add, mextDerivₗ_formPow_conn_four conn]
  set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  simp only [formWedge_eq_wAtom, trForm_eq_tAtom, castForm_rfl, formPow_succ_wAtom,
    wAtom_formPow_zero_1, wAtom_formPow_zero_2, wAtom_add_right, wAtom_sub_right, tAtom_add,
    tAtom_sub, wAtom_right_one, wAtom_right_two]
  have hr1 : tAtom τ (conn ⋆ dω ⋆ dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn) =
      -tAtom τ (dω ⋆ dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_conn_odd τ _ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
    rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
    rw [tAtom_rot_dconn3 τ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
    rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have hr3 : tAtom τ (conn ⋆ dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn) =
      -tAtom τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn) := by
    have h := tAtom_rot_conn_odd τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn) conn
    rw [castForm_rfl] at h; simp only [wAtom_right_one, wAtom_right_two] at h
    rw [h, neg_neg]
  rw [hr1, d12_hr2 τ conn dω, hr3, d12_hr4 τ conn dω]; clear_value dω; module

private theorem d12_du2 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    mextDerivₗ I 11
        (trForm τ (formWedge conn (formWedge (formWedge (formPow dω 2) (formPow conn 4)) dω))) =
      tAtom τ (dω ⋆ dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) +
      tAtom τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn) +
      tAtom τ (dω ⋆ dω ⋆ conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn) -
      tAtom τ (dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn) +
      tAtom τ (dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ dω ⋆ conn) := by
  dsimp only; change mextDerivₗ I (1 + ((2 * 2 + 1 * 4) + 2)) _ = _
  rw [d_tr_wedge, (by decide : Odd 1).neg_one_pow, neg_smul, one_smul,
    mextDerivₗ_formWedge_even_left ⟨4, by ring⟩, mextDerivₗ_twice conn, formWedge_zero_right,
    castForm_zero, add_zero, mextDerivₗ_formWedge_even_left ⟨2, by ring⟩,
    mextDerivₗ_formPow_dconn_two _ (mextDerivₗ_twice conn) 2, formWedge_zero_left, castForm_zero,
    zero_add, mextDerivₗ_formPow_conn_four conn]
  set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  simp only [formWedge_eq_wAtom, trForm_eq_tAtom, castForm_rfl, formPow_succ_wAtom,
    wAtom_formPow_zero_1, wAtom_formPow_zero_2, wAtom_add_left, wAtom_add_right, wAtom_sub_left,
    wAtom_sub_right, tAtom_add, tAtom_sub, wAtom_right_one, wAtom_right_two]
  have hr5 : tAtom τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω) =
      tAtom τ (dω ⋆ dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  rw [hr5, d12_hr4 τ conn dω, d12_hr6 τ conn dω, d12_hr7 τ conn dω, d12_hr8 τ conn dω]; abel

private theorem d12_du3 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    mextDerivₗ I 11
        (trForm τ (formWedge conn (formWedge (formWedge dω (formPow conn 4)) (formPow dω 2)))) =
      tAtom τ (dω ⋆ dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) +
      tAtom τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn) -
      tAtom τ (dω ⋆ dω ⋆ conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn) -
      tAtom τ (dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn) +
      tAtom τ (dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn) := by
  dsimp only; change mextDerivₗ I (1 + ((2 + 1 * 4) + 2 * 2)) _ = _
  rw [d_tr_wedge, (by decide : Odd 1).neg_one_pow, neg_smul, one_smul,
    mextDerivₗ_formWedge_even_left ⟨3, by ring⟩,
    mextDerivₗ_formPow_dconn_two _ (mextDerivₗ_twice conn) 2, formWedge_zero_right, castForm_zero,
    add_zero, mextDerivₗ_formWedge_even_left ⟨1, by ring⟩, mextDerivₗ_twice conn,
    formWedge_zero_left, castForm_zero, zero_add, mextDerivₗ_formPow_conn_four conn]
  set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  simp only [formWedge_eq_wAtom, trForm_eq_tAtom, castForm_rfl, formPow_succ_wAtom,
    wAtom_formPow_zero_1, wAtom_formPow_zero_2, wAtom_add_left, wAtom_add_right, wAtom_sub_left,
    wAtom_sub_right, tAtom_add, tAtom_sub, wAtom_right_one, wAtom_right_two]
  have hr9 : tAtom τ (dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ dω) =
      tAtom τ (dω ⋆ dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_dconn2 τ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have hr10 : tAtom τ (conn ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ dω) =
      tAtom τ (dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_dconn2 τ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have hr12 : tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ dω ⋆ dω) =
      tAtom τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_dconn3 τ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  rw [hr9, d12_hr8 τ conn dω, hr10, d12_hr11 τ conn dω, hr12]; abel

private theorem d12_du4 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    mextDerivₗ I 11
        (trForm τ (formWedge conn
          (formWedge (formWedge (formWedge (formPow dω 2) (formPow conn 2)) dω)
            (formPow conn 2)))) =
      tAtom τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn) +
      tAtom τ (dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn) +
      tAtom τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn) -
      tAtom τ (dω ⋆ dω ⋆ conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn) -
      tAtom τ (dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ dω ⋆ conn) := by
  dsimp only; change mextDerivₗ I (1 + (((2 * 2 + 1 * 2) + 2) + 1 * 2)) _ = _
  rw [d_tr_wedge, (by decide : Odd 1).neg_one_pow, neg_smul, one_smul,
    mextDerivₗ_formWedge_even_left ⟨4, by ring⟩, mextDerivₗ_formWedge_even_left ⟨3, by ring⟩,
    mextDerivₗ_twice conn, formWedge_zero_right, castForm_zero, add_zero,
    mextDerivₗ_formWedge_even_left ⟨2, by ring⟩,
    mextDerivₗ_formPow_dconn_two _ (mextDerivₗ_twice conn) 2, formWedge_zero_left, castForm_zero,
    zero_add, mextDerivₗ_formPow_conn_two conn]
  set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  simp only [formWedge_eq_wAtom, trForm_eq_tAtom, castForm_rfl, formPow_succ_wAtom,
    wAtom_formPow_zero_1, wAtom_formPow_zero_2, wAtom_add_right, wAtom_sub_left, wAtom_sub_right,
    tAtom_add, tAtom_sub, wAtom_right_one, wAtom_right_two]
  have hr13 : tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn) =
      -tAtom τ (dω ⋆ dω ⋆ conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
    rw [tAtom_rot_dconn2 τ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
    rw [tAtom_rot_conn_odd τ _ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
    rw [tAtom_rot_dconn2 τ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have hr14 : tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ dω ⋆ conn) =
      -tAtom τ (dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_conn_odd τ _ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
    rw [tAtom_rot_dconn2 τ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  rw [d12_hr2 τ conn dω, hr13, hr14, d12_hr7 τ conn dω]; abel

private theorem d12_du5_mid_aux (conn : SmoothForm I M A 1) (dω : SmoothForm I M A 2)
    (hdω : mextDerivₗ I 2 dω = 0)
    (hc2 : mextDerivₗ I (1 * 2) (formPow conn 2) =
      castForm (by omega) (formWedge dω conn) - castForm (by omega) (formWedge conn dω)) :
    mextDerivₗ I (((2 + 1 * 2) + 2) + 1 * 2)
        (formWedge (formWedge (formWedge dω (formPow conn 2)) dω) (formPow conn 2)) =
      castForm (by omega)
        ((formWedge (formWedge (formWedge dω (formWedge dω conn)) dω) (formPow conn 2) -
          formWedge (formWedge (formWedge dω (formWedge conn dω)) dω) (formPow conn 2)) +
        (formWedge (formWedge (formWedge dω (formPow conn 2)) dω) (formWedge dω conn) -
          formWedge (formWedge (formWedge dω (formPow conn 2)) dω) (formWedge conn dω))) := by
  have hL : mextDerivₗ I (2 * 3)
      (formWedge (formWedge dω (formPow conn 2)) dω) =
      castForm (by omega)
        (formWedge (formWedge dω (formWedge dω conn)) dω -
          formWedge (formWedge dω (formWedge conn dω)) dω) := by
    change mextDerivₗ I ((2 + 1 * 2) + 2) (formWedge (formWedge dω (formPow conn 2)) dω) = _
    rw [mextDerivₗ_formWedge_even_left ⟨2, by ring⟩, hdω, formWedge_zero_right,
      castForm_zero, add_zero, mextDerivₗ_formWedge_even_left ⟨1, by ring⟩, hdω,
      formWedge_zero_left, castForm_zero, zero_add, hc2]
    simp only [formWedge_castForm_left, formWedge_castForm_right, castForm_castForm, castForm_sub,
      formWedge_sub_left, formWedge_sub_right]
  rw [mextDerivₗ_formWedge_even_left ⟨3, by ring⟩, hL, hc2]
  simp only [formWedge_castForm_left, formWedge_castForm_right, castForm_add, castForm_sub,
    castForm_castForm, formWedge_sub_left, formWedge_sub_right]

private theorem d12_du5_mid (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    mextDerivₗ I (((2 + 1 * 2) + 2) + 1 * 2)
        (formWedge (formWedge (formWedge dω (formPow conn 2)) dω) (formPow conn 2)) =
      castForm (by omega)
        ((formWedge (formWedge (formWedge dω (formWedge dω conn)) dω) (formPow conn 2) -
          formWedge (formWedge (formWedge dω (formWedge conn dω)) dω) (formPow conn 2)) +
        (formWedge (formWedge (formWedge dω (formPow conn 2)) dω) (formWedge dω conn) -
          formWedge (formWedge (formWedge dω (formPow conn 2)) dω) (formWedge conn dω))) :=
  d12_du5_mid_aux conn (mextDerivₗ I 1 conn) (mextDerivₗ_twice conn)
    (mextDerivₗ_formPow_conn_two conn)

private theorem d12_du5_inner (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    mextDerivₗ I ((((2 + 1 * 2) + 2) + 1 * 2) + 2)
        (formWedge
          (formWedge (formWedge (formWedge dω (formPow conn 2)) dω) (formPow conn 2)) dω) =
      (formWedge (formWedge (formWedge (formWedge dω (formWedge dω conn)) dω) (formPow conn 2))
          dω -
        formWedge (formWedge (formWedge (formWedge dω (formWedge conn dω)) dω) (formPow conn 2))
          dω) +
      (formWedge (formWedge (formWedge (formWedge dω (formPow conn 2)) dω) (formWedge dω conn))
          dω -
        formWedge (formWedge (formWedge (formWedge dω (formPow conn 2)) dω) (formWedge conn dω))
          dω) := by
  dsimp only
  rw [mextDerivₗ_formWedge_even_left ⟨4, by ring⟩, mextDerivₗ_twice conn, formWedge_zero_right,
    castForm_zero, add_zero, d12_du5_mid, formWedge_castForm_left, castForm_castForm, castForm_rfl]
  simp only [formWedge_add_left, formWedge_sub_left]

private theorem d12_du5 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    mextDerivₗ I 11
        (trForm τ (formWedge conn (formWedge
          (formWedge (formWedge (formWedge dω (formPow conn 2)) dω) (formPow conn 2)) dω))) =
      tAtom τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn) +
      (2 : ℝ) • tAtom τ (dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn) +
      tAtom τ (dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ dω ⋆ conn) +
      tAtom τ (dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn) := by
  dsimp only; change mextDerivₗ I (1 + ((((2 + 1 * 2) + 2) + 1 * 2) + 2)) _ = _
  rw [d_tr_wedge, (by decide : Odd 1).neg_one_pow, neg_smul, one_smul, d12_du5_inner]
  set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  simp only [castForm_rfl, formWedge_eq_wAtom, trForm_eq_tAtom, formPow_succ_wAtom,
    wAtom_formPow_zero_1, wAtom_add_right, wAtom_sub_right, tAtom_add, tAtom_sub, wAtom_right_one,
    wAtom_right_two]
  have hr15 : tAtom τ (dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω) =
      tAtom τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have hr16 : tAtom τ (conn ⋆ dω ⋆ conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω) =
      tAtom τ (dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ dω ⋆ conn) := by
    rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
    rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
    rw [tAtom_rot_dconn2 τ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have hr17 : tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ dω ⋆ conn ⋆ dω) =
      -tAtom τ (dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
    rw [tAtom_rot_conn_odd τ _ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
    rw [tAtom_rot_dconn2 τ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  rw [hr15, d12_hr6 τ conn dω, hr16, hr17, d12_hr11 τ conn dω]; clear_value dω; module

/-- First-row integration-by-parts matrix identity in the `12`-dimensional `\{\bar{4}, 2\}` sector,
expressing `48 \mathrm{Tr}((d\omega)^4 \wedge \omega^4) +
  48 \mathrm{Tr}((d\omega)^3 \wedge \omega^2 \wedge d\omega \wedge \omega^2) +
  24 \mathrm{Tr}((d\omega)^2 \wedge \omega^2 \wedge (d\omega)^2 \wedge \omega^2)` as the exterior
derivative of a linear combination of the five independent `11`-forms. -/
theorem d12_sector_4_2_row1 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    (48 : ℝ) • trForm τ (formWedge (formPow dω 4) (formPow conn 4)) +
      (48 : ℝ) • trForm τ
        (formWedge (formWedge (formWedge (formPow dω 3) (formPow conn 2)) dω) (formPow conn 2)) +
      (24 : ℝ) • trForm τ
        (formWedge (formWedge (formWedge (formPow dω 2) (formPow conn 2)) (formPow dω 2))
          (formPow conn 2)) =
    mextDerivₗ I 11
      ((18 : ℝ) • trForm τ (formWedge conn (formWedge (formPow dω 3) (formPow conn 4))) +
        (18 : ℝ) • trForm τ
          (formWedge conn (formWedge (formWedge (formPow dω 2) (formPow conn 4)) dω)) -
        (6 : ℝ) • trForm τ
          (formWedge conn (formWedge (formWedge dω (formPow conn 4)) (formPow dω 2))) +
        (24 : ℝ) • trForm τ
          (formWedge conn (formWedge
            (formWedge (formWedge (formPow dω 2) (formPow conn 2)) dω) (formPow conn 2))) +
        (6 : ℝ) • trForm τ
          (formWedge conn (formWedge (formWedge
            (formWedge (formWedge dω (formPow conn 2)) dω) (formPow conn 2)) dω))) := by
  dsimp only; simp only [map_add, map_sub, map_smul]
  rw [d12_du1, d12_du2, d12_du3, d12_du4, d12_du5]
  set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  simp only [formWedge_eq_wAtom, trForm_eq_tAtom, formPow_succ_wAtom, wAtom_formPow_zero_1,
    wAtom_formPow_zero_2, wAtom_right_one, wAtom_right_two]
  clear_value dω; norm_num; module

end ExplicitPotentials

/-! ### 4. Eight-Dimensional Sector-by-Sector Derivations and Index Cyclic Equivalence -/

section AppendixAD8

local infixl:70 " ⋆ " => wAtom

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- Integration-by-parts identity in the `8`-dimensional `\{\bar{4}, 0\}` sector:
`\mathrm{Tr}((d\omega)^4) = d\mathrm{Tr}(\omega \wedge (d\omega)^3)`. -/
theorem appB_sector_4_0 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let dω := mextDerivₗ I 1 conn
    trForm τ (formPow dω 4) =
      mextDerivₗ I 7 (trForm τ (formWedge conn (formPow dω 3))) := by
  dsimp only; set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  have hd3 := mextDerivₗ_formPow_dconn_two dω (mextDerivₗ_twice conn) 3
  have hd : mextDerivₗ I (1 + 2 * 3) (trForm τ (formWedge conn (formPow dω 3))) =
      trForm τ (formWedge dω (formPow dω 3)) +
        (-1 : ℝ) ^ 1 • trForm τ (formWedge conn (mextDerivₗ I (2 * 3) (formPow dω 3))) := by
    rw [d_tr_wedge, castForm_rfl, castForm_rfl]
  rw [hd, hd3, formWedge_zero_right, trForm_zero, smul_zero, add_zero]
  simp only [formWedge_eq_wAtom, trForm_eq_tAtom, formPow_succ_wAtom, wAtom_formPow_zero_2,
    wAtom_right_two]

private theorem appB_3_1_A (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    mextDerivₗ I (2 * 2 + 1 * 3) (trForm τ (formWedge (formPow dω 2) (formPow conn 3))) =
      (2 : ℝ) • tAtom τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn) -
        tAtom τ (dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn) := by
  dsimp only; set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  have hd2 := mextDerivₗ_formPow_dconn_two dω (mextDerivₗ_twice conn) 2
  rw [d_tr_wedge, hd2, formWedge_zero_left, trForm_zero, castForm_zero, zero_add,
    (by decide : Even (2 * 2)).neg_one_pow, one_smul, mextDerivₗ_formPow_conn_three conn]
  simp only [formWedge_eq_wAtom, trForm_eq_tAtom, castForm_rfl, formPow_succ_wAtom,
    wAtom_formPow_zero_1, wAtom_formPow_zero_2, wAtom_add_right, wAtom_sub_right, tAtom_add,
    tAtom_sub, wAtom_right_one, wAtom_right_two]
  have ht3 : tAtom τ (dω ⋆ dω ⋆ conn ⋆ conn ⋆ dω) = tAtom τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  rw [ht3, two_smul]; abel

private theorem appB_3_1_B (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    mextDerivₗ I (((2 + 1) + 2) + 1 * 2)
        (trForm τ (formWedge (formWedge (formWedge dω conn) dω) (formPow conn 2))) =
      tAtom τ (dω ⋆ dω ⋆ dω ⋆ conn ⋆ conn) +
        (2 : ℝ) • tAtom τ (dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn) := by
  dsimp only; set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  have hd5 : mextDerivₗ I ((2 + 1) + 2) (formWedge (formWedge dω conn) dω) =
      castForm (by omega) (formWedge (formPow dω 2) dω) := by
    rw [mextDerivₗ_formWedge_odd_left (by decide : Odd (2 + 1)),
      mextDerivₗ_formWedge_even_left (by decide : Even 2), formPow_two]
    simp [dω, mextDerivₗ_twice]
  rw [d_tr_wedge, hd5, formWedge_castForm_left, trForm_castForm, castForm_castForm, castForm_rfl,
    (by decide : Odd ((2 + 1) + 2)).neg_one_pow, neg_smul, one_smul,
    mextDerivₗ_formPow_conn_two conn]
  simp only [formWedge_eq_wAtom, trForm_eq_tAtom, castForm_rfl, formPow_succ_wAtom,
    wAtom_formPow_zero_1, wAtom_formPow_zero_2, wAtom_sub_right, tAtom_sub, wAtom_right_one,
    wAtom_right_two]
  have hb1 : tAtom τ (dω ⋆ conn ⋆ dω ⋆ dω ⋆ conn) =
      -tAtom τ (dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn) := by
    rw [tAtom_rot_conn_odd τ _ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
    rw [tAtom_rot_dconn2 τ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have hb2 : tAtom τ (dω ⋆ conn ⋆ dω ⋆ conn ⋆ dω) =
      tAtom τ (dω ⋆ dω ⋆ conn ⋆ dω ⋆ conn) := by
    rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  rw [hb1, hb2]; clear_value dω; module

/-- Integration-by-parts identity in the `8`-dimensional `\{\bar{3}, 1\}` sector:
`4\,\mathrm{Tr}((d\omega)^3 \wedge \omega^2) =
  d\mathrm{Tr}(\frac{8}{5}(d\omega)^2 \wedge \omega^3 +
  \frac{4}{5} d\omega \wedge \omega \wedge d\omega \wedge \omega^2)`. -/
theorem appB_sector_3_1 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let dω := mextDerivₗ I 1 conn
    (4 : ℝ) • trForm τ (formWedge (formPow dω 3) (formPow conn 2)) =
      mextDerivₗ I 7 (trForm τ
        ((8 / 5 : ℝ) • formWedge (formPow dω 2) (formPow conn 3) +
          (4 / 5 : ℝ) • formWedge (formWedge (formWedge dω conn) dω) (formPow conn 2))) := by
  dsimp only
  rw [trForm_add, trForm_smul, trForm_smul, map_add, map_smul, map_smul]
  change _ = (8 / 5 : ℝ) • mextDerivₗ I (2 * 2 + 1 * 3) _ +
    (4 / 5 : ℝ) • mextDerivₗ I (((2 + 1) + 2) + 1 * 2) _
  rw [appB_3_1_A, appB_3_1_B]
  set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  simp only [formWedge_eq_wAtom, trForm_eq_tAtom, formPow_succ_wAtom, wAtom_formPow_zero_1,
    wAtom_formPow_zero_2, wAtom_right_one]
  clear_value dω; norm_num; module

private theorem appB_sector_2_2_aux (τ : CyclicTrace A) (conn : SmoothForm I M A 1)
    (dω : SmoothForm I M A 2) :
    tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn) =
      -tAtom τ (dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) ∧
    tAtom τ (conn ⋆ dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn) =
      -tAtom τ (dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn) ∧
    tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn) =
      -tAtom τ (dω ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn) ∧
    tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ dω) =
      tAtom τ (dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := tAtom_rot_conn_odd τ (dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn) conn
    rw [castForm_rfl] at h; simp only [wAtom_right_one, wAtom_right_two] at h
    rw [h, neg_neg]
  · have h := tAtom_rot_conn_odd τ (dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn) conn
    rw [castForm_rfl] at h; simp only [wAtom_right_one, wAtom_right_two] at h
    rw [h, neg_neg]
  · rw [tAtom_rot_conn_odd τ _ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
    rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  · rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]

/-- Integration-by-parts identity in the `8`-dimensional `\{\bar{2}, 2\}` sector:
`4\,\mathrm{Tr}((d\omega)^2 \wedge \omega^4) +
  2\,\mathrm{Tr}(d\omega \wedge \omega^2 \wedge d\omega \wedge \omega^2) =
  d\mathrm{Tr}(2\,\omega \wedge d\omega \wedge \omega^4)`. -/
theorem appB_sector_2_2 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let dω := mextDerivₗ I 1 conn
    (4 : ℝ) • trForm τ (formWedge (formPow dω 2) (formPow conn 4)) +
        (2 : ℝ) • trForm τ
          (formWedge (formWedge (formWedge dω (formPow conn 2)) dω) (formPow conn 2)) =
      mextDerivₗ I 7 (trForm τ ((2 : ℝ) • formWedge (formWedge conn dω) (formPow conn 4))) := by
  dsimp only; set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  rw [trForm_smul, map_smul]
  change _ = (2 : ℝ) • mextDerivₗ I ((1 + 2) + 1 * 4)
    (trForm τ (formWedge (formWedge conn dω) (formPow conn 4)))
  rw [d_tr_wedge, mextDerivₗ_formWedge_odd_left (by decide : Odd 1), mextDerivₗ_twice conn,
    formWedge_zero_right, castForm_zero, sub_zero, (by decide : Odd (1 + 2)).neg_one_pow,
    neg_smul, one_smul, mextDerivₗ_formPow_conn_four conn]
  simp only [formWedge_eq_wAtom, trForm_eq_tAtom, castForm_rfl, formPow_succ_wAtom,
    wAtom_formPow_zero_1, wAtom_formPow_zero_2, wAtom_add_right, wAtom_sub_right, tAtom_add,
    tAtom_sub, wAtom_right_one, wAtom_right_two]
  rcases appB_sector_2_2_aux τ conn dω with ⟨ht1, ht2, ht3, ht4⟩
  have hdω : mextDerivₗ I 1 conn = dω := rfl
  rw [ht1, ht2, ht3, ht4, hdω]; clear_value dω; module

/-- Integration-by-parts identity in the `8`-dimensional `\{\bar{1}, 3\}` sector:
`4\,\mathrm{Tr}(d\omega \wedge \omega^6) =
  d\mathrm{Tr}(\frac{4}{7}\,\omega \wedge \omega^6)`. -/
theorem appB_sector_1_3 (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let dω := mextDerivₗ I 1 conn
    (4 : ℝ) • trForm τ (formWedge dω (formPow conn 6)) =
      mextDerivₗ I 7 (trForm τ ((4 / 7 : ℝ) • formWedge conn (formPow conn 6))) := by
  dsimp only; set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  rw [trForm_smul, map_smul]
  change _ = (4 / 7 : ℝ) • mextDerivₗ I (1 + 1 * 6) (trForm τ (formWedge conn (formPow conn 6)))
  rw [d_tr_wedge, (by decide : Odd 1).neg_one_pow, neg_smul, one_smul,
    mextDerivₗ_formPow_conn_six conn]
  simp only [formWedge_eq_wAtom, trForm_eq_tAtom, castForm_rfl, formPow_succ_wAtom,
    wAtom_formPow_zero_1, wAtom_add_right, wAtom_sub_right, tAtom_add, tAtom_sub, wAtom_right_one,
    wAtom_right_two]
  have h6 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω) =
      tAtom τ (dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one]
  have h5 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn) =
      -tAtom τ (dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_conn_odd τ _ conn, castForm_rfl]
    simp only [wAtom_right_one, wAtom_right_two, h6]
  have h4 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn) =
      tAtom τ (dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two, h6]
  have h3 : tAtom τ (conn ⋆ conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn) =
      -tAtom τ (dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two, h5]
  have h2 : tAtom τ (conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) =
      tAtom τ (dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_conn4 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two, h6]
  have h1 : tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) =
      -tAtom τ (dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two, h3]
  have hdω : mextDerivₗ I 1 conn = dω := rfl
  rw [h1, h2, h3, h4, h5, h6, hdω]; clear_value dω; norm_num; module

/-- Explicit expansion of the `8`-dimensional Pontryagin density `\mathcal{P}_8(\omega)` into its
five independent trace monomials across the sectors `\{\bar{4}, 0\}`, `\{\bar{3}, 1\}`,
`\{\bar{2}, 2\}`, and `\{\bar{1}, 3\}`. -/
theorem appB_P8_expansion (τ : CyclicTrace A) (conn : SmoothForm I M A 1) :
    let dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
    pontryaginDensity τ conn 4 =
      trForm τ (formPow dω 4) +
        (4 : ℝ) • trForm τ (formWedge (formPow dω 3) (formPow conn 2)) +
        (4 : ℝ) • trForm τ (formWedge (formPow dω 2) (formPow conn 4)) +
        (2 : ℝ) • trForm τ
          (formWedge (formWedge (formWedge dω (formPow conn 2)) dω) (formPow conn 2)) +
        (4 : ℝ) • trForm τ (formWedge dω (formPow conn 6)) := by
  dsimp only
  have hs0 := appB_sector_4_0 τ conn
  have hs1 := appB_sector_3_1 τ conn
  have hs2 := appB_sector_2_2 τ conn
  have hs3 := appB_sector_1_3 τ conn
  dsimp only at hs0 hs1 hs2 hs3
  have hsum :
      trForm τ (formPow (mextDerivₗ I 1 conn) 4) +
        (4 : ℝ) • trForm τ (formWedge (formPow (mextDerivₗ I 1 conn) 3) (formPow conn 2)) +
        (4 : ℝ) • trForm τ (formWedge (formPow (mextDerivₗ I 1 conn) 2) (formPow conn 4)) +
        (2 : ℝ) • trForm τ
          (formWedge (formWedge (formWedge (mextDerivₗ I 1 conn) (formPow conn 2))
            (mextDerivₗ I 1 conn)) (formPow conn 2)) +
        (4 : ℝ) • trForm τ (formWedge (mextDerivₗ I 1 conn) (formPow conn 6)) =
      mextDerivₗ I 7 (trForm τ (formWedge conn (formPow (mextDerivₗ I 1 conn) 3)) +
        trForm τ ((8 / 5 : ℝ) • formWedge (formPow (mextDerivₗ I 1 conn) 2) (formPow conn 3) +
          (4 / 5 : ℝ) • formWedge (formWedge (formWedge (mextDerivₗ I 1 conn) conn)
            (mextDerivₗ I 1 conn)) (formPow conn 2)) +
        trForm τ ((2 : ℝ) • formWedge (formWedge conn (mextDerivₗ I 1 conn)) (formPow conn 4)) +
        trForm τ ((4 / 7 : ℝ) • formWedge conn (formPow conn 6))) := by
    rw [map_add, map_add, map_add, ← hs0, ← hs1, ← hs2, ← hs3]; abel
  rw [hsum, ← mextDerivₗ_csPotential7 τ conn, csPotential7_def]
  congr 1; dsimp only; set dω : SmoothForm I M A 2 := mextDerivₗ I 1 conn
  simp only [formWedge_eq_wAtom, trForm_eq_tAtom, formPow_succ_wAtom, wAtom_formPow_zero_1,
    wAtom_formPow_zero_2, wAtom_add_right, wAtom_smul_right, tAtom_add, tAtom_smul,
    wAtom_right_one, wAtom_right_two]
  have h1 : tAtom τ (dω ⋆ dω ⋆ conn ⋆ conn ⋆ conn) = tAtom τ (conn ⋆ dω ⋆ dω ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_conn τ _ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h2 : tAtom τ (dω ⋆ conn ⋆ dω ⋆ conn ⋆ conn) = tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ dω) := by
    rw [tAtom_rot_conn2 τ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
    rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
    rw [tAtom_rot_conn τ _ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  have h3 : tAtom τ (conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn ⋆ conn) =
      tAtom τ (conn ⋆ conn ⋆ dω ⋆ conn ⋆ conn ⋆ conn) := by
    rw [tAtom_rot_conn τ _ conn, castForm_rfl]; simp only [wAtom_right_one, wAtom_right_two]
  rw [h1, h2, h3]; clear_value dω; norm_num; module

private theorem smoothWedge_eq_formWedge {k l : ℕ} (φ : SmoothForm I M ℝ k)
    (ψ : SmoothForm I M ℝ l) :
    SmoothForm.wedge φ ψ = formWedge φ ψ := by
  rw [SmoothForm.wedge_def, formWedge_def]

private theorem formWedge_real_comm {k l : ℕ} (φ : SmoothForm I M ℝ k)
    (ψ : SmoothForm I M ℝ l) (hdeg : l + k = k + l := by omega) :
    formWedge φ ψ = (-1 : ℝ) ^ (k * l) • castForm hdeg (formWedge ψ φ) := by
  ext x v
  rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
    castForm_apply, ← smoothWedge_eq_formWedge, ← smoothWedge_eq_formWedge, SmoothForm.wedge_comm]

private theorem wedge_cycle_two_five {a b c d : ℕ}
    (A : SmoothForm I M ℝ 2) (B : SmoothForm I M ℝ a) (C : SmoothForm I M ℝ b)
    (D : SmoothForm I M ℝ c) (F : SmoothForm I M ℝ d) (he : Even (a + (b + (c + d))))
    (hdeg : a + b + c + d + 2 = 2 + a + b + c + d := by omega) :
    SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge A B) C) D) F =
      castForm hdeg (SmoothForm.wedge
        (SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge B C) D) F) A) := by
  simp only [smoothWedge_eq_formWedge]
  rw [wedge_assoc_num, wedge_assoc_num, wedge_assoc_num]
  rw [formWedge_real_comm A (formWedge B (formWedge C (formWedge D F))),
    (he.mul_left 2).neg_one_pow, one_smul]
  conv_rhs =>
    rw [wedge_assoc_num (formWedge B C) D F, formWedge_castForm_left,
      wedge_assoc_num B C (formWedge D F), formWedge_castForm_left]
  simp only [castForm_castForm]

/-- Entrywise cyclic-shift identity in the `8`-dimensional `\{\bar{3}, 1\}` sector for any
matrix-valued connection `1`-form `\omega`: shifting a `2`-form `d\omega` across degrees
`(2, 6)` introduces no Koszul sign (`(-1)^{2 \cdot 6} = +1`). -/
theorem appB_index_shift_entrywise {ι : Type*} [Fintype ι]
    (conn : SmoothForm I M (Matrix ι ι ℝ) 1) (i₁ i₂ i₃ i₄ i₅ : ι) :
    let dω : SmoothForm I M (Matrix ι ι ℝ) 2 := mextDerivₗ I 1 conn
    let w : ι → ι → SmoothForm I M ℝ 1 := fun a b ↦ matrixEntryForm conn a b
    let dw : ι → ι → SmoothForm I M ℝ 2 := fun a b ↦ matrixEntryForm dω a b
    SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge
        (dw i₁ i₂) (dw i₂ i₃)) (dw i₃ i₄)) (w i₄ i₅)) (w i₅ i₁) =
      SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge
        (dw i₂ i₃) (dw i₃ i₄)) (w i₄ i₅)) (w i₅ i₁)) (dw i₁ i₂) ∧
    SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge
        (dw i₂ i₃) (dw i₃ i₄)) (w i₄ i₅)) (w i₅ i₁)) (dw i₁ i₂) =
      SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge
        (dw i₃ i₄) (w i₄ i₅)) (w i₅ i₁)) (dw i₁ i₂)) (dw i₂ i₃) ∧
    SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge
        (dw i₃ i₄) (w i₄ i₅)) (w i₅ i₁)) (dw i₁ i₂)) (dw i₂ i₃) =
      SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge
        (w i₄ i₅) (w i₅ i₁)) (dw i₁ i₂)) (dw i₂ i₃)) (dw i₃ i₄) := by
  dsimp only
  set dω : SmoothForm I M (Matrix ι ι ℝ) 2 := mextDerivₗ I 1 conn
  set w : ι → ι → SmoothForm I M ℝ 1 := fun a b ↦ matrixEntryForm conn a b
  set dw : ι → ι → SmoothForm I M ℝ 2 := fun a b ↦ matrixEntryForm dω a b
  refine ⟨?_, ?_, ?_⟩
  · simpa using wedge_cycle_two_five (dw i₁ i₂) (dw i₂ i₃) (dw i₃ i₄) (w i₄ i₅) (w i₅ i₁)
      (by decide) rfl
  · simpa using wedge_cycle_two_five (dw i₂ i₃) (dw i₃ i₄) (w i₄ i₅) (w i₅ i₁) (dw i₁ i₂)
      (by decide) rfl
  · simpa using wedge_cycle_two_five (dw i₃ i₄) (w i₄ i₅) (w i₅ i₁) (dw i₁ i₂) (dw i₂ i₃)
      (by decide) rfl

private theorem appB_index_equiv_hS {ι : Type*} [Fintype ι] [DecidableEq ι]
    (conn : SmoothForm I M (Matrix ι ι ℝ) 1) :
    let dω : SmoothForm I M (Matrix ι ι ℝ) 2 := mextDerivₗ I 1 conn
    (∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι, ∑ i₅ : ι,
        SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge
          (matrixEntryForm dω i₁ i₂) (matrixEntryForm dω i₂ i₃)) (matrixEntryForm dω i₃ i₄))
            (matrixEntryForm conn i₄ i₅)) (matrixEntryForm conn i₅ i₁)) =
      trForm (matrixCyclicTrace ι) (formWedge (formPow dω 3) (formPow conn 2)) := by
  dsimp only; set dω : SmoothForm I M (Matrix ι ι ℝ) 2 := mextDerivₗ I 1 conn
  simp only [smoothWedge_eq_formWedge]
  rw [trForm_matrix_eq_sum_diag]
  refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
  have hd3 : formPow dω 3 = formWedge (formWedge dω dω) dω := by
    rw [formPow_succ, formPow_two, castForm_rfl]
  have hc2 : formPow conn 2 = formWedge conn conn := by rw [formPow_two, castForm_rfl]
  rw [hd3, hc2]
  simp only [matrixEntryForm_formWedge]
  have hwL : ∀ {a b : ℕ} (s : ι → SmoothForm I M ℝ a) (β : SmoothForm I M ℝ b),
      formWedge (∑ i : ι, s i) β = ∑ i : ι, formWedge (s i) β := fun s β ↦
    map_sum (formWedge.flip β) s Finset.univ
  have hwR : ∀ {a b : ℕ} (α : SmoothForm I M ℝ a) (s : ι → SmoothForm I M ℝ b),
      formWedge α (∑ i : ι, s i) = ∑ i : ι, formWedge α (s i) :=
    fun α s ↦ map_sum (formWedge α) s Finset.univ
  simp_rw [hwL]
  simp_rw [hwR]
  conv_rhs =>
    rw [Finset.sum_comm]
    enter [2, i₃]
    rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i₂ _ ↦ Finset.sum_congr rfl fun i₃ _ ↦
    Finset.sum_congr rfl fun i₄ _ ↦ Finset.sum_congr rfl fun i₅ _ ↦ ?_
  rw [← formWedge_assoc, castForm_rfl]

/-- Cyclic equivalence of all four members of the `8`-dimensional `\{\bar{3}, 1\}` sector
for matrix-valued connections, equating each trace to the `5`-index contraction of
entrywise `1`- and `2`-forms. -/
theorem appB_index_equivalence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (conn : SmoothForm I M (Matrix ι ι ℝ) 1) :
    let dω : SmoothForm I M (Matrix ι ι ℝ) 2 := mextDerivₗ I 1 conn
    let τ := matrixCyclicTrace ι
    let w : ι → ι → SmoothForm I M ℝ 1 := fun a b ↦ matrixEntryForm conn a b
    let dw : ι → ι → SmoothForm I M ℝ 2 := fun a b ↦ matrixEntryForm dω a b
    let S : SmoothForm I M ℝ 8 := ∑ i₁ : ι, ∑ i₂ : ι, ∑ i₃ : ι, ∑ i₄ : ι, ∑ i₅ : ι,
      SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge (SmoothForm.wedge
        (dw i₁ i₂) (dw i₂ i₃)) (dw i₃ i₄)) (w i₄ i₅)) (w i₅ i₁)
    S = trForm τ (formWedge (formPow dω 3) (formPow conn 2)) ∧
    trForm τ (formWedge (formPow dω 3) (formPow conn 2)) =
      trForm τ (formWedge (formWedge (formPow dω 2) (formPow conn 2)) dω) ∧
    trForm τ (formWedge (formWedge (formPow dω 2) (formPow conn 2)) dω) =
      trForm τ (formWedge (formWedge dω (formPow conn 2)) (formPow dω 2)) ∧
    trForm τ (formWedge (formWedge dω (formPow conn 2)) (formPow dω 2)) =
      trForm τ (formWedge (formPow conn 2) (formPow dω 3)) := by
  dsimp only; set dω : SmoothForm I M (Matrix ι ι ℝ) 2 := mextDerivₗ I 1 conn
  set τ := matrixCyclicTrace ι
  have h12 : trForm τ (formWedge (formPow dω 3) (formPow conn 2)) =
      trForm τ (formWedge (formWedge (formPow dω 2) (formPow conn 2)) dω) := by
    simp only [formWedge_eq_wAtom, trForm_eq_tAtom, formPow_succ_wAtom, wAtom_formPow_zero_2,
      wAtom_formPow_zero_1]
    symm; rw [tAtom_rot_dconn τ _ dω, castForm_rfl]; simp only [wAtom_right_two]
  have h23 : trForm τ (formWedge (formWedge (formPow dω 2) (formPow conn 2)) dω) =
      trForm τ (formWedge (formWedge dω (formPow conn 2)) (formPow dω 2)) := by
    simp only [formWedge_eq_wAtom, trForm_eq_tAtom, formPow_succ_wAtom, wAtom_formPow_zero_2,
      wAtom_formPow_zero_1, wAtom_right_one, wAtom_right_two]
    symm; rw [tAtom_rot_dconn τ _ dω, castForm_rfl]
    simp only [wAtom_right_one, wAtom_right_two]
  have h34 : trForm τ (formWedge (formWedge dω (formPow conn 2)) (formPow dω 2)) =
      trForm τ (formWedge (formPow conn 2) (formPow dω 3)) := by
    simp only [formWedge_eq_wAtom, trForm_eq_tAtom, formPow_succ_wAtom, wAtom_formPow_zero_2,
      wAtom_formPow_zero_1, wAtom_right_one, wAtom_right_two]
    symm; rw [tAtom_rot_dconn τ _ dω, castForm_rfl]
    simp only [wAtom_right_one, wAtom_right_two]
  exact ⟨appB_index_equiv_hS conn, h12, h23, h34⟩

end AppendixAD8

end Papers.arxiv_2505_07461

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curt Healey, "On a comprehensive review of
   a proof of Löwner's theorem", arXiv:2510.00121, https://arxiv.org/abs/2510.00121v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Curt Healey,
"On a comprehensive review of a proof of Löwner's theorem",
arXiv:2510.00121 (v2), https://arxiv.org/abs/2510.00121v2.
Original paper copyright (c) 2025 Curt Healey, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Matrix.Order

/-!
# Operator Monotonicity, Operator Convexity, and Divided-Difference Definitions

Core definitions and algebraic APIs for Section 3 ("Operator Monotonicity And Divided Differences")
of Curt Healey's review of Löwner's theorem (`arXiv:2510.00121v2`), providing:

* `OperatorMonotone.firstDividedDiff`, `OperatorMonotone.loewnerTransform`,
  `OperatorMonotone.firstDividedDiffMatrix`, `OperatorMonotone.secondDividedDiff`: first and second
  divided differences, the divided-difference matrix `[Δf(t_i, t_j)]`, and the transformation
  `L_{t₁} f`.
* `OperatorMonotone.IsOperatorMonotoneOrderOn`, `OperatorMonotone.IsOperatorConvexOrderOn`,
  `OperatorMonotone.IsOperatorConcaveOrderOn`: finite-order matrix monotonicity, convexity, and
  concavity on Hermitian `n × n` complex matrices via the continuous functional calculus `cfc`.
* `OperatorMonotone.IsOperatorMonotoneOn`, `OperatorMonotone.IsOperatorConvexOn`,
  `OperatorMonotone.IsOperatorConcaveOn`: operator monotonicity, convexity, and concavity across
  arbitrary unital `C⋆`-algebras.

## Main declarations

* `OperatorMonotone.firstDividedDiff`, `OperatorMonotone.firstDividedDiff_def`,
  `OperatorMonotone.firstDividedDiff_self`, `OperatorMonotone.firstDividedDiff_of_ne`,
  `OperatorMonotone.firstDividedDiff_comm`.
* `OperatorMonotone.loewnerTransform`, `OperatorMonotone.loewnerTransform_def`,
  `OperatorMonotone.loewnerTransform_self`, `OperatorMonotone.loewnerTransform_of_ne`,
  `OperatorMonotone.loewnerTransform_eq_firstDividedDiff`.
* `OperatorMonotone.firstDividedDiffMatrix`, `OperatorMonotone.firstDividedDiffMatrix_def`,
  `OperatorMonotone.firstDividedDiffMatrix_apply`,
  `OperatorMonotone.isSymm_firstDividedDiffMatrix`.
* `OperatorMonotone.secondDividedDiff`, `OperatorMonotone.secondDividedDiff_def`,
  `OperatorMonotone.secondDividedDiff_self`, `OperatorMonotone.secondDividedDiff_of_ne`,
  `OperatorMonotone.secondDividedDiff_eq_right_of_ne`.
* `OperatorMonotone.IsOperatorMonotoneOrderOn`, `OperatorMonotone.IsOperatorConvexOrderOn`,
  `OperatorMonotone.IsOperatorConcaveOrderOn`, `OperatorMonotone.IsOperatorMonotoneOn`,
  `OperatorMonotone.IsOperatorConvexOn`, `OperatorMonotone.IsOperatorConcaveOn`.

## Source correspondence

Read against Section 3 (`loewner_theorem_review.tex`, lines 364–635, `arXiv:2510.00121v2`):
* `\eqref{divided-difference-function-definition}`,
  `\eqref{lowner-transformation-to-divided-difference}`: `OperatorMonotone.loewnerTransform`.
* Finite-order definitions (lines 380–388): `OperatorMonotone.IsOperatorMonotoneOrderOn`,
  `OperatorMonotone.IsOperatorConvexOrderOn`, `OperatorMonotone.IsOperatorConcaveOrderOn`.
* `C⋆`-algebra definitions (lines 572–599): `OperatorMonotone.IsOperatorMonotoneOn`,
  `OperatorMonotone.IsOperatorConvexOn`, `OperatorMonotone.IsOperatorConcaveOn`.
* First and second divided differences (lines 615–635,
  `\eqref{second-divided-difference-equation}`): `OperatorMonotone.firstDividedDiff`,
  `OperatorMonotone.firstDividedDiffMatrix`, `OperatorMonotone.secondDividedDiff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_00121

namespace OperatorMonotone

/-! ### Divided Differences and the Transformation `L_{t₁}` -/

section DividedDifferences

/-- First divided difference `Δf(t₁, t₂)` of `f : ℝ → ℝ`, equal to `(f t₂ - f t₁) / (t₂ - t₁)` for
`t₁ ≠ t₂` and `deriv f t₁` on the diagonal `t₁ = t₂`. -/
noncomputable def firstDividedDiff (f : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  if t₁ = t₂ then deriv f t₁ else (f t₂ - f t₁) / (t₂ - t₁)

/-- Definitional unfolding of `OperatorMonotone.firstDividedDiff`. -/
theorem firstDividedDiff_def (f : ℝ → ℝ) (t₁ t₂ : ℝ) :
    firstDividedDiff f t₁ t₂ = if t₁ = t₂ then deriv f t₁ else (f t₂ - f t₁) / (t₂ - t₁) :=
  rfl

@[simp, grind =]
theorem firstDividedDiff_self (f : ℝ → ℝ) (t : ℝ) :
    firstDividedDiff f t t = deriv f t := by
  simp [firstDividedDiff_def]

/-- Off-diagonal evaluation of `firstDividedDiff f t₁ t₂` when `t₁ ≠ t₂`. -/
theorem firstDividedDiff_of_ne (f : ℝ → ℝ) {t₁ t₂ : ℝ} (hne : t₁ ≠ t₂) :
    firstDividedDiff f t₁ t₂ = (f t₂ - f t₁) / (t₂ - t₁) :=
  ite_eq_right hne

/-- Symmetry of the first divided difference `Δf(t₁, t₂) = Δf(t₂, t₁)`. -/
theorem firstDividedDiff_comm (f : ℝ → ℝ) (t₁ t₂ : ℝ) :
    firstDividedDiff f t₁ t₂ = firstDividedDiff f t₂ t₁ := by
  by_cases h : t₁ = t₂
  · subst h; rfl
  · rw [firstDividedDiff_of_ne f h, firstDividedDiff_of_ne f (Ne.symm h),
      ← neg_div_neg_eq, neg_sub, neg_sub]

/-- The divided-difference transformation `L_{t₁} f` sending `f : ℝ → ℝ` and base point `t₁ : ℝ`
to `t ↦ (f t - f t₁) / (t - t₁)` for `t ≠ t₁` and `deriv f t₁` at `t = t₁`. -/
noncomputable def loewnerTransform (f : ℝ → ℝ) (t₁ t : ℝ) : ℝ :=
  if t = t₁ then deriv f t₁ else (f t - f t₁) / (t - t₁)

/-- Definitional unfolding of `OperatorMonotone.loewnerTransform`. -/
theorem loewnerTransform_def (f : ℝ → ℝ) (t₁ t : ℝ) :
    loewnerTransform f t₁ t = if t = t₁ then deriv f t₁ else (f t - f t₁) / (t - t₁) :=
  rfl

@[simp, grind =]
theorem loewnerTransform_self (f : ℝ → ℝ) (t₁ : ℝ) :
    loewnerTransform f t₁ t₁ = deriv f t₁ := by
  simp [loewnerTransform_def]

/-- Off-diagonal evaluation of `loewnerTransform f t₁ t` when `t ≠ t₁`. -/
theorem loewnerTransform_of_ne (f : ℝ → ℝ) {t₁ t : ℝ} (hne : t ≠ t₁) :
    loewnerTransform f t₁ t = (f t - f t₁) / (t - t₁) :=
  ite_eq_right hne

/-- `loewnerTransform f t₁ t` coincides with `firstDividedDiff f t₁ t`. -/
theorem loewnerTransform_eq_firstDividedDiff (f : ℝ → ℝ) (t₁ t : ℝ) :
    loewnerTransform f t₁ t = firstDividedDiff f t₁ t := by
  by_cases h : t = t₁
  · subst h; simp
  · rw [loewnerTransform_of_ne f h, firstDividedDiff_of_ne f (Ne.symm h)]

/-- The `n × n` real matrix `[Δf(t_i, t_j)]_{i,j}` of first divided differences at nodes
`t : Fin n → ℝ`. -/
noncomputable def firstDividedDiffMatrix (f : ℝ → ℝ) {n : ℕ} (t : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ firstDividedDiff f (t i) (t j)

/-- Definitional unfolding of `OperatorMonotone.firstDividedDiffMatrix`. -/
theorem firstDividedDiffMatrix_def (f : ℝ → ℝ) {n : ℕ} (t : Fin n → ℝ) :
    firstDividedDiffMatrix f t = Matrix.of fun i j ↦ firstDividedDiff f (t i) (t j) :=
  rfl

@[simp, grind =]
theorem firstDividedDiffMatrix_apply (f : ℝ → ℝ) {n : ℕ} (t : Fin n → ℝ) (i j : Fin n) :
    firstDividedDiffMatrix f t i j = firstDividedDiff f (t i) (t j) :=
  rfl

/-- The matrix of first divided differences is symmetric (`Aᵀ = A`). -/
theorem isSymm_firstDividedDiffMatrix (f : ℝ → ℝ) {n : ℕ} (t : Fin n → ℝ) :
    (firstDividedDiffMatrix f t).IsSymm := by
  ext i j
  simp [firstDividedDiff_comm]

/-- Second divided difference `Δ²f(t₁, t₂, t₃)` of `f : ℝ → ℝ`, equal to
`(Δf(t₃, t₁) - Δf(t₂, t₁)) / (t₃ - t₂)` when `t₂ ≠ t₃`, to
`(deriv f t₂ - Δf(t₁, t₂)) / (t₂ - t₁)` when `t₁ ≠ t₂ = t₃`, and to `deriv (deriv f) t₁ / 2`
when `t₁ = t₂ = t₃`. -/
noncomputable def secondDividedDiff (f : ℝ → ℝ) (t₁ t₂ t₃ : ℝ) : ℝ :=
  if t₂ = t₃ then
    if t₁ = t₂ then deriv (deriv f) t₁ / 2
    else (deriv f t₂ - firstDividedDiff f t₁ t₂) / (t₂ - t₁)
  else (firstDividedDiff f t₃ t₁ - firstDividedDiff f t₂ t₁) / (t₃ - t₂)

/-- Definitional unfolding of `OperatorMonotone.secondDividedDiff`. -/
theorem secondDividedDiff_def (f : ℝ → ℝ) (t₁ t₂ t₃ : ℝ) :
    secondDividedDiff f t₁ t₂ t₃ =
      if t₂ = t₃ then
        if t₁ = t₂ then deriv (deriv f) t₁ / 2
        else (deriv f t₂ - firstDividedDiff f t₁ t₂) / (t₂ - t₁)
      else (firstDividedDiff f t₃ t₁ - firstDividedDiff f t₂ t₁) / (t₃ - t₂) :=
  rfl

@[simp, grind =]
theorem secondDividedDiff_self (f : ℝ → ℝ) (t : ℝ) :
    secondDividedDiff f t t t = deriv (deriv f) t / 2 := by
  simp [secondDividedDiff_def]

/-- Evaluation of `secondDividedDiff f t₁ t₂ t₃` when `t₂ ≠ t₃`. -/
theorem secondDividedDiff_of_ne (f : ℝ → ℝ) (t₁ : ℝ) {t₂ t₃ : ℝ} (hne : t₂ ≠ t₃) :
    secondDividedDiff f t₁ t₂ t₃ =
      (firstDividedDiff f t₃ t₁ - firstDividedDiff f t₂ t₁) / (t₃ - t₂) :=
  ite_eq_right hne

/-- Confluent evaluation of `secondDividedDiff f t₁ t₂ t₂` when `t₁ ≠ t₂`. -/
theorem secondDividedDiff_eq_right_of_ne (f : ℝ → ℝ) {t₁ t₂ : ℝ} (hne : t₁ ≠ t₂) :
    secondDividedDiff f t₁ t₂ t₂ = (deriv f t₂ - firstDividedDiff f t₁ t₂) / (t₂ - t₁) := by
  simp [secondDividedDiff_def, hne]

end DividedDifferences

/-! ### Finite-Order and `C⋆`-Algebra Operator Monotonicity, Convexity, and Concavity -/

section OperatorOrder

open scoped MatrixOrder

/-- A function `f : ℝ → ℝ` is **operator monotone of order `n`** on `s ⊆ ℝ` if `cfc f A ≤ cfc f B`
for all `n × n` complex Hermitian matrices `A ≤ B` whose real spectra lie in `s`. -/
def IsOperatorMonotoneOrderOn (n : ℕ) (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃A B : Matrix (Fin n) (Fin n) ℂ⦄,
    A.IsHermitian → B.IsHermitian →
    spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s →
    A ≤ B → cfc f A ≤ cfc f B

/-- Definitional unfolding of `OperatorMonotone.IsOperatorMonotoneOrderOn`. -/
theorem isOperatorMonotoneOrderOn_iff {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} :
    IsOperatorMonotoneOrderOn n s f ↔
      ∀ ⦃A B : Matrix (Fin n) (Fin n) ℂ⦄,
        A.IsHermitian → B.IsHermitian →
        spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s →
        A ≤ B → cfc f A ≤ cfc f B :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is **operator convex of order `n`** on `s ⊆ ℝ` if
`cfc f (t • A + (1 - t) • B) ≤ t • cfc f A + (1 - t) • cfc f B` for all `t ∈ [0, 1]` and all
`n × n` complex Hermitian matrices `A, B` whose real spectra lie in `s`. -/
def IsOperatorConvexOrderOn (n : ℕ) (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃A B : Matrix (Fin n) (Fin n) ℂ⦄,
    A.IsHermitian → B.IsHermitian →
    spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s →
    ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
      cfc f (t • A + (1 - t) • B) ≤ t • cfc f A + (1 - t) • cfc f B

/-- Definitional unfolding of `OperatorMonotone.IsOperatorConvexOrderOn`. -/
theorem isOperatorConvexOrderOn_iff {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} :
    IsOperatorConvexOrderOn n s f ↔
      ∀ ⦃A B : Matrix (Fin n) (Fin n) ℂ⦄,
        A.IsHermitian → B.IsHermitian →
        spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s →
        ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
          cfc f (t • A + (1 - t) • B) ≤ t • cfc f A + (1 - t) • cfc f B :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is **operator concave of order `n`** on `s ⊆ ℝ` if `-f` is operator
convex of order `n` on `s`. -/
def IsOperatorConcaveOrderOn (n : ℕ) (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  IsOperatorConvexOrderOn n s (-f)

@[simp, grind =]
theorem isOperatorConcaveOrderOn_iff_neg {n : ℕ} {s : Set ℝ} {f : ℝ → ℝ} :
    IsOperatorConcaveOrderOn n s f ↔ IsOperatorConvexOrderOn n s (-f) :=
  Iff.rfl

universe u

/-- A function `f : ℝ → ℝ` is **operator monotone** on `s ⊆ ℝ` (at universe level `u`) if
`cfc f A ≤ cfc f B` for all self-adjoint elements `A ≤ B` of any unital `C⋆`-algebra `𝒜 : Type u`
with `spectrum ℝ A ⊆ s` and `spectrum ℝ B ⊆ s`. -/
def IsOperatorMonotoneOn (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃𝒜 : Type u⦄ [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] ⦃A B : 𝒜⦄,
    IsSelfAdjoint A → IsSelfAdjoint B →
    spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s →
    A ≤ B → cfc f A ≤ cfc f B

/-- Definitional unfolding of `OperatorMonotone.IsOperatorMonotoneOn`. -/
theorem isOperatorMonotoneOn_iff {s : Set ℝ} {f : ℝ → ℝ} :
    IsOperatorMonotoneOn.{u} s f ↔
      ∀ ⦃𝒜 : Type u⦄ [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] ⦃A B : 𝒜⦄,
        IsSelfAdjoint A → IsSelfAdjoint B →
        spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s →
        A ≤ B → cfc f A ≤ cfc f B :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is **operator convex** on `s ⊆ ℝ` (at universe level `u`) if
`cfc f (t • A + (1 - t) • B) ≤ t • cfc f A + (1 - t) • cfc f B` for all `t ∈ [0, 1]` and all
self-adjoint elements `A, B` of any unital `C⋆`-algebra `𝒜 : Type u` with `spectrum ℝ A ⊆ s` and
`spectrum ℝ B ⊆ s`. -/
def IsOperatorConvexOn (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃𝒜 : Type u⦄ [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] ⦃A B : 𝒜⦄,
    IsSelfAdjoint A → IsSelfAdjoint B →
    spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s →
    ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
      cfc f (t • A + (1 - t) • B) ≤ t • cfc f A + (1 - t) • cfc f B

/-- Definitional unfolding of `OperatorMonotone.IsOperatorConvexOn`. -/
theorem isOperatorConvexOn_iff {s : Set ℝ} {f : ℝ → ℝ} :
    IsOperatorConvexOn.{u} s f ↔
      ∀ ⦃𝒜 : Type u⦄ [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] ⦃A B : 𝒜⦄,
        IsSelfAdjoint A → IsSelfAdjoint B →
        spectrum ℝ A ⊆ s → spectrum ℝ B ⊆ s →
        ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
          cfc f (t • A + (1 - t) • B) ≤ t • cfc f A + (1 - t) • cfc f B :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is **operator concave** on `s ⊆ ℝ` (at universe level `u`) if `-f` is
operator convex on `s`. -/
def IsOperatorConcaveOn (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  IsOperatorConvexOn.{u} s (-f)

@[simp, grind =]
theorem isOperatorConcaveOn_iff_neg {s : Set ℝ} {f : ℝ → ℝ} :
    IsOperatorConcaveOn.{u} s f ↔ IsOperatorConvexOn.{u} s (-f) :=
  Iff.rfl

end OperatorOrder

end OperatorMonotone

end Papers.arxiv_2510_00121

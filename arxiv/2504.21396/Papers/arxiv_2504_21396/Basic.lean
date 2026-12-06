module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Ehrhardt, Jochen Glück, Pavel
   Petrov, Stefan Tappe, "Square Root Operators and the Well-Posedness of Pseudodifferential
   Parabolic Models of Wave Phenomena", arXiv:2504.21396 (v1), https://arxiv.org/abs/2504.21396v1,
   DOI: https://doi.org/10.1016/j.aml.2025.109644. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import PaperLib.Analysis.OperatorTheory.MobiusContraction.UnboundedNumericalRange
public import PaperLib.Analysis.SectorialCalculus.Basic

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import PaperLib.Analysis.UnboundedOperator.Multiplication
import TauCeti.Analysis.Normed.Operator.Resolvent.Unbounded

/-!
# Foundations for Operator Square Roots and Numerical Range Geometry (`arxiv-2504.21396`)

Foundational regions in `ℂ`, the rigorous operator square root definition, and Kato's
numerical-range component and resolvent propagation theorems (Theorem V.3.1–V.3.2), including
a separable Hilbert space witness for the zero-component dense-numerical-range edge case.

## Main declarations

- `Papers.arxiv_2504_21396.upperStrip`, `rightHalfPlane`, `openRightHalfPlane`,
  `firstQuadrant`, `secondQuadrant`, `quarterSector`: canonical complex spectral regions.
- `Papers.arxiv_2504_21396.IsOperatorSquareRoot`, `HasSquareRoot`: definition of operator
  square roots from Section 3 of `arXiv:2504.21396v1`.
- `Papers.arxiv_2504_21396.compl_closure_convex_atMostTwo_components`,
  `Papers.arxiv_2504_21396.exists_dense_numericalRange`,
  `Papers.arxiv_2504_21396.subset_resolventSet_of_component`: Kato Theorem V.3.2 on the
  complement of the closure of a numerical range, including the zero-component dense edge case.

## Source correspondence

- `arXiv_preprint-2.tex` (`arXiv:2504.21396v1`):
  - Section 3, Definition 3.2 (lines 283–288):
    `IsOperatorSquareRoot`, `HasSquareRoot`.
  - Section 3 (lines 293–298, citing Kato V.3.1–V.3.2):
    `PaperLib.LinearPMap.convex_numericalRange`,
    `compl_closure_convex_atMostTwo_components`, `subset_resolventSet_of_component`.

## Formalization Notes

- At `arXiv_preprint-2.tex` line 298 (`arXiv:2504.21396v1`), the paper states that
  `ℂ \ closure W(A)` has "either one or two connected components", omitting the `0`-component case
  when `W(A)` is dense in `ℂ` (witnessed by `exists_dense_numericalRange`).
-/

public section

namespace Papers.arxiv_2504_21396

open Complex Filter Metric Set Topology
open PaperLib.LinearPMap (numericalRange)
open scoped InnerProductSpace LinearPMap

/-! ### Complex half-planes, quadrants, and sectors -/

section ComplexRegions

/-- The horizontal upper half-plane strip `{λ : ℂ | δ ≤ λ.im}`. -/
@[nolint defsWithUnderscore]
def upperStrip (δ : ℝ) : Set ℂ := {z : ℂ | δ ≤ z.im}

/-- Definitional formula for `upperStrip`. -/
theorem upperStrip_def (δ : ℝ) : upperStrip δ = {z : ℂ | δ ≤ z.im} := by rfl

@[simp]
theorem mem_upperStrip_iff {δ : ℝ} {z : ℂ} : z ∈ upperStrip δ ↔ δ ≤ z.im := by rfl

/-- Monotonicity of `upperStrip` in `δ`. -/
theorem upperStrip_mono {δ₁ δ₂ : ℝ} (h : δ₁ ≤ δ₂) : upperStrip δ₂ ⊆ upperStrip δ₁ := by
  intro z hz
  rw [mem_upperStrip_iff] at hz ⊢
  exact h.trans hz

/-- `upperStrip δ` is closed in `ℂ`. -/
theorem isClosed_upperStrip (δ : ℝ) : IsClosed (upperStrip δ) := by
  rw [upperStrip_def]
  exact isClosed_le continuous_const Complex.continuous_im

/-- `upperStrip δ` is real-convex. -/
theorem convex_upperStrip (δ : ℝ) : Convex ℝ (upperStrip δ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_upperStrip_iff] at hx hy ⊢
  simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  have h1 := mul_le_mul_of_nonneg_left hx ha
  have h2 := mul_le_mul_of_nonneg_left hy hb
  linarith [show (a + b) * δ = δ by rw [hab, one_mul]]

/-- The closed right half-plane `{λ : ℂ | 0 ≤ λ.re}`. -/
@[nolint defsWithUnderscore]
def rightHalfPlane : Set ℂ := {z : ℂ | 0 ≤ z.re}

/-- Definitional formula for `rightHalfPlane`. -/
theorem rightHalfPlane_def : rightHalfPlane = {z : ℂ | 0 ≤ z.re} := by rfl

@[simp]
theorem mem_rightHalfPlane_iff {z : ℂ} : z ∈ rightHalfPlane ↔ 0 ≤ z.re := by rfl

/-- `rightHalfPlane` is closed in `ℂ`. -/
theorem isClosed_rightHalfPlane : IsClosed rightHalfPlane := by
  rw [rightHalfPlane_def]
  exact isClosed_le continuous_const Complex.continuous_re

/-- `rightHalfPlane` is real-convex. -/
theorem convex_rightHalfPlane : Convex ℝ rightHalfPlane := by
  intro x hx y hy a b ha hb hab
  rw [mem_rightHalfPlane_iff] at hx hy ⊢
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

/-- The open right half-plane `{z : ℂ | 0 < z.re}`. -/
@[nolint defsWithUnderscore]
def openRightHalfPlane : Set ℂ := {z : ℂ | 0 < z.re}

/-- Definitional formula for `openRightHalfPlane`. -/
theorem openRightHalfPlane_def : openRightHalfPlane = {z : ℂ | 0 < z.re} := by rfl

@[simp]
theorem mem_openRightHalfPlane_iff {z : ℂ} : z ∈ openRightHalfPlane ↔ 0 < z.re := by rfl

/-- `openRightHalfPlane` is open in `ℂ`. -/
theorem isOpen_openRightHalfPlane : IsOpen openRightHalfPlane := by
  rw [openRightHalfPlane_def]
  exact isOpen_lt continuous_const Complex.continuous_re

/-- `openRightHalfPlane` is contained in `rightHalfPlane`. -/
theorem openRightHalfPlane_subset_rightHalfPlane : openRightHalfPlane ⊆ rightHalfPlane := by
  intro _ hz
  rw [mem_openRightHalfPlane_iff] at hz
  rw [mem_rightHalfPlane_iff]
  exact le_of_lt hz

/-- `openRightHalfPlane` is contained in `Complex.slitPlane`. -/
theorem openRightHalfPlane_subset_slitPlane : openRightHalfPlane ⊆ Complex.slitPlane := by
  intro _ hz
  rw [mem_openRightHalfPlane_iff] at hz
  exact Complex.mem_slitPlane_iff.mpr (Or.inl hz)

/-- Squaring maps `openRightHalfPlane` into `Complex.slitPlane`. -/
theorem sq_mem_slitPlane_of_mem_openRightHalfPlane {w : ℂ} (hw : w ∈ openRightHalfPlane) :
    w ^ 2 ∈ Complex.slitPlane := by
  rw [mem_openRightHalfPlane_iff] at hw
  rw [Complex.mem_slitPlane_iff]
  by_cases him : w.im = 0
  · left
    rw [sq, Complex.mul_re, him, mul_zero, sub_zero]
    exact mul_pos hw hw
  · right
    rw [sq, Complex.mul_im, mul_comm w.im w.re, ← two_mul]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hw.ne' him)

/-- The closed first quadrant `{z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im}`. -/
@[nolint defsWithUnderscore]
def firstQuadrant : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im}

/-- Definitional formula for `firstQuadrant`. -/
theorem firstQuadrant_def : firstQuadrant = {z : ℂ | 0 ≤ z.re ∧ 0 ≤ z.im} := by rfl

@[simp]
theorem mem_firstQuadrant_iff {z : ℂ} : z ∈ firstQuadrant ↔ 0 ≤ z.re ∧ 0 ≤ z.im := by rfl

/-- `firstQuadrant` is closed in `ℂ`. -/
theorem isClosed_firstQuadrant : IsClosed firstQuadrant := by
  rw [firstQuadrant_def]
  exact (isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_le continuous_const Complex.continuous_im)

/-- `firstQuadrant` is real-convex. -/
theorem convex_firstQuadrant : Convex ℝ firstQuadrant := by
  intro x hx y hy a b ha hb hab
  rw [mem_firstQuadrant_iff] at hx hy ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩

/-- `firstQuadrant` is contained in `rightHalfPlane`. -/
theorem firstQuadrant_subset_rightHalfPlane : firstQuadrant ⊆ rightHalfPlane := by
  intro _ hz
  rw [mem_firstQuadrant_iff] at hz
  rw [mem_rightHalfPlane_iff]
  exact hz.1

/-- The closed second quadrant `{z : ℂ | z.re ≤ 0 ∧ 0 ≤ z.im}`. -/
@[nolint defsWithUnderscore]
def secondQuadrant : Set ℂ := {z : ℂ | z.re ≤ 0 ∧ 0 ≤ z.im}

/-- Definitional formula for `secondQuadrant`. -/
theorem secondQuadrant_def : secondQuadrant = {z : ℂ | z.re ≤ 0 ∧ 0 ≤ z.im} := by rfl

@[simp]
theorem mem_secondQuadrant_iff {z : ℂ} : z ∈ secondQuadrant ↔ z.re ≤ 0 ∧ 0 ≤ z.im := by rfl

/-- Multiplication by `i` maps `firstQuadrant` bijectively onto `secondQuadrant`. -/
theorem I_mul_mem_secondQuadrant_iff {z : ℂ} :
    Complex.I * z ∈ secondQuadrant ↔ z ∈ firstQuadrant := by
  rw [mem_secondQuadrant_iff, mem_firstQuadrant_iff, Complex.I_mul_re, Complex.I_mul_im]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, h1⟩⟩

/-- The closed quarter-plane sector `{z : ℂ | |z.im| ≤ z.re}`, corresponding to
`{z : ℂ | |arg z| ≤ π / 4}` together with `0`. -/
@[nolint defsWithUnderscore]
def quarterSector : Set ℂ := {z : ℂ | |z.im| ≤ z.re}

/-- Definitional formula for `quarterSector`. -/
theorem quarterSector_def : quarterSector = {z : ℂ | |z.im| ≤ z.re} := by rfl

@[simp]
theorem mem_quarterSector_iff {z : ℂ} : z ∈ quarterSector ↔ |z.im| ≤ z.re := by rfl

/-- `quarterSector` is closed in `ℂ`. -/
theorem isClosed_quarterSector : IsClosed quarterSector := by
  rw [quarterSector_def]
  exact isClosed_le Complex.continuous_im.abs Complex.continuous_re

/-- `quarterSector` is real-convex. -/
theorem convex_quarterSector : Convex ℝ quarterSector := by
  intro x hx y hy a b ha hb hab
  rw [mem_quarterSector_iff] at hx hy ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  calc |a * x.im + b * y.im|
      ≤ |a * x.im| + |b * y.im| := abs_add_le _ _
    _ = a * |x.im| + b * |y.im| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * x.re + b * y.re := add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)

/-- `quarterSector` is contained in `rightHalfPlane`. -/
theorem quarterSector_subset_rightHalfPlane : quarterSector ⊆ rightHalfPlane := by
  intro z hz
  rw [mem_quarterSector_iff] at hz
  rw [mem_rightHalfPlane_iff]
  exact (abs_nonneg z.im).trans hz

/-- Membership in `quarterSector` is equivalent to the principal argument bound
`|z.arg| ≤ π / 4`. -/
theorem mem_quarterSector_iff_abs_arg_le {z : ℂ} :
    z ∈ quarterSector ↔ |z.arg| ≤ Real.pi / 4 := by
  have hpi4_nonneg : 0 ≤ Real.pi / 4 := by linarith [Real.pi_pos]
  by_cases hz : z = 0
  · subst hz; simp [hpi4_nonneg]
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hre : z.re = ‖z‖ * Real.cos z.arg := (Complex.norm_mul_cos_arg z).symm
  have him : z.im = ‖z‖ * Real.sin z.arg := (Complex.norm_mul_sin_arg z).symm
  have hsin_abs : Real.sin |z.arg| = |Real.sin z.arg| := by
    rcases le_total 0 z.arg with h0 | h0
    · rw [abs_of_nonneg h0,
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h0 (Complex.arg_le_pi z))]
    · rw [abs_of_nonpos h0, Real.sin_neg, abs_of_nonpos]
      rw [← neg_nonneg, ← Real.sin_neg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
        (neg_le.mp (Complex.neg_pi_lt_arg z).le)
  rw [mem_quarterSector_iff, hre, him, abs_mul, abs_of_pos hnorm]
  constructor
  · intro h
    have hcos_nonneg : 0 ≤ Real.cos z.arg := by
      have h0 : 0 ≤ ‖z‖ * |Real.sin z.arg| := by positivity
      exact nonneg_of_mul_nonneg_right (h0.trans h) hnorm
    have hcos_pos : 0 < Real.cos z.arg := by
      rcases eq_or_lt_of_le hcos_nonneg with h0 | hpos
      · have habs_sin : |Real.sin z.arg| = 0 := by
          have hle : ‖z‖ * |Real.sin z.arg| ≤ 0 := by simpa [← h0] using h
          exact le_antisymm (by nlinarith) (abs_nonneg _)
        have hsq := Real.sin_sq_add_cos_sq z.arg
        rw [← sq_abs, habs_sin, ← h0] at hsq
        norm_num at hsq
      · exact hpos
    have hre_pos : 0 < z.re := by rw [hre]; exact mul_pos hnorm hcos_pos
    have harg_lt : |z.arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)
    have hsin_le_cos : Real.sin |z.arg| ≤ Real.cos |z.arg| := by
      rw [hsin_abs, Real.cos_abs]
      exact le_of_mul_le_mul_left h hnorm
    by_contra hgt
    push Not at hgt
    have hsin_gt : Real.sin (Real.pi / 4) < Real.sin |z.arg| :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) harg_lt.le hgt
    have hcos_lt : Real.cos |z.arg| < Real.cos (Real.pi / 4) :=
      Real.cos_lt_cos_of_nonneg_of_le_pi hpi4_nonneg (by linarith [Real.pi_pos]) hgt
    rw [Real.sin_pi_div_four] at hsin_gt
    rw [Real.cos_pi_div_four] at hcos_lt
    linarith
  · intro h
    have hpi2 : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    have harg_ge : -(Real.pi / 2) ≤ |z.arg| :=
      le_trans (by linarith [Real.pi_pos]) (abs_nonneg z.arg)
    have hsin_le : Real.sin |z.arg| ≤ Real.sin (Real.pi / 4) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two harg_ge hpi2 h
    have hcos_ge : Real.cos (Real.pi / 4) ≤ Real.cos |z.arg| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z.arg) (by linarith [Real.pi_pos]) h
    rw [Real.sin_pi_div_four, hsin_abs] at hsin_le
    rw [Real.cos_pi_div_four, Real.cos_abs] at hcos_ge
    exact mul_le_mul_of_nonneg_left (hsin_le.trans hcos_ge) hnorm.le

/-- `quarterSector` coincides with `Complex.closedSector (π / 4)`. -/
theorem quarterSector_eq_closedSector :
    quarterSector = Complex.closedSector (Real.pi / 4) := by
  have hpi4_nonneg : 0 ≤ Real.pi / 4 := by linarith [Real.pi_pos]
  ext z
  rw [mem_quarterSector_iff_abs_arg_le, Complex.mem_closedSector_iff]
  by_cases hz : z = 0
  · subst hz; simp [hpi4_nonneg]
  · simp [hz]

/-- The complement of `quarterSector` in `ℂ` is preconnected. -/
theorem isPreconnected_compl_quarterSector : IsPreconnected (quarterSectorᶜ) := by
  have hcov : quarterSectorᶜ = {z : ℂ | z.re < z.im} ∪ {z : ℂ | z.re < -z.im} := by
    ext z
    simp only [Set.mem_compl_iff, mem_quarterSector_iff, not_le, Set.mem_union,
      Set.mem_ofPred_eq, lt_abs]
  rw [hcov]
  have h1 : Convex ℝ {z : ℂ | z.re < z.im} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy
    · have hxa := mul_lt_mul_of_pos_left hx ha'
      have hyb := mul_le_mul_of_nonneg_left hy.le hb
      linarith
  have h2 : Convex ℝ {z : ℂ | z.re < -z.im} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy
    · have hxa := mul_lt_mul_of_pos_left hx ha'
      have hyb := mul_le_mul_of_nonneg_left hy.le hb
      linarith
  exact IsPreconnected.union' ⟨-1, by simp, by simp⟩ h1.isPreconnected h2.isPreconnected

/-- Squaring `exp (i π / 4)` yields `i`. -/
theorem exp_I_pi_div_four_sq :
    Complex.exp (Complex.I * (Real.pi / 4)) ^ 2 = Complex.I := by
  rw [sq, ← Complex.exp_add]
  have h : Complex.I * (Real.pi / 4) + Complex.I * (Real.pi / 4) = Real.pi / 2 * Complex.I := by
    ring
  rw [h, Complex.exp_pi_div_two_mul_I]

/-- Explicit Cartesian decomposition of `exp (i π / 4)`. -/
theorem exp_I_pi_div_four_eq :
    Complex.exp (Complex.I * (Real.pi / 4)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I := by
  have harg : Complex.I * ((Real.pi / 4 : ℝ) : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [show Complex.I * ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  rw [Complex.exp_mul_I]
  rw [← Complex.ofReal_cos (Real.pi / 4), ← Complex.ofReal_sin (Real.pi / 4),
    Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- Rotation by `exp (i π / 4)` maps `quarterSector` onto `firstQuadrant`. -/
theorem exp_I_pi_div_four_mul_mem_firstQuadrant_iff {z : ℂ} :
    Complex.exp (Complex.I * (Real.pi / 4)) * z ∈ firstQuadrant ↔ z ∈ quarterSector := by
  rw [exp_I_pi_div_four_eq, mem_firstQuadrant_iff, mem_quarterSector_iff]
  have hsqrt : 0 < Real.sqrt 2 / 2 := by positivity
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, mul_one, sub_zero, add_zero, zero_add]
  constructor
  · rintro ⟨h1, h2⟩
    have ha : z.im ≤ z.re := by nlinarith
    have hb : -z.im ≤ z.re := by nlinarith
    exact abs_le.mpr ⟨by linarith, ha⟩
  · intro hz
    obtain ⟨h1, h2⟩ := abs_le.mp hz
    exact ⟨by nlinarith, by nlinarith⟩

/-- Multiplication by `-i` maps the closed upper half-plane `{z | 0 ≤ z.im}` onto
`rightHalfPlane`. -/
theorem neg_I_mul_mem_rightHalfPlane_iff {z : ℂ} :
    (-Complex.I) * z ∈ rightHalfPlane ↔ 0 ≤ z.im := by
  rw [mem_rightHalfPlane_iff]
  simp [Complex.mul_re]

/-- Multiplication by `-i` maps `upperStrip δ` onto `{w | δ ≤ w.re}`. -/
theorem neg_I_mul_mem_upperStrip_iff {δ : ℝ} {z : ℂ} :
    δ ≤ ((-Complex.I) * z).re ↔ z ∈ upperStrip δ := by
  rw [mem_upperStrip_iff]
  simp [Complex.mul_re]

/-- The complement of `upperStrip δ` in `ℂ` is preconnected. -/
theorem compl_upperStrip_isPreconnected (δ : ℝ) :
    IsPreconnected (upperStrip δ)ᶜ := by
  have heq : (upperStrip δ)ᶜ = {z : ℂ | z.im < δ} := by
    ext z; simp only [Set.mem_compl_iff, mem_upperStrip_iff, not_le, Set.mem_ofPred_eq]
  rw [heq]
  have hconv : Convex ℝ {z : ℂ | z.im < δ} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy
    · have hxa := mul_lt_mul_of_pos_left hx ha'
      have hyb := mul_le_mul_of_nonneg_left hy.le hb
      linarith [show (a + b) * δ = δ by rw [hab, one_mul]]
  exact hconv.isPreconnected

end ComplexRegions

/-! ### Definition of operator square roots -/

section SquareRootDefs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A partially defined operator `B : X →ₗ.[ℂ] X` is an *operator square root* of
`A : X →ₗ.[ℂ] X` when `B` is closed, `B.pow 2 = A`, and `B.spectrum ⊆ rightHalfPlane`. -/
@[nolint defsWithUnderscore]
def IsOperatorSquareRoot (A B : X →ₗ.[ℂ] X) : Prop :=
  B.IsClosed ∧ B.pow 2 = A ∧ B.spectrum ⊆ rightHalfPlane

/-- Definitional formula for `IsOperatorSquareRoot`. -/
theorem isOperatorSquareRoot_def (A B : X →ₗ.[ℂ] X) :
    IsOperatorSquareRoot A B = (B.IsClosed ∧ B.pow 2 = A ∧ B.spectrum ⊆ rightHalfPlane) := by
  rfl

theorem isOperatorSquareRoot_iff (A B : X →ₗ.[ℂ] X) :
    IsOperatorSquareRoot A B ↔ B.IsClosed ∧ B.pow 2 = A ∧ B.spectrum ⊆ rightHalfPlane := by
  rfl

/-- An operator `A : X →ₗ.[ℂ] X` *has a square root* if there exists `B` satisfying
`IsOperatorSquareRoot A B`. -/
@[nolint defsWithUnderscore]
def HasSquareRoot (A : X →ₗ.[ℂ] X) : Prop :=
  ∃ B : X →ₗ.[ℂ] X, IsOperatorSquareRoot A B

/-- Definitional formula for `HasSquareRoot`. -/
theorem hasSquareRoot_def (A : X →ₗ.[ℂ] X) :
    HasSquareRoot A = ∃ B : X →ₗ.[ℂ] X, IsOperatorSquareRoot A B := by
  rfl

@[simp]
theorem hasSquareRoot_iff (A : X →ₗ.[ℂ] X) :
    HasSquareRoot A ↔ ∃ B : X →ₗ.[ℂ] X, IsOperatorSquareRoot A B := by
  rfl

end SquareRootDefs

/-! ### Numerical-range complement components & Kato V.3.2 -/

section NumericalRangeGeometry

private lemma exists_apply_ne_zero {f : ℂ →L[ℝ] ℝ} (hf : f ≠ 0) : ∃ x : ℂ, f x ≠ 0 := by
  by_contra h
  push Not at h
  exact hf (ContinuousLinearMap.ext h)

private lemma dual_linearDependent_of_disjoint_halfSpaces {f g : ℂ →L[ℝ] ℝ} {u v : ℝ}
    (hf : f ≠ 0) (hg : g ≠ 0) (hdisj : Disjoint {w : ℂ | f w < u} {w : ℂ | g w < v}) :
    ∃ r : ℝ, r < 0 ∧ g = r • f := by
  have hdecomp : ∀ w : ℂ, w = w.re • (1 : ℂ) + w.im • Complex.I := fun w ↦ by
    apply Complex.ext <;> simp [Complex.real_smul]
  have hlin : ∀ (l : ℂ →L[ℝ] ℝ) (w : ℂ), l w = w.re * l 1 + w.im * l Complex.I := fun l w ↦ by
    conv_lhs => rw [hdecomp w]
    rw [l.map_add, l.map_smul, l.map_smul, smul_eq_mul, smul_eq_mul]
  have hf_basis : f 1 ≠ 0 ∨ f Complex.I ≠ 0 := by
    by_contra h
    push Not at h
    apply hf
    ext w
    rw [hlin f w, h.1, h.2, mul_zero, mul_zero, add_zero, zero_apply]
  let det : ℝ := f 1 * g Complex.I - f Complex.I * g 1
  have hdet0 : det = 0 := by
    by_contra hdet
    let a : ℝ := u - 1
    let b : ℝ := v - 1
    let c₁ : ℝ := (g Complex.I * a - f Complex.I * b) / det
    let c₂ : ℝ := (-(g 1) * a + f 1 * b) / det
    let w : ℂ := c₁ • (1 : ℂ) + c₂ • Complex.I
    have hfw : f w = a := by
      simp only [w, map_add, map_smul, smul_eq_mul, c₁, c₂]
      field_simp [hdet]
      dsimp only [det]
      ring
    have hgw : g w = b := by
      simp only [w, map_add, map_smul, smul_eq_mul, c₁, c₂]
      field_simp [hdet]
      dsimp only [det]
      ring
    have hw1 : w ∈ {z : ℂ | f z < u} := by simp [hfw, a]
    have hw2 : w ∈ {z : ℂ | g z < v} := by simp [hgw, b]
    exact Set.disjoint_left.mp hdisj hw1 hw2
  have hprop : ∃ r : ℝ, g = r • f := by
    rcases hf_basis with hf1 | hfI
    · refine ⟨g 1 / f 1, ContinuousLinearMap.ext fun w ↦ ?_⟩
      rw [hlin g w, smul_apply, smul_eq_mul, hlin f w]
      have hgI : g Complex.I = (g 1 / f 1) * f Complex.I := by
        have h : f 1 * g Complex.I = f Complex.I * g 1 := sub_eq_zero.mp hdet0
        field_simp [hf1]; linarith
      rw [hgI]
      field_simp [hf1]
    · refine ⟨g Complex.I / f Complex.I, ContinuousLinearMap.ext fun w ↦ ?_⟩
      rw [hlin g w, smul_apply, smul_eq_mul, hlin f w]
      have hg1 : g 1 = (g Complex.I / f Complex.I) * f 1 := by
        have h : f 1 * g Complex.I = f Complex.I * g 1 := sub_eq_zero.mp hdet0
        field_simp [hfI]; linarith
      rw [hg1]
      field_simp [hfI]
  obtain ⟨r, hgeq⟩ := hprop
  have hr_ne : r ≠ 0 := by
    intro hr0
    rw [hr0, zero_smul] at hgeq
    exact hg hgeq
  have hr_neg : r < 0 := by
    by_contra hr_pos
    push Not at hr_pos
    have hr_gt : 0 < r := lt_of_le_of_ne hr_pos hr_ne.symm
    obtain ⟨x₀, hx₀⟩ := exists_apply_ne_zero hf
    let t : ℝ := min (u - 1) ((v - 1) / r)
    let w : ℂ := ((t / f x₀ : ℝ) • x₀)
    have hfw : f w = t := by
      dsimp only [w]
      rw [f.map_smul, smul_eq_mul, div_mul_cancel₀ _ hx₀]
    have hw1 : f w < u := by
      rw [hfw]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hw2 : g w < v := by
      rw [hgeq, smul_apply, smul_eq_mul, hfw]
      have hle : t ≤ (v - 1) / r := min_le_right _ _
      have hmul : t * r ≤ v - 1 := (le_div_iff₀ hr_gt).mp hle
      linarith [show r * t = t * r by ring]
    exact Set.disjoint_left.mp hdisj hw1 hw2
  exact ⟨r, hr_neg, hgeq⟩

/-- For any convex subset `K ⊆ ℂ`, the complement `(_root_.closure K)ᶜ` has at most two connected
components. -/
theorem compl_closure_convex_atMostTwo_components {K : Set ℂ} (hK : Convex ℝ K)
    {z₁ z₂ z₃ : ℂ}
    (hz₁ : z₁ ∈ (_root_.closure K)ᶜ)
    (hz₂ : z₂ ∈ (_root_.closure K)ᶜ)
    (hz₃ : z₃ ∈ (_root_.closure K)ᶜ) :
    connectedComponentIn (_root_.closure K)ᶜ z₁ =
        connectedComponentIn (_root_.closure K)ᶜ z₂ ∨
      connectedComponentIn (_root_.closure K)ᶜ z₁ =
        connectedComponentIn (_root_.closure K)ᶜ z₃ ∨
      connectedComponentIn (_root_.closure K)ᶜ z₂ =
        connectedComponentIn (_root_.closure K)ᶜ z₃ := by
  let C : Set ℂ := _root_.closure K
  rcases C.eq_empty_or_nonempty with hC_empty | hC_nonempty
  · left
    have hU : Cᶜ = Set.univ := by rw [hC_empty, Set.compl_empty]
    change connectedComponentIn Cᶜ z₁ = connectedComponentIn Cᶜ z₂
    rw [hU]
    have h1 : connectedComponentIn Set.univ z₁ = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun w ↦
        isPreconnected_univ.subset_connectedComponentIn trivial (Set.subset_univ _) trivial
    have h2 : connectedComponentIn Set.univ z₂ = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun w ↦
        isPreconnected_univ.subset_connectedComponentIn trivial (Set.subset_univ _) trivial
    rw [h1, h2]
  obtain ⟨c₀, hc₀⟩ := hC_nonempty
  have hC_conv : Convex ℝ C := hK.closure
  have hC_closed : IsClosed C := isClosed_closure
  by_contra hnot
  push Not at hnot
  obtain ⟨h12, h13, h23⟩ := hnot
  have sep : ∀ z ∈ Cᶜ, ∃ (f : ℂ →L[ℝ] ℝ) (u : ℝ),
      f ≠ 0 ∧ {w : ℂ | f w < u} ⊆ connectedComponentIn Cᶜ z := by
    intro z hz
    obtain ⟨f, u, hfz, hfC⟩ := geometric_hahn_banach_point_closed hC_conv hC_closed hz
    have hf0 : f ≠ 0 := by
      intro h0
      have hu1 := hfz
      have hu2 := hfC c₀ hc₀
      rw [h0, zero_apply] at hu1 hu2
      linarith
    have hconv_H : Convex ℝ {w : ℂ | f w < u} := by
      intro x hx y hy a b ha hb hab
      simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx hy ⊢
      rcases eq_or_lt_of_le ha with rfl | ha'
      · have hb1 : b = 1 := by linarith
        subst hb1; simpa using hy
      · have hxa := mul_lt_mul_of_pos_left hx ha'
        have hyb := mul_le_mul_of_nonneg_left hy.le hb
        linarith [show (a + b) * u = u by rw [hab, one_mul]]
    have hsub_U : {w : ℂ | f w < u} ⊆ Cᶜ := fun w hw hwC ↦ by
      have := hfC w hwC
      linarith [show f w < u from hw]
    exact ⟨f, u, hf0, hconv_H.isPreconnected.subset_connectedComponentIn hfz hsub_U⟩
  obtain ⟨f₁, u₁, hf₁0, hH₁⟩ := sep z₁ hz₁
  obtain ⟨f₂, u₂, hf₂0, hH₂⟩ := sep z₂ hz₂
  obtain ⟨f₃, u₃, hf₃0, hH₃⟩ := sep z₃ hz₃
  have hdisj12 : Disjoint {w : ℂ | f₁ w < u₁} {w : ℂ | f₂ w < u₂} := by
    refine Disjoint.mono hH₁ hH₂ (Set.disjoint_left.mpr fun x hx1 hx2 ↦ ?_)
    exact h12 ((connectedComponentIn_eq hx1).trans (connectedComponentIn_eq hx2).symm)
  have hdisj13 : Disjoint {w : ℂ | f₁ w < u₁} {w : ℂ | f₃ w < u₃} := by
    refine Disjoint.mono hH₁ hH₃ (Set.disjoint_left.mpr fun x hx1 hx3 ↦ ?_)
    exact h13 ((connectedComponentIn_eq hx1).trans (connectedComponentIn_eq hx3).symm)
  have hdisj23 : Disjoint {w : ℂ | f₂ w < u₂} {w : ℂ | f₃ w < u₃} := by
    refine Disjoint.mono hH₂ hH₃ (Set.disjoint_left.mpr fun x hx2 hx3 ↦ ?_)
    exact h23 ((connectedComponentIn_eq hx2).trans (connectedComponentIn_eq hx3).symm)
  obtain ⟨r₂, hr₂, hf₂_eq⟩ := dual_linearDependent_of_disjoint_halfSpaces hf₁0 hf₂0 hdisj12
  obtain ⟨r₃, hr₃, hf₃_eq⟩ := dual_linearDependent_of_disjoint_halfSpaces hf₁0 hf₃0 hdisj13
  obtain ⟨r₂₃, hr₂₃, hf₃_eq'⟩ := dual_linearDependent_of_disjoint_halfSpaces hf₂0 hf₃0 hdisj23
  have hcoeff : (r₂₃ * r₂) • f₁ = r₃ • f₁ := by
    rw [mul_smul, ← hf₂_eq, ← hf₃_eq', hf₃_eq]
  obtain ⟨x₀, hx₀⟩ := exists_apply_ne_zero hf₁0
  have hscal := congrArg (fun l : ℂ →L[ℝ] ℝ ↦ l x₀) hcoeff
  simp only [smul_apply, smul_eq_mul] at hscal
  have hr_eq : r₂₃ * r₂ = r₃ := mul_right_cancel₀ hx₀ hscal
  have hpos : 0 < r₂₃ * r₂ := mul_pos_of_neg_of_neg hr₂₃ hr₂
  linarith

/-- There exists a densely defined closed linear operator `A` on the separable Hilbert space
`lp (fun _ : ℕ ↦ ℂ) 2` whose numerical range `numericalRange A` is dense in `ℂ`, so
`(_root_.closure (numericalRange A))ᶜ = ∅` has zero connected components. -/
theorem exists_dense_numericalRange :
    ∃ A : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
      A.IsClosed ∧ Dense (A.domain : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
        (_root_.closure (numericalRange A))ᶜ = ∅ := by
  obtain ⟨Λ, hΛ_dense⟩ := TopologicalSpace.exists_dense_seq ℂ
  let A := MeasureTheory.lpDiagonalOp Λ
  refine ⟨A, MeasureTheory.lpDiagonalOp_isClosed Λ,
    MeasureTheory.lpDiagonalOp_denseDomain Λ, ?_⟩
  rw [Set.compl_empty_iff]
  refine Dense.closure_eq fun z ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := hΛ_dense.exists_dist_lt z hε
  let u : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 n (1 : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    simp [u]
  have hu_mem : u ∈ A.domain := MeasureTheory.lpDiagonalOp_single_mem Λ n 1
  have hu_inner : ⟪u, A ⟨u, hu_mem⟩⟫_ℂ = Λ n := by
    rw [MeasureTheory.lpDiagonalOp_single Λ n 1, inner_smul_right,
      inner_self_eq_norm_sq_to_K, hu_norm]
    simp
  have hmem : Λ n ∈ numericalRange A :=
    hu_inner ▸
      PaperLib.LinearPMap.inner_apply_self_mem_numericalRange A (x := ⟨u, hu_mem⟩) hu_norm
  exact ⟨Λ n, hmem, by simpa [dist_comm] using hn⟩

private lemma norm_smul_sub_apply_ge_of_ball_subset_compl {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (A : H →ₗ.[ℂ] H) {z : ℂ} {r : ℝ}
    (hball : Metric.ball z r ⊆ (_root_.closure (numericalRange A))ᶜ)
    {w : ℂ} (hw : w ∈ Metric.ball z (r / 2)) (x : A.domain) :
    (r / 2) * ‖(x : H)‖ ≤ ‖w • (x : H) - A x‖ := by
  by_cases hx0 : (x : H) = 0
  · rw [hx0, norm_zero, mul_zero]; exact norm_nonneg _
  have hx_pos : 0 < ‖(x : H)‖ := norm_pos_iff.mpr hx0
  let c : ℂ := (‖(x : H)‖⁻¹ : ℝ)
  let u : A.domain := c • x
  have hu_norm : ‖(u : H)‖ = 1 := by
    change ‖c • (x : H)‖ = 1
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le),
      inv_mul_cancel₀ hx_pos.ne']
  have hmem : ⟪(u : H), A u⟫_ℂ ∈ _root_.closure (numericalRange A) :=
    subset_closure (PaperLib.LinearPMap.inner_apply_self_mem_numericalRange A hu_norm)
  have hdist_z : r ≤ dist z ⟪(u : H), A u⟫_ℂ := by
    by_contra hlt
    push Not at hlt
    exact hball (Metric.mem_ball.mpr (by simpa [dist_comm] using hlt)) hmem
  have hzw : dist z w < r / 2 := by simpa [dist_comm] using Metric.mem_ball.mp hw
  have hdist_w : r / 2 ≤ ‖w - ⟪(u : H), A u⟫_ℂ‖ := by
    have htri := dist_triangle z w ⟪(u : H), A u⟫_ℂ
    rw [Complex.dist_eq] at hdist_z htri
    have hdw : dist w ⟪(u : H), A u⟫_ℂ = ‖w - ⟪(u : H), A u⟫_ℂ‖ := Complex.dist_eq _ _
    linarith
  have hinner : ‖w - ⟪(u : H), A u⟫_ℂ‖ ≤ ‖w • (u : H) - A u‖ := by
    have h1 : w - ⟪(u : H), A u⟫_ℂ = ⟪(u : H), w • (u : H) - A u⟫_ℂ := by
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]
      simp
    rw [h1]
    calc ‖⟪(u : H), w • (u : H) - A u⟫_ℂ‖
        ≤ ‖(u : H)‖ * ‖w • (u : H) - A u‖ := norm_inner_le_norm _ _
      _ = ‖w • (u : H) - A u‖ := by rw [hu_norm, one_mul]
  have hscale : ‖w • (u : H) - A u‖ = ‖(x : H)‖⁻¹ * ‖w • (x : H) - A x‖ := by
    have hu_eq : w • (u : H) - A u = c • (w • (x : H) - A x) := by
      change w • (c • (x : H)) - A (c • x) = c • (w • (x : H) - A x)
      rw [LinearPMap.map_smul, smul_sub, smul_comm]
    rw [hu_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)]
  have hfin : r / 2 ≤ ‖(x : H)‖⁻¹ * ‖w • (x : H) - A x‖ :=
    hdist_w.trans (hinner.trans hscale.le)
  calc (r / 2) * ‖(x : H)‖
      ≤ (‖(x : H)‖⁻¹ * ‖w • (x : H) - A x‖) * ‖(x : H)‖ :=
        mul_le_mul_of_nonneg_right hfin hx_pos.le
    _ = ‖w • (x : H) - A x‖ := by
        rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul]

/-- If a connected component of `(_root_.closure (numericalRange A))ᶜ` intersects `A.resolventSet`,
then the entire connected component lies in `A.resolventSet`. -/
theorem subset_resolventSet_of_component {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →ₗ.[ℂ] H) {z₀ : ℂ}
    (hinter : (connectedComponentIn (_root_.closure (numericalRange A))ᶜ z₀ ∩
      A.resolventSet).Nonempty) :
    connectedComponentIn (_root_.closure (numericalRange A))ᶜ z₀ ⊆ A.resolventSet := by
  let U : Set ℂ := (_root_.closure (numericalRange A))ᶜ
  let C : Set ℂ := connectedComponentIn U z₀
  change C ⊆ A.resolventSet
  have hU_open : IsOpen U := isClosed_closure.isOpen_compl
  have hC_open : IsOpen C := hU_open.connectedComponentIn
  have hC_pre : IsPreconnected C := isPreconnected_connectedComponentIn
  let S : Set ℂ := C ∩ A.resolventSet
  have hS_open : IsOpen S := hC_open.inter A.isOpen_resolventSet
  have hS_closed_in_C : ∀ z ∈ C, z ∈ _root_.closure S → z ∈ S := by
    intro z hzC hz_clos
    refine ⟨hzC, ?_⟩
    have hzU : z ∈ U := connectedComponentIn_subset U z₀ hzC
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open z hzU
    obtain ⟨w, hwS, hwd⟩ := Metric.mem_closure_iff.mp hz_clos (r / 4) (by positivity)
    have hw_ball : w ∈ Metric.ball z (r / 2) :=
      Metric.mem_ball.mpr (lt_of_lt_of_le (by simpa [dist_comm] using hwd) (by linarith))
    have hR_bound : ‖A.resolvent w‖ ≤ 2 / r := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
      have hge := norm_smul_sub_apply_ge_of_ball_subset_compl A hball hw_ball
        ⟨A.resolvent w y, LinearPMap.resolvent_mem_domain hwS.2 y⟩
      rw [LinearPMap.smul_sub_apply_resolvent hwS.2 y] at hge
      calc ‖A.resolvent w y‖
          = (2 / r) * ((r / 2) * ‖A.resolvent w y‖) := by field_simp [hr.ne']
        _ ≤ (2 / r) * ‖y‖ := mul_le_mul_of_nonneg_left hge (by positivity)
    have hnorm_mul : ‖z - w‖ * ‖A.resolvent w‖ < 1 := by
      have hzw : ‖z - w‖ < r / 4 := by
        rw [← Complex.dist_eq]; exact hwd
      calc ‖z - w‖ * ‖A.resolvent w‖
          ≤ ‖z - w‖ * (2 / r) := mul_le_mul_of_nonneg_left hR_bound (norm_nonneg _)
        _ < (r / 4) * (2 / r) := mul_lt_mul_of_pos_right hzw (by positivity)
        _ = 1 / 2 := by field_simp [hr.ne']; norm_num
        _ < 1 := by norm_num
    exact TauCeti.LinearPMap.mem_resolventSet_of_norm_mul_lt_one hwS.2 hnorm_mul
  have hcompl_open : IsOpen (C \ S) := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzC, hzS⟩
    have hnot : z ∉ _root_.closure S := fun hcl ↦ hzS (hS_closed_in_C z hzC hcl)
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.mp hC_open z hzC
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl z hnot
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun w hw ↦
      ⟨hb₁ (Metric.ball_subset_ball (min_le_left _ _) hw),
        fun hwS ↦ hb₂ (Metric.ball_subset_ball (min_le_right _ _) hw) (subset_closure hwS)⟩⟩
  by_contra hsub
  rw [Set.not_subset] at hsub
  obtain ⟨z₁, hz₁C, hz₁R⟩ := hsub
  obtain ⟨z₂, hz₂C, hz₂R⟩ := hinter
  have hsplit : C ⊆ S ∪ (C \ S) := fun w hw ↦ by
    classical
    exact if h : w ∈ S then Or.inl h else Or.inr ⟨hw, h⟩
  have hne := hC_pre.subset_or_subset hS_open hcompl_open
    (Set.disjoint_left.mpr fun w hw1 hw2 ↦ hw2.2 hw1) hsplit
  rcases hne with hsubS | hsubCS
  · exact hz₁R (hsubS hz₁C).2
  · exact (hsubCS hz₂C).2 ⟨hz₂C, hz₂R⟩

/-- Any preconnected subset of `(_root_.closure (numericalRange A))ᶜ` intersecting
`A.resolventSet` is contained in `A.resolventSet`. -/
theorem subset_resolventSet_of_isPreconnected_compl_closure_numericalRange {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →ₗ.[ℂ] H)
    {S : Set ℂ} (hS_sub : S ⊆ (_root_.closure (numericalRange A))ᶜ)
    (hS_pre : IsPreconnected S) (hinter : (S ∩ A.resolventSet).Nonempty) :
    S ⊆ A.resolventSet := by
  obtain ⟨z₀, hz₀S, hz₀R⟩ := hinter
  have hcomp : S ⊆ connectedComponentIn (_root_.closure (numericalRange A))ᶜ z₀ :=
    hS_pre.subset_connectedComponentIn hz₀S hS_sub
  refine hcomp.trans (subset_resolventSet_of_component A ?_)
  exact ⟨z₀, mem_connectedComponentIn (hS_sub hz₀S), hz₀R⟩

end NumericalRangeGeometry

end Papers.arxiv_2504_21396

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan T. Barron, "A Power Transform",
   arXiv:2502.10647 (v1), https://arxiv.org/abs/2502.10647. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2502_10647.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Section 1 Analytic Properties of Barron's Power Transform (`arXiv:2502.10647v1`)

Formalizes Section 1 of Barron (2025): equivalence with the root algebraic form (`eq:f_root`),
the eight closed-form special parameter values (`λ ∈ {±3, ±2, ±3/2, ±1/2}`), positivity of the
derivative, first and second derivatives on `MemDomain`, strict monotonicity and
convexity/concavity, self-inverse domain/range bijections (Equation 7), and zero-point
derivatives including the counterexample and sharp repair for the inverse second derivative.

## Source correspondence

* `main.tex` (`arXiv:2502.10647v1`), Section 1
  (`sec:power_transform`, L63–116).

## Formalization notes

* `not_secondDeriv_inverse_eq_sign` refutes the claim (L101) that `(f⁻¹)''(0, λ) = sign(λ)`;
  `secondDeriv_inverse_zero_eq_neg_sign` proves the sharp value `-erealSign lam`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_10647

open Real Set Filter
open scoped Topology

private lemma coe_neg_one : ((-1 : ℝ) : EReal) = (-1 : EReal) := by
  rw [EReal.coe_neg, EReal.coe_one]

private lemma one_ne_top : (1 : EReal) ≠ ⊤ := EReal.coe_one ▸ EReal.coe_ne_top 1
private lemma one_ne_bot : (1 : EReal) ≠ ⊥ := EReal.coe_one ▸ EReal.coe_ne_bot 1
private lemma neg_one_le_one : (-1 : EReal) ≤ 1 := by
  rw [← coe_neg_one, ← EReal.coe_one, EReal.coe_le_coe_iff]; norm_num

private lemma ereal_cases_elim {P : EReal → Prop}
    (htop : P ⊤) (hbot : P ⊥) (hone : P (1 : EReal)) (hzero : P (0 : EReal))
    (hnegone : P (-1 : EReal)) (hpos : ∀ l : ℝ, 0 < l → l ≠ 1 → P (l : EReal))
    (hneg : ∀ l : ℝ, l < 0 → l ≠ -1 → P (l : EReal)) (lam : EReal) : P lam := by
  induction lam using EReal.rec with
  | bot => exact hbot
  | top => exact htop
  | coe l =>
    rcases lt_trichotomy l 0 with hl0 | rfl | hl0
    · by_cases hln1 : l = -1
      · subst hln1; rw [coe_neg_one]; exact hnegone
      · exact hneg l hl0 hln1
    · rw [EReal.coe_zero]; exact hzero
    · by_cases hl1 : l = 1
      · subst hl1; rw [EReal.coe_one]; exact hone
      · exact hpos l hl0 hl1

/-! ### 1. Root Form Equivalence and Special Parameter Values -/

/-- Root form `powerTransformRoot x lam` equals `powerTransform x (lam : EReal)` for
`lam ∉ {0, 1, -1}`. -/
theorem powerTransformRoot_eq_powerTransform (x lam : ℝ)
    (hl0 : lam ≠ 0) (hl1 : lam ≠ 1) (hln1 : lam ≠ -1) :
    powerTransformRoot x lam = powerTransform x (lam : EReal) := by
  rw [powerTransformRoot_def]
  rcases lt_or_gt_of_ne hl0 with hneg | hpos
  · rw [powerTransform_coe_neg_ne_neg_one hneg hln1]
    have habs : |lam| = -lam := abs_of_neg hneg
    have hsign : Real.sign lam = -1 := Real.sign_of_neg hneg
    have hl1' : lam + 1 ≠ 0 := fun h ↦ hln1 (by linarith)
    rw [show (2 * |lam|) / (2 - |lam| + lam) = -(lam / (lam + 1)) by
        rw [habs, show 2 - -lam + lam = 2 * (lam + 1) by ring]; field_simp [hl1'],
      show (2 - |lam| - lam) / (2 * |lam|) = -(1 / lam) by rw [habs]; field_simp [hl0]; ring,
      show (1 - |lam|) ^ (-Real.sign lam) = lam + 1 by
        rw [habs, hsign, neg_neg, Real.rpow_one]; ring]
    ring_nf
  · rw [powerTransform_coe_pos_ne_one hpos hl1]
    have habs : |lam| = lam := abs_of_pos hpos
    have hsign : Real.sign lam = 1 := Real.sign_of_pos hpos
    rw [show (2 * |lam|) / (2 - |lam| + lam) = lam by
        rw [habs, show 2 - lam + lam = 2 by ring]; ring,
      show (2 - |lam| - lam) / (2 * |lam|) = (1 - lam) / lam by rw [habs]; field_simp [hl0]; ring,
      show (1 - |lam|) ^ (-Real.sign lam) = 1 / (1 - lam) by
        rw [habs, hsign, Real.rpow_neg_one, one_div]]

private lemma rpow_neg_two_eq (a : ℝ) : a ^ (-2 : ℝ) = 1 / a ^ 2 := by
  rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_ofNat, one_div]

private lemma rpow_neg_half_eq (a : ℝ) : a ^ (-1 / 2 : ℝ) = 1 / Real.sqrt a := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have hcos : Real.cos ((-1 / 2 : ℝ) * Real.pi) = 0 := by
      rw [show (-1 / 2 : ℝ) * Real.pi = -(Real.pi / 2) by ring, Real.cos_neg, Real.cos_pi_div_two]
    rw [Real.rpow_def_of_neg ha, hcos, mul_zero, Real.sqrt_eq_zero_of_nonpos ha.le, div_zero]
  · simp
  · rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg ha.le, ← Real.sqrt_eq_rpow, one_div]

/-- Special case `λ = -3` (L86). -/
theorem powerTransform_neg_three (x : ℝ) :
    powerTransform x (-3 : EReal) = -(3 / 2 : ℝ) * (1 / (1 + x / 3) ^ 2 - 1) := by
  rw [show (-3 : EReal) = ((-3 : ℝ) : EReal) by rw [EReal.coe_neg]; rfl,
    powerTransform_coe_neg_ne_neg_one (by norm_num) (by norm_num),
    show (-3 : ℝ) + 1 = -2 by norm_num, show 1 - x / (-3 : ℝ) = 1 + x / 3 by ring,
    rpow_neg_two_eq]; ring

/-- Special case `λ = 3` (L86). -/
theorem powerTransform_three (x : ℝ) :
    powerTransform x (3 : EReal) = 3 * (1 / Real.sqrt (1 - 2 * x / 3) - 1) := by
  rw [show (3 : EReal) = ((3 : ℝ) : EReal) from rfl,
    powerTransform_coe_pos_ne_one (by norm_num) (by norm_num),
    show 1 / (1 - (3 : ℝ)) = (-1 / 2 : ℝ) by norm_num,
    show 1 + (1 - (3 : ℝ)) / 3 * x = 1 - 2 * x / 3 by ring, rpow_neg_half_eq]

/-- Special case `λ = -2` holding for all `x` (L87). -/
theorem powerTransform_neg_two_eq (x : ℝ) :
    powerTransform x (-2 : EReal) = 2 * (1 - 1 / (1 + x / 2)) := by
  rw [show (-2 : EReal) = ((-2 : ℝ) : EReal) by rw [EReal.coe_neg]; rfl,
    powerTransform_coe_neg_ne_neg_one (by norm_num) (by norm_num),
    show (-2 : ℝ) + 1 = -1 by norm_num, show 1 - x / (-2 : ℝ) = 1 + x / 2 by ring,
    Real.rpow_neg_one, one_div]; ring

/-- Special case `λ = -2` for `x ≠ -2` (L87). -/
theorem powerTransform_neg_two {x : ℝ} (hx : x ≠ -2) :
    powerTransform x (-2 : EReal) = 2 * x / (x + 2) := by
  rw [powerTransform_neg_two_eq, show 1 + x / 2 = (x + 2) / 2 by ring]
  have hx2 : x + 2 ≠ 0 := fun h ↦ hx (by linarith)
  field_simp [hx2]; ring

/-- Special case `λ = 2` holding for all `x` (L87). -/
theorem powerTransform_two_eq (x : ℝ) :
    powerTransform x (2 : EReal) = 2 * (1 / (1 - x / 2) - 1) := by
  rw [show (2 : EReal) = ((2 : ℝ) : EReal) from rfl,
    powerTransform_coe_pos_ne_one (by norm_num) (by norm_num),
    show 1 / (1 - (2 : ℝ)) = -1 by norm_num,
    show 1 + (1 - (2 : ℝ)) / 2 * x = 1 - x / 2 by ring, Real.rpow_neg_one, one_div]

/-- Special case `λ = 2` for `x ≠ 2` (L87). -/
theorem powerTransform_two {x : ℝ} (hx : x ≠ 2) :
    powerTransform x (2 : EReal) = 2 * x / (2 - x) := by
  rw [powerTransform_two_eq]
  field_simp [fun (h : 1 - x / 2 = 0) ↦ hx (by linarith),
    fun (h : 2 - x = 0) ↦ hx (by linarith)]; ring

/-- Special case `λ = -3/2` (L88). -/
theorem powerTransform_neg_three_halves (x : ℝ) :
    powerTransform x ((-3 / 2 : ℝ) : EReal) = 3 * (1 - 1 / Real.sqrt (1 + 2 * x / 3)) := by
  rw [powerTransform_coe_neg_ne_neg_one (by norm_num) (by norm_num),
    show (-3 / 2 : ℝ) + 1 = (-1 / 2 : ℝ) by norm_num,
    show 1 - x / (-3 / 2 : ℝ) = 1 + 2 * x / 3 by ring, rpow_neg_half_eq]; ring

/-- Special case `λ = 3/2` (L88). -/
theorem powerTransform_three_halves (x : ℝ) :
    powerTransform x ((3 / 2 : ℝ) : EReal) = (3 / 2 : ℝ) * (1 / (1 - x / 3) ^ 2 - 1) := by
  rw [powerTransform_coe_pos_ne_one (by norm_num) (by norm_num),
    show 1 / (1 - (3 / 2 : ℝ)) = (-2 : ℝ) by norm_num,
    show 1 + (1 - (3 / 2 : ℝ)) / (3 / 2 : ℝ) * x = 1 - x / 3 by ring, rpow_neg_two_eq]

/-- Special case `λ = -1/2` (L89). -/
theorem powerTransform_neg_one_half (x : ℝ) :
    powerTransform x ((-1 / 2 : ℝ) : EReal) = Real.sqrt (2 * x + 1) - 1 := by
  rw [powerTransform_coe_neg_ne_neg_one (by norm_num) (by norm_num),
    show (-1 / 2 : ℝ) + 1 = (1 / 2 : ℝ) by norm_num,
    show 1 - x / (-1 / 2 : ℝ) = 2 * x + 1 by ring, ← Real.sqrt_eq_rpow]; ring

/-- Special case `λ = 1/2` (L89). -/
theorem powerTransform_one_half (x : ℝ) :
    powerTransform x ((1 / 2 : ℝ) : EReal) = (1 / 2 : ℝ) * ((x + 1) ^ 2 - 1) := by
  rw [powerTransform_coe_pos_ne_one (by norm_num) (by norm_num),
    show 1 / (1 - (1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num,
    show 1 + (1 - (1 / 2 : ℝ)) / (1 / 2 : ℝ) * x = x + 1 by ring, Real.rpow_natCast]

/-! ### 2. Domain Structure, Zero Values, and Derivative Positivity -/

/-- Every parameter `λ : EReal` includes `x = 0` in `MemDomain`. -/
@[simp]
theorem memDomain_zero_left (lam : EReal) : MemDomain 0 lam := by
  induction lam using ereal_cases_elim with
  | hnegone => rw [memDomain_neg_one]; norm_num
  | hpos l hl0 hl1 => simp [hl0, hl1]
  | hneg l hl0 hln1 => simp [hl0, hln1]
  | _ => simp

/-- For every `λ : EReal`, `f(0, λ) = 0`. -/
@[simp]
theorem powerTransform_zero_left (lam : EReal) : powerTransform 0 lam = 0 := by
  induction lam using ereal_cases_elim with
  | hpos l hl0 hl1 => simp [hl0, hl1]
  | hneg l hl0 hln1 => simp [hl0, hln1]
  | _ => simp

/-- Equivalence `MemNonnegDom x lam ↔ 0 ≤ x ∧ MemDomain x lam`. -/
theorem memNonnegDom_iff_nonneg_and_memDomain {x : ℝ} {lam : EReal} :
    MemNonnegDom x lam ↔ 0 ≤ x ∧ MemDomain x lam := by
  rw [memNonnegDom_iff]
  induction lam using ereal_cases_elim with
  | htop => rw [nonnegUpperBound_top, memDomain_top, ← EReal.coe_one, EReal.coe_lt_coe_iff]
  | hbot | hone | hzero => simp [EReal.coe_lt_top x]
  | hnegone =>
    rw [nonnegUpperBound_of_le_one neg_one_le_one, memDomain_neg_one]
    exact ⟨fun ⟨h0, _⟩ ↦ ⟨h0, by linarith⟩, fun ⟨h0, _⟩ ↦ ⟨h0, EReal.coe_lt_top x⟩⟩
  | hpos l hl0 hl1 =>
    rw [memDomain_coe_pos_ne_one hl0 hl1]
    rcases lt_or_gt_of_ne hl1 with hlt | hgt
    · rw [nonnegUpperBound_of_le_one (by rw [← EReal.coe_one, EReal.coe_le_coe_iff]; exact hlt.le)]
      exact ⟨fun ⟨h0, _⟩ ↦ ⟨h0, by nlinarith [div_pos (by linarith : 0 < 1 - l) hl0]⟩,
        fun ⟨h0, _⟩ ↦ ⟨h0, EReal.coe_lt_top x⟩⟩
    · rw [nonnegUpperBound_of_one_lt_coe hgt, EReal.coe_lt_coe_iff]
      have hl1_pos : 0 < l - 1 := by linarith
      have heq : 1 + (1 - l) / l * x = ((l - 1) / l) * (l / (l - 1) - x) := by
        field_simp [hl0.ne', hl1_pos.ne']; ring
      have hcoef : 0 < (l - 1) / l := div_pos hl1_pos hl0
      exact ⟨fun ⟨h0, hx⟩ ↦ ⟨h0, heq ▸ mul_pos hcoef (sub_pos.mpr hx)⟩,
        fun ⟨h0, hp⟩ ↦ ⟨h0, by rw [heq] at hp; nlinarith⟩⟩
  | hneg l hl0 hln1 =>
    rw [nonnegUpperBound_of_le_one (by rw [← EReal.coe_one, EReal.coe_le_coe_iff]; linarith),
      memDomain_coe_neg_ne_neg_one hl0 hln1]
    exact ⟨fun ⟨h0, _⟩ ↦ ⟨h0, by linarith [div_nonpos_of_nonneg_of_nonpos h0 hl0.le]⟩,
      fun ⟨h0, _⟩ ↦ ⟨h0, EReal.coe_lt_top x⟩⟩

/-- Every parameter `λ : EReal` includes `x = 0` in `MemNonnegDom`. -/
theorem memNonnegDom_zero_left (lam : EReal) : MemNonnegDom 0 lam :=
  memNonnegDom_iff_nonneg_and_memDomain.mpr ⟨le_rfl, memDomain_zero_left lam⟩

/-- Any element of `MemNonnegDom` lies in `MemDomain`. -/
theorem memDomain_of_memNonnegDom {x : ℝ} {lam : EReal} (hx : MemNonnegDom x lam) :
    MemDomain x lam := (memNonnegDom_iff_nonneg_and_memDomain.mp hx).2

private lemma memDomain_set_eq (lam : EReal) :
    ({x : ℝ | MemDomain x lam} = Set.univ) ∨
      (∃ b : ℝ, {x : ℝ | MemDomain x lam} = Set.Iio b) ∨
      (∃ a : ℝ, {x : ℝ | MemDomain x lam} = Set.Ioi a) := by
  induction lam using ereal_cases_elim with
  | htop => exact Or.inr (Or.inl ⟨1, by ext x; simp⟩)
  | hbot | hone | hzero => exact Or.inl (by ext x; simp)
  | hnegone => exact Or.inr (Or.inr ⟨-1, by ext x; simp⟩)
  | hpos l hl0 hl1 =>
    rcases lt_or_gt_of_ne hl1 with hlt | hgt
    · refine Or.inr (Or.inr ⟨-(l / (1 - l)), Set.ext fun x ↦ ?_⟩)
      change MemDomain x (l : EReal) ↔ x ∈ Ioi (-(l / (1 - l)))
      rw [memDomain_coe_pos_ne_one hl0 hl1, mem_Ioi]
      have hp : 0 < (1 - l) / l := div_pos (by linarith) hl0
      rw [show 1 + (1 - l) / l * x = ((1 - l) / l) * (x - -(l / (1 - l))) by
        field_simp [hl0.ne', (show 1 - l ≠ 0 by linarith)]; ring]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos hp (sub_pos.mpr h)⟩
    · refine Or.inr (Or.inl ⟨l / (l - 1), Set.ext fun x ↦ ?_⟩)
      change MemDomain x (l : EReal) ↔ x ∈ Iio (l / (l - 1))
      rw [memDomain_coe_pos_ne_one hl0 hl1, mem_Iio]
      have hp : 0 < (l - 1) / l := div_pos (by linarith) hl0
      rw [show 1 + (1 - l) / l * x = ((l - 1) / l) * (l / (l - 1) - x) by
        field_simp [hl0.ne', (show l - 1 ≠ 0 by linarith)]; ring]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos hp (sub_pos.mpr h)⟩
  | hneg l hl0 hln1 =>
    refine Or.inr (Or.inr ⟨l, Set.ext fun x ↦ ?_⟩)
    change MemDomain x (l : EReal) ↔ x ∈ Ioi l
    rw [memDomain_coe_neg_ne_neg_one hl0 hln1, mem_Ioi]
    have hp : 0 < -l⁻¹ := neg_pos.mpr (inv_lt_zero.mpr hl0)
    rw [show 1 - x / l = (-l⁻¹) * (x - l) by field_simp [hl0.ne]; ring]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos hp (sub_pos.mpr h)⟩

/-- `{x | MemDomain x lam}` is open in `ℝ`. -/
theorem isOpen_memDomain (lam : EReal) : IsOpen {x : ℝ | MemDomain x lam} := by
  rcases memDomain_set_eq lam with h | ⟨b, h⟩ | ⟨a, h⟩ <;> rw [h]
  exacts [isOpen_univ, isOpen_Iio, isOpen_Ioi]

/-- `{x | MemDomain x lam}` is convex in `ℝ`. -/
theorem convex_memDomain (lam : EReal) : Convex ℝ {x : ℝ | MemDomain x lam} := by
  rcases memDomain_set_eq lam with h | ⟨b, h⟩ | ⟨a, h⟩ <;> rw [h]
  exacts [convex_univ, convex_Iio b, convex_Ioi a]

/-- `{x | MemNonnegDom x lam}` is convex in `ℝ`. -/
theorem convex_memNonnegDom (lam : EReal) : Convex ℝ {x : ℝ | MemNonnegDom x lam} := by
  rw [show {x : ℝ | MemNonnegDom x lam} = Set.Ici (0 : ℝ) ∩ {x : ℝ | MemDomain x lam} by
    ext x; exact memNonnegDom_iff_nonneg_and_memDomain]
  exact (convex_Ici 0).inter (convex_memDomain lam)

/-- The derivative `powerTransformDeriv x lam` is strictly positive on `MemDomain`. -/
theorem powerTransformDeriv_pos {x : ℝ} {lam : EReal} (hx : MemDomain x lam) :
    0 < powerTransformDeriv x lam := by
  induction lam using ereal_cases_elim with
  | htop => simp only [memDomain_top] at hx; simp [sub_pos.mpr hx]
  | hbot | hone => simp [Real.exp_pos]
  | hzero => simp
  | hnegone => simp only [memDomain_neg_one] at hx; simp; linarith
  | hpos l hl0 hl1 =>
    rw [memDomain_coe_pos_ne_one hl0 hl1] at hx
    rw [powerTransformDeriv_coe_pos_ne_one hl0 hl1]; exact Real.rpow_pos_of_pos hx _
  | hneg l hl0 hln1 =>
    rw [memDomain_coe_neg_ne_neg_one hl0 hln1] at hx
    rw [powerTransformDeriv_coe_neg_ne_neg_one hl0 hln1]; exact Real.rpow_pos_of_pos hx _

/-- At `x = 0`, `powerTransformDeriv 0 lam = 1`. -/
@[simp]
theorem powerTransformDeriv_zero_left (lam : EReal) : powerTransformDeriv 0 lam = 1 := by
  induction lam using ereal_cases_elim with
  | hpos l hl0 hl1 => simp [hl0, hl1]
  | hneg l hl0 hln1 => simp [hl0, hln1]
  | _ => simp

/-! ### 3. First and Second Derivatives, Sign at Zero, and Curvature -/

/-- Sign of `λ ∈ [-∞, +∞]` in `{-1, 0, 1}`. -/
@[nolint defsWithUnderscore]
def erealSign (lam : EReal) : ℝ := if 0 < lam then 1 else if lam < 0 then -1 else 0

/-- Definitional unfolding of `erealSign`. -/
theorem erealSign_def (lam : EReal) :
    erealSign lam = if 0 < lam then 1 else if lam < 0 then -1 else 0 := by rfl

theorem erealSign_top : erealSign ⊤ = 1 := by simp [erealSign_def]
theorem erealSign_bot : erealSign ⊥ = -1 := by simp [erealSign_def]
@[simp] theorem erealSign_zero : erealSign 0 = 0 := by simp [erealSign_def]
@[simp] theorem erealSign_of_pos {lam : EReal} (h : 0 < lam) : erealSign lam = 1 := by
  simp [erealSign_def, h]
@[simp] theorem erealSign_of_neg {lam : EReal} (h : lam < 0) : erealSign lam = -1 := by
  simp [erealSign_def, h.not_gt, h]

@[simp]
theorem erealSign_neg (lam : EReal) : erealSign (-lam) = -erealSign lam := by
  rcases lt_trichotomy lam 0 with h | rfl | h
  · rw [erealSign_of_neg h, erealSign_of_pos (EReal.neg_pos.mpr h)]; ring
  · simp
  · rw [erealSign_of_pos h, erealSign_of_neg (by simpa using EReal.neg_lt_neg_iff.mpr h)]

@[simp]
theorem erealSign_coe (l : ℝ) : erealSign (l : EReal) = Real.sign l := by
  rcases lt_trichotomy l 0 with h | rfl | h
  · simp [show (l : EReal) < 0 by rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact h,
      Real.sign_of_neg h]
  · simp
  · simp [show (0 : EReal) < (l : EReal) by rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact h,
      Real.sign_of_pos h]

/-- Second derivative `∂²_x f(x, λ)` on `MemDomain`. -/
@[nolint defsWithUnderscore]
def powerTransformSecondDeriv (x : ℝ) (lam : EReal) : ℝ :=
  if lam = ⊤ then ((1 - x) ^ 2)⁻¹
  else if lam = ⊥ then -Real.exp (-x)
  else
    let l := lam.toReal
    if l = 1 then Real.exp x
    else if 0 < l then (1 + (1 - l) / l * x) ^ ((2 * l - 1) / (1 - l))
    else if l = 0 then 0
    else if l = -1 then -((1 + x) ^ 2)⁻¹
    else -(1 - x / l) ^ (l - 1)

/-- Definitional unfolding of `powerTransformSecondDeriv`. -/
theorem powerTransformSecondDeriv_def (x : ℝ) (lam : EReal) :
    powerTransformSecondDeriv x lam =
      if lam = ⊤ then ((1 - x) ^ 2)⁻¹
      else if lam = ⊥ then -Real.exp (-x)
      else
        let l := lam.toReal
        if l = 1 then Real.exp x
        else if 0 < l then (1 + (1 - l) / l * x) ^ ((2 * l - 1) / (1 - l))
        else if l = 0 then 0
        else if l = -1 then -((1 + x) ^ 2)⁻¹
        else -(1 - x / l) ^ (l - 1) := by rfl

@[simp] theorem powerTransformSecondDeriv_top (x : ℝ) :
    powerTransformSecondDeriv x ⊤ = ((1 - x) ^ 2)⁻¹ := by simp [powerTransformSecondDeriv_def]
@[simp] theorem powerTransformSecondDeriv_bot (x : ℝ) :
    powerTransformSecondDeriv x ⊥ = -Real.exp (-x) := by simp [powerTransformSecondDeriv_def]
@[simp] theorem powerTransformSecondDeriv_one (x : ℝ) :
    powerTransformSecondDeriv x (1 : EReal) = Real.exp x := by
  simp [powerTransformSecondDeriv_def, one_ne_top, one_ne_bot]
@[simp] theorem powerTransformSecondDeriv_zero (x : ℝ) :
    powerTransformSecondDeriv x (0 : EReal) = 0 := by simp [powerTransformSecondDeriv_def]
@[simp] theorem powerTransformSecondDeriv_neg_one (x : ℝ) :
    powerTransformSecondDeriv x (-1 : EReal) = -((1 + x) ^ 2)⁻¹ := by
  rw [powerTransformSecondDeriv_def]; simp [one_ne_top, one_ne_bot]; norm_num
@[simp] theorem powerTransformSecondDeriv_coe_pos_ne_one {l : ℝ} (hl0 : 0 < l) (hl1 : l ≠ 1)
    (x : ℝ) : powerTransformSecondDeriv x (l : EReal) =
      (1 + (1 - l) / l * x) ^ ((2 * l - 1) / (1 - l)) := by
  simp [powerTransformSecondDeriv_def, EReal.coe_ne_top l, EReal.coe_ne_bot l, hl1, hl0]
@[simp] theorem powerTransformSecondDeriv_coe_neg_ne_neg_one {l : ℝ} (hl0 : l < 0) (hl1 : l ≠ -1)
    (x : ℝ) : powerTransformSecondDeriv x (l : EReal) = -(1 - x / l) ^ (l - 1) := by
  simp [powerTransformSecondDeriv_def, EReal.coe_ne_top l, EReal.coe_ne_bot l,
    hl0.ne, (by linarith : l ≠ 1), hl0.not_gt, hl1]

/-- At `x = 0`, `powerTransformSecondDeriv 0 lam = erealSign lam`. -/
@[simp]
theorem powerTransformSecondDeriv_zero_left (lam : EReal) :
    powerTransformSecondDeriv 0 lam = erealSign lam := by
  induction lam using ereal_cases_elim with
  | hone => rw [powerTransformSecondDeriv_one, ← EReal.coe_one, erealSign_coe]; norm_num
  | hnegone =>
    rw [powerTransformSecondDeriv_neg_one, ← coe_neg_one, erealSign_coe,
      Real.sign_of_neg (by norm_num)]; norm_num
  | hpos l hl0 hl1 => simp [hl0, hl1]
  | hneg l hl0 hln1 => simp [hl0, hln1]
  | _ => simp

private lemma hasDerivAt_linear_rpow (a p x : ℝ) (hx : 0 < 1 + a * x) :
    HasDerivAt (fun z ↦ (1 + a * z) ^ p) (a * p * (1 + a * x) ^ (p - 1)) x := by
  refine ((((hasDerivAt_id' x).const_mul a).const_add 1).rpow_const (Or.inl hx.ne')).congr_deriv ?_
  ring

/-- `powerTransform` has derivative `powerTransformDeriv` everywhere on `MemDomain`. -/
theorem hasDerivAt_powerTransform {x : ℝ} {lam : EReal} (hx : MemDomain x lam) :
    HasDerivAt (fun z ↦ powerTransform z lam) (powerTransformDeriv x lam) x := by
  induction lam using ereal_cases_elim with
  | htop =>
    simp only [memDomain_top] at hx
    simp_rw [powerTransform_top, powerTransformDeriv_top]
    exact ((((hasDerivAt_id' x).const_sub 1).log (by linarith)).fun_neg).congr_deriv (by ring)
  | hbot =>
    simp_rw [powerTransform_bot, powerTransformDeriv_bot]
    simpa using ((hasDerivAt_id' x).neg.exp).const_sub (1 : ℝ)
  | hone =>
    simp_rw [powerTransform_one, powerTransformDeriv_one]
    simpa using (Real.hasDerivAt_exp x).sub_const 1
  | hzero => simp_rw [powerTransform_zero_param, powerTransformDeriv_zero]; exact hasDerivAt_id' x
  | hnegone =>
    simp only [memDomain_neg_one] at hx
    simp_rw [powerTransform_neg_one, powerTransformDeriv_neg_one]
    exact (((hasDerivAt_id' x).const_add 1).log (by linarith)).congr_deriv (by ring)
  | hpos l hl0 hl1 =>
    rw [memDomain_coe_pos_ne_one hl0 hl1] at hx
    rw [show (fun z ↦ powerTransform z (l : EReal)) =
      fun z ↦ l * ((1 + (1 - l) / l * z) ^ (1 / (1 - l)) - 1) from
      funext (powerTransform_coe_pos_ne_one hl0 hl1), powerTransformDeriv_coe_pos_ne_one hl0 hl1]
    refine (((hasDerivAt_linear_rpow ((1 - l) / l) (1 / (1 - l)) x hx).sub_const 1).const_mul
      l).congr_deriv ?_
    have hne : 1 - l ≠ 0 := sub_ne_zero.mpr hl1.symm
    rw [show 1 / (1 - l) - 1 = l / (1 - l) by field_simp [hne]; ring]
    field_simp [hl0.ne', hne]
  | hneg l hl0 hln1 =>
    rw [memDomain_coe_neg_ne_neg_one hl0 hln1] at hx
    rw [show (fun z ↦ powerTransform z (l : EReal)) =
      fun z ↦ -(l / (l + 1)) * ((1 + (-l⁻¹) * z) ^ (l + 1) - 1) from by
        ext z; rw [powerTransform_coe_neg_ne_neg_one hl0 hln1]; ring_nf,
      powerTransformDeriv_coe_neg_ne_neg_one hl0 hln1]
    have hx' : 0 < 1 + (-l⁻¹) * x := by convert hx using 1; ring
    refine (((hasDerivAt_linear_rpow (-l⁻¹) (l + 1) x hx').sub_const 1).const_mul
      (-(l / (l + 1)))).congr_deriv ?_
    have hl1 : l + 1 ≠ 0 := fun h ↦ hln1 (by linarith)
    rw [show l + 1 - 1 = l by ring, show 1 + (-l⁻¹) * x = 1 - x / l by ring]
    field_simp [hl0.ne, hl1]

/-- Derivative equality `deriv (fun z ↦ powerTransform z lam) x = powerTransformDeriv x lam`. -/
theorem deriv_powerTransform {x : ℝ} {lam : EReal} (hx : MemDomain x lam) :
    deriv (fun z ↦ powerTransform z lam) x = powerTransformDeriv x lam :=
  (hasDerivAt_powerTransform hx).deriv

/-- Differentiability of `powerTransform` on `MemDomain`. -/
theorem differentiableAt_powerTransform {x : ℝ} {lam : EReal} (hx : MemDomain x lam) :
    DifferentiableAt ℝ (fun z ↦ powerTransform z lam) x :=
  (hasDerivAt_powerTransform hx).differentiableAt

/-- Continuity of `powerTransform` on `{x | MemDomain x lam}`. -/
theorem continuousOn_powerTransform_memDomain (lam : EReal) :
    ContinuousOn (fun z ↦ powerTransform z lam) {x | MemDomain x lam} :=
  fun _ hx ↦ (hasDerivAt_powerTransform hx).continuousAt.continuousWithinAt

/-- `powerTransformDeriv` has derivative `powerTransformSecondDeriv` on `MemDomain`. -/
theorem hasDerivAt_powerTransformDeriv {x : ℝ} {lam : EReal} (hx : MemDomain x lam) :
    HasDerivAt (fun z ↦ powerTransformDeriv z lam) (powerTransformSecondDeriv x lam) x := by
  induction lam using ereal_cases_elim with
  | htop =>
    simp only [memDomain_top] at hx
    simp_rw [powerTransformDeriv_top, powerTransformSecondDeriv_top]
    exact (((hasDerivAt_id' x).const_sub 1).fun_inv (by linarith)).congr_deriv (by ring)
  | hbot =>
    simp_rw [powerTransformDeriv_bot, powerTransformSecondDeriv_bot]
    simpa using (hasDerivAt_id' x).neg.exp
  | hone =>
    simp_rw [powerTransformDeriv_one, powerTransformSecondDeriv_one]; exact Real.hasDerivAt_exp x
  | hzero =>
    simp_rw [powerTransformDeriv_zero, powerTransformSecondDeriv_zero]; exact hasDerivAt_const x 1
  | hnegone =>
    simp only [memDomain_neg_one] at hx
    simp_rw [powerTransformDeriv_neg_one, powerTransformSecondDeriv_neg_one]
    exact (((hasDerivAt_id' x).const_add 1).fun_inv (by linarith)).congr_deriv (by ring)
  | hpos l hl0 hl1 =>
    rw [memDomain_coe_pos_ne_one hl0 hl1] at hx
    rw [show (fun z ↦ powerTransformDeriv z (l : EReal)) =
      fun z ↦ (1 + (1 - l) / l * z) ^ (l / (1 - l)) from
      funext (powerTransformDeriv_coe_pos_ne_one hl0 hl1),
      powerTransformSecondDeriv_coe_pos_ne_one hl0 hl1]
    refine (hasDerivAt_linear_rpow ((1 - l) / l) (l / (1 - l)) x hx).congr_deriv ?_
    have hne : 1 - l ≠ 0 := sub_ne_zero.mpr hl1.symm
    rw [show l / (1 - l) - 1 = (2 * l - 1) / (1 - l) by field_simp [hne]; ring]
    field_simp [hl0.ne', hne]
  | hneg l hl0 hln1 =>
    rw [memDomain_coe_neg_ne_neg_one hl0 hln1] at hx
    rw [show (fun z ↦ powerTransformDeriv z (l : EReal)) = fun z ↦ (1 + (-l⁻¹) * z) ^ l from by
        ext z; rw [powerTransformDeriv_coe_neg_ne_neg_one hl0 hln1]; ring_nf,
      powerTransformSecondDeriv_coe_neg_ne_neg_one hl0 hln1]
    have hx' : 0 < 1 + (-l⁻¹) * x := by convert hx using 1; ring
    refine (hasDerivAt_linear_rpow (-l⁻¹) l x hx').congr_deriv ?_
    rw [show 1 + (-l⁻¹) * x = 1 - x / l by ring]
    field_simp [hl0.ne]

/-- On `MemDomain`, the second derivative of `powerTransform` equals `powerTransformSecondDeriv`. -/
theorem secondDeriv_powerTransform {x : ℝ} {lam : EReal} (hx : MemDomain x lam) :
    deriv (deriv (fun z ↦ powerTransform z lam)) x = powerTransformSecondDeriv x lam := by
  have heq : deriv (fun t ↦ powerTransform t lam) =ᶠ[𝓝 x]
      fun z ↦ powerTransformDeriv z lam := by
    filter_upwards [(isOpen_memDomain lam).mem_nhds hx] with z hz
    exact deriv_powerTransform hz
  rw [heq.deriv_eq, (hasDerivAt_powerTransformDeriv hx).deriv]

private lemma powerTransformSecondDeriv_pos {x : ℝ} {lam : EReal}
    (hlam : (0 : EReal) < lam) (hx : MemDomain x lam) : 0 < powerTransformSecondDeriv x lam := by
  induction lam using EReal.rec with
  | bot => simp at hlam
  | top => simp only [memDomain_top] at hx; simp [sq_pos_of_pos (sub_pos.mpr hx)]
  | coe l =>
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlam
    by_cases hl1 : l = 1
    · subst hl1; simp [Real.exp_pos]
    · rw [memDomain_coe_pos_ne_one hlam hl1] at hx
      rw [powerTransformSecondDeriv_coe_pos_ne_one hlam hl1]; exact Real.rpow_pos_of_pos hx _

private lemma powerTransformSecondDeriv_neg {x : ℝ} {lam : EReal}
    (hlam : lam < (0 : EReal)) (hx : MemDomain x lam) : powerTransformSecondDeriv x lam < 0 := by
  induction lam using EReal.rec with
  | bot => simp [Real.exp_pos]
  | top => simp at hlam
  | coe l =>
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlam
    by_cases hln1 : l = -1
    · subst hln1; rw [coe_neg_one] at hx ⊢; simp only [memDomain_neg_one] at hx
      rw [powerTransformSecondDeriv_neg_one, neg_lt_zero, inv_pos]
      exact sq_pos_of_pos (by linarith)
    · rw [memDomain_coe_neg_ne_neg_one hlam hln1] at hx
      rw [powerTransformSecondDeriv_coe_neg_ne_neg_one hlam hln1, neg_lt_zero]
      exact Real.rpow_pos_of_pos hx _

/-- `powerTransform · lam` is strictly increasing on `{x | MemDomain x lam}`. -/
theorem strictMonoOn_powerTransform (lam : EReal) :
    StrictMonoOn (fun x ↦ powerTransform x lam) {x | MemDomain x lam} := by
  refine strictMonoOn_of_deriv_pos (convex_memDomain lam)
    (continuousOn_powerTransform_memDomain lam) fun x hx ↦ ?_
  rw [(isOpen_memDomain lam).interior_eq] at hx
  rw [deriv_powerTransform hx]; exact powerTransformDeriv_pos hx

/-- `powerTransform · lam` is strictly increasing on `{x | MemNonnegDom x lam}`. -/
theorem strictMonoOn_powerTransform_nonneg (lam : EReal) :
    StrictMonoOn (fun x ↦ powerTransform x lam) {x | MemNonnegDom x lam} :=
  (strictMonoOn_powerTransform lam).mono fun _ hx ↦ memDomain_of_memNonnegDom hx

/-- `powerTransform x lam ≥ 0` on `MemNonnegDom x lam`. -/
theorem powerTransform_nonneg_of_memNonnegDom {x : ℝ} {lam : EReal}
    (hx : MemNonnegDom x lam) : 0 ≤ powerTransform x lam := by
  rcases eq_or_lt_of_le (memNonnegDom_iff x lam |>.mp hx).1 with rfl | hpos
  · simp
  · exact ((strictMonoOn_powerTransform_nonneg lam) (memNonnegDom_zero_left lam) hx hpos).le.trans'
      (by simp)

/-- `powerTransform x lam > 0` for `0 < x` in `MemDomain x lam`. -/
theorem powerTransform_pos_of_pos {x : ℝ} {lam : EReal}
    (hx0 : 0 < x) (hx : MemDomain x lam) : 0 < powerTransform x lam := by
  simpa using (strictMonoOn_powerTransform lam) (memDomain_zero_left lam) hx hx0

/-- `powerTransform · lam` is strictly convex on `{x | MemDomain x lam}` when `0 < lam`. -/
theorem strictConvexOn_powerTransform {lam : EReal} (hlam : (0 : EReal) < lam) :
    StrictConvexOn ℝ {x | MemDomain x lam} (fun x ↦ powerTransform x lam) := by
  refine strictConvexOn_of_deriv2_pos' (convex_memDomain lam)
    (continuousOn_powerTransform_memDomain lam) fun x hx ↦ ?_
  change 0 < deriv (deriv (fun z ↦ powerTransform z lam)) x
  rw [secondDeriv_powerTransform hx]; exact powerTransformSecondDeriv_pos hlam hx

/-- `powerTransform · lam` is convex on `{x | MemDomain x lam}` when `0 ≤ lam`. -/
theorem convexOn_powerTransform {lam : EReal} (hlam : (0 : EReal) ≤ lam) :
    ConvexOn ℝ {x | MemDomain x lam} (fun x ↦ powerTransform x lam) := by
  rcases eq_or_lt_of_le hlam with rfl | hlt
  · exact (convexOn_id (convex_memDomain 0)).congr fun _ _ ↦ (powerTransform_zero_param _).symm
  · exact (strictConvexOn_powerTransform hlt).convexOn

/-- `powerTransform · lam` is strictly concave on `{x | MemDomain x lam}` when `lam < 0`. -/
theorem strictConcaveOn_powerTransform {lam : EReal} (hlam : lam < (0 : EReal)) :
    StrictConcaveOn ℝ {x | MemDomain x lam} (fun x ↦ powerTransform x lam) := by
  refine strictConcaveOn_of_deriv2_neg' (convex_memDomain lam)
    (continuousOn_powerTransform_memDomain lam) fun x hx ↦ ?_
  change deriv (deriv (fun z ↦ powerTransform z lam)) x < 0
  rw [secondDeriv_powerTransform hx]; exact powerTransformSecondDeriv_neg hlam hx

/-- `powerTransform · lam` is concave on `{x | MemDomain x lam}` when `lam ≤ 0`. -/
theorem concaveOn_powerTransform {lam : EReal} (hlam : lam ≤ (0 : EReal)) :
    ConcaveOn ℝ {x | MemDomain x lam} (fun x ↦ powerTransform x lam) := by
  rcases eq_or_lt_of_le hlam with rfl | hlt
  · exact (concaveOn_id (convex_memDomain 0)).congr fun _ _ ↦ (powerTransform_zero_param _).symm
  · exact (strictConcaveOn_powerTransform hlt).concaveOn

/-! ### 4. Self-Inverse Property and Domain/Range Bijections (Equation 7) -/

/-- `powerTransform x lam` belongs to `MemDomain · (-lam)` whenever `MemDomain x lam`. -/
theorem memDomain_powerTransform_neg {x : ℝ} {lam : EReal} (hx : MemDomain x lam) :
    MemDomain (powerTransform x lam) (-lam) := by
  induction lam using ereal_cases_elim with
  | hbot | hone => simp [Real.exp_pos]
  | hpos l hl0 hl1 =>
    rw [memDomain_coe_pos_ne_one hl0 hl1] at hx
    rw [powerTransform_coe_pos_ne_one hl0 hl1, ← EReal.coe_neg,
      memDomain_coe_neg_ne_neg_one (neg_lt_zero.mpr hl0) (fun h ↦ hl1 (by linarith)),
      show 1 - l * ((1 + (1 - l) / l * x) ^ (1 / (1 - l)) - 1) / -l =
        (1 + (1 - l) / l * x) ^ (1 / (1 - l)) by field_simp [hl0.ne']; ring]
    exact Real.rpow_pos_of_pos hx _
  | hneg l hl0 hln1 =>
    rw [memDomain_coe_neg_ne_neg_one hl0 hln1] at hx
    rw [powerTransform_coe_neg_ne_neg_one hl0 hln1, ← EReal.coe_neg,
      memDomain_coe_pos_ne_one (neg_pos.mpr hl0) (fun h ↦ hln1 (by linarith))]
    have hl1 : l + 1 ≠ 0 := fun h ↦ hln1 (by linarith)
    rw [show 1 + (1 - -l) / -l * (-(l / (l + 1)) * ((1 - x / l) ^ (l + 1) - 1)) =
      (1 - x / l) ^ (l + 1) by field_simp [hl0.ne, hl1]; ring]
    exact Real.rpow_pos_of_pos hx _
  | _ => simp

/-- Self-inverse identity: `f(f(x, λ), -λ) = x` on `MemDomain x λ` (L101). -/
theorem powerTransform_powerTransform_neg {x : ℝ} {lam : EReal} (hx : MemDomain x lam) :
    powerTransform (powerTransform x lam) (-lam) = x := by
  induction lam using ereal_cases_elim with
  | htop => simp only [memDomain_top] at hx; simp [Real.exp_log (sub_pos.mpr hx)]
  | hbot => simp [show 1 - (1 - Real.exp (-x)) = Real.exp (-x) by ring]
  | hone => simp [show 1 + (Real.exp x - 1) = Real.exp x by ring]
  | hzero => simp
  | hnegone => simp only [memDomain_neg_one] at hx; simp [Real.exp_log (by linarith : 0 < 1 + x)]
  | hpos l hl0 hl1 =>
    rw [memDomain_coe_pos_ne_one hl0 hl1] at hx
    rw [powerTransform_coe_pos_ne_one hl0 hl1, ← EReal.coe_neg,
      powerTransform_coe_neg_ne_neg_one (neg_lt_zero.mpr hl0) (fun h ↦ hl1 (by linarith))]
    have hne : 1 - l ≠ 0 := sub_ne_zero.mpr hl1.symm
    rw [show 1 - l * ((1 + (1 - l) / l * x) ^ (1 / (1 - l)) - 1) / -l =
        (1 + (1 - l) / l * x) ^ (1 / (1 - l)) by field_simp [hl0.ne']; ring,
      show -l + 1 = 1 - l by ring, ← Real.rpow_mul hx.le, one_div_mul_cancel hne, Real.rpow_one]
    field_simp [hl0.ne', hne]; ring
  | hneg l hl0 hln1 =>
    rw [memDomain_coe_neg_ne_neg_one hl0 hln1] at hx
    rw [powerTransform_coe_neg_ne_neg_one hl0 hln1, ← EReal.coe_neg,
      powerTransform_coe_pos_ne_one (neg_pos.mpr hl0) (fun h ↦ hln1 (by linarith))]
    have hl1 : l + 1 ≠ 0 := fun h ↦ hln1 (by linarith)
    rw [show 1 + (1 - -l) / -l * (-(l / (l + 1)) * ((1 - x / l) ^ (l + 1) - 1)) =
        (1 - x / l) ^ (l + 1) by field_simp [hl0.ne, hl1]; ring,
      show 1 / (1 - -l) = 1 / (l + 1) by ring, ← Real.rpow_mul hx.le,
      mul_one_div_cancel hl1, Real.rpow_one]
    field_simp [hl0.ne, hl1]; ring

/-- `f(·, λ)` is a bijection from `{x | MemDomain x λ}` onto `{y | MemDomain y (-λ)}`. -/
theorem bijOn_powerTransform_memDomain (lam : EReal) :
    Set.BijOn (fun x ↦ powerTransform x lam) {x | MemDomain x lam} {y | MemDomain y (-lam)} :=
  ⟨fun _ hx ↦ memDomain_powerTransform_neg hx, (strictMonoOn_powerTransform lam).injOn,
    fun y hy ↦ ⟨powerTransform y (-lam), by simpa using memDomain_powerTransform_neg hy,
      by simpa using powerTransform_powerTransform_neg hy⟩⟩

/-- `MemNonnegDom x lam` maps into `MemNonnegDom (powerTransform x lam) (-lam)`. -/
theorem memNonnegDom_powerTransform_neg {x : ℝ} {lam : EReal} (hx : MemNonnegDom x lam) :
    MemNonnegDom (powerTransform x lam) (-lam) :=
  memNonnegDom_iff_nonneg_and_memDomain.mpr
    ⟨powerTransform_nonneg_of_memNonnegDom hx,
      memDomain_powerTransform_neg (memDomain_of_memNonnegDom hx)⟩

/-- On `MemDomain x lam`, `MemNonnegDom (powerTransform x lam) (-lam) ↔ MemNonnegDom x lam`. -/
theorem memNonnegDom_powerTransform_neg_iff {x : ℝ} {lam : EReal} (hx : MemDomain x lam) :
    MemNonnegDom (powerTransform x lam) (-lam) ↔ MemNonnegDom x lam := by
  refine ⟨fun h ↦ ?_, memNonnegDom_powerTransform_neg⟩
  simpa [powerTransform_powerTransform_neg hx] using memNonnegDom_powerTransform_neg h

/-- `f(·, λ)` is a bijection from `{x | MemNonnegDom x λ}` onto `{y | MemNonnegDom y (-λ)}`. -/
theorem bijOn_powerTransform_memNonnegDom (lam : EReal) :
    Set.BijOn (fun x ↦ powerTransform x lam)
      {x | MemNonnegDom x lam} {y | MemNonnegDom y (-lam)} :=
  ⟨fun _ hx ↦ memNonnegDom_powerTransform_neg hx,
    (strictMonoOn_powerTransform_nonneg lam).injOn,
    fun y hy ↦ ⟨powerTransform y (-lam), by simpa using memNonnegDom_powerTransform_neg hy,
      by simpa using powerTransform_powerTransform_neg (memDomain_of_memNonnegDom hy)⟩⟩

/-- Explicit Equation (7) range upper bound for `-1 ≤ λ`. -/
theorem nonnegUpperBound_neg_of_neg_one_le {lam : EReal} (hlam : (-1 : EReal) ≤ lam) :
    nonnegUpperBound (-lam) = ⊤ :=
  nonnegUpperBound_of_le_one (by simpa using EReal.neg_le_neg_iff.mpr hlam)

/-- Explicit Equation (7) range upper bound for finite `l < -1`. -/
theorem nonnegUpperBound_neg_coe_of_lt_neg_one {l : ℝ} (hl : l < -1) :
    nonnegUpperBound (-(l : EReal)) = ((l / (l + 1) : ℝ) : EReal) := by
  rw [← EReal.coe_neg, nonnegUpperBound_of_one_lt_coe (by linarith)]
  congr 1; field_simp [show -l - 1 ≠ 0 by linarith, show l + 1 ≠ 0 by linarith]; ring

/-- Explicit Equation (7) range upper bound for `λ = -∞`. -/
theorem nonnegUpperBound_neg_bot : nonnegUpperBound (-⊥) = (1 : EReal) := by
  rw [EReal.neg_bot, nonnegUpperBound_top]

/-! ### 5. Zero-Point Derivatives and Inverse Erratum / Repair -/

/-- At `x = 0`, `∂_x f(0, λ) = 1` for all `λ : EReal` (L101). -/
@[simp]
theorem deriv_powerTransform_zero (lam : EReal) :
    deriv (fun x ↦ powerTransform x lam) 0 = 1 := by
  rw [deriv_powerTransform (memDomain_zero_left lam), powerTransformDeriv_zero_left]

/-- `powerTransformDeriv · lam` has derivative `erealSign lam` at `x = 0`. -/
theorem hasDerivAt_powerTransformDeriv_zero (lam : EReal) :
    HasDerivAt (fun x ↦ powerTransformDeriv x lam) (erealSign lam) 0 := by
  simpa using hasDerivAt_powerTransformDeriv (memDomain_zero_left lam)

/-- At `x = 0`, `∂²_x f(0, λ) = erealSign lam` for all `λ : EReal` (L101). -/
@[simp]
theorem secondDeriv_powerTransform_zero (lam : EReal) :
    deriv (deriv (fun x ↦ powerTransform x lam)) 0 = erealSign lam := by
  rw [secondDeriv_powerTransform (memDomain_zero_left lam), powerTransformSecondDeriv_zero_left]

/-- Counterexample (L101): `(f⁻¹)''(0, λ) ≠ sign(λ)` in general (witness `λ = 1`). -/
theorem not_secondDeriv_inverse_eq_sign :
    ∃ lam : EReal, deriv (deriv (fun x ↦ powerTransform x (-lam))) 0 ≠ erealSign lam := by
  refine ⟨(1 : EReal), ?_⟩
  rw [secondDeriv_powerTransform_zero, erealSign_neg, ← EReal.coe_one, erealSign_coe]
  norm_num

/-- Sharp repair (L101): `(f⁻¹)'(0, λ) = 1` for all `λ : EReal`. -/
theorem deriv_inverse_zero_eq_one (lam : EReal) :
    deriv (fun x ↦ powerTransform x (-lam)) 0 = 1 :=
  deriv_powerTransform_zero (-lam)

/-- Sharp repair (L101): `(f⁻¹)''(0, λ) = -erealSign lam` for all `λ : EReal`. -/
theorem secondDeriv_inverse_zero_eq_neg_sign (lam : EReal) :
    deriv (deriv (fun x ↦ powerTransform x (-lam))) 0 = -erealSign lam := by
  rw [secondDeriv_powerTransform_zero, erealSign_neg]

end Papers.arxiv_2502_10647

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Matias, Pedro Miguel Santos, and Elvira
   Zappale, "Lower semicontinuity of nonlocal $L^\infty$ energies on $SBV_0(I)$",
   arXiv:2501.02218v2 (2025-03-17), https://arxiv.org/abs/2501.02218v2. Original paper
   copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Symmetric, Diagonal, and Cartesian Submaximal Supremal Densities

This module formalizes the density-level structures and extension theorems from Sections 1–3 of
Matias–Santos–Zappale (`arXiv:2501.02218v2`): 1D submaximality and infimal zero-extension on
`ℝ \ {0}`, symmetrized diagonal cores and diagonal envelopes with their four-point maximum
formulas, zero-axis extensions and Cartesian submaximality with finite-sum induction estimates, and
the positive-quadrant Lebesgue `essSup` identity and extension theorems.

## Main declarations

- `Papers.arxiv_2501_02218.IsSubmaximal1DEReal`, `Papers.arxiv_2501_02218.IsSubmaximal1D`,
  `Papers.arxiv_2501_02218.zeroExtend1DEReal`, `Papers.arxiv_2501_02218.zeroExtend1D`,
  `Papers.arxiv_2501_02218.isSubmaximal1DEReal_and_lsc_zeroExtend1DEReal_iff`,
  `Papers.arxiv_2501_02218.isSubmaximal1D_and_lsc_zeroExtend1D_iff`.
- `Papers.arxiv_2501_02218.diagSymSet`, `Papers.arxiv_2501_02218.sublevelSet`,
  `Papers.arxiv_2501_02218.diagEnvelopeEReal`, `Papers.arxiv_2501_02218.diagEnvelope`,
  `Papers.arxiv_2501_02218.diagEnvelopeEReal_eq_max`, `Papers.arxiv_2501_02218.diagEnvelope_eq_max`,
  `Papers.arxiv_2501_02218.IsSymmDensity`, `Papers.arxiv_2501_02218.IsDiagDensityEReal`,
  `Papers.arxiv_2501_02218.IsDiagDensity`,
  `Papers.arxiv_2501_02218.isDiagDensityEReal_diagEnvelopeEReal`,
  `Papers.arxiv_2501_02218.isDiagDensity_diagEnvelope`.
- `Papers.arxiv_2501_02218.zeroExtendDensity`,
  `Papers.arxiv_2501_02218.IsCartesianSubmaximalEReal`,
  `Papers.arxiv_2501_02218.IsCartesianSubmaximal`,
  `Papers.arxiv_2501_02218.isCartesianSubmaximal_zeroExtend_iff`,
  `Papers.arxiv_2501_02218.IsCartesianSubmaximalEReal.sum_left_le`,
  `Papers.arxiv_2501_02218.IsCartesianSubmaximalEReal.sum_both_le`,
  `Papers.arxiv_2501_02218.IsCartesianSubmaximalEReal.finset_sum_both_le`.
- `Papers.arxiv_2501_02218.essSup_posQuadrant_eq_iSup`,
  `Papers.arxiv_2501_02218.essSup_real_posQuadrant_eq_sSup`,
  `Papers.arxiv_2501_02218.posQuadrantExtendEReal`, `Papers.arxiv_2501_02218.posQuadrantExtend`,
  `Papers.arxiv_2501_02218.isCartesianSubmaximalEReal_posQuadrantExtendEReal`,
  `Papers.arxiv_2501_02218.isCartesianSubmaximal_posQuadrantExtend`,
  `Papers.arxiv_2501_02218.isSymmDensity_posQuadrantExtendEReal`,
  `Papers.arxiv_2501_02218.isSymmDensity_posQuadrantExtend`,
  `Papers.arxiv_2501_02218.isDiagDensityEReal_posQuadrantExtendEReal`,
  `Papers.arxiv_2501_02218.isDiagDensity_posQuadrantExtend`.

## Source correspondence

- `arXiv:2501.02218v2`, Sections 1–3:
  - Section 1 (recalled 1D submaximality & zero-extension):
    `Papers.arxiv_2501_02218.IsSubmaximal1DEReal`, `Papers.arxiv_2501_02218.IsSubmaximal1D`,
    `Papers.arxiv_2501_02218.zeroExtend1DEReal`, `Papers.arxiv_2501_02218.zeroExtend1D`,
    `Papers.arxiv_2501_02218.isSubmaximal1DEReal_and_lsc_zeroExtend1DEReal_iff`,
    `Papers.arxiv_2501_02218.isSubmaximal1D_and_lsc_zeroExtend1D_iff`.
  - Section 2 (zero-axis extension): `Papers.arxiv_2501_02218.zeroExtendDensity`.
  - Section 3 ($\hat E$, $L_c(f)$, Eq. (3.1), Eq. (3.2), Definition 3.1):
    `Papers.arxiv_2501_02218.diagSymSet`, `Papers.arxiv_2501_02218.sublevelSet`,
    `Papers.arxiv_2501_02218.diagEnvelopeEReal`, `Papers.arxiv_2501_02218.diagEnvelope`,
    `Papers.arxiv_2501_02218.diagEnvelopeEReal_eq_max`,
    `Papers.arxiv_2501_02218.diagEnvelope_eq_max`, `Papers.arxiv_2501_02218.IsSymmDensity`,
    `Papers.arxiv_2501_02218.IsDiagDensityEReal`, `Papers.arxiv_2501_02218.IsDiagDensity`.
  - Section 3 (Definition 3.3, Eq. (3.3)):
    `Papers.arxiv_2501_02218.IsCartesianSubmaximalEReal`,
    `Papers.arxiv_2501_02218.IsCartesianSubmaximal`,
    `Papers.arxiv_2501_02218.isCartesianSubmaximal_zeroExtend_iff`,
    `Papers.arxiv_2501_02218.IsCartesianSubmaximalEReal.sum_left_le`,
    `Papers.arxiv_2501_02218.IsCartesianSubmaximalEReal.sum_both_le`,
    `Papers.arxiv_2501_02218.IsCartesianSubmaximalEReal.finset_sum_both_le`.
  - Section 3 (Remark 3.4): `Papers.arxiv_2501_02218.essSup_posQuadrant_eq_iSup`,
    `Papers.arxiv_2501_02218.essSup_real_posQuadrant_eq_sSup`,
    `Papers.arxiv_2501_02218.posQuadrantExtendEReal`, `Papers.arxiv_2501_02218.posQuadrantExtend`,
    `Papers.arxiv_2501_02218.isCartesianSubmaximalEReal_posQuadrantExtendEReal`,
    `Papers.arxiv_2501_02218.isCartesianSubmaximal_posQuadrantExtend`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2501_02218

private lemma ereal_coe_max (x y : ℝ) : ((max x y : ℝ) : EReal) = max (x : EReal) (y : EReal) := by
  rcases le_total x y with h | h <;> simp [h]

/-! ### 1. One-Dimensional Submaximality and Zero-Extension Equivalence -/

section Submaximal1D

/-- An extended-real function `g : ℝ → EReal` is submaximal on `ℝ \ {0}` if
`g (x₁ + x₂) ≤ max (g x₁) (g x₂)` for all nonzero `x₁, x₂ : ℝ` with `x₁ + x₂ ≠ 0`. -/
def IsSubmaximal1DEReal (g : ℝ → EReal) : Prop :=
  ∀ x₁ x₂ : ℝ, x₁ ≠ 0 → x₂ ≠ 0 → x₁ + x₂ ≠ 0 → g (x₁ + x₂) ≤ max (g x₁) (g x₂)

/-- A real-valued function `g : ℝ → ℝ` is submaximal on `ℝ \ {0}` if
`g (x₁ + x₂) ≤ max (g x₁) (g x₂)` for all nonzero `x₁, x₂ : ℝ` with `x₁ + x₂ ≠ 0`. -/
def IsSubmaximal1D (g : ℝ → ℝ) : Prop :=
  ∀ x₁ x₂ : ℝ, x₁ ≠ 0 → x₂ ≠ 0 → x₁ + x₂ ≠ 0 → g (x₁ + x₂) ≤ max (g x₁) (g x₂)

theorem isSubmaximal1DEReal_iff {g : ℝ → EReal} :
    IsSubmaximal1DEReal g ↔
      ∀ x₁ x₂ : ℝ, x₁ ≠ 0 → x₂ ≠ 0 → x₁ + x₂ ≠ 0 → g (x₁ + x₂) ≤ max (g x₁) (g x₂) := Iff.rfl

theorem isSubmaximal1D_iff {g : ℝ → ℝ} :
    IsSubmaximal1D g ↔
      ∀ x₁ x₂ : ℝ, x₁ ≠ 0 → x₂ ≠ 0 → x₁ + x₂ ≠ 0 → g (x₁ + x₂) ≤ max (g x₁) (g x₂) := Iff.rfl

theorem isSubmaximal1DEReal_coe_iff {g : ℝ → ℝ} :
    IsSubmaximal1DEReal (fun x ↦ (g x : EReal)) ↔ IsSubmaximal1D g := by
  simp only [isSubmaximal1DEReal_iff, isSubmaximal1D_iff, ← ereal_coe_max, EReal.coe_le_coe_iff]

/-- Extension of `g : ℝ → EReal` from `ℝ \ {0}` to `ℝ` by assigning `⨅ y ≠ 0, g y` at `0`. -/
def zeroExtend1DEReal (g : ℝ → EReal) (x : ℝ) : EReal :=
  if x ≠ 0 then g x else ⨅ (y : ℝ) (_ : y ≠ 0), g y

theorem zeroExtend1DEReal_def (g : ℝ → EReal) (x : ℝ) :
    zeroExtend1DEReal g x = if x ≠ 0 then g x else ⨅ (y : ℝ) (_ : y ≠ 0), g y := rfl

@[simp, grind =]
theorem zeroExtend1DEReal_of_ne_zero (g : ℝ → EReal) {x : ℝ} (hx : x ≠ 0) :
    zeroExtend1DEReal g x = g x := by simp [zeroExtend1DEReal, hx]

@[simp, grind =]
theorem zeroExtend1DEReal_zero (g : ℝ → EReal) :
    zeroExtend1DEReal g 0 = ⨅ (y : ℝ) (_ : y ≠ 0), g y := by simp [zeroExtend1DEReal]

/-- Extension of `g : ℝ → ℝ` from `ℝ \ {0}` to `ℝ` by assigning `sInf (g '' {y | y ≠ 0})` at `0`. -/
def zeroExtend1D (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≠ 0 then g x else sInf (g '' {y : ℝ | y ≠ 0})

theorem zeroExtend1D_def (g : ℝ → ℝ) (x : ℝ) :
    zeroExtend1D g x = if x ≠ 0 then g x else sInf (g '' {y : ℝ | y ≠ 0}) := rfl

@[simp, grind =]
theorem zeroExtend1D_of_ne_zero (g : ℝ → ℝ) {x : ℝ} (hx : x ≠ 0) :
    zeroExtend1D g x = g x := by simp [zeroExtend1D, hx]

@[simp, grind =]
theorem zeroExtend1D_zero (g : ℝ → ℝ) :
    zeroExtend1D g 0 = sInf (g '' {y : ℝ | y ≠ 0}) := by simp [zeroExtend1D]

private lemma submaximal_and_lsc_if_ne_zero_iff {β : Type*} [LinearOrder β]
    (g : ℝ → β) (c : β) (hc : ∀ y : ℝ, y ≠ 0 → c ≤ g y) :
    ((∀ x₁ x₂ : ℝ, x₁ ≠ 0 → x₂ ≠ 0 → x₁ + x₂ ≠ 0 → g (x₁ + x₂) ≤ max (g x₁) (g x₂)) ∧
        LowerSemicontinuousOn g {x : ℝ | x ≠ 0}) ↔
      ((∀ x₁ x₂ : ℝ,
          (if x₁ + x₂ ≠ 0 then g (x₁ + x₂) else c) ≤
            max (if x₁ ≠ 0 then g x₁ else c) (if x₂ ≠ 0 then g x₂ else c)) ∧
        LowerSemicontinuous (fun x : ℝ ↦ if x ≠ 0 then g x else c)) := by
  let G : ℝ → β := fun x ↦ if x ≠ 0 then g x else c
  have hG_zero : ∀ y : ℝ, G 0 ≤ G y := fun y ↦ by
    by_cases hy : y = 0
    · subst hy; exact le_rfl
    · simp only [G, ne_eq, not_true_eq_false, ↓reduceIte, hy, not_false_eq_true]; exact hc y hy
  constructor
  · rintro ⟨hsub, hlsc⟩
    refine ⟨fun x₁ x₂ ↦ ?_, fun x b hb ↦ ?_⟩
    · by_cases hx₁ : x₁ = 0
      · subst hx₁; simp
      · by_cases hx₂ : x₂ = 0
        · subst hx₂; simp
        · by_cases hsum : x₁ + x₂ = 0
          · change G (x₁ + x₂) ≤ max (G x₁) (G x₂); rw [hsum]
            exact (hG_zero x₁).trans (le_max_left _ _)
          · simpa [G, hx₁, hx₂, hsum] using hsub x₁ x₂ hx₁ hx₂ hsum
    · by_cases hx : x = 0
      · subst hx; exact Eventually.of_forall fun x' ↦ hb.trans_le (hG_zero x')
      · have hb' : b < g x := by simpa [G, hx] using hb
        have h1 : ∀ᶠ x' in 𝓝 x, b < g x' := isOpen_ne.nhdsWithin_eq hx ▸ hlsc x hx b hb'
        filter_upwards [isOpen_ne.mem_nhds hx, h1] with x' hx' hbx'
        simpa [G, show x' ≠ 0 from hx'] using hbx'
  · rintro ⟨hall, hlsc⟩
    refine ⟨fun x₁ x₂ hx₁ hx₂ hsum ↦ by simpa [hx₁, hx₂, hsum] using hall x₁ x₂, fun x hx b hb ↦ ?_⟩
    have hb' : b < G x := by simpa [G, show x ≠ 0 from hx] using hb
    filter_upwards [nhdsWithin_le_nhds (hlsc x b hb'), self_mem_nhdsWithin] with x' hbx' hx'
    simpa [G, show x' ≠ 0 from hx'] using hbx'

/-- An extended-real function `g : ℝ → EReal` is submaximal and lower semicontinuous on `ℝ \ {0}`
if and only if its infimal extension `zeroExtend1DEReal g` is globally submaximal and lower
semicontinuous on `ℝ`. -/
theorem isSubmaximal1DEReal_and_lsc_zeroExtend1DEReal_iff {g : ℝ → EReal} :
    (IsSubmaximal1DEReal g ∧ LowerSemicontinuousOn g {x : ℝ | x ≠ 0}) ↔
      ((∀ x₁ x₂ : ℝ,
          zeroExtend1DEReal g (x₁ + x₂) ≤
            max (zeroExtend1DEReal g x₁) (zeroExtend1DEReal g x₂)) ∧
        LowerSemicontinuous (zeroExtend1DEReal g)) :=
  submaximal_and_lsc_if_ne_zero_iff g (⨅ (y : ℝ) (_ : y ≠ 0), g y) fun y hy ↦ iInf₂_le y hy

/-- A real-valued function `g : ℝ → ℝ` bounded below on `ℝ \ {0}` is submaximal and lower
semicontinuous on `ℝ \ {0}` if and only if its infimal extension `zeroExtend1D g` is globally
submaximal and lower semicontinuous on `ℝ`. -/
theorem isSubmaximal1D_and_lsc_zeroExtend1D_iff {g : ℝ → ℝ}
    (hbdd : BddBelow (g '' {y : ℝ | y ≠ 0})) :
    (IsSubmaximal1D g ∧ LowerSemicontinuousOn g {x : ℝ | x ≠ 0}) ↔
      ((∀ x₁ x₂ : ℝ,
          zeroExtend1D g (x₁ + x₂) ≤ max (zeroExtend1D g x₁) (zeroExtend1D g x₂)) ∧
        LowerSemicontinuous (zeroExtend1D g)) :=
  submaximal_and_lsc_if_ne_zero_iff g (sInf (g '' {y : ℝ | y ≠ 0})) fun y hy ↦
    csInf_le hbdd ⟨y, hy, rfl⟩

end Submaximal1D

/-! ### 2. Symmetrized Diagonal Subsets, Sublevel Sets, Diagonal Envelopes, and Diagonality -/

section DiagonalEnvelope

/-- Given `E ⊆ α × α`, the symmetric-diagonal core
`{(ξ, η) ∈ E | (ξ, ξ) ∈ E ∧ (η, η) ∈ E ∧ (η, ξ) ∈ E}`. -/
def diagSymSet {α : Type*} (E : Set (α × α)) : Set (α × α) :=
  {p ∈ E | (p.1, p.1) ∈ E ∧ (p.2, p.2) ∈ E ∧ (p.2, p.1) ∈ E}

theorem diagSymSet_def {α : Type*} (E : Set (α × α)) :
    diagSymSet E = {p ∈ E | (p.1, p.1) ∈ E ∧ (p.2, p.2) ∈ E ∧ (p.2, p.1) ∈ E} := rfl

@[simp, grind =]
theorem mem_diagSymSet {α : Type*} {E : Set (α × α)} {ξ η : α} :
    (ξ, η) ∈ diagSymSet E ↔ (ξ, η) ∈ E ∧ (ξ, ξ) ∈ E ∧ (η, η) ∈ E ∧ (η, ξ) ∈ E := Iff.rfl

/-- The `c`-sublevel set `{(ξ, η) | f (ξ, η) ≤ c}` of `f : α × α → β`. -/
def sublevelSet {α β : Type*} [LE β] (f : α × α → β) (c : β) : Set (α × α) :=
  {p : α × α | f p ≤ c}

theorem sublevelSet_def {α β : Type*} [LE β] (f : α × α → β) (c : β) :
    sublevelSet f c = {p : α × α | f p ≤ c} := rfl

@[simp, grind =]
theorem mem_sublevelSet {α β : Type*} [LE β] {f : α × α → β} {c : β} {p : α × α} :
    p ∈ sublevelSet f c ↔ f p ≤ c := Iff.rfl

/-- The extended-real diagonal envelope of `h : ℝ × ℝ → EReal`, defined as the infimum in `EReal`
of all real levels `c : ℝ` whose sublevel set `sublevelSet h c` contains `p` in its
symmetric-diagonal core `diagSymSet`. -/
def diagEnvelopeEReal (h : ℝ × ℝ → EReal) (p : ℝ × ℝ) : EReal :=
  sInf {z : EReal | ∃ c : ℝ, z = (c : EReal) ∧ p ∈ diagSymSet (sublevelSet h (c : EReal))}

theorem diagEnvelopeEReal_def (h : ℝ × ℝ → EReal) (p : ℝ × ℝ) :
    diagEnvelopeEReal h p =
      sInf {z : EReal | ∃ c : ℝ, z = (c : EReal) ∧ p ∈ diagSymSet (sublevelSet h (c : EReal))} :=
  rfl

/-- Four-point maximum representation of `diagEnvelopeEReal`:
`diagEnvelopeEReal h (ξ, η) = max (max (h (ξ, ξ)) (h (η, η))) (max (h (η, ξ)) (h (ξ, η)))`. -/
theorem diagEnvelopeEReal_eq_max (h : ℝ × ℝ → EReal) (ξ η : ℝ) :
    diagEnvelopeEReal h (ξ, η) =
      max (max (h (ξ, ξ)) (h (η, η))) (max (h (η, ξ)) (h (ξ, η))) := by
  set M : EReal := max (max (h (ξ, ξ)) (h (η, η))) (max (h (η, ξ)) (h (ξ, η)))
  rw [diagEnvelopeEReal_def]
  refine le_antisymm ?_ ?_
  · cases hM : M using EReal.rec with
    | bot =>
      have hsub : ∀ r : ℝ, (ξ, η) ∈ diagSymSet (sublevelSet h (r : EReal)) := fun r ↦ by
        simp only [mem_diagSymSet, mem_sublevelSet]
        have h1 : h (ξ, η) ≤ ⊥ := hM ▸ le_trans (le_max_right _ _) (le_max_right _ _)
        have h2 : h (ξ, ξ) ≤ ⊥ := hM ▸ le_trans (le_max_left _ _) (le_max_left _ _)
        have h3 : h (η, η) ≤ ⊥ := hM ▸ le_trans (le_max_right _ _) (le_max_left _ _)
        have h4 : h (η, ξ) ≤ ⊥ := hM ▸ le_trans (le_max_left _ _) (le_max_right _ _)
        exact ⟨h1.trans bot_le, h2.trans bot_le, h3.trans bot_le, h4.trans bot_le⟩
      set S_set : Set EReal :=
        {z : EReal | ∃ c : ℝ, z = (c : EReal) ∧ (ξ, η) ∈ diagSymSet (sublevelSet h (c : EReal))}
      have hle : ∀ r : ℝ, sInf S_set ≤ (r : EReal) := fun r ↦ sInf_le ⟨r, rfl, hsub r⟩
      cases hs : sInf S_set using EReal.rec with
      | bot => exact le_rfl
      | top => exact absurd (hs ▸ (hle 0).trans_lt (EReal.coe_lt_top 0)) (lt_irrefl _)
      | coe r =>
        have hlt : ((r - 1 : ℝ) : EReal) < (r : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
        exact absurd (hs ▸ (hle (r - 1)).trans_lt hlt) (lt_irrefl _)
    | top => exact le_top
    | coe m =>
      refine sInf_le ⟨m, rfl, ?_⟩
      simp only [mem_diagSymSet, mem_sublevelSet]
      exact ⟨hM ▸ le_trans (le_max_right _ _) (le_max_right _ _),
        hM ▸ le_trans (le_max_left _ _) (le_max_left _ _),
        hM ▸ le_trans (le_max_right _ _) (le_max_left _ _),
        hM ▸ le_trans (le_max_left _ _) (le_max_right _ _)⟩
  · refine le_sInf ?_
    rintro z ⟨c, rfl, h1, h2, h3, h4⟩
    exact max_le (max_le h2 h3) (max_le h4 h1)

/-- The real-valued diagonal envelope of a finite-valued density `h : ℝ × ℝ → ℝ`. -/
def diagEnvelope (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  sInf {c : ℝ | p ∈ diagSymSet (sublevelSet h c)}

theorem diagEnvelope_def (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    diagEnvelope h p = sInf {c : ℝ | p ∈ diagSymSet (sublevelSet h c)} := rfl

/-- Four-point maximum representation of `diagEnvelope`:
`diagEnvelope h (ξ, η) = max (max (h (ξ, ξ)) (h (η, η))) (max (h (η, ξ)) (h (ξ, η)))`. -/
theorem diagEnvelope_eq_max (h : ℝ × ℝ → ℝ) (ξ η : ℝ) :
    diagEnvelope h (ξ, η) =
      max (max (h (ξ, ξ)) (h (η, η))) (max (h (η, ξ)) (h (ξ, η))) := by
  set M : ℝ := max (max (h (ξ, ξ)) (h (η, η))) (max (h (η, ξ)) (h (ξ, η)))
  rw [diagEnvelope_def]
  have hmem : M ∈ {c : ℝ | (ξ, η) ∈ diagSymSet (sublevelSet h c)} := by
    simp only [Set.mem_ofPred_eq, mem_diagSymSet, mem_sublevelSet]
    exact ⟨le_trans (le_max_right _ _) (le_max_right _ _),
      le_trans (le_max_left _ _) (le_max_left _ _),
      le_trans (le_max_right _ _) (le_max_left _ _),
      le_trans (le_max_left _ _) (le_max_right _ _)⟩
  have hlow : ∀ c ∈ {c : ℝ | (ξ, η) ∈ diagSymSet (sublevelSet h c)}, M ≤ c := fun c hc ↦ by
    simp only [Set.mem_ofPred_eq, mem_diagSymSet, mem_sublevelSet] at hc
    exact max_le (max_le hc.2.1 hc.2.2.1) (max_le hc.2.2.2 hc.1)
  exact le_antisymm (csInf_le ⟨M, hlow⟩ hmem) (le_csInf ⟨M, hmem⟩ hlow)

/-- Coercing `diagEnvelope h` to `EReal` agrees with `diagEnvelopeEReal` of the coerced density. -/
theorem diagEnvelopeEReal_coe (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    diagEnvelopeEReal (fun q ↦ (h q : EReal)) p = (diagEnvelope h p : EReal) := by
  rcases p with ⟨ξ, η⟩
  simp only [diagEnvelopeEReal_eq_max, diagEnvelope_eq_max, ereal_coe_max]

/-- Pointwise domination `h p ≤ diagEnvelopeEReal h p`. -/
theorem le_diagEnvelopeEReal (h : ℝ × ℝ → EReal) (p : ℝ × ℝ) : h p ≤ diagEnvelopeEReal h p := by
  rcases p with ⟨ξ, η⟩; rw [diagEnvelopeEReal_eq_max]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- Pointwise domination `h p ≤ diagEnvelope h p`. -/
theorem le_diagEnvelope (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : h p ≤ diagEnvelope h p := by
  rcases p with ⟨ξ, η⟩; rw [diagEnvelope_eq_max]
  exact le_trans (le_max_right _ _) (le_max_right _ _)

/-- Symmetry of the extended-real diagonal envelope `diagEnvelopeEReal h`. -/
theorem diagEnvelopeEReal_symm (h : ℝ × ℝ → EReal) (ξ η : ℝ) :
    diagEnvelopeEReal h (ξ, η) = diagEnvelopeEReal h (η, ξ) := by
  rw [diagEnvelopeEReal_eq_max, diagEnvelopeEReal_eq_max, max_comm (h (ξ, ξ)), max_comm (h (η, ξ))]

/-- Symmetry of the real-valued diagonal envelope `diagEnvelope h`. -/
theorem diagEnvelope_symm (h : ℝ × ℝ → ℝ) (ξ η : ℝ) :
    diagEnvelope h (ξ, η) = diagEnvelope h (η, ξ) := by
  rw [diagEnvelope_eq_max, diagEnvelope_eq_max, max_comm (h (ξ, ξ)), max_comm (h (η, ξ))]

@[simp, grind =]
theorem diagEnvelopeEReal_idem (h : ℝ × ℝ → EReal) (p : ℝ × ℝ) :
    diagEnvelopeEReal (diagEnvelopeEReal h) p = diagEnvelopeEReal h p := by
  rcases p with ⟨ξ, η⟩
  rw [diagEnvelopeEReal_eq_max, diagEnvelopeEReal_eq_max, diagEnvelopeEReal_eq_max,
    diagEnvelopeEReal_eq_max, diagEnvelopeEReal_eq_max]
  simp only [max_self]
  refine le_antisymm ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
  refine max_le (max_le (le_trans (le_max_left _ _) (le_max_left _ _))
    (le_trans (le_max_right _ _) (le_max_left _ _))) (max_le ?_ le_rfl)
  rw [max_comm (h (η, η)), max_comm (h (ξ, η))]

@[simp, grind =]
theorem diagEnvelope_idem (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    diagEnvelope (diagEnvelope h) p = diagEnvelope h p := by
  have h1 := diagEnvelopeEReal_idem (fun q ↦ (h q : EReal)) p
  have h2 : diagEnvelopeEReal (fun q ↦ (h q : EReal)) = fun q ↦ (diagEnvelope h q : EReal) :=
    funext (diagEnvelopeEReal_coe h)
  rw [h2, diagEnvelopeEReal_coe] at h1
  exact EReal.coe_eq_coe_iff.mp h1

/-- A density `h : ℝ × ℝ → β` is symmetric on `(ℝ \ {0}) × (ℝ \ {0})` if `h (ξ, η) = h (η, ξ)`
for every `ξ ≠ 0` and `η ≠ 0`. -/
def IsSymmDensity {β : Type*} (h : ℝ × ℝ → β) : Prop :=
  ∀ ξ η : ℝ, ξ ≠ 0 → η ≠ 0 → h (ξ, η) = h (η, ξ)

theorem isSymmDensity_iff {β : Type*} {h : ℝ × ℝ → β} :
    IsSymmDensity h ↔ ∀ ξ η : ℝ, ξ ≠ 0 → η ≠ 0 → h (ξ, η) = h (η, ξ) := Iff.rfl

/-- An extended-real density `h : ℝ × ℝ → EReal` is diagonal on `(ℝ \ {0}) × (ℝ \ {0})` if it is
symmetric and coincides with `diagEnvelopeEReal h` on `(ℝ \ {0}) × (ℝ \ {0})`. -/
def IsDiagDensityEReal (h : ℝ × ℝ → EReal) : Prop :=
  IsSymmDensity h ∧ ∀ ξ η : ℝ, ξ ≠ 0 → η ≠ 0 → h (ξ, η) = diagEnvelopeEReal h (ξ, η)

theorem isDiagDensityEReal_def {h : ℝ × ℝ → EReal} :
    IsDiagDensityEReal h ↔
      IsSymmDensity h ∧ ∀ ξ η : ℝ, ξ ≠ 0 → η ≠ 0 → h (ξ, η) = diagEnvelopeEReal h (ξ, η) :=
  Iff.rfl

/-- A real-valued density `h : ℝ × ℝ → ℝ` is diagonal on `(ℝ \ {0}) × (ℝ \ {0})` if it is
symmetric and coincides with `diagEnvelope h` on `(ℝ \ {0}) × (ℝ \ {0})`. -/
def IsDiagDensity (h : ℝ × ℝ → ℝ) : Prop :=
  IsSymmDensity h ∧ ∀ ξ η : ℝ, ξ ≠ 0 → η ≠ 0 → h (ξ, η) = diagEnvelope h (ξ, η)

theorem isDiagDensity_def {h : ℝ × ℝ → ℝ} :
    IsDiagDensity h ↔
      IsSymmDensity h ∧ ∀ ξ η : ℝ, ξ ≠ 0 → η ≠ 0 → h (ξ, η) = diagEnvelope h (ξ, η) := Iff.rfl

/-- Characterization of `IsDiagDensityEReal` via symmetry and diagonal domination
`h (ξ, ξ) ≤ h (ξ, η)` on `(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem isDiagDensityEReal_iff {h : ℝ × ℝ → EReal} :
    IsDiagDensityEReal h ↔
      IsSymmDensity h ∧ ∀ ξ η : ℝ, ξ ≠ 0 → η ≠ 0 → h (ξ, ξ) ≤ h (ξ, η) := by
  constructor
  · rintro ⟨hsym, hdiag⟩
    refine ⟨hsym, fun ξ η hξ hη ↦ ?_⟩
    have heq := hdiag ξ η hξ hη; rw [diagEnvelopeEReal_eq_max] at heq
    exact heq.symm ▸ le_trans (le_max_left _ _) (le_max_left _ _)
  · rintro ⟨hsym, hle⟩
    refine ⟨hsym, fun ξ η hξ hη ↦ ?_⟩
    rw [diagEnvelopeEReal_eq_max]
    refine le_antisymm (le_trans (le_max_right _ _) (le_max_right _ _)) ?_
    refine max_le (max_le (hle ξ η hξ hη) ?_) (max_le ?_ le_rfl)
    · rw [hsym ξ η hξ hη]; exact hle η ξ hη hξ
    · rw [hsym η ξ hη hξ]

/-- Characterization of `IsDiagDensity` via symmetry and diagonal domination
`h (ξ, ξ) ≤ h (ξ, η)` on `(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem isDiagDensity_iff {h : ℝ × ℝ → ℝ} :
    IsDiagDensity h ↔
      IsSymmDensity h ∧ ∀ ξ η : ℝ, ξ ≠ 0 → η ≠ 0 → h (ξ, ξ) ≤ h (ξ, η) := by
  constructor
  · rintro ⟨hsym, hdiag⟩
    refine ⟨hsym, fun ξ η hξ hη ↦ ?_⟩
    have heq := hdiag ξ η hξ hη; rw [diagEnvelope_eq_max] at heq
    exact heq.symm ▸ le_trans (le_max_left _ _) (le_max_left _ _)
  · rintro ⟨hsym, hle⟩
    refine ⟨hsym, fun ξ η hξ hη ↦ ?_⟩
    rw [diagEnvelope_eq_max]
    refine le_antisymm (le_trans (le_max_right _ _) (le_max_right _ _)) ?_
    refine max_le (max_le (hle ξ η hξ hη) ?_) (max_le ?_ le_rfl)
    · rw [hsym ξ η hξ hη]; exact hle η ξ hη hξ
    · rw [hsym η ξ hη hξ]

theorem isDiagDensityEReal_coe_iff {h : ℝ × ℝ → ℝ} :
    IsDiagDensityEReal (fun p ↦ (h p : EReal)) ↔ IsDiagDensity h := by
  simp only [isDiagDensityEReal_iff, isDiagDensity_iff, isSymmDensity_iff, EReal.coe_eq_coe_iff,
    EReal.coe_le_coe_iff]

/-- The diagonal envelope `diagEnvelopeEReal h` is always a symmetric, diagonal density. -/
theorem isDiagDensityEReal_diagEnvelopeEReal (h : ℝ × ℝ → EReal) :
    IsDiagDensityEReal (diagEnvelopeEReal h) :=
  ⟨fun ξ η _ _ ↦ diagEnvelopeEReal_symm h ξ η,
    fun ξ η _ _ ↦ (diagEnvelopeEReal_idem h (ξ, η)).symm⟩

/-- The diagonal envelope `diagEnvelope h` is always a symmetric, diagonal density. -/
theorem isDiagDensity_diagEnvelope (h : ℝ × ℝ → ℝ) : IsDiagDensity (diagEnvelope h) :=
  ⟨fun ξ η _ _ ↦ diagEnvelope_symm h ξ η, fun ξ η _ _ ↦ (diagEnvelope_idem h (ξ, η)).symm⟩

end DiagonalEnvelope

/-! ### 3. Zero-Axis Density Extension and Cartesian Submaximality -/

section CartesianSubmaximal

/-- Zero-axis extension of an extended-real density `h : ℝ × ℝ → EReal`: agrees with `h` on
`(ℝ \ {0}) × (ℝ \ {0})` and assigns `⨅ (ξ ≠ 0) (η ≠ 0), h (ξ, η)` whenever either coordinate
is `0`. -/
def zeroExtendDensity (h : ℝ × ℝ → EReal) (p : ℝ × ℝ) : EReal :=
  if p.1 ≠ 0 ∧ p.2 ≠ 0 then h p else ⨅ (ξ : ℝ) (_ : ξ ≠ 0) (η : ℝ) (_ : η ≠ 0), h (ξ, η)

theorem zeroExtendDensity_def (h : ℝ × ℝ → EReal) (p : ℝ × ℝ) :
    zeroExtendDensity h p =
      if p.1 ≠ 0 ∧ p.2 ≠ 0 then h p else ⨅ (ξ : ℝ) (_ : ξ ≠ 0) (η : ℝ) (_ : η ≠ 0), h (ξ, η) :=
  rfl

@[simp, grind =]
theorem zeroExtendDensity_of_ne_zero (h : ℝ × ℝ → EReal) {ξ η : ℝ} (hξ : ξ ≠ 0) (hη : η ≠ 0) :
    zeroExtendDensity h (ξ, η) = h (ξ, η) := by simp [zeroExtendDensity, hξ, hη]

theorem zeroExtendDensity_of_eq_zero_left (h : ℝ × ℝ → EReal) (η : ℝ) :
    zeroExtendDensity h (0, η) = ⨅ (ξ : ℝ) (_ : ξ ≠ 0) (ζ : ℝ) (_ : ζ ≠ 0), h (ξ, ζ) := by
  simp [zeroExtendDensity]

theorem zeroExtendDensity_of_eq_zero_right (h : ℝ × ℝ → EReal) (ξ : ℝ) :
    zeroExtendDensity h (ξ, 0) = ⨅ (ζ : ℝ) (_ : ζ ≠ 0) (η : ℝ) (_ : η ≠ 0), h (ζ, η) := by
  simp [zeroExtendDensity]

/-- An extended-real density `h : ℝ × ℝ → EReal` is Cartesian submaximal on
`(ℝ \ {0}) × (ℝ \ {0})` if `h (w₁ + w₂, y) ≤ max (max (h (w₁, y)) (h (w₂, y))) (h (w₁, w₂))`
for all nonzero `w₁, w₂, y : ℝ` with `w₁ + w₂ ≠ 0`. -/
def IsCartesianSubmaximalEReal (h : ℝ × ℝ → EReal) : Prop :=
  ∀ w₁ w₂ y : ℝ, w₁ ≠ 0 → w₂ ≠ 0 → y ≠ 0 → w₁ + w₂ ≠ 0 →
    h (w₁ + w₂, y) ≤ max (max (h (w₁, y)) (h (w₂, y))) (h (w₁, w₂))

/-- A real-valued density `h : ℝ × ℝ → ℝ` is Cartesian submaximal on `(ℝ \ {0}) × (ℝ \ {0})` if
`h (w₁ + w₂, y) ≤ max (max (h (w₁, y)) (h (w₂, y))) (h (w₁, w₂))` for all nonzero `w₁, w₂, y : ℝ`
with `w₁ + w₂ ≠ 0`. -/
def IsCartesianSubmaximal (h : ℝ × ℝ → ℝ) : Prop :=
  ∀ w₁ w₂ y : ℝ, w₁ ≠ 0 → w₂ ≠ 0 → y ≠ 0 → w₁ + w₂ ≠ 0 →
    h (w₁ + w₂, y) ≤ max (max (h (w₁, y)) (h (w₂, y))) (h (w₁, w₂))

theorem isCartesianSubmaximalEReal_iff {h : ℝ × ℝ → EReal} :
    IsCartesianSubmaximalEReal h ↔
      ∀ w₁ w₂ y : ℝ, w₁ ≠ 0 → w₂ ≠ 0 → y ≠ 0 → w₁ + w₂ ≠ 0 →
        h (w₁ + w₂, y) ≤ max (max (h (w₁, y)) (h (w₂, y))) (h (w₁, w₂)) := Iff.rfl

theorem isCartesianSubmaximal_iff {h : ℝ × ℝ → ℝ} :
    IsCartesianSubmaximal h ↔
      ∀ w₁ w₂ y : ℝ, w₁ ≠ 0 → w₂ ≠ 0 → y ≠ 0 → w₁ + w₂ ≠ 0 →
        h (w₁ + w₂, y) ≤ max (max (h (w₁, y)) (h (w₂, y))) (h (w₁, w₂)) := Iff.rfl

theorem isCartesianSubmaximalEReal_coe_iff {h : ℝ × ℝ → ℝ} :
    IsCartesianSubmaximalEReal (fun p ↦ (h p : EReal)) ↔ IsCartesianSubmaximal h := by
  simp only [isCartesianSubmaximalEReal_iff, isCartesianSubmaximal_iff, ← ereal_coe_max,
    EReal.coe_le_coe_iff]

/-- Equivalence between Cartesian submaximality on `(ℝ \ {0}) × (ℝ \ {0})` and the globally
quantified Cartesian submaximality inequality on `ℝ × ℝ` for `zeroExtendDensity h`. -/
theorem isCartesianSubmaximal_zeroExtend_iff {h : ℝ × ℝ → EReal} :
    IsCartesianSubmaximalEReal h ↔
      ∀ w₁ w₂ y : ℝ,
        zeroExtendDensity h (w₁ + w₂, y) ≤
          max (max (zeroExtendDensity h (w₁, y)) (zeroExtendDensity h (w₂, y)))
            (zeroExtendDensity h (w₁, w₂)) := by
  constructor
  · intro hc w₁ w₂ y
    by_cases hy : y = 0
    · subst hy; rw [zeroExtendDensity_of_eq_zero_right]
      by_cases hw₁ : w₁ = 0
      · subst hw₁; rw [zeroExtendDensity_of_eq_zero_left]
        exact le_trans (le_max_left _ _) (le_max_left _ _)
      · rw [zeroExtendDensity_of_eq_zero_right]; exact le_trans (le_max_left _ _) (le_max_left _ _)
    · by_cases hw₁ : w₁ = 0
      · subst hw₁; rw [zero_add, zeroExtendDensity_of_eq_zero_left]
        exact le_trans (le_max_right _ _) (le_max_left _ _)
      · by_cases hw₂ : w₂ = 0
        · subst hw₂; rw [add_zero, zeroExtendDensity_of_eq_zero_left]
          exact le_trans (le_max_left _ _) (le_max_left _ _)
        · by_cases hsum : w₁ + w₂ = 0
          · rw [hsum, zeroExtendDensity_of_eq_zero_left, zeroExtendDensity_of_ne_zero h hw₁ hy]
            exact ((iInf₂_le w₁ hw₁).trans (iInf₂_le y hy)).trans
              (le_trans (le_max_left _ _) (le_max_left _ _))
          · simp only [zeroExtendDensity_of_ne_zero h hsum hy,
              zeroExtendDensity_of_ne_zero h hw₁ hy, zeroExtendDensity_of_ne_zero h hw₂ hy,
              zeroExtendDensity_of_ne_zero h hw₁ hw₂]
            exact hc w₁ w₂ y hw₁ hw₂ hy hsum
  · intro hall w₁ w₂ y hw₁ hw₂ hy hsum
    simpa only [zeroExtendDensity_of_ne_zero h hsum hy, zeroExtendDensity_of_ne_zero h hw₁ hy,
      zeroExtendDensity_of_ne_zero h hw₂ hy, zeroExtendDensity_of_ne_zero h hw₁ hw₂] using
      hall w₁ w₂ y

/-- Multi-term left-sum estimate for Cartesian submaximal densities: for any finite tuple
`w : Fin m → ℝ` of nonzero numbers with `∑ i, w i ≠ 0` and any `y ≠ 0`,
`h (∑ i, w i, y) ≤ max (⨆ i, h (w i, y)) (⨆ i, ⨆ j, h (w i, w j))`. -/
theorem IsCartesianSubmaximalEReal.sum_left_le {h : ℝ × ℝ → EReal}
    (hc : IsCartesianSubmaximalEReal h) :
    ∀ {m : ℕ} (w : Fin m → ℝ) {y : ℝ},
      (∀ i, w i ≠ 0) → y ≠ 0 → ∑ i, w i ≠ 0 →
      h (∑ i, w i, y) ≤
        max (⨆ i : Fin m, h (w i, y)) (⨆ i : Fin m, ⨆ j : Fin m, h (w i, w j)) := by
  intro m
  induction m with
  | zero => intro w _ _ _ hsum; simp at hsum
  | succ m ih =>
    intro w y hw hy hsum
    by_cases hprev : ∑ i : Fin m, w i.castSucc = 0
    · rw [Fin.sum_univ_castSucc, hprev, zero_add]
      exact (le_iSup (fun i : Fin (m + 1) ↦ h (w i, y)) (Fin.last m)).trans (le_max_left _ _)
    · rw [Fin.sum_univ_castSucc] at hsum ⊢
      have h1 := hc (∑ i : Fin m, w i.castSucc) (w (Fin.last m)) y hprev (hw (Fin.last m)) hy hsum
      have h_ih_y := ih (fun i : Fin m ↦ w i.castSucc) (fun i ↦ hw i.castSucc) hy hprev
      have h_ih_last := ih (fun i : Fin m ↦ w i.castSucc) (fun i ↦ hw i.castSucc)
        (hw (Fin.last m)) hprev
      refine h1.trans (max_le (max_le ?_ ?_) ?_)
      · refine h_ih_y.trans (max_le ?_ ?_)
        · refine le_trans ?_ (le_max_left _ _)
          exact iSup_le fun i : Fin m ↦ le_iSup (fun k : Fin (m + 1) ↦ h (w k, y)) i.castSucc
        · refine le_trans ?_ (le_max_right _ _)
          exact iSup_le fun i : Fin m ↦ iSup_le fun j : Fin m ↦
            le_iSup_of_le i.castSucc (le_iSup_of_le j.castSucc le_rfl)
      · exact (le_iSup (fun k : Fin (m + 1) ↦ h (w k, y)) (Fin.last m)).trans (le_max_left _ _)
      · refine h_ih_last.trans (max_le ?_ ?_)
        · refine le_trans ?_ (le_max_right _ _)
          exact iSup_le fun i : Fin m ↦
            le_iSup_of_le i.castSucc (le_iSup_of_le (Fin.last m) le_rfl)
        · refine le_trans ?_ (le_max_right _ _)
          exact iSup_le fun i : Fin m ↦ iSup_le fun j : Fin m ↦
            le_iSup_of_le i.castSucc (le_iSup_of_le j.castSucc le_rfl)

/-- Two-sided finite-sum estimate for symmetric Cartesian submaximal densities: for any finite
tuples `w : Fin m → ℝ` and `v : Fin k → ℝ` of nonzero numbers with `∑ i, w i ≠ 0` and
`∑ j, v j ≠ 0`, `h (∑ i, w i, ∑ j, v j)` is bounded above by the supremum of `h` over all pairs
drawn from `{w i} ∪ {v j}`. -/
theorem IsCartesianSubmaximalEReal.sum_both_le {h : ℝ × ℝ → EReal}
    (hsym : IsSymmDensity h) (hc : IsCartesianSubmaximalEReal h)
    {m k : ℕ} (w : Fin m → ℝ) (v : Fin k → ℝ)
    (hw : ∀ i, w i ≠ 0) (hv : ∀ j, v j ≠ 0) (hsumw : ∑ i, w i ≠ 0) (hsumv : ∑ j, v j ≠ 0) :
    h (∑ i, w i, ∑ j, v j) ≤
      max (max (⨆ i : Fin m, ⨆ j : Fin k, h (w i, v j))
               (⨆ i : Fin m, ⨆ i' : Fin m, h (w i, w i')))
          (⨆ j : Fin k, ⨆ j' : Fin k, h (v j, v j')) := by
  refine (hc.sum_left_le w hw hsumv hsumw).trans (max_le ?_ (le_trans (le_max_right _ _)
    (le_max_left _ _)))
  refine iSup_le fun i ↦ ?_
  rw [hsym (w i) (∑ j, v j) (hw i) hsumv]
  refine (hc.sum_left_le v hv (hw i) hsumv).trans (max_le ?_ (le_max_right _ _))
  refine (iSup_le fun j ↦ ?_).trans (le_trans (le_max_left _ _) (le_max_left _ _))
  rw [hsym (v j) (w i) (hv j) (hw i)]
  exact le_iSup_of_le i (le_iSup_of_le j le_rfl)

/-- `Finset` form of `IsCartesianSubmaximalEReal.sum_both_le`: for finite sets `A, B ⊆ ℝ` and
`J : ℝ → ℝ` nonzero on `A` and `B` with `∑ s ∈ A, J s ≠ 0` and `∑ t ∈ B, J t ≠ 0`,
`h (∑ s ∈ A, J s, ∑ t ∈ B, J t) ≤ ⨆ s ∈ A ∪ B, ⨆ t ∈ A ∪ B, h (J s, J t)`. -/
theorem IsCartesianSubmaximalEReal.finset_sum_both_le {h : ℝ × ℝ → EReal}
    (hsym : IsSymmDensity h) (hc : IsCartesianSubmaximalEReal h)
    {A B : Finset ℝ} {J : ℝ → ℝ}
    (hA : ∀ s ∈ A, J s ≠ 0) (hB : ∀ t ∈ B, J t ≠ 0)
    (hsumA : ∑ s ∈ A, J s ≠ 0) (hsumB : ∑ t ∈ B, J t ≠ 0) :
    h (∑ s ∈ A, J s, ∑ t ∈ B, J t) ≤
      ⨆ s ∈ (A ∪ B : Finset ℝ), ⨆ t ∈ (A ∪ B : Finset ℝ), h (J s, J t) := by
  let eA : Fin A.card ≃ {s // s ∈ A} := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let eB : Fin B.card ≃ {t // t ∈ B} := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let w : Fin A.card → ℝ := fun i ↦ J (eA i).1
  let v : Fin B.card → ℝ := fun j ↦ J (eB j).1
  have hsumA_eq : ∑ i : Fin A.card, w i = ∑ s ∈ A, J s := by
    rw [← Finset.sum_attach A J]
    exact Fintype.sum_equiv eA (fun i ↦ J (eA i).1) (fun s ↦ J s.1) (fun _ ↦ rfl)
  have hsumB_eq : ∑ j : Fin B.card, v j = ∑ t ∈ B, J t := by
    rw [← Finset.sum_attach B J]
    exact Fintype.sum_equiv eB (fun j ↦ J (eB j).1) (fun t ↦ J t.1) (fun _ ↦ rfl)
  rw [← hsumA_eq, ← hsumB_eq]
  refine (hc.sum_both_le hsym w v (fun i ↦ hA _ (eA i).2) (fun j ↦ hB _ (eB j).2)
    (hsumA_eq.symm ▸ hsumA) (hsumB_eq.symm ▸ hsumB)).trans (max_le (max_le ?_ ?_) ?_)
  · exact iSup_le fun i ↦ iSup_le fun j ↦
      le_iSup₂_of_le (eA i).1 (Finset.mem_union_left B (eA i).2)
        (le_iSup₂_of_le (eB j).1 (Finset.mem_union_right A (eB j).2) le_rfl)
  · exact iSup_le fun i ↦ iSup_le fun i' ↦
      le_iSup₂_of_le (eA i).1 (Finset.mem_union_left B (eA i).2)
        (le_iSup₂_of_le (eA i').1 (Finset.mem_union_left B (eA i').2) le_rfl)
  · exact iSup_le fun j ↦ iSup_le fun j' ↦
      le_iSup₂_of_le (eB j).1 (Finset.mem_union_right A (eB j).2)
        (le_iSup₂_of_le (eB j').1 (Finset.mem_union_right A (eB j').2) le_rfl)

end CartesianSubmaximal

/-! ### 4. Positive-Quadrant `essSup` Identity and Extension -/

section PositiveQuadrantExtension

private lemma three_add_le_of_posQuadrant {h : ℝ × ℝ → EReal}
    (hc : ∀ w₁ > 0, ∀ w₂ > 0, ∀ y > 0,
      h (w₁ + w₂, y) ≤ max (max (h (w₁, y)) (h (w₂, y))) (h (w₁, w₂)))
    {a b x₃ y : ℝ} (ha : 0 < a) (hb : 0 < b) (hx₃ : 0 < x₃) (hy : 0 < y) {m : EReal}
    (hay : h (a, y) ≤ m) (hby : h (b, y) ≤ m) (hx₃y : h (x₃, y) ≤ m)
    (hab : h (a, b) ≤ m) (hax₃ : h (a, x₃) ≤ m) (hbx₃ : h (b, x₃) ≤ m) :
    h (a + b + x₃, y) ≤ m :=
  (hc (a + b) (add_pos ha hb) x₃ hx₃ y hy).trans
    (max_le (max_le ((hc a ha b hb y hy).trans (max_le (max_le hay hby) hab)) hx₃y)
      ((hc a ha b hb x₃ hx₃).trans (max_le (max_le hax₃ hbx₃) hab)))

private lemma volume_preimage_shear_eq_zero (ξ : ℝ) {S : Set (ℝ × ℝ)}
    (hS_meas : MeasurableSet S) (hS_zero : volume S = 0) :
    volume ((fun p : ℝ × ℝ ↦ (p.1, ξ - p.1 - p.2)) ⁻¹' S) = 0 := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, ξ - p.1 - p.2)
  have hf_meas : Measurable f := (Continuous.prodMk continuous_fst
    ((continuous_const.sub continuous_fst).sub continuous_snd)).measurable
  rw [Measure.volume_eq_prod] at hS_zero ⊢
  rw [Measure.measure_prod_null hS_meas] at hS_zero
  rw [Measure.measure_prod_null (hS_meas.preimage hf_meas)]
  filter_upwards [hS_zero] with a ha
  simp only [Pi.zero_apply] at ha ⊢
  have hpre : Prod.mk a ⁻¹' (f ⁻¹' S) =
      ((-1 : ℝ) * ·) ⁻¹' (((ξ - a) + ·) ⁻¹' (Prod.mk a ⁻¹' S)) := by ext b; simp [f, sub_eq_add_neg]
  rw [hpre, Real.volume_preimage_mul_left (by norm_num : (-1 : ℝ) ≠ 0),
    measure_preimage_add, ha, mul_zero]

private lemma volume_preimage_swap_eq_zero {S : Set (ℝ × ℝ)}
    (hS_meas : MeasurableSet S) (hS_zero : volume S = 0) :
    volume (Prod.swap ⁻¹' S) = 0 := by
  rw [Measure.volume_eq_prod] at hS_zero ⊢
  rw [← Measure.map_apply measurable_swap hS_meas, Measure.prod_swap]; exact hS_zero

private lemma exists_good_split_posQuadrant {ξ : ℝ} (hξ : 0 < ξ)
    {M : Set (ℝ × ℝ)} (hM_meas : MeasurableSet M) (hM_zero : volume M = 0)
    {E : Set ℝ} (hE_meas : MeasurableSet E) (hE_zero : volume E = 0) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ 0 < ξ - a - b ∧
      a ∉ E ∧ b ∉ E ∧ ξ - a - b ∉ E ∧
      (a, b) ∉ M ∧ (a, ξ - a - b) ∉ M ∧ (b, ξ - a - b) ∉ M := by
  let f : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, ξ - p.1 - p.2)
  have hf_meas : Measurable f := (Continuous.prodMk continuous_fst
    ((continuous_const.sub continuous_fst).sub continuous_snd)).measurable
  have hE1_zero : volume (E ×ˢ (univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hE_zero, zero_mul]
  have hE2_meas : MeasurableSet ((univ : Set ℝ) ×ˢ E) := MeasurableSet.univ.prod hE_meas
  have hE2_zero : volume ((univ : Set ℝ) ×ˢ E) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, hE_zero, mul_zero]
  have hE3_zero : volume (f ⁻¹' ((univ : Set ℝ) ×ˢ E)) = 0 :=
    volume_preimage_shear_eq_zero ξ hE2_meas hE2_zero
  have hM2_zero : volume (f ⁻¹' M) = 0 := volume_preimage_shear_eq_zero ξ hM_meas hM_zero
  have hM3_zero : volume (Prod.swap ⁻¹' (f ⁻¹' M)) = 0 :=
    volume_preimage_swap_eq_zero (hM_meas.preimage hf_meas) hM2_zero
  let U : Set (ℝ × ℝ) :=
    (E ×ˢ univ) ∪ (univ ×ˢ E) ∪ f ⁻¹' (univ ×ˢ E) ∪ M ∪ f ⁻¹' M ∪ Prod.swap ⁻¹' (f ⁻¹' M)
  have hU_zero : volume U = 0 :=
    measure_union_null (measure_union_null (measure_union_null
      (measure_union_null (measure_union_null hE1_zero hE2_zero) hE3_zero) hM_zero) hM2_zero)
      hM3_zero
  let B : Set (ℝ × ℝ) := Ioo 0 (ξ / 3) ×ˢ Ioo 0 (ξ / 3)
  have hB_ne : volume B ≠ 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero]
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ξ / 3) := ENNReal.ofReal_pos.mpr (by linarith)
    exact mul_ne_zero hpos.ne' hpos.ne'
  have hnot_sub : ¬ B ⊆ U := fun hsub ↦ hB_ne (measure_mono_null hsub hU_zero)
  rw [Set.not_subset] at hnot_sub
  obtain ⟨⟨a, b⟩, ⟨⟨ha0, ha3⟩, ⟨hb0, hb3⟩⟩, habU⟩ := hnot_sub
  refine ⟨a, b, ha0, hb0, by linarith,
    fun haE ↦ habU (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨haE, trivial⟩))))),
    fun hbE ↦ habU (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨trivial, hbE⟩))))),
    fun hxE ↦ habU (Or.inl (Or.inl (Or.inl (Or.inr ⟨trivial, hxE⟩)))),
    fun h1 ↦ habU (Or.inl (Or.inl (Or.inr h1))),
    fun h2 ↦ habU (Or.inl (Or.inr h2)),
    fun h3 ↦ by rw [sub_right_comm ξ a b] at h3; exact habU (Or.inr h3)⟩

/-- For any extended-real function `h : ℝ × ℝ → EReal` that is symmetric and Cartesian submaximal
on the positive quadrant `ℝ⁺ × ℝ⁺`, its Lebesgue essential supremum on `ℝ⁺ × ℝ⁺` coincides with its
pointwise supremum on `ℝ⁺ × ℝ⁺` (with no measurability or semicontinuity hypothesis). -/
theorem essSup_posQuadrant_eq_iSup {h : ℝ × ℝ → EReal}
    (hsym : ∀ x > 0, ∀ y > 0, h (x, y) = h (y, x))
    (hc : ∀ w₁ > 0, ∀ w₂ > 0, ∀ y > 0,
      h (w₁ + w₂, y) ≤ max (max (h (w₁, y)) (h (w₂, y))) (h (w₁, w₂))) :
    essSup h (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) =
      ⨆ (ξ : ℝ) (_ : 0 < ξ) (η : ℝ) (_ : 0 < η), h (ξ, η) := by
  set Q : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  have hQ_meas : MeasurableSet Q := isOpen_Ioi.measurableSet.prod isOpen_Ioi.measurableSet
  set S : EReal := ⨆ (ξ : ℝ) (_ : 0 < ξ) (η : ℝ) (_ : 0 < η), h (ξ, η)
  rw [essSup_eq_sInf]
  refine le_antisymm ?_ ?_
  · refine sInf_le ?_
    simp only [Set.mem_ofPred_eq, Measure.restrict_apply' hQ_meas]
    have hemp : {p : ℝ × ℝ | S < h p} ∩ Q = ∅ := by
      ext ⟨ξ, η⟩
      simp only [Q, mem_inter_iff, Set.mem_ofPred_eq, mem_prod, mem_Ioi, mem_empty_iff_false,
        iff_false, not_and]
      exact fun hlt hξ hη ↦ hlt.not_ge (le_iSup₂_of_le ξ hξ (le_iSup₂_of_le η hη le_rfl))
    rw [hemp, measure_empty]
  · refine le_sInf fun c hc_null ↦ ?_
    simp only [Set.mem_ofPred_eq, Measure.restrict_apply' hQ_meas] at hc_null
    let N : Set (ℝ × ℝ) := {p : ℝ × ℝ | c < h p} ∩ Q
    let M : Set (ℝ × ℝ) := toMeasurable volume N
    have hM_meas : MeasurableSet M := measurableSet_toMeasurable volume N
    have hNM : N ⊆ M := subset_toMeasurable volume N
    have hM_zero : volume M = 0 := by rw [measure_toMeasurable]; exact hc_null
    have hle_of_notMem : ∀ {x y : ℝ}, 0 < x → 0 < y → (x, y) ∉ M → h (x, y) ≤ c := by
      intro x y hx hy hnot; by_contra hlt; push Not at hlt; exact hnot (hNM ⟨hlt, hx, hy⟩)
    have hMswap_meas : MeasurableSet (Prod.swap ⁻¹' M) := hM_meas.preimage measurable_swap
    have hMswap_zero : volume (Prod.swap ⁻¹' M) = 0 := volume_preimage_swap_eq_zero hM_meas hM_zero
    have hstep1 : ∀ {ξ z : ℝ}, 0 < ξ → 0 < z →
        volume (Prod.mk z ⁻¹' (Prod.swap ⁻¹' M)) = 0 → h (ξ, z) ≤ c := by
      intro ξ z hξ hz hz_null
      obtain ⟨a, b, ha, hb, hx₃, haE, hbE, hx₃E, habM, hax₃M, hbx₃M⟩ :=
        exists_good_split_posQuadrant hξ hM_meas hM_zero
          (hMswap_meas.preimage measurable_prodMk_left) hz_null
      have hsum : a + b + (ξ - a - b) = ξ := by ring
      rw [← hsum]
      exact three_add_le_of_posQuadrant hc ha hb hx₃ hz
        (hle_of_notMem ha hz haE) (hle_of_notMem hb hz hbE) (hle_of_notMem hx₃ hz hx₃E)
        (hle_of_notMem ha hb habM) (hle_of_notMem ha hx₃ hax₃M) (hle_of_notMem hb hx₃ hbx₃M)
    have hae_z : ∀ᵐ z ∂volume, volume (Prod.mk z ⁻¹' (Prod.swap ⁻¹' M)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.measure_prod_null hMswap_meas] at hMswap_zero
      exact hMswap_zero
    let Bz : Set ℝ := {z : ℝ | volume (Prod.mk z ⁻¹' (Prod.swap ⁻¹' M)) ≠ 0}
    let Ez : Set ℝ := toMeasurable volume Bz
    have hEz_meas : MeasurableSet Ez := measurableSet_toMeasurable volume Bz
    have hEz_zero : volume Ez = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hae_z
    have hslice_zero_of_notMem :
        ∀ {z : ℝ}, z ∉ Ez → volume (Prod.mk z ⁻¹' (Prod.swap ⁻¹' M)) = 0 := by
      intro z hz; by_contra hne; exact hz (subset_toMeasurable volume Bz hne)
    refine iSup₂_le fun ξ₀ hξ₀ ↦ iSup₂_le fun η₀ hη₀ ↦ ?_
    obtain ⟨u, v, hu, hv, hy₃, huE, hvE, hy₃E, huvM, huy₃M, hvy₃M⟩ :=
      exists_good_split_posQuadrant hη₀ hM_meas hM_zero hEz_meas hEz_zero
    rw [hsym ξ₀ hξ₀ η₀ hη₀]
    have hsum_y : u + v + (η₀ - u - v) = η₀ := by ring
    rw [← hsum_y]
    refine three_add_le_of_posQuadrant hc hu hv hy₃ hξ₀ ?_ ?_ ?_
      (hle_of_notMem hu hv huvM) (hle_of_notMem hu hy₃ huy₃M) (hle_of_notMem hv hy₃ hvy₃M)
    · rw [hsym u hu ξ₀ hξ₀]; exact hstep1 hξ₀ hu (hslice_zero_of_notMem huE)
    · rw [hsym v hv ξ₀ hξ₀]; exact hstep1 hξ₀ hv (hslice_zero_of_notMem hvE)
    · rw [hsym (η₀ - u - v) hy₃ ξ₀ hξ₀]; exact hstep1 hξ₀ hy₃ (hslice_zero_of_notMem hy₃E)

/-- Positive-quadrant extension of `h : ℝ × ℝ → EReal`: agrees with `h` on `ℝ⁺ × ℝ⁺` and takes the
Lebesgue essential supremum `essSup h (volume.restrict (Ioi 0 ×ˢ Ioi 0))` outside `ℝ⁺ × ℝ⁺`. -/
def posQuadrantExtendEReal (h : ℝ × ℝ → EReal) (p : ℝ × ℝ) : EReal :=
  if 0 < p.1 ∧ 0 < p.2 then h p else essSup h (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))

theorem posQuadrantExtendEReal_def (h : ℝ × ℝ → EReal) (p : ℝ × ℝ) :
    posQuadrantExtendEReal h p =
      if 0 < p.1 ∧ 0 < p.2 then h p
      else essSup h (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := rfl

@[simp, grind =]
theorem posQuadrantExtendEReal_of_pos (h : ℝ × ℝ → EReal) {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) :
    posQuadrantExtendEReal h (ξ, η) = h (ξ, η) := by simp [posQuadrantExtendEReal, hξ, hη]

theorem posQuadrantExtendEReal_of_not_pos (h : ℝ × ℝ → EReal) {ξ η : ℝ}
    (hnot : ¬ (0 < ξ ∧ 0 < η)) :
    posQuadrantExtendEReal h (ξ, η) =
      essSup h (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := by
  simp [posQuadrantExtendEReal, hnot]

/-- If `h : ℝ × ℝ → EReal` is symmetric on `ℝ⁺ × ℝ⁺`, then `posQuadrantExtendEReal h` is symmetric
on `(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem isSymmDensity_posQuadrantExtendEReal {h : ℝ × ℝ → EReal}
    (hsym : ∀ x > 0, ∀ y > 0, h (x, y) = h (y, x)) :
    IsSymmDensity (posQuadrantExtendEReal h) := by
  intro ξ η _ _
  by_cases hpos : 0 < ξ ∧ 0 < η
  · rw [posQuadrantExtendEReal_of_pos h hpos.1 hpos.2,
      posQuadrantExtendEReal_of_pos h hpos.2 hpos.1]; exact hsym ξ hpos.1 η hpos.2
  · rw [posQuadrantExtendEReal_of_not_pos h hpos,
      posQuadrantExtendEReal_of_not_pos h (fun hp ↦ hpos ⟨hp.2, hp.1⟩)]

/-- If `h : ℝ × ℝ → EReal` is symmetric and Cartesian submaximal on `ℝ⁺ × ℝ⁺`, then its
essential-supremum extension `posQuadrantExtendEReal h` is Cartesian submaximal on
`(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem isCartesianSubmaximalEReal_posQuadrantExtendEReal {h : ℝ × ℝ → EReal}
    (hsym : ∀ x > 0, ∀ y > 0, h (x, y) = h (y, x))
    (hc : ∀ w₁ > 0, ∀ w₂ > 0, ∀ y > 0,
      h (w₁ + w₂, y) ≤ max (max (h (w₁, y)) (h (w₂, y))) (h (w₁, w₂))) :
    IsCartesianSubmaximalEReal (posQuadrantExtendEReal h) := by
  intro w₁ w₂ y _ _ _ _
  set M := essSup h (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))
  have hM_eq : M = ⨆ (x : ℝ) (_ : 0 < x) (z : ℝ) (_ : 0 < z), h (x, z) :=
    essSup_posQuadrant_eq_iSup hsym hc
  have hle_M : ∀ p : ℝ × ℝ, posQuadrantExtendEReal h p ≤ M := fun ⟨x, z⟩ ↦ by
    by_cases hxz : 0 < x ∧ 0 < z
    · rw [posQuadrantExtendEReal_of_pos h hxz.1 hxz.2, hM_eq]
      exact le_iSup₂_of_le x hxz.1 (le_iSup₂_of_le z hxz.2 le_rfl)
    · rw [posQuadrantExtendEReal_of_not_pos h hxz]
  by_cases h1 : 0 < w₁ ∧ 0 < w₂ ∧ 0 < y
  · obtain ⟨hw₁p, hw₂p, hyp⟩ := h1
    rw [posQuadrantExtendEReal_of_pos h (add_pos hw₁p hw₂p) hyp,
      posQuadrantExtendEReal_of_pos h hw₁p hyp, posQuadrantExtendEReal_of_pos h hw₂p hyp,
      posQuadrantExtendEReal_of_pos h hw₁p hw₂p]
    exact hc w₁ hw₁p w₂ hw₂p y hyp
  · refine (hle_M (w₁ + w₂, y)).trans ?_
    by_cases hw₁p : 0 < w₁
    · by_cases hw₂p : 0 < w₂
      · rw [posQuadrantExtendEReal_of_not_pos h (fun hp ↦ h1 ⟨hw₁p, hw₂p, hp.2⟩)]
        exact le_trans (le_max_left _ _) (le_max_left _ _)
      · rw [posQuadrantExtendEReal_of_not_pos h (fun hp ↦ hw₂p hp.2)]; exact le_max_right _ _
    · rw [posQuadrantExtendEReal_of_not_pos h (fun hp ↦ hw₁p hp.1)]
      exact le_trans (le_max_left _ _) (le_max_left _ _)

/-- If `h : ℝ × ℝ → EReal` is symmetric, Cartesian submaximal, and diagonal on `ℝ⁺ × ℝ⁺`, then
`posQuadrantExtendEReal h` is diagonal on `(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem isDiagDensityEReal_posQuadrantExtendEReal {h : ℝ × ℝ → EReal}
    (hsym : ∀ x > 0, ∀ y > 0, h (x, y) = h (y, x))
    (hc : ∀ w₁ > 0, ∀ w₂ > 0, ∀ y > 0,
      h (w₁ + w₂, y) ≤ max (max (h (w₁, y)) (h (w₂, y))) (h (w₁, w₂)))
    (hdiag : ∀ x > 0, ∀ y > 0, h (x, x) ≤ h (x, y)) :
    IsDiagDensityEReal (posQuadrantExtendEReal h) := by
  rw [isDiagDensityEReal_iff]
  refine ⟨isSymmDensity_posQuadrantExtendEReal hsym, fun ξ η _ _ ↦ ?_⟩
  by_cases hξ : 0 < ξ
  · by_cases hη : 0 < η
    · rw [posQuadrantExtendEReal_of_pos h hξ hξ, posQuadrantExtendEReal_of_pos h hξ hη]
      exact hdiag ξ hξ η hη
    · rw [posQuadrantExtendEReal_of_pos h hξ hξ,
        posQuadrantExtendEReal_of_not_pos h (fun hp ↦ hη hp.2),
        essSup_posQuadrant_eq_iSup hsym hc]
      exact le_iSup₂_of_le ξ hξ (le_iSup₂_of_le ξ hξ le_rfl)
  · rw [posQuadrantExtendEReal_of_not_pos h (fun hp ↦ hξ hp.1),
      posQuadrantExtendEReal_of_not_pos h (fun hp ↦ hξ hp.1)]

/-- Positive-quadrant extension of a real-valued density `h : ℝ × ℝ → ℝ`: agrees with `h` on
`ℝ⁺ × ℝ⁺` and takes the Lebesgue essential supremum `essSup h (volume.restrict (Ioi 0 ×ˢ Ioi 0))`
outside `ℝ⁺ × ℝ⁺`. -/
def posQuadrantExtend (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.1 ∧ 0 < p.2 then h p else essSup h (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))

theorem posQuadrantExtend_def (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    posQuadrantExtend h p =
      if 0 < p.1 ∧ 0 < p.2 then h p
      else essSup h (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := rfl

@[simp, grind =]
theorem posQuadrantExtend_of_pos (h : ℝ × ℝ → ℝ) {ξ η : ℝ} (hξ : 0 < ξ) (hη : 0 < η) :
    posQuadrantExtend h (ξ, η) = h (ξ, η) := by simp [posQuadrantExtend, hξ, hη]

theorem posQuadrantExtend_of_not_pos (h : ℝ × ℝ → ℝ) {ξ η : ℝ} (hnot : ¬ (0 < ξ ∧ 0 < η)) :
    posQuadrantExtend h (ξ, η) = essSup h (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := by
  simp [posQuadrantExtend, hnot]

private lemma coe_posQuadrant_submax {h : ℝ × ℝ → ℝ}
    (hc : ∀ w₁ > 0, ∀ w₂ > 0, ∀ y > 0,
      h (w₁ + w₂, y) ≤ max (max (h (w₁, y)) (h (w₂, y))) (h (w₁, w₂))) :
    ∀ w₁ > 0, ∀ w₂ > 0, ∀ y > 0, (h (w₁ + w₂, y) : EReal) ≤
      max (max (h (w₁, y) : EReal) (h (w₂, y) : EReal)) (h (w₁, w₂) : EReal) := fun w₁ hw₁ w₂ hw₂
  y hy ↦ by simp only [← ereal_coe_max, EReal.coe_le_coe_iff]; exact hc w₁ hw₁ w₂ hw₂ y hy

/-- For a real-valued density `h : ℝ × ℝ → ℝ` bounded above, symmetric, and Cartesian submaximal on
`ℝ⁺ × ℝ⁺`, its Lebesgue essential supremum on `ℝ⁺ × ℝ⁺` equals `sSup (h '' (Ioi 0 ×ˢ Ioi 0))`. -/
theorem essSup_real_posQuadrant_eq_sSup {h : ℝ × ℝ → ℝ}
    (hbdd : BddAbove (h '' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))))
    (hsym : ∀ x > 0, ∀ y > 0, h (x, y) = h (y, x))
    (hc : ∀ w₁ > 0, ∀ w₂ > 0, ∀ y > 0,
      h (w₁ + w₂, y) ≤ max (max (h (w₁, y)) (h (w₂, y))) (h (w₁, w₂))) :
    essSup h (volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) =
      sSup (h '' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) := by
  set Q : Set (ℝ × ℝ) := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  have hQ_meas : MeasurableSet Q := isOpen_Ioi.measurableSet.prod isOpen_Ioi.measurableSet
  set S : ℝ := sSup (h '' Q)
  let A : Set ℝ := {a : ℝ | volume.restrict Q {p : ℝ × ℝ | a < h p} = 0}
  have hS_mem : S ∈ A := by
    simp only [A, Set.mem_ofPred_eq, Measure.restrict_apply' hQ_meas]
    have hemp : {p : ℝ × ℝ | S < h p} ∩ Q = ∅ := by
      ext p; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun hlt hpQ ↦ hlt.not_ge (le_csSup hbdd ⟨p, hpQ, rfl⟩)
    rw [hemp, measure_empty]
  have hle_of_mem : ∀ a ∈ A, S ≤ a := fun a ha ↦ by
    let hE : ℝ × ℝ → EReal := fun p ↦ (h p : EReal)
    have haE : volume.restrict Q {p : ℝ × ℝ | (a : EReal) < hE p} = 0 := by
      change volume.restrict Q {p : ℝ × ℝ | a < h p} = 0 at ha
      simpa [hE, EReal.coe_lt_coe_iff] using ha
    have hsup_le : essSup hE (volume.restrict Q) ≤ (a : EReal) := by
      rw [essSup_eq_sInf]; exact sInf_le haE
    rw [essSup_posQuadrant_eq_iSup (fun x hx y hy ↦ by simp [hE, hsym x hx y hy])
      (coe_posQuadrant_submax hc)] at hsup_le
    refine csSup_le ⟨h (1, 1), (1, 1), ⟨zero_lt_one, zero_lt_one⟩, rfl⟩ ?_
    rintro _ ⟨⟨ξ, η⟩, ⟨hξ, hη⟩, rfl⟩
    have hinner : hE (ξ, η) ≤ ⨆ z, ⨆ (_ : 0 < z), hE (ξ, z) :=
      le_iSup₂ (f := fun z (_ : 0 < z) ↦ hE (ξ, z)) η hη
    exact EReal.coe_le_coe_iff.mp ((le_iSup₂_of_le ξ hξ hinner).trans hsup_le)
  rw [essSup_eq_sInf]
  exact le_antisymm (csInf_le ⟨S, hle_of_mem⟩ hS_mem) (le_csInf ⟨S, hS_mem⟩ hle_of_mem)

/-- Under `BddAbove`, symmetry, and Cartesian submaximality on `ℝ⁺ × ℝ⁺`, coercing
`posQuadrantExtend h` to `EReal` agrees with `posQuadrantExtendEReal` of the coerced density. -/
theorem posQuadrantExtendEReal_coe {h : ℝ × ℝ → ℝ}
    (hbdd : BddAbove (h '' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))))
    (hsym : ∀ x > 0, ∀ y > 0, h (x, y) = h (y, x))
    (hc : ∀ w₁ > 0, ∀ w₂ > 0, ∀ y > 0,
      h (w₁ + w₂, y) ≤ max (max (h (w₁, y)) (h (w₂, y))) (h (w₁, w₂)))
    (p : ℝ × ℝ) :
    posQuadrantExtendEReal (fun q ↦ (h q : EReal)) p = (posQuadrantExtend h p : EReal) := by
  rcases p with ⟨ξ, η⟩
  by_cases hpos : 0 < ξ ∧ 0 < η
  · rw [posQuadrantExtendEReal_of_pos _ hpos.1 hpos.2, posQuadrantExtend_of_pos h hpos.1 hpos.2]
  · rw [posQuadrantExtendEReal_of_not_pos _ hpos, posQuadrantExtend_of_not_pos h hpos,
      essSup_real_posQuadrant_eq_sSup hbdd hsym hc]
    let hE : ℝ × ℝ → EReal := fun q ↦ (h q : EReal)
    change essSup hE _ = _
    rw [essSup_posQuadrant_eq_iSup (fun x hx y hy ↦ by simp [hE, hsym x hx y hy])
      (coe_posQuadrant_submax hc)]
    refine le_antisymm
      (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦
        EReal.coe_le_coe_iff.mpr (le_csSup hbdd ⟨(x, y), ⟨hx, hy⟩, rfl⟩)) ?_
    obtain ⟨B, hB⟩ := hbdd
    set M : EReal := ⨆ (x : ℝ) (_ : 0 < x) (y : ℝ) (_ : 0 < y), hE (x, y)
    have hM_lt_top : M < ⊤ :=
      (iSup₂_le fun x hx ↦ iSup₂_le fun y hy ↦
        EReal.coe_le_coe_iff.mpr (hB ⟨(x, y), ⟨hx, hy⟩, rfl⟩)).trans_lt (EReal.coe_lt_top B)
    have hbot_lt_M : ⊥ < M :=
      (EReal.bot_lt_coe (h (1, 1))).trans_le
        (le_iSup₂_of_le 1 zero_lt_one (le_iSup₂_of_le 1 zero_lt_one le_rfl))
    lift M to ℝ using ⟨hM_lt_top.ne, hbot_lt_M.ne'⟩ with m hm
    rw [EReal.coe_le_coe_iff]
    refine csSup_le ⟨h (1, 1), (1, 1), ⟨zero_lt_one, zero_lt_one⟩, rfl⟩ ?_
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    have hx' : 0 < x := hx; have hy' : 0 < y := hy
    exact EReal.coe_le_coe_iff.mp (hm ▸ le_iSup₂_of_le x hx' (le_iSup₂_of_le y hy' le_rfl))

/-- If `h : ℝ × ℝ → ℝ` is symmetric on `ℝ⁺ × ℝ⁺`, then `posQuadrantExtend h` is symmetric on
`(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem isSymmDensity_posQuadrantExtend {h : ℝ × ℝ → ℝ}
    (hsym : ∀ x > 0, ∀ y > 0, h (x, y) = h (y, x)) :
    IsSymmDensity (posQuadrantExtend h) := by
  intro ξ η _ _
  by_cases hpos : 0 < ξ ∧ 0 < η
  · rw [posQuadrantExtend_of_pos h hpos.1 hpos.2, posQuadrantExtend_of_pos h hpos.2 hpos.1]
    exact hsym ξ hpos.1 η hpos.2
  · rw [posQuadrantExtend_of_not_pos h hpos,
      posQuadrantExtend_of_not_pos h (fun hp ↦ hpos ⟨hp.2, hp.1⟩)]

/-- If `h : ℝ × ℝ → ℝ` is bounded above, symmetric, and Cartesian submaximal on `ℝ⁺ × ℝ⁺`, then
its essential-supremum extension `posQuadrantExtend h` is Cartesian submaximal on
`(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem isCartesianSubmaximal_posQuadrantExtend {h : ℝ × ℝ → ℝ}
    (hbdd : BddAbove (h '' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))))
    (hsym : ∀ x > 0, ∀ y > 0, h (x, y) = h (y, x))
    (hc : ∀ w₁ > 0, ∀ w₂ > 0, ∀ y > 0,
      h (w₁ + w₂, y) ≤ max (max (h (w₁, y)) (h (w₂, y))) (h (w₁, w₂))) :
    IsCartesianSubmaximal (posQuadrantExtend h) := by
  rw [← isCartesianSubmaximalEReal_coe_iff]
  have heq : (fun p : ℝ × ℝ ↦ (posQuadrantExtend h p : EReal)) =
      posQuadrantExtendEReal (fun p ↦ (h p : EReal)) :=
    funext fun p ↦ (posQuadrantExtendEReal_coe hbdd hsym hc p).symm
  rw [heq]
  exact isCartesianSubmaximalEReal_posQuadrantExtendEReal
    (fun x hx y hy ↦ by rw [hsym x hx y hy]) (coe_posQuadrant_submax hc)

/-- If `h : ℝ × ℝ → ℝ` is bounded above, symmetric, Cartesian submaximal, and diagonal on
`ℝ⁺ × ℝ⁺`, then `posQuadrantExtend h` is diagonal on `(ℝ \ {0}) × (ℝ \ {0})`. -/
theorem isDiagDensity_posQuadrantExtend {h : ℝ × ℝ → ℝ}
    (hbdd : BddAbove (h '' (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))))
    (hsym : ∀ x > 0, ∀ y > 0, h (x, y) = h (y, x))
    (hc : ∀ w₁ > 0, ∀ w₂ > 0, ∀ y > 0,
      h (w₁ + w₂, y) ≤ max (max (h (w₁, y)) (h (w₂, y))) (h (w₁, w₂)))
    (hdiag : ∀ x > 0, ∀ y > 0, h (x, x) ≤ h (x, y)) :
    IsDiagDensity (posQuadrantExtend h) := by
  rw [← isDiagDensityEReal_coe_iff]
  have heq : (fun p : ℝ × ℝ ↦ (posQuadrantExtend h p : EReal)) =
      posQuadrantExtendEReal (fun p ↦ (h p : EReal)) :=
    funext fun p ↦ (posQuadrantExtendEReal_coe hbdd hsym hc p).symm
  rw [heq]
  exact isDiagDensityEReal_posQuadrantExtendEReal (fun x hx y hy ↦ by rw [hsym x hx y hy])
    (coe_posQuadrant_submax hc) (fun x hx y hy ↦ EReal.coe_le_coe_iff.mpr (hdiag x hx y hy))

end PositiveQuadrantExtension

end Papers.arxiv_2501_02218

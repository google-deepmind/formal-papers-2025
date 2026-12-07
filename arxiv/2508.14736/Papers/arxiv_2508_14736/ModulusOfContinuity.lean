module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damião J. Araújo, Aelson Sobral, Eduardo V.
   Teixeira, José Miguel Urbano, "Borderline regularity in singular free boundary problems",
   arXiv:2508.14736, https://arxiv.org/abs/2508.14736, DOI:
   https://doi.org/10.1080/03605302.2026.2704981. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Moduli of Continuity and Continuous Dyadic Interpolants

This module formalizes the modulus-of-continuity interface and the continuous dyadic
interpolant construction used in Section 5 (`\label{C1 regularity at free boundary}`) of
*Borderline regularity in singular free boundary problems* (`arXiv:2508.14736v1`,
`ASTU4-FINAL.tex`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.14736».exists_dyadic_le_lt` and
  `Papers.«arxiv-2508.14736».exists_dyadic_lt_le`: dyadic scale bracketing lemmas for `r < 1`
  and `0 < t`.
* `Papers.«arxiv-2508.14736».IsModulusOfContinuity`: predicate for a continuous, nondecreasing
  function on `[0, ∞)` vanishing at `0`, with algebraic closure properties (`add`, `const_mul`,
  `mul_const`, `min`, `max`, `mul`, `comp`), power-law moduli (`isModulusOfContinuity_rpow`,
  `isModulusOfContinuity_mul_rpow`), and non-vacuity / non-tautology witnesses.
* `Papers.«arxiv-2508.14736».dyadicModulus`: continuous, monotone piecewise-linear dyadic
  interpolant of an antitone nonnegative null sequence `a : ℕ → ℝ`, with continuity
  (`continuous_dyadicModulus`, `continuousOn_dyadicModulus`), modulus-of-continuity witness
  (`isModulusOfContinuity_dyadicModulus`), and dyadic lower bounds
  (`le_dyadicModulus_of_pow_le`, `le_dyadicModulus_of_pow_lt`).

## Source correspondence

Corresponds to Section 5 (`\label{C1 regularity at free boundary}`) of `ASTU4-FINAL.tex`
(`arXiv:2508.14736v1`):
* Dyadic modulus construction: `IsModulusOfContinuity`, `dyadicModulus`,
  `isModulusOfContinuity_dyadicModulus`, `le_dyadicModulus_of_pow_le`,
  `le_dyadicModulus_of_pow_lt`.

## Formalization notes

* In `ASTU4-FINAL.tex` (`arXiv:2508.14736v1`, Section 5,
  `\label{C1 regularity at free boundary}`), the modulus of continuity built from the dyadic decay
  sequence is defined as a piecewise constant step function, which is discontinuous at dyadic
  points `2⁻¹ ^ k`. We instead define `dyadicModulus` as the supremum of saturated linear ramps
  connecting `(0, 0)` to `(2⁻¹ ^ (n + 1), a n)`, which yields a genuinely continuous modulus of
  continuity (`isModulusOfContinuity_dyadicModulus`) while still dominating the dyadic decay
  sequence (`le_dyadicModulus_of_pow_le`, `le_dyadicModulus_of_pow_lt`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open Filter Metric Set Topology

/-! ### Dyadic Bracket Helpers -/

section Helpers

/-- For `r < 1` and `0 < t < 1`, there exists `k : ℕ` such that `r ^ (k + 1) ≤ t < r ^ k`. -/
theorem exists_dyadic_le_lt {r t : ℝ} (hr1 : r < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ k : ℕ, r ^ (k + 1) ≤ t ∧ t < r ^ k := by
  let P : ℕ → Prop := fun n ↦ r ^ n ≤ t
  have hP : ∃ n : ℕ, P n := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one ht0 hr1; exact ⟨n, hn.le⟩
  classical
  have hm0 : Nat.find hP ≠ 0 := fun hm ↦ by
    have hs := Nat.find_spec hP; simp only [P] at hs; rw [hm, pow_zero] at hs; linarith
  obtain ⟨k, hkm⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  exact ⟨k, by have hs := Nat.find_spec hP; rwa [hkm] at hs,
    not_le.1 (Nat.find_min hP (hkm ▸ Nat.lt_succ_self k))⟩

/-- For `r < 1` and `0 < t ≤ 1`, there exists `k : ℕ` such that `r ^ (k + 1) < t ≤ r ^ k`. -/
theorem exists_dyadic_lt_le {r t : ℝ} (hr1 : r < 1) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ k : ℕ, r ^ (k + 1) < t ∧ t ≤ r ^ k := by
  let P : ℕ → Prop := fun n ↦ r ^ n < t
  have hP : ∃ n : ℕ, P n := exists_pow_lt_of_lt_one ht0 hr1
  classical
  have hm0 : Nat.find hP ≠ 0 := fun hm ↦ by
    have hs := Nat.find_spec hP; simp only [P] at hs; rw [hm, pow_zero] at hs; linarith
  obtain ⟨k, hkm⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  exact ⟨k, by have hs := Nat.find_spec hP; rwa [hkm] at hs,
    not_lt.1 (Nat.find_min hP (hkm ▸ Nat.lt_succ_self k))⟩

end Helpers

/-! ### Moduli of Continuity -/

section ModulusOfContinuity

/-- A function `ω : ℝ → ℝ` is a **modulus of continuity** if it is continuous on `[0, ∞)`,
nondecreasing on `[0, ∞)`, and satisfies `ω 0 = 0`. -/
def IsModulusOfContinuity (ω : ℝ → ℝ) : Prop :=
  ContinuousOn ω (Ici 0) ∧ MonotoneOn ω (Ici 0) ∧ ω 0 = 0

/-- Definitional unfolding of `IsModulusOfContinuity`. -/
theorem isModulusOfContinuity_def {ω : ℝ → ℝ} :
    IsModulusOfContinuity ω ↔ ContinuousOn ω (Ici 0) ∧ MonotoneOn ω (Ici 0) ∧ ω 0 = 0 := by rfl

/-- Characterization of `IsModulusOfContinuity`. -/
@[simp, grind =]
theorem isModulusOfContinuity_iff {ω : ℝ → ℝ} :
    IsModulusOfContinuity ω ↔ ContinuousOn ω (Ici 0) ∧ MonotoneOn ω (Ici 0) ∧ ω 0 = 0 := by rfl

/-- A modulus of continuity is continuous on `[0, ∞)`. -/
theorem IsModulusOfContinuity.continuousOn {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω) :
    ContinuousOn ω (Ici 0) := hω.1

/-- A modulus of continuity is nondecreasing on `[0, ∞)`. -/
theorem IsModulusOfContinuity.monotoneOn {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω) :
    MonotoneOn ω (Ici 0) := hω.2.1

/-- A modulus of continuity vanishes at `0`. -/
theorem IsModulusOfContinuity.map_zero {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω) :
    ω 0 = 0 := hω.2.2

/-- A modulus of continuity is nonnegative on `[0, ∞)`. -/
theorem IsModulusOfContinuity.nonneg {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ω t := by
  simpa [hω.map_zero] using hω.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 ht) ht

/-- Monotonicity evaluation for a modulus of continuity on `[0, ∞)`. -/
theorem IsModulusOfContinuity.le_of_le {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : ω s ≤ ω t :=
  hω.monotoneOn (mem_Ici.2 hs) (mem_Ici.2 (hs.trans hst)) hst

/-- A modulus of continuity tends to `0` from the right at `0` along `𝓝[≥] 0`. -/
theorem IsModulusOfContinuity.tendsto_zero {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω) :
    Tendsto ω (𝓝[≥] 0) (𝓝 0) := by
  simpa [hω.map_zero] using (hω.continuousOn 0 (mem_Ici.2 le_rfl)).tendsto

/-- A modulus of continuity tends to `0` along `𝓝[>] 0`. -/
theorem IsModulusOfContinuity.tendsto_zero_nhdsGT {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω) :
    Tendsto ω (𝓝[>] 0) (𝓝 0) :=
  hω.tendsto_zero.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)

/-- A function agreeing with a modulus of continuity on `[0, ∞)` is a modulus of continuity. -/
theorem IsModulusOfContinuity.congr {ω₁ ω₂ : ℝ → ℝ} (hω₁ : IsModulusOfContinuity ω₁)
    (h : EqOn ω₁ ω₂ (Ici 0)) : IsModulusOfContinuity ω₂ :=
  ⟨hω₁.continuousOn.congr h.symm, hω₁.monotoneOn.congr h,
    (h (mem_Ici.2 le_rfl)).symm.trans hω₁.map_zero⟩

/-- Two functions agreeing on `[0, ∞)` are simultaneously moduli of continuity. -/
theorem isModulusOfContinuity_congr {ω₁ ω₂ : ℝ → ℝ} (h : EqOn ω₁ ω₂ (Ici 0)) :
    IsModulusOfContinuity ω₁ ↔ IsModulusOfContinuity ω₂ :=
  ⟨fun h1 ↦ h1.congr h, fun h2 ↦ h2.congr h.symm⟩

/-- The zero function is a modulus of continuity. -/
theorem isModulusOfContinuity_zero : IsModulusOfContinuity (0 : ℝ → ℝ) :=
  ⟨continuousOn_const, monotoneOn_const, rfl⟩

/-- The identity function `id : ℝ → ℝ` is a modulus of continuity. -/
theorem isModulusOfContinuity_id : IsModulusOfContinuity id :=
  ⟨continuousOn_id, monotoneOn_id, rfl⟩

/-- The power function `t ↦ t ^ γ` is a modulus of continuity for every `γ > 0`. -/
theorem isModulusOfContinuity_rpow {γ : ℝ} (hγ : 0 < γ) :
    IsModulusOfContinuity (fun t : ℝ ↦ t ^ γ) :=
  ⟨Continuous.continuousOn (continuous_id.rpow_const fun _ ↦ Or.inr hγ.le),
    fun _ hx _ _ hxy ↦ Real.rpow_le_rpow hx hxy hγ.le, Real.zero_rpow hγ.ne'⟩

/-- Any nonnegative multiple `t ↦ δ * t ^ γ` with `γ > 0` is a modulus of continuity. -/
theorem isModulusOfContinuity_mul_rpow {δ γ : ℝ} (hδ : 0 ≤ δ) (hγ : 0 < γ) :
    IsModulusOfContinuity (fun t : ℝ ↦ δ * t ^ γ) :=
  ⟨continuousOn_const.mul (isModulusOfContinuity_rpow hγ).continuousOn,
    fun _ hx _ _ hxy ↦ mul_le_mul_of_nonneg_left
      ((isModulusOfContinuity_rpow hγ).le_of_le hx hxy) hδ,
    by simp [Real.zero_rpow hγ.ne']⟩

/-- The pointwise sum of two moduli of continuity is a modulus of continuity. -/
theorem IsModulusOfContinuity.add {ω₁ ω₂ : ℝ → ℝ} (h₁ : IsModulusOfContinuity ω₁)
    (h₂ : IsModulusOfContinuity ω₂) : IsModulusOfContinuity (fun t ↦ ω₁ t + ω₂ t) :=
  ⟨h₁.continuousOn.add h₂.continuousOn, h₁.monotoneOn.add h₂.monotoneOn,
    by simp [h₁.map_zero, h₂.map_zero]⟩

/-- A nonnegative scalar multiple `t ↦ c * ω t` of a modulus of continuity is a modulus of
continuity. -/
theorem IsModulusOfContinuity.const_mul {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω)
    {c : ℝ} (hc : 0 ≤ c) : IsModulusOfContinuity (fun t ↦ c * ω t) :=
  ⟨continuousOn_const.mul hω.continuousOn,
    fun _ hx _ hy hxy ↦ mul_le_mul_of_nonneg_left (hω.monotoneOn hx hy hxy) hc,
    by simp [hω.map_zero]⟩

/-- A nonnegative right scalar multiple `t ↦ ω t * c` of a modulus of continuity is a modulus
of continuity. -/
theorem IsModulusOfContinuity.mul_const {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω)
    {c : ℝ} (hc : 0 ≤ c) : IsModulusOfContinuity (fun t ↦ ω t * c) := by
  simpa [mul_comm] using hω.const_mul hc

/-- The pointwise minimum of two moduli of continuity is a modulus of continuity. -/
theorem IsModulusOfContinuity.min {ω₁ ω₂ : ℝ → ℝ} (h₁ : IsModulusOfContinuity ω₁)
    (h₂ : IsModulusOfContinuity ω₂) : IsModulusOfContinuity (fun t ↦ min (ω₁ t) (ω₂ t)) :=
  ⟨fun x hx ↦ (h₁.continuousOn x hx).min (h₂.continuousOn x hx),
    fun _ hx _ hy hxy ↦ min_le_min (h₁.monotoneOn hx hy hxy) (h₂.monotoneOn hx hy hxy),
    by simp [h₁.map_zero, h₂.map_zero]⟩

/-- The pointwise maximum of two moduli of continuity is a modulus of continuity. -/
theorem IsModulusOfContinuity.max {ω₁ ω₂ : ℝ → ℝ} (h₁ : IsModulusOfContinuity ω₁)
    (h₂ : IsModulusOfContinuity ω₂) : IsModulusOfContinuity (fun t ↦ max (ω₁ t) (ω₂ t)) :=
  ⟨fun x hx ↦ (h₁.continuousOn x hx).max (h₂.continuousOn x hx),
    fun _ hx _ hy hxy ↦ max_le_max (h₁.monotoneOn hx hy hxy) (h₂.monotoneOn hx hy hxy),
    by simp [h₁.map_zero, h₂.map_zero]⟩

/-- The pointwise product of two moduli of continuity is a modulus of continuity. -/
theorem IsModulusOfContinuity.mul {ω₁ ω₂ : ℝ → ℝ} (h₁ : IsModulusOfContinuity ω₁)
    (h₂ : IsModulusOfContinuity ω₂) : IsModulusOfContinuity (fun t ↦ ω₁ t * ω₂ t) :=
  ⟨h₁.continuousOn.mul h₂.continuousOn,
    fun _ hx _ hy hxy ↦ mul_le_mul (h₁.monotoneOn hx hy hxy) (h₂.monotoneOn hx hy hxy)
      (h₂.nonneg hx) (h₁.nonneg hy),
    by simp [h₁.map_zero, h₂.map_zero]⟩

/-- The composition of two moduli of continuity is a modulus of continuity. -/
theorem IsModulusOfContinuity.comp {ω₁ ω₂ : ℝ → ℝ} (h₁ : IsModulusOfContinuity ω₁)
    (h₂ : IsModulusOfContinuity ω₂) : IsModulusOfContinuity (fun t ↦ ω₁ (ω₂ t)) :=
  have hmap : MapsTo ω₂ (Ici 0) (Ici 0) := fun _ ht ↦ mem_Ici.2 (h₂.nonneg ht)
  ⟨h₁.continuousOn.comp h₂.continuousOn hmap, h₁.monotoneOn.comp h₂.monotoneOn hmap,
    by simp [h₂.map_zero, h₁.map_zero]⟩

/-- Non-vacuity witness for `IsModulusOfContinuity`. -/
theorem exists_isModulusOfContinuity : ∃ ω : ℝ → ℝ, IsModulusOfContinuity ω :=
  ⟨id, isModulusOfContinuity_id⟩

/-- Non-tautology witness showing `IsModulusOfContinuity` does not hold for all functions. -/
theorem exists_not_isModulusOfContinuity : ∃ ω : ℝ → ℝ, ¬ IsModulusOfContinuity ω :=
  ⟨fun _ ↦ 1, fun h ↦ by linarith [h.map_zero]⟩

end ModulusOfContinuity

/-! ### Continuous Dyadic Modulus Interpolant -/

section DyadicModulus

/-- Piecewise-linear continuous modulus built from a sequence `a : ℕ → ℝ` via the supremum of
saturated linear ramps connecting `(0, 0)` to `((2⁻¹) ^ (n + 1), a n)`. -/
def dyadicModulus (a : ℕ → ℝ) (ρ : ℝ) : ℝ :=
  ⨆ n : ℕ, min (a n) (max 0 ((2 : ℝ) ^ (n + 1) * a n * ρ))

/-- Definitional unfolding of `dyadicModulus`. -/
theorem dyadicModulus_def (a : ℕ → ℝ) (ρ : ℝ) :
    dyadicModulus a ρ =
      ⨆ n : ℕ, min (a n) (max 0 ((2 : ℝ) ^ (n + 1) * a n * ρ)) := by rfl

private lemma bddAbove_dyadicModulus_range {a : ℕ → ℝ} (ha_anti : Antitone a) (ρ : ℝ) :
    BddAbove (Set.range fun n : ℕ ↦ min (a n) (max 0 ((2 : ℝ) ^ (n + 1) * a n * ρ))) :=
  ⟨a 0, by rintro _ ⟨n, rfl⟩; exact (min_le_left _ _).trans (ha_anti (Nat.zero_le n))⟩

/-- `dyadicModulus a` vanishes on `(-∞, 0]` whenever `a` is nonnegative. -/
theorem dyadicModulus_nonpos {a : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a k) {ρ : ℝ} (hρ : ρ ≤ 0) :
    dyadicModulus a ρ = 0 := by
  have hterm : ∀ n : ℕ, min (a n) (max 0 ((2 : ℝ) ^ (n + 1) * a n * ρ)) = 0 := fun n ↦ by
    have hmul : (2 : ℝ) ^ (n + 1) * a n * ρ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (ha0 n)) hρ
    rw [max_eq_left hmul, min_eq_right (ha0 n)]
  simp only [dyadicModulus_def, hterm]
  exact ciSup_const

/-- `dyadicModulus a 0 = 0` whenever `a` is nonnegative. -/
@[simp]
theorem dyadicModulus_zero {a : ℕ → ℝ} (ha0 : ∀ k, 0 ≤ a k) : dyadicModulus a 0 = 0 :=
  dyadicModulus_nonpos ha0 le_rfl

/-- `dyadicModulus a` is nonnegative whenever `a` is antitone and nonnegative. -/
theorem dyadicModulus_nonneg {a : ℕ → ℝ} (ha_anti : Antitone a) (ha0 : ∀ k, 0 ≤ a k)
    (ρ : ℝ) : 0 ≤ dyadicModulus a ρ := by
  rw [dyadicModulus_def]
  exact (le_min (ha0 0) (le_max_left _ _)).trans
    (le_ciSup (bddAbove_dyadicModulus_range ha_anti ρ) 0)

/-- `dyadicModulus a` is bounded above by `a 0` whenever `a` is antitone. -/
theorem dyadicModulus_le_head {a : ℕ → ℝ} (ha_anti : Antitone a) (ρ : ℝ) :
    dyadicModulus a ρ ≤ a 0 := by
  rw [dyadicModulus_def]
  exact ciSup_le fun n ↦ (min_le_left _ _).trans (ha_anti (Nat.zero_le n))

/-- `dyadicModulus a` is monotone on `ℝ` whenever `a` is antitone and nonnegative. -/
theorem monotone_dyadicModulus {a : ℕ → ℝ} (ha_anti : Antitone a) (ha0 : ∀ k, 0 ≤ a k) :
    Monotone (dyadicModulus a) := by
  intro ρ₁ ρ₂ hρ
  simp only [dyadicModulus_def]
  refine ciSup_mono (bddAbove_dyadicModulus_range ha_anti ρ₂) fun n ↦
    min_le_min le_rfl (max_le_max le_rfl (mul_le_mul_of_nonneg_left hρ
      (mul_nonneg (by positivity) (ha0 n))))

/-- Lower bound at dyadic scales: if `(2⁻¹ : ℝ) ^ (k + 1) ≤ ρ`, then `a k ≤ dyadicModulus a ρ`. -/
theorem le_dyadicModulus_of_pow_le {a : ℕ → ℝ} (ha_anti : Antitone a) (ha0 : ∀ k, 0 ≤ a k)
    (k : ℕ) {ρ : ℝ} (hρ : (2⁻¹ : ℝ) ^ (k + 1) ≤ ρ) : a k ≤ dyadicModulus a ρ := by
  have h1 : 1 ≤ (2 : ℝ) ^ (k + 1) * ρ := by
    calc (1 : ℝ) = (2 : ℝ) ^ (k + 1) * (2⁻¹ : ℝ) ^ (k + 1) := by rw [← mul_pow]; norm_num
      _ ≤ (2 : ℝ) ^ (k + 1) * ρ := mul_le_mul_of_nonneg_left hρ (by positivity)
  have hak : a k ≤ (2 : ℝ) ^ (k + 1) * a k * ρ := by
    calc a k = a k * 1 := (mul_one _).symm
      _ ≤ a k * ((2 : ℝ) ^ (k + 1) * ρ) := mul_le_mul_of_nonneg_left h1 (ha0 k)
      _ = (2 : ℝ) ^ (k + 1) * a k * ρ := by ring
  rw [dyadicModulus_def]
  exact (min_eq_left (hak.trans (le_max_right _ _))) ▸
    le_ciSup (bddAbove_dyadicModulus_range ha_anti ρ) k

/-- Strict-scale variant: if `(2⁻¹ : ℝ) ^ (k + 1) < ρ`, then `a k ≤ dyadicModulus a ρ`. -/
theorem le_dyadicModulus_of_pow_lt {a : ℕ → ℝ} (ha_anti : Antitone a) (ha0 : ∀ k, 0 ≤ a k)
    (k : ℕ) {ρ : ℝ} (hρ : (2⁻¹ : ℝ) ^ (k + 1) < ρ) : a k ≤ dyadicModulus a ρ :=
  le_dyadicModulus_of_pow_le ha_anti ha0 k hρ.le

/-- `dyadicModulus a` is continuous on `ℝ` whenever `a` is antitone, nonnegative, and tends
to `0`. -/
theorem continuous_dyadicModulus {a : ℕ → ℝ} (ha_anti : Antitone a) (ha0 : ∀ k, 0 ≤ a k)
    (halim : Tendsto a atTop (𝓝 0)) : Continuous (dyadicModulus a) := by
  rw [continuous_iff_continuousAt]
  intro ρ₀
  rcases lt_trichotomy ρ₀ 0 with hlt | rfl | hgt
  · exact continuousAt_const.congr (Filter.EventuallyEq.symm
      (_root_.eventually_nhds_iff.2 ⟨Iio 0, fun ρ hρ ↦
        dyadicModulus_nonpos ha0 (le_of_lt hρ), isOpen_Iio, hlt⟩))
  · rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 halim) (ε / 2) (half_pos hε)
    have haN : a N < ε / 2 := by
      have hdist := hN N le_rfl; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (ha0 N)] at hdist
    let δ : ℝ := (ε / 2) / ((2 : ℝ) ^ N * (a 0 + 1))
    have hδ_pos : 0 < δ :=
      div_pos (half_pos hε) (mul_pos (by positivity) (by linarith [ha0 0]))
    refine ⟨δ, hδ_pos, fun {ρ} hρ ↦ ?_⟩
    rw [Real.dist_eq, dyadicModulus_zero ha0, sub_zero,
      abs_of_nonneg (dyadicModulus_nonneg ha_anti ha0 ρ)]
    rcases le_or_gt ρ 0 with hρ0 | hρ0
    · rw [dyadicModulus_nonpos ha0 hρ0]; exact hε
    · have hρδ : ρ < δ := by simpa [Real.dist_eq, sub_zero, abs_of_pos hρ0] using hρ
      have hsup : dyadicModulus a ρ ≤ ε / 2 := by
        rw [dyadicModulus_def]
        refine ciSup_le fun n ↦ ?_
        rcases lt_or_ge n N with hn | hn
        · refine (min_le_right _ _).trans (max_le (half_pos hε).le ?_)
          have h21 : (2 : ℝ) ^ (n + 1) * a n ≤ (2 : ℝ) ^ N * (a 0 + 1) :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) hn)
              (by linarith [ha_anti (Nat.zero_le n)]) (ha0 n) (by positivity)
          have hmul_nonneg : 0 ≤ (2 : ℝ) ^ N * (a 0 + 1) :=
            mul_nonneg (by positivity) (by linarith [ha0 0])
          have h2N : (2 : ℝ) ^ N ≠ 0 := pow_ne_zero N two_ne_zero
          have ha1 : a 0 + 1 ≠ 0 := by linarith [ha0 0]
          calc (2 : ℝ) ^ (n + 1) * a n * ρ ≤ (2 : ℝ) ^ N * (a 0 + 1) * δ :=
                mul_le_mul h21 hρδ.le hρ0.le hmul_nonneg
            _ = ε / 2 := by dsimp [δ]; field_simp
        · exact (min_le_left _ _).trans ((ha_anti hn).trans haN.le)
      linarith
  · obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hgt (show (2⁻¹ : ℝ) < 1 by norm_num)
    let f : ℕ → ℝ → ℝ := fun n ρ ↦ min (a n) (max 0 ((2 : ℝ) ^ (n + 1) * a n * ρ))
    let g : ℝ → ℝ := fun ρ ↦ Finset.sup' (Finset.range (K + 1)) ⟨0, by simp⟩ (fun n ↦ f n ρ)
    have hf_cont : ∀ n, Continuous (f n) := fun n ↦
      continuous_const.min (continuous_const.max (continuous_const.mul continuous_id))
    have hg_cont : Continuous g := by
      have hsub : ∀ s : Finset ℕ, (hs : s.Nonempty) →
          Continuous fun ρ ↦ Finset.sup' s hs (fun n ↦ f n ρ) := by
        intro s hs
        induction s using Finset.induction with
        | empty => exact absurd hs Finset.not_nonempty_empty
        | @insert m t hm ih =>
          rcases t.eq_empty_or_nonempty with rfl | ht
          · simpa [Finset.sup'_singleton] using hf_cont m
          · have h_eq :
                (fun ρ ↦ Finset.sup' (insert m t) (Finset.insert_nonempty m t) (fun n ↦ f n ρ)) =
                  fun ρ ↦ max (f m ρ) (Finset.sup' t ht (fun n ↦ f n ρ)) :=
              funext fun ρ ↦ Finset.sup'_insert ht (fun n ↦ f n ρ)
            rw [h_eq]; exact (hf_cont m).max (ih ht)
      exact hsub (Finset.range (K + 1)) ⟨0, by simp⟩
    have hev : dyadicModulus a =ᶠ[𝓝 ρ₀] g := by
      refine _root_.eventually_nhds_iff.2 ⟨Ioi ((2⁻¹ : ℝ) ^ K), fun ρ hρ ↦ ?_, isOpen_Ioi, hK⟩
      have hρ_gt : (2⁻¹ : ℝ) ^ (K + 1) < ρ :=
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (Nat.le_succ K)).trans_lt hρ
      have hK_eq : f K ρ = a K := by
        have h1 : 1 ≤ (2 : ℝ) ^ (K + 1) * ρ := by
          calc (1 : ℝ) = (2 : ℝ) ^ (K + 1) * (2⁻¹ : ℝ) ^ (K + 1) := by rw [← mul_pow]; norm_num
            _ ≤ (2 : ℝ) ^ (K + 1) * ρ := mul_le_mul_of_nonneg_left hρ_gt.le (by positivity)
        have haK : a K ≤ (2 : ℝ) ^ (K + 1) * a K * ρ := by
          calc a K = a K * 1 := (mul_one _).symm
            _ ≤ a K * ((2 : ℝ) ^ (K + 1) * ρ) := mul_le_mul_of_nonneg_left h1 (ha0 K)
            _ = (2 : ℝ) ^ (K + 1) * a K * ρ := by ring
        exact min_eq_left (haK.trans (le_max_right _ _))
      rw [dyadicModulus_def]
      refine le_antisymm (ciSup_le fun n ↦ ?_)
        (Finset.sup'_le _ _ fun n _ ↦ le_ciSup (bddAbove_dyadicModulus_range ha_anti ρ) n)
      rcases lt_or_ge n (K + 1) with hn | hn
      · exact Finset.le_sup' (fun m ↦ f m ρ) (Finset.mem_range.2 hn)
      · exact ((min_le_left _ _).trans (ha_anti (le_trans (Nat.le_succ K) hn))).trans_eq
          hK_eq.symm |>.trans (Finset.le_sup' (fun m ↦ f m ρ)
          (Finset.mem_range.2 (Nat.lt_succ_self K)))
    exact hg_cont.continuousAt.congr hev.symm

/-- `dyadicModulus a` is continuous on `[0, ∞)` whenever `a` is antitone, nonnegative, and tends
to `0`. -/
theorem continuousOn_dyadicModulus {a : ℕ → ℝ} (ha_anti : Antitone a) (ha0 : ∀ k, 0 ≤ a k)
    (halim : Tendsto a atTop (𝓝 0)) : ContinuousOn (dyadicModulus a) (Ici 0) :=
  (continuous_dyadicModulus ha_anti ha0 halim).continuousOn

/-- For any antitone nonnegative null sequence `a : ℕ → ℝ`, `dyadicModulus a` is a modulus of
continuity. -/
theorem isModulusOfContinuity_dyadicModulus {a : ℕ → ℝ} (ha_anti : Antitone a)
    (ha0 : ∀ k, 0 ≤ a k) (halim : Tendsto a atTop (𝓝 0)) :
    IsModulusOfContinuity (dyadicModulus a) :=
  ⟨continuousOn_dyadicModulus ha_anti ha0 halim,
    (monotone_dyadicModulus ha_anti ha0).monotoneOn _,
    dyadicModulus_zero ha0⟩

end DyadicModulus

end Papers.arxiv_2508_14736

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

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
public import Papers.arxiv_2508_14736.EnergySetup
public import Papers.arxiv_2508_14736.AffineScaling
public import Papers.arxiv_2508_14736.AffineTranslation
public import Papers.arxiv_2508_14736.CalibrationWitnesses

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Sobolev.W1p.Extension

/-!
# Tent-Potential Calibrated Family and Machine-Checked Errata Counterexamples

This module constructs the scaled tent-potential family of `C¹` local energy minimizers on
`B_1(0) ⊂ ℝ^{n + 1}` and proves machine-checked counterexample theorems under standard Lean axioms
for the compiled-source discrepancies in *Borderline regularity in singular free boundary
problems* (`arXiv:2508.14736v1`, `ASTU4-FINAL.tex`).

## Main declarations (in `namespace Papers.«arxiv-2508.14736»`)

* `Papers.«arxiv-2508.14736».tentPotential`, `Papers.«arxiv-2508.14736».tentProfile`,
  `Papers.«arxiv-2508.14736».tentProfileDeriv`,
  `Papers.«arxiv-2508.14736».holderWith_tentPotential`,
  `Papers.«arxiv-2508.14736».exists_tent_localMinimizer`: `1`-Lipschitz (hence `γ`-Hölder)
  scaled tent potentials and their calibrated `C¹` local energy minimizers on `B_1(0)`.
* `Papers.«arxiv-2508.14736».not_lemma21_literal_unshifted_affine`: counterexample to the literal
  unshifted `ℓ(a x)` rescaled potential in Lemma 2.1 (`ASTU4-FINAL.tex:246`).
* `Papers.«arxiv-2508.14736».not_prop31_homogeneous_holder_without_potential_term`,
  `Papers.«arxiv-2508.14736».not_prop32_homogeneous_logLipschitz_without_potential_term`,
  `Papers.«arxiv-2508.14736».not_prop33_homogeneous_c1alpha_without_potential_term`: counterexamples
  showing that homogeneous interior estimates without the potential norm fail for Propositions
  3.1 (`ASTU4-FINAL.tex:314`), 3.2 (`ASTU4-FINAL.tex:420`), and 3.3 (`ASTU4-FINAL.tex:474`).
* `Papers.«arxiv-2508.14736».exists_rescaling_point_exits_ball_three_quarters`: counterexample
  showing `x₀ + (1 / 2) x` need not lie in `B_{3/4}(0)` for `x₀ ∈ B_{1/2}(0)` and `x ∈ B_1(0)`
  (`ASTU4-FINAL.tex:556, 606`).
-/

public section

noncomputable section

namespace Papers.arxiv_2508_14736

open Filter MeasureTheory Metric Set Topology TopologicalSpace TauCeti TauCeti.MeasureTheory
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal

/-! ### Part 1: Scaled Tent-Potential Family -/

section TentFamily

variable {n : ℕ}

private abbrev eZeroE (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)

private lemma norm_eZeroE (n : ℕ) : ‖eZeroE n‖ = 1 := by
  simp [eZeroE]

private lemma inner_eZeroE_right (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪x, eZeroE n⟫_ℝ = x 0 := by
  simp [eZeroE, EuclideanSpace.inner_single_right]

private lemma inner_eZeroE_left (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪eZeroE n, x⟫_ℝ = x 0 := by
  rw [real_inner_comm, inner_eZeroE_right]

private lemma hasDerivAt_piecewise_join_e {f g₁ g₂ : ℝ → ℝ} {a d : ℝ}
    (hg₁ : HasDerivWithinAt g₁ d (Iic a) a) (hg₂ : HasDerivWithinAt g₂ d (Ici a) a)
    (heq₁ : ∀ᶠ x in 𝓝[Iic a] a, f x = g₁ x) (heq₂ : ∀ᶠ x in 𝓝[Ici a] a, f x = g₂ x)
    (hf₁ : f a = g₁ a) (hf₂ : f a = g₂ a) :
    HasDerivAt f d a := by
  have h1 : HasDerivWithinAt f d (Iic a) a := hg₁.congr_of_eventuallyEq heq₁ hf₁
  have h2 : HasDerivWithinAt f d (Ici a) a := hg₂.congr_of_eventuallyEq heq₂ hf₂
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := a)]
  exact h1.union h2

/-- Tent potential `σ_tent(r, t) = max(0, min(t, r² / 4 - t))` supported on `[0, r² / 4]`. -/
def tentPotential (r t : ℝ) : ℝ :=
  max 0 (min t (r ^ 2 / 4 - t))

/-- Defining formula of `tentPotential`. -/
theorem tentPotential_def (r : ℝ) :
    tentPotential r = fun t ↦ max 0 (min t (r ^ 2 / 4 - t)) := by rfl

@[simp]
theorem tentPotential_apply (r t : ℝ) :
    tentPotential r t = max 0 (min t (r ^ 2 / 4 - t)) := by rfl

/-- `tentPotential r` is continuous on `ℝ`. -/
theorem continuous_tentPotential (r : ℝ) : Continuous (tentPotential r) := by
  rw [tentPotential_def]
  fun_prop

/-- Nonnegativity of `tentPotential r`. -/
theorem tentPotential_nonneg (r t : ℝ) : 0 ≤ tentPotential r t :=
  le_max_left _ _

/-- Upper bound `tentPotential r t ≤ r² / 8`. -/
theorem tentPotential_le (r t : ℝ) : tentPotential r t ≤ r ^ 2 / 8 := by
  simp only [tentPotential_apply]
  refine max_le (by positivity) ?_
  by_cases h : t ≤ r ^ 2 / 8
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-- `tentPotential r` is `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_tentPotential (r : ℝ) : LipschitzWith 1 (tentPotential r) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, tentPotential_apply]
  have h1 : |min s (r ^ 2 / 4 - s) - min t (r ^ 2 / 4 - t)| ≤ |s - t| := by
    have hb : |(r ^ 2 / 4 - s) - (r ^ 2 / 4 - t)| = |s - t| := by
      rw [show (r ^ 2 / 4 - s) - (r ^ 2 / 4 - t) = -(s - t) by ring, abs_neg]
    exact (abs_min_sub_min_le_max s (r ^ 2 / 4 - s) t (r ^ 2 / 4 - t)).trans (by rw [hb]; simp)
  exact (abs_max_sub_max_le_max 0 (min s (r ^ 2 / 4 - s)) 0 (min t (r ^ 2 / 4 - t))).trans
    (by simpa [sub_self, abs_zero] using h1)

/-- For `0 < r ≤ 1` and `0 < γ < 1`, `tentPotential r` is `γ`-Hölder with constant `1`. -/
theorem holderWith_tentPotential {r γ : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    HolderWith 1 ⟨γ, hγ0.le⟩ (tentPotential r) := by
  intro s t
  change edist (tentPotential r s) (tentPotential r t) ≤ 1 * edist s t ^ γ
  rw [one_mul, edist_dist, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg hγ0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  simp only [Real.dist_eq]
  have hbdd : ∀ x, 0 ≤ tentPotential r x ∧ tentPotential r x ≤ 1 := fun x ↦
    ⟨tentPotential_nonneg r x, (tentPotential_le r x).trans (by nlinarith)⟩
  rcases le_or_gt |s - t| 1 with hle | hgt
  · have hlip : |tentPotential r s - tentPotential r t| ≤ |s - t| := by
      simpa [Real.dist_eq] using (lipschitzWith_tentPotential r).dist_le_mul s t
    rcases eq_or_lt_of_le (abs_nonneg (s - t)) with h0 | hpos
    · rw [← h0, Real.zero_rpow hγ0.ne']
      linarith
    · calc |tentPotential r s - tentPotential r t| ≤ |s - t| := hlip
        _ = |s - t| ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ |s - t| ^ γ := Real.rpow_le_rpow_of_exponent_ge hpos hle hγ1.le
  · have habs : |tentPotential r s - tentPotential r t| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [(hbdd s).1, (hbdd t).2], by linarith [(hbdd s).2, (hbdd t).1]⟩
    calc |tentPotential r s - tentPotential r t| ≤ 1 := habs
      _ = (1 : ℝ) ^ γ := (Real.one_rpow γ).symm
      _ ≤ |s - t| ^ γ := Real.rpow_le_rpow zero_le_one hgt.le hγ0.le

/-- One-dimensional `C¹` profile `ψ_tent(r, s)` calibrated by `tentPotential r`. -/
def tentProfile (r s : ℝ) : ℝ :=
  if s ≤ 0 then 0
  else if s ≤ r / 2 then (1 / 2 : ℝ) * s ^ 2
  else if s ≤ r then r ^ 2 / 4 - (1 / 2 : ℝ) * (r - s) ^ 2
  else r ^ 2 / 4

/-- Defining formula of `tentProfile`. -/
theorem tentProfile_def (r s : ℝ) :
    tentProfile r s =
      if s ≤ 0 then 0
      else if s ≤ r / 2 then (1 / 2 : ℝ) * s ^ 2
      else if s ≤ r then r ^ 2 / 4 - (1 / 2 : ℝ) * (r - s) ^ 2
      else r ^ 2 / 4 := by rfl

/-- Derivative of `tentProfile r`. -/
def tentProfileDeriv (r s : ℝ) : ℝ :=
  if s ≤ 0 then 0
  else if s ≤ r / 2 then s
  else if s ≤ r then r - s
  else 0

/-- Defining formula of `tentProfileDeriv`. -/
theorem tentProfileDeriv_def (r s : ℝ) :
    tentProfileDeriv r s =
      if s ≤ 0 then 0
      else if s ≤ r / 2 then s
      else if s ≤ r then r - s
      else 0 := by rfl

private lemma continuous_tentProfileDeriv {r : ℝ} (hr0 : 0 < r) :
    Continuous (tentProfileDeriv r) := by
  have heq : tentProfileDeriv r = fun s ↦ max 0 (min s (r - s)) := by
    ext s
    simp only [tentProfileDeriv_def]
    split_ifs with h1 h2 h3
    · rw [min_eq_left (by linarith), max_eq_left h1]
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  rw [heq]
  fun_prop

private lemma hasDerivAt_quadRight (r s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ r ^ 2 / 4 - (1 / 2 : ℝ) * (r - x) ^ 2) (r - s) s := by
  have h1 : HasDerivAt (fun x : ℝ ↦ r - x) (-1) s := (hasDerivAt_id s).const_sub r
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * (r - x) ^ 2) (-(r - s)) s := by
    convert (h1.pow 2).const_mul (1 / 2 : ℝ) using 1
    ring
  convert h2.const_sub (r ^ 2 / 4) using 1
  ring

private lemma hasDerivAt_tentProfile {r : ℝ} (hr0 : 0 < r) (s : ℝ) :
    HasDerivAt (tentProfile r) (tentProfileDeriv r s) s := by
  have hr2 : 0 < r / 2 := half_pos hr0
  have hr2_lt : r / 2 < r := half_lt_self hr0
  rcases lt_trichotomy s 0 with hs0 | rfl | hs0
  · simp only [tentProfileDeriv_def, hs0.le, ↓reduceIte]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hs0] with x hx
    simp [tentProfile_def, hx.le]
  · simp only [tentProfileDeriv_def, le_refl, ↓reduceIte]
    have hdR : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)
    refine hasDerivAt_piecewise_join_e (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt
      hdR.hasDerivWithinAt ?_ ?_ (by simp [tentProfile_def]) (by simp [tentProfile_def])
    · filter_upwards [self_mem_nhdsWithin] with x hx
      simp [tentProfile_def, hx.out]
    · filter_upwards [Ico_mem_nhdsGE hr2] with x hx
      by_cases hx0 : x = 0
      · subst hx0; simp [tentProfile_def]
      · simp [tentProfile_def, not_le.2 (lt_of_le_of_ne hx.1 (Ne.symm hx0)), hx.2.le]
  · rcases lt_trichotomy s (r / 2) with hs1 | rfl | hs1
    · simp only [tentProfileDeriv_def, not_le.2 hs0, hs1.le, ↓reduceIte]
      have hd : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) s s := by
        convert (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ) using 1; ring
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hs0 hs1] with x hx
      simp [tentProfile_def, not_le.2 hx.1, hx.2.le]
    · simp only [tentProfileDeriv_def, not_le.2 hr2, le_refl, ↓reduceIte]
      have hdL : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) (r / 2) (r / 2) := by
        convert (hasDerivAt_pow 2 (r / 2)).const_mul (1 / 2 : ℝ) using 1; ring
      have hdR : HasDerivAt (fun x : ℝ ↦ r ^ 2 / 4 - (1 / 2 : ℝ) * (r - x) ^ 2)
          (r / 2) (r / 2) := by
        convert hasDerivAt_quadRight r (r / 2) using 1; ring
      refine hasDerivAt_piecewise_join_e hdL.hasDerivWithinAt hdR.hasDerivWithinAt ?_ ?_
        (by simp [tentProfile_def, not_le.2 hr2])
        (by simp [tentProfile_def, not_le.2 hr2]; ring)
      · filter_upwards [Ioc_mem_nhdsLE hr2] with x hx
        simp [tentProfile_def, not_le.2 hx.1, hx.2]
      · filter_upwards [Ico_mem_nhdsGE hr2_lt] with x hx
        by_cases hxr2 : x = r / 2
        · subst hxr2; simp [tentProfile_def, not_le.2 hr2]; ring
        · have hgt : r / 2 < x := lt_of_le_of_ne hx.1 (Ne.symm hxr2)
          simp [tentProfile_def, not_le.2 (lt_trans hr2 hgt), not_le.2 hgt, hx.2.le]
    · rcases lt_trichotomy s r with hs2 | hsr | hs2
      · simp only [tentProfileDeriv_def, not_le.2 hs0, not_le.2 hs1, hs2.le, ↓reduceIte]
        refine (hasDerivAt_quadRight r s).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds hs1 hs2] with x hx
        simp [tentProfile_def, not_le.2 (lt_trans hr2 hx.1), not_le.2 hx.1, hx.2.le]
      · subst s
        simp only [tentProfileDeriv_def, not_le.2 hr0, not_le.2 hr2_lt, le_refl, sub_self,
          ↓reduceIte]
        have hdL : HasDerivAt (fun x : ℝ ↦ r ^ 2 / 4 - (1 / 2 : ℝ) * (r - x) ^ 2) 0 r := by
          simpa using hasDerivAt_quadRight r r
        refine hasDerivAt_piecewise_join_e hdL.hasDerivWithinAt
          (hasDerivAt_const r (r ^ 2 / 4)).hasDerivWithinAt ?_ ?_
          (by simp [tentProfile_def, not_le.2 hr0, not_le.2 hr2_lt])
          (by simp [tentProfile_def, not_le.2 hr0, not_le.2 hr2_lt])
        · filter_upwards [Ioc_mem_nhdsLE hr2_lt] with x hx
          simp [tentProfile_def, not_le.2 (lt_trans hr2 hx.1), not_le.2 hx.1, hx.2]
        · filter_upwards [self_mem_nhdsWithin] with x hx
          by_cases hxr : x = r
          · subst hxr; simp [tentProfile_def, not_le.2 hr0, not_le.2 hr2_lt]
          · have hgt : r < x := lt_of_le_of_ne hx.out (Ne.symm hxr)
            simp [tentProfile_def, not_le.2 (lt_trans hr0 hgt), not_le.2 (lt_trans hr2_lt hgt),
              not_le.2 hgt]
      · simp only [tentProfileDeriv_def, not_le.2 hs0, not_le.2 hs1, not_le.2 hs2, ↓reduceIte]
        refine (hasDerivAt_const s (r ^ 2 / 4)).congr_of_eventuallyEq ?_
        filter_upwards [eventually_gt_nhds hs2] with x hx
        simp [tentProfile_def, not_le.2 (lt_trans hr0 hx), not_le.2 (lt_trans hr2_lt hx),
          not_le.2 hx]

private def tentCalibG (r t : ℝ) : ℝ :=
  let a := r ^ 2 / 8
  let c := (2 * Real.sqrt 2 / 3) * a ^ (3 / 2 : ℝ)
  if t ≤ 0 then 0
  else if t ≤ a then (2 * Real.sqrt 2 / 3) * t ^ (3 / 2 : ℝ)
  else if t ≤ 2 * a then 2 * c - (2 * Real.sqrt 2 / 3) * (2 * a - t) ^ (3 / 2 : ℝ)
  else 2 * c

private lemma hasDerivAt_tentCalibLeft {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun s : ℝ ↦ (2 * Real.sqrt 2 / 3) * s ^ (3 / 2 : ℝ)) (Real.sqrt (2 * x)) x := by
  have h1 := (Real.hasDerivAt_rpow_const (p := (3 / 2 : ℝ)) (Or.inl hx.ne')).const_mul
    (2 * Real.sqrt 2 / 3)
  convert h1 using 1
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow x, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
  ring

private lemma hasDerivAt_tentCalibRight {a c x : ℝ} (hx : x < 2 * a) :
    HasDerivAt (fun s : ℝ ↦ 2 * c - (2 * Real.sqrt 2 / 3) * (2 * a - s) ^ (3 / 2 : ℝ))
      (Real.sqrt (2 * (2 * a - x))) x := by
  have hpos : 0 < 2 * a - x := sub_pos.2 hx
  have hlin : HasDerivAt (fun s : ℝ ↦ 2 * a - s) (-1) x := (hasDerivAt_id x).const_sub (2 * a)
  have hcomp : HasDerivAt (fun s : ℝ ↦ (2 * Real.sqrt 2 / 3) * (2 * a - s) ^ (3 / 2 : ℝ))
      (-Real.sqrt (2 * (2 * a - x))) x := by
    have h : HasDerivAt (fun s : ℝ ↦ (2 * Real.sqrt 2 / 3) * (2 * a - s) ^ (3 / 2 : ℝ))
        (Real.sqrt (2 * (2 * a - x)) * -1) x :=
      (hasDerivAt_tentCalibLeft hpos).comp x hlin
    convert h using 1
    ring
  convert hcomp.const_sub (2 * c) using 1
  ring

private lemma hasDerivAt_tentCalibG {r : ℝ} (hr0 : 0 < r) (t : ℝ) :
    HasDerivAt (tentCalibG r) (Real.sqrt (2 * tentPotential r t)) t := by
  set a : ℝ := r ^ 2 / 8
  set c : ℝ := (2 * Real.sqrt 2 / 3) * a ^ (3 / 2 : ℝ)
  have ha0 : 0 < a := by positivity
  have ha2 : a < 2 * a := by linarith
  have h2a_eq : 2 * a = r ^ 2 / 4 := by dsimp [a]; ring
  have hsqrt : ∀ s : ℝ, Real.sqrt (2 * tentPotential r s) =
      if s ≤ 0 then 0
      else if s ≤ a then Real.sqrt (2 * s)
      else if s ≤ 2 * a then Real.sqrt (2 * (2 * a - s))
      else 0 := by
    intro s
    simp only [tentPotential_apply, ← h2a_eq]
    split_ifs with h1 h2 h3
    · rw [min_eq_left (by linarith), max_eq_left h1]; simp
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    · rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; simp
  have hten_rpow : Tendsto (fun x : ℝ ↦ (2 * Real.sqrt 2 / 3) * x ^ (1 / 2 : ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun x : ℝ ↦ (2 * Real.sqrt 2 / 3) * x ^ (1 / 2 : ℝ) :=
      continuous_const.mul (Real.continuous_rpow_const (by norm_num))
    simpa [Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0)] using
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [hsqrt t]
  rcases lt_trichotomy t 0 with ht0 | rfl | ht0
  · simp only [ht0.le, ↓reduceIte]
    refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds ht0] with s hs
    simp [tentCalibG, hs.le]
  · simp only [le_refl, ↓reduceIte]
    refine hasDerivAt_piecewise_join_e
      (g₁ := fun _ ↦ (0 : ℝ)) (g₂ := fun s ↦ (2 * Real.sqrt 2 / 3) * s ^ (3 / 2 : ℝ))
      (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt ?_ ?_ ?_
      (by simp [tentCalibG]) (by simp [tentCalibG])
    · rw [hasDerivWithinAt_iff_tendsto_slope]
      have hev : slope (fun s : ℝ ↦ (2 * Real.sqrt 2 / 3) * s ^ (3 / 2 : ℝ)) 0 =ᶠ[𝓝[>] 0]
          fun s : ℝ ↦ (2 * Real.sqrt 2 / 3) * s ^ (1 / 2 : ℝ) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp only [slope_def_field, sub_zero, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0),
          mul_zero]
        have hpow : s ^ (3 / 2 : ℝ) = s ^ (1 / 2 : ℝ) * s := by
          calc s ^ (3 / 2 : ℝ) = s ^ ((1 / 2 : ℝ) + 1) := by ring_nf
            _ = s ^ (1 / 2 : ℝ) * s ^ (1 : ℝ) := Real.rpow_add hs _ _
            _ = s ^ (1 / 2 : ℝ) * s := by rw [Real.rpow_one]
        rw [hpow]; field_simp [hs.ne']
      simpa [Set.Ici_sdiff_left] using hten_rpow.congr' hev.symm
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simp [tentCalibG, hs.out]
    · filter_upwards [Ico_mem_nhdsGE ha0] with s hs
      by_cases hs0 : s = 0
      · subst hs0; simp [tentCalibG]
      · simp [tentCalibG, a, not_le.2 (lt_of_le_of_ne hs.1 (Ne.symm hs0)), hs.2.le]
  · rcases lt_trichotomy t a with ht1 | rfl | ht1
    · simp only [not_le.2 ht0, ht1.le, ↓reduceIte]
      refine (hasDerivAt_tentCalibLeft ht0).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds ht0 ht1] with s hs
      simp [tentCalibG, a, not_le.2 hs.1, hs.2.le]
    · simp only [not_le.2 ha0, le_refl, ↓reduceIte]
      have hdR : HasDerivAt
          (fun s : ℝ ↦ 2 * c - (2 * Real.sqrt 2 / 3) * (2 * a - s) ^ (3 / 2 : ℝ))
          (Real.sqrt (2 * a)) a := by
        simpa [show 2 * a - a = a by ring] using hasDerivAt_tentCalibRight (c := c) ha2
      refine hasDerivAt_piecewise_join_e (hasDerivAt_tentCalibLeft ha0).hasDerivWithinAt
        hdR.hasDerivWithinAt ?_ ?_
        (by simp [tentCalibG, a, not_le.2 ha0])
        (by
          simp only [tentCalibG, a, c, not_le.2 ha0, le_refl, ↓reduceIte]
          rw [show 2 * (r ^ 2 / 8) - r ^ 2 / 8 = r ^ 2 / 8 by ring]; ring)
      · filter_upwards [Ioc_mem_nhdsLE ha0] with s hs
        simp [tentCalibG, a, not_le.2 hs.1, hs.2]
      · filter_upwards [Ico_mem_nhdsGE ha2] with s hs
        by_cases hsa : s = a
        · subst hsa
          simp only [tentCalibG, a, c, not_le.2 ha0, le_refl, ↓reduceIte]
          rw [show 2 * (r ^ 2 / 8) - r ^ 2 / 8 = r ^ 2 / 8 by ring]; ring
        · have hgt : a < s := lt_of_le_of_ne hs.1 (Ne.symm hsa)
          simp [tentCalibG, a, c, not_le.2 (lt_trans ha0 hgt), not_le.2 hgt, hs.2.le]
    · rcases lt_trichotomy t (2 * a) with ht2 | ht2 | ht2
      · simp only [not_le.2 ht0, not_le.2 ht1, ht2.le, ↓reduceIte]
        refine (hasDerivAt_tentCalibRight (c := c) ht2).congr_of_eventuallyEq ?_
        filter_upwards [Ioo_mem_nhds ht1 ht2] with s hs
        simp [tentCalibG, a, c, not_le.2 (lt_trans ha0 hs.1), not_le.2 hs.1, hs.2.le]
      · subst ht2
        simp only [not_le.2 (lt_trans ha0 ha2), not_le.2 ha2, le_refl, sub_self, mul_zero,
          Real.sqrt_zero, ↓reduceIte]
        have hdL : HasDerivWithinAt
            (fun s : ℝ ↦ 2 * c - (2 * Real.sqrt 2 / 3) * (2 * a - s) ^ (3 / 2 : ℝ))
            0 (Iic (2 * a)) (2 * a) := by
          rw [hasDerivWithinAt_iff_tendsto_slope]
          have hten' : Tendsto (fun s : ℝ ↦ (2 * Real.sqrt 2 / 3) * (2 * a - s) ^ (1 / 2 : ℝ))
              (𝓝[<] (2 * a)) (𝓝 0) := by
            have hmap : Tendsto (fun s : ℝ ↦ 2 * a - s) (𝓝[<] (2 * a)) (𝓝[>] 0) := by
              refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
              · have hc : Continuous (fun s : ℝ ↦ 2 * a - s) := by fun_prop
                simpa using (hc.tendsto (2 * a)).mono_left nhdsWithin_le_nhds
              · filter_upwards [self_mem_nhdsWithin] with s hs
                exact sub_pos.2 hs
            exact hten_rpow.comp hmap
          have hev : slope
              (fun s : ℝ ↦ 2 * c - (2 * Real.sqrt 2 / 3) * (2 * a - s) ^ (3 / 2 : ℝ)) (2 * a)
              =ᶠ[𝓝[<] (2 * a)]
              fun s : ℝ ↦ (2 * Real.sqrt 2 / 3) * (2 * a - s) ^ (1 / 2 : ℝ) := by
            filter_upwards [self_mem_nhdsWithin] with s hs
            have hpos : 0 < 2 * a - s := sub_pos.2 hs
            simp only [slope_def_field, sub_self,
              Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), mul_zero, sub_zero]
            have hpow : (2 * a - s) ^ (3 / 2 : ℝ) = (2 * a - s) ^ (1 / 2 : ℝ) * (2 * a - s) := by
              calc (2 * a - s) ^ (3 / 2 : ℝ) = (2 * a - s) ^ ((1 / 2 : ℝ) + 1) := by ring_nf
                _ = (2 * a - s) ^ (1 / 2 : ℝ) * (2 * a - s) ^ (1 : ℝ) := Real.rpow_add hpos _ _
                _ = (2 * a - s) ^ (1 / 2 : ℝ) * (2 * a - s) := by rw [Real.rpow_one]
            have hneg : s - 2 * a = -(2 * a - s) := by ring
            rw [hpow, hneg]
            field_simp [hpos.ne']
            ring
          simpa [Set.Iic_sdiff_right] using hten'.congr' hev.symm
        refine hasDerivAt_piecewise_join_e hdL (hasDerivAt_const (2 * a) (2 * c)).hasDerivWithinAt
          ?_ ?_ (by simp [tentCalibG, a, c, not_le.2 (lt_trans ha0 ha2), not_le.2 ha2])
          (by simp [tentCalibG, a, c, not_le.2 (lt_trans ha0 ha2), not_le.2 ha2])
        · filter_upwards [Ioc_mem_nhdsLE ha2] with s hs
          simp [tentCalibG, a, c, not_le.2 (lt_trans ha0 hs.1), not_le.2 hs.1, hs.2]
        · filter_upwards [self_mem_nhdsWithin] with s hs
          by_cases hs2a : s = 2 * a
          · subst hs2a
            simp [tentCalibG, a, c, not_le.2 (lt_trans ha0 ha2), not_le.2 ha2]
          · have hgt : 2 * a < s := lt_of_le_of_ne hs.out (Ne.symm hs2a)
            simp [tentCalibG, a, c, not_le.2 (lt_trans (lt_trans ha0 ha2) hgt),
              not_le.2 (lt_trans ha2 hgt), not_le.2 hgt]
      · simp only [not_le.2 ht0, not_le.2 ht1, not_le.2 ht2, ↓reduceIte]
        refine (hasDerivAt_const t (2 * c)).congr_of_eventuallyEq ?_
        filter_upwards [eventually_gt_nhds ht2] with s hs
        simp [tentCalibG, a, c, not_le.2 (lt_trans (lt_trans ha0 ha2) hs),
          not_le.2 (lt_trans ha2 hs), not_le.2 hs]

/-- For every `0 < r`, the one-dimensional profile `x ↦ tentProfile r (x 0)` defines a
nonnegative `W^{1,2}(B_1(0))` local energy minimizer of `tentPotential r`, bounded by `r² / 4`
with `L²` norm at most `(r² / 4) √(vol B_1(0))`. -/
theorem exists_tent_localMinimizer (n : ℕ) {r : ℝ} (hr0 : 0 < r) :
    ∃ u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2,
      IsLocalEnergyMinimizer (fun _ ↦ tentPotential r) u ∧
      (W1p.value u =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
        fun x ↦ tentProfile r (x 0)) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
        0 ≤ W1p.value u x ∧ W1p.value u x ≤ r ^ 2 / 4) ∧
      (∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        preciseRepresentative volume (W1p.value u) x = tentProfile r (x 0)) ∧
      Real.sqrt (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value u y ^ 2) ≤
        (r ^ 2 / 4) *
          Real.sqrt (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  obtain ⟨u, hv, hg, hrep⟩ := exists_w1p_of_oneDim_c1 (n := n)
    (hasDerivAt_tentProfile hr0) (continuous_tentProfileDeriv hr0)
  have hG_cd : ContDiff ℝ 1 (tentCalibG r) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t ↦ (hasDerivAt_tentCalibG hr0 t).differentiableAt, ?_⟩
    have hc : Continuous (fun t ↦ Real.sqrt (2 * tentPotential r t)) :=
      Real.continuous_sqrt.comp (continuous_const.mul (continuous_tentPotential r))
    convert hc using 1
    ext t
    exact (hasDerivAt_tentCalibG hr0 t).deriv
  have hcal : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      (1 / 2 : ℝ) * ‖W1p.gradient u x‖ ^ 2 + tentPotential r (W1p.value u x) =
        Real.sqrt (2 * tentPotential r (W1p.value u x)) *
          ⟪W1p.gradient u x, EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)⟫_ℝ := by
    filter_upwards [hv, hg] with x hxv hxg
    rw [hxv, hxg]
    set s : ℝ := x 0
    have hpot_eq : tentPotential r (tentProfile r s) =
        (1 / 2 : ℝ) * (tentProfileDeriv r s) ^ 2 := by
      simp only [tentPotential_apply, tentProfile_def, tentProfileDeriv_def]
      split_ifs with h1 h2 h3
      · simp
      · push Not at h1
        have hsq : (1 / 2 : ℝ) * s ^ 2 ≤ r ^ 2 / 4 - (1 / 2 : ℝ) * s ^ 2 := by nlinarith
        rw [min_eq_left hsq, max_eq_right (by positivity)]
      · push Not at h1 h2
        have hsq : r ^ 2 / 4 - (r ^ 2 / 4 - (1 / 2 : ℝ) * (r - s) ^ 2) ≤
            r ^ 2 / 4 - (1 / 2 : ℝ) * (r - s) ^ 2 := by nlinarith
        rw [min_eq_right hsq]
        have : r ^ 2 / 4 - (r ^ 2 / 4 - (1 / 2 : ℝ) * (r - s) ^ 2) =
            (1 / 2 : ℝ) * (r - s) ^ 2 := by ring
        rw [this, max_eq_right (by positivity)]
      · simp
    have hd_nn : 0 ≤ tentProfileDeriv r s := by
      simp only [tentProfileDeriv_def]
      split_ifs with h1 h2 h3 <;> linarith
    have hnorm : ‖tentProfileDeriv r s • eZeroE n‖ = tentProfileDeriv r s := by
      rw [norm_smul, norm_eZeroE, mul_one, Real.norm_of_nonneg hd_nn]
    have hinner : ⟪tentProfileDeriv r s • eZeroE n, eZeroE n⟫_ℝ = tentProfileDeriv r s := by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_eZeroE]; ring
    have hrt : Real.sqrt (2 * ((1 / 2 : ℝ) * (tentProfileDeriv r s) ^ 2)) =
        tentProfileDeriv r s := by
      rw [show 2 * ((1 / 2 : ℝ) * (tentProfileDeriv r s) ^ 2) = (tentProfileDeriv r s) ^ 2 by ring,
        Real.sqrt_sq hd_nn]
    change (1 / 2 : ℝ) * ‖tentProfileDeriv r s • eZeroE n‖ ^ 2 + tentPotential r (tentProfile r s) =
      Real.sqrt (2 * tentPotential r (tentProfile r s)) *
        ⟪tentProfileDeriv r s • eZeroE n, eZeroE n⟫_ℝ
    rw [hpot_eq, hnorm, hinner, hrt]
    ring
  have hmin : IsLocalEnergyMinimizer (fun _ ↦ tentPotential r) u :=
    isLocalEnergyMinimizer_of_oneDim_calibration (continuous_tentPotential r).measurable
      (tentPotential_nonneg r) (tentPotential_le r) hG_cd (by simp [tentCalibG])
      (hasDerivAt_tentCalibG hr0) hcal
  have hbds : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      0 ≤ W1p.value u x ∧ W1p.value u x ≤ r ^ 2 / 4 := by
    filter_upwards [hv] with x hxv
    rw [hxv]
    simp only [tentProfile_def]
    split_ifs with h1 h2 h3
    · exact ⟨le_rfl, by positivity⟩
    · exact ⟨by positivity, by nlinarith⟩
    · exact ⟨by nlinarith, by nlinarith⟩
    · exact ⟨by positivity, le_rfl⟩
  have hL2 : Real.sqrt (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      W1p.value u y ^ 2) ≤
      (r ^ 2 / 4) *
        Real.sqrt (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
    have : IsFiniteMeasure
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
      isFiniteMeasure_restrict.2 (volume_ballOpen_ne_top 0 1)
    have hint_le : (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value u y ^ 2) ≤
        (r ^ 2 / 4) ^ 2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
      have hconst : (∫ _y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, (r ^ 2 / 4) ^ 2) =
          (r ^ 2 / 4) ^ 2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      rw [← hconst]
      refine integral_mono_ae ((Lp.memLp (W1p.value u)).integrable_sq) (integrable_const _) ?_
      filter_upwards [hbds] with y hy
      nlinarith [hy.1, hy.2]
    calc Real.sqrt (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value u y ^ 2)
        ≤ Real.sqrt ((r ^ 2 / 4) ^ 2 *
            volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
          Real.sqrt_le_sqrt hint_le
      _ = (r ^ 2 / 4) *
            Real.sqrt (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  exact ⟨u, hmin, hv, hbds, hrep, hL2⟩

end TentFamily

/-! ### Part 2: Machine-Checked Errata Counterexamples -/

section ErrataCounterexamples

variable {n : ℕ}

private lemma ae_preimage_affine_ball {α : Type*}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {a : ℝ} (ha : 0 < a)
    {f g : EuclideanSpace ℝ (Fin (n + 1)) → α}
    (h : f =ᵐ[volume.restrict (Metric.ball x₀ a)] g) :
    ∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
      f (x₀ + a • x) = g (x₀ + a • x) := by
  have hnull : volume {y | ¬ (y ∈ Metric.ball x₀ a → f y = g y)} = 0 := by
    rw [← ae_iff]
    exact (ae_restrict_iff' measurableSet_ball).1 h
  rw [ae_restrict_iff' measurableSet_ball, ae_iff]
  have hsub : {x | ¬ (x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      f (x₀ + a • x) = g (x₀ + a • x))} ⊆
      (fun x ↦ x₀ + a • x) ⁻¹' {y | ¬ (y ∈ Metric.ball x₀ a → f y = g y)} := by
    intro x hx
    change ¬ (x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      f (x₀ + a • x) = g (x₀ + a • x)) at hx
    push Not at hx
    change ¬ (x₀ + a • x ∈ Metric.ball x₀ a → f (x₀ + a • x) = g (x₀ + a • x))
    push Not
    exact ⟨mapsTo_affineMap_ball x₀ ha hx.1, hx.2⟩
  refine measure_mono_null hsub ?_
  have h1 : (fun x ↦ x₀ + a • x) ⁻¹' {y | ¬ (y ∈ Metric.ball x₀ a → f y = g y)} =
      (a • ·) ⁻¹' ((x₀ + ·) ⁻¹' {y | ¬ (y ∈ Metric.ball x₀ a → f y = g y)}) := rfl
  rw [h1, Measure.addHaar_preimage_smul volume ha.ne', measure_preimage_add, hnull, mul_zero]

/-- **Erratum 1 (Lemma 2.1, `ASTU4-FINAL.tex:246`, `arXiv:2508.14736v1`)**:
With `x₀ = (1 / 2) • e₀ ∈ B_1(0)`, `a = 1 / 2`, `b = 1`, `ℓ(y) = 2 ⟪e₀, y⟫_ℝ`,
`σ(t) = min 1 ((t - 1)²)` (bounded, continuous, `0 ≤ σ ≤ 1`), and `u = 1` on `B_{1/2}(x₀)`:
`u` is a local energy minimizer for `σ`, yet `v(x) = (u - ℓ)(x₀ + a x) / b` is **not** a local
energy minimizer for the literal unshifted potential `(a / b)² σ(b t + ℓ(a x))`. -/
theorem not_lemma21_literal_unshifted_affine (n : ℕ) :
    let e0 : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)
    let x₀ : EuclideanSpace ℝ (Fin (n + 1)) := (1 / 2 : ℝ) • e0
    let a : ℝ := 1 / 2
    let b : ℝ := 1
    let ha : 0 < a := by norm_num
    let hb : 0 < b := one_pos
    let σ : ℝ → ℝ := fun t ↦ min 1 ((t - 1) ^ 2)
    let _ : IsFiniteMeasure (volume.restrict
        (ballOpen x₀ a : Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
      isFiniteMeasure_restrict.2 (volume_ballOpen_ne_top x₀ a)
    let u : W1p volume (ballOpen x₀ a) 2 := W1p.const 1
    let ℓ : W1p volume (ballOpen x₀ a) 2 :=
      affineW1p (ballOpen x₀ a) (isBounded_ballOpen x₀ a) 0 ((2 : ℝ) • e0)
    let v : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2 :=
      rescaleW1p x₀ ha hb (u - ℓ)
    x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ∧
    Continuous σ ∧ (∀ t, |σ t| ≤ 1) ∧
    IsLocalEnergyMinimizer (fun _ ↦ σ) u ∧
    ¬ IsLocalEnergyMinimizer
        (fun x t ↦ (a / b) ^ 2 * σ (b * t + 2 * ⟪e0, a • x⟫_ℝ)) v := by
  intro e0 x₀ a b ha hb σ hfin_xa u ℓ v
  have hx₀ : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    simp [x₀, e0, norm_smul]
    norm_num
  have hσ_cont : Continuous σ := by
    dsimp [σ]; fun_prop
  have hσ_nn : ∀ t, 0 ≤ σ t := fun t ↦ le_min zero_le_one (sq_nonneg _)
  have hσ_le1 : ∀ t, |σ t| ≤ 1 := fun t ↦ by
    rw [abs_of_nonneg (hσ_nn t)]; exact min_le_left _ _
  have hu_min : IsLocalEnergyMinimizer (fun _ ↦ σ) u := by
    rw [isLocalEnergyMinimizer_iff]
    intro U hU
    rw [isEnergyMinimizer_iff]
    intro w _
    have huU_zero : dirichletPotentialEnergy (fun _ ↦ σ) (W1p.restrictL hU u) = 0 := by
      rw [dirichletPotentialEnergy_def]
      have h0 : (fun x ↦ (1 / 2 : ℝ) * ‖W1p.gradient (W1p.restrictL hU u) x‖ ^ 2 +
          σ (W1p.value (W1p.restrictL hU u) x)) =ᵐ[volume.restrict
            (U : Set (EuclideanSpace ℝ (Fin (n + 1))))] fun _ ↦ (0 : ℝ) := by
        have hv1 : W1p.value u =ᵐ[volume.restrict
            (ballOpen x₀ a : Set (EuclideanSpace ℝ (Fin (n + 1))))] fun _ ↦ (1 : ℝ) := by
          dsimp [u]; rw [W1p.value_const]; exact Lp.coeFn_const 2 _ 1
        have hg0 : W1p.gradient u =ᵐ[volume.restrict
            (ballOpen x₀ a : Set (EuclideanSpace ℝ (Fin (n + 1))))]
            fun _ ↦ (0 : EuclideanSpace ℝ (Fin (n + 1))) := by
          dsimp [u]; rw [W1p.gradient_const]; exact Lp.coeFn_zero _ 2 _
        filter_upwards [W1p.value_restrictL_ae hU u, W1p.gradient_restrictL_ae hU u,
          ae_restrict_of_ae_restrict_of_subset hU hv1,
          ae_restrict_of_ae_restrict_of_subset hU hg0] with x hv' hg' h1 h0
        rw [hv', hg', h1, h0, norm_zero]
        simp [σ]
      rw [integral_congr_ae h0, integral_zero]
    rw [huU_zero, dirichletPotentialEnergy_def]
    exact integral_nonneg fun x ↦ add_nonneg (by positivity) (hσ_nn _)
  refine ⟨hx₀, hσ_cont, hσ_le1, hu_min, fun hv_min ↦ ?_⟩
  let σ_bad : EuclideanSpace ℝ (Fin (n + 1)) → ℝ → ℝ :=
    fun x t ↦ (a / b) ^ 2 * σ (b * t + 2 * ⟪e0, a • x⟫_ℝ)
  have hv_glob : IsEnergyMinimizer σ_bad v := hv_min.isEnergyMinimizer
  let bump : ContDiffBump (0 : EuclideanSpace ℝ (Fin (n + 1))) :=
    ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let φ : 𝓓(ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ℝ) :=
    ⟨bump, bump.contDiff, bump.hasCompactSupport, by
      rw [bump.tsupport_eq]
      exact Metric.closedBall_subset_ball (by norm_num)⟩
  let ψ : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2 :=
    W1p.ofTestFunctionₗ volume (ballOpen 0 1) 2 φ
  have hfin_B1 : IsFiniteMeasure
      (volume.restrict (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :
        Set (EuclideanSpace ℝ (Fin (n + 1))))) :=
    isFiniteMeasure_restrict.2 (volume_ballOpen_ne_top 0 1)
  have hval_v : W1p.value v =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
      fun x ↦ -(x 0) := by
    have hv_u : W1p.value u =ᵐ[volume.restrict
        (ballOpen x₀ a : Set (EuclideanSpace ℝ (Fin (n + 1))))] fun _ ↦ (1 : ℝ) := by
      dsimp [u]; rw [W1p.value_const]; exact Lp.coeFn_const 2 _ 1
    have hv_sub : W1p.value (u - ℓ) =ᵐ[volume.restrict (Metric.ball x₀ a)]
        fun y ↦ 1 - 2 * ⟪e0, y⟫_ℝ := by
      filter_upwards [W1p.value_sub_ae u ℓ, hv_u,
        value_affineW1p_ae (ballOpen x₀ a) (isBounded_ballOpen x₀ a) 0 ((2 : ℝ) • e0)]
        with y hsub h1 h2
      rw [hsub, Pi.sub_apply, h1]
      change 1 - W1p.value
        (affineW1p (ballOpen x₀ a) (isBounded_ballOpen x₀ a) 0 ((2 : ℝ) • e0)) y = _
      rw [h2, zero_add, real_inner_smul_left]
    filter_upwards [value_rescaleW1p_ae x₀ ha hb (u - ℓ),
      ae_preimage_affine_ball ha hv_sub] with x hx1 hx2
    rw [hx1, hx2, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hnorm0 : ‖e0‖ = 1 := norm_eZeroE n
    have hinner0 : ⟪e0, x⟫_ℝ = x 0 := inner_eZeroE_left x
    rw [real_inner_self_eq_norm_sq, hnorm0, hinner0]
    dsimp [a, b]
    ring
  have hgrad_v : W1p.gradient v =ᵐ[volume.restrict
      (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)] fun _ ↦ -e0 := by
    have hg_u : W1p.gradient u =ᵐ[volume.restrict
        (ballOpen x₀ a : Set (EuclideanSpace ℝ (Fin (n + 1))))]
        fun _ ↦ (0 : EuclideanSpace ℝ (Fin (n + 1))) := by
      dsimp [u]; rw [W1p.gradient_const]; exact Lp.coeFn_zero _ 2 _
    have hg_sub : W1p.gradient (u - ℓ) =ᵐ[volume.restrict (Metric.ball x₀ a)]
        fun _ ↦ -((2 : ℝ) • e0) := by
      rw [W1p.gradient_sub]
      filter_upwards [Lp.coeFn_sub (W1p.gradient u) (W1p.gradient ℓ), hg_u,
        gradient_affineW1p_ae (ballOpen x₀ a) (isBounded_ballOpen x₀ a) 0 ((2 : ℝ) • e0)]
        with y hsub h0 h2
      rw [hsub, Pi.sub_apply, h0]
      change 0 - W1p.gradient
        (affineW1p (ballOpen x₀ a) (isBounded_ballOpen x₀ a) 0 ((2 : ℝ) • e0)) y = _
      rw [h2, zero_sub]
    filter_upwards [gradient_rescaleW1p_ae x₀ ha hb (u - ℓ),
      ae_preimage_affine_ball ha hg_sub] with x hx1 hx2
    rw [hx1, hx2, smul_neg, smul_smul]
    norm_num [a, b]
  let I₁ : ℝ := ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, bump x
  let I₂ : ℝ := (1 / 2 : ℝ) *
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ‖W1p.gradient ψ x‖ ^ 2) +
    (1 / 4 : ℝ) * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, bump x ^ 2)
  have hI₁_pos : 0 < I₁ := by
    have hvol_pos :
        0 < volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 4)) := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      exact ⟨measure_closedBall_pos volume 0 (by norm_num),
        (Metric.isBounded_closedBall).measure_lt_top⟩
    have hle : volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 4)) ≤
        I₁ := by
      have h1 : (∫ _x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 4), (1 : ℝ)) =
          volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 4)) := by
        rw [setIntegral_const, smul_eq_mul, mul_one]
      have h2 : (∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 4), bump x) =
          ∫ _x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 4), (1 : ℝ) :=
        setIntegral_congr_fun measurableSet_closedBall fun x hx ↦ bump.one_of_mem_closedBall hx
      rw [← h1, ← h2]
      exact setIntegral_mono_set
        (bump.continuous.continuousOn.integrableOn_compact
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) |>.mono_set
          Metric.ball_subset_closedBall)
        (Filter.Eventually.of_forall fun _ ↦ bump.nonneg)
        (Filter.Eventually.of_forall (Metric.closedBall_subset_ball (by norm_num)))
    linarith
  have hI₂_nn : 0 ≤ I₂ :=
    add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
  let ε : ℝ := min (1 / 2) (I₁ / (4 * (I₂ + 1)))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hI₁_pos (by linarith))
  have hε_le : ε ≤ 1 / 2 := min_le_left _ _
  have hε_small : ε * I₂ < (1 / 2 : ℝ) * I₁ := by
    have h1 : ε ≤ I₁ / (4 * (I₂ + 1)) := min_le_right _ _
    have h2 : ε * I₂ ≤ (I₁ / (4 * (I₂ + 1))) * I₂ := mul_le_mul_of_nonneg_right h1 hI₂_nn
    have h3 : (I₁ / (4 * (I₂ + 1))) * I₂ < (1 / 4 : ℝ) * I₁ := by
      have hden : 0 < 4 * (I₂ + 1) := by linarith
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith
    linarith
  have hcomp_mem : (v + ε • ψ) - v ∈ w1p0Submodule volume (ballOpen 0 1) 2 := by
    rw [add_sub_cancel_left]
    exact (w1p0Submodule volume (ballOpen 0 1) 2).smul_mem ε
      (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)
  have hmin_le : dirichletPotentialEnergy σ_bad v ≤ dirichletPotentialEnergy σ_bad (v + ε • ψ) :=
    (isEnergyMinimizer_iff σ_bad v).1 hv_glob (v + ε • ψ) hcomp_mem
  have hσ_bad_meas : Measurable (Function.uncurry σ_bad) := by
    have hcont : Continuous (Function.uncurry σ_bad) := by
      change Continuous (fun q : EuclideanSpace ℝ (Fin (n + 1)) × ℝ ↦
        (a / b) ^ 2 * σ (b * q.2 + 2 * ⟪e0, a • q.1⟫_ℝ))
      fun_prop
    exact hcont.measurable
  have hσ_bad_bdd : ∀ x t, |σ_bad x t| ≤ 1 := fun x t ↦ by
    dsimp [σ_bad, a, b]
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have := hσ_le1 (1 * t + 2 * ⟪e0, (1 / 2 : ℝ) • x⟫_ℝ)
    nlinarith
  have hint_v : IntegrableOn (fun x ↦ σ_bad x (W1p.value v x))
      (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 : Set (EuclideanSpace ℝ (Fin (n + 1))))
      volume :=
    integrableOn_potential_of_bound hσ_bad_meas hσ_bad_bdd (volume_ballOpen_ne_top 0 1) v
  have hint_ve : IntegrableOn (fun x ↦ σ_bad x (W1p.value (v + ε • ψ) x))
      (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 : Set (EuclideanSpace ℝ (Fin (n + 1))))
      volume :=
    integrableOn_potential_of_bound hσ_bad_meas hσ_bad_bdd (volume_ballOpen_ne_top 0 1) (v + ε • ψ)
  have hfin_ball : IsFiniteMeasure
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
    isFiniteMeasure_restrict.2 (volume_ballOpen_ne_top 0 1)
  have hdir_diff :
      (1 / 2 : ℝ) * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          ‖W1p.gradient (v + ε • ψ) x‖ ^ 2) -
        (1 / 2 : ℝ) * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          ‖W1p.gradient v x‖ ^ 2) =
      (1 / 2 : ℝ) * ε ^ 2 *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ‖W1p.gradient ψ x‖ ^ 2) := by
    have hgrad_ve : W1p.gradient (v + ε • ψ) =ᵐ[volume.restrict
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)]
        fun x ↦ -e0 + ε • W1p.gradient ψ x := by
      have hsm : W1p.gradient (v + ε • ψ) = W1p.gradient v + ε • W1p.gradient ψ := by
        simp only [← W1p.gradientL_apply, map_add, map_smul]
      rw [hsm]
      filter_upwards [Lp.coeFn_add (W1p.gradient v) (ε • W1p.gradient ψ),
        Lp.coeFn_smul ε (W1p.gradient ψ), hgrad_v] with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3]
    have h1 : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ‖W1p.gradient (v + ε • ψ) x‖ ^ 2) =
        (∫ _x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, (1 : ℝ)) -
        2 * ε * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          ⟪W1p.gradient ψ x, e0⟫_ℝ) +
        ε ^ 2 * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          ‖W1p.gradient ψ x‖ ^ 2) := by
      have hcongr : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          ‖W1p.gradient (v + ε • ψ) x‖ ^ 2) =
          ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
            (((1 : ℝ) + (-2 * ε) * ⟪W1p.gradient ψ x, e0⟫_ℝ) +
              ε ^ 2 * ‖W1p.gradient ψ x‖ ^ 2) := by
        refine integral_congr_ae ?_
        filter_upwards [hgrad_ve] with x hx
        rw [hx, norm_add_sq_real, norm_neg, norm_eZeroE, norm_smul, Real.norm_of_nonneg hε_pos.le,
          inner_neg_left, real_inner_smul_right, real_inner_comm]
        ring
      have hI_a : IntegrableOn (fun _x ↦ (1 : ℝ))
          (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) volume := integrable_const _
      have hI_b : IntegrableOn (fun x ↦ (-2 * ε) * ⟪W1p.gradient ψ x, e0⟫_ℝ)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) volume :=
        (((Lp.memLp (W1p.gradient ψ)).inner_const e0).integrable one_le_two).const_mul _
      have hI_ab : IntegrableOn (fun x ↦ (1 : ℝ) + (-2 * ε) * ⟪W1p.gradient ψ x, e0⟫_ℝ)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) volume := hI_a.add hI_b
      have hI_c : IntegrableOn (fun x ↦ ε ^ 2 * ‖W1p.gradient ψ x‖ ^ 2)
          (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) volume :=
        (integrable_norm_gradient_sq ψ).const_mul _
      rw [hcongr, integral_add hI_ab hI_c, integral_add hI_a hI_b,
        integral_const_mul, integral_const_mul]
      ring
    have h2 : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ‖W1p.gradient v x‖ ^ 2) =
        ∫ _x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, (1 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [hgrad_v] with x hx
      rw [hx, norm_neg, norm_eZeroE, one_pow]
    have hzero : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        ⟪W1p.gradient ψ x, e0⟫_ℝ) = 0 :=
      W1p0.setIntegral_inner_gradient_eq_zero (isBounded_ballOpen 0 1)
        ⟨ψ, (ClosedSubmodule.mem_toSubmodule_iff _ _).2 (W1p.ofTestFunctionₗ_mem_w1p0Submodule φ)⟩
        e0
    rw [h1, h2, hzero]
    ring
  have hpot_diff :
      (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          σ_bad x (W1p.value (v + ε • ψ) x)) -
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          σ_bad x (W1p.value v x)) =
      -(ε / 2) * I₁ + (1 / 4 : ℝ) * ε ^ 2 *
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, bump x ^ 2) := by
    have hpot_v : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        σ_bad x (W1p.value v x)) =
        ∫ _x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, (1 / 4 : ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [hval_v] with x hx
      dsimp [σ_bad, σ, a, b]
      rw [hx, real_inner_smul_right, inner_eZeroE_left]
      have : 1 * -x 0 + 2 * (1 / 2 * x 0) - 1 = -1 := by ring
      rw [this]
      norm_num
    have hpot_ve : (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        σ_bad x (W1p.value (v + ε • ψ) x)) =
        ∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          (((1 / 4 : ℝ) + (-(ε / 2)) * bump x) + (1 / 4 : ℝ) * ε ^ 2 * bump x ^ 2) := by
      refine integral_congr_ae ?_
      filter_upwards [W1p.value_add_ae v (ε • ψ), W1p.value_smul_ae ε ψ,
        W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := ballOpen 0 1) (p := 2) φ,
        hval_v] with x hadd hsm hphi hvx
      dsimp [σ_bad, σ, a, b]
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hphi, hvx, real_inner_smul_right,
        inner_eZeroE_left]
      change (1 / 2 / 1) ^ 2 * min 1 ((1 * (-x 0 + ε * bump x) + 2 * (1 / 2 * x 0) - 1) ^ 2) = _
      have harg : 1 * (-x 0 + ε * bump x) + 2 * (1 / 2 * x 0) - 1 = ε * bump x - 1 := by ring
      rw [harg]
      have hle1 : (ε * bump x - 1) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ ε * bump x := mul_nonneg hε_pos.le bump.nonneg
        have h1 : ε * bump x ≤ 1 / 2 :=
          (mul_le_of_le_one_right hε_pos.le (bump.le_one (x := x))).trans hε_le
        have habs : |ε * bump x - 1| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        exact (sq_le_one_iff_abs_le_one _).2 habs
      rw [min_eq_right hle1]
      ring
    have hI_a : IntegrableOn (fun _x ↦ (1 / 4 : ℝ))
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) volume := integrable_const _
    have hI_b : IntegrableOn (fun x ↦ (-(ε / 2)) * bump x)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) volume :=
      ((bump.continuous.continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).mono_set
        Metric.ball_subset_closedBall).const_mul _
    have hI_ab : IntegrableOn (fun x ↦ (1 / 4 : ℝ) + (-(ε / 2)) * bump x)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) volume := hI_a.add hI_b
    have hI_c : IntegrableOn (fun x ↦ (1 / 4 : ℝ) * ε ^ 2 * bump x ^ 2)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) volume :=
      (((bump.continuous.pow 2).continuousOn.integrableOn_compact
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)).mono_set
        Metric.ball_subset_closedBall).const_mul _
    rw [hpot_ve, hpot_v, integral_add hI_ab hI_c, integral_add hI_a hI_b,
      integral_const_mul, integral_const_mul]
    dsimp only [I₁]
    ring
  rw [dirichletPotentialEnergy_le_iff_integral hint_v hint_ve] at hmin_le
  simp only [coe_ballOpen] at hmin_le
  have htot :
      ((1 / 2 : ℝ) * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          ‖W1p.gradient (v + ε • ψ) x‖ ^ 2) +
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          σ_bad x (W1p.value (v + ε • ψ) x))) -
      ((1 / 2 : ℝ) * (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          ‖W1p.gradient v x‖ ^ 2) +
        (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          σ_bad x (W1p.value v x))) =
      ε * (ε * I₂ - (1 / 2 : ℝ) * I₁) := by
    have hsum := congrArg₂ (· + ·) hdir_diff hpot_diff
    have hrhs :
        (1 / 2 : ℝ) * ε ^ 2 *
            (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ‖W1p.gradient ψ x‖ ^ 2) +
          (-(ε / 2) * I₁ + (1 / 4 : ℝ) * ε ^ 2 *
            (∫ x in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, bump x ^ 2)) =
        ε * (ε * I₂ - (1 / 2 : ℝ) * I₁) := by
      dsimp only [I₂]
      ring
    linarith
  have hneg : ε * (ε * I₂ - (1 / 2 : ℝ) * I₁) < 0 :=
    mul_neg_of_pos_of_neg hε_pos (sub_neg.2 hε_small)
  linarith

/-- **Erratum 2 (Proposition 3.1, `ASTU4-FINAL.tex:314`, `arXiv:2508.14736v1`)**:
Without the potential term `√‖σ‖_∞` on the right-hand side, the homogeneous interior Hölder
estimate `[u]_{C^{0,α}(B_{1/2})} ≤ C ‖u‖_{L²(B_1)}` fails for every `α ∈ (0, 1)` and every
constant `C : ℝ`. -/
theorem not_prop31_homogeneous_holder_without_potential_term (n : ℕ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ C : ℝ, ∃ (σ : ℝ → ℝ) (u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2),
      Continuous σ ∧ (∀ t, |σ t| ≤ 1) ∧
      IsLocalEnergyMinimizer (fun _ ↦ σ) u ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
        0 ≤ W1p.value u x ∧ W1p.value u x ≤ 1) ∧
      ¬ HolderOnWith
          (Real.toNNReal (C * Real.sqrt
            (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value u y ^ 2)))
          ⟨α, hα0.le⟩ (preciseRepresentative volume (W1p.value u))
          (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2)) := by
  intro C
  let C₀ : ℝ := max C 0
  let V : ℝ := Real.sqrt (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  let A : ℝ := 2 * (C₀ * V + 1)
  have hA : 1 < A := by dsimp [A]; nlinarith
  let r : ℝ := min (1 / 4) (A⁻¹ ^ (α⁻¹))
  have hr0 : 0 < r := lt_min (by norm_num) (Real.rpow_pos_of_pos (inv_pos.2 (by linarith)) _)
  have hr_quarter : r ≤ 1 / 4 := min_le_left _ _
  have hr1 : r ≤ 1 := hr_quarter.trans (by norm_num)
  have hr_half : r < 1 / 2 := hr_quarter.trans_lt (by norm_num)
  have hr_pow : r ^ α ≤ A⁻¹ := by
    calc r ^ α ≤ (A⁻¹ ^ (α⁻¹)) ^ α :=
          Real.rpow_le_rpow hr0.le (min_le_right _ _) hα0.le
      _ = A⁻¹ ^ (α⁻¹ * α) := (Real.rpow_mul (inv_nonneg.2 (by linarith)) _ _).symm
      _ = A⁻¹ := by rw [inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  obtain ⟨u, hmin, _, hbds, hrep, hL2⟩ := exists_tent_localMinimizer n hr0
  refine ⟨tentPotential r, u, continuous_tentPotential r,
    fun t ↦ by
      rw [abs_of_nonneg (tentPotential_nonneg r t)]
      exact (tentPotential_le r t).trans (by nlinarith),
    hmin, ?_, fun hhold ↦ ?_⟩
  · filter_upwards [hbds] with x hx
    exact ⟨hx.1, hx.2.trans (by nlinarith)⟩
  · have h0_mem : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) :=
      Metric.mem_ball_self (by norm_num)
    have hr_mem : r • eZeroE n ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2) := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_eZeroE, mul_one,
        Real.norm_of_nonneg hr0.le]
      exact hr_half
    have hdist_le := hhold.dist_le (x := r • eZeroE n) hr_mem (y := 0) h0_mem
    have hrep0 : preciseRepresentative volume (W1p.value u) 0 = 0 := by
      rw [hrep 0 (Metric.mem_ball_self zero_lt_one)]
      simp [tentProfile_def]
    have hrepr : preciseRepresentative volume (W1p.value u) (r • eZeroE n) = r ^ 2 / 4 := by
      have hB1 : r • eZeroE n ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
        Metric.ball_subset_ball (by norm_num) hr_mem
      rw [hrep _ hB1]
      have hcoord : (r • eZeroE n) 0 = r := by simp [eZeroE]
      rw [hcoord]
      simp [tentProfile_def, not_le.2 hr0, not_le.2 (half_lt_self hr0)]
    have hdist_x : dist (r • eZeroE n) (0 : EuclideanSpace ℝ (Fin (n + 1))) = r := by
      rw [dist_zero_right, norm_smul, norm_eZeroE, mul_one, Real.norm_of_nonneg hr0.le]
    rw [hrepr, hrep0, hdist_x, Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hdist_le
    have hconst_le :
        (Real.toNNReal (C * Real.sqrt
          (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, W1p.value u y ^ 2)) : ℝ) ≤
        C₀ * ((r ^ 2 / 4) * V) := by
      rw [Real.coe_toNNReal']
      exact max_le (mul_le_mul (le_max_left C 0) hL2 (Real.sqrt_nonneg _) hC₀) (by positivity)
    have h1 : r ^ 2 / 4 ≤ (C₀ * ((r ^ 2 / 4) * V)) * r ^ α :=
      hdist_le.trans (mul_le_mul_of_nonneg_right hconst_le (Real.rpow_nonneg hr0.le _))
    have h2 : C₀ * V * r ^ α < 1 := by
      calc C₀ * V * r ^ α ≤ (C₀ * V) * A⁻¹ :=
            mul_le_mul_of_nonneg_left hr_pow (mul_nonneg hC₀ hV)
        _ < 1 := by
            rw [mul_inv_lt_iff₀ (by linarith)]
            dsimp [A]; linarith
    have hpos : 0 < r ^ 2 / 4 := by positivity
    nlinarith

/-- **Erratum 3 (Proposition 3.2, `ASTU4-FINAL.tex:420`, `arXiv:2508.14736v1`)**:
Without the potential term `√‖σ‖_∞` on the right-hand side, the homogeneous interior
Log-Lipschitz estimate `|u(x) - u(y)| ≤ C ‖u‖_{L²(B_1)} ‖x - y‖ log(‖x - y‖⁻¹)` fails for
every constant `C : ℝ`. -/
theorem not_prop32_homogeneous_logLipschitz_without_potential_term (n : ℕ) :
    ∀ C : ℝ, ∃ (σ : ℝ → ℝ) (u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2),
      Continuous σ ∧ (∀ t, |σ t| ≤ 1) ∧
      IsLocalEnergyMinimizer (fun _ ↦ σ) u ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
        0 ≤ W1p.value u x ∧ W1p.value u x ≤ 1) ∧
      ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2),
        ∃ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2),
          x ≠ y ∧ ‖x - y‖ ≤ 1 / 4 ∧
          C * Real.sqrt (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
                W1p.value u z ^ 2) * ‖x - y‖ * Real.log (‖x - y‖⁻¹) <
            |preciseRepresentative volume (W1p.value u) x -
              preciseRepresentative volume (W1p.value u) y| := by
  intro C
  let C₀ : ℝ := max C 0
  let V : ℝ := Real.sqrt (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  let r : ℝ := min (1 / 4) (1 / (4 * (C₀ * V + 1)) ^ 2)
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_quarter : r ≤ 1 / 4 := min_le_left _ _
  have hr1 : r ≤ 1 := hr_quarter.trans (by norm_num)
  have hr_half : r < 1 / 2 := hr_quarter.trans_lt (by norm_num)
  have hsqrt_r : Real.sqrt r ≤ 1 / (4 * (C₀ * V + 1)) := by
    have hsq : (1 : ℝ) / (4 * (C₀ * V + 1)) ^ 2 = (1 / (4 * (C₀ * V + 1))) ^ 2 := by
      rw [div_pow, one_pow]
    calc Real.sqrt r ≤ Real.sqrt (1 / (4 * (C₀ * V + 1)) ^ 2) :=
          Real.sqrt_le_sqrt (min_le_right _ _)
      _ = 1 / (4 * (C₀ * V + 1)) := by rw [hsq, Real.sqrt_sq (by positivity)]
  have hlog_bound : r * Real.log (r⁻¹) ≤ 2 * Real.sqrt r := by
    have hsr : 0 < Real.sqrt r := Real.sqrt_pos.2 hr0
    have hinv_eq : r⁻¹ = (Real.sqrt r)⁻¹ ^ 2 := by
      rw [inv_pow, Real.sq_sqrt hr0.le]
    have hlog1 : Real.log ((Real.sqrt r)⁻¹) ≤ (Real.sqrt r)⁻¹ := by
      linarith [Real.log_le_sub_one_of_pos (inv_pos.2 hsr)]
    calc r * Real.log (r⁻¹) = r * Real.log ((Real.sqrt r)⁻¹ ^ 2) := by rw [hinv_eq]
      _ = r * (2 * Real.log ((Real.sqrt r)⁻¹)) := by rw [Real.log_pow]; norm_num
      _ ≤ r * (2 * (Real.sqrt r)⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog1 (by norm_num)) hr0.le
      _ = 2 * Real.sqrt r := by
          have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0.le
          field_simp [hsr.ne']
          linarith
  obtain ⟨u, hmin, _, hbds, hrep, hL2⟩ := exists_tent_localMinimizer n hr0
  refine ⟨tentPotential r, u, continuous_tentPotential r,
    fun t ↦ by
      rw [abs_of_nonneg (tentPotential_nonneg r t)]
      exact (tentPotential_le r t).trans (by nlinarith),
    hmin, ?_, r • eZeroE n, ?_, 0, Metric.mem_ball_self (by norm_num), ?_, ?_, ?_⟩
  · filter_upwards [hbds] with x hx
    exact ⟨hx.1, hx.2.trans (by nlinarith)⟩
  · rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_eZeroE, mul_one,
      Real.norm_of_nonneg hr0.le]
    exact hr_half
  · intro h0
    have hnorm : ‖r • eZeroE n‖ = 0 := by rw [h0, norm_zero]
    rw [norm_smul, norm_eZeroE, mul_one, Real.norm_of_nonneg hr0.le] at hnorm
    linarith
  · rw [sub_zero, norm_smul, norm_eZeroE, mul_one, Real.norm_of_nonneg hr0.le]
    exact hr_quarter
  · have hnorm_xy : ‖r • eZeroE n - (0 : EuclideanSpace ℝ (Fin (n + 1)))‖ = r := by
      rw [sub_zero, norm_smul, norm_eZeroE, mul_one, Real.norm_of_nonneg hr0.le]
    have hrep0 : preciseRepresentative volume (W1p.value u) 0 = 0 := by
      rw [hrep 0 (Metric.mem_ball_self zero_lt_one)]
      simp [tentProfile_def]
    have hrepr : preciseRepresentative volume (W1p.value u) (r • eZeroE n) = r ^ 2 / 4 := by
      have hB1 : r • eZeroE n ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_eZeroE, mul_one,
          Real.norm_of_nonneg hr0.le]
        exact hr_half.trans (by norm_num)
      rw [hrep _ hB1]
      have hcoord : (r • eZeroE n) 0 = r := by simp [eZeroE]
      rw [hcoord]
      simp [tentProfile_def, not_le.2 hr0, not_le.2 (half_lt_self hr0)]
    rw [hnorm_xy, hrepr, hrep0, sub_zero, abs_of_pos (by positivity)]
    have hlog_nn : 0 ≤ Real.log (r⁻¹) := Real.log_nonneg (by
      rw [one_le_inv₀ hr0]; exact hr1)
    have h1 : C * Real.sqrt (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          W1p.value u z ^ 2) * r * Real.log (r⁻¹) ≤
        (r ^ 2 / 4) * (C₀ * V * (r * Real.log (r⁻¹))) := by
      have hC : C * Real.sqrt (∫ z in Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          W1p.value u z ^ 2) ≤ C₀ * ((r ^ 2 / 4) * V) :=
        mul_le_mul (le_max_left C 0) hL2 (Real.sqrt_nonneg _) hC₀
      have hmul := mul_le_mul_of_nonneg_right hC (mul_nonneg hr0.le hlog_nn)
      linarith
    have h2 : C₀ * V * (r * Real.log (r⁻¹)) < 1 := by
      calc C₀ * V * (r * Real.log (r⁻¹)) ≤ C₀ * V * (2 * Real.sqrt r) :=
            mul_le_mul_of_nonneg_left hlog_bound (mul_nonneg hC₀ hV)
        _ ≤ C₀ * V * (2 * (1 / (4 * (C₀ * V + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_r (by norm_num))
              (mul_nonneg hC₀ hV)
        _ < 1 := by
            have hden : 0 < 4 * (C₀ * V + 1) := by positivity
            have : C₀ * V * (2 * (1 / (4 * (C₀ * V + 1)))) =
                (2 * (C₀ * V)) / (4 * (C₀ * V + 1)) := by ring
            rw [this, div_lt_one hden]
            nlinarith
    have hpos : 0 < r ^ 2 / 4 := by positivity
    nlinarith

/-- **Erratum 4 (Proposition 3.3, `ASTU4-FINAL.tex:474`, `arXiv:2508.14736v1`)**:
Without the potential term `‖σ‖_{C^{0,γ}}` on the right-hand side, the homogeneous interior
`C^{1,α}` estimate `‖u‖_{C^{1,α}(B_{1/2})} ≤ C ‖u‖_{L^∞(B_1)}` fails for every `γ ∈ (0, 1)` and
every constant `C : ℝ` (already at the gradient level `‖∇u‖_{L^∞(B_{1/2})}`). -/
theorem not_prop33_homogeneous_c1alpha_without_potential_term (n : ℕ) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ C : ℝ, ∃ (σ : ℝ → ℝ) (u : W1p volume (ballOpen (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) 2)
      (M_u : ℝ) (uRep : EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      HolderWith 1 ⟨γ, hγ0.le⟩ σ ∧ (∀ t, |σ t| ≤ 1) ∧
      IsLocalEnergyMinimizer (fun _ ↦ σ) u ∧
      0 < M_u ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
        0 ≤ W1p.value u x ∧ W1p.value u x ≤ 1) ∧
      (∀ᵐ x ∂volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1),
        |W1p.value u x| ≤ M_u) ∧
      ContDiff ℝ 1 uRep ∧
      (W1p.value u =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2))]
        uRep) ∧
      EqOn (preciseRepresentative volume (W1p.value u)) uRep
        (Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2)) ∧
      ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2),
        C * M_u < ‖∇ uRep x‖ := by
  intro C
  let C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  let r : ℝ := min (1 / 4) (1 / (C₀ + 1))
  have hr0 : 0 < r := lt_min (by norm_num) (by positivity)
  have hr_quarter : r ≤ 1 / 4 := min_le_left _ _
  have hr1 : r ≤ 1 := hr_quarter.trans (by norm_num)
  obtain ⟨u, hmin, hv, hbds, hrep, _⟩ := exists_tent_localMinimizer n hr0
  let uRep : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ tentProfile r (x 0)
  have hcd_prof : ContDiff ℝ 1 (tentProfile r) := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s ↦ (hasDerivAt_tentProfile hr0 s).differentiableAt, ?_⟩
    convert continuous_tentProfileDeriv hr0 using 1
    ext s
    exact (hasDerivAt_tentProfile hr0 s).deriv
  have huRep_cd : ContDiff ℝ 1 uRep := by
    have heq : uRep = tentProfile r ∘ innerSL ℝ (eZeroE n) := by
      ext x; simp [uRep, inner_eZeroE_left]
    rw [heq]
    exact hcd_prof.comp (innerSL ℝ (eZeroE n)).contDiff
  have hgrad_uRep : ∀ x : EuclideanSpace ℝ (Fin (n + 1)),
      ∇ uRep x = tentProfileDeriv r (x 0) • eZeroE n := by
    intro x
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (n + 1)) ↦ y 0)
        (innerSL ℝ (eZeroE n)) x := by
      convert (innerSL ℝ (eZeroE n)).hasFDerivAt (x := x) using 1
      ext y; simp [inner_eZeroE_left]
    have hfd : HasFDerivAt uRep (tentProfileDeriv r (x 0) • innerSL ℝ (eZeroE n)) x := by
      simpa [uRep, Function.comp_def] using
        (hasDerivAt_tentProfile hr0 (x 0)).comp_hasFDerivAt x h1
    have hg : HasGradientAt uRep (tentProfileDeriv r (x 0) • eZeroE n) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      convert hfd using 1
      rw [map_smul]
      rfl
    exact hg.gradient
  refine ⟨tentPotential r, u, r ^ 2 / 4, uRep,
    holderWith_tentPotential hr0 hr1 hγ0 hγ1,
    fun t ↦ by
      rw [abs_of_nonneg (tentPotential_nonneg r t)]
      exact (tentPotential_le r t).trans (by nlinarith),
    hmin, by positivity, ?_, ?_, huRep_cd, ?_, ?_, (r / 2) • eZeroE n, ?_, ?_⟩
  · filter_upwards [hbds] with x hx
    exact ⟨hx.1, hx.2.trans (by nlinarith)⟩
  · filter_upwards [hbds] with x hx
    rw [abs_of_nonneg hx.1]
    exact hx.2
  · exact ae_restrict_of_ae_restrict_of_subset (Metric.ball_subset_ball (by norm_num)) hv
  · intro x hx
    exact hrep x (Metric.ball_subset_ball (by norm_num) hx)
  · rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_eZeroE, mul_one,
      Real.norm_of_nonneg (half_pos hr0).le]
    linarith
  · rw [hgrad_uRep]
    have hcoord : ((r / 2) • eZeroE n) 0 = r / 2 := by simp [eZeroE]
    rw [hcoord]
    have hd : tentProfileDeriv r (r / 2) = r / 2 := by
      simp [tentProfileDeriv_def, not_le.2 (half_pos hr0)]
    rw [hd, norm_smul, norm_eZeroE, mul_one, Real.norm_of_nonneg (half_pos hr0).le]
    have hCr : C * r < 2 := by
      have h1 : r ≤ 1 / (C₀ + 1) := min_le_right _ _
      have h2 : C * r ≤ C₀ * (1 / (C₀ + 1)) := by
        calc C * r ≤ C₀ * r := mul_le_mul_of_nonneg_right (le_max_left C 0) hr0.le
          _ ≤ C₀ * (1 / (C₀ + 1)) := mul_le_mul_of_nonneg_left h1 hC₀
      have h3 : C₀ * (1 / (C₀ + 1)) < 1 := by
        rw [mul_one_div, div_lt_one (by linarith)]
        linarith
      linarith
    nlinarith

/-- **Erratum 5 (Proofs of Theorems 4.1 & 5.1, `ASTU4-FINAL.tex:556, 606`, `arXiv:2508.14736v1`)**:
For `x₀ ∈ B_{1/2}(0)` and `x ∈ B_1(0)`, the rescaled point `x₀ + (1 / 2) x` need not lie in
`B_{3/4}(0)` (it can reach radius `< 1`, requiring the full ambient ball `B_1(0)`). -/
theorem exists_rescaling_point_exits_ball_three_quarters (n : ℕ) :
    ∃ x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 2),
      ∃ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        x₀ + (2⁻¹ : ℝ) • x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (3 / 4) := by
  refine ⟨(3 / 8 : ℝ) • eZeroE n, ?_, (7 / 8 : ℝ) • eZeroE n, ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_eZeroE, mul_one,
      Real.norm_of_nonneg (by norm_num)]
    norm_num
  · rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_eZeroE, mul_one,
      Real.norm_of_nonneg (by norm_num)]
    norm_num
  · rw [Metric.mem_ball, dist_zero_right, smul_smul, ← add_smul, norm_smul, norm_eZeroE, mul_one,
      Real.norm_of_nonneg (by norm_num)]
    norm_num

end ErrataCounterexamples

end Papers.arxiv_2508_14736

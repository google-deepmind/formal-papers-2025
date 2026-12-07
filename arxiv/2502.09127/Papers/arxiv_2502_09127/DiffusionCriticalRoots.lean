module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvam Pal, Leonardo Dagdug, Dibakar Ghosh,
   Denis Boyer, Arnab Pal, "Universal criterion for selective outcomes under stochastic
   resetting", arXiv:2502.09127 (v2), https://arxiv.org/abs/2502.09127, DOI:
   https://doi.org/10.1103/p3yc-kmt1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09127.DiffusionObservables

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cubic Boundary Polynomials and Critical Root Enclosures for 1D Diffusion

Cubic boundary polynomials `rightBoundaryPoly` (Eq. `(22)`) and `leftBoundaryPoly` (Eq. `(23)`),
existence and monotonicity-based isolation of their roots `rightCrit₁`, `rightCrit₂`, `leftCrit₁`,
`leftCrit₂` in `(0, 1)`, sign-region equivalences with `CV^±` vs. `Λ^±`, rational enclosures,
and the complete strict ordering `crit_ordering` of all six critical points (`arXiv:2502.09127v2`,
Section 3 and Appendix D).

## Main declarations

* `Papers.«arxiv-2502.09127».rightBoundaryPoly`,
  `Papers.«arxiv-2502.09127».leftBoundaryPoly`:
  cubic boundary polynomials Eqs. `(22)` and `(23)`.
* `Papers.«arxiv-2502.09127».exists_rightCrit₁`,
  `Papers.«arxiv-2502.09127».exists_rightCrit₂`,
  `Papers.«arxiv-2502.09127».rightCrit₁` (`rightCrit₁_def`),
  `Papers.«arxiv-2502.09127».rightCrit₂` (`rightCrit₂_def`),
  `Papers.«arxiv-2502.09127».leftCrit₁` (`leftCrit₁_def`),
  `Papers.«arxiv-2502.09127».leftCrit₂` (`leftCrit₂_def`):
  the four critical roots in `(0, 1)` of `CV^±(u) = Λ^±(u)`.
* `Papers.«arxiv-2502.09127».diffRightThreshold_lt_diffRightCondCV_mem_iff`,
  `Papers.«arxiv-2502.09127».diffRightCondCV_lt_diffRightThreshold_mem_iff`,
  `Papers.«arxiv-2502.09127».diffLeftThreshold_lt_diffLeftCondCV_mem_iff`,
  `Papers.«arxiv-2502.09127».diffLeftCondCV_lt_diffLeftThreshold_mem_iff`:
  exact interval characterizations of `CV^± > Λ^±` and `CV^± < Λ^±` on `(0, 1)`.
* `Papers.«arxiv-2502.09127».rightCrit₁_bounds`,
  `Papers.«arxiv-2502.09127».rightCrit₂_bounds`,
  `Papers.«arxiv-2502.09127».rightCrit₂_lt_9544277`,
  `Papers.«arxiv-2502.09127».leftCrit₁_bounds`,
  `Papers.«arxiv-2502.09127».leftCrit₁_gt_0455723`,
  `Papers.«arxiv-2502.09127».leftCrit₂_bounds`,
  `Papers.«arxiv-2502.09127».crit_ordering`:
  certified rational enclosures and total ordering of all six critical points in `(0, 1)`.

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2502_09127

/-! ## 1. Cubic Boundary Polynomials (Eqs. (22)–(23)) -/

/-- Cubic boundary polynomial for the right exit condition `CV^+(u) = Λ^+(u)` (Eq. `(22)`). -/
def rightBoundaryPoly (u : ℝ) : ℝ :=
  4 - 11 * u - 11 * u ^ 2 + 19 * u ^ 3

theorem rightBoundaryPoly_def :
    rightBoundaryPoly = fun u ↦ 4 - 11 * u - 11 * u ^ 2 + 19 * u ^ 3 := by
  funext u
  rw [rightBoundaryPoly]

@[simp]
theorem rightBoundaryPoly_apply (u : ℝ) :
    rightBoundaryPoly u = 4 - 11 * u - 11 * u ^ 2 + 19 * u ^ 3 := by
  rw [rightBoundaryPoly]

/-- Cubic boundary polynomial for the left exit condition `CV^-(u) = Λ^-(u)` (Eq. `(23)`). -/
def leftBoundaryPoly (u : ℝ) : ℝ :=
  1 - 24 * u + 46 * u ^ 2 - 19 * u ^ 3

theorem leftBoundaryPoly_def :
    leftBoundaryPoly = fun u ↦ 1 - 24 * u + 46 * u ^ 2 - 19 * u ^ 3 := by
  funext u
  rw [leftBoundaryPoly]

@[simp]
theorem leftBoundaryPoly_apply (u : ℝ) :
    leftBoundaryPoly u = 1 - 24 * u + 46 * u ^ 2 - 19 * u ^ 3 := by
  rw [leftBoundaryPoly]

theorem leftBoundaryPoly_eq (u : ℝ) :
    leftBoundaryPoly u = rightBoundaryPoly (1 - u) := by
  simp only [leftBoundaryPoly_apply, rightBoundaryPoly_apply]
  ring

theorem rightBoundaryPoly_one_sub (u : ℝ) :
    rightBoundaryPoly (1 - u) = leftBoundaryPoly u :=
  (leftBoundaryPoly_eq u).symm

theorem diffRightThreshold_lt_diffRightCondCV_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    diffRightThreshold u < diffRightCondCV u ↔ 0 < rightBoundaryPoly u := by
  rcases hu with ⟨hu0, hu1⟩
  have hpos1 : 0 ≤ 3 * u * (1 + u - u ^ 2) / (2 * (1 - u) * (1 + u) ^ 2) := by
    have h1 : 0 < 1 + u - u ^ 2 := by nlinarith
    have h2 : 0 < 1 - u := sub_pos.mpr hu1
    have h3 : 0 < 1 + u := by linarith
    positivity
  have hden : 0 < 10 * (1 - u) * (1 + u) ^ 2 := by
    have h2 : 0 < 1 - u := sub_pos.mpr hu1
    have h3 : 0 < 1 + u := by linarith
    positivity
  rw [diffRightThreshold_apply, diffRightCondCV_apply, Real.sqrt_lt_sqrt_iff hpos1]
  have hdiff : 2 * (1 + u ^ 2) / (5 * (1 - u ^ 2)) -
      3 * u * (1 + u - u ^ 2) / (2 * (1 - u) * (1 + u) ^ 2) =
      rightBoundaryPoly u / (10 * (1 - u) * (1 + u) ^ 2) := by
    have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'
    have h1pu : 1 + u ≠ 0 := by linarith
    have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith
    rw [rightBoundaryPoly_apply]
    field_simp
    ring
  constructor
  · intro h
    have hsub : 0 < rightBoundaryPoly u / (10 * (1 - u) * (1 + u) ^ 2) := by linarith
    exact (div_pos_iff_of_pos_right hden).mp hsub
  · intro h
    have hsub : 0 < rightBoundaryPoly u / (10 * (1 - u) * (1 + u) ^ 2) := div_pos h hden
    linarith

theorem diffRightCondCV_lt_diffRightThreshold_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    diffRightCondCV u < diffRightThreshold u ↔ rightBoundaryPoly u < 0 := by
  rcases hu with ⟨hu0, hu1⟩
  have hpos2 : 0 ≤ 2 * (1 + u ^ 2) / (5 * (1 - u ^ 2)) := by
    have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
    positivity
  have hden : 0 < 10 * (1 - u) * (1 + u) ^ 2 := by
    have h2 : 0 < 1 - u := sub_pos.mpr hu1
    have h3 : 0 < 1 + u := by linarith
    positivity
  rw [diffRightCondCV_apply, diffRightThreshold_apply, Real.sqrt_lt_sqrt_iff hpos2]
  have hdiff : 3 * u * (1 + u - u ^ 2) / (2 * (1 - u) * (1 + u) ^ 2) -
      2 * (1 + u ^ 2) / (5 * (1 - u ^ 2)) =
      -(rightBoundaryPoly u / (10 * (1 - u) * (1 + u) ^ 2)) := by
    have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu1).ne'
    have h1pu : 1 + u ≠ 0 := by linarith
    have h1u2 : 1 - u ^ 2 ≠ 0 := by nlinarith
    rw [rightBoundaryPoly_apply]
    field_simp
    ring
  constructor
  · intro h
    have hsub : 0 < -(rightBoundaryPoly u / (10 * (1 - u) * (1 + u) ^ 2)) := by linarith
    have hneg : rightBoundaryPoly u / (10 * (1 - u) * (1 + u) ^ 2) < 0 := by linarith
    rw [div_lt_iff₀ hden, zero_mul] at hneg
    exact hneg
  · intro h
    have hneg : rightBoundaryPoly u / (10 * (1 - u) * (1 + u) ^ 2) < 0 :=
      div_neg_of_neg_of_pos h hden
    linarith

theorem diffLeftThreshold_lt_diffLeftCondCV_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    diffLeftThreshold u < diffLeftCondCV u ↔ 0 < leftBoundaryPoly u := by
  rw [diffLeftThreshold_eq_right, diffLeftCondCV_eq_right, leftBoundaryPoly_eq]
  exact diffRightThreshold_lt_diffRightCondCV_iff ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩

theorem diffLeftCondCV_lt_diffLeftThreshold_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    diffLeftCondCV u < diffLeftThreshold u ↔ leftBoundaryPoly u < 0 := by
  rw [diffLeftCondCV_eq_right, diffLeftThreshold_eq_right, leftBoundaryPoly_eq]
  exact diffRightCondCV_lt_diffRightThreshold_iff ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩

/-! ## 2. Critical Roots and Sign Characterization -/

private lemma continuous_rightBoundaryPoly : Continuous rightBoundaryPoly := by
  rw [rightBoundaryPoly_def]
  fun_prop

private lemma hasDerivAt_rightBoundaryPoly (u : ℝ) :
    HasDerivAt rightBoundaryPoly (-11 - 22 * u + 57 * u ^ 2) u := by
  have h1 := (hasDerivAt_const u (4 : ℝ)).sub ((hasDerivAt_id u).const_mul 11)
  have h2 := (hasDerivAt_pow 2 u).const_mul 11
  have h3 := (hasDerivAt_pow 3 u).const_mul 19
  refine (((h1.sub h2).add h3).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_))
    |>.congr_deriv ?_
  · simp only [Pi.add_apply, Pi.sub_apply, id_eq, rightBoundaryPoly_apply]
  · norm_num; ring

private lemma rightBoundaryPoly_strictAntiOn :
    StrictAntiOn rightBoundaryPoly (Set.Icc 0 (67 / 100)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    continuous_rightBoundaryPoly.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_rightBoundaryPoly x).deriv]
  have hfac : -11 - 22 * x + 57 * x ^ 2 =
      (x - 67 / 100) * (57 * x + 1619 / 100) - 1527 / 10000 := by ring
  rw [hfac]
  have h1 : x - 67 / 100 < 0 := sub_neg.mpr hx.2
  have h2 : 0 < 57 * x + 1619 / 100 := by linarith [hx.1]
  nlinarith

private lemma rightBoundaryPoly_strictMonoOn :
    StrictMonoOn rightBoundaryPoly (Set.Icc (68 / 100) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    continuous_rightBoundaryPoly.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_rightBoundaryPoly x).deriv]
  have hfac : -11 - 22 * x + 57 * x ^ 2 =
      (x - 68 / 100) * (57 * x + 1676 / 100) + 3968 / 10000 := by ring
  rw [hfac]
  have h1 : 0 < x - 68 / 100 := sub_pos.mpr hx.1
  have h2 : 0 < 57 * x + 1676 / 100 := by linarith [hx.1]
  nlinarith

private lemma rightBoundaryPoly_neg_mid {u : ℝ} (hu1 : 67 / 100 ≤ u) (hu2 : u ≤ 68 / 100) :
    rightBoundaryPoly u < 0 := by
  rw [rightBoundaryPoly_apply]
  have hu0 : 0 ≤ u := by linarith
  have h1 : u ^ 2 ≥ (67 / 100 : ℝ) ^ 2 := by nlinarith
  have h2 : u ^ 3 ≤ (68 / 100 : ℝ) ^ 3 := by
    have hsq : u ^ 2 ≤ (68 / 100 : ℝ) ^ 2 := by nlinarith
    nlinarith
  linarith

/-- Existence of the lower root of `rightBoundaryPoly` in `[0, 67 / 100]`. -/
theorem exists_rightCrit₁ :
    ∃ r ∈ Set.Icc (0 : ℝ) (67 / 100), rightBoundaryPoly r = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (rightBoundaryPoly (67 / 100)) (rightBoundaryPoly 0) := by
    simp only [rightBoundaryPoly_apply]
    constructor <;> norm_num
  exact intermediate_value_Icc' (by norm_num) continuous_rightBoundaryPoly.continuousOn h0

/-- Existence of the upper root of `rightBoundaryPoly` in `[68 / 100, 1]`. -/
theorem exists_rightCrit₂ :
    ∃ r ∈ Set.Icc (68 / 100 : ℝ) 1, rightBoundaryPoly r = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (rightBoundaryPoly (68 / 100)) (rightBoundaryPoly 1) := by
    simp only [rightBoundaryPoly_apply]
    constructor <;> norm_num
  exact intermediate_value_Icc (by norm_num) continuous_rightBoundaryPoly.continuousOn h0

/-- Lower critical point `r₁ ≈ 0.318051` of `rightBoundaryPoly u = 0` in `(0, 1)`. -/
def rightCrit₁ : ℝ :=
  Classical.choose exists_rightCrit₁

theorem rightCrit₁_def : rightCrit₁ = Classical.choose exists_rightCrit₁ := by
  rw [rightCrit₁]

/-- Upper critical point `r₂ ≈ 0.954428` of `rightBoundaryPoly u = 0` in `(0, 1)`. -/
def rightCrit₂ : ℝ :=
  Classical.choose exists_rightCrit₂

theorem rightCrit₂_def : rightCrit₂ = Classical.choose exists_rightCrit₂ := by
  rw [rightCrit₂]

/-- Lower critical point `l₁ = 1 - r₂ ≈ 0.0455723` of `leftBoundaryPoly u = 0` in `(0, 1)`. -/
def leftCrit₁ : ℝ :=
  1 - rightCrit₂

theorem leftCrit₁_def : leftCrit₁ = 1 - rightCrit₂ := by
  rw [leftCrit₁]

/-- Upper critical point `l₂ = 1 - r₁ ≈ 0.681949` of `leftBoundaryPoly u = 0` in `(0, 1)`. -/
def leftCrit₂ : ℝ :=
  1 - rightCrit₁

theorem leftCrit₂_def : leftCrit₂ = 1 - rightCrit₁ := by
  rw [leftCrit₂]

theorem rightBoundaryPoly_rightCrit₁ : rightBoundaryPoly rightCrit₁ = 0 := by
  rw [rightCrit₁_def]
  exact (Classical.choose_spec exists_rightCrit₁).2

theorem rightBoundaryPoly_rightCrit₂ : rightBoundaryPoly rightCrit₂ = 0 := by
  rw [rightCrit₂_def]
  exact (Classical.choose_spec exists_rightCrit₂).2

theorem rightCrit₁_mem_Ioo : rightCrit₁ ∈ Set.Ioo 0 (67 / 100) := by
  have hmem : rightCrit₁ ∈ Set.Icc (0 : ℝ) (67 / 100) := by
    rw [rightCrit₁_def]
    exact (Classical.choose_spec exists_rightCrit₁).1
  have hval := rightBoundaryPoly_rightCrit₁
  refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
  · rintro heq
    rw [← heq, rightBoundaryPoly_apply] at hval
    norm_num at hval
  · rintro heq
    rw [heq, rightBoundaryPoly_apply] at hval
    norm_num at hval

theorem rightCrit₂_mem_Ioo : rightCrit₂ ∈ Set.Ioo (68 / 100) 1 := by
  have hmem : rightCrit₂ ∈ Set.Icc (68 / 100 : ℝ) 1 := by
    rw [rightCrit₂_def]
    exact (Classical.choose_spec exists_rightCrit₂).1
  have hval := rightBoundaryPoly_rightCrit₂
  refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
  · rintro heq
    rw [← heq, rightBoundaryPoly_apply] at hval
    norm_num at hval
  · rintro heq
    rw [heq, rightBoundaryPoly_apply] at hval
    norm_num at hval

theorem leftBoundaryPoly_leftCrit₁ : leftBoundaryPoly leftCrit₁ = 0 := by
  rw [leftCrit₁_def, leftBoundaryPoly_eq, sub_sub_cancel, rightBoundaryPoly_rightCrit₂]

theorem leftBoundaryPoly_leftCrit₂ : leftBoundaryPoly leftCrit₂ = 0 := by
  rw [leftCrit₂_def, leftBoundaryPoly_eq, sub_sub_cancel, rightBoundaryPoly_rightCrit₁]

theorem rightCrit₁_lt_rightCrit₂ : rightCrit₁ < rightCrit₂ := by
  have h1 := rightCrit₁_mem_Ioo
  have h2 := rightCrit₂_mem_Ioo
  linarith [h1.2, h2.1]

theorem rightBoundaryPoly_pos_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    0 < rightBoundaryPoly u ↔ u ∈ Set.Ioo 0 rightCrit₁ ∪ Set.Ioo rightCrit₂ 1 := by
  have h1 := rightCrit₁_mem_Ioo
  have h2 := rightCrit₂_mem_Ioo
  have hr1_icc : rightCrit₁ ∈ Set.Icc (0 : ℝ) (67 / 100) := ⟨h1.1.le, h1.2.le⟩
  have hr2_icc : rightCrit₂ ∈ Set.Icc (68 / 100 : ℝ) 1 := ⟨h2.1.le, h2.2.le⟩
  constructor
  · intro hpos
    by_cases hlt1 : u < rightCrit₁
    · exact Or.inl ⟨hu.1, hlt1⟩
    · by_cases hgt2 : rightCrit₂ < u
      · exact Or.inr ⟨hgt2, hu.2⟩
      · exfalso
        have hge1 : rightCrit₁ ≤ u := not_lt.mp hlt1
        have hle2 : u ≤ rightCrit₂ := not_lt.mp hgt2
        by_cases hm1 : u ≤ 67 / 100
        · have hle0 : rightBoundaryPoly u ≤ rightBoundaryPoly rightCrit₁ :=
            rightBoundaryPoly_strictAntiOn.antitoneOn hr1_icc ⟨hu.1.le, hm1⟩ hge1
          rw [rightBoundaryPoly_rightCrit₁] at hle0
          linarith
        · by_cases hm2 : u ≤ 68 / 100
          · have hneg := rightBoundaryPoly_neg_mid (not_le.mp hm1).le hm2
            linarith
          · have hle0 : rightBoundaryPoly u ≤ rightBoundaryPoly rightCrit₂ :=
              rightBoundaryPoly_strictMonoOn.monotoneOn ⟨(not_le.mp hm2).le, hu.2.le⟩ hr2_icc hle2
            rw [rightBoundaryPoly_rightCrit₂] at hle0
            linarith
  · rintro (⟨h0, hlt1⟩ | ⟨hgt2, h1u⟩)
    · have hlt := rightBoundaryPoly_strictAntiOn ⟨h0.le, by linarith [h1.2]⟩ hr1_icc hlt1
      rwa [rightBoundaryPoly_rightCrit₁] at hlt
    · have hlt := rightBoundaryPoly_strictMonoOn hr2_icc ⟨by linarith [h2.1], h1u.le⟩ hgt2
      rwa [rightBoundaryPoly_rightCrit₂] at hlt

theorem rightBoundaryPoly_neg_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    rightBoundaryPoly u < 0 ↔ u ∈ Set.Ioo rightCrit₁ rightCrit₂ := by
  have h1 := rightCrit₁_mem_Ioo
  have h2 := rightCrit₂_mem_Ioo
  have hr1_icc : rightCrit₁ ∈ Set.Icc (0 : ℝ) (67 / 100) := ⟨h1.1.le, h1.2.le⟩
  have hr2_icc : rightCrit₂ ∈ Set.Icc (68 / 100 : ℝ) 1 := ⟨h2.1.le, h2.2.le⟩
  constructor
  · intro hneg
    by_contra hnot
    rw [Set.mem_Ioo, not_and_or] at hnot
    rcases hnot with hle1 | hge2
    · have hle : u ≤ rightCrit₁ := not_lt.mp hle1
      have hge0 : rightBoundaryPoly rightCrit₁ ≤ rightBoundaryPoly u :=
        rightBoundaryPoly_strictAntiOn.antitoneOn ⟨hu.1.le, by linarith [h1.2]⟩ hr1_icc hle
      rw [rightBoundaryPoly_rightCrit₁] at hge0
      linarith
    · have hge : rightCrit₂ ≤ u := not_lt.mp hge2
      have hge0 : rightBoundaryPoly rightCrit₂ ≤ rightBoundaryPoly u :=
        rightBoundaryPoly_strictMonoOn.monotoneOn hr2_icc ⟨by linarith [h2.1], hu.2.le⟩ hge
      rw [rightBoundaryPoly_rightCrit₂] at hge0
      linarith
  · rintro ⟨hgt1, hlt2⟩
    by_cases hm1 : u ≤ 67 / 100
    · have hlt := rightBoundaryPoly_strictAntiOn hr1_icc ⟨hu.1.le, hm1⟩ hgt1
      rwa [rightBoundaryPoly_rightCrit₁] at hlt
    · by_cases hm2 : u ≤ 68 / 100
      · exact rightBoundaryPoly_neg_mid (not_le.mp hm1).le hm2
      · have hlt := rightBoundaryPoly_strictMonoOn ⟨(not_le.mp hm2).le, hu.2.le⟩ hr2_icc hlt2
        rwa [rightBoundaryPoly_rightCrit₂] at hlt

theorem rightBoundaryPoly_eq_zero_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    rightBoundaryPoly u = 0 ↔ u = rightCrit₁ ∨ u = rightCrit₂ := by
  constructor
  · intro hzero
    by_contra hne
    push Not at hne
    rcases lt_trichotomy u rightCrit₁ with hlt1 | rfl | hgt1
    · have := (rightBoundaryPoly_pos_iff hu).mpr (Or.inl ⟨hu.1, hlt1⟩); linarith
    · exact hne.1 rfl
    · rcases lt_trichotomy u rightCrit₂ with hlt2 | rfl | hgt2
      · have := (rightBoundaryPoly_neg_iff hu).mpr ⟨hgt1, hlt2⟩; linarith
      · exact hne.2 rfl
      · have := (rightBoundaryPoly_pos_iff hu).mpr (Or.inr ⟨hgt2, hu.2⟩); linarith
  · rintro (rfl | rfl)
    · exact rightBoundaryPoly_rightCrit₁
    · exact rightBoundaryPoly_rightCrit₂

theorem leftBoundaryPoly_pos_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    0 < leftBoundaryPoly u ↔ u ∈ Set.Ioo 0 leftCrit₁ ∪ Set.Ioo leftCrit₂ 1 := by
  rw [leftBoundaryPoly_eq,
    rightBoundaryPoly_pos_iff ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩,
    leftCrit₁_def, leftCrit₂_def]
  simp only [Set.mem_union, Set.mem_Ioo]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨by linarith, hu.2⟩
    · exact Or.inl ⟨hu.1, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inr ⟨by linarith, by linarith⟩
    · exact Or.inl ⟨by linarith, by linarith⟩

theorem leftBoundaryPoly_neg_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    leftBoundaryPoly u < 0 ↔ u ∈ Set.Ioo leftCrit₁ leftCrit₂ := by
  rw [leftBoundaryPoly_eq,
    rightBoundaryPoly_neg_iff ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩,
    leftCrit₁_def, leftCrit₂_def]
  simp only [Set.mem_Ioo]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem leftBoundaryPoly_eq_zero_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    leftBoundaryPoly u = 0 ↔ u = leftCrit₁ ∨ u = leftCrit₂ := by
  rw [leftBoundaryPoly_eq,
    rightBoundaryPoly_eq_zero_iff ⟨sub_pos.mpr hu.2, sub_lt_self 1 hu.1⟩,
    leftCrit₁_def, leftCrit₂_def]
  constructor <;> rintro (h | h)
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

theorem diffRightThreshold_lt_diffRightCondCV_mem_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    diffRightThreshold u < diffRightCondCV u ↔
      u ∈ Set.Ioo 0 rightCrit₁ ∪ Set.Ioo rightCrit₂ 1 :=
  (diffRightThreshold_lt_diffRightCondCV_iff hu).trans (rightBoundaryPoly_pos_iff hu)

theorem diffRightCondCV_lt_diffRightThreshold_mem_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    diffRightCondCV u < diffRightThreshold u ↔ u ∈ Set.Ioo rightCrit₁ rightCrit₂ :=
  (diffRightCondCV_lt_diffRightThreshold_iff hu).trans (rightBoundaryPoly_neg_iff hu)

theorem diffLeftThreshold_lt_diffLeftCondCV_mem_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    diffLeftThreshold u < diffLeftCondCV u ↔
      u ∈ Set.Ioo 0 leftCrit₁ ∪ Set.Ioo leftCrit₂ 1 :=
  (diffLeftThreshold_lt_diffLeftCondCV_iff hu).trans (leftBoundaryPoly_pos_iff hu)

theorem diffLeftCondCV_lt_diffLeftThreshold_mem_iff {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    diffLeftCondCV u < diffLeftThreshold u ↔ u ∈ Set.Ioo leftCrit₁ leftCrit₂ :=
  (diffLeftCondCV_lt_diffLeftThreshold_iff hu).trans (leftBoundaryPoly_neg_iff hu)

/-! ## 3. Rational Root Enclosures and Complete Critical Point Ordering -/

theorem rightCrit₁_bounds :
    (318051 / 1000000 : ℝ) < rightCrit₁ ∧ rightCrit₁ < 318052 / 1000000 := by
  have hlo : (318051 / 1000000 : ℝ) < rightCrit₁ := by
    have hpos : 0 < rightBoundaryPoly (318051 / 1000000) := by
      rw [rightBoundaryPoly_apply]; norm_num
    have hmem := (rightBoundaryPoly_pos_iff ⟨by norm_num, by norm_num⟩).mp hpos
    rcases hmem with ⟨_, hlt⟩ | ⟨hgt, _⟩
    · exact hlt
    · exfalso; linarith [rightCrit₂_mem_Ioo.1]
  have hhi : rightCrit₁ < 318052 / 1000000 := by
    have hneg : rightBoundaryPoly (318052 / 1000000) < 0 := by
      rw [rightBoundaryPoly_apply]; norm_num
    exact ((rightBoundaryPoly_neg_iff ⟨by norm_num, by norm_num⟩).mp hneg).1
  exact ⟨hlo, hhi⟩

theorem rightCrit₂_bounds :
    (954427 / 1000000 : ℝ) < rightCrit₂ ∧ rightCrit₂ < 954428 / 1000000 := by
  have hlo : (954427 / 1000000 : ℝ) < rightCrit₂ := by
    have hneg : rightBoundaryPoly (954427 / 1000000) < 0 := by
      rw [rightBoundaryPoly_apply]; norm_num
    exact ((rightBoundaryPoly_neg_iff ⟨by norm_num, by norm_num⟩).mp hneg).2
  have hhi : rightCrit₂ < 954428 / 1000000 := by
    have hpos : 0 < rightBoundaryPoly (954428 / 1000000) := by
      rw [rightBoundaryPoly_apply]; norm_num
    have hmem := (rightBoundaryPoly_pos_iff ⟨by norm_num, by norm_num⟩).mp hpos
    rcases hmem with ⟨_, hlt⟩ | ⟨hgt, _⟩
    · exfalso; linarith [rightCrit₁_mem_Ioo.2]
    · exact hgt
  exact ⟨hlo, hhi⟩

theorem rightCrit₂_lt_9544277 : rightCrit₂ < (9544277 / 10000000 : ℝ) := by
  have hpos : 0 < rightBoundaryPoly (9544277 / 10000000) := by
    rw [rightBoundaryPoly_apply]; norm_num
  have hmem := (rightBoundaryPoly_pos_iff ⟨by norm_num, by norm_num⟩).mp hpos
  rcases hmem with ⟨_, hlt⟩ | ⟨hgt, _⟩
  · exfalso; linarith [rightCrit₁_mem_Ioo.2]
  · exact hgt

theorem leftCrit₁_bounds :
    (45572 / 1000000 : ℝ) < leftCrit₁ ∧ leftCrit₁ < 45573 / 1000000 := by
  rcases rightCrit₂_bounds with ⟨hlo, hhi⟩
  rw [leftCrit₁_def]
  constructor <;> linarith

theorem leftCrit₁_gt_0455723 : (455723 / 10000000 : ℝ) < leftCrit₁ := by
  rw [leftCrit₁_def]
  linarith [rightCrit₂_lt_9544277]

theorem leftCrit₂_bounds :
    (681948 / 1000000 : ℝ) < leftCrit₂ ∧ leftCrit₂ < 681949 / 1000000 := by
  rcases rightCrit₁_bounds with ⟨hlo, hhi⟩
  rw [leftCrit₂_def]
  constructor <;> linarith

/-- Complete strict ordering of all six critical points in `(0, 1)`. -/
theorem crit_ordering :
    0 < leftCrit₁ ∧ leftCrit₁ < diffUncondCritMinus ∧
      diffUncondCritMinus < rightCrit₁ ∧ rightCrit₁ < leftCrit₂ ∧
      leftCrit₂ < diffUncondCritPlus ∧ diffUncondCritPlus < rightCrit₂ ∧
      rightCrit₂ < 1 := by
  rcases leftCrit₁_bounds with ⟨hl1a, hl1b⟩
  rcases diffUncondCritMinus_bounds with ⟨hma, hmb⟩
  rcases rightCrit₁_bounds with ⟨hr1a, hr1b⟩
  rcases leftCrit₂_bounds with ⟨hl2a, hl2b⟩
  rcases diffUncondCritPlus_bounds with ⟨hpa, hpb⟩
  rcases rightCrit₂_bounds with ⟨hr2a, hr2b⟩
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith⟩

end Papers.arxiv_2502_09127

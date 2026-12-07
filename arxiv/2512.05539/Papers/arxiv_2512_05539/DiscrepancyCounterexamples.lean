module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swantje Mahncke, Malte Ott, Lars C.
   Reining, Thomas S. A. Wallis, "Ideal Observer for Segmentation of Dead Leaves Images",
   arXiv:2512.05539 (v3), https://arxiv.org/abs/2512.05539. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_05539.LeafProbability
public import Papers.arxiv_2512_05539.PosteriorIdealObserver

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Concrete Counterexamples for Source Discrepancies (`arXiv:2512.05539v3` & v1 History)

Formal Lean 4 counterexamples constructed on the canonical planar and dead leaves carriers of
Mahncke, Ott, Reining, and Wallis, *"Ideal Observer for Segmentation of Dead Leaves Images"*
(`arXiv:2512.05539v3`), demonstrating each source discrepancy documented in `## Formalization Notes`
in `README.md` under standard Lean axioms.

## Counterexamples formalized

1. `discrepancy1_nonEmptyPos_universal_counterexample` (v1-only; already fixed to `∃ x ∈ a` in
   v3 `prior.tex`, `lem:area of possible positions`): universal quantifier
   `{p | ∀ x ∈ a, dist p x ≤ r}` vs. existential `nonEmptyPos a r = {p | ∃ x ∈ a, dist p x ≤ r}`.
2. `discrepancy2a_antideriv_factor_two_counterexample` (`prop:constructive computation`,
   `prior.tex`): factor `2 / ‖x_i - x_j‖` vs. `1 / ‖x_i - x_j‖` in `b(r; x_{ij±})`.
3. `discrepancy2b_left_endpoint_indicator_counterexample` (`alg:prior`, `prior.tex`):
   left-endpoint evaluation `δ_{v, r_l}` vs. interior midpoint `δ_{v, r_{l+1/2}}`.
4. `discrepancy2c_omitted_wrap_term_counterexample` (`prop:constructive computation`, `alg:prior`,
   `prior.tex`): omission of the full-circle wrap term `2π m_l log(r_{l+1} / r_l)`.
5. `discrepancy3a_unclamped_first_critical_radius_counterexample` (`cor:area before first cr`,
   `prior.tex`): unclamped upper limit `r_i^* > r_max` vs. `min(r_i^*, r_max)`.
6. `discrepancy3b_half_open_and_collinear_heron_counterexample` (`lem:constant number of subcurves`,
   `prior.tex`): boundary jump at `r = r_l` on `[r_l, r_{l+1})` and vanishing Heron denominator for
   three collinear pixels.
7. `discrepancy4_shifted_remaining_pixels_counterexample` (`posterior.tex:32-33`): shifted index
   `a_{∖ i}` yielding `∅` and zero denominator at `i = n` vs. `a_{∖ i-1}` (`remainingPixels`).
8. `discrepancy5_zero_init_map_counterexample` (Algorithm 3, `ideal_observer.tex:55, 60`):
   `MAP ← 0` initialization failing when all log-posterior scores are strictly negative.
9. `ex1_criticalRadiusSet_card_eq_seven` and `discrepancy6_ex1_prior_numerical_counterexample`
   (`ex1: prior subset`, Example 5 / Example 1.e in `prior.tex`): exact critical-radius count `7`
   (not `8`, still present in v3), plus historical v1-only check for unscaled singleton integral
   `2π log 2` vs. v1 `π log 2` (fixed to `4.355` and `7.438e-4` in v3).
10. `discrepancy7a_lemma4_part1_cospherical_counterexample`,
    `discrepancy7b_lemma4_part2_cospherical_counterexample`, and
    `discrepancy7c_pitkow_cospherical_counterexample` (`prior.tex:670-680, 735-748`): failure of
    both clauses of Lemma 4 and Pitkow's four-set reconstruction `\bar{δ}_r` when a third pixel
    is cospherical (`dist p z = r`), even when `dist x y < 2 * r`.
-/

public section

namespace Papers.arxiv_2512_05539

open MeasureTheory ProbabilityTheory Set
open scoped EuclideanGeometry Real RealInnerProductSpace

private lemma planarPoint_dist_sq (a₁ b₁ a₂ b₂ : ℝ) :
    dist (EuclideanGeometry.planarPoint a₁ b₁) (EuclideanGeometry.planarPoint a₂ b₂) ^ 2 =
      (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 := by
  rw [EuclideanGeometry.dist_sq_eq]
  simp

private lemma planarPoint_ne_of_fst_ne {a₁ b₁ a₂ b₂ : ℝ} (h : a₁ ≠ a₂) :
    EuclideanGeometry.planarPoint a₁ b₁ ≠ EuclideanGeometry.planarPoint a₂ b₂ := by
  intro heq
  have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) heq
  simp only [EuclideanGeometry.planarPoint_apply_zero] at h0
  exact h h0

/-! ### Discrepancy 1: Universal vs. existential quantifier in v1 (fixed in v3) -/

section Discrepancy1

/-- Historical v1-only counterexample (initial v1 preprint, already corrected to `∃ x ∈ a` in
`arXiv:2512.05539v3`): for `a = {(0, 0), (2, 0)}` and `r = 1`, the pixel center `p = (0, 0)`
covers `(0, 0)` and belongs to `nonEmptyPos a 1`, whereas `{p | ∀ x ∈ a, dist p x ≤ 1}` excludes
`(0, 0)` because `dist (0, 0) (2, 0) = 2 > 1`. -/
theorem discrepancy1_nonEmptyPos_universal_counterexample :
    let x₀ := EuclideanGeometry.planarPoint 0 0
    let x₁ := EuclideanGeometry.planarPoint 2 0
    let a : Finset (EuclideanSpace ℝ (Fin 2)) := {x₀, x₁}
    x₀ ∈ nonEmptyPos a 1 ∧
      x₀ ∉ {p : EuclideanSpace ℝ (Fin 2) | ∀ x ∈ a, dist p x ≤ (1 : ℝ)} ∧
      nonEmptyPos a 1 ≠ {p : EuclideanSpace ℝ (Fin 2) | ∀ x ∈ a, dist p x ≤ (1 : ℝ)} := by
  intro x₀ x₁ a
  have hmem : x₀ ∈ nonEmptyPos a 1 :=
    mem_nonEmptyPos_iff.mpr ⟨x₀, Finset.mem_insert_self x₀ {x₁}, by simp⟩
  have hd : dist x₀ x₁ = 2 := (sq_eq_sq₀ dist_nonneg (by norm_num)).mp <| by
    rw [planarPoint_dist_sq]; norm_num
  have hnot : x₀ ∉ {p : EuclideanSpace ℝ (Fin 2) | ∀ x ∈ a, dist p x ≤ (1 : ℝ)} := by
    simp only [mem_ofPred_eq, not_forall, not_le]
    exact ⟨x₁, Finset.mem_insert_of_mem (Finset.mem_singleton_self x₁), by linarith⟩
  refine ⟨hmem, hnot, fun heq ↦ hnot (heq ▸ hmem)⟩

end Discrepancy1

/-! ### Discrepancy 2: Antiderivative factor, midpoint indicators, and wrap term (`prior.tex`) -/

section Discrepancy2

/-- Source expression for `b(r; x_{ij±})` (`prior.tex:925`) with the erroneous factor
`2 / dist x y` in place of `1 / dist x y`. -/
noncomputable def sourceLeafAntiderivWithFactorTwo (x y : EuclideanSpace ℝ (Fin 2))
    (isPos : Bool) (r : ℝ) : ℝ :=
  paperAngle x y * Real.log r -
    (if isPos then (1 : ℝ) else -1) *
      ((1 / 2) * Real.multipleClausen [2] (2 * halfChordAngle x y r + Real.pi) +
        halfChordAngle x y r * Real.log (dist x y / r)) -
    (dist x y / (4 * r ^ 2)) * ⟪x, EuclideanGeometry.unitDir (paperAngle x y - Real.pi / 2)⟫ +
    (if isPos then (1 : ℝ) else -1) *
      (((2 : ℝ) * ⟪x, EuclideanGeometry.unitDir (paperAngle x y)⟫ / dist x y) *
        (halfChordAngle x y r - (1 / 2) * Real.sin (2 * halfChordAngle x y r)))

/-- Counterexample to the factor `2 / ‖x_i - x_j‖` in `prior.tex:906, 925, 1126, 1136`:
for `x₀ = (1, 0)`, `x₁ = (2, 0)`, `isPos = true`, `r_l = 1 / √2`, and `r_r = 1`, the source
antiderivative increment exceeds the true integral by `π / 12 + 1 / 2 - √3 / 4 > 0`. -/
theorem discrepancy2a_antideriv_factor_two_counterexample :
    let x₀ := EuclideanGeometry.planarPoint 1 0
    let x₁ := EuclideanGeometry.planarPoint 2 0
    let r_l : ℝ := 1 / Real.sqrt 2
    let r_r : ℝ := 1
    0 < r_l ∧ r_l ≤ r_r ∧ dist x₀ x₁ ≤ 2 * r_l ∧
      (sourceLeafAntiderivWithFactorTwo x₀ x₁ true r_r -
        sourceLeafAntiderivWithFactorTwo x₀ x₁ true r_l) -
        (∫ r in r_l..r_r, (2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x₀ x₁ true r) =
      Real.pi / 12 + 1 / 2 - Real.sqrt 3 / 4 ∧
      (sourceLeafAntiderivWithFactorTwo x₀ x₁ true r_r -
        sourceLeafAntiderivWithFactorTwo x₀ x₁ true r_l) ≠
        ∫ r in r_l..r_r, (2 * r ^ (-3 : ℤ)) * arcAreaAntideriv x₀ x₁ true r := by
  intro x₀ x₁ r_l r_r
  have hne : x₀ ≠ x₁ := planarPoint_ne_of_fst_ne (by norm_num)
  have hd : dist x₀ x₁ = 1 := (sq_eq_sq₀ dist_nonneg zero_le_one).mp <| by
    rw [planarPoint_dist_sq]; norm_num
  have hrl_pos : 0 < r_l := by dsimp [r_l]; positivity
  have hrl_le : r_l ≤ r_r := by
    dsimp [r_l, r_r]
    rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.one_le_sqrt.mpr (by norm_num)
  have hdl : dist x₀ x₁ ≤ 2 * r_l := by
    rw [hd]; dsimp [r_l]
    have hsq : (1 : ℝ) ^ 2 ≤ (2 * (1 / Real.sqrt 2)) ^ 2 := by
      have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (1 : ℝ) ^ 2 = 1 := by norm_num
        _ ≤ 2 := by norm_num
        _ = (2 * (1 / Real.sqrt 2)) ^ 2 := by field_simp; linarith
    nlinarith [Real.sqrt_nonneg 2]
  have hα : paperAngle x₀ x₁ = 0 := by
    rw [paperAngle_def, Real.arctan2_eq_zero_iff]
    simp [x₀, x₁]
  have hip : ⟪x₀, EuclideanGeometry.unitDir (paperAngle x₀ x₁)⟫ = 1 := by
    rw [hα, EuclideanGeometry.unitDir_zero, PiLp.inner_apply]
    simp [x₀]
  have hβ_r : halfChordAngle x₀ x₁ r_r = Real.pi / 3 := by
    rw [halfChordAngle_def, hd]
    dsimp [r_r]
    have hhalf : (1 : ℝ) / (2 * 1) = Real.cos (Real.pi / 3) := by
      rw [Real.cos_pi_div_three]; norm_num
    rw [hhalf, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hβ_l : halfChordAngle x₀ x₁ r_l = Real.pi / 4 := by
    rw [halfChordAngle_def, hd]
    dsimp [r_l]
    have harg : (1 : ℝ) / (2 * (1 / Real.sqrt 2)) = Real.cos (Real.pi / 4) := by
      rw [Real.cos_pi_div_four]
      have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp
    rw [harg, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hdiff :
      (sourceLeafAntiderivWithFactorTwo x₀ x₁ true r_r -
        sourceLeafAntiderivWithFactorTwo x₀ x₁ true r_l) -
        (leafAntideriv x₀ x₁ true r_r - leafAntideriv x₀ x₁ true r_l) =
      Real.pi / 12 + 1 / 2 - Real.sqrt 3 / 4 := by
    rw [sourceLeafAntiderivWithFactorTwo, sourceLeafAntiderivWithFactorTwo,
      leafAntideriv_def, leafAntideriv_def, ite_eq_left rfl, hd, hip, hβ_r, hβ_l]
    have hs1 : Real.sin (2 * (Real.pi / 3)) = Real.sqrt 3 / 2 := by
      rw [show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_three]
    have hs2 : Real.sin (2 * (Real.pi / 4)) = 1 := by
      rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    rw [hs1, hs2]
    ring
  have hpos_diff : 0 < Real.pi / 12 + 1 / 2 - Real.sqrt 3 / 4 := by
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hsq3 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  rw [integral_two_zpow_neg_three_mul_arcAreaAntideriv_eq_sub hne true hrl_pos hrl_le hdl]
  refine ⟨hrl_pos, hrl_le, hdl, hdiff, fun heq ↦ ?_⟩
  rw [heq, sub_self] at hdiff
  linarith

/-- Counterexample to left-endpoint indicator evaluation in Algorithm 2 (`prior.tex:1226`):
for `a = {(0, 0), (2, 0), (1, -1)}` and `v = {(0, 0), (1, -1)}`, the indicator
`relevantCircleInterBool a v r (0, 0) (1, -1) true` equals `1` at the left endpoint `r_l = 1`
(where `x_{02+} = (1, 0)` lies on `sphere (2, 0) 1`), whereas on `(1, 5 / 4)` (including the
midpoint `r_m = 9 / 8`) it equals `0`. -/
theorem discrepancy2b_left_endpoint_indicator_counterexample :
    let x₀ := EuclideanGeometry.planarPoint 0 0
    let x₁ := EuclideanGeometry.planarPoint 2 0
    let x₂ := EuclideanGeometry.planarPoint 1 (-1)
    let a : Finset (EuclideanSpace ℝ (Fin 2)) := {x₀, x₁, x₂}
    let v : Finset (EuclideanSpace ℝ (Fin 2)) := {x₀, x₂}
    relevantCircleInterBool a v 1 x₀ x₂ true = 1 ∧
      relevantCircleInterBool a v ((1 + 5 / 4) / 2) x₀ x₂ true = 0 := by
  intro x₀ x₁ x₂ a v
  have hx₀a : x₀ ∈ a := by simp [a]
  have hx₂a : x₂ ∈ a := by simp [a]
  have hne02 : x₀ ≠ x₂ := planarPoint_ne_of_fst_ne (by norm_num)
  have hd02 : dist x₀ x₂ = Real.sqrt 2 := (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 2)).mp <| by
    rw [planarPoint_dist_sq, Real.sq_sqrt (by norm_num)]; norm_num
  have hα : paperAngle x₀ x₂ = -(Real.pi / 4) := by
    rw [paperAngle_eq_sign_arccos (Or.inr (by simp [x₀, x₂])), paperAngleSign_def, hd02]
    have hnum : (x₂ 0 - x₀ 0) / Real.sqrt 2 = Real.cos (Real.pi / 4) := by
      rw [Real.cos_pi_div_four]
      simp only [x₀, x₂, EuclideanGeometry.planarPoint_apply_zero, sub_zero]
      have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      field_simp; linarith
    rw [hnum, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    simp only [x₀, x₂, EuclideanGeometry.planarPoint_apply_zero,
      EuclideanGeometry.planarPoint_apply_one, sub_zero]
    have hs1 : Real.sign (-1 : ℝ) = -1 := Real.sign_of_neg (by norm_num)
    rw [hs1]
    ring
  have hcos_α : Real.cos (paperAngle x₀ x₂) = Real.sqrt 2 / 2 := by
    rw [hα, Real.cos_neg, Real.cos_pi_div_four]
  have hsin_α : Real.sin (paperAngle x₀ x₂) = -(Real.sqrt 2 / 2) := by
    rw [hα, Real.sin_neg, Real.sin_pi_div_four]
  have hpt_at_1 : circleInterPointSigned x₀ x₂ 1 true = EuclideanGeometry.planarPoint 1 0 := by
    rw [circleInterPointSigned_def, ite_eq_left rfl, circleInterPointPos_def,
      circleInterAnglePos_def, arcPoint_def, EuclideanGeometry.unitDir_def]
    have hcos_β : Real.cos (halfChordAngle x₀ x₂ 1) = Real.sqrt 2 / 2 := by
      rw [halfChordAngle_def, hd02, Real.cos_arccos (by linarith [Real.sqrt_nonneg 2])
        (by rw [div_le_one (by positivity)]; exact ((Real.sqrt_lt' (by norm_num)).mpr
          (by norm_num)).le)]
      ring
    have hsin_β : Real.sin (halfChordAngle x₀ x₂ 1) = Real.sqrt 2 / 2 := by
      rw [halfChordAngle_def, hd02, Real.sin_arccos]
      have hsub : 1 - (Real.sqrt 2 / (2 * 1)) ^ 2 = (Real.sqrt 2 / 2) ^ 2 := by
        have : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); linarith
      rw [hsub, Real.sqrt_sq (by positivity)]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ext i; fin_cases i
    · simp only [x₀, Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanGeometry.planarPoint_apply_zero, Real.cos_add, hcos_α, hsin_α, hcos_β, hsin_β]
      linarith
    · simp only [x₀, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanGeometry.planarPoint_apply_one, Real.sin_add, hcos_α, hsin_α, hcos_β, hsin_β]
      linarith
  have hrel1 : IsRelevantPoint a v 1 (circleInterPointSigned x₀ x₂ 1 true) := by
    rw [hpt_at_1, isRelevantPoint_iff]
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [v, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (sq_le_sq₀ dist_nonneg zero_le_one).mp <| by rw [planarPoint_dist_sq]; norm_num
      · exact (sq_le_sq₀ dist_nonneg zero_le_one).mp <| by rw [planarPoint_dist_sq]; norm_num
    · have hxeq : x = x₁ := by
        simp only [a, v, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx.1 with rfl | rfl | rfl
        · exact False.elim (hx.2 (Or.inl rfl))
        · rfl
        · exact False.elim (hx.2 (Or.inr rfl))
      rw [hxeq]
      exact (sq_le_sq₀ zero_le_one dist_nonneg).mp <| by rw [planarPoint_dist_sq]; norm_num
  have hleft_eq : relevantCircleInterBool a v 1 x₀ x₂ true = 1 := by
    rw [relevantCircleInterBool_def, ite_eq_left]
    refine ⟨hx₀a, hx₂a, hne02, zero_lt_one, ?_, hrel1⟩
    rw [hd02]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hmid : (1 + (5 : ℝ) / 4) / 2 = 9 / 8 := by norm_num
  have hpt_at_mid : circleInterPointSigned x₀ x₂ (9 / 8) true =
      EuclideanGeometry.planarPoint ((1 + 7 * Real.sqrt 2 / 8) / 2)
        ((-1 + 7 * Real.sqrt 2 / 8) / 2) := by
    rw [circleInterPointSigned_def, ite_eq_left rfl, circleInterPointPos_def,
      circleInterAnglePos_def, arcPoint_def, EuclideanGeometry.unitDir_def]
    have hcos_β : Real.cos (halfChordAngle x₀ x₂ (9 / 8)) = 4 * Real.sqrt 2 / 9 := by
      rw [halfChordAngle_def, hd02, Real.cos_arccos
        (by linarith [div_nonneg (Real.sqrt_nonneg 2) (by norm_num : (0 : ℝ) ≤ 2 * (9 / 8))])
        (by rw [div_le_one (by positivity)]
            nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])]
      ring
    have hsin_β : Real.sin (halfChordAngle x₀ x₂ (9 / 8)) = 7 / 9 := by
      rw [halfChordAngle_def, hd02, Real.sin_arccos]
      have harg : 1 - (Real.sqrt 2 / (2 * (9 / 8))) ^ 2 = (7 / 9) ^ 2 := by
        have h1 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        field_simp; rw [h1]; norm_num
      rw [harg, Real.sqrt_sq (by norm_num)]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    ext i; fin_cases i
    · simp only [x₀, Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanGeometry.planarPoint_apply_zero, Real.cos_add, hcos_α, hsin_α, hcos_β, hsin_β]
      nlinarith
    · simp only [x₀, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        EuclideanGeometry.planarPoint_apply_one, Real.sin_add, hcos_α, hsin_α, hcos_β, hsin_β]
      nlinarith
  have hnot_rel_mid :
      ¬ IsRelevantPoint a v (9 / 8) (circleInterPointSigned x₀ x₂ (9 / 8) true) := by
    rw [isRelevantPoint_iff, not_and_or]
    right
    push Not
    have hx1_sdiff : x₁ ∈ a \ v := by
      simp only [Finset.mem_sdiff, a, v, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨Or.inr (Or.inl trivial), not_or.mpr
        ⟨planarPoint_ne_of_fst_ne (by norm_num), planarPoint_ne_of_fst_ne (by norm_num)⟩⟩
    refine ⟨x₁, hx1_sdiff, ?_⟩
    rw [hpt_at_mid]
    refine (sq_lt_sq₀ dist_nonneg (by norm_num)).mp ?_
    rw [planarPoint_dist_sq]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hmid_eq : relevantCircleInterBool a v ((1 + 5 / 4) / 2) x₀ x₂ true = 0 := by
    rw [hmid, relevantCircleInterBool_def, ite_eq_right]
    exact fun h ↦ hnot_rel_mid h.2.2.2.2.2
  exact ⟨hleft_eq, hmid_eq⟩

/-- Counterexample to discarding the full-circle wrap term via `mod 2π log(r_{l+1} / r_l)` in
Algorithm 2 (`prior.tex:1231`): on a singleton `a = {(0, 0)}`, `v = {(0, 0)}` with
`[r_min, r_max] = [1, 2]`, the antiderivative sum is `0` while the true interval integral is
`2π log (r_r / r_l) > 0`. -/
theorem discrepancy2c_omitted_wrap_term_counterexample :
    let x₀ := EuclideanGeometry.planarPoint 0 0
    let a : Finset (EuclideanSpace ℝ (Fin 2)) := {x₀}
    let l : Fin ((sortedCriticalRadii a 1 2).length - 1) :=
      ⟨0, by have := sortedCriticalRadii_length_ge_two a (by norm_num : (1 : ℝ) < 2); omega⟩
    let r_l := critRadLeft a 1 2 (by norm_num : (1 : ℝ) < 2) l
    let r_r := critRadRight a 1 2 (by norm_num : (1 : ℝ) < 2) l
    let r_m := (r_l + r_r) / 2
    (∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
      relevantCircleInterBool a a r_m x y isPos * boundaryOrientSign a x y isPos *
        (leafAntideriv x y isPos r_r - leafAntideriv x y isPos r_l)) = 0 ∧
    (∫ r in r_l..r_r, (2 * r ^ (-3 : ℤ)) * MeasureTheory.volume.real (possiblePos a a r)) =
      2 * Real.pi * Real.log (r_r / r_l) ∧
    (∫ r in r_l..r_r, (2 * r ^ (-3 : ℤ)) * MeasureTheory.volume.real (possiblePos a a r)) ≠ 0 := by
  intro x₀ a l r_l r_r r_m
  have hl : l.1 + 1 < (sortedCriticalRadii a 1 2).length := by
    have h2 := sortedCriticalRadii_length_ge_two a (by norm_num : (1 : ℝ) < 2); omega
  obtain ⟨hadj_lt, _⟩ := disjoint_Ioo_criticalRadiusSet_of_adj hl
  have hrl_eq : r_l = (sortedCriticalRadii a 1 2)[0] := rfl
  have hrr_eq : r_r = (sortedCriticalRadii a 1 2)[1] := rfl
  have hhead : r_l = 1 := by
    rw [hrl_eq]
    exact (sortedCriticalRadii_head a (by norm_num : (1 : ℝ) ≤ 2)).2
  have hlt_lr : r_l < r_r := by
    rw [hrl_eq, hrr_eq]
    exact hadj_lt
  have hsum0 :
      (∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
        relevantCircleInterBool a a r_m x y isPos * boundaryOrientSign a x y isPos *
          (leafAntideriv x y isPos r_r - leafAntideriv x y isPos r_l)) = 0 := by
    simp [a, relevantCircleInterBool_def]
  have hwrap : possiblePosWrapCount a a r_m = 1 := by
    rw [possiblePosWrapCount_def]
    simp only [a, Finset.sum_singleton]
    have hno : ¬ (circleInterLabels a x₀ r_m).Nonempty := by
      rw [circleInterLabels_def, Finset.not_nonempty_iff_eq_empty, Finset.product_eq_empty]
      left
      ext y
      simp only [mem_activePartners_iff, a, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]
      exact fun hy0 hne _ ↦ hne hy0
    have hrel : IsRelevantPoint a a r_m (arcPoint x₀ r_m 0) := by
      rw [isRelevantPoint_iff]
      refine ⟨fun x hx ↦ ?_, fun x hx ↦ by simp [a] at hx⟩
      rw [Finset.mem_singleton.mp hx, dist_arcPoint, abs_of_pos (by dsimp [r_m]; linarith [hhead])]
    rw [dite_eq_right hno, ite_eq_left hrel]
    norm_num
  have hint := interval_integral_possiblePos_eq_antideriv_sum_add_wrap
    (Finset.singleton_nonempty x₀) (Finset.Subset.refl a)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) l
  dsimp only at hint
  change (∫ r in r_l..r_r, (2 * r ^ (-3 : ℤ)) * MeasureTheory.volume.real (possiblePos a a r)) =
    2 * Real.pi * (possiblePosWrapCount a a r_m : ℝ) * Real.log (r_r / r_l) +
      ∑ x ∈ a, ∑ y ∈ a, ∑ isPos : Bool,
        relevantCircleInterBool a a r_m x y isPos * boundaryOrientSign a x y isPos *
          (leafAntideriv x y isPos r_r - leafAntideriv x y isPos r_l) at hint
  rw [hsum0, add_zero, hwrap, Int.cast_one, mul_one] at hint
  have hgt1 : 1 < r_r / r_l := (one_lt_div (by linarith [hhead])).mpr hlt_lr
  have hpos : 0 < 2 * Real.pi * Real.log (r_r / r_l) :=
    mul_pos (mul_pos two_pos Real.pi_pos) (Real.log_pos hgt1)
  exact ⟨hsum0, hint, hint ▸ hpos.ne'⟩

end Discrepancy2

/-! ### Discrepancy 3: Unclamped first critical radius and half-open / Heron edge cases
(`prior.tex`) -/

section Discrepancy3

/-- Counterexample to Corollary 1 (`prior.tex:1150-1152`): when
`a = {(0, 0), (4, 0)}`, `r_min = 1`, and `r_max = 3 / 2`, the pairwise critical radius
`r^*_{01} = 2` exceeds `r_max`, so clamping at `r_max` gives `log (3 / 2)` instead of `log 2`. -/
theorem discrepancy3a_unclamped_first_critical_radius_counterexample :
    let env := powerLawEnvironment 6 1 (3 / 2) (by norm_num) (by norm_num) (by norm_num)
    let x₀ := EuclideanGeometry.planarPoint 0 0
    let x₁ := EuclideanGeometry.planarPoint 4 0
    let a : Finset (EuclideanSpace ℝ (Fin 2)) := {x₀, x₁}
    pairCriticalRadius x₀ x₁ = 2 ∧
      firstCriticalRadius a x₀ (3 / 2) = 3 / 2 ∧
      (MeasureTheory.volume.real env.boundSet)⁻¹ *
          ∫ r in (1 : ℝ)..(firstCriticalRadius a x₀ (3 / 2)),
            powerLawDensity 1 (3 / 2) r * MeasureTheory.volume.real (possiblePos a {x₀} r) =
        (2 * Real.pi /
          (MeasureTheory.volume.real env.boundSet * ((1 : ℝ)⁻¹ ^ 2 - (3 / 2 : ℝ)⁻¹ ^ 2))) *
          Real.log (3 / 2) ∧
      Real.log (3 / 2) ≠ Real.log 2 := by
  intro env x₀ x₁ a
  have hne : x₀ ≠ x₁ := planarPoint_ne_of_fst_ne (by norm_num)
  have hd : dist x₀ x₁ = 4 := (sq_eq_sq₀ dist_nonneg (by norm_num)).mp <| by
    rw [planarPoint_dist_sq]; norm_num
  have hpair : pairCriticalRadius x₀ x₁ = 2 := by rw [pairCriticalRadius_def, hd]; norm_num
  have hfirst : firstCriticalRadius a x₀ (3 / 2) = 3 / 2 := by
    have herase : a.erase x₀ = {x₁} := by
      ext y
      simp only [Finset.mem_erase, a, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hy0, hy⟩ ↦ hy.resolve_left hy0, fun hy1 ↦ ⟨hy1 ▸ hne.symm, Or.inr hy1⟩⟩
    rw [firstCriticalRadius_def, herase, Finset.fold_singleton, hpair]
    norm_num
  have hint := singleton_before_first_critical_radius_integral env
    (by norm_num : (0 : ℝ) < 1) (a := a) (x := x₀) (rMax := 3 / 2) (by rw [hfirst]; norm_num)
  conv_rhs at hint => rw [hfirst, div_one]
  have hlog_ne : Real.log (3 / 2) ≠ Real.log 2 :=
    (Real.log_lt_log (by norm_num) (by norm_num)).ne
  exact ⟨hpair, hfirst, hint, hlog_ne⟩

/-- Counterexample to `prior.tex:756, 761-762`:
1. On `a = {(0, 0), (2, 0)}`, `circleInterLabels a (0, 0) r` is empty at the left endpoint
   `r = 1 = pairCriticalRadius (0, 0) (2, 0)` (since `2 < 2 * 1` is false), whereas for every
   `r ∈ (1, 2)` it contains `((2, 0), true)`, refuting constancy on half-open intervals
   `[r_l, r_{l+1})`.
2. For three collinear distinct pixels `(0, 0), (1, 0), (2, 0)`, the semiperimeter `s = 2` equals
   `dist (0, 0) (2, 0)`, so the Heron circumradius denominator vanishes while no circle passes
   through all three points. -/
theorem discrepancy3b_half_open_and_collinear_heron_counterexample :
    let x₀ := EuclideanGeometry.planarPoint 0 0
    let x₁ := EuclideanGeometry.planarPoint 2 0
    let a : Finset (EuclideanSpace ℝ (Fin 2)) := {x₀, x₁}
    circleInterLabels a x₀ 1 = ∅ ∧
      (∀ r ∈ Set.Ioo (1 : ℝ) 2, (x₁, true) ∈ circleInterLabels a x₀ r) ∧
      let y₀ := EuclideanGeometry.planarPoint 0 0
      let y₁ := EuclideanGeometry.planarPoint 1 0
      let y₂ := EuclideanGeometry.planarPoint 2 0
      let s := (dist y₀ y₁ + dist y₁ y₂ + dist y₀ y₂) / 2
      s * (s - dist y₀ y₁) * (s - dist y₁ y₂) * (s - dist y₀ y₂) = 0 ∧
        tripleCriticalRadius y₀ y₁ y₂ = 0 ∧
        ∀ (p : EuclideanSpace ℝ (Fin 2)) (r : ℝ),
          ¬ (dist p y₀ = r ∧ dist p y₁ = r ∧ dist p y₂ = r) := by
  intro x₀ x₁ a
  have hne01 : x₀ ≠ x₁ := planarPoint_ne_of_fst_ne (by norm_num)
  have hd01 : dist x₀ x₁ = 2 := (sq_eq_sq₀ dist_nonneg (by norm_num)).mp <| by
    rw [planarPoint_dist_sq]; norm_num
  have hemp1 : circleInterLabels a x₀ 1 = ∅ := by
    rw [circleInterLabels_def, Finset.product_eq_empty]
    left
    ext y
    simp only [mem_activePartners_iff, a, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl) hyx
    · exact False.elim (hyx rfl)
    · linarith [hd01]
  have hmem_ioo : ∀ r ∈ Set.Ioo (1 : ℝ) 2, (x₁, true) ∈ circleInterLabels a x₀ r := by
    intro r hr
    rw [circleInterLabels_def, Finset.mem_product]
    refine ⟨mem_activePartners_iff.mpr ⟨by simp [a], hne01.symm, ?_⟩, by simp⟩
    linarith [hr.1, hd01]
  refine ⟨hemp1, hmem_ioo, ?_⟩
  intro y₀ y₁ y₂ s
  have hd01' : dist y₀ y₁ = 1 := (sq_eq_sq₀ dist_nonneg zero_le_one).mp <| by
    rw [planarPoint_dist_sq]; norm_num
  have hd12' : dist y₁ y₂ = 1 := (sq_eq_sq₀ dist_nonneg zero_le_one).mp <| by
    rw [planarPoint_dist_sq]; norm_num
  have hd02' : dist y₀ y₂ = 2 := (sq_eq_sq₀ dist_nonneg (by norm_num)).mp <| by
    rw [planarPoint_dist_sq]; norm_num
  have hs_val : s = 2 := by dsimp [s]; rw [hd01', hd12', hd02']; norm_num
  have hcol : Collinear ℝ ({y₀, y₁, y₂} : Set (EuclideanSpace ℝ (Fin 2))) := by
    by_contra hnc
    have hcr := (EuclideanGeometry.planarCross_ne_zero_iff_not_collinear y₀ y₁ y₂).mpr hnc
    simp [EuclideanGeometry.planarCross_def, y₀, y₁, y₂] at hcr
  refine ⟨by rw [hs_val, hd02']; ring, tripleCriticalRadius_of_collinear hcol,
    fun p r ↦ no_three_collinear_on_sphere
      (planarPoint_ne_of_fst_ne (by norm_num))
      (planarPoint_ne_of_fst_ne (by norm_num))
      (planarPoint_ne_of_fst_ne (by norm_num)) hcol⟩

end Discrepancy3

/-! ### Discrepancy 4: Shifted remaining-pixel index `a_{∖ i}` (`posterior.tex:32-33`) -/

section Discrepancy4

/-- Source expression `a_{∖ i} = a \ ⋃_{j ≤ i} v_j` (`posterior.tex:32-33`) using `· ≤ i`
instead of `· < i` (`remainingPixels`). -/
def sourceRemainingPixelsAt {α : Type*} [DecidableEq α] {n : ℕ} (a : Finset α)
    (v : Fin n → Finset α) (i : Fin n) : Finset α :=
  a \ (Finset.univ.filter (· ≤ i)).biUnion v

/-- Counterexample to `posterior.tex:32-33`: for `a = {(0, 0), (1, 0)}` and ordered partition
`v = ![{(0, 0)}, {(1, 0)}]`, evaluating `sourceRemainingPixelsAt a v ⟨1, _⟩` at `i = 1` produces
`∅` and a zero denominator `P(L_{a_{∖ 1}, 1} ≠ ∅) = 0`, whereas `remainingPixels a v ⟨1, _⟩ =
{(1, 0)}` has strictly positive probability. -/
theorem discrepancy4_shifted_remaining_pixels_counterexample :
    let env := powerLawEnvironment 1 (1 / 4) 2 (by norm_num) (by norm_num) (by norm_num)
    let x₀ := EuclideanGeometry.planarPoint 0 0
    let x₁ := EuclideanGeometry.planarPoint 1 0
    let a : Finset (EuclideanSpace ℝ (Fin 2)) := {x₀, x₁}
    let v : Fin 2 → Finset (EuclideanSpace ℝ (Fin 2)) := ![{x₀}, {x₁}]
    sourceRemainingPixelsAt a v ⟨1, by norm_num⟩ = ∅ ∧
      (env.measure
        (leafHitNonempty env.leaf 1
          (sourceRemainingPixelsAt a v ⟨1, by norm_num⟩))).toReal = 0 ∧
      0 < (env.measure
        (leafHitNonempty env.leaf 1 (remainingPixels a v ⟨1, by norm_num⟩))).toReal := by
  intro env x₀ x₁ a v
  have := env.isProb
  have hemp : sourceRemainingPixelsAt a v ⟨1, by norm_num⟩ = ∅ := by
    ext x
    simp only [sourceRemainingPixelsAt, Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, not_and, not_exists, a,
      Finset.mem_insert, Finset.mem_singleton]
    rintro (rfl | rfl) h
    · exact h ⟨0, by norm_num⟩ (by simp) (by simp [v])
    · exact h ⟨1, by norm_num⟩ le_rfl (by simp [v])
  have hzero :
      (env.measure
        (leafHitNonempty env.leaf 1
          (sourceRemainingPixelsAt a v ⟨1, by norm_num⟩))).toReal = 0 := by
    rw [hemp]
    have hset : leafHitNonempty env.leaf 1 (∅ : Finset (EuclideanSpace ℝ (Fin 2))) = ∅ := by
      ext ω; simp [mem_leafHitNonempty_iff]
    simp [hset]
  have hw := powerLawEnvironment_twoPixel_witness
  dsimp only at hw
  obtain ⟨_, _, _, hpos_ratios⟩ := hw
  have hratio := hpos_ratios ⟨1, by norm_num⟩
  have hpos_num : 0 < (env.measure
      (leafHitEq env.leaf 1 (remainingPixels a v ⟨1, by norm_num⟩)
        (v ⟨1, by norm_num⟩))).toReal := by
    by_contra hle; push Not at hle
    have heq0 : (env.measure
        (leafHitEq env.leaf 1 (remainingPixels a v ⟨1, by norm_num⟩)
          (v ⟨1, by norm_num⟩))).toReal = 0 :=
      le_antisymm hle ENNReal.toReal_nonneg
    rw [inclusionProb_def, heq0, zero_div] at hratio
    exact lt_irrefl 0 hratio
  have hsub_ev : leafHitEq env.leaf 1 (remainingPixels a v ⟨1, by norm_num⟩) (v ⟨1, by norm_num⟩) ⊆
      leafHitNonempty env.leaf 1 (remainingPixels a v ⟨1, by norm_num⟩) := by
    intro ω hω
    rw [mem_leafHitNonempty_iff]
    refine ⟨x₁, ?_, ?_⟩
    · have hx1_v : x₁ ∈ v ⟨1, by norm_num⟩ := by simp [v]
      exact ((Set.ext_iff.mp (mem_leafHitEq_iff.mp hω) x₁).mpr (Finset.mem_coe.mpr hx1_v)).1
    · have hx1_v : x₁ ∈ v ⟨1, by norm_num⟩ := by simp [v]
      exact ((Set.ext_iff.mp (mem_leafHitEq_iff.mp hω) x₁).mpr (Finset.mem_coe.mpr hx1_v)).2
  have hle_meas :
      (env.measure (leafHitEq env.leaf 1 (remainingPixels a v ⟨1, by norm_num⟩)
        (v ⟨1, by norm_num⟩))).toReal ≤
        (env.measure (leafHitNonempty env.leaf 1 (remainingPixels a v ⟨1, by norm_num⟩))).toReal :=
    ENNReal.toReal_mono (measure_ne_top env.measure _) (measure_mono hsub_ev)
  exact ⟨hemp, hzero, lt_of_lt_of_le hpos_num hle_meas⟩

end Discrepancy4

/-! ### Discrepancy 5: `MAP ← 0` initialization for negative log-posteriors
(`ideal_observer.tex:55`) -/

section Discrepancy5

/-- Counterexample to `MAP ← 0` initialization in Algorithm 3 (`ideal_observer.tex:55, 60`):
when `a = {(0, 0)}` and every partition has negative log-posterior `score m = -1 < 0`, a
threshold initialized at `0` never updates (`¬ (score m > 0)`), whereas `algIoRun` returns the
exact maximizer `⊥` with score `-1`. -/
theorem discrepancy5_zero_init_map_counterexample :
    let x₀ := EuclideanGeometry.planarPoint 0 0
    let a : Finset (EuclideanSpace ℝ (Fin 2)) := {x₀}
    let score : Finpartition a → ℝ := fun _ ↦ -1
    (∀ m : Finpartition a, ¬ (score m > 0)) ∧
      algIoRun score [⊥] = some (⊥, -1) ∧
      ∀ m : Finpartition a, score m ≤ score ⊥ := by
  intro x₀ a score
  exact ⟨fun _ ↦ by norm_num [score], rfl, fun _ ↦ le_rfl⟩

end Discrepancy5

section Discrepancy6

private lemma grid_ex1Pixels_mem {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ ex1Pixels) :
    ∃ x y : Fin 3, p = EuclideanGeometry.planarPoint ((x.1 : ℕ) : ℝ) ((y.1 : ℕ) : ℝ) := by
  simp only [ex1Pixels_def, Finset.mem_biUnion, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton] at hp
  rcases hp with ⟨i, hi, j, hj, rfl⟩
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  · exact ⟨0, 0, rfl⟩
  · exact ⟨0, 1, rfl⟩
  · exact ⟨0, 2, rfl⟩
  · exact ⟨1, 0, rfl⟩
  · exact ⟨1, 1, rfl⟩
  · exact ⟨1, 2, rfl⟩
  · exact ⟨2, 0, rfl⟩
  · exact ⟨2, 1, rfl⟩
  · exact ⟨2, 2, rfl⟩

private lemma ex1_grid_pair_int (x₁ y₁ x₂ y₂ : Fin 3) :
    let d2 : ℤ := ((x₁.1 : ℤ) - x₂.1) ^ 2 + ((y₁.1 : ℤ) - y₂.1) ^ 2
    4 ≤ d2 → d2 ≤ 16 → d2 = 4 ∨ d2 = 5 ∨ d2 = 8 := by
  decide +revert

private def gridTripleDet (x₁ y₁ x₂ y₂ x₃ y₃ : Fin 3) : ℤ :=
  ((x₂.1 : ℤ) - x₁.1) * ((y₃.1 : ℤ) - y₁.1) - ((y₂.1 : ℤ) - y₁.1) * ((x₃.1 : ℤ) - x₁.1)

private def gridTripleNum (x₁ y₁ x₂ y₂ x₃ y₃ : Fin 3) : ℤ :=
  (((x₃.1 : ℤ) - x₂.1) ^ 2 + ((y₃.1 : ℤ) - y₂.1) ^ 2) *
    (((x₃.1 : ℤ) - x₁.1) ^ 2 + ((y₃.1 : ℤ) - y₁.1) ^ 2) *
    (((x₂.1 : ℤ) - x₁.1) ^ 2 + ((y₂.1 : ℤ) - y₁.1) ^ 2)

private lemma ex1_grid_triple_int (x₁ y₁ x₂ y₂ x₃ y₃ : Fin 3) :
    let det := gridTripleDet x₁ y₁ x₂ y₂ x₃ y₃
    let num := gridTripleNum x₁ y₁ x₂ y₂ x₃ y₃
    det ≠ 0 → 4 * det ^ 2 ≤ num → num ≤ 16 * det ^ 2 →
      num = 4 * det ^ 2 ∨ num = 5 * det ^ 2 ∨ 9 * num = 50 * det ^ 2 ∨
        4 * num = 25 * det ^ 2 ∨ num = 8 * det ^ 2 ∨ num = 10 * det ^ 2 := by
  decide +revert

private lemma sq_sub_heron_identity (a b c : ℝ) :
    let s := (a + b + c) / 2
    16 * (s * (s - a) * (s - b) * (s - c)) =
      2 * a ^ 2 * b ^ 2 + 2 * b ^ 2 * c ^ 2 + 2 * c ^ 2 * a ^ 2 -
        a ^ 4 - b ^ 4 - c ^ 4 := by
  dsimp only; ring

private lemma planarCross_sq_four_eq_heron (p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)) :
    let a := dist p₂ p₃
    let b := dist p₃ p₁
    let c := dist p₁ p₂
    let s := (a + b + c) / 2
    4 * (EuclideanGeometry.planarCross (p₂ - p₁) (p₃ - p₁)) ^ 2 =
      16 * (s * (s - a) * (s - b) * (s - c)) := by
  intro a b c s
  have ha2 : a ^ 2 = (p₂ 0 - p₃ 0) ^ 2 + (p₂ 1 - p₃ 1) ^ 2 := by
    dsimp [a]; rw [EuclideanGeometry.dist_sq_eq]
  have hb2 : b ^ 2 = (p₃ 0 - p₁ 0) ^ 2 + (p₃ 1 - p₁ 1) ^ 2 := by
    dsimp [b]; rw [EuclideanGeometry.dist_sq_eq]
  have hc2 : c ^ 2 = (p₁ 0 - p₂ 0) ^ 2 + (p₁ 1 - p₂ 1) ^ 2 := by
    dsimp [c]; rw [EuclideanGeometry.dist_sq_eq]
  rw [sq_sub_heron_identity,
    show a ^ 4 = (a ^ 2) ^ 2 by ring,
    show b ^ 4 = (b ^ 2) ^ 2 by ring,
    show c ^ 4 = (c ^ 2) ^ 2 by ring,
    ha2, hb2, hc2, EuclideanGeometry.planarCross_def]
  simp only [PiLp.sub_apply]
  ring

private lemma tripleCriticalRadius_sq_of_noncollinear {p₁ p₂ p₃ : EuclideanSpace ℝ (Fin 2)}
    (hnc : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2)))) :
    tripleCriticalRadius p₁ p₂ p₃ ^ 2 =
      (dist p₂ p₃ ^ 2 * dist p₃ p₁ ^ 2 * dist p₁ p₂ ^ 2) /
        (4 * (EuclideanGeometry.planarCross (p₂ - p₁) (p₃ - p₁)) ^ 2) := by
  have hcross : EuclideanGeometry.planarCross (p₂ - p₁) (p₃ - p₁) ≠ 0 :=
    (EuclideanGeometry.planarCross_ne_zero_iff_not_collinear p₁ p₂ p₃).mpr hnc
  have hheron := tripleCriticalRadius_eq_heron hnc
  dsimp only at hheron
  set a := dist p₂ p₃; set b := dist p₃ p₁; set c := dist p₁ p₂
  set s := (a + b + c) / 2
  have hpos16 : 0 < 16 * (s * (s - a) * (s - b) * (s - c)) := by
    rw [← planarCross_sq_four_eq_heron p₁ p₂ p₃]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero hcross)
  have hpos_rad : 0 < s * (s - a) * (s - b) * (s - c) := by linarith
  rw [hheron, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hpos_rad.le,
    show (4 : ℝ) ^ 2 * (s * (s - a) * (s - b) * (s - c)) =
      16 * (s * (s - a) * (s - b) * (s - c)) by ring,
    ← planarCross_sq_four_eq_heron p₁ p₂ p₃]

/-- Explicit 7-element set of critical radii of `ex1Pixels` on `[1, 2]`. -/
@[expose] noncomputable def ex1CritSetTarget : Finset ℝ :=
  {1, Real.sqrt 5 / 2, 5 * Real.sqrt 2 / 6, 5 / 4, Real.sqrt 2, Real.sqrt 10 / 2, 2}

private lemma ex1CritSetTarget_card : ex1CritSetTarget.card = 7 := by
  rw [ex1CritSetTarget]
  have h1 : (1 : ℝ) ∉ ({Real.sqrt 5 / 2, 5 * Real.sqrt 2 / 6, 5 / 4, Real.sqrt 2,
      Real.sqrt 10 / 2, 2} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h | h | h) <;>
      have := congrArg (· ^ 2) h <;> norm_num [div_pow, mul_pow, Real.sq_sqrt] at this
  have h2 : Real.sqrt 5 / 2 ∉ ({5 * Real.sqrt 2 / 6, 5 / 4, Real.sqrt 2,
      Real.sqrt 10 / 2, 2} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h | h) <;>
      have := congrArg (· ^ 2) h <;> norm_num [div_pow, mul_pow, Real.sq_sqrt] at this
  have h3 : 5 * Real.sqrt 2 / 6 ∉ ({5 / 4, Real.sqrt 2, Real.sqrt 10 / 2, 2} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h) <;>
      have := congrArg (· ^ 2) h <;> norm_num [div_pow, mul_pow, Real.sq_sqrt] at this
  have h4 : (5 / 4 : ℝ) ∉ ({Real.sqrt 2, Real.sqrt 10 / 2, 2} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h) <;>
      have := congrArg (· ^ 2) h <;> norm_num [div_pow, mul_pow, Real.sq_sqrt] at this
  have h5 : Real.sqrt 2 ∉ ({Real.sqrt 10 / 2, 2} : Finset ℝ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h) <;>
      have := congrArg (· ^ 2) h <;> norm_num [div_pow, mul_pow, Real.sq_sqrt] at this
  have h6 : Real.sqrt 10 / 2 ≠ (2 : ℝ) := by
    intro h; have := congrArg (· ^ 2) h; norm_num [div_pow, Real.sq_sqrt] at this
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
    Finset.card_insert_of_notMem h5, Finset.card_pair h6]

private lemma mem_ex1Pixels_nat (x y : ℕ) (hx : x ≤ 2) (hy : y ≤ 2) :
    EuclideanGeometry.planarPoint (x : ℝ) (y : ℝ) ∈ ex1Pixels := by
  simp only [ex1Pixels_def, Finset.mem_biUnion, Finset.mem_image, Finset.mem_insert,
    Finset.mem_singleton]
  exact ⟨x, by omega, y, by omega, rfl⟩

/-- Exact critical-radius set of the 9-pixel grid `ex1Pixels` on `[1, 2]` has cardinality `7`
(not `"eight"`, as stated in `ex1: prior subset` in `prior.tex`). -/
theorem ex1_criticalRadiusSet_card_eq_seven :
    criticalRadiusSet ex1Pixels 1 2 = ex1CritSetTarget ∧
      (criticalRadiusSet ex1Pixels 1 2).card = 7 := by
  have heq : criticalRadiusSet ex1Pixels 1 2 = ex1CritSetTarget := by
    apply Finset.Subset.antisymm
    · intro r hr
      rw [mem_criticalRadiusSet_iff] at hr
      have hrIcc : r ∈ Set.Icc (1 : ℝ) 2 := by
        rcases hr with rfl | rfl | ⟨hIcc, _⟩
        · exact ⟨le_rfl, by norm_num⟩
        · exact ⟨by norm_num, le_rfl⟩
        · exact hIcc
      have hrpos : 0 ≤ r := by linarith [hrIcc.1]
      have r_of_sq : ∀ {r : ℝ}, 0 ≤ r →
          r ^ 2 = 1 ∨ r ^ 2 = 5 / 4 ∨ r ^ 2 = 25 / 18 ∨ r ^ 2 = 25 / 16 ∨
            r ^ 2 = 2 ∨ r ^ 2 = 5 / 2 ∨ r ^ 2 = 4 →
          r ∈ ex1CritSetTarget := by
        intro s hs0 hsq
        simp only [ex1CritSetTarget, Finset.mem_insert, Finset.mem_singleton]
        rcases hsq with h | h | h | h | h | h | h
        · left; exact (sq_eq_sq₀ hs0 zero_le_one).mp (by linarith)
        · right; left
          exact (sq_eq_sq₀ hs0 (by positivity)).mp (by
            norm_num [div_pow, Real.sq_sqrt]; exact h)
        · right; right; left
          exact (sq_eq_sq₀ hs0 (by positivity)).mp (by
            norm_num [div_pow, mul_pow, Real.sq_sqrt]; exact h)
        · right; right; right; left; exact (sq_eq_sq₀ hs0 (by norm_num)).mp (by linarith)
        · right; right; right; right; left
          exact (sq_eq_sq₀ hs0 (by positivity)).mp (by norm_num [Real.sq_sqrt]; exact h)
        · right; right; right; right; right; left
          exact (sq_eq_sq₀ hs0 (by positivity)).mp (by
            norm_num [div_pow, Real.sq_sqrt]; exact h)
        · right; right; right; right; right; right
          exact (sq_eq_sq₀ hs0 (by norm_num)).mp (by linarith)
      rcases hr with rfl | rfl | ⟨hIcc, ⟨p₁, hp1, p₂, hp2, hne, rfl⟩ |
          ⟨q₁, hq1, q₂, hq2, q₃, hq3, _, _, _, rfl⟩⟩
      · exact r_of_sq hrpos (Or.inl (by norm_num))
      · exact r_of_sq hrpos
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by norm_num)))))))
      · rcases grid_ex1Pixels_mem hp1 with ⟨x₁, y₁, rfl⟩
        rcases grid_ex1Pixels_mem hp2 with ⟨x₂, y₂, rfl⟩
        set d2 : ℤ := ((x₁.1 : ℤ) - x₂.1) ^ 2 + ((y₁.1 : ℤ) - y₂.1) ^ 2
        have hr_sq : pairCriticalRadius
            (EuclideanGeometry.planarPoint ((x₁.1 : ℕ) : ℝ) ((y₁.1 : ℕ) : ℝ))
            (EuclideanGeometry.planarPoint ((x₂.1 : ℕ) : ℝ) ((y₂.1 : ℕ) : ℝ)) ^ 2 =
            (d2 : ℝ) / 4 := by
          rw [pairCriticalRadius_def, div_pow, planarPoint_dist_sq]
          simp only [d2]; push_cast; norm_num
        have h1 : (4 : ℝ) ≤ (d2 : ℝ) := by
          have : (1 : ℝ) ≤ (d2 : ℝ) / 4 := by rw [← hr_sq]; exact one_le_pow₀ hIcc.1
          linarith
        have h2 : (d2 : ℝ) ≤ 16 := by
          have : (d2 : ℝ) / 4 ≤ 4 := by rw [← hr_sq]; nlinarith [hIcc.1, hIcc.2]
          linarith
        have hi1 : 4 ≤ d2 := by exact_mod_cast h1
        have hi2 : d2 ≤ 16 := by exact_mod_cast h2
        rcases ex1_grid_pair_int x₁ y₁ x₂ y₂ hi1 hi2 with hc | hc | hc
        · have hcR : (d2 : ℝ) = ((4 : ℤ) : ℝ) := congrArg Int.cast hc
          norm_num at hcR
          exact r_of_sq hrpos (Or.inl (by rw [hr_sq, hcR]; norm_num))
        · have hcR : (d2 : ℝ) = ((5 : ℤ) : ℝ) := congrArg Int.cast hc
          norm_num at hcR
          exact r_of_sq hrpos (Or.inr (Or.inl (by rw [hr_sq, hcR])))
        · have hcR : (d2 : ℝ) = ((8 : ℤ) : ℝ) := congrArg Int.cast hc
          norm_num at hcR
          exact r_of_sq hrpos (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl (by rw [hr_sq, hcR]; norm_num))))))
      · rcases grid_ex1Pixels_mem hq1 with ⟨x₁, y₁, rfl⟩
        rcases grid_ex1Pixels_mem hq2 with ⟨x₂, y₂, rfl⟩
        rcases grid_ex1Pixels_mem hq3 with ⟨x₃, y₃, rfl⟩
        set p₁ := EuclideanGeometry.planarPoint ((x₁.1 : ℕ) : ℝ) ((y₁.1 : ℕ) : ℝ)
        set p₂ := EuclideanGeometry.planarPoint ((x₂.1 : ℕ) : ℝ) ((y₂.1 : ℕ) : ℝ)
        set p₃ := EuclideanGeometry.planarPoint ((x₃.1 : ℕ) : ℝ) ((y₃.1 : ℕ) : ℝ)
        by_cases hnc : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2)))
        · have hcross : EuclideanGeometry.planarCross (p₂ - p₁) (p₃ - p₁) ≠ 0 :=
            (EuclideanGeometry.planarCross_ne_zero_iff_not_collinear p₁ p₂ p₃).mpr hnc
          set det := gridTripleDet x₁ y₁ x₂ y₂ x₃ y₃
          set num := gridTripleNum x₁ y₁ x₂ y₂ x₃ y₃
          have hdet_eq : EuclideanGeometry.planarCross (p₂ - p₁) (p₃ - p₁) = (det : ℝ) := by
            rw [EuclideanGeometry.planarCross_def]
            simp only [p₁, p₂, p₃, PiLp.sub_apply, EuclideanGeometry.planarPoint_apply_zero,
              EuclideanGeometry.planarPoint_apply_one, det, gridTripleDet]
            push_cast; ring
          have hdet_ne : det ≠ 0 := fun hz ↦ hcross (by rw [hdet_eq, hz, Int.cast_zero])
          have hdetR : (det : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdet_ne
          have hden : (0 : ℝ) < 4 * (det : ℝ) ^ 2 := by positivity
          have hr_sq : tripleCriticalRadius p₁ p₂ p₃ ^ 2 =
              (num : ℝ) / (4 * (det : ℝ) ^ 2) := by
            rw [tripleCriticalRadius_sq_of_noncollinear hnc, hdet_eq, planarPoint_dist_sq,
              planarPoint_dist_sq, planarPoint_dist_sq]
            simp only [num, gridTripleNum]
            push_cast; ring
          have h1R : ((4 * det ^ 2 : ℤ) : ℝ) ≤ (num : ℝ) := by
            have : (1 : ℝ) ≤ (num : ℝ) / (4 * (det : ℝ) ^ 2) := by
              rw [← hr_sq]; exact one_le_pow₀ hIcc.1
            have := (le_div_iff₀ hden).mp this
            push_cast; linarith
          have h2R : (num : ℝ) ≤ ((16 * det ^ 2 : ℤ) : ℝ) := by
            have : (num : ℝ) / (4 * (det : ℝ) ^ 2) ≤ 4 := by
              rw [← hr_sq]; nlinarith [hIcc.1, hIcc.2]
            have := (div_le_iff₀ hden).mp this
            push_cast; linarith
          have hi1 : 4 * det ^ 2 ≤ num := by exact_mod_cast h1R
          have hi2 : num ≤ 16 * det ^ 2 := by exact_mod_cast h2R
          rcases ex1_grid_triple_int x₁ y₁ x₂ y₂ x₃ y₃ hdet_ne hi1 hi2 with
              hc | hc | hc | hc | hc | hc
          · have hcR : (num : ℝ) = 4 * (det : ℝ) ^ 2 := by exact_mod_cast hc
            exact r_of_sq hrpos (Or.inl (by
              rw [hr_sq, div_eq_iff hden.ne']; linarith))
          · have hcR : (num : ℝ) = 5 * (det : ℝ) ^ 2 := by exact_mod_cast hc
            exact r_of_sq hrpos (Or.inr (Or.inl (by
              rw [hr_sq, div_eq_div_iff hden.ne' (by norm_num)]; linarith)))
          · have hcR : 9 * (num : ℝ) = 50 * (det : ℝ) ^ 2 := by exact_mod_cast hc
            exact r_of_sq hrpos (Or.inr (Or.inr (Or.inl (by
              rw [hr_sq, div_eq_div_iff hden.ne' (by norm_num)]; linarith))))
          · have hcR : 4 * (num : ℝ) = 25 * (det : ℝ) ^ 2 := by exact_mod_cast hc
            exact r_of_sq hrpos (Or.inr (Or.inr (Or.inr (Or.inl (by
              rw [hr_sq, div_eq_div_iff hden.ne' (by norm_num)]; linarith)))))
          · have hcR : (num : ℝ) = 8 * (det : ℝ) ^ 2 := by exact_mod_cast hc
            exact r_of_sq hrpos (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
              rw [hr_sq, div_eq_iff hden.ne']; linarith))))))
          · have hcR : (num : ℝ) = 10 * (det : ℝ) ^ 2 := by exact_mod_cast hc
            exact r_of_sq hrpos (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
              rw [hr_sq, div_eq_div_iff hden.ne' (by norm_num)]; linarith)))))))
        · rw [tripleCriticalRadius_of_collinear (not_not.mp hnc)] at hIcc
          linarith [hIcc.1]
    · intro r hr
      simp only [ex1CritSetTarget, Finset.mem_insert, Finset.mem_singleton] at hr
      have hsqrt2_lo : (6 / 5 : ℝ) < Real.sqrt 2 :=
        (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      have hsqrt2_hi : Real.sqrt 2 < (2 : ℝ) :=
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hsqrt5_lo : (2 : ℝ) < Real.sqrt 5 :=
        (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      have hsqrt5_hi : Real.sqrt 5 < (4 : ℝ) :=
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hsqrt10_lo : (3 : ℝ) < Real.sqrt 10 :=
        (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      have hsqrt10_hi : Real.sqrt 10 < (4 : ℝ) :=
        (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact left_mem_criticalRadiusSet ex1Pixels 1 2
      · have hpair : pairCriticalRadius (EuclideanGeometry.planarPoint 0 0)
            (EuclideanGeometry.planarPoint 1 2) = Real.sqrt 5 / 2 := by
          rw [pairCriticalRadius_def]
          have hd : dist (EuclideanGeometry.planarPoint 0 0)
              (EuclideanGeometry.planarPoint 1 2) = Real.sqrt 5 :=
            (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 5)).mp <| by
              rw [planarPoint_dist_sq, Real.sq_sqrt (by norm_num)]; norm_num
          rw [hd]
        rw [← hpair]
        refine pairCriticalRadius_mem_criticalRadiusSet
          (by simpa using mem_ex1Pixels_nat 0 0 (by decide) (by decide))
          (by simpa using mem_ex1Pixels_nat 1 2 (by decide) (by decide))
          (planarPoint_ne_of_fst_ne (by norm_num))
          (by rw [hpair]; constructor <;> linarith)
      · set p₁ := EuclideanGeometry.planarPoint 0 0
        set p₂ := EuclideanGeometry.planarPoint 1 2
        set p₃ := EuclideanGeometry.planarPoint 2 1
        have hnc : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) :=
          (EuclideanGeometry.planarCross_ne_zero_iff_not_collinear p₁ p₂ p₃).mp (by
            simp [EuclideanGeometry.planarCross_def, p₁, p₂, p₃]; norm_num)
        have htr : tripleCriticalRadius p₁ p₂ p₃ = 5 * Real.sqrt 2 / 6 := by
          refine (sq_eq_sq₀ (tripleCriticalRadius_nonneg p₁ p₂ p₃) (by positivity)).mp ?_
          rw [tripleCriticalRadius_sq_of_noncollinear hnc, planarPoint_dist_sq,
            planarPoint_dist_sq, planarPoint_dist_sq, EuclideanGeometry.planarCross_def]
          simp only [p₁, p₂, p₃, PiLp.sub_apply, EuclideanGeometry.planarPoint_apply_zero,
            EuclideanGeometry.planarPoint_apply_one]
          rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        rw [← htr]
        exact tripleCriticalRadius_mem_criticalRadiusSet
          (by simpa using mem_ex1Pixels_nat 0 0 (by decide) (by decide))
          (by simpa using mem_ex1Pixels_nat 1 2 (by decide) (by decide))
          (by simpa using mem_ex1Pixels_nat 2 1 (by decide) (by decide))
          (planarPoint_ne_of_fst_ne (by norm_num)) (planarPoint_ne_of_fst_ne (by norm_num))
          (planarPoint_ne_of_fst_ne (by norm_num))
          (by rw [htr]; constructor <;> linarith)
      · set p₁ := EuclideanGeometry.planarPoint 0 0
        set p₂ := EuclideanGeometry.planarPoint 0 2
        set p₃ := EuclideanGeometry.planarPoint 2 1
        have hnc : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) :=
          (EuclideanGeometry.planarCross_ne_zero_iff_not_collinear p₁ p₂ p₃).mp (by
            simp [EuclideanGeometry.planarCross_def, p₁, p₂, p₃])
        have htr : tripleCriticalRadius p₁ p₂ p₃ = 5 / 4 := by
          refine (sq_eq_sq₀ (tripleCriticalRadius_nonneg p₁ p₂ p₃) (by norm_num)).mp ?_
          rw [tripleCriticalRadius_sq_of_noncollinear hnc, planarPoint_dist_sq,
            planarPoint_dist_sq, planarPoint_dist_sq, EuclideanGeometry.planarCross_def]
          simp only [p₁, p₂, p₃, PiLp.sub_apply, EuclideanGeometry.planarPoint_apply_zero,
            EuclideanGeometry.planarPoint_apply_one]
          norm_num
        rw [← htr]
        exact tripleCriticalRadius_mem_criticalRadiusSet
          (by simpa using mem_ex1Pixels_nat 0 0 (by decide) (by decide))
          (by simpa using mem_ex1Pixels_nat 0 2 (by decide) (by decide))
          (by simpa using mem_ex1Pixels_nat 2 1 (by decide) (by decide))
          (fun h ↦ by have := congrArg (fun p ↦ p 1) h; simp [p₁, p₂] at this)
          (planarPoint_ne_of_fst_ne (by norm_num)) (planarPoint_ne_of_fst_ne (by norm_num))
          (by rw [htr]; constructor <;> norm_num)
      · have hpair : pairCriticalRadius (EuclideanGeometry.planarPoint 0 0)
            (EuclideanGeometry.planarPoint 2 2) = Real.sqrt 2 := by
          rw [pairCriticalRadius_def]
          have hd : dist (EuclideanGeometry.planarPoint 0 0)
              (EuclideanGeometry.planarPoint 2 2) = 2 * Real.sqrt 2 :=
            (sq_eq_sq₀ dist_nonneg (by positivity)).mp <| by
              rw [planarPoint_dist_sq, mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
          rw [hd]; ring
        rw [← hpair]
        refine pairCriticalRadius_mem_criticalRadiusSet
          (by simpa using mem_ex1Pixels_nat 0 0 (by decide) (by decide))
          (by simpa using mem_ex1Pixels_nat 2 2 (by decide) (by decide))
          (planarPoint_ne_of_fst_ne (by norm_num))
          (by rw [hpair]; constructor <;> linarith)
      · set p₁ := EuclideanGeometry.planarPoint 0 0
        set p₂ := EuclideanGeometry.planarPoint 0 1
        set p₃ := EuclideanGeometry.planarPoint 2 2
        have hnc : ¬ Collinear ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin 2))) :=
          (EuclideanGeometry.planarCross_ne_zero_iff_not_collinear p₁ p₂ p₃).mp (by
            simp [EuclideanGeometry.planarCross_def, p₁, p₂, p₃])
        have htr : tripleCriticalRadius p₁ p₂ p₃ = Real.sqrt 10 / 2 := by
          refine (sq_eq_sq₀ (tripleCriticalRadius_nonneg p₁ p₂ p₃) (by positivity)).mp ?_
          rw [tripleCriticalRadius_sq_of_noncollinear hnc, planarPoint_dist_sq,
            planarPoint_dist_sq, planarPoint_dist_sq, EuclideanGeometry.planarCross_def]
          simp only [p₁, p₂, p₃, PiLp.sub_apply, EuclideanGeometry.planarPoint_apply_zero,
            EuclideanGeometry.planarPoint_apply_one]
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        rw [← htr]
        exact tripleCriticalRadius_mem_criticalRadiusSet
          (by simpa using mem_ex1Pixels_nat 0 0 (by decide) (by decide))
          (by simpa using mem_ex1Pixels_nat 0 1 (by decide) (by decide))
          (by simpa using mem_ex1Pixels_nat 2 2 (by decide) (by decide))
          (fun h ↦ by have := congrArg (fun p ↦ p 1) h; simp [p₁, p₂] at this)
          (planarPoint_ne_of_fst_ne (by norm_num)) (planarPoint_ne_of_fst_ne (by norm_num))
          (by rw [htr]; constructor <;> linarith)
      · exact right_mem_criticalRadiusSet ex1Pixels 1 2
  exact ⟨heq, heq ▸ ex1CritSetTarget_card⟩

/-- Critical-radius count in `ex1: prior subset` (Example 5 / Example 1.e, `prior.tex`) and
historical v1-only numerical regression check:
1. `criticalRadiusSet ex1Pixels 1 2` has exact cardinality `7` (not `"eight"` as stated in v3).
2. On the layer-3 singleton `{(2, 0)}`, `possiblePos` is the closed disk of radius `r` for all
   `r ∈ [1, 2]`, so the unscaled integral `∫_{1}^{2} (2 r⁻³) Vol(p_{r, {(2,0)}}) dr` equals
   `2π log 2 ≈ 4.355` (which v3 corrected from v1's `2.178`).
3. Historical v1-only check: v1's `22.528` and `7.437e-4` were already corrected in v3 to
   `15.156` and `7.438e-4`. -/
theorem discrepancy6_ex1_prior_numerical_counterexample :
    let rMin : ℝ := 1
    let rMax : ℝ := 2
    (criticalRadiusSet ex1Pixels rMin rMax).card = 7 ∧
      (∫ r in rMin..rMax,
        (2 * r ^ (-3 : ℤ)) * MeasureTheory.volume.real (possiblePos ex1PartThree ex1PartThree r)) =
        2 * Real.pi * Real.log 2 ∧
      (4 : ℝ) < 2 * Real.pi * Real.log 2 ∧
      Real.pi * Real.log 2 < (5 / 2 : ℝ) ∧
      |(0.209 / 22.528 : ℝ) * (0.161 / 5.959) * (2.178 / 2.178) - 7.437e-4| > 4e-4 := by
  intro rMin rMax
  let x₃ := EuclideanGeometry.planarPoint 2 0
  have hfirst : firstCriticalRadius ex1PartThree x₃ 2 = 2 := by
    have herase : ex1PartThree.erase x₃ = ∅ := by
      ext y; simp [ex1PartThree_def, x₃]
    rw [firstCriticalRadius_def, herase, Finset.fold_empty]
  have hvol_congr :
      ∫ r in rMin..rMax,
        (2 * r ^ (-3 : ℤ)) *
          MeasureTheory.volume.real (possiblePos ex1PartThree ex1PartThree r) =
      ∫ r in rMin..rMax, (2 * r ^ (-3 : ℤ)) * (Real.pi * r ^ 2) := by
    rw [intervalIntegral.integral_of_le (by norm_num : rMin ≤ rMax),
      intervalIntegral.integral_of_le (by norm_num : rMin ≤ rMax),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have hr_pos : 0 < r := (by norm_num : (0 : ℝ) < rMin).trans hr.1
    have hlt_fc : r < firstCriticalRadius ex1PartThree x₃ 2 := by rw [hfirst]; exact hr.2
    rw [show possiblePos ex1PartThree ex1PartThree r = possiblePos ex1PartThree {x₃} r by
      rw [ex1PartThree_def], possiblePos_singleton_eq_closedBall (a := ex1PartThree) hlt_fc]
    have hvol : MeasureTheory.volume.real (Metric.closedBall x₃ r) = Real.pi * r ^ 2 := by
      rw [MeasureTheory.Measure.real, InnerProductSpace.volume_closedBall]
      simp only [finrank_euclideanSpace_fin, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hr_pos.le]
      have hgam : Real.Gamma ((↑(2 : ℕ) : ℝ) / 2 + 1) = 1 := by norm_num
      rw [hgam, div_one, Real.sq_sqrt Real.pi_pos.le, ENNReal.toReal_ofReal Real.pi_pos.le,
        mul_comm]
    rw [hvol]
  have hint_val :
      (∫ r in rMin..rMax, (2 * r ^ (-3 : ℤ)) * (Real.pi * r ^ 2)) =
        2 * Real.pi * Real.log 2 := by
    have hderiv : ∀ r ∈ Set.uIcc rMin rMax,
        HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * Real.log t) ((2 * r ^ (-3 : ℤ)) * (Real.pi * r ^ 2))
          r := fun r hr ↦ by
      rw [Set.uIcc_of_le (by norm_num : rMin ≤ rMax), Set.mem_Icc] at hr
      have hrpos : 0 < r := (by norm_num : (0 : ℝ) < rMin).trans_le hr.1
      refine ((Real.hasDerivAt_log hrpos.ne').const_mul (2 * Real.pi)).congr_deriv ?_
      rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast]
      field_simp [hrpos.ne']
    have hcont : ContinuousOn (fun r : ℝ ↦ (2 * r ^ (-3 : ℤ)) * (Real.pi * r ^ 2))
        (Set.Icc rMin rMax) :=
      (continuousOn_const.mul ((continuousOn_zpow₀ (-3)).mono fun r hr ↦
        Set.mem_compl_singleton_iff.mpr
          ((by norm_num : (0 : ℝ) < rMin).trans_le (Set.mem_Icc.mp hr).1).ne')).mul
        (continuousOn_const.mul (continuousOn_id.pow 2))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable_of_Icc (by norm_num : rMin ≤ rMax)),
      show rMax = 2 by rfl, show rMin = 1 by rfl, Real.log_one, mul_zero, sub_zero]
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hlog2_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog2_hi : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  refine ⟨ex1_criticalRadiusSet_card_eq_seven.2, hvol_congr.trans hint_val, ?_, ?_, ?_⟩
  · nlinarith
  · nlinarith
  · norm_num

end Discrepancy6

/-! ### Discrepancy 7: Cospherical degeneracy in Lemma 4 and Pitkow's `\bar{δ}_r` (`prior.tex`) -/

section Discrepancy7

private lemma discrepancy7_cospherical_dists :
    let x₀ := EuclideanGeometry.planarPoint 0 0
    let x₁ := EuclideanGeometry.planarPoint 1 1
    let x₂ := EuclideanGeometry.planarPoint 2 0
    let x₃ := EuclideanGeometry.planarPoint 1 (-1)
    let p := EuclideanGeometry.planarPoint 1 0
    dist x₀ x₁ < 2 ∧ dist p x₀ = 1 ∧ dist p x₁ = 1 ∧ dist p x₂ = 1 ∧ dist p x₃ = 1 := by
  refine ⟨(sq_lt_sq₀ dist_nonneg (by norm_num)).mp ?_, ?_, ?_, ?_, ?_⟩
  · rw [planarPoint_dist_sq]; norm_num
  · exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by rw [planarPoint_dist_sq]; norm_num)
  · exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by rw [planarPoint_dist_sq]; norm_num)
  · exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by rw [planarPoint_dist_sq]; norm_num)
  · exact (sq_eq_sq₀ dist_nonneg zero_le_one).mp (by rw [planarPoint_dist_sq]; norm_num)

/-- Counterexample to Lemma 4 Part 1 (`prior.tex:670-680`) when a third cospherical pixel is
present: for `a = {(0, 0), (1, 1), (2, 0)}`, `v = {(0, 0), (2, 0)}`, `r = 1`, `x₀ = (0, 0)`,
`x₁ = (1, 1)`, and `p = (1, 0)`, we have `dist x₀ x₁ < 2` and `IsRelevantPoint a v 1 p`, yet
`possiblePos a v 1 = ∅` and `p ∉ frontier (possiblePos a v 1)`. -/
theorem discrepancy7a_lemma4_part1_cospherical_counterexample :
    let x₀ := EuclideanGeometry.planarPoint 0 0
    let x₁ := EuclideanGeometry.planarPoint 1 1
    let x₂ := EuclideanGeometry.planarPoint 2 0
    let p := EuclideanGeometry.planarPoint 1 0
    let a : Finset (EuclideanSpace ℝ (Fin 2)) := {x₀, x₁, x₂}
    let v : Finset (EuclideanSpace ℝ (Fin 2)) := {x₀, x₂}
    dist x₀ x₁ < 2 ∧ dist p x₀ = 1 ∧ dist p x₁ = 1 ∧ dist p x₂ = 1 ∧
      IsRelevantPoint a v 1 p ∧ possiblePos a v 1 = ∅ ∧
      p ∉ frontier (possiblePos a v 1) := by
  intro x₀ x₁ x₂ p a v
  obtain ⟨hd01, hp0, hp1, hp2, _⟩ := discrepancy7_cospherical_dists
  have hrel : IsRelevantPoint a v 1 p := by
    rw [isRelevantPoint_iff]
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [v, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> [exact hp0.le; exact hp2.le]
    · simp only [a, v, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz.1 with rfl | rfl | rfl
      · exact False.elim (hz.2 (Or.inl rfl))
      · exact hp1.ge
      · exact False.elim (hz.2 (Or.inr rfl))
  have hempty : possiblePos a v 1 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro q hq
    rw [mem_possiblePos_iff] at hq
    have hq0 : dist q x₀ ^ 2 ≤ 1 := by
      have := hq.1 x₀ (Finset.mem_insert_self x₀ {x₂})
      nlinarith [dist_nonneg (x := q) (y := x₀)]
    have hq2 : dist q x₂ ^ 2 ≤ 1 := by
      have := hq.1 x₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂))
      nlinarith [dist_nonneg (x := q) (y := x₂)]
    have hq1 : 1 < dist q x₁ ^ 2 := by
      have hx1 : x₁ ∈ a \ v := by
        simp only [a, v, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨Or.inr (Or.inl trivial), not_or.mpr
          ⟨planarPoint_ne_of_fst_ne (by norm_num), planarPoint_ne_of_fst_ne (by norm_num)⟩⟩
      have := hq.2 x₁ hx1
      nlinarith [dist_nonneg (x := q) (y := x₁)]
    rw [EuclideanGeometry.dist_sq_eq] at hq0 hq2 hq1
    simp only [x₀, x₁, x₂, EuclideanGeometry.planarPoint_apply_zero,
      EuclideanGeometry.planarPoint_apply_one, sub_zero] at hq0 hq2 hq1
    nlinarith [sq_nonneg (q 0 - 1), sq_nonneg (q 1)]
  refine ⟨hd01, hp0, hp1, hp2, hrel, hempty, ?_⟩
  rw [hempty, frontier_empty]
  exact Set.notMem_empty p

/-- Counterexample to Lemma 4 Part 2 (`prior.tex:670-680`) when cospherical pixels surround `p`:
for `a = {(0, 0), (2, 0), (1, 1), (1, -1)}`, `r = 1`, `x₀ = (0, 0)`, `x₁ = (1, 1)`, and
`p = (1, 0)`, we have `dist x₀ x₁ < 2` and `IsNonEmptyRelevantPoint a 1 p`, yet
`Metric.ball p (1 / 2) ⊆ nonEmptyPos a 1` and `p ∉ frontier (nonEmptyPos a 1)`. -/
theorem discrepancy7b_lemma4_part2_cospherical_counterexample :
    let x₀ := EuclideanGeometry.planarPoint 0 0
    let x₁ := EuclideanGeometry.planarPoint 1 1
    let x₂ := EuclideanGeometry.planarPoint 2 0
    let x₃ := EuclideanGeometry.planarPoint 1 (-1)
    let p := EuclideanGeometry.planarPoint 1 0
    let a : Finset (EuclideanSpace ℝ (Fin 2)) := {x₀, x₂, x₁, x₃}
    dist x₀ x₁ < 2 ∧ dist p x₀ = 1 ∧ dist p x₁ = 1 ∧
      IsNonEmptyRelevantPoint a 1 p ∧
      Metric.ball p (1 / 2) ⊆ nonEmptyPos a 1 ∧
      p ∉ frontier (nonEmptyPos a 1) := by
  intro x₀ x₁ x₂ x₃ p a
  obtain ⟨hd01, hp0, hp1, hp2, hp3⟩ := discrepancy7_cospherical_dists
  have hrel : IsNonEmptyRelevantPoint a 1 p := by
    rw [isNonEmptyRelevantPoint_iff]
    intro z hz
    simp only [a, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;>
      [exact hp0.ge; exact hp2.ge; exact hp1.ge; exact hp3.ge]
  have hball : Metric.ball p (1 / 2) ⊆ nonEmptyPos a 1 := by
    intro q hq
    rw [Metric.mem_ball] at hq
    have hq_sq : (q 0 - 1) ^ 2 + q 1 ^ 2 < 1 / 4 := by
      have hsq : dist q p ^ 2 < (1 / 2) ^ 2 :=
        (sq_lt_sq₀ dist_nonneg (by norm_num)).mpr hq
      rw [EuclideanGeometry.dist_sq_eq] at hsq
      simp only [p, EuclideanGeometry.planarPoint_apply_zero,
        EuclideanGeometry.planarPoint_apply_one, sub_zero] at hsq
      linarith
    rw [mem_nonEmptyPos_iff]
    let u := q 0 - 1
    let w := q 1
    by_cases huv : u ≤ w <;> by_cases hunv : u ≤ -w
    · refine ⟨x₀, by simp [a], (sq_le_sq₀ dist_nonneg zero_le_one).mp ?_⟩
      rw [EuclideanGeometry.dist_sq_eq]
      simp only [x₀, EuclideanGeometry.planarPoint_apply_zero,
        EuclideanGeometry.planarPoint_apply_one, sub_zero]
      dsimp [u, w] at huv hunv hq_sq
      nlinarith
    · refine ⟨x₁, by simp [a], (sq_le_sq₀ dist_nonneg zero_le_one).mp ?_⟩
      rw [EuclideanGeometry.dist_sq_eq]
      simp only [x₁, EuclideanGeometry.planarPoint_apply_zero,
        EuclideanGeometry.planarPoint_apply_one]
      dsimp [u, w] at huv hunv hq_sq
      nlinarith
    · refine ⟨x₃, by simp [a], (sq_le_sq₀ dist_nonneg zero_le_one).mp ?_⟩
      rw [EuclideanGeometry.dist_sq_eq]
      simp only [x₃, EuclideanGeometry.planarPoint_apply_zero,
        EuclideanGeometry.planarPoint_apply_one, sub_neg_eq_add]
      dsimp [u, w] at huv hunv hq_sq
      nlinarith
    · refine ⟨x₂, by simp [a], (sq_le_sq₀ dist_nonneg zero_le_one).mp ?_⟩
      rw [EuclideanGeometry.dist_sq_eq]
      simp only [x₂, EuclideanGeometry.planarPoint_apply_zero,
        EuclideanGeometry.planarPoint_apply_one, sub_zero]
      dsimp [u, w] at huv hunv hq_sq
      nlinarith
  have hint : p ∈ interior (nonEmptyPos a 1) :=
    interior_maximal hball Metric.isOpen_ball (Metric.mem_ball_self (by norm_num))
  exact ⟨hd01, hp0, hp1, hrel, hball, fun hf ↦ hf.2 hint⟩

/-- Counterexample to Pitkow's four-set reconstruction (`prior.tex:735-748`) when a third
cospherical pixel is present: on `a = {(0, 0), (1, 1), (2, 0)}`, `r = 1`, `x₀ = (0, 0)`,
`x₁ = (1, 1)`, and `p = (1, 0)`, every subset `v ⊆ a` satisfies `IsRelevantPoint a v 1 p`,
and `p ∈ frontier (possiblePos a a 1)`, yet `a ≠ pitkowPixelSet a p x₀ x₁ 1 inX inY` for all
`(inX, inY) : Bool × Bool`. -/
theorem discrepancy7c_pitkow_cospherical_counterexample :
    let x₀ := EuclideanGeometry.planarPoint 0 0
    let x₁ := EuclideanGeometry.planarPoint 1 1
    let x₂ := EuclideanGeometry.planarPoint 2 0
    let p := EuclideanGeometry.planarPoint 1 0
    let a : Finset (EuclideanSpace ℝ (Fin 2)) := {x₀, x₁, x₂}
    dist x₀ x₁ < 2 ∧ dist p x₀ = 1 ∧ dist p x₁ = 1 ∧
      (∀ v : Finset (EuclideanSpace ℝ (Fin 2)), v ⊆ a → IsRelevantPoint a v 1 p) ∧
      p ∈ frontier (possiblePos a a 1) ∧
      (∀ inX inY : Bool, a ≠ pitkowPixelSet a p x₀ x₁ 1 inX inY) := by
  intro x₀ x₁ x₂ p a
  obtain ⟨hd01, hp0, hp1, hp2, _⟩ := discrepancy7_cospherical_dists
  have hdist_eq : ∀ z ∈ a, dist p z = 1 := by
    intro z hz
    simp only [a, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hall_rel : ∀ v : Finset (EuclideanSpace ℝ (Fin 2)), v ⊆ a → IsRelevantPoint a v 1 p := by
    intro v hva
    rw [isRelevantPoint_iff]
    refine ⟨fun z hzv ↦ (hdist_eq z (hva hzv)).le, fun z hz ↦ ?_⟩
    exact (hdist_eq z (Finset.mem_sdiff.mp hz).1).ge
  have hmem_pos : p ∈ possiblePos a a 1 := by
    rw [mem_possiblePos_iff]
    exact ⟨fun z hz ↦ (hdist_eq z hz).le, fun z hz ↦ by simp at hz⟩
  have hnot_int : p ∉ interior (possiblePos a a 1) := by
    intro hint
    rcases Metric.isOpen_iff.mp isOpen_interior p hint with ⟨δ, hδ, hball⟩
    let ε := min (δ / 2) (1 / 2)
    have hε_pos : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε_lt : ε < δ := (min_le_left _ _).trans_lt (by linarith)
    let q := EuclideanGeometry.planarPoint (1 + ε) 0
    have hq_ball : q ∈ Metric.ball p δ := by
      rw [Metric.mem_ball]
      have hqp : dist q p = ε := (sq_eq_sq₀ dist_nonneg hε_pos.le).mp <| by
        rw [planarPoint_dist_sq]; ring
      rw [hqp]
      exact hε_lt
    have hq_le := (mem_possiblePos_iff.mp (interior_subset (hball hq_ball))).1
      x₀ (Finset.mem_insert_self x₀ {x₁, x₂})
    have hq_sq : dist q x₀ ^ 2 ≤ 1 := by nlinarith [dist_nonneg (x := q) (y := x₀)]
    rw [planarPoint_dist_sq] at hq_sq
    nlinarith
  have hnot_pitkow : ∀ inX inY : Bool, a ≠ pitkowPixelSet a p x₀ x₁ 1 inX inY := by
    intro inX inY heq
    have hx2_in : x₂ ∈ pitkowPixelSet a p x₀ x₁ 1 inX inY := by
      rw [← heq]
      simp [a]
    rcases mem_pitkowPixelSet_iff.mp hx2_in with ⟨_, ⟨h20, _⟩ | ⟨_, h21, _⟩ | ⟨_, _, hlt2⟩⟩
    · exact planarPoint_ne_of_fst_ne (by norm_num) h20
    · exact planarPoint_ne_of_fst_ne (by norm_num) h21
    · linarith [hp2]
  exact ⟨hd01, hp0, hp1, hall_rel, ⟨subset_closure hmem_pos, hnot_int⟩, hnot_pitkow⟩

end Discrepancy7

end Papers.arxiv_2512_05539

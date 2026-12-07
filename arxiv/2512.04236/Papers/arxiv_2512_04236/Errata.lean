module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Lambert, David Simmons, Jiajie Zheng,
   "McMullen's game for equicontinuously-twisted badly approximable points in continued
   fractions and beta expansions", arXiv:2512.04236 (v1), https://arxiv.org/abs/2512.04236.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2512_04236.SystemI
public import Papers.arxiv_2512_04236.SystemII

/-! # Counterexamples for Statement Discrepancies in `arXiv:2512.04236v1`

Concrete counterexamples on `UnitInterval`, `ℝ`, and `{0, 1} ⊆ ℝ`, proved under standard Lean
axioms, witnessing each statement or intermediate-step discrepancy in the compiled source
`main-4.tex` of `arXiv:2512.04236v1` (*McMullen's game for equicontinuously-twisted badly
approximable points in continued fractions and beta expansions*, by David Lambert, David Simmons,
and Jiajie Zheng).

## Main declarations

1. System I base restrictions (`main-4.tex:135, 159, 187, 219, 287, 291, 447, 485`):
   - `erratum_systemI_gamma_one_not_winning`: at integer base `γ = 1`, `twistedBadlyApprox` for the
     identity twist collapses to `{unitOne}`, refuting the abstract's `β > 0`.
   - `erratum_systemI_nonint_three_halves`, `erratum_systemI_nonint_lemmanoconsec2`: for non-integer
     `γ > 1` (`γ = 3 / 2` and `γ = 89 / 55`), top branch cylinders fail to have diameter `1 / γ`,
     order-`n` vertices fail the `1 / γ ^ m` separation bound, and two Type-II levels occur with no
     intermediate Type-III level.
2. System I non-shrinking target vs. `𝔅𝔄` (`main-4.tex:183`):
   - `erratum_sysI_non_shrinking_target_not_subset_badlyApprox`: `1 / 3` belongs to
     `(shrinkingTargetSet (systemIMap 2) unitZero)ᶜ` but not to `badlyApproxUnitInterval`.
3. McMullen-to-Schmidt transfer on general complete metric spaces (`main-4.tex:229, 280-282`):
   - `erratum_prop4_discrete_complete_metric_counterexample`: on the complete two-point space
     `{0, 1} ⊆ ℝ`, `∅` is `IsAbsWinning` yet fails `IsAlphaWinning α` for all `α ∈ (0, 1 / 2)`.
4. System I constants and Statement 2 (`ih.2`, `main-4.tex:380-383, 410-413, 465-466`):
   - `erratum_sysI_rhosys1_no_pos_solution`, `erratum_sysI_radiusproj_strict_lt`, and
     `erratum_sysI_ih2_inverted_counterexample`.
5. Proposition 5 (`Iresultprop`) at relabeled Type-I levels (`main-4.tex:403-405, 427`):
   - `sysITypeIRelabelBall`, `erratum_resultprop_typeI_relabeled`.
6. Lemma 3 (`expandii`) discontinuity at `x = 1 / 2` (`main-4.tex:515-520`):
   - `erratum_expandii_vertex_not_differentiable`.
7. System II Eq. (7) (`r1nest`), Eq. (13) (`5.3.eqcompareNK`), and Statement 2 (`ih.2`)
   (`main-4.tex:380-383, 577-617, 722`):
   - `erratum_sysII_r1nest_counterexample`, `erratum_sysII_compareNK_counterexample`, and
     `erratum_sysII_ih2_inverted_counterexample`.

## Formalization notes

Statement discrepancies and intermediate-step counterexamples documented in
`README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2512_04236

open Filter Function Metric Set Topology
open MetricSchmidtGame McMullenGame

/-! ### 1. Base `γ = 1` and non-integer `γ > 1` in System I (`main-4.tex:135, 159, 447, 485`) -/

/-- At base `γ = 1`, `systemIMap 1` fixes every point of `UnitInterval` strictly below `1`. -/
theorem systemIMap_one_of_lt_one {x : UnitInterval} (hx : (x : ℝ) < 1) :
    systemIMap 1 x = x := by
  ext
  rw [coe_systemIMap_eq_fract, one_mul]
  exact Int.fract_eq_self.mpr ⟨x.2.1, hx⟩

private lemma iterate_systemIMap_one_of_lt_one {x : UnitInterval} (hx : (x : ℝ) < 1) (n : ℕ) :
    (systemIMap 1)^[n] x = x := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, systemIMap_one_of_lt_one hx]

private lemma iterate_systemIMap_one_unitOne {n : ℕ} (hn : 1 ≤ n) :
    (systemIMap 1)^[n] unitOne = unitZero := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero =>
    simpa using systemIMap_natCast_one 1
  | succ j ih =>
    rw [show j + 1 + 1 = (j + 1) + 1 from rfl, Function.iterate_succ_apply', ih, systemIMap_zero]

/-- At base `γ = 1` with the identity twist `f_n = id`, `twistedBadlyApprox` on `UnitInterval`
collapses to the singleton `{unitOne}`. -/
theorem twistedBadlyApprox_systemIMap_one_id :
    twistedBadlyApprox (systemIMap 1) (fun _ x ↦ x) = {unitOne} := by
  ext x
  rw [mem_twistedBadlyApprox_iff_exists_nat, Set.mem_singleton_iff]
  constructor
  · rintro ⟨c, hc, N, hN⟩
    by_contra hne
    have hx_lt : (x : ℝ) < 1 :=
      lt_of_le_of_ne x.2.2 fun h1 ↦ hne (Subtype.ext (h1.trans coe_unitOne.symm))
    have h0 := hN N le_rfl
    rw [iterate_systemIMap_one_of_lt_one hx_lt N, dist_self] at h0
    linarith
  · rintro rfl
    refine ⟨1, zero_lt_one, 1, fun n hn ↦ ?_⟩
    rw [iterate_systemIMap_one_unitOne hn, dist_unitInterval_eq, coe_unitZero, coe_unitOne]
    norm_num

/-- At integer base `γ = 1`, the identity family `f_n = id` on `UnitInterval` is equicontinuous,
yet `twistedBadlyApprox (systemIMap 1) (fun _ x ↦ x) = {unitOne}` is neither winning in Schmidt's
game nor absolute winning in McMullen's game. -/
theorem erratum_systemI_gamma_one_not_winning :
    Equicontinuous (fun (_ : ℕ) (x : UnitInterval) ↦ x) ∧
      twistedBadlyApprox (systemIMap 1) (fun _ x ↦ x) = {unitOne} ∧
      ¬ MetricSchmidtGame.IsWinning (twistedBadlyApprox (systemIMap 1) (fun _ x ↦ x)) ∧
      ¬ McMullenGame.IsAbsWinning (twistedBadlyApprox (systemIMap 1) (fun _ x ↦ x)) := by
  have heq : Equicontinuous (fun (_ : ℕ) (x : UnitInterval) ↦ x) :=
    UniformEquicontinuous.equicontinuous fun U hU ↦ Filter.mem_of_superset hU fun _ hp _ ↦ hp
  have hnotW :
      ¬ MetricSchmidtGame.IsWinning (twistedBadlyApprox (systemIMap 1) (fun _ x ↦ x)) := by
    intro hW
    have hdense := secgameprop1 hW
    rw [twistedBadlyApprox_systemIMap_one_id, Metric.dense_iff] at hdense
    obtain ⟨y, hy_ball, hy_eq⟩ := hdense unitZero (1 / 2) (by norm_num)
    rw [Set.mem_singleton_iff] at hy_eq
    subst hy_eq
    rw [Metric.mem_ball, dist_unitInterval_eq, coe_unitOne, coe_unitZero] at hy_ball
    norm_num at hy_ball
  have hnotAbs :
      ¬ McMullenGame.IsAbsWinning (twistedBadlyApprox (systemIMap 1) (fun _ x ↦ x)) := fun hAbs ↦
    hnotW ((isWinning_iff _).mpr ⟨1 / 4, by norm_num, by norm_num,
      secgameprop4 hAbs (by norm_num) (by norm_num)⟩)
  exact ⟨heq, twistedBadlyApprox_systemIMap_one_id, hnotW, hnotAbs⟩

/-- At non-integer base `γ = 3 / 2`, `1` is not an order-`1` vertex, the top cylinder `[2/3, 1]`
between the rightmost order-`1` vertex `2/3` and `1` has diameter `1/3 ≠ (3/2)⁻¹`, and the order-`1`
vertex `2/3` and order-`2` vertex `4/9` satisfy `dist (2/3) (4/9) < ((3/2) ^ 2)⁻¹`. -/
theorem erratum_systemI_nonint_three_halves :
    let γ : ℝ := 3 / 2
    let u : UnitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
    let v : UnitInterval := ⟨4 / 9, by norm_num, by norm_num⟩
    (systemIMap γ unitOne : ℝ) = 1 / 2 ∧
      ¬ IsOrderVertex (systemIMap γ) 1 unitOne ∧
      IsOrderVertex (systemIMap γ) 1 u ∧
      (∀ z : UnitInterval, (2 / 3 : ℝ) < (z : ℝ) → ¬ IsOrderVertex (systemIMap γ) 1 z) ∧
      Metric.diam ({z : UnitInterval | (2 / 3 : ℝ) ≤ (z : ℝ)} : Set UnitInterval) = 1 / 3 ∧
      (1 / 3 : ℝ) ≠ γ⁻¹ ∧
      IsOrderVertex (systemIMap γ) 2 v ∧
      dist u v < (γ ^ 2)⁻¹ := by
  let γ : ℝ := 3 / 2
  let u : UnitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  let v : UnitInterval := ⟨4 / 9, by norm_num, by norm_num⟩
  have h1 : (systemIMap γ unitOne : ℝ) = 1 / 2 := by
    rw [coe_systemIMap_eq_fract, coe_unitOne]
    norm_num [γ, Int.fract_eq_iff]
  have hnot1 : ¬ IsOrderVertex (systemIMap γ) 1 unitOne := fun h ↦ by
    rw [isOrderVertex_iff, Function.iterate_one, Subtype.ext_iff, coe_unitZero, h1] at h
    norm_num at h
  have hu1 : IsOrderVertex (systemIMap γ) 1 u := by
    rw [isOrderVertex_iff, Function.iterate_one, Subtype.ext_iff, coe_systemIMap_eq_fract,
      coe_unitZero]
    norm_num [γ, u]
  have hnone : ∀ z : UnitInterval, (2 / 3 : ℝ) < (z : ℝ) → ¬ IsOrderVertex (systemIMap γ) 1 z := by
    intro z hz hv
    rw [isOrderVertex_iff, Function.iterate_one, Subtype.ext_iff, coe_systemIMap_eq_fract,
      coe_unitZero, Int.fract_eq_iff] at hv
    obtain ⟨_, _, k, hk⟩ := hv
    have hmul : γ * (z : ℝ) = (k : ℝ) := by linarith
    have hk_gt1 : (1 : ℝ) < (k : ℝ) := by dsimp [γ] at hmul; linarith
    have hk_le : (k : ℝ) ≤ 3 / 2 := by dsimp [γ] at hmul; linarith [z.2.2]
    have hki1 : (1 : ℤ) < k := by exact_mod_cast hk_gt1
    have hki2 : k < 2 := by exact_mod_cast (by linarith : (k : ℝ) < 2)
    omega
  have hdiam : Metric.diam ({z : UnitInterval | (2 / 3 : ℝ) ≤ (z : ℝ)} : Set UnitInterval) =
      1 / 3 := by
    have hiso : Isometry (Subtype.val : UnitInterval → ℝ) := Isometry.of_dist_eq fun _ _ ↦ rfl
    rw [← hiso.diam_image]
    have himg : (Subtype.val '' ({z : UnitInterval | (2 / 3 : ℝ) ≤ (z : ℝ)} : Set UnitInterval) :
        Set ℝ) = Set.Icc (2 / 3 : ℝ) 1 := by
      ext y; simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_Icc, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨hy, hyL⟩ ↦ ⟨hyL, hy.2⟩, fun ⟨hyL, hyR⟩ ↦ ⟨⟨by linarith, hyR⟩, hyL⟩⟩
    rw [himg, Real.diam_Icc (by norm_num)]; norm_num
  have hv2 : IsOrderVertex (systemIMap γ) 2 v := by
    rw [isOrderVertex_iff, Function.iterate_succ_apply', Function.iterate_one, Subtype.ext_iff,
      coe_systemIMap_eq_fract, coe_systemIMap_eq_fract, coe_unitZero]
    have hstep1 : Int.fract (γ * (v : ℝ)) = 2 / 3 := by
      have hmul : γ * (v : ℝ) = 2 / 3 := by dsimp [γ, v]; norm_num
      rw [hmul, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]
    rw [hstep1]
    norm_num [γ]
  have hdist : dist u v < (γ ^ 2)⁻¹ := by
    rw [dist_unitInterval_eq]
    dsimp [u, v, γ]; norm_num
  exact ⟨h1, hnot1, hu1, hnone, hdiam, by norm_num [γ], hv2, hdist⟩

/-- At non-integer base `γ = 89 / 55` and `β = 1 / 4`, starting at Type-II interior ball
`P = [55/89 ± 1/10000]` (unique order-`1` vertex `v₁ = 55/89`), Bob's legal response
`Q = [55/89 - 1/10000, 55/89 - 3/100000]` skips `0`-indexed Type-I level `1` (no order-`2`
vertices) and lands in another Type-II ball at `0`-indexed level `2` (`diam(T^[2] Q) < (β / 2) / γ`
with unique order-`3` vertex `v₂ = 435600 / 704969`), refuting both `dist v₁ v₂ ≥ (γ ^ 3)⁻¹` and
non-consecutive Type-II balls (Lemma 2, `lemmanoconsec2`). -/
theorem erratum_systemI_nonint_lemmanoconsec2 :
    let γ : ℝ := 89 / 55
    let β : ℝ := 1 / 4
    let v₁ : UnitInterval := ⟨55 / 89, by norm_num, by norm_num⟩
    let v₂ : UnitInterval := ⟨435600 / 704969, by norm_num, by norm_num⟩
    let P : ClosedBall UnitInterval := ⟨v₁, 1 / 10000⟩
    let Q : ClosedBall UnitInterval :=
      ⟨⟨55 / 89 - 13 / 200000, by norm_num, by norm_num⟩, 7 / 200000⟩
    IsInteriorBall P ∧ IsInteriorBall Q ∧
      (∀ z ∈ P.toSet, ¬ IsOrderVertex (systemIMap γ) 0 z) ∧
      IsOrderVertex (systemIMap γ) 1 v₁ ∧ v₁ ∈ P.toSet ∧
      (∀ z ∈ P.toSet, IsOrderVertex (systemIMap γ) 1 z → z = v₁) ∧
      IsLegalAbsBobMove β P ⟨v₁, β * P.radius⟩ Q ∧
      (∀ z ∈ Q.toSet, ¬ IsOrderVertex (systemIMap γ) 1 z) ∧
      (∀ z ∈ Q.toSet, ¬ IsOrderVertex (systemIMap γ) 2 z) ∧
      IsOrderVertex (systemIMap γ) 3 v₂ ∧ v₂ ∈ Q.toSet ∧
      (∀ z ∈ Q.toSet, IsOrderVertex (systemIMap γ) 3 z → z = v₂) ∧
      Metric.diam ((systemIMap γ)^[2] '' Q.toSet) < (β / 2) / γ ∧
      dist v₁ v₂ < (γ ^ 3)⁻¹ := by
  let γ : ℝ := 89 / 55; let β : ℝ := 1 / 4
  let v₁ : UnitInterval := ⟨55 / 89, by norm_num, by norm_num⟩
  let v₂ : UnitInterval := ⟨435600 / 704969, by norm_num, by norm_num⟩
  let P : ClosedBall UnitInterval := ⟨v₁, 1 / 10000⟩
  let Q : ClosedBall UnitInterval := ⟨⟨55 / 89 - 13 / 200000, by norm_num, by norm_num⟩, 7 / 200000⟩
  have hIntP : IsInteriorBall P := by
    rw [isInteriorBall_iff, ballLeft_def, ballRight_def]; norm_num [P, v₁]
  have hIntQ : IsInteriorBall Q := by
    rw [isInteriorBall_iff, ballLeft_def, ballRight_def]; norm_num [Q]
  have hfreeP0 : ∀ z ∈ P.toSet, ¬ IsOrderVertex (systemIMap γ) 0 z := fun z hz hv ↦ by
    rw [isOrderVertex_iff, Function.iterate_zero_apply, Subtype.ext_iff, coe_unitZero] at hv
    linarith [(hIntP.coe_mem_Ioo hz).1]
  have hv1_ord : IsOrderVertex (systemIMap γ) 1 v₁ := by
    rw [isOrderVertex_iff, Function.iterate_one, Subtype.ext_iff, coe_systemIMap_eq_fract,
      coe_unitZero]
    norm_num [γ, v₁]
  have hv1_mem : v₁ ∈ P.toSet := ClosedBall.center_mem_toSet (by norm_num [P])
  have huniqP1 : ∀ z ∈ P.toSet, IsOrderVertex (systemIMap γ) 1 z → z = v₁ := fun z hz hv ↦ by
    obtain ⟨hzL, hzR⟩ := mem_ball_toSet_iff.mp hz
    rw [ballLeft_def] at hzL
    rw [ballRight_def] at hzR
    rw [isOrderVertex_iff, Function.iterate_one, Subtype.ext_iff, coe_systemIMap_eq_fract,
      coe_unitZero, Int.fract_eq_iff] at hv
    obtain ⟨_, _, k, hk⟩ := hv
    have hmul : γ * (z : ℝ) = (k : ℝ) := by linarith
    have hlo : (0 : ℝ) < (k : ℝ) := by dsimp [P, v₁, γ] at hzL hmul ⊢; linarith
    have hhi : (k : ℝ) < 2 := by dsimp [P, v₁, γ] at hzR hmul ⊢; linarith
    have hk1 : k = 1 := by
      have h1 : (0 : ℤ) < k := by exact_mod_cast hlo
      have h2 : k < 2 := by exact_mod_cast hhi
      omega
    rw [hk1, Int.cast_one] at hmul
    exact Subtype.ext (by dsimp [v₁, γ] at hmul ⊢; linarith)
  have hBob : IsLegalAbsBobMove β P ⟨v₁, β * P.radius⟩ Q := by
    refine ⟨by norm_num [Q], fun z hz ↦ ?_, by norm_num [β, P, Q]⟩
    rw [mem_ball_toSet_iff, ballLeft_def, ballRight_def] at hz
    rw [Set.mem_sdiff, mem_ball_toSet_iff, ClosedBall.mem_toSet_iff, dist_unitInterval_eq,
      ballLeft_def, ballRight_def]
    dsimp [P, Q, v₁, β] at hz ⊢
    exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, fun hle ↦ by
      linarith [(abs_le.mp hle).1]⟩
  have hQ_it (z : UnitInterval) (hz : z ∈ Q.toSet) :
      ((systemIMap γ)^[1] z : ℝ) = γ * (z : ℝ) ∧
      ((systemIMap γ)^[2] z : ℝ) = γ ^ 2 * (z : ℝ) - 1 ∧
      ((systemIMap γ)^[3] z : ℝ) = Int.fract (γ ^ 3 * (z : ℝ) - γ) := by
    rw [mem_ball_toSet_iff, ballLeft_def, ballRight_def] at hz; dsimp [Q] at hz
    have h1 : (systemIMap γ z : ℝ) = γ * (z : ℝ) := by
      rw [coe_systemIMap_eq_fract]
      exact Int.fract_eq_self.mpr ⟨by dsimp [γ]; linarith, by dsimp [γ]; linarith⟩
    have h2 : ((systemIMap γ)^[2] z : ℝ) = γ ^ 2 * (z : ℝ) - 1 := by
      rw [Function.iterate_succ_apply', Function.iterate_one, coe_systemIMap_eq_fract, h1]
      rw [show γ * (γ * (z : ℝ)) = γ ^ 2 * (z : ℝ) by ring, Int.fract_eq_iff]
      refine ⟨by dsimp [γ]; linarith, by dsimp [γ]; linarith, 1, by norm_num⟩
    have h3 : ((systemIMap γ)^[3] z : ℝ) = Int.fract (γ ^ 3 * (z : ℝ) - γ) := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, Function.iterate_succ_apply', coe_systemIMap_eq_fract, h2]
      congr 1; ring
    exact ⟨by simpa using h1, h2, h3⟩
  have hfreeQ1 : ∀ z ∈ Q.toSet, ¬ IsOrderVertex (systemIMap γ) 1 z := fun z hz hv ↦ by
    rw [isOrderVertex_iff, Subtype.ext_iff, coe_unitZero, (hQ_it z hz).1] at hv
    obtain ⟨hzL, -⟩ := mem_ball_toSet_iff.mp hz
    rw [ballLeft_def] at hzL
    dsimp [Q, γ] at hzL hv; linarith
  have hfreeQ2 : ∀ z ∈ Q.toSet, ¬ IsOrderVertex (systemIMap γ) 2 z := fun z hz hv ↦ by
    rw [isOrderVertex_iff, Subtype.ext_iff, coe_unitZero, (hQ_it z hz).2.1] at hv
    obtain ⟨hzL, -⟩ := mem_ball_toSet_iff.mp hz
    rw [ballLeft_def] at hzL
    dsimp [Q, γ] at hzL hv; linarith
  have hv2_mem : v₂ ∈ Q.toSet := by
    rw [mem_ball_toSet_iff, ballLeft_def, ballRight_def]; norm_num [Q, v₂]
  have hv2_ord : IsOrderVertex (systemIMap γ) 3 v₂ := by
    rw [isOrderVertex_iff, Subtype.ext_iff, coe_unitZero, (hQ_it v₂ hv2_mem).2.2]
    have heq1 : γ ^ 3 * (v₂ : ℝ) - γ = 1 := by dsimp [γ, v₂]; norm_num
    rw [heq1, Int.fract_one]
  have huniqQ3 : ∀ z ∈ Q.toSet, IsOrderVertex (systemIMap γ) 3 z → z = v₂ := fun z hz hv ↦ by
    rw [isOrderVertex_iff, Subtype.ext_iff, coe_unitZero, (hQ_it z hz).2.2, Int.fract_eq_iff] at hv
    obtain ⟨_, _, k, hk⟩ := hv
    obtain ⟨hzL, hzR⟩ := mem_ball_toSet_iff.mp hz
    rw [ballLeft_def] at hzL
    rw [ballRight_def] at hzR
    have hmul : γ ^ 3 * (z : ℝ) - γ = (k : ℝ) := by linarith
    have hlo : (0 : ℝ) < (k : ℝ) := by dsimp [Q, γ] at hzL hmul ⊢; linarith
    have hhi : (k : ℝ) < 2 := by dsimp [Q, γ] at hzR hmul ⊢; linarith
    have hk1 : k = 1 := by
      have h1 : (0 : ℤ) < k := by exact_mod_cast hlo
      have h2 : k < 2 := by exact_mod_cast hhi
      omega
    rw [hk1, Int.cast_one] at hmul
    exact Subtype.ext (by dsimp [γ, v₂] at hmul ⊢; linarith)
  have hdiamQ2 : Metric.diam ((systemIMap γ)^[2] '' Q.toSet) < (β / 2) / γ := by
    have hle : Metric.diam ((systemIMap γ)^[2] '' Q.toSet) ≤ γ ^ 2 * (2 * Q.radius) := by
      refine Metric.diam_le_of_forall_dist_le (by dsimp [γ, Q]; positivity) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [dist_unitInterval_eq, (hQ_it x hx).2.1, (hQ_it y hy).2.1,
        show γ ^ 2 * (x : ℝ) - 1 - (γ ^ 2 * (y : ℝ) - 1) = γ ^ 2 * ((x : ℝ) - (y : ℝ)) by ring,
        abs_mul, abs_of_pos (by dsimp [γ]; positivity)]
      have hdxy : |(x : ℝ) - (y : ℝ)| ≤ 2 * Q.radius := by
        rw [← dist_unitInterval_eq, ← hIntQ.diam_toSet]
        exact Metric.dist_le_diam_of_mem
          (IsCompact.isBounded Q.isClosed_toSet.isCompact) hx hy
      exact mul_le_mul_of_nonneg_left hdxy (by dsimp [γ]; positivity)
    exact hle.trans_lt (by norm_num [γ, β, Q])
  have hdist : dist v₁ v₂ < (γ ^ 3)⁻¹ := by
    rw [dist_unitInterval_eq]; dsimp [v₁, v₂, γ]; norm_num
  exact ⟨hIntP, hIntQ, hfreeP0, hv1_ord, hv1_mem, huniqP1, hBob, hfreeQ1, hfreeQ2, hv2_ord,
    hv2_mem, huniqQ3, hdiamQ2, hdist⟩

/-! ### 2. `𝔄(0)^c ⊄ 𝔅𝔄` in System I (`main-4.tex:183`) -/

/-- For base `γ = 2`, `x₀ = 1 / 3` avoids `0` along its orbit (`x₀ ∈ (𝔄(0))ᶜ`), yet `x₀` is
rational and hence not in `badlyApproxUnitInterval` (`𝔅𝔄`), refuting `main-4.tex:183`'s claim
`𝔄(0)^c ⊂ 𝔅𝔄`. -/
theorem erratum_sysI_non_shrinking_target_not_subset_badlyApprox :
    let x₀ : UnitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
    x₀ ∈ (shrinkingTargetSet (systemIMap 2) unitZero)ᶜ ∧ x₀ ∉ badlyApproxUnitInterval := by
  let x₀ : UnitInterval := ⟨1 / 3, by norm_num, by norm_num⟩
  let x₁ : UnitInterval := ⟨2 / 3, by norm_num, by norm_num⟩
  have hit : ∀ k : ℕ, (systemIMap 2)^[k] x₀ = if Even k then x₀ else x₁ := fun k ↦ by
    induction k with
    | zero => simp [x₀]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih]
      rcases Nat.even_or_odd j with hj | hj
      · have hj' : ¬ Even (j + 1) := Nat.not_even_iff_odd.mpr (Even.add_one hj)
        simp only [hj, hj', ↓reduceIte]
        ext; rw [coe_systemIMap_eq_fract]; norm_num [x₀, x₁]
      · have hj0 : ¬ Even j := Nat.not_even_iff_odd.mpr hj
        have hj1 : Even (j + 1) := Odd.add_one hj
        simp only [hj0, hj1, ↓reduceIte]
        ext; rw [coe_systemIMap_eq_fract]; norm_num [x₀, x₁, Int.fract_eq_iff]
  refine ⟨?_, ?_⟩
  · rw [compl_shrinkingTargetSet_eq_twistedBadlyApprox_const, mem_twistedBadlyApprox_iff_exists_nat]
    refine ⟨1 / 3, by norm_num, 0, fun k _ ↦ ?_⟩
    rw [hit k, dist_unitInterval_eq, coe_unitZero, sub_zero]
    split_ifs <;> norm_num [x₀, x₁]
  · intro hx
    rw [badlyApproxUnitInterval_def, Set.mem_ofPred_eq] at hx
    obtain ⟨c, hc, hq⟩ := hx
    have h3 := hq 3 (by decide) 1
    dsimp [x₀] at h3
    norm_num at h3
    linarith

/-! ### 3. Proposition 4 (`secgameprop4`) on discrete complete metric spaces (`main-4.tex:229, 280`)
-/

/-- On the discrete two-point complete subspace `{0, 1} ⊆ ℝ`, `∅` is `β`-absolute winning for all
`β ∈ (0, 1 / 3)` (`IsAbsWinning`) yet fails to be `α`-winning in Schmidt's game for every
`α ∈ (0, 1 / 2)` (`main-4.tex:229, 280-282`). -/
theorem erratum_prop4_discrete_complete_metric_counterexample :
    CompleteSpace ({(0 : ℝ), 1} : Set ℝ) ∧
      McMullenGame.IsAbsWinning (∅ : Set ({(0 : ℝ), 1} : Set ℝ)) ∧
      ¬ MetricSchmidtGame.IsWinning (∅ : Set ({(0 : ℝ), 1} : Set ℝ)) ∧
      ∀ α : ℝ, 0 < α → α < 1 / 2 →
        ¬ MetricSchmidtGame.IsAlphaWinning α (∅ : Set ({(0 : ℝ), 1} : Set ℝ)) := by
  have hcomp : CompleteSpace ({(0 : ℝ), 1} : Set ℝ) :=
    (show IsClosed ({(0 : ℝ), 1} : Set ℝ) from
      isClosed_singleton.union isClosed_singleton).completeSpace_coe
  obtain ⟨hAbs, hNotW⟩ := McMullenGame.isAbsWinning_empty_twoPointSet
  refine ⟨hcomp, hAbs, hNotW, fun α hα0 hα1 hA ↦ hNotW ⟨α, hα0, by linarith, hA⟩⟩

/-! ### 4. System I Eq. (2), Eq. (5), and Statement 2 (`ih.2`, `main-4.tex:380-466`) -/

/-- For any `γ ≥ 2`, `0 < β < 1 / 3`, and `0 < ρ`, solving `(-log ρ - log β) / log γ = -4` forces
`ρ = γ ^ 4 / β > 48 > 1` and `(-log ρ - log β) / log γ + 1 = -3`, while `β ^ (k + 4) * ρ < ρ` for
every `k : ℕ`. -/
theorem erratum_sysI_rhosys1_no_pos_solution {γ β ρ : ℝ}
    (hγ : 2 ≤ γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) (hρ : 0 < ρ)
    (heq : (-Real.log ρ - Real.log β) / Real.log γ = -4) :
    ρ = γ ^ 4 / β ∧ 48 < ρ ∧ 1 < ρ ∧
      (-Real.log ρ - Real.log β) / Real.log γ + 1 = -3 ∧
      ∀ k : ℕ, β ^ (k + 4) * ρ < ρ := by
  have hγ1 : 1 < γ := by linarith
  have hγ0 : 0 < γ := by linarith
  have hlogγ : 0 < Real.log γ := Real.log_pos hγ1
  have hlin : -Real.log ρ - Real.log β = -4 * Real.log γ :=
    (div_eq_iff hlogγ.ne').mp heq
  have hlogρ : Real.log ρ = 4 * Real.log γ - Real.log β := by linarith
  have hρ_eq : ρ = γ ^ 4 / β := by
    rw [← Real.exp_log hρ, hlogρ, Real.exp_sub, show (4 : ℝ) * Real.log γ = ↑(4 : ℕ) * Real.log γ
      by norm_num, Real.exp_nat_mul, Real.exp_log hγ0, Real.exp_log hβ0]
  have hγ4 : (16 : ℝ) ≤ γ ^ 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ γ ^ 4 := pow_le_pow_left₀ (by norm_num) hγ 4
  have h48 : 48 < ρ := by
    rw [hρ_eq, lt_div_iff₀ hβ0]
    nlinarith
  refine ⟨hρ_eq, h48, by linarith, by linarith, fun k ↦ ?_⟩
  have hpow_lt : β ^ (k + 4) < 1 := pow_lt_one₀ hβ0.le (by linarith) (by omega)
  nlinarith

/-- For every `0 < γ`, `0 < β < 1 / 3`, `0 < ρ`, and `k : ℕ`, the quantity
`γ * β ^ (k + 4) * (ρ / γ)` is strictly smaller than `ρ`. -/
theorem erratum_sysI_radiusproj_strict_lt {γ β ρ : ℝ}
    (hγ : 0 < γ) (hβ0 : 0 < β) (hβ1 : β < 1 / 3) (hρ : 0 < ρ) (k : ℕ) :
    γ * β ^ (k + 4) * (ρ / γ) < ρ := by
  have hsimp : γ * β ^ (k + 4) * (ρ / γ) = β ^ (k + 4) * ρ := by
    field_simp [hγ.ne']
  rw [hsimp]
  have hpow_lt : β ^ (k + 4) < 1 := pow_lt_one₀ hβ0.le (by linarith) (by omega)
  nlinarith

/-- Counterexample to the inverted `if / otherwise` branch of System I Statement 2 (`ih.2`,
`main-4.tex:380-383`): with `γ = 2`, `β = 1 / 4`, valid constants
`p : SysIConstants 2 (1 / 4) (2 ^ (-17 : ℤ))` (`rho = 2 ^ (-17 : ℤ)`, `expK = 5`), Type-II ball
`P = [1/2 ± 2 ^ (-18 : ℤ)]`, and legal Bob move
`Q = [1/2 + 3 * 2 ^ (-21 : ℤ), 1/2 + 7 * 2 ^ (-21 : ℤ)]`, there is a Type-II level (`0 < 1`)
after the last Type-III level yet `diam ((systemIMap 2)^[1] '' Q) < p.rho`. -/
theorem erratum_sysI_ih2_inverted_counterexample :
    let p : SysIConstants 2 (1 / 4) ((2 : ℝ) ^ (-17 : ℤ)) :=
      ⟨(2 : ℝ) ^ (-17 : ℤ), 5, by positivity, le_rfl, by norm_num, by norm_num⟩
    let P : ClosedBall UnitInterval := ⟨⟨1 / 2, by norm_num, by norm_num⟩, (2 : ℝ) ^ (-18 : ℤ)⟩
    let Q : ClosedBall UnitInterval :=
      ⟨⟨1 / 2 + 5 * (2 : ℝ) ^ (-21 : ℤ), by norm_num, by norm_num⟩, (2 : ℝ) ^ (-20 : ℤ)⟩
    let v₁ : UnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    2 * P.radius = p.rho ∧ IsInteriorBall P ∧ IsSysITypeII 2 (1 / 4) 0 P ∧
      IsLegalAbsBobMove (1 / 4) P ⟨v₁, (1 / 4) * P.radius⟩ Q ∧
      (∀ z ∈ Q.toSet, ¬ IsOrderVertex (systemIMap 2) 1 z) ∧
      Metric.diam ((systemIMap 2)^[1] '' Q.toSet) < p.rho := by
  let p : SysIConstants 2 (1 / 4) ((2 : ℝ) ^ (-17 : ℤ)) :=
    ⟨(2 : ℝ) ^ (-17 : ℤ), 5, by positivity, le_rfl, by norm_num, by norm_num⟩
  let P : ClosedBall UnitInterval := ⟨⟨1 / 2, by norm_num, by norm_num⟩, (2 : ℝ) ^ (-18 : ℤ)⟩
  let Q : ClosedBall UnitInterval :=
    ⟨⟨1 / 2 + 5 * (2 : ℝ) ^ (-21 : ℤ), by norm_num, by norm_num⟩, (2 : ℝ) ^ (-20 : ℤ)⟩
  let v₁ : UnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hIntP : IsInteriorBall P := by
    rw [isInteriorBall_iff, ballLeft_def, ballRight_def]; norm_num [P]
  have hIntQ : IsInteriorBall Q := by
    rw [isInteriorBall_iff, ballLeft_def, ballRight_def]; norm_num [Q]
  have hII : IsSysITypeII 2 (1 / 4) 0 P := by
    rw [isSysITypeII_iff]
    refine ⟨fun z hz hv ↦ ?_, ⟨v₁, ⟨ClosedBall.center_mem_toSet hIntP.isPosBall.radius_nonneg, ?_⟩,
      fun z ⟨hzP, hv⟩ ↦ ?_⟩, ?_⟩
    · rw [isOrderVertex_iff, Function.iterate_zero_apply, Subtype.ext_iff, coe_unitZero] at hv
      linarith [(hIntP.coe_mem_Ioo hz).1]
    · rw [isOrderVertex_iff, Function.iterate_one, Subtype.ext_iff, coe_systemIMap_eq_fract,
        coe_unitZero]
      norm_num [v₁]
    · rw [isOrderVertex_systemIMap_iff_exists_int 1 (hIntP.coe_mem_Ioo hzP).2] at hv
      obtain ⟨k, hk⟩ := hv
      obtain ⟨hzL, hzR⟩ := mem_ball_toSet_iff.mp hzP
      rw [ballLeft_def] at hzL
      rw [ballRight_def] at hzR
      dsimp [P] at hzL hzR
      norm_num at hzL hzR hk
      have hk1 : k = 1 := by
        have h1 : (0 : ℤ) < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
        have h2 : k < 2 := by exact_mod_cast (by linarith : (k : ℝ) < 2)
        omega
      rw [hk1, Int.cast_one] at hk; exact Subtype.ext (by dsimp [v₁]; linarith)
    · rw [Function.iterate_zero, Set.image_id, hIntP.diam_toSet]; norm_num [P]
  have hBob : IsLegalAbsBobMove (1 / 4) P ⟨v₁, (1 / 4) * P.radius⟩ Q := by
    refine ⟨by norm_num [Q], fun z hz ↦ ?_, by norm_num [P, Q]⟩
    rw [mem_ball_toSet_iff, ballLeft_def, ballRight_def] at hz
    rw [Set.mem_sdiff, mem_ball_toSet_iff, ClosedBall.mem_toSet_iff, dist_unitInterval_eq,
      ballLeft_def, ballRight_def]
    dsimp [P, Q, v₁] at hz ⊢
    exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, fun hle ↦ by linarith [(abs_le.mp hle).2]⟩
  have hfreeQ1 : ∀ z ∈ Q.toSet, ¬ IsOrderVertex (systemIMap 2) 1 z := fun z hz hv ↦ by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) from by norm_num] at hv
    rw [isOrderVertex_systemIMap_iff_exists_int 1 (hIntQ.coe_mem_Ioo hz).2] at hv
    obtain ⟨k, hk⟩ := hv
    obtain ⟨hzL, hzR⟩ := mem_ball_toSet_iff.mp hz
    rw [ballLeft_def] at hzL
    rw [ballRight_def] at hzR
    dsimp [Q] at hzL hzR
    norm_num at hzL hzR hk
    have h1 : (1 : ℤ) < k := by exact_mod_cast (by linarith : (1 : ℝ) < k)
    have h2 : k < 2 := by exact_mod_cast (by linarith : (k : ℝ) < 2)
    omega
  have hdiamQ : Metric.diam ((systemIMap 2)^[1] '' Q.toSet) < p.rho := by
    have hfreeQ1' : ∀ z ∈ Q.toSet, ¬ IsOrderVertex (systemIMap ((2 : ℕ) : ℝ)) 1 z := by
      simpa using hfreeQ1
    have hd_eq := diam_image_iterate_systemIMap (by decide) hIntQ hfreeQ1'
    simp only [Nat.cast_ofNat] at hd_eq
    rw [hd_eq]
    norm_num [Q, p]
  exact ⟨by norm_num [P, p], hIntP, hII, hBob, hfreeQ1, hdiamQ⟩

/-! ### 5. `Iresultprop` (`main-4.tex:403-405`) at a Type-I level (`main-4.tex:427`) -/

/-- Dyadic interior ball `[1 / 2 ^ (m + 4), 3 / 2 ^ (m + 4)]` (`center = 1 / 2 ^ (m + 3)`,
`radius = 1 / 2 ^ (m + 4)`) in `UnitInterval`, which equals `[1/16, 3/16]` at `m = 0` and
`[1/32, 3/32]` at `m = 1`. -/
noncomputable def sysITypeIRelabelBall (m : ℕ) : ClosedBall UnitInterval :=
  ⟨⟨1 / (2 : ℝ) ^ (m + 3), by positivity,
    div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)⟩,
   1 / (2 : ℝ) ^ (m + 4)⟩

theorem sysITypeIRelabelBall_def (m : ℕ) :
    sysITypeIRelabelBall m =
      ⟨⟨1 / (2 : ℝ) ^ (m + 3), by positivity,
        div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)⟩,
       1 / (2 : ℝ) ^ (m + 4)⟩ := by rfl

/-- For every `0`-indexed level `m : ℕ` (`1`-indexed level `n = m + 1`, including `m = 0` and
`m = 1` where `n = 2 > 1`), `P = sysITypeIRelabelBall m` is an interior ball satisfying
`IsSysITypeI 2 j P` for all `j ≤ m` (so vertex-free relabeling leaves `P` unchanged through level
`n + 1`), yet for the equicontinuous constant twist `f ≡ 1 / 4`, `P.center ∈ P.toSet` satisfies
`dist ((systemIMap 2)^[m + 1] P.center) (f m P.center) = 0`. -/
theorem erratum_resultprop_typeI_relabeled (m : ℕ) :
    let P := sysITypeIRelabelBall m
    let y₀ : UnitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
    let f : ℕ → UnitInterval → UnitInterval := fun _ _ ↦ y₀
    Equicontinuous f ∧ IsInteriorBall P ∧ (∀ j ≤ m, IsSysITypeI 2 j P) ∧
      P.center ∈ P.toSet ∧
      dist ((systemIMap 2)^[m + 1] P.center) (f m P.center) = 0 := by
  let y₀ : UnitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  let f : ℕ → UnitInterval → UnitInterval := fun _ _ ↦ y₀
  have heq : Equicontinuous f :=
    UniformEquicontinuous.equicontinuous fun U hU ↦
      Filter.univ_mem' fun _ _ ↦ refl_mem_uniformity hU
  have hpow3 : (0 : ℝ) < (2 : ℝ) ^ (m + 3) := by positivity
  have hpow4 : (0 : ℝ) < (2 : ℝ) ^ (m + 4) := by positivity
  have h16_le : (16 : ℝ) ≤ (2 : ℝ) ^ (m + 4) := by
    calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
      _ ≤ (2 : ℝ) ^ (m + 4) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hL : ballLeft (sysITypeIRelabelBall m) = 1 / (2 : ℝ) ^ (m + 4) := by
    rw [ballLeft_def, sysITypeIRelabelBall_def]
    dsimp only
    rw [show m + 4 = (m + 3) + 1 by omega, pow_succ]
    field_simp [hpow3.ne']
    ring
  have hR : ballRight (sysITypeIRelabelBall m) = 3 / (2 : ℝ) ^ (m + 4) := by
    rw [ballRight_def, sysITypeIRelabelBall_def]
    dsimp only
    rw [show m + 4 = (m + 3) + 1 by omega, pow_succ]
    field_simp [hpow3.ne']
    ring
  have hP : IsInteriorBall (sysITypeIRelabelBall m) := by
    rw [isInteriorBall_iff, hL, hR, sysITypeIRelabelBall_def]
    refine ⟨by dsimp only; positivity, by positivity, ?_⟩
    rw [div_lt_one hpow4]
    linarith
  have hc_mem : (sysITypeIRelabelBall m).center ∈ (sysITypeIRelabelBall m).toSet :=
    ClosedBall.center_mem_toSet hP.isPosBall.radius_nonneg
  refine ⟨heq, hP, ?_, hc_mem, ?_⟩
  · intro j hj
    rw [isSysITypeI_iff]
    intro z hz hv
    obtain ⟨hzL, hzR⟩ := mem_ball_toSet_iff.mp hz
    rw [hL] at hzL
    rw [hR] at hzR
    obtain ⟨k, hk⟩ :=
      (isOrderVertex_systemIMap_iff_exists_int (j + 1) (hP.coe_mem_Ioo hz).2).mp hv
    have hj_pos : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ (j + 1) := by positivity
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      rw [← hk]
      exact mul_pos hj_pos (hP.coe_mem_Ioo hz).1
    have hj_le : ((2 : ℕ) : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ (m + 1) := by
      rw [Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hk_lt1 : (k : ℝ) < 1 := by
      rw [← hk]
      calc ((2 : ℕ) : ℝ) ^ (j + 1) * (z : ℝ)
          ≤ (2 : ℝ) ^ (m + 1) * (3 / (2 : ℝ) ^ (m + 4)) :=
            mul_le_mul hj_le hzR (hP.coe_mem_Ioo hz).1.le (by positivity)
        _ = 3 / 8 := by
            have hp : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
            have hsplit : (2 : ℝ) ^ (m + 4) = (2 : ℝ) ^ (m + 1) * 8 := by
              rw [show m + 4 = (m + 1) + 3 by omega, pow_add]; norm_num
            rw [hsplit]
            field_simp [hp]
        _ < 1 := by norm_num
    have hk_ge1 : (1 : ℤ) ≤ k := by
      have : (0 : ℤ) < k := by exact_mod_cast hk_pos
      omega
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
    linarith
  · rw [dist_eq_zero]
    ext
    have hc_lt1 : ((sysITypeIRelabelBall m).center : ℝ) < 1 :=
      (hP.coe_mem_Ioo hc_mem).2
    have hval := coe_iterate_systemIMap_natCast_of_lt_one 2 (m + 1) hc_lt1
    simp only [Nat.cast_ofNat] at hval
    rw [hval, sysITypeIRelabelBall_def]
    dsimp only [f, y₀]
    have hmul : (2 : ℝ) ^ (m + 1) * (1 / (2 : ℝ) ^ (m + 3)) = 1 / 4 := by
      have hp : (2 : ℝ) ^ (m + 1) ≠ 0 := by positivity
      have hsplit : (2 : ℝ) ^ (m + 3) = (2 : ℝ) ^ (m + 1) * 4 := by
        rw [show m + 3 = (m + 1) + 2 by omega, pow_add]; norm_num
      rw [hsplit]
      field_simp [hp]
    rw [hmul, Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩]

/-! ### 6. Lemma 3 (`expandii`) discontinuity at order-`n` vertices (`main-4.tex:515-520`) -/

/-- At `x = 1 / 2 ∈ (0, 1)`, `GenContFract.gaussMap^[1] (1 / 2) = 0`, yet `gaussMap` has a jump
discontinuity (`1` from the right vs. `0` at `1 / 2`), so it is neither continuous nor
differentiable at `1 / 2`. -/
theorem erratum_expandii_vertex_not_differentiable :
    (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧
      GenContFract.gaussMap^[1] (1 / 2 : ℝ) = 0 ∧
      ¬ ContinuousAt (GenContFract.gaussMap^[1]) (1 / 2 : ℝ) ∧
      ¬ DifferentiableAt ℝ (GenContFract.gaussMap^[1]) (1 / 2 : ℝ) := by
  have hval : GenContFract.gaussMap^[1] (1 / 2 : ℝ) = 0 := by
    rw [Function.iterate_one, show (1 / 2 : ℝ) = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
      GenContFract.gaussMap_inv_natCast]
  have hnotCont : ¬ ContinuousAt (GenContFract.gaussMap^[1]) (1 / 2 : ℝ) := by
    intro hcont
    have hnhds := Metric.tendsto_nhds.mp hcont.tendsto (1 / 2) (by norm_num)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
    let ε : ℝ := min (δ / 2) (1 / 12)
    have hε0 : 0 < ε := lt_min (half_pos hδ) (by norm_num)
    have hε_ltδ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hε_le : ε ≤ 1 / 12 := min_le_right _ _
    have hy_dist : dist (1 / 2 + ε) (1 / 2 : ℝ) < δ := by
      rw [Real.dist_eq, show (1 / 2 + ε) - (1 / 2 : ℝ) = ε by ring, abs_of_pos hε0]
      exact hε_ltδ
    have hy_val : GenContFract.gaussMap^[1] (1 / 2 + ε) = (1 / 2 + ε)⁻¹ - 1 := by
      rw [Function.iterate_one, GenContFract.gaussMap_eq_fract_inv, Int.fract_eq_iff]
      have hinv_gt : 1 < (1 / 2 + ε)⁻¹ := (one_lt_inv₀ (by linarith)).mpr (by linarith)
      have hinv_lt : (1 / 2 + ε)⁻¹ < 2 :=
        (inv_lt_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
      refine ⟨by linarith, by linarith, 1, by norm_num⟩
    have hy_gt : 1 / 2 < (1 / 2 + ε)⁻¹ - 1 := by
      have hinv_gt : 3 / 2 < (1 / 2 + ε)⁻¹ :=
        (lt_inv_comm₀ (by norm_num) (by linarith)).mpr (by linarith)
      linarith
    have hdiff := hball hy_dist
    rw [hval, hy_val, Real.dist_eq, sub_zero, abs_of_pos (by linarith)] at hdiff
    linarith
  exact ⟨⟨by norm_num, by norm_num⟩, hval, hnotCont, fun hd ↦ hnotCont hd.continuousAt⟩

/-! ### 7. System II Eq. (7), Eq. (13), and Statement 2 (`ih.2`, `main-4.tex:380-722`) -/

/-- Concrete closed ball `[1/4, 9/10]` (`center = 23/40`, `radius = 13/40`) in `UnitInterval`. -/
noncomputable def sysIIR1NestBall : ClosedBall UnitInterval :=
  ⟨⟨23 / 40, by norm_num, by norm_num⟩, 13 / 40⟩

theorem sysIIR1NestBall_def :
    sysIIR1NestBall = ⟨⟨23 / 40, by norm_num, by norm_num⟩, 13 / 40⟩ := by rfl

private lemma isOrderVertex_systemIIMap_one_unit_inv {k : ℕ} (hk : 2 ≤ k) :
    IsOrderVertex systemIIMap 1
      ⟨1 / (k : ℝ), by positivity, div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ k))
        (by positivity)⟩ := by
  rw [isOrderVertex_iff, Function.iterate_one, Subtype.ext_iff, coe_systemIIMap_eq_ite,
    coe_unitZero]
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hne : (1 / (k : ℝ)) ≠ 0 := one_div_ne_zero hk_pos.ne'
  rw [ite_eq_right hne, one_div_one_div, Int.fract_natCast]

private lemma inv_nat_of_isOrderVertex_systemIIMap_one {z : UnitInterval}
    (hz0 : 0 < (z : ℝ)) (hz1 : (z : ℝ) < 1) (hv : IsOrderVertex systemIIMap 1 z) :
    ∃ k : ℕ, 2 ≤ k ∧ (z : ℝ) = 1 / (k : ℝ) := by
  rw [isOrderVertex_iff, Function.iterate_one, Subtype.ext_iff, coe_systemIIMap_eq_ite,
    coe_unitZero, ite_eq_right hz0.ne', Int.fract_eq_iff] at hv
  obtain ⟨_, _, m, hm⟩ := hv
  have hinv_gt1 : 1 < 1 / (z : ℝ) := (one_lt_div hz0).mpr hz1
  have hm_eq : 1 / (z : ℝ) = (m : ℝ) := by linarith
  have hm_gt1 : (1 : ℤ) < m := by exact_mod_cast (hm_eq ▸ hinv_gt1)
  have hm_nonneg : 0 ≤ m := by omega
  refine ⟨m.toNat, by omega, ?_⟩
  have hcast : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_nonneg
  rw [hcast, ← hm_eq, one_div_one_div]

/-- On `sysIIR1NestBall` (`[1/4, 9/10]`), `P` is an interior ball free of order-`0` vertices of
`systemIIMap`, its rightmost order-`1` vertex is `1 / 2` (`N = 2`), and `P` satisfies the
diameter lower bound `β ^ 2 / (4 * 2 ^ 2) ≤ diam P` for all `β ∈ (0, 1 / 3)`, yet
`Metric.diam (systemIIMap^[0] '' P.toSet) = 13 / 20 > 1 / 2`. -/
theorem erratum_sysII_r1nest_counterexample :
    let P := sysIIR1NestBall
    let v₂ : UnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    IsInteriorBall P ∧
      (∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap 0 z) ∧
      v₂ ∈ P.toSet ∧ IsOrderVertex systemIIMap 1 v₂ ∧
      (∀ z ∈ P.toSet, IsOrderVertex systemIIMap 1 z → z ≤ v₂) ∧
      (∀ β : ℝ, 0 < β → β < 1 / 3 →
        β ^ 2 / (4 * (2 : ℝ) ^ 2) ≤ Metric.diam (systemIIMap^[0] '' P.toSet)) ∧
      1 / (2 : ℝ) < Metric.diam (systemIIMap^[0] '' P.toSet) := by
  let v₂ : UnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hP : IsInteriorBall sysIIR1NestBall := by
    rw [isInteriorBall_iff, ballLeft_def, ballRight_def, sysIIR1NestBall_def]
    norm_num
  have hdiam : Metric.diam (systemIIMap^[0] '' sysIIR1NestBall.toSet) = 13 / 20 := by
    rw [Function.iterate_zero, Set.image_id, hP.diam_toSet, sysIIR1NestBall_def]
    norm_num
  refine ⟨hP, ?_, ?_, ?_, ?_, ?_, by rw [hdiam]; norm_num⟩
  · intro z hz hv0
    rw [isOrderVertex_iff, Function.iterate_zero, id_eq] at hv0
    have hz0 := (hP.coe_mem_Ioo hz).1
    rw [hv0, coe_unitZero] at hz0
    exact lt_irrefl 0 hz0
  · rw [mem_ball_toSet_iff, ballLeft_def, ballRight_def, sysIIR1NestBall_def]
    norm_num [v₂]
  · simpa [v₂] using isOrderVertex_systemIIMap_one_unit_inv (k := 2) le_rfl
  · intro z hz hv1
    obtain ⟨k, hk2, hzk⟩ := inv_nat_of_isOrderVertex_systemIIMap_one
      (hP.coe_mem_Ioo hz).1 (hP.coe_mem_Ioo hz).2 hv1
    change (z : ℝ) ≤ 1 / 2
    rw [hzk]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk2)
  · intro β hβ0 hβ1
    rw [hdiam]
    nlinarith

/-- Concrete Bob ball `[3/20, 3/5]` (`center = 3/8`, `radius = 9/40`) in `UnitInterval`. -/
noncomputable def sysIICompareNKBall : ClosedBall UnitInterval :=
  ⟨⟨3 / 8, by norm_num, by norm_num⟩, 9 / 40⟩

theorem sysIICompareNKBall_def :
    sysIICompareNKBall = ⟨⟨3 / 8, by norm_num, by norm_num⟩, 9 / 40⟩ := by rfl

/-- Leftmost legal Alice ball `[3/20, 39/200]` (`center = 69/400`, `radius = 9/400`) inside
`sysIICompareNKBall` for `β = 1 / 10`. -/
noncomputable def sysIICompareNKAlice : ClosedBall UnitInterval :=
  ⟨⟨69 / 400, by norm_num, by norm_num⟩, 9 / 400⟩

theorem sysIICompareNKAlice_def :
    sysIICompareNKAlice = ⟨⟨69 / 400, by norm_num, by norm_num⟩, 9 / 400⟩ := by rfl

/-- Placement and order-`1` vertex bounds for `sysIICompareNKBall` and `sysIICompareNKAlice` at
`β = 1 / 10`: `A` is a legal leftmost Alice subball of `P`, `1 / 5` (`K = 5`) is the leftmost
order-`1` vertex of `systemIIMap` in `P.toSet \ A.toSet`, and `1 / 2` (`N = 2`) is the rightmost
order-`1` vertex in `P.toSet`. -/
theorem isOrderVertex_sysIICompareNKBall_bounds :
    let P := sysIICompareNKBall
    let A := sysIICompareNKAlice
    let v₅ : UnitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
    let v₂ : UnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    IsInteriorBall P ∧ IsLegalAbsAliceMove (1 / 10) P A ∧
      A.toSet ⊆ P.toSet ∧ ballLeft A = ballLeft P ∧
      v₅ ∈ P.toSet \ A.toSet ∧ v₂ ∈ P.toSet \ A.toSet ∧
      (∀ z ∈ P.toSet \ A.toSet, IsOrderVertex systemIIMap 1 z → v₅ ≤ z ∧ z ≤ v₂) := by
  let v₅ : UnitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
  let v₂ : UnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hP : IsInteriorBall sysIICompareNKBall := by
    rw [isInteriorBall_iff, ballLeft_def, ballRight_def, sysIICompareNKBall_def]
    norm_num
  have hleg : IsLegalAbsAliceMove (1 / 10) sysIICompareNKBall sysIICompareNKAlice := by
    rw [isLegalAbsAliceMove_iff, isPosBall_iff, sysIICompareNKBall_def, sysIICompareNKAlice_def]
    norm_num
  have hsub : sysIICompareNKAlice.toSet ⊆ sysIICompareNKBall.toSet := by
    intro x hx
    rw [mem_ball_toSet_iff, ballLeft_def, ballRight_def, sysIICompareNKAlice_def] at hx
    rw [mem_ball_toSet_iff, ballLeft_def, ballRight_def, sysIICompareNKBall_def]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hleft : ballLeft sysIICompareNKAlice = ballLeft sysIICompareNKBall := by
    rw [ballLeft_def, ballLeft_def, sysIICompareNKAlice_def, sysIICompareNKBall_def]
    norm_num
  have hv5 : v₅ ∈ sysIICompareNKBall.toSet \ sysIICompareNKAlice.toSet := by
    rw [Set.mem_sdiff, mem_ball_toSet_iff, mem_ball_toSet_iff, ballLeft_def, ballRight_def,
      ballLeft_def, ballRight_def, sysIICompareNKBall_def, sysIICompareNKAlice_def]
    norm_num [v₅]
  have hv2 : v₂ ∈ sysIICompareNKBall.toSet \ sysIICompareNKAlice.toSet := by
    rw [Set.mem_sdiff, mem_ball_toSet_iff, mem_ball_toSet_iff, ballLeft_def, ballRight_def,
      ballLeft_def, ballRight_def, sysIICompareNKBall_def, sysIICompareNKAlice_def]
    norm_num [v₂]
  refine ⟨hP, hleg, hsub, hleft, hv5, hv2, fun z hz hv1 ↦ ?_⟩
  obtain ⟨hzP, hzA⟩ := hz
  obtain ⟨k, hk2, hzk⟩ := inv_nat_of_isOrderVertex_systemIIMap_one
    (hP.coe_mem_Ioo hzP).1 (hP.coe_mem_Ioo hzP).2 hv1
  rw [mem_ball_toSet_iff, ballLeft_def, ballRight_def, sysIICompareNKAlice_def] at hzA
  rw [mem_ball_toSet_iff, ballLeft_def, ballRight_def, sysIICompareNKBall_def] at hzP
  have hz_gt : (39 : ℝ) / 200 < (z : ℝ) := by
    by_contra hle
    exact hzA ⟨by linarith [hzP.1], by linarith⟩
  rw [hzk] at hz_gt
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk_lt : (k : ℝ) < 200 / 39 := by
    have := (lt_div_iff₀ hk_pos).mp hz_gt
    linarith
  have hk5 : k ≤ 5 := by
    by_contra hgt
    have hk6 : (6 : ℝ) ≤ k := by exact_mod_cast (show 6 ≤ k by omega)
    linarith
  change (1 / 5 : ℝ) ≤ (z : ℝ) ∧ (z : ℝ) ≤ 1 / 2
  rw [hzk]
  exact ⟨one_div_le_one_div_of_le hk_pos (by exact_mod_cast hk5),
    one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk2)⟩

/-- With `β = 1 / 10`, `P = sysIICompareNKBall`, leftmost `K = 5`, and rightmost `N = 2`, both
`1 / 5` and `1 / 2` are order-`1` vertices of `systemIIMap` in `P.toSet \ A.toSet` and
`(β / 4) * diam P < 1 / 5` holds, yet `diam P < (β / 4) * (1 / 5)`,
`1 / 2 < (1 + β / 2) * (1 / 5)`, and `1 / 2 < 2 * (1 / 5)` all fail. -/
theorem erratum_sysII_compareNK_counterexample :
    let β : ℝ := 1 / 10
    let P := sysIICompareNKBall
    let v₅ : UnitInterval := ⟨1 / 5, by norm_num, by norm_num⟩
    let v₂ : UnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    IsOrderVertex systemIIMap 1 v₅ ∧ IsOrderVertex systemIIMap 1 v₂ ∧
      (β / 4) * Metric.diam P.toSet < 1 / (5 : ℝ) ∧
      ¬ (Metric.diam P.toSet < (β / 4) * (1 / (5 : ℝ))) ∧
      ¬ (1 / (2 : ℝ) < (1 + β / 2) * (1 / (5 : ℝ))) ∧
      ¬ (1 / (2 : ℝ) < 2 * (1 / (5 : ℝ))) := by
  have hP := isOrderVertex_sysIICompareNKBall_bounds.1
  have hdiam : Metric.diam sysIICompareNKBall.toSet = 9 / 20 := by
    rw [hP.diam_toSet, sysIICompareNKBall_def]
    norm_num
  refine ⟨?_, ?_, by rw [hdiam]; norm_num, by rw [hdiam]; norm_num, by norm_num, by norm_num⟩
  · simpa using isOrderVertex_systemIIMap_one_unit_inv (k := 5) (by omega)
  · simpa using isOrderVertex_systemIIMap_one_unit_inv (k := 2) le_rfl

/-- Counterexamples to the inverted `if / otherwise` branch of System II Statement 2 (`ih.2`,
`main-4.tex:380-383`) and the omitted `1 / 4` distortion factor at `main-4.tex:722`:
1. With `β = 1 / 5`, `ρ₀ = 1 / (4 * 10 ^ 12)`, valid `SysIIConstants (1 / 5) ρ₀` (`expK = 6`),
   Type-II ball `P = [1/2 ± ρ₀/2]`, and legal Bob move `Q = [1/2 + ρ₀/5, 1/2 + 2*ρ₀/5]`, there is a
   Type-II level (`0 < 1`) after the last Type-III level yet `diam (systemIIMap^[1] '' Q) < p.rho`.
2. On `P₂ = [51/100, 99/100]`, legal Bob move `Q₂ = [9/10, 99/100]` at `β₂ = 3 / 16` satisfies
   `diam (systemIIMap^[1] '' Q₂) < β₂ * diam (systemIIMap^[1] '' P₂)`. -/
theorem erratum_sysII_ih2_inverted_counterexample :
    let β : ℝ := 1 / 5
    let ρ₀ : ℝ := 1 / (4 * (10 : ℝ) ^ 12)
    (∃ p : SysIIConstants β ρ₀, p.rho = ρ₀ ∧
      let P : ClosedBall UnitInterval := ⟨⟨1 / 2, by norm_num, by norm_num⟩, ρ₀ / 2⟩
      let Q : ClosedBall UnitInterval :=
        ⟨⟨1 / 2 + 3 * ρ₀ / 10, by norm_num, by norm_num⟩, ρ₀ / 10⟩
      let v₁ : UnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
      2 * P.radius = p.rho ∧ IsInteriorBall P ∧ IsSysIITypeII β 0 P ∧
        IsLegalAbsBobMove β P ⟨v₁, β * P.radius⟩ Q ∧
        (∀ z ∈ Q.toSet, ¬ IsOrderVertex systemIIMap 1 z) ∧
        Metric.diam (systemIIMap^[1] '' Q.toSet) < p.rho) ∧
    (let P₂ : ClosedBall UnitInterval := ⟨⟨3 / 4, by norm_num, by norm_num⟩, 6 / 25⟩
     let Q₂ : ClosedBall UnitInterval := ⟨⟨189 / 200, by norm_num, by norm_num⟩, 9 / 200⟩
     let β₂ : ℝ := 3 / 16
     0 < β₂ ∧ β₂ < 1 / 3 ∧ IsInteriorBall P₂ ∧ IsInteriorBall Q₂ ∧
       (∀ z ∈ P₂.toSet, ¬ IsOrderVertex systemIIMap 1 z) ∧
       IsLegalAbsBobMove β₂ P₂ ⟨⟨51 / 100, by norm_num, by norm_num⟩, β₂ * P₂.radius⟩ Q₂ ∧
       Metric.diam (systemIIMap^[1] '' Q₂.toSet) <
         β₂ * Metric.diam (systemIIMap^[1] '' P₂.toSet)) := by
  let β : ℝ := 1 / 5; let ρ₀ : ℝ := 1 / (4 * (10 : ℝ) ^ 12)
  have hexp : 4 < β * ((1 / sysIIPsi) * sysIIPsi ^ (2 ^ 6 - 1)) * ρ₀ := by
    have hpsi2 : (2 : ℝ) ≤ sysIIPsi := two_lt_sysIIPsi.le
    have hpsi4 : sysIIPsi < 4 := by
      have h3 : √5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hsqrt_nn : 0 ≤ √5 := Real.sqrt_nonneg 5
      rw [sysIIPsi_def]; nlinarith
    have hpow : (2 : ℝ) ^ 63 ≤ sysIIPsi ^ (2 ^ 6 - 1) := by
      simpa using pow_le_pow_left₀ (by norm_num) hpsi2 63
    have h1 : (1 / 4 : ℝ) * (2 : ℝ) ^ 63 ≤ (1 / sysIIPsi) * sysIIPsi ^ (2 ^ 6 - 1) :=
      mul_le_mul (one_div_le_one_div_of_le sysIIPsi_pos hpsi4.le) hpow
        (by positivity) (by positivity)
    have hnum : (4 : ℝ) < β * ((1 / 4 : ℝ) * (2 : ℝ) ^ 63) * ρ₀ := by
      dsimp [β, ρ₀]; norm_num
    exact hnum.trans_le (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h1 (by positivity)) (by dsimp [ρ₀]; positivity))
  let p : SysIIConstants β ρ₀ := ⟨ρ₀, 6, by dsimp [ρ₀]; positivity, le_rfl,
    by dsimp [β, ρ₀]; norm_num, hexp⟩
  let P : ClosedBall UnitInterval := ⟨⟨1 / 2, by norm_num, by norm_num⟩, ρ₀ / 2⟩
  let Q : ClosedBall UnitInterval := ⟨⟨1 / 2 + 3 * ρ₀ / 10, by norm_num, by norm_num⟩, ρ₀ / 10⟩
  let v₁ : UnitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hIntP : IsInteriorBall P := by
    rw [isInteriorBall_iff, ballLeft_def, ballRight_def]; dsimp [P, ρ₀]; norm_num
  have hIntQ : IsInteriorBall Q := by
    rw [isInteriorBall_iff, ballLeft_def, ballRight_def]; dsimp [Q, ρ₀]; norm_num
  have hfreeP0 : ∀ z ∈ P.toSet, ¬ IsOrderVertex systemIIMap 0 z := fun z hz hv ↦ by
    rw [isOrderVertex_iff, Function.iterate_zero_apply, Subtype.ext_iff, coe_unitZero] at hv
    linarith [(hIntP.coe_mem_Ioo hz).1]
  have hv1_ord : IsOrderVertex systemIIMap 1 v₁ :=
    isOrderVertex_systemIIMap_one_unit_inv (k := 2) le_rfl
  have hv1_mem : v₁ ∈ P.toSet := ClosedBall.center_mem_toSet (by dsimp [P, ρ₀]; positivity)
  have huniqP1 : ∀ z ∈ P.toSet, IsOrderVertex systemIIMap 1 z → z = v₁ := fun z hz hv ↦ by
    obtain ⟨k, hk2, hzk⟩ := inv_nat_of_isOrderVertex_systemIIMap_one
      (hIntP.coe_mem_Ioo hz).1 (hIntP.coe_mem_Ioo hz).2 hv
    obtain ⟨hzL, -⟩ := mem_ball_toSet_iff.mp hz
    rw [ballLeft_def] at hzL
    have hkl : (1 : ℝ) / 3 < 1 / (k : ℝ) := by
      rw [hzk] at hzL
      have hballL : (1 : ℝ) / 3 < (P.center : ℝ) - P.radius := by dsimp [P, ρ₀]; norm_num
      exact lt_of_lt_of_le hballL hzL
    have hk_lt3 : k < 3 := by
      by_contra hge
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (by omega : 3 ≤ k)
      linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hk3]
    have hk2' : k = 2 := by omega
    rw [hk2', Nat.cast_two] at hzk; exact Subtype.ext hzk
  have hN_eq : sysIIRightmostDenom 0 P = 2 := by
    obtain ⟨hN2, hN_mem, hmin, _, _⟩ :=
      sysIIRightmostDenom_spec hIntP hfreeP0 ⟨v₁, hv1_mem, hv1_ord⟩
    have hv1_im : 1 / ((2 : ℕ) : ℝ) ∈ Set.Icc (sysIIImageLeft 0 P) (sysIIImageRight 0 P) := by
      have := (image_coe_iterate_systemIIMap hIntP hfreeP0).2.2.2.2.2
      rw [← this]; exact ⟨systemIIMap^[0] v₁, ⟨v₁, hv1_mem, rfl⟩, by simp [v₁]⟩
    exact Nat.le_antisymm (hmin 2 le_rfl hv1_im) hN2
  have hII : IsSysIITypeII β 0 P := by
    rw [isSysIITypeII_iff]
    refine ⟨hfreeP0, ⟨v₁, ⟨hv1_mem, hv1_ord⟩, fun z ⟨hz, hv⟩ ↦ huniqP1 z hz hv⟩, ?_⟩
    rw [Function.iterate_zero, Set.image_id, hIntP.diam_toSet, hN_eq]
    dsimp [P, β, ρ₀]; norm_num
  have hBob : IsLegalAbsBobMove β P ⟨v₁, β * P.radius⟩ Q := by
    refine ⟨by dsimp [Q, ρ₀]; norm_num, fun z hz ↦ ?_, by dsimp [P, Q, β, ρ₀]; norm_num⟩
    rw [mem_ball_toSet_iff, ballLeft_def, ballRight_def] at hz
    rw [Set.mem_sdiff, mem_ball_toSet_iff, ClosedBall.mem_toSet_iff, dist_unitInterval_eq,
      ballLeft_def, ballRight_def]
    dsimp [P, Q, v₁, β, ρ₀] at hz ⊢
    exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, fun hle ↦ by linarith [(abs_le.mp hle).2]⟩
  have hfreeQ1 : ∀ z ∈ Q.toSet, ¬ IsOrderVertex systemIIMap 1 z := fun z hz hv ↦ by
    obtain ⟨k, hk2, hzk⟩ := inv_nat_of_isOrderVertex_systemIIMap_one
      (hIntQ.coe_mem_Ioo hz).1 (hIntQ.coe_mem_Ioo hz).2 hv
    obtain ⟨hzL, -⟩ := mem_ball_toSet_iff.mp hz
    rw [ballLeft_def, hzk] at hzL
    have hlt_half : 1 / (k : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk2)
    have hhalf_lt : (1 : ℝ) / 2 < (Q.center : ℝ) - Q.radius := by dsimp [Q, ρ₀]; norm_num
    exact absurd (lt_of_lt_of_le hhalf_lt hzL) (not_lt.mpr hlt_half)
  have hdiamQ : Metric.diam (systemIIMap^[1] '' Q.toSet) < p.rho := by
    have hfreeQ0 : ∀ z ∈ Q.toSet, ¬ IsOrderVertex systemIIMap 0 z := fun z hz ↦
      hfreeP0 z (hBob.2.1.trans Set.sdiff_subset hz)
    have hd_eq := (diam_succ_eq_div_mul_on_vertexFree_ball (m := 0) hIntQ hfreeQ1).2.2
    obtain ⟨hevL, hevR⟩ := (image_coe_iterate_systemIIMap hIntQ hfreeQ0).2.2.2.1 Even.zero
    rw [Function.iterate_zero_apply, hIntQ.coe_leftUnit, ballLeft_def] at hevL
    rw [Function.iterate_zero_apply, hIntQ.coe_rightUnit, ballRight_def] at hevR
    rw [hd_eq, hevL, hevR]
    have hvu : (Q.center : ℝ) + Q.radius - ((Q.center : ℝ) - Q.radius) = ρ₀ / 5 := by
      dsimp [Q, ρ₀]; norm_num
    have hprod : 1 / 4 < ((Q.center : ℝ) - Q.radius) * ((Q.center : ℝ) + Q.radius) := by
      dsimp [Q, ρ₀]; norm_num
    rw [hvu, div_lt_iff₀ (by dsimp [Q, ρ₀]; norm_num)]
    have hρ0_pos : 0 < ρ₀ := by dsimp [ρ₀]; positivity
    dsimp [p]; nlinarith
  refine ⟨⟨p, rfl, by dsimp [P, p]; ring, hIntP, hII, hBob, hfreeQ1, hdiamQ⟩, ?_⟩
  let P₂ : ClosedBall UnitInterval := ⟨⟨3 / 4, by norm_num, by norm_num⟩, 6 / 25⟩
  let Q₂ : ClosedBall UnitInterval := ⟨⟨189 / 200, by norm_num, by norm_num⟩, 9 / 200⟩
  let β₂ : ℝ := 3 / 16
  have hIntP2 : IsInteriorBall P₂ := by
    rw [isInteriorBall_iff, ballLeft_def, ballRight_def]; norm_num [P₂]
  have hIntQ2 : IsInteriorBall Q₂ := by
    rw [isInteriorBall_iff, ballLeft_def, ballRight_def]; norm_num [Q₂]
  have hfreeP2_1 : ∀ z ∈ P₂.toSet, ¬ IsOrderVertex systemIIMap 1 z := fun z hz hv ↦ by
    obtain ⟨k, hk2, hzk⟩ := inv_nat_of_isOrderVertex_systemIIMap_one
      (hIntP2.coe_mem_Ioo hz).1 (hIntP2.coe_mem_Ioo hz).2 hv
    obtain ⟨hzL, -⟩ := mem_ball_toSet_iff.mp hz
    rw [ballLeft_def] at hzL
    have hlt_half : 1 / (k : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hk2)
    dsimp [P₂] at hzL; norm_num at hzL; linarith
  have hBob2 :
      IsLegalAbsBobMove β₂ P₂ ⟨⟨51 / 100, by norm_num, by norm_num⟩, β₂ * P₂.radius⟩ Q₂ := by
    refine ⟨by norm_num [Q₂], fun z hz ↦ ?_, by norm_num [P₂, Q₂, β₂]⟩
    rw [mem_ball_toSet_iff, ballLeft_def, ballRight_def] at hz
    rw [Set.mem_sdiff, mem_ball_toSet_iff, ClosedBall.mem_toSet_iff, dist_unitInterval_eq,
      ballLeft_def, ballRight_def]
    dsimp [P₂, Q₂, β₂] at hz ⊢
    exact ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, fun hle ↦ by linarith [(abs_le.mp hle).2]⟩
  have hfreeQ2_1 : ∀ z ∈ Q₂.toSet, ¬ IsOrderVertex systemIIMap 1 z := fun z hz ↦
    hfreeP2_1 z (hBob2.2.1.trans Set.sdiff_subset hz)
  have hfreeP2_0 : ∀ z ∈ P₂.toSet, ¬ IsOrderVertex systemIIMap 0 z := fun z hz hv ↦ by
    rw [isOrderVertex_iff, Function.iterate_zero_apply, Subtype.ext_iff, coe_unitZero] at hv
    linarith [(hIntP2.coe_mem_Ioo hz).1]
  have hfreeQ2_0 : ∀ z ∈ Q₂.toSet, ¬ IsOrderVertex systemIIMap 0 z := fun z hz ↦
    hfreeP2_0 z (hBob2.2.1.trans Set.sdiff_subset hz)
  have hdP2 : Metric.diam (systemIIMap^[1] '' P₂.toSet) = 1600 / 1683 := by
    have hd := (diam_succ_eq_div_mul_on_vertexFree_ball (m := 0) hIntP2 hfreeP2_1).2.2
    obtain ⟨hevL, hevR⟩ := (image_coe_iterate_systemIIMap hIntP2 hfreeP2_0).2.2.2.1 Even.zero
    rw [Function.iterate_zero_apply, hIntP2.coe_leftUnit, ballLeft_def] at hevL
    rw [Function.iterate_zero_apply, hIntP2.coe_rightUnit, ballRight_def] at hevR
    rw [hd, hevL, hevR]; norm_num [P₂]
  have hdQ2 : Metric.diam (systemIIMap^[1] '' Q₂.toSet) = 10 / 99 := by
    have hd := (diam_succ_eq_div_mul_on_vertexFree_ball (m := 0) hIntQ2 hfreeQ2_1).2.2
    obtain ⟨hevL, hevR⟩ := (image_coe_iterate_systemIIMap hIntQ2 hfreeQ2_0).2.2.2.1 Even.zero
    rw [Function.iterate_zero_apply, hIntQ2.coe_leftUnit, ballLeft_def] at hevL
    rw [Function.iterate_zero_apply, hIntQ2.coe_rightUnit, ballRight_def] at hevR
    rw [hd, hevL, hevR]; norm_num [Q₂]
  refine ⟨by norm_num, by norm_num, hIntP2, hIntQ2, hfreeP2_1, hBob2, ?_⟩
  rw [hdP2, hdQ2]; norm_num [β₂]

end Papers.arxiv_2512_04236

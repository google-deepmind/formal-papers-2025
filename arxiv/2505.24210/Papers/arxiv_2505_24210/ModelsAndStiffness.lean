module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Tan, Weizhen Wang, Andrea L.
   Bertozzi, Ernest K. Ryu, "STORK: Faster Diffusion And Flow Matching Sampling By Resolving
   Both Stiffness And Structure-Dependence", arXiv:2505.24210 (v2),
   https://arxiv.org/abs/2505.24210. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.GegenbauerStabilized

import PaperLib.NumericalAnalysis.TimeIntegration.ButcherSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Diffusion/Flow-Matching ODEs, Time-Augmentation Bridge, and Stiffness Errata

Foundational ODE formulations, classifier-free guidance, autonomous time-augmentation on `E × ℝ`,
the stiff decay ODE test problem, and literal source-formula discrepancy checks for STORK
(`arXiv:2505.24210v2`, `iclr2026_conference.tex`).

## Main declarations

* `Papers.«arxiv-2505.24210».dmDrift`, `Papers.«arxiv-2505.24210».dmRhs`,
  `Papers.«arxiv-2505.24210».dmDrift_eq_dmRhs`, `Papers.«arxiv-2505.24210».dmRhs_omitted_x_ne`,
  `Papers.«arxiv-2505.24210».cfgField`, `Papers.«arxiv-2505.24210».lipschitzWith_cfgField`:
  noise-based diffusion ODE drift, explicit-state right-hand side, and classifier-free guidance.
* `Papers.«arxiv-2505.24210».augmentField`,
  `Papers.«arxiv-2505.24210».lipschitzWith_augmentField`,
  `Papers.«arxiv-2505.24210».contDiff_augmentField`,
  `Papers.«arxiv-2505.24210».flowOfLipschitz_augmentField_snd`,
  `Papers.«arxiv-2505.24210».explicitStages_augmentField_fst`,
  `Papers.«arxiv-2505.24210».explicitStep_augmentField_fst`,
  `Papers.«arxiv-2505.24210».exists_norm_explicitStepNonauto_sub_flow_le`,
  `Papers.«arxiv-2505.24210».integralCurve_eq_flowOfLipschitz_augmentField`:
  autonomous time-augmentation bridge on `E × ℝ` lifting Butcher order bounds and ODE flows to
  non-autonomous vector fields.
* `Papers.«arxiv-2505.24210».stiffDecaySol`,
  `Papers.«arxiv-2505.24210».hasDerivAt_stiffDecaySol`:
  exact exponential solution to the stiff linear decay ODE `dx / dt = -20 * x`, `x(0) = 1`.
* `Papers.«arxiv-2505.24210».eulerStabilityRegion_eq_closedBall`,
  `Papers.«arxiv-2505.24210».not_eulerStabilityRegion_eq_ball_one`,
  `Papers.«arxiv-2505.24210».literalRkg2B`,
  `Papers.«arxiv-2505.24210».literalRkg2B_zero_denom_eq_zero`,
  `Papers.«arxiv-2505.24210».literalRkg2MuTwo_undefined`,
  `Papers.«arxiv-2505.24210».rkg2Mu_two_eq`,
  `Papers.«arxiv-2505.24210».literalAlg2Stage1`,
  `Papers.«arxiv-2505.24210».literalAlg2Stage1_ne_rkg2Stages_four`,
  `Papers.«arxiv-2505.24210».hasDerivAt_literalAlg2Step_four`:
  formalization of Euler's absolute-stability center discrepancy and the literal RKG2 `b₀, b₁` and
  Algorithm 2 `μ₁` vs `μ̃₁` discrepancies.

## Source correspondence (`arXiv:2505.24210v2`, `iclr2026_conference.tex`)

* Section 2 (`eqn:backward_ODE`, `eqn:flow_matching_ODE`, CFG): `dmDrift`, `cfgField`,
  `cfgField_ne_uncond`, `lipschitzWith_cfgField`, `augmentField`.
* Section 3.1 (`eqn:rkg2`) and Appendix E (`alg:SRK_sampling_2`, Algorithm 1 in `v2`):
  `literalRkg2B`, `literalRkg2B_zero_denom_eq_zero`, `literalRkg2MuTwo_undefined`,
  `literalAlg2Stage1`, `literalAlg2Step`, `hasDerivAt_literalAlg2Step_four`.
* Appendix B (`app:stiffness`, `eqn:stiff_ODE`, `eqn:test_problem`): `stiffDecaySol`,
  `hasDerivAt_stiffDecaySol`, `eulerStabilityRegion_eq_closedBall`,
  `not_eulerStabilityRegion_eq_ball_one`.
* Initial `v1` preprint Appendix D (`F(ε, t)` shorthand, removed in `v2`): `dmRhs`,
  `dmRhs_omitted_x_ne`. See `README.md` (`## Formalization Notes`) for details.
-/

public section

namespace Papers.arxiv_2505_24210

open scoped NNReal

/-! ### Diffusion Model & Flow Matching ODEs and Classifier-Free Guidance -/

/-- Reverse-time probability-flow ODE drift for a noise-predicting diffusion model:
`f t • x + (g t ^ 2 / (2 * σ t)) • ε x t`. -/
noncomputable def dmDrift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g σ : ℝ → ℝ) (ε : E → ℝ → E) (x : E) (t : ℝ) : E :=
  f t • x + (g t ^ 2 / (2 * σ t)) • ε x t

/-- Definitional unfolding of `dmDrift`. -/
lemma dmDrift_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g σ : ℝ → ℝ) (ε : E → ℝ → E) (x : E) (t : ℝ) :
    dmDrift f g σ ε x t = f t • x + (g t ^ 2 / (2 * σ t)) • ε x t := by rfl

/-- Evaluation formula for `dmDrift`. -/
@[simp, grind =]
lemma dmDrift_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g σ : ℝ → ℝ) (ε : E → ℝ → E) (x : E) (t : ℝ) :
    dmDrift f g σ ε x t = f t • x + (g t ^ 2 / (2 * σ t)) • ε x t := by rfl

/-- Explicit-state right-hand side `f t • x + (g t ^ 2 / (2 * σ t)) • epsVal` for the
noise-based diffusion ODE, repairing the omitted `x` argument in `F(ε, t)`. -/
noncomputable def dmRhs {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g σ : ℝ → ℝ) (epsVal x : E) (t : ℝ) : E :=
  f t • x + (g t ^ 2 / (2 * σ t)) • epsVal

/-- Definitional unfolding of `dmRhs`. -/
lemma dmRhs_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g σ : ℝ → ℝ) (epsVal x : E) (t : ℝ) :
    dmRhs f g σ epsVal x t = f t • x + (g t ^ 2 / (2 * σ t)) • epsVal := by rfl

/-- Evaluation formula for `dmRhs`. -/
@[simp, grind =]
lemma dmRhs_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g σ : ℝ → ℝ) (epsVal x : E) (t : ℝ) :
    dmRhs f g σ epsVal x t = f t • x + (g t ^ 2 / (2 * σ t)) • epsVal := by rfl

/-- Relationship between `dmDrift` and `dmRhs`: `dmDrift f g σ ε x t = dmRhs f g σ (ε x t) x t`. -/
theorem dmDrift_eq_dmRhs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g σ : ℝ → ℝ) (ε : E → ℝ → E) (x : E) (t : ℝ) :
    dmDrift f g σ ε x t = dmRhs f g σ (ε x t) x t := by rfl

/-- Whenever `f t • x ≠ 0`, `dmRhs f g σ e x t` genuinely depends on `x` and differs from the
pure noise-scaled term `(g t ^ 2 / (2 * σ t)) • e`. -/
theorem dmRhs_omitted_x_ne {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f g σ : ℝ → ℝ) (e x : E) (t : ℝ) (hx : f t • x ≠ 0) :
    dmRhs f g σ e x t ≠ (g t ^ 2 / (2 * σ t)) • e := by
  rw [dmRhs_apply]
  intro h
  exact hx (add_eq_right.mp h)

/-- Classifier-free guidance (CFG) field `scale • uCond x t c + (1 - scale) • uUncond x t`
combining conditional and unconditional diffusion noise or flow-matching velocity fields. -/
def cfgField {E C : Type*} [AddCommGroup E] [Module ℝ E]
    (scale : ℝ) (uCond : E → ℝ → C → E) (uUncond : E → ℝ → E)
    (x : E) (t : ℝ) (c : C) : E :=
  scale • uCond x t c + (1 - scale) • uUncond x t

/-- Definitional unfolding of `cfgField`. -/
lemma cfgField_def {E C : Type*} [AddCommGroup E] [Module ℝ E]
    (scale : ℝ) (uCond : E → ℝ → C → E) (uUncond : E → ℝ → E)
    (x : E) (t : ℝ) (c : C) :
    cfgField scale uCond uUncond x t c =
      scale • uCond x t c + (1 - scale) • uUncond x t := by rfl

/-- Evaluation formula for `cfgField`. -/
@[grind =]
lemma cfgField_apply {E C : Type*} [AddCommGroup E] [Module ℝ E]
    (scale : ℝ) (uCond : E → ℝ → C → E) (uUncond : E → ℝ → E)
    (x : E) (t : ℝ) (c : C) :
    cfgField scale uCond uUncond x t c =
      scale • uCond x t c + (1 - scale) • uUncond x t := by rfl

/-- At guidance scale `0`, `cfgField` reduces to the unconditional field `uUncond`. -/
@[simp, grind =]
lemma cfgField_zero {E C : Type*} [AddCommGroup E] [Module ℝ E]
    (uCond : E → ℝ → C → E) (uUncond : E → ℝ → E) (x : E) (t : ℝ) (c : C) :
    cfgField 0 uCond uUncond x t c = uUncond x t := by
  simp [cfgField_apply]

/-- At guidance scale `1`, `cfgField` reduces to the conditional field `uCond`. -/
@[simp, grind =]
lemma cfgField_one {E C : Type*} [AddCommGroup E] [Module ℝ E]
    (uCond : E → ℝ → C → E) (uUncond : E → ℝ → E) (x : E) (t : ℝ) (c : C) :
    cfgField 1 uCond uUncond x t c = uCond x t c := by
  simp [cfgField_apply]

/-- When `scale ≠ 0` and `uCond x t c ≠ uUncond x t`, classifier-free guidance differs from
the pure unconditional evaluation `uUncond x t` (noting `iclr2026_conference.tex:451` prints
`ε(x_t, t, ∅)` where `ε̃(x_t, t, c)` from `iclr2026_conference.tex:448` is intended). -/
lemma cfgField_ne_uncond {E C : Type*} [AddCommGroup E] [Module ℝ E]
    {scale : ℝ} {uCond : E → ℝ → C → E} {uUncond : E → ℝ → E} {x : E} {t : ℝ} {c : C}
    (hs : scale ≠ 0) (hne : uCond x t c ≠ uUncond x t) :
    cfgField scale uCond uUncond x t c ≠ uUncond x t := by
  intro h
  have h0 : scale • (uCond x t c - uUncond x t) = 0 := by
    rw [cfgField_apply, sub_smul, one_smul] at h
    have h' := congrArg (· - uUncond x t) h
    rw [sub_self] at h'
    rw [← h', smul_sub]
    abel
  rcases smul_eq_zero.mp h0 with hzero | hzero
  · exact hs hzero
  · exact hne (sub_eq_zero.mp hzero)

/-- Spatial Lipschitz constant for classifier-free guidance: if `uCond · t c` is `K₁`-Lipschitz
and `uUncond · t` is `K₂`-Lipschitz, then `cfgField scale uCond uUncond · t c` is
`(|scale| * K₁ + |1 - scale| * K₂)`-Lipschitz. -/
theorem lipschitzWith_cfgField {E C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {scale : ℝ} {uCond : E → ℝ → C → E} {uUncond : E → ℝ → E} {t : ℝ} {c : C}
    {K₁ K₂ : ℝ≥0}
    (h₁ : LipschitzWith K₁ (fun x ↦ uCond x t c))
    (h₂ : LipschitzWith K₂ (fun x ↦ uUncond x t)) :
    LipschitzWith
      (⟨|scale|, abs_nonneg scale⟩ * K₁ + ⟨|1 - scale|, abs_nonneg (1 - scale)⟩ * K₂)
      (fun x ↦ cfgField scale uCond uUncond x t c) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, cfgField_apply, cfgField_apply]
  have hsplit :
      (scale • uCond x t c + (1 - scale) • uUncond x t) -
        (scale • uCond y t c + (1 - scale) • uUncond y t) =
      scale • (uCond x t c - uCond y t c) +
        (1 - scale) • (uUncond x t - uUncond y t) := by
    simp only [smul_sub]
    abel
  have htri :
      ‖(scale • uCond x t c + (1 - scale) • uUncond x t) -
          (scale • uCond y t c + (1 - scale) • uUncond y t)‖ ≤
        |scale| * ‖uCond x t c - uCond y t c‖ +
          |1 - scale| * ‖uUncond x t - uUncond y t‖ := by
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul, Real.norm_eq_abs, le_refl]
  have hlip₁ : ‖uCond x t c - uCond y t c‖ ≤ (K₁ : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using h₁.dist_le_mul x y
  have hlip₂ : ‖uUncond x t - uUncond y t‖ ≤ (K₂ : ℝ) * ‖x - y‖ := by
    simpa [dist_eq_norm] using h₂.dist_le_mul x y
  have hbound :
      ‖(scale • uCond x t c + (1 - scale) • uUncond x t) -
          (scale • uCond y t c + (1 - scale) • uUncond y t)‖ ≤
        (|scale| * (K₁ : ℝ) + |1 - scale| * (K₂ : ℝ)) * ‖x - y‖ := by
    calc
      ‖(scale • uCond x t c + (1 - scale) • uUncond x t) -
          (scale • uCond y t c + (1 - scale) • uUncond y t)‖
          ≤ |scale| * ‖uCond x t c - uCond y t c‖ +
              |1 - scale| * ‖uUncond x t - uUncond y t‖ := htri
      _ ≤ |scale| * ((K₁ : ℝ) * ‖x - y‖) +
            |1 - scale| * ((K₂ : ℝ) * ‖x - y‖) :=
          add_le_add (mul_le_mul_of_nonneg_left hlip₁ (abs_nonneg scale))
            (mul_le_mul_of_nonneg_left hlip₂ (abs_nonneg (1 - scale)))
      _ = (|scale| * (K₁ : ℝ) + |1 - scale| * (K₂ : ℝ)) * ‖x - y‖ := by ring
  exact hbound

/-! ### Autonomous Time-Augmentation Bridge on `E × ℝ` -/

/-- Autonomous time-augmentation of a non-autonomous vector field `v : ℝ → E → E` on `E × ℝ`:
`(x, t) ↦ (v t x, 1)`. -/
def augmentField {E : Type*} (v : ℝ → E → E) : E × ℝ → E × ℝ :=
  fun p ↦ (v p.2 p.1, 1)

/-- Definitional unfolding of `augmentField`. -/
lemma augmentField_def {E : Type*} (v : ℝ → E → E) :
    augmentField v = fun p ↦ (v p.2 p.1, 1) := by rfl

/-- Evaluation formula for `augmentField`. -/
@[simp, grind =]
lemma augmentField_apply {E : Type*} (v : ℝ → E → E) (p : E × ℝ) :
    augmentField v p = (v p.2 p.1, 1) := by rfl

/-- Global Lipschitz preservation under time augmentation: if `Function.uncurry v` is
`K`-Lipschitz on `ℝ × E`, then `augmentField v` is `(max K 1)`-Lipschitz on `E × ℝ`. -/
theorem lipschitzWith_augmentField {E : Type*} [PseudoMetricSpace E]
    {v : ℝ → E → E} {K : ℝ≥0} (hv : LipschitzWith K (Function.uncurry v)) :
    LipschitzWith (max K 1) (augmentField v) := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [augmentField_apply, augmentField_apply, Prod.dist_eq, Prod.dist_eq, dist_self,
    max_eq_left dist_nonneg]
  have hlip : dist (v p.2 p.1) (v q.2 q.1) ≤
      (K : ℝ) * dist (p.2, p.1) (q.2, q.1) := by
    simpa [Function.uncurry_apply_pair] using hv.dist_le_mul (p.2, p.1) (q.2, q.1)
  have hswap : dist (p.2, p.1) (q.2, q.1) = max (dist p.1 q.1) (dist p.2 q.2) := by
    rw [Prod.dist_eq, max_comm]
  rw [hswap] at hlip
  exact hlip.trans (mul_le_mul_of_nonneg_right
    (NNReal.coe_le_coe.mpr (le_max_left K 1)) (le_max_of_le_right dist_nonneg))

/-- Smoothness preservation under time augmentation: if `Function.uncurry v` is `C^m` on `ℝ × E`,
then `augmentField v` is `C^m` on `E × ℝ`. -/
theorem contDiff_augmentField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E → E} {m : WithTop ℕ∞} (hv : ContDiff ℝ m (Function.uncurry v)) :
    ContDiff ℝ m (augmentField v) := by
  have hcomp : ContDiff ℝ m (fun p : E × ℝ ↦ Function.uncurry v (p.2, p.1)) :=
    hv.comp (contDiff_snd.prodMk contDiff_fst)
  exact hcomp.prodMk contDiff_const

/-- The time component of `TauCeti.flowOfLipschitz (augmentField v) haug τ (x₀, t₀)` advances
linearly as `t₀ + τ`. -/
theorem flowOfLipschitz_augmentField_snd {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : ℝ → E → E} {K : ℝ≥0}
    (haug : LipschitzWith K (augmentField v)) (τ : ℝ) (x₀ : E) (t₀ : ℝ) :
    (TauCeti.flowOfLipschitz (augmentField v) haug τ (x₀, t₀)).2 = t₀ + τ := by
  let g : ℝ → ℝ :=
    fun s ↦ (TauCeti.flowOfLipschitz (augmentField v) haug s (x₀, t₀)).2 - (t₀ + s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hflow := TauCeti.hasDerivAt_flowOfLipschitz haug (x₀, t₀) s
    have hsnd := ((ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp_hasDerivAt s hflow).congr_deriv
      (by simp [augmentField_apply] :
        (ContinuousLinearMap.snd ℝ E ℝ) (augmentField v
          (TauCeti.flowOfLipschitz (augmentField v) haug s (x₀, t₀))) = 1)
    have hlin : HasDerivAt (fun r : ℝ ↦ t₀ + r) 1 s := by
      simpa using (hasDerivAt_id' s).const_add t₀
    exact (hsnd.fun_sub hlin).congr_deriv (sub_self 1)
  have hconst : g τ = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) τ 0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hconst
  exact sub_eq_zero.mp hconst

/-- For an explicit, node-consistent Butcher tableau `T`, the time coordinate of stage `i` under
`augmentField v` equals `t₀ + h * T.nodes i`. -/
theorem explicitStages_augmentField_snd {s : ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {T : ButcherTableau s} (hT : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (v : ℝ → E → E) (t₀ h : ℝ) (x₀ : E) (i : Fin s) :
    (T.explicitStages (augmentField v) h (x₀, t₀) i).2 = t₀ + h * T.nodes i := by
  rw [ButcherTableau.explicitStages_apply, Prod.snd_add, Prod.smul_snd, smul_eq_mul, Prod.snd_sum]
  have hsum :
      (∑ j : Fin s,
        (if j.1 < i.1 then
          T.matrix i j • augmentField v (T.explicitStages (augmentField v) h (x₀, t₀) j)
        else 0).2) = ∑ j : Fin s, T.matrix i j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < i.1
    · simp [hj, augmentField_apply]
    · have hij : i ≤ j := Fin.le_def.mpr (Nat.le_of_not_lt hj)
      simp [hj, (ButcherTableau.isExplicit_iff.mp hT) i j hij]
  rw [hsum, ← ButcherTableau.isNodeConsistent_iff.mp hnc i]

/-- For an explicit, node-consistent Butcher tableau `T`, the state coordinate of stage `i` under
`augmentField v` coincides with `T.explicitStagesNonauto v t₀ h x₀ i`. -/
theorem explicitStages_augmentField_fst {s : ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {T : ButcherTableau s} (hT : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (v : ℝ → E → E) (t₀ h : ℝ) (x₀ : E) (i : Fin s) :
    (T.explicitStages (augmentField v) h (x₀, t₀) i).1 =
      T.explicitStagesNonauto v t₀ h x₀ i := by
  suffices hrec : ∀ k : ℕ, ∀ m : Fin s, m.1 = k →
      (T.explicitStages (augmentField v) h (x₀, t₀) m).1 =
        T.explicitStagesNonauto v t₀ h x₀ m from hrec i.1 i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro m hm
    rw [ButcherTableau.explicitStages_apply, ButcherTableau.explicitStagesNonauto_apply,
      Prod.fst_add, Prod.smul_fst, Prod.fst_sum]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < m.1
    · have ihj := ih j.1 (hm ▸ hj) j rfl
      have hsnd := explicitStages_augmentField_snd hT hnc v t₀ h x₀ j
      simp [hj, augmentField_apply, ihj, hsnd]
    · simp [hj]

/-- For an explicit, node-consistent Butcher tableau `T`, the state coordinate of
`T.explicitStep (augmentField v) h (x₀, t₀)` coincides with `T.explicitStepNonauto v t₀ h x₀`. -/
theorem explicitStep_augmentField_fst {s : ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] {T : ButcherTableau s} (hT : T.IsExplicit) (hnc : T.IsNodeConsistent)
    (v : ℝ → E → E) (t₀ h : ℝ) (x₀ : E) :
    (T.explicitStep (augmentField v) h (x₀, t₀)).1 =
      T.explicitStepNonauto v t₀ h x₀ := by
  rw [ButcherTableau.explicitStep_eq_add_smul, ButcherTableau.explicitStepNonauto_eq_add_smul,
    Prod.fst_add, Prod.smul_fst, Prod.fst_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Prod.smul_fst, augmentField_apply, explicitStages_augmentField_snd hT hnc v t₀ h x₀ i,
    explicitStages_augmentField_fst hT hnc v t₀ h x₀ i]

/-- Non-autonomous forward Butcher order theorem on closed balls: for an explicit, node-consistent
`p`-th order tableau `T` and a globally Lipschitz `C^{p+1}` field `v`, the local error between
`T.explicitStepNonauto` and the augmented autonomous flow is `O(|h|^{p+1})` uniformly on
`closedBall x₀ R × closedBall t₀ R`. -/
theorem exists_norm_explicitStepNonauto_sub_flow_le {s : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    {T : ButcherTableau s} (hT : T.IsExplicit) (hnc : T.IsNodeConsistent) {p : ℕ}
    (hord : T.IsOrder p) {v : ℝ → E → E} {K : ℝ≥0}
    (hv : LipschitzWith K (Function.uncurry v))
    (hv_cd : ContDiff ℝ (p + 1) (Function.uncurry v))
    (x₀ : E) (t₀ : ℝ) {R h₀ : ℝ} (hR : 0 ≤ R) (hh₀ : 0 < h₀) :
    ∃ C ≥ 0, ∀ y ∈ Metric.closedBall x₀ R, ∀ t ∈ Metric.closedBall t₀ R, ∀ h : ℝ, |h| ≤ h₀ →
      ‖T.explicitStepNonauto v t h y -
          (TauCeti.flowOfLipschitz (augmentField v)
            (lipschitzWith_augmentField hv) h (y, t)).1‖ ≤
        C * |h| ^ (p + 1) := by
  obtain ⟨C, hC_nn, hbd⟩ :=
    T.exists_norm_explicitStep_sub_flowOfLipschitz_le_of_isOrder hT hord
      (lipschitzWith_augmentField hv) (contDiff_augmentField hv_cd) (x₀, t₀) hR hh₀
  refine ⟨C, hC_nn, fun y hy t ht h hh ↦ ?_⟩
  have hmem : (y, t) ∈ Metric.closedBall (x₀, t₀) R := by
    rw [Metric.mem_closedBall, Prod.dist_eq]
    exact max_le (Metric.mem_closedBall.mp hy) (Metric.mem_closedBall.mp ht)
  have hstep := hbd (y, t) hmem h hh
  have hfst :
      ‖(T.explicitStep (augmentField v) h (y, t) -
          TauCeti.flowOfLipschitz (augmentField v) (lipschitzWith_augmentField hv) h (y, t)).1‖ ≤
        ‖T.explicitStep (augmentField v) h (y, t) -
          TauCeti.flowOfLipschitz (augmentField v) (lipschitzWith_augmentField hv) h (y, t)‖ :=
    norm_fst_le _
  rw [Prod.fst_sub, explicitStep_augmentField_fst hT hnc v t h y] at hfst
  exact hfst.trans hstep

/-- Integral curve characterization via time augmentation: any global solution `x : ℝ → E` of
`HasDerivAt x (v t (x t)) t` agrees with the state component of the augmented autonomous flow
from any initial time `t₀`. -/
theorem integralCurve_eq_flowOfLipschitz_augmentField {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {v : ℝ → E → E} {K : ℝ≥0}
    (haug : LipschitzWith K (augmentField v)) {x : ℝ → E}
    (hx : ∀ t : ℝ, HasDerivAt x (v t (x t)) t) (t₀ t : ℝ) :
    x t = (TauCeti.flowOfLipschitz (augmentField v) haug (t - t₀) (x t₀, t₀)).1 := by
  let γ : ℝ → E × ℝ := fun τ ↦ (x (t₀ + τ), t₀ + τ)
  have hγ : ∀ τ : ℝ, HasDerivAt γ (augmentField v (γ τ)) τ := fun τ ↦ by
    have hshift : HasDerivAt (fun s : ℝ ↦ t₀ + s) 1 τ := by
      simpa using (hasDerivAt_id' τ).const_add t₀
    have hx' : HasDerivAt (fun s : ℝ ↦ x (t₀ + s)) (v (t₀ + τ) (x (t₀ + τ))) τ := by
      simpa [Function.comp_def, one_smul] using (hx (t₀ + τ)).scomp τ hshift
    exact hx'.prodMk hshift
  have heq := congrArg Prod.fst (TauCeti.eq_flowOfLipschitz haug hγ (t - t₀))
  simpa [γ, add_sub_cancel] using heq

/-! ### Appendix A Stiffness Test ODE and Errata 1–2 -/

/-- Exact exponential solution `x(t) = exp (-20 * t)` to the stiff linear decay ODE
`dx / dt = -20 * x`, `x(0) = 1`. -/
noncomputable def stiffDecaySol (t : ℝ) : ℝ :=
  Real.exp (-20 * t)

/-- Definitional unfolding of `stiffDecaySol`. -/
lemma stiffDecaySol_def (t : ℝ) : stiffDecaySol t = Real.exp (-20 * t) := by rfl

/-- Evaluation formula for `stiffDecaySol`. -/
@[grind =]
lemma stiffDecaySol_apply (t : ℝ) : stiffDecaySol t = Real.exp (-20 * t) := by rfl

/-- Initial value `stiffDecaySol 0 = 1`. -/
@[simp, grind =]
theorem stiffDecaySol_zero : stiffDecaySol 0 = 1 := by
  simp [stiffDecaySol_apply]

/-- Derivative identity `HasDerivAt stiffDecaySol (-20 * stiffDecaySol t) t`. -/
theorem hasDerivAt_stiffDecaySol (t : ℝ) :
    HasDerivAt stiffDecaySol (-20 * stiffDecaySol t) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -20 * s) (-20) t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-20 : ℝ)
  exact ((Real.hasDerivAt_exp (-20 * t)).comp t hlin).congr_deriv (by
    simp [stiffDecaySol_apply, mul_comm])

/-- Uniqueness for the stiff decay initial-value problem: any `y : ℝ → ℝ` satisfying
`y'(t) = -20 * y(t)` and `y(0) = 1` coincides with `stiffDecaySol`. -/
theorem stiffDecaySol_unique {y : ℝ → ℝ} (hy : ∀ t : ℝ, HasDerivAt y (-20 * y t) t)
    (hy0 : y 0 = 1) (t : ℝ) : y t = stiffDecaySol t := by
  let g : ℝ → ℝ := fun s ↦ y s * Real.exp (20 * s)
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ 20 * r) 20 s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul (20 : ℝ)
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (20 * r)) (Real.exp (20 * s) * 20) s :=
      (Real.hasDerivAt_exp (20 * s)).comp s hlin
    exact ((hy s).mul hexp).congr_deriv (by ring)
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt) (fun s ↦ (hg s).deriv) t 0
  have hg0 : g 0 = 1 := by simp [g, hy0]
  rw [hg0] at hconst
  have hmul : y t * Real.exp (20 * t) = 1 := hconst
  calc
    y t = (y t * Real.exp (20 * t)) * Real.exp (-20 * t) := by
          rw [mul_assoc, ← Real.exp_add]
          simp
    _ = stiffDecaySol t := by rw [hmul, one_mul, stiffDecaySol_apply]

/-- **Erratum 1 (`iclr2026_conference.tex:875`)**: Forward Euler's closed stability region for
`R(z) = 1 + z` is `Metric.closedBall (-1 : ℂ) 1` centered at `-1`, and
`{z : ℂ | ‖(1 : ℂ) + z‖ < 1}` is `Metric.ball (-1 : ℂ) 1`. -/
theorem eulerStabilityRegion_eq_closedBall :
    Dahlquist.stabilityRegion (fun z : ℂ ↦ 1 + z) = Metric.closedBall (-1 : ℂ) 1 ∧
      {z : ℂ | ‖(1 : ℂ) + z‖ < 1} = Metric.ball (-1 : ℂ) 1 := by
  constructor
  · ext z
    simp [Dahlquist.mem_stabilityRegion_iff, Metric.mem_closedBall, Complex.dist_eq, sub_neg_eq_add,
      add_comm]
  · ext z
    simp [Metric.mem_ball, Complex.dist_eq, sub_neg_eq_add, add_comm]

/-- **Erratum 1 refutation (`iclr2026_conference.tex:875`)**: `{z : ℂ | ‖(1 : ℂ) + z‖ < 1}` is NOT
`Metric.ball (1 : ℂ) 1`, witnessed by `(1 : ℂ) ∈ Metric.ball 1 1` with `‖(1 : ℂ) + 1‖ = 2`. -/
theorem not_eulerStabilityRegion_eq_ball_one :
    ¬ ({z : ℂ | ‖(1 : ℂ) + z‖ < 1} = Metric.ball (1 : ℂ) 1) := by
  intro heq
  have hmem : (1 : ℂ) ∈ Metric.ball (1 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  rw [← heq] at hmem
  have hnorm : ‖(1 : ℂ) + 1‖ = 2 := by
    rw [show (1 : ℂ) + 1 = (2 : ℝ) by norm_num, Complex.norm_real]
    norm_num
  linarith [Set.mem_ofPred_eq.mp hmem]

/-- **Erratum 2a (`iclr2026_conference.tex:569,914`)**: literal formula for the RKG2 coefficient
`b_j` from the paper without the boundary convention `b₀ = b₁ = b₂ = 1 / 15`. -/
noncomputable def literalRkg2B (j : ℕ) : ℝ :=
  4 * ((j : ℝ) - 1) * ((j : ℝ) + 4) /
    (3 * (j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3))

/-- Definitional unfolding of `literalRkg2B`. -/
lemma literalRkg2B_def (j : ℕ) :
    literalRkg2B j =
      4 * ((j : ℝ) - 1) * ((j : ℝ) + 4) /
        (3 * (j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3)) := by rfl

/-- Evaluation formula for `literalRkg2B`. -/
@[grind =]
lemma literalRkg2B_apply (j : ℕ) :
    literalRkg2B j =
      4 * ((j : ℝ) - 1) * ((j : ℝ) + 4) /
        (3 * (j : ℝ) * ((j : ℝ) + 1) * ((j : ℝ) + 2) * ((j : ℝ) + 3)) := by rfl

/-- At `j = 0`, the denominator of `literalRkg2B 0` vanishes while the numerator equals `-16`,
so no real quotient exists for `b₀` without a boundary convention (`NumericalAnalysis.rkg2B 0
= 1 / 15`). -/
theorem literalRkg2B_zero_denom_eq_zero :
    (3 * ((0 : ℕ) : ℝ) * ((0 : ℕ) + 1) * ((0 : ℕ) + 2) * ((0 : ℕ) + 3) = 0) ∧
      (4 * (((0 : ℕ) : ℝ) - 1) * ((0 : ℕ) + 4) = -16) ∧
      (¬ ∃ q : ℝ,
        (3 * ((0 : ℕ) : ℝ) * ((0 : ℕ) + 1) * ((0 : ℕ) + 2) * ((0 : ℕ) + 3)) * q =
          4 * (((0 : ℕ) : ℝ) - 1) * ((0 : ℕ) + 4)) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rintro ⟨q, hq⟩
  norm_num at hq

/-- Literal `b₁` vanishes due to `(1 - 1) = 0`, whereas `NumericalAnalysis.rkg2B 1 = 1 / 15`. -/
@[simp, grind =]
theorem literalRkg2B_one : literalRkg2B 1 = 0 := by
  simp [literalRkg2B_apply]

/-- At `j = 2`, `literalRkg2B 2 = 1 / 15`. -/
@[simp, grind =]
theorem literalRkg2B_two : literalRkg2B 2 = 1 / 15 := by
  rw [literalRkg2B_apply]
  norm_num

/-- Because `literalRkg2B 1 = 0` while `literalRkg2B 2 = 1 / 15 ≠ 0`, neither `b₂ / b₁` nor
`μ₂ = (5 / 2) * (b₂ / b₁)` admits a real quotient under `literalRkg2B` (whereas the repaired
boundary convention gives `NumericalAnalysis.rkg2Mu 2 = 5 / 2`). -/
theorem literalRkg2MuTwo_undefined :
    literalRkg2B 1 = 0 ∧
      literalRkg2B 2 = 1 / 15 ∧
      literalRkg2B 2 ≠ 0 ∧
      (¬ ∃ q : ℝ, literalRkg2B 1 * q = literalRkg2B 2) ∧
      (¬ ∃ μ : ℝ, μ * literalRkg2B 1 = (5 / 2 : ℝ) * literalRkg2B 2) := by
  refine ⟨literalRkg2B_one, literalRkg2B_two, by rw [literalRkg2B_two]; norm_num, ?_, ?_⟩
  · rintro ⟨q, hq⟩
    rw [literalRkg2B_one, literalRkg2B_two, zero_mul] at hq
    norm_num at hq
  · rintro ⟨μ, hμ⟩
    rw [literalRkg2B_one, literalRkg2B_two, mul_zero] at hμ
    norm_num at hμ

/-- Exact value `NumericalAnalysis.rkg2Mu 2 = 5 / 2` (from `rkg2B 1 = rkg2B 2 = 1 / 15`),
contrasted with the undefined `b₁ = 0` singularity in `literalRkg2B`. -/
theorem rkg2Mu_two_eq :
    NumericalAnalysis.rkg2Mu 2 = 5 / 2 ∧
      NumericalAnalysis.rkg2B 1 = 1 / 15 ∧
      literalRkg2B 1 = 0 ∧
      ¬ ∃ μ : ℝ, μ * literalRkg2B 1 = (5 / 2 : ℝ) * literalRkg2B 2 := by
  have hmu2 : NumericalAnalysis.rkg2Mu 2 = 5 / 2 := by
    rw [NumericalAnalysis.rkg2Mu_of_two_le le_rfl, NumericalAnalysis.rkg2B_two,
      show 2 - 1 = 1 by rfl, NumericalAnalysis.rkg2B_one]
    norm_num
  exact ⟨hmu2, NumericalAnalysis.rkg2B_one, literalRkg2MuTwo_undefined.1,
    literalRkg2MuTwo_undefined.2.2.2.2⟩

/-- **Erratum 2b (`iclr2026_conference.tex:990`)**: literal stage-1 update from Algorithm 1
(`STORK-2`), using `NumericalAnalysis.rkg2Mu 1` in place of `NumericalAnalysis.rkg2MuTilde s 1`. -/
noncomputable def literalAlg2Stage1 {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) : E :=
  y₀ - (h * NumericalAnalysis.rkg2Mu 1) • v t₀ y₀

/-- Definitional unfolding of `literalAlg2Stage1`. -/
lemma literalAlg2Stage1_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    literalAlg2Stage1 v t₀ h y₀ = y₀ - (h * NumericalAnalysis.rkg2Mu 1) • v t₀ y₀ := by rfl

/-- Evaluation formula for `literalAlg2Stage1`. -/
@[simp, grind =]
lemma literalAlg2Stage1_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    literalAlg2Stage1 v t₀ h y₀ = y₀ - (h * NumericalAnalysis.rkg2Mu 1) • v t₀ y₀ := by rfl

/-- Literal Algorithm 2 stage recursion obtained by substituting `literalAlg2Stage1` at stage `1`
into the three-term RKG2 stage recurrence for `dx/dt = -v(x, t)`. -/
noncomputable def literalAlg2Stages {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (v : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) : ℕ → E
  | 0 => y₀
  | 1 => literalAlg2Stage1 v t₀ h y₀
  | j + 2 =>
      let Y1 := literalAlg2Stages s v t₀ h y₀ (j + 1)
      let Y0 := literalAlg2Stages s v t₀ h y₀ j
      NumericalAnalysis.rkg2Mu (j + 2) • Y1 + NumericalAnalysis.rkg2Nu (j + 2) • Y0 +
        (1 - NumericalAnalysis.rkg2Mu (j + 2) - NumericalAnalysis.rkg2Nu (j + 2)) • y₀ -
        (h * NumericalAnalysis.rkg2MuTilde s (j + 2)) •
          v (t₀ + h * NumericalAnalysis.rkg2Node s (j + 1)) Y1 -
        (h * NumericalAnalysis.rkg2GammaTilde s (j + 2)) • v t₀ y₀

/-- One-step update `Y_s` of the literal Algorithm 2 recursion. -/
noncomputable def literalAlg2Step {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (v : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) : E :=
  literalAlg2Stages s v t₀ h y₀ s

/-- Definitional unfolding of `literalAlg2Step`. -/
lemma literalAlg2Step_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℕ) (v : ℝ → E → E) (t₀ h : ℝ) (y₀ : E) :
    literalAlg2Step s v t₀ h y₀ = literalAlg2Stages s v t₀ h y₀ s := by rfl

/-- At `s = 4` on `E = ℝ`, `v _ y = y`, `h = 1`, `y₀ = 1`, `literalAlg2Stage1` evaluates to `4 / 5`
whereas `NumericalAnalysis.rkg2Stages 4 (fun t y ↦ -v t y) t₀ 1 1 1` evaluates to `19 / 20`, and on
general `h` `literalAlg2Stage1` gives `1 - h * (1 / 5)` (distinct from `1 - h` for `h ≠ 0`). -/
theorem literalAlg2Stage1_ne_rkg2Stages_four (t₀ h : ℝ) :
    literalAlg2Stage1 (fun _ (y : ℝ) ↦ y) t₀ 1 1 = 4 / 5 ∧
      NumericalAnalysis.rkg2Stages 4 (fun _ (y : ℝ) ↦ -y) t₀ 1 1 1 = 19 / 20 ∧
      literalAlg2Stage1 (fun _ (y : ℝ) ↦ y) t₀ 1 1 ≠
        NumericalAnalysis.rkg2Stages 4 (fun _ (y : ℝ) ↦ -y) t₀ 1 1 1 ∧
      literalAlg2Stage1 (fun _ (y : ℝ) ↦ y) t₀ h 1 = 1 - h * (1 / 5) ∧
      (h ≠ 0 → literalAlg2Stage1 (fun _ (y : ℝ) ↦ y) t₀ h 1 ≠ 1 - h) := by
  have hlit1 : literalAlg2Stage1 (fun _ (y : ℝ) ↦ y) t₀ 1 1 = 4 / 5 := by
    rw [literalAlg2Stage1_apply, NumericalAnalysis.rkg2Mu_one]
    norm_num
  have hrkg1 : NumericalAnalysis.rkg2Stages 4 (fun _ (y : ℝ) ↦ -y) t₀ 1 1 1 = 19 / 20 := by
    rw [NumericalAnalysis.rkg2Stages_one, NumericalAnalysis.rkg2MuTilde_one,
      NumericalAnalysis.rkg2W1_def]
    norm_num
  have hlin : literalAlg2Stage1 (fun _ (y : ℝ) ↦ y) t₀ h 1 = 1 - h * (1 / 5) := by
    rw [literalAlg2Stage1_apply, NumericalAnalysis.rkg2Mu_one]
    simp [smul_eq_mul]
  refine ⟨hlit1, hrkg1, ?_, hlin, fun hh ↦ ?_⟩
  · rw [hlit1, hrkg1]
    norm_num
  · rw [hlin]
    intro heq
    apply hh
    linarith

private lemma hasDerivAt_rkg2Rec_step {f₁ f₀ : ℝ → ℝ} {d₁ d₀ μ ν μt γt : ℝ}
    (hf₁ : HasDerivAt f₁ d₁ 0) (hf₀ : HasDerivAt f₀ d₀ 0) (h1 : f₁ 0 = 1) :
    HasDerivAt
      (fun h ↦ μ * f₁ h + ν * f₀ h + (1 - μ - ν) * 1 - (h * μt) * f₁ h - (h * γt) * 1)
      (μ * d₁ + ν * d₀ - μt - γt) 0 := by
  have hp1 : HasDerivAt (fun h ↦ μ * f₁ h + ν * f₀ h + (1 - μ - ν) * 1) (μ * d₁ + ν * d₀) 0 :=
    ((hf₁.const_mul μ).fun_add (hf₀.const_mul ν)).add_const _
  have hmul : HasDerivAt (fun h : ℝ ↦ h * μt) μt 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const μt
  have hp2 : HasDerivAt (fun h ↦ (h * μt) * f₁ h) μt 0 := by
    have h := hmul.fun_mul hf₁
    rw [h1] at h
    exact h.congr_deriv (by ring)
  have hp3 : HasDerivAt (fun h : ℝ ↦ (h * γt) * 1) γt 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const γt).mul_const 1
  exact ((hp1.fun_sub hp2).fun_sub hp3).congr_deriv (by ring)

private lemma literalAlg2Stages_linear_zero (t₀ : ℝ) :
    ∀ j : ℕ, literalAlg2Stages 4 (fun _ (y : ℝ) ↦ y) t₀ 0 1 j = 1
  | 0 => rfl
  | 1 => by simp [literalAlg2Stages, literalAlg2Stage1_apply]
  | j + 2 => by
      have h1 := literalAlg2Stages_linear_zero t₀ (j + 1)
      have h0 := literalAlg2Stages_linear_zero t₀ j
      dsimp only [literalAlg2Stages]
      rw [h1, h0]
      simp only [smul_eq_mul, mul_one, zero_mul, sub_zero]
      ring

/-- **Erratum 2b (`iclr2026_conference.tex:990`)**: substituting `literalAlg2Stage1` into `s = 4`
Algorithm 1 produces a first-order slope `-8 / 5 ≠ -1` at `h = 0` on `dx/dt = -x` (`x(0) = 1`),
violating first-order consistency (while `NumericalAnalysis.rkg2Step 4` has the consistent slope
`-1`). -/
theorem hasDerivAt_literalAlg2Step_four (t₀ : ℝ) :
    HasDerivAt (fun h : ℝ ↦ literalAlg2Step 4 (fun _ (y : ℝ) ↦ y) t₀ h 1) (-8 / 5) 0 ∧
      HasDerivAt (fun h : ℝ ↦ NumericalAnalysis.rkg2Step 4 (fun _ (y : ℝ) ↦ -y) t₀ h 1)
        (-1) 0 ∧
      (-8 / 5 : ℝ) ≠ -1 := by
  have hd0 : HasDerivAt (fun h : ℝ ↦ literalAlg2Stages 4 (fun _ (y : ℝ) ↦ y) t₀ h 1 0) 0 0 :=
    hasDerivAt_const 0 1
  have hd1 : HasDerivAt (fun h : ℝ ↦ literalAlg2Stages 4 (fun _ (y : ℝ) ↦ y) t₀ h 1 1)
      (-1 / 5) 0 := by
    have hst1 : (fun h : ℝ ↦ literalAlg2Stages 4 (fun _ (y : ℝ) ↦ y) t₀ h 1 1) =
        fun h ↦ 1 - h * (1 / 5) := by
      ext h
      simp [literalAlg2Stages, literalAlg2Stage1_apply]
    rw [hst1]
    have hmul : HasDerivAt (fun h : ℝ ↦ h * (1 / 5)) (1 / 5) 0 := by
      simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (1 / 5 : ℝ)
    exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hmul).congr_deriv (by norm_num)
  have hd2 : HasDerivAt (fun h : ℝ ↦ literalAlg2Stages 4 (fun _ (y : ℝ) ↦ y) t₀ h 1 2)
      (-5 / 8) 0 := by
    have hmu2 : NumericalAnalysis.rkg2Mu 2 = 5 / 2 := rkg2Mu_two_eq.1
    have hnu2 : NumericalAnalysis.rkg2Nu 2 = -3 / 2 := by
      rw [NumericalAnalysis.rkg2Nu_of_two_le le_rfl, NumericalAnalysis.rkg2B_two,
        show 2 - 2 = 0 by rfl, NumericalAnalysis.rkg2B_zero]; norm_num
    have hmut2 : NumericalAnalysis.rkg2MuTilde 4 2 = 5 / 8 := by
      rw [NumericalAnalysis.rkg2MuTilde_def, hmu2, NumericalAnalysis.rkg2W1_def]; norm_num
    have hgam2 : NumericalAnalysis.rkg2GammaTilde 4 2 = -1 / 2 := by
      rw [NumericalAnalysis.rkg2GammaTilde_def, hmut2, show 2 - 1 = 1 by rfl,
        NumericalAnalysis.rkg2A_one]; norm_num
    have hst2 : (fun h : ℝ ↦ literalAlg2Stages 4 (fun _ (y : ℝ) ↦ y) t₀ h 1 2) =
        fun h ↦ (5 / 2 : ℝ) * literalAlg2Stages 4 (fun _ (y : ℝ) ↦ y) t₀ h 1 1 +
          (-3 / 2 : ℝ) * literalAlg2Stages 4 (fun _ (y : ℝ) ↦ y) t₀ h 1 0 +
          (1 - 5 / 2 - (-3 / 2)) * 1 -
          (h * (5 / 8)) * literalAlg2Stages 4 (fun _ (y : ℝ) ↦ y) t₀ h 1 1 -
          (h * (-1 / 2)) * 1 := by
      ext h
      dsimp only [literalAlg2Stages]
      rw [hmu2, hnu2, hmut2, hgam2]
      simp [smul_eq_mul]
    rw [hst2]
    exact (hasDerivAt_rkg2Rec_step hd1 hd0 (literalAlg2Stages_linear_zero t₀ 1)).congr_deriv
      (by norm_num)
  have hd3 : HasDerivAt (fun h : ℝ ↦ literalAlg2Stages 4 (fun _ (y : ℝ) ↦ y) t₀ h 1 3)
      (-133 / 120) 0 := by
    have hmu3 : NumericalAnalysis.rkg2Mu 3 = 49 / 27 := by
      rw [NumericalAnalysis.rkg2Mu_of_two_le (by decide), show 3 - 1 = 2 by rfl,
        NumericalAnalysis.rkg2B_of_two_le (by decide), NumericalAnalysis.rkg2B_two]; norm_num
    have hnu3 : NumericalAnalysis.rkg2Nu 3 = -28 / 27 := by
      rw [NumericalAnalysis.rkg2Nu_of_two_le (by decide), show 3 - 2 = 1 by rfl,
        NumericalAnalysis.rkg2B_of_two_le (by decide), NumericalAnalysis.rkg2B_one]; norm_num
    have hmut3 : NumericalAnalysis.rkg2MuTilde 4 3 = 49 / 108 := by
      rw [NumericalAnalysis.rkg2MuTilde_def, hmu3, NumericalAnalysis.rkg2W1_def]; norm_num
    have hgam3 : NumericalAnalysis.rkg2GammaTilde 4 3 = -49 / 180 := by
      rw [NumericalAnalysis.rkg2GammaTilde_def, hmut3, show 3 - 1 = 2 by rfl,
        NumericalAnalysis.rkg2A_two]; norm_num
    have hst3 : (fun h : ℝ ↦ literalAlg2Stages 4 (fun _ (y : ℝ) ↦ y) t₀ h 1 3) =
        fun h ↦ (49 / 27 : ℝ) * literalAlg2Stages 4 (fun _ (y : ℝ) ↦ y) t₀ h 1 2 +
          (-28 / 27 : ℝ) * literalAlg2Stages 4 (fun _ (y : ℝ) ↦ y) t₀ h 1 1 +
          (1 - 49 / 27 - (-28 / 27)) * 1 -
          (h * (49 / 108)) * literalAlg2Stages 4 (fun _ (y : ℝ) ↦ y) t₀ h 1 2 -
          (h * (-49 / 180)) * 1 := by
      ext h
      dsimp only [literalAlg2Stages]
      rw [hmu3, hnu3, hmut3, hgam3]
      simp [smul_eq_mul]
    rw [hst3]
    exact (hasDerivAt_rkg2Rec_step hd2 hd1 (literalAlg2Stages_linear_zero t₀ 2)).congr_deriv
      (by norm_num)
  have hd4 : HasDerivAt (fun h : ℝ ↦ literalAlg2Step 4 (fun _ (y : ℝ) ↦ y) t₀ h 1) (-8 / 5) 0 := by
    have hmu4 : NumericalAnalysis.rkg2Mu 4 = 81 / 49 := by
      rw [NumericalAnalysis.rkg2Mu_of_two_le (by decide), show 4 - 1 = 3 by rfl,
        NumericalAnalysis.rkg2B_of_two_le (by decide),
        NumericalAnalysis.rkg2B_of_two_le (by decide)]; norm_num
    have hnu4 : NumericalAnalysis.rkg2Nu 4 = -5 / 7 := by
      rw [NumericalAnalysis.rkg2Nu_of_two_le (by decide), show 4 - 2 = 2 by rfl,
        NumericalAnalysis.rkg2B_of_two_le (by decide), NumericalAnalysis.rkg2B_two]; norm_num
    have hmut4 : NumericalAnalysis.rkg2MuTilde 4 4 = 81 / 196 := by
      rw [NumericalAnalysis.rkg2MuTilde_def, hmu4, NumericalAnalysis.rkg2W1_def]; norm_num
    have hgam4 : NumericalAnalysis.rkg2GammaTilde 4 4 = -39 / 196 := by
      rw [NumericalAnalysis.rkg2GammaTilde_def, hmut4, show 4 - 1 = 3 by rfl,
        NumericalAnalysis.rkg2A_def, NumericalAnalysis.rkg2B_of_two_le (by decide)]; norm_num
    have hst4 : (fun h : ℝ ↦ literalAlg2Step 4 (fun _ (y : ℝ) ↦ y) t₀ h 1) =
        fun h ↦ (81 / 49 : ℝ) * literalAlg2Stages 4 (fun _ (y : ℝ) ↦ y) t₀ h 1 3 +
          (-5 / 7 : ℝ) * literalAlg2Stages 4 (fun _ (y : ℝ) ↦ y) t₀ h 1 2 +
          (1 - 81 / 49 - (-5 / 7)) * 1 -
          (h * (81 / 196)) * literalAlg2Stages 4 (fun _ (y : ℝ) ↦ y) t₀ h 1 3 -
          (h * (-39 / 196)) * 1 := by
      ext h
      rw [literalAlg2Step_def]
      dsimp only [literalAlg2Stages]
      rw [hmu4, hnu4, hmut4, hgam4]
      simp [smul_eq_mul]
    rw [hst4]
    exact (hasDerivAt_rkg2Rec_step hd3 hd2 (literalAlg2Stages_linear_zero t₀ 3)).congr_deriv
      (by norm_num)
  have hdrkg : HasDerivAt (fun h : ℝ ↦ NumericalAnalysis.rkg2Step 4 (fun _ (y : ℝ) ↦ -y) t₀ h 1)
      (-1) 0 := by
    have heq : (fun h : ℝ ↦ NumericalAnalysis.rkg2Step 4 (fun _ (y : ℝ) ↦ -y) t₀ h 1) =
        fun h ↦ NumericalAnalysis.rkg2StabilityPoly 4 (-h) := by
      ext h
      simpa [neg_one_smul, smul_eq_mul] using
        NumericalAnalysis.rkg2Step_linear_eq 4 t₀ h (-1) (1 : ℝ)
    rw [heq]
    have hneg : HasDerivAt (fun h : ℝ ↦ -h) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).neg
    have hpoly : HasDerivAt (NumericalAnalysis.rkg2StabilityPoly 4) 1 (-0) := by
      simpa using NumericalAnalysis.hasDerivAt_rkg2StabilityPoly_zero (by decide : 2 ≤ 4)
    exact (hpoly.comp 0 hneg).congr_deriv (by ring)
  exact ⟨hd4, hdrkg, by norm_num⟩

end Papers.arxiv_2505_24210

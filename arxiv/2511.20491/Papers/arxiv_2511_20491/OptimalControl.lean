module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu. Sachkov, "Family of Riemannian problems
   on the Heisenberg group", arXiv:2511.20491, https://arxiv.org/abs/2511.20491. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20491.ExponentialMap

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Rigidity
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory

/-!
# Time-Optimal Control Problem `P_ε` on the Heisenberg Group

Formalization of the optimal control formulation `P_ε` from Section 2
(`pr31`–`pr34`) of Yu. Sachkov, *"Family of Riemannian problems on the Heisenberg group"*
(`arXiv:2511.20491v1`):

- Closed Euclidean control ball `controlSet` (`u₁² + u₂² + u₃² ≤ 1`), Lipschitz admissible
  trajectories `IsAdmissibleTrajectory` with `L^∞` measurable controls, and time-optimal
  trajectories `IsTimeOptimalTrajectory`.
- Distance lower bound `dist_le_of_isAdmissibleTrajectory` (`d_ε(0, q₁) ≤ t₁`) via `L¹`
  continuous control approximation and Riemannian path-length monotonicity.
- Global controllability `exists_isAdmissibleTrajectory`: every `q₁ ∈ ℝ³` is steered from `0` in
  time `d_ε(0, q₁)`.
- Characterization `isTimeOptimalTrajectory_iff_dist_eq` (`t₁ = d_ε(0, q₁)`) and geodesic
  representation `isTimeOptimalTrajectory_eq_expEps` showing every time-optimal trajectory to
  `q₁ ≠ 0` coincides on `[0, t₁]` with `t ↦ Exp_ε(θ, φ, t)` for some `θ ∈ [-π/2, π/2]` and
  `φ ∈ ℝ`.

## Main declarations

- `Papers.arxiv_2511_20491.controlSet`,
  `Papers.arxiv_2511_20491.IsAdmissibleTrajectory`,
  `Papers.arxiv_2511_20491.IsTimeOptimalTrajectory`: optimal control problem `P_ε`.
- `Papers.arxiv_2511_20491.dist_le_of_isAdmissibleTrajectory`,
  `Papers.arxiv_2511_20491.exists_isAdmissibleTrajectory`,
  `Papers.arxiv_2511_20491.isTimeOptimalTrajectory_iff_dist_eq`,
  `Papers.arxiv_2511_20491.isTimeOptimalTrajectory_eq_expEps`: global controllability,
  existence of optimal controls, and identification with unit-speed minimizing geodesics.

## Source correspondence

- `riem_heis.tex`, Section 2 (eqs. (1)–(4)).
-/

public section

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Interval Manifold NNReal RealInnerProductSpace
  Topology

noncomputable section

namespace Papers.arxiv_2511_20491

/-! ### Optimal Control Problem `P_ε`, Global Controllability, and Optimality -/

section OptimalControl

/-- Control ball `U = {(u₁, u₂, u₃) ∈ ℝ³ | u₁² + u₂² + u₃² ≤ 1}` in problem `P_ε`. -/
@[expose, nolint defsWithUnderscore] def controlSet : Set (ℝ × ℝ × ℝ) :=
  {u | u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 ≤ 1}

@[simp] theorem mem_controlSet_iff {u : ℝ × ℝ × ℝ} :
    u ∈ controlSet ↔ u.1 ^ 2 + u.2.1 ^ 2 + u.2.2 ^ 2 ≤ 1 := Iff.rfl

/-- An admissible controlled trajectory `(q, u)` on `[0, t₁]` for problem `P_ε` starting at
`q(0) = 0` and steering to `q(t₁) = q₁`: `q` is Lipschitz on `[0, t₁]`, `u` is measurable on
`[0, t₁]` taking values in `controlSet` almost everywhere (`u ∈ L^∞([0, t₁], U)`), and `q` solves
the control ODE almost everywhere on `[0, t₁]`. -/
@[expose, nolint defsWithUnderscore] def IsAdmissibleTrajectory (ε : ℝ) (q u : ℝ → ℝ × ℝ × ℝ)
    (q₁ : ℝ × ℝ × ℝ) (t₁ : ℝ) : Prop :=
  0 ≤ t₁ ∧ (∃ C : ℝ≥0, LipschitzOnWith C q (Icc 0 t₁)) ∧ q 0 = 0 ∧ q t₁ = q₁ ∧
    AEStronglyMeasurable u (volume.restrict (Icc 0 t₁)) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 t₁), u t ∈ controlSet) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 t₁), HasDerivAt q
      ((u t).1 • frameX₁ (q t) + (u t).2.1 • frameX₂ (q t) + (ε * (u t).2.2) • frameX₃ (q t)) t

/-- Time-optimality of an admissible trajectory `(q, u)` on `[0, t₁]` steering `0` to `q₁`
in problem `P_ε`. -/
@[expose, nolint defsWithUnderscore] def IsTimeOptimalTrajectory (ε : ℝ) (q u : ℝ → ℝ × ℝ × ℝ)
    (q₁ : ℝ × ℝ × ℝ) (t₁ : ℝ) : Prop :=
  IsAdmissibleTrajectory ε q u q₁ t₁ ∧
    ∀ q' u' t₁', IsAdmissibleTrajectory ε q' u' q₁ t₁' → t₁ ≤ t₁'

/-- Convenience constructor showing any `C¹` solution on `ℝ` of the control ODE on `[0, t₁]`
with measurable controls in `controlSet` is admissible. -/
theorem isAdmissibleTrajectory_of_contDiff {ε : ℝ} {q u : ℝ → ℝ × ℝ × ℝ} {q₁ : ℝ × ℝ × ℝ}
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hq_smooth : ContDiff ℝ 1 q) (hq0 : q 0 = 0) (hqt1 : q t₁ = q₁)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 t₁)))
    (hu_mem : ∀ t ∈ Icc 0 t₁, u t ∈ controlSet)
    (hode : ∀ t ∈ Icc 0 t₁, deriv q t =
      (u t).1 • frameX₁ (q t) + (u t).2.1 • frameX₂ (q t) + (ε * (u t).2.2) • frameX₃ (q t)) :
    IsAdmissibleTrajectory ε q u q₁ t₁ := by
  have hq_diff : Differentiable ℝ q := hq_smooth.differentiable one_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) t₁)).exists_bound_of_continuousOn
    (hq_smooth.continuous_deriv le_rfl).continuousOn
  have hlip : LipschitzOnWith C.toNNReal q (Icc 0 t₁) :=
    (convex_Icc 0 t₁).lipschitzOnWith_of_nnNorm_deriv_le (fun t _ ↦ hq_diff t)
      (fun t ht ↦ NNReal.coe_le_coe.mp ((hC t ht).trans (Real.le_coe_toNNReal C)))
  refine ⟨ht₁, ⟨C.toNNReal, hlip⟩, hq0, hqt1, hu_meas,
    ae_restrict_of_forall_mem measurableSet_Icc hu_mem,
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_⟩
  rw [← hode t ht]
  exact (hq_diff t).hasDerivAt

private lemma norm_mfderiv_admissible_le_one {ε : ℝ} (hε : 0 < ε)
    {q u : ℝ → ℝ × ℝ × ℝ} {t₁ s : ℝ}
    (hq_smooth : ContDiffOn ℝ 1 q (Icc 0 t₁))
    (hu_mem : ∀ t ∈ Icc 0 t₁, u t ∈ controlSet)
    (hode : ∀ t ∈ Icc 0 t₁, derivWithin q (Icc 0 t₁) t =
      (u t).1 • frameX₁ (q t) + (u t).2.1 • frameX₂ (q t) + (ε * (u t).2.2) • frameX₃ (q t))
    (hs : s ∈ Ioo 0 t₁) :
    ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun t ↦ toHeisenberg ε hε (q t)) s (1 : ℝ)‖ ≤ 1 := by
  let γ : ℝ → HeisenbergSpace ε hε := fun t ↦ toHeisenberg ε hε (q t)
  have hs_icc : s ∈ Icc 0 t₁ := Ioo_subset_Icc_self hs
  have hnhds : Icc 0 t₁ ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hq_diff : DifferentiableAt ℝ q s :=
    (hq_smooth.differentiableOn one_ne_zero s hs_icc).differentiableAt hnhds
  have hvel : tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ s)
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ s (1 : ℝ)) = deriv q s := by
    have hmd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε) (q s)
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ s)).symm.toContinuousLinearMap) :=
      (hasFDerivAt_id (q s)).hasMFDerivAt
    have hcv := hmd.mdifferentiableAt.curveVelocity_comp_mfderiv hq_diff.hasDerivAt
    rw [hmd.mfderiv, TauCeti.Manifold.curveVelocity_apply] at hcv
    change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ s (1 : ℝ) =
      (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ s)).symm (deriv q s) at hcv
    rw [hcv, ContinuousLinearEquiv.apply_symm_apply]
  have hnorm_sq : ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ s (1 : ℝ)‖ ^ 2 ≤ 1 := by
    rw [heisenbergSpace_norm_sq_eq, hvel, ← derivWithin_of_mem_nhds hnhds, hode s hs_icc]
    simp only [γ, ofHeisenberg_toHeisenberg, frameX₁_apply, frameX₂_apply, frameX₃_apply,
      contactOneForm_apply, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
    have halg : ((u s).1 * 1 + (u s).2.1 * 0 + ε * (u s).2.2 * 0) ^ 2 +
        ((u s).1 * 0 + (u s).2.1 * 1 + ε * (u s).2.2 * 0) ^ 2 +
        (ε ^ 2)⁻¹ * (((u s).1 * (-(q s).2.1 / 2) + (u s).2.1 * ((q s).1 / 2) +
          ε * (u s).2.2 * 1) + (q s).2.1 / 2 * ((u s).1 * 1 + (u s).2.1 * 0 +
          ε * (u s).2.2 * 0) - (q s).1 / 2 * ((u s).1 * 0 + (u s).2.1 * 1 +
          ε * (u s).2.2 * 0)) ^ 2 = (u s).1 ^ 2 + (u s).2.1 ^ 2 + (u s).2.2 ^ 2 := by
      field_simp [hε.ne']
      ring
    rw [halg]
    exact mem_controlSet_iff.mp (hu_mem s hs_icc)
  exact le_of_sq_le_sq (by simpa using hnorm_sq) zero_le_one

private lemma dist_le_of_contDiffOn_admissible {ε : ℝ} (hε : 0 < ε)
    {q u : ℝ → ℝ × ℝ × ℝ} {q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) (hq_smooth : ContDiffOn ℝ 1 q (Icc 0 t₁))
    (hq0 : q 0 = 0) (hqt1 : q t₁ = q₁) (hu_mem : ∀ t ∈ Icc 0 t₁, u t ∈ controlSet)
    (hode : ∀ t ∈ Icc 0 t₁, derivWithin q (Icc 0 t₁) t =
      (u t).1 • frameX₁ (q t) + (u t).2.1 • frameX₂ (q t) + (ε * (u t).2.2) • frameX₃ (q t)) :
    dist (toHeisenberg ε hε 0) (toHeisenberg ε hε q₁) ≤ t₁ := by
  let γ : ℝ → HeisenbergSpace ε hε := fun t ↦ toHeisenberg ε hε (q t)
  have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 γ (Icc 0 t₁) :=
    ((toHeisenbergDiffeomorph ε hε).contMDiff.of_le (by simp)).comp_contMDiffOn
      hq_smooth.contMDiffOn
  have hlen : Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) γ 0 t₁ ≤ ENNReal.ofReal t₁ := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
    calc
      ∫⁻ t in Ioo 0 t₁, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ t (1 : ℝ)‖ₑ
        ≤ ∫⁻ _ in Ioo 0 t₁, (1 : ℝ≥0∞) := by
          refine MeasureTheory.setLIntegral_mono_ae aemeasurable_const
            (Filter.Eventually.of_forall fun t ht ↦ ?_)
          rw [← ofReal_norm, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            (norm_mfderiv_admissible_le_one hε hq_smooth hu_mem hode ht)
      _ = ENNReal.ofReal t₁ := by simp
  have hed : edist (toHeisenberg ε hε 0) (toHeisenberg ε hε q₁) ≤ ENNReal.ofReal t₁ := by
    have h0 : γ 0 = toHeisenberg ε hε 0 := by simp [γ, hq0]
    have h1 : γ t₁ = toHeisenberg ε hε q₁ := by simp [γ, hqt1]
    rw [← h0, ← h1]
    exact (TauCeti.IsRiemannianManifold.edist_le_pathELength hγ_smooth ht₁).trans hlen
  rw [dist_edist]
  exact ENNReal.toReal_le_of_le_ofReal ht₁ hed

private def eucNormSq3 (w : ℝ × ℝ × ℝ) : ℝ := w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2

private def dot3 (a b : ℝ × ℝ × ℝ) : ℝ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

private lemma eucNormSq3_nonneg (w : ℝ × ℝ × ℝ) : 0 ≤ eucNormSq3 w := by
  dsimp [eucNormSq3]; positivity

private lemma dot3_sq_le (a b : ℝ × ℝ × ℝ) :
    dot3 a b ^ 2 ≤ eucNormSq3 a * eucNormSq3 b := by
  dsimp [dot3, eucNormSq3]
  have h1 : 0 ≤ (a.1 * b.2.1 - a.2.1 * b.1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (a.1 * b.2.2 - a.2.2 * b.1) ^ 2 := sq_nonneg _
  have h3 : 0 ≤ (a.2.1 * b.2.2 - a.2.2 * b.2.1) ^ 2 := sq_nonneg _
  linarith

private lemma dot3_le_sqrt_mul_sqrt (a b : ℝ × ℝ × ℝ) :
    dot3 a b ≤ Real.sqrt (eucNormSq3 a) * Real.sqrt (eucNormSq3 b) := by
  rw [← Real.sqrt_mul (eucNormSq3_nonneg a)]
  exact Real.le_sqrt_of_sq_le (dot3_sq_le a b)

private lemma norm_le_sqrt_eucNormSq3 (w : ℝ × ℝ × ℝ) : ‖w‖ ≤ Real.sqrt (eucNormSq3 w) := by
  refine Real.le_sqrt_of_sq_le ?_
  dsimp [eucNormSq3]
  have h1 : ‖w.1‖ ^ 2 ≤ w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg w.2.1, sq_nonneg w.2.2]
  have h2 : ‖w.2.1‖ ^ 2 ≤ w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg w.1, sq_nonneg w.2.2]
  have h3 : ‖w.2.2‖ ^ 2 ≤ w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2 := by
    rw [Real.norm_eq_abs, sq_abs]; linarith [sq_nonneg w.1, sq_nonneg w.2.1]
  have hmax : ‖w‖ = max ‖w.1‖ (max ‖w.2.1‖ ‖w.2.2‖) := rfl
  rw [hmax]
  rcases max_cases ‖w.1‖ (max ‖w.2.1‖ ‖w.2.2‖) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact h1
  · rw [h]
    rcases max_cases ‖w.2.1‖ ‖w.2.2‖ with ⟨h', _⟩ | ⟨h', _⟩
    · rw [h']; exact h2
    · rw [h']; exact h3

private lemma sqrt_eucNormSq3_le_two_mul_norm (w : ℝ × ℝ × ℝ) :
    Real.sqrt (eucNormSq3 w) ≤ 2 * ‖w‖ := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  dsimp [eucNormSq3]
  have h1 : |w.1| ≤ ‖w‖ := by
    change ‖w.1‖ ≤ max ‖w.1‖ ‖w.2‖; exact le_max_left _ _
  have h2 : |w.2.1| ≤ ‖w‖ := by
    change ‖w.2.1‖ ≤ max ‖w.1‖ (max ‖w.2.1‖ ‖w.2.2‖)
    exact (le_max_left _ _).trans (le_max_right _ _)
  have h3 : |w.2.2| ≤ ‖w‖ := by
    change ‖w.2.2‖ ≤ max ‖w.1‖ (max ‖w.2.1‖ ‖w.2.2‖)
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hs1 : w.1 ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [← sq_abs w.1]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hs2 : w.2.1 ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [← sq_abs w.2.1]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hs3 : w.2.2 ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [← sq_abs w.2.2]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
  linarith [sq_nonneg ‖w‖]

private def ballRetract3 (w : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (max 1 (Real.sqrt (eucNormSq3 w)))⁻¹ • w

private lemma continuous_ballRetract3 : Continuous ballRetract3 := by
  unfold ballRetract3 eucNormSq3
  have hden : Continuous (fun w : ℝ × ℝ × ℝ ↦
      max (1 : ℝ) (Real.sqrt (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2))) := by fun_prop
  exact (hden.inv₀ fun w ↦ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne').smul continuous_id

private lemma ballRetract3_mem_controlSet (w : ℝ × ℝ × ℝ) : ballRetract3 w ∈ controlSet := by
  rw [mem_controlSet_iff]
  set r := max 1 (Real.sqrt (eucNormSq3 w))
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hsqrt_le : Real.sqrt (eucNormSq3 w) ≤ r := le_max_right _ _
  have hsq_le : eucNormSq3 w ≤ r ^ 2 := by
    calc eucNormSq3 w = Real.sqrt (eucNormSq3 w) ^ 2 :=
          (Real.sq_sqrt (eucNormSq3_nonneg w)).symm
      _ ≤ r ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
  have halg : (r⁻¹ • w).1 ^ 2 + (r⁻¹ • w).2.1 ^ 2 + (r⁻¹ • w).2.2 ^ 2 =
      r⁻¹ ^ 2 * eucNormSq3 w := by
    change (r⁻¹ * w.1) ^ 2 + (r⁻¹ * w.2.1) ^ 2 + (r⁻¹ * w.2.2) ^ 2 =
      r⁻¹ ^ 2 * (w.1 ^ 2 + w.2.1 ^ 2 + w.2.2 ^ 2)
    ring
  rw [ballRetract3, halg, inv_pow, ← div_eq_inv_mul]
  exact (div_le_one (pow_pos hr_pos 2)).mpr hsq_le

private lemma ballRetract3_eq_self {w : ℝ × ℝ × ℝ} (hw : w ∈ controlSet) :
    ballRetract3 w = w := by
  have hle : Real.sqrt (eucNormSq3 w) ≤ 1 := Real.sqrt_le_one.mpr (mem_controlSet_iff.mp hw)
  simp [ballRetract3, max_eq_left hle]

private lemma eucNormSq3_ballRetract3_sub_le (w₁ w₂ : ℝ × ℝ × ℝ) :
    eucNormSq3 (ballRetract3 w₁ - ballRetract3 w₂) ≤ eucNormSq3 (w₁ - w₂) := by
  set r₁ := max 1 (Real.sqrt (eucNormSq3 w₁))
  set r₂ := max 1 (Real.sqrt (eucNormSq3 w₂))
  have hsub_eq (a b : ℝ × ℝ × ℝ) :
      eucNormSq3 (a - b) = eucNormSq3 a + eucNormSq3 b - 2 * dot3 a b := by
    dsimp [eucNormSq3, dot3]; ring
  have hsmul_sq (c : ℝ) (a : ℝ × ℝ × ℝ) : eucNormSq3 (c • a) = c ^ 2 * eucNormSq3 a := by
    change (c * a.1) ^ 2 + (c * a.2.1) ^ 2 + (c * a.2.2) ^ 2 =
      c ^ 2 * (a.1 ^ 2 + a.2.1 ^ 2 + a.2.2 ^ 2)
    ring
  have hsmul_dot_l (c : ℝ) (a b : ℝ × ℝ × ℝ) : dot3 (c • a) b = c * dot3 a b := by
    change (c * a.1) * b.1 + (c * a.2.1) * b.2.1 + (c * a.2.2) * b.2.2 =
      c * (a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2)
    ring
  have hsmul_dot_r (c : ℝ) (a b : ℝ × ℝ × ℝ) : dot3 a (c • b) = c * dot3 a b := by
    change a.1 * (c * b.1) + a.2.1 * (c * b.2.1) + a.2.2 * (c * b.2.2) =
      c * (a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2)
    ring
  have one_side (a b : ℝ × ℝ × ℝ) (ha : 1 < Real.sqrt (eucNormSq3 a))
      (hb : Real.sqrt (eucNormSq3 b) ≤ 1) :
      eucNormSq3 (ballRetract3 a - ballRetract3 b) ≤ eucNormSq3 (a - b) := by
    set ra := max 1 (Real.sqrt (eucNormSq3 a))
    have hra : ra = Real.sqrt (eucNormSq3 a) := max_eq_right ha.le
    have hrb : max 1 (Real.sqrt (eucNormSq3 b)) = 1 := max_eq_left hb
    have ha_sq : eucNormSq3 a = ra ^ 2 := by rw [hra, Real.sq_sqrt (eucNormSq3_nonneg a)]
    have hdot : dot3 a b ≤ ra * 1 := by
      rw [hra]; exact (dot3_le_sqrt_mul_sqrt a b).trans
        (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))
    have hra_pos : 0 < ra := by linarith [hra]
    have hinv_dot : ra⁻¹ * dot3 a b ≤ 1 := by
      rw [mul_one] at hdot
      exact (inv_mul_le_iff₀ hra_pos).mpr (by linarith)
    have hdiff : eucNormSq3 (a - b) - eucNormSq3 (ra⁻¹ • a - b) =
        (ra - 1) * (ra + 1 - 2 * (ra⁻¹ * dot3 a b)) := by
      rw [hsub_eq, hsub_eq, hsmul_sq, hsmul_dot_l, ha_sq]
      field_simp [hra_pos.ne']
      ring
    have hpos : 0 ≤ (ra - 1) * (ra + 1 - 2 * (ra⁻¹ * dot3 a b)) :=
      mul_nonneg (by linarith [hra]) (by linarith [hra])
    simp only [ballRetract3, hrb, inv_one, one_smul]
    change eucNormSq3 (ra⁻¹ • a - b) ≤ eucNormSq3 (a - b)
    linarith
  by_cases h1 : Real.sqrt (eucNormSq3 w₁) ≤ 1 <;> by_cases h2 : Real.sqrt (eucNormSq3 w₂) ≤ 1
  · simp [ballRetract3, max_eq_left h1, max_eq_left h2]
  · have hsymm (x y : ℝ × ℝ × ℝ) : eucNormSq3 (x - y) = eucNormSq3 (y - x) := by
      dsimp [eucNormSq3]; ring
    rw [hsymm (ballRetract3 w₁), hsymm w₁]
    exact one_side w₂ w₁ (not_le.mp h2) h1
  · exact one_side w₁ w₂ (not_le.mp h1) h2
  · have hr1 : r₁ = Real.sqrt (eucNormSq3 w₁) := max_eq_right (not_le.mp h1).le
    have hr2 : r₂ = Real.sqrt (eucNormSq3 w₂) := max_eq_right (not_le.mp h2).le
    have hr1_gt : 1 < r₁ := by linarith [not_le.mp h1, hr1]
    have hr2_gt : 1 < r₂ := by linarith [not_le.mp h2, hr2]
    have hsq1 : eucNormSq3 w₁ = r₁ ^ 2 := by rw [hr1, Real.sq_sqrt (eucNormSq3_nonneg w₁)]
    have hsq2 : eucNormSq3 w₂ = r₂ ^ 2 := by rw [hr2, Real.sq_sqrt (eucNormSq3_nonneg w₂)]
    have hdot : dot3 w₁ w₂ ≤ r₁ * r₂ := by rw [hr1, hr2]; exact dot3_le_sqrt_mul_sqrt w₁ w₂
    have hprod_ge : 1 ≤ r₁ * r₂ := one_le_mul_of_one_le_of_one_le hr1_gt.le hr2_gt.le
    have hlhs : eucNormSq3 (ballRetract3 w₁ - ballRetract3 w₂) =
        2 - 2 * (dot3 w₁ w₂ / (r₁ * r₂)) := by
      dsimp only [ballRetract3]
      change eucNormSq3 (r₁⁻¹ • w₁ - r₂⁻¹ • w₂) = _
      rw [hsub_eq, hsmul_sq, hsmul_sq, hsmul_dot_l, hsmul_dot_r, hsq1, hsq2]
      field_simp [hr1_gt.ne', hr2_gt.ne']
      ring
    have hrhs : eucNormSq3 (w₁ - w₂) =
        (r₁ - r₂) ^ 2 + (r₁ * r₂) * (2 - 2 * (dot3 w₁ w₂ / (r₁ * r₂))) := by
      rw [hsub_eq, hsq1, hsq2]
      field_simp [hr1_gt.ne', hr2_gt.ne']
      ring
    have hq_nonneg : 0 ≤ 2 - 2 * (dot3 w₁ w₂ / (r₁ * r₂)) := by
      have : dot3 w₁ w₂ / (r₁ * r₂) ≤ 1 := (div_le_one (by positivity)).mpr hdot
      linarith
    have hmul_le : 2 - 2 * (dot3 w₁ w₂ / (r₁ * r₂)) ≤
        (r₁ * r₂) * (2 - 2 * (dot3 w₁ w₂ / (r₁ * r₂))) :=
      le_mul_of_one_le_left hq_nonneg hprod_ge
    linarith [sq_nonneg (r₁ - r₂)]

/-- Any measurable `controlSet`-valued control on `[0, t₁]` can be approximated in `L¹([0, t₁])`
by a globally continuous control taking values everywhere in `controlSet`. -/
theorem exists_continuous_control_l1_approx {t₁ : ℝ} (ht₁ : 0 ≤ t₁) {u : ℝ → ℝ × ℝ × ℝ}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 t₁)))
    (hu_mem : ∀ᵐ t ∂volume.restrict (Icc 0 t₁), u t ∈ controlSet)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ v : ℝ → ℝ × ℝ × ℝ, Continuous v ∧ (∀ t : ℝ, v t ∈ controlSet) ∧
      ∫ t in (0 : ℝ)..t₁, ‖v t - u t‖ < δ := by
  rcases ht₁.eq_or_lt with rfl | ht₁_pos
  · refine ⟨fun _ ↦ 0, continuous_const, fun _ ↦ by simp [controlSet], ?_⟩
    simpa using hδ
  · let μ : Measure ℝ := volume.restrict (Icc 0 t₁)
    have hfin : IsFiniteMeasure μ :=
      ⟨by simp [μ, Real.volume_Icc, ENNReal.ofReal_lt_top]⟩
    have hu_bound : ∀ᵐ t ∂μ, ‖u t‖ ≤ 1 := by
      filter_upwards [hu_mem] with t ht
      calc ‖u t‖ ≤ Real.sqrt (eucNormSq3 (u t)) := norm_le_sqrt_eucNormSq3 (u t)
        _ ≤ 1 := Real.sqrt_le_one.mpr (mem_controlSet_iff.mp ht)
    have hu_int : Integrable u μ := Integrable.of_bound hu_meas 1 hu_bound
    obtain ⟨g, hg_int, -⟩ :=
      hu_int.exists_boundedContinuous_integral_sub_le (show 0 < δ / 3 by positivity)
    let v : ℝ → ℝ × ℝ × ℝ := fun t ↦ ballRetract3 (g t)
    have hv_cont : Continuous v := continuous_ballRetract3.comp g.continuous
    have hv_mem : ∀ t : ℝ, v t ∈ controlSet := fun t ↦ ballRetract3_mem_controlSet (g t)
    have hpw : ∀ᵐ t ∂μ, ‖v t - u t‖ ≤ 2 * ‖u t - g t‖ := by
      filter_upwards [hu_mem] with t ht
      have h1 : ‖v t - u t‖ ≤
          Real.sqrt (eucNormSq3 (ballRetract3 (g t) - ballRetract3 (u t))) := by
        simpa [v, ballRetract3_eq_self ht] using norm_le_sqrt_eucNormSq3 (v t - u t)
      have h2 : Real.sqrt (eucNormSq3 (ballRetract3 (g t) - ballRetract3 (u t))) ≤
          Real.sqrt (eucNormSq3 (g t - u t)) :=
        Real.sqrt_le_sqrt (eucNormSq3_ballRetract3_sub_le (g t) (u t))
      have h3 : Real.sqrt (eucNormSq3 (g t - u t)) ≤ 2 * ‖g t - u t‖ :=
        sqrt_eucNormSq3_le_two_mul_norm (g t - u t)
      rw [norm_sub_rev] at h3
      exact (h1.trans h2).trans h3
    have hv_int : Integrable v μ := hv_cont.continuousOn.integrableOn_Icc
    have hg_int_μ : Integrable g μ := g.continuous.continuousOn.integrableOn_Icc
    have hsub_int : Integrable (fun t ↦ ‖v t - u t‖) μ := (hv_int.sub hu_int).norm
    have hrhs_int : Integrable (fun t ↦ 2 * ‖u t - g t‖) μ :=
      (hu_int.sub hg_int_μ).norm.const_mul 2
    have hIoc_le : ∫ t in (0 : ℝ)..t₁, ‖v t - u t‖ ≤ ∫ t, ‖v t - u t‖ ∂μ := by
      rw [intervalIntegral.integral_of_le ht₁_pos.le]
      exact setIntegral_mono_set hsub_int
        (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall fun _ h ↦ Ioc_subset_Icc_self h)
    have hμ_le : ∫ t, ‖v t - u t‖ ∂μ ≤ 2 * (δ / 3) := by
      calc ∫ t, ‖v t - u t‖ ∂μ ≤ ∫ t, 2 * ‖u t - g t‖ ∂μ :=
            integral_mono_ae hsub_int hrhs_int hpw
        _ = 2 * ∫ t, ‖u t - g t‖ ∂μ := integral_const_mul 2 _
        _ ≤ 2 * (δ / 3) := by gcongr
    exact ⟨v, hv_cont, hv_mem, (hIoc_le.trans hμ_le).trans_lt (by linarith)⟩

private lemma absolutelyContinuousOnInterval_of_lipschitzOnWith {E : Type*} [PseudoMetricSpace E]
    {f : ℝ → E} {C : ℝ≥0} {a b : ℝ} (hab : a ≤ b) (hf : LipschitzOnWith C f (Icc a b)) :
    AbsolutelyContinuousOnInterval f a b := by
  rw [← uIcc_of_le hab] at hf
  exact hf.absolutelyContinuousOnInterval

private lemma integral_coord_eq_of_isAdmissibleTrajectory {ε : ℝ}
    {q u : ℝ → ℝ × ℝ × ℝ} {q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (hadm : IsAdmissibleTrajectory ε q u q₁ t₁) :
    ∀ t ∈ Icc 0 t₁,
      (q t).1 = ∫ s in (0 : ℝ)..t, (u s).1 ∧
      (q t).2.1 = ∫ s in (0 : ℝ)..t, (u s).2.1 ∧
      (q t).2.2 = ∫ s in (0 : ℝ)..t,
        ((u s).2.1 * (q s).1 - (u s).1 * (q s).2.1) / 2 + ε * (u s).2.2 := by
  obtain ⟨ht₁, ⟨C, hlip⟩, hq0, -, hu_meas, hu_mem, hode⟩ := hadm
  have hAC1 : AbsolutelyContinuousOnInterval (fun s ↦ (q s).1) 0 t₁ :=
    absolutelyContinuousOnInterval_of_lipschitzOnWith ht₁
      ((LipschitzWith.prod_fst).comp_lipschitzOnWith hlip)
  have hAC2 : AbsolutelyContinuousOnInterval (fun s ↦ (q s).2.1) 0 t₁ :=
    absolutelyContinuousOnInterval_of_lipschitzOnWith ht₁
      ((LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).comp_lipschitzOnWith hlip)
  have hAC3 : AbsolutelyContinuousOnInterval (fun s ↦ (q s).2.2) 0 t₁ :=
    absolutelyContinuousOnInterval_of_lipschitzOnWith ht₁
      ((LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).comp_lipschitzOnWith hlip)
  have hae_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 t₁),
      deriv (fun r ↦ (q r).1) s = (u s).1 ∧
      deriv (fun r ↦ (q r).2.1) s = (u s).2.1 ∧
      deriv (fun r ↦ (q r).2.2) s =
        ((u s).2.1 * (q s).1 - (u s).1 * (q s).2.1) / 2 + ε * (u s).2.2 := by
    filter_upwards [hode] with s hs
    have hs1 : HasDerivAt (fun r ↦ (q r).1) (u s).1 s := by
      have h := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hs
      have heq : (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
          ((u s).1 • frameX₁ (q s) + (u s).2.1 • frameX₂ (q s) +
            (ε * (u s).2.2) • frameX₃ (q s)) = (u s).1 := by
        dsimp [frameX₁_apply, frameX₂_apply, frameX₃_apply]; ring
      exact heq ▸ h
    have hs2 : HasDerivAt (fun r ↦ (q r).2.1) (u s).2.1 s := by
      have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hs
      have heq : ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
          ((u s).1 • frameX₁ (q s) + (u s).2.1 • frameX₂ (q s) +
            (ε * (u s).2.2) • frameX₃ (q s)) = (u s).2.1 := by
        dsimp [frameX₁_apply, frameX₂_apply, frameX₃_apply]; ring
      exact heq ▸ h
    have hs3 : HasDerivAt (fun r ↦ (q r).2.2)
        (((u s).2.1 * (q s).1 - (u s).1 * (q s).2.1) / 2 + ε * (u s).2.2) s := by
      have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hs
      have heq : ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
          ((u s).1 • frameX₁ (q s) + (u s).2.1 • frameX₂ (q s) +
            (ε * (u s).2.2) • frameX₃ (q s)) =
          ((u s).2.1 * (q s).1 - (u s).1 * (q s).2.1) / 2 + ε * (u s).2.2 := by
        dsimp [frameX₁_apply, frameX₂_apply, frameX₃_apply]; ring
      exact heq ▸ h
    exact ⟨hs1.deriv, hs2.deriv, hs3.deriv⟩
  intro t ht
  have hsub_uIcc : uIcc 0 t ⊆ uIcc 0 t₁ := by
    rw [uIcc_of_le ht₁, uIcc_of_le ht.1]; exact Icc_subset_Icc_right ht.2
  have hsub_Ioc : Ι 0 t ⊆ Icc 0 t₁ := by
    rw [uIoc_of_le ht.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hcongr_ae : ∀ {g₁ g₂ : ℝ → ℝ},
      (∀ᵐ s ∂volume.restrict (Icc 0 t₁), g₁ s = g₂ s) →
      ∫ s in (0 : ℝ)..t, g₁ s = ∫ s in (0 : ℝ)..t, g₂ s := fun {g₁ g₂} h ↦ by
    refine intervalIntegral.integral_congr_ae ?_
    exact (ae_restrict_iff' measurableSet_uIoc).mp (ae_restrict_of_ae_restrict_of_subset hsub_Ioc h)
  have hq10 : (q 0).1 = 0 := by rw [hq0]; rfl
  have hq20 : (q 0).2.1 = 0 := by rw [hq0]; rfl
  have hq30 : (q 0).2.2 = 0 := by rw [hq0]; rfl
  refine ⟨?_, ?_, ?_⟩
  · have hftc := (hAC1.mono hsub_uIcc).integral_deriv_eq_sub
    rw [hq10, sub_zero] at hftc
    exact hftc.symm.trans (hcongr_ae (hae_deriv.mono fun _ h ↦ h.1))
  · have hftc := (hAC2.mono hsub_uIcc).integral_deriv_eq_sub
    rw [hq20, sub_zero] at hftc
    exact hftc.symm.trans (hcongr_ae (hae_deriv.mono fun _ h ↦ h.2.1))
  · have hftc := (hAC3.mono hsub_uIcc).integral_deriv_eq_sub
    rw [hq30, sub_zero] at hftc
    exact hftc.symm.trans (hcongr_ae (hae_deriv.mono fun _ h ↦ h.2.2))

/-- Every admissible trajectory of `P_ε` steering `0` to `q₁` in time `t₁` satisfies
`d_ε(0, q₁) ≤ t₁`. -/
theorem dist_le_of_isAdmissibleTrajectory {ε : ℝ} (hε : 0 < ε)
    {q u : ℝ → ℝ × ℝ × ℝ} {q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (hadm : IsAdmissibleTrajectory ε q u q₁ t₁) :
    dist (toHeisenberg ε hε 0) (toHeisenberg ε hε q₁) ≤ t₁ := by
  have ht₁ := hadm.1
  rcases ht₁.eq_or_lt with rfl | ht₁_pos
  · obtain ⟨-, -, hq0, hqt1, -, -, -⟩ := hadm
    have hq1 : q₁ = 0 := hqt1.symm.trans hq0
    rw [hq1, dist_self]
  · have hint_q := integral_coord_eq_of_isAdmissibleTrajectory hadm
    obtain ⟨-, ⟨C, hlip⟩, hq0, hqt1, hu_meas, hu_mem, -⟩ := hadm
    have hq_cont : ContinuousOn q (Icc 0 t₁) := hlip.continuousOn
    obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) t₁)).exists_bound_of_continuousOn
      hq_cont
    have hM_nn : 0 ≤ M := (norm_nonneg (q 0)).trans (hM 0 (left_mem_Icc.mpr ht₁_pos.le))
    have hu_int : IntegrableOn u (Icc 0 t₁) volume := by
      refine Integrable.of_bound hu_meas 1 ?_
      filter_upwards [hu_mem] with t ht
      exact (norm_le_sqrt_eucNormSq3 _).trans (Real.sqrt_le_one.mpr (mem_controlSet_iff.mp ht))
    have hdist_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦
        dist (toHeisenberg ε hε 0) (toHeisenberg ε hε p)) :=
      continuous_const.dist (toHeisenbergDiffeomorph ε hε).continuous
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    obtain ⟨δ_ball, hδ_pos, hδ_ball⟩ :=
      Metric.continuousAt_iff.mp (hdist_cont.continuousAt (x := q₁)) η hη
    let K : ℝ := 1 + t₁ + M + |ε|
    have hK_pos : 0 < K := by positivity
    obtain ⟨v, hv_cont, hv_mem, hv_l1⟩ := exists_continuous_control_l1_approx ht₁_pos.le
      hu_meas hu_mem (δ := δ_ball / (2 * K)) (by positivity)
    let xₙ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (v s).1
    let yₙ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (v s).2.1
    let zₙ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t,
      ((v s).2.1 * xₙ s - (v s).1 * yₙ s) / 2 + ε * (v s).2.2
    let pₙ : ℝ → ℝ × ℝ × ℝ := fun t ↦ (xₙ t, yₙ t, zₙ t)
    have hxₙ_d : ∀ t : ℝ, HasDerivAt xₙ (v t).1 t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right
        ((continuous_fst.comp hv_cont).intervalIntegrable 0 t)
        (continuous_fst.comp hv_cont).stronglyMeasurable.stronglyMeasurableAtFilter
        (continuous_fst.comp hv_cont).continuousAt
    have hyₙ_d : ∀ t : ℝ, HasDerivAt yₙ (v t).2.1 t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right
        ((continuous_fst.comp (continuous_snd.comp hv_cont)).intervalIntegrable 0 t)
        (continuous_fst.comp
          (continuous_snd.comp hv_cont)).stronglyMeasurable.stronglyMeasurableAtFilter
        (continuous_fst.comp (continuous_snd.comp hv_cont)).continuousAt
    have hz_cont : Continuous (fun s ↦
        ((v s).2.1 * xₙ s - (v s).1 * yₙ s) / 2 + ε * (v s).2.2) := by
      have hx_c : Continuous xₙ := continuous_iff_continuousAt.mpr fun t ↦ (hxₙ_d t).continuousAt
      have hy_c : Continuous yₙ := continuous_iff_continuousAt.mpr fun t ↦ (hyₙ_d t).continuousAt
      fun_prop
    have hzₙ_d : ∀ t : ℝ, HasDerivAt zₙ
        (((v t).2.1 * xₙ t - (v t).1 * yₙ t) / 2 + ε * (v t).2.2) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right (hz_cont.intervalIntegrable 0 t)
        hz_cont.stronglyMeasurable.stronglyMeasurableAtFilter hz_cont.continuousAt
    have hpₙ_d : ∀ t : ℝ, HasDerivAt pₙ
        ((v t).1 • frameX₁ (pₙ t) + (v t).2.1 • frameX₂ (pₙ t) +
          (ε * (v t).2.2) • frameX₃ (pₙ t)) t := fun t ↦ by
      have hd := (hxₙ_d t).prodMk ((hyₙ_d t).prodMk (hzₙ_d t))
      have heq : ((v t).1, (v t).2.1,
          ((v t).2.1 * xₙ t - (v t).1 * yₙ t) / 2 + ε * (v t).2.2) =
          (v t).1 • frameX₁ (pₙ t) + (v t).2.1 • frameX₂ (pₙ t) +
            (ε * (v t).2.2) • frameX₃ (pₙ t) := by
        ext <;> simp [pₙ, frameX₁_apply, frameX₂_apply, frameX₃_apply]; ring
      exact heq ▸ hd
    have hpₙ_c1 : ContDiffOn ℝ 1 pₙ (Icc 0 t₁) := by
      refine (contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hpₙ_d t).differentiableAt, ?_⟩).contDiffOn
      have hderiv_eq : deriv pₙ = fun t ↦
          (v t).1 • frameX₁ (pₙ t) + (v t).2.1 • frameX₂ (pₙ t) +
            (ε * (v t).2.2) • frameX₃ (pₙ t) := funext fun t ↦ (hpₙ_d t).deriv
      rw [hderiv_eq]
      have hp_c : Continuous pₙ := continuous_iff_continuousAt.mpr fun t ↦ (hpₙ_d t).continuousAt
      have hX1 : Continuous (fun t ↦ frameX₁ (pₙ t)) := by
        simp only [frameX₁_apply]; fun_prop
      have hX2 : Continuous (fun t ↦ frameX₂ (pₙ t)) := by
        simp only [frameX₂_apply]; fun_prop
      have hX3 : Continuous (fun t ↦ frameX₃ (pₙ t)) := by
        simp only [frameX₃_apply]; fun_prop
      exact (((continuous_fst.comp hv_cont).smul hX1).add
        ((continuous_fst.comp (continuous_snd.comp hv_cont)).smul hX2)).add
        ((continuous_const.mul (continuous_snd.comp (continuous_snd.comp hv_cont))).smul hX3)
    have hpₙ_dist : dist (toHeisenberg ε hε 0) (toHeisenberg ε hε (pₙ t₁)) ≤ t₁ := by
      refine dist_le_of_contDiffOn_admissible hε ht₁_pos.le hpₙ_c1
        (by simp [pₙ, xₙ, yₙ, zₙ]) rfl (fun t _ ↦ hv_mem t) fun t ht ↦ ?_
      rw [(hpₙ_d t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht₁_pos t ht)]
    have hv_int_icc : IntegrableOn (fun s ↦ ‖v s - u s‖) (Icc 0 t₁) volume :=
      ((hv_cont.continuousOn.integrableOn_Icc).sub hu_int).norm
    have hv_ii : IntervalIntegrable (fun s ↦ ‖v s - u s‖) volume 0 t₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁_pos.le).mpr hv_int_icc
    have hx_diff (t : ℝ) (ht : t ∈ Icc 0 t₁) :
        |xₙ t - (q t).1| ≤ ∫ s in (0 : ℝ)..t₁, ‖v s - u s‖ := by
      rw [(hint_q t ht).1]
      dsimp only [xₙ]
      have hi1 : IntervalIntegrable (fun s ↦ (v s).1) volume 0 t :=
        (continuous_fst.comp hv_cont).intervalIntegrable 0 t
      have hi2_on : IntegrableOn (fun s ↦ (u s).1) (Icc 0 t) volume :=
        IntegrableOn.mono_set ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).integrable_comp hu_int)
          (Icc_subset_Icc_right ht.2)
      have hi2 : IntervalIntegrable (fun s ↦ (u s).1) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hi2_on
      have hsub_ii : IntervalIntegrable (fun s ↦ ‖v s - u s‖) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hv_int_icc.mono_set (Icc_subset_Icc_right ht.2))
      rw [← intervalIntegral.integral_sub hi1 hi2]
      calc |∫ s in (0 : ℝ)..t, (v s).1 - (u s).1|
          ≤ ∫ s in (0 : ℝ)..t, ‖(v s).1 - (u s).1‖ := by
            change ‖∫ s in (0 : ℝ)..t, (v s).1 - (u s).1‖ ≤ _
            exact intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, ‖v s - u s‖ := by
            refine intervalIntegral.integral_mono_on ht.1 (hi1.sub hi2).norm hsub_ii fun s _ ↦ ?_
            exact le_max_left _ _
        _ ≤ ∫ s in (0 : ℝ)..t₁, ‖v s - u s‖ := by
            rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht₁_pos.le]
            exact setIntegral_mono_set (hv_int_icc.mono_set Ioc_subset_Icc_self)
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall fun _ h ↦ Ioc_subset_Ioc_right ht.2 h)
    have hy_diff (t : ℝ) (ht : t ∈ Icc 0 t₁) :
        |yₙ t - (q t).2.1| ≤ ∫ s in (0 : ℝ)..t₁, ‖v s - u s‖ := by
      rw [(hint_q t ht).2.1]
      dsimp only [yₙ]
      have hi1 : IntervalIntegrable (fun s ↦ (v s).2.1) volume 0 t :=
        (continuous_fst.comp (continuous_snd.comp hv_cont)).intervalIntegrable 0 t
      have hi2_on : IntegrableOn (fun s ↦ (u s).2.1) (Icc 0 t) volume :=
        IntegrableOn.mono_set
          (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).integrable_comp hu_int)
          (Icc_subset_Icc_right ht.2)
      have hi2 : IntervalIntegrable (fun s ↦ (u s).2.1) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hi2_on
      have hsub_ii : IntervalIntegrable (fun s ↦ ‖v s - u s‖) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hv_int_icc.mono_set (Icc_subset_Icc_right ht.2))
      rw [← intervalIntegral.integral_sub hi1 hi2]
      calc |∫ s in (0 : ℝ)..t, (v s).2.1 - (u s).2.1|
          ≤ ∫ s in (0 : ℝ)..t, ‖(v s).2.1 - (u s).2.1‖ := by
            change ‖∫ s in (0 : ℝ)..t, (v s).2.1 - (u s).2.1‖ ≤ _
            exact intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, ‖v s - u s‖ := by
            refine intervalIntegral.integral_mono_on ht.1 (hi1.sub hi2).norm hsub_ii fun s _ ↦ ?_
            exact (le_max_left _ _).trans (le_max_right _ _)
        _ ≤ ∫ s in (0 : ℝ)..t₁, ‖v s - u s‖ := by
            rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht₁_pos.le]
            exact setIntegral_mono_set (hv_int_icc.mono_set Ioc_subset_Icc_self)
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall fun _ h ↦ Ioc_subset_Ioc_right ht.2 h)
    have hz_diff : |zₙ t₁ - (q t₁).2.2| ≤ K * ∫ s in (0 : ℝ)..t₁, ‖v s - u s‖ := by
      have ht1_icc : t₁ ∈ Icc 0 t₁ := right_mem_Icc.mpr ht₁_pos.le
      rw [(hint_q t₁ ht1_icc).2.2]
      dsimp only [zₙ]
      set g₁ : ℝ → ℝ := fun s ↦ ((v s).2.1 * xₙ s - (v s).1 * yₙ s) / 2 + ε * (v s).2.2
      set g₂ : ℝ → ℝ := fun s ↦ ((u s).2.1 * (q s).1 - (u s).1 * (q s).2.1) / 2 + ε * (u s).2.2
      have hi1 : IntervalIntegrable g₁ volume 0 t₁ := hz_cont.intervalIntegrable 0 t₁
      have hi2 : IntervalIntegrable g₂ volume 0 t₁ := by
        refine IntervalIntegrable.add ?_ ?_
        · have hu21_int : IntegrableOn (fun s ↦ (u s).2.1 * (q s).1) (Icc 0 t₁) volume := by
            refine Integrable.of_bound
              ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
                (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).integrable_comp
                hu_int).aestronglyMeasurable.mul
                ((continuous_fst.comp_continuousOn hq_cont).aestronglyMeasurable
                  measurableSet_Icc))
              (1 * M) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc, hu_mem] with s hs_icc hus
            have hu2 : |(u s).2.1| ≤ 1 := by
              have := mem_controlSet_iff.mp hus
              exact abs_le.mpr ⟨by nlinarith [sq_nonneg (u s).1, sq_nonneg (u s).2.2],
                by nlinarith [sq_nonneg (u s).1, sq_nonneg (u s).2.2]⟩
            have hq1 : |(q s).1| ≤ M :=
              (show ‖(q s).1‖ ≤ ‖q s‖ from le_max_left _ _).trans (hM s hs_icc)
            simpa only [Real.norm_eq_abs, abs_mul] using
              mul_le_mul hu2 hq1 (abs_nonneg _) zero_le_one
          have hu12_int : IntegrableOn (fun s ↦ (u s).1 * (q s).2.1) (Icc 0 t₁) volume := by
            refine Integrable.of_bound
              (((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).integrable_comp
                hu_int).aestronglyMeasurable.mul
                (((continuous_fst.comp continuous_snd).comp_continuousOn
                  hq_cont).aestronglyMeasurable measurableSet_Icc))
              (1 * M) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc, hu_mem] with s hs_icc hus
            have hu1 : |(u s).1| ≤ 1 := by
              have := mem_controlSet_iff.mp hus
              exact abs_le.mpr ⟨by nlinarith [sq_nonneg (u s).2.1, sq_nonneg (u s).2.2],
                by nlinarith [sq_nonneg (u s).2.1, sq_nonneg (u s).2.2]⟩
            have hq2 : |(q s).2.1| ≤ M :=
              (show ‖(q s).2.1‖ ≤ ‖q s‖ from
                (le_max_left _ _).trans (le_max_right _ _)).trans (hM s hs_icc)
            simpa only [Real.norm_eq_abs, abs_mul] using
              mul_le_mul hu1 hq2 (abs_nonneg _) zero_le_one
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁_pos.le).mpr
            ((hu21_int.sub hu12_int).div_const 2)
        · have hu3_int : IntegrableOn (fun s ↦ ε * (u s).2.2) (Icc 0 t₁) volume :=
            (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
              (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).integrable_comp hu_int).const_mul ε
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁_pos.le).mpr hu3_int
      rw [← intervalIntegral.integral_sub hi1 hi2]
      set L := ∫ s in (0 : ℝ)..t₁, ‖v s - u s‖
      have hL_nn : 0 ≤ L := intervalIntegral.integral_nonneg ht₁_pos.le fun _ _ ↦ norm_nonneg _
      have hpt : ∀ᵐ s ∂volume.restrict (Icc 0 t₁),
          |g₁ s - g₂ s| ≤ L + (M + |ε|) * ‖v s - u s‖ := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hu_mem] with s hs_icc hus
        have hv1 : |(v s).1| ≤ 1 := by
          have := mem_controlSet_iff.mp (hv_mem s)
          exact abs_le.mpr ⟨by nlinarith [sq_nonneg (v s).2.1, sq_nonneg (v s).2.2],
            by nlinarith [sq_nonneg (v s).2.1, sq_nonneg (v s).2.2]⟩
        have hv2 : |(v s).2.1| ≤ 1 := by
          have := mem_controlSet_iff.mp (hv_mem s)
          exact abs_le.mpr ⟨by nlinarith [sq_nonneg (v s).1, sq_nonneg (v s).2.2],
            by nlinarith [sq_nonneg (v s).1, sq_nonneg (v s).2.2]⟩
        have hq1 : |(q s).1| ≤ M :=
          (show ‖(q s).1‖ ≤ ‖q s‖ from le_max_left _ _).trans (hM s hs_icc)
        have hq2 : |(q s).2.1| ≤ M :=
          (show ‖(q s).2.1‖ ≤ ‖q s‖ from
            (le_max_left _ _).trans (le_max_right _ _)).trans (hM s hs_icc)
        have hd1 : |(v s).1 - (u s).1| ≤ ‖v s - u s‖ := le_max_left _ _
        have hd2 : |(v s).2.1 - (u s).2.1| ≤ ‖v s - u s‖ :=
          (le_max_left _ _).trans (le_max_right _ _)
        have hd3 : |(v s).2.2 - (u s).2.2| ≤ ‖v s - u s‖ :=
          (le_max_right _ _).trans (le_max_right _ _)
        have halg : g₁ s - g₂ s =
            ((v s).2.1 * (xₙ s - (q s).1) + ((v s).2.1 - (u s).2.1) * (q s).1 -
              ((v s).1 * (yₙ s - (q s).2.1) + ((v s).1 - (u s).1) * (q s).2.1)) / 2 +
            ε * ((v s).2.2 - (u s).2.2) := by
          dsimp only [g₁, g₂]; ring
        rw [halg]
        have htri1 : |((v s).2.1 * (xₙ s - (q s).1) + ((v s).2.1 - (u s).2.1) * (q s).1 -
              ((v s).1 * (yₙ s - (q s).2.1) + ((v s).1 - (u s).1) * (q s).2.1)) / 2 +
            ε * ((v s).2.2 - (u s).2.2)| ≤
            |(v s).2.1 * (xₙ s - (q s).1) + ((v s).2.1 - (u s).2.1) * (q s).1 -
              ((v s).1 * (yₙ s - (q s).2.1) + ((v s).1 - (u s).1) * (q s).2.1)| / 2 +
            |ε * ((v s).2.2 - (u s).2.2)| := by
          calc _ ≤ |((v s).2.1 * (xₙ s - (q s).1) + ((v s).2.1 - (u s).2.1) * (q s).1 -
                ((v s).1 * (yₙ s - (q s).2.1) + ((v s).1 - (u s).1) * (q s).2.1)) / 2| +
              |ε * ((v s).2.2 - (u s).2.2)| := abs_add_le _ _
            _ = _ := by rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]
        have htri2 : |(v s).2.1 * (xₙ s - (q s).1) + ((v s).2.1 - (u s).2.1) * (q s).1 -
              ((v s).1 * (yₙ s - (q s).2.1) + ((v s).1 - (u s).1) * (q s).2.1)| ≤
            |(v s).2.1| * |xₙ s - (q s).1| + |(v s).2.1 - (u s).2.1| * |(q s).1| +
            (|(v s).1| * |yₙ s - (q s).2.1| + |(v s).1 - (u s).1| * |(q s).2.1|) := by
          calc _ ≤ |(v s).2.1 * (xₙ s - (q s).1) + ((v s).2.1 - (u s).2.1) * (q s).1| +
                |(v s).1 * (yₙ s - (q s).2.1) + ((v s).1 - (u s).1) * (q s).2.1| :=
                abs_sub _ _
            _ ≤ (|(v s).2.1 * (xₙ s - (q s).1)| + |((v s).2.1 - (u s).2.1) * (q s).1|) +
                (|(v s).1 * (yₙ s - (q s).2.1)| + |((v s).1 - (u s).1) * (q s).2.1|) := by
                gcongr <;> exact abs_add_le _ _
            _ = _ := by simp only [abs_mul]
        have hxL := hx_diff s hs_icc
        have hyL := hy_diff s hs_icc
        have hm1 : |(v s).2.1| * |xₙ s - (q s).1| ≤ 1 * L :=
          mul_le_mul hv2 hxL (abs_nonneg _) zero_le_one
        have hm2 : |(v s).2.1 - (u s).2.1| * |(q s).1| ≤ ‖v s - u s‖ * M :=
          mul_le_mul hd2 hq1 (abs_nonneg _) (norm_nonneg _)
        have hm3 : |(v s).1| * |yₙ s - (q s).2.1| ≤ 1 * L :=
          mul_le_mul hv1 hyL (abs_nonneg _) zero_le_one
        have hm4 : |(v s).1 - (u s).1| * |(q s).2.1| ≤ ‖v s - u s‖ * M :=
          mul_le_mul hd1 hq2 (abs_nonneg _) (norm_nonneg _)
        have hm5 : |ε * ((v s).2.2 - (u s).2.2)| ≤ |ε| * ‖v s - u s‖ := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd3 (abs_nonneg _)
        linarith
      have hrhs_int : IntervalIntegrable (fun s ↦ L + (M + |ε|) * ‖v s - u s‖) volume 0 t₁ :=
        intervalIntegrable_const.add (hv_ii.const_mul (M + |ε|))
      calc |∫ s in (0 : ℝ)..t₁, g₁ s - g₂ s|
          ≤ ∫ s in (0 : ℝ)..t₁, ‖g₁ s - g₂ s‖ := by
            change ‖∫ s in (0 : ℝ)..t₁, g₁ s - g₂ s‖ ≤ _
            exact intervalIntegral.norm_integral_le_integral_norm ht₁_pos.le
        _ ≤ ∫ s in (0 : ℝ)..t₁, L + (M + |ε|) * ‖v s - u s‖ := by
            refine intervalIntegral.integral_mono_ae_restrict ht₁_pos.le (hi1.sub hi2).norm
              hrhs_int ?_
            exact hpt.mono fun s hs ↦ by simpa only [Real.norm_eq_abs] using hs
        _ = t₁ * L + (M + |ε|) * L := by
            rw [intervalIntegral.integral_add intervalIntegrable_const
              (hv_ii.const_mul (M + |ε|)),
              intervalIntegral.integral_const, smul_eq_mul, sub_zero,
              intervalIntegral.integral_const_mul]
        _ ≤ K * L := by
            have : (t₁ + M + |ε|) * L ≤ K * L :=
              mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hL_nn
            linarith
    have hL_nn : 0 ≤ ∫ s in (0 : ℝ)..t₁, ‖v s - u s‖ :=
      intervalIntegral.integral_nonneg ht₁_pos.le fun _ _ ↦ norm_nonneg _
    have hK_ge_one : 1 ≤ K := by dsimp [K]; linarith [ht₁_pos.le, hM_nn, abs_nonneg ε]
    have hnorm_diff : ‖pₙ t₁ - q₁‖ < δ_ball := by
      rw [← hqt1]
      have ht1_icc : t₁ ∈ Icc 0 t₁ := right_mem_Icc.mpr ht₁_pos.le
      have hx1 := (hx_diff t₁ ht1_icc).trans (le_mul_of_one_le_left hL_nn hK_ge_one)
      have hy1 := (hy_diff t₁ ht1_icc).trans (le_mul_of_one_le_left hL_nn hK_ge_one)
      have hmax : ‖pₙ t₁ - q t₁‖ ≤ K * ∫ s in (0 : ℝ)..t₁, ‖v s - u s‖ := by
        change max ‖xₙ t₁ - (q t₁).1‖ (max ‖yₙ t₁ - (q t₁).2.1‖ ‖zₙ t₁ - (q t₁).2.2‖) ≤ _
        exact max_le hx1 (max_le hy1 hz_diff)
      calc ‖pₙ t₁ - q t₁‖ ≤ K * ∫ s in (0 : ℝ)..t₁, ‖v s - u s‖ := hmax
        _ < K * (δ_ball / (2 * K)) := mul_lt_mul_of_pos_left hv_l1 hK_pos
        _ = δ_ball / 2 := by field_simp [hK_pos.ne']
        _ < δ_ball := half_lt_self hδ_pos
    have hdist_diff : dist (dist (toHeisenberg ε hε 0) (toHeisenberg ε hε (pₙ t₁)))
        (dist (toHeisenberg ε hε 0) (toHeisenberg ε hε q₁)) < η :=
      hδ_ball hnorm_diff
    rw [Real.dist_eq] at hdist_diff
    linarith [abs_lt.mp hdist_diff |>.1, hpₙ_dist]

/-- **Global controllability of `P_ε`** (Section 2): every `q₁ ∈ ℝ³` is steered from `0` by an
admissible trajectory of `P_ε` in time `d_ε(0, q₁)`. -/
theorem exists_isAdmissibleTrajectory {ε : ℝ} (hε : 0 < ε) (q₁ : ℝ × ℝ × ℝ) :
    ∃ q u, IsAdmissibleTrajectory ε q u q₁
      (dist (toHeisenberg ε hε 0) (toHeisenberg ε hε q₁)) := by
  set r := dist (toHeisenberg ε hε 0) (toHeisenberg ε hε q₁)
  have hr : 0 ≤ r := dist_nonneg
  obtain ⟨V, hVq, hVr⟩ := TauCeti.Manifold.exists_riemannianExp_eq_and_norm_eq_dist
    (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := HeisenbergSpace ε hε)
    (expDomain_heisenbergSpace_eq_univ (toHeisenberg ε hε 0)) (toHeisenberg ε hε q₁)
  set v₀ := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0) V
  have hv_eq : V = (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm v₀ := by
    simp [v₀]
  have hcart : cartExpEps ε v₀ = q₁ := by
    have h1 := riemannianExp_heisenbergSpace_eq hε v₀
    rw [← hv_eq, hVq] at h1
    exact (toHeisenberg ε hε).injective h1.symm
  rcases hr.eq_or_lt with hr0 | hrpos
  · have hV0 : V = 0 := norm_eq_zero.mp (hVr.trans hr0.symm)
    have hv0_zero : v₀ = 0 := by simp [v₀, hV0]
    have hq1_zero : q₁ = 0 := by rw [← hcart, hv0_zero, cartExpEps_zero]
    rw [← hr0]
    refine ⟨fun _ ↦ 0, fun _ ↦ 0, le_rfl, ⟨0, (LipschitzWith.const 0).lipschitzOnWith⟩,
      rfl, hq1_zero.symm, aestronglyMeasurable_const, ?_, ?_⟩ <;> simp
  · let w := r⁻¹ • v₀
    let q : ℝ → ℝ × ℝ × ℝ := fun t ↦ cartExpEps ε (t • w)
    let u : ℝ → ℝ × ℝ × ℝ := fun t ↦
      (deriv q t).1 • (1, 0, 0) + (deriv q t).2.1 • (0, 1, 0) +
        (contactOneForm (q t) (deriv q t) / ε) • (0, 0, 1)
    have hq_smooth : ContDiff ℝ ω q :=
      (contDiff_cartExpEps ε).comp (contDiff_id.smul contDiff_const)
    have hq_diff : Differentiable ℝ q := hq_smooth.differentiable (by simp)
    have hq_c1 : ContDiff ℝ 1 q := hq_smooth.of_le (by simp)
    have hq0 : q 0 = 0 := by simp [q]
    have hqr : q r = q₁ := by
      dsimp [q, w]
      rw [smul_smul, mul_inv_cancel₀ hrpos.ne', one_smul, hcart]
    have hu_cont : Continuous u := by
      have hd_cont : Continuous (deriv q) := hq_c1.continuous_deriv le_rfl
      have hq_cont : Continuous q := hq_c1.continuous
      dsimp only [u]; simp only [contactOneForm_apply]
      fun_prop
    have hode : ∀ t ∈ Icc 0 r, deriv q t =
        (u t).1 • frameX₁ (q t) + (u t).2.1 • frameX₂ (q t) +
          (ε * (u t).2.2) • frameX₃ (q t) := by
      intro t _
      have hu1 : (u t).1 = (deriv q t).1 := by simp [u]
      have hu2 : (u t).2.1 = (deriv q t).2.1 := by simp [u]
      have hu3 : (u t).2.2 = contactOneForm (q t) (deriv q t) / ε := by simp [u]
      rw [hu1, hu2, hu3, mul_div_cancel₀ _ hε.ne']
      exact eq_frame_expansion (q t) (deriv q t)
    have hu_mem : ∀ t ∈ Icc 0 r, u t ∈ controlSet := by
      intro t _
      rw [mem_controlSet_iff]
      have hspeed : heisenbergBilinearForm ε (q t) (deriv q t) (deriv q t) = 1 := by
        let γ : ℝ → HeisenbergSpace ε hε := fun s ↦ toHeisenberg ε hε (q s)
        have hgeo := isGeodesicCurve_cartExpEps hε w
        have hvel_eq : tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)
            (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t) = deriv q t := by
          have hmd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε) (q t)
              ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)).symm.toContinuousLinearMap) :=
            (hasFDerivAt_id (q t)).hasMFDerivAt
          have hcv := hmd.mdifferentiableAt.curveVelocity_comp_mfderiv (hq_diff t).hasDerivAt
          rw [hmd.mfderiv] at hcv
          change TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t =
            (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)).symm (deriv q t) at hcv
          rw [hcv, ContinuousLinearEquiv.apply_symm_apply]
        have hW : ‖(tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm w‖ = 1 := by
          have hmap : (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε 0)).symm w =
              r⁻¹ • V := by
            simp [w, hv_eq]
          rw [hmap, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hrpos.le), hVr,
            inv_mul_cancel₀ hrpos.ne']
        have hnorm_t : ‖TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t‖ = 1 := by
          have hconst := hgeo.isGeodesicCurveOn.norm_curveVelocityWithin_eq
            isPreconnected_univ (mem_univ t) (mem_univ (0 : ℝ))
          rw [TauCeti.Manifold.curveVelocityWithin_univ] at hconst
          have hb := hgeo.base_eq
          have hinit := hgeo.velocity_eq
          rw [TauCeti.Manifold.curveVelocityWithin_univ] at hinit
          change ‖TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t‖ = 1
          rw [hconst]
          have hnc : ∀ {p₁ p₂ : HeisenbergSpace ε hε} (hp : p₁ = p₂)
              (v : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p₁),
              ‖cast (congrArg (TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ)) hp) v‖ = ‖v‖ :=
            fun hp _ ↦ by subst hp; rfl
          rw [← hnc hb, hinit, hW]
        have hsq := heisenbergSpace_norm_sq_eq (γ t)
          (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ t)
        rw [hnorm_t, one_pow, hvel_eq] at hsq
        simp only [γ, ofHeisenberg_toHeisenberg] at hsq
        rw [heisenbergBilinearForm_apply, ← sq, ← sq, mul_assoc, ← sq]
        exact hsq.symm
      rw [heisenbergBilinearForm_apply] at hspeed
      have hu1 : (u t).1 = (deriv q t).1 := by simp [u]
      have hu2 : (u t).2.1 = (deriv q t).2.1 := by simp [u]
      have hu3 : (u t).2.2 = contactOneForm (q t) (deriv q t) / ε := by simp [u]
      rw [hu1, hu2, hu3]
      have halg : (deriv q t).1 ^ 2 + (deriv q t).2.1 ^ 2 +
          (contactOneForm (q t) (deriv q t) / ε) ^ 2 =
          (deriv q t).1 * (deriv q t).1 + (deriv q t).2.1 * (deriv q t).2.1 +
            (ε ^ 2)⁻¹ * contactOneForm (q t) (deriv q t) * contactOneForm (q t) (deriv q t) := by
        field_simp [hε.ne']
      linarith
    exact ⟨q, u, isAdmissibleTrajectory_of_contDiff hrpos.le hq_c1 hq0 hqr
      hu_cont.aestronglyMeasurable hu_mem hode⟩

/-- **Existence and characterization of time-optimal trajectories in `P_ε`** (Section 2):
an admissible trajectory `(q, u)` steering `0` to `q₁` on `[0, t₁]` is time-optimal if and only if
`t₁ = d_ε(0, q₁)`. -/
theorem isTimeOptimalTrajectory_iff_dist_eq {ε : ℝ} (hε : 0 < ε)
    {q u : ℝ → ℝ × ℝ × ℝ} {q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ} :
    IsTimeOptimalTrajectory ε q u q₁ t₁ ↔
      IsAdmissibleTrajectory ε q u q₁ t₁ ∧
        t₁ = dist (toHeisenberg ε hε 0) (toHeisenberg ε hε q₁) := by
  constructor
  · rintro ⟨hadm, hopt⟩
    refine ⟨hadm, le_antisymm ?_ (dist_le_of_isAdmissibleTrajectory hε hadm)⟩
    obtain ⟨q', u', hadm'⟩ := exists_isAdmissibleTrajectory hε q₁
    exact hopt q' u' _ hadm'
  · rintro ⟨hadm, rfl⟩
    exact ⟨hadm, fun q' u' t₁' hadm' ↦ dist_le_of_isAdmissibleTrajectory hε hadm'⟩

private lemma isAdmissibleTrajectory_shift {ε : ℝ} {q u : ℝ → ℝ × ℝ × ℝ} {q₁ : ℝ × ℝ × ℝ}
    {t₁ a b : ℝ} (hadm : IsAdmissibleTrajectory ε q u q₁ t₁)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ t₁) :
    let p := Heisenberg.symmInv (q a)
    IsAdmissibleTrajectory ε (fun s ↦ Heisenberg.symmMul p (q (a + s)))
      (fun s ↦ u (a + s)) (Heisenberg.symmMul p (q b)) (b - a) := by
  obtain ⟨-, ⟨C, hlip⟩, -, -, hu_meas, hu_mem, hode⟩ := hadm
  intro p
  let q' : ℝ → ℝ × ℝ × ℝ := fun s ↦ Heisenberg.symmMul p (q (a + s))
  let u' : ℝ → ℝ × ℝ × ℝ := fun s ↦ u (a + s)
  have hL_lip : LipschitzWith (1 + |p.1| + |p.2.1|).toNNReal (Heisenberg.symmLeftMul p) := by
    refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
    have hsub1 : (Heisenberg.symmLeftMul p v₁ - Heisenberg.symmLeftMul p v₂).1 = v₁.1 - v₂.1 := by
      simp [Heisenberg.symmLeftMul_def]
    have hsub2 : (Heisenberg.symmLeftMul p v₁ - Heisenberg.symmLeftMul p v₂).2.1 =
        v₁.2.1 - v₂.2.1 := by
      simp [Heisenberg.symmLeftMul_def]
    have hsub3 : (Heisenberg.symmLeftMul p v₁ - Heisenberg.symmLeftMul p v₂).2.2 =
        (v₁.2.2 - v₂.2.2) + (p.1 * (v₁.2.1 - v₂.2.1) - p.2.1 * (v₁.1 - v₂.1)) / 2 := by
      simp only [Prod.snd_sub, Heisenberg.symmLeftMul_def, Heisenberg.symmMul_def]
      ring
    have h1 : ‖(Heisenberg.symmLeftMul p v₁ - Heisenberg.symmLeftMul p v₂).1‖ ≤ ‖v₁ - v₂‖ := by
      rw [hsub1]; exact le_max_left _ _
    have h2 : ‖(Heisenberg.symmLeftMul p v₁ - Heisenberg.symmLeftMul p v₂).2.1‖ ≤ ‖v₁ - v₂‖ := by
      rw [hsub2]; exact (le_max_left _ _).trans (le_max_right _ _)
    have h3 : ‖(Heisenberg.symmLeftMul p v₁ - Heisenberg.symmLeftMul p v₂).2.2‖ ≤
        (1 + |p.1| + |p.2.1|) * ‖v₁ - v₂‖ := by
      rw [hsub3, Real.norm_eq_abs]
      have ha1 : |v₁.1 - v₂.1| ≤ ‖v₁ - v₂‖ := le_max_left _ _
      have ha2 : |v₁.2.1 - v₂.2.1| ≤ ‖v₁ - v₂‖ := (le_max_left _ _).trans (le_max_right _ _)
      have ha3 : |v₁.2.2 - v₂.2.2| ≤ ‖v₁ - v₂‖ := (le_max_right _ _).trans (le_max_right _ _)
      have htri := abs_add_le (v₁.2.2 - v₂.2.2)
        ((p.1 * (v₁.2.1 - v₂.2.1) - p.2.1 * (v₁.1 - v₂.1)) / 2)
      have htri2 : |(p.1 * (v₁.2.1 - v₂.2.1) - p.2.1 * (v₁.1 - v₂.1)) / 2| ≤
          (|p.1| * |v₁.2.1 - v₂.2.1| + |p.2.1| * |v₁.1 - v₂.1|) := by
        rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]
        have := (abs_sub (p.1 * (v₁.2.1 - v₂.2.1)) (p.2.1 * (v₁.1 - v₂.1)))
        simp only [abs_mul] at this
        linarith [abs_nonneg (p.1 * (v₁.2.1 - v₂.2.1) - p.2.1 * (v₁.1 - v₂.1))]
      calc |v₁.2.2 - v₂.2.2 + (p.1 * (v₁.2.1 - v₂.2.1) - p.2.1 * (v₁.1 - v₂.1)) / 2|
          ≤ ‖v₁ - v₂‖ + (|p.1| * ‖v₁ - v₂‖ + |p.2.1| * ‖v₁ - v₂‖) := by
            nlinarith [abs_nonneg p.1, abs_nonneg p.2.1]
        _ = (1 + |p.1| + |p.2.1|) * ‖v₁ - v₂‖ := by ring
    have hK_ge : 1 ≤ 1 + |p.1| + |p.2.1| := by linarith [abs_nonneg p.1, abs_nonneg p.2.1]
    have hle : ‖Heisenberg.symmLeftMul p v₁ - Heisenberg.symmLeftMul p v₂‖ ≤
        (1 + |p.1| + |p.2.1|) * ‖v₁ - v₂‖ := by
      change max ‖(Heisenberg.symmLeftMul p v₁ - Heisenberg.symmLeftMul p v₂).1‖
        (max ‖(Heisenberg.symmLeftMul p v₁ - Heisenberg.symmLeftMul p v₂).2.1‖
          ‖(Heisenberg.symmLeftMul p v₁ - Heisenberg.symmLeftMul p v₂).2.2‖) ≤ _
      exact max_le (h1.trans (le_mul_of_one_le_left (norm_nonneg _) hK_ge))
        (max_le (h2.trans (le_mul_of_one_le_left (norm_nonneg _) hK_ge)) h3)
    rw [dist_eq_norm, dist_eq_norm]
    exact hle.trans (mul_le_mul_of_nonneg_right
      (Real.le_coe_toNNReal (1 + |p.1| + |p.2.1|)) (norm_nonneg _))
  have hshift_lip : LipschitzOnWith C (fun s ↦ q (a + s)) (Icc 0 (b - a)) := by
    intro s hs r hr
    have hs' : a + s ∈ Icc 0 t₁ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hr' : a + r ∈ Icc 0 t₁ := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    simpa [edist_dist, Real.dist_eq, add_sub_add_left_eq_sub] using hlip hs' hr'
  have hq'_lip : LipschitzOnWith ((1 + |p.1| + |p.2.1|).toNNReal * C) q' (Icc 0 (b - a)) :=
    (hL_lip.comp_lipschitzOnWith hshift_lip)
  have hmap_le : Measure.map (fun s : ℝ ↦ a + s) (volume.restrict (Icc 0 (b - a))) ≤
      volume.restrict (Icc 0 t₁) := by
    rw [Measure.le_iff]
    intro A hA
    rw [Measure.map_apply (measurable_const_add a) hA,
      Measure.restrict_apply ((measurable_const_add a) hA),
      Measure.restrict_apply hA]
    have hpre_sub : (fun s ↦ a + s) ⁻¹' A ∩ Icc 0 (b - a) ⊆
        (fun s ↦ a + s) ⁻¹' (A ∩ Icc 0 t₁) := by
      intro s ⟨hsA, hs0, hsb⟩
      exact ⟨hsA, by linarith, by linarith⟩
    calc volume ((fun s ↦ a + s) ⁻¹' A ∩ Icc 0 (b - a))
        ≤ volume ((fun s ↦ a + s) ⁻¹' (A ∩ Icc 0 t₁)) := measure_mono hpre_sub
      _ = volume (A ∩ Icc 0 t₁) := by
          rw [← Measure.map_apply (measurable_const_add a) (hA.inter measurableSet_Icc),
            (measurePreserving_add_left volume a).map_eq]
  have hqmp : QuasiMeasurePreserving (fun s : ℝ ↦ a + s)
      (volume.restrict (Icc 0 (b - a))) (volume.restrict (Icc 0 t₁)) :=
    ⟨(measurable_const_add a).aemeasurable, Measure.absolutelyContinuous_of_le hmap_le⟩
  have hu'_meas : AEStronglyMeasurable u' (volume.restrict (Icc 0 (b - a))) :=
    hu_meas.comp_quasiMeasurePreserving hqmp
  have hu'_mem : ∀ᵐ s ∂volume.restrict (Icc 0 (b - a)), u' s ∈ controlSet :=
    hqmp.ae hu_mem
  have hode' : ∀ᵐ s ∂volume.restrict (Icc 0 (b - a)), HasDerivAt q'
      ((u' s).1 • frameX₁ (q' s) + (u' s).2.1 • frameX₂ (q' s) +
        (ε * (u' s).2.2) • frameX₃ (q' s)) s := by
    filter_upwards [hqmp.ae hode] with s hs
    have hs_add : HasDerivAt (fun r ↦ q (a + r))
        ((u (a + s)).1 • frameX₁ (q (a + s)) + (u (a + s)).2.1 • frameX₂ (q (a + s)) +
          (ε * (u (a + s)).2.2) • frameX₃ (q (a + s))) s := by
      have h_add : HasDerivAt (fun r : ℝ ↦ a + r) 1 s := by
        simpa using (hasDerivAt_id s).const_add a
      exact (hs.scomp s h_add).congr_deriv (one_smul _ _)
    have hL_deriv : HasFDerivAt (Heisenberg.symmLeftMul p)
        (fderiv ℝ (Heisenberg.symmLeftMul p) (q (a + s))) (q (a + s)) :=
      ((Heisenberg.contDiff_symmLeftMul (n := ω) p).differentiable (by simp) _).hasFDerivAt
    have hcomp := hL_deriv.comp_hasDerivAt s hs_add
    have hfderiv_eq : ∀ v : ℝ × ℝ × ℝ,
        fderiv ℝ (Heisenberg.symmLeftMul p) (q (a + s)) v =
          (v.1, v.2.1, v.2.2 + (p.1 * v.2.1 - p.2.1 * v.1) / 2) := fun v ↦ by
      have hline : HasDerivAt (fun t : ℝ ↦ q (a + s) + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (q (a + s))
      have hL0 : HasFDerivAt (Heisenberg.symmLeftMul p)
          (fderiv ℝ (Heisenberg.symmLeftMul p) (q (a + s))) (q (a + s) + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using hL_deriv
      have hc := hL0.comp_hasDerivAt 0 hline
      have h1 : HasDerivAt (fun t : ℝ ↦ (Heisenberg.symmLeftMul p (q (a + s) + t • v)).1) v.1 0 :=
        by
        simpa [Heisenberg.symmLeftMul_def, Heisenberg.symmMul_def, add_assoc] using
          ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add (p.1 + (q (a + s)).1)
      have h2 : HasDerivAt (fun t : ℝ ↦ (Heisenberg.symmLeftMul p (q (a + s) + t • v)).2.1)
          v.2.1 0 := by
        simpa [Heisenberg.symmLeftMul_def, Heisenberg.symmMul_def, add_assoc] using
          ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add (p.2.1 + (q (a + s)).2.1)
      have h3 : HasDerivAt (fun t : ℝ ↦ (Heisenberg.symmLeftMul p (q (a + s) + t • v)).2.2)
          (v.2.2 + (p.1 * v.2.1 - p.2.1 * v.1) / 2) 0 := by
        have hlin : (fun t : ℝ ↦ (Heisenberg.symmLeftMul p (q (a + s) + t • v)).2.2) =
            fun t : ℝ ↦ (p.2.2 + (q (a + s)).2.2 + (p.1 * (q (a + s)).2.1 -
              p.2.1 * (q (a + s)).1) / 2) + t * (v.2.2 + (p.1 * v.2.1 - p.2.1 * v.1) / 2) := by
          funext t; simp [Heisenberg.symmLeftMul_def, Heisenberg.symmMul_def]; ring
        rw [hlin]
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
          (v.2.2 + (p.1 * v.2.1 - p.2.1 * v.1) / 2)).const_add
          (p.2.2 + (q (a + s)).2.2 + (p.1 * (q (a + s)).2.1 - p.2.1 * (q (a + s)).1) / 2)
      have he1 : (fderiv ℝ (Heisenberg.symmLeftMul p) (q (a + s)) v).1 = v.1 :=
        ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 hc).unique h1
      have he2 : (fderiv ℝ (Heisenberg.symmLeftMul p) (q (a + s)) v).2.1 = v.2.1 :=
        (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0 hc).unique h2
      have he3 : (fderiv ℝ (Heisenberg.symmLeftMul p) (q (a + s)) v).2.2 =
          v.2.2 + (p.1 * v.2.1 - p.2.1 * v.1) / 2 :=
        (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt 0 hc).unique h3
      exact Prod.ext he1 (Prod.ext he2 he3)
    have hderiv_eq : fderiv ℝ (Heisenberg.symmLeftMul p) (q (a + s))
        ((u (a + s)).1 • frameX₁ (q (a + s)) + (u (a + s)).2.1 • frameX₂ (q (a + s)) +
          (ε * (u (a + s)).2.2) • frameX₃ (q (a + s))) =
        (u' s).1 • frameX₁ (q' s) + (u' s).2.1 • frameX₂ (q' s) +
          (ε * (u' s).2.2) • frameX₃ (q' s) := by
      rw [hfderiv_eq]
      ext <;> simp [q', u', Heisenberg.symmMul_def, frameX₁_apply, frameX₂_apply, frameX₃_apply]
      ring
    rw [← hderiv_eq]
    exact hcomp
  refine ⟨sub_nonneg.mpr hab, ⟨_, hq'_lip⟩, ?_, ?_, hu'_meas, hu'_mem, hode'⟩
  · simp [p]
  · simp [add_sub_cancel]

/-- Every time-optimal trajectory steering `0` to `q₁ ≠ 0` has `t₁ > 0` and coincides on `[0, t₁]`
with a unit-speed geodesic `t ↦ Exp_ε(θ, φ, t)` for some `θ ∈ [-π/2, π/2]` and `φ ∈ ℝ`. -/
theorem isTimeOptimalTrajectory_eq_expEps {ε : ℝ} (hε : 0 < ε)
    {q u : ℝ → ℝ × ℝ × ℝ} {q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (hopt : IsTimeOptimalTrajectory ε q u q₁ t₁) (hq1 : q₁ ≠ 0) :
    0 < t₁ ∧ ∃ θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2), ∃ φ : ℝ,
      EqOn q (expEps ε θ φ) (Icc 0 t₁) ∧
        dist (toHeisenberg ε hε 0) (toHeisenberg ε hε (expEps ε θ φ t₁)) = t₁ := by
  obtain ⟨hadm, ht1_eq⟩ := (isTimeOptimalTrajectory_iff_dist_eq hε).mp hopt
  have ht1_nn := hadm.1
  have hq0 := hadm.2.2.1
  have hqt1 := hadm.2.2.2.1
  have ht1_pos : 0 < t₁ := by
    refine lt_of_le_of_ne ht1_nn fun h0 ↦ hq1 ?_
    rw [← hqt1, ← h0, hq0]
  let γ : ℝ → HeisenbergSpace ε hε := fun t ↦ toHeisenberg ε hε (q (t₁ * t))
  have hγ_seg : TauCeti.IsGeodesicSegment γ (toHeisenberg ε hε 0) (toHeisenberg ε hε q₁) := by
    refine TauCeti.isGeodesicSegment_of_dist_le (by simp [γ, hq0]) (by simp [γ, hqt1])
      fun a ha b hb hab ↦ ?_
    have hshift := isAdmissibleTrajectory_shift hadm (mul_nonneg ht1_pos.le ha.1)
      (mul_le_mul_of_nonneg_left hab ht1_pos.le) (mul_le_of_le_one_right ht1_pos.le hb.2)
    have hdist_sub := dist_le_of_isAdmissibleTrajectory hε hshift
    have hleft : dist (toHeisenberg ε hε (q (t₁ * a))) (toHeisenberg ε hε (q (t₁ * b))) =
        dist (toHeisenberg ε hε 0) (toHeisenberg ε hε
          (Heisenberg.symmMul (Heisenberg.symmInv (q (t₁ * a))) (q (t₁ * b)))) := by
      simpa using (dist_heisenbergSpace_symmMul_left (ε := ε) (hε := hε)
        (Heisenberg.symmInv (q (t₁ * a))) (q (t₁ * a)) (q (t₁ * b))).symm
    change dist (toHeisenberg ε hε (q (t₁ * a))) (toHeisenberg ε hε (q (t₁ * b))) ≤
      (b - a) * dist (toHeisenberg ε hε 0) (toHeisenberg ε hε q₁)
    rw [hleft, ← ht1_eq]
    calc dist (toHeisenberg ε hε 0)
          (toHeisenberg ε hε (Heisenberg.symmMul (Heisenberg.symmInv (q (t₁ * a))) (q (t₁ * b))))
        ≤ t₁ * b - t₁ * a := hdist_sub
      _ = (b - a) * t₁ := by ring
  let γ₀ : ℝ → HeisenbergSpace ε hε := fun t ↦ toHeisenberg ε hε (q t)
  have hseg0 : ∀ a ∈ Icc 0 t₁, ∀ b ∈ Icc 0 t₁, dist (γ₀ a) (γ₀ b) = |b - a| := by
    intro a ha b hb
    have h := hγ_seg.dist_eq (a / t₁) ⟨div_nonneg ha.1 ht1_pos.le, (div_le_one ht1_pos).2 ha.2⟩
      (b / t₁) ⟨div_nonneg hb.1 ht1_pos.le, (div_le_one ht1_pos).2 hb.2⟩
    have ha' : t₁ * (a / t₁) = a := mul_div_cancel₀ a ht1_pos.ne'
    have hb' : t₁ * (b / t₁) = b := mul_div_cancel₀ b ht1_pos.ne'
    dsimp only [γ] at h
    rw [ha', hb'] at h
    rw [h, ← ht1_eq, ← sub_div, abs_div, abs_of_pos ht1_pos, abs_sub_comm,
      div_mul_cancel₀ _ ht1_pos.ne']
  have hγ₀_cont : ContinuousOn γ₀ (Icc 0 t₁) := by
    have hlip : LipschitzOnWith 1 γ₀ (Icc 0 t₁) := by
      intro a ha b hb
      rw [edist_dist, edist_dist, hseg0 a ha b hb, Real.dist_eq, abs_sub_comm]
      simp
    exact hlip.continuousOn
  have hγ₀_geo : TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, ℝ × ℝ × ℝ) γ₀ (Ioo 0 t₁) := by
    rw [TauCeti.Manifold.isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo]
    have hloc : ∀ t₀ ∈ Ioo 0 t₁,
        ∃ r > 0,
          TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, ℝ × ℝ × ℝ) γ₀ (Ioo (t₀ - r) (t₀ + r)) := by
      intro t₀ ht₀
      set η := min (t₀ / 2) ((t₁ - t₀) / 2)
      have hη : 0 < η := lt_min (half_pos ht₀.1) (half_pos (sub_pos.2 ht₀.2))
      have hsub_η : ∀ s ∈ Icc (-η) η, t₀ + s ∈ Icc 0 t₁ := fun s hs ↦ by
        have h1 : η ≤ t₀ / 2 := min_le_left _ _
        have h2 : η ≤ (t₁ - t₀) / 2 := min_le_right _ _
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      let γ₁ : ℝ → HeisenbergSpace ε hε := fun s ↦ γ₀ (t₀ + s)
      have hdist_t₀ : ∀ s ∈ Icc (-η) η, ∀ r ∈ Icc (-η) η,
          dist (γ₁ s) (γ₁ r) = |s - r| := fun s hs r hr ↦ by
        simpa [γ₁, add_sub_add_left_eq_sub, abs_sub_comm] using
          hseg0 (t₀ + s) (hsub_η s hs) (t₀ + r) (hsub_η r hr)
      obtain ⟨W₀, _, hev⟩ := TauCeti.Manifold.exists_eventuallyEq_riemannianExp_smul_of_dist_eq_abs
        (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := HeisenbergSpace ε hε) hη hdist_t₀
      obtain ⟨ρ, hρ, hρ_eq⟩ := Metric.eventually_nhds_iff.mp hev
      have hEq : EqOn γ₀ (fun t ↦ TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, ℝ × ℝ × ℝ)
          (HeisenbergSpace ε hε) (γ₁ 0) W₀ (t - t₀)) (Ioo (t₀ - ρ) (t₀ + ρ)) := fun t ht ↦ by
        have htρ : |t - t₀| < ρ := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have h := hρ_eq (y := t - t₀) (by simpa [Real.dist_eq] using htρ)
        simpa [γ₁, add_sub_cancel, TauCeti.Manifold.riemannianExp_smul] using h
      have hmax_geo : TauCeti.Manifold.IsGeodesicCurve 𝓘(ℝ, ℝ × ℝ × ℝ)
          (TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
            (γ₁ 0) W₀) := by
        rw [← TauCeti.Manifold.isGeodesicCurveOn_univ]
        have hfrom := TauCeti.Manifold.isGeodesicCurveOnFrom_maximalGeodesic
          (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := HeisenbergSpace ε hε) (γ₁ 0) W₀
        have hdom : TauCeti.Manifold.geodesicInterval 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
            (γ₁ 0) W₀ = Set.univ := by
          rw [TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain,
            expDomain_heisenbergSpace_eq_univ, preimage_univ]
        exact hdom ▸ hfrom.isGeodesicCurveOn
      have hshift : TauCeti.Manifold.IsGeodesicCurve 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun t : ℝ ↦ TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
            (γ₁ 0) W₀ (t - t₀)) := by
        simpa [Function.comp_def, sub_eq_add_neg, one_mul] using hmax_geo.comp_affine 1 (-t₀)
      exact ⟨ρ, hρ, ((TauCeti.Manifold.isGeodesicCurveOn_univ.mpr hshift).mono
        (uniqueDiffOn_Ioo _ _) (subset_univ _)).congr hEq⟩
    refine ⟨fun t₀ ht₀ ↦ ?_, fun t₀ ht₀ ↦ ?_⟩
    · obtain ⟨r, hr, hsub_geo⟩ := hloc t₀ ht₀
      exact (hsub_geo.contMDiffOn.contMDiffAt
        (Ioo_mem_nhds (sub_lt_self t₀ hr) (lt_add_of_pos_right t₀ hr))).contMDiffWithinAt
    · obtain ⟨r, hr, hsub_geo⟩ := hloc t₀ ht₀
      exact ((TauCeti.Manifold.isGeodesicCurveOn_iff_of_isOpen isOpen_Ioo).mp hsub_geo).2
        t₀ ⟨sub_lt_self t₀ hr, lt_add_of_pos_right t₀ hr⟩
  let p₀ := toHeisenberg ε hε 0
  set τ := t₁ / 2
  have hτ_mem : τ ∈ Ioo 0 t₁ := ⟨half_pos ht1_pos, half_lt_self ht1_pos⟩
  have hshift := hγ₀_geo.isGeodesicCurveOnFrom_comp_add_const hτ_mem
  set V := TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ₀ τ
  set γ_max := TauCeti.Manifold.maximalGeodesic 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (γ₀ τ) V
  have hdom_max : TauCeti.Manifold.geodesicInterval 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε)
      (γ₀ τ) V = Set.univ := by
    rw [TauCeti.Manifold.geodesicInterval_eq_preimage_expDomain,
      expDomain_heisenbergSpace_eq_univ, preimage_univ]
  have hEq_Ioo_max : ∀ t ∈ Ioo 0 t₁, γ₀ t = γ_max (t - τ) := by
    intro t ht
    have hsub : t - τ ∈ Ioo (0 - τ) (t₁ - τ) := ⟨sub_lt_sub_right ht.1 τ, sub_lt_sub_right ht.2 τ⟩
    simpa [γ_max, V, add_sub_cancel] using (hshift.eqOn_maximalGeodesic hsub).symm
  have hV_norm : ‖V‖ = 1 := by
    set η := min (τ / 2) ((t₁ - τ) / 2)
    have hη : 0 < η := lt_min (half_pos hτ_mem.1) (half_pos (sub_pos.2 hτ_mem.2))
    have hsub_η : ∀ s ∈ Icc (-η) η, s + τ ∈ Icc 0 t₁ := fun s hs ↦
      ⟨by linarith [hs.1, min_le_left (τ / 2) ((t₁ - τ) / 2)],
        by linarith [hs.2, min_le_right (τ / 2) ((t₁ - τ) / 2)]⟩
    have hdist_τ : ∀ s ∈ Icc (-η) η, ∀ r ∈ Icc (-η) η,
        dist (γ₀ (s + τ)) (γ₀ (r + τ)) = |s - r| := fun s hs r hr ↦ by
      simpa [add_sub_add_right_eq_sub, abs_sub_comm] using
        hseg0 (s + τ) (hsub_η s hs) (r + τ) (hsub_η r hr)
    have hnv := TauCeti.Manifold.norm_curveVelocity_eq_one_of_dist_eq_abs
      (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := HeisenbergSpace ε hε) hη hdist_τ
    rw [TauCeti.Manifold.curveVelocity_comp_add_right] at hnv
    have hzero_add : ∀ {t₁ t₂ : ℝ}, t₁ = t₂ →
        ‖TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ₀ t₁‖ =
          ‖TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) γ₀ t₂‖ := by
      rintro t₁ t₂ rfl; rfl
    exact (hzero_add (zero_add τ)).symm.trans hnv
  set p_init := γ_max (-τ)
  set u₀ := TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, ℝ × ℝ × ℝ) γ_max
    (TauCeti.Manifold.geodesicInterval 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) (γ₀ τ) V) (-τ)
  have hu₀_norm : ‖u₀‖ = 1 :=
    (TauCeti.Manifold.norm_curveVelocityWithin_maximalGeodesic
      (I := 𝓘(ℝ, ℝ × ℝ × ℝ)) (M := HeisenbergSpace ε hε) (p := γ₀ τ) (v := V)
      (hdom_max ▸ mem_univ (-τ))).trans hV_norm
  have hmax_reparam : ∀ t : ℝ, γ_max (t - τ) =
      TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) p_init (t • u₀) := by
    intro t
    have hadd := TauCeti.Manifold.maximalGeodesic_add (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
      (M := HeisenbergSpace ε hε) (p := γ₀ τ) (v := V)
      (hdom_max ▸ mem_univ (-τ)) (hdom_max ▸ mem_univ (-τ + t))
    rw [TauCeti.Manifold.riemannianExp_smul, ← hadd]
    congr 1; ring
  have hp_init_eq : p_init = p₀ := by
    have hcont_exp : Continuous (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ)
        (HeisenbergSpace ε hε) p_init (t • u₀)) :=
      (TauCeti.Manifold.continuousOn_riemannianExp p_init).comp_continuous
        (continuous_id.smul continuous_const)
        fun s ↦ expDomain_heisenbergSpace_eq_univ p_init ▸ mem_univ _
    have h0_cl : (0 : ℝ) ∈ closure (Ioo 0 t₁) := by
      rw [closure_Ioo ht1_pos.ne]; exact left_mem_Icc.2 ht1_pos.le
    have hne : NeBot (𝓝[Ioo 0 t₁] (0 : ℝ)) := mem_closure_iff_nhdsWithin_neBot.1 h0_cl
    have hlim1 : Tendsto γ₀ (𝓝[Ioo 0 t₁] 0) (𝓝 p₀) := by
      simpa [p₀, γ₀, hq0] using
        (hγ₀_cont 0 (left_mem_Icc.2 ht1_pos.le)).mono_left
          (nhdsWithin_mono _ Ioo_subset_Icc_self)
    have hlim2 : Tendsto (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ)
        (HeisenbergSpace ε hε) p_init (t • u₀)) (𝓝[Ioo 0 t₁] 0) (𝓝 p_init) := by
      simpa [zero_smul, TauCeti.Manifold.riemannianExp_zero] using
        (hcont_exp.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (tendsto_nhds_unique hlim1 (hlim2.congr' (eventually_nhdsWithin_of_forall fun t ht ↦
      (hmax_reparam t).symm.trans (hEq_Ioo_max t ht).symm))).symm
  have aux_u0 (p_i : HeisenbergSpace ε hε) (u_i : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p_i)
      (hpi : p_i = p₀) (hui : ‖u_i‖ = 1)
      (hre : ∀ t : ℝ, γ_max (t - τ) =
        TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ) (HeisenbergSpace ε hε) p_i (t • u_i)) :
      ∃ u₀' : TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p₀, ‖u₀'‖ = 1 ∧
        ∀ t ∈ Icc 0 t₁, γ₀ t = TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ)
          (HeisenbergSpace ε hε) p₀ (t • u₀') := by
    subst hpi
    refine ⟨u_i, hui, ?_⟩
    have hcont_exp : ContinuousOn (fun t : ℝ ↦ TauCeti.Manifold.riemannianExp 𝓘(ℝ, ℝ × ℝ × ℝ)
        (HeisenbergSpace ε hε) p₀ (t • u_i)) (Icc 0 t₁) :=
      (TauCeti.Manifold.continuousOn_riemannianExp p₀).comp
        (continuous_id.smul continuous_const).continuousOn
        fun s _ ↦ expDomain_heisenbergSpace_eq_univ p₀ ▸ mem_univ _
    intro t ht
    have hcl : t ∈ closure (Ioo 0 t₁) := by rw [closure_Ioo ht1_pos.ne]; exact ht
    have hne : NeBot (𝓝[Ioo 0 t₁] t) := mem_closure_iff_nhdsWithin_neBot.1 hcl
    exact tendsto_nhds_unique
      ((hγ₀_cont t ht).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self))
      (((hcont_exp t ht).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)).congr'
        (eventually_nhdsWithin_of_forall fun s hs ↦
          (hre s).symm.trans (hEq_Ioo_max s hs).symm))
  have hu₀' := aux_u0 p_init u₀ hp_init_eq hu₀_norm hmax_reparam
  obtain ⟨u₀', hu₀'_norm, hγ₀_eq_t1⟩ := hu₀'
  set w₀ := tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p₀ u₀'
  have hw₀_norm : w₀.1 ^ 2 + w₀.2.1 ^ 2 + (w₀.2.2 / ε) ^ 2 = 1 := by
    have h := heisenbergSpace_norm_sq_eq p₀ u₀'
    rw [hu₀'_norm, one_pow] at h
    have halg : (ε ^ 2)⁻¹ * contactOneForm (ofHeisenberg ε hε p₀) w₀ ^ 2 = (w₀.2.2 / ε) ^ 2 := by
      simp only [p₀, ofHeisenberg_toHeisenberg, contactOneForm_apply, Prod.fst_zero, Prod.snd_zero,
        zero_div, zero_mul, add_zero, sub_zero]
      field_simp [hε.ne']
    linarith
  obtain ⟨θ, hθ_mem, φ, hunit_eq⟩ := exists_unitTangent_eq hε.ne' hw₀_norm
  have hu₀'_eq : u₀' = (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) p₀).symm (unitTangent ε θ φ) := by
    rw [hunit_eq]
    simp [w₀]
  have hEqOn : EqOn q (expEps ε θ φ) (Icc 0 t₁) := by
    intro t ht
    have h1 := hγ₀_eq_t1 t ht
    rw [hu₀'_eq, ← map_smul, riemannianExp_heisenbergSpace_eq hε] at h1
    exact (toHeisenberg ε hε).injective h1
  refine ⟨ht1_pos, θ, hθ_mem, φ, hEqOn, ?_⟩
  rw [← hEqOn (right_mem_Icc.2 ht1_pos.le), hqt1, ht1_eq]

end OptimalControl

end Papers.arxiv_2511_20491

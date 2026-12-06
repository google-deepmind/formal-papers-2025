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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2511_20491.OptimalControl

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory

import TauCeti.Geometry.Manifold.Riemannian.Nil.Basic

/-!
# Sub-Riemannian Problem `P_0`, Distance Bounds, and Exponential Map `Exp_0`

Formalization of the sub-Riemannian optimal control problem `P_0`, Riemannian-to-sub-Riemannian
distance comparisons, the sub-Riemannian exponential map `Exp_0`, and exact non-asymptotic
comparisons with `Exp_ε` from Section 10 (eqs. (13)–(17) and Subsection 10.1
coordinate identities) of Yu. Sachkov, *"Family of Riemannian problems on the Heisenberg group"*
(`arXiv:2511.20491v1`):

- Sub-Riemannian time-optimal control problem `P_0` (`subRiemannianControlSet`,
  Lipschitz/`L^∞` admissible trajectories `IsSubRiemannianAdmissible`,
  `IsSubRiemannianTimeOptimal`), inclusion of `P_0`-admissible trajectories into `P_ε`,
  Riemannian metric monotonicity `dist_heisenbergSpace_anti`, and Carnot–Carathéodory bounds
  `dist_heisenbergSpace_le_ccDist` and `ccDist_le_of_isSubRiemannianAdmissible`.
- Real-analytic sub-Riemannian exponential map `expZero` and `AddCircle`-quotiented `expZeroCircle`
  (eqs. (13)–(16)), horizontal admissibility `isSubRiemannianAdmissible_expZero`,
  Carnot–Carathéodory upper bound `ccDist_zero_expZero_le`, frequency-angle change of variables
  `subRiemannianFreq` and `riemannianAngle` (eq. (17)), rotational equivariance under
  `Heisenberg.symmRot`, exact coordinate identities comparing `expEps` with `expZero`, and explicit
  uniform `O(ε²)` error bound `norm_expEpsCircle_sub_expZeroCircle_le`.

## Main declarations

- `Papers.«arxiv-2511.20491».subRiemannianControlSet`,
  `Papers.«arxiv-2511.20491».IsSubRiemannianAdmissible`,
  `Papers.«arxiv-2511.20491».IsSubRiemannianTimeOptimal`,
  `Papers.«arxiv-2511.20491».dist_heisenbergSpace_anti`,
  `Papers.«arxiv-2511.20491».dist_heisenbergSpace_le_ccDist`,
  `Papers.«arxiv-2511.20491».ccDist_le_of_isSubRiemannianAdmissible`.
- `Papers.«arxiv-2511.20491».expZero`, `Papers.«arxiv-2511.20491».expZeroCircle`,
  `Papers.«arxiv-2511.20491».isSubRiemannianAdmissible_expZero`,
  `Papers.«arxiv-2511.20491».ccDist_zero_expZero_le`,
  `Papers.«arxiv-2511.20491».subRiemannianFreq`, `Papers.«arxiv-2511.20491».riemannianAngle`,
  `Papers.«arxiv-2511.20491».expEps_fst_eq_cos_mul_expZero`,
  `Papers.«arxiv-2511.20491».expEps_snd_fst_eq_cos_mul_expZero`,
  `Papers.«arxiv-2511.20491».expEps_snd_snd_sub_expZero`,
  `Papers.«arxiv-2511.20491».norm_expEpsCircle_sub_expZeroCircle_le`.

## Source correspondence

- `riem_heis.tex`, Section 10 (eqs. (13)–(17) and exact coordinate identities of Subsection 10.1).
-/

public section

open Bundle Filter Function Manifold MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace Interval Manifold NNReal RealInnerProductSpace
  Topology

noncomputable section

namespace Papers.arxiv_2511_20491

/-! ### Sub-Riemannian Problem `P_0`, Metric Monotonicity, and Exponential Map `Exp_0` -/

section SubRiemannianProblemAndExp

/-- Horizontal control disk `U_0 = {(u₁, u₂) ∈ ℝ² | u₁² + u₂² ≤ 1}` in problem `P_0`. -/
@[nolint defsWithUnderscore]
def subRiemannianControlSet : Set (ℝ × ℝ) := {u | u.1 ^ 2 + u.2 ^ 2 ≤ 1}

lemma subRiemannianControlSet_def : subRiemannianControlSet = {u | u.1 ^ 2 + u.2 ^ 2 ≤ 1} := by rfl

@[simp, grind =] theorem mem_subRiemannianControlSet_iff {u : ℝ × ℝ} :
    u ∈ subRiemannianControlSet ↔ u.1 ^ 2 + u.2 ^ 2 ≤ 1 := by rfl

/-- Admissible horizontal trajectory `(q, u)` on `[0, t₁]` for the sub-Riemannian problem `P_0`
starting at `q(0) = 0` and steering to `q(t₁) = q₁`: `q` is Lipschitz on `[0, t₁]`, `u` is
measurable on `[0, t₁]` taking values in `subRiemannianControlSet` almost everywhere
(`u ∈ L^∞([0, t₁], U_0)`), and `q` solves the horizontal control ODE almost everywhere on
`[0, t₁]`. -/
@[nolint defsWithUnderscore]
def IsSubRiemannianAdmissible (q : ℝ → ℝ × ℝ × ℝ) (u : ℝ → ℝ × ℝ) (q₁ : ℝ × ℝ × ℝ)
    (t₁ : ℝ) : Prop :=
  0 ≤ t₁ ∧ (∃ C : ℝ≥0, LipschitzOnWith C q (Icc 0 t₁)) ∧ q 0 = 0 ∧ q t₁ = q₁ ∧
    AEStronglyMeasurable u (volume.restrict (Icc 0 t₁)) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 t₁), u t ∈ subRiemannianControlSet) ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 t₁), HasDerivAt q
      ((u t).1 • frameX₁ (q t) + (u t).2 • frameX₂ (q t)) t

lemma isSubRiemannianAdmissible_def (q : ℝ → ℝ × ℝ × ℝ) (u : ℝ → ℝ × ℝ) (q₁ : ℝ × ℝ × ℝ)
    (t₁ : ℝ) :
    IsSubRiemannianAdmissible q u q₁ t₁ ↔
      0 ≤ t₁ ∧ (∃ C : ℝ≥0, LipschitzOnWith C q (Icc 0 t₁)) ∧ q 0 = 0 ∧ q t₁ = q₁ ∧
        AEStronglyMeasurable u (volume.restrict (Icc 0 t₁)) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 t₁), u t ∈ subRiemannianControlSet) ∧
        ∀ᵐ t ∂volume.restrict (Icc 0 t₁), HasDerivAt q
          ((u t).1 • frameX₁ (q t) + (u t).2 • frameX₂ (q t)) t := by rfl

/-- Convenience constructor showing any `C¹` horizontal solution on `ℝ` of the control ODE on
`[0, t₁]` with measurable controls in `subRiemannianControlSet` is `P_0`-admissible. -/
theorem isSubRiemannianAdmissible_of_contDiff {q : ℝ → ℝ × ℝ × ℝ} {u : ℝ → ℝ × ℝ}
    {q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hq_smooth : ContDiff ℝ 1 q)
    (hq0 : q 0 = 0) (hqt₁ : q t₁ = q₁)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 t₁)))
    (hu_mem : ∀ t ∈ Icc 0 t₁, u t ∈ subRiemannianControlSet)
    (hode : ∀ t ∈ Icc 0 t₁, deriv q t =
      (u t).1 • frameX₁ (q t) + (u t).2 • frameX₂ (q t)) :
    IsSubRiemannianAdmissible q u q₁ t₁ := by
  have hq_diff : Differentiable ℝ q := hq_smooth.differentiable one_ne_zero
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) t₁)).exists_bound_of_continuousOn
    (hq_smooth.continuous_deriv le_rfl).continuousOn
  have hlip : LipschitzOnWith C.toNNReal q (Icc 0 t₁) :=
    (convex_Icc 0 t₁).lipschitzOnWith_of_nnNorm_deriv_le (fun t _ ↦ hq_diff t)
      (fun t ht ↦ NNReal.coe_le_coe.mp ((hC t ht).trans (Real.le_coe_toNNReal C)))
  refine ⟨ht₁, ⟨C.toNNReal, hlip⟩, hq0, hqt₁, hu_meas,
    ae_restrict_of_forall_mem measurableSet_Icc hu_mem,
    ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ ?_⟩
  rw [← hode t ht]
  exact (hq_diff t).hasDerivAt

/-- Time-optimality of an admissible trajectory `(q, u)` on `[0, t₁]` in problem `P_0`. -/
@[nolint defsWithUnderscore]
def IsSubRiemannianTimeOptimal (q : ℝ → ℝ × ℝ × ℝ) (u : ℝ → ℝ × ℝ) (q₁ : ℝ × ℝ × ℝ)
    (t₁ : ℝ) : Prop :=
  IsSubRiemannianAdmissible q u q₁ t₁ ∧
    ∀ q' u' t₁', IsSubRiemannianAdmissible q' u' q₁ t₁' → t₁ ≤ t₁'

lemma isSubRiemannianTimeOptimal_def (q : ℝ → ℝ × ℝ × ℝ) (u : ℝ → ℝ × ℝ) (q₁ : ℝ × ℝ × ℝ)
    (t₁ : ℝ) :
    IsSubRiemannianTimeOptimal q u q₁ t₁ ↔
      IsSubRiemannianAdmissible q u q₁ t₁ ∧
        ∀ q' u' t₁', IsSubRiemannianAdmissible q' u' q₁ t₁' → t₁ ≤ t₁' := by rfl

/-- Every admissible trajectory `(q, u)` of `P_0` is admissible for `P_ε` (for every `ε : ℝ`)
with vertical control `u₃ = 0`. -/
theorem IsSubRiemannianAdmissible.toIsAdmissibleTrajectory {q : ℝ → ℝ × ℝ × ℝ}
    {u : ℝ → ℝ × ℝ} {q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (h : IsSubRiemannianAdmissible q u q₁ t₁) (ε : ℝ) :
    IsAdmissibleTrajectory ε q (fun t ↦ ((u t).1, (u t).2, 0)) q₁ t₁ := by
  obtain ⟨ht₁, hq_lip, hq0, hqt₁, hu_meas, hu_mem, hode⟩ := h
  have hu3_meas : AEStronglyMeasurable (fun t ↦ ((u t).1, (u t).2, (0 : ℝ)))
      (volume.restrict (Icc 0 t₁)) :=
    (continuous_fst.comp_aestronglyMeasurable hu_meas).prodMk
      ((continuous_snd.comp_aestronglyMeasurable hu_meas).prodMk aestronglyMeasurable_const)
  refine ⟨ht₁, hq_lip, hq0, hqt₁, hu3_meas, ?_, ?_⟩
  · filter_upwards [hu_mem] with t ht
    rw [mem_controlSet_iff]; simpa using mem_subRiemannianControlSet_iff.mp ht
  · filter_upwards [hode] with t ht
    simpa using ht

/-- Monotonicity of the Riemannian distance `d_ε` on the Heisenberg group: for `0 < ε₁ ≤ ε₂`,
`d_{ε₂}(p, q) ≤ d_{ε₁}(p, q)`. -/
theorem dist_heisenbergSpace_anti {ε₁ ε₂ : ℝ} {hε₁ : 0 < ε₁} {hε₂ : 0 < ε₂}
    (h₁₂ : ε₁ ≤ ε₂) (p q : ℝ × ℝ × ℝ) :
    dist (toHeisenberg ε₂ hε₂ p) (toHeisenberg ε₂ hε₂ q) ≤
      dist (toHeisenberg ε₁ hε₁ p) (toHeisenberg ε₁ hε₁ q) := by
  let r := Heisenberg.symmMul (Heisenberg.symmInv p) q
  have hleft₁ : dist (toHeisenberg ε₁ hε₁ p) (toHeisenberg ε₁ hε₁ q) =
      dist (toHeisenberg ε₁ hε₁ 0) (toHeisenberg ε₁ hε₁ r) := by
    simpa [r] using
      (dist_heisenbergSpace_symmMul_left (ε := ε₁) (hε := hε₁) (Heisenberg.symmInv p) p q).symm
  have hleft₂ : dist (toHeisenberg ε₂ hε₂ p) (toHeisenberg ε₂ hε₂ q) =
      dist (toHeisenberg ε₂ hε₂ 0) (toHeisenberg ε₂ hε₂ r) := by
    simpa [r] using
      (dist_heisenbergSpace_symmMul_left (ε := ε₂) (hε := hε₂) (Heisenberg.symmInv p) p q).symm
  rw [hleft₁, hleft₂]
  obtain ⟨q₀, u₀, ht₁, hq_lip, hq0, hqr, hu_meas, hu_mem, hode⟩ :=
    exists_isAdmissibleTrajectory hε₁ r
  let u₂ : ℝ → ℝ × ℝ × ℝ := fun t ↦ ((u₀ t).1, (u₀ t).2.1, (ε₁ / ε₂) * (u₀ t).2.2)
  have hu₂_meas : AEStronglyMeasurable u₂ (volume.restrict (Icc 0 _)) :=
    (continuous_fst.comp_aestronglyMeasurable hu_meas).prodMk
      (((continuous_fst.comp continuous_snd).comp_aestronglyMeasurable hu_meas).prodMk
        ((continuous_const.mul (continuous_snd.comp continuous_snd)).comp_aestronglyMeasurable
          hu_meas))
  have hratio_sq : (ε₁ / ε₂) ^ 2 ≤ 1 := by
    nlinarith [div_nonneg hε₁.le hε₂.le, (div_le_one hε₂).mpr h₁₂]
  refine dist_le_of_isAdmissibleTrajectory (q := q₀) (u := u₂) hε₂
    ⟨ht₁, hq_lip, hq0, hqr, hu₂_meas, ?_, ?_⟩
  · filter_upwards [hu_mem] with t ht
    rw [mem_controlSet_iff]
    have hu := mem_controlSet_iff.mp ht
    have hsq : ((ε₁ / ε₂) * (u₀ t).2.2) ^ 2 ≤ (u₀ t).2.2 ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (u₀ t).2.2]
    dsimp [u₂]; linarith
  · filter_upwards [hode] with t ht
    dsimp [u₂]
    have hmul : ε₂ * (ε₁ / ε₂ * (u₀ t).2.2) = ε₁ * (u₀ t).2.2 := by field_simp [hε₂.ne']
    rw [hmul]; exact ht

private lemma deriv_toProd_comp_nil {η : ℝ → TauCeti.Nil} {t : ℝ}
    (hη : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) η t) :
    deriv (TauCeti.Nil.toProd ∘ η) t =
      tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (η t)
        (TauCeti.Manifold.curveVelocity 𝓘(ℝ, ℝ × ℝ × ℝ) η t) := by
  have hp : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) TauCeti.Nil.toProd (η t) := by
    rw [← TauCeti.Nil.coe_toProdDiffeomorph]
    exact (TauCeti.Nil.toProdDiffeomorph.mdifferentiable (by simp)) (η t)
  have hmap := TauCeti.Manifold.curveVelocityWithin_map hp uniqueDiffWithinAt_univ
    hη.mdifferentiableWithinAt
  rw [TauCeti.Manifold.curveVelocityWithin_univ, TauCeti.Manifold.curveVelocityWithin_univ] at hmap
  rw [TauCeti.Nil.mfderiv_toProd_apply, TauCeti.Manifold.curveVelocity_eq_deriv] at hmap
  exact hmap

/-- Extended-distance bound `edist_ε(0, q) ≤ ccEDist 0 q` comparing every Riemannian metric `g_ε`
with the sub-Riemannian Carnot–Carathéodory distance. -/
theorem edist_heisenbergSpace_zero_le_ccEDist {ε : ℝ} (hε : 0 < ε) (q : ℝ × ℝ × ℝ) :
    edist (toHeisenberg ε hε 0) (toHeisenberg ε hε q) ≤ Heisenberg.ccEDist 0 q := by
  refine le_of_forall_gt fun b hb ↦ ?_
  rw [Heisenberg.ccEDist_def, Heisenberg.symmToNil_zero, TauCeti.Nil.subRiemannianEDist_def] at hb
  obtain ⟨η, h0, h1, hη, hhor, hlen, -⟩ :=
    Manifold.exists_isHorizontalCurve_lt_of_carnotCaratheodoryEDist_lt hb
  let g : ℝ → ℝ × ℝ × ℝ := TauCeti.Nil.toProd ∘ η
  let c : ℝ → ℝ × ℝ × ℝ := fun t ↦ ((g t).1, (g t).2.1, (g t).2.2 - (g t).1 * (g t).2.1 / 2)
  let γ : ℝ → HeisenbergSpace ε hε := fun t ↦ toHeisenberg ε hε (c t)
  have hp_s : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 TauCeti.Nil.toProd := by
    rw [← TauCeti.Nil.coe_toProdDiffeomorph]
    exact TauCeti.Nil.toProdDiffeomorph.contMDiff.of_le (by simp)
  have hg_c1 : ContDiff ℝ 1 g := (hp_s.comp hη).contDiff
  have hgx_d : Differentiable ℝ (fun t ↦ (g t).1) :=
    (contDiff_fst.comp hg_c1).differentiable one_ne_zero
  have hgy_d : Differentiable ℝ (fun t ↦ (g t).2.1) :=
    (contDiff_fst.comp (contDiff_snd.comp hg_c1)).differentiable one_ne_zero
  have hgz_d : Differentiable ℝ (fun t ↦ (g t).2.2) :=
    (contDiff_snd.comp (contDiff_snd.comp hg_c1)).differentiable one_ne_zero
  have hc_c1 : ContDiff ℝ 1 c :=
    (contDiff_fst.comp hg_c1).prodMk ((contDiff_fst.comp (contDiff_snd.comp hg_c1)).prodMk
      ((contDiff_snd.comp (contDiff_snd.comp hg_c1)).sub
        (((contDiff_fst.comp hg_c1).mul
          (contDiff_fst.comp (contDiff_snd.comp hg_c1))).div_const 2)))
  have hγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 γ (Icc 0 1) :=
    ((toHeisenbergDiffeomorph ε hε).contMDiff.of_le (by simp)).comp_contMDiffOn
      hc_c1.contDiffOn.contMDiffOn
  have hηd : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) η := hη.mdifferentiable one_ne_zero
  have hnorm_eq : ∀ t : ℝ,
      ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ t (1 : ℝ)‖ =
        ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) η t (1 : ℝ)‖ := fun t ↦ by
    have hdg : deriv g t = (deriv (fun s ↦ (g s).1) t, deriv (fun s ↦ (g s).2.1) t,
        deriv (fun s ↦ (g s).2.2) t) :=
      ((hgx_d t).hasDerivAt.prodMk ((hgy_d t).hasDerivAt.prodMk (hgz_d t).hasDerivAt)).deriv
    have hhor_t : deriv (fun s ↦ (g s).2.2) t = (g t).1 * deriv (fun s ↦ (g s).2.1) t := by
      have hm := TauCeti.Nil.mem_horizontalDistribution_iff.mp
        (Manifold.isHorizontalCurve_iff_curveVelocity.mp hhor t)
      rw [← deriv_toProd_comp_nil (hηd t), ← TauCeti.Nil.fst_toProd] at hm
      change (deriv g t).2.2 = (g t).1 * (deriv g t).2.1 at hm; rwa [hdg] at hm
    have hdc : HasDerivAt c
        (deriv (fun s ↦ (g s).1) t, deriv (fun s ↦ (g s).2.1) t,
          deriv (fun s ↦ (g s).2.2) t -
            (deriv (fun s ↦ (g s).1) t * (g t).2.1 +
              (g t).1 * deriv (fun s ↦ (g s).2.1) t) / 2) t :=
      (hgx_d t).hasDerivAt.prodMk ((hgy_d t).hasDerivAt.prodMk
        ((hgz_d t).hasDerivAt.sub (((hgx_d t).hasDerivAt.mul (hgy_d t).hasDerivAt).div_const 2)))
    have hmd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (toHeisenberg ε hε) (c t)
        ((tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)).symm.toContinuousLinearMap) :=
      (hasFDerivAt_id (c t)).hasMFDerivAt
    have hcv := hmd.mdifferentiableAt.curveVelocity_comp_mfderiv hdc
    rw [hmd.mfderiv, TauCeti.Manifold.curveVelocity_apply] at hcv
    have hcast_γ : tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ t (1 : ℝ)) =
        (deriv (fun s ↦ (g s).1) t, deriv (fun s ↦ (g s).2.1) t,
          deriv (fun s ↦ (g s).2.2) t -
            (deriv (fun s ↦ (g s).1) t * (g t).2.1 +
              (g t).1 * deriv (fun s ↦ (g s).2.1) t) / 2) := by
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ t (1 : ℝ) =
        (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)).symm _ at hcv
      rw [hcv, ContinuousLinearEquiv.apply_symm_apply]
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [heisenbergSpace_norm_sq_eq, hcast_γ, ← TauCeti.Manifold.curveVelocity_apply,
      TauCeti.Nil.norm_sq_of_mem_horizontalDistribution
        (Manifold.isHorizontalCurve_iff_curveVelocity.mp hhor t),
      ← deriv_toProd_comp_nil (hηd t)]
    change _ = (deriv g t).1 ^ 2 + (deriv g t).2.1 ^ 2
    rw [hdg]; simp only [γ, c, ofHeisenberg_toHeisenberg, contactOneForm_apply, hhor_t]; ring
  have hpath_eq : Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) γ 0 1 =
      Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) η 0 1 := by
    rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc,
      Manifold.pathELength_eq_lintegral_mfderiv_Icc]
    refine lintegral_congr fun t ↦ ?_
    rw [← ofReal_norm, ← ofReal_norm]; exact congrArg ENNReal.ofReal (hnorm_eq t)
  have hγ0 : γ 0 = toHeisenberg ε hε 0 := by apply HeisenbergSpace.ext; ext <;> simp [γ, c, g, h0]
  have hγ1 : γ 1 = toHeisenberg ε hε q := by apply HeisenbergSpace.ext; ext <;> simp [γ, c, g, h1]
  rw [← hγ0, ← hγ1]
  exact ((TauCeti.IsRiemannianManifold.edist_le_pathELength hγ_c1 zero_le_one).trans_eq
    hpath_eq).trans_lt hlen

/-- Every Riemannian distance `d_ε` (`ε > 0`) from the origin is bounded above by the
sub-Riemannian Carnot–Carathéodory distance `Heisenberg.ccDist 0 q`. -/
theorem dist_heisenbergSpace_le_ccDist {ε : ℝ} (hε : 0 < ε) (q : ℝ × ℝ × ℝ) :
    dist (toHeisenberg ε hε 0) (toHeisenberg ε hε q) ≤ Heisenberg.ccDist 0 q := by
  rw [dist_edist, Heisenberg.ccDist_def]
  exact ENNReal.toReal_mono (Heisenberg.ccEDist_ne_top 0 q)
    (edist_heisenbergSpace_zero_le_ccEDist hε q)

/-- Global comparison `d_ε(p, q) ≤ Heisenberg.ccDist p q` for all `p, q ∈ ℝ³` and `ε > 0`. -/
theorem dist_heisenbergSpace_le_ccDist_of_pair {ε : ℝ} (hε : 0 < ε) (p q : ℝ × ℝ × ℝ) :
    dist (toHeisenberg ε hε p) (toHeisenberg ε hε q) ≤ Heisenberg.ccDist p q := by
  let r := Heisenberg.symmMul (Heisenberg.symmInv p) q
  have h1 : dist (toHeisenberg ε hε p) (toHeisenberg ε hε q) =
      dist (toHeisenberg ε hε 0) (toHeisenberg ε hε r) := by
    simpa [r] using
      (dist_heisenbergSpace_symmMul_left (ε := ε) (hε := hε) (Heisenberg.symmInv p) p q).symm
  have h2 : Heisenberg.ccDist p q = Heisenberg.ccDist 0 r := by
    simpa [r] using (Heisenberg.ccDist_symmMul_left (Heisenberg.symmInv p) p q).symm
  rw [h1, h2]; exact dist_heisenbergSpace_le_ccDist hε r

private lemma ccDist_le_of_contDiffOn_subRiemannian {q : ℝ → ℝ × ℝ × ℝ} {u : ℝ → ℝ × ℝ}
    {q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ} (ht₁ : 0 ≤ t₁) (hq_smooth : ContDiffOn ℝ 1 q (Icc 0 t₁))
    (hq0 : q 0 = 0) (hqt₁ : q t₁ = q₁) (hu_mem : ∀ t ∈ Icc 0 t₁, u t ∈ subRiemannianControlSet)
    (hode : ∀ t ∈ Icc 0 t₁, derivWithin q (Icc 0 t₁) t =
      (u t).1 • frameX₁ (q t) + (u t).2 • frameX₂ (q t)) :
    Heisenberg.ccDist 0 q₁ ≤ t₁ := by
  rcases ht₁.eq_or_lt with rfl | ht₁_pos
  · rw [← hqt₁, hq0, Heisenberg.ccDist_self]
  · let Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p ↦ (p.1, p.2.1, p.2.2 + p.1 * p.2.1 / 2)
    let γ : ℝ → TauCeti.Nil := fun t ↦ TauCeti.Nil.toProd.symm (Φ (q t))
    have hΦ_smooth : ContDiff ℝ ω Φ := by dsimp [Φ]; fun_prop
    have hsymm_s : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 TauCeti.Nil.toProd.symm := by
      rw [← TauCeti.Nil.coe_toProdDiffeomorph_symm]
      exact TauCeti.Nil.toProdDiffeomorph.symm.contMDiff.of_le (by simp)
    have hΦq_c1 : ContDiffOn ℝ 1 (Φ ∘ q) (Icc 0 t₁) :=
      (hΦ_smooth.of_le (by simp)).comp_contDiffOn hq_smooth
    have hγ_c1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) 1 γ (Icc 0 t₁) :=
      hsymm_s.comp_contMDiffOn hΦq_c1.contMDiffOn
    have hΦ_fderiv : ∀ p v : ℝ × ℝ × ℝ,
        fderiv ℝ Φ p v = (v.1, v.2.1, v.2.2 + (v.1 * p.2.1 + p.1 * v.2.1) / 2) := fun p v ↦ by
      have hd : DifferentiableAt ℝ Φ (p + (0 : ℝ) • v) := by
        simpa using (hΦ_smooth.differentiable (by simp)) p
      have hline : HasDerivAt (fun s : ℝ ↦ p + s • v) v 0 := by
        simpa [zero_smul, add_zero] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
      have hc := hd.hasFDerivAt.comp_hasDerivAt 0 hline
      have h1 : HasDerivAt (fun s : ℝ ↦ p.1 + s * v.1) v.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add p.1
      have h2 : HasDerivAt (fun s : ℝ ↦ p.2.1 + s * v.2.1) v.2.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.1).const_add p.2.1
      have h3 : HasDerivAt (fun s : ℝ ↦ (p.2.2 + s * v.2.2) +
          (p.1 + s * v.1) * (p.2.1 + s * v.2.1) / 2)
          (v.2.2 + (v.1 * p.2.1 + p.1 * v.2.1) / 2) 0 := by
        have hz : HasDerivAt (fun s : ℝ ↦ p.2.2 + s * v.2.2) v.2.2 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.2.2).const_add p.2.2
        convert hz.add ((h1.mul h2).div_const 2) using 1; ring
      simpa using hc.unique (h1.prodMk (h2.prodMk h3))
    have hvel_cast : ∀ t ∈ Icc 0 t₁,
        tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)
          (TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, ℝ × ℝ × ℝ) γ (Icc 0 t₁) t) =
          ((u t).1, (u t).2, (q t).1 * (u t).2) := fun t ht ↦ by
      have hu_diff : UniqueDiffWithinAt ℝ (Icc 0 t₁) t := uniqueDiffOn_Icc ht₁_pos t ht
      have hqd : DifferentiableWithinAt ℝ q (Icc 0 t₁) t :=
        hq_smooth.differentiableOn one_ne_zero t ht
      have hΦd : DifferentiableAt ℝ Φ (q t) := (hΦ_smooth.differentiable (by simp)) (q t)
      have hderiv_Φq : derivWithin (Φ ∘ q) (Icc 0 t₁) t =
          fderiv ℝ Φ (q t) (derivWithin q (Icc 0 t₁) t) :=
        (hΦd.hasFDerivAt.comp_hasDerivWithinAt t hqd.hasDerivWithinAt).derivWithin hu_diff
      have hsymm_d := (hsymm_s.mdifferentiable one_ne_zero) (Φ (q t))
      have hΦq_md := (hΦq_c1.contMDiffOn.mdifferentiableOn one_ne_zero) t ht
      have hmap := TauCeti.Manifold.curveVelocityWithin_map hsymm_d hu_diff hΦq_md
      have hcast := congrArg (tangentSpaceCastModel 𝓘(ℝ, ℝ × ℝ × ℝ) (γ t)) hmap
      dsimp only [Function.comp_apply, γ] at hcast
      rw [TauCeti.Nil.tangentSpaceCastModel_mfderiv_toProd_symm,
        TauCeti.Manifold.curveVelocityWithin_eq_derivWithin, hderiv_Φq, hode t ht,
        hΦ_fderiv] at hcast
      exact hcast.trans (by ext <;> dsimp [frameX₁_apply, frameX₂_apply] <;> ring)
    have hhor : Manifold.IsHorizontalCurveOn 𝓘(ℝ, ℝ × ℝ × ℝ)
        TauCeti.Nil.horizontalDistribution γ (Icc 0 t₁) :=
      Manifold.isHorizontalCurveOn_iff_curveVelocityWithin.mpr fun t ht ↦ by
        rw [TauCeti.Nil.mem_horizontalDistribution_iff, hvel_cast t ht]; simp [γ, Φ]
    have hlen : Manifold.pathELength 𝓘(ℝ, ℝ × ℝ × ℝ) γ 0 t₁ ≤ ENNReal.ofReal t₁ := by
      rw [Manifold.pathELength_eq_lintegral_mfderiv_Ioo]
      calc ∫⁻ t in Ioo 0 t₁, ‖mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) γ t (1 : ℝ)‖ₑ
          ≤ ∫⁻ _ in Ioo 0 t₁, (1 : ℝ≥0∞) := by
            refine MeasureTheory.setLIntegral_mono_ae aemeasurable_const
              (Eventually.of_forall fun t ht ↦ ?_)
            have ht_icc : t ∈ Icc 0 t₁ := Ioo_subset_Icc_self ht
            rw [← ofReal_norm, ← ENNReal.ofReal_one]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← TauCeti.Manifold.curveVelocity_apply,
              ← TauCeti.Manifold.curveVelocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2),
              TauCeti.Nil.norm_of_mem_horizontalDistribution
                (Manifold.isHorizontalCurveOn_iff_curveVelocityWithin.mp hhor t ht_icc),
              hvel_cast t ht_icc]
            exact Real.sqrt_le_one.mpr (mem_subRiemannianControlSet_iff.mp (hu_mem t ht_icc))
        _ = ENNReal.ofReal t₁ := by simp
    have h0 : γ 0 = Heisenberg.symmToNil 0 := by ext <;> simp [γ, Φ, hq0]
    have h1 : γ t₁ = Heisenberg.symmToNil q₁ := by ext <;> simp [γ, Φ, hqt₁]
    have hed : Heisenberg.ccEDist 0 q₁ ≤ ENNReal.ofReal t₁ := by
      rw [Heisenberg.ccEDist_def, TauCeti.Nil.subRiemannianEDist_def]
      exact (Manifold.carnotCaratheodoryEDist_le_pathELength hγ_c1 hhor h0 h1 ht₁_pos.le).trans
        hlen
    rw [Heisenberg.ccDist_def]; exact ENNReal.toReal_le_of_le_ofReal ht₁_pos.le hed

private lemma integral_coord_eq_of_isSubRiemannianAdmissible {q : ℝ → ℝ × ℝ × ℝ}
    {u : ℝ → ℝ × ℝ} {q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ}
    (hadm : IsSubRiemannianAdmissible q u q₁ t₁) :
    ∀ t ∈ Icc 0 t₁,
      (q t).1 = ∫ s in (0 : ℝ)..t, (u s).1 ∧
      (q t).2.1 = ∫ s in (0 : ℝ)..t, (u s).2 ∧
      (q t).2.2 = ∫ s in (0 : ℝ)..t, ((u s).2 * (q s).1 - (u s).1 * (q s).2.1) / 2 := by
  obtain ⟨ht₁, ⟨C, hlip⟩, hq0, -, -, -, hode⟩ := hadm
  have hAC1 : AbsolutelyContinuousOnInterval (fun s ↦ (q s).1) 0 t₁ := by
    have h : LipschitzOnWith (1 * C) (fun s ↦ (q s).1) (uIcc 0 t₁) := by
      rw [uIcc_of_le ht₁]
      exact (LipschitzWith.prod_fst).comp_lipschitzOnWith hlip
    exact h.absolutelyContinuousOnInterval
  have hAC2 : AbsolutelyContinuousOnInterval (fun s ↦ (q s).2.1) 0 t₁ := by
    have h : LipschitzOnWith (1 * 1 * C) (fun s ↦ (q s).2.1) (uIcc 0 t₁) := by
      rw [uIcc_of_le ht₁]
      exact (LipschitzWith.prod_fst.comp LipschitzWith.prod_snd).comp_lipschitzOnWith hlip
    exact h.absolutelyContinuousOnInterval
  have hAC3 : AbsolutelyContinuousOnInterval (fun s ↦ (q s).2.2) 0 t₁ := by
    have h : LipschitzOnWith (1 * 1 * C) (fun s ↦ (q s).2.2) (uIcc 0 t₁) := by
      rw [uIcc_of_le ht₁]
      exact (LipschitzWith.prod_snd.comp LipschitzWith.prod_snd).comp_lipschitzOnWith hlip
    exact h.absolutelyContinuousOnInterval
  have hae_deriv : ∀ᵐ s ∂volume.restrict (Icc 0 t₁),
      deriv (fun r ↦ (q r).1) s = (u s).1 ∧
      deriv (fun r ↦ (q r).2.1) s = (u s).2 ∧
      deriv (fun r ↦ (q r).2.2) s = ((u s).2 * (q s).1 - (u s).1 * (q s).2.1) / 2 := by
    filter_upwards [hode] with s hs
    have hs1 : HasDerivAt (fun r ↦ (q r).1) (u s).1 s := by
      have h := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt s hs
      have heq : (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ))
          ((u s).1 • frameX₁ (q s) + (u s).2 • frameX₂ (q s)) = (u s).1 := by
        dsimp [frameX₁_apply, frameX₂_apply]; ring
      exact heq ▸ h
    have hs2 : HasDerivAt (fun r ↦ (q r).2.1) (u s).2 s := by
      have h := ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hs
      have heq : ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
          ((u s).1 • frameX₁ (q s) + (u s).2 • frameX₂ (q s)) = (u s).2 := by
        dsimp [frameX₁_apply, frameX₂_apply]; ring
      exact heq ▸ h
    have hs3 : HasDerivAt (fun r ↦ (q r).2.2)
        (((u s).2 * (q s).1 - (u s).1 * (q s).2.1) / 2) s := by
      have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt.comp_hasDerivAt s hs
      have heq : ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))
          ((u s).1 • frameX₁ (q s) + (u s).2 • frameX₂ (q s)) =
          ((u s).2 * (q s).1 - (u s).1 * (q s).2.1) / 2 := by
        dsimp [frameX₁_apply, frameX₂_apply]; ring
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

/-- Every admissible horizontal trajectory `(q, u)` of `P_0` on `[0, t₁]` steering `0` to `q₁`
satisfies `Heisenberg.ccDist 0 q₁ ≤ t₁`. -/
theorem ccDist_le_of_isSubRiemannianAdmissible {q : ℝ → ℝ × ℝ × ℝ} {u : ℝ → ℝ × ℝ}
    {q₁ : ℝ × ℝ × ℝ} {t₁ : ℝ} (hadm : IsSubRiemannianAdmissible q u q₁ t₁) :
    Heisenberg.ccDist 0 q₁ ≤ t₁ := by
  have ht₁ := hadm.1
  rcases ht₁.eq_or_lt with rfl | ht₁_pos
  · obtain ⟨-, -, hq0, hqt₁, -, -, -⟩ := hadm
    have hq1 : q₁ = 0 := hqt₁.symm.trans hq0
    rw [hq1, Heisenberg.ccDist_self]
  · have hint_q := integral_coord_eq_of_isSubRiemannianAdmissible hadm
    obtain ⟨-, ⟨C, hlip⟩, hq0, hqt₁, hu_meas, hu_mem, -⟩ := hadm
    have hq_cont : ContinuousOn q (Icc 0 t₁) := hlip.continuousOn
    obtain ⟨M, hM⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) t₁)).exists_bound_of_continuousOn
      hq_cont
    have hM_nn : 0 ≤ M := (norm_nonneg (q 0)).trans (hM 0 (left_mem_Icc.mpr ht₁_pos.le))
    have hu_int : IntegrableOn u (Icc 0 t₁) volume := by
      refine Integrable.of_bound hu_meas 1 ?_
      filter_upwards [hu_mem] with t ht
      have hsq := mem_subRiemannianControlSet_iff.mp ht
      have h1 : ‖(u t).1‖ ≤ 1 := abs_le.mpr
        ⟨by nlinarith [sq_nonneg (u t).2], by nlinarith [sq_nonneg (u t).2]⟩
      have h2 : ‖(u t).2‖ ≤ 1 := abs_le.mpr
        ⟨by nlinarith [sq_nonneg (u t).1], by nlinarith [sq_nonneg (u t).1]⟩
      exact max_le h1 h2
    have hcc_cont : Continuous (fun p : ℝ × ℝ × ℝ ↦ Heisenberg.ccDist 0 p) := by
      have hcont_cc : Continuous Heisenberg.toCC :=
        Heisenberg.WithCCMetric.homeomorphProd.symm.continuous
      simp_rw [← Heisenberg.dist_toCC]
      exact continuous_const.dist hcont_cc
    refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    obtain ⟨δ_ball, hδ_pos, hδ_ball⟩ :=
      Metric.continuousAt_iff.mp (hcc_cont.continuousAt (x := q₁)) η hη
    let K : ℝ := 1 + t₁ + M
    have hK_pos : 0 < K := by positivity
    let u₃ : ℝ → ℝ × ℝ × ℝ := fun t ↦ ((u t).1, (u t).2, 0)
    have hu3_meas : AEStronglyMeasurable u₃ (volume.restrict (Icc 0 t₁)) :=
      (continuous_fst.comp_aestronglyMeasurable hu_meas).prodMk
        ((continuous_snd.comp_aestronglyMeasurable hu_meas).prodMk aestronglyMeasurable_const)
    have hu3_mem : ∀ᵐ t ∂volume.restrict (Icc 0 t₁), u₃ t ∈ controlSet := by
      filter_upwards [hu_mem] with t ht
      rw [mem_controlSet_iff]; simpa [u₃] using mem_subRiemannianControlSet_iff.mp ht
    obtain ⟨v₃, hv3_cont, hv3_mem, hv3_l1⟩ := exists_continuous_control_l1_approx ht₁_pos.le
      hu3_meas hu3_mem (δ := δ_ball / (2 * K)) (by positivity)
    let v : ℝ → ℝ × ℝ := fun t ↦ ((v₃ t).1, (v₃ t).2.1)
    have hv_cont : Continuous v :=
      (continuous_fst.comp hv3_cont).prodMk
        (continuous_fst.comp (continuous_snd.comp hv3_cont))
    have hv_mem : ∀ t : ℝ, v t ∈ subRiemannianControlSet := fun t ↦ by
      rw [mem_subRiemannianControlSet_iff]
      have h := mem_controlSet_iff.mp (hv3_mem t)
      dsimp [v]
      linarith [sq_nonneg (v₃ t).2.2]
    let xₙ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (v s).1
    let yₙ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (v s).2
    let zₙ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ((v s).2 * xₙ s - (v s).1 * yₙ s) / 2
    let pₙ : ℝ → ℝ × ℝ × ℝ := fun t ↦ (xₙ t, yₙ t, zₙ t)
    have hxₙ_d : ∀ t : ℝ, HasDerivAt xₙ (v t).1 t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right
        ((continuous_fst.comp hv_cont).intervalIntegrable 0 t)
        (continuous_fst.comp hv_cont).stronglyMeasurable.stronglyMeasurableAtFilter
        (continuous_fst.comp hv_cont).continuousAt
    have hyₙ_d : ∀ t : ℝ, HasDerivAt yₙ (v t).2 t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right
        ((continuous_snd.comp hv_cont).intervalIntegrable 0 t)
        (continuous_snd.comp hv_cont).stronglyMeasurable.stronglyMeasurableAtFilter
        (continuous_snd.comp hv_cont).continuousAt
    have hz_cont : Continuous (fun s ↦ ((v s).2 * xₙ s - (v s).1 * yₙ s) / 2) := by
      have hx_c : Continuous xₙ := continuous_iff_continuousAt.mpr fun t ↦ (hxₙ_d t).continuousAt
      have hy_c : Continuous yₙ := continuous_iff_continuousAt.mpr fun t ↦ (hyₙ_d t).continuousAt
      fun_prop
    have hzₙ_d : ∀ t : ℝ, HasDerivAt zₙ (((v t).2 * xₙ t - (v t).1 * yₙ t) / 2) t := fun t ↦
      intervalIntegral.integral_hasDerivAt_right (hz_cont.intervalIntegrable 0 t)
        hz_cont.stronglyMeasurable.stronglyMeasurableAtFilter hz_cont.continuousAt
    have hpₙ_d : ∀ t : ℝ, HasDerivAt pₙ
        ((v t).1 • frameX₁ (pₙ t) + (v t).2 • frameX₂ (pₙ t)) t := fun t ↦ by
      have hd := (hxₙ_d t).prodMk ((hyₙ_d t).prodMk (hzₙ_d t))
      have heq : ((v t).1, (v t).2, ((v t).2 * xₙ t - (v t).1 * yₙ t) / 2) =
          (v t).1 • frameX₁ (pₙ t) + (v t).2 • frameX₂ (pₙ t) := by
        ext <;> simp [pₙ, frameX₁_apply, frameX₂_apply]; ring
      exact heq ▸ hd
    have hpₙ_c1 : ContDiffOn ℝ 1 pₙ (Icc 0 t₁) := by
      refine (contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hpₙ_d t).differentiableAt, ?_⟩).contDiffOn
      have hderiv_eq : deriv pₙ = fun t ↦
          (v t).1 • frameX₁ (pₙ t) + (v t).2 • frameX₂ (pₙ t) :=
        funext fun t ↦ (hpₙ_d t).deriv
      rw [hderiv_eq]
      have hp_c : Continuous pₙ := continuous_iff_continuousAt.mpr fun t ↦ (hpₙ_d t).continuousAt
      have hX1 : Continuous (fun t ↦ frameX₁ (pₙ t)) := by simp only [frameX₁_apply]; fun_prop
      have hX2 : Continuous (fun t ↦ frameX₂ (pₙ t)) := by simp only [frameX₂_apply]; fun_prop
      exact ((continuous_fst.comp hv_cont).smul hX1).add ((continuous_snd.comp hv_cont).smul hX2)
    have hpₙ_dist : Heisenberg.ccDist 0 (pₙ t₁) ≤ t₁ := by
      refine ccDist_le_of_contDiffOn_subRiemannian ht₁_pos.le hpₙ_c1
        (by simp [pₙ, xₙ, yₙ, zₙ]) rfl (fun t _ ↦ hv_mem t) fun t ht ↦ ?_
      rw [(hpₙ_d t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ht₁_pos t ht)]
    have hv_int_icc : IntegrableOn (fun s ↦ ‖v s - u s‖) (Icc 0 t₁) volume :=
      ((hv_cont.continuousOn.integrableOn_Icc).sub hu_int).norm
    have hv_ii : IntervalIntegrable (fun s ↦ ‖v s - u s‖) volume 0 t₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁_pos.le).mpr hv_int_icc
    have hv_le_v3 : ∫ s in (0 : ℝ)..t₁, ‖v s - u s‖ ≤ ∫ s in (0 : ℝ)..t₁, ‖v₃ s - u₃ s‖ := by
      have hv3_int_icc : IntegrableOn (fun s ↦ ‖v₃ s - u₃ s‖) (Icc 0 t₁) volume := by
        have hu3_int : IntegrableOn u₃ (Icc 0 t₁) volume := by
          refine Integrable.of_bound hu3_meas 1 ?_
          filter_upwards [hu3_mem] with s hs
          have hsq := mem_controlSet_iff.mp hs
          exact max_le
            (abs_le.mpr ⟨by nlinarith [sq_nonneg (u₃ s).2.1, sq_nonneg (u₃ s).2.2],
              by nlinarith [sq_nonneg (u₃ s).2.1, sq_nonneg (u₃ s).2.2]⟩)
            (max_le
              (abs_le.mpr ⟨by nlinarith [sq_nonneg (u₃ s).1, sq_nonneg (u₃ s).2.2],
                by nlinarith [sq_nonneg (u₃ s).1, sq_nonneg (u₃ s).2.2]⟩)
              (abs_le.mpr ⟨by nlinarith [sq_nonneg (u₃ s).1, sq_nonneg (u₃ s).2.1],
                by nlinarith [sq_nonneg (u₃ s).1, sq_nonneg (u₃ s).2.1]⟩))
        exact ((hv3_cont.continuousOn.integrableOn_Icc).sub hu3_int).norm
      refine intervalIntegral.integral_mono_on ht₁_pos.le hv_ii
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₁_pos.le).mpr hv3_int_icc) fun s _ ↦ ?_
      change max ‖(v₃ s).1 - (u s).1‖ ‖(v₃ s).2.1 - (u s).2‖ ≤
        max ‖(v₃ s).1 - (u s).1‖ (max ‖(v₃ s).2.1 - (u s).2‖ ‖(v₃ s).2.2 - 0‖)
      exact max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    have hx_diff (t : ℝ) (ht : t ∈ Icc 0 t₁) :
        |xₙ t - (q t).1| ≤ ∫ s in (0 : ℝ)..t₁, ‖v s - u s‖ := by
      rw [(hint_q t ht).1]; dsimp only [xₙ]
      have hi1 : IntervalIntegrable (fun s ↦ (v s).1) volume 0 t :=
        (continuous_fst.comp hv_cont).intervalIntegrable 0 t
      have hi2_on : IntegrableOn (fun s ↦ (u s).1) (Icc 0 t) volume :=
        IntegrableOn.mono_set ((ContinuousLinearMap.fst ℝ ℝ ℝ).integrable_comp hu_int)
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
        _ ≤ ∫ s in (0 : ℝ)..t, ‖v s - u s‖ :=
            intervalIntegral.integral_mono_on ht.1 (hi1.sub hi2).norm hsub_ii
              fun _ _ ↦ le_max_left _ _
        _ ≤ ∫ s in (0 : ℝ)..t₁, ‖v s - u s‖ := by
            rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht₁_pos.le]
            exact setIntegral_mono_set (hv_int_icc.mono_set Ioc_subset_Icc_self)
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall fun _ h ↦ Ioc_subset_Ioc_right ht.2 h)
    have hy_diff (t : ℝ) (ht : t ∈ Icc 0 t₁) :
        |yₙ t - (q t).2.1| ≤ ∫ s in (0 : ℝ)..t₁, ‖v s - u s‖ := by
      rw [(hint_q t ht).2.1]; dsimp only [yₙ]
      have hi1 : IntervalIntegrable (fun s ↦ (v s).2) volume 0 t :=
        (continuous_snd.comp hv_cont).intervalIntegrable 0 t
      have hi2_on : IntegrableOn (fun s ↦ (u s).2) (Icc 0 t) volume :=
        IntegrableOn.mono_set ((ContinuousLinearMap.snd ℝ ℝ ℝ).integrable_comp hu_int)
          (Icc_subset_Icc_right ht.2)
      have hi2 : IntervalIntegrable (fun s ↦ (u s).2) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr hi2_on
      have hsub_ii : IntervalIntegrable (fun s ↦ ‖v s - u s‖) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hv_int_icc.mono_set (Icc_subset_Icc_right ht.2))
      rw [← intervalIntegral.integral_sub hi1 hi2]
      calc |∫ s in (0 : ℝ)..t, (v s).2 - (u s).2|
          ≤ ∫ s in (0 : ℝ)..t, ‖(v s).2 - (u s).2‖ := by
            change ‖∫ s in (0 : ℝ)..t, (v s).2 - (u s).2‖ ≤ _
            exact intervalIntegral.norm_integral_le_integral_norm ht.1
        _ ≤ ∫ s in (0 : ℝ)..t, ‖v s - u s‖ :=
            intervalIntegral.integral_mono_on ht.1 (hi1.sub hi2).norm hsub_ii
              fun _ _ ↦ le_max_right _ _
        _ ≤ ∫ s in (0 : ℝ)..t₁, ‖v s - u s‖ := by
            rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht₁_pos.le]
            exact setIntegral_mono_set (hv_int_icc.mono_set Ioc_subset_Icc_self)
              (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall fun _ h ↦ Ioc_subset_Ioc_right ht.2 h)
    have hz_diff : |zₙ t₁ - (q t₁).2.2| ≤ K * ∫ s in (0 : ℝ)..t₁, ‖v s - u s‖ := by
      have ht1_icc : t₁ ∈ Icc 0 t₁ := right_mem_Icc.mpr ht₁_pos.le
      rw [(hint_q t₁ ht1_icc).2.2]; dsimp only [zₙ]
      set g₁ : ℝ → ℝ := fun s ↦ ((v s).2 * xₙ s - (v s).1 * yₙ s) / 2
      set g₂ : ℝ → ℝ := fun s ↦ ((u s).2 * (q s).1 - (u s).1 * (q s).2.1) / 2
      have hi1 : IntervalIntegrable g₁ volume 0 t₁ := hz_cont.intervalIntegrable 0 t₁
      have hi2 : IntervalIntegrable g₂ volume 0 t₁ := by
        have hu21 : IntegrableOn (fun s ↦ (u s).2 * (q s).1) (Icc 0 t₁) volume := by
          refine Integrable.of_bound
            (((ContinuousLinearMap.snd ℝ ℝ ℝ).integrable_comp hu_int).aestronglyMeasurable.mul
              ((continuous_fst.comp_continuousOn hq_cont).aestronglyMeasurable
                measurableSet_Icc))
            (1 * M) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc, hu_mem] with s hs_icc hus
          have hu2 : |(u s).2| ≤ 1 := by
            have := mem_subRiemannianControlSet_iff.mp hus
            exact abs_le.mpr
              ⟨by nlinarith [sq_nonneg (u s).1], by nlinarith [sq_nonneg (u s).1]⟩
          have hq1 : |(q s).1| ≤ M :=
            (show ‖(q s).1‖ ≤ ‖q s‖ from le_max_left _ _).trans (hM s hs_icc)
          simpa only [Real.norm_eq_abs, abs_mul] using mul_le_mul hu2 hq1 (abs_nonneg _) zero_le_one
        have hu12 : IntegrableOn (fun s ↦ (u s).1 * (q s).2.1) (Icc 0 t₁) volume := by
          refine Integrable.of_bound
            (((ContinuousLinearMap.fst ℝ ℝ ℝ).integrable_comp hu_int).aestronglyMeasurable.mul
              (((continuous_fst.comp continuous_snd).comp_continuousOn
                hq_cont).aestronglyMeasurable measurableSet_Icc))
            (1 * M) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc, hu_mem] with s hs_icc hus
          have hu1 : |(u s).1| ≤ 1 := by
            have := mem_subRiemannianControlSet_iff.mp hus
            exact abs_le.mpr
              ⟨by nlinarith [sq_nonneg (u s).2], by nlinarith [sq_nonneg (u s).2]⟩
          have hq2 : |(q s).2.1| ≤ M :=
            (show ‖(q s).2.1‖ ≤ ‖q s‖ from
              (le_max_left _ _).trans (le_max_right _ _)).trans (hM s hs_icc)
          simpa only [Real.norm_eq_abs, abs_mul] using mul_le_mul hu1 hq2 (abs_nonneg _) zero_le_one
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁_pos.le).mpr
          ((hu21.sub hu12).div_const 2)
      rw [← intervalIntegral.integral_sub hi1 hi2]
      set L := ∫ s in (0 : ℝ)..t₁, ‖v s - u s‖
      have hL_nn : 0 ≤ L := intervalIntegral.integral_nonneg ht₁_pos.le fun _ _ ↦ norm_nonneg _
      have hpt : ∀ᵐ s ∂volume.restrict (Icc 0 t₁), |g₁ s - g₂ s| ≤ L + M * ‖v s - u s‖ := by
        filter_upwards [ae_restrict_mem measurableSet_Icc, hu_mem] with s hs_icc _
        have hv1 : |(v s).1| ≤ 1 := by
          have := mem_subRiemannianControlSet_iff.mp (hv_mem s)
          exact abs_le.mpr ⟨by nlinarith [sq_nonneg (v s).2], by nlinarith [sq_nonneg (v s).2]⟩
        have hv2 : |(v s).2| ≤ 1 := by
          have := mem_subRiemannianControlSet_iff.mp (hv_mem s)
          exact abs_le.mpr ⟨by nlinarith [sq_nonneg (v s).1], by nlinarith [sq_nonneg (v s).1]⟩
        have hq1 : |(q s).1| ≤ M := (show ‖(q s).1‖ ≤ ‖q s‖ from le_max_left _ _).trans
          (hM s hs_icc)
        have hq2 : |(q s).2.1| ≤ M := (show ‖(q s).2.1‖ ≤ ‖q s‖ from
          (le_max_left _ _).trans (le_max_right _ _)).trans (hM s hs_icc)
        have hd1 : |(v s).1 - (u s).1| ≤ ‖v s - u s‖ := le_max_left _ _
        have hd2 : |(v s).2 - (u s).2| ≤ ‖v s - u s‖ := le_max_right _ _
        have halg : g₁ s - g₂ s =
            ((v s).2 * (xₙ s - (q s).1) + ((v s).2 - (u s).2) * (q s).1 -
              ((v s).1 * (yₙ s - (q s).2.1) + ((v s).1 - (u s).1) * (q s).2.1)) / 2 := by
          dsimp only [g₁, g₂]; ring
        rw [halg, abs_div, abs_of_pos (zero_lt_two' ℝ)]
        have htri : |(v s).2 * (xₙ s - (q s).1) + ((v s).2 - (u s).2) * (q s).1 -
              ((v s).1 * (yₙ s - (q s).2.1) + ((v s).1 - (u s).1) * (q s).2.1)| ≤
            |(v s).2| * |xₙ s - (q s).1| + |(v s).2 - (u s).2| * |(q s).1| +
            (|(v s).1| * |yₙ s - (q s).2.1| + |(v s).1 - (u s).1| * |(q s).2.1|) := by
          calc _ ≤ |(v s).2 * (xₙ s - (q s).1) + ((v s).2 - (u s).2) * (q s).1| +
                |(v s).1 * (yₙ s - (q s).2.1) + ((v s).1 - (u s).1) * (q s).2.1| :=
                abs_sub _ _
            _ ≤ (|(v s).2 * (xₙ s - (q s).1)| + |((v s).2 - (u s).2) * (q s).1|) +
                (|(v s).1 * (yₙ s - (q s).2.1)| + |((v s).1 - (u s).1) * (q s).2.1|) := by
                gcongr <;> exact abs_add_le _ _
            _ = _ := by simp only [abs_mul]
        have hxL := hx_diff s hs_icc
        have hyL := hy_diff s hs_icc
        have hm1 : |(v s).2| * |xₙ s - (q s).1| ≤ 1 * L :=
          mul_le_mul hv2 hxL (abs_nonneg _) zero_le_one
        have hm2 : |(v s).2 - (u s).2| * |(q s).1| ≤ ‖v s - u s‖ * M :=
          mul_le_mul hd2 hq1 (abs_nonneg _) (norm_nonneg _)
        have hm3 : |(v s).1| * |yₙ s - (q s).2.1| ≤ 1 * L :=
          mul_le_mul hv1 hyL (abs_nonneg _) zero_le_one
        have hm4 : |(v s).1 - (u s).1| * |(q s).2.1| ≤ ‖v s - u s‖ * M :=
          mul_le_mul hd1 hq2 (abs_nonneg _) (norm_nonneg _)
        linarith
      have hrhs_int : IntervalIntegrable (fun s ↦ L + M * ‖v s - u s‖) volume 0 t₁ :=
        intervalIntegrable_const.add (hv_ii.const_mul M)
      calc |∫ s in (0 : ℝ)..t₁, g₁ s - g₂ s|
          ≤ ∫ s in (0 : ℝ)..t₁, ‖g₁ s - g₂ s‖ := by
            change ‖∫ s in (0 : ℝ)..t₁, g₁ s - g₂ s‖ ≤ _
            exact intervalIntegral.norm_integral_le_integral_norm ht₁_pos.le
        _ ≤ ∫ s in (0 : ℝ)..t₁, L + M * ‖v s - u s‖ :=
            intervalIntegral.integral_mono_ae_restrict ht₁_pos.le (hi1.sub hi2).norm hrhs_int
              (hpt.mono fun s hs ↦ by simpa only [Real.norm_eq_abs] using hs)
        _ = t₁ * L + M * L := by
            rw [intervalIntegral.integral_add intervalIntegrable_const (hv_ii.const_mul M),
              intervalIntegral.integral_const, smul_eq_mul, sub_zero,
              intervalIntegral.integral_const_mul]
        _ ≤ K * L := by
            have : (t₁ + M) * L ≤ K * L :=
              mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hL_nn
            linarith
    have hL_nn : 0 ≤ ∫ s in (0 : ℝ)..t₁, ‖v s - u s‖ :=
      intervalIntegral.integral_nonneg ht₁_pos.le fun _ _ ↦ norm_nonneg _
    have hK_ge_one : 1 ≤ K := by dsimp [K]; linarith [ht₁_pos.le, hM_nn]
    have hnorm_diff : ‖pₙ t₁ - q₁‖ < δ_ball := by
      rw [← hqt₁]
      have ht1_icc : t₁ ∈ Icc 0 t₁ := right_mem_Icc.mpr ht₁_pos.le
      have hx1 := (hx_diff t₁ ht1_icc).trans (le_mul_of_one_le_left hL_nn hK_ge_one)
      have hy1 := (hy_diff t₁ ht1_icc).trans (le_mul_of_one_le_left hL_nn hK_ge_one)
      have hmax : ‖pₙ t₁ - q t₁‖ ≤ K * ∫ s in (0 : ℝ)..t₁, ‖v s - u s‖ := by
        change max ‖xₙ t₁ - (q t₁).1‖ (max ‖yₙ t₁ - (q t₁).2.1‖ ‖zₙ t₁ - (q t₁).2.2‖) ≤ _
        exact max_le hx1 (max_le hy1 hz_diff)
      calc ‖pₙ t₁ - q t₁‖ ≤ K * ∫ s in (0 : ℝ)..t₁, ‖v s - u s‖ := hmax
        _ ≤ K * ∫ s in (0 : ℝ)..t₁, ‖v₃ s - u₃ s‖ := mul_le_mul_of_nonneg_left hv_le_v3 hK_pos.le
        _ < K * (δ_ball / (2 * K)) := mul_lt_mul_of_pos_left hv3_l1 hK_pos
        _ = δ_ball / 2 := by field_simp [hK_pos.ne']
        _ < δ_ball := half_lt_self hδ_pos
    have hdist_diff : dist (Heisenberg.ccDist 0 (pₙ t₁)) (Heisenberg.ccDist 0 q₁) < η :=
      hδ_ball hnorm_diff
    rw [Real.dist_eq] at hdist_diff
    linarith [abs_lt.mp hdist_diff |>.1, hpₙ_dist]

/-- Sub-Riemannian exponential map `Exp_0(c, ψ, t)` for problem `P_0` (eqs. (13)–(16)
of `arXiv:2511.20491v1`), smoothly extended across `c = 0`. -/
@[nolint defsWithUnderscore]
def expZero (c ψ t : ℝ) : ℝ × ℝ × ℝ :=
  (t * (Real.cos ψ * Real.sinc (c * t) + Real.sin ψ * cosSubOneDiv (c * t)),
    t * (Real.sin ψ * Real.sinc (c * t) - Real.cos ψ * cosSubOneDiv (c * t)),
    t ^ 2 / 2 * subSinDivSq (c * t))

lemma expZero_def (c ψ t : ℝ) :
    expZero c ψ t =
      (t * (Real.cos ψ * Real.sinc (c * t) + Real.sin ψ * cosSubOneDiv (c * t)),
        t * (Real.sin ψ * Real.sinc (c * t) - Real.cos ψ * cosSubOneDiv (c * t)),
        t ^ 2 / 2 * subSinDivSq (c * t)) := by rfl

@[simp] lemma expZero_fst (c ψ t : ℝ) :
    (expZero c ψ t).1 =
      t * (Real.cos ψ * Real.sinc (c * t) + Real.sin ψ * cosSubOneDiv (c * t)) := by rfl

@[simp] lemma expZero_snd_fst (c ψ t : ℝ) :
    (expZero c ψ t).2.1 =
      t * (Real.sin ψ * Real.sinc (c * t) - Real.cos ψ * cosSubOneDiv (c * t)) := by rfl

@[simp] lemma expZero_snd_snd (c ψ t : ℝ) :
    (expZero c ψ t).2.2 = t ^ 2 / 2 * subSinDivSq (c * t) := by rfl

@[simp] theorem expZero_zero_time (c ψ : ℝ) : expZero c ψ 0 = 0 := by ext <;> simp [expZero_def]

/-- Explicit trigonometric formula (eqs. (13)–(15)) for `expZero c ψ t` when `c ≠ 0`. -/
theorem expZero_of_ne_zero {c : ℝ} (hc : c ≠ 0) (ψ t : ℝ) :
    expZero c ψ t =
      ((Real.sin (ψ + c * t) - Real.sin ψ) / c,
        (Real.cos ψ - Real.cos (ψ + c * t)) / c,
        (c * t - Real.sin (c * t)) / (2 * c ^ 2)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · ext <;> simp
  · have hct : c * t ≠ 0 := mul_ne_zero hc ht
    rw [expZero_def, Real.sinc_of_ne_zero hct, cosSubOneDiv_of_ne_zero hct,
      subSinDivSq_of_ne_zero hct]
    refine Prod.ext ?_ (Prod.ext ?_ (by field_simp [hc, ht]))
    · rw [Real.sin_add]; field_simp [hc, ht]; ring
    · rw [Real.cos_add]; field_simp [hc, ht]; ring

/-- Straight-line horizontal geodesic formula (eq. (16)) for `expZero 0 ψ t` at `c = 0`. -/
theorem expZero_zero_freq (ψ t : ℝ) : expZero 0 ψ t = (t * Real.cos ψ, t * Real.sin ψ, 0) := by
  ext <;> simp [expZero_def]

/-- Joint real-analytic smoothness of `(c, ψ, t) ↦ expZero c ψ t`. -/
theorem contDiff_expZero : ContDiff ℝ ω (fun p : ℝ × ℝ × ℝ ↦ expZero p.1 p.2.1 p.2.2) := by
  have hfun : (fun p : ℝ × ℝ × ℝ ↦ expZero p.1 p.2.1 p.2.2) =
      fun p : ℝ × ℝ × ℝ ↦
        (p.2.2 * (Real.cos p.2.1 * Real.sinc (p.1 * p.2.2) +
            Real.sin p.2.1 * cosSubOneDiv (p.1 * p.2.2)),
          p.2.2 * (Real.sin p.2.1 * Real.sinc (p.1 * p.2.2) -
            Real.cos p.2.1 * cosSubOneDiv (p.1 * p.2.2)),
          p.2.2 ^ 2 / 2 * subSinDivSq (p.1 * p.2.2)) :=
    funext fun p ↦ expZero_def p.1 p.2.1 p.2.2
  rw [hfun]
  have hc : ContDiff ℝ ω (fun p : ℝ × ℝ × ℝ ↦ p.1) := contDiff_fst
  have hψ : ContDiff ℝ ω (fun p : ℝ × ℝ × ℝ ↦ p.2.1) := contDiff_fst.comp contDiff_snd
  have ht : ContDiff ℝ ω (fun p : ℝ × ℝ × ℝ ↦ p.2.2) := contDiff_snd.comp contDiff_snd
  have hct : ContDiff ℝ ω (fun p : ℝ × ℝ × ℝ ↦ p.1 * p.2.2) := hc.mul ht
  exact (ht.mul (((Real.contDiff_cos.comp hψ).mul (contDiff_sinc.comp hct)).add
    ((Real.contDiff_sin.comp hψ).mul (contDiff_cosSubOneDiv.comp hct)))).prodMk
    ((ht.mul (((Real.contDiff_sin.comp hψ).mul (contDiff_sinc.comp hct)).sub
      ((Real.contDiff_cos.comp hψ).mul (contDiff_cosSubOneDiv.comp hct)))).prodMk
      (((ht.pow 2).div_const 2).mul (contDiff_subSinDivSq.comp hct)))

/-- Real-analytic smoothness of `t ↦ expZero c ψ t`. -/
theorem contDiff_expZero_time (c ψ : ℝ) : ContDiff ℝ ω (expZero c ψ) :=
  contDiff_expZero.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))

/-- Angular `2π`-periodicity `expZero c (ψ + 2π) t = expZero c ψ t`. -/
theorem expZero_add_two_pi (c ψ t : ℝ) : expZero c (ψ + 2 * Real.pi) t = expZero c ψ t := by
  simp [expZero_def, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Periodicity of `ψ ↦ expZero c ψ t` with period `2π`. -/
theorem periodic_expZero (c t : ℝ) : Function.Periodic (fun ψ ↦ expZero c ψ t) (2 * Real.pi) :=
  fun ψ ↦ expZero_add_two_pi c ψ t

/-- Sub-Riemannian exponential map `Exp_0(c, ψ, t)` with `ψ ∈ ℝ/(2πℤ)`. -/
@[nolint defsWithUnderscore]
def expZeroCircle (c : ℝ) (ψ : AddCircle (2 * Real.pi)) (t : ℝ) : ℝ × ℝ × ℝ :=
  (periodic_expZero c t).lift ψ

lemma expZeroCircle_def (c : ℝ) (ψ : AddCircle (2 * Real.pi)) (t : ℝ) :
    expZeroCircle c ψ t = (periodic_expZero c t).lift ψ := by rfl

@[simp] theorem expZeroCircle_coe (c ψ t : ℝ) :
    expZeroCircle c (ψ : AddCircle (2 * Real.pi)) t = expZero c ψ t :=
  (periodic_expZero c t).lift_coe ψ

@[simp] theorem expZeroCircle_zero_time (c : ℝ) (ψ : AddCircle (2 * Real.pi)) :
    expZeroCircle c ψ 0 = 0 := by
  induction ψ using QuotientAddGroup.induction_on with
  | H x => simp

private lemma hasDerivAt_expZero_time (c ψ t : ℝ) :
    HasDerivAt (expZero c ψ)
      (Real.cos (ψ + c * t) • frameX₁ (expZero c ψ t) +
        Real.sin (ψ + c * t) • frameX₂ (expZero c ψ t)) t := by
  rcases eq_or_ne c 0 with rfl | hc
  · have hlin : expZero 0 ψ = fun s : ℝ ↦ (s * Real.cos ψ, s * Real.sin ψ, (0 : ℝ)) :=
      funext fun s ↦ expZero_zero_freq ψ s
    rw [hlin]
    have h1 : HasDerivAt (fun s : ℝ ↦ s * Real.cos ψ) (Real.cos ψ) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.cos ψ)
    have h2 : HasDerivAt (fun s : ℝ ↦ s * Real.sin ψ) (Real.sin ψ) t := by
      simpa using (hasDerivAt_id t).mul_const (Real.sin ψ)
    convert h1.prodMk (h2.prodMk (hasDerivAt_const t (0 : ℝ))) using 1
    ext <;> simp [frameX₁_apply, frameX₂_apply]; ring
  · have htrig : expZero c ψ = fun s : ℝ ↦
        ((Real.sin (ψ + c * s) - Real.sin ψ) / c,
          (Real.cos ψ - Real.cos (ψ + c * s)) / c,
          (c * s - Real.sin (c * s)) / (2 * c ^ 2)) :=
      funext fun s ↦ expZero_of_ne_zero hc ψ s
    have harg1 : HasDerivAt (fun s : ℝ ↦ ψ + c * s) c t := by
      simpa using ((hasDerivAt_id t).const_mul c).const_add ψ
    have harg0 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
      simpa using (hasDerivAt_id t).const_mul c
    have h1 : HasDerivAt (fun s : ℝ ↦ (Real.sin (ψ + c * s) - Real.sin ψ) / c)
        (Real.cos (ψ + c * t)) t := by
      convert (harg1.sin.sub_const (Real.sin ψ)).div_const c using 1; field_simp [hc]
    have h2 : HasDerivAt (fun s : ℝ ↦ (Real.cos ψ - Real.cos (ψ + c * s)) / c)
        (Real.sin (ψ + c * t)) t := by
      convert ((hasDerivAt_const t (Real.cos ψ)).sub harg1.cos).div_const c using 1
      field_simp [hc]; ring
    have h3 : HasDerivAt (fun s : ℝ ↦ (c * s - Real.sin (c * s)) / (2 * c ^ 2))
        ((1 - Real.cos (c * t)) / (2 * c)) t := by
      convert (harg0.sub harg0.sin).div_const (2 * c ^ 2) using 1; field_simp [hc]
    have hprod := h1.prodMk (h2.prodMk h3)
    rw [← htrig] at hprod
    convert hprod using 1
    rw [expZero_of_ne_zero hc ψ t]
    ext
    · simp [frameX₁_apply, frameX₂_apply]
    · simp [frameX₁_apply, frameX₂_apply]
    · simp only [frameX₁_apply, frameX₂_apply, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      have hcos_sub : Real.cos (c * t) =
          Real.cos (ψ + c * t) * Real.cos ψ + Real.sin (ψ + c * t) * Real.sin ψ := by
        rw [← Real.cos_sub]; congr 1; ring
      rw [hcos_sub, ← Real.cos_sq_add_sin_sq (ψ + c * t)]
      field_simp [hc]; ring

/-- Every normal sub-Riemannian extremal trajectory `expZero c ψ` is an admissible horizontal
trajectory of `P_0` on `[0, t₁]` (`0 < t₁`) with unit-circle control
`t ↦ (cos(ψ + c t), sin(ψ + c t))`. -/
theorem isSubRiemannianAdmissible_expZero (c ψ : ℝ) {t₁ : ℝ} (ht₁ : 0 < t₁) :
    IsSubRiemannianAdmissible (expZero c ψ)
      (fun t ↦ (Real.cos (ψ + c * t), Real.sin (ψ + c * t)))
      (expZero c ψ t₁) t₁ := by
  refine isSubRiemannianAdmissible_of_contDiff ht₁.le
    ((contDiff_expZero_time c ψ).of_le (by simp)) (expZero_zero_time c ψ) rfl ?_
    (fun t _ ↦ by rw [mem_subRiemannianControlSet_iff]; exact (Real.cos_sq_add_sin_sq _).le)
    fun t _ ↦ (hasDerivAt_expZero_time c ψ t).deriv
  exact (by fun_prop : Continuous fun t ↦
    (Real.cos (ψ + c * t), Real.sin (ψ + c * t))).aestronglyMeasurable

/-- Upper bound `Heisenberg.ccDist 0 (expZero c ψ t₁) ≤ t₁` for `0 ≤ t₁`. -/
theorem ccDist_zero_expZero_le (c ψ : ℝ) {t₁ : ℝ} (ht₁ : 0 ≤ t₁) :
    Heisenberg.ccDist 0 (expZero c ψ t₁) ≤ t₁ := by
  rcases ht₁.eq_or_lt with rfl | ht₁_pos
  · simp
  · exact ccDist_le_of_isSubRiemannianAdmissible (isSubRiemannianAdmissible_expZero c ψ ht₁_pos)

/-- Upper bound `Heisenberg.ccDist 0 (expZeroCircle c ψ t₁) ≤ t₁` for `0 ≤ t₁`. -/
theorem ccDist_zero_expZeroCircle_le (c : ℝ) (ψ : AddCircle (2 * Real.pi)) {t₁ : ℝ}
    (ht₁ : 0 ≤ t₁) : Heisenberg.ccDist 0 (expZeroCircle c ψ t₁) ≤ t₁ := by
  induction ψ using QuotientAddGroup.induction_on with
  | H x => simpa using ccDist_zero_expZero_le c x ht₁

/-- Frequency map `c(ε, θ) = sin θ / ε` from eq. (17). -/
@[nolint defsWithUnderscore]
def subRiemannianFreq (ε θ : ℝ) : ℝ := Real.sin θ / ε

lemma subRiemannianFreq_def (ε θ : ℝ) : subRiemannianFreq ε θ = Real.sin θ / ε := by rfl

/-- Inverse angle map `θ(ε, c) = arcsin(ε c)` inverting eq. (17) on `[-π/2, π/2]` when
`|ε c| ≤ 1`. -/
@[nolint defsWithUnderscore]
def riemannianAngle (ε c : ℝ) : ℝ := Real.arcsin (ε * c)

lemma riemannianAngle_def (ε c : ℝ) : riemannianAngle ε c = Real.arcsin (ε * c) := by rfl

/-- Membership `riemannianAngle ε c ∈ [-π/2, π/2]`. -/
theorem riemannianAngle_mem_Icc (ε c : ℝ) :
    riemannianAngle ε c ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [riemannianAngle_def]; exact Real.arcsin_mem_Icc (ε * c)

/-- Right-inverse law `subRiemannianFreq ε (riemannianAngle ε c) = c` for `ε ≠ 0` and `|ε c| ≤ 1`.
-/
theorem subRiemannianFreq_riemannianAngle {ε c : ℝ} (hε : ε ≠ 0) (hc : |ε * c| ≤ 1) :
    subRiemannianFreq ε (riemannianAngle ε c) = c := by
  have hmem := abs_le.mp hc
  rw [subRiemannianFreq_def, riemannianAngle_def, Real.sin_arcsin hmem.1 hmem.2,
    mul_div_cancel_left₀ c hε]

/-- Equivariance of `expZero` under rotation `Heisenberg.symmRot α` around the `z`-axis. -/
theorem expZero_add_angle (c ψ α t : ℝ) :
    expZero c (ψ + α) t = Heisenberg.symmRot α (expZero c ψ t) := by
  rw [Heisenberg.symmRot_def, expZero_def, expZero_def, Real.cos_add, Real.sin_add]
  ext <;> dsimp only <;> ring

/-- Equivariance of `expZeroCircle` under rotation `Heisenberg.symmRot α` around the `z`-axis. -/
theorem expZeroCircle_add_angle (c : ℝ) (ψ : AddCircle (2 * Real.pi)) (α t : ℝ) :
    expZeroCircle c (ψ + (α : AddCircle (2 * Real.pi))) t =
      Heisenberg.symmRot α (expZeroCircle c ψ t) := by
  induction ψ using QuotientAddGroup.induction_on with
  | H x =>
    rw [← QuotientAddGroup.mk_add, expZeroCircle_coe, expZeroCircle_coe]
    exact expZero_add_angle c x α t

/-- Exact `x`-coordinate scaling identity between `expEps` and `expZero` for `ε ≠ 0`. -/
theorem expEps_fst_eq_cos_mul_expZero {ε : ℝ} (hε : ε ≠ 0) (θ φ t : ℝ) :
    (expEps ε θ φ t).1 = Real.cos θ * (expZero (subRiemannianFreq ε θ) φ t).1 := by
  rcases eq_or_ne (Real.sin θ) 0 with hsin0 | hsin
  · have hv3 : (unitTangent ε θ φ).2.2 = 0 := by rw [unitTangent_snd_snd, hsin0, mul_zero]
    rw [expEps_def, cartExpEps_smul_of_v3_eq_zero hv3, subRiemannianFreq_def, hsin0, zero_div,
      expZero_zero_freq, unitTangent_fst]; ring
  · have hc : subRiemannianFreq ε θ ≠ 0 := by
      rw [subRiemannianFreq_def]; exact div_ne_zero hsin hε
    rw [expEps_of_sin_ne_zero hε hsin φ t, expZero_of_ne_zero hc φ t, subRiemannianFreq_def,
      Real.sin_add]
    dsimp only; field_simp [hε, hsin]; ring

/-- Exact `y`-coordinate scaling identity between `expEps` and `expZero` for `ε ≠ 0`. -/
theorem expEps_snd_fst_eq_cos_mul_expZero {ε : ℝ} (hε : ε ≠ 0) (θ φ t : ℝ) :
    (expEps ε θ φ t).2.1 = Real.cos θ * (expZero (subRiemannianFreq ε θ) φ t).2.1 := by
  rcases eq_or_ne (Real.sin θ) 0 with hsin0 | hsin
  · have hv3 : (unitTangent ε θ φ).2.2 = 0 := by rw [unitTangent_snd_snd, hsin0, mul_zero]
    rw [expEps_def, cartExpEps_smul_of_v3_eq_zero hv3, subRiemannianFreq_def, hsin0, zero_div,
      expZero_zero_freq, unitTangent_snd_fst]; ring
  · have hc : subRiemannianFreq ε θ ≠ 0 := by
      rw [subRiemannianFreq_def]; exact div_ne_zero hsin hε
    rw [expEps_of_sin_ne_zero hε hsin φ t, expZero_of_ne_zero hc φ t, subRiemannianFreq_def,
      Real.cos_add]
    dsimp only; field_simp [hε, hsin]; ring

/-- Exact `z`-coordinate difference identity (line 442 of `riem_heis.tex`) between `expEps` and
`expZero` for `ε ≠ 0`. -/
theorem expEps_snd_snd_sub_expZero {ε : ℝ} (hε : ε ≠ 0) (θ φ t : ℝ) :
    (expEps ε θ φ t).2.2 - (expZero (subRiemannianFreq ε θ) φ t).2.2 =
      (ε / 2) * (t * Real.sin θ + ε * Real.sin (t * Real.sin θ / ε)) := by
  rcases eq_or_ne (Real.sin θ) 0 with hsin0 | hsin
  · have hv3 : (unitTangent ε θ φ).2.2 = 0 := by rw [unitTangent_snd_snd, hsin0, mul_zero]
    rw [expEps_def, cartExpEps_smul_of_v3_eq_zero hv3, subRiemannianFreq_def, hsin0, zero_div,
      expZero_zero_freq]; simp
  · have hc : subRiemannianFreq ε θ ≠ 0 := by
      rw [subRiemannianFreq_def]; exact div_ne_zero hsin hε
    rw [expEps_of_sin_ne_zero hε hsin φ t, expZero_of_ne_zero hc φ t, subRiemannianFreq_def]
    dsimp only; rw [show Real.sin θ / ε * t = t * Real.sin θ / ε by ring]
    field_simp [hε, hsin]; ring

/-- Equivariance of `expEps` under rotation `Heisenberg.symmRot α` around the `z`-axis. -/
theorem expEps_add_angle (ε θ φ α t : ℝ) :
    expEps ε θ (φ + α) t = Heisenberg.symmRot α (expEps ε θ φ t) := by
  rcases eq_or_ne ε 0 with rfl | hε
  · have hv1 : (unitTangent 0 θ (φ + α)).2.2 = 0 := by rw [unitTangent_snd_snd, zero_mul]
    have hv0 : (unitTangent 0 θ φ).2.2 = 0 := by rw [unitTangent_snd_snd, zero_mul]
    rw [Heisenberg.symmRot_def, expEps_def, expEps_def, cartExpEps_smul_of_v3_eq_zero hv1,
      cartExpEps_smul_of_v3_eq_zero hv0]
    simp only [unitTangent_fst, unitTangent_snd_fst, Real.cos_add, Real.sin_add]
    ext <;> dsimp only <;> ring
  · have hrot := expZero_add_angle (subRiemannianFreq ε θ) φ α t
    rw [Heisenberg.symmRot_def] at hrot ⊢
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [expEps_fst_eq_cos_mul_expZero hε, expEps_fst_eq_cos_mul_expZero hε,
        expEps_snd_fst_eq_cos_mul_expZero hε, congrArg Prod.fst hrot]; dsimp only; ring
    · rw [expEps_snd_fst_eq_cos_mul_expZero hε, expEps_fst_eq_cos_mul_expZero hε,
        expEps_snd_fst_eq_cos_mul_expZero hε, congrArg (fun p ↦ p.2.1) hrot]; dsimp only; ring
    · have hz1 := expEps_snd_snd_sub_expZero hε θ (φ + α) t
      have hz0 := expEps_snd_snd_sub_expZero hε θ φ t
      have hz_eq : (expZero (subRiemannianFreq ε θ) (φ + α) t).2.2 =
          (expZero (subRiemannianFreq ε θ) φ t).2.2 := by simp [expZero_snd_snd]
      dsimp only; linarith

/-- Equivariance of `expEpsCircle` under rotation `Heisenberg.symmRot α` around the `z`-axis. -/
theorem expEpsCircle_add_angle (ε θ : ℝ) (φ : AddCircle (2 * Real.pi)) (α t : ℝ) :
    expEpsCircle ε θ (φ + (α : AddCircle (2 * Real.pi))) t =
      Heisenberg.symmRot α (expEpsCircle ε θ φ t) := by
  induction φ using QuotientAddGroup.induction_on with
  | H x =>
    rw [← QuotientAddGroup.mk_add, expEpsCircle_coe, expEpsCircle_coe]
    exact expEps_add_angle ε θ x α t

private lemma sq_fst_add_sq_snd_fst_expZero_le (c ψ t : ℝ) :
    (expZero c ψ t).1 ^ 2 + (expZero c ψ t).2.1 ^ 2 ≤ t ^ 2 := by
  rcases eq_or_ne (c * t) 0 with hct0 | hct
  · rw [expZero_fst, expZero_snd_fst, hct0, Real.sinc_zero, cosSubOneDiv_zero]
    linear_combination t ^ 2 * Real.cos_sq_add_sin_sq ψ
  · set s := c * t / 2
    have hs : s ≠ 0 := div_ne_zero hct two_ne_zero
    have hct_eq : c * t = 2 * s := by dsimp [s]; ring
    have hsc : Real.sinc (c * t) ^ 2 + cosSubOneDiv (c * t) ^ 2 = Real.sinc s ^ 2 := by
      rw [Real.sinc_of_ne_zero hct, cosSubOneDiv_of_ne_zero hct, Real.sinc_of_ne_zero hs, hct_eq]
      field_simp [hs]
      rw [eq_sub_of_add_eq (Real.sin_sq_add_cos_sq (2 * s)), Real.cos_two_mul',
        eq_sub_of_add_eq (Real.cos_sq_add_sin_sq s)]
      ring
    have halg : (expZero c ψ t).1 ^ 2 + (expZero c ψ t).2.1 ^ 2 =
        t ^ 2 * (Real.sinc (c * t) ^ 2 + cosSubOneDiv (c * t) ^ 2) := by
      rw [expZero_fst, expZero_snd_fst]
      linear_combination
        t ^ 2 * (Real.sinc (c * t) ^ 2 + cosSubOneDiv (c * t) ^ 2) * Real.cos_sq_add_sin_sq ψ
    have hsinc_le : Real.sinc s ^ 2 ≤ 1 := by
      simpa only [sq_le_one_iff_abs_le_one] using Real.abs_sinc_le_one s
    rw [halg, hsc]; nlinarith [sq_nonneg t]

/-- Explicit uniform `O(ε²)` error bound between `expEpsCircle` and `expZeroCircle` across the
entire sphere parameter domain `r * |sin θ| ≤ 2π ε` for `θ ∈ [-π/2, π/2]`. -/
theorem norm_expEpsCircle_sub_expZeroCircle_le {r ε θ : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) (hdom : r * |Real.sin θ| ≤ 2 * Real.pi * ε)
    (φ : AddCircle (2 * Real.pi)) :
    ‖expEpsCircle ε θ φ r - expZeroCircle (subRiemannianFreq ε θ) φ r‖ ≤
      max ((2 * Real.pi) ^ 2 / r) ((2 * Real.pi + 1) / 2) * ε ^ 2 := by
  induction φ using QuotientAddGroup.induction_on with
  | H x =>
    simp only [expEpsCircle_coe, expZeroCircle_coe]
    have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ
    have h1_sub_cos : |Real.cos θ - 1| ≤ Real.sin θ ^ 2 := by
      rw [abs_of_nonpos (by linarith [Real.cos_le_one θ]), neg_sub]
      have hid : (1 - Real.cos θ) * (1 + Real.cos θ) = Real.sin θ ^ 2 := by
        linear_combination -(Real.cos_sq_add_sin_sq θ)
      nlinarith
    have hsin_sq : Real.sin θ ^ 2 ≤ (2 * Real.pi / r) ^ 2 * ε ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) ((le_div_iff₀' hr).mpr hdom) 2
      rw [sq_abs] at hsq; exact hsq.trans_eq (by ring)
    have hxy_r := sq_fst_add_sq_snd_fst_expZero_le (subRiemannianFreq ε θ) x r
    have hx_le : |(expZero (subRiemannianFreq ε θ) x r).1| ≤ r :=
      abs_le.mpr (abs_le_of_sq_le_sq'
        (by nlinarith [sq_nonneg (expZero (subRiemannianFreq ε θ) x r).2.1]) hr.le)
    have hy_le : |(expZero (subRiemannianFreq ε θ) x r).2.1| ≤ r :=
      abs_le.mpr (abs_le_of_sq_le_sq'
        (by nlinarith [sq_nonneg (expZero (subRiemannianFreq ε θ) x r).1]) hr.le)
    have hdx : |(expEps ε θ x r - expZero (subRiemannianFreq ε θ) x r).1| ≤
        (2 * Real.pi) ^ 2 / r * ε ^ 2 := by
      rw [Prod.fst_sub, expEps_fst_eq_cos_mul_expZero hε.ne',
        show Real.cos θ * (expZero (subRiemannianFreq ε θ) x r).1 -
          (expZero (subRiemannianFreq ε θ) x r).1 =
          (Real.cos θ - 1) * (expZero (subRiemannianFreq ε θ) x r).1 by ring, abs_mul]
      calc |Real.cos θ - 1| * |(expZero (subRiemannianFreq ε θ) x r).1|
          ≤ ((2 * Real.pi / r) ^ 2 * ε ^ 2) * r :=
            mul_le_mul (h1_sub_cos.trans hsin_sq) hx_le (abs_nonneg _) (by positivity)
        _ = (2 * Real.pi) ^ 2 / r * ε ^ 2 := by field_simp [hr.ne']
    have hdy : |(expEps ε θ x r - expZero (subRiemannianFreq ε θ) x r).2.1| ≤
        (2 * Real.pi) ^ 2 / r * ε ^ 2 := by
      rw [Prod.snd_sub, Prod.fst_sub, expEps_snd_fst_eq_cos_mul_expZero hε.ne',
        show Real.cos θ * (expZero (subRiemannianFreq ε θ) x r).2.1 -
          (expZero (subRiemannianFreq ε θ) x r).2.1 =
          (Real.cos θ - 1) * (expZero (subRiemannianFreq ε θ) x r).2.1 by ring, abs_mul]
      calc |Real.cos θ - 1| * |(expZero (subRiemannianFreq ε θ) x r).2.1|
          ≤ ((2 * Real.pi / r) ^ 2 * ε ^ 2) * r :=
            mul_le_mul (h1_sub_cos.trans hsin_sq) hy_le (abs_nonneg _) (by positivity)
        _ = (2 * Real.pi) ^ 2 / r * ε ^ 2 := by field_simp [hr.ne']
    have hdz : |(expEps ε θ x r - expZero (subRiemannianFreq ε θ) x r).2.2| ≤
        (2 * Real.pi + 1) / 2 * ε ^ 2 := by
      rw [Prod.snd_sub, Prod.snd_sub, expEps_snd_snd_sub_expZero hε.ne', abs_mul, abs_div,
        abs_of_pos hε, abs_of_pos (zero_lt_two' ℝ)]
      have htri := abs_add_le (r * Real.sin θ) (ε * Real.sin (r * Real.sin θ / ε))
      rw [abs_mul, abs_of_pos hr, abs_mul, abs_of_pos hε] at htri
      have hsin1 : ε * |Real.sin (r * Real.sin θ / ε)| ≤ ε :=
        mul_le_of_le_one_right hε.le (Real.abs_sin_le_one _)
      have hsum : |r * Real.sin θ + ε * Real.sin (r * Real.sin θ / ε)| ≤ (2 * Real.pi + 1) * ε :=
        by linarith
      calc ε / 2 * |r * Real.sin θ + ε * Real.sin (r * Real.sin θ / ε)|
          ≤ ε / 2 * ((2 * Real.pi + 1) * ε) := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (2 * Real.pi + 1) / 2 * ε ^ 2 := by ring
    rw [Prod.norm_def, Prod.norm_def]
    simp only [Real.norm_eq_abs, max_le_iff]
    exact ⟨hdx.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ε)),
      hdy.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ε)),
      hdz.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ε))⟩

end SubRiemannianProblemAndExp

end Papers.arxiv_2511_20491

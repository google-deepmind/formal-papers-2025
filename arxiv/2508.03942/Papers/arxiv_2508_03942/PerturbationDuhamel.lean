module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Kowalczyk, Jan Sieber, "Dynamics of
   singularly perturbed sliding flow in Filippov systems", arXiv:2508.03942,
   https://arxiv.org/abs/2508.03942. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03942.Convergence
public import Papers.arxiv_2508_03942.NonlinearTaylor

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Rescaled Moving-Frame Duhamel Representation & Uniform Bounds

Provides the Section 3 rescaled coordinate transforms, the integral-by-parts Duhamel formula for
the moving fast variable along any `NonSlidingFullTraj`, and uniform (`ρ_t`-independent) bounds on
the rescaled moving fast state `rescaledY` and switching functional `rescaledH` under quadratic
`C^2` Taylor remainder and slow-drift bounds.

## Main declarations

* `Papers.arxiv_2508_03942.rescaledX`, `Papers.arxiv_2508_03942.rescaledYOld`,
  `Papers.arxiv_2508_03942.rescaledY`, `Papers.arxiv_2508_03942.rescaledH`: Section 3
  zoomed-in, coordinate-shifted, moving fast coordinates (`main.tex:353, 411, 515`).
* `Papers.arxiv_2508_03942.rescaledX_sub_eq_integral`: slow rescaled increment as an integral
  of the branch vector field.
* `Papers.arxiv_2508_03942.duhamel_movingFast_eq`: exact Duhamel formula for `rescaledY` via
  Fubini / integration by parts (`main.tex:441–531`).
* `Papers.arxiv_2508_03942.duhamel_movingFast_norm_le`: `ρ_t`-independent norm bound on
  `rescaledY` from exponential stability of `g_y^0`.
* `Papers.arxiv_2508_03942.rescaledH_abs_le`: `ρ_t`-independent bound on `|rescaledH τ|` via the
  last near-switching exit time.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2508.03942`), Section 3 (Eqs. (16)–(37)) and Section 5
  (`main.tex:997`).
-/

public section

open Filter Set Topology Metric MeasureTheory

namespace Papers.arxiv_2508_03942

section General

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-! ### 1. Rescaled Shifted Moving-Frame Coordinates (`Section 3`) -/

/-- Rescaled and shifted slow state `X̃(τ) = ε⁻¹ (x(ε τ) - x₀ - ε δ_x)` (`main.tex:353, 411`). -/
noncomputable def rescaledX (S : SlowFastFilippovSystem E F) (ε : ℝ) (x : ℝ → E) (τ : ℝ) : E :=
  ε⁻¹ • (x (ε * τ) - S.x₀ - ε • S.shiftX)

/-- Rescaled and shifted original fast state `Ỹ_old(τ) = ε⁻¹ (y(ε τ) - y_c(x₀) - ε δ_y)`
(`main.tex:353, 411`). -/
noncomputable def rescaledYOld (S : SlowFastFilippovSystem E F) (ε : ℝ) (y : ℝ → F) (τ : ℝ) : F :=
  ε⁻¹ • (y (ε * τ) - S.yc S.x₀ - ε • S.shiftY)

/-- Rescaled moving fast state `Ỹ(τ) = -g_y^0 Ỹ_old(τ) - g_x^0 X̃(τ)` (`main.tex:515`). -/
noncomputable def rescaledY (S : SlowFastFilippovSystem E F) (ε : ℝ) (x : ℝ → E) (y : ℝ → F)
    (τ : ℝ) : F :=
  S.toLinearized.toMovingFast (rescaledX S ε x τ) (rescaledYOld S ε y τ)

/-- Rescaled switching functional `H(X̃(τ), Ỹ(τ))` (`main.tex:526`). -/
noncomputable def rescaledH (S : SlowFastFilippovSystem E F) (ε : ℝ) (x : ℝ → E) (y : ℝ → F)
    (τ : ℝ) : ℝ :=
  S.toLinearized.switchFun (rescaledX S ε x τ) (rescaledY S ε x y τ)

theorem rescaledX_def (S : SlowFastFilippovSystem E F) (ε : ℝ) (x : ℝ → E) (τ : ℝ) :
    rescaledX S ε x τ = ε⁻¹ • (x (ε * τ) - S.x₀ - ε • S.shiftX) := by rfl

@[simp]
theorem rescaledX_apply (S : SlowFastFilippovSystem E F) (ε : ℝ) (x : ℝ → E) (τ : ℝ) :
    rescaledX S ε x τ = ε⁻¹ • (x (ε * τ) - S.x₀ - ε • S.shiftX) := by rfl

theorem rescaledYOld_def (S : SlowFastFilippovSystem E F) (ε : ℝ) (y : ℝ → F) (τ : ℝ) :
    rescaledYOld S ε y τ = ε⁻¹ • (y (ε * τ) - S.yc S.x₀ - ε • S.shiftY) := by rfl

@[simp]
theorem rescaledYOld_apply (S : SlowFastFilippovSystem E F) (ε : ℝ) (y : ℝ → F) (τ : ℝ) :
    rescaledYOld S ε y τ = ε⁻¹ • (y (ε * τ) - S.yc S.x₀ - ε • S.shiftY) := by rfl

theorem rescaledY_def (S : SlowFastFilippovSystem E F) (ε : ℝ) (x : ℝ → E) (y : ℝ → F) (τ : ℝ) :
    rescaledY S ε x y τ = S.toLinearized.toMovingFast (rescaledX S ε x τ)
      (rescaledYOld S ε y τ) := by rfl

@[simp]
theorem rescaledY_apply (S : SlowFastFilippovSystem E F) (ε : ℝ) (x : ℝ → E) (y : ℝ → F)
    (τ : ℝ) :
    rescaledY S ε x y τ = S.toLinearized.toMovingFast (rescaledX S ε x τ)
      (rescaledYOld S ε y τ) := by rfl

theorem rescaledH_def (S : SlowFastFilippovSystem E F) (ε : ℝ) (x : ℝ → E) (y : ℝ → F) (τ : ℝ) :
    rescaledH S ε x y τ = S.toLinearized.switchFun (rescaledX S ε x τ)
      (rescaledY S ε x y τ) := by rfl

@[simp]
theorem rescaledH_apply (S : SlowFastFilippovSystem E F) (ε : ℝ) (x : ℝ → E) (y : ℝ → F)
    (τ : ℝ) :
    rescaledH S ε x y τ = S.toLinearized.switchFun (rescaledX S ε x τ)
      (rescaledY S ε x y τ) := by rfl

theorem rescaledX_sub_rescaledX (S : SlowFastFilippovSystem E F) (ε : ℝ)
    (x : ℝ → E) (a b : ℝ) :
    rescaledX S ε x b - rescaledX S ε x a = ε⁻¹ • (x (ε * b) - x (ε * a)) := by
  simp only [rescaledX_apply, ← smul_sub]
  congr 1; abel

theorem rescaledYOld_sub_rescaledYOld (S : SlowFastFilippovSystem E F) (ε : ℝ)
    (y : ℝ → F) (a b : ℝ) :
    rescaledYOld S ε y b - rescaledYOld S ε y a = ε⁻¹ • (y (ε * b) - y (ε * a)) := by
  simp only [rescaledYOld_apply, ← smul_sub]
  congr 1; abel

theorem rescaledX_smul_shift (S : SlowFastFilippovSystem E F) {ε : ℝ} (hε : ε ≠ 0)
    (x : ℝ → E) (τ : ℝ) :
    x (ε * τ) - S.x₀ = ε • (rescaledX S ε x τ + S.shiftX) := by
  simp only [rescaledX_apply, smul_add, smul_smul, mul_inv_cancel₀ hε, one_smul]
  abel

theorem rescaledYOld_smul_shift (S : SlowFastFilippovSystem E F) {ε : ℝ} (hε : ε ≠ 0)
    (y : ℝ → F) (τ : ℝ) :
    y (ε * τ) - S.yc S.x₀ = ε • (rescaledYOld S ε y τ + S.shiftY) := by
  simp only [rescaledYOld_apply, smul_add, smul_smul, mul_inv_cancel₀ hε, one_smul]
  abel

theorem rescaledH_eq_linear_h (S : SlowFastFilippovSystem E F) {ε : ℝ} (hε : ε ≠ 0)
    (x : ℝ → E) (y : ℝ → F) (τ : ℝ) :
    ε * rescaledH S ε x y τ =
      S.toLinearized.hx₀ (x (ε * τ) - S.x₀) + S.toLinearized.hy₀ (y (ε * τ) - S.yc S.x₀) +
        ε * S.hε₀ := by
  rw [rescaledX_smul_shift S hε, rescaledYOld_smul_shift S hε]
  simp only [map_smul, smul_add, map_add, smul_eq_mul, rescaledH_apply, rescaledY_apply,
    ← LinearizedSlowFast.hx₀_add_hy₀_eq_switchFun]
  have hel : ε * (S.toLinearized.hx₀ S.shiftX + S.toLinearized.hy₀ S.shiftY + S.hε₀) = 0 := by
    rw [S.shift_eliminates_h, mul_zero]
  linarith

/-! ### 2. Measurability, Integrability, and Slow/Fast Identities Along `NonSlidingFullTraj` -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] in
private lemma continuousOn_rescaled_triple {ε ρ_t : ℝ} (hε : 0 < ε) {x : ℝ → E} {y : ℝ → F}
    (hx : ContinuousOn x (Icc 0 (ε * ρ_t))) (hy : ContinuousOn y (Icc 0 (ε * ρ_t))) :
    ContinuousOn (fun u : ℝ ↦ (x (ε * u), y (ε * u), ε)) (Icc 0 ρ_t) := by
  have hmul : MapsTo (fun u : ℝ ↦ ε * u) (Icc 0 ρ_t) (Icc 0 (ε * ρ_t)) := fun u hu ↦
    ⟨mul_nonneg hε.le hu.1, mul_le_mul_of_nonneg_left hu.2 hε.le⟩
  exact (hx.comp (continuous_const_mul ε).continuousOn hmul).prodMk
    ((hy.comp (continuous_const_mul ε).continuousOn hmul).prodMk continuousOn_const)

theorem continuousOn_rescaledX (S : SlowFastFilippovSystem E F) {ε ρ_t : ℝ}
    (hε : 0 < ε) {x : ℝ → E} (hx : ContinuousOn x (Icc 0 (ε * ρ_t))) :
    ContinuousOn (rescaledX S ε x) (Icc 0 ρ_t) := by
  have hmul : MapsTo (fun u : ℝ ↦ ε * u) (Icc 0 ρ_t) (Icc 0 (ε * ρ_t)) := fun u hu ↦
    ⟨mul_nonneg hε.le hu.1, mul_le_mul_of_nonneg_left hu.2 hε.le⟩
  rw [show rescaledX S ε x = fun u ↦ ε⁻¹ • (x (ε * u) - S.x₀ - ε • S.shiftX) by
    ext u; rw [rescaledX_apply]]
  exact (((hx.comp (continuous_const_mul ε).continuousOn hmul).sub
    continuousOn_const).sub continuousOn_const).const_smul ε⁻¹

theorem continuousOn_rescaledYOld (S : SlowFastFilippovSystem E F) {ε ρ_t : ℝ}
    (hε : 0 < ε) {y : ℝ → F} (hy : ContinuousOn y (Icc 0 (ε * ρ_t))) :
    ContinuousOn (rescaledYOld S ε y) (Icc 0 ρ_t) := by
  have hmul : MapsTo (fun u : ℝ ↦ ε * u) (Icc 0 ρ_t) (Icc 0 (ε * ρ_t)) := fun u hu ↦
    ⟨mul_nonneg hε.le hu.1, mul_le_mul_of_nonneg_left hu.2 hε.le⟩
  rw [show rescaledYOld S ε y = fun u ↦ ε⁻¹ • (y (ε * u) - S.yc S.x₀ - ε • S.shiftY) by
    ext u; rw [rescaledYOld_apply]]
  exact (((hy.comp (continuous_const_mul ε).continuousOn hmul).sub
    continuousOn_const).sub continuousOn_const).const_smul ε⁻¹

theorem continuousOn_rescaledY (S : SlowFastFilippovSystem E F) {ε ρ_t : ℝ}
    (hε : 0 < ε) {x : ℝ → E} {y : ℝ → F} (hx : ContinuousOn x (Icc 0 (ε * ρ_t)))
    (hy : ContinuousOn y (Icc 0 (ε * ρ_t))) :
    ContinuousOn (rescaledY S ε x y) (Icc 0 ρ_t) := by
  have h1 := continuousOn_rescaledX S hε hx
  have h2 := continuousOn_rescaledYOld S hε hy
  rw [show rescaledY S ε x y = fun u ↦ -S.toLinearized.gy₀ (rescaledYOld S ε y u) -
      S.toLinearized.gx₀ (rescaledX S ε x u) by
    ext u; rw [rescaledY_apply, LinearizedSlowFast.toMovingFast_apply]]
  exact (S.toLinearized.gy₀.continuous.comp_continuousOn h2).neg.sub
    (S.toLinearized.gx₀.continuous.comp_continuousOn h1)

theorem continuousOn_rescaledH (S : SlowFastFilippovSystem E F) {ε ρ_t : ℝ}
    (hε : 0 < ε) {x : ℝ → E} {y : ℝ → F} (hx : ContinuousOn x (Icc 0 (ε * ρ_t)))
    (hy : ContinuousOn y (Icc 0 (ε * ρ_t))) :
    ContinuousOn (rescaledH S ε x y) (Icc 0 ρ_t) := by
  have h1 := continuousOn_rescaledX S hε hx
  have h2 := continuousOn_rescaledY S hε hx hy
  rw [show rescaledH S ε x y = fun u ↦ S.toLinearized.hrdx₀ (rescaledX S ε x u) -
      S.toLinearized.hy₀ (S.toLinearized.gyInv (rescaledY S ε x y u)) by
    ext u; rw [rescaledH_apply, LinearizedSlowFast.switchFun_apply]]
  exact (S.toLinearized.hrdx₀.continuous.comp_continuousOn h1).sub
    ((S.toLinearized.hy₀.comp S.toLinearized.gyInv).continuous.comp_continuousOn h2)

private lemma continuousOn_g_rescaled {S : SlowFastFilippovSystem E F} {ε ρ_t : ℝ}
    {x : ℝ → E} {y : ℝ → F} (traj : NonSlidingFullTraj S ε (ε * ρ_t) x y) :
    ContinuousOn (fun u : ℝ ↦ S.g (x (ε * u)) (y (ε * u)) ε) (Icc 0 ρ_t) := by
  have hmaps : MapsTo (fun u : ℝ ↦ (x (ε * u), y (ε * u), ε)) (Icc 0 ρ_t) S.U := fun u hu ↦
    traj.in_U (ε * u) ⟨mul_nonneg traj.eps_pos.le hu.1, mul_le_mul_of_nonneg_left hu.2
      traj.eps_pos.le⟩
  exact S.contDiffOn_g.continuousOn.comp
    (continuousOn_rescaled_triple traj.eps_pos traj.x_cont traj.y_cont) hmaps

private lemma integrableOn_branch_slow_full {S : SlowFastFilippovSystem E F} {ε ρ_t : ℝ}
    {x : ℝ → E} {y : ℝ → F} (traj : NonSlidingFullTraj S ε (ε * ρ_t) x y) :
    IntegrableOn (fun s : ℝ ↦
      if traj.branch s then S.fPlus (x s) (y s) ε else S.fMinus (x s) (y s) ε)
      (Icc 0 (ε * ρ_t)) := by
  let fp : ℝ → E := fun s ↦ S.fPlus (x s) (y s) ε
  let fm : ℝ → E := fun s ↦ S.fMinus (x s) (y s) ε
  have htrip : ContinuousOn (fun s : ℝ ↦ (x s, y s, ε)) (Icc 0 (ε * ρ_t)) :=
    traj.x_cont.prodMk (traj.y_cont.prodMk continuousOn_const)
  have hfp : ContinuousOn fp (Icc 0 (ε * ρ_t)) :=
    S.contDiffOn_fPlus.continuousOn.comp htrip traj.in_U
  have hfm : ContinuousOn fm (Icc 0 (ε * ρ_t)) :=
    S.contDiffOn_fMinus.continuousOn.comp htrip traj.in_U
  obtain ⟨Cp, hCp⟩ := isCompact_Icc.exists_bound_of_continuousOn hfp
  obtain ⟨Cm, hCm⟩ := isCompact_Icc.exists_bound_of_continuousOn hfm
  let A : Set ℝ := {s : ℝ | traj.branch s = true}
  have hA : MeasurableSet A := traj.branch_meas (measurableSet_singleton true)
  have heq : (fun s : ℝ ↦ if traj.branch s then fp s else fm s) = A.piecewise fp fm := by
    ext s; simp [A, Set.piecewise]
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ if traj.branch s then fp s else fm s)
      (volume.restrict (Icc 0 (ε * ρ_t))) := by
    rw [heq]
    exact AEStronglyMeasurable.piecewise hA.nullMeasurableSet
      ((hfp.aestronglyMeasurable measurableSet_Icc).mono_measure Measure.restrict_le_self)
      ((hfm.aestronglyMeasurable measurableSet_Icc).mono_measure Measure.restrict_le_self)
  refine Integrable.of_bound hmeas (max Cp Cm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  split_ifs
  · exact (hCp s hs).trans (le_max_left _ _)
  · exact (hCm s hs).trans (le_max_right _ _)

private lemma exists_bound_and_meas_rescaled_vel {S : SlowFastFilippovSystem E F} {ε ρ_t : ℝ}
    {x : ℝ → E} {y : ℝ → F} (traj : NonSlidingFullTraj S ε (ε * ρ_t) x y) :
    let vx : ℝ → E := fun u ↦
      if traj.branch (ε * u) then S.fPlus (x (ε * u)) (y (ε * u)) ε
      else S.fMinus (x (ε * u)) (y (ε * u)) ε
    AEStronglyMeasurable vx (volume.restrict (Icc 0 ρ_t)) ∧
      ∃ Cv : ℝ, ∀ u ∈ Icc 0 ρ_t, ‖vx u‖ ≤ Cv := by
  let fp : ℝ → E := fun u ↦ S.fPlus (x (ε * u)) (y (ε * u)) ε
  let fm : ℝ → E := fun u ↦ S.fMinus (x (ε * u)) (y (ε * u)) ε
  have htrip := continuousOn_rescaled_triple traj.eps_pos traj.x_cont traj.y_cont
  have hmaps : MapsTo (fun u : ℝ ↦ (x (ε * u), y (ε * u), ε)) (Icc 0 ρ_t) S.U := fun u hu ↦
    traj.in_U (ε * u) ⟨mul_nonneg traj.eps_pos.le hu.1, mul_le_mul_of_nonneg_left hu.2
      traj.eps_pos.le⟩
  have hfp : ContinuousOn fp (Icc 0 ρ_t) := S.contDiffOn_fPlus.continuousOn.comp htrip hmaps
  have hfm : ContinuousOn fm (Icc 0 ρ_t) := S.contDiffOn_fMinus.continuousOn.comp htrip hmaps
  obtain ⟨Cp, hCp⟩ := isCompact_Icc.exists_bound_of_continuousOn hfp
  obtain ⟨Cm, hCm⟩ := isCompact_Icc.exists_bound_of_continuousOn hfm
  let A : Set ℝ := {u : ℝ | traj.branch (ε * u) = true}
  have hA : MeasurableSet A :=
    (traj.branch_meas.comp (measurable_const_mul ε)) (measurableSet_singleton true)
  have heq : (fun u : ℝ ↦ if traj.branch (ε * u) then fp u else fm u) = A.piecewise fp fm := by
    ext u; simp [A, Set.piecewise]
  refine ⟨?_, max Cp Cm, fun u hu ↦ ?_⟩
  · rw [heq]
    exact AEStronglyMeasurable.piecewise hA.nullMeasurableSet
      ((hfp.aestronglyMeasurable measurableSet_Icc).mono_measure Measure.restrict_le_self)
      ((hfm.aestronglyMeasurable measurableSet_Icc).mono_measure Measure.restrict_le_self)
  · dsimp only
    split_ifs
    · exact (hCp u hu).trans (le_max_left _ _)
    · exact (hCm u hu).trans (le_max_right _ _)

theorem integrableOn_rescaled_vel {S : SlowFastFilippovSystem E F} {ε ρ_t : ℝ}
    {x : ℝ → E} {y : ℝ → F} (traj : NonSlidingFullTraj S ε (ε * ρ_t) x y) :
    IntegrableOn (fun u : ℝ ↦
      if traj.branch (ε * u) then S.fPlus (x (ε * u)) (y (ε * u)) ε
      else S.fMinus (x (ε * u)) (y (ε * u)) ε) (Icc 0 ρ_t) := by
  obtain ⟨hmeas, Cv, hCv⟩ := exists_bound_and_meas_rescaled_vel traj
  exact Integrable.of_bound hmeas Cv
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu; exact hCv u hu)

theorem rescaledX_sub_eq_integral {S : SlowFastFilippovSystem E F} {ε ρ_t : ℝ}
    {x : ℝ → E} {y : ℝ → F} (traj : NonSlidingFullTraj S ε (ε * ρ_t) x y)
    {a b : ℝ} (ha : a ∈ Icc 0 ρ_t) (hb : b ∈ Icc 0 ρ_t) (hab : a ≤ b) :
    rescaledX S ε x b - rescaledX S ε x a =
      ∫ u in a..b,
        if traj.branch (ε * u) then S.fPlus (x (ε * u)) (y (ε * u)) ε
        else S.fMinus (x (ε * u)) (y (ε * u)) ε := by
  have hint_full := integrableOn_branch_slow_full traj
  have ha_mem : ε * a ∈ Icc 0 (ε * ρ_t) :=
    ⟨mul_nonneg traj.eps_pos.le ha.1, mul_le_mul_of_nonneg_left ha.2 traj.eps_pos.le⟩
  have hb_mem : ε * b ∈ Icc 0 (ε * ρ_t) :=
    ⟨mul_nonneg traj.eps_pos.le hb.1, mul_le_mul_of_nonneg_left hb.2 traj.eps_pos.le⟩
  have hia : IntervalIntegrable (fun s : ℝ ↦
      if traj.branch s then S.fPlus (x s) (y s) ε else S.fMinus (x s) (y s) ε)
      volume 0 (ε * a) :=
    (hint_full.mono_set (by
      rw [uIcc_of_le ha_mem.1]
      exact Icc_subset_Icc le_rfl ha_mem.2)).intervalIntegrable
  have hiab : IntervalIntegrable (fun s : ℝ ↦
      if traj.branch s then S.fPlus (x s) (y s) ε else S.fMinus (x s) (y s) ε)
      volume (ε * a) (ε * b) :=
    (hint_full.mono_set (by
      rw [uIcc_of_le (mul_le_mul_of_nonneg_left hab traj.eps_pos.le)]
      exact Icc_subset_Icc ha_mem.1 hb_mem.2)).intervalIntegrable
  have hsub : x (ε * b) - x (ε * a) =
      ∫ s in (ε * a)..(ε * b),
        if traj.branch s then S.fPlus (x s) (y s) ε else S.fMinus (x s) (y s) ε := by
    rw [traj.x_eq (ε * b) hb_mem, traj.x_eq (ε * a) ha_mem, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_add_adjacent_intervals hia hiab, add_sub_cancel_left]
  rw [rescaledX_sub_rescaledX S, hsub]
  symm
  exact intervalIntegral.integral_comp_mul_left (fun s : ℝ ↦
    if traj.branch s then S.fPlus (x s) (y s) ε else S.fMinus (x s) (y s) ε) traj.eps_pos.ne'

/-! ### 3. Duhamel Integral-by-Parts Identity & Uniform Moving-Frame Bounds -/

private lemma hasDerivAt_exp_sub_mul_apply (A : F →L[ℝ] F) (τ : ℝ) (w : F) (u : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((τ - s) • A) w)
      ((-A) (NormedSpace.exp ((τ - u) • A) w)) u := by
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp ((τ - u) • A))
      (τ - u) := hasDerivAt_exp_smul_const' A (τ - u)
  have hsub : HasDerivAt (fun s : ℝ ↦ τ - s) (-1 : ℝ) u := (hasDerivAt_id u).const_sub τ
  have hcomp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((τ - s) • A))
      ((-1 : ℝ) • (A * NormedSpace.exp ((τ - u) • A))) u := hexp.scomp u hsub
  have happ := hcomp.clm_apply (hasDerivAt_const u w)
  simpa [mul_apply_eq_comp] using happ

private lemma neg_gy₀_integral_exp_sub_eq (L : LinearizedSlowFast E F) (v τ : ℝ) (w : F) :
    (-L.gy₀) (∫ u in v..τ, NormedSpace.exp ((τ - u) • L.gy₀) w) =
      w - NormedSpace.exp ((τ - v) • L.gy₀) w := by
  have hcont : Continuous (fun u : ℝ ↦ NormedSpace.exp ((τ - u) • L.gy₀) w) :=
    continuous_iff_continuousAt.2 fun u ↦ (hasDerivAt_exp_sub_mul_apply L.gy₀ τ w u).continuousAt
  have hint : IntervalIntegrable (fun u : ℝ ↦ NormedSpace.exp ((τ - u) • L.gy₀) w) volume v τ :=
    hcont.intervalIntegrable v τ
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm (-L.gy₀) hint]
  have hint' : IntervalIntegrable (fun u : ℝ ↦ (-L.gy₀) (NormedSpace.exp ((τ - u) • L.gy₀) w))
      volume v τ := ((-L.gy₀).continuous.comp hcont).intervalIntegrable v τ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ ↦ hasDerivAt_exp_sub_mul_apply L.gy₀ τ w u) hint'
  simpa using hftc

omit [FiniteDimensional ℝ F] in
private lemma commute_gy₀_exp (A : F →L[ℝ] F) (τ : ℝ) (y : F) :
    A (NormedSpace.exp (τ • A) y) = NormedSpace.exp (τ • A) (A y) := by
  have hc : Commute A (NormedSpace.exp (τ • A)) :=
    ((Commute.refl A).smul_right τ).exp_right
  have heq := congrArg (fun T : F →L[ℝ] F ↦ T y) hc.eq
  simpa [mul_apply_eq_comp] using heq

private lemma duhamel_yOld_eq {S : SlowFastFilippovSystem E F} {ε ρ_t : ℝ}
    {x : ℝ → E} {y : ℝ → F} (traj : NonSlidingFullTraj S ε (ε * ρ_t) x y)
    {τ : ℝ} (hτ : τ ∈ Icc 0 ρ_t) :
    let L := S.toLinearized
    let Eg : ℝ → F := fun u ↦ ε⁻¹ • (S.g (x (ε * u)) (y (ε * u)) ε -
      (L.gx₀ (x (ε * u) - S.x₀) + L.gy₀ (y (ε * u) - S.yc S.x₀) + ε • S.gε₀))
    rescaledYOld S ε y τ = NormedSpace.exp (τ • L.gy₀) (rescaledYOld S ε y 0) +
      (∫ u in (0 : ℝ)..τ, NormedSpace.exp ((τ - u) • L.gy₀) (L.gx₀ (rescaledX S ε x u))) +
      (∫ u in (0 : ℝ)..τ, NormedSpace.exp ((τ - u) • L.gy₀) (Eg u)) := by
  intro L Eg
  let Xtilde := rescaledX S ε x
  let YtildeOld := rescaledYOld S ε y
  let ExpNeg : ℝ → F →L[ℝ] F := fun u ↦ NormedSpace.exp ((-u) • L.gy₀)
  have hg_cont : ContinuousOn (fun u : ℝ ↦ S.g (x (ε * u)) (y (ε * u)) ε) (Icc 0 ρ_t) :=
    continuousOn_g_rescaled traj
  have hX_cont := continuousOn_rescaledX S traj.eps_pos traj.x_cont
  have hY_cont := continuousOn_rescaledYOld S traj.eps_pos traj.y_cont
  have hmul_maps : MapsTo (fun u : ℝ ↦ ε * u) (Icc 0 ρ_t) (Icc 0 (ε * ρ_t)) := fun u hu ↦
    ⟨mul_nonneg traj.eps_pos.le hu.1, mul_le_mul_of_nonneg_left hu.2 traj.eps_pos.le⟩
  have hEg_cont : ContinuousOn Eg (Icc 0 ρ_t) := by
    refine (hg_cont.sub (((L.gx₀.continuous.comp_continuousOn
      ((traj.x_cont.comp (continuous_const_mul ε).continuousOn hmul_maps).sub
        continuousOn_const)).add (L.gy₀.continuous.comp_continuousOn
      ((traj.y_cont.comp (continuous_const_mul ε).continuousOn hmul_maps).sub
        continuousOn_const))).add continuousOn_const)).const_smul ε⁻¹
  have hExpNeg_cont : Continuous ExpNeg := continuous_iff_continuousAt.2 fun u ↦
    ((hasDerivAt_exp_smul_const L.gy₀ (-u)).scomp u
      ((hasDerivAt_id u).neg : HasDerivAt (fun s : ℝ ↦ -s) (-1 : ℝ) u)).continuousAt
  have hterm1_cont : ContinuousOn (fun u : ℝ ↦ ExpNeg u (L.gx₀ (Xtilde u))) (Icc 0 ρ_t) :=
    hExpNeg_cont.continuousOn.clm_apply (L.gx₀.continuous.comp_continuousOn hX_cont)
  have hterm2_cont : ContinuousOn (fun u : ℝ ↦ ExpNeg u (Eg u)) (Icc 0 ρ_t) :=
    hExpNeg_cont.continuousOn.clm_apply hEg_cont
  have hsub_uIcc : uIcc 0 τ ⊆ Icc 0 ρ_t := by
    rw [uIcc_of_le hτ.1]; exact Icc_subset_Icc le_rfl hτ.2
  have hint1 : IntervalIntegrable (fun u : ℝ ↦ ExpNeg u (L.gx₀ (Xtilde u))) volume 0 τ :=
    (hterm1_cont.mono (Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable_of_Icc hτ.1
  have hint2 : IntervalIntegrable (fun u : ℝ ↦ ExpNeg u (Eg u)) volume 0 τ :=
    (hterm2_cont.mono (Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable_of_Icc hτ.1
  have hpsi_cont : ContinuousOn (fun u : ℝ ↦ ExpNeg u (YtildeOld u)) (uIcc 0 τ) :=
    (hExpNeg_cont.continuousOn.clm_apply hY_cont).mono hsub_uIcc
  have hpsi_deriv : ∀ u ∈ Ioo 0 τ,
      HasDerivWithinAt (fun s : ℝ ↦ ExpNeg s (YtildeOld s))
        (ExpNeg u (L.gx₀ (Xtilde u)) + ExpNeg u (Eg u)) (Ioi u) u := by
    intro u hu
    have hu_lt : u < ρ_t := lt_of_lt_of_le hu.2 hτ.2
    have hsu_mem : ε * u ∈ Ioo 0 (ε * ρ_t) :=
      ⟨mul_pos traj.eps_pos hu.1, mul_lt_mul_of_pos_left hu_lt traj.eps_pos⟩
    have hy_at : HasDerivAt y (ε⁻¹ • S.g (x (ε * u)) (y (ε * u)) ε) (ε * u) :=
      (traj.y_deriv (ε * u) (Ioo_subset_Icc_self hsu_mem)).hasDerivAt
        (Icc_mem_nhds hsu_mem.1 hsu_mem.2)
    have hy_comp : HasDerivAt (fun s : ℝ ↦ y (ε * s))
        (S.g (x (ε * u)) (y (ε * u)) ε) u := by
      have hc : HasDerivAt (fun s : ℝ ↦ y (ε * s)) (ε • (ε⁻¹ • S.g (x (ε * u)) (y (ε * u)) ε))
          u := hy_at.scomp u (((hasDerivAt_id u).const_mul ε).congr_deriv (mul_one ε))
      exact hc.congr_deriv (by rw [smul_smul, mul_inv_cancel₀ traj.eps_pos.ne', one_smul])
    have hY_at : HasDerivAt YtildeOld (ε⁻¹ • S.g (x (ε * u)) (y (ε * u)) ε) u := by
      have h1 := ((hy_comp.sub_const (S.yc S.x₀)).sub_const (ε • S.shiftY)).const_smul ε⁻¹
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp [YtildeOld])
    have hExp_at : HasDerivAt ExpNeg (-(ExpNeg u * L.gy₀)) u := by
      have hc : HasDerivAt ExpNeg ((-1 : ℝ) • (NormedSpace.exp ((-u) • L.gy₀) * L.gy₀)) u :=
        (hasDerivAt_exp_smul_const L.gy₀ (-u)).scomp u
          ((hasDerivAt_id u).neg : HasDerivAt (fun s : ℝ ↦ -s) (-1 : ℝ) u)
      exact hc.congr_deriv (by simp [ExpNeg])
    have hprod := hExp_at.clm_apply hY_at
    have hrhs : ε⁻¹ • S.g (x (ε * u)) (y (ε * u)) ε =
        L.gx₀ (Xtilde u) + L.gy₀ (YtildeOld u) + Eg u := by
      have hlin : ε⁻¹ • (L.gx₀ (x (ε * u) - S.x₀) + L.gy₀ (y (ε * u) - S.yc S.x₀) +
          ε • S.gε₀) = L.gx₀ (Xtilde u) + L.gy₀ (YtildeOld u) := by
        rw [rescaledX_smul_shift S traj.eps_pos.ne', rescaledYOld_smul_shift S traj.eps_pos.ne']
        simp only [map_smul, map_add, smul_add, smul_smul, inv_mul_cancel₀ traj.eps_pos.ne',
          one_smul]
        have hel := S.shift_eliminates_g
        calc L.gx₀ (Xtilde u) + L.gx₀ S.shiftX + (L.gy₀ (YtildeOld u) + L.gy₀ S.shiftY) +
              S.gε₀
            = (L.gx₀ (Xtilde u) + L.gy₀ (YtildeOld u)) +
                (L.gx₀ S.shiftX + L.gy₀ S.shiftY + S.gε₀) := by abel
          _ = L.gx₀ (Xtilde u) + L.gy₀ (YtildeOld u) := by rw [hel, add_zero]
      dsimp [Eg]
      rw [smul_sub, hlin]
      abel
    have hval : (-(ExpNeg u * L.gy₀)) (YtildeOld u) +
        ExpNeg u (ε⁻¹ • S.g (x (ε * u)) (y (ε * u)) ε) =
        ExpNeg u (L.gx₀ (Xtilde u)) + ExpNeg u (Eg u) := by
      rw [hrhs, neg_apply, mul_apply_eq_comp, map_add, map_add]
      abel
    rw [hval] at hprod
    exact hprod.hasDerivWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right hpsi_cont
    (by rw [min_eq_left hτ.1, max_eq_right hτ.1]; exact hpsi_deriv) (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have happly := congrArg (NormedSpace.exp (τ • L.gy₀) : F →L[ℝ] F) hftc
  rw [map_add, ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint1,
    ← ContinuousLinearMap.intervalIntegral_comp_comm _ hint2, map_sub] at happly
  have hleft : NormedSpace.exp (τ • L.gy₀) (ExpNeg τ (YtildeOld τ)) -
      NormedSpace.exp (τ • L.gy₀) (ExpNeg 0 (YtildeOld 0)) =
      YtildeOld τ - NormedSpace.exp (τ • L.gy₀) (YtildeOld 0) := by
    simp only [ExpNeg, ← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, neg_zero,
      zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
  have hr1 : ∫ u in (0 : ℝ)..τ, NormedSpace.exp (τ • L.gy₀) (ExpNeg u (L.gx₀ (Xtilde u))) =
      ∫ u in (0 : ℝ)..τ, NormedSpace.exp ((τ - u) • L.gy₀) (L.gx₀ (Xtilde u)) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [ExpNeg, ← ContinuousLinearMap.exp_add_smul_apply, sub_eq_add_neg]
  have hr2 : ∫ u in (0 : ℝ)..τ, NormedSpace.exp (τ • L.gy₀) (ExpNeg u (Eg u)) =
      ∫ u in (0 : ℝ)..τ, NormedSpace.exp ((τ - u) • L.gy₀) (Eg u) := by
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    simp only [ExpNeg, ← ContinuousLinearMap.exp_add_smul_apply, sub_eq_add_neg]
  rw [hleft, hr1, hr2] at happly
  exact (eq_add_of_sub_eq' happly.symm).trans (by abel)

/-- Exact moving-frame Duhamel representation (`Section 3`) along any `NonSlidingFullTraj` on
`τ ∈ [0, ρ_t]`:
`Ỹ(τ) = e^{τ g_y^0} Ỹ(0) - ∫₀^τ e^{(τ - v) g_y^0} g_x^0 X̃'(v) dv - g_y^0 ∫ E_g`. -/
theorem duhamel_movingFast_eq {S : SlowFastFilippovSystem E F} {ε ρ_t : ℝ}
    {x : ℝ → E} {y : ℝ → F} (traj : NonSlidingFullTraj S ε (ε * ρ_t) x y)
    {τ : ℝ} (hτ : τ ∈ Icc 0 ρ_t) :
    let L := S.toLinearized
    let vx : ℝ → E := fun v ↦
      if traj.branch (ε * v) then S.fPlus (x (ε * v)) (y (ε * v)) ε
      else S.fMinus (x (ε * v)) (y (ε * v)) ε
    let Eg : ℝ → F := fun u ↦ ε⁻¹ • (S.g (x (ε * u)) (y (ε * u)) ε -
      (L.gx₀ (x (ε * u) - S.x₀) + L.gy₀ (y (ε * u) - S.yc S.x₀) + ε • S.gε₀))
    rescaledY S ε x y τ =
      NormedSpace.exp (τ • L.gy₀) (rescaledY S ε x y 0) -
        (∫ v in (0 : ℝ)..τ, NormedSpace.exp ((τ - v) • L.gy₀) (L.gx₀ (vx v))) -
        L.gy₀ (∫ u in (0 : ℝ)..τ, NormedSpace.exp ((τ - u) • L.gy₀) (Eg u)) := by
  intro L vx Eg
  let Xtilde := rescaledX S ε x
  let YtildeOld := rescaledYOld S ε y
  have hyOld := duhamel_yOld_eq traj hτ
  dsimp only at hyOld
  have hρt : 0 ≤ ρ_t := hτ.1.trans hτ.2
  obtain ⟨hvel_meas, Cv, hCv⟩ := exists_bound_and_meas_rescaled_vel traj
  have hvel_int_full : IntegrableOn vx (Icc 0 ρ_t) := integrableOn_rescaled_vel traj
  have hvel_int_0τ : IntegrableOn vx (Icc 0 τ) :=
    hvel_int_full.mono_set (Icc_subset_Icc le_rfl hτ.2)
  have hvel_meas_0τ : AEStronglyMeasurable vx (volume.restrict (Ioc 0 τ)) :=
    hvel_meas.mono_measure
      (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl hτ.2)) le_rfl)
  have hExp_cont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((τ - s) • L.gy₀)) :=
    continuous_iff_continuousAt.2 fun s ↦
      ((hasDerivAt_exp_smul_const' L.gy₀ (τ - s)).scomp s
        ((hasDerivAt_id s).const_sub τ)).continuousAt
  have hX_split : ∀ u ∈ Icc 0 τ, Xtilde u = Xtilde 0 + ∫ v in (0 : ℝ)..u, vx v := fun u hu ↦ by
    have heq := rescaledX_sub_eq_integral traj ⟨le_rfl, hρt⟩ ⟨hu.1, hu.2.trans hτ.2⟩ hu.1
    rw [← heq]; abel
  have hint_const : IntervalIntegrable
      (fun u : ℝ ↦ NormedSpace.exp ((τ - u) • L.gy₀) (L.gx₀ (Xtilde 0))) volume 0 τ :=
    (hExp_cont.clm_apply continuous_const).intervalIntegrable 0 τ
  have hI_cont : ContinuousOn (fun u : ℝ ↦ ∫ v in (0 : ℝ)..u, vx v) (Icc 0 τ) := by
    have h1 : ContinuousOn (fun u : ℝ ↦ Xtilde u - Xtilde 0) (Icc 0 τ) :=
      ((continuousOn_rescaledX S traj.eps_pos traj.x_cont).mono
        (Icc_subset_Icc le_rfl hτ.2)).sub continuousOn_const
    exact h1.congr fun u hu ↦ by dsimp only; rw [hX_split u hu, add_sub_cancel_left]
  have hint_var : IntervalIntegrable
      (fun u : ℝ ↦ NormedSpace.exp ((τ - u) • L.gy₀) (L.gx₀ (∫ v in (0 : ℝ)..u, vx v)))
      volume 0 τ :=
    (hExp_cont.continuousOn.clm_apply
      (L.gx₀.continuous.comp_continuousOn hI_cont)).intervalIntegrable_of_Icc hτ.1
  have hint_X : IntervalIntegrable
      (fun u : ℝ ↦ NormedSpace.exp ((τ - u) • L.gy₀) (L.gx₀ (Xtilde u))) volume 0 τ :=
    (hExp_cont.continuousOn.clm_apply (L.gx₀.continuous.comp_continuousOn
      ((continuousOn_rescaledX S traj.eps_pos traj.x_cont).mono
        (Icc_subset_Icc le_rfl hτ.2)))).intervalIntegrable_of_Icc hτ.1
  have hsplit_int :
      (∫ u in (0 : ℝ)..τ, NormedSpace.exp ((τ - u) • L.gy₀) (L.gx₀ (Xtilde u))) =
        (∫ u in (0 : ℝ)..τ, NormedSpace.exp ((τ - u) • L.gy₀) (L.gx₀ (Xtilde 0))) +
        (∫ u in (0 : ℝ)..τ,
          NormedSpace.exp ((τ - u) • L.gy₀) (L.gx₀ (∫ v in (0 : ℝ)..u, vx v))) := by
    have hcongr : ∫ u in (0 : ℝ)..τ, NormedSpace.exp ((τ - u) • L.gy₀) (L.gx₀ (Xtilde u)) =
        ∫ u in (0 : ℝ)..τ,
          (NormedSpace.exp ((τ - u) • L.gy₀) (L.gx₀ (Xtilde 0)) +
            NormedSpace.exp ((τ - u) • L.gy₀) (L.gx₀ (∫ v in (0 : ℝ)..u, vx v))) := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hτ.1] at hu
      rw [hX_split u hu, map_add, map_add]
    rw [hcongr, intervalIntegral.integral_add hint_const hint_var]
  have hconst_eval : (-L.gy₀)
      (∫ u in (0 : ℝ)..τ, NormedSpace.exp ((τ - u) • L.gy₀) (L.gx₀ (Xtilde 0))) =
      L.gx₀ (Xtilde 0) - NormedSpace.exp (τ • L.gy₀) (L.gx₀ (Xtilde 0)) := by
    simpa using neg_gy₀_integral_exp_sub_eq L 0 τ (L.gx₀ (Xtilde 0))
  let μ : Measure ℝ := volume.restrict (Ioc 0 τ)
  have : IsFiniteMeasure μ := ⟨by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  let G : ℝ → ℝ → F := fun u v ↦
    if v ≤ u then NormedSpace.exp ((τ - u) • L.gy₀) (L.gx₀ (vx v)) else 0
  obtain ⟨Ke, hKe⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hExp_cont.norm.continuousOn : ContinuousOn (fun s ↦ ‖NormedSpace.exp ((τ - s) • L.gy₀)‖)
      (Icc 0 τ))
  have hG_int : Integrable (Function.uncurry G) (μ.prod μ) := by
    let p_exp : ℝ × ℝ → F →L[ℝ] F := fun p ↦ NormedSpace.exp ((τ - p.1) • L.gy₀)
    let p_vec : ℝ × ℝ → F := fun p ↦ L.gx₀ (vx p.2)
    have hm1 : AEStronglyMeasurable p_exp (μ.prod μ) :=
      (hExp_cont.comp continuous_fst).aestronglyMeasurable
    have hm2 : AEStronglyMeasurable p_vec (μ.prod μ) :=
      (L.gx₀.continuous.comp_aestronglyMeasurable hvel_meas_0τ).comp_snd
    have hm_prod : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ p_exp p (p_vec p)) (μ.prod μ) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hm1.prodMk hm2)
    let S_tri : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ p.1}
    have hS_tri : MeasurableSet S_tri := (isClosed_le continuous_snd continuous_fst).measurableSet
    have hm_G : AEStronglyMeasurable (Function.uncurry G) (μ.prod μ) := by
      have heq : Function.uncurry G =
          S_tri.piecewise (fun p : ℝ × ℝ ↦ p_exp p (p_vec p)) 0 := by
        ext ⟨u, v⟩; simp [Function.uncurry, G, S_tri, Set.piecewise, p_exp, p_vec]
      rw [heq]
      exact AEStronglyMeasurable.piecewise hS_tri.nullMeasurableSet hm_prod.restrict
        aestronglyMeasurable_const
    refine Integrable.of_bound hm_G (max Ke 0 * (‖L.gx₀‖ * max Cv 0)) ?_
    have hprod_eq : μ.prod μ = (volume.prod volume).restrict (Ioc 0 τ ×ˢ Ioc 0 τ) := by
      dsimp [μ]; rw [Measure.prod_restrict]
    rw [hprod_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with ⟨u, v⟩ huv
    dsimp only [Function.uncurry, G]
    split_ifs
    · have hu_mem : u ∈ Icc 0 τ := Ioc_subset_Icc_self huv.1
      have hv_mem : v ∈ Icc 0 ρ_t := Icc_subset_Icc le_rfl hτ.2 (Ioc_subset_Icc_self huv.2)
      have he1 : ‖NormedSpace.exp ((τ - u) • L.gy₀)‖ ≤ max Ke 0 :=
        (le_abs_self _).trans ((hKe u hu_mem).trans (le_max_left _ _))
      have he2 : ‖L.gx₀ (vx v)‖ ≤ ‖L.gx₀‖ * max Cv 0 :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left ((hCv v hv_mem).trans (le_max_left _ _)) (norm_nonneg _))
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul he1 he2 (norm_nonneg _) (le_max_right _ _))
    · simp only [norm_zero]
      exact mul_nonneg (le_max_right _ _) (mul_nonneg (norm_nonneg _) (le_max_right _ _))
  have hswap := MeasureTheory.integral_integral_swap hG_int
  have hlhs_eq : ∫ u, (∫ v, G u v ∂μ) ∂μ =
      ∫ u in (0 : ℝ)..τ, NormedSpace.exp ((τ - u) • L.gy₀) (L.gx₀ (∫ v in (0 : ℝ)..u, vx v)) := by
    rw [intervalIntegral.integral_of_le hτ.1]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hind : ∫ v, G u v ∂μ =
        ∫ v in Ioc 0 τ, (Iic u).indicator
          (fun w ↦ NormedSpace.exp ((τ - u) • L.gy₀) (L.gx₀ (vx w))) v := by
      refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
      simp [G, Set.indicator, Set.mem_Iic]
    rw [hind, setIntegral_indicator measurableSet_Iic,
      show Ioc 0 τ ∩ Iic u = Ioc 0 u from by
        ext w; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
        exact ⟨fun hw ↦ ⟨hw.1.1, hw.2⟩, fun hw ↦ ⟨⟨hw.1, hw.2.trans hu.2⟩, hw.2⟩⟩,
      ← intervalIntegral.integral_of_le hu.1.le]
    have hvu_sub : uIcc 0 u ⊆ Icc 0 τ := by
      rw [uIcc_of_le hu.1.le]; exact Icc_subset_Icc le_rfl hu.2
    have hvu : IntervalIntegrable (fun w ↦ L.gx₀ (vx w)) volume 0 u :=
      (L.gx₀.integrableOn_comp (hvel_int_0τ.mono_set hvu_sub)).intervalIntegrable
    have hcomp1 := ContinuousLinearMap.intervalIntegral_comp_comm
      (NormedSpace.exp ((τ - u) • L.gy₀)) hvu
    have hcomp2 := ContinuousLinearMap.intervalIntegral_comp_comm L.gx₀
      ((hvel_int_0τ.mono_set hvu_sub).intervalIntegrable)
    rw [← hcomp2]
    exact hcomp1
  have hrhs_int : Integrable (fun v ↦ ∫ u, G u v ∂μ) μ := hG_int.integral_prod_right
  have hrhs_eval : (-L.gy₀) (∫ v, (∫ u, G u v ∂μ) ∂μ) =
      L.gx₀ (Xtilde τ - Xtilde 0) -
        ∫ v in (0 : ℝ)..τ, NormedSpace.exp ((τ - v) • L.gy₀) (L.gx₀ (vx v)) := by
    rw [← ContinuousLinearMap.integral_comp_comm (-L.gy₀) hrhs_int]
    have hcongr : ∫ v, (-L.gy₀) (∫ u, G u v ∂μ) ∂μ =
        ∫ v in Ioc 0 τ, (L.gx₀ (vx v) - NormedSpace.exp ((τ - v) • L.gy₀) (L.gx₀ (vx v))) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
      have hind : ∫ u, G u v ∂μ =
          ∫ u in Ioc 0 τ, (Ici v).indicator
            (fun w ↦ NormedSpace.exp ((τ - w) • L.gy₀) (L.gx₀ (vx v))) u := by
        refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
        simp [G, Set.indicator, Set.mem_Ici]
      rw [hind, setIntegral_indicator measurableSet_Ici,
        show Ioc 0 τ ∩ Ici v = Icc v τ from by
          ext w; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
          exact ⟨fun hw ↦ ⟨hw.2, hw.1.2⟩, fun hw ↦ ⟨⟨lt_of_lt_of_le hv.1 hw.1, hw.2⟩, hw.1⟩⟩,
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hv.2]
      exact neg_gy₀_integral_exp_sub_eq L v τ (L.gx₀ (vx v))
    rw [hcongr, ← intervalIntegral.integral_of_le hτ.1]
    have hi_f : IntervalIntegrable (fun v ↦ L.gx₀ (vx v)) volume 0 τ :=
      (L.gx₀.integrableOn_comp (hvel_int_0τ.mono_set (by rw [uIcc_of_le hτ.1]))).intervalIntegrable
    have hi_exp : IntervalIntegrable
        (fun v ↦ NormedSpace.exp ((τ - v) • L.gy₀) (L.gx₀ (vx v))) volume 0 τ := by
      have hm : AEStronglyMeasurable (fun v ↦ NormedSpace.exp ((τ - v) • L.gy₀) (L.gx₀ (vx v)))
          (volume.restrict (Icc 0 τ)) := by
        have hm_e : AEStronglyMeasurable (fun v ↦ NormedSpace.exp ((τ - v) • L.gy₀))
            (volume.restrict (Icc 0 τ)) := hExp_cont.aestronglyMeasurable
        have hm_v : AEStronglyMeasurable (fun v ↦ L.gx₀ (vx v)) (volume.restrict (Icc 0 τ)) :=
          L.gx₀.continuous.comp_aestronglyMeasurable
            (hvel_meas.mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl hτ.2) le_rfl))
        exact isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hm_e.prodMk hm_v)
      have hint_on : IntegrableOn (fun v ↦ NormedSpace.exp ((τ - v) • L.gy₀) (L.gx₀ (vx v)))
          (Icc 0 τ) := by
        refine Integrable.of_bound hm (max Ke 0 * (‖L.gx₀‖ * max Cv 0)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
        have he1 : ‖NormedSpace.exp ((τ - v) • L.gy₀)‖ ≤ max Ke 0 :=
          (le_abs_self _).trans ((hKe v hv).trans (le_max_left _ _))
        have hv_mem : v ∈ Icc 0 ρ_t := Icc_subset_Icc le_rfl hτ.2 hv
        have he2 : ‖L.gx₀ (vx v)‖ ≤ ‖L.gx₀‖ * max Cv 0 :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left ((hCv v hv_mem).trans (le_max_left _ _)) (norm_nonneg _))
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul he1 he2 (norm_nonneg _) (le_max_right _ _))
      exact (hint_on.mono_set (by rw [uIcc_of_le hτ.1])).intervalIntegrable
    rw [intervalIntegral.integral_sub hi_f hi_exp,
      ContinuousLinearMap.intervalIntegral_comp_comm L.gx₀
        ((hvel_int_0τ.mono_set (by rw [uIcc_of_le hτ.1])).intervalIntegrable),
      ← rescaledX_sub_eq_integral traj ⟨le_rfl, hρt⟩ hτ hτ.1]
  have hvar_eval : (-L.gy₀)
      (∫ u in (0 : ℝ)..τ, NormedSpace.exp ((τ - u) • L.gy₀) (L.gx₀ (∫ v in (0 : ℝ)..u, vx v))) =
      L.gx₀ (Xtilde τ - Xtilde 0) -
        ∫ v in (0 : ℝ)..τ, NormedSpace.exp ((τ - v) • L.gy₀) (L.gx₀ (vx v)) := by
    rw [← hlhs_eq, hswap, hrhs_eval]
  have happly_all := congrArg (-L.gy₀) hyOld
  rw [map_add, map_add, hsplit_int, map_add, hconst_eval, hvar_eval] at happly_all
  have hcomm0 : (-L.gy₀) (NormedSpace.exp (τ • L.gy₀) (YtildeOld 0)) =
      NormedSpace.exp (τ • L.gy₀) (-L.gy₀ (YtildeOld 0)) := by
    simp [commute_gy₀_exp]
  have hresY_tau : rescaledY S ε x y τ = (-L.gy₀) (YtildeOld τ) - L.gx₀ (Xtilde τ) := by
    rw [rescaledY_apply, LinearizedSlowFast.toMovingFast_apply, neg_apply]
  have hresY_0 : rescaledY S ε x y 0 = -L.gy₀ (YtildeOld 0) - L.gx₀ (Xtilde 0) := by
    rw [rescaledY_apply, LinearizedSlowFast.toMovingFast_apply]
  rw [hresY_tau, happly_all, hcomm0, map_sub]
  have hexp_sub : NormedSpace.exp (τ • L.gy₀) (-L.gy₀ (YtildeOld 0)) -
      NormedSpace.exp (τ • L.gy₀) (L.gx₀ (Xtilde 0)) =
      NormedSpace.exp (τ • L.gy₀) (rescaledY S ε x y 0) := by
    rw [hresY_0, map_sub]
  rw [neg_apply]
  have heq : NormedSpace.exp (τ • L.gy₀) (-L.gy₀ (YtildeOld 0)) +
      ((L.gx₀ (Xtilde 0) - NormedSpace.exp (τ • L.gy₀) (L.gx₀ (Xtilde 0))) +
        ((L.gx₀ (Xtilde τ) - L.gx₀ (Xtilde 0)) -
          ∫ v in (0 : ℝ)..τ, NormedSpace.exp ((τ - v) • L.gy₀) (L.gx₀ (vx v)))) +
      -(L.gy₀ (∫ u in (0 : ℝ)..τ, NormedSpace.exp ((τ - u) • L.gy₀) (Eg u))) -
      L.gx₀ (Xtilde τ) =
      (NormedSpace.exp (τ • L.gy₀) (-L.gy₀ (YtildeOld 0)) -
        NormedSpace.exp (τ • L.gy₀) (L.gx₀ (Xtilde 0))) -
        (∫ v in (0 : ℝ)..τ, NormedSpace.exp ((τ - v) • L.gy₀) (L.gx₀ (vx v))) -
        L.gy₀ (∫ u in (0 : ℝ)..τ, NormedSpace.exp ((τ - u) • L.gy₀) (Eg u)) := by abel
  rw [heq, hexp_sub]

private lemma intervalIntegral_exp_neg_mul_sub_le {α τ : ℝ} (hα : 0 < α) (_hτ : 0 ≤ τ) :
    ∫ u in (0 : ℝ)..τ, Real.exp (-α * (τ - u)) ≤ α⁻¹ := by
  rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ Real.exp (-α * s)) τ,
    sub_self, sub_zero]
  have hderiv : ∀ s : ℝ, HasDerivAt (fun t : ℝ ↦ -α⁻¹ * Real.exp (-α * t)) (Real.exp (-α * s)) s :=
    fun s ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ -α * t) (-α) s := by
        simpa using (hasDerivAt_id s).const_mul (-α)
      have h2 := h1.exp.const_mul (-α⁻¹)
      have hval : -α⁻¹ * (Real.exp (-α * s) * -α) = Real.exp (-α * s) := by
        field_simp [hα.ne']
      rwa [hval] at h2
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-α * s)) volume 0 τ :=
    (Real.continuous_exp.comp (continuous_const_mul (-α))).intervalIntegrable 0 τ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hint]
  simp only [mul_zero, Real.exp_zero, mul_one, sub_neg_eq_add]
  have hpos : 0 < α⁻¹ * Real.exp (-α * τ) := mul_pos (inv_pos.2 hα) (Real.exp_pos _)
  linarith

/-- Uniform (`ρ_t`-independent) norm bound on the moving fast coordinate `rescaledY` from
exponential stability of `g_y^0`, slow velocity bound `V_f`, and fast remainder bound `≤ 1`. -/
theorem duhamel_movingFast_norm_le {S : SlowFastFilippovSystem E F} {ε ρ_t : ℝ}
    {x : ℝ → E} {y : ℝ → F} (traj : NonSlidingFullTraj S ε (ε * ρ_t) x y)
    {K α V_f τ : ℝ} (hK : 0 < K) (hα : 0 < α) (hVf : 0 ≤ V_f)
    (hdecay : ∀ s : ℝ, 0 ≤ s → ‖NormedSpace.exp (s • S.toLinearized.gy₀)‖ ≤ K * Real.exp (-α * s))
    (hτ : τ ∈ Icc 0 ρ_t)
    (hv : ∀ u ∈ Icc 0 τ,
      ‖if traj.branch (ε * u) then S.fPlus (x (ε * u)) (y (ε * u)) ε
       else S.fMinus (x (ε * u)) (y (ε * u)) ε‖ ≤ V_f)
    (hg : ∀ u ∈ Icc 0 τ,
      ‖ε⁻¹ • (S.g (x (ε * u)) (y (ε * u)) ε -
        (S.toLinearized.gx₀ (x (ε * u) - S.x₀) + S.toLinearized.gy₀ (y (ε * u) - S.yc S.x₀) +
          ε • S.gε₀))‖ ≤ 1) :
    ‖rescaledY S ε x y τ‖ ≤
      K * ‖rescaledY S ε x y 0‖ +
        (K * ‖S.toLinearized.gx₀‖ * V_f + ‖S.toLinearized.gy₀‖ * K) * α⁻¹ := by
  let L := S.toLinearized
  let vx : ℝ → E := fun v ↦
    if traj.branch (ε * v) then S.fPlus (x (ε * v)) (y (ε * v)) ε
    else S.fMinus (x (ε * v)) (y (ε * v)) ε
  let Eg : ℝ → F := fun u ↦ ε⁻¹ • (S.g (x (ε * u)) (y (ε * u)) ε -
    (L.gx₀ (x (ε * u) - S.x₀) + L.gy₀ (y (ε * u) - S.yc S.x₀) + ε • S.gε₀))
  have hdu := duhamel_movingFast_eq traj hτ
  dsimp only at hdu
  change rescaledY S ε x y τ = NormedSpace.exp (τ • L.gy₀) (rescaledY S ε x y 0) -
    (∫ v in (0 : ℝ)..τ, NormedSpace.exp ((τ - v) • L.gy₀) (L.gx₀ (vx v))) -
    L.gy₀ (∫ u in (0 : ℝ)..τ, NormedSpace.exp ((τ - u) • L.gy₀) (Eg u)) at hdu
  have h1 : ‖NormedSpace.exp (τ • L.gy₀) (rescaledY S ε x y 0)‖ ≤
      K * ‖rescaledY S ε x y 0‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (L.norm_exp_smul_le_of_decay hK hα hdecay hτ.1) (norm_nonneg _))
  have hexp_int : IntervalIntegrable (fun u : ℝ ↦ Real.exp (-α * (τ - u))) volume 0 τ :=
    (Real.continuous_exp.comp
      (continuous_const_mul (-α) |>.comp (continuous_const.sub continuous_id))).intervalIntegrable
      0 τ
  have hexp_le : ∫ u in (0 : ℝ)..τ, Real.exp (-α * (τ - u)) ≤ α⁻¹ :=
    intervalIntegral_exp_neg_mul_sub_le hα hτ.1
  have hExp_cont : Continuous (fun s : ℝ ↦ NormedSpace.exp ((τ - s) • L.gy₀)) :=
    continuous_iff_continuousAt.2 fun s ↦
      ((hasDerivAt_exp_smul_const' L.gy₀ (τ - s)).scomp s
        ((hasDerivAt_id s).const_sub τ)).continuousAt
  have hint_vx_norm : IntervalIntegrable
      (fun v : ℝ ↦ ‖NormedSpace.exp ((τ - v) • L.gy₀) (L.gx₀ (vx v))‖) volume 0 τ := by
    obtain ⟨hvel_meas, Cv, hCv⟩ := exists_bound_and_meas_rescaled_vel traj
    obtain ⟨Ke, hKe⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hExp_cont.norm.continuousOn : ContinuousOn (fun s ↦ ‖NormedSpace.exp ((τ - s) • L.gy₀)‖)
        (Icc 0 τ))
    have hρt : 0 ≤ ρ_t := hτ.1.trans hτ.2
    have hm : AEStronglyMeasurable
        (fun v : ℝ ↦ ‖NormedSpace.exp ((τ - v) • L.gy₀) (L.gx₀ (vx v))‖)
        (volume.restrict (Icc 0 τ)) := by
      have hm_e : AEStronglyMeasurable (fun v ↦ NormedSpace.exp ((τ - v) • L.gy₀))
          (volume.restrict (Icc 0 τ)) := hExp_cont.aestronglyMeasurable
      have hm_v : AEStronglyMeasurable (fun v ↦ L.gx₀ (vx v)) (volume.restrict (Icc 0 τ)) :=
        L.gx₀.continuous.comp_aestronglyMeasurable
          (hvel_meas.mono_measure (Measure.restrict_mono (Icc_subset_Icc le_rfl hτ.2) le_rfl))
      exact (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hm_e.prodMk hm_v)).norm
    have hint_on : IntegrableOn
        (fun v : ℝ ↦ ‖NormedSpace.exp ((τ - v) • L.gy₀) (L.gx₀ (vx v))‖) (Icc 0 τ) := by
      refine Integrable.of_bound hm (max Ke 0 * (‖L.gx₀‖ * max Cv 0)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have he1 : ‖NormedSpace.exp ((τ - v) • L.gy₀)‖ ≤ max Ke 0 :=
        (le_abs_self _).trans ((hKe v hv).trans (le_max_left _ _))
      have hv_mem : v ∈ Icc 0 ρ_t := Icc_subset_Icc le_rfl hτ.2 hv
      have he2 : ‖L.gx₀ (vx v)‖ ≤ ‖L.gx₀‖ * max Cv 0 :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left ((hCv v hv_mem).trans (le_max_left _ _)) (norm_nonneg _))
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul he1 he2 (norm_nonneg _) (le_max_right _ _))
    exact (hint_on.mono_set (by rw [uIcc_of_le hτ.1])).intervalIntegrable
  have h2 : ‖∫ v in (0 : ℝ)..τ, NormedSpace.exp ((τ - v) • L.gy₀) (L.gx₀ (vx v))‖ ≤
      K * ‖L.gx₀‖ * V_f * α⁻¹ := by
    refine (intervalIntegral.norm_integral_le_integral_norm hτ.1).trans ?_
    have hmono := intervalIntegral.integral_mono_on hτ.1 hint_vx_norm
      (hexp_int.const_mul (K * ‖L.gx₀‖ * V_f)) fun v hv_mem ↦ ?_
    · rw [intervalIntegral.integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))
    · have hd := hdecay (τ - v) (sub_nonneg.2 hv_mem.2)
      have hv1 : ‖L.gx₀ (vx v)‖ ≤ ‖L.gx₀‖ * V_f :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (hv v hv_mem) (norm_nonneg _))
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hd hv1 (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hEg_cont : ContinuousOn Eg (Icc 0 ρ_t) := by
    have hmul_maps : MapsTo (fun u : ℝ ↦ ε * u) (Icc 0 ρ_t) (Icc 0 (ε * ρ_t)) := fun u hu ↦
      ⟨mul_nonneg traj.eps_pos.le hu.1, mul_le_mul_of_nonneg_left hu.2 traj.eps_pos.le⟩
    exact ((continuousOn_g_rescaled traj).sub (((L.gx₀.continuous.comp_continuousOn
      ((traj.x_cont.comp (continuous_const_mul ε).continuousOn hmul_maps).sub
        continuousOn_const)).add (L.gy₀.continuous.comp_continuousOn
      ((traj.y_cont.comp (continuous_const_mul ε).continuousOn hmul_maps).sub
        continuousOn_const))).add continuousOn_const)).const_smul ε⁻¹
  have hint_eg_norm : IntervalIntegrable
      (fun u : ℝ ↦ ‖NormedSpace.exp ((τ - u) • L.gy₀) (Eg u)‖) volume 0 τ :=
    ((hExp_cont.continuousOn.clm_apply hEg_cont).norm.mono
      (Icc_subset_Icc le_rfl hτ.2)).intervalIntegrable_of_Icc hτ.1
  have h3 : ‖L.gy₀ (∫ u in (0 : ℝ)..τ, NormedSpace.exp ((τ - u) • L.gy₀) (Eg u))‖ ≤
      ‖L.gy₀‖ * K * α⁻¹ := by
    refine ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))).trans_eq (mul_assoc _ _ _).symm
    refine (intervalIntegral.norm_integral_le_integral_norm hτ.1).trans ?_
    have hmono := intervalIntegral.integral_mono_on hτ.1 hint_eg_norm (hexp_int.const_mul K)
      fun u hu_mem ↦ ?_
    · rw [intervalIntegral.integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left hexp_le hK.le)
    · have hd := hdecay (τ - u) (sub_nonneg.2 hu_mem.2)
      have heu : ‖Eg u‖ ≤ 1 := hg u hu_mem
      exact ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hd heu (norm_nonneg _) (by positivity))).trans_eq (by ring)
  rw [hdu]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)
    |>.trans_eq (by ring)

/-! ### 4. Uniform Bound on the Rescaled Switching Functional `rescaledH` -/

theorem rescaledH_abs_le {S : SlowFastFilippovSystem E F} {ε ρ_t : ℝ}
    {x : ℝ → E} {y : ℝ → F} (traj : NonSlidingFullTraj S ε (ε * ρ_t) x y)
    {B_Y τ : ℝ} (hBY : 0 ≤ B_Y) (hτ : τ ∈ Icc 0 ρ_t)
    (hY_bd : ∀ u ∈ Icc 0 τ, ‖rescaledY S ε x y u‖ ≤ B_Y)
    (hh_err : ∀ u ∈ Icc 0 τ,
      |ε⁻¹ * S.h (x (ε * u)) (y (ε * u)) ε - rescaledH S ε x y u| ≤ 1 / 2)
    (hfp_neg : ∀ u ∈ Icc 0 τ, S.toLinearized.hrdx₀ (S.fPlus (x (ε * u)) (y (ε * u)) ε) ≤ 0)
    (hfm_pos : ∀ u ∈ Icc 0 τ, 0 ≤ S.toLinearized.hrdx₀ (S.fMinus (x (ε * u)) (y (ε * u)) ε)) :
    |rescaledH S ε x y τ| ≤
      max |rescaledH S ε x y 0| 1 + 2 * ‖S.toLinearized.hy₀.comp S.toLinearized.gyInv‖ * B_Y := by
  let L := S.toLinearized
  let H := rescaledH S ε x y
  let B : ℝ := max |H 0| 1 + 2 * ‖L.hy₀.comp L.gyInv‖ * B_Y
  have h2_nn : 0 ≤ 2 * ‖L.hy₀.comp L.gyInv‖ * B_Y := by positivity
  by_cases hle1 : |H τ| ≤ 1
  · exact hle1.trans ((le_max_right |H 0| 1).trans (le_add_of_nonneg_right h2_nn))
  push Not at hle1
  rcases eq_or_lt_of_le hτ.1 with rfl | hτ_pos
  · exact (le_max_left |H 0| 1).trans (le_add_of_nonneg_right h2_nn)
  let S₀ : Set ℝ := {0} ∪ {u ∈ Icc 0 τ | |H u| ≤ 1}
  have hS₀_ne : S₀.Nonempty := ⟨0, Or.inl rfl⟩
  have hS₀_bdd : BddAbove S₀ := ⟨τ, fun u hu ↦ by
    rcases hu with rfl | ⟨hu_mem, _⟩
    · exact hτ.1
    · exact hu_mem.2⟩
  set τ₀ : ℝ := sSup S₀
  have hτ₀_ge : 0 ≤ τ₀ := le_csSup hS₀_bdd (Or.inl rfl)
  have hτ₀_le : τ₀ ≤ τ := csSup_le hS₀_ne fun u hu ↦ by
    rcases hu with rfl | ⟨hu_mem, _⟩
    · exact hτ.1
    · exact hu_mem.2
  have hH_cont : ContinuousOn H (Icc 0 τ) :=
    (continuousOn_rescaledH S traj.eps_pos traj.x_cont traj.y_cont).mono
      (Icc_subset_Icc le_rfl hτ.2)
  have hτ₀_lt_and_bd : τ₀ < τ ∧ |H τ₀| ≤ max |H 0| 1 := by
    rcases eq_or_lt_of_le hτ₀_ge with h0 | hτ₀_pos
    · rw [← h0]; exact ⟨hτ_pos, le_max_left _ _⟩
    · have hex : ∀ n : ℕ, ∃ u ∈ Icc 0 τ,
          τ₀ - τ₀ / ((n : ℝ) + 2) < u ∧ u ≤ τ₀ ∧ |H u| ≤ 1 := by
        intro n
        have hlt : τ₀ - τ₀ / ((n : ℝ) + 2) < τ₀ := by
          have : 0 < τ₀ / ((n : ℝ) + 2) := div_pos hτ₀_pos (by positivity)
          linarith
        obtain ⟨u, huS, hu_gt⟩ := exists_lt_of_lt_csSup hS₀_ne hlt
        have hu_le : u ≤ τ₀ := le_csSup hS₀_bdd huS
        have hu_pos : 0 < u := by
          have h1 : τ₀ / ((n : ℝ) + 2) ≤ τ₀ / 2 :=
            div_le_div_of_nonneg_left hτ₀_pos.le (by norm_num) (by linarith)
          linarith
        rcases huS with rfl | ⟨hu_mem, hu_bd⟩
        · exact False.elim (lt_irrefl 0 hu_pos)
        · exact ⟨u, hu_mem, hu_gt, hu_le, hu_bd⟩
      choose u hu_mem hu_gt hu_le hu_bd using hex
      have hu_lim : Tendsto u atTop (𝓝 τ₀) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le (by
            simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
              ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)))
          tendsto_const_nhds (fun n ↦ (hu_gt n).le) hu_le
      have hu_within : Tendsto u atTop (𝓝[Icc 0 τ] τ₀) :=
        tendsto_nhdsWithin_iff.2 ⟨hu_lim, Eventually.of_forall hu_mem⟩
      have hH_lim : Tendsto (fun n ↦ |H (u n)|) atTop (𝓝 |H τ₀|) :=
        ((hH_cont τ₀ ⟨hτ₀_ge, hτ₀_le⟩).abs).tendsto.comp hu_within
      have hHτ₀_1 : |H τ₀| ≤ 1 := le_of_tendsto hH_lim (Eventually.of_forall hu_bd)
      have hne : τ₀ ≠ τ := fun heq ↦ by rw [heq] at hHτ₀_1; linarith
      exact ⟨lt_of_le_of_ne hτ₀_le hne, hHτ₀_1.trans (le_max_right _ _)⟩
  obtain ⟨hτ₀_lt, hHτ₀_le⟩ := hτ₀_lt_and_bd
  have hgt1 : ∀ u ∈ Ioc τ₀ τ, 1 < |H u| := fun u hu ↦ by
    by_contra hle; push Not at hle
    have hu_mem : u ∈ Icc 0 τ := ⟨hτ₀_ge.trans hu.1.le, hu.2⟩
    exact not_le_of_gt hu.1 (le_csSup hS₀_bdd (Or.inr ⟨hu_mem, hle⟩))
  let vx : ℝ → E := fun v ↦
    if traj.branch (ε * v) then S.fPlus (x (ε * v)) (y (ε * v)) ε
    else S.fMinus (x (ε * v)) (y (ε * v)) ε
  have hX_sub : rescaledX S ε x τ - rescaledX S ε x τ₀ = ∫ u in τ₀..τ, vx u :=
    rescaledX_sub_eq_integral traj ⟨hτ₀_ge, hτ₀_le.trans hτ.2⟩ hτ hτ₀_lt.le
  have hvel_int := integrableOn_rescaled_vel traj
  have hIoc_sub : Ioc τ₀ τ ⊆ Icc 0 ρ_t :=
    Ioc_subset_Icc_self.trans (Icc_subset_Icc hτ₀_ge hτ.2)
  have hvel_int_seg : IntegrableOn vx (Ioc τ₀ τ) := hvel_int.mono_set hIoc_sub
  have hdiff_H : H τ - H τ₀ =
      L.hrdx₀ (rescaledX S ε x τ - rescaledX S ε x τ₀) -
        L.hy₀ (L.gyInv (rescaledY S ε x y τ - rescaledY S ε x y τ₀)) := by
    simp only [H, rescaledH_apply, LinearizedSlowFast.switchFun_apply, map_sub]
    ring
  have hY_term : |L.hy₀ (L.gyInv (rescaledY S ε x y τ - rescaledY S ε x y τ₀))| ≤
      2 * ‖L.hy₀.comp L.gyInv‖ * B_Y := by
    rw [← Real.norm_eq_abs]
    have hny : ‖rescaledY S ε x y τ - rescaledY S ε x y τ₀‖ ≤ 2 * B_Y :=
      (norm_sub_le _ _).trans (by
        linarith [hY_bd τ ⟨hτ.1, le_rfl⟩, hY_bd τ₀ ⟨hτ₀_ge, hτ₀_le⟩])
    exact ((ContinuousLinearMap.le_opNorm (L.hy₀.comp L.gyInv) _).trans
      (mul_le_mul_of_nonneg_left hny (norm_nonneg _))).trans_eq (by ring)
  rcases lt_or_gt_of_ne (fun heq : H τ = 0 ↦ by rw [heq, abs_zero] at hle1; linarith) with
      hH_neg | hH_pos
  · have hH_lt : ∀ u ∈ Ioc τ₀ τ, H u < -1 := by
      intro u hu
      rcases lt_or_ge (H u) 0 with hneg | hnn
      · rcases abs_cases (H u) with ⟨_, h0⟩ | ⟨habs, _⟩
        · linarith
        · have := hgt1 u hu; linarith
      · have hzero : (0 : ℝ) ∈ Icc (H τ) (H u) := ⟨(by linarith : H τ ≤ 0), hnn⟩
        have hIcc : Icc u τ ⊆ Icc 0 τ := Icc_subset_Icc (hτ₀_ge.trans hu.1.le) le_rfl
        obtain ⟨w, hw_mem, hw0⟩ := intermediate_value_Icc' hu.2 (hH_cont.mono hIcc) hzero
        have hwS : w ∈ S₀ := Or.inr ⟨hIcc hw_mem, by rw [hw0, abs_zero]; norm_num⟩
        exact False.elim (not_le_of_gt (lt_of_lt_of_le hu.1 hw_mem.1) (le_csSup hS₀_bdd hwS))
    have hbr : ∀ u ∈ Ioc τ₀ τ, traj.branch (ε * u) = false := by
      intro u hu
      have hu0 : u ∈ Icc 0 τ := ⟨hτ₀_ge.trans hu.1.le, hu.2⟩
      have huρ : ε * u ∈ Icc 0 (ε * ρ_t) :=
        ⟨mul_nonneg traj.eps_pos.le hu0.1, mul_le_mul_of_nonneg_left (hu0.2.trans hτ.2)
          traj.eps_pos.le⟩
      have herr := (abs_le.1 (hh_err u hu0)).2
      have hdiv_neg : ε⁻¹ * S.h (x (ε * u)) (y (ε * u)) ε < 0 := by linarith [hH_lt u hu]
      have hh_neg : S.h (x (ε * u)) (y (ε * u)) ε < 0 := by
        have := mul_lt_mul_of_pos_left hdiv_neg traj.eps_pos
        simpa [← mul_assoc, mul_inv_cancel₀ traj.eps_pos.ne'] using this
      exact traj.branch_neg (ε * u) huρ hh_neg
    have hhr_nn : 0 ≤ L.hrdx₀ (rescaledX S ε x τ - rescaledX S ε x τ₀) := by
      rw [hX_sub, intervalIntegral.integral_of_le hτ₀_lt.le,
        ← ContinuousLinearMap.integral_comp_comm L.hrdx₀ hvel_int_seg]
      refine setIntegral_nonneg measurableSet_Ioc fun u hu ↦ ?_
      dsimp only [vx]
      simp only [hbr u hu, Bool.false_eq_true, ↓reduceIte]
      exact hfm_pos u ⟨hτ₀_ge.trans hu.1.le, hu.2⟩
    have htau_neg : H τ < 0 := by linarith
    rw [abs_of_neg htau_neg]
    have := (abs_le.1 hHτ₀_le).1
    have := (abs_le.1 hY_term).2
    linarith
  · have hH_gt : ∀ u ∈ Ioc τ₀ τ, 1 < H u := by
      intro u hu
      rcases lt_or_gt_of_ne (fun h0 : H u = 0 ↦ by
          have := hgt1 u hu; rw [h0, abs_zero] at this; linarith) with hneg | hpos
      · have hzero : (0 : ℝ) ∈ Icc (H u) (H τ) := ⟨hneg.le, by linarith⟩
        have hIcc : Icc u τ ⊆ Icc 0 τ := Icc_subset_Icc (hτ₀_ge.trans hu.1.le) le_rfl
        obtain ⟨w, hw_mem, hw0⟩ := intermediate_value_Icc hu.2 (hH_cont.mono hIcc) hzero
        have hwS : w ∈ S₀ := Or.inr ⟨hIcc hw_mem, by rw [hw0, abs_zero]; norm_num⟩
        exact False.elim (not_le_of_gt (lt_of_lt_of_le hu.1 hw_mem.1) (le_csSup hS₀_bdd hwS))
      · have hgt := hgt1 u hu; rwa [abs_of_pos hpos] at hgt
    have hbr : ∀ u ∈ Ioc τ₀ τ, traj.branch (ε * u) = true := by
      intro u hu
      have hu0 : u ∈ Icc 0 τ := ⟨hτ₀_ge.trans hu.1.le, hu.2⟩
      have huρ : ε * u ∈ Icc 0 (ε * ρ_t) :=
        ⟨mul_nonneg traj.eps_pos.le hu0.1, mul_le_mul_of_nonneg_left (hu0.2.trans hτ.2)
          traj.eps_pos.le⟩
      have herr := (abs_le.1 (hh_err u hu0)).1
      have hdiv_pos : 0 < ε⁻¹ * S.h (x (ε * u)) (y (ε * u)) ε := by linarith [hH_gt u hu]
      have hh_pos : 0 < S.h (x (ε * u)) (y (ε * u)) ε := by
        have := mul_lt_mul_of_pos_left hdiv_pos traj.eps_pos
        simpa [← mul_assoc, mul_inv_cancel₀ traj.eps_pos.ne'] using this
      exact traj.branch_pos (ε * u) huρ hh_pos
    have hhr_np : L.hrdx₀ (rescaledX S ε x τ - rescaledX S ε x τ₀) ≤ 0 := by
      rw [hX_sub, intervalIntegral.integral_of_le hτ₀_lt.le,
        ← ContinuousLinearMap.integral_comp_comm L.hrdx₀ hvel_int_seg]
      refine setIntegral_nonpos measurableSet_Ioc fun u hu ↦ ?_
      dsimp only [vx]
      simp only [hbr u hu, ↓reduceIte]
      exact hfp_neg u ⟨hτ₀_ge.trans hu.1.le, hu.2⟩
    have htau_pos : 0 < H τ := by linarith
    rw [abs_of_pos htau_pos]
    have := (abs_le.1 hHτ₀_le).2
    have := (abs_le.1 hY_term).1
    linarith

end General

end Papers.arxiv_2508_03942

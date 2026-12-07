module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anil Alan, Bart De Schutter, "Uniform
   Feasibility For Smoothed Backup Control Barrier Functions", arXiv:2511.13499,
   https://arxiv.org/abs/2511.13499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13499.CompactSoftMin
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Linear Class-$\mathcal{K}$ Gain Counterexample and Repaired Witness

Counterexample and positive repaired witnesses for Section III.B Eq. (40)
(`ECC2025.tex`, lines 612–632) and Remark 4 of Anil Alan and Bart De
Schutter, "Uniform Feasibility For Smoothed Backup Control Barrier Functions"
(`arXiv:2511.13499v2`), proved in Lean with standard axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Counterexample to the literal Eq. (40) linear gain (`counterexample_gammaStar_literal`)**:
   on `EuclideanSpace ℝ (Fin 1)` with `N = 4` distinct `C¹` constraints
   $h_i(x) = 1 - x_0^2 + i \psi(x_0^2)$ (using a $C^1$ cubic step $\psi$ vanishing for
   $x_0^2 \le 21/50$ and equal to $200$ for $x_0^2 \ge 23/50$) and `C¹` vector field
   $F(x) = (-x_0 ((10 x_0^2 - 4)^2 - 1/2)) e_0$, all compact-case hypotheses hold (`IsCompact`,
   `Nonempty`, `SatisfiesMFCQ`, `IsStrictlySafe`, `StrictLieBoundaryOnZeroSet`, tube partition
   bounds with $\varepsilon = 1/2$, $M = 10^8$, $r = 1/2$, $d = 200$, and
   $\theta = \frac{20}{7} \log 4 > \theta^*$), yet at $x_* = \sqrt{2/5}\, e_0 \in
   \tilde{\mathcal{S}}_\theta \setminus T_\varepsilon$ we have $\tilde{h}_\theta(x_*) = 1/4 <
   \varepsilon$, $L_{\max} \in [2/5, 1/2]$, $\gamma^* = L_{\max}/\varepsilon \le 1$, and
   $L_F \tilde{h}_\theta(x_*) = -2/5 < -1/4 \le -\gamma^* \tilde{h}_\theta(x_*)$, while the
   repaired gain $\gamma^*_{\mathrm{rep}} = L_{\max} / (\varepsilon - \frac{\log 4}{\theta})$
   certifies the linear CBF inequality everywhere on $\tilde{\mathcal{S}}_\theta$.
2. **Concrete repaired and single-constraint witnesses**:
   `witness_linearCBF_compact_fin1` verifies the full repaired linear CBF certificate and safety
   filter feasibility for the `N = 4` system with strictly positive `softMinNegRateBound`, and
   `witness_linearCBF_positive_negRate_fin1` exhibits a single-constraint (`N = 1`) system with
   `0 < softMinNegRateBound` where `gammaStarLiteral` coincides with `gammaStarRepaired` and
   suffices via `linearCBF_ineq_of_one`.

## Main declarations

* `Papers.arxiv_2511_13499.counterexample_gammaStar_literal`
* `Papers.arxiv_2511_13499.witness_linearCBF_compact_fin1`
* `Papers.arxiv_2511_13499.witness_linearCBF_positive_negRate_fin1`

## Source correspondence

* Source file: `ECC2025.tex`, Section III.B (Eq. (40)
  and Remark 4, lines 612–632, `arXiv:2511.13499v2`).

## Formalization Notes

1. **Eq. (40) literal gain threshold (`counterexample_gammaStar_literal`)**: outside the boundary
   tube $T_\varepsilon$, membership in $\tilde{\mathcal{S}}_\theta \setminus T_\varepsilon$ only
   ensures $\hat{h}(x) > \varepsilon$ and therefore $\tilde{h}_\theta(x) > \varepsilon -
   \frac{\log N}{\theta}$. When $N \ge 2$ and $L_{\max} > 0$, interior points with
   $\varepsilon - \frac{\log N}{\theta} < \tilde{h}_\theta(x) < \varepsilon$ can violate
   $L_F \tilde{h}_\theta(x) \ge -(L_{\max}/\varepsilon)\tilde{h}_\theta(x)$ even for
   $\theta > \theta^*$.
2. **Sharp repair (`gammaStarRepaired`)**: replacing the denominator $\varepsilon$ by
   $\varepsilon - \frac{\log N}{\theta}$ yields `gammaStarRepaired`, which certifies the linear CBF
   inequality on all of $\tilde{\mathcal{S}}_\theta$ (`linearCBF_ineq_of_partitionBounds`,
   `witness_linearCBF_compact_fin1`) and reduces to the literal Eq. (40) bound when $N = 1$
   (`linearCBF_ineq_of_one`, `witness_linearCBF_positive_negRate_fin1`).
-/

public section

namespace Papers.arxiv_2511_13499

open Filter InnerProductSpace Metric Set Topology

/-! ## 1. Smooth Cubic Step and Auxiliary Barrier Functions -/

section Helpers

private noncomputable def ceStep (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if t ≤ 1 then 3 * t ^ 2 - 2 * t ^ 3 else 1

private noncomputable def ceStepDeriv (t : ℝ) : ℝ :=
  6 * max (0 : ℝ) (t * (1 - t))

private lemma ceStep_nonneg (t : ℝ) : 0 ≤ ceStep t := by
  unfold ceStep
  split_ifs with h0 h1
  · exact le_rfl
  · have hfac : 0 ≤ 3 - 2 * t := by linarith
    calc
      (0 : ℝ) ≤ t ^ 2 * (3 - 2 * t) := mul_nonneg (sq_nonneg t) hfac
      _ = 3 * t ^ 2 - 2 * t ^ 3 := by ring
  · exact zero_le_one

private lemma ceStep_of_nonpos {t : ℝ} (ht : t ≤ 0) : ceStep t = 0 := by
  simp [ceStep, ht]

private lemma ceStep_of_one_le {t : ℝ} (ht : 1 ≤ t) : ceStep t = 1 := by
  unfold ceStep
  split_ifs with h0 h1
  · linarith
  · have ht1 : t = 1 := le_antisymm h1 ht
    rw [ht1]; norm_num
  · rfl

private lemma ceStepDeriv_nonneg (t : ℝ) : 0 ≤ ceStepDeriv t := by
  dsimp [ceStepDeriv]
  positivity

private lemma ceStepDeriv_of_nonpos {t : ℝ} (ht : t ≤ 0) : ceStepDeriv t = 0 := by
  dsimp [ceStepDeriv]
  have hle : t * (1 - t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ht (by linarith)
  simp [max_eq_left hle]

private lemma ceStepDeriv_of_one_le {t : ℝ} (ht : 1 ≤ t) : ceStepDeriv t = 0 := by
  dsimp [ceStepDeriv]
  have hle : t * (1 - t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  simp [max_eq_left hle]

private lemma ceStep_hasDerivAt (t : ℝ) : HasDerivAt ceStep (ceStepDeriv t) t := by
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have h_ev : ceStep =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht_neg] with v hv
      exact ceStep_of_nonpos hv.le
    rw [ceStepDeriv_of_nonpos ht_neg.le]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h_ev
  · rw [ceStepDeriv_of_nonpos le_rfl, hasDerivAt_iff_tendsto_slope]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (g := fun v : ℝ ↦ 3 * ‖v‖)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos))
        self_mem_nhdsWithin] with v hv
      rcases hv with ⟨hv_ball, hv_ne⟩
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at hv_ball
      rw [slope_def_field, ceStep_of_nonpos le_rfl, sub_zero, sub_zero, Real.norm_eq_abs]
      by_cases hv0 : v ≤ 0
      · rw [ceStep_of_nonpos hv0, zero_div, abs_zero]
        exact mul_nonneg (by norm_num) (abs_nonneg v)
      · have hv_pos : 0 < v := lt_of_not_ge hv0
        have hv_le : v ≤ 1 := hv_ball.2.le
        have hstep_v : ceStep v = 3 * v ^ 2 - 2 * v ^ 3 := by
          simp [ceStep, not_le.mpr hv_pos, hv_le]
        rw [hstep_v, show (3 * v ^ 2 - 2 * v ^ 3) / v = v * (3 - 2 * v) by
          field_simp [hv_ne]]
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 3 - 2 * v), mul_comm]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg v)
    · have htend : Tendsto (fun v : ℝ ↦ 3 * ‖v‖) (𝓝 0) (𝓝 (3 * ‖(0 : ℝ)‖)) :=
        (continuous_const.mul continuous_norm).continuousAt.tendsto
      simpa using htend.mono_left nhdsWithin_le_nhds
  · rcases lt_trichotomy t 1 with ht_lt1 | rfl | ht_gt1
    · have h_ev : ceStep =ᶠ[𝓝 t] fun v : ℝ ↦ 3 * v ^ 2 - 2 * v ^ 3 := by
        filter_upwards [Ioo_mem_nhds ht_pos ht_lt1] with v hv
        simp [ceStep, not_le.mpr hv.1, hv.2.le]
      have hpoly : HasDerivAt (fun v : ℝ ↦ 3 * v ^ 2 - 2 * v ^ 3) (ceStepDeriv t) t := by
        have hd1 := ((hasDerivAt_id t).pow 2).const_mul 3
        have hd2 := ((hasDerivAt_id t).pow 3).const_mul 2
        refine (hd1.sub hd2).congr_deriv ?_
        have hnn : 0 ≤ t * (1 - t) := mul_nonneg ht_pos.le (by linarith)
        dsimp [ceStepDeriv]
        rw [max_eq_right hnn]
        ring
      exact hpoly.congr_of_eventuallyEq h_ev
    · rw [ceStepDeriv_of_one_le le_rfl, hasDerivAt_iff_tendsto_slope]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine squeeze_zero' (g := fun v : ℝ ↦ 3 * ‖v - 1‖)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
      · filter_upwards [inter_mem
          (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (1 : ℝ) one_pos))
          self_mem_nhdsWithin] with v hv
        rcases hv with ⟨hv_ball, hv_ne⟩
        rw [mem_ball_iff_norm, Real.norm_eq_abs, abs_lt] at hv_ball
        rw [slope_def_field, ceStep_of_one_le le_rfl, Real.norm_eq_abs]
        by_cases hv1 : 1 ≤ v
        · rw [ceStep_of_one_le hv1, sub_self, zero_div, abs_zero]
          exact mul_nonneg (by norm_num) (abs_nonneg (v - 1))
        · have hv_lt1 : v < 1 := lt_of_not_ge hv1
          have hv_pos : 0 < v := by linarith
          have hstep_v : ceStep v = 3 * v ^ 2 - 2 * v ^ 3 := by
            simp [ceStep, not_le.mpr hv_pos, hv_lt1.le]
          have hne : v - 1 ≠ 0 := sub_ne_zero.mpr hv_ne
          rw [hstep_v, show (3 * v ^ 2 - 2 * v ^ 3 - 1) / (v - 1) =
              -(v - 1) * (2 * v + 1) by
            field_simp [hne]; ring]
          rw [abs_mul, abs_neg, abs_of_nonneg (by linarith : 0 ≤ 2 * v + 1), mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg (v - 1))
      · have htend : Tendsto (fun v : ℝ ↦ 3 * ‖v - 1‖) (𝓝 1) (𝓝 (3 * ‖(1 : ℝ) - 1‖)) :=
          (continuous_const.mul (continuous_id.sub continuous_const).norm).continuousAt.tendsto
        simpa using htend.mono_left nhdsWithin_le_nhds
    · have h_ev : ceStep =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht_gt1] with v hv
        exact ceStep_of_one_le hv.le
      rw [ceStepDeriv_of_one_le ht_gt1.le]
      exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq h_ev

private lemma ceStep_contDiff : ContDiff ℝ 1 ceStep := by
  refine contDiff_one_iff_deriv.mpr ⟨fun t ↦ (ceStep_hasDerivAt t).differentiableAt, ?_⟩
  have hderiv : deriv ceStep = ceStepDeriv := funext fun t ↦ (ceStep_hasDerivAt t).deriv
  rw [hderiv, show ceStepDeriv = fun t ↦ 6 * max (0 : ℝ) (t * (1 - t)) from rfl]
  fun_prop

private noncomputable def cePsi (u : ℝ) : ℝ :=
  200 * ceStep (25 * (u - 21 / 50))

private noncomputable def cePsiDeriv (u : ℝ) : ℝ :=
  5000 * ceStepDeriv (25 * (u - 21 / 50))

private lemma cePsi_hasDerivAt (u : ℝ) : HasDerivAt cePsi (cePsiDeriv u) u := by
  have hinner : HasDerivAt (fun s : ℝ ↦ 25 * (s - 21 / 50)) 25 u := by
    simpa using ((hasDerivAt_id u).sub_const (21 / 50 : ℝ)).const_mul (25 : ℝ)
  have hcomp := (ceStep_hasDerivAt (25 * (u - 21 / 50))).comp u hinner
  refine (hcomp.const_mul (200 : ℝ)).congr_deriv ?_
  dsimp [cePsiDeriv]
  ring

private lemma cePsi_contDiff : ContDiff ℝ 1 cePsi := by
  rw [show cePsi = fun u ↦ 200 * ceStep (25 * (u - 21 / 50)) from rfl]
  exact contDiff_const.mul
    (ceStep_contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

private lemma cePsi_nonneg (u : ℝ) : 0 ≤ cePsi u :=
  mul_nonneg (by norm_num) (ceStep_nonneg _)

private lemma cePsi_eq_zero {u : ℝ} (hu : u ≤ 21 / 50) : cePsi u = 0 := by
  dsimp [cePsi]
  rw [ceStep_of_nonpos (by linarith), mul_zero]

private lemma cePsi_eq_200 {u : ℝ} (hu : 23 / 50 ≤ u) : cePsi u = 200 := by
  dsimp [cePsi]
  rw [ceStep_of_one_le (by linarith), mul_one]

private lemma cePsiDeriv_nonneg (u : ℝ) : 0 ≤ cePsiDeriv u :=
  mul_nonneg (by norm_num) (ceStepDeriv_nonneg _)

private lemma cePsiDeriv_eq_zero_of_le {u : ℝ} (hu : u ≤ 21 / 50) : cePsiDeriv u = 0 := by
  dsimp [cePsiDeriv]
  rw [ceStepDeriv_of_nonpos (by linarith), mul_zero]

private lemma cePsiDeriv_eq_zero_of_ge {u : ℝ} (hu : 23 / 50 ≤ u) : cePsiDeriv u = 0 := by
  dsimp [cePsiDeriv]
  rw [ceStepDeriv_of_one_le (by linarith), mul_zero]

private noncomputable def ceE0 : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single (0 : Fin 1) (1 : ℝ)

private noncomputable def ceP0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)

private noncomputable def ceH (i : Fin 4) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 - x 0 ^ 2 + (i : ℝ) * cePsi (x 0 ^ 2)

private noncomputable def ceF (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  (-x 0 * ((10 * x 0 ^ 2 - 4) ^ 2 - 1 / 2)) • ceE0

private lemma ceH_contDiff (i : Fin 4) : ContDiff ℝ 1 (ceH i) := by
  have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := ceP0.contDiff
  have hsq : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 ^ 2) := hp0.pow 2
  exact (contDiff_const.sub hsq).add (contDiff_const.mul (cePsi_contDiff.comp hsq))

private lemma ceF_contDiff : ContDiff ℝ 1 ceF := by
  have hp0 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) := ceP0.contDiff
  have hcoeff : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦
      -x 0 * ((10 * x 0 ^ 2 - 4) ^ 2 - 1 / 2)) :=
    hp0.neg.mul
      ((((contDiff_const.mul (hp0.pow 2)).sub contDiff_const).pow 2).sub contDiff_const)
  exact hcoeff.smul contDiff_const

private lemma ceH_ne : ∀ i j : Fin 4, i ≠ j → ceH i ≠ ceH j := by
  intro i j hij heq
  let x1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 : ℝ)]
  have hx1 : ceH i x1 = ceH j x1 := congrFun heq x1
  have hx10 : x1 0 = 1 := rfl
  have hpsi : cePsi (x1 0 ^ 2) = 200 := cePsi_eq_200 (by rw [hx10]; norm_num)
  dsimp [ceH] at hx1
  rw [hpsi] at hx1
  have hcast : (i : ℝ) = (j : ℝ) := by linarith
  exact hij (Fin.ext (Nat.cast_injective hcast))

private lemma ceH_hasFDerivAt (i : Fin 4) (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (ceH i)
      ((2 * x 0 * ((i : ℝ) * cePsiDeriv (x 0 ^ 2) - 1)) • ceP0) x := by
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 ^ 2)
      ((2 * x 0) • ceP0) x := by
    have hd := (ceP0.hasFDerivAt (x := x)).pow 2
    refine hd.congr_fderiv ?_
    ext w
    simp [ceP0]
  have hpsi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ cePsi (y 0 ^ 2))
      ((cePsiDeriv (x 0 ^ 2) * (2 * x 0)) • ceP0) x := by
    have hd := (cePsi_hasDerivAt (x 0 ^ 2)).comp_hasFDerivAt x hsq
    refine hd.congr_fderiv ?_
    ext w
    simp only [smul_apply, smul_eq_mul]
    ring
  have hall := ((hasFDerivAt_const (1 : ℝ) x).sub hsq).add (hpsi.const_mul (i : ℝ))
  refine hall.congr_fderiv ?_
  ext w
  simp only [add_apply, sub_apply, zero_apply, smul_apply, smul_eq_mul]
  ring

private lemma ceH_lieDeriv (i : Fin 4) (x : EuclideanSpace ℝ (Fin 1)) :
    lieDeriv (ceH i) (ceF x) x =
      2 * x 0 ^ 2 * (1 - (i : ℝ) * cePsiDeriv (x 0 ^ 2)) *
        ((10 * x 0 ^ 2 - 4) ^ 2 - 1 / 2) := by
  rw [lieDeriv_eq_fderiv, (ceH_hasFDerivAt i x).fderiv]
  have hFx : ceP0 (ceF x) = -x 0 * ((10 * x 0 ^ 2 - 4) ^ 2 - 1 / 2) := by
    change ((-x 0 * ((10 * x 0 ^ 2 - 4) ^ 2 - 1 / 2)) • ceE0).ofLp 0 = _
    simp [ceE0]
  simp only [smul_apply, smul_eq_mul, hFx]
  ring

private lemma ceH_pointwiseMin (x : EuclideanSpace ℝ (Fin 1)) :
    pointwiseMin ceH x = 1 - x 0 ^ 2 := by
  have h0 : ceH 0 x = 1 - x 0 ^ 2 := by simp [ceH]
  rw [← h0]
  refine le_antisymm (pointwiseMin_le ceH x 0) ((le_pointwiseMin_iff ceH x (ceH 0 x)).mpr ?_)
  intro i
  rw [h0]
  dsimp [ceH]
  have hnn : 0 ≤ (i : ℝ) * cePsi (x 0 ^ 2) := mul_nonneg (Nat.cast_nonneg _) (cePsi_nonneg _)
  linarith

private lemma ceH_mem_safeSet_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ safeSet (pointwiseMin ceH) ↔ x 0 ^ 2 ≤ 1 := by
  rw [mem_safeSet_iff, ceH_pointwiseMin]
  constructor <;> intro h <;> linarith

private lemma ceH_isCompact : IsCompact (safeSet (pointwiseMin ceH)) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).of_isClosed_subset
    (isClosed_pointwiseSafeSet fun i ↦ (ceH_contDiff i).continuous) fun x hx ↦ ?_
  rw [mem_closedBall_zero_iff]
  have hsq : ‖x‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    simpa using (ceH_mem_safeSet_iff x).mp hx
  nlinarith [norm_nonneg x]

private lemma ceH_nonempty : (safeSet (pointwiseMin ceH)).Nonempty :=
  ⟨0, (ceH_mem_safeSet_iff 0).mpr (by norm_num)⟩

private lemma ceH_activeSet_of_ge {x : EuclideanSpace ℝ (Fin 1)} (hx : 23 / 50 ≤ x 0 ^ 2) :
    activeSet ceH x = {0} := by
  ext i
  rw [Finset.mem_singleton, mem_activeSet_iff, ceH_pointwiseMin]
  dsimp [ceH]
  rw [cePsi_eq_200 hx]
  constructor
  · intro hi
    have hzero : (i : ℝ) = 0 := by linarith
    exact Fin.ext (Nat.cast_eq_zero.mp hzero)
  · rintro rfl
    simp

private lemma ceH_safeSet_eq : safeSet (pointwiseMin ceH) = safeSet (ceH 0) := by
  ext y
  simp [ceH_pointwiseMin, ceH]

private lemma ceH0_regularValue : RegularValue (ceH 0) 0 := by
  intro x hx hgrad
  have hx_sq : x 0 ^ 2 = 1 := by
    have h0 : 1 - x 0 ^ 2 = 0 := by simpa [ceH] using hx
    linarith
  have h0 : lieDeriv (ceH 0) (ceF x) x = 0 := by
    rw [lieDeriv_def, hgrad, inner_zero_left]
  rw [ceH_lieDeriv, hx_sq] at h0
  norm_num at h0

private lemma ceH_mfcq : SatisfiesMFCQ ceH := by
  rw [satisfiesMFCQ_def]
  intro x hx
  have hx_front0 : x ∈ frontier (safeSet (ceH 0)) := by
    rwa [show {y : EuclideanSpace ℝ (Fin 1) | 0 ≤ pointwiseMin ceH y} = safeSet (ceH 0) from
      ceH_safeSet_eq] at hx
  rw [frontier_safeSet_eq (ceH_contDiff 0) ceH0_regularValue] at hx_front0
  have hx_sq : x 0 ^ 2 = 1 := by
    have h0 : 1 - x 0 ^ 2 = 0 := by simpa [ceH] using hx_front0
    linarith
  refine ⟨ceF x, fun i hi ↦ ?_⟩
  rw [ceH_activeSet_of_ge (by linarith), Finset.mem_singleton] at hi
  subst hi
  rw [← lieDeriv_def, ceH_lieDeriv, hx_sq]
  norm_num

private lemma ceH_strictlySafe : IsStrictlySafe ceF (safeSet (pointwiseMin ceH)) := by
  rw [ceH_safeSet_eq]
  refine isStrictlySafe_of_isCompact_of_lieDeriv_pos_zeroSet ceF_contDiff.locallyLipschitz
    (ceH_contDiff 0) (ceH_safeSet_eq ▸ ceH_isCompact) fun x hx ↦ ?_
  have hx_sq : x 0 ^ 2 = 1 := by
    have h0 : 1 - x 0 ^ 2 = 0 := by simpa [ceH] using hx
    linarith
  rw [ceH_lieDeriv, hx_sq]
  norm_num

private lemma ceH_strictZero : StrictLieBoundaryOnZeroSet ceH ceF := by
  rw [strictLieBoundaryOnZeroSet_iff]
  intro x hx i hi
  rw [ceH_pointwiseMin] at hx
  have hx_sq : x 0 ^ 2 = 1 := by linarith
  rw [ceH_activeSet_of_ge (by linarith), Finset.mem_singleton] at hi
  subst hi
  rw [ceH_lieDeriv, hx_sq]
  norm_num

private lemma ceH_partitionBounds :
    ∀ x ∈ epsTube ceH (1 / 2), ∃ I : Finset (Fin 4),
      activeSet ceH x ⊆ I ∧
      (∀ i ∈ I, (1 / 2 : ℝ) ≤ lieDeriv (ceH i) (ceF x) x) ∧
      (∀ j ∈ Finset.univ \ I,
        |lieDeriv (ceH j) (ceF x) x| ≤ (10 : ℝ) ^ 8 ∧ (200 : ℝ) ≤ gap ceH j x) := by
  intro x hx
  rw [mem_epsTube_iff, ceH_pointwiseMin] at hx
  have hx_lo : 1 / 2 ≤ x 0 ^ 2 := by linarith [hx.2]
  have hx_hi : x 0 ^ 2 ≤ 1 := by linarith [hx.1]
  have hx_ge : 23 / 50 ≤ x 0 ^ 2 := by linarith
  refine ⟨{0}, (ceH_activeSet_of_ge hx_ge).subset, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [Finset.mem_singleton] at hi
    subst hi
    rw [ceH_lieDeriv, cePsiDeriv_eq_zero_of_ge hx_ge]
    have h1 : 1 ≤ 10 * x 0 ^ 2 - 4 := by linarith
    have h2 : 1 / 2 ≤ (10 * x 0 ^ 2 - 4) ^ 2 - 1 / 2 := by nlinarith
    have h3 : 1 ≤ 2 * x 0 ^ 2 := by linarith
    nlinarith
  · rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
    have hj_ne : j ≠ 0 := hj.2
    have hj_ge : (1 : ℝ) ≤ (j : ℝ) := by
      fin_cases j
      · exact absurd rfl hj_ne
      · norm_num
      · norm_num
      · norm_num
    refine ⟨?_, ?_⟩
    · rw [ceH_lieDeriv, cePsiDeriv_eq_zero_of_ge hx_ge]
      have hnonneg :
          0 ≤ 2 * x 0 ^ 2 * (1 - (j : ℝ) * 0) * ((10 * x 0 ^ 2 - 4) ^ 2 - 1 / 2) := by
        have h1 : 1 ≤ 10 * x 0 ^ 2 - 4 := by linarith
        nlinarith
      rw [abs_of_nonneg hnonneg]
      have hsq_le : 10 * x 0 ^ 2 - 4 ≤ 6 := by linarith
      have hsq_ge : 0 ≤ 10 * x 0 ^ 2 - 4 := by linarith
      have hq_le : (10 * x 0 ^ 2 - 4) ^ 2 - 1 / 2 ≤ 71 / 2 := by nlinarith
      nlinarith
    · rw [gap_def, ceH_pointwiseMin]
      dsimp [ceH]
      rw [cePsi_eq_200 hx_ge]
      linarith

private lemma ceTheta_gt :
    thetaStarCompact 4 (1 / 2) (1 / 2) ((10 : ℝ) ^ 8) 200 < (20 / 7 : ℝ) * Real.log 4 := by
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hcore_lt : thetaStarCore 4 (1 / 2) ((10 : ℝ) ^ 8) 200 < 2 * Real.log 4 := by
    rw [thetaStarCore_def]
    have harg_lt :
        ((4 : ℕ) : ℝ) * (1 / 2 + (10 : ℝ) ^ 8) / (1 / 2) < (4 : ℝ) ^ (400 : ℕ) :=
      calc
        ((4 : ℕ) : ℝ) * (1 / 2 + (10 : ℝ) ^ 8) / (1 / 2) < (4 : ℝ) ^ (20 : ℕ) := by norm_num
        _ ≤ (4 : ℝ) ^ (400 : ℕ) := by gcongr <;> norm_num
    have harg_pos : 0 < ((4 : ℕ) : ℝ) * (1 / 2 + (10 : ℝ) ^ 8) / (1 / 2) := by norm_num
    have hlog_lt := Real.log_lt_log harg_pos harg_lt
    rw [Real.log_pow] at hlog_lt
    norm_num at hlog_lt ⊢
    linarith
  rw [thetaStarCompact_def]
  have hdiv : Real.log (4 : ℕ) / (1 / 2 : ℝ) = 2 * Real.log 4 := by
    norm_num
    ring
  rw [hdiv]
  exact max_lt (by linarith) (hcore_lt.trans (by linarith))

private noncomputable def ceTheta : ℝ := (20 / 7 : ℝ) * Real.log 4

private noncomputable def ceXStar : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![Real.sqrt (2 / 5)]

private lemma ceTheta_pos : 0 < ceTheta := by
  dsimp [ceTheta]
  exact mul_pos (by norm_num) (Real.log_pos (by norm_num))

private lemma ceXStar_sq : ceXStar 0 ^ 2 = 2 / 5 := by
  have hx : ceXStar 0 = Real.sqrt (2 / 5) := rfl
  rw [hx, Real.sq_sqrt (by norm_num)]

private lemma ceSoftMin_xStar : softMin ceH ceTheta ceXStar = 1 / 4 := by
  have hle : ceXStar 0 ^ 2 ≤ 21 / 50 := by rw [ceXStar_sq]; norm_num
  have hval : ∀ i : Fin 4, ceH i ceXStar = 3 / 5 := fun i ↦ by
    dsimp [ceH]
    rw [cePsi_eq_zero hle, ceXStar_sq]
    norm_num
  rw [softMin_def]
  have hsum : (∑ i : Fin 4, Real.exp (-ceTheta * ceH i ceXStar)) =
      4 * Real.exp (-ceTheta * (3 / 5)) := by
    simp_rw [hval]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    norm_num
  rw [hsum, Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
  have hne : ceTheta ≠ 0 := ceTheta_pos.ne'
  dsimp [ceTheta] at hne ⊢
  have hlog_ne : Real.log 4 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog_ne]
  ring

private lemma ceLieDeriv_xStar : lieDeriv (softMin ceH ceTheta) (ceF ceXStar) ceXStar = -2 / 5 := by
  have hle : ceXStar 0 ^ 2 ≤ 21 / 50 := by rw [ceXStar_sq]; norm_num
  have hterm : ∀ i : Fin 4, lieDeriv (ceH i) (ceF ceXStar) ceXStar = -2 / 5 := fun i ↦ by
    rw [ceH_lieDeriv, cePsiDeriv_eq_zero_of_le hle, ceXStar_sq]
    norm_num
  rw [lieDeriv_def,
    gradient_softMin ceTheta_pos.ne' fun i ↦ (ceH_contDiff i).differentiable one_ne_zero ceXStar,
    sum_inner]
  simp_rw [real_inner_smul_left, ← lieDeriv_def, hterm, ← Finset.sum_mul,
    sum_softMinWeight_eq_one, one_mul]

private lemma ceNegRateBound_ge : 2 / 5 ≤ softMinNegRateBound ceH ceF ceTheta := by
  rw [softMinNegRateBound_def]
  have hmem : ceXStar ∈ safeSet (softMin ceH ceTheta) := by
    rw [mem_safeSet_iff, ceSoftMin_xStar]
    norm_num
  have hbdd := bddAbove_negLieDeriv_softMinSet ceH_isCompact ceH_contDiff ceF_contDiff.continuous
    ceTheta_pos
  have hval :
      (2 / 5 : ℝ) ≤ max (0 : ℝ) (-lieDeriv (softMin ceH ceTheta) (ceF ceXStar) ceXStar) := by
    rw [ceLieDeriv_xStar]
    norm_num
  exact hval.trans (le_csSup hbdd ⟨ceXStar, hmem, rfl⟩)

private lemma ceH_lieDeriv_ge_neg_half {y : EuclideanSpace ℝ (Fin 1)}
    (hy : y ∈ safeSet (pointwiseMin ceH)) (i : Fin 4) :
    -(1 / 2 : ℝ) ≤ lieDeriv (ceH i) (ceF y) y := by
  have hy_sq : y 0 ^ 2 ≤ 1 := (ceH_mem_safeSet_iff y).mp hy
  have hy_nn : 0 ≤ y 0 ^ 2 := sq_nonneg _
  rw [ceH_lieDeriv]
  set u := y 0 ^ 2
  have hq_ge : -(1 / 2 : ℝ) ≤ (10 * u - 4) ^ 2 - 1 / 2 := by nlinarith [sq_nonneg (10 * u - 4)]
  rcases le_or_gt u (21 / 50) with hu1 | hu1
  · rw [cePsiDeriv_eq_zero_of_le hu1]
    have hfac : 2 * u ≤ 1 := by linarith
    have hprod : 2 * u * ((10 * u - 4) ^ 2 - 1 / 2) ≥ 2 * u * -(1 / 2) :=
      mul_le_mul_of_nonneg_left hq_ge (by linarith)
    nlinarith
  · rcases lt_or_ge u (23 / 50) with hu2 | hu2
    · have hq_neg : (10 * u - 4) ^ 2 - 1 / 2 ≤ 0 := by nlinarith
      have h2uq_le : -(1 / 2 : ℝ) ≤ 2 * u * ((10 * u - 4) ^ 2 - 1 / 2) := by
        have hfac : 2 * u ≤ 1 := by linarith
        have hprod : 2 * u * -(1 / 2 : ℝ) ≤ 2 * u * ((10 * u - 4) ^ 2 - 1 / 2) :=
          mul_le_mul_of_nonneg_left hq_ge (by linarith)
        nlinarith
      have hderiv_nn : 0 ≤ (i : ℝ) * cePsiDeriv u :=
        mul_nonneg (Nat.cast_nonneg _) (cePsiDeriv_nonneg _)
      rcases le_or_gt (1 - (i : ℝ) * cePsiDeriv u) 0 with hsign | hsign
      · have hmul_nn :
            0 ≤ 2 * u * (1 - (i : ℝ) * cePsiDeriv u) * ((10 * u - 4) ^ 2 - 1 / 2) := by
          have hleft : 2 * u * (1 - (i : ℝ) * cePsiDeriv u) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by linarith) hsign
          exact mul_nonneg_of_nonpos_of_nonpos hleft hq_neg
        linarith
      · have hle1 : 1 - (i : ℝ) * cePsiDeriv u ≤ 1 := by linarith
        have h2uq_neg : 2 * u * ((10 * u - 4) ^ 2 - 1 / 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hq_neg
        have hcomp : 2 * u * ((10 * u - 4) ^ 2 - 1 / 2) ≤
            (1 - (i : ℝ) * cePsiDeriv u) * (2 * u * ((10 * u - 4) ^ 2 - 1 / 2)) := by
          simpa only [one_mul] using mul_le_mul_of_nonpos_right hle1 h2uq_neg
        linarith
    · rw [cePsiDeriv_eq_zero_of_ge hu2]
      rcases le_or_gt u (1 / 2) with hu3 | hu3
      · have hprod : 2 * u * -(1 / 2 : ℝ) ≤ 2 * u * ((10 * u - 4) ^ 2 - 1 / 2) :=
          mul_le_mul_of_nonneg_left hq_ge (by linarith)
        nlinarith
      · have h1 : 1 ≤ 10 * u - 4 := by linarith
        have h2 : 0 ≤ (10 * u - 4) ^ 2 - 1 / 2 := by nlinarith
        have h3 : 0 ≤ 2 * u * (1 - (i : ℝ) * 0) * ((10 * u - 4) ^ 2 - 1 / 2) := by
          rw [mul_zero, sub_zero]
          positivity
        linarith

private lemma ceNegRateBound_le : softMinNegRateBound ceH ceF ceTheta ≤ 1 / 2 := by
  rw [softMinNegRateBound_def]
  have hne : ((fun y ↦ max (0 : ℝ) (-lieDeriv (softMin ceH ceTheta) (ceF y) y)) ''
      safeSet (softMin ceH ceTheta)).Nonempty :=
    ⟨_, ceXStar, mem_safeSet_iff.mpr (by rw [ceSoftMin_xStar]; norm_num), rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨y, hy, rfl⟩
  refine max_le (by norm_num) ?_
  have hy_pt : y ∈ safeSet (pointwiseMin ceH) :=
    softMinSet_subset_pointwiseSafeSet ceTheta_pos ceH hy
  have hlie_ge : -(1 / 2 : ℝ) ≤ lieDeriv (softMin ceH ceTheta) (ceF y) y := by
    rw [lieDeriv_def,
      gradient_softMin ceTheta_pos.ne' fun i ↦ (ceH_contDiff i).differentiable one_ne_zero y,
      sum_inner]
    simp_rw [real_inner_smul_left, ← lieDeriv_def]
    calc
      -(1 / 2 : ℝ) = ∑ i : Fin 4, softMinWeight ceH ceTheta i y * -(1 / 2 : ℝ) := by
        rw [← Finset.sum_mul, sum_softMinWeight_eq_one, one_mul]
      _ ≤ ∑ i : Fin 4, softMinWeight ceH ceTheta i y * lieDeriv (ceH i) (ceF y) y := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (ceH_lieDeriv_ge_neg_half hy_pt i)
          (softMinWeight_pos ceH ceTheta i y).le
  linarith

private noncomputable def ceSingleH : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun _ x ↦ 1 - x 0 ^ 2

private lemma ceSingleH_eq (i : Fin 1) : ceSingleH i = ceH 0 := by
  ext x
  simp [ceSingleH, ceH]

private lemma ceRepaired_cert :
    let γRep := gammaStarRepaired 4 (1 / 2) ceTheta (softMinNegRateBound ceH ceF ceTheta)
    0 < softMinNegRateBound ceH ceF ceTheta ∧
    0 < γRep ∧
    ODE.IsClassK (fun s ↦ γRep * s) ∧
    ∀ x ∈ safeSet (softMin ceH ceTheta),
      -(γRep * softMin ceH ceTheta x) ≤ lieDeriv (softMin ceH ceTheta) (ceF x) x := by
  have hL_pos : 0 < softMinNegRateBound ceH ceF ceTheta := by linarith [ceNegRateBound_ge]
  have hden_pos : 0 < (1 / 2 : ℝ) - Real.log (4 : ℕ) / ceTheta :=
    sub_log_div_pos_of_gt_thetaStarCompact (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ceTheta_gt
  have hrep_pos :
      0 < gammaStarRepaired 4 (1 / 2) ceTheta (softMinNegRateBound ceH ceF ceTheta) := by
    rw [gammaStarRepaired_def]
    exact div_pos hL_pos hden_pos
  obtain ⟨hK, hrep_ineq⟩ := linearCBF_ineq_of_partitionBounds ceF_contDiff.continuous ceH_contDiff
    ceH_isCompact (by norm_num) (by norm_num) (by norm_num) (by norm_num) ceH_partitionBounds
    ceTheta_gt hrep_pos le_rfl
  exact ⟨hL_pos, hrep_pos, hK, hrep_ineq⟩

private lemma ceH_literalBounds :
    ∀ x ∈ epsTube ceH (1 / 2),
      (∀ i : Fin 4, |lieDeriv (ceH i) (ceF x) x| ≤ (10 : ℝ) ^ 8) ∧
      (∀ i ∈ activeSet ceH x, (1 / 2 : ℝ) ≤ lieDeriv (ceH i) (ceF x) x) ∧
      (∀ j ∈ inactiveSet ceH x, (200 : ℝ) ≤ gap ceH j x) := by
  intro x hx
  rw [mem_epsTube_iff, ceH_pointwiseMin] at hx
  have hx_lo : 1 / 2 ≤ x 0 ^ 2 := by linarith [hx.2]
  have hx_hi : x 0 ^ 2 ≤ 1 := by linarith [hx.1]
  have hx_ge : 23 / 50 ≤ x 0 ^ 2 := by linarith
  have hact : activeSet ceH x = {0} := ceH_activeSet_of_ge hx_ge
  refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · rw [ceH_lieDeriv, cePsiDeriv_eq_zero_of_ge hx_ge]
    have h1 : 1 ≤ 10 * x 0 ^ 2 - 4 := by linarith
    have hsq_le : 10 * x 0 ^ 2 - 4 ≤ 6 := by linarith
    have h2 : 0 ≤ (10 * x 0 ^ 2 - 4) ^ 2 - 1 / 2 := by nlinarith
    have hnonneg :
        0 ≤ 2 * x 0 ^ 2 * (1 - (i : ℝ) * 0) * ((10 * x 0 ^ 2 - 4) ^ 2 - 1 / 2) := by
      rw [mul_zero, sub_zero]
      positivity
    rw [abs_of_nonneg hnonneg, mul_zero, sub_zero, mul_one]
    have hq_le : (10 * x 0 ^ 2 - 4) ^ 2 - 1 / 2 ≤ 71 / 2 := by nlinarith
    nlinarith
  · rw [hact, Finset.mem_singleton] at hi
    subst hi
    rw [ceH_lieDeriv, cePsiDeriv_eq_zero_of_ge hx_ge]
    have h1 : 1 ≤ 10 * x 0 ^ 2 - 4 := by linarith
    have h2 : 1 / 2 ≤ (10 * x 0 ^ 2 - 4) ^ 2 - 1 / 2 := by nlinarith
    have h3 : 1 ≤ 2 * x 0 ^ 2 := by linarith
    nlinarith
  · rw [inactiveSet_def, hact, Finset.mem_sdiff, Finset.mem_singleton] at hj
    have hj_ne : j ≠ 0 := hj.2
    have hj_ge : (1 : ℝ) ≤ (j : ℝ) := by
      fin_cases j
      · exact absurd rfl hj_ne
      · norm_num
      · norm_num
      · norm_num
    rw [gap_def, ceH_pointwiseMin]
    dsimp [ceH]
    rw [cePsi_eq_200 hx_ge]
    linarith

end Helpers

/-! ## 2. Counterexample to Literal Eq. (40) and Repaired Witnesses -/

section CounterexampleAndWitnesses

/-- **Counterexample to the literal linear class-$\mathcal{K}$ gain bound (`ECC2025.tex`,
Eq. (40), lines 616–623, `arXiv:2511.13499v2`)**:
on `EuclideanSpace ℝ (Fin 1)` with `N = 4` strictly distinct `C¹` constraints, a `C¹` vector
field `F`, compact nonempty safe set, `SatisfiesMFCQ`, `IsStrictlySafe`,
`StrictLieBoundaryOnZeroSet`, the literal Lemma 1 bounds (Eqs. (23)–(25)) on `epsTube h ε`, and
`θ > thetaStarCompact`, the worst-case negative rate `L_max = softMinNegRateBound h F θ` satisfies
`0 < L_max ≤ 1 / 2`, yet at `xStar ∈ safeSet (softMin h θ) \ epsTube h ε` the literal gain
`γ = gammaStarLiteral ε L_max = L_max / ε` violates
`-(γ * softMin h θ xStar) ≤ lieDeriv (softMin h θ) (F xStar) xStar`, while
`gammaStarRepaired N ε θ L_max` certifies the linear CBF inequality everywhere on
`safeSet (softMin h θ)`. -/
theorem counterexample_gammaStar_literal :
    ∃ (N : ℕ) (_ : NeZero N)
      (h : Fin N → EuclideanSpace ℝ (Fin 1) → ℝ)
      (F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (ε M r d θ : ℝ) (xStar : EuclideanSpace ℝ (Fin 1)),
      2 ≤ N ∧
      (∀ i j : Fin N, i ≠ j → h i ≠ h j) ∧
      (∀ i, ContDiff ℝ 1 (h i)) ∧
      ContDiff ℝ 1 F ∧
      IsCompact (safeSet (pointwiseMin h)) ∧
      (safeSet (pointwiseMin h)).Nonempty ∧
      SatisfiesMFCQ h ∧
      IsStrictlySafe F (safeSet (pointwiseMin h)) ∧
      StrictLieBoundaryOnZeroSet h F ∧
      0 < ε ∧ 0 < M ∧ 0 < r ∧ 0 < d ∧
      (∀ x ∈ epsTube h ε,
        (∀ i : Fin N, |lieDeriv (h i) (F x) x| ≤ M) ∧
        (∀ i ∈ activeSet h x, r ≤ lieDeriv (h i) (F x) x) ∧
        (∀ j ∈ inactiveSet h x, d ≤ gap h j x)) ∧
      thetaStarCompact N ε r M d < θ ∧
      0 < softMinNegRateBound h F θ ∧
      0 < gammaStarLiteral ε (softMinNegRateBound h F θ) ∧
      xStar ∈ safeSet (softMin h θ) ∧
      0 < softMin h θ xStar ∧
      xStar ∉ epsTube h ε ∧
      lieDeriv (softMin h θ) (F xStar) xStar <
        -(gammaStarLiteral ε (softMinNegRateBound h F θ) * softMin h θ xStar) ∧
      (let γRep := gammaStarRepaired N ε θ (softMinNegRateBound h F θ)
       0 < γRep ∧
       ODE.IsClassK (fun s ↦ γRep * s) ∧
       ∀ x ∈ safeSet (softMin h θ),
         -(γRep * softMin h θ x) ≤ lieDeriv (softMin h θ) (F x) x) := by
  obtain ⟨hL_pos, hrep_pos, hK, hrep_ineq⟩ := ceRepaired_cert
  have hγ_pos : 0 < gammaStarLiteral (1 / 2) (softMinNegRateBound ceH ceF ceTheta) := by
    rw [gammaStarLiteral_def]
    positivity
  have hγ_le_one : gammaStarLiteral (1 / 2) (softMinNegRateBound ceH ceF ceTheta) ≤ 1 := by
    rw [gammaStarLiteral_def]
    linarith [ceNegRateBound_le]
  have hx_mem : ceXStar ∈ safeSet (softMin ceH ceTheta) := by
    rw [mem_safeSet_iff, ceSoftMin_xStar]
    norm_num
  have hx_pos : 0 < softMin ceH ceTheta ceXStar := by rw [ceSoftMin_xStar]; norm_num
  have hx_not_tube : ceXStar ∉ epsTube ceH (1 / 2) := by
    rw [mem_epsTube_iff, ceH_pointwiseMin, ceXStar_sq]
    norm_num
  have hfail : lieDeriv (softMin ceH ceTheta) (ceF ceXStar) ceXStar <
      -(gammaStarLiteral (1 / 2) (softMinNegRateBound ceH ceF ceTheta) *
        softMin ceH ceTheta ceXStar) := by
    rw [ceLieDeriv_xStar, ceSoftMin_xStar]
    nlinarith
  exact ⟨4, inferInstance, ceH, ceF, 1 / 2, (10 : ℝ) ^ 8, 1 / 2, 200, ceTheta, ceXStar,
    by norm_num, ceH_ne, ceH_contDiff, ceF_contDiff, ceH_isCompact, ceH_nonempty, ceH_mfcq,
    ceH_strictlySafe, ceH_strictZero, by norm_num, by norm_num, by norm_num, by norm_num,
    ceH_literalBounds, ceTheta_gt, hL_pos, hγ_pos, hx_mem, hx_pos, hx_not_tube, hfail,
    hrep_pos, hK, hrep_ineq⟩

/-- **Concrete 1D repaired linear-gain CBF witness (`N = 4`)**:
explicitly instantiates `linearCBF_ineq_of_partitionBounds`,
`isCBF_softMin_linear_of_partitionBounds_openLoop`, and
`feasible_linear_cbfSafetyFilter_of_partitionBounds` with `Uset = Icc (-1 : ℝ) 1`,
`0 < softMinNegRateBound h F θ`, and
`γ_rep = gammaStarRepaired 4 ε θ (softMinNegRateBound h F θ)`. -/
theorem witness_linearCBF_compact_fin1 :
    let step : ℝ → ℝ :=
      fun t ↦ if t ≤ 0 then 0 else if t ≤ 1 then 3 * t ^ 2 - 2 * t ^ 3 else 1
    let ψ : ℝ → ℝ := fun u ↦ 200 * step (25 * (u - 21 / 50))
    let h : Fin 4 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i x ↦ 1 - x 0 ^ 2 + (i : ℝ) * ψ (x 0 ^ 2)
    let f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun x u ↦ (-x 0 * ((10 * x 0 ^ 2 - 4) ^ 2 - 1 / 2) + u) •
        EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let k : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let Uset : Set ℝ := Set.Icc (-1 : ℝ) 1
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x ↦ f x (k x)
    let ε : ℝ := 1 / 2
    let M : ℝ := (10 : ℝ) ^ 8
    let r : ℝ := 1 / 2
    let d : ℝ := 200
    let θ : ℝ := (20 / 7 : ℝ) * Real.log 4
    let γRep : ℝ := gammaStarRepaired 4 ε θ (softMinNegRateBound h F θ)
    (∀ i : Fin 4, ContDiff ℝ 1 (h i)) ∧
    ContDiff ℝ 1 F ∧
    (∀ x ∈ safeSet (pointwiseMin h), k x ∈ Uset) ∧
    IsCompact (safeSet (pointwiseMin h)) ∧
    (safeSet (pointwiseMin h)).Nonempty ∧
    SatisfiesMFCQ h ∧
    IsStrictlySafe F (safeSet (pointwiseMin h)) ∧
    StrictLieBoundaryOnZeroSet h F ∧
    thetaStarCompact 4 ε r M d < θ ∧
    0 < softMinNegRateBound h F θ ∧
    0 < γRep ∧
    ODE.IsClassK (fun s ↦ γRep * s) ∧
    (∀ x ∈ safeSet (softMin h θ),
      -(γRep * softMin h θ x) ≤ lieDeriv (softMin h θ) (F x) x) ∧
    IsCBF f Uset (softMin h θ) ∧
    (∀ x ∈ safeSet (softMin h θ),
      k x ∈ cbfSafetyFilterSet f Uset (softMin h θ) (fun s ↦ γRep * s) x) := by
  dsimp only
  let f : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun x u ↦ (-x 0 * ((10 * x 0 ^ 2 - 4) ^ 2 - 1 / 2) + u) •
      EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hf_pt : ∀ x : EuclideanSpace ℝ (Fin 1), f x (0 : ℝ) = ceF x := fun x ↦ by
    simp [f, ceF, ceE0]
  have hf_fun : (fun x ↦ f x (0 : ℝ)) = ceF := funext hf_pt
  obtain ⟨hL_pos, hrep_pos, hK, hrep_ineq⟩ := ceRepaired_cert
  have hk_mem : ∀ x ∈ safeSet (pointwiseMin ceH), (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 :=
    fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  have hF_cd : ContDiff ℝ 1 (fun x ↦ f x (0 : ℝ)) := by
    rw [hf_fun]
    exact ceF_contDiff
  have hF_c0 : Continuous (fun x ↦ f x (0 : ℝ)) := hF_cd.continuous
  have hbounds : ∀ x ∈ epsTube ceH (1 / 2), ∃ I : Finset (Fin 4),
      activeSet ceH x ⊆ I ∧
      (∀ i ∈ I, (1 / 2 : ℝ) ≤ lieDeriv (ceH i) (f x (0 : ℝ)) x) ∧
      (∀ j ∈ Finset.univ \ I,
        |lieDeriv (ceH j) (f x (0 : ℝ)) x| ≤ (10 : ℝ) ^ 8 ∧
        200 ≤ gap ceH j x) := by
    simpa [hf_pt] using ceH_partitionBounds
  have hL_pos' : 0 < softMinNegRateBound ceH (fun x ↦ f x (0 : ℝ)) ceTheta := by
    rw [hf_fun]
    exact hL_pos
  have hrep_pos' :
      0 < gammaStarRepaired 4 (1 / 2) ceTheta
        (softMinNegRateBound ceH (fun x ↦ f x (0 : ℝ)) ceTheta) := by
    rw [hf_fun]
    exact hrep_pos
  have hK' :
      ODE.IsClassK (fun s ↦
        gammaStarRepaired 4 (1 / 2) ceTheta
          (softMinNegRateBound ceH (fun x ↦ f x (0 : ℝ)) ceTheta) * s) := by
    rw [hf_fun]
    exact hK
  have hrep_ineq' : ∀ x ∈ safeSet (softMin ceH ceTheta),
      -(gammaStarRepaired 4 (1 / 2) ceTheta
          (softMinNegRateBound ceH (fun x ↦ f x (0 : ℝ)) ceTheta) *
          softMin ceH ceTheta x) ≤
        lieDeriv (softMin ceH ceTheta) (f x (0 : ℝ)) x := by
    simpa [hf_pt, hf_fun] using hrep_ineq
  have hstrictSafe : IsStrictlySafe (fun x ↦ f x (0 : ℝ)) (safeSet (pointwiseMin ceH)) := by
    rw [hf_fun]
    exact ceH_strictlySafe
  have hstrictZero : StrictLieBoundaryOnZeroSet ceH (fun x ↦ f x (0 : ℝ)) := by
    rw [hf_fun]
    exact ceH_strictZero
  have hcbf : IsCBF f (Set.Icc (-1 : ℝ) 1) (softMin ceH ceTheta) :=
    isCBF_softMin_linear_of_partitionBounds_openLoop (f := f) (Uset := Set.Icc (-1 : ℝ) 1)
      (k := fun _ ↦ (0 : ℝ)) hF_c0 ceH_contDiff ceH_isCompact hk_mem
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbounds ceTheta ceTheta_gt
  have hfilt : ∀ x ∈ safeSet (softMin ceH ceTheta),
      (0 : ℝ) ∈ cbfSafetyFilterSet f (Set.Icc (-1 : ℝ) 1) (softMin ceH ceTheta)
        (fun s ↦ gammaStarRepaired 4 (1 / 2) ceTheta
          (softMinNegRateBound ceH (fun y ↦ f y (0 : ℝ)) ceTheta) * s) x := by
    intro x hx
    have hsub := feasible_linear_cbfSafetyFilter_of_partitionBounds
      (f := f) (Uset := Set.Icc (-1 : ℝ) 1) (k := fun _ ↦ (0 : ℝ))
      hF_c0 ceH_contDiff ceH_isCompact hk_mem
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hbounds ceTheta_gt hrep_pos'
    exact (hsub le_rfl x hx).1
  exact ⟨ceH_contDiff, hF_cd, hk_mem, ceH_isCompact, ceH_nonempty, ceH_mfcq,
    hstrictSafe, hstrictZero, ceTheta_gt, hL_pos', hrep_pos', hK', hrep_ineq', hcbf, hfilt⟩

/-- **Single-constraint positive-rate witness (`N = 1`)**:
for a single `C¹` constraint `h 0 x = 1 - x 0 ^ 2` and vector field `ceF` on
`EuclideanSpace ℝ (Fin 1)`, `softMinNegRateBound h F 8` is strictly positive (`≥ 2 / 5`) and the
literal Eq. (40) threshold `γ = gammaStarLiteral (1 / 2) (softMinNegRateBound h F 8)` satisfies
`linearCBF_ineq_of_one` everywhere on `safeSet (softMin h 8)`. -/
theorem witness_linearCBF_positive_negRate_fin1 :
    let h : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ 1 - x 0 ^ 2
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun x ↦ (-x 0 * ((10 * x 0 ^ 2 - 4) ^ 2 - 1 / 2)) • EuclideanSpace.single (0 : Fin 1) 1
    let ε : ℝ := 1 / 2
    let M : ℝ := 71
    let r : ℝ := 1 / 2
    let d : ℝ := 1
    let θ : ℝ := 8
    let γ : ℝ := gammaStarLiteral ε (softMinNegRateBound h F θ)
    (∀ i : Fin 1, ContDiff ℝ 1 (h i)) ∧
    ContDiff ℝ 1 F ∧
    IsCompact (safeSet (pointwiseMin h)) ∧
    (safeSet (pointwiseMin h)).Nonempty ∧
    thetaStarCompact 1 ε r M d < θ ∧
    0 < softMinNegRateBound h F θ ∧
    0 < γ ∧
    ODE.IsClassK (fun s ↦ γ * s) ∧
    (∀ x ∈ safeSet (softMin h θ),
      -(γ * softMin h θ x) ≤ lieDeriv (softMin h θ) (F x) x) := by
  dsimp only
  change (∀ i : Fin 1, ContDiff ℝ 1 (ceSingleH i)) ∧
    ContDiff ℝ 1 ceF ∧
    IsCompact (safeSet (pointwiseMin ceSingleH)) ∧
    (safeSet (pointwiseMin ceSingleH)).Nonempty ∧
    thetaStarCompact 1 (1 / 2) (1 / 2) 71 1 < 8 ∧
    0 < softMinNegRateBound ceSingleH ceF 8 ∧
    0 < gammaStarLiteral (1 / 2) (softMinNegRateBound ceSingleH ceF 8) ∧
    ODE.IsClassK (fun s ↦ gammaStarLiteral (1 / 2) (softMinNegRateBound ceSingleH ceF 8) * s) ∧
    (∀ x ∈ safeSet (softMin ceSingleH 8),
      -(gammaStarLiteral (1 / 2) (softMinNegRateBound ceSingleH ceF 8) * softMin ceSingleH 8 x) ≤
        lieDeriv (softMin ceSingleH 8) (ceF x) x)
  have hh : ∀ i : Fin 1, ContDiff ℝ 1 (ceSingleH i) := fun i ↦ by
    rw [ceSingleH_eq i]
    exact ceH_contDiff 0
  have hmin_eq : ∀ x : EuclideanSpace ℝ (Fin 1), pointwiseMin ceSingleH x = ceH 0 x := fun x ↦ by
    refine le_antisymm ((pointwiseMin_le ceSingleH x 0).trans_eq (congrFun (ceSingleH_eq 0) x)) ?_
    refine (le_pointwiseMin_iff ceSingleH x (ceH 0 x)).mpr fun i ↦ ?_
    rw [ceSingleH_eq i]
  have hsafe_eq : safeSet (pointwiseMin ceSingleH) = safeSet (pointwiseMin ceH) := by
    ext x
    simp [hmin_eq, ceH_pointwiseMin, ceH]
  have hcomp : IsCompact (safeSet (pointwiseMin ceSingleH)) := by
    rw [hsafe_eq]
    exact ceH_isCompact
  have hne : (safeSet (pointwiseMin ceSingleH)).Nonempty := by
    rw [hsafe_eq]
    exact ceH_nonempty
  have hsoft_eq : ∀ x : EuclideanSpace ℝ (Fin 1), softMin ceSingleH 8 x = ceH 0 x := fun x ↦ by
    rw [softMin_def, Fin.sum_univ_one]
    simp [ceSingleH, ceH, Real.log_exp]
  have hbounds : ∀ x ∈ epsTube ceSingleH (1 / 2), ∃ I : Finset (Fin 1),
      activeSet ceSingleH x ⊆ I ∧
      (∀ i ∈ I, (1 / 2 : ℝ) ≤ lieDeriv (ceSingleH i) (ceF x) x) ∧
      (∀ j ∈ Finset.univ \ I,
        |lieDeriv (ceSingleH j) (ceF x) x| ≤ 71 ∧ (1 : ℝ) ≤ gap ceSingleH j x) := by
    intro x hx
    rw [mem_epsTube_iff, hmin_eq] at hx
    have h0_eq : ceH 0 x = 1 - x 0 ^ 2 := by simp [ceH]
    rw [h0_eq] at hx
    have hx_lo : 1 / 2 ≤ x 0 ^ 2 := by linarith [hx.2]
    have hx_ge : 23 / 50 ≤ x 0 ^ 2 := by linarith
    refine ⟨Finset.univ, Finset.subset_univ _, fun i _ ↦ ?_, fun j hj ↦ by simp at hj⟩
    rw [ceSingleH_eq i, ceH_lieDeriv, cePsiDeriv_eq_zero_of_ge hx_ge]
    have h1 : 1 ≤ 10 * x 0 ^ 2 - 4 := by linarith
    have h2 : 1 / 2 ≤ (10 * x 0 ^ 2 - 4) ^ 2 - 1 / 2 := by nlinarith
    have h3 : 1 ≤ 2 * x 0 ^ 2 := by linarith
    nlinarith
  have hθ_gt : thetaStarCompact 1 (1 / 2) (1 / 2) 71 1 < 8 := by
    rw [thetaStarCompact_def, thetaStarCore_def]
    norm_num
    have hexp_gt : (143 : ℝ) < Real.exp 8 := by
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
      have hp := pow_lt_pow_left₀ he (by norm_num) (by decide : 8 ≠ 0)
      rw [← Real.exp_nat_mul] at hp
      norm_num at hp
      linarith
    exact (Real.log_lt_log (by norm_num) hexp_gt).trans_eq (Real.log_exp 8)
  have hL_pos : 0 < softMinNegRateBound ceSingleH ceF 8 := by
    have hmem : ceXStar ∈ safeSet (softMin ceSingleH 8) := by
      rw [mem_safeSet_iff, hsoft_eq, show ceH 0 ceXStar = 3 / 5 by
        simp [ceH, ceXStar_sq]; norm_num]
      norm_num
    have hlie_x : lieDeriv (softMin ceSingleH 8) (ceF ceXStar) ceXStar = -2 / 5 := by
      have heq_fn : softMin ceSingleH 8 = ceH 0 := funext hsoft_eq
      rw [heq_fn, ceH_lieDeriv, cePsiDeriv_eq_zero_of_le (by rw [ceXStar_sq]; norm_num), ceXStar_sq]
      norm_num
    have hbdd :=
      bddAbove_negLieDeriv_softMinSet hcomp hh ceF_contDiff.continuous (by norm_num : (0 : ℝ) < 8)
    have hval :
        (2 / 5 : ℝ) ≤ max (0 : ℝ) (-lieDeriv (softMin ceSingleH 8) (ceF ceXStar) ceXStar) := by
      rw [hlie_x]
      norm_num
    have hge : 2 / 5 ≤ softMinNegRateBound ceSingleH ceF 8 := by
      rw [softMinNegRateBound_def]
      exact hval.trans (le_csSup hbdd ⟨ceXStar, hmem, rfl⟩)
    linarith
  have hγ_pos : 0 < gammaStarLiteral (1 / 2) (softMinNegRateBound ceSingleH ceF 8) := by
    rw [gammaStarLiteral_def]
    positivity
  obtain ⟨hK, hineq⟩ := linearCBF_ineq_of_one ceF_contDiff.continuous hh hcomp (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hbounds hθ_gt hγ_pos le_rfl
  exact ⟨hh, ceF_contDiff, hcomp, hne, hθ_gt, hL_pos, hγ_pos, hK, hineq⟩

end CounterexampleAndWitnesses

end Papers.arxiv_2511_13499

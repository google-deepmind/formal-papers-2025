module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hussein Nassar and Andrew Weber, "How periodic surfaces bend without stretching",
arXiv:2511.00223 (v1), https://arxiv.org/abs/2511.00223v1 (DOI: 10.3929/ethz-b-000728788;
Proceedings of the IASS 2024 Symposium). Copyright (c) 2024 by Hussein NASSAR and Andrew WEBER;
published in the Proceedings of the IASS Annual Symposium 2024 with permission; licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_00223.PiecewiseEdges

import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Piecewise-$C^2$ Strain-Curvature Duality for Curved-Crease and Origami Surfaces

Extends Theorem 1 of `arXiv:2511.00223v1` from globally $C^2$ periodic surfaces to continuous,
piecewise-$C^2$ doubly periodic surfaces and deflections over curvilinear periodic tilings
(`PeriodicTiling`, covering curved-crease shells and piecewise-linear origami tessellations).

## Main declarations

- **Piecewise-$C^2$ strain-curvature duality theorem**:
  `Papers.arxiv_2511_00223.piecewise_strainCurvatureForm_eq_zero_of_isometric`,
  `Papers.arxiv_2511_00223.piecewise_effective_strain_curvature_orthogonality`,
  `Papers.arxiv_2511_00223.piecewise_strainCurvatureForm_effectiveStrainMatrix_eq_zero`,
  `Papers.arxiv_2511_00223.piecewise_rawEffective_strain_curvature_weighted_orthogonality`,
  `Papers.arxiv_2511_00223.piecewise_rawEffective_strain_curvature_orthogonality_of_eq_periods`.
- **Piecewise-$C^2$ Poisson's ratio and principal-axis corollaries**:
  `Papers.arxiv_2511_00223.piecewise_surface_poissonRatio_duality_of_shearless`,
  `Papers.arxiv_2511_00223.piecewise_surface_principal_strain_duality`,
  `Papers.arxiv_2511_00223.piecewise_surface_auxetic_det_curvature_neg`,
  `Papers.arxiv_2511_00223.piecewise_surface_anauxetic_principal_curvatures_pos`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2511.00223v1`), Section 1 (lines 94 and 141–149, Theorem 1 for
smooth, piecewise-smooth curved-crease, and piecewise-linear origami periodic surfaces) and
Section 2 (line 164).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_00223

open MinimalSurface Matrix
open scoped ContDiff InnerProductSpace Topology

noncomputable section

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- **Theorem 1 (piecewise-`C²` form)**: if a continuous doubly periodic surface `f` over a
periodic curvilinear tiling `T` admits piecewise-`C²` isometric deflections `dx_m` (with doubly
periodic `dispW dx_m`) and `dx_b` (with effective curvatures `χ₁₁, χ₂₂, χ₁₂`), then
`E₁₁ χ₂₂ - 2 E₁₂ χ₁₂ + E₂₂ χ₁₁ = 0`. -/
theorem piecewise_strainCurvatureForm_eq_zero_of_isometric
    {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} {dx_m dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (_hf : IsPiecewiseC2Surface T f)
    (hper_f : IsDoublyPeriodic L₁ L₂ f)
    (hiso_m : IsPiecewiseC2Isometric T f dx_m)
    (hper_wm : IsDoublyPeriodic L₁ L₂ (dispW dx_m))
    (hiso_b : IsPiecewiseC2Isometric T f dx_b)
    (hcurv : HasEffectiveCurvature L₁ L₂ dx_b χ₁₁ χ₂₂ χ₁₂) :
    effectiveStrain11 f dx_m L₁ * χ₂₂ - 2 * effectiveStrain12 f dx_m L₁ L₂ * χ₁₂ +
      effectiveStrain22 f dx_m L₂ * χ₁₁ = 0 := by
  let gL : ℝ² → ℝ := fun p ↦ -χ₁₂ * dispU dx_m p + χ₁₁ * dispV dx_m p
  let vL : (ℝ → ℝ) → ℝ → ℝ := fun η y ↦
    (χ₂₂ * dispU dx_m (pt (η y) y) - χ₁₂ * dispV dx_m (pt (η y) y)) -
      (-χ₁₂ * dispU dx_m (pt (η y) y) + χ₁₁ * dispV dx_m (pt (η y) y)) * deriv η y
  let D₁ := dispU dx_m (pt L₁ 0) - dispU dx_m 0
  let C₁ := dispV dx_m (pt L₁ 0) - dispV dx_m 0
  let D₂ := dispU dx_m (pt 0 L₂) - dispU dx_m 0
  let C₂ := dispV dx_m (pt 0 L₂) - dispV dx_m 0
  let c₁b := shiftXVal T hiso_b χ₁₁ χ₂₂ χ₁₂ ⟨0, T.hrows⟩ ⟨0, T.hcols _⟩ 0 0
  let c₂b := shiftYVal T hiso_b χ₁₁ χ₂₂ χ₁₂ ⟨0, T.hrows⟩ ⟨0, T.hcols _⟩ 0 0
  let wm := dispW dx_m
  let q := quadraticDisplacement χ₁₁ χ₂₂ χ₁₂
  let wt : ℝ² → ℝ := fun p ↦ dispW dx_b p - q p
  have hwt_per : IsDoublyPeriodic L₁ L₂ wt := (hasEffectiveCurvature_iff _ _ _ _ _ _).mp hcurv
  have hdx_cont : Continuous dx_m := ((isPiecewiseC2Isometric_iff T f dx_m).mp hiso_m).1
  have hu_cont : Continuous (dispU dx_m) := continuous_dispU hdx_cont
  have hv_cont : Continuous (dispV dx_m) := continuous_dispV hdx_cont
  have hgL_cont : Continuous gL := (hu_cont.const_mul (-χ₁₂)).add (hv_cont.const_mul χ₁₁)
  have hstrip_sum :
      (∑ j : Fin T.rows, ∑ i : Fin (T.cols j),
        ((∫ x in T.η j i.castSucc (T.y j.succ)..T.η j i.succ (T.y j.succ),
            gL (pt x (T.y j.succ))) -
          (∫ x in T.η j i.castSucc (T.y j.castSucc)..T.η j i.succ (T.y j.castSucc),
            gL (pt x (T.y j.castSucc))) +
          ∫ y in T.y j.castSucc..T.y j.succ, (vL (T.η j i.succ) y - vL (T.η j i.castSucc) y))) =
      (∑ j : Fin T.rows, ∑ i : Fin (T.cols j),
        ((∫ x in T.η j i.castSucc (T.y j.succ)..T.η j i.succ (T.y j.succ),
            edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.y j.succ) x) -
          (∫ x in T.η j i.castSucc (T.y j.castSucc)..T.η j i.succ (T.y j.castSucc),
            edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.y j.castSucc) x) +
          ∫ y in T.y j.castSucc..T.y j.succ,
            (edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j i.succ) y -
              edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j i.castSucc) y))) :=
    Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦
      strip_divergence_eq hiso_m hiso_b j i
  have hLHS_rows :
      (∑ j : Fin T.rows, ∑ i : Fin (T.cols j),
        ((∫ x in T.η j i.castSucc (T.y j.succ)..T.η j i.succ (T.y j.succ),
            gL (pt x (T.y j.succ))) -
          (∫ x in T.η j i.castSucc (T.y j.castSucc)..T.η j i.succ (T.y j.castSucc),
            gL (pt x (T.y j.castSucc))) +
          ∫ y in T.y j.castSucc..T.y j.succ, (vL (T.η j i.succ) y - vL (T.η j i.castSucc) y))) =
      (∫ x in (0 : ℝ)..L₁, (gL (pt x L₂) - gL (pt x 0))) +
        (χ₂₂ * D₁ - χ₁₂ * C₁) * L₂ := by
    have hrow := fun j : Fin T.rows ↦
      piecewise_lhs_row (χ₁₁ := χ₁₁) (χ₂₂ := χ₂₂) (χ₁₂ := χ₁₂) T hper_f hper_wm hiso_m j
    rw [Finset.sum_congr rfl fun j _ ↦ hrow j]
    simp_rw [Finset.sum_add_distrib]
    rw [fin_sum_sub (fun k ↦ ∫ x in (0 : ℝ)..L₁, gL (pt x (T.y k))), T.hy₀, T.hyR,
      ← Finset.mul_sum, fin_sum_sub T.y, T.hy₀, T.hyR, sub_zero]
    have hgL_int : ∀ y',
        IntervalIntegrable (fun x ↦ gL (pt x y')) MeasureTheory.volume 0 L₁ :=
      fun y' ↦ (hgL_cont.comp (continuous_pt.comp
        (continuous_id.prodMk continuous_const))).intervalIntegrable 0 L₁
    rw [intervalIntegral.integral_sub (hgL_int L₂) (hgL_int 0)]
  have hgL_y_shift : ∀ x : ℝ, gL (pt x L₂) - gL (pt x 0) = -χ₁₂ * D₂ + χ₁₁ * C₂ := by
    intro x
    have hu := dispU_shift_y_const_piecewise T hper_f hper_wm hiso_m (pt x 0)
    have hv := dispV_shift_y_const_piecewise T hper_f hper_wm hiso_m (pt x 0)
    rw [pt_add_L2_e1', zero_add] at hu hv
    dsimp only [gL]
    linear_combination (-χ₁₂) * hu + χ₁₁ * hv
  have hLHS_eval :
      (∫ x in (0 : ℝ)..L₁, (gL (pt x L₂) - gL (pt x 0))) + (χ₂₂ * D₁ - χ₁₂ * C₁) * L₂ =
        (L₁ * L₂) * (effectiveStrain11 f dx_m L₁ * χ₂₂ -
          2 * effectiveStrain12 f dx_m L₁ L₂ * χ₁₂ +
          effectiveStrain22 f dx_m L₂ * χ₁₁) := by
    simp_rw [hgL_y_shift]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul,
      effectiveStrain11_eq hper_f T.hL₁, effectiveStrain22_eq hper_f T.hL₂,
      effectiveStrain12_eq hper_f T.hL₁ T.hL₂]
    have hl1 := T.hL₁.ne'; have hl2 := T.hL₂.ne'
    dsimp only [D₁, C₁, D₂, C₂]
    field_simp [hl1, hl2]; ring
  have hRHS_rows :
      (∑ j : Fin T.rows, ∑ i : Fin (T.cols j),
        ((∫ x in T.η j i.castSucc (T.y j.succ)..T.η j i.succ (T.y j.succ),
            edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.y j.succ) x) -
          (∫ x in T.η j i.castSucc (T.y j.castSucc)..T.η j i.succ (T.y j.castSucc),
            edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.y j.castSucc) x) +
          ∫ y in T.y j.castSucc..T.y j.succ,
            (edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j i.succ) y -
              edgeVert f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.η j i.castSucc) y))) =
      ∫ x in (0 : ℝ)..L₁, (edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ L₂ x -
        edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ 0 x) := by
    have hrow : ∀ j : Fin T.rows, _ = _ := fun j ↦
      piecewise_rhs_row T hper_f hper_wm hcurv hiso_m hiso_b j
    rw [Finset.sum_congr rfl fun j _ ↦ hrow j,
      fin_sum_sub (fun k ↦ (∫ x in (0 : ℝ)..L₁,
        edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ (T.y k) x) - c₁b * wm (pt 0 (T.y k))),
      T.hy₀, T.hyR]
    have hwm_per_0 : wm (pt 0 L₂) = wm (pt 0 0) := by
      rw [show pt 0 L₂ = pt 0 0 + L₂ • e1 by rw [pt_add_L2_e1', zero_add]]
      exact periodic_add_e1 hper_wm (pt 0 0)
    have h0_lt : (⟨0, T.hrows⟩ : Fin T.rows).castSucc < (⟨0, T.hrows⟩ : Fin T.rows).succ :=
      Nat.lt_succ_self 0
    have hy0_mem0 : T.y 0 ∈ Set.Icc (T.y (⟨0, T.hrows⟩ : Fin T.rows).castSucc)
        (T.y (⟨0, T.hrows⟩ : Fin T.rows).succ) := by
      have hle := (T.hy_strict h0_lt).le
      have h0 : (⟨0, T.hrows⟩ : Fin T.rows).castSucc = 0 := Fin.ext rfl
      rw [h0] at hle
      exact ⟨le_rfl, hle⟩
    have hEH_L₂ : IntervalIntegrable (edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ L₂)
        MeasureTheory.volume 0 L₁ := by
      have h0 := edgeHoriz_intervalIntegrable T χ₁₁ χ₂₂ χ₁₂ hiso_m hiso_b
        ⟨0, T.hrows⟩ 1 hy0_mem0 0 L₁
      simpa [T.hy₀] using h0
    have hEH_0 : IntervalIntegrable (edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ 0)
        MeasureTheory.volume 0 L₁ := by
      have h0 := edgeHoriz_intervalIntegrable T χ₁₁ χ₂₂ χ₁₂ hiso_m hiso_b
        ⟨0, T.hrows⟩ 0 hy0_mem0 0 L₁
      simpa [T.hy₀] using h0
    rw [intervalIntegral.integral_sub hEH_L₂ hEH_0, hwm_per_0]
    ring
  have hRHS_zero :
      ∫ x in (0 : ℝ)..L₁, (edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ L₂ x -
        edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ 0 x) = 0 := by
    let j0 : Fin T.rows := ⟨0, T.hrows⟩
    have hj0 : T.y j0.castSucc = 0 := T.hy₀
    have hy0_mem : (0 : ℝ) ∈ Set.Icc (T.y j0.castSucc) (T.y j0.succ) := by
      rw [hj0]
      exact ⟨le_rfl, hj0 ▸ (T.hy_strict (show j0.castSucc < j0.succ from Nat.lt_succ_self j0)).le⟩
    have hEH_diff_int : ∀ u v : ℝ, IntervalIntegrable
        (fun x ↦ edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ L₂ x -
          edgeHoriz f dx_m dx_b χ₁₁ χ₂₂ χ₁₂ 0 x) MeasureTheory.volume u v := fun u v ↦ by
      have h1 := edgeHoriz_intervalIntegrable T χ₁₁ χ₂₂ χ₁₂ hiso_m hiso_b j0 1 hy0_mem u v
      have h0 := edgeHoriz_intervalIntegrable T χ₁₁ χ₂₂ χ₁₂ hiso_m hiso_b j0 0 hy0_mem u v
      simp only [Int.cast_one, one_mul, zero_add, Int.cast_zero, zero_mul, add_zero] at h1 h0
      exact h1.sub h0
    have hint_eq := integral_piecewise_horiz_eq_sub T j0 0 hy0_mem (w := fun x ↦ wm (pt x 0)) c₂b
      hEH_diff_int (fun n₁ i ↦ by
      let Wm := getTile hiso_m j0 i n₁ 0
      let γ0 : ℝ → ℝ² := fun t ↦ pt t 0
      refine ⟨fun x ↦ dispW Wm.dxLoc (pt x 0), ?_, ?_, ?_, ?_⟩
      · intro x hx
        have hS : (T.shiftedStrip j0 i n₁ 0).mem (pt x 0) := by
          simpa using shiftedStrip_mem_pt_horiz T j0 i n₁ 0 hy0_mem hx
        dsimp only [wm]; rw [dispW_def, dispW_def, (Wm.heq (pt x 0) hS).2]
      · intro x hx
        have hS : (T.shiftedStrip j0 i n₁ 0).mem (pt x 0) := by
          simpa using shiftedStrip_mem_pt_horiz T j0 i n₁ 0 hy0_mem hx
        have hd := (contDiffAt_dispW (k := 2) (Wm.hdx.contDiffAt (Wm.hU.mem_nhds
          (Wm.hSU hS)))).differentiableAt two_ne_zero
        exact hd.comp x (by
          have hpt_eq : γ0 = fun t ↦ t • e0 := funext fun t ↦ by
            ext k; fin_cases k <;> simp [γ0]
          change DifferentiableAt ℝ γ0 x
          rw [hpt_eq]; exact differentiableAt_id.smul_const e0)
      · intro x hx
        have hS : (T.shiftedStrip j0 i n₁ 0).mem (pt x 0) := by
          simpa using shiftedStrip_mem_pt_horiz T j0 i n₁ 0 hy0_mem hx
        have hU_m := Wm.hU.mem_nhds (Wm.hSU hS)
        have hpt_c : ContinuousAt γ0 x :=
          (continuous_pt.comp (continuous_id.prodMk continuous_const)).continuousAt
        have hU_ev : ∀ᶠ t in 𝓝 x, γ0 t ∈ Wm.U := hpt_c.tendsto.eventually hU_m
        have hd_eq : ∀ᶠ t in 𝓝 x, deriv (fun s ↦ dispW Wm.dxLoc (pt s 0)) t =
            partialX (dispW Wm.dxLoc) (γ0 t) := by
          filter_upwards [hU_ev] with t ht
          have hd_t : DifferentiableAt ℝ (dispW Wm.dxLoc) (γ0 t) :=
            (contDiffAt_dispW (k := 2) (Wm.hdx.contDiffAt (Wm.hU.mem_nhds ht))).differentiableAt
              two_ne_zero
          exact (slice_pt_x_hasDerivAt_at hd_t).deriv
        have hc_at : ContinuousAt (fun t ↦ partialX (dispW Wm.dxLoc) (γ0 t)) x :=
          ((contDiffAt_partialX (m := 1) (n := 2) (contDiffAt_dispW (k := 2)
            (Wm.hdx.contDiffAt hU_m)) le_rfl).continuousAt).comp (f := γ0) hpt_c
        exact (hc_at.congr (hd_eq.mono fun _ h ↦ h.symm)).continuousWithinAt
      · intro x hx
        have hS0 : ∀ᶠ t in 𝓝 x, (T.shiftedStrip j0 i n₁ 0).mem (pt t 0) := by
          simpa using eventually_mem_shiftedStrip_horiz T j0 i n₁ 0 hy0_mem hx
        have hS1 : ∀ᶠ t in 𝓝 x, (T.shiftedStrip j0 i n₁ 1).mem (pt t L₂) := by
          filter_upwards [hS0] with t ht
          rw [show pt t L₂ = pt t 0 + L₂ • e1 by rw [pt_add_L2_e1', zero_add]]
          exact (mem_shiftedStrip_add_y T j0 i n₁ 0 (pt t 0)).mp ht
        have hsy := shiftYDiff_eq_horiz_trace hper_f hcurv hiso_b j0 i n₁ 0 hS0
        rw [shiftYVal_eq_of_mem T hper_f hcurv hiso_b j0 i n₁ 0 hS0.self_of_nhds,
          (shiftVals_global_const T hper_f hcurv hiso_b).2 j0 i n₁ 0] at hsy
        have h_pt_eq : ∀ t : ℝ, pt t L₂ = pt t 0 + L₂ • e1 := fun t ↦ by
          rw [pt_add_L2_e1', zero_add]
        have hd_f_per : deriv (fun t ↦ f (pt t L₂)) x = deriv (fun t ↦ f (pt t 0)) x := by
          have h1 : (fun t ↦ f (pt t L₂)) = fun t ↦ f (pt t 0) := funext fun t ↦ by
            rw [h_pt_eq]; exact periodic_add_e1 hper_f _
          rw [h1]
        have hd_wm_per : deriv (fun t ↦ wm (pt t L₂)) x = deriv (fun t ↦ wm (pt t 0)) x := by
          have h1 : (fun t ↦ wm (pt t L₂)) = fun t ↦ wm (pt t 0) := funext fun t ↦ by
            rw [h_pt_eq]; exact periodic_add_e1 hper_wm _
          rw [h1]
        have hd_wb_per :
            deriv (fun t ↦ dispW dx_b (pt t L₂)) x - partialX q (pt x L₂) =
              deriv (fun t ↦ dispW dx_b (pt t 0)) x - partialX q (pt x 0) := by
          have h1 : (fun t ↦ wt (pt t L₂)) = fun t ↦ wt (pt t 0) := funext fun t ↦ by
            rw [h_pt_eq]; exact periodic_add_e1 hwt_per _
          have hq_d : ∀ (y' t : ℝ),
              HasDerivAt (fun s ↦ q (pt s y')) (partialX q (pt t y')) t := fun y' t ↦
            slice_pt_x_hasDerivAt_at ((contDiff_quadraticDisplacement χ₁₁ χ₂₂ χ₁₂).differentiable
              two_ne_zero (pt t y'))
          have hwb0 : deriv (fun t ↦ dispW dx_b (pt t 0)) x - partialX q (pt x 0) =
              deriv (fun t ↦ wt (pt t 0)) x := by
            have hWb0 := getTile hiso_b j0 i n₁ 0
            have hdw := horiz_deriv_of_strip (g := dispW dx_b) (gLoc := dispW hWb0.dxLoc)
              hWb0.hU hWb0.hSU (fun r hr ↦ ((contDiffAt_dispW (k := 2) (hWb0.hdx.contDiffAt
                (hWb0.hU.mem_nhds hr))).differentiableAt two_ne_zero).differentiableWithinAt)
              (fun r hr ↦ by rw [dispW_def, dispW_def, (hWb0.heq r hr).2]) hS0
            have hsub := (hdw.fun_sub (hq_d 0 x)).deriv.symm
            rwa [← hdw.deriv] at hsub
          have hwb1 : deriv (fun t ↦ dispW dx_b (pt t L₂)) x - partialX q (pt x L₂) =
              deriv (fun t ↦ wt (pt t L₂)) x := by
            have hWb1 := getTile hiso_b j0 i n₁ 1
            have hdw := horiz_deriv_of_strip (g := dispW dx_b) (gLoc := dispW hWb1.dxLoc)
              hWb1.hU hWb1.hSU (fun r hr ↦ ((contDiffAt_dispW (k := 2) (hWb1.hdx.contDiffAt
                (hWb1.hU.mem_nhds hr))).differentiableAt two_ne_zero).differentiableWithinAt)
              (fun r hr ↦ by rw [dispW_def, dispW_def, (hWb1.heq r hr).2])
              (by simpa [one_mul, zero_add] using hS1)
            have hsub := (hdw.fun_sub (hq_d L₂ x)).deriv.symm
            rwa [← hdw.deriv] at hsub
          rw [hwb0, hwb1, h1]
        have hd_vm_per :
            deriv (fun t ↦ dispV dx_m (pt t L₂)) x = deriv (fun t ↦ dispV dx_m (pt t 0)) x := by
          have h1 : (fun t ↦ dispV dx_m (pt t L₂)) =
              fun t ↦ dispV dx_m (pt t 0) + (dispV dx_m (pt 0 L₂) - dispV dx_m 0) :=
            funext fun t ↦ by
              rw [h_pt_eq, ← dispV_shift_y_const_piecewise T hper_f hper_wm hiso_m (pt t 0)]; ring
          rw [h1]; simp
        have hd_vb_shift : deriv (fun t ↦ dispV dx_b (pt t L₂)) x =
            deriv (fun t ↦ dispV dx_b (pt t 0 + L₂ • e1)) x := by
          have h1 : (fun t ↦ dispV dx_b (pt t L₂)) =
              fun t ↦ dispV dx_b (pt t 0 + L₂ • e1) := funext fun t ↦ by rw [h_pt_eq]
          rw [h1]
        have hd_wm_loc : deriv (fun t ↦ wm (pt t 0)) x =
            deriv (fun t ↦ dispW Wm.dxLoc (pt t 0)) x := by
          refine Filter.EventuallyEq.deriv_eq ?_
          filter_upwards [hS0] with t ht
          dsimp only [wm]; rw [dispW_def, dispW_def, (Wm.heq (pt t 0) ht).2]
        rw [edgeHoriz_def, edgeHoriz_def, ← hd_wm_loc, hd_wm_per, hd_wb_per, hd_vm_per, hd_f_per,
          hd_vb_shift, h_pt_eq]
        dsimp only [q] at hsy
        linear_combination (by linarith [hsy] :
          ((-deriv (fun t ↦ dispV dx_b (pt t 0 + L₂ • e1)) x -
              deriv (fun t ↦ f (pt t 0)) x *
                partialY (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) (pt x 0 + L₂ • e1)) -
            (-deriv (fun t ↦ dispV dx_b (pt t 0)) x -
              deriv (fun t ↦ f (pt t 0)) x *
                partialY (quadraticDisplacement χ₁₁ χ₂₂ χ₁₂) (pt x 0))) = c₂b) *
          deriv (fun t ↦ wm (pt t 0)) x) T.hL₁.le
    have hwm_per_x : wm (pt L₁ 0) = wm (pt 0 0) := by
      rw [show pt L₁ 0 = pt 0 0 + L₁ • e0 by rw [pt_add_L1_e0', zero_add]]
      exact periodic_add_e0 hper_wm (pt 0 0)
    rw [hint_eq, hwm_per_x, sub_self, mul_zero]
  have hprod : (L₁ * L₂) * (effectiveStrain11 f dx_m L₁ * χ₂₂ -
      2 * effectiveStrain12 f dx_m L₁ L₂ * χ₁₂ +
      effectiveStrain22 f dx_m L₂ * χ₁₁) = 0 := by
    linarith [hstrip_sum, hLHS_rows, hLHS_eval, hRHS_rows, hRHS_zero]
  exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero T.hL₁.ne' T.hL₂.ne')

/-- **Strain-curvature duality (piecewise-`C²` effective mode form)**: if a piecewise-`C²` doubly
periodic surface `f` over a periodic tiling `T` admits a piecewise-`C²` membrane mode `dx_m` and a
piecewise-`C²` flexure mode `dx_b` of curvatures `(χ₁₁, χ₂₂, χ₁₂)`, then
`E₁₁ χ₂₂ - 2 E₁₂ χ₁₂ + E₂₂ χ₁₁ = 0`. -/
theorem piecewise_effective_strain_curvature_orthogonality {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} {dx_m dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hf : IsPiecewiseC2Surface T f)
    (hmem : IsPiecewiseC2MembraneMode T f dx_m)
    (hflex : IsPiecewiseC2FlexureMode T f dx_b χ₁₁ χ₂₂ χ₁₂) :
    effectiveStrain11 f dx_m L₁ * χ₂₂ - 2 * effectiveStrain12 f dx_m L₁ L₂ * χ₁₂ +
      effectiveStrain22 f dx_m L₂ * χ₁₁ = 0 := by
  obtain ⟨_, hper_f, _⟩ := (isPiecewiseC2Surface_iff T f).mp hf
  obtain ⟨hiso_m, hper_wm, _⟩ := (isPiecewiseC2MembraneMode_iff T f dx_m).mp hmem
  obtain ⟨hiso_b, hcurv, _⟩ := (isPiecewiseC2FlexureMode_iff T f dx_b χ₁₁ χ₂₂ χ₁₂).mp hflex
  exact piecewise_strainCurvatureForm_eq_zero_of_isometric T hf hper_f hiso_m hper_wm hiso_b hcurv

/-- Matrix-pairing form of strain-curvature duality for piecewise-`C²` periodic surfaces. -/
theorem piecewise_strainCurvatureForm_effectiveStrainMatrix_eq_zero
    {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} {dx_m dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hf : IsPiecewiseC2Surface T f)
    (hmem : IsPiecewiseC2MembraneMode T f dx_m)
    (hflex : IsPiecewiseC2FlexureMode T f dx_b χ₁₁ χ₂₂ χ₁₂) :
    strainCurvatureForm (effectiveStrainMatrix f dx_m L₁ L₂)
      (curvatureMatrix χ₁₁ χ₂₂ χ₁₂) = 0 := by
  rw [effectiveStrainMatrix_def, curvatureMatrix_def, strainCurvatureForm_symm2x2]
  exact piecewise_effective_strain_curvature_orthogonality T hf hmem hflex

/-- Weighted raw-strain form of strain-curvature duality for piecewise-`C²` periodic surfaces. -/
theorem piecewise_rawEffective_strain_curvature_weighted_orthogonality
    {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} {dx_m dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hf : IsPiecewiseC2Surface T f)
    (hmem : IsPiecewiseC2MembraneMode T f dx_m)
    (hflex : IsPiecewiseC2FlexureMode T f dx_b χ₁₁ χ₂₂ χ₁₂) :
    (rawEffectiveStrain11 f dx_m L₁ / L₁ ^ 2) * χ₂₂ -
      2 * (rawEffectiveStrain12 f dx_m L₁ L₂ / (L₁ * L₂)) * χ₁₂ +
      (rawEffectiveStrain22 f dx_m L₂ / L₂ ^ 2) * χ₁₁ = 0 := by
  obtain ⟨_, hper_f, _⟩ := (isPiecewiseC2Surface_iff T f).mp hf
  have h := piecewise_effective_strain_curvature_orthogonality T hf hmem hflex
  rw [rawEffectiveStrain11_eq_mul hper_f T.hL₁ dx_m,
    rawEffectiveStrain22_eq_mul hper_f T.hL₂ dx_m,
    rawEffectiveStrain12_eq_mul hper_f T.hL₁ T.hL₂ dx_m]
  have hl1 := T.hL₁.ne'; have hl2 := T.hL₂.ne'
  field_simp [hl1, hl2]; linarith

/-- Unnormalized raw-strain form of strain-curvature duality on square unit cells `[0, L] × [0, L]`
for piecewise-`C²` periodic surfaces. -/
theorem piecewise_rawEffective_strain_curvature_orthogonality_of_eq_periods
    {L : ℝ} (T : PeriodicTiling L L)
    {f : ℝ² → ℝ} {dx_m dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hf : IsPiecewiseC2Surface T f)
    (hmem : IsPiecewiseC2MembraneMode T f dx_m)
    (hflex : IsPiecewiseC2FlexureMode T f dx_b χ₁₁ χ₂₂ χ₁₂) :
    rawEffectiveStrain11 f dx_m L * χ₂₂ - 2 * rawEffectiveStrain12 f dx_m L L * χ₁₂ +
      rawEffectiveStrain22 f dx_m L * χ₁₁ = 0 := by
  have h := piecewise_rawEffective_strain_curvature_weighted_orthogonality T hf hmem hflex
  have hl := T.hL₁.ne'
  have hmul := congrArg (fun t : ℝ ↦ L ^ 2 * t) h
  have hnorm : L ^ 2 * ((rawEffectiveStrain11 f dx_m L / L ^ 2) * χ₂₂ -
      2 * (rawEffectiveStrain12 f dx_m L L / (L * L)) * χ₁₂ +
      (rawEffectiveStrain22 f dx_m L / L ^ 2) * χ₁₁) =
      rawEffectiveStrain11 f dx_m L * χ₂₂ - 2 * rawEffectiveStrain12 f dx_m L L * χ₁₂ +
        rawEffectiveStrain22 f dx_m L * χ₁₁ := by field_simp [hl]
  linarith [hmul, hnorm]

/-- Piecewise-`C²` Poisson's ratio duality for shearless effective membrane modes. -/
theorem piecewise_surface_poissonRatio_duality_of_shearless
    {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} {dx_m dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hf : IsPiecewiseC2Surface T f)
    (hmem : IsPiecewiseC2MembraneMode T f dx_m)
    (hflex : IsPiecewiseC2FlexureMode T f dx_b χ₁₁ χ₂₂ χ₁₂)
    (hE12 : effectiveStrain12 f dx_m L₁ L₂ = 0)
    (hE11 : effectiveStrain11 f dx_m L₁ ≠ 0) (hχ11 : χ₁₁ ≠ 0) :
    effectiveStrain22 f dx_m L₂ / effectiveStrain11 f dx_m L₁ = -(χ₂₂ / χ₁₁) ∧
      inPlanePoissonRatio (effectiveStrain11 f dx_m L₁) (effectiveStrain22 f dx_m L₂) =
        -outOfPlanePoissonRatio χ₁₁ χ₂₂ :=
  poissonRatio_duality_of_shearless
    (piecewise_effective_strain_curvature_orthogonality T hf hmem hflex) hE12 hE11 hχ11

/-- Generalized Poisson's ratio duality in principal strain axes for piecewise-`C²` periodic
surfaces. -/
theorem piecewise_surface_principal_strain_duality
    {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} {dx_m dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hf : IsPiecewiseC2Surface T f)
    (hmem : IsPiecewiseC2MembraneMode T f dx_m)
    (hflex : IsPiecewiseC2FlexureMode T f dx_b χ₁₁ χ₂₂ χ₁₂) :
    ∃ θ : ℝ,
      let E' := (rotMat θ)ᵀ * effectiveStrainMatrix f dx_m L₁ L₂ * rotMat θ
      let χ' := (rotMat θ)ᵀ * curvatureMatrix χ₁₁ χ₂₂ χ₁₂ * rotMat θ
      (E' 0 1 = 0 ∧ E' 1 0 = 0) ∧
        E' 0 0 * χ' 1 1 + E' 1 1 * χ' 0 0 = 0 ∧
        (E' 0 0 ≠ 0 → χ' 0 0 ≠ 0 → E' 1 1 / E' 0 0 = -(χ' 1 1 / χ' 0 0)) :=
  principal_strain_duality
    (effectiveStrainMatrix_isSymm f dx_m L₁ L₂) (curvatureMatrix_isSymm χ₁₁ χ₂₂ χ₁₂)
    (piecewise_strainCurvatureForm_effectiveStrainMatrix_eq_zero T hf hmem hflex)

/-- Auxetic piecewise-`C²` periodic shells bend anticlastically. -/
theorem piecewise_surface_auxetic_det_curvature_neg
    {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} {dx_m dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hf : IsPiecewiseC2Surface T f)
    (hmem : IsPiecewiseC2MembraneMode T f dx_m)
    (hflex : IsPiecewiseC2FlexureMode T f dx_b χ₁₁ χ₂₂ χ₁₂)
    (haux : 0 < (effectiveStrainMatrix f dx_m L₁ L₂).det) :
    (curvatureMatrix χ₁₁ χ₂₂ χ₁₂).det < 0 := by
  have hχ_ne : curvatureMatrix χ₁₁ χ₂₂ χ₁₂ ≠ 0 := by
    obtain ⟨_, _, hne⟩ := (isPiecewiseC2FlexureMode_iff T f dx_b χ₁₁ χ₂₂ χ₁₂).mp hflex
    intro hzero; rcases hne with h11 | h22 | h12
    · exact h11 (by simpa [curvatureMatrix_def] using congrArg (fun M ↦ M 0 0) hzero)
    · exact h22 (by simpa [curvatureMatrix_def] using congrArg (fun M ↦ M 1 1) hzero)
    · exact h12 (by simpa [curvatureMatrix_def] using congrArg (fun M ↦ M 0 1) hzero)
  exact auxetic_det_curvature_neg
    (effectiveStrainMatrix_isSymm f dx_m L₁ L₂) (curvatureMatrix_isSymm χ₁₁ χ₂₂ χ₁₂)
    (piecewise_strainCurvatureForm_effectiveStrainMatrix_eq_zero T hf hmem hflex)
    haux hχ_ne

/-- Anauxetic piecewise-`C²` periodic shells bend synclastically along the principal strain
directions. -/
theorem piecewise_surface_anauxetic_principal_curvatures_pos
    {L₁ L₂ : ℝ} (T : PeriodicTiling L₁ L₂)
    {f : ℝ² → ℝ} {dx_m dx_b : ℝ² → ℝ³} {χ₁₁ χ₂₂ χ₁₂ : ℝ}
    (hf : IsPiecewiseC2Surface T f)
    (hmem : IsPiecewiseC2MembraneMode T f dx_m)
    (hflex : IsPiecewiseC2FlexureMode T f dx_b χ₁₁ χ₂₂ χ₁₂)
    (hanaux : (effectiveStrainMatrix f dx_m L₁ L₂).det < 0) :
    ∃ θ : ℝ,
      let E' := (rotMat θ)ᵀ * effectiveStrainMatrix f dx_m L₁ L₂ * rotMat θ
      let χ' := (rotMat θ)ᵀ * curvatureMatrix χ₁₁ χ₂₂ χ₁₂ * rotMat θ
      (E' 0 1 = 0 ∧ E' 1 0 = 0) ∧ E' 0 0 * E' 1 1 < 0 ∧ 0 ≤ χ' 0 0 * χ' 1 1 ∧
        ((χ' 0 0 ≠ 0 ∨ χ' 1 1 ≠ 0) → 0 < χ' 0 0 * χ' 1 1) := by
  have hE := effectiveStrainMatrix_isSymm f dx_m L₁ L₂
  have hχ := curvatureMatrix_isSymm χ₁₁ χ₂₂ χ₁₂
  have hdual := piecewise_strainCurvatureForm_effectiveStrainMatrix_eq_zero T hf hmem hflex
  obtain ⟨θ, h01, h10⟩ := exists_rotMat_diag hE
  refine ⟨θ, ?_⟩; dsimp only
  have hQ := rotMat_transpose_mul_self θ
  have hE'_prod :
      ((rotMat θ)ᵀ * effectiveStrainMatrix f dx_m L₁ L₂ * rotMat θ) 0 0 *
        ((rotMat θ)ᵀ * effectiveStrainMatrix f dx_m L₁ L₂ * rotMat θ) 1 1 < 0 := by
    have hdet :
        ((rotMat θ)ᵀ * effectiveStrainMatrix f dx_m L₁ L₂ * rotMat θ).det =
          ((rotMat θ)ᵀ * effectiveStrainMatrix f dx_m L₁ L₂ * rotMat θ) 0 0 *
            ((rotMat θ)ᵀ * effectiveStrainMatrix f dx_m L₁ L₂ * rotMat θ) 1 1 := by
      rw [Matrix.det_fin_two, h01]; ring
    linarith [det_conj_of_orth hQ (E := effectiveStrainMatrix f dx_m L₁ L₂)]
  have hdual' :
      ((rotMat θ)ᵀ * effectiveStrainMatrix f dx_m L₁ L₂ * rotMat θ) 0 0 *
          ((rotMat θ)ᵀ * curvatureMatrix χ₁₁ χ₂₂ χ₁₂ * rotMat θ) 1 1 +
        ((rotMat θ)ᵀ * effectiveStrainMatrix f dx_m L₁ L₂ * rotMat θ) 1 1 *
          ((rotMat θ)ᵀ * curvatureMatrix χ₁₁ χ₂₂ χ₁₂ * rotMat θ) 0 0 = 0 := by
    have h := strainCurvatureForm_conj_of_orth hE hχ hQ
    rw [hdual] at h; rw [strainCurvatureForm_def, h01] at h; linarith
  exact ⟨⟨h01, h10⟩, hE'_prod, anauxetic_principal_curvatures_nonneg hE'_prod hdual',
    fun hne ↦ anauxetic_principal_curvatures_pos hE'_prod hdual' hne⟩

end

end Papers.arxiv_2511_00223

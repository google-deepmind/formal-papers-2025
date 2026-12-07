module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Nedeljkov, Sanja Ružičić,
   "Spherically symmetric collapsing solution in the form of shadow wave", arXiv:2508.12492,
   https://arxiv.org/abs/2508.12492. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_12492.SelfSimilarReduction

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Global Existence for the Viscous Self-Similar Collapse ODE System

Constructive Picard–Lindelöf global existence on `[ε, ∞)` for the coupled viscous self-similar
gravitational collapse ODE system of Nedeljkov and Ružičić
(`arXiv:2508.12492v1`, `Gravitational_collapse_HE_v2.tex` Section 3, lines 587–675 and 886–914):

1. **A priori compact trapping box on arbitrary `[ε, T]`**:
   - First-order state `x = (R, W, W') : Fin 3 → ℝ` and vector field `ssVF A y x`.
   - Positivity `R(y) > 0` via the mass-conservation integrating factor, simultaneous barrier
     `W(y) < -1/3` and `H(y) = W'(y) y + 3 W(y) + 1 < 0` under `0 < d₁ ≤ (2/3) ε`, strict
     monotonicity `R'(y) < 0`, and strict barrier `0 < -2 W(y) - R(y)` on `(ε, T]`.
   - Exact cancellation of `(W'(y) y)²` in the logarithmic derivative `(W' / W)'`, yielding a
     linear upper bound on `W'(y) / W(y)` and explicit finite-horizon bounds on `|W(y)|` and
     `|W'(y)|` for all `A ∈ [0, 1]`.
2. **Global continuation on `[ε, ∞)` and classical radial Navier–Stokes–Poisson pushforward**:
   - Uniform `IsPicardLindelof` bounds on compact convex enlargements of the trapping box and
     exact unit-step gluing across `[ε - δ₀, ε + k]` (`k : ℕ`).
   - Global ODE existence `exists_global_selfSimilar_collapse_ode` on `Set.Ici eps` with joint
     satisfaction of all collapse initial conditions and global monotonicity/barrier bounds.
   - Spacetime pushforward `exists_selfSimilar_radialNSP_collapse_sol` and
     `exists_selfSimilar_radSys_collapse_sol` yielding classical radial Navier–Stokes–Poisson
     solutions on `{ (r, t) | 0 < t ∧ ε t ≤ r }` for both `A = 0` and `A = 1`, plus concrete
     non-vacuity `exists_global_collapse_ode_nonvacuous`.

## Main declarations

- `Papers.arxiv_2508_12492.exists_global_selfSimilar_collapse_ode`
- `Papers.arxiv_2508_12492.exists_selfSimilar_radialNSP_collapse_sol`
- `Papers.arxiv_2508_12492.exists_selfSimilar_radSys_collapse_sol`
- `Papers.arxiv_2508_12492.exists_global_collapse_ode_nonvacuous`

## Source correspondence

Corresponds to `Gravitational_collapse_HE_v2.tex`:
- Section 3:
  `exists_global_selfSimilar_collapse_ode`, `exists_selfSimilar_radialNSP_collapse_sol`,
  `exists_selfSimilar_radSys_collapse_sol`.
- Section 3.2 (`\label{thm:main_anl}` joint hypothesis inhabitation for `A ∈ {0, 1}`):
  `exists_global_collapse_ode_nonvacuous`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_12492

open Filter MeasureTheory Topology
open scoped NNReal

section TrapBoxAndVectorField

/-- First-order ODE vector field on `Fin 3 → ℝ` for state `x = (R, W, W')`. -/
private def ssVF (A y : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => -(x 0 / (x 1 * y)) * (x 2 * y + 3 * x 1 + 1)
  | 1 => x 2
  | 2 => (1 / 2) * x 1 * (x 2 * y + x 1 + 1 - x 0) +
      ((x 2 * y + 1) ^ 2 + 4 * x 1 + 3 * x 1 ^ 2 -
        (A / 2) * (x 2 * y + 3 * x 1 + 1)) / (x 1 * y ^ 2)

/-- Initial state `(R(ε), W(ε), W'(ε))` at `y = ε`. -/
private def ssXInit (eps vTilde vTilde1 d1 : ℝ) : Fin 3 → ℝ
  | 0 => d1 / eps
  | 1 => vTilde - 1
  | 2 => (vTilde1 - vTilde) / eps

private def ssQBound (eps vTilde vTilde1 B : ℝ) : ℝ :=
  ((vTilde1 - vTilde) / eps) / (vTilde - 1) + 1 + (1 / 3 + 12 / eps ^ 2) * (B - eps)

private def ssWMax (eps vTilde vTilde1 B : ℝ) : ℝ :=
  (1 - vTilde) * Real.exp (ssQBound eps vTilde vTilde1 B * (B - eps))

private def ssDMax (eps vTilde vTilde1 B : ℝ) : ℝ :=
  ssQBound eps vTilde vTilde1 B * ssWMax eps vTilde vTilde1 B +
    3 * ssWMax eps vTilde vTilde1 B / eps

private def InTrapBox (eps vTilde vTilde1 d1 B : ℝ) (x : Fin 3 → ℝ) : Prop :=
  0 ≤ x 0 ∧ x 0 ≤ d1 / eps ∧
    -ssWMax eps vTilde vTilde1 B ≤ x 1 ∧ x 1 ≤ -1 / 3 ∧
    |x 2| ≤ ssDMax eps vTilde vTilde1 B

private def EnlargedBox (eps vTilde vTilde1 d1 B : ℝ) : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ fun i : Fin 3 ↦
    match i with
    | 0 => Set.Icc (-1 / 6) (d1 / eps + 1 / 6)
    | 1 => Set.Icc (-ssWMax eps vTilde vTilde1 B - 1 / 6) (-1 / 6)
    | 2 => Set.Icc (-ssDMax eps vTilde vTilde1 B - 1 / 6) (ssDMax eps vTilde vTilde1 B + 1 / 6)

private lemma ssVF_residuals {A y : ℝ} {x : Fin 3 → ℝ} (hy : y ≠ 0) (hw : x 1 ≠ 0) :
    ssODEMassRes y (x 0) (ssVF A y x 0) (x 1) (x 2) = 0 ∧
      ssODEMomRes A y (x 0) (x 1) (x 2) (ssVF A y x 2) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [ssODEMassRes_def]
    dsimp [ssVF]
    field_simp [hy, hw]
    ring
  · rw [ssODEMomRes_def]
    dsimp [ssVF]
    field_simp [hy, hw]
    ring

private lemma left_deriv_nonneg_of_le {f : ℝ → ℝ} {a b f' : ℝ} (hab : a < b)
    (hf : HasDerivWithinAt f f' (Set.Icc a b) b) (hle : ∀ y ∈ Set.Ico a b, f y ≤ f b) :
    0 ≤ f' := by
  have hmem : Set.Icc a b ∈ 𝓝[<] b := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hab)] with y hy1 hy2
    exact ⟨hy2.le, le_of_lt hy1⟩
  have hlt : HasDerivWithinAt f f' (Set.Iio b) b := hf.mono_of_mem_nhdsWithin hmem
  have htend : Tendsto (slope f b) (𝓝[<] b) (𝓝 f') :=
    (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hlt
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hab)] with y hy1 hy2
  rw [slope_def_field]
  have hnum : f y - f b ≤ 0 := sub_nonpos.mpr (hle y ⟨hy2.le, hy1⟩)
  have hden : y - b < 0 := sub_neg.mpr hy1
  exact div_nonneg_of_nonpos hnum hden.le

private lemma sInf_mem_of_closed_pred {P : ℝ → Prop} {a b : ℝ} {S : Set ℝ}
    (hS_def : S = {y ∈ Set.Icc a b | P y}) (hS_ne : S.Nonempty)
    (hopen_compl : ∀ y ∈ Set.Icc a b, ¬ P y → ∀ᶠ z in 𝓝[Set.Icc a b] y, ¬ P z) :
    sInf S ∈ S := by
  subst hS_def
  have hS_bdd : BddBelow {y ∈ Set.Icc a b | P y} := ⟨a, fun _ hy ↦ hy.1.1⟩
  obtain ⟨y₀, hy₀⟩ := id hS_ne
  have hInf_Icc : sInf {y ∈ Set.Icc a b | P y} ∈ Set.Icc a b :=
    ⟨le_csInf hS_ne fun _ hy ↦ hy.1.1, (csInf_le hS_bdd hy₀).trans hy₀.1.2⟩
  by_contra hnot
  have hnotP : ¬ P (sInf {y ∈ Set.Icc a b | P y}) := fun hP ↦ hnot ⟨hInf_Icc, hP⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hopen_compl (sInf {y ∈ Set.Icc a b | P y}) hInf_Icc hnotP)
  obtain ⟨z, hzS, hz_lt⟩ :=
    exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right (sInf {y ∈ Set.Icc a b | P y}) hδ)
  have hz_ge : sInf {y ∈ Set.Icc a b | P y} ≤ z := csInf_le hS_bdd hzS
  have hz_in : z ∈ Metric.ball (sInf {y ∈ Set.Icc a b | P y}) δ ∩ Set.Icc a b :=
    ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz_ge)]; linarith,
      hzS.1⟩
  exact hball hz_in hzS.2

private lemma R_pos_on_Icc {A t₀ t₁ : ℝ} {α : ℝ → Fin 3 → ℝ} (ht₀ : 0 < t₀) (hle : t₀ ≤ t₁)
    (hW : ∀ y ∈ Set.Icc t₀ t₁, α y 1 < 0)
    (hD : ∀ y ∈ Set.Icc t₀ t₁, HasDerivWithinAt α (ssVF A y (α y)) (Set.Icc t₀ t₁) y)
    {yref : ℝ} (hyref : yref ∈ Set.Icc t₀ t₁) (hRref : 0 < α yref 0) :
    ∀ y ∈ Set.Icc t₀ t₁, 0 < α y 0 := by
  rcases hle.eq_or_lt with rfl | hlt
  · intro y hy
    have hy_eq : y = t₀ := le_antisymm hy.2 hy.1
    have href_eq : yref = t₀ := le_antisymm hyref.2 hyref.1
    rwa [hy_eq, ← href_eq]
  have hC : ContinuousOn α (Set.Icc t₀ t₁) := HasDerivWithinAt.continuousOn hD
  have hC0 : ContinuousOn (fun y ↦ α y 0) (Set.Icc t₀ t₁) :=
    (continuous_apply 0).comp_continuousOn hC
  have hC1 : ContinuousOn (fun y ↦ α y 1) (Set.Icc t₀ t₁) :=
    (continuous_apply 1).comp_continuousOn hC
  have hC2 : ContinuousOn (fun y ↦ α y 2) (Set.Icc t₀ t₁) :=
    (continuous_apply 2).comp_continuousOn hC
  let p : ℝ → ℝ := fun y ↦ (α y 2 * y + 3 * α y 1 + 1) / (α y 1 * y)
  have hp_cont : ContinuousOn p (Set.Icc t₀ t₁) :=
    (((hC2.mul continuousOn_id).add (continuousOn_const.mul hC1)).add continuousOn_const).div
      (hC1.mul continuousOn_id) fun y hy ↦ mul_ne_zero (hW y hy).ne (ht₀.trans_le hy.1).ne'
  let q : ℝ → ℝ := fun y ↦ p (Set.projIcc t₀ t₁ hle y)
  have hq_cont : Continuous q :=
    hp_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun _ ↦ Subtype.coe_prop _
  let P : ℝ → ℝ := fun y ↦ ∫ s in yref..y, q s
  have hP_deriv : ∀ y ∈ Set.Icc t₀ t₁, HasDerivAt P (p y) y := fun y hy ↦ by
    have hint : HasDerivAt P (q y) y := intervalIntegral.integral_hasDerivAt_right
      (hq_cont.intervalIntegrable yref y) (hq_cont.stronglyMeasurableAtFilter volume (𝓝 y))
      hq_cont.continuousAt
    rwa [show q y = p y by dsimp [q]; rw [Set.projIcc_of_mem hle hy]] at hint
  let F : ℝ → ℝ := fun y ↦ α y 0 * Real.exp (P y)
  have hF_cont : ContinuousOn F (Set.Icc t₀ t₁) :=
    hC0.mul ((Real.continuous_exp.comp
      (intervalIntegral.continuous_primitive (fun a b ↦ hq_cont.intervalIntegrable a b)
        yref)).continuousOn)
  have hF_deriv : ∀ y ∈ Set.Ioo t₀ t₁, HasDerivAt F 0 y := fun y hy ↦ by
    have hyI : y ∈ Set.Icc t₀ t₁ := Set.Ioo_subset_Icc_self hy
    have hD0 : HasDerivAt (fun s ↦ α s 0) (ssVF A y (α y) 0) y :=
      ((hasDerivWithinAt_pi.mp (hD y hyI) 0).hasDerivAt (Icc_mem_nhds hy.1 hy.2))
    refine (hD0.mul (hP_deriv y hyI).exp).congr_deriv ?_
    have hw_ne : α y 1 ≠ 0 := (hW y hyI).ne
    have hy_ne : y ≠ 0 := (ht₀.trans hy.1).ne'
    dsimp [ssVF, p]
    field_simp [hw_ne, hy_ne]
    ring
  intro y hy
  have hF_eq : F y = F yref := by
    rcases lt_trichotomy y yref with hy_lt | rfl | hy_gt
    · obtain ⟨c, _, hsl⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hy_lt
        (hF_cont.mono (Set.Icc_subset_Icc hy.1 hyref.2))
        fun z hz ↦ hF_deriv z ⟨hy.1.trans_lt hz.1, hz.2.trans_le hyref.2⟩
      have h0 : F yref - F y = 0 :=
        (div_eq_zero_iff.mp hsl.symm).resolve_right (sub_ne_zero.mpr hy_lt.ne')
      linarith
    · rfl
    · obtain ⟨c, _, hsl⟩ := exists_hasDerivAt_eq_slope F (fun _ ↦ 0) hy_gt
        (hF_cont.mono (Set.Icc_subset_Icc hyref.1 hy.2))
        fun z hz ↦ hF_deriv z ⟨hyref.1.trans_lt hz.1, hz.2.trans_le hy.2⟩
      have h0 : F y - F yref = 0 :=
        (div_eq_zero_iff.mp hsl.symm).resolve_right (sub_ne_zero.mpr hy_gt.ne')
      linarith
  have hFy_pos : 0 < F y := by
    rw [hF_eq]
    dsimp [F, P]
    rw [intervalIntegral.integral_same, Real.exp_zero, mul_one]
    exact hRref
  exact (mul_pos_iff_of_pos_right (Real.exp_pos (P y))).mp hFy_pos

private lemma barrier_and_H_neg_on_Icc {A eps vTilde vTilde1 d1 T : ℝ} {α : ℝ → Fin 3 → ℝ}
    (heps : 0 < eps) (hv : vTilde < 0) (hv1 : vTilde1 < vTilde)
    (hd1_pos : 0 < d1) (hd1_le : d1 ≤ (2 / 3) * eps) (hT : eps ≤ T)
    (hInit : α eps = ssXInit eps vTilde vTilde1 d1)
    (hW : ∀ y ∈ Set.Icc eps T, α y 1 < 0)
    (hD : ∀ y ∈ Set.Icc eps T, HasDerivWithinAt α (ssVF A y (α y)) (Set.Icc eps T) y) :
    ∀ y ∈ Set.Icc eps T,
      0 < α y 0 ∧ α y 0 ≤ d1 / eps ∧
        α y 1 < -1 / 3 ∧
        α y 2 * y + 3 * α y 1 + 1 < 0 ∧
        ssVF A y (α y) 0 < 0 ∧
        (eps < y → α y 0 < 2 / 3 ∧ 0 < -2 * α y 1 - α y 0) := by
  have hReps_eq : α eps 0 = d1 / eps := by rw [hInit]; rfl
  have hWeps_eq : α eps 1 = vTilde - 1 := by rw [hInit]; rfl
  have hW'eps_eq : α eps 2 = (vTilde1 - vTilde) / eps := by rw [hInit]; rfl
  have hR_pos : ∀ y ∈ Set.Icc eps T, 0 < α y 0 :=
    R_pos_on_Icc heps hT hW hD ⟨le_rfl, hT⟩ (by rw [hReps_eq]; exact div_pos hd1_pos heps)
  have hd1_div_le : d1 / eps ≤ 2 / 3 := (div_le_iff₀ heps).mpr (by linarith)
  have hC : ContinuousOn α (Set.Icc eps T) := HasDerivWithinAt.continuousOn hD
  have hC0 : ContinuousOn (fun y ↦ α y 0) (Set.Icc eps T) :=
    (continuous_apply 0).comp_continuousOn hC
  have hC1 : ContinuousOn (fun y ↦ α y 1) (Set.Icc eps T) :=
    (continuous_apply 1).comp_continuousOn hC
  have hC2 : ContinuousOn (fun y ↦ α y 2) (Set.Icc eps T) :=
    (continuous_apply 2).comp_continuousOn hC
  let H : ℝ → ℝ := fun y ↦ α y 2 * y + 3 * α y 1 + 1
  have hCH : ContinuousOn H (Set.Icc eps T) :=
    ((hC2.mul continuousOn_id).add (continuousOn_const.mul hC1)).add continuousOn_const
  have hHeps_neg : H eps < 0 := by
    dsimp [H]
    rw [hW'eps_eq, hWeps_eq, div_mul_cancel₀ _ heps.ne']
    linarith
  have hR'_neg_of_H : ∀ y ∈ Set.Icc eps T, H y < 0 → ssVF A y (α y) 0 < 0 := by
    intro y hy hHy
    have hy_pos : 0 < y := heps.trans_le hy.1
    have hden_neg : α y 1 * y < 0 := mul_neg_of_neg_of_pos (hW y hy) hy_pos
    have hfrac_pos : 0 < -(α y 0 / (α y 1 * y)) :=
      neg_pos.mpr (div_neg_of_pos_of_neg (hR_pos y hy) hden_neg)
    dsimp [ssVF]
    exact mul_neg_of_pos_of_neg hfrac_pos hHy
  have hR_lt_of_H : ∀ b ∈ Set.Icc eps T, eps < b → (∀ y ∈ Set.Ioo eps b, H y < 0) →
      α b 0 < d1 / eps := by
    intro b hb heb hH_oo
    obtain ⟨c, hc, hsl⟩ := exists_hasDerivAt_eq_slope (fun y ↦ α y 0)
      (fun y ↦ ssVF A y (α y) 0) heb (hC0.mono (Set.Icc_subset_Icc_right hb.2))
      fun y hy ↦ (hasDerivWithinAt_pi.mp (hD y ⟨hy.1.le, hy.2.le.trans hb.2⟩) 0).hasDerivAt
        (Icc_mem_nhds hy.1 (hy.2.trans_le hb.2))
    have hc_neg : ssVF A c (α c) 0 < 0 :=
      hR'_neg_of_H c ⟨hc.1.le, hc.2.le.trans hb.2⟩ (hH_oo c hc)
    have hdiff_neg : α b 0 - α eps 0 < 0 := by
      have hpos : 0 < b - eps := sub_pos.mpr heb
      exact (div_neg_iff.mp (hsl ▸ hc_neg)).resolve_left (fun h ↦ by linarith [h.2]) |>.1
    linarith [hReps_eq]
  have hWH : ∀ y ∈ Set.Icc eps T, α y 1 < -1 / 3 ∧ H y < 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨y₀, hy₀I, hy₀_bad⟩ := hnot
    let S : Set ℝ := {y ∈ Set.Icc eps T | -1 / 3 ≤ α y 1 ∨ 0 ≤ H y}
    have hS_ne : S.Nonempty := by
      classical
      exact ⟨y₀, hy₀I, if h1 : α y₀ 1 < -1 / 3 then Or.inr (hy₀_bad h1) else Or.inl (not_lt.mp h1)⟩
    have hyk_mem : sInf S ∈ S := by
      refine sInf_mem_of_closed_pred rfl hS_ne fun z hz hnotP ↦ ?_
      push Not at hnotP
      filter_upwards [(hC1 z hz).eventually (gt_mem_nhds hnotP.1),
        (hCH z hz).eventually (gt_mem_nhds hnotP.2)] with w hw1 hw2
      push Not
      exact ⟨hw1, hw2⟩
    set yk := sInf S
    have hyk_Icc : yk ∈ Set.Icc eps T := hyk_mem.1
    have heps_lt_yk : eps < yk := by
      rcases hyk_Icc.1.eq_or_lt with heq | hlt
      · exfalso
        rcases hyk_mem.2 with h1 | h2
        · rw [← heq, hWeps_eq] at h1; linarith
        · rw [← heq] at h2; linarith
      · exact hlt
    have hS_bdd : BddBelow S := ⟨eps, fun z hz ↦ hz.1.1⟩
    have hbefore : ∀ z ∈ Set.Ico eps yk, α z 1 < -1 / 3 ∧ H z < 0 := by
      intro z hz
      by_contra hbad
      push Not at hbad
      classical
      have hzS : z ∈ S := ⟨⟨hz.1, hz.2.le.trans hyk_Icc.2⟩,
        if h1 : α z 1 < -1 / 3 then Or.inr (hbad h1) else Or.inl (not_lt.mp h1)⟩
      exact (not_le_of_gt hz.2) (csInf_le hS_bdd hzS)
    have hR_yk_lt : α yk 0 < 2 / 3 :=
      (hR_lt_of_H yk hyk_Icc heps_lt_yk fun z hz ↦ (hbefore z ⟨hz.1.le, hz.2⟩).2).trans_le
        hd1_div_le
    let G : ℝ → ℝ := fun z ↦ z ^ 3 * (α z 1 + 1 / 3)
    have hCG : ContinuousOn G (Set.Icc eps yk) :=
      (continuousOn_id.pow 3).mul ((hC1.mono (Set.Icc_subset_Icc_right hyk_Icc.2)).add
        continuousOn_const)
    obtain ⟨c, hc, hslG⟩ := exists_hasDerivAt_eq_slope G (fun z ↦ z ^ 2 * H z) heps_lt_yk hCG
      fun z hz ↦ by
        have hD1 : HasDerivAt (fun s ↦ α s 1) (α z 2) z :=
          (hasDerivWithinAt_pi.mp (hD z ⟨hz.1.le, hz.2.le.trans hyk_Icc.2⟩) 1).hasDerivAt
            (Icc_mem_nhds hz.1 (hz.2.trans_le hyk_Icc.2))
        have hcube : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * z ^ 2) z := by
          simpa using hasDerivAt_pow 3 z
        refine (hcube.mul (hD1.add_const (1 / 3))).congr_deriv ?_
        dsimp [H]
        ring
    have hc_pos : 0 < c := heps.trans hc.1
    have hG'_neg : c ^ 2 * H c < 0 :=
      mul_neg_of_pos_of_neg (pow_pos hc_pos 2) (hbefore c ⟨hc.1.le, hc.2⟩).2
    have hG_diff_neg : G yk - G eps < 0 :=
      (div_neg_iff.mp (hslG ▸ hG'_neg)).resolve_left
        (fun h ↦ by linarith [h.2, heps_lt_yk]) |>.1
    have hGeps_neg : G eps < 0 := by
      dsimp [G]
      rw [hWeps_eq]
      exact mul_neg_of_pos_of_neg (pow_pos heps 3) (by linarith)
    have hGyk_neg : G yk < 0 := by linarith
    have hyk_pos : 0 < yk := heps.trans heps_lt_yk
    have hW_yk_lt : α yk 1 < -1 / 3 := by
      dsimp [G] at hGyk_neg
      have h1 : α yk 1 + 1 / 3 < 0 :=
        (mul_neg_iff.mp hGyk_neg).resolve_right
          (fun h ↦ by linarith [h.1, pow_pos hyk_pos 3]) |>.2
      linarith
    have hH_yk_nonneg : 0 ≤ H yk := hyk_mem.2.resolve_left (not_le.mpr hW_yk_lt)
    have hH_yk_nonpos : H yk ≤ 0 := by
      by_contra hpos
      push Not at hpos
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp
        ((hCH yk hyk_Icc).eventually (lt_mem_nhds hpos))
      set zm := max eps (yk - δ / 2)
      have hzm_Ico : zm ∈ Set.Ico eps yk := ⟨le_max_left _ _, max_lt heps_lt_yk (by linarith)⟩
      have hzm_ball : zm ∈ Metric.ball yk δ ∩ Set.Icc eps T :=
        ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hzm_Ico.2)]
          linarith [le_max_right eps (yk - δ / 2)],
          ⟨hzm_Ico.1, hzm_Ico.2.le.trans hyk_Icc.2⟩⟩
      have hHzm_pos : 0 < H zm := hball hzm_ball
      linarith [(hbefore zm hzm_Ico).2]
    have hH_yk_zero : H yk = 0 := le_antisymm hH_yk_nonpos hH_yk_nonneg
    have hD1_yk : HasDerivWithinAt (fun s ↦ α s 1) (α yk 2) (Set.Icc eps yk) yk :=
      (hasDerivWithinAt_pi.mp (hD yk hyk_Icc) 1).mono (Set.Icc_subset_Icc_right hyk_Icc.2)
    have hD2_yk : HasDerivWithinAt (fun s ↦ α s 2) (ssVF A yk (α yk) 2) (Set.Icc eps yk) yk :=
      (hasDerivWithinAt_pi.mp (hD yk hyk_Icc) 2).mono (Set.Icc_subset_Icc_right hyk_Icc.2)
    have hDH_yk : HasDerivWithinAt H
        ((1 / 2) * α yk 1 * yk * (-2 * α yk 1 - α yk 0)) (Set.Icc eps yk) yk := by
      have hprod := hD2_yk.mul (hasDerivWithinAt_id yk (Set.Icc eps yk))
      refine ((hprod.add (hD1_yk.const_mul 3)).add_const 1).congr_deriv ?_
      have hWy_ne : α yk 1 ≠ 0 := (hW yk hyk_Icc).ne
      have hy_ne : yk ≠ 0 := hyk_pos.ne'
      have hH0 : α yk 2 * yk + 3 * α yk 1 + 1 = 0 := hH_yk_zero
      dsimp [ssVF]
      field_simp [hWy_ne, hy_ne]
      linear_combination
        ((α yk 1 * yk) ^ 2 + 2 * (α yk 2 * yk + 3 * α yk 1 + 1) - 4 * α yk 1 - A) * hH0
    have hH'_nonneg : 0 ≤ (1 / 2) * α yk 1 * yk * (-2 * α yk 1 - α yk 0) :=
      left_deriv_nonneg_of_le heps_lt_yk hDH_yk fun z hz ↦ by
        rw [hH_yk_zero]
        exact (hbefore z hz).2.le
    have hbar_pos : 0 < -2 * α yk 1 - α yk 0 := by linarith
    have hpref_neg : (1 / 2) * α yk 1 * yk < 0 := by nlinarith [hW_yk_lt, hyk_pos]
    have hH'_neg : (1 / 2) * α yk 1 * yk * (-2 * α yk 1 - α yk 0) < 0 :=
      mul_neg_of_neg_of_pos hpref_neg hbar_pos
    linarith
  intro y hy
  obtain ⟨hWy_lt, hHy_lt⟩ := hWH y hy
  have hR'_lt : ssVF A y (α y) 0 < 0 := hR'_neg_of_H y hy hHy_lt
  have hRy_le : α y 0 ≤ d1 / eps := by
    rcases hy.1.eq_or_lt with rfl | hgt
    · exact hReps_eq.le
    · exact (hR_lt_of_H y hy hgt fun z hz ↦ (hWH z ⟨hz.1.le, hz.2.le.trans hy.2⟩).2).le
  refine ⟨hR_pos y hy, hRy_le, hWy_lt, hHy_lt, hR'_lt, fun hgt ↦ ?_⟩
  have hRy_lt : α y 0 < 2 / 3 :=
    (hR_lt_of_H y hy hgt fun z hz ↦ (hWH z ⟨hz.1.le, hz.2.le.trans hy.2⟩).2).trans_le hd1_div_le
  exact ⟨hRy_lt, by linarith⟩

private lemma trapBox_on_Icc {A eps vTilde vTilde1 d1 T B : ℝ} {α : ℝ → Fin 3 → ℝ}
    (hA : A ∈ Set.Icc (0 : ℝ) 1) (heps : 0 < eps) (hv : vTilde < 0) (hv1 : vTilde1 < vTilde)
    (hd1_pos : 0 < d1) (hd1_le : d1 ≤ (2 / 3) * eps) (hT : eps ≤ T) (hTB : T ≤ B)
    (hInit : α eps = ssXInit eps vTilde vTilde1 d1)
    (hW : ∀ y ∈ Set.Icc eps T, α y 1 < 0)
    (hD : ∀ y ∈ Set.Icc eps T, HasDerivWithinAt α (ssVF A y (α y)) (Set.Icc eps T) y) :
    ∀ y ∈ Set.Icc eps T, InTrapBox eps vTilde vTilde1 d1 B (α y) := by
  have hBar := barrier_and_H_neg_on_Icc heps hv hv1 hd1_pos hd1_le hT hInit hW hD
  have hC : ContinuousOn α (Set.Icc eps T) := HasDerivWithinAt.continuousOn hD
  have hC1 : ContinuousOn (fun y ↦ α y 1) (Set.Icc eps T) :=
    (continuous_apply 1).comp_continuousOn hC
  have hC2 : ContinuousOn (fun y ↦ α y 2) (Set.Icc eps T) :=
    (continuous_apply 2).comp_continuousOn hC
  let q : ℝ → ℝ := fun y ↦ α y 2 / α y 1
  have hCq : ContinuousOn q (Set.Icc eps T) :=
    hC2.div hC1 fun y hy ↦ (hW y hy).ne
  set C₀ : ℝ := 1 / 3 + 12 / eps ^ 2
  have hC₀_pos : 0 < C₀ := by positivity
  set q₀ : ℝ := ((vTilde1 - vTilde) / eps) / (vTilde - 1)
  have hq₀_pos : 0 < q₀ :=
    div_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by linarith) heps) (by linarith)
  let Q : ℝ → ℝ := fun y ↦ (q₀ + 1) + C₀ * (y - eps)
  have hCQ : ContinuousOn Q (Set.Icc eps T) := by fun_prop
  have hq_eps : q eps = q₀ := by
    dsimp [q]
    rw [hInit]
    rfl
  have hq_lt_Q : ∀ y ∈ Set.Icc eps T, q y < Q y := by
    by_contra hnot
    push Not at hnot
    obtain ⟨y₀, hy₀I, hy₀_ge⟩ := hnot
    let S : Set ℝ := {y ∈ Set.Icc eps T | Q y ≤ q y}
    have hS_ne : S.Nonempty := ⟨y₀, hy₀I, hy₀_ge⟩
    have hyc_mem : sInf S ∈ S := by
      refine sInf_mem_of_closed_pred rfl hS_ne fun z hz hnotP ↦ ?_
      rw [not_le] at hnotP
      filter_upwards [((hCq.sub hCQ) z hz).eventually (gt_mem_nhds (sub_neg.mpr hnotP))] with w hw
      exact not_le.mpr (sub_neg.mp hw)
    set yc := sInf S
    have hyc_Icc : yc ∈ Set.Icc eps T := hyc_mem.1
    have heps_lt_yc : eps < yc := by
      rcases hyc_Icc.1.eq_or_lt with heq | hlt
      · exfalso
        have h1 : Q eps ≤ q eps := by simpa [← heq] using hyc_mem.2
        dsimp [Q] at h1
        linarith [hq_eps]
      · exact hlt
    have hS_bdd : BddBelow S := ⟨eps, fun z hz ↦ hz.1.1⟩
    have hbefore : ∀ z ∈ Set.Ico eps yc, q z < Q z := by
      intro z hz
      by_contra hge
      exact (not_le_of_gt hz.2) (csInf_le hS_bdd ⟨⟨hz.1, hz.2.le.trans hyc_Icc.2⟩, not_lt.mp hge⟩)
    have hQyc_pos : 0 < Q yc := by
      dsimp [Q]
      nlinarith [hyc_Icc.1, hC₀_pos, hq₀_pos]
    have hqyc_nonneg : 0 ≤ q yc := hQyc_pos.le.trans hyc_mem.2
    obtain ⟨hRyc_pos, _, hWyc_lt, _, _, _⟩ := hBar yc hyc_Icc
    have hWyc_neg : α yc 1 < 0 := hW yc hyc_Icc
    have hyc_pos : 0 < yc := heps.trans heps_lt_yc
    have hD1_yc : HasDerivWithinAt (fun s ↦ α s 1) (α yc 2) (Set.Icc eps yc) yc :=
      (hasDerivWithinAt_pi.mp (hD yc hyc_Icc) 1).mono (Set.Icc_subset_Icc_right hyc_Icc.2)
    have hD2_yc : HasDerivWithinAt (fun s ↦ α s 2) (ssVF A yc (α yc) 2) (Set.Icc eps yc) yc :=
      (hasDerivWithinAt_pi.mp (hD yc hyc_Icc) 2).mono (Set.Icc_subset_Icc_right hyc_Icc.2)
    set q'yc : ℝ := (ssVF A yc (α yc) 2 * α yc 1 - α yc 2 * α yc 2) / (α yc 1) ^ 2
    have hDq_yc : HasDerivWithinAt q q'yc (Set.Icc eps yc) yc := hD2_yc.div hD1_yc hWyc_neg.ne
    have hDQ_yc : HasDerivWithinAt Q C₀ (Set.Icc eps yc) yc := by
      have hid := (hasDerivWithinAt_id yc (Set.Icc eps yc)).sub_const eps
      simpa [Q] using (hid.const_mul C₀).const_add (q₀ + 1)
    have hDdiff : HasDerivWithinAt (fun s ↦ q s - Q s) (q'yc - C₀) (Set.Icc eps yc) yc :=
      hDq_yc.sub hDQ_yc
    have hdiff_nonneg : 0 ≤ q'yc - C₀ :=
      left_deriv_nonneg_of_le heps_lt_yc hDdiff fun z hz ↦ by
        have h1 : q z - Q z < 0 := sub_neg.mpr (hbefore z hz)
        have h2 : 0 ≤ q yc - Q yc := sub_nonneg.mpr hyc_mem.2
        linarith
    have hq'_id : q'yc = (1 / 2) * (α yc 2 * yc + α yc 1 + 1 - α yc 0) +
        ((2 - A / 2) * (α yc 2 * yc) + (4 - 3 * A / 2) * α yc 1 +
          (1 - A / 2) + 3 * (α yc 1) ^ 2) / ((α yc 1) ^ 2 * yc ^ 2) := by
      dsimp [q'yc, ssVF]
      field_simp [hWyc_neg.ne, hyc_pos.ne']
      ring
    have hW'yc_nonpos : α yc 2 ≤ 0 := by
      have hmul : α yc 2 = q yc * α yc 1 := by dsimp [q]; exact (div_mul_cancel₀ _ hWyc_neg.ne).symm
      rw [hmul]
      exact mul_nonpos_of_nonneg_of_nonpos hqyc_nonneg hWyc_neg.le
    have hW'y_nonpos : α yc 2 * yc ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hW'yc_nonpos hyc_pos.le
    have ht1 : (1 / 2) * (α yc 2 * yc + α yc 1 + 1 - α yc 0) < 1 / 3 := by linarith
    have hnum_lt : (2 - A / 2) * (α yc 2 * yc) + (4 - 3 * A / 2) * α yc 1 +
        (1 - A / 2) + 3 * (α yc 1) ^ 2 < 12 * (α yc 1) ^ 2 := by
      have hsq : 1 < 9 * (α yc 1) ^ 2 := by nlinarith [hWyc_lt]
      have hp1 : (2 - A / 2) * (α yc 2 * yc) ≤ 0 := by nlinarith [hA.2, hW'y_nonpos]
      have hp2 : (4 - 3 * A / 2) * α yc 1 < 0 := by nlinarith [hA.2, hWyc_lt]
      linarith [hA.1]
    have hden_pos : 0 < (α yc 1) ^ 2 * yc ^ 2 :=
      mul_pos (sq_pos_of_ne_zero hWyc_neg.ne) (sq_pos_of_pos hyc_pos)
    have ht2 : ((2 - A / 2) * (α yc 2 * yc) + (4 - 3 * A / 2) * α yc 1 +
        (1 - A / 2) + 3 * (α yc 1) ^ 2) / ((α yc 1) ^ 2 * yc ^ 2) ≤ 12 / eps ^ 2 := by
      have h1 : ((2 - A / 2) * (α yc 2 * yc) + (4 - 3 * A / 2) * α yc 1 +
          (1 - A / 2) + 3 * (α yc 1) ^ 2) / ((α yc 1) ^ 2 * yc ^ 2) ≤
          (12 * (α yc 1) ^ 2) / ((α yc 1) ^ 2 * yc ^ 2) :=
        (div_le_div_iff_of_pos_right hden_pos).mpr hnum_lt.le
      have h2 : (12 * (α yc 1) ^ 2) / ((α yc 1) ^ 2 * yc ^ 2) = 12 / yc ^ 2 := by
        field_simp [hWyc_neg.ne, hyc_pos.ne']
      have h3 : 12 / yc ^ 2 ≤ 12 / eps ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos heps)
          (pow_le_pow_left₀ heps.le hyc_Icc.1 2)
      linarith
    have hq'_lt : q'yc < C₀ := by
      rw [hq'_id]
      dsimp [C₀]
      linarith
    linarith
  set QB : ℝ := ssQBound eps vTilde vTilde1 B
  have hB_ge : eps ≤ B := hT.trans hTB
  have hQB_eq : QB = q₀ + 1 + C₀ * (B - eps) := rfl
  have hQB_pos : 0 < QB := by
    rw [hQB_eq]
    nlinarith [hq₀_pos, hC₀_pos, hB_ge]
  have hq_le_QB : ∀ y ∈ Set.Icc eps T, q y ≤ QB := fun y hy ↦ by
    refine (hq_lt_Q y hy).le.trans ?_
    have hQ_eq : Q y = q₀ + 1 + C₀ * (y - eps) := rfl
    rw [hQ_eq, hQB_eq]
    nlinarith [hy.2, hTB, hC₀_pos]
  have hW'_ge : ∀ y ∈ Set.Icc eps T, QB * α y 1 ≤ α y 2 := fun y hy ↦ by
    have hWy_neg : α y 1 < 0 := hW y hy
    have h1 := hq_le_QB y hy
    dsimp [q] at h1
    exact (div_le_iff_of_neg hWy_neg).mp h1
  let M : ℝ → ℝ := fun y ↦ Real.exp (-QB * (y - eps)) * (-α y 1)
  have hCM : ContinuousOn M (Set.Icc eps T) :=
    (Continuous.continuousOn (by fun_prop)).mul hC1.neg
  have hW_lower : ∀ y ∈ Set.Icc eps T, -ssWMax eps vTilde vTilde1 B ≤ α y 1 := by
    intro y hy
    have hMy_le : M y ≤ 1 - vTilde := by
      rcases hy.1.eq_or_lt with rfl | hgt
      · dsimp [M]
        rw [sub_self, mul_zero, Real.exp_zero, one_mul, hInit]
        dsimp [ssXInit]
        linarith
      · obtain ⟨c, hc, hslM⟩ := exists_hasDerivAt_eq_slope M
          (fun z ↦ Real.exp (-QB * (z - eps)) * (-α z 2 + QB * α z 1)) hgt
          (hCM.mono (Set.Icc_subset_Icc_right hy.2)) fun z hz ↦ by
            have hD1 : HasDerivAt (fun s ↦ α s 1) (α z 2) z :=
              (hasDerivWithinAt_pi.mp (hD z ⟨hz.1.le, hz.2.le.trans hy.2⟩) 1).hasDerivAt
                (Icc_mem_nhds hz.1 (hz.2.trans_le hy.2))
            have hexp : HasDerivAt (fun s ↦ Real.exp (-QB * (s - eps)))
                (Real.exp (-QB * (z - eps)) * (-QB)) z := by
              have hlin : HasDerivAt (fun s ↦ -QB * (s - eps)) (-QB) z := by
                simpa using ((hasDerivAt_id z).sub_const eps).const_mul (-QB)
              exact hlin.exp
            refine (hexp.mul hD1.neg).congr_deriv ?_
            dsimp
            ring
        have hc_Icc : c ∈ Set.Icc eps T := ⟨hc.1.le, hc.2.le.trans hy.2⟩
        have hM'_nonpos : Real.exp (-QB * (c - eps)) * (-α c 2 + QB * α c 1) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hW'_ge c hc_Icc])
        have hdiff_nonpos : M y - M eps ≤ 0 := by
          have hpos : 0 < y - eps := sub_pos.mpr hgt
          exact (div_nonpos_iff.mp (hslM ▸ hM'_nonpos)).resolve_left
            (fun h ↦ by linarith [h.2]) |>.1
        have hMeps : M eps = 1 - vTilde := by
          dsimp [M]
          rw [sub_self, mul_zero, Real.exp_zero, one_mul, hInit]
          dsimp [ssXInit]
          ring
        linarith
    have h1 : -α y 1 ≤ (1 - vTilde) * Real.exp (QB * (y - eps)) := by
      have hexp_pos : 0 < Real.exp (QB * (y - eps)) := Real.exp_pos _
      have hprod := mul_le_mul_of_nonneg_right hMy_le hexp_pos.le
      dsimp [M] at hprod
      have hid : Real.exp (-QB * (y - eps)) * (-α y 1) * Real.exp (QB * (y - eps)) = -α y 1 := by
        calc
          Real.exp (-QB * (y - eps)) * (-α y 1) * Real.exp (QB * (y - eps))
              = (-α y 1) * (Real.exp (-QB * (y - eps)) * Real.exp (QB * (y - eps))) := by ring
          _ = (-α y 1) * Real.exp (-QB * (y - eps) + QB * (y - eps)) := by rw [← Real.exp_add]
          _ = -α y 1 := by simp
      linarith
    have h2 : (1 - vTilde) * Real.exp (QB * (y - eps)) ≤ ssWMax eps vTilde vTilde1 B := by
      dsimp [ssWMax, QB]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
      exact mul_le_mul_of_nonneg_left (by linarith [hy.2, hTB]) hQB_pos.le
    linarith
  intro y hy
  obtain ⟨hRy_pos, hRy_le, hWy_lt, hHy_lt, _, _⟩ := hBar y hy
  have hWy_lo := hW_lower y hy
  have hWMax_pos : 0 < ssWMax eps vTilde vTilde1 B := by
    dsimp [ssWMax]
    exact mul_pos (by linarith) (Real.exp_pos _)
  have hW'_lo : -(QB * ssWMax eps vTilde vTilde1 B) ≤ α y 2 := by
    have h1 := hW'_ge y hy
    have h2 : -(QB * ssWMax eps vTilde vTilde1 B) ≤ QB * α y 1 := by nlinarith [hQB_pos, hWy_lo]
    linarith
  have hW'_hi : α y 2 ≤ 3 * ssWMax eps vTilde vTilde1 B / eps := by
    have hy_pos : 0 < y := heps.trans_le hy.1
    have h1 : α y 2 * y < 3 * ssWMax eps vTilde vTilde1 B := by linarith
    have h2 : α y 2 ≤ (3 * ssWMax eps vTilde vTilde1 B) / y := (le_div_iff₀ hy_pos).mpr h1.le
    exact h2.trans (div_le_div_of_nonneg_left (by positivity) heps hy.1)
  refine ⟨hRy_pos.le, hRy_le, hWy_lo, hWy_lt.le, abs_le.mpr ⟨?_, ?_⟩⟩
  · dsimp [ssDMax, QB]
    linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 3) hWMax_pos) heps]
  · dsimp [ssDMax, QB]
    linarith [mul_pos hQB_pos hWMax_pos]

end TrapBoxAndVectorField

section PicardLindelofAndGluing

private lemma exists_sol_in_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E → E} {tmin tmax : ℝ} {t₀ : Set.Icc tmin tmax} {x₀ : E}
    {a L K : ℝ≥0} (hf : IsPicardLindelof f t₀ x₀ a 0 L K) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ (∀ t, α t ∈ Metric.closedBall x₀ a) ∧
      ∀ t ∈ Set.Icc tmin tmax, HasDerivWithinAt α (f t (α t)) (Set.Icc tmin tmax) t := by
  obtain ⟨α, hα⟩ := ODE.FunSpace.exists_isFixedPt_next hf (Metric.mem_closedBall_self le_rfl)
  refine ⟨α.compProj, by rw [ODE.FunSpace.compProj_val, ← hα, ODE.FunSpace.next_apply₀],
    fun _ ↦ α.compProj_mem_closedBall hf.mul_max_le, fun t ht ↦ ?_⟩
  refine (ODE.hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
    α.continuous_compProj.continuousOn (fun _ _ ↦ α.compProj_mem_closedBall hf.mul_max_le)
    x₀ ht).congr_of_mem (fun t' ht' ↦ ?_) ht
  nth_rw 1 [← hα]
  rw [ODE.FunSpace.compProj_of_mem ht', ODE.FunSpace.next_apply]

private lemma closedBall_subset_enlargedBox {eps vTilde vTilde1 d1 B : ℝ} {x₀ : Fin 3 → ℝ}
    (hx₀ : InTrapBox eps vTilde vTilde1 d1 B x₀) :
    Metric.closedBall x₀ ((1 / 6 : ℝ≥0) : ℝ) ⊆ EnlargedBox eps vTilde vTilde1 d1 B := by
  intro x hx
  have hdist : ∀ i : Fin 3, |x i - x₀ i| ≤ 1 / 6 := by
    have h1 : dist x x₀ ≤ 1 / 6 := by simpa [Metric.mem_closedBall] using hx
    intro i
    exact (Real.dist_eq (x i) (x₀ i) ▸ dist_le_pi_dist x x₀ i).trans h1
  intro i _
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Set.mem_Icc]
  · obtain ⟨h0a, h0b⟩ := abs_le.mp (hdist 0)
    exact ⟨by linarith [hx₀.1], by linarith [hx₀.2.1]⟩
  · obtain ⟨h1a, h1b⟩ := abs_le.mp (hdist 1)
    exact ⟨by linarith [hx₀.2.2.1], by linarith [hx₀.2.2.2.1]⟩
  · obtain ⟨h2a, h2b⟩ := abs_le.mp (hdist 2)
    obtain ⟨hx2a, hx2b⟩ := abs_le.mp hx₀.2.2.2.2
    exact ⟨by linarith, by linarith⟩

private lemma exists_uniform_pl_bounds (A eps vTilde vTilde1 d1 B : ℝ) (heps : 0 < eps) :
    ∃ L K : ℝ≥0, ∀ (tmin tmax : ℝ) (t₀ : Set.Icc tmin tmax) (x₀ : Fin 3 → ℝ),
      eps / 2 ≤ tmin → tmax ≤ B + 1 →
      InTrapBox eps vTilde vTilde1 d1 B x₀ →
      max (tmax - t₀.1) (t₀.1 - tmin) ≤ (1 / 6 : ℝ) / ((L : ℝ) + 1) →
      IsPicardLindelof (ssVF A) t₀ x₀ (1 / 6) 0 L K := by
  let I : Set ℝ := Set.Icc (eps / 2) (B + 1)
  let U : Set (Fin 3 → ℝ) := EnlargedBox eps vTilde vTilde1 d1 B
  have hConv : Convex ℝ (I ×ˢ U) :=
    (convex_Icc _ _).prod (convex_pi fun i _ ↦ by fin_cases i <;> exact convex_Icc _ _)
  have hComp : IsCompact (I ×ˢ U) :=
    isCompact_Icc.prod (isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc)
  have hCD : ContDiffOn ℝ 1 (Function.uncurry (ssVF A)) (I ×ˢ U) := by
    refine contDiffOn_pi.mpr fun i ↦ ?_
    have hy : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) ↦ p.1) (I ×ˢ U) := contDiff_fst.contDiffOn
    have hx0 : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) ↦ p.2 0) (I ×ˢ U) :=
      ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 0).comp contDiff_snd).contDiffOn
    have hx1 : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) ↦ p.2 1) (I ×ˢ U) :=
      ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 1).comp contDiff_snd).contDiffOn
    have hx2 : ContDiffOn ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) ↦ p.2 2) (I ×ˢ U) :=
      ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) 2).comp contDiff_snd).contDiffOn
    have hne1 : ∀ p ∈ I ×ˢ U, p.2 1 * p.1 ≠ 0 := fun p hp ↦ by
      have hw : p.2 1 ≤ -1 / 6 := (hp.2 1 trivial).2
      have hy_lo : eps / 2 ≤ p.1 := hp.1.1
      exact mul_ne_zero (by linarith) (by linarith)
    have hne2 : ∀ p ∈ I ×ˢ U, p.2 1 * p.1 ^ 2 ≠ 0 := fun p hp ↦ by
      have hw : p.2 1 ≤ -1 / 6 := (hp.2 1 trivial).2
      have hy_lo : eps / 2 ≤ p.1 := hp.1.1
      exact mul_ne_zero (by linarith) (pow_ne_zero 2 (by linarith))
    fin_cases i
    · change ContDiffOn ℝ 1
        (fun p : ℝ × (Fin 3 → ℝ) ↦ -(p.2 0 / (p.2 1 * p.1)) * (p.2 2 * p.1 + 3 * p.2 1 + 1))
        (I ×ˢ U)
      exact (hx0.div (hx1.mul hy) hne1).neg.mul
        (((hx2.mul hy).add (contDiffOn_const.mul hx1)).add contDiffOn_const)
    · exact hx2
    · change ContDiffOn ℝ 1
        (fun p : ℝ × (Fin 3 → ℝ) ↦
          (1 / 2) * p.2 1 * (p.2 2 * p.1 + p.2 1 + 1 - p.2 0) +
            ((p.2 2 * p.1 + 1) ^ 2 + 4 * p.2 1 + 3 * p.2 1 ^ 2 -
              (A / 2) * (p.2 2 * p.1 + 3 * p.2 1 + 1)) / (p.2 1 * p.1 ^ 2))
        (I ×ˢ U)
      have hp1 : ContDiffOn ℝ 1
          (fun p : ℝ × (Fin 3 → ℝ) ↦ (1 / 2) * p.2 1 * (p.2 2 * p.1 + p.2 1 + 1 - p.2 0))
          (I ×ˢ U) :=
        (contDiffOn_const.mul hx1).mul ((((hx2.mul hy).add hx1).add contDiffOn_const).sub hx0)
      have hnum : ContDiffOn ℝ 1
          (fun p : ℝ × (Fin 3 → ℝ) ↦
            (p.2 2 * p.1 + 1) ^ 2 + 4 * p.2 1 + 3 * p.2 1 ^ 2 -
              (A / 2) * (p.2 2 * p.1 + 3 * p.2 1 + 1))
          (I ×ˢ U) :=
        (((((hx2.mul hy).add contDiffOn_const).pow 2).add
          (contDiffOn_const.mul hx1)).add (contDiffOn_const.mul (hx1.pow 2))).sub
          (contDiffOn_const.mul
            (((hx2.mul hy).add (contDiffOn_const.mul hx1)).add contDiffOn_const))
      exact hp1.add (hnum.div (hx1.mul (hy.pow 2)) hne2)
  obtain ⟨K, hLip⟩ := hCD.exists_lipschitzOnWith one_ne_zero hConv hComp
  obtain ⟨L, hL⟩ := hComp.bddAbove_image hCD.continuousOn.nnNorm
  refine ⟨L, K, fun tmin tmax t₀ x₀ htmin htmax hx₀ hstep ↦ ?_⟩
  have hsubU : Metric.closedBall x₀ ((1 / 6 : ℝ≥0) : ℝ) ⊆ U := closedBall_subset_enlargedBox hx₀
  have hsubI : Set.Icc tmin tmax ⊆ I := Set.Icc_subset_Icc htmin htmax
  refine
    { lipschitzOnWith := fun t ht ↦ ?_
      continuousOn := fun x hx ↦ ?_
      norm_le := fun t ht x hx ↦ ?_
      mul_max_le := ?_ }
  · refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
    have h1 := hLip.dist_le_mul (t, x₁) ⟨hsubI ht, hsubU hx₁⟩ (t, x₂) ⟨hsubI ht, hsubU hx₂⟩
    simpa [Prod.dist_eq] using h1
  · exact (hCD.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht ↦ ⟨hsubI ht, hsubU hx⟩)
  · exact NNReal.coe_le_coe.mpr (hL ⟨(t, x), ⟨hsubI ht, hsubU hx⟩, rfl⟩)
  · simp only [NNReal.coe_zero, sub_zero]
    have h1 : (L : ℝ) * max (tmax - t₀.1) (t₀.1 - tmin) ≤
        (L : ℝ) * ((1 / 6 : ℝ) / ((L : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hstep L.coe_nonneg
    have h2 : (L : ℝ) * ((1 / 6 : ℝ) / ((L : ℝ) + 1)) ≤ ((1 / 6 : ℝ≥0) : ℝ) := by
      have hpos : (0 : ℝ) < (L : ℝ) + 1 := by positivity
      have hdiv : (L : ℝ) / ((L : ℝ) + 1) ≤ 1 := (div_le_one hpos).mpr (by linarith)
      calc
        (L : ℝ) * ((1 / 6 : ℝ) / ((L : ℝ) + 1)) = ((L : ℝ) / ((L : ℝ) + 1)) * (1 / 6) := by ring
        _ ≤ 1 * (1 / 6) := mul_le_mul_of_nonneg_right hdiv (by norm_num)
        _ = ((1 / 6 : ℝ≥0) : ℝ) := by norm_num
    exact h1.trans h2

private lemma glue_ode_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → E} {a b c : ℝ} {γ β : ℝ → E} (hab : a < b) (hbc : b < c) (heq : β b = γ b)
    (hγ : ∀ t ∈ Set.Icc a b, HasDerivWithinAt γ (f t (γ t)) (Set.Icc a b) t)
    (hβ : ∀ t ∈ Set.Icc b c, HasDerivWithinAt β (f t (β t)) (Set.Icc b c) t) :
    ∀ t ∈ Set.Icc a c,
      HasDerivWithinAt (fun s ↦ if s ≤ b then γ s else β s)
        (f t (if t ≤ b then γ t else β t)) (Set.Icc a c) t := by
  set ψ : ℝ → E := fun s ↦ if s ≤ b then γ s else β s
  change ∀ t ∈ Set.Icc a c, HasDerivWithinAt ψ (f t (ψ t)) (Set.Icc a c) t
  have hψ_le : ∀ s ≤ b, ψ s = γ s := fun s hs ↦ by simp [ψ, hs]
  have hψ_ge : ∀ s ≥ b, ψ s = β s := fun s hs ↦ by
    rcases hs.eq_or_lt with rfl | hgt
    · simp [ψ, heq]
    · simp [ψ, not_le.mpr hgt]
  intro t ht
  rcases lt_trichotomy b t with hgt | rfl | hlt
  · have hmem : Set.Icc b c ∈ 𝓝[Set.Icc a c] t := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s hs1 hs2
      exact ⟨hs2.le, hs1.2⟩
    have hd := (hβ t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hmem
    rw [hψ_ge t hgt.le]
    refine hd.congr_of_eventuallyEq ?_ (hψ_ge t hgt.le)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with s hs
    exact hψ_ge s hs.le
  · have h1 : HasDerivWithinAt ψ (f b (ψ b)) (Set.Icc a b) b := by
      rw [hψ_le b le_rfl]
      exact (hγ b ⟨hab.le, le_rfl⟩).congr (fun s hs ↦ hψ_le s hs.2) (hψ_le b le_rfl)
    have h2 : HasDerivWithinAt ψ (f b (ψ b)) (Set.Icc b c) b := by
      rw [hψ_le b le_rfl, ← heq]
      exact (hβ b ⟨le_rfl, hbc.le⟩).congr (fun s hs ↦ hψ_ge s hs.1) (hψ_ge b le_rfl)
    simpa [Set.Icc_union_Icc_eq_Icc hab.le hbc.le] using h1.union h2
  · have hmem : Set.Icc a b ∈ 𝓝[Set.Icc a c] t := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs1 hs2
      exact ⟨hs1.1, hs2.le⟩
    have hd := (hγ t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin hmem
    rw [hψ_le t hlt.le]
    refine hd.congr_of_eventuallyEq ?_ (hψ_le t hlt.le)
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs
    exact hψ_le s hs.le

private lemma extend_unit_interval {A eps vTilde vTilde1 d1 δ₀ : ℝ}
    (hA : A ∈ Set.Icc (0 : ℝ) 1) (heps : 0 < eps) (hv : vTilde < 0) (hv1 : vTilde1 < vTilde)
    (hd1_pos : 0 < d1) (hd1_le : d1 ≤ (2 / 3) * eps) (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ eps / 4)
    (k : ℕ) (αk : ℝ → Fin 3 → ℝ)
    (hInit : αk eps = ssXInit eps vTilde vTilde1 d1)
    (hW : ∀ y ∈ Set.Icc eps (eps + (k : ℝ)), αk y 1 < 0)
    (hD : ∀ t ∈ Set.Icc (eps - δ₀) (eps + (k : ℝ)),
      HasDerivWithinAt αk (ssVF A t (αk t)) (Set.Icc (eps - δ₀) (eps + (k : ℝ))) t) :
    ∃ αnext : ℝ → Fin 3 → ℝ,
      (∀ t ≤ eps + (k : ℝ), αnext t = αk t) ∧
      αnext eps = ssXInit eps vTilde vTilde1 d1 ∧
      (∀ y ∈ Set.Icc eps (eps + ((k + 1 : ℕ) : ℝ)), αnext y 1 < 0) ∧
      ∀ t ∈ Set.Icc (eps - δ₀) (eps + ((k + 1 : ℕ) : ℝ)),
        HasDerivWithinAt αnext (ssVF A t (αnext t))
          (Set.Icc (eps - δ₀) (eps + ((k + 1 : ℕ) : ℝ))) t := by
  set Bk : ℝ := eps + (k : ℝ) + 1
  obtain ⟨L, K, hPL⟩ := exists_uniform_pl_bounds A eps vTilde vTilde1 d1 Bk heps
  set M : ℕ := Nat.ceil (6 * ((L : ℝ) + 1)) + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  set h : ℝ := 1 / (M : ℝ)
  have hh_pos : 0 < h := one_div_pos.mpr hM_pos
  have hh_step : h ≤ (1 / 6 : ℝ) / ((L : ℝ) + 1) := by
    dsimp [h]
    rw [div_le_div_iff₀ hM_pos (by positivity)]
    have hceil : 6 * ((L : ℝ) + 1) ≤ (Nat.ceil (6 * ((L : ℝ) + 1)) : ℝ) := Nat.le_ceil _
    have hM_eq : (M : ℝ) = (Nat.ceil (6 * ((L : ℝ) + 1)) : ℝ) + 1 := by dsimp [M]; push_cast; rfl
    rw [hM_eq]
    linarith
  have hsub : ∀ m : ℕ, m ≤ M →
      ∃ γ : ℝ → Fin 3 → ℝ,
        (∀ t ≤ eps + (k : ℝ), γ t = αk t) ∧
        γ eps = ssXInit eps vTilde vTilde1 d1 ∧
        (∀ y ∈ Set.Icc eps (eps + (k : ℝ) + (m : ℝ) * h), γ y 1 < 0) ∧
        ∀ t ∈ Set.Icc (eps - δ₀) (eps + (k : ℝ) + (m : ℝ) * h),
          HasDerivWithinAt γ (ssVF A t (γ t))
            (Set.Icc (eps - δ₀) (eps + (k : ℝ) + (m : ℝ) * h)) t := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨αk, fun _ _ ↦ rfl, hInit, ?_, ?_⟩
      · simpa using hW
      · simpa using hD
    | succ m ihm =>
      intro hm_le
      obtain ⟨γ, hγ_eq, hγ_init, hγ_W, hγ_D⟩ := ihm (Nat.le_of_succ_le hm_le)
      set ym : ℝ := eps + (k : ℝ) + (m : ℝ) * h
      set yn : ℝ := eps + (k : ℝ) + ((m + 1 : ℕ) : ℝ) * h
      have hmh_nonneg : 0 ≤ (m : ℝ) * h := by positivity
      have hym_ge : eps ≤ ym := by dsimp [ym]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hyn_le_Bk : yn ≤ Bk := by
        dsimp [yn, Bk, h]
        have hmM : ((m + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hm_le
        have h1 : ((m + 1 : ℕ) : ℝ) * (1 / (M : ℝ)) ≤ 1 := by
          rw [mul_one_div, div_le_one hM_pos]
          exact hmM
        linarith
      have hym_le_Bk : ym ≤ Bk :=
        (by dsimp [ym, yn]; push_cast; linarith : ym ≤ yn).trans hyn_le_Bk
      have hγ_sub : Set.Icc eps ym ⊆ Set.Icc (eps - δ₀) ym :=
        Set.Icc_subset_Icc (by linarith) le_rfl
      have hTrap : InTrapBox eps vTilde vTilde1 d1 Bk (γ ym) :=
        trapBox_on_Icc hA heps hv hv1 hd1_pos hd1_le hym_ge hym_le_Bk hγ_init hγ_W
          (fun y hy ↦ (hγ_D y (hγ_sub hy)).mono hγ_sub) ym ⟨hym_ge, le_rfl⟩
      have hym_lt_yn : ym < yn := by dsimp [ym, yn]; push_cast; linarith
      have ht₀_mem : ym ∈ Set.Icc ym yn := ⟨le_rfl, hym_lt_yn.le⟩
      have hpl_step : IsPicardLindelof (ssVF A) ⟨ym, ht₀_mem⟩ (γ ym) (1 / 6) 0 L K := by
        refine hPL ym yn ⟨ym, ht₀_mem⟩ (γ ym) (by linarith)
          (by dsimp [Bk] at hyn_le_Bk ⊢; linarith) hTrap ?_
        have hmax : max (yn - ym) (ym - ym) = h := by
          rw [sub_self, show yn - ym = h by dsimp [ym, yn]; push_cast; ring, max_eq_left hh_pos.le]
        rwa [hmax]
      obtain ⟨β, hβ_init, hβ_ball, hβ_D⟩ := exists_sol_in_closedBall hpl_step
      set γ' : ℝ → Fin 3 → ℝ := fun t ↦ if t ≤ ym then γ t else β t
      refine ⟨γ', ?_, ?_, ?_, ?_⟩
      · intro t ht
        have htle : t ≤ ym := ht.trans (by dsimp [ym]; linarith)
        simp only [γ', htle, ↓reduceIte]
        exact hγ_eq t ht
      · simp only [γ', hym_ge, ↓reduceIte]
        exact hγ_init
      · intro y hy
        by_cases hle : y ≤ ym
        · simp only [γ', hle, ↓reduceIte]
          exact hγ_W y ⟨hy.1, hle⟩
        · simp only [γ', hle, ↓reduceIte]
          have hU := closedBall_subset_enlargedBox hTrap (hβ_ball y) 1 trivial
          linarith [hU.2]
      · exact glue_ode_on_Icc (by linarith : eps - δ₀ < ym) hym_lt_yn hβ_init hγ_D hβ_D
  obtain ⟨γM, hγM_eq, hγM_init, hγM_W, hγM_D⟩ := hsub M le_rfl
  have hend : eps + (k : ℝ) + (M : ℝ) * h = eps + ((k + 1 : ℕ) : ℝ) := by
    dsimp [h]
    rw [mul_one_div_cancel hM_pos.ne']
    push_cast
    ring
  rw [hend] at hγM_W hγM_D
  exact ⟨γM, hγM_eq, hγM_init, hγM_W, hγM_D⟩

private lemma exists_global_curve {A eps vTilde vTilde1 d1 : ℝ}
    (hA : A ∈ Set.Icc (0 : ℝ) 1) (heps : 0 < eps) (hv : vTilde < 0) (hv1 : vTilde1 < vTilde)
    (hd1_pos : 0 < d1) (hd1_le : d1 ≤ (2 / 3) * eps) :
    ∃ (δ₀ : ℝ) (α : ℝ → Fin 3 → ℝ),
      0 < δ₀ ∧ δ₀ ≤ eps / 4 ∧ δ₀ ≤ (d1 / 2) / (d1 / eps + 1) ∧
      α eps = ssXInit eps vTilde vTilde1 d1 ∧
      (∀ t ∈ Set.Icc (eps - δ₀) eps, |α t 0 - d1 / eps| ≤ 1 / 6) ∧
      (∀ t ∈ Set.Icc (eps - δ₀) eps, α t 1 < 0) ∧
      (∀ y ≥ eps, α y 1 < 0) ∧
      (∀ t > eps - δ₀, HasDerivAt α (ssVF A t (α t)) t) := by
  have hB0 : eps ≤ eps + 1 := by linarith
  obtain ⟨L₀, K₀, hPL₀⟩ := exists_uniform_pl_bounds A eps vTilde vTilde1 d1 (eps + 1) heps
  set δ₀ : ℝ := min (min (eps / 4) ((1 / 6 : ℝ) / ((L₀ : ℝ) + 1))) ((d1 / 2) / (d1 / eps + 1))
  have hδ₀_pos : 0 < δ₀ := by
    refine lt_min (lt_min (by positivity) (by positivity)) ?_
    exact div_pos (by positivity) (by positivity)
  have hδ₀_le_eps4 : δ₀ ≤ eps / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₀_le_pl : δ₀ ≤ (1 / 6 : ℝ) / ((L₀ : ℝ) + 1) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hδ₀_le_mass : δ₀ ≤ (d1 / 2) / (d1 / eps + 1) := min_le_right _ _
  set xInit := ssXInit eps vTilde vTilde1 d1
  have hInit_trap : InTrapBox eps vTilde vTilde1 d1 (eps + 1) xInit := by
    have hconst : ∀ y ∈ Set.Icc eps eps,
        HasDerivWithinAt (fun _ : ℝ ↦ xInit) (ssVF A y xInit) (Set.Icc eps eps) y := by
      intro y hy
      obtain rfl : y = eps := le_antisymm hy.2 hy.1
      rw [Set.Icc_self, hasDerivWithinAt_iff_tendsto_slope, sdiff_self, Set.bot_eq_empty,
        nhdsWithin_empty]
      exact tendsto_bot
    exact trapBox_on_Icc hA heps hv hv1 hd1_pos hd1_le le_rfl hB0 rfl
      (fun _ _ ↦ by dsimp [xInit, ssXInit]; linarith) hconst eps ⟨le_rfl, le_rfl⟩
  have ht₀_mem : eps ∈ Set.Icc (eps - δ₀) eps := ⟨by linarith, le_rfl⟩
  have hpl₀ : IsPicardLindelof (ssVF A) ⟨eps, ht₀_mem⟩ xInit (1 / 6) 0 L₀ K₀ := by
    refine hPL₀ (eps - δ₀) eps ⟨eps, ht₀_mem⟩ xInit (by linarith) (by linarith) hInit_trap ?_
    simpa [sub_self, max_eq_right hδ₀_pos.le] using hδ₀_le_pl
  obtain ⟨α₀, hα₀_init, hα₀_ball, hα₀_D⟩ := exists_sol_in_closedBall hpl₀
  classical
  let stepFn : ∀ (k : ℕ) (f : ℝ → Fin 3 → ℝ), ℝ → Fin 3 → ℝ := fun k f ↦
    if hk : f eps = xInit ∧ (∀ y ∈ Set.Icc eps (eps + (k : ℝ)), f y 1 < 0) ∧
        ∀ t ∈ Set.Icc (eps - δ₀) (eps + (k : ℝ)),
          HasDerivWithinAt f (ssVF A t (f t)) (Set.Icc (eps - δ₀) (eps + (k : ℝ))) t then
      Classical.choose (extend_unit_interval hA heps hv hv1 hd1_pos hd1_le hδ₀_pos hδ₀_le_eps4
        k f hk.1 hk.2.1 hk.2.2)
    else f
  let seq : ℕ → ℝ → Fin 3 → ℝ := fun k ↦ Nat.rec α₀ stepFn k
  have hseq_props : ∀ k : ℕ,
      seq k eps = xInit ∧
      (∀ y ∈ Set.Icc eps (eps + (k : ℝ)), seq k y 1 < 0) ∧
      (∀ t ∈ Set.Icc (eps - δ₀) (eps + (k : ℝ)),
        HasDerivWithinAt (seq k) (ssVF A t (seq k t))
          (Set.Icc (eps - δ₀) (eps + (k : ℝ))) t) ∧
      (∀ t ≤ eps + (k : ℝ), seq (k + 1) t = seq k t) := by
    intro k
    induction k with
    | zero =>
      have h0_init : seq 0 eps = xInit := hα₀_init
      have h0_W : ∀ y ∈ Set.Icc eps (eps + ((0 : ℕ) : ℝ)), seq 0 y 1 < 0 := by
        intro y hy
        simp only [Nat.cast_zero, add_zero] at hy
        rw [le_antisymm hy.2 hy.1]
        change α₀ eps 1 < 0
        rw [hα₀_init]
        dsimp [xInit, ssXInit]
        linarith
      have h0_D : ∀ t ∈ Set.Icc (eps - δ₀) (eps + ((0 : ℕ) : ℝ)),
          HasDerivWithinAt (seq 0) (ssVF A t (seq 0 t))
            (Set.Icc (eps - δ₀) (eps + ((0 : ℕ) : ℝ))) t := by
        intro t ht
        rw [Nat.cast_zero, add_zero] at ht ⊢
        exact hα₀_D t ht
      have hcond : seq 0 eps = xInit ∧ (∀ y ∈ Set.Icc eps (eps + ((0 : ℕ) : ℝ)), seq 0 y 1 < 0) ∧
          ∀ t ∈ Set.Icc (eps - δ₀) (eps + ((0 : ℕ) : ℝ)),
            HasDerivWithinAt (seq 0) (ssVF A t (seq 0 t))
              (Set.Icc (eps - δ₀) (eps + ((0 : ℕ) : ℝ))) t := ⟨h0_init, h0_W, h0_D⟩
      have hspec := Classical.choose_spec (extend_unit_interval hA heps hv hv1 hd1_pos hd1_le
        hδ₀_pos hδ₀_le_eps4 0 (seq 0) h0_init h0_W h0_D)
      have h1_eq : seq 1 = Classical.choose (extend_unit_interval hA heps hv hv1 hd1_pos hd1_le
          hδ₀_pos hδ₀_le_eps4 0 (seq 0) h0_init h0_W h0_D) := by
        change stepFn 0 (seq 0) = _
        dsimp only [stepFn]
        exact dite_eq_left_of_eq_true (eq_true hcond)
      refine ⟨h0_init, h0_W, h0_D, fun t ht ↦ ?_⟩
      change seq 1 t = seq 0 t
      rw [h1_eq]
      exact hspec.1 t ht
    | succ k ih =>
      obtain ⟨hk_init, hk_W, hk_D, _⟩ := ih
      have hcond : seq k eps = xInit ∧ (∀ y ∈ Set.Icc eps (eps + (k : ℝ)), seq k y 1 < 0) ∧
          ∀ t ∈ Set.Icc (eps - δ₀) (eps + (k : ℝ)),
            HasDerivWithinAt (seq k) (ssVF A t (seq k t))
              (Set.Icc (eps - δ₀) (eps + (k : ℝ))) t := ⟨hk_init, hk_W, hk_D⟩
      have hspec := Classical.choose_spec (extend_unit_interval hA heps hv hv1 hd1_pos hd1_le
        hδ₀_pos hδ₀_le_eps4 k (seq k) hk_init hk_W hk_D)
      have hsucc_eq : seq (k + 1) = Classical.choose (extend_unit_interval hA heps hv hv1
          hd1_pos hd1_le hδ₀_pos hδ₀_le_eps4 k (seq k) hk_init hk_W hk_D) := by
        change stepFn k (seq k) = _
        dsimp only [stepFn]
        exact dite_eq_left_of_eq_true (eq_true hcond)
      have hs_init : seq (k + 1) eps = xInit := by rw [hsucc_eq]; exact hspec.2.1
      have hs_W : ∀ y ∈ Set.Icc eps (eps + ((k + 1 : ℕ) : ℝ)), seq (k + 1) y 1 < 0 := by
        rw [hsucc_eq]; exact hspec.2.2.1
      have hs_D : ∀ t ∈ Set.Icc (eps - δ₀) (eps + ((k + 1 : ℕ) : ℝ)),
          HasDerivWithinAt (seq (k + 1)) (ssVF A t (seq (k + 1) t))
            (Set.Icc (eps - δ₀) (eps + ((k + 1 : ℕ) : ℝ))) t := by
        rw [hsucc_eq]; exact hspec.2.2.2
      have hcond2 : seq (k + 1) eps = xInit ∧
          (∀ y ∈ Set.Icc eps (eps + ((k + 1 : ℕ) : ℝ)), seq (k + 1) y 1 < 0) ∧
          ∀ t ∈ Set.Icc (eps - δ₀) (eps + ((k + 1 : ℕ) : ℝ)),
            HasDerivWithinAt (seq (k + 1)) (ssVF A t (seq (k + 1) t))
              (Set.Icc (eps - δ₀) (eps + ((k + 1 : ℕ) : ℝ))) t := ⟨hs_init, hs_W, hs_D⟩
      have hspec2 := Classical.choose_spec (extend_unit_interval hA heps hv hv1 hd1_pos hd1_le
        hδ₀_pos hδ₀_le_eps4 (k + 1) (seq (k + 1)) hs_init hs_W hs_D)
      have hsucc2_eq : seq (k + 2) = Classical.choose (extend_unit_interval hA heps hv hv1
          hd1_pos hd1_le hδ₀_pos hδ₀_le_eps4 (k + 1) (seq (k + 1)) hs_init hs_W hs_D) := by
        change stepFn (k + 1) (seq (k + 1)) = _
        dsimp only [stepFn]
        exact dite_eq_left_of_eq_true (eq_true hcond2)
      exact ⟨hs_init, hs_W, hs_D, fun t ht ↦ by rw [hsucc2_eq]; exact hspec2.1 t ht⟩
  have hseq_agree : ∀ {k n : ℕ}, k ≤ n → ∀ t ≤ eps + (k : ℝ), seq n t = seq k t := by
    intro k n hkn
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
    clear hkn
    induction d with
    | zero => intro _ _; rfl
    | succ d ihd =>
      intro t ht
      have hle : t ≤ eps + ((k + d : ℕ) : ℝ) := ht.trans (by push_cast; linarith)
      rw [show k + (d + 1) = (k + d) + 1 by omega, (hseq_props (k + d)).2.2.2 t hle, ihd t ht]
  let idx : ℝ → ℕ := fun z ↦ Nat.ceil (max 0 (z - eps)) + 1
  let α : ℝ → Fin 3 → ℝ := fun z ↦ seq (idx z) z
  have hidx_le : ∀ z : ℝ, z ≤ eps + (idx z : ℝ) := fun z ↦ by
    dsimp [idx]
    have h1 : z - eps ≤ max 0 (z - eps) := le_max_right _ _
    have h2 : max 0 (z - eps) ≤ (Nat.ceil (max 0 (z - eps)) : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  have hα_eq : ∀ (N : ℕ) (z : ℝ), z ≤ eps + (N : ℝ) → α z = seq N z := by
    intro N z hz
    dsimp [α]
    rcases le_total (idx z) N with hle | hge
    · exact (hseq_agree hle z (hidx_le z)).symm
    · exact hseq_agree hge z hz
  refine ⟨δ₀, α, hδ₀_pos, hδ₀_le_eps4, hδ₀_le_mass, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hα_eq 0 eps (by simp), (hseq_props 0).1]
  · intro t ht
    rw [hα_eq 0 t (by simpa using ht.2)]
    change |α₀ t 0 - d1 / eps| ≤ 1 / 6
    have h1 : dist (α₀ t) xInit ≤ 1 / 6 := by simpa [Metric.mem_closedBall] using hα₀_ball t
    simpa [Real.dist_eq, xInit, ssXInit] using (dist_le_pi_dist (α₀ t) xInit 0).trans h1
  · intro t ht
    rw [hα_eq 0 t (by simpa using ht.2)]
    change α₀ t 1 < 0
    have hU := closedBall_subset_enlargedBox hInit_trap (hα₀_ball t) 1 trivial
    linarith [hU.2]
  · intro y hy
    rw [hα_eq (idx y) y (hidx_le y)]
    exact (hseq_props (idx y)).2.1 y ⟨hy, hidx_le y⟩
  · intro t ht
    set N : ℕ := idx t
    have ht_lt : t < eps + (N : ℝ) := by
      dsimp [N, idx]
      have h1 : t - eps ≤ max 0 (t - eps) := le_max_right _ _
      have h2 : max 0 (t - eps) ≤ (Nat.ceil (max 0 (t - eps)) : ℝ) := Nat.le_ceil _
      push_cast
      linarith
    have hdN : HasDerivAt (seq N) (ssVF A t (seq N t)) t :=
      ((hseq_props N).2.2.1 t ⟨ht.le, ht_lt.le⟩).hasDerivAt (Icc_mem_nhds ht ht_lt)
    rw [hα_eq N t ht_lt.le]
    refine hdN.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht ht_lt] with z hz
    exact hα_eq N z hz.2.le

end PicardLindelofAndGluing

section GlobalExistenceAndSpacetime

/-- Global constructive existence on `Set.Ici eps` (`[ε, ∞)`) for the viscous self-similar
collapse ODE system under `A ∈ [0, 1]`, `0 < eps`, `vTilde < 0`,
`vTilde1 < vTilde`, and `0 < d1 ≤ (2 / 3) * eps`, together with global monotonicity, velocity
upper bound `W < -1 / 3`, positivity and boundedness of `R`, negativity of `ssH`, and the strict
barrier `0 < -2 W - R` on `(ε, ∞)`. -/
theorem exists_global_selfSimilar_collapse_ode {A eps vTilde vTilde1 d1 : ℝ}
    (hA : A ∈ Set.Icc (0 : ℝ) 1) (heps : 0 < eps) (hv : vTilde < 0)
    (hv1 : vTilde1 < vTilde) (hd1_pos : 0 < d1) (hd1_le : d1 ≤ (2 / 3) * eps) :
    ∃ R R' W W' W'' : ℝ → ℝ,
      IsSelfSimilarODEOn A R R' W W' W'' (Set.Ici eps) ∧
        HasCollapseInitCond R W W' eps vTilde vTilde1 d1 ∧
        (∀ y ≥ eps, W y < -1 / 3) ∧
        (∀ y ≥ eps, R' y < 0) ∧
        (∀ y ≥ eps, 0 < R y ∧ R y ≤ d1 / eps) ∧
        (∀ y ≥ eps, ssH W W' y < 0) ∧
        (∀ y > eps, 0 < -2 * W y - R y) := by
  obtain ⟨δ₀, α, hδ₀_pos, _, _, hInit, _, _, hW_neg, hDeriv⟩ :=
    exists_global_curve hA heps hv hv1 hd1_pos hd1_le
  let R : ℝ → ℝ := fun y ↦ α y 0
  let R' : ℝ → ℝ := fun y ↦ ssVF A y (α y) 0
  let W : ℝ → ℝ := fun y ↦ α y 1
  let W' : ℝ → ℝ := fun y ↦ α y 2
  let W'' : ℝ → ℝ := fun y ↦ ssVF A y (α y) 2
  have hBar : ∀ y ≥ eps,
      0 < R y ∧ R y ≤ d1 / eps ∧ W y < -1 / 3 ∧ ssH W W' y < 0 ∧ R' y < 0 ∧
        (eps < y → 0 < -2 * W y - R y) := by
    intro y hy
    have hD_Icc : ∀ z ∈ Set.Icc eps y,
        HasDerivWithinAt α (ssVF A z (α z)) (Set.Icc eps y) z :=
      fun z hz ↦ (hDeriv z (by linarith [hz.1])).hasDerivWithinAt
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := barrier_and_H_neg_on_Icc heps hv hv1 hd1_pos hd1_le hy
      hInit (fun z hz ↦ hW_neg z hz.1) hD_Icc y ⟨hy, le_rfl⟩
    exact ⟨h1, h2, h3, by rwa [ssH_def], h5, fun hgt ↦ (h6 hgt).2⟩
  refine ⟨R, R', W, W', W'', ?_, ?_, fun y hy ↦ (hBar y hy).2.2.1,
    fun y hy ↦ (hBar y hy).2.2.2.2.1, fun y hy ↦ ⟨(hBar y hy).1, (hBar y hy).2.1⟩,
    fun y hy ↦ (hBar y hy).2.2.2.1, fun y hy ↦ (hBar y hy.le).2.2.2.2.2 hy⟩
  · rw [isSelfSimilarODEOn_iff]
    intro y (hy : eps ≤ y)
    have hDy := hDeriv y (by linarith)
    have hres := ssVF_residuals (A := A) (heps.trans_le hy).ne' (hW_neg y hy).ne
    exact ⟨hasDerivAt_pi.mp hDy 0, hasDerivAt_pi.mp hDy 1, hasDerivAt_pi.mp hDy 2,
      hres.1, hres.2⟩
  · rw [hasCollapseInitCond_iff]
    dsimp [R, W, W']
    rw [hInit]
    dsimp [ssXInit]
    exact ⟨rfl, rfl, rfl, hv, hv1.trans hv, hd1_pos⟩

private lemma hasDerivAt_const_div_cone {r t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun τ : ℝ ↦ r / τ) (-r / t ^ 2) t :=
  (((hasDerivAt_inv ht).const_mul r).congr_deriv (by ring)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ by simp [div_eq_mul_inv])

private lemma hasDerivAt_div_const_cone (r t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s / t) (1 / t) r := by
  simpa [div_eq_mul_inv] using (hasDerivAt_id r).div_const t

private lemma hasDerivAt_ssRho_time_cone {R : ℝ → ℝ} {r t r' : ℝ} (ht : t ≠ 0)
    (hR : HasDerivAt R r' (r / t)) :
    HasDerivAt (fun τ ↦ ssRho R r τ) (-(1 / t ^ 3) * (2 * R (r / t) + (r / t) * r')) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ 1 / τ ^ 2) (-2 / t ^ 3) t :=
    (((hasDerivAt_pow 2 t).inv (pow_ne_zero 2 ht)).congr_deriv
      (by field_simp [ht]; ring)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by simp [one_div])
  refine ((h1.mul (hR.comp t (hasDerivAt_const_div_cone ht))).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ by simp [ssRho_def])
  field_simp [ht]; dsimp; ring

private lemma hasDerivAt_ssRho_radius_cone {R : ℝ → ℝ} {r t r' : ℝ}
    (hR : HasDerivAt R r' (r / t)) :
    HasDerivAt (fun s ↦ ssRho R s t) ((1 / t ^ 3) * r') r := by
  refine (((hR.comp r (hasDerivAt_div_const_cone r t)).const_mul (1 / t ^ 2)).congr_deriv
    ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by simp [ssRho_def])
  ring

private lemma hasDerivAt_ssVelOfW_at {W : ℝ → ℝ} {y w' : ℝ} (hW : HasDerivAt W w' y) :
    HasDerivAt (ssVelOfW W) (w' * y + W y + 1) y := by
  refine (((hasDerivAt_id y).mul (hW.add_const 1)).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun a ↦ by simp [ssVelOfW_def])
  dsimp; ring

private lemma hasDerivAt_ssVel_time_cone {W : ℝ → ℝ} {r t w' : ℝ} (ht : t ≠ 0)
    (hW : HasDerivAt W w' (r / t)) :
    HasDerivAt (fun τ ↦ ssVelOfW W (r / τ))
      (-((r / t) / t) * (w' * (r / t) + W (r / t) + 1)) t := by
  refine ((hasDerivAt_ssVelOfW_at hW).comp t (hasDerivAt_const_div_cone ht)).congr_deriv ?_
  field_simp [ht]

private lemma hasDerivAt_ssVel_radius_cone {W : ℝ → ℝ} {r t w' : ℝ}
    (hW : HasDerivAt W w' (r / t)) :
    HasDerivAt (fun s ↦ ssVelOfW W (s / t)) ((1 / t) * (w' * (r / t) + W (r / t) + 1)) r := by
  refine ((hasDerivAt_ssVelOfW_at hW).comp r (hasDerivAt_div_const_cone r t)).congr_deriv ?_
  ring

private lemma hasDerivAt_ssVel_deriv_radius_cone {W W' W'' : ℝ → ℝ} {e₀ r t : ℝ}
    (ht : 0 < t) (hre₀ : e₀ * t < r) (hW : ∀ y > e₀, HasDerivAt W (W' y) y)
    (hW' : HasDerivAt W' (W'' (r / t)) (r / t)) :
    HasDerivAt (fun s ↦ deriv (fun ξ ↦ ssVelOfW W (ξ / t)) s)
      ((1 / t ^ 2) * (W'' (r / t) * (r / t) + 2 * W' (r / t))) r := by
  have hev : (fun s ↦ deriv (fun ξ ↦ ssVelOfW W (ξ / t)) s) =ᶠ[𝓝 r]
      fun s ↦ (1 / t) * (W' (s / t) * (s / t) + W (s / t) + 1) := by
    filter_upwards [Ioi_mem_nhds hre₀] with s (hs : e₀ * t < s)
    exact (hasDerivAt_ssVel_radius_cone (hW (s / t) ((lt_div_iff₀ ht).mpr hs))).deriv
  have hdiv := hasDerivAt_div_const_cone r t
  have hW_r := (hW (r / t) ((lt_div_iff₀ ht).mpr hre₀)).comp r hdiv
  refine ((((((hW'.comp r hdiv).mul hdiv).add hW_r).add_const 1).const_mul
    (1 / t)).congr_of_eventuallyEq hev).congr_deriv (by dsimp; ring)

/-- Global existence of a self-similar collapse profile `(R, W)` for `A ∈ [0, 1]` whose core
density extension on `[0, ε)` matches the total core gravitational mass
`∫ a in 0..ε, R(a) a² = -R(ε) W(ε) ε³ > 0`, so that `(ssRho R, fun r t ↦ ssVelOfW W (r / t))`
is a genuine classical solution of `IsRadialNSPSolOn A 2` on the outer cone
`{ (r, t) | 0 < t ∧ ε t ≤ r }` with strictly positive density everywhere. -/
theorem exists_selfSimilar_radialNSP_collapse_sol {A eps vTilde vTilde1 d1 : ℝ}
    (hA : A ∈ Set.Icc (0 : ℝ) 1) (heps : 0 < eps) (hv : vTilde < 0)
    (hv1 : vTilde1 < vTilde) (hd1_pos : 0 < d1) (hd1_le : d1 ≤ (2 / 3) * eps) :
    ∃ R R' W W' W'' : ℝ → ℝ,
      IsSelfSimilarODEOn A R R' W W' W'' (Set.Ici eps) ∧
        HasCollapseInitCond R W W' eps vTilde vTilde1 d1 ∧
        (∀ y, 0 < R y) ∧
        (∀ y ≥ eps, W y < -1 / 3 ∧ R' y < 0 ∧ R y ≤ d1 / eps) ∧
        (∀ y > eps, 0 < -2 * W y - R y) ∧
        (∀ r t, 0 < t → eps * t ≤ r →
          ∫ s in (eps * t)..r, s ^ 2 * ssRho R s t =
            t * (R eps * W eps * eps ^ 3 - R (r / t) * W (r / t) * (r / t) ^ 3)) ∧
        IsRadialNSPSolOn A 2 (ssRho R) (fun r t ↦ ssVelOfW W (r / t))
          {p : ℝ × ℝ | 0 < p.2 ∧ eps * p.2 ≤ p.1} := by
  obtain ⟨δ₀, α, hδ₀_pos, hδ₀_le_eps4, hδ₀_le_mass, hInit, hBall0, hW_left, hW_neg, hDeriv⟩ :=
    exists_global_curve hA heps hv hv1 hd1_pos hd1_le
  set e₀ : ℝ := eps - δ₀ / 2
  have he₀_pos : 0 < e₀ := by dsimp [e₀]; linarith
  have he₀_lt_eps : e₀ < eps := by dsimp [e₀]; linarith
  have he₀_gt : eps - δ₀ < e₀ := by dsimp [e₀]; linarith
  have hα0_cont_ge : ContinuousOn (fun a ↦ α a 0) (Set.Ici e₀) := fun a ha ↦
    ((hasDerivAt_pi.mp (hDeriv a (he₀_gt.trans_le ha)) 0).continuousAt).continuousWithinAt
  set Imid : ℝ := ∫ a in e₀..eps, α a 0 * a ^ 2
  set Mtarget : ℝ := -(d1 / eps) * (vTilde - 1) * eps ^ 3
  set c₀ : ℝ := 3 * (Mtarget - Imid) / e₀ ^ 3
  have hcont_mid : ContinuousOn (fun a ↦ α a 0 * a ^ 2) (Set.Icc e₀ eps) :=
    (hα0_cont_ge.mono Set.Icc_subset_Ici_self).mul (continuousOn_id.pow 2)
  have hImid_le : Imid ≤ (d1 / 2) * eps ^ 2 := by
    have hbound : ∀ a ∈ Set.Icc e₀ eps, α a 0 * a ^ 2 ≤ (d1 / eps + 1) * eps ^ 2 := by
      intro a ha
      have h0 : α a 0 ≤ d1 / eps + 1 := by
        linarith [(abs_le.mp (hBall0 a ⟨he₀_gt.le.trans ha.1, ha.2⟩)).2]
      have ha2 : a ^ 2 ≤ eps ^ 2 := pow_le_pow_left₀ (he₀_pos.trans_le ha.1).le ha.2 2
      calc
        α a 0 * a ^ 2 ≤ (d1 / eps + 1) * a ^ 2 := mul_le_mul_of_nonneg_right h0 (sq_nonneg a)
        _ ≤ (d1 / eps + 1) * eps ^ 2 := mul_le_mul_of_nonneg_left ha2 (by positivity)
    have hint_le := intervalIntegral.integral_mono_on (μ := volume) he₀_lt_eps.le
      (hcont_mid.intervalIntegrable_of_Icc he₀_lt_eps.le) intervalIntegrable_const hbound
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
    have hlen : eps - e₀ ≤ δ₀ := by dsimp [e₀]; linarith
    have hprod1 : (eps - e₀) * ((d1 / eps + 1) * eps ^ 2) ≤ δ₀ * ((d1 / eps + 1) * eps ^ 2) :=
      mul_le_mul_of_nonneg_right hlen (by positivity)
    have hprod2 : δ₀ * (d1 / eps + 1) ≤ d1 / 2 := (le_div_iff₀ (by positivity)).mp hδ₀_le_mass
    have hprod3 : δ₀ * ((d1 / eps + 1) * eps ^ 2) ≤ (d1 / 2) * eps ^ 2 := by
      calc
        δ₀ * ((d1 / eps + 1) * eps ^ 2) = (δ₀ * (d1 / eps + 1)) * eps ^ 2 := by ring
        _ ≤ (d1 / 2) * eps ^ 2 := mul_le_mul_of_nonneg_right hprod2 (sq_nonneg eps)
    exact hint_le.trans (hprod1.trans hprod3)
  have hMtarget_gt : d1 * eps ^ 2 < Mtarget := by
    have heq : Mtarget = d1 * (1 - vTilde) * eps ^ 2 := by
      dsimp [Mtarget]; field_simp [heps.ne']; ring
    rw [heq]
    exact mul_lt_mul_of_pos_right (by nlinarith) (sq_pos_of_pos heps)
  have hc₀_pos : 0 < c₀ := by
    have hd1_eps2 : 0 < d1 * eps ^ 2 := mul_pos hd1_pos (sq_pos_of_pos heps)
    dsimp [c₀]
    exact div_pos (by linarith) (pow_pos he₀_pos 3)
  let R : ℝ → ℝ := fun y ↦ if y ≤ e₀ then c₀ else α y 0
  let R' : ℝ → ℝ := fun y ↦ ssVF A y (α y) 0
  let W : ℝ → ℝ := fun y ↦ α y 1
  let W' : ℝ → ℝ := fun y ↦ α y 2
  let W'' : ℝ → ℝ := fun y ↦ ssVF A y (α y) 2
  have hR_eq_ge : ∀ y > e₀, R y = α y 0 := fun y hy ↦ by simp [R, not_le.mpr hy]
  have hR_deriv_gt : ∀ y > e₀, HasDerivAt R (R' y) y := by
    intro y hy
    refine (hasDerivAt_pi.mp (hDeriv y (he₀_gt.trans hy)) 0).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact hR_eq_ge z hz
  have hW_deriv_gt : ∀ y > e₀, HasDerivAt W (W' y) y :=
    fun y hy ↦ hasDerivAt_pi.mp (hDeriv y (he₀_gt.trans hy)) 1
  have hW'_deriv_gt : ∀ y > e₀, HasDerivAt W' (W'' y) y :=
    fun y hy ↦ hasDerivAt_pi.mp (hDeriv y (he₀_gt.trans hy)) 2
  have hBar : ∀ y ≥ eps,
      0 < R y ∧ R y ≤ d1 / eps ∧ W y < -1 / 3 ∧ R' y < 0 ∧
        (eps < y → 0 < -2 * W y - R y) := by
    intro y hy
    have hD_Icc : ∀ z ∈ Set.Icc eps y,
        HasDerivWithinAt α (ssVF A z (α z)) (Set.Icc eps y) z :=
      fun z hz ↦ (hDeriv z (by linarith [hz.1])).hasDerivWithinAt
    obtain ⟨h1, h2, h3, _, h5, h6⟩ := barrier_and_H_neg_on_Icc heps hv hv1 hd1_pos hd1_le hy
      hInit (fun z hz ↦ hW_neg z hz.1) hD_Icc y ⟨hy, le_rfl⟩
    rw [← hR_eq_ge y (he₀_lt_eps.trans_le hy)] at h1 h2 h6
    exact ⟨h1, h2, h3, h5, fun hgt ↦ (h6 hgt).2⟩
  have hR_pos_all : ∀ y, 0 < R y := by
    intro y
    by_cases hle : y ≤ e₀
    · simp only [R, hle, ↓reduceIte]; exact hc₀_pos
    · simp only [R, hle, ↓reduceIte]
      rcases lt_or_ge y eps with hyeps | hyeps
      · refine R_pos_on_Icc he₀_pos he₀_lt_eps.le
          (fun z hz ↦ hW_left z ⟨he₀_gt.le.trans hz.1, hz.2⟩)
          (fun z hz ↦ (hDeriv z (he₀_gt.trans_le hz.1)).hasDerivWithinAt)
          ⟨he₀_lt_eps.le, le_rfl⟩ (by rw [hInit]; exact div_pos hd1_pos heps) y
          ⟨(not_le.mp hle).le, hyeps.le⟩
      · exact hR_eq_ge y (he₀_lt_eps.trans_le hyeps) ▸ (hBar y hyeps).1
  have hODE : IsSelfSimilarODEOn A R R' W W' W'' (Set.Ici eps) := by
    rw [isSelfSimilarODEOn_iff]
    intro y (hy : eps ≤ y)
    have hye₀ : e₀ < y := he₀_lt_eps.trans_le hy
    have hres := ssVF_residuals (A := A) (heps.trans_le hy).ne' (hW_neg y hy).ne
    rw [← hR_eq_ge y hye₀] at hres
    exact ⟨hR_deriv_gt y hye₀, hW_deriv_gt y hye₀, hW'_deriv_gt y hye₀, hres.1, hres.2⟩
  have hInitCond : HasCollapseInitCond R W W' eps vTilde vTilde1 d1 := by
    rw [hasCollapseInitCond_iff, hR_eq_ge eps he₀_lt_eps]
    dsimp [W, W']
    rw [hInit]
    dsimp [ssXInit]
    exact ⟨rfl, rfl, rfl, hv, hv1.trans hv, hd1_pos⟩
  have hint_0_e₀ : IntervalIntegrable (fun a ↦ R a * a ^ 2) volume 0 e₀ ∧
      ∫ a in (0 : ℝ)..e₀, R a * a ^ 2 = Mtarget - Imid := by
    have heq_on : Set.EqOn (fun a ↦ c₀ * a ^ 2) (fun a ↦ R a * a ^ 2) (Set.uIoc 0 e₀) := by
      intro a ha
      rw [Set.uIoc_of_le he₀_pos.le] at ha
      simp [R, ha.2]
    have hint_c : IntervalIntegrable (fun a ↦ c₀ * a ^ 2) volume 0 e₀ :=
      Continuous.intervalIntegrable (by fun_prop) 0 e₀
    have hval_c : ∫ a in (0 : ℝ)..e₀, c₀ * a ^ 2 = Mtarget - Imid := by
      have hprim : ∀ a ∈ Set.uIcc 0 e₀,
          HasDerivAt (fun x : ℝ ↦ c₀ * (x ^ 3 / 3)) (c₀ * a ^ 2) a := fun a _ ↦ by
        refine (((hasDerivAt_pow 3 a).div_const 3).const_mul c₀).congr_deriv ?_
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim hint_c]
      dsimp [c₀]
      field_simp [he₀_pos.ne']
      ring
    refine ⟨hint_c.congr heq_on, ?_⟩
    rw [← hval_c]
    exact intervalIntegral.integral_congr_ae
      (Filter.Eventually.of_forall fun a ha ↦ (heq_on ha).symm)
  have hint_e₀_eps : IntervalIntegrable (fun a ↦ R a * a ^ 2) volume e₀ eps ∧
      ∫ a in e₀..eps, R a * a ^ 2 = Imid := by
    have heq_on : Set.EqOn (fun a ↦ α a 0 * a ^ 2) (fun a ↦ R a * a ^ 2) (Set.uIoc e₀ eps) := by
      intro a ha
      rw [Set.uIoc_of_le he₀_lt_eps.le] at ha
      simp [R, not_le.mpr ha.1]
    have hint_mid : IntervalIntegrable (fun a ↦ α a 0 * a ^ 2) volume e₀ eps :=
      hcont_mid.intervalIntegrable_of_Icc he₀_lt_eps.le
    refine ⟨hint_mid.congr heq_on, ?_⟩
    exact intervalIntegral.integral_congr_ae
      (Filter.Eventually.of_forall fun a ha ↦ (heq_on ha).symm)
  have hint_0_eps : IntervalIntegrable (fun a ↦ R a * a ^ 2) volume 0 eps ∧
      ∫ a in (0 : ℝ)..eps, R a * a ^ 2 = -R eps * W eps * eps ^ 3 := by
    refine ⟨hint_0_e₀.1.trans hint_e₀_eps.1, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0_e₀.1 hint_e₀_eps.1,
      hint_0_e₀.2, hint_e₀_eps.2]
    rcases hInitCond with ⟨hWeps, _, hReps, _, _, _⟩
    rw [hReps, hWeps]
    dsimp [Mtarget]
    ring
  have hint_eps_y : ∀ y ≥ eps, IntervalIntegrable (fun a ↦ R a * a ^ 2) volume eps y ∧
      ∫ a in eps..y, R a * a ^ 2 = R eps * W eps * eps ^ 3 - R y * W y * y ^ 3 := by
    intro y hy
    have hcontR0 : ContinuousOn R (Set.Icc eps y) :=
      fun a ha ↦ (hODE a ha.1).1.continuousAt.continuousWithinAt
    have hint : IntervalIntegrable (fun a ↦ R a * a ^ 2) volume eps y :=
      (hcontR0.mul (continuousOn_id.pow 2)).intervalIntegrable_of_Icc hy
    refine ⟨hint, g_ss_formula (R' := R') (W' := W') (fun a ha ↦ ?_) hint⟩
    rw [Set.uIcc_of_le hy] at ha
    exact ⟨(hODE a ha.1).1, (hODE a ha.1).2.1, (hODE a ha.1).2.2.2.1⟩
  have hint_0_y : ∀ y ≥ eps, IntervalIntegrable (fun a ↦ R a * a ^ 2) volume 0 y ∧
      ∫ a in (0 : ℝ)..y, R a * a ^ 2 = -R y * W y * y ^ 3 := by
    intro y hy
    refine ⟨hint_0_eps.1.trans (hint_eps_y y hy).1, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_0_eps.1 (hint_eps_y y hy).1,
      hint_0_eps.2, (hint_eps_y y hy).2]
    ring
  refine ⟨R, R', W, W', W'', hODE, hInitCond, hR_pos_all,
    fun y hy ↦ ⟨(hBar y hy).2.2.1, (hBar y hy).2.2.2.1, (hBar y hy).2.1⟩,
    fun y hy ↦ (hBar y hy.le).2.2.2.2 hy, ?_, ?_⟩
  · intro r t ht hrt
    have hy : eps ≤ r / t := (le_div_iff₀ ht).mpr hrt
    have heq_fn : (fun s : ℝ ↦ s ^ 2 * ssRho R s t) = fun s ↦ R (s / t) * (s / t) ^ 2 := by
      ext s; rw [ssRho_def]; field_simp [ht.ne']
    rw [heq_fn, intervalIntegral.integral_comp_div (f := fun a ↦ R a * a ^ 2) ht.ne',
      mul_div_cancel_right₀ eps ht.ne', smul_eq_mul, (hint_eps_y (r / t) hy).2]
  · rw [isRadialNSPSolOn_iff]
    rintro ⟨r, t⟩ ⟨ht, hrt⟩
    dsimp only at ht hrt ⊢
    have hr : 0 < r := (mul_pos heps ht).trans_le hrt
    have hy : eps ≤ r / t := (le_div_iff₀ ht).mpr hrt
    have hy_pos : 0 < r / t := heps.trans_le hy
    have hre₀ : e₀ * t < r := (mul_lt_mul_of_pos_right he₀_lt_eps ht).trans_le hrt
    obtain ⟨hRy, hWy, hW'y, hmassODE, hmomODE⟩ := hODE (r / t) hy
    have hg : gravityMass (ssRho R) r t = -t * R (r / t) * W (r / t) * (r / t) ^ 3 := by
      rw [gravityMass_def]
      have heq_fn : (fun s : ℝ ↦ s ^ 2 * ssRho R s t) = fun s ↦ R (s / t) * (s / t) ^ 2 := by
        ext s; rw [ssRho_def]; field_simp [ht.ne']
      rw [heq_fn, intervalIntegral.integral_comp_div (f := fun a ↦ R a * a ^ 2) ht.ne',
        zero_div, smul_eq_mul, (hint_0_y (r / t) hy).2]
      ring
    have hint_sp : IntervalIntegrable (fun s ↦ s ^ 2 * ssRho R s t) volume 0 r := by
      have hcomp := (hint_0_y (r / t) hy).1.comp_mul_right (c := t⁻¹)
      simp only [div_inv_eq_mul, zero_mul, div_mul_cancel₀ _ ht.ne'] at hcomp
      have heq_fn : (fun s : ℝ ↦ R (s * t⁻¹) * (s * t⁻¹) ^ 2) = fun s ↦ s ^ 2 * ssRho R s t := by
        ext s; rw [ssRho_def, ← div_eq_mul_inv]; field_simp [ht.ne']
      rwa [heq_fn] at hcomp
    have hmass_eq : radialNSPMassRes r (ssRho R r t) (ssVelOfW W (r / t))
        (-(1 / t ^ 3) * (2 * R (r / t) + (r / t) * R' (r / t))) ((1 / t ^ 3) * R' (r / t))
        ((1 / t) * (W' (r / t) * (r / t) + W (r / t) + 1)) = 0 := by
      rw [radialMassResidual_ss hr.ne' ht.ne', hmassODE, mul_zero]
    have hmom_eq : radialNSPMomRes A 2 t r (ssRho R r t) (ssVelOfW W (r / t))
        (-(1 / t ^ 3) * (2 * R (r / t) + (r / t) * R' (r / t))) ((1 / t ^ 3) * R' (r / t))
        (-((r / t) / t) * (W' (r / t) * (r / t) + W (r / t) + 1))
        ((1 / t) * (W' (r / t) * (r / t) + W (r / t) + 1))
        ((1 / t ^ 2) * (W'' (r / t) * (r / t) + 2 * W' (r / t)))
        (gravityMass (ssRho R) r t) = 0 := by
      have hid := radialMomentumResidual_ss (A := A) (R := R) (W := W)
        (r' := R' (r / t)) (w' := W' (r / t)) (w'' := W'' (r / t)) hr.ne' ht.ne'
      rw [hmass_eq, hmassODE, hmomODE, ← hg] at hid
      simp only [mul_zero, add_zero, sub_zero] at hid
      have hWy_neg : W (r / t) < -1 / 3 := (hBar (r / t) hy).2.2.1
      exact (mul_eq_zero.mp hid).resolve_left
        (mul_ne_zero (mul_ne_zero (by linarith) hy_pos.ne') (pow_ne_zero 3 ht.ne'))
    exact ⟨-(1 / t ^ 3) * (2 * R (r / t) + (r / t) * R' (r / t)), (1 / t ^ 3) * R' (r / t),
      -((r / t) / t) * (W' (r / t) * (r / t) + W (r / t) + 1),
      (1 / t) * (W' (r / t) * (r / t) + W (r / t) + 1),
      (1 / t ^ 2) * (W'' (r / t) * (r / t) + 2 * W' (r / t)),
      hasDerivAt_ssRho_time_cone ht.ne' hRy, hasDerivAt_ssRho_radius_cone hRy,
      hasDerivAt_ssVel_time_cone ht.ne' hWy, hasDerivAt_ssVel_radius_cone hWy,
      hasDerivAt_ssVel_deriv_radius_cone ht hre₀ hW_deriv_gt hW'y,
      hint_sp, hmass_eq, hmom_eq⟩

/-- Specialization of `exists_selfSimilar_radialNSP_collapse_sol` to pressureless (`A = 0`) and
isothermal (`A = 1`) equations of state, producing a global
self-similar collapse profile `(R, W)` whose spacetime pushforward solves `radSys_A` on the outer
cone `{ (r, t) | 0 < t ∧ ε t ≤ r }`. -/
theorem exists_selfSimilar_radSys_collapse_sol {A eps vTilde vTilde1 d1 : ℝ}
    (hA : A = 0 ∨ A = 1) (heps : 0 < eps) (hv : vTilde < 0)
    (hv1 : vTilde1 < vTilde) (hd1_pos : 0 < d1) (hd1_le : d1 ≤ (2 / 3) * eps) :
    ∃ R R' W W' W'' : ℝ → ℝ,
      IsSelfSimilarODEOn A R R' W W' W'' (Set.Ici eps) ∧
        HasCollapseInitCond R W W' eps vTilde vTilde1 d1 ∧
        (∀ y, 0 < R y) ∧
        (∀ y ≥ eps, W y < -1 / 3 ∧ R' y < 0 ∧ R y ≤ d1 / eps) ∧
        (∀ y > eps, 0 < -2 * W y - R y) ∧
        (∀ r t, 0 < t → eps * t ≤ r →
          ∫ s in (eps * t)..r, s ^ 2 * ssRho R s t =
            t * (R eps * W eps * eps ^ 3 - R (r / t) * W (r / t) * (r / t) ^ 3)) ∧
        radSys_A A (ssRho R) (fun r t ↦ ssVelOfW W (r / t))
          {p : ℝ × ℝ | 0 < p.2 ∧ eps * p.2 ≤ p.1} := by
  have hAIcc : A ∈ Set.Icc (0 : ℝ) 1 := by
    rcases hA with rfl | rfl <;> constructor <;> norm_num
  obtain ⟨R, R', W, W', W'', hODE, hInit, hRpos, hBounds, hBar, hMass, hSol⟩ :=
    exists_selfSimilar_radialNSP_collapse_sol hAIcc heps hv hv1 hd1_pos hd1_le
  exact ⟨R, R', W, W', W'', hODE, hInit, hRpos, hBounds, hBar, hMass, radSys_A_iff.mpr ⟨hA, hSol⟩⟩

/-- Concrete joint non-vacuity witness (`ε = 1`, `vTilde = -1`, `vTilde1 = -2`, `d1 = 1 / 2`)
demonstrating simultaneous global existence of smooth self-similar collapse ODE solutions (with
`ssH < 0` and strict barrier `0 < -2 W - R` on `(1, ∞)`) and classical `radSys_A` outer-cone
solutions for both the pressureless (`A = 0`) and isothermal (`A = 1`) models. -/
theorem exists_global_collapse_ode_nonvacuous :
    (∀ A : ℝ, (A = 0 ∨ A = 1) →
      ∃ R R' W W' W'' : ℝ → ℝ,
        IsSelfSimilarODEOn A R R' W W' W'' (Set.Ici 1) ∧
          HasCollapseInitCond R W W' 1 (-1) (-2) (1 / 2) ∧
          (∀ y ≥ 1, W y < -1 / 3 ∧ R' y < 0 ∧ 0 < R y ∧ R y ≤ 1 / 2 ∧ ssH W W' y < 0) ∧
          (∀ y > 1, 0 < -2 * W y - R y)) ∧
    (∃ R R' W W' W'' : ℝ → ℝ,
      IsSelfSimilarODEOn 0 R R' W W' W'' (Set.Ici 1) ∧
        HasCollapseInitCond R W W' 1 (-1) (-2) (1 / 2) ∧
        (∀ y, 0 < R y) ∧
        radSys_A 0 (ssRho R) (fun r t ↦ ssVelOfW W (r / t))
          {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1}) ∧
    (∃ R R' W W' W'' : ℝ → ℝ,
      IsSelfSimilarODEOn 1 R R' W W' W'' (Set.Ici 1) ∧
        HasCollapseInitCond R W W' 1 (-1) (-2) (1 / 2) ∧
        (∀ y, 0 < R y) ∧
        radSys_A 1 (ssRho R) (fun r t ↦ ssVelOfW W (r / t))
          {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ p.1}) := by
  refine ⟨fun A hA ↦ ?_, ?_, ?_⟩
  · have hAIcc : A ∈ Set.Icc (0 : ℝ) 1 := by
      rcases hA with rfl | rfl <;> constructor <;> norm_num
    obtain ⟨R, R', W, W', W'', hODE, hInit, hW, hR', hR, hH, hBar⟩ :=
      exists_global_selfSimilar_collapse_ode hAIcc (eps := 1) (vTilde := -1) (vTilde1 := -2)
        (d1 := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine ⟨R, R', W, W', W'', hODE, hInit, fun y hy ↦ ?_, hBar⟩
    exact ⟨hW y hy, hR' y hy, (hR y hy).1, by simpa using (hR y hy).2, hH y hy⟩
  · obtain ⟨R, R', W, W', W'', hODE, hInit, hRpos, _, _, _, hSol⟩ :=
      exists_selfSimilar_radSys_collapse_sol (A := 0) (eps := 1) (vTilde := -1) (vTilde1 := -2)
        (d1 := 1 / 2) (Or.inl rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    exact ⟨R, R', W, W', W'', hODE, hInit, hRpos, by simpa [one_mul] using hSol⟩
  · obtain ⟨R, R', W, W', W'', hODE, hInit, hRpos, _, _, _, hSol⟩ :=
      exists_selfSimilar_radSys_collapse_sol (A := 1) (eps := 1) (vTilde := -1) (vTilde1 := -2)
        (d1 := 1 / 2) (Or.inr rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    exact ⟨R, R', W, W', W'', hODE, hInit, hRpos, by simpa [one_mul] using hSol⟩

end GlobalExistenceAndSpacetime

end Papers.arxiv_2508_12492

end

end

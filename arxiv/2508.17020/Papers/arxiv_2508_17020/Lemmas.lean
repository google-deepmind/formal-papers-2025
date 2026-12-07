/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, Hiroshi Yanagihara, "Landau-type theorems for certain bounded poly-analytic and
   reduced poly-analytic functions", arXiv:2508.17020, https://arxiv.org/abs/2508.17020v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_17020.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Core Analytic Lemmas for Bounded Poly-Analytic Functions

This module formalizes Lemma 2.1 of Allu, Biswas, Mandal, and Yanagihara (`arXiv:2508.17020v2`)
under standard Lean axioms, together with the segment fundamental theorem of calculus and planar
invariance-of-domain disk containment estimates used in the main Landau-type theorems:

- **Segment FTC and lower bounds**: `sub_eq_intervalIntegral_wirtinger` and
  `norm_sub_ge_of_re_wirtingerDeriv_sub_norm_conj_ge`, deducing `c * ‖z₂ - z₁‖ ≤ ‖F(z₂) - F(z₁)‖`
  on `ball 0 r` whenever `Re(∂F(z) 1) - |∂̄F(z) 1| ≥ c`.
- **Topological disk containment**: `ball_subset_image_ball_of_injOn`, proving
  `ball 0 R ⊆ F '' ball 0 r` via Brouwer's invariance of domain when `F` is continuous on
  `closedBall 0 r`, injective on `ball 0 r`, `F(0) = 0`, and `|F(z)| ≥ R` on `sphere 0 r`.
- **Schwarz–Pick distortion and radial lower bounds**: `lem_schwarz_pick_deriv_lower_bound`
  (chordal distortion lower bound), `integral_schwarz_pick_radial_eq`,
  `lem_schwarz_pick_radial_lower_bound` (radial boundary lower bound on `sphere 0 r` for all
  `r ∈ (0, 1)` under `H(0) = 0`), and `counterexample_lem_schwarz_pick_radial_without_zero`.

## Main declarations

- `Papers.arxiv_2508_17020.sub_eq_intervalIntegral_wirtinger`
- `Papers.arxiv_2508_17020.norm_sub_ge_of_re_wirtingerDeriv_sub_norm_conj_ge`
- `Papers.arxiv_2508_17020.ball_subset_image_ball_of_injOn`
- `Papers.arxiv_2508_17020.lem_schwarz_pick_deriv_lower_bound`
- `Papers.arxiv_2508_17020.integral_schwarz_pick_radial_eq`
- `Papers.arxiv_2508_17020.lem_schwarz_pick_radial_lower_bound`
- `Papers.arxiv_2508_17020.counterexample_lem_schwarz_pick_radial_without_zero`

## Source correspondence

Corresponds to Section 2 (Lemma 2.1) of
`P9_Allu_Biswas_Mandal_Yanagihara.tex` (`arXiv:2508.17020v2`):
- Lemma 2.1 (, lines 148–154): `lem_schwarz_pick_deriv_lower_bound`,
  `integral_schwarz_pick_radial_eq`, `lem_schwarz_pick_radial_lower_bound`,
  `counterexample_lem_schwarz_pick_radial_without_zero`.

## Formalization Notes

- **Lemma 2.1(ii)**: In `arXiv:2508.17020v2`, the statement of Lemma 2.1 omits
  the origin normalization `H(0) = 0`. Without `H(0) = 0`, the affine map `H(z) = z - 1/4`
  satisfies `H'(0) = 1` and `|H'(z)| = 1 < 2` on `𝔻` and attains
  `min_{w ∈ H(∂𝔻_{1/4})} |w| = |H(1/4)| = 0`, whereas the stated lower bound is
  `4(1/4) + 6 log(7/8) > 0`. Adding `H(0) = 0` restores validity for all `r ∈ (0, 1)` and all
  `z' ∈ ∂𝔻_r` (`lem_schwarz_pick_radial_lower_bound`), and
  `counterexample_lem_schwarz_pick_radial_without_zero` formalizes the counterexample when
  `H(0) = 0` is omitted.
-/

public section

namespace Papers.arxiv_2508_17020

open Complex ComplexConjugate Filter Finset Metric Set Topology
open scoped ContDiff Nat

/-! ### Segment Fundamental Theorem of Calculus and Lower Bounds -/

private lemma lineSegment_mem_ball {r : ℝ} {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) r) (hz₂ : z₂ ∈ ball (0 : ℂ) r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    z₁ + (t : ℂ) * (z₂ - z₁) ∈ ball (0 : ℂ) r := by
  have hconv := (convex_ball (0 : ℂ) r) hz₁ hz₂ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  convert hconv using 1
  simp only [Complex.real_smul]
  push_cast
  ring

private lemma hasDerivAt_lineSegment {F : ℂ → ℂ} {r : ℝ}
    (hF : ContDiffOn ℝ 1 F (ball (0 : ℂ) r)) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) r) (hz₂ : z₂ ∈ ball (0 : ℂ) r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ F (z₁ + (s : ℂ) * (z₂ - z₁)))
      ((z₂ - z₁) * TauCeti.wirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1 +
        conj (z₂ - z₁) * TauCeti.conjWirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1) t := by
  have hmem : z₁ + (t : ℂ) * (z₂ - z₁) ∈ ball (0 : ℂ) r := lineSegment_mem_ball hz₁ hz₂ ht
  have hdiffF : DifferentiableAt ℝ F (z₁ + (t : ℂ) * (z₂ - z₁)) :=
    (hF.contDiffAt (isOpen_ball.mem_nhds hmem)).differentiableAt one_ne_zero
  have hγ : HasDerivAt (fun s : ℝ ↦ z₁ + (s : ℂ) * (z₂ - z₁)) (z₂ - z₁) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    simpa using (h1.mul_const (z₂ - z₁)).const_add z₁
  have hcomp : HasDerivAt (F ∘ fun s : ℝ ↦ z₁ + (s : ℂ) * (z₂ - z₁))
      (fderiv ℝ F (z₁ + (t : ℂ) * (z₂ - z₁)) (z₂ - z₁)) t :=
    hdiffF.hasFDerivAt.comp_hasDerivAt t hγ
  rw [TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv] at hcomp
  simpa [Function.comp_def, smul_eq_mul] using hcomp

private lemma intervalIntegrable_wirtinger_segment {F : ℂ → ℂ} {r : ℝ}
    (hF : ContDiffOn ℝ 1 F (ball (0 : ℂ) r)) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) r) (hz₂ : z₂ ∈ ball (0 : ℂ) r) (α β : ℂ) :
    IntervalIntegrable
      (fun t : ℝ ↦
        α * TauCeti.wirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1 +
          β * TauCeti.conjWirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1)
      MeasureTheory.volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le zero_le_one]
  intro t ht
  have hγ_cont : Continuous fun s : ℝ ↦ z₁ + (s : ℂ) * (z₂ - z₁) := by fun_prop
  have hfderiv_cont : ContinuousOn (fun w : ℂ ↦ fderiv ℝ F w) (ball (0 : ℂ) r) :=
    hF.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  have h1 : ContinuousWithinAt
      (fun s : ℝ ↦ TauCeti.wirtingerDeriv F (z₁ + (s : ℂ) * (z₂ - z₁)) 1) (Icc 0 1) t := by
    simp only [TauCeti.wirtingerDeriv_apply]
    have hc := (hfderiv_cont.comp hγ_cont.continuousOn
      (fun s hs ↦ lineSegment_mem_ball hz₁ hz₂ hs)).continuousWithinAt ht
    exact ((hc.clm_apply continuousWithinAt_const).sub
      ((hc.clm_apply continuousWithinAt_const).const_smul I)).const_smul (2 : ℂ)⁻¹
  have h2 : ContinuousWithinAt
      (fun s : ℝ ↦ TauCeti.conjWirtingerDeriv F (z₁ + (s : ℂ) * (z₂ - z₁)) 1) (Icc 0 1) t := by
    simp only [TauCeti.conjWirtingerDeriv_apply]
    have hc := (hfderiv_cont.comp hγ_cont.continuousOn
      (fun s hs ↦ lineSegment_mem_ball hz₁ hz₂ hs)).continuousWithinAt ht
    exact ((hc.clm_apply continuousWithinAt_const).add
      ((hc.clm_apply continuousWithinAt_const).const_smul I)).const_smul (2 : ℂ)⁻¹
  exact (continuousWithinAt_const.mul h1).add (continuousWithinAt_const.mul h2)

/-- Fundamental theorem of calculus along a line segment inside `ball 0 r` expressed in terms of
Wirtinger derivatives. -/
theorem sub_eq_intervalIntegral_wirtinger {F : ℂ → ℂ} {r : ℝ}
    (hF : ContDiffOn ℝ 1 F (ball (0 : ℂ) r)) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) r) (hz₂ : z₂ ∈ ball (0 : ℂ) r) :
    F z₂ - F z₁ = ∫ t in (0 : ℝ)..1,
      ((z₂ - z₁) * TauCeti.wirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1 +
        conj (z₂ - z₁) * TauCeti.conjWirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1) := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ F (z₁ + (s : ℂ) * (z₂ - z₁)))
        ((z₂ - z₁) * TauCeti.wirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1 +
          conj (z₂ - z₁) * TauCeti.conjWirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    exact hasDerivAt_lineSegment hF hz₁ hz₂ ht
  have hint := intervalIntegrable_wirtinger_segment hF hz₁ hz₂ (z₂ - z₁) (conj (z₂ - z₁))
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm

/-- Chordal lower bound on `ball 0 r` from a uniform lower bound on
`Re(∂F(z) 1) - |∂̄F(z) 1|`. -/
theorem norm_sub_ge_of_re_wirtingerDeriv_sub_norm_conj_ge {F : ℂ → ℂ} {r c : ℝ}
    (hF : ContDiffOn ℝ 1 F (ball (0 : ℂ) r))
    (hc : ∀ z ∈ ball (0 : ℂ) r,
      c ≤ (TauCeti.wirtingerDeriv F z 1).re - ‖TauCeti.conjWirtingerDeriv F z 1‖)
    {z₁ z₂ : ℂ} (hz₁ : z₁ ∈ ball (0 : ℂ) r) (hz₂ : z₂ ∈ ball (0 : ℂ) r) :
    c * ‖z₂ - z₁‖ ≤ ‖F z₂ - F z₁‖ := by
  rcases eq_or_ne z₂ z₁ with rfl | hne
  · simp
  have hnorm_pos : 0 < ‖z₂ - z₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  let u : ℂ := (z₂ - z₁) / (‖z₂ - z₁‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le, div_self hnorm_pos.ne']
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  have hdz : z₂ - z₁ = (‖z₂ - z₁‖ : ℂ) * u := by
    simp [u, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')]
  have hftc := sub_eq_intervalIntegral_wirtinger hF hz₁ hz₂
  have hdiv : (F z₂ - F z₁) / u =
      (‖z₂ - z₁‖ : ℂ) * ∫ t in (0 : ℝ)..1,
        (1 * TauCeti.wirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1 +
          (conj u / u) * TauCeti.conjWirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1) := by
    rw [hftc, ← intervalIntegral.integral_div, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    generalize TauCeti.wirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1 = A
    generalize TauCeti.conjWirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1 = B
    clear_value u
    conv_lhs => rw [hdz, map_mul, Complex.conj_ofReal]
    field_simp [hu_ne]
  have hint := intervalIntegrable_wirtinger_segment hF hz₁ hz₂ 1 (conj u / u)
  have hint_re :
      (∫ t in (0 : ℝ)..1,
        (1 * TauCeti.wirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1 +
          (conj u / u) * TauCeti.conjWirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1)).re =
      ∫ t in (0 : ℝ)..1,
        (1 * TauCeti.wirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1 +
          (conj u / u) * TauCeti.conjWirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  have hpointwise : ∀ t ∈ Icc (0 : ℝ) 1,
      c ≤ (1 * TauCeti.wirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1 +
        (conj u / u) * TauCeti.conjWirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1).re := by
    intro t ht
    have hmem : z₁ + (t : ℂ) * (z₂ - z₁) ∈ ball (0 : ℂ) r := lineSegment_mem_ball hz₁ hz₂ ht
    have hratio : ‖conj u / u‖ = 1 := by
      rw [norm_div, Complex.norm_conj, hu_norm, div_one]
    have hneg_le : -‖TauCeti.conjWirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1‖ ≤
        ((conj u / u) * TauCeti.conjWirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1).re := by
      have h1 := Complex.abs_re_le_norm
        ((conj u / u) * TauCeti.conjWirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1)
      rw [norm_mul, hratio, one_mul] at h1
      exact (abs_le.mp h1).1
    rw [one_mul, Complex.add_re]
    linarith [hc _ hmem]
  have hmono : c ≤ ∫ t in (0 : ℝ)..1,
      (1 * TauCeti.wirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1 +
        (conj u / u) * TauCeti.conjWirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1).re := by
    have hcont_re : IntervalIntegrable
        (fun t : ℝ ↦
          (1 * TauCeti.wirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1 +
            (conj u / u) * TauCeti.conjWirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1).re)
        MeasureTheory.volume 0 1 :=
      ⟨Complex.reCLM.integrable_comp hint.1, Complex.reCLM.integrable_comp hint.2⟩
    have hle := intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const hcont_re
      hpointwise
    simpa using hle
  have hre : ((F z₂ - F z₁) / u).re =
      ‖z₂ - z₁‖ * ∫ t in (0 : ℝ)..1,
        (1 * TauCeti.wirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1 +
          (conj u / u) * TauCeti.conjWirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1).re := by
    rw [hdiv, Complex.re_ofReal_mul, hint_re]
  calc
    c * ‖z₂ - z₁‖ = ‖z₂ - z₁‖ * c := mul_comm _ _
    _ ≤ ‖z₂ - z₁‖ * ∫ t in (0 : ℝ)..1,
          (1 * TauCeti.wirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1 +
            (conj u / u) * TauCeti.conjWirtingerDeriv F (z₁ + (t : ℂ) * (z₂ - z₁)) 1).re :=
        mul_le_mul_of_nonneg_left hmono hnorm_pos.le
    _ = ((F z₂ - F z₁) / u).re := hre.symm
    _ ≤ ‖(F z₂ - F z₁) / u‖ := Complex.re_le_norm _
    _ = ‖F z₂ - F z₁‖ := by rw [norm_div, hu_norm, div_one]

/-! ### Topological disk containment via Invariance of Domain -/

/-- If `F : ℂ → ℂ` is continuous on `closedBall 0 r` (`0 < r`), injective on `ball 0 r`,
satisfies `F 0 = 0`, and satisfies `R ≤ ‖F z‖` for all `z ∈ sphere 0 r`, then `F '' ball 0 r`
contains the open disk `ball 0 R` (for any `R : ℝ`, including `R ≤ 0` where `ball 0 R = ∅`). -/
theorem ball_subset_image_ball_of_injOn {F : ℂ → ℂ} {r R : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn F (closedBall (0 : ℂ) r)) (hinj : InjOn F (ball (0 : ℂ) r))
    (h0 : F 0 = 0) (hbnd : ∀ z ∈ sphere (0 : ℂ) r, R ≤ ‖F z‖) :
    ball (0 : ℂ) R ⊆ F '' ball (0 : ℂ) r := by
  intro w hw
  rw [mem_ball, dist_zero_right] at hw
  have hR : 0 < R := (norm_nonneg w).trans_lt hw
  set ε : ℝ := (R - ‖w‖) / 2
  have hε : 0 < ε := half_pos (sub_pos.mpr hw)
  have hRε : 0 < R - ε := by dsimp [ε]; linarith [norm_nonneg w]
  have hw_lt_Rε : ‖w‖ < R - ε := by dsimp [ε]; linarith
  have hunif : UniformContinuousOn F (closedBall (0 : ℂ) r) :=
    (isCompact_closedBall (x := (0 : ℂ)) (r := r)).uniformContinuousOn_of_continuous hcont
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  set ρ : ℝ := max (r / 2) (r - δ / 2)
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (half_pos hr) (le_max_left _ _)
  have hρ_lt : ρ < r := max_lt (half_lt_self hr) (sub_lt_self r (half_pos hδ))
  have hρ_bnd : ∀ z ∈ sphere (0 : ℂ) ρ, R - ε ≤ ‖F z‖ := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    let z' : ℂ := ((r / ρ : ℝ) : ℂ) * z
    have hz'_norm : ‖z'‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr.le hρ_pos.le), hz,
        div_mul_cancel₀ _ hρ_pos.ne']
    have hz'_mem : z' ∈ sphere (0 : ℂ) r := mem_sphere_zero_iff_norm.mpr hz'_norm
    have hz_cl : z ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall, dist_zero_right, hz]; exact hρ_lt.le
    have hz'_cl : z' ∈ closedBall (0 : ℂ) r := sphere_subset_closedBall hz'_mem
    have hdist : dist z' z < δ := by
      rw [dist_eq_norm]
      have hdiff : z' - z = (((r / ρ - 1 : ℝ)) : ℂ) * z := by
        dsimp [z']; push_cast; ring
      rw [hdiff, norm_mul, Complex.norm_real, hz]
      have hpos : 0 ≤ r / ρ - 1 := sub_nonneg.mpr ((one_le_div hρ_pos).mpr hρ_lt.le)
      rw [Real.norm_of_nonneg hpos, sub_mul, div_mul_cancel₀ _ hρ_pos.ne', one_mul]
      have h1 : r - δ / 2 ≤ ρ := le_max_right _ _
      linarith
    have hFdist : ‖F z' - F z‖ < ε := by
      simpa [dist_eq_norm] using hδ_bound z' hz'_cl z hz_cl hdist
    have hFz' : R ≤ ‖F z'‖ := hbnd z' hz'_mem
    have htri : ‖F z'‖ ≤ ‖F z' - F z‖ + ‖F z‖ := by
      simpa using norm_add_le (F z' - F z) (F z)
    linarith
  have hcl_sub : closedBall (0 : ℂ) ρ ⊆ ball (0 : ℂ) r := closedBall_subset_ball hρ_lt
  have hball_sub_cl : ball (0 : ℂ) ρ ⊆ closedBall (0 : ℂ) r :=
    (ball_subset_closedBall.trans hcl_sub).trans ball_subset_closedBall
  have hU_open : IsOpen (F '' ball (0 : ℂ) ρ) :=
    (isOpen_ball (x := (0 : ℂ)) (ε := ρ)).image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
      (hcont.mono hball_sub_cl) (hinj.mono (ball_subset_ball hρ_lt.le)) rfl
  have hcl_img : closure (F '' ball (0 : ℂ) ρ) ⊆ F '' closedBall (0 : ℂ) ρ := by
    have hcomp : IsCompact (F '' closedBall (0 : ℂ) ρ) :=
      (isCompact_closedBall (x := (0 : ℂ)) (r := ρ)).image_of_continuousOn
        (hcont.mono (hcl_sub.trans ball_subset_closedBall))
    exact hcomp.isClosed.closure_subset_iff.mpr (image_mono ball_subset_closedBall)
  set B : Set ℂ := ball (0 : ℂ) (R - ε)
  set U : Set ℂ := F '' ball (0 : ℂ) ρ
  set V : Set ℂ := B \ closure U
  have hsub : B ⊆ U ∪ V := by
    intro y hy
    by_cases hyU : y ∈ U
    · exact Or.inl hyU
    · refine Or.inr ⟨hy, fun hycl ↦ ?_⟩
      obtain ⟨z, hz, rfl⟩ := hcl_img hycl
      have hz_not_ball : z ∉ ball (0 : ℂ) ρ := fun hzb ↦ hyU ⟨z, hzb, rfl⟩
      have hz_sphere : z ∈ sphere (0 : ℂ) ρ := by
        rw [← Metric.closedBall_sdiff_ball]
        exact ⟨hz, hz_not_ball⟩
      have h1 := hρ_bnd z hz_sphere
      rw [mem_ball, dist_zero_right] at hy
      linarith
  have hdisj : Disjoint U V := disjoint_left.mpr fun y hyU hyV ↦ hyV.2 (subset_closure hyU)
  have h0_mem : (0 : ℂ) ∈ B ∩ U := by
    refine ⟨?_, ⟨0, mem_ball_self hρ_pos, h0⟩⟩
    rw [mem_ball, dist_zero_right, norm_zero]
    exact hRε
  have hB_sub_U : B ⊆ U :=
    (convex_ball (0 : ℂ) (R - ε)).isPreconnected.subset_left_of_subset_union
      hU_open (isOpen_ball.sdiff isClosed_closure) hdisj hsub ⟨0, h0_mem⟩
  have hwB : w ∈ B := by
    rw [mem_ball, dist_zero_right]
    exact hw_lt_Rε
  obtain ⟨z, hz, rfl⟩ := hB_sub_U hwB
  exact ⟨z, (ball_subset_closedBall.trans hcl_sub) hz, rfl⟩

/-! ### Schwarz–Pick Distortion and Radial Lower Bounds -/

private lemma mobius_re_ge_of_norm_le {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr1 : r < 1) {w : ℂ} (hw : ‖w‖ ≤ r) :
    (a - r) / (1 - a * r) ≤ (((a : ℂ) + w) / (1 + (a : ℂ) * w)).re := by
  have hr0 : 0 ≤ r := (norm_nonneg w).trans hw
  have har1 : 0 < 1 - a * r := by nlinarith
  have haw_re : 0 < 1 + a * w.re := by
    have h1 : -r ≤ w.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]
    nlinarith
  have hre_formula :
      (((a : ℂ) + w) / (1 + (a : ℂ) * w)).re =
        ((a + w.re) * (1 + a * w.re) + a * w.im ^ 2) /
          ((1 + a * w.re) ^ 2 + a ^ 2 * w.im ^ 2) := by
    rw [Complex.div_re, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.one_re, Complex.mul_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im, Complex.mul_im,
      zero_add]
    ring
  have hre_ge_real :
      (a + w.re) / (1 + a * w.re) ≤ (((a : ℂ) + w) / (1 + (a : ℂ) * w)).re := by
    rw [hre_formula, div_le_div_iff₀ haw_re (by positivity)]
    have hdiff :
        ((a + w.re) * (1 + a * w.re) + a * w.im ^ 2) * (1 + a * w.re) -
          (a + w.re) * ((1 + a * w.re) ^ 2 + a ^ 2 * w.im ^ 2) =
        a * (1 - a ^ 2) * w.im ^ 2 := by ring
    have hnonneg : 0 ≤ a * (1 - a ^ 2) * w.im ^ 2 := by
      have : 0 < 1 - a ^ 2 := by nlinarith
      positivity
    linarith
  have hreal_mono : (a - r) / (1 - a * r) ≤ (a + w.re) / (1 + a * w.re) := by
    rw [div_le_div_iff₀ har1 haw_re]
    have h1 : -r ≤ w.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]
    have h2 : 0 < 1 - a ^ 2 := by nlinarith
    have hdiff : (a + w.re) * (1 - a * r) - (a - r) * (1 + a * w.re) =
        (1 - a ^ 2) * (w.re + r) := by ring
    nlinarith
  exact hreal_mono.trans hre_ge_real

private lemma schwarz_pick_deriv_re_ge {H : ℂ → ℂ} {Λ r : ℝ}
    (hH : DifferentiableOn ℂ H (ball (0 : ℂ) 1)) (hH'0 : deriv H 0 = 1)
    (hΛ : 1 < Λ) (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv H z‖ < Λ)
    (hr1 : r < 1) {z : ℂ} (hz : ‖z‖ ≤ r) :
    Λ * ((1 - Λ * r) / (Λ - r)) ≤ (deriv H z).re := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans hz
  have hΛ0 : 0 < Λ := by linarith
  have h1Λ_pos : 0 < 1 / Λ := one_div_pos.mpr hΛ0
  have h1Λ_lt1 : 1 / Λ < 1 := (div_lt_one hΛ0).mpr hΛ
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right]
    exact hz.trans_lt hr1
  let g : ℂ → ℂ := fun w ↦ deriv H w / (Λ : ℂ)
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) :=
    ((hH.analyticOnNhd isOpen_ball).deriv.differentiableOn).div_const _
  have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
    intro w hw
    rw [mem_ball, dist_zero_right]
    dsimp [g]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hΛ0.le, div_lt_one hΛ0]
    exact hbound w hw
  have hsp := TauCeti.pseudoHyperbolicExpr_map_le
    hg_diff hg_maps hz_ball (mem_ball_self zero_lt_one)
  rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_def] at hsp
  have hg0 : g 0 = ((1 / Λ : ℝ) : ℂ) := by
    simp [g, hH'0]
  rw [hg0] at hsp
  simp only [sub_zero, map_zero, zero_mul, div_one, Complex.conj_ofReal] at hsp
  let w : ℂ := (g z - ((1 / Λ : ℝ) : ℂ)) / (1 - ((1 / Λ : ℝ) : ℂ) * g z)
  have hw_norm : ‖w‖ ≤ r := (show ‖w‖ ≤ ‖z‖ from hsp).trans hz
  have hden_ne : (1 : ℂ) - ((1 / Λ : ℝ) : ℂ) * g z ≠ 0 := by
    intro h0
    have hnorm1 : 1 / Λ * ‖g z‖ < 1 := by
      have hgz1 : ‖g z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hg_maps hz_ball
      nlinarith
    have htri : ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ) - ((1 / Λ : ℝ) : ℂ) * g z‖ + ‖((1 / Λ : ℝ) : ℂ) * g z‖ := by
      simpa using norm_add_le ((1 : ℂ) - ((1 / Λ : ℝ) : ℂ) * g z) (((1 / Λ : ℝ) : ℂ) * g z)
    rw [h0, norm_zero, zero_add, norm_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg h1Λ_pos.le] at htri
    linarith
  have hden2_ne : (1 : ℂ) + ((1 / Λ : ℝ) : ℂ) * w ≠ 0 := by
    intro h0
    have hre0 : ((1 : ℂ) + ((1 / Λ : ℝ) : ℂ) * w).re = 0 := by rw [h0]; simp
    simp at hre0
    have h1 : -r ≤ w.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]
    have hinv_pos : 0 < Λ⁻¹ := inv_pos.mpr hΛ0
    have hinv_lt1 : Λ⁻¹ < 1 := by simpa [one_div] using h1Λ_lt1
    nlinarith
  have hgz_eq : g z = (((1 / Λ : ℝ) : ℂ) + w) / (1 + ((1 / Λ : ℝ) : ℂ) * w) := by
    rw [eq_div_iff hden2_ne]
    apply mul_right_cancel₀ hden_ne
    have hw_mul : w * (1 - ((1 / Λ : ℝ) : ℂ) * g z) = g z - ((1 / Λ : ℝ) : ℂ) :=
      div_mul_cancel₀ _ hden_ne
    calc
      g z * (1 + ((1 / Λ : ℝ) : ℂ) * w) * (1 - ((1 / Λ : ℝ) : ℂ) * g z)
        = g z * (1 - ((1 / Λ : ℝ) : ℂ) * g z) +
            g z * ((1 / Λ : ℝ) : ℂ) * (w * (1 - ((1 / Λ : ℝ) : ℂ) * g z)) := by ring
      _ = g z * (1 - ((1 / Λ : ℝ) : ℂ) * g z) +
            g z * ((1 / Λ : ℝ) : ℂ) * (g z - ((1 / Λ : ℝ) : ℂ)) := by rw [hw_mul]
      _ = ((1 / Λ : ℝ) : ℂ) * (1 - ((1 / Λ : ℝ) : ℂ) * g z) +
            (g z - ((1 / Λ : ℝ) : ℂ)) := by ring
      _ = ((1 / Λ : ℝ) : ℂ) * (1 - ((1 / Λ : ℝ) : ℂ) * g z) +
            w * (1 - ((1 / Λ : ℝ) : ℂ) * g z) := by rw [hw_mul]
      _ = (((1 / Λ : ℝ) : ℂ) + w) * (1 - ((1 / Λ : ℝ) : ℂ) * g z) := by ring
  have hmob := mobius_re_ge_of_norm_le h1Λ_pos h1Λ_lt1 hr1 hw_norm
  have hderiv_re : (deriv H z).re = Λ * (g z).re := by
    have : deriv H z = (Λ : ℂ) * g z := by
      dsimp [g]; exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hΛ0.ne')).symm
    rw [this, Complex.re_ofReal_mul]
  have hratio_eq : (1 / Λ - r) / (1 - (1 / Λ) * r) = (1 - Λ * r) / (Λ - r) := by
    field_simp [hΛ0.ne']
  rw [hderiv_re, hgz_eq, ← hratio_eq]
  exact mul_le_mul_of_nonneg_left hmob hΛ0.le

/-- If `H` is holomorphic on `ball 0 1` with `H'(0) = 1` and `|H'(z)| < Λ` (`Λ > 1`), then for
every `r ∈ (0, 1)` and `z₁, z₂ ∈ ball 0 r`,
`Λ * ((1 - Λ * r) / (Λ - r)) * ‖z₂ - z₁‖ ≤ ‖H z₂ - H z₁‖`. -/
theorem lem_schwarz_pick_deriv_lower_bound {H : ℂ → ℂ} {Λ r : ℝ}
    (hH : DifferentiableOn ℂ H (ball (0 : ℂ) 1)) (hH'0 : deriv H 0 = 1)
    (hΛ : 1 < Λ) (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv H z‖ < Λ)
    (hr : r ∈ Ioo (0 : ℝ) 1) {z₁ z₂ : ℂ}
    (hz₁ : z₁ ∈ ball (0 : ℂ) r) (hz₂ : z₂ ∈ ball (0 : ℂ) r) :
    Λ * ((1 - Λ * r) / (Λ - r)) * ‖z₂ - z₁‖ ≤ ‖H z₂ - H z₁‖ := by
  have hH_c1 : ContDiffOn ℝ 1 H (ball (0 : ℂ) r) :=
    (((hH.mono (ball_subset_ball hr.2.le)).analyticOnNhd isOpen_ball).contDiffOn
      isOpen_ball.uniqueDiffOn).restrict_scalars ℝ
  refine norm_sub_ge_of_re_wirtingerDeriv_sub_norm_conj_ge hH_c1 (fun z hz ↦ ?_) hz₁ hz₂
  have hz_ball : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr.2.le hz
  have hdiff_at : DifferentiableAt ℂ H z := hH.differentiableAt (isOpen_ball.mem_nhds hz_ball)
  have hw : TauCeti.wirtingerDeriv H z 1 = deriv H z := by
    rw [hdiff_at.wirtingerDeriv_eq_fderiv, ← hdiff_at.hasDerivAt.deriv]; rfl
  have hcw : TauCeti.conjWirtingerDeriv H z 1 = 0 := by
    rw [hdiff_at.conjWirtingerDeriv_eq_zero]; rfl
  rw [hw, hcw, norm_zero, sub_zero]
  rw [mem_ball, dist_zero_right] at hz
  exact schwarz_pick_deriv_re_ge hH hH'0 hΛ hbound hr.2 hz.le

/-- Exact evaluation of the radial Schwarz–Pick distortion integral: for `1 < Λ` and `r < 1`,
`Λ * ∫ t in 0..r, ((1 / Λ - t) / (1 - t / Λ)) = Λ^2 * r + (Λ^3 - Λ) * log (1 - r / Λ)`. -/
theorem integral_schwarz_pick_radial_eq {Λ r : ℝ} (hΛ : 1 < Λ) (hr : r < 1) :
    Λ * ∫ t in (0 : ℝ)..r, ((1 / Λ - t) / (1 - t / Λ)) =
      Λ ^ 2 * r + (Λ ^ 3 - Λ) * Real.log (1 - r / Λ) := by
  have hΛ0 : 0 < Λ := by linarith
  let Φ : ℝ → ℝ := fun u ↦ Λ ^ 2 * u + (Λ ^ 3 - Λ) * Real.log (1 - u / Λ)
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt Φ (Λ * ((1 / Λ - t) / (1 - t / Λ))) t := by
    intro t ht
    have ht_lt_Λ : t < Λ := by
      rcases Set.mem_uIcc.mp ht with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
    have hsub_ne : 1 - t / Λ ≠ 0 := by
      have : t / Λ < 1 := (div_lt_one hΛ0).mpr ht_lt_Λ
      linarith
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 - u / Λ) (-1 / Λ) t := by
      convert ((hasDerivAt_id t).div_const Λ).const_sub (1 : ℝ) using 1
      · ext x; simp
      · ring
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u / Λ)) ((-1 / Λ) / (1 - t / Λ)) t :=
      hlin.log hsub_ne
    have htot := ((hasDerivAt_id t).const_mul (Λ ^ 2)).add (hlog.const_mul (Λ ^ 3 - Λ))
    convert htot using 1
    · ext y; simp [Φ]
    · field_simp [hΛ0.ne', hsub_ne]
      ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ Λ * ((1 / Λ - t) / (1 - t / Λ)))
      MeasureTheory.volume 0 r := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_)
    have ht_lt_Λ : t < Λ := by
      rcases Set.mem_uIcc.mp ht with ⟨_, h2⟩ | ⟨h1, _⟩ <;> linarith
    have : t / Λ < 1 := (div_lt_one hΛ0).mpr ht_lt_Λ
    linarith
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  simp [Φ]

/-- If `H` is holomorphic on `ball 0 1` with `H(0) = 0`, `H'(0) = 1`, and `|H'(z)| < Λ` (`Λ > 1`),
then for every `r ∈ (0, 1)` and every boundary point `z' ∈ sphere 0 r`,
`Λ ^ 2 * r + (Λ ^ 3 - Λ) * Real.log (1 - r / Λ) ≤ ‖H z'‖`. -/
theorem lem_schwarz_pick_radial_lower_bound {H : ℂ → ℂ} {Λ r : ℝ}
    (hH : DifferentiableOn ℂ H (ball (0 : ℂ) 1)) (hH0 : H 0 = 0) (hH'0 : deriv H 0 = 1)
    (hΛ : 1 < Λ) (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv H z‖ < Λ)
    (hr : r ∈ Ioo (0 : ℝ) 1) {z' : ℂ} (hz' : z' ∈ sphere (0 : ℂ) r) :
    Λ ^ 2 * r + (Λ ^ 3 - Λ) * Real.log (1 - r / Λ) ≤ ‖H z'‖ := by
  have hr0 : 0 < r := hr.1
  have hr1 : r < 1 := hr.2
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ
  let u : ℂ := z' / (r : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, mem_sphere_zero_iff_norm.mp hz', Complex.norm_real,
      Real.norm_of_nonneg hr0.le, div_self hr0.ne']
  have hz'_eq : (r : ℂ) * u = z' := mul_div_cancel₀ z' (Complex.ofReal_ne_zero.mpr hr0.ne')
  have htu_norm : ∀ t ∈ Icc (0 : ℝ) r, ‖(t : ℂ) * u‖ = t := fun t ht ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hu_norm, mul_one]
  have htu_mem : ∀ t ∈ Icc (0 : ℝ) r, (t : ℂ) * u ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball, dist_zero_right, htu_norm t ht]
    exact ht.2.trans_lt hr1
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun s : ℝ ↦ H ((s : ℂ) * u)) (u * deriv H ((t : ℂ) * u)) t := by
    intro t ht
    rw [Set.uIcc_of_le hr0.le] at ht
    have hH_at := (hH.differentiableAt (isOpen_ball.mem_nhds (htu_mem t ht))).hasDerivAt
    have hγ : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * u) u t := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const u
    simpa [Function.comp_def, smul_eq_mul] using hH_at.scomp t hγ
  have hint_deriv : IntervalIntegrable (fun t : ℝ ↦ deriv H ((t : ℂ) * u))
      MeasureTheory.volume 0 r := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hr0.le]
    exact ((hH.analyticOnNhd isOpen_ball).deriv.continuousOn).comp (by fun_prop) htu_mem
  have hftc : H z' = u * ∫ t in (0 : ℝ)..r, deriv H ((t : ℂ) * u) := by
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint_deriv.const_mul u)
    rw [intervalIntegral.integral_const_mul, hz'_eq] at hsub
    simpa [hH0] using hsub.symm
  have hint_lhs : IntervalIntegrable (fun t : ℝ ↦ Λ * ((1 / Λ - t) / (1 - t / Λ)))
      MeasureTheory.volume 0 r := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hr0.le]
    refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ ?_)
    have : t / Λ < 1 := (div_lt_one hΛ0).mpr (ht.2.trans_lt (hr1.trans hΛ))
    linarith
  have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ (deriv H ((t : ℂ) * u)).re)
      MeasureTheory.volume 0 r :=
    ⟨Complex.reCLM.integrable_comp hint_deriv.1, Complex.reCLM.integrable_comp hint_deriv.2⟩
  have hmono : ∫ t in (0 : ℝ)..r, Λ * ((1 / Λ - t) / (1 - t / Λ)) ≤
      ∫ t in (0 : ℝ)..r, (deriv H ((t : ℂ) * u)).re := by
    refine intervalIntegral.integral_mono_on hr0.le hint_lhs hint_rhs fun t ht ↦ ?_
    have hre := schwarz_pick_deriv_re_ge hH hH'0 hΛ hbound (ht.2.trans_lt hr1) (htu_norm t ht).le
    have hratio : (1 / Λ - t) / (1 - t / Λ) = (1 - Λ * t) / (Λ - t) := by
      field_simp [hΛ0.ne']
    rwa [hratio]
  calc
    Λ ^ 2 * r + (Λ ^ 3 - Λ) * Real.log (1 - r / Λ)
      = Λ * ∫ t in (0 : ℝ)..r, ((1 / Λ - t) / (1 - t / Λ)) :=
        (integral_schwarz_pick_radial_eq hΛ hr1).symm
    _ = ∫ t in (0 : ℝ)..r, Λ * ((1 / Λ - t) / (1 - t / Λ)) :=
        (intervalIntegral.integral_const_mul _ _).symm
    _ ≤ ∫ t in (0 : ℝ)..r, (deriv H ((t : ℂ) * u)).re := hmono
    _ = (∫ t in (0 : ℝ)..r, deriv H ((t : ℂ) * u)).re :=
        Complex.reCLM.intervalIntegral_comp_comm hint_deriv
    _ ≤ ‖∫ t in (0 : ℝ)..r, deriv H ((t : ℂ) * u)‖ := Complex.re_le_norm _
    _ = ‖H z'‖ := by rw [hftc, norm_mul, hu_norm, one_mul]

/-- Counterexample showing that the radial Schwarz–Pick boundary lower bound fails without the
origin normalization `H(0) = 0`: for `H(z) = z - 1/4`, `Λ = 2`, `r = 1/4`, and
`z' = 1/4 ∈ sphere 0 (1/4)`, we have `H'(0) = 1` and `‖H'(z)‖ < 2` on `ball 0 1`, while
`‖H z'‖ = 0 < 2^2 * (1/4) + (2^3 - 2) * log (7/8)`. -/
theorem counterexample_lem_schwarz_pick_radial_without_zero :
    let H : ℂ → ℂ := fun z ↦ z - (1 / 4 : ℂ)
    DifferentiableOn ℂ H (ball (0 : ℂ) 1) ∧ deriv H 0 = 1 ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖deriv H z‖ < 2) ∧
      ((1 / 4 : ℂ) ∈ sphere (0 : ℂ) (1 / 4 : ℝ)) ∧
      (∀ w ∈ H '' sphere (0 : ℂ) (1 / 4 : ℝ), ‖H (1 / 4 : ℂ)‖ ≤ ‖w‖) ∧
      ‖H (1 / 4 : ℂ)‖ <
        (2 : ℝ) ^ 2 * (1 / 4 : ℝ) + ((2 : ℝ) ^ 3 - 2) * Real.log (1 - (1 / 4 : ℝ) / 2) := by
  intro H
  have hderiv : ∀ z : ℂ, deriv H z = 1 := fun z ↦ by
    simp [H]
  refine ⟨(differentiable_id.sub_const _).differentiableOn, hderiv 0, ?_, ?_, ?_, ?_⟩
  · intro z _; rw [hderiv z, norm_one]; norm_num
  · rw [mem_sphere_zero_iff_norm, norm_div, norm_one]; norm_num
  · intro w _; simp [H]
  · simp only [H, sub_self, norm_zero]
    have hlog : -(1 / 7 : ℝ) < Real.log (7 / 8 : ℝ) := by
      have h1 : Real.log ((7 / 8 : ℝ)⁻¹) < (7 / 8 : ℝ)⁻¹ - 1 :=
        Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)
      rw [Real.log_inv] at h1
      linarith
    have hval : (1 - (1 / 4 : ℝ) / 2) = 7 / 8 := by norm_num
    rw [hval]
    linarith

end Papers.arxiv_2508_17020


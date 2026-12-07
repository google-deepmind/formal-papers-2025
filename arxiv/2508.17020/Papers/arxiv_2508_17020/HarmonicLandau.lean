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

public import PaperLib.Analysis.HarmonicMapping.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2508_17020.Defs

import PaperLib.Analysis.HarmonicMapping.Bloch
import PaperLib.Analysis.HarmonicMapping.BoundaryDisc
import PaperLib.Analysis.HarmonicMapping.Colonna
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2508_17020.LandauCoeff
import Papers.arxiv_2508_17020.Lemmas

/-!
# Harmonic and Poly-Analytic Landau-Type Theorems

This module formalizes the three foundational Landau-type theorems in Section 1.1 of Allu, Biswas,
Mandal, and Yanagihara (`arXiv:2508.17020v2`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Chen–Gauthier–Hengartner Landau theorem for bounded harmonic mappings**
  (`theorem_A_harmonic_landau`): for a harmonic mapping `f` of the unit disk `𝔻` with `f(0) = 0`,
  `f_{\bar{z}}(0) = 0`, `f_z(0) = 1`, and `|f(z)| < M` on `𝔻`, the function
  `r ↦ (3 - r^2) / (r (1 - r^2))` on `(0, 1)` attains a unique minimum `m_min ∈ (6.85, 6.86)`, `f`
  is univalent on `𝔻_{r_0}` with `r_0 = π^2 / (16 m_min M)`, and `f(𝔻_{r_0})` contains the schlicht
  disk `𝔻_{R_0}` with `R_0 = r_0 / 2 = π^2 / (32 m_min M)`.
- **Chen–Gauthier–Hengartner Landau theorem under bounded maximal dilatation stretch**
  (`theorem_B_harmonic_landau`): for a harmonic mapping `f` of `𝔻` with `f(0) = 0`, `λ_f(0) = 1`,
  and `Λ_f(z) < Λ` on `𝔻`, we have `Λ > 1`, `f` is univalent on `𝔻_{r_1}` with
  `r_1 = π / (4 (1 + Λ))`, and `f(𝔻_{r_1})` contains the schlicht disk `𝔻_{R_1}` with
  `R_1 = r_1 / 2 = π / (8 (1 + Λ))`.
- **Abdulhadi–Hajj Landau theorem for bounded poly-analytic functions**
  (`theorem_C_polyAnalytic_landau`): for a poly-analytic function
  `F(z) = ∑_{k=0}^{m-1} \bar{z}^k f_k(z)` of order `m ≥ 2` on `𝔻` whose holomorphic components
  satisfy `f_k(0) = 0`, `f_k'(0) = 1`, and `|f_k(z)| ≤ M` (`M > 1`), there exists `r_3 ∈ (0, 1)`
  satisfying the characteristic rational equation such that `F` is univalent on `𝔻_{r_3}` and
  `F(𝔻_{r_3})` contains the schlicht disk `𝔻_{R_3}` of positive radius `R_3`.

## Main declarations

- `Papers.arxiv_2508_17020.theorem_A_harmonic_landau`
- `Papers.arxiv_2508_17020.theorem_B_harmonic_landau`
- `Papers.arxiv_2508_17020.theorem_C_polyAnalytic_landau`

## Source correspondence

Corresponds to Section 1.1 of `P9_Allu_Biswas_Mandal_Yanagihara.tex`
(`arXiv:2508.17020v2`):
- Classical Landau theorem and Bloch theorem (lines 113–117): canonical upstream
  `Complex.injOn_ball_classicalLandauRadius`,
  `Complex.isSchlichtDisk_classicalLandauSchlichtRadius`,
  `Complex.not_injOn_ball_classicalLandauExtremal_of_gt`,
  `Complex.classicalLandauSchlichtRadius_notMem_image_classicalLandauExtremal`, and
  `Complex.exists_pos_forall_hasSchlichtDisk_of_differentiableOn_ball` in
  `PaperLib.Analysis.HarmonicMapping.Bloch`.
- Theorem A (`\begin{theoA}\cite{CGH2000}`, lines 119–122): `theorem_A_harmonic_landau`.
- Theorem B (`\begin{theoB}\cite{CGH2000}`, lines 123–126): `theorem_B_harmonic_landau`.
- Theorem C (`\begin{theoC}\cite{AH2022}`, lines 133–140): `theorem_C_polyAnalytic_landau`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_17020

open Complex ComplexConjugate Filter Finset Metric Set Topology

/-! ### Minimum of `(3 - r^2) / (r (1 - r^2))` on `(0, 1)` -/

private noncomputable def cghRStar : ℝ :=
  Real.sqrt (4 - Real.sqrt 13)

private lemma sqrt_thirteen_bounds :
    (360555 / 100000 : ℝ) < Real.sqrt 13 ∧ Real.sqrt 13 < (360556 / 100000 : ℝ) := by
  have hsq : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg 13
  exact ⟨by nlinarith, by nlinarith⟩

private lemma cghRStar_bounds :
    (62804 / 100000 : ℝ) < cghRStar ∧ cghRStar < (62806 / 100000 : ℝ) ∧
      cghRStar ^ 2 = 4 - Real.sqrt 13 ∧ cghRStar ^ 4 - 8 * cghRStar ^ 2 + 3 = 0 := by
  obtain ⟨h13_lo, h13_hi⟩ := sqrt_thirteen_bounds
  have hsq : cghRStar ^ 2 = 4 - Real.sqrt 13 := by
    dsimp [cghRStar]
    exact Real.sq_sqrt (by linarith)
  have hnn : 0 ≤ cghRStar := Real.sqrt_nonneg _
  have hsq13 : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hquartic : cghRStar ^ 4 - 8 * cghRStar ^ 2 + 3 = 0 := by
    have hdiff : (4 - cghRStar ^ 2) ^ 2 = 13 := by
      have : 4 - cghRStar ^ 2 = Real.sqrt 13 := by linarith
      rw [this, hsq13]
    linear_combination hdiff
  exact ⟨by nlinarith, by nlinarith, hsq, hquartic⟩

private lemma isLeast_cgh_phi :
    let mStar : ℝ := (3 - cghRStar ^ 2) / (cghRStar * (1 - cghRStar ^ 2))
    IsLeast ((fun r : ℝ ↦ (3 - r ^ 2) / (r * (1 - r ^ 2))) '' Ioo (0 : ℝ) 1) mStar ∧
      mStar ∈ Ioo (685 / 100 : ℝ) (686 / 100 : ℝ) := by
  obtain ⟨hr_lo, hr_hi, hr_sq, hr4⟩ := cghRStar_bounds
  obtain ⟨h13_lo, h13_hi⟩ := sqrt_thirteen_bounds
  intro mStar
  have hr_mem : cghRStar ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1_sub_sq : 0 < 1 - cghRStar ^ 2 := by nlinarith
  have h3_sub_sq : 0 < 3 - cghRStar ^ 2 := by nlinarith
  have hden_star : 0 < cghRStar * (1 - cghRStar ^ 2) := mul_pos hr_mem.1 h1_sub_sq
  refine ⟨⟨⟨cghRStar, hr_mem, rfl⟩, ?_⟩, ?_⟩
  · rintro y ⟨r, ⟨hr0, hr1⟩, rfl⟩
    have h1r : 0 < 1 - r ^ 2 := by nlinarith
    have hden_r : 0 < r * (1 - r ^ 2) := mul_pos hr0 h1r
    rw [div_le_div_iff₀ hden_star hden_r]
    have hid :
        cghRStar *
            ((3 - r ^ 2) * (cghRStar * (1 - cghRStar ^ 2)) -
              (3 - cghRStar ^ 2) * (r * (1 - r ^ 2))) =
          (r - cghRStar) ^ 2 * (cghRStar * (3 - cghRStar ^ 2) * r + 3 * (1 - cghRStar ^ 2)) +
            (cghRStar * r - r ^ 2) * (cghRStar ^ 4 - 8 * cghRStar ^ 2 + 3) := by
      ring
    have hnonneg :
        0 ≤ cghRStar *
          ((3 - r ^ 2) * (cghRStar * (1 - cghRStar ^ 2)) -
            (3 - cghRStar ^ 2) * (r * (1 - r ^ 2))) := by
      rw [hid, hr4, mul_zero, add_zero]
      positivity
    exact le_of_sub_nonneg (nonneg_of_mul_nonneg_right hnonneg hr_mem.1)
  · dsimp [mStar]
    constructor
    · rw [lt_div_iff₀ hden_star]
      nlinarith
    · rw [div_lt_iff₀ hden_star]
      nlinarith

/-! ### Shared radial harmonic subdisc bridge -/

private lemma integral_id_zero_one : ∫ t in (0 : ℝ)..1, t = (1 / 2 : ℝ) := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
    intro t _
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) ((2 : ℝ) * t ^ 1) t := by
      simpa using hasDerivAt_pow 2 t
    convert (hpow.div_const (2 : ℝ)) using 1
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ t) MeasureTheory.volume 0 1 :=
    (continuous_id : Continuous (fun t : ℝ ↦ t)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  norm_num

private lemma harmonic_subdisc_univalent_and_schlicht {f h g : ℂ → ℂ} {R s L : ℝ}
    (hs : 0 < s) (hsR : s < R) (hs1 : s < 1) (hf0 : f 0 = 0)
    (hh : AnalyticOnNhd ℂ h (ball (0 : ℂ) R))
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) R))
    (hfg : ∀ z ∈ ball (0 : ℂ) 1, f z = h z + conj (g z))
    (hlam : 1 ≤ |‖deriv h 0‖ - ‖deriv g 0‖|)
    (hL : ∀ z ∈ closedBall (0 : ℂ) s, ‖deriv (deriv h) z‖ + ‖deriv (deriv g) z‖ ≤ L)
    (hLs : L * s < 1) :
    InjOn f (ball (0 : ℂ) s) ∧
      ball (0 : ℂ) (s / 2) ⊆ f '' ball (0 : ℂ) s ∧
      Complex.IsSchlichtDisk f 0 (s / 2) := by
  have hh_s : AnalyticOnNhd ℂ h (ball (0 : ℂ) s) := hh.mono (ball_subset_ball hsR.le)
  have hg_s : AnalyticOnNhd ℂ g (ball (0 : ℂ) s) := hg.mono (ball_subset_ball hsR.le)
  have hinj_hg : InjOn (fun z ↦ h z + conj (g z)) (ball (0 : ℂ) s) :=
    Complex.injOn_add_conj_ball_of_mul_lt hh_s hg_s hlam
      (fun z hz ↦ hL z (ball_subset_closedBall hz)) hs le_rfl hLs
  have hcl_sub1 : closedBall (0 : ℂ) s ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball hs1
  have hcl_subR : closedBall (0 : ℂ) s ⊆ ball (0 : ℂ) R := closedBall_subset_ball hsR
  have heq_cl : EqOn f (fun z ↦ h z + conj (g z)) (closedBall (0 : ℂ) s) :=
    fun z hz ↦ hfg z (hcl_sub1 hz)
  have hinj_f : InjOn f (ball (0 : ℂ) s) :=
    hinj_hg.congr (heq_cl.symm.mono ball_subset_closedBall)
  have hcont_hg : ContinuousOn (fun z ↦ h z + conj (g z)) (closedBall (0 : ℂ) s) :=
    (hh.continuousOn.mono hcl_subR).add
      (Complex.conjCLE.continuous.comp_continuousOn (hg.continuousOn.mono hcl_subR))
  have hcont_f : ContinuousOn f (closedBall (0 : ℂ) s) := hcont_hg.congr heq_cl
  have hsphere_lb : ∀ z' ∈ sphere (0 : ℂ) s, s / 2 ≤ ‖f z' - f 0‖ := by
    intro z' hz'
    have hz'_norm : ‖z'‖ = s := mem_sphere_zero_iff_norm.mp hz'
    let γ : ℝ → ℂ := fun t ↦ (t : ℂ) * z'
    have hγ_norm : ∀ t ∈ Icc (0 : ℝ) 1, ‖γ t‖ = t * s := fun t ht ↦ by
      dsimp [γ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, hz'_norm]
    have hγ_cl : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall (0 : ℂ) s := fun t ht ↦ by
      rw [mem_closedBall, dist_zero_right, hγ_norm t ht]
      nlinarith [ht.2]
    have hγ_R : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) R :=
      fun t ht ↦ hcl_subR (hγ_cl t ht)
    have hd_γ : ∀ t : ℝ, HasDerivAt γ z' t := fun t ↦ by
      simpa [γ] using Complex.ofRealCLM.hasDerivAt.mul_const z'
    have hd_F : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ ↦ h (γ u) + conj (g (γ u)))
          (deriv h (γ t) * z' + conj (deriv g (γ t) * z')) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hdh :=
        (((hh _ (hγ_R t ht)).differentiableAt.hasDerivAt).scomp t (hd_γ t)).congr_deriv
          (by rw [smul_eq_mul, mul_comm])
      have hdg :=
        (((hg _ (hγ_R t ht)).differentiableAt.hasDerivAt).scomp t (hd_γ t)).congr_deriv
          (by rw [smul_eq_mul, mul_comm])
      exact hdh.add (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hdg)
    have hγ_cont : ContinuousOn γ (Icc (0 : ℝ) 1) := by fun_prop
    have hcont_dF : ContinuousOn (fun t : ℝ ↦ deriv h (γ t) * z' + conj (deriv g (γ t) * z'))
        (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      have hch : ContinuousOn (fun t : ℝ ↦ deriv h (γ t) * z') (Icc (0 : ℝ) 1) :=
        (hh.deriv.continuousOn.comp hγ_cont hγ_R).mul continuousOn_const
      have hcg : ContinuousOn (fun t : ℝ ↦ conj (deriv g (γ t) * z')) (Icc (0 : ℝ) 1) :=
        Complex.conjCLE.continuous.comp_continuousOn
          ((hg.deriv.continuousOn.comp hγ_cont hγ_R).mul continuousOn_const)
      exact hch.add hcg
    have hftc :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd_F hcont_dF.intervalIntegrable
    let mainTerm : ℂ := deriv h 0 * z' + conj (deriv g 0 * z')
    let err : ℝ → ℂ := fun t ↦
      (deriv h (γ t) - deriv h 0) * z' + conj ((deriv g (γ t) - deriv g 0) * z')
    have herr_cont : ContinuousOn err (Set.uIcc (0 : ℝ) 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      have hch : ContinuousOn (fun t : ℝ ↦ (deriv h (γ t) - deriv h 0) * z') (Icc (0 : ℝ) 1) :=
        ((hh.deriv.continuousOn.comp hγ_cont hγ_R).sub continuousOn_const).mul continuousOn_const
      have hcg : ContinuousOn (fun t : ℝ ↦ conj ((deriv g (γ t) - deriv g 0) * z'))
          (Icc (0 : ℝ) 1) :=
        Complex.conjCLE.continuous.comp_continuousOn
          (((hg.deriv.continuousOn.comp hγ_cont hγ_R).sub continuousOn_const).mul
            continuousOn_const)
      exact hch.add hcg
    have hdiff_eq : f z' - f 0 = mainTerm + ∫ t in (0 : ℝ)..1, err t := by
      have hz'_cl : z' ∈ closedBall (0 : ℂ) s := sphere_subset_closedBall hz'
      have h0_cl : (0 : ℂ) ∈ closedBall (0 : ℂ) s := mem_closedBall_self hs.le
      rw [heq_cl hz'_cl, heq_cl h0_cl]
      have hγ0 : γ 0 = 0 := by simp [γ]
      have hγ1 : γ 1 = z' := by simp [γ]
      rw [← hγ1, ← hγ0, ← hftc]
      have hsplit : ∀ t : ℝ, deriv h (γ t) * z' + conj (deriv g (γ t) * z') = mainTerm + err t := by
        intro t; dsimp [mainTerm, err]; rw [sub_mul, sub_mul, map_sub]; ring
      rw [intervalIntegral.integral_congr fun t _ ↦ hsplit t,
        intervalIntegral.integral_add intervalIntegrable_const herr_cont.intervalIntegrable]
      simp
    have herr_le : ∀ t ∈ Icc (0 : ℝ) 1, ‖err t‖ ≤ L * s ^ 2 * t := by
      intro t ht
      have hu_cl : ∀ u ∈ Icc (0 : ℝ) 1, (u : ℂ) * γ t ∈ closedBall (0 : ℂ) s := fun u hu ↦ by
        rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hu.1, hγ_norm t ht]
        have hts : t * s ≤ s := mul_le_of_le_one_left hs.le ht.2
        have hts_nn : 0 ≤ t * s := mul_nonneg ht.1 hs.le
        exact (mul_le_of_le_one_left hts_nn hu.2).trans hts
      have hu_R : ∀ u ∈ Icc (0 : ℝ) 1, (u : ℂ) * γ t ∈ ball (0 : ℂ) R :=
        fun u hu ↦ hcl_subR (hu_cl u hu)
      have hh_inc := Complex.norm_deriv_sub_deriv_zero_le_mul_integral hh (hγ_R t ht)
      have hg_inc := Complex.norm_deriv_sub_deriv_zero_le_mul_integral hg (hγ_R t ht)
      have hint_h2 : IntervalIntegrable (fun u : ℝ ↦ ‖deriv (deriv h) ((u : ℂ) * γ t)‖)
          MeasureTheory.volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le zero_le_one]
        exact continuous_norm.comp_continuousOn
          (hh.deriv.deriv.continuousOn.comp (by fun_prop) hu_R)
      have hint_g2 : IntervalIntegrable (fun u : ℝ ↦ ‖deriv (deriv g) ((u : ℂ) * γ t)‖)
          MeasureTheory.volume 0 1 := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le zero_le_one]
        exact continuous_norm.comp_continuousOn
          (hg.deriv.deriv.continuousOn.comp (by fun_prop) hu_R)
      have hsum_int :
          (∫ u in (0 : ℝ)..1, ‖deriv (deriv h) ((u : ℂ) * γ t)‖) +
            (∫ u in (0 : ℝ)..1, ‖deriv (deriv g) ((u : ℂ) * γ t)‖) ≤ L := by
        rw [← intervalIntegral.integral_add hint_h2 hint_g2]
        have hle := intervalIntegral.integral_mono_on zero_le_one (hint_h2.add hint_g2)
          intervalIntegrable_const (fun u hu ↦ hL _ (hu_cl u hu))
        simpa using hle
      have hinc_sum : ‖deriv h (γ t) - deriv h 0‖ + ‖deriv g (γ t) - deriv g 0‖ ≤ L * s * t := by
        calc
          ‖deriv h (γ t) - deriv h 0‖ + ‖deriv g (γ t) - deriv g 0‖
            ≤ ‖γ t‖ *
                ((∫ u in (0 : ℝ)..1, ‖deriv (deriv h) ((u : ℂ) * γ t)‖) +
                  (∫ u in (0 : ℝ)..1, ‖deriv (deriv g) ((u : ℂ) * γ t)‖)) := by
              linarith [hh_inc, hg_inc]
          _ ≤ (t * s) * L := by
              rw [hγ_norm t ht]
              exact mul_le_mul_of_nonneg_left hsum_int (mul_nonneg ht.1 hs.le)
          _ = L * s * t := by ring
      calc
        ‖err t‖
          ≤ ‖(deriv h (γ t) - deriv h 0) * z'‖ + ‖conj ((deriv g (γ t) - deriv g 0) * z')‖ :=
            norm_add_le _ _
        _ = (‖deriv h (γ t) - deriv h 0‖ + ‖deriv g (γ t) - deriv g 0‖) * s := by
            rw [Complex.norm_conj, norm_mul, norm_mul, hz'_norm, add_mul]
        _ ≤ (L * s * t) * s := mul_le_mul_of_nonneg_right hinc_sum hs.le
        _ = L * s ^ 2 * t := by ring
    have hint_err_norm : IntervalIntegrable (fun t : ℝ ↦ ‖err t‖) MeasureTheory.volume 0 1 :=
      (continuous_norm.comp_continuousOn herr_cont).intervalIntegrable
    have hint_lin : IntervalIntegrable (fun t : ℝ ↦ L * s ^ 2 * t) MeasureTheory.volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable _ _
    have hint_ub : ‖∫ t in (0 : ℝ)..1, err t‖ ≤ L * s ^ 2 / 2 := by
      calc
        ‖∫ t in (0 : ℝ)..1, err t‖
          ≤ ∫ t in (0 : ℝ)..1, ‖err t‖ :=
            intervalIntegral.norm_integral_le_integral_norm zero_le_one
        _ ≤ ∫ t in (0 : ℝ)..1, L * s ^ 2 * t :=
            intervalIntegral.integral_mono_on zero_le_one hint_err_norm hint_lin herr_le
        _ = L * s ^ 2 * ∫ t in (0 : ℝ)..1, t := intervalIntegral.integral_const_mul _ _
        _ = L * s ^ 2 / 2 := by rw [integral_id_zero_one]; ring
    have hmain_lb : s ≤ ‖mainTerm‖ := by
      calc
        s = 1 * ‖z'‖ := by rw [one_mul, hz'_norm]
        _ ≤ |‖deriv h 0‖ - ‖deriv g 0‖| * ‖z'‖ := mul_le_mul_of_nonneg_right hlam (norm_nonneg _)
        _ ≤ ‖mainTerm‖ :=
            Complex.abs_norm_sub_norm_mul_le_norm_add_conj_mul (deriv h 0) (deriv g 0) z'
    have hrev : ‖mainTerm‖ - ‖∫ t in (0 : ℝ)..1, err t‖ ≤
        ‖mainTerm + ∫ t in (0 : ℝ)..1, err t‖ := by
      simpa [sub_neg_eq_add, norm_neg] using norm_sub_norm_le mainTerm (-∫ t in (0 : ℝ)..1, err t)
    rw [hdiff_eq]
    have hLs2 : L * s ^ 2 ≤ s := by nlinarith
    linarith
  have hball_sub : ball (0 : ℂ) (s / 2) ⊆ f '' ball (0 : ℂ) s :=
    ball_subset_image_ball_of_injOn hs hcont_f hinj_f hf0 fun z' hz' ↦ by
      simpa [hf0] using hsphere_lb z' hz'
  have hschlicht : Complex.IsSchlichtDisk f 0 (s / 2) := by
    have hsch := Complex.isSchlichtDisk_of_continuousOn_of_injOn_subdisc
      hs hs1.le (half_pos hs) hcont_f hinj_f hsphere_lb
    rwa [hf0] at hsch
  exact ⟨hinj_f, hball_sub, hschlicht⟩

/-! ### Bounded harmonic Landau theorem -/

/-- Landau-type theorem for bounded planar harmonic mappings of the unit disk: if `f` is harmonic
on `ball 0 1` with `f(0) = 0`, `f_{\bar{z}}(0) = 0`, `f_z(0) = 1`, and `‖f(z)‖ < M` on `ball 0 1`,
then `(3 - r^2) / (r * (1 - r^2))` has a unique minimum `m_min ∈ (6.85, 6.86)` on `(0, 1)`, `f` is
injective on `ball 0 r₀` for `r₀ = π^2 / (16 * m_min * M)`, and `f '' ball 0 r₀` contains the
schlicht disk `ball 0 R₀` of radius `R₀ = r₀ / 2 = π^2 / (32 * m_min * M)`. -/
theorem theorem_A_harmonic_landau {f : ℂ → ℂ} {M : ℝ}
    (hf : InnerProductSpace.HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0)
    (hfzb0 : TauCeti.conjWirtingerDeriv f 0 1 = 0)
    (hfz0 : TauCeti.wirtingerDeriv f 0 1 = 1)
    (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < M) :
    (∃! m_min : ℝ,
      IsLeast ((fun r : ℝ ↦ (3 - r ^ 2) / (r * (1 - r ^ 2))) '' Ioo (0 : ℝ) 1) m_min) ∧
    (∀ m_min : ℝ,
      IsLeast ((fun r : ℝ ↦ (3 - r ^ 2) / (r * (1 - r ^ 2))) '' Ioo (0 : ℝ) 1) m_min →
      let r₀ : ℝ := Real.pi ^ 2 / (16 * m_min * M)
      let R₀ : ℝ := Real.pi ^ 2 / (32 * m_min * M)
      m_min ∈ Ioo (685 / 100 : ℝ) (686 / 100 : ℝ) ∧ 0 < r₀ ∧ r₀ < 1 ∧ R₀ = r₀ / 2 ∧
        InjOn f (ball (0 : ℂ) r₀) ∧ ball (0 : ℂ) R₀ ⊆ f '' ball (0 : ℂ) r₀ ∧
        Complex.IsSchlichtDisk f 0 R₀) := by
  obtain ⟨hleast_star, hm_star_bounds⟩ := isLeast_cgh_phi
  let mStar : ℝ := (3 - cghRStar ^ 2) / (cghRStar * (1 - cghRStar ^ 2))
  refine ⟨⟨mStar, hleast_star, fun y hy ↦ hy.unique hleast_star⟩, ?_⟩
  intro m_min hm_least r₀ R₀
  have hm_eq : m_min = mStar := hm_least.unique hleast_star
  have hm_bounds : m_min ∈ Ioo (685 / 100 : ℝ) (686 / 100 : ℝ) := hm_eq ▸ hm_star_bounds
  have hm_pos : 0 < m_min := by linarith [hm_bounds.1]
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hM_pos : 0 < M := by
    have h0M := hbound 0 h0_ball
    rwa [hf0, norm_zero] at h0M
  obtain ⟨h, g, hh, hg, hg0, hfg⟩ :=
    Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf
  have hev0 : f =ᶠ[𝓝 (0 : ℂ)] fun w ↦ h w + conj (g w) :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0_ball) hfg
  have hdh0 : deriv h 0 = 1 := by
    have h1 : Complex.planarWirtingerDeriv f 0 = 1 := by
      rwa [Complex.planarWirtingerDeriv_apply]
    rw [hev0.planarWirtingerDeriv,
      Complex.planarWirtingerDeriv_add_conj (hh 0 h0_ball).differentiableAt
        (hg 0 h0_ball).differentiableAt] at h1
    exact h1
  have hdg0 : deriv g 0 = 0 := by
    have h1 : Complex.planarWirtingerDerivBar f 0 = 0 := by
      rwa [Complex.planarWirtingerDerivBar_apply]
    rw [hev0.planarWirtingerDerivBar,
      Complex.planarWirtingerDerivBar_add_conj (hh 0 h0_ball).differentiableAt
        (hg 0 h0_ball).differentiableAt] at h1
    simpa using congrArg conj h1
  have hfg_le : ∀ w ∈ ball (0 : ℂ) 1, ‖h w + conj (g w)‖ ≤ M := fun w hw ↦ by
    rw [← hfg w hw]; exact (hbound w hw).le
  have hcol1 : ∀ w ∈ ball (0 : ℂ) 1,
      ‖deriv h w‖ + ‖deriv g w‖ ≤ 4 * M / (Real.pi * (1 - ‖w‖ ^ 2)) := by
    intro w hw
    have hc := Complex.norm_deriv_add_norm_deriv_le_four_mul_div_pi
      hh.differentiableOn hg.differentiableOn hfg_le hw
    have hpi_pos := Real.pi_pos
    have h1w : 1 - ‖w‖ ^ 2 ≠ 0 := by
      have hw1 : ‖w‖ < 1 := by simpa [mem_ball, dist_zero_right] using hw
      nlinarith [norm_nonneg w]
    rwa [show 4 * M / Real.pi * (1 / (1 - ‖w‖ ^ 2)) =
      4 * M / (Real.pi * (1 - ‖w‖ ^ 2)) by field_simp [hpi_pos.ne', h1w]] at hc
  have hM_ge : Real.pi / 4 ≤ M := by
    have hc0 := hcol1 0 h0_ball
    rw [hdh0, hdg0, norm_one, norm_zero, add_zero] at hc0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      mul_one] at hc0
    have hpi := Real.pi_pos
    rw [one_le_div hpi] at hc0
    linarith
  have hr₀_pos : 0 < r₀ := by
    dsimp [r₀]
    have hpi := Real.pi_pos
    positivity
  have hr₀_lt_sixth : r₀ < 1 / 6 := by
    have hpi_pos := Real.pi_pos
    have hpi_lt4 := Real.pi_lt_four
    have hr₀_le : r₀ ≤ Real.pi / (4 * m_min) := by
      dsimp [r₀]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : Real.pi ^ 2 * (4 * m_min) = Real.pi * (4 * m_min * Real.pi) := by ring
      have h2 : Real.pi * (16 * m_min * M) = Real.pi * (4 * m_min * (4 * M)) := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hpi_pos.le
    have hlt : Real.pi / (4 * m_min) < 1 / 6 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [hm_bounds.1]
    exact hr₀_le.trans_lt hlt
  have hr₀_lt1 : r₀ < 1 := hr₀_lt_sixth.trans (by norm_num)
  have hR₀_eq : R₀ = r₀ / 2 := by dsimp [R₀, r₀]; ring
  obtain ⟨hr_lo, hr_hi, _, _⟩ := cghRStar_bounds
  have hrStar_pos : 0 < cghRStar := by linarith
  have hrStar_lt1 : cghRStar < 1 := by linarith
  have hr₀_lt_rStar : r₀ < cghRStar := hr₀_lt_sixth.trans (by linarith)
  have h1_rStar_sq : 0 < 1 - cghRStar ^ 2 := by nlinarith
  let H₁ : ℂ → ℂ := fun ζ ↦ deriv h ((cghRStar : ℂ) * ζ)
  let G₁ : ℂ → ℂ := fun ζ ↦ deriv g ((cghRStar : ℂ) * ζ)
  have hscale_mem : ∀ ζ ∈ ball (0 : ℂ) 1, (cghRStar : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
    intro ζ hζ
    rw [mem_ball, dist_zero_right] at hζ ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrStar_pos.le]
    nlinarith [norm_nonneg ζ]
  have hH₁_diff : DifferentiableOn ℂ H₁ (ball (0 : ℂ) 1) :=
    hh.deriv.differentiableOn.comp ((differentiable_id.const_mul _).differentiableOn) hscale_mem
  have hG₁_diff : DifferentiableOn ℂ G₁ (ball (0 : ℂ) 1) :=
    hg.deriv.differentiableOn.comp ((differentiable_id.const_mul _).differentiableOn) hscale_mem
  let C₁ : ℝ := 4 * M / (Real.pi * (1 - cghRStar ^ 2))
  have hHG₁_bound : ∀ ζ ∈ ball (0 : ℂ) 1, ‖H₁ ζ + conj (G₁ ζ)‖ ≤ C₁ := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ < 1 := by simpa [mem_ball, dist_zero_right] using hζ
    have hw_norm : ‖(cghRStar : ℂ) * ζ‖ < cghRStar := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrStar_pos.le]
      exact mul_lt_of_lt_one_right hrStar_pos hζ_norm
    have h1_w : 1 - cghRStar ^ 2 ≤ 1 - ‖(cghRStar : ℂ) * ζ‖ ^ 2 := by
      nlinarith [norm_nonneg ((cghRStar : ℂ) * ζ)]
    calc
      ‖H₁ ζ + conj (G₁ ζ)‖ ≤ ‖H₁ ζ‖ + ‖conj (G₁ ζ)‖ := norm_add_le _ _
      _ = ‖deriv h ((cghRStar : ℂ) * ζ)‖ + ‖deriv g ((cghRStar : ℂ) * ζ)‖ := by
          simp [H₁, G₁]
      _ ≤ 4 * M / (Real.pi * (1 - ‖(cghRStar : ℂ) * ζ‖ ^ 2)) :=
          hcol1 _ (hscale_mem ζ hζ)
      _ ≤ C₁ := by
          dsimp [C₁]
          have hpi := Real.pi_pos
          exact div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left h1_w hpi.le)
  let L₀ : ℝ :=
    (16 * M / Real.pi ^ 2) * (cghRStar / ((cghRStar ^ 2 - r₀ ^ 2) * (1 - cghRStar ^ 2)))
  have hdiff_rStar_r₀ : 0 < cghRStar ^ 2 - r₀ ^ 2 := by nlinarith
  have hL₀_bound : ∀ z ∈ closedBall (0 : ℂ) r₀,
      ‖deriv (deriv h) z‖ + ‖deriv (deriv g) z‖ ≤ L₀ := by
    intro z hz
    have hz_norm : ‖z‖ ≤ r₀ := by simpa [mem_closedBall, dist_zero_right] using hz
    let ζ : ℂ := z / (cghRStar : ℂ)
    have hrStar_c_ne : (cghRStar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrStar_pos.ne'
    have hζ_norm : ‖ζ‖ = ‖z‖ / cghRStar := by
      dsimp [ζ]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hrStar_pos.le]
    have hζ_mem : ζ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, hζ_norm, div_lt_one hrStar_pos]
      exact hz_norm.trans_lt hr₀_lt_rStar
    have hmul_ζ : (cghRStar : ℂ) * ζ = z := mul_div_cancel₀ z hrStar_c_ne
    have hz_ball1 : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right]
      exact (hz_norm.trans_lt hr₀_lt_rStar).trans hrStar_lt1
    have hdH₁ : deriv H₁ ζ = deriv (deriv h) z * (cghRStar : ℂ) := by
      have h1 : HasDerivAt (fun w : ℂ ↦ (cghRStar : ℂ) * w) (cghRStar : ℂ) ζ := by
        simpa using (hasDerivAt_id ζ).const_mul (cghRStar : ℂ)
      have h2 : HasDerivAt (deriv h) (deriv (deriv h) ((cghRStar : ℂ) * ζ))
          ((cghRStar : ℂ) * ζ) := by
        rw [hmul_ζ]; exact (hh.deriv z hz_ball1).differentiableAt.hasDerivAt
      have hc := (h2.comp ζ h1).deriv
      change deriv H₁ ζ = deriv (deriv h) ((cghRStar : ℂ) * ζ) * (cghRStar : ℂ) at hc
      rwa [hmul_ζ] at hc
    have hdG₁ : deriv G₁ ζ = deriv (deriv g) z * (cghRStar : ℂ) := by
      have h1 : HasDerivAt (fun w : ℂ ↦ (cghRStar : ℂ) * w) (cghRStar : ℂ) ζ := by
        simpa using (hasDerivAt_id ζ).const_mul (cghRStar : ℂ)
      have h2 : HasDerivAt (deriv g) (deriv (deriv g) ((cghRStar : ℂ) * ζ))
          ((cghRStar : ℂ) * ζ) := by
        rw [hmul_ζ]; exact (hg.deriv z hz_ball1).differentiableAt.hasDerivAt
      have hc := (h2.comp ζ h1).deriv
      change deriv G₁ ζ = deriv (deriv g) ((cghRStar : ℂ) * ζ) * (cghRStar : ℂ) at hc
      rwa [hmul_ζ] at hc
    have hcol2 := Complex.norm_deriv_add_norm_deriv_le_four_mul_div_pi
      hH₁_diff hG₁_diff hHG₁_bound hζ_mem
    rw [hdH₁, hdG₁, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hrStar_pos.le, ← add_mul, hζ_norm] at hcol2
    have h1_ζ_pos : 0 < 1 - (‖z‖ / cghRStar) ^ 2 := by
      have hlt : ‖z‖ / cghRStar < 1 := (div_lt_one hrStar_pos).mpr (hz_norm.trans_lt hr₀_lt_rStar)
      have hsq : (‖z‖ / cghRStar) ^ 2 < 1 := by
        nlinarith [div_nonneg (norm_nonneg z) hrStar_pos.le]
      linarith
    have hdiv2 :
        ‖deriv (deriv h) z‖ + ‖deriv (deriv g) z‖ ≤
          (16 * M / Real.pi ^ 2) *
            (cghRStar / ((cghRStar ^ 2 - ‖z‖ ^ 2) * (1 - cghRStar ^ 2))) := by
      have hpi := Real.pi_pos
      have hrhs_eq :
          4 * C₁ / Real.pi * (1 / (1 - (‖z‖ / cghRStar) ^ 2)) / cghRStar =
            (16 * M / Real.pi ^ 2) *
              (cghRStar / ((cghRStar ^ 2 - ‖z‖ ^ 2) * (1 - cghRStar ^ 2))) := by
        dsimp [C₁]
        have hdiff_z : cghRStar ^ 2 - ‖z‖ ^ 2 ≠ 0 := by
          have : ‖z‖ < cghRStar := hz_norm.trans_lt hr₀_lt_rStar
          nlinarith [norm_nonneg z]
        field_simp [hpi.ne', h1_rStar_sq.ne', hrStar_pos.ne', h1_ζ_pos.ne', hdiff_z]
        ring
      rw [← hrhs_eq, le_div_iff₀ hrStar_pos]
      exact hcol2
    refine hdiv2.trans ?_
    dsimp [L₀]
    have hpi := Real.pi_pos
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact div_le_div_of_nonneg_left hrStar_pos.le
      (mul_pos hdiff_rStar_r₀ h1_rStar_sq)
      (mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg z]) h1_rStar_sq.le)
  have hL₀_mul_lt1 : L₀ * r₀ < 1 := by
    have hfrac_lt :
        cghRStar / ((cghRStar ^ 2 - r₀ ^ 2) * (1 - cghRStar ^ 2)) < m_min := by
      rw [hm_eq]
      dsimp [mStar]
      rw [div_lt_div_iff₀ (mul_pos hdiff_rStar_r₀ h1_rStar_sq)
        (mul_pos hrStar_pos h1_rStar_sq)]
      nlinarith [hr_lo, hr_hi, hr₀_lt_sixth, hr₀_pos]
    have hpi := Real.pi_pos
    calc
      L₀ * r₀
        < ((16 * M / Real.pi ^ 2) * m_min) * r₀ := by
          dsimp [L₀]
          exact mul_lt_mul_of_pos_right
            (mul_lt_mul_of_pos_left hfrac_lt (by positivity)) hr₀_pos
      _ = 1 := by
          dsimp [r₀]
          field_simp [hpi.ne', hm_pos.ne', hM_pos.ne']
  have hlam1 : 1 ≤ |‖deriv h 0‖ - ‖deriv g 0‖| := by
    rw [hdh0, hdg0, norm_one, norm_zero, sub_zero, abs_one]
  obtain ⟨hinj, hball_sub, hsch⟩ := harmonic_subdisc_univalent_and_schlicht
    hr₀_pos hr₀_lt1 hr₀_lt1 hf0 hh hg hfg hlam1 hL₀_bound hL₀_mul_lt1
  rw [← hR₀_eq] at hball_sub hsch
  exact ⟨hm_bounds, hr₀_pos, hr₀_lt1, hR₀_eq, hinj, hball_sub, hsch⟩

/-! ### Harmonic Landau theorem under bounded maximal directional stretch -/

/-- Landau-type theorem for planar harmonic mappings with bounded maximal directional stretch: if
`f` is harmonic on `ball 0 1` with `f(0) = 0`, minimal directional stretch `λ_f(0) = 1`, and
maximal directional stretch `Λ_f(z) < Λ` on `ball 0 1`, then `1 < Λ`, `f` is injective on
`ball 0 r₁` with `r₁ = π / (4 * (1 + Λ))`, and `f '' ball 0 r₁` contains the schlicht disk
`ball 0 R₁` of radius `R₁ = r₁ / 2 = π / (8 * (1 + Λ))`. -/
theorem theorem_B_harmonic_landau {f : ℂ → ℂ} {Λ : ℝ}
    (hf : InnerProductSpace.HarmonicOnNhd f (ball (0 : ℂ) 1))
    (hf0 : f 0 = 0)
    (hlam0 : Complex.minDirectionalStretch f 0 = 1)
    (hLam : ∀ z ∈ ball (0 : ℂ) 1, Complex.maxDirectionalStretch f z < Λ) :
    let r₁ : ℝ := Real.pi / (4 * (1 + Λ))
    let R₁ : ℝ := Real.pi / (8 * (1 + Λ))
    1 < Λ ∧ 0 < r₁ ∧ r₁ < 1 ∧ R₁ = r₁ / 2 ∧
      InjOn f (ball (0 : ℂ) r₁) ∧ ball (0 : ℂ) R₁ ⊆ f '' ball (0 : ℂ) r₁ ∧
      Complex.IsSchlichtDisk f 0 R₁ := by
  intro r₁ R₁
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have h1_lt_Λ : 1 < Λ := by
    have hle : Complex.minDirectionalStretch f 0 ≤ Complex.maxDirectionalStretch f 0 := by
      rw [Complex.minDirectionalStretch_apply, Complex.maxDirectionalStretch_apply]
      have ha : 0 ≤ ‖Complex.planarWirtingerDeriv f 0‖ := norm_nonneg _
      have hb : 0 ≤ ‖Complex.planarWirtingerDerivBar f 0‖ := norm_nonneg _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [hlam0, hLam 0 h0_ball]
  have hpi_pos := Real.pi_pos
  have hpi_lt4 := Real.pi_lt_four
  have hr₁_pos : 0 < r₁ := by dsimp [r₁]; positivity
  have hr₁_lt1 : r₁ < 1 := by
    dsimp [r₁]
    rw [div_lt_one (by positivity)]
    linarith
  have hR₁_eq : R₁ = r₁ / 2 := by
    dsimp [R₁, r₁]
    have h1Λ : (1 + Λ : ℝ) ≠ 0 := by linarith
    field_simp [h1Λ]
    ring
  obtain ⟨h, g, hh, hg, _, hfg⟩ :=
    Complex.exists_analyticOnNhd_add_conj_of_harmonicOnNhd_ball hf
  have hlam_hg : 1 ≤ |‖deriv h 0‖ - ‖deriv g 0‖| := by
    have hev0 : f =ᶠ[𝓝 (0 : ℂ)] fun w ↦ h w + conj (g w) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0_ball) hfg
    have hm : Complex.minDirectionalStretch f 0 = |‖deriv h 0‖ - ‖deriv g 0‖| := by
      rw [Complex.minDirectionalStretch_apply, hev0.planarWirtingerDeriv,
        hev0.planarWirtingerDerivBar,
        Complex.planarWirtingerDeriv_add_conj (hh 0 h0_ball).differentiableAt
          (hg 0 h0_ball).differentiableAt,
        Complex.planarWirtingerDerivBar_add_conj (hh 0 h0_ball).differentiableAt
          (hg 0 h0_ball).differentiableAt,
        Complex.norm_conj]
    linarith [hlam0]
  have hderiv_bound : ∀ w ∈ ball (0 : ℂ) 1, ‖deriv h w + conj (deriv g w)‖ ≤ Λ := by
    intro w hw
    have hevw : f =ᶠ[𝓝 w] fun z ↦ h z + conj (g z) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw) hfg
    have hmax : Complex.maxDirectionalStretch f w = ‖deriv h w‖ + ‖deriv g w‖ := by
      rw [Complex.maxDirectionalStretch_apply, hevw.planarWirtingerDeriv,
        hevw.planarWirtingerDerivBar,
        Complex.planarWirtingerDeriv_add_conj (hh w hw).differentiableAt
          (hg w hw).differentiableAt,
        Complex.planarWirtingerDerivBar_add_conj (hh w hw).differentiableAt
          (hg w hw).differentiableAt,
        Complex.norm_conj]
    calc
      ‖deriv h w + conj (deriv g w)‖
        ≤ ‖deriv h w‖ + ‖conj (deriv g w)‖ := norm_add_le _ _
      _ = Complex.maxDirectionalStretch f w := by rw [Complex.norm_conj, hmax]
      _ ≤ Λ := (hLam w hw).le
  have h1_r₁_sq_gt : Λ / (1 + Λ) < 1 - r₁ ^ 2 := by
    have hr₁_sq_lt : r₁ ^ 2 < 1 / (1 + Λ) := by
      dsimp [r₁]
      rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hpi_sq : Real.pi ^ 2 < 16 := by nlinarith
      nlinarith
    have hsum : 1 - 1 / (1 + Λ) = Λ / (1 + Λ) := by
      field_simp [show (1 + Λ : ℝ) ≠ 0 by linarith]
      ring
    linarith
  have h1_r₁_sq_pos : 0 < 1 - r₁ ^ 2 := lt_trans (by positivity) h1_r₁_sq_gt
  let L₁ : ℝ := 4 * Λ / (Real.pi * (1 - r₁ ^ 2))
  have hL₁_bound : ∀ z ∈ closedBall (0 : ℂ) r₁,
      ‖deriv (deriv h) z‖ + ‖deriv (deriv g) z‖ ≤ L₁ := by
    intro z hz
    have hz_norm : ‖z‖ ≤ r₁ := by simpa [mem_closedBall, dist_zero_right] using hz
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right]; exact hz_norm.trans_lt hr₁_lt1
    have hcol := Complex.norm_deriv_add_norm_deriv_le_four_mul_div_pi
      hh.deriv.differentiableOn hg.deriv.differentiableOn hderiv_bound hz_ball
    rw [show 4 * Λ / Real.pi * (1 / (1 - ‖z‖ ^ 2)) =
      4 * Λ / (Real.pi * (1 - ‖z‖ ^ 2)) by
        have h1z : 1 - ‖z‖ ^ 2 ≠ 0 := by
          have : ‖z‖ < 1 := by simpa [mem_ball, dist_zero_right] using hz_ball
          nlinarith [norm_nonneg z]
        field_simp [hpi_pos.ne', h1z]] at hcol
    refine hcol.trans ?_
    dsimp [L₁]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hpi_pos h1_r₁_sq_pos)
      (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg z]) hpi_pos.le)
  have hL₁_mul_lt1 : L₁ * r₁ < 1 := by
    have heq : L₁ * r₁ = (Λ / (1 + Λ)) / (1 - r₁ ^ 2) := by
      dsimp [L₁, r₁]
      have h1Λ : (1 + Λ : ℝ) ≠ 0 := by linarith
      field_simp [hpi_pos.ne', h1_r₁_sq_pos.ne', h1Λ]
    rw [heq, div_lt_one h1_r₁_sq_pos]
    exact h1_r₁_sq_gt
  obtain ⟨hinj, hball_sub, hsch⟩ := harmonic_subdisc_univalent_and_schlicht
    hr₁_pos hr₁_lt1 hr₁_lt1 hf0 hh hg hfg hlam_hg hL₁_bound hL₁_mul_lt1
  rw [← hR₁_eq] at hball_sub hsch
  exact ⟨h1_lt_Λ, hr₁_pos, hr₁_lt1, hR₁_eq, hinj, hball_sub, hsch⟩

/-! ### Power-series and continuity helpers -/

private lemma continuousOn_sum_finset {ι : Type*} (s : Finset ι) {g : ι → ℝ → ℝ} {S : Set ℝ}
    (hg : ∀ i ∈ s, ContinuousOn (g i) S) :
    ContinuousOn (fun r : ℝ ↦ ∑ i ∈ s, g i r) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
    have h1 : (fun r : ℝ ↦ ∑ i ∈ insert a s, g i r) = fun r : ℝ ↦ g a r + ∑ i ∈ s, g i r := by
      ext r; exact Finset.sum_insert ha
    rw [h1]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma hasSum_nat_add_one_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n) (1 / (1 - r) ^ 2) := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hgeom : HasSum (fun n : ℕ ↦ r ^ n) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
  have hs0 : Summable (fun n : ℕ ↦ (n : ℝ) * r ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hr0])
  have hs1 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n) := by
    convert hs0.add hgeom.summable using 1; ext n; push_cast; ring
  have hs0_shift : HasSum (fun n : ℕ ↦ (n : ℝ) * r ^ n)
      (r * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero, ← tsum_mul_left]
    have h := (hs1.mul_left r).hasSum
    convert h using 1; ext n; push_cast; rw [pow_succ']; ring
  have hS1_eq : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n = 1 / (1 - r) ^ 2 := by
    have hsub := hs1.hasSum.sub hs0_shift
    have hsub_eq : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n - (n : ℝ) * r ^ n) =
        fun n : ℕ ↦ r ^ n := by ext n; push_cast; ring
    rw [hsub_eq] at hsub
    have heq := hsub.unique hgeom
    have hprod : (1 - r) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n = (1 - r)⁻¹ := by linarith
    have hmul : (1 - r) * ((1 - r) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n) =
        (1 - r) * (1 - r)⁻¹ := congrArg (fun x ↦ (1 - r) * x) hprod
    rw [mul_inv_cancel₀ h1r_pos.ne'] at hmul
    rw [eq_div_iff (pow_ne_zero 2 h1r_pos.ne')]
    linarith [show (1 - r) * ((1 - r) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n) =
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * r ^ n) * (1 - r) ^ 2 by ring]
  rw [← hS1_eq]
  exact hs1.hasSum

private lemma hasSum_nat_add_two_mul_pow_C {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) (r * (2 - r) / (1 - r) ^ 2) := by
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  have hs1 := hasSum_nat_add_one_mul_pow hr0 hr1
  have hs2 : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) := by
    have h : Summable (fun n : ℕ ↦ ((n + 1 + 1 : ℕ) : ℝ) * r ^ (n + 1)) :=
      (summable_nat_add_iff 1).mpr hs1.summable
    convert h using 1
  have hshift : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * r ^ n)
      (1 + ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, zero_add, Nat.cast_one, one_mul, pow_zero,
      add_sub_cancel_left]
    exact hs2.hasSum
  have heq := hs1.unique hshift
  have hval : ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * r ^ (n + 1) = r * (2 - r) / (1 - r) ^ 2 := by
    have h1 : ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * r ^ (n + 1) = 1 / (1 - r) ^ 2 - 1 := by linarith
    rw [h1]
    field_simp [h1r_pos.ne']
    ring
  rw [← hval]
  exact hs2.hasSum

private lemma landau_component_bounds {g : ℂ → ℂ} {M r : ℝ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1)) (hg0 : g 0 = 0) (hg'0 : deriv g 0 = 1)
    (hM : 1 < M) (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M)
    (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r) :
    ‖g z - z‖ ≤ M * (r ^ 2 / (1 - r)) ∧
      ‖g z‖ ≤ M * (r / (1 - r)) ∧
      ‖deriv g z - 1‖ ≤ M * (r * (2 - r) / (1 - r) ^ 2) ∧
      ‖deriv g z‖ ≤ M / (1 - r) ^ 2 := by
  have hM_pos : 0 < M := zero_lt_one.trans hM
  obtain ⟨_, ha_ge2⟩ := lem_landau_coeff_bound hg hg0 (by rw [hg'0, norm_one]) hM_pos hbound
  let a : ℕ → ℂ := fun n ↦ iteratedDeriv n g 0 / (n.factorial : ℂ)
  have ha_le_M : ∀ n : ℕ, ‖a n‖ ≤ M := by
    intro n
    rcases n with _ | _ | n
    · simp [a, hg0, hM_pos.le]
    · simp [a, hg'0, hM.le]
    · have hle := ha_ge2 (n + 2) (by omega)
      have h1M : 0 < 1 / M := one_div_pos.mpr hM_pos
      dsimp [a]
      linarith
  have hz_norm : ‖z‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hz
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right]; exact hz_norm.trans_lt hr1
  have hs_val := Complex.hasSum_taylorSeries_on_ball hg hz_ball
  simp only [sub_zero, smul_eq_mul] at hs_val
  have hg_sub_z : ‖g z - z‖ ≤ M * (r ^ 2 / (1 - r)) := by
    have hs2 := (hasSum_nat_add_iff' 2).mpr hs_val
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero,
      Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero, hg0, pow_zero, Nat.factorial_one,
      iteratedDeriv_one, hg'0, pow_one, mul_one] at hs2
    have hhs_eq : HasSum (fun n : ℕ ↦ a (n + 2) * z ^ (n + 2)) (g z - z) := by
      convert hs2 using 1; ext n; dsimp [a]; ring
    have hgeom2 : HasSum (fun n : ℕ ↦ r ^ (n + 2)) (r ^ 2 / (1 - r)) := by
      convert (hasSum_geometric_of_lt_one hr0 hr1).mul_left (r ^ 2) using 1
      · ext n; rw [pow_add, mul_comm]
      · rw [div_eq_mul_inv]
    have hmaj := hgeom2.summable.mul_left M
    have hterm : ∀ n : ℕ, ‖a (n + 2) * z ^ (n + 2)‖ ≤ M * r ^ (n + 2) := fun n ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul (ha_le_M _) (pow_le_pow_left₀ (norm_nonneg _) hz_norm _)
        (pow_nonneg (norm_nonneg _) _) hM_pos.le
    rw [← hhs_eq.tsum_eq]
    calc
      ‖∑' n : ℕ, a (n + 2) * z ^ (n + 2)‖
        ≤ ∑' n : ℕ, ‖a (n + 2) * z ^ (n + 2)‖ :=
          norm_tsum_le_tsum_norm (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
      _ ≤ ∑' n : ℕ, M * r ^ (n + 2) :=
          (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm).tsum_le_tsum hterm hmaj
      _ = M * (r ^ 2 / (1 - r)) := by rw [tsum_mul_left, hgeom2.tsum_eq]
  have hg_val : ‖g z‖ ≤ M * (r / (1 - r)) := by
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    calc
      ‖g z‖ = ‖z + (g z - z)‖ := by ring_nf
      _ ≤ ‖z‖ + ‖g z - z‖ := norm_add_le _ _
      _ ≤ r + M * (r ^ 2 / (1 - r)) := add_le_add hz_norm hg_sub_z
      _ ≤ M * r + M * (r ^ 2 / (1 - r)) := by nlinarith
      _ = M * (r / (1 - r)) := by field_simp [h1r.ne']; ring
  have hg' : DifferentiableOn ℂ (deriv g) (ball (0 : ℂ) 1) :=
    ((hg.analyticOnNhd isOpen_ball).deriv).differentiableOn
  have hs_der := Complex.hasSum_taylorSeries_on_ball hg' hz_ball
  simp only [sub_zero, smul_eq_mul] at hs_der
  have hg_der_sub : ‖deriv g z - 1‖ ≤ M * (r * (2 - r) / (1 - r) ^ 2) := by
    have hs1 := (hasSum_nat_add_iff' 1).mpr hs_der
    simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one,
      iteratedDeriv_zero, hg'0, pow_zero, mul_one] at hs1
    have hhs_eq : HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * a (n + 2) * z ^ (n + 1))
        (deriv g z - 1) := by
      convert hs1 using 1
      ext n
      dsimp [a]
      rw [← iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
      have hn_ne : ((n + 1 + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac_ne : ((n + 1).factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hn2 : ((n + 2 : ℕ) : ℂ) = ((n + 1 + 1 : ℕ) : ℂ) := rfl
      rw [hn2]
      field_simp [hn_ne, hfac_ne]
    have hmaj := (hasSum_nat_add_two_mul_pow_C hr0 hr1).summable.mul_left M
    have hterm : ∀ n : ℕ, ‖((n + 2 : ℕ) : ℂ) * a (n + 2) * z ^ (n + 1)‖ ≤
        M * (((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) := fun n ↦ by
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      calc
        ((n + 2 : ℕ) : ℝ) * ‖a (n + 2)‖ * ‖z‖ ^ (n + 1)
          ≤ ((n + 2 : ℕ) : ℝ) * M * r ^ (n + 1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (ha_le_M _) (Nat.cast_nonneg _))
              (pow_le_pow_left₀ (norm_nonneg _) hz_norm _) (pow_nonneg (norm_nonneg _) _)
              (by positivity)
        _ = M * (((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) := by ring
    rw [← hhs_eq.tsum_eq]
    calc
      ‖∑' n : ℕ, ((n + 2 : ℕ) : ℂ) * a (n + 2) * z ^ (n + 1)‖
        ≤ ∑' n : ℕ, ‖((n + 2 : ℕ) : ℂ) * a (n + 2) * z ^ (n + 1)‖ :=
          norm_tsum_le_tsum_norm (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
      _ ≤ ∑' n : ℕ, M * (((n + 2 : ℕ) : ℝ) * r ^ (n + 1)) :=
          (hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm).tsum_le_tsum hterm hmaj
      _ = M * (r * (2 - r) / (1 - r) ^ 2) := by
          rw [tsum_mul_left, (hasSum_nat_add_two_mul_pow_C hr0 hr1).tsum_eq]
  have hg_der : ‖deriv g z‖ ≤ M / (1 - r) ^ 2 := by
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    calc
      ‖deriv g z‖ = ‖(1 : ℂ) + (deriv g z - 1)‖ := by ring_nf
      _ ≤ ‖(1 : ℂ)‖ + ‖deriv g z - 1‖ := norm_add_le _ _
      _ ≤ 1 + M * (r * (2 - r) / (1 - r) ^ 2) := by rw [norm_one]; linarith
      _ ≤ M + M * (r * (2 - r) / (1 - r) ^ 2) := by linarith
      _ = M / (1 - r) ^ 2 := by field_simp [h1r.ne']; ring
  exact ⟨hg_sub_z, hg_val, hg_der_sub, hg_der⟩

/-- Landau-type theorem for bounded poly-analytic functions of order `m ≥ 2` with normalized
holomorphic components: if `f_k` (`0 ≤ k < m`) are holomorphic on `ball 0 1` with `f_k(0) = 0`,
`f_k'(0) = 1`, and `‖f_k(z)‖ ≤ M` (`M > 1`), then there exists `r₃ ∈ (0, 1)` solving
`1 - M * (r₃ * (2 - r₃) / (1 - r₃)^2 + ∑_{k=1}^{m-1} r₃^k * (1 + k - k * r₃) / (1 - k * r₃)^2)`
`= 0` such that `F = polyAnalyticFun m f` is injective on `ball 0 r₃` and `F '' ball 0 r₃`
contains the schlicht disk `ball 0 R₃` of positive radius
`R₃ = r₃ - r₃^2 * ((1 - r₃^(m - 1)) / (1 - r₃)) - M * ∑_{k=0}^{m-1} r₃^(k + 2) / (1 - r₃)`. -/
theorem theorem_C_polyAnalytic_landau {m : ℕ} (hm : 2 ≤ m) {M : ℝ} (hM : 1 < M)
    {f : ℕ → ℂ → ℂ}
    (hf : ∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1))
    (hfk0 : ∀ k ∈ Finset.range m, f k 0 = 0)
    (hfk'0 : ∀ k ∈ Finset.range m, deriv (f k) 0 = 1)
    (hbound : ∀ k ∈ Finset.range m, ∀ z ∈ ball (0 : ℂ) 1, ‖f k z‖ ≤ M) :
    ∃ r₃ ∈ Ioo (0 : ℝ) 1,
      1 - M * (r₃ * (2 - r₃) / (1 - r₃) ^ 2 +
        ∑ k ∈ Finset.Ico 1 m,
          r₃ ^ k * (1 + (k : ℝ) - (k : ℝ) * r₃) / (1 - (k : ℝ) * r₃) ^ 2) = 0 ∧
      let R₃ : ℝ := r₃ - r₃ ^ 2 * ((1 - r₃ ^ (m - 1)) / (1 - r₃)) -
        M * ∑ k ∈ Finset.range m, r₃ ^ (k + 2) / (1 - r₃)
      0 < R₃ ∧ InjOn (polyAnalyticFun m f) (ball (0 : ℂ) r₃) ∧
        ball (0 : ℂ) R₃ ⊆ polyAnalyticFun m f '' ball (0 : ℂ) r₃ ∧
        Complex.IsSchlichtDisk (polyAnalyticFun m f) 0 R₃ := by
  have hM_pos : 0 < M := zero_lt_one.trans hM
  let K : ℝ := ((m - 1 : ℕ) : ℝ)
  have hK_ge1 : 1 ≤ K := by dsimp [K]; exact_mod_cast (show 1 ≤ m - 1 by omega)
  have hK_pos : 0 < K := zero_lt_one.trans_le hK_ge1
  have hinvK_pos : 0 < 1 / K := one_div_pos.mpr hK_pos
  have hinvK_le1 : 1 / K ≤ 1 := (div_le_one hK_pos).mpr hK_ge1
  let Φ : ℝ → ℝ := fun r ↦
    1 - M * (r * (2 - r) / (1 - r) ^ 2 +
      ∑ k ∈ Finset.Ico 1 m, r ^ k * (1 + (k : ℝ) - (k : ℝ) * r) / (1 - (k : ℝ) * r) ^ 2)
  have h1_kr_pos : ∀ {r : ℝ}, r ∈ Ico (0 : ℝ) (1 / K) → ∀ k ∈ Finset.Ico 1 m,
      0 < 1 - (k : ℝ) * r := by
    intro r hr k hk
    have hk_le : (k : ℝ) ≤ K := by
      dsimp [K]; exact_mod_cast (show k ≤ m - 1 by have := (Finset.mem_Ico.mp hk).2; omega)
    have hkr_lt : (k : ℝ) * r < 1 := by
      calc
        (k : ℝ) * r ≤ K * r := mul_le_mul_of_nonneg_right hk_le hr.1
        _ < K * (1 / K) := mul_lt_mul_of_pos_left hr.2 hK_pos
        _ = 1 := mul_one_div_cancel hK_pos.ne'
    linarith
  have hΦ0 : Φ 0 = 1 := by
    dsimp [Φ]
    have hsum0 : ∑ k ∈ Finset.Ico 1 m,
        (0 : ℝ) ^ k * (1 + (k : ℝ) - (k : ℝ) * 0) / (1 - (k : ℝ) * 0) ^ 2 = 0 :=
      sum_eq_zero fun k hk ↦ by
        simp [zero_pow (by have := (Finset.mem_Ico.mp hk).1; omega : k ≠ 0)]
    rw [hsum0]
    norm_num
  have hΦ_anti : StrictAntiOn Φ (Ico (0 : ℝ) (1 / K)) := by
    intro r₁ hr₁ r₂ hr₂ hr₁₂
    dsimp [Φ]
    have hr₁_lt1 : r₁ < 1 := hr₁.2.trans_le hinvK_le1
    have hr₂_lt1 : r₂ < 1 := hr₂.2.trans_le hinvK_le1
    have h1r₁ : 0 < 1 - r₁ := sub_pos.mpr hr₁_lt1
    have h1r₂ : 0 < 1 - r₂ := sub_pos.mpr hr₂_lt1
    have hq0_lt : r₁ * (2 - r₁) / (1 - r₁) ^ 2 < r₂ * (2 - r₂) / (1 - r₂) ^ 2 := by
      have hid : ∀ r : ℝ, 1 - r ≠ 0 → r * (2 - r) / (1 - r) ^ 2 = 1 / (1 - r) ^ 2 - 1 := by
        intro r hne; field_simp [hne]; ring
      rw [hid r₁ h1r₁.ne', hid r₂ h1r₂.ne']
      have hsq : (1 - r₂) ^ 2 < (1 - r₁) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
      linarith [one_div_lt_one_div_of_lt (sq_pos_of_pos h1r₂) hsq]
    have hsum_le :
        (∑ k ∈ Finset.Ico 1 m,
          r₁ ^ k * (1 + (k : ℝ) - (k : ℝ) * r₁) / (1 - (k : ℝ) * r₁) ^ 2) ≤
        ∑ k ∈ Finset.Ico 1 m,
          r₂ ^ k * (1 + (k : ℝ) - (k : ℝ) * r₂) / (1 - (k : ℝ) * r₂) ^ 2 := by
      refine sum_le_sum fun k hk ↦ ?_
      have hd₁ : 0 < 1 - (k : ℝ) * r₁ := h1_kr_pos hr₁ k hk
      have hd₂ : 0 < 1 - (k : ℝ) * r₂ := h1_kr_pos hr₂ k hk
      have hd_le : 1 - (k : ℝ) * r₂ ≤ 1 - (k : ℝ) * r₁ := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      have hsplit : ∀ r : ℝ, 1 - (k : ℝ) * r ≠ 0 →
          (1 + (k : ℝ) - (k : ℝ) * r) / (1 - (k : ℝ) * r) ^ 2 =
            1 / (1 - (k : ℝ) * r) + (k : ℝ) / (1 - (k : ℝ) * r) ^ 2 := by
        intro r hne; field_simp [hne]; ring
      have hrat_le :
          (1 + (k : ℝ) - (k : ℝ) * r₁) / (1 - (k : ℝ) * r₁) ^ 2 ≤
            (1 + (k : ℝ) - (k : ℝ) * r₂) / (1 - (k : ℝ) * r₂) ^ 2 := by
        rw [hsplit r₁ hd₁.ne', hsplit r₂ hd₂.ne']
        have h1 : 1 / (1 - (k : ℝ) * r₁) ≤ 1 / (1 - (k : ℝ) * r₂) :=
          one_div_le_one_div_of_le hd₂ hd_le
        have h2 : (k : ℝ) / (1 - (k : ℝ) * r₁) ^ 2 ≤ (k : ℝ) / (1 - (k : ℝ) * r₂) ^ 2 :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg k) (sq_pos_of_pos hd₂)
            (pow_le_pow_left₀ hd₂.le hd_le 2)
        linarith
      rw [mul_div_assoc, mul_div_assoc]
      have hnum_nn : 0 ≤ 1 + (k : ℝ) - (k : ℝ) * r₁ := by linarith [hd₁]
      exact mul_le_mul (pow_le_pow_left₀ hr₁.1 hr₁₂.le k) hrat_le
        (div_nonneg hnum_nn (sq_nonneg _)) (pow_nonneg hr₂.1 k)
    linarith [mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hq0_lt hsum_le) hM_pos]
  have hΦ_cont : ContinuousOn Φ (Ico (0 : ℝ) (1 / K)) := by
    dsimp [Φ]
    have hq0 : ContinuousOn (fun r : ℝ ↦ r * (2 - r) / (1 - r) ^ 2) (Ico (0 : ℝ) (1 / K)) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦
        pow_ne_zero 2 (sub_ne_zero.mpr (hr.2.trans_le hinvK_le1).ne')
    have hsum_c : ContinuousOn
        (fun r : ℝ ↦ ∑ k ∈ Finset.Ico 1 m,
          r ^ k * (1 + (k : ℝ) - (k : ℝ) * r) / (1 - (k : ℝ) * r) ^ 2)
        (Ico (0 : ℝ) (1 / K)) := by
      have hk_all : ∀ k ∈ Finset.Ico 1 m,
          ContinuousOn (fun r : ℝ ↦ r ^ k * (1 + (k : ℝ) - (k : ℝ) * r) / (1 - (k : ℝ) * r) ^ 2)
            (Ico (0 : ℝ) (1 / K)) := fun k hk ↦
        ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr ↦
          pow_ne_zero 2 (h1_kr_pos hr k hk).ne'
      exact continuousOn_sum_finset _ hk_all
    exact continuousOn_const.sub (continuousOn_const.mul (hq0.add hsum_c))
  have hΦ_neg : ∃ r_hi ∈ Ioo (0 : ℝ) (1 / K), Φ r_hi < 0 := by
    let C : ℝ := (1 / (2 * K)) ^ (m - 1)
    have hC_pos : 0 < C := by dsimp [C]; positivity
    set δ : ℝ := min (1 / 2 : ℝ) (Real.sqrt (C / 2))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    set r_hi : ℝ := (1 - δ) / K
    have hr_hi_pos : 0 < r_hi := div_pos (by linarith) hK_pos
    have hr_hi_lt : r_hi < 1 / K := (div_lt_div_iff_of_pos_right hK_pos).mpr (by linarith)
    have hr_hi_ico : r_hi ∈ Ico (0 : ℝ) (1 / K) := ⟨hr_hi_pos.le, hr_hi_lt⟩
    refine ⟨r_hi, ⟨hr_hi_pos, hr_hi_lt⟩, ?_⟩
    dsimp [Φ]
    have hq0_nn : 0 ≤ r_hi * (2 - r_hi) / (1 - r_hi) ^ 2 := by
      have hr_lt1 : r_hi < 1 := hr_hi_lt.trans_le hinvK_le1
      exact div_nonneg (mul_nonneg hr_hi_pos.le (by linarith)) (sq_nonneg _)
    have hm1_mem : m - 1 ∈ Finset.Ico 1 m := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hsingle :
        r_hi ^ (m - 1) * (1 + K - K * r_hi) / (1 - K * r_hi) ^ 2 ≤
          ∑ k ∈ Finset.Ico 1 m,
            r_hi ^ k * (1 + (k : ℝ) - (k : ℝ) * r_hi) / (1 - (k : ℝ) * r_hi) ^ 2 := by
      have hterm_nn : ∀ k ∈ Finset.Ico 1 m,
          0 ≤ r_hi ^ k * (1 + (k : ℝ) - (k : ℝ) * r_hi) / (1 - (k : ℝ) * r_hi) ^ 2 := by
        intro k hk
        have hd : 0 < 1 - (k : ℝ) * r_hi := h1_kr_pos hr_hi_ico k hk
        exact div_nonneg
          (mul_nonneg (pow_nonneg hr_hi_pos.le k)
            (by linarith [hd, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]))
          (sq_nonneg _)
      exact single_le_sum hterm_nn hm1_mem
    have hKr_eq : 1 - K * r_hi = δ := by
      dsimp [r_hi]; field_simp [hK_pos.ne']; ring
    have hr_hi_ge : 1 / (2 * K) ≤ r_hi := by
      dsimp [r_hi]
      rw [div_le_div_iff₀ (by positivity) hK_pos]
      nlinarith
    have hpow_ge : C ≤ r_hi ^ (m - 1) := pow_le_pow_left₀ (by positivity) hr_hi_ge (m - 1)
    have hδ_sq : δ ^ 2 ≤ C / 2 := by
      have hmin : δ ≤ Real.sqrt (C / 2) := min_le_right _ _
      calc
        δ ^ 2 ≤ Real.sqrt (C / 2) ^ 2 := sq_le_sq' (by linarith) hmin
        _ = C / 2 := Real.sq_sqrt (by positivity)
    have hterm_ge2 : 2 ≤ r_hi ^ (m - 1) * (1 + K - K * r_hi) / (1 - K * r_hi) ^ 2 := by
      have hnum_ge : 1 + δ ≤ 1 + K - K * r_hi := by linarith [hK_ge1]
      rw [hKr_eq, le_div_iff₀ (sq_pos_of_pos hδ_pos)]
      nlinarith
    linarith [mul_le_mul hM.le (by linarith : (2 : ℝ) ≤ r_hi * (2 - r_hi) / (1 - r_hi) ^ 2 +
      ∑ k ∈ Finset.Ico 1 m,
        r_hi ^ k * (1 + (k : ℝ) - (k : ℝ) * r_hi) / (1 - (k : ℝ) * r_hi) ^ 2)
      (by norm_num) hM_pos.le]
  obtain ⟨r_hi, hr_hi_mem, hΦ_r_hi⟩ := hΦ_neg
  obtain ⟨r₃, hr₃_icc, hΦ_r₃⟩ := intermediate_value_Icc' hr_hi_mem.1.le
    (hΦ_cont.mono (Icc_subset_Ico_right hr_hi_mem.2))
    ⟨hΦ_r_hi.le, by rw [hΦ0]; exact zero_le_one⟩
  have hr₃_ne0 : r₃ ≠ 0 := fun h0 ↦ by rw [h0, hΦ0] at hΦ_r₃; norm_num at hΦ_r₃
  have hr₃_pos : 0 < r₃ := lt_of_le_of_ne hr₃_icc.1 hr₃_ne0.symm
  have hr₃_lt_invK : r₃ < 1 / K := hr₃_icc.2.trans_lt hr_hi_mem.2
  have hr₃_lt1 : r₃ < 1 := hr₃_lt_invK.trans_le hinvK_le1
  have hr₃_ico : r₃ ∈ Ico (0 : ℝ) (1 / K) := ⟨hr₃_pos.le, hr₃_lt_invK⟩
  refine ⟨r₃, ⟨hr₃_pos, hr₃_lt1⟩, hΦ_r₃, ?_⟩
  intro R₃
  set F : ℂ → ℂ := polyAnalyticFun m f
  have h1r₃ : 0 < 1 - r₃ := sub_pos.mpr hr₃_lt1
  have hgeom_m1 : ∑ k ∈ Finset.Ico 1 m, r₃ ^ (k + 1) =
      r₃ ^ 2 * ((1 - r₃ ^ (m - 1)) / (1 - r₃)) := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hrew : (∑ x ∈ Finset.range (m - 1), r₃ ^ (1 + x + 1)) =
        r₃ ^ 2 * ∑ x ∈ Finset.range (m - 1), r₃ ^ x := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      have hexp : 1 + x + 1 = 2 + x := by omega
      rw [hexp, pow_add]
    rw [hrew, geom_sum_eq hr₃_lt1.ne]
    congr 1
    field_simp [h1r₃.ne', sub_ne_zero.mpr hr₃_lt1.ne]
    ring
  have hR₃_pos : 0 < R₃ := by
    have hr₃_eq :
        r₃ = M * (r₃ ^ 2 * (2 - r₃) / (1 - r₃) ^ 2) +
          ∑ k ∈ Finset.Ico 1 m,
            M * (r₃ ^ (k + 1) * (1 + (k : ℝ) - (k : ℝ) * r₃) / (1 - (k : ℝ) * r₃) ^ 2) := by
      have hmul : r₃ * Φ r₃ = 0 := by rw [hΦ_r₃, mul_zero]
      dsimp [Φ] at hmul
      have hexp :
          r₃ * (M * (r₃ * (2 - r₃) / (1 - r₃) ^ 2 +
              ∑ k ∈ Finset.Ico 1 m,
                r₃ ^ k * (1 + (k : ℝ) - (k : ℝ) * r₃) / (1 - (k : ℝ) * r₃) ^ 2)) =
            M * (r₃ ^ 2 * (2 - r₃) / (1 - r₃) ^ 2) +
              ∑ k ∈ Finset.Ico 1 m,
                M * (r₃ ^ (k + 1) * (1 + (k : ℝ) - (k : ℝ) * r₃) / (1 - (k : ℝ) * r₃) ^ 2) := by
        rw [mul_add]
        have ht1 : r₃ * (M * (r₃ * (2 - r₃) / (1 - r₃) ^ 2)) =
            M * (r₃ ^ 2 * (2 - r₃) / (1 - r₃) ^ 2) := by ring
        have ht2 : r₃ * (M * ∑ k ∈ Finset.Ico 1 m,
              r₃ ^ k * (1 + (k : ℝ) - (k : ℝ) * r₃) / (1 - (k : ℝ) * r₃) ^ 2) =
            ∑ k ∈ Finset.Ico 1 m,
              M * (r₃ ^ (k + 1) * (1 + (k : ℝ) - (k : ℝ) * r₃) / (1 - (k : ℝ) * r₃) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine sum_congr rfl fun k _ ↦ ?_
          rw [pow_succ']
          ring
        linarith
      linarith
    have hsplit_range :
        M * ∑ k ∈ Finset.range m, r₃ ^ (k + 2) / (1 - r₃) =
          M * (r₃ ^ 2 / (1 - r₃)) +
            ∑ k ∈ Finset.Ico 1 m, M * (r₃ ^ (k + 2) / (1 - r₃)) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m), mul_add,
        Finset.mul_sum]
    have hk0_lt : M * (r₃ ^ 2 / (1 - r₃)) < M * (r₃ ^ 2 * (2 - r₃) / (1 - r₃) ^ 2) := by
      refine mul_lt_mul_of_pos_left ?_ hM_pos
      rw [div_lt_div_iff₀ h1r₃ (sq_pos_of_pos h1r₃)]
      have hdiff : r₃ ^ 2 * (2 - r₃) * (1 - r₃) - r₃ ^ 2 * (1 - r₃) ^ 2 =
          r₃ ^ 2 * (1 - r₃) := by ring
      have hpos : 0 < r₃ ^ 2 * (1 - r₃) := by positivity
      linarith
    have hk_le :
        (∑ k ∈ Finset.Ico 1 m, (r₃ ^ (k + 1) + M * (r₃ ^ (k + 2) / (1 - r₃)))) ≤
          ∑ k ∈ Finset.Ico 1 m,
            M * (r₃ ^ (k + 1) * (1 + (k : ℝ) - (k : ℝ) * r₃) / (1 - (k : ℝ) * r₃) ^ 2) := by
      refine sum_le_sum fun k hk ↦ ?_
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Ico.mp hk).1
      have hdk : 0 < 1 - (k : ℝ) * r₃ := h1_kr_pos hr₃_ico k hk
      have hdk_le : 1 - (k : ℝ) * r₃ ≤ 1 - r₃ := by nlinarith
      have hstep1 :
          r₃ ^ (k + 1) + M * (r₃ ^ (k + 2) / (1 - r₃)) ≤ M * (r₃ ^ (k + 1) / (1 - r₃)) := by
        have hpow_pos : 0 < r₃ ^ (k + 1) := pow_pos hr₃_pos _
        have hid : M * r₃ ^ (k + 1) + M * (r₃ ^ (k + 2) / (1 - r₃)) =
            M * (r₃ ^ (k + 1) / (1 - r₃)) := by
          rw [pow_succ]; field_simp [h1r₃.ne']; ring
        linarith [mul_lt_mul_of_pos_right hM hpow_pos]
      have hstep2 :
          1 / (1 - r₃) ≤ (1 + (k : ℝ) - (k : ℝ) * r₃) / (1 - (k : ℝ) * r₃) ^ 2 := by
        have h1 : 1 / (1 - r₃) ≤ 1 / (1 - (k : ℝ) * r₃) :=
          one_div_le_one_div_of_le hdk hdk_le
        have h2 : 1 / (1 - (k : ℝ) * r₃) ≤
            (1 + (k : ℝ) - (k : ℝ) * r₃) / (1 - (k : ℝ) * r₃) ^ 2 := by
          have hsplit : (1 + (k : ℝ) - (k : ℝ) * r₃) / (1 - (k : ℝ) * r₃) ^ 2 =
              1 / (1 - (k : ℝ) * r₃) + (k : ℝ) / (1 - (k : ℝ) * r₃) ^ 2 := by
            field_simp [hdk.ne']; ring
          rw [hsplit]
          have : 0 ≤ (k : ℝ) / (1 - (k : ℝ) * r₃) ^ 2 := by positivity
          linarith
        exact h1.trans h2
      refine hstep1.trans ?_
      have hrew1 : M * (r₃ ^ (k + 1) / (1 - r₃)) = M * r₃ ^ (k + 1) * (1 / (1 - r₃)) := by ring
      have hrew2 :
          M * (r₃ ^ (k + 1) * (1 + (k : ℝ) - (k : ℝ) * r₃) / (1 - (k : ℝ) * r₃) ^ 2) =
            M * r₃ ^ (k + 1) * ((1 + (k : ℝ) - (k : ℝ) * r₃) / (1 - (k : ℝ) * r₃) ^ 2) := by
        ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left hstep2 (by positivity)
    dsimp [R₃]
    rw [← hgeom_m1, hsplit_range]
    have hsum_split :
        (∑ k ∈ Finset.Ico 1 m, (r₃ ^ (k + 1) + M * (r₃ ^ (k + 2) / (1 - r₃)))) =
          (∑ k ∈ Finset.Ico 1 m, r₃ ^ (k + 1)) +
            ∑ k ∈ Finset.Ico 1 m, M * (r₃ ^ (k + 2) / (1 - r₃)) :=
      Finset.sum_add_distrib
    linarith
  have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hF_c1 : ContDiffOn ℝ 1 F (ball (0 : ℂ) 1) :=
    contDiffOn_polyAnalyticFun isOpen_ball hf
  have hre_ge_Φ : ∀ {r : ℝ}, r ∈ Ioo (0 : ℝ) r₃ → ∀ z ∈ ball (0 : ℂ) r,
      Φ r ≤ (TauCeti.wirtingerDeriv F z 1).re - ‖TauCeti.conjWirtingerDeriv F z 1‖ := by
    intro r hr z hz
    have hr_lt1 : r < 1 := hr.2.trans hr₃_lt1
    have hr_ico : r ∈ Ico (0 : ℝ) (1 / K) := ⟨hr.1.le, hr.2.trans hr₃_lt_invK⟩
    have hz_cl : z ∈ closedBall (0 : ℂ) r := ball_subset_closedBall hz
    have hz_norm : ‖z‖ ≤ r := by simpa [mem_closedBall, dist_zero_right] using hz_cl
    have hz_ball1 : z ∈ ball (0 : ℂ) 1 := ball_subset_ball hr_lt1.le hz
    have hf_at : ∀ k ∈ Finset.range m, DifferentiableAt ℂ (f k) z :=
      fun k hk ↦ (hf k hk).differentiableAt (isOpen_ball.mem_nhds hz_ball1)
    have hFz : TauCeti.wirtingerDeriv F z 1 =
        deriv (f 0) z + ∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * deriv (f k) z := by
      rw [wirtingerDeriv_polyAnalyticFun hf_at, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m)]
      simp
    have hFzb : TauCeti.conjWirtingerDeriv F z 1 =
        ∑ k ∈ Finset.Ico 1 m, (k : ℂ) * (conj z) ^ (k - 1) * f k z :=
      conjWirtingerDeriv_polyAnalyticFun hf_at
    have hre_Fz :
        1 - ‖deriv (f 0) z - 1‖ - ∑ k ∈ Finset.Ico 1 m, ‖(conj z) ^ k * deriv (f k) z‖ ≤
          (TauCeti.wirtingerDeriv F z 1).re := by
      have hdecomp : TauCeti.wirtingerDeriv F z 1 =
          1 + ((deriv (f 0) z - 1) + ∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * deriv (f k) z) := by
        rw [hFz]; ring
      rw [hdecomp, Complex.add_re, Complex.one_re]
      have hneg := (abs_le.mp (Complex.abs_re_le_norm
        ((deriv (f 0) z - 1) + ∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * deriv (f k) z))).1
      have htri :
          ‖(deriv (f 0) z - 1) + ∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * deriv (f k) z‖ ≤
            ‖deriv (f 0) z - 1‖ + ∑ k ∈ Finset.Ico 1 m, ‖(conj z) ^ k * deriv (f k) z‖ :=
        (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
      linarith
    have hnorm_Fzb :
        ‖TauCeti.conjWirtingerDeriv F z 1‖ ≤
          ∑ k ∈ Finset.Ico 1 m, ‖(k : ℂ) * (conj z) ^ (k - 1) * f k z‖ := by
      rw [hFzb]; exact norm_sum_le _ _
    have hb0 := (landau_component_bounds (hf 0 h0_mem) (hfk0 0 h0_mem) (hfk'0 0 h0_mem) hM
      (hbound 0 h0_mem) hr.1.le hr_lt1 hz_cl).2.2.1
    have hsum_k :
        (∑ k ∈ Finset.Ico 1 m, ‖(conj z) ^ k * deriv (f k) z‖) +
          (∑ k ∈ Finset.Ico 1 m, ‖(k : ℂ) * (conj z) ^ (k - 1) * f k z‖) ≤
          ∑ k ∈ Finset.Ico 1 m,
            M * (r ^ k * (1 + (k : ℝ) - (k : ℝ) * r) / (1 - (k : ℝ) * r) ^ 2) := by
      rw [← Finset.sum_add_distrib]
      refine sum_le_sum fun k hk ↦ ?_
      have hk_range : k ∈ Finset.range m := Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      obtain ⟨_, hfk_val, _, hfk_der⟩ := landau_component_bounds (hf k hk_range)
        (hfk0 k hk_range) (hfk'0 k hk_range) hM (hbound k hk_range) hr.1.le hr_lt1 hz_cl
      have ht1 : ‖(conj z) ^ k * deriv (f k) z‖ ≤ r ^ k * (M / (1 - r) ^ 2) := by
        rw [norm_mul, norm_pow, Complex.norm_conj]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz_norm k) hfk_der
          (norm_nonneg _) (pow_nonneg hr.1.le k)
      have h1r : 0 < 1 - r := sub_pos.mpr hr_lt1
      have hmr_nn : 0 ≤ M * (r / (1 - r)) := mul_nonneg hM_pos.le (div_nonneg hr.1.le h1r.le)
      have ht2 : ‖(k : ℂ) * (conj z) ^ (k - 1) * f k z‖ ≤
          (k : ℝ) * r ^ (k - 1) * (M * (r / (1 - r))) := by
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_conj]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz_norm _)
            (Nat.cast_nonneg k))
          hfk_val (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hr.1.le _))
      have hcomb :
          r ^ k * (M / (1 - r) ^ 2) + (k : ℝ) * r ^ (k - 1) * (M * (r / (1 - r))) =
            M * (r ^ k * (1 + (k : ℝ) - (k : ℝ) * r) / (1 - r) ^ 2) := by
        have hpow_k : r ^ (k - 1) * r = r ^ k := by
          conv_rhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
        calc
          r ^ k * (M / (1 - r) ^ 2) + (k : ℝ) * r ^ (k - 1) * (M * (r / (1 - r)))
            = r ^ k * (M / (1 - r) ^ 2) + (k : ℝ) * M * (r ^ (k - 1) * r) / (1 - r) := by ring
          _ = r ^ k * (M / (1 - r) ^ 2) + (k : ℝ) * M * r ^ k / (1 - r) := by rw [hpow_k]
          _ = M * (r ^ k * (1 + (k : ℝ) - (k : ℝ) * r) / (1 - r) ^ 2) := by
              field_simp [h1r.ne']; ring
      have hdk : 0 < 1 - (k : ℝ) * r := h1_kr_pos hr_ico k hk
      have hdk_le : 1 - (k : ℝ) * r ≤ 1 - r := by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        nlinarith [hr.1]
      have hnum_nn : 0 ≤ 1 + (k : ℝ) - (k : ℝ) * r := by linarith [hdk]
      have hden_step :
          r ^ k * (1 + (k : ℝ) - (k : ℝ) * r) / (1 - r) ^ 2 ≤
            r ^ k * (1 + (k : ℝ) - (k : ℝ) * r) / (1 - (k : ℝ) * r) ^ 2 :=
        div_le_div_of_nonneg_left
          (mul_nonneg (pow_nonneg hr.1.le k) hnum_nn)
          (sq_pos_of_pos hdk) (pow_le_pow_left₀ hdk.le hdk_le 2)
      calc
        ‖(conj z) ^ k * deriv (f k) z‖ + ‖(k : ℂ) * (conj z) ^ (k - 1) * f k z‖
          ≤ r ^ k * (M / (1 - r) ^ 2) + (k : ℝ) * r ^ (k - 1) * (M * (r / (1 - r))) :=
            add_le_add ht1 ht2
        _ = M * (r ^ k * (1 + (k : ℝ) - (k : ℝ) * r) / (1 - r) ^ 2) := hcomb
        _ ≤ M * (r ^ k * (1 + (k : ℝ) - (k : ℝ) * r) / (1 - (k : ℝ) * r) ^ 2) :=
            mul_le_mul_of_nonneg_left hden_step hM_pos.le
    have hΦ_expand :
        Φ r = 1 - M * (r * (2 - r) / (1 - r) ^ 2) -
          ∑ k ∈ Finset.Ico 1 m,
            M * (r ^ k * (1 + (k : ℝ) - (k : ℝ) * r) / (1 - (k : ℝ) * r) ^ 2) := by
      dsimp [Φ]; rw [mul_add, Finset.mul_sum]; ring
    linarith
  have hinj_F : InjOn F (ball (0 : ℂ) r₃) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hz₁_n : ‖z₁‖ < r₃ := by simpa [mem_ball, dist_zero_right] using hz₁
    have hz₂_n : ‖z₂‖ < r₃ := by simpa [mem_ball, dist_zero_right] using hz₂
    set s : ℝ := (max ‖z₁‖ ‖z₂‖ + r₃) / 2
    have hs_pos : 0 < s := by
      dsimp [s]
      have hmax0 : 0 ≤ max ‖z₁‖ ‖z₂‖ := le_max_of_le_left (norm_nonneg z₁)
      linarith [hr₃_pos]
    have hs_lt : s < r₃ := by
      dsimp [s]; linarith [max_lt hz₁_n hz₂_n]
    have hz₁_s : z₁ ∈ ball (0 : ℂ) s := by
      rw [mem_ball, dist_zero_right]; dsimp [s]; linarith [le_max_left ‖z₁‖ ‖z₂‖]
    have hz₂_s : z₂ ∈ ball (0 : ℂ) s := by
      rw [mem_ball, dist_zero_right]; dsimp [s]; linarith [le_max_right ‖z₁‖ ‖z₂‖]
    have hΦ_s_pos : 0 < Φ s := by
      have hgt := hΦ_anti ⟨hs_pos.le, hs_lt.trans hr₃_lt_invK⟩ hr₃_ico hs_lt
      linarith [hΦ_r₃]
    have hlb := norm_sub_ge_of_re_wirtingerDeriv_sub_norm_conj_ge
      (hF_c1.mono (ball_subset_ball (hs_lt.trans hr₃_lt1).le))
      (fun z hz ↦ hre_ge_Φ ⟨hs_pos, hs_lt⟩ z hz) hz₁_s hz₂_s
    rw [heq, sub_self, norm_zero] at hlb
    have hnorm0 : ‖z₂ - z₁‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
  have hF0 : F 0 = 0 :=
    (polyAnalyticFun_zero (by omega : 1 ≤ m) f).trans (hfk0 0 h0_mem)
  have hsphere_F : ∀ z' ∈ sphere (0 : ℂ) r₃, R₃ ≤ ‖F z'‖ := by
    intro z' hz'
    have hz'_norm : ‖z'‖ = r₃ := mem_sphere_zero_iff_norm.mp hz'
    have hz'_cl : z' ∈ closedBall (0 : ℂ) r₃ := sphere_subset_closedBall hz'
    have hF_decomp :
        F z' = z' + ((f 0 z' - z') + ∑ k ∈ Finset.Ico 1 m, (conj z') ^ k * f k z') := by
      dsimp [F]
      rw [polyAnalyticFun_def, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m)]
      simp
      ring
    have hb0 := (landau_component_bounds (hf 0 h0_mem) (hfk0 0 h0_mem) (hfk'0 0 h0_mem) hM
      (hbound 0 h0_mem) hr₃_pos.le hr₃_lt1 hz'_cl).1
    have htail_ub :
        ‖∑ k ∈ Finset.Ico 1 m, (conj z') ^ k * f k z'‖ ≤
          ∑ k ∈ Finset.Ico 1 m, (r₃ ^ (k + 1) + M * (r₃ ^ (k + 2) / (1 - r₃))) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
      have hk_range : k ∈ Finset.range m := Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      have hbk := (landau_component_bounds (hf k hk_range) (hfk0 k hk_range) (hfk'0 k hk_range)
        hM (hbound k hk_range) hr₃_pos.le hr₃_lt1 hz'_cl).1
      have hfk_ub : ‖f k z'‖ ≤ r₃ + M * (r₃ ^ 2 / (1 - r₃)) := by
        calc
          ‖f k z'‖ = ‖z' + (f k z' - z')‖ := by ring_nf
          _ ≤ ‖z'‖ + ‖f k z' - z'‖ := norm_add_le _ _
          _ ≤ r₃ + M * (r₃ ^ 2 / (1 - r₃)) := by rw [hz'_norm]; linarith
      calc
        ‖(conj z') ^ k * f k z'‖
          = r₃ ^ k * ‖f k z'‖ := by rw [norm_mul, norm_pow, Complex.norm_conj, hz'_norm]
        _ ≤ r₃ ^ k * (r₃ + M * (r₃ ^ 2 / (1 - r₃))) :=
            mul_le_mul_of_nonneg_left hfk_ub (pow_nonneg hr₃_pos.le k)
        _ = r₃ ^ (k + 1) + M * (r₃ ^ (k + 2) / (1 - r₃)) := by
            rw [mul_add, ← pow_succ, show k + 2 = k + 1 + 1 by omega, pow_succ, pow_succ]
            ring
    have hsplit_range :
        M * ∑ k ∈ Finset.range m, r₃ ^ (k + 2) / (1 - r₃) =
          M * (r₃ ^ 2 / (1 - r₃)) +
            ∑ k ∈ Finset.Ico 1 m, M * (r₃ ^ (k + 2) / (1 - r₃)) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m), mul_add,
        Finset.mul_sum]
    have herr_ub :
        ‖(f 0 z' - z') + ∑ k ∈ Finset.Ico 1 m, (conj z') ^ k * f k z'‖ ≤
          r₃ ^ 2 * ((1 - r₃ ^ (m - 1)) / (1 - r₃)) +
            M * ∑ k ∈ Finset.range m, r₃ ^ (k + 2) / (1 - r₃) := by
      calc
        ‖(f 0 z' - z') + ∑ k ∈ Finset.Ico 1 m, (conj z') ^ k * f k z'‖
          ≤ ‖f 0 z' - z'‖ + ‖∑ k ∈ Finset.Ico 1 m, (conj z') ^ k * f k z'‖ := norm_add_le _ _
        _ ≤ M * (r₃ ^ 2 / (1 - r₃)) +
              ∑ k ∈ Finset.Ico 1 m, (r₃ ^ (k + 1) + M * (r₃ ^ (k + 2) / (1 - r₃))) :=
            add_le_add hb0 htail_ub
        _ = (∑ k ∈ Finset.Ico 1 m, r₃ ^ (k + 1)) +
              (M * (r₃ ^ 2 / (1 - r₃)) +
                ∑ k ∈ Finset.Ico 1 m, M * (r₃ ^ (k + 2) / (1 - r₃))) := by
            rw [Finset.sum_add_distrib]; ring
        _ = r₃ ^ 2 * ((1 - r₃ ^ (m - 1)) / (1 - r₃)) +
              M * ∑ k ∈ Finset.range m, r₃ ^ (k + 2) / (1 - r₃) := by
            rw [hgeom_m1, ← hsplit_range]
    have hrev :
        ‖z'‖ - ‖(f 0 z' - z') + ∑ k ∈ Finset.Ico 1 m, (conj z') ^ k * f k z'‖ ≤ ‖F z'‖ := by
      have htri := norm_add_le (F z')
        (-((f 0 z' - z') + ∑ k ∈ Finset.Ico 1 m, (conj z') ^ k * f k z'))
      rw [norm_neg] at htri
      have hsum_eq :
          F z' + -((f 0 z' - z') + ∑ k ∈ Finset.Ico 1 m, (conj z') ^ k * f k z') = z' := by
        rw [hF_decomp]; ring
      rw [hsum_eq] at htri
      linarith
    dsimp [R₃]
    rw [hz'_norm] at hrev
    linarith
  have hcont_F : ContinuousOn F (closedBall (0 : ℂ) r₃) :=
    hF_c1.continuousOn.mono (closedBall_subset_ball hr₃_lt1)
  have hball_sub : ball (0 : ℂ) R₃ ⊆ F '' ball (0 : ℂ) r₃ :=
    ball_subset_image_ball_of_injOn hr₃_pos hcont_F hinj_F hF0 hsphere_F
  have hschlicht : Complex.IsSchlichtDisk F 0 R₃ := by
    have hsch := Complex.isSchlichtDisk_of_continuousOn_of_injOn_subdisc
      hr₃_pos hr₃_lt1.le hR₃_pos hcont_F hinj_F fun z' hz' ↦ by
        simpa [hF0] using hsphere_F z' hz'
    rwa [hF0] at hsch
  exact ⟨hR₃_pos, hinj_F, hball_sub, hschlicht⟩

end Papers.arxiv_2508_17020

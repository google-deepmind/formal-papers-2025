module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingcheng Lu, Li Wang, Jeff Calder,
   "Controlling instability in the Vlasov-Poisson system through moment-based optimization",
   arXiv:2508.18412, https://arxiv.org/abs/2508.18412v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2508_18412.MomentSystem
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 1D Dirichlet Poisson Sensitivity and Approximate Adjoint Gradient Error Bound

This module formalizes the 1D Dirichlet Green's function representation, electric-field
sensitivity (`main_v1.tex:749-753`), kernel/L1 sensitivity bounds, and the approximate adjoint
gradient omission bound (`eq:approx grad`, `main_v1.tex:754-756`) under standard Lean axioms,
together with joint non-vacuity witnesses.

## Main declarations

- `Papers.arxiv_2508_18412.dirichletGreen`,
  `Papers.arxiv_2508_18412.dirichletPoissonPotential`,
  `Papers.arxiv_2508_18412.dirichletPoisson_potential_solves`: 1D Dirichlet Green's function and
  Poisson boundary-value representation (`main_v1.tex:750-751`).
- `Papers.arxiv_2508_18412.norm_dirichletGreenDeriv_le`,
  `Papers.arxiv_2508_18412.poissonField_sensitivity_bound`,
  `Papers.arxiv_2508_18412.poissonField_sensitivity_eq`,
  `Papers.arxiv_2508_18412.dirichletPoisson_field_sensitivity_bound`,
  `Papers.arxiv_2508_18412.poissonField_sensitivity_of_moment_density`,
  `Papers.arxiv_2508_18412.exists_joint_poissonField_sensitivity_witness`: parametric derivative
  formula for $\partial_{\alpha_k} E_N$, $L^1$ sensitivity bounds, moment-density specialization,
  and joint non-vacuity witness with sensitivity `-1 / 4`.
- `Papers.arxiv_2508_18412.exactAdjointGrad`,
  `Papers.arxiv_2508_18412.approxAdjointGrad`,
  `Papers.arxiv_2508_18412.approxAdjointGrad_error_bound`,
  `Papers.arxiv_2508_18412.approxAdjointGrad_error_bound_of_density_bound`,
  `Papers.arxiv_2508_18412.approxAdjointGrad_error_bound_of_poisson_sensitivity`,
  `Papers.arxiv_2508_18412.exists_joint_approxAdjointGrad_error_bound_witness`: exact vs.
  approximate adjoint gradient, $L^1$ error bounds (`eq:approx grad`, `main_v1.tex:751-756`), and
  joint non-vacuity witness.
-/

public section

namespace Papers.arxiv_2508_18412

open MeasureTheory Matrix Finset

/-- 1D Dirichlet Green's function on `[a, b]` (`main_v1.tex:750-751`):
$G(x, x') = \frac{(\min(x, x') - a)(b - \max(x, x'))}{b - a}$. -/
noncomputable def dirichletGreen (a b x x' : ℝ) : ℝ :=
  (min x x' - a) * (b - max x x') / (b - a)

theorem dirichletGreen_def (a b x x' : ℝ) :
    dirichletGreen a b x x' = (min x x' - a) * (b - max x x') / (b - a) :=
  by unfold dirichletGreen; rfl

/-- 1D Dirichlet Poisson potential $\phi(x) = \int_a^b G(x, x') f(x')\,dx'$ (`main_v1.tex:750-751`).
-/
noncomputable def dirichletPoissonPotential (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ x' in a..b, dirichletGreen a b x x' * f x'

theorem dirichletPoissonPotential_def (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    dirichletPoissonPotential a b f x = ∫ x' in a..b, dirichletGreen a b x x' * f x' :=
  by unfold dirichletPoissonPotential; rfl

private lemma integrableOn_Ioc_prod_of_continuousOn
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b ×ˢ Set.Icc c d)) :
    IntegrableOn f (Set.uIoc a b ×ˢ Set.uIoc c d) := by
  rw [Set.uIoc_of_le hab, Set.uIoc_of_le hcd]
  exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

private lemma intervalIntegrable_integral_prod_of_continuousOn
    {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun q : ℝ × ℝ ↦ g q.1 q.2) (Set.Icc a b ×ˢ Set.Icc c d)) :
    IntervalIntegrable (fun t ↦ ∫ x in a..b, g x t) volume c d := by
  have hcont : ContinuousOn (fun q : ℝ × ℝ ↦ g q.2 q.1) (Set.Icc c d ×ˢ Set.Icc a b) :=
    hg.comp (continuous_snd.prodMk continuous_fst).continuousOn fun _ hq ↦ ⟨hq.2, hq.1⟩
  have hprod := integrableOn_Ioc_prod_of_continuousOn hcd hab hcont
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict] at hprod
  have hleft := hprod.integral_prod_left
  have hrew : (fun t ↦ ∫ x in Set.uIoc a b, g x t) = fun t ↦ ∫ x in a..b, g x t := by
    ext t; rw [Set.uIoc_of_le hab, ← intervalIntegral.integral_of_le hab]
  rw [hrew] at hleft
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mpr
    (by simpa only [IntegrableOn, Set.uIoc_of_le hcd] using hleft)

private lemma dirichletPoissonPotential_eq_split {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) {y : ℝ} (hy : y ∈ Set.Icc a b) :
    dirichletPoissonPotential a b f y =
      ((b - y) / (b - a)) * (∫ x' in a..y, (x' - a) * f x') +
        ((y - a) / (b - a)) * (∫ x' in y..b, (b - x') * f x') := by
  rw [dirichletPoissonPotential_def]
  have hgreen_cont : ContinuousOn (fun x' ↦ dirichletGreen a b y x' * f x') (Set.Icc a b) := by
    have hg : Continuous (fun x' ↦ dirichletGreen a b y x') := by
      simp only [dirichletGreen_def]; fun_prop
    exact hg.continuousOn.mul hf
  have hint1 : IntervalIntegrable (fun x' ↦ dirichletGreen a b y x' * f x') volume a y :=
    (hgreen_cont.mono (Set.Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1
  have hint2 : IntervalIntegrable (fun x' ↦ dirichletGreen a b y x' * f x') volume y b :=
    (hgreen_cont.mono (Set.Icc_subset_Icc_left hy.1)).intervalIntegrable_of_Icc hy.2
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hL : ∫ x' in a..y, dirichletGreen a b y x' * f x' =
      ((b - y) / (b - a)) * ∫ x' in a..y, (x' - a) * f x' := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x' hx' ↦ ?_
    rw [Set.uIcc_of_le hy.1] at hx'
    rw [dirichletGreen_def, min_eq_right hx'.2, max_eq_left hx'.2]; ring
  have hR : ∫ x' in y..b, dirichletGreen a b y x' * f x' =
      ((y - a) / (b - a)) * ∫ x' in y..b, (b - x') * f x' := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x' hx' ↦ ?_
    rw [Set.uIcc_of_le hy.2] at hx'
    rw [dirichletGreen_def, min_eq_left hx'.1, max_eq_right hx'.1]; ring
  rw [hL, hR]

private lemma hasDerivAt_dirichletPoissonPotential {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (dirichletPoissonPotential a b f)
      (-(1 / (b - a)) * (∫ x' in a..x, (x' - a) * f x') +
        (1 / (b - a)) * (∫ x' in x..b, (b - x') * f x')) x := by
  let g1 : ℝ → ℝ := fun x' ↦ (x' - a) * f x'
  let g2 : ℝ → ℝ := fun x' ↦ (b - x') * f x'
  have hg1_cont : ContinuousOn g1 (Set.Icc a b) :=
    ((continuous_id.sub continuous_const).continuousOn).mul hf
  have hg2_cont : ContinuousOn g2 (Set.Icc a b) :=
    ((continuous_const.sub continuous_id).continuousOn).mul hf
  have hI1 : HasDerivAt (fun y ↦ ∫ x' in a..y, g1 x') (g1 x) x :=
    intervalIntegral.integral_hasDerivAt_right
      ((hg1_cont.mono (Set.Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
      ((hg1_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hg1_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
  have hI2 : HasDerivAt (fun y ↦ ∫ x' in y..b, g2 x') (-g2 x) x :=
    intervalIntegral.integral_hasDerivAt_left
      ((hg2_cont.mono (Set.Icc_subset_Icc_left hx.1.le)).intervalIntegrable_of_Icc hx.2.le)
      ((hg2_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (hg2_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
  have hc1 : HasDerivAt (fun y ↦ (b - y) / (b - a)) (-1 / (b - a)) x := by
    have h := ((hasDerivAt_const x b).sub (hasDerivAt_id x)).div_const (b - a)
    simpa [sub_eq_add_neg] using h
  have hc2 : HasDerivAt (fun y ↦ (y - a) / (b - a)) (1 / (b - a)) x := by
    simpa using ((hasDerivAt_id x).sub (hasDerivAt_const x a)).div_const (b - a)
  have hprod := (hc1.mul hI1).add (hc2.mul hI2)
  have hev : dirichletPoissonPotential a b f =ᶠ[nhds x]
      fun y ↦ ((b - y) / (b - a)) * (∫ x' in a..y, g1 x') +
        ((y - a) / (b - a)) * (∫ x' in y..b, g2 x') := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact dirichletPoissonPotential_eq_split hf hy
  have hderiv_val :
      (-1 / (b - a) * ∫ x' in a..x, g1 x') + (b - x) / (b - a) * g1 x +
          ((1 / (b - a) * ∫ x' in x..b, g2 x') + (x - a) / (b - a) * (-g2 x)) =
        -(1 / (b - a)) * (∫ x' in a..x, (x' - a) * f x') +
          (1 / (b - a)) * (∫ x' in x..b, (b - x') * f x') := by
    dsimp only [g1, g2]; ring
  rw [hderiv_val] at hprod
  exact hprod.congr_of_eventuallyEq hev

/-- The Dirichlet Green's potential $\phi(x) = \int_a^b G(x, x') f(x')\,dx'$ satisfies the
1D Dirichlet Poisson problem $\phi(a) = \phi(b) = 0$ and $-\phi''(x) = f(x)$ on $(a, b)$
(`main_v1.tex:750-751`). -/
theorem dirichletPoisson_potential_solves {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    dirichletPoissonPotential a b f a = 0 ∧
      dirichletPoissonPotential a b f b = 0 ∧
      ∀ x ∈ Set.Ioo a b, -deriv (deriv (dirichletPoissonPotential a b f)) x = f x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  refine ⟨?_, ?_, fun x hx ↦ ?_⟩
  · rw [dirichletPoissonPotential_eq_split hf (Set.left_mem_Icc.mpr hab.le)]; simp
  · rw [dirichletPoissonPotential_eq_split hf (Set.right_mem_Icc.mpr hab.le)]; simp
  · let g1 : ℝ → ℝ := fun x' ↦ (x' - a) * f x'
    let g2 : ℝ → ℝ := fun x' ↦ (b - x') * f x'
    have hg1_cont : ContinuousOn g1 (Set.Icc a b) :=
      ((continuous_id.sub continuous_const).continuousOn).mul hf
    have hg2_cont : ContinuousOn g2 (Set.Icc a b) :=
      ((continuous_const.sub continuous_id).continuousOn).mul hf
    have hI1 : HasDerivAt (fun y ↦ ∫ x' in a..y, g1 x') (g1 x) x :=
      intervalIntegral.integral_hasDerivAt_right
        ((hg1_cont.mono (Set.Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
        ((hg1_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
        (hg1_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
    have hI2 : HasDerivAt (fun y ↦ ∫ x' in y..b, g2 x') (-g2 x) x :=
      intervalIntegral.integral_hasDerivAt_left
        ((hg2_cont.mono (Set.Icc_subset_Icc_left hx.1.le)).intervalIntegrable_of_Icc hx.2.le)
        ((hg2_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
        (hg2_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
    have hd2 : HasDerivAt
        (fun y ↦ -(1 / (b - a)) * (∫ x' in a..y, g1 x') +
          (1 / (b - a)) * (∫ x' in y..b, g2 x')) (-f x) x := by
      have h := (hI1.const_mul (-(1 / (b - a)))).add (hI2.const_mul (1 / (b - a)))
      have hval : -(1 / (b - a)) * g1 x + 1 / (b - a) * (-g2 x) = -f x := by
        dsimp only [g1, g2]; field_simp [hba]; ring
      rwa [hval] at h
    have hev : deriv (dirichletPoissonPotential a b f) =ᶠ[nhds x]
        fun y ↦ -(1 / (b - a)) * (∫ x' in a..y, g1 x') +
          (1 / (b - a)) * (∫ x' in y..b, g2 x') := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hasDerivAt_dirichletPoissonPotential hf hy).deriv
    rw [(hd2.congr_of_eventuallyEq hev).deriv, neg_neg]

private lemma deriv_dirichletGreen_eq_of_ne {a b x x' : ℝ} (hne : x' ≠ x) :
    deriv (fun y ↦ dirichletGreen a b y x') x =
      if x' < x then -(x' - a) / (b - a) else (b - x') / (b - a) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    have hev : (fun y ↦ dirichletGreen a b y x') =ᶠ[nhds x]
        fun y ↦ (x' - a) * (b - y) / (b - a) := by
      filter_upwards [isOpen_Ioi.mem_nhds hlt] with y hy
      rw [dirichletGreen_def, min_eq_right hy.le, max_eq_left hy.le]
    have hd : HasDerivAt (fun y ↦ (x' - a) * (b - y) / (b - a)) (-(x' - a) / (b - a)) x := by
      have h := (((hasDerivAt_const x b).sub (hasDerivAt_id x)).const_mul (x' - a)).div_const
        (b - a)
      simpa [mul_neg, neg_mul] using h
    exact (hd.congr_of_eventuallyEq hev).deriv
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hgt.le)]
    have hev : (fun y ↦ dirichletGreen a b y x') =ᶠ[nhds x]
        fun y ↦ (y - a) * (b - x') / (b - a) := by
      filter_upwards [isOpen_Iio.mem_nhds hgt] with y hy
      rw [dirichletGreen_def, min_eq_left hy.le, max_eq_right hy.le]
    have hd : HasDerivAt (fun y ↦ (y - a) * (b - x') / (b - a)) ((b - x') / (b - a)) x := by
      simpa using (((hasDerivAt_id x).sub (hasDerivAt_const x a)).mul_const (b - x')).div_const
        (b - a)
    exact (hd.congr_of_eventuallyEq hev).deriv

private lemma deriv_dirichletPoissonPotential_eq_green {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    deriv (dirichletPoissonPotential a b f) x =
      ∫ x' in a..b, deriv (fun y ↦ dirichletGreen a b y x') x * f x' := by
  rw [(hasDerivAt_dirichletPoissonPotential hf hx).deriv]
  let Gx : ℝ → ℝ := fun x' ↦ if x' < x then -(x' - a) / (b - a) else (b - x') / (b - a)
  have hGx_L : ∀ x' ∈ Set.Ico a x, Gx x' * f x' = -(1 / (b - a)) * ((x' - a) * f x') := by
    intro x' hx'; dsimp only [Gx]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx'.2 h]; ring
  have hGx_R : ∀ x' ∈ Set.Ioc x b, Gx x' * f x' = (1 / (b - a)) * ((b - x') * f x') := by
    intro x' hx'; dsimp only [Gx]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx'.1.le)]
    ring
  have hint_L_g : IntervalIntegrable (fun x' ↦ -(1 / (b - a)) * ((x' - a) * f x')) volume a x :=
    ((continuousOn_const.mul ((continuous_id.sub continuous_const).continuousOn.mul
      (hf.mono (Set.Icc_subset_Icc_right hx.2.le)))).intervalIntegrable_of_Icc hx.1.le)
  have hint_R_g : IntervalIntegrable (fun x' ↦ (1 / (b - a)) * ((b - x') * f x')) volume x b :=
    ((continuousOn_const.mul ((continuous_const.sub continuous_id).continuousOn.mul
      (hf.mono (Set.Icc_subset_Icc_left hx.1.le)))).intervalIntegrable_of_Icc hx.2.le)
  have hint_L : IntervalIntegrable (fun x' ↦ Gx x' * f x') volume a x := by
    refine hint_L_g.congr_ae ?_
    change ∀ᵐ x' ∂volume.restrict (Set.uIoc a x), -(1 / (b - a)) * ((x' - a) * f x') = Gx x' * f x'
    rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hx.1.le]
    filter_upwards [Measure.ae_ne volume x] with x' hxne hxIoc
    exact (hGx_L x' ⟨hxIoc.1.le, lt_of_le_of_ne hxIoc.2 hxne⟩).symm
  have hint_R : IntervalIntegrable (fun x' ↦ Gx x' * f x') volume x b := by
    refine hint_R_g.congr_ae ?_
    change ∀ᵐ x' ∂volume.restrict (Set.uIoc x b), (1 / (b - a)) * ((b - x') * f x') = Gx x' * f x'
    rw [ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hx.2.le]
    exact Filter.Eventually.of_forall fun x' hxIoc ↦ (hGx_R x' hxIoc).symm
  have hL_eq : -(1 / (b - a)) * (∫ x' in a..x, (x' - a) * f x') =
      ∫ x' in a..x, Gx x' * f x' := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hx.1.le]
    filter_upwards [Measure.ae_ne volume x] with x' hxne hxIoc
    exact (hGx_L x' ⟨hxIoc.1.le, lt_of_le_of_ne hxIoc.2 hxne⟩).symm
  have hR_eq : (1 / (b - a)) * (∫ x' in x..b, (b - x') * f x') =
      ∫ x' in x..b, Gx x' * f x' := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le hx.2.le]
    exact Filter.Eventually.of_forall fun x' hxIoc ↦ (hGx_R x' hxIoc).symm
  rw [hL_eq, hR_eq, intervalIntegral.integral_add_adjacent_intervals hint_L hint_R]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [Measure.ae_ne volume x] with x' hxne _
  dsimp only [Gx]; rw [deriv_dirichletGreen_eq_of_ne hxne]

private lemma dirichletPoisson_potential_unique {a b : ℝ} (hab : a < b) {u : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Set.Icc a b))
    (hu_diff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ u x)
    (hdu_diff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ (deriv u) x)
    (hua : u a = 0) (hub : u b = 0)
    (hzero : ∀ x ∈ Set.Ioo a b, deriv (deriv u) x = 0) :
    ∀ x ∈ Set.Icc a b, u x = 0 := by
  have hdu_diffOn : DifferentiableOn ℝ (deriv u) (Set.Ioo a b) :=
    fun z hz ↦ (hdu_diff z hz).differentiableWithinAt
  have hdu_const : ∀ x y : ℝ, x ∈ Set.Ioo a b → y ∈ Set.Ioo a b → deriv u x = deriv u y := by
    intro x y hx hy
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have hcont_xy : ContinuousOn (deriv u) (Set.Icc x y) :=
        hdu_diffOn.continuousOn.mono fun z hz ↦ ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
      obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope (deriv u) (deriv (deriv u)) hxy
        hcont_xy fun z hz ↦ (hdu_diff z ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩).hasDerivAt
      rw [hzero ξ ⟨hx.1.trans hξ_mem.1, hξ_mem.2.trans hy.2⟩] at hξ
      have : deriv u y - deriv u x = 0 :=
        (div_eq_zero_iff.mp hξ.symm).resolve_right (sub_ne_zero.mpr hxy.ne')
      linarith
    · rfl
    · have hcont_yx : ContinuousOn (deriv u) (Set.Icc y x) :=
        hdu_diffOn.continuousOn.mono fun z hz ↦ ⟨hy.1.trans_le hz.1, hz.2.trans_lt hx.2⟩
      obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope (deriv u) (deriv (deriv u)) hyx
        hcont_yx fun z hz ↦ (hdu_diff z ⟨hy.1.trans hz.1, hz.2.trans hx.2⟩).hasDerivAt
      rw [hzero ξ ⟨hy.1.trans hξ_mem.1, hξ_mem.2.trans hx.2⟩] at hξ
      have : deriv u x - deriv u y = 0 :=
        (div_eq_zero_iff.mp hξ.symm).resolve_right (sub_ne_zero.mpr hyx.ne')
      linarith
  let c : ℝ := deriv u ((a + b) / 2)
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hdu_eq : ∀ y ∈ Set.Ioo a b, deriv u y = c := fun y hy ↦ hdu_const y ((a + b) / 2) hy hmid
  have haff : ∀ x ∈ Set.Icc a b, u x - c * x = u a - c * a := by
    intro x hx
    have hdiff_sub : ∀ y ∈ Set.Ioo a b, HasDerivAt (fun z ↦ u z - c * z) 0 y := fun y hy ↦ by
      have h := (hu_diff y hy).hasDerivAt.fun_sub ((hasDerivAt_id y).const_mul c)
      simpa [hdu_eq y hy] using h
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · rfl
    · have hcont_sub : ContinuousOn (fun z ↦ u z - c * z) (Set.Icc a x) :=
        (hu_cont.mono (Set.Icc_subset_Icc_right hx.2)).sub
          (continuous_const.mul continuous_id).continuousOn
      obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope (fun z ↦ u z - c * z) (fun _ ↦ (0 : ℝ))
        hax hcont_sub fun y hy ↦ hdiff_sub y ⟨hy.1, hy.2.trans_le hx.2⟩
      have hsub : (u x - c * x) - (u a - c * a) = 0 :=
        (div_eq_zero_iff.mp hξ.symm).resolve_right (sub_ne_zero.mpr hax.ne')
      linarith
  have hc0 : c = 0 := by
    have hb_eq := haff b (Set.right_mem_Icc.mpr hab.le)
    rw [hua, hub] at hb_eq
    have hmul : c * (b - a) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hab.ne')
  intro x hx
  have hx_eq := haff x hx
  rw [hua, hc0] at hx_eq
  linarith

private lemma abs_dirichletGreenSlope_le {a b x x' : ℝ} (hab : a < b) (hx' : x' ∈ Set.Icc a b) :
    |if x' < x then -(x' - a) / (b - a) else (b - x') / (b - a)| ≤ 1 := by
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  split_ifs
  · rw [abs_div, abs_of_pos hba_pos, div_le_one hba_pos, abs_neg,
      abs_of_nonneg (sub_nonneg.mpr hx'.1)]
    linarith [hx'.2]
  · rw [abs_div, abs_of_pos hba_pos, div_le_one hba_pos,
      abs_of_nonneg (sub_nonneg.mpr hx'.2)]
    linarith [hx'.1]

/-- Pointwise bound on the spatial derivative of the 1D Dirichlet Green's function away from the
diagonal (`main_v1.tex:750-753`): $|\partial_x G(x, x')| \le 1$ for $x' \in [a, b]$ with
$x' \ne x$. -/
theorem norm_dirichletGreenDeriv_le {a b x x' : ℝ} (hab : a < b) (hx' : x' ∈ Set.Icc a b)
    (hne : x' ≠ x) :
    |deriv (fun y ↦ dirichletGreen a b y x') x| ≤ 1 := by
  rw [deriv_dirichletGreen_eq_of_ne hne]
  exact abs_dirichletGreenSlope_le hab hx'

/-- $L^1$ bound on the Green-kernel electric-field sensitivity integral (`main_v1.tex:751-753`):
$|\!-\!\int_a^b \partial_x G(x, x')\,\partial_{\alpha_k}\delta\rho_N(x', t)\,dx'|
\le \int_a^b |\partial_{\alpha_k}\delta\rho_N(x', t)|\,dx'$. -/
theorem poissonField_sensitivity_bound {a b : ℝ} (hab : a ≤ b) {x : ℝ}
    {dδρ : ℝ → ℝ} (hdδρ_cont : ContinuousOn dδρ (Set.Icc a b)) :
    |-∫ x' in a..b, deriv (fun y ↦ dirichletGreen a b y x') x * dδρ x'| ≤
      ∫ x' in a..b, |dδρ x'| := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · let Gx : ℝ → ℝ := fun x' ↦ if x' < x then -(x' - a) / (b - a) else (b - x') / (b - a)
    have hGx_meas : Measurable Gx :=
      Measurable.ite (measurableSet_lt measurable_id measurable_const)
        (((measurable_id.sub measurable_const).neg).div_const _)
        ((measurable_const.sub measurable_id).div_const _)
    have h_eq : ∫ x' in a..b, deriv (fun y ↦ dirichletGreen a b y x') x * dδρ x' =
        ∫ x' in a..b, Gx x' * dδρ x' := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume x] with x' hxne _
      dsimp only [Gx]; rw [deriv_dirichletGreen_eq_of_ne hxne]
    have hint_abs : IntervalIntegrable (fun x' ↦ |dδρ x'|) volume a b :=
      (continuous_abs.comp_continuousOn hdδρ_cont).intervalIntegrable_of_Icc hab
    have hint_Gx : IntervalIntegrable (fun x' ↦ Gx x' * dδρ x') volume a b := by
      refine hint_abs.mono_fun' ?_ ?_
      · rw [Set.uIoc_of_le hab]
        exact hGx_meas.aestronglyMeasurable.mul
          ((hdδρ_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hab]
        exact Filter.Eventually.of_forall fun x' hxIoc ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          exact (mul_le_mul_of_nonneg_right
            (abs_dirichletGreenSlope_le hlt (Set.Ioc_subset_Icc_self hxIoc))
            (abs_nonneg _)).trans_eq (one_mul _)
    rw [h_eq, abs_neg, ← Real.norm_eq_abs]
    calc
      ‖∫ x' in a..b, Gx x' * dδρ x'‖ ≤ ∫ x' in a..b, ‖Gx x' * dδρ x'‖ :=
        intervalIntegral.norm_integral_le_integral_norm hab
      _ ≤ ∫ x' in a..b, |dδρ x'| := by
        refine intervalIntegral.integral_mono_on hab hint_Gx.norm hint_abs fun x' hx' ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul_of_nonneg_right (abs_dirichletGreenSlope_le hlt hx')
          (abs_nonneg _)).trans_eq (one_mul _)

/-- Sensitivity of the Dirichlet Poisson electric field with respect to a control parameter
(`main_v1.tex:751`):
$\partial_{\alpha_k} E_N(x, t)
= -\int_a^b \partial_x G(x, x')\,\partial_{\alpha_k}\delta\rho_N(x', t)\,dx'$. -/
theorem poissonField_sensitivity_eq {a b p₀ ε t x : ℝ} (hab : a < b) (hε : 0 < ε)
    (hx : x ∈ Set.Ioo a b)
    {E φ δρ : ℝ → ℝ → ℝ → ℝ} {dδρ : ℝ → ℝ → ℝ}
    (hφ_a : ∀ p ∈ Metric.closedBall p₀ ε, φ p a t = 0)
    (hφ_b : ∀ p ∈ Metric.closedBall p₀ ε, φ p b t = 0)
    (hφ_cont : ∀ p ∈ Metric.closedBall p₀ ε, ContinuousOn (fun y ↦ φ p y t) (Set.Icc a b))
    (hφ_diff : ∀ p ∈ Metric.closedBall p₀ ε, ∀ y ∈ Set.Ioo a b,
      DifferentiableAt ℝ (fun z ↦ φ p z t) y)
    (hdφ_diff : ∀ p ∈ Metric.closedBall p₀ ε, ∀ y ∈ Set.Ioo a b,
      DifferentiableAt ℝ (deriv (fun z ↦ φ p z t)) y)
    (hpois : ∀ p ∈ Metric.closedBall p₀ ε, ∀ y ∈ Set.Ioo a b,
      -deriv (deriv (fun z ↦ φ p z t)) y = δρ p y t)
    (hE : ∀ p ∈ Metric.closedBall p₀ ε, E p x t = -deriv (fun z ↦ φ p z t) x)
    (hδρ_cont : ContinuousOn (fun q : ℝ × ℝ ↦ δρ q.1 q.2 t)
      (Metric.closedBall p₀ ε ×ˢ Set.Icc a b))
    (hδρ_pderiv : ∀ q ∈ Metric.closedBall p₀ ε ×ˢ Set.Icc a b,
      DifferentiableAt ℝ (fun r ↦ δρ r q.2 t) q.1)
    (hδρ_pderiv_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun r ↦ δρ r q.2 t) q.1)
      (Metric.closedBall p₀ ε ×ˢ Set.Icc a b))
    (hdδρ : ∀ x' ∈ Set.Icc a b, deriv (fun r ↦ δρ r x' t) p₀ = dδρ x' t) :
    HasDerivAt (fun p ↦ E p x t)
      (-∫ x' in a..b, deriv (fun y ↦ dirichletGreen a b y x') x * dδρ x' t) p₀ := by
  have hE_rep : ∀ p ∈ Metric.closedBall p₀ ε,
      E p x t = -∫ x' in a..b, deriv (fun y ↦ dirichletGreen a b y x') x * δρ p x' t := by
    intro p hp
    have hρ_cont : ContinuousOn (fun x' ↦ δρ p x' t) (Set.Icc a b) :=
      hδρ_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hx' ↦ ⟨hp, hx'⟩
    let P := dirichletPoissonPotential a b (fun x' ↦ δρ p x' t)
    have hsol := dirichletPoisson_potential_solves hab hρ_cont
    have hP_cont : ContinuousOn P (Set.Icc a b) := by
      let g1 : ℝ → ℝ := fun x' ↦ (x' - a) * δρ p x' t
      let g2 : ℝ → ℝ := fun x' ↦ (b - x') * δρ p x' t
      have hg1_int : IntervalIntegrable g1 volume a b :=
        (((continuous_id.sub continuous_const).continuousOn).mul hρ_cont).intervalIntegrable_of_Icc
          hab.le
      have hg2_int : IntervalIntegrable g2 volume a b :=
        (((continuous_const.sub continuous_id).continuousOn).mul hρ_cont).intervalIntegrable_of_Icc
          hab.le
      have hI1 : ContinuousOn (fun y ↦ ∫ x' in a..y, g1 x') (Set.Icc a b) := by
        have h := intervalIntegral.continuousOn_primitive_interval' hg1_int
          (Set.left_mem_uIcc (a := a) (b := b))
        rwa [Set.uIcc_of_le hab.le] at h
      have hI2 : ContinuousOn (fun y ↦ ∫ x' in y..b, g2 x') (Set.Icc a b) := by
        have h := intervalIntegral.continuousOn_primitive_interval' hg2_int.symm
          (Set.left_mem_uIcc (a := b) (b := a))
        simp_rw [intervalIntegral.integral_symm b _]
        rw [Set.uIcc_comm, Set.uIcc_of_le hab.le] at h; exact h.neg
      exact (((((continuous_const.sub continuous_id).div_const (b - a)).continuousOn).mul hI1).add
        ((((continuous_id.sub continuous_const).div_const (b - a)).continuousOn).mul
          hI2)).congr fun y hy ↦ dirichletPoissonPotential_eq_split hρ_cont hy
    have hP_diff : ∀ y ∈ Set.Ioo a b, DifferentiableAt ℝ P y :=
      fun y hy ↦ (hasDerivAt_dirichletPoissonPotential hρ_cont hy).differentiableAt
    have hdP_diff : ∀ y ∈ Set.Ioo a b, DifferentiableAt ℝ (deriv P) y := fun y hy ↦ by
      let g1 : ℝ → ℝ := fun x' ↦ (x' - a) * δρ p x' t
      let g2 : ℝ → ℝ := fun x' ↦ (b - x') * δρ p x' t
      have hg1_cont : ContinuousOn g1 (Set.Icc a b) :=
        ((continuous_id.sub continuous_const).continuousOn).mul hρ_cont
      have hg2_cont : ContinuousOn g2 (Set.Icc a b) :=
        ((continuous_const.sub continuous_id).continuousOn).mul hρ_cont
      have hI1 : HasDerivAt (fun z ↦ ∫ x' in a..z, g1 x') (g1 y) y :=
        intervalIntegral.integral_hasDerivAt_right
          ((hg1_cont.mono (Set.Icc_subset_Icc_right hy.2.le)).intervalIntegrable_of_Icc hy.1.le)
          ((hg1_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy)
          (hg1_cont.continuousAt (Icc_mem_nhds hy.1 hy.2))
      have hI2 : HasDerivAt (fun z ↦ ∫ x' in z..b, g2 x') (-g2 y) y :=
        intervalIntegral.integral_hasDerivAt_left
          ((hg2_cont.mono (Set.Icc_subset_Icc_left hy.1.le)).intervalIntegrable_of_Icc hy.2.le)
          ((hg2_cont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy)
          (hg2_cont.continuousAt (Icc_mem_nhds hy.1 hy.2))
      have hev : deriv P =ᶠ[nhds y]
          fun z ↦ -(1 / (b - a)) * (∫ x' in a..z, g1 x') +
            (1 / (b - a)) * (∫ x' in z..b, g2 x') := by
        filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
        exact (hasDerivAt_dirichletPoissonPotential hρ_cont hz).deriv
      exact ((hI1.const_mul _).add (hI2.const_mul _)).congr_of_eventuallyEq hev |>.differentiableAt
    have hu_eq : ∀ y ∈ Set.Icc a b, φ p y t - P y = 0 := by
      refine dirichletPoisson_potential_unique hab ((hφ_cont p hp).sub hP_cont)
        (fun y hy ↦ (hφ_diff p hp y hy).sub (hP_diff y hy)) (fun y hy ↦ ?_)
        (by dsimp only [P]; rw [hφ_a p hp, hsol.1, sub_zero])
        (by dsimp only [P]; rw [hφ_b p hp, hsol.2.1, sub_zero]) (fun y hy ↦ ?_)
      · have hev : deriv (fun z ↦ φ p z t - P z) =ᶠ[nhds y]
            fun z ↦ deriv (fun w ↦ φ p w t) z - deriv P z := by
          filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
          exact deriv_sub (hφ_diff p hp z hz) (hP_diff z hz)
        exact ((hdφ_diff p hp y hy).sub (hdP_diff y hy)).congr_of_eventuallyEq hev
      · have hev : deriv (fun z ↦ φ p z t - P z) =ᶠ[nhds y]
            fun z ↦ deriv (fun w ↦ φ p w t) z - deriv P z := by
          filter_upwards [isOpen_Ioo.mem_nhds hy] with z hz
          exact deriv_sub (hφ_diff p hp z hz) (hP_diff z hz)
        have hsub := ((hdφ_diff p hp y hy).hasDerivAt.fun_sub (hdP_diff y hy).hasDerivAt).deriv
        rw [Filter.EventuallyEq.deriv_eq hev, hsub]
        linarith [hpois p hp y hy, hsol.2.2 y hy]
    have hev_eq : (fun y ↦ φ p y t) =ᶠ[nhds x] P := by
      filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy; exact sub_eq_zero.mp (hu_eq y hy)
    rw [hE p hp, hev_eq.deriv_eq, deriv_dirichletPoissonPotential_eq_green hρ_cont hx]
  let Gx : ℝ → ℝ := fun x' ↦ if x' < x then -(x' - a) / (b - a) else (b - x') / (b - a)
  have hGx_abs : ∀ x' ∈ Set.Icc a b, |Gx x'| ≤ 1 :=
    fun x' hx' ↦ abs_dirichletGreenSlope_le hab hx'
  have hcomp : IsCompact (Metric.closedBall p₀ ε ×ˢ Set.Icc a b) :=
    (isCompact_closedBall p₀ ε).prod isCompact_Icc
  have hne : (Metric.closedBall p₀ ε ×ˢ Set.Icc a b).Nonempty :=
    ⟨(p₀, a), Metric.mem_closedBall_self hε.le, Set.left_mem_Icc.mpr hab.le⟩
  obtain ⟨qmax, _, hqmax⟩ :=
    hcomp.exists_isMaxOn hne (continuous_norm.comp_continuousOn hδρ_pderiv_cont)
  let M : ℝ := ‖deriv (fun r ↦ δρ r qmax.2 t) qmax.1‖
  let F : ℝ → ℝ → ℝ := fun p x' ↦ deriv (fun y ↦ dirichletGreen a b y x') x * δρ p x' t
  let F' : ℝ → ℝ → ℝ := fun p x' ↦
    deriv (fun y ↦ dirichletGreen a b y x') x * deriv (fun r ↦ δρ r x' t) p
  have hGx_meas : Measurable Gx :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (((measurable_id.sub measurable_const).neg).div_const _)
      ((measurable_const.sub measurable_id).div_const _)
  have hs_nhds : Metric.ball p₀ ε ∈ nhds p₀ := Metric.ball_mem_nhds p₀ hε
  have hF_meas : ∀ᶠ p in nhds p₀,
      AEStronglyMeasurable (F p) (volume.restrict (Set.uIoc a b)) := by
    filter_upwards [hs_nhds] with p hp
    have hρ_cont : ContinuousOn (fun x' ↦ δρ p x' t) (Set.Icc a b) :=
      hδρ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hx' ↦ ⟨Metric.ball_subset_closedBall hp, hx'⟩
    have hGx_ρ : AEStronglyMeasurable (fun x' ↦ Gx x' * δρ p x' t)
        (volume.restrict (Set.uIoc a b)) := by
      refine hGx_meas.aestronglyMeasurable.mul ?_
      rw [Set.uIoc_of_le hab.le]
      exact (hρ_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    refine hGx_ρ.congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [Measure.ae_ne volume x] with x' hxne _
    dsimp only [F, Gx]; rw [deriv_dirichletGreen_eq_of_ne hxne]
  have hF_int : IntervalIntegrable (F p₀) volume a b := by
    have hρ_cont : ContinuousOn (fun x' ↦ δρ p₀ x' t) (Set.Icc a b) :=
      hδρ_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hx' ↦ ⟨Metric.mem_closedBall_self hε.le, hx'⟩
    have hdom : IntervalIntegrable (fun x' ↦ |δρ p₀ x' t|) volume a b :=
      (continuous_abs.comp_continuousOn hρ_cont).intervalIntegrable_of_Icc hab.le
    refine hdom.mono_fun' ?_ ?_
    · rw [Set.uIoc_of_le hab.le]
      have hGx_ρ : AEStronglyMeasurable (fun x' ↦ Gx x' * δρ p₀ x' t)
          (volume.restrict (Set.Ioc a b)) :=
        hGx_meas.aestronglyMeasurable.mul
          ((hρ_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      refine hGx_ρ.congr ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [Measure.ae_ne volume x] with x' hxne _
      dsimp only [F, Gx]; rw [deriv_dirichletGreen_eq_of_ne hxne]
    · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hab.le]
      filter_upwards [Measure.ae_ne volume x] with x' hxne hxIoc
      dsimp only [F]; rw [deriv_dirichletGreen_eq_of_ne hxne, Real.norm_eq_abs, abs_mul]
      have h1 : |if x' < x then -(x' - a) / (b - a) else (b - x') / (b - a)| ≤ 1 :=
        hGx_abs x' (Set.Ioc_subset_Icc_self hxIoc)
      exact (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)).trans_eq (one_mul _)
  have hF'_meas : AEStronglyMeasurable (F' p₀) (volume.restrict (Set.uIoc a b)) := by
    have hdp_cont : ContinuousOn (fun x' ↦ deriv (fun r ↦ δρ r x' t) p₀) (Set.Icc a b) :=
      hδρ_pderiv_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun _ hx' ↦ ⟨Metric.mem_closedBall_self hε.le, hx'⟩
    have hGx_dp : AEStronglyMeasurable
        (fun x' ↦ Gx x' * deriv (fun r ↦ δρ r x' t) p₀) (volume.restrict (Set.uIoc a b)) := by
      refine hGx_meas.aestronglyMeasurable.mul ?_
      rw [Set.uIoc_of_le hab.le]
      exact (hdp_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    refine hGx_dp.congr ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [Measure.ae_ne volume x] with x' hxne _
    dsimp only [F', Gx]; rw [deriv_dirichletGreen_eq_of_ne hxne]
  have h_bound : ∀ᵐ x' ∂volume, x' ∈ Set.uIoc a b → ∀ p ∈ Metric.ball p₀ ε, ‖F' p x'‖ ≤ M := by
    filter_upwards [Measure.ae_ne volume x] with x' hxne hx' p hp
    rw [Set.uIoc_of_le hab.le] at hx'
    have hx'Icc := Set.Ioc_subset_Icc_self hx'
    dsimp only [F']; rw [deriv_dirichletGreen_eq_of_ne hxne, Real.norm_eq_abs, abs_mul]
    have h1 := hGx_abs x' hx'Icc
    have h2 : |deriv (fun r ↦ δρ r x' t) p| ≤ M :=
      hqmax (Set.mk_mem_prod (Metric.ball_subset_closedBall hp) hx'Icc)
    calc
      |Gx x'| * |deriv (fun r ↦ δρ r x' t) p| ≤ 1 * M :=
        mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = M := one_mul M
  have h_diff : ∀ᵐ x' ∂volume, x' ∈ Set.uIoc a b → ∀ p ∈ Metric.ball p₀ ε,
      HasDerivAt (fun r ↦ F r x') (F' p x') p := Filter.Eventually.of_forall fun x' hx' p hp ↦ by
    rw [Set.uIoc_of_le hab.le] at hx'
    exact (hδρ_pderiv (p, x') ⟨Metric.ball_subset_closedBall hp,
      Set.Ioc_subset_Icc_self hx'⟩).hasDerivAt.const_mul _
  have hd_int := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds
    hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff).2.neg
  have hrhs_eq : -∫ x' in a..b, F' p₀ x' =
      -∫ x' in a..b, deriv (fun y ↦ dirichletGreen a b y x') x * dδρ x' t := by
    congr 1; refine intervalIntegral.integral_congr fun x' hx' ↦ ?_
    rw [Set.uIcc_of_le hab.le] at hx'; dsimp only [F']; rw [hdδρ x' hx']
  have hev_E : (fun p ↦ E p x t) =ᶠ[nhds p₀] fun p ↦ -∫ x' in a..b, F p x' := by
    filter_upwards [Metric.closedBall_mem_nhds p₀ hε] with p hp; exact hE_rep p hp
  rw [hrhs_eq] at hd_int
  exact hd_int.congr_of_eventuallyEq hev_E

/-- Pointwise $L^1$ bound for the Dirichlet Poisson electric-field sensitivity
(`main_v1.tex:751-753`):
$|\partial_{\alpha_k} E_N(x, t)| \le \int_a^b |\partial_{\alpha_k} \delta\rho_N(x', t)|\,dx'$. -/
theorem dirichletPoisson_field_sensitivity_bound {a b p₀ ε t x : ℝ} (hab : a < b) (hε : 0 < ε)
    (hx : x ∈ Set.Ioo a b)
    {E φ δρ : ℝ → ℝ → ℝ → ℝ} {dδρ : ℝ → ℝ → ℝ}
    (hφ_a : ∀ p ∈ Metric.closedBall p₀ ε, φ p a t = 0)
    (hφ_b : ∀ p ∈ Metric.closedBall p₀ ε, φ p b t = 0)
    (hφ_cont : ∀ p ∈ Metric.closedBall p₀ ε, ContinuousOn (fun y ↦ φ p y t) (Set.Icc a b))
    (hφ_diff : ∀ p ∈ Metric.closedBall p₀ ε, ∀ y ∈ Set.Ioo a b,
      DifferentiableAt ℝ (fun z ↦ φ p z t) y)
    (hdφ_diff : ∀ p ∈ Metric.closedBall p₀ ε, ∀ y ∈ Set.Ioo a b,
      DifferentiableAt ℝ (deriv (fun z ↦ φ p z t)) y)
    (hpois : ∀ p ∈ Metric.closedBall p₀ ε, ∀ y ∈ Set.Ioo a b,
      -deriv (deriv (fun z ↦ φ p z t)) y = δρ p y t)
    (hE : ∀ p ∈ Metric.closedBall p₀ ε, E p x t = -deriv (fun z ↦ φ p z t) x)
    (hδρ_cont : ContinuousOn (fun q : ℝ × ℝ ↦ δρ q.1 q.2 t)
      (Metric.closedBall p₀ ε ×ˢ Set.Icc a b))
    (hδρ_pderiv : ∀ q ∈ Metric.closedBall p₀ ε ×ˢ Set.Icc a b,
      DifferentiableAt ℝ (fun r ↦ δρ r q.2 t) q.1)
    (hδρ_pderiv_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun r ↦ δρ r q.2 t) q.1)
      (Metric.closedBall p₀ ε ×ˢ Set.Icc a b))
    (hdδρ : ∀ x' ∈ Set.Icc a b, deriv (fun r ↦ δρ r x' t) p₀ = dδρ x' t) :
    |deriv (fun p ↦ E p x t) p₀| ≤ ∫ x' in a..b, |dδρ x' t| := by
  have hsens := poissonField_sensitivity_eq hab hε hx hφ_a hφ_b hφ_cont hφ_diff hdφ_diff hpois hE
    hδρ_cont hδρ_pderiv hδρ_pderiv_cont hdδρ
  have hdδρ_cont : ContinuousOn (fun x' ↦ dδρ x' t) (Set.Icc a b) := by
    have hcont := hδρ_pderiv_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx' ↦ ⟨Metric.mem_closedBall_self hε.le, hx'⟩
    exact hcont.congr fun x' hx' ↦ (hdδρ x' hx').symm
  rw [hsens.deriv]
  exact poissonField_sensitivity_bound hab.le hdδρ_cont

/-- Moment-density specialization of `poissonField_sensitivity_eq` (`main_v1.tex:501, 751-753`):
when $\delta\rho_N(x', t) = (2\pi)^{1/4} m_0^N(x', t) - \overline{\rho}(x')$ with background
density $\overline{\rho}$ independent of parameter $p$,
$\partial_p E_N(x, t) = -(2\pi)^{1/4}\int_a^b \partial_x G(x, x')\,\partial_p m_0^N(x', t)\,dx'$
and $|\partial_p E_N(x, t)| \le (2\pi)^{1/4} \int_a^b |\partial_p m_0^N(x', t)|\,dx'$. -/
theorem poissonField_sensitivity_of_moment_density {a b p₀ ε t x : ℝ} (hab : a < b) (hε : 0 < ε)
    (hx : x ∈ Set.Ioo a b)
    {E φ m₀ : ℝ → ℝ → ℝ → ℝ} {ρ_eq : ℝ → ℝ} {dm₀ : ℝ → ℝ → ℝ}
    (hφ_a : ∀ p ∈ Metric.closedBall p₀ ε, φ p a t = 0)
    (hφ_b : ∀ p ∈ Metric.closedBall p₀ ε, φ p b t = 0)
    (hφ_cont : ∀ p ∈ Metric.closedBall p₀ ε, ContinuousOn (fun y ↦ φ p y t) (Set.Icc a b))
    (hφ_diff : ∀ p ∈ Metric.closedBall p₀ ε, ∀ y ∈ Set.Ioo a b,
      DifferentiableAt ℝ (fun z ↦ φ p z t) y)
    (hdφ_diff : ∀ p ∈ Metric.closedBall p₀ ε, ∀ y ∈ Set.Ioo a b,
      DifferentiableAt ℝ (deriv (fun z ↦ φ p z t)) y)
    (hpois : ∀ p ∈ Metric.closedBall p₀ ε, ∀ y ∈ Set.Ioo a b,
      -deriv (deriv (fun z ↦ φ p z t)) y = (2 * Real.pi) ^ ((1 : ℝ) / 4) * m₀ p y t - ρ_eq y)
    (hE : ∀ p ∈ Metric.closedBall p₀ ε, E p x t = -deriv (fun z ↦ φ p z t) x)
    (hm₀_cont : ContinuousOn (fun q : ℝ × ℝ ↦ m₀ q.1 q.2 t)
      (Metric.closedBall p₀ ε ×ˢ Set.Icc a b))
    (hρ_eq_cont : ContinuousOn ρ_eq (Set.Icc a b))
    (hm₀_pderiv : ∀ q ∈ Metric.closedBall p₀ ε ×ˢ Set.Icc a b,
      DifferentiableAt ℝ (fun r ↦ m₀ r q.2 t) q.1)
    (hm₀_pderiv_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun r ↦ m₀ r q.2 t) q.1)
      (Metric.closedBall p₀ ε ×ˢ Set.Icc a b))
    (hdm₀ : ∀ x' ∈ Set.Icc a b, deriv (fun r ↦ m₀ r x' t) p₀ = dm₀ x' t) :
    HasDerivAt (fun p ↦ E p x t)
      (-∫ x' in a..b, deriv (fun y ↦ dirichletGreen a b y x') x *
        ((2 * Real.pi) ^ ((1 : ℝ) / 4) * dm₀ x' t)) p₀ ∧
    |deriv (fun p ↦ E p x t) p₀| ≤
      (2 * Real.pi) ^ ((1 : ℝ) / 4) * ∫ x' in a..b, |dm₀ x' t| := by
  let c : ℝ := (2 * Real.pi) ^ ((1 : ℝ) / 4)
  have hc_nonneg : 0 ≤ c := by positivity
  let δρ : ℝ → ℝ → ℝ → ℝ := fun p y s ↦ c * m₀ p y s - ρ_eq y
  let dδρ : ℝ → ℝ → ℝ := fun y s ↦ c * dm₀ y s
  have hδρ_cont : ContinuousOn (fun q : ℝ × ℝ ↦ δρ q.1 q.2 t)
      (Metric.closedBall p₀ ε ×ˢ Set.Icc a b) :=
    (continuousOn_const.mul hm₀_cont).sub (hρ_eq_cont.comp continuousOn_snd fun _ hq ↦ hq.2)
  have hδρ_pderiv : ∀ q ∈ Metric.closedBall p₀ ε ×ˢ Set.Icc a b,
      DifferentiableAt ℝ (fun r ↦ δρ r q.2 t) q.1 := fun q hq ↦
    ((hm₀_pderiv q hq).const_mul c).sub_const (ρ_eq q.2)
  have hδρ_deriv_eq : ∀ q ∈ Metric.closedBall p₀ ε ×ˢ Set.Icc a b,
      deriv (fun r ↦ δρ r q.2 t) q.1 = c * deriv (fun r ↦ m₀ r q.2 t) q.1 := fun q hq ↦
    (((hm₀_pderiv q hq).hasDerivAt.const_mul c).sub_const (ρ_eq q.2)).deriv
  have hδρ_pderiv_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun r ↦ δρ r q.2 t) q.1)
      (Metric.closedBall p₀ ε ×ˢ Set.Icc a b) :=
    (hm₀_pderiv_cont.const_mul c).congr fun q hq ↦ hδρ_deriv_eq q hq
  have hdδρ : ∀ x' ∈ Set.Icc a b, deriv (fun r ↦ δρ r x' t) p₀ = dδρ x' t := fun x' hx' ↦ by
    rw [hδρ_deriv_eq (p₀, x') ⟨Metric.mem_closedBall_self hε.le, hx'⟩, hdm₀ x' hx']
  have hsens := poissonField_sensitivity_eq hab hε hx hφ_a hφ_b hφ_cont hφ_diff hdφ_diff hpois hE
    hδρ_cont hδρ_pderiv hδρ_pderiv_cont hdδρ
  have hbnd := dirichletPoisson_field_sensitivity_bound hab hε hx hφ_a hφ_b hφ_cont hφ_diff hdφ_diff
    hpois hE hδρ_cont hδρ_pderiv hδρ_pderiv_cont hdδρ
  have h_abs : ∫ x' in a..b, |dδρ x' t| = c * ∫ x' in a..b, |dm₀ x' t| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x' _ ↦ ?_
    dsimp only [dδρ]
    rw [abs_mul, abs_of_nonneg hc_nonneg]
  exact ⟨hsens, h_abs ▸ hbnd⟩

/-- Joint non-vacuity witness for `poissonField_sensitivity_eq`: on `[a, b] = [0, 1]`, `p₀ = 0`,
`ε = 1`, `t = 0`, `x = 1/4`, with `δρ(p, y, _) = p`, `φ(p, y, _) = (p/2) * y * (1 - y)`, and
`E(p, y, _) = -(p/2) * (1 - 2y)`, all hypotheses of `poissonField_sensitivity_eq` hold jointly and
the Poisson electric-field sensitivity equals `-1 / 4 ≠ 0`. -/
theorem exists_joint_poissonField_sensitivity_witness :
    ∃ (a b p₀ ε t x : ℝ) (E φ δρ : ℝ → ℝ → ℝ → ℝ) (dδρ : ℝ → ℝ → ℝ),
      a < b ∧ 0 < ε ∧ x ∈ Set.Ioo a b ∧
      (∀ p ∈ Metric.closedBall p₀ ε, φ p a t = 0) ∧
      (∀ p ∈ Metric.closedBall p₀ ε, φ p b t = 0) ∧
      (∀ p ∈ Metric.closedBall p₀ ε, ContinuousOn (fun y ↦ φ p y t) (Set.Icc a b)) ∧
      (∀ p ∈ Metric.closedBall p₀ ε, ∀ y ∈ Set.Ioo a b,
        DifferentiableAt ℝ (fun z ↦ φ p z t) y) ∧
      (∀ p ∈ Metric.closedBall p₀ ε, ∀ y ∈ Set.Ioo a b,
        DifferentiableAt ℝ (deriv (fun z ↦ φ p z t)) y) ∧
      (∀ p ∈ Metric.closedBall p₀ ε, ∀ y ∈ Set.Ioo a b,
        -deriv (deriv (fun z ↦ φ p z t)) y = δρ p y t) ∧
      (∀ p ∈ Metric.closedBall p₀ ε, E p x t = -deriv (fun z ↦ φ p z t) x) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ δρ q.1 q.2 t)
        (Metric.closedBall p₀ ε ×ˢ Set.Icc a b) ∧
      (∀ q ∈ Metric.closedBall p₀ ε ×ˢ Set.Icc a b,
        DifferentiableAt ℝ (fun r ↦ δρ r q.2 t) q.1) ∧
      ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun r ↦ δρ r q.2 t) q.1)
        (Metric.closedBall p₀ ε ×ˢ Set.Icc a b) ∧
      (∀ x' ∈ Set.Icc a b, deriv (fun r ↦ δρ r x' t) p₀ = dδρ x' t) ∧
      HasDerivAt (fun p ↦ E p x t)
        (-∫ x' in a..b, deriv (fun y ↦ dirichletGreen a b y x') x * dδρ x' t) p₀ ∧
      (-∫ x' in a..b, deriv (fun y ↦ dirichletGreen a b y x') x * dδρ x' t) = -1 / 4 ∧
      (-1 / 4 : ℝ) ≠ 0 := by
  let a : ℝ := 0
  let b : ℝ := 1
  let p₀ : ℝ := 0
  let ε : ℝ := 1
  let t : ℝ := 0
  let x : ℝ := 1 / 4
  let δρ : ℝ → ℝ → ℝ → ℝ := fun p _ _ ↦ p
  let φ : ℝ → ℝ → ℝ → ℝ := fun p y _ ↦ (p / 2) * y * (1 - y)
  let E : ℝ → ℝ → ℝ → ℝ := fun p y _ ↦ -(p / 2) * (1 - 2 * y)
  let dδρ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hd1 : ∀ p y : ℝ, HasDerivAt (fun z ↦ φ p z t) ((p / 2) * (1 - 2 * y)) y := fun p y ↦ by
    have h := ((hasDerivAt_id' y).const_mul (p / 2)).fun_mul
      ((hasDerivAt_const y 1).fun_sub (hasDerivAt_id' y))
    dsimp only [φ]
    convert h using 1; ring
  have hd1_eq : ∀ p : ℝ, deriv (fun z ↦ φ p z t) = fun y ↦ (p / 2) * (1 - 2 * y) :=
    fun p ↦ funext fun y ↦ (hd1 p y).deriv
  have hd2 : ∀ p y : ℝ, HasDerivAt (deriv (fun z ↦ φ p z t)) (-p) y := fun p y ↦ by
    rw [hd1_eq p]
    have h := ((hasDerivAt_const y 1).fun_sub ((hasDerivAt_id' y).const_mul 2)).const_mul (p / 2)
    convert h using 1; ring
  have hφ_a : ∀ p ∈ Metric.closedBall p₀ ε, φ p a t = 0 := fun _ _ ↦ by simp [φ, a]
  have hφ_b : ∀ p ∈ Metric.closedBall p₀ ε, φ p b t = 0 := fun _ _ ↦ by simp [φ, b]
  have hφ_cont : ∀ p ∈ Metric.closedBall p₀ ε, ContinuousOn (fun y ↦ φ p y t) (Set.Icc a b) :=
    fun _ _ ↦ by dsimp only [φ]; fun_prop
  have hφ_diff : ∀ p ∈ Metric.closedBall p₀ ε, ∀ y ∈ Set.Ioo a b,
      DifferentiableAt ℝ (fun z ↦ φ p z t) y := fun p _ y _ ↦ (hd1 p y).differentiableAt
  have hdφ_diff : ∀ p ∈ Metric.closedBall p₀ ε, ∀ y ∈ Set.Ioo a b,
      DifferentiableAt ℝ (deriv (fun z ↦ φ p z t)) y := fun p _ y _ ↦ (hd2 p y).differentiableAt
  have hpois : ∀ p ∈ Metric.closedBall p₀ ε, ∀ y ∈ Set.Ioo a b,
      -deriv (deriv (fun z ↦ φ p z t)) y = δρ p y t := fun p _ y _ ↦ by
    rw [(hd2 p y).deriv, neg_neg]
  have hE : ∀ p ∈ Metric.closedBall p₀ ε, E p x t = -deriv (fun z ↦ φ p z t) x := fun p _ ↦ by
    rw [hd1_eq p]; dsimp only [E]; ring
  have hδρ_cont : ContinuousOn (fun q : ℝ × ℝ ↦ δρ q.1 q.2 t)
      (Metric.closedBall p₀ ε ×ˢ Set.Icc a b) := continuous_fst.continuousOn
  have hδρ_pderiv : ∀ q ∈ Metric.closedBall p₀ ε ×ˢ Set.Icc a b,
      DifferentiableAt ℝ (fun r ↦ δρ r q.2 t) q.1 := fun _ _ ↦ differentiableAt_id
  have hδρ_pderiv_cont : ContinuousOn (fun q : ℝ × ℝ ↦ deriv (fun r ↦ δρ r q.2 t) q.1)
      (Metric.closedBall p₀ ε ×ˢ Set.Icc a b) := by
    have h : (fun q : ℝ × ℝ ↦ deriv (fun r ↦ δρ r q.2 t) q.1) = fun _ ↦ 1 :=
      funext fun _ ↦ by simp [δρ]
    rw [h]; exact continuousOn_const
  have hdδρ : ∀ x' ∈ Set.Icc a b, deriv (fun r ↦ δρ r x' t) p₀ = dδρ x' t :=
    fun _ _ ↦ by simp [δρ, dδρ]
  have hsens := poissonField_sensitivity_eq (a := a) (b := b) (p₀ := p₀) (ε := ε) (t := t) (x := x)
    (E := E) (φ := φ) (δρ := δρ) (dδρ := dδρ) (by norm_num) (by norm_num)
    (by constructor <;> norm_num) hφ_a hφ_b hφ_cont hφ_diff hdφ_diff hpois hE hδρ_cont hδρ_pderiv
    hδρ_pderiv_cont hdδρ
  have hdir : HasDerivAt (fun p ↦ E p x t) (-1 / 4) p₀ := by
    have hfn : (fun p ↦ E p x t) = fun p ↦ (-1 / 4 : ℝ) * p := by
      ext p; dsimp only [E, x]; ring
    rw [hfn]; simpa using (hasDerivAt_id p₀).const_mul (-1 / 4 : ℝ)
  exact ⟨a, b, p₀, ε, t, x, E, φ, δρ, dδρ, by norm_num, by norm_num, by constructor <;> norm_num,
    hφ_a, hφ_b, hφ_cont, hφ_diff, hdφ_diff, hpois, hE, hδρ_cont, hδρ_pderiv, hδρ_pderiv_cont,
    hdδρ, hsens, hsens.unique hdir, by norm_num⟩

/-- Exact continuous adjoint gradient (`eq:cont adjoint gradient`, `main_v1.tex:746`). -/
noncomputable def exactAdjointGrad (N : ℕ) (a b T : ℝ)
    (lam m : ℝ → ℝ → Fin (N + 1) → ℝ) (dE ψ : ℝ → ℝ → ℝ) : ℝ :=
  -∫ t in (0 : ℝ)..T, ∫ x in a..b,
    dotProduct (lam x t) ((dE x t + ψ x t) • (sourceMatrix N *ᵥ m x t))

theorem exactAdjointGrad_def (N : ℕ) (a b T : ℝ)
    (lam m : ℝ → ℝ → Fin (N + 1) → ℝ) (dE ψ : ℝ → ℝ → ℝ) :
    exactAdjointGrad N a b T lam m dE ψ =
      -∫ t in (0 : ℝ)..T, ∫ x in a..b,
        dotProduct (lam x t) ((dE x t + ψ x t) • (sourceMatrix N *ᵥ m x t)) :=
  by unfold exactAdjointGrad; rfl

/-- Approximate adjoint gradient omitting the electric-field sensitivity $\partial_{\alpha_k} E_N$
(`eq:approx grad`, `main_v1.tex:755`). -/
noncomputable def approxAdjointGrad (N : ℕ) (a b T : ℝ)
    (lam m : ℝ → ℝ → Fin (N + 1) → ℝ) (ψ : ℝ → ℝ → ℝ) : ℝ :=
  -∫ t in (0 : ℝ)..T, ∫ x in a..b,
    dotProduct (lam x t) (ψ x t • (sourceMatrix N *ᵥ m x t))

theorem approxAdjointGrad_def (N : ℕ) (a b T : ℝ)
    (lam m : ℝ → ℝ → Fin (N + 1) → ℝ) (ψ : ℝ → ℝ → ℝ) :
    approxAdjointGrad N a b T lam m ψ =
      -∫ t in (0 : ℝ)..T, ∫ x in a..b,
        dotProduct (lam x t) (ψ x t • (sourceMatrix N *ᵥ m x t)) :=
  by unfold approxAdjointGrad; rfl

/-- Error bound for omitting $\partial_{\alpha_k} E_N$ in `eq:approx grad`
(`main_v1.tex:753-756`): if $|\partial_{\alpha_k} E_N(x, t)| \le C_E$ on `[a, b] × [0, T]`, then
$|g_{\mathrm{exact}} - g_{\mathrm{approx}}|
\le C_E \int_0^T \int_a^b |\lambda(x,t)^\top D_N \mathbf{m}(x,t)|\,dx\,dt$. -/
theorem approxAdjointGrad_error_bound (N : ℕ) {a b T C_E : ℝ}
    (hab : a ≤ b) (hT : 0 ≤ T)
    {lam m : ℝ → ℝ → Fin (N + 1) → ℝ} {dE ψ : ℝ → ℝ → ℝ}
    (hlam_cont : ContinuousOn (fun q : ℝ × ℝ ↦ lam q.1 q.2) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hm_cont : ContinuousOn (fun q : ℝ × ℝ ↦ m q.1 q.2) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hdE_cont : ContinuousOn (fun q : ℝ × ℝ ↦ dE q.1 q.2) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hψ_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ψ q.1 q.2) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hCE : ∀ x ∈ Set.Icc a b, ∀ t ∈ Set.Icc 0 T, |dE x t| ≤ C_E) :
    |exactAdjointGrad N a b T lam m dE ψ - approxAdjointGrad N a b T lam m ψ| ≤
      C_E * ∫ t in (0 : ℝ)..T, ∫ x in a..b,
        |dotProduct (lam x t) (sourceMatrix N *ᵥ m x t)| := by
  let S : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc 0 T
  let s : ℝ → ℝ → ℝ := fun x t ↦ dotProduct (lam x t) (sourceMatrix N *ᵥ m x t)
  have hs_cont : ContinuousOn (fun q : ℝ × ℝ ↦ s q.1 q.2) S :=
    continuousOn_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).comp_continuousOn hlam_cont).mul
        (continuousOn_finsetSum Finset.univ fun j _ ↦
          continuousOn_const.mul ((continuous_apply j).comp_continuousOn hm_cont))
  have outer_int : ∀ {g : ℝ → ℝ → ℝ}, ContinuousOn (fun q : ℝ × ℝ ↦ g q.1 q.2) S →
      IntervalIntegrable (fun t ↦ ∫ x in a..b, g x t) volume 0 T :=
    fun hg ↦ intervalIntegrable_integral_prod_of_continuousOn hab hT hg
  have inner_int : ∀ {g : ℝ → ℝ → ℝ}, ContinuousOn (fun q : ℝ × ℝ ↦ g q.1 q.2) S →
      ∀ t ∈ Set.Icc 0 T, IntervalIntegrable (fun x ↦ g x t) volume a b := fun hg t ht ↦
    (hg.comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, ht⟩).intervalIntegrable_of_Icc hab
  have h1_cont : ContinuousOn (fun q : ℝ × ℝ ↦ (dE q.1 q.2 + ψ q.1 q.2) * s q.1 q.2) S :=
    (hdE_cont.add hψ_cont).mul hs_cont
  have h2_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ψ q.1 q.2 * s q.1 q.2) S := hψ_cont.mul hs_cont
  have h3_cont : ContinuousOn (fun q : ℝ × ℝ ↦ dE q.1 q.2 * s q.1 q.2) S := hdE_cont.mul hs_cont
  have h4_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ‖dE q.1 q.2 * s q.1 q.2‖) S :=
    continuous_norm.comp_continuousOn h3_cont
  have h5_cont : ContinuousOn (fun q : ℝ × ℝ ↦ |s q.1 q.2|) S :=
    continuous_abs.comp_continuousOn hs_cont
  have hdiff_eq : exactAdjointGrad N a b T lam m dE ψ - approxAdjointGrad N a b T lam m ψ =
      -∫ t in (0 : ℝ)..T, ∫ x in a..b, dE x t * s x t := by
    rw [exactAdjointGrad_def, approxAdjointGrad_def]
    simp only [dotProduct_smul, smul_eq_mul]
    rw [sub_neg_eq_add, neg_add_eq_sub, ← neg_sub]
    congr 1
    rw [← intervalIntegral.integral_sub (outer_int h1_cont) (outer_int h2_cont)]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT] at ht
    have hi1 : IntervalIntegrable (fun x ↦ (dE x t + ψ x t) * s x t) volume a b :=
      inner_int (g := fun x t ↦ (dE x t + ψ x t) * s x t) h1_cont t ht
    have hi2 : IntervalIntegrable (fun x ↦ ψ x t * s x t) volume a b :=
      inner_int (g := fun x t ↦ ψ x t * s x t) h2_cont t ht
    change (∫ x in a..b, (dE x t + ψ x t) * s x t) - ∫ x in a..b, ψ x t * s x t = _
    rw [← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hdiff_eq, abs_neg, ← Real.norm_eq_abs]
  calc
    ‖∫ t in (0 : ℝ)..T, ∫ x in a..b, dE x t * s x t‖
        ≤ ∫ t in (0 : ℝ)..T, ‖∫ x in a..b, dE x t * s x t‖ :=
          intervalIntegral.norm_integral_le_integral_norm hT
    _ ≤ ∫ t in (0 : ℝ)..T, ∫ x in a..b, C_E * |s x t| := by
        refine intervalIntegral.integral_mono_on hT
          (outer_int h3_cont).norm (outer_int (continuousOn_const.mul h5_cont)) fun t ht ↦ ?_
        have h4_int : IntervalIntegrable (fun x ↦ ‖dE x t * s x t‖) volume a b :=
          inner_int (g := fun x t ↦ ‖dE x t * s x t‖) h4_cont t ht
        have h5_int : IntervalIntegrable (fun x ↦ C_E * |s x t|) volume a b :=
          inner_int (g := fun x t ↦ C_E * |s x t|) (continuousOn_const.mul h5_cont) t ht
        calc
          ‖∫ x in a..b, dE x t * s x t‖ ≤ ∫ x in a..b, ‖dE x t * s x t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hab
          _ ≤ ∫ x in a..b, C_E * |s x t| := by
            refine intervalIntegral.integral_mono_on hab h4_int h5_int fun x hx ↦ ?_
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hCE x hx t ht) (abs_nonneg _)
    _ = C_E * ∫ t in (0 : ℝ)..T, ∫ x in a..b, |s x t| := by
        simp_rw [intervalIntegral.integral_const_mul]

/-- Approximate adjoint gradient error bound directly from the Green-kernel density sensitivity
(`main_v1.tex:751-756`): if
$dE(x, t) = -\int_a^b \partial_x G(x, x')\,d\delta\rho(x', t)\,dx'$ on $(a, b) \times [0, T]$ and
$\int_a^b |d\delta\rho(x', t)|\,dx' \le C_E$ on $[0, T]$, then
$|g_{\mathrm{exact}} - g_{\mathrm{approx}}|
\le C_E \int_0^T \int_a^b |\lambda(x, t)^\top D_N \mathbf{m}(x, t)|\,dx\,dt$. -/
theorem approxAdjointGrad_error_bound_of_density_bound (N : ℕ) {a b T C_E : ℝ}
    (hab : a ≤ b) (hT : 0 ≤ T)
    {lam m : ℝ → ℝ → Fin (N + 1) → ℝ} {dE ψ dδρ : ℝ → ℝ → ℝ}
    (hlam_cont : ContinuousOn (fun q : ℝ × ℝ ↦ lam q.1 q.2) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hm_cont : ContinuousOn (fun q : ℝ × ℝ ↦ m q.1 q.2) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hdE_cont : ContinuousOn (fun q : ℝ × ℝ ↦ dE q.1 q.2) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hψ_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ψ q.1 q.2) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hdδρ_cont : ∀ t ∈ Set.Icc 0 T, ContinuousOn (fun x' ↦ dδρ x' t) (Set.Icc a b))
    (hdE_green : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Icc 0 T,
      dE x t = -∫ x' in a..b, deriv (fun y ↦ dirichletGreen a b y x') x * dδρ x' t)
    (hCE : ∀ t ∈ Set.Icc 0 T, ∫ x' in a..b, |dδρ x' t| ≤ C_E) :
    |exactAdjointGrad N a b T lam m dE ψ - approxAdjointGrad N a b T lam m ψ| ≤
      C_E * ∫ t in (0 : ℝ)..T, ∫ x in a..b,
        |dotProduct (lam x t) (sourceMatrix N *ᵥ m x t)| := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp [exactAdjointGrad_def, approxAdjointGrad_def]
  · refine approxAdjointGrad_error_bound N hab hT hlam_cont hm_cont hdE_cont hψ_cont ?_
    intro x hx t ht
    have hg_cont : ContinuousOn (fun y ↦ |dE y t|) (Set.Icc a b) :=
      continuous_abs.comp_continuousOn
        (hdE_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun _ hy ↦ ⟨hy, ht⟩)
    have hx_mem : x ∈ closure (Set.Ioo a b) := by
      rw [closure_Ioo hlt.ne]; exact hx
    have hne : (nhdsWithin x (Set.Ioo a b)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp hx_mem
    have htend : Filter.Tendsto (fun y ↦ |dE y t|) (nhdsWithin x (Set.Ioo a b))
        (nhds |dE x t|) :=
      (hg_cont x hx).mono_left (nhdsWithin_mono x Set.Ioo_subset_Icc_self)
    refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun y hy ↦ ?_)
    rw [hdE_green y hy t ht]
    exact (poissonField_sensitivity_bound hab (hdδρ_cont t ht)).trans (hCE t ht)

/-- End-to-end approximate adjoint gradient omission error bound from the 1D Dirichlet Poisson
boundary-value sensitivity assumptions (`main_v1.tex:750-756`): differentiating the Dirichlet
Poisson electric field $E_N = -\partial_x \phi_N$ with $-\partial_x^2 \phi_N = \delta\rho_N$ and
$\phi_N(a, t) = \phi_N(b, t) = 0$ yields the Green's representation
$\partial_{\alpha_k} E_N(x, t) = -\int_a^b \partial_x G(x, x')\,\partial_{\alpha_k}\delta\rho_N$,
whose $L^1(a, b)$ bound $\int_a^b |\partial_{\alpha_k}\delta\rho_N(x', t)|\,dx' \le C_E$ implies
$|g_{\mathrm{exact}} - g_{\mathrm{approx}}|
\le C_E \int_0^T \int_a^b |\lambda(x, t)^\top D_N \mathbf{m}(x, t)|\,dx\,dt$. -/
theorem approxAdjointGrad_error_bound_of_poisson_sensitivity (N : ℕ) {a b T p₀ ε C_E : ℝ}
    (hab : a < b) (hT : 0 ≤ T) (hε : 0 < ε)
    {lam m : ℝ → ℝ → Fin (N + 1) → ℝ} {E φ δρ : ℝ → ℝ → ℝ → ℝ} {dE ψ dδρ : ℝ → ℝ → ℝ}
    (hφ_a : ∀ t ∈ Set.Icc 0 T, ∀ p ∈ Metric.closedBall p₀ ε, φ p a t = 0)
    (hφ_b : ∀ t ∈ Set.Icc 0 T, ∀ p ∈ Metric.closedBall p₀ ε, φ p b t = 0)
    (hφ_cont : ∀ t ∈ Set.Icc 0 T, ∀ p ∈ Metric.closedBall p₀ ε,
      ContinuousOn (fun y ↦ φ p y t) (Set.Icc a b))
    (hφ_diff : ∀ t ∈ Set.Icc 0 T, ∀ p ∈ Metric.closedBall p₀ ε, ∀ y ∈ Set.Ioo a b,
      DifferentiableAt ℝ (fun z ↦ φ p z t) y)
    (hdφ_diff : ∀ t ∈ Set.Icc 0 T, ∀ p ∈ Metric.closedBall p₀ ε, ∀ y ∈ Set.Ioo a b,
      DifferentiableAt ℝ (deriv (fun z ↦ φ p z t)) y)
    (hpois : ∀ t ∈ Set.Icc 0 T, ∀ p ∈ Metric.closedBall p₀ ε, ∀ y ∈ Set.Ioo a b,
      -deriv (deriv (fun z ↦ φ p z t)) y = δρ p y t)
    (hE : ∀ t ∈ Set.Icc 0 T, ∀ p ∈ Metric.closedBall p₀ ε, ∀ x ∈ Set.Ioo a b,
      E p x t = -deriv (fun z ↦ φ p z t) x)
    (hδρ_cont : ∀ t ∈ Set.Icc 0 T, ContinuousOn (fun q : ℝ × ℝ ↦ δρ q.1 q.2 t)
      (Metric.closedBall p₀ ε ×ˢ Set.Icc a b))
    (hδρ_pderiv : ∀ t ∈ Set.Icc 0 T, ∀ q ∈ Metric.closedBall p₀ ε ×ˢ Set.Icc a b,
      DifferentiableAt ℝ (fun r ↦ δρ r q.2 t) q.1)
    (hδρ_pderiv_cont : ∀ t ∈ Set.Icc 0 T, ContinuousOn
      (fun q : ℝ × ℝ ↦ deriv (fun r ↦ δρ r q.2 t) q.1)
      (Metric.closedBall p₀ ε ×ˢ Set.Icc a b))
    (hdδρ : ∀ t ∈ Set.Icc 0 T, ∀ x' ∈ Set.Icc a b, deriv (fun r ↦ δρ r x' t) p₀ = dδρ x' t)
    (hdE : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Icc 0 T, deriv (fun r ↦ E r x t) p₀ = dE x t)
    (hlam_cont : ContinuousOn (fun q : ℝ × ℝ ↦ lam q.1 q.2) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hm_cont : ContinuousOn (fun q : ℝ × ℝ ↦ m q.1 q.2) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hdE_cont : ContinuousOn (fun q : ℝ × ℝ ↦ dE q.1 q.2) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hψ_cont : ContinuousOn (fun q : ℝ × ℝ ↦ ψ q.1 q.2) (Set.Icc a b ×ˢ Set.Icc 0 T))
    (hCE : ∀ t ∈ Set.Icc 0 T, ∫ x' in a..b, |dδρ x' t| ≤ C_E) :
    |exactAdjointGrad N a b T lam m dE ψ - approxAdjointGrad N a b T lam m ψ| ≤
      C_E * ∫ t in (0 : ℝ)..T, ∫ x in a..b,
        |dotProduct (lam x t) (sourceMatrix N *ᵥ m x t)| := by
  have hdδρ_cont : ∀ t ∈ Set.Icc 0 T, ContinuousOn (fun x' ↦ dδρ x' t) (Set.Icc a b) := by
    intro t ht
    have hcont := (hδρ_pderiv_cont t ht).comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ hx' ↦ ⟨Metric.mem_closedBall_self hε.le, hx'⟩
    exact hcont.congr fun x' hx' ↦ (hdδρ t ht x' hx').symm
  have hdE_green : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Icc 0 T,
      dE x t = -∫ x' in a..b, deriv (fun y ↦ dirichletGreen a b y x') x * dδρ x' t := by
    intro x hx t ht
    have hsens := poissonField_sensitivity_eq hab hε hx (hφ_a t ht) (hφ_b t ht) (hφ_cont t ht)
      (hφ_diff t ht) (hdφ_diff t ht) (hpois t ht) (fun p hp ↦ hE t ht p hp x hx)
      (hδρ_cont t ht) (hδρ_pderiv t ht) (hδρ_pderiv_cont t ht) (hdδρ t ht)
    rw [← hdE x hx t ht, hsens.deriv]
  exact approxAdjointGrad_error_bound_of_density_bound N hab.le hT hlam_cont hm_cont hdE_cont
    hψ_cont hdδρ_cont hdE_green hCE

/-- Joint non-vacuity witness for `approxAdjointGrad_error_bound_of_poisson_sensitivity`: on
`N = 1`, `[a, b] = [0, 1]`, `[0, T] = [0, 1]`, `p₀ = 0`, `ε = 1`, `C_E = 1`, with
`δρ(p, y, _) = p`, `φ(p, y, _) = (p/2) * y * (1 - y)`, `E(p, y, _) = -(p/2) * (1 - 2y)`,
`lam(x, _) = ![0, 1 - 2x]`, `m = 1`, and `ψ = 1`, all Poisson sensitivity, regularity, and $L^1$
density hypotheses hold jointly with $|g_{\mathrm{exact}} - g_{\mathrm{approx}}| = 1/6 \ne 0$. -/
theorem exists_joint_approxAdjointGrad_error_bound_witness :
    ∃ (N : ℕ) (a b T p₀ ε C_E : ℝ) (lam m : ℝ → ℝ → Fin (N + 1) → ℝ)
      (E φ δρ : ℝ → ℝ → ℝ → ℝ) (dE ψ dδρ : ℝ → ℝ → ℝ),
      a < b ∧ 0 ≤ T ∧ 0 < ε ∧
      (∀ t ∈ Set.Icc 0 T, ∀ p ∈ Metric.closedBall p₀ ε, φ p a t = 0) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ p ∈ Metric.closedBall p₀ ε, φ p b t = 0) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ p ∈ Metric.closedBall p₀ ε, ∀ y ∈ Set.Ioo a b,
        -deriv (deriv (fun z ↦ φ p z t)) y = δρ p y t) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ p ∈ Metric.closedBall p₀ ε, ∀ x ∈ Set.Ioo a b,
        E p x t = -deriv (fun z ↦ φ p z t) x) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x' ∈ Set.Icc a b, deriv (fun r ↦ δρ r x' t) p₀ = dδρ x' t) ∧
      (∀ t ∈ Set.Icc 0 T, ∫ x' in a..b, |dδρ x' t| ≤ C_E) ∧
      (∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Icc 0 T, deriv (fun r ↦ E r x t) p₀ = dE x t) ∧
      |exactAdjointGrad N a b T lam m dE ψ - approxAdjointGrad N a b T lam m ψ| = 1 / 6 ∧
      |exactAdjointGrad N a b T lam m dE ψ - approxAdjointGrad N a b T lam m ψ| ≤
        C_E * ∫ t in (0 : ℝ)..T, ∫ x in a..b,
          |dotProduct (lam x t) (sourceMatrix N *ᵥ m x t)| ∧
      (1 / 6 : ℝ) ≠ 0 := by
  let N : ℕ := 1
  let a : ℝ := 0
  let b : ℝ := 1
  let T : ℝ := 1
  let p₀ : ℝ := 0
  let ε : ℝ := 1
  let C_E : ℝ := 1
  let δρ : ℝ → ℝ → ℝ → ℝ := fun p _ _ ↦ p
  let φ : ℝ → ℝ → ℝ → ℝ := fun p y _ ↦ (p / 2) * y * (1 - y)
  let E : ℝ → ℝ → ℝ → ℝ := fun p y _ ↦ -(p / 2) * (1 - 2 * y)
  let dδρ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  let dE : ℝ → ℝ → ℝ := fun x _ ↦ -(1 / 2) * (1 - 2 * x)
  let lam : ℝ → ℝ → Fin 2 → ℝ := fun x _ i ↦ if i = 0 then 0 else 1 - 2 * x
  let m : ℝ → ℝ → Fin 2 → ℝ := fun _ _ _ ↦ 1
  let ψ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
  have hd1 : ∀ p t y : ℝ, HasDerivAt (fun z ↦ φ p z t) ((p / 2) * (1 - 2 * y)) y := fun p t y ↦ by
    have h := ((hasDerivAt_id' y).const_mul (p / 2)).fun_mul
      ((hasDerivAt_const y 1).fun_sub (hasDerivAt_id' y))
    dsimp only [φ]
    convert h using 1; ring
  have hd1_eq : ∀ p t : ℝ, deriv (fun z ↦ φ p z t) = fun y ↦ (p / 2) * (1 - 2 * y) :=
    fun p t ↦ funext fun y ↦ (hd1 p t y).deriv
  have hd2 : ∀ p t y : ℝ, HasDerivAt (deriv (fun z ↦ φ p z t)) (-p) y := fun p t y ↦ by
    rw [hd1_eq p t]
    have h := ((hasDerivAt_const y 1).fun_sub ((hasDerivAt_id' y).const_mul 2)).const_mul (p / 2)
    convert h using 1; ring
  have hφ_a : ∀ t ∈ Set.Icc 0 T, ∀ p ∈ Metric.closedBall p₀ ε, φ p a t = 0 :=
    fun _ _ _ _ ↦ by simp [φ, a]
  have hφ_b : ∀ t ∈ Set.Icc 0 T, ∀ p ∈ Metric.closedBall p₀ ε, φ p b t = 0 :=
    fun _ _ _ _ ↦ by simp [φ, b]
  have hpois : ∀ t ∈ Set.Icc 0 T, ∀ p ∈ Metric.closedBall p₀ ε, ∀ y ∈ Set.Ioo a b,
      -deriv (deriv (fun z ↦ φ p z t)) y = δρ p y t :=
    fun t _ p _ y _ ↦ by rw [(hd2 p t y).deriv, neg_neg]
  have hE : ∀ t ∈ Set.Icc 0 T, ∀ p ∈ Metric.closedBall p₀ ε, ∀ x ∈ Set.Ioo a b,
      E p x t = -deriv (fun z ↦ φ p z t) x :=
    fun t _ p _ x _ ↦ by rw [hd1_eq p t]; dsimp only [E]; ring
  have hdδρ : ∀ t ∈ Set.Icc 0 T, ∀ x' ∈ Set.Icc a b, deriv (fun r ↦ δρ r x' t) p₀ = dδρ x' t :=
    fun _ _ _ _ ↦ by simp [δρ, dδρ]
  have hdE : ∀ x ∈ Set.Ioo a b, ∀ t ∈ Set.Icc 0 T, deriv (fun r ↦ E r x t) p₀ = dE x t :=
    fun x _ t _ ↦ by
      have h : (fun r ↦ E r x t) = fun r ↦ (-(1 / 2) * (1 - 2 * x)) * r := by
        ext r; dsimp only [E]; ring
      rw [h]
      simp [dE]
  have hCE : ∀ t ∈ Set.Icc 0 T, ∫ x' in a..b, |dδρ x' t| ≤ C_E := fun _ _ ↦ by
    simp [dδρ, a, b, C_E]
  have hlam_cont : ContinuousOn (fun q : ℝ × ℝ ↦ lam q.1 q.2) (Set.Icc a b ×ˢ Set.Icc 0 T) :=
    continuousOn_pi.mpr fun i ↦ by
      fin_cases i
      · exact (continuousOn_const : ContinuousOn (fun _ : ℝ × ℝ ↦ (0 : ℝ)) _).congr
          fun _ _ ↦ by simp [lam]
      · exact ((continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn :
          ContinuousOn (fun q : ℝ × ℝ ↦ 1 - 2 * q.1) _).congr fun _ _ ↦ by simp [lam]
  have hdE_cont : ContinuousOn (fun q : ℝ × ℝ ↦ dE q.1 q.2) (Set.Icc a b ×ˢ Set.Icc 0 T) :=
    (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_fst))).continuousOn
  have hbound := approxAdjointGrad_error_bound_of_poisson_sensitivity N (a := a) (b := b) (T := T)
    (p₀ := p₀) (ε := ε) (C_E := C_E) (lam := lam) (m := m) (E := E) (φ := φ) (δρ := δρ)
    (dE := dE) (ψ := ψ) (dδρ := dδρ) (by norm_num) (by norm_num) (by norm_num)
    hφ_a hφ_b
    (fun _ _ _ _ ↦ by dsimp only [φ]; fun_prop)
    (fun t _ p _ y _ ↦ (hd1 p t y).differentiableAt)
    (fun t _ p _ y _ ↦ (hd2 p t y).differentiableAt)
    hpois hE
    (fun _ _ ↦ continuous_fst.continuousOn) (fun _ _ _ _ ↦ differentiableAt_id)
    (fun t _ ↦ by
      have h : (fun q : ℝ × ℝ ↦ deriv (fun r ↦ δρ r q.2 t) q.1) = fun _ ↦ 1 :=
        funext fun _ ↦ by simp [δρ]
      rw [h]; exact continuousOn_const)
    hdδρ
    hdE hlam_cont continuousOn_const hdE_cont continuousOn_const hCE
  have hdot : ∀ x t : ℝ, dotProduct (lam x t) (sourceMatrix N *ᵥ m x t) = 1 - 2 * x :=
    fun x t ↦ by
      simp [dotProduct, Matrix.mulVec, lam, m, N, Fin.sum_univ_two]
  have hexact : exactAdjointGrad N a b T lam m dE ψ = 1 / 6 := by
    rw [exactAdjointGrad_def]
    have h_inner : ∀ t : ℝ, ∫ x in a..b,
        dotProduct (lam x t) ((dE x t + ψ x t) • (sourceMatrix N *ᵥ m x t)) = -1 / 6 := fun t ↦ by
      have hrew : (fun x ↦ dotProduct (lam x t) ((dE x t + ψ x t) • (sourceMatrix N *ᵥ m x t))) =
          fun x ↦ 1 / 2 - 2 * x ^ 2 := by
        ext x
        rw [dotProduct_smul, smul_eq_mul, hdot x t]
        dsimp only [dE, ψ]; ring
      rw [hrew]
      have hdF : ∀ x ∈ Set.uIcc a b,
          HasDerivAt (fun z ↦ (1 / 2 : ℝ) * z - (2 / 3 : ℝ) * z ^ 3) (1 / 2 - 2 * x ^ 2) x :=
        fun x _ ↦ by
          have h := ((hasDerivAt_id' x).const_mul (1 / 2 : ℝ)).fun_sub
            ((hasDerivAt_pow 3 x).const_mul (2 / 3 : ℝ))
          convert h using 1; norm_num; ring
      have hint : IntervalIntegrable (fun x ↦ (1 / 2 : ℝ) - 2 * x ^ 2) volume a b :=
        (continuous_const.sub (continuous_const.mul (continuous_pow 2))).intervalIntegrable a b
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF hint]
      norm_num [a, b]
    simp_rw [h_inner]
    norm_num [T]
  have happrox : approxAdjointGrad N a b T lam m ψ = 0 := by
    rw [approxAdjointGrad_def]
    have h_inner : ∀ t : ℝ, ∫ x in a..b,
        dotProduct (lam x t) (ψ x t • (sourceMatrix N *ᵥ m x t)) = 0 := fun t ↦ by
      have hrew : (fun x ↦ dotProduct (lam x t) (ψ x t • (sourceMatrix N *ᵥ m x t))) =
          fun x ↦ 1 - 2 * x := by
        ext x; rw [dotProduct_smul, smul_eq_mul, hdot x t]; dsimp only [ψ]; ring
      rw [hrew]
      have hdF : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun z ↦ z - z ^ 2) (1 - 2 * x) x :=
        fun x _ ↦ by
          have h := (hasDerivAt_id' x).fun_sub (hasDerivAt_pow 2 x)
          convert h using 1; norm_num
      have hint : IntervalIntegrable (fun x ↦ 1 - 2 * x) volume a b :=
        (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable a b
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdF hint]
      norm_num [a, b]
    simp_rw [h_inner]
    norm_num
  have hdiff_abs : |exactAdjointGrad N a b T lam m dE ψ - approxAdjointGrad N a b T lam m ψ| =
      1 / 6 := by
    rw [hexact, happrox]; norm_num
  exact ⟨N, a, b, T, p₀, ε, C_E, lam, m, E, φ, δρ, dE, ψ, dδρ,
    by norm_num, by norm_num, by norm_num, hφ_a, hφ_b, hpois, hE, hdδρ, hCE, hdE, hdiff_abs,
    hbound, by norm_num⟩

end Papers.arxiv_2508_18412

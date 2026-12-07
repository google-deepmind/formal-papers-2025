module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kimura, Hisanori Miyata, "Mass
   conservation and gelation for the Smoluchowski coagulation equation: a generalized moment
   approach", arXiv:2506.08017, https://arxiv.org/abs/2506.08017. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08017.GelationKernels

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gelation Kernel Examples and Ray Asymptotics

This module formalizes Examples 6.4 and 6.5 of Kimura and Miyata (`arXiv:2506.08017v1`),
establishing strict concavity, strict subadditivity, local integrability, coagulation-kernel
admissibility, finite-time gelation, and asymptotic behavior along rays $y = k x$ ($k > 0$) as
$x \to \infty$ for the gelation kernels associated with power-law weights $b(x) = x^\alpha$
($0 \le \alpha < 1$) and the logarithmic weight $b(x) = x / \log(x + 2)$.

## Main declarations

* `Papers.«arxiv-2506.08017».rpowWeight_nonneg`,
  `Papers.«arxiv-2506.08017».rpowWeight_continuousOn`,
  `Papers.«arxiv-2506.08017».rpowWeight_monotoneOn`,
  `Papers.«arxiv-2506.08017».rpowWeight_strictConcaveOn`,
  `Papers.«arxiv-2506.08017».rpowWeight_strictSubadditiveOn`,
  `Papers.«arxiv-2506.08017».gelationKernel_rpowWeight_isCoagulationKernel`,
  `Papers.«arxiv-2506.08017».gelationKernel_rpowWeight_exhibits_gelation`,
  `Papers.«arxiv-2506.08017».gelationKernel_rpowWeight_ray_asymptotic`, and
  `Papers.«arxiv-2506.08017».gelationKernel_rpowWeight_ray_isBigO`: Example 6.4 (`\label{ex1}`).
* `Papers.«arxiv-2506.08017».logWeight_nonneg`,
  `Papers.«arxiv-2506.08017».logWeight_continuousOn`,
  `Papers.«arxiv-2506.08017».logWeight_strictMonoOn`,
  `Papers.«arxiv-2506.08017».logWeight_strictConcaveOn`,
  `Papers.«arxiv-2506.08017».logWeight_strictSubadditiveOn`,
  `Papers.«arxiv-2506.08017».gelationKernel_logWeight_isCoagulationKernel`,
  `Papers.«arxiv-2506.08017».gelationKernel_logWeight_exhibits_gelation`,
  `Papers.«arxiv-2506.08017».gelationKernel_logWeight_ray_isBigO`, and
  `Papers.«arxiv-2506.08017».gelationKernel_logWeight_ray_asymptotic`: Example 6.5 (`\label{ex2}`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_08017

open Asymptotics Filter MeasureTheory Set Topology
open scoped ENNReal Interval

section GelationExamples

private theorem gelationKernel_locallyIntegrableOn_of_bdd {b : ℝ → ℝ}
    (hb : ContinuousOn b (Ici (0 : ℝ)))
    (hb_sub : StrictSubadditiveOn b (Ioi (0 : ℝ)))
    {lam mu eps : ℝ} (heps : 0 < eps)
    (hbdd : ∀ R > 0, ∃ C : ℝ, ∀ x ∈ Ioo (0 : ℝ) R, ∀ y ∈ Ioo (0 : ℝ) R,
      (lam * x * y - mu * (x + y + 1)) / (b x + b y - b (x + y)) ≤ C) :
    LocallyIntegrableOn (Function.uncurry (gelationKernel b lam mu eps))
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) := by
  have hnull_axes : volume ((Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) \ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) = 0 := by
    have hsub : (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) \ (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) ⊆
        (({0} : Set ℝ) ×ˢ univ) ∪ (univ ×ˢ ({0} : Set ℝ)) := by
      rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hnot⟩
      simp only [mem_prod, mem_Ioi, not_and_or, not_lt] at hnot
      rcases hnot with hx0 | hy0
      · exact Or.inl ⟨le_antisymm hx0 hx, mem_univ y⟩
      · exact Or.inr ⟨mem_univ x, le_antisymm hy0 hy⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
    · rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
  have hcont_ioi : ContinuousOn (Function.uncurry (gelationKernel b lam mu eps))
      (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
    have hnum : ContinuousOn (fun p : ℝ × ℝ ↦ lam * p.1 * p.2 - mu * (p.1 + p.2 + 1))
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
      (((continuous_const.mul continuous_fst).mul continuous_snd).sub
        (continuous_const.mul
          ((continuous_fst.add continuous_snd).add continuous_const))).continuousOn
    have hden : ContinuousOn (fun p : ℝ × ℝ ↦ b p.1 + b p.2 - b (p.1 + p.2))
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :=
      ((hb.comp continuous_fst.continuousOn fun (p : ℝ × ℝ) (hp : p ∈ Ioi 0 ×ˢ Ioi 0) ↦ hp.1.le).add
        (hb.comp continuous_snd.continuousOn
          fun (p : ℝ × ℝ) (hp : p ∈ Ioi 0 ×ˢ Ioi 0) ↦ hp.2.le)).sub
        (hb.comp (continuous_fst.add continuous_snd).continuousOn
          fun (p : ℝ × ℝ) (hp : p ∈ Ioi 0 ×ˢ Ioi 0) ↦ add_nonneg hp.1.le hp.2.le)
    have hquot : ContinuousOn
        (fun p : ℝ × ℝ ↦ (lam * p.1 * p.2 - mu * (p.1 + p.2 + 1)) /
          (b p.1 + b p.2 - b (p.1 + p.2)))
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
      refine hnum.div hden fun (p : ℝ × ℝ) (hp : p ∈ Ioi 0 ×ˢ Ioi 0) ↦ ?_
      have hpos : 0 < b p.1 + b p.2 - b (p.1 + p.2) := by linarith [hb_sub p.1 hp.1 p.2 hp.2]
      exact hpos.ne'
    exact hquot.sup continuousOn_const
  have hmeas_ici : AEStronglyMeasurable (Function.uncurry (gelationKernel b lam mu eps))
      (volume.restrict (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))) := by
    have hae_set : (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) =ᵐ[volume] (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := by
      rw [ae_eq_set]
      refine ⟨hnull_axes, measure_mono_null (fun p hp ↦ ?_) measure_empty⟩
      exact False.elim (hp.2 ⟨hp.1.1.le, hp.1.2.le⟩)
    rw [Measure.restrict_congr_set hae_set]
    exact hcont_ioi.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  intro p hp
  let R : ℝ := max p.1 p.2 + 1
  have hp1_nonneg : 0 ≤ p.1 := hp.1
  have hp1_le : p.1 ≤ max p.1 p.2 := le_max_left p.1 p.2
  have hp2_le : p.2 ≤ max p.1 p.2 := le_max_right p.1 p.2
  have hR_pos : 0 < R := by dsimp only [R]; linarith
  have hp_mem_open : p ∈ Iio R ×ˢ Iio R := by
    rw [mem_prod, mem_Iio, mem_Iio]
    dsimp only [R]
    exact ⟨by linarith, by linarith⟩
  let U : Set (ℝ × ℝ) := (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) ∩ (Iio R ×ˢ Iio R)
  refine ⟨U, inter_mem_nhdsWithin (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ))
    ((isOpen_Iio.prod isOpen_Iio).mem_nhds hp_mem_open), ?_⟩
  obtain ⟨C, hC⟩ := hbdd R hR_pos
  have hU_fin : volume U < ⊤ := by
    have hsub_ioc : U ⊆ Ioc (-1) R ×ˢ Ioc (-1) R := by
      rintro ⟨x, y⟩ ⟨⟨hx0, hy0⟩, ⟨hxR, hyR⟩⟩
      rw [mem_Ici] at hx0 hy0
      rw [mem_Iio] at hxR hyR
      exact ⟨⟨by linarith, hxR.le⟩, ⟨by linarith, hyR.le⟩⟩
    refine lt_of_le_of_lt (measure_mono hsub_ioc) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Ioc_lt_top measure_Ioc_lt_top
  have hU_sub : U ⊆ Ici (0 : ℝ) ×ˢ Ici (0 : ℝ) := inter_subset_left
  have hU_null : volume (U \ (Ioo (0 : ℝ) R ×ˢ Ioo (0 : ℝ) R)) = 0 := by
    refine measure_mono_null (fun q hq ↦ ?_) hnull_axes
    refine ⟨hU_sub hq.1, fun hioi ↦ hq.2 ?_⟩
    exact ⟨⟨hioi.1, hq.1.2.1⟩, ⟨hioi.2, hq.1.2.2⟩⟩
  have hdom : IntegrableOn (fun _ : ℝ × ℝ ↦ max C eps) U :=
    integrableOn_const (hs := hU_fin.ne)
  refine hdom.mono' (hmeas_ici.mono_measure (Measure.restrict_mono hU_sub le_rfl)) ?_
  rw [ae_restrict_iff' ((measurableSet_Ici.prod measurableSet_Ici).inter
    (isOpen_Iio.prod isOpen_Iio).measurableSet)]
  have hcompl : ∀ᵐ q, q ∉ U \ (Ioo (0 : ℝ) R ×ˢ Ioo (0 : ℝ) R) :=
    compl_mem_ae_iff.mpr hU_null
  filter_upwards [hcompl] with q hnot hqU
  have hq_ioo : q ∈ Ioo (0 : ℝ) R ×ˢ Ioo (0 : ℝ) R := by
    by_contra hq_not
    exact hnot ⟨hqU, hq_not⟩
  have hK_nn : 0 ≤ gelationKernel b lam mu eps q.1 q.2 := le_trans heps.le (le_max_right _ _)
  have hK_le : gelationKernel b lam mu eps q.1 q.2 ≤ max C eps :=
    max_le_max_right eps (hC q.1 hq_ioo.1 q.2 hq_ioo.2)
  change ‖gelationKernel b lam mu eps q.1 q.2‖ ≤ max C eps
  rw [Real.norm_of_nonneg hK_nn]
  exact hK_le

theorem rpowWeight_nonneg (α : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rpowWeight α x :=
  Real.rpow_nonneg hx α

theorem rpowWeight_continuousOn {α : ℝ} (hα : 0 ≤ α) :
    ContinuousOn (rpowWeight α) (Ici (0 : ℝ)) :=
  (Real.continuous_rpow_const hα).continuousOn

theorem rpowWeight_monotoneOn {α : ℝ} (hα : 0 ≤ α) :
    MonotoneOn (rpowWeight α) (Ici (0 : ℝ)) :=
  fun _ hx _ _ hxy ↦ Real.rpow_le_rpow hx hxy hα

/-- **Example 6.4 (`\label{ex1}`, strict concavity for $0 < \alpha < 1$)**:
$b(x) = x^\alpha$ is strictly concave on $[0, \infty)$. -/
theorem rpowWeight_strictConcaveOn {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    StrictConcaveOn ℝ (Ici (0 : ℝ)) (rpowWeight α) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Ici (0 : ℝ))
    (rpowWeight_continuousOn hα₀.le) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx_pos : 0 < x := mem_Ioi.mp hx
  have hd2 : HasDerivAt (fun y : ℝ ↦ α * y ^ (α - 1))
      (α * ((α - 1) * x ^ (α - 1 - 1))) x :=
    (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')).const_mul α
  have h_eq : ∀ᶠ y in nhds x, deriv (rpowWeight α) y = α * y ^ (α - 1) := by
    filter_upwards [eventually_ne_nhds hx_pos.ne'] with y hy
    exact (Real.hasDerivAt_rpow_const (Or.inl hy)).deriv
  have hd2' : HasDerivAt (deriv (rpowWeight α)) (α * ((α - 1) * x ^ (α - 1 - 1))) x :=
    hd2.congr_of_eventuallyEq h_eq
  change deriv (deriv (rpowWeight α)) x < 0
  rw [hd2'.deriv]
  have hp : 0 < x ^ (α - 1 - 1) := Real.rpow_pos_of_pos hx_pos _
  exact mul_neg_of_pos_of_neg hα₀ (mul_neg_of_neg_of_pos (sub_neg.mpr hα₁) hp)

/-- **Example 6.4 (`\label{ex1}`, strict subadditivity for $0 \le \alpha < 1$)**:
$b(x) = x^\alpha$ is strictly subadditive on $(0, \infty)$ for all $0 \le \alpha < 1$. -/
theorem rpowWeight_strictSubadditiveOn {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    StrictSubadditiveOn (rpowWeight α) (Ioi (0 : ℝ)) := by
  rcases eq_or_lt_of_le hα₀ with rfl | hα_pos
  · intro x _ y _
    simp only [rpowWeight_def, Real.rpow_zero]
    norm_num
  · exact strictConcaveOn_strictSubadditiveOn (rpowWeight_strictConcaveOn hα_pos hα₁)
      (rpowWeight_nonneg α le_rfl)

/-- Local integrability of `gelationKernel (rpowWeight α) lam mu eps` on $[0, \infty)^2$. -/
theorem gelationKernel_rpowWeight_locallyIntegrableOn {α lam mu eps : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hlam : 0 < lam) (hmu : 0 ≤ mu) (heps : 0 < eps) :
    LocallyIntegrableOn (Function.uncurry (gelationKernel (rpowWeight α) lam mu eps))
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) := by
  refine gelationKernel_locallyIntegrableOn_of_bdd (rpowWeight_continuousOn hα₀)
    (rpowWeight_strictSubadditiveOn hα₀ hα₁) heps fun R hR ↦ ?_
  rcases eq_or_lt_of_le hα₀ with rfl | hα_pos
  · refine ⟨lam * R ^ 2, fun x hx y hy ↦ ?_⟩
    have hden : rpowWeight 0 x + rpowWeight 0 y - rpowWeight 0 (x + y) = 1 := by
      simp only [rpowWeight_def, Real.rpow_zero]
      norm_num
    rw [hden, div_one]
    have hmu_nn : 0 ≤ mu * (x + y + 1) := by nlinarith [hx.1, hy.1]
    have hxy_sq : x * y ≤ R ^ 2 := by nlinarith [hx.1, hx.2, hy.1, hy.2]
    nlinarith
  · have hsym_bound : ∀ a b : ℝ, 0 < a → a < R → 0 < b → b < R → a ≤ b →
        (lam * a * b - mu * (a + b + 1)) /
          (rpowWeight α a + rpowWeight α b - rpowWeight α (a + b)) ≤
        (lam / (1 - α)) * (R ^ (1 - α) * R) := by
      intro a b ha haR hb hbR hab
      have hf_cont : ContinuousOn (fun t : ℝ ↦ t ^ α) (Icc b (a + b)) :=
        (Real.continuous_rpow_const hα_pos.le).continuousOn
      have hf_deriv : ∀ t ∈ Ioo b (a + b), HasDerivAt (fun s : ℝ ↦ s ^ α) (α * t ^ (α - 1)) t :=
        fun t ht ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans hb ht.1).ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ α)
        (fun t : ℝ ↦ α * t ^ (α - 1)) (by linarith : b < a + b) hf_cont hf_deriv
      have hdiff_eq : (a + b) ^ α - b ^ α = α * c ^ (α - 1) * a := by
        have hsub : (a + b) - b = a := by ring
        rw [hsub] at hslope
        exact (div_eq_iff ha.ne').mp hslope.symm
      have hc_le : c ^ (α - 1) ≤ a ^ (α - 1) :=
        Real.rpow_le_rpow_of_nonpos ha (by linarith [hc.1]) (by linarith)
      have ha_pow : a ^ (α - 1) * a = a ^ α := by
        simpa using (Real.rpow_add ha (α - 1) 1).symm
      have hinc_le : (a + b) ^ α - b ^ α ≤ α * a ^ α := by
        rw [hdiff_eq]
        calc α * c ^ (α - 1) * a ≤ α * a ^ (α - 1) * a :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le hα_pos.le) ha.le
          _ = α * a ^ α := by rw [mul_assoc, ha_pow]
      have ha_pow_pos : 0 < a ^ α := Real.rpow_pos_of_pos ha α
      have hden_ge : (1 - α) * a ^ α ≤ rpowWeight α a + rpowWeight α b - rpowWeight α (a + b) := by
        rw [rpowWeight_def, rpowWeight_def, rpowWeight_def]
        linarith
      have hden_pos : 0 < (1 - α) * a ^ α := mul_pos (by linarith) ha_pow_pos
      have hnum_le : lam * a * b - mu * (a + b + 1) ≤ lam * a * b := by nlinarith [ha, hb]
      calc (lam * a * b - mu * (a + b + 1)) /
            (rpowWeight α a + rpowWeight α b - rpowWeight α (a + b))
          ≤ (lam * a * b) / (rpowWeight α a + rpowWeight α b - rpowWeight α (a + b)) :=
            div_le_div_of_nonneg_right hnum_le (le_trans hden_pos.le hden_ge)
        _ ≤ (lam * a * b) / ((1 - α) * a ^ α) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
        _ = (lam / (1 - α)) * (a ^ (1 - α) * b) := by
            have ha_split : a = a ^ (1 - α) * a ^ α := by
              rw [← Real.rpow_add ha, sub_add_cancel, Real.rpow_one]
            have hnum_rw : lam * a * b = lam * (a ^ (1 - α) * a ^ α) * b := by
              nth_rw 1 [ha_split]
            rw [hnum_rw]
            field_simp [ha_pow_pos.ne', (show 1 - α ≠ 0 by linarith)]
        _ ≤ (lam / (1 - α)) * (R ^ (1 - α) * R) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (Real.rpow_le_rpow ha.le haR.le (by linarith)) hbR.le hb.le
                (Real.rpow_nonneg hR.le _)) (by positivity)
    refine ⟨(lam / (1 - α)) * (R ^ (1 - α) * R), fun x hx y hy ↦ ?_⟩
    rcases le_total x y with hxy | hyx
    · exact hsym_bound x y hx.1 hx.2 hy.1 hy.2 hxy
    · have h1 := hsym_bound y x hy.1 hy.2 hx.1 hx.2 hyx
      have hnum : lam * x * y - mu * (x + y + 1) = lam * y * x - mu * (y + x + 1) := by ring
      have hden : rpowWeight α x + rpowWeight α y - rpowWeight α (x + y) =
          rpowWeight α y + rpowWeight α x - rpowWeight α (y + x) := by
        rw [add_comm (rpowWeight α x) (rpowWeight α y), add_comm x y]
      rw [hnum, hden]; exact h1

/-- **Example 6.4 (`\label{ex1}`, coagulation kernel admissibility)**:
For $b(x) = x^\alpha$ with $0 \le \alpha < 1$, $\lambda > 0$, $\mu \ge 0$, and $\varepsilon > 0$,
`gelationKernel (rpowWeight α) lam mu eps` is a valid coagulation kernel satisfying `\eqref{Kcond}`.
-/
theorem gelationKernel_rpowWeight_isCoagulationKernel {α lam mu eps : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hlam : 0 < lam) (hmu : 0 ≤ mu) (heps : 0 < eps) :
    IsCoagulationKernel (gelationKernel (rpowWeight α) lam mu eps) where
  locallyIntegrable := gelationKernel_rpowWeight_locallyIntegrableOn hα₀ hα₁ hlam hmu heps
  symm x _ y _ := by
    simp only [gelationKernel_def]
    congr 1
    have h1 : lam * x * y - mu * (x + y + 1) = lam * y * x - mu * (y + x + 1) := by ring
    have h2 : rpowWeight α x + rpowWeight α y - rpowWeight α (x + y) =
        rpowWeight α y + rpowWeight α x - rpowWeight α (y + x) := by
      rw [add_comm (rpowWeight α x) (rpowWeight α y), add_comm x y]
    rw [h1, h2]
  nonneg x _ y _ := le_trans heps.le (le_max_right _ _)

/-- **Example 6.4 (`\label{ex1}`, ray asymptotic)**:
For $b(x) = x^\alpha$ ($0 \le \alpha < 1$) and $k > 0$, along the ray $y = k x$ as $x \to \infty$,
$$K(x, k x) = \frac{\lambda k}{1 + k^\alpha - (1 + k)^\alpha} x^{2 - \alpha}
  - \frac{\mu (k + 1)}{1 + k^\alpha - (1 + k)^\alpha} x^{1 - \alpha} + o(x^{1 - \alpha}).$$ -/
theorem gelationKernel_rpowWeight_ray_asymptotic {α lam mu eps k : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hlam : 0 < lam) (hk : 0 < k) :
    Tendsto
      (fun x ↦
        (gelationKernel (rpowWeight α) lam mu eps x (k * x) -
          (lam * k / (1 + k ^ α - (1 + k) ^ α)) * x ^ (2 - α)) / x ^ (1 - α))
      atTop
      (nhds (-mu * (k + 1) / (1 + k ^ α - (1 + k) ^ α))) := by
  let c : ℝ := 1 + k ^ α - (1 + k) ^ α
  have hc_pos : 0 < c := by
    have hsub := rpowWeight_strictSubadditiveOn hα₀ hα₁ 1 zero_lt_one k hk
    rw [rpowWeight_def, rpowWeight_def, rpowWeight_def, Real.one_rpow] at hsub
    dsimp only [c]
    linarith
  have h_denom_eq : ∀ x > 0,
      rpowWeight α x + rpowWeight α (k * x) - rpowWeight α (x + k * x) = c * x ^ α := by
    intro x hx
    rw [rpowWeight_def, rpowWeight_def, rpowWeight_def]
    dsimp only [c]
    have h1 : (k * x) ^ α = k ^ α * x ^ α := Real.mul_rpow hk.le hx.le
    have h2 : (x + k * x) ^ α = (1 + k) ^ α * x ^ α := by
      have : x + k * x = (1 + k) * x := by ring
      rw [this, Real.mul_rpow (by linarith) hx.le]
    rw [h1, h2]
    ring
  have h_quot_tendsto : Tendsto
      (fun x ↦ (lam * x * (k * x) - mu * (x + k * x + 1)) /
        (rpowWeight α x + rpowWeight α (k * x) - rpowWeight α (x + k * x)))
      atTop atTop := by
    have h_rew : ∀ᶠ x : ℝ in atTop,
        (lam * x * (k * x) - mu * (x + k * x + 1)) /
          (rpowWeight α x + rpowWeight α (k * x) - rpowWeight α (x + k * x)) =
        x ^ (2 - α) * ((lam * k / c) - (mu * (k + 1) / c) * x ^ (-1 : ℝ) -
          (mu / c) * x ^ (-2 : ℝ)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [h_denom_eq x hx]
      have hx_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx α
      have hx_2a : x ^ (2 - α) = x ^ (2 : ℕ) * (x ^ α)⁻¹ := by
        have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
        rw [Real.rpow_sub hx, h2, Real.rpow_natCast, div_eq_mul_inv]
      have hx_m1 : x ^ (-1 : ℝ) = x⁻¹ := Real.rpow_neg_one x
      have hx_m2 : x ^ (-2 : ℝ) = (x ^ (2 : ℕ))⁻¹ := by
        have h2 : (-2 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
        rw [h2, Real.rpow_neg hx.le, Real.rpow_natCast]
      rw [hx_2a, hx_m1, hx_m2]
      field_simp [hx.ne', hx_pos.ne', hc_pos.ne']
      ring
    have h_fac1 : Tendsto (fun x : ℝ ↦ x ^ (2 - α)) atTop atTop :=
      tendsto_rpow_atTop (by linarith)
    have h_fac2 : Tendsto
        (fun x : ℝ ↦ (lam * k / c) - (mu * (k + 1) / c) * x ^ (-1 : ℝ) -
          (mu / c) * x ^ (-2 : ℝ))
        atTop (nhds (lam * k / c)) := by
      have hm1 : Tendsto (fun x : ℝ ↦ x ^ (-1 : ℝ)) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop zero_lt_one
      have hm2 : Tendsto (fun x : ℝ ↦ x ^ (-2 : ℝ)) atTop (nhds 0) :=
        tendsto_rpow_neg_atTop zero_lt_two
      have hlim := ((tendsto_const_nhds (x := lam * k / c)).sub
        (hm1.const_mul (mu * (k + 1) / c))).sub (hm2.const_mul (mu / c))
      simpa using hlim
    refine Tendsto.congr' (EventuallyEq.symm h_rew) ?_
    exact Tendsto.atTop_mul_pos (by positivity : 0 < lam * k / c) h_fac1 h_fac2
  have h_ev_eq : ∀ᶠ x : ℝ in atTop,
      (gelationKernel (rpowWeight α) lam mu eps x (k * x) -
        (lam * k / c) * x ^ (2 - α)) / x ^ (1 - α) =
      (-mu * (k + 1) / c) - (mu / c) * x⁻¹ := by
    have h_ge_eps := (tendsto_atTop.mp h_quot_tendsto) eps
    filter_upwards [eventually_gt_atTop (0 : ℝ), h_ge_eps] with x hx hq
    rw [gelationKernel_def, max_eq_left hq, h_denom_eq x hx]
    have hx_a_pos : 0 < x ^ α := Real.rpow_pos_of_pos hx α
    have hx_2a : x ^ (2 - α) = x ^ (2 : ℕ) * (x ^ α)⁻¹ := by
      have h2 : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
      rw [Real.rpow_sub hx, h2, Real.rpow_natCast, div_eq_mul_inv]
    have hx_1a : x ^ (1 - α) = x * (x ^ α)⁻¹ := by
      rw [Real.rpow_sub hx, Real.rpow_one, div_eq_mul_inv]
    rw [hx_2a, hx_1a]
    field_simp [hx.ne', hx_a_pos.ne', hc_pos.ne']
    ring
  refine Tendsto.congr' (EventuallyEq.symm h_ev_eq) ?_
  have h_inv : Tendsto (fun x : ℝ ↦ x⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
  simpa using tendsto_const_nhds.sub (h_inv.const_mul (mu / c))

/-- **Example 6.4 (`\label{ex1}`, $O(x^{1-\alpha})$ ray remainder)**:
For $b(x) = x^\alpha$ ($0 \le \alpha < 1$) and $k > 0$, along the ray $y = k x$ as $x \to \infty$,
$$K(x, k x) - \frac{\lambda k}{1 + k^\alpha - (1 + k)^\alpha} x^{2 - \alpha} =
  O(x^{1 - \alpha}).$$ -/
theorem gelationKernel_rpowWeight_ray_isBigO {α lam mu eps k : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hlam : 0 < lam) (hk : 0 < k) :
    (fun x ↦ gelationKernel (rpowWeight α) lam mu eps x (k * x) -
      (lam * k / (1 + k ^ α - (1 + k) ^ α)) * x ^ (2 - α)) =O[atTop]
    (fun x ↦ x ^ (1 - α)) := by
  have hasymp :=
    (gelationKernel_rpowWeight_ray_asymptotic (mu := mu) (eps := eps) hα₀ hα₁ hlam hk).isBigO_one ℝ
  have hq := hasymp.mul (isBigO_refl (fun x : ℝ ↦ x ^ (1 - α)) atTop)
  simp only [one_mul] at hq
  refine hq.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx (1 - α)).ne'

theorem logWeight_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ logWeight x :=
  div_nonneg hx (Real.log_nonneg (by linarith))

theorem logWeight_continuousOn : ContinuousOn logWeight (Ici (0 : ℝ)) := by
  refine continuousOn_id.div ?_ fun x hx ↦ ?_
  · refine Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn ?_
    intro x hx
    simp only [mem_Ici] at hx
    simp only [mem_compl_iff, mem_singleton_iff]
    linarith
  · have hpos : 0 < Real.log (x + 2) := Real.log_pos (by linarith [show 0 ≤ x from hx])
    exact hpos.ne'

private theorem logWeight_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt logWeight
      (((x + 2) * Real.log (x + 2) - x) / ((x + 2) * (Real.log (x + 2)) ^ 2)) x := by
  have hlog_pos : 0 < Real.log (x + 2) := Real.log_pos (by linarith)
  have hd_shift : HasDerivAt (fun y ↦ y + 2) 1 x := by
    simpa using (hasDerivAt_id x).add_const (2 : ℝ)
  have hd_log : HasDerivAt (fun y ↦ Real.log (y + 2)) ((x + 2)⁻¹ * 1) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_log (by linarith : x + 2 ≠ 0)).comp x hd_shift
  have hlog_fn : logWeight = fun y ↦ y / Real.log (y + 2) := by
    ext y
    exact logWeight_def y
  have hd_b : HasDerivAt logWeight
      ((1 * Real.log (x + 2) - x * ((x + 2)⁻¹ * 1)) / (Real.log (x + 2)) ^ 2) x := by
    rw [hlog_fn]
    convert (hasDerivAt_id x).div hd_log hlog_pos.ne' using 1
    · rfl
    · rfl
  have hrew : (1 * Real.log (x + 2) - x * ((x + 2)⁻¹ * 1)) / (Real.log (x + 2)) ^ 2 =
      ((x + 2) * Real.log (x + 2) - x) / ((x + 2) * (Real.log (x + 2)) ^ 2) := by
    field_simp [hlog_pos.ne', (show x + 2 ≠ 0 by linarith)]
  rwa [hrew] at hd_b

/-- **Example 6.5 (`\label{ex2}`, strict monotonicity)**:
$b(x) = \frac{x}{\log(x + 2)}$ is strictly increasing on $[0, \infty)$ since
$b'(x) = \frac{(x + 2)\log(x + 2) - x}{(x + 2)(\log(x + 2))^2} > 0$. -/
theorem logWeight_strictMonoOn : StrictMonoOn logWeight (Ici (0 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) logWeight_continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx_pos : 0 < x := mem_Ioi.mp hx
  have hlog_pos : 0 < Real.log (x + 2) := Real.log_pos (by linarith)
  rw [(logWeight_hasDerivAt hx_pos).deriv]
  have hnum : 0 < (x + 2) * Real.log (x + 2) - x := by
    have hexp_eq : Real.exp (Real.log (x + 2)) = x + 2 := Real.exp_log (by linarith)
    have h_ineq := Real.add_one_le_exp (-Real.log (x + 2))
    rw [Real.exp_neg, hexp_eq] at h_ineq
    have hmul := mul_le_mul_of_nonneg_left h_ineq (by linarith : 0 ≤ x + 2)
    rw [mul_inv_cancel₀ (by linarith : x + 2 ≠ 0)] at hmul
    linarith
  exact div_pos hnum (mul_pos (by linarith) (sq_pos_of_pos hlog_pos))

/-- **Example 6.5 (`\label{ex2}`, strict concavity)**:
$b(x) = \frac{x}{\log(x + 2)}$ is strictly concave on $[0, \infty)$ since
$b''(x) = -\frac{(x + 4)\log(x + 2) - 2 x}{(x + 2)^2 (\log(x + 2))^3} < 0$. -/
theorem logWeight_strictConcaveOn : StrictConcaveOn ℝ (Ici (0 : ℝ)) logWeight := by
  have hlog_lower : ∀ y ≥ 0, (y + 1) / (y + 2) ≤ Real.log (y + 2) := by
    intro y hy
    have hexp_eq : Real.exp (Real.log (y + 2)) = y + 2 := Real.exp_log (by linarith)
    have h_ineq := Real.add_one_le_exp (-Real.log (y + 2))
    rw [Real.exp_neg, hexp_eq] at h_ineq
    have hrew : (y + 1) / (y + 2) = 1 - (y + 2)⁻¹ := by
      field_simp [(show y + 2 ≠ 0 by linarith)]; ring
    linarith
  have h_aux_pos : ∀ x > 0, 0 < (x + 4) * Real.log (x + 2) - 2 * x := by
    let h : ℝ → ℝ := fun y ↦ (y + 4) * Real.log (y + 2) - 2 * y
    have hh_cont : ContinuousOn h (Ici (0 : ℝ)) := by
      refine ((continuous_id.add continuous_const).continuousOn.mul ?_).sub
        (continuous_const.mul continuous_id).continuousOn
      refine Real.continuousOn_log.comp (continuous_id.add continuous_const).continuousOn ?_
      intro y hy
      simp only [mem_Ici] at hy
      simp only [mem_compl_iff, mem_singleton_iff]
      linarith
    have hh_mono : StrictMonoOn h (Ici (0 : ℝ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici (0 : ℝ)) hh_cont fun y hy ↦ ?_
      rw [interior_Ici] at hy
      have hy_pos : 0 < y := mem_Ioi.mp hy
      have hd_shift : HasDerivAt (fun z ↦ z + 2) 1 y := by
        simpa using (hasDerivAt_id y).add_const (2 : ℝ)
      have hd_log : HasDerivAt (fun z ↦ Real.log (z + 2)) ((y + 2)⁻¹ * 1) y := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_log (by linarith : y + 2 ≠ 0)).comp y hd_shift
      have hd_2 : HasDerivAt (fun z : ℝ ↦ (2 : ℝ) * z) 2 y := by
        simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
      have hd_h : HasDerivAt h (1 * Real.log (y + 2) + (y + 4) * ((y + 2)⁻¹ * 1) - 2) y :=
        (((hasDerivAt_id y).add_const 4).mul hd_log).sub hd_2
      rw [hd_h.deriv]
      have h1 := hlog_lower y hy_pos.le
      have h2 : (y + 1) / (y + 2) + (y + 4) * ((y + 2)⁻¹ * 1) - 2 = (y + 2)⁻¹ := by
        field_simp [(show y + 2 ≠ 0 by linarith)]; ring
      have h3 : (0 : ℝ) < (y + 2)⁻¹ := inv_pos.mpr (by linarith)
      linarith
    intro x hx
    have hgt := hh_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hx.le hx
    dsimp only [h] at hgt
    have h0 : 0 < (0 + 4) * Real.log (0 + 2) - 2 * 0 := by
      simp only [zero_add, mul_zero, sub_zero]
      exact mul_pos (by norm_num) (Real.log_pos one_lt_two)
    linarith
  refine strictConcaveOn_of_deriv2_neg (convex_Ici (0 : ℝ)) logWeight_continuousOn fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx_pos : 0 < x := mem_Ioi.mp hx
  have hlog_pos : 0 < Real.log (x + 2) := Real.log_pos (by linarith)
  have hd_shift : HasDerivAt (fun y ↦ y + 2) 1 x := by
    simpa using (hasDerivAt_id x).add_const (2 : ℝ)
  have hd_log : HasDerivAt (fun y ↦ Real.log (y + 2)) ((x + 2)⁻¹ * 1) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_log (by linarith : x + 2 ≠ 0)).comp x hd_shift
  have hd_num : HasDerivAt (fun y ↦ (y + 2) * Real.log (y + 2) - y)
      (1 * Real.log (x + 2) + (x + 2) * ((x + 2)⁻¹ * 1) - 1) x :=
    (((hasDerivAt_id x).add_const 2).mul hd_log).sub (hasDerivAt_id x)
  have hd_den : HasDerivAt (fun y ↦ (y + 2) * (Real.log (y + 2)) ^ 2)
      (1 * (Real.log (x + 2)) ^ 2 + (x + 2) * (2 * (Real.log (x + 2)) ^ 1 * ((x + 2)⁻¹ * 1))) x :=
    ((hasDerivAt_id x).add_const 2).mul (hd_log.pow 2)
  have hden_ne : (x + 2) * (Real.log (x + 2)) ^ 2 ≠ 0 :=
    (mul_pos (by linarith) (sq_pos_of_pos hlog_pos)).ne'
  let g : ℝ → ℝ := fun y ↦ ((y + 2) * Real.log (y + 2) - y) / ((y + 2) * (Real.log (y + 2)) ^ 2)
  have hd_g := hd_num.div hd_den hden_ne
  have h_eq : ∀ᶠ y in nhds x, deriv logWeight y = g y := by
    filter_upwards [eventually_gt_nhds hx_pos] with y hy
    exact (logWeight_hasDerivAt hy).deriv
  have hd2 : HasDerivAt (deriv logWeight) _ x := hd_g.congr_of_eventuallyEq h_eq
  change deriv (deriv logWeight) x < 0
  rw [hd2.deriv]
  have hrew :
      ((1 * Real.log (x + 2) + (x + 2) * ((x + 2)⁻¹ * 1) - 1) *
          ((x + 2) * (Real.log (x + 2)) ^ 2) -
        ((x + 2) * Real.log (x + 2) - x) *
          (1 * (Real.log (x + 2)) ^ 2 +
            (x + 2) * (2 * (Real.log (x + 2)) ^ 1 * ((x + 2)⁻¹ * 1)))) /
        ((x + 2) * (Real.log (x + 2)) ^ 2) ^ 2 =
      -(((x + 4) * Real.log (x + 2) - 2 * x) /
        ((x + 2) ^ 2 * (Real.log (x + 2)) ^ 3)) := by
    field_simp [hlog_pos.ne', (show x + 2 ≠ 0 by linarith)]; ring
  rw [hrew, neg_lt_zero]
  exact div_pos (h_aux_pos x hx_pos)
    (mul_pos (sq_pos_of_pos (by linarith)) (pow_pos hlog_pos 3))

/-- **Example 6.5 (`\label{ex2}`, strict subadditivity)**:
$b(x) = \frac{x}{\log(x + 2)}$ is strictly subadditive on $(0, \infty)$:
$$b(x) + b(y) - b(x + y) = \frac{x}{\log(x + 2)} + \frac{y}{\log(y + 2)} -
  \frac{x + y}{\log(x + y + 2)} > 0.$$ -/
theorem logWeight_strictSubadditiveOn : StrictSubadditiveOn logWeight (Ioi (0 : ℝ)) := by
  intro x hx y hy
  have hx_pos : 0 < x := mem_Ioi.mp hx
  have hy_pos : 0 < y := mem_Ioi.mp hy
  have hlog_x : 0 < Real.log (x + 2) := Real.log_pos (by linarith)
  have hlog_y : 0 < Real.log (y + 2) := Real.log_pos (by linarith)
  have hlog_x_lt : Real.log (x + 2) < Real.log (x + y + 2) :=
    Real.log_lt_log (by linarith) (by linarith)
  have hlog_y_lt : Real.log (y + 2) < Real.log (x + y + 2) :=
    Real.log_lt_log (by linarith) (by linarith)
  have h1 : x / Real.log (x + y + 2) < x / Real.log (x + 2) :=
    div_lt_div_of_pos_left hx_pos hlog_x hlog_x_lt
  have h2 : y / Real.log (x + y + 2) < y / Real.log (y + 2) :=
    div_lt_div_of_pos_left hy_pos hlog_y hlog_y_lt
  rw [logWeight_def, logWeight_def, logWeight_def]
  have hsum : (x + y) / Real.log (x + y + 2) =
      x / Real.log (x + y + 2) + y / Real.log (x + y + 2) := add_div x y _
  linarith

/-- Local integrability of `gelationKernel logWeight lam mu eps` on $[0, \infty)^2$. -/
theorem gelationKernel_logWeight_locallyIntegrableOn {lam mu eps : ℝ}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (heps : 0 < eps) :
    LocallyIntegrableOn (Function.uncurry (gelationKernel logWeight lam mu eps))
      (Ici (0 : ℝ) ×ˢ Ici (0 : ℝ)) := by
  refine gelationKernel_locallyIntegrableOn_of_bdd logWeight_continuousOn
    logWeight_strictSubadditiveOn heps fun R hR ↦ ?_
  let L_R : ℝ := Real.log (2 * R + 2)
  have hLR_pos : 0 < L_R := Real.log_pos (by linarith)
  refine ⟨lam * (2 * R + 2) * L_R ^ 2, fun x hx y hy ↦ ?_⟩
  have hlog_x : 0 < Real.log (x + 2) := Real.log_pos (by linarith [hx.1])
  have hlog_y : 0 < Real.log (y + 2) := Real.log_pos (by linarith [hy.1])
  have hlog_xy : 0 < Real.log (x + y + 2) := Real.log_pos (by linarith [hx.1, hy.1])
  have hlog_xy_le : Real.log (x + y + 2) ≤ L_R :=
    Real.log_le_log (by linarith [hx.1, hy.1]) (by linarith [hx.2, hy.2])
  have hlog_x_le : Real.log (x + 2) ≤ Real.log (x + y + 2) :=
    Real.log_le_log (by linarith [hx.1]) (by linarith [hy.1])
  have hlog_y_le : Real.log (y + 2) ≤ Real.log (x + y + 2) :=
    Real.log_le_log (by linarith [hy.1]) (by linarith [hx.1])
  have hf_cont : ContinuousOn Real.log (Icc (x + 2) (x + y + 2)) :=
    Real.continuousOn_log.mono fun t ht ↦ ne_of_gt (by linarith [hx.1, ht.1])
  have hf_deriv : ∀ t ∈ Ioo (x + 2) (x + y + 2), HasDerivAt Real.log t⁻¹ t :=
    fun t ht ↦ Real.hasDerivAt_log (by linarith [hx.1, ht.1])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.log (fun t : ℝ ↦ t⁻¹)
    (by linarith [hy.1] : x + 2 < x + y + 2) hf_cont hf_deriv
  have hc_pos : 0 < c := by linarith [hx.1, hc.1]
  have hc_lt : c < 2 * R + 2 := by linarith [hc.2, hx.2, hy.2]
  have hdiff_log : Real.log (x + y + 2) - Real.log (x + 2) = y * c⁻¹ := by
    have hsub : (x + y + 2) - (x + 2) = y := by ring
    rw [hsub] at hslope
    have h1 := (div_eq_iff hy.1.ne').mp hslope.symm
    linarith [mul_comm y c⁻¹]
  have hdiff_ge : y / (2 * R + 2) ≤ Real.log (x + y + 2) - Real.log (x + 2) := by
    rw [hdiff_log, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hc_pos hc_lt.le) hy.1.le
  have hprod_le : Real.log (x + 2) * Real.log (x + y + 2) ≤ L_R ^ 2 := by
    have h1 : Real.log (x + 2) ≤ L_R := hlog_x_le.trans hlog_xy_le
    nlinarith
  have hterm1 : (x * y) / ((2 * R + 2) * L_R ^ 2) ≤
      x * (Real.log (x + y + 2) - Real.log (x + 2)) /
        (Real.log (x + 2) * Real.log (x + y + 2)) := by
    calc (x * y) / ((2 * R + 2) * L_R ^ 2)
        = (x * (y / (2 * R + 2))) / L_R ^ 2 := by
            field_simp [(show 2 * R + 2 ≠ 0 by linarith), hLR_pos.ne']
      _ ≤ (x * (Real.log (x + y + 2) - Real.log (x + 2))) / L_R ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hdiff_ge hx.1.le) (sq_nonneg L_R)
      _ ≤ x * (Real.log (x + y + 2) - Real.log (x + 2)) /
            (Real.log (x + 2) * Real.log (x + y + 2)) :=
            div_le_div_of_nonneg_left
              (mul_nonneg hx.1.le (sub_nonneg.mpr hlog_x_le))
              (mul_pos hlog_x hlog_xy) hprod_le
  have hterm2 : 0 ≤ y * (Real.log (x + y + 2) - Real.log (y + 2)) /
      (Real.log (y + 2) * Real.log (x + y + 2)) :=
    div_nonneg (mul_nonneg hy.1.le (sub_nonneg.mpr hlog_y_le)) (mul_pos hlog_y hlog_xy).le
  have hsplit_b : logWeight x + logWeight y - logWeight (x + y) =
      x * (Real.log (x + y + 2) - Real.log (x + 2)) /
        (Real.log (x + 2) * Real.log (x + y + 2)) +
      y * (Real.log (x + y + 2) - Real.log (y + 2)) /
        (Real.log (y + 2) * Real.log (x + y + 2)) := by
    rw [logWeight_def, logWeight_def, logWeight_def]
    field_simp [hlog_x.ne', hlog_y.ne', hlog_xy.ne']
    ring
  have hden_ge : (x * y) / ((2 * R + 2) * L_R ^ 2) ≤
      logWeight x + logWeight y - logWeight (x + y) := by
    linarith
  have hden_pos : 0 < (x * y) / ((2 * R + 2) * L_R ^ 2) :=
    div_pos (mul_pos hx.1 hy.1) (mul_pos (by linarith) (sq_pos_of_pos hLR_pos))
  have hnum_le : lam * x * y - mu * (x + y + 1) ≤ lam * x * y := by nlinarith [hx.1, hy.1]
  calc (lam * x * y - mu * (x + y + 1)) / (logWeight x + logWeight y - logWeight (x + y))
      ≤ (lam * x * y) / (logWeight x + logWeight y - logWeight (x + y)) :=
        div_le_div_of_nonneg_right hnum_le (le_trans hden_pos.le hden_ge)
    _ ≤ (lam * x * y) / ((x * y) / ((2 * R + 2) * L_R ^ 2)) :=
        div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hlam.le hx.1.le) hy.1.le)
          hden_pos hden_ge
    _ = lam * (2 * R + 2) * L_R ^ 2 := by
        field_simp [hx.1.ne', hy.1.ne', (show 2 * R + 2 ≠ 0 by linarith), hLR_pos.ne']

/-- **Example 6.5 (`\label{ex2}`, coagulation kernel admissibility)**:
For $b(x) = \frac{x}{\log(x + 2)}$, $\lambda > 0$, $\mu \ge 0$, and $\varepsilon > 0$,
`gelationKernel logWeight lam mu eps` is a valid coagulation kernel satisfying `\eqref{Kcond}`.
-/
theorem gelationKernel_logWeight_isCoagulationKernel {lam mu eps : ℝ}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (heps : 0 < eps) :
    IsCoagulationKernel (gelationKernel logWeight lam mu eps) where
  locallyIntegrable := gelationKernel_logWeight_locallyIntegrableOn hlam hmu heps
  symm x _ y _ := by
    simp only [gelationKernel_def]
    congr 1
    have h1 : lam * x * y - mu * (x + y + 1) = lam * y * x - mu * (y + x + 1) := by ring
    have h2 : logWeight x + logWeight y - logWeight (x + y) =
        logWeight y + logWeight x - logWeight (y + x) := by
      rw [add_comm (logWeight x) (logWeight y), add_comm x y]
    rw [h1, h2]
  nonneg x _ y _ := le_trans heps.le (le_max_right _ _)

private theorem logWeight_ray_expansion_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop,
      |logWeight (a * x) - a * x / Real.log x + (a * Real.log a) * x / (Real.log x) ^ 2| ≤
        C * (x / (Real.log x) ^ 3) := by
  let C : ℝ := 2 * a * ((Real.log a) ^ 2 + 4 / a)
  have hC_nn : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC_nn, ?_⟩
  filter_upwards [eventually_gt_atTop (max 1 (Real.exp (2 * |Real.log a| + 2)))] with x hx
  have hx_gt1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
  have hlogx_gt : 2 * |Real.log a| + 2 < Real.log x := by
    rw [← Real.log_exp (2 * |Real.log a| + 2)]
    exact Real.log_lt_log (Real.exp_pos _) (lt_of_le_of_lt (le_max_right _ _) hx)
  have hlogx_pos : 0 < Real.log x := by
    have : 0 ≤ |Real.log a| := abs_nonneg _
    linarith
  have hlogx_le_x : Real.log x ≤ x := by
    linarith [Real.log_le_sub_one_of_pos hx_pos]
  let δ : ℝ := Real.log (1 + 2 / (a * x))
  have hδ_pos : 0 < δ := Real.log_pos (by linarith [show 0 < 2 / (a * x) by positivity])
  have hδ_le : δ ≤ 2 / (a * x) := by
    have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 / (a * x))
    dsimp only [δ]
    linarith
  have hax2 : a * x + 2 = x * a * (1 + 2 / (a * x)) := by
    field_simp [hx_pos.ne', ha.ne']
  have hlog_ax2 : Real.log (a * x + 2) = Real.log x + Real.log a + δ := by
    dsimp only [δ]
    rw [hax2, Real.log_mul (mul_pos hx_pos ha).ne' (by positivity),
      Real.log_mul hx_pos.ne' ha.ne']
  have hden_ge : Real.log x / 2 ≤ Real.log x + Real.log a + δ := by
    have habs := neg_abs_le (Real.log a)
    linarith
  have hden_pos : 0 < Real.log x + Real.log a + δ := by linarith
  have h_alg :
      logWeight (a * x) - a * x / Real.log x + (a * Real.log a) * x / (Real.log x) ^ 2 =
      ((a * x / (Real.log x) ^ 2) *
        ((Real.log a) ^ 2 + (Real.log a - Real.log x) * δ)) /
        (Real.log x + Real.log a + δ) := by
    rw [logWeight_def, hlog_ax2]
    field_simp [hx_pos.ne', hlogx_pos.ne', hden_pos.ne']
    ring
  rw [h_alg, abs_div, abs_mul,
    abs_of_pos (div_pos (mul_pos ha hx_pos) (sq_pos_of_pos hlogx_pos)),
    abs_of_pos hden_pos]
  have hnum_bound :
      |(Real.log a) ^ 2 + (Real.log a - Real.log x) * δ| ≤ (Real.log a) ^ 2 + 4 / a := by
    have hsub_abs : |Real.log a - Real.log x| ≤ 2 * x := by
      calc |Real.log a - Real.log x| ≤ |Real.log a| + |Real.log x| := abs_sub _ _
        _ = |Real.log a| + Real.log x := by rw [abs_of_pos hlogx_pos]
        _ ≤ x + x := by linarith
        _ = 2 * x := by ring
    have hprod_bound : |Real.log a - Real.log x| * δ ≤ 4 / a := by
      calc |Real.log a - Real.log x| * δ ≤ (2 * x) * (2 / (a * x)) :=
            mul_le_mul hsub_abs hδ_le hδ_pos.le (by positivity)
        _ = 4 / a := by
            field_simp [hx_pos.ne', ha.ne']
            ring
    calc |(Real.log a) ^ 2 + (Real.log a - Real.log x) * δ|
        ≤ |(Real.log a) ^ 2| + |(Real.log a - Real.log x) * δ| := abs_add_le _ _
      _ = (Real.log a) ^ 2 + |Real.log a - Real.log x| * δ := by
            rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos hδ_pos]
      _ ≤ (Real.log a) ^ 2 + 4 / a := by linarith
  have hfrac_le :
      ((a * x / (Real.log x) ^ 2) *
        |(Real.log a) ^ 2 + (Real.log a - Real.log x) * δ|) /
        (Real.log x + Real.log a + δ) ≤
      ((a * x / (Real.log x) ^ 2) * ((Real.log a) ^ 2 + 4 / a)) / (Real.log x / 2) := by
    calc ((a * x / (Real.log x) ^ 2) *
          |(Real.log a) ^ 2 + (Real.log a - Real.log x) * δ|) /
          (Real.log x + Real.log a + δ)
        ≤ ((a * x / (Real.log x) ^ 2) * ((Real.log a) ^ 2 + 4 / a)) /
            (Real.log x + Real.log a + δ) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hnum_bound (by positivity)) hden_pos.le
      _ ≤ ((a * x / (Real.log x) ^ 2) * ((Real.log a) ^ 2 + 4 / a)) / (Real.log x / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) hden_ge
  have hrhs_eq :
      ((a * x / (Real.log x) ^ 2) * ((Real.log a) ^ 2 + 4 / a)) / (Real.log x / 2) =
      C * (x / (Real.log x) ^ 3) := by
    dsimp only [C]
    field_simp [hlogx_pos.ne']
  linarith

private theorem logWeight_ray_denom_bound {k : ℝ} (hk : 0 < k) :
    let H : ℝ := (k + 1) * Real.log (k + 1) - k * Real.log k
    0 < H ∧ ∃ CD : ℝ, 0 ≤ CD ∧ ∀ᶠ x : ℝ in atTop,
      |logWeight x + logWeight (k * x) - logWeight (x + k * x) -
        H * x / (Real.log x) ^ 2| ≤ CD * (x / (Real.log x) ^ 3) ∧
      (H / 2) * (x / (Real.log x) ^ 2) ≤
        logWeight x + logWeight (k * x) - logWeight (x + k * x) ∧
      logWeight x + logWeight (k * x) - logWeight (x + k * x) ≤
        (3 * H / 2) * (x / (Real.log x) ^ 2) := by
  intro H
  have hH_pos : 0 < H := by
    dsimp only [H]
    have hlog_lt : Real.log k < Real.log (k + 1) := Real.log_lt_log hk (by linarith)
    have hlog_k1 : 0 < Real.log (k + 1) := Real.log_pos (by linarith)
    nlinarith
  obtain ⟨C₁, hC₁_nn, hb1⟩ := logWeight_ray_expansion_bound zero_lt_one
  obtain ⟨Ck, hCk_nn, hbk⟩ := logWeight_ray_expansion_bound hk
  obtain ⟨Ck1, hCk1_nn, hbk1⟩ := logWeight_ray_expansion_bound (by linarith : 0 < k + 1)
  let CD : ℝ := C₁ + Ck + Ck1
  have hCD_nn : 0 ≤ CD := by dsimp only [CD]; positivity
  refine ⟨hH_pos, CD, hCD_nn, ?_⟩
  filter_upwards [eventually_gt_atTop (max 1 (Real.exp (2 * CD / H))),
    hb1, hbk, hbk1] with x hx h1 h2 h3
  have hx_gt1 : 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  simp only [one_mul, Real.log_one, mul_zero, zero_mul, zero_div, add_zero] at h1
  have hk1x : (k + 1) * x = x + k * x := by ring
  rw [hk1x] at h3
  have hsplit :
      logWeight x + logWeight (k * x) - logWeight (x + k * x) -
        H * x / (Real.log x) ^ 2 =
      (logWeight x - x / Real.log x) +
        (logWeight (k * x) - k * x / Real.log x +
          (k * Real.log k) * x / (Real.log x) ^ 2) -
        (logWeight (x + k * x) - (x + k * x) / Real.log x +
          ((k + 1) * Real.log (k + 1)) * x / (Real.log x) ^ 2) := by
    dsimp only [H]
    ring
  have herr :
      |logWeight x + logWeight (k * x) - logWeight (x + k * x) -
        H * x / (Real.log x) ^ 2| ≤ CD * (x / (Real.log x) ^ 3) := by
    rw [hsplit]
    have htri1 := abs_sub
      ((logWeight x - x / Real.log x) +
        (logWeight (k * x) - k * x / Real.log x +
          (k * Real.log k) * x / (Real.log x) ^ 2))
      (logWeight (x + k * x) - (x + k * x) / Real.log x +
        ((k + 1) * Real.log (k + 1)) * x / (Real.log x) ^ 2)
    have htri2 := abs_add_le
      (logWeight x - x / Real.log x)
      (logWeight (k * x) - k * x / Real.log x +
        (k * Real.log k) * x / (Real.log x) ^ 2)
    have hsum :
        C₁ * (x / (Real.log x) ^ 3) + Ck * (x / (Real.log x) ^ 3) +
          Ck1 * (x / (Real.log x) ^ 3) = CD * (x / (Real.log x) ^ 3) := by
      dsimp only [CD]
      ring
    linarith
  have hlogx_gt_cd : 2 * CD / H < Real.log x := by
    rw [← Real.log_exp (2 * CD / H)]
    exact Real.log_lt_log (Real.exp_pos _) (lt_of_le_of_lt (le_max_right _ _) hx)
  have hCD_div : CD / Real.log x ≤ H / 2 := by
    have hmul : 2 * CD < Real.log x * H := (div_lt_iff₀ hH_pos).mp hlogx_gt_cd
    exact (div_le_iff₀ hlogx_pos).mpr (by linarith)
  have htail_le : CD * (x / (Real.log x) ^ 3) ≤ (H / 2) * (x / (Real.log x) ^ 2) := by
    have hrew : CD * (x / (Real.log x) ^ 3) = (CD / Real.log x) * (x / (Real.log x) ^ 2) := by
      field_simp [hlogx_pos.ne']
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hCD_div (by positivity)
  have hbnds := abs_sub_le_iff.mp herr
  have h_half : H * x / (Real.log x) ^ 2 - (H / 2) * (x / (Real.log x) ^ 2) =
      (H / 2) * (x / (Real.log x) ^ 2) := by ring
  have h_three_half : H * x / (Real.log x) ^ 2 + (H / 2) * (x / (Real.log x) ^ 2) =
      (3 * H / 2) * (x / (Real.log x) ^ 2) := by ring
  exact ⟨herr, by linarith [hbnds.2, htail_le, h_half], by linarith [hbnds.1, htail_le,
    h_three_half]⟩

private theorem gelationKernel_logWeight_ray_eventually_eq {lam mu eps k : ℝ}
    (hlam : 0 < lam) (hk : 0 < k) :
    ∀ᶠ x : ℝ in atTop,
      gelationKernel logWeight lam mu eps x (k * x) =
      (lam * x * (k * x) - mu * (x + k * x + 1)) /
        (logWeight x + logWeight (k * x) - logWeight (x + k * x)) := by
  obtain ⟨hH_pos, CD, _, hD_info⟩ := logWeight_ray_denom_bound hk
  let H : ℝ := (k + 1) * Real.log (k + 1) - k * Real.log k
  let M : ℝ := max (Real.exp 1)
    (max ((2 * |mu| * (k + 2) + 1) / (lam * k))
      ((|eps| + 1) * (3 * H) / (lam * k)))
  filter_upwards [eventually_gt_atTop M, hD_info] with x hx ⟨_, hD_ge, hD_le⟩
  have hx_gt_e : Real.exp 1 < x := lt_of_le_of_lt (le_max_left _ _) hx
  have hx_gt1 : 1 < x := lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hx_gt_e
  have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
  have hlogx_ge1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hx_gt_e.le
  have hlogx_pos : 0 < Real.log x := by linarith
  have hD_pos : 0 < logWeight x + logWeight (k * x) - logWeight (x + k * x) :=
    lt_of_lt_of_le (by positivity) hD_ge
  have hx_gt_mu : (2 * |mu| * (k + 2) + 1) / (lam * k) < x :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hmu_step1 : 2 * |mu| * (k + 2) + 1 < x * (lam * k) :=
    (div_lt_iff₀ (by positivity)).mp hx_gt_mu
  have hmu_step2 : |mu| * (k + 2) ≤ (lam * k / 2) * x := by linarith
  have hmu_step3 : |mu| * ((k + 2) * x) ≤ (lam * k / 2) * x ^ 2 := by
    calc |mu| * ((k + 2) * x) = (|mu| * (k + 2)) * x := by ring
      _ ≤ ((lam * k / 2) * x) * x := mul_le_mul_of_nonneg_right hmu_step2 hx_pos.le
      _ = (lam * k / 2) * x ^ 2 := by ring
  have hmu_bound : mu * (x + k * x + 1) ≤ |mu| * ((k + 2) * x) := by
    calc mu * (x + k * x + 1) ≤ |mu * (x + k * x + 1)| := le_abs_self _
      _ = |mu| * (x + k * x + 1) := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < x + k * x + 1)]
      _ ≤ |mu| * ((k + 2) * x) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg mu)
  have hnum_ge : (lam * k / 2) * x ^ 2 ≤ lam * x * (k * x) - mu * (x + k * x + 1) := by
    have hquad : lam * x * (k * x) = (lam * k / 2) * x ^ 2 + (lam * k / 2) * x ^ 2 := by ring
    linarith
  have hx_gt_eps : (|eps| + 1) * (3 * H) / (lam * k) < x :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have heps_step1 : (|eps| + 1) * (3 * H) < x * (lam * k) :=
    (div_lt_iff₀ (by positivity)).mp hx_gt_eps
  have hlog_sq_ge1 : 1 ≤ (Real.log x) ^ 2 := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ Real.log x * Real.log x := mul_le_mul hlogx_ge1 hlogx_ge1 zero_le_one hlogx_pos.le
      _ = (Real.log x) ^ 2 := by ring
  have hdiv_le : x / (Real.log x) ^ 2 ≤ x := div_le_self hx_pos.le hlog_sq_ge1
  have heps_le : max eps 0 ≤ |eps| + 1 := by
    exact max_le (by linarith [le_abs_self eps]) (by positivity)
  have heps_prod :
      eps * (logWeight x + logWeight (k * x) - logWeight (x + k * x)) ≤
      (lam * k / 2) * x ^ 2 := by
    calc eps * (logWeight x + logWeight (k * x) - logWeight (x + k * x))
        ≤ max eps 0 * ((3 * H / 2) * (x / (Real.log x) ^ 2)) :=
          mul_le_mul (le_max_left eps 0) hD_le hD_pos.le (le_max_right eps 0)
      _ ≤ (|eps| + 1) * ((3 * H / 2) * x) :=
          mul_le_mul heps_le
            (mul_le_mul_of_nonneg_left hdiv_le (by positivity))
            (by positivity) (by positivity)
      _ = ((|eps| + 1) * (3 * H) / 2) * x := by ring
      _ ≤ ((lam * k * x) / 2) * x :=
          mul_le_mul_of_nonneg_right (by linarith) hx_pos.le
      _ = (lam * k / 2) * x ^ 2 := by ring
  rw [gelationKernel_def, max_eq_left ((le_div_iff₀ hD_pos).mpr (by linarith))]

/-- **Example 6.5 (`\label{ex2}`, $O(x \log x)$ ray remainder)**:
For $b(x) = \frac{x}{\log(x + 2)}$ and $k > 0$, letting $H(k) = (k + 1)\log(k + 1) - k\log k > 0$,
along the ray $y = k x$ as $x \to \infty$,
$$K(x, k x) - \frac{\lambda k}{(k + 1)\log(k + 1) - k\log k} x (\log x)^2 = O(x \log x).$$ -/
theorem gelationKernel_logWeight_ray_isBigO {lam mu eps k : ℝ}
    (hlam : 0 < lam) (hk : 0 < k) :
    (fun x ↦ gelationKernel logWeight lam mu eps x (k * x) -
      (lam * k / ((k + 1) * Real.log (k + 1) - k * Real.log k)) *
        (x * (Real.log x) ^ 2)) =O[atTop]
    (fun x ↦ x * Real.log x) := by
  let H : ℝ := (k + 1) * Real.log (k + 1) - k * Real.log k
  let D : ℝ → ℝ := fun x ↦ logWeight x + logWeight (k * x) - logWeight (x + k * x)
  obtain ⟨hH_pos, CD, hCD_nn, hD_info⟩ := logWeight_ray_denom_bound hk
  have hH_ne : H ≠ 0 := hH_pos.ne'
  have hK_ev := gelationKernel_logWeight_ray_eventually_eq (eps := eps) (mu := mu) hlam hk
  let C : ℝ := 2 * lam * k * CD / H ^ 2 + 2 * |mu| * (k + 2) / H
  rw [isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_gt_atTop (Real.exp 1), hD_info, hK_ev] with
    x hx ⟨hD_bound, hD_ge, _⟩ hK_eq
  have hx_gt1 : 1 < x := lt_trans (Real.one_lt_exp_iff.mpr zero_lt_one) hx
  have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
  have hlogx_ge1 : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hx.le
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogx_le_x : Real.log x ≤ x := by linarith [Real.log_le_sub_one_of_pos hx_pos]
  have hD_pos : 0 < D x := lt_of_lt_of_le (by positivity) hD_ge
  have h_ident :
      (lam * x * (k * x) - mu * (x + k * x + 1)) / D x -
        (lam * k / H) * (x * (Real.log x) ^ 2) =
      (lam * k * x * (Real.log x) ^ 2 * (H * x / (Real.log x) ^ 2 - D x) -
        mu * H * ((k + 1) * x + 1)) / (H * D x) := by
    field_simp [hH_ne, hD_pos.ne', hlogx_pos.ne']
    ring
  change ‖gelationKernel logWeight lam mu eps x (k * x) -
    (lam * k / H) * (x * (Real.log x) ^ 2)‖ ≤ C * ‖x * Real.log x‖
  rw [hK_eq]
  change ‖(lam * x * (k * x) - mu * (x + k * x + 1)) / D x -
    (lam * k / H) * (x * (Real.log x) ^ 2)‖ ≤ C * ‖x * Real.log x‖
  rw [h_ident, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (mul_pos hx_pos hlogx_pos), abs_div,
    abs_of_pos (mul_pos hH_pos hD_pos)]
  have hterm1 :
      |lam * k * x * (Real.log x) ^ 2 * (H * x / (Real.log x) ^ 2 - D x)| ≤
      lam * k * CD * (x ^ 2 / Real.log x) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < lam * k * x * (Real.log x) ^ 2), abs_sub_comm]
    calc lam * k * x * (Real.log x) ^ 2 * |D x - H * x / (Real.log x) ^ 2|
        ≤ lam * k * x * (Real.log x) ^ 2 * (CD * (x / (Real.log x) ^ 3)) :=
          mul_le_mul_of_nonneg_left hD_bound (by positivity)
      _ = lam * k * CD * (x ^ 2 / Real.log x) := by
          field_simp [hlogx_pos.ne']
  have hterm2 : |mu * H * ((k + 1) * x + 1)| ≤ |mu| * H * (k + 2) * x := by
    rw [abs_mul, abs_mul, abs_of_pos hH_pos,
      abs_of_pos (by positivity : 0 < (k + 1) * x + 1)]
    calc |mu| * H * ((k + 1) * x + 1)
        ≤ |mu| * H * ((k + 2) * x) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = |mu| * H * (k + 2) * x := by ring
  have hnum_abs :
      |lam * k * x * (Real.log x) ^ 2 * (H * x / (Real.log x) ^ 2 - D x) -
        mu * H * ((k + 1) * x + 1)| ≤
      lam * k * CD * (x ^ 2 / Real.log x) + |mu| * H * (k + 2) * x := by
    have htri := abs_sub
      (lam * k * x * (Real.log x) ^ 2 * (H * x / (Real.log x) ^ 2 - D x))
      (mu * H * ((k + 1) * x + 1))
    linarith
  have hden_lower : (H ^ 2 / 2) * (x / (Real.log x) ^ 2) ≤ H * D x := by
    have hmul := mul_le_mul_of_nonneg_left hD_ge hH_pos.le
    linarith
  have hlogsq_le : (Real.log x) ^ 2 ≤ x * Real.log x := by
    calc (Real.log x) ^ 2 = Real.log x * Real.log x := by ring
      _ ≤ x * Real.log x := mul_le_mul_of_nonneg_right hlogx_le_x hlogx_pos.le
  calc |lam * k * x * (Real.log x) ^ 2 * (H * x / (Real.log x) ^ 2 - D x) -
        mu * H * ((k + 1) * x + 1)| / (H * D x)
      ≤ (lam * k * CD * (x ^ 2 / Real.log x) + |mu| * H * (k + 2) * x) /
          ((H ^ 2 / 2) * (x / (Real.log x) ^ 2)) :=
        div_le_div₀ (by positivity) hnum_abs (by positivity) hden_lower
    _ = (2 * lam * k * CD / H ^ 2) * (x * Real.log x) +
          (2 * |mu| * (k + 2) / H) * (Real.log x) ^ 2 := by
        field_simp [hH_ne, hx_pos.ne', hlogx_pos.ne']
    _ ≤ (2 * lam * k * CD / H ^ 2) * (x * Real.log x) +
          (2 * |mu| * (k + 2) / H) * (x * Real.log x) := by gcongr
    _ = C * (x * Real.log x) := by dsimp only [C]; ring

/-- **Example 6.5 (`\label{ex2}`, ray asymptotic)**:
For $b(x) = \frac{x}{\log(x + 2)}$ and $k > 0$, letting $H(k) = (k + 1)\log(k + 1) - k\log k > 0$,
along the ray $y = k x$ as $x \to \infty$,
$$\frac{K(x, k x)}{x (\log x)^2} \longrightarrow
  \frac{\lambda k}{(k + 1)\log(k + 1) - k\log k}.$$ -/
theorem gelationKernel_logWeight_ray_asymptotic {lam mu eps k : ℝ}
    (hlam : 0 < lam) (hk : 0 < k) :
    Tendsto
      (fun x ↦ gelationKernel logWeight lam mu eps x (k * x) / (x * (Real.log x) ^ 2))
      atTop
      (nhds (lam * k / ((k + 1) * Real.log (k + 1) - k * Real.log k))) := by
  let H : ℝ := (k + 1) * Real.log (k + 1) - k * Real.log k
  obtain ⟨C, hC_bound⟩ :=
    isBigO_iff.mp (gelationKernel_logWeight_ray_isBigO (mu := mu) (eps := eps) hlam hk)
  have h_inv_log : Tendsto (fun x : ℝ ↦ (Real.log x)⁻¹) atTop (nhds 0) :=
    Real.tendsto_log_atTop.inv_tendsto_atTop
  have h_err_tendsto :
      Tendsto
        (fun x ↦ (gelationKernel logWeight lam mu eps x (k * x) -
          (lam * k / H) * (x * (Real.log x) ^ 2)) / (x * (Real.log x) ^ 2))
        atTop (nhds 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero_norm' ?_ (by simpa using h_inv_log.const_mul (max C 0))
    filter_upwards [eventually_gt_atTop (1 : ℝ), hC_bound] with x hx hxC
    have hx_pos : 0 < x := lt_trans zero_lt_one hx
    have hlogx_pos : 0 < Real.log x := Real.log_pos hx
    have hden_pos : 0 < x * (Real.log x) ^ 2 := mul_pos hx_pos (sq_pos_of_pos hlogx_pos)
    rw [Real.norm_of_nonneg (mul_pos hx_pos hlogx_pos).le] at hxC
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_div, Real.norm_of_nonneg hden_pos.le]
    calc ‖gelationKernel logWeight lam mu eps x (k * x) -
          (lam * k / H) * (x * (Real.log x) ^ 2)‖ / (x * (Real.log x) ^ 2)
        ≤ (C * (x * Real.log x)) / (x * (Real.log x) ^ 2) :=
          div_le_div_of_nonneg_right hxC hden_pos.le
      _ ≤ (max C 0 * (x * Real.log x)) / (x * (Real.log x) ^ 2) := by
          gcongr
          exact le_max_left C 0
      _ = max C 0 * (Real.log x)⁻¹ := by
          field_simp [hx_pos.ne', hlogx_pos.ne']
  have h_add := h_err_tendsto.add_const (lam * k / H)
  rw [zero_add] at h_add
  refine Tendsto.congr' ?_ h_add
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hx_pos : 0 < x := lt_trans zero_lt_one hx
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx
  have hden_ne : (x * (Real.log x) ^ 2) ≠ 0 :=
    (mul_pos hx_pos (sq_pos_of_pos hlogx_pos)).ne'
  field_simp [hden_ne]
  ring

/-- **Example 6.4 (`\label{ex1}`, gelation consequence)**:
Any global weak solution to the SCE with power-law gelation kernel
`gelationKernel (rpowWeight α) lam mu eps` ($0 \le \alpha < 1$), $M_1(0) > 0$, and
$M^{x^\alpha}(0) < \infty$ undergoes finite-time gelation. -/
theorem gelationKernel_rpowWeight_exhibits_gelation {α lam mu eps : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α < 1) (hlam : 0 < lam) (hmu : 0 ≤ mu) (heps : 0 < eps)
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsGlobalWeakSolution (gelationKernel (rpowWeight α) lam mu eps) u₀ u)
    (hu₀_nonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀)
    (hM1_pos : 0 < moment (fun x _ ↦ u₀ x) 1 0)
    (hMb_lt : genMomentENNReal u (rpowWeight α) 0 < ⊤) :
    ∃ T > 0, ∀ t > T, moment u 1 t < moment (fun x _ ↦ u₀ x) 1 0 :=
  gelationKernel_exhibits_gelation (rpowWeight_continuousOn hα₀) (fun _ hx ↦ rpowWeight_nonneg α hx)
    (rpowWeight_monotoneOn hα₀) (rpowWeight_strictSubadditiveOn hα₀ hα₁) hlam hmu heps
    (gelationKernel_rpowWeight_locallyIntegrableOn hα₀ hα₁ hlam hmu heps)
    hu hu₀_nonneg hu₀_inL1 hM1_pos hMb_lt

/-- **Example 6.5 (`\label{ex2}`, gelation consequence)**:
Any global weak solution to the SCE with logarithmic gelation kernel
`gelationKernel logWeight lam mu eps`, $M_1(0) > 0$, and $M^{x / \log(x + 2)}(0) < \infty$
undergoes finite-time gelation. -/
theorem gelationKernel_logWeight_exhibits_gelation {lam mu eps : ℝ}
    (hlam : 0 < lam) (hmu : 0 ≤ mu) (heps : 0 < eps)
    {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsGlobalWeakSolution (gelationKernel logWeight lam mu eps) u₀ u)
    (hu₀_nonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀)
    (hM1_pos : 0 < moment (fun x _ ↦ u₀ x) 1 0)
    (hMb_lt : genMomentENNReal u logWeight 0 < ⊤) :
    ∃ T > 0, ∀ t > T, moment u 1 t < moment (fun x _ ↦ u₀ x) 1 0 :=
  gelationKernel_exhibits_gelation logWeight_continuousOn (fun _ hx ↦ logWeight_nonneg hx)
    logWeight_strictMonoOn.monotoneOn logWeight_strictSubadditiveOn hlam hmu heps
    (gelationKernel_logWeight_locallyIntegrableOn hlam hmu heps)
    hu hu₀_nonneg hu₀_inL1 hM1_pos hMb_lt

end GelationExamples

end Papers.arxiv_2506_08017

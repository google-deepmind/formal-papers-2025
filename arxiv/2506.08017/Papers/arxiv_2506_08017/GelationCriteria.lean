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

public import Papers.arxiv_2506_08017.MomentIdentities

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Criteria for Gelation in the Smoluchowski Coagulation Equation

This module formalizes Theorems 6.1 and 6.2 of Section 6 ("Criteria for gelation") of Kimura and
Miyata (`arXiv:2506.08017v2`), establishing sufficient conditions for finite-time mass loss
(gelation) of weak solutions via the generalized moment method, both for general $\mu \ge 0$ and
with the explicit gelation-time bound when $\mu = 0$.

## Main declarations

* `Papers.«arxiv-2506.08017».gelation_of_A3`,
  `Papers.«arxiv-2506.08017».gelation_of_A3_of_ne_ae_zero`, and
  `Papers.«arxiv-2506.08017».gelation_of_A3_of_sInf`: Theorem 6.1 (`\label{mainth}`), global weak
  solutions undergo gelation under `(A3)` and uniform strict positivity on $[r, \infty)^2$.
* `Papers.«arxiv-2506.08017».gelation_of_A3_mu_zero` and
  `Papers.«arxiv-2506.08017».gelation_of_A3_mu_zero_of_ne_ae_zero`: Theorem 6.2
  (`\label{mainth-2}`), explicit upper bound on the gelation time when $\mu = 0$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_08017

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval

section GelationCriteria

private theorem weakSolution_meas_slice {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsWeakSolution K u₀ T u) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    AEStronglyMeasurable (fun x ↦ u x t) (volume.restrict (Ioi (0 : ℝ))) := by
  have hunion : (⋃ n : ℕ, Ioc (0 : ℝ) ((n : ℝ) + 1)) = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ let ⟨n, hn⟩ := exists_nat_gt x; ⟨n, hx, by linarith⟩⟩
  rw [← hunion]
  exact aestronglyMeasurable_iUnion_iff.mpr fun n ↦
    (hu.u_locInt_t t ht ((n : ℝ) + 1) (by positivity)).aestronglyMeasurable

private theorem truncGenMoment_hasDerivAt_le_A3 {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    (hu₀_nonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    (hb_mono : MonotoneOn b (Ici (0 : ℝ)))
    {lam mu : ℝ} (hA3 : SatisfiesA3 K b lam mu) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ∃ d : ℝ, HasDerivAt (truncGenMoment u b r) d t ∧
        d ≤ -(lam / 2) * truncMoment u 1 r t * moment u 1 t +
          (mu / 2) * moment u 0 t * (2 * moment u 1 0 + moment u 0 0) := by
  obtain ⟨hlam, hmu, hA3_ineq⟩ := hA3
  obtain ⟨hM0_lt, hM1_lt, _, _⟩ :=
    weakSolution_init_moments_finite_and_eq hT hu hu₀_nonneg hu₀_inL1
  have hM0_anti := moment_zero_antitoneOn hT hK hu hM0_lt
  have hM1_anti := moment_one_antitoneOn hT hK hu hM1_lt
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.mpr hT.le
  have hderiv := truncGenMoment_hasDerivAt_eq hT hK hu hb hr
  have hint := weakSolution_coagOp_integrable_at_ae (r := r) hK hu hb
  rw [ae_restrict_iff' measurableSet_Ioo] at hderiv hint ⊢
  filter_upwards [hderiv, hint] with t hd_t hint_t ht_mem
  have ht_icc : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht_mem
  obtain ⟨hnn, hlinfty, _, hgain_tri, hdiag_tri, hloss_int⟩ := hint_t ht_mem
  refine ⟨_, hd_t ht_mem, ?_⟩
  have hu_int0 : IntegrableOn (fun x ↦ u x t) (Ioi (0 : ℝ)) := by
    refine hlinfty.2.mono' (weakSolution_meas_slice hu ht_icc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hnn] with x hx hux
    rw [Real.norm_of_nonneg hux, abs_of_nonneg hux]
    nlinarith [mem_Ioi.mp hx]
  have hu_int1 : IntegrableOn (fun x ↦ x * u x t) (Ioi (0 : ℝ)) := by
    refine hlinfty.2.mono'
      ((continuous_id.aestronglyMeasurable).mul (weakSolution_meas_slice hu ht_icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hnn] with x hx hux
    have hx_pos : 0 < x := mem_Ioi.mp hx
    rw [Real.norm_of_nonneg (mul_nonneg hx_pos.le hux), abs_of_nonneg hux]
    nlinarith
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    at hgain_tri hdiag_tri hloss_int
  have hswap_tri : Integrable
      ({q : ℝ × ℝ | q.1 + q.2 ≤ r}.indicator (fun q ↦ b q.2 * K q.1 q.2 * u q.1 t * u q.2 t))
      ((volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioc 0 r))) := by
    refine hdiag_tri.swap.congr ?_
    rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun ⟨a, c⟩ hac ↦ ?_
    simp only [Function.comp_apply, Prod.swap_prod_mk, indicator_apply, mem_ofPred_eq,
      add_comm a c]
    split_ifs
    · rw [hK.symm a hac.1.1.le c hac.2.1.le]
      ring
    · rfl
  let ψ : ℝ → ℝ → ℝ := fun x y ↦ (-lam * x * y + mu * (x + y + 1)) * u x t * u y t
  have hψ_int_y : ∀ x : ℝ, IntegrableOn (fun y ↦ ψ x y) (Ioi (0 : ℝ)) := by
    intro x
    have heq : (fun y ↦ ψ x y) = fun y ↦
        ((-lam * x + mu) * u x t) * (y * u y t) + (mu * (x + 1) * u x t) * u y t := by
      ext y
      dsimp only [ψ]
      ring
    rw [heq]
    exact (hu_int1.const_mul _).add (hu_int0.const_mul _)
  have h_S_int : ∀ (F : ℝ × ℝ → ℝ),
      Integrable ({q : ℝ × ℝ | q.1 + q.2 ≤ r}.indicator F)
        ((volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioc 0 r))) →
      IntegrableOn (fun x ↦ ∫ y in Ioc 0 (r - x), F (x, y)) (Ioc 0 r) := by
    intro F hF
    refine IntegrableOn.congr_fun (Integrable.integral_prod_left hF) ?_ measurableSet_Ioc
    intro x hx
    dsimp only
    have hsub : Ioc 0 (r - x) ⊆ Ioc 0 r := Ioc_subset_Ioc_right (by linarith [hx.1])
    rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    simp only [indicator_apply, mem_ofPred_eq, mem_Ioc]
    by_cases hxy : x + y ≤ r
    · simp [hxy, hy.1, (show y ≤ r - x by linarith)]
    · simp [hxy, (show ¬(0 < y ∧ y ≤ r - x) by intro h; exact hxy (by linarith [h.2]))]
  have h_tri_slice : ∀ (G : ℝ × ℝ → ℝ) (x : ℝ), 0 < x →
      Integrable (fun y ↦ {q : ℝ × ℝ | q.1 + q.2 ≤ r}.indicator G (x, y))
        (volume.restrict (Ioc 0 r)) →
      IntegrableOn (fun y ↦ G (x, y)) (Ioc 0 (r - x)) := by
    intro G x hx hGx
    have hsub : Ioc 0 (r - x) ⊆ Ioc 0 r := Ioc_subset_Ioc_right (by linarith)
    exact (IntegrableOn.mono_set hGx hsub).congr_fun
      (fun y hy ↦ by simp [(show x + y ≤ r by linarith [hy.2])]) measurableSet_Ioc
  have h_tri_x : IntegrableOn
      (fun x ↦ ∫ y in Ioc 0 (r - x), (b (x + y) - b x - b y) * K x y * u x t * u y t)
      (Ioc 0 r) := by
    refine (((h_S_int _ hgain_tri).sub (h_S_int _ hdiag_tri)).sub (h_S_int _ hswap_tri)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      Integrable.prod_right_ae hgain_tri, Integrable.prod_right_ae hdiag_tri,
      Integrable.prod_right_ae hswap_tri] with x hx h1x h2x h3x
    have hi1 := h_tri_slice _ x hx.1 h1x
    have hi2 := h_tri_slice _ x hx.1 h2x
    have hi3 := h_tri_slice _ x hx.1 h3x
    have ha1 := integral_sub hi1 hi2
    have ha2 := integral_sub (hi1.sub hi2) hi3
    dsimp only [Pi.sub_apply] at ha1 ha2 ⊢
    rw [← ha1, ← ha2]
    refine setIntegral_congr_fun measurableSet_Ioc fun y _ ↦ ?_
    ring
  have h_tail_x : IntegrableOn
      (fun x ↦ b x * u x t * ∫ y in Ioi (r - x), K x y * u y t) (Ioc 0 r) := by
    refine ((Integrable.integral_prod_left hloss_int).sub (h_S_int _ hdiag_tri)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      Integrable.prod_right_ae hloss_int] with x hx hint_y
    simp only [Pi.sub_apply]
    have hunion : Ioi (0 : ℝ) = Ioc 0 (r - x) ∪ Ioi (r - x) :=
      (Ioc_union_Ioi_eq_Ioi (sub_nonneg.mpr hx.2)).symm
    rw [hunion, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (IntegrableOn.mono_set hint_y Ioc_subset_Ioi_self)
      (IntegrableOn.mono_set hint_y (Ioi_subset_Ioi (sub_nonneg.mpr hx.2))),
      add_sub_cancel_left, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    ring
  have h_ψ_outer : IntegrableOn (fun x ↦ ∫ y in Ioi (0 : ℝ), ψ x y) (Ioc 0 r) := by
    have heq : (fun x ↦ ∫ y in Ioi (0 : ℝ), ψ x y) = fun x ↦
        ((-lam * x + mu) * u x t) * moment u 1 t +
          (mu * (x + 1) * u x t) * moment u 0 t := by
      ext x
      have heq_y : (fun y ↦ ψ x y) = fun y ↦
          ((-lam * x + mu) * u x t) * (y ^ 1 * u y t) +
            (mu * (x + 1) * u x t) * (y ^ 0 * u y t) := by
        ext y
        dsimp only [ψ]
        ring
      rw [heq_y,
        integral_add ((hu_int1.congr_fun (fun y _ ↦ by simp) measurableSet_Ioi).const_mul _)
          ((hu_int0.congr_fun (fun y _ ↦ by simp) measurableSet_Ioi).const_mul _),
        integral_const_mul, integral_const_mul, moment_def, genMoment_def,
        moment_def, genMoment_def]
    rw [heq]
    have hu_ioc0 : IntegrableOn (fun x ↦ u x t) (Ioc 0 r) := hu_int0.mono_set Ioc_subset_Ioi_self
    have hu_ioc1 : IntegrableOn (fun x ↦ x * u x t) (Ioc 0 r) :=
      hu_int1.mono_set Ioc_subset_Ioi_self
    have h1 : IntegrableOn (fun x ↦ ((-lam * x + mu) * u x t) * moment u 1 t) (Ioc 0 r) := by
      have hrew : (fun x ↦ ((-lam * x + mu) * u x t) * moment u 1 t) =
          fun x ↦ (-lam * moment u 1 t) * (x * u x t) + (mu * moment u 1 t) * u x t := by
        ext x
        ring
      rw [hrew]
      exact (hu_ioc1.const_mul _).add (hu_ioc0.const_mul _)
    have h2 : IntegrableOn (fun x ↦ (mu * (x + 1) * u x t) * moment u 0 t) (Ioc 0 r) := by
      have hrew : (fun x ↦ (mu * (x + 1) * u x t) * moment u 0 t) =
          fun x ↦ (mu * moment u 0 t) * (x * u x t) + (mu * moment u 0 t) * u x t := by
        ext x
        ring
      rw [hrew]
      exact (hu_ioc1.const_mul _).add (hu_ioc0.const_mul _)
    exact h1.add h2
  have h_outer :
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..r, ∫ y in (0 : ℝ)..(r - x),
          (b (x + y) - b x - b y) * K x y * u x t * u y t) -
        (∫ x in (0 : ℝ)..r, b x * u x t * ∫ y in Ioi (r - x), K x y * u y t) ≤
      (1 / 2 : ℝ) * ∫ x in Ioc 0 r, ∫ y in Ioi (0 : ℝ), ψ x y := by
    have h_inner_ioc : (∫ x in Ioc 0 r, ∫ y in (0 : ℝ)..(r - x),
        (b (x + y) - b x - b y) * K x y * u x t * u y t) =
        ∫ x in Ioc 0 r, ∫ y in Ioc 0 (r - x),
          (b (x + y) - b x - b y) * K x y * u x t * u y t :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx ↦
        intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2)
    rw [intervalIntegral.integral_of_le hr, intervalIntegral.integral_of_le hr,
      h_inner_ioc, ← integral_const_mul, ← integral_sub (h_tri_x.const_mul _) h_tail_x,
      ← integral_const_mul]
    refine integral_mono_ae ((h_tri_x.const_mul _).sub h_tail_x) (h_ψ_outer.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hnn,
      Integrable.prod_right_ae hgain_tri, Integrable.prod_right_ae hdiag_tri,
      Integrable.prod_right_ae hswap_tri, Integrable.prod_right_ae hloss_int]
      with x hx hux h1x h2x h3x hloss_y
    have hx_nn : 0 ≤ x := hx.1.le
    have h_tri_y_int : IntegrableOn
        (fun y ↦ (1 / 2 : ℝ) * ((b (x + y) - b x - b y) * K x y * u x t * u y t))
        (Ioc 0 (r - x)) := by
      refine IntegrableOn.congr_fun
        ((((h_tri_slice _ x hx.1 h1x).sub (h_tri_slice _ x hx.1 h2x)).sub
          (h_tri_slice _ x hx.1 h3x)).const_mul (1 / 2 : ℝ)) ?_ measurableSet_Ioc
      intro y _
      simp only [Pi.sub_apply]
      ring
    have h_tri_le :
        (1 / 2 : ℝ) * (∫ y in (0 : ℝ)..(r - x),
          (b (x + y) - b x - b y) * K x y * u x t * u y t) ≤
        ∫ y in Ioc 0 (r - x), (1 / 2 : ℝ) * ψ x y := by
      rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2), ← integral_const_mul]
      refine integral_mono_ae h_tri_y_int
        (((hψ_int_y x).mono_set Ioc_subset_Ioi_self).const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hnn] with y hy huy
      have hy_nn : 0 ≤ y := hy.1.le
      have hu_nn : 0 ≤ u x t * u y t := mul_nonneg hux huy
      have hA3_xy := hA3_ineq x hx_nn y hy_nn
      dsimp only [ψ]
      nlinarith
    have h_tail_y_int : IntegrableOn
        (fun y ↦ -(b x * K x y * u x t * u y t)) (Ioi (r - x)) :=
      (IntegrableOn.mono_set hloss_y (Ioi_subset_Ioi (sub_nonneg.mpr hx.2))).neg
    have h_tail_le :
        -(b x * u x t * ∫ y in Ioi (r - x), K x y * u y t) ≤
        ∫ y in Ioi (r - x), (1 / 2 : ℝ) * ψ x y := by
      have heq_neg : -(b x * u x t * ∫ y in Ioi (r - x), K x y * u y t) =
          ∫ y in Ioi (r - x), -(b x * K x y * u x t * u y t) := by
        have hpos_int : (b x * u x t) * ∫ y in Ioi (r - x), K x y * u y t =
            ∫ y in Ioi (r - x), b x * K x y * u x t * u y t := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
          ring
        rw [hpos_int, ← integral_neg]
      rw [heq_neg]
      refine integral_mono_ae h_tail_y_int
        (((hψ_int_y x).mono_set (Ioi_subset_Ioi (sub_nonneg.mpr hx.2))).const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi,
        ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi (sub_nonneg.mpr hx.2)) hnn]
        with y hy huy
      have hy_nn : 0 ≤ y := le_trans (sub_nonneg.mpr hx.2) (mem_Ioi.mp hy).le
      have hbx_nn : 0 ≤ b x := hb_nonneg x hx_nn
      have hby_le : b y ≤ b (x + y) := hb_mono hy_nn (add_nonneg hx_nn hy_nn) (by linarith)
      have hker_nn : 0 ≤ K x y * u x t * u y t :=
        mul_nonneg (mul_nonneg (hK.nonneg x hx_nn y hy_nn) hux) huy
      have hu_nn : 0 ≤ u x t * u y t := mul_nonneg hux huy
      have hA3_xy := hA3_ineq x hx_nn y hy_nn
      have hb_half : -(b x) ≤ (1 / 2 : ℝ) * (b (x + y) - b x - b y) := by linarith
      have h1 : -(b x * K x y * u x t * u y t) ≤
          (1 / 2 : ℝ) * ((b (x + y) - b x - b y) * K x y * u x t * u y t) := by
        have : -(b x * K x y * u x t * u y t) = (-b x) * (K x y * u x t * u y t) := by ring
        rw [this]
        nlinarith
      dsimp only [ψ]
      nlinarith
    have hunion : Ioi (0 : ℝ) = Ioc 0 (r - x) ∪ Ioi (r - x) :=
      (Ioc_union_Ioi_eq_Ioi (sub_nonneg.mpr hx.2)).symm
    have h_split_ψ : (1 / 2 : ℝ) * ∫ y in Ioi (0 : ℝ), ψ x y =
        (∫ y in Ioc 0 (r - x), (1 / 2 : ℝ) * ψ x y) +
          ∫ y in Ioi (r - x), (1 / 2 : ℝ) * ψ x y := by
      rw [← integral_const_mul, hunion,
        setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (((hψ_int_y x).mono_set Ioc_subset_Ioi_self).const_mul _)
          (((hψ_int_y x).mono_set (Ioi_subset_Ioi (sub_nonneg.mpr hx.2))).const_mul _)]
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2)] at h_tri_le
    linarith
  have h_eval :
      (1 / 2 : ℝ) * ∫ x in Ioc 0 r, ∫ y in Ioi (0 : ℝ), ψ x y =
      -(lam / 2) * truncMoment u 1 r t * moment u 1 t +
        (mu / 2) * (truncMoment u 1 r t * moment u 0 t +
          truncMoment u 0 r t * moment u 1 t + truncMoment u 0 r t * moment u 0 t) := by
    have heq_x : (fun x ↦ ∫ y in Ioi (0 : ℝ), ψ x y) = fun x ↦
        ((-lam * moment u 1 t) * (x ^ 1 * u x t) +
          (mu * moment u 0 t) * (x ^ 1 * u x t)) +
          ((mu * moment u 1 t) * (x ^ 0 * u x t) +
          (mu * moment u 0 t) * (x ^ 0 * u x t)) := by
      ext x
      have heq_y : (fun y ↦ ψ x y) = fun y ↦
          ((-lam * x + mu) * u x t) * (y ^ 1 * u y t) +
            (mu * (x + 1) * u x t) * (y ^ 0 * u y t) := by
        ext y
        dsimp only [ψ]
        ring
      rw [heq_y,
        integral_add ((hu_int1.congr_fun (fun y _ ↦ by simp) measurableSet_Ioi).const_mul _)
          ((hu_int0.congr_fun (fun y _ ↦ by simp) measurableSet_Ioi).const_mul _),
        integral_const_mul, integral_const_mul, moment_def, genMoment_def,
        moment_def, genMoment_def]
      ring
    have hu_ioc0 : IntegrableOn (fun x ↦ x ^ 0 * u x t) (Ioc 0 r) := by
      simpa using hu_int0.mono_set Ioc_subset_Ioi_self
    have hu_ioc1 : IntegrableOn (fun x ↦ x ^ 1 * u x t) (Ioc 0 r) := by
      simpa using hu_int1.mono_set Ioc_subset_Ioi_self
    have h_int_split :
        (∫ x in Ioc 0 r,
          ((-lam * moment u 1 t) * (x ^ 1 * u x t) + (mu * moment u 0 t) * (x ^ 1 * u x t)) +
            ((mu * moment u 1 t) * (x ^ 0 * u x t) + (mu * moment u 0 t) * (x ^ 0 * u x t))) =
        (-lam * moment u 1 t) * (∫ x in Ioc 0 r, x ^ 1 * u x t) +
          (mu * moment u 0 t) * (∫ x in Ioc 0 r, x ^ 1 * u x t) +
          ((mu * moment u 1 t) * (∫ x in Ioc 0 r, x ^ 0 * u x t) +
          (mu * moment u 0 t) * (∫ x in Ioc 0 r, x ^ 0 * u x t)) := by
      have ha1 := integral_add ((hu_ioc1.const_mul (-lam * moment u 1 t)).add
          (hu_ioc1.const_mul (mu * moment u 0 t)))
        ((hu_ioc0.const_mul (mu * moment u 1 t)).add
          (hu_ioc0.const_mul (mu * moment u 0 t)))
      have ha2 := integral_add (hu_ioc1.const_mul (-lam * moment u 1 t))
        (hu_ioc1.const_mul (mu * moment u 0 t))
      have ha3 := integral_add (hu_ioc0.const_mul (mu * moment u 1 t))
        (hu_ioc0.const_mul (mu * moment u 0 t))
      dsimp only [Pi.add_apply] at ha1 ha2 ha3
      rw [ha1, ha2, ha3, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_const_mul]
    rw [heq_x, h_int_split, ← truncGenMoment_eq_setIntegral hr, ← truncMoment_def,
      ← truncGenMoment_eq_setIntegral hr, ← truncMoment_def]
    ring
  have hM0_nn : 0 ≤ moment u 0 t := by
    rw [moment_zero_order, genMoment_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hnn] with x hx
    simpa using hx
  have hM1_nn : 0 ≤ moment u 1 t := by
    rw [moment_one_order, genMoment_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hnn] with x hx hx0
    exact mul_nonneg (mem_Ioi.mp hx).le hx0
  have hm0_nn : 0 ≤ truncMoment u 0 r t := by
    rw [truncMoment_zero_order]
    refine truncGenMoment_nonneg hr (fun _ _ ↦ zero_le_one) ?_
    exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hnn
  have hm0_le : truncMoment u 0 r t ≤ moment u 0 t := by
    rw [truncMoment_zero_order, truncGenMoment_eq_setIntegral hr, moment_zero_order, genMoment_def]
    simp only [one_mul]
    exact setIntegral_mono_set hu_int0 hnn Ioc_subset_Ioi_self.eventuallySubset
  have hm1_le : truncMoment u 1 r t ≤ moment u 1 t := by
    rw [truncMoment_one_order, truncGenMoment_eq_setIntegral hr, moment_one_order, genMoment_def]
    refine setIntegral_mono_set hu_int1 ?_ Ioc_subset_Ioi_self.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hnn] with x hx hx0
    exact mul_nonneg (mem_Ioi.mp hx).le hx0
  have hM0_le0 : moment u 0 t ≤ moment u 0 0 := hM0_anti h0_mem ht_icc ht_icc.1
  have hM1_le0 : moment u 1 t ≤ moment u 1 0 := hM1_anti h0_mem ht_icc ht_icc.1
  have hN_bound :
      (mu / 2) * (truncMoment u 1 r t * moment u 0 t +
        truncMoment u 0 r t * moment u 1 t + truncMoment u 0 r t * moment u 0 t) ≤
      (mu / 2) * moment u 0 t * (2 * moment u 1 0 + moment u 0 0) := by
    have h1 : truncMoment u 1 r t * moment u 0 t ≤ moment u 1 0 * moment u 0 t :=
      mul_le_mul_of_nonneg_right (hm1_le.trans hM1_le0) hM0_nn
    have h2 : truncMoment u 0 r t * moment u 1 t ≤ moment u 0 t * moment u 1 0 :=
      mul_le_mul hm0_le hM1_le0 hM1_nn hM0_nn
    have h3 : truncMoment u 0 r t * moment u 0 t ≤ moment u 0 t * moment u 0 0 :=
      mul_le_mul hm0_le hM0_le0 hM0_nn hM0_nn
    have hsum : truncMoment u 1 r t * moment u 0 t +
        truncMoment u 0 r t * moment u 1 t + truncMoment u 0 r t * moment u 0 t ≤
        moment u 0 t * (2 * moment u 1 0 + moment u 0 0) := by linarith
    have := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ mu / 2)
    linarith
  linarith

private theorem genMoment_energy_ineq_of_A3 {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    (hu₀_nonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    (hb_mono : MonotoneOn b (Ici (0 : ℝ)))
    (hMb_lt : genMomentENNReal u b 0 < ⊤)
    {lam mu : ℝ} (hA3 : SatisfiesA3 K b lam mu) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    genMomentENNReal u b t < ⊤ ∧
      genMoment u b t - genMoment u b 0 ≤
        -(lam / 2) * (∫ τ in Ioc 0 t, (moment u 1 τ) ^ 2) +
          ∫ τ in Ioc 0 t, (mu / 2) * moment u 0 τ * (2 * moment u 1 0 + moment u 0 0) := by
  have hlam : 0 < lam := hA3.1
  have hmu : 0 ≤ mu := hA3.2.1
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.mpr hT.le
  have hu_nonneg : ∀ τ ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u x τ :=
    fun _ hτ ↦ weakSolution_nonneg_at hT hu hτ
  obtain ⟨hM0_lt, hM1_lt, _, _⟩ :=
    weakSolution_init_moments_finite_and_eq hT hu hu₀_nonneg hu₀_inL1
  have hM0_anti := moment_zero_antitoneOn hT hK hu hM0_lt
  have hM1_anti := moment_one_antitoneOn hT hK hu hM1_lt
  have hM0_nn : ∀ τ ∈ Icc (0 : ℝ) T, 0 ≤ moment u 0 τ := by
    intro τ hτ
    rw [moment_zero_order, genMoment_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [hu_nonneg τ hτ] with x hx
    simpa using hx
  have hM1_nn : ∀ τ ∈ Icc (0 : ℝ) T, 0 ≤ moment u 1 τ := by
    intro τ hτ
    rw [moment_one_order, genMoment_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_nonneg τ hτ] with x hx hx0
    exact mul_nonneg (mem_Ioi.mp hx).le hx0
  have hb_meas_0 : AEMeasurable (fun x ↦ b x * u x 0) (volume.restrict (Ioi (0 : ℝ))) :=
    ((hb.mono Ioi_subset_Ici_self).aemeasurable measurableSet_Ioi).mul
      (weakSolution_meas_slice hu h0_mem).aemeasurable
  have hb_nn_0 : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ b x * u x 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_nonneg 0 h0_mem] with x hx hx0
    exact mul_nonneg (hb_nonneg x (mem_Ioi.mp hx).le) hx0
  have hb_int_0 : IntegrableOn (fun x ↦ b x * u x 0) (Ioi (0 : ℝ)) :=
    (genMomentENNReal_lt_top_iff hb_meas_0 hb_nn_0).mp hMb_lt
  have hb_trunc_le_0 : ∀ r ≥ 0, truncGenMoment u b r 0 ≤ genMoment u b 0 := by
    intro r hr
    rw [truncGenMoment_eq_setIntegral hr, genMoment_def]
    exact setIntegral_mono_set hb_int_0 hb_nn_0 Ioc_subset_Ioi_self.eventuallySubset
  let N : ℝ → ℝ := fun τ ↦ (mu / 2) * moment u 0 τ * (2 * moment u 1 0 + moment u 0 0)
  have hN_int : IntegrableOn N (Ioc 0 t) := by
    have hM0_int : IntegrableOn (moment u 0) (Ioc 0 t) :=
      (hM0_anti.integrableOn_isCompact isCompact_Icc).mono_set
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))
    have heq : N = fun τ ↦ ((mu / 2) * (2 * moment u 1 0 + moment u 0 0)) * moment u 0 τ := by
      ext τ
      dsimp only [N]
      ring
    rw [heq]
    exact hM0_int.const_mul _
  have hN_nn : ∀ τ ∈ Icc (0 : ℝ) T, 0 ≤ N τ := by
    intro τ hτ
    dsimp only [N]
    have h0 := hM0_nn τ hτ
    have h00 := hM0_nn 0 h0_mem
    have h10 := hM1_nn 0 h0_mem
    positivity
  have h_trunc_ineq : ∀ r ≥ 0,
      truncGenMoment u b r t - truncGenMoment u b r 0 ≤
        -(lam / 2) * (∫ τ in Ioc 0 t, truncMoment u 1 r τ * moment u 1 τ) +
          ∫ τ in Ioc 0 t, N τ := by
    intro r hr
    have hderiv1 := weakSolution_truncGenMoment_hasDerivAt hT hu hb hr
    have hderiv2 := truncGenMoment_hasDerivAt_le_A3 hT hK hu hu₀_nonneg
      hu₀_inL1 hb hb_nonneg hb_mono hA3 hr
    have hae_ioo : ∀ᵐ τ ∂volume.restrict (Ioo (0 : ℝ) T),
        ∫ x in (0 : ℝ)..r, b x * coagOp K u x τ ≤
          -(lam / 2) * truncMoment u 1 r τ * moment u 1 τ + N τ := by
      filter_upwards [hderiv1, hderiv2] with τ h1 ⟨d, h2, hd⟩
      rwa [h1.unique h2]
    have hae_ioc : ∀ᵐ τ ∂volume.restrict (Ioc 0 t),
        ∫ x in (0 : ℝ)..r, b x * coagOp K u x τ ≤
          -(lam / 2) * truncMoment u 1 r τ * moment u 1 τ + N τ := by
      have hdiff : Ioc 0 t \ Ioo (0 : ℝ) T ⊆ ({T} : Set ℝ) := by
        intro τ hτ
        simp only [Set.mem_sdiff, mem_Ioc, mem_Ioo, not_and_or, not_lt] at hτ
        rcases hτ.2 with h0 | hT_le
        · linarith [hτ.1.1]
        · exact mem_singleton_iff.mpr (le_antisymm (hτ.1.2.trans ht.2) hT_le)
      have hnull : volume (Ioc 0 t \ Ioo (0 : ℝ) T) = 0 :=
        measure_mono_null hdiff (measure_singleton T)
      rw [ae_restrict_iff' measurableSet_Ioc]
      rw [ae_restrict_iff' measurableSet_Ioo] at hae_ioo
      have hcompl : ∀ᵐ τ, τ ∉ Ioc 0 t \ Ioo (0 : ℝ) T := compl_mem_ae_iff.mpr hnull
      filter_upwards [hae_ioo, hcompl] with τ hτ hnot hτ_ioc
      by_cases hτ_ioo : τ ∈ Ioo (0 : ℝ) T
      · exact hτ hτ_ioo
      · exact False.elim (hnot ⟨hτ_ioc, hτ_ioo⟩)
    have h_coag_int : IntegrableOn
        (fun τ ↦ ∫ x in (0 : ℝ)..r, b x * coagOp K u x τ) (Ioc 0 t) := by
      have hprod := weakSolution_truncGenMoment_integrable_prod hu hb (r := r)
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod
      have h_all : IntegrableOn
          (fun τ ↦ ∫ x in (0 : ℝ)..r, b x * coagOp K u x τ) (Ioc 0 T) := by
        refine IntegrableOn.congr_fun (Integrable.integral_prod_right hprod) ?_ measurableSet_Ioc
        intro τ _
        dsimp only
        rw [intervalIntegral.integral_of_le hr]
      exact h_all.mono_set (Ioc_subset_Ioc_right ht.2)
    have h_rhs_int : IntegrableOn
        (fun τ ↦ -(lam / 2) * truncMoment u 1 r τ * moment u 1 τ + N τ) (Ioc 0 t) := by
      have hcont_m1 : ContinuousOn (truncMoment u 1 r) (Icc (0 : ℝ) T) := by
        have hfun : truncMoment u 1 r = truncGenMoment u (fun x ↦ x ^ 1) r := by
          ext τ
          exact truncMoment_def u 1 r τ
        rw [hfun]
        exact weakSolution_truncGenMoment_continuousOn hT hu (continuous_pow 1).continuousOn hr
      have hM1_int : IntegrableOn (moment u 1) (Ioc 0 t) :=
        (hM1_anti.integrableOn_isCompact isCompact_Icc).mono_set
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))
      have hprod_int : IntegrableOn
          (fun τ ↦ -(lam / 2) * truncMoment u 1 r τ * moment u 1 τ) (Ioc 0 t) := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_m1
        have hsub_icc : Ioc 0 t ⊆ Icc (0 : ℝ) T := fun τ hτ ↦
          ⟨hτ.1.le, hτ.2.trans ht.2⟩
        have hmeas_1 : AEStronglyMeasurable
            (fun τ ↦ -(lam / 2) * truncMoment u 1 r τ) (volume.restrict (Ioc 0 t)) :=
          ((continuousOn_const.mul hcont_m1).mono hsub_icc).aestronglyMeasurable measurableSet_Ioc
        have hmul := hM1_int.bdd_mul (c := (lam / 2) * C) hmeas_1 ?_
        · refine IntegrableOn.congr_fun hmul (fun τ _ ↦ by ring) measurableSet_Ioc
        · refine ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < lam / 2)]
          exact mul_le_mul_of_nonneg_left (hC τ (hsub_icc hτ)) (by positivity)
      exact hprod_int.add hN_int
    have hsub := weakSolution_truncGenMoment_sub_eq_integral hT hu hb hr h0_mem ht
    rw [intervalIntegral.integral_of_le ht.1] at hsub
    have hmono := integral_mono_ae h_coag_int h_rhs_int hae_ioc
    rw [integral_add
      (by
        have h1 : IntegrableOn
            (fun τ ↦ -(lam / 2) * truncMoment u 1 r τ * moment u 1 τ) (Ioc 0 t) :=
          IntegrableOn.congr_fun (h_rhs_int.sub hN_int) (fun τ _ ↦ by simp) measurableSet_Ioc
        exact h1) hN_int] at hmono
    have hpull : (∫ τ in Ioc 0 t, -(lam / 2) * truncMoment u 1 r τ * moment u 1 τ) =
        -(lam / 2) * ∫ τ in Ioc 0 t, truncMoment u 1 r τ * moment u 1 τ := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun τ _ ↦ ?_
      ring
    linarith
  have hm1_bounds : ∀ r ≥ 0, ∀ τ ∈ Icc (0 : ℝ) T,
      0 ≤ truncMoment u 1 r τ ∧ truncMoment u 1 r τ ≤ moment u 1 0 := by
    intro r hr τ hτ
    refine ⟨?_, ?_⟩
    · rw [truncMoment_one_order]
      refine truncGenMoment_nonneg hr (fun _ hx ↦ hx.1.le) ?_
      exact ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (hu_nonneg τ hτ)
    · rw [truncMoment_one_order, truncGenMoment_eq_setIntegral hr]
      have hint_x : IntegrableOn (fun x ↦ x * u x τ) (Ioi (0 : ℝ)) := by
        have hlt_τ : momentENNReal u 1 τ < ⊤ :=
          lt_of_le_of_lt (momentENNReal_one_antitoneOn hT hK hu h0_mem hτ hτ.1) hM1_lt
        rw [momentENNReal_one_order] at hlt_τ
        have hmeas_x : AEMeasurable (fun x ↦ x * u x τ) (volume.restrict (Ioi (0 : ℝ))) :=
          continuous_id.aemeasurable.mul
            (weakSolution_meas_slice hu hτ).aemeasurable
        have hnn_x : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ x * u x τ := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_nonneg τ hτ] with x hx hx0
          exact mul_nonneg (mem_Ioi.mp hx).le hx0
        exact (genMomentENNReal_lt_top_iff hmeas_x hnn_x).mp hlt_τ
      have hnn_x : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ x * u x τ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_nonneg τ hτ] with x hx hx0
        exact mul_nonneg (mem_Ioi.mp hx).le hx0
      have hle_τ : (∫ x in Ioc 0 r, x * u x τ) ≤ moment u 1 τ := by
        rw [moment_one_order, genMoment_def]
        exact setIntegral_mono_set hint_x hnn_x Ioc_subset_Ioi_self.eventuallySubset
      exact hle_τ.trans (hM1_anti h0_mem hτ hτ.1)
  have h_upper_trunc : ∀ r ≥ 0,
      truncGenMoment u b r t ≤ genMoment u b 0 + ∫ τ in Ioc 0 t, N τ := by
    intro r hr
    have h1 := h_trunc_ineq r hr
    have h2 : 0 ≤ ∫ τ in Ioc 0 t, truncMoment u 1 r τ * moment u 1 τ := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτ_icc : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
      exact mul_nonneg (hm1_bounds r hr τ hτ_icc).1 (hM1_nn τ hτ_icc)
    have h3 := hb_trunc_le_0 r hr
    nlinarith
  have hb_t_lt : genMomentENNReal u b t < ⊤ := by
    have ht_lim : Tendsto (fun r ↦ ENNReal.ofReal (truncGenMoment u b r t))
        atTop (nhds (genMomentENNReal u b t)) := by
      refine tendsto_ofReal_truncGenMoment ?_ ?_
      · intro r hr
        obtain ⟨Mb, hMb⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (hb.mono (Icc_subset_Ici_self : Icc (0 : ℝ) r ⊆ Ici 0))
        have hb_meas : AEStronglyMeasurable b (volume.restrict (Ioc 0 r)) :=
          (hb.mono (Ioc_subset_Icc_self.trans Icc_subset_Ici_self)).aestronglyMeasurable
            measurableSet_Ioc
        refine (hu.u_locInt_t t ht r hr).bdd_mul (c := Mb) hb_meas ?_
        refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ ?_
        exact hMb x (Ioc_subset_Icc_self hx)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_nonneg t ht] with x hx hx0
        exact mul_nonneg (hb_nonneg x (mem_Ioi.mp hx).le) hx0
    have hle_enn : genMomentENNReal u b t ≤
        ENNReal.ofReal (genMoment u b 0 + ∫ τ in Ioc 0 t, N τ) := by
      refine le_of_tendsto ht_lim ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      exact ENNReal.ofReal_le_ofReal (h_upper_trunc r hr)
    exact lt_of_le_of_lt hle_enn ENNReal.ofReal_lt_top
  refine ⟨hb_t_lt, ?_⟩
  let r_seq : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  have hr_seq_nn : ∀ n : ℕ, 0 ≤ r_seq n := fun n ↦ by dsimp only [r_seq]; positivity
  have hr_seq_tendsto : Tendsto r_seq atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ ↦ by dsimp only [r_seq]; linarith) tendsto_natCast_atTop_atTop
  have hb_meas_t : AEMeasurable (fun x ↦ b x * u x t) (volume.restrict (Ioi (0 : ℝ))) :=
    ((hb.mono Ioi_subset_Ici_self).aemeasurable measurableSet_Ioi).mul
      (weakSolution_meas_slice hu ht).aemeasurable
  have hb_nn_t : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ b x * u x t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_nonneg t ht] with x hx hx0
    exact mul_nonneg (hb_nonneg x (mem_Ioi.mp hx).le) hx0
  have hb_int_t : IntegrableOn (fun x ↦ b x * u x t) (Ioi (0 : ℝ)) :=
    (genMomentENNReal_lt_top_iff hb_meas_t hb_nn_t).mp hb_t_lt
  have hlim_lhs : Tendsto
      (fun n : ℕ ↦ truncGenMoment u b (r_seq n) t - truncGenMoment u b (r_seq n) 0)
      atTop (nhds (genMoment u b t - genMoment u b 0)) :=
    ((tendsto_truncGenMoment hb_int_t hb_nn_t).comp hr_seq_tendsto).sub
      ((tendsto_truncGenMoment hb_int_0 hb_nn_0).comp hr_seq_tendsto)
  have hlim_int : Tendsto
      (fun n : ℕ ↦ ∫ τ in Ioc 0 t, truncMoment u 1 (r_seq n) τ * moment u 1 τ)
      atTop (nhds (∫ τ in Ioc 0 t, (moment u 1 τ) ^ 2)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ (moment u 1 0) ^ 2) ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · intro n
      have hcont_m1 : ContinuousOn (truncMoment u 1 (r_seq n)) (Icc (0 : ℝ) T) := by
        have hfun : truncMoment u 1 (r_seq n) = truncGenMoment u (fun x ↦ x ^ 1) (r_seq n) := by
          ext τ
          exact truncMoment_def u 1 (r_seq n) τ
        rw [hfun]
        exact weakSolution_truncGenMoment_continuousOn hT hu (continuous_pow 1).continuousOn
          (hr_seq_nn n)
      have hsub_icc : Ioc 0 t ⊆ Icc (0 : ℝ) T := fun τ hτ ↦ ⟨hτ.1.le, hτ.2.trans ht.2⟩
      have hM1_int : IntegrableOn (moment u 1) (Ioc 0 t) :=
        (hM1_anti.integrableOn_isCompact isCompact_Icc).mono_set
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))
      exact ((hcont_m1.mono hsub_icc).aestronglyMeasurable measurableSet_Ioc).mul
        hM1_int.aestronglyMeasurable
    · intro n
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_
      have hτ_icc : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
      have hm_nn := (hm1_bounds (r_seq n) (hr_seq_nn n) τ hτ_icc).1
      have hm_le := (hm1_bounds (r_seq n) (hr_seq_nn n) τ hτ_icc).2
      have hM_nn := hM1_nn τ hτ_icc
      have hM_le := hM1_anti h0_mem hτ_icc hτ_icc.1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hm_nn hM_nn)]
      nlinarith
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_
      have hτ_icc : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
      have hlt_τ : momentENNReal u 1 τ < ⊤ :=
        lt_of_le_of_lt (momentENNReal_one_antitoneOn hT hK hu h0_mem hτ_icc hτ_icc.1) hM1_lt
      rw [momentENNReal_one_order] at hlt_τ
      have hmeas_x : AEMeasurable (fun x ↦ x * u x τ) (volume.restrict (Ioi (0 : ℝ))) :=
        continuous_id.aemeasurable.mul
          (weakSolution_meas_slice hu hτ_icc).aemeasurable
      have hnn_x : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ x * u x τ := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_nonneg τ hτ_icc] with x hx hx0
        exact mul_nonneg (mem_Ioi.mp hx).le hx0
      have hint_x : IntegrableOn (fun x ↦ x * u x τ) (Ioi (0 : ℝ)) :=
        (genMomentENNReal_lt_top_iff hmeas_x hnn_x).mp hlt_τ
      have hlim_τ := (tendsto_truncMoment (u := u) (k := 1) (t := τ)
        (by simpa using hint_x) (by simpa using hnn_x)).comp hr_seq_tendsto
      have hlim_mul : Tendsto (fun n : ℕ ↦ truncMoment u 1 (r_seq n) τ * moment u 1 τ)
          atTop (nhds (moment u 1 τ * moment u 1 τ)) :=
        hlim_τ.mul_const (moment u 1 τ)
      simpa only [sq] using hlim_mul
  have hlim_rhs : Tendsto
      (fun n : ℕ ↦ -(lam / 2) * (∫ τ in Ioc 0 t, truncMoment u 1 (r_seq n) τ * moment u 1 τ) +
        ∫ τ in Ioc 0 t, N τ)
      atTop (nhds (-(lam / 2) * (∫ τ in Ioc 0 t, (moment u 1 τ) ^ 2) + ∫ τ in Ioc 0 t, N τ)) :=
    (hlim_int.const_mul (-(lam / 2))).add tendsto_const_nhds
  refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs ?_
  filter_upwards with n
  exact h_trunc_ineq (r_seq n) (hr_seq_nn n)

/-- **Theorem 6.1 (`\label{mainth}`, Criterion for gelation)**:
Suppose $K$ is a coagulation kernel satisfying $\inf_{x, y \ge r} K(x, y) > 0$ for all $r > 0$,
$b \in C^0(\overline{\mathbb{R}}_+; \overline{\mathbb{R}}_+)$ is non-decreasing on
$\overline{\mathbb{R}}_+$, and assumption `(A3)` holds. Then any global weak solution $u$ with
$M_1(0) > 0$ and $M^b(0) < \infty$ undergoes gelation: there exists $T > 0$ such that
$M_1(t) < M_1(0)$ for all $t > T$. -/
theorem gelation_of_A3 {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hK : IsCoagulationKernel K) (hu : IsGlobalWeakSolution K u₀ u)
    (hu₀_nonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀)
    (hM1_pos : 0 < moment (fun x _ ↦ u₀ x) 1 0)
    (hK_pos : ∀ r > 0, ∃ k₀ > 0, ∀ x ≥ r, ∀ y ≥ r, k₀ ≤ K x y)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    (hb_mono : MonotoneOn b (Ici (0 : ℝ)))
    (hMb_lt : genMomentENNReal u b 0 < ⊤)
    {lam mu : ℝ} (hA3 : SatisfiesA3 K b lam mu) :
    ∃ T > 0, ∀ t > T, moment u 1 t < moment (fun x _ ↦ u₀ x) 1 0 := by
  have hlam : 0 < lam := hA3.1
  have hu_nonneg : ∀ t ≥ 0, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u x t := fun t ht ↦
    weakSolution_nonneg_at (by linarith : 0 < t + 1) (hu (t + 1) (by linarith)) ⟨ht, by linarith⟩
  obtain ⟨hM0_lt, hM1_lt, _, hM1_eq⟩ :=
    weakSolution_init_moments_finite_and_eq zero_lt_one (hu 1 zero_lt_one) hu₀_nonneg hu₀_inL1
  have hM1_0_pos : 0 < moment u 1 0 := by rwa [hM1_eq]
  have hM1_anti : AntitoneOn (moment u 1) (Ici (0 : ℝ)) := by
    intro s hs t ht hst
    have hT : 0 < t + 1 := by linarith [show 0 ≤ t from ht]
    refine moment_one_antitoneOn hT hK (hu (t + 1) hT) hM1_lt ?_ ?_ hst
    · exact ⟨hs, by linarith⟩
    · exact ⟨ht, by linarith⟩
  by_cases h_gel : ∃ T > 0, moment u 1 T < moment (fun x _ ↦ u₀ x) 1 0
  · obtain ⟨T, hT_pos, hT_lt⟩ := h_gel
    refine ⟨T, hT_pos, fun t ht ↦ ?_⟩
    exact lt_of_le_of_lt (hM1_anti hT_pos.le (lt_trans hT_pos ht).le ht.le) hT_lt
  exfalso
  have hM1_const : ∀ t ≥ 0, moment u 1 t = moment u 1 0 := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rfl
    · have hle : moment u 1 t ≤ moment u 1 0 := hM1_anti le_rfl ht ht
      have hge : moment u 1 0 ≤ moment u 1 t := by
        by_contra hlt
        exact h_gel ⟨t, ht_pos, by linarith [hM1_eq]⟩
      linarith
  have hM0_tendsto := tendsto_moment_zero_atTop_eq_zero hK hu hu₀_nonneg hu₀_inL1 hK_pos
  let N : ℝ → ℝ := fun τ ↦ (mu / 2) * moment u 0 τ * (2 * moment u 1 0 + moment u 0 0)
  have hN_tendsto : Tendsto N atTop (nhds 0) := by
    have h1 := (hM0_tendsto.const_mul (mu / 2)).mul_const (2 * moment u 1 0 + moment u 0 0)
    simpa [N] using h1
  have h_eps_pos : 0 < (lam / 4) * (moment u 1 0) ^ 2 := by positivity
  obtain ⟨t_star_raw, ht_star_raw⟩ :=
    eventually_atTop.mp ((tendsto_order.mp hN_tendsto).2 ((lam / 4) * (moment u 1 0) ^ 2) h_eps_pos)
  let t_star : ℝ := max 1 t_star_raw
  have ht_star_pos : 0 < t_star := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hN_small : ∀ s ≥ t_star, N s ≤ (lam / 4) * (moment u 1 0) ^ 2 := fun s hs ↦
    (ht_star_raw s (le_trans (le_max_right _ _) hs)).le
  have hN_int : ∀ T₀ > 0, IntegrableOn N (Ioc 0 T₀) := by
    intro T₀ hT₀
    have hT1 : 0 < T₀ + 1 := by linarith
    have hM0_anti_T := moment_zero_antitoneOn hT1 hK (hu (T₀ + 1) hT1) hM0_lt
    have hM0_int : IntegrableOn (moment u 0) (Ioc 0 T₀) :=
      (hM0_anti_T.integrableOn_isCompact isCompact_Icc).mono_set
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by linarith)))
    have heq : N = fun τ ↦ ((mu / 2) * (2 * moment u 1 0 + moment u 0 0)) * moment u 0 τ := by
      ext τ
      dsimp only [N]
      ring
    rw [heq]
    exact hM0_int.const_mul _
  let C_init : ℝ := genMoment u b 0 + ∫ s in Ioc 0 t_star, N s
  let t : ℝ := max (t_star + 1) (C_init * 4 / (lam * (moment u 1 0) ^ 2) + 1)
  have ht_gt_star : t_star < t := by
    have : t_star + 1 ≤ t := le_max_left _ _
    linarith
  have ht_pos : 0 < t := lt_trans ht_star_pos ht_gt_star
  have hT_big : 0 < t + 1 := by linarith
  have h_energy := genMoment_energy_ineq_of_A3 hT_big hK (hu (t + 1) hT_big)
    hu₀_nonneg hu₀_inL1 hb hb_nonneg hb_mono hMb_lt hA3 ⟨ht_pos.le, by linarith⟩
  have h_int_M1 : (∫ τ in Ioc 0 t, (moment u 1 τ) ^ 2) = (moment u 1 0) ^ 2 * t := by
    have hcongr : (∫ τ in Ioc 0 t, (moment u 1 τ) ^ 2) =
        ∫ _ in Ioc 0 t, (moment u 1 0) ^ 2 := by
      refine setIntegral_congr_fun measurableSet_Ioc fun τ hτ ↦ ?_
      rw [hM1_const τ hτ.1.le]
    rw [hcongr]
    simp [sub_zero, max_eq_left ht_pos.le, mul_comm]
  have h_int_N : (∫ τ in Ioc 0 t, N τ) ≤
      (∫ τ in Ioc 0 t_star, N τ) + (lam / 4) * (moment u 1 0) ^ 2 * t := by
    have hunion : Ioc 0 t = Ioc 0 t_star ∪ Ioc t_star t :=
      (Ioc_union_Ioc_eq_Ioc ht_star_pos.le ht_gt_star.le).symm
    rw [hunion, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hN_int t_star ht_star_pos) ((hN_int t ht_pos).mono_set (Ioc_subset_Ioc_left ht_star_pos.le))]
    have htail : (∫ τ in Ioc t_star t, N τ) ≤ (lam / 4) * (moment u 1 0) ^ 2 * t := by
      have hconst_int : (∫ _ in Ioc t_star t, (lam / 4) * (moment u 1 0) ^ 2) =
          (lam / 4) * (moment u 1 0) ^ 2 * (t - t_star) := by
        simp [max_eq_left (sub_nonneg.mpr ht_gt_star.le), mul_comm]
      have hmono := integral_mono_ae
        ((hN_int t ht_pos).mono_set (Ioc_subset_Ioc_left ht_star_pos.le))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ hN_small τ hτ.1.le)
      rw [hconst_int] at hmono
      nlinarith
    linarith
  have hMb_neg : genMoment u b t < 0 := by
    have h_gt_bound : C_init * 4 / (lam * (moment u 1 0) ^ 2) < t := by
      have : C_init * 4 / (lam * (moment u 1 0) ^ 2) + 1 ≤ t := le_max_right _ _
      linarith
    have h_pos_den : 0 < lam * (moment u 1 0) ^ 2 := by positivity
    have h_mul_gt : C_init * 4 < t * (lam * (moment u 1 0) ^ 2) :=
      (div_lt_iff₀ h_pos_den).mp h_gt_bound
    have h_ineq := h_energy.2
    rw [h_int_M1] at h_ineq
    dsimp only [C_init] at h_mul_gt
    linarith
  have hMb_nonneg : 0 ≤ genMoment u b t := by
    rw [genMoment_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_nonneg t ht_pos.le] with x hx hx0
    exact mul_nonneg (hb_nonneg x (mem_Ioi.mp hx).le) hx0
  linarith

/-- **Theorem 6.1 (`\label{mainth}`, non-a.e.-zero initial data variant)**:
Variant of `gelation_of_A3` replacing $M_1(0) > 0$ by the assumption that $u_0 \ge 0$ is not almost
everywhere zero on $(0, \infty)$. -/
theorem gelation_of_A3_of_ne_ae_zero {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hK : IsCoagulationKernel K) (hu : IsGlobalWeakSolution K u₀ u)
    (hu₀_nonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀)
    (hu₀_ne : ¬ (u₀ =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0))
    (hK_pos : ∀ r > 0, ∃ k₀ > 0, ∀ x ≥ r, ∀ y ≥ r, k₀ ≤ K x y)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    (hb_mono : MonotoneOn b (Ici (0 : ℝ)))
    (hMb_lt : genMomentENNReal u b 0 < ⊤)
    {lam mu : ℝ} (hA3 : SatisfiesA3 K b lam mu) :
    ∃ T > 0, ∀ t > T, moment u 1 t < moment (fun x _ ↦ u₀ x) 1 0 :=
  gelation_of_A3 hK hu hu₀_nonneg hu₀_inL1
    (moment_one_pos_of_ne_ae_zero hu₀_nonneg hu₀_inL1 hu₀_ne)
    hK_pos hb hb_nonneg hb_mono hMb_lt hA3

/-- **Theorem 6.1 (`\label{mainth}`, infimum formulation)**:
Variant of `gelation_of_A3` stated directly in terms of
$\inf_{x, y \ge r} K(x, y) > 0$ for every $r > 0$. -/
theorem gelation_of_A3_of_sInf {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    (hK : IsCoagulationKernel K) (hu : IsGlobalWeakSolution K u₀ u)
    (hu₀_nonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀)
    (hM1_pos : 0 < moment (fun x _ ↦ u₀ x) 1 0)
    (hK_pos : ∀ r > 0, 0 < sInf ((Function.uncurry K) '' (Ici r ×ˢ Ici r)))
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    (hb_mono : MonotoneOn b (Ici (0 : ℝ)))
    (hMb_lt : genMomentENNReal u b 0 < ⊤)
    {lam mu : ℝ} (hA3 : SatisfiesA3 K b lam mu) :
    ∃ T > 0, ∀ t > T, moment u 1 t < moment (fun x _ ↦ u₀ x) 1 0 :=
  gelation_of_A3 hK hu hu₀_nonneg hu₀_inL1 hM1_pos
    (fun r hr ↦ (kernelTailInf_pos_iff hK.nonneg hr.le).mp (hK_pos r hr))
    hb hb_nonneg hb_mono hMb_lt hA3

/-- **Theorem 6.2 (`\label{mainth-2}`, Finite-time gelation criterion when $\mu = 0$)**:
Suppose $b \in C^0(\overline{\mathbb{R}}_+; \overline{\mathbb{R}}_+)$ is non-decreasing on
$\overline{\mathbb{R}}_+$, assumption `(A3)` holds with $\mu = 0$, and $u$ is a weak solution
to the SCE on $[0, T]$ with $M_1(0) > 0$ and $M^b(0) < \infty$. If
$$T > \frac{2 M^b(0)}{\lambda M_1(0)^2},$$
then gelation occurs before time $T$: there exists $T_* \in (0, T)$ such that
$M_1(t) < M_1(0)$ for all $t \in (T_*, T]$. -/
theorem gelation_of_A3_mu_zero {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    (hu₀_nonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀)
    (hM1_pos : 0 < moment (fun x _ ↦ u₀ x) 1 0)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    (hb_mono : MonotoneOn b (Ici (0 : ℝ)))
    (hMb_lt : genMomentENNReal u b 0 < ⊤)
    {lam : ℝ} (hA3 : SatisfiesA3 K b lam 0)
    (hT_gt : 2 * genMoment u b 0 / (lam * (moment (fun x _ ↦ u₀ x) 1 0) ^ 2) < T) :
    ∃ T_star ∈ Ioo (0 : ℝ) T, ∀ t ∈ Ioc T_star T,
      moment u 1 t < moment (fun x _ ↦ u₀ x) 1 0 := by
  have hlam : 0 < lam := hA3.1
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.mpr hT.le
  have hu_nonneg : ∀ τ ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u x τ :=
    fun _ hτ ↦ weakSolution_nonneg_at hT hu hτ
  obtain ⟨_, hM1_lt, _, hM1_eq⟩ :=
    weakSolution_init_moments_finite_and_eq hT hu hu₀_nonneg hu₀_inL1
  have hM1_0_pos : 0 < moment u 1 0 := by rwa [hM1_eq]
  have hM1_anti := moment_one_antitoneOn hT hK hu hM1_lt
  let T₀ : ℝ := 2 * genMoment u b 0 / (lam * (moment u 1 0) ^ 2)
  have hT₀_nn : 0 ≤ T₀ := by
    refine div_nonneg (mul_nonneg zero_le_two ?_) (mul_nonneg hlam.le (sq_nonneg _))
    rw [genMoment_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_nonneg 0 h0_mem] with x hx hx0
    exact mul_nonneg (hb_nonneg x (mem_Ioi.mp hx).le) hx0
  have hT₀_lt_T : T₀ < T := by
    dsimp only [T₀]
    rwa [hM1_eq]
  let T_star : ℝ := (T₀ + T) / 2
  have hT_star_mem : T_star ∈ Ioo (0 : ℝ) T := by
    dsimp only [T_star]
    exact ⟨by linarith, by linarith⟩
  refine ⟨T_star, hT_star_mem, fun t ht ↦ ?_⟩
  have ht_gt_T₀ : T₀ < t := by
    have ht1 := ht.1
    dsimp only [T_star] at ht1
    linarith
  have ht_icc : t ∈ Icc (0 : ℝ) T := ⟨lt_trans hT_star_mem.1 ht.1 |>.le, ht.2⟩
  by_contra h_not_lt
  have hM1_ge : moment u 1 0 ≤ moment u 1 t := by linarith [hM1_eq]
  have hM1_tau_ge : ∀ τ ∈ Ioc 0 t, moment u 1 0 ≤ moment u 1 τ := by
    intro τ hτ
    have hτ_icc : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
    exact hM1_ge.trans (hM1_anti hτ_icc ht_icc hτ.2)
  have h_energy := genMoment_energy_ineq_of_A3 hT hK hu hu₀_nonneg hu₀_inL1
    hb hb_nonneg hb_mono hMb_lt hA3 ht_icc
  have h_int_sq : (moment u 1 0) ^ 2 * t ≤ ∫ τ in Ioc 0 t, (moment u 1 τ) ^ 2 := by
    have hconst_int : (∫ _ in Ioc 0 t, (moment u 1 0) ^ 2) = (moment u 1 0) ^ 2 * t := by
      simp [sub_zero, max_eq_left ht_icc.1, mul_comm]
    rw [← hconst_int]
    refine integral_mono_ae (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · have hM1_int : IntegrableOn (moment u 1) (Ioc 0 t) :=
        (hM1_anti.integrableOn_isCompact isCompact_Icc).mono_set
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2))
      have hdom : IntegrableOn (fun _ : ℝ ↦ (moment u 1 0) ^ 2) (Ioc 0 t) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      refine hdom.mono' (hM1_int.aestronglyMeasurable.pow 2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      have hτ_icc : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1.le, hτ.2.trans ht.2⟩
      have hnn_τ : 0 ≤ moment u 1 τ := by
        rw [moment_one_order, genMoment_def]
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_nonneg τ hτ_icc] with x hx hx0
        exact mul_nonneg (mem_Ioi.mp hx).le hx0
      have hle_τ := hM1_anti h0_mem hτ_icc hτ_icc.1
      rw [Real.norm_eq_abs, abs_pow, abs_of_nonneg hnn_τ]
      exact pow_le_pow_left₀ hnn_τ hle_τ 2
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ ↦ ?_
      exact pow_le_pow_left₀ hM1_0_pos.le (hM1_tau_ge τ hτ) 2
  have hN_zero :
      (∫ τ in Ioc 0 t, (0 / 2 : ℝ) * moment u 0 τ * (2 * moment u 1 0 + moment u 0 0)) = 0 := by
    simp
  have h_ineq := h_energy.2
  rw [hN_zero, add_zero] at h_ineq
  have h_pos_den : 0 < lam * (moment u 1 0) ^ 2 := by positivity
  have h_mul_gt : 2 * genMoment u b 0 < t * (lam * (moment u 1 0) ^ 2) :=
    (div_lt_iff₀ h_pos_den).mp ht_gt_T₀
  have hMb_neg : genMoment u b t < 0 := by nlinarith
  have hMb_nn : 0 ≤ genMoment u b t := by
    rw [genMoment_def]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu_nonneg t ht_icc] with x hx hx0
    exact mul_nonneg (hb_nonneg x (mem_Ioi.mp hx).le) hx0
  linarith

/-- **Theorem 6.2 (`\label{mainth-2}`, non-a.e.-zero initial data variant)**:
Variant of `gelation_of_A3_mu_zero` replacing $M_1(0) > 0$ by the assumption that $u_0 \ge 0$ is
not almost everywhere zero on $(0, \infty)$. -/
theorem gelation_of_A3_mu_zero_of_ne_ae_zero {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hK : IsCoagulationKernel K) (hu : IsWeakSolution K u₀ T u)
    (hu₀_nonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀)
    (hu₀_ne : ¬ (u₀ =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0))
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) (hb_nonneg : ∀ x ≥ 0, 0 ≤ b x)
    (hb_mono : MonotoneOn b (Ici (0 : ℝ)))
    (hMb_lt : genMomentENNReal u b 0 < ⊤)
    {lam : ℝ} (hA3 : SatisfiesA3 K b lam 0)
    (hT_gt : 2 * genMoment u b 0 / (lam * (moment (fun x _ ↦ u₀ x) 1 0) ^ 2) < T) :
    ∃ T_star ∈ Ioo (0 : ℝ) T, ∀ t ∈ Ioc T_star T,
      moment u 1 t < moment (fun x _ ↦ u₀ x) 1 0 :=
  gelation_of_A3_mu_zero hT hK hu hu₀_nonneg hu₀_inL1
    (moment_one_pos_of_ne_ae_zero hu₀_nonneg hu₀_inL1 hu₀_ne)
    hb hb_nonneg hb_mono hMb_lt hA3 hT_gt

end GelationCriteria

end Papers.arxiv_2506_08017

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
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2508_17020.Defs
public import Papers.arxiv_2508_17020.PolyAnalytic

import PaperLib.Analysis.HarmonicMapping.Bloch
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2508_17020.Lemmas
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
import TauCeti.Analysis.Complex.Wirtinger.Basic
import TauCeti.Analysis.Complex.Wirtinger.Holomorphic

/-!
# Sharp Landau-Type Theorem for Reduced Poly-Analytic Functions

This module formalizes Theorem 3.4 and its sharpness via the extremal reduced poly-analytic
function `G_4` of Allu, Biswas, Mandal, and Yanagihara (`arXiv:2508.17020v2`) under standard Lean
axioms, establishing the sharp univalence radius `r_5` and schlicht-disk radius `r_6` (both as
image containment `ball 0 r_6 ⊆ F '' ball 0 r_5` and canonical `Complex.IsSchlichtDisk F 0 r_6`)
for reduced poly-analytic functions with derivative bounds `|f_0'(z)| < M_0` and `|f_k'(z)| ≤ M_k`.

## Main declarations

- `Papers.arxiv_2508_17020.theorem_3_4_reducedPolyAnalytic_landau`: sharp Landau-type theorem
  for reduced poly-analytic functions with `|f_0'(z)| < M_0` and `|f_k'(z)| ≤ M_k`.
- `Papers.arxiv_2508_17020.theorem_3_4_reducedPolyAnalytic_landau_sharp`: sharpness of the radii
  `r_5` and `r_6` via the extremal reduced poly-analytic function `G_4`.

## Source correspondence

Corresponds to Section 3 of `P9_Allu_Biswas_Mandal_Yanagihara.tex`
(`arXiv:2508.17020v2`):
- Theorem 3.4 (, lines 325–333) and extremal function `G_4` (, line 332):
  `theorem_3_4_reducedPolyAnalytic_landau` and `theorem_3_4_reducedPolyAnalytic_landau_sharp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_17020

open Complex ComplexConjugate Filter Finset Metric Set Topology

/-! ### Radial integral helper -/

private lemma norm_le_mul_of_deriv_le {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) (hf0 : f 0 = 0)
    {M : ℝ} (hbound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv f z‖ ≤ M)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : ‖f z‖ ≤ M * ‖z‖ := by
  rw [mem_ball, dist_zero_right] at hz
  let γ : ℝ → ℂ := fun t ↦ (t : ℂ) * z
  have hγ_mem : ∀ t ∈ Set.uIcc (0 : ℝ) 1, γ t ∈ ball (0 : ℂ) 1 := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [mem_ball, dist_zero_right]
    dsimp [γ]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg z]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (f ∘ γ) (deriv f (γ t) * z) t := by
    intro t ht
    have h1 : HasDerivAt f (deriv f (γ t)) (γ t) :=
      (hf.differentiableAt (isOpen_ball.mem_nhds (hγ_mem t ht))).hasDerivAt
    have hγ_at : HasDerivAt γ z t := by
      dsimp [γ]; simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    simpa [Function.comp_def] using h1.comp t hγ_at
  have hcont : ContinuousOn (fun t : ℝ ↦ deriv f (γ t) * z) (Set.uIcc (0 : ℝ) 1) := by
    have hd_diff : DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) 1) :=
      fun x hx ↦
        (AnalyticOnNhd.deriv (hf.analyticOnNhd isOpen_ball) x
          hx).differentiableAt.differentiableWithinAt
    have hγ_cont : Continuous γ := by fun_prop
    exact (hd_diff.continuousOn.comp hγ_cont.continuousOn hγ_mem).mul continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simp only [Function.comp_apply, γ, Complex.ofReal_zero, zero_mul, hf0, sub_zero,
    Complex.ofReal_one, one_mul] at hftc
  rw [← hftc]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
  have hconst_int :
      IntervalIntegrable (fun _ : ℝ ↦ M * ‖z‖) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  calc
    ∫ t in (0 : ℝ)..1, ‖deriv f ((t : ℂ) * z) * z‖
      ≤ ∫ _ in (0 : ℝ)..1, M * ‖z‖ :=
        intervalIntegral.integral_mono_on zero_le_one hcont.norm.intervalIntegrable hconst_int
          fun t ht ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right
              (hbound _ (hγ_mem t (by rwa [Set.uIcc_of_le zero_le_one]))) (norm_nonneg z)
    _ = M * ‖z‖ := by simp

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

/-! ### Sharp Landau-type theorem for derivative-bounded reduced poly-analytic maps -/

/-- Let `F(z) = ∑_{k=0}^{m-1} |z|^{2k} f_k(z)` (`m ≥ 1`) be a reduced poly-analytic function in
the open unit disk `ball 0 1` with holomorphic components `f_k`, normalized by `F_z(0) = 1` and
`f_k(0) = 0` (`0 ≤ k < m`). If `|f_0'(z)| < M_0` (`M_0 > 0`) and `|f_k'(z)| ≤ M_k` (`M_k ≥ 0`,
`1 ≤ k < m`) on `ball 0 1`, then `M_0 > 1`, the equation
`M_0 (1 - M_0 r) / (M_0 - r) - ∑_{k=1}^{m-1} M_k (2k + 1) r^{2k} = 0`
has a unique root `r_5 ∈ (0, 1)`, `F` is injective on `ball 0 r_5`, and `F '' ball 0 r_5` contains
the schlicht disk `ball 0 r_6` of positive radius
`r_6 = M_0^2 r_5 + (M_0^3 - M_0) log(1 - r_5 / M_0) - ∑_{k=1}^{m-1} M_k r_5^{2k+1}`. -/
theorem theorem_3_4_reducedPolyAnalytic_landau {m : ℕ} (hm : 1 ≤ m) {M : ℕ → ℝ}
    (hM0 : 0 < M 0) (hMk : ∀ k ∈ Finset.Ico 1 m, 0 ≤ M k)
    {f : ℕ → ℂ → ℂ} (hf : ∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1))
    (hFz0 : TauCeti.wirtingerDeriv (reducedPolyAnalyticFun m f) 0 1 = 1)
    (hfk0 : ∀ k ∈ Finset.range m, f k 0 = 0)
    (hf0'_bound : ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (f 0) z‖ < M 0)
    (hfk'_bound : ∀ k ∈ Finset.Ico 1 m, ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (f k) z‖ ≤ M k) :
    1 < M 0 ∧
      (∃! r₅ : ℝ, r₅ ∈ Ioo (0 : ℝ) 1 ∧
        M 0 * ((1 - M 0 * r₅) / (M 0 - r₅)) -
          (∑ k ∈ Finset.Ico 1 m, M k * ((2 * k + 1 : ℕ) : ℝ) * r₅ ^ (2 * k)) = 0) ∧
      (∀ r₅ ∈ Ioo (0 : ℝ) 1,
        M 0 * ((1 - M 0 * r₅) / (M 0 - r₅)) -
          (∑ k ∈ Finset.Ico 1 m, M k * ((2 * k + 1 : ℕ) : ℝ) * r₅ ^ (2 * k)) = 0 →
        let r₆ : ℝ :=
          M 0 ^ 2 * r₅ + (M 0 ^ 3 - M 0) * Real.log (1 - r₅ / M 0) -
            (∑ k ∈ Finset.Ico 1 m, M k * r₅ ^ (2 * k + 1))
        0 < r₆ ∧ InjOn (reducedPolyAnalyticFun m f) (ball (0 : ℂ) r₅) ∧
          ball (0 : ℂ) r₆ ⊆ reducedPolyAnalyticFun m f '' ball (0 : ℂ) r₅ ∧
          Complex.IsSchlichtDisk (reducedPolyAnalyticFun m f) 0 r₆) := by
  have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have hf0'_0 : deriv (f 0) 0 = 1 := by
    rw [← wirtingerDeriv_reducedPolyAnalyticFun_zero hm (fun k hk ↦
      (hf k hk).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))), hFz0]
  have hM0_gt1 : 1 < M 0 := by
    have h1 := hf0'_bound 0 (mem_ball_self zero_lt_one)
    rw [hf0'_0, norm_one] at h1
    exact h1
  have hfk_bound : ∀ k ∈ Finset.Ico 1 m, ∀ z ∈ ball (0 : ℂ) 1, ‖f k z‖ ≤ M k * ‖z‖ := by
    intro k hk z hz
    have hkm : k ∈ Finset.range m := Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    exact norm_le_mul_of_deriv_le (hf k hkm) (hfk0 k hkm) (hfk'_bound k hk) hz
  let G : ℝ → ℝ := fun r ↦
    M 0 * ((1 - M 0 * r) / (M 0 - r)) -
      (∑ k ∈ Finset.Ico 1 m, M k * ((2 * k + 1 : ℕ) : ℝ) * r ^ (2 * k))
  have hG_anti : StrictAntiOn G (Icc (0 : ℝ) 1) := by
    intro x₁ hx₁ x₂ hx₂ hx₁₂
    dsimp [G]
    have hM0x₁ : 0 < M 0 - x₁ := by linarith [hx₁.2]
    have hM0x₂ : 0 < M 0 - x₂ := by linarith [hx₂.2]
    have hfirst_lt :
        M 0 * ((1 - M 0 * x₂) / (M 0 - x₂)) < M 0 * ((1 - M 0 * x₁) / (M 0 - x₁)) := by
      rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ hM0x₂ hM0x₁]
      have hid :
          M 0 * (1 - M 0 * x₂) * (M 0 - x₁) - M 0 * (1 - M 0 * x₁) * (M 0 - x₂) =
            -(M 0 * (M 0 ^ 2 - 1) * (x₂ - x₁)) := by ring
      have hM0_sq : 0 < M 0 ^ 2 - 1 := by nlinarith
      have : 0 < M 0 * (M 0 ^ 2 - 1) * (x₂ - x₁) := by positivity
      linarith
    have hsum_le :
        (∑ k ∈ Finset.Ico 1 m, M k * ((2 * k + 1 : ℕ) : ℝ) * x₁ ^ (2 * k)) ≤
        (∑ k ∈ Finset.Ico 1 m, M k * ((2 * k + 1 : ℕ) : ℝ) * x₂ ^ (2 * k)) :=
      sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx₁.1 hx₁₂.le _) (mul_nonneg (hMk k hk) (by positivity))
    linarith
  have hG_cont : ContinuousOn G (Icc (0 : ℝ) 1) := by
    dsimp [G]
    refine ContinuousOn.sub ?_ ?_
    · refine continuousOn_const.mul (ContinuousOn.div ?_ ?_ fun r hr ↦ ?_)
      · fun_prop
      · fun_prop
      · linarith [hr.2]
    · exact continuousOn_sum_finset (Finset.Ico 1 m) fun k _ ↦ by fun_prop
  have hG_0 : G 0 = 1 := by
    dsimp [G]
    have hs : ∑ k ∈ Finset.Ico 1 m, M k * ((2 * k + 1 : ℕ) : ℝ) * (0 : ℝ) ^ (2 * k) = 0 := by
      refine sum_eq_zero fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      simp [zero_pow (by omega : 2 * k ≠ 0)]
    rw [hs]
    simp [hM0.ne']
  have hG_1 : G 1 < 0 := by
    dsimp [G]
    have hfirst : M 0 * ((1 - M 0 * 1) / (M 0 - 1)) = -M 0 := by
      have hne : M 0 - 1 ≠ 0 := sub_ne_zero.mpr hM0_gt1.ne'
      field_simp [hne]
      ring
    have hs_nonneg : 0 ≤ ∑ k ∈ Finset.Ico 1 m, M k * ((2 * k + 1 : ℕ) : ℝ) * (1 : ℝ) ^ (2 * k) :=
      sum_nonneg fun k hk ↦ mul_nonneg (mul_nonneg (hMk k hk) (by positivity)) (by positivity)
    linarith
  have hex_unique :
      ∃! r₅ : ℝ, r₅ ∈ Ioo (0 : ℝ) 1 ∧ G r₅ = 0 := by
    obtain ⟨r₅, hr₅_icc, hGr₅⟩ := intermediate_value_Icc' zero_le_one hG_cont
      ⟨hG_1.le, by rw [hG_0]; exact zero_le_one⟩
    have hr₅_ne0 : r₅ ≠ 0 := fun h0 ↦ by rw [h0, hG_0] at hGr₅; norm_num at hGr₅
    have hr₅_ne1 : r₅ ≠ 1 := fun h1 ↦ by rw [h1] at hGr₅; linarith
    have hr₅_mem : r₅ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hr₅_icc.1 hr₅_ne0.symm, lt_of_le_of_ne hr₅_icc.2 hr₅_ne1⟩
    refine ⟨r₅, ⟨hr₅_mem, hGr₅⟩, ?_⟩
    intro r' ⟨hr'_mem, hGr'⟩
    exact hG_anti.injOn (Ioo_subset_Icc_self hr'_mem) (Ioo_subset_Icc_self hr₅_mem)
      (hGr'.trans hGr₅.symm)
  refine ⟨hM0_gt1, hex_unique, ?_⟩
  intro r₅ hr₅ hGr₅ r₆
  set F : ℂ → ℂ := reducedPolyAnalyticFun m f
  have hr₆_pos : 0 < r₆ := by
    let G₂ : ℝ → ℝ := fun x ↦
      M 0 ^ 2 * x + (M 0 ^ 3 - M 0) * Real.log (1 - x / M 0) -
        (∑ k ∈ Finset.Ico 1 m, M k * x ^ (2 * k + 1))
    have hG₂_deriv : ∀ x ∈ Icc (0 : ℝ) r₅, HasDerivAt G₂ (G x) x := by
      intro x hx
      have hx_lt_M₀ : x < M 0 := (hx.2.trans_lt hr₅.2).trans hM0_gt1
      have h1x_pos : 0 < 1 - x / M 0 := sub_pos.mpr ((div_lt_one hM0).mpr hx_lt_M₀)
      have h1 : HasDerivAt (fun t : ℝ ↦ M 0 ^ 2 * t) (M 0 ^ 2) x := by
        simpa using (hasDerivAt_id x).const_mul (M 0 ^ 2)
      have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t / M 0) (-(1 / M 0)) x := by
        have hd : HasDerivAt (fun t : ℝ ↦ t / M 0) (1 / M 0) x := by
          simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const (M 0)⁻¹
        convert (hasDerivAt_const x (1 : ℝ)).sub hd using 1
        ring
      have h3 : HasDerivAt (fun t : ℝ ↦ (M 0 ^ 3 - M 0) * Real.log (1 - t / M 0))
          ((M 0 ^ 3 - M 0) * ((-(1 / M 0)) / (1 - x / M 0))) x :=
        (h2.log h1x_pos.ne').const_mul _
      have hsum_d : HasDerivAt
          (fun t : ℝ ↦ ∑ k ∈ Finset.Ico 1 m, M k * t ^ (2 * k + 1))
          (∑ k ∈ Finset.Ico 1 m, M k * ((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k)) x := by
        have hterm : ∀ k ∈ Finset.Ico 1 m,
            HasDerivAt (fun t : ℝ ↦ M k * t ^ (2 * k + 1))
              (M k * ((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k)) x := by
          intro k _
          have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 * k + 1))
              (((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k)) x := by
            simpa using hasDerivAt_pow (2 * k + 1) x
          convert hpow.const_mul (M k) using 1
          ring
        convert HasDerivAt.sum hterm using 1
        ext t
        simp [Finset.sum_apply]
      convert (h1.add h3).sub hsum_d using 1
      dsimp [G]
      congr 1
      have hM0x_ne : M 0 - x ≠ 0 := sub_ne_zero.mpr hx_lt_M₀.ne'
      field_simp [hM0.ne', hM0x_ne, h1x_pos.ne']
      ring
    have hG₂_0 : G₂ 0 = 0 := by
      dsimp [G₂]
      have hs : ∑ k ∈ Finset.Ico 1 m, M k * (0 : ℝ) ^ (2 * k + 1) = 0 := by
        refine sum_eq_zero fun k _ ↦ ?_
        simp [zero_pow (by omega : 2 * k + 1 ≠ 0)]
      rw [hs]; simp
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope G₂ G hr₅.1
      (fun x hx ↦ (hG₂_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hG₂_deriv x (Ioo_subset_Icc_self hx))
    have hGξ_pos : 0 < G ξ := by
      rw [← hGr₅]
      exact hG_anti ⟨hξ_mem.1.le, hξ_mem.2.le.trans hr₅.2.le⟩ (Ioo_subset_Icc_self hr₅) hξ_mem.2
    rw [hG₂_0, sub_zero, sub_zero] at hξ_eq
    have hG₂_r₅ : G₂ r₅ = G ξ * r₅ := (div_eq_iff hr₅.1.ne').mp hξ_eq.symm
    have hpos : 0 < G₂ r₅ := hG₂_r₅ ▸ mul_pos hGξ_pos hr₅.1
    exact hpos
  have hinj : InjOn F (ball (0 : ℂ) r₅) := by
    intro z₁ hz₁ z₂ hz₂ hFeq
    by_contra hne
    rw [mem_ball, dist_zero_right] at hz₁ hz₂
    set r : ℝ := (max ‖z₁‖ ‖z₂‖ + r₅) / 2
    have hr_pos : 0 < r := by
      dsimp [r]; linarith [hr₅.1, le_max_left ‖z₁‖ ‖z₂‖, norm_nonneg z₁]
    have hr_lt_r₅ : r < r₅ := by dsimp [r]; linarith [max_lt hz₁ hz₂]
    have hr_lt1 : r < 1 := hr_lt_r₅.trans hr₅.2
    have hz₁_r : z₁ ∈ ball (0 : ℂ) r := by
      rw [mem_ball, dist_zero_right]; dsimp [r]; linarith [le_max_left ‖z₁‖ ‖z₂‖, max_lt hz₁ hz₂]
    have hz₂_r : z₂ ∈ ball (0 : ℂ) r := by
      rw [mem_ball, dist_zero_right]; dsimp [r]; linarith [le_max_right ‖z₁‖ ‖z₂‖, max_lt hz₁ hz₂]
    have hGr_pos : 0 < G r := by
      rw [← hGr₅]; exact hG_anti ⟨hr_pos.le, hr_lt1.le⟩ (Ioo_subset_Icc_self hr₅) hr_lt_r₅
    let R : ℂ → ℂ := reducedPolyAnalyticFun m (fun k ↦ if k = 0 then fun _ ↦ 0 else f k)
    have hR_diff : ∀ k ∈ Finset.range m,
        DifferentiableOn ℂ (if k = 0 then fun _ : ℂ ↦ (0 : ℂ) else f k) (ball (0 : ℂ) 1) := by
      intro k hk
      split_ifs
      · exact differentiableOn_const 0
      · exact hf k hk
    have hR_c1 : ContDiffOn ℝ 1 R (ball (0 : ℂ) r) :=
      (contDiffOn_reducedPolyAnalyticFun isOpen_ball hR_diff).mono (ball_subset_ball hr_lt1.le)
    have hR_wirt_bound : ∀ z ∈ ball (0 : ℂ) r,
        ‖TauCeti.wirtingerDeriv R z 1‖ + ‖TauCeti.conjWirtingerDeriv R z 1‖ ≤
          ∑ k ∈ Finset.Ico 1 m, M k * ((2 * k + 1 : ℕ) : ℝ) * r ^ (2 * k) := by
      intro z hz
      rw [mem_ball, dist_zero_right] at hz
      have hz1 : z ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball, dist_zero_right]; exact hz.trans hr_lt1
      have hRw : ∀ k ∈ Finset.range m,
          DifferentiableAt ℂ (if k = 0 then fun _ : ℂ ↦ (0 : ℂ) else f k) z := fun k hk ↦
        (hR_diff k hk).differentiableAt (isOpen_ball.mem_nhds hz1)
      have hRz_le :
          ‖TauCeti.wirtingerDeriv R z 1‖ ≤
            ∑ k ∈ Finset.Ico 1 m, M k * ((k + 1 : ℕ) : ℝ) * r ^ (2 * k) := by
        dsimp [R]
        rw [wirtingerDeriv_reducedPolyAnalyticFun hRw, Finset.range_eq_Ico,
          Finset.sum_eq_sum_Ico_succ_bot hm]
        simp only [pow_zero, Nat.cast_zero, zero_mul, ↓reduceIte, deriv_const,
          mul_zero, add_zero, zero_add]
        refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk_ne : k ≠ 0 := by omega
        simp only [hk_ne, ↓reduceIte]
        have hfk := hfk_bound k hk z hz1
        have hdfk := hfk'_bound k hk z hz1
        rw [norm_mul, norm_pow, Complex.norm_conj]
        have hinner :
            ‖(k : ℂ) * z ^ (k - 1) * f k z + z ^ k * deriv (f k) z‖ ≤
              M k * ((k + 1 : ℕ) : ℝ) * r ^ k := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
          have hpow_eq : r ^ (k - 1) * r = r ^ k := by
            conv_rhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
          have hterm1 : (k : ℝ) * ‖z‖ ^ (k - 1) * ‖f k z‖ ≤ (k : ℝ) * M k * r ^ k := by
            calc
              (k : ℝ) * ‖z‖ ^ (k - 1) * ‖f k z‖
                ≤ (k : ℝ) * r ^ (k - 1) * (M k * r) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (norm_nonneg _) hz.le _) (Nat.cast_nonneg k))
                    (hfk.trans (mul_le_mul_of_nonneg_left hz.le (hMk k hk)))
                    (norm_nonneg _) (by positivity)
              _ = (k : ℝ) * M k * (r ^ (k - 1) * r) := by ring
              _ = (k : ℝ) * M k * r ^ k := by rw [hpow_eq]
          have hterm2 : ‖z‖ ^ k * ‖deriv (f k) z‖ ≤ M k * r ^ k := by
            calc
              ‖z‖ ^ k * ‖deriv (f k) z‖
                ≤ r ^ k * M k :=
                  mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz.le _) hdfk
                    (norm_nonneg _) (pow_nonneg hr_pos.le k)
              _ = M k * r ^ k := mul_comm _ _
          push_cast; linarith
        calc
          ‖z‖ ^ k * ‖(k : ℂ) * z ^ (k - 1) * f k z + z ^ k * deriv (f k) z‖
            ≤ r ^ k * (M k * ((k + 1 : ℕ) : ℝ) * r ^ k) :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz.le _) hinner
                (norm_nonneg _) (pow_nonneg hr_pos.le k)
          _ = M k * ((k + 1 : ℕ) : ℝ) * (r ^ k * r ^ k) := by ring
          _ = M k * ((k + 1 : ℕ) : ℝ) * r ^ (2 * k) := by
              rw [← pow_add, show k + k = 2 * k by omega]
      have hRzb_le :
          ‖TauCeti.conjWirtingerDeriv R z 1‖ ≤
            ∑ k ∈ Finset.Ico 1 m, M k * (k : ℝ) * r ^ (2 * k) := by
        dsimp [R]
        rw [conjWirtingerDeriv_reducedPolyAnalyticFun hRw]
        refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hk_ne : k ≠ 0 := by omega
        simp only [hk_ne, ↓reduceIte]
        have hfk := hfk_bound k hk z hz1
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow,
          Complex.norm_conj]
        have hpow_eq : r ^ (k - 1) * r ^ k * r = r ^ (2 * k) := by
          have h1 : r ^ (k - 1) * r = r ^ k := by
            conv_rhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
          calc
            r ^ (k - 1) * r ^ k * r = (r ^ (k - 1) * r) * r ^ k := by ring
            _ = r ^ k * r ^ k := by rw [h1]
            _ = r ^ (2 * k) := by rw [← pow_add, show k + k = 2 * k by omega]
        calc
          (k : ℝ) * ‖z‖ ^ (k - 1) * (‖z‖ ^ k * ‖f k z‖)
            ≤ (k : ℝ) * r ^ (k - 1) * (r ^ k * (M k * r)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) hz.le _) (Nat.cast_nonneg k))
                (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz.le _)
                  (hfk.trans (mul_le_mul_of_nonneg_left hz.le (hMk k hk)))
                  (by positivity) (by positivity))
                (by positivity) (by positivity)
          _ = M k * (k : ℝ) * (r ^ (k - 1) * r ^ k * r) := by ring
          _ = M k * (k : ℝ) * r ^ (2 * k) := by rw [hpow_eq]
      have hsum_split :
          ∑ k ∈ Finset.Ico 1 m, M k * ((2 * k + 1 : ℕ) : ℝ) * r ^ (2 * k) =
          (∑ k ∈ Finset.Ico 1 m, M k * ((k + 1 : ℕ) : ℝ) * r ^ (2 * k)) +
            (∑ k ∈ Finset.Ico 1 m, M k * (k : ℝ) * r ^ (2 * k)) := by
        rw [← Finset.sum_add_distrib]
        refine sum_congr rfl fun k _ ↦ ?_
        push_cast; ring
      linarith
    have hR_lip :
        ‖R z₂ - R z₁‖ ≤
          (∑ k ∈ Finset.Ico 1 m, M k * ((2 * k + 1 : ℕ) : ℝ) * r ^ (2 * k)) * ‖z₂ - z₁‖ := by
      rw [sub_eq_intervalIntegral_wirtinger hR_c1 hz₁_r hz₂_r]
      set K : ℝ := ∑ k ∈ Finset.Ico 1 m, M k * ((2 * k + 1 : ℕ) : ℝ) * r ^ (2 * k)
      have hcont_seg : ContinuousOn
          (fun t : ℝ ↦
            (z₂ - z₁) * TauCeti.wirtingerDeriv R (z₁ + (t : ℂ) * (z₂ - z₁)) 1 +
              conj (z₂ - z₁) * TauCeti.conjWirtingerDeriv R (z₁ + (t : ℂ) * (z₂ - z₁)) 1)
          (Set.uIcc (0 : ℝ) 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        have hfderiv_cont : ContinuousOn (fun w : ℂ ↦ fderiv ℝ R w) (ball (0 : ℂ) r) :=
          hR_c1.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
        have hγ_cont : Continuous fun s : ℝ ↦ z₁ + (s : ℂ) * (z₂ - z₁) := by fun_prop
        have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, z₁ + (s : ℂ) * (z₂ - z₁) ∈ ball (0 : ℂ) r := by
          intro s hs
          have hconv := (convex_ball (0 : ℂ) r) hz₁_r hz₂_r
            (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
          convert hconv using 1
          simp only [Complex.real_smul]; push_cast; ring
        have hc := hfderiv_cont.comp hγ_cont.continuousOn hγ_mem
        have h1 : ContinuousOn
            (fun s : ℝ ↦ TauCeti.wirtingerDeriv R (z₁ + (s : ℂ) * (z₂ - z₁)) 1) (Icc 0 1) := by
          simp only [TauCeti.wirtingerDeriv_apply]
          exact ((hc.clm_apply continuousOn_const).sub
            ((hc.clm_apply continuousOn_const).const_smul I)).const_smul (2 : ℂ)⁻¹
        have h2 : ContinuousOn
            (fun s : ℝ ↦ TauCeti.conjWirtingerDeriv R (z₁ + (s : ℂ) * (z₂ - z₁)) 1) (Icc 0 1) := by
          simp only [TauCeti.conjWirtingerDeriv_apply]
          exact ((hc.clm_apply continuousOn_const).add
            ((hc.clm_apply continuousOn_const).const_smul I)).const_smul (2 : ℂ)⁻¹
        exact (continuousOn_const.mul h1).add (continuousOn_const.mul h2)
      refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
      have hconst_int :
          IntervalIntegrable (fun _ : ℝ ↦ K * ‖z₂ - z₁‖) MeasureTheory.volume 0 1 :=
        intervalIntegrable_const
      calc
        ∫ t in (0 : ℝ)..1,
            ‖(z₂ - z₁) * TauCeti.wirtingerDeriv R (z₁ + (t : ℂ) * (z₂ - z₁)) 1 +
              conj (z₂ - z₁) * TauCeti.conjWirtingerDeriv R (z₁ + (t : ℂ) * (z₂ - z₁)) 1‖
          ≤ ∫ _ in (0 : ℝ)..1, K * ‖z₂ - z₁‖ := by
            refine intervalIntegral.integral_mono_on zero_le_one hcont_seg.norm.intervalIntegrable
              hconst_int fun t ht ↦ ?_
            have hmem : z₁ + (t : ℂ) * (z₂ - z₁) ∈ ball (0 : ℂ) r := by
              have hconv := (convex_ball (0 : ℂ) r) hz₁_r hz₂_r
                (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
              convert hconv using 1
              simp only [Complex.real_smul]; push_cast; ring
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, Complex.norm_conj]
            have hsum := hR_wirt_bound _ hmem
            nlinarith [norm_nonneg (z₂ - z₁),
              norm_nonneg (TauCeti.wirtingerDeriv R (z₁ + (t : ℂ) * (z₂ - z₁)) 1),
              norm_nonneg (TauCeti.conjWirtingerDeriv R (z₁ + (t : ℂ) * (z₂ - z₁)) 1)]
        _ = K * ‖z₂ - z₁‖ := by simp
    have hf0_low := lem_schwarz_pick_deriv_lower_bound (hf 0 h0_mem) hf0'_0 hM0_gt1 hf0'_bound
      ⟨hr_pos, hr_lt1⟩ hz₁_r hz₂_r
    have hF_split : ∀ w : ℂ, F w = f 0 w + R w := by
      intro w
      dsimp [F, R]
      rw [reducedPolyAnalyticFun_def, reducedPolyAnalyticFun_def, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot hm, Finset.sum_eq_sum_Ico_succ_bot hm]
      simp only [pow_zero, one_mul, ↓reduceIte, zero_add]
      congr 1
      refine sum_congr rfl fun k hk ↦ ?_
      have hk_ne : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
      simp [hk_ne]
    have htri : ‖f 0 z₂ - f 0 z₁‖ ≤ ‖F z₂ - F z₁‖ + ‖R z₂ - R z₁‖ := by
      have := norm_add_le (F z₂ - F z₁) (-(R z₂ - R z₁))
      rw [norm_neg] at this
      convert this using 2
      rw [hF_split z₂, hF_split z₁]; ring
    have hnorm_pos : 0 < ‖z₂ - z₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
    have hprod_pos : 0 < G r * ‖z₂ - z₁‖ := mul_pos hGr_pos hnorm_pos
    have hG_mul : G r * ‖z₂ - z₁‖ =
        M 0 * ((1 - M 0 * r) / (M 0 - r)) * ‖z₂ - z₁‖ -
          (∑ k ∈ Finset.Ico 1 m, M k * ((2 * k + 1 : ℕ) : ℝ) * r ^ (2 * k)) * ‖z₂ - z₁‖ := by
      dsimp [G]; ring
    rw [hFeq, sub_self, norm_zero] at htri
    linarith
  have hF_cont : ContinuousOn F (closedBall (0 : ℂ) r₅) :=
    ((contDiffOn_reducedPolyAnalyticFun isOpen_ball hf).continuousOn).mono
      (closedBall_subset_ball hr₅.2)
  have hF0 : F 0 = 0 := (reducedPolyAnalyticFun_zero hm f).trans (hfk0 0 h0_mem)
  have hbnd : ∀ z ∈ sphere (0 : ℂ) r₅, r₆ ≤ ‖F z‖ := by
    intro z hz
    have hz_norm : ‖z‖ = r₅ := mem_sphere_zero_iff_norm.mp hz
    have hz1 : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, hz_norm]; exact hr₅.2
    have hf0_low : M 0 ^ 2 * r₅ + (M 0 ^ 3 - M 0) * Real.log (1 - r₅ / M 0) ≤ ‖f 0 z‖ :=
      lem_schwarz_pick_radial_lower_bound (hf 0 h0_mem) (hfk0 0 h0_mem) hf0'_0 hM0_gt1 hf0'_bound
        hr₅ hz
    have htail_up :
        ‖∑ k ∈ Finset.Ico 1 m, ((‖z‖ ^ 2 : ℝ) : ℂ) ^ k * f k z‖ ≤
          ∑ k ∈ Finset.Ico 1 m, M k * r₅ ^ (2 * k + 1) := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
      have hfk := hfk_bound k hk z hz1
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ‖z‖), hz_norm,
        ← pow_mul]
      calc
        r₅ ^ (2 * k) * ‖f k z‖ ≤ r₅ ^ (2 * k) * (M k * r₅) :=
          mul_le_mul_of_nonneg_left (by rwa [hz_norm] at hfk) (pow_nonneg hr₅.1.le _)
        _ = M k * (r₅ ^ (2 * k) * r₅) := by ring
        _ = M k * r₅ ^ (2 * k + 1) := by rw [← pow_succ]
    have hF_split : F z = f 0 z + ∑ k ∈ Finset.Ico 1 m, ((‖z‖ ^ 2 : ℝ) : ℂ) ^ k * f k z := by
      dsimp [F]
      rw [reducedPolyAnalyticFun_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
      simp only [pow_zero, one_mul]
    have htri : ‖f 0 z‖ ≤ ‖F z‖ + ‖∑ k ∈ Finset.Ico 1 m, ((‖z‖ ^ 2 : ℝ) : ℂ) ^ k * f k z‖ := by
      have := norm_add_le (F z) (-∑ k ∈ Finset.Ico 1 m, ((‖z‖ ^ 2 : ℝ) : ℂ) ^ k * f k z)
      rw [norm_neg] at this
      convert this using 2
      rw [hF_split]; ring
    dsimp [r₆]
    linarith
  have hcontain : ball (0 : ℂ) r₆ ⊆ F '' ball (0 : ℂ) r₅ :=
    ball_subset_image_ball_of_injOn hr₅.1 hF_cont hinj hF0 hbnd
  have hschlicht : Complex.IsSchlichtDisk F 0 r₆ := by
    simpa only [hF0, sub_zero] using
      Complex.isSchlichtDisk_of_continuousOn_of_injOn_subdisc hr₅.1 hr₅.2.le hr₆_pos
        hF_cont hinj (fun z hz ↦ by simpa only [hF0, sub_zero] using hbnd z hz)
  exact ⟨hr₆_pos, hinj, hcontain, hschlicht⟩

/-- Sharpness of the univalence radius `r_5` and schlicht-disk radius `r_6` for derivative-bounded
reduced poly-analytic functions: for any `m ≥ 1`, `M_0 > 1`, and `M_k ≥ 0`, the extremal reduced
poly-analytic function
`G_4(z) = M_0^2 z + (M_0^3 - M_0) log(1 - z / M_0) - ∑_{k=1}^{m-1} |z|^{2k} M_k z`
has holomorphic components on `ball 0 1` satisfying `G_{4,z}(0) = 1`, `f_k(0) = 0`,
`|f_0'(z)| < M_0`, and `|f_k'(z)| ≤ M_k`, fails to be injective on `ball 0 r` for every
`r ∈ (r_5, 1]`, and its image `G_4 '' ball 0 r_5` contains no strictly larger disk `ball 0 R`
(`R > r_6`). -/
theorem theorem_3_4_reducedPolyAnalytic_landau_sharp {m : ℕ} (hm : 1 ≤ m) {M : ℕ → ℝ}
    (hM0 : 1 < M 0) (hMk : ∀ k ∈ Finset.Ico 1 m, 0 ≤ M k) :
    let f : ℕ → ℂ → ℂ := fun k z ↦
      if k = 0 then extremalLogComponent (M 0) z else -((M k : ℂ) * z)
    (∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1)) ∧
      TauCeti.wirtingerDeriv (reducedPolyAnalyticFun m f) 0 1 = 1 ∧
      (∀ k ∈ Finset.range m, f k 0 = 0) ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖deriv (f 0) z‖ < M 0) ∧
      (∀ k ∈ Finset.Ico 1 m, ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (f k) z‖ ≤ M k) ∧
      (∀ r₅ ∈ Ioo (0 : ℝ) 1,
        M 0 * ((1 - M 0 * r₅) / (M 0 - r₅)) -
          (∑ k ∈ Finset.Ico 1 m, M k * ((2 * k + 1 : ℕ) : ℝ) * r₅ ^ (2 * k)) = 0 →
        let r₆ : ℝ :=
          M 0 ^ 2 * r₅ + (M 0 ^ 3 - M 0) * Real.log (1 - r₅ / M 0) -
            (∑ k ∈ Finset.Ico 1 m, M k * r₅ ^ (2 * k + 1))
        (∀ r ∈ Ioc r₅ 1, ¬ InjOn (reducedPolyAnalyticFun m f) (ball (0 : ℂ) r)) ∧
          (∀ R : ℝ, r₆ < R →
            ¬ (ball (0 : ℂ) R ⊆ reducedPolyAnalyticFun m f '' ball (0 : ℂ) r₅))) := by
  intro f
  obtain ⟨hdiff0, hf0_0, hf0'_0, hf0'_bound, hf0_real⟩ := extremalLogComponent_properties hM0
  have hM0_pos : 0 < M 0 := zero_lt_one.trans hM0
  have hf_diff : ∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1) := by
    intro k _
    dsimp [f]
    split_ifs with hk0
    · exact hdiff0
    · fun_prop
  have hf0_eq : f 0 = extremalLogComponent (M 0) := by ext z; simp [f]
  have hFz0 : TauCeti.wirtingerDeriv (reducedPolyAnalyticFun m f) 0 1 = 1 := by
    rw [wirtingerDeriv_reducedPolyAnalyticFun_zero hm (fun k hk ↦
      (hf_diff k hk).differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))),
      hf0_eq, hf0'_0]
  have hfk0 : ∀ k ∈ Finset.range m, f k 0 = 0 := by
    intro k _
    dsimp [f]
    split_ifs with hk0
    · exact hf0_0
    · simp
  have hfk'_bound : ∀ k ∈ Finset.Ico 1 m, ∀ z ∈ ball (0 : ℂ) 1, ‖deriv (f k) z‖ ≤ M k := by
    intro k hk z _
    have hk_ne : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
    have hfk_eq : f k = fun w : ℂ ↦ -((M k : ℂ) * w) := by ext w; simp [f, hk_ne]
    have hd : HasDerivAt (fun w : ℂ ↦ -((M k : ℂ) * w)) (-(M k : ℂ)) z := by
      have hd1 : HasDerivAt (fun w : ℂ ↦ (M k : ℂ) * w) (M k : ℂ) z := by
        simpa using (hasDerivAt_id z).const_mul (M k : ℂ)
      exact hd1.neg
    rw [hfk_eq, hd.deriv, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hMk k hk)]
  refine ⟨hf_diff, hFz0, hfk0, by rw [hf0_eq]; exact hf0'_bound, hfk'_bound, ?_⟩
  intro r₅ hr₅ hGr₅ r₆
  let G : ℝ → ℝ := fun x ↦
    M 0 * ((1 - M 0 * x) / (M 0 - x)) -
      (∑ k ∈ Finset.Ico 1 m, M k * ((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k))
  let G₂ : ℝ → ℝ := fun x ↦
    M 0 ^ 2 * x + (M 0 ^ 3 - M 0) * Real.log (1 - x / M 0) -
      (∑ k ∈ Finset.Ico 1 m, M k * x ^ (2 * k + 1))
  have hG_anti : StrictAntiOn G (Icc (0 : ℝ) 1) := by
    intro x₁ hx₁ x₂ hx₂ hx₁₂
    dsimp [G]
    have hM0x₁ : 0 < M 0 - x₁ := by linarith [hx₁.2]
    have hM0x₂ : 0 < M 0 - x₂ := by linarith [hx₂.2]
    have hfirst_lt :
        M 0 * ((1 - M 0 * x₂) / (M 0 - x₂)) < M 0 * ((1 - M 0 * x₁) / (M 0 - x₁)) := by
      rw [mul_div_assoc', mul_div_assoc', div_lt_div_iff₀ hM0x₂ hM0x₁]
      have hid :
          M 0 * (1 - M 0 * x₂) * (M 0 - x₁) - M 0 * (1 - M 0 * x₁) * (M 0 - x₂) =
            -(M 0 * (M 0 ^ 2 - 1) * (x₂ - x₁)) := by ring
      have hM0_sq : 0 < M 0 ^ 2 - 1 := by nlinarith
      have : 0 < M 0 * (M 0 ^ 2 - 1) * (x₂ - x₁) := by positivity
      linarith
    have hsum_le :
        (∑ k ∈ Finset.Ico 1 m, M k * ((2 * k + 1 : ℕ) : ℝ) * x₁ ^ (2 * k)) ≤
        (∑ k ∈ Finset.Ico 1 m, M k * ((2 * k + 1 : ℕ) : ℝ) * x₂ ^ (2 * k)) :=
      sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hx₁.1 hx₁₂.le _) (mul_nonneg (hMk k hk) (by positivity))
    linarith
  have hG₂_deriv : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivAt G₂ (G x) x := by
    intro x hx
    have hx_lt_M₀ : x < M 0 := hx.2.trans_lt hM0
    have h1x_pos : 0 < 1 - x / M 0 := sub_pos.mpr ((div_lt_one hM0_pos).mpr hx_lt_M₀)
    have h1 : HasDerivAt (fun t : ℝ ↦ M 0 ^ 2 * t) (M 0 ^ 2) x := by
      simpa using (hasDerivAt_id x).const_mul (M 0 ^ 2)
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t / M 0) (-(1 / M 0)) x := by
      have hd : HasDerivAt (fun t : ℝ ↦ t / M 0) (1 / M 0) x := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const (M 0)⁻¹
      convert (hasDerivAt_const x (1 : ℝ)).sub hd using 1
      ring
    have h3 : HasDerivAt (fun t : ℝ ↦ (M 0 ^ 3 - M 0) * Real.log (1 - t / M 0))
        ((M 0 ^ 3 - M 0) * ((-(1 / M 0)) / (1 - x / M 0))) x :=
      (h2.log h1x_pos.ne').const_mul _
    have hsum_d : HasDerivAt
        (fun t : ℝ ↦ ∑ k ∈ Finset.Ico 1 m, M k * t ^ (2 * k + 1))
        (∑ k ∈ Finset.Ico 1 m, M k * ((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k)) x := by
      have hterm : ∀ k ∈ Finset.Ico 1 m,
          HasDerivAt (fun t : ℝ ↦ M k * t ^ (2 * k + 1))
            (M k * ((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k)) x := by
        intro k _
        have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 * k + 1))
            (((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k)) x := by
          simpa using hasDerivAt_pow (2 * k + 1) x
        convert hpow.const_mul (M k) using 1
        ring
      convert HasDerivAt.sum hterm using 1
      ext t
      simp [Finset.sum_apply]
    convert (h1.add h3).sub hsum_d using 1
    dsimp [G]
    congr 1
    have hM0x_ne : M 0 - x ≠ 0 := sub_ne_zero.mpr hx_lt_M₀.ne'
    field_simp [hM0_pos.ne', hM0x_ne, h1x_pos.ne']
    ring
  have hG₂_cont : ContinuousOn G₂ (Icc (0 : ℝ) 1) := fun x hx ↦
    (hG₂_deriv x hx).continuousAt.continuousWithinAt
  have hG₂_0 : G₂ 0 = 0 := by
    dsimp [G₂]
    have hs : ∑ k ∈ Finset.Ico 1 m, M k * (0 : ℝ) ^ (2 * k + 1) = 0 := by
      refine sum_eq_zero fun k _ ↦ ?_
      simp [zero_pow (by omega : 2 * k + 1 ≠ 0)]
    rw [hs]; simp
  have hG₂_r₅ : G₂ r₅ = r₆ := rfl
  have hG₂_strictMono : StrictMonoOn G₂ (Icc (0 : ℝ) r₅) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 r₅)
      (hG₂_cont.mono (Icc_subset_Icc_right hr₅.2.le)) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hG₂_deriv x (Icc_subset_Icc_right hr₅.2.le (Ioo_subset_Icc_self hx))).deriv, ← hGr₅]
    exact hG_anti ⟨hx.1.le, hx.2.le.trans hr₅.2.le⟩ (Ioo_subset_Icc_self hr₅) hx.2
  have hG₂_strictAnti : StrictAntiOn G₂ (Icc r₅ 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc r₅ 1)
      (hG₂_cont.mono (Icc_subset_Icc_left hr₅.1.le)) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hG₂_deriv x (Icc_subset_Icc_left hr₅.1.le (Ioo_subset_Icc_self hx))).deriv, ← hGr₅]
    exact hG_anti (Ioo_subset_Icc_self hr₅) ⟨hr₅.1.le.trans hx.1.le, hx.2.le⟩ hx.1
  have hF_real : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
      reducedPolyAnalyticFun m f (x : ℂ) = ((G₂ x : ℝ) : ℂ) := by
    intro x hx0 hx1
    rw [reducedPolyAnalyticFun_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
    simp only [pow_zero, one_mul, hf0_eq, hf0_real x hx0 hx1, Complex.norm_real,
      Real.norm_of_nonneg hx0]
    have hsum_cast :
        ∑ k ∈ Finset.Ico 1 m, (((x ^ 2 : ℝ) : ℂ) ^ k * f k (x : ℂ)) =
          -((∑ k ∈ Finset.Ico 1 m, M k * x ^ (2 * k + 1) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]
      refine sum_congr rfl fun k hk ↦ ?_
      have hk_ne : k ≠ 0 := by have := (Finset.mem_Ico.mp hk).1; omega
      simp only [f, hk_ne, ↓reduceIte]
      push_cast
      rw [← pow_mul, mul_neg, ← mul_assoc, mul_comm _ (M k : ℂ), mul_assoc, ← pow_succ]
    rw [hsum_cast]
    dsimp [G₂]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · intro r hr hinj
    set x₁ : ℝ := (r₅ + r) / 2
    have hx₁_gt_r₅ : r₅ < x₁ := by dsimp [x₁]; linarith [hr.1]
    have hx₁_lt_r : x₁ < r := by dsimp [x₁]; linarith [hr.1]
    have hx₁_lt1 : x₁ < 1 := hx₁_lt_r.trans_le hr.2
    have hG₂_x₁_lt : G₂ x₁ < G₂ r₅ :=
      hG₂_strictAnti ⟨le_rfl, hr₅.2.le⟩ ⟨hx₁_gt_r₅.le, hx₁_lt1.le⟩ hx₁_gt_r₅
    have hr₆_pos : 0 < G₂ r₅ := by
      rw [← hG₂_0]
      exact hG₂_strictMono ⟨le_rfl, hr₅.1.le⟩ ⟨hr₅.1.le, le_rfl⟩ hr₅.1
    by_cases hsign : 0 ≤ G₂ x₁
    · obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ := intermediate_value_Icc hr₅.1.le
        (hG₂_cont.mono (Icc_subset_Icc_right hr₅.2.le))
        ⟨by rw [hG₂_0]; exact hsign, hG₂_x₁_lt.le⟩
      have hx₂_ne_r₅ : x₂ ≠ r₅ := fun h ↦ by rw [h] at hx₂_eq; linarith
      have hx₂_lt_r : x₂ < r := lt_of_le_of_ne hx₂_mem.2 hx₂_ne_r₅ |>.trans hr.1
      have hz₁_mem : (x₁ : ℂ) ∈ ball (0 : ℂ) r := by
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by linarith [hr₅.1])]
        exact hx₁_lt_r
      have hz₂_mem : (x₂ : ℂ) ∈ ball (0 : ℂ) r := by
        rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx₂_mem.1]
        exact hx₂_lt_r
      have hFeq : reducedPolyAnalyticFun m f (x₂ : ℂ) = reducedPolyAnalyticFun m f (x₁ : ℂ) := by
        rw [hF_real x₂ hx₂_mem.1 (hx₂_mem.2.trans hr₅.2.le),
          hF_real x₁ (by linarith [hr₅.1]) hx₁_lt1.le, hx₂_eq]
      have hxeq := Complex.ofReal_injective (hinj hz₂_mem hz₁_mem hFeq)
      linarith [hx₂_mem.2]
    · push Not at hsign
      obtain ⟨x₁', hx₁'_mem, hx₁'_eq⟩ := intermediate_value_Icc' hx₁_gt_r₅.le
        (hG₂_cont.mono (Icc_subset_Icc (hr₅.1.le) hx₁_lt1.le))
        ⟨hsign.le, hr₆_pos.le⟩
      have hx₁'_lt_r : x₁' < r := hx₁'_mem.2.trans_lt hx₁_lt_r
      have hz₀_mem : (0 : ℂ) ∈ ball (0 : ℂ) r := mem_ball_self (hr₅.1.trans hr.1)
      have hz₁'_mem : (x₁' : ℂ) ∈ ball (0 : ℂ) r := by
        rw [mem_ball, dist_zero_right, Complex.norm_real,
          Real.norm_of_nonneg (hr₅.1.le.trans hx₁'_mem.1)]
        exact hx₁'_lt_r
      have hFeq : reducedPolyAnalyticFun m f (0 : ℂ) = reducedPolyAnalyticFun m f (x₁' : ℂ) := by
        have h0_cast : ((0 : ℝ) : ℂ) = 0 := Complex.ofReal_zero
        rw [← h0_cast, hF_real 0 le_rfl zero_le_one,
          hF_real x₁' (hr₅.1.le.trans hx₁'_mem.1) (hx₁'_mem.2.trans hx₁_lt1.le), hG₂_0, hx₁'_eq]
      have hxeq := Complex.ofReal_injective (hinj hz₀_mem hz₁'_mem hFeq)
      linarith [hr₅.1, hx₁'_mem.1]
  · intro R hR hsub
    have hr₆_pos : 0 < r₆ := by
      rw [← hG₂_r₅, ← hG₂_0]
      exact hG₂_strictMono ⟨le_rfl, hr₅.1.le⟩ ⟨hr₅.1.le, le_rfl⟩ hr₅.1
    have hinj : InjOn (reducedPolyAnalyticFun m f) (ball (0 : ℂ) r₅) := by
      obtain ⟨_, _, hres⟩ := theorem_3_4_reducedPolyAnalytic_landau hm hM0_pos hMk hf_diff hFz0
        hfk0 (by rw [hf0_eq]; exact hf0'_bound) hfk'_bound
      exact (hres r₅ hr₅ hGr₅).2.1
    have hcont : ContinuousOn (reducedPolyAnalyticFun m f) (ball (0 : ℂ) r₅) :=
      (contDiffOn_reducedPolyAnalyticFun isOpen_ball hf_diff).continuousOn.mono
        (ball_subset_ball hr₅.2.le)
    have hr₆_mem_R : ((r₆ : ℝ) : ℂ) ∈ ball (0 : ℂ) R := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hr₆_pos.le]
      exact hR
    obtain ⟨z₀, hz₀_mem, hFz₀⟩ := hsub hr₆_mem_R
    rw [mem_ball, dist_zero_right] at hz₀_mem
    set ε : ℝ := (r₅ - ‖z₀‖) / 2
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    have hball_sub : ball z₀ ε ⊆ ball (0 : ℂ) r₅ := by
      intro w hw
      rw [mem_ball, dist_eq_norm] at hw
      rw [mem_ball, dist_zero_right]
      have htri : ‖w‖ ≤ ‖z₀‖ + ‖w - z₀‖ := norm_le_insert' w z₀
      dsimp [ε] at hw
      linarith
    have hopen : IsOpen (reducedPolyAnalyticFun m f '' ball z₀ ε) :=
      (isOpen_ball (x := z₀) (ε := ε)).image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
        (hcont.mono hball_sub) (hinj.mono hball_sub) rfl
    have hr₆_img : ((r₆ : ℝ) : ℂ) ∈ reducedPolyAnalyticFun m f '' ball z₀ ε :=
      ⟨z₀, mem_ball_self hε_pos, hFz₀⟩
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hopen _ hr₆_img
    have hG₂_cont_at : ContinuousAt G₂ r₅ :=
      hG₂_cont.continuousAt (Icc_mem_nhds hr₅.1 hr₅.2)
    obtain ⟨η, hη_pos, hη_spec⟩ := Metric.continuousAt_iff.mp hG₂_cont_at δ hδ_pos
    set d : ℝ := min (ε / 2) (η / 2)
    have hd_pos : 0 < d := lt_min (half_pos hε_pos) (half_pos hη_pos)
    set x : ℝ := r₅ - d
    have hx_nonneg : 0 ≤ x := by
      have : d ≤ ε / 2 := min_le_left _ _
      dsimp [x, ε] at this ⊢
      linarith [norm_nonneg z₀]
    have hx_lt_r₅ : x < r₅ := by dsimp [x]; linarith
    have hx_le1 : x ≤ 1 := hx_lt_r₅.le.trans hr₅.2.le
    have hdist_x : dist x r₅ < η := by
      rw [Real.dist_eq, abs_of_neg (by dsimp [x]; linarith)]
      have : d ≤ η / 2 := min_le_right _ _
      dsimp [x]
      linarith
    have hdist_G₂ : dist (G₂ x) r₆ < δ := by
      rw [← hG₂_r₅]
      exact hη_spec hdist_x
    have hGx_mem : ((G₂ x : ℝ) : ℂ) ∈ ball ((r₆ : ℝ) : ℂ) δ := by
      rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]
      exact hdist_G₂
    obtain ⟨z₁, hz₁_ball, hFz₁⟩ := hδ_sub hGx_mem
    have hFx_eq : reducedPolyAnalyticFun m f (x : ℂ) = ((G₂ x : ℝ) : ℂ) :=
      hF_real x hx_nonneg hx_le1
    have hx_mem_r₅ : (x : ℂ) ∈ ball (0 : ℂ) r₅ := by
      rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hx_nonneg]
      exact hx_lt_r₅
    have hz₁_eq : z₁ = (x : ℂ) :=
      hinj (hball_sub hz₁_ball) hx_mem_r₅ (hFz₁.trans hFx_eq.symm)
    rw [hz₁_eq, mem_ball, dist_eq_norm] at hz₁_ball
    have htri_x : x ≤ ‖z₀‖ + ‖(x : ℂ) - z₀‖ := by
      have h1 : ‖(x : ℂ)‖ ≤ ‖z₀‖ + ‖(x : ℂ) - z₀‖ := norm_le_insert' (x : ℂ) z₀
      rwa [Complex.norm_real, Real.norm_of_nonneg hx_nonneg] at h1
    have hd_le_ε : d ≤ ε / 2 := min_le_left _ _
    dsimp [x, ε] at *
    linarith [hz₁_ball]


end Papers.arxiv_2508_17020

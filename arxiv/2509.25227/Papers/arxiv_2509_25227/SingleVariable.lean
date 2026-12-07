module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Himmel, "Homogeneity",
   arXiv:2509.25227 (v2), https://arxiv.org/abs/2509.25227. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2509_25227.Defs
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Convex.AffineOn
import TauCeti.Analysis.Convex.Midpoint

/-!
# Homogeneity Functions of Only One Variable

This module formalizes Theorems 1–5 in Section 5 of Martin Himmel, *Homogeneity*
(`arXiv:2509.25227v2`), characterizing continuous and differentiable generators `f` whose
multiplicative, additive, exponential, or logarithmic homogeneity function is independent of one of
its two variables `x` or `t`. Regularity-free Cauchy reductions (Remark 13) are formalized in
`Papers.arxiv_2509_25227.SingleVariableCauchy`.

## Main declarations

* `Papers.arxiv_2509_25227.mulHom_logDeriv_eq_of_indep_x`,
  `Papers.arxiv_2509_25227.mulHom_indep_x_iff_rpow_of_differentiableOn`,
  `Papers.arxiv_2509_25227.mulHom_indep_x_iff_rpow_on_Ioi_of_differentiableOn`,
  `Papers.arxiv_2509_25227.mulHom_indep_t_iff_derivWithin_zero`,
  `Papers.arxiv_2509_25227.mulHom_indep_t_iff_isConst`,
  `Papers.arxiv_2509_25227.mulHom_indep_t_iff_isConst_on_Ioi`:
  multiplicative homogeneity independent of `x` (power laws `C * x ^ k`) or `t` (constants) in the
  differentiable and regularity-free settings.
* `Papers.arxiv_2509_25227.mulHom_indep_x_iff_rpow_of_continuousOn`,
  `Papers.arxiv_2509_25227.mulHom_indep_x_iff_rpow_on_Ioi_of_continuousOn`:
  continuous multiplicative homogeneity independent of `x` iff `f` is a power law.
* `Papers.arxiv_2509_25227.addHom_indep_x_iff_derivWithin_periodic`,
  `Papers.arxiv_2509_25227.addHom_indep_x_iff_affine`,
  `Papers.arxiv_2509_25227.addHom_indep_t_iff_isConst`:
  differentiable additive homogeneity independent of `x` (shift-invariant derivative / affine `f`)
  or `t` (constants).
* `Papers.arxiv_2509_25227.expHom_indep_x_iff_exp_mul_derivWithin`,
  `Papers.arxiv_2509_25227.expHom_indep_x_iff_exp_linear`,
  `Papers.arxiv_2509_25227.expHom_indep_t_iff_derivWithin_zero`,
  `Papers.arxiv_2509_25227.expHom_indep_t_iff_isConst`:
  differentiable exponential homogeneity independent of `x` (`C * exp (k * x)`) or `t` (constants).
* `Papers.arxiv_2509_25227.logHom_indep_x_iff_isConst_of_zero_mem`,
  `Papers.arxiv_2509_25227.logHom_indep_x_iff_log_of_subset_Ioi`,
  `Papers.arxiv_2509_25227.logHom_indep_x_iff_log_neg_of_subset_Iio`,
  `Papers.arxiv_2509_25227.logHom_indep_x_iff_log_abs_of_zero_notMem`,
  `Papers.arxiv_2509_25227.logHom_indep_t_iff_isConst_of_differentiableOn`:
  differentiable logarithmic homogeneity independent of `x` or `t`, distinguishing `0 ∈ I` from
  `0 ∉ I`.

## Source correspondence

* Section 5, Theorem 1 (`Homogeneity.tex`, lines 1408–1459):
  differentiable multiplicative homogeneity independent of `x` or `t` (lines 1328–1402 are inside
  an uncompiled `\iffalse ... \fi` block).
* Section 5, Theorem 2 (`Homogeneity.tex`, lines 1466–1514): continuous multiplicative homogeneity
  independent of `x` or `t`.
* Section 5, Theorem 3 (`Homogeneity.tex`, lines 1521–1560): differentiable additive homogeneity
  independent of `x` or `t`.
* Section 5, Theorem 4 (`Homogeneity.tex`, lines 1564–1616): differentiable exponential homogeneity
  independent of `x` or `t`.
* Section 5, Theorem 5 (`Homogeneity.tex`, lines 1621–1690): differentiable logarithmic homogeneity
  independent of `x` or `t`.

## Formalization Notes

None in Theorems 1–5; in Theorem 4 (line 1576), `f : I → (0, +∞)` forces `C > 0` in
`f(x) = C * exp(k * x)`.
-/

public section

namespace Papers.arxiv_2509_25227

/-! ### Internal Convexity, Derivative Uniqueness, and Shift-Difference Helpers -/

private lemma convex_of_ordConnected {J : Set ℝ} (hJ : J.OrdConnected) : Convex ℝ J := by
  rw [convex_iff_add_mem]
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  rcases le_total x y with hxy | hyx
  · refine hJ.out hx hy ⟨?_, ?_⟩
    · calc
        x = (a + b) * x := by rw [hab, one_mul]
        _ = a * x + b * x := add_mul a b x
        _ ≤ a * x + b * y := add_le_add_right (mul_le_mul_of_nonneg_left hxy hb) (a * x)
    · calc
        a * x + b * y ≤ a * y + b * y :=
          add_le_add_left (mul_le_mul_of_nonneg_left hxy ha) (b * y)
        _ = (a + b) * y := (add_mul a b y).symm
        _ = y := by rw [hab, one_mul]
  · refine hJ.out hy hx ⟨?_, ?_⟩
    · calc
        y = (a + b) * y := by rw [hab, one_mul]
        _ = a * y + b * y := add_mul a b y
        _ ≤ a * x + b * y := add_le_add_left (mul_le_mul_of_nonneg_left hyx ha) (b * y)
    · calc
        a * x + b * y ≤ a * x + b * x :=
          add_le_add_right (mul_le_mul_of_nonneg_left hyx hb) (a * x)
        _ = (a + b) * x := (add_mul a b x).symm
        _ = x := by rw [hab, one_mul]

private lemma uniqueDiffOn_of_ordConnected_nontrivial {I : Set ℝ}
    (hI : I.OrdConnected) (hI_nontriv : I.Nontrivial) : UniqueDiffOn ℝ I := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hI_nontriv.exists_ne x
  rcases lt_or_gt_of_ne hyx with hlt | hgt
  · exact (uniqueDiffOn_Icc hlt x ⟨hlt.le, le_rfl⟩).mono (hI.out hy hx)
  · exact (uniqueDiffOn_Icc hgt x ⟨le_rfl, hgt.le⟩).mono (hI.out hx hy)

private lemma isConst_of_derivWithin_eq_zero {I : Set ℝ} {g : ℝ → ℝ}
    (hI : I.OrdConnected) (hg_diff : DifferentiableOn ℝ g I)
    (hg_zero : ∀ x ∈ I, derivWithin g I x = 0) :
    ∀ x ∈ I, ∀ y ∈ I, g x = g y := by
  intro x hx y hy
  have hbound : ∀ z ∈ I, ‖derivWithin g I z‖ ≤ (0 : ℝ) := by
    intro z hz
    simp [hg_zero z hz]
  have hle := (convex_of_ordConnected hI).norm_image_sub_le_of_norm_derivWithin_le
    hg_diff hbound hx hy
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle.symm

private lemma exists_affine_of_continuousOn_shift_sub {J : Set ℝ} {F : ℝ → ℝ}
    (hJ : J.OrdConnected) (hF_cont : ContinuousOn F J)
    (hshift : ∀ u ∈ J, ∀ v ∈ J, ∀ s : ℝ, u + s ∈ J → v + s ∈ J →
      F (u + s) - F u = F (v + s) - F v) :
    ∃ k c : ℝ, ∀ u ∈ J, F u = k * u + c := by
  have hconv : Convex ℝ J := convex_of_ordConnected hJ
  have hmid_eq : ∀ a ∈ J, ∀ b ∈ J, F (midpoint ℝ a b) = (F a + F b) / 2 := by
    intro a ha b hb
    have hm_val : midpoint ℝ a b = (a + b) / 2 := by
      rw [midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul]
      ring
    have hm_mem : midpoint ℝ a b ∈ J := hconv.midpoint_mem ha hb
    let s : ℝ := (b - a) / 2
    have has_eq : a + s = midpoint ℝ a b := by rw [hm_val]; dsimp [s]; ring
    have hms_eq : midpoint ℝ a b + s = b := by rw [hm_val]; dsimp [s]; ring
    have hstep := hshift a ha (midpoint ℝ a b) hm_mem s
      (has_eq.symm ▸ hm_mem) (hms_eq.symm ▸ hb)
    rw [has_eq, hms_eq] at hstep
    linarith
  have hF_conv : ConvexOn ℝ J F :=
    TauCeti.convexOn_of_midpoint hconv hF_cont.upperSemicontinuousOn
      (fun a ha b hb ↦ (hmid_eq a ha b hb).le)
  have hneg_conv : ConvexOn ℝ J (-F) :=
    TauCeti.convexOn_of_midpoint hconv hF_cont.neg.upperSemicontinuousOn
      (fun a ha b hb ↦ by
        simp only [Pi.neg_apply]
        linarith [hmid_eq a ha b hb])
  have hF_conc : ConcaveOn ℝ J F := neg_convexOn_iff.mp hneg_conv
  have haff_comb := (Convex.convexOn_and_concaveOn_iff hconv).mp ⟨hF_conv, hF_conc⟩
  have hcollinear : ∀ {p q r : ℝ}, p ∈ J → q ∈ J → r ∈ J → p ≤ q → q ≤ r → p < r →
      (r - p) * F q = (r - q) * F p + (q - p) * F r := by
    intro p q r hp hq hr hpq hqr hpr
    have hden : 0 < r - p := sub_pos.mpr hpr
    let a : ℝ := (r - q) / (r - p)
    let b : ℝ := (q - p) / (r - p)
    have ha_nn : 0 ≤ a := div_nonneg (sub_nonneg.mpr hqr) hden.le
    have hb_nn : 0 ≤ b := div_nonneg (sub_nonneg.mpr hpq) hden.le
    have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, sub_add_sub_cancel, div_self hden.ne']
    have hpt : a • p + b • r = q := by
      simp only [smul_eq_mul]; dsimp [a, b]; field_simp [hden.ne']; ring
    have heval := haff_comb p hp r hr a b ha_nn hb_nn hab
    rw [hpt] at heval
    simp only [smul_eq_mul, a, b] at heval
    calc
      (r - p) * F q = (r - p) * ((r - q) / (r - p) * F p + (q - p) / (r - p) * F r) := by
        rw [← heval]
      _ = (r - q) * F p + (q - p) * F r := by field_simp [hden.ne']
  by_cases hJ_nt : J.Nontrivial
  · obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hJ_nt
    have hex_lt : ∃ u₀ ∈ J, ∃ u₁ ∈ J, u₀ < u₁ := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨x₁, hx₁, x₂, hx₂, hlt⟩
      · exact ⟨x₂, hx₂, x₁, hx₁, hgt⟩
    obtain ⟨u₀, hu₀, u₁, hu₁, hu₀₁⟩ := hex_lt
    have hdiff_pos : 0 < u₁ - u₀ := sub_pos.mpr hu₀₁
    let k : ℝ := (F u₁ - F u₀) / (u₁ - u₀)
    let c : ℝ := F u₀ - k * u₀
    have hk_u₀ : F u₀ = k * u₀ + c := by dsimp [c]; ring
    have hk_u₁ : F u₁ = k * u₁ + c := by
      have hmul : k * (u₁ - u₀) = F u₁ - F u₀ := div_mul_cancel₀ _ hdiff_pos.ne'
      dsimp [c]; linarith
    refine ⟨k, c, fun u hu ↦ ?_⟩
    rcases lt_trichotomy u u₀ with hu_lt | rfl | hu_gt
    · have hcol := hcollinear hu hu₀ hu₁ hu_lt.le hu₀₁.le (hu_lt.trans hu₀₁)
      rw [hk_u₀, hk_u₁] at hcol
      have hzero : (u₁ - u₀) * (F u - (k * u + c)) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hdiff_pos.ne')
    · exact hk_u₀
    · rcases le_or_gt u u₁ with hu_le | hu_gt₁
      · have hcol := hcollinear hu₀ hu hu₁ hu_gt.le hu_le hu₀₁
        rw [hk_u₀, hk_u₁] at hcol
        have hzero : (u₁ - u₀) * (F u - (k * u + c)) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hdiff_pos.ne')
      · have hcol := hcollinear hu₀ hu₁ hu hu₀₁.le hu_gt₁.le (hu₀₁.trans hu_gt₁)
        rw [hk_u₀, hk_u₁] at hcol
        have hzero : (u₁ - u₀) * (F u - (k * u + c)) = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hdiff_pos.ne')
  · rw [Set.not_nontrivial_iff] at hJ_nt
    rcases J.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
    · exact ⟨0, 0, fun _ hu ↦ False.elim hu⟩
    · refine ⟨0, F u₀, fun u hu ↦ ?_⟩
      rw [hJ_nt hu hu₀]; ring

private lemma exists_log_linear_of_continuousOn_logHom_indep_x {I : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (hI_pos : I ⊆ Set.Ioi 0) (hf_cont : ContinuousOn f I)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ∀ t > 0, t * x ∈ I → t * y ∈ I →
      logHom f x t = logHom f y t) :
    ∃ k C : ℝ, ∀ x ∈ I, f x = k * Real.log x + C := by
  let J : Set ℝ := Real.exp ⁻¹' I
  have hJ_ord : J.OrdConnected :=
    ⟨fun _ hu _ hv _ hw ↦ hI.out hu hv ⟨Real.exp_le_exp.mpr hw.1, Real.exp_le_exp.mpr hw.2⟩⟩
  have hF_cont : ContinuousOn (fun u ↦ f (Real.exp u)) J :=
    hf_cont.comp Real.continuous_exp.continuousOn (fun _ hu ↦ hu)
  have hshift : ∀ u ∈ J, ∀ v ∈ J, ∀ s : ℝ, u + s ∈ J → v + s ∈ J →
      f (Real.exp (u + s)) - f (Real.exp u) = f (Real.exp (v + s)) - f (Real.exp v) := by
    intro u hu v hv s hus hvs
    have h1 : Real.exp s * Real.exp u ∈ I := by
      rw [← Real.exp_add, add_comm]; exact hus
    have h2 : Real.exp s * Real.exp v ∈ I := by
      rw [← Real.exp_add, add_comm]; exact hvs
    have heq := hind (Real.exp u) hu (Real.exp v) hv (Real.exp s) (Real.exp_pos s) h1 h2
    simp only [logHom_apply] at heq
    rwa [← Real.exp_add, add_comm s u, ← Real.exp_add, add_comm s v] at heq
  obtain ⟨k, C, haff⟩ := exists_affine_of_continuousOn_shift_sub hJ_ord hF_cont hshift
  refine ⟨k, C, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := hI_pos hx
  have hlog_mem : Real.log x ∈ J := by
    change Real.exp (Real.log x) ∈ I
    rwa [Real.exp_log hx_pos]
  have hval := haff (Real.log x) hlog_mem
  rwa [Real.exp_log hx_pos] at hval

private lemma isConst_of_scale_invariant_zero_mem {I : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (h0 : 0 ∈ I) (hf_cont : ContinuousOn f I)
    (hscale : ∀ x ∈ I, ∀ t > 0, t * x ∈ I → f (t * x) = f x) :
    ∀ x ∈ I, ∀ y ∈ I, f x = f y := by
  have heq0 : ∀ x ∈ I, f x = f 0 := by
    intro x hx
    let u : ℕ → ℝ := fun n ↦ (1 / ((n : ℝ) + 1)) * x
    have hu_mem : ∀ n : ℕ, u n ∈ I := by
      intro n
      have ht_pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have ht_le : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      rcases le_total 0 x with hx_nn | hx_np
      · refine hI.out h0 hx ⟨mul_nonneg ht_pos.le hx_nn, ?_⟩
        calc
          (1 / ((n : ℝ) + 1)) * x ≤ 1 * x := mul_le_mul_of_nonneg_right ht_le hx_nn
          _ = x := one_mul x
      · refine hI.out hx h0 ⟨?_, mul_nonpos_of_nonneg_of_nonpos ht_pos.le hx_np⟩
        calc
          x = 1 * x := (one_mul x).symm
          _ ≤ (1 / ((n : ℝ) + 1)) * x := mul_le_mul_of_nonpos_right ht_le hx_np
    have hfu : ∀ n : ℕ, f (u n) = f x := fun n ↦
      hscale x hx (1 / ((n : ℝ) + 1)) (by positivity) (hu_mem n)
    have hu_lim : Filter.Tendsto u Filter.atTop (nhds 0) := by
      simpa only [zero_mul] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const x
    have hu_nhdsWithin : Filter.Tendsto u Filter.atTop (nhdsWithin 0 I) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Filter.Eventually.of_forall hu_mem⟩
    have hf_lim0 : Filter.Tendsto (f ∘ u) Filter.atTop (nhds (f 0)) :=
      (hf_cont 0 h0).tendsto.comp hu_nhdsWithin
    have hf_limx : Filter.Tendsto (f ∘ u) Filter.atTop (nhds (f x)) := by
      have heq_fn : f ∘ u = fun _ : ℕ ↦ f x := funext hfu
      rw [heq_fn]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hf_limx hf_lim0
  intro x hx y hy
  exact (heq0 x hx).trans (heq0 y hy).symm

/-! ### Differentiable and Continuous Multiplicative Homogeneity -/

/-- On an open set `I`, if `f` is differentiable and positive on `I` and `mulHom f` is independent
of `x`, then the scaled logarithmic derivative satisfies
`t * (deriv f (t * x) / f (t * x)) = deriv f x / f x` whenever `x ∈ I`, `t > 0`, and
`t * x ∈ I`. -/
theorem mulHom_logDeriv_eq_of_indep_x {I : Set ℝ} {f : ℝ → ℝ}
    (hI_open : IsOpen I) (hf_diff : DifferentiableOn ℝ f I) (hf_pos : ∀ x ∈ I, 0 < f x)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ∀ t > 0, t * x ∈ I → t * y ∈ I → mulHom f x t = mulHom f y t)
    {x t : ℝ} (hx : x ∈ I) (ht : 0 < t) (htx : t * x ∈ I) :
    t * (deriv f (t * x) / f (t * x)) = deriv f x / f x := by
  have hnhds_x : I ∈ nhds x := hI_open.mem_nhds hx
  have hnhds_tx : I ∈ nhds (t * x) := hI_open.mem_nhds htx
  have hopen_pre : IsOpen ((fun y : ℝ ↦ t * y) ⁻¹' I) :=
    hI_open.preimage (continuous_const.mul continuous_id')
  have hev_eq : (fun y : ℝ ↦ f (t * y) / f y) =ᶠ[nhds x] fun _ ↦ mulHom f x t := by
    filter_upwards [hnhds_x, hopen_pre.mem_nhds htx] with y hy hty
    simpa only [mulHom_apply] using hind y hy x hx t ht hty htx
  have hderiv_zero := (hasDerivAt_const x (mulHom f x t)).congr_of_eventuallyEq hev_eq
  have hdf_x := (hf_diff.differentiableAt hnhds_x).hasDerivAt
  have hdf_tx := (hf_diff.differentiableAt hnhds_tx).hasDerivAt
  have hcomp := hdf_tx.comp x (hasDerivAt_const_mul t)
  have hfx_ne : f x ≠ 0 := (hf_pos x hx).ne'
  have hftx_ne : f (t * x) ≠ 0 := (hf_pos (t * x) htx).ne'
  have hquot := hcomp.fun_div hdf_x hfx_ne
  have heq_zero := hquot.unique hderiv_zero
  have hnum : deriv f (t * x) * t * f x - f (t * x) * deriv f x = 0 := by
    rcases div_eq_zero_iff.mp heq_zero with h | hpow
    · exact h
    · exact False.elim (pow_ne_zero 2 hfx_ne hpow)
  field_simp [hfx_ne, hftx_ne]
  linarith

/-- For a continuous positive function `f` on an interval `I ⊆ (0, +∞)`, the multiplicative
homogeneity function `mulHom f` is independent of `x` if and only if `f` is a power law
`f x = C * x ^ k` with `C > 0` and `k : ℝ`. -/
theorem mulHom_indep_x_iff_rpow_of_continuousOn {I : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (hI_pos : I ⊆ Set.Ioi 0)
    (hf_cont : ContinuousOn f I) (hf_pos : ∀ x ∈ I, 0 < f x) :
    (∀ x ∈ I, ∀ y ∈ I, ∀ t > 0, t * x ∈ I → t * y ∈ I → mulHom f x t = mulHom f y t) ↔
      ∃ C > 0, ∃ k : ℝ, ∀ x ∈ I, f x = C * x ^ k := by
  constructor
  · intro hind
    let g : ℝ → ℝ := fun x ↦ Real.log (f x)
    have hg_cont : ContinuousOn g I := hf_cont.log (fun x hx ↦ (hf_pos x hx).ne')
    have hg_ind : ∀ x ∈ I, ∀ y ∈ I, ∀ t > 0, t * x ∈ I → t * y ∈ I →
        logHom g x t = logHom g y t := by
      intro x hx y hy t ht htx hty
      simp only [logHom_apply, g]
      rw [← Real.log_div (hf_pos (t * x) htx).ne' (hf_pos x hx).ne',
        ← Real.log_div (hf_pos (t * y) hty).ne' (hf_pos y hy).ne',
        ← mulHom_apply, ← mulHom_apply, hind x hx y hy t ht htx hty]
    obtain ⟨k, c, hg_eq⟩ :=
      exists_log_linear_of_continuousOn_logHom_indep_x hI hI_pos hg_cont hg_ind
    refine ⟨Real.exp c, Real.exp_pos c, k, fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := hI_pos hx
    have hlog_fx : Real.log (f x) = k * Real.log x + c := hg_eq x hx
    calc
      f x = Real.exp (Real.log (f x)) := (Real.exp_log (hf_pos x hx)).symm
      _ = Real.exp (k * Real.log x + c) := by rw [hlog_fx]
      _ = Real.exp c * Real.exp (Real.log x * k) := by rw [Real.exp_add, mul_comm, mul_comm k]
      _ = Real.exp c * x ^ k := by rw [Real.rpow_def_of_pos hx_pos]
  · rintro ⟨C, hC, k, hf_eq⟩ x hx y hy t ht htx hty
    have hx_pos : 0 < x := hI_pos hx
    have hy_pos : 0 < y := hI_pos hy
    have hcalc : ∀ z ∈ I, 0 < z → t * z ∈ I → mulHom f z t = t ^ k := by
      intro z hz hz_pos htz
      rw [mulHom_apply, hf_eq (t * z) htz, hf_eq z hz, Real.mul_rpow ht.le hz_pos.le]
      have hz_rpow_ne : z ^ k ≠ 0 := (Real.rpow_pos_of_pos hz_pos k).ne'
      field_simp [hC.ne', hz_rpow_ne]
    rw [hcalc x hx hx_pos htx, hcalc y hy hy_pos hty]

/-- Specialization of continuous multiplicative `x`-independence to `(0, +∞)`: there exists
`g : ℝ → ℝ` with `mulHom f x t = g t` for all `x, t > 0` if and only if `f` is a power law
`f x = C * x ^ k` on `(0, +∞)` with `C > 0`. -/
theorem mulHom_indep_x_iff_rpow_on_Ioi_of_continuousOn {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioi 0)) (hf_pos : ∀ x > 0, 0 < f x) :
    (∃ g : ℝ → ℝ, ∀ x > 0, ∀ t > 0, mulHom f x t = g t) ↔
      ∃ C > 0, ∃ k : ℝ, ∀ x > 0, f x = C * x ^ k := by
  constructor
  · rintro ⟨g, hg⟩
    refine (mulHom_indep_x_iff_rpow_of_continuousOn Set.ordConnected_Ioi Set.Subset.rfl hf_cont
      (fun x hx ↦ hf_pos x hx)).mp ?_
    intro x hx y hy t ht _ _
    exact (hg x hx t ht).trans (hg y hy t ht).symm
  · rintro ⟨C, hC, k, hf_eq⟩
    refine ⟨fun t ↦ t ^ k, fun x hx t ht ↦ ?_⟩
    rw [mulHom_apply, hf_eq (t * x) (mul_pos ht hx), hf_eq x hx, Real.mul_rpow ht.le hx.le]
    have hx_rpow_ne : x ^ k ≠ 0 := (Real.rpow_pos_of_pos hx k).ne'
    field_simp [hC.ne', hx_rpow_ne]

/-- For a differentiable positive function `f` on an interval `I ⊆ (0, +∞)`, the multiplicative
homogeneity function `mulHom f` is independent of `x` if and only if `f` is a power law
`f x = C * x ^ k` with `C > 0` and `k : ℝ`. -/
theorem mulHom_indep_x_iff_rpow_of_differentiableOn {I : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (hI_pos : I ⊆ Set.Ioi 0)
    (hf_diff : DifferentiableOn ℝ f I) (hf_pos : ∀ x ∈ I, 0 < f x) :
    (∀ x ∈ I, ∀ y ∈ I, ∀ t > 0, t * x ∈ I → t * y ∈ I → mulHom f x t = mulHom f y t) ↔
      ∃ C > 0, ∃ k : ℝ, ∀ x ∈ I, f x = C * x ^ k :=
  mulHom_indep_x_iff_rpow_of_continuousOn hI hI_pos hf_diff.continuousOn hf_pos

/-- Specialization of differentiable multiplicative `x`-independence to `(0, +∞)`: there exists
`g : ℝ → ℝ` with `mulHom f x t = g t` for all `x, t > 0` if and only if `f` is a power law
`f x = C * x ^ k` on `(0, +∞)` with `C > 0`. -/
theorem mulHom_indep_x_iff_rpow_on_Ioi_of_differentiableOn {f : ℝ → ℝ}
    (hf_diff : DifferentiableOn ℝ f (Set.Ioi 0)) (hf_pos : ∀ x > 0, 0 < f x) :
    (∃ g : ℝ → ℝ, ∀ x > 0, ∀ t > 0, mulHom f x t = g t) ↔
      ∃ C > 0, ∃ k : ℝ, ∀ x > 0, f x = C * x ^ k :=
  mulHom_indep_x_iff_rpow_on_Ioi_of_continuousOn hf_diff.continuousOn hf_pos

/-- For a positive function `f` on any subset `I ⊆ (0, +∞)`, the multiplicative homogeneity
function `mulHom f` is independent of `t` if and only if `f` is constant on `I`. -/
theorem mulHom_indep_t_iff_isConst {I : Set ℝ} {f : ℝ → ℝ}
    (hI_pos : I ⊆ Set.Ioi 0) (hf_pos : ∀ x ∈ I, 0 < f x) :
    (∀ x ∈ I, ∀ t₁ > 0, ∀ t₂ > 0, t₁ * x ∈ I → t₂ * x ∈ I → mulHom f x t₁ = mulHom f x t₂) ↔
      ∀ x ∈ I, ∀ y ∈ I, f x = f y := by
  constructor
  · intro hind x hx y hy
    have hx_pos : 0 < x := hI_pos hx
    have hy_pos : 0 < y := hI_pos hy
    have ht₂_pos : 0 < y / x := div_pos hy_pos hx_pos
    have ht₁_mem : (1 : ℝ) * x ∈ I := by simpa only [one_mul] using hx
    have ht₂_mem : y / x * x ∈ I := by rwa [div_mul_cancel₀ y hx_pos.ne']
    have heq := hind x hx 1 one_pos (y / x) ht₂_pos ht₁_mem ht₂_mem
    simp only [mulHom_apply, one_mul, div_mul_cancel₀ y hx_pos.ne'] at heq
    have hfx_ne : f x ≠ 0 := (hf_pos x hx).ne'
    calc
      f x = f x / f x * f x := (div_mul_cancel₀ (f x) hfx_ne).symm
      _ = f y / f x * f x := by rw [heq]
      _ = f y := div_mul_cancel₀ (f y) hfx_ne
  · intro hconst x hx t₁ _ t₂ _ ht₁x ht₂x
    simp only [mulHom_apply, hconst (t₁ * x) ht₁x x hx, hconst (t₂ * x) ht₂x x hx]

/-- On a non-degenerate interval `I ⊆ (0, +∞)`, for a differentiable positive function `f`,
`mulHom f` is independent of `t` if and only if `derivWithin f I` vanishes identically on `I`. -/
theorem mulHom_indep_t_iff_derivWithin_zero {I : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (hI_nontriv : I.Nontrivial) (hI_pos : I ⊆ Set.Ioi 0)
    (hf_diff : DifferentiableOn ℝ f I) (hf_pos : ∀ x ∈ I, 0 < f x) :
    (∀ x ∈ I, ∀ t₁ > 0, ∀ t₂ > 0, t₁ * x ∈ I → t₂ * x ∈ I → mulHom f x t₁ = mulHom f x t₂) ↔
      ∀ x ∈ I, derivWithin f I x = 0 := by
  rw [mulHom_indep_t_iff_isConst hI_pos hf_pos]
  constructor
  · intro hconst x hx
    have hcongr := (hasDerivWithinAt_const x I (f x)).congr (fun y hy ↦ hconst y hy x hx) rfl
    exact hcongr.derivWithin (uniqueDiffOn_of_ordConnected_nontrivial hI hI_nontriv x hx)
  · exact isConst_of_derivWithin_eq_zero hI hf_diff

/-- Specialization of multiplicative `t`-independence to `(0, +∞)`: for positive `f` on `(0, +∞)`,
there exists `h : ℝ → ℝ` with `mulHom f x t = h x` for all `x, t > 0` if and only if `f` is
constant on `(0, +∞)`. -/
theorem mulHom_indep_t_iff_isConst_on_Ioi {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x) :
    (∃ h : ℝ → ℝ, ∀ x > 0, ∀ t > 0, mulHom f x t = h x) ↔
      ∀ x > 0, ∀ y > 0, f x = f y := by
  constructor
  · rintro ⟨h, hh⟩
    refine (mulHom_indep_t_iff_isConst (I := Set.Ioi 0) Set.Subset.rfl
      (fun x hx ↦ hf_pos x hx)).mp ?_
    intro x hx t₁ ht₁ t₂ ht₂ _ _
    exact (hh x hx t₁ ht₁).trans (hh x hx t₂ ht₂).symm
  · intro hconst
    refine ⟨fun _ ↦ 1, fun x hx t ht ↦ ?_⟩
    rw [mulHom_apply, hconst (t * x) (mul_pos ht hx) x hx, div_self (hf_pos x hx).ne']

/-! ### Differentiable Additive Homogeneity -/

/-- For a differentiable function `f` on an interval `I`, the additive homogeneity function
`addHom f` is independent of `x` if and only if `f` is affine (`f x = a * x + b`) on `I`. -/
theorem addHom_indep_x_iff_affine {I : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (hf_diff : DifferentiableOn ℝ f I) :
    (∀ x ∈ I, ∀ y ∈ I, ∀ t : ℝ, x + t ∈ I → y + t ∈ I → addHom f x t = addHom f y t) ↔
      ∃ a b : ℝ, ∀ x ∈ I, f x = a * x + b := by
  constructor
  · intro hind
    exact exists_affine_of_continuousOn_shift_sub hI hf_diff.continuousOn
      (fun u hu v hv s hus hvs ↦ by simpa only [addHom_apply] using hind u hu v hv s hus hvs)
  · rintro ⟨a, b, hf_eq⟩ x hx y hy t hxt hyt
    simp only [addHom_apply, hf_eq (x + t) hxt, hf_eq x hx, hf_eq (y + t) hyt, hf_eq y hy]
    ring

/-- On a non-degenerate interval `I`, for a differentiable function `f`, the additive homogeneity
function `addHom f` is independent of `x` if and only if `derivWithin f I` is invariant under all
admissible translations (`derivWithin f I (x + t) = derivWithin f I x` whenever `x, x + t ∈ I`). -/
theorem addHom_indep_x_iff_derivWithin_periodic {I : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (hI_nontriv : I.Nontrivial) (hf_diff : DifferentiableOn ℝ f I) :
    (∀ x ∈ I, ∀ y ∈ I, ∀ t : ℝ, x + t ∈ I → y + t ∈ I → addHom f x t = addHom f y t) ↔
      ∀ x ∈ I, ∀ t : ℝ, x + t ∈ I → derivWithin f I (x + t) = derivWithin f I x := by
  rw [addHom_indep_x_iff_affine hI hf_diff]
  have huniq : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hI_nontriv
  constructor
  · rintro ⟨a, b, hf_eq⟩
    have hderiv : ∀ z ∈ I, derivWithin f I z = a := by
      intro z hz
      have hlin := ((hasDerivAt_const_mul a (x := z)).add_const b).hasDerivWithinAt (s := I)
      exact (hlin.congr (fun w hw ↦ hf_eq w hw) (hf_eq z hz)).derivWithin (huniq z hz)
    intro x hx t hxt
    rw [hderiv (x + t) hxt, hderiv x hx]
  · intro hper
    obtain ⟨x₀, hx₀⟩ := hI_nontriv.nonempty
    let a : ℝ := derivWithin f I x₀
    have hderiv_eq : ∀ z ∈ I, derivWithin f I z = a := by
      intro z hz
      have hxt : x₀ + (z - x₀) ∈ I := by ring_nf; exact hz
      have hstep := hper x₀ hx₀ (z - x₀) hxt
      rwa [add_sub_cancel] at hstep
    let g : ℝ → ℝ := fun z ↦ f z - a * z
    have hlin_diff : DifferentiableOn ℝ (fun w : ℝ ↦ a * w) I :=
      fun z _ ↦ (hasDerivAt_const_mul a (x := z)).differentiableAt.differentiableWithinAt
    have hg_diff : DifferentiableOn ℝ g I := hf_diff.sub hlin_diff
    have hg_zero : ∀ z ∈ I, derivWithin g I z = 0 := by
      intro z hz
      have hda_eq : derivWithin (fun w : ℝ ↦ a * w) I z = a :=
        ((hasDerivAt_const_mul a (x := z)).hasDerivWithinAt).derivWithin (huniq z hz)
      change derivWithin (fun w ↦ f w - a * w) I z = 0
      rw [derivWithin_fun_sub (hf_diff z hz) (hlin_diff z hz), hderiv_eq z hz, hda_eq, sub_self]
    have hg_const := isConst_of_derivWithin_eq_zero hI hg_diff hg_zero
    refine ⟨a, f x₀ - a * x₀, fun x hx ↦ ?_⟩
    have hx_eq : f x - a * x = f x₀ - a * x₀ := hg_const x hx x₀ hx₀
    linarith

/-- For any set `I ⊆ ℝ` and function `f : ℝ → ℝ`, the additive homogeneity function `addHom f` is
independent of `t` if and only if `f` is constant on `I`. -/
theorem addHom_indep_t_iff_isConst (I : Set ℝ) (f : ℝ → ℝ) :
    (∀ x ∈ I, ∀ t₁ t₂ : ℝ, x + t₁ ∈ I → x + t₂ ∈ I → addHom f x t₁ = addHom f x t₂) ↔
      ∀ x ∈ I, ∀ y ∈ I, f x = f y := by
  constructor
  · intro hind x hx y hy
    have h0_mem : x + 0 ∈ I := by simpa only [add_zero] using hx
    have hy_mem : x + (y - x) ∈ I := by ring_nf; exact hy
    have heq := hind x hx 0 (y - x) h0_mem hy_mem
    simp only [addHom_apply, add_zero, add_sub_cancel] at heq
    linarith
  · intro hconst x hx t₁ t₂ hxt₁ hxt₂
    simp only [addHom_apply, hconst (x + t₁) hxt₁ x hx, hconst (x + t₂) hxt₂ x hx]

/-! ### Differentiable Exponential Homogeneity -/

/-- For a differentiable positive function `f` on an interval `I`, the exponential homogeneity
function `expHom f` is independent of `x` if and only if `f` has the exponential form
`f x = C * Real.exp (k * x)` on `I` for constants `C > 0` and `k : ℝ`. -/
theorem expHom_indep_x_iff_exp_linear {I : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (hf_diff : DifferentiableOn ℝ f I) (hf_pos : ∀ x ∈ I, 0 < f x) :
    (∀ x ∈ I, ∀ y ∈ I, ∀ t : ℝ, x + t ∈ I → y + t ∈ I → expHom f x t = expHom f y t) ↔
      ∃ C > 0, ∃ k : ℝ, ∀ x ∈ I, f x = C * Real.exp (k * x) := by
  constructor
  · intro hind
    let g : ℝ → ℝ := fun x ↦ Real.log (f x)
    have hg_cont : ContinuousOn g I :=
      hf_diff.continuousOn.log (fun x hx ↦ (hf_pos x hx).ne')
    have hg_shift : ∀ u ∈ I, ∀ v ∈ I, ∀ s : ℝ, u + s ∈ I → v + s ∈ I →
        g (u + s) - g u = g (v + s) - g v := by
      intro u hu v hv s hus hvs
      simp only [g]
      rw [← Real.log_div (hf_pos (u + s) hus).ne' (hf_pos u hu).ne',
        ← Real.log_div (hf_pos (v + s) hvs).ne' (hf_pos v hv).ne',
        ← expHom_apply, ← expHom_apply, hind u hu v hv s hus hvs]
    obtain ⟨k, c, hg_eq⟩ := exists_affine_of_continuousOn_shift_sub hI hg_cont hg_shift
    refine ⟨Real.exp c, Real.exp_pos c, k, fun x hx ↦ ?_⟩
    have hlog_fx : Real.log (f x) = k * x + c := hg_eq x hx
    calc
      f x = Real.exp (Real.log (f x)) := (Real.exp_log (hf_pos x hx)).symm
      _ = Real.exp (k * x + c) := by rw [hlog_fx]
      _ = Real.exp c * Real.exp (k * x) := by rw [Real.exp_add, mul_comm]
  · rintro ⟨C, hC, k, hf_eq⟩ x hx y hy t hxt hyt
    have hcalc : ∀ z ∈ I, z + t ∈ I → expHom f z t = Real.exp (k * t) := by
      intro z hz hzt
      rw [expHom_apply, hf_eq (z + t) hzt, hf_eq z hz, mul_add, Real.exp_add]
      have hexp_ne : Real.exp (k * z) ≠ 0 := (Real.exp_pos (k * z)).ne'
      field_simp [hC.ne', hexp_ne]
    rw [hcalc x hx hxt, hcalc y hy hyt]

/-- On a non-degenerate interval `I`, for a differentiable positive function `f`, the exponential
homogeneity function `expHom f` is independent of `x` if and only if
`expHom f x t = Real.exp (t * (derivWithin f I x / f x))` whenever `x, x + t ∈ I`. -/
theorem expHom_indep_x_iff_exp_mul_derivWithin {I : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (hI_nontriv : I.Nontrivial)
    (hf_diff : DifferentiableOn ℝ f I) (hf_pos : ∀ x ∈ I, 0 < f x) :
    (∀ x ∈ I, ∀ y ∈ I, ∀ t : ℝ, x + t ∈ I → y + t ∈ I → expHom f x t = expHom f y t) ↔
      ∀ x ∈ I, ∀ t : ℝ, x + t ∈ I →
        expHom f x t = Real.exp (t * (derivWithin f I x / f x)) := by
  rw [expHom_indep_x_iff_exp_linear hI hf_diff hf_pos]
  have huniq : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hI_nontriv
  constructor
  · rintro ⟨C, hC, k, hf_eq⟩ x hx t hxt
    have hderiv_x : derivWithin f I x = C * (Real.exp (k * x) * k) := by
      have hexp := (((hasDerivAt_const_mul k (x := x)).exp).const_mul C).hasDerivWithinAt (s := I)
      exact (hexp.congr (fun z hz ↦ hf_eq z hz) (hf_eq x hx)).derivWithin (huniq x hx)
    have hexp_ne : Real.exp (k * x) ≠ 0 := (Real.exp_pos (k * x)).ne'
    have hlog_deriv : derivWithin f I x / f x = k := by
      rw [hderiv_x, hf_eq x hx]
      field_simp [hC.ne', hexp_ne]
    rw [hlog_deriv, expHom_apply, hf_eq (x + t) hxt, hf_eq x hx, mul_add, Real.exp_add,
      mul_comm t k]
    field_simp [hC.ne', hexp_ne]
  · intro hexp
    obtain ⟨x₀, hx₀⟩ := hI_nontriv.nonempty
    let k : ℝ := derivWithin f I x₀ / f x₀
    let C : ℝ := f x₀ * Real.exp (-k * x₀)
    have hC_pos : 0 < C := mul_pos (hf_pos x₀ hx₀) (Real.exp_pos (-k * x₀))
    refine ⟨C, hC_pos, k, fun x hx ↦ ?_⟩
    have hxt : x₀ + (x - x₀) ∈ I := by ring_nf; exact hx
    have hstep := hexp x₀ hx₀ (x - x₀) hxt
    rw [expHom_apply, add_sub_cancel] at hstep
    have hfx₀_ne : f x₀ ≠ 0 := (hf_pos x₀ hx₀).ne'
    have hfx_eq : f x = f x₀ * Real.exp ((x - x₀) * k) := by
      calc
        f x = f x / f x₀ * f x₀ := (div_mul_cancel₀ (f x) hfx₀_ne).symm
        _ = Real.exp ((x - x₀) * k) * f x₀ := by rw [hstep]
        _ = f x₀ * Real.exp ((x - x₀) * k) := mul_comm _ _
    have hexp_split : Real.exp ((x - x₀) * k) = Real.exp (-k * x₀) * Real.exp (k * x) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    rw [hfx_eq, hexp_split, ← mul_assoc]

/-- For a positive function `f` on `I`, the exponential homogeneity function `expHom f` is
independent of `t` if and only if `f` is constant on `I`. -/
theorem expHom_indep_t_iff_isConst {I : Set ℝ} {f : ℝ → ℝ} (hf_pos : ∀ x ∈ I, 0 < f x) :
    (∀ x ∈ I, ∀ t₁ t₂ : ℝ, x + t₁ ∈ I → x + t₂ ∈ I → expHom f x t₁ = expHom f x t₂) ↔
      ∀ x ∈ I, ∀ y ∈ I, f x = f y := by
  constructor
  · intro hind x hx y hy
    have h0_mem : x + 0 ∈ I := by simpa only [add_zero] using hx
    have hy_mem : x + (y - x) ∈ I := by ring_nf; exact hy
    have heq := hind x hx 0 (y - x) h0_mem hy_mem
    simp only [expHom_apply, add_zero, add_sub_cancel] at heq
    have hfx_ne : f x ≠ 0 := (hf_pos x hx).ne'
    calc
      f x = f x / f x * f x := (div_mul_cancel₀ (f x) hfx_ne).symm
      _ = f y / f x * f x := by rw [heq]
      _ = f y := div_mul_cancel₀ (f y) hfx_ne
  · intro hconst x hx t₁ t₂ hxt₁ hxt₂
    simp only [expHom_apply, hconst (x + t₁) hxt₁ x hx, hconst (x + t₂) hxt₂ x hx]

/-- On a non-degenerate interval `I`, for a differentiable positive function `f`, the exponential
homogeneity function `expHom f` is independent of `t` if and only if `derivWithin f I` vanishes
identically on `I`. -/
theorem expHom_indep_t_iff_derivWithin_zero {I : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (hI_nontriv : I.Nontrivial)
    (hf_diff : DifferentiableOn ℝ f I) (hf_pos : ∀ x ∈ I, 0 < f x) :
    (∀ x ∈ I, ∀ t₁ t₂ : ℝ, x + t₁ ∈ I → x + t₂ ∈ I → expHom f x t₁ = expHom f x t₂) ↔
      ∀ x ∈ I, derivWithin f I x = 0 := by
  rw [expHom_indep_t_iff_isConst hf_pos]
  constructor
  · intro hconst x hx
    have hcongr : HasDerivWithinAt f 0 I x :=
      (hasDerivWithinAt_const x I (f x)).congr (fun y hy ↦ hconst y hy x hx) rfl
    exact hcongr.derivWithin (uniqueDiffOn_of_ordConnected_nontrivial hI hI_nontriv x hx)
  · exact isConst_of_derivWithin_eq_zero hI hf_diff

/-! ### Differentiable Logarithmic Homogeneity -/

/-- For a differentiable function `f` on an interval `I` containing `0`, the logarithmic
homogeneity function `logHom f` is independent of `x` (for `t > 0`) if and only if `f` is constant
on `I`. -/
theorem logHom_indep_x_iff_isConst_of_zero_mem {I : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (h0 : 0 ∈ I) (hf_diff : DifferentiableOn ℝ f I) :
    (∀ x ∈ I, ∀ y ∈ I, ∀ t > 0, t * x ∈ I → t * y ∈ I → logHom f x t = logHom f y t) ↔
      ∀ x ∈ I, ∀ y ∈ I, f x = f y := by
  constructor
  · intro hind
    have hscale : ∀ x ∈ I, ∀ t > 0, t * x ∈ I → f (t * x) = f x := by
      intro x hx t ht htx
      have h0t : t * 0 ∈ I := by simpa only [mul_zero] using h0
      have heq := hind x hx 0 h0 t ht htx h0t
      simp only [logHom_apply, mul_zero, sub_self] at heq
      linarith
    exact isConst_of_scale_invariant_zero_mem hI h0 hf_diff.continuousOn hscale
  · intro hconst x hx y hy t _ htx hty
    simp only [logHom_apply, hconst (t * x) htx x hx, hconst (t * y) hty y hy, sub_self]

/-- For a differentiable function `f` on an interval `I ⊆ (0, +∞)`, the logarithmic homogeneity
function `logHom f` is independent of `x` (for `t > 0`) if and only if
`f x = k * Real.log x + C` on `I` for constants `k, C : ℝ`. -/
theorem logHom_indep_x_iff_log_of_subset_Ioi {I : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (hI_pos : I ⊆ Set.Ioi 0) (hf_diff : DifferentiableOn ℝ f I) :
    (∀ x ∈ I, ∀ y ∈ I, ∀ t > 0, t * x ∈ I → t * y ∈ I → logHom f x t = logHom f y t) ↔
      ∃ k C : ℝ, ∀ x ∈ I, f x = k * Real.log x + C := by
  constructor
  · exact exists_log_linear_of_continuousOn_logHom_indep_x hI hI_pos hf_diff.continuousOn
  · rintro ⟨k, C, hf_eq⟩ x hx y hy t ht htx hty
    have hx_ne : x ≠ 0 := (hI_pos hx).ne'
    have hy_ne : y ≠ 0 := (hI_pos hy).ne'
    simp only [logHom_apply, hf_eq (t * x) htx, hf_eq x hx, hf_eq (t * y) hty, hf_eq y hy,
      Real.log_mul ht.ne' hx_ne, Real.log_mul ht.ne' hy_ne]
    ring

/-- For a differentiable function `f` on an interval `I ⊆ (-∞, 0)`, the logarithmic homogeneity
function `logHom f` is independent of `x` (for `t > 0`) if and only if
`f x = k * Real.log (-x) + C` on `I` for constants `k, C : ℝ`. -/
theorem logHom_indep_x_iff_log_neg_of_subset_Iio {I : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (hI_neg : I ⊆ Set.Iio 0) (hf_diff : DifferentiableOn ℝ f I) :
    (∀ x ∈ I, ∀ y ∈ I, ∀ t > 0, t * x ∈ I → t * y ∈ I → logHom f x t = logHom f y t) ↔
      ∃ k C : ℝ, ∀ x ∈ I, f x = k * Real.log (-x) + C := by
  constructor
  · intro hind
    let I' : Set ℝ := (fun u : ℝ ↦ -u) ⁻¹' I
    have hI'_ord : I'.OrdConnected :=
      ⟨fun _ hu _ hv _ hw ↦ hI.out hv hu ⟨neg_le_neg hw.2, neg_le_neg hw.1⟩⟩
    have hI'_pos : I' ⊆ Set.Ioi 0 := by
      intro u hu
      have hnu : -u < 0 := hI_neg hu
      change (0 : ℝ) < u
      linarith
    have hf'_diff : DifferentiableOn ℝ (fun u ↦ f (-u)) I' :=
      hf_diff.comp differentiable_neg.differentiableOn (fun _ hu ↦ hu)
    have hind' : ∀ u ∈ I', ∀ v ∈ I', ∀ t > 0, t * u ∈ I' → t * v ∈ I' →
        logHom (fun w ↦ f (-w)) u t = logHom (fun w ↦ f (-w)) v t := by
      intro u hu v hv t ht htu htv
      have htu' : t * (-u) ∈ I := by rw [mul_neg]; exact htu
      have htv' : t * (-v) ∈ I := by rw [mul_neg]; exact htv
      have heq := hind (-u) hu (-v) hv t ht htu' htv'
      simpa only [logHom_apply, mul_neg] using heq
    obtain ⟨k, C, hf'_eq⟩ :=
      (logHom_indep_x_iff_log_of_subset_Ioi hI'_ord hI'_pos hf'_diff).mp hind'
    refine ⟨k, C, fun x hx ↦ ?_⟩
    have hneg_mem : -x ∈ I' := by change -(-x) ∈ I; rwa [neg_neg]
    have hval := hf'_eq (-x) hneg_mem
    rwa [neg_neg] at hval
  · rintro ⟨k, C, hf_eq⟩ x hx y hy t ht htx hty
    have hx_pos : 0 < -x := neg_pos.mpr (hI_neg hx)
    have hy_pos : 0 < -y := neg_pos.mpr (hI_neg hy)
    have htx_eq : -(t * x) = t * (-x) := (mul_neg t x).symm
    have hty_eq : -(t * y) = t * (-y) := (mul_neg t y).symm
    simp only [logHom_apply, hf_eq (t * x) htx, hf_eq x hx, hf_eq (t * y) hty, hf_eq y hy,
      htx_eq, hty_eq, Real.log_mul ht.ne' hx_pos.ne', Real.log_mul ht.ne' hy_pos.ne']
    ring

private lemma subset_Ioi_or_subset_Iio_of_zero_notMem {I : Set ℝ}
    (hI : I.OrdConnected) (h0 : 0 ∉ I) : I ⊆ Set.Ioi 0 ∨ I ⊆ Set.Iio 0 := by
  by_cases hpos : I ⊆ Set.Ioi 0
  · exact Or.inl hpos
  · refine Or.inr (fun y hy ↦ ?_)
    obtain ⟨x, hx, hx_not_pos⟩ := Set.not_subset.mp hpos
    have hx_neg : x < 0 := lt_of_le_of_ne (le_of_not_gt hx_not_pos) (fun h ↦ h0 (h ▸ hx))
    by_contra hy_not_neg
    exact h0 (hI.out hx hy ⟨hx_neg.le, le_of_not_gt hy_not_neg⟩)

/-- For a differentiable function `f` on an interval `I` with `0 ∉ I`, the logarithmic homogeneity
function `logHom f` is independent of `x` (for `t > 0`) if and only if
`f x = k * Real.log |x| + C` on `I` for constants `k, C : ℝ` (matching `k * log x + C` when
`I ⊆ (0, +∞)` and `k * log (-x) + C` when `I ⊆ (-∞, 0)`). -/
theorem logHom_indep_x_iff_log_abs_of_zero_notMem {I : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (h0 : 0 ∉ I) (hf_diff : DifferentiableOn ℝ f I) :
    (∀ x ∈ I, ∀ y ∈ I, ∀ t > 0, t * x ∈ I → t * y ∈ I → logHom f x t = logHom f y t) ↔
      ∃ k C : ℝ, ∀ x ∈ I, f x = k * Real.log |x| + C := by
  rcases subset_Ioi_or_subset_Iio_of_zero_notMem hI h0 with hI_pos | hI_neg
  · rw [logHom_indep_x_iff_log_of_subset_Ioi hI hI_pos hf_diff]
    exact exists_congr fun k ↦ exists_congr fun C ↦ forall₂_congr fun x hx ↦ by
      rw [abs_of_pos (hI_pos hx)]
  · rw [logHom_indep_x_iff_log_neg_of_subset_Iio hI hI_neg hf_diff]
    exact exists_congr fun k ↦ exists_congr fun C ↦ forall₂_congr fun x hx ↦ by
      rw [abs_of_neg (hI_neg hx)]

/-- For a differentiable function `f` on an interval `I`, the logarithmic homogeneity function
`logHom f` is independent of `t > 0` if and only if `f` is constant on `I`. -/
theorem logHom_indep_t_iff_isConst_of_differentiableOn {I : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (hf_diff : DifferentiableOn ℝ f I) :
    (∀ x ∈ I, ∀ t₁ > 0, ∀ t₂ > 0, t₁ * x ∈ I → t₂ * x ∈ I → logHom f x t₁ = logHom f x t₂) ↔
      ∀ x ∈ I, ∀ y ∈ I, f x = f y := by
  constructor
  · intro hind
    have hscale : ∀ x ∈ I, ∀ t > 0, t * x ∈ I → f (t * x) = f x := by
      intro x hx t ht htx
      have h1x : (1 : ℝ) * x ∈ I := by simpa only [one_mul] using hx
      have heq := hind x hx 1 one_pos t ht h1x htx
      simp only [logHom_apply, one_mul, sub_self] at heq
      linarith
    by_cases h0 : (0 : ℝ) ∈ I
    · exact isConst_of_scale_invariant_zero_mem hI h0 hf_diff.continuousOn hscale
    · intro x hx y hy
      have hx_ne : x ≠ 0 := fun h ↦ h0 (h ▸ hx)
      have ht_pos : 0 < y / x := by
        rcases subset_Ioi_or_subset_Iio_of_zero_notMem hI h0 with hpos | hneg
        · exact div_pos (hpos hy) (hpos hx)
        · exact div_pos_of_neg_of_neg (hneg hy) (hneg hx)
      have htx_mem : y / x * x ∈ I := by rwa [div_mul_cancel₀ y hx_ne]
      have heq := hscale x hx (y / x) ht_pos htx_mem
      rwa [div_mul_cancel₀ y hx_ne, eq_comm] at heq
  · intro hconst x hx t₁ _ t₂ _ ht₁x ht₂x
    simp only [logHom_apply, hconst (t₁ * x) ht₁x x hx, hconst (t₂ * x) ht₂x x hx, sub_self]

end Papers.arxiv_2509_25227

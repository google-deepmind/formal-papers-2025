module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edgar Dobriban, "Solving a Research Problem
   in Mathematical Statistics with AI Assistance", arXiv:2511.18828v3,
   https://arxiv.org/abs/2511.18828v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Papers.arxiv_2511_18828.Defs

import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Smooth Base Densities, Divergence Perturbations, and KL Bounds

Explicit `C^∞` compactly supported base density `baseDensity p`, rescaled null density
`lowerBaseDensity p s L x₀`, and zero-mean divergence perturbation `perturbationBump p` on `ℝ^p`,
together with χ² and Kullback–Leibler divergence upper bounds for localized smooth perturbations
(`arXiv:2511.18828`, Sections 2.2 and 3.2).

## Main definitions and theorems

* `baseDensity`, `isProbDensity_baseDensity`, `isHolderSmooth_baseDensity`: `C^∞` compactly
  supported product probability density strictly positive on `[-1, 1]^p`.
* `perturbationField`, `perturbationBump`, `div_perturbationField_eq_perturbationBump`,
  `isHolderSmooth_perturbationBump`: `C^∞` vector field supported in `(-1, 1)^p` with zero-mean
  divergence equal to `1` at `0`.
* `lowerBaseDensity`, `isProbDensity_lowerBaseDensity`, `isHolderSmooth_lowerBaseDensity`,
  `localizedPerturbation`, `localizedPerturbationField`, `div_localizedPerturbationField_eq`:
  dilated null density with `s`-Hölder constant `≤ L / 2` and localized rescaled perturbations.
* `chiSqDiv_densityMeasure_le_of_eq_outside`,
  `klDiv_densityMeasure_add_localizedPerturbation_le`: χ² and KL divergence bounds on
  `densityMeasure`.
-/

public section

namespace Papers.arxiv_2511_18828

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology ContDiff

/-! ### Smooth compactly supported base density -/

/-- One-dimensional `C^∞` bump function equal to `1` on `[-1, 1]` and supported on `(-2, 2)`. -/
@[expose] noncomputable def baseBump1D : ContDiffBump (0 : ℝ) where
  rIn := 1; rOut := 2; rIn_pos := zero_lt_one; rIn_lt_rOut := one_lt_two

/-- Normalized one-dimensional `C^∞` probability density `baseBump1D.normed volume`. -/
@[expose] noncomputable def baseDensity1D : ℝ → ℝ := baseBump1D.normed volume

private lemma baseDensity1D_eq_on_Icc {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    baseDensity1D t = (∫ u : ℝ, baseBump1D u)⁻¹ := by
  rw [baseDensity1D, ContDiffBump.normed_def, baseBump1D.one_of_mem_closedBall
    (by simpa [baseBump1D, dist_zero_right, Real.norm_eq_abs, abs_le] using ht), one_div]

private lemma baseDensity1D_le (t : ℝ) : baseDensity1D t ≤ (∫ u : ℝ, baseBump1D u)⁻¹ := by
  rw [baseDensity1D, ContDiffBump.normed_def, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr baseBump1D.integral_pos.le) baseBump1D.le_one

private lemma baseDensity1D_eq_zero_of_le_abs {t : ℝ} (ht : 2 ≤ |t|) : baseDensity1D t = 0 := by
  rw [baseDensity1D, ContDiffBump.normed_def, baseBump1D.zero_of_le_dist
    (by simpa [baseBump1D, dist_zero_right, Real.norm_eq_abs] using ht), zero_div]

/-- Explicit `C^∞` compactly supported product probability density on `EuclideanSpace ℝ (Fin p)`. -/
@[expose] noncomputable def baseDensity (p : ℕ) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ∏ i : Fin p, baseDensity1D (x i)

/-- Uniform positive lower bound of `baseDensity p` on `[-1, 1]^p`. -/
@[expose] noncomputable def baseLowerBound (p : ℕ) : ℝ := (∫ u : ℝ, baseBump1D u)⁻¹ ^ p

/-- Uniform positive upper bound of `baseDensity p` on `EuclideanSpace ℝ (Fin p)`. -/
@[expose] noncomputable def baseUpperBound (p : ℕ) : ℝ := (∫ u : ℝ, baseBump1D u)⁻¹ ^ p

lemma baseLowerBound_pos (p : ℕ) : 0 < baseLowerBound p :=
  pow_pos (inv_pos.mpr baseBump1D.integral_pos) p
lemma baseUpperBound_pos (p : ℕ) : 0 < baseUpperBound p := baseLowerBound_pos p
lemma baseDensity_nonneg (p : ℕ) (x : EuclideanSpace ℝ (Fin p)) : 0 ≤ baseDensity p x :=
  Finset.prod_nonneg fun _ _ ↦ baseBump1D.nonneg_normed _
lemma baseDensity_le_baseUpperBound (p : ℕ) (x : EuclideanSpace ℝ (Fin p)) :
    baseDensity p x ≤ baseUpperBound p := by
  unfold baseDensity baseUpperBound
  have hpow : (∫ u : ℝ, baseBump1D u)⁻¹ ^ p = ∏ _ : Fin p, (∫ u : ℝ, baseBump1D u)⁻¹ := by simp
  rw [hpow]
  induction (Finset.univ : Finset (Fin p)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (baseDensity1D_le (x a)) ih
        (Finset.prod_nonneg fun _ _ ↦ baseBump1D.nonneg_normed _)
        (inv_nonneg.mpr baseBump1D.integral_pos.le)

lemma baseLowerBound_le_baseDensity {p : ℕ} {x : EuclideanSpace ℝ (Fin p)}
    (hx : ∀ i, x i ∈ Icc (-1 : ℝ) 1) : baseLowerBound p ≤ baseDensity p x := by
  unfold baseDensity baseLowerBound
  rw [Finset.prod_congr rfl fun i _ ↦ baseDensity1D_eq_on_Icc (hx i),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma baseDensity_eq_zero_of_exists_le_abs {p : ℕ} {x : EuclideanSpace ℝ (Fin p)}
    (hx : ∃ i, 2 ≤ |x i|) : baseDensity p x = 0 := by
  obtain ⟨i, hi⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (baseDensity1D_eq_zero_of_le_abs hi)

lemma contDiff_baseDensity (p : ℕ) : ContDiff ℝ ∞ (baseDensity p) :=
  contDiff_prod fun i _ ↦
    show ContDiff ℝ ∞ ((baseBump1D.normed volume) ∘ (EuclideanSpace.proj i)) from
      baseBump1D.contDiff_normed.comp ((EuclideanSpace.proj i).contDiff (𝕜 := ℝ))

private lemma hasCompactSupport_of_coord_le {p : ℕ} {F : Type*} [Zero F]
    {f : EuclideanSpace ℝ (Fin p) → F} {R : ℝ} (hR : 0 < R)
    (hvan : ∀ x : EuclideanSpace ℝ (Fin p), (∃ i, R ≤ |x i|) → f x = 0) :
    HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin p)) (R * Real.sqrt p)) fun x hx ↦ ?_
  rw [Function.mem_support] at hx; rw [Metric.mem_closedBall, dist_zero_right]
  have hcoord : ∀ i : Fin p, ‖x i‖ ≤ R := fun i ↦ by
    by_contra hlt; push Not at hlt; rw [Real.norm_eq_abs] at hlt
    exact hx (hvan x ⟨i, hlt.le⟩)
  have hsq : ‖x‖ ^ 2 ≤ (R * Real.sqrt p) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
    exact (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2).trans_eq
      (by simp [mul_comm])
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

lemma hasCompactSupport_baseDensity (p : ℕ) : HasCompactSupport (baseDensity p) :=
  hasCompactSupport_of_coord_le zero_lt_two fun _ hx ↦ baseDensity_eq_zero_of_exists_le_abs hx

private lemma integral_prod_euclideanSpace {p : ℕ} (g : Fin p → ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin p), ∏ i : Fin p, g i (x i) = ∏ i : Fin p, ∫ t : ℝ, g i t :=
  ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin p)).integral_comp'
    (fun y : Fin p → ℝ ↦ ∏ i : Fin p, g i (y i))).trans (integral_fintype_prod_volume_eq_prod g)

lemma isProbDensity_baseDensity (p : ℕ) : IsProbDensity (baseDensity p) := by
  refine ⟨baseDensity_nonneg p,
    (contDiff_baseDensity p).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_baseDensity p), ?_⟩
  simp only [baseDensity]; rw [integral_prod_euclideanSpace]
  simp [baseDensity1D, baseBump1D.integral_normed]

private lemma exists_norm_le_of_continuous_hasCompactSupport {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {f : E → F}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn hf_supp hf_cont.norm.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (by simpa using hC x hx : ‖f x‖ ≤ C).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]; exact le_max_right _ _

/-- Any `C^∞` compactly supported real-valued function on `EuclideanSpace ℝ (Fin p)` is
`s`-Hölder smooth for every `s > 0`. -/
theorem exists_isHolderSmooth_of_contDiff_hasCompactSupport {p : ℕ} {s : ℝ} (hs : 0 < s)
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf_cd : ContDiff ℝ ∞ f)
    (hf_supp : HasCompactSupport f) :
    ∃ L > 0, IsHolderSmooth s L f := by
  set l := holderOrder s; set g := iteratedFDeriv ℝ l f
  have hg_cd : ContDiff ℝ ∞ g := hf_cd.iteratedFDeriv_right (m := ∞) (by simp)
  have hg_supp : HasCompactSupport g := hf_supp.iteratedFDeriv l
  obtain ⟨C₀, -, hC₀⟩ := exists_norm_le_of_continuous_hasCompactSupport hg_cd.continuous hg_supp
  obtain ⟨C₁, -, hC₁⟩ := exists_norm_le_of_continuous_hasCompactSupport
    (hg_cd.fderiv_right (m := ∞) (by simp)).continuous (hg_supp.fderiv (𝕜 := ℝ))
  set L := max (max C₁ (2 * C₀)) 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨L, hL_pos, hs, hL_pos, hf_cd.of_le (by simp), fun x y ↦ ?_⟩
  set α := s - (l : ℝ)
  have hα_pos : 0 < α := sub_pos.mpr (holderOrder_lt hs)
  have hα_le : α ≤ 1 := by linarith [le_holderOrder_add_one hs]
  by_cases hxy : ‖x - y‖ ≤ 1
  · have hlip : ‖g x - g y‖ ≤ C₁ * ‖x - y‖ := by
      simpa [norm_sub_rev] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ (hg_cd.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable one_ne_zero z)
        (fun z _ ↦ hC₁ z) (mem_univ y) (mem_univ x)
    have hrpow : ‖x - y‖ ≤ ‖x - y‖ ^ α := by
      rcases eq_or_ne x y with rfl | hne
      · simp [hα_pos.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge
          (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) hxy hα_le
    exact hlip.trans ((mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hrpow hL_pos.le))
  · push Not at hxy
    calc ‖g x - g y‖ ≤ ‖g x‖ + ‖g y‖ := norm_sub_le _ _
      _ ≤ C₀ + C₀ := add_le_add (hC₀ x) (hC₀ y)
      _ ≤ L * 1 := by
          linarith [show 2 * C₀ ≤ L from (le_max_right _ _).trans (le_max_left _ _)]
      _ ≤ L * ‖x - y‖ ^ α :=
          mul_le_mul_of_nonneg_left (Real.one_le_rpow hxy.le hα_pos.le) hL_pos.le

private noncomputable def smoothCompactHolderConst {p : ℕ} (s : ℝ)
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hcd : ContDiff ℝ ∞ f)
    (hsupp : HasCompactSupport f) : ℝ := by
  classical
  exact if hs : 0 < s then
    Classical.choose (exists_isHolderSmooth_of_contDiff_hasCompactSupport hs hcd hsupp) else 1
private lemma smoothCompactHolderConst_pos {p : ℕ} (s : ℝ)
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hcd : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) :
    0 < smoothCompactHolderConst s hcd hsupp := by
  classical
  unfold smoothCompactHolderConst; split_ifs with hs
  · exact
      (Classical.choose_spec (exists_isHolderSmooth_of_contDiff_hasCompactSupport hs hcd hsupp)).1
  · exact zero_lt_one
private lemma isHolderSmooth_smoothCompact {p : ℕ} {s : ℝ} (hs : 0 < s)
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hcd : ContDiff ℝ ∞ f) (hsupp : HasCompactSupport f) :
    IsHolderSmooth s (smoothCompactHolderConst s hcd hsupp) f := by
  classical
  unfold smoothCompactHolderConst; rw [dite_eq_left hs]
  exact (Classical.choose_spec (exists_isHolderSmooth_of_contDiff_hasCompactSupport hs hcd hsupp)).2

/-- Explicit positive `s`-Hölder constant for `baseDensity p`. -/
noncomputable def baseHolderConst (p : ℕ) (s : ℝ) : ℝ :=
  smoothCompactHolderConst s (contDiff_baseDensity p) (hasCompactSupport_baseDensity p)
lemma baseHolderConst_pos (p : ℕ) (s : ℝ) : 0 < baseHolderConst p s :=
  smoothCompactHolderConst_pos s (contDiff_baseDensity p) (hasCompactSupport_baseDensity p)
lemma isHolderSmooth_baseDensity (p : ℕ) {s : ℝ} (hs : 0 < s) :
    IsHolderSmooth s (baseHolderConst p s) (baseDensity p) :=
  isHolderSmooth_smoothCompact hs (contDiff_baseDensity p) (hasCompactSupport_baseDensity p)
attribute [irreducible] baseHolderConst

/-! ### Smooth compactly supported zero-mean divergence perturbation -/

/-- One-dimensional `C^∞` bump equal to `1` on `[-1/2, 1/2]` and supported on `(-1, 1)`. -/
@[expose] noncomputable def pertBump1D : ContDiffBump (0 : ℝ) where
  rIn := 2⁻¹; rOut := 1; rIn_pos := (by norm_num); rIn_lt_rOut := (by norm_num)

/-- One-dimensional `C^∞` primitive `t ↦ t * pertBump1D t` supported on `(-1, 1)`. -/
@[expose] noncomputable def pertField1D (t : ℝ) : ℝ := t * pertBump1D t

/-- Derivative of `pertField1D`, yielding a `C^∞` zero-mean function supported on `(-1, 1)`. -/
@[expose] noncomputable def pertBump1DDeriv (t : ℝ) : ℝ := deriv pertField1D t

private lemma contDiff_pertField1D : ContDiff ℝ ∞ pertField1D :=
  contDiff_id.mul pertBump1D.contDiff

private lemma pertField1D_eq_zero_of_le_abs {t : ℝ} (ht : 1 ≤ |t|) : pertField1D t = 0 := by
  rw [pertField1D,
    pertBump1D.zero_of_le_dist (by simpa [pertBump1D, dist_zero_right, Real.norm_eq_abs] using ht),
    mul_zero]

private lemma contDiff_pertBump1DDeriv : ContDiff ℝ ∞ pertBump1DDeriv := by
  have heq : pertBump1DDeriv = fun t ↦ fderiv ℝ pertField1D t 1 := funext fun t ↦
    ((contDiff_pertField1D.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable
      one_ne_zero t).hasFDerivAt.hasDerivAt.deriv
  rw [heq]; exact (contDiff_pertField1D.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma pertBump1DDeriv_zero : pertBump1DDeriv 0 = 1 := by
  have hev : pertField1D =ᶠ[𝓝 0] fun t : ℝ ↦ t := by
    filter_upwards [pertBump1D.eventuallyEq_one] with t ht; simp [pertField1D, ht]
  rw [pertBump1DDeriv, hev.deriv_eq, deriv_id'']

private lemma pertBump1DDeriv_eq_zero_of_gt_abs {t : ℝ} (ht : 1 < |t|) :
    pertBump1DDeriv t = 0 := by
  have hev : pertField1D =ᶠ[𝓝 t] fun _ : ℝ ↦ 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with u hu
    exact pertField1D_eq_zero_of_le_abs hu.le
  rw [pertBump1DDeriv, hev.deriv_eq, deriv_const]

private lemma pertBump1DDeriv_eq_zero_of_le_abs {t : ℝ} (ht : 1 ≤ |t|) :
    pertBump1DDeriv t = 0 := by
  rcases ht.eq_or_lt with heq | hlt
  · let dir : ℝ := if 0 ≤ t then 1 else -1
    have hlim : Tendsto (fun k : ℕ ↦ t + ((k : ℝ) + 1)⁻¹ * dir) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul tendsto_const_nhds)
    have hval : ∀ k : ℕ, pertBump1DDeriv (t + ((k : ℝ) + 1)⁻¹ * dir) = 0 := fun k ↦ by
      refine pertBump1DDeriv_eq_zero_of_gt_abs ?_
      have hk : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      dsimp [dir]; split_ifs at * with ht0
      · rw [abs_of_nonneg ht0] at heq; rw [abs_of_pos (by linarith)]; linarith
      · push Not at ht0; rw [abs_of_neg ht0] at heq; rw [abs_of_neg (by linarith)]; linarith
    have hcomp := contDiff_pertBump1DDeriv.continuous.continuousAt.tendsto.comp hlim
    simp_rw [Function.comp_def, hval] at hcomp
    exact tendsto_nhds_unique hcomp tendsto_const_nhds
  · exact pertBump1DDeriv_eq_zero_of_gt_abs hlt

private lemma integral_pertBump1DDeriv : ∫ t : ℝ, pertBump1DDeriv t = 0 := by
  have hsupp : ∀ t ∉ Icc (-2 : ℝ) 2, pertBump1DDeriv t = 0 := fun t ht ↦
    pertBump1DDeriv_eq_zero_of_le_abs (by
      rw [mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h1 | h2 <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;>
        linarith)
  have hcd : ContDiff ℝ 1 pertField1D := contDiff_pertField1D.of_le (by simp)
  have hint : IntervalIntegrable (fun t ↦ deriv pertField1D t) volume (-2) 2 :=
    contDiff_pertBump1DDeriv.continuous.intervalIntegrable (-2) 2
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  simp only [pertBump1DDeriv]
  rw [intervalIntegral.integral_deriv_eq_sub (fun x _ ↦ hcd.differentiable one_ne_zero x) hint,
    pertField1D_eq_zero_of_le_abs (by norm_num),
    pertField1D_eq_zero_of_le_abs (by norm_num), sub_self]

/-- Explicit `C^∞` vector field on `EuclideanSpace ℝ (Fin p)` supported in `(-1, 1)^p` whose
divergence generates the zero-mean perturbation `perturbationBump p`. -/
@[expose] noncomputable def perturbationField (p : ℕ) (x : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  if hp : 1 ≤ p then
    let i₀ : Fin p := ⟨0, hp⟩
    WithLp.toLp 2 fun i ↦
      if i = i₀ then pertField1D (x i₀) * ∏ j ∈ Finset.univ.erase i₀, pertBump1D (x j) else 0
  else 0

/-- Divergence of `perturbationField p` on `EuclideanSpace ℝ (Fin p)`: smooth, supported in
`(-1, 1)^p`, zero-mean, and equal to `1` at `0` for `p ≥ 1`. -/
@[expose] noncomputable def perturbationBump (p : ℕ) (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  if hp : 1 ≤ p then
    let i₀ : Fin p := ⟨0, hp⟩
    pertBump1DDeriv (x i₀) * ∏ j ∈ Finset.univ.erase i₀, pertBump1D (x j)
  else 0

lemma contDiff_perturbationField (p : ℕ) : ContDiff ℝ ∞ (perturbationField p) := by
  unfold perturbationField; split_ifs with hp
  · refine (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp ?_
    rw [contDiff_pi]; intro i; split_ifs with hi
    · exact (show ContDiff ℝ ∞ (pertField1D ∘ (EuclideanSpace.proj (⟨0, hp⟩ : Fin p))) from
          contDiff_pertField1D.comp
            ((EuclideanSpace.proj (⟨0, hp⟩ : Fin p)).contDiff (𝕜 := ℝ))).mul
        (contDiff_prod fun j _ ↦
          show ContDiff ℝ ∞ ((pertBump1D : ℝ → ℝ) ∘ (EuclideanSpace.proj j)) from
            pertBump1D.contDiff.comp ((EuclideanSpace.proj j).contDiff (𝕜 := ℝ)))
    · exact contDiff_const
  · exact contDiff_const

private lemma pertProd_eq_zero_of_exists_le_abs {p : ℕ} (hp : 1 ≤ p)
    {g : ℝ → ℝ} (hg : ∀ t, 1 ≤ |t| → g t = 0)
    {x : EuclideanSpace ℝ (Fin p)} (hx : ∃ i, 1 ≤ |x i|) :
    g (x ⟨0, hp⟩) * ∏ j ∈ Finset.univ.erase ⟨0, hp⟩, pertBump1D (x j) = 0 := by
  obtain ⟨k, hk⟩ := hx
  by_cases hk0 : k = ⟨0, hp⟩
  · subst hk0; rw [hg _ hk, zero_mul]
  · have hzero : pertBump1D (x k) = 0 := pertBump1D.zero_of_le_dist
      (by simpa [pertBump1D, dist_zero_right, Real.norm_eq_abs] using hk)
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk0, Finset.mem_univ k⟩) hzero, mul_zero]

lemma perturbationField_eq_zero_of_exists_le_abs {p : ℕ} {x : EuclideanSpace ℝ (Fin p)}
    (hx : ∃ i, 1 ≤ |x i|) : perturbationField p x = 0 := by
  unfold perturbationField; split_ifs with hp
  · ext i; simp only [PiLp.zero_apply]; split_ifs with hi
    · exact pertProd_eq_zero_of_exists_le_abs hp (fun _ ↦ pertField1D_eq_zero_of_le_abs) hx
    · rfl
  · rfl

lemma hasCompactSupport_perturbationField (p : ℕ) : HasCompactSupport (perturbationField p) :=
  hasCompactSupport_of_coord_le zero_lt_one fun _ hx ↦ perturbationField_eq_zero_of_exists_le_abs hx

lemma perturbationBump_zero {p : ℕ} (hp : 1 ≤ p) : perturbationBump p 0 = 1 := by
  unfold perturbationBump; rw [dite_eq_left hp]; dsimp only
  rw [show (0 : EuclideanSpace ℝ (Fin p)) ⟨0, hp⟩ = 0 from rfl, pertBump1DDeriv_zero, one_mul]
  exact Finset.prod_eq_one fun j _ ↦
    pertBump1D.one_of_mem_closedBall (Metric.mem_closedBall_self pertBump1D.rIn_pos.le)

lemma perturbationBump_eq_zero_of_exists_le_abs {p : ℕ} {x : EuclideanSpace ℝ (Fin p)}
    (hx : ∃ i, 1 ≤ |x i|) : perturbationBump p x = 0 := by
  unfold perturbationBump; split_ifs with hp
  · exact pertProd_eq_zero_of_exists_le_abs hp (fun _ ↦ pertBump1DDeriv_eq_zero_of_le_abs) hx
  · rfl

lemma contDiff_perturbationBump (p : ℕ) : ContDiff ℝ ∞ (perturbationBump p) := by
  unfold perturbationBump; split_ifs with hp
  · exact (show ContDiff ℝ ∞ (pertBump1DDeriv ∘ (EuclideanSpace.proj (⟨0, hp⟩ : Fin p))) from
        contDiff_pertBump1DDeriv.comp
          ((EuclideanSpace.proj (⟨0, hp⟩ : Fin p)).contDiff (𝕜 := ℝ))).mul
      (contDiff_prod fun j _ ↦
        show ContDiff ℝ ∞ ((pertBump1D : ℝ → ℝ) ∘ (EuclideanSpace.proj j)) from
          pertBump1D.contDiff.comp ((EuclideanSpace.proj j).contDiff (𝕜 := ℝ)))
  · exact contDiff_const

lemma hasCompactSupport_perturbationBump (p : ℕ) : HasCompactSupport (perturbationBump p) :=
  hasCompactSupport_of_coord_le zero_lt_one fun _ hx ↦ perturbationBump_eq_zero_of_exists_le_abs hx

lemma integral_perturbationBump (p : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin p), perturbationBump p x = 0 := by
  unfold perturbationBump; split_ifs with hp
  · set i₀ : Fin p := ⟨0, hp⟩
    let g : Fin p → ℝ → ℝ := fun i t ↦ if i = i₀ then pertBump1DDeriv t else pertBump1D t
    have heq : (fun x : EuclideanSpace ℝ (Fin p) ↦
          pertBump1DDeriv (x i₀) * ∏ j ∈ Finset.univ.erase i₀, pertBump1D (x j)) =
        fun x ↦ ∏ i : Fin p, g i (x i) := by
      ext x; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
      simp only [g, ↓reduceIte]; congr 1
      exact Finset.prod_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    rw [heq, integral_prod_euclideanSpace g,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    simp [g, integral_pertBump1DDeriv]
  · simp

lemma integral_perturbationBump_sq_pos {p : ℕ} (hp : 1 ≤ p) :
    0 < ∫ x : EuclideanSpace ℝ (Fin p), perturbationBump p x ^ 2 := by
  have hsupp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin p) ↦ perturbationBump p x ^ 2) :=
    (hasCompactSupport_perturbationBump p).comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin p) ↦ perturbationBump p x ^ 2) :=
    (contDiff_perturbationBump p).continuous.pow 2
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ sq_nonneg _)
    (hcont.integrable_of_hasCompactSupport hsupp)]
  exact (hcont.isOpen_support).measure_pos volume ⟨0, by
    rw [Function.mem_support, perturbationBump_zero hp]; norm_num⟩

lemma div_perturbationField_eq_perturbationBump {p : ℕ} (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin p)) :
    ∑ i : Fin p,
      fderiv ℝ (fun y ↦ (perturbationField p y) i) x (EuclideanSpace.single i 1) =
        perturbationBump p x := by
  set i₀ : Fin p := ⟨0, hp⟩
  rw [Finset.sum_eq_single i₀]
  · have hcoord : (fun y : EuclideanSpace ℝ (Fin p) ↦ (perturbationField p y) i₀) =
        (pertField1D ∘ EuclideanSpace.proj i₀) *
          fun y ↦ ∏ j ∈ Finset.univ.erase i₀, pertBump1D (y j) := funext fun y ↦ by
      simp [perturbationField, hp, i₀]
    rw [hcoord]
    have hdiff₁ : HasDerivAt pertField1D (pertBump1DDeriv (x i₀)) (x i₀) :=
      ((contDiff_pertField1D.of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable
        one_ne_zero (x i₀)).hasDerivAt
    have hf₂ : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin p) ↦ ∏ j ∈ Finset.univ.erase i₀, pertBump1D (y j)) x :=
      ((contDiff_prod (t := Finset.univ.erase i₀) fun j _ ↦
        show ContDiff ℝ ∞ ((pertBump1D : ℝ → ℝ) ∘ (EuclideanSpace.proj j)) from
          pertBump1D.contDiff.comp ((EuclideanSpace.proj j).contDiff (𝕜 := ℝ))).of_le
          (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).differentiable one_ne_zero x
    rw [((hdiff₁.comp_hasFDerivAt x (EuclideanSpace.proj i₀).hasFDerivAt).mul
      hf₂.hasFDerivAt).fderiv]
    simp only [add_apply, smul_apply, PiLp.proj_apply, PiLp.single_apply, ↓reduceIte,
      smul_eq_mul, mul_one]
    have hprod_deriv :
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin p) ↦ ∏ j ∈ Finset.univ.erase i₀, pertBump1D (y j)) x
          (EuclideanSpace.single i₀ (1 : ℝ)) = 0 := by
      let γ : ℝ → EuclideanSpace ℝ (Fin p) := fun t ↦ x + t • EuclideanSpace.single i₀ (1 : ℝ)
      have hγ : HasDerivAt γ (EuclideanSpace.single i₀ (1 : ℝ)) 0 := by
        simpa [γ] using
          ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i₀ (1 : ℝ))).const_add x
      let φ : EuclideanSpace ℝ (Fin p) → ℝ :=
        fun y ↦ ∏ j ∈ Finset.univ.erase i₀, pertBump1D (y j)
      have hconst : (fun t : ℝ ↦ φ (γ t)) = fun _ ↦ φ x := funext fun t ↦
        Finset.prod_congr rfl fun j hj ↦ by simp [γ, (Finset.mem_erase.mp hj).1]
      have hφ0 : HasFDerivAt φ (fderiv ℝ φ x) (γ 0) := by simpa [γ] using hf₂.hasFDerivAt
      exact (hφ0.comp_hasDerivAt 0 hγ).unique
        (by simpa [Function.comp_def, hconst] using hasDerivAt_const 0 (φ x))
    rw [hprod_deriv, mul_zero, zero_add, mul_comm]; simp [perturbationBump, hp, i₀]
  · intro i _ hi
    rw [show (fun y : EuclideanSpace ℝ (Fin p) ↦ (perturbationField p y) i) = fun _ ↦ 0 from
      funext fun y ↦ by simp [perturbationField, hp, i₀, hi], fderiv_const_apply]; simp
  · intro hnot; exact absurd (Finset.mem_univ i₀) hnot

/-- Explicit positive `s`-Hölder constant for `perturbationBump p`. -/
noncomputable def perturbationHolderConst (p : ℕ) (s : ℝ) : ℝ :=
  smoothCompactHolderConst s (contDiff_perturbationBump p) (hasCompactSupport_perturbationBump p)
lemma perturbationHolderConst_pos (p : ℕ) (s : ℝ) : 0 < perturbationHolderConst p s :=
  smoothCompactHolderConst_pos s (contDiff_perturbationBump p)
    (hasCompactSupport_perturbationBump p)
lemma isHolderSmooth_perturbationBump (p : ℕ) {s : ℝ} (hs : 0 < s) :
    IsHolderSmooth s (perturbationHolderConst p s) (perturbationBump p) :=
  isHolderSmooth_smoothCompact hs (contDiff_perturbationBump p)
    (hasCompactSupport_perturbationBump p)

/-- Uniform upper bound on `|perturbationBump p x|`. -/
noncomputable def perturbationSupBound (p : ℕ) : ℝ := by
  classical
  exact max (Classical.choose (exists_norm_le_of_continuous_hasCompactSupport
    (contDiff_perturbationBump p).continuous (hasCompactSupport_perturbationBump p))) 1
lemma perturbationSupBound_pos (p : ℕ) : 0 < perturbationSupBound p := by
  classical
  unfold perturbationSupBound; exact lt_of_lt_of_le zero_lt_one (le_max_right _ _)
lemma abs_perturbationBump_le (p : ℕ) (x : EuclideanSpace ℝ (Fin p)) :
    |perturbationBump p x| ≤ perturbationSupBound p := by
  classical
  unfold perturbationSupBound
  have h := (Classical.choose_spec (exists_norm_le_of_continuous_hasCompactSupport
    (contDiff_perturbationBump p).continuous (hasCompactSupport_perturbationBump p))).2 x
  rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left _ _)
attribute [irreducible] perturbationHolderConst perturbationSupBound

/-! ### Rescaled base density and localized perturbations -/

private lemma iteratedFDeriv_comp_smul_sub {p : ℕ} (l : ℕ) (a : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : ContDiff ℝ ∞ f) (x : EuclideanSpace ℝ (Fin p)) :
    iteratedFDeriv ℝ l (fun z ↦ f (a • (z - x₀))) x =
      a ^ l • iteratedFDeriv ℝ l f (a • (x - x₀)) := by
  let g : EuclideanSpace ℝ (Fin p) → ℝ := fun w ↦ f (a • w)
  change iteratedFDeriv ℝ l (fun z ↦ g (z - x₀)) x = _
  rw [iteratedFDeriv_comp_sub l x₀ x, iteratedFDeriv_comp_const_smul a (hf.of_le (by simp))]

private lemma isHolderSmooth_const_mul_comp_smul_sub {p : ℕ} {s Lf c a : ℝ}
    (hc : 0 < c) (ha : 0 < a) (x₀ : EuclideanSpace ℝ (Fin p))
    {f : EuclideanSpace ℝ (Fin p) → ℝ} (hf_cd : ContDiff ℝ ∞ f) (hf_hol : IsHolderSmooth s Lf f) :
    IsHolderSmooth s (c * a ^ s * Lf) (fun z ↦ c * f (a • (z - x₀))) := by
  obtain ⟨hs, hLf, -, hlip⟩ := hf_hol
  set l := holderOrder s
  have hg_cd : ContDiff ℝ l (fun w : EuclideanSpace ℝ (Fin p) ↦ f (a • (w - x₀))) :=
    (hf_cd.of_le (by simp)).comp ((contDiff_id.sub contDiff_const).const_smul a)
  refine ⟨hs, by positivity, contDiff_const.mul hg_cd, fun x y ↦ ?_⟩
  have hderiv (z : EuclideanSpace ℝ (Fin p)) :
      iteratedFDeriv ℝ l (fun w ↦ c * f (a • (w - x₀))) z =
        (c * a ^ l) • iteratedFDeriv ℝ l f (a • (z - x₀)) := by
    change iteratedFDeriv ℝ l (c • fun w ↦ f (a • (w - x₀))) z = _
    rw [iteratedFDeriv_const_smul_apply hg_cd.contDiffAt,
      iteratedFDeriv_comp_smul_sub l a x₀ hf_cd z, smul_smul]
  rw [hderiv x, hderiv y, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hdiff : a • (x - x₀) - a • (y - x₀) = a • (x - y) := by
    rw [← smul_sub, sub_sub_sub_cancel_right]
  refine (mul_le_mul_of_nonneg_left (hlip _ _) (by positivity)).trans_eq ?_
  rw [hdiff, norm_smul, Real.norm_of_nonneg ha.le, Real.mul_rpow ha.le (norm_nonneg _),
    ← Real.rpow_natCast a l,
    show c * a ^ (l : ℝ) * (Lf * (a ^ (s - (l : ℝ)) * ‖x - y‖ ^ (s - (l : ℝ)))) =
      c * (a ^ (l : ℝ) * a ^ (s - (l : ℝ))) * Lf * ‖x - y‖ ^ (s - (holderOrder s : ℝ)) by ring,
    ← Real.rpow_add ha, add_sub_cancel]

lemma isHolderSmooth_add {p : ℕ} {s L₁ L₂ : ℝ} {f₁ f₂ : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf₁ : IsHolderSmooth s L₁ f₁) (hf₂ : IsHolderSmooth s L₂ f₂) :
    IsHolderSmooth s (L₁ + L₂) (fun x ↦ f₁ x + f₂ x) := by
  obtain ⟨hs, hL₁, hcd₁, hlip₁⟩ := hf₁; obtain ⟨-, hL₂, hcd₂, hlip₂⟩ := hf₂
  set l := holderOrder s
  refine ⟨hs, add_pos hL₁ hL₂, hcd₁.add hcd₂, fun x y ↦ ?_⟩
  change ‖iteratedFDeriv ℝ l (f₁ + f₂) x - iteratedFDeriv ℝ l (f₁ + f₂) y‖ ≤ _
  rw [iteratedFDeriv_add_apply hcd₁.contDiffAt hcd₂.contDiffAt,
    iteratedFDeriv_add_apply hcd₁.contDiffAt hcd₂.contDiffAt, add_sub_add_comm]
  linarith [norm_add_le (iteratedFDeriv ℝ l f₁ x - iteratedFDeriv ℝ l f₁ y)
    (iteratedFDeriv ℝ l f₂ x - iteratedFDeriv ℝ l f₂ y), hlip₁ x y, hlip₂ x y]

private lemma integrable_const_mul_comp_smul_sub {p : ℕ} {c a : ℝ} (ha : 0 < a)
    (x₀ : EuclideanSpace ℝ (Fin p)) {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : Integrable f volume) :
    Integrable (fun z : EuclideanSpace ℝ (Fin p) ↦ c * f (a • (z - x₀))) volume := by
  have hint_map : Integrable f (Measure.map (fun z : EuclideanSpace ℝ (Fin p) ↦ a • z) volume) := by
    rw [Measure.map_addHaar_smul volume ha.ne']; exact hf.smul_measure ENNReal.ofReal_ne_top
  exact ((integrable_map_measure hint_map.aestronglyMeasurable
    (measurable_const_smul a).aemeasurable).mp hint_map |>.comp_sub_right x₀).const_mul c

lemma integral_const_mul_comp_smul_sub {p : ℕ} {c a : ℝ} (ha : 0 < a)
    (x₀ : EuclideanSpace ℝ (Fin p)) {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : Integrable f volume) :
    ∫ z : EuclideanSpace ℝ (Fin p), c * f (a • (z - x₀)) = c * a ^ (-(p : ℝ)) * ∫ y, f y := by
  rw [integral_const_mul, integral_sub_right_eq_self (fun z ↦ f (a • z)) x₀]
  have hint_map : Integrable f (Measure.map (fun z : EuclideanSpace ℝ (Fin p) ↦ a • z) volume) := by
    rw [Measure.map_addHaar_smul volume ha.ne']; exact hf.smul_measure ENNReal.ofReal_ne_top
  rw [← integral_map (measurable_const_smul a).aemeasurable hint_map.aestronglyMeasurable,
    Measure.map_addHaar_smul volume ha.ne', integral_smul_measure, finrank_euclideanSpace_fin,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_pos (inv_pos.mpr (pow_pos ha p)),
    smul_eq_mul, ← Real.rpow_natCast a p, ← Real.rpow_neg ha.le]; ring

/-- Spatial dilation `h₀ ≥ 1` making `lowerBaseDensity` have `s`-Hölder constant at most `L / 2`. -/
noncomputable def lowerBaseScale (p : ℕ) (s L : ℝ) : ℝ :=
  max 1 ((2 * baseHolderConst p s / L) ^ (((p : ℝ) + s)⁻¹))

lemma one_le_lowerBaseScale (p : ℕ) (s L : ℝ) : 1 ≤ lowerBaseScale p s L := le_max_left _ _
lemma lowerBaseScale_pos (p : ℕ) (s L : ℝ) : 0 < lowerBaseScale p s L :=
  lt_of_lt_of_le zero_lt_one (one_le_lowerBaseScale p s L)

/-- Shifted and dilated null density `f₀` centered at `x₀` with `s`-Hölder constant `≤ L / 2`. -/
@[expose] noncomputable def lowerBaseDensity (p : ℕ) (s L : ℝ) (x₀ : EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (lowerBaseScale p s L) ^ (-(p : ℝ)) * baseDensity p ((lowerBaseScale p s L)⁻¹ • (x - x₀))

/-- Positive lower bound of `lowerBaseDensity p s L x₀` on `x₀ + [-1, 1]^p`. -/
noncomputable def lowerBaseMin (p : ℕ) (s L : ℝ) : ℝ :=
  (lowerBaseScale p s L) ^ (-(p : ℝ)) * baseLowerBound p
lemma lowerBaseMin_pos (p : ℕ) (s L : ℝ) : 0 < lowerBaseMin p s L :=
  mul_pos (Real.rpow_pos_of_pos (lowerBaseScale_pos p s L) _) (baseLowerBound_pos p)

lemma lowerBaseDensity_nonneg (p : ℕ) (s L : ℝ) (x₀ x : EuclideanSpace ℝ (Fin p)) :
    0 ≤ lowerBaseDensity p s L x₀ x :=
  mul_nonneg (Real.rpow_nonneg (lowerBaseScale_pos p s L).le _) (baseDensity_nonneg p _)

lemma lowerBaseDensity_le_baseUpperBound (p : ℕ) (s L : ℝ) (x₀ x : EuclideanSpace ℝ (Fin p)) :
    lowerBaseDensity p s L x₀ x ≤ baseUpperBound p :=
  (mul_le_mul (Real.rpow_le_one_of_one_le_of_nonpos (one_le_lowerBaseScale p s L)
      (neg_nonpos.mpr (Nat.cast_nonneg p)))
    (baseDensity_le_baseUpperBound p _) (baseDensity_nonneg p _) zero_le_one).trans_eq (one_mul _)

lemma lowerBaseMin_le_lowerBaseDensity {p : ℕ} {s L : ℝ} {x₀ x : EuclideanSpace ℝ (Fin p)}
    (hx : ∀ i, |x i - x₀ i| ≤ 1) : lowerBaseMin p s L ≤ lowerBaseDensity p s L x₀ x := by
  refine mul_le_mul_of_nonneg_left (baseLowerBound_le_baseDensity fun i ↦ ?_)
    (Real.rpow_nonneg (lowerBaseScale_pos p s L).le _)
  rw [mem_Icc, ← abs_le, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr (lowerBaseScale_pos p s L))]
  simpa using mul_le_mul (inv_le_one_of_one_le₀ (one_le_lowerBaseScale p s L))
    (hx i) (abs_nonneg _) zero_le_one

private lemma measurable_lowerBaseDensity (p : ℕ) (s L : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) :
    Measurable (lowerBaseDensity p s L x₀) :=
  Measurable.const_mul ((contDiff_baseDensity p).continuous.measurable.comp
    ((continuous_const_smul _).comp (continuous_id.sub continuous_const)).measurable) _

lemma isProbDensity_lowerBaseDensity (p : ℕ) (s L : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) :
    IsProbDensity (lowerBaseDensity p s L x₀) := by
  have hh0 : 0 < lowerBaseScale p s L := lowerBaseScale_pos p s L
  have hdens := isProbDensity_baseDensity p
  refine ⟨lowerBaseDensity_nonneg p s L x₀,
    integrable_const_mul_comp_smul_sub (inv_pos.mpr hh0) x₀ hdens.2.1, ?_⟩
  unfold lowerBaseDensity
  rw [integral_const_mul_comp_smul_sub (inv_pos.mpr hh0) x₀ hdens.2.1, hdens.2.2,
    Real.inv_rpow hh0.le, Real.rpow_neg hh0.le, Real.rpow_natCast, inv_inv,
    inv_mul_cancel₀ (pow_ne_zero p hh0.ne'), one_mul]

lemma isHolderSmooth_lowerBaseDensity (p : ℕ) {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    (x₀ : EuclideanSpace ℝ (Fin p)) : IsHolderSmooth s (L / 2) (lowerBaseDensity p s L x₀) := by
  have hh0 : 0 < lowerBaseScale p s L := lowerBaseScale_pos p s L
  have hbc : 0 < baseHolderConst p s := baseHolderConst_pos p s
  obtain ⟨-, -, hcd, hlip⟩ := isHolderSmooth_const_mul_comp_smul_sub
    (Real.rpow_pos_of_pos hh0 (-(p : ℝ))) (inv_pos.mpr hh0) x₀
    (contDiff_baseDensity p) (isHolderSmooth_baseDensity p hs)
  refine ⟨hs, half_pos hL, hcd, fun x y ↦ (hlip x y).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  have hps : 0 < (p : ℝ) + s := by positivity
  have hpow : 2 * baseHolderConst p s / L ≤ (lowerBaseScale p s L) ^ ((p : ℝ) + s) := by
    have h1 := Real.rpow_le_rpow (by positivity)
      (le_max_right (1 : ℝ) ((2 * baseHolderConst p s / L) ^ (((p : ℝ) + s)⁻¹))) hps.le
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hps.ne', Real.rpow_one] at h1
  rw [Real.inv_rpow hh0.le, ← Real.rpow_neg hh0.le, ← Real.rpow_add hh0,
    show -(p : ℝ) + -s = -((p : ℝ) + s) by ring, Real.rpow_neg hh0.le,
    mul_comm _ (baseHolderConst p s), ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hh0 _)]
  rw [div_le_iff₀ hL] at hpow; nlinarith

/-- Localized rescaled divergence perturbation `g_{h,τ}(x) = τ h^s ψ((x - x₀) / h)`. -/
@[expose] noncomputable def localizedPerturbation (p : ℕ) (s τ h : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  τ * h ^ s * perturbationBump p (h⁻¹ • (x - x₀))

/-- Localized rescaled vector field `U_{h,τ}(x) = τ h^{s+1} U((x - x₀) / h)`. -/
@[expose] noncomputable def localizedPerturbationField (p : ℕ) (s τ h : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  (τ * h ^ (s + 1)) • perturbationField p (h⁻¹ • (x - x₀))
lemma localizedPerturbation_self {p : ℕ} (hp : 1 ≤ p) (s τ h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) : localizedPerturbation p s τ h x₀ x₀ = τ * h ^ s := by
  simp [localizedPerturbation, perturbationBump_zero hp]
lemma localizedPerturbation_eq_zero_of_exists_lt_abs {p : ℕ} {s τ h : ℝ} (hh : 0 < h)
    {x₀ x : EuclideanSpace ℝ (Fin p)} (hx : ∃ i, h ≤ |x i - x₀ i|) :
    localizedPerturbation p s τ h x₀ x = 0 := by
  obtain ⟨i, hi⟩ := hx; unfold localizedPerturbation
  rw [perturbationBump_eq_zero_of_exists_le_abs ⟨i, ?_⟩, mul_zero]
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hh)]
  rwa [one_le_inv_mul₀ hh]
lemma isHolderSmooth_localizedPerturbation {p : ℕ} {s L τ h : ℝ} (hs : 0 < s)
    (hτ : 0 < τ) (hh : 0 < h) (hLτ : τ * perturbationHolderConst p s ≤ L / 2)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    IsHolderSmooth s (L / 2) (localizedPerturbation p s τ h x₀) := by
  obtain ⟨-, -, hcd, hlip⟩ := isHolderSmooth_const_mul_comp_smul_sub
    (mul_pos hτ (Real.rpow_pos_of_pos hh s)) (inv_pos.mpr hh) x₀
    (contDiff_perturbationBump p) (isHolderSmooth_perturbationBump p hs)
  refine ⟨hs, lt_of_lt_of_le (mul_pos hτ (perturbationHolderConst_pos p s)) hLτ, hcd,
    fun x y ↦ (hlip x y).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))⟩
  rwa [Real.inv_rpow hh.le, ← Real.rpow_neg hh.le, mul_assoc τ, ← Real.rpow_add hh,
    add_neg_cancel, Real.rpow_zero, mul_one]

private lemma measurable_localizedPerturbation (p : ℕ) (s τ h : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin p)) : Measurable (localizedPerturbation p s τ h x₀) :=
  Measurable.const_mul ((contDiff_perturbationBump p).continuous.measurable.comp
    ((continuous_const_smul _).comp (continuous_id.sub continuous_const)).measurable) _

private lemma integrable_localizedPerturbation {p : ℕ} (s τ : ℝ) {h : ℝ} (hh : 0 < h)
    (x₀ : EuclideanSpace ℝ (Fin p)) : Integrable (localizedPerturbation p s τ h x₀) volume :=
  integrable_const_mul_comp_smul_sub (inv_pos.mpr hh) x₀
    ((contDiff_perturbationBump p).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_perturbationBump p))

private lemma abs_localizedPerturbation_le {p : ℕ} {s L τ h : ℝ} (hs : 0 < s) (hτ : 0 ≤ τ)
    (hh0 : 0 < h) (hh1 : h ≤ 1) (hamp : τ * perturbationSupBound p ≤ lowerBaseMin p s L / 2)
    (x₀ x : EuclideanSpace ℝ (Fin p)) :
    |localizedPerturbation p s τ h x₀ x| ≤ lowerBaseMin p s L / 2 := by
  unfold localizedPerturbation
  rw [abs_mul, abs_mul, abs_of_nonneg hτ, abs_of_pos (Real.rpow_pos_of_pos hh0 s)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_one hh0.le hh1 hs.le) hτ)
    (abs_perturbationBump_le p _) (abs_nonneg _) (by positivity)).trans (by linarith)

lemma isProbDensity_lowerBaseDensity_add_localizedPerturbation {p : ℕ}
    {s L τ h : ℝ} (hs : 0 < s) (hτ : 0 ≤ τ) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hamp : τ * perturbationSupBound p ≤ lowerBaseMin p s L / 2)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    IsProbDensity
      (fun x ↦ lowerBaseDensity p s L x₀ x + localizedPerturbation p s τ h x₀ x) := by
  have hbase := isProbDensity_lowerBaseDensity p s L x₀
  have hpert := integrable_localizedPerturbation s τ hh0 x₀
  refine ⟨fun x ↦ ?_, hbase.2.1.add hpert, ?_⟩
  · dsimp only; by_cases hbox : ∀ i : Fin p, |x i - x₀ i| ≤ 1
    · have hf₀ := lowerBaseMin_le_lowerBaseDensity (s := s) (L := L) hbox
      linarith [(abs_le.mp (abs_localizedPerturbation_le hs hτ hh0 hh1 hamp x₀ x)).1,
        lowerBaseMin_pos p s L]
    · push Not at hbox; obtain ⟨i, hi⟩ := hbox
      rw [localizedPerturbation_eq_zero_of_exists_lt_abs hh0 ⟨i, hh1.trans hi.le⟩, add_zero]
      exact lowerBaseDensity_nonneg p s L x₀ x
  · rw [integral_add hbase.2.1 hpert, hbase.2.2]
    unfold localizedPerturbation
    rw [integral_const_mul_comp_smul_sub (inv_pos.mpr hh0) x₀
      ((contDiff_perturbationBump p).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_perturbationBump p)), integral_perturbationBump p, mul_zero, add_zero]

lemma lowerBaseDensity_add_localizedPerturbation_le {p : ℕ}
    {s L τ h : ℝ} (hs : 0 < s) (hτ : 0 ≤ τ) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hamp : τ * perturbationSupBound p ≤ lowerBaseMin p s L / 2)
    (x₀ x : EuclideanSpace ℝ (Fin p)) :
    lowerBaseDensity p s L x₀ x + localizedPerturbation p s τ h x₀ x ≤
      baseUpperBound p + lowerBaseMin p s L / 2 :=
  add_le_add (lowerBaseDensity_le_baseUpperBound p s L x₀ x)
    ((le_abs_self _).trans (abs_localizedPerturbation_le hs hτ hh0 hh1 hamp x₀ x))

lemma div_localizedPerturbationField_eq {p : ℕ} (hp : 1 ≤ p) (s τ : ℝ) {h : ℝ} (hh : 0 < h)
    (x₀ x : EuclideanSpace ℝ (Fin p)) :
    ∑ i : Fin p,
      fderiv ℝ (fun y ↦ (localizedPerturbationField p s τ h x₀ y) i) x
        (EuclideanSpace.single i 1) =
      localizedPerturbation p s τ h x₀ x := by
  have haff : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin p) ↦ h⁻¹ • (y - x₀))
      (h⁻¹ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin p))) x :=
    ((hasFDerivAt_id x).sub_const x₀).const_smul h⁻¹
  have hterm (i : Fin p) :
      fderiv ℝ (fun y ↦ (localizedPerturbationField p s τ h x₀ y) i) x
        (EuclideanSpace.single i 1) =
        (τ * h ^ s) * fderiv ℝ (fun y ↦ (perturbationField p y) i) (h⁻¹ • (x - x₀))
          (EuclideanSpace.single i 1) := by
    have hdiff_i : DifferentiableAt ℝ ((EuclideanSpace.proj i) ∘ perturbationField p)
        (h⁻¹ • (x - x₀)) :=
      ((ContinuousLinearMap.contDiff (EuclideanSpace.proj i)).comp
        ((contDiff_perturbationField p).of_le (by simp : (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω)))).differentiable
        one_ne_zero _
    have hcoord_i : (fun y : EuclideanSpace ℝ (Fin p) ↦
          (localizedPerturbationField p s τ h x₀ y) i) =
        fun y ↦ (τ * h ^ (s + 1)) *
          (((EuclideanSpace.proj i) ∘ perturbationField p) ∘ fun y ↦ h⁻¹ • (y - x₀)) y :=
      funext fun y ↦ by simp [localizedPerturbationField]
    rw [hcoord_i, ((hdiff_i.hasFDerivAt.comp x haff).const_mul (τ * h ^ (s + 1))).fderiv]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, map_smul, Real.rpow_add hh, Real.rpow_one]
    change τ * (h ^ s * h) * (h⁻¹ *
      fderiv ℝ (fun y ↦ (perturbationField p y) i) (h⁻¹ • (x - x₀)) (EuclideanSpace.single i 1)) = _
    calc τ * (h ^ s * h) * (h⁻¹ * fderiv ℝ (fun y ↦ (perturbationField p y) i) (h⁻¹ • (x - x₀))
          (EuclideanSpace.single i 1))
        = τ * h ^ s * (h * h⁻¹) * fderiv ℝ (fun y ↦ (perturbationField p y) i) (h⁻¹ • (x - x₀))
            (EuclideanSpace.single i 1) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hh.ne', mul_one]
  simp_rw [hterm, ← Finset.mul_sum,
    div_perturbationField_eq_perturbationBump hp (h⁻¹ • (x - x₀))]; rfl

/-! ### Chi-squared and KL divergence bounds -/

lemma chiSqDiv_densityMeasure_le_of_eq_outside {p : ℕ}
    {f₀ f₁ : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf₀_meas : Measurable f₀) (hf₁_meas : Measurable f₁)
    (hf₀ : IsProbDensity f₀) (hf₁ : IsProbDensity f₁)
    {S : Set (EuclideanSpace ℝ (Fin p))} (hS : MeasurableSet S)
    (hout : ∀ x ∉ S, f₁ x = f₀ x) {c : ℝ} (hc : 0 < c) (hin : ∀ x ∈ S, c ≤ f₀ x)
    (hsq_int : Integrable (fun x ↦ (f₁ x - f₀ x) ^ 2) volume) :
    chiSqDiv (densityMeasure f₁) (densityMeasure f₀) ≤
      ENNReal.ofReal ((∫ x, (f₁ x - f₀ x) ^ 2) / c) := by
  let μ₀ := densityMeasure f₀; let μ₁ := densityMeasure f₁
  have hprob₀ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_densityMeasure hf₀
  have hprob₁ : IsProbabilityMeasure μ₁ := isProbabilityMeasure_densityMeasure hf₁
  have h_ac : μ₁ ≪ μ₀ := Measure.AbsolutelyContinuous.mk fun A hA hA0 ↦ by
    dsimp only [μ₀, μ₁] at hA0 ⊢; rw [densityMeasure_def] at hA0 ⊢
    have hAS : volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)) (A ∩ S) = 0 := by
      have hle : ENNReal.ofReal c * volume (A ∩ S) ≤
          volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)) (A ∩ S) := by
        rw [← setLIntegral_const, withDensity_apply _ (hA.inter hS)]
        exact setLIntegral_mono' (hA.inter hS) fun x hx ↦ ENNReal.ofReal_le_ofReal (hin x hx.2)
      rw [le_antisymm ((measure_mono inter_subset_left).trans hA0.le) bot_le,
        nonpos_iff_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero] at hle
      rw [withDensity_apply _ (hA.inter hS),
        setLIntegral_measure_zero _ _ (hle.resolve_left (not_le.mpr hc))]
    have hAc : volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)) (A \ S) = 0 := by
      have heq : volume.withDensity (fun x ↦ ENNReal.ofReal (f₁ x)) (A \ S) =
          volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x)) (A \ S) := by
        rw [withDensity_apply _ (hA.diff hS), withDensity_apply _ (hA.diff hS)]
        exact setLIntegral_congr_fun (hA.diff hS) fun x hx ↦ by rw [hout x hx.2]
      exact heq.trans (le_antisymm ((measure_mono sdiff_subset).trans hA0.le) bot_le)
    rw [(inter_union_sdiff A S).symm, measure_union_null hAS hAc]
  rw [chiSqDiv_of_ac h_ac]
  have hmeas_g : Measurable (fun x : EuclideanSpace ℝ (Fin p) ↦
      ENNReal.ofReal (((μ₁.rnDeriv μ₀ x).toReal - 1) ^ 2)) :=
    (((Measure.measurable_rnDeriv μ₁ μ₀).ennreal_toReal.sub measurable_const).pow_const
      2).ennreal_ofReal
  change ∫⁻ x, ENNReal.ofReal (((μ₁.rnDeriv μ₀ x).toReal - 1) ^ 2)
      ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (f₀ x))) ≤ _
  rw [lintegral_withDensity_eq_lintegral_mul _ hf₀_meas.ennreal_ofReal hmeas_g]
  simp only [Pi.mul_apply]
  have hae : ∀ᵐ x ∂volume,
      ENNReal.ofReal (f₀ x) * ENNReal.ofReal (((μ₁.rnDeriv μ₀ x).toReal - 1) ^ 2) ≤
        ENNReal.ofReal ((f₁ x - f₀ x) ^ 2 / c) := by
    filter_upwards [Measure.rnDeriv_withDensity volume hf₁_meas.ennreal_ofReal,
      Measure.rnDeriv_withDensity volume hf₀_meas.ennreal_ofReal,
      Measure.rnDeriv_mul_rnDeriv h_ac] with x hx₁ hx₀ hxc
    have hreal_eq : f₀ x * (μ₁.rnDeriv μ₀ x).toReal = f₁ x := by
      have htr := congrArg ENNReal.toReal (show ENNReal.ofReal (f₀ x) * μ₁.rnDeriv μ₀ x =
        ENNReal.ofReal (f₁ x) by
          dsimp only [μ₀, μ₁] at hxc ⊢
          rw [densityMeasure_def, densityMeasure_def] at hxc
          rw [densityMeasure_def, densityMeasure_def, ← hx₀, ← hx₁, mul_comm]; exact hxc)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf₀.1 x),
        ENNReal.toReal_ofReal (hf₁.1 x)] at htr
    by_cases hxS : x ∈ S
    · have hf₀_pos : 0 < f₀ x := lt_of_lt_of_le hc (hin x hxS)
      rw [← ENNReal.ofReal_mul (hf₀.1 x),
        show (μ₁.rnDeriv μ₀ x).toReal = f₁ x / f₀ x by
          rw [eq_div_iff hf₀_pos.ne', mul_comm, hreal_eq], div_sub_one hf₀_pos.ne', div_pow,
        show f₀ x * ((f₁ x - f₀ x) ^ 2 / f₀ x ^ 2) = (f₁ x - f₀ x) ^ 2 / f₀ x by
          field_simp [hf₀_pos.ne']]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (sq_nonneg _) hc (hin x hxS))
    · rcases (hf₀.1 x).eq_or_lt with hf₀_zero | hf₀_pos
      · simp [← hf₀_zero]
      · have := hout x hxS
        simp [mul_left_cancel₀ hf₀_pos.ne'
          (by linarith : f₀ x * (μ₁.rnDeriv μ₀ x).toReal = f₀ x * 1)]
  exact (lintegral_mono_ae hae).trans_eq (by rw [← ofReal_integral_eq_lintegral_ofReal
    (hsq_int.div_const c) (ae_of_all _ fun _ ↦ div_nonneg (sq_nonneg _) hc.le), integral_div])

lemma klDiv_densityMeasure_add_localizedPerturbation_le {p : ℕ}
    {s L τ h : ℝ} (hs : 0 < s) (hτ : 0 ≤ τ) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hamp : τ * perturbationSupBound p ≤ lowerBaseMin p s L / 2)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    klDiv
        (densityMeasure
          (fun x ↦ lowerBaseDensity p s L x₀ x + localizedPerturbation p s τ h x₀ x))
        (densityMeasure (lowerBaseDensity p s L x₀)) ≤
      ENNReal.ofReal
        (τ ^ 2 * h ^ (2 * s + (p : ℝ)) *
          (∫ y : EuclideanSpace ℝ (Fin p), perturbationBump p y ^ 2) /
            lowerBaseMin p s L) := by
  set f₀ := lowerBaseDensity p s L x₀
  set f₁ := lowerBaseDensity p s L x₀ + localizedPerturbation p s τ h x₀
  have hf₀ : IsProbDensity f₀ := isProbDensity_lowerBaseDensity p s L x₀
  have hf₁ : IsProbDensity f₁ :=
    isProbDensity_lowerBaseDensity_add_localizedPerturbation hs hτ hh0 hh1 hamp x₀
  set S : Set (EuclideanSpace ℝ (Fin p)) := {x | ∀ i : Fin p, |x i - x₀ i| ≤ 1}
  have hS_meas : MeasurableSet S :=
    (Set.ext fun x ↦ by simp [S] : S = ⋂ i : Fin p, {x | |x i - x₀ i| ≤ 1}) ▸
      MeasurableSet.iInter fun i ↦ measurableSet_le
        (continuous_abs.comp ((EuclideanSpace.proj i).continuous.sub continuous_const)).measurable
        measurable_const
  have hout : ∀ x ∉ S, f₁ x = f₀ x := fun x hx ↦ by
    simp only [S, mem_ofPred_eq, not_forall, not_le] at hx; obtain ⟨i, hi⟩ := hx
    simp [f₁, f₀, localizedPerturbation_eq_zero_of_exists_lt_abs hh0 ⟨i, hh1.trans hi.le⟩]
  have hsq_bump_int : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ perturbationBump p y ^ 2)
      volume :=
    ((contDiff_perturbationBump p).continuous.pow 2).integrable_of_hasCompactSupport
      (show HasCompactSupport (fun y : EuclideanSpace ℝ (Fin p) ↦ perturbationBump p y ^ 2) from
        (hasCompactSupport_perturbationBump p).comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num))
  have hdiff_eq : (fun x ↦ (f₁ x - f₀ x) ^ 2) =
      fun x ↦ (τ * h ^ s) ^ 2 * (perturbationBump p (h⁻¹ • (x - x₀))) ^ 2 :=
    funext fun x ↦ by simp [f₁, f₀, localizedPerturbation, mul_pow]
  have hsq_val : ∫ x, (f₁ x - f₀ x) ^ 2 =
      τ ^ 2 * h ^ (2 * s + (p : ℝ)) *
        ∫ y : EuclideanSpace ℝ (Fin p), perturbationBump p y ^ 2 := by
    rw [hdiff_eq, integral_const_mul_comp_smul_sub (inv_pos.mpr hh0) x₀ hsq_bump_int,
      Real.inv_rpow hh0.le, ← Real.rpow_neg hh0.le, neg_neg, mul_pow,
      ← Real.rpow_natCast (h ^ s) 2, ← Real.rpow_mul hh0.le, mul_assoc (τ ^ 2),
      ← Real.rpow_add hh0, show s * (2 : ℕ) + (p : ℝ) = 2 * s + (p : ℝ) by push_cast; ring]
  have : IsProbabilityMeasure (densityMeasure f₀) := isProbabilityMeasure_densityMeasure hf₀
  have : IsProbabilityMeasure (densityMeasure f₁) := isProbabilityMeasure_densityMeasure hf₁
  exact (klDiv_le_chiSqDiv (densityMeasure f₁) (densityMeasure f₀)).trans
    ((chiSqDiv_densityMeasure_le_of_eq_outside (measurable_lowerBaseDensity p s L x₀)
      ((measurable_lowerBaseDensity p s L x₀).add (measurable_localizedPerturbation p s τ h x₀))
      hf₀ hf₁ hS_meas hout (lowerBaseMin_pos p s L)
      (fun _ hx ↦ lowerBaseMin_le_lowerBaseDensity hx)
      (by rw [hdiff_eq]
          exact integrable_const_mul_comp_smul_sub (inv_pos.mpr hh0) x₀ hsq_bump_int)).trans_eq
      (by rw [hsq_val]))

/-! ### General-dilation base density helpers -/

/-- General spatial dilation `h₀ ≥ 1` making the dilated base density `(s, L / 2)`- and
`(s', L' / 2)`-Hölder smooth and uniformly bounded above by `M / 2`. -/
@[expose] noncomputable def dilatedBaseScale (p : ℕ) (s L s' L' M : ℝ) : ℝ :=
  max (max (lowerBaseScale p s L) (lowerBaseScale p s' L'))
    ((2 * baseUpperBound p / M) ^ ((p : ℝ)⁻¹))

lemma one_le_dilatedBaseScale (p : ℕ) (s L s' L' M : ℝ) :
    1 ≤ dilatedBaseScale p s L s' L' M :=
  (one_le_lowerBaseScale p s L).trans ((le_max_left _ _).trans (le_max_left _ _))

lemma dilatedBaseScale_pos (p : ℕ) (s L s' L' M : ℝ) :
    0 < dilatedBaseScale p s L s' L' M :=
  lt_of_lt_of_le zero_lt_one (one_le_dilatedBaseScale p s L s' L' M)

/-- Shifted and dilated null density centered at `x₀` with general spatial scale `h₀`. -/
@[expose] noncomputable def dilatedBaseDensity (p : ℕ) (h₀ : ℝ)
    (x₀ x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  h₀ ^ (-(p : ℝ)) * baseDensity p (h₀⁻¹ • (x - x₀))

/-- Positive lower bound of `dilatedBaseDensity p h₀ x₀` on `x₀ + [-1, 1]^p`. -/
noncomputable def dilatedBaseMin (p : ℕ) (h₀ : ℝ) : ℝ :=
  h₀ ^ (-(p : ℝ)) * baseLowerBound p

lemma dilatedBaseMin_def (p : ℕ) (h₀ : ℝ) :
    dilatedBaseMin p h₀ = h₀ ^ (-(p : ℝ)) * baseLowerBound p := by rfl

lemma dilatedBaseMin_pos (p : ℕ) {h₀ : ℝ} (hh₀ : 0 < h₀) : 0 < dilatedBaseMin p h₀ :=
  mul_pos (Real.rpow_pos_of_pos hh₀ _) (baseLowerBound_pos p)

lemma dilatedBaseDensity_nonneg (p : ℕ) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (x₀ x : EuclideanSpace ℝ (Fin p)) : 0 ≤ dilatedBaseDensity p h₀ x₀ x :=
  mul_nonneg (Real.rpow_nonneg hh₀.le _) (baseDensity_nonneg p _)

private lemma rpow_neg_mul_baseUpperBound_le (p : ℕ) {h₀ M : ℝ} (hp : 1 ≤ p) (hM : 0 < M)
    (hh₀ : (2 * baseUpperBound p / M) ^ ((p : ℝ)⁻¹) ≤ h₀) :
    h₀ ^ (-(p : ℝ)) * baseUpperBound p ≤ M / 2 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hp)
  have hbase_pos : 0 < baseUpperBound p := baseUpperBound_pos p
  have hfrac_pos : 0 < 2 * baseUpperBound p / M := by positivity
  have hh₀_pos : 0 < h₀ := lt_of_lt_of_le (Real.rpow_pos_of_pos hfrac_pos _) hh₀
  have hpow : 2 * baseUpperBound p / M ≤ h₀ ^ (p : ℝ) := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hfrac_pos.le _) hh₀ hp_pos.le
    rwa [← Real.rpow_mul hfrac_pos.le, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one] at h1
  rw [Real.rpow_neg hh₀_pos.le, mul_comm, ← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos hh₀_pos _)]
  rw [div_le_iff₀ hM] at hpow; nlinarith

lemma dilatedBaseDensity_le_of_le (p : ℕ) {h₀ M : ℝ} (hp : 1 ≤ p) (hM : 0 < M)
    (hh₀ : (2 * baseUpperBound p / M) ^ ((p : ℝ)⁻¹) ≤ h₀)
    (x₀ x : EuclideanSpace ℝ (Fin p)) :
    dilatedBaseDensity p h₀ x₀ x ≤ M / 2 := by
  have hbase_pos : 0 < baseUpperBound p := baseUpperBound_pos p
  have hh₀_pos : 0 < h₀ :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by positivity : 0 < 2 * baseUpperBound p / M) _) hh₀
  exact (mul_le_mul_of_nonneg_left (baseDensity_le_baseUpperBound p _)
    (Real.rpow_nonneg hh₀_pos.le _)).trans (rpow_neg_mul_baseUpperBound_le p hp hM hh₀)

lemma dilatedBaseMin_le_dilatedBaseDensity {p : ℕ} {h₀ : ℝ} (hh₀ : 1 ≤ h₀)
    {x₀ x : EuclideanSpace ℝ (Fin p)} (hx : ∀ i, |x i - x₀ i| ≤ 1) :
    dilatedBaseMin p h₀ ≤ dilatedBaseDensity p h₀ x₀ x := by
  have hh₀_pos : 0 < h₀ := lt_of_lt_of_le zero_lt_one hh₀
  refine mul_le_mul_of_nonneg_left (baseLowerBound_le_baseDensity fun i ↦ ?_)
    (Real.rpow_nonneg hh₀_pos.le _)
  rw [mem_Icc, ← abs_le, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hh₀_pos)]
  simpa using mul_le_mul (inv_le_one_of_one_le₀ hh₀) (hx i) (abs_nonneg _) zero_le_one

private lemma measurable_dilatedBaseDensity (p : ℕ) (h₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin p)) :
    Measurable (dilatedBaseDensity p h₀ x₀) :=
  Measurable.const_mul ((contDiff_baseDensity p).continuous.measurable.comp
    ((continuous_const_smul _).comp (continuous_id.sub continuous_const)).measurable) _

lemma isProbDensity_dilatedBaseDensity (p : ℕ) {h₀ : ℝ} (hh₀ : 0 < h₀)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    IsProbDensity (dilatedBaseDensity p h₀ x₀) := by
  have hdens := isProbDensity_baseDensity p
  refine ⟨dilatedBaseDensity_nonneg p hh₀ x₀,
    integrable_const_mul_comp_smul_sub (inv_pos.mpr hh₀) x₀ hdens.2.1, ?_⟩
  unfold dilatedBaseDensity
  rw [integral_const_mul_comp_smul_sub (inv_pos.mpr hh₀) x₀ hdens.2.1, hdens.2.2,
    Real.inv_rpow hh₀.le, Real.rpow_neg hh₀.le, Real.rpow_natCast, inv_inv,
    inv_mul_cancel₀ (pow_ne_zero p hh₀.ne'), one_mul]

lemma isHolderSmooth_dilatedBaseDensity (p : ℕ) {s L h₀ : ℝ} (hs : 0 < s) (hL : 0 < L)
    (hh₀ : lowerBaseScale p s L ≤ h₀) (x₀ : EuclideanSpace ℝ (Fin p)) :
    IsHolderSmooth s (L / 2) (dilatedBaseDensity p h₀ x₀) := by
  have hh₀_pos : 0 < h₀ := lt_of_lt_of_le (lowerBaseScale_pos p s L) hh₀
  have hbc : 0 < baseHolderConst p s := baseHolderConst_pos p s
  obtain ⟨-, -, hcd, hlip⟩ := isHolderSmooth_const_mul_comp_smul_sub
    (Real.rpow_pos_of_pos hh₀_pos (-(p : ℝ))) (inv_pos.mpr hh₀_pos) x₀
    (contDiff_baseDensity p) (isHolderSmooth_baseDensity p hs)
  refine ⟨hs, half_pos hL, hcd, fun x y ↦ (hlip x y).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
  have hps : 0 < (p : ℝ) + s := by positivity
  have hpow : 2 * baseHolderConst p s / L ≤ h₀ ^ ((p : ℝ) + s) := by
    have hle : (2 * baseHolderConst p s / L) ^ (((p : ℝ) + s)⁻¹) ≤ h₀ :=
      (le_max_right (1 : ℝ) ((2 * baseHolderConst p s / L) ^ (((p : ℝ) + s)⁻¹))).trans hh₀
    have h1 := Real.rpow_le_rpow (by positivity) hle hps.le
    rwa [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hps.ne', Real.rpow_one] at h1
  rw [Real.inv_rpow hh₀_pos.le, ← Real.rpow_neg hh₀_pos.le, ← Real.rpow_add hh₀_pos,
    show -(p : ℝ) + -s = -((p : ℝ) + s) by ring, Real.rpow_neg hh₀_pos.le,
    mul_comm _ (baseHolderConst p s), ← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos hh₀_pos _)]
  rw [div_le_iff₀ hL] at hpow; nlinarith

lemma isHolderSmooth_localizedPerturbation_of_le {p : ℕ} {s s' L' τ h : ℝ}
    (hs'0 : 0 < s') (hs' : s' ≤ s) (hτ : 0 < τ) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hL'τ : τ * perturbationHolderConst p s' ≤ L' / 2)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    IsHolderSmooth s' (L' / 2) (localizedPerturbation p s τ h x₀) := by
  obtain ⟨-, -, hcd, hlip⟩ := isHolderSmooth_const_mul_comp_smul_sub
    (mul_pos hτ (Real.rpow_pos_of_pos hh0 s)) (inv_pos.mpr hh0) x₀
    (contDiff_perturbationBump p) (isHolderSmooth_perturbationBump p hs'0)
  refine ⟨hs'0, lt_of_lt_of_le (mul_pos hτ (perturbationHolderConst_pos p s')) hL'τ, hcd,
    fun x y ↦ (hlip x y).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))⟩
  rw [Real.inv_rpow hh0.le, ← Real.rpow_neg hh0.le, mul_assoc τ, ← Real.rpow_add hh0,
    ← sub_eq_add_neg]
  have hpow : h ^ (s - s') ≤ 1 := Real.rpow_le_one hh0.le hh1 (sub_nonneg.mpr hs')
  have hpc : 0 < perturbationHolderConst p s' := perturbationHolderConst_pos p s'
  have h1 : τ * h ^ (s - s') * perturbationHolderConst p s' ≤
      τ * perturbationHolderConst p s' := by
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hτ.le) hpc.le
  exact h1.trans hL'τ

private lemma abs_localizedPerturbation_le_of_bound {p : ℕ} {s τ h B : ℝ} (hs : 0 < s)
    (hτ : 0 ≤ τ) (hh0 : 0 < h) (hh1 : h ≤ 1) (hamp : τ * perturbationSupBound p ≤ B)
    (x₀ x : EuclideanSpace ℝ (Fin p)) :
    |localizedPerturbation p s τ h x₀ x| ≤ B := by
  unfold localizedPerturbation
  rw [abs_mul, abs_mul, abs_of_nonneg hτ, abs_of_pos (Real.rpow_pos_of_pos hh0 s)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_one hh0.le hh1 hs.le) hτ)
    (abs_perturbationBump_le p _) (abs_nonneg _) (by positivity)).trans (by linarith)

lemma isProbDensity_dilatedBaseDensity_add_localizedPerturbation {p : ℕ} {s τ h₀ h : ℝ}
    (hs : 0 < s) (hτ : 0 ≤ τ) (hh₀ : 1 ≤ h₀) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hamp : τ * perturbationSupBound p ≤ dilatedBaseMin p h₀ / 2)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    IsProbDensity
      (fun x ↦ dilatedBaseDensity p h₀ x₀ x + localizedPerturbation p s τ h x₀ x) := by
  have hh₀_pos : 0 < h₀ := lt_of_lt_of_le zero_lt_one hh₀
  have hbase := isProbDensity_dilatedBaseDensity p hh₀_pos x₀
  have hpert := integrable_localizedPerturbation s τ hh0 x₀
  refine ⟨fun x ↦ ?_, hbase.2.1.add hpert, ?_⟩
  · dsimp only; by_cases hbox : ∀ i : Fin p, |x i - x₀ i| ≤ 1
    · have hf₀ := dilatedBaseMin_le_dilatedBaseDensity hh₀ hbox
      linarith [(abs_le.mp (abs_localizedPerturbation_le_of_bound hs hτ hh0 hh1 hamp x₀ x)).1,
        dilatedBaseMin_pos p hh₀_pos]
    · push Not at hbox; obtain ⟨i, hi⟩ := hbox
      rw [localizedPerturbation_eq_zero_of_exists_lt_abs hh0 ⟨i, hh1.trans hi.le⟩, add_zero]
      exact dilatedBaseDensity_nonneg p hh₀_pos x₀ x
  · rw [integral_add hbase.2.1 hpert, hbase.2.2]
    unfold localizedPerturbation
    rw [integral_const_mul_comp_smul_sub (inv_pos.mpr hh0) x₀
      ((contDiff_perturbationBump p).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_perturbationBump p)), integral_perturbationBump p, mul_zero, add_zero]

lemma dilatedBaseDensity_add_localizedPerturbation_le {p : ℕ} {s τ h₀ h M : ℝ}
    (hp : 1 ≤ p) (hs : 0 < s) (hτ : 0 ≤ τ) (hM : 0 < M)
    (hh₀ : (2 * baseUpperBound p / M) ^ ((p : ℝ)⁻¹) ≤ h₀) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hamp : τ * perturbationSupBound p ≤ dilatedBaseMin p h₀ / 2)
    (x₀ x : EuclideanSpace ℝ (Fin p)) :
    dilatedBaseDensity p h₀ x₀ x + localizedPerturbation p s τ h x₀ x ≤ M := by
  have h1 : dilatedBaseDensity p h₀ x₀ x ≤ M / 2 :=
    dilatedBaseDensity_le_of_le p hp hM hh₀ x₀ x
  have h2 : localizedPerturbation p s τ h x₀ x ≤ dilatedBaseMin p h₀ / 2 :=
    (le_abs_self _).trans (abs_localizedPerturbation_le_of_bound hs hτ hh0 hh1 hamp x₀ x)
  have h3 : dilatedBaseMin p h₀ ≤ M / 2 := rpow_neg_mul_baseUpperBound_le p hp hM hh₀
  linarith

lemma klDiv_densityMeasure_dilatedBase_add_localizedPerturbation_le {p : ℕ} {s τ h₀ h : ℝ}
    (hs : 0 < s) (hτ : 0 ≤ τ) (hh₀ : 1 ≤ h₀) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hamp : τ * perturbationSupBound p ≤ dilatedBaseMin p h₀ / 2)
    (x₀ : EuclideanSpace ℝ (Fin p)) :
    klDiv
        (densityMeasure
          (fun x ↦ dilatedBaseDensity p h₀ x₀ x + localizedPerturbation p s τ h x₀ x))
        (densityMeasure (dilatedBaseDensity p h₀ x₀)) ≤
      ENNReal.ofReal
        (τ ^ 2 * h ^ (2 * s + (p : ℝ)) *
          (∫ y : EuclideanSpace ℝ (Fin p), perturbationBump p y ^ 2) /
            dilatedBaseMin p h₀) := by
  have hh₀_pos : 0 < h₀ := lt_of_lt_of_le zero_lt_one hh₀
  set f₀ := dilatedBaseDensity p h₀ x₀
  set f₁ := dilatedBaseDensity p h₀ x₀ + localizedPerturbation p s τ h x₀
  have hf₀ : IsProbDensity f₀ := isProbDensity_dilatedBaseDensity p hh₀_pos x₀
  have hf₁ : IsProbDensity f₁ :=
    isProbDensity_dilatedBaseDensity_add_localizedPerturbation hs hτ hh₀ hh0 hh1 hamp x₀
  set S : Set (EuclideanSpace ℝ (Fin p)) := {x | ∀ i : Fin p, |x i - x₀ i| ≤ 1}
  have hS_meas : MeasurableSet S :=
    (Set.ext fun x ↦ by simp [S] : S = ⋂ i : Fin p, {x | |x i - x₀ i| ≤ 1}) ▸
      MeasurableSet.iInter fun i ↦ measurableSet_le
        (continuous_abs.comp ((EuclideanSpace.proj i).continuous.sub continuous_const)).measurable
        measurable_const
  have hout : ∀ x ∉ S, f₁ x = f₀ x := fun x hx ↦ by
    simp only [S, mem_ofPred_eq, not_forall, not_le] at hx; obtain ⟨i, hi⟩ := hx
    simp [f₁, f₀, localizedPerturbation_eq_zero_of_exists_lt_abs hh0 ⟨i, hh1.trans hi.le⟩]
  have hsq_bump_int : Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ perturbationBump p y ^ 2)
      volume :=
    ((contDiff_perturbationBump p).continuous.pow 2).integrable_of_hasCompactSupport
      (show HasCompactSupport (fun y : EuclideanSpace ℝ (Fin p) ↦ perturbationBump p y ^ 2) from
        (hasCompactSupport_perturbationBump p).comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num))
  have hdiff_eq : (fun x ↦ (f₁ x - f₀ x) ^ 2) =
      fun x ↦ (τ * h ^ s) ^ 2 * (perturbationBump p (h⁻¹ • (x - x₀))) ^ 2 :=
    funext fun x ↦ by simp [f₁, f₀, localizedPerturbation, mul_pow]
  have hsq_val : ∫ x, (f₁ x - f₀ x) ^ 2 =
      τ ^ 2 * h ^ (2 * s + (p : ℝ)) *
        ∫ y : EuclideanSpace ℝ (Fin p), perturbationBump p y ^ 2 := by
    rw [hdiff_eq, integral_const_mul_comp_smul_sub (inv_pos.mpr hh0) x₀ hsq_bump_int,
      Real.inv_rpow hh0.le, ← Real.rpow_neg hh0.le, neg_neg, mul_pow,
      ← Real.rpow_natCast (h ^ s) 2, ← Real.rpow_mul hh0.le, mul_assoc (τ ^ 2),
      ← Real.rpow_add hh0, show s * (2 : ℕ) + (p : ℝ) = 2 * s + (p : ℝ) by push_cast; ring]
  have : IsProbabilityMeasure (densityMeasure f₀) := isProbabilityMeasure_densityMeasure hf₀
  have : IsProbabilityMeasure (densityMeasure f₁) := isProbabilityMeasure_densityMeasure hf₁
  exact (klDiv_le_chiSqDiv (densityMeasure f₁) (densityMeasure f₀)).trans
    ((chiSqDiv_densityMeasure_le_of_eq_outside (measurable_dilatedBaseDensity p h₀ x₀)
      ((measurable_dilatedBaseDensity p h₀ x₀).add (measurable_localizedPerturbation p s τ h x₀))
      hf₀ hf₁ hS_meas hout (dilatedBaseMin_pos p hh₀_pos)
      (fun _ hx ↦ dilatedBaseMin_le_dilatedBaseDensity hh₀ hx)
      (by rw [hdiff_eq]
          exact integrable_const_mul_comp_smul_sub (inv_pos.mpr hh0) x₀ hsq_bump_int)).trans_eq
      (by rw [hsq_val]))

end Papers.arxiv_2511_18828

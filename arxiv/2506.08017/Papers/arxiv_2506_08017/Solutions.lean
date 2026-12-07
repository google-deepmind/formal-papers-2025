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

public import Papers.arxiv_2506_08017.Defs
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Properties of Classical and Weak Solutions to the Smoluchowski Coagulation Equation

This module formalizes the weighted-space characterizations, time regularity of truncated
generalized moments (Proposition 3.3), pointwise-in-time nonnegativity and initial-value
identities, a.e. loss-operator integrability, and the fundamental triangle Fubini/symmetry
identity for the coagulation operator in Section 3 of Kimura and Miyata (`arXiv:2506.08017v1`).
The core solution structures and operators are defined in `Papers.«arxiv-2506.08017».Defs`.

## Main declarations

* `Papers.«arxiv-2506.08017».inL1Weighted_iff_memLp` and
  `Papers.«arxiv-2506.08017».norm_toLp_weightedMeasure_eq`: equivalence of `InL1Weighted` with
  the canonical Banach space `Lp ℝ 1 weightedMeasure`.
* `Papers.«arxiv-2506.08017».inL1Weighted_nonneg_iff_moments` and
  `Papers.«arxiv-2506.08017».l1WeightedNorm_nonneg_eq_moments`: moment characterizations of
  $L^1_1(\mathbb{R}_+)$ for nonnegative functions.
* `Papers.«arxiv-2506.08017».weakSolution_truncGenMoment_continuousOn`,
  `Papers.«arxiv-2506.08017».weakSolution_truncGenMoment_hasDerivAt`, and
  `Papers.«arxiv-2506.08017».weakSolution_truncGenMoment_zero_time`: Proposition 3.3.
* `Papers.«arxiv-2506.08017».weakSolution_nonneg_at`: pointwise-in-time a.e. nonnegativity of a
  weak solution on $[0, T]$.
* `Papers.«arxiv-2506.08017».weakSolution_init_ae_eq`,
  `Papers.«arxiv-2506.08017».weakSolution_init_genMoment_eq`, and
  `Papers.«arxiv-2506.08017».weakSolution_init_moments_finite_and_eq`: initial-time a.e.
  identification and moment equality with $u_0$.
* `Papers.«arxiv-2506.08017».weakSolution_loss_integrable_ae`: a.e.-in-time, a.e.-in-size
  integrability of the loss integrand from `(W3)`.
* `Papers.«arxiv-2506.08017».integral_mul_coagOp_eq`: fundamental identity decomposing
  $\int_0^r b(x) Q[u](x, t)\,dx$ over the triangle $D(r)$ and tail $(r - x, \infty)$.

## Source correspondence

* Weighted space $L^1_1(\mathbb{R}_+)$ (`Kimura-Miyata-SCE-v2.tex`, lines 303--311):
  `inL1Weighted_iff_memLp`, `norm_toLp_weightedMeasure_eq`, `inL1Weighted_nonneg_iff_moments`,
  `l1WeightedNorm_nonneg_eq_moments`.
* Proposition `\ref{weaksolpr}` (`Kimura-Miyata-SCE-v2.tex`, lines 334--340):
  `weakSolution_truncGenMoment_continuousOn`, `weakSolution_truncGenMoment_hasDerivAt`,
  `weakSolution_truncGenMoment_zero_time`.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_08017

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval ContDiff

section KernelsAndSpaces

theorem l1WeightedNorm_nonneg (f : ℝ → ℝ) : 0 ≤ l1WeightedNorm f := by
  rw [l1WeightedNorm_def]
  refine integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_)
  exact mul_nonneg (by linarith [mem_Ioi.mp hx]) (abs_nonneg _)

/-- Membership in $L^1_1(\mathbb{R}_+)$ is equivalent to `MemLp f 1 weightedMeasure`. -/
theorem inL1Weighted_iff_memLp (f : ℝ → ℝ) :
    InL1Weighted f ↔ MemLp f 1 weightedMeasure := by
  rw [inL1Weighted_def, IntegrableOn, memLp_one_iff_integrable, weightedMeasure_def,
    integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul]
  constructor
  · rintro ⟨hf, h⟩
    have hmeas_w : AEStronglyMeasurable (fun x ↦ (ENNReal.ofReal (1 + x)).toReal * f x)
        (volume.restrict (Ioi (0 : ℝ))) :=
      ((ENNReal.measurable_toReal.comp_aemeasurable
        (ENNReal.measurable_ofReal.comp_aemeasurable
          (aemeasurable_const.add aemeasurable_id))).aestronglyMeasurable).mul hf
    refine ⟨hmeas_w, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) h.2
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    dsimp only
    have hx1 : 0 ≤ 1 + x := by linarith [mem_Ioi.mp hx]
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal hx1, abs_mul, abs_of_nonneg hx1,
      abs_of_nonneg (mul_nonneg hx1 (abs_nonneg _))]
  · intro h
    have hinv_meas : AEStronglyMeasurable (fun x : ℝ ↦ (1 + x)⁻¹)
        (volume.restrict (Ioi (0 : ℝ))) :=
      (measurable_const.add measurable_id).inv.aestronglyMeasurable
    have hf : AEStronglyMeasurable f (volume.restrict (Ioi (0 : ℝ))) := by
      refine (hinv_meas.mul h.aestronglyMeasurable).congr ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
      have hx1 : 0 < 1 + x := by linarith [mem_Ioi.mp hx]
      simp [ENNReal.toReal_ofReal hx1.le, inv_mul_cancel_left₀ hx1.ne']
    refine ⟨hf, (aestronglyMeasurable_const.add aestronglyMeasurable_id).mul hf.norm, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) h.2
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    dsimp only
    have hx1 : 0 ≤ 1 + x := by linarith [mem_Ioi.mp hx]
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal hx1, abs_mul, abs_of_nonneg hx1, abs_abs, abs_mul, abs_of_nonneg hx1]

/-- The `Lp ℝ 1 weightedMeasure` norm coincides with `l1WeightedNorm`. -/
theorem norm_toLp_weightedMeasure_eq {f : ℝ → ℝ} (hf : MemLp f 1 weightedMeasure) :
    ‖hf.toLp f‖ = l1WeightedNorm f := by
  have hint1 : IntegrableOn (fun x ↦ (1 + x) * |f x|) (Ioi (0 : ℝ)) := by
    have h1 : Integrable f weightedMeasure := memLp_one_iff_integrable.mp hf
    rw [weightedMeasure_def, integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦ ENNReal.ofReal_lt_top)] at h1
    refine h1.norm.congr ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    have hx1 : 0 ≤ 1 + x := by linarith [mem_Ioi.mp hx]
    simp [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hx1, ENNReal.toReal_ofReal hx1]
  have hnn1 : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ (1 + x) * |f x| := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    exact mul_nonneg (by linarith [mem_Ioi.mp hx]) (abs_nonneg _)
  rw [Lp.norm_toLp f hf, eLpNorm_one_eq_lintegral_eNorm, weightedMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀' (by fun_prop)
      hf.aestronglyMeasurable.eNorm, l1WeightedNorm_def,
    ← ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn1),
    ofReal_integral_eq_lintegral_ofReal hint1 hnn1]
  · congr 1
    refine lintegral_congr_ae ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    have hx1 : 0 ≤ 1 + x := by linarith [mem_Ioi.mp hx]
    rw [Pi.mul_apply, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hx1]
  · exact hf.aestronglyMeasurable

/-- For a nonnegative function on $(0, \infty)$, $f \in L^1_1(\mathbb{R}_+)$ if and only if
both $M_0$ and $M_1$ are finite. -/
theorem inL1Weighted_nonneg_iff_moments {f : ℝ → ℝ}
    (hmeas : AEMeasurable f (volume.restrict (Ioi (0 : ℝ))))
    (hnn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ f x) :
    InL1Weighted f ↔
      momentENNReal (fun x _ ↦ f x) 0 0 < ⊤ ∧ momentENNReal (fun x _ ↦ f x) 1 0 < ⊤ := by
  have hm0 : AEMeasurable (fun x ↦ (x : ℝ) ^ 0 * f x) (volume.restrict (Ioi 0)) := by
    simpa using hmeas
  have hm1_id : AEMeasurable (fun x ↦ id x * f x) (volume.restrict (Ioi 0)) :=
    aemeasurable_id.mul hmeas
  have hm1 : AEMeasurable (fun x ↦ (x : ℝ) ^ 1 * f x) (volume.restrict (Ioi 0)) := by
    simpa only [pow_one, id_def] using hm1_id
  have hnn0 : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ (x : ℝ) ^ 0 * f x := by
    simpa using hnn
  have hnn1 : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ (x : ℝ) ^ 1 * f x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hnn] with x hx0 hfx
    simpa using mul_nonneg (mem_Ioi.mp hx0).le hfx
  rw [momentENNReal_def, momentENNReal_def,
    genMomentENNReal_lt_top_iff hm0 hnn0, genMomentENNReal_lt_top_iff hm1 hnn1, inL1Weighted_def]
  simp only [pow_zero, one_mul, pow_one]
  constructor
  · rintro ⟨_, h⟩
    have hcongr : IntegrableOn (fun x ↦ (1 + x) * f x) (Ioi (0 : ℝ)) := by
      refine h.congr ?_
      filter_upwards [hnn] with x hfx
      rw [abs_of_nonneg hfx]
    refine ⟨?_, ?_⟩
    · refine hcongr.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hnn] with x hx0 hfx
      rw [Real.norm_of_nonneg hfx]
      nlinarith [mem_Ioi.mp hx0]
    · refine hcongr.mono' hm1_id.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hnn] with x hx0 hfx
      have hxpos : 0 ≤ x := (mem_Ioi.mp hx0).le
      rw [Real.norm_of_nonneg (mul_nonneg hxpos hfx)]
      nlinarith
  · rintro ⟨h0, h1⟩
    refine ⟨hmeas.aestronglyMeasurable, (h0.add h1).congr ?_⟩
    filter_upwards [hnn] with x hfx
    simp only [Pi.add_apply, abs_of_nonneg hfx]
    ring

theorem l1WeightedNorm_nonneg_eq_moments {f : ℝ → ℝ}
    (h0 : IntegrableOn f (Ioi (0 : ℝ))) (h1 : IntegrableOn (fun x ↦ x * f x) (Ioi (0 : ℝ)))
    (hnn : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ f x) :
    l1WeightedNorm f = moment (fun x _ ↦ f x) 0 0 + moment (fun x _ ↦ f x) 1 0 := by
  rw [l1WeightedNorm_def, moment_zero_order, moment_one_order, genMoment_def, genMoment_def]
  simp only [one_mul]
  rw [← integral_add h0 h1]
  refine setIntegral_congr_ae measurableSet_Ioi ?_
  filter_upwards [ae_restrict_iff' measurableSet_Ioi |>.mp hnn] with x hx hx0
  rw [abs_of_nonneg (hx hx0)]
  ring

end KernelsAndSpaces

section OperatorsAndSolutions

/-- Product integrability of $b(x) Q[u](x, s)$ on $(0, r] \times (0, T]$ for a weak solution. -/
theorem weakSolution_truncGenMoment_integrable_prod {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsWeakSolution K u₀ T u)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) {r : ℝ} :
    IntegrableOn (fun p : ℝ × ℝ ↦ b p.1 * coagOp K u p.1 p.2) (Ioc 0 r ×ˢ Ioc 0 T) := by
  have hcomp : IsCompact (Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) T) := isCompact_Icc.prod isCompact_Icc
  have hsub : Icc (0 : ℝ) r ×ˢ Icc (0 : ℝ) T ⊆ Ici (0 : ℝ) ×ˢ Icc (0 : ℝ) T :=
    prod_mono Icc_subset_Ici_self Subset.rfl
  have hgain := (hu.gain_locInt.mono_set hsub).integrableOn_isCompact hcomp
  have hloss := (hu.loss_locInt.mono_set hsub).integrableOn_isCompact hcomp
  have hcoag : IntegrableOn (Function.uncurry (coagOp K u)) (Ioc 0 r ×ˢ Ioc 0 T) :=
    (hgain.sub hloss).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hb_cont : ContinuousOn (fun p : ℝ × ℝ ↦ b p.1) (Icc 0 r ×ˢ Icc 0 T) :=
    hb.comp continuous_fst.continuousOn (fun p hp ↦ hp.1.1)
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hb_cont
  refine hcoag.bdd_mul (c := M) (hb_cont.mono (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    |>.aestronglyMeasurable (measurableSet_Ioc.prod measurableSet_Ioc)) ?_
  refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp ↦ ?_
  exact hM p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩

private theorem weakSolution_truncGenMoment_integrableOn_Ioc {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ}
    {T : ℝ} {u : ℝ → ℝ → ℝ} (hu : IsWeakSolution K u₀ T u)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun s ↦ ∫ x in (0 : ℝ)..r, b x * coagOp K u x s) (Ioc 0 T) := by
  have hprod := weakSolution_truncGenMoment_integrable_prod hu hb (r := r)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod
  refine IntegrableOn.congr_fun (Integrable.integral_prod_right hprod) ?_ measurableSet_Ioc
  intro s _
  dsimp only
  rw [intervalIntegral.integral_of_le hr]

/-- **Proposition 3.3 (continuity)**: For a weak solution $u$ on $[0, T]$ and
$b \in C^0(\overline{\mathbb{R}}_+)$, $t \mapsto m^b(r, t)$ is continuous on $[0, T]$. -/
theorem weakSolution_truncGenMoment_continuousOn {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hu : IsWeakSolution K u₀ T u)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) {r : ℝ} (hr : 0 ≤ r) :
    ContinuousOn (fun t ↦ truncGenMoment u b r t) (Icc (0 : ℝ) T) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [continuousOn_const]
  · have hg : IntervalIntegrable (fun s ↦ ∫ x in (0 : ℝ)..r, b x * coagOp K u x s) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
        (weakSolution_truncGenMoment_integrableOn_Ioc hu hb hr)
    have hprim := intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc
    rw [uIcc_of_le hT.le] at hprim
    have hcont : ContinuousOn
        (fun t ↦ (∫ x in (0 : ℝ)..r, b x * u₀ x) +
          ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..r, b x * coagOp K u x s) (Icc (0 : ℝ) T) :=
      continuousOn_const.add hprim
    exact hcont.congr fun t ht ↦ hu.weak_eq b hb r hr_pos t ht

/-- **Proposition 3.3 (a.e. derivative)**: For a weak solution $u$ on $[0, T]$ and
$b \in C^0(\overline{\mathbb{R}}_+)$, $\partial_t m^b(r, t) = \int_0^r b(x) Q[u](x, t)\,dx$
for a.e. $t \in (0, T)$. -/
theorem weakSolution_truncGenMoment_hasDerivAt {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hu : IsWeakSolution K u₀ T u)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      HasDerivAt (fun s ↦ truncGenMoment u b r s)
        (∫ x in (0 : ℝ)..r, b x * coagOp K u x t) t := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · refine ae_of_all _ fun t ↦ ?_
    simp [hasDerivAt_const]
  · have hg : IntervalIntegrable (fun s ↦ ∫ x in (0 : ℝ)..r, b x * coagOp K u x s) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
        (weakSolution_truncGenMoment_integrableOn_Ioc hu hb hr)
    have hderiv := _root_.IntervalIntegrable.ae_hasDerivAt_integral
      (f := fun s ↦ ∫ x in (0 : ℝ)..r, b x * coagOp K u x s) hg
    rw [uIcc_of_le hT.le] at hderiv
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hderiv] with t ht ht_mem
    have h1 := ht (Ioo_subset_Icc_self ht_mem) 0 (left_mem_Icc.mpr hT.le)
    have hconst : HasDerivAt (fun _ : ℝ ↦ ∫ x in (0 : ℝ)..r, b x * u₀ x) 0 t := hasDerivAt_const t _
    have hsum := hconst.add h1
    rw [zero_add] at hsum
    refine hsum.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs
    exact hu.weak_eq b hb r hr_pos s (Ioo_subset_Icc_self hs)

/-- **Proposition 3.3 (initial value)**: $m^b(r, 0) = \int_0^r b(x) u_0(x)\,dx$. -/
theorem weakSolution_truncGenMoment_zero_time {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hu : IsWeakSolution K u₀ T u)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) {r : ℝ} (hr : 0 ≤ r) :
    truncGenMoment u b r 0 = ∫ x in (0 : ℝ)..r, b x * u₀ x := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · have h := hu.weak_eq b hb r hr_pos 0 (left_mem_Icc.mpr hT.le)
    simpa using h

/-- **Proposition 3.3 ($L^1(0, T)$ derivative)**: For a weak solution $u$ on $[0, T]$,
$b \in C^0(\overline{\mathbb{R}}_+)$, and $r \ge 0$, the weak/a.e. time derivative
$t \mapsto \int_0^r b(x) Q[u](x, t)\,dx$ belongs to $L^1(0, T)$. -/
theorem weakSolution_truncGenMoment_deriv_integrableOn {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsWeakSolution K u₀ T u)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) {r : ℝ} (hr : 0 ≤ r) :
    IntegrableOn (fun t ↦ ∫ x in (0 : ℝ)..r, b x * coagOp K u x t) (Ioo (0 : ℝ) T) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · exact (weakSolution_truncGenMoment_integrableOn_Ioc hu hb hr).mono_set Ioo_subset_Ioc_self

/-- **Proposition 3.3 ($W^{1,1}(0, T)$ regularity)**: For a weak solution $u$ on $[0, T]$,
$b \in C^0(\overline{\mathbb{R}}_+)$, and $r \ge 0$, $t \mapsto m^b(r, t)$ is absolutely
continuous on $[0, T]$ (hence in $W^{1,1}(0, T)$). -/
theorem weakSolution_truncGenMoment_absolutelyContinuous {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hu : IsWeakSolution K u₀ T u)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) {r : ℝ} (hr : 0 ≤ r) :
    AbsolutelyContinuousOnInterval (truncGenMoment u b r) 0 T := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hconst : truncGenMoment u b 0 = fun _ ↦ (0 : ℝ) := by
      ext t
      simp
    rw [hconst]
    exact (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval
  · have hg : IntervalIntegrable (fun s ↦ ∫ x in (0 : ℝ)..r, b x * coagOp K u x s) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
        (weakSolution_truncGenMoment_integrableOn_Ioc hu hb hr)
    have hac_prim : AbsolutelyContinuousOnInterval
        (fun t ↦ (∫ x in (0 : ℝ)..r, b x * u₀ x) +
          ∫ s in (0 : ℝ)..t, ∫ x in (0 : ℝ)..r, b x * coagOp K u x s) 0 T :=
      (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval.add
        (hg.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc)
    refine hac_prim.congr' ?_
    refine Filter.Eventually.filter_mono inf_le_right
      (Filter.eventually_principal.mpr fun E hE ↦ ?_)
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have h1 : (E.2 i).1 ∈ Icc (0 : ℝ) T := uIcc_of_le hT.le ▸ (hE.1 i hi).1
    have h2 : (E.2 i).2 ∈ Icc (0 : ℝ) T := uIcc_of_le hT.le ▸ (hE.1 i hi).2
    rw [hu.weak_eq b hb r hr_pos (E.2 i).1 h1, hu.weak_eq b hb r hr_pos (E.2 i).2 h2]

/-- Fundamental theorem of calculus for truncated generalized moments of weak solutions:
$m^b(r, t) - m^b(r, s) = \int_s^t \int_0^r b(x) Q[u](x, \tau)\,dx\,d\tau$. -/
theorem weakSolution_truncGenMoment_sub_eq_integral {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hu : IsWeakSolution K u₀ T u)
    {b : ℝ → ℝ} (hb : ContinuousOn b (Ici (0 : ℝ))) {r : ℝ} (hr : 0 ≤ r)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) :
    truncGenMoment u b r t - truncGenMoment u b r s =
      ∫ τ in s..t, ∫ x in (0 : ℝ)..r, b x * coagOp K u x τ := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp
  · have hprod := weakSolution_truncGenMoment_integrable_prod hu hb (r := r)
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hprod
    have hg_int : IntegrableOn (fun τ ↦ ∫ x in (0 : ℝ)..r, b x * coagOp K u x τ) (Ioc 0 T) := by
      refine IntegrableOn.congr_fun (Integrable.integral_prod_right hprod) ?_ measurableSet_Ioc
      intro τ _
      dsimp only
      rw [intervalIntegral.integral_of_le hr]
    have hg : IntervalIntegrable (fun τ ↦ ∫ x in (0 : ℝ)..r, b x * coagOp K u x τ) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hg_int
    have hsub1 : [[(0 : ℝ), s]] ⊆ [[(0 : ℝ), T]] := by
      rw [uIcc_of_le hs.1, uIcc_of_le hT.le]
      exact Icc_subset_Icc le_rfl hs.2
    have hsub2 : [[s, t]] ⊆ [[(0 : ℝ), T]] := uIcc_subset_uIcc (uIcc_of_le hT.le ▸ hs)
      (uIcc_of_le hT.le ▸ ht)
    rw [hu.weak_eq b hb r hr_pos t ht, hu.weak_eq b hb r hr_pos s hs, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_add_adjacent_intervals (hg.mono_set hsub1) (hg.mono_set hsub2)]
    ring

/-- Pointwise-in-time almost everywhere nonnegativity of a weak solution on $[0, T]$:
for every $t \in [0, T]$, $u(x, t) \ge 0$ for a.e. $x \in (0, \infty)$. -/
theorem weakSolution_nonneg_at {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hu : IsWeakSolution K u₀ T u)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u x t := by
  have hu_nn_prod :
      ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Icc (0 : ℝ) T))),
        0 ≤ u p.1 p.2 := by
    rw [Measure.prod_restrict]
    exact hu.u_nonneg
  have hu_nn_swap :
      ∀ᵐ p ∂((volume.restrict (Icc (0 : ℝ) T)).prod (volume.restrict (Ioi (0 : ℝ)))),
        0 ≤ u p.2 p.1 :=
    (Measure.measurePreserving_swap (μ := volume.restrict (Icc (0 : ℝ) T))
      (ν := volume.restrict (Ioi (0 : ℝ)))).quasiMeasurePreserving.ae hu_nn_prod
  have hae_s :
      ∀ᵐ s ∂volume.restrict (Icc (0 : ℝ) T),
        ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u x s :=
    Measure.ae_ae_of_ae_prod hu_nn_swap
  have hex : ∀ n : ℕ, ∃ s ∈ Icc (0 : ℝ) T,
      |s - t| < 1 / ((n : ℝ) + 1) ∧ ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u x s := by
    intro n
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    set a : ℝ := max 0 (t - ε)
    set b : ℝ := min T (t + ε)
    have hab : a < b := by
      simp only [a, b, lt_min_iff, max_lt_iff]
      exact ⟨⟨hT, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
    have hsub_icc : Ioo a b ⊆ Icc (0 : ℝ) T := fun s hs ↦
      ⟨(le_max_left 0 (t - ε)).trans hs.1.le, hs.2.le.trans (min_le_left T (t + ε))⟩
    have hmeas_pos : (volume.restrict (Icc (0 : ℝ) T)) (Ioo a b) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub_icc, Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
    have hne : ∃ s ∈ Ioo a b, ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u x s := by
      by_contra hnone
      have hsub_null :
          Ioo a b ⊆ {s | ¬∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u x s} :=
        fun s hs hnn ↦ hnone ⟨s, hs, hnn⟩
      have hzero : (volume.restrict (Icc (0 : ℝ) T)) (Ioo a b) = 0 :=
        measure_mono_null hsub_null (ae_iff.mp hae_s)
      exact hmeas_pos hzero
    obtain ⟨s, hs_mem, hs_nn⟩ := hne
    refine ⟨s, hsub_icc hs_mem, ?_, hs_nn⟩
    rw [abs_lt]
    have h1 : t - ε < s := (le_max_right 0 (t - ε)).trans_lt hs_mem.1
    have h2 : s < t + ε := hs_mem.2.trans_le (min_le_right T (t + ε))
    exact ⟨by linarith, by linarith⟩
  choose s hs_mem hs_dist hs_nn using hex
  have hs_tendsto : Tendsto s atTop (𝓝 t) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    refine (hs_dist n).trans ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hn_pos]
    have hN_le : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    have h1 : 1 / δ < (n : ℝ) + 1 := by linarith
    have h2 : 1 < δ * ((n : ℝ) + 1) := by
      rwa [div_lt_iff₀ hδ, mul_comm] at h1
    linarith
  have hs_within : Tendsto s atTop (𝓝[Icc (0 : ℝ) T] t) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hs_tendsto
      (Filter.Eventually.of_forall hs_mem)
  have hIoc_nn : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) ((n : ℝ) + 1)), 0 ≤ u x t := by
    intro n
    have hr : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    refine ae_nonneg_of_continuous_integral_nonneg (hu.u_locInt_t t ht ((n : ℝ) + 1) hr) ?_
    intro b hb_cont hb_nn
    have hcont : ContinuousOn (fun τ ↦ truncGenMoment u b ((n : ℝ) + 1) τ) (Icc (0 : ℝ) T) :=
      weakSolution_truncGenMoment_continuousOn hT hu hb_cont.continuousOn hr
    have htend : Tendsto (fun k ↦ truncGenMoment u b ((n : ℝ) + 1) (s k)) atTop
        (𝓝 (truncGenMoment u b ((n : ℝ) + 1) t)) :=
      (hcont t ht).tendsto.comp hs_within
    have hge : 0 ≤ truncGenMoment u b ((n : ℝ) + 1) t := by
      refine ge_of_tendsto' htend fun k ↦ ?_
      exact truncGenMoment_nonneg hr (fun x _ ↦ hb_nn x)
        (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (hs_nn k))
    rwa [truncGenMoment_eq_setIntegral hr] at hge
  have hunion : (⋃ n : ℕ, Ioc (0 : ℝ) ((n : ℝ) + 1)) = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, hx, by linarith⟩
  rw [← hunion, ae_restrict_iUnion_iff]
  exact hIoc_nn

/-- For a weak solution $u$ with initial data $u_0 \in L^1_1(\mathbb{R}_+)$,
$u(\cdot, 0) = u_0$ almost everywhere on $(0, \infty)$. -/
theorem weakSolution_init_ae_eq {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ} {u : ℝ → ℝ → ℝ}
    (hT : 0 < T) (hu : IsWeakSolution K u₀ T u)
    (hu₀_inL1 : InL1Weighted u₀) :
    (fun x ↦ u x 0) =ᵐ[volume.restrict (Ioi (0 : ℝ))] u₀ := by
  have hu₀_int : IntegrableOn u₀ (Ioi (0 : ℝ)) := by
    refine hu₀_inL1.2.mono' hu₀_inL1.1 ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    rw [Real.norm_eq_abs]
    nlinarith [mem_Ioi.mp hx, abs_nonneg (u₀ x)]
  have hIoc_eq : ∀ n : ℕ,
      (fun x ↦ u x 0) =ᵐ[volume.restrict (Ioc (0 : ℝ) ((n : ℝ) + 1))] u₀ := by
    intro n
    have hr : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    refine ae_eq_of_continuous_integral_eq
      (hu.u_locInt_t 0 (left_mem_Icc.mpr hT.le) ((n : ℝ) + 1) hr)
      (hu₀_int.mono_set Ioc_subset_Ioi_self) ?_
    intro b hb_cont _
    have h0 := weakSolution_truncGenMoment_zero_time hT hu hb_cont.continuousOn hr
    rwa [truncGenMoment_eq_setIntegral hr, intervalIntegral.integral_of_le hr] at h0
  have hunion : (⋃ n : ℕ, Ioc (0 : ℝ) ((n : ℝ) + 1)) = Ioi (0 : ℝ) := by
    ext x
    simp only [mem_iUnion, mem_Ioc, mem_Ioi]
    refine ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, hx, by linarith⟩
  change ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), u x 0 = u₀ x
  rw [← hunion, ae_restrict_iUnion_iff]
  exact hIoc_eq

/-- For a weak solution $u$ with initial data $u_0 \in L^1_1(\mathbb{R}_+)$ and any weight $b$,
the initial generalized moments of $u$ at $t = 0$ coincide with those of $u_0$. -/
theorem weakSolution_init_genMoment_eq {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hu : IsWeakSolution K u₀ T u)
    (hu₀_inL1 : InL1Weighted u₀) (b : ℝ → ℝ) :
    genMomentENNReal u b 0 = genMomentENNReal (fun x _ ↦ u₀ x) b 0 ∧
      genMoment u b 0 = genMoment (fun x _ ↦ u₀ x) b 0 := by
  have hae := weakSolution_init_ae_eq hT hu hu₀_inL1
  constructor
  · refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  · refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]

/-- For a weak solution $u$ with nonnegative initial data $u_0 \in L^1_1(\mathbb{R}_+)$,
the initial zeroth and first moments of $u$ are finite and coincide with those of $u_0$. -/
theorem weakSolution_init_moments_finite_and_eq {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hT : 0 < T) (hu : IsWeakSolution K u₀ T u)
    (hu₀_nonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀) :
    momentENNReal u 0 0 < ⊤ ∧ momentENNReal u 1 0 < ⊤ ∧
      moment u 0 0 = moment (fun x _ ↦ u₀ x) 0 0 ∧
      moment u 1 0 = moment (fun x _ ↦ u₀ x) 1 0 := by
  obtain ⟨h0_fin, h1_fin⟩ :=
    (inL1Weighted_nonneg_iff_moments hu₀_inL1.1.aemeasurable hu₀_nonneg).mp hu₀_inL1
  obtain ⟨h0_enn, h0_eq⟩ := weakSolution_init_genMoment_eq hT hu hu₀_inL1 (fun x ↦ x ^ 0)
  obtain ⟨h1_enn, h1_eq⟩ := weakSolution_init_genMoment_eq hT hu hu₀_inL1 (fun x ↦ x ^ 1)
  refine ⟨?_, ?_, h0_eq, h1_eq⟩
  · simpa only [momentENNReal_def, h0_enn] using h0_fin
  · simpa only [momentENNReal_def, h1_enn] using h1_fin

/-- For a weak solution $u$ on $[0, T]$, the loss integrand $y \mapsto K(x, y) u(x, t) u(y, t)$
is integrable on $(0, \infty)$ for a.e. $t \in (0, T)$ and a.e. $x \in (0, \infty)$. -/
theorem weakSolution_loss_integrable_ae {K : ℝ → ℝ → ℝ} {u₀ : ℝ → ℝ} {T : ℝ}
    {u : ℝ → ℝ → ℝ} (hu : IsWeakSolution K u₀ T u) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)),
        IntegrableOn (fun y ↦ K x y * u x t * u y t) (Ioi (0 : ℝ)) := by
  have hprod :
      ∀ᵐ p ∂((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) T))),
        IntegrableOn (fun y ↦ K p.1 y * u p.1 p.2 * u y p.2) (Ioi (0 : ℝ)) := by
    rw [Measure.prod_restrict]
    exact ae_restrict_of_ae_restrict_of_subset
      (prod_mono Subset.rfl Ioo_subset_Icc_self) hu.loss_integrable
  have hswap :
      ∀ᵐ p ∂((volume.restrict (Ioo (0 : ℝ) T)).prod (volume.restrict (Ioi (0 : ℝ)))),
        IntegrableOn (fun y ↦ K p.2 y * u p.2 p.1 * u y p.1) (Ioi (0 : ℝ)) :=
    (Measure.measurePreserving_swap (μ := volume.restrict (Ioo (0 : ℝ) T))
      (ν := volume.restrict (Ioi (0 : ℝ)))).quasiMeasurePreserving.ae hprod
  exact Measure.ae_ae_of_ae_prod hswap

/-- **Fundamental triangle Fubini and symmetry identity** for the coagulation operator:
for a symmetric kernel $K$, weight $b$, cutoff $r \ge 0$, and function $v$ whose triangle and
tail coagulation integrands are integrable,
$$\int_0^r b(x) Q[v](x)\,dx = \frac{1}{2} \int_0^r \int_0^{r-x}
  (b(x+y)-b(x)-b(y)) K(x,y) v(x) v(y)\,dy\,dx
  - \int_0^r b(x) v(x) \left(\int_{r-x}^\infty K(x,y) v(y)\,dy\right) dx.$$ -/
theorem integral_mul_coagOp_eq {K : ℝ → ℝ → ℝ} (hK : IsCoagulationKernel K)
    {b v : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hgain_tri : IntegrableOn
      ({q : ℝ × ℝ | q.1 + q.2 ≤ r}.indicator (fun q ↦ b (q.1 + q.2) * K q.1 q.2 * v q.1 * v q.2))
      (Ioc 0 r ×ˢ Ioc 0 r))
    (hdiag_tri : IntegrableOn
      ({q : ℝ × ℝ | q.1 + q.2 ≤ r}.indicator (fun q ↦ b q.1 * K q.1 q.2 * v q.1 * v q.2))
      (Ioc 0 r ×ˢ Ioc 0 r))
    (hloss_int : IntegrableOn (fun p : ℝ × ℝ ↦ b p.1 * K p.1 p.2 * v p.1 * v p.2)
      (Ioc 0 r ×ˢ Ioi (0 : ℝ))) :
    (∫ x in (0 : ℝ)..r, b x * coagOp K (fun x _ ↦ v x) x 0) =
      (1 / 2 : ℝ) * (∫ x in (0 : ℝ)..r, ∫ y in (0 : ℝ)..(r - x),
        (b (x + y) - b x - b y) * K x y * v x * v y) -
      ∫ x in (0 : ℝ)..r, b x * v x * ∫ y in Ioi (r - x), K x y * v y := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 + q.2 ≤ r}
  let T : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.2 < q.1}
  rw [IntegrableOn, Measure.volume_eq_prod,
    ← Measure.prod_restrict] at hgain_tri hdiag_tri hloss_int
  -- Helper: reducing integral of `S.indicator F` over product measure to iterated integral
  have h_S_iter : ∀ (F : ℝ × ℝ → ℝ),
      Integrable (S.indicator F)
        ((volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioc 0 r))) →
      (∫ p, S.indicator F p
        ∂((volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioc 0 r)))) =
      ∫ x in Ioc 0 r, ∫ y in Ioc 0 (r - x), F (x, y) := by
    intro F hF
    rw [integral_prod _ hF]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hsub : Ioc 0 (r - x) ⊆ Ioc 0 r := Ioc_subset_Ioc_right (by linarith [hx.1])
    rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    simp only [S, indicator_apply, mem_ofPred_eq, mem_Ioc]
    by_cases hxy : x + y ≤ r
    · have : 0 < y ∧ y ≤ r - x := ⟨hy.1, by linarith⟩
      simp [hxy, this]
    · have : ¬(0 < y ∧ y ≤ r - x) := fun h ↦ hxy (by linarith [h.2])
      simp [hxy, this]
  -- 1. Extend `hgain_tri` to `ℝ × ℝ` and shear by `(x, y) ↦ (x - y, y)`
  let G : ℝ × ℝ → ℝ := (Ioc 0 r ×ˢ Ioc 0 r).indicator
    (S.indicator (fun q : ℝ × ℝ ↦ b (q.1 + q.2) * K q.1 q.2 * v q.1 * v q.2))
  have hG_int : Integrable G (volume.prod volume) := by
    have h1 : IntegrableOn
        (S.indicator (fun q : ℝ × ℝ ↦ b (q.1 + q.2) * K q.1 q.2 * v q.1 * v q.2))
        ((Ioc 0 r ×ˢ Ioc 0 r) ∩ univ) (volume.prod volume) := by
      rw [inter_univ, IntegrableOn, ← Measure.prod_restrict]
      exact hgain_tri
    rw [← integrableOn_univ, integrableOn_indicator_iff
      (measurableSet_Ioc.prod measurableSet_Ioc).nullMeasurableSet]
    exact h1
  let G_shear : ℝ × ℝ → ℝ := fun q ↦ G (q.1 - q.2, q.2)
  have hG_shear_int : Integrable G_shear (volume.prod volume) := by
    have hshear_meas : Measurable (fun q : ℝ × ℝ ↦ (q.1 - q.2, q.2)) :=
      (measurable_fst.sub measurable_snd).prodMk measurable_snd
    have hmp : MeasurePreserving (fun q : ℝ × ℝ ↦ (q.1 - q.2, q.2))
        (volume.prod volume) (volume.prod volume) := by
      refine ⟨hshear_meas, ?_⟩
      change Measure.map (fun q : ℝ × ℝ ↦ (q.1 - q.2, q.2)) (volume.prod volume) =
        volume.prod volume
      symm
      refine Measure.prod_eq fun s t hs ht ↦ ?_
      rw [Measure.map_apply hshear_meas (hs.prod ht),
        ← lintegral_indicator_one (hshear_meas (hs.prod ht)),
        ← Measure.prod_prod s t]
      change (∫⁻ q : ℝ × ℝ, (s ×ˢ t).indicator (1 : ℝ × ℝ → ℝ≥0∞) (q.1 - q.2, q.2)
          ∂volume.prod volume) = (volume.prod volume) (s ×ˢ t)
      have h1 : (∫⁻ q : ℝ × ℝ, (s ×ˢ t).indicator (1 : ℝ × ℝ → ℝ≥0∞) (q.1 - q.2, q.2)
            ∂volume.prod volume) =
          ∫⁻ y : ℝ, ∫⁻ x : ℝ, (s ×ˢ t).indicator (1 : ℝ × ℝ → ℝ≥0∞) (x - y, y) ∂volume ∂volume :=
        lintegral_prod_symm (fun q : ℝ × ℝ ↦ (s ×ˢ t).indicator (1 : ℝ × ℝ → ℝ≥0∞) (q.1 - q.2, q.2))
          (((Measurable.indicator measurable_const (hs.prod ht)).comp hshear_meas).aemeasurable)
      have h2 : (∫⁻ y : ℝ, ∫⁻ x : ℝ, (s ×ˢ t).indicator (1 : ℝ × ℝ → ℝ≥0∞) (x - y, y)
            ∂volume ∂volume) =
          ∫⁻ y : ℝ, ∫⁻ x : ℝ, (s ×ˢ t).indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, y) ∂volume ∂volume := by
        refine lintegral_congr fun y ↦ ?_
        exact (measurePreserving_sub_right volume y).lintegral_comp
          ((Measurable.indicator measurable_const (hs.prod ht)).comp
            (measurable_id.prodMk measurable_const))
      exact h1.trans (h2.trans
        ((lintegral_prod_symm (fun q : ℝ × ℝ ↦ (s ×ˢ t).indicator (1 : ℝ × ℝ → ℝ≥0∞) q)
          ((Measurable.indicator measurable_const (hs.prod ht)).aemeasurable)).symm.trans
          (lintegral_indicator_one (hs.prod ht))))
    let e : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
      { toFun := fun q ↦ (q.1 - q.2, q.2)
        invFun := fun q ↦ (q.1 + q.2, q.2)
        left_inv := fun ⟨x, y⟩ ↦ by simp
        right_inv := fun ⟨x, y⟩ ↦ by simp
        measurable_toFun := hshear_meas
        measurable_invFun := (measurable_fst.add measurable_snd).prodMk measurable_snd }
    have hmeas : AEStronglyMeasurable G_shear (volume.prod volume) :=
      (hmp.aestronglyMeasurable_comp_iff e.measurableEmbedding).mpr hG_int.aestronglyMeasurable
    rw [integrable_prod_iff' hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [Integrable.prod_left_ae hG_int] with y hy
      exact (measurePreserving_sub_right volume y).integrable_comp_emb
        (MeasurableEquiv.subRight y).measurableEmbedding |>.mpr hy
    · have hnorm : (fun y ↦ ∫ x : ℝ, ‖G_shear (x, y)‖) = fun y ↦ ∫ x : ℝ, ‖G (x, y)‖ := by
        ext y
        exact (measurePreserving_sub_right volume y).integral_comp
          (MeasurableEquiv.subRight y).measurableEmbedding (fun x ↦ ‖G (x, y)‖)
      rw [hnorm]
      exact hG_int.integral_norm_prod_right
  have hgain_int : Integrable
      (T.indicator (fun q ↦ b q.1 * (K (q.1 - q.2) q.2 * v q.2 * v (q.1 - q.2))))
      ((volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioc 0 r))) := by
    rw [Measure.prod_restrict]
    change IntegrableOn _ (Ioc 0 r ×ˢ Ioc 0 r) (volume.prod volume)
    rw [← inter_univ (Ioc 0 r ×ˢ Ioc 0 r),
      ← integrableOn_indicator_iff (measurableSet_Ioc.prod measurableSet_Ioc).nullMeasurableSet,
      integrableOn_univ]
    refine hG_shear_int.congr ?_
    refine ae_of_all _ fun ⟨x, y⟩ ↦ ?_
    simp only [G_shear, G, S, T, indicator_apply, mem_prod, mem_Ioc, mem_ofPred_eq,
      sub_add_cancel, ← ite_and]
    have hiff : (((0 < x - y ∧ x - y ≤ r) ∧ 0 < y ∧ y ≤ r) ∧ x ≤ r) ↔
        (((0 < x ∧ x ≤ r) ∧ 0 < y ∧ y ≤ r) ∧ y < x) := by
      constructor
      · rintro ⟨⟨⟨hxy_pos, _⟩, hy⟩, hxr⟩
        exact ⟨⟨⟨by linarith [hy.1], hxr⟩, hy⟩, sub_pos.mp hxy_pos⟩
      · rintro ⟨⟨hx, hy⟩, hyx⟩
        exact ⟨⟨⟨sub_pos.mpr hyx, by linarith [hx.2, hy.1]⟩, hy⟩, hx.2⟩
    by_cases h : ((0 < x ∧ x ≤ r) ∧ 0 < y ∧ y ≤ r) ∧ y < x
    · have hl : ((0 < x - y ∧ x - y ≤ r) ∧ 0 < y ∧ y ≤ r) ∧ x ≤ r := hiff.mpr h
      simp only [hl, h]
      ac_rfl
    · have hl : ¬(((0 < x - y ∧ x - y ≤ r) ∧ 0 < y ∧ y ≤ r) ∧ x ≤ r) := fun hm ↦ h (hiff.mp hm)
      simp only [hl, h, ite_false]
  -- 2. Gain integral = (1/2) * ∫_0^r ∫_0^{r-x} b(x+y) K(x,y) v(x) v(y)
  have h_gain_eq : (∫ x in Ioc 0 r, b x * gainOp K (fun x _ ↦ v x) x 0) =
      (1 / 2 : ℝ) * ∫ x in Ioc 0 r, ∫ y in Ioc 0 (r - x), b (x + y) * K x y * v x * v y := by
    have h1 : (∫ x in Ioc 0 r, b x * gainOp K (fun x _ ↦ v x) x 0) =
        (1 / 2 : ℝ) * ∫ p,
          T.indicator (fun q ↦ b q.1 * (K (q.1 - q.2) q.2 * v q.2 * v (q.1 - q.2))) p
          ∂((volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioc 0 r))) := by
      rw [integral_prod _ hgain_int, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
      rw [gainOp_def, ← mul_assoc, mul_comm (b x) (1 / 2 : ℝ), mul_assoc]
      congr 1
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul]
      have hsub : Ioo 0 x ⊆ Ioc 0 r := Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hx.2)
      rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      simp only [T, indicator_apply, mem_ofPred_eq, mem_Ioo]
      by_cases hyx : y < x
      · have : 0 < y ∧ y < x := ⟨hy.1, hyx⟩
        simp [hyx, this]
      · simp [hyx]
    have h2 : (∫ p,
          T.indicator (fun q ↦ b q.1 * (K (q.1 - q.2) q.2 * v q.2 * v (q.1 - q.2))) p
          ∂((volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioc 0 r)))) =
        ∫ y in Ioc 0 r, ∫ z in Ioc 0 (r - y), b (z + y) * K z y * v z * v y := by
      rw [integral_prod_symm _ hgain_int]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
      have hsub : Ioc y r ⊆ Ioc 0 r := Ioc_subset_Ioc_left hy.1.le
      have hind : (∫ x in Ioc 0 r,
          T.indicator (fun q ↦ b q.1 * (K (q.1 - q.2) q.2 * v q.2 * v (q.1 - q.2))) (x, y)) =
          ∫ x in Ioc y r, b x * (K (x - y) y * v y * v (x - y)) := by
        rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
        simp only [T, indicator_apply, mem_ofPred_eq, mem_Ioc]
        by_cases hyx : y < x
        · have : y < x ∧ x ≤ r := ⟨hyx, hx.2⟩
          simp [hyx, this]
        · simp [hyx]
      have hshift : (∫ x in y..r, b x * (K (x - y) y * v y * v (x - y))) =
          ∫ x in y..r, b ((x - y) + y) * (K (x - y) y * v y * v (x - y)) := by
        simp only [sub_add_cancel]
      rw [hind, ← intervalIntegral.integral_of_le hy.2, hshift,
        intervalIntegral.integral_comp_sub_right
          (fun z ↦ b (z + y) * (K z y * v y * v z)) y,
        sub_self, intervalIntegral.integral_of_le (sub_nonneg.mpr hy.2)]
      refine setIntegral_congr_fun measurableSet_Ioc fun z _ ↦ ?_
      ring
    rw [h1, h2]
    congr 1
    rw [← h_S_iter (fun q ↦ b (q.1 + q.2) * K q.1 q.2 * v q.1 * v q.2) hgain_tri,
      integral_prod_symm _ hgain_tri]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    have hsub : Ioc 0 (r - y) ⊆ Ioc 0 r := Ioc_subset_Ioc_right (by linarith [hy.1])
    rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    simp only [indicator_apply, mem_ofPred_eq, mem_Ioc]
    by_cases hxy : x + y ≤ r
    · have : 0 < x ∧ x ≤ r - y := ⟨hx.1, by linarith⟩
      simp [hxy, this]
    · have : ¬(0 < x ∧ x ≤ r - y) := fun h ↦ hxy (by linarith [h.2])
      simp [hxy, this]
  -- 3. Symmetry on `S` for `b x` vs `b y`
  have h_diag_symm : (∫ x in Ioc 0 r, ∫ y in Ioc 0 (r - x), b x * K x y * v x * v y) =
      ∫ x in Ioc 0 r, ∫ y in Ioc 0 (r - x), b y * K x y * v x * v y := by
    rw [← h_S_iter (fun q ↦ b q.1 * K q.1 q.2 * v q.1 * v q.2) hdiag_tri,
      integral_prod_symm _ hdiag_tri]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    have hsub : Ioc 0 (r - y) ⊆ Ioc 0 r := Ioc_subset_Ioc_right (by linarith [hy.1])
    rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    simp only [indicator_apply, mem_ofPred_eq, mem_Ioc]
    by_cases hxy : x + y ≤ r
    · have : 0 < x ∧ x ≤ r - y := ⟨hx.1, by linarith⟩
      simp only [hxy, ↓reduceIte, this, and_self]
      rw [hK.symm x hx.1.le y hy.1.le]
      ring
    · have : ¬(0 < x ∧ x ≤ r - y) := fun h ↦ hxy (by linarith [h.2])
      simp [hxy, this]
  -- 4. Split loss integral on `(0, ∞)` into `(0, r - x]` and `(r - x, ∞)`
  have h_diag_iter_int : IntegrableOn (fun x ↦ ∫ y in Ioc 0 (r - x), b x * K x y * v x * v y)
      (Ioc 0 r) := by
    refine IntegrableOn.congr_fun (Integrable.integral_prod_left hdiag_tri) ?_ measurableSet_Ioc
    intro x hx
    dsimp only
    have hsub : Ioc 0 (r - x) ⊆ Ioc 0 r := Ioc_subset_Ioc_right (by linarith [hx.1])
    rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    simp only [indicator_apply, mem_ofPred_eq, mem_Ioc]
    by_cases hxy : x + y ≤ r
    · have : 0 < y ∧ y ≤ r - x := ⟨hy.1, by linarith⟩
      simp [hxy, this]
    · have : ¬(0 < y ∧ y ≤ r - x) := fun h ↦ hxy (by linarith [h.2])
      simp [hxy, this]
  have h_loss_outer_int : IntegrableOn (fun x ↦ b x * lossOp K (fun x _ ↦ v x) x 0) (Ioc 0 r) := by
    refine IntegrableOn.congr_fun (Integrable.integral_prod_left hloss_int) ?_ measurableSet_Ioc
    intro x _
    dsimp only
    rw [lossOp_def, ← integral_const_mul]
    congr 1 with y
    ring
  have h_tail_int : IntegrableOn
      (fun x ↦ b x * v x * ∫ y in Ioi (r - x), K x y * v y) (Ioc 0 r) := by
    refine (h_loss_outer_int.sub h_diag_iter_int).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      Integrable.prod_right_ae (μ := volume.restrict (Ioc 0 r)) hloss_int] with x hx hint_y
    simp only [Pi.sub_apply]
    rw [lossOp_def]
    simp_rw [← integral_const_mul]
    have hunion : Ioi (0 : ℝ) = Ioc 0 (r - x) ∪ Ioi (r - x) :=
      (Ioc_union_Ioi_eq_Ioi (sub_nonneg.mpr hx.2)).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) (r - x)) (Ioi (r - x)) := Ioc_disjoint_Ioi le_rfl
    have heq1 : (∫ y in Ioi (0 : ℝ), b x * (K x y * v x * v y)) =
        ∫ y in Ioi (0 : ℝ), b x * K x y * v x * v y := by
      congr 1 with y
      ring
    rw [heq1, hunion, setIntegral_union hdisj measurableSet_Ioi
      (IntegrableOn.mono_set hint_y Ioc_subset_Ioi_self)
      (IntegrableOn.mono_set hint_y (Ioi_subset_Ioi (sub_nonneg.mpr hx.2))),
      add_sub_cancel_left]
    congr 1 with y
    ring
  have h_loss_eq : (∫ x in Ioc 0 r, b x * lossOp K (fun x _ ↦ v x) x 0) =
      (∫ x in Ioc 0 r, ∫ y in Ioc 0 (r - x), b x * K x y * v x * v y) +
      ∫ x in Ioc 0 r, b x * v x * ∫ y in Ioi (r - x), K x y * v y := by
    rw [← integral_add h_diag_iter_int h_tail_int]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      Integrable.prod_right_ae (μ := volume.restrict (Ioc 0 r)) hloss_int]
      with x hx hint_y
    rw [lossOp_def]
    simp_rw [← integral_const_mul]
    have hunion : Ioi (0 : ℝ) = Ioc 0 (r - x) ∪ Ioi (r - x) :=
      (Ioc_union_Ioi_eq_Ioi (sub_nonneg.mpr hx.2)).symm
    have hdisj : Disjoint (Ioc (0 : ℝ) (r - x)) (Ioi (r - x)) := Ioc_disjoint_Ioi le_rfl
    have heq1 : (∫ y in Ioi (0 : ℝ), b x * (K x y * v x * v y)) =
        ∫ y in Ioi (0 : ℝ), b x * K x y * v x * v y := by
      congr 1 with y
      ring
    rw [heq1, hunion, setIntegral_union hdisj measurableSet_Ioi
      (IntegrableOn.mono_set hint_y Ioc_subset_Ioi_self)
      (IntegrableOn.mono_set hint_y (Ioi_subset_Ioi (sub_nonneg.mpr hx.2)))]
    congr 2
    congr 1 with y
    ring
  -- 5. Combine gain and loss integrals
  have h_gain_iter_int : IntegrableOn (fun x ↦ ∫ y in Ioc 0 (r - x), b (x + y) * K x y * v x * v y)
      (Ioc 0 r) := by
    refine IntegrableOn.congr_fun (Integrable.integral_prod_left hgain_tri) ?_ measurableSet_Ioc
    intro x hx
    dsimp only
    have hsub : Ioc 0 (r - x) ⊆ Ioc 0 r := Ioc_subset_Ioc_right (by linarith [hx.1])
    rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    simp only [indicator_apply, mem_ofPred_eq, mem_Ioc]
    by_cases hxy : x + y ≤ r
    · have : 0 < y ∧ y ≤ r - x := ⟨hy.1, by linarith⟩
      simp [hxy, this]
    · have : ¬(0 < y ∧ y ≤ r - x) := fun h ↦ hxy (by linarith [h.2])
      simp [hxy, this]
  have hswap_tri : Integrable
      (S.indicator (fun q : ℝ × ℝ ↦ b q.2 * K q.1 q.2 * v q.1 * v q.2))
      ((volume.restrict (Ioc 0 r)).prod (volume.restrict (Ioc 0 r))) := by
    have hs := hdiag_tri.swap
    refine hs.congr ?_
    rw [Measure.prod_restrict]
    refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun ⟨a, c⟩ hac ↦ ?_
    simp only [Function.comp_apply, Prod.swap_prod_mk, S, indicator_apply, mem_ofPred_eq,
      add_comm a c]
    split_ifs
    · rw [hK.symm a hac.1.1.le c hac.2.1.le]
      ring
    · rfl
  have h_symm_iter_int : IntegrableOn (fun x ↦ ∫ y in Ioc 0 (r - x), b y * K x y * v x * v y)
      (Ioc 0 r) := by
    refine IntegrableOn.congr_fun (Integrable.integral_prod_left hswap_tri) ?_ measurableSet_Ioc
    intro x hx
    dsimp only
    have hsub : Ioc 0 (r - x) ⊆ Ioc 0 r := Ioc_subset_Ioc_right (by linarith [hx.1])
    rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy ↦ ?_
    simp only [S, indicator_apply, mem_ofPred_eq, mem_Ioc]
    by_cases hxy : x + y ≤ r
    · have : 0 < y ∧ y ≤ r - x := ⟨hy.1, by linarith⟩
      simp [hxy, this]
    · have : ¬(0 < y ∧ y ≤ r - x) := fun h ↦ hxy (by linarith [h.2])
      simp [hxy, this]
  rw [intervalIntegral.integral_of_le hr]
  have hcoag_split : (∫ x in Ioc 0 r, b x * coagOp K (fun x _ ↦ v x) x 0) =
      (∫ x in Ioc 0 r, b x * gainOp K (fun x _ ↦ v x) x 0) -
      ∫ x in Ioc 0 r, b x * lossOp K (fun x _ ↦ v x) x 0 := by
    have hgain_int_x : IntegrableOn (fun x ↦ b x * gainOp K (fun x _ ↦ v x) x 0) (Ioc 0 r) := by
      refine IntegrableOn.congr_fun
        ((Integrable.integral_prod_left hgain_int).const_mul (1 / 2 : ℝ)) ?_ measurableSet_Ioc
      intro x hx
      dsimp only
      rw [gainOp_def, ← mul_assoc, mul_comm (b x) (1 / 2 : ℝ), mul_assoc]
      congr 1
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo,
        ← integral_const_mul, integral_Ioc_eq_integral_Ioo]
      have hsub : Ioo 0 x ⊆ Ioo 0 r := Ioo_subset_Ioo_right hx.2
      rw [← inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy ↦ ?_
      simp only [T, indicator_apply, mem_ofPred_eq, mem_Ioo]
      by_cases hyx : y < x
      · have : 0 < y ∧ y < x := ⟨hy.1, hyx⟩
        simp [hyx, this]
      · simp [hyx]
    rw [← integral_sub hgain_int_x h_loss_outer_int]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
    rw [coagOp_def]
    ring
  have h_comb : (∫ x in Ioc 0 r, ∫ y in Ioc 0 (r - x), b (x + y) * K x y * v x * v y) -
      (∫ x in Ioc 0 r, ∫ y in Ioc 0 (r - x), b x * K x y * v x * v y) -
      (∫ x in Ioc 0 r, ∫ y in Ioc 0 (r - x), b y * K x y * v x * v y) =
      ∫ x in Ioc 0 r, ∫ y in Ioc 0 (r - x), (b (x + y) - b x - b y) * K x y * v x * v y := by
    have h_sub12 : IntegrableOn
        (fun x ↦ (∫ y in Ioc 0 (r - x), b (x + y) * K x y * v x * v y) -
          ∫ y in Ioc 0 (r - x), b x * K x y * v x * v y) (Ioc 0 r) :=
      h_gain_iter_int.sub h_diag_iter_int
    refine ((congrArg (· - ∫ x in Ioc 0 r, ∫ y in Ioc 0 (r - x), b y * K x y * v x * v y)
      (integral_sub h_gain_iter_int h_diag_iter_int).symm).trans
      (integral_sub h_sub12 h_symm_iter_int).symm).trans
      (setIntegral_congr_ae measurableSet_Ioc ?_)
    rw [← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      Integrable.prod_right_ae (μ := volume.restrict (Ioc 0 r)) hgain_tri,
      Integrable.prod_right_ae (μ := volume.restrict (Ioc 0 r)) hdiag_tri,
      Integrable.prod_right_ae (μ := volume.restrict (Ioc 0 r)) hswap_tri]
      with x hx h1x h2x h3x
    have hsub : Ioc 0 (r - x) ⊆ Ioc 0 r := Ioc_subset_Ioc_right (by linarith [hx.1])
    have hi1 : IntegrableOn (fun y ↦ b (x + y) * K x y * v x * v y) (Ioc 0 (r - x)) := by
      refine (IntegrableOn.mono_set h1x hsub).congr_fun ?_ measurableSet_Ioc
      intro y hy
      simp [(show x + y ≤ r by linarith [hy.2])]
    have hi2 : IntegrableOn (fun y ↦ b x * K x y * v x * v y) (Ioc 0 (r - x)) := by
      refine (IntegrableOn.mono_set h2x hsub).congr_fun ?_ measurableSet_Ioc
      intro y hy
      simp [(show x + y ≤ r by linarith [hy.2])]
    have hi3 : IntegrableOn (fun y ↦ b y * K x y * v x * v y) (Ioc 0 (r - x)) := by
      refine (IntegrableOn.mono_set h3x hsub).congr_fun ?_ measurableSet_Ioc
      intro y hy
      simp [S, (show x + y ≤ r by linarith [hy.2])]
    refine ((congrArg (· - ∫ y in Ioc 0 (r - x), b y * K x y * v x * v y)
      (integral_sub hi1 hi2).symm).trans (integral_sub (hi1.sub hi2) hi3).symm).trans ?_
    congr 1 with y
    simp only [Pi.sub_apply]
    ring
  rw [hcoag_split, h_gain_eq, h_loss_eq]
  have h_double : (∫ x in Ioc 0 r, ∫ y in Ioc 0 (r - x), b x * K x y * v x * v y) =
      (1 / 2 : ℝ) * (∫ x in Ioc 0 r, ∫ y in Ioc 0 (r - x), b x * K x y * v x * v y) +
      (1 / 2 : ℝ) * (∫ x in Ioc 0 r, ∫ y in Ioc 0 (r - x), b y * K x y * v x * v y) := by
    rw [← h_diag_symm]
    ring
  rw [h_double]
  have hrhs_inner : (∫ x in (0 : ℝ)..r, ∫ y in (0 : ℝ)..(r - x),
      (b (x + y) - b x - b y) * K x y * v x * v y) =
      ∫ x in Ioc 0 r, ∫ y in Ioc 0 (r - x), (b (x + y) - b x - b y) * K x y * v x * v y := by
    rw [intervalIntegral.integral_of_le hr]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2)]
  rw [hrhs_inner, ← h_comb, intervalIntegral.integral_of_le hr]
  ring

/-- For a nonnegative initial datum $u_0 \in L^1_1(\mathbb{R}_+)$ that is not almost
everywhere zero on $(0, \infty)$, the initial total mass $M_1(0) = \int_0^\infty x u_0(x)\,dx$
is strictly positive. -/
theorem moment_one_pos_of_ne_ae_zero {u₀ : ℝ → ℝ}
    (hu₀_nonneg : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀)
    (hu₀_ne : ¬ (u₀ =ᵐ[volume.restrict (Ioi (0 : ℝ))] 0)) :
    0 < moment (fun x _ ↦ u₀ x) 1 0 := by
  have hint1 : IntegrableOn (fun x ↦ x * u₀ x) (Ioi (0 : ℝ)) := by
    refine hu₀_inL1.2.mono' (aestronglyMeasurable_id.mul hu₀_inL1.1) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu₀_nonneg] with x hx hx0
    rw [Real.norm_of_nonneg (mul_nonneg (mem_Ioi.mp hx).le hx0), abs_of_nonneg hx0]
    nlinarith [mem_Ioi.mp hx]
  have hnn1 : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x ↦ x * u₀ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hu₀_nonneg] with x hx hx0
    exact mul_nonneg (mem_Ioi.mp hx).le hx0
  rw [moment_one_order, genMoment_def]
  change 0 < ∫ x in Ioi (0 : ℝ), x * u₀ x
  rw [integral_pos_iff_support_of_nonneg_ae hnn1 hint1]
  refine pos_iff_ne_zero.mpr fun hzero ↦ hu₀_ne ?_
  have hae0 : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), x * u₀ x = 0 := by
    rw [ae_iff]
    simpa [Function.support] using hzero
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hae0] with x hx hmul
  exact (mul_eq_zero.mp hmul).resolve_left (mem_Ioi.mp hx).ne'

/-- For a continuous nonnegative initial datum $u_0 \in C^0(\overline{\mathbb{R}}_+) \cap
L^1_1(\mathbb{R}_+)$ not identically zero on $\overline{\mathbb{R}}_+$, $M_1(0) > 0$. -/
theorem moment_one_pos_of_continuousOn {u₀ : ℝ → ℝ}
    (hu₀_cont : ContinuousOn u₀ (Ici (0 : ℝ)))
    (hu₀_nonneg : ∀ x ≥ 0, 0 ≤ u₀ x)
    (hu₀_inL1 : InL1Weighted u₀)
    (hu₀_ne : ∃ x ≥ 0, u₀ x ≠ 0) :
    0 < moment (fun x _ ↦ u₀ x) 1 0 := by
  refine moment_one_pos_of_ne_ae_zero
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ hu₀_nonneg x (mem_Ioi.mp hx).le)
    hu₀_inL1 fun hae ↦ ?_
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hu₀_ne
  have hx₀_pos : 0 < u₀ x₀ := lt_of_le_of_ne (hu₀_nonneg x₀ hx₀) (Ne.symm hx₀_ne)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hu₀_cont x₀ hx₀ (u₀ x₀ / 2) (by linarith)
  let a : ℝ := max 0 (x₀ - δ / 2)
  let b : ℝ := x₀ + δ / 2
  have hab : a < b := by
    dsimp [a, b]
    rw [max_lt_iff]
    exact ⟨by linarith, by linarith⟩
  have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun x hx ↦ lt_of_le_of_lt (le_max_left 0 _) hx.1
  have hmeas_pos : (volume.restrict (Ioi (0 : ℝ))) (Ioo a b) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub, Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  have hsub_null : Ioo a b ⊆ {x | ¬ u₀ x = 0} := by
    intro x hx hux0
    have hx_ici : x ∈ Ici (0 : ℝ) := (hsub hx).le
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : x₀ - δ / 2 < x := (le_max_right 0 _).trans_lt hx.1
      have h2 : x < x₀ + δ / 2 := hx.2
      exact ⟨by linarith, by linarith⟩
    have hdist_u := hδ x hx_ici hdist
    rw [hux0, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hx₀_pos] at hdist_u
    linarith
  exact hmeas_pos (measure_mono_null hsub_null (ae_iff.mp hae))

end OperatorsAndSolutions

end Papers.arxiv_2506_08017

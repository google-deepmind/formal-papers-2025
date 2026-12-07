module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian L. von Blanckenburg, Domenico
   Giulini, Philip K. Schwartz, "The trace-free Einstein tensor is not variational for the
   metric as field variable", arXiv:2509.02490 (v2), https://arxiv.org/abs/2509.02490v2, DOI:
   https://doi.org/10.1088/1361-6382/ae4709. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02490.JetCalculus
public import Papers.arxiv_2509_02490.SecondVariation

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Extended Vainberg--Tonti Lagrangian and Variational Completion Theorem

Formalization of the extended Vainberg--Tonti Lagrangian, the variational completion theorem
(Hohmann--Pfeifer--Voicu 2021, Theorem 1), and its non-variationality contrapositive from
von Blanckenburg, Giulini, and Schwartz (`arXiv:2509.02490v2`).

## Main declarations

* `vainbergTontiLagrangian`, `HasVainbergTontiData`: the extended Vainberg--Tonti Lagrangian
  `⟪y x, ∫_a^1 P[u y](x) du⟫_ℝ` and dominated convergence/differentiation hypotheses.
* `vainbergTonti_firstVariation`: extended Vainberg--Tonti variational completion theorem.
* `not_isLocallyVariationalAlongRay_of_vainbergTonti_zero`,
  `not_isLocallyVariationalOn_of_vainbergTonti_zero`,
  `not_isLocallyVariationalOn_of_vainbergTonti_ne`: variational completion contrapositive
  (`arXiv:2509.02490v2`).

## Source correspondence

* `arXiv:2509.02490v2`, `trace-free_Einstein_not_variational.tex`, lines 271--319:
  extended Vainberg--Tonti Lagrangian, variational completion theorem, and
  `\label{thm:var_compl_contrap}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_02490

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Interval

noncomputable section

section VainbergTontiDefs

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The extended Vainberg--Tonti Lagrangian associated to a local differential operator `P` along
the scaling ray `a` (`a ∈ ℝ ∪ {±∞} \ {1}`): `L_{VT}(y)(x) = ⟪y x, ∫_a^1 P[u y](x) du⟫_ℝ`. -/
def vainbergTontiLagrangian (Ω : Set E) (W : Set V) {m : ℕ}
    (a : ScalingRay) (P : LocalDiffOp E V Ω W m) (y : E → V) (x : E) : ℝ :=
  ⟪y x, a.orientedIntegral (fun u ↦ P.eval (fun z ↦ u • y z) x)⟫_ℝ

theorem vainbergTontiLagrangian_def (Ω : Set E) (W : Set V) {m : ℕ}
    (a : ScalingRay) (P : LocalDiffOp E V Ω W m) (y : E → V) (x : E) :
    vainbergTontiLagrangian Ω W a P y x =
      ⟪y x, a.orientedIntegral (fun u ↦ P.eval (fun z ↦ u • y z) x)⟫_ℝ := by rfl

@[simp] theorem vainbergTontiLagrangian_apply (Ω : Set E) (W : Set V) {m : ℕ}
    (a : ScalingRay) (P : LocalDiffOp E V Ω W m) (y : E → V) (x : E) :
    vainbergTontiLagrangian Ω W a P y x =
      ⟪y x, a.orientedIntegral (fun u ↦ P.eval (fun z ↦ u • y z) x)⟫_ℝ := by rfl

/-- Existence and dominated differentiation conditions for the extended Vainberg--Tonti Lagrangian
associated to `P` along scaling ray `a` at field `y`. -/
def HasVainbergTontiData (Ω : Set E) (W : Set V) {m : ℕ}
    (a : ScalingRay) (P : LocalDiffOp E V Ω W m) (y : E → V) : Prop :=
  IsSmoothFieldOn Ω W y ∧ (∀ u ∈ a.interval, ∀ x ∈ Ω, u • y x ∈ W) ∧
    (∀ x ∈ Ω, Tendsto (fun u : ℝ ↦ u • P.eval (fun z ↦ u • y z) x) a.tendstoFilter (nhds 0)) ∧
    (∀ η : E → V, IsCompactSupportVariation Ω η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ g₁ g₂ : ℝ → ℝ,
      IntegrableOn g₁ a.interval ∧ IntegrableOn g₂ a.interval ∧
      ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ∀ x ∈ tsupport η, ∀ u ∈ a.interval,
        u • (y x + ε • η x) ∈ W ∧ ‖P.eval (fun z ↦ u • (y z + ε • η z)) x‖ ≤ g₁ u ∧
        ‖P.linearize (fun z ↦ u • (y z + ε • η z)) (fun z ↦ u • η z) x‖ ≤ g₂ u)

theorem hasVainbergTontiData_def (Ω : Set E) (W : Set V) {m : ℕ}
    (a : ScalingRay) (P : LocalDiffOp E V Ω W m) (y : E → V) :
    HasVainbergTontiData Ω W a P y ↔
      IsSmoothFieldOn Ω W y ∧ (∀ u ∈ a.interval, ∀ x ∈ Ω, u • y x ∈ W) ∧
      (∀ x ∈ Ω, Tendsto (fun u : ℝ ↦ u • P.eval (fun z ↦ u • y z) x) a.tendstoFilter (nhds 0)) ∧
      (∀ η : E → V, IsCompactSupportVariation Ω η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ g₁ g₂ : ℝ → ℝ,
        IntegrableOn g₁ a.interval ∧ IntegrableOn g₂ a.interval ∧
        ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ∀ x ∈ tsupport η, ∀ u ∈ a.interval,
          u • (y x + ε • η x) ∈ W ∧ ‖P.eval (fun z ↦ u • (y z + ε • η z)) x‖ ≤ g₁ u ∧
          ‖P.linearize (fun z ↦ u • (y z + ε • η z)) (fun z ↦ u • η z) x‖ ≤ g₂ u) := by rfl

theorem HasVainbergTontiData.isSmoothFieldOn {Ω : Set E} {W : Set V} {m : ℕ}
    {a : ScalingRay} {P : LocalDiffOp E V Ω W m} {y : E → V}
    (hVT : HasVainbergTontiData Ω W a P y) : IsSmoothFieldOn Ω W y :=
  ((hasVainbergTontiData_def Ω W a P y).mp hVT).1

theorem HasVainbergTontiData.mk {Ω : Set E} {W : Set V} {m : ℕ}
    {a : ScalingRay} {P : LocalDiffOp E V Ω W m} {y : E → V}
    (hy : IsSmoothFieldOn Ω W y) (hu_mem : ∀ u ∈ a.interval, ∀ x ∈ Ω, u • y x ∈ W)
    (htend : ∀ x ∈ Ω, Tendsto (fun u : ℝ ↦ u • P.eval (fun z ↦ u • y z) x) a.tendstoFilter (nhds 0))
    (hdom : ∀ η : E → V, IsCompactSupportVariation Ω η → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ g₁ g₂ : ℝ → ℝ,
      IntegrableOn g₁ a.interval ∧ IntegrableOn g₂ a.interval ∧
      ∀ ε ∈ Metric.ball (0 : ℝ) ε₀, ∀ x ∈ tsupport η, ∀ u ∈ a.interval,
        u • (y x + ε • η x) ∈ W ∧ ‖P.eval (fun z ↦ u • (y z + ε • η z)) x‖ ≤ g₁ u ∧
        ‖P.linearize (fun z ↦ u • (y z + ε • η z)) (fun z ↦ u • η z) x‖ ≤ g₂ u) :
    HasVainbergTontiData Ω W a P y :=
  (hasVainbergTontiData_def Ω W a P y).mpr ⟨hy, hu_mem, htend, hdom⟩

end VainbergTontiDefs

section VainbergTontiMain

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [IsFiniteMeasureOnCompacts (volume : Measure E)]

omit [MeasureSpace E] [BorelSpace E] [IsFiniteMeasureOnCompacts (volume : Measure E)] in
private lemma exists_compact_cutoff_extension {Ω : Set E} (hΩ : IsOpen Ω)
    {K : Set E} (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω) {y : E → V} (hy : ContDiffOn ℝ ∞ y Ω) :
    ∃ ζ : E → V, IsCompactSupportVariation Ω ζ ∧ ∀ x ∈ K, ζ =ᶠ[𝓝 x] y := by
  classical
  have hball_ex : ∀ p : K, ∃ r : ℝ, 0 < r ∧ Metric.closedBall p.1 (2 * r) ⊆ Ω := fun p ↦ by
    obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds (hK_sub p.2))
    exact ⟨R / 2, half_pos hR, by simpa [two_mul, add_halves] using hsub⟩
  choose r hr_pos hr_sub using hball_ex
  obtain ⟨s, hs_cov⟩ := hK_comp.elim_finite_subcover (fun p : K ↦ Metric.ball p.1 (r p))
    (fun _ ↦ Metric.isOpen_ball)
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hr_pos _)⟩
  let b : K → ContDiffBump (0 : E) := fun _ ↦ ⟨1, 2, zero_lt_one, one_lt_two⟩
  let φ : K → E → ℝ := fun p z ↦ (b p) ((r p)⁻¹ • (z - p.1))
  let χ : E → ℝ := fun z ↦ 1 - ∏ p ∈ s, (1 - φ p z)
  have hχ_cd : ContDiff ℝ ∞ χ := contDiff_const.sub (Finset.induction_on s contDiff_const
    fun a _ ha ih ↦ by simpa [Finset.prod_insert ha] using (contDiff_const.sub
      ((b a).contDiff.comp ((contDiff_id.sub contDiff_const).const_smul (r a)⁻¹))).mul ih)
  let S : Set E := ⋃ p ∈ s, Metric.closedBall p.1 (2 * r p)
  have hS_comp : IsCompact S := s.isCompact_biUnion fun p _ ↦ isCompact_closedBall p.1 (2 * r p)
  have hS_sub : S ⊆ Ω := iUnion₂_subset fun p _ ↦ hr_sub p
  have hχ_supp : Function.support χ ⊆ S := fun z hz ↦ by
    by_contra hzS
    have hprod : ∏ p ∈ s, (1 - φ p z) = 1 := Finset.prod_eq_one fun p hp ↦ by
      have h2 : 2 * r p < dist z p.1 := not_le.mp fun hle ↦
        hzS (mem_iUnion₂.mpr ⟨p, hp, by simpa [Metric.mem_closedBall] using hle⟩)
      refine sub_eq_self.mpr ((b p).zero_of_le_dist ?_)
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos p).le),
        ← div_eq_inv_mul, le_div_iff₀ (hr_pos p)]; linarith [dist_eq_norm z p.1]
    simp [χ, hprod] at hz
  let ζ : E → V := fun z ↦ if z ∈ Ω then χ z • y z else 0
  have hζ_tsupp : tsupport ζ ⊆ S := hS_comp.isClosed.closure_subset_iff.mpr fun z hz ↦ by
    by_cases hzΩ : z ∈ Ω
    · exact hχ_supp fun hχ0 ↦ by simp [ζ, hzΩ, hχ0] at hz
    · simp [ζ, hzΩ] at hz
  refine ⟨ζ, isCompactSupportVariation_iff.mpr ⟨contDiff_iff_contDiffAt.mpr fun z ↦ ?_,
      Metric.isCompact_of_isClosed_isBounded isClosed_closure (hS_comp.isBounded.subset hζ_tsupp),
      hζ_tsupp.trans hS_sub⟩, fun x hx ↦ ?_⟩
  · by_cases hzΩ : z ∈ Ω
    · exact ((hχ_cd.contDiffOn.smul hy).contDiffAt (hΩ.mem_nhds hzΩ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hΩ.mem_nhds hzΩ) fun w hw ↦ by simp [ζ, hw])
    · refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (hS_comp.isClosed.isOpen_compl.mem_nhds
          fun hzS ↦ hzΩ (hS_sub hzS)) fun w hw ↦ ?_)
      by_cases hwΩ : w ∈ Ω <;> simp [ζ, hwΩ, Function.notMem_support.mp fun h ↦ hw (hχ_supp h)]
  · filter_upwards [(hΩ.inter (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)).mem_nhds
      ⟨hK_sub hx, hs_cov hx⟩] with z hz
    obtain ⟨p, hp, hzp⟩ := mem_iUnion₂.mp hz.2
    have hmem : (r p)⁻¹ • (z - p.1) ∈ Metric.closedBall (0 : E) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (hr_pos p).le), ← div_eq_inv_mul,
        div_le_one (hr_pos p), ← dist_eq_norm]; exact (Metric.mem_ball.mp hzp).le
    have hp0 : (1 - φ p z : ℝ) = 0 := by simp [φ, (b p).one_of_mem_closedBall hmem]
    have hprod0 : ∏ q ∈ s, (1 - φ q z) = 0 := Finset.prod_eq_zero (Finset.mem_coe.mp hp) hp0
    simp [ζ, hz.1, χ, hprod0]

private lemma scalingRay_ftc_inner (a : ScalingRay) {f : ℝ → V} {f' : ℝ → V} {v : V} {g : ℝ → ℝ}
    (hg_int : IntegrableOn g a.interval) (hderiv : ∀ u ∈ a.interval, HasDerivAt f (f' u) u)
    (hbound : ∀ u ∈ a.interval, ‖f' u‖ ≤ g u) (htend : Tendsto f a.tendstoFilter (𝓝 0)) :
    a.sign * ∫ u in a.interval, ⟪f' u, v⟫_ℝ = ⟪f 1, v⟫_ℝ := by
  have hint_inner : IntegrableOn (fun u ↦ ⟪f' u, v⟫_ℝ) a.interval := by
    have hae : AEStronglyMeasurable (fun u ↦ ⟪f' u, v⟫_ℝ) (volume.restrict a.interval) := by
      classical
      let s : Set ℝ := match a with
        | .below a _ => Ioo a 1
        | .above a _ => Ioo 1 a
        | .negInf => Iio 1
        | .posInf => Ioi 1
      have hs_open : IsOpen s := by cases a <;> simp [s, isOpen_Ioo, isOpen_Iio, isOpen_Ioi]
      have hs_sub : s ⊆ a.interval := by
        cases a <;> simp [s, Ioo_subset_Ioc_self, Ioo_subset_Ico_self]
      have hres : volume.restrict a.interval = volume.restrict s := by
        cases a with
        | below a ha =>
          simp only [s, ScalingRay.interval_below]
          exact Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
        | above a ha =>
          simp only [s, ScalingRay.interval_above]
          exact Measure.restrict_congr_set Ioo_ae_eq_Ico.symm
        | negInf =>
          simp only [s, ScalingRay.interval_negInf]
          exact Measure.restrict_congr_set Iio_ae_eq_Iic.symm
        | posInf =>
          simp only [s, ScalingRay.interval_posInf]
          exact Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
      rw [hres]
      have hcont : ContinuousOn (fun u ↦ ⟪f u, v⟫_ℝ) s := fun u hu ↦
        ((hderiv u (hs_sub hu)).inner ℝ (hasDerivAt_const u v)).continuousAt.continuousWithinAt
      let δ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
      have hδ0 : Tendsto δ atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      let gn : ℕ → ℝ → ℝ := fun n u ↦
        if u + δ n ∈ s then (δ n)⁻¹ * (⟪f (u + δ n), v⟫_ℝ - ⟪f u, v⟫_ℝ) else 0
      refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ) (f := gn) (fun n ↦ ?_)
        (ae_restrict_of_forall_mem hs_open.measurableSet fun u hu ↦ ?_)
      · let tset : Set ℝ := (fun u : ℝ ↦ u + δ n) ⁻¹' s
        have htset_open : IsOpen tset := hs_open.preimage (continuous_id.add continuous_const)
        rw [show gn n = tset.piecewise
          (fun u ↦ (δ n)⁻¹ * (⟪f (u + δ n), v⟫_ℝ - ⟪f u, v⟫_ℝ)) 0 from funext fun u ↦ rfl]
        refine AEStronglyMeasurable.piecewise htset_open.measurableSet.nullMeasurableSet
          ?_ aestronglyMeasurable_const
        rw [Measure.restrict_restrict htset_open.measurableSet]
        exact (continuousOn_const.mul ((hcont.comp
          (continuous_id.add continuous_const).continuousOn
          fun u (hu : u ∈ tset ∩ s) ↦ hu.1).sub
          (hcont.mono inter_subset_right))).aestronglyMeasurable
          (htset_open.inter hs_open).measurableSet
      · have h_eq : (fun n : ℕ ↦ gn n u) =ᶠ[atTop]
            fun n : ℕ ↦ (δ n)⁻¹ * (⟪f (u + δ n), v⟫_ℝ - ⟪f u, v⟫_ℝ) := by
          filter_upwards [(by simpa using tendsto_const_nhds.add hδ0 :
            Tendsto (fun n ↦ u + δ n) atTop (𝓝 u)).eventually (hs_open.mem_nhds hu)]
            with n (hn : u + δ n ∈ s); simp only [gn, hn, ↓reduceIte]
        simpa only [Function.comp_def, slope, smul_eq_mul, inner_zero_right, zero_add] using
          ((((hderiv u (hs_sub hu)).inner ℝ (hasDerivAt_const u v)).tendsto_slope_zero).comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ0
              (Filter.Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)))).congr' h_eq.symm
    refine (hg_int.mul_const ‖v‖).mono' hae ?_
    filter_upwards [ae_restrict_mem a.measurableSet_interval] with u hu
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hbound u hu) (norm_nonneg v))
  have htend_inner : Tendsto (fun u ↦ ⟪f u, v⟫_ℝ) a.tendstoFilter (𝓝 0) := by
    simpa using htend.inner tendsto_const_nhds
  cases a with
  | below a ha =>
    simp only [ScalingRay.sign_below, ScalingRay.interval_below, one_mul]
    simp only [ScalingRay.interval_below] at hderiv hint_inner
    simp only [ScalingRay.tendstoFilter_below] at htend_inner
    rw [← intervalIntegral.integral_of_le ha.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ha
        (fun u hu ↦ by
          simpa using (hderiv u (Ioo_subset_Ioc_self hu)).inner ℝ (hasDerivAt_const u v))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr hint_inner)
        htend_inner (((hderiv 1 (right_mem_Ioc.mpr ha)).inner ℝ
          (hasDerivAt_const (1 : ℝ) v)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds), sub_zero]
  | above a ha =>
    simp only [ScalingRay.sign_above, ScalingRay.interval_above, neg_one_mul]
    simp only [ScalingRay.interval_above] at hderiv hint_inner
    simp only [ScalingRay.tendstoFilter_above] at htend_inner
    have hae_eq : Ico (1 : ℝ) a =ᵐ[volume] Ioc (1 : ℝ) a := Ioo_ae_eq_Ico.symm.trans Ioo_ae_eq_Ioc
    rw [setIntegral_congr_set hae_eq, ← intervalIntegral.integral_of_le ha.le,
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ha
        (fun u hu ↦ by
          simpa using (hderiv u (Ioo_subset_Ico_self hu)).inner ℝ (hasDerivAt_const u v))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le).mpr
          (hint_inner.congr_set_ae hae_eq.symm))
        (((hderiv 1 (left_mem_Ico.mpr ha)).inner ℝ
          (hasDerivAt_const (1 : ℝ) v)).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds)
        htend_inner, zero_sub, neg_neg]
  | negInf =>
    simp only [ScalingRay.sign_negInf, ScalingRay.interval_negInf, one_mul]
    simp only [ScalingRay.interval_negInf] at hderiv hint_inner
    simp only [ScalingRay.tendstoFilter_negInf] at htend_inner
    rw [integral_Iic_of_hasDerivAt_of_tendsto'
      (fun u hu ↦ by simpa using (hderiv u hu).inner ℝ (hasDerivAt_const u v))
      hint_inner htend_inner, sub_zero]
  | posInf =>
    simp only [ScalingRay.sign_posInf, ScalingRay.interval_posInf, neg_one_mul]
    simp only [ScalingRay.interval_posInf] at hderiv hint_inner
    simp only [ScalingRay.tendstoFilter_posInf] at htend_inner
    rw [setIntegral_congr_set Ioi_ae_eq_Ici.symm, integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun u hu ↦ by simpa using (hderiv u hu).inner ℝ (hasDerivAt_const u v))
      (hint_inner.mono_set Ioi_subset_Ici_self) htend_inner, zero_sub, neg_neg]

private lemma integrable_uncurry_prod_of_bound {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [MeasurableSpace α] [MeasurableSpace β] [BorelSpace α] [BorelSpace β]
    [SecondCountableTopology β] {μ : Measure α} {ν : Measure β}
    [SFinite μ] [SFinite ν] {s : Set α} {t : Set β} (hs : MeasurableSet s) (ht : MeasurableSet t)
    {f : α → β → ℝ} {g₁ : α → ℝ} {g₂ : β → ℝ} (hcont : ContinuousOn f.uncurry (s ×ˢ t))
    (hg₁ : IntegrableOn g₁ s μ) (hg₂ : IntegrableOn g₂ t ν)
    (hbound : ∀ a ∈ s, ∀ b ∈ t, ‖f a b‖ ≤ g₁ a * g₂ b) :
    Integrable f.uncurry ((μ.restrict s).prod (ν.restrict t)) := by
  have hmul := hg₁.mul_prod hg₂; rw [Measure.prod_restrict] at hmul ⊢
  refine hmul.mono' (hcont.aestronglyMeasurable (hs.prod ht)) ?_
  filter_upwards [ae_restrict_mem (hs.prod ht)] with p hp; exact hbound p.1 hp.1 p.2 hp.2

/-- **Extended Vainberg--Tonti Variational Completion Theorem** (Hohmann--Pfeifer--Voicu 2021,
Theorem 1; `arXiv:2509.02490v2`, lines 300--306): if `P` is locally variational along the scaling
ray `a` of `y` and admits convergent dominated Vainberg--Tonti data at `y`, then the first
variation of the extended Vainberg--Tonti action `∫_Ω L_{VT}[y]` equals `∫_Ω ⟪P[y], η⟫_ℝ`. -/
theorem vainbergTonti_firstVariation [CompleteSpace V]
    {Ω : Set E} (hΩ : IsOpen Ω) {W : Set V} (hW : IsOpen W)
    {m : ℕ} (a : ScalingRay) (P : LocalDiffOp E V Ω W m) {y : E → V}
    (hP : IsLocallyVariationalAlongRay Ω W a P y) (hVT : HasVainbergTontiData Ω W a P y)
    {η : E → V} (hη : IsCompactSupportVariation Ω η) :
    HasDerivAt
      (fun ε : ℝ ↦ ∫ x in Ω,
        (vainbergTontiLagrangian Ω W a P (fun z ↦ y z + ε • η z) x -
          vainbergTontiLagrangian Ω W a P y x))
      (∫ x in Ω, ⟪P.eval y x, η x⟫_ℝ) 0 := by
  obtain ⟨hy, hu_yW, h_tendsto, h_dom⟩ := (hasVainbergTontiData_def Ω W a P y).mp hVT
  obtain ⟨ε₀, hε₀, g₁, g₂, hg₁_int, hg₂_int, h_dom_bounds⟩ := h_dom η hη
  let K : Set E := tsupport η
  have hK_comp : IsCompact K := hη.hasCompactSupport; have hK_sub : K ⊆ Ω := hη.tsupport_subset
  let yε : ℝ → E → V := fun ε z ↦ y z + ε • η z
  let Iu : ℝ → E → V := fun ε x ↦ ∫ u in a.interval, P.eval (fun z ↦ u • yε ε z) x
  let Φx : ℝ → E → ℝ := fun ε x ↦
    vainbergTontiLagrangian Ω W a P (yε ε) x - vainbergTontiLagrangian Ω W a P y x
  let DΦx : ℝ → E → ℝ := fun ε x ↦ a.sign * (⟪yε ε x, ∫ u in a.interval,
      P.linearize (fun z ↦ u • yε ε z) (fun z ↦ u • η z) x⟫_ℝ + ⟪η x, Iu ε x⟫_ℝ)
  have hyx_cd {x : E} (hx : x ∈ K) : ContDiffAt ℝ m y x :=
    (hy.contDiffOn.contDiffAt (hΩ.mem_nhds (hK_sub hx))).of_le (by simp)
  have hηx_cd (x : E) : ContDiffAt ℝ m η x := hη.contDiff.contDiffAt.of_le (by simp)
  have hyεx_cd (ε : ℝ) {x : E} (hx : x ∈ K) : ContDiffAt ℝ m (yε ε) x :=
    (hyx_cd hx).add ((hηx_cd x).const_smul ε)
  have hjp_y : ContinuousOn (jetProlong E V m y) K :=
    ((contDiffOn_jetProlong_infty hΩ hy.contDiffOn).mono hK_sub).continuousOn
  have hjp_η : Continuous (jetProlong E V m η) :=
    continuousOn_univ.mp
      (contDiffOn_jetProlong_infty isOpen_univ hη.contDiff.contDiffOn).continuousOn
  have hjp_yε_eval (uf εf : ℝ) (x : E) (hx : x ∈ K) :
      jetProlong E V m (fun z ↦ uf • yε εf z) x =
        uf • (jetProlong E V m y x + εf • jetProlong E V m η x) := by
    change jetProlong E V m (fun z ↦ uf • (y z + εf • η z)) x = _
    rw [jetProlong_const_smul_fun uf (hyεx_cd εf hx),
      jetProlong_add (hyx_cd hx) ((hηx_cd x).const_smul εf),
      jetProlong_const_smul_fun εf (hηx_cd x)]
  have h_u_cont (ε : ℝ) (hε : ε ∈ Metric.ball (0 : ℝ) ε₀) (x : E) (hx : x ∈ K) :
      ContinuousOn (fun u : ℝ ↦ P.eval (fun z ↦ u • yε ε z) x) a.interval := by
    simp_rw [LocalDiffOp.eval_apply]
    exact P.contDiffOn.continuousOn.comp (continuousOn_const.prodMk ((continuousOn_id.smul
      (continuousOn_const (c := jetProlong E V m y x + ε • jetProlong E V m η x))).congr
      fun u _ ↦ hjp_yε_eval u ε x hx))
      fun u hu ↦ ⟨hK_sub hx, by
        simpa only [mem_jetDomain_iff, jetZeroProj_jetProlong] using
          (h_dom_bounds ε hε x hx u hu).1⟩
  have h_u_meas (ε : ℝ) (hε : ε ∈ Metric.ball (0 : ℝ) ε₀) {x : E} (hx : x ∈ K) :
      AEStronglyMeasurable (fun u : ℝ ↦ P.eval (fun z ↦ u • yε ε z) x)
        (volume.restrict a.interval) :=
    (h_u_cont ε hε x hx).aestronglyMeasurable a.measurableSet_interval
  have h_Iu_deriv (x : E) (hx : x ∈ K) (ε : ℝ) (hε : ε ∈ Metric.ball (0 : ℝ) ε₀) :
      IntegrableOn (fun u : ℝ ↦ P.linearize (fun z ↦ u • yε ε z) (fun z ↦ u • η z) x)
        a.interval ∧
      HasDerivAt (fun ε' : ℝ ↦ Iu ε' x)
        (∫ u in a.interval, P.linearize (fun z ↦ u • yε ε z) (fun z ↦ u • η z) x) ε := by
    obtain ⟨r₁, hr₁, hball_sub⟩ :=
      Metric.nhds_basis_ball.mem_iff.mp (Metric.isOpen_ball.mem_nhds hε)
    have hlin_u_cont : ContinuousOn
        (fun u : ℝ ↦ P.linearize (fun z ↦ u • yε ε z) (fun z ↦ u • η z) x) a.interval :=
      P.continuousOn_linearize_uncurry hΩ hW continuousOn_const (fun _ _ ↦ hK_sub hx)
        ((continuousOn_id.smul
          (continuousOn_const (c := jetProlong E V m y x + ε • jetProlong E V m η x))).congr
          fun u _ ↦ hjp_yε_eval u ε x hx)
        ((continuousOn_id.smul (continuousOn_const (c := jetProlong E V m η x))).congr
          fun u _ ↦ jetProlong_const_smul_fun u (hηx_cd x))
        (fun u hu ↦ (h_dom_bounds ε hε x hx u hu).1)
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds ε hr₁)
      (Filter.eventually_of_mem (Metric.ball_mem_nhds ε hr₁) fun ε' hε' ↦
        h_u_meas ε' (hball_sub hε') hx)
      (hg₁_int.mono' (h_u_meas ε hε hx) (ae_restrict_of_forall_mem a.measurableSet_interval
        fun u hu ↦ (h_dom_bounds ε hε x hx u hu).2.1))
      (hlin_u_cont.aestronglyMeasurable a.measurableSet_interval)
      (ae_restrict_of_forall_mem a.measurableSet_interval fun u hu ε' hε' ↦
        (h_dom_bounds ε' (hball_sub hε') x hx u hu).2.2) hg₂_int
      (ae_restrict_of_forall_mem a.measurableSet_interval fun u hu ε' hε' ↦ by
        have heq_z (ε'' : ℝ) : (fun z ↦ u • yε ε'' z) = fun z ↦ (u • y z) + ε'' • (u • η z) :=
          funext fun z ↦ by dsimp [yε]; rw [smul_add, smul_comm u ε'']
        have hb := (h_dom_bounds ε' (hball_sub hε') x hx u hu).1
        rw [smul_add, smul_comm u ε'] at hb
        have hd := P.hasDerivAt_eval_add_smul hΩ hW (hK_sub hx)
          ((hyx_cd hx).const_smul u) ((hηx_cd x).const_smul u) hb
        rw [← heq_z ε'] at hd
        exact hd.congr_of_eventuallyEq (Eventually.of_forall fun ε'' ↦
          congrArg (P.eval · x) (heq_z ε'')))
  have h_Φx_deriv (x : E) (hx : x ∈ K) (ε : ℝ) (hε : ε ∈ Metric.ball (0 : ℝ) ε₀) :
      HasDerivAt (fun ε' : ℝ ↦ Φx ε' x) (DΦx ε x) ε := by
    have hd_yε : HasDerivAt (fun ε' : ℝ ↦ yε ε' x) (η x) ε := by
      simpa [yε, one_smul] using ((hasDerivAt_id ε).smul_const (η x)).const_add (y x)
    refine (((hd_yε.inner ℝ (h_Iu_deriv x hx ε hε).2).const_mul a.sign).sub_const
      (vainbergTontiLagrangian Ω W a P y x)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ε' ↦ by
        simp only [Φx, vainbergTontiLagrangian_apply, ScalingRay.orientedIntegral_def,
          real_inner_smul_right, Iu])
  have hy0 : yε 0 = y := by ext z; simp [yε]
  have hΦx_cont (ε : ℝ) (hε : ε ∈ Metric.ball (0 : ℝ) ε₀) : ContinuousOn (Φx ε) K := by
    have hVT_cont (ε' : ℝ) (hε' : ε' ∈ Metric.ball (0 : ℝ) ε₀) :
        ContinuousOn (vainbergTontiLagrangian Ω W a P (yε ε')) K := by
      have hIu_c := continuousOn_of_dominated (fun _ hx ↦ h_u_meas ε' hε' hx)
        (fun x hx ↦ ae_restrict_of_forall_mem a.measurableSet_interval fun u hu ↦
          (h_dom_bounds ε' hε' x hx u hu).2.1) hg₁_int
        (ae_restrict_of_forall_mem a.measurableSet_interval fun u hu ↦ by
          simp_rw [LocalDiffOp.eval_apply]
          exact P.contDiffOn.continuousOn.comp
            (continuousOn_id.prodMk (((continuousOn_const (c := u)).smul (hjp_y.add
              ((continuousOn_const (c := ε')).smul hjp_η.continuousOn))).congr fun x hx ↦
                hjp_yε_eval u ε' x hx))
            fun x hx ↦ ⟨hK_sub hx, by
              simpa only [mem_jetDomain_iff, jetZeroProj_jetProlong] using
                (h_dom_bounds ε' hε' x hx u hu).1⟩)
      refine ((continuousOn_const (c := a.sign)).mul (((hy.contDiffOn.continuousOn.mono hK_sub).add
        (hη.contDiff.continuous.continuousOn.const_smul ε')).inner (𝕜 := ℝ) hIu_c)).congr
        fun x _ ↦ by
          simp [vainbergTontiLagrangian_apply, ScalingRay.orientedIntegral_def,
            real_inner_smul_right, yε]
    exact (hVT_cont ε hε).sub
      ((hVT_cont 0 (Metric.mem_ball_self hε₀)).congr fun x _ ↦ by simp [hy0])
  obtain ⟨My, hMy⟩ := hK_comp.exists_bound_of_continuousOn (hy.contDiffOn.continuousOn.mono hK_sub)
  obtain ⟨Mη, hMη⟩ := hK_comp.exists_bound_of_continuousOn hη.contDiff.continuous.continuousOn
  let M : ℝ := max (max My Mη) 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hMy' : ∀ x ∈ K, ‖y x‖ ≤ M := fun x hx ↦
    (hMy x hx).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hMη' : ∀ x ∈ K, ‖η x‖ ≤ M := fun x hx ↦
    (hMη x hx).trans ((le_max_right _ _).trans (le_max_left _ _))
  let C : ℝ := |a.sign| *
    ((1 + ε₀) * M * (∫ u in a.interval, g₂ u) + M * (∫ u in a.interval, g₁ u))
  have hDΦ0_meas : AEStronglyMeasurable (DΦx 0) (volume.restrict K) := by
    obtain ⟨N, hN⟩ := exists_nat_gt ε₀⁻¹
    let δ : ℕ → ℝ := fun n ↦ (((n + N : ℕ) : ℝ) + 1)⁻¹
    have hN_ball (n : ℕ) : δ n ∈ Metric.ball (0 : ℝ) ε₀ := by
      have hpos : (0 : ℝ) < ((n + N : ℕ) : ℝ) + 1 := by positivity
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_lt_comm₀ hpos hε₀]
      linarith [(Nat.cast_le.mpr (Nat.le_add_left N n) : (N : ℝ) ≤ ((n + N : ℕ) : ℝ))]
    refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter ℕ)
      (f := fun n x ↦ (δ n)⁻¹ * (Φx (δ n) x - Φx 0 x))
      (fun n ↦ ((continuousOn_const (c := (δ n)⁻¹)).mul ((hΦx_cont (δ n) (hN_ball n)).sub
        (hΦx_cont 0 (Metric.mem_ball_self hε₀)))).aestronglyMeasurable hK_comp.measurableSet)
      (ae_restrict_of_forall_mem hK_comp.measurableSet fun x hx ↦ by
        simpa only [Function.comp_def, slope, smul_eq_mul, zero_add] using
          ((h_Φx_deriv x hx 0 (Metric.mem_ball_self hε₀)).tendsto_slope_zero).comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within δ
              (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.comp
                (tendsto_add_atTop_nat N)).atTop_add tendsto_const_nhds))
              (Filter.Eventually.of_forall fun n ↦
                inv_ne_zero (by positivity : (((n + N : ℕ) : ℝ) + 1) ≠ 0))))
  have h_outer := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict K)
    (bound := fun _ ↦ C) (Metric.ball_mem_nhds (0 : ℝ) hε₀)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hε₀) fun ε hε ↦
      (hΦx_cont ε hε).aestronglyMeasurable hK_comp.measurableSet)
    ((hΦx_cont 0 (Metric.mem_ball_self hε₀)).integrableOn_compact hK_comp) hDΦ0_meas
    (ae_restrict_of_forall_mem hK_comp.measurableSet fun x hx ε hε ↦ by
      have hε_abs : |ε| < ε₀ := by simpa [Real.dist_eq] using hε
      have hyε_norm : ‖yε ε x‖ ≤ (1 + ε₀) * M := by
        calc ‖y x + ε • η x‖ ≤ ‖y x‖ + |ε| * ‖η x‖ := by
              simpa [norm_smul, Real.norm_eq_abs] using norm_add_le (y x) (ε • η x)
          _ ≤ M + ε₀ * M := add_le_add (hMy' x hx)
              (mul_le_mul hε_abs.le (hMη' x hx) (norm_nonneg _) hε₀.le)
          _ = (1 + ε₀) * M := by ring
      have hI1 := norm_integral_le_of_norm_le hg₁_int (ae_restrict_of_forall_mem
        a.measurableSet_interval fun u hu ↦ (h_dom_bounds ε hε x hx u hu).2.1)
      have hI2 := norm_integral_le_of_norm_le hg₂_int (ae_restrict_of_forall_mem
        a.measurableSet_interval fun u hu ↦ (h_dom_bounds ε hε x hx u hu).2.2)
      have := (norm_nonneg _).trans hI1; have := (norm_nonneg _).trans hI2
      simp only [DΦx, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _); rw [← Real.norm_eq_abs]
      exact (norm_add_le _ _).trans ((add_le_add (norm_inner_le_norm _ _)
        (norm_inner_le_norm _ _)).trans (add_le_add
          (mul_le_mul hyε_norm hI2 (norm_nonneg _) (mul_nonneg (by positivity) hM_nonneg))
          (mul_le_mul (hMη' x hx) hI1 (norm_nonneg _) hM_nonneg))))
    (integrableOn_const hK_comp.measure_ne_top)
    (ae_restrict_of_forall_mem hK_comp.measurableSet fun x hx ε hε ↦ h_Φx_deriv x hx ε hε)
  obtain ⟨ζ, hζ_var, hζ_eq⟩ := exists_compact_cutoff_extension hΩ hK_comp hK_sub hy.contDiffOn
  obtain ⟨ε₁, hε₁, _, g₂', _, hg₂'_int, h_dom_ζ⟩ := h_dom ζ hζ_var
  have hb0 {x : E} (hx : x ∈ K) {u : ℝ} (hu : u ∈ a.interval) :
      ‖P.eval (fun z ↦ u • y z) x‖ ≤ g₁ u ∧
      ‖P.linearize (fun z ↦ u • y z) (fun z ↦ u • η z) x‖ ≤ g₂ u := by
    have h := (h_dom_bounds 0 (Metric.mem_ball_self hε₀) x hx u hu).2
    simpa only [zero_smul, add_zero] using h
  have h_lin_bound : ∀ x ∈ K, ∀ u ∈ a.interval,
      ‖u • P.linearize (fun z ↦ u • y z) y x‖ ≤ (g₂' ⊔ 0) u := fun x hx u hu ↦ by
    rw [← P.linearize_smul_right (fun z ↦ u • y z) u (hyx_cd hx)]
    have hcongr := P.linearize_congr_of_eventuallyEq (y₁ := fun z ↦ u • y z)
      Filter.EventuallyEq.rfl ((hζ_eq x hx).symm.const_smul u)
    change P.linearize (fun z ↦ u • y z) (fun z ↦ u • y z) x =
      P.linearize (fun z ↦ u • y z) (fun z ↦ u • ζ z) x at hcongr
    rw [hcongr]
    by_cases hxζ : x ∈ tsupport ζ
    · have hb := (h_dom_ζ 0 (Metric.mem_ball_self hε₁) x hxζ u hu).2.2
      simp only [zero_smul, add_zero] at hb; exact hb.trans le_sup_left
    · rw [P.linearize_eq_zero_of_notMem_tsupport (fun z ↦ u • y z) fun h ↦
        hxζ (tsupport_smul_subset_right (fun _ : E ↦ u) ζ h), norm_zero]; exact le_sup_right
  have hjp_prod1 : ContinuousOn
      (fun p : E × ℝ ↦ jetProlong E V m (fun z ↦ p.2 • y z) p.1) (K ×ˢ a.interval) :=
    (continuousOn_snd.smul (hjp_y.comp continuousOn_fst mapsTo_fst_prod)).congr fun p hp ↦
      jetProlong_const_smul_fun p.2 (hyx_cd hp.1)
  have hev_cont_prod : ContinuousOn (fun p : E × ℝ ↦ P.eval (fun z ↦ p.2 • y z) p.1)
      (K ×ˢ a.interval) := by
    simp_rw [LocalDiffOp.eval_apply]
    exact P.contDiffOn.continuousOn.comp (continuousOn_fst.prodMk hjp_prod1) fun p hp ↦
      ⟨hK_sub hp.1, by
        simpa only [mem_jetDomain_iff, jetZeroProj_jetProlong] using
          hu_yW p.2 hp.2 p.1 (hK_sub hp.1)⟩
  have hM_int : IntegrableOn (fun _ : E ↦ M) K := integrableOn_const hK_comp.measure_ne_top
  have hlin_prod_c : ContinuousOn
      (fun p : E × ℝ ↦ P.linearize (fun z ↦ p.2 • y z) (fun z ↦ p.2 • η z) p.1)
      (K ×ˢ a.interval) :=
    P.continuousOn_linearize_uncurry hΩ hW continuousOn_fst (fun _ hp ↦ hK_sub hp.1) hjp_prod1
      ((continuousOn_snd.smul (hjp_η.comp_continuousOn continuousOn_fst)).congr fun p _ ↦
        jetProlong_const_smul_fun p.2 (hηx_cd p.1)) (fun p hp ↦ hu_yW p.2 hp.2 p.1 (hK_sub hp.1))
  have h_joint_lin := integrable_uncurry_prod_of_bound (μ := volume) (ν := volume)
    hK_comp.measurableSet a.measurableSet_interval
    (f := fun (x : E) (u : ℝ) ↦ ⟪y x, P.linearize (fun z ↦ u • y z) (fun z ↦ u • η z) x⟫_ℝ)
    (((hy.contDiffOn.continuousOn.mono hK_sub).comp continuousOn_fst mapsTo_fst_prod).inner
      hlin_prod_c)
    hM_int hg₂_int fun x hx u hu ↦
      (norm_inner_le_norm _ _).trans
        (mul_le_mul (hMy' x hx) (hb0 hx hu).2 (norm_nonneg _) hM_nonneg)
  have h_joint_ev := integrable_uncurry_prod_of_bound (μ := volume) (ν := volume)
    hK_comp.measurableSet a.measurableSet_interval
    (f := fun (x : E) (u : ℝ) ↦ ⟪η x, P.eval (fun z ↦ u • y z) x⟫_ℝ)
    (((hη.contDiff.continuous.comp continuous_fst).continuousOn).inner hev_cont_prod)
    hM_int hg₁_int fun x hx u hu ↦
      (norm_inner_le_norm _ _).trans
        (mul_le_mul (hMη' x hx) (hb0 hx hu).1 (norm_nonneg _) hM_nonneg)
  have hlin_y_c : ContinuousOn
      (fun p : ℝ × E ↦ P.linearize (fun z ↦ p.1 • y z) y p.2) (a.interval ×ˢ K) :=
    P.continuousOn_linearize_uncurry hΩ hW continuousOn_snd (fun _ hp ↦ hK_sub hp.2)
      ((continuousOn_fst.smul (hjp_y.comp continuousOn_snd mapsTo_snd_prod)).congr fun p hp ↦
        jetProlong_const_smul_fun p.1 (hyx_cd hp.2))
      (hjp_y.comp continuousOn_snd mapsTo_snd_prod) (fun p hp ↦ hu_yW p.1 hp.1 p.2 (hK_sub hp.2))
  have h_joint_sum := integrable_uncurry_prod_of_bound (μ := volume) (ν := volume)
    a.measurableSet_interval hK_comp.measurableSet
    (f := fun (u : ℝ) (x : E) ↦
      ⟪P.eval (fun z ↦ u • y z) x + u • P.linearize (fun z ↦ u • y z) y x, η x⟫_ℝ)
    (((hev_cont_prod.comp continuous_swap.continuousOn
        (fun _ (hp : _ ∈ a.interval ×ˢ K) ↦ ⟨hp.2, hp.1⟩)).add
      (continuousOn_fst.smul hlin_y_c)).inner
        (hη.contDiff.continuous.comp continuous_snd).continuousOn)
    (hg₁_int.add (hg₂'_int.sup integrableOn_zero)) hM_int fun u hu x hx ↦
      (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (norm_add_le _ _)
        (norm_nonneg _)).trans (mul_le_mul (add_le_add (hb0 hx hu).1 (h_lin_bound x hx u hu))
          (hMη' x hx) (norm_nonneg _)
          (add_nonneg ((norm_nonneg _).trans (hb0 hx hu).1) le_sup_right)))
  have hext_K (f : E → ℝ) (hf : ∀ x ∈ Ω \ K, f x = 0) : ∫ x in Ω, f x = ∫ x in K, f x :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hK_sub hf
  have h_symm_slice (u : ℝ) (hu : u ∈ a.interval) :
      ∫ x in K, ⟪y x, P.linearize (fun z ↦ u • y z) (fun z ↦ u • η z) x⟫_ℝ =
        ∫ x in K, ⟪u • P.linearize (fun z ↦ u • y z) y x, η x⟫_ℝ := by
    refine ((setIntegral_congr_fun hK_comp.measurableSet fun x hx ↦ by
        rw [real_inner_comm, (hζ_eq x hx).eq_of_nhds]).trans
      (hext_K _ fun x hx ↦ by
        rw [P.linearize_eq_zero_of_notMem_tsupport (fun z ↦ u • y z) fun h ↦
          hx.2 (tsupport_smul_subset_right (fun _ : E ↦ u) η h), inner_zero_left]).symm).trans
      ((secondVariation_symm hΩ hW a P hy.contDiffOn hP hu (hu_yW u hu)
        (hη.smul u) hζ_var).trans ?_)
    rw [hext_K _ fun x hx ↦ ?_]
    · exact setIntegral_congr_fun hK_comp.measurableSet fun x hx ↦ by
        rw [P.linearize_congr_of_eventuallyEq Filter.EventuallyEq.rfl (hζ_eq x hx),
          real_inner_smul_right, real_inner_smul_left]
    · simp only [image_eq_zero_of_notMem_tsupport hx.2, smul_zero, inner_zero_right]
  have h_ftc_x (x : E) (hx : x ∈ K) :
      a.sign * ∫ u in a.interval,
        ⟪P.eval (fun z ↦ u • y z) x + u • P.linearize (fun z ↦ u • y z) y x, η x⟫_ℝ =
      ⟪P.eval y x, η x⟫_ℝ := by
    rw [← show (1 : ℝ) • P.eval (fun z ↦ (1 : ℝ) • y z) x = P.eval y x by simp]
    refine scalingRay_ftc_inner a (hg₁_int.add (hg₂'_int.sup integrableOn_zero)) (fun u hu ↦ ?_)
      (fun u hu ↦ (norm_add_le _ _).trans (add_le_add (hb0 hx hu).1 (h_lin_bound x hx u hu)))
      (h_tendsto x (hK_sub hx))
    have hd_ev : HasDerivAt (fun ε : ℝ ↦ P.eval (fun z ↦ u • y z + ε • y z) x)
        (P.linearize (fun z ↦ u • y z) y x) (u + -u) := by
      rw [add_neg_cancel]
      simpa only [zero_smul, add_zero] using P.hasDerivAt_eval_add_smul hΩ hW (hK_sub hx)
        ((hyx_cd hx).const_smul u) (hyx_cd hx) (ε₀ := 0) (by simpa using hu_yW u hu x (hK_sub hx))
    have hd_ev_u : HasDerivAt (fun t : ℝ ↦ P.eval (fun z ↦ t • y z) x)
        (P.linearize (fun z ↦ u • y z) y x) u :=
      (hd_ev.comp_add_const u (-u)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦
        congrArg (P.eval · x) (funext fun z ↦ by
          change t • y z = u • y z + (t + -u) • y z
          rw [← add_smul, add_comm u (t + -u), neg_add_cancel_right]))
    have hprod := (hasDerivAt_id' u).smul hd_ev_u
    rw [one_smul, add_comm] at hprod; exact hprod
  have h_eval_rhs : ∫ x in K, DΦx 0 x = ∫ x in Ω, ⟪P.eval y x, η x⟫_ℝ := by
    have hjl_r : IntegrableOn
        (fun u ↦ ∫ x in K, ⟪y x, P.linearize (fun z ↦ u • y z) (fun z ↦ u • η z) x⟫_ℝ)
        a.interval := h_joint_lin.integral_prod_right
    have hint_lin_r : IntegrableOn
        (fun u ↦ ∫ x in K, ⟪u • P.linearize (fun z ↦ u • y z) y x, η x⟫_ℝ) a.interval :=
      hjl_r.congr_fun h_symm_slice a.measurableSet_interval
    have hje_r : IntegrableOn
        (fun u ↦ ∫ x in K, ⟪η x, P.eval (fun z ↦ u • y z) x⟫_ℝ) a.interval :=
      h_joint_ev.integral_prod_right
    calc
      ∫ x in K, DΦx 0 x
        = a.sign * ∫ x in K,
            ((∫ u in a.interval, ⟪y x, P.linearize (fun z ↦ u • y z) (fun z ↦ u • η z) x⟫_ℝ) +
              ∫ u in a.interval, ⟪η x, P.eval (fun z ↦ u • y z) x⟫_ℝ) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun hK_comp.measurableSet fun x hx ↦ ?_
          dsimp only [DΦx, Iu]; rw [hy0]; congr 1
          have hcomm1 := (innerSL ℝ (y x)).integral_comp_comm
            (h_Iu_deriv x hx 0 (Metric.mem_ball_self hε₀)).1
          have hint_ev_x : IntegrableOn (fun u : ℝ ↦ P.eval (fun z ↦ u • y z) x) a.interval :=
            hg₁_int.mono' (by simpa only [hy0] using h_u_meas 0 (Metric.mem_ball_self hε₀) hx)
              (ae_restrict_of_forall_mem a.measurableSet_interval fun u hu ↦ (hb0 hx hu).1)
          exact congrArg₂ (· + ·) (by simpa only [innerSL_apply_apply, hy0] using hcomm1.symm)
            (by simpa only [innerSL_apply_apply] using
              ((innerSL ℝ (η x)).integral_comp_comm hint_ev_x).symm)
      _ = a.sign *
          ((∫ u in a.interval, ∫ x in K, ⟪u • P.linearize (fun z ↦ u • y z) y x, η x⟫_ℝ) +
            ∫ u in a.interval, ∫ x in K, ⟪η x, P.eval (fun z ↦ u • y z) x⟫_ℝ) := by
          change a.sign * ∫ x in K,
              (Function.uncurry (fun x u ↦
                ⟪y x, P.linearize (fun z ↦ u • y z) (fun z ↦ u • η z) x⟫_ℝ) |> fun f ↦
                ∫ u in a.interval, f (x, u)) +
              (Function.uncurry (fun x u ↦ ⟪η x, P.eval (fun z ↦ u • y z) x⟫_ℝ) |> fun f ↦
                ∫ u in a.interval, f (x, u)) = _
          rw [integral_add h_joint_lin.integral_prod_left h_joint_ev.integral_prod_left]
          exact congrArg (a.sign * ·) (congrArg₂ (· + ·)
            ((integral_integral_swap h_joint_lin).trans
              (setIntegral_congr_fun a.measurableSet_interval h_symm_slice))
            (integral_integral_swap h_joint_ev))
      _ = a.sign * ∫ u in a.interval, ∫ x in K,
            ⟪P.eval (fun z ↦ u • y z) x + u • P.linearize (fun z ↦ u • y z) y x, η x⟫_ℝ := by
          congr 1; rw [← integral_add hint_lin_r hje_r]
          refine setIntegral_congr_fun a.measurableSet_interval fun u hu ↦ ?_
          have huy_sm : IsSmoothFieldOn Ω W (fun z ↦ u • y z) :=
            isSmoothFieldOn_iff.mpr ⟨hy.contDiffOn.const_smul u, hu_yW u hu⟩
          have hint_1 : IntegrableOn (fun x ↦ ⟪u • P.linearize (fun z ↦ u • y z) y x, η x⟫_ℝ) K :=
            ((((((P.contDiffOn_linearize hΩ hW huy_sm hζ_var.contDiff).mono
              hK_sub).continuousOn.const_smul u).inner (𝕜 := ℝ)
              hη.contDiff.continuous.continuousOn).integrableOn_compact hK_comp).congr_fun
              (fun x hx ↦ by
                simp only [Pi.smul_apply]
                rw [P.linearize_congr_of_eventuallyEq Filter.EventuallyEq.rfl (hζ_eq x hx)])
              hK_comp.measurableSet)
          have hint_2 : IntegrableOn (fun x ↦ ⟪η x, P.eval (fun z ↦ u • y z) x⟫_ℝ) K :=
            (hη.contDiff.continuous.continuousOn.inner (𝕜 := ℝ)
              ((P.contDiffOn_eval hΩ huy_sm).mono hK_sub).continuousOn).integrableOn_compact
              hK_comp
          exact (integral_add hint_1 hint_2).symm.trans
            (setIntegral_congr_fun hK_comp.measurableSet fun x _ ↦ by
              change ⟪u • P.linearize (fun z ↦ u • y z) y x, η x⟫_ℝ +
                  ⟪η x, P.eval (fun z ↦ u • y z) x⟫_ℝ = _
              rw [inner_add_left, real_inner_comm (η x) (P.eval (fun z ↦ u • y z) x), add_comm])
      _ = ∫ x in K, ⟪P.eval y x, η x⟫_ℝ := by
          rw [integral_integral_swap h_joint_sum, ← integral_const_mul]
          exact setIntegral_congr_fun hK_comp.measurableSet fun x hx ↦ h_ftc_x x hx
      _ = ∫ x in Ω, ⟪P.eval y x, η x⟫_ℝ :=
          (hext_K _ fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx.2]).symm
  rw [h_eval_rhs] at h_outer
  refine h_outer.2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε ↦ ?_)
  dsimp only [Φx]
  exact hext_K _ fun x hx ↦ by
    have hyε_eq : yε ε =ᶠ[𝓝 x] y := by
      filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hx.2] with z hz
      simp [yε, image_eq_zero_of_notMem_tsupport hz]
    refine sub_eq_zero.mpr ?_
    simp only [vainbergTontiLagrangian_apply, LocalDiffOp.eval_apply,
      image_eq_zero_of_notMem_tsupport hx.2, smul_zero, add_zero]
    exact congrArg (fun f : ℝ → V ↦ ⟪y x, a.orientedIntegral f⟫_ℝ) (funext fun u ↦
      congrArg (fun v ↦ P.toFun (x, v)) (jetProlong_congr_of_eventuallyEq (hyε_eq.const_smul u)))

/-- **Variational Completion Non-Variationality Contrapositive (Localized Ray Version)**
(`arXiv:2509.02490v2`, lines 312--319): if `P` admits convergent
dominated Vainberg--Tonti data at `y` along scaling ray `a`, the associated Vainberg--Tonti
Lagrangian vanishes near `y` under compactly supported variations, and `P[y]` is nonzero at some
`x₀ ∈ Ω`, then `P` is not locally variational along the ray of `y`. -/
theorem not_isLocallyVariationalAlongRay_of_vainbergTonti_zero [CompleteSpace V]
    [(volume : Measure E).IsOpenPosMeasure] {Ω : Set E} (hΩ : IsOpen Ω) {W : Set V}
    (hW : IsOpen W) {m : ℕ} (a : ScalingRay) (P : LocalDiffOp E V Ω W m) {y : E → V}
    (hVT : HasVainbergTontiData Ω W a P y)
    (hzero : ∀ η : E → V, IsCompactSupportVariation Ω η → ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ Ω,
      vainbergTontiLagrangian Ω W a P (fun z ↦ y z + ε • η z) x = 0)
    (hne : ∃ x₀ ∈ Ω, P.eval y x₀ ≠ 0) : ¬ IsLocallyVariationalAlongRay Ω W a P y := by
  intro hP; obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne
  refine hx₀_ne (fundamental_lemma_variational hΩ
    (P.contDiffOn_eval hΩ hVT.isSmoothFieldOn).continuousOn (fun η hη ↦ ?_) x₀ hx₀)
  have hev := hzero η hη
  refine (vainbergTonti_firstVariation hΩ hW a P hP hVT hη).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
  filter_upwards [hev] with ε hε
  exact integral_eq_zero_of_ae (ae_restrict_of_forall_mem hΩ.measurableSet fun x hx ↦ by
    have h0 : vainbergTontiLagrangian Ω W a P y x = 0 := by simpa using hev.self_of_nhds x hx
    dsimp only; rw [hε x hx, h0, sub_self]; rfl)

/-- **Variational Completion Non-Variationality Contrapositive (Vanishing Vainberg--Tonti
Lagrangian)** (`arXiv:2509.02490v2`, lines 312--319): if `P`
admits convergent dominated Vainberg--Tonti data at `y` along scaling ray `a`, the associated
Vainberg--Tonti Lagrangian vanishes near `y`, and `P[y]` is nonzero at some `x₀ ∈ Ω`, then `P` is
not locally variational on `Ω ×ˢ jetDomain E V W m`. -/
theorem not_isLocallyVariationalOn_of_vainbergTonti_zero [CompleteSpace V]
    [(volume : Measure E).IsOpenPosMeasure] {Ω : Set E} (hΩ : IsOpen Ω) {W : Set V}
    (hW : IsOpen W) {m : ℕ} (a : ScalingRay) (P : LocalDiffOp E V Ω W m) {y : E → V}
    (hVT : HasVainbergTontiData Ω W a P y)
    (hzero : ∀ η : E → V, IsCompactSupportVariation Ω η → ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ Ω,
      vainbergTontiLagrangian Ω W a P (fun z ↦ y z + ε • η z) x = 0)
    (hne : ∃ x₀ ∈ Ω, P.eval y x₀ ≠ 0) : ¬ IsLocallyVariationalOn Ω W P := fun hP ↦
  not_isLocallyVariationalAlongRay_of_vainbergTonti_zero hΩ hW a P hVT hzero hne
    (hP.isLocallyVariationalAlongRay a hVT.isSmoothFieldOn.contDiffOn)

/-- **Variational Completion Non-Variationality Contrapositive (General Discrepancy Version)**
(`arXiv:2509.02490v2`, lines 312--319): if the first variation
of the Vainberg--Tonti action of `P` at `y` is represented by a local differential operator `Q`
with `Q[y](x₀) ≠ P[y](x₀)` for some `x₀ ∈ Ω`, then `P` is not locally variational on
`Ω ×ˢ jetDomain E V W m`. -/
theorem not_isLocallyVariationalOn_of_vainbergTonti_ne [CompleteSpace V]
    [(volume : Measure E).IsOpenPosMeasure] {Ω : Set E} (hΩ : IsOpen Ω) {W : Set V}
    (hW : IsOpen W) {m m' : ℕ} (a : ScalingRay) (P : LocalDiffOp E V Ω W m)
    (Q : LocalDiffOp E V Ω W m') {y : E → V} (hVT : HasVainbergTontiData Ω W a P y)
    (hQ : ∀ η : E → V, IsCompactSupportVariation Ω η →
      HasDerivAt (fun ε : ℝ ↦ ∫ x in Ω, (vainbergTontiLagrangian Ω W a P
        (fun z ↦ y z + ε • η z) x - vainbergTontiLagrangian Ω W a P y x))
        (∫ x in Ω, ⟪Q.eval y x, η x⟫_ℝ) 0)
    (hne : ∃ x₀ ∈ Ω, Q.eval y x₀ ≠ P.eval y x₀) : ¬ IsLocallyVariationalOn Ω W P := by
  intro hP; obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne
  refine sub_ne_zero.mpr hx₀_ne (fundamental_lemma_variational hΩ
    ((Q.contDiffOn_eval hΩ hVT.isSmoothFieldOn).continuousOn.sub
      (P.contDiffOn_eval hΩ hVT.isSmoothFieldOn).continuousOn)
    (fun η hη ↦ ?_) x₀ hx₀)
  have hext (F : E → V) : ∫ x in Ω, ⟪F x, η x⟫_ℝ = ∫ x in tsupport η, ⟪F x, η x⟫_ℝ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hη.tsupport_subset
      fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx.2]
  have h_int {k : ℕ} (R : LocalDiffOp E V Ω W k) :
      IntegrableOn (fun x ↦ ⟪R.eval y x, η x⟫_ℝ) (tsupport η) :=
    (((R.contDiffOn_eval hΩ hVT.isSmoothFieldOn).mono
      hη.tsupport_subset).continuousOn.inner (𝕜 := ℝ)
      hη.contDiff.continuous.continuousOn).integrableOn_compact hη.hasCompactSupport
  rw [hext _, show (fun x ↦ ⟪(Q.eval y - P.eval y) x, η x⟫_ℝ) =
      fun x ↦ ⟪Q.eval y x, η x⟫_ℝ - ⟪P.eval y x, η x⟫_ℝ from funext fun _ ↦ inner_sub_left _ _ _,
    integral_sub (h_int Q) (h_int P), sub_eq_zero, ← hext _, ← hext _]
  exact (hQ η hη).unique
    (vainbergTonti_firstVariation hΩ hW a P
      (hP.isLocallyVariationalAlongRay a hVT.isSmoothFieldOn.contDiffOn) hVT hη)

end VainbergTontiMain

end

end Papers.arxiv_2509_02490

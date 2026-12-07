module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Shuixin Fang, Tao Zhou, "Deep
   random difference method for high-dimensional quasilinear parabolic partial differential
   equations", arXiv:2506.20308 (v2), https://arxiv.org/abs/2506.20308v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20308.RandomDifference
public import PaperLib.Probability.StochasticCalculus.ItoFormula.Pathwise
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
public import PaperLib.Probability.StochasticCalculus.PathwiseStieltjes
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Anisotropic `C^{1,2}` Regularity and Taylor/Drift Helpers (`arXiv:2506.20308v2`)

This module introduces the anisotropic `IsC12On a b F` regularity predicate (and embeddings from
globally `C^2` and `IsC24On` functions), establishes uniform-compact second-order anisotropic
Taylor remainder bounds, left Riemann-sum convergence wrt `nnvolume`, weighted quadratic-covariation
convergence from `HasPathwiseQuadVarAlong`, predictability of horizon-cut space-time gradients, and
almost-sure pathwise drift integrability for the space-time multidimensional Itô formula.

## Main declarations

- `IsC12On`, `IsC12On.mono`, `IsC12On.of_contDiff`, `IsC12On.of_isC24On`: classical anisotropic
  `C^{1,2}` space-time regularity predicate.
- `exists_pos_spacetime_multidim_taylor_bound`: uniform-compact anisotropic `C^{1,2}` Taylor
  remainder estimate.
- `tendsto_leftRiemannSum_nnvolume`, `tendsto_weighted_cross_of_hasPathwiseQuadVarAlong`:
  Riemann-sum and polarized quadratic-covariation limits.
- `locallyBrownianIntegrable_indicator_Iic`, `locallyBrownianIntegrable_finset_sum`,
  `localItoIntegral_finset_sum_indist`, `locallyBrownianIntegrable_spacetime_grad`,
  `ae_integrableOn_spacetime_ito_drift`: predictable localization and pathwise drift integrability
  for multidimensional Itô decompositions.
-/

public section

namespace Papers.arxiv_2506_20308

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped Matrix.Norms.Frobenius ENNReal NNReal Topology

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)

section SpaceTimeRegularity

/-- Classical anisotropic `C^{1,2}` regularity on `[a, b] × ℝ^d`: continuously differentiable
in time `t` (`partialT`) and twice continuously differentiable in space `x` (`partialX`, `hessianX`)
jointly on `[a, b] × ℝ^d`. -/
structure IsC12On {d : ℕ} (a b : ℝ) (F : ℝ → Euc d → ℝ) : Prop where
  /-- Time differentiability on `[a, b] × ℝ^d`. -/
  differentiableAt_t : ∀ t ∈ Set.Icc a b, ∀ x : Euc d, DifferentiableAt ℝ (fun s ↦ F s x) t
  /-- Spatial `C^2` regularity at each time `t ∈ [a, b]`. -/
  spatial_contDiff2 : ∀ t ∈ Set.Icc a b, ContDiff ℝ 2 (F t)
  /-- Joint continuity of `F` on `[a, b] × ℝ^d`. -/
  continuousOn_val : ContinuousOn (Function.uncurry F) (Set.Icc a b ×ˢ Set.univ)
  /-- Joint continuity of `partialT F` on `[a, b] × ℝ^d`. -/
  continuousOn_partialT : ContinuousOn (Function.uncurry (partialT F)) (Set.Icc a b ×ˢ Set.univ)
  /-- Joint continuity of each spatial partial `partialX i F` on `[a, b] × ℝ^d`. -/
  continuousOn_partialX : ∀ i : Fin d,
    ContinuousOn (Function.uncurry (partialX i F)) (Set.Icc a b ×ˢ Set.univ)
  /-- Joint continuity of each spatial Hessian entry `hessianX F ... i j` on `[a, b] × ℝ^d`. -/
  continuousOn_hessianX : ∀ i j : Fin d,
    ContinuousOn (fun p : ℝ × Euc d ↦ hessianX F p.1 p.2 i j) (Set.Icc a b ×ˢ Set.univ)

/-- Restricting an `IsC12On` regularity certificate to a smaller time interval `[a, b] ⊆ [a', b']`.
-/
theorem IsC12On.mono {d : ℕ} {a a' b b' : ℝ} {F : ℝ → Euc d → ℝ}
    (ha : a' ≤ a) (hb : b ≤ b') (hF : IsC12On a' b' F) : IsC12On a b F :=
  have hsub : Set.Icc a b ×ˢ (Set.univ : Set (Euc d)) ⊆ Set.Icc a' b' ×ˢ Set.univ :=
    Set.prod_mono (Set.Icc_subset_Icc ha hb) Subset.rfl
  ⟨fun t ht x ↦ hF.differentiableAt_t t ⟨ha.trans ht.1, ht.2.trans hb⟩ x,
   fun t ht ↦ hF.spatial_contDiff2 t ⟨ha.trans ht.1, ht.2.trans hb⟩,
   hF.continuousOn_val.mono hsub, hF.continuousOn_partialT.mono hsub,
   fun i ↦ (hF.continuousOn_partialX i).mono hsub,
   fun i j ↦ (hF.continuousOn_hessianX i j).mono hsub⟩

private lemma partialT_eq_fderiv_of_differentiableAt {d : ℕ} {F : ℝ → Euc d → ℝ}
    {t : ℝ} {x : Euc d} (hd : DifferentiableAt ℝ (Function.uncurry F) (t, x)) :
    partialT F t x = fderiv ℝ (Function.uncurry F) (t, x) (1, 0) := by
  have hcomp : HasDerivAt (fun s ↦ F s x) (fderiv ℝ (Function.uncurry F) (t, x) (1, 0)) t := by
    change HasDerivAt (Function.uncurry F ∘ fun s ↦ (s, x))
      (fderiv ℝ (Function.uncurry F) (t, x) (1, 0)) t
    exact hd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))
  rw [partialT_apply, hcomp.deriv]

private lemma partialX_eq_fderiv_of_differentiableAt {d : ℕ} {F : ℝ → Euc d → ℝ}
    (i : Fin d) {t : ℝ} {x : Euc d} (hd : DifferentiableAt ℝ (Function.uncurry F) (t, x)) :
    partialX i F t x = fderiv ℝ (Function.uncurry F) (t, x) (0, EuclideanSpace.single i 1) := by
  have hcomp : HasFDerivAt (F t)
      ((fderiv ℝ (Function.uncurry F) (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (Euc d))) x :=
    hd.hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  rw [partialX_apply, hcomp.fderiv]
  rfl

/-- Any globally `C²` function `(t, x) ↦ F t x` on `ℝ × ℝ^d` satisfies `IsC12On a b F`. -/
theorem IsC12On.of_contDiff {d : ℕ} (a b : ℝ) {F : ℝ → Euc d → ℝ}
    (hF : ContDiff ℝ 2 (Function.uncurry F)) : IsC12On a b F := by
  have hd : Differentiable ℝ (Function.uncurry F) :=
    (hF.of_le (m := 1) (by norm_num)).differentiable one_ne_zero
  have hf1 : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry F)) :=
    hF.fderiv_right (m := 1) (by norm_num)
  refine ⟨fun t _ x ↦ ?_,
    fun t _ ↦ hF.comp (contDiff_const.prodMk contDiff_id),
    hF.continuous.continuousOn, ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · change DifferentiableAt ℝ (Function.uncurry F ∘ fun s ↦ (s, x)) t
    exact (hd (t, x)).comp t (differentiableAt_id.prodMk (differentiableAt_const _))
  · rw [show Function.uncurry (partialT F) = fun p ↦ fderiv ℝ (Function.uncurry F) p (1, 0) from
      funext fun p ↦ partialT_eq_fderiv_of_differentiableAt (hd p)]
    exact (hf1.clm_apply contDiff_const).continuous.continuousOn
  · rw [show Function.uncurry (partialX i F) =
        fun p ↦ fderiv ℝ (Function.uncurry F) p (0, EuclideanSpace.single i 1) from
      funext fun p ↦ partialX_eq_fderiv_of_differentiableAt i (hd p)]
    exact (hf1.clm_apply contDiff_const).continuous.continuousOn
  · let g : ℝ × Euc d → ℝ :=
      fun p ↦ fderiv ℝ (Function.uncurry F) p (0, EuclideanSpace.single j 1)
    have hg1 : ContDiff ℝ 1 g := hf1.clm_apply contDiff_const
    have hg_diff : Differentiable ℝ g := hg1.differentiable one_ne_zero
    have heq : (fun p : ℝ × Euc d ↦ hessianX F p.1 p.2 i j) =
        fun p ↦ fderiv ℝ g p (0, EuclideanSpace.single i 1) := by
      ext ⟨t, x⟩
      have hsp : spatialPartial j (F t) = fun y ↦ g (t, y) := funext fun y ↦ by
        rw [spatialPartial_apply, ← partialX_apply]
        exact partialX_eq_fderiv_of_differentiableAt j (hd (t, y))
      have hcomp : HasFDerivAt (fun y ↦ g (t, y))
          ((fderiv ℝ g (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ (Euc d))) x :=
        (hg_diff (t, x)).hasFDerivAt.comp x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
      rw [hessianX_apply, spatialPartial_apply, hsp, hcomp.fderiv]
      rfl
    rw [heq]
    exact ((hg1.fderiv_right (m := 0) (by norm_num)).clm_apply
      contDiff_const).continuous.continuousOn

/-- Any anisotropic `C^{2,4}` function (`IsC24On T F`) satisfies `IsC12On a b F` on every
subinterval `[a, b] ⊆ [0, T]`. -/
theorem IsC12On.of_isC24On {d : ℕ} {a b T : ℝ} {F : ℝ → Euc d → ℝ}
    (ha : 0 ≤ a) (hb : b ≤ T) (hF : IsC24On T F) : IsC12On a b F := by
  refine ⟨fun t ht x ↦ ?_,
    fun t ht ↦ (hF.spatial_contDiff4 t ⟨ha.trans ht.1, ht.2.trans hb⟩).of_le (by norm_num),
    fun p hp ↦ (hF.joint_contDiffAt2 p.1 ⟨ha.trans hp.1.1, hp.1.2.trans hb⟩ p.2).continuousAt
      |>.continuousWithinAt,
    fun p hp ↦ ?_, fun i p hp ↦ ?_, fun i j p hp ↦
      (hF.hessian_contDiffAt1 i j p.1 ⟨ha.trans hp.1.1, hp.1.2.trans hb⟩ p.2).continuousAt
        |>.continuousWithinAt⟩
  · change DifferentiableAt ℝ (Function.uncurry F ∘ fun s ↦ (s, x)) t
    exact ((hF.joint_contDiffAt2 t ⟨ha.trans ht.1, ht.2.trans hb⟩ x).differentiableAt
      (by norm_num)).comp t (differentiableAt_id.prodMk (differentiableAt_const _))
  · have hcd := hF.joint_contDiffAt2 p.1 ⟨ha.trans hp.1.1, hp.1.2.trans hb⟩ p.2
    have hcont : ContinuousAt (fun q ↦ fderiv ℝ (Function.uncurry F) q (1, 0)) p :=
      (hcd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const |>.continuousAt
    refine (hcont.congr ?_).continuousWithinAt
    filter_upwards [hcd.eventually (by simp : (2 : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞))] with q hq
    exact (partialT_eq_fderiv_of_differentiableAt (hq.differentiableAt (by norm_num))).symm
  · have hcd := hF.joint_contDiffAt2 p.1 ⟨ha.trans hp.1.1, hp.1.2.trans hb⟩ p.2
    have hcont : ContinuousAt
        (fun q ↦ fderiv ℝ (Function.uncurry F) q (0, EuclideanSpace.single i 1)) p :=
      (hcd.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const |>.continuousAt
    refine (hcont.congr ?_).continuousWithinAt
    filter_upwards [hcd.eventually (by simp : (2 : WithTop ℕ∞) ≠ ((⊤ : ℕ∞) : WithTop ℕ∞))] with q hq
    exact (partialX_eq_fderiv_of_differentiableAt i (hq.differentiableAt (by norm_num))).symm

/-- Uniform-compact anisotropic second-order Taylor remainder estimate for `IsC12On a b F`. -/
theorem exists_pos_spacetime_multidim_taylor_bound {d : ℕ} {a b : ℝ} {F : ℝ → Euc d → ℝ}
    (hF : IsC12On a b F) {C ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t₁ ∈ Set.Icc a b, ∀ t₂ ∈ Set.Icc a b, t₁ ≤ t₂ →
      ∀ x₁ x₂ : Euc d, ‖x₁‖ ≤ C → ‖x₂‖ ≤ C → t₂ - t₁ ≤ δ → ‖x₂ - x₁‖ ≤ δ →
      |F t₂ x₂ - F t₁ x₁ - partialT F t₁ x₁ * (t₂ - t₁) -
        ∑ i : Fin d, partialX i F t₁ x₁ * (x₂ i - x₁ i) -
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          hessianX F t₁ x₁ i j * (x₂ i - x₁ i) * (x₂ j - x₁ j)| ≤
        ε * ((t₂ - t₁) + ∑ i : Fin d, (x₂ i - x₁ i) ^ 2) := by
  let K : Set (ℝ × Euc d) := Set.Icc a b ×ˢ Metric.closedBall (0 : Euc d) C
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 C)
  have hsub : K ⊆ Set.Icc a b ×ˢ Set.univ := Set.prod_mono Subset.rfl (Set.subset_univ _)
  obtain ⟨δt, hδt_pos, hosc_t⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK.uniformContinuousOn_of_continuous (hF.continuousOn_partialT.mono hsub))
    (ε / 2) (half_pos hε)
  have hdx_exists : ∃ δx > 0, ∀ i j : Fin d, ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ δx →
      |hessianX F p.1 p.2 i j - hessianX F q.1 q.2 i j| ≤ ε / ((d : ℝ) + 1) := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · exact ⟨1, one_pos, fun i ↦ Fin.elim0 i⟩
    · choose δij hδij_pos hosc_ij using fun p : Fin d × Fin d ↦
        Metric.uniformContinuousOn_iff_le.mp
          (hK.uniformContinuousOn_of_continuous ((hF.continuousOn_hessianX p.1 p.2).mono hsub))
          (ε / ((d : ℝ) + 1)) (div_pos hε (by positivity))
      have hne : (Finset.univ : Finset (Fin d × Fin d)).Nonempty :=
        ⟨(⟨0, hd⟩, ⟨0, hd⟩), Finset.mem_univ _⟩
      let δx := Finset.univ.inf' hne fun p ↦ δij p
      have hδx_pos : 0 < δx := (Finset.lt_inf'_iff hne).mpr fun p _ ↦ hδij_pos p
      refine ⟨δx, hδx_pos, fun i j p hp q hq hdist ↦ ?_⟩
      exact hosc_ij (i, j) p hp q hq (hdist.trans (Finset.inf'_le _ (Finset.mem_univ (i, j))))
  obtain ⟨δx, hδx_pos, hosc_x⟩ := hdx_exists
  refine ⟨min δt δx, lt_min hδt_pos hδx_pos, fun t₁ ht₁ t₂ ht₂ ht₁₂ x₁ x₂ hx₁ hx₂ hdt hdx ↦ ?_⟩
  have h1 : |F t₂ x₂ - F t₁ x₂ - partialT F t₁ x₁ * (t₂ - t₁)| ≤ (ε / 2) * (t₂ - t₁) := by
    rcases eq_or_lt_of_le ht₁₂ with rfl | hlt
    · simp
    · have hc_t : ContinuousOn (fun r ↦ F r x₂) (Set.Icc t₁ t₂) := fun r hr ↦
        (hF.differentiableAt_t r ⟨ht₁.1.trans hr.1, hr.2.trans ht₂.2⟩ x₂).continuousAt
          |>.continuousWithinAt
      have hd_t : DifferentiableOn ℝ (fun r ↦ F r x₂) (Set.Ioo t₁ t₂) := fun r hr ↦
        (hF.differentiableAt_t r ⟨ht₁.1.trans hr.1.le, hr.2.le.trans ht₂.2⟩
          x₂).differentiableWithinAt
      obtain ⟨θ, hθ, hslope⟩ := exists_deriv_eq_slope (fun r ↦ F r x₂) hlt hc_t hd_t
      have hθ_mem : (θ, x₂) ∈ K := ⟨⟨ht₁.1.trans hθ.1.le, hθ.2.le.trans ht₂.2⟩,
        by simpa [Metric.mem_closedBall, dist_zero_right] using hx₂⟩
      have hx₁_mem : (t₁, x₁) ∈ K :=
        ⟨ht₁, by simpa [Metric.mem_closedBall, dist_zero_right] using hx₁⟩
      have hdist : dist (θ, x₂) (t₁, x₁) ≤ δt := by
        rw [Prod.dist_eq]
        refine max_le ?_ (hdx.trans (min_le_left _ _))
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hθ.1.le)]
        linarith [hθ.2, hdt, min_le_left δt δx]
      have ho : |partialT F θ x₂ - partialT F t₁ x₁| ≤ ε / 2 := by
        simpa [Real.dist_eq] using hosc_t (θ, x₂) hθ_mem (t₁, x₁) hx₁_mem hdist
      have hdiff_eq : F t₂ x₂ - F t₁ x₂ = partialT F θ x₂ * (t₂ - t₁) := by
        rw [partialT_apply, hslope, div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')]
      rw [hdiff_eq, show partialT F θ x₂ * (t₂ - t₁) - partialT F t₁ x₁ * (t₂ - t₁) =
          (partialT F θ x₂ - partialT F t₁ x₁) * (t₂ - t₁) by ring, abs_mul,
        abs_of_nonneg (sub_nonneg.mpr ht₁₂)]
      exact mul_le_mul_of_nonneg_right ho (sub_nonneg.mpr ht₁₂)
  let u : Euc d := x₂ - x₁
  have h2 : |F t₁ x₂ - F t₁ x₁ - ∑ i : Fin d, partialX i F t₁ x₁ * u i -
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, hessianX F t₁ x₁ i j * u i * u j| ≤
      (ε / 2) * ∑ i : Fin d, u i ^ 2 := by
    rcases eq_or_ne x₁ x₂ with rfl | hne
    · simp [u]
    · let g : ℝ → ℝ := fun r ↦ F t₁ (x₁ + r • u)
      have hg2 : ContDiff ℝ ((1 : ℕ) + 1) g :=
        (hF.spatial_contDiff2 t₁ ht₁).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
      have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
      have huniq : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) 1) := huIcc ▸ uniqueDiffOn_Icc zero_lt_one
      obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) zero_ne_one
        (hg2.contDiffOn (s := Set.uIcc 0 1))
      rw [Set.uIoo_of_lt zero_lt_one] at hξ
      have htaylor : taylorWithinEval g 1 (Set.uIcc 0 1) 0 1 =
          F t₁ x₁ + ∑ i : Fin d, partialX i F t₁ x₁ * u i := by
        rw [taylorWithinEval_succ, taylor_within_zero_eval]
        simp only [zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, pow_one,
          iteratedDerivWithin_one, smul_eq_mul, sub_zero]
        have hderiv1 : derivWithin g (Set.uIcc 0 1) 0 =
            ∑ i : Fin d, partialX i F t₁ x₁ * u i := by
          rw [((hg2.differentiable two_ne_zero) 0).hasDerivAt.hasDerivWithinAt.derivWithin
            (huniq 0 left_mem_uIcc)]
          have h1 := congr_fun (iteratedDeriv_line_slice x₁ u 1 1 (hF.spatial_contDiff2 t₁ ht₁)) 0
          simp only [iteratedDeriv_one, Function.iterate_one, zero_smul, add_zero] at h1
          change deriv g 0 = _
          rw [h1, dirDeriv_apply]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [partialX_apply, spatialPartial_apply, mul_comm]
        rw [hderiv1]
        change F t₁ (x₁ + (0 : ℝ) • u) + _ = _
        simp
      have hid2 : iteratedDeriv 2 g ξ =
          ∑ i : Fin d, ∑ j : Fin d, hessianX F t₁ (x₁ + ξ • u) i j * u i * u j := by
        have h2' := congr_fun (iteratedDeriv_line_slice x₁ u 2 0 (hF.spatial_contDiff2 t₁ ht₁)) ξ
        change iteratedDeriv 2 g ξ = (dirDeriv u)^[2] (F t₁) (x₁ + ξ • u) at h2'
        rw [h2', dirDeriv_two (hF.spatial_contDiff2 t₁ ht₁), Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [hessianX_apply]; ring
      rw [htaylor, hid2, show ((1 + 1 : ℕ).factorial : ℝ) = 2 by norm_num, sub_zero,
        one_pow, mul_one, div_eq_inv_mul, inv_eq_one_div] at hrem
      change F t₁ (x₁ + (1 : ℝ) • u) - _ = _ at hrem
      rw [one_smul, show x₁ + u = x₂ by dsimp [u]; abel] at hrem
      have hrem_sub : F t₁ x₂ - F t₁ x₁ - ∑ i : Fin d, partialX i F t₁ x₁ * u i =
          (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, hessianX F t₁ (x₁ + ξ • u) i j * u i * u j := by
        linarith [hrem]
      have hrem' : F t₁ x₂ - F t₁ x₁ - ∑ i : Fin d, partialX i F t₁ x₁ * u i -
          (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, hessianX F t₁ x₁ i j * u i * u j =
          (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
            (hessianX F t₁ (x₁ + ξ • u) i j - hessianX F t₁ x₁ i j) * (u i * u j) := by
        rw [hrem_sub, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      have hxξ_norm : ‖x₁ + ξ • u‖ ≤ C := by
        have hrew : x₁ + ξ • u = (1 - ξ) • x₁ + ξ • x₂ := by
          dsimp [u]; rw [smul_sub, sub_smul, one_smul]; abel
        rw [hrew]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hξ.2.le),
          Real.norm_of_nonneg hξ.1.le]
        nlinarith [hξ.1, hξ.2]
      have hxξ_mem : (t₁, x₁ + ξ • u) ∈ K :=
        ⟨ht₁, by simpa [Metric.mem_closedBall, dist_zero_right] using hxξ_norm⟩
      have hx₁_mem : (t₁, x₁) ∈ K :=
        ⟨ht₁, by simpa [Metric.mem_closedBall, dist_zero_right] using hx₁⟩
      have hdist_ξ : dist (t₁, x₁ + ξ • u) (t₁, x₁) ≤ δx := by
        rw [Prod.dist_eq]
        refine max_le (by simp [hδx_pos.le]) ?_
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hξ.1.le]
        calc ξ * ‖u‖ ≤ 1 * ‖u‖ := mul_le_mul_of_nonneg_right hξ.2.le (norm_nonneg _)
          _ = ‖x₂ - x₁‖ := one_mul _
          _ ≤ δx := hdx.trans (min_le_right _ _)
      have hsum_ij : ∑ i : Fin d, ∑ j : Fin d, ((u i ^ 2 + u j ^ 2) / 2) =
          (d : ℝ) * ∑ i : Fin d, u i ^ 2 := by
        have hinner (i : Fin d) :
            ∑ j : Fin d, ((u i ^ 2 + u j ^ 2) / 2) =
              ((d : ℝ) * u i ^ 2 + ∑ j : Fin d, u j ^ 2) / 2 := by
          simp_rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
        simp_rw [hinner, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [hrem', abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      calc (1 / 2 : ℝ) * |∑ i : Fin d, ∑ j : Fin d,
              (hessianX F t₁ (x₁ + ξ • u) i j - hessianX F t₁ x₁ i j) * (u i * u j)|
          ≤ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
              (ε / ((d : ℝ) + 1)) * ((u i ^ 2 + u j ^ 2) / 2) := by
            refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ (abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun j _ ↦ ?_))) (by positivity)
            rw [abs_mul]
            refine mul_le_mul (hosc_x i j (t₁, x₁ + ξ • u) hxξ_mem (t₁, x₁) hx₁_mem hdist_ξ)
              ?_ (abs_nonneg _) (by positivity)
            rw [abs_mul]
            nlinarith [sq_nonneg (|u i| - |u j|), sq_abs (u i), sq_abs (u j)]
        _ = ((d : ℝ) / ((d : ℝ) + 1)) * (ε / 2) * ∑ i : Fin d, u i ^ 2 := by
            have hfac : ∑ i : Fin d, ∑ j : Fin d,
                (ε / ((d : ℝ) + 1)) * ((u i ^ 2 + u j ^ 2) / 2) =
                (ε / ((d : ℝ) + 1)) * ((d : ℝ) * ∑ i : Fin d, u i ^ 2) := by
              simp_rw [← Finset.mul_sum, hsum_ij]
            rw [hfac]; ring
        _ ≤ (ε / 2) * ∑ i : Fin d, u i ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            refine mul_le_of_le_one_left (by positivity) ?_
            rw [div_le_one (by positivity)]; linarith
  have hsplit : F t₂ x₂ - F t₁ x₁ - partialT F t₁ x₁ * (t₂ - t₁) -
      ∑ i : Fin d, partialX i F t₁ x₁ * u i -
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, hessianX F t₁ x₁ i j * u i * u j =
      (F t₂ x₂ - F t₁ x₂ - partialT F t₁ x₁ * (t₂ - t₁)) +
      (F t₁ x₂ - F t₁ x₁ - ∑ i : Fin d, partialX i F t₁ x₁ * u i -
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, hessianX F t₁ x₁ i j * u i * u j) := by ring
  change |F t₂ x₂ - F t₁ x₁ - partialT F t₁ x₁ * (t₂ - t₁) -
      ∑ i : Fin d, partialX i F t₁ x₁ * u i -
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, hessianX F t₁ x₁ i j * u i * u j| ≤ _
  rw [hsplit]
  refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  have hu_eq : (∑ i : Fin d, u i ^ 2) = ∑ i : Fin d, (x₂ i - x₁ i) ^ 2 := rfl
  rw [hu_eq, mul_add]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (half_le_self hε.le) (sub_nonneg.mpr ht₁₂))
    (mul_le_mul_of_nonneg_right (half_le_self hε.le)
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x₂ i - x₁ i)))

/-- Left Riemann sums along a dyadic partition sub-sequence converge to the `nnvolume` set
integral on `Set.Ioc 0 u` for any `g` continuous on `[0, u]`. -/
theorem tendsto_leftRiemannSum_nnvolume {g : ℝ → ℝ} {u : ℝ≥0}
    (hg : ContinuousOn g (Set.Icc 0 (u : ℝ))) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    Tendsto (fun m : ℕ ↦ ∑ l : Fin (2 ^ φ m),
        g (uniformNNRealGrid u (φ m) l.castSucc : ℝ) *
          ((uniformNNRealGrid u (φ m) l.succ : ℝ) -
            (uniformNNRealGrid u (φ m) l.castSucc : ℝ)))
      atTop (𝓝 (∫ s in Set.Ioc 0 u, g (s : ℝ) ∂nnvolume)) := by
  have hmap : ∫ s in Set.Ioc 0 u, g (s : ℝ) ∂nnvolume = ∫ r in Set.Ioc 0 (u : ℝ), g r := by
    let g' : ℝ → ℝ := (Set.Ioc 0 (u : ℝ)).indicator g
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (u : ℝ) = Set.Ioc 0 u := by
      ext r; simp [NNReal.coe_pos, NNReal.coe_le_coe]
    have hinter : Set.Ioc (0 : ℝ) (u : ℝ) ∩ Set.Ici 0 = Set.Ioc (0 : ℝ) (u : ℝ) :=
      Set.inter_eq_left.mpr fun _ hx ↦ hx.1.le
    have haesm : AEStronglyMeasurable g' (Measure.map ((↑) : ℝ≥0 → ℝ) nnvolume) := by
      rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc, TauCeti.map_coe_nnvolume,
        Measure.restrict_restrict measurableSet_Ioc, hinter]
      exact (hg.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hlhs : ∫ s in Set.Ioc 0 u, g (s : ℝ) ∂nnvolume =
        ∫ s in Set.Ioc 0 u, g' (s : ℝ) ∂nnvolume :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        simp [g', Set.indicator_of_mem (show (s : ℝ) ∈ Set.Ioc 0 (u : ℝ) from
          ⟨NNReal.coe_pos.mpr hs.1, NNReal.coe_le_coe.mpr hs.2⟩)]
    have hrhs : ∫ r in Set.Ioc 0 (u : ℝ), g r = ∫ r in Set.Ioc 0 (u : ℝ), g' r :=
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by simp [g', Set.indicator_of_mem hr]
    rw [hlhs, hrhs, ← hpre, ← setIntegral_map measurableSet_Ioc haesm
        NNReal.continuous_coe.measurable.aemeasurable,
      TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc, hinter]
  rw [hmap]
  rcases eq_or_lt_of_le u.coe_nonneg with hu0 | hu_pos
  · have hu_nn : u = 0 := NNReal.coe_eq_zero.mp hu0.symm
    subst hu_nn; simp
  · let grid (m : ℕ) := uniformNNRealGrid u (φ m)
    let step (m : ℕ) (r : ℝ) : ℝ := ∑ l : Fin (2 ^ φ m),
      (Set.Ioc (grid m l.castSucc : ℝ) (grid m l.succ : ℝ)).indicator
        (fun _ ↦ g (grid m l.castSucc : ℝ)) r
    have hgrid_coe (m : ℕ) (j : Fin (2 ^ φ m + 1)) :
        (grid m j : ℝ) = (j : ℝ) * (u : ℝ) / (2 : ℝ) ^ φ m := by
      simp [grid, uniformNNRealGrid_apply]
    have hstep_int (m : ℕ) : ∫ r in Set.Ioc 0 (u : ℝ), step m r = ∑ l : Fin (2 ^ φ m),
        g (grid m l.castSucc : ℝ) * ((grid m l.succ : ℝ) - (grid m l.castSucc : ℝ)) := by
      have hint_l (l : Fin (2 ^ φ m)) : IntegrableOn
          ((Set.Ioc (grid m l.castSucc : ℝ) (grid m l.succ : ℝ)).indicator
            (fun _ ↦ g (grid m l.castSucc : ℝ))) (Set.Ioc 0 (u : ℝ)) :=
        ((integrableOn_const (C := g (grid m l.castSucc : ℝ))
          (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Ioc)
      have hsum_eq := MeasureTheory.integral_finsetSum Finset.univ fun l _ ↦ hint_l l
      rw [show (fun r ↦ ∑ l : Fin (2 ^ φ m),
          (Set.Ioc (grid m l.castSucc : ℝ) (grid m l.succ : ℝ)).indicator
            (fun _ ↦ g (grid m l.castSucc : ℝ)) r) = step m from rfl] at hsum_eq
      rw [hsum_eq]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hsub : Set.Ioc (grid m l.castSucc : ℝ) (grid m l.succ : ℝ) ⊆ Set.Ioc 0 (u : ℝ) := by
        intro r hr
        have hpart := isGridPartition_uniformNNRealGrid u (φ m)
        exact ⟨(grid m l.castSucc).coe_nonneg.trans_lt hr.1,
          hr.2.trans (NNReal.coe_le_coe.mpr (hpart.mem_Icc l.succ).2)⟩
      rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub,
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
          ((isGridPartition_uniformNNRealGrid u (φ m)).monotone (Fin.castSucc_le_succ l)))),
        mul_comm]
    change Tendsto (fun m : ℕ ↦ ∑ l : Fin (2 ^ φ m),
        g (grid m l.castSucc : ℝ) * ((grid m l.succ : ℝ) - (grid m l.castSucc : ℝ)))
      atTop (𝓝 (∫ r in Set.Ioc 0 (u : ℝ), g r))
    simp_rw [← hstep_int]
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hu_pos.le⟩)
    have hcell : ∀ (m : ℕ) {r : ℝ}, r ∈ Set.Ioc 0 (u : ℝ) →
        ∃ l₀ : Fin (2 ^ φ m), r ∈ Set.Ioc (grid m l₀.castSucc : ℝ) (grid m l₀.succ : ℝ) ∧
          step m r = g (grid m l₀.castSucc : ℝ) := fun m r hr ↦ by
      have hh : (0 : ℝ) < (u : ℝ) / (2 : ℝ) ^ φ m := by positivity
      let k₀ : ℕ := ⌈r / ((u : ℝ) / (2 : ℝ) ^ φ m)⌉₊ - 1
      have hceil_pos : 1 ≤ ⌈r / ((u : ℝ) / (2 : ℝ) ^ φ m)⌉₊ :=
        Nat.one_le_ceil_iff.mpr (div_pos hr.1 hh)
      have hceil_le : ⌈r / ((u : ℝ) / (2 : ℝ) ^ φ m)⌉₊ ≤ 2 ^ φ m :=
        Nat.ceil_le.mpr ((div_le_iff₀ hh).mpr (by
          rw [Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]; exact hr.2))
      have hk₀_lt : k₀ < 2 ^ φ m := by dsimp [k₀]; omega
      let l₀ : Fin (2 ^ φ m) := ⟨k₀, hk₀_lt⟩
      have hmem : r ∈ Set.Ioc (grid m l₀.castSucc : ℝ) (grid m l₀.succ : ℝ) := by
        have hceil_iff := (Nat.ceil_eq_iff (by omega : ⌈r / ((u : ℝ) / (2 : ℝ) ^ φ m)⌉₊ ≠ 0)).mp rfl
        have hk₀_succ : (k₀ + 1 : ℕ) = ⌈r / ((u : ℝ) / (2 : ℝ) ^ φ m)⌉₊ :=
          Nat.sub_add_cancel hceil_pos
        rw [hgrid_coe, hgrid_coe]; dsimp only [l₀, Fin.val_castSucc, Fin.val_succ]
        rw [← hk₀_succ] at hceil_iff
        refine ⟨?_, ?_⟩
        · rw [mul_div_assoc]
          exact (lt_div_iff₀ hh).mp (by simpa only [Nat.add_sub_cancel] using hceil_iff.1)
        · rw [mul_div_assoc]
          exact (div_le_iff₀ hh).mp hceil_iff.2
      have huniq : ∀ l : Fin (2 ^ φ m),
          r ∈ Set.Ioc (grid m l.castSucc : ℝ) (grid m l.succ : ℝ) → l = l₀ := fun l hl ↦ by
        by_contra hne
        have hmono := (isGridPartition_uniformNNRealGrid u (φ m)).monotone
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [NNReal.coe_le_coe.mpr (hmono (Fin.succ_le_castSucc_iff.mpr hlt)), hl.2, hmem.1]
        · linarith [NNReal.coe_le_coe.mpr (hmono (Fin.succ_le_castSucc_iff.mpr hgt)), hmem.2, hl.1]
      refine ⟨l₀, hmem, ?_⟩
      dsimp only [step]
      rw [Finset.sum_eq_single l₀
        (fun l _ hne ↦ Set.indicator_of_notMem (fun hl ↦ hne (huniq l hl)) _)
        (fun hc ↦ absurd (Finset.mem_univ l₀) hc), Set.indicator_of_mem hmem]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ C) (fun m ↦ by
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun l _ ↦ ?_
      exact (aestronglyMeasurable_const).indicator measurableSet_Ioc)
      (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)) (fun m ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      obtain ⟨l₀, _, heq⟩ := hcell m hr
      rw [heq]
      have hmem := (isGridPartition_uniformNNRealGrid u (φ m)).mem_Icc l₀.castSucc
      simpa [Real.norm_eq_abs] using
        hC (grid m l₀.castSucc : ℝ) ⟨hmem.1, NNReal.coe_le_coe.mpr hmem.2⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.mp
        (hg r ⟨hr.1.le, hr.2⟩) ε hε
      have hpow : Tendsto (fun m ↦ (u : ℝ) / (2 : ℝ) ^ φ m) atTop (𝓝 0) := by
        simpa [one_div, div_eq_mul_inv] using
          ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num)).comp hφ.tendsto_atTop).const_mul (u : ℝ)
      filter_upwards [hpow.eventually (Iio_mem_nhds hδ)] with m hm
      obtain ⟨l₀, hmem_l₀, heq⟩ := hcell m hr
      rw [heq]
      have hdist : dist (grid m l₀.castSucc : ℝ) r < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hmem_l₀.1)]
        have hstep_eq : (grid m l₀.succ : ℝ) - (grid m l₀.castSucc : ℝ) =
            (u : ℝ) / (2 : ℝ) ^ φ m := by
          rw [hgrid_coe, hgrid_coe]; simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add,
            Nat.cast_one]; ring
        linarith [hmem_l₀.2, hstep_eq, hm]
      have hmem_Icc := (isGridPartition_uniformNNRealGrid u (φ m)).mem_Icc l₀.castSucc
      exact hcont ⟨hmem_Icc.1, NNReal.coe_le_coe.mpr hmem_Icc.2⟩ hdist

private lemma measurableSet_predictable_Iic_reg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (T₀ : ℝ≥0) :
    MeasurableSet[ℱ.predictable] ((Set.Iic T₀ : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)) := by
  have heq : (Set.Iic T₀ : Set ℝ≥0) ×ˢ (Set.univ : Set Ω) =
      ({0} ×ˢ (Set.univ : Set Ω)) ∪ (Set.Ioc 0 T₀ ×ˢ (Set.univ : Set Ω)) := by
    ext ⟨s, ω⟩
    simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_Ioc]
    exact ⟨fun h ↦ (eq_or_lt_of_le (zero_le : 0 ≤ s)).imp Eq.symm fun h0 ↦ ⟨h0, h⟩,
      fun h ↦ h.elim (fun h0 ↦ h0 ▸ zero_le) fun h1 ↦ h1.2⟩
  rw [heq]
  exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).union
    (measurableSet_predictable_Ioc_prod 0 T₀ MeasurableSet.univ)

private lemma integrableOn_Iic_iff_Ioc_reg {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Set.Iic t) nnvolume ↔ IntegrableOn f (Set.Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, show nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) by
    rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl]

/-- Cutting off a `LocallyBrownianIntegrable` integrand at `Set.Iic T₀` preserves
`LocallyBrownianIntegrable`. -/
theorem locallyBrownianIntegrable_indicator_Iic {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P H) (T₀ : ℝ≥0) :
    LocallyBrownianIntegrable ℱ P (fun r ω ↦ (Set.Iic T₀).indicator (fun _ ↦ H r ω) r) := by
  have hpred : IsStronglyPredictable ℱ
      (fun r ω ↦ (Set.Iic T₀).indicator (fun _ ↦ H r ω) r) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hun : Function.uncurry (fun r ω ↦ (Set.Iic T₀).indicator (fun _ ↦ H r ω) r) =
        ((Set.Iic T₀ : Set ℝ≥0) ×ˢ (Set.univ : Set Ω)).indicator (Function.uncurry H) := by
      ext ⟨r, ω⟩; by_cases hr : r ≤ T₀ <;> simp [hr]
    change StronglyMeasurable[ℱ.predictable] (Function.uncurry _)
    rw [hun]
    exact hH.isStronglyPredictable.indicator (measurableSet_predictable_Iic_reg ℱ T₀)
  refine ⟨hpred, ?_⟩
  filter_upwards [hH.ae_memLp] with ω hω S
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hω' : MemLp (fun r ↦ H r ω) 2 (nnvolume.restrict (Set.Ioc 0 S)) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hω S
  refine hω'.mono (((hpred.mono ℱ.predictable_le_prod).measurable.comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable) (.of_forall fun r ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  by_cases hr : r ∈ Set.Iic T₀
  · rw [Set.indicator_of_mem hr]
  · rw [Set.indicator_of_notMem hr, abs_zero]; exact abs_nonneg _

/-- Finite sums of `LocallyBrownianIntegrable` integrands remain `LocallyBrownianIntegrable`. -/
theorem locallyBrownianIntegrable_finset_sum {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} (s : Finset ι)
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i ∈ s, LocallyBrownianIntegrable ℱ P (H i)) :
    LocallyBrownianIntegrable ℱ P (fun r ω ↦ ∑ i ∈ s, H i r ω) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : (fun r ω ↦ ∑ i ∈ (∅ : Finset ι), H i r ω) = 0 := by ext; simp
    rw [hz]
    exact (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_zero
  | @insert a s ha ih =>
    have hsum : (fun r ω ↦ ∑ i ∈ insert a s, H i r ω) =
        fun r ω ↦ H a r ω + ∑ i ∈ s, H i r ω := by
      ext r ω; exact Finset.sum_insert ha
    rw [hsum]
    exact (hH a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))

/-- Finite additivity of `IsFilteredPreBrownianReal.localItoIntegral` up to indistinguishability. -/
theorem localItoIntegral_finset_sum_indist {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcW : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (s : Finset ι) {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ i ∈ s, LocallyBrownianIntegrable ℱ P (H i)) :
    hW.localItoIntegral (fun r ω ↦ ∑ i ∈ s, H i r ω) ≡ᵐ[P]
      fun r ω ↦ ∑ i ∈ s, hW.localItoIntegral (H i) r ω := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  induction s using Finset.induction_on with
  | empty =>
    have hz₁ : (fun r ω ↦ ∑ i ∈ (∅ : Finset ι), H i r ω) = 0 := by ext; simp
    have hz₂ : (fun r ω ↦ ∑ i ∈ (∅ : Finset ι), hW.localItoIntegral (H i) r ω) = 0 := by
      ext; simp
    rw [hz₁, hz₂]
    exact hW.localItoIntegral_zero_indist hcW
  | @insert a s ha ih =>
    have hsum : (fun r ω ↦ ∑ i ∈ insert a s, H i r ω) =
        H a + fun r ω ↦ ∑ i ∈ s, H i r ω := by
      ext r ω; exact Finset.sum_insert ha
    rw [hsum]
    have hadd := hW.localItoIntegral_add_indist hcW (hH a (Finset.mem_insert_self a s))
      (locallyBrownianIntegrable_finset_sum s fun i hi ↦ hH i (Finset.mem_insert_of_mem hi))
    filter_upwards [hadd, ih fun i hi ↦ hH i (Finset.mem_insert_of_mem hi)] with ω h1 h2 r
    dsimp only [Pi.add_apply] at h1
    rw [h1, h2 r, Finset.sum_insert ha]

/-- Polarization limit for weighted discrete cross-variations along a partition sequence having
`HasPathwiseQuadVarAlong` for `x + y` and `x - y`. -/
theorem tendsto_weighted_cross_of_hasPathwiseQuadVarAlong
    {x y : ℝ → ℝ} {g_plus g_minus : ℝ≥0 → ℝ}
    (hg_plus_nn : ∀ s, 0 ≤ g_plus s) (hg_minus_nn : ∀ s, 0 ≤ g_minus s)
    (hg_plus_int : ∀ S : ℝ≥0, IntegrableOn g_plus (Set.Ioc 0 S) nnvolume)
    (hg_minus_int : ∀ S : ℝ≥0, IntegrableOn g_minus (Set.Ioc 0 S) nnvolume)
    {u : ℝ≥0} {N : ℕ → ℕ} {τ : ∀ m, Fin (N m + 1) → ℝ}
    (hqp : HasPathwiseQuadVarAlong (fun r ↦ x r + y r)
      (densityStieltjes hg_plus_nn hg_plus_int) 0 (u : ℝ) atTop τ)
    (hqm : HasPathwiseQuadVarAlong (fun r ↦ x r - y r)
      (densityStieltjes hg_minus_nn hg_minus_int) 0 (u : ℝ) atTop τ)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 (u : ℝ))) :
    Tendsto (fun m : ℕ ↦ ∑ l : Fin (N m), h (τ m l.castSucc) *
        ((x (τ m l.succ) - x (τ m l.castSucc)) * (y (τ m l.succ) - y (τ m l.castSucc))))
      atTop (𝓝 ((1 / 4 : ℝ) *
        ∫ s in Set.Ioc 0 u, h (s : ℝ) * (g_plus s - g_minus s) ∂nnvolume)) := by
  have hp := (hasPathwiseQuadVarAlong_iff.mp hqp).2.2.2.2 h hh
  have hm := (hasPathwiseQuadVarAlong_iff.mp hqm).2.2.2.2 h hh
  rw [setIntegral_densityStieltjes_eq hg_plus_nn hg_plus_int u hh] at hp
  rw [setIntegral_densityStieltjes_eq hg_minus_nn hg_minus_int u hh] at hm
  have hpol (m : ℕ) : (∑ l : Fin (N m), h (τ m l.castSucc) *
      ((x (τ m l.succ) - x (τ m l.castSucc)) * (y (τ m l.succ) - y (τ m l.castSucc)))) =
      (1 / 4 : ℝ) * ((∑ l : Fin (N m), h (τ m l.castSucc) *
          ((x (τ m l.succ) + y (τ m l.succ)) - (x (τ m l.castSucc) + y (τ m l.castSucc))) ^ 2) -
        ∑ l : Fin (N m), h (τ m l.castSucc) *
          ((x (τ m l.succ) - y (τ m l.succ)) -
            (x (τ m l.castSucc) - y (τ m l.castSucc))) ^ 2) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  have hsm : AEStronglyMeasurable (fun s : ℝ≥0 ↦ h (s : ℝ)) (nnvolume.restrict (Set.Ioc 0 u)) :=
    ((hh.comp NNReal.continuous_coe.continuousOn fun s (hs : s ∈ Set.Icc 0 u) ↦
      ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩).mono
      Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hint_prod {g : ℝ≥0 → ℝ} (hg : IntegrableOn g (Set.Ioc 0 u) nnvolume) :
      IntegrableOn (fun s : ℝ≥0 ↦ h (s : ℝ) * g s) (Set.Ioc 0 u) nnvolume :=
    ((hg.norm.const_mul C).mono' (show AEStronglyMeasurable (fun s : ℝ≥0 ↦ h (s : ℝ) * g s)
        (nnvolume.restrict (Set.Ioc 0 u)) from hsm.mul hg.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        have hbd := hC (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa only [Real.norm_eq_abs] using hbd) (abs_nonneg _)))
  have hsub_int : (∫ s in Set.Ioc 0 u, h (s : ℝ) * g_plus s ∂nnvolume) -
      (∫ s in Set.Ioc 0 u, h (s : ℝ) * g_minus s ∂nnvolume) =
      ∫ s in Set.Ioc 0 u, h (s : ℝ) * (g_plus s - g_minus s) ∂nnvolume := by
    simp_rw [mul_sub]
    exact (integral_sub (hint_prod (hg_plus_int u)) (hint_prod (hg_minus_int u))).symm
  simp_rw [hpol, ← hsub_int]
  exact (hp.sub hm).const_mul (1 / 4 : ℝ)

/-- Continuous time-clamped extension of `partialX i F` from `[r₀, r₀ + T₀] × ℝ^d` to `ℝ × ℝ^d`.
-/
theorem continuous_clamped_partialX {d : ℕ} {F : ℝ → Euc d → ℝ} {r₀ : ℝ} {T₀ : ℝ≥0}
    (hF : IsC12On r₀ (r₀ + (T₀ : ℝ)) F) (i : Fin d) :
    Continuous (fun p : ℝ × Euc d ↦ partialX i F (max r₀ (min (r₀ + (T₀ : ℝ)) p.1)) p.2) := by
  let Φ : ℝ × Euc d → ℝ × Euc d := fun p ↦ (max r₀ (min (r₀ + (T₀ : ℝ)) p.1), p.2)
  have hΦ : Continuous Φ :=
    (continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd
  have hmaps : ∀ p : ℝ × Euc d, Φ p ∈ Set.Icc r₀ (r₀ + (T₀ : ℝ)) ×ˢ Set.univ := fun p ↦
    ⟨⟨le_max_left _ _, max_le (by linarith [T₀.coe_nonneg]) (min_le_left _ _)⟩, trivial⟩
  exact (hF.continuousOn_partialX i).comp_continuous hΦ hmaps

/-- Predictability and `LocallyBrownianIntegrable` membership for the horizon-cut product of
`partialX i F (r₀ + r) (predictableLeftSample X r)` and `σ i k`. -/
theorem locallyBrownianIntegrable_spacetime_grad {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {d q : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {r₀ : ℝ} {T₀ : ℝ≥0} {F : ℝ → Euc d → ℝ} (hF : IsC12On r₀ (r₀ + (T₀ : ℝ)) F)
    {X : ℝ≥0 → Ω → Euc d} (hX_ad : Adapted ℱ X)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun r ↦ X r ω))
    {σ : Fin d → Fin q → ℝ≥0 → Ω → ℝ} (hσ : ∀ i k, LocallyBrownianIntegrable ℱ P (σ i k))
    (i : Fin d) (k : Fin q) :
    LocallyBrownianIntegrable ℱ P (fun r ω ↦ (Set.Iic T₀).indicator
      (fun _ ↦ partialX i F (r₀ + (r : ℝ)) (predictableLeftSample X r ω) * σ i k r ω) r) := by
  let clampT (t : ℝ) : ℝ := max r₀ (min (r₀ + (T₀ : ℝ)) t)
  let g_cont (r : ℝ≥0) (ω : Ω) : ℝ :=
    partialX i F (clampT (r₀ + (r : ℝ))) (predictableLeftSample X r ω)
  have hcont := continuous_clamped_partialX hF i
  have hg_pred : IsStronglyPredictable ℱ g_cont := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hXp := isStronglyPredictable_predictableLeftSample (ℱ := ℱ)
      fun t ↦ (hX_ad t).stronglyMeasurable
    have hr_meas : Measurable (fun p : ℝ≥0 × Ω ↦ r₀ + (p.1 : ℝ)) :=
      measurable_const.add (NNReal.continuous_coe.measurable.comp ℱ.measurable_fst_predictable)
    exact (hcont.measurable.comp (hr_meas.prodMk hXp.measurable)).stronglyMeasurable
  have hg_cont : ∀ᵐ ω ∂P, Continuous (fun r ↦ g_cont r ω) := by
    filter_upwards [hX_cont] with ω hcX
    have heq : (fun r : ℝ≥0 ↦ g_cont r ω) =
        fun r : ℝ≥0 ↦ partialX i F (clampT (r₀ + (r : ℝ))) (X r ω) :=
      funext fun r ↦ by dsimp only [g_cont]; rw [predictableLeftSample_eq_of_continuous hcX r]
    rw [heq]
    exact hcont.comp ((continuous_const.add NNReal.continuous_coe).prodMk hcX)
  have hmul : LocallyBrownianIntegrable ℱ P (fun r ω ↦ g_cont r ω * σ i k r ω) :=
    (hσ i k).mul_continuous_predictable hg_pred hg_cont
  have hcut := locallyBrownianIntegrable_indicator_Iic hmul T₀
  have hfn : (fun (r : ℝ≥0) ω ↦ (Set.Iic T₀).indicator (fun _ ↦ g_cont r ω * σ i k r ω) r) =
      fun (r : ℝ≥0) ω ↦ (Set.Iic T₀).indicator
        (fun _ ↦ partialX i F (r₀ + (r : ℝ)) (predictableLeftSample X r ω) * σ i k r ω) r := by
    ext r ω; by_cases hr : r ≤ T₀
    · have hcl : clampT (r₀ + (r : ℝ)) = r₀ + (r : ℝ) := by
        dsimp only [clampT]
        rw [min_eq_right (add_le_add_right (NNReal.coe_le_coe.mpr hr) r₀),
          max_eq_right (le_add_of_nonneg_right r.coe_nonneg)]
      simp [g_cont, hr, hcl]
    · simp [hr]
  rwa [hfn] at hcut

/-- Almost-sure pathwise Lebesgue integrability on `[0, T₀]` of the full second-order
space-time Itô drift integrand. -/
theorem ae_integrableOn_spacetime_ito_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {d q : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {r₀ : ℝ} {T₀ : ℝ≥0} {F : ℝ → Euc d → ℝ} (hF : IsC12On r₀ (r₀ + (T₀ : ℝ)) F)
    {X : ℝ≥0 → Ω → Euc d} (hX_cont : ∀ᵐ ω ∂P, Continuous (fun r ↦ X r ω))
    {b : ℝ≥0 → Ω → Euc d} {σ : Fin d → Fin q → ℝ≥0 → Ω → ℝ}
    (hσ : ∀ i k, LocallyBrownianIntegrable ℱ P (σ i k))
    (hb : ∀ i, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω i) (Set.Iic T₀) nnvolume) :
    ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ≥0 ↦
        partialT F (r₀ + (s : ℝ)) (X s ω) +
        ∑ i : Fin d, partialX i F (r₀ + (s : ℝ)) (X s ω) * b s ω i +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          hessianX F (r₀ + (s : ℝ)) (X s ω) i j *
            ∑ k : Fin q, σ i k s ω * σ j k s ω) (Set.Iic T₀) nnvolume := by
  have hmaps : Set.MapsTo (fun s : ℝ≥0 ↦ r₀ + (s : ℝ)) (Set.Icc 0 T₀)
      (Set.Icc r₀ (r₀ + (T₀ : ℝ))) := fun s hs ↦
    ⟨le_add_of_nonneg_right s.coe_nonneg, add_le_add_right (NNReal.coe_le_coe.mpr hs.2) r₀⟩
  have hmaps_prod {ω : Ω} (hcX : Continuous (fun r ↦ X r ω)) :
      Set.MapsTo (fun s : ℝ≥0 ↦ (r₀ + (s : ℝ), X s ω)) (Set.Icc 0 T₀)
        (Set.Icc r₀ (r₀ + (T₀ : ℝ)) ×ˢ Set.univ) :=
    fun _ hs ↦ ⟨hmaps hs, trivial⟩
  have hmem_sq : ∀ᵐ ω ∂P, ∀ i : Fin d, ∀ k : Fin q,
      MemLp (fun s ↦ σ i k s ω) 2 (nnvolume.restrict (Set.Ioc 0 T₀)) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ (hσ i k).ae_memLp]
      with ω hω i k
    simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hω i k T₀
  filter_upwards [hX_cont, ae_all_iff.mpr hb, hmem_sq] with ω hcX hbω hσlp
  have hpath_cont : Continuous (fun s : ℝ≥0 ↦ (r₀ + (s : ℝ), X s ω)) :=
    (continuous_const.add NNReal.continuous_coe).prodMk hcX
  have ht_cont : ContinuousOn (fun s : ℝ≥0 ↦ partialT F (r₀ + (s : ℝ)) (X s ω))
      (Set.Icc 0 T₀) :=
    hF.continuousOn_partialT.comp hpath_cont.continuousOn (hmaps_prod hcX)
  have ht_int : IntegrableOn (fun s : ℝ≥0 ↦ partialT F (r₀ + (s : ℝ)) (X s ω))
      (Set.Iic T₀) nnvolume :=
    (ht_cont.integrableOn_compact isCompact_Icc).mono_set
      (fun _ hs ↦ ⟨zero_le, hs⟩)
  have hdrift_int : IntegrableOn (fun s : ℝ≥0 ↦
      ∑ i : Fin d, partialX i F (r₀ + (s : ℝ)) (X s ω) * b s ω i) (Set.Iic T₀) nnvolume := by
    refine integrable_finsetSum Finset.univ fun i _ ↦ ?_
    have hi_cont : ContinuousOn (fun s : ℝ≥0 ↦ partialX i F (r₀ + (s : ℝ)) (X s ω))
        (Set.Icc 0 T₀) :=
      (hF.continuousOn_partialX i).comp hpath_cont.continuousOn (hmaps_prod hcX)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hi_cont
    have hsm : AEStronglyMeasurable (fun s : ℝ≥0 ↦ partialX i F (r₀ + (s : ℝ)) (X s ω))
        (nnvolume.restrict (Set.Iic T₀)) :=
      (hi_cont.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic
    exact ((hbω i).norm.const_mul C).mono'
      (show AEStronglyMeasurable (fun s : ℝ≥0 ↦ partialX i F (r₀ + (s : ℝ)) (X s ω) * b s ω i)
        (nnvolume.restrict (Set.Iic T₀)) from hsm.mul (hbω i).aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩) (abs_nonneg _))
  have hhess_int : IntegrableOn (fun s : ℝ≥0 ↦ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
      hessianX F (r₀ + (s : ℝ)) (X s ω) i j * ∑ k : Fin q, σ i k s ω * σ j k s ω)
      (Set.Iic T₀) nnvolume := by
    refine Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ ?_) _
    have hij_cont : ContinuousOn (fun s : ℝ≥0 ↦ hessianX F (r₀ + (s : ℝ)) (X s ω) i j)
        (Set.Icc 0 T₀) :=
      (hF.continuousOn_hessianX i j).comp hpath_cont.continuousOn (hmaps_prod hcX)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hij_cont
    have hprod_int : IntegrableOn (fun s : ℝ≥0 ↦ ∑ k : Fin q, σ i k s ω * σ j k s ω)
        (Set.Iic T₀) nnvolume := by
      rw [integrableOn_Iic_iff_Ioc_reg]
      exact integrable_finsetSum Finset.univ fun k _ ↦
        (hσlp i k).integrable_mul (hσlp j k)
    have hsm : AEStronglyMeasurable (fun s : ℝ≥0 ↦ hessianX F (r₀ + (s : ℝ)) (X s ω) i j)
        (nnvolume.restrict (Set.Iic T₀)) :=
      (hij_cont.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic
    exact (hprod_int.norm.const_mul C).mono'
      (show AEStronglyMeasurable (fun s : ℝ≥0 ↦
          hessianX F (r₀ + (s : ℝ)) (X s ω) i j * ∑ k : Fin q, σ i k s ω * σ j k s ω)
        (nnvolume.restrict (Set.Iic T₀)) from hsm.mul hprod_int.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (by simpa [Real.norm_eq_abs] using hC s ⟨zero_le, hs⟩) (abs_nonneg _))
  exact (ht_int.add hdrift_int).add hhess_int

end SpaceTimeRegularity

end Papers.arxiv_2506_20308

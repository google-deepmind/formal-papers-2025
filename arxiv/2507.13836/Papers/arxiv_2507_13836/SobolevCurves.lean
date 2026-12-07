module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Weigl, Ronny Bergmann, Anton Schiela,
   "Newton's method for nonlinear mappings into vector bundles Part II: Application to
   variational problems", arXiv:2507.13836, https://arxiv.org/abs/2507.13836v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.IntervalEmbedding
public import PaperLib.Analysis.Sobolev.OneDimensionalHigher
public import TauCeti.Analysis.Sobolev.W1p.Interval.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# One-Dimensional Vector-Valued Sobolev Curve Spaces `L²`, `H¹`, and `H²`

Canonical one-dimensional vector-valued Sobolev spaces `L2Curve T d = L²((0, T); ℝ^d)`,
`H1Curve T d = H¹((0, T); ℝ^d)`, and `H2Curve T d = H²((0, T); ℝ^d)` on bounded intervals
`(0, T)` (`0 < T`), built directly on `MeasureTheory.Lp`, `TauCeti.W1p`, `TauCeti.Wkp`, and
`PaperLib.Analysis.Sobolev`, for the Section 6 variational applications in Laura Weigl,
Ronny Bergmann, and Anton Schiela, *"Newton's method for nonlinear mappings into vector bundles
Part II: Application to Variational Problems"* (`arXiv:2507.13836v1`).

## Main declarations

- **`L²` curves**: `L2Curve`, `L2Curve.coordL`, `L2Curve.ofContinuousOn`, `L2Curve.ofContinuous`.
- **`H¹` curves**: `H1Curve`, `h1CurveValL`, `h1CurveVal`, `h1CurveExtVal`,
  `norm_h1CurveVal_le`, `h1CurveVelL`, `h1CurveVel`, `norm_h1CurveVelL_le`,
  `integral_norm_h1CurveVel_sq_le`, `integral_norm_h1CurveVel_mul_le`,
  `ae_hasDerivAt_h1CurveExtVal`, `exists_h1Curve_of_primitive`, `h1CurveOfContDiffOn`,
  `h1CurveOfContDiff`, `tangentH1CurveSubmodule`, `TangentH1Curve`,
  `tangentH1Curve_deriv_ae_eq`.
- **`H²` curves**: `H2Curve`, `h2ToH1L`, `h2CurveVal`, `h2CurveExtVal`, `h2CurveDerivH1L`,
  `h2CurveDerivVal`, `h2CurveDerivExtVal`, `h2CurveSecondDerivL`, `h2CurveSecondDeriv`,
  `hasDerivAt_h2CurveExtVal`, `ae_hasDerivAt_h2CurveDerivExtVal`,
  `exists_h2Curve_of_contDiff`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace Papers.arxiv_2507_13836

/-! ### Auxiliary measure-theoretic helpers on `(0, T)` -/

section Helpers

private lemma intervalIntegrable_of_memLp_Ioo {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} (hT : 0 ≤ T) {f : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    IntervalIntegrable f volume 0 T := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
  have h1 : IntegrableOn f (Ioo (0 : ℝ) T) := hf.integrable one_le_two
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact h1.congr_set_ae Ioo_ae_eq_Ioc.symm

private lemma memLp_Ioo_of_continuousOn_uIcc {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {f : ℝ → E} (hf : ContinuousOn f (Set.uIcc 0 T)) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hf
  have hsub : Ioo (0 : ℝ) T ⊆ Set.uIcc 0 T := fun t ht ↦
    Set.Icc_subset_uIcc ⟨ht.1.le, ht.2.le⟩
  exact MemLp.of_bound ((hf.mono hsub).aestronglyMeasurable measurableSet_Ioo) C
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ hC t (hsub ht))

private lemma intervalIntegral_eq_setIntegral_Ioo {T : ℝ} (hT : 0 ≤ T) (f : ℝ → ℝ) :
    ∫ t in (0 : ℝ)..T, f t = ∫ t in Ioo (0 : ℝ) T, f t := by
  rw [intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private lemma intervalIntegral_norm_mul_le_of_memLp {T : ℝ} (hT : 0 ≤ T) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    ∫ t in (0 : ℝ)..T, |f t * g t| ≤
      Real.sqrt (∫ t in (0 : ℝ)..T, f t ^ 2) * Real.sqrt (∫ t in (0 : ℝ)..T, g t ^ 2) := by
  rw [intervalIntegral_eq_setIntegral_Ioo hT, intervalIntegral_eq_setIntegral_Ioo hT,
    intervalIntegral_eq_setIntegral_Ioo hT]
  have hf_int : Integrable (fun t ↦ f t ^ 2) (volume.restrict (Ioo (0 : ℝ) T)) :=
    (hf.integrable_mul hf).congr (Eventually.of_forall fun t ↦ by dsimp; ring)
  have hg_int : Integrable (fun t ↦ g t ^ 2) (volume.restrict (Ioo (0 : ℝ) T)) :=
    (hg.integrable_mul hg).congr (Eventually.of_forall fun t ↦ by dsimp; ring)
  have hfg_int : Integrable (fun t ↦ |f t * g t|) (volume.restrict (Ioo (0 : ℝ) T)) :=
    (hf.integrable_mul hg).abs
  let a : ℝ := Real.sqrt (∫ t in Ioo (0 : ℝ) T, f t ^ 2)
  let b : ℝ := Real.sqrt (∫ t in Ioo (0 : ℝ) T, g t ^ 2)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  by_cases ha : a = 0
  · have hf0 : ∫ t in Ioo (0 : ℝ) T, f t ^ 2 = 0 := by
      have h0 : 0 ≤ ∫ t in Ioo (0 : ℝ) T, f t ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      have := congrArg (· ^ 2) ha
      simpa only [a, Real.sq_sqrt h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        using this
    have hae : (fun t ↦ f t ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
        hf_int).mp hf0
    have hfae : (fun t ↦ |f t * g t|) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] fun _ ↦ 0 := by
      filter_upwards [hae] with t ht
      have hft : f t = 0 := sq_eq_zero_iff.mp ht
      simp [hft]
    rw [integral_congr_ae hfae, integral_zero]
    exact mul_nonneg ha0 hb0
  · by_cases hb : b = 0
    · have hg0 : ∫ t in Ioo (0 : ℝ) T, g t ^ 2 = 0 := by
        have h0 : 0 ≤ ∫ t in Ioo (0 : ℝ) T, g t ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
        have := congrArg (· ^ 2) hb
        simpa only [b, Real.sq_sqrt h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
          using this
      have hae : (fun t ↦ g t ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
          hg_int).mp hg0
      have hgae : (fun t ↦ |f t * g t|) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] fun _ ↦ 0 := by
        filter_upwards [hae] with t ht
        have hgt : g t = 0 := sq_eq_zero_iff.mp ht
        simp [hgt]
      rw [integral_congr_ae hgae, integral_zero]
      exact mul_nonneg ha0 hb0
    · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
      have hb_pos : 0 < b := lt_of_le_of_ne hb0 (Ne.symm hb)
      have hf_div : Integrable (fun t ↦ (f t / a) ^ 2) (volume.restrict (Ioo (0 : ℝ) T)) :=
        (hf_int.div_const (a ^ 2)).congr (Eventually.of_forall fun t ↦ (div_pow (f t) a 2).symm)
      have hg_div : Integrable (fun t ↦ (g t / b) ^ 2) (volume.restrict (Ioo (0 : ℝ) T)) :=
        (hg_int.div_const (b ^ 2)).congr (Eventually.of_forall fun t ↦ (div_pow (g t) b 2).symm)
      have hpt : ∀ t, 2 * (|f t * g t| / (a * b)) ≤ (f t / a) ^ 2 + (g t / b) ^ 2 := fun t ↦ by
        have h0 : 0 ≤ (|f t| / a - |g t| / b) ^ 2 := sq_nonneg _
        have hdiv : |f t * g t| / (a * b) = (|f t| / a) * (|g t| / b) := by
          rw [abs_mul]; ring
        rw [hdiv]
        have hsqf : (|f t| / a) ^ 2 = (f t / a) ^ 2 := by rw [div_pow, sq_abs, div_pow]
        have hsqg : (|g t| / b) ^ 2 = (g t / b) ^ 2 := by rw [div_pow, sq_abs, div_pow]
        linarith [h0, hsqf, hsqg]
      have hInt : ∫ t in Ioo (0 : ℝ) T, 2 * (|f t * g t| / (a * b)) ≤
          ∫ t in Ioo (0 : ℝ) T, ((f t / a) ^ 2 + (g t / b) ^ 2) :=
        integral_mono ((hfg_int.div_const (a * b)).const_mul 2) (hf_div.add hg_div) hpt
      have hL : ∫ t in Ioo (0 : ℝ) T, 2 * (|f t * g t| / (a * b)) =
          2 * ((∫ t in Ioo (0 : ℝ) T, |f t * g t|) / (a * b)) := by
        rw [integral_const_mul, integral_div]
      have hR : ∫ t in Ioo (0 : ℝ) T, ((f t / a) ^ 2 + (g t / b) ^ 2) = 2 := by
        have hf1 : ∫ t in Ioo (0 : ℝ) T, (f t / a) ^ 2 =
            (∫ t in Ioo (0 : ℝ) T, f t ^ 2) / a ^ 2 := by
          simp_rw [div_pow]; exact integral_div _ _
        have hg1 : ∫ t in Ioo (0 : ℝ) T, (g t / b) ^ 2 =
            (∫ t in Ioo (0 : ℝ) T, g t ^ 2) / b ^ 2 := by
          simp_rw [div_pow]; exact integral_div _ _
        have hf_nonneg : 0 ≤ ∫ t in Ioo (0 : ℝ) T, f t ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
        have hg_nonneg : 0 ≤ ∫ t in Ioo (0 : ℝ) T, g t ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
        have ha2 : a ^ 2 = ∫ t in Ioo (0 : ℝ) T, f t ^ 2 := Real.sq_sqrt hf_nonneg
        have hb2 : b ^ 2 = ∫ t in Ioo (0 : ℝ) T, g t ^ 2 := Real.sq_sqrt hg_nonneg
        rw [integral_add hf_div hg_div, hf1, hg1, ← ha2, ← hb2,
          div_self (pow_ne_zero 2 ha), div_self (pow_ne_zero 2 hb)]
        norm_num
      rw [hL, hR] at hInt
      have hab_pos : 0 < a * b := mul_pos ha_pos hb_pos
      have hdiv1 : (∫ t in Ioo (0 : ℝ) T, |f t * g t|) / (a * b) ≤ 1 := by linarith
      exact (div_le_one hab_pos).mp hdiv1

end Helpers

/-! ### `L²((0, T); ℝ^d)` curve space -/

section L2Curves

/-- The Hilbert space `L²((0, T); ℝ^d)` of square-integrable curves on `(0, T)`. -/
abbrev L2Curve (T : ℝ) (d : ℕ) :=
  Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo (0 : ℝ) T))

private def singleCoordCLM (d : ℕ) (i : Fin d) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))

private lemma singleCoordCLM_apply (d : ℕ) (i : Fin d) (a : ℝ) (k : Fin d) :
    singleCoordCLM d i a k = if k = i then a else 0 := by
  simp [singleCoordCLM, PiLp.single_apply]

private def projCoordCLM (d : ℕ) (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i

/-- Continuous linear map extracting the `i`-th scalar `L²(0, T)` component of `u : L2Curve T d`. -/
def L2Curve.coordL {T : ℝ} {d : ℕ} (i : Fin d) :
    L2Curve T d →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
  (projCoordCLM d i).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T))

/-- Almost everywhere on `(0, T)`, `(L2Curve.coordL i u) t = u t i`. -/
theorem L2Curve.coordL_ae {T : ℝ} {d : ℕ} (i : Fin d) (u : L2Curve T d) :
    (L2Curve.coordL i u : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] fun t ↦ u t i :=
  ContinuousLinearMap.coeFn_compLpL _ u

/-- Construct an `L2Curve T d` element from a function continuous on `Set.uIcc 0 T`. -/
def L2Curve.ofContinuousOn (T : ℝ) {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f (Set.uIcc 0 T)) : L2Curve T d :=
  (memLp_Ioo_of_continuousOn_uIcc hf).toLp f

/-- `L2Curve.ofContinuousOn T hf` agrees almost everywhere on `(0, T)` with `f`. -/
theorem L2Curve.coe_ofContinuousOn (T : ℝ) {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f (Set.uIcc 0 T)) :
    (L2Curve.ofContinuousOn T hf : ℝ → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) T)] f :=
  MemLp.coeFn_toLp _

/-- Construct an `L2Curve T d` element from a continuous curve. -/
def L2Curve.ofContinuous (T : ℝ) {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : Continuous f) :
    L2Curve T d :=
  L2Curve.ofContinuousOn T hf.continuousOn

/-- `L2Curve.ofContinuous T hf` agrees almost everywhere on `(0, T)` with `f`. -/
theorem L2Curve.coe_ofContinuous (T : ℝ) {d : ℕ} {f : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) :
    (L2Curve.ofContinuous T hf : ℝ → EuclideanSpace ℝ (Fin d)) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) T)] f :=
  L2Curve.coe_ofContinuousOn T hf.continuousOn

/-- `u : L2Curve T d` is `IntervalIntegrable` on `0..T` for `0 ≤ T`. -/
theorem L2Curve.intervalIntegrable {T : ℝ} (hT : 0 ≤ T) {d : ℕ} (u : L2Curve T d) :
    IntervalIntegrable (u : ℝ → EuclideanSpace ℝ (Fin d)) volume 0 T :=
  intervalIntegrable_of_memLp_Ioo hT (Lp.memLp u)

/-- `‖u ·‖ ^ 2` is `IntervalIntegrable` on `0..T` for `0 ≤ T` and `u : L2Curve T d`. -/
theorem L2Curve.intervalIntegrable_norm_sq {T : ℝ} (hT : 0 ≤ T) {d : ℕ} (u : L2Curve T d) :
    IntervalIntegrable (fun t ↦ ‖u t‖ ^ 2) volume 0 T := by
  have hu : MemLp (u : ℝ → EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    Lp.memLp u
  have hint : IntegrableOn (fun t ↦ ‖u t‖ ^ 2) (Ioo (0 : ℝ) T) volume :=
    (hu.norm.integrable_mul hu.norm).congr (Eventually.of_forall fun t ↦ by dsimp; ring)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact hint.congr_set_ae Ioo_ae_eq_Ioc.symm

end L2Curves

/-! ### `H¹((0, T); ℝ^d)` curve space -/

section H1Curves

/-- The Hilbert Sobolev space `H¹((0, T); ℝ^d)` represented as
`WithLp 2 (Fin d → W^{1,2}(0, T))`. -/
abbrev H1Curve (T : ℝ) (d : ℕ) :=
  WithLp 2 (Fin d → TauCeti.W1p (volume : Measure ℝ) ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ 2)

private lemma h1Curve_norm_sq {T : ℝ} {d : ℕ} (u : H1Curve T d) :
    ‖u‖ ^ 2 = ∑ i : Fin d, ‖u.ofLp i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]

/-- Continuous linear map taking `u : H1Curve T d` (`0 < T`) to its unique continuous
representative in `C(Set.Icc 0 T, EuclideanSpace ℝ (Fin d))`. -/
def h1CurveValL {T : ℝ} (hT : 0 < T) (d : ℕ) :
    H1Curve T d →L[ℝ] C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨fun t ↦ WithLp.toLp 2 (fun i ↦ TauCeti.W1p.intervalRepresentativeL hT (u.ofLp i) t),
          ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap).continuous.comp
            (continuous_pi fun i ↦
              (TauCeti.W1p.intervalRepresentativeL hT (u.ofLp i)).continuous)⟩
      map_add' := fun u v ↦ by
        ext t i
        change TauCeti.W1p.intervalRepresentativeL hT ((u + v).ofLp i) t =
          TauCeti.W1p.intervalRepresentativeL hT (u.ofLp i) t +
            TauCeti.W1p.intervalRepresentativeL hT (v.ofLp i) t
        simp only [PiLp.add_apply, map_add, ContinuousMap.add_apply]
      map_smul' := fun c u ↦ by
        ext t i
        change TauCeti.W1p.intervalRepresentativeL hT ((c • u).ofLp i) t =
          c • TauCeti.W1p.intervalRepresentativeL hT (u.ofLp i) t
        simp only [PiLp.smul_apply, map_smul, ContinuousMap.smul_apply] }
    (TauCeti.sobolevIntervalConst T)
    (fun u ↦ by
      have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
      rw [ContinuousMap.norm_le _ (mul_nonneg (TauCeti.sobolevIntervalConst_nonneg T)
        (norm_nonneg u))]
      intro t
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (TauCeti.sobolevIntervalConst_nonneg T)
        (norm_nonneg u))).mp ?_
      have hsum := TauCeti.W1p.sum_intervalRepresentativeL_sq_le_sobolevIntervalConst_sq hT
        u.ofLp t
      rw [sub_zero] at hsum
      have hn : ‖WithLp.toLp 2 (fun i ↦ TauCeti.W1p.intervalRepresentativeL hT (u.ofLp i) t)‖ ^ 2 =
          ∑ i : Fin d, TauCeti.W1p.intervalRepresentativeL hT (u.ofLp i) t ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs]
      have hvec : TauCeti.W1p.vecH1NormSq u.ofLp = ‖u‖ ^ 2 := by
        rw [TauCeti.W1p.vecH1NormSq_def, h1Curve_norm_sq]
      rw [hvec, ← hn] at hsum
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousMap.coe_mk]
      exact hsum.trans_eq (by rw [mul_pow]))

theorem norm_h1CurveValL_le {T : ℝ} (hT : 0 < T) (d : ℕ) :
    ‖h1CurveValL hT d‖ ≤ TauCeti.sobolevIntervalConst T :=
  LinearMap.mkContinuous_norm_le _ (TauCeti.sobolevIntervalConst_nonneg T) _

/-- Continuous representative `u|_{[0, T]} : C(Set.Icc 0 T, EuclideanSpace ℝ (Fin d))` of
`u : H1Curve T d` for `0 < T`. -/
def h1CurveVal {T : ℝ} (hT : 0 < T) {d : ℕ} (u : H1Curve T d) :
    C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) :=
  h1CurveValL hT d u

@[simp]
theorem h1CurveVal_apply {T : ℝ} (hT : 0 < T) {d : ℕ} (u : H1Curve T d)
    (t : Set.Icc (0 : ℝ) T) (i : Fin d) :
    h1CurveVal hT u t i = TauCeti.W1p.intervalRepresentativeL hT (u.ofLp i) t := by
  simp [h1CurveVal, h1CurveValL]
  rfl

@[simp]
theorem h1CurveVal_zero {T : ℝ} (hT : 0 < T) {d : ℕ} :
    h1CurveVal hT (0 : H1Curve T d) = 0 :=
  map_zero (h1CurveValL hT d)

@[simp]
theorem h1CurveVal_add {T : ℝ} (hT : 0 < T) {d : ℕ} (u v : H1Curve T d) :
    h1CurveVal hT (u + v) = h1CurveVal hT u + h1CurveVal hT v :=
  map_add (h1CurveValL hT d) u v

@[simp]
theorem h1CurveVal_sub {T : ℝ} (hT : 0 < T) {d : ℕ} (u v : H1Curve T d) :
    h1CurveVal hT (u - v) = h1CurveVal hT u - h1CurveVal hT v :=
  map_sub (h1CurveValL hT d) u v

@[simp]
theorem h1CurveVal_smul {T : ℝ} (hT : 0 < T) {d : ℕ} (c : ℝ) (u : H1Curve T d) :
    h1CurveVal hT (c • u) = c • h1CurveVal hT u :=
  map_smul (h1CurveValL hT d) c u

/-- Explicit `H¹(0, T) ↪ C([0, T])` pointwise Sobolev bound `‖h1CurveVal hT u t‖ ≤
sobolevIntervalConst T * ‖u‖`. -/
theorem norm_h1CurveVal_le {T : ℝ} (hT : 0 < T) {d : ℕ} (u : H1Curve T d)
    (t : Set.Icc (0 : ℝ) T) :
    ‖h1CurveVal hT u t‖ ≤ TauCeti.sobolevIntervalConst T * ‖u‖ := by
  have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact ((h1CurveVal hT u).norm_coe_le_norm t).trans
    (((h1CurveValL hT d).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (norm_h1CurveValL_le hT d) (norm_nonneg u)))

/-- Constant-extension representative `ℝ → EuclideanSpace ℝ (Fin d)` of `u : H1Curve T d`,
obtained by projecting `t : ℝ` onto `Set.Icc 0 T`. -/
def h1CurveExtVal {T : ℝ} (hT : 0 < T) {d : ℕ} (u : H1Curve T d) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  h1CurveVal hT u (Set.projIcc 0 T hT.le t)

@[simp]
theorem h1CurveExtVal_of_mem {T : ℝ} (hT : 0 < T) {d : ℕ} (u : H1Curve T d) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) T) :
    h1CurveExtVal hT u t = h1CurveVal hT u ⟨t, ht⟩ := by
  simp [h1CurveExtVal, Set.projIcc_of_mem hT.le ht]

@[simp]
theorem h1CurveExtVal_zero {T : ℝ} (hT : 0 < T) {d : ℕ} (t : ℝ) :
    h1CurveExtVal hT (0 : H1Curve T d) t = 0 := by
  simp [h1CurveExtVal]

@[simp]
theorem h1CurveExtVal_add {T : ℝ} (hT : 0 < T) {d : ℕ} (u v : H1Curve T d) (t : ℝ) :
    h1CurveExtVal hT (u + v) t = h1CurveExtVal hT u t + h1CurveExtVal hT v t := by
  simp [h1CurveExtVal]

@[simp]
theorem h1CurveExtVal_sub {T : ℝ} (hT : 0 < T) {d : ℕ} (u v : H1Curve T d) (t : ℝ) :
    h1CurveExtVal hT (u - v) t = h1CurveExtVal hT u t - h1CurveExtVal hT v t := by
  simp [h1CurveExtVal]

@[simp]
theorem h1CurveExtVal_smul {T : ℝ} (hT : 0 < T) {d : ℕ} (c : ℝ) (u : H1Curve T d) (t : ℝ) :
    h1CurveExtVal hT (c • u) t = c • h1CurveExtVal hT u t := by
  simp [h1CurveExtVal]

/-- Continuity of `h1CurveExtVal hT u` on all of `ℝ`. -/
theorem continuous_h1CurveExtVal {T : ℝ} (hT : 0 < T) {d : ℕ} (u : H1Curve T d) :
    Continuous (h1CurveExtVal hT u) :=
  (h1CurveVal hT u).continuous.comp continuous_projIcc

/-- Pointwise Sobolev bound for `h1CurveExtVal hT u` at every `t : ℝ`. -/
theorem norm_h1CurveExtVal_le {T : ℝ} (hT : 0 < T) {d : ℕ} (u : H1Curve T d) (t : ℝ) :
    ‖h1CurveExtVal hT u t‖ ≤ TauCeti.sobolevIntervalConst T * ‖u‖ :=
  norm_h1CurveVal_le hT u (Set.projIcc 0 T hT.le t)

/-- Continuous linear weak derivative operator `H1Curve T d →L[ℝ] L2Curve T d`. -/
def h1CurveVelL (T : ℝ) (d : ℕ) : H1Curve T d →L[ℝ] L2Curve T d :=
  ∑ i : Fin d,
    ((singleCoordCLM d i).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T))).comp
      (TauCeti.W1p.gradientL.comp
        (PiLp.proj (p := 2) (𝕜 := ℝ)
          (β := fun _ : Fin d ↦
            TauCeti.W1p (volume : Measure ℝ) ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ 2) i))

/-- Weak velocity representative `h1CurveVel u : ℝ → EuclideanSpace ℝ (Fin d)` of
`u : H1Curve T d`. -/
def h1CurveVel {T : ℝ} {d : ℕ} (u : H1Curve T d) : ℝ → EuclideanSpace ℝ (Fin d) :=
  (h1CurveVelL T d u : ℝ → EuclideanSpace ℝ (Fin d))

/-- Almost everywhere on `(0, T)`, the `i`-th component of `h1CurveVel u` equals
`W1p.gradient (u.ofLp i) ·`. -/
theorem h1CurveVel_ae_eq {T : ℝ} {d : ℕ} (u : H1Curve T d) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ∀ i : Fin d, h1CurveVel u t i = TauCeti.W1p.gradient (u.ofLp i) t := by
  have hsum : (h1CurveVelL T d u : ℝ → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      ∑ i : Fin d, ((singleCoordCLM d i).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T))
        (TauCeti.W1p.gradient (u.ofLp i)) : ℝ → EuclideanSpace ℝ (Fin d)) := by
    dsimp only [h1CurveVelL]
    rw [FunLike.coe_sum]
    simp only [Finset.sum_apply, ContinuousLinearMap.coe_comp, Function.comp_apply]
    have hrec : ∀ (s : Finset (Fin d)) (f : Fin d → L2Curve T d),
        ((∑ i ∈ s, f i : L2Curve T d) : ℝ → EuclideanSpace ℝ (Fin d)) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) T)]
          ∑ i ∈ s, (f i : ℝ → EuclideanSpace ℝ (Fin d)) := by
      intro s f
      induction s using Finset.induction_on with
      | empty =>
        simpa using Lp.coeFn_zero (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ioo (0 : ℝ) T))
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (Lp.coeFn_add _ _).trans (EventuallyEq.add (EventuallyEq.rfl) ih)
    simpa only [PiLp.proj_apply, TauCeti.W1p.gradientL_apply] using hrec Finset.univ (fun i ↦
      (singleCoordCLM d i).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T))
        (TauCeti.W1p.gradient (u.ofLp i)))
  have hcoord : ∀ i : Fin d,
      ((singleCoordCLM d i).compLpL 2 (volume.restrict (Ioo (0 : ℝ) T))
        (TauCeti.W1p.gradient (u.ofLp i)) : ℝ → EuclideanSpace ℝ (Fin d)) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) T)]
        fun t ↦ singleCoordCLM d i (TauCeti.W1p.gradient (u.ofLp i) t) :=
    fun i ↦ ContinuousLinearMap.coeFn_compLpL (p := 2)
      (μ := volume.restrict (Ioo (0 : ℝ) T)) (singleCoordCLM d i)
      (TauCeti.W1p.gradient (u.ofLp i))
  rw [EventuallyEq] at hsum
  have hAll := (eventually_all.mpr hcoord).and hsum
  filter_upwards [hAll] with t ⟨htc, hts⟩ i
  change h1CurveVelL T d u t i = _
  rw [hts]
  simp only [Finset.sum_apply]
  change (projCoordCLM d i) (∑ j : Fin d, _) = _
  rw [map_sum]
  trans ∑ j : Fin d, singleCoordCLM d j (TauCeti.W1p.gradient (u.ofLp j) t) i
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ (projCoordCLM d i) v) (htc j)
  · simp [singleCoordCLM_apply]

theorem h1CurveVel_zero {T : ℝ} {d : ℕ} :
    h1CurveVel (0 : H1Curve T d) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] 0 := by
  change (h1CurveVelL T d 0 : ℝ → EuclideanSpace ℝ (Fin d)) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] 0
  rw [map_zero]
  exact Lp.coeFn_zero _ 2 _

theorem h1CurveVel_add {T : ℝ} {d : ℕ} (u v : H1Curve T d) :
    h1CurveVel (u + v) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ h1CurveVel u t + h1CurveVel v t := by
  change (h1CurveVelL T d (u + v) : ℝ → EuclideanSpace ℝ (Fin d)) =ᵐ[
    volume.restrict (Ioo (0 : ℝ) T)] _
  rw [map_add]
  exact Lp.coeFn_add _ _

theorem h1CurveVel_sub {T : ℝ} {d : ℕ} (u v : H1Curve T d) :
    h1CurveVel (u - v) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ h1CurveVel u t - h1CurveVel v t := by
  change (h1CurveVelL T d (u - v) : ℝ → EuclideanSpace ℝ (Fin d)) =ᵐ[
    volume.restrict (Ioo (0 : ℝ) T)] _
  rw [map_sub]
  exact Lp.coeFn_sub _ _

theorem h1CurveVel_smul {T : ℝ} {d : ℕ} (c : ℝ) (u : H1Curve T d) :
    h1CurveVel (c • u) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] fun t ↦ c • h1CurveVel u t := by
  change (h1CurveVelL T d (c • u) : ℝ → EuclideanSpace ℝ (Fin d)) =ᵐ[
    volume.restrict (Ioo (0 : ℝ) T)] _
  rw [map_smul]
  exact Lp.coeFn_smul _ _

/-- The `L²((0, T); ℝ^d)` norm of `h1CurveVelL T d u` is at most `‖u‖`. -/
theorem norm_h1CurveVelL_le {T : ℝ} {d : ℕ} (u : H1Curve T d) :
    ‖h1CurveVelL T d u‖ ≤ ‖u‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hnorm_sq : ‖h1CurveVelL T d u‖ ^ 2 = ∫ t in Ioo (0 : ℝ) T, ‖h1CurveVel u t‖ ^ 2 :=
    (MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (h1CurveVelL T d u)).symm
  have hpt : (fun t ↦ ‖h1CurveVel u t‖ ^ 2) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)]
      fun t ↦ ∑ i : Fin d, (TauCeti.W1p.gradient (u.ofLp i) t) ^ 2 := by
    filter_upwards [h1CurveVel_ae_eq u] with t ht
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ht i, Real.norm_eq_abs, sq_abs]
  have hint : ∀ i : Fin d,
      Integrable (fun t ↦ (TauCeti.W1p.gradient (u.ofLp i) t) ^ 2)
        (volume.restrict (Ioo (0 : ℝ) T)) := fun i ↦ by
    have hg : MemLp (TauCeti.W1p.gradient (u.ofLp i) : ℝ → ℝ) 2
        (volume.restrict (Ioo (0 : ℝ) T)) :=
      Lp.memLp (TauCeti.W1p.gradient (u.ofLp i))
    exact (hg.integrable_mul hg).congr (Eventually.of_forall fun t ↦ by dsimp; ring)
  rw [hnorm_sq, integral_congr_ae hpt, integral_finsetSum _ fun i _ ↦ hint i, h1Curve_norm_sq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : ∫ t in Ioo (0 : ℝ) T, (TauCeti.W1p.gradient (u.ofLp i) t) ^ 2 =
      ‖TauCeti.W1p.gradient (u.ofLp i)‖ ^ 2 := by
    simpa only [TopologicalSpace.Opens.coe_mk, Real.norm_eq_abs, sq_abs] using
      MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (TauCeti.W1p.gradient (u.ofLp i))
  rw [hle]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (TauCeti.W1p.norm_gradient_le (u.ofLp i))

/-- Squared `L²(0, T)` norm of `h1CurveVel u` is bounded by `‖u‖ ^ 2` for `0 ≤ T`. -/
theorem integral_norm_h1CurveVel_sq_le {T : ℝ} (hT : 0 ≤ T) {d : ℕ} (u : H1Curve T d) :
    ∫ t in (0 : ℝ)..T, ‖h1CurveVel u t‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [intervalIntegral_eq_setIntegral_Ioo hT]
  have hnorm_sq : ‖h1CurveVelL T d u‖ ^ 2 = ∫ t in Ioo (0 : ℝ) T, ‖h1CurveVel u t‖ ^ 2 :=
    (MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (h1CurveVelL T d u)).symm
  rw [← hnorm_sq]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_h1CurveVelL_le u)

/-- `L²` Cauchy–Schwarz bound `∫₀ᵀ ‖h1CurveVel u t‖ * ‖h1CurveVel v t‖ dt ≤ ‖u‖ * ‖v‖`
for `0 ≤ T`. -/
theorem integral_norm_h1CurveVel_mul_le {T : ℝ} (hT : 0 ≤ T) {d : ℕ} (u v : H1Curve T d) :
    ∫ t in (0 : ℝ)..T, ‖h1CurveVel u t‖ * ‖h1CurveVel v t‖ ≤ ‖u‖ * ‖v‖ := by
  have hu : MemLp (fun t ↦ ‖h1CurveVel u t‖) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    (Lp.memLp (h1CurveVelL T d u)).norm
  have hv : MemLp (fun t ↦ ‖h1CurveVel v t‖) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    (Lp.memLp (h1CurveVelL T d v)).norm
  have hcs := intervalIntegral_norm_mul_le_of_memLp hT hu hv
  have habs : (fun t ↦ |‖h1CurveVel u t‖ * ‖h1CurveVel v t‖|) =
      fun t ↦ ‖h1CurveVel u t‖ * ‖h1CurveVel v t‖ := by
    ext t; exact abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [habs] at hcs
  have h1 : Real.sqrt (∫ t in (0 : ℝ)..T, ‖h1CurveVel u t‖ ^ 2) ≤ ‖u‖ :=
    Real.sqrt_le_iff.mpr ⟨norm_nonneg u, integral_norm_h1CurveVel_sq_le hT u⟩
  have h2 : Real.sqrt (∫ t in (0 : ℝ)..T, ‖h1CurveVel v t‖ ^ 2) ≤ ‖v‖ :=
    Real.sqrt_le_iff.mpr ⟨norm_nonneg v, integral_norm_h1CurveVel_sq_le hT v⟩
  exact hcs.trans (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg u))

/-- `h1CurveVel u` belongs to `L²((0, T); ℝ^d)`. -/
theorem memLp_h1CurveVel {T : ℝ} {d : ℕ} (u : H1Curve T d) :
    MemLp (h1CurveVel u) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
  Lp.memLp (h1CurveVelL T d u)

/-- `h1CurveVel u` is `IntervalIntegrable` on `0..T` for `0 ≤ T`. -/
theorem intervalIntegrable_h1CurveVel {T : ℝ} (hT : 0 ≤ T) {d : ℕ} (u : H1Curve T d) :
    IntervalIntegrable (h1CurveVel u) volume 0 T :=
  L2Curve.intervalIntegrable hT (h1CurveVelL T d u)

/-- `‖h1CurveVel u ·‖ ^ 2` is `IntervalIntegrable` on `0..T` for `0 ≤ T`. -/
theorem intervalIntegrable_norm_h1CurveVel_sq {T : ℝ} (hT : 0 ≤ T) {d : ℕ} (u : H1Curve T d) :
    IntervalIntegrable (fun t ↦ ‖h1CurveVel u t‖ ^ 2) volume 0 T :=
  L2Curve.intervalIntegrable_norm_sq hT (h1CurveVelL T d u)

private def toLpCLM (d : ℕ) : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearMap

private lemma h1CurveExtVal_eq_toLpCLM {T : ℝ} (hT : 0 < T) {d : ℕ} (u : H1Curve T d) :
    h1CurveExtVal hT u = ⇑(toLpCLM d) ∘ fun s i ↦
      TauCeti.W1p.intervalRepresentativeL hT (u.ofLp i) (projIcc 0 T hT.le s) := by
  ext s i
  simp [h1CurveExtVal, h1CurveVal, h1CurveValL, toLpCLM]
  rfl

/-- Almost everywhere on `(0, T)`, `h1CurveExtVal hT u` has classical derivative
`h1CurveVel u t`. -/
theorem ae_hasDerivAt_h1CurveExtVal {T : ℝ} (hT : 0 < T) {d : ℕ} (u : H1Curve T d) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), HasDerivAt (h1CurveExtVal hT u) (h1CurveVel u t) t := by
  have hcomp : ∀ i : Fin d,
      ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
        HasDerivAt
          (fun s ↦ TauCeti.W1p.intervalRepresentativeL hT (u.ofLp i) (projIcc 0 T hT.le s))
          (TauCeti.W1p.gradient (u.ofLp i) t) t := fun i ↦ by
    have hae := ae_restrict_of_ae (μ := volume) (s := Ioo (0 : ℝ) T)
      (TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL hT (u.ofLp i))
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with t ht htmem
    exact ht (by rw [Set.uIoc_of_le hT.le]; exact Ioo_subset_Ioc_self htmem)
  have hAll := (eventually_all.mpr hcomp).and (h1CurveVel_ae_eq u)
  filter_upwards [hAll] with t ⟨htd, htv⟩
  have hpi : HasDerivAt
      (fun s i ↦ TauCeti.W1p.intervalRepresentativeL hT (u.ofLp i) (projIcc 0 T hT.le s))
      (fun i ↦ h1CurveVel u t i) t := by
    rw [hasDerivAt_pi]
    intro i
    simpa only [htv i] using htd i
  have hres := (toLpCLM d).hasFDerivAt.comp_hasDerivAt t hpi
  rw [← h1CurveExtVal_eq_toLpCLM hT u] at hres
  exact hres

/-- Fundamental theorem of calculus for `h1CurveExtVal hT u` between any two points of `[0, T]`. -/
theorem h1CurveExtVal_sub_eq_integral {T : ℝ} (hT : 0 < T) {d : ℕ} (u : H1Curve T d)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc (0 : ℝ) T) :
    h1CurveExtVal hT u t - h1CurveExtVal hT u s = ∫ r in s..t, h1CurveVel u r := by
  have hIcc_ae : ∀ᵐ r ∂volume, r ∈ Set.Icc (0 : ℝ) T →
      ∀ i : Fin d, h1CurveVel u r i = TauCeti.W1p.gradient (u.ofLp i) r := by
    have h1 := (ae_restrict_iff' measurableSet_Ioo).mp (h1CurveVel_ae_eq u)
    have hm : volume ({0, T} : Set ℝ) = 0 := (Set.toFinite ({0, T} : Set ℝ)).measure_zero volume
    have h2 : ∀ᵐ r ∂volume, r ∉ ({0, T} : Set ℝ) := compl_mem_ae_iff.mpr hm
    filter_upwards [h1, h2] with r hr hne hrIcc
    by_cases h0 : r = 0
    · exact False.elim (hne (Or.inl h0))
    · by_cases hT' : r = T
      · exact False.elim (hne (Or.inr hT'))
      · exact hr ⟨lt_of_le_of_ne hrIcc.1 (Ne.symm h0), lt_of_le_of_ne hrIcc.2 hT'⟩
  have hsubIoc : Set.uIoc s t ⊆ Set.Icc (0 : ℝ) T := fun x hx ↦
    Set.uIcc_subset_Icc hs ht (Set.uIoc_subset_uIcc hx)
  have hcoord : ∀ i : Fin d,
      h1CurveExtVal hT u t i - h1CurveExtVal hT u s i = ∫ r in s..t, h1CurveVel u r i := fun i ↦ by
    have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub hT (u.ofLp i)
      ⟨s, hs⟩ ⟨t, ht⟩
    have heq1 : h1CurveExtVal hT u t i =
        TauCeti.W1p.intervalRepresentativeL hT (u.ofLp i) ⟨t, ht⟩ := by
      simp [h1CurveExtVal_of_mem hT u ht]
    have heq2 : h1CurveExtVal hT u s i =
        TauCeti.W1p.intervalRepresentativeL hT (u.ofLp i) ⟨s, hs⟩ := by
      simp [h1CurveExtVal_of_mem hT u hs]
    rw [heq1, heq2, ← hftc]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hIcc_ae] with r hr hmem
    exact (hr (hsubIoc hmem) i).symm
  ext i
  have hint : IntervalIntegrable (h1CurveVel u) volume s t := by
    refine (intervalIntegrable_h1CurveVel hT.le u).mono_set ?_
    rw [Set.uIcc_of_le hT.le]
    exact Set.uIcc_subset_Icc hs ht
  rw [PiLp.sub_apply, hcoord i]
  exact (projCoordCLM d i).intervalIntegral_comp_comm hint

/-- Construct `u : H1Curve T d` from a primitive `f t = f 0 + ∫ s in 0..t, g s` on `[0, T]`
with `g ∈ L²((0, T); ℝ^d)`. -/
theorem exists_h1Curve_of_primitive {T : ℝ} (hT : 0 < T) {d : ℕ}
    {f g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hftc : ∀ t ∈ Set.Icc (0 : ℝ) T, f t = f 0 + ∫ s in (0 : ℝ)..t, g s) :
    ∃ u : H1Curve T d,
      (∀ t ∈ Set.Icc (0 : ℝ) T, h1CurveExtVal hT u t = f t) ∧
      h1CurveVel u =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] g := by
  have hg_i : ∀ i : Fin d, MemLp (fun t ↦ g t i) 2 (volume.restrict (Ioo (0 : ℝ) T)) := fun i ↦
    (projCoordCLM d i).comp_memLp' hg
  have hex : ∀ i : Fin d, ∃ ui : TauCeti.W1p volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ 2,
      (∀ t : Set.Icc (0 : ℝ) T,
        TauCeti.W1p.intervalRepresentativeL hT ui t = f 0 i + ∫ s in (0 : ℝ)..t.1, g s i) ∧
      TauCeti.W1p.gradient ui =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] fun t ↦ g t i := fun i ↦
    TauCeti.W1p.exists_intervalRepresentativeL_eq_and_gradient_ae_eq hT
      (left_mem_Icc.mpr hT.le) (f 0 i) (hg_i i)
  choose ui hval hgrad using hex
  let u : H1Curve T d := WithLp.toLp 2 ui
  refine ⟨u, ?_, ?_⟩
  · intro t ht
    ext i
    rw [h1CurveExtVal_of_mem hT u ht, h1CurveVal_apply]
    change TauCeti.W1p.intervalRepresentativeL hT (ui i) ⟨t, ht⟩ = f t i
    rw [hval i ⟨t, ht⟩, hftc t ht, PiLp.add_apply]
    have hint : IntervalIntegrable g volume 0 t := by
      refine (intervalIntegrable_of_memLp_Ioo hT.le hg).mono_set ?_
      rw [Set.uIcc_of_le hT.le]
      exact Set.uIcc_subset_Icc (left_mem_Icc.mpr hT.le) ht
    change f 0 i + ∫ s in (0 : ℝ)..t, (projCoordCLM d i) (g s) =
      f 0 i + (projCoordCLM d i) (∫ s in (0 : ℝ)..t, g s)
    rw [(projCoordCLM d i).intervalIntegral_comp_comm hint]
  · have hAll := (eventually_all.mpr hgrad).and (h1CurveVel_ae_eq u)
    filter_upwards [hAll] with t ⟨htg, htv⟩
    ext i
    rw [htv i]
    exact htg i

/-- Construct `u : H1Curve T d` from a curve `C¹` on `[0, T]`, matching `f` pointwise on
`[0, T]` and `deriv f` almost everywhere on `(0, T)`. -/
theorem exists_h1Curve_of_contDiffOn {T : ℝ} (hT : 0 < T) {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) T)) :
    ∃ u : H1Curve T d,
      (∀ t ∈ Set.Icc (0 : ℝ) T, h1CurveExtVal hT u t = f t) ∧
      h1CurveVel u =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] deriv f := by
  let g : ℝ → EuclideanSpace ℝ (Fin d) := derivWithin f (Set.Icc 0 T)
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Icc hT) le_rfl
  have hg_mem : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    memLp_Ioo_of_continuousOn_uIcc (by simpa [Set.uIcc_of_le hT.le] using hg_cont)
  have hftc : ∀ t ∈ Set.Icc (0 : ℝ) T, f t = f 0 + ∫ s in (0 : ℝ)..t, g s := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp
    · have hint : IntervalIntegrable g volume 0 t :=
        (hg_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have hderiv : ∀ x ∈ Ioo (0 : ℝ) t, HasDerivAt f (g x) x := fun x hx ↦ by
        have hxT : x ∈ Ioo (0 : ℝ) T := ⟨hx.1, hx.2.trans_le ht.2⟩
        have hnhds : Set.Icc (0 : ℝ) T ∈ 𝓝 x := Icc_mem_nhds hxT.1 hxT.2
        have hdiff : HasDerivWithinAt f (g x) (Set.Icc 0 T) x :=
          ((hf x (Ioo_subset_Icc_self hxT)).differentiableWithinAt one_ne_zero).hasDerivWithinAt
        exact hdiff.hasDerivAt hnhds
      have hcont_t : ContinuousOn f (Set.Icc 0 t) :=
        hf.continuousOn.mono (Set.Icc_subset_Icc_right ht.2)
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcont_t hderiv hint
      exact eq_add_of_sub_eq' hsub.symm
  obtain ⟨u, hval, hvel⟩ := exists_h1Curve_of_primitive hT hg_mem hftc
  refine ⟨u, hval, ?_⟩
  filter_upwards [hvel, ae_restrict_mem measurableSet_Ioo] with t ht htmem
  rw [ht]
  exact derivWithin_of_mem_nhds (Icc_mem_nhds htmem.1 htmem.2)

/-- Lift a curve `C¹` on `[0, T]` into `H1Curve T d`. -/
noncomputable def h1CurveOfContDiffOn {T : ℝ} (hT : 0 < T) {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) T)) :
    H1Curve T d :=
  (exists_h1Curve_of_contDiffOn hT hf).choose

theorem h1CurveExtVal_h1CurveOfContDiffOn {T : ℝ} (hT : 0 < T) {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) T))
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    h1CurveExtVal hT (h1CurveOfContDiffOn hT hf) t = f t :=
  (exists_h1Curve_of_contDiffOn hT hf).choose_spec.1 t ht

theorem h1CurveVel_h1CurveOfContDiffOn {T : ℝ} (hT : 0 < T) {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ContDiffOn ℝ 1 f (Set.Icc (0 : ℝ) T)) :
    h1CurveVel (h1CurveOfContDiffOn hT hf) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] deriv f :=
  (exists_h1Curve_of_contDiffOn hT hf).choose_spec.2

/-- Lift a globally `C¹` curve into `H1Curve T d`. -/
noncomputable def h1CurveOfContDiff {T : ℝ} (hT : 0 < T) {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 1 f) : H1Curve T d :=
  h1CurveOfContDiffOn hT hf.contDiffOn

theorem h1CurveExtVal_h1CurveOfContDiff {T : ℝ} (hT : 0 < T) {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 1 f)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    h1CurveExtVal hT (h1CurveOfContDiff hT hf) t = f t :=
  h1CurveExtVal_h1CurveOfContDiffOn hT hf.contDiffOn ht

theorem h1CurveVel_h1CurveOfContDiff {T : ℝ} (hT : 0 < T) {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 1 f) :
    h1CurveVel (h1CurveOfContDiff hT hf) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] deriv f :=
  h1CurveVel_h1CurveOfContDiffOn hT hf.contDiffOn

/-- Tangent space `T_{γ*} H¹([0, T], M)` of `H¹` variations tangent to `M` along `γ*`,
represented via the smooth tangent projection field `P`. -/
def tangentH1CurveSubmodule (T : ℝ) (d : ℕ) (hT : 0 < T)
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (γStar : H1Curve T d) : Submodule ℝ (H1Curve T d) where
  carrier := { η | ∀ t : Set.Icc (0 : ℝ) T,
    P (h1CurveVal hT γStar t) (h1CurveVal hT η t) = h1CurveVal hT η t }
  add_mem' {u v} hu hv t := by
    simp only [h1CurveVal_add, ContinuousMap.add_apply, map_add, hu t, hv t]
  zero_mem' t := by simp
  smul_mem' c {u} hu t := by
    simp only [h1CurveVal_smul, ContinuousMap.smul_apply, map_smul, hu t]

/-- `tangentH1CurveSubmodule` is a closed subspace of `H1Curve T d`. -/
theorem isClosed_tangentH1CurveSubmodule (T : ℝ) (d : ℕ) (hT : 0 < T)
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (γStar : H1Curve T d) :
    IsClosed (tangentH1CurveSubmodule T d hT P γStar : Set (H1Curve T d)) := by
  have heq : (tangentH1CurveSubmodule T d hT P γStar : Set (H1Curve T d)) =
      ⋂ t : Set.Icc (0 : ℝ) T,
        { η | P (h1CurveVal hT γStar t) (h1CurveVal hT η t) - h1CurveVal hT η t = 0 } := by
    ext η
    simp [tangentH1CurveSubmodule, sub_eq_zero]
  rw [heq]
  refine isClosed_iInter fun t ↦ ?_
  have hev : Continuous fun η : H1Curve T d ↦ h1CurveVal hT η t :=
    ((ContinuousMap.evalCLM ℝ t).comp (h1CurveValL hT d)).continuous
  exact isClosed_eq ((P (h1CurveVal hT γStar t)).continuous.comp hev |>.sub hev) continuous_const

/-- The Hilbert tangent space `T_{γ*} H¹([0, T], M)`. -/
abbrev TangentH1Curve (T : ℝ) (d : ℕ) (hT : 0 < T)
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (γStar : H1Curve T d) :=
  tangentH1CurveSubmodule T d hT P γStar

theorem mem_tangentH1CurveSubmodule {T : ℝ} {d : ℕ} {hT : 0 < T}
    {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {γStar η : H1Curve T d} :
    η ∈ tangentH1CurveSubmodule T d hT P γStar ↔
      ∀ t : Set.Icc (0 : ℝ) T, P (h1CurveVal hT γStar t) (h1CurveVal hT η t) = h1CurveVal hT η t :=
  Iff.rfl

scoped instance instCompleteSpaceTangentH1Curve (T : ℝ) (d : ℕ) (hT : 0 < T)
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (γStar : H1Curve T d) : CompleteSpace (TangentH1Curve T d hT P γStar) :=
  (isClosed_tangentH1CurveSubmodule T d hT P γStar).completeSpace_coe

/-- Along a `ContDiff ℝ 1` projection field `P` and `φ : TangentH1Curve T d hT P γStar`,
the pointwise invariance `P(γ*) φ = φ` holds everywhere on `[0, T]` and the chain-rule
identity `(P ∘ γ*)' φ + P(γ*) φ' = φ'` holds almost everywhere on `(0, T)`. -/
theorem tangentH1Curve_deriv_ae_eq {T : ℝ} (hT : 0 < T) {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : ContDiff ℝ 1 P) (γStar : H1Curve T d) (φ : TangentH1Curve T d hT P γStar) :
    (∀ t ∈ Set.Icc (0 : ℝ) T,
      P (h1CurveExtVal hT γStar t) (h1CurveExtVal hT φ.1 t) = h1CurveExtVal hT φ.1 t) ∧
    (∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      fderiv ℝ P (h1CurveExtVal hT γStar t) (h1CurveVel γStar t) (h1CurveExtVal hT φ.1 t) +
        P (h1CurveExtVal hT γStar t) (h1CurveVel φ.1 t) = h1CurveVel φ.1 t) := by
  have hVal : ∀ t ∈ Set.Icc (0 : ℝ) T,
      P (h1CurveExtVal hT γStar t) (h1CurveExtVal hT φ.1 t) = h1CurveExtVal hT φ.1 t := by
    intro t ht
    simpa [h1CurveExtVal_of_mem hT _ ht] using φ.2 ⟨t, ht⟩
  refine ⟨hVal, ?_⟩
  filter_upwards [ae_hasDerivAt_h1CurveExtVal hT γStar, ae_hasDerivAt_h1CurveExtVal hT φ.1,
    ae_restrict_mem measurableSet_Ioo] with t hγ hφ ht
  have hP' : HasFDerivAt P (fderiv ℝ P (h1CurveExtVal hT γStar t)) (h1CurveExtVal hT γStar t) :=
    (hP.differentiable one_ne_zero _).hasFDerivAt
  have hPγ : HasDerivAt (fun s ↦ P (h1CurveExtVal hT γStar s))
      ((fderiv ℝ P (h1CurveExtVal hT γStar t)) (h1CurveVel γStar t)) t :=
    hP'.comp_hasDerivAt t hγ
  have hProd := hPγ.clm_apply hφ
  have hEq : (fun s ↦ P (h1CurveExtVal hT γStar s) (h1CurveExtVal hT φ.1 s)) =ᶠ[𝓝 t]
      h1CurveExtVal hT φ.1 :=
    Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hVal s (Ioo_subset_Icc_self hs)
  exact (hProd.congr_of_eventuallyEq hEq.symm).unique hφ

end H1Curves

/-! ### `H²((0, T); ℝ^d)` curve space -/

section H2Curves

/-- The Hilbert Sobolev space `H²((0, T); ℝ^d)` represented as
`WithLp 2 (Fin d → W^{2,2}(0, T))`. -/
abbrev H2Curve (T : ℝ) (d : ℕ) :=
  WithLp 2 (Fin d → TauCeti.Wkp (volume : Measure ℝ) ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ 2 2)

private lemma h2Curve_norm_sq {T : ℝ} {d : ℕ} (u : H2Curve T d) :
    ‖u‖ ^ 2 = ∑ i : Fin d, ‖u.ofLp i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]

/-- Continuous linear forgetting map `H2Curve T d →L[ℝ] H1Curve T d`. -/
def h2ToH1L (T : ℝ) (d : ℕ) : H2Curve T d →L[ℝ] H1Curve T d :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (fun i ↦ TauCeti.Wkp.lowerOrder 1 (u.ofLp i))
      map_add' := fun u v ↦ by
        apply PiLp.ext
        intro i
        change TauCeti.Wkp.lowerOrder 1 (u.ofLp i + v.ofLp i) =
          TauCeti.Wkp.lowerOrder 1 (u.ofLp i) + TauCeti.Wkp.lowerOrder 1 (v.ofLp i)
        simp only [← TauCeti.Wkp.lowerOrderL_apply 1, map_add]
      map_smul' := fun c u ↦ by
        apply PiLp.ext
        intro i
        change TauCeti.Wkp.lowerOrder 1 (c • u.ofLp i) = c • TauCeti.Wkp.lowerOrder 1 (u.ofLp i)
        simp only [← TauCeti.Wkp.lowerOrderL_apply 1, map_smul] }
    1
    (fun u ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [h1Curve_norm_sq, h2Curve_norm_sq]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        (TauCeti.Wkp.norm_lowerOrder_le 1 (u.ofLp i)))

/-- Continuous linear weak derivative map `H2Curve T d →L[ℝ] H1Curve T d`. -/
def h2CurveDerivH1L (T : ℝ) (d : ℕ) : H2Curve T d →L[ℝ] H1Curve T d :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ WithLp.toLp 2 (fun i ↦ TauCeti.Wkp.derivW1pL 0 T 2 (u.ofLp i))
      map_add' := fun u v ↦ by
        apply PiLp.ext
        intro i
        exact map_add (TauCeti.Wkp.derivW1pL 0 T 2) (u.ofLp i) (v.ofLp i)
      map_smul' := fun c u ↦ by
        apply PiLp.ext
        intro i
        exact map_smul (TauCeti.Wkp.derivW1pL 0 T 2) c (u.ofLp i) }
    2
    (fun u ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg u))).mp ?_
      rw [h1Curve_norm_sq, mul_pow, h2Curve_norm_sq, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 : ‖TauCeti.Wkp.derivW1pL 0 T 2 (u.ofLp i)‖ ≤ 2 * ‖u.ofLp i‖ :=
        (TauCeti.Wkp.derivW1pL 0 T 2).le_opNorm _ |>.trans
          (mul_le_mul_of_nonneg_right TauCeti.Wkp.norm_derivW1pL_le (norm_nonneg _))
      have h2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (norm_nonneg _))).mpr h1
      change ‖TauCeti.Wkp.derivW1pL 0 T 2 (u.ofLp i)‖ ^ 2 ≤ 2 ^ 2 * ‖u.ofLp i‖ ^ 2
      linarith [h2])

/-- Continuous representative `u|_{[0, T]} : C(Set.Icc 0 T, EuclideanSpace ℝ (Fin d))` of
`u : H2Curve T d`. -/
def h2CurveVal {T : ℝ} (hT : 0 < T) {d : ℕ} (u : H2Curve T d) :
    C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) :=
  h1CurveVal hT (h2ToH1L T d u)

/-- Extended continuous representative `ℝ → EuclideanSpace ℝ (Fin d)` of `u : H2Curve T d`. -/
def h2CurveExtVal {T : ℝ} (hT : 0 < T) {d : ℕ} (u : H2Curve T d) :
    ℝ → EuclideanSpace ℝ (Fin d) :=
  h1CurveExtVal hT (h2ToH1L T d u)

/-- Continuous derivative representative `u'|_{[0, T]} : C(Set.Icc 0 T, EuclideanSpace ℝ (Fin d))`
of `u : H2Curve T d`. -/
def h2CurveDerivVal {T : ℝ} (hT : 0 < T) {d : ℕ} (u : H2Curve T d) :
    C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) :=
  h1CurveVal hT (h2CurveDerivH1L T d u)

/-- Extended continuous derivative representative `ℝ → EuclideanSpace ℝ (Fin d)` of
`u : H2Curve T d`. -/
def h2CurveDerivExtVal {T : ℝ} (hT : 0 < T) {d : ℕ} (u : H2Curve T d) :
    ℝ → EuclideanSpace ℝ (Fin d) :=
  h1CurveExtVal hT (h2CurveDerivH1L T d u)

/-- Continuous linear weak second-derivative map `H2Curve T d →L[ℝ] L2Curve T d`. -/
def h2CurveSecondDerivL (T : ℝ) (d : ℕ) : H2Curve T d →L[ℝ] L2Curve T d :=
  (h1CurveVelL T d).comp (h2CurveDerivH1L T d)

/-- Weak second derivative representative `u'' : ℝ → EuclideanSpace ℝ (Fin d)` of
`u : H2Curve T d`. -/
def h2CurveSecondDeriv {T : ℝ} {d : ℕ} (u : H2Curve T d) : ℝ → EuclideanSpace ℝ (Fin d) :=
  h1CurveVel (h2CurveDerivH1L T d u)

@[simp]
theorem h2CurveExtVal_add {T : ℝ} (hT : 0 < T) {d : ℕ} (u v : H2Curve T d) (t : ℝ) :
    h2CurveExtVal hT (u + v) t = h2CurveExtVal hT u t + h2CurveExtVal hT v t := by
  simp [h2CurveExtVal]

@[simp]
theorem h2CurveExtVal_sub {T : ℝ} (hT : 0 < T) {d : ℕ} (u v : H2Curve T d) (t : ℝ) :
    h2CurveExtVal hT (u - v) t = h2CurveExtVal hT u t - h2CurveExtVal hT v t := by
  simp [h2CurveExtVal]

@[simp]
theorem h2CurveExtVal_smul {T : ℝ} (hT : 0 < T) {d : ℕ} (c : ℝ) (u : H2Curve T d) (t : ℝ) :
    h2CurveExtVal hT (c • u) t = c • h2CurveExtVal hT u t := by
  simp [h2CurveExtVal]

@[simp]
theorem h2CurveExtVal_zero {T : ℝ} (hT : 0 < T) {d : ℕ} (t : ℝ) :
    h2CurveExtVal hT (0 : H2Curve T d) t = 0 := by
  simp [h2CurveExtVal]

@[simp]
theorem h2CurveDerivExtVal_add {T : ℝ} (hT : 0 < T) {d : ℕ} (u v : H2Curve T d) (t : ℝ) :
    h2CurveDerivExtVal hT (u + v) t = h2CurveDerivExtVal hT u t + h2CurveDerivExtVal hT v t := by
  simp [h2CurveDerivExtVal]

@[simp]
theorem h2CurveDerivExtVal_sub {T : ℝ} (hT : 0 < T) {d : ℕ} (u v : H2Curve T d) (t : ℝ) :
    h2CurveDerivExtVal hT (u - v) t = h2CurveDerivExtVal hT u t - h2CurveDerivExtVal hT v t := by
  simp [h2CurveDerivExtVal]

@[simp]
theorem h2CurveDerivExtVal_smul {T : ℝ} (hT : 0 < T) {d : ℕ} (c : ℝ) (u : H2Curve T d) (t : ℝ) :
    h2CurveDerivExtVal hT (c • u) t = c • h2CurveDerivExtVal hT u t := by
  simp [h2CurveDerivExtVal]

@[simp]
theorem h2CurveDerivExtVal_zero {T : ℝ} (hT : 0 < T) {d : ℕ} (t : ℝ) :
    h2CurveDerivExtVal hT (0 : H2Curve T d) t = 0 := by
  simp [h2CurveDerivExtVal]

theorem continuous_h2CurveExtVal {T : ℝ} (hT : 0 < T) {d : ℕ} (u : H2Curve T d) :
    Continuous (h2CurveExtVal hT u) :=
  continuous_h1CurveExtVal hT (h2ToH1L T d u)

theorem continuous_h2CurveDerivExtVal {T : ℝ} (hT : 0 < T) {d : ℕ} (u : H2Curve T d) :
    Continuous (h2CurveDerivExtVal hT u) :=
  continuous_h1CurveExtVal hT (h2CurveDerivH1L T d u)

private lemma h2CurveExtVal_eq_toLpCLM {T : ℝ} (hT : 0 < T) {d : ℕ} (u : H2Curve T d) :
    h2CurveExtVal hT u = ⇑(toLpCLM d) ∘ fun s i ↦
      TauCeti.W1p.intervalRepresentativeL hT (TauCeti.Wkp.lowerOrder 1 (u.ofLp i))
        (projIcc 0 T hT.le s) := by
  ext s i
  simp [h2CurveExtVal, h2ToH1L, h1CurveExtVal, h1CurveVal, h1CurveValL, toLpCLM]
  rfl

/-- Classical differentiability of `h2CurveExtVal hT u` at EVERY point `t ∈ (0, T)`. -/
theorem hasDerivAt_h2CurveExtVal {T : ℝ} (hT : 0 < T) {d : ℕ} (u : H2Curve T d)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) :
    HasDerivAt (h2CurveExtVal hT u) (h2CurveDerivExtVal hT u t) t := by
  have hpi : HasDerivAt
      (fun s i ↦ TauCeti.W1p.intervalRepresentativeL hT (TauCeti.Wkp.lowerOrder 1 (u.ofLp i))
        (projIcc 0 T hT.le s))
      (fun i ↦ h2CurveDerivExtVal hT u t i) t := by
    rw [hasDerivAt_pi]
    intro i
    have htIcc : t ∈ Set.Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
    have hcomp : h2CurveDerivExtVal hT u t i =
        TauCeti.Wkp.derivIntervalRepresentativeL hT (u.ofLp i) ⟨t, htIcc⟩ := by
      simp only [h2CurveDerivExtVal, h1CurveExtVal_of_mem hT _ htIcc, h1CurveVal_apply]
      rw [TauCeti.Wkp.derivIntervalRepresentativeL_def]
      rfl
    rw [hcomp]
    exact TauCeti.Wkp.hasDerivAt_intervalRepresentativeL hT (u.ofLp i) ht
  have hres := (toLpCLM d).hasFDerivAt.comp_hasDerivAt t hpi
  rw [← h2CurveExtVal_eq_toLpCLM hT u] at hres
  exact hres

/-- Almost everywhere on `(0, T)`, `h2CurveDerivExtVal hT u` has classical derivative
`h2CurveSecondDeriv u t`. -/
theorem ae_hasDerivAt_h2CurveDerivExtVal {T : ℝ} (hT : 0 < T) {d : ℕ} (u : H2Curve T d) :
    ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      HasDerivAt (h2CurveDerivExtVal hT u) (h2CurveSecondDeriv u t) t :=
  ae_hasDerivAt_h1CurveExtVal hT (h2CurveDerivH1L T d u)

/-- Lift a `C²` curve into `H2Curve T d`, matching `f` and `deriv f` pointwise on `[0, T]` and
matching `iteratedDeriv 2 f` almost everywhere on `(0, T)`. -/
theorem exists_h2Curve_of_contDiff {T : ℝ} (hT : 0 < T) {d : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 2 f) :
    ∃ u : H2Curve T d,
      (∀ t ∈ Set.Icc (0 : ℝ) T, h2CurveExtVal hT u t = f t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) T, h2CurveDerivExtVal hT u t = deriv f t) ∧
      h2CurveSecondDeriv u =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] iteratedDeriv 2 f := by
  have hex : ∀ i : Fin d, ∃ ui : TauCeti.Wkp volume ⟨Ioo (0 : ℝ) T, isOpen_Ioo⟩ 2 2,
      (∀ t : Set.Icc (0 : ℝ) T,
        TauCeti.W1p.intervalRepresentativeL hT (TauCeti.Wkp.lowerOrder 1 ui) t = f t.1 i) ∧
      (∀ t : Set.Icc (0 : ℝ) T,
        TauCeti.W1p.intervalRepresentativeL hT (TauCeti.Wkp.derivW1pL 0 T 2 ui) t =
          deriv f t.1 i) ∧
      (TauCeti.W1p.gradient (TauCeti.Wkp.derivW1pL 0 T 2 ui) : ℝ → ℝ) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) T)] fun t ↦ iteratedDeriv 2 f t i := fun i ↦ by
    let fi : ℝ → ℝ := fun t ↦ f t i
    have hfi : ContDiff ℝ 2 fi := (projCoordCLM d i).contDiff.comp hf
    have h0 : MemLp fi 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
      memLp_Ioo_of_continuousOn_uIcc hfi.continuous.continuousOn
    have h1 : MemLp (deriv fi) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
      memLp_Ioo_of_continuousOn_uIcc (hfi.continuous_deriv (by norm_num)).continuousOn
    have h2 : MemLp (iteratedDeriv 2 fi) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
      memLp_Ioo_of_continuousOn_uIcc (hfi.continuous_iteratedDeriv 2 le_rfl).continuousOn
    obtain ⟨ui, hv, hg, hg2⟩ := TauCeti.Wkp.exists_two_of_contDiffOn hfi.contDiffOn h0 h1 h2
    refine ⟨ui, ?_, ?_, ?_⟩
    · have hval : TauCeti.W1p.value (TauCeti.Wkp.lowerOrder 1 ui) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) T)] fun t ↦ fi (projIcc 0 T hT.le t) := by
        rw [TauCeti.Wkp.value_lowerOrder_one]
        filter_upwards [hv, ae_restrict_mem measurableSet_Ioo] with t ht htmem
        rw [ht, projIcc_of_mem hT.le (Ioo_subset_Icc_self htmem)]
      have hw := (TauCeti.W1p.intervalRepresentativeL_eq_iff hT (TauCeti.Wkp.lowerOrder 1 ui)
        ⟨fun t ↦ fi t.1, hfi.continuous.comp continuous_subtype_val⟩).mpr hval
      intro t
      simpa [fi] using congrArg (fun g : C(Set.Icc (0 : ℝ) T, ℝ) ↦ g t) hw
    · have hderiv_eq : deriv fi = fun t ↦ deriv f t i := by
        ext t
        have hdf : HasDerivAt f (deriv f t) t := (hf.differentiable (by norm_num) t).hasDerivAt
        exact ((projCoordCLM d i).hasFDerivAt.comp_hasDerivAt t hdf).deriv
      have hval : TauCeti.W1p.value (TauCeti.Wkp.derivW1pL 0 T 2 ui) =ᵐ[
          volume.restrict (Ioo (0 : ℝ) T)] fun t ↦ deriv f (projIcc 0 T hT.le t) i := by
        rw [TauCeti.Wkp.value_derivW1pL]
        filter_upwards [hg, ae_restrict_mem measurableSet_Ioo] with t ht htmem
        rw [ht, projIcc_of_mem hT.le (Ioo_subset_Icc_self htmem), hderiv_eq]
      have hw := (TauCeti.W1p.intervalRepresentativeL_eq_iff hT (TauCeti.Wkp.derivW1pL 0 T 2 ui)
        ⟨fun t ↦ deriv f t.1 i,
          ((projCoordCLM d i).continuous.comp (hf.continuous_deriv (by norm_num))).comp
            continuous_subtype_val⟩).mpr hval
      intro t
      exact congrArg (fun g : C(Set.Icc (0 : ℝ) T, ℝ) ↦ g t) hw
    · have hiter_eq : iteratedDeriv 2 fi = fun t ↦ iteratedDeriv 2 f t i := by
        ext t
        have h1d : deriv fi = fun s ↦ (projCoordCLM d i) (deriv f s) := by
          ext s
          exact ((projCoordCLM d i).hasFDerivAt.comp_hasDerivAt s
            (hf.differentiable (by norm_num) s).hasDerivAt).deriv
        rw [iteratedDeriv_succ, iteratedDeriv_one, h1d, iteratedDeriv_succ, iteratedDeriv_one]
        have hf' : ContDiff ℝ 1 (deriv f) :=
          ((contDiff_succ_iff_deriv (n := 1)).mp (by convert hf; norm_num)).2.2
        exact ((projCoordCLM d i).hasFDerivAt.comp_hasDerivAt t
          (hf'.differentiable (by norm_num) t).hasDerivAt).deriv
      refine (TauCeti.Wkp.gradient_derivW1pL_ae ui).trans ?_
      filter_upwards [hg2] with t ht
      rw [ht, hiter_eq]
  choose ui hval hderiv hsec using hex
  let u : H2Curve T d := WithLp.toLp 2 ui
  refine ⟨u, ?_, ?_, ?_⟩
  · intro t ht
    ext i
    simp only [h2CurveExtVal, h1CurveExtVal_of_mem hT _ ht, h1CurveVal_apply]
    exact hval i ⟨t, ht⟩
  · intro t ht
    ext i
    simp only [h2CurveDerivExtVal, h1CurveExtVal_of_mem hT _ ht, h1CurveVal_apply]
    exact hderiv i ⟨t, ht⟩
  · have hAll := (eventually_all.mpr hsec).and (h1CurveVel_ae_eq (h2CurveDerivH1L T d u))
    filter_upwards [hAll] with t ⟨hs, hv⟩
    ext i
    change h1CurveVel (h2CurveDerivH1L T d u) t i = iteratedDeriv 2 f t i
    rw [hv i]
    exact hs i

end H2Curves

/-! ### Shared `H¹` variational calculus helpers -/

section H1VariationalHelpers

/-- `IntervalIntegrable` on `0..T` for the real inner product of two `L²(0, T)` curves. -/
theorem intervalIntegrable_inner_of_memLp {T : ℝ} (hT : 0 ≤ T) {d : ℕ}
    {f g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T))) :
    IntervalIntegrable (fun t ↦ ⟪f t, g t⟫_ℝ) volume 0 T := by
  have hf_int := hf.norm
  have hg_int := hg.norm
  have hnorm_prod : Integrable (fun t ↦ ‖f t‖ * ‖g t‖) (volume.restrict (Ioo (0 : ℝ) T)) :=
    hf_int.integrable_mul hg_int
  have hint : IntegrableOn (fun t ↦ ⟪f t, g t⟫_ℝ) (Ioo (0 : ℝ) T) volume := by
    refine hnorm_prod.mono' (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ?_)
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (f t) (g t)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT]
  exact hint.congr_set_ae Ioo_ae_eq_Ioc.symm

/-- `MemLp 2` transfer from a scalar non-negative bound `‖f t‖ ≤ C + C₁ ‖g₁ t‖ + C₂ ‖g₂ t‖`
a.e. on `(0, T)`. -/
theorem memLp_Ioo_of_norm_le_sum {T : ℝ} (C C₁ C₂ : ℝ) {E : Type*}
    [NormedAddCommGroup E] {d₁ d₂ : ℕ} {f : ℝ → E}
    {g₁ : ℝ → EuclideanSpace ℝ (Fin d₁)} {g₂ : ℝ → EuclideanSpace ℝ (Fin d₂)}
    (hf : AEStronglyMeasurable f (volume.restrict (Ioo (0 : ℝ) T)))
    (hg₁ : MemLp g₁ 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hg₂ : MemLp g₂ 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hbd : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), ‖f t‖ ≤ C + C₁ * ‖g₁ t‖ + C₂ * ‖g₂ t‖) :
    MemLp f 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp⟩
  have hC : MemLp (fun _ : ℝ ↦ C) 2 (volume.restrict (Ioo (0 : ℝ) T)) := memLp_const C
  have h1 : MemLp (fun t ↦ C₁ * ‖g₁ t‖) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    (hg₁.norm.const_mul C₁)
  have h2 : MemLp (fun t ↦ C₂ * ‖g₂ t‖) 2 (volume.restrict (Ioo (0 : ℝ) T)) :=
    (hg₂.norm.const_mul C₂)
  have hsum : MemLp (fun t ↦ C + C₁ * ‖g₁ t‖ + C₂ * ‖g₂ t‖) 2
      (volume.restrict (Ioo (0 : ℝ) T)) := (hC.add h1).add h2
  refine hsum.mono' hf ?_
  filter_upwards [hbd] with t ht
  exact ht

private lemma intervalIntegrable_prodMk {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f₁ : ℝ → E₁} {f₂ : ℝ → E₂} {a b : ℝ}
    (hf₁ : IntervalIntegrable f₁ volume a b) (hf₂ : IntervalIntegrable f₂ volume a b) :
    IntervalIntegrable (fun t ↦ (f₁ t, f₂ t)) volume a b := by
  let i₁ : E₁ →L[ℝ] E₁ × E₂ := (ContinuousLinearMap.id ℝ E₁).prod 0
  let i₂ : E₂ →L[ℝ] E₁ × E₂ := (0 : E₂ →L[ℝ] E₁).prod (ContinuousLinearMap.id ℝ E₂)
  have h1 : IntervalIntegrable (fun t ↦ i₁ (f₁ t)) volume a b :=
    ⟨i₁.integrable_comp hf₁.1, i₁.integrable_comp hf₁.2⟩
  have h2 : IntervalIntegrable (fun t ↦ i₂ (f₂ t)) volume a b :=
    ⟨i₂.integrable_comp hf₂.1, i₂.integrable_comp hf₂.2⟩
  exact (h1.add h2).congr fun t _ ↦ by simp [i₁, i₂]

private lemma intervalIntegral_prodMk_fst {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [CompleteSpace E₂] {f₁ : ℝ → E₁} {f₂ : ℝ → E₂} {a b : ℝ}
    (h : IntervalIntegrable (fun t ↦ (f₁ t, f₂ t)) volume a b) :
    (∫ t in a..b, (f₁ t, f₂ t)).1 = ∫ t in a..b, f₁ t :=
  ((ContinuousLinearMap.fst ℝ E₁ E₂).intervalIntegral_comp_comm h).symm

private lemma intervalIntegral_prodMk_snd {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [CompleteSpace E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [CompleteSpace E₂] {f₁ : ℝ → E₁} {f₂ : ℝ → E₂} {a b : ℝ}
    (h : IntervalIntegrable (fun t ↦ (f₁ t, f₂ t)) volume a b) :
    (∫ t in a..b, (f₁ t, f₂ t)).2 = ∫ t in a..b, f₂ t :=
  ((ContinuousLinearMap.snd ℝ E₁ E₂).intervalIntegral_comp_comm h).symm

private lemma aesm_clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure ℝ}
    {A : ℝ → E →L[ℝ] F} {v : ℝ → E}
    (hA : AEStronglyMeasurable A μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun t ↦ A t (v t)) μ :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    (AEStronglyMeasurable.prodMk hA hv)

/-- Dominated differentiation under the interval integral `0..T` at `ε = 0` for `L¹`-dominated
almost-everywhere differentiable families. -/
theorem hasDerivAt_intervalIntegral_of_dominated_ae {T : ℝ} {G G' : ℝ → ℝ → ℝ} {B : ℝ → ℝ}
    (hGm : ∀ ε ∈ Metric.ball (0 : ℝ) 1,
      AEStronglyMeasurable (G ε) (volume.restrict (Set.uIoc 0 T)))
    (hGi : IntervalIntegrable (G 0) volume 0 T)
    (hG'm : AEStronglyMeasurable (G' 0) (volume.restrict (Set.uIoc 0 T)))
    (hbound : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T → ∀ ε ∈ Metric.ball (0 : ℝ) 1, ‖G' ε t‖ ≤ B t)
    (hBi : IntervalIntegrable B volume 0 T)
    (hderiv : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 T →
      ∀ ε ∈ Metric.ball (0 : ℝ) 1, HasDerivAt (fun x ↦ G x t) (G' ε t) ε) :
    HasDerivAt (fun ε ↦ ∫ t in (0 : ℝ)..T, G ε t) (∫ t in (0 : ℝ)..T, G' 0 t) (0 : ℝ) :=
  (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) one_pos) hGm)
    hGi hG'm hbound hBi hderiv).2

/-- Every extended `H¹` representative `h1CurveExtVal hT u` is absolutely continuous on `[0, T]`. -/
theorem absolutelyContinuousOnInterval_h1CurveExtVal {T : ℝ} (hT : 0 < T) {d : ℕ}
    (u : H1Curve T d) : AbsolutelyContinuousOnInterval (h1CurveExtVal hT u) 0 T := by
  have hint := intervalIntegrable_h1CurveVel hT.le u
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ h1CurveExtVal hT u 0) 0 T :=
    (LipschitzWith.const (h1CurveExtVal hT u 0)).lipschitzOnWith.absolutelyContinuousOnInterval
  have hI := hint.absolutelyContinuousOnInterval_intervalIntegral'
    (Set.left_mem_uIcc (a := (0 : ℝ)) (b := T))
  refine (hc.add hI).congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hT.le] at ht
  simp only [Pi.add_apply]
  have hsub := h1CurveExtVal_sub_eq_integral hT u (left_mem_Icc.mpr hT.le) ht
  exact (eq_add_of_sub_eq' hsub).symm

/-- Construct an `H¹` curve from an absolutely continuous curve `f` on `[0, T]` whose a.e.
classical derivative `g` lies in `L²((0, T); ℝ^d)`. -/
theorem exists_h1Curve_of_ac_ae_hasDerivAt {T : ℝ} (hT : 0 < T) {d : ℕ}
    {f g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hac : AbsolutelyContinuousOnInterval f 0 T)
    (hg : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T)))
    (hderiv : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), HasDerivAt f (g t) t) :
    ∃ u : H1Curve T d,
      (∀ t ∈ Set.Icc (0 : ℝ) T, h1CurveExtVal hT u t = f t) ∧
      h1CurveVel u =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] g := by
  have hderiv_all : ∀ᵐ t ∂volume, t ∈ Set.uIoc (0 : ℝ) T → HasDerivAt f (g t) t := by
    have h1 := (ae_restrict_iff' measurableSet_Ioo).mp hderiv
    have h2 : ∀ᵐ t ∂volume, t ≠ T := compl_mem_ae_iff.mpr (measure_singleton T)
    filter_upwards [h1, h2] with t ht hne hmem
    rw [Set.uIoc_of_le hT.le] at hmem
    exact ht ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
  have hftc : ∀ t ∈ Set.Icc (0 : ℝ) T, f t = f 0 + ∫ s in (0 : ℝ)..t, g s := fun t ht ↦ by
    have hac_t : AbsolutelyContinuousOnInterval f 0 t := by
      refine hac.mono ?_
      rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le ht.1]
      exact Set.Icc_subset_Icc_right ht.2
    have hV_t : ∀ᵐ s ∂volume, s ∈ Set.uIoc (0 : ℝ) t → HasDerivAt f (g s) s := by
      filter_upwards [hderiv_all] with s hs hs_mem
      rw [Set.uIoc_of_le ht.1] at hs_mem
      rw [Set.uIoc_of_le hT.le] at hs
      exact hs ⟨hs_mem.1, hs_mem.2.trans ht.2⟩
    have heq := hac_t.integral_eq_sub_of_ae_hasDerivAt hV_t
    exact eq_add_of_sub_eq' heq.symm
  exact exists_h1Curve_of_primitive hT hg hftc

/-- Pointwise evaluation `(η, φ) ↦ P (η t) (φ t)` of a `C¹` projection/operator field along two
`H¹` curves defines an `H¹` curve with a.e. product-rule derivative `DP(η)(η') φ + P(η) φ'`. -/
theorem exists_h1Curve_transported {T : ℝ} (hT : 0 < T) {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : ContDiff ℝ 1 P) (η φ : H1Curve T d) :
    ∃ u : H1Curve T d,
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        h1CurveExtVal hT u t = P (h1CurveExtVal hT η t) (h1CurveExtVal hT φ t)) ∧
      h1CurveVel u =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] fun t ↦
        fderiv ℝ P (h1CurveExtVal hT η t) (h1CurveVel η t) (h1CurveExtVal hT φ t) +
          P (h1CurveExtVal hT η t) (h1CurveVel φ t) := by
  let f : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦
    P (h1CurveExtVal hT η t) (h1CurveExtVal hT φ t)
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦
    fderiv ℝ P (h1CurveExtVal hT η t) (h1CurveVel η t) (h1CurveExtVal hT φ t) +
      P (h1CurveExtVal hT η t) (h1CurveVel φ t)
  let pair : ℝ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun t ↦ (h1CurveExtVal hT η t, h1CurveExtVal hT φ t)
  have hpair_ac : AbsolutelyContinuousOnInterval pair 0 T := by
    have hηi := intervalIntegrable_h1CurveVel hT.le η
    have hφi := intervalIntegrable_h1CurveVel hT.le φ
    have hpi := intervalIntegrable_prodMk hηi hφi
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ pair 0) 0 T :=
      (LipschitzWith.const (pair 0)).lipschitzOnWith.absolutelyContinuousOnInterval
    have hI := hpi.absolutelyContinuousOnInterval_intervalIntegral'
      (Set.left_mem_uIcc (a := (0 : ℝ)) (b := T))
    refine (hc.add hI).congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    have hpi_t : IntervalIntegrable (fun r ↦ (h1CurveVel η r, h1CurveVel φ r)) volume 0 t :=
      hpi.mono_set (by
        rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le ht.1]
        exact Set.Icc_subset_Icc_right ht.2)
    apply Prod.ext
    · change (pair 0).1 + (∫ r in (0 : ℝ)..t, (h1CurveVel η r, h1CurveVel φ r)).1 =
        h1CurveExtVal hT η t
      have hs := h1CurveExtVal_sub_eq_integral hT η (left_mem_Icc.mpr hT.le) ht
      rw [intervalIntegral_prodMk_fst hpi_t]; exact (eq_add_of_sub_eq' hs).symm
    · change (pair 0).2 + (∫ r in (0 : ℝ)..t, (h1CurveVel η r, h1CurveVel φ r)).2 =
        h1CurveExtVal hT φ t
      have hs := h1CurveExtVal_sub_eq_integral hT φ (left_mem_Icc.mpr hT.le) ht
      rw [intervalIntegral_prodMk_snd hpi_t]; exact (eq_add_of_sub_eq' hs).symm
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ P p.1 p.2
  have hF : ContDiff ℝ 1 F := (hP.comp contDiff_fst).clm_apply contDiff_snd
  have hac : AbsolutelyContinuousOnInterval f 0 T :=
    hpair_ac.comp_of_contDiffAt fun _ _ ↦ hF.contDiffAt
  have hPcont : ContinuousOn (fun t ↦ P (h1CurveExtVal hT η t)) (Set.Icc 0 T) :=
    (hP.continuous.comp (continuous_h1CurveExtVal hT η)).continuousOn
  have hDPcont : ContinuousOn (fun t ↦ fderiv ℝ P (h1CurveExtVal hT η t)) (Set.Icc 0 T) :=
    ((hP.continuous_fderiv one_ne_zero).comp (continuous_h1CurveExtVal hT η)).continuousOn
  obtain ⟨MP, hMP⟩ := isCompact_Icc.exists_bound_of_continuousOn hPcont
  obtain ⟨MDP, hMDP⟩ := isCompact_Icc.exists_bound_of_continuousOn hDPcont
  have hMDP_nn : 0 ≤ MDP := (norm_nonneg _).trans (hMDP 0 (left_mem_Icc.mpr hT.le))
  have hφ_bd : ∀ t, ‖h1CurveExtVal hT φ t‖ ≤ TauCeti.sobolevIntervalConst T * ‖φ‖ :=
    norm_h1CurveExtVal_le hT φ
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo (0 : ℝ) T)) := by
    have hη_v : AEStronglyMeasurable (h1CurveVel η) (volume.restrict (Ioo (0 : ℝ) T)) :=
      (Lp.memLp (h1CurveVelL T d η)).aestronglyMeasurable
    have hφ_v : AEStronglyMeasurable (h1CurveVel φ) (volume.restrict (Ioo (0 : ℝ) T)) :=
      (Lp.memLp (h1CurveVelL T d φ)).aestronglyMeasurable
    have hDP_m : AEStronglyMeasurable (fun t ↦ fderiv ℝ P (h1CurveExtVal hT η t))
        (volume.restrict (Ioo (0 : ℝ) T)) :=
      ((hP.continuous_fderiv one_ne_zero).comp (continuous_h1CurveExtVal hT η)).aestronglyMeasurable
    have hP_m : AEStronglyMeasurable (fun t ↦ P (h1CurveExtVal hT η t))
        (volume.restrict (Ioo (0 : ℝ) T)) :=
      (hP.continuous.comp (continuous_h1CurveExtVal hT η)).aestronglyMeasurable
    have hφ_m : AEStronglyMeasurable (h1CurveExtVal hT φ) (volume.restrict (Ioo (0 : ℝ) T)) :=
      (continuous_h1CurveExtVal hT φ).aestronglyMeasurable
    exact (aesm_clm_apply (aesm_clm_apply hDP_m hη_v) hφ_m).add (aesm_clm_apply hP_m hφ_v)
  have hg_mem : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) T)) := by
    refine memLp_Ioo_of_norm_le_sum 0 (MDP * (TauCeti.sobolevIntervalConst T * ‖φ‖)) MP
      hg_meas (Lp.memLp (h1CurveVelL T d η)) (Lp.memLp (h1CurveVelL T d φ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htIcc := Ioo_subset_Icc_self ht
    have h1 : ‖fderiv ℝ P (h1CurveExtVal hT η t) (h1CurveVel η t)
        (h1CurveExtVal hT φ t)‖ ≤
        MDP * ‖h1CurveVel η t‖ * (TauCeti.sobolevIntervalConst T * ‖φ‖) :=
      (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (hMDP t htIcc) (norm_nonneg _))
        (hφ_bd t) (norm_nonneg _) (mul_nonneg hMDP_nn (norm_nonneg _)))
    have h2 : ‖P (h1CurveExtVal hT η t) (h1CurveVel φ t)‖ ≤ MP * ‖h1CurveVel φ t‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hMP t htIcc) (norm_nonneg _))
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [h1CurveVel]; ring))
  have hderiv : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), HasDerivAt f (g t) t := by
    filter_upwards [ae_hasDerivAt_h1CurveExtVal hT η, ae_hasDerivAt_h1CurveExtVal hT φ] with
      t hηd hφd
    have hP' : HasFDerivAt P (fderiv ℝ P (h1CurveExtVal hT η t)) (h1CurveExtVal hT η t) :=
      (hP.differentiable one_ne_zero _).hasFDerivAt
    exact (hP'.comp_hasDerivAt t hηd).clm_apply hφd
  exact exists_h1Curve_of_ac_ae_hasDerivAt hT hac hg_mem hderiv

/-- Curried `H¹` transported curve representative for `t ↦ P (η t) (φ t)`. -/
def transportedH1Curve {T : ℝ} (hT : 0 < T) {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : ContDiff ℝ 1 P) (η φ : H1Curve T d) : H1Curve T d :=
  (exists_h1Curve_transported hT P hP η φ).choose

theorem h1CurveExtVal_transportedH1Curve {T : ℝ} (hT : 0 < T) {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : ContDiff ℝ 1 P) (η φ : H1Curve T d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    h1CurveExtVal hT (transportedH1Curve hT P hP η φ) t =
      P (h1CurveExtVal hT η t) (h1CurveExtVal hT φ t) :=
  (exists_h1Curve_transported hT P hP η φ).choose_spec.1 t ht

theorem h1CurveVel_transportedH1Curve {T : ℝ} (hT : 0 < T) {d : ℕ}
    (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hP : ContDiff ℝ 1 P) (η φ : H1Curve T d) :
    h1CurveVel (transportedH1Curve hT P hP η φ) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] fun t ↦
      fderiv ℝ P (h1CurveExtVal hT η t) (h1CurveVel η t) (h1CurveExtVal hT φ t) +
        P (h1CurveExtVal hT η t) (h1CurveVel φ t) :=
  (exists_h1Curve_transported hT P hP η φ).choose_spec.2

/-- Construct an `H¹` curve for `t ↦ B (γ t) (δγ t) (φ t)` where `B` is `ContDiff ℝ 1`. -/
theorem exists_h1Curve_bilinear_eval {T : ℝ} (hT : 0 < T) {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hB : ContDiff ℝ 1 B) (γ δγ φ : H1Curve T d) :
    ∃ u : H1Curve T d,
      (∀ t ∈ Set.Icc (0 : ℝ) T,
        h1CurveExtVal hT u t =
          B (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t)) ∧
      h1CurveVel u =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] fun t ↦
        fderiv ℝ B (h1CurveExtVal hT γ t) (h1CurveVel γ t)
            (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t) +
          B (h1CurveExtVal hT γ t) (h1CurveVel δγ t) (h1CurveExtVal hT φ t) +
          B (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) (h1CurveVel φ t) := by
  let f : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦
    B (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t)
  let g : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦
    fderiv ℝ B (h1CurveExtVal hT γ t) (h1CurveVel γ t)
        (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t) +
      B (h1CurveExtVal hT γ t) (h1CurveVel δγ t) (h1CurveExtVal hT φ t) +
      B (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) (h1CurveVel φ t)
  let triple : ℝ → (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      EuclideanSpace ℝ (Fin d) :=
    fun t ↦ ((h1CurveExtVal hT γ t, h1CurveExtVal hT δγ t), h1CurveExtVal hT φ t)
  have htriple_ac : AbsolutelyContinuousOnInterval triple 0 T := by
    have hγi := intervalIntegrable_h1CurveVel hT.le γ
    have hδi := intervalIntegrable_h1CurveVel hT.le δγ
    have hφi := intervalIntegrable_h1CurveVel hT.le φ
    have h12i := intervalIntegrable_prodMk hγi hδi
    have h123i := intervalIntegrable_prodMk h12i hφi
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ triple 0) 0 T :=
      (LipschitzWith.const (triple 0)).lipschitzOnWith.absolutelyContinuousOnInterval
    have hI := h123i.absolutelyContinuousOnInterval_intervalIntegral'
      (Set.left_mem_uIcc (a := (0 : ℝ)) (b := T))
    refine (hc.add hI).congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    have hsub1 := h1CurveExtVal_sub_eq_integral hT γ (left_mem_Icc.mpr hT.le) ht
    have hsub2 := h1CurveExtVal_sub_eq_integral hT δγ (left_mem_Icc.mpr hT.le) ht
    have hsub3 := h1CurveExtVal_sub_eq_integral hT φ (left_mem_Icc.mpr hT.le) ht
    have hsub : ∀ {α : Type} [NormedAddCommGroup α] [NormedSpace ℝ α] {f : ℝ → α},
        IntervalIntegrable f volume 0 T → IntervalIntegrable f volume 0 t := fun hf ↦
      hf.mono_set (by
        rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le ht.1]; exact Set.Icc_subset_Icc_right ht.2)
    have h12i_t := hsub h12i; have h123i_t := hsub h123i
    apply Prod.ext
    · apply Prod.ext
      · change (triple 0).1.1 +
            (∫ r in (0 : ℝ)..t, ((h1CurveVel γ r, h1CurveVel δγ r), h1CurveVel φ r)).1.1 =
          h1CurveExtVal hT γ t
        rw [intervalIntegral_prodMk_fst h123i_t, intervalIntegral_prodMk_fst h12i_t]
        exact (eq_add_of_sub_eq' hsub1).symm
      · change (triple 0).1.2 +
            (∫ r in (0 : ℝ)..t, ((h1CurveVel γ r, h1CurveVel δγ r), h1CurveVel φ r)).1.2 =
          h1CurveExtVal hT δγ t
        rw [intervalIntegral_prodMk_fst h123i_t, intervalIntegral_prodMk_snd h12i_t]
        exact (eq_add_of_sub_eq' hsub2).symm
    · change (triple 0).2 +
          (∫ r in (0 : ℝ)..t, ((h1CurveVel γ r, h1CurveVel δγ r), h1CurveVel φ r)).2 =
        h1CurveExtVal hT φ t
      rw [intervalIntegral_prodMk_snd h123i_t]; exact (eq_add_of_sub_eq' hsub3).symm
  have hac : AbsolutelyContinuousOnInterval f 0 T :=
    htriple_ac.comp_of_contDiffAt fun _ _ ↦
      (((hB.comp (contDiff_fst.comp contDiff_fst)).clm_apply
        (contDiff_snd.comp contDiff_fst)).clm_apply contDiff_snd).contDiffAt
  have hBcont : ContinuousOn (fun t ↦ B (h1CurveExtVal hT γ t)) (Set.Icc 0 T) :=
    (hB.continuous.comp (continuous_h1CurveExtVal hT γ)).continuousOn
  have hDBcont : ContinuousOn (fun t ↦ fderiv ℝ B (h1CurveExtVal hT γ t)) (Set.Icc 0 T) :=
    ((hB.continuous_fderiv one_ne_zero).comp (continuous_h1CurveExtVal hT γ)).continuousOn
  obtain ⟨MB, hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn hBcont
  obtain ⟨MDB, hMDB⟩ := isCompact_Icc.exists_bound_of_continuousOn hDBcont
  have hMB_nn : 0 ≤ MB := (norm_nonneg _).trans (hMB 0 (left_mem_Icc.mpr hT.le))
  have hMDB_nn : 0 ≤ MDB := (norm_nonneg _).trans (hMDB 0 (left_mem_Icc.mpr hT.le))
  have hδ_bd := norm_h1CurveExtVal_le hT δγ
  have hφ_bd := norm_h1CurveExtVal_le hT φ
  let μ0 : Measure ℝ := volume.restrict (Ioo (0 : ℝ) T)
  have hγ_v := (Lp.memLp (h1CurveVelL T d γ)).aestronglyMeasurable
  have hδ_v := (Lp.memLp (h1CurveVelL T d δγ)).aestronglyMeasurable
  have hφ_v := (Lp.memLp (h1CurveVelL T d φ)).aestronglyMeasurable
  have hB_m := (hB.continuous.comp (continuous_h1CurveExtVal hT γ)).aestronglyMeasurable (μ := μ0)
  have hDB_m := ((hB.continuous_fderiv one_ne_zero).comp
    (continuous_h1CurveExtVal hT γ)).aestronglyMeasurable (μ := μ0)
  have hδ_m := (continuous_h1CurveExtVal hT δγ).aestronglyMeasurable (μ := μ0)
  have hφ_m := (continuous_h1CurveExtVal hT φ).aestronglyMeasurable (μ := μ0)
  have h12_mem : MemLp (fun t ↦
      fderiv ℝ B (h1CurveExtVal hT γ t) (h1CurveVel γ t)
          (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t) +
        B (h1CurveExtVal hT γ t) (h1CurveVel δγ t) (h1CurveExtVal hT φ t)) 2 μ0 := by
    refine memLp_Ioo_of_norm_le_sum 0
      (MDB * (TauCeti.sobolevIntervalConst T * ‖δγ‖) * (TauCeti.sobolevIntervalConst T * ‖φ‖))
      (MB * (TauCeti.sobolevIntervalConst T * ‖φ‖))
      ((aesm_clm_apply (aesm_clm_apply (aesm_clm_apply hDB_m hγ_v) hδ_m) hφ_m).add
        (aesm_clm_apply (aesm_clm_apply hB_m hδ_v) hφ_m))
      (Lp.memLp (h1CurveVelL T d γ)) (Lp.memLp (h1CurveVelL T d δγ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htIcc := Ioo_subset_Icc_self ht
    have h1 : ‖fderiv ℝ B (h1CurveExtVal hT γ t) (h1CurveVel γ t)
        (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t)‖ ≤
        MDB * ‖h1CurveVel γ t‖ * (TauCeti.sobolevIntervalConst T * ‖δγ‖) *
          (TauCeti.sobolevIntervalConst T * ‖φ‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul
        ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul
          (mul_le_mul_of_nonneg_right (hMDB t htIcc) (norm_nonneg _))
          (hδ_bd t) (norm_nonneg _) (mul_nonneg hMDB_nn (norm_nonneg _))))
        (hφ_bd t) (norm_nonneg _)
        (mul_nonneg (mul_nonneg hMDB_nn (norm_nonneg _))
          (mul_nonneg (TauCeti.sobolevIntervalConst_nonneg T) (norm_nonneg δγ))))
    have h2 : ‖B (h1CurveExtVal hT γ t) (h1CurveVel δγ t) (h1CurveExtVal hT φ t)‖ ≤
        MB * ‖h1CurveVel δγ t‖ * (TauCeti.sobolevIntervalConst T * ‖φ‖) :=
      (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul
        (mul_le_mul_of_nonneg_right (hMB t htIcc) (norm_nonneg _))
        (hφ_bd t) (norm_nonneg _) (mul_nonneg hMB_nn (norm_nonneg _)))
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp only [h1CurveVel]; ring))
  have h3_mem : MemLp (fun t ↦
      B (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) (h1CurveVel φ t)) 2 μ0 := by
    refine memLp_Ioo_of_norm_le_sum 0 (MB * (TauCeti.sobolevIntervalConst T * ‖δγ‖)) 0
      (aesm_clm_apply (aesm_clm_apply hB_m hδ_m) hφ_v)
      (Lp.memLp (h1CurveVelL T d φ)) (Lp.memLp (h1CurveVelL T d φ)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have htIcc := Ioo_subset_Icc_self ht
    have h3 : ‖B (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) (h1CurveVel φ t)‖ ≤
        (MB * (TauCeti.sobolevIntervalConst T * ‖δγ‖)) * ‖h1CurveVel φ t‖ :=
      (ContinuousLinearMap.le_opNorm₂ _ _ _).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (hMB t htIcc) (hδ_bd t) (norm_nonneg _) hMB_nn) (norm_nonneg _))
    exact h3.trans_eq (by dsimp only [h1CurveVel]; ring)
  have hderiv : ∀ᵐ t ∂μ0, HasDerivAt f (g t) t := by
    filter_upwards [ae_hasDerivAt_h1CurveExtVal hT γ, ae_hasDerivAt_h1CurveExtVal hT δγ,
      ae_hasDerivAt_h1CurveExtVal hT φ] with t hγd hδd hφd
    exact ((((hB.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hγd).clm_apply
      hδd).clm_apply hφd)
  exact exists_h1Curve_of_ac_ae_hasDerivAt hT hac (MemLp.add h12_mem h3_mem) hderiv

/-- Curried `H¹` bilinear evaluation curve `t ↦ B (γ t) (δγ t) (φ t)`. -/
def bilinearEvalH1Curve {T : ℝ} (hT : 0 < T) {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hB : ContDiff ℝ 1 B) (γ δγ φ : H1Curve T d) : H1Curve T d :=
  (exists_h1Curve_bilinear_eval hT B hB γ δγ φ).choose

theorem h1CurveExtVal_bilinearEvalH1Curve {T : ℝ} (hT : 0 < T) {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hB : ContDiff ℝ 1 B) (γ δγ φ : H1Curve T d) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    h1CurveExtVal hT (bilinearEvalH1Curve hT B hB γ δγ φ) t =
      B (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t) :=
  (exists_h1Curve_bilinear_eval hT B hB γ δγ φ).choose_spec.1 t ht

theorem h1CurveVel_bilinearEvalH1Curve {T : ℝ} (hT : 0 < T) {d : ℕ}
    (B : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    (hB : ContDiff ℝ 1 B) (γ δγ φ : H1Curve T d) :
    h1CurveVel (bilinearEvalH1Curve hT B hB γ δγ φ) =ᵐ[volume.restrict (Ioo (0 : ℝ) T)] fun t ↦
      fderiv ℝ B (h1CurveExtVal hT γ t) (h1CurveVel γ t)
          (h1CurveExtVal hT δγ t) (h1CurveExtVal hT φ t) +
        B (h1CurveExtVal hT γ t) (h1CurveVel δγ t) (h1CurveExtVal hT φ t) +
        B (h1CurveExtVal hT γ t) (h1CurveExtVal hT δγ t) (h1CurveVel φ t) :=
  (exists_h1Curve_bilinear_eval hT B hB γ δγ φ).choose_spec.2

end H1VariationalHelpers

end Papers.arxiv_2507_13836

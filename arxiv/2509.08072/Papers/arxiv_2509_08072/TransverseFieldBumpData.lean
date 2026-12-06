module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younghun Hong, Stephen Pankavich, "The
   non-relativistic limit of scattering states for the Vlasov equation with short-range
   interaction potentials", arXiv:2509.08072, https://arxiv.org/abs/2509.08072. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08072.TransverseFieldCounterexample

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Transverse-Compression Plateau Initial Data and Gradient Upper Bound (`arXiv:2509.08072v1`)

Construction and $L^1(\mathbb{R}^6)$ gradient upper bound for the scaled tensor-product initial
data `transverseBumpData ε P` adapted to the transverse wave-compression scales
`L_y = P^(-11/4)`, `L_q = P^(-1/2)`, `R_⊥ = P^4`, supporting the active-field Proposition 3.10
counterexample in `TransverseFieldNonDecay.lean`.

## Main declarations

- `bumpUnit`: smooth even compactly supported 1D plateau bump equal to `1` on `[-1/2, 1/2]` and
  vanishing outside `(-2, 2)`, with total variation `∫ u, |deriv bumpUnit u| = 2`.
- `transverseBumpData`: scaled smooth compactly supported nonnegative tensor-product initial data.
- `exists_isSmallInitialData_transverseBumpData`: amplitude scaling yielding
  `IsSmallInitialData 4 η (transverseBumpData ε P)` for any `η > 0` and `P > 0`.
- `rhs_integral_norm_fderiv_le`: upper bound
  `∫ q, ‖fderiv ℝ (uncurry (transverseBumpData ε P)) q‖ ≤ ε M_⊥ M_q (2 + 16 P^(-9/4))`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_08072

open Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal RealInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Smooth Even Plateau Bump (`bumpUnit`) -/

section BumpUnit

/-- Smooth even plateau bump equal to `1` on `[-1 / 2, 1 / 2]` and `0` outside `(-2, 2)`. -/
@[expose, nolint defsWithUnderscore] def bumpUnit (u : ℝ) : ℝ :=
  Real.smoothTransition ((2 - u) * (2 / 3)) * Real.smoothTransition ((2 + u) * (2 / 3))

/-- Unapplied definitional equality for `bumpUnit`. -/
lemma bumpUnit_def : bumpUnit = fun u : ℝ ↦
    Real.smoothTransition ((2 - u) * (2 / 3)) * Real.smoothTransition ((2 + u) * (2 / 3)) := rfl

/-- Pointwise evaluation formula for `bumpUnit`. -/
@[simp, grind =] lemma bumpUnit_apply (u : ℝ) : bumpUnit u =
    Real.smoothTransition ((2 - u) * (2 / 3)) * Real.smoothTransition ((2 + u) * (2 / 3)) := rfl

/-- Smoothness (`ContDiff ℝ ∞`) of `bumpUnit`. -/
lemma contDiff_bumpUnit : ContDiff ℝ ∞ bumpUnit :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).mul contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).mul contDiff_const))

/-- Nonnegativity of `bumpUnit`. -/
lemma bumpUnit_nonneg (u : ℝ) : 0 ≤ bumpUnit u :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- Upper bound `bumpUnit u ≤ 1`. -/
lemma bumpUnit_le_one (u : ℝ) : bumpUnit u ≤ 1 := by
  have h1 := Real.smoothTransition.le_one ((2 - u) * (2 / 3))
  have h2 := Real.smoothTransition.le_one ((2 + u) * (2 / 3))
  have h3 := Real.smoothTransition.nonneg ((2 + u) * (2 / 3))
  rw [bumpUnit_apply]; nlinarith

/-- Plateau value `bumpUnit u = 1` for `|u| ≤ 1 / 2`. -/
lemma bumpUnit_eq_one {u : ℝ} (hu : |u| ≤ 1 / 2) : bumpUnit u = 1 := by
  have habs := abs_le.mp hu
  rw [bumpUnit_apply, Real.smoothTransition.one_of_one_le (x := (2 - u) * (2 / 3)) (by linarith),
    Real.smoothTransition.one_of_one_le (x := (2 + u) * (2 / 3)) (by linarith), mul_one]

/-- Vanishing `bumpUnit u = 0` for `2 ≤ |u|`. -/
lemma bumpUnit_eq_zero {u : ℝ} (hu : 2 ≤ |u|) : bumpUnit u = 0 := by
  rw [bumpUnit_apply]
  rcases le_abs.mp hu with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (x := (2 - u) * (2 / 3)) (by linarith), zero_mul]
  · rw [Real.smoothTransition.zero_of_nonpos (x := (2 + u) * (2 / 3)) (by linarith), mul_zero]

/-- Strict support bound `|u| < 2` whenever `bumpUnit u ≠ 0`. -/
lemma lt_two_of_bumpUnit_ne_zero {u : ℝ} (h : bumpUnit u ≠ 0) : |u| < 2 :=
  by_contra fun hge ↦ h (bumpUnit_eq_zero (not_lt.mp hge))

/-- Compact support of `bumpUnit`. -/
lemma hasCompactSupport_bumpUnit : HasCompactSupport bumpUnit :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
    fun _ hu ↦ abs_le.mp (lt_two_of_bumpUnit_ne_zero hu).le

private lemma integrable_bumpUnit : Integrable bumpUnit volume :=
  contDiff_bumpUnit.continuous.integrable_of_hasCompactSupport hasCompactSupport_bumpUnit

/-- Lower bound `1 ≤ ∫ u : ℝ, bumpUnit u`. -/
lemma integral_bumpUnit_ge_one : 1 ≤ ∫ u : ℝ, bumpUnit u := by
  calc (1 : ℝ) = ∫ _ in (-(1 / 2) : ℝ)..(1 / 2), (1 : ℝ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
    _ = ∫ u in (-(1 / 2) : ℝ)..(1 / 2), bumpUnit u :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [Set.uIcc_of_le (by norm_num)] at hu; exact (bumpUnit_eq_one (abs_le.mpr hu)).symm
    _ = ∫ u in Set.Ioc (-(1 / 2) : ℝ) (1 / 2), bumpUnit u :=
        intervalIntegral.integral_of_le (by norm_num)
    _ ≤ ∫ u : ℝ, bumpUnit u :=
      setIntegral_le_integral integrable_bumpUnit (ae_of_all _ bumpUnit_nonneg)

private lemma bumpUnit_neg (u : ℝ) : bumpUnit (-u) = bumpUnit u := by
  rw [bumpUnit_apply, bumpUnit_apply, sub_neg_eq_add, ← sub_eq_add_neg, mul_comm]

private lemma deriv_bumpUnit_nonneg_of_lt {u : ℝ} (hu : u < 1 / 2) : 0 ≤ deriv bumpUnit u := by
  have hg : Monotone (fun v : ℝ ↦ Real.smoothTransition ((2 + v) * (2 / 3))) :=
    fun _ _ _ ↦ Real.smoothTransition.monotone (by linarith)
  have heq : bumpUnit =ᶠ[𝓝 u] fun v : ℝ ↦ Real.smoothTransition ((2 + v) * (2 / 3)) :=
    Filter.eventually_of_mem (Iio_mem_nhds hu) fun v hv ↦ by
      rw [bumpUnit_apply, Real.smoothTransition.one_of_one_le (x := (2 - v) * (2 / 3))
        (by linarith [Set.mem_Iio.mp hv]), one_mul]
  rw [heq.deriv_eq]; exact hg.deriv_nonneg

private lemma deriv_bumpUnit_nonpos_of_gt {u : ℝ} (hu : -(1 / 2 : ℝ) < u) :
    deriv bumpUnit u ≤ 0 := by
  have hd := (contDiff_bumpUnit.differentiable (by simp) (-u)).hasDerivAt.comp u (hasDerivAt_neg u)
  rw [show bumpUnit ∘ Neg.neg = bumpUnit from funext bumpUnit_neg] at hd
  rw [hd.deriv, mul_neg_one, neg_nonpos]; exact deriv_bumpUnit_nonneg_of_lt (by linarith)

private lemma deriv_bumpUnit_eq_zero_of_abs_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    deriv bumpUnit u = 0 :=
  IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall fun v ↦
    (bumpUnit_le_one v).trans_eq (bumpUnit_eq_one hu).symm)

private lemma deriv_bumpUnit_eq_zero_of_two_le {u : ℝ} (hu : 2 ≤ |u|) :
    deriv bumpUnit u = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun v ↦
    (bumpUnit_eq_zero hu).trans_le (bumpUnit_nonneg v))

private lemma abs_ge_two_of_notMem_Icc {u : ℝ} (h : u ∉ Set.Icc (-2 : ℝ) 2) : 2 ≤ |u| := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
  exact h.elim (fun h ↦ le_trans (by linarith) (neg_le_abs u))
    (fun h ↦ le_trans h.le (le_abs_self u))

private lemma hasCompactSupport_abs_deriv_bumpUnit :
    HasCompactSupport (fun u : ℝ ↦ |deriv bumpUnit u|) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
    fun u hu ↦ by_contra fun hm ↦ hu (by dsimp only; rw [deriv_bumpUnit_eq_zero_of_two_le
      (abs_ge_two_of_notMem_Icc hm), abs_zero])

private lemma integral_abs_deriv_bumpUnit : ∫ u : ℝ, |deriv bumpUnit u| = 2 := by
  have hcont : Continuous (deriv bumpUnit) := contDiff_bumpUnit.continuous_deriv (by simp)
  have heq : ∫ u : ℝ, |deriv bumpUnit u| = ∫ u in Set.Ioc (-2 : ℝ) 2, |deriv bumpUnit u| := by
    symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_
    have hge : 2 ≤ |u| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hu
      exact hu.elim (fun h ↦ le_trans (by linarith) (neg_le_abs u))
        (fun h ↦ le_trans h.le (le_abs_self u))
    rw [deriv_bumpUnit_eq_zero_of_two_le hge, abs_zero]
  rw [heq, ← intervalIntegral.integral_of_le (by norm_num)]
  have hs1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.abs.intervalIntegrable (μ := volume) (-2) (-(1 / 2)))
    (hcont.abs.intervalIntegrable (μ := volume) (-(1 / 2)) 2)
  have hs2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont.abs.intervalIntegrable (μ := volume) (-(1 / 2)) (1 / 2))
    (hcont.abs.intervalIntegrable (μ := volume) (1 / 2) 2)
  have hL : ∫ u in (-2 : ℝ)..(-(1 / 2)), |deriv bumpUnit u| = 1 := by
    have hcongr : ∫ u in (-2 : ℝ)..(-(1 / 2)), |deriv bumpUnit u| =
        ∫ u in (-2 : ℝ)..(-(1 / 2)), deriv bumpUnit u :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hu
        exact abs_of_nonneg (deriv_bumpUnit_nonneg_of_lt (by linarith [hu.2]))
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ (contDiff_bumpUnit.differentiable (by simp) u).hasDerivAt)
        (hcont.intervalIntegrable (μ := volume) _ _),
      bumpUnit_eq_one (by norm_num), bumpUnit_eq_zero (by norm_num), sub_zero]
  have hM : ∫ u in (-(1 / 2) : ℝ)..(1 / 2), |deriv bumpUnit u| = 0 := by
    have hcongr : ∫ u in (-(1 / 2) : ℝ)..(1 / 2), |deriv bumpUnit u| =
        ∫ _ in (-(1 / 2) : ℝ)..(1 / 2), (0 : ℝ) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hu
        rw [deriv_bumpUnit_eq_zero_of_abs_le (abs_le.mpr hu), abs_zero]
    rw [hcongr, intervalIntegral.integral_zero]
  have hR : ∫ u in (1 / 2 : ℝ)..2, |deriv bumpUnit u| = 1 := by
    have hcongr : ∫ u in (1 / 2 : ℝ)..2, |deriv bumpUnit u| =
        ∫ u in (1 / 2 : ℝ)..2, (-deriv bumpUnit u) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hu
        exact abs_of_nonpos (deriv_bumpUnit_nonpos_of_gt (by linarith [hu.1]))
    rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ (contDiff_bumpUnit.differentiable (by simp) u).hasDerivAt)
        (hcont.intervalIntegrable (μ := volume) _ _),
      bumpUnit_eq_zero (by norm_num), bumpUnit_eq_one (by norm_num)]; norm_num
  linarith

end BumpUnit

/-! ### 2. 3D Coordinate Fubini, Rescaled 1D Integrals, and Product Operator-Norm Bounds -/

section MeasureAndNormHelpers

private def e3MeasEquiv : E3 ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) MeasurableEquiv.finTwoArrow))

private lemma measurePreserving_e3MeasEquiv : MeasurePreserving e3MeasEquiv volume volume := by
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).trans ?_)
  rw [Measure.volume_eq_prod]
  exact (MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)

private lemma e3MeasEquiv_apply (x : E3) : e3MeasEquiv x = (x 0, (x 1, x 2)) := rfl

private lemma e3MeasEquiv_symm_apply (q : ℝ × (ℝ × ℝ)) :
    e3MeasEquiv.symm q = q.1 • e0 + q.2.1 • e1 + q.2.2 • e2 := by
  refine e3MeasEquiv.symm_apply_eq.mpr (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [e3MeasEquiv_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      e0_apply, e1_apply, e2_apply, mul_one, mul_zero, add_zero, zero_add]

/-- Coordinate-splitting integrability equivalence on `E3`. -/
lemma integrable_e3_iff {f : E3 → ℝ} :
    Integrable f volume ↔
      Integrable (fun q : ℝ × (ℝ × ℝ) ↦ f (q.1 • e0 + q.2.1 • e1 + q.2.2 • e2))
        (volume.prod volume) := by
  rw [← Measure.volume_eq_prod, ← (measurePreserving_e3MeasEquiv.symm.integrable_comp_emb
    e3MeasEquiv.symm.measurableEmbedding)]
  exact integrable_congr (ae_of_all _ fun q ↦ by simp only [Function.comp_apply,
    e3MeasEquiv_symm_apply])

/-- Symmetric Fubini splitting along `(e1, e2)` then `e0` on `E3`. -/
lemma integral_E3_eq_iterated_symm {f : E3 → ℝ} (hf : Integrable f volume) :
    ∫ x : E3, f x = ∫ p : ℝ × ℝ, ∫ r : ℝ, f (r • e0 + p.1 • e1 + p.2 • e2) := by
  have hcomp : ∫ x : E3, f x = ∫ q : ℝ × (ℝ × ℝ), f (e3MeasEquiv.symm q) :=
    (measurePreserving_e3MeasEquiv.symm.integral_comp' f).symm
  simp_rw [e3MeasEquiv_symm_apply] at hcomp
  rw [hcomp, Measure.volume_eq_prod, integral_prod_symm _ (integrable_e3_iff.mp hf)]

/-- Iterated Fubini splitting in the order `e0`, `e2`, `e1` on `E3`. -/
lemma integral_E3_eq_iterated_coord {f : E3 → ℝ} (hf : Integrable f volume) :
    ∫ p : E3, f p = ∫ q₀ : ℝ, ∫ q₂ : ℝ, ∫ p₁ : ℝ, f (q₀ • e0 + p₁ • e1 + q₂ • e2) := by
  have hcomp_q := integrable_e3_iff.mp hf
  have hcomp : ∫ p : E3, f p = ∫ q : ℝ × (ℝ × ℝ), f (q.1 • e0 + q.2.1 • e1 + q.2.2 • e2) := by
    rw [← measurePreserving_e3MeasEquiv.symm.integral_comp' f]
    exact integral_congr_ae (ae_of_all _ fun q ↦ by simp only [e3MeasEquiv_symm_apply])
  rw [hcomp, Measure.volume_eq_prod, integral_prod _ hcomp_q]
  refine integral_congr_ae ?_
  filter_upwards [hcomp_q.prod_right_ae] with q₀ hq₀_int
  exact integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact hq₀_int)

/-- Outer integrability for the `(e2, e1)` slice integral on `E3`. -/
lemma integrable_E3_iterated_coord {f : E3 → ℝ} (hf : Integrable f volume) :
    Integrable (fun q₀ : ℝ ↦ ∫ q₂ : ℝ, ∫ p₁ : ℝ, f (q₀ • e0 + p₁ • e1 + q₂ • e2)) volume := by
  have hcomp_q := integrable_e3_iff.mp hf
  refine hcomp_q.integral_prod_left.congr ?_
  filter_upwards [hcomp_q.prod_right_ae] with q₀ hq₀_int
  exact integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact hq₀_int)

private lemma integral_E3_prod_mul (g₀ g₁ g₂ : ℝ → ℝ) :
    ∫ x : E3, g₀ (x 0) * g₁ (x 1) * g₂ (x 2) =
      (∫ u : ℝ, g₀ u) * (∫ u : ℝ, g₁ u) * (∫ u : ℝ, g₂ u) := by
  have hcomp : ∫ x : E3, g₀ (x 0) * g₁ (x 1) * g₂ (x 2) =
      ∫ q : ℝ × (ℝ × ℝ), g₀ q.1 * (g₁ q.2.1 * g₂ q.2.2) := by
    rw [← measurePreserving_e3MeasEquiv.integral_comp'
      (fun q : ℝ × (ℝ × ℝ) ↦ g₀ q.1 * (g₁ q.2.1 * g₂ q.2.2))]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by simp only [e3MeasEquiv_apply, mul_assoc])
  rw [hcomp, Measure.volume_eq_prod, integral_prod_mul g₀ (fun p : ℝ × ℝ ↦ g₁ p.1 * g₂ p.2),
    Measure.volume_eq_prod, integral_prod_mul g₁ g₂, mul_assoc]

private lemma integrable_tensor6 {c : ℝ} {fx₀ fx₁ fx₂ gp₀ gp₁ gp₂ : ℝ → ℝ}
    (hx₀ : Integrable fx₀ volume) (hx₁ : Integrable fx₁ volume) (hx₂ : Integrable fx₂ volume)
    (hp₀ : Integrable gp₀ volume) (hp₁ : Integrable gp₁ volume) (hp₂ : Integrable gp₂ volume) :
    Integrable (fun q : E3 × E3 ↦
      c * fx₀ (q.1 0) * fx₁ (q.1 1) * fx₂ (q.1 2) * gp₀ (q.2 0) * gp₁ (q.2 1) * gp₂ (q.2 2))
      volume := by
  have int3 : ∀ f₀ f₁ f₂ : ℝ → ℝ, Integrable f₀ volume → Integrable f₁ volume →
      Integrable f₂ volume → Integrable (fun x : E3 ↦ f₀ (x 0) * f₁ (x 1) * f₂ (x 2)) volume :=
    fun f₀ f₁ f₂ h₀ h₁ h₂ ↦ by
      have h12 : Integrable (fun p : ℝ × ℝ ↦ f₁ p.1 * f₂ p.2) volume := by
        rw [Measure.volume_eq_prod]; exact h₁.mul_prod h₂
      have hq : Integrable (fun q : ℝ × (ℝ × ℝ) ↦ f₀ q.1 * (f₁ q.2.1 * f₂ q.2.2)) volume := by
        rw [Measure.volume_eq_prod]; exact h₀.mul_prod h12
      exact ((measurePreserving_e3MeasEquiv.integrable_comp_emb
        e3MeasEquiv.measurableEmbedding).mpr hq).congr
        (ae_of_all _ fun x ↦ by simp only [Function.comp_apply, e3MeasEquiv_apply, mul_assoc])
  rw [Measure.volume_eq_prod]
  exact (((int3 _ _ _ hx₀ hx₁ hx₂).const_mul c).mul_prod (int3 _ _ _ hp₀ hp₁ hp₂)).congr
    (ae_of_all _ fun q ↦ by ring)

private lemma integral_tensor6 (a : ℝ) (fx₀ fx₁ fx₂ gp₀ gp₁ gp₂ : ℝ → ℝ) :
    ∫ q : E3 × E3, a * fx₀ (q.1 0) * fx₁ (q.1 1) * fx₂ (q.1 2) *
        gp₀ (q.2 0) * gp₁ (q.2 1) * gp₂ (q.2 2) =
      a * ((∫ u : ℝ, fx₀ u) * (∫ u : ℝ, fx₁ u) * (∫ u : ℝ, fx₂ u) *
        (∫ u : ℝ, gp₀ u) * (∫ u : ℝ, gp₁ u) * (∫ u : ℝ, gp₂ u)) := by
  have heq : (fun q : E3 × E3 ↦ a * fx₀ (q.1 0) * fx₁ (q.1 1) * fx₂ (q.1 2) *
      gp₀ (q.2 0) * gp₁ (q.2 1) * gp₂ (q.2 2)) = fun q ↦
      (a * (fx₀ (q.1 0) * fx₁ (q.1 1) * fx₂ (q.1 2))) *
        (gp₀ (q.2 0) * gp₁ (q.2 1) * gp₂ (q.2 2)) := funext fun q ↦ by ring
  rw [heq, Measure.volume_eq_prod, integral_prod_mul (fun x : E3 ↦
      a * (fx₀ (x 0) * fx₁ (x 1) * fx₂ (x 2))) (fun p : E3 ↦ gp₀ (p 0) * gp₁ (p 1) * gp₂ (p 2)),
    integral_const_mul, integral_E3_prod_mul, integral_E3_prod_mul]; ring

/-- Integrability of an affine-rescaled compactly supported continuous function on `ℝ`. -/
lemma integrable_bump_rescaled {g : ℝ → ℝ} (hc_cont : Continuous g)
    (hgs : HasCompactSupport g) {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    Integrable (fun u : ℝ ↦ g (c * (u - s))) volume := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp hgs.isCompact.isBounded
  refine (hc_cont.comp (continuous_const.mul (continuous_id.sub continuous_const)))
    |>.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall s (R / |c|)) fun u hu ↦ by_contra fun hm ↦ by
        rw [Metric.mem_closedBall, Real.dist_eq, not_le, div_lt_iff₀ (abs_pos.mpr hc),
          mul_comm, ← abs_mul] at hm
        exact hu (image_eq_zero_of_notMem_tsupport (f := g) (x := c * (u - s)) fun hts ↦ by
          have := hR hts; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this; linarith))

/-- Change-of-variables formula for an affine-rescaled 1D integral. -/
lemma integral_bump_rescaled (g : ℝ → ℝ) {c : ℝ} (hc : 0 < c) (s : ℝ) :
    ∫ u : ℝ, g (c * (u - s)) = c⁻¹ * ∫ u : ℝ, g u := by
  have h1 : ∫ u : ℝ, g (c * (u - s)) = ∫ u : ℝ, g (c * u) :=
    integral_sub_right_eq_self (fun u : ℝ ↦ g (c * u)) s
  have h2 := Measure.integral_comp_smul (μ := (volume : Measure ℝ)) g c
  rw [Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hc), smul_eq_mul] at h2
  exact h1.trans h2

private lemma norm_clm_prod_le_sum_basis (L : E3 × E3 →L[ℝ] ℝ) :
    ‖L‖ ≤ |L (e0, 0)| + |L (e1, 0)| + |L (e2, 0)| + |L (0, e0)| + |L (0, e1)| + |L (0, e2)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have hw : w = w.1 0 • (e0, (0 : E3)) + w.1 1 • (e1, (0 : E3)) + w.1 2 • (e2, (0 : E3)) +
      w.2 0 • ((0 : E3), e0) + w.2 1 • ((0 : E3), e1) + w.2 2 • ((0 : E3), e2) := by
    ext1
    · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero]; exact eq_fin_three w.1
    · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add]; exact eq_fin_three w.2
  have hx : ∀ i : Fin 3, |w.1 i| ≤ ‖w‖ := fun i ↦
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w.1 i : |w.1 i| ≤ ‖w.1‖).trans
      (norm_fst_le w)
  have hp : ∀ i : Fin 3, |w.2 i| ≤ ‖w‖ := fun i ↦
    (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le w.2 i : |w.2 i| ≤ ‖w.2‖).trans
      (norm_snd_le w)
  rw [Real.norm_eq_abs]; conv_lhs => rw [hw]
  simp only [map_add, map_smul, smul_eq_mul]
  calc _ ≤ |w.1 0 * L (e0, 0)| + |w.1 1 * L (e1, 0)| + |w.1 2 * L (e2, 0)| +
        |w.2 0 * L (0, e0)| + |w.2 1 * L (0, e1)| + |w.2 2 * L (0, e2)| :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          (abs_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
    _ ≤ ‖w‖ * |L (e0, 0)| + ‖w‖ * |L (e1, 0)| + ‖w‖ * |L (e2, 0)| +
        ‖w‖ * |L (0, e0)| + ‖w‖ * |L (0, e1)| + ‖w‖ * |L (0, e2)| := by
        simp_rw [abs_mul]; gcongr; exacts [hx 0, hx 1, hx 2, hp 0, hp 1, hp 2]
    _ = _ := by ring

/-- Euclidean split norm bound `√(‖L ∘ inl‖² + ‖L ∘ inr‖²) ≤ ‖L‖` on `E3 × E3 →L[ℝ] ℝ`. -/
lemma sqrt_norm_fderiv_split_le (L : E3 × E3 →L[ℝ] ℝ) :
    Real.sqrt (‖L.comp (ContinuousLinearMap.inl ℝ E3 E3)‖ ^ 2 +
      ‖L.comp (ContinuousLinearMap.inr ℝ E3 E3)‖ ^ 2) ≤ ‖L‖ := by
  let Lx := L.comp (ContinuousLinearMap.inl ℝ E3 E3)
  let Lp := L.comp (ContinuousLinearMap.inr ℝ E3 E3)
  have heval : ∀ M : E3 →L[ℝ] ℝ, ∃ u : E3, ‖u‖ ≤ 1 ∧ M u = ‖M‖ := fun M ↦ by
    by_cases h0 : ‖M‖ = 0
    · exact ⟨0, by simp, by rw [h0, norm_eq_zero.mp h0]; simp⟩
    · let g := (InnerProductSpace.toDual ℝ E3).symm M
      have hg : ‖g‖ = ‖M‖ := (InnerProductSpace.toDual ℝ E3).symm.norm_map M
      refine ⟨(‖M‖)⁻¹ • g, ?_, ?_⟩
      · simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg M)), hg,
          inv_mul_cancel₀ h0, le_rfl]
      · have hrepr : ∀ y : E3, M y = ⟪g, y⟫_ℝ := fun y ↦ by
          have h := congrArg (fun f : StrongDual ℝ E3 ↦ f y)
            ((InnerProductSpace.toDual ℝ E3).apply_symm_apply M)
          simpa only [InnerProductSpace.toDual_apply_apply] using h.symm
        simp only [hrepr, inner_smul_right, real_inner_self_eq_norm_sq, hg]; field_simp [h0]
  obtain ⟨u, hu_norm, hLx⟩ := heval Lx
  obtain ⟨v, hv_norm, hLp⟩ := heval Lp
  have hsum : ‖Lx‖ + ‖Lp‖ ≤ ‖L‖ := calc
    ‖Lx‖ + ‖Lp‖ = Lx u + Lp v := by rw [hLx, hLp]
    _ = L (u, v) := by
        rw [show (u, v) = ContinuousLinearMap.inl ℝ E3 E3 u +
            ContinuousLinearMap.inr ℝ E3 E3 v from by ext <;> simp, map_add]; rfl
    _ ≤ ‖L‖ * ‖(u, v)‖ := (Real.le_norm_self _).trans (ContinuousLinearMap.le_opNorm L (u, v))
    _ ≤ ‖L‖ * 1 := mul_le_mul_of_nonneg_left (by rw [Prod.norm_def]; exact max_le hu_norm hv_norm)
        (norm_nonneg L)
    _ = ‖L‖ := mul_one _
  exact (Real.sqrt_le_iff.mpr ⟨by positivity,
    by nlinarith [norm_nonneg Lx, norm_nonneg Lp]⟩).trans hsum

end MeasureAndNormHelpers

/-! ### 3. Scaled Tensor-Product Initial Data and RHS Upper Bound -/

section TransverseBumpData

/-- Scaled smooth tensor-product initial datum adapted to the transverse compression scales
`L_y = P ^ (-(11 / 4 : ℝ))`, `L_q = P ^ (-(1 / 2 : ℝ))`, and `R_⊥ = P ^ (4 : ℝ)`. -/
@[expose, nolint defsWithUnderscore] def transverseBumpData (ε P : ℝ) (x p : E3) : ℝ :=
  let L_y := P ^ (-(11 / 4 : ℝ)); let L_q := P ^ (-(1 / 2 : ℝ)); let R_perp := P ^ (4 : ℝ)
  ε * bumpUnit (x 0 / L_y) * bumpUnit (x 1 / R_perp) * bumpUnit (x 2 / R_perp) *
    bumpUnit (2 * (p 0 - P) / L_q) * bumpUnit (2 * p 1 / L_q) * bumpUnit (2 * p 2 / L_q)

/-- Unapplied definitional equality for `transverseBumpData`. -/
lemma transverseBumpData_def (ε P : ℝ) : transverseBumpData ε P = fun x p : E3 ↦
    let L_y := P ^ (-(11 / 4 : ℝ)); let L_q := P ^ (-(1 / 2 : ℝ)); let R_perp := P ^ (4 : ℝ)
    ε * bumpUnit (x 0 / L_y) * bumpUnit (x 1 / R_perp) * bumpUnit (x 2 / R_perp) *
      bumpUnit (2 * (p 0 - P) / L_q) * bumpUnit (2 * p 1 / L_q) * bumpUnit (2 * p 2 / L_q) := rfl

/-- Pointwise evaluation formula for `transverseBumpData`. -/
@[simp, grind =] lemma transverseBumpData_apply (ε P : ℝ) (x p : E3) :
    transverseBumpData ε P x p =
      ε * bumpUnit (x 0 / P ^ (-(11 / 4 : ℝ))) * bumpUnit (x 1 / P ^ (4 : ℝ)) *
        bumpUnit (x 2 / P ^ (4 : ℝ)) * bumpUnit (2 * (p 0 - P) / P ^ (-(1 / 2 : ℝ))) *
        bumpUnit (2 * p 1 / P ^ (-(1 / 2 : ℝ))) * bumpUnit (2 * p 2 / P ^ (-(1 / 2 : ℝ))) := rfl

/-- Smoothness (`ContDiff ℝ ∞`) of `Function.uncurry (transverseBumpData ε P)`. -/
lemma contDiff_transverseBumpData (ε P : ℝ) :
    ContDiff ℝ ∞ (Function.uncurry (transverseBumpData ε P)) := by
  have hcx : ∀ i : Fin 3, ContDiff ℝ ∞ (fun q : E3 × E3 ↦ q.1 i) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).comp
      (ContinuousLinearMap.fst ℝ E3 E3)).contDiff
  have hcp : ∀ i : Fin 3, ContDiff ℝ ∞ (fun q : E3 × E3 ↦ q.2 i) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).comp
      (ContinuousLinearMap.snd ℝ E3 E3)).contDiff
  change ContDiff ℝ ∞ (fun q : E3 × E3 ↦
    ε * bumpUnit (q.1 0 / P ^ (-(11 / 4 : ℝ))) * bumpUnit (q.1 1 / P ^ (4 : ℝ)) *
      bumpUnit (q.1 2 / P ^ (4 : ℝ)) * bumpUnit (2 * (q.2 0 - P) / P ^ (-(1 / 2 : ℝ))) *
      bumpUnit (2 * q.2 1 / P ^ (-(1 / 2 : ℝ))) * bumpUnit (2 * q.2 2 / P ^ (-(1 / 2 : ℝ))))
  exact ((((((contDiff_const.mul (contDiff_bumpUnit.comp ((hcx 0).div_const _))).mul
    (contDiff_bumpUnit.comp ((hcx 1).div_const _))).mul
    (contDiff_bumpUnit.comp ((hcx 2).div_const _))).mul
    (contDiff_bumpUnit.comp
      ((contDiff_const.mul ((hcp 0).sub contDiff_const)).div_const _))).mul
    (contDiff_bumpUnit.comp ((contDiff_const.mul (hcp 1)).div_const _))).mul
    (contDiff_bumpUnit.comp ((contDiff_const.mul (hcp 2)).div_const _)))

/-- Nonnegativity of `transverseBumpData ε P` for `0 ≤ ε`. -/
lemma transverseBumpData_nonneg {ε : ℝ} (hε : 0 ≤ ε) (P : ℝ) (x p : E3) :
    0 ≤ transverseBumpData ε P x p := by
  rw [transverseBumpData_apply]
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hε
    (bumpUnit_nonneg _)) (bumpUnit_nonneg _)) (bumpUnit_nonneg _)) (bumpUnit_nonneg _))
    (bumpUnit_nonneg _)) (bumpUnit_nonneg _)

/-- Coordinate support bounds on `transverseBumpData ε P x p ≠ 0` for `0 < P`. -/
lemma transverseBumpData_support_bounds {ε P : ℝ} (hP : 0 < P) {x p : E3}
    (h : transverseBumpData ε P x p ≠ 0) :
    |x 0| < 2 * P ^ (-(11 / 4 : ℝ)) ∧ |x 1| < 2 * P ^ (4 : ℝ) ∧ |x 2| < 2 * P ^ (4 : ℝ) ∧
      |p 0 - P| < P ^ (-(1 / 2 : ℝ)) ∧ |p 1| < P ^ (-(1 / 2 : ℝ)) ∧
      |p 2| < P ^ (-(1 / 2 : ℝ)) := by
  rw [transverseBumpData_apply] at h
  have hL_y := Real.rpow_pos_of_pos hP (-(11 / 4 : ℝ))
  have hL_q := Real.rpow_pos_of_pos hP (-(1 / 2 : ℝ))
  have hR := Real.rpow_pos_of_pos hP (4 : ℝ)
  have h5 := left_ne_zero_of_mul h; have h4 := left_ne_zero_of_mul h5
  have h3 := left_ne_zero_of_mul h4; have h2 := left_ne_zero_of_mul h3
  have h1 := left_ne_zero_of_mul h2
  have hx0 := lt_two_of_bumpUnit_ne_zero (right_ne_zero_of_mul h1)
  have hx1 := lt_two_of_bumpUnit_ne_zero (right_ne_zero_of_mul h2)
  have hx2 := lt_two_of_bumpUnit_ne_zero (right_ne_zero_of_mul h3)
  have hp0 := lt_two_of_bumpUnit_ne_zero (right_ne_zero_of_mul h4)
  have hp1 := lt_two_of_bumpUnit_ne_zero (right_ne_zero_of_mul h5)
  have hp2 := lt_two_of_bumpUnit_ne_zero (right_ne_zero_of_mul h)
  rw [abs_div, abs_of_pos hL_y, div_lt_iff₀ hL_y] at hx0
  rw [abs_div, abs_of_pos hR, div_lt_iff₀ hR] at hx1 hx2
  rw [abs_div, abs_of_pos hL_q, div_lt_iff₀ hL_q, abs_mul, abs_of_pos zero_lt_two] at hp0 hp1 hp2
  exact ⟨hx0, hx1, hx2, by linarith, by linarith, by linarith⟩

/-- Explicit closed-ball support bound for `Function.uncurry (transverseBumpData ε P)`. -/
lemma transverseBumpData_support_subset {ε P : ℝ} (hP : 0 < P) :
    Function.support (Function.uncurry (transverseBumpData ε P)) ⊆
      Metric.closedBall (0 : E3 × E3)
        (2 * P ^ (-(11 / 4 : ℝ)) + 4 * P ^ (4 : ℝ) + P + 3 * P ^ (-(1 / 2 : ℝ)) + 1) := by
  intro q hq; rw [Function.mem_support] at hq
  obtain ⟨hx0, hx1, hx2, hp0, hp1, hp2⟩ := transverseBumpData_support_bounds hP hq
  have hp0_abs : |q.2 0| ≤ P + P ^ (-(1 / 2 : ℝ)) := by
    have := abs_add_le (q.2 0 - P) P; rw [sub_add_cancel, abs_of_pos hP] at this; linarith
  have hL_y := Real.rpow_pos_of_pos hP (-(11 / 4 : ℝ))
  have hL_q := Real.rpow_pos_of_pos hP (-(1 / 2 : ℝ))
  have hR := Real.rpow_pos_of_pos hP (4 : ℝ)
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le ((norm_E3_le_sum_abs q.1).trans (by linarith))
    ((norm_E3_le_sum_abs q.2).trans (by linarith))

/-- Compact support of `Function.uncurry (transverseBumpData ε P)` for `0 < P`. -/
lemma hasCompactSupport_transverseBumpData (ε : ℝ) {P : ℝ} (hP : 0 < P) :
    HasCompactSupport (Function.uncurry (transverseBumpData ε P)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _)
    (transverseBumpData_support_subset hP)

/-- Amplitude scaling yielding `IsSmallInitialData 4 η (transverseBumpData ε P)` for `η, P > 0`. -/
lemma exists_isSmallInitialData_transverseBumpData {η P : ℝ} (hη : 0 < η) (hP : 0 < P) :
    ∃ ε : ℝ, 0 < ε ∧ IsSmallInitialData 4 η (transverseBumpData ε P) := by
  let g : E3 × E3 → ℝ := Function.uncurry (transverseBumpData 1 P)
  have hg_cd : ContDiff ℝ ∞ g := contDiff_transverseBumpData 1 P
  let R : ℝ := 2 * P ^ (-(11 / 4 : ℝ)) + 4 * P ^ (4 : ℝ) + P + 3 * P ^ (-(1 / 2 : ℝ)) + 1
  have hg_tsupp : tsupport g ⊆ Metric.closedBall (0 : E3 × E3) R :=
    closure_minimal (transverseBumpData_support_subset hP) Metric.isClosed_closedBall
  let W : E3 × E3 → ℝ := fun q ↦
    TauCeti.PDE.japaneseBracket q.1 ^ (4 : ℝ) * TauCeti.PDE.japaneseBracket q.2 ^ 8 * |g q| +
      TauCeti.PDE.japaneseBracket q.1 ^ (4 : ℝ) * TauCeti.PDE.japaneseBracket q.2 ^ 9 *
        ‖fderiv ℝ g q‖
  have hjb : Continuous (TauCeti.PDE.japaneseBracket : E3 → ℝ) :=
    TauCeti.PDE.contDiff_japaneseBracket.continuous
  have hjb_pow : ∀ k : ℕ, Continuous (fun q : E3 × E3 ↦
      TauCeti.PDE.japaneseBracket q.1 ^ (4 : ℝ) * TauCeti.PDE.japaneseBracket q.2 ^ k) :=
    fun k ↦ ((hjb.comp continuous_fst).rpow_const
      (fun _ ↦ Or.inl (TauCeti.PDE.japaneseBracket_pos _).ne')).mul
      ((hjb.comp continuous_snd).pow k)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : E3 × E3) R).exists_bound_of_continuousOn
    (((hjb_pow 8).mul hg_cd.continuous.abs).add
      ((hjb_pow 9).mul (hg_cd.continuous_fderiv (by simp)).norm)).continuousOn
  set M₁ : ℝ := max M 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hW_le : ∀ q : E3 × E3, W q ≤ M₁ := fun q ↦ by
    by_cases hq : q ∈ Metric.closedBall (0 : E3 × E3) R
    · exact (le_abs_self _).trans ((hM q hq).trans (le_max_left _ _))
    · have hg0 : g q = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hq (hg_tsupp h)
      have hfd0 : fderiv ℝ g q = 0 := by_contra fun hne ↦
        hq (hg_tsupp (support_fderiv_subset ℝ (Function.mem_support.mpr hne)))
      simpa only [W, hg0, abs_zero, mul_zero, hfd0, norm_zero, add_zero] using hM₁_pos.le
  set ε : ℝ := η / M₁
  have hε_pos : 0 < ε := div_pos hη hM₁_pos
  refine ⟨ε, hε_pos, (contDiff_transverseBumpData ε P).of_le (by simp),
    transverseBumpData_nonneg hε_pos.le P, fun x p ↦ ?_⟩
  have heq : Function.uncurry (transverseBumpData ε P) = fun q ↦ ε * g q := by
    ext ⟨y, v⟩; simp only [Function.uncurry_apply_pair, g, transverseBumpData_apply]; ring
  have hfd : fderiv ℝ (Function.uncurry (transverseBumpData ε P)) (x, p) =
      ε • fderiv ℝ g (x, p) := by
    rw [heq]; exact ((hg_cd.differentiable (by simp) (x, p)).hasFDerivAt.const_smul ε).fderiv
  rw [hfd, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos,
    show |transverseBumpData ε P x p| = ε * |g (x, p)| by
      rw [show transverseBumpData ε P x p = ε * g (x, p) from congrFun heq (x, p),
        abs_mul, abs_of_pos hε_pos]]
  calc _ = ε * W (x, p) := by dsimp only [W]; ring
    _ ≤ ε * M₁ := mul_le_mul_of_nonneg_left (hW_le (x, p)) hε_pos.le
    _ = η := by dsimp [ε]; field_simp [hM₁_pos.ne']

private lemma abs_fderiv_comp_bump_line {f : E3 × E3 → ℝ} (hf : ContDiff ℝ ∞ f)
    {C a c : ℝ} (hC : 0 ≤ C) (hc : 0 < c) {q v : E3 × E3}
    (hline : ∀ r : ℝ, f (q + r • v) = C * bumpUnit (c * (a + r))) :
    |fderiv ℝ f q v| = (C * c) * |deriv bumpUnit (c * a)| := by
  have hlin : HasDerivAt (fun r : ℝ ↦ q + r • v) v 0 :=
    ((hasDerivAt_const (0 : ℝ) q).add ((hasDerivAt_id (0 : ℝ)).smul_const v)).congr_deriv
      (by rw [zero_add, one_smul])
  have hf0 : HasFDerivAt f (fderiv ℝ f q) (q + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact (hf.differentiable (by simp) q).hasFDerivAt
  have haff : HasDerivAt (fun r : ℝ ↦ c * (a + r)) c 0 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ a + r) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add a
    simpa only [mul_one] using h1.const_mul c
  have hbu := (((contDiff_bumpUnit.differentiable (by simp)
    (c * (a + 0))).hasDerivAt).comp 0 haff).const_mul C
  rw [add_zero] at hbu
  rw [(hf0.comp_hasDerivAt 0 hlin).unique ((funext hline) ▸ hbu),
    show C * (deriv bumpUnit (c * a) * c) = (C * c) * deriv bumpUnit (c * a) by ring,
    abs_mul, abs_of_nonneg (mul_nonneg hC hc.le)]

/-- Sharp $L^1(\mathbb{R}^6)$ gradient upper bound for `transverseBumpData ε P`. -/
lemma rhs_integral_norm_fderiv_le {ε P : ℝ} (hε : 0 ≤ ε) (hP : 1 ≤ P) :
    let L_q := P ^ (-(1 / 2 : ℝ)); let R_perp := P ^ (4 : ℝ)
    let I₀ := ∫ u : ℝ, bumpUnit u
    let M_perp := (R_perp * I₀) ^ 2; let M_q := ((L_q / 2) * I₀) ^ 3
    ∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry (transverseBumpData ε P)) q‖ ≤
      ε * M_perp * M_q * (2 + 16 * P ^ (-(9 / 4 : ℝ))) := by
  intro L_q R_perp I₀ M_perp M_q
  let L_y := P ^ (-(11 / 4 : ℝ))
  have hP_pos : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hL_y : 0 < L_y := Real.rpow_pos_of_pos hP_pos _
  have hL_q : 0 < L_q := Real.rpow_pos_of_pos hP_pos _
  have hR_perp : 0 < R_perp := Real.rpow_pos_of_pos hP_pos _
  let f₀ := transverseBumpData ε P; have hf_cd := contDiff_transverseBumpData ε P
  let b₀ : ℝ → ℝ := fun u ↦ bumpUnit (L_y⁻¹ * (u - 0))
  let bR : ℝ → ℝ := fun u ↦ bumpUnit (R_perp⁻¹ * (u - 0))
  let bP : ℝ → ℝ := fun u ↦ bumpUnit ((2 / L_q) * (u - P))
  let bq : ℝ → ℝ := fun u ↦ bumpUnit ((2 / L_q) * (u - 0))
  let d₀ : ℝ → ℝ := fun u ↦ |deriv bumpUnit (L_y⁻¹ * (u - 0))|
  let dR : ℝ → ℝ := fun u ↦ |deriv bumpUnit (R_perp⁻¹ * (u - 0))|
  let dP : ℝ → ℝ := fun u ↦ |deriv bumpUnit ((2 / L_q) * (u - P))|
  let dq : ℝ → ℝ := fun u ↦ |deriv bumpUnit ((2 / L_q) * (u - 0))|
  let F₀ := fun q : E3 × E3 ↦ (ε / L_y) * d₀ (q.1 0) * bR (q.1 1) * bR (q.1 2) *
    bP (q.2 0) * bq (q.2 1) * bq (q.2 2)
  let F₁ := fun q : E3 × E3 ↦ (ε / R_perp) * b₀ (q.1 0) * dR (q.1 1) * bR (q.1 2) *
    bP (q.2 0) * bq (q.2 1) * bq (q.2 2)
  let F₂ := fun q : E3 × E3 ↦ (ε / R_perp) * b₀ (q.1 0) * bR (q.1 1) * dR (q.1 2) *
    bP (q.2 0) * bq (q.2 1) * bq (q.2 2)
  let G₀ := fun q : E3 × E3 ↦ (2 * ε / L_q) * b₀ (q.1 0) * bR (q.1 1) * bR (q.1 2) *
    dP (q.2 0) * bq (q.2 1) * bq (q.2 2)
  let G₁ := fun q : E3 × E3 ↦ (2 * ε / L_q) * b₀ (q.1 0) * bR (q.1 1) * bR (q.1 2) *
    bP (q.2 0) * dq (q.2 1) * bq (q.2 2)
  let G₂ := fun q : E3 × E3 ↦ (2 * ε / L_q) * b₀ (q.1 0) * bR (q.1 1) * bR (q.1 2) *
    bP (q.2 0) * bq (q.2 1) * dq (q.2 2)
  have hbu := bumpUnit_nonneg
  have hCnn : ∀ {a₁ a₂ a₃ a₄ a₅ : ℝ}, 0 ≤ a₁ → 0 ≤ a₂ → 0 ≤ a₃ → 0 ≤ a₄ → 0 ≤ a₅ →
      0 ≤ ε * a₁ * a₂ * a₃ * a₄ * a₅ := fun ha₁ ha₂ ha₃ ha₄ ha₅ ↦ by positivity
  have hf_eq : ∀ q : E3 × E3, Function.uncurry f₀ q =
      ε * b₀ (q.1 0) * bR (q.1 1) * bR (q.1 2) * bP (q.2 0) * bq (q.2 1) * bq (q.2 2) := by
    rintro ⟨x, p⟩; simp only [Function.uncurry_apply_pair, f₀, transverseBumpData_apply,
      b₀, bR, bP, bq, sub_zero, L_y, R_perp, L_q]
    rw [show x 0 / P ^ (-(11 / 4 : ℝ)) = (P ^ (-(11 / 4 : ℝ)))⁻¹ * x 0 by ring,
      show x 1 / P ^ (4 : ℝ) = (P ^ (4 : ℝ))⁻¹ * x 1 by ring,
      show x 2 / P ^ (4 : ℝ) = (P ^ (4 : ℝ))⁻¹ * x 2 by ring,
      show 2 * (p 0 - P) / P ^ (-(1 / 2 : ℝ)) = 2 / P ^ (-(1 / 2 : ℝ)) * (p 0 - P) by ring,
      show 2 * p 1 / P ^ (-(1 / 2 : ℝ)) = 2 / P ^ (-(1 / 2 : ℝ)) * p 1 by ring,
      show 2 * p 2 / P ^ (-(1 / 2 : ℝ)) = 2 / P ^ (-(1 / 2 : ℝ)) * p 2 by ring]
  have hpt : ∀ q : E3 × E3,
      ‖fderiv ℝ (Function.uncurry f₀) q‖ ≤ F₀ q + F₁ q + F₂ q + G₀ q + G₁ q + G₂ q := by
    intro ⟨x, p⟩
    have hdx0 : |fderiv ℝ (Function.uncurry f₀) (x, p) (e0, 0)| = F₀ (x, p) := by
      refine (abs_fderiv_comp_bump_line hf_cd (C := ε * bR (x 1) * bR (x 2) * bP (p 0) *
          bq (p 1) * bq (p 2)) (a := x 0) (c := L_y⁻¹)
          (hCnn (hbu _) (hbu _) (hbu _) (hbu _) (hbu _)) (inv_pos.mpr hL_y) fun r ↦ ?_).trans
        (by dsimp only [F₀, d₀]; rw [sub_zero, div_eq_mul_inv]; ring)
      rw [hf_eq]; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
        add_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0_apply, mul_one, mul_zero]
      dsimp only [b₀]; rw [sub_zero]; ring
    have hdx1 : |fderiv ℝ (Function.uncurry f₀) (x, p) (e1, 0)| = F₁ (x, p) := by
      refine (abs_fderiv_comp_bump_line hf_cd (C := ε * b₀ (x 0) * bR (x 2) * bP (p 0) *
          bq (p 1) * bq (p 2)) (a := x 1) (c := R_perp⁻¹)
          (hCnn (hbu _) (hbu _) (hbu _) (hbu _) (hbu _)) (inv_pos.mpr hR_perp) fun r ↦ ?_).trans
        (by dsimp only [F₁, dR]; rw [sub_zero, div_eq_mul_inv]; ring)
      rw [hf_eq]; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
        add_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1_apply, mul_one, mul_zero]
      dsimp only [bR]; simp only [sub_zero]; ring
    have hdx2 : |fderiv ℝ (Function.uncurry f₀) (x, p) (e2, 0)| = F₂ (x, p) := by
      refine (abs_fderiv_comp_bump_line hf_cd (C := ε * b₀ (x 0) * bR (x 1) * bP (p 0) *
          bq (p 1) * bq (p 2)) (a := x 2) (c := R_perp⁻¹)
          (hCnn (hbu _) (hbu _) (hbu _) (hbu _) (hbu _)) (inv_pos.mpr hR_perp) fun r ↦ ?_).trans
        (by dsimp only [F₂, dR]; rw [sub_zero, div_eq_mul_inv]; ring)
      rw [hf_eq]; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
        add_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e2_apply, mul_one, mul_zero]
      dsimp only [bR]; simp only [sub_zero]; ring
    have hdp0 : |fderiv ℝ (Function.uncurry f₀) (x, p) (0, e0)| = G₀ (x, p) := by
      refine (abs_fderiv_comp_bump_line hf_cd (C := ε * b₀ (x 0) * bR (x 1) * bR (x 2) *
          bq (p 1) * bq (p 2)) (a := p 0 - P) (c := 2 / L_q)
          (hCnn (hbu _) (hbu _) (hbu _) (hbu _) (hbu _)) (div_pos zero_lt_two hL_q) fun r ↦
          ?_).trans (by dsimp only [G₀, dP]; ring)
      rw [hf_eq]; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
        add_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0_apply, mul_one, mul_zero]
      dsimp only [bP]; rw [show p 0 + r - P = p 0 - P + r by ring]; ring
    have hdp1 : |fderiv ℝ (Function.uncurry f₀) (x, p) (0, e1)| = G₁ (x, p) := by
      refine (abs_fderiv_comp_bump_line hf_cd (C := ε * b₀ (x 0) * bR (x 1) * bR (x 2) *
          bP (p 0) * bq (p 2)) (a := p 1) (c := 2 / L_q)
          (hCnn (hbu _) (hbu _) (hbu _) (hbu _) (hbu _)) (div_pos zero_lt_two hL_q) fun r ↦
          ?_).trans (by dsimp only [G₁, dq]; rw [sub_zero]; ring)
      rw [hf_eq]; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
        add_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e1_apply, mul_one, mul_zero]
      dsimp only [bq]; simp only [sub_zero]; ring
    have hdp2 : |fderiv ℝ (Function.uncurry f₀) (x, p) (0, e2)| = G₂ (x, p) := by
      refine (abs_fderiv_comp_bump_line hf_cd (C := ε * b₀ (x 0) * bR (x 1) * bR (x 2) *
          bP (p 0) * bq (p 1)) (a := p 2) (c := 2 / L_q)
          (hCnn (hbu _) (hbu _) (hbu _) (hbu _) (hbu _)) (div_pos zero_lt_two hL_q) fun r ↦
          ?_).trans (by dsimp only [G₂, dq]; rw [sub_zero]; ring)
      rw [hf_eq]; simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_zero,
        add_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e2_apply, mul_one, mul_zero]
      dsimp only [bq]; simp only [sub_zero]
    exact (norm_clm_prod_le_sum_basis _).trans_eq (by rw [hdx0, hdx1, hdx2, hdp0, hdp1, hdp2])
  have hc_b := contDiff_bumpUnit.continuous
  have hc_d := (contDiff_bumpUnit.continuous_deriv (by simp)).abs
  have hib₀ := integrable_bump_rescaled hc_b hasCompactSupport_bumpUnit (inv_ne_zero hL_y.ne') 0
  have hibR := integrable_bump_rescaled hc_b hasCompactSupport_bumpUnit (inv_ne_zero hR_perp.ne') 0
  have hibP := integrable_bump_rescaled hc_b hasCompactSupport_bumpUnit
    (div_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hL_q.ne') P
  have hibq := integrable_bump_rescaled hc_b hasCompactSupport_bumpUnit
    (div_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hL_q.ne') 0
  have hid₀ := integrable_bump_rescaled hc_d hasCompactSupport_abs_deriv_bumpUnit
    (inv_ne_zero hL_y.ne') 0
  have hidR := integrable_bump_rescaled hc_d hasCompactSupport_abs_deriv_bumpUnit
    (inv_ne_zero hR_perp.ne') 0
  have hidP := integrable_bump_rescaled hc_d hasCompactSupport_abs_deriv_bumpUnit
    (div_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hL_q.ne') P
  have hidq := integrable_bump_rescaled hc_d hasCompactSupport_abs_deriv_bumpUnit
    (div_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hL_q.ne') 0
  have hiF₀ := integrable_tensor6 (c := ε / L_y) hid₀ hibR hibR hibP hibq hibq
  have hiF₁ := integrable_tensor6 (c := ε / R_perp) hib₀ hidR hibR hibP hibq hibq
  have hiF₂ := integrable_tensor6 (c := ε / R_perp) hib₀ hibR hidR hibP hibq hibq
  have hiG₀ := integrable_tensor6 (c := 2 * ε / L_q) hib₀ hibR hibR hidP hibq hibq
  have hiG₁ := integrable_tensor6 (c := 2 * ε / L_q) hib₀ hibR hibR hibP hidq hibq
  have hiG₂ := integrable_tensor6 (c := 2 * ε / L_q) hib₀ hibR hibR hibP hibq hidq
  have hi12 : Integrable (fun q : E3 × E3 ↦ F₀ q + F₁ q) volume := hiF₀.add hiF₁
  have hi123 : Integrable (fun q : E3 × E3 ↦ F₀ q + F₁ q + F₂ q) volume := hi12.add hiF₂
  have hi1234 : Integrable (fun q : E3 × E3 ↦ F₀ q + F₁ q + F₂ q + G₀ q) volume := hi123.add hiG₀
  have hi12345 : Integrable (fun q : E3 × E3 ↦ F₀ q + F₁ q + F₂ q + G₀ q + G₁ q) volume :=
    hi1234.add hiG₁
  have hi_sum : Integrable (fun q : E3 × E3 ↦ F₀ q + F₁ q + F₂ q + G₀ q + G₁ q + G₂ q) volume :=
    hi12345.add hiG₂
  have hi_lhs : Integrable (fun q : E3 × E3 ↦ ‖fderiv ℝ (Function.uncurry f₀) q‖) volume :=
    hi_sum.mono' ((hf_cd.continuous_fderiv (by simp)).norm).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt q)
  have hmono : ∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖ ≤
      (∫ q : E3 × E3, F₀ q) + (∫ q : E3 × E3, F₁ q) + (∫ q : E3 × E3, F₂ q) +
        (∫ q : E3 × E3, G₀ q) + (∫ q : E3 × E3, G₁ q) + (∫ q : E3 × E3, G₂ q) := by
    refine (integral_mono hi_lhs hi_sum hpt).trans_eq ?_
    rw [integral_add hi12345 hiG₂, integral_add hi1234 hiG₁, integral_add hi123 hiG₀,
      integral_add hi12 hiF₂, integral_add hiF₀ hiF₁]
  have hib_eq : ∀ {c : ℝ}, 0 < c → ∀ s : ℝ, ∫ u : ℝ, bumpUnit (c * (u - s)) = c⁻¹ * I₀ :=
    fun hc s ↦ integral_bump_rescaled bumpUnit hc s
  have hid_eq : ∀ {c : ℝ}, 0 < c → ∀ s : ℝ, ∫ u : ℝ, |deriv bumpUnit (c * (u - s))| = c⁻¹ * 2 :=
    fun hc s ↦ by rw [integral_bump_rescaled (fun v ↦ |deriv bumpUnit v|) hc s,
      integral_abs_deriv_bumpUnit]
  have hI_F₀ : ∫ q : E3 × E3, F₀ q = 2 * ε * M_perp * M_q := by
    rw [integral_tensor6, hid_eq (inv_pos.mpr hL_y), hib_eq (inv_pos.mpr hR_perp),
      hib_eq (div_pos zero_lt_two hL_q), hib_eq (div_pos zero_lt_two hL_q), inv_inv, inv_inv,
        inv_div]
    dsimp only [M_perp, M_q]; field_simp [hL_y.ne']
  have hI_F₁ : ∫ q : E3 × E3, F₁ q = ε * (2 * L_y / R_perp) * M_perp * M_q := by
    rw [integral_tensor6, hib_eq (inv_pos.mpr hL_y), hid_eq (inv_pos.mpr hR_perp),
      hib_eq (inv_pos.mpr hR_perp), hib_eq (div_pos zero_lt_two hL_q),
      hib_eq (div_pos zero_lt_two hL_q), inv_inv, inv_inv, inv_div]
    dsimp only [M_perp, M_q]; field_simp [hR_perp.ne']
  have hI_F₂ : ∫ q : E3 × E3, F₂ q = ε * (2 * L_y / R_perp) * M_perp * M_q := by
    rw [integral_tensor6, hib_eq (inv_pos.mpr hL_y), hib_eq (inv_pos.mpr hR_perp),
      hid_eq (inv_pos.mpr hR_perp), hib_eq (div_pos zero_lt_two hL_q),
      hib_eq (div_pos zero_lt_two hL_q), inv_inv, inv_inv, inv_div]
    dsimp only [M_perp, M_q]; field_simp [hR_perp.ne']
  have hI_G₀ : ∫ q : E3 × E3, G₀ q = ε * (4 * L_y / L_q) * M_perp * M_q := by
    rw [integral_tensor6, hib_eq (inv_pos.mpr hL_y), hib_eq (inv_pos.mpr hR_perp),
      hid_eq (div_pos zero_lt_two hL_q), hib_eq (div_pos zero_lt_two hL_q), inv_inv, inv_inv,
        inv_div]
    dsimp only [M_perp, M_q]; field_simp [hL_q.ne']; ring
  have hI_G₁ : ∫ q : E3 × E3, G₁ q = ε * (4 * L_y / L_q) * M_perp * M_q := by
    rw [integral_tensor6, hib_eq (inv_pos.mpr hL_y), hib_eq (inv_pos.mpr hR_perp),
      hib_eq (div_pos zero_lt_two hL_q), hid_eq (div_pos zero_lt_two hL_q),
      hib_eq (div_pos zero_lt_two hL_q), inv_inv, inv_inv, inv_div]
    dsimp only [M_perp, M_q]; field_simp [hL_q.ne']; ring
  have hI_G₂ : ∫ q : E3 × E3, G₂ q = ε * (4 * L_y / L_q) * M_perp * M_q := by
    rw [integral_tensor6, hib_eq (inv_pos.mpr hL_y), hib_eq (inv_pos.mpr hR_perp),
      hib_eq (div_pos zero_lt_two hL_q), hib_eq (div_pos zero_lt_two hL_q),
      hid_eq (div_pos zero_lt_two hL_q), inv_inv, inv_inv, inv_div]
    dsimp only [M_perp, M_q]; field_simp [hL_q.ne']; ring
  have hLyLq : L_y / L_q = P ^ (-(9 / 4 : ℝ)) := by
    dsimp only [L_y, L_q]; rw [div_eq_mul_inv, ← Real.rpow_neg hP_pos.le, neg_neg,
      ← Real.rpow_add hP_pos]; norm_num
  have hLyR_le : L_y / R_perp ≤ P ^ (-(9 / 4 : ℝ)) := by
    dsimp only [L_y, R_perp]; rw [div_eq_mul_inv, ← Real.rpow_neg hP_pos.le, ← Real.rpow_add hP_pos]
    exact Real.rpow_le_rpow_of_exponent_le hP (by norm_num)
  have hI₀_nn : 0 ≤ I₀ := by linarith only [integral_bumpUnit_ge_one]
  have hM_nn : 0 ≤ ε * M_perp * M_q := by positivity
  rw [hI_F₀, hI_F₁, hI_F₂, hI_G₀, hI_G₁, hI_G₂] at hmono
  calc ∫ q : E3 × E3, ‖fderiv ℝ (Function.uncurry f₀) q‖
      ≤ ε * M_perp * M_q * (2 + 4 * (L_y / R_perp) + 12 * (L_y / L_q)) := hmono.trans_eq (by ring)
    _ ≤ ε * M_perp * M_q * (2 + 16 * P ^ (-(9 / 4 : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith only [hLyR_le, hLyLq]) hM_nn

end TransverseBumpData

end Papers.arxiv_2509_08072

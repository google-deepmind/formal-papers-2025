module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuqia Wu, Pengcheng Wu, Yaohua Hu, Shaohua
   Pan, Xiaoqi Yang, "A Globalized Semismooth Newton Method for Prox-regular Optimization
   Problems", arXiv:2509.05765, https://arxiv.org/abs/2509.05765v1. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05765.Defs
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Algebra.Monoid

/-!
# Proximal Mapping, Prox-Regularity, and Local `C²` Smoothness of the `ℓ_q^q` Regularizer

This module develops the variational and proximal calculus of the nonconvex separable `ℓ_q^q`
regularizer `g(x) = λ ∑ i, |x_i|^q` (`0 ≤ λ`, `0 < q < 1`) on `EuclideanSpace ℝ (Fin n)`
from `Eq. (31)`(i) and Proposition 5.2(i) of Yuqia Wu, Pengcheng Wu, Yaohua Hu,
Shaohua Pan, and Xiaoqi Yang, *A Globalized Semismooth Newton Method for Prox-regular
Optimization Problems* (`arXiv:2509.05765v1`), proved under standard Lean axioms.

## Main declarations

- `lqQuasiNormReg`, `lqScalarReg`, `effDom_lqQuasiNormReg`, `isProperPotential_lqQuasiNormReg`,
  `lowerSemicontinuous_lqQuasiNormReg`, `highOrderProxThreshold_lqQuasiNormReg`,
  `isProxRegularAt_lqQuasiNormReg`, `isProxRegularObjective_lqQuasiNormReg`:
  carrier, global regularity, and prox-regularity of `λ ‖·‖_q^q`.
- `lqJumpPoint`, `lqJumpThreshold`, `lqScalarPhi`, `highOrderProxOp_lqScalarReg_eq_zero_of_abs_lt`,
  `highOrderProxOp_lqScalarReg_eq_singleton_of_abs_gt`,
  `contDiffAt_proxSelection_lqScalarReg_of_abs_ne`, `lqScalar_half_poly_root`,
  `lqScalar_two_thirds_poly_root`:
  scalar jump threshold, `C²` local inverse smoothness away from the jump threshold, and
  explicit polynomial root equations for `q = 1/2` and `q = 2/3` (coordinatewise lifting and
  `(C1)`/`(C3)` verification follow in `LqExamples.lean`).

## Source correspondence

- Example `Eq. (31)`(i) and Proposition 5.2(i) (`Final_version.tex:898-907`).

## Source clarifications

None.
-/

public section

namespace Papers.arxiv_2509_05765

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal RealInnerProductSpace

/-! ### Carriers and Global Variational Properties -/

section CarriersAndGlobal

variable {n : ℕ}

/-- Separable `ℓ_q^q` regularizer `g(x) := λ ∑ i, |x_i|^q` on `EuclideanSpace ℝ (Fin n)`
from `Eq. (31)`(i). -/
noncomputable def lqQuasiNormReg (lam q : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  (((lam * ∑ i : Fin n, |x i| ^ q : ℝ)) : EReal)

theorem lqQuasiNormReg_def (lam q : ℝ) :
    (lqQuasiNormReg (n := n) lam q) =
      fun x ↦ (((lam * ∑ i : Fin n, |x i| ^ q : ℝ)) : EReal) := by
  rfl

@[simp, grind =]
theorem lqQuasiNormReg_apply (lam q : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lqQuasiNormReg lam q x = (((lam * ∑ i : Fin n, |x i| ^ q : ℝ)) : EReal) := by rfl

theorem toReal_lqQuasiNormReg (lam q : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (lqQuasiNormReg lam q x).toReal = lam * ∑ i : Fin n, |x i| ^ q := by
  rw [lqQuasiNormReg_apply, EReal.toReal_coe]

theorem lqQuasiNormReg_ne_bot (lam q : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lqQuasiNormReg lam q x ≠ ⊥ := EReal.coe_ne_bot _

theorem lqQuasiNormReg_ne_top (lam q : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    lqQuasiNormReg lam q x ≠ ⊤ := EReal.coe_ne_top _

@[simp]
theorem effDom_lqQuasiNormReg (lam q : ℝ) :
    effDom (lqQuasiNormReg (n := n) lam q) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ mem_effDom_iff.2 (lqQuasiNormReg_ne_top lam q x)

theorem interior_effDom_lqQuasiNormReg (lam q : ℝ) :
    interior (effDom (lqQuasiNormReg (n := n) lam q)) = Set.univ := by
  rw [effDom_lqQuasiNormReg, interior_univ]

theorem isProperPotential_lqQuasiNormReg (lam q : ℝ) :
    IsProperPotential (lqQuasiNormReg (n := n) lam q) :=
  ⟨lqQuasiNormReg_ne_bot lam q, 0, lqQuasiNormReg_ne_top lam q 0⟩

theorem continuous_lqQuasiNormReg (lam : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    Continuous (lqQuasiNormReg (n := n) lam q) := by
  refine continuous_coe_real_ereal.comp (continuous_const.mul ?_)
  fun_prop (disch := exact hq)

theorem lowerSemicontinuous_lqQuasiNormReg (lam : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    LowerSemicontinuous (lqQuasiNormReg (n := n) lam q) :=
  (continuous_lqQuasiNormReg lam hq).lowerSemicontinuous

theorem lqQuasiNormReg_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (q : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : (0 : EReal) ≤ lqQuasiNormReg lam q x := by
  rw [lqQuasiNormReg_apply, ← EReal.coe_zero, EReal.coe_le_coe_iff]
  exact mul_nonneg hlam (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q)

theorem highOrderProxThreshold_lqQuasiNormReg {lam : ℝ} (hlam : 0 ≤ lam) (q : ℝ) :
    highOrderProxThreshold (lqQuasiNormReg (n := n) lam q) 2 = ⊤ :=
  highOrderProxThreshold_eq_top_of_bddBelow (c := 0) two_pos (lqQuasiNormReg_nonneg hlam q)

/-- Scalar `ℓ_q^q` potential `t ↦ λ |t|^q` on `ℝ`. -/
noncomputable def lqScalarReg (lam q t : ℝ) : EReal :=
  (((lam * |t| ^ q : ℝ)) : EReal)

theorem lqScalarReg_def (lam q : ℝ) :
    lqScalarReg lam q = fun t ↦ (((lam * |t| ^ q : ℝ)) : EReal) := by rfl

@[simp, grind =]
theorem lqScalarReg_apply (lam q t : ℝ) :
    lqScalarReg lam q t = (((lam * |t| ^ q : ℝ)) : EReal) := by rfl

theorem toReal_lqScalarReg (lam q t : ℝ) :
    (lqScalarReg lam q t).toReal = lam * |t| ^ q := by
  rw [lqScalarReg_apply, EReal.toReal_coe]

theorem lqScalarReg_neg (lam q t : ℝ) :
    lqScalarReg lam q (-t) = lqScalarReg lam q t := by
  simp only [lqScalarReg_apply, abs_neg]

theorem isProperPotential_lqScalarReg (lam q : ℝ) : IsProperPotential (lqScalarReg lam q) :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩

theorem continuous_lqScalarReg (lam : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    Continuous (lqScalarReg lam q) :=
  continuous_coe_real_ereal.comp
    (continuous_const.mul ((Real.continuous_rpow_const hq).comp continuous_abs))

theorem lowerSemicontinuous_lqScalarReg (lam : ℝ) {q : ℝ} (hq : 0 ≤ q) :
    LowerSemicontinuous (lqScalarReg lam q) :=
  (continuous_lqScalarReg lam hq).lowerSemicontinuous

theorem lqScalarReg_nonneg {lam : ℝ} (hlam : 0 ≤ lam) (q t : ℝ) :
    (0 : EReal) ≤ lqScalarReg lam q t := by
  rw [lqScalarReg_apply, ← EReal.coe_zero, EReal.coe_le_coe_iff]
  exact mul_nonneg hlam (Real.rpow_nonneg (abs_nonneg t) q)

theorem highOrderProxThreshold_lqScalarReg {lam : ℝ} (hlam : 0 ≤ lam) (q : ℝ) :
    highOrderProxThreshold (lqScalarReg lam q) 2 = ⊤ :=
  highOrderProxThreshold_eq_top_of_bddBelow (c := 0) two_pos (lqScalarReg_nonneg hlam q)

end CarriersAndGlobal

/-! ### 1D Calculus, Subdifferential Characterization, and Prox-Regularity -/

section SubdiffAndProxRegularity

private lemma abs_rpow_contDiffAt_of_ne_zero {q t : ℝ} (ht : t ≠ 0) :
    ContDiffAt ℝ 2 (fun s : ℝ ↦ |s| ^ q) t := by
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · have hc : ContDiffAt ℝ 2 (fun s : ℝ ↦ (-s) ^ q) t :=
      (Real.contDiffAt_rpow_const_of_ne (neg_ne_zero.2 ht)).comp t contDiffAt_id.neg
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht_neg] with s hs
    rw [abs_of_neg hs]
  · have hc : ContDiffAt ℝ 2 (fun s : ℝ ↦ s ^ q) t :=
      Real.contDiffAt_rpow_const_of_ne ht
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht_pos] with s hs
    rw [abs_of_pos hs]

private lemma abs_rpow_hasDerivAt_of_ne_zero (q : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ q) (q * Real.sign t * |t| ^ (q - 1)) t := by
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · have hd : HasDerivAt (fun s : ℝ ↦ (-s) ^ q) (q * (-t) ^ (q - 1) * (-1)) t := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (Or.inl (neg_ne_zero.2 ht))).comp t (hasDerivAt_neg t)
    have hrew : q * (-t) ^ (q - 1) * (-1) = q * Real.sign t * |t| ^ (q - 1) := by
      rw [Real.sign_of_neg ht_neg, abs_of_neg ht_neg]; ring
    rw [hrew] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht_neg] with s hs
    rw [abs_of_neg hs]
  · have hd := Real.hasDerivAt_rpow_const (p := q) (Or.inl ht)
    have hrew : q * t ^ (q - 1) = q * Real.sign t * |t| ^ (q - 1) := by
      rw [Real.sign_of_pos ht_pos, abs_of_pos ht_pos]; ring
    rw [hrew] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht_pos] with s hs
    rw [abs_of_pos hs]

private lemma abs_rpow_deriv_hasDerivAt_of_ne_zero (q : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ q * Real.sign s * |s| ^ (q - 1))
      (-(q * (1 - q) * |t| ^ (q - 2))) t := by
  rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
  · have hd : HasDerivAt (fun s : ℝ ↦ (-q) * (-s) ^ (q - 1))
        ((-q) * ((q - 1) * (-t) ^ (q - 1 - 1) * (-1))) t :=
      ((Real.hasDerivAt_rpow_const (Or.inl (neg_ne_zero.2 ht))).comp t
        (hasDerivAt_neg t)).const_mul (-q)
    have hrew : (-q) * ((q - 1) * (-t) ^ (q - 1 - 1) * (-1)) =
        -(q * (1 - q) * |t| ^ (q - 2)) := by
      rw [abs_of_neg ht_neg, show q - 1 - 1 = q - 2 by ring]; ring
    rw [hrew] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht_neg] with s hs
    rw [Real.sign_of_neg hs, abs_of_neg hs]; ring
  · have hd : HasDerivAt (fun s : ℝ ↦ q * s ^ (q - 1)) (q * ((q - 1) * t ^ (q - 1 - 1))) t :=
      (Real.hasDerivAt_rpow_const (Or.inl ht)).const_mul q
    have hrew : q * ((q - 1) * t ^ (q - 1 - 1)) = -(q * (1 - q) * |t| ^ (q - 2)) := by
      rw [abs_of_pos ht_pos, show q - 1 - 1 = q - 2 by ring]; ring
    rw [hrew] at hd
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht_pos] with s hs
    rw [Real.sign_of_pos hs, abs_of_pos hs]; ring

private lemma oneDim_quad_minorant_of_deriv2_lower_bound {c ε r : ℝ}
    {h h' h'' : ℝ → ℝ}
    (hd1 : ∀ s ∈ Metric.closedBall c ε, HasDerivAt h (h' s) s)
    (hd2 : ∀ s ∈ Metric.closedBall c ε, HasDerivAt h' (h'' s) s)
    (hlb : ∀ s ∈ Metric.closedBall c ε, -r ≤ h'' s) :
    ∀ z ∈ Metric.closedBall c ε, ∀ z' ∈ Metric.closedBall c ε,
      h z + h' z * (z' - z) - (r / 2) * (z' - z) ^ 2 ≤ h z' := by
  let S : Set ℝ := Metric.closedBall c ε
  have hIcc_sub : ∀ {a b : ℝ}, a ∈ S → b ∈ S → Icc a b ⊆ S := fun {a b} ha hb s hs ↦
    Metric.mem_closedBall.2 (by
      dsimp only [S] at ha hb
      rw [Metric.mem_closedBall] at ha hb
      rw [Real.dist_eq, abs_le] at ha hb ⊢
      constructor <;> linarith [hs.1, hs.2])
  let g : ℝ → ℝ := fun s ↦ h s + (r / 2) * s ^ 2
  let g' : ℝ → ℝ := fun s ↦ h' s + r * s
  have hg_deriv : ∀ s ∈ S, HasDerivAt g (g' s) s := fun s hs ↦ by
    have hs2 := ((hasDerivAt_pow 2 s).const_mul (r / 2)).congr_deriv
      (show r / 2 * (↑2 * s ^ (2 - 1)) = r * s by ring)
    exact (hd1 s hs).add hs2
  have hg'_deriv : ∀ s ∈ S, HasDerivAt g' (h'' s + r) s := fun s hs ↦
    (hd2 s hs).add ((hasDerivAt_id s).const_mul r |>.congr_deriv (by ring))
  have hg'_mono : MonotoneOn g' S := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have hcont : ContinuousOn g' (Icc a b) := fun s hs ↦
        (hg'_deriv s (hIcc_sub ha hb hs)).continuousAt.continuousWithinAt
      have hderiv : ∀ s ∈ Ioo a b, HasDerivAt g' (h'' s + r) s := fun s hs ↦
        hg'_deriv s (hIcc_sub ha hb (Ioo_subset_Icc_self hs))
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g' (fun s ↦ h'' s + r) hlt hcont hderiv
      have hξ_nn : 0 ≤ h'' ξ + r := by
        linarith [hlb ξ (hIcc_sub ha hb (Ioo_subset_Icc_self hξ))]
      have hdiv : 0 ≤ (g' b - g' a) / (b - a) := hslope ▸ hξ_nn
      have hdiff : 0 ≤ g' b - g' a :=
        nonneg_of_mul_nonneg_left hdiv (inv_pos.2 (sub_pos.2 hlt))
      linarith
  have hg_ineq : ∀ z ∈ S, ∀ z' ∈ S, g z + g' z * (z' - z) ≤ g z' := fun z hz z' hz' ↦ by
    rcases lt_trichotomy z z' with hlt | rfl | hgt
    · have hcont : ContinuousOn g (Icc z z') := fun s hs ↦
        (hg_deriv s (hIcc_sub hz hz' hs)).continuousAt.continuousWithinAt
      have hderiv : ∀ s ∈ Ioo z z', HasDerivAt g (g' s) s := fun s hs ↦
        hg_deriv s (hIcc_sub hz hz' (Ioo_subset_Icc_self hs))
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hcont hderiv
      have hξ_mem : ξ ∈ S := hIcc_sub hz hz' (Ioo_subset_Icc_self hξ)
      have hmono := hg'_mono hz hξ_mem hξ.1.le
      have hmul : g' z * (z' - z) ≤ g' ξ * (z' - z) :=
        mul_le_mul_of_nonneg_right hmono (sub_pos.2 hlt).le
      rw [hslope, div_mul_cancel₀ _ (sub_pos.2 hlt).ne'] at hmul
      linarith
    · simp
    · have hcont : ContinuousOn g (Icc z' z) := fun s hs ↦
        (hg_deriv s (hIcc_sub hz' hz hs)).continuousAt.continuousWithinAt
      have hderiv : ∀ s ∈ Ioo z' z, HasDerivAt g (g' s) s := fun s hs ↦
        hg_deriv s (hIcc_sub hz' hz (Ioo_subset_Icc_self hs))
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope g g' hgt hcont hderiv
      have hξ_mem : ξ ∈ S := hIcc_sub hz' hz (Ioo_subset_Icc_self hξ)
      have hmono := hg'_mono hξ_mem hz hξ.2.le
      have hmul : g' ξ * (z - z') ≤ g' z * (z - z') :=
        mul_le_mul_of_nonneg_right hmono (sub_pos.2 hgt).le
      rw [hslope, div_mul_cancel₀ _ (sub_pos.2 hgt).ne'] at hmul
      linarith
  intro z hz z' hz'
  have h1 := hg_ineq z hz z' hz'
  dsimp only [g, g'] at h1
  linarith [show h z' - (h z + h' z * (z' - z) - r / 2 * (z' - z) ^ 2) =
    h z' + r / 2 * z' ^ 2 - (h z + r / 2 * z ^ 2 + (h' z + r * z) * (z' - z)) by ring]

private lemma mem_innerFrechetSubdiff_lqQuasiNormReg_coord {n : ℕ} {lam q : ℝ}
    {u d : EuclideanSpace ℝ (Fin n)} (hd : d ∈ innerFrechetSubdiff (lqQuasiNormReg lam q) u)
    (i : Fin n) : d i ∈ innerFrechetSubdiff (lqScalarReg lam q) (u i) := by
  classical
  rw [mem_innerFrechetSubdiff_iff_exists_pos] at hd ⊢
  refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hball⟩ := hd.2.2 ε hε
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  let s : ℝ := y - u i
  let v : EuclideanSpace ℝ (Fin n) := u + s • EuclideanSpace.single i (1 : ℝ)
  have hv_sub : v - u = s • EuclideanSpace.single i (1 : ℝ) := by simp [v]
  have hv_norm : ‖v - u‖ = |s| := by
    rw [hv_sub, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
  have hlt : ‖v - u‖ < δ := hv_norm.symm ▸ hy
  have hineq := hball v hlt
  rw [toReal_lqQuasiNormReg, lqQuasiNormReg_apply,
    EReal.coe_le_coe_iff, hv_norm, hv_sub, inner_smul_right, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul] at hineq
  have hv_coord : ∀ j : Fin n, v j = if j = i then y else u j := fun j ↦ by
    simp only [v, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
      PiLp.single_apply]
    split_ifs with hji
    · subst hji; simp [s]
    · simp
  have hsum_diff : (∑ j : Fin n, |v j| ^ q) - ∑ j : Fin n, |u j| ^ q = |y| ^ q - |u i| ^ q := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ |v j| ^ q) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun j ↦ |u j| ^ q) (Finset.mem_univ i)]
    have hrest : ∑ j ∈ Finset.univ.erase i, |v j| ^ q = ∑ j ∈ Finset.univ.erase i, |u j| ^ q :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hji : j ≠ i := (Finset.mem_erase.1 hj).1
        rw [hv_coord j, ite_eq_right_iff.mpr fun h ↦ (hji h).elim]
    rw [hrest, hv_coord i, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    ring
  rw [toReal_lqScalarReg, lqScalarReg_apply, EReal.coe_le_coe_iff, RCLike.inner_apply,
    conj_trivial, Real.norm_eq_abs]
  change lam * |u i| ^ q + (y - u i) * d i - ε * |y - u i| ≤ lam * |y| ^ q
  linarith [show lam * ∑ j : Fin n, |v j| ^ q - lam * ∑ j : Fin n, |u j| ^ q =
    lam * |y| ^ q - lam * |u i| ^ q by linear_combination lam * hsum_diff]

private lemma eq_deriv_of_mem_innerFrechetSubdiff_lqScalarReg {lam q u d : ℝ}
    (hu : u ≠ 0) (hd : d ∈ innerFrechetSubdiff (lqScalarReg lam q) u) :
    d = lam * q * Real.sign u * |u| ^ (q - 1) := by
  have hg : HasDerivAt (fun t : ℝ ↦ lam * |t| ^ q) (lam * q * Real.sign u * |u| ^ (q - 1)) u := by
    simpa [mul_assoc] using (abs_rpow_hasDerivAt_of_ne_zero q hu).const_mul lam
  rw [mem_innerFrechetSubdiff_iff_exists_pos] at hd
  have hle : ∀ ε > (0 : ℝ),
      d ≤ lam * q * Real.sign u * |u| ^ (q - 1) + ε ∧
        lam * q * Real.sign u * |u| ^ (q - 1) ≤ d + ε := fun ε hε ↦ by
    obtain ⟨δ₁, hδ₁, hball₁⟩ := hd.2.2 (ε / 2) (half_pos hε)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.1
      (hg.hasFDerivAt.isLittleO.bound (half_pos hε))
    let t : ℝ := min (δ₁ / 2) (δ₂ / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ₁) (half_pos hδ₂)
    have ht_lt₁ : ‖(u + t) - u‖ < δ₁ := by
      rw [add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₁)
    have ht_lt₂ : dist (u + t) u < δ₂ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ₂)
    have htm_lt₁ : ‖(u - t) - u‖ < δ₁ := by
      rw [sub_sub_cancel_left, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₁)
    have htm_lt₂ : dist (u - t) u < δ₂ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos ht_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ₂)
    have h1 := hball₁ (u + t) ht_lt₁
    have h2 := hball₂ (Metric.mem_ball.2 ht_lt₂)
    have h3 := hball₁ (u - t) htm_lt₁
    have h4 := hball₂ (Metric.mem_ball.2 htm_lt₂)
    simp only [lqScalarReg_apply, EReal.toReal_coe, add_sub_cancel_left, sub_sub_cancel_left,
      Real.norm_eq_abs, abs_of_pos ht_pos, abs_neg, EReal.coe_le_coe_iff,
      RCLike.inner_apply, conj_trivial] at h1 h3
    simp only [Set.mem_ofPred_eq, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      add_sub_cancel_left, sub_sub_cancel_left, Real.norm_eq_abs, abs_of_pos ht_pos, abs_neg,
      abs_le] at h2 h4
    have hmul₁ : d * t ≤ (lam * q * Real.sign u * |u| ^ (q - 1) + ε) * t := by linarith
    have hmul₂ : (lam * q * Real.sign u * |u| ^ (q - 1)) * t ≤ (d + ε) * t := by linarith
    exact ⟨le_of_mul_le_mul_right hmul₁ ht_pos, le_of_mul_le_mul_right hmul₂ ht_pos⟩
  exact le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ (hle ε hε).1)
    (le_of_forall_pos_le_add fun ε hε ↦ (hle ε hε).2)

private lemma coord_eq_of_mem_innerLimitingSubdiff_lqQuasiNormReg {n : ℕ} {lam q : ℝ}
    {z v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ innerLimitingSubdiff (lqQuasiNormReg lam q) z)
    {i : Fin n} (hzi : z i ≠ 0) :
    v i = lam * q * Real.sign (z i) * |z i| ^ (q - 1) := by
  rw [mem_innerLimitingSubdiff_iff_exists_seq] at hv
  rcases hv with ⟨_, _, u, d, hmem, hu_lim, _, hd_lim⟩
  have hui_lim : Tendsto (fun k ↦ u k i) atTop (𝓝 (z i)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).tendsto z).comp hu_lim
  have hdi_lim : Tendsto (fun k ↦ d k i) atTop (𝓝 (v i)) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).tendsto v).comp hd_lim
  have hev_ne : ∀ᶠ k in atTop, u k i ≠ 0 := hui_lim.eventually (isOpen_ne.mem_nhds hzi)
  have hev_eq : ∀ᶠ k in atTop, d k i = lam * q * Real.sign (u k i) * |u k i| ^ (q - 1) :=
    hev_ne.mono fun k hk ↦
      eq_deriv_of_mem_innerFrechetSubdiff_lqScalarReg hk
        (mem_innerFrechetSubdiff_lqQuasiNormReg_coord (hmem k) i)
  have hg_cont : ContinuousAt (fun t : ℝ ↦ lam * q * Real.sign t * |t| ^ (q - 1)) (z i) := by
    have hd : HasDerivAt (fun t : ℝ ↦ q * Real.sign t * |t| ^ (q - 1))
        (-(q * (1 - q) * |z i| ^ (q - 2))) (z i) :=
      abs_rpow_deriv_hasDerivAt_of_ne_zero q hzi
    simpa [mul_assoc] using hd.continuousAt.const_mul lam
  exact tendsto_nhds_unique hdi_lim
    ((hg_cont.tendsto.comp hui_lim).congr' (hev_eq.mono fun _ h ↦ h.symm))

/-- Local quadratic minorant bound for `lqQuasiNormReg lam q` with modulus `r` strictly exceeding
every nonzero coordinate curvature `λ q (1 - q) |x*_i|^(q - 2)`. -/
theorem exists_quad_minorant_lqQuasiNormReg_of_pos {n : ℕ} {lam q : ℝ}
    (hlam : 0 < lam) (hq : q ∈ Set.Ioo 0 1)
    (xStar vBar : EuclideanSpace ℝ (Fin n)) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : ∀ i : Fin n, xStar i ≠ 0 → lam * q * (1 - q) * |xStar i| ^ (q - 2) < r) :
    ∃ ε > (0 : ℝ),
      ∀ z ∈ Metric.closedBall xStar ε, ∀ z' ∈ Metric.closedBall xStar ε,
        ∀ v ∈ innerLimitingSubdiff (lqQuasiNormReg lam q) z ∩ Metric.closedBall vBar ε,
          (lqQuasiNormReg lam q z).toReal + ⟪v, z' - z⟫ - (r / 2) * ‖z' - z‖ ^ 2 ≤
            (lqQuasiNormReg lam q z').toReal := by
  classical
  have hq0 : 0 < q := hq.1
  have h1q : 0 < 1 - q := sub_pos.2 hq.2
  have hex_coord : ∀ i : Fin n, ∃ εi > (0 : ℝ),
      ∀ z ∈ Metric.closedBall xStar εi, ∀ z' ∈ Metric.closedBall xStar εi,
        ∀ v ∈ innerLimitingSubdiff (lqQuasiNormReg lam q) z ∩ Metric.closedBall vBar εi,
          lam * |z i| ^ q + v i * (z' i - z i) - (r / 2) * (z' i - z i) ^ 2 ≤
            lam * |z' i| ^ q := fun i ↦ by
    by_cases hxi : xStar i = 0
    · let Bi : ℝ := |vBar i| + 1
      have hBi : 0 < Bi := by positivity
      have hlamq : 0 < lam * q := mul_pos hlam hq0
      let εi : ℝ := min 1 ((lam * q / (2 * Bi)) ^ (1 / (1 - q)))
      have hεi : 0 < εi := lt_min zero_lt_one (Real.rpow_pos_of_pos (by positivity) _)
      have hεi_pow : εi ^ (1 - q) ≤ lam * q / (2 * Bi) := by
        have h1 : εi ^ (1 - q) ≤ ((lam * q / (2 * Bi)) ^ (1 / (1 - q))) ^ (1 - q) :=
          Real.rpow_le_rpow hεi.le (min_le_right _ _) h1q.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1q.ne', Real.rpow_one] at h1
      refine ⟨εi, hεi, fun z hz z' hz' v ⟨hv_sub, hv_ball⟩ ↦ ?_⟩
      have hzi_le : |z i| ≤ εi := by
        have h : ‖(z - xStar) i‖ ≤ ‖z - xStar‖ := PiLp.norm_apply_le (z - xStar) i
        have hzx : ‖z - xStar‖ ≤ εi := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        simpa [hxi, Real.norm_eq_abs] using h.trans hzx
      have hz'i_le : |z' i| ≤ εi := by
        have h : ‖(z' - xStar) i‖ ≤ ‖z' - xStar‖ := PiLp.norm_apply_le (z' - xStar) i
        have hzx : ‖z' - xStar‖ ≤ εi := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz'
        simpa [hxi, Real.norm_eq_abs] using h.trans hzx
      have hvi_le : |v i| ≤ Bi := by
        have h : ‖(v - vBar) i‖ ≤ ‖v - vBar‖ := PiLp.norm_apply_le (v - vBar) i
        have hvb : ‖v - vBar‖ ≤ εi := by simpa [Metric.mem_closedBall, dist_eq_norm] using hv_ball
        have h1 : |v i - vBar i| ≤ εi := by simpa [Real.norm_eq_abs] using h.trans hvb
        have h2 := abs_sub_abs_le_abs_sub (v i) (vBar i)
        have hεi_le1 : εi ≤ 1 := min_le_left _ _
        dsimp only [Bi]; linarith
      have hzi0 : z i = 0 := by
        by_contra hzne
        have hvi_eq := coord_eq_of_mem_innerLimitingSubdiff_lqQuasiNormReg hv_sub hzne
        have habs_zi : 0 < |z i| := abs_pos.2 hzne
        have hpow_le : |z i| ^ (1 - q) ≤ lam * q / (2 * Bi) :=
          (Real.rpow_le_rpow habs_zi.le hzi_le h1q.le).trans hεi_pow
        have hpow_pos : 0 < |z i| ^ (1 - q) := Real.rpow_pos_of_pos habs_zi _
        have hinv : |z i| ^ (q - 1) = (|z i| ^ (1 - q))⁻¹ := by
          rw [show q - 1 = -(1 - q) by ring, Real.rpow_neg habs_zi.le]
        have hsign_abs : |Real.sign (z i)| = 1 := by
          rcases Real.sign_apply_eq_of_ne_zero (z i) hzne with hs | hs <;> simp [hs]
        have hvi_abs : |v i| = lam * q * |z i| ^ (q - 1) := by
          rw [hvi_eq, abs_mul, abs_mul, abs_of_pos hlamq, hsign_abs, mul_one,
            abs_of_pos (Real.rpow_pos_of_pos habs_zi _)]
        have hge : 2 * Bi ≤ |v i| := by
          rw [hvi_abs, hinv]
          have h1 : (2 * Bi) / (lam * q) ≤ (|z i| ^ (1 - q))⁻¹ := by
            rw [le_inv_comm₀ (by positivity) hpow_pos, inv_div]
            exact hpow_le
          calc 2 * Bi = (lam * q) * ((2 * Bi) / (lam * q)) := by
                field_simp [hlamq.ne']
            _ ≤ lam * q * (|z i| ^ (1 - q))⁻¹ :=
                mul_le_mul_of_nonneg_left h1 hlamq.le
        linarith
      rw [hzi0, abs_zero, Real.zero_rpow hq.1.ne', mul_zero, zero_add, sub_zero]
      have hquad_nn : 0 ≤ (r / 2) * (z' i) ^ 2 := by positivity
      have hlin_le : v i * z' i ≤ lam * |z' i| ^ q := by
        by_cases hz'0 : z' i = 0
        · simp [hz'0, Real.zero_rpow hq.1.ne']
        · have habs_z' : 0 < |z' i| := abs_pos.2 hz'0
          have hz'_pow : |z' i| ^ (1 - q) ≤ lam / Bi := by
            have h1 := (Real.rpow_le_rpow habs_z'.le hz'i_le h1q.le).trans hεi_pow
            have h2 : lam * q / (2 * Bi) ≤ lam / Bi := by
              rw [div_le_div_iff₀ (by positivity) hBi]
              have : lam * q ≤ lam * 2 := mul_le_mul_of_nonneg_left (by linarith [hq.2]) hlam.le
              nlinarith [hBi]
            exact h1.trans h2
          have hmul1 : Bi * |z' i| ^ (1 - q) ≤ lam := (le_div_iff₀' hBi).1 hz'_pow
          have hmul2 := mul_le_mul_of_nonneg_right hmul1 (Real.rpow_nonneg habs_z'.le q)
          have hsplit : |z' i| ^ (1 - q) * |z' i| ^ q = |z' i| := by
            rw [← Real.rpow_add habs_z', show (1 - q) + q = 1 by ring, Real.rpow_one]
          calc v i * z' i ≤ |v i| * |z' i| := le_trans (le_abs_self _) (by rw [abs_mul])
            _ ≤ Bi * |z' i| := mul_le_mul_of_nonneg_right hvi_le habs_z'.le
            _ = (Bi * |z' i| ^ (1 - q)) * |z' i| ^ q := by rw [mul_assoc, hsplit]
            _ ≤ lam * |z' i| ^ q := hmul2
      linarith
    · have hcont_sec : ContinuousAt (fun s : ℝ ↦ lam * q * (1 - q) * |s| ^ (q - 2)) (xStar i) := by
        have hc := ((Real.contDiffAt_rpow_const_of_ne (p := q - 2) (n := 1)
          (abs_ne_zero.2 hxi)).continuousAt.comp (continuous_abs.continuousAt (x := xStar i)))
        exact (hc.const_mul (lam * q * (1 - q)))
      obtain ⟨δ, hδ, hball_δ⟩ := Metric.mem_nhds_iff.1
        (hcont_sec.tendsto.eventually (Iio_mem_nhds (hr i hxi)))
      let εi : ℝ := min (|xStar i| / 2) (δ / 2)
      have hεi : 0 < εi := lt_min (half_pos (abs_pos.2 hxi)) (half_pos hδ)
      have hs_ne : ∀ s ∈ Metric.closedBall (xStar i) εi, s ≠ 0 := fun s hs hs0 ↦ by
        rw [Metric.mem_closedBall, Real.dist_eq, hs0, zero_sub, abs_neg] at hs
        have hlt : |xStar i| ≤ |xStar i| / 2 := hs.trans (min_le_left _ _)
        linarith [abs_pos.2 hxi]
      have hs_bound : ∀ s ∈ Metric.closedBall (xStar i) εi,
          -r ≤ -(lam * q * (1 - q) * |s| ^ (q - 2)) := fun s hs ↦ by
        have hs_δ : s ∈ Metric.ball (xStar i) δ :=
          Metric.closedBall_subset_ball ((min_le_right _ _).trans_lt (half_lt_self hδ)) hs
        have hlt : lam * q * (1 - q) * |s| ^ (q - 2) < r := hball_δ hs_δ
        linarith
      let h₁ : ℝ → ℝ := fun s ↦ lam * |s| ^ q
      let h₁' : ℝ → ℝ := fun s ↦ lam * q * Real.sign s * |s| ^ (q - 1)
      let h₁'' : ℝ → ℝ := fun s ↦ -(lam * q * (1 - q) * |s| ^ (q - 2))
      have hd1 : ∀ s ∈ Metric.closedBall (xStar i) εi, HasDerivAt h₁ (h₁' s) s := fun s hs ↦ by
        simpa [h₁, h₁', mul_assoc] using
          (abs_rpow_hasDerivAt_of_ne_zero q (hs_ne s hs)).const_mul lam
      have hd2 : ∀ s ∈ Metric.closedBall (xStar i) εi, HasDerivAt h₁' (h₁'' s) s := fun s hs ↦ by
        simpa [h₁', h₁'', mul_assoc] using
          (abs_rpow_deriv_hasDerivAt_of_ne_zero q (hs_ne s hs)).const_mul lam
      have hmin1 := oneDim_quad_minorant_of_deriv2_lower_bound hd1 hd2 hs_bound
      refine ⟨εi, hεi, fun z hz z' hz' v ⟨hv_sub, _⟩ ↦ ?_⟩
      have hzi_cb : z i ∈ Metric.closedBall (xStar i) εi := by
        rw [Metric.mem_closedBall, Real.dist_eq]
        exact (PiLp.norm_apply_le (z - xStar) i).trans
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz)
      have hz'i_cb : z' i ∈ Metric.closedBall (xStar i) εi := by
        rw [Metric.mem_closedBall, Real.dist_eq]
        exact (PiLp.norm_apply_le (z' - xStar) i).trans
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using hz')
      have hvi_eq : v i = h₁' (z i) :=
        coord_eq_of_mem_innerLimitingSubdiff_lqQuasiNormReg hv_sub (hs_ne (z i) hzi_cb)
      simpa [h₁, hvi_eq] using hmin1 (z i) hzi_cb (z' i) hz'i_cb
  choose εc hεc_pos hεc_prop using hex_coord
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, zero_lt_one, fun z _ z' _ v _ ↦ ?_⟩
    simp [EuclideanSpace.norm_sq_eq, PiLp.inner_apply]
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, Nat.pos_of_ne_zero hn⟩, Finset.mem_univ _⟩
    let ε : ℝ := (Finset.univ : Finset (Fin n)).inf' hne εc
    have hε : 0 < ε := (Finset.lt_inf'_iff hne).2 fun i _ ↦ hεc_pos i
    refine ⟨ε, hε, fun z hz z' hz' v hv ↦ ?_⟩
    have hcoord : ∀ i : Fin n,
        lam * |z i| ^ q + v i * (z' i - z i) - (r / 2) * (z' i - z i) ^ 2 ≤
          lam * |z' i| ^ q := fun i ↦ by
      have hε_le : ε ≤ εc i := Finset.inf'_le εc (Finset.mem_univ i)
      exact hεc_prop i z (Metric.closedBall_subset_closedBall hε_le hz) z'
        (Metric.closedBall_subset_closedBall hε_le hz') v
        ⟨hv.1, Metric.closedBall_subset_closedBall hε_le hv.2⟩
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
    rw [toReal_lqQuasiNormReg, toReal_lqQuasiNormReg]
    have hinner : ⟪v, z' - z⟫ = ∑ i : Fin n, v i * (z' i - z i) := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
    have hnorm : ‖z' - z‖ ^ 2 = ∑ i : Fin n, (z' i - z i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp
    rw [hinner, hnorm]; exact hsum

theorem isProxRegularAt_lqQuasiNormReg {n : ℕ} {lam q : ℝ} (hlam : 0 ≤ lam)
    (hq : q ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin n)) :
    IsProxRegularAt (lqQuasiNormReg lam q) x := by
  classical
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · have hfun : lqQuasiNormReg (n := n) 0 q = fun _ ↦ ((0 : ℝ) : EReal) := by
      ext z; simp [lqQuasiNormReg_apply]
    rw [hfun]
    exact isProxRegularAt_of_convexOn_continuousOn (convexOn_const 0 convex_univ) continuousOn_const
  · have hlsc :=
      (lowerSemicontinuous_lqQuasiNormReg (n := n) lam hq.1.le).isLocallyLowerSemicontinuousAt
        (lqQuasiNormReg_ne_bot lam q x) (lqQuasiNormReg_ne_top lam q x)
    refine ⟨hlsc, fun vBar hvBar ↦ ⟨hlsc, hvBar, ?_⟩⟩
    let r : ℝ :=
      (∑ i : Fin n, if x i = 0 then (0 : ℝ) else lam * q * (1 - q) * |x i| ^ (q - 2)) + 1
    have hr0 : 0 ≤ r := by
      have hterm : ∀ i : Fin n,
          0 ≤ if x i = 0 then (0 : ℝ) else lam * q * (1 - q) * |x i| ^ (q - 2) := fun i ↦ by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (mul_nonneg (mul_nonneg hlam_pos.le hq.1.le) (sub_pos.2 hq.2).le)
            (Real.rpow_nonneg (abs_nonneg _) _)
      have hsum : 0 ≤ ∑ i : Fin n,
          if x i = 0 then (0 : ℝ) else lam * q * (1 - q) * |x i| ^ (q - 2) :=
        Finset.sum_nonneg fun i _ ↦ hterm i
      linarith
    have hr_lt : ∀ i : Fin n, x i ≠ 0 → lam * q * (1 - q) * |x i| ^ (q - 2) < r := fun i hi ↦ by
      have hterm : ∀ j : Fin n,
          0 ≤ if x j = 0 then (0 : ℝ) else lam * q * (1 - q) * |x j| ^ (q - 2) := fun j ↦ by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (mul_nonneg (mul_nonneg hlam_pos.le hq.1.le) (sub_pos.2 hq.2).le)
            (Real.rpow_nonneg (abs_nonneg _) _)
      have hle := Finset.single_le_sum (fun j _ ↦ hterm j) (Finset.mem_univ i)
      rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim] at hle
      dsimp only [r]; linarith
    obtain ⟨ε, hε, hmin⟩ := exists_quad_minorant_lqQuasiNormReg_of_pos hlam_pos hq x vBar hr0 hr_lt
    refine ⟨ε, hε, r, hr0, fun z hz z' hz' _ v hv ↦ ?_⟩
    rw [← EReal.coe_toReal (lqQuasiNormReg_ne_top lam q z') (lqQuasiNormReg_ne_bot lam q z'),
      EReal.coe_le_coe_iff]
    exact hmin z hz z' hz' v hv

theorem isProxRegularObjective_lqQuasiNormReg {n : ℕ} {lam q : ℝ} (hlam : 0 ≤ lam)
    (hq : q ∈ Set.Ioo 0 1) (L : ℝ) :
    IsProxRegularObjective (lqQuasiNormReg (n := n) lam q) L :=
  isProxRegularObjective_iff.2 ⟨fun x _ ↦ isProxRegularAt_lqQuasiNormReg hlam hq x, by
    rw [highOrderProxThreshold_lqQuasiNormReg hlam q]; exact le_top⟩

end SubdiffAndProxRegularity

/-! ### Scalar Jump Threshold, 1D Proximal Analysis, and Local `C²` Smoothness -/

section ScalarProximal

/-- Scalar jump point `t₀(γ, λ, q) := (2 γ λ (1 - q))^(1 / (2 - q))`. -/
noncomputable def lqJumpPoint (γ lam q : ℝ) : ℝ :=
  (2 * γ * lam * (1 - q)) ^ (1 / (2 - q))

theorem lqJumpPoint_def (γ lam q : ℝ) :
    lqJumpPoint γ lam q = (2 * γ * lam * (1 - q)) ^ (1 / (2 - q)) := by rfl

theorem lqJumpPoint_pos {γ lam q : ℝ} (hγ : 0 < γ) (hlam : 0 < lam) (hq : q ∈ Set.Ioo 0 1) :
    0 < lqJumpPoint γ lam q := by
  have h1q : 0 < 1 - q := sub_pos.2 hq.2
  rw [lqJumpPoint_def]
  exact Real.rpow_pos_of_pos (by positivity) _

theorem lqJumpPoint_nonneg {γ lam q : ℝ} (hγ : 0 ≤ γ) (hlam : 0 ≤ lam) (hq : q ∈ Set.Ioo 0 1) :
    0 ≤ lqJumpPoint γ lam q := by
  have h1q : 0 ≤ 1 - q := (sub_pos.2 hq.2).le
  rw [lqJumpPoint_def]
  exact Real.rpow_nonneg (by positivity) _

theorem lqJumpPoint_rpow_two_sub {γ lam q : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (hq : q ∈ Set.Ioo 0 1) :
    lqJumpPoint γ lam q ^ (2 - q) = 2 * γ * lam * (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.2 hq.2
  have h2q : 0 < 2 - q := by linarith [hq.2]
  rw [lqJumpPoint_def, ← Real.rpow_mul (by positivity), one_div_mul_cancel h2q.ne', Real.rpow_one]

/-- Scalar jump threshold `τ(γ, λ, q) := ((2 - q) / (2 (1 - q))) * t₀(γ, λ, q)`. -/
noncomputable def lqJumpThreshold (γ lam q : ℝ) : ℝ :=
  ((2 - q) / (2 * (1 - q))) * lqJumpPoint γ lam q

theorem lqJumpThreshold_def (γ lam q : ℝ) :
    lqJumpThreshold γ lam q = ((2 - q) / (2 * (1 - q))) * lqJumpPoint γ lam q := by rfl

theorem lqJumpThreshold_pos {γ lam q : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (hq : q ∈ Set.Ioo 0 1) : 0 < lqJumpThreshold γ lam q := by
  have h1q : 0 < 1 - q := sub_pos.2 hq.2
  have h2q : 0 < 2 - q := by linarith [hq.2]
  rw [lqJumpThreshold_def]
  exact mul_pos (div_pos h2q (by positivity)) (lqJumpPoint_pos hγ hlam hq)

theorem lqJumpThreshold_nonneg {γ lam q : ℝ} (hγ : 0 ≤ γ) (hlam : 0 ≤ lam)
    (hq : q ∈ Set.Ioo 0 1) : 0 ≤ lqJumpThreshold γ lam q := by
  have h1q : 0 < 1 - q := sub_pos.2 hq.2
  have h2q : 0 < 2 - q := by linarith [hq.2]
  rw [lqJumpThreshold_def]
  exact mul_nonneg (div_nonneg h2q.le (by positivity)) (lqJumpPoint_nonneg hγ hlam hq)

/-- Auxiliary scalar Euler–Lagrange map `ϕ(t) := t + γ λ q t^(q - 1)` for `t > 0`. -/
noncomputable def lqScalarPhi (γ lam q t : ℝ) : ℝ :=
  t + γ * lam * q * t ^ (q - 1)

theorem lqScalarPhi_def (γ lam q : ℝ) :
    lqScalarPhi γ lam q = fun t ↦ t + γ * lam * q * t ^ (q - 1) := by rfl

@[simp, grind =]
theorem lqScalarPhi_apply (γ lam q t : ℝ) :
    lqScalarPhi γ lam q t = t + γ * lam * q * t ^ (q - 1) := by rfl

theorem lqScalarPhi_at_lqJumpPoint {γ lam q : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (hq : q ∈ Set.Ioo 0 1) :
    lqScalarPhi γ lam q (lqJumpPoint γ lam q) = lqJumpThreshold γ lam q := by
  set t₀ := lqJumpPoint γ lam q
  have ht₀ : 0 < t₀ := lqJumpPoint_pos hγ hlam hq
  have hpow : t₀ ^ (2 - q) = 2 * γ * lam * (1 - q) := lqJumpPoint_rpow_two_sub hγ hlam hq
  have h1q : 1 - q ≠ 0 := (sub_pos.2 hq.2).ne'
  have hterm : γ * lam * t₀ ^ (q - 1) = t₀ / (2 * (1 - q)) := by
    have hsplit : t₀ ^ (2 - q) * t₀ ^ (q - 1) = t₀ := by
      rw [← Real.rpow_add ht₀, show (2 - q) + (q - 1) = 1 by ring, Real.rpow_one]
    calc γ * lam * t₀ ^ (q - 1)
        = (2 * γ * lam * (1 - q)) * t₀ ^ (q - 1) / (2 * (1 - q)) := by field_simp [h1q]
      _ = (t₀ ^ (2 - q) * t₀ ^ (q - 1)) / (2 * (1 - q)) := by rw [hpow]
      _ = t₀ / (2 * (1 - q)) := by rw [hsplit]
  rw [lqScalarPhi_apply, lqJumpThreshold_def]
  calc t₀ + γ * lam * q * t₀ ^ (q - 1) = t₀ + q * (γ * lam * t₀ ^ (q - 1)) := by ring
    _ = t₀ + q * (t₀ / (2 * (1 - q))) := by rw [hterm]
    _ = ((2 - q) / (2 * (1 - q))) * t₀ := by field_simp [h1q]; ring

theorem lqScalarPhi_hasDerivAt {γ lam q t : ℝ} (ht : 0 < t) :
    HasDerivAt (lqScalarPhi γ lam q) (1 - γ * lam * q * (1 - q) * t ^ (q - 2)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ s + γ * lam * q * s ^ (q - 1))
      (1 + γ * lam * q * ((q - 1) * t ^ (q - 1 - 1))) t :=
    (hasDerivAt_id t).add ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul _)
  have hrew : 1 + γ * lam * q * ((q - 1) * t ^ (q - 1 - 1)) =
      1 - γ * lam * q * (1 - q) * t ^ (q - 2) := by
    rw [show q - 1 - 1 = q - 2 by ring]; ring
  rw [hrew] at hd
  exact hd

theorem lqScalarPhi_contDiffAt {γ lam q t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ 2 (lqScalarPhi γ lam q) t :=
  contDiffAt_id.add (contDiffAt_const.mul (Real.contDiffAt_rpow_const_of_ne ht.ne'))

theorem lqScalarPhi_deriv_ge {γ lam q t : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (hq : q ∈ Set.Ioo 0 1) (ht : lqJumpPoint γ lam q ≤ t) :
    1 - q / 2 ≤ 1 - γ * lam * q * (1 - q) * t ^ (q - 2) := by
  have ht₀ : 0 < lqJumpPoint γ lam q := lqJumpPoint_pos hγ hlam hq
  have ht_pos : 0 < t := ht₀.trans_le ht
  have hq_pos : 0 < q := hq.1
  have h1q : 0 < 1 - q := sub_pos.2 hq.2
  have hrpow : t ^ (q - 2) ≤ (lqJumpPoint γ lam q) ^ (q - 2) := by
    rw [show q - 2 = -(2 - q) by ring, Real.rpow_neg ht_pos.le, Real.rpow_neg ht₀.le]
    rw [inv_le_inv₀ (Real.rpow_pos_of_pos ht_pos _) (Real.rpow_pos_of_pos ht₀ _)]
    exact Real.rpow_le_rpow ht₀.le ht (by linarith [hq.2])
  have heq : (lqJumpPoint γ lam q) ^ (q - 2) = (2 * γ * lam * (1 - q))⁻¹ := by
    rw [show q - 2 = -(2 - q) by ring, Real.rpow_neg ht₀.le, lqJumpPoint_rpow_two_sub hγ hlam hq]
  have hmul : γ * lam * q * (1 - q) * t ^ (q - 2) ≤ q / 2 := by
    calc γ * lam * q * (1 - q) * t ^ (q - 2)
        ≤ γ * lam * q * (1 - q) * (lqJumpPoint γ lam q) ^ (q - 2) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = γ * lam * q * (1 - q) * (2 * γ * lam * (1 - q))⁻¹ := by rw [heq]
      _ = q / 2 := by field_simp [hγ.ne', hlam.ne', h1q.ne']
  linarith

theorem lqScalarPhi_strictMonoOn {γ lam q : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (hq : q ∈ Set.Ioo 0 1) :
    StrictMonoOn (lqScalarPhi γ lam q) (Set.Ici (lqJumpPoint γ lam q)) := by
  have ht₀ : 0 < lqJumpPoint γ lam q := lqJumpPoint_pos hγ hlam hq
  have hderiv_pos : ∀ t ∈ interior (Set.Ici (lqJumpPoint γ lam q)),
      0 < deriv (lqScalarPhi γ lam q) t := fun t ht ↦ by
    rw [interior_Ici] at ht
    have ht_pos : 0 < t := ht₀.trans ht
    rw [(lqScalarPhi_hasDerivAt (γ := γ) (lam := lam) (q := q) ht_pos).deriv]
    have hge := lqScalarPhi_deriv_ge hγ hlam hq ht.le
    linarith [hq.2]
  have hcont : ContinuousOn (lqScalarPhi γ lam q) (Set.Ici (lqJumpPoint γ lam q)) := fun t ht ↦
    (lqScalarPhi_hasDerivAt (γ := γ) (lam := lam) (q := q)
      (ht₀.trans_le ht)).continuousAt.continuousWithinAt
  exact strictMonoOn_of_deriv_pos (convex_Ici _) hcont hderiv_pos

private lemma lqScalarPhi_existsUnique {γ lam q a : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (hq : q ∈ Set.Ioo 0 1) (ha : lqJumpThreshold γ lam q < a) :
    ∃! t : ℝ, lqJumpPoint γ lam q < t ∧ lqScalarPhi γ lam q t = a := by
  set t₀ := lqJumpPoint γ lam q
  have ht₀ : 0 < t₀ := lqJumpPoint_pos hγ hlam hq
  let b : ℝ := max t₀ a + 1
  have htb : t₀ < b := by dsimp [b]; linarith [le_max_left t₀ a]
  have hcont : ContinuousOn (lqScalarPhi γ lam q) (Icc t₀ b) := fun s hs ↦
    (lqScalarPhi_hasDerivAt (γ := γ) (lam := lam) (q := q)
      (ht₀.trans_le hs.1)).continuousAt.continuousWithinAt
  have hfa : lqScalarPhi γ lam q t₀ < a := by
    rwa [lqScalarPhi_at_lqJumpPoint hγ hlam hq]
  have hfb : a < lqScalarPhi γ lam q b := by
    have hb_pos : 0 < b := ht₀.trans htb
    have hterm : 0 ≤ γ * lam * q * b ^ (q - 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg hγ.le hlam.le) hq.1.le) (Real.rpow_nonneg hb_pos.le _)
    have hba : a < b := by dsimp [b]; linarith [le_max_right t₀ a]
    rw [lqScalarPhi_apply]; linarith
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Ioo htb.le hcont ⟨hfa, hfb⟩
  refine ⟨t, ⟨ht_mem.1, ht_eq⟩, fun s ⟨hs_lt, hs_eq⟩ ↦ ?_⟩
  exact (lqScalarPhi_strictMonoOn hγ hlam hq).injOn (mem_Ici.2 hs_lt.le)
    (mem_Ici.2 ht_mem.1.le) (hs_eq.trans ht_eq.symm)

private lemma lqScalarObj_toReal (lam q γ u t : ℝ) :
    (highOrderProxObj (lqScalarReg lam q) 2 γ u t).toReal =
      (t - u) ^ 2 / (2 * γ) + lam * |t| ^ q := by
  rw [highOrderProxObj_apply, lqScalarReg_apply, ← EReal.coe_add, EReal.toReal_coe,
    Real.norm_eq_abs, Real.rpow_two, sq_abs]
  ring_nf

private lemma lqScalarObj_eq_coe (lam q γ u t : ℝ) :
    highOrderProxObj (lqScalarReg lam q) 2 γ u t =
      (((t - u) ^ 2 / (2 * γ) + lam * |t| ^ q : ℝ) : EReal) := by
  rw [highOrderProxObj_apply, lqScalarReg_apply, ← EReal.coe_add, Real.norm_eq_abs,
    Real.rpow_two, sq_abs]
  congr 1; ring_nf

private lemma lqScalarObj_sub_zero_factor {γ lam q a t : ℝ} (hγ : 0 < γ) (hq : 0 < q)
    (ht : 0 < t) :
    ((t - a) ^ 2 / (2 * γ) + lam * |t| ^ q) - ((0 - a) ^ 2 / (2 * γ) + lam * |(0 : ℝ)| ^ q) =
      (t / γ) * ((t / 2 + γ * lam * t ^ (q - 1)) - a) := by
  rw [abs_zero, Real.zero_rpow hq.ne', abs_of_pos ht, mul_zero, add_zero]
  have hmul : t * t ^ (q - 1) = t ^ q := by
    calc t * t ^ (q - 1) = t ^ (1 : ℝ) * t ^ (q - 1) := by rw [Real.rpow_one]
      _ = t ^ (1 + (q - 1)) := (Real.rpow_add ht _ _).symm
      _ = t ^ q := by ring_nf
  calc ((t - a) ^ 2 / (2 * γ) + lam * t ^ q) - (0 - a) ^ 2 / (2 * γ)
      = (t ^ 2 - 2 * a * t) / (2 * γ) + lam * (t * t ^ (q - 1)) := by rw [hmul]; ring
    _ = (t / γ) * ((t / 2 + γ * lam * t ^ (q - 1)) - a) := by field_simp [hγ.ne']; ring

private lemma lqScalarTheta_ge_threshold {γ lam q t : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (hq : q ∈ Set.Ioo 0 1) (ht : 0 < t) :
    lqJumpThreshold γ lam q ≤ t / 2 + γ * lam * t ^ (q - 1) := by
  let θ : ℝ → ℝ := fun s ↦ s / 2 + γ * lam * s ^ (q - 1)
  let θ' : ℝ → ℝ := fun s ↦ 1 / 2 - γ * lam * (1 - q) * s ^ (q - 2)
  set t₀ := lqJumpPoint γ lam q
  have ht₀ : 0 < t₀ := lqJumpPoint_pos hγ hlam hq
  have h1q : 0 < 1 - q := sub_pos.2 hq.2
  have hderiv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt θ (θ' s) s := fun s hs ↦ by
    have hs_ne : s ≠ 0 := (show (0 : ℝ) < s from hs).ne'
    have h1 : HasDerivAt (fun x : ℝ ↦ x / 2) (1 / 2) s := (hasDerivAt_id s).div_const 2
    have h2 : HasDerivAt (fun x : ℝ ↦ γ * lam * x ^ (q - 1))
        (γ * lam * ((q - 1) * s ^ (q - 1 - 1))) s :=
      (Real.hasDerivAt_rpow_const (Or.inl hs_ne)).const_mul (γ * lam)
    have hrew : 1 / 2 + γ * lam * ((q - 1) * s ^ (q - 1 - 1)) = θ' s := by
      dsimp only [θ']; rw [show q - 1 - 1 = q - 2 by ring]; ring
    exact hrew ▸ h1.add h2
  have hθ_at : θ t₀ = lqJumpThreshold γ lam q := by
    have hpow : t₀ ^ (2 - q) = 2 * γ * lam * (1 - q) := lqJumpPoint_rpow_two_sub hγ hlam hq
    have hsplit : t₀ ^ (2 - q) * t₀ ^ (q - 1) = t₀ := by
      rw [← Real.rpow_add ht₀, show (2 - q) + (q - 1) = 1 by ring, Real.rpow_one]
    have hterm : γ * lam * t₀ ^ (q - 1) = t₀ / (2 * (1 - q)) := by
      calc γ * lam * t₀ ^ (q - 1)
          = (2 * γ * lam * (1 - q)) * t₀ ^ (q - 1) / (2 * (1 - q)) := by field_simp [h1q.ne']
        _ = (t₀ ^ (2 - q) * t₀ ^ (q - 1)) / (2 * (1 - q)) := by rw [hpow]
        _ = t₀ / (2 * (1 - q)) := by rw [hsplit]
    dsimp only [θ]; rw [hterm, lqJumpThreshold_def]
    field_simp [h1q.ne']; ring
  have h2q : 0 < 2 - q := by linarith [hq.2]
  have hθ'_sign : ∀ s : ℝ, 0 < s →
      (s < t₀ → θ' s < 0) ∧ (t₀ < s → 0 < θ' s) := fun s hs ↦ by
    have hpow₀ : (t₀ ^ (q - 2)) = (2 * γ * lam * (1 - q))⁻¹ := by
      rw [show q - 2 = -(2 - q) by ring, Real.rpow_neg ht₀.le,
        lqJumpPoint_rpow_two_sub hγ hlam hq]
    have hc_pos : 0 < γ * lam * (1 - q) := by positivity
    constructor
    · intro hst
      have hlt : t₀ ^ (q - 2) < s ^ (q - 2) := by
        rw [show q - 2 = -(2 - q) by ring, Real.rpow_neg hs.le, Real.rpow_neg ht₀.le,
          inv_lt_inv₀ (Real.rpow_pos_of_pos ht₀ _) (Real.rpow_pos_of_pos hs _)]
        exact Real.rpow_lt_rpow hs.le hst h2q
      have hmul : 1 / 2 < γ * lam * (1 - q) * s ^ (q - 2) := by
        calc 1 / 2 = γ * lam * (1 - q) * (2 * γ * lam * (1 - q))⁻¹ := by
              field_simp [hγ.ne', hlam.ne', h1q.ne']
          _ = γ * lam * (1 - q) * t₀ ^ (q - 2) := by rw [hpow₀]
          _ < γ * lam * (1 - q) * s ^ (q - 2) := mul_lt_mul_of_pos_left hlt hc_pos
      dsimp only [θ']; linarith
    · intro hts
      have hlt : s ^ (q - 2) < t₀ ^ (q - 2) := by
        rw [show q - 2 = -(2 - q) by ring, Real.rpow_neg hs.le, Real.rpow_neg ht₀.le,
          inv_lt_inv₀ (Real.rpow_pos_of_pos hs _) (Real.rpow_pos_of_pos ht₀ _)]
        exact Real.rpow_lt_rpow ht₀.le hts h2q
      have hmul : γ * lam * (1 - q) * s ^ (q - 2) < 1 / 2 := by
        calc γ * lam * (1 - q) * s ^ (q - 2)
            < γ * lam * (1 - q) * t₀ ^ (q - 2) := mul_lt_mul_of_pos_left hlt hc_pos
          _ = γ * lam * (1 - q) * (2 * γ * lam * (1 - q))⁻¹ := by rw [hpow₀]
          _ = 1 / 2 := by field_simp [hγ.ne', hlam.ne', h1q.ne']
      dsimp only [θ']; linarith
  rw [← hθ_at]
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · have hcont : ContinuousOn θ (Icc t t₀) := fun s hs ↦
      (hderiv s (ht.trans_le hs.1)).continuousAt.continuousWithinAt
    have hd : ∀ s ∈ Ioo t t₀, HasDerivAt θ (θ' s) s := fun s hs ↦
      hderiv s (ht.trans hs.1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope θ θ' hlt hcont hd
    have hneg : θ' ξ < 0 := (hθ'_sign ξ (ht.trans hξ.1)).1 hξ.2
    have hdiv : (θ t₀ - θ t) / (t₀ - t) < 0 := hslope ▸ hneg
    have hdiff : θ t₀ - θ t < 0 := (div_neg_iff.1 hdiv).elim
      (fun h ↦ absurd h.2 (sub_pos.2 hlt).not_gt) (fun h ↦ h.1)
    change θ t₀ ≤ θ t; linarith
  · exact le_rfl
  · have hcont : ContinuousOn θ (Icc t₀ t) := fun s hs ↦
      (hderiv s (ht₀.trans_le hs.1)).continuousAt.continuousWithinAt
    have hd : ∀ s ∈ Ioo t₀ t, HasDerivAt θ (θ' s) s := fun s hs ↦
      hderiv s (ht₀.trans hs.1)
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope θ θ' hgt hcont hd
    have hpos : 0 < θ' ξ := (hθ'_sign ξ (ht₀.trans hξ.1)).2 hξ.1
    have hdiv : 0 < (θ t - θ t₀) / (t - t₀) := hslope ▸ hpos
    have hdiff : 0 < θ t - θ t₀ := (div_pos_iff.1 hdiv).elim
      (fun h ↦ h.1) (fun h ↦ absurd h.2 (sub_pos.2 hgt).not_gt)
    change θ t₀ ≤ θ t; linarith

theorem highOrderProxOp_lqScalarReg_eq_zero_of_abs_lt {γ lam q u : ℝ} (hγ : 0 < γ)
    (hlam : 0 < lam) (hq : q ∈ Set.Ioo 0 1) (hu : |u| < lqJumpThreshold γ lam q) :
    highOrderProxOp (lqScalarReg lam q) 2 γ u = {0} := by
  have hstrict : ∀ t : ℝ, t ≠ 0 →
      highOrderProxObj (lqScalarReg lam q) 2 γ u 0 <
        highOrderProxObj (lqScalarReg lam q) 2 γ u t := fun t ht ↦ by
    rw [lqScalarObj_eq_coe, lqScalarObj_eq_coe, EReal.coe_lt_coe_iff]
    have habs_t : 0 < |t| := abs_pos.2 ht
    have h1 : (|t| - |u|) ^ 2 ≤ (t - u) ^ 2 := by
      have hmul : t * u ≤ |t| * |u| := by
        simpa [abs_mul] using le_abs_self (t * u)
      nlinarith [sq_abs t, sq_abs u]
    have hge_abs :
        (|t| - |u|) ^ 2 / (2 * γ) + lam * |t| ^ q ≤ (t - u) ^ 2 / (2 * γ) + lam * |t| ^ q :=
      add_le_add_left (div_le_div_of_nonneg_right h1 (by positivity)) _
    have h0_eq : (0 - u) ^ 2 / (2 * γ) + lam * |(0 : ℝ)| ^ q =
        (0 - |u|) ^ 2 / (2 * γ) + lam * |(0 : ℝ)| ^ q := by
      simp [sq_abs]
    have hdiff := lqScalarObj_sub_zero_factor hγ hq.1 habs_t (a := |u|) (lam := lam)
    have hθ := lqScalarTheta_ge_threshold hγ hlam hq habs_t
    have hpos : 0 < (|t| / γ) * ((|t| / 2 + γ * lam * |t| ^ (q - 1)) - |u|) :=
      mul_pos (div_pos habs_t hγ) (by linarith)
    rw [abs_of_pos habs_t] at hdiff
    linarith [hdiff, hge_abs, h0_eq, hpos]
  have h0_min : IsMinOn (highOrderProxObj (lqScalarReg lam q) 2 γ u) Set.univ (0 : ℝ) :=
    isMinOn_univ_iff.2 fun t ↦ by
      rcases eq_or_ne t 0 with rfl | ht
      · exact le_rfl
      · exact (hstrict t ht).le
  have h0_mem : (0 : ℝ) ∈ highOrderProxOp (lqScalarReg lam q) 2 γ u :=
    mem_highOrderProxOp_of_isMinOn (by rw [lqScalarObj_eq_coe]; exact EReal.coe_ne_bot _)
      (by rw [lqScalarObj_eq_coe]; exact EReal.coe_ne_top _) h0_min
  ext t
  rw [Set.mem_singleton_iff]
  refine ⟨fun ht ↦ ?_, fun ht ↦ ht ▸ h0_mem⟩
  by_contra hne
  exact (hstrict t hne).not_ge ((ht.2.2.le).trans (highOrderMoreauEnv_le _ _ _ _ _))

theorem proxSelection_lqScalarReg_eq_zero_of_abs_lt {γ lam q u : ℝ} (hγ : 0 < γ)
    (hlam : 0 < lam) (hq : q ∈ Set.Ioo 0 1) (hu : |u| < lqJumpThreshold γ lam q) :
    proxSelection (lqScalarReg lam q) γ u = 0 :=
  proxSelection_eq_of_eq_singleton (highOrderProxOp_lqScalarReg_eq_zero_of_abs_lt hγ hlam hq hu)

private lemma lqScalar_pos_unique_min {γ lam q a tStar : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (hq : q ∈ Set.Ioo 0 1) (ha : lqJumpThreshold γ lam q < a)
    (htStar_gt : lqJumpPoint γ lam q < tStar) (htStar_eq : lqScalarPhi γ lam q tStar = a) :
    ∀ t : ℝ, 0 ≤ t → t ≠ tStar →
      (tStar - a) ^ 2 / (2 * γ) + lam * |tStar| ^ q <
        (t - a) ^ 2 / (2 * γ) + lam * |t| ^ q := by
  let f : ℝ → ℝ := fun t ↦ (t - a) ^ 2 / (2 * γ) + lam * t ^ q
  let f' : ℝ → ℝ := fun t ↦ (lqScalarPhi γ lam q t - a) / γ
  let f'' : ℝ → ℝ := fun t ↦ (1 - γ * lam * q * (1 - q) * t ^ (q - 2)) / γ
  set t₀ := lqJumpPoint γ lam q
  have ht₀ : 0 < t₀ := lqJumpPoint_pos hγ hlam hq
  have htStar_pos : 0 < tStar := ht₀.trans htStar_gt
  have h1q : 0 < 1 - q := sub_pos.2 hq.2
  have h2q : 0 < 2 - q := by linarith [hq.2]
  have hq_pos : 0 < q := hq.1
  have hcq_pos : 0 < γ * lam * q * (1 - q) := by positivity
  let tInf : ℝ := (γ * lam * q * (1 - q)) ^ (1 / (2 - q))
  have htInf_pos : 0 < tInf := Real.rpow_pos_of_pos hcq_pos _
  have htInf_lt : tInf < t₀ := by
    have hmul : γ * lam * q * (1 - q) < 2 * γ * lam * (1 - q) := by
      have : γ * lam * (1 - q) * q < γ * lam * (1 - q) * 2 :=
        mul_lt_mul_of_pos_left (by linarith [hq.2]) (by positivity)
      linarith
    exact Real.rpow_lt_rpow hcq_pos.le hmul (one_div_pos.2 h2q)
  have htInf_lt_Star : tInf < tStar := htInf_lt.trans htStar_gt
  have hf_cont : ContinuousOn f (Ici 0) := fun t _ ↦ by
    have h1 : ContinuousAt (fun s : ℝ ↦ (s - a) ^ 2 / (2 * γ)) t := by fun_prop
    have h2 : ContinuousAt (fun s : ℝ ↦ lam * s ^ q) t :=
      continuousAt_const.mul ((Real.continuous_rpow_const hq.1.le).continuousAt)
    exact (h1.add h2).continuousWithinAt
  have hf_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f (f' t) t := fun t ht ↦ by
    have ht_pos : 0 < t := ht
    have h1 : HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2 / (2 * γ)) ((t - a) / γ) t := by
      have hsq := ((hasDerivAt_id t).sub_const a).pow 2
      have hd := (hsq.div_const (2 * γ)).congr_deriv (show
        (↑2 * (id t - a) ^ (2 - 1) * 1) / (2 * γ) = (t - a) / γ by simp; ring)
      exact hd
    have h2 : HasDerivAt (fun s : ℝ ↦ lam * s ^ q) (lam * q * t ^ (q - 1)) t := by
      simpa [mul_assoc] using (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).const_mul lam
    convert h1.add h2 using 1
    dsimp only [f', lqScalarPhi]; field_simp [hγ.ne']; ring
  have hf'_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt f' (f'' t) t := fun t ht ↦
    (lqScalarPhi_hasDerivAt ht).sub_const a |>.div_const γ
  have hf''_sign : ∀ t : ℝ, 0 < t →
      (t < tInf → f'' t < 0) ∧ (tInf < t → 0 < f'' t) := fun t ht ↦ by
    have hpow_inf : tInf ^ (q - 2) = (γ * lam * q * (1 - q))⁻¹ := by
      rw [show q - 2 = -(2 - q) by ring, Real.rpow_neg htInf_pos.le,
        ← Real.rpow_mul hcq_pos.le, one_div_mul_cancel h2q.ne', Real.rpow_one]
    constructor
    · intro hti
      have hlt : tInf ^ (q - 2) < t ^ (q - 2) := by
        rw [show q - 2 = -(2 - q) by ring, Real.rpow_neg ht.le, Real.rpow_neg htInf_pos.le,
          inv_lt_inv₀ (Real.rpow_pos_of_pos htInf_pos _) (Real.rpow_pos_of_pos ht _)]
        exact Real.rpow_lt_rpow ht.le hti h2q
      have hmul : 1 < γ * lam * q * (1 - q) * t ^ (q - 2) := by
        calc (1 : ℝ) = (γ * lam * q * (1 - q)) * (γ * lam * q * (1 - q))⁻¹ := by
              field_simp [hγ.ne', hlam.ne', hq.1.ne', h1q.ne']
          _ = (γ * lam * q * (1 - q)) * tInf ^ (q - 2) := by rw [hpow_inf]
          _ < (γ * lam * q * (1 - q)) * t ^ (q - 2) :=
              mul_lt_mul_of_pos_left hlt hcq_pos
      dsimp only [f'']
      exact div_neg_of_neg_of_pos (by linarith) hγ
    · intro hit
      have hlt : t ^ (q - 2) < tInf ^ (q - 2) := by
        rw [show q - 2 = -(2 - q) by ring, Real.rpow_neg ht.le, Real.rpow_neg htInf_pos.le,
          inv_lt_inv₀ (Real.rpow_pos_of_pos ht _) (Real.rpow_pos_of_pos htInf_pos _)]
        exact Real.rpow_lt_rpow htInf_pos.le hit h2q
      have hmul : γ * lam * q * (1 - q) * t ^ (q - 2) < 1 := by
        calc (γ * lam * q * (1 - q)) * t ^ (q - 2)
            < (γ * lam * q * (1 - q)) * tInf ^ (q - 2) :=
              mul_lt_mul_of_pos_left hlt hcq_pos
          _ = (γ * lam * q * (1 - q)) * (γ * lam * q * (1 - q))⁻¹ := by rw [hpow_inf]
          _ = 1 := by field_simp [hγ.ne', hlam.ne', hq.1.ne', h1q.ne']
      dsimp only [f'']
      exact div_pos (by linarith) hγ
  have hf'_mono_right : StrictMonoOn f' (Ici tInf) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici tInf)
    · intro s hs
      exact (hf'_deriv s (htInf_pos.trans_le hs)).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hf'_deriv s (htInf_pos.trans hs)).deriv]
      exact (hf''_sign s (htInf_pos.trans hs)).2 hs
  have hf'_anti_left : StrictAntiOn f' (Ioc 0 tInf) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 tInf)
    · intro s hs
      exact (hf'_deriv s hs.1).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioc] at hs
      rw [(hf'_deriv s hs.1).deriv]
      exact (hf''_sign s hs.1).1 hs.2
  have hf'_star : f' tStar = 0 := by
    dsimp only [f']; rw [htStar_eq, sub_self, zero_div]
  have hf'_t0_neg : f' t₀ < 0 := by
    dsimp only [f']
    rw [lqScalarPhi_at_lqJumpPoint hγ hlam hq]
    exact div_neg_of_neg_of_pos (sub_neg.2 ha) hγ
  have hf'_neg_mid : ∀ t : ℝ, t₀ ≤ t → t < tStar → f' t < 0 := fun t ht0 ht_lt ↦ by
    have hlt := hf'_mono_right (htInf_lt.le.trans ht0) htInf_lt_Star.le ht_lt
    rwa [hf'_star] at hlt
  have hf'_pos_right : ∀ t : ℝ, tStar < t → 0 < f' t := fun t ht_gt ↦ by
    have hlt := hf'_mono_right htInf_lt_Star.le (htInf_lt_Star.le.trans ht_gt.le) ht_gt
    rwa [hf'_star] at hlt
  have hf'_inf_neg : f' tInf < 0 := by
    have hlt := hf'_mono_right le_rfl htInf_lt.le htInf_lt
    exact hlt.trans hf'_t0_neg
  have hf'_tInf_lt_t0 : f' tInf < 0 := hf'_inf_neg
  have hf_zero : f tStar < f 0 := by
    have hsub := lqScalarObj_sub_zero_factor hγ hq.1 htStar_pos (a := a) (lam := lam)
    rw [abs_of_pos htStar_pos, abs_zero, Real.zero_rpow hq.1.ne', mul_zero, add_zero] at hsub
    have hpow_star : t₀ ^ (2 - q) < tStar ^ (2 - q) :=
      Real.rpow_lt_rpow ht₀.le htStar_gt h2q
    have hpow0 : t₀ ^ (2 - q) = 2 * γ * lam * (1 - q) := lqJumpPoint_rpow_two_sub hγ hlam hq
    have hsplit : tStar ^ (2 - q) * tStar ^ (q - 1) = tStar := by
      rw [← Real.rpow_add htStar_pos, show (2 - q) + (q - 1) = 1 by ring, Real.rpow_one]
    have hmul_lt : 2 * γ * lam * (1 - q) * tStar ^ (q - 1) < tStar := by
      calc 2 * γ * lam * (1 - q) * tStar ^ (q - 1)
          = t₀ ^ (2 - q) * tStar ^ (q - 1) := by rw [hpow0]
        _ < tStar ^ (2 - q) * tStar ^ (q - 1) :=
            mul_lt_mul_of_pos_right hpow_star (Real.rpow_pos_of_pos htStar_pos _)
        _ = tStar := hsplit
    have hlt_phi : tStar / 2 + γ * lam * tStar ^ (q - 1) < lqScalarPhi γ lam q tStar := by
      rw [lqScalarPhi_apply]
      linarith
    have hdiff_neg : (tStar / 2 + γ * lam * tStar ^ (q - 1)) - a < 0 := by
      linarith [htStar_eq]
    have hmul_neg : (tStar / γ) * ((tStar / 2 + γ * lam * tStar ^ (q - 1)) - a) < 0 :=
      mul_neg_of_pos_of_neg (div_pos htStar_pos hγ) hdiff_neg
    dsimp only [f]
    rw [Real.zero_rpow hq.1.ne', mul_zero, add_zero]
    linarith
  have hf_strictAnti_mid : StrictAntiOn f (Icc t₀ tStar) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc t₀ tStar)
    · exact hf_cont.mono (fun s hs ↦ ht₀.le.trans hs.1)
    · intro s hs
      rw [interior_Icc] at hs
      rw [(hf_deriv s (ht₀.trans hs.1)).deriv]
      exact hf'_neg_mid s hs.1.le hs.2
  have hf_strictMono_right : StrictMonoOn f (Ici tStar) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici tStar)
    · exact hf_cont.mono (fun s hs ↦ htStar_pos.le.trans hs)
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hf_deriv s (htStar_pos.trans hs)).deriv]
      exact hf'_pos_right s hs
  have hf_star_lt_tInf : f tStar < f tInf := by
    have h_t0 : f tStar < f t₀ := hf_strictAnti_mid (mem_Icc.2 ⟨le_rfl, htStar_gt.le⟩)
      (mem_Icc.2 ⟨htStar_gt.le, le_rfl⟩) htStar_gt
    have hstrictAnti_inf : StrictAntiOn f (Icc tInf t₀) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc tInf t₀)
      · exact hf_cont.mono (fun s hs ↦ htInf_pos.le.trans hs.1)
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hf_deriv s (htInf_pos.trans hs.1)).deriv]
        have hlt := hf'_mono_right hs.1.le htInf_lt.le hs.2
        exact hlt.trans hf'_t0_neg
    have h_inf : f t₀ < f tInf := hstrictAnti_inf (mem_Icc.2 ⟨le_rfl, htInf_lt.le⟩)
      (mem_Icc.2 ⟨htInf_lt.le, le_rfl⟩) htInf_lt
    exact h_t0.trans h_inf
  have hf_star_lt_left : ∀ s : ℝ, 0 < s → s ≤ tInf → f tStar < f s := by
    intro s hs_pos hs_le
    by_contra hle; push Not at hle
    have hlt_0 : f s < f 0 := hle.trans_lt hf_zero
    have hlt_inf : f s < f tInf := hle.trans_lt hf_star_lt_tInf
    have h0s : 0 < s := hs_pos
    obtain ⟨ξ₁, hξ₁, hslope₁⟩ := exists_hasDerivAt_eq_slope f f' h0s
      (hf_cont.mono (fun u hu ↦ hu.1)) (fun u hu ↦ hf_deriv u hu.1)
    have hf'_ξ₁_neg : f' ξ₁ < 0 := by
      have hdiv : (f s - f 0) / (s - 0) < 0 := div_neg_of_neg_of_pos (sub_neg.2 hlt_0) (by linarith)
      exact hslope₁.symm ▸ hdiv
    rcases eq_or_lt_of_le hs_le with rfl | hst
    · have hanti := hf'_anti_left (mem_Ioc.2 ⟨hξ₁.1, hξ₁.2.le⟩)
        (mem_Ioc.2 ⟨htInf_pos, le_rfl⟩) hξ₁.2
      linarith [hf'_tInf_lt_t0]
    · obtain ⟨ξ₂, hξ₂, hslope₂⟩ := exists_hasDerivAt_eq_slope f f' hst
        (hf_cont.mono (fun u hu ↦ hs_pos.le.trans hu.1))
        (fun u hu ↦ hf_deriv u (hs_pos.trans hu.1))
      have hf'_ξ₂_pos : 0 < f' ξ₂ := by
        have hdiv : 0 < (f tInf - f s) / (tInf - s) :=
          div_pos (sub_pos.2 hlt_inf) (sub_pos.2 hst)
        exact hslope₂.symm ▸ hdiv
      have hξ_ord : ξ₁ < ξ₂ := hξ₁.2.trans hξ₂.1
      have hξ₁_mem : ξ₁ ∈ Ioc 0 tInf := ⟨hξ₁.1, hξ₁.2.le.trans hs_le⟩
      have hξ₂_mem : ξ₂ ∈ Ioc 0 tInf := ⟨hs_pos.trans hξ₂.1, hξ₂.2.le⟩
      have hanti := hf'_anti_left hξ₁_mem hξ₂_mem hξ_ord
      linarith
  intro t ht0 ht_ne
  rw [abs_of_nonneg ht0, abs_of_pos htStar_pos]
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simpa [f, abs_zero] using hf_zero
  · rcases lt_trichotomy t tStar with ht_lt | rfl | ht_gt
    · by_cases htle : t ≤ tInf
      · exact hf_star_lt_left t ht_pos htle
      · push Not at htle
        by_cases ht0le : t ≤ t₀
        · have hstrictAnti_inf : StrictAntiOn f (Icc tInf t₀) := by
            apply strictAntiOn_of_deriv_neg (convex_Icc tInf t₀)
            · exact hf_cont.mono (fun s hs ↦ htInf_pos.le.trans hs.1)
            · intro s hs
              rw [interior_Icc] at hs
              rw [(hf_deriv s (htInf_pos.trans hs.1)).deriv]
              exact (hf'_mono_right hs.1.le htInf_lt.le hs.2).trans hf'_t0_neg
          have h1 : f t₀ ≤ f t := by
            rcases eq_or_lt_of_le ht0le with rfl | hlt0
            · exact le_rfl
            · exact (hstrictAnti_inf ⟨htle.le, ht0le⟩ ⟨htInf_lt.le, le_rfl⟩ hlt0).le
          have h2 : f tStar < f t₀ := hf_strictAnti_mid ⟨le_rfl, htStar_gt.le⟩
            ⟨htStar_gt.le, le_rfl⟩ htStar_gt
          exact h2.trans_le h1
        · push Not at ht0le
          exact hf_strictAnti_mid ⟨ht0le.le, ht_lt.le⟩ ⟨htStar_gt.le, le_rfl⟩ ht_lt
    · exact absurd rfl ht_ne
    · exact hf_strictMono_right le_rfl ht_gt.le ht_gt

theorem highOrderProxOp_lqScalarReg_eq_singleton_of_abs_gt {γ lam q u : ℝ} (hγ : 0 < γ)
    (hlam : 0 < lam) (hq : q ∈ Set.Ioo 0 1) (hu : lqJumpThreshold γ lam q < |u|) :
    ∃! t : ℝ, lqJumpPoint γ lam q < t ∧ lqScalarPhi γ lam q t = |u| ∧
      highOrderProxOp (lqScalarReg lam q) 2 γ u = {Real.sign u * t} := by
  obtain ⟨tStar, ⟨htStar_gt, htStar_eq⟩, htStar_uniq⟩ := lqScalarPhi_existsUnique hγ hlam hq hu
  have htStar_pos : 0 < tStar := (lqJumpPoint_pos hγ hlam hq).trans htStar_gt
  have hu_ne : u ≠ 0 := by
    intro hu0
    rw [hu0, abs_zero] at hu
    linarith [lqJumpThreshold_pos hγ hlam hq]
  have hsign_sq : (Real.sign u) ^ 2 = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero u hu_ne with hs | hs <;> simp [hs]
  have hsign_u : Real.sign u * u = |u| := by
    rcases lt_or_gt_of_ne hu_ne with hneg | hpos
    · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
    · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; ring
  have hmin : ∀ t : ℝ, t ≠ Real.sign u * tStar →
      highOrderProxObj (lqScalarReg lam q) 2 γ u (Real.sign u * tStar) <
        highOrderProxObj (lqScalarReg lam q) 2 γ u t := fun t ht_ne ↦ by
    rw [lqScalarObj_eq_coe, lqScalarObj_eq_coe, EReal.coe_lt_coe_iff]
    have h_abs_eq : (Real.sign u * tStar - u) ^ 2 / (2 * γ) + lam * |Real.sign u * tStar| ^ q =
        (tStar - |u|) ^ 2 / (2 * γ) + lam * |tStar| ^ q := by
      have h1 : (Real.sign u * tStar - u) ^ 2 = (tStar - |u|) ^ 2 := by
        have hs : Real.sign u * tStar - u = Real.sign u * (tStar - |u|) := by
          calc Real.sign u * tStar - u
              = Real.sign u * tStar - (Real.sign u) ^ 2 * u := by rw [hsign_sq, one_mul]
            _ = Real.sign u * (tStar - Real.sign u * u) := by ring
            _ = Real.sign u * (tStar - |u|) := by rw [hsign_u]
        rw [hs, mul_pow, hsign_sq, one_mul]
      have h2 : |Real.sign u * tStar| = tStar := by
        rw [abs_mul, abs_of_pos htStar_pos]
        rcases Real.sign_apply_eq_of_ne_zero u hu_ne with hs | hs <;> simp [hs]
      rw [h1, h2, abs_of_pos htStar_pos]
    have h_rhs_le : (|t| - |u|) ^ 2 / (2 * γ) + lam * |t| ^ q ≤
        (t - u) ^ 2 / (2 * γ) + lam * |t| ^ q := by
      have h1 : (|t| - |u|) ^ 2 ≤ (t - u) ^ 2 := by
        have hmul : t * u ≤ |t| * |u| := by simpa [abs_mul] using le_abs_self (t * u)
        nlinarith [sq_abs t, sq_abs u]
      exact add_le_add_left (div_le_div_of_nonneg_right h1 (by positivity)) _
    rw [h_abs_eq]
    by_cases heq : |t| = tStar
    · have hlt1 : (tStar - |u|) ^ 2 < (t - u) ^ 2 := by
        rcases lt_or_gt_of_ne hu_ne with hneg | hpos
        · rw [Real.sign_of_neg hneg, neg_one_mul] at ht_ne
          rw [abs_of_neg hneg]
          rcases (abs_eq htStar_pos.le).1 heq with rfl | h_eq
          · nlinarith
          · exact absurd h_eq ht_ne
        · rw [Real.sign_of_pos hpos, one_mul] at ht_ne
          rw [abs_of_pos hpos]
          rcases (abs_eq htStar_pos.le).1 heq with h_eq | rfl
          · exact absurd h_eq ht_ne
          · nlinarith
      rw [abs_of_pos htStar_pos, heq]
      linarith [div_lt_div_of_pos_right hlt1 (mul_pos two_pos hγ)]
    · exact (lqScalar_pos_unique_min hγ hlam hq hu htStar_gt htStar_eq |t| (abs_nonneg t)
        heq).trans_le (by simpa [abs_abs] using h_rhs_le)
  have hminOn :
      IsMinOn (highOrderProxObj (lqScalarReg lam q) 2 γ u) Set.univ (Real.sign u * tStar) :=
    isMinOn_univ_iff.2 fun t ↦ by
      rcases eq_or_ne t (Real.sign u * tStar) with rfl | ht
      · exact le_rfl
      · exact (hmin t ht).le
  have hmem : Real.sign u * tStar ∈ highOrderProxOp (lqScalarReg lam q) 2 γ u :=
    mem_highOrderProxOp_of_isMinOn (by rw [lqScalarObj_eq_coe]; exact EReal.coe_ne_bot _)
      (by rw [lqScalarObj_eq_coe]; exact EReal.coe_ne_top _) hminOn
  have hop_eq : highOrderProxOp (lqScalarReg lam q) 2 γ u = {Real.sign u * tStar} := by
    ext t
    rw [Set.mem_singleton_iff]
    refine ⟨fun ht ↦ ?_, fun ht ↦ ht ▸ hmem⟩
    by_contra hne
    exact (hmin t hne).not_ge ((ht.2.2.le).trans (highOrderMoreauEnv_le _ _ _ _ _))
  refine ⟨tStar, ⟨htStar_gt, htStar_eq, hop_eq⟩, fun s ⟨hs_gt, hs_eq, _⟩ ↦ ?_⟩
  exact htStar_uniq s ⟨hs_gt, hs_eq⟩

theorem proxSelection_lqScalarReg_eq_of_abs_gt {γ lam q u : ℝ} (hγ : 0 < γ)
    (hlam : 0 < lam) (hq : q ∈ Set.Ioo 0 1) (hu : lqJumpThreshold γ lam q < |u|) :
    ∃! t : ℝ, lqJumpPoint γ lam q < t ∧ lqScalarPhi γ lam q t = |u| ∧
      proxSelection (lqScalarReg lam q) γ u = Real.sign u * t := by
  obtain ⟨tStar, ⟨htStar_gt, htStar_eq, hop_eq⟩, _⟩ :=
    highOrderProxOp_lqScalarReg_eq_singleton_of_abs_gt hγ hlam hq hu
  refine ⟨tStar, ⟨htStar_gt, htStar_eq, proxSelection_eq_of_eq_singleton hop_eq⟩, ?_⟩
  rintro s ⟨hs_gt, hs_eq, _⟩
  exact (lqScalarPhi_strictMonoOn hγ hlam hq).injOn (mem_Ici.2 hs_gt.le)
    (mem_Ici.2 htStar_gt.le) (hs_eq.trans htStar_eq.symm)

private lemma proxSelection_lqScalarReg_neg_of_abs_gt {γ lam q u : ℝ} (hγ : 0 < γ)
    (hlam : 0 < lam) (hq : q ∈ Set.Ioo 0 1) (hu : lqJumpThreshold γ lam q < |u|) :
    proxSelection (lqScalarReg lam q) γ (-u) = -proxSelection (lqScalarReg lam q) γ u := by
  obtain ⟨t1, ⟨ht1_gt, ht1_eq, hp1⟩, _⟩ :=
    proxSelection_lqScalarReg_eq_of_abs_gt hγ hlam hq hu
  obtain ⟨t2, ⟨ht2_gt, ht2_eq, hp2⟩, _⟩ :=
    proxSelection_lqScalarReg_eq_of_abs_gt (u := -u) hγ hlam hq (by simpa [abs_neg] using hu)
  have ht_eq : t2 = t1 := (lqScalarPhi_strictMonoOn hγ hlam hq).injOn
    (mem_Ici.2 ht2_gt.le) (mem_Ici.2 ht1_gt.le)
    ((ht2_eq.trans (abs_neg u)).trans ht1_eq.symm)
  rw [hp2, hp1, ht_eq, Real.sign_neg]
  ring

theorem contDiffAt_proxSelection_lqScalarReg_of_abs_ne {γ lam q u : ℝ} (hγ : 0 < γ)
    (hlam : 0 < lam) (hq : q ∈ Set.Ioo 0 1) (hu : |u| ≠ lqJumpThreshold γ lam q) :
    ContDiffAt ℝ 2 (proxSelection (lqScalarReg lam q) γ) u := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · have hev : proxSelection (lqScalarReg lam q) γ =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      have hopen : IsOpen {w : ℝ | |w| < lqJumpThreshold γ lam q} :=
        isOpen_lt continuous_abs continuous_const
      filter_upwards [hopen.mem_nhds hlt] with w hw
      exact proxSelection_lqScalarReg_eq_zero_of_abs_lt hγ hlam hq hw
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hpos_case : ∀ {a : ℝ}, lqJumpThreshold γ lam q < a →
        ContDiffAt ℝ 2 (proxSelection (lqScalarReg lam q) γ) a := fun {a} ha ↦ by
      have ha_pos : 0 < a := (lqJumpThreshold_pos hγ hlam hq).trans ha
      obtain ⟨tStar, ⟨htStar_gt, htStar_eq, _⟩, _⟩ :=
        proxSelection_lqScalarReg_eq_of_abs_gt (u := a) hγ hlam hq
          (by rwa [abs_of_pos ha_pos])
      rw [abs_of_pos ha_pos] at htStar_eq
      have htStar_pos : 0 < tStar := (lqJumpPoint_pos hγ hlam hq).trans htStar_gt
      have hcd : ContDiffAt ℝ 2 (lqScalarPhi γ lam q) tStar := lqScalarPhi_contDiffAt htStar_pos
      let derivVal : ℝ := 1 - γ * lam * q * (1 - q) * tStar ^ (q - 2)
      have hd_pos : 0 < derivVal := by
        have hge := lqScalarPhi_deriv_ge hγ hlam hq htStar_gt.le
        linarith [hq.2]
      have hderiv : HasDerivAt (lqScalarPhi γ lam q) derivVal tStar :=
        lqScalarPhi_hasDerivAt htStar_pos
      let f' : ℝ ≃L[ℝ] ℝ :=
        ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 derivVal hd_pos.ne')
      have hfderiv : HasFDerivAt (lqScalarPhi γ lam q) (f' : ℝ →L[ℝ] ℝ) tStar :=
        hderiv.hasFDerivAt_equiv hd_pos.ne'
      have hn2 : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
      let invPhi : ℝ → ℝ := hcd.localInverse hfderiv hn2
      have hinv_cd : ContDiffAt ℝ 2 invPhi (lqScalarPhi γ lam q tStar) :=
        hcd.to_localInverse hfderiv hn2
      have hstrict : HasStrictFDerivAt (lqScalarPhi γ lam q) (f' : ℝ →L[ℝ] ℝ) tStar :=
        hcd.hasStrictFDerivAt hfderiv hn2
      have hright_inv : ∀ᶠ w in 𝓝 a, lqScalarPhi γ lam q (invPhi w) = w := by
        simpa only [invPhi, ContDiffAt.localInverse, htStar_eq] using
          hstrict.eventually_right_inverse
      have hinv_tend : Tendsto invPhi (𝓝 a) (𝓝 tStar) := by
        simpa only [invPhi, ContDiffAt.localInverse, htStar_eq] using
          hstrict.localInverse_tendsto
      have hev_gt_pt : ∀ᶠ w in 𝓝 a, lqJumpPoint γ lam q < invPhi w :=
        hinv_tend.eventually (Ioi_mem_nhds htStar_gt)
      have hev_gt_thr : ∀ᶠ w in 𝓝 a, lqJumpThreshold γ lam q < w :=
        Ioi_mem_nhds ha
      have hev_pos : ∀ᶠ w in 𝓝 a, 0 < w :=
        Ioi_mem_nhds ((lqJumpThreshold_pos hγ hlam hq).trans ha)
      have hev_eq : proxSelection (lqScalarReg lam q) γ =ᶠ[𝓝 a] invPhi := by
        filter_upwards [hright_inv, hev_gt_pt, hev_gt_thr, hev_pos] with
          w hphi hgt_pt hgt_thr hpos
        obtain ⟨t_w, ⟨htw_gt, htw_eq, hpw⟩, _⟩ :=
          proxSelection_lqScalarReg_eq_of_abs_gt (u := w) hγ hlam hq
            (by rwa [abs_of_pos hpos])
        have h_inv_eq : invPhi w = t_w :=
          (lqScalarPhi_strictMonoOn hγ hlam hq).injOn (mem_Ici.2 hgt_pt.le)
            (mem_Ici.2 htw_gt.le) (hphi.trans (by rw [htw_eq, abs_of_pos hpos]))
        rw [hpw, Real.sign_of_pos hpos, one_mul, h_inv_eq]
      rw [htStar_eq] at hinv_cd
      exact hinv_cd.congr_of_eventuallyEq hev_eq
    have hu_ne : u ≠ 0 := by
      intro hu0; rw [hu0, abs_zero] at hgt
      linarith [lqJumpThreshold_pos hγ hlam hq]
    rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
    · have hcd_pos : ContDiffAt ℝ 2 (proxSelection (lqScalarReg lam q) γ) (-u) :=
        hpos_case (by simpa [abs_of_neg hu_neg] using hgt)
      have hcd_comp : ContDiffAt ℝ 2 (fun w : ℝ ↦ -proxSelection (lqScalarReg lam q) γ (-w)) u :=
        (hcd_pos.comp u contDiffAt_id.neg).neg
      have hev_neg : ∀ᶠ w in 𝓝 u, lqJumpThreshold γ lam q < |w| :=
        ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt)
      have hev_eq : proxSelection (lqScalarReg lam q) γ =ᶠ[𝓝 u]
          fun w : ℝ ↦ -proxSelection (lqScalarReg lam q) γ (-w) := by
        filter_upwards [hev_neg] with w hw
        have h1 := proxSelection_lqScalarReg_neg_of_abs_gt hγ hlam hq hw
        linarith
      exact hcd_comp.congr_of_eventuallyEq hev_eq
    · exact hpos_case (by rwa [abs_of_pos hu_pos] at hgt)

theorem lqScalar_half_poly_root {γ lam u t : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (hgt : lqJumpPoint γ lam (1 / 2) < t) (hphi : lqScalarPhi γ lam (1 / 2) t = |u|) :
    let s : ℝ := Real.sqrt t
    2 * s ^ 3 - 2 * |u| * s + γ * lam = 0 := by
  have ht_pos : 0 < t := (lqJumpPoint_pos hγ hlam ⟨by norm_num, by norm_num⟩).trans hgt
  intro s
  have hs_pos : 0 < s := Real.sqrt_pos.2 ht_pos
  have hs_sq : s ^ 2 = t := Real.sq_sqrt ht_pos.le
  have ht_rpow : t ^ ((1 / 2 : ℝ) - 1) = s⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by ring, Real.rpow_neg ht_pos.le,
      ← Real.sqrt_eq_rpow]
  rw [lqScalarPhi_apply, ht_rpow] at hphi
  calc 2 * s ^ 3 - 2 * |u| * s + γ * lam
      = 2 * s * (s ^ 2 + γ * lam * (1 / 2 : ℝ) * s⁻¹ - |u|) := by
        field_simp [hs_pos.ne']; ring
    _ = 2 * s * (t + γ * lam * (1 / 2 : ℝ) * s⁻¹ - |u|) := by rw [hs_sq]
    _ = 2 * s * (|u| - |u|) := by rw [hphi]
    _ = 0 := by ring

theorem lqScalar_two_thirds_poly_root {γ lam u t : ℝ} (hγ : 0 < γ) (hlam : 0 < lam)
    (hgt : lqJumpPoint γ lam (2 / 3) < t) (hphi : lqScalarPhi γ lam (2 / 3) t = |u|) :
    let s : ℝ := t ^ (1 / 3 : ℝ)
    3 * s ^ 4 - 3 * |u| * s + 2 * γ * lam = 0 := by
  have ht_pos : 0 < t := (lqJumpPoint_pos hγ hlam ⟨by norm_num, by norm_num⟩).trans hgt
  intro s
  have hs_pos : 0 < s := Real.rpow_pos_of_pos ht_pos _
  have hs_cube : s ^ 3 = t := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
    norm_num
  have ht_rpow : t ^ ((2 / 3 : ℝ) - 1) = s⁻¹ := by
    dsimp only [s]
    rw [show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by ring, Real.rpow_neg ht_pos.le]
  rw [lqScalarPhi_apply, ht_rpow] at hphi
  calc 3 * s ^ 4 - 3 * |u| * s + 2 * γ * lam
      = 3 * s * (s ^ 3 + γ * lam * (2 / 3 : ℝ) * s⁻¹ - |u|) := by
        field_simp [hs_pos.ne']; ring
    _ = 3 * s * (t + γ * lam * (2 / 3 : ℝ) * s⁻¹ - |u|) := by rw [hs_cube]
    _ = 3 * s * (|u| - |u|) := by rw [hphi]
    _ = 0 := by ring

end ScalarProximal

end Papers.arxiv_2509_05765

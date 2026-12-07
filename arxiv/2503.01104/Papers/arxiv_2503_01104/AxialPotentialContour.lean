module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henry Jiang, "The Axial Electric Potential
   and Length of a Torus Knot", arXiv:2503.01104, https://arxiv.org/abs/2503.01104v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2503_01104.AxialFieldZeros
public import Papers.arxiv_2503_01104.ComplexLengthContour

import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.Analysis.Complex.Sqrt

/-!
# Complex Branch Cuts and Branch Points of the Axial Potential Integral

Formalizes Section 6.1, Figure 10, and Figure 11 of Henry Jiang, *"The Axial Electric Potential
and Length of a Torus Knot"* (`arXiv:2503.01104v1`) under standard Lean axioms, together with
errata witnesses for the algebraic display errors in Section 6.1.

## Main declarations

* `axialDenomBranchFn`, `omegaThreeHalves`, `axialDenomFullBranchFn`, `potentialCut`,
  `potentialBranchIntegrand`: holomorphic denominator branch and Figure 11 branch-cut set.
* `differentiableOn_potentialBranchIntegrand`, `reducedAxialPotential_eq_circleIntegral`,
  `torusKnotPotential_zAxis_eq_circleIntegral`: unit-circle complex integral representation of
  the axial electric potential and holomorphicity away from `potentialCut`.
* `axialDenomRootInner_mem_circle`, `potentialRadicand`, `potentialInnerBranchPoints_spec`,
  `potentialOuterBranchPoints_notMem_closedBall_one`: Figure 10 circle locus and proof that
  `0`, `axialDenomRootInner α`, `branchInnerRoot k`, `star (branchInnerRoot k)`, and `∞` are
  square-root branch points.
* `potential_sqrt_i_inside_erratum`, `potential_radicand_missing_sq_erratum`,
  `potential_integrand_missing_two_erratum`: Section 6.1 algebraic errata witnesses.

## Source correspondence

Corresponds to `Axial_Electric_Potential_And_Length.tex`
(Section 6.1, Figure 10, and Figure 11).

## Formalization Notes

* Section 6.1 places `iω` inside the square root (`potential_sqrt_i_inside_erratum`), drops `ω^2`
  on `4q^2` (`potential_radicand_missing_sq_erratum`), and drops a factor `2` in `i ω^(3/2)`
  (`potential_integrand_missing_two_erratum`).
-/

public section
noncomputable section
namespace Papers.arxiv_2503_01104

open Filter MeasureTheory Real Set Function Topology

/-! ### Section 6.1: Square-Root Branch for the Axial Denominator -/

private lemma axialDenomRootOuter_ne_zero (α : ℝ) : axialDenomRootOuter α ≠ 0 := fun h ↦ by
  have := norm_axialDenomRootOuter_ge_two α; rw [h, norm_zero] at this; linarith
private lemma two_sub_alpha_I_ne_zero (α : ℝ) : (2 - (α : ℂ) * Complex.I) ≠ 0 := fun h ↦ by
  simpa using congrArg Complex.re h
private lemma two_add_alpha_I_ne_zero (α : ℝ) : (2 + (α : ℂ) * Complex.I) ≠ 0 := fun h ↦ by
  simpa using congrArg Complex.re h
private lemma alpha_sq_add_four_factor (α : ℝ) :
    ((α : ℂ) ^ 2 + 4) = (2 - (α : ℂ) * Complex.I) * (2 + (α : ℂ) * Complex.I) := by
  rw [show (2 - (α : ℂ) * Complex.I) * (2 + (α : ℂ) * Complex.I) =
    4 - (α : ℂ) ^ 2 * Complex.I ^ 2 by ring, Complex.I_sq]; ring

/-- Real part of `axialDenomRootInner α`. -/
@[simp] theorem axialDenomRootInner_re (α : ℝ) :
    (axialDenomRootInner α).re = -2 / (α ^ 2 + 4) := by
  rw [axialDenomRootInner_def, Complex.neg_re,
    show (α : ℂ) ^ 2 + 4 = ((α ^ 2 + 4 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_re]
  simp; ring

/-- Imaginary part of `axialDenomRootInner α`. -/
@[simp] theorem axialDenomRootInner_im (α : ℝ) :
    (axialDenomRootInner α).im = -α / (α ^ 2 + 4) := by
  rw [axialDenomRootInner_def, Complex.neg_im,
    show (α : ℂ) ^ 2 + 4 = ((α ^ 2 + 4 : ℝ) : ℂ) by push_cast; ring, Complex.div_ofReal_im]
  simp; ring

/-- The inner denominator branch point `axialDenomRootInner α` is always nonzero. -/
theorem axialDenomRootInner_ne_zero (α : ℝ) : axialDenomRootInner α ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h; rw [axialDenomRootInner_re, Complex.zero_re] at hre
  linarith [div_neg_of_neg_of_pos (by norm_num : (-2 : ℝ) < 0) (by positivity : 0 < α ^ 2 + 4)]

/-- Explicit branch of `√(axialDenomPoly α w / w)` holomorphic off `[0, axialDenomRootInner α]`
inside `‖w‖ < ‖axialDenomRootOuter α‖`. -/
def axialDenomBranchFn (α : ℝ) (w : ℂ) : ℂ :=
  (Real.sqrt (α ^ 2 + 4) : ℂ) * Complex.sqrt (1 - w / axialDenomRootOuter α) *
    Complex.sqrt (1 - axialDenomRootInner α / w)
theorem axialDenomBranchFn_def (α : ℝ) (w : ℂ) : axialDenomBranchFn α w =
    (Real.sqrt (α ^ 2 + 4) : ℂ) * Complex.sqrt (1 - w / axialDenomRootOuter α) *
      Complex.sqrt (1 - axialDenomRootInner α / w) := (rfl)

/-- Squaring `axialDenomBranchFn α w` recovers `axialDenomPoly α w / w` away from `0`. -/
theorem axialDenomBranchFn_sq (α : ℝ) {w : ℂ} (hw : w ≠ 0) :
    axialDenomBranchFn α w ^ 2 = axialDenomPoly α w / w := by
  have hden : ((α : ℂ) ^ 2 + 4) ≠ 0 := by exact_mod_cast (by positivity : (α ^ 2 + 4 : ℝ) ≠ 0)
  rw [axialDenomBranchFn_def, mul_pow, mul_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity), Complex.sq_sqrt, Complex.sq_sqrt, axialDenomPoly_factor,
    axialDenomRootOuter_def, axialDenomRootInner_def]
  push_cast; rw [alpha_sq_add_four_factor α]
  field_simp [hw, hden, two_add_alpha_I_ne_zero α]; ring
private lemma mul_re_pos_of_sq_re_pos {z₁ z₂ : ℂ} (hz₁ : 0 < z₁.re) (hz₂ : 0 < z₂.re) :
    0 < (Complex.sqrt z₁ * Complex.sqrt z₂).re := by
  have him (z : ℂ) (hz : 0 < z.re) : |(Complex.sqrt z).im| < (Complex.sqrt z).re := by
    have hs := (Complex.sqrt_re_pos_iff z).mpr (Complex.mem_slitPlane_iff.mpr (.inl hz))
    have hre := congrArg Complex.re (Complex.sq_sqrt z)
    simp only [pow_two, Complex.mul_re] at hre
    exact abs_lt.mpr (abs_lt_of_sq_lt_sq' (by linarith) hs.le)
  have hm := mul_lt_mul'' (him z₁ hz₁) (him z₂ hz₂) (abs_nonneg _) (abs_nonneg _)
  rw [← abs_mul] at hm; rw [Complex.mul_re]
  linarith [le_abs_self ((Complex.sqrt z₁).im * (Complex.sqrt z₂).im)]
private lemma one_sub_re_pos_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 0 < (1 - z).re := by
  simpa using sub_pos.mpr ((le_abs_self z.re |>.trans (Complex.abs_re_le_norm z)).trans_lt hz)

/-- On the unit circle `ω = exp (u * I)`, `axialDenomBranchFn α ω` equals the positive real
square root `√(α² + 2α sin u + 5 + 4 cos u)`. -/
theorem axialDenomBranchFn_exp_mul_I (α u : ℝ) :
    axialDenomBranchFn α (Complex.exp ((u : ℂ) * Complex.I)) =
      (Real.sqrt (α ^ 2 + 2 * α * Real.sin u + 5 + 4 * Real.cos u) : ℂ) := by
  set w : ℂ := Complex.exp ((u : ℂ) * Complex.I)
  have hwn : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I u
  have h1 : 0 < (1 - w / axialDenomRootOuter α).re := one_sub_re_pos_of_norm_lt_one <| by
    rw [norm_div, hwn, one_div]; exact inv_lt_one_of_one_lt₀ (one_lt_norm_axialDenomRootOuter α)
  have h2 : 0 < (1 - axialDenomRootInner α / w).re := one_sub_re_pos_of_norm_lt_one <| by
    rw [norm_div, hwn, div_one]; exact norm_axialDenomRootInner_lt_one α
  have hre_pos : 0 < (axialDenomBranchFn α w).re := by
    rw [axialDenomBranchFn_def, mul_assoc]; simpa [Complex.mul_re] using
      mul_pos (Real.sqrt_pos.mpr (by positivity)) (mul_re_pos_of_sq_re_pos h1 h2)
  have hsq : axialDenomBranchFn α w ^ 2 =
      ((Real.sqrt (α ^ 2 + 2 * α * Real.sin u + 5 + 4 * Real.cos u) : ℝ) : ℂ) ^ 2 := by
    have hcirc := (axialFieldZ_unitCircle_integrand_eq 0 0 α u).2.1
    rw [mul_comm Complex.I (u : ℂ)] at hcirc
    rw [axialDenomBranchFn_sq α (Complex.exp_ne_zero _), ← hcirc, ← Complex.ofReal_pow,
      Real.sq_sqrt (axialDistSq_pos α u).le]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_right fun h ↦ by
    have := congrArg Complex.re h; simp only [Complex.neg_re, Complex.ofReal_re] at this
    linarith [Real.sqrt_pos.mpr (axialDistSq_pos α u)]

/-- Branch of `w^(3/2) = w * √w` using `sqrtUpper`. -/
def omegaThreeHalves (w : ℂ) : ℂ := w * sqrtUpper w
theorem omegaThreeHalves_def (w : ℂ) : omegaThreeHalves w = w * sqrtUpper w := (rfl)
theorem omegaThreeHalves_sq (w : ℂ) : omegaThreeHalves w ^ 2 = w ^ 3 := by
  rw [omegaThreeHalves_def, mul_pow, sqrtUpper_sq]; ring
/-- Branch of `√(axialDenomPoly α w)` induced by `sqrtUpper w * axialDenomBranchFn α w`. -/
def axialDenomFullBranchFn (α : ℝ) (w : ℂ) : ℂ := sqrtUpper w * axialDenomBranchFn α w
theorem axialDenomFullBranchFn_def (α : ℝ) (w : ℂ) :
    axialDenomFullBranchFn α w = sqrtUpper w * axialDenomBranchFn α w := (rfl)
theorem axialDenomFullBranchFn_sq (α : ℝ) {w : ℂ} (hw : w ≠ 0) :
    axialDenomFullBranchFn α w ^ 2 = axialDenomPoly α w := by
  rw [axialDenomFullBranchFn_def, mul_pow, sqrtUpper_sq, axialDenomBranchFn_sq α hw,
    mul_div_cancel₀ _ hw]
theorem omegaThreeHalves_mul_axialDenomFullBranchFn (α : ℝ) (w : ℂ) :
    omegaThreeHalves w * axialDenomFullBranchFn α w = w ^ 2 * axialDenomBranchFn α w := by
  rw [omegaThreeHalves_def, axialDenomFullBranchFn_def]
  linear_combination (w * axialDenomBranchFn α w) * sqrtUpper_sq w

/-! ### Branch Cut and Holomorphicity of the Potential Integrand -/

/-- Branch cut for the complexified axial potential integrand (Figure 11). -/
def potentialCut (k α : ℝ) : Set ℂ :=
  lengthCut k ∪ segment ℝ (0 : ℂ) (axialDenomRootInner α)
theorem potentialCut_def (k α : ℝ) : potentialCut k α =
    lengthCut k ∪ segment ℝ (0 : ℂ) (axialDenomRootInner α) := (rfl)
@[simp] theorem mem_potentialCut_iff {k α : ℝ} {w : ℂ} : w ∈ potentialCut k α ↔
    w ∈ lengthCut k ∨ w ∈ segment ℝ (0 : ℂ) (axialDenomRootInner α) := by
  simp only [potentialCut_def, Set.mem_union]
theorem isClosed_nonnegRealRay : IsClosed nonnegRealRay := by
  rw [show nonnegRealRay = {z : ℂ | 0 ≤ z.re} ∩ {z : ℂ | z.im = 0} by ext z; simp]
  exact (isClosed_Ici.preimage Complex.continuous_re).inter
    (isClosed_singleton.preimage Complex.continuous_im)
theorem isClosed_potentialCut (k α : ℝ) : IsClosed (potentialCut k α) :=
  (isClosed_lengthCut k).union (by
    rw [segment_eq_image]; exact (isCompact_Icc.image (by fun_prop)).isClosed)
theorem potentialCut_subset_ball_one {k : ℝ} (hk : 0 < k) (α : ℝ) :
    potentialCut k α ⊆ Metric.ball (0 : ℂ) 1 := by
  refine Set.union_subset (lengthCut_subset_ball_one hk) ?_
  exact (convex_ball (0 : ℂ) 1).segment_subset (Metric.mem_ball_self zero_lt_one)
    (by simpa [Metric.mem_ball] using norm_axialDenomRootInner_lt_one α)

/-- Away from `0` and `segment ℝ 0 (axialDenomRootInner α)`, `1 - axialDenomRootInner α / w`
lies in `Complex.slitPlane`. -/
theorem one_sub_axialDenomRootInner_div_mem_slitPlane (α : ℝ) {w : ℂ} (hw0 : w ≠ 0)
    (hwseg : w ∉ segment ℝ (0 : ℂ) (axialDenomRootInner α)) :
    1 - axialDenomRootInner α / w ∈ Complex.slitPlane := by
  by_contra hslit; rw [Complex.mem_slitPlane_iff] at hslit; push Not at hslit
  set t : ℝ := -(1 - axialDenomRootInner α / w).re
  have hz_eq : 1 - axialDenomRootInner α / w = ((-t : ℝ) : ℂ) := Complex.ext (by simp [t]) hslit.2
  have hdiv : axialDenomRootInner α / w = 1 + (t : ℂ) := by
    push_cast at hz_eq; linear_combination -hz_eq
  have h1t : (0 : ℝ) < 1 + t := by linarith [neg_nonneg.mpr hslit.1]
  refine hwseg ⟨t / (1 + t), 1 / (1 + t), div_nonneg (neg_nonneg.mpr hslit.1) h1t.le,
    div_nonneg zero_le_one h1t.le, by field_simp [h1t.ne']; ring, ?_⟩
  rw [smul_zero, zero_add, Complex.real_smul]; push_cast
  rw [one_div, inv_mul_eq_div, div_eq_iff (show (1 : ℂ) + t ≠ 0 by exact_mod_cast h1t.ne'),
    mul_comm, ← hdiv, div_mul_cancel₀ _ hw0]
private lemma one_sub_div_slitPlane {w z : ℂ} (hw : ‖w‖ < ‖z‖) :
    1 - w / z ∈ Complex.slitPlane := by
  simpa [sub_eq_add_neg] using Complex.mem_slitPlane_of_norm_lt_one <| by
    rw [norm_neg, norm_div]; exact (div_lt_one ((norm_nonneg w).trans_lt hw)).mpr hw
theorem axialDenomBranchFn_ne_zero (α : ℝ) {w : ℂ} (hw : ‖w‖ < ‖axialDenomRootOuter α‖)
    (hwseg : w ∉ segment ℝ (0 : ℂ) (axialDenomRootInner α)) : axialDenomBranchFn α w ≠ 0 := by
  have hw0 : w ≠ 0 := fun h0 ↦ hwseg (h0 ▸ left_mem_segment ℝ (0 : ℂ) (axialDenomRootInner α))
  have hsq {z : ℂ} (hz : z ∈ Complex.slitPlane) : Complex.sqrt z ≠ 0 := fun h ↦
    lt_irrefl 0 <| by simpa [h] using (Complex.sqrt_re_pos_iff z).mpr hz
  rw [axialDenomBranchFn_def]
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
    (by positivity)).ne') (hsq (one_sub_div_slitPlane hw)))
    (hsq (one_sub_axialDenomRootInner_div_mem_slitPlane α hw0 hwseg))
theorem differentiableOn_axialDenomBranchFn (α : ℝ) : DifferentiableOn ℂ (axialDenomBranchFn α)
    (Metric.ball 0 ‖axialDenomRootOuter α‖ \ segment ℝ (0 : ℂ) (axialDenomRootInner α)) := by
  let S := Metric.ball (0 : ℂ) ‖axialDenomRootOuter α‖ \
    segment ℝ (0 : ℂ) (axialDenomRootInner α)
  have hw0 : ∀ w ∈ S, w ≠ 0 :=
    fun _ hw h0 ↦ hw.2 (h0 ▸ left_mem_segment ℝ (0 : ℂ) (axialDenomRootInner α))
  have hd1 := Complex.differentiableOn_sqrt.comp ((differentiableOn_const 1).fun_sub
    (differentiableOn_id.div_const _)) fun w (hw : w ∈ S) ↦
      one_sub_div_slitPlane (by simpa [Metric.mem_ball] using hw.1)
  have hd2 := Complex.differentiableOn_sqrt.comp ((differentiableOn_const 1).fun_sub
    ((differentiableOn_const (axialDenomRootInner α)).fun_div differentiableOn_id hw0))
    fun w (hw : w ∈ S) ↦ one_sub_axialDenomRootInner_div_mem_slitPlane α (hw0 w hw) hw.2
  exact (((differentiableOn_const (Real.sqrt (α ^ 2 + 4) : ℂ)).fun_mul hd1).fun_mul hd2).congr
    fun _ _ ↦ rfl

/-- Complexified integrand `lengthBranchFn k w / (2 * i * w^2 * axialDenomBranchFn α w)`. -/
def potentialBranchIntegrand (k α : ℝ) (w : ℂ) : ℂ :=
  lengthBranchFn k w / (2 * Complex.I * w ^ 2 * axialDenomBranchFn α w)
theorem potentialBranchIntegrand_def (k α : ℝ) (w : ℂ) : potentialBranchIntegrand k α w =
    lengthBranchFn k w / (2 * Complex.I * w ^ 2 * axialDenomBranchFn α w) := (rfl)
theorem ne_zero_of_notMem_potentialCut {k α : ℝ} {w : ℂ} (hw : w ∉ potentialCut k α) :
    w ≠ 0 := fun h0 ↦
  hw (h0 ▸ mem_potentialCut_iff.mpr (.inr (left_mem_segment ℝ (0 : ℂ) (axialDenomRootInner α))))
theorem axialDenomBranchFn_ne_zero_of_notMem_potentialCut {k α : ℝ} {w : ℂ}
    (hw_ball : w ∈ Metric.ball (0 : ℂ) (min ‖branchOuterRoot k‖ ‖axialDenomRootOuter α‖))
    (hw_cut : w ∉ potentialCut k α) : axialDenomBranchFn α w ≠ 0 := by
  rw [Metric.mem_ball, dist_zero_right, lt_min_iff] at hw_ball
  exact axialDenomBranchFn_ne_zero α hw_ball.2 fun hseg ↦
    hw_cut (mem_potentialCut_iff.mpr (.inr hseg))

/-- Holomorphicity of `potentialBranchIntegrand k α` on
`Metric.ball 0 (min ‖branchOuterRoot k‖ ‖axialDenomRootOuter α‖) \ potentialCut k α`. -/
theorem differentiableOn_potentialBranchIntegrand {k : ℝ} (hk : 0 < k) (α : ℝ) :
    DifferentiableOn ℂ (potentialBranchIntegrand k α)
      (Metric.ball 0 (min ‖branchOuterRoot k‖ ‖axialDenomRootOuter α‖) \ potentialCut k α) := by
  let S := Metric.ball (0 : ℂ) (min ‖branchOuterRoot k‖ ‖axialDenomRootOuter α‖) \
    potentialCut k α
  have hd_b : DifferentiableOn ℂ (axialDenomBranchFn α) S :=
    (differentiableOn_axialDenomBranchFn α).mono fun w (hw : w ∈ S) ↦
      ⟨Metric.ball_subset_ball (min_le_right _ _) hw.1,
        fun hc ↦ hw.2 (mem_potentialCut_iff.mpr (.inr hc))⟩
  refine (((differentiableOn_lengthBranchFn hk).mono fun w (hw : w ∈ S) ↦
      ⟨Metric.ball_subset_ball (min_le_left _ _) hw.1,
        fun hc ↦ hw.2 (mem_potentialCut_iff.mpr (.inl hc))⟩).fun_div
    ((((differentiableOn_const (2 * Complex.I)).fun_mul (differentiableOn_id.fun_pow 2)).fun_mul
      hd_b).congr fun _ _ ↦ rfl) fun w (hw : w ∈ S) ↦ mul_ne_zero
    (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
      (pow_ne_zero 2 (ne_zero_of_notMem_potentialCut hw.2)))
    (axialDenomBranchFn_ne_zero_of_notMem_potentialCut hw.1 hw.2)).congr fun _ _ ↦ rfl
theorem potentialBranchIntegrand_eq_threeHalves (k α : ℝ) (w : ℂ) :
    potentialBranchIntegrand k α w = lengthBranchFn k w /
      (2 * Complex.I * omegaThreeHalves w * axialDenomFullBranchFn α w) := by
  rw [potentialBranchIntegrand_def, mul_assoc (2 * Complex.I) (omegaThreeHalves w),
    omegaThreeHalves_mul_axialDenomFullBranchFn, ← mul_assoc]

/-- Exact unit-circle contour integral formula for `reducedAxialPotential p q α` (`0 < p`,
`q ≠ 0` real). -/
theorem reducedAxialPotential_eq_circleIntegral_real_abs {p q : ℝ} (hp : 0 < p) (hq : q ≠ 0)
    (α : ℝ) : ((reducedAxialPotential p q α : ℝ) : ℂ) =
      (p : ℂ) * ∮ w in C(0, 1), potentialBranchIntegrand (|q| / p) α w := by
  set k : ℝ := |q| / p; have hk : 0 < k := div_pos (abs_pos.mpr hq) hp
  have hpot : reducedAxialPotential p q α = p * ∫ u in (0 : ℝ)..2 * Real.pi,
      Real.sqrt (k ^ 2 + (2 + Real.cos u) ^ 2) /
        Real.sqrt (α ^ 2 + 2 * α * Real.sin u + 5 + 4 * Real.cos u) := by
    rw [reducedAxialPotential_def, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hnum : q ^ 2 + p ^ 2 * (2 + Real.cos u) ^ 2 =
        p ^ 2 * (k ^ 2 + (2 + Real.cos u) ^ 2) := by
      dsimp [k]; rw [div_pow, sq_abs]; field_simp [hp.ne']
    rw [Real.sqrt_div (by positivity), hnum, Real.sqrt_mul (sq_nonneg p),
      Real.sqrt_sq hp.le]; ring
  have hcirc : (∮ w in C(0, 1), potentialBranchIntegrand k α w) =
      ((∫ u in (0 : ℝ)..2 * Real.pi, Real.sqrt (k ^ 2 + (2 + Real.cos u) ^ 2) /
        Real.sqrt (α ^ 2 + 2 * α * Real.sin u + 5 + 4 * Real.cos u) : ℝ) : ℂ) := by
    rw [circleIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have hsq : 0 < Real.sqrt (α ^ 2 + 2 * α * Real.sin u + 5 + 4 * Real.cos u) :=
      Real.sqrt_pos.mpr (axialDistSq_pos α u)
    rw [deriv_circleMap, show circleMap 0 1 u = Complex.exp ((u : ℂ) * Complex.I) by
      simp [circleMap_zero], smul_eq_mul, potentialBranchIntegrand_def,
      lengthBranchFn_exp_mul_I hk u, axialDenomBranchFn_exp_mul_I]
    field_simp [Complex.I_ne_zero, Complex.exp_ne_zero ((u : ℂ) * Complex.I), hsq.ne']
    push_cast; ring
  rw [hpot, hcirc]; push_cast; ring

theorem reducedAxialPotential_eq_circleIntegral_abs {p : ℝ} (hp : 0 < p) {q : ℤ} (hq : q ≠ 0)
    (α : ℝ) : ((reducedAxialPotential p q α : ℝ) : ℂ) =
      (p : ℂ) * ∮ w in C(0, 1), potentialBranchIntegrand (|(q : ℝ)| / p) α w :=
  reducedAxialPotential_eq_circleIntegral_real_abs hp (Int.cast_ne_zero.mpr hq) α
theorem reducedAxialPotential_eq_circleIntegral {p : ℝ} (hp : 0 < p) {q : ℤ} (hq : 0 < q)
    (α : ℝ) : ((reducedAxialPotential p q α : ℝ) : ℂ) =
      (p : ℂ) * ∮ w in C(0, 1), potentialBranchIntegrand ((q : ℝ) / p) α w := by
  simpa [abs_of_pos (Int.cast_pos.mpr hq)] using
    reducedAxialPotential_eq_circleIntegral_abs hp hq.ne' α
theorem torusKnotPotential_zAxis_eq_circleIntegral {p : ℝ} (hp : 0 < p) {q : ℤ} (hq : 0 < q)
    (α : ℝ) : ((torusKnotPotential p q (zAxis α) : ℝ) : ℂ) =
      (p : ℂ) * ∮ w in C(0, 1), potentialBranchIntegrand ((q : ℝ) / p) α w := by
  rw [torusKnotPotential_zAxis_eq_reduced p hq.ne' α]
  exact reducedAxialPotential_eq_circleIntegral hp hq α

/-! ### Branch Points, Circle Equation, and Distinctness (Figure 10) -/

/-- `axialDenomRootInner α` lies on `(1/4 + x)^2 + y^2 = 1/16` (Figure 10). -/
theorem axialDenomRootInner_mem_circle (α : ℝ) :
    (1 / 4 + (axialDenomRootInner α).re) ^ 2 + (axialDenomRootInner α).im ^ 2 = 1 / 16 := by
  have hne : α ^ 2 + 4 ≠ 0 := by positivity
  rw [axialDenomRootInner_re, axialDenomRootInner_im]; field_simp [hne]; ring

/-- Characterization of the roots of `lengthQuartic k` via `ω + ω⁻¹ = ±2ik - 4`. -/
theorem lengthQuartic_eq_zero_iff_add_inv (k : ℝ) (ω : ℂ) :
    lengthQuartic k ω = 0 ↔
      ω ≠ 0 ∧ (ω + ω⁻¹ = 2 * Complex.I * k - 4 ∨ ω + ω⁻¹ = -2 * Complex.I * k - 4) := by
  constructor
  · intro h; have h0 : ω ≠ 0 := fun hω ↦ by simp [hω, lengthQuartic_def] at h
    refine ⟨h0, ?_⟩; rw [lengthQuartic_eq_mul_quadratics] at h
    rcases mul_eq_zero.mp h with h1 | h2
    · right; field_simp [h0]; linear_combination h1
    · left; field_simp [h0]; linear_combination h2
  · rintro ⟨h0, h | h⟩ <;> rw [lengthQuartic_eq_mul_quadratics] <;> [
      rw [show ω ^ 2 + (4 - 2 * Complex.I * k) * ω + 1 =
        (ω + ω⁻¹ - (2 * Complex.I * k - 4)) * ω by field_simp [h0]; ring, h, sub_self];
      rw [show ω ^ 2 + (4 + 2 * Complex.I * k) * ω + 1 =
        (ω + ω⁻¹ - (-2 * Complex.I * k - 4)) * ω by field_simp [h0]; ring, h, sub_self]] <;> simp
private lemma inv_axialDenomRootOuter (α : ℝ) :
    (axialDenomRootOuter α)⁻¹ = star (axialDenomRootInner α) := by
  have hden : ((α : ℂ) ^ 2 + 4) ≠ 0 := by exact_mod_cast (by positivity : (α ^ 2 + 4 : ℝ) ≠ 0)
  symm; refine eq_inv_of_mul_eq_one_left ?_
  rw [axialDenomRootOuter_def, axialDenomRootInner_def, Complex.star_def]
  simp only [map_neg, map_div₀, map_add, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_I,
    map_ofNat]
  rw [neg_mul_neg, div_mul_eq_mul_div, div_eq_one_iff_eq hden, alpha_sq_add_four_factor α]; ring
private lemma inv_axialDenomRootInner (α : ℝ) :
    (axialDenomRootInner α)⁻¹ = star (axialDenomRootOuter α) := by
  simpa [star_inv₀] using (congrArg (fun z : ℂ ↦ (star z)⁻¹) (inv_axialDenomRootOuter α)).symm
private lemma axialDenomRootInner_add_inv_re (α : ℝ) :
    (axialDenomRootInner α + (axialDenomRootInner α)⁻¹).re = -2 - 2 / (α ^ 2 + 4) := by
  rw [Complex.add_re, axialDenomRootInner_re, inv_axialDenomRootInner, Complex.star_def,
    Complex.conj_re, axialDenomRootOuter_def]; simp; ring
private lemma false_of_add_inv_eq_pm (k α : ℝ) {w : ℂ} (hre : w.re = -2 - 2 / (α ^ 2 + 4))
    (hw : w = 2 * Complex.I * k - 4 ∨ w = -2 * Complex.I * k - 4) : False := by
  have hle : (2 : ℝ) / (α ^ 2 + 4) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [sq_nonneg α]
  rcases hw with h | h <;> have hc := congrArg Complex.re h <;> simp at hc <;> linarith

/-- The inner denominator root `axialDenomRootInner α` is never a root of `lengthQuartic k`. -/
theorem lengthQuartic_axialDenomRootInner_ne_zero (k α : ℝ) :
    lengthQuartic k (axialDenomRootInner α) ≠ 0 := fun h0 ↦
  false_of_add_inv_eq_pm k α (axialDenomRootInner_add_inv_re α)
    ((lengthQuartic_eq_zero_iff_add_inv k (axialDenomRootInner α)).mp h0).2
/-- The outer denominator root `axialDenomRootOuter α` is never a root of `lengthQuartic k`. -/
theorem lengthQuartic_axialDenomRootOuter_ne_zero (k α : ℝ) :
    lengthQuartic k (axialDenomRootOuter α) ≠ 0 := fun h0 ↦
  false_of_add_inv_eq_pm k α (by
    rw [show axialDenomRootOuter α + (axialDenomRootOuter α)⁻¹ =
      star (axialDenomRootInner α + (axialDenomRootInner α)⁻¹) by
        rw [star_add, inv_axialDenomRootInner, ← inv_axialDenomRootOuter, star_star, add_comm],
      Complex.star_def, Complex.conj_re, axialDenomRootInner_add_inv_re])
    ((lengthQuartic_eq_zero_iff_add_inv k (axialDenomRootOuter α)).mp h0).2
theorem axialDenomRootInner_ne_branchInnerRoot {k : ℝ} (hk : 0 < k) (α : ℝ) :
    axialDenomRootInner α ≠ branchInnerRoot k := fun h ↦
  lengthQuartic_axialDenomRootInner_ne_zero k α (h ▸ (branchInnerRoot_isRoot hk).1)
theorem axialDenomRootInner_ne_star_branchInnerRoot {k : ℝ} (hk : 0 < k) (α : ℝ) :
    axialDenomRootInner α ≠ star (branchInnerRoot k) := fun h ↦
  lengthQuartic_axialDenomRootInner_ne_zero k α (h ▸ (branchInnerRoot_isRoot hk).2)
theorem branchInnerRoot_ne_star_branchInnerRoot {k : ℝ} (hk : 0 < k) :
    branchInnerRoot k ≠ star (branchInnerRoot k) := fun h ↦ by
  have him := congrArg Complex.im h
  simp only [Complex.star_def, Complex.conj_im, branchInnerRoot_im] at him
  linarith [branchN_pos hk]

/-- The radicand `lengthQuartic k w / (w^3 * axialDenomPoly α w)`. -/
def potentialRadicand (k α : ℝ) (w : ℂ) : ℂ := lengthQuartic k w / (w ^ 3 * axialDenomPoly α w)
theorem potentialRadicand_def (k α : ℝ) (w : ℂ) :
    potentialRadicand k α w = lengthQuartic k w / (w ^ 3 * axialDenomPoly α w) := (rfl)
theorem potentialBranchIntegrand_sq {k : ℝ} (hk : 0 < k) (α : ℝ) {w : ℂ} (hw0 : w ≠ 0)
    (hw1 : w ≠ branchInnerRoot k) (hwP : axialDenomPoly α w ≠ 0) :
    potentialBranchIntegrand k α w ^ 2 = potentialRadicand k α w / (2 * Complex.I) ^ 2 := by
  rw [potentialBranchIntegrand_def, div_pow, mul_pow, mul_pow, lengthBranchFn_sq hk hw1,
    axialDenomBranchFn_sq α hw0, potentialRadicand_def]; field_simp [hw0, hwP, Complex.I_ne_zero]
private lemma branchInnerRoot_ne_zero (k : ℝ) : branchInnerRoot k ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h; rw [branchInnerRoot_re, Complex.zero_re] at hre
  linarith [branchM_neg k]
private lemma continuous_lengthQuartic (k : ℂ) : Continuous (lengthQuartic k) := by
  rw [show lengthQuartic k = fun w : ℂ ↦ 4 * k ^ 2 * w ^ 2 + (w ^ 2 + 4 * w + 1) ^ 2 from
    funext (lengthQuartic_def k)]; fun_prop
private lemma continuous_axialDenomPoly (α : ℝ) : Continuous (axialDenomPoly α) := by
  rw [show axialDenomPoly α = fun ω : ℂ ↦
    ω ^ 2 * (2 - α * Complex.I) + ω * (5 + α ^ 2) + (2 + α * Complex.I) from
      funext (axialDenomPoly_def α)]; fun_prop
private lemma axialDenomPoly_ne_zero {α : ℝ} {w : ℂ} (hw : ‖w‖ < ‖axialDenomRootOuter α‖)
    (hwin : w ≠ axialDenomRootInner α) : axialDenomPoly α w ≠ 0 := by
  rw [axialDenomPoly_factor]; exact mul_ne_zero (mul_ne_zero (two_sub_alpha_I_ne_zero α)
    (sub_ne_zero.mpr fun h ↦ hw.ne (congrArg norm h))) (sub_ne_zero.mpr hwin)
private lemma hasSqrtBranchPointAt_of_odd_zpow_mul {F g : ℂ → ℂ} {z₀ : ℂ} (m : ℤ) (hm : Odd m)
    {δ : ℝ} (hδ : 0 < δ) (hg_cont : ContinuousOn g (Metric.ball z₀ δ)) (hg0 : g z₀ ≠ 0)
    (hF : ∀ z ∈ Metric.ball z₀ δ \ {z₀}, F z = (z - z₀) ^ m * g z) :
    HasSqrtBranchPointAt F z₀ := by
  rw [hasSqrtBranchPointAt_iff]; obtain ⟨j, rfl⟩ := hm
  obtain ⟨δ₀, hδ₀, hno₀⟩ := (hasSqrtBranchPointAt_iff _ _).mp sqrt_branchPoint_zero
  obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousAt_iff.mp
    ((hg_cont.continuousWithinAt (Metric.mem_ball_self hδ)).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))) (‖g z₀‖) (norm_pos_iff.mpr hg0)
  refine ⟨min δ (min δ₁ δ₀), lt_min hδ (lt_min hδ₁ hδ₀), fun r hr ⟨s, hsc, hs_cl, hs_sq⟩ ↦ ?_⟩
  let z : ℝ → ℂ := fun t ↦ circleMap z₀ r t
  have hz_norm t : ‖z t - z₀‖ = r := by simp [z, circleMap_sub_center, abs_of_pos hr.1]
  have hz_ball t : z t ∈ Metric.ball z₀ δ := by
    simpa [Metric.mem_ball, dist_eq_norm, hz_norm] using hr.2.trans_le (min_le_left _ _)
  have hz_slit t : g (z t) / g z₀ ∈ Complex.slitPlane := by
    rw [show g (z t) / g z₀ = 1 + (g (z t) - g z₀) / g z₀ by field_simp [hg0]; ring]
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_div, ← dist_eq_norm]; refine (div_lt_one (norm_pos_iff.mpr hg0)).mpr <| hclose ?_
    simpa [dist_eq_norm, hz_norm] using hr.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  let h : ℝ → ℂ := fun t ↦ Complex.sqrt (g (z t) / g z₀) * sqrtUpper (g z₀)
  have hh_sq t : h t ^ 2 = g (z t) := by
    dsimp [h]; rw [mul_pow, Complex.sq_sqrt, sqrtUpper_sq, div_mul_cancel₀ _ hg0]
  have hgz_ne t : g (z t) ≠ 0 := fun h0 ↦ by have := hz_slit t; simp [h0] at this
  have hc0_ne t : circleMap 0 r t ≠ 0 := fun h0 ↦ hr.1.ne' <| by
    simpa [norm_circleMap_zero, abs_of_pos hr.1] using congrArg norm h0
  let d : ℝ → ℂ := fun t ↦ h t * circleMap 0 r t ^ j
  refine hno₀ r ⟨hr.1, hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    ⟨fun t ↦ s t / d t, hsc.div (((Complex.continuousOn_sqrt.comp ((hg_cont.comp
      (by fun_prop : Continuous z).continuousOn fun t _ ↦ hz_ball t).div_const (g z₀))
      fun t _ ↦ hz_slit t).mul continuousOn_const).mul ((Continuous.zpow₀ (by fun_prop) _
      fun t ↦ Or.inl (hc0_ne t)).continuousOn)) fun t _ ↦ mul_ne_zero (fun ht ↦ hgz_ne t (by
      rw [← hh_sq t, ht, zero_pow two_ne_zero])) (zpow_ne_zero j (hc0_ne t)), ?_, fun t ht ↦ ?_⟩
  · dsimp [d, h]; rw [hs_cl,
      show z (2 * Real.pi) = z 0 by simpa [z] using periodic_circleMap z₀ r 0,
      show circleMap 0 r (2 * Real.pi) = circleMap 0 r 0 by simpa using periodic_circleMap 0 r 0]
  · have hd_sq : d t ^ 2 = g (z t) * circleMap 0 r t ^ (2 * j) := by
      dsimp [d]; rw [mul_pow, hh_sq t, ← zpow_natCast _ 2, ← zpow_mul,
        show j * ((2 : ℕ) : ℤ) = 2 * j by ring]
    rw [div_pow, hs_sq t ht, hF (z t) ⟨hz_ball t, fun h0 ↦ hc0_ne t (by
        rw [← circleMap_sub_center, sub_eq_zero.mpr h0])⟩,
      circleMap_sub_center, zpow_add_one₀ (hc0_ne t), mul_comm _ (circleMap 0 r t), hd_sq]
    field_simp [hgz_ne t, zpow_ne_zero (2 * j) (hc0_ne t)]; rfl

/-- `0` is a square-root branch point of `potentialRadicand k α`. -/
theorem potentialRadicand_branchPoint_zero (k α : ℝ) :
    HasSqrtBranchPointAt (potentialRadicand k α) 0 := by
  let g : ℂ → ℂ := fun w ↦ lengthQuartic k w / axialDenomPoly α w
  have hg : ContinuousOn g (Metric.ball 0 ‖axialDenomRootInner α‖) :=
    ((continuous_lengthQuartic k).continuousOn.div (continuous_axialDenomPoly α).continuousOn
      fun w hw ↦ by
        have hlt : ‖w‖ < ‖axialDenomRootInner α‖ := by simpa [Metric.mem_ball] using hw
        exact axialDenomPoly_ne_zero (hlt.trans ((norm_axialDenomRootInner_lt_one α).trans
          (one_lt_norm_axialDenomRootOuter α))) fun h ↦ hlt.ne (congrArg norm h)).congr
      fun _ _ ↦ rfl
  refine hasSqrtBranchPointAt_of_odd_zpow_mul (-3) ⟨-2, by norm_num⟩
    (norm_pos_iff.mpr (axialDenomRootInner_ne_zero α)) hg ?_ fun w _ ↦ ?_
  · rw [show g 0 = 1 / (2 + (α : ℂ) * Complex.I) by
      simp [g, lengthQuartic_def, axialDenomPoly_def]]
    exact one_div_ne_zero (two_add_alpha_I_ne_zero α)
  · rw [potentialRadicand_def, sub_zero, show (-3 : ℤ) = -((3 : ℕ) : ℤ) by norm_num,
      zpow_neg, zpow_natCast]; dsimp [g]; ring

/-- `axialDenomRootInner α` is a square-root branch point of `potentialRadicand k α`. -/
theorem potentialRadicand_branchPoint_axialDenomRootInner (k α : ℝ) :
    HasSqrtBranchPointAt (potentialRadicand k α) (axialDenomRootInner α) := by
  set z₀ := axialDenomRootInner α
  have hδ : 0 < ‖z₀‖ := norm_pos_iff.mpr (axialDenomRootInner_ne_zero α)
  have hden0 : ∀ w ∈ Metric.ball z₀ ‖z₀‖,
      w ^ 3 * (2 - (α : ℂ) * Complex.I) * (w - axialDenomRootOuter α) ≠ 0 := fun w hw ↦ by
    have hlt : ‖w - z₀‖ < ‖z₀‖ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hout : ‖w‖ < ‖axialDenomRootOuter α‖ := by
      have := norm_add_le (w - z₀) z₀; rw [sub_add_cancel] at this
      linarith [norm_axialDenomRootInner_le_half α, one_lt_norm_axialDenomRootOuter α]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 fun h0 ↦ by simp [h0] at hlt)
      (two_sub_alpha_I_ne_zero α)) (sub_ne_zero.mpr fun h ↦ hout.ne (congrArg norm h))
  refine hasSqrtBranchPointAt_of_odd_zpow_mul (-1) ⟨-1, by norm_num⟩ hδ
    (((continuous_lengthQuartic k).continuousOn.div (by fun_prop) hden0).congr fun _ _ ↦ rfl)
    (div_ne_zero (lengthQuartic_axialDenomRootInner_ne_zero k α)
      (hden0 z₀ (Metric.mem_ball_self hδ))) fun w hw ↦ ?_
  rw [potentialRadicand_def, axialDenomPoly_factor, zpow_neg_one]
  dsimp [z₀]; field_simp [sub_ne_zero.mpr hw.2, hden0 w hw.1]

private lemma hasSqrtBranchPointAt_potentialRadicand_of_quarticRoot {k : ℝ} (hk : 0 < k)
    (α : ℝ) {z₀ z₁ : ℂ} (hz0_ne : z₀ ≠ 0) (hz0_lt : ‖z₀‖ < 1)
    (hz0_in : z₀ ≠ axialDenomRootInner α) (hz0_z1 : z₀ ≠ z₁)
    (hfac : ∀ w, lengthQuartic k w =
      (w - z₀) * (w - z₁) * (w - branchOuterRoot k) * (w - star (branchOuterRoot k))) :
    HasSqrtBranchPointAt (potentialRadicand k α) z₀ := by
  set δ : ℝ := min (1 - ‖z₀‖) (min ‖z₀‖ ‖z₀ - axialDenomRootInner α‖)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hz0_lt)
    (lt_min (norm_pos_iff.mpr hz0_ne) (norm_pos_iff.mpr (sub_ne_zero.mpr hz0_in)))
  have hden0 : ∀ w ∈ Metric.ball z₀ δ, w ^ 3 * axialDenomPoly α w ≠ 0 := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm, lt_min_iff, lt_min_iff] at hw
    have hb : ‖w‖ < 1 := by
      have := norm_add_le (w - z₀) z₀; rw [sub_add_cancel] at this; linarith [hw.1]
    exact mul_ne_zero (pow_ne_zero 3 fun h0 ↦ by
        have := hw.2.1; rw [h0, zero_sub, norm_neg] at this; exact lt_irrefl _ this)
      (axialDenomPoly_ne_zero (hb.trans (one_lt_norm_axialDenomRootOuter α))
        fun h ↦ by rw [h, norm_sub_rev] at hw; exact lt_irrefl _ hw.2.2)
  have hne {u : ℂ} (hu : 1 < ‖u‖) : z₀ ≠ u := fun h ↦ by linarith [congrArg norm h]
  refine hasSqrtBranchPointAt_of_odd_zpow_mul 1 ⟨0, by norm_num⟩ hδ (((by fun_prop :
      Continuous fun w ↦ (w - z₁) * (w - branchOuterRoot k) *
        (w - star (branchOuterRoot k))).continuousOn.div
      ((continuousOn_pow 3).mul (continuous_axialDenomPoly α).continuousOn) hden0).congr
      fun _ _ ↦ rfl)
    (div_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hz0_z1)
      (sub_ne_zero.mpr (hne (one_lt_norm_branchOuterRoot hk))))
      (sub_ne_zero.mpr (hne (by simpa using one_lt_norm_branchOuterRoot hk))))
      (hden0 z₀ (Metric.mem_ball_self hδ))) fun w _ ↦ ?_
  rw [potentialRadicand_def, zpow_one, hfac w]; dsimp; ring

/-- `branchInnerRoot k` is a square-root branch point of `potentialRadicand k α` for `k > 0`. -/
theorem potentialRadicand_branchPoint_branchInnerRoot {k : ℝ} (hk : 0 < k) (α : ℝ) :
    HasSqrtBranchPointAt (potentialRadicand k α) (branchInnerRoot k) :=
  hasSqrtBranchPointAt_potentialRadicand_of_quarticRoot hk α (branchInnerRoot_ne_zero k)
    (norm_branchInnerRoot_lt_one hk) (axialDenomRootInner_ne_branchInnerRoot hk α).symm
    (branchInnerRoot_ne_star_branchInnerRoot hk) (lengthQuartic_factor hk)
/-- `star (branchInnerRoot k)` is a square-root branch point of `potentialRadicand k α`
for `k > 0`. -/
theorem potentialRadicand_branchPoint_star_branchInnerRoot {k : ℝ} (hk : 0 < k) (α : ℝ) :
    HasSqrtBranchPointAt (potentialRadicand k α) (star (branchInnerRoot k)) :=
  hasSqrtBranchPointAt_potentialRadicand_of_quarticRoot hk α
    (star_ne_zero.mpr (branchInnerRoot_ne_zero k))
    (by simpa using norm_branchInnerRoot_lt_one hk)
    (axialDenomRootInner_ne_star_branchInnerRoot hk α).symm
    (branchInnerRoot_ne_star_branchInnerRoot hk).symm fun w ↦ by
      rw [lengthQuartic_factor hk]; ring

/-- `∞` is a square-root branch point of `potentialRadicand k α`. -/
theorem potentialRadicand_branchPoint_infty (k α : ℝ) :
    HasSqrtBranchPointAtInfty (potentialRadicand k α) := by
  rw [hasSqrtBranchPointAtInfty_iff]; set δ : ℝ := ‖axialDenomRootOuter α‖⁻¹
  let qPoly : ℂ → ℂ := fun w ↦
    (2 - (α : ℂ) * Complex.I) + ((α : ℂ) ^ 2 + 5) * w + (2 + (α : ℂ) * Complex.I) * w ^ 2
  have hq_inv {w : ℂ} (hw : w ≠ 0) : qPoly w = w ^ 2 * axialDenomPoly α w⁻¹ := by
    dsimp [qPoly]; rw [axialDenomPoly_def]; field_simp [hw]; ring
  have hq0 : ∀ w ∈ Metric.ball (0 : ℂ) δ, qPoly w ≠ 0 := fun w hw ↦ by
    by_cases hw0 : w = 0
    · simpa [hw0, qPoly] using two_sub_alpha_I_ne_zero α
    · rw [hq_inv hw0]; refine mul_ne_zero (pow_ne_zero 2 hw0) fun hP ↦ ?_
      have hw_gt : ‖axialDenomRootOuter α‖ < ‖w⁻¹‖ := by
        rw [norm_inv]; exact lt_inv_of_lt_inv₀ (norm_pos_iff.mpr hw0) (by simpa using hw)
      have hw_in := ((norm_axialDenomRootInner_lt_one α).trans
        (one_lt_norm_axialDenomRootOuter α)).trans hw_gt
      rw [axialDenomPoly_factor] at hP; rcases mul_eq_zero.mp hP with h12 | h3
      · exact (mul_eq_zero.mp h12).elim (two_sub_alpha_I_ne_zero α)
          fun h ↦ hw_gt.ne' (congrArg norm (sub_eq_zero.mp h))
      · exact hw_in.ne' (congrArg norm (sub_eq_zero.mp h3))
  let g : ℂ → ℂ := fun w ↦ lengthQuartic k w / qPoly w
  refine hasSqrtBranchPointAt_of_odd_zpow_mul 1 ⟨0, by norm_num⟩
    (inv_pos.mpr (norm_pos_iff.mpr (axialDenomRootOuter_ne_zero α)))
    (((continuous_lengthQuartic k).continuousOn.div (by fun_prop) hq0).congr fun _ _ ↦ rfl)
    ?_ fun w hw ↦ ?_
  · change g 0 ≠ 0
    rw [show g 0 = 1 / (2 - (α : ℂ) * Complex.I) by simp [g, lengthQuartic_def, qPoly]]
    exact one_div_ne_zero (two_sub_alpha_I_ne_zero α)
  · have hw0 : w ≠ 0 := by simpa using hw.2
    have hlen : lengthQuartic k w = w ^ 4 * lengthQuartic k w⁻¹ := by
      rw [lengthQuartic_def, lengthQuartic_def]; field_simp [hw0]; ring
    rw [potentialRadicand_def, sub_zero, zpow_one]; dsimp [g]
    rw [hlen, hq_inv hw0]; field_simp [hw0, hq0 w hw.1]

/-- Summary of the four inner branch points and `∞`. -/
theorem potentialInnerBranchPoints_spec {k : ℝ} (hk : 0 < k) (α : ℝ) :
    ((0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∧ axialDenomRootInner α ∈ Metric.ball (0 : ℂ) 1 ∧
      branchInnerRoot k ∈ Metric.ball (0 : ℂ) 1 ∧
      star (branchInnerRoot k) ∈ Metric.ball (0 : ℂ) 1) ∧
    ([0, axialDenomRootInner α, branchInnerRoot k, star (branchInnerRoot k)] : List ℂ).Nodup ∧
    (HasSqrtBranchPointAt (potentialRadicand k α) 0 ∧
      HasSqrtBranchPointAt (potentialRadicand k α) (axialDenomRootInner α) ∧
      HasSqrtBranchPointAt (potentialRadicand k α) (branchInnerRoot k) ∧
      HasSqrtBranchPointAt (potentialRadicand k α) (star (branchInnerRoot k)) ∧
      HasSqrtBranchPointAtInfty (potentialRadicand k α)) := by
  have hb := branchInnerRoot_ne_zero k
  refine ⟨⟨Metric.mem_ball_self zero_lt_one,
      by simpa [Metric.mem_ball] using norm_axialDenomRootInner_lt_one α,
      by simpa [Metric.mem_ball] using norm_branchInnerRoot_lt_one hk,
      by simpa [Metric.mem_ball] using norm_branchInnerRoot_lt_one hk⟩, ?_,
    potentialRadicand_branchPoint_zero k α, potentialRadicand_branchPoint_axialDenomRootInner k α,
    potentialRadicand_branchPoint_branchInnerRoot hk α,
    potentialRadicand_branchPoint_star_branchInnerRoot hk α,
    potentialRadicand_branchPoint_infty k α⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true]
  exact ⟨⟨(axialDenomRootInner_ne_zero α).symm, hb.symm, (star_ne_zero.mpr hb).symm⟩,
    ⟨axialDenomRootInner_ne_branchInnerRoot hk α,
      axialDenomRootInner_ne_star_branchInnerRoot hk α⟩,
    branchInnerRoot_ne_star_branchInnerRoot hk⟩

/-- The three outer branch points lie strictly outside `Metric.closedBall 0 1`. -/
theorem potentialOuterBranchPoints_notMem_closedBall_one {k : ℝ} (hk : 0 < k) (α : ℝ) :
    axialDenomRootOuter α ∉ Metric.closedBall (0 : ℂ) 1 ∧
      branchOuterRoot k ∉ Metric.closedBall (0 : ℂ) 1 ∧
      star (branchOuterRoot k) ∉ Metric.closedBall (0 : ℂ) 1 := by
  simp only [Metric.mem_closedBall, dist_zero_right, not_le]
  exact ⟨one_lt_norm_axialDenomRootOuter α, one_lt_norm_branchOuterRoot hk,
    by simpa using one_lt_norm_branchOuterRoot hk⟩

/-! ### Section 6.1 Source Discrepancy Witnesses -/

private lemma branchInnerRoot_ne_of_re_nonneg {k : ℝ} {w : ℂ} (hw : 0 ≤ w.re) :
    w ≠ branchInnerRoot k := fun h ↦ by
  have hre := congrArg Complex.re h; rw [branchInnerRoot_re] at hre; linarith [branchM_neg k]

/-- Erratum witness: placing `i * ω` inside the square root instead of outside in the
unit-circle substitution fails at `p = 1, q = 1, α = 0, u = 0` (`ω = 1`). -/
theorem potential_sqrt_i_inside_erratum :
    let w : ℂ := Complex.exp ((0 : ℝ) * Complex.I)
    let errRad : ℂ := ((1 : ℂ) ^ 2 + (1 : ℂ) ^ 2 * (2 + w / 2 + 1 / (2 * w)) ^ 2) /
      (Complex.I * w * ((0 : ℂ) ^ 2 + 2 * 0 * (w / (2 * Complex.I) - 1 / (2 * Complex.I * w)) +
        5 + 2 * (1 / w + w)))
    let trueVal : ℂ := ((1 : ℝ) ^ 2 + (1 : ℝ) ^ 2 * (2 + Real.cos 0) ^ 2) /
      ((0 : ℝ) ^ 2 + 2 * 0 * Real.sin 0 + 5 + 4 * Real.cos 0)
    Complex.sqrt errRad ^ 2 ≠ trueVal ∧ (Complex.I * w * Complex.sqrt errRad) ^ 2 ≠ trueVal := by
  intro w errRad trueVal; have hw : w = 1 := by simp [w]
  have herr : errRad = -(10 / 9 : ℂ) * Complex.I := by
    dsimp [errRad]; rw [hw]; norm_num; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; norm_num
  rw [mul_pow, mul_pow, Complex.I_sq, Complex.sq_sqrt, hw, one_pow, mul_one, herr,
    show trueVal = (10 / 9 : ℂ) by dsimp [trueVal]; norm_num]
  constructor <;> intro h <;> have him := congrArg Complex.im h <;> norm_num at him

/-- Erratum witness: missing `ω ^ 2` on `4 * q ^ 2` inside the numerator square root at
`p = 1, q = 1, α = 0, ω = i`. -/
theorem potential_radicand_missing_sq_erratum :
    let w : ℂ := Complex.I
    (4 * (1 : ℂ) ^ 2 + (1 : ℂ) ^ 2 * (w ^ 2 + 4 * w + 1) ^ 2 ≠ lengthQuartic 1 w) ∧
      ((4 * (1 : ℂ) ^ 2 + (1 : ℂ) ^ 2 * (w ^ 2 + 4 * w + 1) ^ 2) /
          ((Complex.I) ^ 2 * w ^ 3 * axialDenomPoly 0 w) ≠
        potentialBranchIntegrand 1 0 w ^ 2) ∧
      ((4 * (1 : ℂ) ^ 2 + (1 : ℂ) ^ 2 * (w ^ 2 + 4 * w + 1) ^ 2) /
          ((Complex.I) ^ 2 * w ^ 3 * axialDenomPoly 0 w) ≠
        potentialRadicand 1 0 w / (2 * Complex.I) ^ 2) := by
  intro w; have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hi3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, hi2]; ring
  have hP : axialDenomPoly 0 w = 5 * Complex.I := by simp [w, axialDenomPoly_def, hi2]; ring
  have hq : lengthQuartic 1 w = -20 := by simp [w, lengthQuartic_def, mul_pow, hi2]; norm_num
  have hb := potentialBranchIntegrand_sq zero_lt_one 0 Complex.I_ne_zero
    (branchInnerRoot_ne_of_re_nonneg (by simp)) (by rw [hP]; simp)
  have hnum : 4 * (1 : ℂ) ^ 2 + (1 : ℂ) ^ 2 * (w ^ 2 + 4 * w + 1) ^ 2 = -12 := by
    dsimp [w]; rw [hi2]; ring_nf; rw [hi2]; norm_num
  have hrat : (-12 : ℂ) / (Complex.I ^ 2 * w ^ 3 * axialDenomPoly 0 w) = 12 / 5 := by
    rw [hP]; dsimp [w]; rw [hi2, hi3]; field_simp [Complex.I_ne_zero]; rw [hi2]
  have htrue : potentialRadicand 1 0 w / (2 * Complex.I) ^ 2 = 1 := by
    rw [potentialRadicand_def, show ((1 : ℝ) : ℂ) = 1 by simp, hq, hP]
    dsimp [w]; rw [mul_pow, hi2, hi3]; field_simp [Complex.I_ne_zero]; rw [hi2]; norm_num
  rw [hnum, hq, hb, hrat, htrue]; norm_num

/-- Erratum witness: missing factor `2` in the denominator `i * ω^(3/2)` at
`p = 1, q = 1, α = 0, ω = 1`. -/
theorem potential_integrand_missing_two_erratum :
    ((4 * (1 : ℂ) ^ 2 + (1 : ℂ) ^ 2 * ((1 : ℂ) ^ 2 + 4 * 1 + 1) ^ 2) /
        ((Complex.I) ^ 2 * (1 : ℂ) ^ 3 * axialDenomPoly 0 1) ≠
      potentialBranchIntegrand 1 0 1 ^ 2) ∧
    ((4 * (1 : ℂ) ^ 2 + (1 : ℂ) ^ 2 * ((1 : ℂ) ^ 2 + 4 * 1 + 1) ^ 2) /
        ((Complex.I) ^ 2 * (1 : ℂ) ^ 3 * axialDenomPoly 0 1) ≠
      potentialRadicand 1 0 1 / (2 * Complex.I) ^ 2) := by
  have hP : axialDenomPoly 0 1 = 9 := by rw [axialDenomPoly_def]; norm_num
  have hb := potentialBranchIntegrand_sq zero_lt_one 0 one_ne_zero
    (branchInnerRoot_ne_of_re_nonneg zero_le_one) (by rw [hP]; norm_num)
  rw [hb, potentialRadicand_def, show ((1 : ℝ) : ℂ) = 1 by simp,
    show lengthQuartic 1 1 = 40 by rw [lengthQuartic_def]; norm_num, hP, mul_pow, Complex.I_sq]
  norm_num

end Papers.arxiv_2503_01104
end

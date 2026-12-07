module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhittin Evren Aydin, Rafael López,
   "Extension of a problem of Euler in Lorentz-Minkowski plane", arXiv:2508.17314
   (arXiv:2508.17314v1), https://arxiv.org/abs/2508.17314,
   DOI: https://doi.org/10.1016/j.exmath.2026.125811. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_17314.ConstantCurvature
public import Papers.arxiv_2508_17314.TimelikeClassification

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Inverse Curves of Spacelike Lines and Mixed-Causal-Character Stationary Curves

Classification of lightlike-cone inverses of spacelike straight lines and construction of
$\alpha$-stationary curves with mixed causal character crossing $\mathcal{C}$ orthogonally for
`arXiv:2508.17314v1` under standard Lean axioms (Section 4, Corollary 4.6, lines 557--564, and
Example 4.7 + Figure 6, lines 566--584).

## Main declarations

- `Papers.arxiv_2508_17314.inverseSpacelikeLineNegModel`,
  `Papers.arxiv_2508_17314.exists_isometry_smul_coneInversion_affineLineParam_negLorentzCone`,
  `Papers.arxiv_2508_17314.inverseSpacelikeLinePosModel`,
  `exists_radial_or_isometry_smul_coneInversion_affineLineParam_posLorentzCone`,
  `Papers.arxiv_2508_17314.counterexample_coneInversion_origin_spacelike_line`
- `Papers.arxiv_2508_17314.mixedCausalNegTwoLit`,
  `Papers.arxiv_2508_17314.closedMixedCausalNegTwo`,
  `Papers.arxiv_2508_17314.contDiff_closedMixedCausalNegTwo`,
  `Papers.arxiv_2508_17314.closedMixedCausalNegTwo_lightlike_crossings`,
  `Papers.arxiv_2508_17314.mixedCausalPosCurve`

## Source correspondence

- `stationary-curves-minkowski-v5.tex` (`arXiv:2508.17314v1`),
  Section 4 (Corollary 4.6, lines 557--564; Example 4.7 and Figure 6, lines 566--584).

## Formalization Notes
In Corollary 4.6(2) (lines 559--563 of `arXiv:2508.17314v1`), spacelike straight lines in
$\mathcal{C}^+$ whose affine line passes through $(0, 0)$ are mapped by `coneInversion` onto radial
straight-line rays through $(0, 0)$ rather than curves congruent to `inverseSpacelikeLinePosModel`
(`counterexample_coneInversion_origin_spacelike_line`,
`exists_radial_or_isometry_smul_coneInversion_affineLineParam_posLorentzCone`).
-/

public section
noncomputable section

namespace Papers.arxiv_2508_17314

open Filter Set
open scoped ContDiff Topology

section Helpers

private theorem isSpacelikeCurveOn_congr {I : Set ℝ} {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (h : IsSpacelikeCurveOn I γ₁) (heq : EqOn γ₁ γ₂ I) :
    IsSpacelikeCurveOn I γ₂ := by
  rcases isSpacelikeCurveOn_iff.mp h with ⟨hc2, hpos⟩
  refine isSpacelikeCurveOn_iff.mpr ⟨hc2.congr heq.symm, fun t ht ↦ ?_⟩
  rw [← (heq.eventuallyEq_of_mem (hI.mem_nhds ht)).deriv_eq]; exact hpos t ht

private theorem isTimelikeCurveOn_congr {I : Set ℝ} {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (h : IsTimelikeCurveOn I γ₁) (heq : EqOn γ₁ γ₂ I) : IsTimelikeCurveOn I γ₂ := by
  rcases isTimelikeCurveOn_iff.mp h with ⟨hc2, hneg⟩
  refine isTimelikeCurveOn_iff.mpr ⟨hc2.congr heq.symm, fun t ht ↦ ?_⟩
  rw [← (heq.eventuallyEq_of_mem (hI.mem_nhds ht)).deriv_eq]; exact hneg t ht

private theorem isAlphaStationaryOn_congr {α : ℝ} {I : Set ℝ} {γ₁ γ₂ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (h : IsAlphaStationaryOn α I γ₁) (heq : EqOn γ₁ γ₂ I) :
    IsAlphaStationaryOn α I γ₂ := by
  rcases isAlphaStationaryOn_iff.mp h with ⟨hnd, hcone, hstat⟩
  have hnd₂ : IsNonDegenerateCurveOn I γ₂ := (isNonDegenerateCurveOn_iff.mp hnd).elim
    (fun hsp ↦ isNonDegenerateCurveOn_iff.mpr (Or.inl (isSpacelikeCurveOn_congr hI hsp heq)))
    (fun htl ↦ isNonDegenerateCurveOn_iff.mpr (Or.inr (isTimelikeCurveOn_congr hI htl heq)))
  refine isAlphaStationaryOn_iff.mpr ⟨hnd₂, fun t ht ↦ by rw [← heq ht]; exact hcone t ht,
    fun t ht ↦ ?_⟩
  have hev : γ₁ =ᶠ[𝓝 t] γ₂ := heq.eventuallyEq_of_mem (hI.mem_nhds ht)
  rw [isAlphaStationaryEqAt_iff_coneSymmetry_deriv (hnd₂.lorentzPlaneQuad_deriv_ne_zero ht),
    ← hev.deriv_eq, ← hev.deriv.deriv_eq, ← heq ht,
    ← isAlphaStationaryEqAt_iff_coneSymmetry_deriv (hnd.lorentzPlaneQuad_deriv_ne_zero ht)]
  exact hstat t ht

private theorem deriv_const_sub_id (c t : ℝ) : deriv (fun u : ℝ ↦ c - u) t = -1 :=
  (((hasDerivAt_const t c).fun_sub (hasDerivAt_id' t)).congr_deriv (by ring)).deriv

private theorem deriv_neg_id (t : ℝ) : deriv (fun u : ℝ ↦ -u) t = -1 := (hasDerivAt_neg t).deriv

private theorem transfer_coneSymmetry_neg {α : ℝ} {I J : Set ℝ} {γ : ℝ → ℝ × ℝ}
    (hI : IsOpen I) (hJ : IsOpen J) (hmaps : MapsTo (fun t ↦ -t) J I)
    (hsym : ∀ t ∈ J, γ (-t) = coneSymmetry (γ t))
    (hsp : IsSpacelikeCurveOn I γ) (hstat : IsAlphaStationaryOn α I γ) :
    IsTimelikeCurveOn J γ ∧ IsAlphaStationaryOn α J γ := by
  have hφ : ContDiffOn ℝ 2 (fun t : ℝ ↦ -t) J := contDiff_id.neg.contDiffOn
  have hdφ : ∀ t ∈ J, deriv (fun u : ℝ ↦ -u) t ≠ 0 := fun t _ ↦ by rw [deriv_neg_id]; norm_num
  have heq : EqOn ((coneSymmetry ∘ γ) ∘ fun t ↦ -t) γ J := fun t ht ↦ by
    rw [Function.comp_apply, Function.comp_apply, hsym t ht, coneSymmetry_coneSymmetry]
  exact ⟨isTimelikeCurveOn_congr hJ (((isTimelikeCurveOn_coneSymmetry_comp_iff hI).mpr hsp).comp
      hI hJ hφ hmaps hdφ) heq,
    isAlphaStationaryOn_congr hJ (((isAlphaStationaryOn_coneSymmetry_comp_iff hI).mpr hstat).comp
      hI hJ hφ hmaps hdφ) heq⟩

private theorem transfer_isometry_spacelike {α : ℝ} {I J : Set ℝ} {γ : ℝ → ℝ × ℝ}
    {L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)} {φ : ℝ → ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (hL : TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L.toLinearMap)
    (hφ : ContDiffOn ℝ 2 φ J) (hmaps : MapsTo φ J I) (hdφ : ∀ t ∈ J, deriv φ t ≠ 0)
    (heq : EqOn ((L.toLinearMap ∘ γ) ∘ φ) γ J)
    (hsp : IsSpacelikeCurveOn I γ) (hstat : IsAlphaStationaryOn α I γ) :
    IsSpacelikeCurveOn J γ ∧ IsAlphaStationaryOn α J γ :=
  ⟨isSpacelikeCurveOn_congr hJ ((hsp.map_isIsometry hI hL).comp hI hJ hφ hmaps hdφ) heq,
   isAlphaStationaryOn_congr hJ ((hstat.map_isIsometry hI hL).comp hI hJ hφ hmaps hdφ) heq⟩

private theorem transfer_isometry_timelike {α : ℝ} {I J : Set ℝ} {γ : ℝ → ℝ × ℝ}
    {L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)} {φ : ℝ → ℝ} (hI : IsOpen I) (hJ : IsOpen J)
    (hL : TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L.toLinearMap)
    (hφ : ContDiffOn ℝ 2 φ J) (hmaps : MapsTo φ J I) (hdφ : ∀ t ∈ J, deriv φ t ≠ 0)
    (heq : EqOn ((L.toLinearMap ∘ γ) ∘ φ) γ J)
    (htl : IsTimelikeCurveOn I γ) (hstat : IsAlphaStationaryOn α I γ) :
    IsTimelikeCurveOn J γ ∧ IsAlphaStationaryOn α J γ :=
  ⟨isTimelikeCurveOn_congr hJ ((htl.map_isIsometry hI hL).comp hI hJ hφ hmaps hdφ) heq,
   isAlphaStationaryOn_congr hJ ((hstat.map_isIsometry hI hL).comp hI hJ hφ hmaps hdφ) heq⟩

private theorem hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ |u| ^ p) (p * x * |x| ^ (p - 2)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < -x := neg_pos.mpr hx
    have hev : (fun u : ℝ ↦ |u| ^ p) =ᶠ[𝓝 x] fun u ↦ (-u) ^ p := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with u (hu : u < 0) using by rw [abs_of_neg hu]
    refine hev.hasDerivAt_iff.mpr (((hasDerivAt_neg x).rpow_const (Or.inl hpos.ne')).congr_deriv ?_)
    rw [abs_of_neg hx, show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hpos, Real.rpow_one]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero, mul_zero, zero_mul]
    have hp1 : 0 < p - 1 := by linarith
    have hcont : Continuous (fun x : ℝ ↦ |x| ^ (p - 1)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr hp1.le
    have hlim := (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [abs_zero, Real.zero_rpow hp1.ne'] at hlim
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (hlim.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have htp : 0 < |t| := abs_pos.mpr ht
    rw [zero_add, abs_zero, Real.zero_rpow (by linarith), sub_zero, smul_eq_mul, Real.norm_eq_abs,
      abs_mul, abs_inv, abs_of_pos (Real.rpow_pos_of_pos htp p),
      show p = 1 + (p - 1) by ring, Real.rpow_add htp, Real.rpow_one, inv_mul_cancel_left₀ htp.ne']
    congr 1; ring
  · have hev : (fun u : ℝ ↦ |u| ^ p) =ᶠ[𝓝 x] fun u ↦ u ^ p := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with u (hu : 0 < u) using by rw [abs_of_pos hu]
    refine hev.hasDerivAt_iff.mpr (((hasDerivAt_id' x).rpow_const (Or.inl hx.ne')).congr_deriv ?_)
    rw [abs_of_pos hx, show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hx, Real.rpow_one]; ring

private theorem continuous_deriv_abs_rpow {p : ℝ} (hp : 1 < p) :
    Continuous (fun x : ℝ ↦ p * x * |x| ^ (p - 2)) := by
  rw [continuous_iff_continuousAt]; intro x; by_cases hx : x = 0
  · subst hx; rw [ContinuousAt, show p * (0 : ℝ) * |(0 : ℝ)| ^ (p - 2) = 0 by ring,
      tendsto_zero_iff_norm_tendsto_zero]
    have hp1 : 0 < p - 1 := by linarith
    have hcont : Continuous (fun x : ℝ ↦ |p| * |x| ^ (p - 1)) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hp1.le)
    have hlim := (hcont.continuousAt (x := 0)).tendsto
    rw [abs_zero, Real.zero_rpow hp1.ne', mul_zero] at hlim
    refine hlim.congr fun u ↦ ?_
    by_cases hu : u = 0
    · subst hu; simp [Real.zero_rpow hp1.ne']
    · have hup : 0 < |u| := abs_pos.mpr hu
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hup _), mul_assoc,
        show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hup, Real.rpow_one]
  · exact (continuous_const.mul continuous_id).continuousAt.mul
      (continuous_abs.continuousAt.rpow_const (Or.inl (abs_ne_zero.mpr hx)))

private theorem contDiff_one_abs_rpow {p : ℝ} (hp : 1 < p) : ContDiff ℝ 1 (fun x : ℝ ↦ |x| ^ p) :=
  contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_abs_rpow hp x).differentiableAt,
    by rw [funext fun x ↦ (hasDerivAt_abs_rpow hp x).deriv]; exact continuous_deriv_abs_rpow hp⟩

private theorem hasDerivAt_deriv_abs_rpow {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ p * u * |u| ^ (p - 2)) (p * (p - 1) * |x| ^ (p - 2)) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hpos : 0 < -x := neg_pos.mpr hx
    have hev : (fun u : ℝ ↦ p * u * |u| ^ (p - 2)) =ᶠ[𝓝 x] fun u ↦ -p * (-u) ^ (p - 1) := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with u (hu : u < 0)
      rw [abs_of_neg hu, show p - 1 = 1 + (p - 2) by ring, Real.rpow_add (neg_pos.mpr hu),
        Real.rpow_one]; ring
    refine hev.hasDerivAt_iff.mpr ((((hasDerivAt_neg x).rpow_const
      (Or.inl hpos.ne')).const_mul (-p)).congr_deriv ?_)
    rw [abs_of_neg hx, show p - 1 - 1 = p - 2 by ring]; ring
  · rw [hasDerivAt_iff_tendsto_slope_zero]; have hp2 : 0 < p - 2 := by linarith
    rw [show p * (p - 1) * |(0 : ℝ)| ^ (p - 2) = 0 by
      rw [abs_zero, Real.zero_rpow hp2.ne', mul_zero]]
    have hcont : Continuous (fun x : ℝ ↦ p * |x| ^ (p - 2)) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hp2.le)
    have hlim := (hcont.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [abs_zero, Real.zero_rpow hp2.ne', mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    simp only [zero_add, mul_zero, zero_mul, sub_zero, smul_eq_mul]; field_simp [ht]
  · have hev : (fun u : ℝ ↦ p * u * |u| ^ (p - 2)) =ᶠ[𝓝 x] fun u ↦ p * u ^ (p - 1) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with u (hu : 0 < u)
      rw [abs_of_pos hu, show p - 1 = 1 + (p - 2) by ring, Real.rpow_add hu, Real.rpow_one]; ring
    refine hev.hasDerivAt_iff.mpr ((((hasDerivAt_id' x).rpow_const
      (Or.inl hx.ne')).const_mul p).congr_deriv ?_)
    rw [abs_of_pos hx, show p - 1 - 1 = p - 2 by ring]; ring

private theorem contDiff_two_abs_rpow {p : ℝ} (hp : 2 < p) :
    ContDiff ℝ 2 (fun x : ℝ ↦ |x| ^ p) := by
  have hp1 : 1 < p := by linarith
  rw [show (2 : ℕ∞ω) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_abs_rpow hp1 x).differentiableAt, by simp, ?_⟩
  rw [funext fun x ↦ (hasDerivAt_abs_rpow hp1 x).deriv]
  refine contDiff_one_iff_deriv.mpr ⟨fun x ↦ (hasDerivAt_deriv_abs_rpow hp x).differentiableAt, ?_⟩
  rw [funext fun x ↦ (hasDerivAt_deriv_abs_rpow hp x).deriv]
  exact continuous_const.mul ((Real.continuous_rpow_const (by linarith : 0 ≤ p - 2)).comp
    continuous_abs)

end Helpers

/-! ### Inverse Curves of Spacelike Straight Lines -/

section InverseSpacelikeLines

/-- Model $2$-stationary spacelike curve $s \mapsto (\cosh s \sinh s, \cosh^2 s)$ in
$\mathcal{C}^-$ obtained by inverting a spacelike straight line. -/
def inverseSpacelikeLineNegModel (s : ℝ) : ℝ × ℝ := (Real.cosh s * Real.sinh s, Real.cosh s ^ 2)

theorem inverseSpacelikeLineNegModel_def :
    inverseSpacelikeLineNegModel = fun s ↦ (Real.cosh s * Real.sinh s, Real.cosh s ^ 2) := by rfl

@[simp, grind =] theorem inverseSpacelikeLineNegModel_apply (s : ℝ) :
    inverseSpacelikeLineNegModel s = (Real.cosh s * Real.sinh s, Real.cosh s ^ 2) := by rfl

theorem inverseSpacelikeLineNegModel_eq_spacelikeNegModel (s : ℝ) :
    inverseSpacelikeLineNegModel s = spacelikeNegModel 2 0 s := by
  rw [inverseSpacelikeLineNegModel_apply, spacelikeNegModel_apply, spacelikeNegRho_apply,
    ite_eq_right_iff.mpr (by norm_num)]; norm_num [sq]

theorem isSpacelikeCurveOn_inverseSpacelikeLineNegModel :
    IsSpacelikeCurveOn univ inverseSpacelikeLineNegModel := by
  rw [funext inverseSpacelikeLineNegModel_eq_spacelikeNegModel]
  exact isSpacelikeCurveOn_spacelikeNegModel (Or.inl (by norm_num))

theorem mapsTo_inverseSpacelikeLineNegModel_negLorentzCone :
    MapsTo inverseSpacelikeLineNegModel univ negLorentzCone := by
  rw [funext inverseSpacelikeLineNegModel_eq_spacelikeNegModel]
  exact mapsTo_spacelikeNegModel_negLorentzCone 2 0

theorem isAlphaStationaryOn_two_inverseSpacelikeLineNegModel :
    IsAlphaStationaryOn 2 univ inverseSpacelikeLineNegModel := by
  rw [funext inverseSpacelikeLineNegModel_eq_spacelikeNegModel]
  exact isAlphaStationaryOn_spacelikeNegModel (Or.inl (by norm_num))

theorem coneInversion_inverseSpacelikeLineNegModel (s : ℝ) :
    coneInversion (inverseSpacelikeLineNegModel s) = (-Real.tanh s, -1) := by
  have hc : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
  have hq : lorentzPlaneQuad (inverseSpacelikeLineNegModel s) = -(Real.cosh s ^ 2) := by
    rw [inverseSpacelikeLineNegModel_apply, lorentzPlaneQuad_apply]
    linear_combination -(Real.cosh s ^ 2) * Real.cosh_sq_sub_sinh_sq s
  rw [coneInversion_apply, hq, inverseSpacelikeLineNegModel_apply, Real.tanh_eq_sinh_div_cosh]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hc]

theorem affineLineParam_ne_zero_of_mapsTo_negLorentzCone {I : Set ℝ} {p₀ v : ℝ × ℝ}
    (hv : 0 < lorentzPlaneQuad v) (hne : I.Nonempty)
    (hcone : MapsTo (affineLineParam p₀ v) I negLorentzCone) (t : ℝ) :
    affineLineParam p₀ v t ≠ 0 := by
  intro h0; rcases hne with ⟨t₁, ht₁⟩
  have hp₀ : p₀ = -(t • v) := eq_neg_of_add_eq_zero_left (by simpa using h0)
  have hneg := mem_negLorentzCone_iff.mp (hcone ht₁)
  rw [affineLineParam_apply, hp₀, show -(t • v) + t₁ • v = (t₁ - t) • v by ext <;> simp <;> ring,
    lorentzPlaneQuad_smul] at hneg
  exact not_lt_of_ge (mul_nonneg (sq_nonneg _) hv.le) hneg

/-- Complete classification of `coneInversion` images of spacelike straight lines in
$\mathcal{C}^-$. -/
theorem exists_isometry_smul_coneInversion_affineLineParam_negLorentzCone
    {I : Set ℝ} {p₀ v : ℝ × ℝ} (hv : 0 < lorentzPlaneQuad v)
    (hI : IsOpen I) (hconn : IsPreconnected I) (hne : I.Nonempty)
    (hcone : MapsTo (affineLineParam p₀ v) I negLorentzCone) :
    IsSpacelikeCurveOn I (coneInversion ∘ affineLineParam p₀ v) ∧
      MapsTo (coneInversion ∘ affineLineParam p₀ v) I negLorentzCone ∧
      IsAlphaStationaryOn 2 I (coneInversion ∘ affineLineParam p₀ v) ∧
      ∃ (L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (r : ℝ) (φ : ℝ → ℝ),
        TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L.toLinearMap ∧
        0 < r ∧ ContDiffOn ℝ 2 φ I ∧ (∀ t ∈ I, deriv φ t ≠ 0) ∧
        ∀ t ∈ I, coneInversion (affineLineParam p₀ v t) =
          r • L (inverseSpacelikeLineNegModel (φ t)) := by
  have hnot : ∀ t ∈ I, affineLineParam p₀ v t ∉ lightlikeCone := fun _ ht ↦
    notMem_lightlikeCone_of_mem_negLorentzCone (hcone ht)
  have hsp := isSpacelikeCurveOn_affineLineParam I p₀ hv
  have hsp_inv := (isSpacelikeCurveOn_coneInversion_comp_iff hI hnot).mpr hsp
  have hcone_inv : MapsTo (coneInversion ∘ affineLineParam p₀ v) I negLorentzCone := fun _ ht ↦
    coneInversion_mem_negLorentzCone_iff.mpr (hcone ht)
  have hstat_inv : IsAlphaStationaryOn 2 I (coneInversion ∘ affineLineParam p₀ v) := by
    simpa using (isAlphaStationaryOn_coneInversion_spacelike_negLorentzCone_iff hI hsp hcone).mp
      (isAlphaStationaryOn_zero_affineLineParam hv.ne' hnot)
  rcases exists_isometry_smul_spacelikeNegModel hI hconn hne hstat_inv hsp_inv hcone_inv with
    ⟨L, r, c, φ, hL, hr, hc, hφ, hdφ, heq⟩
  obtain rfl : c = 0 := (hc.resolve_right (by norm_num)).2
  refine ⟨hsp_inv, hcone_inv, hstat_inv, L, r, φ, hL, hr, hφ, hdφ, fun t ht ↦ ?_⟩
  rw [inverseSpacelikeLineNegModel_eq_spacelikeNegModel]; exact heq t ht

/-- Model $(-2)$-stationary spacelike curve $s \mapsto (-\sinh s \cosh s, -\sinh^2 s)$ in
$\mathcal{C}^+$ ($s \ne 0$) obtained by inverting a non-origin spacelike straight line. -/
def inverseSpacelikeLinePosModel (s : ℝ) : ℝ × ℝ := (-Real.sinh s * Real.cosh s, -Real.sinh s ^ 2)

theorem inverseSpacelikeLinePosModel_def :
    inverseSpacelikeLinePosModel = fun s ↦ (-Real.sinh s * Real.cosh s, -Real.sinh s ^ 2) := by rfl

@[simp, grind =] theorem inverseSpacelikeLinePosModel_apply (s : ℝ) :
    inverseSpacelikeLinePosModel s = (-Real.sinh s * Real.cosh s, -Real.sinh s ^ 2) := by rfl

theorem inverseSpacelikeLinePosModel_eq_spacelikePosModel (s : ℝ) :
    inverseSpacelikeLinePosModel s = spacelikePosModel (-2) 0 s := by
  rw [inverseSpacelikeLinePosModel_apply, spacelikePosModel_apply, spacelikePosRho_apply,
    ite_eq_right_iff.mpr (by norm_num), show ((-2 : ℝ) + 1) * s = -s by ring,
    show (-1 : ℝ) / (-2 + 1) = 1 by norm_num, Real.rpow_one, Real.sinh_neg]
  ext <;> simp [sq]

theorem inverseSpacelikeLinePosModel_zero : inverseSpacelikeLinePosModel 0 = 0 := by simp

theorem inverseSpacelikeLinePosModel_neg (s : ℝ) :
    inverseSpacelikeLinePosModel (-s) = reflectX (inverseSpacelikeLinePosModel s) := by ext <;> simp

theorem isSpacelikeCurveOn_inverseSpacelikeLinePosModel_Iio :
    IsSpacelikeCurveOn (Iio 0) inverseSpacelikeLinePosModel := by
  rw [funext inverseSpacelikeLinePosModel_eq_spacelikePosModel,
    ← spacelikePosDomain_of_lt_neg_one (by norm_num : (-2 : ℝ) < -1)]
  exact isSpacelikeCurveOn_spacelikePosModel (Or.inl (by norm_num))

private theorem isSpacelike_and_stat_inverseSpacelikeLinePosModel_Ioi :
    IsSpacelikeCurveOn (Ioi 0) inverseSpacelikeLinePosModel ∧
      IsAlphaStationaryOn (-2) (Ioi 0) inverseSpacelikeLinePosModel := by
  have hstat_neg : IsAlphaStationaryOn (-2) (Iio 0) inverseSpacelikeLinePosModel := by
    rw [funext inverseSpacelikeLinePosModel_eq_spacelikePosModel,
      ← spacelikePosDomain_of_lt_neg_one (by norm_num : (-2 : ℝ) < -1)]
    exact isAlphaStationaryOn_spacelikePosModel (Or.inl (by norm_num))
  exact transfer_isometry_spacelike (φ := fun s : ℝ ↦ -s) isOpen_Iio isOpen_Ioi
    isIsometry_reflectX contDiff_id.neg.contDiffOn (fun _ (hs : 0 < _) ↦ neg_lt_zero.mpr hs)
    (fun s _ ↦ by rw [deriv_neg_id]; norm_num)
    (fun _ _ ↦ by rw [Function.comp_apply, Function.comp_apply, LinearEquiv.coe_coe,
      inverseSpacelikeLinePosModel_neg, reflectX_reflectX])
    isSpacelikeCurveOn_inverseSpacelikeLinePosModel_Iio hstat_neg

theorem mapsTo_inverseSpacelikeLinePosModel_posLorentzCone :
    MapsTo inverseSpacelikeLinePosModel {s | s ≠ 0} posLorentzCone := fun s hs ↦ by
  rw [mem_posLorentzCone_iff, inverseSpacelikeLinePosModel_apply, lorentzPlaneQuad_apply]
  have hq : (-Real.sinh s * Real.cosh s) ^ 2 - (-Real.sinh s ^ 2) ^ 2 = Real.sinh s ^ 2 := by
    linear_combination Real.sinh s ^ 2 * Real.cosh_sq_sub_sinh_sq s
  rw [hq]; exact sq_pos_of_ne_zero (mt Real.sinh_eq_zero.mp hs)

theorem isSpacelikeCurveOn_inverseSpacelikeLinePosModel :
    IsSpacelikeCurveOn {s | s ≠ 0} inverseSpacelikeLinePosModel := by
  refine isSpacelikeCurveOn_iff.mpr ⟨by rw [inverseSpacelikeLinePosModel_def]; exact
    ((Real.contDiff_sinh.neg.mul Real.contDiff_cosh).prodMk
      ((Real.contDiff_sinh.pow 2).neg)).contDiffOn, fun s hs ↦ ?_⟩
  exact (lt_or_gt_of_ne hs).elim
    ((isSpacelikeCurveOn_iff.mp isSpacelikeCurveOn_inverseSpacelikeLinePosModel_Iio).2 s)
    ((isSpacelikeCurveOn_iff.mp isSpacelike_and_stat_inverseSpacelikeLinePosModel_Ioi.1).2 s)

theorem isAlphaStationaryOn_neg_two_inverseSpacelikeLinePosModel :
    IsAlphaStationaryOn (-2) {s | s ≠ 0} inverseSpacelikeLinePosModel := by
  have hstat_neg : IsAlphaStationaryOn (-2) (Iio 0) inverseSpacelikeLinePosModel := by
    rw [funext inverseSpacelikeLinePosModel_eq_spacelikePosModel,
      ← spacelikePosDomain_of_lt_neg_one (by norm_num : (-2 : ℝ) < -1)]
    exact isAlphaStationaryOn_spacelikePosModel (Or.inl (by norm_num))
  refine isAlphaStationaryOn_iff.mpr
    ⟨isNonDegenerateCurveOn_iff.mpr (Or.inl isSpacelikeCurveOn_inverseSpacelikeLinePosModel),
      fun _ hs ↦ notMem_lightlikeCone_of_mem_posLorentzCone
        (mapsTo_inverseSpacelikeLinePosModel_posLorentzCone hs), fun s hs ↦ ?_⟩
  exact (lt_or_gt_of_ne hs).elim ((isAlphaStationaryOn_iff.mp hstat_neg).2.2 s)
    ((isAlphaStationaryOn_iff.mp isSpacelike_and_stat_inverseSpacelikeLinePosModel_Ioi.2).2.2 s)

theorem coneInversion_inverseSpacelikeLinePosModel {s : ℝ} (hs : s ≠ 0) :
    coneInversion (inverseSpacelikeLinePosModel s) = (-Real.cosh s / Real.sinh s, -1) := by
  have hsh : Real.sinh s ≠ 0 := mt Real.sinh_eq_zero.mp hs
  have hq : lorentzPlaneQuad (inverseSpacelikeLinePosModel s) = Real.sinh s ^ 2 := by
    rw [inverseSpacelikeLinePosModel_apply, lorentzPlaneQuad_apply]
    linear_combination Real.sinh s ^ 2 * Real.cosh_sq_sub_sinh_sq s
  rw [coneInversion_apply, hq, inverseSpacelikeLinePosModel_apply]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> field_simp [hsh]

private theorem spacelike_pos_coneInversion_affineLineParam {I : Set ℝ} {p₀ v : ℝ × ℝ}
    (hv : 0 < lorentzPlaneQuad v) (hI : IsOpen I)
    (hcone : MapsTo (affineLineParam p₀ v) I posLorentzCone) :
    IsSpacelikeCurveOn I (coneInversion ∘ affineLineParam p₀ v) ∧
      MapsTo (coneInversion ∘ affineLineParam p₀ v) I posLorentzCone ∧
      IsAlphaStationaryOn (-2) I (coneInversion ∘ affineLineParam p₀ v) := by
  have hnot : ∀ t ∈ I, affineLineParam p₀ v t ∉ lightlikeCone := fun _ ht ↦
    notMem_lightlikeCone_of_mem_posLorentzCone (hcone ht)
  have hsp := isSpacelikeCurveOn_affineLineParam I p₀ hv
  refine ⟨(isSpacelikeCurveOn_coneInversion_comp_iff hI hnot).mpr hsp,
    fun _ ht ↦ coneInversion_mem_posLorentzCone_iff.mpr (hcone ht), ?_⟩
  simpa using (isAlphaStationaryOn_coneInversion_spacelike_posLorentzCone_iff hI hsp hcone).mp
    (isAlphaStationaryOn_zero_affineLineParam hv.ne' hnot)

/-- Classification of `coneInversion` images of spacelike straight lines in $\mathcal{C}^+$ avoiding
$(0, 0)$. -/
theorem exists_isometry_smul_coneInversion_affineLineParam_posLorentzCone_of_ne_zero
    {I : Set ℝ} {p₀ v : ℝ × ℝ} (hv : 0 < lorentzPlaneQuad v)
    (hI : IsOpen I) (hconn : IsPreconnected I) (hne : I.Nonempty)
    (hcone : MapsTo (affineLineParam p₀ v) I posLorentzCone)
    (hnez : ∀ t : ℝ, affineLineParam p₀ v t ≠ 0) :
    IsSpacelikeCurveOn I (coneInversion ∘ affineLineParam p₀ v) ∧
      MapsTo (coneInversion ∘ affineLineParam p₀ v) I posLorentzCone ∧
      IsAlphaStationaryOn (-2) I (coneInversion ∘ affineLineParam p₀ v) ∧
      ∃ (L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (r : ℝ) (φ : ℝ → ℝ),
        TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L.toLinearMap ∧
        0 < r ∧ ContDiffOn ℝ 2 φ I ∧ MapsTo φ I (Iio 0) ∧ (∀ t ∈ I, deriv φ t ≠ 0) ∧
        ∀ t ∈ I, coneInversion (affineLineParam p₀ v t) =
          r • L (inverseSpacelikeLinePosModel (φ t)) := by
  rcases spacelike_pos_coneInversion_affineLineParam hv hI hcone with ⟨hsp_inv, hcone_inv, hstat⟩
  refine ⟨hsp_inv, hcone_inv, hstat, ?_⟩
  rcases exists_radial_or_isometry_smul_spacelikePosModel hI hconn hne hstat hsp_inv hcone_inv
    with ⟨u₀, hu₀_q, _, hrad⟩ | ⟨L, r, c, φ, hL, hr, hc, hφ, hmaps, hdφ, heq⟩
  · exfalso; rcases hne with ⟨t₁, ht₁⟩
    rcases Metric.isOpen_iff.mp hI t₁ ht₁ with ⟨ε, hε, hball⟩
    have ht₂ : t₁ + ε / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, show t₁ + ε / 2 - t₁ = ε / 2 by ring,
        abs_of_pos (half_pos hε)]; linarith)
    rcases hrad t₁ ht₁ with ⟨c₁, hc₁, heq₁⟩; rcases hrad (t₁ + ε / 2) ht₂ with ⟨c₂, hc₂, heq₂⟩
    have hnot : ∀ t ∈ I, affineLineParam p₀ v t ∉ lightlikeCone := fun _ ht ↦
      notMem_lightlikeCone_of_mem_posLorentzCone (hcone ht)
    have hinv_smul : ∀ a : ℝ, a ≠ 0 → coneInversion (a • u₀) = a⁻¹ • u₀ := fun a ha ↦ by
      rw [coneInversion_apply, lorentzPlaneQuad_smul, hu₀_q, mul_one, smul_smul]
      congr 1; field_simp [ha]
    have hγ₁ : affineLineParam p₀ v t₁ = c₁⁻¹ • u₀ := by
      simpa only [Function.comp_apply, coneInversion_coneInversion (hnot t₁ ht₁),
        hinv_smul c₁ hc₁] using congrArg coneInversion heq₁
    have hγ₂ : affineLineParam p₀ v (t₁ + ε / 2) = c₂⁻¹ • u₀ := by
      simpa only [Function.comp_apply, coneInversion_coneInversion (hnot _ ht₂),
        hinv_smul c₂ hc₂] using congrArg coneInversion heq₂
    have hv_smul : (ε / 2) • v = (c₂⁻¹ - c₁⁻¹) • u₀ := by
      calc (ε / 2) • v = affineLineParam p₀ v (t₁ + ε / 2) - affineLineParam p₀ v t₁ := by
            ext <;> simp <;> ring
        _ = (c₂⁻¹ - c₁⁻¹) • u₀ := by rw [hγ₂, hγ₁, sub_smul]
    have hdiff_ne : c₂⁻¹ - c₁⁻¹ ≠ 0 := fun h0 ↦ by
      rw [h0, zero_smul] at hv_smul
      have hv0 : v = 0 := (smul_eq_zero.mp hv_smul).resolve_left (half_pos hε).ne'
      rw [hv0, lorentzPlaneQuad_apply] at hv; norm_num at hv
    have hu₀_v : u₀ = ((c₂⁻¹ - c₁⁻¹)⁻¹ * (ε / 2)) • v := by
      simpa [smul_smul, inv_mul_cancel₀ hdiff_ne] using
        (congrArg ((c₂⁻¹ - c₁⁻¹)⁻¹ • ·) hv_smul).symm
    let μ := c₁⁻¹ * ((c₂⁻¹ - c₁⁻¹)⁻¹ * (ε / 2))
    have hp₀_v : p₀ = (μ - t₁) • v := by
      have h := hγ₁; rw [affineLineParam_apply, hu₀_v, smul_smul] at h
      ext <;> [have h1 := congrArg Prod.fst h; have h1 := congrArg Prod.snd h] <;>
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
          at h1 ⊢ <;> dsimp [μ] <;> linarith
    exact hnez (t₁ - μ) (by rw [affineLineParam_apply, hp₀_v]; ext <;> simp <;> ring)
  · obtain rfl : c = 0 := (hc.resolve_right (by norm_num)).2
    have hdom : spacelikePosDomain (-2) = Iio 0 :=
      spacelikePosDomain_of_lt_neg_one (by norm_num : (-2 : ℝ) < -1)
    refine ⟨L, r, φ, hL, hr, hφ, hdom ▸ hmaps, hdφ, fun t ht ↦ ?_⟩
    rw [inverseSpacelikeLinePosModel_eq_spacelikePosModel]; exact heq t ht

/-- Complete dichotomy for `coneInversion` images of spacelike straight lines in
$\mathcal{C}^+$. -/
theorem exists_radial_or_isometry_smul_coneInversion_affineLineParam_posLorentzCone
    {I : Set ℝ} {p₀ v : ℝ × ℝ} (hv : 0 < lorentzPlaneQuad v)
    (hI : IsOpen I) (hconn : IsPreconnected I) (hne : I.Nonempty)
    (hcone : MapsTo (affineLineParam p₀ v) I posLorentzCone) :
    IsSpacelikeCurveOn I (coneInversion ∘ affineLineParam p₀ v) ∧
      MapsTo (coneInversion ∘ affineLineParam p₀ v) I posLorentzCone ∧
      IsAlphaStationaryOn (-2) I (coneInversion ∘ affineLineParam p₀ v) ∧
      (((∃ t₀ : ℝ, affineLineParam p₀ v t₀ = 0) ∧
          ∃ u₀ : ℝ × ℝ, lorentzPlaneQuad u₀ = 1 ∧ u₀ ∈ posLorentzCone ∧
            ∀ t ∈ I, ∃ c : ℝ, c ≠ 0 ∧ coneInversion (affineLineParam p₀ v t) = c • u₀) ∨
        ((∀ t : ℝ, affineLineParam p₀ v t ≠ 0) ∧
          ∃ (L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (r : ℝ) (φ : ℝ → ℝ),
            TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L.toLinearMap ∧
            0 < r ∧ ContDiffOn ℝ 2 φ I ∧ MapsTo φ I (Iio 0) ∧ (∀ t ∈ I, deriv φ t ≠ 0) ∧
            ∀ t ∈ I, coneInversion (affineLineParam p₀ v t) =
              r • L (inverseSpacelikeLinePosModel (φ t)))) := by
  by_cases horig : ∃ t₀ : ℝ, affineLineParam p₀ v t₀ = 0
  · rcases spacelike_pos_coneInversion_affineLineParam hv hI hcone with ⟨hsp_inv, hcone_inv, hstat⟩
    refine ⟨hsp_inv, hcone_inv, hstat, Or.inl ⟨horig, ?_⟩⟩
    rcases horig with ⟨t₀, ht₀⟩
    have hp₀ : p₀ = -(t₀ • v) := eq_neg_of_add_eq_zero_left (by simpa using ht₀)
    have hs_pos : 0 < Real.sqrt (lorentzPlaneQuad v) := Real.sqrt_pos.mpr hv
    let u₀ : ℝ × ℝ := (Real.sqrt (lorentzPlaneQuad v))⁻¹ • v
    have hu₀_q : lorentzPlaneQuad u₀ = 1 := by
      rw [lorentzPlaneQuad_smul, inv_pow, Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne']
    refine ⟨u₀, hu₀_q, mem_posLorentzCone_iff.mpr (by linarith), fun t ht ↦ ?_⟩
    have htt₀ : t - t₀ ≠ 0 := fun h0 ↦ by
      have hpos := mem_posLorentzCone_iff.mp (hcone ht)
      rw [sub_eq_zero.mp h0, ht₀, lorentzPlaneQuad_apply] at hpos; norm_num at hpos
    let a := (t - t₀) * Real.sqrt (lorentzPlaneQuad v)
    have ha : a ≠ 0 := mul_ne_zero htt₀ hs_pos.ne'
    have hγ_eq : affineLineParam p₀ v t = a • u₀ := by
      dsimp [a, u₀]; rw [affineLineParam_apply, hp₀, smul_smul, mul_assoc,
        mul_inv_cancel₀ hs_pos.ne', mul_one]; ext <;> simp <;> ring
    refine ⟨a⁻¹, inv_ne_zero ha, ?_⟩
    rw [hγ_eq, coneInversion_apply, lorentzPlaneQuad_smul, hu₀_q, mul_one, smul_smul]
    congr 1; field_simp [ha]
  · push Not at horig
    rcases exists_isometry_smul_coneInversion_affineLineParam_posLorentzCone_of_ne_zero hv hI hconn
      hne hcone horig with ⟨hsp_inv, hcone_inv, hstat_inv, hmod⟩
    exact ⟨hsp_inv, hcone_inv, hstat_inv, Or.inr ⟨horig, hmod⟩⟩

/-- Genuine-carrier counterexample: the origin-crossing spacelike straight line ray
$\gamma(t) = (t, 0)$ on $(0, \infty)$ maps under `coneInversion` to $t \mapsto (t^{-1}, 0)$ in
$\mathcal{C}^+$, which is $(-2)$-stationary yet not congruent to `inverseSpacelikeLinePosModel`. -/
theorem counterexample_coneInversion_origin_spacelike_line :
    let γ : ℝ → ℝ × ℝ := affineLineParam 0 (1, 0)
    IsSpacelikeCurveOn (Ioi 0) γ ∧ MapsTo γ (Ioi 0) posLorentzCone ∧
      IsAlphaStationaryOn (-2) (Ioi 0) (coneInversion ∘ γ) ∧
      MapsTo (coneInversion ∘ γ) (Ioi 0) posLorentzCone ∧
      ¬ ∃ (L : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) (r : ℝ) (φ : ℝ → ℝ),
        TauCeti.BilinForm.IsIsometry lorentzPlaneBilin L.toLinearMap ∧
        0 < r ∧ ContDiffOn ℝ 2 φ (Ioi 0) ∧ MapsTo φ (Ioi 0) {s | s ≠ 0} ∧
        (∀ t ∈ Ioi (0 : ℝ), deriv φ t ≠ 0) ∧
        ∀ t ∈ Ioi (0 : ℝ), coneInversion (γ t) = r • L (inverseSpacelikeLinePosModel (φ t)) := by
  dsimp only
  have hv : 0 < lorentzPlaneQuad ((1 : ℝ), (0 : ℝ)) := by rw [lorentzPlaneQuad_apply]; norm_num
  have hcone : MapsTo (affineLineParam 0 (1, 0)) (Ioi 0) posLorentzCone := fun t (ht : 0 < t) ↦ by
    rw [mem_posLorentzCone_iff, affineLineParam_apply, zero_add, lorentzPlaneQuad_smul,
      lorentzPlaneQuad_apply]; nlinarith [sq_pos_of_pos ht]
  rcases spacelike_pos_coneInversion_affineLineParam hv isOpen_Ioi hcone with ⟨_, hcone_i, hstat_i⟩
  refine ⟨isSpacelikeCurveOn_affineLineParam (Ioi 0) 0 hv, hcone, hstat_i, hcone_i, ?_⟩
  rintro ⟨L, r, φ, _, hr, hφ, hmaps, hdφ, heq⟩
  have hγ_inv : ∀ t : ℝ, t ≠ 0 → coneInversion (affineLineParam 0 (1, 0) t) = (t⁻¹, 0) :=
    fun t ht ↦ by
      rw [coneInversion_apply, affineLineParam_apply, zero_add, lorentzPlaneQuad_apply]
      ext
      · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; field_simp [ht]; ring
      · simp only [Prod.smul_snd, smul_eq_mul, mul_zero]
  have hrel : r • L (inverseSpacelikeLinePosModel (φ 1)) =
      r • L ((2 : ℝ) • inverseSpacelikeLinePosModel (φ 2)) := by
    rw [L.map_smul, smul_comm r (2 : ℝ), ← heq 1 one_pos, ← heq 2 two_pos,
      hγ_inv 1 one_ne_zero, hγ_inv 2 two_ne_zero]; ext <;> norm_num
  have hM := L.injective (smul_right_injective _ hr.ne' hrel)
  have hdet : Real.sinh (φ 1) * Real.sinh (φ 2) * Real.sinh (φ 2 - φ 1) = 0 := by
    have h1 := congrArg Prod.fst hM; have h2 := congrArg Prod.snd hM
    simp only [inverseSpacelikeLinePosModel_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      at h1 h2
    rw [Real.sinh_sub]
    linear_combination Real.sinh (φ 2) * Real.cosh (φ 2) * h2 - Real.sinh (φ 2) ^ 2 * h1
  have hs1 : Real.sinh (φ 1) ≠ 0 := mt Real.sinh_eq_zero.mp (hmaps (x := 1) one_pos)
  have hs2 : Real.sinh (φ 2) ≠ 0 := mt Real.sinh_eq_zero.mp (hmaps (x := 2) two_pos)
  have hφ_eq : φ 1 = φ 2 := (sub_eq_zero.mp (Real.sinh_eq_zero.mp
    ((mul_eq_zero.mp hdet).resolve_left (mul_ne_zero hs1 hs2)))).symm
  rcases exists_deriv_eq_zero one_lt_two
    (hφ.continuousOn.mono fun x hx ↦ mem_Ioi.mpr (by linarith [hx.1])) hφ_eq with ⟨x₀, hx₀, hx₀0⟩
  exact hdφ x₀ (mem_Ioi.mpr (by linarith [hx₀.1])) hx₀0

end InverseSpacelikeLines

/-! ### Literal Piecewise Mixed-Causal-Character Curve at $\alpha = -2$ -/

section MixedCausalNegTwoLiteral

/-- Literal continuous piecewise curve at $\alpha = -2$ joining `spacelikeNegModel (-2) 0` on
$(-\infty, 0)$ and `timelikePosModel (-2) 0` on $(0, \infty)$ across $(2^{-2/3}, 2^{-2/3})$. -/
def mixedCausalNegTwoLit (s : ℝ) : ℝ × ℝ :=
  if s < 0 then spacelikeNegModel (-2) 0 (-Real.log (-s))
  else if s = 0 then (2 ^ (-(2 : ℝ) / 3), 2 ^ (-(2 : ℝ) / 3))
  else timelikePosModel (-2) 0 (-Real.log s)

theorem mixedCausalNegTwoLit_def : mixedCausalNegTwoLit = fun s ↦
    if s < 0 then spacelikeNegModel (-2) 0 (-Real.log (-s))
    else if s = 0 then (2 ^ (-(2 : ℝ) / 3), 2 ^ (-(2 : ℝ) / 3))
    else timelikePosModel (-2) 0 (-Real.log s) := by rfl

theorem mixedCausalNegTwoLit_of_lt_zero {s : ℝ} (hs : s < 0) :
    mixedCausalNegTwoLit s = spacelikeNegModel (-2) 0 (-Real.log (-s)) := by
  rw [mixedCausalNegTwoLit_def]; dsimp only; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h)]

@[simp] theorem mixedCausalNegTwoLit_zero :
    mixedCausalNegTwoLit 0 = (2 ^ (-(2 : ℝ) / 3), 2 ^ (-(2 : ℝ) / 3)) := by
  simp [mixedCausalNegTwoLit_def]

theorem mixedCausalNegTwoLit_of_gt_zero {s : ℝ} (hs : 0 < s) :
    mixedCausalNegTwoLit s = timelikePosModel (-2) 0 (-Real.log s) := by
  rw [mixedCausalNegTwoLit_def]; dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hs.le)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hs.ne')]

theorem mixedCausalNegTwoLit_zero_mem_lightlikeCone : mixedCausalNegTwoLit 0 ∈ lightlikeCone := by
  simp

private theorem tendsto_neg_log_nhdsGT_zero : Tendsto (fun s : ℝ ↦ -Real.log s) (𝓝[>] 0) atTop :=
  tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero

private theorem tendsto_neg_log_neg_nhdsLT_zero :
    Tendsto (fun s : ℝ ↦ -Real.log (-s)) (𝓝[<] 0) atTop :=
  tendsto_neg_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using ((continuous_neg : Continuous (fun s : ℝ ↦ -s)).continuousAt
        (x := 0)).tendsto.mono_left nhdsWithin_le_nhds,
     eventually_nhdsWithin_of_forall fun (s : ℝ) (hs : s < 0) ↦ neg_pos.mpr hs⟩)

private theorem contDiffOn_neg_log : ContDiffOn ℝ 2 (fun s : ℝ ↦ -Real.log s) (Ioi 0) :=
  have hsub : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun _ hs ↦ ne_of_gt hs
  (Real.contDiffOn_log.mono hsub).neg

private theorem contDiffOn_neg_log_neg : ContDiffOn ℝ 2 (fun s : ℝ ↦ -Real.log (-s)) (Iio 0) :=
  contDiffOn_neg_log.comp contDiff_id.neg.contDiffOn fun (s : ℝ) (hs : s < 0) ↦ neg_pos.mpr hs

private theorem hasDerivAt_neg_log {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun u : ℝ ↦ -Real.log u) (-s⁻¹) s := (Real.hasDerivAt_log hs.ne').fun_neg

private theorem hasDerivAt_neg_log_neg {s : ℝ} (hs : s < 0) :
    HasDerivAt (fun u : ℝ ↦ -Real.log (-u)) (-s⁻¹) s :=
  (((hasDerivAt_neg s).log (neg_pos.mpr hs).ne').fun_neg).congr_deriv (by field_simp [hs.ne])

/-- Global continuity of `mixedCausalNegTwoLit` on $\mathbb{R}$. -/
theorem continuous_mixedCausalNegTwoLit : Continuous mixedCausalNegTwoLit := by
  rw [continuous_iff_continuousAt]; intro s
  have hexp_eq : ((-2 : ℝ) / (1 - -2)) = -(2 : ℝ) / 3 := by ring
  have hsp_cont : Continuous (spacelikeNegModel (-2) 0) :=
    (contDiffOn_univ.mp (isSpacelikeCurveOn_iff.mp
      (isSpacelikeCurveOn_spacelikeNegModel (Or.inl (by norm_num)))).1).continuous
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · refine (hsp_cont.continuousAt.comp ((Real.continuousAt_log (neg_pos.mpr hs).ne').comp
      continuous_neg.continuousAt).neg).congr ?_
    filter_upwards [isOpen_Iio.mem_nhds hs] with u hu
    exact (mixedCausalNegTwoLit_of_lt_zero hu).symm
  · have huniv : (univ : Set ℝ) = Iio (0 : ℝ) ∪ ({(0 : ℝ)} ∪ Ioi (0 : ℝ)) := by
      ext x; simp only [mem_univ, mem_union, mem_Iio, mem_singleton_iff, mem_Ioi, true_iff]
      exact lt_trichotomy x 0
    rw [ContinuousAt, ← nhdsWithin_univ, huniv, nhdsWithin_union, nhdsWithin_union,
      nhdsWithin_singleton, tendsto_sup, tendsto_sup]
    refine ⟨?_, tendsto_pure_nhds mixedCausalNegTwoLit 0, ?_⟩
    · have hlim := (tendsto_spacelikeNegModel_atTop_of_lt_one (by norm_num : (-2 : ℝ) < 1)).2.comp
        tendsto_neg_log_neg_nhdsLT_zero
      rw [hexp_eq, ← mixedCausalNegTwoLit_zero] at hlim
      exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with u (hu : u < 0) using
        (mixedCausalNegTwoLit_of_lt_zero hu).symm)
    · have hlim := (tendsto_timelikePosModel_atTop_of_lt_one (by norm_num : (-2 : ℝ) < 1)).2.comp
        tendsto_neg_log_nhdsGT_zero
      rw [hexp_eq, ← mixedCausalNegTwoLit_zero] at hlim
      exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u) using
        (mixedCausalNegTwoLit_of_gt_zero hu).symm)
  · have htl_cont : Continuous (timelikePosModel (-2) 0) := by
      rw [← coneSymmetry_comp_spacelikeNegModel]
      exact coneSymmetry.toLinearMap.toContinuousLinearMap.continuous.comp hsp_cont
    refine (htl_cont.continuousAt.comp (Real.continuousAt_log hs.ne').neg).congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds hs] with u hu
    exact (mixedCausalNegTwoLit_of_gt_zero hu).symm

theorem isSpacelikeCurveOn_mixedCausalNegTwoLit_Iio :
    IsSpacelikeCurveOn (Iio 0) mixedCausalNegTwoLit :=
  isSpacelikeCurveOn_congr isOpen_Iio
    ((isSpacelikeCurveOn_spacelikeNegModel (Or.inl (by norm_num))).comp isOpen_univ isOpen_Iio
      contDiffOn_neg_log_neg (mapsTo_univ _ _) fun _ hs ↦ by
        rw [(hasDerivAt_neg_log_neg hs).deriv]; exact neg_ne_zero.mpr (inv_ne_zero hs.ne))
    fun _ hs ↦ (mixedCausalNegTwoLit_of_lt_zero hs).symm

theorem mapsTo_mixedCausalNegTwoLit_Iio_negLorentzCone :
    MapsTo mixedCausalNegTwoLit (Iio 0) negLorentzCone := fun _ hs ↦ by
  rw [mixedCausalNegTwoLit_of_lt_zero hs]
  exact mapsTo_spacelikeNegModel_negLorentzCone (-2) 0 trivial

theorem isAlphaStationaryOn_mixedCausalNegTwoLit_Iio :
    IsAlphaStationaryOn (-2) (Iio 0) mixedCausalNegTwoLit :=
  isAlphaStationaryOn_congr isOpen_Iio
    ((isAlphaStationaryOn_spacelikeNegModel (Or.inl (by norm_num))).comp isOpen_univ isOpen_Iio
      contDiffOn_neg_log_neg (mapsTo_univ _ _) fun _ hs ↦ by
        rw [(hasDerivAt_neg_log_neg hs).deriv]; exact neg_ne_zero.mpr (inv_ne_zero hs.ne))
    fun _ hs ↦ (mixedCausalNegTwoLit_of_lt_zero hs).symm

theorem isTimelikeCurveOn_mixedCausalNegTwoLit_Ioi :
    IsTimelikeCurveOn (Ioi 0) mixedCausalNegTwoLit :=
  isTimelikeCurveOn_congr isOpen_Ioi
    ((isTimelikeCurveOn_timelikePosModel (Or.inl (by norm_num))).comp isOpen_univ isOpen_Ioi
      contDiffOn_neg_log (mapsTo_univ _ _) fun _ hs ↦ by
        rw [(hasDerivAt_neg_log hs).deriv]; exact neg_ne_zero.mpr (inv_ne_zero hs.ne'))
    fun _ hs ↦ (mixedCausalNegTwoLit_of_gt_zero hs).symm

theorem mapsTo_mixedCausalNegTwoLit_Ioi_posLorentzCone :
    MapsTo mixedCausalNegTwoLit (Ioi 0) posLorentzCone := fun _ hs ↦ by
  rw [mixedCausalNegTwoLit_of_gt_zero hs]
  exact mapsTo_timelikePosModel_posLorentzCone (-2) 0 trivial

theorem isAlphaStationaryOn_mixedCausalNegTwoLit_Ioi :
    IsAlphaStationaryOn (-2) (Ioi 0) mixedCausalNegTwoLit :=
  isAlphaStationaryOn_congr isOpen_Ioi
    ((isAlphaStationaryOn_timelikePosModel (Or.inl (by norm_num))).comp isOpen_univ isOpen_Ioi
      contDiffOn_neg_log (mapsTo_univ _ _) fun _ hs ↦ by
        rw [(hasDerivAt_neg_log hs).deriv]; exact neg_ne_zero.mpr (inv_ne_zero hs.ne'))
    fun _ hs ↦ (mixedCausalNegTwoLit_of_gt_zero hs).symm

/-- As $s \to 0^-$, the slope of `mixedCausalNegTwoLit` tends to $-1$ (orthogonal to $y = x$). -/
theorem tendsto_slope_mixedCausalNegTwoLit_nhdsLT_zero :
    Tendsto (fun s ↦ (deriv mixedCausalNegTwoLit s).2 / (deriv mixedCausalNegTwoLit s).1)
      (𝓝[<] 0) (𝓝 (-1)) := by
  have hc2 := (isSpacelikeCurveOn_iff.mp (isSpacelikeCurveOn_spacelikeNegModel
    (c := 0) (Or.inl (by norm_num : (-2 : ℝ) ≠ 1)))).1
  refine ((tendsto_slope_spacelikeNegModel_of_neg (c := 0) (by norm_num : (-2 : ℝ) < 0)).1.comp
    tendsto_neg_log_neg_nhdsLT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
  have hev : mixedCausalNegTwoLit =ᶠ[𝓝 s] fun u ↦ spacelikeNegModel (-2) 0 (-Real.log (-u)) := by
    filter_upwards [isOpen_Iio.mem_nhds hs] with u hu using mixedCausalNegTwoLit_of_lt_zero hu
  have hd_eq : deriv mixedCausalNegTwoLit s =
      (-s⁻¹) • deriv (spacelikeNegModel (-2) 0) (-Real.log (-s)) :=
    (hev.hasDerivAt_iff.mpr ((differentiableAt_of_contDiffOn_two isOpen_univ hc2
      trivial).hasDerivAt.scomp s (hasDerivAt_neg_log_neg hs))).deriv
  dsimp only [Function.comp_apply]
  rw [hd_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ (neg_ne_zero.mpr (inv_ne_zero hs.ne))]

/-- As $s \to 0^+$, the slope of `mixedCausalNegTwoLit` tends to $-1$ (orthogonal to $y = x$). -/
theorem tendsto_slope_mixedCausalNegTwoLit_nhdsGT_zero :
    Tendsto (fun s ↦ (deriv mixedCausalNegTwoLit s).2 / (deriv mixedCausalNegTwoLit s).1)
      (𝓝[>] 0) (𝓝 (-1)) := by
  have hc2 := (isTimelikeCurveOn_iff.mp (isTimelikeCurveOn_timelikePosModel
    (c := 0) (Or.inl (by norm_num : (-2 : ℝ) ≠ 1)))).1
  refine ((tendsto_slope_timelikePosModel_of_neg (c := 0) (by norm_num : (-2 : ℝ) < 0)).1.comp
    tendsto_neg_log_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have hev : mixedCausalNegTwoLit =ᶠ[𝓝 s] fun u ↦ timelikePosModel (-2) 0 (-Real.log u) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with u hu using mixedCausalNegTwoLit_of_gt_zero hu
  have hd_eq : deriv mixedCausalNegTwoLit s =
      (-s⁻¹) • deriv (timelikePosModel (-2) 0) (-Real.log s) :=
    (hev.hasDerivAt_iff.mpr ((differentiableAt_of_contDiffOn_two isOpen_univ hc2
      trivial).hasDerivAt.scomp s (hasDerivAt_neg_log hs))).deriv
  dsimp only [Function.comp_apply]
  rw [hd_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ (neg_ne_zero.mpr (inv_ne_zero hs.ne'))]

end MixedCausalNegTwoLiteral

/-! ### Globally $C^2$ Four-Quadrant Closed Curve at $\alpha = -2$ -/

section ClosedMixedCausalNegTwo

private def closedNullRadius (θ : ℝ) : ℝ :=
  (2 / (|Real.cos θ| ^ (3 : ℕ) + |Real.sin θ| ^ (3 : ℕ))) ^ ((1 : ℝ) / 3)

private theorem abs_cos_pow_three_add_abs_sin_pow_three_pos (θ : ℝ) :
    0 < |Real.cos θ| ^ (3 : ℕ) + |Real.sin θ| ^ (3 : ℕ) := by
  by_contra hle; push Not at hle
  have hc0 : |Real.cos θ| ^ (3 : ℕ) = 0 :=
    le_antisymm (by linarith [pow_nonneg (abs_nonneg (Real.sin θ)) 3]) (by positivity)
  have hs0 : |Real.sin θ| ^ (3 : ℕ) = 0 :=
    le_antisymm (by linarith [pow_nonneg (abs_nonneg (Real.cos θ)) 3]) (by positivity)
  have h1 := Real.cos_sq_add_sin_sq θ
  rw [abs_eq_zero.mp (eq_zero_of_pow_eq_zero hc0), abs_eq_zero.mp (eq_zero_of_pow_eq_zero hs0)]
    at h1
  norm_num at h1

private theorem closedNullRadius_pos (θ : ℝ) : 0 < closedNullRadius θ :=
  Real.rpow_pos_of_pos (div_pos two_pos (abs_cos_pow_three_add_abs_sin_pow_three_pos θ)) _

private theorem closedNullRadius_pow_three (θ : ℝ) :
    closedNullRadius θ ^ (3 : ℕ) = 2 / (|Real.cos θ| ^ (3 : ℕ) + |Real.sin θ| ^ (3 : ℕ)) := by
  dsimp [closedNullRadius]
  have hpos := div_pos two_pos (abs_cos_pow_three_add_abs_sin_pow_three_pos θ)
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hpos.le,
    show (1 : ℝ) / 3 * (3 : ℕ) = 1 by norm_num, Real.rpow_one]

/-- Globally $C^2$, $2\pi$-periodic four-quadrant closed curve at $\alpha = -2$ with mixed causal
character satisfying $|x + y|^3 + |x - y|^3 = 2$. -/
def closedMixedCausalNegTwo (θ : ℝ) : ℝ × ℝ :=
  let r := (2 / (|Real.cos θ| ^ (3 : ℕ) + |Real.sin θ| ^ (3 : ℕ))) ^ ((1 : ℝ) / 3)
  ((r * Real.cos θ + r * Real.sin θ) / 2, (r * Real.cos θ - r * Real.sin θ) / 2)

theorem closedMixedCausalNegTwo_def : closedMixedCausalNegTwo = fun θ ↦
    let r := (2 / (|Real.cos θ| ^ (3 : ℕ) + |Real.sin θ| ^ (3 : ℕ))) ^ ((1 : ℝ) / 3)
    ((r * Real.cos θ + r * Real.sin θ) / 2, (r * Real.cos θ - r * Real.sin θ) / 2) := by rfl

@[simp, grind =] theorem closedMixedCausalNegTwo_apply (θ : ℝ) :
    closedMixedCausalNegTwo θ =
      (((2 / (|Real.cos θ| ^ (3 : ℕ) + |Real.sin θ| ^ (3 : ℕ))) ^ ((1 : ℝ) / 3) * Real.cos θ +
          (2 / (|Real.cos θ| ^ (3 : ℕ) + |Real.sin θ| ^ (3 : ℕ))) ^ ((1 : ℝ) / 3) * Real.sin θ) / 2,
        ((2 / (|Real.cos θ| ^ (3 : ℕ) + |Real.sin θ| ^ (3 : ℕ))) ^ ((1 : ℝ) / 3) * Real.cos θ -
          (2 / (|Real.cos θ| ^ (3 : ℕ) + |Real.sin θ| ^ (3 : ℕ))) ^ ((1 : ℝ) / 3) * Real.sin θ) /
          2) := by rfl

private theorem closedMixedCausalNegTwo_eq_radius (θ : ℝ) :
    closedMixedCausalNegTwo θ =
      ((closedNullRadius θ * Real.cos θ + closedNullRadius θ * Real.sin θ) / 2,
        (closedNullRadius θ * Real.cos θ - closedNullRadius θ * Real.sin θ) / 2) := by rfl

theorem periodic_closedMixedCausalNegTwo :
    Function.Periodic closedMixedCausalNegTwo (2 * Real.pi) := fun θ ↦ by
  simp [closedMixedCausalNegTwo_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem closedMixedCausalNegTwo_neg (θ : ℝ) :
    closedMixedCausalNegTwo (-θ) = coneSymmetry (closedMixedCausalNegTwo θ) := by
  have hr : closedNullRadius (-θ) = closedNullRadius θ := by simp [closedNullRadius]
  ext <;> simp only [closedMixedCausalNegTwo_eq_radius, hr, Real.cos_neg, Real.sin_neg,
    coneSymmetry_apply] <;> ring

theorem closedMixedCausalNegTwo_pi_div_two_sub (θ : ℝ) :
    closedMixedCausalNegTwo (Real.pi / 2 - θ) = reflectY (closedMixedCausalNegTwo θ) := by
  have hr : closedNullRadius (Real.pi / 2 - θ) = closedNullRadius θ := by
    dsimp [closedNullRadius]; rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, add_comm]
  ext <;> simp only [closedMixedCausalNegTwo_eq_radius, hr, Real.cos_pi_div_two_sub,
    Real.sin_pi_div_two_sub, reflectY_apply] <;> ring

theorem closedMixedCausalNegTwo_three_pi_div_two_sub (θ : ℝ) :
    closedMixedCausalNegTwo (3 * Real.pi / 2 - θ) = reflectX (closedMixedCausalNegTwo θ) := by
  have hcos : Real.cos (3 * Real.pi / 2 - θ) = -Real.sin θ := by
    rw [show 3 * Real.pi / 2 - θ = (Real.pi / 2 - θ) + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two_sub]
  have hsin : Real.sin (3 * Real.pi / 2 - θ) = -Real.cos θ := by
    rw [show 3 * Real.pi / 2 - θ = (Real.pi / 2 - θ) + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two_sub]
  have hr : closedNullRadius (3 * Real.pi / 2 - θ) = closedNullRadius θ := by
    dsimp [closedNullRadius]; rw [hcos, hsin, abs_neg, abs_neg, add_comm]
  ext <;> simp only [closedMixedCausalNegTwo_eq_radius, hr, hcos, hsin, reflectX_apply] <;> ring

theorem closedMixedCausalNegTwo_add_pi (θ : ℝ) :
    closedMixedCausalNegTwo (θ + Real.pi) = -closedMixedCausalNegTwo θ := by
  have hr : closedNullRadius (θ + Real.pi) = closedNullRadius θ := by
    dsimp [closedNullRadius]; rw [Real.cos_add_pi, Real.sin_add_pi, abs_neg, abs_neg]
  ext <;> simp only [closedMixedCausalNegTwo_eq_radius, hr, Real.cos_add_pi, Real.sin_add_pi,
    Prod.fst_neg, Prod.snd_neg] <;> ring

/-- `closedMixedCausalNegTwo` is globally $C^2$ on $\mathbb{R}$. -/
theorem contDiff_closedMixedCausalNegTwo : ContDiff ℝ 2 closedMixedCausalNegTwo := by
  have habs3 : ContDiff ℝ 2 (fun x : ℝ ↦ |x| ^ (3 : ℕ)) := by
    rw [show (fun x : ℝ ↦ |x| ^ (3 : ℕ)) = fun x : ℝ ↦ |x| ^ (3 : ℝ) from
      funext fun x ↦ (Real.rpow_natCast |x| 3).symm]
    exact contDiff_two_abs_rpow (by norm_num)
  have hD : ContDiff ℝ 2 (fun θ : ℝ ↦ |Real.cos θ| ^ (3 : ℕ) + |Real.sin θ| ^ (3 : ℕ)) :=
    (habs3.comp Real.contDiff_cos).add (habs3.comp Real.contDiff_sin)
  have hquot : ContDiff ℝ 2 (fun θ : ℝ ↦ 2 / (|Real.cos θ| ^ (3 : ℕ) + |Real.sin θ| ^ (3 : ℕ))) :=
    contDiff_const.div hD fun θ ↦ (abs_cos_pow_three_add_abs_sin_pow_three_pos θ).ne'
  have hlog : ContDiff ℝ 2
      (fun θ : ℝ ↦ Real.log (2 / (|Real.cos θ| ^ (3 : ℕ) + |Real.sin θ| ^ (3 : ℕ)))) :=
    contDiffOn_univ.mp (Real.contDiffOn_log.comp hquot.contDiffOn fun θ _ ↦
      (div_pos two_pos (abs_cos_pow_three_add_abs_sin_pow_three_pos θ)).ne')
  have hr : ContDiff ℝ 2 closedNullRadius := by
    rw [show closedNullRadius = fun θ ↦ Real.exp
        (Real.log (2 / (|Real.cos θ| ^ (3 : ℕ) + |Real.sin θ| ^ (3 : ℕ))) * ((1 : ℝ) / 3)) from
      funext fun θ ↦ Real.rpow_def_of_pos
        (div_pos two_pos (abs_cos_pow_three_add_abs_sin_pow_three_pos θ)) _]
    exact Real.contDiff_exp.comp (hlog.mul contDiff_const)
  rw [funext closedMixedCausalNegTwo_eq_radius]
  exact (((hr.mul Real.contDiff_cos).add (hr.mul Real.contDiff_sin)).div_const 2).prodMk
    (((hr.mul Real.contDiff_cos).sub (hr.mul Real.contDiff_sin)).div_const 2)

theorem null_cubic_closedMixedCausalNegTwo (θ : ℝ) :
    |(closedMixedCausalNegTwo θ).1 + (closedMixedCausalNegTwo θ).2| ^ (3 : ℕ) +
      |(closedMixedCausalNegTwo θ).1 - (closedMixedCausalNegTwo θ).2| ^ (3 : ℕ) = 2 := by
  have hsum : (closedMixedCausalNegTwo θ).1 + (closedMixedCausalNegTwo θ).2 =
      closedNullRadius θ * Real.cos θ := by rw [closedMixedCausalNegTwo_eq_radius]; ring
  have hdiff : (closedMixedCausalNegTwo θ).1 - (closedMixedCausalNegTwo θ).2 =
      closedNullRadius θ * Real.sin θ := by rw [closedMixedCausalNegTwo_eq_radius]; ring
  rw [hsum, hdiff, abs_mul, abs_mul, abs_of_pos (closedNullRadius_pos θ), mul_pow, mul_pow,
    ← mul_add, closedNullRadius_pow_three,
    div_mul_cancel₀ _ (abs_cos_pow_three_add_abs_sin_pow_three_pos θ).ne']

private theorem two_rpow_one_third_div_two :
    (2 : ℝ) ^ ((1 : ℝ) / 3) / 2 = 2 ^ (-(2 : ℝ) / 3) := by
  rw [div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add two_pos]
  congr 1; ring

theorem closedMixedCausalNegTwo_lightlike_crossings :
    closedMixedCausalNegTwo 0 = (2 ^ (-(2 : ℝ) / 3), 2 ^ (-(2 : ℝ) / 3)) ∧
      closedMixedCausalNegTwo 0 ∈ lightlikeCone ∧
      closedMixedCausalNegTwo (Real.pi / 2) = (2 ^ (-(2 : ℝ) / 3), -2 ^ (-(2 : ℝ) / 3)) ∧
      closedMixedCausalNegTwo (Real.pi / 2) ∈ lightlikeCone ∧
      closedMixedCausalNegTwo Real.pi = (-2 ^ (-(2 : ℝ) / 3), -2 ^ (-(2 : ℝ) / 3)) ∧
      closedMixedCausalNegTwo Real.pi ∈ lightlikeCone ∧
      closedMixedCausalNegTwo (3 * Real.pi / 2) = (-2 ^ (-(2 : ℝ) / 3), 2 ^ (-(2 : ℝ) / 3)) ∧
      closedMixedCausalNegTwo (3 * Real.pi / 2) ∈ lightlikeCone := by
  have h0 : closedMixedCausalNegTwo 0 = (2 ^ (-(2 : ℝ) / 3), 2 ^ (-(2 : ℝ) / 3)) := by
    rw [closedMixedCausalNegTwo_eq_radius, show closedNullRadius 0 = 2 ^ ((1 : ℝ) / 3) by
      dsimp [closedNullRadius]; norm_num, Real.cos_zero, Real.sin_zero, mul_one, mul_zero,
      add_zero, sub_zero, two_rpow_one_third_div_two]
  have hp2 : closedMixedCausalNegTwo (Real.pi / 2) =
      (2 ^ (-(2 : ℝ) / 3), -2 ^ (-(2 : ℝ) / 3)) := by
    have h := closedMixedCausalNegTwo_pi_div_two_sub 0
    rw [sub_zero, h0, reflectY_apply] at h; exact h
  have hpi : closedMixedCausalNegTwo Real.pi = (-2 ^ (-(2 : ℝ) / 3), -2 ^ (-(2 : ℝ) / 3)) := by
    have h := closedMixedCausalNegTwo_add_pi 0
    rw [zero_add, h0] at h; exact h
  have h3p2 : closedMixedCausalNegTwo (3 * Real.pi / 2) =
      (-2 ^ (-(2 : ℝ) / 3), 2 ^ (-(2 : ℝ) / 3)) := by
    have h := closedMixedCausalNegTwo_three_pi_div_two_sub 0
    rw [sub_zero, h0, reflectX_apply] at h; exact h
  exact ⟨h0, by rw [mem_lightlikeCone_iff, h0, lorentzPlaneQuad_apply]; ring,
    hp2, by rw [mem_lightlikeCone_iff, hp2, lorentzPlaneQuad_apply]; ring,
    hpi, by rw [mem_lightlikeCone_iff, hpi, lorentzPlaneQuad_apply]; ring,
    h3p2, by rw [mem_lightlikeCone_iff, h3p2, lorentzPlaneQuad_apply]; ring⟩

theorem deriv_closedMixedCausalNegTwo_zero :
    deriv closedMixedCausalNegTwo 0 = (2 ^ (-(2 : ℝ) / 3), -2 ^ (-(2 : ℝ) / 3)) := by
  have habs3_d : ∀ x : ℝ, HasDerivAt (fun u : ℝ ↦ |u| ^ (3 : ℕ)) (3 * x * |x|) x := fun x ↦ by
    rw [show (fun u : ℝ ↦ |u| ^ (3 : ℕ)) = fun u : ℝ ↦ |u| ^ (3 : ℝ) from
      funext fun u ↦ (Real.rpow_natCast |u| 3).symm]
    exact (hasDerivAt_abs_rpow (by norm_num : (1 : ℝ) < 3) x).congr_deriv
      (by rw [show (3 : ℝ) - 2 = 1 by ring, Real.rpow_one])
  have hD0 : HasDerivAt (fun θ : ℝ ↦ |Real.cos θ| ^ (3 : ℕ) + |Real.sin θ| ^ (3 : ℕ)) 0 0 :=
    (((habs3_d (Real.cos 0)).comp 0 (Real.hasDerivAt_cos 0)).add
      ((habs3_d (Real.sin 0)).comp 0 (Real.hasDerivAt_sin 0))).congr_deriv (by simp)
  have hq0 : HasDerivAt (fun θ : ℝ ↦ 2 / (|Real.cos θ| ^ (3 : ℕ) + |Real.sin θ| ^ (3 : ℕ))) 0 0 :=
    ((hasDerivAt_const (0 : ℝ) (2 : ℝ)).div hD0 (by simp)).congr_deriv (by simp)
  have hr0 : HasDerivAt closedNullRadius 0 0 :=
    (hq0.rpow_const (p := (1 : ℝ) / 3) (Or.inl (by simp))).congr_deriv (by simp)
  have hr_val : closedNullRadius 0 = 2 ^ ((1 : ℝ) / 3) := by dsimp [closedNullRadius]; norm_num
  have hu : HasDerivAt (fun θ ↦ closedNullRadius θ * Real.cos θ) 0 0 :=
    (hr0.mul (Real.hasDerivAt_cos 0)).congr_deriv (by simp)
  have hv : HasDerivAt (fun θ ↦ closedNullRadius θ * Real.sin θ) (2 ^ ((1 : ℝ) / 3)) 0 :=
    (hr0.mul (Real.hasDerivAt_sin 0)).congr_deriv (by simp [hr_val])
  rw [funext closedMixedCausalNegTwo_eq_radius]
  exact ((((hu.add hv).div_const 2).prodMk ((hu.sub hv).div_const 2)).congr_deriv
    (by rw [zero_add, zero_sub, neg_div, two_rpow_one_third_div_two])).deriv

theorem closedMixedCausalNegTwo_eq_spacelikeNegModel_of_mem_Ioo_neg_pi_div_two_zero
    {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi / 2) 0) :
    closedMixedCausalNegTwo θ = spacelikeNegModel (-2) 0 (-Real.log (-Real.tan θ) / 2) := by
  have hcos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
  have hsin_neg : Real.sin θ < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt hθ.2 (by linarith [hθ.1, Real.pi_pos])
  have hntan : 0 < -Real.tan θ := by
    rw [Real.tan_eq_sin_div_cos, ← neg_div]; exact div_pos (neg_pos.mpr hsin_neg) hcos
  set s := -Real.log (-Real.tan θ) / 2
  have hexp2s : Real.exp (2 * s) = Real.cos θ / (-Real.sin θ) := by
    dsimp [s]; rw [show 2 * (-Real.log (-Real.tan θ) / 2) = -Real.log (-Real.tan θ) by ring,
      Real.exp_neg, Real.exp_log hntan, Real.tan_eq_sin_div_cos, ← neg_div, inv_div]
  let p := closedMixedCausalNegTwo θ; let q := spacelikeNegModel (-2) 0 s
  have hp_add : p.2 + p.1 = closedNullRadius θ * Real.cos θ := by
    dsimp [p]; rw [closedMixedCausalNegTwo_eq_radius]; ring
  have hp_sub : p.2 - p.1 = closedNullRadius θ * (-Real.sin θ) := by
    dsimp [p]; rw [closedMixedCausalNegTwo_eq_radius]; ring
  have hq_add : q.2 + q.1 = spacelikeNegRho (-2) 0 s * Real.exp s := by
    dsimp [q]; rw [spacelikeNegModel_apply, ← mul_add, Real.cosh_add_sinh]
  have hq_sub : q.2 - q.1 = spacelikeNegRho (-2) 0 s * Real.exp (-s) := by
    dsimp [q]; rw [spacelikeNegModel_apply, ← mul_sub, Real.cosh_sub_sinh]
  have hp_ratio : p.2 + p.1 = Real.exp (2 * s) * (p.2 - p.1) := by
    rw [hp_add, hp_sub, hexp2s]; field_simp [hsin_neg.ne]
  have hq_ratio : q.2 + q.1 = Real.exp (2 * s) * (q.2 - q.1) := by
    rw [hq_add, hq_sub, mul_left_comm, ← Real.exp_add, show 2 * s + -s = s by ring]
  have hp_cube : (p.2 + p.1) ^ (3 : ℕ) + (p.2 - p.1) ^ (3 : ℕ) = 2 := by
    have hc := null_cubic_closedMixedCausalNegTwo θ
    have ha1 : |p.1 + p.2| = p.2 + p.1 := by
      rw [add_comm, abs_of_pos (by rw [hp_add]; exact mul_pos (closedNullRadius_pos θ) hcos)]
    have ha2 : |p.1 - p.2| = p.2 - p.1 := by
      rw [abs_sub_comm, abs_of_pos
        (by rw [hp_sub]; exact mul_pos (closedNullRadius_pos θ) (neg_pos.mpr hsin_neg))]
    dsimp [p] at ha1 ha2 ⊢; rwa [ha1, ha2] at hc
  have hq_cube : (q.2 + q.1) ^ (3 : ℕ) + (q.2 - q.1) ^ (3 : ℕ) = 2 := by
    rw [hq_add, hq_sub, mul_pow, mul_pow, ← mul_add, spacelikeNegRho_apply,
      ite_eq_right_iff.mpr (by norm_num), show ((-2 : ℝ) - 1) * s = -(3 * s) by ring,
      Real.cosh_neg, show (1 : ℝ) / (-2 - 1) = -((1 : ℝ) / 3) by ring,
      ← Real.rpow_natCast _ 3, ← Real.rpow_mul (Real.cosh_pos _).le,
      show -((1 : ℝ) / 3) * (3 : ℕ) = -1 by norm_num, Real.rpow_neg_one,
      ← Real.exp_nat_mul, ← Real.exp_nat_mul, show (3 : ℕ) * s = 3 * s by push_cast; ring,
      show (3 : ℕ) * -s = -(3 * s) by push_cast; ring,
      show Real.exp (3 * s) + Real.exp (-(3 * s)) = 2 * Real.cosh (3 * s) by
        rw [Real.cosh_eq]; ring]
    field_simp [(Real.cosh_pos (3 * s)).ne']
  have hsub_pow : (p.2 - p.1) ^ (3 : ℕ) = (q.2 - q.1) ^ (3 : ℕ) := by
    rw [hp_ratio, mul_pow, ← add_one_mul] at hp_cube
    rw [hq_ratio, mul_pow, ← add_one_mul] at hq_cube
    exact mul_left_cancel₀ (by positivity : Real.exp (2 * s) ^ (3 : ℕ) + 1 ≠ 0)
      (hp_cube.trans hq_cube.symm)
  have hsub_eq : p.2 - p.1 = q.2 - q.1 := (pow_left_inj₀
    (by rw [hp_sub]; exact mul_nonneg (closedNullRadius_pos θ).le (neg_pos.mpr hsin_neg).le)
    (by rw [hq_sub]; exact mul_nonneg (spacelikeNegRho_pos (-2) 0 s).le (Real.exp_pos _).le)
    (by norm_num)).mp hsub_pow
  have hadd_eq : p.2 + p.1 = q.2 + q.1 := by rw [hp_ratio, hq_ratio, hsub_eq]
  exact Prod.ext (by linarith) (by linarith)

theorem closedMixedCausalNegTwo_eq_timelikePosModel_of_mem_Ioo_zero_pi_div_two
    {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    closedMixedCausalNegTwo θ = timelikePosModel (-2) 0 (-Real.log (Real.tan θ) / 2) := by
  have h := congrArg coneSymmetry
    (closedMixedCausalNegTwo_eq_spacelikeNegModel_of_mem_Ioo_neg_pi_div_two_zero (θ := -θ)
      ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
  rw [closedMixedCausalNegTwo_neg, coneSymmetry_coneSymmetry, Real.tan_neg, neg_neg] at h
  rwa [← coneSymmetry_comp_spacelikeNegModel]

theorem closedMixedCausalNegTwo_eq_reflectY_spacelikeNegModel_of_mem_Ioo_pi_div_two_pi
    {θ : ℝ} (hθ : θ ∈ Ioo (Real.pi / 2) Real.pi) :
    closedMixedCausalNegTwo θ =
      reflectY (spacelikeNegModel (-2) 0 (Real.log (-Real.tan θ) / 2)) := by
  have htan : -Real.tan (Real.pi / 2 - θ) = (-Real.tan θ)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub,
      Real.cos_pi_div_two_sub, ← neg_div, ← div_neg, inv_div]
  have h := congrArg reflectY
    (closedMixedCausalNegTwo_eq_spacelikeNegModel_of_mem_Ioo_neg_pi_div_two_zero
      (θ := Real.pi / 2 - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
  rwa [closedMixedCausalNegTwo_pi_div_two_sub, reflectY_reflectY, htan, Real.log_inv, neg_neg] at h

theorem closedMixedCausalNegTwo_eq_reflectX_timelikePosModel_of_mem_Ioo_pi_three_pi_div_two
    {θ : ℝ} (hθ : θ ∈ Ioo Real.pi (3 * Real.pi / 2)) :
    closedMixedCausalNegTwo θ =
      reflectX (timelikePosModel (-2) 0 (Real.log (Real.tan θ) / 2)) := by
  have htan : Real.tan (3 * Real.pi / 2 - θ) = (Real.tan θ)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
      show 3 * Real.pi / 2 - θ = (Real.pi / 2 - θ) + Real.pi by ring,
      Real.sin_add_pi, Real.cos_add_pi, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
      neg_div_neg_eq, inv_div]
  have h := congrArg reflectX
    (closedMixedCausalNegTwo_eq_timelikePosModel_of_mem_Ioo_zero_pi_div_two
      (θ := 3 * Real.pi / 2 - θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩)
  rwa [closedMixedCausalNegTwo_three_pi_div_two_sub, reflectX_reflectX, htan, Real.log_inv,
    neg_neg] at h

theorem isAlphaStationaryOn_closedMixedCausalNegTwo_Ioo_neg_pi_div_two_zero :
    IsSpacelikeCurveOn (Ioo (-Real.pi / 2) 0) closedMixedCausalNegTwo ∧
      MapsTo closedMixedCausalNegTwo (Ioo (-Real.pi / 2) 0) negLorentzCone ∧
      IsAlphaStationaryOn (-2) (Ioo (-Real.pi / 2) 0) closedMixedCausalNegTwo := by
  let φ : ℝ → ℝ := fun θ ↦ -Real.log (-Real.tan θ) / 2
  have hcos : ∀ θ ∈ Ioo (-Real.pi / 2) 0, 0 < Real.cos θ := fun θ hθ ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
  have hsin : ∀ θ ∈ Ioo (-Real.pi / 2) 0, Real.sin θ < 0 := fun θ hθ ↦
    Real.sin_neg_of_neg_of_neg_pi_lt hθ.2 (by linarith [hθ.1, Real.pi_pos])
  have hntan : ∀ θ ∈ Ioo (-Real.pi / 2) 0, 0 < -Real.tan θ := fun θ hθ ↦ by
    rw [Real.tan_eq_sin_div_cos, ← neg_div]; exact div_pos (neg_pos.mpr (hsin θ hθ)) (hcos θ hθ)
  have hntan_c2 : ContDiffOn ℝ 2 (fun θ ↦ -Real.tan θ) (Ioo (-Real.pi / 2) 0) :=
    ((Real.contDiff_sin.contDiffOn.div Real.contDiff_cos.contDiffOn
      fun θ hθ ↦ (hcos θ hθ).ne').neg).congr fun θ _ ↦ by
        simp only [Pi.div_apply, Real.tan_eq_sin_div_cos]
  have hφ : ContDiffOn ℝ 2 φ (Ioo (-Real.pi / 2) 0) :=
    (contDiffOn_neg_log.comp hntan_c2 hntan).div_const 2
  have hdφ : ∀ θ ∈ Ioo (-Real.pi / 2) 0, deriv φ θ ≠ 0 := fun θ hθ ↦ by
    have hdtan : HasDerivAt (fun u ↦ -Real.tan u) (-(1 / Real.cos θ ^ 2)) θ := by
      rw [show (fun u ↦ -Real.tan u) = fun u ↦ -(Real.sin u / Real.cos u) from
        funext fun u ↦ by rw [Real.tan_eq_sin_div_cos]]
      exact (((Real.hasDerivAt_sin θ).fun_div (Real.hasDerivAt_cos θ)
        (hcos θ hθ).ne').fun_neg).congr_deriv
          (by congr 1; linear_combination (Real.cos_sq_add_sin_sq θ) / Real.cos θ ^ 2)
    rw [(((hdtan.log (hntan θ hθ).ne').fun_neg).div_const 2).deriv]
    exact div_ne_zero (neg_ne_zero.mpr (div_ne_zero
      (neg_ne_zero.mpr (one_div_ne_zero (pow_ne_zero 2 (hcos θ hθ).ne')))
      (hntan θ hθ).ne')) two_ne_zero
  have heq : EqOn (spacelikeNegModel (-2) 0 ∘ φ) closedMixedCausalNegTwo (Ioo (-Real.pi / 2) 0) :=
    fun _ hθ ↦ (closedMixedCausalNegTwo_eq_spacelikeNegModel_of_mem_Ioo_neg_pi_div_two_zero hθ).symm
  exact ⟨isSpacelikeCurveOn_congr isOpen_Ioo
      ((isSpacelikeCurveOn_spacelikeNegModel (Or.inl (by norm_num))).comp isOpen_univ isOpen_Ioo
        hφ (mapsTo_univ _ _) hdφ) heq,
    fun _ hθ ↦ by
      rw [closedMixedCausalNegTwo_eq_spacelikeNegModel_of_mem_Ioo_neg_pi_div_two_zero hθ]
      exact mapsTo_spacelikeNegModel_negLorentzCone (-2) 0 trivial,
    isAlphaStationaryOn_congr isOpen_Ioo
      ((isAlphaStationaryOn_spacelikeNegModel (Or.inl (by norm_num))).comp isOpen_univ isOpen_Ioo
        hφ (mapsTo_univ _ _) hdφ) heq⟩

theorem isAlphaStationaryOn_closedMixedCausalNegTwo_Ioo_zero_pi_div_two :
    IsTimelikeCurveOn (Ioo 0 (Real.pi / 2)) closedMixedCausalNegTwo ∧
      MapsTo closedMixedCausalNegTwo (Ioo 0 (Real.pi / 2)) posLorentzCone ∧
      IsAlphaStationaryOn (-2) (Ioo 0 (Real.pi / 2)) closedMixedCausalNegTwo := by
  rcases isAlphaStationaryOn_closedMixedCausalNegTwo_Ioo_neg_pi_div_two_zero with
    ⟨hsp, hcone, hstat⟩
  have hmaps : MapsTo (fun θ : ℝ ↦ -θ) (Ioo 0 (Real.pi / 2)) (Ioo (-Real.pi / 2) 0) :=
    fun _ hθ ↦ ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  rcases transfer_coneSymmetry_neg isOpen_Ioo isOpen_Ioo hmaps
    (fun θ _ ↦ closedMixedCausalNegTwo_neg θ) hsp hstat with ⟨htl, hstat'⟩
  refine ⟨htl, fun θ hθ ↦ ?_, hstat'⟩
  rw [← coneSymmetry_mem_negLorentzCone_iff, ← closedMixedCausalNegTwo_neg]
  exact hcone (hmaps hθ)

theorem isAlphaStationaryOn_closedMixedCausalNegTwo_Ioo_pi_div_two_pi :
    IsSpacelikeCurveOn (Ioo (Real.pi / 2) Real.pi) closedMixedCausalNegTwo ∧
      MapsTo closedMixedCausalNegTwo (Ioo (Real.pi / 2) Real.pi) negLorentzCone ∧
      IsAlphaStationaryOn (-2) (Ioo (Real.pi / 2) Real.pi) closedMixedCausalNegTwo := by
  rcases isAlphaStationaryOn_closedMixedCausalNegTwo_Ioo_neg_pi_div_two_zero with
    ⟨hsp, hcone, hstat⟩
  have hmaps : MapsTo (fun θ ↦ Real.pi / 2 - θ) (Ioo (Real.pi / 2) Real.pi)
      (Ioo (-Real.pi / 2) 0) := fun _ hθ ↦ ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have heq : EqOn ((reflectY.toLinearMap ∘ closedMixedCausalNegTwo) ∘ fun θ ↦ Real.pi / 2 - θ)
      closedMixedCausalNegTwo (Ioo (Real.pi / 2) Real.pi) := fun θ _ ↦ by
    rw [Function.comp_apply, Function.comp_apply, LinearEquiv.coe_coe,
      closedMixedCausalNegTwo_pi_div_two_sub, reflectY_reflectY]
  rcases transfer_isometry_spacelike (φ := fun θ ↦ Real.pi / 2 - θ) isOpen_Ioo isOpen_Ioo
    isIsometry_reflectY (contDiff_const.sub contDiff_id).contDiffOn hmaps
    (fun θ _ ↦ by rw [deriv_const_sub_id]; norm_num) heq hsp hstat with ⟨hsp', hstat'⟩
  refine ⟨hsp', fun θ hθ ↦ ?_, hstat'⟩
  rw [← heq hθ]; simpa only [Function.comp_apply, LinearEquiv.coe_coe, mem_negLorentzCone_iff,
    reflectY_apply, lorentzPlaneQuad_apply, neg_sq] using
      mem_negLorentzCone_iff.mp (hcone (hmaps hθ))

theorem isAlphaStationaryOn_closedMixedCausalNegTwo_Ioo_pi_three_pi_div_two :
    IsTimelikeCurveOn (Ioo Real.pi (3 * Real.pi / 2)) closedMixedCausalNegTwo ∧
      MapsTo closedMixedCausalNegTwo (Ioo Real.pi (3 * Real.pi / 2)) posLorentzCone ∧
      IsAlphaStationaryOn (-2) (Ioo Real.pi (3 * Real.pi / 2)) closedMixedCausalNegTwo := by
  rcases isAlphaStationaryOn_closedMixedCausalNegTwo_Ioo_zero_pi_div_two with ⟨htl, hcone, hstat⟩
  have hmaps : MapsTo (fun θ ↦ 3 * Real.pi / 2 - θ) (Ioo Real.pi (3 * Real.pi / 2))
      (Ioo 0 (Real.pi / 2)) := fun _ hθ ↦ ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have heq : EqOn ((reflectX.toLinearMap ∘ closedMixedCausalNegTwo) ∘ fun θ ↦ 3 * Real.pi / 2 - θ)
      closedMixedCausalNegTwo (Ioo Real.pi (3 * Real.pi / 2)) := fun θ _ ↦ by
    rw [Function.comp_apply, Function.comp_apply, LinearEquiv.coe_coe,
      closedMixedCausalNegTwo_three_pi_div_two_sub, reflectX_reflectX]
  rcases transfer_isometry_timelike (φ := fun θ ↦ 3 * Real.pi / 2 - θ) isOpen_Ioo isOpen_Ioo
    isIsometry_reflectX (contDiff_const.sub contDiff_id).contDiffOn hmaps
    (fun θ _ ↦ by rw [deriv_const_sub_id]; norm_num) heq htl hstat with ⟨htl', hstat'⟩
  refine ⟨htl', fun θ hθ ↦ ?_, hstat'⟩
  rw [← heq hθ]; simpa only [Function.comp_apply, LinearEquiv.coe_coe, mem_posLorentzCone_iff,
    reflectX_apply, lorentzPlaneQuad_apply, neg_sq] using
      mem_posLorentzCone_iff.mp (hcone (hmaps hθ))

end ClosedMixedCausalNegTwo

/-! ### Mixed-Causal-Character Stationary Curve for $\alpha > 0$ -/

section MixedCausalPosCurve

/-- Mixed-causal-character $\alpha$-stationary curve on $(-1, 1)$ for $\alpha > 0$. -/
def mixedCausalPosCurve (α s : ℝ) : ℝ × ℝ :=
  (2 ^ (-α / (α + 1)) * (1 - |s| ^ (α + 1)) ^ (-1 / (α + 1))) • (1 - s, 1 + s)

theorem mixedCausalPosCurve_def (α : ℝ) : mixedCausalPosCurve α = fun s ↦
    (2 ^ (-α / (α + 1)) * (1 - |s| ^ (α + 1)) ^ (-1 / (α + 1))) • (1 - s, 1 + s) := by rfl

@[simp, grind =] theorem mixedCausalPosCurve_apply (α s : ℝ) :
    mixedCausalPosCurve α s =
      (2 ^ (-α / (α + 1)) * (1 - |s| ^ (α + 1)) ^ (-1 / (α + 1))) • (1 - s, 1 + s) := by rfl

theorem mixedCausalPosCurve_neg (α s : ℝ) :
    mixedCausalPosCurve α (-s) = coneSymmetry (mixedCausalPosCurve α s) := by
  ext <;> simp [mixedCausalPosCurve_apply, sub_eq_add_neg, add_comm]

theorem mixedCausalPosCurve_zero {α : ℝ} (hα : 0 < α) :
    mixedCausalPosCurve α 0 = (2 ^ (-α / (α + 1)), 2 ^ (-α / (α + 1))) ∧
      mixedCausalPosCurve α 0 ∈ lightlikeCone := by
  have h0 : mixedCausalPosCurve α 0 = (2 ^ (-α / (α + 1)), 2 ^ (-α / (α + 1))) := by
    rw [mixedCausalPosCurve_apply, abs_zero, Real.zero_rpow (by linarith), sub_zero, Real.one_rpow]
    ext <;> simp
  exact ⟨h0, by rw [mem_lightlikeCone_iff, h0, lorentzPlaneQuad_apply, sub_self]⟩

theorem mixedCausalPosCurve_eq_spacelikePosModel_of_mem_Ioo_neg_one_zero
    {α s : ℝ} (hα : 0 < α) (hs : s ∈ Ioo (-1) 0) :
    mixedCausalPosCurve α s = spacelikePosModel α 0 (-Real.log (-s) / 2) := by
  have hm : 0 < α + 1 := by linarith
  have hns_pos : 0 < -s := neg_pos.mpr hs.2
  set u := -Real.log (-s) / 2
  have hexp_2u : Real.exp (-(2 * u)) = -s := by
    dsimp [u]; rw [show -(2 * (-Real.log (-s) / 2)) = Real.log (-s) by ring, Real.exp_log hns_pos]
  have hexp_mu : Real.exp (-(2 * ((α + 1) * u))) = |s| ^ (α + 1) := by
    rw [abs_of_neg hs.2, ← hexp_2u, ← Real.exp_mul]; congr 1; ring
  have hsh : Real.sinh ((α + 1) * u) = Real.exp ((α + 1) * u) * ((1 - |s| ^ (α + 1)) / 2) := by
    have hmul : Real.exp ((α + 1) * u) * |s| ^ (α + 1) = Real.exp (-((α + 1) * u)) := by
      rw [← hexp_mu, ← Real.exp_add]; congr 1; ring
    rw [Real.sinh_eq]; linear_combination hmul / 2
  have h1m_pos : 0 < 1 - |s| ^ (α + 1) := sub_pos.mpr
    (Real.rpow_lt_one (abs_nonneg s) (by rw [abs_of_neg hs.2]; linarith [hs.1]) hm)
  have hρ : spacelikePosRho α 0 u =
      Real.exp (-u) * 2 ^ (1 / (α + 1)) * (1 - |s| ^ (α + 1)) ^ (-1 / (α + 1)) := by
    rw [spacelikePosRho_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith), hsh,
      Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul,
      show (α + 1) * u * (-1 / (α + 1)) = -u by field_simp [hm.ne'],
      div_eq_mul_inv, Real.mul_rpow h1m_pos.le (by positivity),
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two,
      show -(-1 / (α + 1)) = 1 / (α + 1) by ring]; ring
  have h2pow : (2 : ℝ) ^ (1 / (α + 1)) / 2 = 2 ^ (-α / (α + 1)) := by
    rw [div_eq_mul_inv, show (2 : ℝ)⁻¹ = (2 : ℝ) ^ (-1 : ℝ) by norm_num, ← Real.rpow_add two_pos]
    congr 1; field_simp [hm.ne']; ring
  have hcosh_u : Real.exp (-u) * Real.cosh u = (1 - s) / 2 := by
    rw [Real.cosh_eq, ← mul_div_assoc, mul_add, ← Real.exp_add, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, show -u + -u = -(2 * u) by ring, hexp_2u]; ring
  have hsinh_u : Real.exp (-u) * Real.sinh u = (1 + s) / 2 := by
    rw [Real.sinh_eq, ← mul_div_assoc, mul_sub, ← Real.exp_add, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, show -u + -u = -(2 * u) by ring, hexp_2u]; ring
  rw [spacelikePosModel_apply, hρ, mixedCausalPosCurve_apply]
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> rw [← h2pow]
  · linear_combination -2 ^ (1 / (α + 1)) * (1 - |s| ^ (α + 1)) ^ (-1 / (α + 1)) * hcosh_u
  · linear_combination -2 ^ (1 / (α + 1)) * (1 - |s| ^ (α + 1)) ^ (-1 / (α + 1)) * hsinh_u

theorem mixedCausalPosCurve_eq_timelikeNegModel_of_mem_Ioo_zero_one
    {α s : ℝ} (hα : 0 < α) (hs : s ∈ Ioo 0 1) :
    mixedCausalPosCurve α s = timelikeNegModel α 0 (-Real.log s / 2) := by
  have h := congrArg coneSymmetry
    (mixedCausalPosCurve_eq_spacelikePosModel_of_mem_Ioo_neg_one_zero (s := -s) hα
      ⟨by linarith [hs.2], by linarith [hs.1]⟩)
  rw [mixedCausalPosCurve_neg, coneSymmetry_coneSymmetry, neg_neg] at h
  rwa [← coneSymmetry_comp_spacelikePosModel]

private theorem mixedCausalPosCurve_neg_one_zero_all {α : ℝ} (hα : 0 < α) :
    IsSpacelikeCurveOn (Ioo (-1) 0) (mixedCausalPosCurve α) ∧
      MapsTo (mixedCausalPosCurve α) (Ioo (-1) 0) posLorentzCone ∧
      IsAlphaStationaryOn α (Ioo (-1) 0) (mixedCausalPosCurve α) := by
  have hα1 : -1 < α := by linarith
  let φ : ℝ → ℝ := fun s ↦ -Real.log (-s) / 2
  have hφ : ContDiffOn ℝ 2 φ (Ioo (-1) 0) :=
    (contDiffOn_neg_log_neg.mono fun _ (hs : _ ∈ Ioo (-1 : ℝ) 0) ↦ hs.2).div_const 2
  have hmaps : MapsTo φ (Ioo (-1) 0) (spacelikePosDomain α) := fun s hs ↦ by
    rw [spacelikePosDomain_of_gt_neg_one hα1]
    exact div_pos (neg_pos.mpr (Real.log_neg (neg_pos.mpr hs.2) (by linarith [hs.1]))) two_pos
  have hdφ : ∀ s ∈ Ioo (-1 : ℝ) 0, deriv φ s ≠ 0 := fun s hs ↦ by
    dsimp [φ]; rw [((hasDerivAt_neg_log_neg hs.2).div_const 2).deriv]
    exact div_ne_zero (neg_ne_zero.mpr (inv_ne_zero hs.2.ne)) two_ne_zero
  have heq : EqOn (spacelikePosModel α 0 ∘ φ) (mixedCausalPosCurve α) (Ioo (-1) 0) :=
    fun _ hs ↦ (mixedCausalPosCurve_eq_spacelikePosModel_of_mem_Ioo_neg_one_zero hα hs).symm
  exact ⟨isSpacelikeCurveOn_congr isOpen_Ioo
      ((isSpacelikeCurveOn_spacelikePosModel (Or.inl hα1.ne')).comp (isOpen_spacelikePosDomain α)
        isOpen_Ioo hφ hmaps hdφ) heq,
    fun _ hs ↦ by
      rw [mixedCausalPosCurve_eq_spacelikePosModel_of_mem_Ioo_neg_one_zero hα hs]
      exact mapsTo_spacelikePosModel_posLorentzCone α 0 (hmaps hs),
    isAlphaStationaryOn_congr isOpen_Ioo
      ((isAlphaStationaryOn_spacelikePosModel (Or.inl hα1.ne')).comp (isOpen_spacelikePosDomain α)
        isOpen_Ioo hφ hmaps hdφ) heq⟩

theorem isSpacelikeCurveOn_mixedCausalPosCurve_Ioo_neg_one_zero {α : ℝ} (hα : 0 < α) :
    IsSpacelikeCurveOn (Ioo (-1) 0) (mixedCausalPosCurve α) :=
  (mixedCausalPosCurve_neg_one_zero_all hα).1

theorem mapsTo_mixedCausalPosCurve_Ioo_neg_one_zero_posLorentzCone {α : ℝ} (hα : 0 < α) :
    MapsTo (mixedCausalPosCurve α) (Ioo (-1) 0) posLorentzCone :=
  (mixedCausalPosCurve_neg_one_zero_all hα).2.1

theorem isAlphaStationaryOn_mixedCausalPosCurve_Ioo_neg_one_zero {α : ℝ} (hα : 0 < α) :
    IsAlphaStationaryOn α (Ioo (-1) 0) (mixedCausalPosCurve α) :=
  (mixedCausalPosCurve_neg_one_zero_all hα).2.2

theorem isTimelikeCurveOn_mixedCausalPosCurve_Ioo_zero_one {α : ℝ} (hα : 0 < α) :
    IsTimelikeCurveOn (Ioo 0 1) (mixedCausalPosCurve α) :=
  (transfer_coneSymmetry_neg isOpen_Ioo isOpen_Ioo
    (fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩) (fun s _ ↦ mixedCausalPosCurve_neg α s)
    (isSpacelikeCurveOn_mixedCausalPosCurve_Ioo_neg_one_zero hα)
    (isAlphaStationaryOn_mixedCausalPosCurve_Ioo_neg_one_zero hα)).1

theorem mapsTo_mixedCausalPosCurve_Ioo_zero_one_negLorentzCone {α : ℝ} (hα : 0 < α) :
    MapsTo (mixedCausalPosCurve α) (Ioo 0 1) negLorentzCone := fun s hs ↦ by
  rw [← coneSymmetry_mem_posLorentzCone_iff, ← mixedCausalPosCurve_neg]
  exact mapsTo_mixedCausalPosCurve_Ioo_neg_one_zero_posLorentzCone hα
    ⟨by linarith [hs.2], by linarith [hs.1]⟩

theorem isAlphaStationaryOn_mixedCausalPosCurve_Ioo_zero_one {α : ℝ} (hα : 0 < α) :
    IsAlphaStationaryOn α (Ioo 0 1) (mixedCausalPosCurve α) :=
  (transfer_coneSymmetry_neg isOpen_Ioo isOpen_Ioo
    (fun _ hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩) (fun s _ ↦ mixedCausalPosCurve_neg α s)
    (isSpacelikeCurveOn_mixedCausalPosCurve_Ioo_neg_one_zero hα)
    (isAlphaStationaryOn_mixedCausalPosCurve_Ioo_neg_one_zero hα)).2

private theorem one_sub_abs_rpow_pos {α s : ℝ} (hα : 0 < α) (hs : s ∈ Ioo (-1) 1) :
    0 < 1 - |s| ^ (α + 1) :=
  sub_pos.mpr (Real.rpow_lt_one (abs_nonneg s) (abs_lt.mpr hs) (by linarith))

private theorem contDiffOn_mixedCausalPosCurve_of_abs {α : ℝ} {n : ℕ∞ω} (hα : 0 < α)
    (habs : ContDiff ℝ n (fun s : ℝ ↦ |s| ^ (α + 1))) :
    ContDiffOn ℝ n (mixedCausalPosCurve α) (Ioo (-1) 1) := by
  have hlog : ContDiffOn ℝ n (fun s : ℝ ↦ Real.log (1 - |s| ^ (α + 1))) (Ioo (-1) 1) :=
    Real.contDiffOn_log.comp (contDiff_const.sub habs).contDiffOn
      fun _ hs ↦ (one_sub_abs_rpow_pos hα hs).ne'
  have hrpow : ContDiffOn ℝ n (fun s : ℝ ↦ (1 - |s| ^ (α + 1)) ^ (-1 / (α + 1))) (Ioo (-1) 1) :=
    (Real.contDiff_exp.comp_contDiffOn (hlog.mul contDiffOn_const)).congr fun _ hs ↦
      Real.rpow_def_of_pos (one_sub_abs_rpow_pos hα hs) _
  rw [mixedCausalPosCurve_def]
  exact (contDiffOn_const.mul hrpow).smul
    ((contDiffOn_const.sub contDiffOn_id).prodMk (contDiffOn_const.add contDiffOn_id))

theorem contDiffOn_one_mixedCausalPosCurve {α : ℝ} (hα : 0 < α) :
    ContDiffOn ℝ 1 (mixedCausalPosCurve α) (Ioo (-1) 1) :=
  contDiffOn_mixedCausalPosCurve_of_abs hα (contDiff_one_abs_rpow (by linarith))

theorem contDiffOn_two_mixedCausalPosCurve {α : ℝ} (hα : 1 < α) :
    ContDiffOn ℝ 2 (mixedCausalPosCurve α) (Ioo (-1) 1) :=
  contDiffOn_mixedCausalPosCurve_of_abs (by linarith) (contDiff_two_abs_rpow (by linarith))

theorem deriv_mixedCausalPosCurve_zero {α : ℝ} (hα : 0 < α) :
    deriv (mixedCausalPosCurve α) 0 = (-2 ^ (-α / (α + 1)), 2 ^ (-α / (α + 1))) ∧
      deriv (mixedCausalPosCurve α) 0 ≠ 0 ∧
      (deriv (mixedCausalPosCurve α) 0).1 * 1 + (deriv (mixedCausalPosCurve α) 0).2 * 1 = 0 := by
  have hm : α + 1 ≠ 0 := by linarith
  have hw0 : HasDerivAt (fun s : ℝ ↦ 1 - |s| ^ (α + 1)) 0 0 :=
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub
      (hasDerivAt_abs_rpow (by linarith : 1 < α + 1) 0)).congr_deriv (by ring)
  have hpref0 : HasDerivAt
      (fun s : ℝ ↦ 2 ^ (-α / (α + 1)) * (1 - |s| ^ (α + 1)) ^ (-1 / (α + 1))) 0 0 :=
    (((hw0.rpow_const (p := -1 / (α + 1)) (Or.inl (by simp [Real.zero_rpow hm]))).const_mul
      (2 ^ (-α / (α + 1)))).congr_deriv (by ring))
  have hvec0 : HasDerivAt (fun s : ℝ ↦ (1 - s, 1 + s)) (-1, 1) 0 :=
    (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id' 0)).congr_deriv (by ring)).prodMk
      (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id' 0)).congr_deriv (by ring))
  have hd : deriv (mixedCausalPosCurve α) 0 = (-2 ^ (-α / (α + 1)), 2 ^ (-α / (α + 1))) := by
    rw [mixedCausalPosCurve_def]
    exact ((hpref0.smul hvec0).congr_deriv (by ext <;> simp [Real.zero_rpow hm])).deriv
  refine ⟨hd, ?_, by rw [hd]; ring⟩
  rw [hd]; intro h0
  exact (Real.rpow_pos_of_pos two_pos (-α / (α + 1))).ne' (congrArg Prod.snd h0)

/-- As $s \to (-1)^+$, `mixedCausalPosCurve α` is asymptotic to the positive $x$-axis. -/
theorem tendsto_mixedCausalPosCurve_nhdsGT_neg_one {α : ℝ} (hα : 0 < α) :
    Tendsto (fun s ↦ (mixedCausalPosCurve α s).1) (𝓝[>] (-1)) atTop ∧
      Tendsto (fun s ↦ (mixedCausalPosCurve α s).2) (𝓝[>] (-1)) (𝓝 0) := by
  let ψ : ℝ → ℝ := fun s ↦ -Real.log (-s) / 2
  have hψ_cont : ContinuousAt ψ (-1) :=
    (((Real.continuousAt_log (by norm_num)).comp continuous_neg.continuousAt).neg).div_const 2
  have hψ_lim : Tendsto ψ (𝓝[>] (-1)) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [ψ] using hψ_cont.tendsto.mono_left nhdsWithin_le_nhds,
     by filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (-1 : ℝ) < 0))]
        with s (hs1 : -1 < s) (hs0 : s < 0)
        exact div_pos (neg_pos.mpr (Real.log_neg (neg_pos.mpr hs0) (by linarith))) two_pos⟩
  have hev : ∀ᶠ s in 𝓝[>] (-1 : ℝ), mixedCausalPosCurve α s = spacelikePosModel α 0 (ψ s) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (-1 : ℝ) < 0))] with s hs1 hs0
    exact mixedCausalPosCurve_eq_spacelikePosModel_of_mem_Ioo_neg_one_zero hα ⟨hs1, hs0⟩
  exact ⟨((tendsto_fst_spacelikePosModel_nhdsGT_zero (by linarith)).comp hψ_lim).congr'
      (hev.mono fun _ h ↦ congrArg Prod.fst h.symm),
    ((tendsto_snd_spacelikePosModel_nhdsGT_zero_of_pos hα).comp hψ_lim).congr'
      (hev.mono fun _ h ↦ congrArg Prod.snd h.symm)⟩

/-- As $s \to 1^-$, `mixedCausalPosCurve α` is asymptotic to the positive $y$-axis. -/
theorem tendsto_mixedCausalPosCurve_nhdsLT_one {α : ℝ} (hα : 0 < α) :
    Tendsto (fun s ↦ (mixedCausalPosCurve α s).1) (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (fun s ↦ (mixedCausalPosCurve α s).2) (𝓝[<] 1) atTop := by
  rcases tendsto_mixedCausalPosCurve_nhdsGT_neg_one hα with ⟨h1, h2⟩
  have hneg : Tendsto (fun s : ℝ ↦ -s) (𝓝[<] 1) (𝓝[>] (-1)) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using ((continuous_neg : Continuous (fun s : ℝ ↦ -s)).continuousAt
        (x := 1)).tendsto.mono_left nhdsWithin_le_nhds,
     eventually_nhdsWithin_of_forall fun s (hs : s < 1) ↦ mem_Ioi.mpr (by linarith)⟩
  exact ⟨(h2.comp hneg).congr fun s ↦ by
      simpa only [Function.comp_apply, coneSymmetry_apply] using
        congrArg Prod.snd (mixedCausalPosCurve_neg α s),
    (h1.comp hneg).congr fun s ↦ by
      simpa only [Function.comp_apply, coneSymmetry_apply] using
        congrArg Prod.fst (mixedCausalPosCurve_neg α s)⟩

end MixedCausalPosCurve

end Papers.arxiv_2508_17314
end

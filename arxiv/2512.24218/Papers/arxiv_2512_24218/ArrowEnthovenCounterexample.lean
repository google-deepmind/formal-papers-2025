module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "An Equivalence Result on the
Order of Differentiability in Frobenius' Theorem", arXiv:2512.24218 (v3),
https://arxiv.org/abs/2512.24218 (DOI: 10.23952/cot.2027.11). Original paper copyright (c)
2025-2026 Yuhki Hosoya, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2512_24218.Defs
public import Papers.arxiv_2512_24218.EuclideanDefs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2512_24218.JacobiIntegrability
import Papers.arxiv_2512_24218.NormalSolutionLemmas
import Papers.arxiv_2512_24218.OptimizationKKT
import Papers.arxiv_2512_24218.OrthantInvariance
import Papers.arxiv_2512_24218.QuasiconvexCriteria
import TauCeti.Analysis.Calculus.Gradient

/-!
# Arrow-Enthoven Counterexample (Appendix A.2)

Formalization of Appendix A.2 of Yuhki Hosoya's "An Equivalence Result on the Order of
Differentiability in Frobenius' Theorem" (`arXiv:2512.24218v3`): the Arrow-Enthoven smooth
positive Jacobi-integrable vector field `aeField` on `ℝ^2_{++}`, whose regular solution `aeSol` is
quasiconvex (and every normal/regular solution is quasiconvex, and `aeField` satisfies local
semimonotonicity and the nonnegative tangential `limsup` condition), yet no convex normal solution
exists on `ℝ^2_{++}`. All results are proved under standard Lean axioms.

## Main declarations

- `TotalDiffEq.aeField`, `aeField_def`, `aeField_apply_zero`, `aeField_apply_one`, `aeSol`,
  `aeSol_def`, `aeSol_apply`, `contDiffOn_aeField`, `locallyLipschitzOn_aeField`,
  `aeField_mem_posOrthant`, `aeField_ne_zero`, `satisfiesJacobi_aeField`, `contDiffOn_aeSol`,
  `gradient_aeSol_eq_aeField`, `isClassicalTDESolution_aeSol`, `isRegularSolution_aeSol`.
- `TotalDiffEq.aeSol_pos`, `aeSol_le_iff`, `aeSol_ge_iff`, `aeSol_eq_iff`,
  `aeSol_image_posOrthant`, `quasiconvexOn_aeSol`, `quasiconvexOn_neg_aeSol`,
  `quasiconvexOn_of_isNormalSolution_aeField`, `hasLocalSemimonotoneField_aeField`,
  `hasNonnegTangentialLimsup_aeField`, `allRegularSolutionsQuasiconvex_aeField`,
  `not_exists_convex_isNormalSolution_aeField`, `arrowEnthoven_counterexample`.

## Source correspondence

Read against `LI4.tex` (`arXiv:2512.24218v3`), Appendix A.2
(lines 684-802).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace Papers.arxiv_2512_24218

namespace TotalDiffEq

section Helpers

private def aeVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
@[simp] private theorem aeVec2_apply_zero (a b : ℝ) : aeVec2 a b 0 = a := rfl
@[simp] private theorem aeVec2_apply_one (a b : ℝ) : aeVec2 a b 1 = b := rfl

private lemma aeVec2_mem_posOrthant {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    aeVec2 a b ∈ posOrthant 2 := by intro i; fin_cases i <;> [exact ha; exact hb]

private theorem ae_ext_vec2 {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by ext i; fin_cases i <;> assumption

private theorem ae_gradient_vec2_eq {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {d₀ d₁ : ℝ} (hdiff : DifferentiableAt ℝ u x)
    (hd₀ : HasDerivAt (fun t : ℝ ↦ u (aeVec2 t (x 1))) d₀ (x 0))
    (hd₁ : HasDerivAt (fun t : ℝ ↦ u (aeVec2 (x 0) t)) d₁ (x 1)) :
    gradient u x = aeVec2 d₀ d₁ := by
  have hc : ∀ (i : Fin 2) (d : ℝ), HasDerivAt (fun t : ℝ ↦ u (x + t • eVec i)) d 0 →
      gradient u x i = d := fun i d h ↦ by
    rw [gradient_apply_eq_fderiv_eVec]
    have hl : HasDerivAt (fun t : ℝ ↦ x + t • eVec i) (eVec i) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec (n := 2) i)).const_add x
    exact ((by simpa using hdiff.hasFDerivAt : HasFDerivAt u (fderiv ℝ u x)
      (x + (0 : ℝ) • eVec i)).comp_hasDerivAt 0 hl).unique h
  have hl := fun c : ℝ ↦
    ((hasDerivAt_const (0 : ℝ) c).fun_add (hasDerivAt_id' (0 : ℝ))).congr_deriv (zero_add 1)
  apply ae_ext_vec2
  · exact hc 0 d₀ (((hd₀.scomp_of_eq 0 (hl (x 0)) (add_zero _).symm).congr_deriv
      (one_smul _ _)).congr_of_eventuallyEq <|
      Eventually.of_forall fun t ↦ congrArg u (by apply ae_ext_vec2 <;> simp))
  · exact hc 1 d₁ (((hd₁.scomp_of_eq 0 (hl (x 1)) (add_zero _).symm).congr_deriv
      (one_smul _ _)).congr_of_eventuallyEq <|
      Eventually.of_forall fun t ↦ congrArg u (by apply ae_ext_vec2 <;> simp))

private lemma ae_rad_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ posOrthant 2) :
    0 < (x 0 + 1) ^ 2 + 4 * x 1 := by have := hx 1; positivity
private lemma ae_rad_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ posOrthant 2) :
    (x 0 + 1) ^ 2 + 4 * x 1 ≠ 0 := (ae_rad_pos hx).ne'
private lemma ae_sqrt_rad_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ posOrthant 2) :
    0 < √((x 0 + 1) ^ 2 + 4 * x 1) := Real.sqrt_pos.2 (ae_rad_pos hx)
private lemma ae_sqrt_rad_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ posOrthant 2) :
    √((x 0 + 1) ^ 2 + 4 * x 1) ≠ 0 := (ae_sqrt_rad_pos hx).ne'
private lemma ae_contDiff_coord (i : Fin 2) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

end Helpers

/-! ### 1. Arrow-Enthoven Vector Field and Regular Solution (`LI4.tex` lines 697-722) -/

section ArrowEnthovenDefs

/-- Arrow-Enthoven's vector field on `ℝ^2_{++}` (`LI4.tex` lines 698-699):
`g(x₁, x₂) = (1 + (x₁ + 1) / √((x₁ + 1)^2 + 4 x₂), 2 / √((x₁ + 1)^2 + 4 x₂))`. -/
def aeField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![1 + (x 0 + 1) / √((x 0 + 1) ^ 2 + 4 * x 1), 2 / √((x 0 + 1) ^ 2 + 4 * x 1)]

/-- Unfolding formula for `TotalDiffEq.aeField`. -/
theorem aeField_def (x : EuclideanSpace ℝ (Fin 2)) :
    aeField x = WithLp.toLp 2
      ![1 + (x 0 + 1) / √((x 0 + 1) ^ 2 + 4 * x 1), 2 / √((x 0 + 1) ^ 2 + 4 * x 1)] := by
  unfold aeField; rfl

@[simp, grind =] theorem aeField_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    aeField x 0 = 1 + (x 0 + 1) / √((x 0 + 1) ^ 2 + 4 * x 1) := by simp [aeField_def]

@[simp, grind =] theorem aeField_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    aeField x 1 = 2 / √((x 0 + 1) ^ 2 + 4 * x 1) := by simp [aeField_def]

/-- Regular solution to Arrow-Enthoven's total differential equation (`LI4.tex` line 701):
`u(x₁, x₂) = (x₁ - 1) + √((x₁ + 1)^2 + 4 x₂)`. -/
def aeSol (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (x 0 - 1) + √((x 0 + 1) ^ 2 + 4 * x 1)

/-- Unfolding formula for `TotalDiffEq.aeSol`. -/
theorem aeSol_def (x : EuclideanSpace ℝ (Fin 2)) :
    aeSol x = (x 0 - 1) + √((x 0 + 1) ^ 2 + 4 * x 1) := by unfold aeSol; rfl

@[simp, grind =] theorem aeSol_apply (x : EuclideanSpace ℝ (Fin 2)) :
    aeSol x = (x 0 - 1) + √((x 0 + 1) ^ 2 + 4 * x 1) := by unfold aeSol; rfl

private lemma ae_contDiffOn_sqrt_rad :
    ContDiffOn ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ √((x 0 + 1) ^ 2 + 4 * x 1))
      (posOrthant 2) :=
  ((((ae_contDiff_coord 0).add contDiff_const).pow 2).add
    (contDiff_const.mul (ae_contDiff_coord 1))).contDiffOn.sqrt fun _ hx ↦ ae_rad_ne_zero hx

theorem contDiffOn_aeField : ContDiffOn ℝ ∞ aeField (posOrthant 2) := by
  have h0 := (contDiffOn_const (c := (1 : ℝ))).add
    (((ae_contDiff_coord 0).add (contDiff_const (c := (1 : ℝ)))).contDiffOn.div
      ae_contDiffOn_sqrt_rad fun _ hx ↦ ae_sqrt_rad_ne_zero hx)
  have h1 := (contDiffOn_const (c := (2 : ℝ))).div
    ae_contDiffOn_sqrt_rad fun _ hx ↦ ae_sqrt_rad_ne_zero hx
  exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
    (contDiffOn_pi.2 fun i ↦ by fin_cases i <;> [exact h0; exact h1])

theorem locallyLipschitzOn_aeField : LocallyLipschitzOn (posOrthant 2) aeField :=
  (contDiffOn_aeField.of_le (by simp)).locallyLipschitzOn (convex_posOrthant 2)

theorem aeField_mem_posOrthant {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ posOrthant 2) :
    aeField x ∈ posOrthant 2 := by
  have hx0 := hx 0; have hsq := ae_sqrt_rad_pos hx
  have h0 : 0 < aeField x 0 := by rw [aeField_apply_zero]; positivity
  have h1 : 0 < aeField x 1 := by rw [aeField_apply_one]; positivity
  intro i; fin_cases i <;> [exact h0; exact h1]

theorem aeField_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ posOrthant 2) :
    aeField x ≠ 0 := fun h0 ↦ by
  have hpos := aeField_mem_posOrthant hx 1; rw [h0, PiLp.zero_apply] at hpos; exact lt_irrefl 0 hpos

theorem satisfiesJacobi_aeField : SatisfiesJacobi (posOrthant 2) aeField :=
  satisfiesJacobi_of_le_two (by norm_num) (posOrthant 2) aeField

theorem contDiffOn_aeSol : ContDiffOn ℝ ∞ aeSol (posOrthant 2) :=
  ((ae_contDiff_coord 0).sub contDiff_const).contDiffOn.add ae_contDiffOn_sqrt_rad

theorem gradient_aeSol_eq_aeField (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ posOrthant 2) :
    gradient aeSol x = aeField x := by
  have hdiff := (contDiffOn_aeSol.contDiffAt ((isOpen_posOrthant 2).mem_nhds hx)).differentiableAt
    (by simp)
  have hrad_ne := ae_rad_ne_zero hx; have hsqrt_ne := ae_sqrt_rad_ne_zero hx
  have hd0 : HasDerivAt (fun t : ℝ ↦ aeSol (aeVec2 t (x 1)))
      (1 + (x 0 + 1) / √((x 0 + 1) ^ 2 + 4 * x 1)) (x 0) := by
    rw [show (fun t : ℝ ↦ aeSol (aeVec2 t (x 1))) =
      fun t : ℝ ↦ (t - 1) + √((t + 1) ^ 2 + 4 * x 1) by ext t; simp [aeSol_apply]]
    have hsq : HasDerivAt (fun t : ℝ ↦ (t + 1) ^ 2 + 4 * x 1)
        (2 * (x 0 + 1) ^ (2 - 1) * 1) (x 0) :=
      (((hasDerivAt_id (x 0)).add_const 1).pow 2).add_const (4 * x 1)
    refine (((hasDerivAt_id (x 0)).sub_const 1).add (hsq.sqrt hrad_ne)).congr_deriv ?_
    field_simp [hsqrt_ne]; ring
  have hd1 : HasDerivAt (fun t : ℝ ↦ aeSol (aeVec2 (x 0) t))
      (2 / √((x 0 + 1) ^ 2 + 4 * x 1)) (x 1) := by
    rw [show (fun t : ℝ ↦ aeSol (aeVec2 (x 0) t)) =
      fun t : ℝ ↦ (x 0 - 1) + √((x 0 + 1) ^ 2 + 4 * t) by ext t; simp [aeSol_apply]]
    have hrad : HasDerivAt (fun t : ℝ ↦ (x 0 + 1) ^ 2 + 4 * t) (4 * 1) (x 1) :=
      ((hasDerivAt_id (x 1)).const_mul 4).const_add ((x 0 + 1) ^ 2)
    refine ((hrad.sqrt hrad_ne).const_add (x 0 - 1)).congr_deriv ?_
    field_simp [hsqrt_ne]; ring
  rw [ae_gradient_vec2_eq hdiff hd0 hd1]
  apply ae_ext_vec2 <;> simp [aeField_apply_zero, aeField_apply_one]

theorem isClassicalTDESolution_aeSol :
    IsClassicalTDESolution (posOrthant 2) aeField (posOrthant 2) aeSol (fun _ ↦ 1) := by
  rw [isClassicalTDESolution_iff]
  refine ⟨isOpen_posOrthant 2, Subset.rfl, contDiffOn_aeSol.of_le (by simp),
    continuousOn_const, fun x hx ↦ ?_, fun _ _ ↦ one_ne_zero, fun x hx ↦ ?_⟩
  · rw [gradient_aeSol_eq_aeField x hx]; exact aeField_ne_zero hx
  · rw [gradient_aeSol_eq_aeField x hx, one_smul]

/-- `aeSol` is a regular solution to `∇u = aeField` on `ℝ^2_{++}` (`LI4.tex` lines 700-702). -/
theorem isRegularSolution_aeSol :
    IsRegularSolution (posOrthant 2) aeField (posOrthant 2) aeSol := by
  refine isRegularSolution_iff.2 ⟨isNormalSolution_of_isClassicalTDESolution
    isClassicalTDESolution_aeSol, ⟨⟨aeVec2 1 1, aeVec2_mem_posOrthant one_pos one_pos⟩,
      (convex_posOrthant 2).isPreconnected⟩, fun x hx ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ aeSol (x + t • aeField x)
  have hx0 : (fun t : ℝ ↦ x + t • aeField x) 0 ∈ posOrthant 2 := by simpa using hx
  obtain ⟨r, hr, hball_pos⟩ := Metric.mem_nhds_iff.1 (((by fun_prop : Continuous fun t : ℝ ↦
    x + t • aeField x).continuousAt.tendsto).eventually ((isOpen_posOrthant 2).mem_nhds hx0))
  have hφ_cd : ContDiffOn ℝ ∞ φ (Metric.ball (0 : ℝ) r) := contDiffOn_aeSol.comp
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn fun _ ht ↦ hball_pos ht
  have hφ_0 : 0 < deriv φ 0 := by
    have hu_diff := (contDiffOn_aeSol.contDiffAt ((isOpen_posOrthant 2).mem_nhds hx)
      ).differentiableAt (by simp)
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • aeField x) (aeField x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (aeField x)).const_add x
    have hf : HasFDerivAt aeSol (fderiv ℝ aeSol x) (x + (0 : ℝ) • aeField x) := by
      simpa using hu_diff.hasFDerivAt
    rw [show deriv φ 0 = deriv (aeSol ∘ fun t : ℝ ↦ x + t • aeField x) 0 from rfl,
      (hf.comp_hasDerivAt 0 hline).deriv, ← inner_gradient_left, gradient_aeSol_eq_aeField x hx]
    exact real_inner_self_pos.2 (aeField_ne_zero hx)
  obtain ⟨δ, hδ, hball_deriv⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    ((((hφ_cd.of_le (by simp)).continuousOn_deriv_of_isOpen Metric.isOpen_ball le_rfl).continuousAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))).tendsto.eventually
      (isOpen_Ioi.mem_nhds hφ_0)) (Metric.ball_mem_nhds 0 hr))
  refine ⟨δ, hδ, strictMonoOn_of_deriv_pos (convex_Ioo (-δ) δ)
    (hφ_cd.continuousOn.mono fun t ht ↦
      (hball_deriv (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ht)).2) fun t ht ↦ ?_⟩
  rw [interior_Ioo] at ht
  exact (hball_deriv (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ht)).1

end ArrowEnthovenDefs

/-! ### 2. Level Sets, Quasiconvexity, and Quasiconvexity Criteria (`LI4.tex` lines 702-737) -/

section LevelSetsAndQuasiconvexity

theorem aeSol_pos {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ posOrthant 2) : 0 < aeSol x := by
  have hx0 := hx 0; have hx1 := hx 1
  have hsqrt_gt : x 0 + 1 < √((x 0 + 1) ^ 2 + 4 * x 1) :=
    (Real.sqrt_sq (by linarith)).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith))
  rw [aeSol_apply]; linarith

private lemma aeSol_quad_identity (x : EuclideanSpace ℝ (Fin 2)) {C : ℝ} (hC : 0 < C) :
    (C - (x 0 - 1)) ^ 2 - ((x 0 + 1) ^ 2 + 4 * x 1) =
      (C ^ 2 + 2 * C) * (1 - x 0 / (C / 2) - x 1 / ((C ^ 2 + 2 * C) / 4)) := by
  have hC0 := hC.ne'; have hC2 : C ^ 2 + 2 * C ≠ 0 := by positivity
  field_simp [hC0, hC2]; ring

theorem aeSol_le_iff {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ posOrthant 2)
    {C : ℝ} (hC : 0 < C) :
    aeSol x ≤ C ↔ x 0 / (C / 2) + x 1 / ((C ^ 2 + 2 * C) / 4) ≤ 1 := by
  have hx1 := hx 1; have hrad := (ae_rad_pos hx).le; have hC2 : 0 < C ^ 2 + 2 * C := by positivity
  have hid := aeSol_quad_identity x hC; rw [aeSol_apply]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsq := (Real.sq_sqrt hrad).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (by linarith : √((x 0 + 1) ^ 2 + 4 * x 1) ≤ C - (x 0 - 1)) 2)
    linarith [nonneg_of_mul_nonneg_right (by linarith [hid] : 0 ≤ (C ^ 2 + 2 * C) *
      (1 - x 0 / (C / 2) - x 1 / ((C ^ 2 + 2 * C) / 4))) hC2]
  · have hterm1 : 0 < x 1 / ((C ^ 2 + 2 * C) / 4) := div_pos hx1 (by positivity)
    have hx0_bound : x 0 < C / 2 := (div_lt_one (half_pos hC)).1 (by linarith)
    have hmul : 0 ≤ (C ^ 2 + 2 * C) * (1 - x 0 / (C / 2) - x 1 / ((C ^ 2 + 2 * C) / 4)) :=
      mul_nonneg hC2.le (by linarith)
    linarith [(Real.sqrt_le_sqrt (by linarith [hid] : (x 0 + 1) ^ 2 + 4 * x 1 ≤
      (C - (x 0 - 1)) ^ 2)).trans_eq (Real.sqrt_sq (by linarith))]

theorem aeSol_ge_iff {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ posOrthant 2)
    {C : ℝ} (hC : 0 < C) :
    C ≤ aeSol x ↔ 1 ≤ x 0 / (C / 2) + x 1 / ((C ^ 2 + 2 * C) / 4) := by
  have hx1 := hx 1; have hrad := (ae_rad_pos hx).le; have hC2 : 0 < C ^ 2 + 2 * C := by positivity
  have hid := aeSol_quad_identity x hC; rw [aeSol_apply]
  by_cases hsign : 0 ≤ C - (x 0 - 1)
  · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hsq := (pow_le_pow_left₀ hsign (by linarith : C - (x 0 - 1) ≤
        √((x 0 + 1) ^ 2 + 4 * x 1)) 2).trans_eq (Real.sq_sqrt hrad)
      linarith [nonpos_of_mul_nonpos_right (by linarith [hid] : (C ^ 2 + 2 * C) *
        (1 - x 0 / (C / 2) - x 1 / ((C ^ 2 + 2 * C) / 4)) ≤ 0) hC2]
    · have hmul : (C ^ 2 + 2 * C) * (1 - x 0 / (C / 2) - x 1 / ((C ^ 2 + 2 * C) / 4)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hC2.le (by linarith)
      linarith [(Real.sqrt_sq hsign).symm.trans_le (Real.sqrt_le_sqrt
        (by linarith [hid] : (C - (x 0 - 1)) ^ 2 ≤ (x 0 + 1) ^ 2 + 4 * x 1))]
  · push Not at hsign
    have hs := Real.sqrt_nonneg ((x 0 + 1) ^ 2 + 4 * x 1)
    have h1 : 1 < x 0 / (C / 2) := (one_lt_div (half_pos hC)).2 (by linarith)
    have h2 : 0 < x 1 / ((C ^ 2 + 2 * C) / 4) := div_pos hx1 (by positivity)
    exact iff_of_true (by linarith) (by linarith)

/-- Characterization of level sets of `aeSol` on `ℝ^2_{++}` (`LI4.tex` lines 715-722). -/
theorem aeSol_eq_iff {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ posOrthant 2)
    {C : ℝ} (hC : 0 < C) :
    aeSol x = C ↔ x 0 / (C / 2) + x 1 / ((C ^ 2 + 2 * C) / 4) = 1 := by
  rw [le_antisymm_iff, le_antisymm_iff, aeSol_le_iff hx hC, aeSol_ge_iff hx hC, and_comm]

private lemma aeSol_ray_witness {C α : ℝ} (hC : 0 < C) (hα : α ∈ Ioo (0 : ℝ) 1) :
    let x := aeVec2 (α * (C / 2)) ((1 - α) * ((C ^ 2 + 2 * C) / 4))
    x ∈ posOrthant 2 ∧ aeSol x = C := by
  let p₁ := C / 2; let p₂ := (C ^ 2 + 2 * C) / 4
  have hp₁ : 0 < p₁ := half_pos hC; have hp₂ : 0 < p₂ := by positivity
  have hx : aeVec2 (α * p₁) ((1 - α) * p₂) ∈ posOrthant 2 :=
    aeVec2_mem_posOrthant (mul_pos hα.1 hp₁) (mul_pos (sub_pos.2 hα.2) hp₂)
  refine ⟨hx, (aeSol_eq_iff hx hC).2 ?_⟩
  change α * p₁ / p₁ + (1 - α) * p₂ / p₂ = 1
  rw [mul_div_cancel_right₀ _ hp₁.ne', mul_div_cancel_right₀ _ hp₂.ne']; ring

/-- The range of `aeSol` on `ℝ^2_{++}` is `Ioi 0` (`LI4.tex` line 702). -/
theorem aeSol_image_posOrthant : aeSol '' posOrthant 2 = Ioi 0 := by
  ext C; simp only [mem_image, mem_Ioi]
  exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ aeSol_pos hx, fun hC ↦
    let ⟨hx, h⟩ := aeSol_ray_witness hC (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1)
    ⟨_, hx, h⟩⟩

private lemma ae_comb_lin_eq (x y : EuclideanSpace ℝ (Fin 2)) (a b p₁ p₂ : ℝ) :
    (a • x + b • y) 0 / p₁ + (a • x + b • y) 1 / p₂ =
      a * (x 0 / p₁ + x 1 / p₂) + b * (y 0 / p₁ + y 1 / p₂) := by
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- `aeSol` is quasiconvex on `ℝ^2_{++}` (`LI4.tex` lines 702-713). -/
theorem quasiconvexOn_aeSol : QuasiconvexOn ℝ (posOrthant 2) aeSol := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_posOrthant 2, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let C := max (aeSol x) (aeSol y)
  have hC : 0 < C := lt_of_lt_of_le (aeSol_pos hx) (le_max_left _ _)
  refine (aeSol_le_iff ((convex_posOrthant 2) hx hy ha hb hab) hC).2 ?_
  rw [ae_comb_lin_eq]
  linarith [add_le_add (mul_le_mul_of_nonneg_left ((aeSol_le_iff hx hC).1 (le_max_left _ _)) ha)
    (mul_le_mul_of_nonneg_left ((aeSol_le_iff hy hC).1 (le_max_right _ _)) hb)]

theorem quasiconvexOn_neg_aeSol : QuasiconvexOn ℝ (posOrthant 2) (-aeSol) := by
  rw [quasiconvexOn_iff_le_max]
  refine ⟨convex_posOrthant 2, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let C := min (aeSol x) (aeSol y); have hC := lt_min (aeSol_pos hx) (aeSol_pos hy)
  have hge : C ≤ aeSol (a • x + b • y) := by
    refine (aeSol_ge_iff ((convex_posOrthant 2) hx hy ha hb hab) hC).2 ?_
    rw [ae_comb_lin_eq]
    linarith [add_le_add (mul_le_mul_of_nonneg_left ((aeSol_ge_iff hx hC).1 (min_le_left _ _)) ha)
      (mul_le_mul_of_nonneg_left ((aeSol_ge_iff hy hC).1 (min_le_right _ _)) hb)]
  simp only [Pi.neg_apply, le_max_iff, neg_le_neg_iff]; exact min_le_iff.1 hge

/-- `aeField` satisfies condition `(i)` of Theorem 3: local semimonotonicity on `ℝ^2_{++}`. -/
theorem hasLocalSemimonotoneField_aeField :
    HasLocalSemimonotoneField (posOrthant 2) aeField := by
  refine fun _ hxStar ↦ ⟨posOrthant 2, isOpen_posOrthant 2, hxStar, fun x hx y hy hxy ↦ ?_⟩
  have hux_le := le_of_inner_ge_of_quasiconvex_regularSolution (isOpen_posOrthant 2)
    (convex_posOrthant 2) (fun _ h ↦ aeField_ne_zero h) isRegularSolution_aeSol
    quasiconvexOn_aeSol hx hy hxy
  by_contra! hgt
  have hcont : Continuous (fun t : ℝ ↦ ⟪aeField y, x - t • aeField x⟫) := by fun_prop
  have hgt0 : ⟪aeField y, y⟫ < (fun t : ℝ ↦ ⟪aeField y, x - t • aeField x⟫) 0 := by simpa using hgt
  obtain ⟨t, ⟨hx'V, hux'_lt⟩, hy_lt⟩ := ((isRegularSolution_aeSol.eventually_lt_sub_smul_field hx
    ).and ((hcont.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds hgt0)).filter_mono
      nhdsWithin_le_nhds)).exists
  linarith [le_of_inner_ge_of_quasiconvex_regularSolution (isOpen_posOrthant 2)
    (convex_posOrthant 2) (fun _ h ↦ aeField_ne_zero h) isRegularSolution_aeSol
    quasiconvexOn_aeSol hy hx'V hy_lt.le]

/-- `aeField` satisfies condition `(ii)` of Theorem 3: nonnegative tangential `limsup`. -/
theorem hasNonnegTangentialLimsup_aeField :
    HasNonnegTangentialLimsup (posOrthant 2) aeField :=
  hasNonnegTangentialLimsup_of_hasLocalSemimonotoneField (isOpen_posOrthant 2)
    locallyLipschitzOn_aeField hasLocalSemimonotoneField_aeField

/-- `aeField` satisfies condition `(iii)` of Theorem 3: every regular solution is quasiconvex. -/
theorem allRegularSolutionsQuasiconvex_aeField :
    AllRegularSolutionsQuasiconvex (posOrthant 2) aeField :=
  allRegularSolutionsQuasiconvex_of_hasNonnegTangentialLimsup (isOpen_posOrthant 2)
    locallyLipschitzOn_aeField (fun _ hx ↦ aeField_ne_zero hx) hasNonnegTangentialLimsup_aeField

/-- Every normal solution to `∇w = λ aeField` on `ℝ^2_{++}` is quasiconvex (`LI4.tex` line 695). -/
theorem quasiconvexOn_of_isNormalSolution_aeField {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw : IsNormalSolution (posOrthant 2) aeField (posOrthant 2) w) :
    QuasiconvexOn ℝ (posOrthant 2) w := by
  obtain ⟨φ, hφ_mon, hφ_eq⟩ := isMonotoneTransformOn_of_isNormalSolution_of_nonnegOrthant
    (I := Ioi 0) isOpen_Ioi (convex_Ioi 0) nonempty_Ioi locallyLipschitzOn_aeField
    (fun x hx ↦ posOrthant_subset_nonnegOrthant 2 (aeField_mem_posOrthant hx))
    (fun _ hx ↦ aeField_ne_zero hx) isRegularSolution_aeSol.1 hw
  rw [quasiconvexOn_iff_le_max]; refine ⟨convex_posOrthant 2, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let z := a • x + b • y; have hz := (convex_posOrthant 2) hx hy ha hb hab
  rw [hφ_eq z hz, hφ_eq x hx, hφ_eq y hy]
  rcases hφ_mon with hmono | hanti
  · rcases le_max_iff.1 ((quasiconvexOn_iff_le_max.1 quasiconvexOn_aeSol).2 hx hy ha hb hab)
      with hzx | hzy
    · exact (hmono.monotoneOn ⟨z, hz, rfl⟩ ⟨x, hx, rfl⟩ hzx).trans (le_max_left _ _)
    · exact (hmono.monotoneOn ⟨z, hz, rfl⟩ ⟨y, hy, rfl⟩ hzy).trans (le_max_right _ _)
  · have hqc := (quasiconvexOn_iff_le_max.1 quasiconvexOn_neg_aeSol).2 hx hy ha hb hab
    simp only [Pi.neg_apply, le_max_iff, neg_le_neg_iff] at hqc
    rcases hqc with hxz | hyz
    · exact (hanti.antitoneOn ⟨x, hx, rfl⟩ ⟨z, hz, rfl⟩ hxz).trans (le_max_left _ _)
    · exact (hanti.antitoneOn ⟨y, hy, rfl⟩ ⟨z, hz, rfl⟩ hyz).trans (le_max_right _ _)

end LevelSetsAndQuasiconvexity

/-! ### 3. Nonexistence of a Convex Normal Solution (`LI4.tex` lines 723-800) -/

section NonexistenceConvexNormal

private lemma ae_max_le_of_forall_Ioo {a b c : ℝ}
    (h : ∀ α ∈ Ioo (0 : ℝ) 1, α * a + (1 - α) * b ≤ c) : max a b ≤ c := by
  have hc : Continuous (fun α : ℝ ↦ α * a + (1 - α) * b) := by fun_prop
  have ht1 : Tendsto (fun α : ℝ ↦ α * a + (1 - α) * b) (𝓝[<] 1) (𝓝 a) := by
    simpa using (hc.continuousAt (x := (1 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have ht0 : Tendsto (fun α : ℝ ↦ α * a + (1 - α) * b) (𝓝[>] 0) (𝓝 b) := by
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ α in 𝓝[<] (1 : ℝ), α ∈ Ioo 0 1 := Ioo_mem_nhdsLT zero_lt_one
  have h0 : ∀ᶠ α in 𝓝[>] (0 : ℝ), α ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  exact max_le (le_of_tendsto ht1 (h1.mono h)) (le_of_tendsto ht0 (h0.mono h))

private lemma ae_lin_decomp (x : EuclideanSpace ℝ (Fin 2)) (k : ℝ) {p₁ p₂ : ℝ}
    (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0) :
    x 0 + k * x 1 = (x 0 / p₁) * p₁ + (x 1 / p₂) * (k * p₂) := by field_simp

private lemma aeSupportSup_spec (k : ℝ) {C : ℝ} (hC : 0 < C) :
    BddAbove ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + k * x 1) ''
        {x ∈ posOrthant 2 | aeSol x ≤ C}) ∧
      ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + k * x 1) ''
        {x ∈ posOrthant 2 | aeSol x ≤ C}).Nonempty ∧
      sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + k * x 1) ''
        {x ∈ posOrthant 2 | aeSol x ≤ C}) = max (C / 2) (k * ((C ^ 2 + 2 * C) / 4)) := by
  let S := (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + k * x 1) '' {x ∈ posOrthant 2 | aeSol x ≤ C}
  let p₁ := C / 2; let p₂ := (C ^ 2 + 2 * C) / 4
  have hp₁ : 0 < p₁ := half_pos hC; have hp₂ : 0 < p₂ := by positivity
  have hup : ∀ x ∈ posOrthant 2, aeSol x ≤ C → x 0 + k * x 1 ≤ max p₁ (k * p₂) := fun x hx hux ↦ by
    have h0 := mul_le_mul_of_nonneg_left (le_max_left p₁ (k * p₂)) (div_pos (hx 0) hp₁).le
    have h1 := mul_le_mul_of_nonneg_left (le_max_right p₁ (k * p₂)) (div_pos (hx 1) hp₂).le
    have hlin : (x 0 / p₁ + x 1 / p₂) * max p₁ (k * p₂) ≤ max p₁ (k * p₂) :=
      (mul_le_mul_of_nonneg_right ((aeSol_le_iff hx hC).1 hux)
        (hp₁.le.trans (le_max_left _ _))).trans_eq (one_mul _)
    rw [add_mul] at hlin; rw [ae_lin_decomp x k hp₁.ne' hp₂.ne']; linarith
  have hbdd : BddAbove S := ⟨_, by rintro _ ⟨x, ⟨hx, hux⟩, rfl⟩; exact hup x hx hux⟩
  have hne : S.Nonempty :=
    let hw := aeSol_ray_witness hC (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1)
    ⟨_, _, ⟨hw.1, hw.2.le⟩, rfl⟩
  refine ⟨hbdd, hne, le_antisymm (csSup_le hne fun _ ⟨x, ⟨hx, hux⟩, heq⟩ ↦ heq ▸ hup x hx hux)
    (ae_max_le_of_forall_Ioo fun α hα ↦ ?_)⟩
  obtain ⟨hx, hux⟩ := aeSol_ray_witness hC hα
  exact le_csSup hbdd ⟨_, ⟨hx, hux.le⟩, by change α * p₁ + k * ((1 - α) * p₂) = _; ring⟩

private lemma aeSupportInfNeg_spec {k C : ℝ} (hk : 0 < k) (hC : 0 < C) :
    BddAbove ((fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x 0 + k * x 1)) ''
        {x ∈ posOrthant 2 | C ≤ aeSol x}) ∧
      ((fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x 0 + k * x 1)) ''
        {x ∈ posOrthant 2 | C ≤ aeSol x}).Nonempty ∧
      sSup ((fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x 0 + k * x 1)) ''
        {x ∈ posOrthant 2 | C ≤ aeSol x}) = -min (C / 2) (k * ((C ^ 2 + 2 * C) / 4)) := by
  let S := (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x 0 + k * x 1)) '' {x ∈ posOrthant 2 | C ≤ aeSol x}
  let p₁ := C / 2; let p₂ := (C ^ 2 + 2 * C) / 4
  have hp₁ : 0 < p₁ := half_pos hC; have hp₂ : 0 < p₂ := by positivity
  have hup : ∀ x ∈ posOrthant 2, C ≤ aeSol x →
      -(x 0 + k * x 1) ≤ -min p₁ (k * p₂) := fun x hx hux ↦ by
    have hlin : min p₁ (k * p₂) ≤ (x 0 / p₁ + x 1 / p₂) * min p₁ (k * p₂) :=
      (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right ((aeSol_ge_iff hx hC).1 hux)
        (le_min hp₁.le (mul_nonneg hk.le hp₂.le)))
    rw [add_mul] at hlin
    have h0 := mul_le_mul_of_nonneg_left (min_le_left p₁ (k * p₂)) (div_pos (hx 0) hp₁).le
    have h1 := mul_le_mul_of_nonneg_left (min_le_right p₁ (k * p₂)) (div_pos (hx 1) hp₂).le
    rw [ae_lin_decomp x k hp₁.ne' hp₂.ne']; linarith
  have hbdd : BddAbove S := ⟨_, by rintro _ ⟨x, ⟨hx, hux⟩, rfl⟩; exact hup x hx hux⟩
  have hne : S.Nonempty :=
    let hw := aeSol_ray_witness hC (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Ioo 0 1)
    ⟨_, _, ⟨hw.1, hw.2.ge⟩, rfl⟩
  have hmin : -min p₁ (k * p₂) = max (-p₁) (-(k * p₂)) := by
    simp only [min_def, max_def]; split_ifs <;> linarith
  refine ⟨hbdd, hne, le_antisymm (csSup_le hne fun _ ⟨x, ⟨hx, hux⟩, heq⟩ ↦ heq ▸ hup x hx hux)
    (hmin ▸ ae_max_le_of_forall_Ioo fun α hα ↦ ?_)⟩
  obtain ⟨hx, hux⟩ := aeSol_ray_witness hC hα
  exact le_csSup hbdd ⟨_, ⟨hx, hux.ge⟩, by change -(α * p₁ + k * ((1 - α) * p₂)) = _; ring⟩

private lemma image_convex_of_continuousOn {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw_cont : ContinuousOn w (posOrthant 2)) : Convex ℝ (w '' posOrthant 2) :=
  ((convex_posOrthant 2).isPreconnected.image w hw_cont).convex

private lemma exists_Ioo_subset_image_of_transform {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw_cont : ContinuousOn w (posOrthant 2)) {φ : ℝ → ℝ}
    (hφ_eq : ∀ x ∈ posOrthant 2, aeSol x = φ (w x)) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ w '' posOrthant 2 := by
  let p₁ := aeVec2 1 1; let p₂ := aeVec2 4 1
  have hp₁ := aeVec2_mem_posOrthant one_pos one_pos
  have hp₂ := aeVec2_mem_posOrthant (by norm_num : (0 : ℝ) < 4) one_pos
  have hne_w : w p₁ ≠ w p₂ := fun heq ↦ by
    have h1 : aeSol p₁ < 3 := by
      have hsq := (Real.sqrt_lt_sqrt (by norm_num) (by norm_num :
        (1 + 1 : ℝ) ^ 2 + 4 * 1 < 3 ^ 2)).trans_eq (Real.sqrt_sq (by norm_num))
      rw [aeSol_apply]; change (1 - 1 : ℝ) + √((1 + 1) ^ 2 + 4 * 1) < 3; linarith
    have h2 : 3 < aeSol p₂ := by
      have hsq : 0 < √((4 + 1 : ℝ) ^ 2 + 4 * 1) := Real.sqrt_pos.2 (by norm_num)
      rw [aeSol_apply]; change 3 < (4 - 1 : ℝ) + √((4 + 1) ^ 2 + 4 * 1); linarith
    have h12 : aeSol p₁ = aeSol p₂ := by rw [hφ_eq p₁ hp₁, hφ_eq p₂ hp₂, heq]
    linarith
  have hord := (image_convex_of_continuousOn hw_cont).ordConnected
  rcases lt_or_gt_of_ne hne_w with hlt | hlt
  · exact ⟨w p₁, w p₂, hlt, Ioo_subset_Icc_self.trans (hord.out ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, rfl⟩)⟩
  · exact ⟨w p₂, w p₁, hlt, Ioo_subset_Icc_self.trans (hord.out ⟨p₂, hp₂, rfl⟩ ⟨p₁, hp₁, rfl⟩)⟩

private lemma sSup_concaveOn_of_comb {J : Set ℝ} (hJ : Convex ℝ J) {S : ℝ → Set ℝ}
    (hSne : ∀ z ∈ J, (S z).Nonempty) (hSbdd : ∀ z ∈ J, BddAbove (S z))
    (hcomb : ∀ z₀ ∈ J, ∀ z₁ ∈ J, ∀ a b : ℝ, 0 < a → 0 < b → a + b = 1 →
      ∀ r₀ ∈ S z₀, ∀ r₁ ∈ S z₁, a * r₀ + b * r₁ ∈ S (a * z₀ + b * z₁)) :
    ConcaveOn ℝ J (fun z ↦ sSup (S z)) := by
  refine ⟨hJ, fun z₀ hz₀ z₁ hz₁ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos; · rw [zero_add] at hab; subst hab; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos; · rw [add_zero] at hab; subst hab; simp
  have hzt := hJ hz₀ hz₁ ha hb hab; simp only [smul_eq_mul] at hzt
  have hstep1 : ∀ r₀ ∈ S z₀, a * r₀ + b * sSup (S z₁) ≤ sSup (S (a * z₀ + b * z₁)) := by
    intro r₀ hr₀
    have hle_b : sSup (S z₁) ≤ (sSup (S (a * z₀ + b * z₁)) - a * r₀) / b :=
      csSup_le (hSne z₁ hz₁) fun r₁ hr₁ ↦ (le_div_iff₀ hb_pos).2 <| by
        have h := le_csSup (hSbdd _ hzt) (hcomb z₀ hz₀ z₁ hz₁ a b ha_pos hb_pos hab r₀ hr₀ r₁ hr₁)
        linarith [mul_comm r₁ b]
    have h := (le_div_iff₀ hb_pos).1 hle_b; linarith [mul_comm (sSup (S z₁)) b]
  have hle_a : sSup (S z₀) ≤ (sSup (S (a * z₀ + b * z₁)) - b * sSup (S z₁)) / a :=
    csSup_le (hSne z₀ hz₀) fun r₀ hr₀ ↦ (le_div_iff₀ ha_pos).2 <| by
      linarith [hstep1 r₀ hr₀, mul_comm r₀ a]
  simp only [smul_eq_mul]; linarith [(le_div_iff₀ ha_pos).1 hle_a, mul_comm (sSup (S z₀)) a]

private lemma deriv_le_deriv_of_concaveOn_max {g f₁ f₂ : ℝ → ℝ} {a b z₀ : ℝ}
    (hg : ConcaveOn ℝ (Ioo a b) g) (hz₀ : z₀ ∈ Ioo a b)
    (hf₁_le : ∀ z ∈ Ioo a b, f₁ z ≤ g z) (hf₂_le : ∀ z ∈ Ioo a b, f₂ z ≤ g z)
    (hf₁_eq : f₁ z₀ = g z₀) (hf₂_eq : f₂ z₀ = g z₀)
    {d₁ d₂ : ℝ} (hd₁ : HasDerivAt f₁ d₁ z₀) (hd₂ : HasDerivAt f₂ d₂ z₀) : d₂ ≤ d₁ := by
  have hineq : ∀ᶠ t : ℝ in 𝓝[>] 0,
      t⁻¹ * (f₂ (z₀ + t) - f₂ z₀) ≤ (-t)⁻¹ * (f₁ (z₀ - t) - f₁ z₀) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min (sub_pos.2 hz₀.1) (sub_pos.2 hz₀.2))] with t ht
    have hzl : z₀ - t ∈ Ioo a b :=
      ⟨by linarith [ht.2, min_le_left (z₀ - a) (b - z₀)], by linarith [ht.1, hz₀.2]⟩
    have hzr : z₀ + t ∈ Ioo a b :=
      ⟨by linarith [ht.1, hz₀.1], by linarith [ht.2, min_le_right (z₀ - a) (b - z₀)]⟩
    have hmid := hg.2 hzl hzr (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hmid
    rw [show (1 / 2 : ℝ) * (z₀ - t) + (1 / 2 : ℝ) * (z₀ + t) = z₀ by ring] at hmid
    have hnum := mul_le_mul_of_nonneg_left (by
      linarith [hf₁_le (z₀ - t) hzl, hf₂_le (z₀ + t) hzr, hf₁_eq, hf₂_eq] :
      f₂ (z₀ + t) - f₂ z₀ ≤ -(f₁ (z₀ - t) - f₁ z₀)) (inv_nonneg.2 ht.1.le)
    rw [show t⁻¹ * -(f₁ (z₀ - t) - f₁ z₀) = (-t)⁻¹ * (f₁ (z₀ - t) - f₁ z₀) by rw [inv_neg]; ring]
      at hnum
    exact hnum
  have h_right : Tendsto (fun t : ℝ ↦ t⁻¹ * (f₂ (z₀ + t) - f₂ z₀)) (𝓝[>] 0) (𝓝 d₂) := by
    simpa only [smul_eq_mul] using
      hd₂.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)
  have h_left : Tendsto (fun t : ℝ ↦ (-t)⁻¹ * (f₁ (z₀ - t) - f₁ z₀)) (𝓝[>] 0) (𝓝 d₁) := by
    have h0 : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have hneg : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
      ⟨h0, by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact neg_ne_zero.2 ht.ne'⟩
    simpa only [Function.comp_def, smul_eq_mul, sub_eq_add_neg] using
      hd₁.tendsto_slope_zero.comp hneg
  exact le_of_tendsto_of_tendsto h_right h_left hineq

private lemma ae_deriv_max_contradiction {J : Set ℝ} {ψ : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {s a b : ℝ}
    (hs : s = 1 ∨ s = -1) (hab : a < b) (hsub : Ioo a b ⊆ J) (hψ_pos : ∀ z ∈ J, 0 < ψ z)
    (hψ_lip : LocallyLipschitzOn (Ioo a b) ψ)
    (hd_pos : ∀ z₀ ∈ Ioo a b, DifferentiableAt ℝ ψ z₀ → 0 < deriv ψ z₀)
    (hg_conc : ∀ {k : ℝ}, 0 < k → ConcaveOn ℝ J (g k))
    (hg_eq : ∀ {k z : ℝ}, 0 < k → z ∈ J →
      g k z = max (s * (ψ z / 2)) (s * (k * ((ψ z ^ 2 + 2 * ψ z) / 4)))) : False := by
  obtain ⟨z₀, hz₀, hψ_diff⟩ : ∃ z₀ ∈ Ioo a b, DifferentiableAt ℝ ψ z₀ := by
    by_contra! hnot
    have hzero : volume (Ioo a b) = 0 := measure_mono_null (fun z hz ↦ not_imp.2 ⟨hz, hnot z hz⟩)
      (ae_iff.1 (LocallyLipschitzOn.ae_differentiableAt_of_isOpen isOpen_Ioo hψ_lip))
    exact (isOpen_Ioo.measure_pos volume ⟨(a + b) / 2, by linarith, by linarith⟩).ne' hzero
  have hd₀ := hd_pos z₀ hz₀ hψ_diff; have hψ₀ := hψ_pos z₀ (hsub hz₀)
  let k₀ := 2 / (ψ z₀ + 2); have hk₀_pos : 0 < k₀ := by positivity
  let f₁ : ℝ → ℝ := fun z ↦ s * (ψ z / 2)
  let f₂ : ℝ → ℝ := fun z ↦ (s * k₀) * ((ψ z ^ 2 + 2 * ψ z) / 4)
  have hf_eq0 : f₁ z₀ = f₂ z₀ := by
    dsimp [f₁, f₂, k₀]; field_simp [show ψ z₀ + 2 ≠ 0 by linarith]; ring
  have hf₁_eq : f₁ z₀ = g k₀ z₀ := by
    rw [hg_eq hk₀_pos (hsub hz₀), show s * (k₀ * ((ψ z₀ ^ 2 + 2 * ψ z₀) / 4)) = f₂ z₀ from
      by dsimp [f₂]; ring, ← hf_eq0, max_self]
  have hf₂_eq : f₂ z₀ = g k₀ z₀ := hf_eq0.symm.trans hf₁_eq
  have hf₁_le : ∀ z ∈ Ioo a b, f₁ z ≤ g k₀ z :=
    fun z hz ↦ by rw [hg_eq hk₀_pos (hsub hz)]; exact le_max_left _ _
  have hf₂_le : ∀ z ∈ Ioo a b, f₂ z ≤ g k₀ z :=
    fun z hz ↦ by rw [hg_eq hk₀_pos (hsub hz)]; dsimp [f₂]; rw [mul_assoc]; exact le_max_right _ _
  have hd₁ : HasDerivAt f₁ (s * (deriv ψ z₀ / 2)) z₀ :=
    (hψ_diff.hasDerivAt.div_const 2).const_mul s
  have hd₂ : HasDerivAt f₂ (s * (((ψ z₀ + 1) / (ψ z₀ + 2)) * deriv ψ z₀)) z₀ := by
    refine ((((hψ_diff.hasDerivAt.pow 2).add (hψ_diff.hasDerivAt.const_mul 2)).div_const
      4).const_mul (s * k₀)).congr_deriv ?_
    dsimp only [k₀]; field_simp [show ψ z₀ + 2 ≠ 0 by linarith]; ring
  have hg_sub := (hg_conc hk₀_pos).subset hsub (convex_Ioo a b)
  have hratio : 1 / 2 < (ψ z₀ + 1) / (ψ z₀ + 2) := by
    rw [div_lt_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hlt : deriv ψ z₀ / 2 < ((ψ z₀ + 1) / (ψ z₀ + 2)) * deriv ψ z₀ := by
    nlinarith [mul_lt_mul_of_pos_right hratio hd₀]
  rcases hs with rfl | rfl
  · linarith [deriv_le_deriv_of_concaveOn_max hg_sub hz₀ hf₁_le hf₂_le hf₁_eq hf₂_eq hd₁ hd₂]
  · linarith [deriv_le_deriv_of_concaveOn_max hg_sub hz₀ hf₂_le hf₁_le hf₂_eq hf₁_eq hd₂ hd₁]

private lemma not_exists_convex_isNormalSolution_case1 {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw_conv : ConvexOn ℝ (posOrthant 2) w)
    (hw_norm : IsNormalSolution (posOrthant 2) aeField (posOrthant 2) w)
    {φ : ℝ → ℝ} (hφ_mono : StrictMonoOn φ (w '' posOrthant 2))
    (hφ_eq : ∀ x ∈ posOrthant 2, aeSol x = φ (w x)) : False := by
  let J := w '' posOrthant 2; have hJ_conv := image_convex_of_continuousOn hw_norm.continuousOn
  have hφ_pos : ∀ z ∈ J, 0 < φ z := fun z ⟨x, hx, hzx⟩ ↦ hzx ▸ hφ_eq x hx ▸ aeSol_pos hx
  let S : ℝ → ℝ → Set ℝ := fun k z ↦
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + k * x 1) '' {x ∈ posOrthant 2 | w x ≤ z}
  have hS_eq : ∀ k z, z ∈ J → S k z = (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + k * x 1) ''
      {x ∈ posOrthant 2 | aeSol x ≤ φ z} := fun k z hz ↦ by
    dsimp only [S]; congr 2; ext x; exact and_congr_right fun hx ↦ by
      rw [hφ_eq x hx]; exact (hφ_mono.le_iff_le ⟨x, hx, rfl⟩ hz).symm
  let g : ℝ → ℝ → ℝ := fun k z ↦ sSup (S k z)
  have hg_eq : ∀ {k z : ℝ}, 0 < k → z ∈ J →
      g k z = max (1 * (φ z / 2)) (1 * (k * ((φ z ^ 2 + 2 * φ z) / 4))) := fun {k z} _ hz ↦ by
    change sSup (S k z) = _; rw [hS_eq k z hz, one_mul, one_mul]
    exact (aeSupportSup_spec k (hφ_pos z hz)).2.2
  have hg_conc : ∀ {k : ℝ}, 0 < k → ConcaveOn ℝ J (g k) := fun {k} _ ↦ sSup_concaveOn_of_comb
    hJ_conv (fun z hz ↦ by rw [hS_eq k z hz]; exact (aeSupportSup_spec k (hφ_pos z hz)).2.1)
    (fun z hz ↦ by rw [hS_eq k z hz]; exact (aeSupportSup_spec k (hφ_pos z hz)).1) (by
      rintro z₀ _ z₁ _ a b ha hb hab _ ⟨x₀, ⟨hx₀, hw₀⟩, rfl⟩ _ ⟨x₁, ⟨hx₁, hw₁⟩, rfl⟩
      refine ⟨a • x₀ + b • x₁, ⟨(convex_posOrthant 2) hx₀ hx₁ ha.le hb.le hab,
        (hw_conv.2 hx₀ hx₁ ha.le hb.le hab).trans (add_le_add
          (mul_le_mul_of_nonneg_left hw₀ ha.le) (mul_le_mul_of_nonneg_left hw₁ hb.le))⟩, ?_⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  have hφ_conc : ConcaveOn ℝ J φ := ⟨hJ_conv, fun z₀ hz₀ z₁ hz₁ a b ha hb hab ↦ by
    let zt := a * z₀ + b * z₁
    have hzt : zt ∈ J := by simpa only [smul_eq_mul] using hJ_conv hz₀ hz₁ ha hb hab
    let M := max (φ z₀) (max (φ z₁) (φ zt))
    have hk : 0 < 1 / (M + 2) := by
      have : 0 < M := (hφ_pos z₀ hz₀).trans_le (le_max_left _ _); positivity
    have hsm : ∀ z ∈ J, φ z ≤ M → g (1 / (M + 2)) z = φ z / 2 := fun z hz hle ↦ by
      rw [hg_eq hk hz, one_mul, one_mul]; refine max_eq_left ?_
      have h1 : (1 / (M + 2)) * (φ z + 2) ≤ 1 := by
        rw [one_div_mul_eq_div, div_le_one (by linarith [(hφ_pos z hz).trans_le hle])]; linarith
      nlinarith [hφ_pos z hz]
    have hc := (hg_conc hk).2 hz₀ hz₁ ha hb hab; simp only [smul_eq_mul] at hc ⊢
    rw [hsm _ hz₀ (le_max_left _ _), hsm _ hz₁ ((le_max_left _ _).trans (le_max_right _ _)),
      hsm _ hzt ((le_max_right _ _).trans (le_max_right _ _))] at hc
    linarith⟩
  obtain ⟨a, b, hab, hIoo_sub⟩ := exists_Ioo_subset_image_of_transform hw_norm.continuousOn hφ_eq
  have hφ_conc_Ioo := hφ_conc.subset hIoo_sub (convex_Ioo a b)
  refine ae_deriv_max_contradiction (Or.inl rfl) hab hIoo_sub hφ_pos
    (hφ_conc_Ioo.locallyLipschitzOn isOpen_Ioo) (fun z₀ hz₀ hdiff ↦ ?_) hg_conc hg_eq
  have hz₁_gt : z₀ < (z₀ + b) / 2 := by linarith [hz₀.2]
  have hz₁_mem : (z₀ + b) / 2 ∈ Ioo a b := ⟨hz₀.1.trans hz₁_gt, by linarith [hz₀.2]⟩
  have hpos : 0 < slope φ z₀ ((z₀ + b) / 2) := by
    rw [slope_def_field]
    exact div_pos (sub_pos.2 (hφ_mono (hIoo_sub hz₀) (hIoo_sub hz₁_mem) hz₁_gt)) (sub_pos.2 hz₁_gt)
  exact hpos.trans_le (hφ_conc_Ioo.slope_le_deriv hz₀ hz₁_mem hz₁_gt hdiff)

private lemma not_exists_convex_isNormalSolution_case2 {w : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hw_conv : ConvexOn ℝ (posOrthant 2) w)
    (hw_norm : IsNormalSolution (posOrthant 2) aeField (posOrthant 2) w)
    {φ : ℝ → ℝ} (hφ_anti : StrictAntiOn φ (w '' posOrthant 2))
    (hφ_eq : ∀ x ∈ posOrthant 2, aeSol x = φ (w x)) : False := by
  let wStar : EuclideanSpace ℝ (Fin 2) → ℝ := -w; let φStar : ℝ → ℝ := fun z ↦ φ (-z)
  have hwStar_conc := hw_conv.neg; have hwStar_norm := hw_norm.neg
  let JStar := wStar '' posOrthant 2
  have hJStar_conv := image_convex_of_continuousOn hwStar_norm.continuousOn
  have hφStar_eq : ∀ x ∈ posOrthant 2, aeSol x = φStar (wStar x) := fun x hx ↦ by
    simpa [φStar, wStar] using hφ_eq x hx
  have hφStar_mono : StrictMonoOn φStar JStar := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hlt
    have hlt_neg : w y < w x := by simp only [wStar, Pi.neg_apply] at hlt; linarith
    simpa [φStar, wStar] using hφ_anti ⟨y, hy, rfl⟩ ⟨x, hx, rfl⟩ hlt_neg
  have hφStar_pos : ∀ z ∈ JStar, 0 < φStar z := fun z ⟨x, hx, hzx⟩ ↦
    hzx ▸ hφStar_eq x hx ▸ aeSol_pos hx
  let S : ℝ → ℝ → Set ℝ := fun k z ↦
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x 0 + k * x 1)) '' {x ∈ posOrthant 2 | z ≤ wStar x}
  have hS_eq : ∀ k z, z ∈ JStar → S k z = (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x 0 + k * x 1)) ''
      {x ∈ posOrthant 2 | φStar z ≤ aeSol x} := fun k z hz ↦ by
    dsimp only [S]; congr 2; ext x; exact and_congr_right fun hx ↦ by
      rw [hφStar_eq x hx]; exact (hφStar_mono.le_iff_le hz ⟨x, hx, rfl⟩).symm
  let gStar : ℝ → ℝ → ℝ := fun k z ↦ sSup (S k z)
  have hgStar_eq : ∀ {k z : ℝ}, 0 < k → z ∈ JStar →
      gStar k z = max (-1 * (φStar z / 2)) (-1 * (k * ((φStar z ^ 2 + 2 * φStar z) / 4))) :=
    fun {k z} hk hz ↦ by
      change sSup (S k z) = _; rw [hS_eq k z hz, (aeSupportInfNeg_spec hk (hφStar_pos z hz)).2.2]
      simp only [neg_one_mul, min_def, max_def]; split_ifs <;> linarith
  have hgStar_conc : ∀ {k : ℝ}, 0 < k → ConcaveOn ℝ JStar (gStar k) := fun {k} hk ↦
    sSup_concaveOn_of_comb hJStar_conv
      (fun z hz ↦ by rw [hS_eq k z hz]; exact (aeSupportInfNeg_spec hk (hφStar_pos z hz)).2.1)
      (fun z hz ↦ by rw [hS_eq k z hz]; exact (aeSupportInfNeg_spec hk (hφStar_pos z hz)).1) (by
        rintro z₀ _ z₁ _ a b ha hb hab _ ⟨x₀, ⟨hx₀, hw₀⟩, rfl⟩ _ ⟨x₁, ⟨hx₁, hw₁⟩, rfl⟩
        refine ⟨a • x₀ + b • x₁, ⟨(convex_posOrthant 2) hx₀ hx₁ ha.le hb.le hab,
          (add_le_add (mul_le_mul_of_nonneg_left hw₀ ha.le)
            (mul_le_mul_of_nonneg_left hw₁ hb.le)).trans
              (hwStar_conc.2 hx₀ hx₁ ha.le hb.le hab)⟩, ?_⟩
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
  have hφStar_conv : ConvexOn ℝ JStar φStar := ⟨hJStar_conv, fun z₀ hz₀ z₁ hz₁ a b ha hb hab ↦ by
    have hg1 : ∀ z ∈ JStar, gStar 1 z = -φStar z / 2 := fun z hz ↦ by
      rw [hgStar_eq zero_lt_one hz, neg_one_mul, neg_one_mul, one_mul]
      exact (max_eq_left (by nlinarith [sq_nonneg (φStar z), hφStar_pos z hz])).trans (by ring)
    have hc := (hgStar_conc zero_lt_one).2 hz₀ hz₁ ha hb hab; simp only [smul_eq_mul] at hc ⊢
    rw [hg1 z₀ hz₀, hg1 z₁ hz₁, hg1 (a * z₀ + b * z₁) (hJStar_conv hz₀ hz₁ ha hb hab)] at hc
    linarith⟩
  obtain ⟨a, b, hab, hIoo_sub⟩ :=
    exists_Ioo_subset_image_of_transform hwStar_norm.continuousOn hφStar_eq
  have hφStar_conv_Ioo := hφStar_conv.subset hIoo_sub (convex_Ioo a b)
  refine ae_deriv_max_contradiction (Or.inr rfl) hab hIoo_sub hφStar_pos
    (hφStar_conv_Ioo.locallyLipschitzOn isOpen_Ioo) (fun z₀ hz₀ hdiff ↦ ?_) hgStar_conc hgStar_eq
  have hz₁_lt : (a + z₀) / 2 < z₀ := by linarith [hz₀.1]
  have hz₁_mem : (a + z₀) / 2 ∈ Ioo a b := ⟨by linarith [hz₀.1], hz₁_lt.trans hz₀.2⟩
  have hpos : 0 < slope φStar ((a + z₀) / 2) z₀ := by
    rw [slope_def_field]
    exact div_pos (sub_pos.2 (hφStar_mono (hIoo_sub hz₁_mem) (hIoo_sub hz₀) hz₁_lt))
      (sub_pos.2 hz₁_lt)
  exact hpos.trans_le (hφStar_conv_Ioo.slope_le_deriv hz₁_mem hz₀ hz₁_lt hdiff)

/-- Arrow-Enthoven's counterexample (`LI4.tex` lines 695-800): there is no convex normal solution
to `∇w = λ aeField` on `ℝ^2_{++}`. -/
theorem not_exists_convex_isNormalSolution_aeField :
    ¬ ∃ w : EuclideanSpace ℝ (Fin 2) → ℝ,
      ConvexOn ℝ (posOrthant 2) w ∧ IsNormalSolution (posOrthant 2) aeField (posOrthant 2) w := by
  rintro ⟨w, hw_conv, hw_norm⟩
  obtain ⟨φ, hφ_mon, hφ_eq⟩ := isMonotoneTransformOn_of_isNormalSolution_of_nonnegOrthant
    (I := Ioi 0) isOpen_Ioi (convex_Ioi 0) nonempty_Ioi locallyLipschitzOn_aeField
    (fun x hx ↦ posOrthant_subset_nonnegOrthant 2 (aeField_mem_posOrthant hx))
    (fun _ hx ↦ aeField_ne_zero hx) hw_norm isRegularSolution_aeSol.1
  rcases hφ_mon with hmono | hanti
  · exact not_exists_convex_isNormalSolution_case1 hw_conv hw_norm hmono hφ_eq
  · exact not_exists_convex_isNormalSolution_case2 hw_conv hw_norm hanti hφ_eq

/-- Summary of Appendix A.2 (`LI4.tex` lines 684-802): `aeField` is locally Lipschitz,
nowhere-zero, positive-orthant valued, and Jacobi-integrable on `ℝ^2_{++}`, admits `aeSol` as a
quasiconvex regular solution, satisfies `(i)-(iii)` of Theorem 3 (and every normal solution on
`ℝ^2_{++}` is quasiconvex), yet admits no convex normal solution on `ℝ^2_{++}`. -/
theorem arrowEnthoven_counterexample :
    IsOpen (posOrthant 2) ∧ Convex ℝ (posOrthant 2) ∧ LocallyLipschitzOn (posOrthant 2) aeField ∧
    (∀ x ∈ posOrthant 2, aeField x ∈ posOrthant 2) ∧ (∀ x ∈ posOrthant 2, aeField x ≠ 0) ∧
    SatisfiesJacobi (posOrthant 2) aeField ∧
    IsRegularSolution (posOrthant 2) aeField (posOrthant 2) aeSol ∧
    QuasiconvexOn ℝ (posOrthant 2) aeSol ∧
    HasLocalSemimonotoneField (posOrthant 2) aeField ∧
    HasNonnegTangentialLimsup (posOrthant 2) aeField ∧
    AllRegularSolutionsQuasiconvex (posOrthant 2) aeField ∧
    ¬ ∃ w : EuclideanSpace ℝ (Fin 2) → ℝ,
      ConvexOn ℝ (posOrthant 2) w ∧ IsNormalSolution (posOrthant 2) aeField (posOrthant 2) w :=
  ⟨isOpen_posOrthant 2, convex_posOrthant 2, locallyLipschitzOn_aeField,
    fun _ hx ↦ aeField_mem_posOrthant hx, fun _ hx ↦ aeField_ne_zero hx,
    satisfiesJacobi_aeField, isRegularSolution_aeSol, quasiconvexOn_aeSol,
    hasLocalSemimonotoneField_aeField, hasNonnegTangentialLimsup_aeField,
    allRegularSolutionsQuasiconvex_aeField, not_exists_convex_isNormalSolution_aeField⟩

end NonexistenceConvexNormal

end TotalDiffEq

end Papers.arxiv_2512_24218

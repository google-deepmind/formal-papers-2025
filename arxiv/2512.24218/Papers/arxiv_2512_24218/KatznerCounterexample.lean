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
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Order.LiminfLimsup
import Papers.arxiv_2512_24218.JacobiIntegrability
import Papers.arxiv_2512_24218.NormalSolutionLemmas
import Papers.arxiv_2512_24218.QuasiconvexCriteria
import TauCeti.Analysis.Calculus.Gradient

/-!
# Katzner Counterexample (Appendix A.3)

Formalization of Appendix A.3 of Yuhki Hosoya's "An Equivalence Result on the Order of
Differentiability in Frobenius' Theorem" (`arXiv:2512.24218v3`): an explicit smooth nowhere-zero
Jacobi-integrable vector field `g` on `ℝ^2_{++}` whose regular solutions on convex subdomains are
strictly quasiconvex (in particular `u(x₁, x₂) = -(x₁^3 x₂ + x₁ x₂^3)` is a strictly quasiconvex
regular solution, and `g` satisfies local strict semimonotonicity and strict quasiconvexity of
all regular solutions), while the positive tangential `limsup` condition fails at `(1, 1)` along
`(-1, 1)`. All results are proved under standard Lean axioms.

## Main declarations

- `TotalDiffEq.katznerField`, `TotalDiffEq.katznerField_def`,
  `TotalDiffEq.katznerField_apply_zero`, `TotalDiffEq.katznerField_apply_one`: Katzner's
  vector field `g(x₁, x₂) = (-3 x₁^2 x₂ - x₂^3, -x₁^3 - 3 x₁ x₂^2)`.
- `TotalDiffEq.katznerSol`, `TotalDiffEq.katznerSol_def`, `TotalDiffEq.katznerSol_apply`:
  the regular solution `u(x₁, x₂) = -(x₁^3 x₂ + x₁ x₂^3)`.
- `TotalDiffEq.contDiff_katznerField`, `TotalDiffEq.locallyLipschitzOn_katznerField`,
  `TotalDiffEq.katznerField_ne_zero`, `TotalDiffEq.satisfiesJacobi_katznerField`,
  `TotalDiffEq.gradient_katznerSol`, `TotalDiffEq.isClassicalTDESolution_katznerSol`,
  `TotalDiffEq.isRegularSolution_katznerSol`.
- `TotalDiffEq.katzner_inner_ge_implies_lt`, `TotalDiffEq.strictQuasiconvexOn_katznerSol`,
  `TotalDiffEq.hasLocalStrictSemimonotoneField_katznerField`,
  `TotalDiffEq.allRegularSolutionsStrictQuasiconvex_katznerField`,
  `TotalDiffEq.not_hasPosTangentialLimsup_katznerField`,
  `TotalDiffEq.katzner_counterexample`.

## Source correspondence

Read against `LI4.tex` (`arXiv:2512.24218v3`):
- Appendix A.3 (lines 803-820) and Section 4, Proposition 3 (`\label{QC2}`, lines 619-659):
  counterexample showing that conditions `(I)` and `(III)` of Proposition 3 hold for
  `katznerField` on `ℝ^2_{++}` whereas condition `(II)` (`HasPosTangentialLimsup`) fails at
  `x = (1, 1)` in direction `v = (-1, 1)`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Module Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

namespace Papers.arxiv_2512_24218

namespace TotalDiffEq

section Helpers

private def katzVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

@[simp]
private theorem katzVec2_apply_zero (a b : ℝ) : katzVec2 a b 0 = a := rfl

@[simp]
private theorem katzVec2_apply_one (a b : ℝ) : katzVec2 a b 1 = b := rfl

private theorem katz_ext_vec2 {x y : EuclideanSpace ℝ (Fin 2)}
    (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i <;> assumption

private theorem katz_inner_vec2 (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private theorem katz_add_smul_eVec0 (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    x + t • eVec 0 = katzVec2 (x 0 + t) (x 1) := by
  apply katz_ext_vec2 <;> simp

private theorem katz_add_smul_eVec1 (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    x + t • eVec 1 = katzVec2 (x 0) (x 1 + t) := by
  apply katz_ext_vec2 <;> simp

private theorem katz_gradient_vec2_eq {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {d₀ d₁ : ℝ}
    (hdiff : DifferentiableAt ℝ u x)
    (hd₀ : HasDerivAt (fun t : ℝ ↦ u (katzVec2 t (x 1))) d₀ (x 0))
    (hd₁ : HasDerivAt (fun t : ℝ ↦ u (katzVec2 (x 0) t)) d₁ (x 1)) :
    gradient u x = katzVec2 d₀ d₁ := by
  apply katz_ext_vec2
  · rw [katzVec2_apply_zero, gradient_apply_eq_fderiv_eVec]
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • eVec 0) (eVec 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec (n := 2) 0)).const_add x
    have hf : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • eVec 0) := by
      simpa using hdiff.hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ ↦ u (x + t • eVec 0)) (fderiv ℝ u x (eVec 0)) 0 :=
      hf.comp_hasDerivAt (0 : ℝ) hline
    have hg : HasDerivAt (fun t : ℝ ↦ x 0 + t) 1 0 :=
      ((hasDerivAt_const (0 : ℝ) (x 0)).fun_add (hasDerivAt_id' (0 : ℝ))).congr_deriv
        (zero_add 1)
    have hshift : HasDerivAt (fun t : ℝ ↦ u (katzVec2 (x 0 + t) (x 1))) d₀ 0 :=
      (hd₀.scomp_of_eq 0 hg (add_zero _).symm).congr_deriv (one_smul _ _)
    have h2 : HasDerivAt (fun t : ℝ ↦ u (x + t • eVec 0)) d₀ 0 :=
      hshift.congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by dsimp only; rw [katz_add_smul_eVec0])
    exact h1.unique h2
  · rw [katzVec2_apply_one, gradient_apply_eq_fderiv_eVec]
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • eVec 1) (eVec 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (eVec (n := 2) 1)).const_add x
    have hf : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • eVec 1) := by
      simpa using hdiff.hasFDerivAt
    have h1 : HasDerivAt (fun t : ℝ ↦ u (x + t • eVec 1)) (fderiv ℝ u x (eVec 1)) 0 :=
      hf.comp_hasDerivAt (0 : ℝ) hline
    have hg : HasDerivAt (fun t : ℝ ↦ x 1 + t) 1 0 :=
      ((hasDerivAt_const (0 : ℝ) (x 1)).fun_add (hasDerivAt_id' (0 : ℝ))).congr_deriv
        (zero_add 1)
    have hshift : HasDerivAt (fun t : ℝ ↦ u (katzVec2 (x 0) (x 1 + t))) d₁ 0 :=
      (hd₁.scomp_of_eq 0 hg (add_zero _).symm).congr_deriv (one_smul _ _)
    have h2 : HasDerivAt (fun t : ℝ ↦ u (x + t • eVec 1)) d₁ 0 :=
      hshift.congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by dsimp only; rw [katz_add_smul_eVec1])
    exact h1.unique h2

private lemma katz_quartic_ratio_ineq {s t : ℝ} (hs : 0 < s) (hst : s ≠ t) :
    256 * (s + s ^ 3) ^ 3 * (t + t ^ 3) < (3 * s + s ^ 3 + (1 + 3 * s ^ 2) * t) ^ 4 := by
  let A : ℝ := s + s ^ 3
  let B : ℝ := 1 + 3 * s ^ 2
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hB4 : 0 < B ^ 4 := pow_pos hB 4
  have hne : t - s ≠ 0 := sub_ne_zero.2 hst.symm
  have hsq : 0 < (t - s) ^ 2 := sq_pos_of_ne_zero hne
  have hid : B ^ 4 * ((3 * s + s ^ 3 + (1 + 3 * s ^ 2) * t) ^ 4 -
      256 * (s + s ^ 3) ^ 3 * (t + t ^ 3)) =
      (t - s) ^ 2 * ((B ^ 4 * (t - s) + 8 * A * (B ^ 3 - 16 * A ^ 2)) ^ 2 +
        32 * A ^ 2 * (1 - s ^ 2) ^ 2 * (1 + 60 * s ^ 2 + 134 * s ^ 4 + 60 * s ^ 6 + s ^ 8)) := by
    dsimp only [A, B]
    ring
  have hinner_pos : 0 < (B ^ 4 * (t - s) + 8 * A * (B ^ 3 - 16 * A ^ 2)) ^ 2 +
      32 * A ^ 2 * (1 - s ^ 2) ^ 2 *
        (1 + 60 * s ^ 2 + 134 * s ^ 4 + 60 * s ^ 6 + s ^ 8) := by
    by_cases hs1 : s = 1
    · subst hs1
      have hA1 : A = 2 := by dsimp only [A]; norm_num
      have hB1 : B = 4 := by dsimp only [B]; norm_num
      rw [hA1, hB1]
      have hterm : 0 < (4 ^ 4 * (t - 1) + 8 * 2 * (4 ^ 3 - 16 * 2 ^ 2)) ^ 2 := by
        have hid1 : 4 ^ 4 * (t - 1) + 8 * 2 * (4 ^ 3 - 16 * 2 ^ 2) = 256 * (t - 1) := by ring
        rw [hid1]
        positivity
      linarith [show (0 : ℝ) ≤ 32 * 2 ^ 2 * (1 - 1 ^ 2) ^ 2 *
        (1 + 60 * 1 ^ 2 + 134 * 1 ^ 4 + 60 * 1 ^ 6 + 1 ^ 8) by norm_num]
    · have h1s : 1 - s ^ 2 ≠ 0 := by
        intro h0
        have hsq1 : s ^ 2 = 1 := by linarith
        rcases sq_eq_one_iff.1 hsq1 with rfl | hneg
        · exact hs1 rfl
        · linarith
      have hrem : 0 < 32 * A ^ 2 * (1 - s ^ 2) ^ 2 *
          (1 + 60 * s ^ 2 + 134 * s ^ 4 + 60 * s ^ 6 + s ^ 8) := by positivity
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) hrem
  have hprod_pos : 0 < B ^ 4 * ((3 * s + s ^ 3 + (1 + 3 * s ^ 2) * t) ^ 4 -
      256 * (s + s ^ 3) ^ 3 * (t + t ^ 3)) := by
    rw [hid]
    exact mul_pos hsq hinner_pos
  have hdiff_pos : 0 < (3 * s + s ^ 3 + (1 + 3 * s ^ 2) * t) ^ 4 -
      256 * (s + s ^ 3) ^ 3 * (t + t ^ 3) :=
    pos_of_mul_pos_right hprod_pos hB4.le
  linarith

end Helpers

/-! ### 1. Katzner's Vector Field and Regular Solution (`LI4.tex` lines 806-813) -/

section KatznerDefs

/-- Katzner's vector field on `ℝ^2` (`LI4.tex` lines 807-808):
`g(x₁, x₂) = (-3 x₁^2 x₂ - x₂^3, -x₁^3 - 3 x₁ x₂^2)`. -/
def katznerField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-3 * x 0 ^ 2 * x 1 - x 1 ^ 3, -x 0 ^ 3 - 3 * x 0 * x 1 ^ 2]

/-- Unfolding formula for `TotalDiffEq.katznerField`. -/
theorem katznerField_def (x : EuclideanSpace ℝ (Fin 2)) :
    katznerField x =
      WithLp.toLp 2 ![-3 * x 0 ^ 2 * x 1 - x 1 ^ 3, -x 0 ^ 3 - 3 * x 0 * x 1 ^ 2] := by
  unfold katznerField; rfl

@[simp, grind =]
theorem katznerField_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    katznerField x 0 = -3 * x 0 ^ 2 * x 1 - x 1 ^ 3 := by
  simp [katznerField_def]

@[simp, grind =]
theorem katznerField_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    katznerField x 1 = -x 0 ^ 3 - 3 * x 0 * x 1 ^ 2 := by
  simp [katznerField_def]

/-- Katzner's regular solution on `ℝ^2_{++}` (`LI4.tex` line 810):
`u(x₁, x₂) = -(x₁^3 x₂ + x₁ x₂^3)`. -/
def katznerSol (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3)

/-- Unfolding formula for `TotalDiffEq.katznerSol`. -/
theorem katznerSol_def (x : EuclideanSpace ℝ (Fin 2)) :
    katznerSol x = -(x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3) := by
  unfold katznerSol; rfl

@[simp, grind =]
theorem katznerSol_apply (x : EuclideanSpace ℝ (Fin 2)) :
    katznerSol x = -(x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3) := by
  unfold katznerSol; rfl

theorem contDiff_katznerField : ContDiff ℝ ∞ katznerField := by
  have hx0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hx1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have h0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ -3 * x 0 ^ 2 * x 1 - x 1 ^ 3) :=
    (((contDiff_const.mul (hx0.pow 2)).mul hx1).sub (hx1.pow 3))
  have h1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x 0 ^ 3 - 3 * x 0 * x 1 ^ 2) :=
    ((hx0.pow 3).neg.sub ((contDiff_const.mul hx0).mul (hx1.pow 2)))
  have hpi : ContDiff ℝ ∞
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (![-3 * x 0 ^ 2 * x 1 - x 1 ^ 3, -x 0 ^ 3 - 3 * x 0 * x 1 ^ 2] : Fin 2 → ℝ)) := by
    refine contDiff_pi.2 fun i ↦ ?_
    fin_cases i
    · exact h0
    · exact h1
  exact (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toContinuousLinearEquiv.contDiff.comp hpi

theorem locallyLipschitzOn_katznerField : LocallyLipschitzOn (posOrthant 2) katznerField :=
  (contDiff_katznerField.of_le (m := 1) (by simp)).locallyLipschitz.locallyLipschitzOn

theorem katznerField_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ posOrthant 2) :
    katznerField x ≠ 0 := by
  have hx0 : 0 < x 0 := hx 0
  have hx1 : 0 < x 1 := hx 1
  intro h0
  have hval := congrArg (fun v ↦ v 0) h0
  rw [katznerField_apply_zero, PiLp.zero_apply] at hval
  nlinarith [sq_nonneg (x 0), pow_pos hx1 3]

theorem satisfiesJacobi_katznerField : SatisfiesJacobi (posOrthant 2) katznerField :=
  satisfiesJacobi_of_le_two (by norm_num) (posOrthant 2) katznerField

theorem contDiff_katznerSol : ContDiff ℝ ∞ katznerSol := by
  have hx0 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hx1 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  exact (((hx0.pow 3).mul hx1).add (hx0.mul (hx1.pow 3))).neg

theorem gradient_katznerSol (x : EuclideanSpace ℝ (Fin 2)) :
    gradient katznerSol x = katznerField x := by
  have hdiff : DifferentiableAt ℝ katznerSol x :=
    (contDiff_katznerSol.differentiable (by simp)) x
  have hd0 : HasDerivAt (fun t : ℝ ↦ katznerSol (katzVec2 t (x 1)))
      (-3 * x 0 ^ 2 * x 1 - x 1 ^ 3) (x 0) := by
    have hfun : (fun t : ℝ ↦ katznerSol (katzVec2 t (x 1))) =
        fun t : ℝ ↦ -(t ^ 3 * x 1 + t * x 1 ^ 3) := by
      ext t
      simp [katznerSol_apply]
    rw [hfun]
    have ha : HasDerivAt (fun t : ℝ ↦ t ^ 3 * x 1) (3 * x 0 ^ 2 * x 1) (x 0) := by
      simpa using (hasDerivAt_pow 3 (x 0)).mul_const (x 1)
    have hb : HasDerivAt (fun t : ℝ ↦ t * x 1 ^ 3) (1 * x 1 ^ 3) (x 0) :=
      (hasDerivAt_id (x 0)).mul_const (x 1 ^ 3)
    exact ((ha.add hb).neg).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun t : ℝ ↦ katznerSol (katzVec2 (x 0) t))
      (-x 0 ^ 3 - 3 * x 0 * x 1 ^ 2) (x 1) := by
    have hfun : (fun t : ℝ ↦ katznerSol (katzVec2 (x 0) t)) =
        fun t : ℝ ↦ -(x 0 ^ 3 * t + x 0 * t ^ 3) := by
      ext t
      simp [katznerSol_apply]
    rw [hfun]
    have ha : HasDerivAt (fun t : ℝ ↦ x 0 ^ 3 * t) (x 0 ^ 3 * 1) (x 1) :=
      (hasDerivAt_id (x 1)).const_mul (x 0 ^ 3)
    have hb : HasDerivAt (fun t : ℝ ↦ x 0 * t ^ 3) (x 0 * (3 * x 1 ^ 2)) (x 1) := by
      simpa [mul_assoc] using (hasDerivAt_pow 3 (x 1)).const_mul (x 0)
    exact ((ha.add hb).neg).congr_deriv (by ring)
  have hgrad := katz_gradient_vec2_eq hdiff hd0 hd1
  rw [hgrad]
  apply katz_ext_vec2 <;> simp [katznerField_apply_zero, katznerField_apply_one]

theorem isClassicalTDESolution_katznerSol :
    IsClassicalTDESolution (posOrthant 2) katznerField (posOrthant 2) katznerSol (fun _ ↦ 1) := by
  rw [isClassicalTDESolution_iff]
  refine ⟨isOpen_posOrthant 2, Subset.rfl,
    (contDiff_katznerSol.of_le (m := 1) (by simp)).contDiffOn,
    continuousOn_const, fun x hx ↦ ?_, fun _ _ ↦ one_ne_zero, fun x _ ↦ ?_⟩
  · rw [gradient_katznerSol]
    exact katznerField_ne_zero hx
  · rw [gradient_katznerSol, one_smul]

theorem isRegularSolution_katznerSol :
    IsRegularSolution (posOrthant 2) katznerField (posOrthant 2) katznerSol := by
  have hnorm : IsNormalSolution (posOrthant 2) katznerField (posOrthant 2) katznerSol :=
    isNormalSolution_of_isClassicalTDESolution isClassicalTDESolution_katznerSol
  have hconn : IsConnected (posOrthant 2) :=
    ⟨⟨katzVec2 1 1, fun i ↦ by fin_cases i <;> simp [katzVec2]⟩,
      (convex_posOrthant 2).isPreconnected⟩
  refine isRegularSolution_iff.2 ⟨hnorm, hconn, fun x hx ↦ ?_⟩
  let φ : ℝ → ℝ := fun t ↦ katznerSol (x + t • katznerField x)
  have hφ_cd : ContDiff ℝ ∞ φ :=
    contDiff_katznerSol.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hφ_cont : Continuous (deriv φ) :=
    (hφ_cd.of_le (m := 1) (by simp)).continuous_deriv (by simp)
  have hφ_0 : 0 < deriv φ 0 := by
    have hu_diff : DifferentiableAt ℝ katznerSol x :=
      (contDiff_katznerSol.differentiable (by simp)) x
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • katznerField x) (katznerField x) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (katznerField x)).const_add x
    have hcomp : HasDerivAt φ (fderiv ℝ katznerSol x (katznerField x)) 0 := by
      have hf : HasFDerivAt katznerSol (fderiv ℝ katznerSol x) (x + (0 : ℝ) • katznerField x) := by
        simpa using hu_diff.hasFDerivAt
      exact hf.comp_hasDerivAt 0 hline
    rw [hcomp.deriv, ← inner_gradient_left, gradient_katznerSol]
    exact real_inner_self_pos.2 (katznerField_ne_zero hx)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (hφ_cont.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds hφ_0))
  refine ⟨δ, hδ, strictMonoOn_of_deriv_pos (convex_Ioo (-δ) δ)
    (hφ_cd.continuous.continuousOn) fun t ht ↦ ?_⟩
  rw [interior_Ioo] at ht
  exact hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using ht)

end KatznerDefs

/-! ### 2. Strict Quasiconvexity of `katznerSol` and Violation of `(II)`
(`LI4.tex` lines 811-820) -/

section CounterexampleProperties

/-- Half-space strict monotonicity on `ℝ^2_{++}` for Katzner's field: if `x, y ∈ ℝ^2_{++}` are
distinct and `⟪katznerField x, x⟫ ≤ ⟪katznerField x, y⟫`, then `katznerSol x < katznerSol y`. -/
theorem katzner_inner_ge_implies_lt {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ posOrthant 2) (hy : y ∈ posOrthant 2) (hne : x ≠ y)
    (hinner : ⟪katznerField x, x⟫ ≤ ⟪katznerField x, y⟫) :
    katznerSol x < katznerSol y := by
  have hx0 : 0 < x 0 := hx 0
  have hx1 : 0 < x 1 := hx 1
  have hy0 : 0 < y 0 := hy 0
  have hy1 : 0 < y 1 := hy 1
  have heuler : ⟪katznerField x, x⟫ = 4 * katznerSol x := by
    rw [katz_inner_vec2, katznerField_apply_zero, katznerField_apply_one, katznerSol_apply]
    ring
  have hxy_neg : -⟪katznerField x, y⟫ ≤ 4 * (-katznerSol x) := by
    linarith [hinner, heuler]
  have hlin : (3 * x 0 ^ 2 * x 1 + x 1 ^ 3) * y 0 + (x 0 ^ 3 + 3 * x 0 * x 1 ^ 2) * y 1 ≤
      4 * (x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3) := by
    have hid : -⟪katznerField x, y⟫ =
        (3 * x 0 ^ 2 * x 1 + x 1 ^ 3) * y 0 + (x 0 ^ 3 + 3 * x 0 * x 1 ^ 2) * y 1 := by
      rw [katz_inner_vec2, katznerField_apply_zero, katznerField_apply_one]
      ring
    have hid2 : -katznerSol x = x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3 := by
      simp [katznerSol_apply]
    linarith
  have hgoal : y 0 ^ 3 * y 1 + y 0 * y 1 ^ 3 < x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3 := by
    let s : ℝ := x 1 / x 0
    let t : ℝ := y 1 / y 0
    have hs : 0 < s := div_pos hx1 hx0
    have ht : 0 < t := div_pos hy1 hy0
    by_cases hst : s = t
    · have hy1_eq : y 1 = (y 0 / x 0) * x 1 := by
        dsimp only [s, t] at hst
        field_simp [hx0.ne', hy0.ne'] at hst ⊢
        linarith
      let r : ℝ := y 0 / x 0
      have hr_pos : 0 < r := div_pos hy0 hx0
      have hr_ne : r ≠ 1 := by
        intro hr1
        have hy0_eq : y 0 = x 0 := by
          dsimp only [r] at hr1
          exact (div_eq_one_iff_eq hx0.ne').1 hr1
        have hy1_eq' : y 1 = x 1 := by
          dsimp only [r] at hr1
          rw [hy1_eq, hr1, one_mul]
        exact hne (katz_ext_vec2 hy0_eq.symm hy1_eq'.symm)
      have hsub_y0 : y 0 = r * x 0 := (div_mul_cancel₀ (y 0) hx0.ne').symm
      have hsub_y1 : y 1 = r * x 1 := hy1_eq
      have hr_le : r ≤ 1 := by
        have hpos_fx : 0 < x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3 := by positivity
        have hid_lhs : (3 * x 0 ^ 2 * x 1 + x 1 ^ 3) * (r * x 0) +
            (x 0 ^ 3 + 3 * x 0 * x 1 ^ 2) * (r * x 1) =
            4 * r * (x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3) := by ring
        rw [hsub_y0, hsub_y1, hid_lhs] at hlin
        nlinarith
      have hr_lt : r < 1 := lt_of_le_of_ne hr_le hr_ne
      have hr4_lt : r ^ 4 < 1 := pow_lt_one₀ hr_pos.le hr_lt (by norm_num)
      have hid_fy : y 0 ^ 3 * y 1 + y 0 * y 1 ^ 3 =
          r ^ 4 * (x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3) := by
        rw [hsub_y0, hsub_y1]
        ring
      rw [hid_fy]
      have hpos_fx : 0 < x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3 := by positivity
      nlinarith
    · have hrat := katz_quartic_ratio_ineq hs hst
      have hlin_st : x 0 ^ 3 * y 0 * (3 * s + s ^ 3 + (1 + 3 * s ^ 2) * t) ≤
          4 * x 0 ^ 4 * (s + s ^ 3) := by
        have hs' : x 1 = s * x 0 := by dsimp [s]; field_simp [hx0.ne']
        have ht' : y 1 = t * y 0 := by dsimp [t]; field_simp [hy0.ne']
        have h1 : x 0 ^ 3 * y 0 * (3 * s + s ^ 3 + (1 + 3 * s ^ 2) * t) =
            (3 * x 0 ^ 2 * x 1 + x 1 ^ 3) * y 0 + (x 0 ^ 3 + 3 * x 0 * x 1 ^ 2) * y 1 := by
          rw [hs', ht']; ring
        have h2 : 4 * x 0 ^ 4 * (s + s ^ 3) = 4 * (x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3) := by
          rw [hs']; ring
        rw [h1, h2]
        exact hlin
      have hpow : (x 0 ^ 3 * y 0 * (3 * s + s ^ 3 + (1 + 3 * s ^ 2) * t)) ^ 4 ≤
          (4 * x 0 ^ 4 * (s + s ^ 3)) ^ 4 := by
        refine pow_le_pow_left₀ ?_ hlin_st 4
        positivity
      have hmul : (t + t ^ 3) * (x 0 ^ 3 * y 0 * (3 * s + s ^ 3 + (1 + 3 * s ^ 2) * t)) ^ 4 ≤
          (t + t ^ 3) * (4 * x 0 ^ 4 * (s + s ^ 3)) ^ 4 :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      have hfx : x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3 = x 0 ^ 4 * (s + s ^ 3) := by
        have hs' : x 1 = s * x 0 := by dsimp [s]; field_simp [hx0.ne']
        rw [hs']; ring
      have hfy : y 0 ^ 3 * y 1 + y 0 * y 1 ^ 3 = y 0 ^ 4 * (t + t ^ 3) := by
        have ht' : y 1 = t * y 0 := by dsimp [t]; field_simp [hy0.ne']
        rw [ht']; ring
      have h_lhs_id : (t + t ^ 3) * (x 0 ^ 3 * y 0 * (3 * s + s ^ 3 + (1 + 3 * s ^ 2) * t)) ^ 4 =
          x 0 ^ 12 * (y 0 ^ 4 * (t + t ^ 3)) * (3 * s + s ^ 3 + (1 + 3 * s ^ 2) * t) ^ 4 := by
        ring
      have h_rhs_id : (t + t ^ 3) * (4 * x 0 ^ 4 * (s + s ^ 3)) ^ 4 =
          x 0 ^ 12 * (x 0 ^ 4 * (s + s ^ 3)) * (256 * (s + s ^ 3) ^ 3 * (t + t ^ 3)) := by
        ring
      rw [h_lhs_id, h_rhs_id, ← hfx, ← hfy] at hmul
      let D : ℝ := x 0 ^ 12 * (3 * s + s ^ 3 + (1 + 3 * s ^ 2) * t) ^ 4
      have hden : 0 < D := by positivity
      have hpos_fx : 0 < x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3 := by positivity
      have h_strict : x 0 ^ 12 * (x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3) *
          (256 * (s + s ^ 3) ^ 3 * (t + t ^ 3)) <
          x 0 ^ 12 * (x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3) *
            (3 * s + s ^ 3 + (1 + 3 * s ^ 2) * t) ^ 4 :=
        mul_lt_mul_of_pos_left hrat (by positivity)
      have hlt_prod : x 0 ^ 12 * (y 0 ^ 3 * y 1 + y 0 * y 1 ^ 3) *
          (3 * s + s ^ 3 + (1 + 3 * s ^ 2) * t) ^ 4 <
          x 0 ^ 12 * (x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3) *
            (3 * s + s ^ 3 + (1 + 3 * s ^ 2) * t) ^ 4 :=
        lt_of_le_of_lt hmul h_strict
      have h_cancel := mul_lt_mul_of_pos_left hlt_prod (inv_pos.2 hden)
      have hlhs_eq : D⁻¹ * (x 0 ^ 12 * (y 0 ^ 3 * y 1 + y 0 * y 1 ^ 3) *
          (3 * s + s ^ 3 + (1 + 3 * s ^ 2) * t) ^ 4) =
          y 0 ^ 3 * y 1 + y 0 * y 1 ^ 3 := by
        dsimp only [D]; field_simp [hden.ne']
      have hrhs_eq : D⁻¹ * (x 0 ^ 12 * (x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3) *
          (3 * s + s ^ 3 + (1 + 3 * s ^ 2) * t) ^ 4) =
          x 0 ^ 3 * x 1 + x 0 * x 1 ^ 3 := by
        dsimp only [D]; field_simp [hden.ne']
      linarith [hlhs_eq, hrhs_eq, h_cancel]
  simpa [katznerSol_apply] using neg_lt_neg hgoal

/-- `katznerSol` is strictly quasiconvex on `ℝ^2_{++}` (`LI4.tex` line 811). -/
theorem strictQuasiconvexOn_katznerSol :
    StrictQuasiconvexOn ℝ (posOrthant 2) katznerSol := by
  rw [strictQuasiconvexOn_iff_Ioo]
  refine ⟨convex_posOrthant 2, fun x hx y hy hne t ht ↦ ?_⟩
  let z : EuclideanSpace ℝ (Fin 2) := (1 - t) • x + t • y
  have hz : z ∈ posOrthant 2 :=
    (convex_posOrthant 2) hx hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
  have hzx : z ≠ x := fun heq ↦
    (smul_eq_zero.1 (show t • (y - x) = 0 by
      rw [show t • (y - x) = z - x by simp only [z]; module, heq, sub_self])).elim
      ht.1.ne' (fun h ↦ hne (sub_eq_zero.1 h).symm)
  have hzy : z ≠ y := fun heq ↦
    (smul_eq_zero.1 (show (1 - t) • (x - y) = 0 by
      rw [show (1 - t) • (x - y) = z - y by simp only [z]; module, heq, sub_self])).elim
      (sub_pos.2 ht.2).ne' (fun h ↦ hne (sub_eq_zero.1 h))
  have hcomb : ⟪katznerField z, z⟫ =
      (1 - t) * ⟪katznerField z, x⟫ + t * ⟪katznerField z, y⟫ := by
    simp only [z, inner_add_right, inner_smul_right]
  by_cases hzx_in : ⟪katznerField z, z⟫ ≤ ⟪katznerField z, x⟫
  · exact (katzner_inner_ge_implies_lt hz hx hzx hzx_in).trans_le (le_max_left _ _)
  · push Not at hzx_in
    have hzy_in : ⟪katznerField z, z⟫ ≤ ⟪katznerField z, y⟫ := by
      have h1 : (1 - t) * ⟪katznerField z, x⟫ < (1 - t) * ⟪katznerField z, z⟫ :=
        mul_lt_mul_of_pos_left hzx_in (sub_pos.2 ht.2)
      have h2 : t * ⟪katznerField z, z⟫ < t * ⟪katznerField z, y⟫ := by
        linarith [hcomb]
      exact (lt_of_mul_lt_mul_left h2 ht.1.le).le
    exact (katzner_inner_ge_implies_lt hz hy hzy hzy_in).trans_le (le_max_right _ _)

/-- Katzner's field satisfies condition `(I)` of Proposition 3: local strict
semimonotonicity on `ℝ^2_{++}`. -/
theorem hasLocalStrictSemimonotoneField_katznerField :
    HasLocalStrictSemimonotoneField (posOrthant 2) katznerField := by
  intro xStar hxStar
  refine ⟨posOrthant 2, isOpen_posOrthant 2, hxStar, fun x hx y hy hne hxy ↦ ?_⟩
  by_contra! hyx
  have h1 := katzner_inner_ge_implies_lt hx hy hne hxy
  have h2 := katzner_inner_ge_implies_lt hy hx hne.symm hyx
  exact lt_asymm h1 h2

/-- Condition `(III)` of Proposition 3 holds for Katzner's field: every regular
solution on a convex subdomain of `ℝ^2_{++}` is strictly quasiconvex. -/
theorem allRegularSolutionsStrictQuasiconvex_katznerField :
    AllRegularSolutionsStrictQuasiconvex (posOrthant 2) katznerField :=
  allRegularSolutionsStrictQuasiconvex_of_hasLocalStrictSemimonotoneField
    (isOpen_posOrthant 2) locallyLipschitzOn_katznerField
    (fun _ hx ↦ katznerField_ne_zero hx) hasLocalStrictSemimonotoneField_katznerField

/-- Katzner's field violates condition `(II)` of Proposition 3, as at `x = (1, 1)`
in direction `v = (-1, 1)` we have `⟪g x, v⟫ = 0` and `limsup_{t → 0⁺} t⁻¹ ⟪v, g (x + t v)⟫ = 0`
(`LI4.tex` lines 814-820). -/
theorem not_hasPosTangentialLimsup_katznerField :
    ¬ HasPosTangentialLimsup (posOrthant 2) katznerField := by
  intro hpos
  let x₀ : EuclideanSpace ℝ (Fin 2) := katzVec2 1 1
  let v₀ : EuclideanSpace ℝ (Fin 2) := katzVec2 (-1) 1
  have hx₀ : x₀ ∈ posOrthant 2 := by
    intro i; fin_cases i <;> simp [x₀, katzVec2]
  have hv₀ : v₀ ≠ 0 := by
    intro h0
    have hval := congrArg (fun v ↦ v 0) h0
    simp [v₀] at hval
  have hperp : ⟪katznerField x₀, v₀⟫ = 0 := by
    rw [katz_inner_vec2, katznerField_apply_zero, katznerField_apply_one]
    simp [x₀, v₀]
  have hlt := hpos x₀ hx₀ v₀ hperp hv₀
  have hslope_eq : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ * ⟪v₀, katznerField (x₀ + t • v₀)⟫ = 8 * t ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_ne : t ≠ 0 := ne_of_gt ht
    have hx_t0 : (x₀ + t • v₀) 0 = 1 - t := by simp [x₀, v₀]; ring
    have hx_t1 : (x₀ + t • v₀) 1 = 1 + t := by simp [x₀, v₀]
    rw [katz_inner_vec2, katznerField_apply_zero, katznerField_apply_one, hx_t0, hx_t1]
    simp only [v₀, katzVec2_apply_zero, katzVec2_apply_one]
    field_simp [ht_ne]
    ring
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * ⟪v₀, katznerField (x₀ + t • v₀)⟫)
      (𝓝[>] 0) (𝓝 0) := by
    refine Tendsto.congr' (EventuallyEq.symm hslope_eq) ?_
    have hc : Continuous (fun t : ℝ ↦ 8 * t ^ 2) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hlimsup : limsup (fun t : ℝ ↦ t⁻¹ * ⟪v₀, katznerField (x₀ + t • v₀)⟫) (𝓝[>] 0) = 0 :=
    htend.limsup_eq
  linarith

/-- Summary of Appendix A.3 (`LI4.tex` lines 803-820): `katznerField` is smooth, nowhere zero,
locally Lipschitz, and Jacobi-integrable on `ℝ^2_{++}`, admits `katznerSol` as a strictly
quasiconvex regular solution, satisfies `(I)` and `(III)` of Proposition 3, yet
violates `(II)` (`HasPosTangentialLimsup`). -/
theorem katzner_counterexample :
    IsOpen (posOrthant 2) ∧
    LocallyLipschitzOn (posOrthant 2) katznerField ∧
    (∀ x ∈ posOrthant 2, katznerField x ≠ 0) ∧
    SatisfiesJacobi (posOrthant 2) katznerField ∧
    IsRegularSolution (posOrthant 2) katznerField (posOrthant 2) katznerSol ∧
    StrictQuasiconvexOn ℝ (posOrthant 2) katznerSol ∧
    HasLocalStrictSemimonotoneField (posOrthant 2) katznerField ∧
    AllRegularSolutionsStrictQuasiconvex (posOrthant 2) katznerField ∧
    ¬ HasPosTangentialLimsup (posOrthant 2) katznerField :=
  ⟨isOpen_posOrthant 2, locallyLipschitzOn_katznerField, fun _ hx ↦ katznerField_ne_zero hx,
    satisfiesJacobi_katznerField, isRegularSolution_katznerSol, strictQuasiconvexOn_katznerSol,
    hasLocalStrictSemimonotoneField_katznerField, allRegularSolutionsStrictQuasiconvex_katznerField,
    not_hasPosTangentialLimsup_katznerField⟩

end CounterexampleProperties

end TotalDiffEq

end Papers.arxiv_2512_24218

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav Goncharov, "An easier way to
   compute 2-cocycles coming from a reduction for semidirect products", arXiv:2509.16169v2,
   https://arxiv.org/abs/2509.16169, DOI: https://doi.org/10.1016/j.geomphys.2026.105878.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16169.TrigModeReduction

import Mathlib.Basic.Complex.Basic

/-!
# Complexified Mode Classification and Algebraic `H^2(\mathfrak{g}_{\mathrm{trig}}, \mathbb{R})`

This module solves the complexified mode equations for `2`-cocycles reduced by
`Papers.arxiv_2509_16169.TrigModeReduction` and proves the algebraic cohomology basis theorem
on `\mathfrak{g}_{\mathrm{trig}}`:

* `Papers.arxiv_2509_16169.decomposeCocycleData` and `decomposeCocycleData_props`: explicit
  extraction of `(\lambda_1, \lambda_2, \lambda_3)` and `\beta = \beta_1 + \beta_2 + \beta_3`
  together with vanishing of the remainder `B_0` on `\mathfrak{g}_{\mathrm{trig}}`.
* `Papers.arxiv_2509_16169.diffBorelTrig_twoCocycle_cohomologous_combinedCocycle`: every
  algebraic `2`-cocycle on `\mathfrak{g}_{\mathrm{trig}}` is cohomologous to the restriction of
  `combinedCocycle l₁ l₂ l₃` for a unique triple `(l₁, l₂, l₃) : ℝ × ℝ × ℝ`.
-/

public section

open Filter Function LieAlgebra.Virasoro LieModule.Cohomology MeasureTheory Module
open scoped Real

namespace Papers.arxiv_2509_16169

/-- Underlying `ℝ`-bilinear alternating map of a `twoCocycle`. -/
noncomputable def twoCocycleBilin {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (c : twoCocycle ℝ L (TrivialLieModule ℝ L ℝ)) : L →ₗ[ℝ] L →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ realTwoCochainEval c.1 u v
      map_add' := fun v₁ v₂ ↦ by simp
      map_smul' := fun r v ↦ by simp }
  map_add' u₁ u₂ := by ext v; simp
  map_smul' r u := by ext v; simp

theorem twoCocycleBilin_apply {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (c : twoCocycle ℝ L (TrivialLieModule ℝ L ℝ)) (u v : L) :
    twoCocycleBilin c u v = realTwoCochainEval c.1 u v := by rfl

/-- Complexified `2`-cochain evaluation `B(u₁ + i u₂, v₁ + i v₂)`. -/
private noncomputable def cEval (B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ)
    (u v : DiffBorelLieAlg × DiffBorelLieAlg) : ℂ :=
  ⟨B u.1 v.1 - B u.2 v.2, B u.1 v.2 + B u.2 v.1⟩

/-- Complexified Lie bracket `[(u₁, u₂), (v₁, v₂)]`. -/
private noncomputable def cBracket (u v : DiffBorelLieAlg × DiffBorelLieAlg) :
    DiffBorelLieAlg × DiffBorelLieAlg :=
  (⁅u.1, v.1⁆ - ⁅u.2, v.2⁆, ⁅u.1, v.2⁆ + ⁅u.2, v.1⁆)

private theorem cEval_skew {B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ}
    (halt : ∀ x ∈ DiffBorelTrigLieAlg, B x x = 0)
    {u v : DiffBorelLieAlg × DiffBorelLieAlg}
    (hu : u.1 ∈ DiffBorelTrigLieAlg ∧ u.2 ∈ DiffBorelTrigLieAlg)
    (hv : v.1 ∈ DiffBorelTrigLieAlg ∧ v.2 ∈ DiffBorelTrigLieAlg) :
    cEval B u v = -cEval B v u := by
  apply Complex.ext <;> simp only [cEval, Complex.neg_re, Complex.neg_im]
  · linarith [skew_on_trig halt hu.1 hv.1, skew_on_trig halt hu.2 hv.2]
  · linarith [skew_on_trig halt hu.1 hv.2, skew_on_trig halt hu.2 hv.1]

private theorem cEval_cocycle {B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ}
    (hcoc : ∀ x ∈ DiffBorelTrigLieAlg, ∀ y ∈ DiffBorelTrigLieAlg, ∀ z ∈ DiffBorelTrigLieAlg,
      B x ⁅y, z⁆ = B ⁅x, y⁆ z + B y ⁅x, z⁆)
    {x y z : DiffBorelLieAlg × DiffBorelLieAlg}
    (hx : x.1 ∈ DiffBorelTrigLieAlg ∧ x.2 ∈ DiffBorelTrigLieAlg)
    (hy : y.1 ∈ DiffBorelTrigLieAlg ∧ y.2 ∈ DiffBorelTrigLieAlg)
    (hz : z.1 ∈ DiffBorelTrigLieAlg ∧ z.2 ∈ DiffBorelTrigLieAlg) :
    cEval B x (cBracket y z) = cEval B (cBracket x y) z + cEval B y (cBracket x z) := by
  apply Complex.ext
  · simp only [cEval, cBracket, Complex.add_re, map_sub, map_add, LinearMap.sub_apply,
      LinearMap.add_apply]
    linarith [hcoc x.1 hx.1 y.1 hy.1 z.1 hz.1, hcoc x.1 hx.1 y.2 hy.2 z.2 hz.2,
      hcoc x.2 hx.2 y.1 hy.1 z.2 hz.2, hcoc x.2 hx.2 y.2 hy.2 z.1 hz.1]
  · simp only [cEval, cBracket, Complex.add_im, map_sub, map_add, LinearMap.sub_apply,
      LinearMap.add_apply]
    linarith [hcoc x.1 hx.1 y.1 hy.1 z.2 hz.2, hcoc x.1 hx.1 y.2 hy.2 z.1 hz.1,
      hcoc x.2 hx.2 y.1 hy.1 z.1 hz.1, hcoc x.2 hx.2 y.2 hy.2 z.2 hz.2]

private theorem cEval_I_smul_left (B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ)
    (r : ℝ) (u v : DiffBorelLieAlg × DiffBorelLieAlg) :
    cEval B ((-r) • u.2, r • u.1) v = Complex.I * (r : ℂ) * cEval B u v := by
  apply Complex.ext <;>
    simp only [cEval, neg_smul, map_neg, map_smul, LinearMap.neg_apply, LinearMap.smul_apply,
      smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im] <;>
    ring

private theorem cEval_I_smul_right (B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ)
    (r : ℝ) (u v : DiffBorelLieAlg × DiffBorelLieAlg) :
    cEval B u ((-r) • v.2, r • v.1) = Complex.I * (r : ℂ) * cEval B u v := by
  apply Complex.ext <;>
    simp only [cEval, neg_smul, map_neg, map_smul,
      smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im] <;>
    ring

private noncomputable def cL (m : ℤ) : DiffBorelLieAlg × DiffBorelLieAlg := (modeLc m, modeLs m)
private noncomputable def cH (m : ℤ) : DiffBorelLieAlg × DiffBorelLieAlg := (modeHc m, modeHs m)

private theorem modeLs_zero : modeLs 0 = 0 := by
  ext : 1
  · simp [modeLs_left]
  · simp [modeLs_right, sinNVect_zero]

private theorem modeHs_zero : modeHs 0 = 0 := by
  ext : 1
  · ext : 1; apply LoopBorelAlg.ext_entries <;> simp
  · simp

private theorem cL_mem_trig (m : ℤ) :
    (cL m).1 ∈ DiffBorelTrigLieAlg ∧ (cL m).2 ∈ DiffBorelTrigLieAlg :=
  ⟨modeLc_mem_trig m, modeLs_mem_trig m⟩

private theorem cH_mem_trig (m : ℤ) :
    (cH m).1 ∈ DiffBorelTrigLieAlg ∧ (cH m).2 ∈ DiffBorelTrigLieAlg :=
  ⟨modeHc_mem_trig m, modeHs_mem_trig m⟩

private theorem cBracket_cL_cL (m n : ℤ) :
    cBracket (cL m) (cL n) = (-((n - m : ℤ) : ℝ) • (cL (m + n)).2,
      ((n - m : ℤ) : ℝ) • (cL (m + n)).1) := by
  have hc : ∀ k : ℤ, ∀ θ : ℝ,
      deriv (cosNVect k).toFun θ = -(k : ℝ) * Real.sin (k * θ) := fun k θ ↦ by
    rw [← SmoothCircleVect.derivVect_apply, derivVect_cosNVect]
    simp [sinNVect_apply]
  have hs : ∀ k : ℤ, ∀ θ : ℝ,
      deriv (sinNVect k).toFun θ = (k : ℝ) * Real.cos (k * θ) := fun k θ ↦ by
    rw [← SmoothCircleVect.derivVect_apply, derivVect_sinNVect]
    simp [cosNVect_apply]
  ext : 1
  · ext : 1
    · ext : 1
      apply LoopBorelAlg.ext_entries <;> simp [cBracket, cL]
    · ext θ
      suffices (cosNVect m θ * (-(n : ℝ) * Real.sin (n * θ)) -
            (-(m : ℝ) * Real.sin (m * θ)) * cosNVect n θ) -
          (sinNVect m θ * ((n : ℝ) * Real.cos (n * θ)) -
            ((m : ℝ) * Real.cos (m * θ)) * sinNVect n θ) =
          -((n - m : ℤ) : ℝ) * Real.sin (((m + n : ℤ) : ℝ) * θ) by
        simpa [cBracket, cL, SmoothCircleVect.lie_apply, hc, hs, sinNVect_apply] using this
      simp only [cosNVect_apply, sinNVect_apply]
      have harg : ((m + n : ℤ) : ℝ) * θ = (m : ℝ) * θ + (n : ℝ) * θ := by push_cast; ring
      rw [harg, Real.sin_add]
      push_cast
      ring
  · ext : 1
    · ext : 1
      apply LoopBorelAlg.ext_entries <;> simp [cBracket, cL]
    · ext θ
      suffices (cosNVect m θ * ((n : ℝ) * Real.cos (n * θ)) -
            (-(m : ℝ) * Real.sin (m * θ)) * sinNVect n θ) +
          (sinNVect m θ * (-(n : ℝ) * Real.sin (n * θ)) -
            ((m : ℝ) * Real.cos (m * θ)) * cosNVect n θ) =
          ((n - m : ℤ) : ℝ) * Real.cos (((m + n : ℤ) : ℝ) * θ) by
        simpa [cBracket, cL, SmoothCircleVect.lie_apply, hc, hs, cosNVect_apply] using this
      simp only [cosNVect_apply, sinNVect_apply]
      have harg : ((m + n : ℤ) : ℝ) * θ = (m : ℝ) * θ + (n : ℝ) * θ := by push_cast; ring
      rw [harg, Real.cos_add]
      push_cast
      ring

private theorem cBracket_cL_cH (m n : ℤ) :
    cBracket (cL m) (cH n) = ((-(n : ℝ)) • (cH (m + n)).2, (n : ℝ) • (cH (m + n)).1) := by
  ext : 1
  · ext : 1
    · ext : 1
      apply LoopBorelAlg.ext_entries
      · ext θ
        suffices -((n : ℝ) * (cosNVect m θ * sinNVect n θ)) -
            (n : ℝ) * (sinNVect m θ * cosNVect n θ) =
            -(n : ℝ) * sinNVect (m + n) θ by
          simpa [cBracket, cL, cH] using this
        simp only [cosNVect_apply, sinNVect_apply]
        have harg : ((m + n : ℤ) : ℝ) * θ = (m : ℝ) * θ + (n : ℝ) * θ := by push_cast; ring
        rw [harg, Real.sin_add]
        ring
      · simp [cBracket, cL, cH]
    · simp [cBracket, cL, cH]
  · ext : 1
    · ext : 1
      apply LoopBorelAlg.ext_entries
      · ext θ
        suffices (n : ℝ) * (cosNVect m θ * cosNVect n θ) -
            (n : ℝ) * (sinNVect m θ * sinNVect n θ) =
            (n : ℝ) * cosNVect (m + n) θ by
          simpa [cBracket, cL, cH, sub_eq_add_neg] using this
        simp only [cosNVect_apply, sinNVect_apply]
        have harg : ((m + n : ℤ) : ℝ) * θ = (m : ℝ) * θ + (n : ℝ) * θ := by push_cast; ring
        rw [harg, Real.cos_add]
        ring
      · simp [cBracket, cL, cH]
    · simp [cBracket, cL, cH]

private theorem cBracket_cH_cH (m n : ℤ) : cBracket (cH m) (cH n) = (0, 0) := by
  ext : 1
  · ext : 1
    · ext : 1; apply LoopBorelAlg.ext_entries <;> simp [cBracket, cH]
    · simp [cBracket, cH]
  · ext : 1
    · ext : 1; apply LoopBorelAlg.ext_entries <;> simp [cBracket, cH]
    · simp [cBracket, cH]

private theorem circleIntegral_cosNVect (n : ℤ) :
    circleIntegral (cosNVect n) = if n = 0 then 2 * Real.pi else 0 := by
  split_ifs with hn
  · subst hn; simp
  · have hm := meanVal_cosNVect hn
    rw [meanVal_def] at hm
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have : (1 / (2 * Real.pi)) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hm).resolve_left this

private theorem circleIntegral_sinNVect (n : ℤ) : circleIntegral (sinNVect n) = 0 := by
  have hm := meanVal_sinNVect n
  rw [meanVal_def] at hm
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have : (1 / (2 * Real.pi)) ≠ 0 := by positivity
  exact (mul_eq_zero.mp hm).resolve_left this

private theorem circleIntegral_cosNVect_mul_neg {m : ℤ} (hm : m ≠ 0) :
    circleIntegral (SmoothCircleVect.mulVect (cosNVect m) (cosNVect (-m))) = Real.pi := by
  rw [mulVect_cosNVect_cosNVect, circleIntegral_smul, circleIntegral_add,
    circleIntegral_cosNVect, circleIntegral_cosNVect]
  have h1 : m + -m = 0 := by ring
  simp [h1, hm]

private theorem circleIntegral_sinNVect_mul_neg {m : ℤ} (hm : m ≠ 0) :
    circleIntegral (SmoothCircleVect.mulVect (sinNVect m) (sinNVect (-m))) = -Real.pi := by
  rw [mulVect_sinNVect_sinNVect, circleIntegral_smul, circleIntegral_sub,
    circleIntegral_cosNVect, circleIntegral_cosNVect]
  have h1 : m + -m = 0 := by ring
  simp [h1, hm]

private theorem circleIntegral_cosNVect_mul_sinNVect (m n : ℤ) :
    circleIntegral (SmoothCircleVect.mulVect (cosNVect m) (sinNVect n)) = 0 := by
  rw [mulVect_cosNVect_sinNVect, circleIntegral_smul, circleIntegral_sub,
    circleIntegral_sinNVect, circleIntegral_sinNVect]
  ring

private theorem circleIntegral_sinNVect_mul_cosNVect (m n : ℤ) :
    circleIntegral (SmoothCircleVect.mulVect (sinNVect m) (cosNVect n)) = 0 := by
  rw [mulVect_comm, circleIntegral_cosNVect_mul_sinNVect]

private theorem cEval_cocycleC1_cH_one :
    cEval (twoCocycleBilin cocycleC1) (cH 1) (cH (-1)) = -(2 * Real.pi) * Complex.I := by
  have hc1 := circleIntegral_cosNVect_mul_neg (one_ne_zero : (1 : ℤ) ≠ 0)
  have hs1 := circleIntegral_sinNVect_mul_neg (one_ne_zero : (1 : ℤ) ≠ 0)
  simp only [cosNVect_neg, sinNVect_neg, mulVect_neg, circleIntegral_neg] at hc1 hs1
  apply Complex.ext
  · simp only [cEval, cH, modeHc_neg, modeHs_neg, map_neg,
      twoCocycleBilin_apply, realTwoCochainEval_cocycleC1, modeHc_diag, modeHs_diag,
      derivVect_cosNVect, derivVect_sinNVect, mulVect_smul, circleIntegral_smul,
      circleIntegral_cosNVect_mul_sinNVect, circleIntegral_sinNVect_mul_cosNVect]
    simp
  · simp only [cEval, cH, modeHc_neg, modeHs_neg, map_neg,
      twoCocycleBilin_apply, realTwoCochainEval_cocycleC1, modeHc_diag, modeHs_diag,
      derivVect_cosNVect, derivVect_sinNVect, mulVect_smul, circleIntegral_smul,
      Int.cast_one, neg_mul, one_mul, hc1, hs1]
    simp; ring

private theorem cEval_cocycleC1_cL_cH (m n : ℤ) :
    cEval (twoCocycleBilin cocycleC1) (cL m) (cH n) = 0 := by
  apply Complex.ext <;>
    simp only [cEval, cL, cH, twoCocycleBilin_apply, realTwoCochainEval_cocycleC1,
      modeLc_left, modeLs_left, LoopBorelAlgOp.unop_zero, LoopBorelAlg.diag_zero,
      zero_mulVect, circleIntegral_zero, sub_self, add_zero, Complex.zero_re, Complex.zero_im]

private theorem cEval_cocycleC1_cL_cL (m n : ℤ) :
    cEval (twoCocycleBilin cocycleC1) (cL m) (cL n) = 0 := by
  apply Complex.ext <;>
    simp only [cEval, cL, twoCocycleBilin_apply, realTwoCochainEval_cocycleC1,
      modeLc_left, modeLs_left, LoopBorelAlgOp.unop_zero, LoopBorelAlg.diag_zero,
      zero_mulVect, circleIntegral_zero, sub_self, add_zero, Complex.zero_re, Complex.zero_im]

private theorem cEval_cocycleC2_cH_cH (m n : ℤ) :
    cEval (twoCocycleBilin cocycleC2) (cH m) (cH n) = 0 := by
  apply Complex.ext <;>
    simp only [cEval, cH, twoCocycleBilin_apply, realTwoCochainEval_cocycleC2,
      modeHc_right, modeHs_right, derivVect_zero, zero_mulVect, sub_self,
      circleIntegral_zero, add_zero, Complex.zero_re, Complex.zero_im]

private theorem cEval_cocycleC2_cL_cH_one :
    cEval (twoCocycleBilin cocycleC2) (cL 1) (cH (-1)) = -(2 * Real.pi) := by
  have hc1 := circleIntegral_cosNVect_mul_neg (one_ne_zero : (1 : ℤ) ≠ 0)
  have hs1 := circleIntegral_sinNVect_mul_neg (one_ne_zero : (1 : ℤ) ≠ 0)
  simp only [cosNVect_neg, sinNVect_neg, mulVect_neg, circleIntegral_neg] at hc1 hs1
  apply Complex.ext
  · simp only [cEval, cL, cH, modeHc_neg, modeHs_neg, map_neg,
      twoCocycleBilin_apply, realTwoCochainEval_cocycleC2, modeLc_right, modeLs_right,
      modeHc_right, modeHs_right, modeHc_diag, modeHs_diag, derivVect_zero, zero_mulVect,
      sub_zero, derivVect_cosNVect, derivVect_sinNVect,
      Int.cast_one, one_smul, neg_smul, neg_mulVect,
      circleIntegral_neg, hc1, hs1]
    simp; ring
  · simp only [cEval, cL, cH, modeHc_neg, modeHs_neg, map_neg,
      twoCocycleBilin_apply, realTwoCochainEval_cocycleC2, modeLc_right, modeLs_right,
      modeHc_right, modeHs_right, modeHc_diag, modeHs_diag, derivVect_zero, zero_mulVect,
      sub_zero, derivVect_cosNVect, derivVect_sinNVect,
      Int.cast_one, one_smul, neg_smul, neg_mulVect,
      circleIntegral_neg, circleIntegral_cosNVect_mul_sinNVect,
      circleIntegral_sinNVect_mul_cosNVect]
    simp

private theorem cEval_cocycleC2_cL_cL (m n : ℤ) :
    cEval (twoCocycleBilin cocycleC2) (cL m) (cL n) = 0 := by
  apply Complex.ext <;>
    simp only [cEval, cL, twoCocycleBilin_apply, realTwoCochainEval_cocycleC2,
      modeLc_left, modeLs_left, LoopBorelAlgOp.unop_zero, LoopBorelAlg.diag_zero,
      mulVect_zero, sub_self, circleIntegral_zero, add_zero, Complex.zero_re, Complex.zero_im]

private theorem cEval_gelfandFuchs_cH_cH (m n : ℤ) :
    cEval (twoCocycleBilin gelfandFuchsCocycle) (cH m) (cH n) = 0 := by
  apply Complex.ext <;>
    simp only [cEval, cH, twoCocycleBilin_apply, realTwoCochainEval_gelfandFuchsCocycle,
      modeHc_right, modeHs_right, derivVect_zero, zero_mulVect, sub_self,
      circleIntegral_zero, add_zero, Complex.zero_re, Complex.zero_im]

private theorem cEval_gelfandFuchs_cL_cH (m n : ℤ) :
    cEval (twoCocycleBilin gelfandFuchsCocycle) (cL m) (cH n) = 0 := by
  apply Complex.ext <;>
    simp only [cEval, cL, cH, twoCocycleBilin_apply, realTwoCochainEval_gelfandFuchsCocycle,
      modeHc_right, modeHs_right, derivVect_zero, mulVect_zero, sub_self,
      circleIntegral_zero, add_zero, Complex.zero_re, Complex.zero_im]

private theorem cEval_gelfandFuchs_cL_neg (m : ℤ) :
    cEval (twoCocycleBilin gelfandFuchsCocycle) (cL m) (cL (-m)) =
      (4 * Real.pi * (m : ℝ) ^ 3) * Complex.I := by
  by_cases hm : m = 0
  · subst hm
    apply Complex.ext <;>
      simp only [cEval, cL, twoCocycleBilin_apply, gelfandFuchsCocycle_eq_two_mul,
        modeLc_right, modeLs_right, cosNVect_zero, sinNVect_zero, derivVect_constCircleVect,
        derivVect_zero, mulVect_zero, circleIntegral_zero, mul_zero, sub_self, add_zero, neg_zero]
    all_goals simp
  · have hcm := circleIntegral_cosNVect_mul_neg hm
    have hsm := circleIntegral_sinNVect_mul_neg hm
    simp only [cosNVect_neg, sinNVect_neg, mulVect_neg, circleIntegral_neg] at hcm hsm
    have hsm' : circleIntegral (SmoothCircleVect.mulVect (sinNVect m) (sinNVect m)) = Real.pi := by
      linarith
    rw [show (4 * Real.pi * (m : ℝ) ^ 3 : ℂ) * Complex.I =
      (((4 * Real.pi * (m : ℝ) ^ 3 : ℝ) : ℂ)) * Complex.I by push_cast; rfl]
    apply Complex.ext
    · simp only [cEval, cL, modeLc_neg, modeLs_neg, map_neg,
        twoCocycleBilin_apply, gelfandFuchsCocycle_eq_two_mul, modeLc_right, modeLs_right,
        derivVect_cosNVect, derivVect_sinNVect, derivVect_smul,
        smul_mulVect, mulVect_smul, circleIntegral_smul,
        circleIntegral_cosNVect_mul_sinNVect, circleIntegral_sinNVect_mul_cosNVect,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    · simp only [cEval, cL, modeLc_neg, modeLs_neg, map_neg,
        twoCocycleBilin_apply, gelfandFuchsCocycle_eq_two_mul, modeLc_right, modeLs_right,
        derivVect_cosNVect, derivVect_sinNVect, derivVect_smul,
        smul_mulVect, mulVect_smul, circleIntegral_smul, hcm, hsm',
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring

private theorem cEval_subCoboundary (B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ)
    (β : Dual ℝ DiffBorelLieAlg) (u v : DiffBorelLieAlg × DiffBorelLieAlg) :
    cEval (subCoboundary B β) u v =
      cEval B u v - ⟨β (cBracket u v).1, β (cBracket u v).2⟩ := by
  apply Complex.ext <;>
    simp only [cEval, cBracket, subCoboundary_apply, map_sub, map_add,
      Complex.sub_re, Complex.sub_im] <;>
    ring

private theorem shiftBeta3_cBracket_cH_one (α₁ α₂ : ℝ) :
    (⟨shiftBeta3 α₁ α₂ (cBracket (cH 1) (cH (-1))).1,
      shiftBeta3 α₁ α₂ (cBracket (cH 1) (cH (-1))).2⟩ : ℂ) = 0 := by
  apply Complex.ext <;> simp [cBracket_cH_cH]

private theorem shiftBeta3_cBracket_cL_cH_one (α₁ α₂ : ℝ) :
    (⟨shiftBeta3 α₁ α₂ (cBracket (cL 1) (cH (-1))).1,
      shiftBeta3 α₁ α₂ (cBracket (cL 1) (cH (-1))).2⟩ : ℂ) = -(α₂ * Complex.I) := by
  rw [cBracket_cL_cH 1 (-1)]
  have h1 : (1 : ℤ) + (-1) = 0 := by ring
  rw [h1]
  have hs0 : shiftBeta3 α₁ α₂ (modeHc 0) = α₂ := by
    simp only [shiftBeta3_apply, modeHc_diag, modeHc_right, cosNVect_zero,
      meanVal_constCircleVect, meanVal_zero, mul_zero, zero_add, mul_one]
  apply Complex.ext
  · simp only [cH, modeHs_zero, smul_zero, map_zero, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · simp only [cH, map_smul, smul_eq_mul, hs0, Int.cast_neg, Int.cast_one,
      Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring

private theorem shiftBeta3_cBracket_cL_neg (α₁ α₂ : ℝ) (m : ℤ) :
    (⟨shiftBeta3 α₁ α₂ (cBracket (cL m) (cL (-m))).1,
      shiftBeta3 α₁ α₂ (cBracket (cL m) (cL (-m))).2⟩ : ℂ) =
      -((2 * (m : ℝ) * α₁) * Complex.I) := by
  rw [cBracket_cL_cL m (-m)]
  have h0 : m + -m = 0 := by ring
  rw [h0]
  have hl0 : shiftBeta3 α₁ α₂ (modeLc 0) = α₁ := by
    simp only [shiftBeta3_apply, modeLc_left, LoopBorelAlgOp.unop_zero, LoopBorelAlg.diag_zero,
      modeLc_right, cosNVect_zero, meanVal_constCircleVect, meanVal_zero,
      mul_one, mul_zero, add_zero]
  rw [show ((2 * (m : ℝ) * α₁ : ℂ) * Complex.I) =
    (((2 * (m : ℝ) * α₁ : ℝ) : ℂ)) * Complex.I by push_cast; rfl]
  apply Complex.ext
  · simp only [cL, modeLs_zero, smul_zero, map_zero, Complex.neg_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · simp only [cL, map_smul, smul_eq_mul, hl0, Int.cast_sub, Int.cast_neg,
      Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring

private theorem combinedCocycle_zeroMean_L0 (l₁ l₂ l₃ : ℝ) (u : DiffBorelLieAlg) :
    twoCocycleBilin (combinedCocycle l₁ l₂ l₃) (modeLc 0) u = 0 := by
  rw [twoCocycleBilin_apply, realTwoCochainEval_combinedCocycle]
  simp

private theorem combinedCocycle_upper_left (l₁ l₂ l₃ : ℝ) {u v : DiffBorelLieAlg}
    (hu : upperProjAlg u = u) :
    twoCocycleBilin (combinedCocycle l₁ l₂ l₃) u v = 0 := by
  have hu' : u = upperProjAlg u := hu.symm
  have hd : LoopBorelAlg.diag u.left.unop = 0 := by rw [hu']; simp
  have hr : u.right = 0 := by rw [hu']; simp
  rw [twoCocycleBilin_apply, realTwoCochainEval_combinedCocycle, hd, hr]
  simp

private theorem cEval_vanish_of_sum_ne_zero
    {B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ}
    (hcoc : ∀ x ∈ DiffBorelTrigLieAlg, ∀ y ∈ DiffBorelTrigLieAlg, ∀ z ∈ DiffBorelTrigLieAlg,
      B x ⁅y, z⁆ = B ⁅x, y⁆ z + B y ⁅x, z⁆)
    (hL0 : ∀ u ∈ DiffBorelTrigLieAlg, zeroMeanPartAlg u = u → B (modeLc 0) u = 0)
    {u v : DiffBorelLieAlg × DiffBorelLieAlg}
    (hu_mem : u.1 ∈ DiffBorelTrigLieAlg ∧ u.2 ∈ DiffBorelTrigLieAlg)
    (hv_mem : v.1 ∈ DiffBorelTrigLieAlg ∧ v.2 ∈ DiffBorelTrigLieAlg)
    (m n : ℤ) (hmn : m + n ≠ 0)
    (hu : cBracket (cL 0) u = (-(m : ℝ) • u.2, (m : ℝ) • u.1))
    (hv : cBracket (cL 0) v = (-(n : ℝ) • v.2, (n : ℝ) • v.1))
    (hzm1 : zeroMeanPartAlg (cBracket u v).1 = (cBracket u v).1)
    (hzm2 : zeroMeanPartAlg (cBracket u v).2 = (cBracket u v).2) :
    cEval B u v = 0 := by
  have h1 := cEval_cocycle hcoc (cL_mem_trig 0) hu_mem hv_mem
  have hbr1 : (cBracket u v).1 ∈ DiffBorelTrigLieAlg :=
    DiffBorelTrigLieAlg.sub_mem (DiffBorelTrigLieAlg.lie_mem hu_mem.1 hv_mem.1)
      (DiffBorelTrigLieAlg.lie_mem hu_mem.2 hv_mem.2)
  have hbr2 : (cBracket u v).2 ∈ DiffBorelTrigLieAlg :=
    DiffBorelTrigLieAlg.add_mem (DiffBorelTrigLieAlg.lie_mem hu_mem.1 hv_mem.2)
      (DiffBorelTrigLieAlg.lie_mem hu_mem.2 hv_mem.1)
  have hlhs : cEval B (cL 0) (cBracket u v) = 0 := by
    have hz1 := hL0 (cBracket u v).1 hbr1 hzm1
    have hz2 := hL0 (cBracket u v).2 hbr2 hzm2
    apply Complex.ext <;>
      simp only [cEval, cL, modeLs_zero, map_zero, LinearMap.zero_apply, hz1, hz2,
        sub_zero, add_zero, Complex.zero_re, Complex.zero_im]
  rw [hlhs, hu, hv, cEval_I_smul_left, cEval_I_smul_right] at h1
  have hcoeff : Complex.I * ((m : ℂ) + (n : ℂ)) * cEval B u v = 0 := by
    linear_combination -h1
  have hmnC : (m : ℂ) + (n : ℂ) ≠ 0 := by exact_mod_cast hmn
  exact (mul_eq_zero.mp hcoeff).resolve_left (mul_ne_zero Complex.I_ne_zero hmnC)

private theorem zeroMeanPartAlg_of_trig_nonzero {k : ℤ} (hk : k ≠ 0)
    (u : DiffBorelLieAlg)
    (hd : LoopBorelAlg.diag u.left.unop ∈ Submodule.span ℝ {cosNVect k, sinNVect k})
    (hu : LoopBorelAlg.upper u.left.unop ∈ Submodule.span ℝ {cosNVect k, sinNVect k})
    (hr : u.right ∈ Submodule.span ℝ {cosNVect k, sinNVect k}) :
    zeroMeanPartAlg u = u := by
  have hzm : ∀ f : SmoothCircleVect,
      f ∈ Submodule.span ℝ {cosNVect k, sinNVect k} → zeroMeanPart f = f := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · ext θ; simp [zeroMeanPart_eq, meanVal_cosNVect hk]
      · ext θ; simp [zeroMeanPart_eq, meanVal_sinNVect k]
    | zero => ext θ; simp [zeroMeanPart_eq]
    | add x y _ _ hx hy =>
      simp only [zeroMeanPart_eq, meanVal_add] at hx hy ⊢
      ext θ
      have hx' := congrArg (fun g : SmoothCircleVect ↦ g θ) hx
      have hy' := congrArg (fun g : SmoothCircleVect ↦ g θ) hy
      simp only [SmoothCircleVect.sub_apply, constCircleVect_apply] at hx' hy' ⊢
      linarith
    | smul r x _ hx =>
      simp only [zeroMeanPart_eq, meanVal_smul] at hx ⊢
      ext θ
      have hx' := congrArg (fun g : SmoothCircleVect ↦ g θ) hx
      simp only [SmoothCircleVect.sub_apply, constCircleVect_apply,
        SmoothCircleVect.smul_apply] at hx' ⊢
      have hm0 : meanVal x = 0 := by linarith
      rw [hm0]
      ring
  ext : 1
  · ext : 1
    apply LoopBorelAlg.ext_entries
    · simpa using hzm _ hd
    · simpa using hzm _ hu
  · simpa using hzm _ hr

private theorem cEval_vanish_cL_cL_ne {B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ}
    (hcoc : ∀ x ∈ DiffBorelTrigLieAlg, ∀ y ∈ DiffBorelTrigLieAlg, ∀ z ∈ DiffBorelTrigLieAlg,
      B x ⁅y, z⁆ = B ⁅x, y⁆ z + B y ⁅x, z⁆)
    (hL0 : ∀ u ∈ DiffBorelTrigLieAlg, zeroMeanPartAlg u = u → B (modeLc 0) u = 0)
    {m n : ℤ} (hmn : m + n ≠ 0) :
    cEval B (cL m) (cL n) = 0 := by
  refine cEval_vanish_of_sum_ne_zero hcoc hL0 (cL_mem_trig m) (cL_mem_trig n) m n hmn ?_ ?_ ?_ ?_
  · simp [cBracket_cL_cL 0 m]
  · simp [cBracket_cL_cL 0 n]
  · rw [cBracket_cL_cL]
    refine zeroMeanPartAlg_of_trig_nonzero hmn _ ?_ ?_ ?_
    · simp [cL]
    · simp [cL]
    · simp only [cL, LieAlgebra.SemiDirectSum.smul_eq_mk, modeLs_right]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Or.inr rfl : sinNVect _ ∈ ({cosNVect _, sinNVect _} : Set SmoothCircleVect)))
  · rw [cBracket_cL_cL]
    refine zeroMeanPartAlg_of_trig_nonzero hmn _ ?_ ?_ ?_
    · simp [cL]
    · simp [cL]
    · simp only [cL, LieAlgebra.SemiDirectSum.smul_eq_mk, modeLc_right]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Or.inl rfl : cosNVect _ ∈ ({cosNVect _, sinNVect _} : Set SmoothCircleVect)))

private theorem cEval_vanish_cL_cH_ne {B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ}
    (hcoc : ∀ x ∈ DiffBorelTrigLieAlg, ∀ y ∈ DiffBorelTrigLieAlg, ∀ z ∈ DiffBorelTrigLieAlg,
      B x ⁅y, z⁆ = B ⁅x, y⁆ z + B y ⁅x, z⁆)
    (hL0 : ∀ u ∈ DiffBorelTrigLieAlg, zeroMeanPartAlg u = u → B (modeLc 0) u = 0)
    {m n : ℤ} (hmn : m + n ≠ 0) :
    cEval B (cL m) (cH n) = 0 := by
  refine cEval_vanish_of_sum_ne_zero hcoc hL0 (cL_mem_trig m) (cH_mem_trig n) m n hmn ?_ ?_ ?_ ?_
  · simp [cBracket_cL_cL 0 m]
  · simp [cBracket_cL_cH 0 n]
  · rw [cBracket_cL_cH]
    refine zeroMeanPartAlg_of_trig_nonzero hmn _ ?_ ?_ ?_
    · simp only [cH, LieAlgebra.SemiDirectSum.smul_eq_mk, LoopBorelAlgOp.unop_smul,
        LoopBorelAlg.diag_smul, modeHs_diag]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Or.inr rfl : sinNVect _ ∈ ({cosNVect _, sinNVect _} : Set SmoothCircleVect)))
    · simp [cH]
    · simp [cH]
  · rw [cBracket_cL_cH]
    refine zeroMeanPartAlg_of_trig_nonzero hmn _ ?_ ?_ ?_
    · simp only [cH, LieAlgebra.SemiDirectSum.smul_eq_mk, LoopBorelAlgOp.unop_smul,
        LoopBorelAlg.diag_smul, modeHc_diag]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Or.inl rfl : cosNVect _ ∈ ({cosNVect _, sinNVect _} : Set SmoothCircleVect)))
    · simp [cH]
    · simp [cH]

private theorem cEval_vanish_cH_cH_ne {B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ}
    (hcoc : ∀ x ∈ DiffBorelTrigLieAlg, ∀ y ∈ DiffBorelTrigLieAlg, ∀ z ∈ DiffBorelTrigLieAlg,
      B x ⁅y, z⁆ = B ⁅x, y⁆ z + B y ⁅x, z⁆)
    (hL0 : ∀ u ∈ DiffBorelTrigLieAlg, zeroMeanPartAlg u = u → B (modeLc 0) u = 0)
    {m n : ℤ} (hmn : m + n ≠ 0) :
    cEval B (cH m) (cH n) = 0 := by
  refine cEval_vanish_of_sum_ne_zero hcoc hL0 (cH_mem_trig m) (cH_mem_trig n) m n hmn ?_ ?_ ?_ ?_
  · simp [cBracket_cL_cH 0 m]
  · simp [cBracket_cL_cH 0 n]
  · rw [cBracket_cH_cH]; exact zeroMeanPartAlg_zero
  · rw [cBracket_cH_cH]; exact zeroMeanPartAlg_zero

private theorem cEval_cL_neg_conj (B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ)
    (m : ℤ) :
    cEval B (cL (-m)) (cH m) = starRingEnd ℂ (cEval B (cL m) (cH (-m))) := by
  apply Complex.ext
  · simp only [cEval, cL, cH, modeLc_neg, modeLs_neg, modeHc_neg, modeHs_neg,
      map_neg, LinearMap.neg_apply, Complex.conj_re]
  · simp only [cEval, cL, cH, modeLc_neg, modeLs_neg, modeHc_neg, modeHs_neg,
      map_neg, LinearMap.neg_apply, Complex.conj_im]
    ring

private theorem cEval_cH_neg_re {B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ}
    (halt : ∀ x ∈ DiffBorelTrigLieAlg, B x x = 0) (m : ℤ) :
    (cEval B (cH m) (cH (-m))).re = 0 := by
  simp only [cEval, cH, modeHc_neg, modeHs_neg, map_neg,
    halt _ (modeHc_mem_trig m), halt _ (modeHs_mem_trig m), neg_zero, sub_self]

private theorem cEval_cL_neg_re {B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ}
    (halt : ∀ x ∈ DiffBorelTrigLieAlg, B x x = 0) (m : ℤ) :
    (cEval B (cL m) (cL (-m))).re = 0 := by
  simp only [cEval, cL, modeLc_neg, modeLs_neg, map_neg,
    halt _ (modeLc_mem_trig m), halt _ (modeLs_mem_trig m), neg_zero, sub_self]

private theorem cEval_cH_neg_recurrence {B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ}
    (hcoc : ∀ x ∈ DiffBorelTrigLieAlg, ∀ y ∈ DiffBorelTrigLieAlg, ∀ z ∈ DiffBorelTrigLieAlg,
      B x ⁅y, z⁆ = B ⁅x, y⁆ z + B y ⁅x, z⁆) (p q : ℤ) :
    (q : ℂ) * cEval B (cH (p + q)) (cH (-(p + q))) =
      ((p + q : ℤ) : ℂ) * cEval B (cH q) (cH (-q)) := by
  have h1 := cEval_cocycle hcoc (cL_mem_trig p) (cH_mem_trig q) (cH_mem_trig (-(p + q)))
  rw [cBracket_cH_cH, show cEval B (cL p) (0, 0) = 0 by
    apply Complex.ext <;>
      simp only [cEval, map_zero, sub_zero, add_zero,
        Complex.zero_re, Complex.zero_im]] at h1
  rw [cBracket_cL_cH, cBracket_cL_cH, cEval_I_smul_left, cEval_I_smul_right] at h1
  have hrw : p + -(p + q) = -q := by ring
  rw [hrw] at h1
  have hcoeff : Complex.I * ((q : ℂ) * cEval B (cH (p + q)) (cH (-(p + q))) -
      ((p + q : ℤ) : ℂ) * cEval B (cH q) (cH (-q))) = 0 := by
    push_cast at h1 ⊢
    linear_combination -h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_left Complex.I_ne_zero)

private theorem cEval_cL_cH_recurrence {B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ}
    (hcoc : ∀ x ∈ DiffBorelTrigLieAlg, ∀ y ∈ DiffBorelTrigLieAlg, ∀ z ∈ DiffBorelTrigLieAlg,
      B x ⁅y, z⁆ = B ⁅x, y⁆ z + B y ⁅x, z⁆) (p q : ℤ) :
    ((q - p : ℤ) : ℂ) * cEval B (cL (p + q)) (cH (-(p + q))) =
      ((p + q : ℤ) : ℂ) * (cEval B (cL q) (cH (-q)) - cEval B (cL p) (cH (-p))) := by
  have h1 := cEval_cocycle hcoc (cL_mem_trig p) (cL_mem_trig q) (cH_mem_trig (-(p + q)))
  rw [cBracket_cL_cH, cBracket_cL_cL, cBracket_cL_cH,
    cEval_I_smul_right, cEval_I_smul_left, cEval_I_smul_right] at h1
  have hq : q + -(p + q) = -p := by ring
  have hp : p + -(p + q) = -q := by ring
  rw [hq, hp] at h1
  have hcoeff : Complex.I * (((q - p : ℤ) : ℂ) * cEval B (cL (p + q)) (cH (-(p + q))) -
      ((p + q : ℤ) : ℂ) * (cEval B (cL q) (cH (-q)) - cEval B (cL p) (cH (-p)))) = 0 := by
    push_cast at h1 ⊢
    linear_combination -h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_left Complex.I_ne_zero)

private theorem cEval_cL_cL_recurrence {B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ}
    (hcoc : ∀ x ∈ DiffBorelTrigLieAlg, ∀ y ∈ DiffBorelTrigLieAlg, ∀ z ∈ DiffBorelTrigLieAlg,
      B x ⁅y, z⁆ = B ⁅x, y⁆ z + B y ⁅x, z⁆) (p q : ℤ) :
    ((q - p : ℤ) : ℂ) * cEval B (cL (p + q)) (cL (-(p + q))) =
      ((q + 2 * p : ℤ) : ℂ) * cEval B (cL q) (cL (-q)) -
      ((p + 2 * q : ℤ) : ℂ) * cEval B (cL p) (cL (-p)) := by
  have h1 := cEval_cocycle hcoc (cL_mem_trig p) (cL_mem_trig q) (cL_mem_trig (-(p + q)))
  rw [cBracket_cL_cL, cBracket_cL_cL, cBracket_cL_cL,
    cEval_I_smul_right, cEval_I_smul_left, cEval_I_smul_right] at h1
  have hq : q + -(p + q) = -p := by ring
  have hp : p + -(p + q) = -q := by ring
  rw [hq, hp] at h1
  have hcoeff : Complex.I * (((q - p : ℤ) : ℂ) * cEval B (cL (p + q)) (cL (-(p + q))) -
      (((q + 2 * p : ℤ) : ℂ) * cEval B (cL q) (cL (-q)) -
        ((p + 2 * q : ℤ) : ℂ) * cEval B (cL p) (cL (-p)))) = 0 := by
    push_cast at h1 ⊢
    linear_combination -h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcoeff).resolve_left Complex.I_ne_zero)

private theorem vanish_modes_of_vanish_low
    {B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ}
    (halt : ∀ x ∈ DiffBorelTrigLieAlg, B x x = 0)
    (hcoc : ∀ x ∈ DiffBorelTrigLieAlg, ∀ y ∈ DiffBorelTrigLieAlg, ∀ z ∈ DiffBorelTrigLieAlg,
      B x ⁅y, z⁆ = B ⁅x, y⁆ z + B y ⁅x, z⁆)
    (hL0 : ∀ u ∈ DiffBorelTrigLieAlg, zeroMeanPartAlg u = u → B (modeLc 0) u = 0)
    (hL0_H0 : B (modeLc 0) (modeHc 0) = 0)
    (hb1 : cEval B (cH 1) (cH (-1)) = 0)
    (ha1 : cEval B (cL 1) (cH (-1)) = 0)
    (hw1 : cEval B (cL 1) (cL (-1)) = 0)
    (hw2 : cEval B (cL 2) (cL (-2)) = 0) :
    (∀ m n : ℤ, cEval B (cL m) (cL n) = 0) ∧
      (∀ m n : ℤ, cEval B (cL m) (cH n) = 0) ∧
      (∀ m n : ℤ, cEval B (cH m) (cH n) = 0) := by
  have hb0 : cEval B (cH 0) (cH 0) = 0 := by
    apply Complex.ext <;>
      simp only [cEval, cH, modeHs_zero, map_zero, LinearMap.zero_apply,
        halt _ (modeHc_mem_trig 0), sub_zero, add_zero, Complex.zero_re, Complex.zero_im]
  have hb_all : ∀ m : ℤ, cEval B (cH m) (cH (-m)) = 0 := fun m ↦ by
    have hr := cEval_cH_neg_recurrence hcoc (m - 1) 1
    have hsm : m - 1 + 1 = m := by ring
    rw [hsm, hb1, mul_zero] at hr
    simpa using hr
  have ha0 : cEval B (cL 0) (cH 0) = 0 := by
    apply Complex.ext <;>
      simp only [cEval, cL, cH, modeLs_zero, modeHs_zero, map_zero, LinearMap.zero_apply,
        hL0_H0, sub_zero, add_zero, Complex.zero_re, Complex.zero_im]
  have han1 : cEval B (cL (-1)) (cH 1) = 0 := by
    rw [cEval_cL_neg_conj, ha1, map_zero]
  have ha2 : cEval B (cL 2) (cH (-2)) = 0 := by
    have hr2 := cEval_cL_cH_recurrence hcoc 2 (-1)
    have h21 : (2 : ℤ) + (-1) = 1 := by ring
    simp only [neg_neg] at hr2
    rw [h21, ha1, han1] at hr2
    linear_combination hr2
  have ha_nat : ∀ k : ℕ, cEval B (cL (k : ℤ)) (cH (-(k : ℤ))) = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | _ | k
      · simpa using ha0
      · simpa using ha1
      · simpa using ha2
      · have hr := cEval_cL_cH_recurrence hcoc 1 (k + 2 : ℤ)
        have hsum : (1 : ℤ) + (k + 2 : ℤ) = (k + 3 : ℤ) := by ring
        rw [hsum] at hr
        have hk2 : cEval B (cL ((k + 2 : ℕ) : ℤ)) (cH (-((k + 2 : ℕ) : ℤ))) = 0 :=
          ih (k + 2) (by omega)
        push_cast at hk2 hr ⊢
        rw [hk2, ha1, sub_self, mul_zero] at hr
        have hnz : ((k : ℂ) + 2 - 1) ≠ 0 := by exact_mod_cast (by omega : (k : ℤ) + 2 - 1 ≠ 0)
        exact (mul_eq_zero.mp hr).resolve_left hnz
  have ha_all : ∀ m : ℤ, cEval B (cL m) (cH (-m)) = 0 := fun m ↦ by
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · exact ha_nat k
    · have hc := cEval_cL_neg_conj B (k : ℤ)
      rw [ha_nat k, map_zero] at hc
      simpa only [neg_neg] using hc
  have hw0 : cEval B (cL 0) (cL 0) = 0 := by
    apply Complex.ext <;>
      simp only [cEval, cL, modeLs_zero, map_zero, LinearMap.zero_apply,
        halt _ (modeLc_mem_trig 0), sub_zero, add_zero, Complex.zero_re, Complex.zero_im]
  have hw_nat : ∀ k : ℕ, cEval B (cL (k : ℤ)) (cL (-(k : ℤ))) = 0 := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | _ | k
      · simpa using hw0
      · simpa using hw1
      · simpa using hw2
      · have hr := cEval_cL_cL_recurrence hcoc 1 (k + 2 : ℤ)
        have hsum : (1 : ℤ) + (k + 2 : ℤ) = (k + 3 : ℤ) := by ring
        rw [hsum] at hr
        have hk2 : cEval B (cL ((k + 2 : ℕ) : ℤ)) (cL (-((k + 2 : ℕ) : ℤ))) = 0 :=
          ih (k + 2) (by omega)
        push_cast at hk2 hr ⊢
        rw [hk2, hw1, mul_zero, mul_zero, sub_zero] at hr
        have hnz : ((k : ℂ) + 2 - 1) ≠ 0 := by exact_mod_cast (by omega : (k : ℤ) + 2 - 1 ≠ 0)
        exact (mul_eq_zero.mp hr).resolve_left hnz
  have hw_all : ∀ m : ℤ, cEval B (cL m) (cL (-m)) = 0 := fun m ↦ by
    rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
    · exact hw_nat k
    · have hskew := cEval_skew halt (cL_mem_trig k) (cL_mem_trig (-k))
      rw [hw_nat k] at hskew
      rw [neg_neg]
      exact neg_eq_zero.mp hskew.symm
  refine ⟨?_, ?_, ?_⟩
  · intro m n
    by_cases hmn : m + n = 0
    · obtain rfl : n = -m := by omega
      exact hw_all m
    · exact cEval_vanish_cL_cL_ne hcoc hL0 hmn
  · intro m n
    by_cases hmn : m + n = 0
    · obtain rfl : n = -m := by omega
      exact ha_all m
    · exact cEval_vanish_cL_cH_ne hcoc hL0 hmn
  · intro m n
    by_cases hmn : m + n = 0
    · obtain rfl : n = -m := by omega
      exact hb_all m
    · exact cEval_vanish_cH_cH_ne hcoc hL0 hmn

private theorem vanish_real_modes_of_vanish_cEval
    {B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ}
    (hLL : ∀ m n : ℤ, cEval B (cL m) (cL n) = 0)
    (hLH : ∀ m n : ℤ, cEval B (cL m) (cH n) = 0)
    (hHH : ∀ m n : ℤ, cEval B (cH m) (cH n) = 0) :
    (∀ m n : ℤ, B (modeLc m) (modeLc n) = 0 ∧ B (modeLc m) (modeLs n) = 0 ∧
      B (modeLs m) (modeLc n) = 0 ∧ B (modeLs m) (modeLs n) = 0) ∧
      (∀ m n : ℤ, B (modeLc m) (modeHc n) = 0 ∧ B (modeLc m) (modeHs n) = 0 ∧
        B (modeLs m) (modeHc n) = 0 ∧ B (modeLs m) (modeHs n) = 0) ∧
      (∀ m n : ℤ, B (modeHc m) (modeHc n) = 0 ∧ B (modeHc m) (modeHs n) = 0 ∧
        B (modeHs m) (modeHc n) = 0 ∧ B (modeHs m) (modeHs n) = 0) := by
  have extract : ∀ (U V W₁ W₂ : ℤ → DiffBorelLieAlg),
      (∀ n, W₁ (-n) = W₁ n) → (∀ n, W₂ (-n) = -W₂ n) →
      (∀ m n : ℤ, cEval B (U m, V m) (W₁ n, W₂ n) = 0) →
      ∀ m n : ℤ, B (U m) (W₁ n) = 0 ∧ B (U m) (W₂ n) = 0 ∧
        B (V m) (W₁ n) = 0 ∧ B (V m) (W₂ n) = 0 := by
    intro U V W₁ W₂ hW1 hW2 hC m n
    have hp := hC m n
    have hm := hC m (-n)
    rw [hW1 n, hW2 n] at hm
    have hpre := congrArg Complex.re hp
    have hpim := congrArg Complex.im hp
    have hmre := congrArg Complex.re hm
    have hmim := congrArg Complex.im hm
    simp only [cEval, Complex.zero_re, Complex.zero_im, map_neg]
      at hpre hpim hmre hmim
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_⟩
  · exact extract modeLc modeLs modeLc modeLs (fun n ↦ modeLc_neg n)
      (fun n ↦ modeLs_neg n) hLL
  · exact extract modeLc modeLs modeHc modeHs (fun n ↦ modeHc_neg n)
      (fun n ↦ modeHs_neg n) hLH
  · exact extract modeHc modeHs modeHc modeHs (fun n ↦ modeHc_neg n)
      (fun n ↦ modeHs_neg n) hHH

private theorem vanish_trig_of_vanish_modes
    {B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ}
    (halt : ∀ x ∈ DiffBorelTrigLieAlg, B x x = 0)
    (hupperL : ∀ u ∈ DiffBorelTrigLieAlg, ∀ v ∈ DiffBorelTrigLieAlg,
      upperProjAlg u = u → B u v = 0)
    (hLL : ∀ m n : ℤ, B (modeLc m) (modeLc n) = 0 ∧ B (modeLc m) (modeLs n) = 0 ∧
      B (modeLs m) (modeLc n) = 0 ∧ B (modeLs m) (modeLs n) = 0)
    (hLH : ∀ m n : ℤ, B (modeLc m) (modeHc n) = 0 ∧ B (modeLc m) (modeHs n) = 0 ∧
      B (modeLs m) (modeHc n) = 0 ∧ B (modeLs m) (modeHs n) = 0)
    (hHH : ∀ m n : ℤ, B (modeHc m) (modeHc n) = 0 ∧ B (modeHc m) (modeHs n) = 0 ∧
      B (modeHs m) (modeHc n) = 0 ∧ B (modeHs m) (modeHs n) = 0) :
    ∀ u ∈ DiffBorelTrigLieAlg, ∀ v ∈ DiffBorelTrigLieAlg, B u v = 0 := by
  let S : Submodule ℝ DiffBorelLieAlg :=
    Submodule.span ℝ (Set.range modeLc ∪ Set.range modeLs ∪ Set.range modeHc ∪ Set.range modeHs)
  have hS_trig : ∀ x ∈ S, x ∈ DiffBorelTrigLieAlg := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem _ h =>
      rcases h with ((⟨m, rfl⟩ | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩
      · exact modeLc_mem_trig m
      · exact modeLs_mem_trig m
      · exact modeHc_mem_trig m
      · exact modeHs_mem_trig m
    | zero => exact DiffBorelTrigLieAlg.zero_mem
    | add _ _ _ _ ha hb => exact DiffBorelTrigLieAlg.add_mem ha hb
    | smul r _ _ ha => exact DiffBorelTrigLieAlg.smul_mem r ha
  have hS_pair : ∀ x ∈ S, ∀ y ∈ S, B x y = 0 := fun x hx y hy ↦ by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      induction hy using Submodule.span_induction with
      | mem y hy =>
        rcases hx with ((⟨m, rfl⟩ | ⟨m, rfl⟩) | ⟨m, rfl⟩) | ⟨m, rfl⟩ <;>
          rcases hy with ((⟨n, rfl⟩ | ⟨n, rfl⟩) | ⟨n, rfl⟩) | ⟨n, rfl⟩
        · exact (hLL m n).1
        · exact (hLL m n).2.1
        · exact (hLH m n).1
        · exact (hLH m n).2.1
        · exact (hLL m n).2.2.1
        · exact (hLL m n).2.2.2
        · exact (hLH m n).2.2.1
        · exact (hLH m n).2.2.2
        · rw [skew_on_trig halt (modeHc_mem_trig m) (modeLc_mem_trig n)]; simp [(hLH n m).1]
        · rw [skew_on_trig halt (modeHc_mem_trig m) (modeLs_mem_trig n)]; simp [(hLH n m).2.2.1]
        · exact (hHH m n).1
        · exact (hHH m n).2.1
        · rw [skew_on_trig halt (modeHs_mem_trig m) (modeLc_mem_trig n)]; simp [(hLH n m).2.1]
        · rw [skew_on_trig halt (modeHs_mem_trig m) (modeLs_mem_trig n)]; simp [(hLH n m).2.2.2]
        · exact (hHH m n).2.2.1
        · exact (hHH m n).2.2.2
      | zero => simp only [map_zero]
      | add y₁ y₂ _ _ hy₁ hy₂ => simp only [map_add, hy₁, hy₂, add_zero]
      | smul r y _ hy => simp only [map_smul, hy, smul_zero]
    | zero => simp only [map_zero, LinearMap.zero_apply]
    | add x₁ x₂ _ _ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂, add_zero]
    | smul r x _ hx => simp only [map_smul, LinearMap.smul_apply, hx, smul_zero]
  have hmem : ∀ u ∈ DiffBorelTrigLieAlg, ∃ s ∈ S, u = s + upperProjAlg u := fun u hu ↦ by
    rw [mem_diffBorelTrigLieAlg_iff] at hu
    have hmodeHc : ∀ n : ℤ, LieAlgebra.SemiDirectSum.inl vectFieldDerivation
        ⟨LoopBorelAlg.mkBorel (cosNVect n) 0⟩ = modeHc n := fun n ↦ by
      ext : 1
      · ext : 1; apply LoopBorelAlg.ext_entries <;> simp
      · simp
    have hmodeHs : ∀ n : ℤ, LieAlgebra.SemiDirectSum.inl vectFieldDerivation
        ⟨LoopBorelAlg.mkBorel (sinNVect n) 0⟩ = modeHs n := fun n ↦ by
      ext : 1
      · ext : 1; apply LoopBorelAlg.ext_entries <;> simp
      · simp
    have hmodeLc : ∀ n : ℤ,
        LieAlgebra.SemiDirectSum.inr vectFieldDerivation (cosNVect n) = modeLc n := fun n ↦ by
      ext : 1 <;> simp
    have hmodeLs : ∀ n : ℤ,
        LieAlgebra.SemiDirectSum.inr vectFieldDerivation (sinNVect n) = modeLs n := fun n ↦ by
      ext : 1 <;> simp
    have hdiag_S : ∀ f : SmoothCircleVect, f ∈ trigVectSpan →
        LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨LoopBorelAlg.mkBorel f 0⟩ ∈ S := by
      intro f hf
      rw [trigVectSpan_eq] at hf
      induction hf using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨n, rfl⟩ | ⟨n, rfl⟩
        · rw [hmodeHc n]; exact Submodule.subset_span (Or.inl (Or.inr ⟨n, rfl⟩))
        · rw [hmodeHs n]; exact Submodule.subset_span (Or.inr ⟨n, rfl⟩)
      | zero =>
        have : LieAlgebra.SemiDirectSum.inl vectFieldDerivation
            (⟨LoopBorelAlg.mkBorel 0 0⟩ : LoopBorelAlgOp) = 0 := by
          ext : 1
          · ext : 1; apply LoopBorelAlg.ext_entries <;> simp
          · simp
        rw [this]; exact zero_mem S
      | add x y _ _ hx hy =>
        have : LieAlgebra.SemiDirectSum.inl vectFieldDerivation
            (⟨LoopBorelAlg.mkBorel (x + y) 0⟩ : LoopBorelAlgOp) =
            LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨LoopBorelAlg.mkBorel x 0⟩ +
            LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨LoopBorelAlg.mkBorel y 0⟩ := by
          ext : 1
          · ext : 1; apply LoopBorelAlg.ext_entries <;> simp
          · simp
        rw [this]; exact add_mem hx hy
      | smul r x _ hx =>
        have : LieAlgebra.SemiDirectSum.inl vectFieldDerivation
            (⟨LoopBorelAlg.mkBorel (r • x) 0⟩ : LoopBorelAlgOp) =
            r • LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨LoopBorelAlg.mkBorel x 0⟩ := by
          ext : 1
          · ext : 1; apply LoopBorelAlg.ext_entries <;> simp
          · simp
        rw [this]; exact Submodule.smul_mem S r hx
    have hright_S : ∀ f : SmoothCircleVect, f ∈ trigVectSpan →
        LieAlgebra.SemiDirectSum.inr vectFieldDerivation f ∈ S := by
      intro f hf
      rw [trigVectSpan_eq] at hf
      induction hf using Submodule.span_induction with
      | mem x hx =>
        rcases hx with ⟨n, rfl⟩ | ⟨n, rfl⟩
        · rw [hmodeLc n]; exact Submodule.subset_span (Or.inl (Or.inl (Or.inl ⟨n, rfl⟩)))
        · rw [hmodeLs n]; exact Submodule.subset_span (Or.inl (Or.inl (Or.inr ⟨n, rfl⟩)))
      | zero => rw [map_zero]; exact zero_mem S
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem S r hx
    refine ⟨LieAlgebra.SemiDirectSum.inl vectFieldDerivation
        ⟨LoopBorelAlg.mkBorel (LoopBorelAlg.diag u.left.unop) 0⟩ +
        LieAlgebra.SemiDirectSum.inr vectFieldDerivation u.right,
      add_mem (hdiag_S _ hu.1) (hright_S _ hu.2.2), ?_⟩
    ext : 1
    · ext : 1; apply LoopBorelAlg.ext_entries <;> simp
    · simp
  intro u hu v hv
  rcases hmem u hu with ⟨su, hsu, hux⟩
  rcases hmem v hv with ⟨sv, hsv, hvy⟩
  have hup_u_mem : upperProjAlg u ∈ DiffBorelTrigLieAlg := upperProjAlg_mem_trig hu
  have hup_v_mem : upperProjAlg v ∈ DiffBorelTrigLieAlg := upperProjAlg_mem_trig hv
  have hup_u : upperProjAlg (upperProjAlg u) = upperProjAlg u := upperProjAlg_idem u
  have hup_v : upperProjAlg (upperProjAlg v) = upperProjAlg v := upperProjAlg_idem v
  have hupperR : ∀ x ∈ DiffBorelTrigLieAlg, ∀ y ∈ DiffBorelTrigLieAlg,
      upperProjAlg y = y → B x y = 0 := fun x hx y hy hup ↦ by
    rw [skew_on_trig halt hx hy, hupperL y hy x hx hup, neg_zero]
  rw [hux, hvy]
  simp only [map_add, LinearMap.add_apply]
  rw [hS_pair su hsu sv hsv, hupperR su (hS_trig su hsu) _ hup_v_mem hup_v,
    hupperL _ hup_u_mem sv (hS_trig sv hsv) hup_u,
    hupperL _ hup_u_mem _ hup_v_mem hup_u]
  ring

/-- Canonical explicit extraction of cohomology coordinates `(l₁, l₂, l₃)`, coboundary potential
`\beta = \beta_1 + \beta_2 + \beta_3`, and remainder bilinear form `B₀` vanishing on
`\mathfrak{g}_{\mathrm{trig}}`. -/
noncomputable def decomposeCocycleData
    (B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ) :
    ℝ × ℝ × ℝ × (Dual ℝ DiffBorelLieAlg) ×
      (DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ) :=
  let β₁ := shiftBeta1 B
  let B₁ := subCoboundary B β₁
  let β₂ := shiftBeta2 B₁
  let B₂ := subCoboundary B₁ β₂
  let w₁ := (cEval B₂ (cL 1) (cL (-1))).im
  let w₂ := (cEval B₂ (cL 2) (cL (-2))).im
  let a₁ := cEval B₂ (cL 1) (cH (-1))
  let b₁ := (cEval B₂ (cH 1) (cH (-1))).im
  let l₁ := -b₁ / (2 * Real.pi)
  let l₂ := -a₁.re / (2 * Real.pi)
  let l₃ := (w₂ - 2 * w₁) / (24 * Real.pi)
  let α₂ := -a₁.im
  let α₁ := -(w₁ - 4 * Real.pi * l₃) / 2
  let β₃ := shiftBeta3 α₁ α₂
  let β := β₁ + β₂ + β₃
  let B₀ := subCoboundary (B - twoCocycleBilin (combinedCocycle l₁ l₂ l₃)) β
  (l₁, l₂, l₃, β, B₀)

theorem decomposeCocycleData_beta_eq
    (B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ) :
    ∃ α₁ α₂ : ℝ, (decomposeCocycleData B).2.2.2.1 =
      shiftBeta1 B + shiftBeta2 (subCoboundary B (shiftBeta1 B)) + shiftBeta3 α₁ α₂ :=
  ⟨_, _, rfl⟩

theorem decomposeCocycleData_props
    {B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ}
    (halt : ∀ x ∈ DiffBorelTrigLieAlg, B x x = 0)
    (hcoc : ∀ x ∈ DiffBorelTrigLieAlg, ∀ y ∈ DiffBorelTrigLieAlg, ∀ z ∈ DiffBorelTrigLieAlg,
      B x ⁅y, z⁆ = B ⁅x, y⁆ z + B y ⁅x, z⁆) :
    let d := decomposeCocycleData B
    let B₀ := d.2.2.2.2
    (∀ u v : DiffBorelLieAlg,
      B u v = twoCocycleBilin (combinedCocycle d.1 d.2.1 d.2.2.1) u v + d.2.2.2.1 ⁅u, v⁆ +
        B₀ u v) ∧
    (∀ u ∈ DiffBorelTrigLieAlg, ∀ v ∈ DiffBorelTrigLieAlg, B₀ u v = 0) := by
  intro d B₀
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  let β₁ := shiftBeta1 B
  let B₁ := subCoboundary B β₁
  let β₂ := shiftBeta2 B₁
  let B₂ := subCoboundary B₁ β₂
  have h1_L0 : ∀ u ∈ DiffBorelTrigLieAlg, zeroMeanPartAlg u = u → B₁ (modeLc 0) u = 0 :=
    fun u _ hu ↦ shift1_zeroMean B hu
  have h1_alt := subCoboundary_alt halt β₁
  have h1_coc := subCoboundary_cocycle hcoc β₁
  have h2 := shift2_kill_upper h1_alt h1_coc h1_L0
  have h2_L0 : ∀ u ∈ DiffBorelTrigLieAlg, zeroMeanPartAlg u = u → B₂ (modeLc 0) u = 0 := h2.1
  have h2_L0_H0 : B₂ (modeLc 0) (modeHc 0) = 0 := h2.2.1
  have h2_upperL : ∀ u ∈ DiffBorelTrigLieAlg, ∀ v ∈ DiffBorelTrigLieAlg,
      upperProjAlg u = u → B₂ u v = 0 := h2.2.2.1
  have h2_alt := subCoboundary_alt h1_alt β₂
  have h2_coc := subCoboundary_cocycle h1_coc β₂
  let w₁ := (cEval B₂ (cL 1) (cL (-1))).im
  let w₂ := (cEval B₂ (cL 2) (cL (-2))).im
  let a₁ := cEval B₂ (cL 1) (cH (-1))
  let b₁ := (cEval B₂ (cH 1) (cH (-1))).im
  let l₁ := -b₁ / (2 * Real.pi)
  let l₂ := -a₁.re / (2 * Real.pi)
  let l₃ := (w₂ - 2 * w₁) / (24 * Real.pi)
  let α₂ := -a₁.im
  let α₁ := -(w₁ - 4 * Real.pi * l₃) / 2
  let β₃ := shiftBeta3 α₁ α₂
  let C := twoCocycleBilin (combinedCocycle l₁ l₂ l₃)
  have hB₀_eq : B₀ = subCoboundary (B₂ - C) β₃ := by
    ext u v
    simp only [B₀, d, decomposeCocycleData, subCoboundary_apply, LinearMap.sub_apply,
      LinearMap.add_apply, B₂, B₁, β₁, β₂, β₃, C]
    ring
  have hC_alt : ∀ x ∈ DiffBorelTrigLieAlg, C x x = 0 := fun x _ ↦
    realTwoCochainEval_self (combinedCocycle l₁ l₂ l₃).1 x
  have hC_coc : ∀ x ∈ DiffBorelTrigLieAlg, ∀ y ∈ DiffBorelTrigLieAlg, ∀ z ∈ DiffBorelTrigLieAlg,
      C x ⁅y, z⁆ = C ⁅x, y⁆ z + C y ⁅x, z⁆ := fun x _ y _ z _ ↦ by
    simp only [C, twoCocycleBilin_apply]
    exact realTwoCochainEval_cocycle (combinedCocycle l₁ l₂ l₃) x y z
  have hB₀_alt : ∀ x ∈ DiffBorelTrigLieAlg, B₀ x x = 0 := by
    rw [hB₀_eq]
    refine subCoboundary_alt (fun x hx ↦ ?_) β₃
    simp only [LinearMap.sub_apply, hC_alt x hx, sub_zero]
    exact h2_alt x hx
  have hB₀_coc : ∀ x ∈ DiffBorelTrigLieAlg, ∀ y ∈ DiffBorelTrigLieAlg, ∀ z ∈ DiffBorelTrigLieAlg,
      B₀ x ⁅y, z⁆ = B₀ ⁅x, y⁆ z + B₀ y ⁅x, z⁆ := by
    rw [hB₀_eq]
    refine subCoboundary_cocycle (fun x hx y hy z hz ↦ ?_) β₃
    simp only [LinearMap.sub_apply]
    linarith [h2_coc x hx y hy z hz, hC_coc x hx y hy z hz]
  have hB₀_L0 : ∀ u ∈ DiffBorelTrigLieAlg, zeroMeanPartAlg u = u → B₀ (modeLc 0) u = 0 := by
    intro u hu_mem hu
    rw [hB₀_eq, subCoboundary_apply, LinearMap.sub_apply, LinearMap.sub_apply,
      h2_L0 u hu_mem hu, combinedCocycle_zeroMean_L0 l₁ l₂ l₃ u, sub_zero, zero_sub,
      neg_eq_zero, bracket_modeLc_zero_eq_deriv]
    simp [β₃]
  have hB₀_L0_H0 : B₀ (modeLc 0) (modeHc 0) = 0 := by
    rw [hB₀_eq, subCoboundary_apply, LinearMap.sub_apply, LinearMap.sub_apply]
    have hbr : ⁅modeLc 0, modeHc 0⁆ = 0 := by
      rw [← neg_eq_zero, lie_skew, bracket_modeHc_zero_eq]
      ext : 1
      · ext : 1; apply LoopBorelAlg.ext_entries <;> simp
      · simp
    rw [h2_L0_H0, combinedCocycle_zeroMean_L0 l₁ l₂ l₃ (modeHc 0), hbr, map_zero]
    ring
  have hB₀_upperL : ∀ u ∈ DiffBorelTrigLieAlg, ∀ v ∈ DiffBorelTrigLieAlg,
      upperProjAlg u = u → B₀ u v = 0 := by
    intro u hu_mem v hv_mem hu
    rw [hB₀_eq, subCoboundary_apply, LinearMap.sub_apply, LinearMap.sub_apply]
    have hbr : ⁅u, v⁆.right = 0 ∧ LoopBorelAlg.diag ⁅u, v⁆.left.unop = 0 := by
      have hu' : u = upperProjAlg u := hu.symm
      have hr : u.right = 0 := by rw [hu']; simp
      have hd : LoopBorelAlg.diag u.left.unop = 0 := by rw [hu']; simp
      exact ⟨by simp [hr], by simp [hd, hr]⟩
    rw [h2_upperL u hu_mem v hv_mem hu, combinedCocycle_upper_left l₁ l₂ l₃ hu,
      sub_zero, zero_sub, neg_eq_zero]
    simp only [β₃, shiftBeta3_apply, hbr.1, hbr.2, meanVal_zero, mul_zero, add_zero]
  have hC_eval : ∀ u v : DiffBorelLieAlg × DiffBorelLieAlg,
      cEval C u v = (l₁ : ℂ) * cEval (twoCocycleBilin cocycleC1) u v +
        (l₂ : ℂ) * cEval (twoCocycleBilin cocycleC2) u v +
        (l₃ : ℂ) * cEval (twoCocycleBilin gelfandFuchsCocycle) u v := fun u v ↦ by
    apply Complex.ext <;> simp only [C, cEval, twoCocycleBilin_apply,
      realTwoCochainEval_combinedCocycle, realTwoCochainEval_cocycleC1,
      realTwoCochainEval_cocycleC2, realTwoCochainEval_gelfandFuchsCocycle,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have hB₀_eval : ∀ u v : DiffBorelLieAlg × DiffBorelLieAlg,
      cEval B₀ u v = cEval B₂ u v - cEval C u v -
        ⟨β₃ (cBracket u v).1, β₃ (cBracket u v).2⟩ := fun u v ↦ by
    rw [hB₀_eq, cEval_subCoboundary]
    have hsub : cEval (B₂ - C) u v = cEval B₂ u v - cEval C u v := by
      apply Complex.ext <;> simp only [cEval, LinearMap.sub_apply,
        Complex.sub_re, Complex.sub_im] <;> ring
    rw [hsub]
  have hb1 : cEval B₀ (cH 1) (cH (-1)) = 0 := by
    rw [hB₀_eval, hC_eval, cEval_cocycleC1_cH_one, cEval_cocycleC2_cH_cH,
      cEval_gelfandFuchs_cH_cH, shiftBeta3_cBracket_cH_one]
    have hre : (cEval B₂ (cH 1) (cH (-1))).re = 0 := cEval_cH_neg_re h2_alt 1
    rw [show (-(2 * Real.pi) * Complex.I : ℂ) = (((-(2 * Real.pi) : ℝ) : ℂ)) * Complex.I by
      push_cast; rfl]
    apply Complex.ext
    · simp [hre]
    · simp; dsimp only [l₁, b₁]; field_simp [hpi]; ring
  have ha1 : cEval B₀ (cL 1) (cH (-1)) = 0 := by
    rw [hB₀_eval, hC_eval, cEval_cocycleC1_cL_cH, cEval_cocycleC2_cL_cH_one,
      cEval_gelfandFuchs_cL_cH, shiftBeta3_cBracket_cL_cH_one]
    rw [show (-(2 * Real.pi) : ℂ) = (((-(2 * Real.pi) : ℝ) : ℂ)) by push_cast; rfl]
    apply Complex.ext
    · simp; dsimp only [l₂, a₁]; field_simp [hpi]; ring
    · simp; dsimp only [α₂, a₁]; ring
  have hw1_eq : cEval B₀ (cL 1) (cL (-1)) = 0 := by
    rw [hB₀_eval, hC_eval, cEval_cocycleC1_cL_cL, cEval_cocycleC2_cL_cL,
      cEval_gelfandFuchs_cL_neg, shiftBeta3_cBracket_cL_neg]
    have hre : (cEval B₂ (cL 1) (cL (-1))).re = 0 := cEval_cL_neg_re h2_alt 1
    rw [show (4 * Real.pi * ((1 : ℤ) : ℝ) ^ 3 : ℂ) * Complex.I =
      (((4 * Real.pi : ℝ) : ℂ)) * Complex.I by push_cast; ring]
    rw [show ((2 * ((1 : ℤ) : ℝ) * α₁ : ℂ) * Complex.I) =
      (((2 * α₁ : ℝ) : ℂ)) * Complex.I by push_cast; ring]
    apply Complex.ext
    · simp [hre]
    · simp; dsimp only [α₁, w₁]; ring
  have hw2_eq : cEval B₀ (cL 2) (cL (-2)) = 0 := by
    rw [hB₀_eval, hC_eval, cEval_cocycleC1_cL_cL, cEval_cocycleC2_cL_cL,
      cEval_gelfandFuchs_cL_neg, shiftBeta3_cBracket_cL_neg]
    have hre : (cEval B₂ (cL 2) (cL (-2))).re = 0 := cEval_cL_neg_re h2_alt 2
    rw [show (4 * Real.pi * ((2 : ℤ) : ℝ) ^ 3 : ℂ) * Complex.I =
      (((32 * Real.pi : ℝ) : ℂ)) * Complex.I by push_cast; ring]
    rw [show ((2 * ((2 : ℤ) : ℝ) * α₁ : ℂ) * Complex.I) =
      (((4 * α₁ : ℝ) : ℂ)) * Complex.I by push_cast; ring]
    apply Complex.ext
    · simp [hre]
    · simp; dsimp only [α₁, l₃, w₂, w₁]; field_simp [hpi]; ring
  have hmodes := vanish_modes_of_vanish_low hB₀_alt hB₀_coc hB₀_L0 hB₀_L0_H0
    hb1 ha1 hw1_eq hw2_eq
  have hreal := vanish_real_modes_of_vanish_cEval hmodes.1 hmodes.2.1 hmodes.2.2
  refine ⟨fun u v ↦ ?_, vanish_trig_of_vanish_modes hB₀_alt hB₀_upperL hreal.1 hreal.2.1 hreal.2.2⟩
  simp only [B₀, d, decomposeCocycleData, subCoboundary_apply, LinearMap.sub_apply]
  ring

theorem combinedCocycle_unique_on_trig {l₁ l₂ l₃ l₁' l₂' l₃' : ℝ}
    {β₁ β₂ : Dual ℝ DiffBorelLieAlg}
    (h1 : ∀ u ∈ DiffBorelTrigLieAlg, ∀ v ∈ DiffBorelTrigLieAlg,
      twoCocycleBilin (combinedCocycle l₁ l₂ l₃) u v + β₁ ⁅u, v⁆ =
        twoCocycleBilin (combinedCocycle l₁' l₂' l₃') u v + β₂ ⁅u, v⁆) :
    l₁ = l₁' ∧ l₂ = l₂' ∧ l₃ = l₃' := by
  let D := twoCocycleBilin (combinedCocycle (l₁ - l₁') (l₂ - l₂') (l₃ - l₃'))
  let γ := β₂ - β₁
  have hD : ∀ u ∈ DiffBorelTrigLieAlg, ∀ v ∈ DiffBorelTrigLieAlg, D u v = γ ⁅u, v⁆ := by
    intro u hu v hv
    have h := h1 u hu v hv
    simp only [D, γ, twoCocycleBilin_apply,
      realTwoCochainEval_combinedCocycle, LinearMap.sub_apply] at h ⊢
    linarith
  have hcD : ∀ (u v : DiffBorelLieAlg × DiffBorelLieAlg),
      (u.1 ∈ DiffBorelTrigLieAlg ∧ u.2 ∈ DiffBorelTrigLieAlg) →
      (v.1 ∈ DiffBorelTrigLieAlg ∧ v.2 ∈ DiffBorelTrigLieAlg) →
      cEval D u v = ⟨γ (cBracket u v).1, γ (cBracket u v).2⟩ := by
    intro u v hu hv
    apply Complex.ext
    · simp only [cEval, cBracket, hD u.1 hu.1 v.1 hv.1, hD u.2 hu.2 v.2 hv.2,
        map_sub]
    · simp only [cEval, cBracket, hD u.1 hu.1 v.2 hv.2, hD u.2 hu.2 v.1 hv.1,
        map_add]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd_eval : ∀ u v, cEval D u v =
      ((l₁ - l₁' : ℝ) : ℂ) * cEval (twoCocycleBilin cocycleC1) u v +
      ((l₂ - l₂' : ℝ) : ℂ) * cEval (twoCocycleBilin cocycleC2) u v +
      ((l₃ - l₃' : ℝ) : ℂ) * cEval (twoCocycleBilin gelfandFuchsCocycle) u v := fun u v ↦ by
    apply Complex.ext <;> simp only [D, cEval, twoCocycleBilin_apply,
      realTwoCochainEval_combinedCocycle, realTwoCochainEval_cocycleC1,
      realTwoCochainEval_cocycleC2, realTwoCochainEval_gelfandFuchsCocycle,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have hH := hcD (cH 1) (cH (-1)) (cH_mem_trig 1) (cH_mem_trig (-1))
  rw [hd_eval, cEval_cocycleC1_cH_one, cEval_cocycleC2_cH_cH, cEval_gelfandFuchs_cH_cH,
    cBracket_cH_cH] at hH
  have hl1 : l₁ = l₁' := by
    have him := congrArg Complex.im hH
    rw [show (-(2 * Real.pi) * Complex.I : ℂ) = (((-(2 * Real.pi) : ℝ) : ℂ)) * Complex.I by
      push_cast; rfl] at him
    simp only [mul_zero, add_zero, map_zero, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one] at him
    have hmul : (l₁ - l₁') * -(2 * Real.pi) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with h | h
    · linarith
    · exact absurd (neg_eq_zero.mp h) (mul_ne_zero two_ne_zero hpi)
  have hLH := hcD (cL 1) (cH (-1)) (cL_mem_trig 1) (cH_mem_trig (-1))
  rw [hd_eval, cEval_cocycleC1_cL_cH, cEval_cocycleC2_cL_cH_one, cEval_gelfandFuchs_cL_cH,
    cBracket_cL_cH] at hLH
  rw [show (1 : ℤ) + (-1) = 0 by ring, cH, modeHs_zero, smul_zero, map_zero] at hLH
  have hl2 : l₂ = l₂' := by
    have hre := congrArg Complex.re hLH
    rw [show (-(2 * Real.pi) : ℂ) = (((-(2 * Real.pi) : ℝ) : ℂ)) by push_cast; rfl] at hre
    simp only [mul_zero, zero_add, add_zero, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero] at hre
    rcases mul_eq_zero.mp hre with h | h
    · linarith
    · exact absurd (neg_eq_zero.mp h) (mul_ne_zero two_ne_zero hpi)
  have hLL1 := hcD (cL 1) (cL (-1)) (cL_mem_trig 1) (cL_mem_trig (-1))
  rw [hd_eval, cEval_cocycleC1_cL_cL, cEval_cocycleC2_cL_cL, cEval_gelfandFuchs_cL_neg,
    cBracket_cL_cL] at hLL1
  have hLL2 := hcD (cL 2) (cL (-2)) (cL_mem_trig 2) (cL_mem_trig (-2))
  rw [hd_eval, cEval_cocycleC1_cL_cL, cEval_cocycleC2_cL_cL, cEval_gelfandFuchs_cL_neg,
    cBracket_cL_cL] at hLL2
  have him1 := congrArg Complex.im hLL1
  have him2 := congrArg Complex.im hLL2
  rw [show (4 * Real.pi * ((1 : ℤ) : ℝ) ^ 3 : ℂ) * Complex.I =
    (((4 * Real.pi : ℝ) : ℂ)) * Complex.I by push_cast; ring] at him1
  rw [show (4 * Real.pi * ((2 : ℤ) : ℝ) ^ 3 : ℂ) * Complex.I =
    (((32 * Real.pi : ℝ) : ℂ)) * Complex.I by push_cast; ring] at him2
  simp only [cL, mul_zero, zero_add, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, add_zero, add_neg_cancel, map_smul,
    smul_eq_mul] at him1 him2
  norm_num at him1 him2
  have hl3 : l₃ = l₃' := by
    have hmul : (24 * Real.pi) * (l₃ - l₃') = 0 := by linarith
    have : l₃ - l₃' = 0 := (mul_eq_zero.mp hmul).resolve_left (by positivity)
    linarith
  exact ⟨hl1, hl2, hl3⟩

/-- Every algebraic `2`-cocycle on `\mathfrak{g}_{\mathrm{trig}}` is cohomologous to a unique
linear combination `\lambda_1 c_1 + \lambda_2 c_2 + \lambda_3 c_3`. -/
theorem diffBorelTrig_twoCocycle_cohomologous_combinedCocycle
    (c : twoCocycle ℝ DiffBorelTrigLieAlg (TrivialLieModule ℝ DiffBorelTrigLieAlg ℝ)) :
    ∃! l : ℝ × ℝ × ℝ, ∃ β : Dual ℝ DiffBorelTrigLieAlg,
      ∀ u v : DiffBorelTrigLieAlg,
        realTwoCochainEval c.1 u v =
          realTwoCochainEval (combinedCocycle l.1 l.2.1 l.2.2).1 u.1 v.1 + β ⁅u, v⁆ := by
  obtain ⟨Q, hQ⟩ := DiffBorelTrigLieAlg.toSubmodule.exists_isCompl
  let p : DiffBorelLieAlg →ₗ[ℝ] DiffBorelTrigLieAlg :=
    Submodule.projectionOnto DiffBorelTrigLieAlg.toSubmodule Q hQ
  have hp_mem : ∀ u ∈ DiffBorelTrigLieAlg, (p u : DiffBorelLieAlg) = u := fun u hu ↦ by
    have h := Submodule.projectionOnto_apply_left hQ ⟨u, hu⟩
    exact congrArg Subtype.val h
  let B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ realTwoCochainEval c.1 (p u) (p v)
          map_add' := fun v₁ v₂ ↦ by rw [p.map_add, realTwoCochainEval_add_right]
          map_smul' := fun r v ↦ by
            rw [p.map_smul, realTwoCochainEval_smul_right]; rfl }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        change realTwoCochainEval c.1 (p (u₁ + u₂)) (p v) =
          realTwoCochainEval c.1 (p u₁) (p v) + realTwoCochainEval c.1 (p u₂) (p v)
        rw [p.map_add, realTwoCochainEval_add_left]
      map_smul' := fun r u ↦ by
        ext v
        change realTwoCochainEval c.1 (p (r • u)) (p v) =
          (RingHom.id ℝ r) * realTwoCochainEval c.1 (p u) (p v)
        rw [p.map_smul, realTwoCochainEval_skew c.1 _ (p v),
          realTwoCochainEval_smul_right, ← mul_neg, ← realTwoCochainEval_skew]; rfl }
  have hp_sub : ∀ {u} (hu : u ∈ DiffBorelTrigLieAlg), p u = ⟨u, hu⟩ := fun {u} hu ↦
    Subtype.ext (hp_mem u hu)
  have halt : ∀ x ∈ DiffBorelTrigLieAlg, B x x = 0 := fun x hx ↦ by
    simp only [B, LinearMap.coe_mk, AddHom.coe_mk, hp_sub hx, realTwoCochainEval_self]
  have hcoc : ∀ x ∈ DiffBorelTrigLieAlg, ∀ y ∈ DiffBorelTrigLieAlg, ∀ z ∈ DiffBorelTrigLieAlg,
      B x ⁅y, z⁆ = B ⁅x, y⁆ z + B y ⁅x, z⁆ := fun x hx y hy z hz ↦ by
    have hyz : ⁅y, z⁆ ∈ DiffBorelTrigLieAlg := DiffBorelTrigLieAlg.lie_mem hy hz
    have hxy : ⁅x, y⁆ ∈ DiffBorelTrigLieAlg := DiffBorelTrigLieAlg.lie_mem hx hy
    have hxz : ⁅x, z⁆ ∈ DiffBorelTrigLieAlg := DiffBorelTrigLieAlg.lie_mem hx hz
    simp only [B, LinearMap.coe_mk, AddHom.coe_mk, hp_sub hx, hp_sub hy, hp_sub hz,
      hp_sub hyz, hp_sub hxy, hp_sub hxz]
    exact realTwoCochainEval_cocycle c ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
  have hd := decomposeCocycleData_props halt hcoc
  let d := decomposeCocycleData B
  refine ⟨(d.1, d.2.1, d.2.2.1), ⟨d.2.2.2.1.comp DiffBorelTrigLieAlg.incl.toLinearMap, ?_⟩, ?_⟩
  · intro u v
    have h1 := hd.1 u.1 v.1
    have h2 := hd.2 u.1 u.2 v.1 v.2
    have hBu : B u.1 v.1 = realTwoCochainEval c.1 u v := by
      simp only [B, LinearMap.coe_mk, AddHom.coe_mk, hp_sub u.2, hp_sub v.2]
    change realTwoCochainEval c.1 u v =
      twoCocycleBilin (combinedCocycle d.1 d.2.1 d.2.2.1) u.1 v.1 + d.2.2.2.1 ⁅u.1, v.1⁆
    dsimp only [d] at h1 ⊢
    linarith
  · rintro ⟨l₁', l₂', l₃'⟩ ⟨β', hβ'⟩
    have huniv := combinedCocycle_unique_on_trig (l₁ := d.1) (l₂ := d.2.1) (l₃ := d.2.2.1)
      (l₁' := l₁') (l₂' := l₂') (l₃' := l₃')
      (β₁ := d.2.2.2.1) (β₂ := β'.comp p) (fun u hu v hv ↦ by
        have h1 := hd.1 u v
        have h2 := hd.2 u hu v hv
        have hBu : B u v = realTwoCochainEval c.1 ⟨u, hu⟩ ⟨v, hv⟩ := by
          simp only [B, LinearMap.coe_mk, AddHom.coe_mk, hp_sub hu, hp_sub hv]
        have h3 := hβ' ⟨u, hu⟩ ⟨v, hv⟩
        have huv : ⁅u, v⁆ ∈ DiffBorelTrigLieAlg := DiffBorelTrigLieAlg.lie_mem hu hv
        have hbp : (β'.comp p) ⁅u, v⁆ = β' ⁅(⟨u, hu⟩ : DiffBorelTrigLieAlg), ⟨v, hv⟩⁆ := by
          simp only [LinearMap.comp_apply, hp_sub huv]
          rfl
        change twoCocycleBilin (combinedCocycle d.1 d.2.1 d.2.2.1) u v + d.2.2.2.1 ⁅u, v⁆ =
          twoCocycleBilin (combinedCocycle l₁' l₂' l₃') u v + (β'.comp p) ⁅u, v⁆
        rw [hbp]
        dsimp only [d] at h1 h2 ⊢
        simp only [twoCocycleBilin_apply] at h1 ⊢
        change realTwoCochainEval c.1 ⟨u, hu⟩ ⟨v, hv⟩ =
          realTwoCochainEval (combinedCocycle l₁' l₂' l₃').1 u v +
            β' ⁅(⟨u, hu⟩ : DiffBorelTrigLieAlg), ⟨v, hv⟩⁆ at h3
        linarith)
    exact Prod.ext huniv.1.symm (Prod.ext huniv.2.1.symm huniv.2.2.symm)

end Papers.arxiv_2509_16169

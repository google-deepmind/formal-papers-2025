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

public import Papers.arxiv_2509_16169.CircleVirasoroBorel

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Trigonometric Subalgebra and Global Zero-Mean Antiderivative Reduction

This module provides the trigonometric mode infrastructure and global coboundary reduction used in
`Papers.arxiv_2509_16169.CohomologyTrig` and `Papers.arxiv_2509_16169.CohomologyDimension` to
prove 3-dimensionality of `H^2(\mathfrak{X}(S^1) \ltimes Lb, \mathbb{R})` (`arXiv:2509.16169v2`,
Section 3.0, line 109):

* `Papers.arxiv_2509_16169.cosNVect`, `sinNVect`, `trigVectSpan`, and `DiffBorelTrigLieAlg`:
  the trigonometric-polynomial Lie subalgebra `\mathfrak{g}_{\mathrm{trig}}`.
* `Papers.arxiv_2509_16169.meanVal`, `zeroMeanPart`, `antiDeriv`, `antiDerivZeroMean`,
  `antiDerivAlg`, and `upperProjAlg`: global periodic zero-mean antiderivative on
  `SmoothCircleVect` and `DiffBorelLieAlg`.
* `Papers.arxiv_2509_16169.shiftBeta1`, `shiftBeta2`, `shiftBeta3`, `subCoboundary`,
  `shift1_zeroMean`, and `shift2_kill_upper`: explicit coboundary shifts eliminating `(L_0, \cdot)`
  and upper-triangular Borel entries.
-/

public section

open Filter Function LieAlgebra.Virasoro LieModule.Cohomology MeasureTheory Module
open intervalIntegral
open scoped Real ContDiff

namespace Papers.arxiv_2509_16169

/-! ### 1. Trigonometric Modes and the Trigonometric Subalgebra `\mathfrak{g}_{\mathrm{trig}}` -/

/-- Smooth `2\pi`-periodic cosine mode `\theta \mapsto \cos(n\theta)`. -/
@[expose] noncomputable def cosNVect (n : ℤ) : SmoothCircleVect where
  toFun θ := Real.cos (n * θ)
  contDiff := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  periodic θ := by
    dsimp only
    have h : (n : ℝ) * (θ + 2 * Real.pi) = (n : ℝ) * θ + (n : ℝ) * (2 * Real.pi) := by ring
    rw [h]
    simp

/-- Smooth `2\pi`-periodic sine mode `\theta \mapsto \sin(n\theta)`. -/
@[expose] noncomputable def sinNVect (n : ℤ) : SmoothCircleVect where
  toFun θ := Real.sin (n * θ)
  contDiff := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  periodic θ := by
    dsimp only
    have h : (n : ℝ) * (θ + 2 * Real.pi) = (n : ℝ) * θ + (n : ℝ) * (2 * Real.pi) := by ring
    rw [h]
    simp

@[simp, grind =]
theorem cosNVect_apply (n : ℤ) (θ : ℝ) : cosNVect n θ = Real.cos (n * θ) :=
  rfl

@[simp, grind =]
theorem sinNVect_apply (n : ℤ) (θ : ℝ) : sinNVect n θ = Real.sin (n * θ) :=
  rfl

@[simp]
theorem cosNVect_zero : cosNVect 0 = constCircleVect 1 := by
  ext θ
  simp

@[simp]
theorem sinNVect_zero : sinNVect 0 = 0 := by
  ext θ
  simp

theorem cosNVect_neg (n : ℤ) : cosNVect (-n) = cosNVect n := by
  ext θ
  simp [Real.cos_neg]

theorem sinNVect_neg (n : ℤ) : sinNVect (-n) = -sinNVect n := by
  ext θ
  simp [Real.sin_neg]

@[simp]
theorem derivVect_zero : SmoothCircleVect.derivVect 0 = 0 := by
  ext θ; simp

@[simp]
theorem derivVect_add (f g : SmoothCircleVect) :
    SmoothCircleVect.derivVect (f + g) =
      SmoothCircleVect.derivVect f + SmoothCircleVect.derivVect g := by
  ext θ; simp

@[simp]
theorem derivVect_sub (f g : SmoothCircleVect) :
    SmoothCircleVect.derivVect (f - g) =
      SmoothCircleVect.derivVect f - SmoothCircleVect.derivVect g := by
  ext θ; simp

@[simp]
theorem derivVect_neg (f : SmoothCircleVect) :
    SmoothCircleVect.derivVect (-f) = -SmoothCircleVect.derivVect f := by
  ext θ; simp

theorem derivVect_smul (r : ℝ) (f : SmoothCircleVect) :
    SmoothCircleVect.derivVect (r • f) = r • SmoothCircleVect.derivVect f := by
  ext θ; simp

@[simp]
theorem derivVect_cosNVect (n : ℤ) :
    SmoothCircleVect.derivVect (cosNVect n) = -(n : ℝ) • sinNVect n := by
  ext θ
  have h2 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t) (n : ℝ) θ := by
    simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
  have hd : HasDerivAt (fun t : ℝ ↦ Real.cos ((n : ℝ) * t))
      (-Real.sin ((n : ℝ) * θ) * (n : ℝ)) θ :=
    h2.cos
  have hcoe : (⇑(cosNVect n)) = fun t ↦ Real.cos ((n : ℝ) * t) := rfl
  rw [SmoothCircleVect.derivVect_apply, hcoe, hd.deriv]
  simp only [SmoothCircleVect.smul_apply, sinNVect_apply]
  ring

@[simp]
theorem derivVect_sinNVect (n : ℤ) :
    SmoothCircleVect.derivVect (sinNVect n) = (n : ℝ) • cosNVect n := by
  ext θ
  have h2 : HasDerivAt (fun t : ℝ ↦ (n : ℝ) * t) (n : ℝ) θ := by
    simpa using (hasDerivAt_id θ).const_mul (n : ℝ)
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sin ((n : ℝ) * t))
      (Real.cos ((n : ℝ) * θ) * (n : ℝ)) θ :=
    h2.sin
  have hcoe : (⇑(sinNVect n)) = fun t ↦ Real.sin ((n : ℝ) * t) := rfl
  rw [SmoothCircleVect.derivVect_apply, hcoe, hd.deriv]
  simp only [SmoothCircleVect.smul_apply, cosNVect_apply]
  ring

theorem mulVect_cosNVect_cosNVect (m n : ℤ) :
    SmoothCircleVect.mulVect (cosNVect m) (cosNVect n) =
      (1 / 2 : ℝ) • (cosNVect (m + n) + cosNVect (m - n)) := by
  ext θ
  rw [SmoothCircleVect.mulVect_apply, SmoothCircleVect.smul_apply, SmoothCircleVect.add_apply,
    cosNVect_apply, cosNVect_apply, cosNVect_apply, cosNVect_apply]
  have h1 := Real.cos_add ((m : ℝ) * θ) ((n : ℝ) * θ)
  have h2 := Real.cos_sub ((m : ℝ) * θ) ((n : ℝ) * θ)
  have ha : ((m + n : ℤ) : ℝ) * θ = (m : ℝ) * θ + (n : ℝ) * θ := by push_cast; ring
  have hs : ((m - n : ℤ) : ℝ) * θ = (m : ℝ) * θ - (n : ℝ) * θ := by push_cast; ring
  rw [ha, hs, h1, h2]
  ring

theorem mulVect_sinNVect_sinNVect (m n : ℤ) :
    SmoothCircleVect.mulVect (sinNVect m) (sinNVect n) =
      (1 / 2 : ℝ) • (cosNVect (m - n) - cosNVect (m + n)) := by
  ext θ
  rw [SmoothCircleVect.mulVect_apply, SmoothCircleVect.smul_apply, SmoothCircleVect.sub_apply,
    sinNVect_apply, sinNVect_apply, cosNVect_apply, cosNVect_apply]
  have h1 := Real.cos_add ((m : ℝ) * θ) ((n : ℝ) * θ)
  have h2 := Real.cos_sub ((m : ℝ) * θ) ((n : ℝ) * θ)
  have ha : ((m + n : ℤ) : ℝ) * θ = (m : ℝ) * θ + (n : ℝ) * θ := by push_cast; ring
  have hs : ((m - n : ℤ) : ℝ) * θ = (m : ℝ) * θ - (n : ℝ) * θ := by push_cast; ring
  rw [ha, hs, h1, h2]
  ring

theorem mulVect_cosNVect_sinNVect (m n : ℤ) :
    SmoothCircleVect.mulVect (cosNVect m) (sinNVect n) =
      (1 / 2 : ℝ) • (sinNVect (m + n) - sinNVect (m - n)) := by
  ext θ
  rw [SmoothCircleVect.mulVect_apply, SmoothCircleVect.smul_apply, SmoothCircleVect.sub_apply,
    cosNVect_apply, sinNVect_apply, sinNVect_apply, sinNVect_apply]
  have h1 := Real.sin_add ((m : ℝ) * θ) ((n : ℝ) * θ)
  have h2 := Real.sin_sub ((m : ℝ) * θ) ((n : ℝ) * θ)
  have ha : ((m + n : ℤ) : ℝ) * θ = (m : ℝ) * θ + (n : ℝ) * θ := by push_cast; ring
  have hs : ((m - n : ℤ) : ℝ) * θ = (m : ℝ) * θ - (n : ℝ) * θ := by push_cast; ring
  rw [ha, hs, h1, h2]
  ring

/-- Real submodule of `SmoothCircleVect` spanned by trigonometric polynomials. -/
noncomputable def trigVectSpan : Submodule ℝ SmoothCircleVect :=
  Submodule.span ℝ (Set.range cosNVect ∪ Set.range sinNVect)

theorem trigVectSpan_eq :
    trigVectSpan = Submodule.span ℝ (Set.range cosNVect ∪ Set.range sinNVect) := by
  rfl

theorem cosNVect_mem_trigVectSpan (n : ℤ) : cosNVect n ∈ trigVectSpan :=
  Submodule.subset_span (Or.inl ⟨n, rfl⟩)

theorem sinNVect_mem_trigVectSpan (n : ℤ) : sinNVect n ∈ trigVectSpan :=
  Submodule.subset_span (Or.inr ⟨n, rfl⟩)

theorem constCircleVect_mem_trigVectSpan (r : ℝ) : constCircleVect r ∈ trigVectSpan := by
  have h : constCircleVect r = r • cosNVect 0 := by
    ext θ
    simp
  rw [h]
  exact Submodule.smul_mem _ r (cosNVect_mem_trigVectSpan 0)

theorem derivVect_mem_trigVectSpan {f : SmoothCircleVect} (hf : f ∈ trigVectSpan) :
    SmoothCircleVect.derivVect f ∈ trigVectSpan := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · rw [derivVect_cosNVect]
      exact Submodule.smul_mem _ _ (sinNVect_mem_trigVectSpan n)
    · rw [derivVect_sinNVect]
      exact Submodule.smul_mem _ _ (cosNVect_mem_trigVectSpan n)
  | zero =>
    have hz : SmoothCircleVect.derivVect (0 : SmoothCircleVect) = 0 := by
      ext θ; simp
    rw [hz]
    exact zero_mem _
  | add x y _ _ hx hy =>
    have ha : SmoothCircleVect.derivVect (x + y) =
        SmoothCircleVect.derivVect x + SmoothCircleVect.derivVect y := by
      ext θ; simp
    rw [ha]
    exact add_mem hx hy
  | smul r x _ hx =>
    have hs : SmoothCircleVect.derivVect (r • x) = r • SmoothCircleVect.derivVect x := by
      ext θ; simp
    rw [hs]
    exact Submodule.smul_mem _ r hx

theorem mulVect_mem_trigVectSpan {f g : SmoothCircleVect} (hf : f ∈ trigVectSpan)
    (hg : g ∈ trigVectSpan) : SmoothCircleVect.mulVect f g ∈ trigVectSpan := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    induction hg using Submodule.span_induction with
    | mem y hy =>
      rcases hx with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> rcases hy with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · rw [mulVect_cosNVect_cosNVect]
        exact Submodule.smul_mem _ _ (add_mem (cosNVect_mem_trigVectSpan _)
          (cosNVect_mem_trigVectSpan _))
      · rw [mulVect_cosNVect_sinNVect]
        exact Submodule.smul_mem _ _ (sub_mem (sinNVect_mem_trigVectSpan _)
          (sinNVect_mem_trigVectSpan _))
      · rw [mulVect_comm, mulVect_cosNVect_sinNVect]
        exact Submodule.smul_mem _ _ (sub_mem (sinNVect_mem_trigVectSpan _)
          (sinNVect_mem_trigVectSpan _))
      · rw [mulVect_sinNVect_sinNVect]
        exact Submodule.smul_mem _ _ (sub_mem (cosNVect_mem_trigVectSpan _)
          (cosNVect_mem_trigVectSpan _))
    | zero => rw [mulVect_zero]; exact zero_mem _
    | add y₁ y₂ _ _ hy₁ hy₂ => rw [mulVect_add]; exact add_mem hy₁ hy₂
    | smul r y _ hy => rw [mulVect_smul]; exact Submodule.smul_mem _ r hy
  | zero => rw [zero_mulVect]; exact zero_mem _
  | add x₁ x₂ _ _ hx₁ hx₂ => rw [add_mulVect]; exact add_mem hx₁ hx₂
  | smul r x _ hx => rw [smul_mulVect]; exact Submodule.smul_mem _ r hx

/-- The trigonometric-polynomial Lie subalgebra `\mathfrak{g}_{\mathrm{trig}} \le
\mathfrak{X}(S^1) \ltimes Lb`. -/
noncomputable def DiffBorelTrigLieAlg : LieSubalgebra ℝ DiffBorelLieAlg where
  carrier := {u : DiffBorelLieAlg |
    LoopBorelAlg.diag u.left.unop ∈ trigVectSpan ∧
      LoopBorelAlg.upper u.left.unop ∈ trigVectSpan ∧
      u.right ∈ trigVectSpan}
  zero_mem' := ⟨zero_mem _, zero_mem _, zero_mem _⟩
  add_mem' {u v} hu hv := ⟨add_mem hu.1 hv.1, add_mem hu.2.1 hv.2.1, add_mem hu.2.2 hv.2.2⟩
  smul_mem' r {u} hu := ⟨Submodule.smul_mem _ r hu.1, Submodule.smul_mem _ r hu.2.1,
    Submodule.smul_mem _ r hu.2.2⟩
  lie_mem' {u v} hu hv := by
    refine ⟨?_, ?_, ?_⟩
    · simp only [diffBorelLieAlg_bracket_left_unop, LoopBorelAlg.diag_sub,
        LoopBorelAlg.diag_add, LoopBorelAlg.lie_diag, vectFieldDerivLoop_diag, zero_add]
      exact sub_mem (mulVect_mem_trigVectSpan hu.2.2 (derivVect_mem_trigVectSpan hv.1))
        (mulVect_mem_trigVectSpan hv.2.2 (derivVect_mem_trigVectSpan hu.1))
    · simp only [diffBorelLieAlg_bracket_left_unop, LoopBorelAlg.upper_sub,
        LoopBorelAlg.upper_add, LoopBorelAlg.lie_upper, vectFieldDerivLoop_upper]
      refine sub_mem (add_mem (Submodule.smul_mem _ _ (sub_mem
        (mulVect_mem_trigVectSpan hv.1 hu.2.1) (mulVect_mem_trigVectSpan hu.1 hv.2.1)))
        (mulVect_mem_trigVectSpan hu.2.2 (derivVect_mem_trigVectSpan hv.2.1)))
        (mulVect_mem_trigVectSpan hv.2.2 (derivVect_mem_trigVectSpan hu.2.1))
    · rw [diffBorelLieAlg_bracket_right]
      have hl : ⁅u.right, v.right⁆ = SmoothCircleVect.mulVect u.right
          (SmoothCircleVect.derivVect v.right) -
          SmoothCircleVect.mulVect (SmoothCircleVect.derivVect u.right) v.right := by
        ext θ; simp [SmoothCircleVect.lie_apply]
      rw [hl]
      exact sub_mem (mulVect_mem_trigVectSpan hu.2.2 (derivVect_mem_trigVectSpan hv.2.2))
        (mulVect_mem_trigVectSpan (derivVect_mem_trigVectSpan hu.2.2) hv.2.2)

theorem mem_diffBorelTrigLieAlg_iff (u : DiffBorelLieAlg) :
    u ∈ DiffBorelTrigLieAlg ↔
      LoopBorelAlg.diag u.left.unop ∈ trigVectSpan ∧
        LoopBorelAlg.upper u.left.unop ∈ trigVectSpan ∧
        u.right ∈ trigVectSpan := by
  rfl

/-- Cosine vector field mode `\cos(m\theta)\partial_\theta` in `DiffBorelLieAlg`. -/
noncomputable def modeLc (m : ℤ) : DiffBorelLieAlg :=
  LieAlgebra.SemiDirectSum.inr vectFieldDerivation (cosNVect m)

/-- Sine vector field mode `\sin(m\theta)\partial_\theta` in `DiffBorelLieAlg`. -/
noncomputable def modeLs (m : ℤ) : DiffBorelLieAlg :=
  LieAlgebra.SemiDirectSum.inr vectFieldDerivation (sinNVect m)

/-- Diagonal Borel cosine mode `\cos(m\theta) H` in `DiffBorelLieAlg`. -/
noncomputable def modeHc (m : ℤ) : DiffBorelLieAlg :=
  LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨LoopBorelAlg.mkBorel (cosNVect m) 0⟩

/-- Diagonal Borel sine mode `\sin(m\theta) H` in `DiffBorelLieAlg`. -/
noncomputable def modeHs (m : ℤ) : DiffBorelLieAlg :=
  LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨LoopBorelAlg.mkBorel (sinNVect m) 0⟩

theorem modeLc_mem_trig (m : ℤ) : modeLc m ∈ DiffBorelTrigLieAlg :=
  ⟨zero_mem _, zero_mem _, cosNVect_mem_trigVectSpan m⟩

theorem modeLs_mem_trig (m : ℤ) : modeLs m ∈ DiffBorelTrigLieAlg :=
  ⟨zero_mem _, zero_mem _, sinNVect_mem_trigVectSpan m⟩

theorem modeHc_mem_trig (m : ℤ) : modeHc m ∈ DiffBorelTrigLieAlg :=
  ⟨cosNVect_mem_trigVectSpan m, zero_mem _, zero_mem _⟩

theorem modeHs_mem_trig (m : ℤ) : modeHs m ∈ DiffBorelTrigLieAlg :=
  ⟨sinNVect_mem_trigVectSpan m, zero_mem _, zero_mem _⟩

@[simp]
theorem modeLc_left (m : ℤ) : (modeLc m).left = 0 := by simp [modeLc]

@[simp]
theorem modeLc_right (m : ℤ) : (modeLc m).right = cosNVect m := by simp [modeLc]

@[simp]
theorem modeLs_left (m : ℤ) : (modeLs m).left = 0 := by simp [modeLs]

@[simp]
theorem modeLs_right (m : ℤ) : (modeLs m).right = sinNVect m := by simp [modeLs]

@[simp]
theorem modeHc_diag (m : ℤ) : LoopBorelAlg.diag (modeHc m).left.unop = cosNVect m := by
  simp [modeHc]

@[simp]
theorem modeHc_upper (m : ℤ) : LoopBorelAlg.upper (modeHc m).left.unop = 0 := by
  simp [modeHc]

@[simp]
theorem modeHc_right (m : ℤ) : (modeHc m).right = 0 := by simp [modeHc]

@[simp]
theorem modeHs_diag (m : ℤ) : LoopBorelAlg.diag (modeHs m).left.unop = sinNVect m := by
  simp [modeHs]

@[simp]
theorem modeHs_upper (m : ℤ) : LoopBorelAlg.upper (modeHs m).left.unop = 0 := by
  simp [modeHs]

@[simp]
theorem modeHs_right (m : ℤ) : (modeHs m).right = 0 := by simp [modeHs]

@[simp]
theorem modeLc_neg (m : ℤ) : modeLc (-m) = modeLc m := by
  simp [modeLc, cosNVect_neg]

@[simp]
theorem modeLs_neg (m : ℤ) : modeLs (-m) = -modeLs m := by
  simp [modeLs, sinNVect_neg]

@[simp]
theorem modeHc_neg (m : ℤ) : modeHc (-m) = modeHc m := by
  ext : 1
  · ext : 1; apply LoopBorelAlg.ext_entries <;> simp [cosNVect_neg]
  · simp

@[simp]
theorem modeHs_neg (m : ℤ) : modeHs (-m) = -modeHs m := by
  ext : 1
  · ext : 1; apply LoopBorelAlg.ext_entries <;> simp [sinNVect_neg]
  · simp

/-! ### 2. Global Zero-Mean Antiderivative and Explicit Coboundary Reduction -/

/-- Circle mean `\frac{1}{2\pi}\int_0^{2\pi} f(\theta)\,d\theta`. -/
noncomputable def meanVal (f : SmoothCircleVect) : ℝ :=
  (1 / (2 * Real.pi)) * circleIntegral f

/-- Zero-mean projection `f - \bar{f}` on `SmoothCircleVect`. -/
noncomputable def zeroMeanPart (f : SmoothCircleVect) : SmoothCircleVect :=
  f - constCircleVect (meanVal f)

theorem meanVal_def (f : SmoothCircleVect) :
    meanVal f = (1 / (2 * Real.pi)) * circleIntegral f := by rfl

theorem zeroMeanPart_eq (f : SmoothCircleVect) :
    zeroMeanPart f = f - constCircleVect (meanVal f) := by rfl

@[simp]
theorem circleIntegral_constCircleVect (r : ℝ) :
    circleIntegral (constCircleVect r) = 2 * Real.pi * r := by
  rw [circleIntegral_def]
  simp [constCircleVect_apply, mul_comm]

@[simp]
theorem circleIntegral_zeroMeanPart (f : SmoothCircleVect) :
    circleIntegral (zeroMeanPart f) = 0 := by
  rw [zeroMeanPart, circleIntegral_sub, circleIntegral_constCircleVect, meanVal]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

@[simp]
theorem meanVal_zeroMeanPart (f : SmoothCircleVect) :
    meanVal (zeroMeanPart f) = 0 := by
  simp [meanVal]

@[simp]
theorem meanVal_zero : meanVal 0 = 0 := by
  simp [meanVal]

@[simp]
theorem meanVal_add (f g : SmoothCircleVect) :
    meanVal (f + g) = meanVal f + meanVal g := by
  simp [meanVal, mul_add]

@[simp]
theorem meanVal_sub (f g : SmoothCircleVect) :
    meanVal (f - g) = meanVal f - meanVal g := by
  simp [meanVal, mul_sub]

@[simp]
theorem meanVal_smul (r : ℝ) (f : SmoothCircleVect) :
    meanVal (r • f) = r * meanVal f := by
  simp [meanVal]
  ring

@[simp]
theorem meanVal_constCircleVect (r : ℝ) : meanVal (constCircleVect r) = r := by
  simp only [meanVal, circleIntegral_constCircleVect]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

@[simp]
theorem meanVal_derivVect (f : SmoothCircleVect) :
    meanVal (SmoothCircleVect.derivVect f) = 0 := by
  simp [meanVal]

theorem meanVal_cosNVect {n : ℤ} (hn : n ≠ 0) : meanVal (cosNVect n) = 0 := by
  have h : cosNVect n = SmoothCircleVect.derivVect ((1 / (n : ℝ)) • sinNVect n) := by
    ext θ
    have hs : SmoothCircleVect.derivVect ((1 / (n : ℝ)) • sinNVect n) =
        (1 / (n : ℝ)) • SmoothCircleVect.derivVect (sinNVect n) := by
      ext t; simp
    rw [hs, derivVect_sinNVect]
    simp only [SmoothCircleVect.smul_apply, cosNVect_apply]
    have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    field_simp
  rw [h, meanVal_derivVect]

theorem meanVal_sinNVect (n : ℤ) : meanVal (sinNVect n) = 0 := by
  by_cases hn : n = 0
  · subst hn; simp [meanVal]
  · have h : sinNVect n = SmoothCircleVect.derivVect (-(1 / (n : ℝ)) • cosNVect n) := by
      ext θ
      have hs : SmoothCircleVect.derivVect (-(1 / (n : ℝ)) • cosNVect n) =
          -(1 / (n : ℝ)) • SmoothCircleVect.derivVect (cosNVect n) := by
        ext t; simp
      rw [hs, derivVect_cosNVect]
      simp only [SmoothCircleVect.smul_apply, sinNVect_apply]
      have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
      field_simp
    rw [h, meanVal_derivVect]

private theorem hasDerivAt_zeroMeanIntegral (f : SmoothCircleVect) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, zeroMeanPart f s) (zeroMeanPart f θ) θ :=
  intervalIntegral.integral_hasDerivAt_right
    ((zeroMeanPart f).continuous.intervalIntegrable (μ := volume) 0 θ)
    ((zeroMeanPart f).continuous.stronglyMeasurableAtFilter volume (nhds θ))
    (zeroMeanPart f).continuous.continuousAt

private theorem contDiff_of_hasDerivAt_contDiff {F g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hFg : ∀ θ, HasDerivAt F (g θ) θ) :
    ContDiff ℝ ∞ F := by
  have hdiff : Differentiable ℝ F := fun θ ↦ (hFg θ).differentiableAt
  have hderiv : deriv F = g := funext fun θ ↦ (hFg θ).deriv
  rw [contDiff_infty]
  intro n
  rcases n with _ | n
  · exact contDiff_zero.mpr hdiff.continuous
  · rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 from rfl,
      contDiff_succ_iff_deriv]
    refine ⟨hdiff, fun h ↦ by simp at h, ?_⟩
    rw [hderiv]
    exact contDiff_infty.mp hg n

/-- Periodic antiderivative `\theta \mapsto \int_0^\theta (f(s) - \bar{f})\,ds` of the
zero-mean part of `f`. -/
noncomputable def antiDeriv (f : SmoothCircleVect) : SmoothCircleVect where
  toFun θ := ∫ s in (0 : ℝ)..θ, zeroMeanPart f s
  contDiff := contDiff_of_hasDerivAt_contDiff (zeroMeanPart f).contDiff
    (hasDerivAt_zeroMeanIntegral f)
  periodic θ := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((zeroMeanPart f).continuous.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
      ((zeroMeanPart f).continuous.intervalIntegrable (μ := volume)
        (2 * Real.pi) (θ + 2 * Real.pi))
    have hper : (∫ s in (2 * Real.pi)..θ + 2 * Real.pi, zeroMeanPart f s) =
        ∫ s in (0 : ℝ)..θ, zeroMeanPart f s := by
      have hcomp := intervalIntegral.integral_comp_add_right
        (fun s ↦ zeroMeanPart f s) (2 * Real.pi) (a := (0 : ℝ)) (b := θ)
      rw [zero_add] at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      exact (zeroMeanPart f).periodic s
    have h0 : (∫ s in (0 : ℝ)..(2 * Real.pi), zeroMeanPart f s) = 0 :=
      circleIntegral_zeroMeanPart f
    change ∫ s in (0 : ℝ)..θ + 2 * Real.pi, zeroMeanPart f s =
      ∫ s in (0 : ℝ)..θ, zeroMeanPart f s
    linarith

/-- The unique zero-mean periodic antiderivative of `zeroMeanPart f`. -/
noncomputable def antiDerivZeroMean (f : SmoothCircleVect) : SmoothCircleVect :=
  zeroMeanPart (antiDeriv f)

@[simp]
theorem derivVect_antiDerivZeroMean (f : SmoothCircleVect) :
    SmoothCircleVect.derivVect (antiDerivZeroMean f) = zeroMeanPart f := by
  ext θ
  have hdiff : SmoothCircleVect.derivVect (antiDerivZeroMean f) =
      SmoothCircleVect.derivVect (antiDeriv f) -
        SmoothCircleVect.derivVect (constCircleVect (meanVal (antiDeriv f))) := by
    ext t; simp [antiDerivZeroMean, zeroMeanPart]
  rw [hdiff, SmoothCircleVect.sub_apply]
  have h1 : SmoothCircleVect.derivVect (antiDeriv f) θ = zeroMeanPart f θ := by
    rw [SmoothCircleVect.derivVect_apply]
    exact (hasDerivAt_zeroMeanIntegral f θ).deriv
  have h2 : SmoothCircleVect.derivVect (constCircleVect (meanVal (antiDeriv f))) θ = 0 := by
    simp
  rw [h1, h2, sub_zero]

@[simp]
theorem meanVal_antiDerivZeroMean (f : SmoothCircleVect) :
    meanVal (antiDerivZeroMean f) = 0 := by
  simp [antiDerivZeroMean]

theorem eq_zero_of_derivVect_eq_zero_of_meanVal_eq_zero {h : SmoothCircleVect}
    (hd : SmoothCircleVect.derivVect h = 0) (hm : meanVal h = 0) : h = 0 := by
  have hc : ∀ x y : ℝ, h x = h y :=
    is_const_of_deriv_eq_zero h.differentiable fun x ↦ by
      have := congrArg (fun k : SmoothCircleVect ↦ k x) hd
      simpa [SmoothCircleVect.derivVect_apply] using this
  have hconst : h = constCircleVect (h 0) := by
    ext x
    exact hc x 0
  have hm0 : h 0 = 0 := by
    have := hm
    rw [hconst, meanVal_constCircleVect] at this
    exact this
  rw [hconst, hm0]
  ext x
  simp

@[simp]
theorem antiDerivZeroMean_derivVect (f : SmoothCircleVect) :
    antiDerivZeroMean (SmoothCircleVect.derivVect f) = zeroMeanPart f := by
  rw [← sub_eq_zero]
  apply eq_zero_of_derivVect_eq_zero_of_meanVal_eq_zero
  · ext θ
    have hs : SmoothCircleVect.derivVect
        (antiDerivZeroMean (SmoothCircleVect.derivVect f) - zeroMeanPart f) =
        SmoothCircleVect.derivVect (antiDerivZeroMean (SmoothCircleVect.derivVect f)) -
          SmoothCircleVect.derivVect (zeroMeanPart f) := by
      ext t; simp
    have hs2 : SmoothCircleVect.derivVect (zeroMeanPart f) = SmoothCircleVect.derivVect f := by
      ext t; simp [zeroMeanPart]
    rw [hs, derivVect_antiDerivZeroMean, hs2, zeroMeanPart, meanVal_derivVect]
    simp
  · rw [meanVal_sub, meanVal_antiDerivZeroMean, meanVal_zeroMeanPart, sub_zero]

theorem antiDerivZeroMean_add (f g : SmoothCircleVect) :
    antiDerivZeroMean (f + g) = antiDerivZeroMean f + antiDerivZeroMean g := by
  rw [← sub_eq_zero]
  apply eq_zero_of_derivVect_eq_zero_of_meanVal_eq_zero
  · ext θ
    have hs : SmoothCircleVect.derivVect
        (antiDerivZeroMean (f + g) - (antiDerivZeroMean f + antiDerivZeroMean g)) =
        SmoothCircleVect.derivVect (antiDerivZeroMean (f + g)) -
          (SmoothCircleVect.derivVect (antiDerivZeroMean f) +
            SmoothCircleVect.derivVect (antiDerivZeroMean g)) := by
      ext t; simp
    rw [hs, derivVect_antiDerivZeroMean, derivVect_antiDerivZeroMean, derivVect_antiDerivZeroMean,
      zeroMeanPart, zeroMeanPart, zeroMeanPart]
    simp
    ring
  · simp

theorem antiDerivZeroMean_smul (r : ℝ) (f : SmoothCircleVect) :
    antiDerivZeroMean (r • f) = r • antiDerivZeroMean f := by
  rw [← sub_eq_zero]
  apply eq_zero_of_derivVect_eq_zero_of_meanVal_eq_zero
  · ext θ
    have hs : SmoothCircleVect.derivVect
        (antiDerivZeroMean (r • f) - r • antiDerivZeroMean f) =
        SmoothCircleVect.derivVect (antiDerivZeroMean (r • f)) -
          r • SmoothCircleVect.derivVect (antiDerivZeroMean f) := by
      ext t; simp
    rw [hs, derivVect_antiDerivZeroMean, derivVect_antiDerivZeroMean, zeroMeanPart, zeroMeanPart]
    simp
    ring
  · simp

/-- Linear map version of `antiDerivZeroMean` on `SmoothCircleVect`. -/
noncomputable def antiDerivLinear : SmoothCircleVect →ₗ[ℝ] SmoothCircleVect where
  toFun := antiDerivZeroMean
  map_add' := antiDerivZeroMean_add
  map_smul' := antiDerivZeroMean_smul

theorem antiDerivZeroMean_cosNVect (n : ℤ) :
    antiDerivZeroMean (cosNVect n) =
      if n = 0 then 0 else (1 / (n : ℝ)) • sinNVect n := by
  split_ifs with hn
  · subst hn
    apply eq_zero_of_derivVect_eq_zero_of_meanVal_eq_zero
    · simp [derivVect_antiDerivZeroMean, zeroMeanPart]
    · simp
  · rw [← sub_eq_zero]
    apply eq_zero_of_derivVect_eq_zero_of_meanVal_eq_zero
    · have hs : SmoothCircleVect.derivVect
          (antiDerivZeroMean (cosNVect n) - (1 / (n : ℝ)) • sinNVect n) =
          SmoothCircleVect.derivVect (antiDerivZeroMean (cosNVect n)) -
            (1 / (n : ℝ)) • SmoothCircleVect.derivVect (sinNVect n) := by
        ext t; simp
      rw [hs, derivVect_antiDerivZeroMean, derivVect_sinNVect, zeroMeanPart, meanVal_cosNVect hn]
      ext θ
      have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
      simp
      field_simp
      ring
    · rw [meanVal_sub, meanVal_antiDerivZeroMean, meanVal_smul, meanVal_sinNVect]
      ring

theorem antiDerivZeroMean_sinNVect (n : ℤ) :
    antiDerivZeroMean (sinNVect n) =
      if n = 0 then 0 else -(1 / (n : ℝ)) • cosNVect n := by
  split_ifs with hn
  · subst hn
    apply eq_zero_of_derivVect_eq_zero_of_meanVal_eq_zero
    · rw [derivVect_antiDerivZeroMean, zeroMeanPart, meanVal_sinNVect]
      ext θ; simp
    · simp
  · rw [← sub_eq_zero]
    apply eq_zero_of_derivVect_eq_zero_of_meanVal_eq_zero
    · have hs : SmoothCircleVect.derivVect
          (antiDerivZeroMean (sinNVect n) - -(1 / (n : ℝ)) • cosNVect n) =
          SmoothCircleVect.derivVect (antiDerivZeroMean (sinNVect n)) -
            -(1 / (n : ℝ)) • SmoothCircleVect.derivVect (cosNVect n) := by
        ext t; simp; ring
      rw [hs, derivVect_antiDerivZeroMean, derivVect_cosNVect, zeroMeanPart, meanVal_sinNVect n]
      ext θ
      have hn0 : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
      simp
      field_simp
      ring
    · rw [meanVal_sub, meanVal_antiDerivZeroMean, meanVal_smul, meanVal_cosNVect hn]
      ring

theorem antiDerivZeroMean_mem_trigVectSpan {f : SmoothCircleVect} (hf : f ∈ trigVectSpan) :
    antiDerivZeroMean f ∈ trigVectSpan := by
  change antiDerivLinear f ∈ trigVectSpan
  induction hf using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · simp only [antiDerivLinear, LinearMap.coe_mk, AddHom.coe_mk, antiDerivZeroMean_cosNVect]
      split_ifs
      · exact zero_mem _
      · exact Submodule.smul_mem _ _ (sinNVect_mem_trigVectSpan n)
    · simp only [antiDerivLinear, LinearMap.coe_mk, AddHom.coe_mk, antiDerivZeroMean_sinNVect]
      split_ifs
      · exact zero_mem _
      · exact Submodule.smul_mem _ _ (cosNVect_mem_trigVectSpan n)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

theorem zeroMeanPart_mem_trigVectSpan {f : SmoothCircleVect} (hf : f ∈ trigVectSpan) :
    zeroMeanPart f ∈ trigVectSpan :=
  sub_mem hf (constCircleVect_mem_trigVectSpan (meanVal f))

/-- Zero-mean projection on `DiffBorelLieAlg`. -/
noncomputable def zeroMeanPartAlg (u : DiffBorelLieAlg) : DiffBorelLieAlg :=
  LieAlgebra.SemiDirectSum.inl vectFieldDerivation
      ⟨LoopBorelAlg.mkBorel (zeroMeanPart (LoopBorelAlg.diag u.left.unop))
        (zeroMeanPart (LoopBorelAlg.upper u.left.unop))⟩ +
    LieAlgebra.SemiDirectSum.inr vectFieldDerivation (zeroMeanPart u.right)

/-- Componentwise zero-mean antiderivative `I` on `DiffBorelLieAlg`, satisfying
`[L_0, I(u)] = u - \bar{u}`. -/
noncomputable def antiDerivAlg : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg where
  toFun u :=
    LieAlgebra.SemiDirectSum.inl vectFieldDerivation
        ⟨LoopBorelAlg.mkBorel (antiDerivLinear (LoopBorelAlg.diag u.left.unop))
          (antiDerivLinear (LoopBorelAlg.upper u.left.unop))⟩ +
      LieAlgebra.SemiDirectSum.inr vectFieldDerivation (antiDerivLinear u.right)
  map_add' u v := by
    ext : 1
    · ext : 1
      apply LoopBorelAlg.ext_entries <;> simp [map_add]
    · simp [map_add]
  map_smul' r u := by
    ext : 1
    · ext : 1
      apply LoopBorelAlg.ext_entries <;> simp [map_smul]
    · simp [map_smul]

@[simp]
theorem zeroMeanPartAlg_diag (u : DiffBorelLieAlg) :
    LoopBorelAlg.diag (zeroMeanPartAlg u).left.unop =
      zeroMeanPart (LoopBorelAlg.diag u.left.unop) := by
  simp [zeroMeanPartAlg]

@[simp]
theorem zeroMeanPartAlg_upper (u : DiffBorelLieAlg) :
    LoopBorelAlg.upper (zeroMeanPartAlg u).left.unop =
      zeroMeanPart (LoopBorelAlg.upper u.left.unop) := by
  simp [zeroMeanPartAlg]

@[simp]
theorem zeroMeanPartAlg_right (u : DiffBorelLieAlg) :
    (zeroMeanPartAlg u).right = zeroMeanPart u.right := by
  simp [zeroMeanPartAlg]

theorem zeroMeanPartAlg_zero : zeroMeanPartAlg 0 = 0 := by
  ext : 1
  · ext : 1
    apply LoopBorelAlg.ext_entries <;> [ext θ; ext θ] <;> simp [zeroMeanPartAlg, zeroMeanPart]
  · ext θ; simp [zeroMeanPartAlg, zeroMeanPart]

theorem antiDerivZeroMean_eq (f : SmoothCircleVect) :
    antiDerivZeroMean f = zeroMeanPart (antiDeriv f) := by rfl

theorem antiDeriv_apply (f : SmoothCircleVect) (θ : ℝ) :
    antiDeriv f θ = ∫ s in (0 : ℝ)..θ, zeroMeanPart f s := by rfl

@[simp]
theorem antiDerivAlg_diag (u : DiffBorelLieAlg) :
    LoopBorelAlg.diag (antiDerivAlg u).left.unop =
      antiDerivZeroMean (LoopBorelAlg.diag u.left.unop) := by
  simp [antiDerivAlg, antiDerivLinear]

@[simp]
theorem antiDerivAlg_upper (u : DiffBorelLieAlg) :
    LoopBorelAlg.upper (antiDerivAlg u).left.unop =
      antiDerivZeroMean (LoopBorelAlg.upper u.left.unop) := by
  simp [antiDerivAlg, antiDerivLinear]

@[simp]
theorem antiDerivAlg_right (u : DiffBorelLieAlg) :
    (antiDerivAlg u).right = antiDerivZeroMean u.right := by
  simp [antiDerivAlg, antiDerivLinear]

theorem zeroMeanPartAlg_mem_trig {u : DiffBorelLieAlg} (hu : u ∈ DiffBorelTrigLieAlg) :
    zeroMeanPartAlg u ∈ DiffBorelTrigLieAlg :=
  ⟨by simpa using zeroMeanPart_mem_trigVectSpan hu.1,
   by simpa using zeroMeanPart_mem_trigVectSpan hu.2.1,
   by simpa using zeroMeanPart_mem_trigVectSpan hu.2.2⟩

theorem antiDerivAlg_mem_trig {u : DiffBorelLieAlg} (hu : u ∈ DiffBorelTrigLieAlg) :
    antiDerivAlg u ∈ DiffBorelTrigLieAlg :=
  ⟨by simpa using antiDerivZeroMean_mem_trigVectSpan hu.1,
   by simpa using antiDerivZeroMean_mem_trigVectSpan hu.2.1,
   by simpa using antiDerivZeroMean_mem_trigVectSpan hu.2.2⟩

theorem bracket_modeLc_zero_eq_deriv (u : DiffBorelLieAlg) :
    ⁅modeLc 0, u⁆ =
      LieAlgebra.SemiDirectSum.inl vectFieldDerivation
          ⟨LoopBorelAlg.mkBorel
            (SmoothCircleVect.derivVect (LoopBorelAlg.diag u.left.unop))
            (SmoothCircleVect.derivVect (LoopBorelAlg.upper u.left.unop))⟩ +
        LieAlgebra.SemiDirectSum.inr vectFieldDerivation
          (SmoothCircleVect.derivVect u.right) := by
  ext : 1
  · ext : 1
    apply LoopBorelAlg.ext_entries
    · simp only [modeLc, diffBorelLieAlg_bracket_left_unop, cosNVect_zero,
        LieAlgebra.SemiDirectSum.inr_eq_mk, LieAlgebra.SemiDirectSum.add_eq_mk,
        LieAlgebra.SemiDirectSum.inl_eq_mk, LoopBorelAlgOp.unop_zero, lie_zero, zero_add,
        LoopBorelAlgOp.unop_add, LoopBorelAlg.diag_add, LoopBorelAlg.mkBorel_diag]
      ext θ
      simp
    · simp only [modeLc, diffBorelLieAlg_bracket_left_unop, cosNVect_zero,
        LieAlgebra.SemiDirectSum.inr_eq_mk, LieAlgebra.SemiDirectSum.add_eq_mk,
        LieAlgebra.SemiDirectSum.inl_eq_mk, LoopBorelAlgOp.unop_zero, lie_zero, zero_add,
        LoopBorelAlgOp.unop_add, LoopBorelAlg.upper_add, LoopBorelAlg.mkBorel_upper]
      ext θ
      simp
  · rw [diffBorelLieAlg_bracket_right]
    simp only [modeLc, LieAlgebra.SemiDirectSum.inr_eq_mk, LieAlgebra.SemiDirectSum.add_eq_mk,
      LieAlgebra.SemiDirectSum.inl_eq_mk, cosNVect_zero, zero_add]
    have hcoe : (⇑(constCircleVect 1)) = fun _ ↦ 1 := rfl
    ext θ
    rw [SmoothCircleVect.lie_apply, SmoothCircleVect.derivVect_apply, hcoe]
    simp

theorem antiDerivAlg_bracket_modeLc_zero (u : DiffBorelLieAlg) :
    antiDerivAlg ⁅modeLc 0, u⁆ = zeroMeanPartAlg u := by
  rw [bracket_modeLc_zero_eq_deriv]
  ext : 1
  · ext : 1
    apply LoopBorelAlg.ext_entries <;>
      simp [antiDerivAlg, zeroMeanPartAlg, antiDerivLinear]
  · simp [antiDerivAlg, zeroMeanPartAlg, antiDerivLinear]

/-- Linear map extracting the upper-triangular component `(0, (0, y))` in `DiffBorelLieAlg`. -/
noncomputable def upperProjAlg : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg where
  toFun u := LieAlgebra.SemiDirectSum.inl vectFieldDerivation
    ⟨LoopBorelAlg.mkBorel 0 (LoopBorelAlg.upper u.left.unop)⟩
  map_add' u v := by
    ext : 1
    · ext : 1
      apply LoopBorelAlg.ext_entries <;> simp
    · simp
  map_smul' r u := by
    ext : 1
    · ext : 1
      apply LoopBorelAlg.ext_entries <;> simp
    · simp

@[simp]
theorem upperProjAlg_diag (u : DiffBorelLieAlg) :
    LoopBorelAlg.diag (upperProjAlg u).left.unop = 0 := by
  simp [upperProjAlg]

@[simp]
theorem upperProjAlg_upper (u : DiffBorelLieAlg) :
    LoopBorelAlg.upper (upperProjAlg u).left.unop = LoopBorelAlg.upper u.left.unop := by
  simp [upperProjAlg]

@[simp]
theorem upperProjAlg_right (u : DiffBorelLieAlg) :
    (upperProjAlg u).right = 0 := by
  simp [upperProjAlg]

@[simp]
theorem upperProjAlg_idem (u : DiffBorelLieAlg) :
    upperProjAlg (upperProjAlg u) = upperProjAlg u := by
  ext : 1
  · ext : 1; apply LoopBorelAlg.ext_entries <;> simp
  · simp

theorem upperProjAlg_mem_trig {u : DiffBorelLieAlg} (hu : u ∈ DiffBorelTrigLieAlg) :
    upperProjAlg u ∈ DiffBorelTrigLieAlg :=
  ⟨by simp [zero_mem], by simpa using hu.2.1, by simp [zero_mem]⟩

theorem bracket_modeHc_zero_eq (u : DiffBorelLieAlg) :
    ⁅modeHc 0, u⁆ = (-2 : ℝ) • upperProjAlg u := by
  ext : 1
  · ext : 1
    apply LoopBorelAlg.ext_entries
    · simp
    · simp only [modeHc_diag, modeHc_upper, modeHc_right,
        diffBorelLieAlg_bracket_left_unop, LoopBorelAlg.upper_sub, LoopBorelAlg.upper_add,
        LoopBorelAlg.lie_upper, cosNVect_zero, zero_mulVect, vectFieldDerivLoop_upper]
      ext θ
      simp
  · simp

/-- Explicit coboundary `1`-cochain `\beta_1(u) = B(L_0, I(u))` killing `B(L_0, u)` on all
zero-mean elements. -/
noncomputable def shiftBeta1 (B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ) :
    Dual ℝ DiffBorelLieAlg :=
  (B (modeLc 0)).comp antiDerivAlg

theorem shiftBeta1_apply (B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ)
    (u : DiffBorelLieAlg) : shiftBeta1 B u = B (modeLc 0) (antiDerivAlg u) := by rfl

/-- Explicit coboundary `1`-cochain `\beta_2(u) = -\frac{1}{2} B_1(H_0, E(u))` killing
`B_1(H_0, E(y))` for all upper-triangular loops. -/
noncomputable def shiftBeta2 (B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ) :
    Dual ℝ DiffBorelLieAlg :=
  (-(1 / 2 : ℝ)) • ((B (modeHc 0)).comp upperProjAlg)

theorem shiftBeta2_apply (B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ)
    (u : DiffBorelLieAlg) :
    shiftBeta2 B u = -(1 / 2 : ℝ) * B (modeHc 0) (upperProjAlg u) := by rfl

/-- Explicit coboundary `1`-cochain `\beta_3(u) = \alpha_1 \overline{u_{\mathfrak{X}}} +
\alpha_2 \overline{u_{\mathrm{diag}}}` adjusting the central modes `(L_0, H_0)`. -/
noncomputable def shiftBeta3 (α₁ α₂ : ℝ) : Dual ℝ DiffBorelLieAlg where
  toFun u := α₁ * meanVal u.right + α₂ * meanVal (LoopBorelAlg.diag u.left.unop)
  map_add' u v := by simp; ring
  map_smul' r u := by simp; ring

@[simp]
theorem shiftBeta3_apply (α₁ α₂ : ℝ) (u : DiffBorelLieAlg) :
    shiftBeta3 α₁ α₂ u = α₁ * meanVal u.right + α₂ * meanVal (LoopBorelAlg.diag u.left.unop) :=
  by rfl

/-- Modify a bilinear form `B` by the coboundary `d\beta`. -/
noncomputable def subCoboundary (B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ)
    (β : Dual ℝ DiffBorelLieAlg) : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ B u v - β ⁅u, v⁆
      map_add' := fun v₁ v₂ ↦ by rw [lie_add, map_add, map_add]; ring
      map_smul' := fun r v ↦ by
        rw [lie_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, RingHom.id_apply]
        ring }
  map_add' u₁ u₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    rw [map_add, LinearMap.add_apply, add_lie, map_add]
    ring
  map_smul' r u := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    rw [map_smul, LinearMap.smul_apply, smul_lie, map_smul, smul_eq_mul, smul_eq_mul]
    ring

@[simp]
theorem subCoboundary_apply (B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ)
    (β : Dual ℝ DiffBorelLieAlg) (u v : DiffBorelLieAlg) :
    subCoboundary B β u v = B u v - β ⁅u, v⁆ := by rfl

theorem subCoboundary_alt {B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ}
    (halt : ∀ x ∈ DiffBorelTrigLieAlg, B x x = 0) (β : Dual ℝ DiffBorelLieAlg) :
    ∀ x ∈ DiffBorelTrigLieAlg, subCoboundary B β x x = 0 := fun x hx ↦ by
  simp only [subCoboundary, LinearMap.coe_mk, AddHom.coe_mk]
  rw [lie_self, map_zero, halt x hx, sub_zero]

theorem subCoboundary_cocycle {B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ}
    (hcoc : ∀ x ∈ DiffBorelTrigLieAlg, ∀ y ∈ DiffBorelTrigLieAlg, ∀ z ∈ DiffBorelTrigLieAlg,
      B x ⁅y, z⁆ = B ⁅x, y⁆ z + B y ⁅x, z⁆)
    (β : Dual ℝ DiffBorelLieAlg) :
    ∀ x ∈ DiffBorelTrigLieAlg, ∀ y ∈ DiffBorelTrigLieAlg, ∀ z ∈ DiffBorelTrigLieAlg,
      subCoboundary B β x ⁅y, z⁆ =
        subCoboundary B β ⁅x, y⁆ z + subCoboundary B β y ⁅x, z⁆ := by
  intro x hx y hy z hz
  simp only [subCoboundary, LinearMap.coe_mk, AddHom.coe_mk]
  have hB := hcoc x hx y hy z hz
  have hjac := lie_jacobi x y z
  have hjac0 : β ⁅x, ⁅y, z⁆⁆ + β ⁅y, ⁅z, x⁆⁆ + β ⁅z, ⁅x, y⁆⁆ = 0 := by
    rw [← map_add, ← map_add, hjac, map_zero]
  have h1 : ⁅y, ⁅z, x⁆⁆ = -⁅y, ⁅x, z⁆⁆ := by rw [← lie_skew z x, lie_neg]
  have h2 : ⁅z, ⁅x, y⁆⁆ = -⁅⁅x, y⁆, z⁆ := by rw [← lie_skew z ⁅x, y⁆]
  rw [h1, h2, map_neg, map_neg] at hjac0
  linarith

theorem skew_on_trig {B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ}
    (halt : ∀ x ∈ DiffBorelTrigLieAlg, B x x = 0)
    {x y : DiffBorelLieAlg} (hx : x ∈ DiffBorelTrigLieAlg) (hy : y ∈ DiffBorelTrigLieAlg) :
    B x y = -B y x := by
  have h := halt (x + y) (DiffBorelTrigLieAlg.add_mem hx hy)
  simp only [map_add, LinearMap.add_apply, halt x hx, halt y hy, zero_add, add_zero] at h
  linarith

theorem shift1_zeroMean (B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ)
    {u : DiffBorelLieAlg} (hu : zeroMeanPartAlg u = u) :
    subCoboundary B (shiftBeta1 B) (modeLc 0) u = 0 := by
  dsimp only [subCoboundary, LinearMap.coe_mk, AddHom.coe_mk, shiftBeta1, LinearMap.comp_apply]
  rw [antiDerivAlg_bracket_modeLc_zero, hu, sub_self]

theorem shift1_L0_H0 {B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ}
    (halt : ∀ x ∈ DiffBorelTrigLieAlg, B x x = 0)
    (hcoc : ∀ x ∈ DiffBorelTrigLieAlg, ∀ y ∈ DiffBorelTrigLieAlg, ∀ z ∈ DiffBorelTrigLieAlg,
      B x ⁅y, z⁆ = B ⁅x, y⁆ z + B y ⁅x, z⁆) :
    B (modeLc 0) (modeHc 0) = 0 := by
  have hL0 : ⁅modeLc 1, modeLs 1⁆ = modeLc 0 := by
    ext : 1
    · ext : 1
      apply LoopBorelAlg.ext_entries <;> simp [modeLc, modeLs]
    · rw [diffBorelLieAlg_bracket_right]
      simp only [modeLc, modeLs, LieAlgebra.SemiDirectSum.inr_eq_mk, cosNVect_zero]
      ext θ
      simp only [SmoothCircleVect.lie_apply, cosNVect_apply, sinNVect_apply, Int.cast_one,
        one_mul, constCircleVect_apply]
      have hcos : (⇑(cosNVect 1)) = Real.cos := funext fun t ↦ by simp
      have hsin : (⇑(sinNVect 1)) = Real.sin := funext fun t ↦ by simp
      have hdc : deriv Real.cos θ = -Real.sin θ := (Real.hasDerivAt_cos θ).deriv
      have hds : deriv Real.sin θ = Real.cos θ := (Real.hasDerivAt_sin θ).deriv
      change Real.cos θ * deriv (⇑(sinNVect 1)) θ -
          deriv (⇑(cosNVect 1)) θ * Real.sin θ = 1
      rw [hcos, hsin, hdc, hds]
      have h := Real.cos_sq_add_sin_sq θ
      rw [sq, sq] at h
      linarith
  have hH_Lc : ⁅modeHc 0, modeLc 1⁆ = 0 := by
    rw [bracket_modeHc_zero_eq]
    ext : 1
    · ext : 1; apply LoopBorelAlg.ext_entries <;> simp [upperProjAlg, modeLc]
    · simp [upperProjAlg, modeLc]
  have hH_Ls : ⁅modeHc 0, modeLs 1⁆ = 0 := by
    rw [bracket_modeHc_zero_eq]
    ext : 1
    · ext : 1; apply LoopBorelAlg.ext_entries <;> simp [upperProjAlg, modeLs]
    · simp [upperProjAlg, modeLs]
  have hc := hcoc (modeHc 0) (modeHc_mem_trig 0) (modeLc 1) (modeLc_mem_trig 1)
    (modeLs 1) (modeLs_mem_trig 1)
  rw [hL0, hH_Lc, hH_Ls, map_zero, LinearMap.zero_apply, map_zero, zero_add] at hc
  have hskew := skew_on_trig halt (modeLc_mem_trig 0) (modeHc_mem_trig 0)
  linarith

theorem shift2_kill_upper {B : DiffBorelLieAlg →ₗ[ℝ] DiffBorelLieAlg →ₗ[ℝ] ℝ}
    (halt : ∀ x ∈ DiffBorelTrigLieAlg, B x x = 0)
    (hcoc : ∀ x ∈ DiffBorelTrigLieAlg, ∀ y ∈ DiffBorelTrigLieAlg, ∀ z ∈ DiffBorelTrigLieAlg,
      B x ⁅y, z⁆ = B ⁅x, y⁆ z + B y ⁅x, z⁆)
    (hL0 : ∀ u ∈ DiffBorelTrigLieAlg, zeroMeanPartAlg u = u → B (modeLc 0) u = 0) :
    let B₂ := subCoboundary B (shiftBeta2 B)
    (∀ u ∈ DiffBorelTrigLieAlg, zeroMeanPartAlg u = u → B₂ (modeLc 0) u = 0) ∧
      (B₂ (modeLc 0) (modeHc 0) = 0) ∧
      (∀ u ∈ DiffBorelTrigLieAlg, ∀ v ∈ DiffBorelTrigLieAlg,
        upperProjAlg u = u → B₂ u v = 0) ∧
      (∀ u ∈ DiffBorelTrigLieAlg, ∀ v ∈ DiffBorelTrigLieAlg,
        upperProjAlg v = v → B₂ u v = 0) := by
  intro B₂
  have hL0_H0 : B (modeLc 0) (modeHc 0) = 0 := shift1_L0_H0 halt hcoc
  have hL0_H0_br : ⁅modeLc 0, modeHc 0⁆ = 0 := by
    rw [← neg_eq_zero, lie_skew, bracket_modeHc_zero_eq]
    ext : 1
    · ext : 1; apply LoopBorelAlg.ext_entries <;> simp [upperProjAlg, modeLc]
    · simp [upperProjAlg, modeLc]
  have h2_L0 : ∀ u ∈ DiffBorelTrigLieAlg, zeroMeanPartAlg u = u → B₂ (modeLc 0) u = 0 := by
    intro u hu_mem hu
    simp only [B₂, subCoboundary, LinearMap.coe_mk, AddHom.coe_mk, shiftBeta2,
      LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    rw [hL0 u hu_mem hu, zero_sub]
    have hbr_zm : ⁅modeLc 0, upperProjAlg u⁆ = upperProjAlg ⁅modeLc 0, u⁆ := by
      rw [bracket_modeLc_zero_eq_deriv, bracket_modeLc_zero_eq_deriv]
      ext : 1
      · ext : 1
        apply LoopBorelAlg.ext_entries <;> simp [upperProjAlg]
      · simp [upperProjAlg]
    have hc := hcoc (modeLc 0) (modeLc_mem_trig 0) (modeHc 0) (modeHc_mem_trig 0)
      (upperProjAlg u) (upperProjAlg_mem_trig hu_mem)
    have hH0u : ⁅modeHc 0, upperProjAlg u⁆ = (-2 : ℝ) • upperProjAlg u := by
      rw [bracket_modeHc_zero_eq, upperProjAlg_idem]
    rw [hH0u, map_smul, smul_eq_mul, hL0_H0_br, map_zero, LinearMap.zero_apply, zero_add] at hc
    have hlhs : B (modeLc 0) (upperProjAlg u) = 0 := by
      have huzm : zeroMeanPartAlg (upperProjAlg u) = upperProjAlg u := by
        ext : 1
        · ext : 1
          apply LoopBorelAlg.ext_entries
          · ext θ; simp [zeroMeanPartAlg, upperProjAlg, zeroMeanPart]
          · have hu2 := congrArg (fun w : DiffBorelLieAlg ↦ LoopBorelAlg.upper w.left.unop) hu
            simpa [zeroMeanPartAlg, upperProjAlg] using hu2
        · ext θ; simp [zeroMeanPartAlg, upperProjAlg, zeroMeanPart]
      exact hL0 (upperProjAlg u) (upperProjAlg_mem_trig hu_mem) huzm
    rw [hlhs, mul_zero, hbr_zm] at hc
    have hz : B (modeHc 0) (upperProjAlg ⁅modeLc 0, u⁆) = 0 := hc.symm
    rw [hz]
    ring
  have h2_L0_H0 : B₂ (modeLc 0) (modeHc 0) = 0 := by
    simp only [B₂, subCoboundary, LinearMap.coe_mk, AddHom.coe_mk, shiftBeta2,
      LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    rw [hL0_H0_br, map_zero, map_zero, mul_zero, sub_zero, hL0_H0]
  have h2_H0_upper : ∀ y, B₂ (modeHc 0) (upperProjAlg y) = 0 := by
    intro y
    simp only [B₂, subCoboundary, LinearMap.coe_mk, AddHom.coe_mk, shiftBeta2,
      LinearMap.smul_apply, LinearMap.comp_apply, smul_eq_mul]
    rw [bracket_modeHc_zero_eq]
    simp only [map_smul, smul_eq_mul, upperProjAlg_idem]
    ring
  have h2_coc := subCoboundary_cocycle hcoc (shiftBeta2 B)
  have h2_alt := subCoboundary_alt halt (shiftBeta2 B)
  have h2_right : ∀ u ∈ DiffBorelTrigLieAlg, ∀ v ∈ DiffBorelTrigLieAlg,
      upperProjAlg v = v → B₂ u v = 0 := by
    intro u hu_mem v hv_mem hv
    have hv' : v = upperProjAlg v := hv.symm
    have hH0v : ⁅modeHc 0, v⁆ = (-2 : ℝ) • v := by rw [bracket_modeHc_zero_eq, hv]
    have hu_decomp : ⁅modeHc 0, u⁆ = (-2 : ℝ) • upperProjAlg u := bracket_modeHc_zero_eq u
    have hc := h2_coc (modeHc 0) (modeHc_mem_trig 0) u hu_mem v hv_mem
    rw [hH0v, hu_decomp, map_smul, LinearMap.smul_apply, map_smul,
      smul_eq_mul, smul_eq_mul] at hc
    have hbr_upper : upperProjAlg ⁅u, v⁆ = ⁅u, v⁆ := by
      have hv_right : v.right = 0 := by rw [hv']; simp [upperProjAlg]
      have hv_diag : LoopBorelAlg.diag v.left.unop = 0 := by rw [hv']; simp [upperProjAlg]
      ext : 1
      · ext : 1
        apply LoopBorelAlg.ext_entries
        · simp [upperProjAlg, hv_right, hv_diag]
        · simp [upperProjAlg]
      · simp [upperProjAlg, hv_right]
    have hlhs : B₂ (modeHc 0) ⁅u, v⁆ = 0 := by rw [← hbr_upper]; exact h2_H0_upper ⁅u, v⁆
    rw [hlhs] at hc
    have h_uu : ∀ w₁ ∈ DiffBorelTrigLieAlg, ∀ w₂ ∈ DiffBorelTrigLieAlg,
        upperProjAlg w₁ = w₁ → upperProjAlg w₂ = w₂ → B₂ w₁ w₂ = 0 := by
      intro w₁ hw₁_mem w₂ hw₂_mem hw₁ hw₂
      have hc' := h2_coc (modeHc 0) (modeHc_mem_trig 0) w₁ hw₁_mem w₂ hw₂_mem
      have hbr0 : ⁅w₁, w₂⁆ = 0 := by
        have hw₁' : w₁ = upperProjAlg w₁ := hw₁.symm
        have hw₂' : w₂ = upperProjAlg w₂ := hw₂.symm
        ext : 1
        · ext : 1
          apply LoopBorelAlg.ext_entries
          · rw [hw₁', hw₂']; simp [upperProjAlg]
          · rw [hw₁', hw₂']; simp [upperProjAlg]
        · rw [hw₁', hw₂']; simp [upperProjAlg]
      rw [hbr0, map_zero, bracket_modeHc_zero_eq, hw₁, bracket_modeHc_zero_eq, hw₂,
        map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul] at hc'
      linarith
    have h1 : B₂ (upperProjAlg u) v = 0 :=
      h_uu (upperProjAlg u) (upperProjAlg_mem_trig hu_mem) v hv_mem
        (upperProjAlg_idem u) hv
    rw [h1, mul_zero, zero_add] at hc
    linarith
  have h2_left : ∀ u ∈ DiffBorelTrigLieAlg, ∀ v ∈ DiffBorelTrigLieAlg,
      upperProjAlg u = u → B₂ u v = 0 := by
    intro u hu_mem v hv_mem hu
    rw [skew_on_trig h2_alt hu_mem hv_mem, h2_right v hv_mem u hu_mem hu, neg_zero]
  exact ⟨h2_L0, h2_L0_H0, h2_left, h2_right⟩

end Papers.arxiv_2509_16169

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

public import Papers.arxiv_2509_16169.CircleBorelGroup
public import Papers.arxiv_2509_16169.SemidirectReduction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Basis 2-Cocycles on `\mathfrak{X}(S^1) \ltimes Lb`, Gelfand–Fuchs Cocycle, and Stabilizer

This module formalizes the second half of Section 3.0
(`Paper/Sec3/3.0_Intro_The_gr_and_the_alg.tex`, lines 98–178) of Viacheslav Goncharov,
*"An easier way to compute 2-cocycles coming from a reduction for semidirect products"*
(`arXiv:2509.16169v2`).

## Main declarations

* `Papers.arxiv_2509_16169.mkRealTwoCocycle` and
  `Papers.arxiv_2509_16169.realTwoCochainEval_mkRealTwoCocycle`: helper constructor for
  real-valued Lie algebra `2`-cocycles from alternating bilinear forms satisfying the cyclic
  cocycle identity.
* `Papers.arxiv_2509_16169.cocycleC1`, `Papers.arxiv_2509_16169.cocycleC2`,
  `Papers.arxiv_2509_16169.gelfandFuchsCocycle`, and
  `Papers.arxiv_2509_16169.combinedCocycle`: the three basis `2`-cocycles `c_1, c_2, c_3` on
  `\mathfrak{g} = \mathfrak{X}(S^1) \ltimes Lb` (`Eq. (3.9)`), the relation between `c_3` and
  `LieAlgebra.Virasoro.gelfandFuchsCocycle`, and their linear combination
  `c = \lambda_1 c_1 + \lambda_2 c_2 + \lambda_3 c_3`.
* `Papers.arxiv_2509_16169.combinedCocycle_coboundary_iff_zero`: cohomological linear
  independence of `[c_1], [c_2], [c_3]` in `H^2(\mathfrak{g}, \mathbb{R})`.
* `Papers.arxiv_2509_16169.borelEta`, `Papers.arxiv_2509_16169.LambdaConsistency`,
  `Papers.arxiv_2509_16169.stabilizerLoopLift`, `Papers.arxiv_2509_16169.stabilizerElement`,
  `Papers.arxiv_2509_16169.mem_stabilizer_iff_eq_stabilizerElement`,
  `Papers.arxiv_2509_16169.stabilizerSubalgebra_isCompl_loopBorelIdeal`, and
  `combinedCocycle_eq_zero_on_stabilizer`: the functional `(\eta, a)`, the parameter consistency
  relation `\lambda_1/4 + \lambda_2 - 2\lambda_3 = 0`, the explicit stabilizer
  `\mathfrak{g}_{(\eta, a)}`, the direct-sum decomposition `\mathfrak{g}_{(\eta, a)} \oplus Lb =
  \mathfrak{g}` (Proposition, line 167), and vanishing of `c` on `\mathfrak{g}_{(\eta, a)}`.

## Source correspondence

* Section 3.0 (`Paper/Sec3/3.0_Intro_The_gr_and_the_alg.tex`), Eqs. (3.8)–(3.13) and Proposition
  (line 167): `cocycleC1`, `cocycleC2`, `gelfandFuchsCocycle`,
  `combinedCocycle`, `combinedCocycle_coboundary_iff_zero`, `borelEta`, `LambdaConsistency`,
  `stabilizerElement`, `mem_stabilizer_iff_eq_stabilizerElement`,
  `stabilizerSubalgebra_isCompl_loopBorelIdeal`, `combinedCocycle_eq_zero_on_stabilizer`.
-/

public section

open LieAlgebra.Virasoro LieModule.Cohomology Module MeasureTheory intervalIntegral
open scoped Real ContDiff

namespace Papers.arxiv_2509_16169

/-! ### Private Algebraic Helpers on `SmoothCircleVect` -/

private theorem derivVect_zero : SmoothCircleVect.derivVect 0 = 0 := by
  ext θ
  simp

private theorem derivVect_add (f g : SmoothCircleVect) :
    SmoothCircleVect.derivVect (f + g) =
      SmoothCircleVect.derivVect f + SmoothCircleVect.derivVect g := by
  ext θ
  simp only [SmoothCircleVect.derivVect_apply, SmoothCircleVect.add_apply]
  have h : (⇑(f + g)) = f.toFun + g.toFun := rfl
  rw [h]
  exact deriv_add (f.differentiable θ) (g.differentiable θ)

private theorem derivVect_sub (f g : SmoothCircleVect) :
    SmoothCircleVect.derivVect (f - g) =
      SmoothCircleVect.derivVect f - SmoothCircleVect.derivVect g := by
  ext θ
  simp only [SmoothCircleVect.derivVect_apply, SmoothCircleVect.sub_apply]
  have h : (⇑(f - g)) = f.toFun - g.toFun := rfl
  rw [h]
  exact deriv_sub (f.differentiable θ) (g.differentiable θ)

private theorem derivVect_neg (f : SmoothCircleVect) :
    SmoothCircleVect.derivVect (-f) = -SmoothCircleVect.derivVect f := by
  ext θ
  simp only [SmoothCircleVect.derivVect_apply, SmoothCircleVect.neg_apply]
  have h : (⇑(-f)) = -f.toFun := rfl
  rw [h]
  exact ((f.differentiable θ).hasDerivAt.neg).deriv

private theorem derivVect_smul (r : ℝ) (f : SmoothCircleVect) :
    SmoothCircleVect.derivVect (r • f) = r • SmoothCircleVect.derivVect f := by
  ext θ
  simp only [SmoothCircleVect.derivVect_apply, SmoothCircleVect.smul_apply]
  have h : (⇑(r • f)) = fun y ↦ r * f.toFun y := rfl
  rw [h]
  exact deriv_const_mul r (f.differentiable θ)

private theorem derivVect_toFun (f : SmoothCircleVect) :
    (SmoothCircleVect.derivVect f).toFun = deriv f.toFun :=
  funext fun θ ↦ SmoothCircleVect.derivVect_apply f θ

/-! ### 1. Helper Constructor for Real-Valued Lie Algebra 2-Cocycles -/

/-- Helper to construct a real-valued `2`-cocycle on a real Lie algebra from an alternating
bilinear form satisfying the cyclic cocycle identity. -/
@[expose] def mkRealTwoCocycle {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : L →ₗ[ℝ] L →ₗ[ℝ] ℝ)
    (halt : ∀ x : L, B x x = 0)
    (hcoc : ∀ x y z : L, B x ⁅y, z⁆ = B ⁅x, y⁆ z + B y ⁅x, z⁆) :
    twoCocycle ℝ L (TrivialLieModule ℝ L ℝ) :=
  ⟨{ val := B.compr₂ (TrivialLieModule.equiv ℝ L ℝ).symm.toLinearMap
     property := LieModule.Cohomology.mem_twoCochain_iff.2 fun x ↦ by
       simp [halt x] },
   (LieModule.Cohomology.mem_twoCocycle_iff_of_trivial ℝ L (TrivialLieModule ℝ L ℝ) _).2
     fun x y z ↦ by
       apply (TrivialLieModule.equiv ℝ L ℝ).injective
       change (TrivialLieModule.equiv ℝ L ℝ)
           (B.compr₂ (TrivialLieModule.equiv ℝ L ℝ).symm.toLinearMap x ⁅y, z⁆) =
         (TrivialLieModule.equiv ℝ L ℝ)
           (B.compr₂ (TrivialLieModule.equiv ℝ L ℝ).symm.toLinearMap ⁅x, y⁆ z +
            B.compr₂ (TrivialLieModule.equiv ℝ L ℝ).symm.toLinearMap y ⁅x, z⁆)
       simp [hcoc x y z]⟩

theorem realTwoCochainEval_mkRealTwoCocycle {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (B : L →ₗ[ℝ] L →ₗ[ℝ] ℝ)
    (halt : ∀ x : L, B x x = 0)
    (hcoc : ∀ x y z : L, B x ⁅y, z⁆ = B ⁅x, y⁆ z + B y ⁅x, z⁆)
    (x y : L) :
    realTwoCochainEval (mkRealTwoCocycle B halt hcoc).1 x y = B x y :=
  (TrivialLieModule.equiv ℝ L ℝ).apply_symm_apply (B x y)

/-! ### 2. The Three Basis 2-Cocycles `c_1, c_2, c_3` (`Eq. (3.9)`) -/

/-- The first `2`-cocycle `c_1((f_1\partial, b_1), (f_2\partial, b_2)) =
\int_{S^1} x_1 x_2'\,d\theta` on `\mathfrak{X}(S^1) \ltimes Lb`
(`3.0_Intro_The_gr_and_the_alg.tex`, Eq. (3.9), line 113). -/
@[expose] noncomputable def cocycleC1 :
    twoCocycle ℝ DiffBorelLieAlg (TrivialLieModule ℝ DiffBorelLieAlg ℝ) :=
  mkRealTwoCocycle
    { toFun := fun u ↦
        { toFun := fun v ↦
            circleIntegral (SmoothCircleVect.mulVect (LoopBorelAlg.diag u.left.unop)
              (SmoothCircleVect.derivVect (LoopBorelAlg.diag v.left.unop)))
          map_add' := fun v₁ v₂ ↦ by
            change circleIntegral (SmoothCircleVect.mulVect (LoopBorelAlg.diag u.left.unop)
                (SmoothCircleVect.derivVect
                  (LoopBorelAlg.diag v₁.left.unop + LoopBorelAlg.diag v₂.left.unop))) = _
            rw [derivVect_add, mulVect_add, circleIntegral_add]
          map_smul' := fun r v ↦ by
            change circleIntegral (SmoothCircleVect.mulVect (LoopBorelAlg.diag u.left.unop)
                (SmoothCircleVect.derivVect (r • LoopBorelAlg.diag v.left.unop))) = _
            rw [derivVect_smul, mulVect_smul, circleIntegral_smul]
            rfl }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        change circleIntegral (SmoothCircleVect.mulVect
            (LoopBorelAlg.diag u₁.left.unop + LoopBorelAlg.diag u₂.left.unop)
            (SmoothCircleVect.derivVect (LoopBorelAlg.diag v.left.unop))) = _
        rw [add_mulVect, circleIntegral_add]
        rfl
      map_smul' := fun r u ↦ by
        ext v
        change circleIntegral (SmoothCircleVect.mulVect (r • LoopBorelAlg.diag u.left.unop)
            (SmoothCircleVect.derivVect (LoopBorelAlg.diag v.left.unop))) = _
        rw [smul_mulVect, circleIntegral_smul]
        rfl }
    (fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      set x := LoopBorelAlg.diag u.left.unop
      have hibp := circleIntegral_mulVect_derivVect x x
      rw [mulVect_comm (SmoothCircleVect.derivVect x) x] at hibp
      linarith)
    (fun u v w ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, diffBorelLieAlg_bracket_left_unop,
        LoopBorelAlg.diag_sub, LoopBorelAlg.diag_add, LoopBorelAlg.lie_diag,
        vectFieldDerivLoop_diag, zero_add]
      set x₁ := LoopBorelAlg.diag u.left.unop
      set x₂ := LoopBorelAlg.diag v.left.unop
      set x₃ := LoopBorelAlg.diag w.left.unop
      have h1 := circleIntegral_mulVect_derivVect x₁
        (SmoothCircleVect.mulVect v.right (SmoothCircleVect.derivVect x₃) -
          SmoothCircleVect.mulVect w.right (SmoothCircleVect.derivVect x₂))
      have h2 := circleIntegral_mulVect_derivVect x₂
        (SmoothCircleVect.mulVect u.right (SmoothCircleVect.derivVect x₃))
      have h3 := circleIntegral_mulVect_derivVect x₂
        (SmoothCircleVect.mulVect w.right (SmoothCircleVect.derivVect x₁))
      rw [h1, derivVect_sub, mulVect_sub (SmoothCircleVect.derivVect x₁), circleIntegral_sub,
        mulVect_sub x₂, circleIntegral_sub, h2, h3]
      have hid :
          -SmoothCircleVect.mulVect (SmoothCircleVect.derivVect x₁)
              (SmoothCircleVect.mulVect v.right (SmoothCircleVect.derivVect x₃) -
                SmoothCircleVect.mulVect w.right (SmoothCircleVect.derivVect x₂)) =
            SmoothCircleVect.mulVect
                (SmoothCircleVect.mulVect u.right (SmoothCircleVect.derivVect x₂) -
                  SmoothCircleVect.mulVect v.right (SmoothCircleVect.derivVect x₁))
                (SmoothCircleVect.derivVect x₃) +
              (-SmoothCircleVect.mulVect (SmoothCircleVect.derivVect x₂)
                  (SmoothCircleVect.mulVect u.right (SmoothCircleVect.derivVect x₃)) -
                -SmoothCircleVect.mulVect (SmoothCircleVect.derivVect x₂)
                  (SmoothCircleVect.mulVect w.right (SmoothCircleVect.derivVect x₁))) := by
        ext θ
        simp only [SmoothCircleVect.neg_apply, SmoothCircleVect.mulVect_apply,
          SmoothCircleVect.sub_apply, SmoothCircleVect.add_apply]
        ring
      have hcongr := congrArg circleIntegral hid
      simp only [mulVect_sub, circleIntegral_add, circleIntegral_sub, circleIntegral_neg] at hcongr
      linarith)

theorem realTwoCochainEval_cocycleC1 (u v : DiffBorelLieAlg) :
    realTwoCochainEval cocycleC1.1 u v =
      circleIntegral (SmoothCircleVect.mulVect (LoopBorelAlg.diag u.left.unop)
        (SmoothCircleVect.derivVect (LoopBorelAlg.diag v.left.unop))) :=
  realTwoCochainEval_mkRealTwoCocycle _ _ _ u v

/-- The second `2`-cocycle `c_2((f_1\partial, b_1), (f_2\partial, b_2)) =
\int_{S^1} (f_1'' x_2 - f_2'' x_1)\,d\theta` (`3.0_Intro_The_gr_and_the_alg.tex`, Eq. (3.9),
line 114). -/
@[expose] noncomputable def cocycleC2 :
    twoCocycle ℝ DiffBorelLieAlg (TrivialLieModule ℝ DiffBorelLieAlg ℝ) :=
  mkRealTwoCocycle
    { toFun := fun u ↦
        { toFun := fun v ↦
            circleIntegral
              (SmoothCircleVect.mulVect
                  (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
                  (LoopBorelAlg.diag v.left.unop) -
                SmoothCircleVect.mulVect
                  (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right))
                  (LoopBorelAlg.diag u.left.unop))
          map_add' := fun v₁ v₂ ↦ by
            have h :
                SmoothCircleVect.mulVect
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
                    (LoopBorelAlg.diag v₁.left.unop + LoopBorelAlg.diag v₂.left.unop) -
                  SmoothCircleVect.mulVect
                    (SmoothCircleVect.derivVect
                      (SmoothCircleVect.derivVect (v₁.right + v₂.right)))
                    (LoopBorelAlg.diag u.left.unop) =
                (SmoothCircleVect.mulVect
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
                    (LoopBorelAlg.diag v₁.left.unop) -
                  SmoothCircleVect.mulVect
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v₁.right))
                    (LoopBorelAlg.diag u.left.unop)) +
                (SmoothCircleVect.mulVect
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
                    (LoopBorelAlg.diag v₂.left.unop) -
                  SmoothCircleVect.mulVect
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v₂.right))
                    (LoopBorelAlg.diag u.left.unop)) := by
              rw [derivVect_add, derivVect_add, mulVect_add, add_mulVect]
              ext θ; simp; ring
            change circleIntegral
                (SmoothCircleVect.mulVect
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
                    (LoopBorelAlg.diag v₁.left.unop + LoopBorelAlg.diag v₂.left.unop) -
                  SmoothCircleVect.mulVect
                    (SmoothCircleVect.derivVect
                      (SmoothCircleVect.derivVect (v₁.right + v₂.right)))
                    (LoopBorelAlg.diag u.left.unop)) = _
            rw [h, circleIntegral_add]
          map_smul' := fun r v ↦ by
            have h :
                SmoothCircleVect.mulVect
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
                    (r • LoopBorelAlg.diag v.left.unop) -
                  SmoothCircleVect.mulVect
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect (r • v.right)))
                    (LoopBorelAlg.diag u.left.unop) =
                r • (SmoothCircleVect.mulVect
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
                    (LoopBorelAlg.diag v.left.unop) -
                  SmoothCircleVect.mulVect
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right))
                    (LoopBorelAlg.diag u.left.unop)) := by
              rw [derivVect_smul, derivVect_smul, mulVect_smul, smul_mulVect]
              ext θ; simp; ring
            change circleIntegral
                (SmoothCircleVect.mulVect
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
                    (r • LoopBorelAlg.diag v.left.unop) -
                  SmoothCircleVect.mulVect
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect (r • v.right)))
                    (LoopBorelAlg.diag u.left.unop)) = _
            rw [h, circleIntegral_smul]
            rfl }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        have h :
            SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect
                  (SmoothCircleVect.derivVect (u₁.right + u₂.right)))
                (LoopBorelAlg.diag v.left.unop) -
              SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right))
                (LoopBorelAlg.diag u₁.left.unop + LoopBorelAlg.diag u₂.left.unop) =
            (SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u₁.right))
                (LoopBorelAlg.diag v.left.unop) -
              SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right))
                (LoopBorelAlg.diag u₁.left.unop)) +
            (SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u₂.right))
                (LoopBorelAlg.diag v.left.unop) -
              SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right))
                (LoopBorelAlg.diag u₂.left.unop)) := by
          rw [derivVect_add, derivVect_add, add_mulVect, mulVect_add]
          ext θ; simp; ring
        change circleIntegral
            (SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect
                  (SmoothCircleVect.derivVect (u₁.right + u₂.right)))
                (LoopBorelAlg.diag v.left.unop) -
              SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right))
                (LoopBorelAlg.diag u₁.left.unop + LoopBorelAlg.diag u₂.left.unop)) = _
        rw [h, circleIntegral_add]
        rfl
      map_smul' := fun r u ↦ by
        ext v
        have h :
            SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect (r • u.right)))
                (LoopBorelAlg.diag v.left.unop) -
              SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right))
                (r • LoopBorelAlg.diag u.left.unop) =
            r • (SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
                (LoopBorelAlg.diag v.left.unop) -
              SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right))
                (LoopBorelAlg.diag u.left.unop)) := by
          rw [derivVect_smul, derivVect_smul, smul_mulVect, mulVect_smul]
          ext θ; simp; ring
        change circleIntegral
            (SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect (r • u.right)))
                (LoopBorelAlg.diag v.left.unop) -
              SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right))
                (r • LoopBorelAlg.diag u.left.unop)) = _
        rw [h, circleIntegral_smul]
        rfl }
    (fun u ↦ by simp)
    (fun u v w ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, diffBorelLieAlg_bracket_right,
        diffBorelLieAlg_bracket_left_unop, LoopBorelAlg.diag_sub, LoopBorelAlg.diag_add,
        LoopBorelAlg.lie_diag, vectFieldDerivLoop_diag, zero_add, circleIntegral_sub]
      set f₁ := u.right
      set f₂ := v.right
      set f₃ := w.right
      set x₁ := LoopBorelAlg.diag u.left.unop
      set x₂ := LoopBorelAlg.diag v.left.unop
      set x₃ := LoopBorelAlg.diag w.left.unop
      have hibp (a b : SmoothCircleVect) :
          circleIntegral (SmoothCircleVect.mulVect
              (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect a)) b) =
            -circleIntegral (SmoothCircleVect.mulVect
              (SmoothCircleVect.derivVect a) (SmoothCircleVect.derivVect b)) := by
        rw [mulVect_comm (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect a)) b,
          circleIntegral_mulVect_derivVect b (SmoothCircleVect.derivVect a),
          mulVect_comm (SmoothCircleVect.derivVect b) (SmoothCircleVect.derivVect a)]
      rw [hibp ⁅f₂, f₃⁆ x₁, hibp ⁅f₁, f₂⁆ x₃, hibp ⁅f₁, f₃⁆ x₂]
      have hid :
          SmoothCircleVect.mulVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f₁))
              (SmoothCircleVect.mulVect f₂ (SmoothCircleVect.derivVect x₃) -
                SmoothCircleVect.mulVect f₃ (SmoothCircleVect.derivVect x₂)) -
            -SmoothCircleVect.mulVect (SmoothCircleVect.derivVect ⁅f₂, f₃⁆)
              (SmoothCircleVect.derivVect x₁) =
          (-SmoothCircleVect.mulVect (SmoothCircleVect.derivVect ⁅f₁, f₂⁆)
              (SmoothCircleVect.derivVect x₃) -
            SmoothCircleVect.mulVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f₃))
              (SmoothCircleVect.mulVect f₁ (SmoothCircleVect.derivVect x₂) -
                SmoothCircleVect.mulVect f₂ (SmoothCircleVect.derivVect x₁))) +
          (SmoothCircleVect.mulVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f₂))
              (SmoothCircleVect.mulVect f₁ (SmoothCircleVect.derivVect x₃) -
                SmoothCircleVect.mulVect f₃ (SmoothCircleVect.derivVect x₁)) -
            -SmoothCircleVect.mulVect (SmoothCircleVect.derivVect ⁅f₁, f₃⁆)
              (SmoothCircleVect.derivVect x₂)) := by
        apply SmoothCircleVect.ext
        funext θ
        simp only [SmoothCircleVect.sub_apply, SmoothCircleVect.mulVect_apply,
          SmoothCircleVect.neg_apply, SmoothCircleVect.add_apply, SmoothCircleVect.derivVect_apply,
          SmoothCircleVect.deriv_lie_apply, derivVect_toFun, iteratedDeriv_succ,
          iteratedDeriv_zero]
        ring
      have hcongr := congrArg circleIntegral hid
      simp only [circleIntegral_add, circleIntegral_sub, circleIntegral_neg] at hcongr
      linarith)

theorem realTwoCochainEval_cocycleC2 (u v : DiffBorelLieAlg) :
    realTwoCochainEval cocycleC2.1 u v =
      circleIntegral
        (SmoothCircleVect.mulVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
            (LoopBorelAlg.diag v.left.unop) -
          SmoothCircleVect.mulVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right))
            (LoopBorelAlg.diag u.left.unop)) :=
  realTwoCochainEval_mkRealTwoCocycle _ _ _ u v

/-- **The Gelfand–Fuchs 2-cocycle** `c_3((f_1\partial, b_1), (f_2\partial, b_2)) =
\int_{S^1} (f_1'' f_2' - f_1' f_2'')\,d\theta` (`3.0_Intro_The_gr_and_the_alg.tex`, Eq. (3.9),
line 115). -/
@[expose] noncomputable def gelfandFuchsCocycle :
    twoCocycle ℝ DiffBorelLieAlg (TrivialLieModule ℝ DiffBorelLieAlg ℝ) :=
  mkRealTwoCocycle
    { toFun := fun u ↦
        { toFun := fun v ↦
            circleIntegral
              (SmoothCircleVect.mulVect
                  (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
                  (SmoothCircleVect.derivVect v.right) -
                SmoothCircleVect.mulVect (SmoothCircleVect.derivVect u.right)
                  (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right)))
          map_add' := fun v₁ v₂ ↦ by
            have h :
                SmoothCircleVect.mulVect
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
                    (SmoothCircleVect.derivVect (v₁.right + v₂.right)) -
                  SmoothCircleVect.mulVect (SmoothCircleVect.derivVect u.right)
                    (SmoothCircleVect.derivVect
                      (SmoothCircleVect.derivVect (v₁.right + v₂.right))) =
                (SmoothCircleVect.mulVect
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
                    (SmoothCircleVect.derivVect v₁.right) -
                  SmoothCircleVect.mulVect (SmoothCircleVect.derivVect u.right)
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v₁.right))) +
                (SmoothCircleVect.mulVect
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
                    (SmoothCircleVect.derivVect v₂.right) -
                  SmoothCircleVect.mulVect (SmoothCircleVect.derivVect u.right)
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v₂.right))) := by
              rw [derivVect_add, derivVect_add, mulVect_add, mulVect_add]
              ext θ; simp; ring
            change circleIntegral
                (SmoothCircleVect.mulVect
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
                    (SmoothCircleVect.derivVect (v₁.right + v₂.right)) -
                  SmoothCircleVect.mulVect (SmoothCircleVect.derivVect u.right)
                    (SmoothCircleVect.derivVect
                      (SmoothCircleVect.derivVect (v₁.right + v₂.right)))) = _
            rw [h, circleIntegral_add]
          map_smul' := fun r v ↦ by
            have h :
                SmoothCircleVect.mulVect
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
                    (SmoothCircleVect.derivVect (r • v.right)) -
                  SmoothCircleVect.mulVect (SmoothCircleVect.derivVect u.right)
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect (r • v.right))) =
                r • (SmoothCircleVect.mulVect
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
                    (SmoothCircleVect.derivVect v.right) -
                  SmoothCircleVect.mulVect (SmoothCircleVect.derivVect u.right)
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right))) := by
              rw [derivVect_smul, derivVect_smul, mulVect_smul, mulVect_smul]
              ext θ; simp; ring
            change circleIntegral
                (SmoothCircleVect.mulVect
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
                    (SmoothCircleVect.derivVect (r • v.right)) -
                  SmoothCircleVect.mulVect (SmoothCircleVect.derivVect u.right)
                    (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect (r • v.right)))) = _
            rw [h, circleIntegral_smul]
            rfl }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        have h :
            SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect
                  (SmoothCircleVect.derivVect (u₁.right + u₂.right)))
                (SmoothCircleVect.derivVect v.right) -
              SmoothCircleVect.mulVect (SmoothCircleVect.derivVect (u₁.right + u₂.right))
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right)) =
            (SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u₁.right))
                (SmoothCircleVect.derivVect v.right) -
              SmoothCircleVect.mulVect (SmoothCircleVect.derivVect u₁.right)
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right))) +
            (SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u₂.right))
                (SmoothCircleVect.derivVect v.right) -
              SmoothCircleVect.mulVect (SmoothCircleVect.derivVect u₂.right)
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right))) := by
          rw [derivVect_add, derivVect_add, add_mulVect, add_mulVect]
          ext θ; simp; ring
        change circleIntegral
            (SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect
                  (SmoothCircleVect.derivVect (u₁.right + u₂.right)))
                (SmoothCircleVect.derivVect v.right) -
              SmoothCircleVect.mulVect (SmoothCircleVect.derivVect (u₁.right + u₂.right))
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right))) = _
        rw [h, circleIntegral_add]
        rfl
      map_smul' := fun r u ↦ by
        ext v
        have h :
            SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect (r • u.right)))
                (SmoothCircleVect.derivVect v.right) -
              SmoothCircleVect.mulVect (SmoothCircleVect.derivVect (r • u.right))
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right)) =
            r • (SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
                (SmoothCircleVect.derivVect v.right) -
              SmoothCircleVect.mulVect (SmoothCircleVect.derivVect u.right)
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right))) := by
          rw [derivVect_smul, derivVect_smul, smul_mulVect, smul_mulVect]
          ext θ; simp; ring
        change circleIntegral
            (SmoothCircleVect.mulVect
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect (r • u.right)))
                (SmoothCircleVect.derivVect v.right) -
              SmoothCircleVect.mulVect (SmoothCircleVect.derivVect (r • u.right))
                (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right))) = _
        rw [h, circleIntegral_smul]
        rfl }
    (fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk,
        mulVect_comm (SmoothCircleVect.derivVect u.right)
          (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right)), sub_self,
        circleIntegral_zero])
    (fun u v w ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, diffBorelLieAlg_bracket_right,
        circleIntegral_sub]
      set f₁ := u.right
      set f₂ := v.right
      set f₃ := w.right
      have hsingle (a b : SmoothCircleVect) :
          circleIntegral (SmoothCircleVect.mulVect
              (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect a))
              (SmoothCircleVect.derivVect b)) -
            circleIntegral (SmoothCircleVect.mulVect (SmoothCircleVect.derivVect a)
              (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect b))) =
          2 * circleIntegral (SmoothCircleVect.mulVect
            (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect a))
            (SmoothCircleVect.derivVect b)) := by
        rw [circleIntegral_mulVect_derivVect (SmoothCircleVect.derivVect a)
          (SmoothCircleVect.derivVect b)]
        ring
      rw [hsingle f₁ ⁅f₂, f₃⁆, hsingle ⁅f₁, f₂⁆ f₃, hsingle f₂ ⁅f₁, f₃⁆]
      have hibp :
          circleIntegral (SmoothCircleVect.mulVect
            (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect ⁅f₁, f₂⁆))
            (SmoothCircleVect.derivVect f₃)) =
          -circleIntegral (SmoothCircleVect.mulVect
            (SmoothCircleVect.derivVect ⁅f₁, f₂⁆)
            (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f₃))) := by
        rw [mulVect_comm (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect ⁅f₁, f₂⁆))
          (SmoothCircleVect.derivVect f₃),
          circleIntegral_mulVect_derivVect (SmoothCircleVect.derivVect f₃)
            (SmoothCircleVect.derivVect ⁅f₁, f₂⁆),
          mulVect_comm (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f₃))
            (SmoothCircleVect.derivVect ⁅f₁, f₂⁆)]
      rw [hibp]
      have hid :
          SmoothCircleVect.mulVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f₁))
              (SmoothCircleVect.derivVect ⁅f₂, f₃⁆) =
            -SmoothCircleVect.mulVect (SmoothCircleVect.derivVect ⁅f₁, f₂⁆)
              (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f₃)) +
            SmoothCircleVect.mulVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f₂))
              (SmoothCircleVect.derivVect ⁅f₁, f₃⁆) := by
        apply SmoothCircleVect.ext
        funext θ
        simp only [SmoothCircleVect.neg_apply, SmoothCircleVect.mulVect_apply,
          SmoothCircleVect.add_apply, SmoothCircleVect.derivVect_apply,
          SmoothCircleVect.deriv_lie_apply, derivVect_toFun, iteratedDeriv_succ,
          iteratedDeriv_zero]
        ring
      have hcongr := congrArg circleIntegral hid
      simp only [circleIntegral_add, circleIntegral_neg] at hcongr
      linarith)

theorem realTwoCochainEval_gelfandFuchsCocycle (u v : DiffBorelLieAlg) :
    realTwoCochainEval gelfandFuchsCocycle.1 u v =
      circleIntegral
        (SmoothCircleVect.mulVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
            (SmoothCircleVect.derivVect v.right) -
          SmoothCircleVect.mulVect (SmoothCircleVect.derivVect u.right)
            (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right))) :=
  realTwoCochainEval_mkRealTwoCocycle _ _ _ u v

/-- Equivalent single-derivative form of the Gelfand–Fuchs cocycle via integration by parts:
`c_3((f_1\partial, b_1), (f_2\partial, b_2)) = 2 \int_0^{2\pi} f_1''(\theta) f_2'(\theta)\,d\theta`.
-/
theorem gelfandFuchsCocycle_eq_two_mul (u v : DiffBorelLieAlg) :
    realTwoCochainEval gelfandFuchsCocycle.1 u v =
      2 * circleIntegral (SmoothCircleVect.mulVect
        (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
        (SmoothCircleVect.derivVect v.right)) := by
  rw [realTwoCochainEval_gelfandFuchsCocycle, circleIntegral_sub,
    circleIntegral_mulVect_derivVect (SmoothCircleVect.derivVect u.right)
      (SmoothCircleVect.derivVect v.right)]
  ring

/-- Bridge between the paper's Gelfand–Fuchs `2`-cocycle `c_3` and `PaperLib`'s canonical
`LieAlgebra.Virasoro.gelfandFuchsCocycle` on `SmoothCircleVect`. -/
theorem realTwoCochainEval_gelfandFuchsCocycle_eq_virasoro (u v : DiffBorelLieAlg) :
    realTwoCochainEval gelfandFuchsCocycle.1 u v =
      (4 * Real.pi) * LieAlgebra.Virasoro.gelfandFuchsCocycle u.right v.right := by
  have hibp := circleIntegral_mulVect_derivVect (SmoothCircleVect.derivVect u.right)
    (SmoothCircleVect.derivVect v.right)
  rw [gelfandFuchsCocycle_eq_two_mul,
    LieAlgebra.Virasoro.gelfandFuchsCocycle_eq_integral_deriv_mul_iteratedDeriv_two]
  have hint :
      circleIntegral (SmoothCircleVect.mulVect (SmoothCircleVect.derivVect u.right)
        (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv u.right θ * iteratedDeriv 2 v.right θ := by
    simp only [circleIntegral_def]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [SmoothCircleVect.mulVect_apply, SmoothCircleVect.derivVect_apply,
      derivVect_toFun, iteratedDeriv_succ, iteratedDeriv_zero]
  have hneg :
      circleIntegral (SmoothCircleVect.mulVect
        (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
        (SmoothCircleVect.derivVect v.right)) =
      -(∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv u.right θ * iteratedDeriv 2 v.right θ) := by
    linarith
  rw [hneg]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Linear combination `c = \lambda_1 c_1 + \lambda_2 c_2 + \lambda_3 c_3`
(`3.0_Intro_The_gr_and_the_alg.tex`, line 119). -/
@[expose] noncomputable def combinedCocycle (l₁ l₂ l₃ : ℝ) :
    twoCocycle ℝ DiffBorelLieAlg (TrivialLieModule ℝ DiffBorelLieAlg ℝ) :=
  l₁ • cocycleC1 + l₂ • cocycleC2 + l₃ • gelfandFuchsCocycle

theorem realTwoCochainEval_combinedCocycle (l₁ l₂ l₃ : ℝ) (u v : DiffBorelLieAlg) :
    realTwoCochainEval (combinedCocycle l₁ l₂ l₃).1 u v =
      l₁ * circleIntegral (SmoothCircleVect.mulVect (LoopBorelAlg.diag u.left.unop)
          (SmoothCircleVect.derivVect (LoopBorelAlg.diag v.left.unop))) +
      l₂ * circleIntegral
        (SmoothCircleVect.mulVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
            (LoopBorelAlg.diag v.left.unop) -
          SmoothCircleVect.mulVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right))
            (LoopBorelAlg.diag u.left.unop)) +
      l₃ * circleIntegral
        (SmoothCircleVect.mulVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect u.right))
            (SmoothCircleVect.derivVect v.right) -
          SmoothCircleVect.mulVect (SmoothCircleVect.derivVect u.right)
            (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right))) := by
  simp only [combinedCocycle, realTwoCochainEval_apply, Submodule.coe_add, Submodule.coe_smul,
    LieModule.Cohomology.add_apply_apply, LieModule.Cohomology.smul_apply_apply, map_add,
    map_smul, smul_eq_mul]
  rw [← realTwoCochainEval_apply, ← realTwoCochainEval_apply, ← realTwoCochainEval_apply,
    realTwoCochainEval_cocycleC1, realTwoCochainEval_cocycleC2,
    realTwoCochainEval_gelfandFuchsCocycle]

/-! ### 3. Cohomological Linear Independence of `[c_1], [c_2], [c_3]` -/

private noncomputable def cosVect : SmoothCircleVect where
  toFun := Real.cos
  contDiff := Real.contDiff_cos
  periodic := Real.cos_periodic

private noncomputable def sinVect : SmoothCircleVect where
  toFun := Real.sin
  contDiff := Real.contDiff_sin
  periodic := Real.sin_periodic

private noncomputable def cos2Vect : SmoothCircleVect where
  toFun θ := Real.cos (2 * θ)
  contDiff := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  periodic θ := by
    dsimp only
    have h : 2 * (θ + 2 * Real.pi) = 2 * θ + ((2 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [h]
    exact Real.cos_periodic.nat_mul 2 (2 * θ)

private noncomputable def sin2Vect : SmoothCircleVect where
  toFun θ := Real.sin (2 * θ)
  contDiff := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  periodic θ := by
    dsimp only
    have h : 2 * (θ + 2 * Real.pi) = 2 * θ + ((2 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast
      ring
    rw [h]
    exact Real.sin_periodic.nat_mul 2 (2 * θ)

private theorem derivVect_cosVect : SmoothCircleVect.derivVect cosVect = -sinVect := by
  ext θ
  simp only [SmoothCircleVect.derivVect_apply, SmoothCircleVect.neg_apply]
  have h : (⇑cosVect) = Real.cos := rfl
  rw [h]
  exact (Real.hasDerivAt_cos θ).deriv

private theorem derivVect_sinVect : SmoothCircleVect.derivVect sinVect = cosVect := by
  ext θ
  simp only [SmoothCircleVect.derivVect_apply]
  have h : (⇑sinVect) = Real.sin := rfl
  rw [h]
  exact (Real.hasDerivAt_sin θ).deriv

private theorem derivVect_cos2Vect :
    SmoothCircleVect.derivVect cos2Vect = (-2 : ℝ) • sin2Vect := by
  ext θ
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
  have hd : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * t)) (-Real.sin (2 * θ) * 2) θ :=
    h2.cos
  have hcoe : (⇑cos2Vect) = fun t ↦ Real.cos (2 * t) := rfl
  rw [SmoothCircleVect.derivVect_apply, hcoe, hd.deriv]
  simp [sin2Vect]
  ring

private theorem derivVect_sin2Vect :
    SmoothCircleVect.derivVect sin2Vect = (2 : ℝ) • cos2Vect := by
  ext θ
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t)) (Real.cos (2 * θ) * 2) θ :=
    h2.sin
  have hcoe : (⇑sin2Vect) = fun t ↦ Real.sin (2 * t) := rfl
  rw [SmoothCircleVect.derivVect_apply, hcoe, hd.deriv]
  simp [cos2Vect]
  ring

private theorem circleIntegral_cosVect_sq :
    circleIntegral (SmoothCircleVect.mulVect cosVect cosVect) = Real.pi := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ t / 2 + Real.sin (2 * t) / 4)
        (SmoothCircleVect.mulVect cosVect cosVect θ) θ := by
    intro θ _
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 : ℝ)
    have htot : HasDerivAt (fun t ↦ t / 2 + Real.sin (2 * t) / 4)
        (1 / 2 + Real.cos (2 * θ) * 2 / 4) θ :=
      ((hasDerivAt_id θ).div_const 2).add (h2.sin.div_const 4)
    refine htot.congr_deriv ?_
    simp only [SmoothCircleVect.mulVect_apply, cosVect, Real.cos_two_mul]
    ring
  rw [circleIntegral_def,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((SmoothCircleVect.mulVect cosVect cosVect).continuous.intervalIntegrable _ _)]
  have hsin4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    have hper := Real.sin_periodic.nat_mul 2 0
    norm_num at hper
    exact hper
  simp [hsin4]

private theorem circleIntegral_sinVect_sq :
    circleIntegral (SmoothCircleVect.mulVect sinVect sinVect) = Real.pi := by
  have hsum : SmoothCircleVect.mulVect cosVect cosVect + SmoothCircleVect.mulVect sinVect sinVect =
      constCircleVect 1 := by
    ext θ
    simp only [SmoothCircleVect.add_apply, SmoothCircleVect.mulVect_apply, cosVect, sinVect,
      constCircleVect_apply]
    have h := Real.cos_sq_add_sin_sq θ
    rw [sq, sq] at h
    exact h
  have h1 : circleIntegral (constCircleVect 1) = 2 * Real.pi := by
    simp [circleIntegral_def, constCircleVect_apply]
  have hc := congrArg circleIntegral hsum
  rw [circleIntegral_add, circleIntegral_cosVect_sq, h1] at hc
  linarith

private theorem circleIntegral_cos2Vect_sq :
    circleIntegral (SmoothCircleVect.mulVect cos2Vect cos2Vect) = Real.pi := by
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ t / 2 + Real.sin (4 * t) / 8)
        (SmoothCircleVect.mulVect cos2Vect cos2Vect θ) θ := by
    intro θ _
    have h4 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 θ := by
      simpa using (hasDerivAt_id θ).const_mul (4 : ℝ)
    have htot : HasDerivAt (fun t ↦ t / 2 + Real.sin (4 * t) / 8)
        (1 / 2 + Real.cos (4 * θ) * 4 / 8) θ :=
      ((hasDerivAt_id θ).div_const 2).add (h4.sin.div_const 8)
    refine htot.congr_deriv ?_
    have h4eq : 4 * θ = 2 * (2 * θ) := by ring
    simp only [SmoothCircleVect.mulVect_apply, cos2Vect, h4eq, Real.cos_two_mul]
    ring
  rw [circleIntegral_def,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((SmoothCircleVect.mulVect cos2Vect cos2Vect).continuous.intervalIntegrable _ _)]
  have hsin8 : Real.sin (4 * (2 * Real.pi)) = 0 := by
    have hper := Real.sin_periodic.nat_mul 4 0
    norm_num at hper
    exact hper
  simp [hsin8]

private theorem circleIntegral_sin2Vect_sq :
    circleIntegral (SmoothCircleVect.mulVect sin2Vect sin2Vect) = Real.pi := by
  have hsum :
      SmoothCircleVect.mulVect cos2Vect cos2Vect + SmoothCircleVect.mulVect sin2Vect sin2Vect =
        constCircleVect 1 := by
    ext θ
    simp only [SmoothCircleVect.add_apply, SmoothCircleVect.mulVect_apply, cos2Vect, sin2Vect,
      constCircleVect_apply]
    have h := Real.cos_sq_add_sin_sq (2 * θ)
    rw [sq, sq] at h
    exact h
  have h1 : circleIntegral (constCircleVect 1) = 2 * Real.pi := by
    simp [circleIntegral_def, constCircleVect_apply]
  have hc := congrArg circleIntegral hsum
  rw [circleIntegral_add, circleIntegral_cos2Vect_sq, h1] at hc
  linarith

private theorem bracket_cosVect_sinVect :
    ⁅cosVect, sinVect⁆ = constCircleVect 1 := by
  ext θ
  simp only [SmoothCircleVect.lie_apply]
  rw [← SmoothCircleVect.derivVect_apply, ← SmoothCircleVect.derivVect_apply,
    derivVect_cosVect, derivVect_sinVect]
  simp only [SmoothCircleVect.neg_apply, cosVect, sinVect, constCircleVect_apply]
  have h := Real.cos_sq_add_sin_sq θ
  rw [sq, sq] at h
  linarith

private theorem bracket_cos2Vect_sin2Vect :
    ⁅cos2Vect, sin2Vect⁆ = (2 : ℝ) • constCircleVect 1 := by
  ext θ
  simp only [SmoothCircleVect.lie_apply]
  rw [← SmoothCircleVect.derivVect_apply, ← SmoothCircleVect.derivVect_apply,
    derivVect_cos2Vect, derivVect_sin2Vect]
  simp only [SmoothCircleVect.smul_apply, cos2Vect, sin2Vect, constCircleVect_apply]
  have h := Real.cos_sq_add_sin_sq (2 * θ)
  rw [sq, sq] at h
  linarith

/-- **Section 3.0 (`3.0_Intro_The_gr_and_the_alg.tex`, line 109)**: the cohomology classes
`[c_1], [c_2], [c_3]` are linearly independent in `H^2(\mathfrak{X}(S^1) \ltimes Lb, \mathbb{R})`:
`c = \lambda_1 c_1 + \lambda_2 c_2 + \lambda_3 c_3` is a coboundary if and only if
`\lambda_1 = \lambda_2 = \lambda_3 = 0`. -/
theorem combinedCocycle_coboundary_iff_zero (l₁ l₂ l₃ : ℝ) :
    (∃ β : Dual ℝ DiffBorelLieAlg, ∀ u v : DiffBorelLieAlg,
      realTwoCochainEval (combinedCocycle l₁ l₂ l₃).1 u v = β ⁅u, v⁆) ↔
      l₁ = 0 ∧ l₂ = 0 ∧ l₃ = 0 := by
  constructor
  · rintro ⟨β, hβ⟩
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hl₁ : l₁ = 0 := by
      let u₁ : DiffBorelLieAlg :=
        LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨LoopBorelAlg.mkBorel cosVect 0⟩
      let v₁ : DiffBorelLieAlg :=
        LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨LoopBorelAlg.mkBorel sinVect 0⟩
      have hbr : ⁅u₁, v₁⁆ = 0 := by
        ext : 1
        · ext : 1
          apply LoopBorelAlg.ext_entries <;> simp [u₁, v₁]
        · simp [u₁, v₁]
      have hev : l₁ * Real.pi = β ⁅u₁, v₁⁆ := by
        have h := hβ u₁ v₁
        rw [realTwoCochainEval_combinedCocycle] at h
        simpa [u₁, v₁, derivVect_sinVect, circleIntegral_cosVect_sq] using h
      rw [hbr, map_zero] at hev
      exact (mul_eq_zero.mp hev).resolve_right hpi
    have hl₂ : l₂ = 0 := by
      let u₂ : DiffBorelLieAlg := LieAlgebra.SemiDirectSum.inr vectFieldDerivation cosVect
      let w₂ : DiffBorelLieAlg :=
        LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨LoopBorelAlg.mkBorel cosVect 0⟩
      let u₂' : DiffBorelLieAlg := LieAlgebra.SemiDirectSum.inr vectFieldDerivation sinVect
      let w₂' : DiffBorelLieAlg :=
        LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨LoopBorelAlg.mkBorel sinVect 0⟩
      have hbr : ⁅u₂, w₂⁆ + ⁅u₂', w₂'⁆ = 0 := by
        ext : 1
        · ext : 1
          apply LoopBorelAlg.ext_entries
          · ext θ
            simp [u₂, w₂, u₂', w₂', cosVect, sinVect]
            ring
          · simp [u₂, w₂, u₂', w₂']
        · simp [u₂, w₂, u₂', w₂']
      have hev1 : l₂ * (-Real.pi) = β ⁅u₂, w₂⁆ := by
        have h := hβ u₂ w₂
        rw [realTwoCochainEval_combinedCocycle] at h
        simpa [u₂, w₂, derivVect_cosVect, derivVect_neg, derivVect_sinVect,
          circleIntegral_cosVect_sq] using h
      have hev2 : l₂ * (-Real.pi) = β ⁅u₂', w₂'⁆ := by
        have h := hβ u₂' w₂'
        rw [realTwoCochainEval_combinedCocycle] at h
        simpa [u₂', w₂', derivVect_sinVect, derivVect_cosVect,
          circleIntegral_sinVect_sq] using h
      have hsum : β ⁅u₂, w₂⁆ + β ⁅u₂', w₂'⁆ = 0 := by
        rw [← map_add, hbr, map_zero]
      have hlin : (-2 * Real.pi) * l₂ = 0 := by linarith
      rcases mul_eq_zero.mp hlin with h2pi | h0
      · exfalso; exact hpi (by linarith)
      · exact h0
    have hl₃ : l₃ = 0 := by
      let u₃ : DiffBorelLieAlg := LieAlgebra.SemiDirectSum.inr vectFieldDerivation cosVect
      let v₃ : DiffBorelLieAlg := LieAlgebra.SemiDirectSum.inr vectFieldDerivation sinVect
      let u₃' : DiffBorelLieAlg := LieAlgebra.SemiDirectSum.inr vectFieldDerivation cos2Vect
      let v₃' : DiffBorelLieAlg := LieAlgebra.SemiDirectSum.inr vectFieldDerivation sin2Vect
      have hbr_rel : ⁅u₃', v₃'⁆ = (2 : ℝ) • ⁅u₃, v₃⁆ := by
        ext : 1
        · ext : 1
          apply LoopBorelAlg.ext_entries <;> simp [u₃, v₃, u₃', v₃']
        · simp [u₃, v₃, u₃', v₃', bracket_cosVect_sinVect, bracket_cos2Vect_sin2Vect]
      have hev1 : l₃ * (-2 * Real.pi) = β ⁅u₃, v₃⁆ := by
        have h := hβ u₃ v₃
        rw [realTwoCochainEval_combinedCocycle] at h
        have h' : l₃ * (-Real.pi - Real.pi) = β ⁅u₃, v₃⁆ := by
          simpa [u₃, v₃, derivVect_cosVect, derivVect_sinVect, derivVect_neg,
            circleIntegral_cosVect_sq, circleIntegral_sinVect_sq] using h
        linarith
      have hev2 : l₃ * (-16 * Real.pi) = β ⁅u₃', v₃'⁆ := by
        have h := hβ u₃' v₃'
        rw [realTwoCochainEval_combinedCocycle] at h
        have h' : l₃ * (-(2 * (2 * (2 * Real.pi))) - 2 * (2 * (2 * Real.pi))) = β ⁅u₃', v₃'⁆ := by
          simpa [u₃', v₃', derivVect_cos2Vect, derivVect_sin2Vect,
            circleIntegral_cos2Vect_sq, circleIntegral_sin2Vect_sq] using h
        linarith
      have hβ2 : β ⁅u₃', v₃'⁆ = 2 * β ⁅u₃, v₃⁆ := by
        rw [hbr_rel, map_smul, smul_eq_mul]
      have hlin : (12 * Real.pi) * l₃ = 0 := by linarith
      rcases mul_eq_zero.mp hlin with h12pi | h0
      · exfalso; exact hpi (by linarith)
      · exact h0
    exact ⟨hl₁, hl₂, hl₃⟩
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨0, fun u v ↦ ?_⟩
    rw [realTwoCochainEval_combinedCocycle]
    simp

/-! ### 4. The Functional `(\eta, a)` and Explicit Stabilizer `\mathfrak{g}_{(\eta, a)}` -/

/-- The functional `\eta \in \mathfrak{g}^*` defined by
`\langle \eta, (g\partial_\theta, \begin{pmatrix} x & y \\ 0 & -x \end{pmatrix}) \rangle =
\int_{S^1} y(\theta)\,d\theta` (`3.0_Intro_The_gr_and_the_alg.tex`, Eq. (3.8)). -/
@[expose] noncomputable def borelEta : Dual ℝ DiffBorelLieAlg where
  toFun u := circleIntegral (LoopBorelAlg.upper u.left.unop)
  map_add' u v := by simp
  map_smul' r u := by simp

@[simp]
theorem borelEta_apply (u : DiffBorelLieAlg) :
    borelEta u = circleIntegral (LoopBorelAlg.upper u.left.unop) :=
  rfl

/-- Parameter consistency relation `\frac{\lambda_1}{4} + \lambda_2 - 2\lambda_3 = 0`
(`3.0_Intro_The_gr_and_the_alg.tex`, Eq. (3.12), line 153). -/
@[expose] def LambdaConsistency (l₁ l₂ l₃ : ℝ) : Prop :=
  l₁ / 4 + l₂ - 2 * l₃ = 0

/-- Non-vacuity witness for `LambdaConsistency`: `(\lambda_1, \lambda_2, \lambda_3) = (4, 1, 1)`
satisfies `\lambda_1/4 + \lambda_2 - 2\lambda_3 = 0`. -/
theorem lambdaConsistency_witness : LambdaConsistency 4 1 1 := by
  unfold LambdaConsistency
  norm_num

/-- The lift `N_f \in Lb` associated to `f\partial_\theta \in \mathfrak{X}(S^1)`, given by
`N_f(\theta) = \frac{1}{2}\begin{pmatrix} -f'(\theta) & -a(\lambda_1/2 + \lambda_2) f''(\theta) \\
0 & f'(\theta) \end{pmatrix}` (`3.0_Intro_The_gr_and_the_alg.tex`, Eq. (3.13), line 159). -/
@[expose] noncomputable def stabilizerLoopLift (l₁ l₂ a : ℝ) (f : SmoothCircleVect) :
    LoopBorelAlg :=
  LoopBorelAlg.mkBorel
    (-(1 / 2 : ℝ) • SmoothCircleVect.derivVect f)
    (-((1 / 2 : ℝ) * a * (l₁ / 2 + l₂)) •
      SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f))

@[simp]
theorem stabilizerLoopLift_diag (l₁ l₂ a : ℝ) (f : SmoothCircleVect) :
    LoopBorelAlg.diag (stabilizerLoopLift l₁ l₂ a f) =
      -(1 / 2 : ℝ) • SmoothCircleVect.derivVect f :=
  LoopBorelAlg.mkBorel_diag _ _

@[simp]
theorem stabilizerLoopLift_upper (l₁ l₂ a : ℝ) (f : SmoothCircleVect) :
    LoopBorelAlg.upper (stabilizerLoopLift l₁ l₂ a f) =
      -((1 / 2 : ℝ) * a * (l₁ / 2 + l₂)) •
        SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f) :=
  LoopBorelAlg.mkBorel_upper _ _

/-- The element `(f\partial_\theta, N_f) \in \mathfrak{g}` (Eq. (3.13)). -/
@[expose] noncomputable def stabilizerElement (l₁ l₂ a : ℝ) (f : SmoothCircleVect) :
    DiffBorelLieAlg :=
  LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨stabilizerLoopLift l₁ l₂ a f⟩ +
    LieAlgebra.SemiDirectSum.inr vectFieldDerivation f

@[simp]
theorem stabilizerElement_left_unop (l₁ l₂ a : ℝ) (f : SmoothCircleVect) :
    (stabilizerElement l₁ l₂ a f).left.unop = stabilizerLoopLift l₁ l₂ a f := by
  simp [stabilizerElement]

@[simp]
theorem stabilizerElement_right (l₁ l₂ a : ℝ) (f : SmoothCircleVect) :
    (stabilizerElement l₁ l₂ a f).right = f := by
  simp [stabilizerElement]

/-- **Section 3.0 (`Eqs. (3.10)–(3.12)`)**: under `LambdaConsistency l₁ l₂ l₃`, every element
`(f\partial_\theta, N_f)` belongs to the affine coadjoint stabilizer `\mathfrak{g}_{(\eta, a)}`.
-/
theorem stabilizerElement_mem_stabilizer {l₁ l₂ l₃ a : ℝ}
    (hlam : LambdaConsistency l₁ l₂ l₃) (f : SmoothCircleVect) :
    stabilizerElement l₁ l₂ a f ∈
      affineCoadjointStabilizer (combinedCocycle l₁ l₂ l₃) borelEta a := by
  rw [mem_affineCoadjointStabilizer_iff]
  intro w
  simp only [borelEta_apply, diffBorelLieAlg_bracket_left_unop, stabilizerElement_left_unop,
    stabilizerElement_right, stabilizerLoopLift_diag, realTwoCochainEval_combinedCocycle]
  set x := LoopBorelAlg.diag w.left.unop
  set y := LoopBorelAlg.upper w.left.unop
  set g := w.right
  set α := -((1 / 2 : ℝ) * a * (l₁ / 2 + l₂))
  have hy_ibp :
      circleIntegral (SmoothCircleVect.mulVect f (SmoothCircleVect.derivVect y)) =
        -circleIntegral (SmoothCircleVect.mulVect (SmoothCircleVect.derivVect f) y) :=
    circleIntegral_mulVect_derivVect f y
  have hf_ibp :
      circleIntegral (SmoothCircleVect.mulVect
          (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f))
          (SmoothCircleVect.derivVect g)) =
        -circleIntegral (SmoothCircleVect.mulVect
          (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f)))
          g) :=
    circleIntegral_mulVect_derivVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f)) g
  have hgx_ibp :
      circleIntegral (SmoothCircleVect.mulVect
          (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect g))
          (SmoothCircleVect.derivVect f)) =
        circleIntegral (SmoothCircleVect.mulVect
          (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f)))
          g) := by
    have h1 := circleIntegral_mulVect_derivVect (SmoothCircleVect.derivVect g)
      (SmoothCircleVect.derivVect f)
    rw [mulVect_comm (SmoothCircleVect.derivVect g)
      (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f)), hf_ibp] at h1
    linarith
  have h1 :
      circleIntegral (SmoothCircleVect.mulVect (-(1 / 2 : ℝ) • SmoothCircleVect.derivVect f) y -
        SmoothCircleVect.mulVect x (α • SmoothCircleVect.derivVect
          (SmoothCircleVect.derivVect f))) =
      -(1 / 2 : ℝ) * circleIntegral (SmoothCircleVect.mulVect (SmoothCircleVect.derivVect f) y) -
        α * circleIntegral (SmoothCircleVect.mulVect x
          (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f))) := by
    rw [smul_mulVect, mulVect_smul, circleIntegral_sub, circleIntegral_smul, circleIntegral_smul]
  have h2 :
      circleIntegral (SmoothCircleVect.mulVect g
        (SmoothCircleVect.derivVect (α • SmoothCircleVect.derivVect
          (SmoothCircleVect.derivVect f)))) =
      α * circleIntegral (SmoothCircleVect.mulVect
        (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f)))
        g) := by
    rw [derivVect_smul, mulVect_smul, circleIntegral_smul,
      mulVect_comm g
        (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f)))]
  have hc1 :
      circleIntegral (SmoothCircleVect.mulVect x
        (SmoothCircleVect.derivVect (-(1 / 2 : ℝ) • SmoothCircleVect.derivVect f))) =
      -(1 / 2 : ℝ) * circleIntegral (SmoothCircleVect.mulVect x
        (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f))) := by
    rw [derivVect_smul, mulVect_smul, circleIntegral_smul]
  have hc2 :
      circleIntegral
        (SmoothCircleVect.mulVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect g))
            (-(1 / 2 : ℝ) • SmoothCircleVect.derivVect f) -
          SmoothCircleVect.mulVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f))
            x) =
      -(1 / 2 : ℝ) * circleIntegral (SmoothCircleVect.mulVect
          (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect g))
          (SmoothCircleVect.derivVect f)) -
        circleIntegral (SmoothCircleVect.mulVect x
          (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f))) := by
    rw [mulVect_smul, mulVect_comm
      (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f)) x, circleIntegral_sub,
      circleIntegral_smul]
  have hc3 :
      circleIntegral
        (SmoothCircleVect.mulVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect g))
            (SmoothCircleVect.derivVect f) -
          SmoothCircleVect.mulVect (SmoothCircleVect.derivVect g)
            (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f))) =
      2 * circleIntegral (SmoothCircleVect.mulVect
        (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f)))
        g) := by
    rw [circleIntegral_sub, mulVect_comm (SmoothCircleVect.derivVect g)
      (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f)), hf_ibp, hgx_ibp]
    ring
  simp only [LoopBorelAlg.upper_sub, LoopBorelAlg.upper_add, LoopBorelAlg.lie_upper,
    vectFieldDerivLoop_upper, stabilizerLoopLift_diag, stabilizerLoopLift_upper]
  rw [circleIntegral_sub, circleIntegral_add, circleIntegral_smul]
  have hα : -((1 / 2 : ℝ) * a * (l₁ / 2 + l₂)) = α := rfl
  change 2 * circleIntegral (SmoothCircleVect.mulVect (-(1 / 2 : ℝ) • SmoothCircleVect.derivVect f)
      y - SmoothCircleVect.mulVect x (-((1 / 2 : ℝ) * a * (l₁ / 2 + l₂)) •
        SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f))) +
    circleIntegral (SmoothCircleVect.mulVect g (SmoothCircleVect.derivVect
      (-((1 / 2 : ℝ) * a * (l₁ / 2 + l₂)) •
        SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f)))) -
    circleIntegral (SmoothCircleVect.mulVect f (SmoothCircleVect.derivVect y)) +
    a * (l₁ * circleIntegral (SmoothCircleVect.mulVect x
        (SmoothCircleVect.derivVect (-(1 / 2 : ℝ) • SmoothCircleVect.derivVect f))) +
      l₂ * circleIntegral (SmoothCircleVect.mulVect
          (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect g))
          (-(1 / 2 : ℝ) • SmoothCircleVect.derivVect f) -
        SmoothCircleVect.mulVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f)) x) +
      l₃ * circleIntegral (SmoothCircleVect.mulVect
          (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect g))
          (SmoothCircleVect.derivVect f) -
        SmoothCircleVect.mulVect (SmoothCircleVect.derivVect g)
          (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f)))) = 0
  rw [hα, h1, h2, hc1, hc2, hc3, hy_ibp, hgx_ibp]
  unfold LambdaConsistency at hlam
  dsimp [α]
  linear_combination
    -a * circleIntegral (SmoothCircleVect.mulVect
      (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f)))
      g) * hlam

/-- **Section 3.0 (`3.0_Intro_The_gr_and_the_alg.tex`, Eq. (3.13), lines 158–165)**:
under `LambdaConsistency l₁ l₂ l₃`, an element `v \in \mathfrak{g}` lies in the affine coadjoint
stabilizer `\mathfrak{g}_{(\eta, a)}` if and only if `v = (v_{\mathfrak{X}}, N_{v_{\mathfrak{X}}})`.
-/
theorem mem_stabilizer_iff_eq_stabilizerElement {l₁ l₂ l₃ a : ℝ}
    (hlam : LambdaConsistency l₁ l₂ l₃) (v : DiffBorelLieAlg) :
    v ∈ affineCoadjointStabilizer (combinedCocycle l₁ l₂ l₃) borelEta a ↔
      v = stabilizerElement l₁ l₂ a v.right := by
  constructor
  · intro hv
    have h0 := (mem_affineCoadjointStabilizer_iff _ _ _ v).1 hv
    have hdiag : LoopBorelAlg.diag v.left.unop =
        -(1 / 2 : ℝ) • SmoothCircleVect.derivVect v.right := by
      set r := LoopBorelAlg.diag v.left.unop - -(1 / 2 : ℝ) • SmoothCircleVect.derivVect v.right
      have hr0 : circleIntegral (SmoothCircleVect.mulVect r r) = 0 := by
        have hw := h0
          (LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨LoopBorelAlg.mkBorel 0 r⟩)
        change borelEta ⁅({ left := ⟨LoopBorelAlg.mkBorel 0 r⟩, right := 0 } : DiffBorelLieAlg),
            v⁆ +
          a * realTwoCochainEval (combinedCocycle l₁ l₂ l₃).1
            ({ left := ⟨LoopBorelAlg.mkBorel 0 r⟩, right := 0 } : DiffBorelLieAlg) v = 0 at hw
        simp only [borelEta_apply, diffBorelLieAlg_bracket_left_unop,
          LoopBorelAlg.mkBorel_diag, LoopBorelAlg.mkBorel_upper, LoopBorelAlg.upper_sub,
          LoopBorelAlg.upper_add, LoopBorelAlg.lie_upper, vectFieldDerivLoop_upper,
          realTwoCochainEval_combinedCocycle, zero_mulVect, sub_zero,
          derivVect_zero, mulVect_zero, circleIntegral_sub, circleIntegral_smul,
          circleIntegral_zero, mul_zero, add_zero] at hw
        have hy_ibp := circleIntegral_mulVect_derivVect v.right r
        rw [hy_ibp] at hw
        have hsq : SmoothCircleVect.mulVect r r =
            SmoothCircleVect.mulVect (LoopBorelAlg.diag v.left.unop) r +
              (1 / 2 : ℝ) • SmoothCircleVect.mulVect (SmoothCircleVect.derivVect v.right) r := by
          ext θ
          simp only [SmoothCircleVect.mulVect_apply, SmoothCircleVect.add_apply,
            SmoothCircleVect.smul_apply, r, SmoothCircleVect.sub_apply]
          ring
        rw [hsq, circleIntegral_add, circleIntegral_smul]
        linarith
      exact sub_eq_zero.1 (eq_zero_of_circleIntegral_mulVect_self_eq_zero hr0)
    have hupper : LoopBorelAlg.upper v.left.unop =
        -((1 / 2 : ℝ) * a * (l₁ / 2 + l₂)) •
          SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right) := by
      set r := LoopBorelAlg.upper v.left.unop -
        -((1 / 2 : ℝ) * a * (l₁ / 2 + l₂)) •
          SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right)
      have hr0 : circleIntegral (SmoothCircleVect.mulVect r r) = 0 := by
        have hw := h0
          (LieAlgebra.SemiDirectSum.inl vectFieldDerivation ⟨LoopBorelAlg.mkBorel r 0⟩)
        change borelEta ⁅({ left := ⟨LoopBorelAlg.mkBorel r 0⟩, right := 0 } : DiffBorelLieAlg),
            v⁆ +
          a * realTwoCochainEval (combinedCocycle l₁ l₂ l₃).1
            ({ left := ⟨LoopBorelAlg.mkBorel r 0⟩, right := 0 } : DiffBorelLieAlg) v = 0 at hw
        simp only [borelEta_apply, diffBorelLieAlg_bracket_left_unop,
          LoopBorelAlg.mkBorel_diag, LoopBorelAlg.mkBorel_upper, LoopBorelAlg.upper_sub,
          LoopBorelAlg.upper_add, LoopBorelAlg.lie_upper, vectFieldDerivLoop_upper,
          realTwoCochainEval_combinedCocycle, mulVect_zero, sub_zero, zero_sub,
          derivVect_zero, zero_mulVect, circleIntegral_smul,
          circleIntegral_neg, circleIntegral_zero, mul_zero, add_zero] at hw
        rw [hdiag, derivVect_smul, mulVect_smul,
          mulVect_comm (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right)) r,
          circleIntegral_smul] at hw
        have hsq : SmoothCircleVect.mulVect r r =
            SmoothCircleVect.mulVect r (LoopBorelAlg.upper v.left.unop) +
              ((1 / 2 : ℝ) * a * (l₁ / 2 + l₂)) •
                SmoothCircleVect.mulVect r
                  (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect v.right)) := by
          ext θ
          simp only [SmoothCircleVect.mulVect_apply, SmoothCircleVect.add_apply,
            SmoothCircleVect.smul_apply, r, SmoothCircleVect.sub_apply]
          ring
        rw [hsq, circleIntegral_add, circleIntegral_smul]
        ring_nf at hw ⊢
        linarith
      exact sub_eq_zero.1 (eq_zero_of_circleIntegral_mulVect_self_eq_zero hr0)
    ext : 1
    · ext : 1
      apply LoopBorelAlg.ext_entries <;> simp [stabilizerElement, stabilizerLoopLift, hdiag, hupper]
    · simp [stabilizerElement]
  · intro hv
    rw [hv]
    exact stabilizerElement_mem_stabilizer hlam v.right

/-- **Section 3.0, Proposition (`3.0_Intro_The_gr_and_the_alg.tex`, line 167)**: under
`LambdaConsistency l₁ l₂ l₃`, the stabilizer `\mathfrak{g}_{(\eta, a)}` and the ideal `Lb`
satisfy `\mathfrak{g}_{(\eta, a)} \oplus Lb = \mathfrak{g}` (`IsCompl`). -/
theorem stabilizerSubalgebra_isCompl_loopBorelIdeal {l₁ l₂ l₃ a : ℝ}
    (hlam : LambdaConsistency l₁ l₂ l₃) :
    IsCompl (affineCoadjointStabilizer (combinedCocycle l₁ l₂ l₃) borelEta a).toSubmodule
      loopBorelIdeal.toSubmodule := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro v hv
    obtain ⟨hv_stab, hv_ideal⟩ := Submodule.mem_inf.1 hv
    rw [LieSubalgebra.mem_toSubmodule, mem_stabilizer_iff_eq_stabilizerElement hlam] at hv_stab
    change v ∈ loopBorelIdeal at hv_ideal
    rw [mem_loopBorelIdeal_iff] at hv_ideal
    rw [hv_stab, hv_ideal]
    ext : 1
    · ext : 1
      apply LoopBorelAlg.ext_entries <;> simp [stabilizerElement, stabilizerLoopLift,
        derivVect_zero]
    · simp [stabilizerElement]
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have hdecomp : v = stabilizerElement l₁ l₂ a v.right +
        (v - stabilizerElement l₁ l₂ a v.right) := by
      abel
    rw [hdecomp]
    refine Submodule.add_mem_sup (stabilizerElement_mem_stabilizer hlam v.right) ?_
    change v - stabilizerElement l₁ l₂ a v.right ∈ loopBorelIdeal
    rw [mem_loopBorelIdeal_iff]
    simp

/-- **Section 3.0 (`3.0_Intro_The_gr_and_the_alg.tex`, line 176)**: under
`LambdaConsistency l₁ l₂ l₃`, the `2`-cocycle `c = \lambda_1 c_1 + \lambda_2 c_2 + \lambda_3 c_3`
vanishes identically on `\mathfrak{g}_{(\eta, a)} \times \mathfrak{g}_{(\eta, a)}`. -/
theorem combinedCocycle_eq_zero_on_stabilizer {l₁ l₂ l₃ a : ℝ}
    (hlam : LambdaConsistency l₁ l₂ l₃) (f g : SmoothCircleVect) :
    realTwoCochainEval (combinedCocycle l₁ l₂ l₃).1
      (stabilizerElement l₁ l₂ a f) (stabilizerElement l₁ l₂ a g) = 0 := by
  simp only [realTwoCochainEval_combinedCocycle, stabilizerElement_left_unop,
    stabilizerElement_right, stabilizerLoopLift_diag]
  have hc1 :
      circleIntegral (SmoothCircleVect.mulVect (-(1 / 2 : ℝ) • SmoothCircleVect.derivVect f)
        (SmoothCircleVect.derivVect (-(1 / 2 : ℝ) • SmoothCircleVect.derivVect g))) =
      -(1 / 4 : ℝ) * circleIntegral (SmoothCircleVect.mulVect
        (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f))
        (SmoothCircleVect.derivVect g)) := by
    rw [derivVect_smul, mulVect_smul, smul_mulVect, smul_smul, circleIntegral_smul,
      circleIntegral_mulVect_derivVect (SmoothCircleVect.derivVect f)
        (SmoothCircleVect.derivVect g)]
    ring
  have hc2 :
      circleIntegral
        (SmoothCircleVect.mulVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f))
            (-(1 / 2 : ℝ) • SmoothCircleVect.derivVect g) -
          SmoothCircleVect.mulVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect g))
            (-(1 / 2 : ℝ) • SmoothCircleVect.derivVect f)) =
      -circleIntegral (SmoothCircleVect.mulVect
        (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f))
        (SmoothCircleVect.derivVect g)) := by
    rw [mulVect_smul, mulVect_smul, circleIntegral_sub, circleIntegral_smul, circleIntegral_smul,
      mulVect_comm (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect g))
        (SmoothCircleVect.derivVect f),
      circleIntegral_mulVect_derivVect (SmoothCircleVect.derivVect f)
        (SmoothCircleVect.derivVect g)]
    ring
  have hc3 :
      circleIntegral
        (SmoothCircleVect.mulVect (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f))
            (SmoothCircleVect.derivVect g) -
          SmoothCircleVect.mulVect (SmoothCircleVect.derivVect f)
            (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect g))) =
      2 * circleIntegral (SmoothCircleVect.mulVect
        (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f))
        (SmoothCircleVect.derivVect g)) := by
    rw [circleIntegral_sub,
      circleIntegral_mulVect_derivVect (SmoothCircleVect.derivVect f)
        (SmoothCircleVect.derivVect g)]
    ring
  rw [hc1, hc2, hc3]
  unfold LambdaConsistency at hlam
  linear_combination
    -circleIntegral (SmoothCircleVect.mulVect
      (SmoothCircleVect.derivVect (SmoothCircleVect.derivVect f))
      (SmoothCircleVect.derivVect g)) * hlam

/-- **Section 3.0 (`3.0_Intro_The_gr_and_the_alg.tex`, Eq. (3.7), line 91)**:
explicit Lie bracket formula on the centrally extended algebra
`\widehat{\mathfrak{g}} = (\mathfrak{X}(S^1) \ltimes Lb) \oplus \mathbb{R}`:
`[(f\partial, b, \delta_1), (g\partial, d, \delta_2)] =
  ([f\partial, g\partial], [d, b] + f d' - g b', c((f\partial, b), (g\partial, d)))`. -/
theorem centralExtDiffBorel_bracket_eq (l₁ l₂ l₃ : ℝ) (u v : DiffBorelLieAlg) (t₁ t₂ : ℝ) :
    let w := ⁅LieAlgebra.ofProd (combinedCocycle l₁ l₂ l₃)
        (u, (TrivialLieModule.equiv ℝ DiffBorelLieAlg ℝ).symm t₁),
      LieAlgebra.ofProd (combinedCocycle l₁ l₂ l₃)
        (v, (TrivialLieModule.equiv ℝ DiffBorelLieAlg ℝ).symm t₂)⁆
    ((LieAlgebra.ofProd (combinedCocycle l₁ l₂ l₃)).symm w).1 = ⁅u, v⁆ ∧
      (((LieAlgebra.ofProd (combinedCocycle l₁ l₂ l₃)).symm w).1).right =
        ⁅u.right, v.right⁆ ∧
      (((LieAlgebra.ofProd (combinedCocycle l₁ l₂ l₃)).symm w).1).left.unop =
        ⁅v.left.unop, u.left.unop⁆ + vectFieldDerivLoop u.right v.left.unop -
          vectFieldDerivLoop v.right u.left.unop ∧
      TrivialLieModule.equiv ℝ DiffBorelLieAlg ℝ
          ((LieAlgebra.ofProd (combinedCocycle l₁ l₂ l₃)).symm w).2 =
        realTwoCochainEval (combinedCocycle l₁ l₂ l₃).1 u v := by
  dsimp only
  rw [bracket_ofProd_real (combinedCocycle l₁ l₂ l₃) u v t₁ t₂,
    (LieAlgebra.ofProd (combinedCocycle l₁ l₂ l₃)).symm_apply_apply]
  refine ⟨rfl, diffBorelLieAlg_bracket_right u v, diffBorelLieAlg_bracket_left_unop u v,
    (TrivialLieModule.equiv ℝ DiffBorelLieAlg ℝ).apply_symm_apply _⟩

/-- **Section 3.0 (`3.0_Intro_The_gr_and_the_alg.tex`, line 176) & Theorem 1**:
specialization of `residualCocycle_eq_stabCocycle` to `DiffBorelLieAlg`, `loopBorelIdeal`,
`combinedCocycle l₁ l₂ l₃`, and `borelEta` under `LambdaConsistency l₁ l₂ l₃`: because the central
`2`-cocycle `c` vanishes identically on `\mathfrak{g}_{(\eta, a)}`, the residual `2`-cocycle
`c_{res}(\mathrm{pr}(x), \mathrm{pr}(y))` equals `c_{stab}(x, y)` unconditionally (with zero orbit
shift term). -/
theorem diffBorel_residualCocycle_eq_stabCocycle
    {E H M E' H' Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Q] [ChartedSpace H' Q] [IsManifold J ∞ Q]
    {l₁ l₂ l₃ a : ℝ} (hlam : LambdaConsistency l₁ l₂ l₃)
    {σ : TauCeti.SmoothTwoForm I M} {aM : TauCeti.InfinitesimalAction DiffBorelLieAlg I M}
    {μ : M → Dual ℝ DiffBorelLieAlg}
    {σred : TauCeti.SmoothTwoForm J Q}
    {ares : TauCeti.InfinitesimalAction (DiffBorelLieAlg ⧸ loopBorelIdeal) J Q}
    {μres : Q → Dual ℝ (DiffBorelLieAlg ⧸ loopBorelIdeal)}
    (m : M) (q : Q)
    (hform : ∀ x y : affineCoadjointStabilizer (combinedCocycle l₁ l₂ l₃) borelEta a,
      TauCeti.SmoothBundleForm.eval₂ σred q
          (ares (LieIdeal.mkQ loopBorelIdeal (x : DiffBorelLieAlg)) q)
          (ares (LieIdeal.mkQ loopBorelIdeal (y : DiffBorelLieAlg)) q) =
        TauCeti.SmoothBundleForm.eval₂ σ m (aM (x : DiffBorelLieAlg) m)
          (aM (y : DiffBorelLieAlg) m))
    (hmom : ∀ z : affineCoadjointStabilizer (combinedCocycle l₁ l₂ l₃) borelEta a,
      μres q (LieIdeal.mkQ loopBorelIdeal (z : DiffBorelLieAlg)) =
        μ m (z : DiffBorelLieAlg) - borelEta (z : DiffBorelLieAlg))
    (x y : affineCoadjointStabilizer (combinedCocycle l₁ l₂ l₃) borelEta a) :
    realTwoCochainEval (σred.momentCocycle ares μres q)
        (LieIdeal.mkQ loopBorelIdeal (x : DiffBorelLieAlg))
        (LieIdeal.mkQ loopBorelIdeal (y : DiffBorelLieAlg)) =
      realTwoCochainEval
        (σ.momentCocycle
          (aM.comp (affineCoadjointStabilizer (combinedCocycle l₁ l₂ l₃) borelEta a).incl)
          (fun m' ↦ (μ m').comp
            (affineCoadjointStabilizer (combinedCocycle l₁ l₂ l₃) borelEta a).incl.toLinearMap)
          m)
        x y := by
  refine residualCocycle_eq_stabCocycle loopBorelIdeal (combinedCocycle l₁ l₂ l₃) borelEta a
    m q hform hmom (fun u v ↦ ?_) x y
  have hu : (u : DiffBorelLieAlg) = stabilizerElement l₁ l₂ a (u : DiffBorelLieAlg).right :=
    (mem_stabilizer_iff_eq_stabilizerElement hlam (u : DiffBorelLieAlg)).1 u.2
  have hv : (v : DiffBorelLieAlg) = stabilizerElement l₁ l₂ a (v : DiffBorelLieAlg).right :=
    (mem_stabilizer_iff_eq_stabilizerElement hlam (v : DiffBorelLieAlg)).1 v.2
  rw [hu, hv]
  exact combinedCocycle_eq_zero_on_stabilizer hlam _ _

/-- **Section 2.3.1 & Section 3.0**: infinite-dimensional group factorization for
`DiffBorelGroup = \widetilde{\mathrm{Diff}}^+(S^1) \ltimes LB` with normal subgroup
`H = \ker(\mathrm{proj}) \cong LB`: any subgroup `S \le \mathrm{DiffBorelGroup}` projecting
bijectively onto `\mathrm{DiffBorelGroup} \⧸ H` satisfies
`S \cap H = \{1\}` and `G = S \cdot H = H \cdot S`. -/
theorem diffBorelGroup_factorization_of_quotientBijective (S : Subgroup DiffBorelGroup)
    (hbij : Function.Bijective
      (fun s : S ↦ QuotientGroup.mk (s := DiffBorelGroup.proj.ker) (s : DiffBorelGroup))) :
    Disjoint S DiffBorelGroup.proj.ker ∧
      (∀ g : DiffBorelGroup, ∃ (s : S) (h : DiffBorelGroup.proj.ker),
        g = (s : DiffBorelGroup) * (h : DiffBorelGroup)) ∧
      (∀ g : DiffBorelGroup, ∃ (h : DiffBorelGroup.proj.ker) (s : S),
        g = (h : DiffBorelGroup) * (s : DiffBorelGroup)) :=
  groupFactorization_of_quotientBijective DiffBorelGroup.proj.ker S hbij

/-- Canonical semidirect factorization of `DiffBorelGroup` into
`S = \mathrm{range}(\mathrm{inr})` and `H = \ker(\mathrm{proj}) \cong LB`. -/
theorem diffBorelGroup_canonical_factorization :
    let S := MonoidHom.range DiffBorelGroup.inr
    Disjoint S DiffBorelGroup.proj.ker ∧
      (∀ g : DiffBorelGroup, ∃ (s : S) (h : DiffBorelGroup.proj.ker),
        g = (s : DiffBorelGroup) * (h : DiffBorelGroup)) ∧
      (∀ g : DiffBorelGroup, ∃ (h : DiffBorelGroup.proj.ker) (s : S),
        g = (h : DiffBorelGroup) * (s : DiffBorelGroup)) := by
  refine diffBorelGroup_factorization_of_quotientBijective
    (MonoidHom.range DiffBorelGroup.inr) ⟨?_, ?_⟩
  · rintro ⟨_, φ, rfl⟩ ⟨_, ψ, rfl⟩ h
    have hq : QuotientGroup.mk (s := DiffBorelGroup.proj.ker) (DiffBorelGroup.inr φ) =
        QuotientGroup.mk (s := DiffBorelGroup.proj.ker) (DiffBorelGroup.inr ψ) := h
    rw [QuotientGroup.eq] at hq
    change ((DiffBorelGroup.inr φ)⁻¹ * DiffBorelGroup.inr ψ).diffeo = 1 at hq
    simp only [DiffBorelGroup.mul_diffeo, DiffBorelGroup.inv_diffeo,
      DiffBorelGroup.inr_apply] at hq
    have heq : φ = ψ := inv_mul_eq_one.mp hq
    subst heq
    rfl
  · intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    refine ⟨⟨DiffBorelGroup.inr g.diffeo, g.diffeo, rfl⟩, ?_⟩
    rw [QuotientGroup.eq]
    change ((DiffBorelGroup.inr g.diffeo)⁻¹ * g).diffeo = 1
    simp [inv_mul_cancel]

end Papers.arxiv_2509_16169

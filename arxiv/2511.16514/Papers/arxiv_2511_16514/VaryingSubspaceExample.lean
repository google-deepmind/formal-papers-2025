module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran T. A. Nghia, Nghia V. Vo, Khoa V. H.
   Vu, "Nonsmooth Newton methods with effective subspaces for polyhedral regularization",
   arXiv:2511.16514, https://arxiv.org/abs/2511.16514. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.PolyhedralFunction
public import PaperLib.Optimization.VariationalAnalysis.TiltStability
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2511_16514.ConvergenceRemarks
public import Papers.arxiv_2511_16514.Defs
public import Papers.arxiv_2511_16514.RegularizersBasic
public import Papers.arxiv_2511_16514.SubspaceIdentification

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Papers.arxiv_2511_16514.QuadraticConvergence
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Example 3.5: Varying Effective Subspaces Versus a Fixed Active Manifold

Formalization of Section 3, Example 3.5 (`main.tex`) from Tran T. A. Nghia, Nghia V. Vo,
and Khoa V. H. Vu, *Nonsmooth Newton methods with effective subspaces for polyhedral
regularization* (`arXiv:2511.16514v3`):

On `ℝ²`, for `f(x₁, x₂) = (1 / 2)(x₂ + 1)² + (1 / 2)(x₁ - 2)² + (x₁ - 1)⁴` and
`g(x₁, x₂) = |x₁| + |x₂|` at the tilt-stable minimizer `xBar = (1, 0)` (where the
non-degeneracy condition `-∇f(xBar) ∈ ri ∂g(xBar)` fails), an explicit Algorithm 1 iterate
sequence `(x_k, y_k, z_k)` satisfies Eq. (3.2) with `η = 1` and converges to `xBar`, while the
active subspace `T_{y_k} M(y_k) = ℝ × {0}` stays constant and the effective subspaces alternate:
`L_k = ℝ²` for even `k` and `L_k = ℝ × {0}` for odd `k`.

## Main declarations

- Problem data and calculus: `varySubspaceF`, `varySubspaceF_def`, `varySubspaceF_apply`,
  `varySubspaceG`, `varySubspaceG_def`, `varySubspaceG_apply`, `varySubspaceXBar`,
  `varySubspaceXBar_def`, `isPolyhedralConvexFun_varySubspaceG`, `gradient_varySubspaceF`,
  `hessianOp_varySubspaceF`, `convexOn_and_contDiff_varySubspaceF`,
  `isTiltStableMin_and_nondeg_violation_varySubspace`.
- Iterates and main theorem: `varySubspaceX`, `varySubspaceX_def`, `varySubspaceY`,
  `varySubspaceY_def`, `varySubspaceZ`, `varySubspaceZ_def`, `example35_varying_subspace`,
  `exists_varySubspace_seq`.
-/

public section

namespace Papers.arxiv_2511_16514

open Filter Set Topology
open scoped InnerProductSpace NNReal BigOperators

section Example35

/-- Smooth objective `f(x₁, x₂) = (1 / 2) * (x₂ + 1)^2 + (1 / 2) * (x₁ - 2)^2 + (x₁ - 1)^4` on
`ℝ²` from Example 3.5. -/
noncomputable def varySubspaceF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (x 1 + 1) ^ 2 + (1 / 2 : ℝ) * (x 0 - 2) ^ 2 + (x 0 - 1) ^ 4

/-- Definitional unfolding of `varySubspaceF`. -/
theorem varySubspaceF_def :
    varySubspaceF = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * (x 1 + 1) ^ 2 + (1 / 2 : ℝ) * (x 0 - 2) ^ 2 + (x 0 - 1) ^ 4 := by
  ext x; rw [varySubspaceF]

/-- Pointwise evaluation of `varySubspaceF`. -/
@[simp]
theorem varySubspaceF_apply (x : EuclideanSpace ℝ (Fin 2)) :
    varySubspaceF x =
      (1 / 2 : ℝ) * (x 1 + 1) ^ 2 + (1 / 2 : ℝ) * (x 0 - 2) ^ 2 + (x 0 - 1) ^ 4 := by
  rw [varySubspaceF]

/-- The 2D `ℓ₁` regularizer `g(x₁, x₂) = |x₁| + |x₂|` from Example 3.5. -/
noncomputable def varySubspaceG (x : EuclideanSpace ℝ (Fin 2)) : EReal :=
  l1Fun x

/-- Definitional unfolding of `varySubspaceG`. -/
theorem varySubspaceG_def :
    varySubspaceG = (l1Fun : EuclideanSpace ℝ (Fin 2) → EReal) := by
  ext x; rw [varySubspaceG]

/-- Pointwise evaluation of `varySubspaceG`. -/
@[simp]
theorem varySubspaceG_apply (x : EuclideanSpace ℝ (Fin 2)) :
    varySubspaceG x = ((|x 0| + |x 1| : ℝ) : EReal) := by
  rw [varySubspaceG, l1Fun_apply, Fin.sum_univ_two]

/-- Tilt-stable minimizer `xBar = (1, 0)` of `varySubspaceF + varySubspaceG`. -/
noncomputable def varySubspaceXBar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 : ℝ), 0]

/-- Definitional unfolding of `varySubspaceXBar`. -/
theorem varySubspaceXBar_def : varySubspaceXBar = WithLp.toLp 2 ![(1 : ℝ), 0] := by
  rw [varySubspaceXBar]

/-- `varySubspaceG` is a polyhedral convex function on `ℝ²`. -/
theorem isPolyhedralConvexFun_varySubspaceG :
    VariationalAnalysis.IsPolyhedralConvexFun varySubspaceG :=
  isPolyhedralConvexFun_l1Fun 2

private lemma hasFDerivAt_coord {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt

private lemma hasGradientAt_varySubspaceF (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt varySubspaceF
      (WithLp.toLp 2 ![x 0 - 2 + 4 * (x 0 - 1) ^ 3, x 1 + 1]) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 1 + 1) ^ 2)
      ((x 1 + 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    have hc := ((hasFDerivAt_coord 1 x).add_const (1 : ℝ)).pow 2
    have hsm := hc.const_mul (1 / 2 : ℝ)
    convert hsm using 1
    ext v; simp [mul_comm]; ring
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 0 - 2) ^ 2)
      ((x 0 - 2) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    have hc := ((hasFDerivAt_coord 0 x).sub_const (2 : ℝ)).pow 2
    have hsm := hc.const_mul (1 / 2 : ℝ)
    convert hsm using 1
    ext v; simp; ring
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 - 1) ^ 4)
      ((4 * (x 0 - 1) ^ 3) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    have hc := ((hasFDerivAt_coord 0 x).sub_const (1 : ℝ)).pow 4
    convert hc using 1
    ext v; simp
  have hfun : varySubspaceF =
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 1 + 1) ^ 2) +
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * (y 0 - 2) ^ 2) +
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 0 - 1) ^ 4) := by
    ext y; rw [varySubspaceF_apply]; simp [Pi.add_apply]
  rw [hasGradientAt_iff_hasFDerivAt, hfun]
  convert (h1.add h2).add h3 using 1
  ext v
  change ⟪WithLp.toLp 2 ![x 0 - 2 + 4 * (x 0 - 1) ^ 3, x 1 + 1], v⟫_ℝ =
    ((x 1 + 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
      (x 0 - 2) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
      (4 * (x 0 - 1) ^ 3) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) v
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have hp0 : (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v = v 0 := by simp
  have hp1 : (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) v = v 1 := by simp
  simp only [star_trivial, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, add_apply, smul_apply, smul_eq_mul, hp0, hp1]
  ring

/-- Gradient of `varySubspaceF`: `∇f(x₁, x₂) = (x₁ - 2 + 4(x₁ - 1)³, x₂ + 1)`. -/
theorem gradient_varySubspaceF (x : EuclideanSpace ℝ (Fin 2)) :
    gradient varySubspaceF x = WithLp.toLp 2 ![x 0 - 2 + 4 * (x 0 - 1) ^ 3, x 1 + 1] :=
  (hasGradientAt_varySubspaceF x).gradient

/-- Hessian operator of `varySubspaceF`:
`∇²f(x₁, x₂)(w₁, w₂) = ((1 + 12(x₁ - 1)²) w₁, w₂)`. -/
theorem hessianOp_varySubspaceF (x w : EuclideanSpace ℝ (Fin 2)) :
    hessianOp varySubspaceF x w =
      WithLp.toLp 2 ![(1 + 12 * (x 0 - 1) ^ 2) * w 0, w 1] := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ((1 + 12 * (x 0 - 1) ^ 2) • p0).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      p1.smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hgrad_eq : gradient varySubspaceF = fun y ↦
      (y 0 - 2 + 4 * (y 0 - 1) ^ 3) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (y 1 + 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext y i
    rw [gradient_varySubspaceF]
    fin_cases i <;> simp
  have hderiv : HasFDerivAt (gradient varySubspaceF) L x := by
    rw [hgrad_eq]
    have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - 2 + 4 * (y 0 - 1) ^ 3)
        ((1 + 12 * (x 0 - 1) ^ 2) • p0) x := by
      have ha := (hasFDerivAt_coord 0 x).sub_const (2 : ℝ)
      have hb := (((hasFDerivAt_coord 0 x).sub_const (1 : ℝ)).pow 3).const_mul (4 : ℝ)
      convert ha.add hb using 1
      ext v; simp [p0]; ring
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 + 1) p1 x :=
      (hasFDerivAt_coord 1 x).add_const (1 : ℝ)
    exact (h0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (h1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  rw [hessianOp_def, hderiv.fderiv]
  ext i
  fin_cases i <;> simp [L, p0, p1]

/-- `varySubspaceF` is globally convex and `C²` on `ℝ²`. -/
theorem convexOn_and_contDiff_varySubspaceF :
    ConvexOn ℝ Set.univ varySubspaceF ∧ ContDiff ℝ 2 varySubspaceF := by
  have hc2 : ContDiff ℝ 2 varySubspaceF := by
    rw [varySubspaceF_def]
    have hp0 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have hp1 : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    exact ((contDiff_const.mul ((hp1.add contDiff_const).pow 2)).add
      (contDiff_const.mul ((hp0.sub contDiff_const).pow 2))).add
      ((hp0.sub contDiff_const).pow 4)
  refine ⟨?_, hc2⟩
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [varySubspaceF_apply, smul_eq_mul]
  have hq1 : (a * x 1 + b * y 1 + 1) ^ 2 ≤ a * (x 1 + 1) ^ 2 + b * (y 1 + 1) ^ 2 := by
    have hsq : 0 ≤ a * b * (x 1 - y 1) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    nlinarith [show a * (x 1 + 1) ^ 2 + b * (y 1 + 1) ^ 2 - (a * x 1 + b * y 1 + 1) ^ 2 =
        a * b * (x 1 - y 1) ^ 2 by
      calc a * (x 1 + 1) ^ 2 + b * (y 1 + 1) ^ 2 - (a * x 1 + b * y 1 + 1) ^ 2
          = a * (x 1 + 1) ^ 2 + b * (y 1 + 1) ^ 2 - (a * x 1 + b * y 1 + (a + b)) ^ 2 := by
            rw [hab]
        _ = a * b * (x 1 - y 1) ^ 2 := by
            have : (a + b) * (a + b) = 1 := by rw [hab, mul_one]
            nlinarith]
  have hq0 : (a * x 0 + b * y 0 - 2) ^ 2 ≤ a * (x 0 - 2) ^ 2 + b * (y 0 - 2) ^ 2 := by
    have hsq : 0 ≤ a * b * (x 0 - y 0) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    nlinarith [show a * (x 0 - 2) ^ 2 + b * (y 0 - 2) ^ 2 - (a * x 0 + b * y 0 - 2) ^ 2 =
        a * b * (x 0 - y 0) ^ 2 by
      calc a * (x 0 - 2) ^ 2 + b * (y 0 - 2) ^ 2 - (a * x 0 + b * y 0 - 2) ^ 2
          = a * (x 0 - 2) ^ 2 + b * (y 0 - 2) ^ 2 - (a * x 0 + b * y 0 - 2 * (a + b)) ^ 2 := by
            rw [hab, mul_one]
        _ = a * b * (x 0 - y 0) ^ 2 := by nlinarith]
  have hpow4 : (a * x 0 + b * y 0 - 1) ^ 4 ≤ a * (x 0 - 1) ^ 4 + b * (y 0 - 1) ^ 4 := by
    have hc4 : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 4) := by
      have hconv_sq : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) := Even.convexOn_pow (by decide)
      refine ⟨convex_univ, fun u _ v _ c d hc hd hcd ↦ ?_⟩
      have h1 : (c * u + d * v) ^ 2 ≤ c * u ^ 2 + d * v ^ 2 := by
        simpa [smul_eq_mul] using hconv_sq.2 (Set.mem_univ u) (Set.mem_univ v) hc hd hcd
      have h2 : (c * u ^ 2 + d * v ^ 2) ^ 2 ≤ c * (u ^ 2) ^ 2 + d * (v ^ 2) ^ 2 := by
        simpa [smul_eq_mul] using hconv_sq.2 (Set.mem_univ (u ^ 2)) (Set.mem_univ (v ^ 2)) hc hd hcd
      have h4 : ((c * u + d * v) ^ 2) ^ 2 ≤ (c * u ^ 2 + d * v ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
      simp only [smul_eq_mul]
      linarith [show (c * u + d * v) ^ 4 = ((c * u + d * v) ^ 2) ^ 2 by ring,
        show u ^ 4 = (u ^ 2) ^ 2 by ring, show v ^ 4 = (v ^ 2) ^ 2 by ring]
    have h_apply := hc4.2 (Set.mem_univ (x 0 - 1)) (Set.mem_univ (y 0 - 1)) ha hb hab
    simpa [smul_eq_mul, show a * (x 0 - 1) + b * (y 0 - 1) = a * x 0 + b * y 0 - 1 by
      calc a * (x 0 - 1) + b * (y 0 - 1) = a * x 0 + b * y 0 - (a + b) := by ring
        _ = a * x 0 + b * y 0 - 1 := by rw [hab]] using h_apply
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

/-- **`xBar = (1, 0)` is a tilt-stable minimizer** of `varySubspaceF + varySubspaceG`, while
violating the non-degeneracy condition `-∇f(xBar) ∈ ri ∂g(xBar)`. -/
theorem isTiltStableMin_and_nondeg_violation_varySubspace :
    VariationalAnalysis.IsTiltStableMin
        (fun x ↦ (varySubspaceF x : EReal) + varySubspaceG x) varySubspaceXBar ∧
      -gradient varySubspaceF varySubspaceXBar ∉
        intrinsicInterior ℝ
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
            varySubspaceG varySubspaceXBar) := by
  have hzBar_eq : -gradient varySubspaceF varySubspaceXBar = WithLp.toLp 2 ![(1 : ℝ), -1] := by
    ext i
    rw [PiLp.neg_apply, gradient_varySubspaceF, varySubspaceXBar]
    fin_cases i <;> simp; norm_num
  have hnondeg_z :
      -gradient nondegExampleF nondegExampleXBar = WithLp.toLp 2 ![(1 : ℝ), -1] := by
    ext i; fin_cases i <;> simp [gradient_nondegExampleF, nondegExampleXBar_def]; norm_num
  have hg_eq : varySubspaceG = nondegExampleG := by
    ext x; rw [varySubspaceG_apply, nondegExampleG_apply]
  have hx_eq : varySubspaceXBar = nondegExampleXBar := by
    rw [varySubspaceXBar_def, nondegExampleXBar_def]
  have htilt : VariationalAnalysis.IsTiltStableMin
      (fun x ↦ (varySubspaceF x : EReal) + varySubspaceG x) varySubspaceXBar := by
    rw [composite_tiltStable_iff_effectiveSubspace convexOn_and_contDiff_varySubspaceF.1
      convexOn_and_contDiff_varySubspaceF.2.contDiffAt isPolyhedralConvexFun_varySubspaceG]
    refine ⟨?_, ?_⟩
    · rw [hzBar_eq, hg_eq, hx_eq]
      have htilt0 := ((composite_tiltStable_iff_effectiveSubspace
        convexOn_and_contDiff_nondegExampleF.1
        convexOn_and_contDiff_nondegExampleF.2.contDiffAt
        isPolyhedralConvexFun_nondegExampleG).1 isTiltStableMin_nondegExample).1
      rwa [hnondeg_z] at htilt0
    · rw [eq_bot_iff]
      rintro w ⟨hw_ker, _⟩
      have hhess : hessianOp varySubspaceF varySubspaceXBar w = w := by
        rw [hessianOp_varySubspaceF]
        ext i; fin_cases i <;> simp [varySubspaceXBar]
      change hessianOp varySubspaceF varySubspaceXBar w = 0 at hw_ker
      rwa [hhess] at hw_ker
  refine ⟨htilt, ?_⟩
  rw [hzBar_eq, hg_eq, hx_eq]
  have hnondeg0 := not_mem_intrinsicInterior_nondegExample
  rwa [hnondeg_z] at hnondeg0

/-- Iterate `x_k = (1 + 8 a_{k-1}³ / (1 + 12 a_{k-1}²), 0)` in Example 3.5. -/
noncomputable def varySubspaceX (a : ℤ → ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![1 + 8 * (a ((k : ℤ) - 1)) ^ 3 / (1 + 12 * (a ((k : ℤ) - 1)) ^ 2), 0]

/-- Definitional unfolding of `varySubspaceX`. -/
theorem varySubspaceX_def (a : ℤ → ℝ) (k : ℕ) :
    varySubspaceX a k = WithLp.toLp 2
      ![1 + 8 * (a ((k : ℤ) - 1)) ^ 3 / (1 + 12 * (a ((k : ℤ) - 1)) ^ 2), 0] := by
  rw [varySubspaceX]

/-- Primal approximation iterate `y_k = (1 + a_k, 0)` in Example 3.5. -/
noncomputable def varySubspaceY (a : ℤ → ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1 + a k, 0]

/-- Definitional unfolding of `varySubspaceY`. -/
theorem varySubspaceY_def (a : ℤ → ℝ) (k : ℕ) :
    varySubspaceY a k = WithLp.toLp 2 ![1 + a k, 0] := by
  rw [varySubspaceY]

/-- Dual approximation iterate `z_k` (`(1, -1)` for even `k`, `(1, -1 + a_k² / 2)` for odd `k`)
in Example 3.5. -/
noncomputable def varySubspaceZ (a : ℤ → ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  if Even k then WithLp.toLp 2 ![(1 : ℝ), -1]
  else WithLp.toLp 2 ![(1 : ℝ), -1 + (a k) ^ 2 / 2]

/-- Definitional unfolding of `varySubspaceZ`. -/
theorem varySubspaceZ_def (a : ℤ → ℝ) (k : ℕ) :
    varySubspaceZ a k = if Even k then WithLp.toLp 2 ![(1 : ℝ), -1]
      else WithLp.toLp 2 ![(1 : ℝ), -1 + (a k) ^ 2 / 2] := by
  rw [varySubspaceZ]

/-- **Example 3.5 (Varying effective subspaces versus a fixed active manifold)**:
for any sequence `{a_k}_{k=-1}^\infty ⊂ (0, 1]` satisfying `a_k ↓ 0` and
`a_k ≤ 4 a_{k-1}³ / (1 + 12 a_{k-1}²)`:
1. `(x_k, y_k, z_k)` satisfies `IsEffectiveSubspaceNewtonSeq` with `η = 1` and unique Newton
   directions `d_k` at every step;
2. `x_k → xBar = (1, 0)`;
3. the active subspace `activeSubspace (activeIndexSet (y_k))` and
   `posTangentConeAt (primalStratum varySubspaceG (y_k)) (y_k)` remain constantly `ℝ × {0}`;
4. the effective subspaces alternate: `effectiveSubspace varySubspaceG (z_k) = ⊤` (`ℝ²`) for even
   `k`, and `effectiveSubspace varySubspaceG (z_k) = activeSubspace {1}` (`ℝ × {0}`) for odd `k`. -/
theorem example35_varying_subspace {a : ℤ → ℝ}
    (ha_mem : ∀ k : ℤ, -1 ≤ k → a k ∈ Set.Ioc (0 : ℝ) 1)
    (_ha_anti : ∀ k : ℤ, -1 ≤ k → a (k + 1) ≤ a k)
    (ha_tend : Tendsto (fun k : ℕ ↦ a k) atTop (𝓝 0))
    (ha_rec : ∀ k : ℕ,
      a k ≤ 4 * (a ((k : ℤ) - 1)) ^ 3 / (1 + 12 * (a ((k : ℤ) - 1)) ^ 2)) :
    let x := varySubspaceX a
    let y := varySubspaceY a
    let z := varySubspaceZ a
    IsEffectiveSubspaceNewtonSeq varySubspaceF varySubspaceG varySubspaceXBar 1 x y z ∧
      (∀ k : ℕ, ∃! d : EuclideanSpace ℝ (Fin 2),
        IsEffectiveSubspaceNewtonDir varySubspaceF varySubspaceG (y k) (z k) d) ∧
      Tendsto x atTop (𝓝 varySubspaceXBar) ∧
      (∀ k : ℕ, activeIndexSet (y k) = {1} ∧
        activeSubspace (activeIndexSet (y k)) = activeSubspace ({1} : Set (Fin 2)) ∧
        posTangentConeAt (primalStratum varySubspaceG (y k)) (y k) =
          (activeSubspace ({1} : Set (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)))) ∧
      (∀ k : ℕ,
        (Even k → effectiveSubspace varySubspaceG (z k) = ⊤) ∧
        (Odd k → effectiveSubspace varySubspaceG (z k) =
          activeSubspace ({1} : Set (Fin 2)))) := by
  intro x y z
  have hz_ball : ∀ k : ℕ, z k ∈ lInfUnitBall 2 := fun k ↦ by
    have hak := ha_mem k (by omega)
    rw [mem_lInfUnitBall_iff]
    intro i
    dsimp [z, varySubspaceZ]
    split_ifs with hev
    · fin_cases i <;> simp
    · fin_cases i
      · simp
      · change |(-1 + (a k) ^ 2 / 2)| ≤ 1
        have hsq : 0 < (a k) ^ 2 / 2 ∧ (a k) ^ 2 / 2 ≤ 1 / 2 :=
          ⟨div_pos (sq_pos_of_pos hak.1) two_pos, by nlinarith [hak.1, hak.2]⟩
        rw [abs_le]; constructor <;> linarith
  have hzk_sub : ∀ k : ℕ,
      z k ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) varySubspaceG (y k) := by
    intro k
    have hak := ha_mem k (by omega)
    have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ _)
      (f := l1Fun) (x := y k) (y := z k)
      (by
        rw [flip_innerₗ]
        exact congrFun (isPolyhedralConvexFun_l1Fun 2).fenchelConjugate_fenchelConjugate _)
    rw [flip_innerₗ] at hrec
    rw [varySubspaceG_def]
    rw [← hrec, mem_subdifferential_fenchelConjugate_l1Fun_iff (hz_ball k)]
    constructor
    · intro i hi
      dsimp [z, varySubspaceZ] at hi ⊢
      split_ifs at hi with hev
      · fin_cases i <;> norm_num at hi
      · fin_cases i
        · norm_num at hi
        · simp [y, varySubspaceY]
    · intro i hi
      fin_cases i
      · change 0 ≤ (y k).ofLp 0 * (z k).ofLp 0
        have hy0 : 0 ≤ (y k).ofLp 0 := by simp [y, varySubspaceY]; linarith [hak.1]
        have hz0 : (z k).ofLp 0 = 1 := by dsimp [z, varySubspaceZ]; split_ifs <;> simp
        rw [hz0, mul_one]; exact hy0
      · change 0 ≤ (y k).ofLp 1 * (z k).ofLp 1
        have hy1 : (y k).ofLp 1 = 0 := by simp [y, varySubspaceY]
        rw [hy1, zero_mul]
  have heff_k : ∀ k : ℕ,
      (Even k → effectiveSubspace varySubspaceG (z k) = ⊤) ∧
      (Odd k → effectiveSubspace varySubspaceG (z k) = activeSubspace ({1} : Set (Fin 2))) := by
    intro k
    have hak := ha_mem k (by omega)
    constructor
    · intro hev
      rw [eq_top_iff]
      intro w _
      rw [varySubspaceG_def, mem_effectiveSubspace_l1Fun_iff (hz_ball k)]
      intro i hi
      dsimp [z, varySubspaceZ] at hi
      simp only [hev, ↓reduceIte] at hi
      fin_cases i <;> norm_num at hi
    · intro hodd
      have hne_ev : ¬ Even k := Nat.not_even_iff_odd.2 hodd
      ext w
      rw [varySubspaceG_def, mem_effectiveSubspace_l1Fun_iff (hz_ball k), mem_activeSubspace_iff]
      constructor
      · intro hw i hi
        rw [Set.mem_singleton_iff.1 hi]
        apply hw 1
        dsimp [z, varySubspaceZ]
        simp only [hne_ev, ↓reduceIte, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        have hsq : 0 < (a k) ^ 2 / 2 ∧ (a k) ^ 2 / 2 ≤ 1 / 2 :=
          ⟨div_pos (sq_pos_of_pos hak.1) two_pos, by nlinarith [hak.1, hak.2]⟩
        rw [abs_lt]; constructor <;> linarith
      · intro hw i hi
        fin_cases i
        · dsimp [z, varySubspaceZ] at hi; simp only [hne_ev, ↓reduceIte] at hi; norm_num at hi
        · exact hw 1 rfl
  have huniq : ∀ k : ℕ, ∃! d : EuclideanSpace ℝ (Fin 2),
      IsEffectiveSubspaceNewtonDir varySubspaceF varySubspaceG (y k) (z k) d := by
    intro k
    refine existsUnique_isEffectiveSubspaceNewtonDir_of_coercive
      convexOn_and_contDiff_varySubspaceF.2.contDiffAt (κ := 1) zero_lt_one fun w _ ↦ ?_
    rw [hessianOp_varySubspaceF, one_mul]
    have hnorm : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : 0 ≤ 12 * ((y k) 0 - 1) ^ 2 * (w 0) ^ 2 := by positivity
    nlinarith
  have hstep : ∀ k : ℕ,
      let dk : EuclideanSpace ℝ (Fin 2) :=
        WithLp.toLp 2 ![(a k + 4 * (a k) ^ 3) / (1 + 12 * (a k) ^ 2), 0]
      IsEffectiveSubspaceNewtonDir varySubspaceF varySubspaceG (y k) (z k) dk ∧
      y k - dk = x (k + 1) := by
    intro k dk
    have hpsd : ∀ w ∈ effectiveSubspace varySubspaceG (z k),
        0 ≤ ⟪hessianOp varySubspaceF (y k) w, w⟫_ℝ := fun w _ ↦
      inner_hessianOp_nonneg convexOn_and_contDiff_varySubspaceF.1
        convexOn_and_contDiff_varySubspaceF.2.contDiffAt w
    constructor
    · rw [isEffectiveSubspaceNewtonDir_iff_linearSystem
        convexOn_and_contDiff_varySubspaceF.2.contDiffAt hpsd]
      constructor
      · rcases Nat.even_or_odd k with hev | hodd
        · rw [(heff_k k).1 hev]; trivial
        · rw [(heff_k k).2 hodd, mem_activeSubspace_iff]
          intro i hi; rw [Set.mem_singleton_iff.1 hi]; rfl
      · rw [Submodule.mem_orthogonal']
        intro u hu
        have hu1 : Even k ∨ u 1 = 0 := by
          rcases Nat.even_or_odd k with hev | hodd
          · exact Or.inl hev
          · rw [(heff_k k).2 hodd, mem_activeSubspace_iff] at hu
            exact Or.inr (hu 1 rfl)
        have hden : (1 + 12 * (a k) ^ 2) ≠ 0 := by positivity
        have hlin : -(hessianOp varySubspaceF (y k) dk) + z k + gradient varySubspaceF (y k) =
            if Even k then 0 else WithLp.toLp 2 ![0, (a k) ^ 2 / 2] := by
          ext i
          rw [PiLp.add_apply, PiLp.add_apply, PiLp.neg_apply, hessianOp_varySubspaceF,
            gradient_varySubspaceF]
          simp only [y, varySubspaceY, dk]
          fin_cases i
          · dsimp only [z, varySubspaceZ]
            split_ifs <;> simp <;> field_simp [hden] <;> ring
          · dsimp only [z, varySubspaceZ]
            split_ifs <;> simp
        rw [hlin]
        rcases hu1 with hev | hu1_zero
        · simp only [hev, ↓reduceIte, inner_zero_left]
        · split_ifs with hev
          · rw [inner_zero_left]
          · rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp [dotProduct, Fin.sum_univ_two, hu1_zero]
    · ext i
      fin_cases i
      · change (1 + a k) - (a k + 4 * (a k) ^ 3) / (1 + 12 * (a k) ^ 2) =
          1 + 8 * (a (((k + 1 : ℕ) : ℤ) - 1)) ^ 3 /
            (1 + 12 * (a (((k + 1 : ℕ) : ℤ) - 1)) ^ 2)
        simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        have hden : (1 + 12 * (a k) ^ 2) ≠ 0 := by positivity
        field_simp [hden]; ring
      · simp [y, varySubspaceY, dk, x, varySubspaceX]
  have hseq :
      IsEffectiveSubspaceNewtonSeq varySubspaceF varySubspaceG varySubspaceXBar 1 x y z := by
    simp only [isEffectiveSubspaceNewtonSeq_iff, isApproxStep_iff,
      isEffectiveSubspaceNewtonStep_iff]
    intro k
    refine ⟨⟨hzk_sub k, ?_⟩, ?_⟩
    · have hak := ha_mem k (by omega)
      have hak_prev := ha_mem ((k : ℤ) - 1) (by omega)
      have hrec := ha_rec k
      have hz_dist : ‖z k - (-gradient varySubspaceF varySubspaceXBar)‖ ≤ (a k) ^ 2 / 2 := by
        have hgrad : -gradient varySubspaceF varySubspaceXBar = WithLp.toLp 2 ![(1 : ℝ), -1] := by
          ext i; rw [PiLp.neg_apply, gradient_varySubspaceF, varySubspaceXBar]
          fin_cases i <;> simp; norm_num
        rw [hgrad]
        dsimp [z, varySubspaceZ]
        split_ifs
        · simp only [sub_self, norm_zero]; positivity
        · have hdiff :
              WithLp.toLp 2 ![(1 : ℝ), -1 + (a k) ^ 2 / 2] - WithLp.toLp 2 ![(1 : ℝ), -1] =
                WithLp.toLp 2 ![0, (a k) ^ 2 / 2] := by
            ext i; fin_cases i <;> simp
          rw [hdiff, EuclideanSpace.norm_eq]
          simp [Fin.sum_univ_two, Real.norm_eq_abs,
            Real.sqrt_sq (by positivity : 0 ≤ (a k) ^ 2 / 2)]
      have hy_dist : ‖y k - varySubspaceXBar‖ = a k := by
        have hdiff : y k - varySubspaceXBar = WithLp.toLp 2 ![a k, 0] := by
          ext i; fin_cases i <;> simp [y, varySubspaceY, varySubspaceXBar]
        rw [hdiff, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, Real.sqrt_sq hak.1.le]
      have hx_dist : ‖x k - varySubspaceXBar‖ =
          8 * (a ((k : ℤ) - 1)) ^ 3 / (1 + 12 * (a ((k : ℤ) - 1)) ^ 2) := by
        have hdiff : x k - varySubspaceXBar =
            WithLp.toLp 2 ![8 * (a ((k : ℤ) - 1)) ^ 3 / (1 + 12 * (a ((k : ℤ) - 1)) ^ 2), 0] := by
          ext i; fin_cases i <;> simp [x, varySubspaceX, varySubspaceXBar]
        have hnonneg : 0 ≤ 8 * (a ((k : ℤ) - 1)) ^ 3 / (1 + 12 * (a ((k : ℤ) - 1)) ^ 2) := by
          have : 0 < a ((k : ℤ) - 1) := hak_prev.1
          positivity
        rw [hdiff, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, Real.sqrt_sq hnonneg]
      have hsq_le : (a k) ^ 2 ≤ a k := by nlinarith [hak.1, hak.2]
      have h2rec :
          2 * a k ≤ 8 * (a ((k : ℤ) - 1)) ^ 3 / (1 + 12 * (a ((k : ℤ) - 1)) ^ 2) := by
        rw [show 8 * (a ((k : ℤ) - 1)) ^ 3 / (1 + 12 * (a ((k : ℤ) - 1)) ^ 2) =
            2 * (4 * (a ((k : ℤ) - 1)) ^ 3 / (1 + 12 * (a ((k : ℤ) - 1)) ^ 2)) by ring]
        linarith
      rw [one_mul, hx_dist, hy_dist]
      linarith [hz_dist, hsq_le, h2rec, hak.1]
    · exact ⟨_, (hstep k).1, (hstep k).2.symm⟩
  have htend : Tendsto x atTop (𝓝 varySubspaceXBar) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ha_shift : Tendsto (fun k : ℕ ↦ a ((k : ℤ) - 1)) atTop (𝓝 0) := by
      have hsucc : Tendsto (fun k : ℕ ↦ a (((k + 1 : ℕ) : ℤ) - 1)) atTop (𝓝 0) := by
        simpa using ha_tend
      exact (tendsto_add_atTop_iff_nat 1).1 hsucc
    have hbound : Tendsto (fun k : ℕ ↦ 8 * (a ((k : ℤ) - 1)) ^ 3) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.mul (ha_shift.pow 3) :
        Tendsto (fun k : ℕ ↦ 8 * (a ((k : ℤ) - 1)) ^ 3) atTop (𝓝 (8 * (0 : ℝ) ^ 3)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    have hak_prev := ha_mem ((k : ℤ) - 1) (by omega)
    have hdiff : x k - varySubspaceXBar =
        WithLp.toLp 2 ![8 * (a ((k : ℤ) - 1)) ^ 3 / (1 + 12 * (a ((k : ℤ) - 1)) ^ 2), 0] := by
      ext i; fin_cases i <;> simp [x, varySubspaceX, varySubspaceXBar]
    have hnonneg : 0 ≤ 8 * (a ((k : ℤ) - 1)) ^ 3 / (1 + 12 * (a ((k : ℤ) - 1)) ^ 2) := by
      have ha_pos : 0 < a ((k : ℤ) - 1) := hak_prev.1
      positivity
    rw [hdiff, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, abs_zero, abs_of_nonneg hnonneg, zero_pow two_ne_zero, add_zero,
      Real.sqrt_sq hnonneg]
    have ha_pos : 0 < a ((k : ℤ) - 1) := hak_prev.1
    exact div_le_self (by positivity)
      (by nlinarith : (1 : ℝ) ≤ 1 + 12 * (a ((k : ℤ) - 1)) ^ 2)
  have hact : ∀ k : ℕ, activeIndexSet (y k) = {1} ∧
      activeSubspace (activeIndexSet (y k)) = activeSubspace ({1} : Set (Fin 2)) ∧
      posTangentConeAt (primalStratum varySubspaceG (y k)) (y k) =
        (activeSubspace ({1} : Set (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro k
    have hak := ha_mem k (by omega)
    have hI : activeIndexSet (y k) = {1} := by
      ext i; fin_cases i
      · simp [y, varySubspaceY]; linarith [hak.1]
      · simp [y, varySubspaceY]
    refine ⟨hI, by rw [hI], ?_⟩
    have hz_mid : WithLp.toLp 2 ![(1 : ℝ), 0] ∈
        intrinsicInterior ℝ
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) varySubspaceG (y k)) := by
      have hsub_eq :
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) varySubspaceG (y k) =
            {v : EuclideanSpace ℝ (Fin 2) | v 0 = 1 ∧ |v 1| ≤ 1} := by
        ext v
        change v ∈ TauCeti.subdifferential (innerₗ _) l1Fun (y k) ↔ _
        have hrec := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ _)
          (f := l1Fun) (x := y k) (y := v)
          (by
            rw [flip_innerₗ]
            exact congrFun (isPolyhedralConvexFun_l1Fun 2).fenchelConjugate_fenchelConjugate _)
        rw [flip_innerₗ] at hrec
        constructor
        · intro hv
          have hv_ball : v ∈ lInfUnitBall 2 := by
            by_contra hnot
            have hnot_sub : y k ∉ TauCeti.subdifferential (innerₗ _)
                (TauCeti.fenchelConjugate (innerₗ _) l1Fun) v := by
              rw [fenchelConjugate_l1Fun, subdifferential_charIndicator_eq_normalCone]
              exact fun h ↦ hnot h.1
            exact hnot_sub (hrec.2 hv)
          rw [← hrec, mem_subdifferential_fenchelConjugate_l1Fun_iff hv_ball] at hv
          rw [mem_lInfUnitBall_iff] at hv_ball
          have hpos : 0 < (y k).ofLp 0 := by simp [y, varySubspaceY]; linarith [hak.1]
          have hv1 : |v 1| ≤ 1 := hv_ball 1
          have hv0_abs : |v 0| = 1 := by
            refine le_antisymm (hv_ball 0) (not_lt.1 fun hlt ↦ ?_)
            have hy0 := hv.1 0 hlt
            linarith
          have hv0 : v 0 = 1 := by
            have hge := hv.2 0 hv0_abs
            rcases (abs_eq zero_le_one).1 hv0_abs with hv0 | hv0
            · exact hv0
            · rw [hv0, mul_neg_one] at hge; linarith
          exact ⟨hv0, hv1⟩
        · rintro ⟨hv0, hv1⟩
          have hv_ball : v ∈ lInfUnitBall 2 := by
            rw [mem_lInfUnitBall_iff]
            intro i; fin_cases i
            · simp [hv0]
            · exact hv1
          rw [← hrec, mem_subdifferential_fenchelConjugate_l1Fun_iff hv_ball]
          refine ⟨fun i hi ↦ ?_, fun i _ ↦ ?_⟩
          · fin_cases i
            · simp [hv0] at hi
            · simp [y, varySubspaceY]
          · fin_cases i
            · simp [y, varySubspaceY, hv0]; linarith [hak.1]
            · simp [y, varySubspaceY]
      rw [hsub_eq, TauCeti.mem_intrinsicInterior_iff_eventually]
      refine ⟨subset_affineSpan ℝ _ (by simp : WithLp.toLp 2 ![(1 : ℝ), 0] ∈
          {v : EuclideanSpace ℝ (Fin 2) | v 0 = 1 ∧ |v 1| ≤ 1}), ?_⟩
      refine Metric.eventually_nhds_iff.2 ⟨(1 / 2 : ℝ), by norm_num, fun u hu hu_span ↦ ?_⟩
      have hu0 : u 0 = 1 := by
        have hdir : u -ᵥ WithLp.toLp 2 ![(1 : ℝ), 0] ∈
            (affineSpan ℝ {v : EuclideanSpace ℝ (Fin 2) | v 0 = 1 ∧ |v 1| ≤ 1}).direction :=
          AffineSubspace.vsub_mem_direction hu_span (subset_affineSpan ℝ _ (by simp))
        rw [direction_affineSpan, vectorSpan_def] at hdir
        have h0 : (u -ᵥ WithLp.toLp 2 ![(1 : ℝ), 0]) 0 = 0 := by
          refine Submodule.span_induction (p := fun w _ ↦ w 0 = 0) ?_ rfl
            (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun c _ _ h ↦ by simp [h]) hdir
          rintro _ ⟨v₁, hv₁, v₂, hv₂, rfl⟩
          simp [vsub_eq_sub, hv₁.1, hv₂.1]
        simpa [vsub_eq_sub, sub_eq_zero] using h0
      have hu1 : |u 1| ≤ 1 := by
        have hle : |u 1| ≤ ‖u - WithLp.toLp 2 ![(1 : ℝ), 0]‖ := by
          have h1 : |u 1 - 0| ≤ ‖u - WithLp.toLp 2 ![(1 : ℝ), 0]‖ := by
            have := PiLp.norm_apply_le (u - WithLp.toLp 2 ![(1 : ℝ), 0]) 1
            simpa using this
          simpa using h1
        rw [dist_eq_norm] at hu
        linarith
      exact ⟨hu0, hu1⟩
    rw [primalStratum_eq_intrinsicInterior_subdifferential_conj isPolyhedralConvexFun_varySubspaceG
      hz_mid]
    have hy_ri : y k ∈ intrinsicInterior ℝ (TauCeti.subdifferential (innerₗ _)
        (TauCeti.fenchelConjugate (innerₗ _) varySubspaceG) (WithLp.toLp 2 ![(1 : ℝ), 0])) :=
      (mem_intrinsicInterior_subdifferential_iff_conj isPolyhedralConvexFun_varySubspaceG).1 hz_mid
    rw [posTangentConeAt_intrinsicInterior_eq (TauCeti.convex_subdifferential _ _ _) hy_ri]
    ext w
    have hmid_ball : (WithLp.toLp 2 ![(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ∈ lInfUnitBall 2 := by
      rw [mem_lInfUnitBall_iff]
      intro i; fin_cases i <;> simp
    rw [← effectiveSubspace_def, varySubspaceG_def, SetLike.mem_coe, SetLike.mem_coe,
      mem_effectiveSubspace_l1Fun_iff hmid_ball, mem_activeSubspace_iff]
    constructor
    · intro hw i hi; rw [Set.mem_singleton_iff.1 hi]; exact hw 1 (by norm_num)
    · intro hw i hi; fin_cases i
      · norm_num at hi
      · exact hw 1 rfl
  exact ⟨hseq, huniq, htend, hact, heff_k⟩

/-- Canonical recursive sequence witnessing that the hypotheses of `example35_varying_subspace`
are unconditionally satisfiable: `a k = 1` for `k ≤ -1` and
`a (k + 1) = 4 a_k³ / (1 + 12 a_k²)` for `k ≥ -1`. -/
private noncomputable def varySubspaceRecSeq : ℕ → ℝ
  | 0 => 1
  | k + 1 => 4 * (varySubspaceRecSeq k) ^ 3 / (1 + 12 * (varySubspaceRecSeq k) ^ 2)

/-- **Unconditional existence witness for Example 3.5**: constructs an explicit sequence
`a : ℤ → ℝ` satisfying every standing assumption of `example35_varying_subspace` (hence producing
a genuine Algorithm 1 sequence converging to `varySubspaceXBar` whose effective subspaces alternate
between `⊤` and `ℝ × {0}` while the active subspace stays constant). -/
theorem exists_varySubspace_seq :
    ∃ a : ℤ → ℝ,
      (∀ k : ℤ, -1 ≤ k → a k ∈ Set.Ioc (0 : ℝ) 1) ∧
      (∀ k : ℤ, -1 ≤ k → a (k + 1) ≤ a k) ∧
      Tendsto (fun k : ℕ ↦ a k) atTop (𝓝 0) ∧
      (∀ k : ℕ, a k ≤ 4 * (a ((k : ℤ) - 1)) ^ 3 / (1 + 12 * (a ((k : ℤ) - 1)) ^ 2)) := by
  let a : ℤ → ℝ := fun k ↦ if k < 0 then 1 else varySubspaceRecSeq (k.toNat + 1)
  have hmem_nat : ∀ n : ℕ, varySubspaceRecSeq n ∈ Set.Ioc (0 : ℝ) 1 := by
    intro n
    induction n with
    | zero => simp [varySubspaceRecSeq]
    | succ n ih =>
      simp only [varySubspaceRecSeq, Set.mem_Ioc]
      have hpos :
          0 < 4 * (varySubspaceRecSeq n) ^ 3 / (1 + 12 * (varySubspaceRecSeq n) ^ 2) := by
        have := ih.1; positivity
      have hle :
          4 * (varySubspaceRecSeq n) ^ 3 / (1 + 12 * (varySubspaceRecSeq n) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [ih.1, ih.2]
      exact ⟨hpos, hle⟩
  have hdec_nat : ∀ n : ℕ, varySubspaceRecSeq (n + 1) ≤ (1 / 2 : ℝ) * varySubspaceRecSeq n := by
    intro n
    have hn := hmem_nat n
    simp only [varySubspaceRecSeq]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hn.1, hn.2]
  have hle_pow : ∀ n : ℕ, varySubspaceRecSeq n ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    induction n with
    | zero => simp [varySubspaceRecSeq]
    | succ n ih =>
      calc varySubspaceRecSeq (n + 1) ≤ (1 / 2 : ℝ) * varySubspaceRecSeq n := hdec_nat n
        _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := mul_le_mul_of_nonneg_left ih (by norm_num)
        _ = (1 / 2 : ℝ) ^ (n + 1) := by ring
  refine ⟨a, ?_, ?_, ?_, ?_⟩
  · intro k hk
    dsimp [a]; split_ifs
    · exact ⟨zero_lt_one, le_rfl⟩
    · exact hmem_nat _
  · intro k hk
    dsimp [a]
    split_ifs with h1 h2 h3
    · exact le_rfl
    · omega
    · have hk1 : k + 1 = 0 := by omega
      have hk0 : k = -1 := by omega
      subst hk0
      simpa using (hmem_nat 1).2
    · have heq : (k + 1).toNat = k.toNat + 1 := by omega
      rw [heq]
      have h1 := hdec_nat (k.toNat + 1)
      linarith [(hmem_nat (k.toNat + 1)).1]
  · have ha_nat : (fun k : ℕ ↦ a k) = fun k : ℕ ↦ varySubspaceRecSeq (k + 1) := by
      ext k; simp [a]
    rw [ha_nat]
    have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
      (fun k ↦ (hmem_nat (k + 1)).1.le) (fun k ↦ hle_pow (k + 1))
  · intro k
    cases k with
    | zero =>
      simp [a, varySubspaceRecSeq]
    | succ k =>
      have h1 : ¬ ((k + 1 : ℕ) : ℤ) < 0 := by omega
      have h2 : ¬ (((k + 1 : ℕ) : ℤ) - 1) < 0 := by omega
      have h3 : (((k + 1 : ℕ) : ℤ) - 1).toNat = k := by omega
      have h4 : ((k + 1 : ℕ) : ℤ).toNat = k + 1 := by omega
      simp only [a, h1, h2, ↓reduceIte, h3, h4, varySubspaceRecSeq]
      exact le_rfl

end Example35

end Papers.arxiv_2511_16514

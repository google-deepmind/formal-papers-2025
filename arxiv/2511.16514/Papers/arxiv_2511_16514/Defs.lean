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

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.VariationalAnalysis.SecondOrderSubdifferential
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Shared Definitions, Subproblems, and Algorithms for Effective-Subspace Newton Methods

Core definitions, Hessian symmetry/positivity properties, quadratic subproblem optimality,
well-posedness under subspace coercivity, and algorithm sequence specifications for Tran T. A.
Nghia, Nghia V. Vo, and Khoa V. H. Vu, *Nonsmooth Newton methods with effective subspaces for
polyhedral regularization* (`arXiv:2511.16514`).

## Main declarations

- **Effective subspace and parallel-subspace identities**: `effectiveSubspace`,
  `effectiveSubspace_def`, `sub_mem_effectiveSubspace`, `effectiveSubspace_eq_span_sub_of_mem`,
  `effectiveSubspace_eq_span_of_zero_mem`, `vectorSpan_eq_span_of_zero_mem`,
  `mem_vectorSpan_iff_exists_sub_of_convex_cone`.
- **Hessian linear operator**: `hessianOp`, `hessianOp_def`, `adjoint_hessianOp`,
  `inner_hessianOp_comm`, `inner_hessianOp_nonneg`.
- **Quadratic subproblem and linear system**: `newtonSubproblemObj`, `newtonSubproblemObj_def`,
  `newtonSubproblemObj_apply`, `IsEffectiveSubspaceNewtonDir`,
  `isEffectiveSubspaceNewtonDir_def`, `isEffectiveSubspaceNewtonDir_iff`,
  `isEffectiveSubspaceNewtonDir_iff_linearSystem`,
  `existsUnique_isEffectiveSubspaceNewtonDir_of_coercive`.
- **Coderivative Newton direction**: `IsCoderivativeNewtonDir`, `isCoderivativeNewtonDir_def`,
  `isCoderivativeNewtonDir_iff`.
- **Algorithm sequences and quadratic convergence**: `IsApproxStep`,
  `IsEffectiveSubspaceNewtonStep`, `IsEffectiveSubspaceNewtonSeq`, `istaPrimal`, `istaDual`,
  `istaDual_mem_subdifferential`, `IsIstaNewtonSeq`, `fistaExtrapolate`, `IsFistaNewtonSeq`,
  `fistaErrorSeq`, `fistaErrorSeq_nonneg`, `norm_sub_le_fistaErrorSeq`,
  `norm_sub_le_fistaErrorSeq_succ`, `ConvergesQuadraticallyWith`,
  `convergesQuadraticallyWith_of_rec`.

## Source correspondence

Read against `main.tex` (`arXiv:2511.16514`):

- Section 2, Eq. (4): `effectiveSubspace`, `sub_mem_effectiveSubspace`,
  `effectiveSubspace_eq_span_sub_of_mem`, `effectiveSubspace_eq_span_of_zero_mem`,
  `vectorSpan_eq_span_of_zero_mem`, `mem_vectorSpan_iff_exists_sub_of_convex_cone`.
- Section 2, Eq. (14): `ConvergesQuadraticallyWith`, `convergesQuadraticallyWith_of_rec`.
- Algorithm 2, Section 3, Eqs. (2)–(3): `IsApproxStep`, `IsCoderivativeNewtonDir`.
- Section 3, Eqs. (8)–(9): `newtonSubproblemObj`, `IsEffectiveSubspaceNewtonDir`,
  `isEffectiveSubspaceNewtonDir_iff_linearSystem`,
  `existsUnique_isEffectiveSubspaceNewtonDir_of_coercive`.
- Algorithm 1: `IsEffectiveSubspaceNewtonStep`, `IsEffectiveSubspaceNewtonSeq`.
- Algorithm 3: `istaPrimal`, `istaDual`, `istaDual_mem_subdifferential`, `IsIstaNewtonSeq`.
- Algorithm 4, Section 3, Eq. (42): `fistaExtrapolate`, `IsFistaNewtonSeq`,
  `fistaErrorSeq`, `fistaErrorSeq_nonneg`, `norm_sub_le_fistaErrorSeq`,
  `norm_sub_le_fistaErrorSeq_succ`.
-/

public section

namespace Papers.arxiv_2511_16514

open Filter Set Topology
open scoped InnerProductSpace NNReal

/-! ### 1. Effective Subspace and Parallel Subspace Identities -/

section EffectiveSubspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The *effective subspace* `par(∂g*(z))` of `g : H → EReal` at dual point `z : H`, defined as the
parallel subspace (`vectorSpan ℝ`) of the subdifferential of the Legendre–Fenchel conjugate `g*` at
`z`. -/
noncomputable def effectiveSubspace (g : H → EReal) (z : H) : Submodule ℝ H :=
  vectorSpan ℝ (TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z)

/-- Definitional unfolding of `effectiveSubspace`. -/
theorem effectiveSubspace_def (g : H → EReal) (z : H) :
    effectiveSubspace g z =
      vectorSpan ℝ (TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z) :=
  by rw [effectiveSubspace]

/-- Any difference `y - x` of two elements `x, y ∈ ∂g*(z)` lies in `effectiveSubspace g z`. -/
theorem sub_mem_effectiveSubspace {g : H → EReal} {z x y : H}
    (hx : x ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z)
    (hy : y ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z) :
    y - x ∈ effectiveSubspace g z :=
  vsub_mem_vectorSpan ℝ hy hx

/-- Anchoring the effective subspace at any base point `x ∈ ∂g*(z)` expresses it as
`Submodule.span ℝ ((fun y ↦ y - x) '' ∂g*(z))`. -/
theorem effectiveSubspace_eq_span_sub_of_mem {g : H → EReal} {z x : H}
    (hx : x ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z) :
    effectiveSubspace g z =
      Submodule.span ℝ ((fun y ↦ y - x) ''
        TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z) := by
  rw [effectiveSubspace_def, vectorSpan_eq_span_vsub_set_right ℝ hx]
  rfl

/-- Whenever `0 ∈ S`, the parallel subspace `vectorSpan ℝ S` coincides with the linear span
`Submodule.span ℝ S`. -/
theorem vectorSpan_eq_span_of_zero_mem {S : Set H} (h0 : (0 : H) ∈ S) :
    vectorSpan ℝ S = Submodule.span ℝ S := by
  rw [vectorSpan_eq_span_vsub_set_right ℝ h0]
  congr 1
  ext v
  simp

/-- Whenever `0 ∈ ∂g*(z)` (for instance when `∂g*(z)` is a cone), `effectiveSubspace g z` coincides
with `Submodule.span ℝ (∂g*(z))`. -/
theorem effectiveSubspace_eq_span_of_zero_mem {g : H → EReal} {z : H}
    (h0 : (0 : H) ∈ TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z) :
    effectiveSubspace g z =
      Submodule.span ℝ
        (TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) g) z) :=
  vectorSpan_eq_span_of_zero_mem h0

/-- For any convex cone `S : Set H` containing `0`, the parallel subspace `vectorSpan ℝ S` consists
precisely of differences `x - y` with `x, y ∈ S`. -/
theorem mem_vectorSpan_iff_exists_sub_of_convex_cone {S : Set H} (h0 : (0 : H) ∈ S)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S)
    (hsmul : ∀ (t : ℝ), 0 ≤ t → ∀ x ∈ S, t • x ∈ S) {v : H} :
    v ∈ vectorSpan ℝ S ↔ ∃ x ∈ S, ∃ y ∈ S, v = x - y := by
  constructor
  · intro hv
    let T : Submodule ℝ H :=
      { carrier := {w : H | ∃ x ∈ S, ∃ y ∈ S, w = x - y}
        zero_mem' := ⟨0, h0, 0, h0, (sub_self (0 : H)).symm⟩
        add_mem' := by
          rintro _ _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ ⟨x₂, hx₂, y₂, hy₂, rfl⟩
          exact ⟨x₁ + x₂, hadd x₁ hx₁ x₂ hx₂, y₁ + y₂, hadd y₁ hy₁ y₂ hy₂, by abel⟩
        smul_mem' := by
          rintro c _ ⟨x, hx, y, hy, rfl⟩
          rcases le_total 0 c with hc | hc
          · exact ⟨c • x, hsmul c hc x hx, c • y, hsmul c hc y hy, smul_sub c x y⟩
          · have hnc : 0 ≤ -c := neg_nonneg.2 hc
            refine ⟨(-c) • y, hsmul (-c) hnc y hy, (-c) • x, hsmul (-c) hnc x hx, ?_⟩
            rw [neg_smul, neg_smul, sub_neg_eq_add, add_comm, ← sub_eq_add_neg, smul_sub] }
    have hsub : vectorSpan ℝ S ≤ T := by
      rw [vectorSpan_eq_span_of_zero_mem h0, Submodule.span_le]
      intro x hx
      exact ⟨x, hx, 0, h0, (sub_zero x).symm⟩
    exact hsub hv
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact vsub_mem_vectorSpan ℝ hx hy

end EffectiveSubspace

/-! ### 2. Hessian Linear Operator -/

section HessianOp

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The Hessian linear operator `∇²f(y) : H →L[ℝ] H` of `f : H → ℝ` at `y`, defined as the Fréchet
derivative of `gradient f` at `y`. -/
noncomputable def hessianOp (f : H → ℝ) (y : H) : H →L[ℝ] H :=
  fderiv ℝ (gradient f) y

/-- Definitional unfolding of `hessianOp`. -/
theorem hessianOp_def (f : H → ℝ) (y : H) :
    hessianOp f y = fderiv ℝ (gradient f) y := by
  rw [hessianOp]

/-- For a `C²` function `f : H → ℝ` at `y`, the Hessian operator `hessianOp f y` is self-adjoint. -/
theorem adjoint_hessianOp {f : H → ℝ} {y : H} (hf : ContDiffAt ℝ 2 f y) :
    (hessianOp f y).adjoint = hessianOp f y :=
  VariationalAnalysis.adjoint_fderiv_gradient_eq_of_contDiffAt hf

/-- Symmetry of the Hessian bilinear form for a `C²` function `f : H → ℝ` at `y`. -/
theorem inner_hessianOp_comm {f : H → ℝ} {y : H} (hf : ContDiffAt ℝ 2 f y) (u v : H) :
    ⟪hessianOp f y u, v⟫_ℝ = ⟪u, hessianOp f y v⟫_ℝ := by
  rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_hessianOp hf]

private lemma inner_gradient_le_sub_of_convexOn {f : H → ℝ} {u : H}
    (hconv : ConvexOn ℝ Set.univ f) (hu : DifferentiableAt ℝ f u) (v : H) :
    ⟪gradient f u, v - u⟫_ℝ ≤ f v - f u := by
  have hline : HasDerivAt (fun t : ℝ ↦ f (u + t • (v - u))) ⟪gradient f u, v - u⟫_ℝ 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ u + t • (v - u)) (v - u) 0 := by
      simpa only [zero_add, one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const (v - u)).const_add u
    have hgrad : HasFDerivAt f (InnerProductSpace.toDual ℝ H (gradient f u))
        (u + (0 : ℝ) • (v - u)) := by
      simpa only [zero_smul, add_zero] using hasGradientAt_iff_hasFDerivAt.1 hu.hasGradientAt
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hgrad.comp_hasDerivAt 0 hl
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hline).mono_left
    (nhdsWithin_mono 0 (s := Ioi (0 : ℝ)) (t := {0}ᶜ) fun _ ht ↦ ne_of_gt ht)
  refine le_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  rw [slope_def_field]
  simp only [zero_smul, add_zero, sub_zero]
  rw [div_le_iff₀ ht.1]
  have hcomb : u + t • (v - u) = (1 - t) • u + t • v := by
    rw [smul_sub, sub_smul, one_smul]; abel
  have hineq :=
    hconv.2 (mem_univ u) (mem_univ v) (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
  rw [← hcomb, smul_eq_mul, smul_eq_mul] at hineq
  linarith

/-- For a globally convex function `f : H → ℝ` that is `C²` at `y`, the Hessian quadratic form
`⟪hessianOp f y w, w⟫_ℝ` is nonnegative in every direction `w : H`. -/
theorem inner_hessianOp_nonneg {f : H → ℝ} {y : H} (hconv : ConvexOn ℝ Set.univ f)
    (hf : ContDiffAt ℝ 2 f y) (w : H) : 0 ≤ ⟪hessianOp f y w, w⟫_ℝ := by
  have hy_diff : DifferentiableAt ℝ f y := (hf.of_le one_le_two).differentiableAt one_ne_zero
  have hgrad_c1 : ContDiffAt ℝ 1 (gradient f) y := by
    have hfd1 : ContDiffAt ℝ 1 (fderiv ℝ f) y := hf.fderiv_right (m := 1) (by norm_num)
    have hdual : ContDiffAt ℝ 1 (InnerProductSpace.toDual ℝ H).symm (fderiv ℝ f y) :=
      ((InnerProductSpace.toDual ℝ H).symm.contDiff.of_le le_top).contDiffAt
    exact ContDiffAt.comp y hdual hfd1
  have hgrad_diff : DifferentiableAt ℝ (gradient f) y := hgrad_c1.differentiableAt one_ne_zero
  have hcurve : HasDerivAt (fun t : ℝ ↦ gradient f (y + t • w)) (hessianOp f y w) 0 := by
    have hl : HasDerivAt (fun t : ℝ ↦ y + t • w) w 0 := by
      simpa only [zero_add, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add y
    have hfd : HasFDerivAt (gradient f) (hessianOp f y) (y + (0 : ℝ) • w) := by
      rw [hessianOp_def]
      simpa only [zero_smul, add_zero] using hgrad_diff.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hl
  have hslope_vec : Tendsto (slope (fun t : ℝ ↦ gradient f (y + t • w)) 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (hessianOp f y w)) :=
    (hasDerivAt_iff_tendsto_slope.1 hcurve).mono_left
      (nhdsWithin_mono 0 (s := Ioi (0 : ℝ)) (t := {0}ᶜ) fun _ ht ↦ ne_of_gt ht)
  have hslope_inner : Tendsto (fun t : ℝ ↦ ⟪slope (fun s : ℝ ↦ gradient f (y + s • w)) 0 t, w⟫_ℝ)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪hessianOp f y w, w⟫_ℝ) := by
    have h1 := ((innerSL ℝ w).continuous.tendsto (hessianOp f y w)).comp hslope_vec
    rw [innerSL_apply_apply, real_inner_comm] at h1
    exact h1.congr fun t ↦ by simp only [Function.comp_apply, innerSL_apply_apply, real_inner_comm]
  have hev_diff : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f z :=
    ((hf.of_le one_le_two).eventually (by decide)).mono fun _ hz ↦ hz.differentiableAt one_ne_zero
  have hcont_line : ContinuousAt (fun t : ℝ ↦ y + t • w) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hev_line : ∀ᶠ t in 𝓝[>] (0 : ℝ), DifferentiableAt ℝ f (y + t • w) :=
    nhdsWithin_le_nhds (hcont_line.eventually (by simpa only [zero_smul, add_zero] using hev_diff))
  refine ge_of_tendsto hslope_inner ?_
  filter_upwards [self_mem_nhdsWithin, hev_line] with t ht htdiff
  have h1 := inner_gradient_le_sub_of_convexOn hconv hy_diff (y + t • w)
  have h2 := inner_gradient_le_sub_of_convexOn hconv htdiff y
  rw [add_sub_cancel_left] at h1
  rw [sub_add_cancel_left, inner_neg_right] at h2
  have hmono : 0 ≤ ⟪gradient f (y + t • w) - gradient f y, t • w⟫_ℝ := by
    rw [inner_sub_left]; linarith
  rw [real_inner_smul_right] at hmono
  have hpos : 0 < t := ht
  have hdiv : 0 ≤ t⁻¹ * ⟪gradient f (y + t • w) - gradient f y, w⟫_ℝ :=
    mul_nonneg (inv_nonneg.2 hpos.le) (nonneg_of_mul_nonneg_right hmono hpos)
  simpa only [slope_def_module, sub_zero, zero_smul, add_zero, real_inner_smul_left] using hdiv

end HessianOp

/-! ### 3. Quadratic Subproblem and Effective-Subspace Linear System -/

section Subproblem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Objective functional `d ↦ (1 / 2) * ⟪∇²f(y) d, d⟫ - ⟪z + ∇f(y), d⟫` of the effective-subspace
Newton quadratic subproblem. -/
noncomputable def newtonSubproblemObj (f : H → ℝ) (y z d : H) : ℝ :=
  (1 / 2 : ℝ) * ⟪hessianOp f y d, d⟫_ℝ - ⟪z + gradient f y, d⟫_ℝ

/-- Definitional unfolding of `newtonSubproblemObj`. -/
theorem newtonSubproblemObj_def (f : H → ℝ) (y z : H) :
    newtonSubproblemObj f y z =
      fun d ↦ (1 / 2 : ℝ) * ⟪hessianOp f y d, d⟫_ℝ - ⟪z + gradient f y, d⟫_ℝ := by
  ext d; rw [newtonSubproblemObj]

/-- Pointwise evaluation of `newtonSubproblemObj`. -/
@[simp]
theorem newtonSubproblemObj_apply (f : H → ℝ) (y z d : H) :
    newtonSubproblemObj f y z d =
      (1 / 2 : ℝ) * ⟪hessianOp f y d, d⟫_ℝ - ⟪z + gradient f y, d⟫_ℝ := by
  rw [newtonSubproblemObj]

/-- Predicate stating that `d` is an effective-subspace Newton direction at `(y, z)`: `d` lies in
`effectiveSubspace g z` and minimizes `newtonSubproblemObj f y z` over `effectiveSubspace g z`. -/
def IsEffectiveSubspaceNewtonDir (f : H → ℝ) (g : H → EReal) (y z d : H) : Prop :=
  d ∈ effectiveSubspace g z ∧
    IsMinOn (newtonSubproblemObj f y z) (effectiveSubspace g z : Set H) d

/-- Definitional unfolding of `IsEffectiveSubspaceNewtonDir`. -/
theorem isEffectiveSubspaceNewtonDir_def (f : H → ℝ) (g : H → EReal) (y z d : H) :
    IsEffectiveSubspaceNewtonDir f g y z d =
      (d ∈ effectiveSubspace g z ∧
        IsMinOn (newtonSubproblemObj f y z) (effectiveSubspace g z : Set H) d) := by
  rw [IsEffectiveSubspaceNewtonDir]

/-- Equivalence characterization of `IsEffectiveSubspaceNewtonDir`. -/
@[simp]
theorem isEffectiveSubspaceNewtonDir_iff {f : H → ℝ} {g : H → EReal} {y z d : H} :
    IsEffectiveSubspaceNewtonDir f g y z d ↔
      d ∈ effectiveSubspace g z ∧
        IsMinOn (newtonSubproblemObj f y z) (effectiveSubspace g z : Set H) d := by
  rw [IsEffectiveSubspaceNewtonDir]

private lemma newtonSubproblemObj_add_smul_sub {f : H → ℝ} {y z d w : H}
    (hf : ContDiffAt ℝ 2 f y) (t : ℝ) :
    newtonSubproblemObj f y z (d + t • w) - newtonSubproblemObj f y z d =
      -t * ⟪-(hessianOp f y d) + z + gradient f y, w⟫_ℝ +
        (1 / 2 : ℝ) * t ^ 2 * ⟪hessianOp f y w, w⟫_ℝ := by
  simp only [newtonSubproblemObj_apply, map_add, map_smul, inner_add_left, inner_add_right,
    inner_neg_left, real_inner_smul_left, real_inner_smul_right]
  rw [inner_hessianOp_comm hf w d, real_inner_comm w (hessianOp f y d)]
  ring

/-- **First-order optimality equivalence for the quadratic subproblem**: when `f` is `C²` at `y`
and `hessianOp f y` is positive semidefinite on `L := effectiveSubspace g z`, a vector `d` solves
the quadratic subproblem on `L` if and only if `d ∈ L` and `-(∇²f(y) d) + z + ∇f(y) ∈ Lᗮ`. -/
theorem isEffectiveSubspaceNewtonDir_iff_linearSystem {f : H → ℝ} {g : H → EReal} {y z d : H}
    (hf : ContDiffAt ℝ 2 f y)
    (hpsd : ∀ w ∈ effectiveSubspace g z, 0 ≤ ⟪hessianOp f y w, w⟫_ℝ) :
    IsEffectiveSubspaceNewtonDir f g y z d ↔
      d ∈ effectiveSubspace g z ∧
        -(hessianOp f y d) + z + gradient f y ∈ (effectiveSubspace g z)ᗮ := by
  constructor
  · rintro ⟨hd, hmin⟩
    refine ⟨hd, (Submodule.mem_orthogonal _ _).2 fun w hw ↦ ?_⟩
    rw [real_inner_comm]
    by_contra hne
    set α : ℝ := ⟪-(hessianOp f y d) + z + gradient f y, w⟫_ℝ
    set β : ℝ := ⟪hessianOp f y w, w⟫_ℝ
    set c : ℝ := |β| + 1
    have hc_pos : 0 < c := by positivity
    have hmem : d + (α / c) • w ∈ (effectiveSubspace g z : Set H) :=
      (effectiveSubspace g z).add_mem hd ((effectiveSubspace g z).smul_mem (α / c) hw)
    have hge : 0 ≤ newtonSubproblemObj f y z (d + (α / c) • w) - newtonSubproblemObj f y z d :=
      sub_nonneg.2 (hmin hmem)
    rw [newtonSubproblemObj_add_smul_sub hf (α / c)] at hge
    have hfactor : -(α / c) * α + (1 / 2 : ℝ) * (α / c) ^ 2 * β =
        (α ^ 2 / c ^ 2) * ((1 / 2 : ℝ) * β - c) := by
      field_simp [hc_pos.ne']
      ring
    have hsq_pos : 0 < α ^ 2 / c ^ 2 := div_pos (sq_pos_of_ne_zero hne) (sq_pos_of_pos hc_pos)
    have hneg : (1 / 2 : ℝ) * β - c < 0 := by
      have hβ : β ≤ |β| := le_abs_self β
      have habs : 0 ≤ |β| := abs_nonneg β
      linarith
    have hlt : -(α / c) * α + (1 / 2 : ℝ) * (α / c) ^ 2 * β < 0 := by
      rw [hfactor]
      exact mul_neg_of_pos_of_neg hsq_pos hneg
    linarith
  · rintro ⟨hd, horth⟩
    refine ⟨hd, fun u hu ↦ ?_⟩
    have hw : u - d ∈ effectiveSubspace g z := (effectiveSubspace g z).sub_mem hu hd
    have hrew : u = d + (1 : ℝ) • (u - d) := by rw [one_smul, add_sub_cancel]
    have hdiff := newtonSubproblemObj_add_smul_sub (z := z) (d := d) (w := u - d) hf 1
    rw [← hrew] at hdiff
    have hinner0 : ⟪-(hessianOp f y d) + z + gradient f y, u - d⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).1 horth (u - d) hw
    have hnonneg : 0 ≤ ⟪hessianOp f y (u - d), u - d⟫_ℝ := hpsd (u - d) hw
    change newtonSubproblemObj f y z d ≤ newtonSubproblemObj f y z u
    linarith

end Subproblem

section SubproblemFiniteDim

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Existence and uniqueness of effective-subspace Newton directions**: in a finite-dimensional
inner product space, if `f` is `C²` at `y` and `hessianOp f y` is strictly coercive on
`effectiveSubspace g z` with modulus `κ > 0`, then the quadratic subproblem admits a unique
optimal direction `d`. -/
theorem existsUnique_isEffectiveSubspaceNewtonDir_of_coercive {f : H → ℝ} {g : H → EReal}
    {y z : H} {κ : ℝ} (hf : ContDiffAt ℝ 2 f y) (hκ : 0 < κ)
    (hcoerc : ∀ w ∈ effectiveSubspace g z, κ * ‖w‖ ^ 2 ≤ ⟪hessianOp f y w, w⟫_ℝ) :
    ∃! d : H, IsEffectiveSubspaceNewtonDir f g y z d := by
  let L : Submodule ℝ H := effectiveSubspace g z
  have hpsd : ∀ w ∈ L, 0 ≤ ⟪hessianOp f y w, w⟫_ℝ := fun w hw ↦
    (mul_nonneg hκ.le (sq_nonneg ‖w‖)).trans (hcoerc w hw)
  let A : L →ₗ[ℝ] L :=
    (L.orthogonalProjectionOnto.comp ((hessianOp f y).comp L.subtypeL)).toLinearMap
  have hA_inner (w : L) : ⟪(A w : H), (w : H)⟫_ℝ = ⟪hessianOp f y w, (w : H)⟫_ℝ := by
    have h0 := Submodule.starProjection_inner_eq_zero (K := L) (hessianOp f y w) w w.2
    rw [inner_sub_left] at h0
    have hproj : (A w : H) = L.starProjection (hessianOp f y w) := rfl
    rw [hproj]
    linarith
  have hA_inj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have hinner0 : ⟪hessianOp f y w, (w : H)⟫_ℝ = 0 := by
      rw [← hA_inner w, hw, Submodule.coe_zero, inner_zero_left]
    have hle : κ * ‖(w : H)‖ ^ 2 ≤ 0 := hinner0 ▸ hcoerc w w.2
    have hnorm0 : ‖(w : H)‖ = 0 := by
      have hsq_le : ‖(w : H)‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hκ
      exact sq_eq_zero_iff.1 (le_antisymm hsq_le (sq_nonneg _))
    exact Subtype.ext (norm_eq_zero.1 hnorm0)
  have hA_surj : Function.Surjective A := LinearMap.surjective_of_injective hA_inj
  obtain ⟨d₀, hd₀⟩ := hA_surj (L.orthogonalProjectionOnto (z + gradient f y))
  have hd₀_orth : -(hessianOp f y d₀) + z + gradient f y ∈ Lᗮ := by
    have hproj_eq : L.starProjection (hessianOp f y d₀) = L.starProjection (z + gradient f y) := by
      have hval : (A d₀ : H) = L.starProjection (z + gradient f y) := by
        simpa only [Submodule.coe_orthogonalProjectionOnto_apply] using congrArg Subtype.val hd₀
      exact hval
    have hproj_zero : L.starProjection (-(hessianOp f y d₀) + z + gradient f y) = 0 := by
      rw [add_assoc, map_add, map_neg, hproj_eq, neg_add_cancel]
    have hmem := Submodule.sub_starProjection_mem_orthogonal (K := L)
      (-(hessianOp f y d₀) + z + gradient f y)
    rwa [hproj_zero, sub_zero] at hmem
  refine ⟨d₀, (isEffectiveSubspaceNewtonDir_iff_linearSystem hf hpsd).2 ⟨d₀.2, hd₀_orth⟩, ?_⟩
  intro d hd
  obtain ⟨hdL, hd_orth⟩ := (isEffectiveSubspaceNewtonDir_iff_linearSystem hf hpsd).1 hd
  have huL : d - d₀ ∈ L := L.sub_mem hdL d₀.2
  have hu_orth : -(hessianOp f y (d - d₀)) ∈ Lᗮ := by
    have hsub : (-(hessianOp f y d) + z + gradient f y) -
        (-(hessianOp f y d₀) + z + gradient f y) ∈ Lᗮ := Lᗮ.sub_mem hd_orth hd₀_orth
    have heq : (-(hessianOp f y d) + z + gradient f y) -
        (-(hessianOp f y d₀) + z + gradient f y) = -(hessianOp f y (d - d₀)) := by
      rw [map_sub]; abel
    rwa [heq] at hsub
  have hinner0 : ⟪hessianOp f y (d - d₀), d - d₀⟫_ℝ = 0 := by
    have h0 := (Submodule.mem_orthogonal _ _).1 hu_orth (d - d₀) huL
    rw [inner_neg_right, neg_eq_zero, real_inner_comm] at h0
    exact h0
  have hle : κ * ‖d - d₀‖ ^ 2 ≤ 0 := hinner0 ▸ hcoerc (d - d₀) huL
  have hnorm0 : ‖d - d₀‖ = 0 :=
    sq_eq_zero_iff.1 (le_antisymm (nonpos_of_mul_nonpos_right hle hκ) (sq_nonneg _))
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)

end SubproblemFiniteDim

/-! ### 4. Coderivative Newton Direction -/

section CoderivativeNewton

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Predicate stating that `d` satisfies the coderivative-based nonsmooth Newton inclusion
`-(∇²f(y) d) + z + ∇f(y) ∈ ∂²g(y | z)(d)`. -/
def IsCoderivativeNewtonDir (f : H → ℝ) (g : H → EReal) (y z d : H) : Prop :=
  -(hessianOp f y d) + z + gradient f y ∈ VariationalAnalysis.innerSecondOrderSubdiff g y z d

/-- Definitional unfolding of `IsCoderivativeNewtonDir`. -/
theorem isCoderivativeNewtonDir_def (f : H → ℝ) (g : H → EReal) (y z d : H) :
    IsCoderivativeNewtonDir f g y z d =
      (-(hessianOp f y d) + z + gradient f y ∈
        VariationalAnalysis.innerSecondOrderSubdiff g y z d) := by
  rw [IsCoderivativeNewtonDir]

/-- Equivalence characterization of `IsCoderivativeNewtonDir`. -/
@[simp]
theorem isCoderivativeNewtonDir_iff {f : H → ℝ} {g : H → EReal} {y z d : H} :
    IsCoderivativeNewtonDir f g y z d ↔
      -(hessianOp f y d) + z + gradient f y ∈
        VariationalAnalysis.innerSecondOrderSubdiff g y z d :=
  Iff.rfl

end CoderivativeNewton

/-! ### 5. Algorithm Sequences and Quadratic Convergence -/

section AlgorithmDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Approximation-step condition: `(y, z) ∈ gph ∂g` satisfies the linear error bound
`‖z - (-∇f(xBar))‖ + ‖y - xBar‖ ≤ η * ‖x - xBar‖`. -/
def IsApproxStep (f : H → ℝ) (g : H → EReal) (xBar : H) (η : ℝ) (x y z : H) : Prop :=
  z ∈ TauCeti.subdifferential (innerₗ H) g y ∧
    ‖z - (-gradient f xBar)‖ + ‖y - xBar‖ ≤ η * ‖x - xBar‖

/-- Definitional unfolding of `IsApproxStep`. -/
theorem isApproxStep_def (f : H → ℝ) (g : H → EReal) (xBar : H) (η : ℝ) (x y z : H) :
    IsApproxStep f g xBar η x y z =
      (z ∈ TauCeti.subdifferential (innerₗ H) g y ∧
        ‖z - (-gradient f xBar)‖ + ‖y - xBar‖ ≤ η * ‖x - xBar‖) := by
  rw [IsApproxStep]

/-- Equivalence characterization of `IsApproxStep`. -/
@[simp]
theorem isApproxStep_iff {f : H → ℝ} {g : H → EReal} {xBar : H} {η : ℝ} {x y z : H} :
    IsApproxStep f g xBar η x y z ↔
      z ∈ TauCeti.subdifferential (innerₗ H) g y ∧
        ‖z - (-gradient f xBar)‖ + ‖y - xBar‖ ≤ η * ‖x - xBar‖ :=
  Iff.rfl

/-- One effective-subspace Newton update `xNext = y - d`, where `d` solves the quadratic subproblem
on `effectiveSubspace g z`. -/
def IsEffectiveSubspaceNewtonStep (f : H → ℝ) (g : H → EReal) (y z xNext : H) : Prop :=
  ∃ d : H, IsEffectiveSubspaceNewtonDir f g y z d ∧ xNext = y - d

/-- Definitional unfolding of `IsEffectiveSubspaceNewtonStep`. -/
theorem isEffectiveSubspaceNewtonStep_def (f : H → ℝ) (g : H → EReal) (y z xNext : H) :
    IsEffectiveSubspaceNewtonStep f g y z xNext =
      (∃ d : H, IsEffectiveSubspaceNewtonDir f g y z d ∧ xNext = y - d) := by
  rw [IsEffectiveSubspaceNewtonStep]

/-- Equivalence characterization of `IsEffectiveSubspaceNewtonStep`. -/
@[simp]
theorem isEffectiveSubspaceNewtonStep_iff {f : H → ℝ} {g : H → EReal} {y z xNext : H} :
    IsEffectiveSubspaceNewtonStep f g y z xNext ↔
      ∃ d : H, IsEffectiveSubspaceNewtonDir f g y z d ∧ xNext = y - d :=
  Iff.rfl

/-- Sequence specification for the Newton method with effective subspaces: at every iteration `k`,
`(y k, z k)` satisfies the approximation-step condition relative to `x k`, and `x (k + 1)` is an
effective-subspace Newton step from `(y k, z k)`. -/
def IsEffectiveSubspaceNewtonSeq (f : H → ℝ) (g : H → EReal) (xBar : H) (η : ℝ)
    (x y z : ℕ → H) : Prop :=
  ∀ k : ℕ, IsApproxStep f g xBar η (x k) (y k) (z k) ∧
    IsEffectiveSubspaceNewtonStep f g (y k) (z k) (x (k + 1))

/-- Definitional unfolding of `IsEffectiveSubspaceNewtonSeq`. -/
theorem isEffectiveSubspaceNewtonSeq_def (f : H → ℝ) (g : H → EReal) (xBar : H) (η : ℝ)
    (x y z : ℕ → H) :
    IsEffectiveSubspaceNewtonSeq f g xBar η x y z =
      (∀ k : ℕ, IsApproxStep f g xBar η (x k) (y k) (z k) ∧
        IsEffectiveSubspaceNewtonStep f g (y k) (z k) (x (k + 1))) := by
  rw [IsEffectiveSubspaceNewtonSeq]

/-- Equivalence characterization of `IsEffectiveSubspaceNewtonSeq`. -/
@[simp]
theorem isEffectiveSubspaceNewtonSeq_iff {f : H → ℝ} {g : H → EReal} {xBar : H} {η : ℝ}
    {x y z : ℕ → H} :
    IsEffectiveSubspaceNewtonSeq f g xBar η x y z ↔
      ∀ k : ℕ, IsApproxStep f g xBar η (x k) (y k) (z k) ∧
        IsEffectiveSubspaceNewtonStep f g (y k) (z k) (x (k + 1)) :=
  Iff.rfl

/-- Primal ISTA (proximal gradient) iterate `y = prox_{α g}(x - α ∇f(x))`. -/
noncomputable def istaPrimal (f : H → ℝ) (g : H → EReal) (α : ℝ≥0) (x : H) : H :=
  TauCeti.proximalMap g α (x - (α : ℝ) • gradient f x)

/-- Definitional unfolding of `istaPrimal`. -/
theorem istaPrimal_def (f : H → ℝ) (g : H → EReal) (α : ℝ≥0) :
    istaPrimal f g α = fun x ↦ TauCeti.proximalMap g α (x - (α : ℝ) • gradient f x) := by
  ext x; rw [istaPrimal]

/-- Pointwise evaluation of `istaPrimal`. -/
@[simp]
theorem istaPrimal_apply (f : H → ℝ) (g : H → EReal) (α : ℝ≥0) (x : H) :
    istaPrimal f g α x = TauCeti.proximalMap g α (x - (α : ℝ) • gradient f x) := by
  rw [istaPrimal]

/-- Dual ISTA subgradient iterate `z = α⁻¹ • (x - y) - ∇f(x)` associated with
`y = istaPrimal f g α x`. -/
noncomputable def istaDual (f : H → ℝ) (g : H → EReal) (α : ℝ≥0) (x : H) : H :=
  (α : ℝ)⁻¹ • (x - istaPrimal f g α x) - gradient f x

/-- Definitional unfolding of `istaDual`. -/
theorem istaDual_def (f : H → ℝ) (g : H → EReal) (α : ℝ≥0) :
    istaDual f g α = fun x ↦ (α : ℝ)⁻¹ • (x - istaPrimal f g α x) - gradient f x := by
  ext x; rw [istaDual]

/-- Pointwise evaluation of `istaDual`. -/
@[simp]
theorem istaDual_apply (f : H → ℝ) (g : H → EReal) (α : ℝ≥0) (x : H) :
    istaDual f g α x = (α : ℝ)⁻¹ • (x - istaPrimal f g α x) - gradient f x := by
  rw [istaDual]

/-- For a proper, lower semicontinuous, convex function `g : H → EReal` and step size `0 < α`, the
dual ISTA iterate `istaDual f g α x` belongs to `∂g(istaPrimal f g α x)`. -/
theorem istaDual_mem_subdifferential {f : H → ℝ} {g : H → EReal} {α : ℝ≥0}
    (hg : TauCeti.IsProper g) (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous g) (hα : 0 < α) (x : H) :
    istaDual f g α x ∈ TauCeti.subdifferential (innerₗ H) g (istaPrimal f g α x) := by
  have hmem := TauCeti.smul_sub_proximalMap_mem_subdifferential hg hconv hlsc hα
    (x - (α : ℝ) • gradient f x)
  have hα_ne : (α : ℝ) ≠ 0 := (NNReal.coe_pos.2 hα).ne'
  have heq : (α : ℝ)⁻¹ • ((x - (α : ℝ) • gradient f x) - istaPrimal f g α x) =
      istaDual f g α x := by
    rw [istaDual_apply, sub_right_comm, smul_sub, smul_smul, inv_mul_cancel₀ hα_ne, one_smul]
  rw [istaPrimal_apply] at heq ⊢
  rwa [heq] at hmem

/-- Sequence specification for the ISTA-Newton method with effective subspaces. -/
def IsIstaNewtonSeq (f : H → ℝ) (g : H → EReal) (α : ℝ≥0) (x : ℕ → H) : Prop :=
  ∀ k : ℕ, IsEffectiveSubspaceNewtonStep f g
    (istaPrimal f g α (x k)) (istaDual f g α (x k)) (x (k + 1))

/-- Definitional unfolding of `IsIstaNewtonSeq`. -/
theorem isIstaNewtonSeq_def (f : H → ℝ) (g : H → EReal) (α : ℝ≥0) (x : ℕ → H) :
    IsIstaNewtonSeq f g α x =
      (∀ k : ℕ, IsEffectiveSubspaceNewtonStep f g
        (istaPrimal f g α (x k)) (istaDual f g α (x k)) (x (k + 1))) := by
  rw [IsIstaNewtonSeq]

/-- Equivalence characterization of `IsIstaNewtonSeq`. -/
@[simp]
theorem isIstaNewtonSeq_iff {f : H → ℝ} {g : H → EReal} {α : ℝ≥0} {x : ℕ → H} :
    IsIstaNewtonSeq f g α x ↔
      ∀ k : ℕ, IsEffectiveSubspaceNewtonStep f g
        (istaPrimal f g α (x k)) (istaDual f g α (x k)) (x (k + 1)) :=
  Iff.rfl

/-- Extrapolated FISTA point `u_k = x_k + β_k (x_k - x_{k-1})` with initialization `x_{-1} = x_0`,
so `u_0 = x_0` and `u_{k+1} = x_{k+1} + β_{k+1} • (x_{k+1} - x_k)`. -/
def fistaExtrapolate (β : ℕ → ℝ) (x : ℕ → H) (k : ℕ) : H :=
  match k with
  | 0 => x 0
  | k + 1 => x (k + 1) + β (k + 1) • (x (k + 1) - x k)

omit [CompleteSpace H] in
/-- Evaluation of `fistaExtrapolate` at index `0`. -/
@[simp]
theorem fistaExtrapolate_zero (β : ℕ → ℝ) (x : ℕ → H) :
    fistaExtrapolate β x 0 = x 0 := by
  rw [fistaExtrapolate]

omit [CompleteSpace H] in
/-- Evaluation of `fistaExtrapolate` at a successor index `k + 1`. -/
@[simp]
theorem fistaExtrapolate_succ (β : ℕ → ℝ) (x : ℕ → H) (k : ℕ) :
    fistaExtrapolate β x (k + 1) = x (k + 1) + β (k + 1) • (x (k + 1) - x k) := by
  rw [fistaExtrapolate]

/-- Sequence specification for the FISTA-Newton method with effective subspaces. -/
def IsFistaNewtonSeq (f : H → ℝ) (g : H → EReal) (α : ℝ≥0) (β : ℕ → ℝ) (x : ℕ → H) : Prop :=
  ∀ k : ℕ, IsEffectiveSubspaceNewtonStep f g
    (istaPrimal f g α (fistaExtrapolate β x k))
    (istaDual f g α (fistaExtrapolate β x k)) (x (k + 1))

/-- Definitional unfolding of `IsFistaNewtonSeq`. -/
theorem isFistaNewtonSeq_def (f : H → ℝ) (g : H → EReal) (α : ℝ≥0) (β : ℕ → ℝ) (x : ℕ → H) :
    IsFistaNewtonSeq f g α β x =
      (∀ k : ℕ, IsEffectiveSubspaceNewtonStep f g
        (istaPrimal f g α (fistaExtrapolate β x k))
        (istaDual f g α (fistaExtrapolate β x k)) (x (k + 1))) := by
  rw [IsFistaNewtonSeq]

/-- Equivalence characterization of `IsFistaNewtonSeq`. -/
@[simp]
theorem isFistaNewtonSeq_iff {f : H → ℝ} {g : H → EReal} {α : ℝ≥0} {β : ℕ → ℝ} {x : ℕ → H} :
    IsFistaNewtonSeq f g α β x ↔
      ∀ k : ℕ, IsEffectiveSubspaceNewtonStep f g
        (istaPrimal f g α (fistaExtrapolate β x k))
        (istaDual f g α (fistaExtrapolate β x k)) (x (k + 1)) :=
  Iff.rfl

end AlgorithmDefs

section Convergence

variable {H : Type*} [NormedAddCommGroup H]

/-- Two-step FISTA error sequence `p_k = max ‖x_k - xBar‖ ‖x_{k-1} - xBar‖` with `x_{-1} = x_0`,
so `p_0 = ‖x_0 - xBar‖` and `p_{k+1} = max ‖x_{k+1} - xBar‖ ‖x_k - xBar‖`. -/
def fistaErrorSeq (x : ℕ → H) (xBar : H) (k : ℕ) : ℝ :=
  match k with
  | 0 => ‖x 0 - xBar‖
  | k + 1 => max ‖x (k + 1) - xBar‖ ‖x k - xBar‖

/-- Evaluation of `fistaErrorSeq` at index `0`. -/
@[simp]
theorem fistaErrorSeq_zero (x : ℕ → H) (xBar : H) :
    fistaErrorSeq x xBar 0 = ‖x 0 - xBar‖ := by
  rw [fistaErrorSeq]

/-- Evaluation of `fistaErrorSeq` at a successor index `k + 1`. -/
@[simp]
theorem fistaErrorSeq_succ (x : ℕ → H) (xBar : H) (k : ℕ) :
    fistaErrorSeq x xBar (k + 1) = max ‖x (k + 1) - xBar‖ ‖x k - xBar‖ := by
  rw [fistaErrorSeq]

/-- Every term of `fistaErrorSeq` is nonnegative. -/
theorem fistaErrorSeq_nonneg (x : ℕ → H) (xBar : H) (k : ℕ) :
    0 ≤ fistaErrorSeq x xBar k := by
  cases k with
  | zero => exact norm_nonneg _
  | succ k => exact le_max_of_le_left (norm_nonneg _)

/-- The current iterate error `‖x k - xBar‖` is bounded above by `fistaErrorSeq x xBar k`. -/
theorem norm_sub_le_fistaErrorSeq (x : ℕ → H) (xBar : H) (k : ℕ) :
    ‖x k - xBar‖ ≤ fistaErrorSeq x xBar k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_max_left _ _

/-- The previous iterate error `‖x k - xBar‖` is bounded above by `fistaErrorSeq x xBar (k + 1)`. -/
theorem norm_sub_le_fistaErrorSeq_succ (x : ℕ → H) (xBar : H) (k : ℕ) :
    ‖x k - xBar‖ ≤ fistaErrorSeq x xBar (k + 1) :=
  le_max_right _ _

/-- Quadratic convergence of `x : ℕ → H` to `xBar : H` with modulus `C > 0`: `x k → xBar` and
`‖x (k + 1) - xBar‖ ≤ C * ‖x k - xBar‖ ^ 2` for all `k`. -/
def ConvergesQuadraticallyWith (x : ℕ → H) (xBar : H) (C : ℝ) : Prop :=
  0 < C ∧ Filter.Tendsto x Filter.atTop (nhds xBar) ∧
    ∀ k : ℕ, ‖x (k + 1) - xBar‖ ≤ C * ‖x k - xBar‖ ^ 2

/-- Definitional unfolding of `ConvergesQuadraticallyWith`. -/
theorem convergesQuadraticallyWith_def (x : ℕ → H) (xBar : H) (C : ℝ) :
    ConvergesQuadraticallyWith x xBar C =
      (0 < C ∧ Filter.Tendsto x Filter.atTop (nhds xBar) ∧
        ∀ k : ℕ, ‖x (k + 1) - xBar‖ ≤ C * ‖x k - xBar‖ ^ 2) := by
  rw [ConvergesQuadraticallyWith]

/-- Equivalence characterization of `ConvergesQuadraticallyWith`. -/
@[simp]
theorem convergesQuadraticallyWith_iff {x : ℕ → H} {xBar : H} {C : ℝ} :
    ConvergesQuadraticallyWith x xBar C ↔
      0 < C ∧ Filter.Tendsto x Filter.atTop (nhds xBar) ∧
        ∀ k : ℕ, ‖x (k + 1) - xBar‖ ≤ C * ‖x k - xBar‖ ^ 2 :=
  Iff.rfl

/-- Any sequence satisfying `‖x (k + 1) - xBar‖ ≤ C * ‖x k - xBar‖ ^ 2` with `0 < C` and
initial contraction `C * ‖x 0 - xBar‖ < 1` converges quadratically to `xBar`. -/
theorem convergesQuadraticallyWith_of_rec {x : ℕ → H} {xBar : H} {C : ℝ} (hC : 0 < C)
    (h0 : C * ‖x 0 - xBar‖ < 1) (hrec : ∀ k : ℕ, ‖x (k + 1) - xBar‖ ≤ C * ‖x k - xBar‖ ^ 2) :
    ConvergesQuadraticallyWith x xBar C := by
  refine ⟨hC, ?_, hrec⟩
  set q : ℝ := C * ‖x 0 - xBar‖
  have hq0 : 0 ≤ q := mul_nonneg hC.le (norm_nonneg _)
  have hbound : ∀ k : ℕ, C * ‖x k - xBar‖ ≤ q ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp [q]
    | succ k ih =>
      have h1 : C * ‖x (k + 1) - xBar‖ ≤ (C * ‖x k - xBar‖) ^ 2 := by
        calc
          C * ‖x (k + 1) - xBar‖ ≤ C * (C * ‖x k - xBar‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hrec k) hC.le
          _ = (C * ‖x k - xBar‖) ^ 2 := by ring
      have h2 : (C * ‖x k - xBar‖) ^ 2 ≤ (q ^ (k + 1)) ^ 2 := by
        have hnn : 0 ≤ C * ‖x k - xBar‖ := mul_nonneg hC.le (norm_nonneg _)
        exact pow_le_pow_left₀ hnn ih 2
      have h3 : (q ^ (k + 1)) ^ 2 ≤ q ^ (k + 2) := by
        have hqpow : q ^ (k + 1) ≤ q := by
          simpa only [pow_one] using
            pow_le_pow_of_le_one hq0 h0.le (Nat.succ_le_succ (Nat.zero_le k))
        calc
          (q ^ (k + 1)) ^ 2 = q ^ (k + 1) * q ^ (k + 1) := sq _
          _ ≤ q ^ (k + 1) * q := mul_le_mul_of_nonneg_left hqpow (pow_nonneg hq0 _)
          _ = q ^ (k + 2) := (pow_succ q (k + 1)).symm
      exact h1.trans (h2.trans h3)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hupper : Tendsto (fun k : ℕ ↦ C⁻¹ * q ^ (k + 1)) atTop (𝓝 0) := by
    have hq_tendsto : Tendsto (fun k : ℕ ↦ q ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 h0).comp (tendsto_add_atTop_nat 1)
    simpa only [mul_zero] using hq_tendsto.const_mul C⁻¹
  refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hupper
  have hle := mul_le_mul_of_nonneg_left (hbound k) (inv_nonneg.2 hC.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at hle

end Convergence

end Papers.arxiv_2511_16514

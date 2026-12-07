module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Burman, Peter Hansbo, Mats G. Larson,
   "Hybridized Augmented Lagrangian Methods for Contact Problems", arXiv:2501.16882 (v1),
   https://arxiv.org/abs/2501.16882. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.SimplicialTrace
public import Papers.arxiv_2501_16882.ConformingElasticity

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.Basic

/-!
# Simplicial Trace Bounds, Contact-Patch Decomposition, and Optimal Convergence Rates

This module formalizes Remark 3.1 of Section 3.2 of Burman, Hansbo, and Larson,
*Hybridized Augmented Lagrangian Methods for Contact Problems* (`arXiv:2501.16882v1`), on genuine
`d`-dimensional conforming, shape-regular, quasi-uniform simplicial meshes in Lean with standard
axioms:

1. **Continuous simplicial `H¹(T)` trace bound**: `simplexFace_continuous_trace_bound` proves
   `∫_{∂T_i} p^2 dμHE[d-1] ≤ σ * ((d + 1) * diam(T)⁻¹ * ∫_T p^2 + diam(T) * ∫_T ‖∇p‖^2)`
   for every `p ∈ C^1(ℝ^d; ℝ)` on any `σ`-shape-regular `d`-simplex `T`.
2. **Genuine contact-patch Sobolev seminorms and trace bounds**:
   `contactPatchSimplices`, `contactPatchL2Sq`, `contactPatchGradSq`, `contactPatchHessSq`, and
   `conformingCellError` model the contact element patch `\mathcal{T}_h(\partial\Omega_{i,C})` and
   elementwise `C^2` interpolation error `u_i - v_{h,i}`; `contactPatch_normalJump_trace_le`,
   `contactPatch_normalStress_trace_le`, and `contact_patch_trace_bound` invoke
   `simplexFace_continuous_trace_bound` directly on every contact facet `b ∈ Γ_C` to bound the
   boundary terms `γ₀⁻¹ * ‖σ_n(θ_i)‖_{H_h^{-1/2}}^2 + γ₀ * ‖[θ_n]_i‖_{H_h^{1/2}}^2` by bulk
   Lebesgue integrals of `‖θ_i‖^2`, `‖∇θ_i‖^2`, and `‖∇²θ_i‖^2` over `contactPatchSimplices` plus
   hybrid `L^2` jump terms.
3. **Optimal convergence rates from bulk interpolation bounds**:
   `optimal_convergence_rate_case1` and `optimal_convergence_rate_case2` combine
   `best_approximation_estimate` with `contact_patch_trace_bound` to derive the Case 1
   (`O(∑_i h_0^{2 p_0 + 1} (h_0 / h_i) + ∑_i h_i^{2 p_i})`) and Case 2
   (`O(h_0^{2(p_0 + 1 - s_0)} + ∑_i h_0^{2 p_0 + 1} (h_0 / h_i) + ∑_i h_i^{2 p_i})`) energy error
   rates directly from bulk elementwise interpolation error bounds (eq. (19)).

## Main declarations

* `Papers.arxiv_2501_16882.simplexFace_continuous_trace_bound`
* `Papers.arxiv_2501_16882.contactPatchSimplices`
* `Papers.arxiv_2501_16882.contactPatchL2Sq`, `Papers.arxiv_2501_16882.contactPatchGradSq`,
  `Papers.arxiv_2501_16882.contactPatchHessSq`
* `Papers.arxiv_2501_16882.conformingCellError`,
  `Papers.arxiv_2501_16882.contDiff_conformingCellError`
* `Papers.arxiv_2501_16882.contactPatch_normalJump_trace_le`,
  `Papers.arxiv_2501_16882.contactPatch_normalStress_trace_le`,
  `Papers.arxiv_2501_16882.contactPatchTraceConst`,
  `Papers.arxiv_2501_16882.contact_patch_trace_bound`
* `Papers.arxiv_2501_16882.convergenceRateConstCase1`,
  `Papers.arxiv_2501_16882.optimal_convergence_rate_case1`,
  `Papers.arxiv_2501_16882.convergenceRateConstCase2`,
  `Papers.arxiv_2501_16882.optimal_convergence_rate_case2`

## Source correspondence

Corresponds to `contact-hybrid-arXiv.tex` (`arXiv:2501.16882v1`):
* Section 2.2 (eq. (19), lines 213--216) and Section 3.2, Remark 3.1 (lines 589--640):
  `simplexFace_continuous_trace_bound`, `contactPatchSimplices`, `contactPatchL2Sq`,
  `contactPatchGradSq`, `contactPatchHessSq`, `conformingCellError`,
  `contactPatch_normalJump_trace_le`, `contactPatch_normalStress_trace_le`,
  `contactPatchTraceConst`, `contact_patch_trace_bound`,
  `convergenceRateConstCase1`, `optimal_convergence_rate_case1`,
  `convergenceRateConstCase2`, `optimal_convergence_rate_case2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_16882

open Filter Function MeasureTheory Metric Set Submodule WithLp
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix NNReal Topology

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)
local notation "MeshSimplex[" d "]" => Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d

/-! ### 1. Continuous Simplicial `H¹(T)` Trace Inequality -/

section SimplicialContinuousTrace

variable {d : ℕ} [NeZero d]

/-- Elementwise continuous `H¹(T)` trace bound on any `d`-simplex `T` via `simplexAltitude` and
the simplicial radial identity: for `p ∈ C^1(ℝ^d; ℝ)` and `σ`-shape regularity `diam(T) ≤ σ * ρ_T`,
`∫_{∂T_i} p^2 dμHE[d-1] ≤ σ * ((d + 1) * diam(T)⁻¹ * ∫_T p^2 + diam(T) * ∫_T ‖∇p‖^2)`. -/
theorem simplexFace_continuous_trace_bound
    {T : MeshSimplex[d]} {σ : ℝ} (hσ : FiniteElement.IsShapeRegularSimplex T σ)
    (i : Fin (d + 1)) {p : Euc[d] → ℝ} (hp : ContDiff ℝ 1 p) :
    ∫ x in FiniteElement.simplexFace T i, (p x) ^ 2 ∂μHE[d - 1] ≤
      σ * ((d + 1 : ℝ) * (Metric.diam T.closedInterior)⁻¹ *
          (∫ x in T.closedInterior, (p x) ^ 2) +
        Metric.diam T.closedInterior * ∫ x in T.closedInterior, ‖gradient p x‖ ^ 2) := by
  have hrad := FiniteElement.simplexAltitude_mul_setIntegral_simplexFace_sq T i hp
  have halt_pos : 0 < FiniteElement.simplexAltitude T i := FiniteElement.simplexAltitude_pos T i
  have hdiam_pos : 0 < Metric.diam T.closedInterior := FiniteElement.diam_closedInterior_pos T
  have hdiam_le : Metric.diam T.closedInterior ≤ σ * FiniteElement.simplexAltitude T i :=
    FiniteElement.diam_le_mul_simplexAltitude_of_isShapeRegularSimplex hσ i
  have hinv_alt :
      (FiniteElement.simplexAltitude T i)⁻¹ ≤ σ * (Metric.diam T.closedInterior)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ halt_pos]
    calc
      (1 : ℝ) = Metric.diam T.closedInterior * (Metric.diam T.closedInterior)⁻¹ :=
        (mul_inv_cancel₀ hdiam_pos.ne').symm
      _ ≤ (σ * FiniteElement.simplexAltitude T i) * (Metric.diam T.closedInterior)⁻¹ :=
          mul_le_mul_of_nonneg_right hdiam_le (inv_nonneg.mpr hdiam_pos.le)
      _ = σ * (Metric.diam T.closedInterior)⁻¹ * FiniteElement.simplexAltitude T i := by ring
  have hpt : ∀ x ∈ T.closedInterior,
      (d : ℝ) * (p x) ^ 2 + 2 * p x * fderiv ℝ p x (x - T.points i) ≤
        ((d : ℝ) + 1) * (p x) ^ 2 + Metric.diam T.closedInterior ^ 2 * ‖gradient p x‖ ^ 2 := by
    intro x hx
    have hdist : ‖x - T.points i‖ ≤ Metric.diam T.closedInterior := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem (FiniteElement.isBounded_closedInterior T) hx
        (T.point_mem_closedInterior i)
    have hfd_le : |fderiv ℝ p x (x - T.points i)| ≤
        Metric.diam T.closedInterior * ‖gradient p x‖ := by
      rw [← inner_gradient_left]
      calc
        |⟪gradient p x, x - T.points i⟫_ℝ| ≤ ‖gradient p x‖ * ‖x - T.points i‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ ‖gradient p x‖ * Metric.diam T.closedInterior :=
            mul_le_mul_of_nonneg_left hdist (norm_nonneg _)
        _ = Metric.diam T.closedInterior * ‖gradient p x‖ := by ring
    have hfd_sq : (fderiv ℝ p x (x - T.points i)) ^ 2 ≤
        Metric.diam T.closedInterior ^ 2 * ‖gradient p x‖ ^ 2 := by
      have h1 : |fderiv ℝ p x (x - T.points i)| ^ 2 ≤
          (Metric.diam T.closedInterior * ‖gradient p x‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hfd_le 2
      simpa [sq_abs, mul_pow] using h1
    have hquad : 2 * p x * fderiv ℝ p x (x - T.points i) ≤
        (p x) ^ 2 + (fderiv ℝ p x (x - T.points i)) ^ 2 := by
      nlinarith [sq_nonneg (p x - fderiv ℝ p x (x - T.points i))]
    linarith [hquad, hfd_sq]
  have hcont_p : Continuous p := hp.continuous
  have hcont_fd : Continuous (fderiv ℝ p) := hp.continuous_fderiv one_ne_zero
  have hcont_grad : Continuous (gradient p) :=
    (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp hcont_fd
  have hK_comp : IsCompact T.closedInterior := FiniteElement.isCompact_closedInterior T
  have hint_lhs : IntegrableOn
      (fun x ↦ (d : ℝ) * (p x) ^ 2 + 2 * p x * fderiv ℝ p x (x - T.points i))
      T.closedInterior volume :=
    ((continuous_const.mul (hcont_p.pow 2)).add
      ((continuous_const.mul hcont_p).mul
        (hcont_fd.clm_apply (continuous_id.sub continuous_const)))
      |>.continuousOn).integrableOn_compact hK_comp
  have hint_sq : IntegrableOn (fun x ↦ (p x) ^ 2) T.closedInterior volume :=
    (hcont_p.pow 2).continuousOn.integrableOn_compact hK_comp
  have hint_grad : IntegrableOn (fun x ↦ ‖gradient p x‖ ^ 2) T.closedInterior volume :=
    (hcont_grad.norm.pow 2).continuousOn.integrableOn_compact hK_comp
  have hint_rhs : IntegrableOn
      (fun x ↦ ((d : ℝ) + 1) * (p x) ^ 2 + Metric.diam T.closedInterior ^ 2 * ‖gradient p x‖ ^ 2)
      T.closedInterior volume :=
    (hint_sq.const_mul _).add (hint_grad.const_mul _)
  have hint_mono :
      FiniteElement.simplexAltitude T i *
        ∫ x in FiniteElement.simplexFace T i, (p x) ^ 2 ∂μHE[d - 1] ≤
      ((d : ℝ) + 1) * (∫ x in T.closedInterior, (p x) ^ 2) +
        Metric.diam T.closedInterior ^ 2 * ∫ x in T.closedInterior, ‖gradient p x‖ ^ 2 := by
    rw [hrad]
    calc
      ∫ x in T.closedInterior,
          ((d : ℝ) * (p x) ^ 2 + 2 * p x * fderiv ℝ p x (x - T.points i))
        ≤ ∫ x in T.closedInterior,
            (((d : ℝ) + 1) * (p x) ^ 2 + Metric.diam T.closedInterior ^ 2 * ‖gradient p x‖ ^ 2) :=
          setIntegral_mono_on hint_lhs hint_rhs
            (FiniteElement.isClosed_closedInterior T).measurableSet hpt
      _ = ((d : ℝ) + 1) * (∫ x in T.closedInterior, (p x) ^ 2) +
            Metric.diam T.closedInterior ^ 2 * ∫ x in T.closedInterior, ‖gradient p x‖ ^ 2 := by
          rw [integral_add (hint_sq.const_mul _) (hint_grad.const_mul _),
            integral_const_mul, integral_const_mul]
  have hdiv := mul_le_mul_of_nonneg_left hint_mono (inv_nonneg.mpr halt_pos.le)
  rw [← mul_assoc, inv_mul_cancel₀ halt_pos.ne', one_mul] at hdiv
  have hrhs_nn : 0 ≤ ((d : ℝ) + 1) * (∫ x in T.closedInterior, (p x) ^ 2) +
      Metric.diam T.closedInterior ^ 2 * ∫ x in T.closedInterior, ‖gradient p x‖ ^ 2 :=
    add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
      (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hmul_inv :
      (FiniteElement.simplexAltitude T i)⁻¹ *
          (((d : ℝ) + 1) * (∫ x in T.closedInterior, (p x) ^ 2) +
            Metric.diam T.closedInterior ^ 2 * ∫ x in T.closedInterior, ‖gradient p x‖ ^ 2) ≤
        (σ * (Metric.diam T.closedInterior)⁻¹) *
          (((d : ℝ) + 1) * (∫ x in T.closedInterior, (p x) ^ 2) +
            Metric.diam T.closedInterior ^ 2 * ∫ x in T.closedInterior, ‖gradient p x‖ ^ 2) :=
    mul_le_mul_of_nonneg_right hinv_alt hrhs_nn
  have hid :
      (σ * (Metric.diam T.closedInterior)⁻¹) *
          (((d : ℝ) + 1) * (∫ x in T.closedInterior, (p x) ^ 2) +
            Metric.diam T.closedInterior ^ 2 * ∫ x in T.closedInterior, ‖gradient p x‖ ^ 2) =
        σ * ((d + 1 : ℝ) * (Metric.diam T.closedInterior)⁻¹ *
            (∫ x in T.closedInterior, (p x) ^ 2) +
          Metric.diam T.closedInterior * ∫ x in T.closedInterior, ‖gradient p x‖ ^ 2) := by
    field_simp [hdiam_pos.ne']
  exact hdiv.trans (hmul_inv.trans_eq hid)

end SimplicialContinuousTrace

/-! ### 2. Contact-Patch Sobolev Seminorms and Simplicial Trace Bounds -/

section ContactPatchTrace

variable {d : ℕ}

/-- Contact element patch `T_h(∂Ω_{i,C})`: the finite set of simplices `T` carrying at least one
contact boundary facet `(T, f) ∈ Γ_C`. -/
@[expose]
def contactPatchSimplices [DecidableEq MeshSimplex[d]]
    (Γ_C : Finset (MeshSimplex[d] × Fin (d + 1))) : Finset MeshSimplex[d] :=
  Γ_C.image Prod.fst

/-- Membership characterization for `contactPatchSimplices Γ_C`. -/
@[simp]
theorem mem_contactPatchSimplices [DecidableEq MeshSimplex[d]]
    {Γ_C : Finset (MeshSimplex[d] × Fin (d + 1))} {T : MeshSimplex[d]} :
    T ∈ contactPatchSimplices Γ_C ↔ ∃ f : Fin (d + 1), (T, f) ∈ Γ_C := by
  simp [contactPatchSimplices, Prod.exists]

/-- Pointwise `d × d` Jacobian matrix `G_{r, c}(x) = (∇ w_r(x))_c` of a vector field `w`. -/
@[expose]
def cellJacMat (w : Euc[d] → Euc[d]) (x : Euc[d]) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c ↦ (gradient (fun y ↦ (w y).ofLp r) x).ofLp c

/-- Entrywise evaluation of `cellJacMat`. -/
@[simp, grind =]
theorem cellJacMat_apply (w : Euc[d] → Euc[d]) (x : Euc[d]) (r c : Fin d) :
    cellJacMat w x r c = (gradient (fun y ↦ (w y).ofLp r) x).ofLp c := rfl

/-- Bulk `L²` norm squared `∑_{T ∈ T_h(∂Ω_{i,C})} ∫_T ‖θ_T(x)‖^2 dx` on the contact patch. -/
@[expose]
def contactPatchL2Sq [DecidableEq MeshSimplex[d]]
    (Γ_C : Finset (MeshSimplex[d] × Fin (d + 1)))
    (θ : MeshSimplex[d] → Euc[d] → Euc[d]) : ℝ :=
  ∑ T ∈ contactPatchSimplices Γ_C, ∫ x in T.closedInterior, ‖θ T x‖ ^ 2

/-- Bulk `H¹` gradient seminorm squared
`∑_{T ∈ T_h(∂Ω_{i,C})} ∫_T ∑_r ‖∇(θ_T)_r(x)‖^2 dx` on the contact patch. -/
@[expose]
def contactPatchGradSq [DecidableEq MeshSimplex[d]]
    (Γ_C : Finset (MeshSimplex[d] × Fin (d + 1)))
    (θ : MeshSimplex[d] → Euc[d] → Euc[d]) : ℝ :=
  ∑ T ∈ contactPatchSimplices Γ_C,
    ∫ x in T.closedInterior, ∑ r : Fin d, ‖gradient (fun y ↦ (θ T y).ofLp r) x‖ ^ 2

/-- Bulk `H²` Hessian seminorm squared
`∑_{T ∈ T_h(∂Ω_{i,C})} ∫_T ∑_{r,c} ‖∇((∇(θ_T)_r)_c)(x)‖^2 dx` on the contact patch. -/
@[expose]
def contactPatchHessSq [DecidableEq MeshSimplex[d]]
    (Γ_C : Finset (MeshSimplex[d] × Fin (d + 1)))
    (θ : MeshSimplex[d] → Euc[d] → Euc[d]) : ℝ :=
  ∑ T ∈ contactPatchSimplices Γ_C,
    ∫ x in T.closedInterior, ∑ r : Fin d, ∑ c : Fin d,
      ‖gradient (fun y ↦ (gradient (fun z ↦ (θ T z).ofLp r) y).ofLp c) x‖ ^ 2

/-- `contactPatchL2Sq` is nonnegative. -/
theorem contactPatchL2Sq_nonneg [DecidableEq MeshSimplex[d]]
    (Γ_C : Finset (MeshSimplex[d] × Fin (d + 1)))
    (θ : MeshSimplex[d] → Euc[d] → Euc[d]) :
    0 ≤ contactPatchL2Sq Γ_C θ :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- `contactPatchGradSq` is nonnegative. -/
theorem contactPatchGradSq_nonneg [DecidableEq MeshSimplex[d]]
    (Γ_C : Finset (MeshSimplex[d] × Fin (d + 1)))
    (θ : MeshSimplex[d] → Euc[d] → Euc[d]) :
    0 ≤ contactPatchGradSq Γ_C θ :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `contactPatchHessSq` is nonnegative. -/
theorem contactPatchHessSq_nonneg [DecidableEq MeshSimplex[d]]
    (Γ_C : Finset (MeshSimplex[d] × Fin (d + 1)))
    (θ : MeshSimplex[d] → Euc[d] → Euc[d]) :
    0 ≤ contactPatchHessSq Γ_C θ :=
  Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private def coordProjCLM (r : Fin d) : Euc[d] →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj r).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).toContinuousLinearMap

@[simp]
private lemma coordProjCLM_apply (r : Fin d) (v : Euc[d]) : coordProjCLM r v = v.ofLp r := rfl

private lemma contDiff_coord_of_contDiff {n : WithTop ℕ∞} {w : Euc[d] → Euc[d]}
    (hw : ContDiff ℝ n w) (r : Fin d) :
    ContDiff ℝ n (fun x ↦ (w x).ofLp r) :=
  (coordProjCLM r).contDiff.comp hw

private lemma contDiff_one_grad_coord_of_contDiff_two {w : Euc[d] → Euc[d]}
    (hw : ContDiff ℝ 2 w) (r c : Fin d) :
    ContDiff ℝ 1 (fun x ↦ (gradient (fun y ↦ (w y).ofLp r) x).ofLp c) := by
  have hr : ContDiff ℝ ((1 : ℕ∞) + 1) (fun y ↦ (w y).ofLp r) :=
    contDiff_coord_of_contDiff hw r
  have hfd : ContDiff ℝ 1 (fderiv ℝ (fun y ↦ (w y).ofLp r)) :=
    (contDiff_succ_iff_fderiv.mp hr).2.2
  have hgrad : ContDiff ℝ 1 (gradient (fun y ↦ (w y).ofLp r)) :=
    (InnerProductSpace.toDual ℝ Euc[d]).symm.toContinuousLinearMap.contDiff.comp hfd
  exact (coordProjCLM c).contDiff.comp hgrad

variable [NeZero d]

/-- Canonical elementwise smooth error field `θ_T(x) = u(x) - p_{v_h, T}(x)` associated with a
continuous displacement `u : ℝ^d → ℝ^d` and a discrete conforming element
`v_h : ConformingVecFE hmesh k`. -/
@[expose]
def conformingCellError [DecidableEq MeshSimplex[d]] {Ω : Set Euc[d]}
    {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : Euc[d] → Euc[d]) (v_h : FiniteElement.ConformingVecFE hmesh k)
    (T : MeshSimplex[d]) (x : Euc[d]) : Euc[d] :=
  if hT : T ∈ mesh then
    u x - WithLp.toLp 2 fun r : Fin d ↦
      (FiniteElement.localPolyRep hT
        (FiniteElement.ConformingFE.toSubmoduleLM (v_h.coord r)) : Euc[d] → ℝ) x
  else u x

/-- On every cell `T ∈ mesh`, `conformingCellError hmesh u v_h T` agrees identically with `u - v_h`
on `T.closedInterior`. -/
theorem conformingCellError_apply_of_mem_closedInterior [DecidableEq MeshSimplex[d]]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ}
    (u : Euc[d] → Euc[d]) (v_h : FiniteElement.ConformingVecFE hmesh k)
    {T : MeshSimplex[d]} (hT : T ∈ mesh) {x : Euc[d]} (hx : x ∈ T.closedInterior) :
    conformingCellError hmesh u v_h T x = u x - v_h x := by
  simp only [conformingCellError, dite_eq_left hT]
  ext r
  simp only [WithLp.ofLp_sub, Pi.sub_apply]
  have hpoly := FiniteElement.eqOn_localPolyRep hT
    (FiniteElement.ConformingFE.toSubmoduleLM (v_h.coord r)) hx
  exact congrArg (fun z ↦ (u x).ofLp r - z) hpoly.symm

/-- Whenever `u ∈ C^2(ℝ^d; ℝ^d)`, `conformingCellError hmesh u v_h T` is globally `C^2` on `ℝ^d`
for every simplex `T`. -/
theorem contDiff_conformingCellError [DecidableEq MeshSimplex[d]]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q) {k : ℕ}
    {u : Euc[d] → Euc[d]} (hu : ContDiff ℝ 2 u) (v_h : FiniteElement.ConformingVecFE hmesh k)
    (T : MeshSimplex[d]) :
    ContDiff ℝ 2 (conformingCellError hmesh u v_h T) := by
  unfold conformingCellError
  split_ifs with hT
  · refine hu.sub ?_
    let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d ↦ ℝ)).symm.toContinuousLinearMap
    change ContDiff ℝ 2 (fun x : Euc[d] ↦ e (fun r : Fin d ↦
      (FiniteElement.localPolyRep hT
        (FiniteElement.ConformingFE.toSubmoduleLM (v_h.coord r)) : Euc[d] → ℝ) x))
    refine e.contDiff.comp (contDiff_pi.mpr fun r ↦ ?_)
    have hmem := (FiniteElement.localPolyRep hT
      (FiniteElement.ConformingFE.toSubmoduleLM (v_h.coord r))).2
    exact (FiniteElement.analyticOnNhd_of_mem_polyFunSubmodule hmem).contDiff.of_le le_top
  · exact hu

/-- Exact `L²` norm decomposition over almost-disjoint boundary contact facets `Γ_C`:
`‖g‖^2 = ∑_{b ∈ Γ_C} ∫_{simplexFace b.1 b.2} (g x)^2 dμHE[d - 1]`. -/
theorem norm_lp_conformingContactMeasure_sq_eq
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {Γ_C : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hΓC : Γ_C ⊆ FiniteElement.boundaryMeshFacets Ω mesh)
    (g : Lp ℝ 2 (conformingContactMeasure Γ_C)) :
    ‖g‖ ^ 2 = ∑ b ∈ Γ_C, ∫ x in FiniteElement.simplexFace b.1 b.2, (g x) ^ 2 ∂μHE[d - 1] := by
  have hdisj : Set.Pairwise (Γ_C : Set (MeshSimplex[d] × Fin (d + 1)))
      (AEDisjoint μHE[d - 1] on fun b ↦ FiniteElement.simplexFace b.1 b.2) :=
    fun b₁ hb₁ b₂ hb₂ hne ↦ hmesh.aeDisjoint_boundaryMeshFacets (hΓC hb₁) (hΓC hb₂) hne
  have hint : IntegrableOn (fun x ↦ (g x) ^ 2)
      (⋃ b ∈ Γ_C, FiniteElement.simplexFace b.1 b.2) μHE[d - 1] :=
    (Lp.memLp g).integrable_sq
  rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq g]
  simp_rw [Real.norm_eq_abs, sq_abs]
  exact TauCeti.MeasureTheory.integral_biUnion_finset₀ Γ_C hdisj
    (fun b _ ↦ (FiniteElement.measurableSet_simplexFace b.1 b.2).nullMeasurableSet) hint

omit [NeZero d] in
private lemma sum_facets_le_mul_sum_contactPatchSimplices [DecidableEq MeshSimplex[d]]
    (Γ_C : Finset (MeshSimplex[d] × Fin (d + 1)))
    {F : MeshSimplex[d] → ℝ} (hF : ∀ T ∈ contactPatchSimplices Γ_C, 0 ≤ F T) :
    ∑ b ∈ Γ_C, F b.1 ≤ ((d : ℝ) + 1) * ∑ T ∈ contactPatchSimplices Γ_C, F T := by
  let gTerm : MeshSimplex[d] × Fin (d + 1) → ℝ := fun b ↦ if b ∈ Γ_C then F b.1 else 0
  have h1 : ∑ b ∈ Γ_C, F b.1 = ∑ b ∈ Γ_C, gTerm b :=
    Finset.sum_congr rfl fun b hb ↦ by dsimp only [gTerm]; rw [ite_eq_left hb]
  have hsub : Γ_C ⊆ contactPatchSimplices Γ_C ×ˢ (Finset.univ : Finset (Fin (d + 1))) :=
    fun b hb ↦ Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem Prod.fst hb, Finset.mem_univ _⟩
  have h2 : ∑ b ∈ Γ_C, gTerm b ≤
      ∑ b ∈ contactPatchSimplices Γ_C ×ˢ (Finset.univ : Finset (Fin (d + 1))), gTerm b :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun b _ hnotmem ↦ by
      dsimp only [gTerm]
      rw [ite_eq_right hnotmem]
  have h3 : ∑ b ∈ contactPatchSimplices Γ_C ×ˢ (Finset.univ : Finset (Fin (d + 1))), gTerm b ≤
      ∑ T ∈ contactPatchSimplices Γ_C, ∑ _f : Fin (d + 1), F T := by
    rw [Finset.sum_product]
    refine Finset.sum_le_sum fun T hT ↦ Finset.sum_le_sum fun f _ ↦ ?_
    dsimp only [gTerm]
    split_ifs with hmem
    · exact le_rfl
    · exact hF T hT
  have h4 : ∑ T ∈ contactPatchSimplices Γ_C, ∑ _f : Fin (d + 1), F T =
      ((d : ℝ) + 1) * ∑ T ∈ contactPatchSimplices Γ_C, F T := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, ← Finset.mul_sum]
  exact h1.trans_le (h2.trans (h3.trans_eq h4))

/-- **Contact-patch `H_h^{1/2}` normal-displacement trace bound** proved via
`simplexFace_continuous_trace_bound`: on any `(σ, Q)`-conforming mesh (`h = simplexMeshDiam mesh`),
if `j_body : Lp ℝ 2 (conformingContactMeasure Γ_C)` satisfies `|j_body x| ≤ ‖θ_T(x)‖` a.e. on
each contact facet `b = (T, f) ∈ Γ_C` with `θ_T ∈ C^1(ℝ^d; ℝ^d)`, then
`meshBoundaryNormSq h (1 / 2) j_body ≤ ((d + 1) * σ * max ((d + 1) * Q) 1) *
  (h⁻¹ ^ 2 * contactPatchL2Sq Γ_C θ + contactPatchGradSq Γ_C θ)`. -/
theorem contactPatch_normalJump_trace_le [DecidableEq MeshSimplex[d]]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {Γ_C : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hΓC : Γ_C ⊆ FiniteElement.boundaryMeshFacets Ω mesh)
    {θ : MeshSimplex[d] → Euc[d] → Euc[d]}
    (hθ : ∀ T ∈ contactPatchSimplices Γ_C, ContDiff ℝ 1 (θ T))
    {j_body : Lp ℝ 2 (conformingContactMeasure Γ_C)}
    (hj : ∀ b ∈ Γ_C, ∀ᵐ x ∂(μHE[d - 1]).restrict (FiniteElement.simplexFace b.1 b.2),
      |j_body x| ≤ ‖θ b.1 x‖) :
    let h := FiniteElement.simplexMeshDiam mesh
    meshBoundaryNormSq h (1 / 2) j_body ≤
      ((d : ℝ) + 1) * σ * max (((d : ℝ) + 1) * Q) 1 *
        (h⁻¹ ^ 2 * contactPatchL2Sq Γ_C θ + contactPatchGradSq Γ_C θ) := by
  intro h
  have hh_pos : 0 < h := hmesh.simplexMeshDiam_pos
  have hQ_pos : 0 < Q := hmesh.Q_pos
  rw [meshBoundaryNormSq_half, norm_lp_conformingContactMeasure_sq_eq hmesh hΓC j_body,
    Finset.mul_sum]
  let M_const : ℝ := max (((d : ℝ) + 1) * Q) 1
  have hM_nn : 0 ≤ M_const := le_trans zero_le_one (le_max_right _ _)
  let cellBound : MeshSimplex[d] → ℝ := fun T ↦
    σ * M_const *
      (h⁻¹ ^ 2 * (∫ x in T.closedInterior, ‖θ T x‖ ^ 2) +
        ∫ x in T.closedInterior, ∑ r : Fin d, ‖gradient (fun y ↦ (θ T y).ofLp r) x‖ ^ 2)
  have hfacet : ∀ b ∈ Γ_C,
      h⁻¹ * ∫ x in FiniteElement.simplexFace b.1 b.2, (j_body x) ^ 2 ∂μHE[d - 1] ≤
        cellBound b.1 := fun b hb ↦ by
    let T := b.1
    let f := b.2
    have hT_mesh : T ∈ mesh := (FiniteElement.mem_boundaryMeshFacets_iff.mp (hΓC hb)).1
    have hT_patch : T ∈ contactPatchSimplices Γ_C := Finset.mem_image_of_mem Prod.fst hb
    have hσ_T := hmesh.isShapeRegularSimplex hT_mesh
    have hσ_pos : 0 < σ := by linarith [FiniteElement.two_le_of_isShapeRegularSimplex hσ_T]
    have hdiam_pos : 0 < Metric.diam T.closedInterior := FiniteElement.diam_closedInterior_pos T
    have hdiam_le_h : Metric.diam T.closedInterior ≤ h :=
      FiniteElement.le_simplexMeshDiam hT_mesh
    have hh_le_Q : h ≤ Q * Metric.diam T.closedInterior :=
      hmesh.simplexMeshDiam_le_mul_diam hT_mesh
    have hinv_diam : (Metric.diam T.closedInterior)⁻¹ ≤ Q * h⁻¹ := by
      rw [inv_le_iff_one_le_mul₀ hdiam_pos]
      calc
        (1 : ℝ) = h⁻¹ * h := (inv_mul_cancel₀ hh_pos.ne').symm
        _ ≤ h⁻¹ * (Q * Metric.diam T.closedInterior) :=
            mul_le_mul_of_nonneg_left hh_le_Q (inv_nonneg.mpr hh_pos.le)
        _ = Q * h⁻¹ * Metric.diam T.closedInterior := by ring
    have hint_j_all : IntegrableOn (fun x ↦ (j_body x) ^ 2)
        (⋃ b' ∈ Γ_C, FiniteElement.simplexFace b'.1 b'.2) μHE[d - 1] :=
      (Lp.memLp j_body).integrable_sq
    have hint_j : IntegrableOn (fun x ↦ (j_body x) ^ 2)
        (FiniteElement.simplexFace T f) μHE[d - 1] :=
      hint_j_all.mono_set fun _ hx ↦ Set.mem_biUnion hb hx
    have hθ_c1 := hθ T hT_patch
    have hint_θ_face : IntegrableOn (fun x ↦ ‖θ T x‖ ^ 2)
        (FiniteElement.simplexFace T f) μHE[d - 1] :=
      integrableOn_simplexFace_continuous f (hθ_c1.continuous.norm.pow 2)
    have hj_le_θ :
        ∫ x in FiniteElement.simplexFace T f, (j_body x) ^ 2 ∂μHE[d - 1] ≤
          ∫ x in FiniteElement.simplexFace T f, ‖θ T x‖ ^ 2 ∂μHE[d - 1] := by
      refine integral_mono_ae hint_j hint_θ_face ?_
      filter_upwards [hj b hb] with x hx
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hx 2
      rwa [sq_abs] at hsq
    have hnorm_sum_eq : ∀ x : Euc[d], ‖θ T x‖ ^ 2 = ∑ r : Fin d, ((θ T x).ofLp r) ^ 2 := fun x ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have hint_r_face : ∀ r : Fin d,
        IntegrableOn (fun x ↦ ((θ T x).ofLp r) ^ 2)
          (FiniteElement.simplexFace T f) μHE[d - 1] := fun r ↦
      integrableOn_simplexFace_continuous f
        (((contDiff_coord_of_contDiff hθ_c1 r).continuous).pow 2)
    have hint_r_cell : ∀ r : Fin d,
        IntegrableOn (fun x ↦ ((θ T x).ofLp r) ^ 2) T.closedInterior volume := fun r ↦
      (((contDiff_coord_of_contDiff hθ_c1 r).continuous).pow 2
        |>.continuousOn).integrableOn_compact (FiniteElement.isCompact_closedInterior T)
    have hint_g_cell : ∀ r : Fin d,
        IntegrableOn (fun x ↦ ‖gradient (fun y ↦ (θ T y).ofLp r) x‖ ^ 2)
          T.closedInterior volume := fun r ↦ by
      have hc := contDiff_coord_of_contDiff hθ_c1 r
      have hcg : Continuous (gradient (fun y ↦ (θ T y).ofLp r)) :=
        (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp (hc.continuous_fderiv one_ne_zero)
      exact (hcg.norm.pow 2).continuousOn.integrableOn_compact
        (FiniteElement.isCompact_closedInterior T)
    have htrace_sum :
        ∫ x in FiniteElement.simplexFace T f, ‖θ T x‖ ^ 2 ∂μHE[d - 1] ≤
          σ * ((d + 1 : ℝ) * (Metric.diam T.closedInterior)⁻¹ *
              (∫ x in T.closedInterior, ‖θ T x‖ ^ 2) +
            Metric.diam T.closedInterior *
              ∫ x in T.closedInterior, ∑ r : Fin d,
                ‖gradient (fun y ↦ (θ T y).ofLp r) x‖ ^ 2) := by
      simp_rw [hnorm_sum_eq]
      rw [integral_finsetSum Finset.univ fun r _ ↦ hint_r_face r,
        integral_finsetSum Finset.univ fun r _ ↦ hint_r_cell r,
        integral_finsetSum Finset.univ fun r _ ↦ hint_g_cell r]
      calc
        ∑ r : Fin d, ∫ x in FiniteElement.simplexFace T f, ((θ T x).ofLp r) ^ 2 ∂μHE[d - 1]
          ≤ ∑ r : Fin d, σ * ((d + 1 : ℝ) * (Metric.diam T.closedInterior)⁻¹ *
                (∫ x in T.closedInterior, ((θ T x).ofLp r) ^ 2) +
              Metric.diam T.closedInterior *
                ∫ x in T.closedInterior, ‖gradient (fun y ↦ (θ T y).ofLp r) x‖ ^ 2) :=
            Finset.sum_le_sum fun r _ ↦
              simplexFace_continuous_trace_bound hσ_T f (contDiff_coord_of_contDiff hθ_c1 r)
        _ = σ * ((d + 1 : ℝ) * (Metric.diam T.closedInterior)⁻¹ *
                (∑ r : Fin d, ∫ x in T.closedInterior, ((θ T x).ofLp r) ^ 2) +
              Metric.diam T.closedInterior *
                ∑ r : Fin d, ∫ x in T.closedInterior,
                  ‖gradient (fun y ↦ (θ T y).ofLp r) x‖ ^ 2) := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hI0_nn : 0 ≤ ∫ x in T.closedInterior, ‖θ T x‖ ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hI1_nn : 0 ≤ ∫ x in T.closedInterior,
        ∑ r : Fin d, ‖gradient (fun y ↦ (θ T y).ofLp r) x‖ ^ 2 :=
      integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hscale1 :
        h⁻¹ * ((d + 1 : ℝ) * (Metric.diam T.closedInterior)⁻¹) ≤ M_const * h⁻¹ ^ 2 := by
      have h1 : h⁻¹ * ((d + 1 : ℝ) * (Metric.diam T.closedInterior)⁻¹) ≤
          ((d + 1 : ℝ) * Q) * h⁻¹ ^ 2 := by
        calc
          h⁻¹ * ((d + 1 : ℝ) * (Metric.diam T.closedInterior)⁻¹) =
              (d + 1 : ℝ) * h⁻¹ * (Metric.diam T.closedInterior)⁻¹ := by ring
          _ ≤ (d + 1 : ℝ) * h⁻¹ * (Q * h⁻¹) :=
              mul_le_mul_of_nonneg_left hinv_diam (by positivity)
          _ = ((d + 1 : ℝ) * Q) * h⁻¹ ^ 2 := by ring
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have hscale2 : h⁻¹ * Metric.diam T.closedInterior ≤ M_const := by
      have h1 : h⁻¹ * Metric.diam T.closedInterior ≤ 1 := by
        calc
          h⁻¹ * Metric.diam T.closedInterior ≤ h⁻¹ * h :=
            mul_le_mul_of_nonneg_left hdiam_le_h (inv_nonneg.mpr hh_pos.le)
          _ = 1 := inv_mul_cancel₀ hh_pos.ne'
      exact h1.trans (le_max_right _ _)
    calc
      h⁻¹ * ∫ x in FiniteElement.simplexFace T f, (j_body x) ^ 2 ∂μHE[d - 1]
        ≤ h⁻¹ * ∫ x in FiniteElement.simplexFace T f, ‖θ T x‖ ^ 2 ∂μHE[d - 1] :=
          mul_le_mul_of_nonneg_left hj_le_θ (inv_nonneg.mpr hh_pos.le)
      _ ≤ h⁻¹ * (σ * ((d + 1 : ℝ) * (Metric.diam T.closedInterior)⁻¹ *
              (∫ x in T.closedInterior, ‖θ T x‖ ^ 2) +
            Metric.diam T.closedInterior *
              ∫ x in T.closedInterior, ∑ r : Fin d,
                ‖gradient (fun y ↦ (θ T y).ofLp r) x‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left htrace_sum (inv_nonneg.mpr hh_pos.le)
      _ = σ * ((h⁻¹ * ((d + 1 : ℝ) * (Metric.diam T.closedInterior)⁻¹)) *
              (∫ x in T.closedInterior, ‖θ T x‖ ^ 2) +
            (h⁻¹ * Metric.diam T.closedInterior) *
              ∫ x in T.closedInterior, ∑ r : Fin d,
                ‖gradient (fun y ↦ (θ T y).ofLp r) x‖ ^ 2) := by ring
      _ ≤ σ * ((M_const * h⁻¹ ^ 2) * (∫ x in T.closedInterior, ‖θ T x‖ ^ 2) +
            M_const * ∫ x in T.closedInterior, ∑ r : Fin d,
              ‖gradient (fun y ↦ (θ T y).ofLp r) x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right hscale1 hI0_nn)
              (mul_le_mul_of_nonneg_right hscale2 hI1_nn))
            hσ_pos.le
      _ = cellBound T := by dsimp only [cellBound]; ring
  have hcell_nn : ∀ T ∈ contactPatchSimplices Γ_C, 0 ≤ cellBound T := fun T hT ↦ by
    obtain ⟨f, hf⟩ := mem_contactPatchSimplices.mp hT
    have hT_mesh : T ∈ mesh := (FiniteElement.mem_boundaryMeshFacets_iff.mp (hΓC hf)).1
    have hσ_pos : 0 < σ := by
      linarith [FiniteElement.two_le_of_isShapeRegularSimplex (hmesh.isShapeRegularSimplex hT_mesh)]
    refine mul_nonneg (mul_nonneg hσ_pos.le hM_nn) (add_nonneg ?_ ?_)
    · exact mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    · exact integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum1 : ∑ b ∈ Γ_C,
      h⁻¹ * ∫ x in FiniteElement.simplexFace b.1 b.2, (j_body x) ^ 2 ∂μHE[d - 1] ≤
      ∑ b ∈ Γ_C, cellBound b.1 := Finset.sum_le_sum hfacet
  have hsum2 := sum_facets_le_mul_sum_contactPatchSimplices Γ_C hcell_nn
  have hsum3 : ((d : ℝ) + 1) * ∑ T ∈ contactPatchSimplices Γ_C, cellBound T =
      ((d : ℝ) + 1) * σ * M_const *
        (h⁻¹ ^ 2 * contactPatchL2Sq Γ_C θ + contactPatchGradSq Γ_C θ) := by
    dsimp only [cellBound, contactPatchL2Sq, contactPatchGradSq]
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  exact hsum1.trans (hsum2.trans_eq hsum3)

/-- **Contact-patch `H_h^{-1/2}` normal-stress trace bound** proved via
`simplexFace_continuous_trace_bound` and `scalarNormalStress_sq_le`: on any `(σ, Q)`-conforming
mesh with `h = simplexMeshDiam mesh`, if `s_body : Lp ℝ 2 (conformingContactMeasure Γ_C)` satisfies
`|s_body x| ≤ |scalarNormalStress lam μ (simplexOutwardNormal T f) (cellJacMat (θ T) x)|` a.e. on
each contact facet `b = (T, f) ∈ Γ_C` with `θ_T ∈ C^2(ℝ^d; ℝ^d)`, then
`meshBoundaryNormSq h (-(1 / 2)) s_body ≤
  C_σ * (contactPatchGradSq Γ_C θ + h^2 * contactPatchHessSq Γ_C θ)`. -/
theorem contactPatch_normalStress_trace_le [DecidableEq MeshSimplex[d]]
    {Ω : Set Euc[d]} {mesh : Finset MeshSimplex[d]} {σ Q : ℝ}
    (hmesh : FiniteElement.IsConformingMesh Ω mesh σ Q)
    {Γ_C : Finset (MeshSimplex[d] × Fin (d + 1))}
    (hΓC : Γ_C ⊆ FiniteElement.boundaryMeshFacets Ω mesh)
    (lam μ : ℝ)
    {θ : MeshSimplex[d] → Euc[d] → Euc[d]}
    (hθ : ∀ T ∈ contactPatchSimplices Γ_C, ContDiff ℝ 2 (θ T))
    {s_body : Lp ℝ 2 (conformingContactMeasure Γ_C)}
    (hs : ∀ b ∈ Γ_C, ∀ᵐ x ∂(μHE[d - 1]).restrict (FiniteElement.simplexFace b.1 b.2),
      |s_body x| ≤ |scalarNormalStress lam μ
        (FiniteElement.simplexOutwardNormal b.1 b.2) (cellJacMat (θ b.1) x)|) :
    let h := FiniteElement.simplexMeshDiam mesh
    let C_stress := (|lam| * Real.sqrt d + 2 * |μ|) ^ 2
    meshBoundaryNormSq h (-(1 / 2)) s_body ≤
      ((d : ℝ) + 1) * σ * C_stress * max (((d : ℝ) + 1) * Q) 1 *
        (contactPatchGradSq Γ_C θ + h ^ 2 * contactPatchHessSq Γ_C θ) := by
  intro h C_stress
  have hh_pos : 0 < h := hmesh.simplexMeshDiam_pos
  rw [meshBoundaryNormSq_neg_half, norm_lp_conformingContactMeasure_sq_eq hmesh hΓC s_body,
    Finset.mul_sum]
  let M_const : ℝ := max (((d : ℝ) + 1) * Q) 1
  have hM_nn : 0 ≤ M_const := le_trans zero_le_one (le_max_right _ _)
  have hCs_nn : 0 ≤ C_stress := sq_nonneg _
  let cellBound : MeshSimplex[d] → ℝ := fun T ↦
    σ * C_stress * M_const *
      ((∫ x in T.closedInterior, ∑ r : Fin d, ‖gradient (fun y ↦ (θ T y).ofLp r) x‖ ^ 2) +
        h ^ 2 * ∫ x in T.closedInterior, ∑ r : Fin d, ∑ c : Fin d,
          ‖gradient (fun y ↦ (gradient (fun z ↦ (θ T z).ofLp r) y).ofLp c) x‖ ^ 2)
  have hfacet : ∀ b ∈ Γ_C,
      h * ∫ x in FiniteElement.simplexFace b.1 b.2, (s_body x) ^ 2 ∂μHE[d - 1] ≤
        cellBound b.1 := fun b hb ↦ by
    let T := b.1
    let f := b.2
    have hT_mesh : T ∈ mesh := (FiniteElement.mem_boundaryMeshFacets_iff.mp (hΓC hb)).1
    have hT_patch : T ∈ contactPatchSimplices Γ_C := Finset.mem_image_of_mem Prod.fst hb
    have hσ_T := hmesh.isShapeRegularSimplex hT_mesh
    have hσ_pos : 0 < σ := by linarith [FiniteElement.two_le_of_isShapeRegularSimplex hσ_T]
    have hdiam_pos : 0 < Metric.diam T.closedInterior := FiniteElement.diam_closedInterior_pos T
    have hdiam_le_h : Metric.diam T.closedInterior ≤ h :=
      FiniteElement.le_simplexMeshDiam hT_mesh
    have hh_le_Q : h ≤ Q * Metric.diam T.closedInterior :=
      hmesh.simplexMeshDiam_le_mul_diam hT_mesh
    have hh_div_diam : h * (Metric.diam T.closedInterior)⁻¹ ≤ Q := by
      rw [← div_eq_mul_inv, div_le_iff₀ hdiam_pos]
      exact hh_le_Q
    have hθ_c2 := hθ T hT_patch
    have hp_c1 : ∀ r c : Fin d,
        ContDiff ℝ 1 (fun x ↦ (gradient (fun y ↦ (θ T y).ofLp r) x).ofLp c) :=
      fun r c ↦ contDiff_one_grad_coord_of_contDiff_two hθ_c2 r c
    have hint_s_all : IntegrableOn (fun x ↦ (s_body x) ^ 2)
        (⋃ b' ∈ Γ_C, FiniteElement.simplexFace b'.1 b'.2) μHE[d - 1] :=
      (Lp.memLp s_body).integrable_sq
    have hint_s : IntegrableOn (fun x ↦ (s_body x) ^ 2)
        (FiniteElement.simplexFace T f) μHE[d - 1] :=
      hint_s_all.mono_set fun _ hx ↦ Set.mem_biUnion hb hx
    have hint_rc_face : ∀ r c : Fin d,
        IntegrableOn (fun x ↦ ((gradient (fun y ↦ (θ T y).ofLp r) x).ofLp c) ^ 2)
          (FiniteElement.simplexFace T f) μHE[d - 1] := fun r c ↦
      integrableOn_simplexFace_continuous f (((hp_c1 r c).continuous).pow 2)
    have hint_sum_face : IntegrableOn
        (fun x ↦ ∑ r : Fin d, ∑ c : Fin d,
          ((gradient (fun y ↦ (θ T y).ofLp r) x).ofLp c) ^ 2)
        (FiniteElement.simplexFace T f) μHE[d - 1] :=
      integrable_finsetSum Finset.univ fun r _ ↦
        integrable_finsetSum Finset.univ fun c _ ↦ hint_rc_face r c
    have hs_le_jac :
        ∫ x in FiniteElement.simplexFace T f, (s_body x) ^ 2 ∂μHE[d - 1] ≤
          C_stress * ∫ x in FiniteElement.simplexFace T f,
            ∑ r : Fin d, ∑ c : Fin d,
              ((gradient (fun y ↦ (θ T y).ofLp r) x).ofLp c) ^ 2 ∂μHE[d - 1] := by
      rw [← integral_const_mul]
      refine integral_mono_ae hint_s (hint_sum_face.const_mul C_stress) ?_
      have hnorm_n : ‖FiniteElement.simplexOutwardNormal T f‖ = 1 :=
        FiniteElement.norm_simplexOutwardNormal T f
      filter_upwards [hs b hb] with x hx
      have hsq1 := pow_le_pow_left₀ (abs_nonneg _) hx 2
      rw [sq_abs, sq_abs] at hsq1
      exact hsq1.trans (scalarNormalStress_sq_le hnorm_n (cellJacMat (θ T) x))
    have hint_rc_cell : ∀ r c : Fin d,
        IntegrableOn (fun x ↦ ((gradient (fun y ↦ (θ T y).ofLp r) x).ofLp c) ^ 2)
          T.closedInterior volume := fun r c ↦
      (((hp_c1 r c).continuous).pow 2 |>.continuousOn).integrableOn_compact
        (FiniteElement.isCompact_closedInterior T)
    have hint_hess_rc : ∀ r c : Fin d,
        IntegrableOn
          (fun x ↦ ‖gradient (fun y ↦ (gradient (fun z ↦ (θ T z).ofLp r) y).ofLp c) x‖ ^ 2)
          T.closedInterior volume := fun r c ↦ by
      have hcg : Continuous (gradient (fun y ↦ (gradient (fun z ↦ (θ T z).ofLp r) y).ofLp c)) :=
        (InnerProductSpace.toDual ℝ Euc[d]).symm.continuous.comp
          ((hp_c1 r c).continuous_fderiv one_ne_zero)
      exact (hcg.norm.pow 2).continuousOn.integrableOn_compact
        (FiniteElement.isCompact_closedInterior T)
    have hgrad_norm_eq : ∀ (r : Fin d) (x : Euc[d]),
        ∑ c : Fin d, ((gradient (fun y ↦ (θ T y).ofLp r) x).ofLp c) ^ 2 =
          ‖gradient (fun y ↦ (θ T y).ofLp r) x‖ ^ 2 := fun r x ↦ by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    have htrace_sum :
        ∫ x in FiniteElement.simplexFace T f,
            ∑ r : Fin d, ∑ c : Fin d,
              ((gradient (fun y ↦ (θ T y).ofLp r) x).ofLp c) ^ 2 ∂μHE[d - 1] ≤
          σ * ((d + 1 : ℝ) * (Metric.diam T.closedInterior)⁻¹ *
              (∫ x in T.closedInterior,
                ∑ r : Fin d, ‖gradient (fun y ↦ (θ T y).ofLp r) x‖ ^ 2) +
            Metric.diam T.closedInterior *
              ∫ x in T.closedInterior, ∑ r : Fin d, ∑ c : Fin d,
                ‖gradient (fun y ↦ (gradient (fun z ↦ (θ T z).ofLp r) y).ofLp c) x‖ ^ 2) := by
      simp_rw [← hgrad_norm_eq]
      rw [integral_finsetSum Finset.univ fun r _ ↦
          integrable_finsetSum Finset.univ fun c _ ↦ hint_rc_face r c]
      simp_rw [integral_finsetSum Finset.univ fun c _ ↦ hint_rc_face _ c]
      rw [integral_finsetSum Finset.univ fun r _ ↦
          integrable_finsetSum Finset.univ fun c _ ↦ hint_rc_cell r c]
      simp_rw [integral_finsetSum Finset.univ fun c _ ↦ hint_rc_cell _ c]
      rw [integral_finsetSum Finset.univ fun r _ ↦
          integrable_finsetSum Finset.univ fun c _ ↦ hint_hess_rc r c]
      simp_rw [integral_finsetSum Finset.univ fun c _ ↦ hint_hess_rc _ c]
      calc
        ∑ r : Fin d, ∑ c : Fin d,
            ∫ x in FiniteElement.simplexFace T f,
              ((gradient (fun y ↦ (θ T y).ofLp r) x).ofLp c) ^ 2 ∂μHE[d - 1]
          ≤ ∑ r : Fin d, ∑ c : Fin d,
              σ * ((d + 1 : ℝ) * (Metric.diam T.closedInterior)⁻¹ *
                  (∫ x in T.closedInterior,
                    ((gradient (fun y ↦ (θ T y).ofLp r) x).ofLp c) ^ 2) +
                Metric.diam T.closedInterior *
                  ∫ x in T.closedInterior,
                    ‖gradient (fun y ↦ (gradient (fun z ↦ (θ T z).ofLp r) y).ofLp c) x‖ ^ 2) :=
            Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun c _ ↦
              simplexFace_continuous_trace_bound hσ_T f (hp_c1 r c)
        _ = σ * ((d + 1 : ℝ) * (Metric.diam T.closedInterior)⁻¹ *
                (∑ r : Fin d, ∑ c : Fin d,
                  ∫ x in T.closedInterior,
                    ((gradient (fun y ↦ (θ T y).ofLp r) x).ofLp c) ^ 2) +
              Metric.diam T.closedInterior *
                ∑ r : Fin d, ∑ c : Fin d,
                  ∫ x in T.closedInterior,
                    ‖gradient (fun y ↦
                      (gradient (fun z ↦ (θ T z).ofLp r) y).ofLp c) x‖ ^ 2) := by
            simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hI1_nn : 0 ≤ ∫ x in T.closedInterior,
        ∑ r : Fin d, ‖gradient (fun y ↦ (θ T y).ofLp r) x‖ ^ 2 :=
      integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hI2_nn : 0 ≤ ∫ x in T.closedInterior, ∑ r : Fin d, ∑ c : Fin d,
        ‖gradient (fun y ↦ (gradient (fun z ↦ (θ T z).ofLp r) y).ofLp c) x‖ ^ 2 :=
      integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hscale1 : h * ((d + 1 : ℝ) * (Metric.diam T.closedInterior)⁻¹) ≤ M_const := by
      have h1 : h * ((d + 1 : ℝ) * (Metric.diam T.closedInterior)⁻¹) ≤ (d + 1 : ℝ) * Q := by
        calc
          h * ((d + 1 : ℝ) * (Metric.diam T.closedInterior)⁻¹) =
              (d + 1 : ℝ) * (h * (Metric.diam T.closedInterior)⁻¹) := by ring
          _ ≤ (d + 1 : ℝ) * Q := mul_le_mul_of_nonneg_left hh_div_diam (by positivity)
      exact h1.trans (le_max_left _ _)
    have hscale2 : h * Metric.diam T.closedInterior ≤ M_const * h ^ 2 := by
      have h1 : h * Metric.diam T.closedInterior ≤ 1 * h ^ 2 := by
        calc
          h * Metric.diam T.closedInterior ≤ h * h :=
            mul_le_mul_of_nonneg_left hdiam_le_h hh_pos.le
          _ = 1 * h ^ 2 := by ring
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    calc
      h * ∫ x in FiniteElement.simplexFace T f, (s_body x) ^ 2 ∂μHE[d - 1]
        ≤ h * (C_stress * ∫ x in FiniteElement.simplexFace T f,
            ∑ r : Fin d, ∑ c : Fin d,
              ((gradient (fun y ↦ (θ T y).ofLp r) x).ofLp c) ^ 2 ∂μHE[d - 1]) :=
          mul_le_mul_of_nonneg_left hs_le_jac hh_pos.le
      _ ≤ h * (C_stress * (σ * ((d + 1 : ℝ) * (Metric.diam T.closedInterior)⁻¹ *
              (∫ x in T.closedInterior,
                ∑ r : Fin d, ‖gradient (fun y ↦ (θ T y).ofLp r) x‖ ^ 2) +
            Metric.diam T.closedInterior *
              ∫ x in T.closedInterior, ∑ r : Fin d, ∑ c : Fin d,
                ‖gradient (fun y ↦ (gradient (fun z ↦ (θ T z).ofLp r) y).ofLp c) x‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htrace_sum hCs_nn) hh_pos.le
      _ = σ * C_stress *
            ((h * ((d + 1 : ℝ) * (Metric.diam T.closedInterior)⁻¹)) *
              (∫ x in T.closedInterior,
                ∑ r : Fin d, ‖gradient (fun y ↦ (θ T y).ofLp r) x‖ ^ 2) +
            (h * Metric.diam T.closedInterior) *
              ∫ x in T.closedInterior, ∑ r : Fin d, ∑ c : Fin d,
                ‖gradient (fun y ↦ (gradient (fun z ↦ (θ T z).ofLp r) y).ofLp c) x‖ ^ 2) := by
          ring
      _ ≤ σ * C_stress *
            (M_const *
              (∫ x in T.closedInterior,
                ∑ r : Fin d, ‖gradient (fun y ↦ (θ T y).ofLp r) x‖ ^ 2) +
            (M_const * h ^ 2) *
              ∫ x in T.closedInterior, ∑ r : Fin d, ∑ c : Fin d,
                ‖gradient (fun y ↦ (gradient (fun z ↦ (θ T z).ofLp r) y).ofLp c) x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_right hscale1 hI1_nn)
              (mul_le_mul_of_nonneg_right hscale2 hI2_nn))
            (mul_nonneg hσ_pos.le hCs_nn)
      _ = cellBound T := by dsimp only [cellBound]; ring
  have hcell_nn : ∀ T ∈ contactPatchSimplices Γ_C, 0 ≤ cellBound T := fun T hT ↦ by
    obtain ⟨f, hf⟩ := mem_contactPatchSimplices.mp hT
    have hT_mesh : T ∈ mesh := (FiniteElement.mem_boundaryMeshFacets_iff.mp (hΓC hf)).1
    have hσ_pos : 0 < σ := by
      linarith [FiniteElement.two_le_of_isShapeRegularSimplex (hmesh.isShapeRegularSimplex hT_mesh)]
    refine mul_nonneg (mul_nonneg (mul_nonneg hσ_pos.le hCs_nn) hM_nn) (add_nonneg ?_ ?_)
    · exact integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    · exact mul_nonneg (sq_nonneg _)
        (integral_nonneg fun _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum1 : ∑ b ∈ Γ_C,
      h * ∫ x in FiniteElement.simplexFace b.1 b.2, (s_body x) ^ 2 ∂μHE[d - 1] ≤
      ∑ b ∈ Γ_C, cellBound b.1 := Finset.sum_le_sum hfacet
  have hsum2 := sum_facets_le_mul_sum_contactPatchSimplices Γ_C hcell_nn
  have hsum3 : ((d : ℝ) + 1) * ∑ T ∈ contactPatchSimplices Γ_C, cellBound T =
      ((d : ℝ) + 1) * σ * C_stress * M_const *
        (contactPatchGradSq Γ_C θ + h ^ 2 * contactPatchHessSq Γ_C θ) := by
    dsimp only [cellBound, contactPatchGradSq, contactPatchHessSq]
    simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  exact hsum1.trans (hsum2.trans_eq hsum3)

end ContactPatchTrace

section RateConstants

/-- Explicit mesh-independent contact-patch trace constant built solely from spatial dimension `d`,
shape-regularity `σ`, quasi-uniformity `Q`, and Lamé moduli `lam, μ`. -/
@[expose]
def contactPatchTraceConst (d : ℕ) (σ Q lam μ : Fin 2 → ℝ) : ℝ :=
  let C_σ := fun i : Fin 2 ↦
    ((d : ℝ) + 1) * σ i * (|lam i| * Real.sqrt d + 2 * |μ i|) ^ 2 *
      max (((d : ℝ) + 1) * Q i) 1
  let C_u := fun i : Fin 2 ↦
    ((d : ℝ) + 1) * σ i * max (((d : ℝ) + 1) * Q i) 1
  max (max (C_σ 0) (C_σ 1)) (max (2 * max (C_u 0) (C_u 1)) 2)

/-- Definitional unfolding of `contactPatchTraceConst`. -/
theorem contactPatchTraceConst_def (d : ℕ) (σ Q lam μ : Fin 2 → ℝ) :
    contactPatchTraceConst d σ Q lam μ =
      let C_σ := fun i : Fin 2 ↦
        ((d : ℝ) + 1) * σ i * (|lam i| * Real.sqrt d + 2 * |μ i|) ^ 2 *
          max (((d : ℝ) + 1) * Q i) 1
      let C_u := fun i : Fin 2 ↦
        ((d : ℝ) + 1) * σ i * max (((d : ℝ) + 1) * Q i) 1
      max (max (C_σ 0) (C_σ 1)) (max (2 * max (C_u 0) (C_u 1)) 2) := rfl

/-- `contactPatchTraceConst` is always nonnegative. -/
theorem contactPatchTraceConst_nonneg (d : ℕ) (σ Q lam μ : Fin 2 → ℝ) :
    0 ≤ contactPatchTraceConst d σ Q lam μ :=
  le_trans (by norm_num) ((le_max_right _ _).trans (le_max_right _ _))

/-- Explicit mesh-independent convergence-rate constant in Case 1 (`a₀ = 0`), depending solely on
`(d, σ, Q, lam, μ, γ₀, C_inv, C_interp)`. -/
@[expose]
def convergenceRateConstCase1 (d : ℕ) (σ Q lam μ : Fin 2 → ℝ)
    (γ₀ C_inv C_interp : ℝ) : ℝ :=
  let C_best := max (1 / 2 - 3 * C_inv * γ₀⁻¹)⁻¹ 2 * max (1 + 3 * C_inv) 2
  let C_patch := contactPatchTraceConst d σ Q lam μ
  C_best * ((1 + γ₀⁻¹) * C_interp +
    C_patch * (2 * γ₀⁻¹ * C_interp + 2 * γ₀ * C_interp) + C_patch * (γ₀ * C_interp))

/-- Definitional unfolding of `convergenceRateConstCase1`. -/
theorem convergenceRateConstCase1_def (d : ℕ) (σ Q lam μ : Fin 2 → ℝ)
    (γ₀ C_inv C_interp : ℝ) :
    convergenceRateConstCase1 d σ Q lam μ γ₀ C_inv C_interp =
      let C_best := max (1 / 2 - 3 * C_inv * γ₀⁻¹)⁻¹ 2 * max (1 + 3 * C_inv) 2
      let C_patch := contactPatchTraceConst d σ Q lam μ
      C_best * ((1 + γ₀⁻¹) * C_interp +
        C_patch * (2 * γ₀⁻¹ * C_interp + 2 * γ₀ * C_interp) + C_patch * (γ₀ * C_interp)) := rfl

/-- `convergenceRateConstCase1` is nonnegative whenever `0 < γ₀` and `0 ≤ C_interp`. -/
theorem convergenceRateConstCase1_nonneg (d : ℕ) (σ Q lam μ : Fin 2 → ℝ)
    {γ₀ C_inv C_interp : ℝ} (hγ : 0 < γ₀) (hCi : 0 ≤ C_interp) :
    0 ≤ convergenceRateConstCase1 d σ Q lam μ γ₀ C_inv C_interp := by
  have hCb : 0 ≤ max (1 / 2 - 3 * C_inv * γ₀⁻¹)⁻¹ 2 * max (1 + 3 * C_inv) 2 :=
    mul_nonneg (le_trans (by norm_num) (le_max_right _ _))
      (le_trans (by norm_num) (le_max_right _ _))
  have hCp := contactPatchTraceConst_nonneg d σ Q lam μ
  dsimp only [convergenceRateConstCase1]
  exact mul_nonneg hCb (by positivity)

/-- Explicit mesh-independent convergence-rate constant in Case 2 (`I_a = {0, 1, 2}`), depending
solely on `(d, σ, Q, lam, μ, ‖a₀‖, γ₀, C_inv, C_interp)`. -/
@[expose]
def convergenceRateConstCase2 (d : ℕ) (σ Q lam μ : Fin 2 → ℝ)
    (norm_a₀ γ₀ C_inv C_interp : ℝ) : ℝ :=
  let C_best := max (1 / 2 - 3 * C_inv * γ₀⁻¹)⁻¹ 2 * max (1 + 3 * C_inv) 2
  let C_patch := contactPatchTraceConst d σ Q lam μ
  C_best * ((1 + γ₀⁻¹) * (norm_a₀ * C_interp + C_interp) +
    C_patch * (2 * γ₀⁻¹ * C_interp + 2 * γ₀ * C_interp) + C_patch * (γ₀ * C_interp))

/-- Definitional unfolding of `convergenceRateConstCase2`. -/
theorem convergenceRateConstCase2_def (d : ℕ) (σ Q lam μ : Fin 2 → ℝ)
    (norm_a₀ γ₀ C_inv C_interp : ℝ) :
    convergenceRateConstCase2 d σ Q lam μ norm_a₀ γ₀ C_inv C_interp =
      let C_best := max (1 / 2 - 3 * C_inv * γ₀⁻¹)⁻¹ 2 * max (1 + 3 * C_inv) 2
      let C_patch := contactPatchTraceConst d σ Q lam μ
      C_best * ((1 + γ₀⁻¹) * (norm_a₀ * C_interp + C_interp) +
        C_patch * (2 * γ₀⁻¹ * C_interp + 2 * γ₀ * C_interp) + C_patch * (γ₀ * C_interp)) := rfl

/-- `convergenceRateConstCase2` is nonnegative whenever `0 ≤ norm_a₀`, `0 < γ₀`, and
`0 ≤ C_interp`. -/
theorem convergenceRateConstCase2_nonneg (d : ℕ) (σ Q lam μ : Fin 2 → ℝ)
    {norm_a₀ γ₀ C_inv C_interp : ℝ} (hna : 0 ≤ norm_a₀) (hγ : 0 < γ₀) (hCi : 0 ≤ C_interp) :
    0 ≤ convergenceRateConstCase2 d σ Q lam μ norm_a₀ γ₀ C_inv C_interp := by
  have hCb : 0 ≤ max (1 / 2 - 3 * C_inv * γ₀⁻¹)⁻¹ 2 * max (1 + 3 * C_inv) 2 :=
    mul_nonneg (le_trans (by norm_num) (le_max_right _ _))
      (le_trans (by norm_num) (le_max_right _ _))
  have hCp := contactPatchTraceConst_nonneg d σ Q lam μ
  dsimp only [convergenceRateConstCase2]
  exact mul_nonneg hCb (by positivity)

end RateConstants

section ContactPatchEstimates

variable {d : ℕ} [NeZero d]

/-- **Contact-patch boundary trace decomposition** on two-body conforming simplicial meshes with
explicit mesh-independent constant `contactPatchTraceConst d σ Q lam μ`: combines
`contactPatch_normalStress_trace_le` and `contactPatch_normalJump_trace_le` (both proved via
`simplexFace_continuous_trace_bound`) with the jump triangle inequality to bound the Nitsche
best-approximation boundary terms by bulk Lebesgue integrals over `contactPatchSimplices (Γ_C i)`
plus hybrid `L^2` jump terms. -/
theorem contact_patch_trace_bound [DecidableEq MeshSimplex[d]]
    {V₀ : Type*} {V : Fin 2 → Type*}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {Ω : Fin 2 → Set Euc[d]} {mesh : Fin 2 → Finset MeshSimplex[d]} {σ Q : Fin 2 → ℝ}
    (hmesh : ∀ i : Fin 2, FiniteElement.IsConformingMesh (Ω i) (mesh i) (σ i) (Q i))
    {Γ_C : Fin 2 → Finset (MeshSimplex[d] × Fin (d + 1))}
    (hΓC : ∀ i : Fin 2, Γ_C i ⊆ FiniteElement.boundaryMeshFacets (Ω i) (mesh i))
    (lam μ : Fin 2 → ℝ)
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (conformingContactMeasure (Γ_C i)))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (conformingContactMeasure (Γ_C i)))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (conformingContactMeasure (Γ_C i)))
    {γ₀ : ℝ} (hγ : 0 < γ₀)
    (θ : ProductDisp V₀ V)
    {θ_cell : ∀ _ : Fin 2, MeshSimplex[d] → Euc[d] → Euc[d]}
    (hθ_c2 : ∀ (i : Fin 2) (T : MeshSimplex[d]),
      T ∈ contactPatchSimplices (Γ_C i) → ContDiff ℝ 2 (θ_cell i T))
    (hσ_rep : ∀ (i : Fin 2), ∀ b ∈ Γ_C i,
      ∀ᵐ x ∂(μHE[d - 1]).restrict (FiniteElement.simplexFace b.1 b.2),
        |σn i (θ.snd i) x| ≤ |scalarNormalStress (lam i) (μ i)
          (FiniteElement.simplexOutwardNormal b.1 b.2) (cellJacMat (θ_cell i b.1) x)|)
    (hj_rep : ∀ (i : Fin 2), ∀ b ∈ Γ_C i,
      ∀ᵐ x ∂(μHE[d - 1]).restrict (FiniteElement.simplexFace b.1 b.2),
        |jumpBody i (θ.snd i) x| ≤ ‖θ_cell i b.1 x‖) :
    let h := fun i : Fin 2 ↦ FiniteElement.simplexMeshDiam (mesh i)
    let μC := fun i : Fin 2 ↦ conformingContactMeasure (Γ_C i)
    ∑ i : Fin 2,
        (γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i (θ.snd i)) +
          γ₀ * meshBoundaryNormSq (h i) (1 / 2) (jumpDisp μC jumpHybrid jumpBody i θ)) ≤
      contactPatchTraceConst d σ Q lam μ * ∑ i : Fin 2,
        (γ₀⁻¹ * (contactPatchGradSq (Γ_C i) (θ_cell i) +
            (h i) ^ 2 * contactPatchHessSq (Γ_C i) (θ_cell i)) +
          γ₀ * ((h i)⁻¹ ^ 2 * contactPatchL2Sq (Γ_C i) (θ_cell i) +
            contactPatchGradSq (Γ_C i) (θ_cell i)) +
          γ₀ * (h i)⁻¹ * ‖jumpHybrid i θ.fst‖ ^ 2) := by
  intro h μC
  let C_σ_i : Fin 2 → ℝ := fun i ↦
    ((d : ℝ) + 1) * σ i * (|lam i| * Real.sqrt d + 2 * |μ i|) ^ 2 * max (((d : ℝ) + 1) * Q i) 1
  let C_u_i : Fin 2 → ℝ := fun i ↦
    ((d : ℝ) + 1) * σ i * max (((d : ℝ) + 1) * Q i) 1
  let C_patch : ℝ := contactPatchTraceConst d σ Q lam μ
  change _ ≤ C_patch * _
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hh_pos : 0 < h i := (hmesh i).simplexMeshDiam_pos
  have hσ_bd := contactPatch_normalStress_trace_le (hmesh i) (hΓC i) (lam i) (μ i)
    (hθ_c2 i) (hσ_rep i)
  have hj_bd := contactPatch_normalJump_trace_le (hmesh i) (hΓC i)
    (fun T hT ↦ (hθ_c2 i T hT).of_le one_le_two) (hj_rep i)
  have hCσ_le : C_σ_i i ≤ C_patch := by
    fin_cases i
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_left _ _)
  have hCu_le : 2 * C_u_i i ≤ C_patch := by
    have hi : C_u_i i ≤ max (C_u_i 0) (C_u_i 1) := by
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    exact (mul_le_mul_of_nonneg_left hi zero_le_two).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have h2_le : (2 : ℝ) ≤ C_patch := (le_max_right _ _).trans (le_max_right _ _)
  have hG_nn := contactPatchGradSq_nonneg (Γ_C i) (θ_cell i)
  have hH_nn := mul_nonneg (sq_nonneg (h i)) (contactPatchHessSq_nonneg (Γ_C i) (θ_cell i))
  have hL_nn := mul_nonneg (sq_nonneg (h i)⁻¹) (contactPatchL2Sq_nonneg (Γ_C i) (θ_cell i))
  have hterm1 : γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i (θ.snd i)) ≤
      C_patch * (γ₀⁻¹ * (contactPatchGradSq (Γ_C i) (θ_cell i) +
        (h i) ^ 2 * contactPatchHessSq (Γ_C i) (θ_cell i))) := by
    calc
      γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i (θ.snd i))
        ≤ γ₀⁻¹ * (C_σ_i i * (contactPatchGradSq (Γ_C i) (θ_cell i) +
            (h i) ^ 2 * contactPatchHessSq (Γ_C i) (θ_cell i))) :=
          mul_le_mul_of_nonneg_left hσ_bd (inv_nonneg.mpr hγ.le)
      _ ≤ γ₀⁻¹ * (C_patch * (contactPatchGradSq (Γ_C i) (θ_cell i) +
            (h i) ^ 2 * contactPatchHessSq (Γ_C i) (θ_cell i))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hCσ_le (add_nonneg hG_nn hH_nn))
            (inv_nonneg.mpr hγ.le)
      _ = C_patch * (γ₀⁻¹ * (contactPatchGradSq (Γ_C i) (θ_cell i) +
            (h i) ^ 2 * contactPatchHessSq (Γ_C i) (θ_cell i))) := by ring
  have hjump_split :
      meshBoundaryNormSq (h i) (1 / 2) (jumpDisp μC jumpHybrid jumpBody i θ) ≤
        2 * meshBoundaryNormSq (h i) (1 / 2) (jumpBody i (θ.snd i)) +
          2 * (h i)⁻¹ * ‖jumpHybrid i θ.fst‖ ^ 2 := by
    rw [jumpDisp_def, meshBoundaryNormSq_half, meshBoundaryNormSq_half]
    have hsq : ‖jumpHybrid i θ.fst - jumpBody i (θ.snd i)‖ ^ 2 ≤
        2 * ‖jumpBody i (θ.snd i)‖ ^ 2 + 2 * ‖jumpHybrid i θ.fst‖ ^ 2 := by
      have hn := norm_sub_le (jumpHybrid i θ.fst) (jumpBody i (θ.snd i))
      have hp := pow_le_pow_left₀ (norm_nonneg _) hn 2
      have hp2 : (‖jumpHybrid i θ.fst‖ + ‖jumpBody i (θ.snd i)‖) ^ 2 ≤
          2 * ‖jumpBody i (θ.snd i)‖ ^ 2 + 2 * ‖jumpHybrid i θ.fst‖ ^ 2 := by
        nlinarith [sq_nonneg (‖jumpHybrid i θ.fst‖ - ‖jumpBody i (θ.snd i)‖)]
      exact hp.trans hp2
    calc
      (h i)⁻¹ * ‖jumpHybrid i θ.fst - jumpBody i (θ.snd i)‖ ^ 2
        ≤ (h i)⁻¹ * (2 * ‖jumpBody i (θ.snd i)‖ ^ 2 + 2 * ‖jumpHybrid i θ.fst‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hh_pos.le)
      _ = 2 * ((h i)⁻¹ * ‖jumpBody i (θ.snd i)‖ ^ 2) +
            2 * (h i)⁻¹ * ‖jumpHybrid i θ.fst‖ ^ 2 := by ring
  have hterm2 : γ₀ * meshBoundaryNormSq (h i) (1 / 2) (jumpDisp μC jumpHybrid jumpBody i θ) ≤
      C_patch * (γ₀ * ((h i)⁻¹ ^ 2 * contactPatchL2Sq (Γ_C i) (θ_cell i) +
        contactPatchGradSq (Γ_C i) (θ_cell i))) +
      C_patch * (γ₀ * (h i)⁻¹ * ‖jumpHybrid i θ.fst‖ ^ 2) := by
    have hb_body : 2 * γ₀ * meshBoundaryNormSq (h i) (1 / 2) (jumpBody i (θ.snd i)) ≤
        C_patch * (γ₀ * ((h i)⁻¹ ^ 2 * contactPatchL2Sq (Γ_C i) (θ_cell i) +
          contactPatchGradSq (Γ_C i) (θ_cell i))) := by
      calc
        2 * γ₀ * meshBoundaryNormSq (h i) (1 / 2) (jumpBody i (θ.snd i))
          ≤ 2 * γ₀ * (C_u_i i * ((h i)⁻¹ ^ 2 * contactPatchL2Sq (Γ_C i) (θ_cell i) +
              contactPatchGradSq (Γ_C i) (θ_cell i))) :=
            mul_le_mul_of_nonneg_left hj_bd (by positivity)
        _ = (2 * C_u_i i) * (γ₀ * ((h i)⁻¹ ^ 2 * contactPatchL2Sq (Γ_C i) (θ_cell i) +
              contactPatchGradSq (Γ_C i) (θ_cell i))) := by ring
        _ ≤ C_patch * (γ₀ * ((h i)⁻¹ ^ 2 * contactPatchL2Sq (Γ_C i) (θ_cell i) +
              contactPatchGradSq (Γ_C i) (θ_cell i))) :=
            mul_le_mul_of_nonneg_right hCu_le (mul_nonneg hγ.le (add_nonneg hL_nn hG_nn))
    have hb_hyb : 2 * (γ₀ * (h i)⁻¹ * ‖jumpHybrid i θ.fst‖ ^ 2) ≤
        C_patch * (γ₀ * (h i)⁻¹ * ‖jumpHybrid i θ.fst‖ ^ 2) :=
      mul_le_mul_of_nonneg_right h2_le
        (mul_nonneg (mul_nonneg hγ.le (inv_nonneg.mpr hh_pos.le)) (sq_nonneg _))
    have hsplit_γ := mul_le_mul_of_nonneg_left hjump_split hγ.le
    linarith [hsplit_γ, hb_body, hb_hyb]
  linarith [hterm1, hterm2]

/-! ### 3. Optimal Convergence Rates from Bulk Interpolation Error Bounds -/

omit [NeZero d] in
private lemma contactPatch_interp_bound [DecidableEq MeshSimplex[d]]
    {Γ_C : Fin 2 → Finset (MeshSimplex[d] × Fin (d + 1))}
    {θ_cell : ∀ _ : Fin 2, MeshSimplex[d] → Euc[d] → Euc[d]}
    {h : Fin 2 → ℝ} (hh_pos : ∀ i : Fin 2, 0 < h i)
    {γ₀ h₀ C_interp : ℝ} (hγ : 0 < γ₀)
    {p₀ : ℕ} {p : Fin 2 → ℕ} {hybSq : Fin 2 → ℝ}
    (herr_L2_patch : ∀ i : Fin 2,
      contactPatchL2Sq (Γ_C i) (θ_cell i) ≤ C_interp * h i ^ (2 * p i + 2))
    (herr_H1_patch : ∀ i : Fin 2,
      contactPatchGradSq (Γ_C i) (θ_cell i) ≤ C_interp * h i ^ (2 * p i))
    (herr_H2_patch : ∀ i : Fin 2,
      h i ^ 2 * contactPatchHessSq (Γ_C i) (θ_cell i) ≤ C_interp * h i ^ (2 * p i))
    (herr_jump_hyb : ∀ i : Fin 2, hybSq i ≤ C_interp * h₀ ^ (2 * p₀ + 2)) :
    ∑ i : Fin 2,
        (γ₀⁻¹ * (contactPatchGradSq (Γ_C i) (θ_cell i) +
            (h i) ^ 2 * contactPatchHessSq (Γ_C i) (θ_cell i)) +
          γ₀ * ((h i)⁻¹ ^ 2 * contactPatchL2Sq (Γ_C i) (θ_cell i) +
            contactPatchGradSq (Γ_C i) (θ_cell i)) +
          γ₀ * (h i)⁻¹ * hybSq i) ≤
      (2 * γ₀⁻¹ * C_interp + 2 * γ₀ * C_interp) * (∑ i : Fin 2, h i ^ (2 * p i)) +
        (γ₀ * C_interp) * (∑ i : Fin 2, h₀ ^ (2 * p₀ + 1) * (h₀ / h i)) := by
  have hpt :
      ∑ i : Fin 2,
          (γ₀⁻¹ * (contactPatchGradSq (Γ_C i) (θ_cell i) +
              (h i) ^ 2 * contactPatchHessSq (Γ_C i) (θ_cell i)) +
            γ₀ * ((h i)⁻¹ ^ 2 * contactPatchL2Sq (Γ_C i) (θ_cell i) +
              contactPatchGradSq (Γ_C i) (θ_cell i)) +
            γ₀ * (h i)⁻¹ * hybSq i) ≤
        ∑ i : Fin 2,
          ((2 * γ₀⁻¹ * C_interp + 2 * γ₀ * C_interp) * h i ^ (2 * p i) +
            (γ₀ * C_interp) * (h₀ ^ (2 * p₀ + 1) * (h₀ / h i))) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hhi_ne : h i ≠ 0 := (hh_pos i).ne'
    have hb_L2 : (h i)⁻¹ ^ 2 * contactPatchL2Sq (Γ_C i) (θ_cell i) ≤
        C_interp * h i ^ (2 * p i) := by
      calc
        (h i)⁻¹ ^ 2 * contactPatchL2Sq (Γ_C i) (θ_cell i)
          ≤ (h i)⁻¹ ^ 2 * (C_interp * h i ^ (2 * p i + 2)) :=
            mul_le_mul_of_nonneg_left (herr_L2_patch i) (sq_nonneg _)
        _ = C_interp * (h i ^ (2 * p i) * ((h i)⁻¹ ^ 2 * h i ^ 2)) := by
            rw [pow_add]; ring
        _ = C_interp * h i ^ (2 * p i) := by
            rw [← mul_pow, inv_mul_cancel₀ hhi_ne, one_pow, mul_one]
    have hb_σ : γ₀⁻¹ * (contactPatchGradSq (Γ_C i) (θ_cell i) +
          (h i) ^ 2 * contactPatchHessSq (Γ_C i) (θ_cell i)) ≤
        2 * γ₀⁻¹ * C_interp * h i ^ (2 * p i) := by
      have hsum := add_le_add (herr_H1_patch i) (herr_H2_patch i)
      calc
        γ₀⁻¹ * (contactPatchGradSq (Γ_C i) (θ_cell i) +
            (h i) ^ 2 * contactPatchHessSq (Γ_C i) (θ_cell i))
          ≤ γ₀⁻¹ * (C_interp * h i ^ (2 * p i) + C_interp * h i ^ (2 * p i)) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hγ.le)
        _ = 2 * γ₀⁻¹ * C_interp * h i ^ (2 * p i) := by ring
    have hb_u : γ₀ * ((h i)⁻¹ ^ 2 * contactPatchL2Sq (Γ_C i) (θ_cell i) +
          contactPatchGradSq (Γ_C i) (θ_cell i)) ≤
        2 * γ₀ * C_interp * h i ^ (2 * p i) := by
      have hsum := add_le_add hb_L2 (herr_H1_patch i)
      calc
        γ₀ * ((h i)⁻¹ ^ 2 * contactPatchL2Sq (Γ_C i) (θ_cell i) +
            contactPatchGradSq (Γ_C i) (θ_cell i))
          ≤ γ₀ * (C_interp * h i ^ (2 * p i) + C_interp * h i ^ (2 * p i)) :=
            mul_le_mul_of_nonneg_left hsum hγ.le
        _ = 2 * γ₀ * C_interp * h i ^ (2 * p i) := by ring
    have hb_hyb : γ₀ * (h i)⁻¹ * hybSq i ≤
        γ₀ * C_interp * (h₀ ^ (2 * p₀ + 1) * (h₀ / h i)) := by
      have hid : h₀ ^ (2 * p₀ + 1) * (h₀ / h i) = (h i)⁻¹ * h₀ ^ (2 * p₀ + 2) := by
        rw [show 2 * p₀ + 2 = (2 * p₀ + 1) + 1 by omega, pow_succ h₀ (2 * p₀ + 1), div_eq_mul_inv]
        ring
      rw [hid]
      calc
        γ₀ * (h i)⁻¹ * hybSq i
          ≤ γ₀ * (h i)⁻¹ * (C_interp * h₀ ^ (2 * p₀ + 2)) :=
            mul_le_mul_of_nonneg_left (herr_jump_hyb i)
              (mul_nonneg hγ.le (inv_nonneg.mpr (hh_pos i).le))
        _ = γ₀ * C_interp * ((h i)⁻¹ * h₀ ^ (2 * p₀ + 2)) := by ring
    linarith [hb_σ, hb_u, hb_hyb]
  have hsplit :
      ∑ i : Fin 2,
          ((2 * γ₀⁻¹ * C_interp + 2 * γ₀ * C_interp) * h i ^ (2 * p i) +
            (γ₀ * C_interp) * (h₀ ^ (2 * p₀ + 1) * (h₀ / h i))) =
        (2 * γ₀⁻¹ * C_interp + 2 * γ₀ * C_interp) * (∑ i : Fin 2, h i ^ (2 * p i)) +
          (γ₀ * C_interp) * (∑ i : Fin 2, h₀ ^ (2 * p₀ + 1) * (h₀ / h i)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  exact hpt.trans_eq hsplit

/-- **Optimal convergence rate in Case 1** (`a₀ = 0`, `I_a = {1, 2}`): combining
`best_approximation_estimate` with `contact_patch_trace_bound` on `(σ, Q)`-conforming simplicial
meshes derives the optimal rate
`‖u - u_h‖_a^2 + ∑_i γ₀⁻¹ * ‖S_i(u) - S_i(u_h)‖_{H_h^{-1/2}}^2 ≤
  convergenceRateConstCase1 d σ Q lam μ γ₀ C_inv C_interp *
    (∑_i h₀^{2 p₀ + 1} (h₀ / h_i) + ∑_i h_i^{2 p_i})`
directly from bulk elementwise interpolation error bounds (`L²`, `H¹`, `H²` on
`contactPatchSimplices (Γ_C i)` and bulk energy error `aBody`) and hybrid `L²` error. -/
theorem optimal_convergence_rate_case1 [DecidableEq MeshSimplex[d]]
    {V₀ : Type*} {V : Fin 2 → Type*}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {Ω : Fin 2 → Set Euc[d]} {mesh : Fin 2 → Finset MeshSimplex[d]} {σ Q : Fin 2 → ℝ}
    (hmesh : ∀ i : Fin 2, FiniteElement.IsConformingMesh (Ω i) (mesh i) (σ i) (Q i))
    {Γ_C : Fin 2 → Finset (MeshSimplex[d] × Fin (d + 1))}
    (hΓC : ∀ i : Fin 2, Γ_C i ⊆ FiniteElement.boundaryMeshFacets (Ω i) (mesh i))
    (lam μ : Fin 2 → ℝ)
    (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ) (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (conformingContactMeasure (Γ_C i)))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (conformingContactMeasure (Γ_C i)))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (conformingContactMeasure (Γ_C i)))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (conformingContactMeasure (Γ_C i))) {γ₀ C_inv : ℝ}
    (hγ : 0 < γ₀) (hC_nn : 0 ≤ C_inv) (hC_lt : 6 * C_inv < γ₀)
    {h₀ : ℝ} (hh₀ : 0 < h₀)
    (mode : Fin 2 → ConstraintMode) (p₀ : ℕ) (p : Fin 2 → ℕ)
    (haBody_symm : ∀ i x y, aBody i x y = aBody i y x)
    (haBody_nn : ∀ i x, 0 ≤ aBody i x x)
    (hinv : ∀ w ∈ discreteProductSubmodule Vh₀ Vh,
      stressSeminormSq (fun i ↦ conformingContactMeasure (Γ_C i)) σn γ₀
        (fun i ↦ FiniteElement.simplexMeshDiam (mesh i)) w ≤
        C_inv * γ₀⁻¹ * activeEnergyNormSq .case1 a₀ aBody w)
    {u u_h v_h : ProductDisp V₀ V}
    (hu_h : u_h ∈ discreteProductSubmodule Vh₀ Vh)
    (hv_h : v_h ∈ discreteProductSubmodule Vh₀ Vh)
    (hu_sol : ∀ v ∈ discreteProductSubmodule Vh₀ Vh,
      formA (fun i ↦ conformingContactMeasure (Γ_C i)) .case1 a₀ aBody σn jumpHybrid jumpBody ρ γ₀
        (fun i ↦ FiniteElement.simplexMeshDiam (mesh i)) mode u v = formL l₀ lBody v)
    (huh_sol : ∀ v ∈ discreteProductSubmodule Vh₀ Vh,
      formA (fun i ↦ conformingContactMeasure (Γ_C i)) .case1 a₀ aBody σn jumpHybrid jumpBody ρ γ₀
        (fun i ↦ FiniteElement.simplexMeshDiam (mesh i)) mode u_h v = formL l₀ lBody v)
    {θ_cell : ∀ _ : Fin 2, MeshSimplex[d] → Euc[d] → Euc[d]}
    (hθ_c2 : ∀ (i : Fin 2) (T : MeshSimplex[d]),
      T ∈ contactPatchSimplices (Γ_C i) → ContDiff ℝ 2 (θ_cell i T))
    (hσ_rep : ∀ (i : Fin 2), ∀ b ∈ Γ_C i,
      ∀ᵐ x ∂(μHE[d - 1]).restrict (FiniteElement.simplexFace b.1 b.2),
        |σn i ((u - v_h).snd i) x| ≤ |scalarNormalStress (lam i) (μ i)
          (FiniteElement.simplexOutwardNormal b.1 b.2) (cellJacMat (θ_cell i b.1) x)|)
    (hj_rep : ∀ (i : Fin 2), ∀ b ∈ Γ_C i,
      ∀ᵐ x ∂(μHE[d - 1]).restrict (FiniteElement.simplexFace b.1 b.2),
        |jumpBody i ((u - v_h).snd i) x| ≤ ‖θ_cell i b.1 x‖)
    {C_interp : ℝ} (hCi : 0 ≤ C_interp)
    (herr_a : activeEnergyNormSq .case1 a₀ aBody (u - v_h) ≤
      C_interp * ∑ i : Fin 2, FiniteElement.simplexMeshDiam (mesh i) ^ (2 * p i))
    (herr_L2_patch : ∀ i : Fin 2,
      contactPatchL2Sq (Γ_C i) (θ_cell i) ≤
        C_interp * FiniteElement.simplexMeshDiam (mesh i) ^ (2 * p i + 2))
    (herr_H1_patch : ∀ i : Fin 2,
      contactPatchGradSq (Γ_C i) (θ_cell i) ≤
        C_interp * FiniteElement.simplexMeshDiam (mesh i) ^ (2 * p i))
    (herr_H2_patch : ∀ i : Fin 2,
      FiniteElement.simplexMeshDiam (mesh i) ^ 2 * contactPatchHessSq (Γ_C i) (θ_cell i) ≤
        C_interp * FiniteElement.simplexMeshDiam (mesh i) ^ (2 * p i))
    (herr_jump_hyb : ∀ i : Fin 2,
      ‖jumpHybrid i (u - v_h).fst‖ ^ 2 ≤ C_interp * h₀ ^ (2 * p₀ + 2)) :
    let h := fun i : Fin 2 ↦ FiniteElement.simplexMeshDiam (mesh i)
    let μC := fun i : Fin 2 ↦ conformingContactMeasure (Γ_C i)
    activeEnergyNormSq .case1 a₀ aBody (u - u_h) +
        ∑ i : Fin 2,
          γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
            (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u -
              nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h) ≤
      convergenceRateConstCase1 d σ Q lam μ γ₀ C_inv C_interp *
        (∑ i : Fin 2, h₀ ^ (2 * p₀ + 1) * (h₀ / h i) + ∑ i : Fin 2, h i ^ (2 * p i)) := by
  intro h μC
  have hh_pos : ∀ i : Fin 2, 0 < h i := fun i ↦ (hmesh i).simplexMeshDiam_pos
  let C_best := max (1 / 2 - 3 * C_inv * γ₀⁻¹)⁻¹ 2 * max (1 + 3 * C_inv) 2
  have hC_best_nn : 0 ≤ C_best := mul_nonneg (le_trans (by norm_num) (le_max_right _ _))
    (le_trans (by norm_num) (le_max_right _ _))
  have hbest := best_approximation_estimate μC .case1 a₀ aBody l₀ lBody Vh₀ Vh σn jumpHybrid
    jumpBody ρ hγ hC_nn hC_lt hh_pos mode (fun hc ↦ by cases hc) (fun hc ↦ by cases hc)
    haBody_symm haBody_nn hinv hu_h hu_sol huh_sol hv_h
  let C_patch := contactPatchTraceConst d σ Q lam μ
  have hCp_nn : 0 ≤ C_patch := contactPatchTraceConst_nonneg d σ Q lam μ
  have hpatch := contact_patch_trace_bound hmesh hΓC lam μ σn jumpHybrid
    jumpBody hγ (u - v_h) hθ_c2 hσ_rep hj_rep
  have hpatch_interp := contactPatch_interp_bound hh_pos hγ herr_L2_patch herr_H1_patch
    herr_H2_patch herr_jump_hyb
  let A_const := (1 + γ₀⁻¹) * C_interp + C_patch * (2 * γ₀⁻¹ * C_interp + 2 * γ₀ * C_interp) +
    C_patch * (γ₀ * C_interp)
  change _ ≤ (C_best * A_const) * _
  have hS1_nn : 0 ≤ ∑ i : Fin 2, h₀ ^ (2 * p₀ + 1) * (h₀ / h i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hh₀.le _) (div_nonneg hh₀.le (hh_pos i).le)
  have hS2_nn : 0 ≤ ∑ i : Fin 2, h i ^ (2 * p i) :=
    Finset.sum_nonneg fun i _ ↦ pow_nonneg (hh_pos i).le _
  have hrhs :
      (1 + γ₀⁻¹) * activeEnergyNormSq .case1 a₀ aBody (u - v_h) +
          ∑ i : Fin 2,
            (γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i ((u - v_h).snd i)) +
              γ₀ * meshBoundaryNormSq (h i) (1 / 2)
                (jumpDisp μC jumpHybrid jumpBody i (u - v_h))) ≤
        A_const * (∑ i : Fin 2, h₀ ^ (2 * p₀ + 1) * (h₀ / h i) + ∑ i : Fin 2, h i ^ (2 * p i)) := by
    have ha_bd : (1 + γ₀⁻¹) * activeEnergyNormSq .case1 a₀ aBody (u - v_h) ≤
        (1 + γ₀⁻¹) * C_interp * ∑ i : Fin 2, h i ^ (2 * p i) := by
      calc
        (1 + γ₀⁻¹) * activeEnergyNormSq .case1 a₀ aBody (u - v_h)
          ≤ (1 + γ₀⁻¹) * (C_interp * ∑ i : Fin 2, h i ^ (2 * p i)) :=
            mul_le_mul_of_nonneg_left herr_a (add_nonneg zero_le_one (inv_nonneg.mpr hγ.le))
        _ = (1 + γ₀⁻¹) * C_interp * ∑ i : Fin 2, h i ^ (2 * p i) := by ring
    have hbd_tot := hpatch.trans (mul_le_mul_of_nonneg_left hpatch_interp hCp_nn)
    have hle1 : C_patch * (γ₀ * C_interp) ≤ A_const := by
      have h0 : 0 ≤ (1 + γ₀⁻¹) * C_interp +
          C_patch * (2 * γ₀⁻¹ * C_interp + 2 * γ₀ * C_interp) := by positivity
      dsimp only [A_const]; linarith
    have hle2 : (1 + γ₀⁻¹) * C_interp +
        C_patch * (2 * γ₀⁻¹ * C_interp + 2 * γ₀ * C_interp) ≤ A_const := by
      have h0 : 0 ≤ C_patch * (γ₀ * C_interp) := by positivity
      dsimp only [A_const]; linarith
    have hm1 := mul_le_mul_of_nonneg_right hle1 hS1_nn
    have hm2 := mul_le_mul_of_nonneg_right hle2 hS2_nn
    linarith [ha_bd, hbd_tot, hm1, hm2]
  have hbest' :
      activeEnergyNormSq .case1 a₀ aBody (u - u_h) +
          ∑ i : Fin 2,
            γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
              (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u -
                nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h) ≤
        C_best *
          ((1 + γ₀⁻¹) * activeEnergyNormSq .case1 a₀ aBody (u - v_h) +
            ∑ i : Fin 2,
              (γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i ((u - v_h).snd i)) +
                γ₀ * meshBoundaryNormSq (h i) (1 / 2)
                  (jumpDisp μC jumpHybrid jumpBody i (u - v_h)))) := by
    simpa only [C_best, mul_assoc] using hbest
  have htot := hbest'.trans (mul_le_mul_of_nonneg_left hrhs hC_best_nn)
  simpa only [mul_assoc] using htot

/-- **Optimal convergence rate in Case 2** (`I_a = {0, 1, 2}`): when `a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ` is
continuous on `V₀ = H^{s₀}(Ω₀)` (`s₀ ≤ p₀ + 1`) with hybrid `V₀`-norm interpolation bound
`‖(u - v_h).fst‖^2 ≤ C_interp * h₀^{2(p₀ + 1 - s₀)}`, combining `best_approximation_estimate` with
`contact_patch_trace_bound` on `(σ, Q)`-conforming simplicial meshes yields the optimal rate
`‖u - u_h‖_a^2 + ∑_i γ₀⁻¹ * ‖S_i(u) - S_i(u_h)‖_{H_h^{-1/2}}^2 ≤
  convergenceRateConstCase2 d σ Q lam μ ‖a₀‖ γ₀ C_inv C_interp *
    (h₀^{2(p₀ + 1 - s₀)} + ∑_i h₀^{2 p₀ + 1} (h₀ / h_i) + ∑_i h_i^{2 p_i})`
from bulk elementwise interpolation error bounds. -/
theorem optimal_convergence_rate_case2 [DecidableEq MeshSimplex[d]]
    {V₀ : Type*} {V : Fin 2 → Type*}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {Ω : Fin 2 → Set Euc[d]} {mesh : Fin 2 → Finset MeshSimplex[d]} {σ Q : Fin 2 → ℝ}
    (hmesh : ∀ i : Fin 2, FiniteElement.IsConformingMesh (Ω i) (mesh i) (σ i) (Q i))
    {Γ_C : Fin 2 → Finset (MeshSimplex[d] × Fin (d + 1))}
    (hΓC : ∀ i : Fin 2, Γ_C i ⊆ FiniteElement.boundaryMeshFacets (Ω i) (mesh i))
    (lam μ : Fin 2 → ℝ)
    (a₀ : V₀ →L[ℝ] V₀ →L[ℝ] ℝ) (aBody : ∀ i : Fin 2, V i →L[ℝ] V i →L[ℝ] ℝ)
    (l₀ : StrongDual ℝ V₀) (lBody : ∀ i : Fin 2, StrongDual ℝ (V i))
    (Vh₀ : Submodule ℝ V₀) (Vh : ∀ i : Fin 2, Submodule ℝ (V i))
    (σn : ∀ i : Fin 2, V i →ₗ[ℝ] Lp ℝ 2 (conformingContactMeasure (Γ_C i)))
    (jumpHybrid : ∀ i : Fin 2, V₀ →L[ℝ] Lp ℝ 2 (conformingContactMeasure (Γ_C i)))
    (jumpBody : ∀ i : Fin 2, V i →L[ℝ] Lp ℝ 2 (conformingContactMeasure (Γ_C i)))
    (ρ : ∀ i : Fin 2, Lp ℝ 2 (conformingContactMeasure (Γ_C i))) {γ₀ C_inv : ℝ}
    (hγ : 0 < γ₀) (hC_nn : 0 ≤ C_inv) (hC_lt : 6 * C_inv < γ₀)
    {h₀ : ℝ} (hh₀ : 0 < h₀)
    (mode : Fin 2 → ConstraintMode) (p₀ s₀ : ℕ) (hs₀ : s₀ ≤ p₀ + 1) (p : Fin 2 → ℕ)
    (ha₀_symm : ∀ x y : V₀, a₀ x y = a₀ y x)
    (ha₀_nn : ∀ x : V₀, 0 ≤ a₀ x x)
    (haBody_symm : ∀ i x y, aBody i x y = aBody i y x)
    (haBody_nn : ∀ i x, 0 ≤ aBody i x x)
    (hinv : ∀ w ∈ discreteProductSubmodule Vh₀ Vh,
      stressSeminormSq (fun i ↦ conformingContactMeasure (Γ_C i)) σn γ₀
        (fun i ↦ FiniteElement.simplexMeshDiam (mesh i)) w ≤
        C_inv * γ₀⁻¹ * activeEnergyNormSq .case2 a₀ aBody w)
    {u u_h v_h : ProductDisp V₀ V}
    (hu_h : u_h ∈ discreteProductSubmodule Vh₀ Vh)
    (hv_h : v_h ∈ discreteProductSubmodule Vh₀ Vh)
    (hu_sol : ∀ v ∈ discreteProductSubmodule Vh₀ Vh,
      formA (fun i ↦ conformingContactMeasure (Γ_C i)) .case2 a₀ aBody σn jumpHybrid jumpBody ρ γ₀
        (fun i ↦ FiniteElement.simplexMeshDiam (mesh i)) mode u v = formL l₀ lBody v)
    (huh_sol : ∀ v ∈ discreteProductSubmodule Vh₀ Vh,
      formA (fun i ↦ conformingContactMeasure (Γ_C i)) .case2 a₀ aBody σn jumpHybrid jumpBody ρ γ₀
        (fun i ↦ FiniteElement.simplexMeshDiam (mesh i)) mode u_h v = formL l₀ lBody v)
    {θ_cell : ∀ _ : Fin 2, MeshSimplex[d] → Euc[d] → Euc[d]}
    (hθ_c2 : ∀ (i : Fin 2) (T : MeshSimplex[d]),
      T ∈ contactPatchSimplices (Γ_C i) → ContDiff ℝ 2 (θ_cell i T))
    (hσ_rep : ∀ (i : Fin 2), ∀ b ∈ Γ_C i,
      ∀ᵐ x ∂(μHE[d - 1]).restrict (FiniteElement.simplexFace b.1 b.2),
        |σn i ((u - v_h).snd i) x| ≤ |scalarNormalStress (lam i) (μ i)
          (FiniteElement.simplexOutwardNormal b.1 b.2) (cellJacMat (θ_cell i b.1) x)|)
    (hj_rep : ∀ (i : Fin 2), ∀ b ∈ Γ_C i,
      ∀ᵐ x ∂(μHE[d - 1]).restrict (FiniteElement.simplexFace b.1 b.2),
        |jumpBody i ((u - v_h).snd i) x| ≤ ‖θ_cell i b.1 x‖)
    {C_interp : ℝ} (hCi : 0 ≤ C_interp)
    (herr_V0 : ‖(u - v_h).fst‖ ^ 2 ≤ C_interp * h₀ ^ (2 * (p₀ + 1 - s₀)))
    (herr_aBody : ∑ i : Fin 2, aBody i ((u - v_h).snd i) ((u - v_h).snd i) ≤
      C_interp * ∑ i : Fin 2, FiniteElement.simplexMeshDiam (mesh i) ^ (2 * p i))
    (herr_L2_patch : ∀ i : Fin 2,
      contactPatchL2Sq (Γ_C i) (θ_cell i) ≤
        C_interp * FiniteElement.simplexMeshDiam (mesh i) ^ (2 * p i + 2))
    (herr_H1_patch : ∀ i : Fin 2,
      contactPatchGradSq (Γ_C i) (θ_cell i) ≤
        C_interp * FiniteElement.simplexMeshDiam (mesh i) ^ (2 * p i))
    (herr_H2_patch : ∀ i : Fin 2,
      FiniteElement.simplexMeshDiam (mesh i) ^ 2 * contactPatchHessSq (Γ_C i) (θ_cell i) ≤
        C_interp * FiniteElement.simplexMeshDiam (mesh i) ^ (2 * p i))
    (herr_jump_hyb : ∀ i : Fin 2,
      ‖jumpHybrid i (u - v_h).fst‖ ^ 2 ≤ C_interp * h₀ ^ (2 * p₀ + 2)) :
    let h := fun i : Fin 2 ↦ FiniteElement.simplexMeshDiam (mesh i)
    let μC := fun i : Fin 2 ↦ conformingContactMeasure (Γ_C i)
    activeEnergyNormSq .case2 a₀ aBody (u - u_h) +
        ∑ i : Fin 2,
          γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
            (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u -
              nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h) ≤
      convergenceRateConstCase2 d σ Q lam μ ‖a₀‖ γ₀ C_inv C_interp *
        (h₀ ^ (2 * ((p₀ : ℝ) + 1 - (s₀ : ℝ))) +
          ∑ i : Fin 2, h₀ ^ (2 * p₀ + 1) * (h₀ / h i) +
          ∑ i : Fin 2, h i ^ (2 * p i)) := by
  intro h μC
  have hh_pos : ∀ i : Fin 2, 0 < h i := fun i ↦ (hmesh i).simplexMeshDiam_pos
  have hexp_eq : h₀ ^ (2 * (p₀ + 1 - s₀)) = h₀ ^ (2 * ((p₀ : ℝ) + 1 - (s₀ : ℝ))) := by
    rw [← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hs₀, Nat.cast_add, Nat.cast_one]
  let C_best := max (1 / 2 - 3 * C_inv * γ₀⁻¹)⁻¹ 2 * max (1 + 3 * C_inv) 2
  have hC_best_nn : 0 ≤ C_best := mul_nonneg (le_trans (by norm_num) (le_max_right _ _))
    (le_trans (by norm_num) (le_max_right _ _))
  have hbest := best_approximation_estimate μC .case2 a₀ aBody l₀ lBody Vh₀ Vh σn jumpHybrid
    jumpBody ρ hγ hC_nn hC_lt hh_pos mode (fun _ ↦ ha₀_symm) (fun _ ↦ ha₀_nn)
    haBody_symm haBody_nn hinv hu_h hu_sol huh_sol hv_h
  have ha0_cont : a₀ (u - v_h).fst (u - v_h).fst ≤
      ‖a₀‖ * C_interp * h₀ ^ (2 * ((p₀ : ℝ) + 1 - (s₀ : ℝ))) := by
    have h1 : a₀ (u - v_h).fst (u - v_h).fst ≤ ‖a₀‖ * ‖(u - v_h).fst‖ ^ 2 := by
      calc
        a₀ (u - v_h).fst (u - v_h).fst ≤ |a₀ (u - v_h).fst (u - v_h).fst| := le_abs_self _
        _ = ‖a₀ (u - v_h).fst (u - v_h).fst‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖a₀ (u - v_h).fst‖ * ‖(u - v_h).fst‖ := (a₀ (u - v_h).fst).le_opNorm _
        _ ≤ (‖a₀‖ * ‖(u - v_h).fst‖) * ‖(u - v_h).fst‖ :=
            mul_le_mul_of_nonneg_right (a₀.le_opNorm _) (norm_nonneg _)
        _ = ‖a₀‖ * ‖(u - v_h).fst‖ ^ 2 := by ring
    calc
      a₀ (u - v_h).fst (u - v_h).fst ≤ ‖a₀‖ * (C_interp * h₀ ^ (2 * (p₀ + 1 - s₀))) :=
        h1.trans (mul_le_mul_of_nonneg_left herr_V0 (norm_nonneg a₀))
      _ = ‖a₀‖ * C_interp * h₀ ^ (2 * ((p₀ : ℝ) + 1 - (s₀ : ℝ))) := by rw [hexp_eq]; ring
  let C_patch := contactPatchTraceConst d σ Q lam μ
  have hCp_nn : 0 ≤ C_patch := contactPatchTraceConst_nonneg d σ Q lam μ
  have hpatch := contact_patch_trace_bound hmesh hΓC lam μ σn jumpHybrid
    jumpBody hγ (u - v_h) hθ_c2 hσ_rep hj_rep
  have hpatch_interp := contactPatch_interp_bound hh_pos hγ herr_L2_patch herr_H1_patch
    herr_H2_patch herr_jump_hyb
  let A_const := (1 + γ₀⁻¹) * (‖a₀‖ * C_interp + C_interp) +
    C_patch * (2 * γ₀⁻¹ * C_interp + 2 * γ₀ * C_interp) + C_patch * (γ₀ * C_interp)
  change _ ≤ (C_best * A_const) * _
  have hS0_nn : 0 ≤ h₀ ^ (2 * ((p₀ : ℝ) + 1 - (s₀ : ℝ))) := Real.rpow_nonneg hh₀.le _
  have hS1_nn : 0 ≤ ∑ i : Fin 2, h₀ ^ (2 * p₀ + 1) * (h₀ / h i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg hh₀.le _) (div_nonneg hh₀.le (hh_pos i).le)
  have hS2_nn : 0 ≤ ∑ i : Fin 2, h i ^ (2 * p i) :=
    Finset.sum_nonneg fun i _ ↦ pow_nonneg (hh_pos i).le _
  have hrhs :
      (1 + γ₀⁻¹) * activeEnergyNormSq .case2 a₀ aBody (u - v_h) +
          ∑ i : Fin 2,
            (γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i ((u - v_h).snd i)) +
              γ₀ * meshBoundaryNormSq (h i) (1 / 2)
                (jumpDisp μC jumpHybrid jumpBody i (u - v_h))) ≤
        A_const *
          (h₀ ^ (2 * ((p₀ : ℝ) + 1 - (s₀ : ℝ))) +
            ∑ i : Fin 2, h₀ ^ (2 * p₀ + 1) * (h₀ / h i) +
            ∑ i : Fin 2, h i ^ (2 * p i)) := by
    have herr_a : activeEnergyNormSq .case2 a₀ aBody (u - v_h) ≤
        ‖a₀‖ * C_interp * h₀ ^ (2 * ((p₀ : ℝ) + 1 - (s₀ : ℝ))) +
          C_interp * ∑ i : Fin 2, h i ^ (2 * p i) := by
      rw [activeEnergyNormSq_def, activeFormA_case2]
      exact add_le_add ha0_cont herr_aBody
    have ha_bd := mul_le_mul_of_nonneg_left herr_a (add_nonneg zero_le_one (inv_nonneg.mpr hγ.le))
    have hbd_tot := hpatch.trans (mul_le_mul_of_nonneg_left hpatch_interp hCp_nn)
    have hle0 : (1 + γ₀⁻¹) * (‖a₀‖ * C_interp) ≤ A_const := by
      have h0 : 0 ≤ (1 + γ₀⁻¹) * C_interp +
          C_patch * (2 * γ₀⁻¹ * C_interp + 2 * γ₀ * C_interp) +
          C_patch * (γ₀ * C_interp) := by positivity
      dsimp only [A_const]; linarith
    have hle1 : C_patch * (γ₀ * C_interp) ≤ A_const := by
      have h0 : 0 ≤ (1 + γ₀⁻¹) * (‖a₀‖ * C_interp + C_interp) +
          C_patch * (2 * γ₀⁻¹ * C_interp + 2 * γ₀ * C_interp) := by positivity
      dsimp only [A_const]; linarith
    have hle2 : (1 + γ₀⁻¹) * C_interp +
        C_patch * (2 * γ₀⁻¹ * C_interp + 2 * γ₀ * C_interp) ≤ A_const := by
      have h0 : 0 ≤ (1 + γ₀⁻¹) * (‖a₀‖ * C_interp) + C_patch * (γ₀ * C_interp) := by positivity
      dsimp only [A_const]; linarith
    have hm0 := mul_le_mul_of_nonneg_right hle0 hS0_nn
    have hm1 := mul_le_mul_of_nonneg_right hle1 hS1_nn
    have hm2 := mul_le_mul_of_nonneg_right hle2 hS2_nn
    linarith [ha_bd, hbd_tot, hm0, hm1, hm2]
  have hbest' :
      activeEnergyNormSq .case2 a₀ aBody (u - u_h) +
          ∑ i : Fin 2,
            γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2))
              (nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u -
                nitscheStressOp μC σn jumpHybrid jumpBody ρ γ₀ h mode i u_h) ≤
        C_best *
          ((1 + γ₀⁻¹) * activeEnergyNormSq .case2 a₀ aBody (u - v_h) +
            ∑ i : Fin 2,
              (γ₀⁻¹ * meshBoundaryNormSq (h i) (-(1 / 2)) (σn i ((u - v_h).snd i)) +
                γ₀ * meshBoundaryNormSq (h i) (1 / 2)
                  (jumpDisp μC jumpHybrid jumpBody i (u - v_h)))) := by
    simpa only [C_best, mul_assoc] using hbest
  have htot := hbest'.trans (mul_le_mul_of_nonneg_left hrhs hC_best_nn)
  simpa only [mul_assoc] using htot

end ContactPatchEstimates

end Papers.arxiv_2501_16882

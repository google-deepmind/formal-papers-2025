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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Geometry.Euclidean.Volume.Sphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tangential Differential Calculus and Membrane Shell Interface Model

This module formalizes the tangential differential calculus and linear membrane shell interface
constitutive model from Section 4.2.2 of Burman, Hansbo, and Larson, *Hybridized Augmented
Lagrangian Methods for Contact Problems* (`arXiv:2501.16882v1`), proved in Lean with standard
axioms.

## Main declarations

* `Papers.arxiv_2501_16882.tangentProjMat`, `Papers.arxiv_2501_16882.tangentProjCLM`:
  orthogonal tangent-plane projector `P_Γ = I - n_Γ ⊗ n_Γ`, symmetry, and idempotency on
  `‖n_Γ‖ = 1`.
* `Papers.arxiv_2501_16882.tangentGrad`, `Papers.arxiv_2501_16882.tangentJacobian`,
  `Papers.arxiv_2501_16882.surfaceDiv`: tangential gradient `∇_Γ`, extension-independence along
  curves in `Γ` (`tangentGrad_eq_of_eqOn`, `sphere_curve_tangency`), and surface divergence
  `∇_Γ · u`.
* `Papers.arxiv_2501_16882.membraneStrain`, `Papers.arxiv_2501_16882.membraneStress`,
  `Papers.arxiv_2501_16882.membraneBilinearForm`: symmetric membrane strain `ε_Γ(u)` and stress
  `σ_Γ(u)`, trace-divergence and stress–strain identities (`trace_membraneStrain_eq_surfaceDiv`,
  `membraneStress_inner_membraneStrain_eq`), symmetry, nonnegativity, zero-stiffness vanishing,
  and strict stiffening chain (`membraneBenchmark_strict_stiffening_chain`).

## Source correspondence

Corresponds to `contact-hybrid-arXiv.tex` (`arXiv:2501.16882v1`):
* Section 4.2.2 (eqs. (99), (106), membrane shell constitutive
  model and benchmark parameters, lines 771--841):
  `tangentProjMat`, `tangentProjCLM`, `tangentGrad`, `tangentGrad_eq_of_eqOn`,
  `sphere_curve_tangency`, `tangentJacobian`, `surfaceDiv`, `strain3D`, `membraneStrain`,
  `trace_membraneStrain_eq_surfaceDiv`, `membraneMu`, `membraneLambda`, `membraneStress`,
  `membraneStress_inner_membraneStrain_eq`, `membraneBilinearForm`,
  `integral_membraneStress_eq_membraneBilinearForm`, `membraneBenchmark_strict_stiffening_chain`.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_16882

open Function MeasureTheory InnerProductSpace
open scoped InnerProductSpace

/-! ### Tangential differential calculus membrane shell model -/

/-- Orthogonal tangent-plane projection matrix `P_Γ = I - n_Γ ⊗ n_Γ` on `ℝ^3`. -/
@[expose]
def tangentProjMat (nΓ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - Matrix.of fun i j ↦ nΓ.ofLp i * nΓ.ofLp j

/-- Entrywise evaluation of `tangentProjMat`. -/
@[simp, grind =]
theorem tangentProjMat_apply (nΓ : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    tangentProjMat nΓ i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j - nΓ.ofLp i * nΓ.ofLp j := rfl

/-- Continuous linear orthogonal tangent-plane projector `w ↦ w - ⟪n_Γ, w⟫ n_Γ` on `ℝ^3`. -/
@[expose]
def tangentProjCLM (nΓ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
    (ContinuousLinearMap.toSpanSingleton ℝ nΓ).comp (innerSL ℝ nΓ)

/-- Pointwise evaluation of `tangentProjCLM`. -/
@[simp, grind =]
theorem tangentProjCLM_apply (nΓ w : EuclideanSpace ℝ (Fin 3)) :
    tangentProjCLM nΓ w = w - ⟪nΓ, w⟫_ℝ • nΓ := rfl

/-- Coordinatewise action of `tangentProjCLM` matches matrix multiplication by `tangentProjMat`. -/
theorem tangentProjCLM_ofLp_apply (nΓ w : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    (tangentProjCLM nΓ w).ofLp i = ∑ j : Fin 3, tangentProjMat nΓ i j * w.ofLp j := by
  rw [tangentProjCLM_apply, PiLp.inner_apply]
  fin_cases i <;>
    simp [Fin.sum_univ_three, tangentProjMat_apply, Matrix.one_apply, smul_eq_mul] <;> ring

/-- Symmetry of the projection matrix `tangentProjMat nΓ`. -/
theorem tangentProjMat_isSymm (nΓ : EuclideanSpace ℝ (Fin 3)) :
    (tangentProjMat nΓ).IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tangentProjMat_apply, Matrix.transpose_apply, mul_comm]

private theorem sum_ofLp_sq_eq_one {nΓ : EuclideanSpace ℝ (Fin 3)} (hn : ‖nΓ‖ = 1) :
    nΓ.ofLp 0 ^ 2 + nΓ.ofLp 1 ^ 2 + nΓ.ofLp 2 ^ 2 = 1 := by
  have hsq : ‖nΓ‖ ^ 2 = 1 := by rw [hn, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc] using hsq

/-- Annihilation of unit normal `n_Γ` by `tangentProjCLM nΓ`. -/
theorem tangentProjCLM_self_of_norm_eq_one {nΓ : EuclideanSpace ℝ (Fin 3)} (hn : ‖nΓ‖ = 1) :
    tangentProjCLM nΓ nΓ = 0 := by
  rw [tangentProjCLM_apply, real_inner_self_eq_norm_sq, hn, one_pow, one_smul, sub_self]

/-- Invariance of tangent vectors `⟪n_Γ, w⟫ = 0` under `tangentProjCLM nΓ`. -/
theorem tangentProjCLM_eq_self_of_inner_eq_zero {nΓ w : EuclideanSpace ℝ (Fin 3)}
    (hw : ⟪nΓ, w⟫_ℝ = 0) : tangentProjCLM nΓ w = w := by
  rw [tangentProjCLM_apply, hw, zero_smul, sub_zero]

/-- Orthogonality of `tangentProjCLM nΓ w` to the unit normal `n_Γ`. -/
theorem inner_tangentProjCLM_eq_zero {nΓ w : EuclideanSpace ℝ (Fin 3)} (hn : ‖nΓ‖ = 1) :
    ⟪nΓ, tangentProjCLM nΓ w⟫_ℝ = 0 := by
  rw [tangentProjCLM_apply, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
    hn, one_pow, mul_one, sub_self]

/-- Idempotency of `tangentProjCLM nΓ` when `‖n_Γ‖ = 1`. -/
theorem tangentProjCLM_idem {nΓ : EuclideanSpace ℝ (Fin 3)} (hn : ‖nΓ‖ = 1)
    (w : EuclideanSpace ℝ (Fin 3)) :
    tangentProjCLM nΓ (tangentProjCLM nΓ w) = tangentProjCLM nΓ w :=
  tangentProjCLM_eq_self_of_inner_eq_zero (inner_tangentProjCLM_eq_zero hn)

/-- Matrix idempotency `P_Γ² = P_Γ` when `‖n_Γ‖ = 1`. -/
theorem tangentProjMat_mul_self {nΓ : EuclideanSpace ℝ (Fin 3)} (hn : ‖nΓ‖ = 1) :
    tangentProjMat nΓ * tangentProjMat nΓ = tangentProjMat nΓ := by
  have h1 := sum_ofLp_sq_eq_one hn
  ext i j
  rw [Matrix.mul_apply, tangentProjMat_apply]
  have hcol : ∑ k : Fin 3, nΓ.ofLp k * nΓ.ofLp k = 1 := by
    simpa [Fin.sum_univ_three, sq, add_assoc] using h1
  have hind : ∀ k : Fin 3,
      (tangentProjMat nΓ i k * tangentProjMat nΓ k j) =
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k * (1 : Matrix (Fin 3) (Fin 3) ℝ) k j) -
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k * (nΓ.ofLp k * nΓ.ofLp j)) -
        ((nΓ.ofLp i * nΓ.ofLp k) * (1 : Matrix (Fin 3) (Fin 3) ℝ) k j) +
        (nΓ.ofLp i * nΓ.ofLp j) * (nΓ.ofLp k * nΓ.ofLp k) := fun k ↦ by
    simp only [tangentProjMat_apply]; ring
  simp_rw [hind, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hcol, mul_one]
  fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]

/-- Trace of the orthogonal tangent-plane projector equals `2` when `‖n_Γ‖ = 1`. -/
theorem trace_tangentProjMat {nΓ : EuclideanSpace ℝ (Fin 3)} (hn : ‖nΓ‖ = 1) :
    Matrix.trace (tangentProjMat nΓ) = 2 := by
  have h1 := sum_ofLp_sq_eq_one hn
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, tangentProjMat_apply,
    Matrix.one_apply, ↓reduceIte]
  linarith

/-- Surface tangential gradient `∇_Γ u(x) = P_Γ(x) ∇u(x)` of an ambiently extended scalar field. -/
@[expose]
def tangentGrad (nΓ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (uBar : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  tangentProjCLM (nΓ x) (gradient uBar x)

/-- Definitional unfolding of `tangentGrad`. -/
@[simp, grind =]
theorem tangentGrad_def (nΓ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (uBar : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    tangentGrad nΓ uBar x = tangentProjCLM (nΓ x) (gradient uBar x) := rfl

/-- **Extension-independence of `∇_Γ`**: if `u₁, u₂ : ℝ^3 → ℝ` are differentiable at `x`,
agree on `Γ` (`Set.EqOn u₁ u₂ Γ`), and every tangent vector `w ⊥ n_Γ(x)` is realized as `γ'(0)`
for a curve `γ` in `Γ`, then `tangentGrad nΓ u₁ x = tangentGrad nΓ u₂ x`. -/
theorem tangentGrad_eq_of_eqOn {Γ : Set (EuclideanSpace ℝ (Fin 3))}
    {nΓ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hn : ‖nΓ x‖ = 1)
    (hcurve : ∀ w : EuclideanSpace ℝ (Fin 3), ⟪nΓ x, w⟫_ℝ = 0 →
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
        (∀ t, γ t ∈ Γ) ∧ γ 0 = x ∧ HasDerivAt γ w 0)
    {u₁ u₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x)
    (heq : Set.EqOn u₁ u₂ Γ) :
    tangentGrad nΓ u₁ x = tangentGrad nΓ u₂ x := by
  apply ext_inner_right ℝ; intro v
  set w := tangentProjCLM (nΓ x) v
  obtain ⟨γ, hγΓ, hγ0, hγ'⟩ := hcurve w (inner_tangentProjCLM_eq_zero hn)
  have hd₁ : HasDerivAt (u₁ ∘ γ) (fderiv ℝ u₁ x w) 0 :=
    (by rw [hγ0]; exact hu₁.hasFDerivAt :
      HasFDerivAt u₁ (fderiv ℝ u₁ x) (γ 0)).comp_hasDerivAt 0 hγ'
  have hd₂ : HasDerivAt (u₂ ∘ γ) (fderiv ℝ u₂ x w) 0 :=
    (by rw [hγ0]; exact hu₂.hasFDerivAt :
      HasFDerivAt u₂ (fderiv ℝ u₂ x) (γ 0)).comp_hasDerivAt 0 hγ'
  have hfun : u₁ ∘ γ = u₂ ∘ γ := funext fun t ↦ heq (hγΓ t)
  rw [hfun] at hd₁
  have hfd_eq : fderiv ℝ u₁ x w = fderiv ℝ u₂ x w := hd₁.unique hd₂
  have hsymm_proj : ∀ g : EuclideanSpace ℝ (Fin 3),
      ⟪tangentProjCLM (nΓ x) g, v⟫_ℝ = ⟪g, w⟫_ℝ := fun g ↦ by
    simp only [w, tangentProjCLM_apply, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm (nΓ x) g, mul_comm]
  rw [tangentGrad_def, tangentGrad_def, hsymm_proj, hsymm_proj,
    gradient, gradient, toDual_symm_apply, toDual_symm_apply, hfd_eq]

/-- Concrete realization of the curve-tangency hypothesis on every sphere `Metric.sphere c r`. -/
theorem sphere_curve_tangency (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 < r)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Metric.sphere c r)
    (w : EuclideanSpace ℝ (Fin 3)) (hw : ⟪r⁻¹ • (x - c), w⟫_ℝ = 0) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ t, γ t ∈ Metric.sphere c r) ∧ γ 0 = x ∧ HasDerivAt γ w 0 := by
  have hxr : ‖x - c‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hx
  have hxw : ⟪x - c, w⟫_ℝ = 0 := by
    rw [inner_smul_left, RCLike.conj_to_real] at hw
    exact (mul_eq_zero.mp hw).resolve_left (inv_ne_zero hr.ne')
  by_cases hw0 : w = 0
  · subst hw0; exact ⟨fun _ ↦ x, fun _ ↦ hx, rfl, hasDerivAt_const 0 x⟩
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    set e : EuclideanSpace ℝ (Fin 3) := ‖w‖⁻¹ • w
    have hen : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hwn.ne']
    have hxe : ⟪x - c, e⟫_ℝ = 0 := by rw [inner_smul_right, hxw, mul_zero]
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
      c + Real.cos (‖w‖ * r⁻¹ * t) • (x - c) + Real.sin (‖w‖ * r⁻¹ * t) • (r • e)
    refine ⟨γ, fun t ↦ ?_, ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_eq_norm]
      have hsub : γ t - c = Real.cos (‖w‖ * r⁻¹ * t) • (x - c) +
          Real.sin (‖w‖ * r⁻¹ * t) • (r • e) := by simp [γ, add_assoc]
      have hnsq : ‖Real.cos (‖w‖ * r⁻¹ * t) • (x - c) +
          Real.sin (‖w‖ * r⁻¹ * t) • (r • e)‖ ^ 2 = r ^ 2 := by
        rw [@norm_add_sq_real, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr, hxr, hen, mul_one,
          inner_smul_left, inner_smul_right, inner_smul_right, hxe]
        simp only [RCLike.conj_to_real, mul_zero, add_zero, mul_pow, sq_abs]
        calc Real.cos (‖w‖ * r⁻¹ * t) ^ 2 * r ^ 2 + Real.sin (‖w‖ * r⁻¹ * t) ^ 2 * r ^ 2
            = (Real.cos (‖w‖ * r⁻¹ * t) ^ 2 + Real.sin (‖w‖ * r⁻¹ * t) ^ 2) * r ^ 2 := by ring
          _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
      rw [hsub, ← Real.sqrt_sq (norm_nonneg _), hnsq, Real.sqrt_sq hr.le]
    · simp [γ]
    · have hlin : HasDerivAt (fun t : ℝ ↦ ‖w‖ * r⁻¹ * t) (‖w‖ * r⁻¹) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (‖w‖ * r⁻¹)
      have hcos : HasDerivAt (fun t ↦ Real.cos (‖w‖ * r⁻¹ * t)) 0 0 := by
        have h0 := (Real.hasDerivAt_cos (‖w‖ * r⁻¹ * 0)).comp 0 hlin
        simpa [Function.comp_def] using h0
      have hsin : HasDerivAt (fun t ↦ Real.sin (‖w‖ * r⁻¹ * t)) (‖w‖ * r⁻¹) 0 := by
        have h0 := (Real.hasDerivAt_sin (‖w‖ * r⁻¹ * 0)).comp 0 hlin
        simpa [Function.comp_def] using h0
      have hsum := ((hcos.smul_const (x - c)).const_add c).add (hsin.smul_const (r • e))
      have hval : (0 : EuclideanSpace ℝ (Fin 3)) + (‖w‖ * r⁻¹) • (r • e) = w := by
        simp only [e, zero_add, smul_smul]
        have hmul : ‖w‖ * r⁻¹ * (r * ‖w‖⁻¹) = 1 := by field_simp [hr.ne', hwn.ne']
        rw [hmul, one_smul]
      have hsum' : HasDerivAt (fun t ↦ c + Real.cos (‖w‖ * r⁻¹ * t) • (x - c) +
          Real.sin (‖w‖ * r⁻¹ * t) • (r • e))
          ((0 : ℝ) • (x - c) + (‖w‖ * r⁻¹) • (r • e)) 0 := hsum
      simpa only [zero_smul, hval] using hsum'

/-- Tangential Jacobian matrix `((∇_Γ ⊗ v)^T)_{ij} = (∇_Γ v_i)_j`. -/
@[expose]
def tangentJacobian (nΓ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ (tangentGrad nΓ (fun y ↦ (v y).ofLp i) x).ofLp j

/-- Surface divergence `∇_Γ · v = tr(∇_Γ ⊗ v)` on `ℝ^3`. -/
@[expose]
def surfaceDiv (nΓ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i : Fin 3, tangentJacobian nΓ v x i i

/-- Definitional unfolding of `surfaceDiv`. -/
@[simp, grind =]
theorem surfaceDiv_def (nΓ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    surfaceDiv nΓ v x = ∑ i : Fin 3, tangentJacobian nΓ v x i i := rfl

/-- Three-dimensional symmetric strain tensor `ε(u) = (1 / 2)(∇ ⊗ u + (∇ ⊗ u)^T)`. -/
@[expose]
def strain3D (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    2⁻¹ * ((fderiv ℝ u x (EuclideanSpace.single j 1)).ofLp i +
      (fderiv ℝ u x (EuclideanSpace.single i 1)).ofLp j)

/-- Symmetry of the 3D strain tensor `strain3D u x`. -/
theorem strain3D_isSymm (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : (strain3D u x).IsSymm := by
  ext i j; simp [strain3D, Matrix.transpose_apply, add_comm]

/-- In-plane membrane strain tensor `ε_Γ(u) = P_Γ ε(u) P_Γ`. -/
@[expose]
def membraneStrain (nΓ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  tangentProjMat (nΓ x) * strain3D u x * tangentProjMat (nΓ x)

/-- Definitional unfolding of `membraneStrain`. -/
@[simp, grind =]
theorem membraneStrain_def (nΓ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    membraneStrain nΓ u x = tangentProjMat (nΓ x) * strain3D u x * tangentProjMat (nΓ x) := rfl

/-- Symmetry of the in-plane membrane strain tensor `membraneStrain nΓ u x`. -/
theorem membraneStrain_isSymm (nΓ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : (membraneStrain nΓ u x).IsSymm := by
  change (tangentProjMat (nΓ x) * strain3D u x * tangentProjMat (nΓ x)).transpose =
    tangentProjMat (nΓ x) * strain3D u x * tangentProjMat (nΓ x)
  rw [Matrix.transpose_mul, Matrix.transpose_mul,
    (tangentProjMat_isSymm (nΓ x)).eq, (strain3D_isSymm u x).eq, Matrix.mul_assoc]

/-- **Membrane strain trace identity `tr(ε_Γ(u)) = ∇_Γ · u`** when `‖n_Γ(x)‖ = 1` and `u` is
differentiable at `x`. -/
theorem trace_membraneStrain_eq_surfaceDiv
    {nΓ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hn : ‖nΓ x‖ = 1) (hu : DifferentiableAt ℝ u x) :
    Matrix.trace (membraneStrain nΓ u x) = surfaceDiv nΓ u x := by
  have htr_cyc : Matrix.trace (membraneStrain nΓ u x) =
      Matrix.trace (strain3D u x * tangentProjMat (nΓ x)) := by
    rw [membraneStrain_def, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      tangentProjMat_mul_self hn, Matrix.trace_mul_comm]
  have hgrad_coord : ∀ i j : Fin 3,
      (gradient (fun y ↦ (u y).ofLp i) x).ofLp j =
        (fderiv ℝ u x (EuclideanSpace.single j 1)).ofLp i := fun i j ↦ by
    let πi : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
    have hfd : fderiv ℝ (fun y ↦ (u y).ofLp i) x = πi.comp (fderiv ℝ u x) := by
      simpa [Function.comp_def, πi] using (πi.hasFDerivAt.comp x hu.hasFDerivAt).fderiv
    have hinner : ⟪gradient (fun y ↦ (u y).ofLp i) x, EuclideanSpace.single j 1⟫_ℝ =
        fderiv ℝ (fun y ↦ (u y).ofLp i) x (EuclideanSpace.single j 1) := by
      rw [gradient, toDual_symm_apply]
    rw [EuclideanSpace.inner_single_right, one_mul, RCLike.conj_to_real] at hinner
    simpa [hfd, πi] using hinner
  have htjac : ∀ i : Fin 3, tangentJacobian nΓ u x i i =
      ∑ j : Fin 3, tangentProjMat (nΓ x) i j *
        (fderiv ℝ u x (EuclideanSpace.single j 1)).ofLp i := fun i ↦ by
    simp only [tangentJacobian, Matrix.of_apply, tangentGrad_def, tangentProjCLM_ofLp_apply]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hgrad_coord i j]
  rw [htr_cyc, surfaceDiv_def]
  have hps := tangentProjMat_isSymm (nΓ x)
  have hp01 : tangentProjMat (nΓ x) 1 0 = tangentProjMat (nΓ x) 0 1 :=
    congrFun (congrFun hps 0) 1
  have hp02 : tangentProjMat (nΓ x) 2 0 = tangentProjMat (nΓ x) 0 2 :=
    congrFun (congrFun hps 0) 2
  have hp12 : tangentProjMat (nΓ x) 2 1 = tangentProjMat (nΓ x) 1 2 :=
    congrFun (congrFun hps 1) 2
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, strain3D, Matrix.of_apply,
    htjac, Fin.sum_univ_three, hp01, hp02, hp12]
  ring

/-- Plane-stress membrane shear modulus `μ_Γ = E_Γ t / (2 (1 + ν_Γ))`. -/
@[expose]
def membraneMu (EΓ t νΓ : ℝ) : ℝ := EΓ * t / (2 * (1 + νΓ))
/-- Plane-stress membrane first Lamé modulus `λ_Γ = E_Γ ν_Γ t / (1 - ν_Γ^2)`. -/
@[expose]
def membraneLambda (EΓ t νΓ : ℝ) : ℝ := EΓ * νΓ * t / (1 - νΓ ^ 2)

/-- Definitional unfolding of `membraneMu`. -/
@[simp, grind =]
theorem membraneMu_def (EΓ t νΓ : ℝ) : membraneMu EΓ t νΓ = EΓ * t / (2 * (1 + νΓ)) := rfl

/-- Definitional unfolding of `membraneLambda`. -/
@[simp, grind =]
theorem membraneLambda_def (EΓ t νΓ : ℝ) :
    membraneLambda EΓ t νΓ = EΓ * νΓ * t / (1 - νΓ ^ 2) := rfl

/-- Strict positivity of `membraneMu` for `0 < E_Γ`, `0 < t`, and `-1 < ν_Γ`. -/
theorem membraneMu_pos {EΓ t νΓ : ℝ} (hE : 0 < EΓ) (ht : 0 < t) (hν : -1 < νΓ) :
    0 < membraneMu EΓ t νΓ := div_pos (mul_pos hE ht) (by linarith)

/-- Strict positivity of `membraneLambda` for `0 < E_Γ`, `0 < t`, and `0 < ν_Γ < 1`. -/
theorem membraneLambda_pos {EΓ t νΓ : ℝ} (hE : 0 < EΓ) (ht : 0 < t)
    (hν₀ : 0 < νΓ) (hν₁ : νΓ < 1) : 0 < membraneLambda EΓ t νΓ :=
  div_pos (mul_pos (mul_pos hE hν₀) ht) (by nlinarith)

/-- Strict positivity of the membrane Lamé parameters for `E_Γ ∈ {2000, 20000}`, `t = 0.1`,
`ν_Γ = 0.5`. -/
theorem membraneBenchmark_moduli_pos :
    0 < membraneMu 2000 0.1 0.5 ∧ 0 < membraneLambda 2000 0.1 0.5 ∧
    0 < membraneMu 20000 0.1 0.5 ∧ 0 < membraneLambda 20000 0.1 0.5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [membraneMu, membraneLambda]

/-- Membrane stress tensor `σ_Γ = 2 μ_Γ ε_Γ + λ_Γ tr(ε_Γ) P_Γ`. -/
@[expose]
def membraneStress (μΓ lamΓ : ℝ) (nΓ : EuclideanSpace ℝ (Fin 3))
    (εΓ : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (2 * μΓ) • εΓ + (lamΓ * Matrix.trace εΓ) • tangentProjMat nΓ

/-- Definitional unfolding of `membraneStress`. -/
@[simp, grind =]
theorem membraneStress_def (μΓ lamΓ : ℝ) (nΓ : EuclideanSpace ℝ (Fin 3))
    (εΓ : Matrix (Fin 3) (Fin 3) ℝ) :
    membraneStress μΓ lamΓ nΓ εΓ =
      (2 * μΓ) • εΓ + (lamΓ * Matrix.trace εΓ) • tangentProjMat nΓ := rfl

/-- **Pointwise membrane stress–strain identity**: for `‖n_Γ(x)‖ = 1` and differentiable
`u, v`, `σ_Γ(u) : ε_Γ(v) = 2 μ_Γ ε_Γ(u) : ε_Γ(v) + λ_Γ (∇_Γ · u)(∇_Γ · v)`. -/
theorem membraneStress_inner_membraneStrain_eq
    {μΓ lamΓ : ℝ} {nΓ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hn : ‖nΓ x‖ = 1)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    (∑ i : Fin 3, ∑ j : Fin 3,
      membraneStress μΓ lamΓ (nΓ x) (membraneStrain nΓ u x) i j *
        membraneStrain nΓ v x i j) =
      2 * μΓ * (∑ i : Fin 3, ∑ j : Fin 3,
        membraneStrain nΓ u x i j * membraneStrain nΓ v x i j) +
      lamΓ * surfaceDiv nΓ u x * surfaceDiv nΓ v x := by
  have hP_dot : (∑ i : Fin 3, ∑ j : Fin 3,
      tangentProjMat (nΓ x) i j * membraneStrain nΓ v x i j) =
      Matrix.trace (membraneStrain nΓ v x) := by
    have hmul : tangentProjMat (nΓ x) * membraneStrain nΓ v x = membraneStrain nΓ v x := by
      rw [membraneStrain_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        tangentProjMat_mul_self hn]
    have hps := tangentProjMat_isSymm (nΓ x)
    calc (∑ i : Fin 3, ∑ j : Fin 3, tangentProjMat (nΓ x) i j * membraneStrain nΓ v x i j)
        = ∑ i : Fin 3, ∑ j : Fin 3, tangentProjMat (nΓ x) j i * membraneStrain nΓ v x j i := by
          rw [Finset.sum_comm]
      _ = ∑ i : Fin 3, ∑ j : Fin 3, tangentProjMat (nΓ x) i j * membraneStrain nΓ v x j i := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← hps.apply i j]
      _ = Matrix.trace (tangentProjMat (nΓ x) * membraneStrain nΓ v x) := by
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      _ = Matrix.trace (membraneStrain nΓ v x) := by rw [hmul]
  rw [← trace_membraneStrain_eq_surfaceDiv hn hu, ← trace_membraneStrain_eq_surfaceDiv hn hv,
    ← hP_dot]
  simp only [membraneStress_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_three]; ring

/-- Surface membrane bilinear form
`a_0(u, v) = ∫_Γ (2 μ_Γ ε_Γ(u) : ε_Γ(v) + λ_Γ (∇_Γ · u)(∇_Γ · v)) dσ_Γ`. -/
@[expose]
def membraneBilinearForm (σΓ : Measure (EuclideanSpace ℝ (Fin 3)))
    (nΓ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (EΓ t νΓ : ℝ) (u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ x, (2 * membraneMu EΓ t νΓ *
      (∑ i : Fin 3, ∑ j : Fin 3, membraneStrain nΓ u x i j * membraneStrain nΓ v x i j) +
    membraneLambda EΓ t νΓ * surfaceDiv nΓ u x * surfaceDiv nΓ v x) ∂σΓ

/-- Definitional unfolding of `membraneBilinearForm`. -/
theorem membraneBilinearForm_def (σΓ : Measure (EuclideanSpace ℝ (Fin 3)))
    (nΓ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (EΓ t νΓ : ℝ) (u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    membraneBilinearForm σΓ nΓ EΓ t νΓ u v =
      ∫ x, (2 * membraneMu EΓ t νΓ *
          (∑ i : Fin 3, ∑ j : Fin 3, membraneStrain nΓ u x i j * membraneStrain nΓ v x i j) +
        membraneLambda EΓ t νΓ * surfaceDiv nΓ u x * surfaceDiv nΓ v x) ∂σΓ := rfl

/-- Integral stress–strain equivalence
`∫_Γ σ_Γ(u) : ε_Γ(v) dσ_Γ = membraneBilinearForm σΓ nΓ EΓ t νΓ u v`. -/
theorem integral_membraneStress_eq_membraneBilinearForm
    (σΓ : Measure (EuclideanSpace ℝ (Fin 3)))
    (nΓ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (EΓ t νΓ : ℝ) {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hn : ∀ᵐ x ∂σΓ, ‖nΓ x‖ = 1) (hu : ∀ᵐ x ∂σΓ, DifferentiableAt ℝ u x)
    (hv : ∀ᵐ x ∂σΓ, DifferentiableAt ℝ v x) :
    (∫ x, (∑ i : Fin 3, ∑ j : Fin 3,
      membraneStress (membraneMu EΓ t νΓ) (membraneLambda EΓ t νΓ) (nΓ x)
        (membraneStrain nΓ u x) i j * membraneStrain nΓ v x i j) ∂σΓ) =
      membraneBilinearForm σΓ nΓ EΓ t νΓ u v := by
  rw [membraneBilinearForm_def]; refine integral_congr_ae ?_
  filter_upwards [hn, hu, hv] with x hnx hux hvx
  exact membraneStress_inner_membraneStrain_eq hnx hux hvx

/-- Symmetry of `membraneBilinearForm`. -/
theorem membraneBilinearForm_symm (σΓ : Measure (EuclideanSpace ℝ (Fin 3)))
    (nΓ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (EΓ t νΓ : ℝ) (u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    membraneBilinearForm σΓ nΓ EΓ t νΓ u v = membraneBilinearForm σΓ nΓ EΓ t νΓ v u := by
  rw [membraneBilinearForm_def, membraneBilinearForm_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Fin.sum_univ_three]; ring

/-- Nonnegativity of `membraneBilinearForm σΓ nΓ EΓ t νΓ u u` for `0 ≤ E_Γ`, `0 ≤ t`,
`0 ≤ ν_Γ < 1`. -/
theorem membraneBilinearForm_self_nonneg (σΓ : Measure (EuclideanSpace ℝ (Fin 3)))
    (nΓ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {EΓ t νΓ : ℝ} (hE : 0 ≤ EΓ) (ht : 0 ≤ t) (hν₀ : 0 ≤ νΓ) (hν₁ : νΓ < 1)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ membraneBilinearForm σΓ nΓ EΓ t νΓ u u := by
  rw [membraneBilinearForm_def]
  have hmu : 0 ≤ membraneMu EΓ t νΓ := div_nonneg (mul_nonneg hE ht) (by linarith)
  have hlam : 0 ≤ membraneLambda EΓ t νΓ :=
    div_nonneg (mul_nonneg (mul_nonneg hE hν₀) ht) (by nlinarith)
  refine integral_nonneg fun x ↦ add_nonneg ?_ ?_
  · exact mul_nonneg (by linarith)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
  · rw [mul_assoc]; exact mul_nonneg hlam (mul_self_nonneg _)

/-- At zero Young's modulus `E_Γ = 0`, `membraneBilinearForm` vanishes identically. -/
@[simp, grind =]
theorem membraneBilinearForm_zero_stiffness (σΓ : Measure (EuclideanSpace ℝ (Fin 3)))
    (nΓ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (t νΓ : ℝ) (u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    membraneBilinearForm σΓ nΓ 0 t νΓ u v = 0 := by
  simp [membraneBilinearForm_def, membraneMu_def, membraneLambda_def]

/-- Linear scaling of `membraneBilinearForm` in Young's modulus `E_Γ`. -/
theorem membraneBilinearForm_eq_mul_one (σΓ : Measure (EuclideanSpace ℝ (Fin 3)))
    (nΓ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (EΓ t νΓ : ℝ) (u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    membraneBilinearForm σΓ nΓ EΓ t νΓ u v =
      EΓ * membraneBilinearForm σΓ nΓ 1 t νΓ u v := by
  rw [membraneBilinearForm_def, membraneBilinearForm_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [membraneMu_def, membraneLambda_def]; ring

/-- Monotonicity of the membrane diagonal energy with respect to Young's modulus `E_Γ`. -/
theorem membraneBilinearForm_mono_stiffness (σΓ : Measure (EuclideanSpace ℝ (Fin 3)))
    (nΓ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    {E₁ E₂ t νΓ : ℝ} (hE : E₁ ≤ E₂) (ht : 0 ≤ t) (hν₀ : 0 ≤ νΓ) (hν₁ : νΓ < 1)
    (u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    membraneBilinearForm σΓ nΓ E₁ t νΓ u u ≤ membraneBilinearForm σΓ nΓ E₂ t νΓ u u := by
  rw [membraneBilinearForm_eq_mul_one σΓ nΓ E₁, membraneBilinearForm_eq_mul_one σΓ nΓ E₂]
  exact mul_le_mul_of_nonneg_right hE
    (membraneBilinearForm_self_nonneg σΓ nΓ zero_le_one ht hν₀ hν₁ u)

/-- **Strict stiffening chain `0 < a_0(2000) < a_0(20000)`** on the unit sphere
`Metric.sphere (0 : ℝ³) 1` equipped with its genuine 2-dimensional Hausdorff surface measure
`(μHE[2]).restrict (Metric.sphere 0 1)` for `u(x) = x` under `t = 0.1`, `ν_Γ = 0.5`. -/
theorem membraneBenchmark_strict_stiffening_chain :
    let S2 : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere 0 1
    let σΓ : Measure (EuclideanSpace ℝ (Fin 3)) := (μHE[2]).restrict S2
    let nΓ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := id
    let u : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := id
    0 < (μHE[2]).real S2 ∧
      membraneBilinearForm σΓ nΓ 0 0.1 0.5 u u = 0 ∧
      0 < membraneBilinearForm σΓ nΓ 2000 0.1 0.5 u u ∧
      membraneBilinearForm σΓ nΓ 2000 0.1 0.5 u u <
        membraneBilinearForm σΓ nΓ 20000 0.1 0.5 u u := by
  intro S2 σΓ nΓ u
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 :=
    finrank_euclideanSpace_fin
  have hsphere_meas : μHE[2] S2 =
      (3 : ENNReal) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    have h0 := TauCeti.euclideanHausdorffMeasure_sphere_zero_one (E := EuclideanSpace ℝ (Fin 3))
    simpa [S2, hfinrank] using h0
  have hmeas_pos : 0 < μHE[2] S2 := by
    rw [hsphere_meas]
    exact ENNReal.mul_pos (by norm_num) (Metric.measure_ball_pos volume _ zero_lt_one).ne'
  have hmeas_lt_top : μHE[2] S2 < ⊤ := by
    rw [hsphere_meas]
    exact ENNReal.mul_lt_top (by simp) measure_ball_lt_top
  have harea_pos : 0 < (μHE[2]).real S2 :=
    ENNReal.toReal_pos hmeas_pos.ne' hmeas_lt_top.ne
  have hpt : ∀ x ∈ S2,
      2 * membraneMu 1 0.1 0.5 *
          (∑ i : Fin 3, ∑ j : Fin 3, membraneStrain nΓ u x i j * membraneStrain nΓ u x i j) +
        membraneLambda 1 0.1 0.5 * surfaceDiv nΓ u x * surfaceDiv nΓ u x = 2 / 5 := fun x hx ↦ by
    have hx_norm : ‖x‖ = 1 := by simpa [S2, Metric.mem_sphere, dist_zero_right] using hx
    have hstrain : strain3D u x = 1 := by
      ext i j
      have hfd : fderiv ℝ u x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := fderiv_id
      fin_cases i <;> fin_cases j <;> simp [strain3D, u, hfd] <;> norm_num
    have hmstrain : membraneStrain nΓ u x = tangentProjMat x := by
      change tangentProjMat (nΓ x) * strain3D u x * tangentProjMat (nΓ x) = tangentProjMat x
      rw [hstrain, Matrix.mul_one]
      exact tangentProjMat_mul_self hx_norm
    have hdiv : surfaceDiv nΓ u x = 2 := by
      have ht1 := trace_membraneStrain_eq_surfaceDiv (nΓ := nΓ) (u := u) (x := x) hx_norm
        differentiableAt_id
      rw [← ht1, hmstrain, trace_tangentProjMat hx_norm]
    have hfrob : (∑ i : Fin 3, ∑ j : Fin 3,
        membraneStrain nΓ u x i j * membraneStrain nΓ u x i j) = 2 := by
      rw [hmstrain]
      have hsymm := tangentProjMat_isSymm x
      have hidem := tangentProjMat_mul_self hx_norm
      have hrow : ∀ i : Fin 3,
          (∑ j : Fin 3, tangentProjMat x i j * tangentProjMat x i j) =
            (tangentProjMat x * tangentProjMat x) i i := fun i ↦ by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hji : tangentProjMat x j i = tangentProjMat x i j := by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm i) j
        rw [hji]
      simp_rw [hrow, hidem]
      exact trace_tangentProjMat hx_norm
    have hmu : membraneMu 1 0.1 0.5 = 1 / 30 := by norm_num [membraneMu_def]
    have hlam : membraneLambda 1 0.1 0.5 = 1 / 15 := by norm_num [membraneLambda_def]
    rw [hmu, hlam, hfrob, hdiv]; norm_num
  have heval1 : membraneBilinearForm σΓ nΓ 1 0.1 0.5 u u = (2 / 5 : ℝ) * (μHE[2]).real S2 := by
    rw [membraneBilinearForm_def]
    have hcongr : ∫ x, (2 * membraneMu 1 0.1 0.5 *
          (∑ i : Fin 3, ∑ j : Fin 3, membraneStrain nΓ u x i j * membraneStrain nΓ u x i j) +
        membraneLambda 1 0.1 0.5 * surfaceDiv nΓ u x * surfaceDiv nΓ u x) ∂σΓ =
        ∫ _x, (2 / 5 : ℝ) ∂σΓ :=
      setIntegral_congr_fun Metric.isClosed_sphere.measurableSet hpt
    rw [hcongr, integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_comm]
    rfl
  have heval1_pos : 0 < membraneBilinearForm σΓ nΓ 1 0.1 0.5 u u := by
    rw [heval1]; positivity
  refine ⟨harea_pos, membraneBilinearForm_zero_stiffness σΓ nΓ 0.1 0.5 u u, ?_, ?_⟩
  · rw [membraneBilinearForm_eq_mul_one σΓ nΓ 2000]; positivity
  · rw [membraneBilinearForm_eq_mul_one σΓ nΓ 2000,
      membraneBilinearForm_eq_mul_one σΓ nΓ 20000]; linarith

end Papers.arxiv_2501_16882

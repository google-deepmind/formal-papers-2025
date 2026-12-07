module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Weigl, Ronny Bergmann, Anton Schiela,
   "Newton's method for nonlinear mappings into vector bundles Part II: Application to
   variational problems", arXiv:2507.13836, https://arxiv.org/abs/2507.13836v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic

/-!
# Embedded and Submersed Vector Bundle Geometry

Formalization under standard Lean axioms of Section 5 of Laura
Weigl, Ronny Bergmann, and Anton Schiela, *"Newton's method for nonlinear mappings into vector
bundles Part II: Application to Variational Problems"* (`arXiv:2507.13836v1`), for families of
closed linear subspaces `E : Y → Submodule ℝ H` of a real Hilbert space `H` over a real `C¹`
Banach manifold `Y` (with zero finite-dimensionality assumptions).

## Main declarations

- `embeddedBackTransport`, `embeddedFwdTransport`, `embeddedCovectorBackTransport`:
  orthogonal-projection vector back-transport, forward transport, and dual covector
  back-transport.
- `embeddedFwdTransport_bijective_of_norm_sub_lt_one`,
  `embeddedBackTransport_bijective_of_norm_sub_lt_one`, `embeddedFwdTransportEquiv`,
  `embeddedBackTransportEquiv`: local invertibility of orthogonal-projection vector transports
  when `‖(E η).starProjection - (E y).starProjection‖ < 1`.
- `embedded_primalConnection_eq`: primal connection map via ambient differentiation and
  orthogonal projection.
- `restrictCovector`, `mdifferentiableAt_embeddedCovectorBackTransport`,
  `embedded_dualConnection_eq`, `embedded_dualConnection_extension_indep`: dual connection map
  formula for embedded vector bundles and its independence of the ambient covector extension.
- `submersedFiber`, `submersedOrthMap`, `submersedOrthEquiv`, `lagrangeMultiplier`,
  `lagrangeMultiplier_spec`, `lagrangeMultiplier_unique`, `restrictCovector_eq_zero_iff_lagrange`,
  `lagrangeMultiplier_sub_starProjection_add`: submersed vector bundles `E_y = ker A(y)` and
  existence, uniqueness, and optimality properties of the Lagrange multiplier.
- `mdifferentiableAt_submersedFiber_starProjection`, `mdifferentiableAt_lagrangeMultiplier`,
  `lagrangeMultiplier_deriv_eq_projection_deriv`, `submersed_dualConnection_eq_lagrange`:
  automatic differentiability of the orthogonal projection and Lagrange multiplier and the dual
  connection formula via the Lagrange multiplier for a general Banach codomain `R`.
- `submersedGramOp`, `submersedGramEquiv`, `submersedFiber_starProjection_eq_hilbert`,
  `lagrangeMultiplier_eq_hilbert`, `mdifferentiableAt_submersedFiber_starProjection_hilbert`,
  `mdifferentiableAt_lagrangeMultiplier_hilbert`, `submersed_dualConnection_eq_lagrange_hilbert`:
  explicit Gram-operator formulas and Hilbert-codomain specializations.
- `constrainedOpt_dualConnection_eq_lagrangianHessian`,
  `constrainedOpt_dualConnection_eq_lagrangianHessian_hilbert`: constrained optimization
  specialization expressing the embedded dual covariant derivative as the Hessian of the
  Lagrangian.
- `sphereConstraintMap`, `sphereConstraintDeriv`, `sphereConstraintDeriv_surjective`,
  `sphereSubmersedFiber_eq`, `sphereLagrangeMultiplier_eq`,
  `sphereStarProjection_deriv_eq_lagrange`, `sphere_dualConnection_eq`: concrete non-degenerate
  witness on the unit 2-sphere `S² ⊂ ℝ³`.

## Source correspondence

Anchored to `contentMain.tex` (Section 5, lines 466–567, `arXiv:2507.13836v1`):
- Equation (5.1): `embeddedCovectorBackTransport`, `embeddedCovectorBackTransport_apply`.
- Equation (5.2) and tangential-connection Remark 5.1 (lines 485–498):
  `embedded_primalConnection_eq`.
- Equation (5.3): `embedded_dualConnection_eq`, `embedded_dualConnection_extension_indep`.
- Equations (5.4)–(5.5) (restoring the minor TeX notation `= 0` and `v ∈ H` in the unnumbered
  display on line 536): `lagrangeMultiplier`, `lagrangeMultiplier_spec`,
  `lagrangeMultiplier_unique`, `restrictCovector_eq_zero_iff_lagrange`,
  `lagrangeMultiplier_sub_starProjection_add`.
- Equation (5.6): `mdifferentiableAt_submersedFiber_starProjection`,
  `mdifferentiableAt_lagrangeMultiplier`, `lagrangeMultiplier_deriv_eq_projection_deriv`,
  `submersed_dualConnection_eq_lagrange`, `submersed_dualConnection_eq_lagrange_hilbert`.
- Equation (5.7) (Remark 5.2): `constrainedOpt_dualConnection_eq_lagrangianHessian`,
  `constrainedOpt_dualConnection_eq_lagrangianHessian_hilbert`.

## Formalization Notes

None.
-/

public section

open scoped Manifold InnerProductSpace RealInnerProductSpace Topology
open ContinuousLinearMap Filter TopologicalSpace

namespace Papers.arxiv_2507_13836

/-! ### Orthogonal-projection vector transports and covector back-transport -/

section TransportsBasic

variable {Y : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Orthogonal-projection vector back-transport `V←_y(η) = P(y) ∘ ι_H(η) : E_η →L[ℝ] E_y`
for a family of closed linear subspaces `E : Y → Submodule ℝ H`. -/
noncomputable def embeddedBackTransport (E : Y → Submodule ℝ H) [∀ y, CompleteSpace (E y)]
    (y η : Y) : E η →L[ℝ] E y :=
  (E y).orthogonalProjectionOnto.comp (E η).subtypeL

/-- Orthogonal-projection forward vector transport `V→_y(η) = P(η) ∘ ι_H(y) : E_y →L[ℝ] E_η`
for a family of closed linear subspaces `E : Y → Submodule ℝ H`. -/
noncomputable def embeddedFwdTransport (E : Y → Submodule ℝ H) [∀ y, CompleteSpace (E y)]
    (y η : Y) : E y →L[ℝ] E η :=
  (E η).orthogonalProjectionOnto.comp (E y).subtypeL

/-- Covector back-transport `V*_y(η) = (V→_y(η))^* : E_η^* →L[ℝ] E_y^*` obtained by
pre-composing covectors with the forward orthogonal-projection transport. -/
noncomputable def embeddedCovectorBackTransport (E : Y → Submodule ℝ H) [∀ y, CompleteSpace (E y)]
    (y η : Y) : StrongDual ℝ (E η) →L[ℝ] StrongDual ℝ (E y) :=
  (embeddedFwdTransport E y η).precomp ℝ

lemma embeddedBackTransport_def (E : Y → Submodule ℝ H) [∀ y, CompleteSpace (E y)] (y η : Y) :
    embeddedBackTransport E y η = (E y).orthogonalProjectionOnto.comp (E η).subtypeL := by
  rfl

lemma embeddedFwdTransport_def (E : Y → Submodule ℝ H) [∀ y, CompleteSpace (E y)] (y η : Y) :
    embeddedFwdTransport E y η = (E η).orthogonalProjectionOnto.comp (E y).subtypeL := by
  rfl

lemma embeddedCovectorBackTransport_def (E : Y → Submodule ℝ H) [∀ y, CompleteSpace (E y)]
    (y η : Y) :
    embeddedCovectorBackTransport E y η = (embeddedFwdTransport E y η).precomp ℝ := by
  rfl

@[simp, grind =]
lemma embeddedBackTransport_apply (E : Y → Submodule ℝ H) [∀ y, CompleteSpace (E y)]
    (y η : Y) (v : E η) :
    embeddedBackTransport E y η v = (E y).orthogonalProjectionOnto (v : H) := by
  rfl

@[simp, grind =]
lemma embeddedFwdTransport_apply (E : Y → Submodule ℝ H) [∀ y, CompleteSpace (E y)]
    (y η : Y) (u : E y) :
    embeddedFwdTransport E y η u = (E η).orthogonalProjectionOnto (u : H) := by
  rfl

@[simp, grind =]
lemma embeddedCovectorBackTransport_apply (E : Y → Submodule ℝ H) [∀ y, CompleteSpace (E y)]
    (y η : Y) (l : StrongDual ℝ (E η)) :
    embeddedCovectorBackTransport E y η l = l.comp (embeddedFwdTransport E y η) := by
  rfl

@[simp, grind =]
lemma embeddedBackTransport_self (E : Y → Submodule ℝ H) [∀ y, CompleteSpace (E y)] (y : Y) :
    embeddedBackTransport E y y = ContinuousLinearMap.id ℝ (E y) := by
  ext u
  simp

@[simp, grind =]
lemma embeddedFwdTransport_self (E : Y → Submodule ℝ H) [∀ y, CompleteSpace (E y)] (y : Y) :
    embeddedFwdTransport E y y = ContinuousLinearMap.id ℝ (E y) := by
  ext u
  simp

@[simp, grind =]
lemma embeddedCovectorBackTransport_self (E : Y → Submodule ℝ H) [∀ y, CompleteSpace (E y)]
    (y : Y) :
    embeddedCovectorBackTransport E y y = ContinuousLinearMap.id ℝ (StrongDual ℝ (E y)) := by
  ext l u
  simp

lemma embeddedBackTransport_eq_fwdTransport_swap (E : Y → Submodule ℝ H)
    [∀ y, CompleteSpace (E y)] (y η : Y) :
    embeddedBackTransport E y η = embeddedFwdTransport E η y := by
  rfl

/-- The forward and backward orthogonal-projection vector transports are Hilbert-space adjoints:
`⟪V→_y(η) u, v⟫ = ⟪u, V←_y(η) v⟫`. -/
lemma inner_embeddedFwdTransport_left (E : Y → Submodule ℝ H) [∀ y, CompleteSpace (E y)]
    (y η : Y) (u : E y) (v : E η) :
    ⟪embeddedFwdTransport E y η u, v⟫_ℝ = ⟪u, embeddedBackTransport E y η v⟫_ℝ := by
  have h1 : ⟪(E η).starProjection (u : H), (v : H)⟫_ℝ = ⟪(u : H), (v : H)⟫_ℝ := by
    have hsub : ⟪(u : H) - (E η).starProjection (u : H), (v : H)⟫_ℝ = 0 :=
      (E η).starProjection_inner_eq_zero (u : H) (v : H) v.2
    rw [inner_sub_left, sub_eq_zero] at hsub
    exact hsub.symm
  have h2 : ⟪(u : H), (E y).starProjection (v : H)⟫_ℝ = ⟪(u : H), (v : H)⟫_ℝ := by
    have hsub : ⟪(v : H) - (E y).starProjection (v : H), (u : H)⟫_ℝ = 0 :=
      (E y).starProjection_inner_eq_zero (v : H) (u : H) u.2
    rw [inner_sub_left, sub_eq_zero] at hsub
    rw [real_inner_comm, hsub.symm, real_inner_comm]
  change ⟪((E η).orthogonalProjectionOnto (u : H) : H), (v : H)⟫_ℝ =
    ⟪(u : H), ((E y).orthogonalProjectionOnto (v : H) : H)⟫_ℝ
  simp only [Submodule.coe_orthogonalProjectionOnto_apply]
  rw [h1, h2]

/-- Adjoint identity `(V→_y(η))† = V←_y(η)` in `ContinuousLinearMap.adjoint`. -/
lemma adjoint_embeddedFwdTransport (E : Y → Submodule ℝ H) [∀ y, CompleteSpace (E y)]
    (y η : Y) :
    (embeddedFwdTransport E y η).adjoint = embeddedBackTransport E y η := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro v u
  rw [real_inner_comm, ← inner_embeddedFwdTransport_left, real_inner_comm]

/-- Coercivity estimate for `embeddedFwdTransport`:
`(1 - ‖P_η - P_y‖ ^ 2) * ‖u‖ ^ 2 ≤ ‖V→_y(η) u‖ ^ 2`. -/
lemma norm_embeddedFwdTransport_sq_ge (E : Y → Submodule ℝ H) [∀ y, CompleteSpace (E y)]
    (y η : Y) (u : E y) :
    (1 - ‖(E η).starProjection - (E y).starProjection‖ ^ 2) * ‖u‖ ^ 2 ≤
      ‖embeddedFwdTransport E y η u‖ ^ 2 := by
  have hpy : (E y).starProjection (u : H) = (u : H) :=
    Submodule.starProjection_eq_self_iff.mpr u.2
  have horth :
      ⟪(E η).starProjection (u : H), (u : H) - (E η).starProjection (u : H)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (E η).starProjection_inner_eq_zero (u : H) _ ((E η).starProjection_apply_mem (u : H))
  have hpyth :
      ‖(u : H)‖ ^ 2 =
        ‖(E η).starProjection (u : H)‖ ^ 2 + ‖(u : H) - (E η).starProjection (u : H)‖ ^ 2 := by
    have hsum : (E η).starProjection (u : H) + ((u : H) - (E η).starProjection (u : H)) = (u : H) :=
      add_sub_cancel _ _
    calc ‖(u : H)‖ ^ 2
        = ‖(E η).starProjection (u : H) + ((u : H) - (E η).starProjection (u : H))‖ ^ 2 := by
          rw [hsum]
      _ = ‖(E η).starProjection (u : H)‖ ^ 2 + ‖(u : H) - (E η).starProjection (u : H)‖ ^ 2 := by
          rw [norm_add_sq_real, horth, mul_zero, add_zero]
  have hdiff : (u : H) - (E η).starProjection (u : H) =
      -((E η).starProjection - (E y).starProjection) (u : H) := by
    simp [hpy]
  have hbound : ‖(u : H) - (E η).starProjection (u : H)‖ ≤
      ‖(E η).starProjection - (E y).starProjection‖ * ‖(u : H)‖ := by
    rw [hdiff, norm_neg]
    exact ((E η).starProjection - (E y).starProjection).le_opNorm (u : H)
  have hbound_sq : ‖(u : H) - (E η).starProjection (u : H)‖ ^ 2 ≤
      (‖(E η).starProjection - (E y).starProjection‖ * ‖(u : H)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hbound 2
  have hnorm_fwd : ‖embeddedFwdTransport E y η u‖ = ‖(E η).starProjection (u : H)‖ := by
    change ‖((E η).orthogonalProjectionOnto (u : H) : H)‖ = ‖(E η).starProjection (u : H)‖
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
  have hnorm_u : ‖u‖ = ‖(u : H)‖ := rfl
  rw [hnorm_fwd, hnorm_u]
  nlinarith [mul_pow ‖(E η).starProjection - (E y).starProjection‖ ‖(u : H)‖ 2]

/-- Local injectivity of `embeddedFwdTransport` when `‖P_η - P_y‖ < 1`. -/
lemma embeddedFwdTransport_injective_of_norm_sub_lt_one (E : Y → Submodule ℝ H)
    [∀ y, CompleteSpace (E y)] {y η : Y}
    (h : ‖(E η).starProjection - (E y).starProjection‖ < 1) :
    Function.Injective (embeddedFwdTransport E y η) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  have hge := norm_embeddedFwdTransport_sq_ge E y η u
  rw [hu, norm_zero, zero_pow two_ne_zero] at hge
  have hpos : 0 < 1 - ‖(E η).starProjection - (E y).starProjection‖ ^ 2 := by
    nlinarith [norm_nonneg ((E η).starProjection - (E y).starProjection)]
  have hnsq : ‖u‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hge hpos
  have hnorm0 : ‖u‖ = 0 := by nlinarith [norm_nonneg u]
  exact norm_eq_zero.mp hnorm0

/-- Local bijectivity of `embeddedFwdTransport` when `‖P_η - P_y‖ < 1`. -/
theorem embeddedFwdTransport_bijective_of_norm_sub_lt_one (E : Y → Submodule ℝ H)
    [∀ y, CompleteSpace (E y)] {y η : Y}
    (h : ‖(E η).starProjection - (E y).starProjection‖ < 1) :
    Function.Bijective (embeddedFwdTransport E y η) := by
  have hinj : Function.Injective (embeddedFwdTransport E y η) :=
    embeddedFwdTransport_injective_of_norm_sub_lt_one E h
  refine ⟨hinj, ?_⟩
  have hpos : 0 < 1 - ‖(E η).starProjection - (E y).starProjection‖ ^ 2 := by
    nlinarith [norm_nonneg ((E η).starProjection - (E y).starProjection)]
  set c : ℝ := Real.sqrt (1 - ‖(E η).starProjection - (E y).starProjection‖ ^ 2) with hc_def
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hpos
  have hcoerc : ∀ u : E y, c * ‖u‖ ≤ ‖embeddedFwdTransport E y η u‖ := by
    intro u
    have hsq : (c * ‖u‖) ^ 2 ≤ ‖embeddedFwdTransport E y η u‖ ^ 2 := by
      rw [mul_pow, hc_def, Real.sq_sqrt hpos.le]
      exact norm_embeddedFwdTransport_sq_ge E y η u
    nlinarith [norm_nonneg u, norm_nonneg (embeddedFwdTransport E y η u)]
  have hclosed : IsClosed ((embeddedFwdTransport E y η).range : Set (E η)) := by
    refine IsSeqClosed.isClosed fun seq w hseq hlim ↦ ?_
    choose u hu using hseq
    have hcauchy_w : CauchySeq seq := hlim.cauchySeq
    have hcauchy_u : CauchySeq u := by
      rw [Metric.cauchySeq_iff] at hcauchy_w ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hcauchy_w (c * ε) (mul_pos hc_pos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have hdist := hN m hm n hn
      rw [dist_eq_norm, ← hu m, ← hu n, ← map_sub] at hdist
      have hle := hcoerc (u m - u n)
      rw [dist_eq_norm]
      have hmul : c * ‖u m - u n‖ < c * ε := lt_of_le_of_lt hle hdist
      exact lt_of_mul_lt_mul_left hmul hc_pos.le
    obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hcauchy_u
    have hlim_img : Tendsto (fun n ↦ embeddedFwdTransport E y η (u n)) atTop
        (𝓝 (embeddedFwdTransport E y η u₀)) :=
      (embeddedFwdTransport E y η).continuous.continuousAt.tendsto.comp hu₀
    have hseq_eq : (fun n ↦ embeddedFwdTransport E y η (u n)) = seq := funext hu
    rw [hseq_eq] at hlim_img
    exact ⟨u₀, tendsto_nhds_unique hlim_img hlim⟩
  have hsym : ‖(E y).starProjection - (E η).starProjection‖ < 1 := by
    rwa [← norm_neg, neg_sub]
  have hker_adj : (embeddedFwdTransport E y η).adjoint.ker = ⊥ := by
    rw [adjoint_embeddedFwdTransport, embeddedBackTransport_eq_fwdTransport_swap]
    exact LinearMap.ker_eq_bot.mpr (embeddedFwdTransport_injective_of_norm_sub_lt_one E hsym)
  have horth_bot : (embeddedFwdTransport E y η).rangeᗮ = ⊥ := by
    rw [ContinuousLinearMap.orthogonal_range, hker_adj]
  have hcomplete_range : CompleteSpace (embeddedFwdTransport E y η).range :=
    hclosed.completeSpace_coe
  have hrange_top : (embeddedFwdTransport E y η).range = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal (embeddedFwdTransport E y η).range, horth_bot,
      Submodule.bot_orthogonal_eq_top]
  exact LinearMap.range_eq_top.mp hrange_top

/-- Local bijectivity of `embeddedBackTransport` when `‖P_η - P_y‖ < 1`. -/
theorem embeddedBackTransport_bijective_of_norm_sub_lt_one (E : Y → Submodule ℝ H)
    [∀ y, CompleteSpace (E y)] {y η : Y}
    (h : ‖(E η).starProjection - (E y).starProjection‖ < 1) :
    Function.Bijective (embeddedBackTransport E y η) := by
  have hsym : ‖(E y).starProjection - (E η).starProjection‖ < 1 := by
    rwa [← norm_neg, neg_sub]
  exact embeddedFwdTransport_bijective_of_norm_sub_lt_one E hsym

/-- The forward orthogonal-projection transport as a continuous linear equivalence whenever
`‖P_η - P_y‖ < 1`. -/
noncomputable def embeddedFwdTransportEquiv (E : Y → Submodule ℝ H) [∀ y, CompleteSpace (E y)]
    {y η : Y} (h : ‖(E η).starProjection - (E y).starProjection‖ < 1) :
    E y ≃L[ℝ] E η :=
  ContinuousLinearEquiv.ofBijective (embeddedFwdTransport E y η)
    (LinearMap.ker_eq_bot.mpr (embeddedFwdTransport_bijective_of_norm_sub_lt_one E h).1)
    (LinearMap.range_eq_top.mpr (embeddedFwdTransport_bijective_of_norm_sub_lt_one E h).2)

/-- The backward orthogonal-projection transport as a continuous linear equivalence whenever
`‖P_η - P_y‖ < 1`. -/
noncomputable def embeddedBackTransportEquiv (E : Y → Submodule ℝ H) [∀ y, CompleteSpace (E y)]
    {y η : Y} (h : ‖(E η).starProjection - (E y).starProjection‖ < 1) :
    E η ≃L[ℝ] E y :=
  ContinuousLinearEquiv.ofBijective (embeddedBackTransport E y η)
    (LinearMap.ker_eq_bot.mpr (embeddedBackTransport_bijective_of_norm_sub_lt_one E h).1)
    (LinearMap.range_eq_top.mpr (embeddedBackTransport_bijective_of_norm_sub_lt_one E h).2)

@[simp, grind =]
lemma embeddedFwdTransportEquiv_apply (E : Y → Submodule ℝ H) [∀ y, CompleteSpace (E y)]
    {y η : Y} (h : ‖(E η).starProjection - (E y).starProjection‖ < 1) (u : E y) :
    embeddedFwdTransportEquiv E h u = embeddedFwdTransport E y η u := by
  rfl

@[simp, grind =]
lemma embeddedBackTransportEquiv_apply (E : Y → Submodule ℝ H) [∀ y, CompleteSpace (E y)]
    {y η : Y} (h : ‖(E η).starProjection - (E y).starProjection‖ < 1) (v : E η) :
    embeddedBackTransportEquiv E h v = embeddedBackTransport E y η v := by
  rfl

end TransportsBasic

/-! ### Primal and dual connection maps for embedded vector bundles -/

section RestrictCovector

variable {Y : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Restriction of an ambient covector field `lH : Y → StrongDual ℝ H` to the fibres `E η`:
`l(η) = lH(η) ∘ ι_H(η)`. -/
noncomputable def restrictCovector (E : Y → Submodule ℝ H) (lH : Y → StrongDual ℝ H) (η : Y) :
    StrongDual ℝ (E η) :=
  (lH η).comp (E η).subtypeL

lemma restrictCovector_def (E : Y → Submodule ℝ H) (lH : Y → StrongDual ℝ H) (η : Y) :
    restrictCovector E lH η = (lH η).comp (E η).subtypeL := by
  rfl

@[simp, grind =]
lemma restrictCovector_apply (E : Y → Submodule ℝ H) (lH : Y → StrongDual ℝ H) (η : Y)
    (v : E η) :
    restrictCovector E lH η v = lH η (v : H) := by
  rfl

/-- Pointwise evaluation identity for covector back-transport of a restricted ambient covector:
`V*_y(η) (lH(η)|_{E_η}) = (lH(η) ∘ P(η)) ∘ ι_H(y)`. -/
lemma embeddedCovectorBackTransport_restrictCovector (E : Y → Submodule ℝ H)
    [∀ y, CompleteSpace (E y)] (lH : Y → StrongDual ℝ H) (y η : Y) :
    embeddedCovectorBackTransport E y η (restrictCovector E lH η) =
      ((lH η).comp (E η).starProjection).comp (E y).subtypeL := by
  ext u
  rfl

end RestrictCovector

section Connections

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Primal connection map for an embedded vector bundle: differentiating the orthogonally
back-transported section `η ↦ V←_y(η) e(η)` at `y` equals applying `P(y)` to the ambient
derivative of `η ↦ (e η : H)`. -/
theorem embedded_primalConnection_eq (E : Y → Submodule ℝ H) [∀ y, CompleteSpace (E y)]
    (e : ∀ η, E η) {y : Y}
    (he : MDifferentiableAt IY 𝓘(ℝ, H) (fun η ↦ (e η : H)) y)
    (δy : TangentSpace IY y) :
    mvfderiv IY (fun η ↦ embeddedBackTransport E y η (e η)) y δy =
      (E y).orthogonalProjectionOnto (mvfderiv IY (fun η ↦ (e η : H)) y δy) := by
  have hcomp :
      (fun η ↦ embeddedBackTransport E y η (e η)) =
        (E y).orthogonalProjectionOnto ∘ (fun η ↦ (e η : H)) := rfl
  rw [hcomp]
  exact (E y).orthogonalProjectionOnto.mvfderiv_comp_apply he δy

/-- Product rule for `mvfderiv` of pointwise composition of continuous linear maps into normed
spaces. -/
private lemma mvfderiv_clm_comp_apply
    {F₁ F₂ F₃ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    [NormedAddCommGroup F₃] [NormedSpace ℝ F₃]
    {g : Y → F₂ →L[ℝ] F₃} {f : Y → F₁ →L[ℝ] F₂} {y : Y}
    (hg : MDifferentiableAt IY 𝓘(ℝ, F₂ →L[ℝ] F₃) g y)
    (hf : MDifferentiableAt IY 𝓘(ℝ, F₁ →L[ℝ] F₂) f y)
    (δy : TangentSpace IY y) (v : F₁) :
    mvfderiv IY (fun η ↦ (g η).comp (f η)) y δy v =
      g y (mvfderiv IY f y δy v) + mvfderiv IY g y δy (f y v) := by
  let B : ((F₂ →L[ℝ] F₃) × (F₁ →L[ℝ] F₂)) → (F₁ →L[ℝ] F₃) := fun p ↦ p.1.comp p.2
  have hB : HasFDerivAt B
      ((compL ℝ F₁ F₂ F₃ (g y)).comp (snd ℝ (F₂ →L[ℝ] F₃) (F₁ →L[ℝ] F₂)) +
        ((compL ℝ F₁ F₂ F₃).flip (f y)).comp (fst ℝ (F₂ →L[ℝ] F₃) (F₁ →L[ℝ] F₂)))
      (g y, f y) :=
    (hasFDerivAt_fst (𝕜 := ℝ) (p := (g y, f y))).clm_comp
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (g y, f y)))
  let P : Y → (F₂ →L[ℝ] F₃) × (F₁ →L[ℝ] F₂) := fun η ↦ (g η, f η)
  have hpair_mdiff : MDifferentiableAt IY 𝓘(ℝ, (F₂ →L[ℝ] F₃) × (F₁ →L[ℝ] F₂)) P y :=
    hg.prodMk_space hf
  have hcomp_eq : (fun η ↦ (g η).comp (f η)) = B ∘ P := rfl
  have hB_diff : DifferentiableAt ℝ B (P y) := hB.differentiableAt
  rw [hcomp_eq, TauCeti.mvfderiv_comp_apply_of_differentiableAt hB_diff hpair_mdiff δy,
    show fderiv ℝ B (P y) = _ from hB.fderiv]
  have hfst : (fst ℝ (F₂ →L[ℝ] F₃) (F₁ →L[ℝ] F₂)) (mvfderiv IY P y δy) = mvfderiv IY g y δy :=
    ((fst ℝ (F₂ →L[ℝ] F₃) (F₁ →L[ℝ] F₂)).mvfderiv_comp_apply hpair_mdiff δy).symm
  have hsnd : (snd ℝ (F₂ →L[ℝ] F₃) (F₁ →L[ℝ] F₂)) (mvfderiv IY P y δy) = mvfderiv IY f y δy :=
    ((snd ℝ (F₂ →L[ℝ] F₃) (F₁ →L[ℝ] F₂)).mvfderiv_comp_apply hpair_mdiff δy).symm
  simp only [add_apply, comp_apply, compL_apply, flip_apply, hfst, hsnd]

/-- Differentiability of the back-transported restricted covector field
`η ↦ V*_y(η) (lH(η)|_{E_η})` at `y` when `lH` and `η ↦ P(η)` are differentiable at `y`. -/
theorem mdifferentiableAt_embeddedCovectorBackTransport (E : Y → Submodule ℝ H)
    [∀ y, CompleteSpace (E y)] (lH : Y → StrongDual ℝ H) {y : Y}
    (hlH : MDifferentiableAt IY 𝓘(ℝ, StrongDual ℝ H) lH y)
    (hP : MDifferentiableAt IY 𝓘(ℝ, H →L[ℝ] H) (fun η ↦ (E η).starProjection) y) :
    MDifferentiableAt IY 𝓘(ℝ, StrongDual ℝ (E y))
      (fun η ↦ embeddedCovectorBackTransport E y η (restrictCovector E lH η)) y := by
  have heq :
      (fun η ↦ embeddedCovectorBackTransport E y η (restrictCovector E lH η)) =
        ((E y).subtypeL.precomp ℝ) ∘ (fun η ↦ (lH η).comp (E η).starProjection) := by
    ext η u
    rfl
  rw [heq]
  exact ((E y).subtypeL.precomp ℝ).differentiable.comp_mdifferentiableAt (hlH.clm_comp hP)

/-- Dual connection map formula for an embedded vector bundle: for differentiable `lH` and
projection map `P(η) = (E η).starProjection`,
`(mvfderiv IY (η ↦ V*_y(η) (lH(η)|_{E_η})) y δy) e =
  (mvfderiv IY lH y δy) e + lH(y) ((mvfderiv IY P y δy) e)`. -/
theorem embedded_dualConnection_eq (E : Y → Submodule ℝ H) [∀ y, CompleteSpace (E y)]
    (lH : Y → StrongDual ℝ H) {y : Y}
    (hlH : MDifferentiableAt IY 𝓘(ℝ, StrongDual ℝ H) lH y)
    (hP : MDifferentiableAt IY 𝓘(ℝ, H →L[ℝ] H) (fun η ↦ (E η).starProjection) y)
    (δy : TangentSpace IY y) (e : E y) :
    mvfderiv IY (fun η ↦ embeddedCovectorBackTransport E y η (restrictCovector E lH η)) y δy e =
      mvfderiv IY lH y δy (e : H) +
        lH y (mvfderiv IY (fun η ↦ (E η).starProjection) y δy (e : H)) := by
  have hcomp_eq :
      (fun η ↦ embeddedCovectorBackTransport E y η (restrictCovector E lH η)) =
        ((E y).subtypeL.precomp ℝ) ∘ (fun η ↦ (lH η).comp (E η).starProjection) := by
    ext η u
    rfl
  rw [hcomp_eq, ((E y).subtypeL.precomp ℝ).mvfderiv_comp_apply (hlH.clm_comp hP) δy]
  simp only [precomp_apply, comp_apply, Submodule.subtypeL_apply]
  rw [mvfderiv_clm_comp_apply hlH hP δy (e : H)]
  have hpy : (E y).starProjection (e : H) = (e : H) :=
    Submodule.starProjection_eq_self_iff.mpr e.2
  rw [hpy, add_comm]

/-- Extension independence of the embedded dual connection formula: if two differentiable ambient
covector fields `lH₁, lH₂ : Y → StrongDual ℝ H` restrict to the same fibrewise covector field on
`E`, then `lH₁'(y) δy e + lH₁(y) (P'(y) δy e) = lH₂'(y) δy e + lH₂(y) (P'(y) δy e)`. -/
theorem embedded_dualConnection_extension_indep (E : Y → Submodule ℝ H) [∀ y, CompleteSpace (E y)]
    {lH₁ lH₂ : Y → StrongDual ℝ H} {y : Y}
    (heq : ∀ η, restrictCovector E lH₁ η = restrictCovector E lH₂ η)
    (hlH₁ : MDifferentiableAt IY 𝓘(ℝ, StrongDual ℝ H) lH₁ y)
    (hlH₂ : MDifferentiableAt IY 𝓘(ℝ, StrongDual ℝ H) lH₂ y)
    (hP : MDifferentiableAt IY 𝓘(ℝ, H →L[ℝ] H) (fun η ↦ (E η).starProjection) y)
    (δy : TangentSpace IY y) (e : E y) :
    mvfderiv IY lH₁ y δy (e : H) +
        lH₁ y (mvfderiv IY (fun η ↦ (E η).starProjection) y δy (e : H)) =
      mvfderiv IY lH₂ y δy (e : H) +
        lH₂ y (mvfderiv IY (fun η ↦ (E η).starProjection) y δy (e : H)) := by
  rw [← embedded_dualConnection_eq E lH₁ hlH₁ hP δy e,
    ← embedded_dualConnection_eq E lH₂ hlH₂ hP δy e]
  have hfun :
      (fun η ↦ embeddedCovectorBackTransport E y η (restrictCovector E lH₁ η)) =
        (fun η ↦ embeddedCovectorBackTransport E y η (restrictCovector E lH₂ η)) := by
    ext η u
    rw [heq η]
  rw [hfun]

end Connections

/-! ### Submersed vector bundles and Lagrange multipliers (general Banach codomain) -/

section SubmersedDefs

variable {Y : Type*}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- The fibre `E_y = ker A(y)` of a submersed vector bundle defined by `A : Y → (H →L[ℝ] R)`. -/
def submersedFiber (A : Y → H →L[ℝ] R) (y : Y) : Submodule ℝ H :=
  (A y).ker

lemma submersedFiber_def (A : Y → H →L[ℝ] R) (y : Y) :
    submersedFiber A y = (A y).ker := by
  rfl

@[simp, grind =]
lemma mem_submersedFiber_iff (A : Y → H →L[ℝ] R) (y : Y) (v : H) :
    v ∈ submersedFiber A y ↔ A y v = 0 := by
  exact Iff.rfl

/-- Restriction `A_K(y) : (ker A(y))ᗮ →L[ℝ] R` of `A(y)` to the orthogonal complement of its
kernel. -/
noncomputable def submersedOrthMap (A : Y → H →L[ℝ] R) (y : Y) :
    (submersedFiber A y)ᗮ →L[ℝ] R :=
  (A y).comp (submersedFiber A y)ᗮ.subtypeL

lemma submersedOrthMap_def (A : Y → H →L[ℝ] R) (y : Y) :
    submersedOrthMap A y = (A y).comp (submersedFiber A y)ᗮ.subtypeL := by
  rfl

@[simp, grind =]
lemma submersedOrthMap_apply (A : Y → H →L[ℝ] R) (y : Y) (w : (submersedFiber A y)ᗮ) :
    submersedOrthMap A y w = A y (w : H) := by
  rfl

end SubmersedDefs

section SubmersedCompleteH

variable {Y : Type*}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]

/-- Every fibre `submersedFiber A y = ker A(y)` is closed and hence complete. -/
instance instCompleteSpaceSubmersedFiber (A : Y → H →L[ℝ] R) (y : Y) :
    CompleteSpace (submersedFiber A y) :=
  (A y).isClosed_ker.completeSpace_coe

/-- The restriction `A_K(y) : (ker A(y))ᗮ →L[ℝ] R` is bijective whenever `A(y)` is surjective. -/
theorem submersedOrthMap_bijective (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (y : Y) :
    Function.Bijective (submersedOrthMap A y) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro w hw
    have hmem_ker : (w : H) ∈ submersedFiber A y := hw
    have hmem_orth : (w : H) ∈ (submersedFiber A y)ᗮ := w.2
    have hzero : (w : H) = 0 := by
      have hinner : ⟪(w : H), (w : H)⟫_ℝ = 0 := hmem_orth (w : H) hmem_ker
      exact inner_self_eq_zero.mp hinner
    exact Subtype.ext hzero
  · intro r
    obtain ⟨v, hv⟩ := hSurj y r
    refine ⟨(submersedFiber A y)ᗮ.orthogonalProjectionOnto v, ?_⟩
    have hker : (submersedFiber A y).starProjection v ∈ submersedFiber A y :=
      (submersedFiber A y).starProjection_apply_mem v
    have hAv : A y ((submersedFiber A y).starProjection v) = 0 :=
      (mem_submersedFiber_iff A y _).mp hker
    simp only [submersedOrthMap_apply, Submodule.coe_orthogonalProjectionOnto_apply,
      Submodule.starProjection_orthogonal_val, map_sub, hAv, sub_zero, hv]

end SubmersedCompleteH

section SubmersedBanachEquiv

variable {Y : Type*}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]

/-- Continuous linear isomorphism `A_K(y) : (ker A(y))ᗮ ≃L[ℝ] R` constructed by the open mapping
theorem when `A(y)` is surjective. -/
noncomputable def submersedOrthEquiv (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (y : Y) :
    (submersedFiber A y)ᗮ ≃L[ℝ] R :=
  ContinuousLinearEquiv.ofBijective (submersedOrthMap A y)
    (LinearMap.ker_eq_bot.mpr (submersedOrthMap_bijective A hSurj y).1)
    (LinearMap.range_eq_top.mpr (submersedOrthMap_bijective A hSurj y).2)

@[simp, grind =]
lemma submersedOrthEquiv_apply (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (y : Y) (w : (submersedFiber A y)ᗮ) :
    submersedOrthEquiv A hSurj y w = A y (w : H) := by
  rfl

@[simp, grind =]
lemma apply_submersedOrthEquiv_symm (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (y : Y) (r : R) :
    A y ((submersedOrthEquiv A hSurj y).symm r : H) = r := by
  have h := (submersedOrthEquiv A hSurj y).apply_symm_apply r
  rwa [submersedOrthEquiv_apply] at h

/-- The Lagrange multiplier `λ(y) = -(A_K(y)^*)⁻¹ (lH(y)|_{(ker A(y))ᗮ}) ∈ R^*` associated to
a surjective operator family `A` and ambient covector field `lH`. -/
noncomputable def lagrangeMultiplier (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (lH : Y → StrongDual ℝ H) (y : Y) :
    StrongDual ℝ R :=
  -((lH y).comp ((submersedFiber A y)ᗮ.subtypeL.comp
    (submersedOrthEquiv A hSurj y).symm.toContinuousLinearMap))

lemma lagrangeMultiplier_def (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (lH : Y → StrongDual ℝ H) (y : Y) :
    lagrangeMultiplier A hSurj lH y =
      -((lH y).comp ((submersedFiber A y)ᗮ.subtypeL.comp
        (submersedOrthEquiv A hSurj y).symm.toContinuousLinearMap)) := by
  rfl

@[simp, grind =]
lemma lagrangeMultiplier_apply (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (lH : Y → StrongDual ℝ H) (y : Y) (r : R) :
    lagrangeMultiplier A hSurj lH y r = -lH y ((submersedOrthEquiv A hSurj y).symm r : H) := by
  rfl

/-- Existence property of the Lagrange multiplier: `(lH(y) + λ(y) ∘ A(y)) w = 0` for all
`w ∈ (ker A(y))ᗮ`. -/
theorem lagrangeMultiplier_spec (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (lH : Y → StrongDual ℝ H) (y : Y)
    {w : H} (hw : w ∈ (submersedFiber A y)ᗮ) :
    (lH y + (lagrangeMultiplier A hSurj lH y).comp (A y)) w = 0 := by
  let w' : (submersedFiber A y)ᗮ := ⟨w, hw⟩
  have hinv : (submersedOrthEquiv A hSurj y).symm (A y w) = w' := by
    have h1 : A y w = submersedOrthEquiv A hSurj y w' :=
      (submersedOrthEquiv_apply A hSurj y w').symm
    rw [h1]
    exact (submersedOrthEquiv A hSurj y).symm_apply_apply w'
  simp only [add_apply, comp_apply, lagrangeMultiplier_apply, hinv]
  change lH y w + -lH y w = 0
  ring

/-- Uniqueness of the Lagrange multiplier: any `μ ∈ R^*` satisfying
`(lH(y) + μ ∘ A(y)) w = 0` for all `w ∈ (ker A(y))ᗮ` equals `lagrangeMultiplier A hSurj lH y`. -/
theorem lagrangeMultiplier_unique (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (lH : Y → StrongDual ℝ H) (y : Y)
    {μ : StrongDual ℝ R}
    (hμ : ∀ w ∈ (submersedFiber A y)ᗮ, (lH y + μ.comp (A y)) w = 0) :
    μ = lagrangeMultiplier A hSurj lH y := by
  ext r
  let w : (submersedFiber A y)ᗮ := (submersedOrthEquiv A hSurj y).symm r
  have h1 := hμ (w : H) w.2
  simp only [add_apply, comp_apply] at h1
  have hAw : A y (w : H) = r := apply_submersedOrthEquiv_symm A hSurj y r
  rw [hAw] at h1
  rw [lagrangeMultiplier_apply]
  change μ r = -lH y (w : H)
  linarith

/-- Optimality equivalence: `lH(y)` vanishes on `ker A(y)` if and only if
`lH(y) + λ(y) ∘ A(y)` vanishes on the whole ambient Hilbert space `H`. -/
theorem restrictCovector_eq_zero_iff_lagrange (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (lH : Y → StrongDual ℝ H) (y : Y) :
    (∀ e ∈ submersedFiber A y, lH y e = 0) ↔
      (∀ v : H, (lH y + (lagrangeMultiplier A hSurj lH y).comp (A y)) v = 0) := by
  constructor
  · intro hker v
    have hv : v = (submersedFiber A y).starProjection v +
        (v - (submersedFiber A y).starProjection v) := by abel
    rw [hv, map_add]
    have h1 : (lH y + (lagrangeMultiplier A hSurj lH y).comp (A y))
        ((submersedFiber A y).starProjection v) = 0 := by
      have hmem : (submersedFiber A y).starProjection v ∈ submersedFiber A y :=
        (submersedFiber A y).starProjection_apply_mem v
      have hA0 : A y ((submersedFiber A y).starProjection v) = 0 :=
        (mem_submersedFiber_iff A y _).mp hmem
      simp [hker _ hmem, hA0]
    have h2 : (lH y + (lagrangeMultiplier A hSurj lH y).comp (A y))
        (v - (submersedFiber A y).starProjection v) = 0 :=
      lagrangeMultiplier_spec A hSurj lH y
        ((submersedFiber A y).sub_starProjection_mem_orthogonal v)
    rw [h1, h2, add_zero]
  · intro hall e he
    have h1 := hall e
    have hA0 : A y e = 0 := (mem_submersedFiber_iff A y e).mp he
    simpa [hA0] using h1

/-- Projection-Lagrange identity: for every `v : H`,
`lH(y) (v - P(y) v) + λ(y) (A(y) v) = 0`. -/
theorem lagrangeMultiplier_sub_starProjection_add (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (lH : Y → StrongDual ℝ H) (y : Y) (v : H) :
    lH y (v - (submersedFiber A y).starProjection v) + lagrangeMultiplier A hSurj lH y (A y v) =
      0 := by
  have h1 := lagrangeMultiplier_spec A hSurj lH y
    ((submersedFiber A y).sub_starProjection_mem_orthogonal v)
  have hA0 : A y ((submersedFiber A y).starProjection v) = 0 :=
    (mem_submersedFiber_iff A y _).mp ((submersedFiber A y).starProjection_apply_mem v)
  rw [add_apply, comp_apply, map_sub (A y), hA0, sub_zero] at h1
  exact h1

end SubmersedBanachEquiv

section SubmersedBanachDeriv

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]

/-- The real Hilbert-space adjoint map `B ↦ B†` is a continuous `ℝ`-linear map. -/
private noncomputable def realAdjointCLM
    (E₁ E₂ : Type*) [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] :
    (E₁ →L[ℝ] E₂) →L[ℝ] (E₂ →L[ℝ] E₁) :=
  (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := E₁)
    (F := E₂)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma mdifferentiableAt_adjoint
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {B : Y → E₁ →L[ℝ] E₂} {y : Y} (hB : MDifferentiableAt IY 𝓘(ℝ, E₁ →L[ℝ] E₂) B y) :
    MDifferentiableAt IY 𝓘(ℝ, E₂ →L[ℝ] E₁) (fun η ↦ (B η).adjoint) y :=
  (realAdjointCLM E₁ E₂).differentiable.comp_mdifferentiableAt hB

private noncomputable def submersedLocalOrthOp (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (y η : Y) :
    (submersedFiber A y)ᗮ →L[ℝ] (submersedFiber A y)ᗮ :=
  (submersedOrthEquiv A hSurj y).symm.toContinuousLinearMap.comp
    ((A η).comp (submersedFiber A y)ᗮ.subtypeL)

private noncomputable def submersedLocalOrthInv (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (y η : Y) : R →L[ℝ] (submersedFiber A y)ᗮ :=
  (Ring.inverse (submersedLocalOrthOp A hSurj y η)).comp
    (submersedOrthEquiv A hSurj y).symm.toContinuousLinearMap

omit [TopologicalSpace Y] in
private lemma isUnit_submersedLocalOrthOp_self (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (y : Y) :
    IsUnit (submersedLocalOrthOp A hSurj y y) := by
  have h1 : submersedLocalOrthOp A hSurj y y = 1 := by
    ext1 w; exact (submersedOrthEquiv A hSurj y).symm_apply_apply w
  exact h1 ▸ isUnit_one

private lemma mdifferentiableAt_submersedLocalOrthInv (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) {y : Y}
    (hA : MDifferentiableAt IY 𝓘(ℝ, H →L[ℝ] R) A y) :
    MDifferentiableAt IY 𝓘(ℝ, R →L[ℝ] (submersedFiber A y)ᗮ)
      (submersedLocalOrthInv A hSurj y) y := by
  have hM : MDifferentiableAt IY 𝓘(ℝ, (submersedFiber A y)ᗮ →L[ℝ] (submersedFiber A y)ᗮ)
      (submersedLocalOrthOp A hSurj y) y :=
    mdifferentiableAt_const.clm_comp (hA.clm_comp mdifferentiableAt_const)
  exact ((differentiableAt_inverse (𝕜 := ℝ)
    (isUnit_submersedLocalOrthOp_self A hSurj y)).comp_mdifferentiableAt hM).clm_comp
      mdifferentiableAt_const

private lemma eventually_submersedLocalOrthInv (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) {y : Y}
    (hA : MDifferentiableAt IY 𝓘(ℝ, H →L[ℝ] R) A y) :
    ∀ᶠ η in 𝓝 y,
      (∀ r : R, A η (submersedLocalOrthInv A hSurj y η r : H) = r) ∧
        (∀ w : (submersedFiber A y)ᗮ, submersedLocalOrthInv A hSurj y η (A η (w : H)) = w) := by
  have hM : MDifferentiableAt IY 𝓘(ℝ, (submersedFiber A y)ᗮ →L[ℝ] (submersedFiber A y)ᗮ)
      (submersedLocalOrthOp A hSurj y) y :=
    mdifferentiableAt_const.clm_comp (hA.clm_comp mdifferentiableAt_const)
  have hMy := isUnit_submersedLocalOrthOp_self A hSurj y
  filter_upwards [hM.continuousAt.eventually (Units.isOpen.mem_nhds hMy)] with η huM
  refine ⟨fun r ↦ (submersedOrthEquiv A hSurj y).symm.injective ?_, fun w ↦ ?_⟩
  · exact DFunLike.congr_fun (Ring.mul_inverse_cancel (submersedLocalOrthOp A hSurj y η) huM)
      ((submersedOrthEquiv A hSurj y).symm r)
  · exact DFunLike.congr_fun (Ring.inverse_mul_cancel (submersedLocalOrthOp A hSurj y η) huM) w

/-- Automatic differentiability of the orthogonal projection `η ↦ (ker A(η)).starProjection` for
a general Banach codomain `R` when `A` is fibrewise surjective and differentiable at `y`. -/
theorem mdifferentiableAt_submersedFiber_starProjection (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) {y : Y}
    (hA : MDifferentiableAt IY 𝓘(ℝ, H →L[ℝ] R) A y) :
    MDifferentiableAt IY 𝓘(ℝ, H →L[ℝ] H) (fun η ↦ (submersedFiber A η).starProjection) y := by
  let B_inv := submersedLocalOrthInv A hSurj y
  have hBinv := mdifferentiableAt_submersedLocalOrthInv A hSurj hA
  let C : Y → submersedFiber A y →L[ℝ] (submersedFiber A y)ᗮ :=
    fun η ↦ -(B_inv η).comp ((A η).comp (submersedFiber A y).subtypeL)
  have hC : MDifferentiableAt IY 𝓘(ℝ, submersedFiber A y →L[ℝ] (submersedFiber A y)ᗮ) C y :=
    (hBinv.clm_comp (hA.clm_comp mdifferentiableAt_const)).neg
  have hCy : C y = 0 := by
    ext1 u; simp [C, (mem_submersedFiber_iff A y (u : H)).mp u.2]
  have hCadj := mdifferentiableAt_adjoint hC
  let T : Y → submersedFiber A y →L[ℝ] submersedFiber A y := fun η ↦ 1 + (C η).adjoint.comp (C η)
  have hT : MDifferentiableAt IY 𝓘(ℝ, submersedFiber A y →L[ℝ] submersedFiber A y) T y :=
    mdifferentiableAt_const.add (hCadj.clm_comp hC)
  have hTy_unit : IsUnit (T y) := (by simp [T, hCy] : T y = 1) ▸ isUnit_one
  have hTinv : MDifferentiableAt IY 𝓘(ℝ, submersedFiber A y →L[ℝ] submersedFiber A y)
      (fun η ↦ Ring.inverse (T η)) y :=
    (differentiableAt_inverse (𝕜 := ℝ) hTy_unit).comp_mdifferentiableAt hT
  let P_loc : Y → H →L[ℝ] H := fun η ↦
    ((submersedFiber A y).subtypeL + (submersedFiber A y)ᗮ.subtypeL.comp (C η)).comp
      ((Ring.inverse (T η)).comp
        ((submersedFiber A y).orthogonalProjectionOnto +
          (C η).adjoint.comp (submersedFiber A y)ᗮ.orthogonalProjectionOnto))
  have hPloc : MDifferentiableAt IY 𝓘(ℝ, H →L[ℝ] H) P_loc y :=
    (mdifferentiableAt_const.add (mdifferentiableAt_const.clm_comp hC)).clm_comp
      (hTinv.clm_comp (mdifferentiableAt_const.add (hCadj.clm_comp mdifferentiableAt_const)))
  refine hPloc.congr_of_eventuallyEq ?_
  filter_upwards [eventually_submersedLocalOrthInv A hSurj hA,
    hT.continuousAt.eventually (Units.isOpen.mem_nhds hTy_unit)] with η ⟨hAB, hBA⟩ huT
  ext v
  let rhs : submersedFiber A y :=
    (submersedFiber A y).orthogonalProjectionOnto v +
      (C η).adjoint ((submersedFiber A y)ᗮ.orthogonalProjectionOnto v)
  let u₀ : submersedFiber A y := Ring.inverse (T η) rhs
  have hPv : P_loc η v = (u₀ : H) + (C η u₀ : H) := rfl
  have hmem : P_loc η v ∈ submersedFiber A η := by
    have hCu₀ : C η u₀ = -B_inv η (A η (u₀ : H)) := rfl
    rw [mem_submersedFiber_iff, hPv, map_add, hCu₀, Submodule.coe_neg, map_neg,
      hAB (A η (u₀ : H)), add_neg_cancel]
  refine (submersedFiber A η).eq_starProjection_of_mem_of_inner_eq_zero hmem fun z hz ↦ ?_
  let z_K : submersedFiber A y := (submersedFiber A y).orthogonalProjectionOnto z
  let z_orth : (submersedFiber A y)ᗮ := (submersedFiber A y)ᗮ.orthogonalProjectionOnto z
  have hz_sum : (z_K : H) + (z_orth : H) = z :=
    (submersedFiber A y).starProjection_add_starProjection_orthogonal z
  have hz_orth_eq : z_orth = C η z_K := by
    have hAz_sum : A η (z_K : H) + A η (z_orth : H) = 0 := by
      rw [← map_add, hz_sum, (mem_submersedFiber_iff A η z).mp hz]
    calc z_orth = B_inv η (A η (z_orth : H)) := (hBA z_orth).symm
      _ = B_inv η (-A η (z_K : H)) := by rw [eq_neg_of_add_eq_zero_right hAz_sum]
      _ = C η z_K := map_neg (B_inv η) (A η (z_K : H))
  have hz_eq : z = (z_K : H) + (C η z_K : H) := by rw [← hz_orth_eq]; exact hz_sum.symm
  have hTu₀ : u₀ + (C η).adjoint (C η u₀) = rhs :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel (T η) huT) rhs
  have hzv : ⟪z, v⟫_ℝ = ⟪z_K, rhs⟫_ℝ := by
    rw [hz_eq, inner_add_left,
      ← (submersedFiber A y).inner_orthogonalProjectionOnto_eq_of_mem_left z_K v,
      ← (submersedFiber A y)ᗮ.inner_orthogonalProjectionOnto_eq_of_mem_left (C η z_K) v,
      ← ContinuousLinearMap.adjoint_inner_right (C η) z_K
        ((submersedFiber A y)ᗮ.orthogonalProjectionOnto v),
      ← inner_add_right]
  have hzP : ⟪z, P_loc η v⟫_ℝ = ⟪z_K, rhs⟫_ℝ := by
    have horth1 : ⟪(z_K : H), (C η u₀ : H)⟫_ℝ = 0 := (C η u₀).2 (z_K : H) z_K.2
    have horth2 : ⟪(C η z_K : H), (u₀ : H)⟫_ℝ = 0 := by
      rw [real_inner_comm]; exact (C η z_K).2 (u₀ : H) u₀.2
    have hadj : ⟪(C η z_K : H), (C η u₀ : H)⟫_ℝ = ⟪z_K, (C η).adjoint (C η u₀)⟫_ℝ :=
      (ContinuousLinearMap.adjoint_inner_right (C η) z_K (C η u₀)).symm
    have hKinner : ⟪(z_K : H), (u₀ : H)⟫_ℝ = ⟪z_K, u₀⟫_ℝ := rfl
    rw [hz_eq, hPv, inner_add_left, inner_add_right, inner_add_right, horth1, horth2,
      add_zero, zero_add, hKinner, hadj, ← inner_add_right, hTu₀]
  rw [real_inner_comm, inner_sub_right, hzv, hzP, sub_self]

/-- Automatic differentiability of the Lagrange multiplier `η ↦ λ(η)` for a general Banach
codomain `R` when `A` is fibrewise surjective and `lH` and `A` are differentiable at `y`. -/
theorem mdifferentiableAt_lagrangeMultiplier (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (lH : Y → StrongDual ℝ H) {y : Y}
    (hlH : MDifferentiableAt IY 𝓘(ℝ, StrongDual ℝ H) lH y)
    (hA : MDifferentiableAt IY 𝓘(ℝ, H →L[ℝ] R) A y) :
    MDifferentiableAt IY 𝓘(ℝ, StrongDual ℝ R) (lagrangeMultiplier A hSurj lH) y := by
  have hP := mdifferentiableAt_submersedFiber_starProjection A hSurj hA
  let S : Y → R →L[ℝ] H :=
    fun η ↦ (submersedFiber A y)ᗮ.subtypeL.comp (submersedLocalOrthInv A hSurj y η)
  have hS : MDifferentiableAt IY 𝓘(ℝ, R →L[ℝ] H) S y :=
    mdifferentiableAt_const.clm_comp (mdifferentiableAt_submersedLocalOrthInv A hSurj hA)
  let lam_loc : Y → StrongDual ℝ R := fun η ↦ -((lH η).comp
    ((ContinuousLinearMap.id ℝ H - (submersedFiber A η).starProjection).comp (S η)))
  refine ((hlH.clm_comp ((mdifferentiableAt_const.sub hP).clm_comp hS)).neg :
    MDifferentiableAt IY 𝓘(ℝ, StrongDual ℝ R) lam_loc y).congr_of_eventuallyEq ?_
  filter_upwards [eventually_submersedLocalOrthInv A hSurj hA] with η ⟨hAB, _⟩
  ext r
  have hid := lagrangeMultiplier_sub_starProjection_add A hSurj lH η (S η r)
  have hAS : A η (S η r) = r := hAB r
  rw [hAS] at hid
  change lagrangeMultiplier A hSurj lH η r =
    -lH η (S η r - (submersedFiber A η).starProjection (S η r))
  linarith

/-- Key derivative identity eliminating `P'(y)` in favour of `λ(y) ∘ A'(y)`:
for `e ∈ ker A(y)`, `λ(y) (A'(y) δy e) = lH(y) (P'(y) δy e)`. -/
theorem lagrangeMultiplier_deriv_eq_projection_deriv (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (lH : Y → StrongDual ℝ H) {y : Y}
    (hlH : MDifferentiableAt IY 𝓘(ℝ, StrongDual ℝ H) lH y)
    (hA : MDifferentiableAt IY 𝓘(ℝ, H →L[ℝ] R) A y)
    (δy : TangentSpace IY y) (e : submersedFiber A y) :
    lagrangeMultiplier A hSurj lH y (mvfderiv IY A y δy (e : H)) =
      lH y (mvfderiv IY (fun η ↦ (submersedFiber A η).starProjection) y δy (e : H)) := by
  have hP := mdifferentiableAt_submersedFiber_starProjection A hSurj hA
  have hlam := mdifferentiableAt_lagrangeMultiplier A hSurj lH hlH hA
  let P : Y → H →L[ℝ] H := fun η ↦ (submersedFiber A η).starProjection
  let lam : Y → StrongDual ℝ R := lagrangeMultiplier A hSurj lH
  let Q : Y → H →L[ℝ] H := (fun _ ↦ ContinuousLinearMap.id ℝ H) - P
  have hconst : MDifferentiableAt IY 𝓘(ℝ, H →L[ℝ] H) (fun _ : Y ↦ ContinuousLinearMap.id ℝ H) y :=
    mdifferentiableAt_const
  have hQ : MDifferentiableAt IY 𝓘(ℝ, H →L[ℝ] H) Q y := hconst.sub hP
  have h1 : MDifferentiableAt IY 𝓘(ℝ, StrongDual ℝ H) (fun η ↦ (lH η).comp (Q η)) y :=
    hlH.clm_comp hQ
  have h2 : MDifferentiableAt IY 𝓘(ℝ, StrongDual ℝ H) (fun η ↦ (lam η).comp (A η)) y :=
    hlam.clm_comp hA
  have hzero_fun :
      ((fun η ↦ (lH η).comp (Q η)) + (fun η ↦ (lam η).comp (A η))) = 0 := by
    ext η v
    simpa [Q, P, lam] using lagrangeMultiplier_sub_starProjection_add A hSurj lH η v
  have hsum_zero :
      mvfderiv IY ((fun η ↦ (lH η).comp (Q η)) + (fun η ↦ (lam η).comp (A η))) y δy (e : H) =
        0 := by
    rw [hzero_fun, mvfderiv_zero]
    rfl
  rw [mvfderiv_add h1 h2] at hsum_zero
  simp only [add_apply] at hsum_zero
  rw [mvfderiv_clm_comp_apply hlH hQ δy (e : H),
    mvfderiv_clm_comp_apply hlam hA δy (e : H)] at hsum_zero
  have hQ_mv : mvfderiv IY Q y = -mvfderiv IY P y := by
    rw [mvfderiv_sub hconst hP, mvfderiv_const, zero_sub]
  have hQe : Q y (e : H) = 0 := by
    have hPe : P y (e : H) = (e : H) := Submodule.starProjection_eq_self_iff.mpr e.2
    simp [Q, hPe]
  have hAe : A y (e : H) = 0 := (mem_submersedFiber_iff A y (e : H)).mp e.2
  rw [hQ_mv, hQe, hAe] at hsum_zero
  simp only [neg_apply, map_neg, map_zero, add_zero] at hsum_zero
  linarith

/-- Submersed dual connection formula for a general Banach codomain `R`:
`(mvfderiv IY (η ↦ V*_y(η) (lH(η)|_{ker A(η)})) y δy) e =
  (mvfderiv IY lH y δy) e + λ(y) ((mvfderiv IY A y δy) e)`. -/
theorem submersed_dualConnection_eq_lagrange (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (lH : Y → StrongDual ℝ H) {y : Y}
    (hlH : MDifferentiableAt IY 𝓘(ℝ, StrongDual ℝ H) lH y)
    (hA : MDifferentiableAt IY 𝓘(ℝ, H →L[ℝ] R) A y)
    (δy : TangentSpace IY y) (e : submersedFiber A y) :
    mvfderiv IY
        (fun η ↦ embeddedCovectorBackTransport (submersedFiber A) y η
          (restrictCovector (submersedFiber A) lH η)) y δy e =
      mvfderiv IY lH y δy (e : H) +
        lagrangeMultiplier A hSurj lH y (mvfderiv IY A y δy (e : H)) := by
  have hP := mdifferentiableAt_submersedFiber_starProjection A hSurj hA
  rw [embedded_dualConnection_eq (submersedFiber A) lH hlH hP δy e,
    lagrangeMultiplier_deriv_eq_projection_deriv A hSurj lH hlH hA δy e]

end SubmersedBanachDeriv

/-! ### Hilbert codomain: Gram operator, explicit formulas, and automatic differentiability -/

section SubmersedHilbert

variable {Y : Type*}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℝ R] [CompleteSpace R]

/-- The Gram operator `G(y) = A(y) ∘ A(y)† : R →L[ℝ] R` for a submersion into a Hilbert space. -/
noncomputable def submersedGramOp (A : Y → H →L[ℝ] R) (y : Y) : R →L[ℝ] R :=
  (A y).comp (A y).adjoint

lemma submersedGramOp_def (A : Y → H →L[ℝ] R) (y : Y) :
    submersedGramOp A y = (A y).comp (A y).adjoint := by
  rfl

@[simp, grind =]
lemma submersedGramOp_apply (A : Y → H →L[ℝ] R) (y : Y) (r : R) :
    submersedGramOp A y r = A y ((A y).adjoint r) := by
  rfl

/-- The Gram operator `A(y) ∘ A(y)†` is bijective whenever `A(y)` is surjective. -/
theorem submersedGramOp_bijective (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (y : Y) :
    Function.Bijective (submersedGramOp A y) := by
  have hker_adj : (A y).adjoint.ker = ⊥ := by
    rw [← ContinuousLinearMap.orthogonal_range, LinearMap.range_eq_top.mpr (hSurj y),
      Submodule.top_orthogonal_eq_bot]
  have hker_gram : (submersedGramOp A y).ker = ⊥ := by
    rw [submersedGramOp_def, ContinuousLinearMap.ker_self_comp_adjoint, hker_adj]
  have hinj : Function.Injective (submersedGramOp A y) := LinearMap.ker_eq_bot.mp hker_gram
  refine ⟨hinj, ?_⟩
  have hrange_adj : (A y).adjoint.range = (submersedFiber A y)ᗮ := by
    have hclosed : IsClosed ((A y).adjoint.range : Set H) := by
      have hcoerc : ∃ c > 0, ∀ r : R, c * ‖r‖ ≤ ‖(A y).adjoint r‖ := by
        let e : (submersedFiber A y)ᗮ ≃L[ℝ] R := submersedOrthEquiv A hSurj y
        let C : ℝ := ‖(e.symm : R →L[ℝ] (submersedFiber A y)ᗮ)‖
        have hC_nonneg : 0 ≤ C := norm_nonneg _
        have hpos : 0 < C + 1 := by linarith
        refine ⟨(C + 1)⁻¹, inv_pos.mpr hpos, fun r ↦ ?_⟩
        by_cases hr : r = 0
        · simp [hr]
        · have hnorm_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
          let w : (submersedFiber A y)ᗮ := e.symm r
          have hAw : A y (w : H) = r := apply_submersedOrthEquiv_symm A hSurj y r
          have hinner : ⟪(A y).adjoint r, (w : H)⟫_ℝ = ‖r‖ ^ 2 := by
            rw [ContinuousLinearMap.adjoint_inner_left, hAw, real_inner_self_eq_norm_sq]
          have hcs : ‖r‖ ^ 2 ≤ ‖(A y).adjoint r‖ * ‖(w : H)‖ := by
            calc ‖r‖ ^ 2 = ⟪(A y).adjoint r, (w : H)⟫_ℝ := hinner.symm
              _ ≤ |⟪(A y).adjoint r, (w : H)⟫_ℝ| := le_abs_self _
              _ ≤ ‖(A y).adjoint r‖ * ‖(w : H)‖ := abs_real_inner_le_norm _ _
          have hw_le : ‖(w : H)‖ ≤ (C + 1) * ‖r‖ := by
            have h1 : ‖w‖ ≤ C * ‖r‖ := (e.symm : R →L[ℝ] (submersedFiber A y)ᗮ).le_opNorm r
            have h2 : ‖(w : H)‖ = ‖w‖ := rfl
            rw [h2]
            nlinarith
          have hmul : ‖r‖ ^ 2 ≤ ‖(A y).adjoint r‖ * ((C + 1) * ‖r‖) :=
            le_trans hcs (mul_le_mul_of_nonneg_left hw_le (norm_nonneg _))
          have hmul2 : ‖r‖ ≤ (C + 1) * ‖(A y).adjoint r‖ := by nlinarith
          rw [inv_mul_le_iff₀ hpos]
          linarith
      obtain ⟨c, hc_pos, hcoerc⟩ := hcoerc
      refine IsSeqClosed.isClosed fun seq x hseq hlim ↦ ?_
      choose r hr using hseq
      have hcauchy_x : CauchySeq seq := hlim.cauchySeq
      have hcauchy_r : CauchySeq r := by
        rw [Metric.cauchySeq_iff] at hcauchy_x ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hcauchy_x (c * ε) (mul_pos hc_pos hε)
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        have hdist := hN m hm n hn
        rw [dist_eq_norm, ← hr m, ← hr n, ← map_sub] at hdist
        have hle := hcoerc (r m - r n)
        rw [dist_eq_norm]
        exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hle hdist) hc_pos.le
      obtain ⟨r₀, hr₀⟩ := cauchySeq_tendsto_of_complete hcauchy_r
      have hlim_img : Tendsto (fun n ↦ (A y).adjoint (r n)) atTop (𝓝 ((A y).adjoint r₀)) :=
        (A y).adjoint.continuous.continuousAt.tendsto.comp hr₀
      have hseq_eq : (fun n ↦ (A y).adjoint (r n)) = seq := funext hr
      rw [hseq_eq] at hlim_img
      exact ⟨r₀, tendsto_nhds_unique hlim_img hlim⟩
    have hcl_eq : (A y).adjoint.range.topologicalClosure = (A y).adjoint.range :=
      hclosed.submodule_topologicalClosure_eq
    rw [submersedFiber_def, ContinuousLinearMap.orthogonal_ker, hcl_eq]
  intro s
  let w : (submersedFiber A y)ᗮ := (submersedOrthEquiv A hSurj y).symm s
  have hw_mem : (w : H) ∈ (A y).adjoint.range := by
    rw [hrange_adj]
    exact w.2
  obtain ⟨r, hr⟩ := hw_mem
  refine ⟨r, ?_⟩
  have hr' : (A y).adjoint r = (w : H) := hr
  rw [submersedGramOp_apply, hr']
  exact apply_submersedOrthEquiv_symm A hSurj y s

/-- The Gram operator `A(y) ∘ A(y)†` as a continuous linear equivalence `R ≃L[ℝ] R`. -/
noncomputable def submersedGramEquiv (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (y : Y) : R ≃L[ℝ] R :=
  ContinuousLinearEquiv.ofBijective (submersedGramOp A y)
    (LinearMap.ker_eq_bot.mpr (submersedGramOp_bijective A hSurj y).1)
    (LinearMap.range_eq_top.mpr (submersedGramOp_bijective A hSurj y).2)

@[simp, grind =]
lemma submersedGramEquiv_apply (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (y : Y) (r : R) :
    submersedGramEquiv A hSurj y r = A y ((A y).adjoint r) := by
  rfl

/-- Explicit Hilbert-space formula for the orthogonal projection onto `ker A(y)`:
`P(y) = I - A(y)† ∘ (A(y) ∘ A(y)†)⁻¹ ∘ A(y)`. -/
theorem submersedFiber_starProjection_eq_hilbert (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (y : Y) :
    (submersedFiber A y).starProjection =
      ContinuousLinearMap.id ℝ H -
        (A y).adjoint.comp
          ((submersedGramEquiv A hSurj y).symm.toContinuousLinearMap.comp (A y)) := by
  ext v
  set z : H :=
    (A y).adjoint ((submersedGramEquiv A hSurj y).symm (A y v)) with hz_def
  have hv_mem : v - z ∈ submersedFiber A y := by
    rw [mem_submersedFiber_iff, map_sub, hz_def]
    have hinv : A y ((A y).adjoint ((submersedGramEquiv A hSurj y).symm (A y v))) = A y v :=
      (submersedGramEquiv A hSurj y).apply_symm_apply (A y v)
    rw [hinv, sub_self]
  have hz_orth : z ∈ (submersedFiber A y)ᗮ := by
    intro u hu
    have hu0 : A y u = 0 := (mem_submersedFiber_iff A y u).mp hu
    rw [hz_def, ContinuousLinearMap.adjoint_inner_right, hu0, inner_zero_left]
  have hproj := Submodule.eq_starProjection_of_mem_orthogonal' hv_mem hz_orth
    (by abel : v = (v - z) + z)
  simpa [hz_def] using hproj

/-- Relation between `(submersedOrthEquiv A hSurj y).symm` and the Gram inverse in the Hilbert
codomain case: `(A_K(y)⁻¹ r : H) = A(y)† ((A(y) A(y)†)⁻¹ r)`. -/
lemma coe_submersedOrthEquiv_symm_eq_hilbert (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (y : Y) (r : R) :
    ((submersedOrthEquiv A hSurj y).symm r : H) =
      (A y).adjoint ((submersedGramEquiv A hSurj y).symm r) := by
  have hz_orth :
      (A y).adjoint ((submersedGramEquiv A hSurj y).symm r) ∈ (submersedFiber A y)ᗮ := by
    intro u hu
    have hu0 : A y u = 0 := (mem_submersedFiber_iff A y u).mp hu
    rw [ContinuousLinearMap.adjoint_inner_right, hu0, inner_zero_left]
  let z : (submersedFiber A y)ᗮ :=
    ⟨(A y).adjoint ((submersedGramEquiv A hSurj y).symm r), hz_orth⟩
  have hAz : submersedOrthEquiv A hSurj y z = r := by
    rw [submersedOrthEquiv_apply]
    have hg := (submersedGramEquiv A hSurj y).apply_symm_apply r
    rwa [submersedGramEquiv_apply] at hg
  have heq : (submersedOrthEquiv A hSurj y).symm r = z := by
    rw [← hAz]
    exact (submersedOrthEquiv A hSurj y).symm_apply_apply z
  exact congrArg Subtype.val heq

/-- Explicit Hilbert-space formula for the Lagrange multiplier:
`λ(y) = -(lH(y) ∘ A(y)† ∘ (A(y) ∘ A(y)†)⁻¹)`. -/
theorem lagrangeMultiplier_eq_hilbert (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (lH : Y → StrongDual ℝ H) (y : Y) :
    lagrangeMultiplier A hSurj lH y =
      -((lH y).comp ((A y).adjoint.comp
        (submersedGramEquiv A hSurj y).symm.toContinuousLinearMap)) := by
  ext r
  rw [lagrangeMultiplier_apply, coe_submersedOrthEquiv_symm_eq_hilbert]
  rfl

end SubmersedHilbert

section SubmersedHilbertDeriv

variable {EY : Type*} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type*} [TopologicalSpace HY] {IY : ModelWithCorners ℝ EY HY}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace HY Y]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℝ R] [CompleteSpace R]

/-- Automatic differentiability of the orthogonal projection `η ↦ (ker A(η)).starProjection` for
a Hilbert codomain `R` when `A` is differentiable at `y`. -/
theorem mdifferentiableAt_submersedFiber_starProjection_hilbert (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) {y : Y}
    (hA : MDifferentiableAt IY 𝓘(ℝ, H →L[ℝ] R) A y) :
    MDifferentiableAt IY 𝓘(ℝ, H →L[ℝ] H)
      (fun η ↦ (submersedFiber A η).starProjection) y :=
  mdifferentiableAt_submersedFiber_starProjection A hSurj hA

/-- Automatic differentiability of the Lagrange multiplier `η ↦ λ(η)` for a Hilbert codomain `R`
when `A` and `lH` are differentiable at `y`. -/
theorem mdifferentiableAt_lagrangeMultiplier_hilbert (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (lH : Y → StrongDual ℝ H) {y : Y}
    (hlH : MDifferentiableAt IY 𝓘(ℝ, StrongDual ℝ H) lH y)
    (hA : MDifferentiableAt IY 𝓘(ℝ, H →L[ℝ] R) A y) :
    MDifferentiableAt IY 𝓘(ℝ, StrongDual ℝ R) (lagrangeMultiplier A hSurj lH) y :=
  mdifferentiableAt_lagrangeMultiplier A hSurj lH hlH hA

/-- Hilbert-codomain specialization of `submersed_dualConnection_eq_lagrange`. -/
theorem submersed_dualConnection_eq_lagrange_hilbert (A : Y → H →L[ℝ] R)
    (hSurj : ∀ y, Function.Surjective (A y)) (lH : Y → StrongDual ℝ H) {y : Y}
    (hlH : MDifferentiableAt IY 𝓘(ℝ, StrongDual ℝ H) lH y)
    (hA : MDifferentiableAt IY 𝓘(ℝ, H →L[ℝ] R) A y)
    (δy : TangentSpace IY y) (e : submersedFiber A y) :
    mvfderiv IY
        (fun η ↦ embeddedCovectorBackTransport (submersedFiber A) y η
          (restrictCovector (submersedFiber A) lH η)) y δy e =
      mvfderiv IY lH y δy (e : H) +
        lagrangeMultiplier A hSurj lH y (mvfderiv IY A y δy (e : H)) :=
  submersed_dualConnection_eq_lagrange A hSurj lH hlH hA δy e

end SubmersedHilbertDeriv

/-! ### Constrained optimization specialization -/

section ConstrainedOptBanach

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R] [CompleteSpace R]

/-- Constrained optimization specialization for `min_{x ∈ H} f(x)` subject to `c(x) = 0` with a
general Banach constraint codomain `R`: on any open submersion locus `U : Opens H` where
`fderiv ℝ c` is surjective, when `f' := fderiv ℝ f` and `c' := fderiv ℝ c` are differentiable at
`x`, the embedded dual covariant derivative of `f'` in direction `δx` agrees with the Hessian of
the Lagrangian `f''(x) δx e + λ(x) (c''(x) δx e)`. -/
theorem constrainedOpt_dualConnection_eq_lagrangianHessian
    {f : H → ℝ} {c : H → R} {U : Opens H}
    (hSurj : ∀ x : U, Function.Surjective (fderiv ℝ c (x : H)))
    {x : U}
    (hf' : DifferentiableAt ℝ (fderiv ℝ f) (x : H))
    (hc' : DifferentiableAt ℝ (fderiv ℝ c) (x : H))
    (δx : TangentSpace 𝓘(ℝ, H) x)
    (e : submersedFiber (fun z : U ↦ fderiv ℝ c (z : H)) x) :
    mvfderiv 𝓘(ℝ, H)
        (fun η : U ↦ embeddedCovectorBackTransport
          (submersedFiber (fun z : U ↦ fderiv ℝ c (z : H))) x η
          (restrictCovector (submersedFiber (fun z : U ↦ fderiv ℝ c (z : H)))
            (fun z : U ↦ fderiv ℝ f (z : H)) η)) x δx e =
      fderiv ℝ (fderiv ℝ f) (x : H)
          (NormedSpace.fromTangentSpace (x : H) (TauCeti.Manifold.tangentSpaceOpenEquiv x δx))
          (e : H) +
        lagrangeMultiplier (fun z : U ↦ fderiv ℝ c (z : H)) hSurj
          (fun z : U ↦ fderiv ℝ f (z : H)) x
          (fderiv ℝ (fderiv ℝ c) (x : H)
            (NormedSpace.fromTangentSpace (x : H) (TauCeti.Manifold.tangentSpaceOpenEquiv x δx))
            (e : H)) := by
  let A : U → H →L[ℝ] R := fun z ↦ fderiv ℝ c (z : H)
  let lH : U → StrongDual ℝ H := fun z ↦ fderiv ℝ f (z : H)
  have hcoe_mdiff : MDifferentiableAt 𝓘(ℝ, H) 𝓘(ℝ, H) (Subtype.val : U → H) x :=
    contMDiff_subtype_val.mdifferentiableAt one_ne_zero
  have hlH_mdiff : MDifferentiableAt 𝓘(ℝ, H) 𝓘(ℝ, StrongDual ℝ H) lH x :=
    hf'.mdifferentiableAt.comp x hcoe_mdiff
  have hA_mdiff : MDifferentiableAt 𝓘(ℝ, H) 𝓘(ℝ, H →L[ℝ] R) A x :=
    hc'.mdifferentiableAt.comp x hcoe_mdiff
  have hmain := submersed_dualConnection_eq_lagrange A hSurj lH hlH_mdiff hA_mdiff δx e
  have hmv_lH : mvfderiv 𝓘(ℝ, H) lH x δx =
      fderiv ℝ (fderiv ℝ f) (x : H)
        (NormedSpace.fromTangentSpace (x : H) (TauCeti.Manifold.tangentSpaceOpenEquiv x δx)) := by
    have hcomp := mvfderiv_comp_apply x hf'.mdifferentiableAt hcoe_mdiff δx
    rw [mvfderiv_eq_fderiv, comp_apply, TauCeti.Manifold.mfderiv_subtype_val] at hcomp
    exact hcomp
  have hmv_A : mvfderiv 𝓘(ℝ, H) A x δx =
      fderiv ℝ (fderiv ℝ c) (x : H)
        (NormedSpace.fromTangentSpace (x : H) (TauCeti.Manifold.tangentSpaceOpenEquiv x δx)) := by
    have hcomp := mvfderiv_comp_apply x hc'.mdifferentiableAt hcoe_mdiff δx
    rw [mvfderiv_eq_fderiv, comp_apply, TauCeti.Manifold.mfderiv_subtype_val] at hcomp
    exact hcomp
  rw [hmv_lH, hmv_A] at hmain
  exact hmain

end ConstrainedOptBanach

section ConstrainedOptHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {R : Type*} [NormedAddCommGroup R] [InnerProductSpace ℝ R] [CompleteSpace R]

/-- Hilbert-codomain specialization of `constrainedOpt_dualConnection_eq_lagrangianHessian`. -/
theorem constrainedOpt_dualConnection_eq_lagrangianHessian_hilbert
    {f : H → ℝ} {c : H → R} {U : Opens H}
    (hSurj : ∀ x : U, Function.Surjective (fderiv ℝ c (x : H)))
    {x : U}
    (hf' : DifferentiableAt ℝ (fderiv ℝ f) (x : H))
    (hc' : DifferentiableAt ℝ (fderiv ℝ c) (x : H))
    (δx : TangentSpace 𝓘(ℝ, H) x)
    (e : submersedFiber (fun z : U ↦ fderiv ℝ c (z : H)) x) :
    mvfderiv 𝓘(ℝ, H)
        (fun η : U ↦ embeddedCovectorBackTransport
          (submersedFiber (fun z : U ↦ fderiv ℝ c (z : H))) x η
          (restrictCovector (submersedFiber (fun z : U ↦ fderiv ℝ c (z : H)))
            (fun z : U ↦ fderiv ℝ f (z : H)) η)) x δx e =
      fderiv ℝ (fderiv ℝ f) (x : H)
          (NormedSpace.fromTangentSpace (x : H) (TauCeti.Manifold.tangentSpaceOpenEquiv x δx))
          (e : H) +
        lagrangeMultiplier (fun z : U ↦ fderiv ℝ c (z : H)) hSurj
          (fun z : U ↦ fderiv ℝ f (z : H)) x
          (fderiv ℝ (fderiv ℝ c) (x : H)
            (NormedSpace.fromTangentSpace (x : H) (TauCeti.Manifold.tangentSpaceOpenEquiv x δx))
            (e : H)) :=
  constrainedOpt_dualConnection_eq_lagrangianHessian hSurj hf' hc' δx e

end ConstrainedOptHilbert

/-! ### Concrete non-degenerate witness on the unit 2-sphere `S² ⊂ ℝ³` -/

section SphereWitness

/-- The ambient constraint `c(x) = ‖x‖² - 1` defining the unit 2-sphere in `ℝ³`. -/
noncomputable def sphereConstraintMap (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖x‖ ^ 2 - 1

/-- The derivative `A(y) = 2 • ⟪y, ·⟫` of `sphereConstraintMap` restricted to the unit 2-sphere
`S² = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
noncomputable def sphereConstraintDeriv
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (2 : ℝ) • innerSL ℝ (y : EuclideanSpace ℝ (Fin 3))

lemma sphereConstraintMap_def (x : EuclideanSpace ℝ (Fin 3)) :
    sphereConstraintMap x = ‖x‖ ^ 2 - 1 := by
  rfl

lemma sphereConstraintDeriv_def (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereConstraintDeriv y = (2 : ℝ) • innerSL ℝ (y : EuclideanSpace ℝ (Fin 3)) := by
  rfl

@[simp, grind =]
lemma sphereConstraintDeriv_apply (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : EuclideanSpace ℝ (Fin 3)) :
    sphereConstraintDeriv y v = 2 * ⟪(y : EuclideanSpace ℝ (Fin 3)), v⟫_ℝ := by
  rfl

/-- `sphereConstraintDeriv y` equals the Fréchet derivative of `sphereConstraintMap` at `y`. -/
theorem fderiv_sphereConstraintMap (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    fderiv ℝ sphereConstraintMap (y : EuclideanSpace ℝ (Fin 3)) = sphereConstraintDeriv y := by
  have hd : HasFDerivAt sphereConstraintMap (sphereConstraintDeriv y)
      (y : EuclideanSpace ℝ (Fin 3)) := by
    have h1 := (hasStrictFDerivAt_norm_sq (y : EuclideanSpace ℝ (Fin 3))).hasFDerivAt
    have h2 := h1.sub (hasFDerivAt_const (1 : ℝ) (y : EuclideanSpace ℝ (Fin 3)))
    have hfun :
        ((fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) - fun _ ↦ (1 : ℝ)) = sphereConstraintMap :=
      rfl
    rw [hfun, sub_zero] at h2
    refine h2.congr_fderiv ?_
    ext v
    simp only [smul_apply, sphereConstraintDeriv_apply, innerSL_apply_apply]
    norm_num
  exact hd.fderiv

/-- `sphereConstraintDeriv y` is surjective at every point `y ∈ S²`. -/
theorem sphereConstraintDeriv_surjective
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Function.Surjective (sphereConstraintDeriv y) := by
  intro r
  refine ⟨((r / 2) : ℝ) • (y : EuclideanSpace ℝ (Fin 3)), ?_⟩
  have hnorm : ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simp
  rw [sphereConstraintDeriv_apply, inner_smul_right, real_inner_self_eq_norm_sq, hnorm]
  ring

/-- The submersed fibre `ker (sphereConstraintDeriv y)` coincides with the tangent hyperplane
`(ℝ ∙ (y : EuclideanSpace ℝ (Fin 3)))ᗮ`. -/
theorem sphereSubmersedFiber_eq (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    submersedFiber sphereConstraintDeriv y =
      (ℝ ∙ (y : EuclideanSpace ℝ (Fin 3)))ᗮ := by
  ext v
  rw [mem_submersedFiber_iff, sphereConstraintDeriv_apply,
    Submodule.mem_orthogonal_singleton_iff_inner_right]
  constructor
  · intro h
    linarith
  · intro h
    rw [h, mul_zero]

/-- Explicit evaluation of the Lagrange multiplier on `S²`:
`lagrangeMultiplier sphereConstraintDeriv ... lH y r = -(1 / 2) * lH y (y : ℝ³) * r`. -/
theorem sphereLagrangeMultiplier_eq
    (lH : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (r : ℝ) :
    lagrangeMultiplier sphereConstraintDeriv sphereConstraintDeriv_surjective lH y r =
      -(1 / 2 : ℝ) * lH y (y : EuclideanSpace ℝ (Fin 3)) * r := by
  let μ : StrongDual ℝ ℝ :=
    (-(1 / 2 : ℝ) * lH y (y : EuclideanSpace ℝ (Fin 3))) • ContinuousLinearMap.id ℝ ℝ
  have hμ :
      ∀ w ∈ (submersedFiber sphereConstraintDeriv y)ᗮ,
        (lH y + μ.comp (sphereConstraintDeriv y)) w = 0 := by
    intro w hw
    rw [sphereSubmersedFiber_eq, Submodule.orthogonal_orthogonal] at hw
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨t, rfl⟩ := hw
    have hnorm : ‖(y : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      simp
    simp only [μ, add_apply, comp_apply, smul_apply, id_apply, smul_eq_mul,
      sphereConstraintDeriv_apply, map_smul, real_inner_self_eq_norm_sq, hnorm]
    ring
  have huniq := lagrangeMultiplier_unique sphereConstraintDeriv sphereConstraintDeriv_surjective
    lH y hμ
  rw [← huniq]
  simp only [μ, smul_apply, id_apply, smul_eq_mul]

/-- Differentiability of `sphereConstraintDeriv` as a map from the analytic 2-sphere manifold `S²`
to `StrongDual ℝ (EuclideanSpace ℝ (Fin 3))`. -/
theorem mdifferentiableAt_sphereConstraintDeriv
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) sphereConstraintDeriv y := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hcoe : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) y :=
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (m := 1) (n := 2)).mdifferentiable
      one_ne_zero y
  have hlin :
      sphereConstraintDeriv =
        ((2 : ℝ) • (innerSL ℝ (E := EuclideanSpace ℝ (Fin 3)))) ∘
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) := rfl
  rw [hlin]
  exact ((2 : ℝ) •
    (innerSL ℝ (E := EuclideanSpace ℝ (Fin 3)))).differentiable.comp_mdifferentiableAt hcoe

private lemma mvfderiv_sphereConstraintDeriv_apply
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (δy : TangentSpace (𝓡 2) y) (v : EuclideanSpace ℝ (Fin 3)) :
    mvfderiv (𝓡 2) sphereConstraintDeriv y δy v =
      2 * ⟪mvfderiv (𝓡 2)
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
        y δy, v⟫_ℝ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hcoe : MDifferentiableAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) y :=
    (contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin 3)) (m := 1) (n := 2)).mdifferentiable
      one_ne_zero y
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :=
    (2 : ℝ) • innerSL ℝ
  have hmvA_op :
      mvfderiv (𝓡 2) sphereConstraintDeriv y δy =
        L (mvfderiv (𝓡 2)
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
          y δy) :=
    L.mvfderiv_comp_apply hcoe δy
  rw [hmvA_op]
  simp only [L, smul_apply, smul_eq_mul]
  rw [innerSL_apply_apply]

/-- Concrete verification of the submersed dual connection identity on `S² ⊂ ℝ³`:
for any differentiable ambient covector field `lH : S² → (ℝ³)*`, the dual connection agrees with
both the projection-derivative formula and the explicit Lagrange-multiplier formula
`lH'(y) δy e - lH(y)(y) ⟪dι_y δy, e⟫`. -/
theorem sphere_dualConnection_eq
    (lH : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hlH : MDifferentiableAt (𝓡 2) 𝓘(ℝ, StrongDual ℝ (EuclideanSpace ℝ (Fin 3))) lH y)
    (δy : TangentSpace (𝓡 2) y)
    (e : submersedFiber sphereConstraintDeriv y) :
    mvfderiv (𝓡 2)
        (fun η ↦ embeddedCovectorBackTransport (submersedFiber sphereConstraintDeriv) y η
          (restrictCovector (submersedFiber sphereConstraintDeriv) lH η)) y δy e =
      mvfderiv (𝓡 2) lH y δy (e : EuclideanSpace ℝ (Fin 3)) -
        lH y (y : EuclideanSpace ℝ (Fin 3)) *
          ⟪mvfderiv (𝓡 2)
              ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
              y δy, (e : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
  have hA := mdifferentiableAt_sphereConstraintDeriv y
  have hmain := submersed_dualConnection_eq_lagrange sphereConstraintDeriv
    sphereConstraintDeriv_surjective lH hlH hA δy e
  rw [hmain, sphereLagrangeMultiplier_eq, mvfderiv_sphereConstraintDeriv_apply]
  ring

/-- On `S² ⊂ ℝ³`, the sphere projection derivative term `lH(y) (P'(y) δy e)` evaluates explicitly
to `-lH(y)(y) ⟪dι_y δy, e⟫`, matching `λ(y) (A'(y) δy e)`. -/
theorem sphereStarProjection_deriv_eq_lagrange
    (lH : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
      StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))
    (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (δy : TangentSpace (𝓡 2) y)
    (e : submersedFiber sphereConstraintDeriv y) :
    lH y (mvfderiv (𝓡 2)
        (fun η ↦ (submersedFiber sphereConstraintDeriv η).starProjection)
        y δy (e : EuclideanSpace ℝ (Fin 3))) =
      -lH y (y : EuclideanSpace ℝ (Fin 3)) *
        ⟪mvfderiv (𝓡 2)
          ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
          y δy, (e : EuclideanSpace ℝ (Fin 3))⟫_ℝ := by
  have hA := mdifferentiableAt_sphereConstraintDeriv y
  have hconst :
      MDifferentiableAt (𝓡 2) 𝓘(ℝ, StrongDual ℝ (EuclideanSpace ℝ (Fin 3)))
        (fun _ ↦ lH y) y :=
    mdifferentiableAt_const
  have hid := lagrangeMultiplier_deriv_eq_projection_deriv sphereConstraintDeriv
    sphereConstraintDeriv_surjective (fun _ ↦ lH y) hconst hA δy e
  rw [← hid, sphereLagrangeMultiplier_eq, mvfderiv_sphereConstraintDeriv_apply]
  ring

end SphereWitness

end Papers.arxiv_2507_13836

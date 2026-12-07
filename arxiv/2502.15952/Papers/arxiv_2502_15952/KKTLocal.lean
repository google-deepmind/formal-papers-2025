module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Towards
   Understanding Gradient Flow Dynamics of Homogeneous Neural Networks Beyond the Origin",
   arXiv:2502.15952 (v1), https://arxiv.org/abs/2502.15952. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15952.Flows

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Local KKT Cone Bounds (`approx_1`, `lips_ineq`) and Convex-Cone Hessian Estimates

Formalization of the local second-order Taylor expansions, local sphere
KKT bounds, and convex-cone Hessian quadratic bounds around a
second-order KKT point from Kumar & Haupt, `arXiv:2502.15952v3`.

## Main declarations

* `fderiv_two_quadratic_bound_of_orth`, `abs_fderiv_two_le_opNorm_mul_sq`,
  `abs_one_add_rpow_sub_one_le`, `abs_one_add_rpow_sub_linear_le`, `unit_cone_decomp`,
  `norm_sq_tangent_le_of_inner_ge`: orthogonal Hessian bounds, scalar $(1 + x)^p$ remainder
  estimates, and unit-sphere tangent decompositions.
* `ncf_second_order_taylor_uniform`, `ncf_grad_inner_kkt_taylor_uniform`,
  `ncf_approx_at_second_order_kkt`: uniform second-order Taylor expansions of $\mathcal{N}$ and
  $\langle \nabla \mathcal{N}(w_* + h), w_* \rangle$ near a second-order KKT point (`approx_1`).
* `ncf_radial_alignment_lower_bound`, `ncf_sphere_quadratic_decay`,
  `ncf_local_kkt_cone_bounds`, `ncf_hessian_cone_quad_le`: sphere alignment and quadratic NCF gap
  bounds (`lips_ineq`) plus convex-cone one-sided Hessian quadratic bounds.

## Source correspondence

* `sample.tex`:
  - Lem. `\label{approx_1}`: `ncf_approx_at_second_order_kkt`.
  - Lem. `\label{lips_ineq}`: `ncf_radial_alignment_lower_bound`, `ncf_sphere_quadratic_decay`,
    `ncf_local_kkt_cone_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

/-! ### 1. Uniform Second-Order Taylor Expansions at KKT Points (`approx_1`) -/

section UniformTaylor

variable {d k n : ℕ}

/-- Orthogonal tangential Hessian quadratic form bound at a $\Delta$-second-order KKT point. -/
theorem fderiv_two_quadratic_bound_of_orth
    {f : EuclideanSpace ℝ (Fin k) → ℝ} {L Δ : ℝ}
    (hf : IsPositivelyHomogeneous L f) {wstar : EuclideanSpace ℝ (Fin k)}
    (hkkt : IsSecondOrderKKT f Δ wstar) {h : EuclideanSpace ℝ (Fin k)}
    (horth : ⟪h, wstar⟫_ℝ = 0) :
    fderiv ℝ (fderiv ℝ f) wstar h h ≤ (L * f wstar - Δ) * ‖h‖ ^ 2 := by
  by_cases h0 : h = 0
  · simp [h0]
  · have hhn : 0 < ‖h‖ := norm_pos_iff.mpr h0
    let b : EuclideanSpace ℝ (Fin k) := ‖h‖⁻¹ • h
    have hb : ‖b‖ = 1 := by
      dsimp [b]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhn.le), inv_mul_cancel₀ hhn.ne']
    have hborth : ⟪b, wstar⟫_ℝ = 0 := by simp [b, real_inner_smul_left, horth]
    have horth_b := secondOrderKKT_hessian_orth_le hf hkkt hb hborth
    have hcd : ContDiffAt ℝ 2 f wstar := hkkt.1
    have hgrad_diff : DifferentiableAt ℝ (∇ f) wstar :=
      (hcd.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hscale : fderiv ℝ (fderiv ℝ f) wstar h h =
        ‖h‖ ^ 2 * fderiv ℝ (fderiv ℝ f) wstar b b := by
      rw [fderiv_two_eq_inner_fderiv_gradient hgrad_diff,
        fderiv_two_eq_inner_fderiv_gradient hgrad_diff]
      have hhb : h = ‖h‖ • b := by simp [b, smul_smul, mul_inv_cancel₀ hhn.ne']
      conv_lhs => rw [hhb]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]; ring
    rw [hscale]
    have hle_b : fderiv ℝ (fderiv ℝ f) wstar b b ≤ L * f wstar - Δ := by linarith
    nlinarith [sq_nonneg ‖h‖]

/-- Bilinear operator-norm bound `|D²f(w_*)(h, h)| ≤ ‖D²f(w_*)‖ * ‖h‖²`. -/
theorem abs_fderiv_two_le_opNorm_mul_sq
    {f : EuclideanSpace ℝ (Fin k) → ℝ} (wstar h : EuclideanSpace ℝ (Fin k)) :
    |fderiv ℝ (fderiv ℝ f) wstar h h| ≤ ‖fderiv ℝ (fderiv ℝ f) wstar‖ * ‖h‖ ^ 2 := by
  let D := fderiv ℝ (fderiv ℝ f) wstar
  calc |D h h| = ‖D h h‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖D h‖ * ‖h‖ := (D h).le_opNorm h
    _ ≤ (‖D‖ * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right (D.le_opNorm h) (norm_nonneg _)
    _ = ‖D‖ * ‖h‖ ^ 2 := by ring

/-- **Lemma `approx_1`, Part 1 (uniform)**: near a second-order KKT point `w_*` of
`N = neuralCorrelation H x y ℓ`, for every `ε₀ > 0` there exists `δ > 0` (independent of
direction) such that for all `h ⊥ w_*` with `‖h‖ < δ`,
`|N(w_* + h) - N(w_*) - (1/2) D²N(w_*)(h, h)| ≤ ε₀ * ‖h‖ ^ 2`. -/
theorem ncf_second_order_taylor_uniform
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} {y : Fin n → ℝ} {ℓ : ℝ → ℝ → ℝ}
    (hH : IsPositivelyHomogeneous L (neuralCorrelation H x y ℓ))
    {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ δ > (0 : ℝ), ∀ h : EuclideanSpace ℝ (Fin k),
      ⟪h, wstar⟫_ℝ = 0 → ‖h‖ < δ →
        |neuralCorrelation H x y ℓ (wstar + h) - neuralCorrelation H x y ℓ wstar -
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (neuralCorrelation H x y ℓ)) wstar h h| ≤
          ε₀ * ‖h‖ ^ 2 := by
  let N := neuralCorrelation H x y ℓ
  have hcd : ContDiffAt ℝ 2 N wstar := hkkt.1
  rcases hcd.contDiffOn' le_rfl (by simp) with ⟨U, hU_open, hw_mem, hcdU⟩
  have hcdU' : ContDiffOn ℝ 2 N U := by simpa using hcdU
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hU_open wstar hw_mem
  have hcont2 : ContinuousAt (fderiv ℝ (fderiv ℝ N)) wstar :=
    ((hcd.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  obtain ⟨δ₁, hδ₁, hδ₁_le⟩ := Metric.continuousAt_iff.mp hcont2 (2 * ε₀) (by positivity)
  refine ⟨min r₀ δ₁, lt_min hr₀ hδ₁, fun h horth hh ↦ ?_⟩
  have hr₀_h : ‖h‖ < r₀ := hh.trans_le (min_le_left _ _)
  have hδ₁_h : ‖h‖ < δ₁ := hh.trans_le (min_le_right _ _)
  have hseg : segment ℝ wstar (wstar + h) ⊆ ball wstar r₀ :=
    (convex_ball wstar r₀).segment_subset (mem_ball_self hr₀) (by simpa [mem_ball, dist_eq_norm])
  have hcdBall : ContDiffOn ℝ 2 N (ball wstar r₀) := hcdU'.mono hr₀_sub
  have hM : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ N) (wstar + t • h) - fderiv ℝ (fderiv ℝ N) wstar‖ ≤ 2 * ε₀ :=
    fun t ht ↦ by
      have hdist : dist (wstar + t • h) wstar < δ₁ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg h) ht.2).trans_lt hδ₁_h
      simpa only [dist_eq_norm] using (hδ₁_le hdist).le
  have hrem := ContDiff.norm_taylorRemainder2_le_of_contDiffOn isOpen_ball hcdBall hseg hM
  have hfirst : fderiv ℝ N wstar h = 0 := by
    have hd : DifferentiableAt ℝ N wstar := hcd.differentiableAt (by norm_num)
    rw [← toDual_gradient,
      InnerProductSpace.toDual_apply_apply,
      secondOrderKKT_gradient_eq hH hd hkkt.toFirstOrderKKT, real_inner_smul_left,
      real_inner_comm, horth, mul_zero]
  have hrem_eq : ContDiff.taylorRemainder2 N wstar h =
      N (wstar + h) - N wstar - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ N) wstar h h := by
    rw [ContDiff.taylorRemainder2_def, hfirst, smul_eq_mul]; abel
  rw [Real.norm_eq_abs, hrem_eq] at hrem
  calc |N (wstar + h) - N wstar - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ N) wstar h h|
      ≤ (1 / 2 : ℝ) * (2 * ε₀) * ‖h‖ ^ 2 := hrem
    _ = ε₀ * ‖h‖ ^ 2 := by ring

/-- **Lemma `approx_1`, Part 2 (uniform)**: near a second-order KKT point `w_*` of
`N = neuralCorrelation H x y ℓ` (with `L ≥ 2`), for every `ε₀ > 0` there exists `δ > 0` such that
for all `h ⊥ w_*` with `‖h‖ < δ`,
`|⟪∇ N (w_* + h), w_*⟫ - (L * N(w_*) + ((L - 2)/2) D²N(w_*)(h, h))| ≤ ε₀ * ‖h‖ ^ 2`. -/
theorem ncf_grad_inner_kkt_taylor_uniform
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ δ > (0 : ℝ), ∀ h : EuclideanSpace ℝ (Fin k),
      ⟪h, wstar⟫_ℝ = 0 → ‖h‖ < δ →
        |⟪∇ (neuralCorrelation H x y ℓ) (wstar + h), wstar⟫_ℝ -
          (L * neuralCorrelation H x y ℓ wstar +
            ((L - 2) / 2 : ℝ) * fderiv ℝ (fderiv ℝ (neuralCorrelation H x y ℓ)) wstar h h)| ≤
          ε₀ * ‖h‖ ^ 2 := by
  let N := neuralCorrelation H x y ℓ
  have hN_hom := neuralCorrelation_isPosHomog hH x y ℓ
  have hN_diff := neuralCorrelation_differentiable hH x y ℓ
  have hcd : ContDiffAt ℝ 2 N wstar := hkkt.1
  have hgrad_diff : DifferentiableAt ℝ (∇ N) wstar :=
    (hcd.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hL_pos : 0 < L + 1 := by linarith [hH.deg_ge_two]
  let ε₁ : ℝ := ε₀ / (L + 1)
  have hε₁ : 0 < ε₁ := div_pos hε₀ hL_pos
  obtain ⟨δ₁, hδ₁, hT₁⟩ := ncf_second_order_taylor_uniform hN_hom hkkt hε₁
  have hlo := hgrad_diff.hasFDerivAt.isLittleO
  obtain ⟨δ₂, hδ₂, hT₂⟩ := Metric.mem_nhds_iff.mp (Asymptotics.isLittleO_iff.mp hlo hε₁)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h horth hh ↦ ?_⟩
  have hδ₁_h : ‖h‖ < δ₁ := hh.trans_le (min_le_left _ _)
  have hδ₂_h : ‖h‖ < δ₂ := hh.trans_le (min_le_right _ _)
  have hmem2 : wstar + h ∈ ball wstar δ₂ := by simpa [mem_ball, dist_eq_norm] using hδ₂_h
  have hgrad_rem : ‖∇ N (wstar + h) - ∇ N wstar - fderiv ℝ (∇ N) wstar h‖ ≤ ε₁ * ‖h‖ := by
    have := hT₂ hmem2
    simpa only [Set.mem_ofPred_eq, add_sub_cancel_left] using this
  have hinner_grad : ⟪∇ N wstar, h⟫_ℝ = 0 := by
    rw [secondOrderKKT_gradient_eq hN_hom (hcd.differentiableAt (by norm_num)) hkkt.toFirstOrderKKT,
      real_inner_smul_left, real_inner_comm, horth, mul_zero]
  have hhess : ⟪fderiv ℝ (∇ N) wstar h, h⟫_ℝ = fderiv ℝ (fderiv ℝ N) wstar h h :=
    (fderiv_two_eq_inner_fderiv_gradient hgrad_diff h h).symm
  have herr_h : |⟪∇ N (wstar + h), h⟫_ℝ - fderiv ℝ (fderiv ℝ N) wstar h h| ≤ ε₁ * ‖h‖ ^ 2 := by
    have hid : ⟪∇ N (wstar + h), h⟫_ℝ - fderiv ℝ (fderiv ℝ N) wstar h h =
        ⟪∇ N (wstar + h) - ∇ N wstar - fderiv ℝ (∇ N) wstar h, h⟫_ℝ := by
      rw [inner_sub_left, inner_sub_left, hinner_grad, sub_zero, hhess]
    rw [hid]
    calc |⟪∇ N (wstar + h) - ∇ N wstar - fderiv ℝ (∇ N) wstar h, h⟫_ℝ|
        ≤ ‖∇ N (wstar + h) - ∇ N wstar - fderiv ℝ (∇ N) wstar h‖ * ‖h‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (ε₁ * ‖h‖) * ‖h‖ := mul_le_mul_of_nonneg_right hgrad_rem (norm_nonneg _)
      _ = ε₁ * ‖h‖ ^ 2 := by ring
  have heul : ⟪∇ N (wstar + h), wstar⟫_ℝ =
      L * N (wstar + h) - ⟪∇ N (wstar + h), h⟫_ℝ := by
    have he := euler_inner_gradient_self hN_hom (hN_diff (wstar + h))
    rw [real_inner_comm, inner_add_right] at he
    linarith
  have hT1_h := hT₁ h horth hδ₁_h
  have hdiff_id : ⟪∇ N (wstar + h), wstar⟫_ℝ -
      (L * N wstar + ((L - 2) / 2 : ℝ) * fderiv ℝ (fderiv ℝ N) wstar h h) =
      L * (N (wstar + h) - N wstar - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ N) wstar h h) -
        (⟪∇ N (wstar + h), h⟫_ℝ - fderiv ℝ (fderiv ℝ N) wstar h h) := by
    rw [heul]; ring
  rw [hdiff_id]
  have hL_nn : 0 ≤ L := by linarith [hH.deg_ge_two]
  calc |L * (N (wstar + h) - N wstar - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ N) wstar h h) -
          (⟪∇ N (wstar + h), h⟫_ℝ - fderiv ℝ (fderiv ℝ N) wstar h h)|
      ≤ |L * (N (wstar + h) - N wstar - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ N) wstar h h)| +
          |⟪∇ N (wstar + h), h⟫_ℝ - fderiv ℝ (fderiv ℝ N) wstar h h| := abs_sub _ _
    _ = L * |N (wstar + h) - N wstar - (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ N) wstar h h| +
          |⟪∇ N (wstar + h), h⟫_ℝ - fderiv ℝ (fderiv ℝ N) wstar h h| := by
        rw [abs_mul, abs_of_nonneg hL_nn]
    _ ≤ L * (ε₁ * ‖h‖ ^ 2) + ε₁ * ‖h‖ ^ 2 := by gcongr
    _ = (L + 1) * ε₁ * ‖h‖ ^ 2 := by ring
    _ = ε₀ * ‖h‖ ^ 2 := by dsimp [ε₁]; field_simp [hL_pos.ne']

/-- **Lemma `approx_1` (Combined statement)**: simultaneously provides the uniform second-order
Taylor remainder estimates for $\mathcal{N}(w_* + h)$ and $\langle \nabla\mathcal{N}(w_* + h),
w_* \rangle$ for all small $h \perp w_*$. -/
theorem ncf_approx_at_second_order_kkt
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ δ > (0 : ℝ), ∀ h : EuclideanSpace ℝ (Fin k),
      ⟪h, wstar⟫_ℝ = 0 → ‖h‖ < δ →
        |neuralCorrelation H x y ℓ (wstar + h) - neuralCorrelation H x y ℓ wstar -
          (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ (neuralCorrelation H x y ℓ)) wstar h h| ≤
          ε₀ * ‖h‖ ^ 2 ∧
        |⟪∇ (neuralCorrelation H x y ℓ) (wstar + h), wstar⟫_ℝ -
          (L * neuralCorrelation H x y ℓ wstar +
            ((L - 2) / 2 : ℝ) * fderiv ℝ (fderiv ℝ (neuralCorrelation H x y ℓ)) wstar h h)| ≤
          ε₀ * ‖h‖ ^ 2 := by
  obtain ⟨δ₁, hδ₁, h1⟩ :=
    ncf_second_order_taylor_uniform (neuralCorrelation_isPosHomog hH x y ℓ) hkkt hε₀
  obtain ⟨δ₂, hδ₂, h2⟩ := ncf_grad_inner_kkt_taylor_uniform hH x y ℓ hkkt hε₀
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h horth hh ↦
    ⟨h1 h horth (hh.trans_le (min_le_left _ _)), h2 h horth (hh.trans_le (min_le_right _ _))⟩⟩

end UniformTaylor

/-! ### 2. Scalar `(1 + x)^p` Estimates & Unit-Sphere Tangent Decomposition -/

section ConeHelpers

/-- First-order Lipschitz bound for `(1 + x)^p - 1` on `[0, 1/2]`. -/
theorem abs_one_add_rpow_sub_one_le (p : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) (1 / 2 : ℝ), |(1 + x) ^ p - 1| ≤ C * x := by
  let M : ℝ := |p| * max (1 : ℝ) ((3 / 2 : ℝ) ^ (p - 1))
  have hM : 0 ≤ M := by positivity
  refine ⟨M, hM, fun x hx ↦ ?_⟩
  have hmv := (convex_Icc (0 : ℝ) (1 / 2 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ (1 + t) ^ p) (f' := fun t : ℝ ↦ p * (1 + t) ^ (p - 1))
    (fun t ht ↦ by
      have ht_pos : 0 < 1 + t := by linarith [ht.1]
      have hd := (Real.hasDerivAt_rpow_const (x := 1 + t) (p := p) (Or.inl ht_pos.ne')).comp t
        ((hasDerivAt_id t).const_add (1 : ℝ))
      refine hd.hasDerivWithinAt.congr_deriv ?_
      ring)
    (fun t ht ↦ by
      have ht_ge : (1 : ℝ) ≤ 1 + t := by linarith [ht.1]
      have ht_le : 1 + t ≤ 3 / 2 := by linarith [ht.2]
      have hpow : (1 + t) ^ (p - 1) ≤ max (1 : ℝ) ((3 / 2 : ℝ) ^ (p - 1)) := by
        rcases le_or_gt 0 (p - 1) with hp | hp
        · exact (Real.rpow_le_rpow (by linarith) ht_le hp).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one ht_ge hp.le).trans (by simp)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ 1 + t) _)]
      exact mul_le_mul_of_nonneg_left hpow (abs_nonneg p))
    ⟨le_rfl, by norm_num⟩ hx
  simpa only [add_zero, Real.one_rpow, Real.norm_eq_abs, sub_zero,
    abs_of_nonneg hx.1] using hmv

/-- Second-order Taylor remainder bound for `(1 + x)^p - (1 + p * x)` on `[0, 1/2]`. -/
theorem abs_one_add_rpow_sub_linear_le (p : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) (1 / 2 : ℝ), |(1 + x) ^ p - (1 + p * x)| ≤ C * x ^ 2 := by
  obtain ⟨C₁, hC₁, hpow1⟩ := abs_one_add_rpow_sub_one_le (p - 1)
  refine ⟨|p| * C₁, by positivity, fun x hx ↦ ?_⟩
  have hmv := (convex_Icc (0 : ℝ) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun t : ℝ ↦ (1 + t) ^ p - (1 + p * t))
    (f' := fun t : ℝ ↦ p * ((1 + t) ^ (p - 1) - 1))
    (fun t ht ↦ by
      have ht_pos : 0 < 1 + t := by linarith [ht.1]
      have hd1 := (Real.hasDerivAt_rpow_const (x := 1 + t) (p := p) (Or.inl ht_pos.ne')).comp t
        ((hasDerivAt_id t).const_add (1 : ℝ))
      have hd2 := ((hasDerivAt_id t).const_mul p).const_add (1 : ℝ)
      refine (hd1.sub hd2).hasDerivWithinAt.congr_deriv ?_
      ring)
    (fun t ht ↦ by
      have ht_half : t ∈ Icc (0 : ℝ) (1 / 2 : ℝ) := ⟨ht.1, ht.2.trans hx.2⟩
      rw [Real.norm_eq_abs, abs_mul]
      calc |p| * |(1 + t) ^ (p - 1) - 1| ≤ |p| * (C₁ * t) :=
            mul_le_mul_of_nonneg_left (hpow1 t ht_half) (abs_nonneg p)
        _ ≤ |p| * (C₁ * x) := by gcongr; exact ht.2)
    ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩
  simp only [add_zero, Real.one_rpow, mul_zero, sub_self, sub_zero,
    Real.norm_eq_abs, abs_of_nonneg hx.1] at hmv
  nlinarith [sq x]

/-- Tangent-cone decomposition of a unit vector `w` with positive alignment `⟪w, w_*⟫_ℝ > 0`. -/
theorem unit_cone_decomp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {w wstar : E} (hw : ‖w‖ = 1) (hwstar : ‖wstar‖ = 1) (hc_pos : 0 < ⟪w, wstar⟫_ℝ) :
    let c := ⟪w, wstar⟫_ℝ
    let h := c⁻¹ • w - wstar
    ⟪h, wstar⟫_ℝ = 0 ∧
      w = c • (wstar + h) ∧
      c = (1 + ‖h‖ ^ 2) ^ (-(1 / 2 : ℝ)) ∧
      ‖w - wstar‖ ^ 2 = 2 - 2 * c ∧
      c ≤ 1 := by
  intro c h
  have horth : ⟪h, wstar⟫_ℝ = 0 := by
    dsimp [h, c]
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hwstar, one_pow,
      inv_mul_cancel₀ hc_pos.ne', sub_self]
  have hw_eq : w = c • (wstar + h) := by
    dsimp [h]; rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ hc_pos.ne', one_smul]
  have hnorm_sum : ‖wstar + h‖ ^ 2 = 1 + ‖h‖ ^ 2 := by
    rw [norm_add_sq_real, hwstar, one_pow, real_inner_comm, horth, mul_zero, add_zero]
  have hnorm_w : ‖w‖ ^ 2 = c ^ 2 * (1 + ‖h‖ ^ 2) := by
    conv_lhs => rw [hw_eq, norm_smul, Real.norm_of_nonneg hc_pos.le, mul_pow, hnorm_sum]
  rw [hw, one_pow] at hnorm_w
  have hc_sq : c ^ 2 = (1 + ‖h‖ ^ 2)⁻¹ :=
    eq_inv_of_mul_eq_one_left (by linarith)
  have hc_pow : c = (1 + ‖h‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
    have hrhs_pos : 0 < (1 + ‖h‖ ^ 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    have hrhs_sq : ((1 + ‖h‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 + ‖h‖ ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
      rw [Real.rpow_neg_one]
    exact (sq_eq_sq₀ hc_pos.le hrhs_pos.le).mp (hc_sq.trans hrhs_sq.symm)
  have hdist : ‖w - wstar‖ ^ 2 = 2 - 2 * c := by
    rw [norm_sub_sq_real, hw, hwstar]; dsimp [c]; ring
  have hcle : c ≤ 1 := by
    have := real_inner_le_norm w wstar
    rw [hw, hwstar, mul_one] at this
    exact this
  exact ⟨horth, hw_eq, hc_pow, hdist, hcle⟩

/-- Tangent norm bound `‖h‖² ≤ 8γ` on the spherical cap `1 - γ ≤ ⟪w, w_*⟫_ℝ` (`γ ≤ 1/2`). -/
theorem norm_sq_tangent_le_of_inner_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w wstar : E} (hw : ‖w‖ = 1) (hwstar : ‖wstar‖ = 1)
    {γ : ℝ} (hγ : γ ≤ 1 / 2) (hc : 1 - γ ≤ ⟪w, wstar⟫_ℝ) :
    let c := ⟪w, wstar⟫_ℝ
    let h := c⁻¹ • w - wstar
    0 < c ∧ ‖h‖ ^ 2 ≤ 8 * γ := by
  intro c h
  have hc_ge : (1 / 2 : ℝ) ≤ c := by dsimp [c]; linarith
  have hc_pos : 0 < c := by linarith
  obtain ⟨_, _, hc_pow, _, _⟩ := unit_cone_decomp hw hwstar hc_pos
  have hc_pow' : c = (1 + ‖h‖ ^ 2) ^ (-(1 / 2 : ℝ)) := hc_pow
  have h1c_sq : c ^ 2 * (1 + ‖h‖ ^ 2) = 1 := by
    have hpow2 : c ^ 2 = (1 + ‖h‖ ^ 2) ^ (-1 : ℝ) := by
      rw [hc_pow', ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hpow2, Real.rpow_neg_one, inv_mul_cancel₀ (by positivity)]
  have hh_sq : ‖h‖ ^ 2 ≤ 8 * γ := by
    have hsub : c ^ 2 * ‖h‖ ^ 2 = 1 - c ^ 2 := by linarith
    have hc_le : c ≤ 1 := by
      have := real_inner_le_norm w wstar
      rw [hw, hwstar, mul_one] at this
      exact this
    have h1mc2 : 1 - c ^ 2 ≤ 2 * γ := by nlinarith
    have hc2_ge : (1 / 4 : ℝ) ≤ c ^ 2 := by nlinarith
    nlinarith
  exact ⟨hc_pos, hh_sq⟩

end ConeHelpers

/-! ### 3. Local Sphere KKT Inequalities (`lips_ineq`) & Convex-Cone Hessian Bounds -/

section LocalKKTIneq

variable {d k n : ℕ}

/-- **Lemma `lips_ineq`, Part 1 (`kl_ineq`)**: near a $\Delta$-second-order KKT point `w_*`,
there exists `γ > 0` such that for all unit vectors `w` with `1 - γ ≤ ⟪w, w_*⟫_ℝ`,
`(Δ / 2) * ‖w - w_*‖ ^ 2 ≤ ⟪w_*, ∇ N w⟫_ℝ - L * N w * ⟪w_*, w⟫_ℝ`. -/
theorem ncf_radial_alignment_lower_bound
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar) :
    ∃ γ > (0 : ℝ), ∀ w : EuclideanSpace ℝ (Fin k), ‖w‖ = 1 → 1 - γ ≤ ⟪w, wstar⟫_ℝ →
      (Δ / 2) * ‖w - wstar‖ ^ 2 ≤
        ⟪wstar, ∇ (neuralCorrelation H x y ℓ) w⟫_ℝ -
          L * neuralCorrelation H x y ℓ w * ⟪wstar, w⟫_ℝ := by
  let N := neuralCorrelation H x y ℓ
  have hN_hom : IsPositivelyHomogeneous L N := neuralCorrelation_isPosHomog hH x y ℓ
  have hΔ : 0 < Δ := hkkt.2.1
  have hwstar : ‖wstar‖ = 1 := hkkt.toFirstOrderKKT.1
  have hL_nn : 0 ≤ L := by linarith [hH.deg_ge_two]
  have hL2_nn : 0 ≤ L - 2 := by linarith [hH.deg_ge_two]
  obtain ⟨C_c, hCc_nn, hCc⟩ := abs_one_add_rpow_sub_linear_le (-(1 / 2 : ℝ))
  obtain ⟨C_m, hCm_nn, hCm⟩ := abs_one_add_rpow_sub_linear_le (-((L - 1) / 2))
  obtain ⟨C_p, hCp_nn, hCp⟩ := abs_one_add_rpow_sub_linear_le (-((L + 1) / 2))
  obtain ⟨C_l1, hCl1_nn, hCl1⟩ := abs_one_add_rpow_sub_one_le (-((L - 1) / 2))
  obtain ⟨C_lp1, hClp1_nn, hClp1⟩ := abs_one_add_rpow_sub_one_le (-((L + 1) / 2))
  let ε₀ : ℝ := Δ / (8 * (L + 1))
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨δ₀, hδ₀, hall⟩ := ncf_approx_at_second_order_kkt hH x y ℓ hkkt hε₀
  let lamstar : ℝ := L * N wstar
  let Hop : ℝ := ‖fderiv ℝ (fderiv ℝ N) wstar‖
  let C_B : ℝ := ((L - 2) / 2) * C_l1 + (L / 2) * C_lp1
  let Mquad : ℝ := |lamstar| * (C_m + C_p) + C_B * Hop + Δ * C_c
  have hMquad_nn : 0 ≤ Mquad := by positivity
  let ssq_lim : ℝ := min (min (1 / 2) (δ₀ ^ 2 / 2)) (Δ / (4 * (Mquad + 1)))
  have hssq_pos : 0 < ssq_lim := by positivity
  let γ : ℝ := min (1 / 2) (ssq_lim / 8)
  have hγ_pos : 0 < γ := by positivity
  refine ⟨γ, hγ_pos, fun w hw hinner ↦ ?_⟩
  obtain ⟨hc_pos, hh_sq_le⟩ := norm_sq_tangent_le_of_inner_ge hw hwstar (min_le_left _ _) hinner
  let c : ℝ := ⟪w, wstar⟫_ℝ
  let h : EuclideanSpace ℝ (Fin k) := c⁻¹ • w - wstar
  obtain ⟨horth, hw_eq, hc_pow, hdist, hcle⟩ := unit_cone_decomp hw hwstar hc_pos
  have hw_eq' : w = c • (wstar + h) := hw_eq
  have hc_pow' : c = (1 + ‖h‖ ^ 2) ^ (-(1 / 2 : ℝ)) := hc_pow
  set xsq : ℝ := ‖h‖ ^ 2
  have hx_nn : 0 ≤ xsq := sq_nonneg ‖h‖
  have hx_le_lim : xsq ≤ ssq_lim :=
    hh_sq_le.trans (by linarith [min_le_right (1 / 2 : ℝ) (ssq_lim / 8)])
  have hx_half : xsq ∈ Icc (0 : ℝ) (1 / 2 : ℝ) :=
    ⟨hx_nn, hx_le_lim.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hh_lt_δ₀ : ‖h‖ < δ₀ := by
    have hsq : ‖h‖ ^ 2 < δ₀ ^ 2 := by
      calc ‖h‖ ^ 2 = xsq := rfl
        _ ≤ δ₀ ^ 2 / 2 := hx_le_lim.trans ((min_le_left _ _).trans (min_le_right _ _))
        _ < δ₀ ^ 2 := by linarith [sq_pos_of_pos hδ₀]
    exact lt_of_pow_lt_pow_left₀ 2 hδ₀.le hsq
  let B : ℝ := fderiv ℝ (fderiv ℝ N) wstar h h
  have hB_le : B ≤ (lamstar - Δ) * xsq := fderiv_two_quadratic_bound_of_orth hN_hom hkkt horth
  have hB_abs : |B| ≤ Hop * xsq := abs_fderiv_two_le_opNorm_mul_sq wstar h
  let r₁ : ℝ := N (wstar + h) - N wstar - (1 / 2 : ℝ) * B
  let r₂ : ℝ := ⟪∇ N (wstar + h), wstar⟫_ℝ - (lamstar + ((L - 2) / 2 : ℝ) * B)
  have hr₁ : |r₁| ≤ ε₀ * xsq := (hall h horth hh_lt_δ₀).1
  have hr₂ : |r₂| ≤ ε₀ * xsq := (hall h horth hh_lt_δ₀).2
  have hNw : N w = c ^ L * (N wstar + (1 / 2 : ℝ) * B + r₁) := by
    conv_lhs => rw [hw_eq', hN_hom hc_pos (wstar + h)]
    congr 1; dsimp [r₁]; ring
  have hGNw : ⟪wstar, ∇ N w⟫_ℝ = c ^ (L - 1) * (lamstar + ((L - 2) / 2 : ℝ) * B + r₂) := by
    rw [hw_eq', euler_gradient_smul hN_hom hc_pos (wstar + h), real_inner_smul_right]
    change c ^ (L - 1) * ⟪wstar, ∇ N (wstar + h)⟫_ℝ = _
    rw [show ⟪wstar, ∇ N (wstar + h)⟫_ℝ = ⟪∇ N (wstar + h), wstar⟫_ℝ from real_inner_comm _ _]
    dsimp [r₂]; ring
  have hcLm1_eq : c ^ (L - 1) = (1 + xsq) ^ (-((L - 1) / 2)) := by
    rw [hc_pow', ← Real.rpow_mul (by positivity)]; congr 1; ring
  have hcLp1_eq : c ^ (L + 1) = (1 + xsq) ^ (-((L + 1) / 2)) := by
    rw [hc_pow', ← Real.rpow_mul (by positivity)]; congr 1; ring
  have hc_m_bd : |c ^ (L - 1) - (1 - ((L - 1) / 2) * xsq)| ≤ C_m * xsq ^ 2 := by
    rw [hcLm1_eq]; simpa [sub_eq_add_neg, neg_mul] using hCm xsq hx_half
  have hc_p_bd : |c ^ (L + 1) - (1 - ((L + 1) / 2) * xsq)| ≤ C_p * xsq ^ 2 := by
    rw [hcLp1_eq]; simpa [sub_eq_add_neg, neg_mul] using hCp xsq hx_half
  have hc_bd : |c - (1 - (1 / 2 : ℝ) * xsq)| ≤ C_c * xsq ^ 2 := by
    rw [hc_pow']; simpa [sub_eq_add_neg, neg_mul] using hCc xsq hx_half
  have hc_l1_bd : |c ^ (L - 1) - 1| ≤ C_l1 * xsq := by
    rw [hcLm1_eq]; exact hCl1 xsq hx_half
  have hc_lp1_bd : |c ^ (L + 1) - 1| ≤ C_lp1 * xsq := by
    rw [hcLp1_eq]; exact hClp1 xsq hx_half
  have hcLm1_le1 : c ^ (L - 1) ≤ 1 := Real.rpow_le_one hc_pos.le hcle (by linarith [hH.deg_ge_two])
  have hcLp1_le1 : c ^ (L + 1) ≤ 1 := Real.rpow_le_one hc_pos.le hcle (by linarith [hH.deg_ge_two])
  have hc_split : ⟪wstar, ∇ N w⟫_ℝ - L * N w * ⟪wstar, w⟫_ℝ =
      lamstar * (c ^ (L - 1) - c ^ (L + 1)) +
        (c ^ (L - 1) * ((L - 2) / 2) - c ^ (L + 1) * (L / 2)) * B +
        (c ^ (L - 1) * r₂ - L * c ^ (L + 1) * r₁) := by
    rw [hGNw, hNw, show ⟪wstar, w⟫_ℝ = ⟪w, wstar⟫_ℝ from real_inner_comm w wstar]
    change c ^ (L - 1) * (lamstar + ((L - 2) / 2 : ℝ) * B + r₂) -
        L * (c ^ L * (N wstar + (1 / 2 : ℝ) * B + r₁)) * c = _
    have hpow_c : c ^ L * c = c ^ (L + 1) := by
      simpa only [Real.rpow_one] using (Real.rpow_add hc_pos L 1).symm
    calc c ^ (L - 1) * (lamstar + ((L - 2) / 2 : ℝ) * B + r₂) -
            L * (c ^ L * (N wstar + (1 / 2 : ℝ) * B + r₁)) * c
        = c ^ (L - 1) * (lamstar + ((L - 2) / 2 : ℝ) * B + r₂) -
            (c ^ L * c) * (lamstar + (L / 2) * B + L * r₁) := by dsimp [lamstar]; ring
      _ = lamstar * (c ^ (L - 1) - c ^ (L + 1)) +
            (c ^ (L - 1) * ((L - 2) / 2) - c ^ (L + 1) * (L / 2)) * B +
            (c ^ (L - 1) * r₂ - L * c ^ (L + 1) * r₁) := by rw [hpow_c]; ring
  have hlam_diff : |(c ^ (L - 1) - c ^ (L + 1)) - xsq| ≤ (C_m + C_p) * xsq ^ 2 := by
    have hid : (c ^ (L - 1) - c ^ (L + 1)) - xsq =
        (c ^ (L - 1) - (1 - ((L - 1) / 2) * xsq)) -
          (c ^ (L + 1) - (1 - ((L + 1) / 2) * xsq)) := by ring
    rw [hid]
    exact (abs_sub _ _).trans (by linarith [add_mul C_m C_p (xsq ^ 2)])
  let kB : ℝ := c ^ (L - 1) * ((L - 2) / 2) - c ^ (L + 1) * (L / 2)
  have hkB_err : |kB + 1| ≤ C_B * xsq := by
    have hid : kB + 1 = ((L - 2) / 2) * (c ^ (L - 1) - 1) - (L / 2) * (c ^ (L + 1) - 1) := by
      dsimp [kB]; ring
    have ha1 : |(L - 2) / 2| = (L - 2) / 2 := abs_of_nonneg (by linarith [hH.deg_ge_two])
    have ha2 : |L / 2| = L / 2 := abs_of_nonneg (by linarith [hH.deg_ge_two])
    rw [hid]
    calc |((L - 2) / 2) * (c ^ (L - 1) - 1) - (L / 2) * (c ^ (L + 1) - 1)|
        ≤ |((L - 2) / 2) * (c ^ (L - 1) - 1)| + |(L / 2) * (c ^ (L + 1) - 1)| := abs_sub _ _
      _ = ((L - 2) / 2) * |c ^ (L - 1) - 1| + (L / 2) * |c ^ (L + 1) - 1| := by
          rw [abs_mul, abs_mul, ha1, ha2]
      _ ≤ ((L - 2) / 2) * (C_l1 * xsq) + (L / 2) * (C_lp1 * xsq) := by gcongr
      _ = C_B * xsq := by dsimp [C_B]; ring
  have hkB_B_bd : -((lamstar - Δ) * xsq) - C_B * Hop * xsq ^ 2 ≤ kB * B := by
    have hid : kB * B = -B + (kB + 1) * B := by ring
    have hrem : |(kB + 1) * B| ≤ C_B * Hop * xsq ^ 2 := by
      rw [abs_mul]
      calc |kB + 1| * |B| ≤ (C_B * xsq) * (Hop * xsq) :=
            mul_le_mul hkB_err hB_abs (abs_nonneg _) (by positivity)
        _ = C_B * Hop * xsq ^ 2 := by ring
    linarith [(abs_le.mp hrem).1]
  have hlam_bd : lamstar * xsq - |lamstar| * (C_m + C_p) * xsq ^ 2 ≤
      lamstar * (c ^ (L - 1) - c ^ (L + 1)) := by
    have h1 : |lamstar * ((c ^ (L - 1) - c ^ (L + 1)) - xsq)| ≤
        |lamstar| * ((C_m + C_p) * xsq ^ 2) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hlam_diff (abs_nonneg _)
    linarith [(abs_le.mp h1).1]
  have hrem_bd : -(L + 1) * ε₀ * xsq ≤ c ^ (L - 1) * r₂ - L * c ^ (L + 1) * r₁ := by
    have hc1_nn : 0 ≤ c ^ (L - 1) := Real.rpow_nonneg hc_pos.le _
    have hc2_nn : 0 ≤ c ^ (L + 1) := Real.rpow_nonneg hc_pos.le _
    have hc1a : |c ^ (L - 1)| = c ^ (L - 1) := abs_of_nonneg hc1_nn
    have hc2a : |c ^ (L + 1)| = c ^ (L + 1) := abs_of_nonneg hc2_nn
    have hLa : |L| = L := abs_of_nonneg hL_nn
    have h1 : |c ^ (L - 1) * r₂ - L * c ^ (L + 1) * r₁| ≤ (L + 1) * ε₀ * xsq := by
      calc |c ^ (L - 1) * r₂ - L * c ^ (L + 1) * r₁|
          ≤ |c ^ (L - 1) * r₂| + |L * c ^ (L + 1) * r₁| := abs_sub _ _
        _ = c ^ (L - 1) * |r₂| + L * c ^ (L + 1) * |r₁| := by
            rw [abs_mul, abs_mul, abs_mul, hc1a, hLa, hc2a]
        _ ≤ 1 * (ε₀ * xsq) + L * 1 * (ε₀ * xsq) := by gcongr
        _ = (L + 1) * ε₀ * xsq := by ring
    linarith [(abs_le.mp h1).1]
  have hdist_bd : ‖w - wstar‖ ^ 2 ≤ xsq + 2 * C_c * xsq ^ 2 := by
    rw [hdist]
    have h1 := (abs_le.mp hc_bd).1
    dsimp [c] at h1 ⊢
    linarith
  have hLHS_ge : Δ * xsq - (|lamstar| * (C_m + C_p) + C_B * Hop) * xsq ^ 2 -
      (L + 1) * ε₀ * xsq ≤ ⟪wstar, ∇ N w⟫_ℝ - L * N w * ⟪wstar, w⟫_ℝ := by
    rw [hc_split]
    dsimp [kB] at hkB_B_bd
    linarith
  have hRHS_le : (Δ / 2) * ‖w - wstar‖ ^ 2 ≤ (Δ / 2) * xsq + Δ * C_c * xsq ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left hdist_bd (half_pos hΔ).le]
  have heps : (L + 1) * ε₀ = Δ / 8 := by dsimp [ε₀]; field_simp [(by linarith : L + 1 ≠ 0)]
  have hquad_le : Mquad * xsq ^ 2 ≤ (Δ / 4) * xsq := by
    have hx_le_q : Mquad * xsq ≤ Δ / 4 := by
      have h1 : xsq ≤ Δ / (4 * (Mquad + 1)) := hx_le_lim.trans (min_le_right _ _)
      calc Mquad * xsq ≤ (Mquad + 1) * xsq := mul_le_mul_of_nonneg_right (by linarith) hx_nn
        _ ≤ (Mquad + 1) * (Δ / (4 * (Mquad + 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = Δ / 4 := by field_simp [(by positivity : Mquad + 1 ≠ 0)]
    calc Mquad * xsq ^ 2 = (Mquad * xsq) * xsq := by ring
      _ ≤ (Δ / 4) * xsq := mul_le_mul_of_nonneg_right hx_le_q hx_nn
  change (Δ / 2) * ‖w - wstar‖ ^ 2 ≤ ⟪wstar, ∇ N w⟫_ℝ - L * N w * ⟪wstar, w⟫_ℝ
  have hdiff : (Δ / 2) * ‖w - wstar‖ ^ 2 - (⟪wstar, ∇ N w⟫_ℝ - L * N w * ⟪wstar, w⟫_ℝ) ≤
      Mquad * xsq ^ 2 + (L + 1) * ε₀ * xsq - (Δ / 2) * xsq := by
    dsimp [Mquad]; linarith
  rw [heps] at hdiff
  have h_le_zero : Mquad * xsq ^ 2 + (Δ / 8) * xsq - (Δ / 2) * xsq ≤ 0 := by
    calc Mquad * xsq ^ 2 + (Δ / 8) * xsq - (Δ / 2) * xsq
        ≤ (Δ / 4) * xsq + (Δ / 8) * xsq - (Δ / 2) * xsq := by linarith [hquad_le]
      _ = -(Δ / 8) * xsq := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hx_nn
  linarith

/-- **Lemma `lips_ineq`, Part 2 (`lips_ineq1`)**: near a positive $\Delta$-second-order KKT
point `w_*`, there exists `γ > 0` such that for all unit vectors `w` with `1 - γ ≤ ⟪w, w_*⟫_ℝ`,
`0 < N w` (whenever `0 < N w_*`) and `N w - N w_* + (Δ / 4) * ‖w - w_*‖ ^ 2 ≤ 0`. -/
theorem ncf_sphere_quadratic_decay
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar) :
    ∃ γ > (0 : ℝ), ∀ w : EuclideanSpace ℝ (Fin k), ‖w‖ = 1 → 1 - γ ≤ ⟪w, wstar⟫_ℝ →
      0 < neuralCorrelation H x y ℓ w ∧
        neuralCorrelation H x y ℓ w - neuralCorrelation H x y ℓ wstar +
          (Δ / 4) * ‖w - wstar‖ ^ 2 ≤ 0 := by
  let N := neuralCorrelation H x y ℓ
  have hN_hom : IsPositivelyHomogeneous L N := neuralCorrelation_isPosHomog hH x y ℓ
  have hΔ : 0 < Δ := hkkt.2.1
  have hwstar : ‖wstar‖ = 1 := hkkt.toFirstOrderKKT.1
  have hL_nn : 0 ≤ L := by linarith [hH.deg_ge_two]
  obtain ⟨C_c, hCc_nn, hCc⟩ := abs_one_add_rpow_sub_linear_le (-(1 / 2 : ℝ))
  obtain ⟨C_L, hCL_nn, hCL⟩ := abs_one_add_rpow_sub_linear_le (-(L / 2))
  obtain ⟨C_lL, hClL_nn, hClL⟩ := abs_one_add_rpow_sub_one_le (-(L / 2))
  let ε₀ : ℝ := Δ / 16
  have hε₀ : 0 < ε₀ := by positivity
  obtain ⟨δ₀, hδ₀, hT₁⟩ := ncf_second_order_taylor_uniform hN_hom hkkt hε₀
  let Hop : ℝ := ‖fderiv ℝ (fderiv ℝ N) wstar‖
  let Mquad : ℝ := C_L * N wstar + (1 / 2 : ℝ) * C_lL * Hop + (Δ / 2) * C_c
  let ssq_lim : ℝ := min (min (1 / 2) (δ₀ ^ 2 / 2)) (Δ / (16 * (Mquad + 1)))
  have hMquad_nn : 0 ≤ Mquad := by positivity
  have hssq_pos : 0 < ssq_lim := by positivity
  have hcontN : ContinuousAt N wstar :=
    (neuralCorrelation_differentiable hH x y ℓ wstar).continuousAt
  obtain ⟨δ_N, hδ_N, hN_cont⟩ := Metric.continuousAt_iff.mp hcontN (N wstar / 2) (half_pos hNpos)
  let γ : ℝ := min (1 / 2) (min (ssq_lim / 8) (δ_N ^ 2 / 4))
  have hγ_pos : 0 < γ := by positivity
  refine ⟨γ, hγ_pos, fun w hw hinner ↦ ?_⟩
  obtain ⟨hc_pos, hh_sq_le⟩ := norm_sq_tangent_le_of_inner_ge hw hwstar (min_le_left _ _) hinner
  let c : ℝ := ⟪w, wstar⟫_ℝ
  let h : EuclideanSpace ℝ (Fin k) := c⁻¹ • w - wstar
  obtain ⟨horth, hw_eq, hc_pow, hdist, hcle⟩ := unit_cone_decomp hw hwstar hc_pos
  have hw_eq' : w = c • (wstar + h) := hw_eq
  have hc_pow' : c = (1 + ‖h‖ ^ 2) ^ (-(1 / 2 : ℝ)) := hc_pow
  set xsq : ℝ := ‖h‖ ^ 2
  have hx_nn : 0 ≤ xsq := sq_nonneg ‖h‖
  have hx_le_lim : xsq ≤ ssq_lim := by
    have h1 : γ ≤ ssq_lim / 8 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hx_half : xsq ∈ Icc (0 : ℝ) (1 / 2 : ℝ) :=
    ⟨hx_nn, hx_le_lim.trans ((min_le_left _ _).trans (min_le_left _ _))⟩
  have hh_lt_δ₀ : ‖h‖ < δ₀ := by
    have hsq : ‖h‖ ^ 2 < δ₀ ^ 2 := by
      calc ‖h‖ ^ 2 = xsq := rfl
        _ ≤ δ₀ ^ 2 / 2 := hx_le_lim.trans ((min_le_left _ _).trans (min_le_right _ _))
        _ < δ₀ ^ 2 := by linarith [sq_pos_of_pos hδ₀]
    exact lt_of_pow_lt_pow_left₀ 2 hδ₀.le hsq
  let B : ℝ := fderiv ℝ (fderiv ℝ N) wstar h h
  have hB_le : B ≤ (L * N wstar - Δ) * xsq :=
    fderiv_two_quadratic_bound_of_orth hN_hom hkkt horth
  have hB_abs : |B| ≤ Hop * xsq := abs_fderiv_two_le_opNorm_mul_sq wstar h
  let r₁ : ℝ := N (wstar + h) - N wstar - (1 / 2 : ℝ) * B
  have hr₁ : |r₁| ≤ ε₀ * xsq := hT₁ h horth hh_lt_δ₀
  have hNw : N w = c ^ L * (N wstar + (1 / 2 : ℝ) * B + r₁) := by
    conv_lhs => rw [hw_eq', hN_hom hc_pos (wstar + h)]
    congr 1; dsimp [r₁]; ring
  have hcL_eq : c ^ L = (1 + xsq) ^ (-(L / 2)) := by
    rw [hc_pow', ← Real.rpow_mul (by positivity)]; congr 1; ring
  have hc_L_bd : |c ^ L - (1 - (L / 2) * xsq)| ≤ C_L * xsq ^ 2 := by
    rw [hcL_eq]; simpa [sub_eq_add_neg, neg_mul] using hCL xsq hx_half
  have hc_lL_bd : |c ^ L - 1| ≤ C_lL * xsq := by
    rw [hcL_eq]; exact hClL xsq hx_half
  have hc_bd : |c - (1 - (1 / 2 : ℝ) * xsq)| ≤ C_c * xsq ^ 2 := by
    rw [hc_pow']; simpa [sub_eq_add_neg, neg_mul] using hCc xsq hx_half
  have hcL_nn : 0 ≤ c ^ L := Real.rpow_nonneg hc_pos.le _
  have hcL_le1 : c ^ L ≤ 1 := Real.rpow_le_one hc_pos.le hcle (by linarith [hH.deg_ge_two])
  have hdecay : N w - N wstar + (Δ / 4) * ‖w - wstar‖ ^ 2 ≤ 0 := by
    have hsplit : N w - N wstar = (c ^ L - 1) * N wstar + (1 / 2 : ℝ) * B +
        (c ^ L - 1) * ((1 / 2 : ℝ) * B) + c ^ L * r₁ := by
      rw [hNw]; ring
    have h1 : (c ^ L - 1) * N wstar ≤ -(L / 2) * N wstar * xsq + C_L * N wstar * xsq ^ 2 := by
      have hln : c ^ L - 1 ≤ -(L / 2) * xsq + C_L * xsq ^ 2 := by linarith [(abs_le.mp hc_L_bd).2]
      calc (c ^ L - 1) * N wstar ≤ (-(L / 2) * xsq + C_L * xsq ^ 2) * N wstar :=
            mul_le_mul_of_nonneg_right hln hNpos.le
        _ = -(L / 2) * N wstar * xsq + C_L * N wstar * xsq ^ 2 := by ring
    have h2 : (1 / 2 : ℝ) * B ≤ (L / 2) * N wstar * xsq - (Δ / 2) * xsq := by linarith
    have h3 : (c ^ L - 1) * ((1 / 2 : ℝ) * B) ≤ (1 / 2 : ℝ) * C_lL * Hop * xsq ^ 2 := by
      have hhalf : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_nonneg (by norm_num)
      calc (c ^ L - 1) * ((1 / 2 : ℝ) * B) ≤ |(c ^ L - 1) * ((1 / 2 : ℝ) * B)| := le_abs_self _
        _ = |c ^ L - 1| * ((1 / 2 : ℝ) * |B|) := by rw [abs_mul, abs_mul, hhalf]
        _ ≤ (C_lL * xsq) * ((1 / 2 : ℝ) * (Hop * xsq)) := by gcongr
        _ = (1 / 2 : ℝ) * C_lL * Hop * xsq ^ 2 := by ring
    have h4 : c ^ L * r₁ ≤ ε₀ * xsq := by
      calc c ^ L * r₁ ≤ c ^ L * |r₁| := mul_le_mul_of_nonneg_left (le_abs_self _) hcL_nn
        _ ≤ 1 * (ε₀ * xsq) := mul_le_mul hcL_le1 hr₁ (abs_nonneg _) zero_le_one
        _ = ε₀ * xsq := one_mul _
    have h5 : (Δ / 4) * ‖w - wstar‖ ^ 2 ≤ (Δ / 4) * xsq + (Δ / 2) * C_c * xsq ^ 2 := by
      rw [hdist]
      have hbd1 : -(C_c * xsq ^ 2) ≤ c - (1 - (1 / 2 : ℝ) * xsq) := (abs_le.mp hc_bd).1
      have hbd2 : 2 - 2 * c ≤ xsq + 2 * C_c * xsq ^ 2 := by dsimp [c] at hbd1 ⊢; linarith
      calc (Δ / 4) * (2 - 2 * c) ≤ (Δ / 4) * (xsq + 2 * C_c * xsq ^ 2) :=
            mul_le_mul_of_nonneg_left hbd2 (by linarith)
        _ = (Δ / 4) * xsq + (Δ / 2) * C_c * xsq ^ 2 := by ring
    have hquad_le : Mquad * xsq ^ 2 ≤ (Δ / 16) * xsq := by
      have hx_q : Mquad * xsq ≤ Δ / 16 := by
        have hq := hx_le_lim.trans (min_le_right _ _)
        calc Mquad * xsq ≤ (Mquad + 1) * xsq := mul_le_mul_of_nonneg_right (by linarith) hx_nn
          _ ≤ (Mquad + 1) * (Δ / (16 * (Mquad + 1))) := mul_le_mul_of_nonneg_left hq (by positivity)
          _ = Δ / 16 := by field_simp [(by positivity : Mquad + 1 ≠ 0)]
      calc Mquad * xsq ^ 2 = (Mquad * xsq) * xsq := by ring
        _ ≤ (Δ / 16) * xsq := mul_le_mul_of_nonneg_right hx_q hx_nn
    have hsum : N w - N wstar + (Δ / 4) * ‖w - wstar‖ ^ 2 ≤
        (-(Δ / 4) + ε₀) * xsq + Mquad * xsq ^ 2 := by
      have hM : Mquad * xsq ^ 2 = C_L * N wstar * xsq ^ 2 +
          (1 / 2 : ℝ) * C_lL * Hop * xsq ^ 2 + (Δ / 2) * C_c * xsq ^ 2 := by
        dsimp [Mquad]; ring
      linarith
    have hfin : (-(Δ / 4) + ε₀) * xsq + Mquad * xsq ^ 2 ≤ 0 := by
      have he : ε₀ = Δ / 16 := rfl
      rw [he]
      calc (-(Δ / 4) + Δ / 16) * xsq + Mquad * xsq ^ 2
          ≤ (-(Δ / 4) + Δ / 16) * xsq + (Δ / 16) * xsq := by linarith [hquad_le]
        _ = -(Δ / 8) * xsq := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hx_nn
    linarith
  have hpos : 0 < N w := by
    have hdist_lt : dist w wstar < δ_N := by
      rw [dist_eq_norm]
      have hsq : ‖w - wstar‖ ^ 2 < δ_N ^ 2 := by
        have h2 : γ ≤ δ_N ^ 2 / 4 := (min_le_right _ _).trans (min_le_right _ _)
        rw [hdist]
        have hcc : 2 - 2 * c ≤ 2 * γ := by dsimp [c]; linarith
        linarith [sq_pos_of_pos hδ_N]
      exact lt_of_pow_lt_pow_left₀ 2 hδ_N.le hsq
    have hdiffN := hN_cont hdist_lt
    rw [Real.dist_eq, abs_lt] at hdiffN
    linarith
  exact ⟨hpos, hdecay⟩

/-- **Lemma `lips_ineq` (combined)**: on a small spherical cap `1 - γ ≤ ⟪w, w_*⟫`, we have
`0 < N w ≤ N w_* - (Δ/4)‖w - w_*‖^2` and `(Δ/2)‖w - w_*‖^2 ≤ ⟪w_*, ∇ N w⟫ - L N w ⟪w_*, w⟫`. -/
theorem ncf_local_kkt_cone_bounds
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 < neuralCorrelation H x y ℓ wstar) :
    ∃ γ > (0 : ℝ), ∀ w : EuclideanSpace ℝ (Fin k), ‖w‖ = 1 → 1 - γ ≤ ⟪w, wstar⟫_ℝ →
      0 < neuralCorrelation H x y ℓ w ∧
        (Δ / 2) * ‖w - wstar‖ ^ 2 ≤
          ⟪wstar, ∇ (neuralCorrelation H x y ℓ) w⟫_ℝ -
            L * neuralCorrelation H x y ℓ w * ⟪wstar, w⟫_ℝ ∧
        neuralCorrelation H x y ℓ w - neuralCorrelation H x y ℓ wstar +
          (Δ / 4) * ‖w - wstar‖ ^ 2 ≤ 0 := by
  obtain ⟨γ₁, hγ₁, h1⟩ := ncf_radial_alignment_lower_bound hH x y ℓ hkkt
  obtain ⟨γ₂, hγ₂, h2⟩ := ncf_sphere_quadratic_decay hH x y ℓ hkkt hNpos
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun w hw hinner ↦ ?_⟩
  have hle1 : 1 - γ₁ ≤ ⟪w, wstar⟫_ℝ := (sub_le_sub_left (min_le_left _ _) 1).trans hinner
  have hle2 : 1 - γ₂ ≤ ⟪w, wstar⟫_ℝ := (sub_le_sub_left (min_le_right _ _) 1).trans hinner
  exact ⟨(h2 w hw hle2).1, h1 w hw hle1, (h2 w hw hle2).2⟩

/-- **Convex-cone one-sided Hessian bound**: replacing `kkt_op_norm` inside the cone
`{w ≠ 0 | (1 - γ) ‖w‖ ≤ ⟪w, w_*⟫}`, for every `α > 0` there exists `γ > 0` such that
`⟪∇ N u - ∇ N v, u - v⟫ ≤ (L(L-1) N(w_*) + α) * (max ‖u‖ ‖v‖) ^ (L - 2) * ‖u - v‖ ^ 2`. -/
theorem ncf_hessian_cone_quad_le
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) {wstar : EuclideanSpace ℝ (Fin k)} {Δ : ℝ}
    (hkkt : IsSecondOrderKKT (neuralCorrelation H x y ℓ) Δ wstar)
    (hNpos : 0 ≤ neuralCorrelation H x y ℓ wstar) {α : ℝ} (hα : 0 < α) :
    ∃ γ > (0 : ℝ), ∀ u v : EuclideanSpace ℝ (Fin k),
      u ≠ 0 → v ≠ 0 → (1 - γ) * ‖u‖ ≤ ⟪u, wstar⟫_ℝ → (1 - γ) * ‖v‖ ≤ ⟪v, wstar⟫_ℝ →
        ⟪∇ (neuralCorrelation H x y ℓ) u - ∇ (neuralCorrelation H x y ℓ) v, u - v⟫_ℝ ≤
          (L * (L - 1) * neuralCorrelation H x y ℓ wstar + α) *
            (max ‖u‖ ‖v‖) ^ (L - 2) * ‖u - v‖ ^ 2 := by
  let N := neuralCorrelation H x y ℓ
  have hN_hom := neuralCorrelation_isPosHomog hH x y ℓ
  have hcd : ContDiffAt ℝ 2 N wstar := hkkt.1
  rcases hcd.contDiffOn' le_rfl (by simp) with ⟨U, hU_open, hw_mem, hcdU⟩
  have hcdU' : ContDiffOn ℝ 2 N U := by simpa using hcdU
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp hU_open wstar hw_mem
  have hcont2 : ContinuousAt (fderiv ℝ (fderiv ℝ N)) wstar :=
    ((hcd.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  obtain ⟨δ₁, hδ₁, hδ₁_le⟩ := Metric.continuousAt_iff.mp hcont2 α hα
  let r₁ : ℝ := min r₀ δ₁
  have hr₁ : 0 < r₁ := lt_min hr₀ hδ₁
  let γ : ℝ := min (1 / 2) (r₁ ^ 2 / 4)
  have hγ : 0 < γ := by positivity
  have hL_nn : 0 ≤ L := by linarith [hH.deg_ge_two]
  have hL1_nn : 0 ≤ L - 1 := by linarith [hH.deg_ge_two]
  have hL2_nn : 0 ≤ L - 2 := by linarith [hH.deg_ge_two]
  let Mpos : ℝ := L * (L - 1) * N wstar + α
  have hMpos : 0 ≤ Mpos := by positivity
  refine ⟨γ, hγ, fun u v hu_ne hv_ne hu_cone hv_cone ↦ ?_⟩
  let R : ℝ := max ‖u‖ ‖v‖
  have hR_pos : 0 < R := lt_of_lt_of_le (norm_pos_iff.mpr hu_ne) (le_max_left _ _)
  have hcone_pt : ∀ s ∈ Icc (0 : ℝ) 1,
      let w := u + s • (v - u)
      w ≠ 0 ∧ (1 - γ) * ‖w‖ ≤ ⟪w, wstar⟫_ℝ ∧ ‖w‖ ≤ R := fun s hs ↦ by
    have h1ms : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
    have hw_comb : u + s • (v - u) = (1 - s) • u + s • v := by
      rw [smul_sub, sub_smul, one_smul]; abel
    have hnorm_w : ‖u + s • (v - u)‖ ≤ R := by
      rw [hw_comb]
      calc ‖(1 - s) • u + s • v‖ ≤ ‖(1 - s) • u‖ + ‖s • v‖ := norm_add_le _ _
        _ = (1 - s) * ‖u‖ + s * ‖v‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1ms, Real.norm_of_nonneg hs.1]
        _ ≤ (1 - s) * R + s * R := add_le_add
            (mul_le_mul_of_nonneg_left (le_max_left _ _) h1ms)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) hs.1)
        _ = R := by ring
    have hcone_w : (1 - γ) * ‖u + s • (v - u)‖ ≤ ⟪u + s • (v - u), wstar⟫_ℝ := by
      have h1mγ : 0 ≤ 1 - γ := by linarith [min_le_left (1 / 2 : ℝ) (r₁ ^ 2 / 4)]
      rw [hw_comb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      calc (1 - γ) * ‖(1 - s) • u + s • v‖
          ≤ (1 - γ) * ((1 - s) * ‖u‖ + s * ‖v‖) := by
            refine mul_le_mul_of_nonneg_left ?_ h1mγ
            calc ‖(1 - s) • u + s • v‖ ≤ ‖(1 - s) • u‖ + ‖s • v‖ := norm_add_le _ _
              _ = (1 - s) * ‖u‖ + s * ‖v‖ := by
                  rw [norm_smul, norm_smul, Real.norm_of_nonneg h1ms, Real.norm_of_nonneg hs.1]
        _ = (1 - s) * ((1 - γ) * ‖u‖) + s * ((1 - γ) * ‖v‖) := by ring
        _ ≤ (1 - s) * ⟪u, wstar⟫_ℝ + s * ⟪v, wstar⟫_ℝ :=
            add_le_add (mul_le_mul_of_nonneg_left hu_cone h1ms)
              (mul_le_mul_of_nonneg_left hv_cone hs.1)
    have hu_in_pos : 0 < ⟪u, wstar⟫_ℝ := by
      have hhalf : (1 / 2 : ℝ) * ‖u‖ ≤ (1 - γ) * ‖u‖ := by
        nlinarith [min_le_left (1 / 2 : ℝ) (r₁ ^ 2 / 4), norm_nonneg u]
      have hupos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
      linarith
    have hv_in_pos : 0 < ⟪v, wstar⟫_ℝ := by
      have hhalf : (1 / 2 : ℝ) * ‖v‖ ≤ (1 - γ) * ‖v‖ := by
        nlinarith [min_le_left (1 / 2 : ℝ) (r₁ ^ 2 / 4), norm_nonneg v]
      have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      linarith
    have hw_in_pos : 0 < ⟪u + s • (v - u), wstar⟫_ℝ := by
      rw [hw_comb, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · linarith
      · have h2 : 0 ≤ (1 - s) * ⟪u, wstar⟫_ℝ := mul_nonneg h1ms hu_in_pos.le
        have h3 : 0 < s * ⟪v, wstar⟫_ℝ := mul_pos hs_pos hv_in_pos
        linarith
    have hw_ne : u + s • (v - u) ≠ 0 := by
      intro h0
      rw [h0, inner_zero_left] at hw_in_pos
      exact lt_irrefl _ hw_in_pos
    exact ⟨hw_ne, hcone_w, hnorm_w⟩
  have hhess_w : ∀ w : EuclideanSpace ℝ (Fin k),
      w ≠ 0 → (1 - γ) * ‖w‖ ≤ ⟪w, wstar⟫_ℝ → ‖w‖ ≤ R →
        DifferentiableAt ℝ (∇ N) w ∧
          ⟪fderiv ℝ (∇ N) w (v - u), v - u⟫_ℝ ≤ Mpos * R ^ (L - 2) * ‖v - u‖ ^ 2 := by
    intro w hw_ne hw_cone hw_leR
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    let t : ℝ := ‖w‖
    let what : EuclideanSpace ℝ (Fin k) := t⁻¹ • w
    have hwhat_norm : ‖what‖ = 1 := by
      dsimp [what, t]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hwn.le), inv_mul_cancel₀ hwn.ne']
    have hwhat_inner : 1 - γ ≤ ⟪what, wstar⟫_ℝ := by
      dsimp [what, t]
      rw [real_inner_smul_left]
      have hid : 1 - γ = ‖w‖⁻¹ * ((1 - γ) * ‖w‖) := by field_simp [hwn.ne']
      rw [hid]
      exact mul_le_mul_of_nonneg_left hw_cone (inv_nonneg.mpr hwn.le)
    have hwstar_norm : ‖wstar‖ = 1 := hkkt.toFirstOrderKKT.1
    have hwhat_dist_sq : ‖what - wstar‖ ^ 2 ≤ 2 * γ := by
      have h1 := one_sub_inner_unit_eq hwhat_norm hwstar_norm
      linarith
    have hwhat_dist_lt : dist what wstar < r₁ := by
      rw [dist_eq_norm]
      have hsq : ‖what - wstar‖ ^ 2 < r₁ ^ 2 := by
        have h2 : γ ≤ r₁ ^ 2 / 4 := (min_le_right _ _).trans le_rfl
        nlinarith [sq_pos_of_pos hr₁]
      exact lt_of_pow_lt_pow_left₀ 2 hr₁.le hsq
    have hwhat_ball : what ∈ ball wstar r₀ := hwhat_dist_lt.trans_le (min_le_left _ _)
    have hwhat_cd : ContDiffAt ℝ 2 N what :=
      (hcdU'.mono hr₀_sub).contDiffAt (isOpen_ball.mem_nhds hwhat_ball)
    have hwhat_grad_diff : DifferentiableAt ℝ (∇ N) what :=
      (hwhat_cd.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hw_cd : ContDiffAt ℝ 2 N w := by
      have hlin : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin k) ↦ t⁻¹ • z) w :=
        ContDiffAt.smul (contDiffAt_const (c := t⁻¹)) contDiffAt_id
      have hwhat_cd' : ContDiffAt ℝ 2 N (t⁻¹ • w) := hwhat_cd
      have hcomp : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin k) ↦
          t ^ L * (N ∘ fun z ↦ t⁻¹ • z) z) w :=
        contDiffAt_const.mul (hwhat_cd'.comp w hlin)
      have heq : (fun z : EuclideanSpace ℝ (Fin k) ↦
          t ^ L * (N ∘ fun z ↦ t⁻¹ • z) z) = N := by
        funext z
        simp only [Function.comp_def]
        have hz : N (t⁻¹ • z) = t⁻¹ ^ L * N z := hN_hom (inv_pos.mpr hwn) z
        calc t ^ L * N (t⁻¹ • z) = t ^ L * ((t⁻¹) ^ L * N z) := by rw [hz]
          _ = (t * t⁻¹) ^ L * N z := by
              rw [← mul_assoc, ← Real.mul_rpow hwn.le (inv_nonneg.mpr hwn.le)]
          _ = N z := by rw [mul_inv_cancel₀ hwn.ne', Real.one_rpow, one_mul]
      rw [← heq]
      exact hcomp
    have hw_grad_diff : DifferentiableAt ℝ (∇ N) w :=
      (hw_cd.gradient_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hw_eq : w = t • what := by simp [what, t, smul_smul, mul_inv_cancel₀ hwn.ne']
    have hhess_scale : fderiv ℝ (∇ N) w = t ^ (L - 2) • fderiv ℝ (∇ N) what := by
      conv_lhs => rw [hw_eq]
      exact euler_fderiv_gradient_smul hN_hom hwhat_grad_diff hwn
    have hwhat_hess_diff : ‖fderiv ℝ (fderiv ℝ N) what - fderiv ℝ (fderiv ℝ N) wstar‖ < α := by
      have := hδ₁_le (hwhat_dist_lt.trans_le (min_le_right _ _))
      simpa only [dist_eq_norm] using this
    let dvec : EuclideanSpace ℝ (Fin k) := v - u
    have hquad_what : ⟪fderiv ℝ (∇ N) what dvec, dvec⟫_ℝ ≤ Mpos * ‖dvec‖ ^ 2 := by
      rw [← fderiv_two_eq_inner_fderiv_gradient hwhat_grad_diff]
      have hdiff_eval :
          |fderiv ℝ (fderiv ℝ N) what dvec dvec - fderiv ℝ (fderiv ℝ N) wstar dvec dvec| ≤
            α * ‖dvec‖ ^ 2 := by
        let D := fderiv ℝ (fderiv ℝ N) what - fderiv ℝ (fderiv ℝ N) wstar
        have hid : fderiv ℝ (fderiv ℝ N) what dvec dvec - fderiv ℝ (fderiv ℝ N) wstar dvec dvec =
            D dvec dvec := by simp [D]
        rw [hid]
        calc |D dvec dvec| = ‖D dvec dvec‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖D dvec‖ * ‖dvec‖ := (D dvec).le_opNorm dvec
          _ ≤ (‖D‖ * ‖dvec‖) * ‖dvec‖ :=
              mul_le_mul_of_nonneg_right (D.le_opNorm dvec) (norm_nonneg _)
          _ = ‖D‖ * ‖dvec‖ ^ 2 := by ring
          _ ≤ α * ‖dvec‖ ^ 2 := by gcongr
      have hkk_quad : fderiv ℝ (fderiv ℝ N) wstar dvec dvec ≤ L * (L - 1) * N wstar * ‖dvec‖ ^ 2 :=
        secondOrderKKT_hessian_quad_le hH.deg_ge_two hN_hom hkkt hNpos dvec
      have h1 := (abs_le.mp hdiff_eval).2
      dsimp [Mpos]
      linarith
    have hpow_le : t ^ (L - 2) ≤ R ^ (L - 2) :=
      Real.rpow_le_rpow hwn.le hw_leR hL2_nn
    refine ⟨hw_grad_diff, ?_⟩
    rw [hhess_scale, smul_apply, real_inner_smul_left]
    calc t ^ (L - 2) * ⟪fderiv ℝ (∇ N) what dvec, dvec⟫_ℝ
        ≤ t ^ (L - 2) * (Mpos * ‖dvec‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hquad_what (Real.rpow_nonneg hwn.le _)
      _ ≤ R ^ (L - 2) * (Mpos * ‖dvec‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hpow_le (mul_nonneg hMpos (sq_nonneg _))
      _ = Mpos * R ^ (L - 2) * ‖v - u‖ ^ 2 := by dsimp [dvec]; ring
  let C : ℝ := Mpos * R ^ (L - 2) * ‖v - u‖ ^ 2
  let φ : ℝ → ℝ := fun s ↦ ⟪∇ N (u + s • (v - u)) - ∇ N u, v - u⟫_ℝ
  have hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1) := by
    have hpath : Continuous (fun s : ℝ ↦ u + s • (v - u)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hgrad_cont : Continuous (fun w : EuclideanSpace ℝ (Fin k) ↦ ∇ N w) :=
      (neuralCorrelation_locallyLipschitz_grad hH x y ℓ).continuous
    exact ((hgrad_cont.comp hpath).sub continuous_const).inner continuous_const |>.continuousOn
  have hφ_deriv : ∀ s ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt φ (⟪fderiv ℝ (∇ N) (u + s • (v - u)) (v - u), v - u⟫_ℝ) (Ici s) s :=
    fun s hs ↦ by
      have hs_icc := Ico_subset_Icc_self hs
      obtain ⟨hw_ne, hw_cone, hw_leR⟩ := hcone_pt s hs_icc
      have hw_diff := (hhess_w (u + s • (v - u)) hw_ne hw_cone hw_leR).1
      have hline : HasDerivAt (fun t : ℝ ↦ u + t • (v - u)) (v - u) s := by
        simpa using ((hasDerivAt_id' s).smul_const (v - u)).const_add u
      have hcomp := (hw_diff.hasFDerivAt.comp_hasDerivAt s hline).sub_const (∇ N u)
      have hid : (⇑(innerSL ℝ (v - u)) ∘
          fun t ↦ (∇ N ∘ fun r ↦ u + r • (v - u)) t - ∇ N u) = φ := by
        funext t
        change ⟪v - u, ∇ N (u + t • (v - u)) - ∇ N u⟫_ℝ = ⟪∇ N (u + t • (v - u)) - ∇ N u, v - u⟫_ℝ
        exact real_inner_comm _ _
      have hinner := ((innerSL ℝ (v - u)).hasFDerivAt.comp_hasDerivAt s hcomp).congr_deriv
        (by change ⟪v - u, _⟫_ℝ = _; exact real_inner_comm _ _)
      rw [hid] at hinner
      exact hinner.hasDerivWithinAt
  have hψ_cont : ContinuousOn (fun s : ℝ ↦ C * s) (Icc 0 1) :=
    (continuous_const.mul continuous_id).continuousOn
  have hψ_deriv : ∀ s ∈ Ico (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ ↦ C * t) C (Ici s) s :=
    fun s _ ↦ by simpa only [mul_one] using ((hasDerivAt_id' s).const_mul C).hasDerivWithinAt
  have hcomp_le := image_le_of_deriv_right_le_deriv_boundary hφ_cont hφ_deriv
    (by simp [φ]) hψ_cont hψ_deriv fun s hs ↦ by
      obtain ⟨hw_ne, hw_cone, hw_leR⟩ := hcone_pt s (Ico_subset_Icc_self hs)
      exact (hhess_w (u + s • (v - u)) hw_ne hw_cone hw_leR).2
  have h1 := hcomp_le ⟨zero_le_one, le_rfl⟩
  dsimp only [φ] at h1
  rw [one_smul, add_sub_cancel, mul_one] at h1
  have hflip : ⟪∇ N u - ∇ N v, u - v⟫_ℝ = ⟪∇ N v - ∇ N u, v - u⟫_ℝ := by
    rw [show ∇ N u - ∇ N v = -(∇ N v - ∇ N u) by abel,
      show u - v = -(v - u) by abel, inner_neg_neg]
  have hnorm_flip : ‖u - v‖ = ‖v - u‖ := norm_sub_rev u v
  rw [hflip, hnorm_flip]
  exact h1

end LocalKKTIneq

end Papers.arxiv_2502_15952

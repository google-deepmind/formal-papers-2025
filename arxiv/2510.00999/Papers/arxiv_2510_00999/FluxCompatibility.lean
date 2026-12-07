module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel Fadel, Henrique N. Sá Earp, Tomás S. R. Silva, "The exterior derivative and the mean value
equality in \mathbb{R}^n", arXiv:2510.00999v3 (dated 2026-03-24), https://arxiv.org/abs/2510.00999.
Original paper copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.BoxIntegral.Hierarchy
public import Papers.arxiv_2510_00999.FluxDerivative

import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import Papers.arxiv_2510_00999.OneDim

/-!
# Compatibility of Flux and Classical Exterior Derivatives

This module establishes compatibility $\mathrm{D}\omega_{x_0} = \mathrm{d}\omega_{x_0}$ at points
of Fréchet differentiability under the flux-integrability precondition (unconditionally for
$0$-forms and continuous forms), proves the equivalence between derivability and differentiability
for $0$-forms in dimension $1$, proves the pullback-differentiability bridge needed for Stokes'
theorem without $C^1$, and formalizes an explicit counterexample showing that differentiability at
a single point does not imply flux-integrability in degrees $\ge 1$.

## Main declarations

- `hasFluxExtDerivAt_of_differentiableAt`: compatibility $\mathrm{D}\omega = \mathrm{d}\omega$ at
  a point of Fréchet differentiability for flux-integrable forms.
- `hasFluxExtDerivAt_zeroForm_of_differentiableAt`: unconditional compatibility for $0$-forms.
- `isDerivableAt_zeroForm_dimOne_iff_differentiableAt`: equivalence of derivability and Fréchet
  differentiability for $0$-forms on open subsets of $\mathbb{R}^1$.
- `hasFluxExtDerivAt_of_continuousOn_of_differentiableAt`: compatibility for continuous forms.
- `hasFluxExtDerivAt_pullback_of_continuousOn_of_differentiableAt`: flux exterior derivative of a
  $C^1$ pullback when $\omega$ is continuous on the image and differentiable at the point.
- `not_isFluxIntegrableAt_of_differentiableAt_counterexample`: explicit counterexample showing that
  $\omega(p) = p_0^2 \mathbf{1}_{\mathbb{Q}}(p_1)\,dp_1$ is differentiable at $0$ with
  $\mathrm{d}\omega_0 = 0$ yet fails boundary-integrability on $[0, r]^2$ for every $r > 0$.

## Source correspondence

- `sections/exterior-derivative.tex` (Theorem 8, lines 376–379).
- `sections/repercussions-of-trisection-lemma.tex` (Remark 1,
  lines 28–30): `isDerivableAt_zeroForm_dimOne_iff_differentiableAt`.

## Formalization Notes

In `sections/exterior-derivative.tex`, Theorem 8 (lines 376–379) asserts that if $\omega$ is a
$(k-1)$-form on an open set $U \subset \mathbb{R}^n$ differentiable at $x_0 \in U$, then $\omega$
is derivable at $x_0$ in the sense of Definition 11 (lines 166–181) with
$\mathrm{D}\omega_{x_0} = \mathrm{d}\omega_{x_0}$. While this holds unconditionally for $0$-forms
(`hasFluxExtDerivAt_zeroForm_of_differentiableAt`), for $k \ge 2$ (forms of degree $\ge 1$)
differentiability at a single point $x_0$ does not imply flux-integrability around $x_0$
(`IsFluxIntegrableAt`), even on arbitrarily small boxes containing $x_0$:
`not_isFluxIntegrableAt_of_differentiableAt_counterexample` constructs
$\omega(p) = p_0^2 \mathbf{1}_{\mathbb{Q}}(p_1)\,dp_1$ on $\mathbb{R}^2$, which is Fréchet
differentiable at $0$ with $\mathrm{d}\omega_0 = 0$ yet fails boundary-integrability on $[0, r]^2$
for every $r > 0$. Requiring the standing precondition `IsFluxIntegrableAt U ω x₀` from
Definition 11 (or continuity on $U$) restores the theorem
(`hasFluxExtDerivAt_of_differentiableAt`, `hasFluxExtDerivAt_of_continuousOn_of_differentiableAt`).
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Finset
open scoped NNReal ENNReal Topology BoxIntegral

namespace Papers.arxiv_2510_00999

/-! ### Compatibility `Dω = dω` in the Differentiable Case -/

section Compatibility

private lemma extDeriv_linearize_eq {n k : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ)
    (hω : DifferentiableAt ℝ ω x₀) :
    let ω₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ :=
      fun x ↦ ω x₀ + fderiv ℝ ω x₀ (x - x₀)
    extDeriv ω₀ x₀ = extDeriv ω x₀ := by
  intro ω₀
  have hω₀_fderiv (x : EuclideanSpace ℝ (Fin n)) :
      HasFDerivAt ω₀ (fderiv ℝ ω x₀) x := by
    have hsub : HasFDerivAt (fun x ↦ x - x₀) (ContinuousLinearMap.id ℝ _) x :=
      (hasFDerivAt_id x).sub_const x₀
    have hcomp := (fderiv ℝ ω x₀).hasFDerivAt.comp x hsub
    rw [ContinuousLinearMap.comp_id] at hcomp
    exact hcomp.const_add (ω x₀)
  ext v
  rw [extDeriv_apply (hω₀_fderiv x₀).differentiableAt v, extDeriv_apply hω v]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heval_ω : fderiv ℝ (fun y ↦ ω y (i.removeNth v)) x₀ =
      (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
        (i.removeNth v)).comp (fderiv ℝ ω x₀) :=
    ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
      (i.removeNth v)).hasFDerivAt.comp x₀ hω.hasFDerivAt).fderiv
  have heval_ω₀ : fderiv ℝ (fun y ↦ ω₀ y (i.removeNth v)) x₀ =
      (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
        (i.removeNth v)).comp (fderiv ℝ ω x₀) :=
    ((ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin n)) ℝ
      (i.removeNth v)).hasFDerivAt.comp x₀ (hω₀_fderiv x₀)).fderiv
  rw [heval_ω, heval_ω₀]

private lemma norm_sub_integral_le_of_continuousAt_box {m : ℕ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) [⋀^Fin m]→L[ℝ] ℝ}
    {p : EuclideanSpace ℝ (Fin m)} (hg_cont : ContinuousAt g p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ B : BoxIntegral.Box (Fin m),
      p ∈ boxIccEuc B → ContinuousOn g (boxIccEuc B) →
      (∀ i : Fin m, B.upper i - B.lower i < δ) →
      |(boxVolume B)⁻¹ * blockFormIntegral B g -
        g p (EuclideanSpace.basisFun (Fin m) ℝ)| < ε := by
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hg_cont (ε / 2) (half_pos hε)
  refine ⟨r / (Real.sqrt m + 1), by positivity, fun B hpB hB_cont hmax ↦ ?_⟩
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  have hint_g : BlockFormIntegrable B g := blockFormIntegrable_of_continuousOn hB_cont
  have hint_c : BlockFormIntegrable B (fun _ ↦ g p) :=
    blockFormIntegrable_of_continuousOn continuousOn_const
  have hconst_val : blockFormIntegral B (fun _ ↦ g p) = boxVolume B * g p e := by
    rw [blockFormIntegral_def,
      show eucTopFormCoeff (fun _ ↦ g p) = fun _ ↦ g p e from
        funext fun x ↦ eucTopFormCoeff_apply (fun _ ↦ g p) x,
      BoxIntegral.integral_const, BoxIntegral.BoxAdditiveMap.volume_apply,
      smul_eq_mul, ← boxVolume_def]
  have hvol_pos : 0 < boxVolume B := boxVolume_pos B
  have hdiff_eq : (boxVolume B)⁻¹ * blockFormIntegral B g - g p e =
      (boxVolume B)⁻¹ * blockFormIntegral B (fun t ↦ g t - g p) := by
    have heq : (fun t ↦ g t - g p) = g - fun _ ↦ g p := rfl
    rw [heq, blockFormIntegral_sub hint_g hint_c, hconst_val]
    field_simp
  have hle : ∀ x ∈ BoxIntegral.Box.Icc B,
      ‖eucTopFormCoeff (fun t ↦ g t - g p) x‖ ≤ ε / 2 := fun x hx ↦ by
    rw [Real.norm_eq_abs, eucTopFormCoeff_apply]
    have hxB : WithLp.toLp 2 x ∈ boxIccEuc B := toLp_mem_boxIccEuc_iff.mpr hx
    have hdist : dist (WithLp.toLp 2 x) p < r := by
      rw [dist_eq_norm]
      have hsq : ‖WithLp.toLp 2 x - p‖ ^ 2 ≤ m * (r / (Real.sqrt m + 1)) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin m, ‖(WithLp.toLp 2 x - p) i‖ ^ 2
            ≤ ∑ _i : Fin m, (r / (Real.sqrt m + 1)) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              have h1 := (mem_boxIccEuc.mp hxB) i
              have h2 := (mem_boxIccEuc.mp hpB) i
              have hi := hmax i
              rw [PiLp.sub_apply, Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _)
                (abs_le.mpr ⟨by linarith [h1.1, h1.2, h2.1, h2.2],
                  by linarith [h1.1, h1.2, h2.1, h2.2]⟩) 2
          _ = m * (r / (Real.sqrt m + 1)) ^ 2 := by simp
      refine (pow_lt_pow_iff_left₀ (norm_nonneg _) hr_pos.le two_ne_zero).mp ?_
      calc ‖WithLp.toLp 2 x - p‖ ^ 2 ≤ m * (r / (Real.sqrt m + 1)) ^ 2 := hsq
        _ = (Real.sqrt m * (r / (Real.sqrt m + 1))) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
        _ < r ^ 2 := by
            have hlt : Real.sqrt m * (r / (Real.sqrt m + 1)) < r := by
              have h1 : Real.sqrt m < Real.sqrt m + 1 := lt_add_one _
              calc Real.sqrt m * (r / (Real.sqrt m + 1))
                  < (Real.sqrt m + 1) * (r / (Real.sqrt m + 1)) := by gcongr
                _ = r := mul_div_cancel₀ r (by positivity)
            exact pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
    have hnorm_g : ‖g (WithLp.toLp 2 x) - g p‖ < ε / 2 := by
      simpa only [dist_eq_norm] using hr hdist
    calc |(g (WithLp.toLp 2 x) - g p) e|
        ≤ ‖g (WithLp.toLp 2 x) - g p‖ * ∏ i : Fin m, ‖e i‖ :=
          (g (WithLp.toLp 2 x) - g p).le_opNorm e
      _ = ‖g (WithLp.toLp 2 x) - g p‖ := by
          rw [Finset.prod_eq_one fun i _ ↦ e.orthonormal.1 i, mul_one]
      _ ≤ ε / 2 := hnorm_g.le
  rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hvol_pos), blockFormIntegral_def]
  have hnorm := BoxIntegral.norm_integral_le_of_le_const
    (l := BoxIntegral.IntegrationParams.Riemann) hle volume
  rw [measureReal_def, B.volume_apply', ← boxVolume_def, Real.norm_eq_abs] at hnorm
  calc (boxVolume B)⁻¹ * |BoxIntegral.integral B BoxIntegral.IntegrationParams.Riemann
        (eucTopFormCoeff fun t ↦ g t - g p) BoxIntegral.BoxAdditiveMap.volume|
      ≤ (boxVolume B)⁻¹ * (boxVolume B * (ε / 2)) :=
        mul_le_mul_of_nonneg_left hnorm (inv_pos.mpr hvol_pos).le
    _ = ε / 2 := by field_simp
    _ < ε := half_lt_self hε

private lemma norm_sub_integral_le_of_continuousAt {m : ℕ}
    {g : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) [⋀^Fin (m + 1)]→L[ℝ] ℝ}
    {p : EuclideanSpace ℝ (Fin (m + 1))} (hg_cont : ContinuousAt g p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ B : BoxIntegral.Box (Fin (m + 1)),
      p ∈ boxIccEuc B → ContinuousOn g (boxIccEuc B) → boxMaxSide B < δ →
      |(boxVolume B)⁻¹ * blockFormIntegral B g -
        g p (EuclideanSpace.basisFun (Fin (m + 1)) ℝ)| < ε := by
  obtain ⟨δ, hδ_pos, hB⟩ := norm_sub_integral_le_of_continuousAt_box hg_cont hε
  exact ⟨δ, hδ_pos, fun B hpB hB_cont hmax ↦
    hB B hpB hB_cont fun i ↦ (sub_le_boxMaxSide B i).trans_lt hmax⟩

/-- Core infinitesimal-flux approximation lemma: if `ψ : A → U` is `C^1` on an open set `A`,
`ω` is differentiable at `ψ p₀` (`p₀ ∈ A`), and the pullback `ψ^* ω` is boundary-integrable on
every box `B ⊆ A` containing `p₀`, then the normalized boundary flux of `ψ^* ω` around `p₀`
converges to `ψ^*(dω)(p₀)`. -/
private lemma pullback_flux_tendsto_of_differentiableAt {n k : ℕ}
    {A : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hA : IsOpen A)
    {ψ : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin n)} (hψ : ContDiffOn ℝ 1 ψ A)
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {p₀ : EuclideanSpace ℝ (Fin (k + 1))} (hp₀ : p₀ ∈ A)
    (hω_diff : DifferentiableAt ℝ ω (ψ p₀))
    (hint : ∀ B : BoxIntegral.Box (Fin (k + 1)),
      boxIccEuc B ⊆ A → p₀ ∈ boxIccEuc B →
      boundaryBlockIntegrable B (formPullbackWithin A ψ ω))
    (ε : ℝ) (hε : 0 < ε) (K : ℝ) (hK : 1 < K) :
    ∃ δ > 0, ∀ B : BoxIntegral.Box (Fin (k + 1)),
      boxIccEuc B ⊆ A → p₀ ∈ boxIccEuc B → boxMaxSide B < δ →
      boxMaxSide B / boxMinSide B < K →
      |(boxVolume B)⁻¹ * boundaryBlockIntegral B (formPullbackWithin A ψ ω) -
        (extDeriv ω (ψ p₀)).compContinuousLinearMap (fderiv ℝ ψ p₀)
          (EuclideanSpace.basisFun (Fin (k + 1)) ℝ)| < ε := by
  let x₀ : EuclideanSpace ℝ (Fin n) := ψ p₀
  let ω₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ :=
    fun x ↦ ω x₀ + fderiv ℝ ω x₀ (x - x₀)
  let ω₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ :=
    fun x ↦ ω x - ω₀ x
  have hω₀_cd : ContDiff ℝ 1 ω₀ :=
    contDiff_const.add ((fderiv ℝ ω x₀).contDiff.comp (contDiff_id.sub contDiff_const))
  have hω_eq : ω = ω₀ + ω₁ := funext fun x ↦ by simp [ω₁]
  have hdω₀_eq : extDeriv ω₀ x₀ = extDeriv ω x₀ := extDeriv_linearize_eq ω hω_diff
  let dω₀_pb := formPullbackWithin A ψ (extDeriv ω₀)
  have hdω₀_pb_cont : ContinuousOn dω₀_pb A := by
    refine continuousOn_formPullbackWithin ?_ (mapsTo_univ ψ A) hψ.continuousOn
      ((IsClassCOn.of_contDiffOn hψ hA Subset.rfl).continuousOn_fderivWithin hA.uniqueDiffOn)
    have hω₀_cd2 : ContDiff ℝ 2 ω₀ :=
      contDiff_const.add ((fderiv ℝ ω x₀).contDiff.comp (contDiff_id.sub contDiff_const))
    exact fun y _ ↦ ((TauCeti.contDiffAt_extDeriv (hω₀_cd2.contDiffAt) (r := 0)
      (by simp)).continuousAt).continuousWithinAt
  have hdω₀_pb_contAt : ContinuousAt dω₀_pb p₀ := hdω₀_pb_cont.continuousAt (hA.mem_nhds hp₀)
  obtain ⟨δ₀, hδ₀_pos, hB₀⟩ := norm_sub_integral_le_of_continuousAt hdω₀_pb_contAt (half_pos hε)
  let M : ℝ := ‖fderiv ℝ ψ p₀‖ + 1
  have hM_pos : 0 < M := by positivity
  have hψ_cont_fd : ContinuousOn (fderiv ℝ ψ) A := by
    have heq : EqOn (fderiv ℝ ψ) (fderivWithin ℝ ψ A) A :=
      fun t ht ↦ (fderivWithin_of_isOpen hA ht).symm
    exact ((IsClassCOn.of_contDiffOn hψ hA Subset.rfl).continuousOn_fderivWithin
      hA.uniqueDiffOn).congr heq
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp
    (hψ_cont_fd.continuousAt (hA.mem_nhds hp₀)) 1 one_pos
  obtain ⟨rA, hrA_pos, hrA⟩ := Metric.isOpen_iff.mp hA p₀ hp₀
  let r_ball := min r₁ rA
  have hr_ball_pos : 0 < r_ball := lt_min hr₁_pos hrA_pos
  have hψ_fd_bound : ∀ t ∈ ball p₀ r_ball, ‖fderiv ℝ ψ t‖ ≤ M := fun t ht ↦ by
    have hlt : dist (fderiv ℝ ψ t) (fderiv ℝ ψ p₀) < 1 := hr₁ (ht.trans_le (min_le_left _ _))
    rw [dist_eq_norm] at hlt
    calc ‖fderiv ℝ ψ t‖ = ‖fderiv ℝ ψ p₀ + (fderiv ℝ ψ t - fderiv ℝ ψ p₀)‖ := by abel_nf
      _ ≤ ‖fderiv ℝ ψ p₀‖ + ‖fderiv ℝ ψ t - fderiv ℝ ψ p₀‖ := norm_add_le _ _
      _ ≤ ‖fderiv ℝ ψ p₀‖ + 1 := by linarith
      _ = M := rfl
  let c_dim : ℝ := 2 * ((k : ℝ) + 1) * K ^ (k + 1) * M ^ (k + 1) * (Real.sqrt (k + 1) + 1)
  have hc_dim_pos : 0 < c_dim := by
    have hK0 : 0 < K := zero_lt_one.trans hK
    positivity
  let η : ℝ := ε / (4 * c_dim)
  have hη_pos : 0 < η := div_pos hε (by positivity)
  have hω₁_fderiv : HasFDerivAt ω₁
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ) x₀ := by
    have hsub : HasFDerivAt (fun x ↦ x - x₀) (ContinuousLinearMap.id ℝ _) x₀ :=
      (hasFDerivAt_id x₀).sub_const x₀
    have hcomp := (fderiv ℝ ω x₀).hasFDerivAt.comp x₀ hsub
    rw [ContinuousLinearMap.comp_id] at hcomp
    have hω₀_fd : HasFDerivAt ω₀ (fderiv ℝ ω x₀) x₀ := hcomp.const_add (ω x₀)
    have hdiff_sub := hω_diff.hasFDerivAt.fun_sub hω₀_fd
    simpa only [x₀, sub_self] using hdiff_sub
  have hω₁_o := hω₁_fderiv.isLittleO
  obtain ⟨rV, hrV_pos, hrV⟩ := Metric.eventually_nhds_iff.mp
    ((Asymptotics.isLittleO_iff.mp hω₁_o) hη_pos)
  have hω₁_x₀ : ω₁ x₀ = 0 := by simp [ω₁, ω₀]
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.continuousAt_iff.mp
    (hψ.continuousOn.continuousAt (hA.mem_nhds hp₀)) rV hrV_pos
  let δ := min δ₀ (min r_ball r₂ / (Real.sqrt (k + 1) + 1))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (by positivity)
  refine ⟨δ, hδ_pos, fun B hBA hp₀B hmax hratio ↦ ?_⟩
  have hB_max_r : boxMaxSide B < min r_ball r₂ / (Real.sqrt (k + 1) + 1) :=
    hmax.trans_le (min_le_right _ _)
  have hB_ball : ∀ t ∈ boxIccEuc B, t ∈ ball p₀ (min r_ball r₂) := fun t ht ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖t - p₀‖ ≤ Real.sqrt (k + 1) * boxMaxSide B :=
          norm_sub_le_sqrt_mul_boxMaxSide B ht hp₀B
      _ < Real.sqrt (k + 1) * (min r_ball r₂ / (Real.sqrt (k + 1) + 1)) :=
          mul_lt_mul_of_pos_left hB_max_r (Real.sqrt_pos.mpr (by positivity))
      _ ≤ (Real.sqrt (k + 1) + 1) * (min r_ball r₂ / (Real.sqrt (k + 1) + 1)) := by
          gcongr; linarith
      _ = min r_ball r₂ := mul_div_cancel₀ _ (by positivity)
  have hst₀ := stokes_c1_open_pullback_riemann isOpen_univ hA hBA hψ (mapsTo_univ ψ A)
    (hω₀_cd.contDiffOn (s := Set.univ))
  have hdω₀_cont_B : ContinuousOn dω₀_pb (boxIccEuc B) := hdω₀_pb_cont.mono hBA
  have hst₀_part := hB₀ B hp₀B hdω₀_cont_B (hmax.trans_le (min_le_left _ _))
  have hval_dω₀ : dω₀_pb p₀ =
      (extDeriv ω (ψ p₀)).compContinuousLinearMap (fderiv ℝ ψ p₀) := by
    simp only [dω₀_pb, formPullbackWithin_def, hdω₀_eq, x₀,
      fderivWithin_of_isOpen hA hp₀]
  rw [← hval_dω₀]
  have hint_ω := hint B hBA hp₀B
  have hint_ω₀ := hst₀.2.1
  have hpb_split : formPullbackWithin A ψ ω =
      formPullbackWithin A ψ ω₀ + formPullbackWithin A ψ ω₁ := by
    funext y; rw [hω_eq]; exact formPullbackWithin_add A ψ ω₀ ω₁ y
  have hint_ω₁ : boundaryBlockIntegrable B (formPullbackWithin A ψ ω₁) := by
    have hsub_eq : formPullbackWithin A ψ ω₁ =
        formPullbackWithin A ψ ω - formPullbackWithin A ψ ω₀ := by
      funext y; exact formPullbackWithin_sub A ψ ω ω₀ y
    rw [hsub_eq]; exact boundaryBlockIntegrable_sub hint_ω hint_ω₀
  have hsplit_int : boundaryBlockIntegral B (formPullbackWithin A ψ ω) =
      boundaryBlockIntegral B (formPullbackWithin A ψ ω₀) +
        boundaryBlockIntegral B (formPullbackWithin A ψ ω₁) := by
    rw [hpb_split]; exact boundaryBlockIntegral_add hint_ω₀ hint_ω₁
  have hface_bound (i : Fin (k + 1)) (j : Fin 2) :
      |blockFormIntegral (B.face i)
        (formPullback (faceInsertionMap B i j) (formPullbackWithin A ψ ω₁))| ≤
        η * M ^ (k + 1) * (Real.sqrt (k + 1) + 1) * boxMaxSide B ^ (k + 1) := by
    rw [blockFormIntegral_def]
    have hc : ∀ s ∈ BoxIntegral.Box.Icc (B.face i),
        ‖eucTopFormCoeff (formPullback (faceInsertionMap B i j)
          (formPullbackWithin A ψ ω₁)) s‖ ≤
          η * M ^ (k + 1) * (Real.sqrt (k + 1) + 1) * boxMaxSide B := fun s hs ↦ by
      let y : EuclideanSpace ℝ (Fin (k + 1)) :=
        faceInsertionMap B i j (WithLp.toLp 2 s)
      have hyB : y ∈ boxIccEuc B :=
        mapsTo_faceInsertionMap B i j (toLp_mem_boxIccEuc_iff.mpr hs)
      have hy_ball := hB_ball y hyB
      have hy_ball₁ : y ∈ ball p₀ r_ball := mem_ball_iff_norm.mpr
        ((mem_ball_iff_norm.mp hy_ball).trans_le (min_le_left _ _))
      have hp₀_ball₁ : p₀ ∈ ball p₀ r_ball := mem_ball_self hr_ball_pos
      have hdiff_ψ : ∀ z ∈ ball p₀ r_ball, DifferentiableAt ℝ ψ z := fun z hz ↦
        have hzA : z ∈ A := hrA (mem_ball_iff_norm.mpr
          ((mem_ball_iff_norm.mp hz).trans_le (min_le_right _ _)))
        (hψ.differentiableOn one_ne_zero z hzA).differentiableAt (hA.mem_nhds hzA)
      have hψ_mvt : ‖ψ y - ψ p₀‖ ≤ M * ‖y - p₀‖ :=
        (convex_ball p₀ r_ball).norm_image_sub_le_of_norm_fderiv_le hdiff_ψ
          hψ_fd_bound hp₀_ball₁ hy_ball₁
      have hy_norm : ‖y - p₀‖ ≤ (Real.sqrt (k + 1) + 1) * boxMaxSide B := by
        have h1 := norm_sub_le_sqrt_mul_boxMaxSide B hyB hp₀B
        linarith [boxMaxSide_pos B]
      have hψ_dist : dist (ψ y) x₀ < rV :=
        hr₂ (mem_ball_iff_norm.mpr ((mem_ball_iff_norm.mp hy_ball).trans_le (min_le_right _ _)))
      have hω₁_le : ‖ω₁ (ψ y)‖ ≤ η * ‖ψ y - x₀‖ := by
        have hmem := hrV hψ_dist
        simpa only [hω₁_x₀, zero_apply, sub_zero] using hmem
      have hω₁_bound : ‖ω₁ (ψ y)‖ ≤ η * M * (Real.sqrt (k + 1) + 1) * boxMaxSide B := by
        calc ‖ω₁ (ψ y)‖ ≤ η * ‖ψ y - x₀‖ := hω₁_le
          _ ≤ η * (M * ‖y - p₀‖) := mul_le_mul_of_nonneg_left hψ_mvt hη_pos.le
          _ ≤ η * (M * ((Real.sqrt (k + 1) + 1) * boxMaxSide B)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_norm hM_pos.le) hη_pos.le
          _ = η * M * (Real.sqrt (k + 1) + 1) * boxMaxSide B := by ring
      have hyA : y ∈ A := hBA hyB
      have hfd_y : ‖fderivWithin ℝ ψ A y‖ ≤ M := by
        rw [fderivWithin_of_isOpen hA hyA]
        exact hψ_fd_bound y hy_ball₁
      rw [Real.norm_eq_abs, eucTopFormCoeff_formPullback_face, formPullbackWithin_apply]
      let w : Fin k → EuclideanSpace ℝ (Fin n) := fun r ↦
        fderivWithin ℝ ψ A y (EuclideanSpace.basisFun (Fin (k + 1)) ℝ (i.succAbove r))
      have hw_le (r : Fin k) : ‖w r‖ ≤ M := by
        calc ‖w r‖ ≤ ‖fderivWithin ℝ ψ A y‖ *
              ‖EuclideanSpace.basisFun (Fin (k + 1)) ℝ (i.succAbove r)‖ :=
            (fderivWithin ℝ ψ A y).le_opNorm _
          _ = ‖fderivWithin ℝ ψ A y‖ := by
              rw [(EuclideanSpace.basisFun (Fin (k + 1)) ℝ).orthonormal.1 _, mul_one]
          _ ≤ M := hfd_y
      calc |ω₁ (ψ y) w| ≤ ‖ω₁ (ψ y)‖ * ∏ r : Fin k, ‖w r‖ := (ω₁ (ψ y)).le_opNorm w
        _ ≤ (η * M * (Real.sqrt (k + 1) + 1) * boxMaxSide B) * M ^ k := by
            have hmax_pos := boxMaxSide_pos B
            refine mul_le_mul hω₁_bound ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
              (by positivity)
            calc ∏ r : Fin k, ‖w r‖ ≤ ∏ _r : Fin k, M := by
                  gcongr with r; exact hw_le r
              _ = M ^ k := by simp
        _ = η * M ^ (k + 1) * (Real.sqrt (k + 1) + 1) * boxMaxSide B := by
            rw [pow_succ]; ring
    have hnorm := BoxIntegral.norm_integral_le_of_le_const
      (l := BoxIntegral.IntegrationParams.Riemann) hc volume
    rw [measureReal_def, (B.face i).volume_apply', ← boxVolume_def, Real.norm_eq_abs] at hnorm
    have hface_vol : boxVolume (B.face i) ≤ boxMaxSide B ^ k := by
      rw [boxVolume_def]
      calc ∏ r : Fin k, ((B.face i).upper r - (B.face i).lower r)
          = ∏ r : Fin k, (B.upper (i.succAbove r) - B.lower (i.succAbove r)) :=
            Finset.prod_congr rfl fun r _ ↦ by simp [BoxIntegral.Box.face]
        _ ≤ ∏ _r : Fin k, boxMaxSide B := by
            gcongr with r
            · exact fun r _ ↦ (sub_pos.mpr (B.lower_lt_upper (i.succAbove r))).le
            · exact sub_le_boxMaxSide B (i.succAbove r)
        _ = boxMaxSide B ^ k := by simp
    have hmax_pos := boxMaxSide_pos B
    calc |BoxIntegral.integral (B.face i) BoxIntegral.IntegrationParams.Riemann _ _|
        ≤ boxVolume (B.face i) * (η * M ^ (k + 1) * (Real.sqrt (k + 1) + 1) * boxMaxSide B) :=
          hnorm
      _ ≤ boxMaxSide B ^ k * (η * M ^ (k + 1) * (Real.sqrt (k + 1) + 1) * boxMaxSide B) :=
          mul_le_mul_of_nonneg_right hface_vol (by positivity)
      _ = η * M ^ (k + 1) * (Real.sqrt (k + 1) + 1) * boxMaxSide B ^ (k + 1) := by
          rw [pow_succ']; ring
  have hω₁_bound_total :
      |(boxVolume B)⁻¹ * boundaryBlockIntegral B (formPullbackWithin A ψ ω₁)| < ε / 2 := by
    have hvol_inv : (boxVolume B)⁻¹ ≤ K ^ (k + 1) / boxMaxSide B ^ (k + 1) := by
      have hmin_pos : 0 < boxMinSide B := boxMinSide_pos B
      have hmax_pos : 0 < boxMaxSide B := boxMaxSide_pos B
      have hmax_lt : boxMaxSide B < K * boxMinSide B := (div_lt_iff₀ hmin_pos).mp hratio
      have hpow_lt : boxMaxSide B ^ (k + 1) < (K * boxMinSide B) ^ (k + 1) :=
        pow_lt_pow_left₀ hmax_lt hmax_pos.le (Nat.succ_ne_zero k)
      have hvol_le : boxMinSide B ^ (k + 1) ≤ boxVolume B := boxMinSide_pow_le_boxVolume B
      rw [mul_pow] at hpow_lt
      calc (boxVolume B)⁻¹ ≤ (boxMinSide B ^ (k + 1))⁻¹ :=
            inv_anti₀ (pow_pos hmin_pos _) hvol_le
        _ ≤ K ^ (k + 1) / boxMaxSide B ^ (k + 1) := by
            rw [le_div_iff₀ (pow_pos hmax_pos _)]
            have h1 : (boxMinSide B ^ (k + 1))⁻¹ * boxMaxSide B ^ (k + 1) ≤
                (boxMinSide B ^ (k + 1))⁻¹ * (K ^ (k + 1) * boxMinSide B ^ (k + 1)) :=
              mul_le_mul_of_nonneg_left hpow_lt.le (inv_pos.mpr (pow_pos hmin_pos _)).le
            have h2 : (boxMinSide B ^ (k + 1))⁻¹ * (K ^ (k + 1) * boxMinSide B ^ (k + 1)) =
                K ^ (k + 1) := by
              have hne : boxMinSide B ^ (k + 1) ≠ 0 := (pow_pos hmin_pos _).ne'
              field_simp
            exact h1.trans_eq h2
    have hsum_le : |boundaryBlockIntegral B (formPullbackWithin A ψ ω₁)| ≤
        2 * ((k : ℝ) + 1) * (η * M ^ (k + 1) * (Real.sqrt (k + 1) + 1) *
          boxMaxSide B ^ (k + 1)) := by
      rw [boundaryBlockIntegral_def]
      calc |∑ i : Fin (k + 1), ∑ j : Fin 2, ((-1 : ℝ) ^ (i.val + 1 + j.val)) *
            blockFormIntegral (B.face i)
              (formPullback (faceInsertionMap B i j) (formPullbackWithin A ψ ω₁))|
          ≤ ∑ i : Fin (k + 1), ∑ j : Fin 2, |((-1 : ℝ) ^ (i.val + 1 + j.val)) *
            blockFormIntegral (B.face i)
              (formPullback (faceInsertionMap B i j) (formPullbackWithin A ψ ω₁))| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
              Finset.abs_sum_le_sum_abs _ _)
        _ = ∑ i : Fin (k + 1), ∑ j : Fin 2, |blockFormIntegral (B.face i)
            (formPullback (faceInsertionMap B i j) (formPullbackWithin A ψ ω₁))| := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        _ ≤ ∑ _i : Fin (k + 1), ∑ _j : Fin 2,
            (η * M ^ (k + 1) * (Real.sqrt (k + 1) + 1) * boxMaxSide B ^ (k + 1)) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hface_bound i j
        _ = 2 * ((k : ℝ) + 1) * (η * M ^ (k + 1) * (Real.sqrt (k + 1) + 1) *
            boxMaxSide B ^ (k + 1)) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    have hvol_pos := boxVolume_pos B
    have hmax_pos := boxMaxSide_pos B
    rw [abs_mul, abs_of_pos (inv_pos.mpr hvol_pos)]
    calc (boxVolume B)⁻¹ * |boundaryBlockIntegral B (formPullbackWithin A ψ ω₁)|
        ≤ (K ^ (k + 1) / boxMaxSide B ^ (k + 1)) *
            (2 * ((k : ℝ) + 1) * (η * M ^ (k + 1) * (Real.sqrt (k + 1) + 1) *
              boxMaxSide B ^ (k + 1))) :=
          mul_le_mul hvol_inv hsum_le (abs_nonneg _) (by positivity)
      _ = ε / 4 := by
          have hne : boxMaxSide B ^ (k + 1) ≠ 0 := (pow_pos hmax_pos _).ne'
          dsimp only [η, c_dim]; field_simp
      _ < ε / 2 := by linarith
  rw [hsplit_int, mul_add, hst₀.2.2]
  calc |(boxVolume B)⁻¹ * blockFormIntegral B dω₀_pb +
          (boxVolume B)⁻¹ * boundaryBlockIntegral B (formPullbackWithin A ψ ω₁) -
          dω₀_pb p₀ (EuclideanSpace.basisFun (Fin (k + 1)) ℝ)|
      = |((boxVolume B)⁻¹ * blockFormIntegral B dω₀_pb -
            dω₀_pb p₀ (EuclideanSpace.basisFun (Fin (k + 1)) ℝ)) +
          (boxVolume B)⁻¹ * boundaryBlockIntegral B (formPullbackWithin A ψ ω₁)| := by
          ring_nf
    _ ≤ |(boxVolume B)⁻¹ * blockFormIntegral B dω₀_pb -
            dω₀_pb p₀ (EuclideanSpace.basisFun (Fin (k + 1)) ℝ)| +
          |(boxVolume B)⁻¹ * boundaryBlockIntegral B (formPullbackWithin A ψ ω₁)| :=
        abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hst₀_part hω₁_bound_total
    _ = ε := add_halves ε

/-- **Compatibility (`D = d` in the differentiable case, repaired with flux-integrability)**:
if a `k`-form `ω` on an open set `U ⊆ EuclideanSpace ℝ (Fin n)` is flux-integrable around
`x₀ ∈ U` and Fréchet differentiable at `x₀`, then `ω` is derivable at `x₀` in the sense of
`HasFluxExtDerivAt` with `fluxExtDeriv U ω x₀ = extDeriv ω x₀`. -/
theorem hasFluxExtDerivAt_of_differentiableAt {n k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hfi : IsFluxIntegrableAt U ω x₀)
    (hω : DifferentiableAt ℝ ω x₀) :
    HasFluxExtDerivAt U ω (extDeriv ω x₀) x₀ := by
  rw [hasFluxExtDerivAt_iff]
  refine ⟨hfi, fun v A hA φ hφ hφU p hp hpx hder ε hε K hK ↦ ?_⟩
  obtain ⟨δ, hδ, hB⟩ := pullback_flux_tendsto_of_differentiableAt hA hφ hp
    (by rw [hpx]; exact hω)
    (fun B hBA hpB ↦ (isFluxIntegrableAt_iff _ _ _).mp hfi A hA φ hφ hφU p hp hpx B hBA hpB)
    ε hε K hK
  refine ⟨δ, hδ, fun B hBA hpB hmax hratio ↦ ?_⟩
  have hL : (extDeriv ω (φ p)).compContinuousLinearMap (fderiv ℝ φ p)
      (EuclideanSpace.basisFun (Fin (k + 1)) ℝ) = extDeriv ω x₀ v := by
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, hpx]
    congr 1; funext i; exact hder i
  simpa only [hL] using hB B hBA hpB hmax hratio

/-- **Compatibility for `0`-forms (unconditional)**: every `0`-form on open `U` differentiable at
`x₀ ∈ U` is unconditionally derivable at `x₀` with `Dω_{x₀} = dω_{x₀}`. -/
theorem hasFluxExtDerivAt_zeroForm_of_differentiableAt {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin 0]→L[ℝ] ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hω : DifferentiableAt ℝ ω x₀) :
    HasFluxExtDerivAt U ω (extDeriv ω x₀) x₀ :=
  hasFluxExtDerivAt_of_differentiableAt (isFluxIntegrableAt_zeroForm U ω x₀) hω

/-- For `0`-forms in dimension `1` on an open set `U ⊆ EuclideanSpace ℝ (Fin 1)`, derivability at
`x₀ ∈ U` in the infinitesimal flux sense is equivalent to classical Fréchet differentiability at
`x₀`. -/
theorem isDerivableAt_zeroForm_dimOne_iff_differentiableAt
    {U : Set (EuclideanSpace ℝ (Fin 1))} (hU : IsOpen U)
    {ω : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) [⋀^Fin 0]→L[ℝ] ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 1)} (hx₀ : x₀ ∈ U) :
    IsDerivableAt U ω x₀ ↔ DifferentiableAt ℝ ω x₀ := by
  rw [isDerivableAt_iff]
  refine ⟨?_, fun hω ↦ ⟨extDeriv ω x₀, hasFluxExtDerivAt_zeroForm_of_differentiableAt hω⟩⟩
  rintro ⟨L, hL⟩
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.basisFun (Fin 1) ℝ 0
  let ι : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := (ContinuousLinearMap.id ℝ ℝ).smulRight e₀
  have hι_apply (t : ℝ) (i : Fin 1) : ι t i = t := by
    rw [Fin.eq_zero i]; simp [ι, e₀, EuclideanSpace.basisFun_apply]
  have hι_proj (y : EuclideanSpace ℝ (Fin 1)) : ι (y 0) = y := by
    ext i; exact (hι_apply (y 0) i).trans (congrArg y (Fin.eq_zero i).symm)
  let f : ℝ → ℝ := fun t ↦ ω (ι t) 0
  have hU₁ : IsOpen (ι ⁻¹' U) := hU.preimage ι.continuous
  have hx₀₁ : x₀ 0 ∈ ι ⁻¹' U := by change ι (x₀ 0) ∈ U; rwa [hι_proj]
  have hf_deriv : HasDerivAt f (L (fun _ ↦ e₀)) (x₀ 0) := by
    rw [hasDerivAt_iff_flux_limit_oneDim hU₁ hx₀₁]
    intro ε hε
    obtain ⟨δ, hδ_pos, hB⟩ := ((hasFluxExtDerivAt_iff _ _ _ _).mp hL).2
      (fun _ ↦ e₀) U hU id contDiffOn_id (mapsTo_id U) x₀ hx₀ rfl
      (fun i ↦ by rw [Fin.eq_zero i, fderiv_id, ContinuousLinearMap.id_apply])
      ε hε 2 (by norm_num)
    refine ⟨δ, hδ_pos, fun a b hab hxab habU hba ↦ ?_⟩
    let B : BoxIntegral.Box (Fin 1) := ⟨fun _ ↦ a, fun _ ↦ b, fun _ ↦ hab⟩
    have hBU : boxIccEuc B ⊆ U := fun y hy ↦ by
      simpa only [Set.mem_preimage, hι_proj y] using habU ((mem_boxIccEuc.mp hy) 0)
    have hx₀B : x₀ ∈ boxIccEuc B := mem_boxIccEuc.mpr fun i ↦ Fin.eq_zero i ▸ hxab
    have hB_max : boxMaxSide B = b - a := by
      rw [boxMaxSide_def]
      exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
        (Finset.le_sup' (fun i : Fin 1 ↦ B.upper i - B.lower i) (Finset.mem_univ 0))
    have hB_min : boxMinSide B = b - a := by
      rw [boxMinSide_def]
      exact le_antisymm
        (Finset.inf'_le (fun i : Fin 1 ↦ B.upper i - B.lower i) (Finset.mem_univ 0))
        (Finset.le_inf' _ _ fun _ _ ↦ le_rfl)
    have hratio : boxMaxSide B / boxMinSide B < 2 := by
      rw [hB_max, hB_min, div_self (sub_pos.mpr hab).ne']; norm_num
    have hvol : boxVolume B = b - a := by rw [boxVolume_def, Fin.prod_univ_one]
    have hpb_eq : EqOn (formPullbackWithin U id ω) ω (boxIccEuc B) := fun y _ ↦ by
      ext v; rw [formPullbackWithin_apply, id_eq]; exact congrArg (ω y) (Subsingleton.elim _ v)
    have hface_val (j : Fin 2) :
        blockFormIntegral (B.face 0) (formPullback (faceInsertionMap B 0 j) ω) =
          ω (faceInsertionMap B 0 j 0) 0 := by
      rw [blockFormIntegral_def]
      have hconst : eucTopFormCoeff (formPullback (faceInsertionMap B 0 j) ω) =
          fun _ ↦ ω (faceInsertionMap B 0 j 0) 0 := by
        funext t; rw [eucTopFormCoeff_apply, formPullback_apply]
        rw [show WithLp.toLp 2 t = 0 from Subsingleton.elim _ _]
        exact congrArg (ω (faceInsertionMap B 0 j 0)) (Subsingleton.elim _ 0)
      rw [hconst, BoxIntegral.integral_const, BoxIntegral.BoxAdditiveMap.volume_apply,
        smul_eq_mul, ← boxVolume_def, boxVolume_def, Fin.prod_univ_zero, one_mul]
    have hf0 : faceInsertionMap B 0 0 0 = ι a := by
      ext i; rw [Fin.eq_zero i, hι_apply]; simp [faceInsertionMap_def, B]
    have hf1 : faceInsertionMap B 0 1 0 = ι b := by
      ext i; rw [Fin.eq_zero i, hι_apply]; simp [faceInsertionMap_def, B]
    have hbnd : boundaryBlockIntegral B (formPullbackWithin U id ω) = f b - f a := by
      rw [(boundaryBlockIntegral_congr hpb_eq).2, boundaryBlockIntegral_def,
        Fin.sum_univ_one, Fin.sum_univ_two, hface_val 0, hface_val 1, hf0, hf1]
      simp only [Fin.val_zero, Fin.val_one, f]; ring
    have hbound := hB B hBU hx₀B (hB_max ▸ hba) hratio
    rwa [hvol, hbnd, inv_mul_eq_div] at hbound
  rw [differentiableAt_iff_basisFun]
  intro I
  let π₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have heq : (fun y : EuclideanSpace ℝ (Fin 1) ↦
      ω y (fun r ↦ EuclideanSpace.basisFun (Fin 1) ℝ (I r))) = f ∘ π₀ := by
    funext y
    change ω y (fun r ↦ EuclideanSpace.basisFun (Fin 1) ℝ (I r)) = ω (ι (y 0)) 0
    rw [hι_proj y]; exact congrArg (ω y) (Subsingleton.elim _ 0)
  rw [heq]
  exact hf_deriv.differentiableAt.comp x₀ π₀.differentiableAt

/-- **Compatibility for continuous forms**: if `ω` is continuous on open `U` and differentiable at
`x₀ ∈ U`, then `HasFluxExtDerivAt U ω (extDeriv ω x₀) x₀`. -/
theorem hasFluxExtDerivAt_of_continuousOn_of_differentiableAt {n k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    (hω_cont : ContinuousOn ω U) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hω_diff : DifferentiableAt ℝ ω x₀) :
    HasFluxExtDerivAt U ω (extDeriv ω x₀) x₀ :=
  hasFluxExtDerivAt_of_differentiableAt (isFluxIntegrableAt_of_continuousOn hω_cont x₀) hω_diff

/-- **Pullback compatibility for Stokes without `C^1`**: if `V ⊆ EuclideanSpace ℝ (Fin (k + 1))`
is open, `c : V → EuclideanSpace ℝ (Fin n)` is `C^1` on `V`, `ω` is continuous on `c '' V`, and
`ω` is Fréchet differentiable at `c t₀`, then `formPullbackWithin V c ω` has flux
exterior derivative `(extDeriv ω (c t₀)).compContinuousLinearMap (fderiv ℝ c t₀)` at `t₀` on `V`,
with **no** regularity or flux-integrability assumption on `ω` outside `c '' V`. -/
theorem hasFluxExtDerivAt_pullback_of_continuousOn_of_differentiableAt {n k : ℕ}
    {V : Set (EuclideanSpace ℝ (Fin (k + 1)))} (hV : IsOpen V)
    {c : EuclideanSpace ℝ (Fin (k + 1)) → EuclideanSpace ℝ (Fin n)} (hc : ContDiffOn ℝ 1 c V)
    {ω : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) [⋀^Fin k]→L[ℝ] ℝ}
    (hω_cont : ContinuousOn ω (c '' V)) {t₀ : EuclideanSpace ℝ (Fin (k + 1))}
    (hω_diff : DifferentiableAt ℝ ω (c t₀)) :
    HasFluxExtDerivAt V (formPullbackWithin V c ω)
      ((extDeriv ω (c t₀)).compContinuousLinearMap (fderiv ℝ c t₀)) t₀ := by
  have hcw_cont : ContinuousOn (formPullbackWithin V c ω) V := by
    refine continuousOn_formPullbackWithin hω_cont (mapsTo_image c V) hc.continuousOn ?_
    exact ((IsClassCOn.of_contDiffOn hc hV Subset.rfl).continuousOn_fderivWithin hV.uniqueDiffOn)
  have hfi : IsFluxIntegrableAt V (formPullbackWithin V c ω) t₀ :=
    isFluxIntegrableAt_of_continuousOn hcw_cont t₀
  rw [hasFluxExtDerivAt_iff]
  refine ⟨hfi, fun v A hA φ hφ hφV p hp hpt₀ hder ε hε K hK ↦ ?_⟩
  have hcomp_cd : ContDiffOn ℝ 1 (c ∘ φ) A := hc.comp hφ hφV
  have hB_int (B : BoxIntegral.Box (Fin (k + 1))) (hBA : boxIccEuc B ⊆ A) (hpB : p ∈ boxIccEuc B) :
      boundaryBlockIntegrable B (formPullbackWithin A (c ∘ φ) ω) := by
    have hi := (isFluxIntegrableAt_iff _ _ _).mp hfi A hA φ hφ hφV p hp hpt₀ B hBA hpB
    exact (boundaryBlockIntegral_congr (pullback_comp_eqOn_box hA hV hc hφ hφV ω hBA)).1.mp hi
  obtain ⟨δ, hδ, hB⟩ := pullback_flux_tendsto_of_differentiableAt hA hcomp_cd hp
    (by simp only [Function.comp_apply, hpt₀]; exact hω_diff) hB_int ε hε K hK
  refine ⟨δ, hδ, fun B hBA hpB hmax hratio ↦ ?_⟩
  have hcongr := (boundaryBlockIntegral_congr
    (pullback_comp_eqOn_box hA hV hc hφ hφV ω hBA)).2
  have hL : (extDeriv ω ((c ∘ φ) p)).compContinuousLinearMap (fderiv ℝ (c ∘ φ) p)
      (EuclideanSpace.basisFun (Fin (k + 1)) ℝ) =
      ((extDeriv ω (c t₀)).compContinuousLinearMap (fderiv ℝ c t₀)) v := by
    have hdiff_φ : DifferentiableAt ℝ φ p :=
      (hφ.differentiableOn one_ne_zero p hp).differentiableAt (hA.mem_nhds hp)
    have hdiff_c : DifferentiableAt ℝ c (φ p) :=
      (hc.differentiableOn one_ne_zero (φ p) (hφV hp)).differentiableAt (hV.mem_nhds (hφV hp))
    simp only [Function.comp_apply, ContinuousAlternatingMap.compContinuousLinearMap_apply, hpt₀]
    congr 1; funext i; dsimp only [Function.comp_apply]
    rw [fderiv_comp p hdiff_c hdiff_φ, ContinuousLinearMap.comp_apply, hpt₀, hder i]
  simpa only [hcongr, hL] using hB B hBA hpB hmax hratio

/-! ### Pointwise Differentiability without Flux-Integrability -/

private lemma not_integrable_riemann_dirichletBoxFun_any (I : BoxIntegral.Box (Fin 1)) :
    ¬ BoxIntegral.Integrable I BoxIntegral.IntegrationParams.Riemann
        BoxIntegral.dirichletBoxFun BoxIntegral.BoxAdditiveMap.volume := by
  classical
  rintro ⟨Y, hY⟩
  have hvol_pos : 0 < boxVolume I := boxVolume_pos I
  obtain ⟨r, hr_cond, hr⟩ := BoxIntegral.hasIntegral_iff.mp hY (boxVolume I / 4) (by positivity)
  set δ : ℝ := (r 0 0 : ℝ)
  have hδ : 0 < δ := (r 0 0).2
  have hr₀_eq (x : Fin 1 → ℝ) : (r 0 x : ℝ) = δ := congr_arg Subtype.val (hr_cond 0 rfl x)
  obtain ⟨π₀, hπ₀_base, hπ₀p⟩ :=
    BoxIntegral.IntegrationParams.Riemann.exists_memBaseSet_isPartition I (le_refl I.distortion)
      (fun _ ↦ ⟨δ / 2, half_pos hδ⟩)
  have hRat (J : BoxIntegral.Box (Fin 1)) :
      ∃ q : ℚ, J.lower 0 < (q : ℝ) ∧ (q : ℝ) < J.upper 0 :=
    exists_rat_btwn (J.lower_lt_upper 0)
  choose qJ hqJ_lo hqJ_hi using hRat
  have hIrr (J : BoxIntegral.Box (Fin 1)) :
      ∃ z : ℝ, Irrational z ∧ J.lower 0 < z ∧ z < J.upper 0 :=
    exists_irrational_btwn (J.lower_lt_upper 0)
  choose zJ hzJ_irr hzJ_lo hzJ_hi using hIrr
  have hqJ_Icc (J : BoxIntegral.Box (Fin 1)) :
      (fun _ : Fin 1 ↦ (qJ J : ℝ)) ∈ BoxIntegral.Box.Icc J :=
    ⟨fun i ↦ Fin.eq_zero i ▸ (hqJ_lo J).le, fun i ↦ Fin.eq_zero i ▸ (hqJ_hi J).le⟩
  have hzJ_Icc (J : BoxIntegral.Box (Fin 1)) :
      (fun _ : Fin 1 ↦ zJ J) ∈ BoxIntegral.Box.Icc J :=
    ⟨fun i ↦ Fin.eq_zero i ▸ (hzJ_lo J).le, fun i ↦ Fin.eq_zero i ▸ (hzJ_hi J).le⟩
  let tRat : BoxIntegral.Box (Fin 1) → (Fin 1 → ℝ) :=
    fun J ↦ if J ∈ π₀ then fun _ ↦ (qJ J : ℝ) else I.upper
  let tIrr : BoxIntegral.Box (Fin 1) → (Fin 1 → ℝ) :=
    fun J ↦ if J ∈ π₀ then fun _ ↦ zJ J else I.upper
  have htRat_mem (J : BoxIntegral.Box (Fin 1)) : tRat J ∈ BoxIntegral.Box.Icc I := by
    dsimp only [tRat]; split_ifs with hJ
    · exact BoxIntegral.Box.le_iff_Icc.mp (π₀.le_of_mem' J hJ) (hqJ_Icc J)
    · exact I.upper_mem_Icc
  have htIrr_mem (J : BoxIntegral.Box (Fin 1)) : tIrr J ∈ BoxIntegral.Box.Icc I := by
    dsimp only [tIrr]; split_ifs with hJ
    · exact BoxIntegral.Box.le_iff_Icc.mp (π₀.le_of_mem' J hJ) (hzJ_Icc J)
    · exact I.upper_mem_Icc
  have htRat_hen : ∀ J ∈ π₀, tRat J ∈ BoxIntegral.Box.Icc J := fun J hJ ↦ by
    simp only [tRat, ite_eq_left hJ]; exact hqJ_Icc J
  have htIrr_hen : ∀ J ∈ π₀, tIrr J ∈ BoxIntegral.Box.Icc J := fun J hJ ↦ by
    simp only [tIrr, ite_eq_left hJ]; exact hzJ_Icc J
  let πRat : BoxIntegral.TaggedPrepartition I := ⟨π₀.toPrepartition, tRat, htRat_mem⟩
  let πIrr : BoxIntegral.TaggedPrepartition I := ⟨π₀.toPrepartition, tIrr, htIrr_mem⟩
  have hBaseRat : BoxIntegral.IntegrationParams.Riemann.MemBaseSet I 0 (r 0) πRat := by
    refine ⟨fun J hJ x hx ↦ ?_, fun _ J hJ ↦ htRat_hen J hJ,
      fun hD ↦ Bool.noConfusion hD, fun hD ↦ Bool.noConfusion hD⟩
    rw [Metric.mem_closedBall, hr₀_eq]
    have h1 : dist x (π₀.tag J) ≤ δ / 2 :=
      Metric.mem_closedBall.mp (hπ₀_base.isSubordinate J hJ hx)
    have h2 : dist (tRat J) (π₀.tag J) ≤ δ / 2 :=
      Metric.mem_closedBall.mp (hπ₀_base.isSubordinate J hJ (htRat_hen J hJ))
    linarith [dist_triangle_right x (tRat J) (π₀.tag J)]
  have hBaseIrr : BoxIntegral.IntegrationParams.Riemann.MemBaseSet I 0 (r 0) πIrr := by
    refine ⟨fun J hJ x hx ↦ ?_, fun _ J hJ ↦ htIrr_hen J hJ,
      fun hD ↦ Bool.noConfusion hD, fun hD ↦ Bool.noConfusion hD⟩
    rw [Metric.mem_closedBall, hr₀_eq]
    have h1 : dist x (π₀.tag J) ≤ δ / 2 :=
      Metric.mem_closedBall.mp (hπ₀_base.isSubordinate J hJ hx)
    have h2 : dist (tIrr J) (π₀.tag J) ≤ δ / 2 :=
      Metric.mem_closedBall.mp (hπ₀_base.isSubordinate J hJ (htIrr_hen J hJ))
    linarith [dist_triangle_right x (tIrr J) (π₀.tag J)]
  have hSumRat :
      BoxIntegral.integralSum BoxIntegral.dirichletBoxFun BoxIntegral.BoxAdditiveMap.volume πRat =
        boxVolume I := by
    calc BoxIntegral.integralSum BoxIntegral.dirichletBoxFun
            BoxIntegral.BoxAdditiveMap.volume πRat
        = ∑ J ∈ π₀.boxes, (volume : Measure (Fin 1 → ℝ)).real (J : Set (Fin 1 → ℝ)) := by
            refine Finset.sum_congr rfl fun J hJ ↦ ?_
            have hmem : J ∈ π₀ := hJ
            simp only [πRat, tRat, ite_eq_left hmem, BoxIntegral.dirichletBoxFun_ratCast,
              BoxIntegral.BoxAdditiveMap.volume, BoxIntegral.BoxAdditiveMap.toSMul_apply,
              Measure.toBoxAdditive_apply, smul_eq_mul, mul_one]
      _ = (volume : Measure (Fin 1 → ℝ)).real π₀.toPrepartition.iUnion :=
            (π₀.toPrepartition.measure_iUnion_toReal volume).symm
      _ = (volume : Measure (Fin 1 → ℝ)).real (I : Set (Fin 1 → ℝ)) := by rw [hπ₀p.iUnion_eq]
      _ = boxVolume I := by rw [measureReal_def, I.volume_apply', ← boxVolume_def]
  have hSumIrr :
      BoxIntegral.integralSum BoxIntegral.dirichletBoxFun BoxIntegral.BoxAdditiveMap.volume πIrr =
        0 := by
    refine Finset.sum_eq_zero fun J hJ ↦ ?_
    have hmem : J ∈ π₀ := hJ
    have h0 : BoxIntegral.dirichletBoxFun (tIrr J) = 0 := by
      simp only [tIrr, ite_eq_left hmem]
      exact BoxIntegral.dirichletBoxFun_apply_of_irrational (hzJ_irr J)
    simp only [πIrr, h0, map_zero]
  have h1 : |boxVolume I - Y| ≤ boxVolume I / 4 := by
    simpa only [Real.dist_eq, hSumRat] using hr 0 πRat hBaseRat hπ₀p
  have h2 : |0 - Y| ≤ boxVolume I / 4 := by
    simpa only [Real.dist_eq, hSumIrr] using hr 0 πIrr hBaseIrr hπ₀p
  linarith [abs_le.mp h1, abs_le.mp h2]

/-- On `U = ℝ^2`, the `1`-form `ω(p) = (p_0^2 * dirichlet(p_1)) dp_1` is Fréchet differentiable at
`0` with `extDeriv ω 0 = 0`, yet fails to be flux-integrable on `[0, r]^2` for every `r > 0` (and
hence is neither flux-integrable around `0` nor derivable at `0`). -/
theorem not_isFluxIntegrableAt_of_differentiableAt_counterexample :
    let I₁ : Fin 1 ↪o Fin 2 :=
      ⟨⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩, fun {a b} ↦ by
        simp [Fin.eq_zero a, Fin.eq_zero b]⟩
    let ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
      fun p ↦ (p 0 ^ 2 * BoxIntegral.dirichletBoxFun (fun _ ↦ p 1)) • coordWedgeForm I₁
    DifferentiableAt ℝ ω 0 ∧ extDeriv ω 0 = 0 ∧
      (∀ (r : ℝ) (hr : 0 < r),
        let B : BoxIntegral.Box (Fin 2) := ⟨fun _ ↦ 0, fun _ ↦ r, fun _ ↦ hr⟩
        ¬ boundaryBlockIntegrable B ω) ∧
      ¬ IsFluxIntegrableAt Set.univ ω 0 ∧ ¬ IsDerivableAt Set.univ ω 0 := by
  let I₁ : Fin 1 ↪o Fin 2 :=
    ⟨⟨fun _ ↦ 1, fun _ _ _ ↦ Subsingleton.elim _ _⟩, fun {a b} ↦ by
      simp [Fin.eq_zero a, Fin.eq_zero b]⟩
  let ω : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ :=
    fun p ↦ (p 0 ^ 2 * BoxIntegral.dirichletBoxFun (fun _ ↦ p 1)) • coordWedgeForm I₁
  have hω_fd : HasFDerivAt ω
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) [⋀^Fin 1]→L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_tendsto]
    have hω0 : ω 0 = 0 := by simp [ω]
    simp only [hω0, zero_apply, sub_zero]
    have htend : Tendsto (fun p : EuclideanSpace ℝ (Fin 2) ↦ ‖p‖ * ‖coordWedgeForm I₁‖)
        (𝓝 0) (𝓝 0) := by
      simpa using (continuous_norm.tendsto (0 : EuclideanSpace ℝ (Fin 2))).mul_const
        (‖coordWedgeForm I₁‖)
    refine squeeze_zero (fun p ↦ by positivity) (fun p ↦ ?_) htend
    by_cases hp : p = 0
    · subst hp; simp [ω]
    · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
      have hdir_nonneg : 0 ≤ BoxIntegral.dirichletBoxFun (fun _ ↦ p 1) :=
        BoxIntegral.dirichletBoxFun_nonneg _
      have hdir_le : BoxIntegral.dirichletBoxFun (fun _ ↦ p 1) ≤ 1 :=
        BoxIntegral.dirichletBoxFun_le_one _
      have hp0_le : |p 0| ≤ ‖p‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p 0
      have hω_norm : ‖ω p‖ ≤ ‖p‖ ^ 2 * ‖coordWedgeForm I₁‖ := by
        dsimp only [ω]
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hdir_nonneg]
        have hsq : |p 0| ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hp0_le 2
        have hprod : |p 0| ^ 2 * BoxIntegral.dirichletBoxFun (fun _ ↦ p 1) ≤ ‖p‖ ^ 2 := by
          calc |p 0| ^ 2 * BoxIntegral.dirichletBoxFun (fun _ ↦ p 1)
              ≤ |p 0| ^ 2 * 1 := mul_le_mul_of_nonneg_left hdir_le (sq_nonneg _)
            _ = |p 0| ^ 2 := mul_one _
            _ ≤ ‖p‖ ^ 2 := hsq
        exact mul_le_mul_of_nonneg_right hprod (norm_nonneg _)
      calc ‖p‖⁻¹ * ‖ω p‖ ≤ ‖p‖⁻¹ * (‖p‖ ^ 2 * ‖coordWedgeForm I₁‖) :=
            mul_le_mul_of_nonneg_left hω_norm (inv_pos.mpr hp_pos).le
        _ = ‖p‖ * ‖coordWedgeForm I₁‖ := by field_simp
  have hω_extDeriv : extDeriv ω 0 = 0 := by
    ext v
    rw [extDeriv_apply hω_fd.differentiableAt v]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have heval : HasFDerivAt (fun y ↦ ω y (i.removeNth v))
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
      have hcomp := (ContinuousAlternatingMap.apply ℝ (EuclideanSpace ℝ (Fin 2)) ℝ
        (i.removeNth v)).hasFDerivAt.comp (0 : EuclideanSpace ℝ (Fin 2)) hω_fd
      rw [ContinuousLinearMap.comp_zero] at hcomp
      exact hcomp
    rw [heval.fderiv]; simp
  have hnot_bi : ∀ (r : ℝ) (hr : 0 < r),
      let B : BoxIntegral.Box (Fin 2) := ⟨fun _ ↦ 0, fun _ ↦ r, fun _ ↦ hr⟩
      ¬ boundaryBlockIntegrable B ω := fun r hr hbi ↦ by
    let B : BoxIntegral.Box (Fin 2) := ⟨fun _ ↦ 0, fun _ ↦ r, fun _ ↦ hr⟩
    have hface : BoxIntegral.Integrable (B.face 0) BoxIntegral.IntegrationParams.Riemann
        (eucTopFormCoeff (formPullback (faceInsertionMap B 0 1) ω))
        BoxIntegral.BoxAdditiveMap.volume :=
      (blockFormIntegrable_def _ _).mp ((boundaryBlockIntegrable_def B ω).mp hbi 0 1)
    have hcoeff : eucTopFormCoeff (formPullback (faceInsertionMap B 0 1) ω) =
        (r ^ 2) • BoxIntegral.dirichletBoxFun := by
      funext t
      rw [eucTopFormCoeff_formPullback_face]
      simp only [ω, ContinuousAlternatingMap.smul_apply, smul_eq_mul, Pi.smul_apply]
      have h0 : (faceInsertionMap B 0 1 (WithLp.toLp 2 t)) 0 = r := by
        simp [faceInsertionMap_def, B]
      have h1 : (faceInsertionMap B 0 1 (WithLp.toLp 2 t)) 1 = t 0 := by
        simp [faceInsertionMap_def]
      have hbasis : (fun s : Fin 1 ↦
            EuclideanSpace.basisFun (Fin 2) ℝ ((0 : Fin 2).succAbove s)) =
          fun s : Fin 1 ↦ EuclideanSpace.basisFun (Fin 2) ℝ (I₁ s) := by
        funext s; rw [Fin.eq_zero s]; rfl
      rw [h0, h1, hbasis, coordWedgeForm_basisFun_self I₁, mul_one]
      congr 2; funext s; rw [Fin.eq_zero s]
    rw [hcoeff] at hface
    have hdir_int : BoxIntegral.Integrable (B.face 0) BoxIntegral.IntegrationParams.Riemann
        BoxIntegral.dirichletBoxFun BoxIntegral.BoxAdditiveMap.volume := by
      have hsmul := hface.smul (r ^ 2)⁻¹
      have heq : (r ^ 2)⁻¹ • ((r ^ 2) • BoxIntegral.dirichletBoxFun) =
          BoxIntegral.dirichletBoxFun := by
        rw [smul_smul, inv_mul_cancel₀ (pow_pos hr 2).ne', one_smul]
      rwa [heq] at hsmul
    exact not_integrable_riemann_dirichletBoxFun_any (B.face 0) hdir_int
  have hnot_fi : ¬ IsFluxIntegrableAt Set.univ ω 0 := fun hfi ↦ by
    let B : BoxIntegral.Box (Fin 2) := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ zero_lt_one⟩
    have hbi := (isFluxIntegrableAt_iff _ _ _).mp hfi Set.univ isOpen_univ id contDiffOn_id
      (mapsTo_univ id Set.univ) 0 (mem_univ 0) rfl B (subset_univ _)
      (mem_boxIccEuc.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩)
    have heq : EqOn (formPullbackWithin Set.univ id ω) ω (boxIccEuc B) := fun x _ ↦ by
      ext v
      simp [formPullbackWithin_apply, fderivWithin_univ]
    exact hnot_bi 1 zero_lt_one ((boundaryBlockIntegral_congr heq).1.mp hbi)
  exact ⟨hω_fd.differentiableAt, hω_extDeriv, hnot_bi, hnot_fi,
    fun hd ↦ hnot_fi ((hasFluxExtDerivAt_iff _ _ _ _).mp hd.hasFluxExtDerivAt).1⟩

end Compatibility

end Papers.arxiv_2510_00999

end

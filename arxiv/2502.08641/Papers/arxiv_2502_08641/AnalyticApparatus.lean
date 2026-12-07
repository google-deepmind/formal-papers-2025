module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, "Constructing optimal Wannier
   functions via potential theory: isolated single band for matrix models", arXiv:2502.08641
   (v3), https://arxiv.org/abs/2502.08641v3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08641.Defs
public import PaperLib.Analysis.Matrix.KatoParallelTransport
public import PaperLib.Analysis.ODE.ParametricAnalytic
public import PaperLib.Analysis.ODE.PfaffianSystem
public import PaperLib.Analysis.ODE.PfaffianHolonomy

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Analytic Apparatus for Berry Connections, Chern Numbers, and Optimal Wannier Gauges

This file formalizes Section 5 and Appendix Section 10.2 of Hanwen Zhang, *"Constructing optimal
Wannier functions via potential theory: isolated single band for matrix models"*
(`arXiv:2502.08641v3`).
-/

public section

noncomputable section

open Complex Filter Fourier Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Elementwise Real RealInnerProductSpace

namespace Papers.arxiv_2502_08641

/-! ### 1. Projector Derivative Identities and Time-Reversal Symmetry -/

section ProjectorDerivatives

variable {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)

private theorem hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 2) → E} {k v : EuclideanSpace ℝ (Fin 2)}
    (hf : DifferentiableAt ℝ f k) :
    HasDerivAt (fun t : ℝ ↦ f (k + t • v)) (fderiv ℝ f k v) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ k + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add k
  have h0 : k + (0 : ℝ) • v = k := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f k) (k + (0 : ℝ) • v) := by
    rw [h0]; exact hf.hasFDerivAt
  exact hf'.comp_hasDerivAt 0 hline

private theorem hasDerivAt_projector_line (k v : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ M.projector (k + t • v)) (fderiv ℝ M.projector k v) 0 :=
  hasDerivAt_line (M.projector_analyticOnNhd k trivial).differentiableAt

private theorem fderiv_projector_mul_add_mul (k v : EuclideanSpace ℝ (Fin 2)) :
    M.projector k * fderiv ℝ M.projector k v + fderiv ℝ M.projector k v * M.projector k =
      fderiv ℝ M.projector k v := by
  have h := Matrix.hasDerivAt_idem_mul_add_mul_deriv (hasDerivAt_projector_line M k v)
    (Eventually.of_forall fun t ↦ M.projector_mul_self (k + t • v))
  simp only [zero_smul, add_zero] at h
  rwa [add_comm] at h

private theorem projector_mul_fderiv_mul_projector (k v : EuclideanSpace ℝ (Fin 2)) :
    M.projector k * fderiv ℝ M.projector k v * M.projector k = 0 :=
  Matrix.idem_mul_deriv_mul_idem_eq_zero (M.projector_mul_self k)
    (by rw [add_comm]; exact fderiv_projector_mul_add_mul M k v)

private theorem fderiv_projector_isHermitian (k v : EuclideanSpace ℝ (Fin 2)) :
    (fderiv ℝ M.projector k v).IsHermitian :=
  Matrix.isHermitian_of_hasDerivAt (hasDerivAt_projector_line M k v)
    (Eventually.of_forall fun t ↦ M.projector_isHermitian (k + t • v))

/-- `P(k) ∂_{k_x} P(k) + ∂_{k_x} P(k) P(k) = ∂_{k_x} P(k)` (`eq:piden1`). -/
theorem kDerivX_projector_mul_add_mul (k : EuclideanSpace ℝ (Fin 2)) :
    M.projector k * kDerivX M.projector k + kDerivX M.projector k * M.projector k =
      kDerivX M.projector k := by
  rw [kDerivX_def]; exact fderiv_projector_mul_add_mul M k (EuclideanSpace.single 0 1)

/-- `P(k) ∂_{k_y} P(k) + ∂_{k_y} P(k) P(k) = ∂_{k_y} P(k)` (`eq:piden1`). -/
theorem kDerivY_projector_mul_add_mul (k : EuclideanSpace ℝ (Fin 2)) :
    M.projector k * kDerivY M.projector k + kDerivY M.projector k * M.projector k =
      kDerivY M.projector k := by
  rw [kDerivY_def]; exact fderiv_projector_mul_add_mul M k (EuclideanSpace.single 1 1)

/-- `P(k) ∂_{κ_1} P(k) + ∂_{κ_1} P(k) P(k) = ∂_{κ_1} P(k)` (`eq:piden1`). -/
theorem kappaDeriv1_projector_mul_add_mul (k : EuclideanSpace ℝ (Fin 2)) :
    M.projector k * kappaDeriv1 L M.projector k + kappaDeriv1 L M.projector k * M.projector k =
      kappaDeriv1 L M.projector k := by
  rw [kappaDeriv1_def]; exact fderiv_projector_mul_add_mul M k L.b₁

/-- `P(k) ∂_{κ_2} P(k) + ∂_{κ_2} P(k) P(k) = ∂_{κ_2} P(k)` (`eq:piden1`). -/
theorem kappaDeriv2_projector_mul_add_mul (k : EuclideanSpace ℝ (Fin 2)) :
    M.projector k * kappaDeriv2 L M.projector k + kappaDeriv2 L M.projector k * M.projector k =
      kappaDeriv2 L M.projector k := by
  rw [kappaDeriv2_def]; exact fderiv_projector_mul_add_mul M k L.b₂

/-- `P(k) ∂_{k_x} P(k) P(k) = 0` (`eq:piden2`). -/
theorem projector_mul_kDerivX_mul_projector (k : EuclideanSpace ℝ (Fin 2)) :
    M.projector k * kDerivX M.projector k * M.projector k = 0 := by
  rw [kDerivX_def]; exact projector_mul_fderiv_mul_projector M k (EuclideanSpace.single 0 1)

/-- `P(k) ∂_{k_y} P(k) P(k) = 0` (`eq:piden2`). -/
theorem projector_mul_kDerivY_mul_projector (k : EuclideanSpace ℝ (Fin 2)) :
    M.projector k * kDerivY M.projector k * M.projector k = 0 := by
  rw [kDerivY_def]; exact projector_mul_fderiv_mul_projector M k (EuclideanSpace.single 1 1)

/-- `P(k) ∂_{κ_1} P(k) P(k) = 0` (`eq:piden2`). -/
theorem projector_mul_kappaDeriv1_mul_projector (k : EuclideanSpace ℝ (Fin 2)) :
    M.projector k * kappaDeriv1 L M.projector k * M.projector k = 0 := by
  rw [kappaDeriv1_def]; exact projector_mul_fderiv_mul_projector M k L.b₁

/-- `P(k) ∂_{κ_2} P(k) P(k) = 0` (`eq:piden2`). -/
theorem projector_mul_kappaDeriv2_mul_projector (k : EuclideanSpace ℝ (Fin 2)) :
    M.projector k * kappaDeriv2 L M.projector k * M.projector k = 0 := by
  rw [kappaDeriv2_def]; exact projector_mul_fderiv_mul_projector M k L.b₂

/-- If `P(k) u = u`, then `u^* (∂_{k_x} P(k)) u = 0` (`eq:para2`). -/
theorem dotProduct_star_kDerivX_projector_eq_zero (k : EuclideanSpace ℝ (Fin 2)) {u : n → ℂ}
    (hu : M.projector k *ᵥ u = u) : star u ⬝ᵥ (kDerivX M.projector k *ᵥ u) = 0 :=
  Matrix.dotProduct_star_mulVec_deriv_eq_zero (M.projector_isHermitian k)
    (projector_mul_kDerivX_mul_projector M k) hu

/-- If `P(k) u = u`, then `u^* (∂_{k_y} P(k)) u = 0` (`eq:para2`). -/
theorem dotProduct_star_kDerivY_projector_eq_zero (k : EuclideanSpace ℝ (Fin 2)) {u : n → ℂ}
    (hu : M.projector k *ᵥ u = u) : star u ⬝ᵥ (kDerivY M.projector k *ᵥ u) = 0 :=
  Matrix.dotProduct_star_mulVec_deriv_eq_zero (M.projector_isHermitian k)
    (projector_mul_kDerivY_mul_projector M k) hu

/-- If `P(k) u = u`, then `u^* (∂_{κ_1} P(k)) u = 0` (`eq:para2`). -/
theorem dotProduct_star_kappaDeriv1_projector_eq_zero (k : EuclideanSpace ℝ (Fin 2)) {u : n → ℂ}
    (hu : M.projector k *ᵥ u = u) : star u ⬝ᵥ (kappaDeriv1 L M.projector k *ᵥ u) = 0 :=
  Matrix.dotProduct_star_mulVec_deriv_eq_zero (M.projector_isHermitian k)
    (projector_mul_kappaDeriv1_mul_projector M k) hu

/-- If `P(k) u = u`, then `u^* (∂_{κ_2} P(k)) u = 0` (`eq:para2`). -/
theorem dotProduct_star_kappaDeriv2_projector_eq_zero (k : EuclideanSpace ℝ (Fin 2)) {u : n → ℂ}
    (hu : M.projector k *ᵥ u = u) : star u ⬝ᵥ (kappaDeriv2 L M.projector k *ᵥ u) = 0 :=
  Matrix.dotProduct_star_mulVec_deriv_eq_zero (M.projector_isHermitian k)
    (projector_mul_kappaDeriv2_mul_projector M k) hu

/-- `∂_{k_x} P(k)` is Hermitian. -/
theorem kDerivX_projector_isHermitian (k : EuclideanSpace ℝ (Fin 2)) :
    (kDerivX M.projector k).IsHermitian := by
  rw [kDerivX_def]; exact fderiv_projector_isHermitian M k (EuclideanSpace.single 0 1)

/-- `∂_{k_y} P(k)` is Hermitian. -/
theorem kDerivY_projector_isHermitian (k : EuclideanSpace ℝ (Fin 2)) :
    (kDerivY M.projector k).IsHermitian := by
  rw [kDerivY_def]; exact fderiv_projector_isHermitian M k (EuclideanSpace.single 1 1)

/-- `∂_{κ_1} P(k)` is Hermitian. -/
theorem kappaDeriv1_projector_isHermitian (k : EuclideanSpace ℝ (Fin 2)) :
    (kappaDeriv1 L M.projector k).IsHermitian := by
  rw [kappaDeriv1_def]; exact fderiv_projector_isHermitian M k L.b₁

/-- `∂_{κ_2} P(k)` is Hermitian. -/
theorem kappaDeriv2_projector_isHermitian (k : EuclideanSpace ℝ (Fin 2)) :
    (kappaDeriv2 L M.projector k).IsHermitian := by
  rw [kappaDeriv2_def]; exact fderiv_projector_isHermitian M k L.b₂

private theorem star_dotProduct_re_eq_sum_norm_sq (v : n → ℂ) :
    (star v ⬝ᵥ v).re = ∑ i : n, ‖v i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg _), Complex.normSq_apply]; simp

private theorem star_dotProduct_im_eq_zero (v : n → ℂ) : (star v ⬝ᵥ v).im = 0 := by
  simp only [dotProduct, Complex.im_sum, Complex.mul_im]
  exact Finset.sum_eq_zero fun i _ ↦ by simp; ring

private theorem exists_unit_eigenvector (k : EuclideanSpace ℝ (Fin 2)) :
    ∃ u : n → ℂ, star u ⬝ᵥ u = 1 ∧ M.H k *ᵥ u = (M.E k : ℂ) • u := by
  obtain ⟨v, hv_ne, hv_eig⟩ := (M.E_simple k).1
  have hre_pos : 0 < (star v ⬝ᵥ v).re := by
    rw [star_dotProduct_re_eq_sum_norm_sq]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne
    exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨i, Finset.mem_univ i, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  have hnorm_re : (star v ⬝ᵥ v : ℂ) = ((star v ⬝ᵥ v).re : ℂ) :=
    Complex.ext rfl (star_dotProduct_im_eq_zero v)
  let c : ℝ := Real.sqrt (star v ⬝ᵥ v).re
  refine ⟨(c⁻¹ : ℂ) • v, ?_, by rw [Matrix.mulVec_smul, hv_eig, smul_comm]⟩
  have hcc : star (c⁻¹ : ℂ) * (c⁻¹ : ℂ) = ((c ^ 2)⁻¹ : ℂ) := by simp [sq]
  calc
    star ((c⁻¹ : ℂ) • v) ⬝ᵥ ((c⁻¹ : ℂ) • v)
        = (star (c⁻¹ : ℂ) * (c⁻¹ : ℂ)) * (star v ⬝ᵥ v) := by
          simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
    _ = ((c ^ 2)⁻¹ : ℂ) * ((star v ⬝ᵥ v).re : ℂ) := by rw [hcc, ← hnorm_re]
    _ = 1 := by
          have hsq : c ^ 2 = (star v ⬝ᵥ v).re := Real.sq_sqrt hre_pos.le
          norm_cast; rw [hsq, inv_mul_cancel₀ hre_pos.ne']

/-- Under time-reversal symmetry `H(-k) = \overline{H(k)}`, the non-degenerate eigenvalue band
satisfies `E(-k) = E(k)` everywhere (`eq:etrs`). -/
theorem E_trs (htrs : HasTRS M.H) (k : EuclideanSpace ℝ (Fin 2)) : M.E (-k) = M.E k := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | M.E (-x) = M.E x}
  have hS0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ S := by simp [S]
  have hS_closed : IsClosed S := isClosed_eq (M.E_continuous.comp continuous_neg) M.E_continuous
  have hS_open : IsOpen S := by
    rw [isOpen_iff_mem_nhds]; intro x₀ hx₀; by_contra hnot
    let F : Filter (EuclideanSpace ℝ (Fin 2)) := 𝓝 x₀ ⊓ 𝓟 Sᶜ
    have hF_ne : F.NeBot := ⟨fun hbot ↦
      hnot (by simpa [F, Filter.inf_principal_eq_bot] using hbot)⟩
    choose v₁ hv₁_norm hv₁_eig using fun x ↦ exists_unit_eigenvector M x
    choose u₂ hu₂_norm hu₂_eig using fun x ↦ exists_unit_eigenvector M (-x)
    let v₂ : EuclideanSpace ℝ (Fin 2) → n → ℂ := fun x ↦ star (u₂ x)
    have hv₂_norm : ∀ x, star (v₂ x) ⬝ᵥ v₂ x = 1 := fun x ↦ by
      simpa [v₂, dotProduct, mul_comm] using congrArg star (hu₂_norm x)
    have hv₂_eig : ∀ x, M.H x *ᵥ v₂ x = (M.E (-x) : ℂ) • v₂ x := fun x ↦ by
      have hconj : matConj (M.H (-x)) = M.H x := by simpa using (hasTRS_iff M.H).mp htrs (-x)
      calc M.H x *ᵥ v₂ x = matConj (M.H (-x)) *ᵥ star (u₂ x) := by rw [hconj]
        _ = star (M.H (-x) *ᵥ u₂ x) := matConj_mulVec_star _ _
        _ = (M.E (-x) : ℂ) • v₂ x := by rw [hu₂_eig x]; ext i; simp [v₂]
    have horth : ∀ x ∈ Sᶜ, star (v₁ x) ⬝ᵥ v₂ x = 0 := fun x hx ↦ by
      have hne : (M.E x : ℂ) ≠ (M.E (-x) : ℂ) := fun heq ↦
        hx (by simpa [S] using (Complex.ofReal_injective heq).symm)
      have h1 : (M.E x : ℂ) * (star (v₁ x) ⬝ᵥ v₂ x) = star (v₁ x) ⬝ᵥ (M.H x *ᵥ v₂ x) := by
        calc (M.E x : ℂ) * (star (v₁ x) ⬝ᵥ v₂ x)
              = star ((M.E x : ℂ) • v₁ x) ⬝ᵥ v₂ x := by
                simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
                  Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
                refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
          _ = star (M.H x *ᵥ v₁ x) ⬝ᵥ v₂ x := by rw [hv₁_eig x]
          _ = star (v₁ x) ⬝ᵥ (M.H x *ᵥ v₂ x) := by
                rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, (M.H_hermitian x).eq]
      have h2 : star (v₁ x) ⬝ᵥ (M.H x *ᵥ v₂ x) = (M.E (-x) : ℂ) * (star (v₁ x) ⬝ᵥ v₂ x) := by
        rw [hv₂_eig x, dotProduct_smul, smul_eq_mul]
      exact (mul_eq_zero.mp (by linear_combination h1 + h2)).resolve_left (sub_ne_zero.mpr hne)
    let K : Set (n → ℂ) := {v | star v ⬝ᵥ v = 1}
    have hK_comp : IsCompact K := by
      refine (isCompact_closedBall 0 1).of_isClosed_subset
        (isClosed_eq (continuous_star.dotProduct continuous_id) continuous_const) fun v hv ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have hle : ‖v i‖ ^ 2 ≤ (star v ⬝ᵥ v).re := by
        rw [star_dotProduct_re_eq_sum_norm_sq]
        exact Finset.single_le_sum (f := fun j ↦ ‖v j‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ i)
      have hre : (star v ⬝ᵥ v).re = 1 := by change star v ⬝ᵥ v = 1 at hv; rw [hv]; simp
      nlinarith [norm_nonneg (v i)]
    obtain ⟨⟨w₁, w₂⟩, ⟨hw₁K, hw₂K⟩, hclust⟩ := (hK_comp.prod hK_comp).exists_clusterPt
      (f := Filter.map (fun x ↦ (v₁ x, v₂ x)) F)
      (Filter.tendsto_principal.mpr (Eventually.of_forall fun x ↦
        show (v₁ x, v₂ x) ∈ K ×ˢ K from ⟨hv₁_norm x, hv₂_norm x⟩))
    let G := F ⊓ Filter.comap (fun x ↦ (v₁ x, v₂ x)) (𝓝 (w₁, w₂))
    have hG_ne : G.NeBot := by
      change (𝓝 (w₁, w₂) ⊓ Filter.map (fun x ↦ (v₁ x, v₂ x)) F).NeBot at hclust
      rw [_root_.inf_comm (𝓝 (w₁, w₂))] at hclust
      exact Filter.neBot_inf_comap_iff_map.mpr hclust
    have hGx : Tendsto id G (𝓝 x₀) := tendsto_id.mono_left (inf_le_left.trans inf_le_left)
    have hGv₁ : Tendsto v₁ G (𝓝 w₁) :=
      (continuous_fst.tendsto (w₁, w₂)).comp (tendsto_comap.mono_left inf_le_right)
    have hGv₂ : Tendsto v₂ G (𝓝 w₂) :=
      (continuous_snd.tendsto (w₁, w₂)).comp (tendsto_comap.mono_left inf_le_right)
    have hH_cont : Continuous M.H := continuous_iff_continuousAt.mpr fun x ↦
      (M.H_analytic x trivial).continuousAt
    have hmul_cont : Continuous (fun p : Matrix n n ℂ × (n → ℂ) ↦ p.1 *ᵥ p.2) := by
      change Continuous (fun p : Matrix n n ℂ × (n → ℂ) ↦ fun i : n ↦ ∑ j : n, p.1 i j * p.2 j)
      fun_prop
    have hw₁_eig : M.H x₀ *ᵥ w₁ = (M.E x₀ : ℂ) • w₁ := tendsto_nhds_unique
      ((hmul_cont.continuousAt.tendsto.comp
        ((hH_cont.continuousAt.tendsto.comp hGx).prodMk_nhds hGv₁)).congr'
        (Eventually.of_forall fun x ↦ hv₁_eig x))
      ((Complex.continuous_ofReal.tendsto _ |>.comp
        (M.E_continuous.continuousAt.tendsto.comp hGx)).smul hGv₁)
    have hw₂_eig : M.H x₀ *ᵥ w₂ = (M.E x₀ : ℂ) • w₂ := by
      have hx₀' : M.E (-x₀) = M.E x₀ := hx₀
      refine tendsto_nhds_unique
        ((hmul_cont.continuousAt.tendsto.comp
          ((hH_cont.continuousAt.tendsto.comp hGx).prodMk_nhds hGv₂)).congr'
          (Eventually.of_forall fun x ↦ hv₂_eig x)) ?_
      rw [← hx₀']
      exact (Complex.continuous_ofReal.tendsto _ |>.comp
        ((M.E_continuous.comp continuous_neg).continuousAt.tendsto.comp hGx)).smul hGv₂
    have hw_orth : star w₁ ⬝ᵥ w₂ = 0 := tendsto_nhds_unique
      ((continuous_fst.star.dotProduct continuous_snd).continuousAt.tendsto.comp
        (hGv₁.prodMk_nhds hGv₂))
      (tendsto_const_nhds.congr' (by
        filter_upwards [(inf_le_left.trans inf_le_right : G ≤ 𝓟 Sᶜ)
          (mem_principal_self Sᶜ)] with x hx
        exact (horth x hx).symm))
    have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ by
      have : (1 : ℂ) = 0 := by simpa [K, h0] using hw₁K.symm
      norm_num at this
    obtain ⟨c, hc⟩ := (M.E_simple x₀).2 w₁ w₂ hw₁_eig hw₂_eig hw₁_ne
    have hc0 : c = 0 := by
      have h1 : star w₁ ⬝ᵥ w₁ = 1 := hw₁K
      calc c = c * (star w₁ ⬝ᵥ w₁) := by rw [h1, mul_one]
        _ = star w₁ ⬝ᵥ (c • w₁) := by rw [dotProduct_smul, smul_eq_mul]
        _ = star w₁ ⬝ᵥ w₂ := by rw [← hc]
        _ = 0 := hw_orth
    have : (1 : ℂ) = 0 := by simpa [K, hc, hc0] using hw₂K.symm
    norm_num at this
  have hSuniv : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨0, hS0⟩
  have hkS : k ∈ S := by rw [hSuniv]; exact Set.mem_univ k
  simpa [S] using hkS

/-- Under time-reversal symmetry, `\overline{P(k)} = P(-k)` (`eq:ptrs`). -/
theorem projector_trs (htrs : HasTRS M.H) (k : EuclideanSpace ℝ (Fin 2)) :
    matConj (M.projector k) = M.projector (-k) := by
  have hP_mul : M.H (-k) * matConj (M.projector k) =
      (M.E (-k) : ℂ) • matConj (M.projector k) := by
    rw [← (hasTRS_iff M.H).mp htrs k, ← matConj_mul, M.mul_projector k, matConj_smul,
      E_trs M htrs k]
    simp
  have hP_tr : (matConj (M.projector k)).trace = 1 := by
    have htr : (matConj (M.projector k)).trace = star (M.projector k).trace := by
      simp [Matrix.trace, Matrix.diag]
    rw [htr, M.projector_trace k, star_one]
  conv_rhs => rw [BlochBandModel.projector_def]
  exact eq_eigenprojector_of_isSimpleEigenvalue (M.H_hermitian (-k)) (M.E_simple (-k))
    (isHermitian_matConj (M.projector_isHermitian k))
    (by rw [← matConj_mul, M.projector_mul_self k]) hP_mul hP_tr

private theorem matConj_fderiv_projector_trs (htrs : HasTRS M.H)
    (k v : EuclideanSpace ℝ (Fin 2)) :
    matConj (fderiv ℝ M.projector k v) = -fderiv ℝ M.projector (-k) v := by
  let conjCLM : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    { toFun := matConj
      map_add' := fun _ _ ↦ by ext i j; simp
      map_smul' := fun _ _ ↦ by ext i j; simp
      cont := continuous_iff_continuousAt.mpr fun A ↦
        Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun {B} hBA ↦ by
          rw [dist_eq_norm] at hBA ⊢
          refine lt_of_le_of_lt ((Matrix.norm_le_iff (norm_nonneg (B - A))).mpr fun i j ↦ ?_) hBA
          calc ‖(matConj B - matConj A) i j‖ = ‖B i j - A i j‖ := by
                  simpa [matConj_apply, map_sub] using Complex.norm_conj (B i j - A i j)
            _ ≤ ‖B - A‖ := (Matrix.norm_le_iff (norm_nonneg (B - A))).mp le_rfl i j⟩ }
  have hL : HasDerivAt (fun t : ℝ ↦ matConj (M.projector (k + t • v)))
      (matConj (fderiv ℝ M.projector k v)) 0 :=
    conjCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_projector_line M k v)
  have hR := hasDerivAt_projector_line M (-k) (-v)
  have heq : (fun t : ℝ ↦ matConj (M.projector (k + t • v))) =
      fun t : ℝ ↦ M.projector (-k + t • (-v)) := by
    ext t; rw [projector_trs M htrs]; congr 1; ext i; simp; ring
  rw [heq] at hL; simpa using hL.unique hR

/-- Under time-reversal symmetry, `\overline{\partial_{k_x} P(k)} = -\partial_{k_x} P(-k)`
(`eq:ptrsf`). -/
theorem kDerivX_projector_trs (htrs : HasTRS M.H) (k : EuclideanSpace ℝ (Fin 2)) :
    matConj (kDerivX M.projector k) = -kDerivX M.projector (-k) := by
  rw [kDerivX_def, kDerivX_def]
  exact matConj_fderiv_projector_trs M htrs k (EuclideanSpace.single 0 1)

/-- Under time-reversal symmetry, `\overline{\partial_{k_y} P(k)} = -\partial_{k_y} P(-k)`
(`eq:ptrsf`). -/
theorem kDerivY_projector_trs (htrs : HasTRS M.H) (k : EuclideanSpace ℝ (Fin 2)) :
    matConj (kDerivY M.projector k) = -kDerivY M.projector (-k) := by
  rw [kDerivY_def, kDerivY_def]
  exact matConj_fderiv_projector_trs M htrs k (EuclideanSpace.single 1 1)

/-- Under time-reversal symmetry, `\overline{\partial_{\kappa_1} P(k)} =
-\partial_{\kappa_1} P(-k)` (`eq:ptrsf`). -/
theorem kappaDeriv1_projector_trs (htrs : HasTRS M.H) (k : EuclideanSpace ℝ (Fin 2)) :
    matConj (kappaDeriv1 L M.projector k) = -kappaDeriv1 L M.projector (-k) := by
  rw [kappaDeriv1_def, kappaDeriv1_def]
  exact matConj_fderiv_projector_trs M htrs k L.b₁

/-- Under time-reversal symmetry, `\overline{\partial_{\kappa_2} P(k)} =
-\partial_{\kappa_2} P(-k)` (`eq:ptrsf`). -/
theorem kappaDeriv2_projector_trs (htrs : HasTRS M.H) (k : EuclideanSpace ℝ (Fin 2)) :
    matConj (kappaDeriv2 L M.projector k) = -kappaDeriv2 L M.projector (-k) := by
  rw [kappaDeriv2_def, kappaDeriv2_def]
  exact matConj_fderiv_projector_trs M htrs k L.b₂

end ProjectorDerivatives

/-! ### 2. 1D Kato Parallel Transport along Curves and Berry Curvature Identities -/

section ParallelTransport1D

variable {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)

private def mulVecBilin : Matrix n n ℂ →L[ℝ] (n → ℂ) →L[ℝ] (n → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ A *ᵥ v
          map_add' := Matrix.mulVec_add A
          map_smul' := fun r v ↦ by simp [Matrix.mulVec_smul] }
      map_add' := fun A B ↦ by ext v i; simp [Matrix.add_mulVec]
      map_smul' := fun r A ↦ by ext v i; simp [Matrix.smul_mulVec] }

private theorem hasDerivAt_mulVec_of_hasDerivAt {A : ℝ → Matrix n n ℂ} {A' : Matrix n n ℂ}
    {v : ℝ → n → ℂ} {v' : n → ℂ} {t : ℝ} (hA : HasDerivAt A A' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ A s *ᵥ v s) (A' *ᵥ v t + A t *ᵥ v') t := by
  have hB : HasDerivAt (fun s ↦ (mulVecBilin (n := n)) (A s))
      ((mulVecBilin (n := n)) A') t :=
    (mulVecBilin (n := n)).hasFDerivAt.comp_hasDerivAt t hA
  simpa [mulVecBilin] using hB.clm_apply hv

private theorem continuousOn_deriv_of_analyticOnNhd {I : Set ℝ} (hI : IsOpen I)
    {A : ℝ → Matrix n n ℂ} (hA : AnalyticOnNhd ℝ A I) : ContinuousOn (deriv A) I := by
  have hcd1 : ContDiffOn ℝ 1 (fun t ↦ fderiv ℝ A t 1) I :=
    (((hA.contDiffOn (n := 2) hI.uniqueDiffOn).fderiv_of_isOpen hI
      (by norm_num)).clm_apply contDiffOn_const)
  have heq : Set.EqOn (fun t ↦ fderiv ℝ A t 1) (deriv A) I := fun t ht ↦ by
    have h1 : HasDerivAt A (fderiv ℝ A t 1) t :=
      (hA t ht).differentiableAt.hasFDerivAt.hasDerivAt
    exact h1.deriv.symm
  exact hcd1.continuousOn.congr fun t ht ↦ (heq ht).symm

private theorem hasDerivAt_matrix_analytic {I : Set ℝ}
    {A : ℝ → Matrix n n ℂ} (hA : AnalyticOnNhd ℝ A I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt A (deriv A t) t :=
  (hA t ht).differentiableAt.hasDerivAt

/-- Existence and uniqueness of analytic Kato parallel transport along an analytic curve
`γ : ℝ → ℝ²` (`eq:oden`, `eq:para`, `thm:katoode`). -/
theorem exists_unique_kato_curve {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : AnalyticOnNhd ℝ γ I)
    {v₀ : n → ℂ} (hv₀ : M.H (γ t₀) *ᵥ v₀ = (M.E (γ t₀) : ℂ) • v₀) :
    ∃ v : ℝ → n → ℂ,
      v t₀ = v₀ ∧ AnalyticOnNhd ℝ v I ∧
      (∀ t ∈ I, M.H (γ t) *ᵥ v t = (M.E (γ t) : ℂ) • v t) ∧
      (∀ t ∈ I, HasDerivAt v (deriv (M.projector ∘ γ) t *ᵥ v t) t) ∧
      (∀ t ∈ I, star (v t) ⬝ᵥ deriv v t = 0) ∧
      (∀ t ∈ I, star (v t) ⬝ᵥ v t = star v₀ ⬝ᵥ v₀) ∧
      ∀ w : ℝ → n → ℂ, w t₀ = v₀ →
        (∀ t ∈ I, HasDerivAt w (deriv (M.projector ∘ γ) t *ᵥ w t) t) → Set.EqOn w v I := by
  have hMγ_ana : AnalyticOnNhd ℝ (M.H ∘ γ) I :=
    fun t ht ↦ (M.H_analytic (γ t) trivial).comp (hγ t ht)
  obtain ⟨v, hv0, hv_ana, _, _, hv_eig, hv_deriv, hv_norm, _, _⟩ :=
    Matrix.exists_unique_kato_parallel_transport hI_open hI_conv ht₀ hMγ_ana
      (fun t _ ↦ M.H_hermitian (γ t)) (M.E_continuous.comp_continuousOn hγ.continuousOn)
      (fun t _ ↦ M.E_simple (γ t)) hv₀
  have hP_eq : (fun t ↦ ((M.H ∘ γ) t).eigenprojector ((M.E ∘ γ) t : ℂ)) = M.projector ∘ γ := by
    ext t i j; simp [BlochBandModel.projector_def]
  have hP_der : ∀ t, deriv (fun s ↦ ((M.H ∘ γ) s).eigenprojector ((M.E ∘ γ) s : ℂ)) t =
      deriv (M.projector ∘ γ) t := fun t ↦ congrArg (fun f ↦ deriv f t) hP_eq
  have hP_ana : AnalyticOnNhd ℝ (M.projector ∘ γ) I :=
    fun t ht ↦ (M.projector_analyticOnNhd (γ t) trivial).comp (hγ t ht)
  have hv_der_sol : ∀ t ∈ I, HasDerivAt v (deriv (M.projector ∘ γ) t *ᵥ v t) t := fun t ht ↦ by
    have h := (hv_deriv t ht).1; rwa [hP_der t] at h
  refine ⟨v, hv0, hv_ana, fun t ht ↦ (hv_eig t ht).2, hv_der_sol, fun t ht ↦ ?_, hv_norm, ?_⟩
  · rw [(hv_der_sol t ht).deriv, ← hP_der t]; exact (hv_deriv t ht).2
  · intro w hw0 hw_deriv
    exact Matrix.eqOn_of_hasDerivAt_mulVec hI_conv ht₀
      (continuousOn_deriv_of_analyticOnNhd hI_open hP_ana) hw_deriv hv_der_sol (hw0.trans hv0.symm)

/-- Hellmann--Feynman eigenvalue perturbation formula along an analytic curve (`eq:evalpert`). -/
theorem hasDerivAt_kato_curve_hellmannFeynman {I : Set ℝ} (hI : IsOpen I)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : AnalyticOnNhd ℝ γ I) {t : ℝ} (ht : t ∈ I)
    {u : n → ℂ} (hu_eig : M.H (γ t) *ᵥ u = (M.E (γ t) : ℂ) • u) (hu_norm : star u ⬝ᵥ u = 1) :
    HasDerivAt (fun s ↦ (M.E (γ s) : ℂ)) (star u ⬝ᵥ (deriv (M.H ∘ γ) t *ᵥ u)) t ∧
      HasDerivAt (fun s ↦ M.E (γ s)) (star u ⬝ᵥ (deriv (M.H ∘ γ) t *ᵥ u)).re t := by
  have hMγ_ana : AnalyticOnNhd ℝ (M.H ∘ γ) I :=
    fun s hs ↦ (M.H_analytic (γ s) trivial).comp (hγ s hs)
  have hhf := (Matrix.hasDerivAt_simpleEigenvalue_hellmannFeynman hI hMγ_ana
    (fun s _ ↦ M.H_hermitian (γ s)) (M.E_continuous.comp_continuousOn hγ.continuousOn)
    (fun s _ ↦ M.E_simple (γ s)) ht (hasDerivAt_matrix_analytic hMγ_ana ht) hu_eig hu_norm).1
  have hE_deriv : HasDerivAt (fun s ↦ M.E (γ s)) (deriv (M.E ∘ γ) t) t :=
    ((M.E_analyticOnNhd (γ t) trivial).comp (hγ t ht)).differentiableAt.hasDerivAt
  have heq := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hE_deriv).unique hhf
  have hre : deriv (M.E ∘ γ) t = (star u ⬝ᵥ (deriv (M.H ∘ γ) t *ᵥ u)).re := by
    simpa using congrArg Complex.re heq
  exact ⟨hhf, hre ▸ hE_deriv⟩

/-- Pseudoinverse form of the Kato parallel-transport derivative (`eq:evecpert`, `rmk:svd`). -/
theorem hasDerivAt_kato_curve_eq_neg_pseudoInverse [DecidableEq n] {I : Set ℝ} (hI : IsOpen I)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ : AnalyticOnNhd ℝ γ I) {t : ℝ} (ht : t ∈ I)
    {v : ℝ → n → ℂ} (hv_eig : M.H (γ t) *ᵥ v t = (M.E (γ t) : ℂ) • v t)
    (hv_deriv : HasDerivAt v (deriv (M.projector ∘ γ) t *ᵥ v t) t) :
    deriv (M.projector ∘ γ) t *ᵥ v t =
        -((M.H (γ t) - (M.E (γ t) : ℂ) • 1).hermitianPseudoInverse * deriv (M.H ∘ γ) t) *ᵥ
          v t ∧
      HasDerivAt v
        (-((M.H (γ t) - (M.E (γ t) : ℂ) • 1).hermitianPseudoInverse * deriv (M.H ∘ γ) t) *ᵥ
          v t) t := by
  have hMγ_ana : AnalyticOnNhd ℝ (M.H ∘ γ) I :=
    fun s hs ↦ (M.H_analytic (γ s) trivial).comp (hγ s hs)
  have hP_eq : (fun s ↦ ((M.H ∘ γ) s).eigenprojector ((M.E ∘ γ) s : ℂ)) = M.projector ∘ γ := by
    ext s i j; simp [BlochBandModel.projector_def]
  have hP_der : deriv (fun s ↦ ((M.H ∘ γ) s).eigenprojector ((M.E ∘ γ) s : ℂ)) t =
      deriv (M.projector ∘ γ) t := congrArg (fun f ↦ deriv f t) hP_eq
  have hv_deriv' : HasDerivAt v
      (deriv (fun s ↦ ((M.H ∘ γ) s).eigenprojector ((M.E ∘ γ) s : ℂ)) t *ᵥ v t) t := by
    rwa [hP_der]
  have hres := Matrix.hasDerivAt_parallelTransport_eq_neg_hermitianPseudoInverse hI hMγ_ana
    (fun s _ ↦ M.H_hermitian (γ s)) (M.E_continuous.comp_continuousOn hγ.continuousOn)
    (fun s _ ↦ M.E_simple (γ s)) ht (hasDerivAt_matrix_analytic hMγ_ana ht) hv_eig hv_deriv'
  rwa [hP_der] at hres

private theorem fderiv_projector_mulVec_eq_neg_pseudoInverse [DecidableEq n]
    (k v : EuclideanSpace ℝ (Fin 2)) {u : n → ℂ} (hu_eig : M.H k *ᵥ u = (M.E k : ℂ) • u) :
    fderiv ℝ M.projector k v *ᵥ u =
      -((M.H k - (M.E k : ℂ) • 1).hermitianPseudoInverse * fderiv ℝ M.H k v) *ᵥ u := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ k + t • v
  have hγ_ana : AnalyticOnNhd ℝ γ Set.univ := fun t _ ↦ by fun_prop
  have hM_deriv : HasDerivAt (M.H ∘ γ) (fderiv ℝ M.H k v) 0 :=
    hasDerivAt_line (M.H_analytic k trivial).differentiableAt
  have hP_eq : (fun t : ℝ ↦ (M.H (γ t)).eigenprojector (M.E (γ t) : ℂ)) = M.projector ∘ γ := by
    ext t i j; simp [BlochBandModel.projector_def]
  have hmul := Matrix.deriv_eigenprojector_mul_eigenprojector_eq_neg_hermitianPseudoInverse
    isOpen_univ (fun t _ ↦ (M.H_analytic (γ t) trivial).comp (hγ_ana t trivial))
    (fun t _ ↦ M.H_hermitian (γ t))
    (M.E_continuous.comp (continuousOn_univ.mp hγ_ana.continuousOn)).continuousOn
    (fun t _ ↦ M.E_simple (γ t)) (Set.mem_univ (0 : ℝ)) hM_deriv
  have hP_der' :
      deriv (fun t : ℝ ↦ (M.H (k + t • v)).eigenprojector (M.E (k + t • v) : ℂ)) 0 =
        fderiv ℝ M.projector k v := by
    simpa [γ] using (congrArg (fun f ↦ deriv f (0 : ℝ)) hP_eq).trans
      (hasDerivAt_projector_line M k v).deriv
  have hu_proj : M.projector k *ᵥ u = u :=
    (M.mulVec_eq_smul_iff_projector_mulVec_eq k u).mp hu_eig
  have hmul' : fderiv ℝ M.projector k v * M.projector k =
      -((M.H k - (M.E k : ℂ) • 1).hermitianPseudoInverse * fderiv ℝ M.H k v) *
        M.projector k := by simpa [γ, hP_der', BlochBandModel.projector_def] using hmul
  calc fderiv ℝ M.projector k v *ᵥ u
      = (fderiv ℝ M.projector k v * M.projector k) *ᵥ u := by rw [← Matrix.mulVec_mulVec, hu_proj]
    _ = -((M.H k - (M.E k : ℂ) • 1).hermitianPseudoInverse * fderiv ℝ M.H k v) *ᵥ u := by
        rw [hmul', ← Matrix.mulVec_mulVec, hu_proj]

/-- `∂_{k_x} P(k) u = -(H(k) - E(k) I)† ∂_{k_x} H(k) u` (`rmk:bc`). -/
theorem kDerivX_projector_mulVec_eq_neg_pseudoInverse [DecidableEq n]
    (k : EuclideanSpace ℝ (Fin 2)) {u : n → ℂ} (hu_eig : M.H k *ᵥ u = (M.E k : ℂ) • u) :
    kDerivX M.projector k *ᵥ u =
      -((M.H k - (M.E k : ℂ) • 1).hermitianPseudoInverse * kDerivX M.H k) *ᵥ u := by
  rw [kDerivX_def, kDerivX_def]
  exact fderiv_projector_mulVec_eq_neg_pseudoInverse M k (EuclideanSpace.single 0 1) hu_eig

/-- `∂_{k_y} P(k) u = -(H(k) - E(k) I)† ∂_{k_y} H(k) u` (`rmk:bc`). -/
theorem kDerivY_projector_mulVec_eq_neg_pseudoInverse [DecidableEq n]
    (k : EuclideanSpace ℝ (Fin 2)) {u : n → ℂ} (hu_eig : M.H k *ᵥ u = (M.E k : ℂ) • u) :
    kDerivY M.projector k *ᵥ u =
      -((M.H k - (M.E k : ℂ) • 1).hermitianPseudoInverse * kDerivY M.H k) *ᵥ u := by
  rw [kDerivY_def, kDerivY_def]
  exact fderiv_projector_mulVec_eq_neg_pseudoInverse M k (EuclideanSpace.single 1 1) hu_eig

private theorem im_I_mul_trace_commutator_eq_zero {P A B : Matrix n n ℂ}
    (hP : P.IsHermitian) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Complex.I * (P * (A * B - B * A)).trace).im = 0 := by
  have hconj : star (P * (A * B - B * A)).trace = -(P * (A * B - B * A)).trace := by
    have hct : (P * (A * B - B * A))ᴴ = (B * A - A * B) * P := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, hP.eq, hA.eq, hB.eq]
    calc star (P * (A * B - B * A)).trace = ((P * (A * B - B * A))ᴴ).trace := by
          simp [Matrix.trace, Matrix.diag, Matrix.conjTranspose_apply]
      _ = ((B * A - A * B) * P).trace := by rw [hct]
      _ = (P * (B * A - A * B)).trace := Matrix.trace_mul_comm _ P
      _ = -(P * (A * B - B * A)).trace := by rw [← Matrix.trace_neg]; congr 1; noncomm_ring
  have hre : (P * (A * B - B * A)).trace.re = 0 := by
    have h1 := congrArg Complex.re hconj
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h1; linarith
  simpa using hre

/-- Reality of the Berry curvature trace `i Tr(P [∂_{k_x} P, ∂_{k_y} P])` (`eq:bcurv`). -/
theorem berryCurvatureXY_im_eq_zero (k : EuclideanSpace ℝ (Fin 2)) :
    (Complex.I *
      (M.projector k *
        (kDerivX M.projector k * kDerivY M.projector k -
          kDerivY M.projector k * kDerivX M.projector k)).trace).im = 0 :=
  im_I_mul_trace_commutator_eq_zero (M.projector_isHermitian k)
    (kDerivX_projector_isHermitian M k) (kDerivY_projector_isHermitian M k)

/-- Reality of the reciprocal-coordinate Berry curvature trace (`eq:comp3`). -/
theorem berryCurvature12_im_eq_zero (k : EuclideanSpace ℝ (Fin 2)) :
    (Complex.I *
      (M.projector k *
        (kappaDeriv1 L M.projector k * kappaDeriv2 L M.projector k -
          kappaDeriv2 L M.projector k * kappaDeriv1 L M.projector k)).trace).im = 0 :=
  im_I_mul_trace_commutator_eq_zero (M.projector_isHermitian k)
    (kappaDeriv1_projector_isHermitian M k) (kappaDeriv2_projector_isHermitian M k)

private theorem trace_vecMulVec_mul {u : n → ℂ} (A : Matrix n n ℂ) :
    (Matrix.of (fun i j ↦ u i * star (u j)) * A).trace = star u ⬝ᵥ (A *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Local-frame formula for the Berry curvature (`rmk:bc`):
`Ω_{xy}(k) = Re(i ((∂_{k_x} P u)^* (∂_{k_y} P u) - (∂_{k_y} P u)^* (∂_{k_x} P u)))`. -/
theorem berryCurvatureXY_eq_localFrame (k : EuclideanSpace ℝ (Fin 2)) {u : n → ℂ}
    (hu_norm : star u ⬝ᵥ u = 1) (hu_eig : M.H k *ᵥ u = (M.E k : ℂ) • u) :
    berryCurvatureXY M k =
      (Complex.I *
        (star (kDerivX M.projector k *ᵥ u) ⬝ᵥ (kDerivY M.projector k *ᵥ u) -
          star (kDerivY M.projector k *ᵥ u) ⬝ᵥ (kDerivX M.projector k *ᵥ u))).re := by
  have htr : (M.projector k * (kDerivX M.projector k * kDerivY M.projector k -
      kDerivY M.projector k * kDerivX M.projector k)).trace =
      star (kDerivX M.projector k *ᵥ u) ⬝ᵥ (kDerivY M.projector k *ᵥ u) -
        star (kDerivY M.projector k *ᵥ u) ⬝ᵥ (kDerivX M.projector k *ᵥ u) := by
    rw [M.projector_eq_vecMulVec k hu_norm hu_eig, trace_vecMulVec_mul, Matrix.sub_mulVec,
      _root_.dotProduct_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hx : star (kDerivX M.projector k *ᵥ u) ⬝ᵥ (kDerivY M.projector k *ᵥ u) =
        star u ⬝ᵥ (kDerivX M.projector k *ᵥ (kDerivY M.projector k *ᵥ u)) := by
      rw [Matrix.star_mulVec, (kDerivX_projector_isHermitian M k).eq, ← Matrix.dotProduct_mulVec]
    have hy : star (kDerivY M.projector k *ᵥ u) ⬝ᵥ (kDerivX M.projector k *ᵥ u) =
        star u ⬝ᵥ (kDerivY M.projector k *ᵥ (kDerivX M.projector k *ᵥ u)) := by
      rw [Matrix.star_mulVec, (kDerivY_projector_isHermitian M k).eq, ← Matrix.dotProduct_mulVec]
    rw [hx, hy]
  rw [berryCurvatureXY_def, htr]

/-- Pseudoinverse formula for the Berry curvature (`rmk:bc`). -/
theorem berryCurvatureXY_eq_pseudoInverse [DecidableEq n] (k : EuclideanSpace ℝ (Fin 2))
    {u : n → ℂ} (hu_norm : star u ⬝ᵥ u = 1) (hu_eig : M.H k *ᵥ u = (M.E k : ℂ) • u) :
    berryCurvatureXY M k =
      (Complex.I *
        (star ((M.H k - (M.E k : ℂ) • 1).hermitianPseudoInverse *ᵥ (kDerivX M.H k *ᵥ u)) ⬝ᵥ
            ((M.H k - (M.E k : ℂ) • 1).hermitianPseudoInverse *ᵥ (kDerivY M.H k *ᵥ u)) -
          star ((M.H k - (M.E k : ℂ) • 1).hermitianPseudoInverse *ᵥ (kDerivY M.H k *ᵥ u)) ⬝ᵥ
            ((M.H k - (M.E k : ℂ) • 1).hermitianPseudoInverse *ᵥ (kDerivX M.H k *ᵥ u)))).re := by
  rw [berryCurvatureXY_eq_localFrame M k hu_norm hu_eig,
    kDerivX_projector_mulVec_eq_neg_pseudoInverse M k hu_eig,
    kDerivY_projector_mulVec_eq_neg_pseudoInverse M k hu_eig]
  simp only [Matrix.neg_mulVec, star_neg, dotProduct_neg, neg_dotProduct, neg_neg,
    Matrix.mulVec_mulVec]

end ParallelTransport1D

/-! ### 3. Berry Connection, Curvature Compatibility, and Pfaffian Integrability -/

section PfaffianIntegrability

variable {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)

private theorem hasDerivAt_dotProduct_line {f g : ℝ → n → ℂ} {f' g' : n → ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s ⬝ᵥ g s) (f' ⬝ᵥ g t + f t ⬝ᵥ g') t := by
  simpa [dotProduct, Finset.sum_add_distrib] using HasDerivAt.fun_sum fun i _ ↦
    (hasDerivAt_pi.mp hf i).mul (hasDerivAt_pi.mp hg i)

private theorem differentiableAt_dotProduct {f g : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    {k : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f k) (hg : DifferentiableAt ℝ g k) :
    DifferentiableAt ℝ (fun y ↦ star (f y) ⬝ᵥ g y) k := by
  have hsum : (fun y ↦ star (f y) ⬝ᵥ g y) = ∑ i : n, fun y ↦ star (f y i) * g y i := by
    ext y; simp [dotProduct]
  rw [hsum]
  exact DifferentiableAt.sum fun i _ ↦
    (((ContinuousLinearMap.proj (R := ℝ) i : (n → ℂ) →L[ℝ] ℂ).differentiableAt.comp k
      hf).star).mul ((ContinuousLinearMap.proj (R := ℝ) i :
      (n → ℂ) →L[ℝ] ℂ).differentiableAt.comp k hg)

private theorem fderiv_dotProduct_apply {f g : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    {k v : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f k) (hg : DifferentiableAt ℝ g k) :
    fderiv ℝ (fun y ↦ star (f y) ⬝ᵥ g y) k v =
      star (fderiv ℝ f k v) ⬝ᵥ g k + star (f k) ⬝ᵥ fderiv ℝ g k v := by
  have h1 := hasDerivAt_line (v := v) (differentiableAt_dotProduct hf hg)
  have h2 := hasDerivAt_dotProduct_line (hasDerivAt_line (v := v) hf).star
    (hasDerivAt_line (v := v) hg)
  simpa using h1.unique h2

private theorem dotProduct_star_fderiv_re_eq_zero {u : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    {k v : EuclideanSpace ℝ (Fin 2)} (hu_diff : DifferentiableAt ℝ u k)
    (hu_norm : ∀ᶠ y in 𝓝 k, star (u y) ⬝ᵥ u y = 1) :
    (star (u k) ⬝ᵥ fderiv ℝ u k v).re = 0 := by
  have hline : Tendsto (fun t : ℝ ↦ k + t • v) (𝓝 (0 : ℝ)) (𝓝 k) := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add k |>.continuousAt.tendsto
  have hu_der := hasDerivAt_line (v := v) hu_diff
  have hdot := hasDerivAt_dotProduct_line hu_der.star hu_der
  have hconst : (fun t : ℝ ↦ star (u (k + t • v)) ⬝ᵥ u (k + t • v)) =ᶠ[𝓝 (0 : ℝ)]
      fun _ ↦ (1 : ℂ) := hline.eventually hu_norm
  have hsum0 := (hdot.congr_of_eventuallyEq hconst.symm).unique
    (hasDerivAt_const (0 : ℝ) (1 : ℂ))
  simp only [zero_smul, add_zero] at hsum0
  have hconj : star (fderiv ℝ u k v) ⬝ᵥ u k = star (star (u k) ⬝ᵥ fderiv ℝ u k v) := by
    simp [dotProduct, mul_comm]
  rw [hconj] at hsum0
  have hre := congrArg Complex.re hsum0
  simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at hre
  linarith

/-- Reality of `i u^*(k) ∂_{k_x} u(k)` for a locally normalized frame (`eq:phybcon`). -/
theorem berryConnectionX_im_eq_zero {u : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    {k : EuclideanSpace ℝ (Fin 2)} (hu_diff : DifferentiableAt ℝ u k)
    (hu_norm : ∀ᶠ y in 𝓝 k, star (u y) ⬝ᵥ u y = 1) :
    (Complex.I * (star (u k) ⬝ᵥ kDerivX u k)).im = 0 := by
  rw [kDerivX_def]; simpa using dotProduct_star_fderiv_re_eq_zero hu_diff hu_norm

/-- Reality of `i u^*(k) ∂_{k_y} u(k)` for a locally normalized frame (`eq:phybcon`). -/
theorem berryConnectionY_im_eq_zero {u : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    {k : EuclideanSpace ℝ (Fin 2)} (hu_diff : DifferentiableAt ℝ u k)
    (hu_norm : ∀ᶠ y in 𝓝 k, star (u y) ⬝ᵥ u y = 1) :
    (Complex.I * (star (u k) ⬝ᵥ kDerivY u k)).im = 0 := by
  rw [kDerivY_def]; simpa using dotProduct_star_fderiv_re_eq_zero hu_diff hu_norm

/-- Real-cast equality `(A_x(k) : ℂ) = i u^*(k) ∂_{k_x} u(k)` (`eq:phybcon`). -/
theorem ofReal_berryConnectionX {u : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    {k : EuclideanSpace ℝ (Fin 2)} (hu_diff : DifferentiableAt ℝ u k)
    (hu_norm : ∀ᶠ y in 𝓝 k, star (u y) ⬝ᵥ u y = 1) :
    (berryConnectionX u k : ℂ) = Complex.I * (star (u k) ⬝ᵥ kDerivX u k) := by
  rw [berryConnectionX_def]
  exact Complex.ext rfl (berryConnectionX_im_eq_zero hu_diff hu_norm).symm

/-- Real-cast equality `(A_y(k) : ℂ) = i u^*(k) ∂_{k_y} u(k)` (`eq:phybcon`). -/
theorem ofReal_berryConnectionY {u : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    {k : EuclideanSpace ℝ (Fin 2)} (hu_diff : DifferentiableAt ℝ u k)
    (hu_norm : ∀ᶠ y in 𝓝 k, star (u y) ⬝ᵥ u y = 1) :
    (berryConnectionY u k : ℂ) = Complex.I * (star (u k) ⬝ᵥ kDerivY u k) := by
  rw [berryConnectionY_def]
  exact Complex.ext rfl (berryConnectionY_im_eq_zero hu_diff hu_norm).symm

/-- Any `C^1` Bloch frame on an open set `U` solves the Berry parallel-transport system with its
own Berry connection (`eq:odekn1`, `eq:phybcon`). -/
theorem hasBerryTransport_of_isBlochFrame {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U)
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_diff : ∀ k ∈ U, DifferentiableAt ℝ u k)
    (hu_frame : IsBlochFrame M u U) :
    HasBerryTransport M (berryConnection u) u U := by
  rw [hasBerryTransport_iff]; intro k hk
  have hu_frame' := (isBlochFrame_iff M u U).mp hu_frame
  have hnhds : U ∈ 𝓝 k := hU.mem_nhds hk
  have hu_norm_nhds : ∀ᶠ y in 𝓝 k, star (u y) ⬝ᵥ u y = 1 :=
    Filter.eventually_of_mem hnhds fun y hy ↦ (hu_frame' y hy).2
  have hu_proj_nhds : ∀ᶠ y in 𝓝 k, M.projector y *ᵥ u y = u y :=
    Filter.eventually_of_mem hnhds fun y hy ↦
      (M.mulVec_eq_smul_iff_projector_mulVec_eq y (u y)).mp (hu_frame' y hy).1
  have hP := M.projector_eq_vecMulVec k (hu_frame' k hk).2 (hu_frame' k hk).1
  have hdir : ∀ v : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ M.projector k v *ᵥ u k + M.projector k *ᵥ fderiv ℝ u k v = fderiv ℝ u k v := by
    intro v
    have hline : Tendsto (fun t : ℝ ↦ k + t • v) (𝓝 (0 : ℝ)) (𝓝 k) := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add k |>.continuousAt.tendsto
    have hP_der := hasDerivAt_projector_line M k v
    have hu_der := hasDerivAt_line (v := v) (hu_diff k hk)
    have hprod := hasDerivAt_mulVec_of_hasDerivAt hP_der hu_der
    simp only [zero_smul, add_zero] at hprod
    have heq : (fun t : ℝ ↦ M.projector (k + t • v) *ᵥ u (k + t • v)) =ᶠ[𝓝 (0 : ℝ)]
        fun t ↦ u (k + t • v) := hline.eventually hu_proj_nhds
    exact (hprod.congr_of_eventuallyEq heq.symm).unique hu_der
  have hPu : ∀ w : n → ℂ, M.projector k *ᵥ w = (star (u k) ⬝ᵥ w) • u k := fun w ↦ by
    ext i
    simp only [hP, Matrix.mulVec, Matrix.of_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
      Pi.star_apply]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  refine ⟨hu_diff k hk, ?_, ?_⟩
  · have h0 := hdir (EuclideanSpace.single 0 1)
    rw [← kDerivX_def u k, hPu] at h0
    have hdot : star (u k) ⬝ᵥ kDerivX u k = -Complex.I * (berryConnection u k 0 : ℂ) := by
      rw [berryConnection_apply_zero, ofReal_berryConnectionX (hu_diff k hk) hu_norm_nhds]
      calc star (u k) ⬝ᵥ kDerivX u k
          = -(Complex.I * Complex.I) * (star (u k) ⬝ᵥ kDerivX u k) := by
            rw [Complex.I_mul_I]; ring
        _ = _ := by ring
    rw [hdot] at h0
    rw [kDerivX_def M.projector k]
    symm
    rw [← h0]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_mul, mul_assoc,
      sub_eq_add_neg]
    rfl
  · have h1 := hdir (EuclideanSpace.single 1 1)
    rw [← kDerivY_def u k, hPu] at h1
    have hdot : star (u k) ⬝ᵥ kDerivY u k = -Complex.I * (berryConnection u k 1 : ℂ) := by
      rw [berryConnection_apply_one, ofReal_berryConnectionY (hu_diff k hk) hu_norm_nhds]
      calc star (u k) ⬝ᵥ kDerivY u k
          = -(Complex.I * Complex.I) * (star (u k) ⬝ᵥ kDerivY u k) := by
            rw [Complex.I_mul_I]; ring
        _ = _ := by ring
    rw [hdot] at h1
    rw [kDerivY_def M.projector k]
    symm
    rw [← h1]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_mul, mul_assoc,
      sub_eq_add_neg]
    rfl

private theorem kDerivX_kDerivY_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 2) → E} {k : EuclideanSpace ℝ (Fin 2)} (hf : ContDiffAt ℝ 2 f k) :
    kDerivX (kDerivY f) k = kDerivY (kDerivX f) k := by
  have hsymm := (hf.isSymmSndFDerivAt (by norm_num)).eq (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 1 1)
  have hdiff_fd : DifferentiableAt ℝ (fderiv ℝ f) k :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hstep : ∀ v w : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fun x ↦ fderiv ℝ f x w) k v = fderiv ℝ (fderiv ℝ f) k v w := fun v w ↦ by
    have hder : HasFDerivAt (fun x ↦ fderiv ℝ f x w)
        ((ContinuousLinearMap.apply ℝ E w).comp (fderiv ℝ (fderiv ℝ f) k)) k :=
      (ContinuousLinearMap.apply ℝ E w).hasFDerivAt.comp k hdiff_fd.hasFDerivAt
    rw [hder.fderiv]; rfl
  have hY : kDerivY f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single 1 1) :=
    funext fun x ↦ kDerivY_def f x
  have hX : kDerivX f = fun x ↦ fderiv ℝ f x (EuclideanSpace.single 0 1) :=
    funext fun x ↦ kDerivX_def f x
  rw [kDerivX_def, hY, hstep, kDerivY_def, hX, hstep, hsymm]

private theorem fderiv_re_I_dotProduct_apply {f g : EuclideanSpace ℝ (Fin 2) → n → ℂ}
    {k v : EuclideanSpace ℝ (Fin 2)} (hf : DifferentiableAt ℝ f k) (hg : DifferentiableAt ℝ g k) :
    fderiv ℝ (fun y ↦ (Complex.I * (star (f y) ⬝ᵥ g y)).re) k v =
      (Complex.I * (star (fderiv ℝ f k v) ⬝ᵥ g k + star (f k) ⬝ᵥ fderiv ℝ g k v)).re := by
  have hdot := differentiableAt_dotProduct hf hg
  have hmul := (Complex.I • ContinuousLinearMap.id ℝ ℂ).hasFDerivAt.comp k hdot.hasFDerivAt
  have hre : HasFDerivAt (fun y ↦ (Complex.I * (star (f y) ⬝ᵥ g y)).re)
      (Complex.reCLM.comp ((Complex.I • ContinuousLinearMap.id ℝ ℂ).comp
        (fderiv ℝ (fun y ↦ star (f y) ⬝ᵥ g y) k))) k :=
    Complex.reCLM.hasFDerivAt.comp k hmul
  rw [hre.fderiv]
  simp [ContinuousLinearMap.comp_apply, fderiv_dotProduct_apply hf hg]

/-- Compatibility condition (`eq:comp2`): for any `C^2` local Bloch frame `u` on an open set `U`,
`curl2D (berryConnection u) k = berryCurvatureXY M k` at every `k ∈ U`. -/
theorem berryCurvatureXY_eq_curl2D_berryConnection {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsOpen U) {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_cd : ContDiffOn ℝ 2 u U)
    (hu_frame : IsBlochFrame M u U) {k : EuclideanSpace ℝ (Fin 2)} (hk : k ∈ U) :
    curl2D (berryConnection u) k = berryCurvatureXY M k := by
  have hu_frame' := (isBlochFrame_iff M u U).mp hu_frame
  have hu_diff : ∀ y ∈ U, DifferentiableAt ℝ u y := fun y hy ↦
    (hu_cd.contDiffAt (hU.mem_nhds hy)).differentiableAt (by norm_num)
  have hbt := (hasBerryTransport_iff M (berryConnection u) u U).mp
    (hasBerryTransport_of_isBlochFrame M hU hu_diff hu_frame) k hk
  have hu_norm_nhds : ∀ᶠ y in 𝓝 k, star (u y) ⬝ᵥ u y = 1 :=
    Filter.eventually_of_mem (hU.mem_nhds hk) fun y hy ↦ (hu_frame' y hy).2
  have hu_cd_k : ContDiffAt ℝ 2 u k := hu_cd.contDiffAt (hU.mem_nhds hk)
  have hPx_eq : kDerivX M.projector k *ᵥ u k =
      kDerivX u k + (Complex.I * (berryConnectionX u k : ℂ)) • u k := by
    have h := hbt.2.1; rw [berryConnection_apply_zero] at h; rw [h, sub_add_cancel]
  have hPy_eq : kDerivY M.projector k *ᵥ u k =
      kDerivY u k + (Complex.I * (berryConnectionY u k : ℂ)) • u k := by
    have h := hbt.2.2; rw [berryConnection_apply_one] at h; rw [h, sub_add_cancel]
  have hux_dot' : star (u k) ⬝ᵥ kDerivX u k = -Complex.I * (berryConnectionX u k : ℂ) := by
    rw [ofReal_berryConnectionX (hu_diff k hk) hu_norm_nhds]
    calc star (u k) ⬝ᵥ kDerivX u k
        = -(Complex.I * Complex.I) * (star (u k) ⬝ᵥ kDerivX u k) := by
          rw [Complex.I_mul_I]; ring
      _ = _ := by ring
  have huy_dot' : star (u k) ⬝ᵥ kDerivY u k = -Complex.I * (berryConnectionY u k : ℂ) := by
    rw [ofReal_berryConnectionY (hu_diff k hk) hu_norm_nhds]
    calc star (u k) ⬝ᵥ kDerivY u k
        = -(Complex.I * Complex.I) * (star (u k) ⬝ᵥ kDerivY u k) := by
          rw [Complex.I_mul_I]; ring
      _ = _ := by ring
  have hux_dot : star (kDerivX u k) ⬝ᵥ u k = Complex.I * (berryConnectionX u k : ℂ) := by
    calc star (kDerivX u k) ⬝ᵥ u k = star (star (u k) ⬝ᵥ kDerivX u k) := by
          simp [dotProduct, mul_comm]
      _ = star (-Complex.I * (berryConnectionX u k : ℂ)) := by rw [hux_dot']
      _ = Complex.I * (berryConnectionX u k : ℂ) := by simp
  have huy_dot : star (kDerivY u k) ⬝ᵥ u k = Complex.I * (berryConnectionY u k : ℂ) := by
    calc star (kDerivY u k) ⬝ᵥ u k = star (star (u k) ⬝ᵥ kDerivY u k) := by
          simp [dotProduct, mul_comm]
      _ = star (-Complex.I * (berryConnectionY u k : ℂ)) := by rw [huy_dot']
      _ = Complex.I * (berryConnectionY u k : ℂ) := by simp
  have hcross : star (kDerivX M.projector k *ᵥ u k) ⬝ᵥ (kDerivY M.projector k *ᵥ u k) -
      star (kDerivY M.projector k *ᵥ u k) ⬝ᵥ (kDerivX M.projector k *ᵥ u k) =
      star (kDerivX u k) ⬝ᵥ kDerivY u k - star (kDerivY u k) ⬝ᵥ kDerivX u k := by
    rw [hPx_eq, hPy_eq]
    simp only [star_add, dotProduct_add, add_dotProduct, star_smul, smul_dotProduct,
      dotProduct_smul, (hu_frame' k hk).2, hux_dot, huy_dot, hux_dot', huy_dot', star_mul',
      Complex.star_def, Complex.conj_I, Complex.conj_ofReal, smul_eq_mul]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination 0 * hI
  have hkX_diff : DifferentiableAt ℝ (kDerivX u) k := by
    have heq : kDerivX u = fun x ↦ fderiv ℝ u x (EuclideanSpace.single 0 1) :=
      funext fun x ↦ kDerivX_def u x
    rw [heq]
    exact ((hu_cd_k.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const _)
  have hkY_diff : DifferentiableAt ℝ (kDerivY u) k := by
    have heq : kDerivY u = fun x ↦ fderiv ℝ u x (EuclideanSpace.single 1 1) :=
      funext fun x ↦ kDerivY_def u x
    rw [heq]
    exact ((hu_cd_k.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).clm_apply
      (differentiableAt_const _)
  have h1 : kDerivX (fun x ↦ berryConnection u x 1) k =
      (Complex.I * (star (kDerivX u k) ⬝ᵥ kDerivY u k +
        star (u k) ⬝ᵥ kDerivX (kDerivY u) k)).re := by
    have heq : (fun x ↦ berryConnection u x 1) =
        fun x ↦ (Complex.I * (star (u x) ⬝ᵥ kDerivY u x)).re := by
      ext x; exact (berryConnection_apply_one u x).trans (berryConnectionY_def u x)
    rw [heq, kDerivX_def, fderiv_re_I_dotProduct_apply (hu_diff k hk) hkY_diff,
      ← kDerivX_def u k, ← kDerivX_def (kDerivY u) k]
  have h2 : kDerivY (fun x ↦ berryConnection u x 0) k =
      (Complex.I * (star (kDerivY u k) ⬝ᵥ kDerivX u k +
        star (u k) ⬝ᵥ kDerivY (kDerivX u) k)).re := by
    have heq : (fun x ↦ berryConnection u x 0) =
        fun x ↦ (Complex.I * (star (u x) ⬝ᵥ kDerivX u x)).re := by
      ext x; exact (berryConnection_apply_zero u x).trans (berryConnectionX_def u x)
    rw [heq, kDerivY_def, fderiv_re_I_dotProduct_apply (hu_diff k hk) hkX_diff,
      ← kDerivY_def u k, ← kDerivY_def (kDerivX u) k]
  rw [curl2D_def, h1, h2, kDerivX_kDerivY_comm hu_cd_k,
    berryCurvatureXY_eq_localFrame M k (hu_frame' k hk).2 (hu_frame' k hk).1, hcross]
  simp only [← Complex.sub_re, ← mul_sub]
  congr 2; ring

/-- Equivalence between Cartesian (`eq:odekn1`) and reciprocal-coordinate (`eq:odekk`)
Berry parallel-transport systems. -/
theorem hasBerryTransport_iff_kappa (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (U : Set (EuclideanSpace ℝ (Fin 2))) :
    HasBerryTransport M A u U ↔
      HasBerryTransportKappa M (fun k ↦ ⟪L.b₁, A k⟫) (fun k ↦ ⟪L.b₂, A k⟫) u U := by
  have hsingle : ∀ i : Fin 2, ∀ v : EuclideanSpace ℝ (Fin 2),
      v i = (L.a₁ i / (2 * Real.pi)) * ⟪L.b₁, v⟫ + (L.a₂ i / (2 * Real.pi)) * ⟪L.b₂, v⟫ := by
    intro i v
    have hke := L.kEquiv.apply_symm_apply (EuclideanSpace.single i (1 : ℝ))
    rw [L.kEquiv_symm_apply, L.kEquiv_apply] at hke
    have he : EuclideanSpace.single i (1 : ℝ) =
        (L.a₁ i / (2 * Real.pi)) • L.b₁ + (L.a₂ i / (2 * Real.pi)) • L.b₂ := by
      have ha₁ : ⟪L.a₁, EuclideanSpace.single i (1 : ℝ)⟫ = L.a₁ i := by
        simp [PiLp.inner_apply]
      have ha₂ : ⟪L.a₂, EuclideanSpace.single i (1 : ℝ)⟫ = L.a₂ i := by
        simp [PiLp.inner_apply]
      simpa [ha₁, ha₂] using hke.symm
    have hvi : v i = ⟪EuclideanSpace.single i (1 : ℝ), v⟫ := by simp [PiLp.inner_apply]
    rw [hvi, he, inner_add_left, inner_smul_left, inner_smul_left]
    simp
  have hAb : ∀ v (w : EuclideanSpace ℝ (Fin 2)),
      ⟪v, w⟫ = v 0 * w 0 + v 1 * w 1 := fun v w ↦ by
    simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  rw [hasBerryTransport_iff, hasBerryTransportKappa_iff]
  constructor
  · intro h k hk
    obtain ⟨hdiff, hx, hy⟩ := h k hk
    refine ⟨hdiff, ?_, ?_⟩
    · rw [kappaDeriv1_eq_kDeriv, kappaDeriv1_eq_kDeriv, hx, hy, hAb L.b₁ (A k)]
      ext i
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
      ring
    · rw [kappaDeriv2_eq_kDeriv, kappaDeriv2_eq_kDeriv, hx, hy, hAb L.b₂ (A k)]
      ext i
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
      ring
  · intro h k hk
    obtain ⟨hdiff, h1, h2⟩ := h k hk
    refine ⟨hdiff, ?_, ?_⟩
    · rw [kDerivX_eq_kappaDeriv L u k, kDerivX_eq_kappaDeriv L M.projector k, h1, h2,
        hsingle 0 (A k)]
      ext i
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
      ring
    · rw [kDerivY_eq_kappaDeriv L u k, kDerivY_eq_kappaDeriv L M.projector k, h1, h2,
        hsingle 1 (A k)]
      ext i
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Complex.real_smul, Complex.ofReal_add, Complex.ofReal_mul]
      ring

/-- Any `C^1` solution to `HasBerryTransport M A u U` on a connected open set `U` starting as
an eigenvector at `k₀ ∈ U` remains an eigenvector with constant norm throughout `U` (`eq:para`). -/
theorem eigenvector_and_norm_preserved_of_hasBerryTransport
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) (hU_conn : IsPreconnected U)
    {k₀ : EuclideanSpace ℝ (Fin 2)} (hk₀ : k₀ ∈ U)
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hA : ContinuousOn A U)
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} (hu_diff : ∀ k ∈ U, DifferentiableAt ℝ u k)
    (hbt : HasBerryTransport M A u U) (hu₀ : M.H k₀ *ᵥ u k₀ = (M.E k₀ : ℂ) • u k₀) :
    ∀ k ∈ U, M.H k *ᵥ u k = (M.E k : ℂ) • u k ∧ star (u k) ⬝ᵥ u k = star (u k₀) ⬝ᵥ u k₀ := by
  classical
  have hbt' := (hasBerryTransport_iff M A u U).mp hbt
  have hseg : ∀ {p x y : EuclideanSpace ℝ (Fin 2)} {r : ℝ},
      Metric.ball p r ⊆ U → x ∈ Metric.ball p r → y ∈ Metric.ball p r →
      M.projector x *ᵥ u x = u x →
      M.projector y *ᵥ u y = u y ∧ star (u y) ⬝ᵥ u y = star (u x) ⬝ᵥ u x := by
    intro p x y r hball hx_ball hy_ball hx_proj
    let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ x + t • (y - x)
    let I : Set ℝ := Set.Icc 0 1
    have hγ_mem : ∀ t ∈ I, γ t ∈ Metric.ball p r := fun t ht ↦ by
      have hconv := (convex_ball p r).segment_subset hx_ball hy_ball
      have hseg_pt : (1 - t) • x + t • y ∈ segment ℝ x y :=
        ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, by ring, rfl⟩
      have hsub : γ t = (1 - t) • x + t • y := by simp only [γ]; module
      exact hsub ▸ hconv hseg_pt
    have hγ_U : ∀ t ∈ I, γ t ∈ U := fun t ht ↦ hball (hγ_mem t ht)
    have hγ_cont : Continuous γ := by fun_prop
    let dir := y - x
    let Q : ℝ → Matrix n n ℂ := fun t ↦
      -fderiv ℝ M.projector (γ t) dir - (Complex.I * (⟪A (γ t), dir⟫ : ℂ)) • 1
    have hQ_cont : ContinuousOn Q I := by
      have hP_cd : ContDiff ℝ 1 M.projector :=
        (M.projector_analyticOnNhd.contDiff (n := 1)).of_le le_rfl
      have hP_fd : Continuous (fun z ↦ fderiv ℝ M.projector z dir) :=
        (hP_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hP_cont : ContinuousOn (fun t ↦ -fderiv ℝ M.projector (γ t) dir) I :=
        (hP_fd.comp hγ_cont).neg.continuousOn
      have hA_cont : ContinuousOn
          (fun t ↦ (Complex.I * (⟪A (γ t), dir⟫ : ℂ)) • (1 : Matrix n n ℂ)) I := by
        have hAγ : ContinuousOn (fun t ↦ A (γ t)) I := hA.comp hγ_cont.continuousOn hγ_U
        have hsc : ContinuousOn (fun t ↦ Complex.I * (⟪A (γ t), dir⟫ : ℂ)) I :=
          (Complex.continuous_ofReal.comp_continuousOn
            (ContinuousOn.inner hAγ continuousOn_const)).const_mul Complex.I
        exact hsc.smul continuousOn_const
      exact hP_cont.sub hA_cont
    have hu_der : ∀ t ∈ I, HasDerivAt (fun s ↦ u (γ s))
        (fderiv ℝ M.projector (γ t) dir *ᵥ u (γ t) -
          (Complex.I * (⟪A (γ t), dir⟫ : ℂ)) • u (γ t)) t := by
      intro t ht
      have hline : HasDerivAt γ dir t := by
        simpa [γ] using ((hasDerivAt_id t).smul_const dir).const_add x
      have h1 : HasDerivAt (fun s ↦ u (γ s)) (fderiv ℝ u (γ t) dir) t :=
        (hu_diff (γ t) (hγ_U t ht)).hasFDerivAt.comp_hasDerivAt t hline
      have hdir_dec :
          dir = dir 0 • EuclideanSpace.single 0 1 + dir 1 • EuclideanSpace.single 1 1 := by
        ext i; fin_cases i <;> simp [dir]
      have hP_dec : ∀ i j : n, fderiv ℝ M.projector (γ t) dir i j =
          (dir 0 : ℂ) * kDerivX M.projector (γ t) i j +
            (dir 1 : ℂ) * kDerivY M.projector (γ t) i j := fun i j ↦ by
        conv_lhs => rw [hdir_dec]
        rw [map_add, map_smul, map_smul, kDerivX_def, kDerivY_def]
        change (dir 0 : ℝ) • fderiv ℝ M.projector (γ t) (EuclideanSpace.single 0 1) i j +
            (dir 1 : ℝ) • fderiv ℝ M.projector (γ t) (EuclideanSpace.single 1 1) i j = _
        simp only [Complex.real_smul]
        rfl
      have hu_dec : fderiv ℝ u (γ t) dir =
          (dir 0 : ℂ) • kDerivX u (γ t) + (dir 1 : ℂ) • kDerivY u (γ t) := by
        conv_lhs => rw [hdir_dec]
        rw [map_add, map_smul, map_smul, kDerivX_def, kDerivY_def]
        ext i; simp [Complex.real_smul]
      have hA_dec : (⟪A (γ t), dir⟫ : ℂ) =
          (dir 0 : ℂ) * (A (γ t) 0 : ℂ) + (dir 1 : ℂ) * (A (γ t) 1 : ℂ) := by
        simp [PiLp.inner_apply, Fin.sum_univ_two]
      obtain ⟨_, hx, hy⟩ := hbt' (γ t) (hγ_U t ht)
      rw [hu_dec, hx, hy] at h1
      convert h1 using 2
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
        dotProduct, hP_dec, hA_dec, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    let y_fun : ℝ → n → ℂ := fun t ↦ u (γ t) - M.projector (γ t) *ᵥ u (γ t)
    have hy_der : ∀ t ∈ I, HasDerivAt y_fun (Q t *ᵥ y_fun t) t := by
      intro t ht
      have hline : HasDerivAt γ dir t := by
        simpa [γ] using ((hasDerivAt_id t).smul_const dir).const_add x
      have hP_der :=
        ((M.projector_analyticOnNhd (γ t) trivial).differentiableAt.hasFDerivAt).comp_hasDerivAt
          t hline
      have hPu_der : HasDerivAt (fun s ↦ M.projector (γ s) *ᵥ u (γ s))
          (fderiv ℝ M.projector (γ t) dir *ᵥ u (γ t) +
            M.projector (γ t) *ᵥ (fderiv ℝ M.projector (γ t) dir *ᵥ u (γ t) -
              (Complex.I * (⟪A (γ t), dir⟫ : ℂ)) • u (γ t))) t :=
        hasDerivAt_mulVec_of_hasDerivAt hP_der (hu_der t ht)
      have hy1 : HasDerivAt y_fun
          ((fderiv ℝ M.projector (γ t) dir *ᵥ u (γ t) -
            (Complex.I * (⟪A (γ t), dir⟫ : ℂ)) • u (γ t)) -
          (fderiv ℝ M.projector (γ t) dir *ᵥ u (γ t) +
            M.projector (γ t) *ᵥ (fderiv ℝ M.projector (γ t) dir *ᵥ u (γ t) -
              (Complex.I * (⟪A (γ t), dir⟫ : ℂ)) • u (γ t)))) t :=
        (hu_der t ht).sub hPu_der
      have hid := fderiv_projector_mul_add_mul M (γ t) dir
      have hDP_i : ∀ i : n,
          (∑ x : n, ∑ x₁ : n, fderiv ℝ M.projector (γ t) dir i x *
            M.projector (γ t) x x₁ * u (γ t) x₁) =
          (∑ x : n, fderiv ℝ M.projector (γ t) dir i x * u (γ t) x) -
          (∑ x : n, ∑ x₁ : n, M.projector (γ t) i x *
            (fderiv ℝ M.projector (γ t) dir x x₁ * u (γ t) x₁)) := fun i ↦ by
        have hDP : ∀ a b : n,
            (∑ x : n, fderiv ℝ M.projector (γ t) dir a x * M.projector (γ t) x b) =
            fderiv ℝ M.projector (γ t) dir a b -
              ∑ x : n, M.projector (γ t) a x * fderiv ℝ M.projector (γ t) dir x b := fun a b ↦ by
          have := congrFun (congrFun hid a) b
          simp only [Matrix.add_apply, Matrix.mul_apply] at this
          exact eq_sub_of_add_eq' this
        calc (∑ x : n, ∑ x₁ : n, fderiv ℝ M.projector (γ t) dir i x *
                M.projector (γ t) x x₁ * u (γ t) x₁)
            = ∑ x₁ : n, (∑ x : n, fderiv ℝ M.projector (γ t) dir i x *
                M.projector (γ t) x x₁) * u (γ t) x₁ := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
              rw [Finset.sum_mul]
          _ = ∑ x₁ : n, (fderiv ℝ M.projector (γ t) dir i x₁ -
                ∑ x : n, M.projector (γ t) i x * fderiv ℝ M.projector (γ t) dir x x₁) *
                u (γ t) x₁ := by
              refine Finset.sum_congr rfl fun x₁ _ ↦ by rw [hDP i x₁]
          _ = _ := by
              simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ by ring
      have hQ_apply : ∀ i j : n, Q t i j =
          -fderiv ℝ M.projector (γ t) dir i j -
            if i = j then Complex.I * (⟪A (γ t), dir⟫ : ℂ) else 0 := fun i j ↦ by
        change -fderiv ℝ M.projector (γ t) dir i j -
            ((Complex.I * (⟪A (γ t), dir⟫ : ℂ)) • (1 : Matrix n n ℂ)) i j = _
        by_cases hij : i = j <;> simp [hij]
      have hite : ∀ i : n,
          (∑ x : n, ∑ x₁ : n, if i = x then
            Complex.I * (⟪A (γ t), dir⟫ : ℂ) * M.projector (γ t) x x₁ * u (γ t) x₁ else 0) =
          ∑ x₁ : n, Complex.I * (⟪A (γ t), dir⟫ : ℂ) *
            M.projector (γ t) i x₁ * u (γ t) x₁ := fun i ↦ by
        rw [Finset.sum_comm]; simp [Finset.sum_ite_eq]
      have hQ_eq : Q t *ᵥ y_fun t =
          (fderiv ℝ M.projector (γ t) dir *ᵥ u (γ t) -
            (Complex.I * (⟪A (γ t), dir⟫ : ℂ)) • u (γ t)) -
          (fderiv ℝ M.projector (γ t) dir *ᵥ u (γ t) +
            M.projector (γ t) *ᵥ (fderiv ℝ M.projector (γ t) dir *ᵥ u (γ t) -
              (Complex.I * (⟪A (γ t), dir⟫ : ℂ)) • u (γ t))) := by
        ext i
        simp only [y_fun, Matrix.mulVec, dotProduct, hQ_apply, Pi.sub_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, sub_mul, neg_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
          Finset.sum_neg_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_sub,
          Finset.mul_sum, ← mul_assoc]
        rw [hDP_i i, hite i]
        ring
      exact hQ_eq ▸ hy1
    have hy0 : y_fun 0 = 0 := by simp [y_fun, γ, hx_proj]
    have hy_zero : Set.EqOn y_fun 0 I := ODE.eqOn_of_hasDerivAt_linearODE (convex_Icc 0 1)
      ⟨le_rfl, zero_le_one⟩ hQ_cont hy0 hy_der
      (fun t _ ↦ by
        change HasDerivAt (fun _ : ℝ ↦ (0 : n → ℂ)) (Q t *ᵥ (0 : n → ℂ)) t
        rw [Matrix.mulVec_zero]
        exact hasDerivAt_const t (0 : n → ℂ))
    have hproj_all : ∀ t ∈ I, M.projector (γ t) *ᵥ u (γ t) = u (γ t) := fun t ht ↦ by
      have hyt := hy_zero ht
      simp only [y_fun, Pi.zero_apply, sub_eq_zero] at hyt
      exact hyt.symm
    have hnorm_der : ∀ t ∈ I, HasDerivAt (fun s ↦ star (u (γ s)) ⬝ᵥ u (γ s)) 0 t := fun t ht ↦ by
      have hdot := hasDerivAt_dotProduct_line (hu_der t ht).star (hu_der t ht)
      have hP_dot : star (u (γ t)) ⬝ᵥ (fderiv ℝ M.projector (γ t) dir *ᵥ u (γ t)) = 0 :=
        Matrix.dotProduct_star_mulVec_deriv_eq_zero (M.projector_isHermitian (γ t))
          (projector_mul_fderiv_mul_projector M (γ t) dir) (hproj_all t ht)
      have hP_dot' : star (fderiv ℝ M.projector (γ t) dir *ᵥ u (γ t)) ⬝ᵥ u (γ t) = 0 := by
        have h1 := congrArg star hP_dot
        simpa [dotProduct, mul_comm] using h1
      have h0 : star (fderiv ℝ M.projector (γ t) dir *ᵥ u (γ t) -
            (Complex.I * (⟪A (γ t), dir⟫ : ℂ)) • u (γ t)) ⬝ᵥ u (γ t) +
          star (u (γ t)) ⬝ᵥ (fderiv ℝ M.projector (γ t) dir *ᵥ u (γ t) -
            (Complex.I * (⟪A (γ t), dir⟫ : ℂ)) • u (γ t)) = 0 := by
        simp only [star_sub, sub_dotProduct, dotProduct_sub, hP_dot', hP_dot, star_smul,
          smul_dotProduct, dotProduct_smul, star_mul', Complex.star_def, Complex.conj_I,
          Complex.conj_ofReal, smul_eq_mul]
        ring
      rwa [h0] at hdot
    have hconst : star (u (γ 1)) ⬝ᵥ u (γ 1) = star (u (γ 0)) ⬝ᵥ u (γ 0) :=
      (convex_Icc (0 : ℝ) 1).is_const_of_fderivWithin_eq_zero
        (fun t ht ↦ (hnorm_der t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          have hdt := hnorm_der t ht
          rw [fderivWithin_eq_fderiv (uniqueDiffOn_Icc zero_lt_one t ht) hdt.differentiableAt]
          ext; simp [hdt.deriv])
        ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
    exact ⟨by simpa [γ] using hproj_all 1 ⟨zero_le_one, le_rfl⟩, by simpa [γ] using hconst⟩
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {k ∈ U | M.projector k *ᵥ u k = u k ∧ star (u k) ⬝ᵥ u k = star (u k₀) ⬝ᵥ u k₀}
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]; intro c hc
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU c hc.1
    refine ⟨r, hr, fun k hk ↦ ⟨hball hk, ?_⟩⟩
    obtain ⟨hp, hn⟩ := hseg hball (Metric.mem_ball_self hr) hk hc.2.1
    exact ⟨hp, hn.trans hc.2.2⟩
  have hUS_open : IsOpen (U \ S) := by
    rw [Metric.isOpen_iff]; intro c hc
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU c hc.1
    refine ⟨r, hr, fun k hk ↦ ⟨hball hk, fun hkS ↦ hc.2 ⟨hc.1, ?_⟩⟩⟩
    obtain ⟨hp, hn⟩ := hseg hball hk (Metric.mem_ball_self hr) hkS.2.1
    exact ⟨hp, hn.trans hkS.2.2⟩
  have hk₀_S : k₀ ∈ U ∩ S := ⟨hk₀, hk₀, (M.mulVec_eq_smul_iff_projector_mulVec_eq k₀ _).mp hu₀, rfl⟩
  have hsub : U ⊆ S := by
    intro k hk
    have hdisj : Disjoint S (U \ S) :=
      Set.disjoint_iff_inter_eq_empty.mpr (Set.ext fun z ↦ ⟨fun ⟨h1, _, h2⟩ ↦ h2 h1, False.elim⟩)
    have hunion : U ⊆ S ∪ (U \ S) := fun z hz ↦ by
      by_cases h : z ∈ S <;> [exact Or.inl h; exact Or.inr ⟨hz, h⟩]
    rcases hU_conn.subset_or_subset hS_open hUS_open hdisj hunion with h | h
    · exact h hk
    · exfalso; exact (h hk₀_S.1).2 hk₀_S.2
  intro k hk
  obtain ⟨_, hp, hn⟩ := hsub hk
  exact ⟨(M.mulVec_eq_smul_iff_projector_mulVec_eq k (u k)).mpr hp, hn⟩

/-- If `u` solves `HasBerryTransport M A u U` and is a normalized eigenvector at `k ∈ U`, then
its Berry connection agrees with `A` at `k` (`eq:phybcon`). -/
theorem berryConnection_eq_of_hasBerryTransport
    {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u : EuclideanSpace ℝ (Fin 2) → n → ℂ} {U : Set (EuclideanSpace ℝ (Fin 2))}
    (hbt : HasBerryTransport M A u U) {k : EuclideanSpace ℝ (Fin 2)} (hk : k ∈ U)
    (hu_eig : M.H k *ᵥ u k = (M.E k : ℂ) • u k) (hu_norm : star (u k) ⬝ᵥ u k = 1) :
    berryConnection u k = A k := by
  obtain ⟨_, hx, hy⟩ := (hasBerryTransport_iff M A u U).mp hbt k hk
  have hu_proj := (M.mulVec_eq_smul_iff_projector_mulVec_eq k (u k)).mp hu_eig
  have hPx0 := dotProduct_star_kDerivX_projector_eq_zero M k hu_proj
  have hPy0 := dotProduct_star_kDerivY_projector_eq_zero M k hu_proj
  ext i; fin_cases i <;> dsimp
  · rw [berryConnection_apply_zero, berryConnectionX_def, hx, dotProduct_sub, dotProduct_smul,
      hPx0, hu_norm, smul_eq_mul, mul_one, zero_sub, mul_neg, ← mul_assoc, Complex.I_mul_I]
    simp
  · rw [berryConnection_apply_one, berryConnectionY_def, hy, dotProduct_sub, dotProduct_smul,
      hPy0, hu_norm, smul_eq_mul, mul_one, zero_sub, mul_neg, ← mul_assoc, Complex.I_mul_I]
    simp

end PfaffianIntegrability

end Papers.arxiv_2502_08641

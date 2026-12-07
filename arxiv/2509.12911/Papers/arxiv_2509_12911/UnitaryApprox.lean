module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauritz van Luijk, Alexander Stottmeister,
   Henrik Wilming, "Uniqueness of purifications is equivalent to Haag duality", arXiv:2509.12911
   (v1), https://arxiv.org/abs/2509.12911v1, DOI: https://doi.org/10.1103/d7nm-gx37. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import TauCeti.Analysis.InnerProductSpace.PartialIsometry

import PaperLib.Analysis.VonNeumannAlgebra.CyclicSeparating
import Papers.arxiv_2509_12911.IsometryApprox
import Papers.arxiv_2509_12911.PartialIsometryOrder
import TauCeti.Analysis.InnerProductSpace.InvariantSubspace

/-!
# Weak-Operator Unitary Approximation of Partial Isometries in von Neumann Algebras

Formalization of the unitary approximation lemma in Section 3 of van Luijk, Stottmeister, and
Wilming (`arXiv:2509.12911v1`):

> If $M \subseteq \mathcal{B}(\mathcal{H})$ is a von Neumann algebra and $v \in M$ is a partial
> isometry mapping a unit vector $\Psi \in \mathcal{H}$ to a unit vector $\Phi = v \Psi$, then for
> every $\varepsilon > 0$ there exists a unitary $u \in \mathcal{U}(M)$ such that
> $|\langle \Psi, u \Phi \rangle| \ge 1 - \varepsilon$.

## Main declarations

* `Papers.arxiv_2509_12911.wot_approx_partialIsometry_by_unitary`
-/

public section

open Filter Topology
open scoped InnerProductSpace InnerProduct ComplexOrder

namespace Papers.arxiv_2509_12911

section UnitaryApprox

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Weak-operator unitary approximation of partial isometries**: for any von Neumann algebra `M`
on `H`, any partial isometry `v ∈ M`, any unit vectors `Ψ, Φ : H` with `v Ψ = Φ`, and any `ε > 0`,
there exists a unitary `u ∈ M` such that `1 - ε ≤ ‖⟪Ψ, u Φ⟫‖`. -/
theorem wot_approx_partialIsometry_by_unitary
    {M : VonNeumannAlgebra H} {v : H →L[ℂ] H} (hvM : v ∈ M) (hv : v.IsPartialIsometry)
    {Ψ Φ : H} (hΨ : ‖Ψ‖ = 1) (hΦ : ‖Φ‖ = 1) (hvΨ : v Ψ = Φ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : unitary M, 1 - ε ≤ ‖⟪Ψ, (u : H →L[ℂ] H) Φ⟫_ℂ‖ := by
  have hproj_orth_add : ∀ (K : Submodule ℂ H) [CompleteSpace K] (x : H),
      K.starProjection x + Kᗮ.starProjection x = x := by
    intro K _ x
    obtain ⟨u, hu, v', hv', rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) x
    have hu1 : K.starProjection u = u := Submodule.starProjection_eq_self_iff.mpr hu
    have hu2 : Kᗮ.starProjection u = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff _).mpr ((Submodule.le_orthogonal_orthogonal K) hu)
    have hv1 : K.starProjection v' = 0 := (Submodule.starProjection_apply_eq_zero_iff _).mpr hv'
    have hv2 : Kᗮ.starProjection v' = v' := Submodule.starProjection_eq_self_iff.mpr hv'
    simp [map_add, hu1, hu2, hv1, hv2]
  let w : H →L[ℂ] H := star v
  have hwM : w ∈ M := star_mem hvM
  have hw_pi : w.IsPartialIsometry :=
    ContinuousLinearMap.isPartialIsometry_adjoint_iff.mpr hv
  have hw_starMul : w * star w * w = w := by
    rw [ContinuousLinearMap.isPartialIsometry_iff_starMul, TauCeti.isPartialIsometry_iff] at hw_pi
    exact hw_pi
  have hwΦ : w Φ = Ψ := by
    have h1 : v.kerᗮ.starProjection Ψ = Ψ := by
      have hdecomp := hproj_orth_add v.kerᗮ Ψ
      have horth_norm : ‖v.kerᗮ.starProjection Ψ‖ = ‖Ψ‖ := by
        rw [← hv.norm_map (Submodule.starProjection_apply_mem v.kerᗮ Ψ)]
        have hv_eq : v (v.kerᗮ.starProjection Ψ) = v Ψ :=
          congrArg (fun L : H →L[ℂ] H ↦ L Ψ) v.comp_starProjection_orthogonal_ker
        rw [hv_eq, hvΨ, hΦ, hΨ]
      have hpyth : ‖v.kerᗮ.starProjection Ψ‖ ^ 2 + ‖v.kerᗮᗮ.starProjection Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
        have hinner0 : ⟪v.kerᗮ.starProjection Ψ, v.kerᗮᗮ.starProjection Ψ⟫_ℂ = 0 :=
          Submodule.inner_right_of_mem_orthogonal
            (Submodule.starProjection_apply_mem v.kerᗮ Ψ)
            (Submodule.starProjection_apply_mem v.kerᗮᗮ Ψ)
        have hinner0' : ⟪v.kerᗮᗮ.starProjection Ψ, v.kerᗮ.starProjection Ψ⟫_ℂ = 0 :=
          inner_eq_zero_symm.mp hinner0
        have hsq : (‖Ψ‖ ^ 2 : ℂ) =
            (‖v.kerᗮ.starProjection Ψ‖ ^ 2 : ℂ) + (‖v.kerᗮᗮ.starProjection Ψ‖ ^ 2 : ℂ) := by
          calc (‖Ψ‖ ^ 2 : ℂ) = ⟪Ψ, Ψ⟫_ℂ := (inner_self_eq_norm_sq_to_K Ψ).symm
            _ = ⟪v.kerᗮ.starProjection Ψ + v.kerᗮᗮ.starProjection Ψ,
                  v.kerᗮ.starProjection Ψ + v.kerᗮᗮ.starProjection Ψ⟫_ℂ := by
                rw [hdecomp]
            _ = ⟪v.kerᗮ.starProjection Ψ, v.kerᗮ.starProjection Ψ⟫_ℂ +
                  ⟪v.kerᗮᗮ.starProjection Ψ, v.kerᗮᗮ.starProjection Ψ⟫_ℂ := by
                rw [inner_add_left, inner_add_right, inner_add_right, hinner0, hinner0']
                ring
            _ = (‖v.kerᗮ.starProjection Ψ‖ ^ 2 : ℂ) + (‖v.kerᗮᗮ.starProjection Ψ‖ ^ 2 : ℂ) := by
                rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]; rfl
        exact_mod_cast hsq.symm
      have hperp0 : v.kerᗮᗮ.starProjection Ψ = 0 := by
        have hsq0 : ‖v.kerᗮᗮ.starProjection Ψ‖ ^ 2 = 0 := by
          rw [horth_norm] at hpyth; linarith
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      rw [hperp0, add_zero] at hdecomp
      exact hdecomp
    have hadj : w Φ = v.kerᗮ.starProjection Ψ := by
      rw [← hvΨ]
      dsimp [w]
      rw [ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.comp_apply,
        hv.adjoint_comp_self_eq_starProjection]
    rw [hadj, h1]
  let e : H →L[ℂ] H := 1 - star w * w
  let f : H →L[ℂ] H := 1 - w * star w
  have heM : e ∈ M := sub_mem (one_mem M) (mul_mem (star_mem hwM) hwM)
  have hfM : f ∈ M := sub_mem (one_mem M) (mul_mem hwM (star_mem hwM))
  have he_sa : star e = e := by dsimp [e]; rw [star_sub, star_one, star_mul, star_star]
  have hf_sa : star f = f := by dsimp [f]; rw [star_sub, star_one, star_mul, star_star]
  have he_idem : e * e = e := by
    dsimp [e]
    calc (1 - star w * w) * (1 - star w * w)
        = 1 - star w * w - star w * w + star w * (w * star w * w) := by
            simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]; abel
      _ = 1 - star w * w := by rw [hw_starMul]; abel
  have hf_idem : f * f = f := by
    have hstar_w_pi : (star w) * star (star w) * star w = star w := by
      have := congrArg star hw_starMul; simpa [star_mul, mul_assoc] using this
    dsimp [f]
    calc (1 - w * star w) * (1 - w * star w)
        = 1 - w * star w - w * star w + w * (star w * star (star w) * star w) := by
            rw [star_star]; simp only [sub_mul, mul_sub, one_mul, mul_one, mul_assoc]; abel
      _ = 1 - w * star w := by rw [hstar_w_pi]; abel
  have hw_e : w * e = 0 := by
    dsimp [e]; rw [mul_sub, mul_one, ← mul_assoc, hw_starMul, sub_self]
  have hf_w : f * w = 0 := by
    dsimp [f]; rw [sub_mul, one_mul, hw_starMul, sub_self]
  obtain ⟨w₀, hw₀M, hw₀_pi, he_w₀, hf_w₀, hw₀_max⟩ :=
    exists_maximal_partialIsometry_between he_sa he_idem hf_sa hf_idem
  let e₁ : H →L[ℂ] H := e - star w₀ * w₀
  let f₁ : H →L[ℂ] H := f - w₀ * star w₀
  have he1M : e₁ ∈ M := sub_mem heM (mul_mem (star_mem hw₀M) hw₀M)
  have hf1M : f₁ ∈ M := sub_mem hfM (mul_mem hw₀M (star_mem hw₀M))
  have he1_sa : star e₁ = e₁ := by dsimp [e₁]; rw [star_sub, he_sa, star_mul, star_star]
  have hf1_sa : star f₁ = f₁ := by dsimp [f₁]; rw [star_sub, hf_sa, star_mul, star_star]
  have he1_idem : e₁ * e₁ = e₁ := by
    have hp0_e : (star w₀ * w₀) * e = star w₀ * w₀ := by
      have := congrArg star he_w₀; simpa [star_mul, he_sa] using this
    have hp0_idem : (star w₀ * w₀) * (star w₀ * w₀) = star w₀ * w₀ := by
      calc star w₀ * w₀ * (star w₀ * w₀) = star w₀ * (w₀ * star w₀ * w₀) := by simp only [mul_assoc]
        _ = star w₀ * w₀ := by rw [hw₀_pi]
    dsimp [e₁]
    calc (e - star w₀ * w₀) * (e - star w₀ * w₀)
        = e * e - e * (star w₀ * w₀) - (star w₀ * w₀) * e + (star w₀ * w₀) * (star w₀ * w₀) := by
            simp only [sub_mul, mul_sub]; abel
      _ = e - star w₀ * w₀ := by rw [he_idem, he_w₀, hp0_e, hp0_idem]; abel
  have hf1_idem : f₁ * f₁ = f₁ := by
    have hq0_f : (w₀ * star w₀) * f = w₀ * star w₀ := by
      have := congrArg star hf_w₀; simpa [star_mul, hf_sa] using this
    have hq0_idem : (w₀ * star w₀) * (w₀ * star w₀) = w₀ * star w₀ := by
      calc w₀ * star w₀ * (w₀ * star w₀) = (w₀ * star w₀ * w₀) * star w₀ := by simp only [mul_assoc]
        _ = w₀ * star w₀ := by rw [hw₀_pi]
    dsimp [f₁]
    calc (f - w₀ * star w₀) * (f - w₀ * star w₀)
        = f * f - f * (w₀ * star w₀) - (w₀ * star w₀) * f + (w₀ * star w₀) * (w₀ * star w₀) := by
            simp only [sub_mul, mul_sub]; abel
      _ = f - w₀ * star w₀ := by rw [hf_idem, hf_w₀, hq0_f, hq0_idem]; abel
  -- Maximality of `w₀` forces `f₁ * a * e₁ = 0` for every `a ∈ M`.
  have hf1_M_e1 : ∀ a ∈ M, f₁ * a * e₁ = 0 := by
    intro a haM
    let b : H →L[ℂ] H := f₁ * a * e₁
    have hbM : b ∈ M := mul_mem (mul_mem hf1M haM) he1M
    let y : H →L[ℂ] H := b.polarFactor
    have hyM : y ∈ M := M.polarFactor_mem hbM
    have hy_pi : y * star y * y = y :=
      TauCeti.isPartialIsometry_iff.mp
        (ContinuousLinearMap.isPartialIsometry_iff_starMul.mp
          (ContinuousLinearMap.isPartialIsometry_polarFactor b))
    have he1_y : e₁ * (star y * y) = star y * y := by
      have hy_proj : star y * y = b.kerᗮ.starProjection := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
        exact b.adjoint_polarFactor_comp_polarFactor
      ext ξ
      rw [mul_apply_eq_comp, hy_proj]
      set u : H := b.kerᗮ.starProjection ξ
      have hu_orth : u ∈ b.kerᗮ := Submodule.starProjection_apply_mem b.kerᗮ ξ
      have hdiff_ker : u - e₁ u ∈ b.ker := by
        rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
        have hb_diff : b (u - e₁ u) = (b * (1 - e₁)) u := by simp [b, sub_apply]
        have hb_e1 : b * (1 - e₁) = 0 := by
          dsimp [b]; rw [mul_sub, mul_one, mul_assoc (f₁ * a), he1_idem, sub_self]
        rw [hb_diff, hb_e1, zero_apply]
      have h_inner0 : ⟪u, u - e₁ u⟫_ℂ = 0 :=
        inner_eq_zero_symm.mp (hu_orth (u - e₁ u) hdiff_ker)
      have hnorm0 : ‖u - e₁ u‖ ^ 2 = 0 := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
        have h1e_sa : star (1 - e₁) = 1 - e₁ := by rw [star_sub, star_one, he1_sa]
        have h1e_idem : (1 - e₁) * (1 - e₁) = 1 - e₁ := by
          calc (1 - e₁) * (1 - e₁)
              = 1 - e₁ - e₁ + e₁ * e₁ := by
                  simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
            _ = 1 - e₁ := by rw [he1_idem]; abel
        have hu_eq : u - e₁ u = (1 - e₁) u := by simp [sub_apply]
        rw [hu_eq, ← ContinuousLinearMap.adjoint_inner_right,
          ← ContinuousLinearMap.star_eq_adjoint, h1e_sa,
          ← mul_apply_eq_comp, h1e_idem, ← hu_eq, h_inner0, map_zero]
      have hzero : u - e₁ u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
      exact (sub_eq_zero.mp hzero).symm
    have hf1_y : f₁ * (y * star y) = y * star y := by
      have hy_proj : y * star y = b.range.topologicalClosure.starProjection := by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def]
        exact b.polarFactor_comp_adjoint_polarFactor
      ext ξ
      rw [mul_apply_eq_comp, hy_proj]
      have hmem : b.range.topologicalClosure.starProjection ξ ∈ b.range.topologicalClosure :=
        Submodule.starProjection_apply_mem _ ξ
      have hle : b.range.topologicalClosure ≤ LinearMap.ker (1 - f₁ : H →ₗ[ℂ] H) := by
        refine Submodule.topologicalClosure_minimal _ ?_ (1 - f₁).isClosed_ker
        rintro _ ⟨v', rfl⟩
        rw [LinearMap.mem_ker, LinearMap.sub_apply]
        change (1 : H →L[ℂ] H) (b v') - f₁ (b v') = 0
        rw [one_apply_eq_self, sub_eq_zero]
        have hf1_b : f₁ * b = b := by
          dsimp [b]; rw [← mul_assoc, ← mul_assoc, hf1_idem]
        rw [← mul_apply_eq_comp, hf1_b]
      have hker := hle hmem
      rw [LinearMap.mem_ker, LinearMap.sub_apply] at hker
      change (1 : H →L[ℂ] H) (b.range.topologicalClosure.starProjection ξ) -
        f₁ (b.range.topologicalClosure.starProjection ξ) = 0 at hker
      rw [one_apply_eq_self, sub_eq_zero] at hker
      exact hker.symm
    have hy0 : y = 0 := hw₀_max y hyM hy_pi he1_y hf1_y
    calc b = y.comp b.modulus := b.polarFactor_comp_modulus.symm
      _ = 0 := by rw [hy0, ContinuousLinearMap.zero_comp]
  -- Construct the central carrier projection `z` of `M * e₁`.
  let K_e : Submodule ℂ H := (⨆ a ∈ M, (a * e₁).range).topologicalClosure
  have hKe_closed : IsClosed (K_e : Set H) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K_e := hKe_closed.completeSpace_coe
  let z : H →L[ℂ] H := K_e.starProjection
  have hz_sa : star z = z := by
    ext x
    refine ext_inner_left ℂ fun w ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    obtain ⟨u₁, hu₁, v₁, hv₁, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K_e) w
    obtain ⟨u₂, hu₂, v₂, hv₂, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K_e) x
    have hp1 : z (u₁ + v₁) = u₁ := by
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr hu₁,
        (Submodule.starProjection_apply_eq_zero_iff K_e).mpr hv₁, add_zero]
    have hp2 : z (u₂ + v₂) = u₂ := by
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr hu₂,
        (Submodule.starProjection_apply_eq_zero_iff K_e).mpr hv₂, add_zero]
    rw [hp1, hp2, inner_add_left, inner_add_right,
      inner_eq_zero_symm.mp (hv₁ u₂ hu₂), hv₂ u₁ hu₁, add_zero]
  have hz_idem : z * z = z := ContinuousLinearMap.ext fun x ↦ by
    rw [mul_apply_eq_comp]
    exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem K_e x)
  have hzM : z ∈ M := by
    rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    intro y' hy'
    have hred : K_e.IsReducing y' := by
      have hinv : K_e ∈ Module.End.invtSubmodule (y' : Module.End ℂ H) := by
        rw [Module.End.mem_invtSubmodule_iff_map_le, Submodule.map_le_iff_le_comap]
        refine Submodule.topologicalClosure_minimal _ ?_ (hKe_closed.preimage y'.continuous)
        refine iSup₂_le fun a ha ↦ ?_
        rintro _ ⟨u, rfl⟩
        refine Submodule.le_topologicalClosure _
          (Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ha ⟨y' u, ?_⟩))
        have hc : Commute y' (a * e₁) :=
          (VonNeumannAlgebra.mem_commutant_iff.mp hy' _ (mul_mem ha he1M)).symm
        change (a * e₁) (y' u) = y' ((a * e₁) u)
        rw [← mul_apply_eq_comp, ← hc.eq, mul_apply_eq_comp]
      have hinv_adj : K_e ∈ Module.End.invtSubmodule (y'† : Module.End ℂ H) := by
        rw [Module.End.mem_invtSubmodule_iff_map_le, Submodule.map_le_iff_le_comap]
        refine Submodule.topologicalClosure_minimal _ ?_ (hKe_closed.preimage (y'†).continuous)
        refine iSup₂_le fun a ha ↦ ?_
        rintro _ ⟨u, rfl⟩
        refine Submodule.le_topologicalClosure _
          (Submodule.mem_iSup_of_mem a (Submodule.mem_iSup_of_mem ha ⟨(y'†) u, ?_⟩))
        have hc : Commute (y'†) (a * e₁) := by
          rw [Commute, SemiconjBy, ← ContinuousLinearMap.star_eq_adjoint]
          exact (VonNeumannAlgebra.mem_commutant_iff.mp (star_mem hy') _ (mul_mem ha he1M)).symm
        change (a * e₁) ((y'†) u) = (y'†) ((a * e₁) u)
        rw [← mul_apply_eq_comp, ← hc.eq, mul_apply_eq_comp]
      exact ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨hinv, hinv_adj⟩
    exact ((Submodule.isReducing_coe_iff_commute_starProjection.mp hred).eq).symm
  have hzM' : z ∈ M.commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro b hb
    have hred : K_e.IsReducing b := by
      have hinv : K_e ∈ Module.End.invtSubmodule (b : Module.End ℂ H) := by
        rw [Module.End.mem_invtSubmodule_iff_map_le, Submodule.map_le_iff_le_comap]
        refine Submodule.topologicalClosure_minimal _ ?_ (hKe_closed.preimage b.continuous)
        refine iSup₂_le fun a ha ↦ ?_
        rintro _ ⟨u, rfl⟩
        refine Submodule.le_topologicalClosure _
          (Submodule.mem_iSup_of_mem (b * a) (Submodule.mem_iSup_of_mem (mul_mem hb ha) ⟨u, ?_⟩))
        change (b * a * e₁) u = b ((a * e₁) u)
        simp only [mul_assoc, mul_apply_eq_comp]
      have hinv_adj : K_e ∈ Module.End.invtSubmodule (b† : Module.End ℂ H) := by
        rw [Module.End.mem_invtSubmodule_iff_map_le, Submodule.map_le_iff_le_comap]
        refine Submodule.topologicalClosure_minimal _ ?_ (hKe_closed.preimage (b†).continuous)
        refine iSup₂_le fun a ha ↦ ?_
        rintro _ ⟨u, rfl⟩
        refine Submodule.le_topologicalClosure _
          (Submodule.mem_iSup_of_mem (star b * a)
            (Submodule.mem_iSup_of_mem (mul_mem (star_mem hb) ha) ⟨u, ?_⟩))
        change (star b * a * e₁) u = (b†) ((a * e₁) u)
        rw [← ContinuousLinearMap.star_eq_adjoint]
        simp only [mul_assoc, mul_apply_eq_comp]
      exact ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨hinv, hinv_adj⟩
    exact ((Submodule.isReducing_coe_iff_commute_starProjection.mp hred).eq).symm
  have hz_comm : ∀ x ∈ M, z * x = x * z := fun x hx ↦
    (VonNeumannAlgebra.mem_commutant_iff.mp hzM' x hx).symm
  have hz_e1 : z * e₁ = e₁ := by
    ext ξ
    have hmem : e₁ ξ ∈ K_e :=
      Submodule.le_topologicalClosure _
        (Submodule.mem_iSup_of_mem 1 (Submodule.mem_iSup_of_mem (one_mem M) ⟨ξ, by simp⟩))
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  have hz_f1 : z * f₁ = 0 := by
    ext ξ
    have horth : f₁ ξ ∈ K_eᗮ := by
      rw [Submodule.mem_orthogonal]
      intro w hw
      have hclosed : IsClosed {y : H | ⟪y, f₁ ξ⟫_ℂ = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      have hle : K_e ≤
          { carrier := {y : H | ⟪y, f₁ ξ⟫_ℂ = 0}
            add_mem' := fun {x y} hx hy ↦ by
              change ⟪x + y, f₁ ξ⟫_ℂ = 0
              rw [inner_add_left, hx, hy, add_zero]
            zero_mem' := by simp
            smul_mem' := fun c {x} hx ↦ by
              change ⟪c • x, f₁ ξ⟫_ℂ = 0
              rw [inner_smul_left, hx, mul_zero] } := by
        refine Submodule.topologicalClosure_minimal _ ?_ hclosed
        refine iSup₂_le fun a ha ↦ ?_
        rintro _ ⟨u, rfl⟩
        change ⟪(a * e₁) u, f₁ ξ⟫_ℂ = 0
        have h0 : e₁ * star a * f₁ = 0 := by
          have := congrArg star (hf1_M_e1 a ha)
          simpa [star_mul, he1_sa, hf1_sa, mul_assoc] using this
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          star_mul, he1_sa, ← mul_apply_eq_comp, h0, zero_apply, inner_zero_right]
      exact hle hw
    exact (Submodule.starProjection_apply_eq_zero_iff K_e).mpr horth
  -- Split `w' := w + w₀` into two isometries on `z H` and `(1 - z) H` and approximate by unitaries.
  let w' : H →L[ℂ] H := w + w₀
  have hw'M : w' ∈ M := add_mem hwM hw₀M
  have hw_w0_star : w * star w₀ = 0 := by
    calc w * star w₀ = w * ((e * (star w₀ * w₀)) * star w₀) := by
          have h1 : (star w₀ * w₀) * star w₀ = star w₀ := by
            have := congrArg star hw₀_pi; simpa [star_mul, mul_assoc] using this
          rw [he_w₀, h1]
      _ = (w * e) * ((star w₀ * w₀) * star w₀) := by simp only [mul_assoc]
      _ = 0 := by rw [hw_e, zero_mul]
  have hw0_w_star : w₀ * star w = 0 := by
    have := congrArg star hw_w0_star; simpa [star_mul, star_star] using this
  have hstar_w_w0 : star w * w₀ = 0 := by
    calc star w * w₀ = star w * (f * (w₀ * star w₀) * w₀) := by rw [hf_w₀, hw₀_pi]
      _ = (star w * f) * (w₀ * star w₀ * w₀) := by simp only [mul_assoc]
      _ = 0 := by
          have h1 : star w * f = 0 := by
            have := congrArg star hf_w; simpa [star_mul, hf_sa] using this
          rw [h1, zero_mul]
  have hstar_w0_w : star w₀ * w = 0 := by
    have := congrArg star hstar_w_w0; simpa [star_mul, star_star] using this
  have hstar_w'_w' : star w' * w' = 1 - e₁ := by
    dsimp [w', e₁, e]
    rw [star_add]
    calc (star w + star w₀) * (w + w₀)
        = star w * w + star w * w₀ + star w₀ * w + star w₀ * w₀ := by
            simp only [add_mul, mul_add]; abel
      _ = 1 - (1 - star w * w - star w₀ * w₀) := by rw [hstar_w_w0, hstar_w0_w]; abel
  have hw'_star_w' : w' * star w' = 1 - f₁ := by
    dsimp [w', f₁, f]
    rw [star_add]
    calc (w + w₀) * (star w + star w₀)
        = w * star w + w * star w₀ + w₀ * star w + w₀ * star w₀ := by
            simp only [add_mul, mul_add]; abel
      _ = 1 - (1 - w * star w - w₀ * star w₀) := by rw [hw_w0_star, hw0_w_star]; abel
  let s₁ : H →L[ℂ] H := z * w' + (1 - z)
  let s₂ : H →L[ℂ] H := (1 - z) * w' + z
  have hs1M : s₁ ∈ M := add_mem (mul_mem hzM hw'M) (sub_mem (one_mem M) hzM)
  have hs2M : s₂ ∈ M := add_mem (mul_mem (sub_mem (one_mem M) hzM) hw'M) hzM
  have hs1_star_iso : star (star s₁) * star s₁ = 1 := by
    rw [star_star]
    dsimp [s₁]
    rw [star_add, star_mul, star_sub, star_one, hz_sa]
    calc (z * w' + (1 - z)) * (star w' * z + (1 - z))
        = z * (w' * star w') * z + z * w' * (1 - z) + (1 - z) * star w' * z +
          (1 - z) * (1 - z) := by
            simp only [add_mul, mul_add, mul_assoc]; abel
      _ = z * (1 - f₁) * z + 0 + 0 + (1 - z) := by
          have h1 : z * w' * (1 - z) = 0 := by
            rw [hz_comm w' hw'M, mul_assoc, mul_sub, mul_one, hz_idem, sub_self, mul_zero]
          have h2 : (1 - z) * star w' * z = 0 := by
            rw [mul_assoc (1 - z), ← hz_comm (star w') (star_mem hw'M), ← mul_assoc (1 - z),
              sub_mul, one_mul, hz_idem, sub_self, zero_mul]
          have h3 : (1 - z) * (1 - z) = 1 - z := by
            calc (1 - z) * (1 - z)
                = 1 - z - z + z * z := by
                    simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
              _ = 1 - z := by rw [hz_idem]; abel
          rw [hw'_star_w', h1, h2, h3]
      _ = 1 := by
          calc z * (1 - f₁) * z + 0 + 0 + (1 - z)
              = (z - z * f₁) * z + (1 - z) := by
                  simp only [mul_sub, mul_one]; abel
            _ = z * z + (1 - z) := by rw [hz_f1, sub_zero]
            _ = 1 := by rw [hz_idem]; abel
  have hs2_iso : star s₂ * s₂ = 1 := by
    dsimp [s₂]
    rw [star_add, star_mul, star_sub, star_one, hz_sa]
    calc (star w' * (1 - z) + z) * ((1 - z) * w' + z)
        = star w' * ((1 - z) * (1 - z)) * w' + star w' * (1 - z) * z +
          z * (1 - z) * w' + z * z := by
            simp only [add_mul, mul_add, mul_assoc]; abel
      _ = (1 - z) * (1 - e₁) + z := by
          have h1z : (1 - z) * (1 - z) = 1 - z := by
            calc (1 - z) * (1 - z)
                = 1 - z - z + z * z := by
                    simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
              _ = 1 - z := by rw [hz_idem]; abel
          have h1 : star w' * ((1 - z) * (1 - z)) * w' = (1 - z) * (star w' * w') := by
            have hcomm1z : star w' * (1 - z) = (1 - z) * star w' := by
              rw [mul_sub, mul_one, sub_mul, one_mul, hz_comm (star w') (star_mem hw'M)]
            rw [h1z, hcomm1z, mul_assoc]
          have h2 : star w' * (1 - z) * z = 0 := by
            rw [mul_assoc (star w'), sub_mul, one_mul, hz_idem, sub_self, mul_zero]
          have h3 : z * (1 - z) * w' = 0 := by
            rw [mul_sub, mul_one, hz_idem, sub_self, zero_mul]
          rw [h1, hstar_w'_w', h2, h3, hz_idem]; abel
      _ = 1 := by
          calc (1 - z) * (1 - e₁) + z
              = 1 - z - e₁ + z * e₁ + z := by
                  simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
            _ = 1 := by rw [hz_e1]; abel
  obtain ⟨u₁', hu₁'⟩ := exists_unitary_norm_sub_apply_lt_of_isometry
    (star_mem hs1M) hs1_star_iso (z Ψ) (by positivity : 0 < ε / 4)
  obtain ⟨u₂, hu₂⟩ := exists_unitary_norm_sub_apply_lt_of_isometry
    hs2M hs2_iso ((1 - z) Φ) (by positivity : 0 < ε / 4)
  let u₁ : unitary M := star u₁'
  let U₁ : H →L[ℂ] H := (u₁ : M.toStarSubalgebra)
  let U₂ : H →L[ℂ] H := (u₂ : M.toStarSubalgebra)
  let U : H →L[ℂ] H := z * U₁ + (1 - z) * U₂
  have hU1M : U₁ ∈ M := (u₁ : M.toStarSubalgebra).2
  have hU2M : U₂ ∈ M := (u₂ : M.toStarSubalgebra).2
  have hUM : U ∈ M := add_mem (mul_mem hzM hU1M) (mul_mem (sub_mem (one_mem M) hzM) hU2M)
  have hU1_star_U1 : star U₁ * U₁ = 1 := congrArg Subtype.val (Unitary.coe_star_mul_self u₁)
  have hU1_U1_star : U₁ * star U₁ = 1 := congrArg Subtype.val (Unitary.coe_mul_star_self u₁)
  have hU2_star_U2 : star U₂ * U₂ = 1 := congrArg Subtype.val (Unitary.coe_star_mul_self u₂)
  have hU2_U2_star : U₂ * star U₂ = 1 := congrArg Subtype.val (Unitary.coe_mul_star_self u₂)
  have hU_star_U : star U * U = 1 := by
    dsimp [U]
    rw [star_add, star_mul, star_mul, star_sub, star_one, hz_sa]
    calc (star U₁ * z + star U₂ * (1 - z)) * (z * U₁ + (1 - z) * U₂)
        = star U₁ * (z * z) * U₁ + star U₁ * (z * (1 - z)) * U₂ +
          star U₂ * ((1 - z) * z) * U₁ + star U₂ * ((1 - z) * (1 - z)) * U₂ := by
            simp only [add_mul, mul_add, mul_assoc]; abel
      _ = 1 := by
          have hz12 : z * (1 - z) = 0 := by rw [mul_sub, mul_one, hz_idem, sub_self]
          have hz21 : (1 - z) * z = 0 := by rw [sub_mul, one_mul, hz_idem, sub_self]
          have hz22 : (1 - z) * (1 - z) = 1 - z := by
            calc (1 - z) * (1 - z)
                = 1 - z - z + z * z := by
                    simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
              _ = 1 - z := by rw [hz_idem]; abel
          have hcomm_U2 : star U₂ * (1 - z) = (1 - z) * star U₂ := by
            rw [mul_sub, mul_one, sub_mul, one_mul, hz_comm (star U₂) (star_mem hU2M)]
          rw [hz_idem, hz12, hz21, hz22, mul_zero, zero_mul, mul_zero, zero_mul,
            ← hz_comm (star U₁) (star_mem hU1M), mul_assoc z, hU1_star_U1, mul_one,
            hcomm_U2, mul_assoc (1 - z), hU2_star_U2, mul_one]
          abel
  have hU_U_star : U * star U = 1 := by
    dsimp [U]
    rw [star_add, star_mul, star_mul, star_sub, star_one, hz_sa]
    calc (z * U₁ + (1 - z) * U₂) * (star U₁ * z + star U₂ * (1 - z))
        = z * (U₁ * star U₁) * z + z * U₁ * star U₂ * (1 - z) +
          (1 - z) * U₂ * star U₁ * z + (1 - z) * U₂ * star U₂ * (1 - z) := by
            simp only [add_mul, mul_add, mul_assoc]; abel
      _ = 1 := by
          have h12 : z * U₁ * star U₂ * (1 - z) = 0 := by
            rw [mul_assoc z, hz_comm _ (mul_mem hU1M (star_mem hU2M)),
              mul_assoc _ z, mul_sub, mul_one, hz_idem, sub_self, mul_zero]
          have h21 : (1 - z) * U₂ * star U₁ * z = 0 := by
            rw [mul_assoc (1 - z), mul_assoc (1 - z), ← hz_comm _ (mul_mem hU2M (star_mem hU1M)),
              ← mul_assoc (1 - z) z, sub_mul, one_mul, hz_idem, sub_self, zero_mul]
          have hz22 : (1 - z) * (1 - z) = 1 - z := by
            calc (1 - z) * (1 - z)
                = 1 - z - z + z * z := by
                    simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
              _ = 1 - z := by rw [hz_idem]; abel
          rw [hU1_U1_star, mul_one, hz_idem, h12, h21,
            mul_assoc (1 - z) U₂, hU2_U2_star, mul_one, hz22]
          abel
  -- Verify `‖U Φ - Ψ‖ < ε / 2` using `w' Φ = Ψ` and `e₁ Φ = 0`.
  have heΦ : e Φ = 0 := by
    dsimp [e]
    rw [sub_apply, one_apply_eq_self, mul_apply_eq_comp, hwΦ]
    have hstar_w_Ψ : (star w) Ψ = Φ := by dsimp [w]; rw [star_star, hvΨ]
    rw [hstar_w_Ψ, sub_self]
  have hw0Φ : w₀ Φ = 0 := by
    have h1 : w₀ * e = w₀ := by
      calc w₀ * e = (w₀ * star w₀ * w₀) * e := by rw [hw₀_pi]
        _ = w₀ * ((star w₀ * w₀) * e) := by simp only [mul_assoc]
        _ = w₀ * (star w₀ * w₀) := by
            have hp0_e : (star w₀ * w₀) * e = star w₀ * w₀ := by
              have := congrArg star he_w₀; simpa [star_mul, he_sa] using this
            rw [hp0_e]
        _ = w₀ := by rw [← mul_assoc, hw₀_pi]
    rw [← h1, mul_apply_eq_comp, heΦ, map_zero]
  have he1Φ : e₁ Φ = 0 := by
    dsimp [e₁]
    rw [sub_apply, heΦ, mul_apply_eq_comp, hw0Φ, map_zero, sub_zero]
  have hw'Φ : w' Φ = Ψ := by dsimp [w']; rw [add_apply, hwΦ, hw0Φ, add_zero]
  have hs1_zΦ : s₁ (z Φ) = z Ψ := by
    have hop : s₁ * z = z * w' := by
      dsimp [s₁]
      rw [add_mul, mul_assoc z, ← hz_comm w' hw'M, ← mul_assoc z, hz_idem,
        sub_mul, one_mul, hz_idem, sub_self, add_zero]
    rw [← mul_apply_eq_comp s₁ z Φ, hop, mul_apply_eq_comp, hw'Φ]
  have hs2_1zΦ : s₂ ((1 - z) Φ) = (1 - z) Ψ := by
    have h1z_idem : (1 - z) * (1 - z) = 1 - z := by
      calc (1 - z) * (1 - z)
          = 1 - z - z + z * z := by
              simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
        _ = 1 - z := by rw [hz_idem]; abel
    have h1z_comm : (1 - z) * w' = w' * (1 - z) := by
      rw [sub_mul, mul_sub, one_mul, mul_one, hz_comm w' hw'M]
    have hop : s₂ * (1 - z) = (1 - z) * w' := by
      dsimp [s₂]
      rw [add_mul, mul_assoc (1 - z), ← h1z_comm, ← mul_assoc (1 - z), h1z_idem,
        mul_sub, mul_one, hz_idem, sub_self, add_zero]
    rw [← mul_apply_eq_comp s₂ (1 - z) Φ, hop, mul_apply_eq_comp, hw'Φ]
  have hstar_s1_zΨ : (star s₁) (z Ψ) = z Φ := by
    rw [← hs1_zΦ, ← mul_apply_eq_comp]
    have hmul : star s₁ * s₁ = z * (1 - e₁) + (1 - z) := by
      dsimp [s₁]
      rw [star_add, star_mul, star_sub, star_one, hz_sa]
      calc (star w' * z + (1 - z)) * (z * w' + (1 - z))
          = star w' * (z * z) * w' + star w' * (z * (1 - z)) + (1 - z) * (z * w') +
            (1 - z) * (1 - z) := by
              simp only [add_mul, mul_add, mul_assoc]; abel
        _ = z * (1 - e₁) + (1 - z) := by
            have hz12 : z * (1 - z) = 0 := by rw [mul_sub, mul_one, hz_idem, sub_self]
            have hz21 : (1 - z) * z = 0 := by rw [sub_mul, one_mul, hz_idem, sub_self]
            have hz22 : (1 - z) * (1 - z) = 1 - z := by
              calc (1 - z) * (1 - z)
                  = 1 - z - z + z * z := by
                      simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
                _ = 1 - z := by rw [hz_idem]; abel
            rw [hz_idem, hz12, mul_zero, ← mul_assoc (1 - z), hz21, zero_mul, hz22,
              ← hz_comm (star w') (star_mem hw'M), mul_assoc z, hstar_w'_w']
            abel
    rw [hmul, add_apply, mul_apply_eq_comp, sub_apply, one_apply_eq_self,
      ← mul_apply_eq_comp, ← hz_comm e₁ he1M, mul_apply_eq_comp,
      he1Φ, map_zero, sub_zero, ← mul_apply_eq_comp, hz_idem,
      ← mul_apply_eq_comp, sub_mul, one_mul, hz_idem, sub_self, zero_apply, add_zero]
  have hnorm1 : ‖U₁ (z Φ) - z Ψ‖ < ε / 4 := by
    set δ₁ : H := (z Φ) - ((u₁' : M.toStarSubalgebra) : H →L[ℂ] H) (z Ψ)
    have hiso : ‖U₁ δ₁‖ = ‖δ₁‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
        ← mul_apply_eq_comp, hU1_star_U1, one_apply_eq_self]
    have hmap : U₁ δ₁ = U₁ (z Φ) - z Ψ := by
      have hu1'_eq : ((u₁' : M.toStarSubalgebra) : H →L[ℂ] H) = star U₁ := by
        dsimp [U₁, u₁]; rw [star_star]
      dsimp [δ₁]
      rw [map_sub, hu1'_eq, ← mul_apply_eq_comp U₁ (star U₁) (z Ψ), hU1_U1_star, one_apply_eq_self]
    rw [← hmap, hiso, norm_sub_rev, ← hstar_s1_zΨ]
    exact hu₁'
  have hnorm2 : ‖U₂ ((1 - z) Φ) - (1 - z) Ψ‖ < ε / 4 := by
    rw [← hs2_1zΦ]; exact hu₂
  have hU_diff : ‖U Φ - Ψ‖ < ε / 2 := by
    have hsplit : U Φ - Ψ = z (U₁ (z Φ) - z Ψ) + (1 - z) (U₂ ((1 - z) Φ) - (1 - z) Ψ) := by
      have h1z_comm : (1 - z) * U₂ = U₂ * (1 - z) := by
        rw [sub_mul, mul_sub, one_mul, mul_one, hz_comm U₂ hU2M]
      have h1z_idem : (1 - z) * (1 - z) = 1 - z := by
        calc (1 - z) * (1 - z)
            = 1 - z - z + z * z := by
                simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
          _ = 1 - z := by rw [hz_idem]; abel
      have hU_op : U = z * (U₁ * z) + (1 - z) * (U₂ * (1 - z)) := by
        have h1 : z * (U₁ * z) = z * U₁ := by
          rw [← hz_comm U₁ hU1M, ← mul_assoc z, hz_idem]
        have h2 : (1 - z) * (U₂ * (1 - z)) = (1 - z) * U₂ := by
          rw [← h1z_comm, ← mul_assoc (1 - z), h1z_idem]
        dsimp [U]
        rw [h1, h2]
      have hΨ_op : (1 : H →L[ℂ] H) = z * z + (1 - z) * (1 - z) := by
        rw [hz_idem, h1z_idem, add_sub_cancel]
      have hU_apply : U Φ = z (U₁ (z Φ)) + (1 - z) (U₂ ((1 - z) Φ)) := by
        rw [hU_op, add_apply, mul_apply_eq_comp z, mul_apply_eq_comp U₁,
          mul_apply_eq_comp (1 - z), mul_apply_eq_comp U₂]
      have hΨ_apply : Ψ = z (z Ψ) + (1 - z) ((1 - z) Ψ) := by
        calc Ψ = (1 : H →L[ℂ] H) Ψ := (one_apply_eq_self Ψ).symm
          _ = (z * z + (1 - z) * (1 - z)) Ψ := DFunLike.congr_fun hΨ_op Ψ
          _ = z (z Ψ) + (1 - z) ((1 - z) Ψ) := by
              rw [add_apply, mul_apply_eq_comp z z Ψ, mul_apply_eq_comp (1 - z) (1 - z) Ψ]
      calc U Φ - Ψ
          = (z (U₁ (z Φ)) + (1 - z) (U₂ ((1 - z) Φ))) - (z (z Ψ) + (1 - z) ((1 - z) Ψ)) := by
              rw [hU_apply]; nth_rw 1 [hΨ_apply]
        _ = z (U₁ (z Φ) - z Ψ) + (1 - z) (U₂ ((1 - z) Φ) - (1 - z) Ψ) := by
              rw [map_sub, map_sub]
              abel
    have hz_le1 : ‖z‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        simpa using Submodule.norm_starProjection_apply_le K_e x
    have h1z_le1 : ‖1 - z‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      have hop : (1 - z) x = K_eᗮ.starProjection x := by
        rw [sub_apply, one_apply_eq_self]
        exact (eq_sub_of_add_eq' (hproj_orth_add K_e x)).symm
      rw [hop, one_mul]
      exact Submodule.norm_starProjection_apply_le K_eᗮ x
    rw [hsplit]
    calc ‖z (U₁ (z Φ) - z Ψ) + (1 - z) (U₂ ((1 - z) Φ) - (1 - z) Ψ)‖
        ≤ ‖z (U₁ (z Φ) - z Ψ)‖ + ‖(1 - z) (U₂ ((1 - z) Φ) - (1 - z) Ψ)‖ := norm_add_le _ _
      _ ≤ 1 * ‖U₁ (z Φ) - z Ψ‖ + 1 * ‖U₂ ((1 - z) Φ) - (1 - z) Ψ‖ :=
          add_le_add ((z.le_opNorm _).trans (mul_le_mul_of_nonneg_right hz_le1 (norm_nonneg _)))
            (((1 - z).le_opNorm _).trans (mul_le_mul_of_nonneg_right h1z_le1 (norm_nonneg _)))
      _ < ε / 4 + ε / 4 := by linarith
      _ = ε / 2 := by ring
  refine ⟨⟨⟨U, hUM⟩, Unitary.mem_iff.mpr ⟨Subtype.ext hU_star_U, Subtype.ext hU_U_star⟩⟩, ?_⟩
  have hinner_eq : ⟪Ψ, U Φ⟫_ℂ = 1 + ⟪Ψ, U Φ - Ψ⟫_ℂ := by
    rw [inner_sub_right, inner_self_eq_norm_sq_to_K, hΨ]
    norm_num
  have hrev : ‖(1 : ℂ)‖ - ‖⟪Ψ, U Φ - Ψ⟫_ℂ‖ ≤ ‖(1 : ℂ) + ⟪Ψ, U Φ - Ψ⟫_ℂ‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (-⟪Ψ, U Φ - Ψ⟫_ℂ)
    rwa [norm_neg, sub_neg_eq_add] at h
  have hcs : ‖⟪Ψ, U Φ - Ψ⟫_ℂ‖ ≤ ‖Ψ‖ * ‖U Φ - Ψ‖ := norm_inner_le_norm Ψ (U Φ - Ψ)
  rw [hΨ, one_mul] at hcs
  simp only [norm_one] at hrev
  change 1 - ε ≤ ‖⟪Ψ, U Φ⟫_ℂ‖
  rw [hinner_eq]
  linarith

end UnitaryApprox

end Papers.arxiv_2509_12911

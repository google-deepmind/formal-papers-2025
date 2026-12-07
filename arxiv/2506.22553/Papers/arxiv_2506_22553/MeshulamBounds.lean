module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz H. Bauschke, Tran Thanh Tung, "On a
   result by Meshulam", arXiv:2506.22553v2, https://arxiv.org/abs/2506.22553v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22553.Defs

import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Affine Projection Descent, Coercivity, and Trajectory Bounds

This module provides the geometric, coercivity, and perturbed-trajectory descent lemmas used to
prove Meshulam's boundedness theorem in `Papers.arxiv_2506_22553.Meshulam`:

- Affine projection identities (`starProjection_relaxedProj_eq_of_le`,
  `orthogonalProjection_relaxedProj_eq_of_le`, `norm_sq_relaxedProj_le_of_mem_base`,
  `lipschitzWith_one_relaxedProj`).
- Coercivity estimates (`exists_pos_affine_dist_bound`, `dir_iInf_map_orthogonal_eq_bot`,
  `proj_subspace_orth_contract`).
- Perturbed trajectory induction primitives (`IsPerturbedAffineTraj`, `MeshulamBound`,
  `meshulamBound_of_finrank_zero`, `meshulamBound_of_iInter_nonempty`,
  `meshulamBound_of_dir_iInf_ne_bot`, `gronwall_drop_subcollection`, `exists_greedy_blocks`,
  `quadratic_block_descent`).

## Main declarations

- `Papers.arxiv_2506_22553.IsPerturbedAffineTraj`
- `Papers.arxiv_2506_22553.MeshulamBound`
- `Papers.arxiv_2506_22553.meshulamBound_of_finrank_zero`
- `Papers.arxiv_2506_22553.meshulamBound_of_iInter_nonempty`
- `Papers.arxiv_2506_22553.meshulamBound_of_dir_iInf_ne_bot`
- `Papers.arxiv_2506_22553.gronwall_drop_subcollection`
- `Papers.arxiv_2506_22553.exists_greedy_blocks`
- `Papers.arxiv_2506_22553.quadratic_block_descent`

## Source correspondence

- `revision.tex`: Section 1 (Fact 1).

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2506_22553

section AffineProjectionLemmas

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [FiniteDimensional ℝ X]

private theorem metricProj_affine_eq {A : AffineSubspace ℝ X} {p₀ : X} (hp₀ : p₀ ∈ A) (x : X) :
    Optimization.metricProj (A : Set X) x =
      p₀ + A.direction.starProjection (x - p₀) := by
  have hne : (A : Set X).Nonempty := ⟨p₀, hp₀⟩
  have hclosed : IsClosed (A : Set X) := A.isClosed_of_finiteDimensional
  have hconv : Convex ℝ (A : Set X) := A.convex
  symm
  rw [Optimization.eq_metricProj_iff hne hclosed hconv]
  refine ⟨?_, ?_⟩
  · have hmem : A.direction.starProjection (x - p₀) ∈ A.direction :=
      A.direction.starProjection_apply_mem (x - p₀)
    have hadd : A.direction.starProjection (x - p₀) +ᵥ p₀ ∈ A :=
      AffineSubspace.vadd_mem_of_mem_direction hmem hp₀
    simpa [vadd_eq_add, add_comm] using hadd
  · intro y hy
    have hy_dir : y - p₀ ∈ A.direction := AffineSubspace.vsub_mem_direction hy hp₀
    have hq_dir : A.direction.starProjection (x - p₀) ∈ A.direction :=
      A.direction.starProjection_apply_mem (x - p₀)
    have hyq : y - (p₀ + A.direction.starProjection (x - p₀)) ∈ A.direction := by
      have : y - (p₀ + A.direction.starProjection (x - p₀)) =
          (y - p₀) - A.direction.starProjection (x - p₀) := by abel
      rw [this]
      exact A.direction.sub_mem hy_dir hq_dir
    have hxq : x - (p₀ + A.direction.starProjection (x - p₀)) ∈ A.directionᗮ := by
      have : x - (p₀ + A.direction.starProjection (x - p₀)) =
          (x - p₀) - A.direction.starProjection (x - p₀) := by abel
      rw [this]
      exact A.direction.sub_starProjection_mem_orthogonal (x - p₀)
    rw [real_inner_comm, Submodule.inner_right_of_mem_orthogonal hyq hxq]

private theorem sub_metricProj_affine_eq {A : AffineSubspace ℝ X} {p₀ : X} (hp₀ : p₀ ∈ A)
    (x : X) :
    x - Optimization.metricProj (A : Set X) x =
      A.directionᗮ.starProjection (x - p₀) := by
  rw [metricProj_affine_eq hp₀ x]
  have hsum := A.direction.starProjection_add_starProjection_orthogonal (x - p₀)
  have hsub : (x - p₀) - A.direction.starProjection (x - p₀) =
      A.directionᗮ.starProjection (x - p₀) := by
    apply sub_eq_of_eq_add'
    exact hsum.symm
  calc x - (p₀ + A.direction.starProjection (x - p₀))
      = (x - p₀) - A.direction.starProjection (x - p₀) := by abel
    _ = A.directionᗮ.starProjection (x - p₀) := hsub

/-- Closed-form expression for `relaxedProj` onto an affine subspace `A` containing `p₀`. -/
theorem relaxedProj_affine_eq {A : AffineSubspace ℝ X} {p₀ : X} (hp₀ : p₀ ∈ A)
    (μ : ℝ) (x : X) :
    relaxedProj (A : Set X) μ x =
      x - μ • A.directionᗮ.starProjection (x - p₀) := by
  rw [relaxedProj_apply, ← sub_metricProj_affine_eq hp₀ x]
  module

private theorem norm_sub_metricProj_affine_le {A : AffineSubspace ℝ X} {p₀ : X} (hp₀ : p₀ ∈ A)
    (x : X) :
    ‖x - Optimization.metricProj (A : Set X) x‖ ≤ ‖x‖ + ‖p₀‖ := by
  rw [sub_metricProj_affine_eq hp₀ x]
  calc ‖A.directionᗮ.starProjection (x - p₀)‖
      ≤ ‖A.directionᗮ.starProjection‖ * ‖x - p₀‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖x - p₀‖ := by gcongr; exact Submodule.starProjection_norm_le A.directionᗮ
    _ = ‖x - p₀‖ := one_mul _
    _ ≤ ‖x‖ + ‖p₀‖ := norm_sub_le x p₀

omit [FiniteDimensional ℝ X] in
/-- For `μ ∈ [0, 2]`, `relaxedProj C μ` is `1`-Lipschitz on any real Hilbert space. -/
theorem lipschitzWith_one_relaxedProj (C : Set X) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ2 : μ ≤ 2) :
    LipschitzWith 1 (relaxedProj C μ) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hfirm := Optimization.norm_metricProj_sub_sq_le_inner C x y
  set dx := x - y
  set dp := Optimization.metricProj C x - Optimization.metricProj C y
  have hrefl_sq : ‖(2 : ℝ) • dp - dx‖ ^ 2 ≤ ‖dx‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, Real.norm_ofNat, inner_smul_left, real_inner_comm]
    simp only [conj_trivial]
    linarith
  have hrefl : ‖(2 : ℝ) • dp - dx‖ ≤ ‖dx‖ := by
    nlinarith [norm_nonneg ((2 : ℝ) • dp - dx), norm_nonneg dx]
  have hcomb : relaxedProj C μ x - relaxedProj C μ y =
      (1 - μ / 2) • dx + (μ / 2) • ((2 : ℝ) • dp - dx) := by
    simp only [relaxedProj_apply, dx, dp]
    module
  rw [hcomb]
  have h1 : 0 ≤ 1 - μ / 2 := by linarith
  have h2 : 0 ≤ μ / 2 := by linarith
  calc ‖(1 - μ / 2) • dx + (μ / 2) • ((2 : ℝ) • dp - dx)‖
      ≤ ‖(1 - μ / 2) • dx‖ + ‖(μ / 2) • ((2 : ℝ) • dp - dx)‖ := norm_add_le _ _
    _ = (1 - μ / 2) * ‖dx‖ + (μ / 2) * ‖(2 : ℝ) • dp - dx‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
    _ ≤ (1 - μ / 2) * ‖dx‖ + (μ / 2) * ‖dx‖ := by gcongr
    _ = ‖dx‖ := by ring

/-- Orthogonal projection onto a submodule `W ≤ A.direction` is invariant under
`relaxedProj A μ`. -/
theorem starProjection_relaxedProj_eq_of_le {W : Submodule ℝ X} {A : AffineSubspace ℝ X}
    (hWA : W ≤ A.direction) (hp₀ : (A : Set X).Nonempty) (μ : ℝ) (x : X) :
    W.starProjection (relaxedProj (A : Set X) μ x) = W.starProjection x := by
  rcases hp₀ with ⟨p₀, hp₀⟩
  rw [relaxedProj_affine_eq hp₀ μ x, map_sub, map_smul]
  have horth : A.directionᗮ ≤ Wᗮ := Submodule.orthogonal_le hWA
  have hmem : A.directionᗮ.starProjection (x - p₀) ∈ Wᗮ :=
    horth (A.directionᗮ.starProjection_apply_mem (x - p₀))
  have hself : Wᗮ.starProjection (A.directionᗮ.starProjection (x - p₀)) =
      A.directionᗮ.starProjection (x - p₀) :=
    Wᗮ.starProjection_eq_self_iff.mpr hmem
  have hval := W.starProjection_orthogonal_val (A.directionᗮ.starProjection (x - p₀))
  have hzero : W.starProjection (A.directionᗮ.starProjection (x - p₀)) = 0 := by
    rw [hself] at hval
    exact sub_eq_self.mp hval.symm
  rw [hzero, smul_zero, sub_zero]

private theorem orthogonalProjection_metricProj_affine_of_le {W : Submodule ℝ X}
    {A : AffineSubspace ℝ X} (hWA : W ≤ A.direction) (hne : (A : Set X).Nonempty) (x : X) :
    Wᗮ.orthogonalProjectionOnto (Optimization.metricProj (A : Set X) x) =
      Optimization.metricProj
        ((A.map Wᗮ.orthogonalProjectionOnto.toAffineMap : AffineSubspace ℝ Wᗮ) : Set Wᗮ)
        (Wᗮ.orthogonalProjectionOnto x) := by
  set π := Wᗮ.orthogonalProjectionOnto
  set A' : AffineSubspace ℝ Wᗮ := A.map π.toAffineMap
  have hne' : (A' : Set Wᗮ).Nonempty := by
    rcases hne with ⟨p₀, hp₀⟩
    exact ⟨π p₀, AffineSubspace.mem_map.mpr ⟨p₀, hp₀, rfl⟩⟩
  have hclosed : IsClosed (A : Set X) := A.isClosed_of_finiteDimensional
  have hconv : Convex ℝ (A : Set X) := A.convex
  have hclosed' : IsClosed (A' : Set Wᗮ) := A'.isClosed_of_finiteDimensional
  have hconv' : Convex ℝ (A' : Set Wᗮ) := A'.convex
  rw [Optimization.eq_metricProj_iff hne' hclosed' hconv']
  set q := Optimization.metricProj (A : Set X) x
  have hq : q ∈ A := Optimization.metricProj_mem hne hclosed hconv x
  refine ⟨AffineSubspace.mem_map.mpr ⟨q, hq, rfl⟩, ?_⟩
  intro y' hy'
  rcases AffineSubspace.mem_map.mp hy' with ⟨y, hy, rfl⟩
  have hxq_orth : x - q ∈ Wᗮ := by
    rcases hne with ⟨p₀, hp₀⟩
    have hsub := sub_metricProj_affine_eq hp₀ x
    have horth : A.directionᗮ ≤ Wᗮ := Submodule.orthogonal_le hWA
    rw [hsub]
    exact horth (A.directionᗮ.starProjection_apply_mem (x - p₀))
  have hstar_xq : Wᗮ.starProjection (x - q) = x - q :=
    Wᗮ.starProjection_eq_self_iff.mpr hxq_orth
  have hinner_eq : ⟪π x - π q, π y - π q⟫ = ⟪x - q, y - q⟫ := by
    rw [← map_sub π x q, ← map_sub π y q, Submodule.coe_inner,
      ← Submodule.starProjection_apply, ← Submodule.starProjection_apply, hstar_xq]
    have hdecomp := W.starProjection_add_starProjection_orthogonal (y - q)
    have horth_inner : ⟪x - q, W.starProjection (y - q)⟫ = 0 :=
      W.inner_left_of_mem_orthogonal (W.starProjection_apply_mem (y - q)) hxq_orth
    calc ⟪x - q, Wᗮ.starProjection (y - q)⟫
        = ⟪x - q, W.starProjection (y - q) + Wᗮ.starProjection (y - q)⟫ := by
            rw [inner_add_right, horth_inner, zero_add]
      _ = ⟪x - q, y - q⟫ := by rw [hdecomp]
  change ⟪π x - π q, π y - π q⟫ ≤ 0
  rw [hinner_eq]
  exact Optimization.inner_sub_metricProj_le_zero hne hclosed hconv x hy

/-- Orthogonal projection onto `Wᗮ` commutes with `relaxedProj A μ` when `W ≤ A.direction`. -/
theorem orthogonalProjection_relaxedProj_eq_of_le {W : Submodule ℝ X}
    {A : AffineSubspace ℝ X} (hWA : W ≤ A.direction) (hne : (A : Set X).Nonempty)
    (μ : ℝ) (x : X) :
    Wᗮ.orthogonalProjectionOnto (relaxedProj (A : Set X) μ x) =
      relaxedProj
        ((A.map Wᗮ.orthogonalProjectionOnto.toAffineMap : AffineSubspace ℝ Wᗮ) : Set Wᗮ)
        μ (Wᗮ.orthogonalProjectionOnto x) := by
  simp only [relaxedProj_apply, map_add, map_smul,
    orthogonalProjection_metricProj_affine_of_le hWA hne x]

private theorem norm_sq_relaxedProj_le_of_mem_base {A : AffineSubspace ℝ X} {p₀ : X}
    (hp₀ : p₀ ∈ A) {lam μ : ℝ} (hμ0 : 0 ≤ μ) (hμlam : μ ≤ lam) (x : X) :
    ‖relaxedProj (A : Set X) μ x‖ ^ 2 ≤
      ‖x‖ ^ 2 - μ * (2 - lam) * ‖x - Optimization.metricProj (A : Set X) x‖ ^ 2 +
        2 * ‖p₀‖ * (μ * ‖x - Optimization.metricProj (A : Set X) x‖) := by
  have hne : (A : Set X).Nonempty := ⟨p₀, hp₀⟩
  have hclosed : IsClosed (A : Set X) := A.isClosed_of_finiteDimensional
  have hconv : Convex ℝ (A : Set X) := A.convex
  set y := relaxedProj (A : Set X) μ x
  have hdist := norm_sub_relaxedProj_sq_le_of_mem hne hclosed hconv hp₀ hμ0 x
  have hdiff : y - x = -(μ • (x - Optimization.metricProj (A : Set X) x)) := by
    simp only [y, relaxedProj_apply]
    module
  have hnorm_y : ‖y‖ ^ 2 = ‖y - p₀‖ ^ 2 + 2 * ⟪y - p₀, p₀⟫ + ‖p₀‖ ^ 2 := by
    have : y = (y - p₀) + p₀ := by abel
    calc ‖y‖ ^ 2 = ‖(y - p₀) + p₀‖ ^ 2 := by rw [← this]
      _ = ‖y - p₀‖ ^ 2 + 2 * ⟪y - p₀, p₀⟫ + ‖p₀‖ ^ 2 := norm_add_sq_real _ _
  have hnorm_x : ‖x‖ ^ 2 = ‖x - p₀‖ ^ 2 + 2 * ⟪x - p₀, p₀⟫ + ‖p₀‖ ^ 2 := by
    have : x = (x - p₀) + p₀ := by abel
    calc ‖x‖ ^ 2 = ‖(x - p₀) + p₀‖ ^ 2 := by rw [← this]
      _ = ‖x - p₀‖ ^ 2 + 2 * ⟪x - p₀, p₀⟫ + ‖p₀‖ ^ 2 := norm_add_sq_real _ _
  have hinner_diff : ⟪y - p₀, p₀⟫ - ⟪x - p₀, p₀⟫ = ⟪y - x, p₀⟫ := by
    have : (y - p₀) - (x - p₀) = y - x := by abel
    rw [← inner_sub_left, this]
  have hinner_bound :
      ⟪y - x, p₀⟫ ≤ ‖p₀‖ * (μ * ‖x - Optimization.metricProj (A : Set X) x‖) := by
    calc ⟪y - x, p₀⟫ ≤ ‖y - x‖ * ‖p₀‖ := real_inner_le_norm _ _
      _ = (μ * ‖x - Optimization.metricProj (A : Set X) x‖) * ‖p₀‖ := by
            rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hμ0]
      _ = ‖p₀‖ * (μ * ‖x - Optimization.metricProj (A : Set X) x‖) := by ring
  have hquad : μ * (2 - lam) * ‖x - Optimization.metricProj (A : Set X) x‖ ^ 2 ≤
      μ * (2 - μ) * ‖x - Optimization.metricProj (A : Set X) x‖ ^ 2 := by
    gcongr
  linarith

end AffineProjectionLemmas

section CoercivityLemmas

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [FiniteDimensional ℝ X]

omit [InnerProductSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X] in
private theorem continuous_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    have hfun :
        (fun x ↦ (Finset.cons a t ha).sup' (Finset.cons_nonempty ha) (fun i ↦ f i x)) =
          (fun x ↦ max (f a x) (t.sup' ht (fun i ↦ f i x))) := by
      ext x
      exact Finset.sup'_cons ht (fun i ↦ f i x)
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a t)).max
      (ih (fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)))

omit [CompleteSpace X] in
private theorem starProjection_norm_apply_le (W : Submodule ℝ X) (v : X) :
    ‖W.starProjection v‖ ≤ ‖v‖ :=
  le_trans (ContinuousLinearMap.le_opNorm _ _)
    (mul_le_of_le_one_left (norm_nonneg _) (Submodule.starProjection_norm_le W))

omit [CompleteSpace X] in
private theorem exists_pos_dir_orth_bound [Nontrivial X]
    {𝒜 : Finset (AffineSubspace ℝ X)} (h𝒜_ne : 𝒜.Nonempty)
    (hW : (⨅ A ∈ 𝒜, A.direction) = ⊥) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ u : X,
      c₀ * ‖u‖ ≤ 𝒜.sup' h𝒜_ne (fun A ↦ ‖A.directionᗮ.starProjection u‖) := by
  let Φ : X → ℝ := fun u ↦ 𝒜.sup' h𝒜_ne (fun A ↦ ‖A.directionᗮ.starProjection u‖)
  have hΦ_nn : ∀ u, 0 ≤ Φ u := fun u ↦
    le_trans (norm_nonneg _)
      (Finset.le_sup' (fun A : AffineSubspace ℝ X ↦ ‖A.directionᗮ.starProjection u‖)
        h𝒜_ne.choose_spec)
  have hΦ_zero : Φ 0 = 0 :=
    le_antisymm (Finset.sup'_le h𝒜_ne _ (fun _ _ ↦ by simp)) (hΦ_nn 0)
  have hΦ_eq_zero : ∀ u, Φ u = 0 → u = 0 := by
    intro u hu
    have hmem : u ∈ ⨅ A ∈ 𝒜, A.direction := by
      rw [Submodule.mem_iInf]; intro A; rw [Submodule.mem_iInf]; intro hA
      have h0 : A.directionᗮ.starProjection u = 0 := norm_le_zero_iff.mp
        (hu ▸ Finset.le_sup'
          (fun B : AffineSubspace ℝ X ↦ ‖B.directionᗮ.starProjection u‖) hA)
      have hsum := A.direction.starProjection_add_starProjection_orthogonal u
      rw [h0, add_zero] at hsum
      exact hsum ▸ A.direction.starProjection_apply_mem u
    rwa [hW, Submodule.mem_bot] at hmem
  have hΦ_smul : ∀ (c : ℝ) (u : X), Φ (c • u) = |c| * Φ u := by
    intro c u
    by_cases hc : c = 0
    · simp [hc, hΦ_zero]
    · apply le_antisymm
      · refine Finset.sup'_le h𝒜_ne _ (fun A hA ↦ ?_)
        rw [map_smul, norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun B : AffineSubspace ℝ X ↦ ‖B.directionᗮ.starProjection u‖) hA)
          (abs_nonneg c)
      · have hle : Φ (c⁻¹ • (c • u)) ≤ |c⁻¹| * Φ (c • u) := by
          refine Finset.sup'_le h𝒜_ne _ (fun A hA ↦ ?_)
          rw [map_smul, norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left
            (Finset.le_sup'
              (fun B : AffineSubspace ℝ X ↦ ‖B.directionᗮ.starProjection (c • u)‖) hA)
            (abs_nonneg c⁻¹)
        rw [inv_smul_smul₀ hc, abs_inv] at hle
        calc |c| * Φ u ≤ |c| * (|c|⁻¹ * Φ (c • u)) := by gcongr
          _ = Φ (c • u) := by field_simp [abs_ne_zero.mpr hc]
  have hΦ_cont : Continuous Φ :=
    continuous_finset_sup' h𝒜_ne _ (fun A _ ↦ A.directionᗮ.starProjection.continuous.norm)
  have hs_ne : (Metric.sphere (0 : X) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  rcases (isCompact_sphere (0 : X) 1).exists_isMinOn hs_ne hΦ_cont.continuousOn with
    ⟨u₀, hu₀_mem, hu₀_min⟩
  have hu₀_norm : ‖u₀‖ = 1 := by simpa using hu₀_mem
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀_norm
  refine ⟨Φ u₀, lt_of_le_of_ne (hΦ_nn u₀) (Ne.symm (mt (hΦ_eq_zero u₀) hu₀_ne)), fun u ↦ ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  · have hunit : ‖u‖⁻¹ • u ∈ Metric.sphere (0 : X) 1 := by
      simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
    have hle : Φ u₀ ≤ Φ (‖u‖⁻¹ • u) := hu₀_min hunit
    rw [hΦ_smul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg u))] at hle
    calc Φ u₀ * ‖u‖ ≤ (‖u‖⁻¹ * Φ u) * ‖u‖ := by gcongr
      _ = Φ u := by field_simp [norm_ne_zero_iff.mpr hu]

/-- Coercive lower bound on `max_{A ∈ 𝒜} dist(x, A)` when `(⨅ A ∈ 𝒜, A.direction) = ⊥` and
`(⋂ A ∈ 𝒜, A) = ∅`. -/
theorem exists_pos_affine_dist_bound [Nontrivial X]
    {𝒜 : Finset (AffineSubspace ℝ X)} (h𝒜_ne : 𝒜.Nonempty)
    (h𝒜_mem : ∀ A ∈ 𝒜, (A : Set X).Nonempty)
    (hW : (⨅ A ∈ 𝒜, A.direction) = ⊥)
    (hempty : (⋂ A ∈ 𝒜, (A : Set X)) = ∅) :
    ∃ α : ℝ, 0 < α ∧ ∀ x : X,
      α * (‖x‖ + 1) ≤
        𝒜.sup' h𝒜_ne (fun A ↦ ‖x - Optimization.metricProj (A : Set X) x‖) := by
  classical
  rcases exists_pos_dir_orth_bound h𝒜_ne hW with ⟨c₀, hc₀, hc₀_bound⟩
  let Ψ : X → ℝ :=
    fun x ↦ 𝒜.sup' h𝒜_ne (fun A ↦ ‖x - Optimization.metricProj (A : Set X) x‖)
  have hΨ_pos : ∀ x, 0 < Ψ x := by
    intro x; by_contra hle; push Not at hle
    have hmem : x ∈ ⋂ A ∈ 𝒜, (A : Set X) := Set.mem_iInter₂.mpr fun A hA ↦ by
      have h0 : x - Optimization.metricProj (A : Set X) x = 0 := norm_le_zero_iff.mp (le_trans
        (Finset.le_sup'
          (fun B : AffineSubspace ℝ X ↦ ‖x - Optimization.metricProj (B : Set X) x‖) hA)
        hle)
      have hpeq : Optimization.metricProj (A : Set X) x = x := (sub_eq_zero.mp h0).symm
      exact hpeq ▸
        Optimization.metricProj_mem (h𝒜_mem A hA) A.isClosed_of_finiteDimensional A.convex x
    rw [hempty] at hmem
    exact hmem
  have hΨ_cont : Continuous Ψ := continuous_finset_sup' h𝒜_ne _
    (fun A _ ↦ (continuous_id.sub (Optimization.continuous_metricProj _)).norm)
  have hp_exists : ∀ A : AffineSubspace ℝ X, ∃ p : X, A ∈ 𝒜 → p ∈ A := fun A ↦
    if hA : A ∈ 𝒜 then let ⟨p, hp⟩ := h𝒜_mem A hA; ⟨p, fun _ ↦ hp⟩
    else ⟨0, fun h ↦ absurd h hA⟩
  choose p hp using hp_exists
  let M₀ : ℝ := 𝒜.sup' h𝒜_ne (fun A ↦ ‖p A‖)
  have hM₀_nn : 0 ≤ M₀ := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun A : AffineSubspace ℝ X ↦ ‖p A‖) h𝒜_ne.choose_spec)
  have hΨ_asymp : ∀ x : X, c₀ * ‖x‖ ≤ Ψ x + M₀ := by
    intro x
    refine le_trans (hc₀_bound x) (Finset.sup'_le h𝒜_ne _ (fun A hA ↦ ?_))
    have hdecomp : A.directionᗮ.starProjection x =
        (x - Optimization.metricProj (A : Set X) x) + A.directionᗮ.starProjection (p A) := by
      rw [sub_metricProj_affine_eq (hp A hA) x, ← map_add, sub_add_cancel]
    calc ‖A.directionᗮ.starProjection x‖
        ≤ ‖x - Optimization.metricProj (A : Set X) x‖ +
            ‖A.directionᗮ.starProjection (p A)‖ := by rw [hdecomp]; exact norm_add_le _ _
      _ ≤ Ψ x + M₀ := add_le_add
          (Finset.le_sup'
            (fun B : AffineSubspace ℝ X ↦ ‖x - Optimization.metricProj (B : Set X) x‖) hA)
          (le_trans (starProjection_norm_apply_le _ _)
            (Finset.le_sup' (fun B : AffineSubspace ℝ X ↦ ‖p B‖) hA))
  let R : ℝ := (2 * M₀ + 1) / c₀
  have hR_pos : 0 < R := by positivity
  rcases (isCompact_closedBall (0 : X) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self (le_of_lt hR_pos)⟩ hΨ_cont.continuousOn with ⟨x₀, _, hx₀_min⟩
  set δ₀ := Ψ x₀
  have hδ₀_pos : 0 < δ₀ := hΨ_pos x₀
  let α : ℝ := min (c₀ / (2 * (1 + 1 / R))) (δ₀ / (R + 1))
  refine ⟨α, lt_min (by positivity) (by positivity), fun x ↦ ?_⟩
  by_cases hxR : ‖x‖ ≤ R
  · have hδ_le : δ₀ ≤ Ψ x := hx₀_min (by simpa [Metric.mem_closedBall] using hxR)
    calc α * (‖x‖ + 1) ≤ (δ₀ / (R + 1)) * (R + 1) := by
          gcongr; exact min_le_right _ _
      _ = δ₀ := div_mul_cancel₀ δ₀ (by linarith)
      _ ≤ Ψ x := hδ_le
  · push Not at hxR
    have h1 : 2 * M₀ + 1 < c₀ * ‖x‖ := by linarith [(div_lt_iff₀ hc₀).mp hxR]
    have h2 : (c₀ / 2) * ‖x‖ ≤ Ψ x := by linarith [hΨ_asymp x]
    have h3 : ‖x‖ + 1 ≤ (1 + 1 / R) * ‖x‖ := by
      have : 1 ≤ (1 / R) * ‖x‖ := by
        rw [one_div, inv_mul_eq_div]; exact (one_le_div hR_pos).mpr (le_of_lt hxR)
      linarith
    have hdenom_pos : 0 < 2 * (1 + 1 / R) := by positivity
    calc α * (‖x‖ + 1)
        ≤ (c₀ / (2 * (1 + 1 / R))) * ((1 + 1 / R) * ‖x‖) := by gcongr; exact min_le_left _ _
      _ = (c₀ / 2) * ‖x‖ := by field_simp [ne_of_gt hR_pos]
      _ ≤ Ψ x := h2

omit [CompleteSpace X] in
/-- Projecting a collection `ℬ` of affine subspaces onto the orthogonal complement of
`⨅ B ∈ ℬ, B.direction` yields trivial direction infimum `⊥`. -/
theorem dir_iInf_map_orthogonal_eq_bot
    {ℬ : Finset (AffineSubspace ℝ X)}
    (_hℬ_ne : ℬ.Nonempty)
    (hℬ_mem : ∀ B ∈ ℬ, (B : Set X).Nonempty) :
    (⨅ B ∈ ℬ,
      (B.map (⨅ B ∈ ℬ, B.direction)ᗮ.orthogonalProjectionOnto.toAffineMap).direction) = ⊥ := by
  set W : Submodule ℝ X := ⨅ B ∈ ℬ, B.direction
  set π := Wᗮ.orthogonalProjectionOnto
  rw [eq_bot_iff]; intro u' hu'; rw [Submodule.mem_iInf] at hu'
  have hu_dir : (u' : X) ∈ W := by
    rw [Submodule.mem_iInf]; intro B; rw [Submodule.mem_iInf]; intro hB
    have huB' := (Submodule.mem_iInf _).mp (hu' B) hB
    rcases hℬ_mem B hB with ⟨p, hp⟩
    have hsum_mem : u' +ᵥ π p ∈ B.map π.toAffineMap :=
      AffineSubspace.vadd_mem_of_mem_direction huB' (AffineSubspace.mem_map.mpr ⟨p, hp, rfl⟩)
    rcases AffineSubspace.mem_map.mp hsum_mem with ⟨q, hq, hq_eq⟩
    have hπ_qp : π (q - p) = u' := by
      rw [map_sub, show π q = u' +ᵥ π p from hq_eq, vadd_eq_add, add_sub_cancel_right]
    have horth_qp : (q - p) - (u' : X) ∈ W := by
      have hdecomp := W.starProjection_add_starProjection_orthogonal (q - p)
      have horth_eq : Wᗮ.starProjection (q - p) = (u' : X) := by
        calc Wᗮ.starProjection (q - p) = (π (q - p) : X) := by
              rw [Submodule.starProjection_apply]
          _ = (u' : X) := congrArg Subtype.val hπ_qp
      rw [horth_eq] at hdecomp
      rw [sub_eq_of_eq_add hdecomp.symm]
      exact W.starProjection_apply_mem (q - p)
    have hsub : (q - p) - ((q - p) - (u' : X)) ∈ B.direction :=
      B.direction.sub_mem (AffineSubspace.vsub_mem_direction hq hp)
        ((biInf_le AffineSubspace.direction hB) horth_qp)
    simpa using hsub
  have hbot : (u' : X) ∈ W ⊓ Wᗮ := ⟨hu_dir, u'.2⟩
  rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
  exact Subtype.ext hbot

/-- One-step exponential contraction of `U.starProjection` under `relaxedProj A_star μ` when
`U ≠ ⊥` satisfies `U ⊓ A_star.direction = ⊥`. -/
theorem proj_subspace_orth_contract
    {A_star : AffineSubspace ℝ X} (hA_mem : (A_star : Set X).Nonempty)
    {U : Submodule ℝ X} (hU_ne : U ≠ ⊥) (hdisj : U ⊓ A_star.direction = ⊥)
    {lam : ℝ} (hlam2 : lam < 2) :
    ∃ (c_star M_star : ℝ),
      0 < c_star ∧ 0 ≤ M_star ∧
      ∀ {x e_step : X} {μ : ℝ}, 0 ≤ μ → μ ≤ lam →
        ‖U.starProjection (relaxedProj (A_star : Set X) μ x + e_step)‖ ≤
          Real.exp (-c_star ^ 2 * (2 - lam) * μ / 2) * ‖U.starProjection x‖ +
            μ * (‖Uᗮ.starProjection x‖ + M_star) + ‖e_step‖ := by
  classical
  rcases hA_mem with ⟨p_star, hp_star⟩
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU_ne
  let Φ : U → ℝ := fun z ↦ ‖A_star.directionᗮ.starProjection (z : X)‖
  have hΦ_nonneg : ∀ z : U, 0 ≤ Φ z := fun _ ↦ norm_nonneg _
  have hΦ_eq_zero : ∀ z : U, Φ z = 0 → z = 0 := by
    intro z hz
    have h0 : A_star.directionᗮ.starProjection (z : X) = 0 := norm_eq_zero.mp hz
    have hz_dir : (z : X) ∈ A_star.direction := by
      have hdecomp := A_star.direction.starProjection_add_starProjection_orthogonal (z : X)
      rw [h0, add_zero] at hdecomp
      rw [← hdecomp]
      exact A_star.direction.starProjection_apply_mem (z : X)
    have hbot : (z : X) ∈ U ⊓ A_star.direction := ⟨z.2, hz_dir⟩
    rw [hdisj, Submodule.mem_bot] at hbot
    exact Subtype.ext hbot
  have hΦ_smul : ∀ (c : ℝ) (z : U), Φ (c • z) = |c| * Φ z := by
    intro c z
    dsimp only [Φ]
    rw [Submodule.coe_smul, map_smul, norm_smul, Real.norm_eq_abs]
  have hΦ_cont : Continuous Φ :=
    (A_star.directionᗮ.starProjection.comp U.subtypeL).continuous.norm
  have hs_ne : (Metric.sphere (0 : U) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  have hs_comp : IsCompact (Metric.sphere (0 : U) 1) := isCompact_sphere 0 1
  rcases hs_comp.exists_isMinOn hs_ne hΦ_cont.continuousOn with ⟨u₀, hu₀_mem, hu₀_min⟩
  have hu₀_norm : ‖u₀‖ = 1 := by simpa using hu₀_mem
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    simp [h0] at hu₀_norm
  have hc_pos : 0 < Φ u₀ :=
    lt_of_le_of_ne (hΦ_nonneg u₀) (Ne.symm (mt (hΦ_eq_zero u₀) hu₀_ne))
  have hc_bound : ∀ z : U, Φ u₀ * ‖z‖ ≤ Φ z := by
    intro z
    by_cases hz : z = 0
    · subst hz
      simp [Φ]
    · have hunit : ‖z‖⁻¹ • z ∈ Metric.sphere (0 : U) 1 := by
        simp only [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z))]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)
      have hle : Φ u₀ ≤ Φ (‖z‖⁻¹ • z) := hu₀_min hunit
      rw [hΦ_smul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z))] at hle
      have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      calc Φ u₀ * ‖z‖ ≤ (‖z‖⁻¹ * Φ z) * ‖z‖ := by gcongr
        _ = Φ z := by field_simp [ne_of_gt hnorm_pos]
  refine ⟨Φ u₀, ‖p_star‖, hc_pos, norm_nonneg p_star, fun {x e_step μ} hμ0 hμlam ↦ ?_⟩
  set z : X := U.starProjection x
  have hz_mem : z ∈ U := U.starProjection_apply_mem x
  set w : X := U.starProjection (A_star.directionᗮ.starProjection z)
  have hinner : ⟪z, w⟫ = ‖A_star.directionᗮ.starProjection z‖ ^ 2 := by
    have horth : A_star.directionᗮ.starProjection z - w ∈ Uᗮ :=
      U.sub_starProjection_mem_orthogonal _
    have h0 : ⟪z, A_star.directionᗮ.starProjection z - w⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hz_mem horth
    rw [inner_sub_right, sub_eq_zero] at h0
    have h1 : ⟪z, A_star.directionᗮ.starProjection z⟫ =
        ‖A_star.directionᗮ.starProjection z‖ ^ 2 := by
      have horth_z := Submodule.inner_right_of_mem_orthogonal
        (A_star.direction.starProjection_apply_mem z)
        (A_star.directionᗮ.starProjection_apply_mem z)
      calc ⟪z, A_star.directionᗮ.starProjection z⟫
          = ⟪A_star.direction.starProjection z + A_star.directionᗮ.starProjection z,
              A_star.directionᗮ.starProjection z⟫ := by
            rw [A_star.direction.starProjection_add_starProjection_orthogonal z]
        _ = ⟪A_star.direction.starProjection z, A_star.directionᗮ.starProjection z⟫ +
              ⟪A_star.directionᗮ.starProjection z, A_star.directionᗮ.starProjection z⟫ :=
            inner_add_left _ _ _
        _ = ‖A_star.directionᗮ.starProjection z‖ ^ 2 := by
            rw [horth_z, zero_add, real_inner_self_eq_norm_sq]
    exact h0.symm.trans h1
  have hw_norm : ‖w‖ ≤ ‖A_star.directionᗮ.starProjection z‖ :=
    le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_of_le_one_left (norm_nonneg _) (Submodule.starProjection_norm_le U))
  have hzw_le : ‖z - μ • w‖ ≤ Real.exp (-Φ u₀ ^ 2 * (2 - lam) * μ / 2) * ‖z‖ := by
    have hsq : ‖z - μ • w‖ ^ 2 ≤ (Real.exp (-Φ u₀ ^ 2 * (2 - lam) * μ / 2) * ‖z‖) ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, hinner, norm_smul, Real.norm_of_nonneg hμ0, mul_pow]
      have hw_sq : ‖w‖ ^ 2 ≤ ‖A_star.directionᗮ.starProjection z‖ ^ 2 := by
        nlinarith [norm_nonneg w, norm_nonneg (A_star.directionᗮ.starProjection z)]
      have h1 :
          ‖z‖ ^ 2 - 2 * (μ * ‖A_star.directionᗮ.starProjection z‖ ^ 2) + μ ^ 2 * ‖w‖ ^ 2 ≤
            ‖z‖ ^ 2 - μ * (2 - lam) * ‖A_star.directionᗮ.starProjection z‖ ^ 2 := by
        have hd_sq : 0 ≤ ‖A_star.directionᗮ.starProjection z‖ ^ 2 :=
          sq_nonneg (‖A_star.directionᗮ.starProjection z‖)
        have h1a : μ ^ 2 * ‖w‖ ^ 2 ≤ μ ^ 2 * ‖A_star.directionᗮ.starProjection z‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hw_sq (sq_nonneg μ)
        have h1b : μ * (2 - lam) * ‖A_star.directionᗮ.starProjection z‖ ^ 2 ≤
            μ * (2 - μ) * ‖A_star.directionᗮ.starProjection z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hμ0) hd_sq
        linarith
      have hc_z : Φ u₀ ^ 2 * ‖z‖ ^ 2 ≤ ‖A_star.directionᗮ.starProjection z‖ ^ 2 := by
        have hcz : Φ u₀ * ‖z‖ ≤ ‖A_star.directionᗮ.starProjection z‖ := hc_bound ⟨z, hz_mem⟩
        have hcz_sq : (Φ u₀ * ‖z‖) ^ 2 ≤ ‖A_star.directionᗮ.starProjection z‖ ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (le_of_lt hc_pos) (norm_nonneg z)) hcz 2
        linarith [show (Φ u₀ * ‖z‖) ^ 2 = Φ u₀ ^ 2 * ‖z‖ ^ 2 by ring]
      have h2 : ‖z‖ ^ 2 - μ * (2 - lam) * ‖A_star.directionᗮ.starProjection z‖ ^ 2 ≤
          (1 - Φ u₀ ^ 2 * (2 - lam) * μ) * ‖z‖ ^ 2 := by
        have hμlam_nn : 0 ≤ μ * (2 - lam) := by positivity
        nlinarith [norm_nonneg z]
      have hexp : 1 - Φ u₀ ^ 2 * (2 - lam) * μ ≤ Real.exp (-Φ u₀ ^ 2 * (2 - lam) * μ) := by
        linarith [Real.add_one_le_exp (-Φ u₀ ^ 2 * (2 - lam) * μ)]
      rw [mul_pow, ← Real.exp_nat_mul]
      have hmul : (2 : ℕ) * (-Φ u₀ ^ 2 * (2 - lam) * μ / 2) = -Φ u₀ ^ 2 * (2 - lam) * μ := by
        push_cast; ring
      rw [hmul]
      exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_right hexp (sq_nonneg _)))
    have hrhs_nn : 0 ≤ Real.exp (-Φ u₀ ^ 2 * (2 - lam) * μ / 2) * ‖z‖ :=
      mul_nonneg (le_of_lt (Real.exp_pos _)) (norm_nonneg z)
    nlinarith [norm_nonneg (z - μ • w)]
  have hx_split : x - p_star = z + (Uᗮ.starProjection x - p_star) := by
    calc x - p_star = (z + Uᗮ.starProjection x) - p_star := by
          rw [U.starProjection_add_starProjection_orthogonal x]
      _ = z + (Uᗮ.starProjection x - p_star) := by abel
  have hproj_decomp :
      U.starProjection (relaxedProj (A_star : Set X) μ x + e_step) =
        (z - μ • w) -
          μ • U.starProjection
            (A_star.directionᗮ.starProjection (Uᗮ.starProjection x - p_star)) +
          U.starProjection e_step := by
    rw [relaxedProj_affine_eq hp_star μ x, hx_split, map_add, map_add, smul_add, map_sub,
      map_add, map_smul, map_smul]
    change z - (μ • w + μ • U.starProjection
      (A_star.directionᗮ.starProjection (Uᗮ.starProjection x - p_star))) +
      U.starProjection e_step = _
    module
  have hU_norm : ∀ v : X, ‖U.starProjection v‖ ≤ ‖v‖ := by
    intro v
    calc ‖U.starProjection v‖ ≤ ‖U.starProjection‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖v‖ := by gcongr; exact Submodule.starProjection_norm_le U
      _ = ‖v‖ := one_mul _
  have hA_norm : ∀ v : X, ‖A_star.directionᗮ.starProjection v‖ ≤ ‖v‖ := by
    intro v
    calc ‖A_star.directionᗮ.starProjection v‖
        ≤ ‖A_star.directionᗮ.starProjection‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖v‖ := by gcongr; exact Submodule.starProjection_norm_le A_star.directionᗮ
      _ = ‖v‖ := one_mul _
  calc ‖U.starProjection (relaxedProj (A_star : Set X) μ x + e_step)‖
      ≤ ‖(z - μ • w) -
            μ • U.starProjection
              (A_star.directionᗮ.starProjection (Uᗮ.starProjection x - p_star))‖ +
          ‖U.starProjection e_step‖ := by
        rw [hproj_decomp]; exact norm_add_le _ _
    _ ≤ ‖z - μ • w‖ +
          ‖μ • U.starProjection
            (A_star.directionᗮ.starProjection (Uᗮ.starProjection x - p_star))‖ +
          ‖e_step‖ := by
        gcongr
        · exact norm_sub_le _ _
        · exact hU_norm e_step
    _ ≤ Real.exp (-Φ u₀ ^ 2 * (2 - lam) * μ / 2) * ‖z‖ +
          μ * (‖Uᗮ.starProjection x‖ + ‖p_star‖) + ‖e_step‖ := by
        rw [norm_smul, Real.norm_of_nonneg hμ0]
        gcongr
        exact le_trans (hU_norm _) (le_trans (hA_norm _) (norm_sub_le _ _))

end CoercivityLemmas

section TrajectoryInduction

universe u

/-- Perturbed relaxed affine projection trajectory on `[a, b)`:
at each step `k ∈ [a, b)`, `A k ∈ 𝒜`, `0 ≤ μ k ≤ lam`, and
`x (k + 1) = relaxedProj (A k) (μ k) (x k) + e k`. -/
def IsPerturbedAffineTraj {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (𝒜 : Finset (AffineSubspace ℝ X)) (lam : ℝ)
    (x e : ℕ → X) (A : ℕ → AffineSubspace ℝ X) (μ : ℕ → ℝ) (a b : ℕ) : Prop :=
  ∀ k ∈ Finset.Ico a b,
    A k ∈ 𝒜 ∧ 0 ≤ μ k ∧ μ k ≤ lam ∧
      x (k + 1) = relaxedProj (A k : Set X) (μ k) (x k) + e k

/-- Characterization of `IsPerturbedAffineTraj`. -/
@[simp]
theorem isPerturbedAffineTraj_iff {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {𝒜 : Finset (AffineSubspace ℝ X)} {lam : ℝ}
    {x e : ℕ → X} {A : ℕ → AffineSubspace ℝ X} {μ : ℕ → ℝ} {a b : ℕ} :
    IsPerturbedAffineTraj 𝒜 lam x e A μ a b ↔
      ∀ k ∈ Finset.Ico a b,
        A k ∈ 𝒜 ∧ 0 ≤ μ k ∧ μ k ≤ lam ∧
          x (k + 1) = relaxedProj (A k : Set X) (μ k) (x k) + e k :=
  Iff.rfl

/-- Restriction of `IsPerturbedAffineTraj` to a subinterval `[u, v] ⊆ [a, b]`. -/
theorem isPerturbedAffineTraj_mono {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {𝒜 : Finset (AffineSubspace ℝ X)} {lam : ℝ}
    {x e : ℕ → X} {A : ℕ → AffineSubspace ℝ X} {μ : ℕ → ℝ} {a b u v : ℕ}
    (htraj : IsPerturbedAffineTraj 𝒜 lam x e A μ a b) (hau : a ≤ u) (hvb : v ≤ b) :
    IsPerturbedAffineTraj 𝒜 lam x e A μ u v :=
  fun k hk ↦ htraj k (Finset.Ico_subset_Ico hau hvb hk)

/-- Inductive predicate: uniform linear bound on perturbed affine projection trajectories in
dimension `≤ d` with at most `m` affine subspaces. -/
def MeshulamBound (d m : ℕ) : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [FiniteDimensional ℝ X],
    Module.finrank ℝ X ≤ d →
    ∀ {𝒜 : Finset (AffineSubspace ℝ X)},
      𝒜.Nonempty →
      𝒜.card ≤ m →
      (∀ A ∈ 𝒜, (A : Set X).Nonempty) →
      ∀ {lam : ℝ}, 0 ≤ lam → lam < 2 →
      ∃ K : ℝ, 1 ≤ K ∧
        ∀ {x e : ℕ → X} {A : ℕ → AffineSubspace ℝ X} {μ : ℕ → ℝ} {a b : ℕ},
          a ≤ b →
          IsPerturbedAffineTraj 𝒜 lam x e A μ a b →
          ∀ n ∈ Finset.Icc a b,
            ‖x n‖ ≤ K * (‖x a‖ + 1 + ∑ k ∈ Finset.Ico a n, ‖e k‖)

/-- Characterization of `MeshulamBound`. -/
@[simp]
theorem meshulamBound_iff {d m : ℕ} :
    MeshulamBound.{u} d m ↔
      ∀ {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
        [FiniteDimensional ℝ X],
        Module.finrank ℝ X ≤ d →
        ∀ {𝒜 : Finset (AffineSubspace ℝ X)},
          𝒜.Nonempty →
          𝒜.card ≤ m →
          (∀ A ∈ 𝒜, (A : Set X).Nonempty) →
          ∀ {lam : ℝ}, 0 ≤ lam → lam < 2 →
          ∃ K : ℝ, 1 ≤ K ∧
            ∀ {x e : ℕ → X} {A : ℕ → AffineSubspace ℝ X} {μ : ℕ → ℝ} {a b : ℕ},
              a ≤ b →
              IsPerturbedAffineTraj 𝒜 lam x e A μ a b →
              ∀ n ∈ Finset.Icc a b,
                ‖x n‖ ≤ K * (‖x a‖ + 1 + ∑ k ∈ Finset.Ico a n, ‖e k‖) :=
  Iff.rfl

/-- Base case `finrank ℝ X = 0` for `MeshulamBound`. -/
theorem meshulamBound_of_finrank_zero
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [FiniteDimensional ℝ X] (hd0 : Module.finrank ℝ X = 0) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ {𝒜 : Finset (AffineSubspace ℝ X)} {lam : ℝ}
        {x e : ℕ → X} {A : ℕ → AffineSubspace ℝ X} {μ : ℕ → ℝ} {a b : ℕ},
        a ≤ b →
        IsPerturbedAffineTraj 𝒜 lam x e A μ a b →
        ∀ n ∈ Finset.Icc a b,
          ‖x n‖ ≤ K * (‖x a‖ + 1 + ∑ k ∈ Finset.Ico a n, ‖e k‖) := by
  have hsub : Subsingleton X := Module.finrank_zero_iff.mp hd0
  refine ⟨1, le_rfl, fun {𝒜 lam x e A μ a b} _ _ n _ ↦ ?_⟩
  have hsum : 0 ≤ ∑ k ∈ Finset.Ico a n, ‖e k‖ := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
  rw [Subsingleton.elim (x n) 0, norm_zero, one_mul]
  positivity

/-- Feasible case `(⋂ A ∈ 𝒜, A).Nonempty` for `MeshulamBound`. -/
theorem meshulamBound_of_iInter_nonempty
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {𝒜 : Finset (AffineSubspace ℝ X)}
    (hinter : (⋂ A ∈ 𝒜, (A : Set X)).Nonempty)
    {lam : ℝ} (hlam2 : lam < 2) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ {x e : ℕ → X} {A : ℕ → AffineSubspace ℝ X} {μ : ℕ → ℝ} {a b : ℕ},
        a ≤ b →
        IsPerturbedAffineTraj 𝒜 lam x e A μ a b →
        ∀ n ∈ Finset.Icc a b,
          ‖x n‖ ≤ K * (‖x a‖ + 1 + ∑ k ∈ Finset.Ico a n, ‖e k‖) := by
  rcases hinter with ⟨z, hz⟩
  rw [Set.mem_iInter₂] at hz
  refine ⟨1 + 2 * ‖z‖, by linarith [norm_nonneg z], fun {x e A μ a b} _ htraj n hn ↦ ?_⟩
  rw [Finset.mem_Icc] at hn
  have hdist : ∀ m, a ≤ m → m ≤ b → ‖x m - z‖ ≤ ‖x a - z‖ + ∑ k ∈ Finset.Ico a m, ‖e k‖ := by
    intro m ham
    induction m, ham using Nat.le_induction with
    | base => intro _; simp
    | succ k hak ih =>
      intro hk1
      rcases htraj k (Finset.mem_Ico.mpr ⟨hak, hk1⟩) with ⟨hAk, hμ0, hμlam, hstep⟩
      have hfix := relaxedProj_eq_self_of_mem (hz (A k) hAk) (μ k)
      have hlip :=
        lipschitzWith_one_relaxedProj (A k : Set X) hμ0 (le_trans hμlam (le_of_lt hlam2))
      have hlip_z : ‖relaxedProj (A k : Set X) (μ k) (x k) - z‖ ≤ ‖x k - z‖ := by
        simpa only [dist_eq_norm, NNReal.coe_one, one_mul, hfix] using hlip.dist_le_mul (x k) z
      have hstep_z : ‖x (k + 1) - z‖ ≤ ‖x k - z‖ + ‖e k‖ := by
        rw [hstep, add_sub_right_comm]
        exact le_trans (norm_add_le _ _) (by gcongr)
      rw [Finset.sum_Ico_succ_top hak]
      linarith [ih (Nat.le_of_succ_le hk1)]
  have h1 : ‖x n‖ ≤ ‖x n - z‖ + ‖z‖ := by simpa [sub_add_cancel] using norm_add_le (x n - z) z
  have h2 : ‖x a - z‖ ≤ ‖x a‖ + ‖z‖ := norm_sub_le (x a) z
  have h3 := hdist n hn.1 hn.2
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico a n, ‖e k‖ := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
  nlinarith [norm_nonneg z, norm_nonneg (x a)]

/-- Dimension-reduction step when `(⨅ A ∈ 𝒜, A.direction) ≠ ⊥`. -/
theorem meshulamBound_of_dir_iInf_ne_bot
    {d m : ℕ} (ih_dim : ∀ d' < d, MeshulamBound.{u} d' m)
    {X : Type u} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [FiniteDimensional ℝ X] (hd : Module.finrank ℝ X ≤ d)
    {𝒜 : Finset (AffineSubspace ℝ X)} (h𝒜_ne : 𝒜.Nonempty) (h𝒜_card : 𝒜.card ≤ m)
    (h𝒜_mem : ∀ A ∈ 𝒜, (A : Set X).Nonempty)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam2 : lam < 2)
    (hW_ne : (⨅ A ∈ 𝒜, A.direction) ≠ ⊥) :
    ∃ K : ℝ, 1 ≤ K ∧
      ∀ {x e : ℕ → X} {A : ℕ → AffineSubspace ℝ X} {μ : ℕ → ℝ} {a b : ℕ},
        a ≤ b →
        IsPerturbedAffineTraj 𝒜 lam x e A μ a b →
        ∀ n ∈ Finset.Icc a b,
          ‖x n‖ ≤ K * (‖x a‖ + 1 + ∑ k ∈ Finset.Ico a n, ‖e k‖) := by
  classical
  set W : Submodule ℝ X := ⨅ A ∈ 𝒜, A.direction
  have hW_pos : 0 < Module.finrank ℝ W :=
    Nat.pos_of_ne_zero (fun h0 ↦ hW_ne (Submodule.finrank_eq_zero.mp h0))
  have hW_sum := Submodule.finrank_add_finrank_orthogonal W
  have hd_orth : Module.finrank ℝ Wᗮ < d := by linarith
  set π := Wᗮ.orthogonalProjectionOnto
  set 𝒜' : Finset (AffineSubspace ℝ Wᗮ) := 𝒜.image (fun B ↦ B.map π.toAffineMap)
  have h𝒜'_mem : ∀ B' ∈ 𝒜', (B' : Set Wᗮ).Nonempty := by
    intro B' hB'
    rcases Finset.mem_image.mp hB' with ⟨B, hB, rfl⟩
    rcases h𝒜_mem B hB with ⟨p, hp⟩
    exact ⟨π p, AffineSubspace.mem_map.mpr ⟨p, hp, rfl⟩⟩
  rcases ih_dim (Module.finrank ℝ Wᗮ) hd_orth le_rfl (h𝒜_ne.image _)
    (le_trans Finset.card_image_le h𝒜_card) h𝒜'_mem hlam0 hlam2 with
    ⟨K_orth, hK_orth1, hK_orth_bound⟩
  refine ⟨1 + K_orth, by linarith, fun {x e A μ a b} hab htraj n hn ↦ ?_⟩
  rw [Finset.mem_Icc] at hn
  have hW_step : ∀ m', a ≤ m' → m' ≤ b →
      ‖W.starProjection (x m')‖ ≤ ‖x a‖ + ∑ k ∈ Finset.Ico a m', ‖e k‖ := by
    intro m' ham'
    induction m', ham' using Nat.le_induction with
    | base => intro _; simp [starProjection_norm_apply_le W (x a)]
    | succ k hak ih =>
      intro hk1
      rcases htraj k (Finset.mem_Ico.mpr ⟨hak, hk1⟩) with ⟨hAk, _, _, hstep⟩
      have hWAk : W ≤ (A k).direction := biInf_le AffineSubspace.direction hAk
      have hproj_step : W.starProjection (x (k + 1)) =
          W.starProjection (x k) + W.starProjection (e k) := by
        rw [hstep, map_add, starProjection_relaxedProj_eq_of_le hWAk (h𝒜_mem (A k) hAk)]
      rw [Finset.sum_Ico_succ_top hak]
      calc ‖W.starProjection (x (k + 1))‖
          ≤ ‖W.starProjection (x k)‖ + ‖W.starProjection (e k)‖ := by
            rw [hproj_step]; exact norm_add_le _ _
        _ ≤ (‖x a‖ + ∑ j ∈ Finset.Ico a k, ‖e j‖) + ‖e k‖ :=
            add_le_add (ih (Nat.le_of_succ_le hk1)) (starProjection_norm_apply_le W (e k))
        _ = ‖x a‖ + (∑ j ∈ Finset.Ico a k, ‖e j‖ + ‖e k‖) := by ring
  have htraj_orth : IsPerturbedAffineTraj 𝒜' lam (fun k ↦ π (x k)) (fun k ↦ π (e k))
      (fun k ↦ (A k).map π.toAffineMap) μ a b := by
    intro k hk
    rcases htraj k hk with ⟨hAk, hμ0, hμlam, hstep⟩
    refine ⟨Finset.mem_image_of_mem _ hAk, hμ0, hμlam, ?_⟩
    dsimp only [π]
    rw [hstep, map_add, orthogonalProjection_relaxedProj_eq_of_le (W := W)
      (biInf_le AffineSubspace.direction hAk) (h𝒜_mem (A k) hAk)]
  have horth_n := hK_orth_bound hab htraj_orth n (Finset.mem_Icc.mpr hn)
  have hπ_norm : ∀ v : X, ‖π v‖ ≤ ‖v‖ := fun v ↦
    le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_of_le_one_left (norm_nonneg _) (Submodule.orthogonalProjectionOnto_norm_le Wᗮ))
  have horth_n' : ‖Wᗮ.starProjection (x n)‖ ≤
      K_orth * (‖x a‖ + 1 + ∑ k ∈ Finset.Ico a n, ‖e k‖) := by
    have hcoe : ‖Wᗮ.starProjection (x n)‖ = ‖π (x n)‖ := by
      rw [Submodule.starProjection_apply]; rfl
    rw [hcoe]
    refine le_trans horth_n ?_
    gcongr
    · exact hπ_norm (x a)
    · exact hπ_norm _
  calc ‖x n‖ = ‖W.starProjection (x n) + Wᗮ.starProjection (x n)‖ := by
        rw [W.starProjection_add_starProjection_orthogonal (x n)]
    _ ≤ ‖W.starProjection (x n)‖ + ‖Wᗮ.starProjection (x n)‖ := norm_add_le _ _
    _ ≤ (‖x a‖ + ∑ k ∈ Finset.Ico a n, ‖e k‖) +
          K_orth * (‖x a‖ + 1 + ∑ k ∈ Finset.Ico a n, ‖e k‖) :=
        add_le_add (hW_step n hn.1 hn.2) horth_n'
    _ ≤ (1 + K_orth) * (‖x a‖ + 1 + ∑ k ∈ Finset.Ico a n, ‖e k‖) := by linarith

/-- Discrete Gronwall bound on intervals where the total `μ`-weight outside a subcollection `J`
is at most `B`. -/
theorem gronwall_drop_subcollection
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [FiniteDimensional ℝ X] [DecidableEq (AffineSubspace ℝ X)]
    {𝒜 J : Finset (AffineSubspace ℝ X)} (h𝒜_ne : 𝒜.Nonempty)
    (h𝒜_mem : ∀ A ∈ 𝒜, (A : Set X).Nonempty)
    (hJ_ne : J.Nonempty)
    {lam B K' : ℝ} (hlam0 : 0 ≤ lam) (hB0 : 0 ≤ B) (hK'1 : 1 ≤ K')
    (hK'_bound : ∀ {x e : ℕ → X} {A : ℕ → AffineSubspace ℝ X} {μ : ℕ → ℝ} {a b : ℕ},
      a ≤ b →
      IsPerturbedAffineTraj J lam x e A μ a b →
      ∀ n ∈ Finset.Icc a b,
        ‖x n‖ ≤ K' * (‖x a‖ + 1 + ∑ k ∈ Finset.Ico a n, ‖e k‖)) :
    ∃ C_drop : ℝ, 1 ≤ C_drop ∧
      ∀ {x e : ℕ → X} {A : ℕ → AffineSubspace ℝ X} {μ : ℕ → ℝ} {u v : ℕ},
        u ≤ v →
        IsPerturbedAffineTraj 𝒜 lam x e A μ u v →
        (∑ k ∈ Finset.Ico u v, if A k ∉ J then μ k else 0) ≤ B →
        ∀ n ∈ Finset.Icc u v,
          ‖x n‖ ≤ C_drop * (‖x u‖ + 1 + ∑ k ∈ Finset.Ico u n, ‖e k‖) := by
  classical
  have hp_exists : ∀ A : AffineSubspace ℝ X, ∃ p : X, A ∈ 𝒜 → p ∈ A := fun A ↦
    if hA : A ∈ 𝒜 then let ⟨p, hp⟩ := h𝒜_mem A hA; ⟨p, fun _ ↦ hp⟩
    else ⟨0, fun h ↦ absurd h hA⟩
  choose p hp using hp_exists
  rcases hJ_ne with ⟨A_alt, hA_alt⟩
  set M_drop := 𝒜.sup' h𝒜_ne (fun A ↦ ‖p A‖)
  have hM_nn : 0 ≤ M_drop := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun A : AffineSubspace ℝ X ↦ ‖p A‖) h𝒜_ne.choose_spec)
  set C_drop := K' * Real.exp (2 * K' * B) * (1 + M_drop * B)
  have hC1 : 1 ≤ C_drop := by
    dsimp only [C_drop]
    have hexp1 : 1 ≤ Real.exp (2 * K' * B) := Real.one_le_exp (by positivity)
    have hprod1 : 1 ≤ K' * Real.exp (2 * K' * B) := by nlinarith
    nlinarith [show 0 ≤ M_drop * B by positivity]
  refine ⟨C_drop, hC1, fun {x e A μ u v} huv htraj hB_sum n hn ↦ ?_⟩
  rw [Finset.mem_Icc] at hn
  let w : ℕ → ℝ := fun k ↦ if A k ∉ J then μ k else 0
  let e' : ℕ → X := fun k ↦
    if A k ∉ J then e k + (relaxedProj (A k : Set X) (μ k) (x k) - x k) else e k
  let A' : ℕ → AffineSubspace ℝ X := fun k ↦ if A k ∉ J then A_alt else A k
  let μ' : ℕ → ℝ := fun k ↦ if A k ∉ J then 0 else μ k
  have htraj' : IsPerturbedAffineTraj J lam x e' A' μ' u v := by
    intro k hk; rcases htraj k hk with ⟨_, hμ0, hμlam, hstep⟩
    by_cases hnot : A k ∉ J
    · have hA'k : A' k = A_alt := ite_eq_left_iff.mpr (fun h ↦ absurd hnot h)
      have hμ'k : μ' k = 0 := ite_eq_left_iff.mpr (fun h ↦ absurd hnot h)
      have he'k : e' k = e k + (relaxedProj (A k : Set X) (μ k) (x k) - x k) :=
        ite_eq_left_iff.mpr (fun h ↦ absurd hnot h)
      rw [hA'k, hμ'k, he'k]
      refine ⟨hA_alt, le_rfl, hlam0, ?_⟩
      rw [hstep, relaxedProj_zero]; abel
    · have hA'k : A' k = A k := ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)
      have hμ'k : μ' k = μ k := ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)
      have he'k : e' k = e k := ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)
      rw [hA'k, hμ'k, he'k]
      exact ⟨not_not.mp hnot, hμ0, hμlam, hstep⟩
  have he'_norm : ∀ k ∈ Finset.Ico u v, ‖e' k‖ ≤ ‖e k‖ + w k * (‖x k‖ + M_drop) := by
    intro k hk; rcases htraj k hk with ⟨hAk, hμ0, _, _⟩
    by_cases hnot : A k ∉ J
    · have he'k : e' k = e k + (relaxedProj (A k : Set X) (μ k) (x k) - x k) :=
        ite_eq_left_iff.mpr (fun h ↦ absurd hnot h)
      have hwk : w k = μ k := ite_eq_left_iff.mpr (fun h ↦ absurd hnot h)
      rw [he'k, hwk]
      have hdiff : relaxedProj (A k : Set X) (μ k) (x k) - x k =
          -(μ k • (x k - Optimization.metricProj (A k : Set X) (x k))) := by
        simp only [relaxedProj_apply]; module
      have hp_le : ‖p (A k)‖ ≤ M_drop :=
        Finset.le_sup' (fun B : AffineSubspace ℝ X ↦ ‖p B‖) hAk
      calc ‖e k + (relaxedProj (A k : Set X) (μ k) (x k) - x k)‖
          ≤ ‖e k‖ + ‖relaxedProj (A k : Set X) (μ k) (x k) - x k‖ := norm_add_le _ _
        _ = ‖e k‖ + μ k * ‖x k - Optimization.metricProj (A k : Set X) (x k)‖ := by
              rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hμ0]
        _ ≤ ‖e k‖ + μ k * (‖x k‖ + M_drop) := by
              gcongr
              exact le_trans (norm_sub_metricProj_affine_le (hp (A k) hAk) (x k)) (by linarith)
    · have he'k : e' k = e k := ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)
      have hwk : w k = 0 := ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)
      rw [he'k, hwk, zero_mul, add_zero]
  have hw_nonneg : ∀ k ∈ Finset.Ico u v, 0 ≤ w k := fun k hk ↦ by
    rcases htraj k hk with ⟨_, hμ0, _, _⟩
    dsimp only [w]; split_ifs
    · exact le_rfl
    · exact hμ0
  have hgron : ∀ m, u ≤ m → m ≤ v →
      ‖x u‖ + 1 + ∑ j ∈ Finset.Ico u m, ‖e' j‖ ≤
        Real.exp (K' * ∑ j ∈ Finset.Ico u m, w j) *
          (‖x u‖ + 1 + M_drop * (∑ j ∈ Finset.Ico u m, w j) +
            ∑ j ∈ Finset.Ico u m, ‖e j‖) := by
    intro m hum
    induction m, hum using Nat.le_induction with
    | base => intro _; simp
    | succ k huk ih =>
      intro hk1
      have hkv : k ≤ v := Nat.le_of_succ_le hk1
      have hk_in : k ∈ Finset.Ico u v := Finset.mem_Ico.mpr ⟨huk, hk1⟩
      have hwk : 0 ≤ w k := hw_nonneg k hk_in
      set Sk : ℝ := ∑ j ∈ Finset.Ico u k, w j
      set Rk : ℝ := ‖x u‖ + 1 + M_drop * Sk + ∑ j ∈ Finset.Ico u k, ‖e j‖
      set Sk1 : ℝ := ∑ j ∈ Finset.Ico u (k + 1), w j
      set Rk1 : ℝ := ‖x u‖ + 1 + M_drop * Sk1 + ∑ j ∈ Finset.Ico u (k + 1), ‖e j‖
      have hSk1 : Sk1 = Sk + w k := Finset.sum_Ico_succ_top huk w
      have hRk1 : Rk1 = Rk + M_drop * w k + ‖e k‖ := by
        dsimp only [Rk1, Rk]; rw [hSk1, Finset.sum_Ico_succ_top huk]; ring
      have hSk_nn : 0 ≤ Sk :=
        Finset.sum_nonneg (fun j hj ↦ hw_nonneg j (Finset.Ico_subset_Ico_right hkv hj))
      have hEk_nn : 0 ≤ ∑ j ∈ Finset.Ico u k, ‖e j‖ :=
        Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
      have hRk_nn : 0 ≤ Rk := by positivity
      have hRk_le : Rk ≤ Rk1 := by linarith [show 0 ≤ M_drop * w k + ‖e k‖ by positivity]
      have hexp1 : 1 ≤ Real.exp (K' * Sk) := Real.one_le_exp (by positivity)
      have hih := ih hkv
      have hxk : ‖x k‖ ≤ K' * Real.exp (K' * Sk) * Rk := by
        calc ‖x k‖ ≤ K' * (‖x u‖ + 1 + ∑ j ∈ Finset.Ico u k, ‖e' j‖) :=
              hK'_bound huv htraj' k (Finset.mem_Icc.mpr ⟨huk, hkv⟩)
          _ ≤ K' * (Real.exp (K' * Sk) * Rk) := by gcongr
          _ = K' * Real.exp (K' * Sk) * Rk := by ring
      have he'k := he'_norm k hk_in
      have hstep_sum : ‖x u‖ + 1 + ∑ j ∈ Finset.Ico u (k + 1), ‖e' j‖ ≤
          (1 + K' * w k) * (Real.exp (K' * Sk) * Rk1) := by
        rw [Finset.sum_Ico_succ_top huk]
        have h1 : w k * ‖x k‖ ≤ w k * (K' * Real.exp (K' * Sk) * Rk1) :=
          mul_le_mul_of_nonneg_left (le_trans hxk (by gcongr)) hwk
        have h2 : M_drop * w k + ‖e k‖ ≤ Real.exp (K' * Sk) * (M_drop * w k + ‖e k‖) :=
          le_mul_of_one_le_left (by positivity) hexp1
        have hsplit : Real.exp (K' * Sk) * Rk1 =
            Real.exp (K' * Sk) * Rk + Real.exp (K' * Sk) * (M_drop * w k + ‖e k‖) := by
          rw [hRk1]; ring
        linarith [add_mul (1 : ℝ) (K' * w k) (Real.exp (K' * Sk) * Rk1)]
      have hexp_step : (1 + K' * w k) * Real.exp (K' * Sk) ≤ Real.exp (K' * Sk1) := by
        rw [hSk1, mul_add, Real.exp_add, mul_comm (Real.exp (K' * Sk))]
        exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (K' * w k)])
          (by positivity)
      have hRk1_nn : 0 ≤ Rk1 := by linarith
      calc ‖x u‖ + 1 + ∑ j ∈ Finset.Ico u (k + 1), ‖e' j‖
          ≤ (1 + K' * w k) * (Real.exp (K' * Sk) * Rk1) := hstep_sum
        _ = ((1 + K' * w k) * Real.exp (K' * Sk)) * Rk1 := by ring
        _ ≤ Real.exp (K' * Sk1) * Rk1 := by gcongr
  have hSn_le : ∑ j ∈ Finset.Ico u n, w j ≤ B :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hn.2)
      (fun j hj _ ↦ hw_nonneg j hj)) hB_sum
  have hSn_nn : 0 ≤ ∑ j ∈ Finset.Ico u n, w j :=
    Finset.sum_nonneg (fun j hj ↦ hw_nonneg j (Finset.Ico_subset_Ico_right hn.2 hj))
  have hexp_le : Real.exp (K' * ∑ j ∈ Finset.Ico u n, w j) ≤ Real.exp (2 * K' * B) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hEn_nn : 0 ≤ ∑ j ∈ Finset.Ico u n, ‖e j‖ := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
  have hMB : M_drop * ∑ j ∈ Finset.Ico u n, w j ≤ M_drop * B :=
    mul_le_mul_of_nonneg_left hSn_le hM_nn
  have hMB2 : 0 ≤ (M_drop * B) * (‖x u‖ + ∑ j ∈ Finset.Ico u n, ‖e j‖) := by positivity
  have hR_le :
      ‖x u‖ + 1 + M_drop * (∑ j ∈ Finset.Ico u n, w j) + ∑ j ∈ Finset.Ico u n, ‖e j‖ ≤
        (1 + M_drop * B) * (‖x u‖ + 1 + ∑ j ∈ Finset.Ico u n, ‖e j‖) := by linarith
  calc ‖x n‖
      ≤ K' * (‖x u‖ + 1 + ∑ j ∈ Finset.Ico u n, ‖e' j‖) :=
        hK'_bound huv htraj' n (Finset.mem_Icc.mpr hn)
    _ ≤ K' * (Real.exp (K' * ∑ j ∈ Finset.Ico u n, w j) *
          (‖x u‖ + 1 + M_drop * (∑ j ∈ Finset.Ico u n, w j) +
            ∑ j ∈ Finset.Ico u n, ‖e j‖)) := by
        gcongr; exact hgron n hn.1 hn.2
    _ ≤ K' * (Real.exp (2 * K' * B) *
          ((1 + M_drop * B) * (‖x u‖ + 1 + ∑ j ∈ Finset.Ico u n, ‖e j‖))) := by gcongr
    _ = C_drop * (‖x u‖ + 1 + ∑ j ∈ Finset.Ico u n, ‖e j‖) := by ring

/-- Greedy decomposition of `[a, b]` into consecutive minimal blocks satisfying
`P (t i) (t (i + 1))`. -/
theorem exists_greedy_blocks (P : ℕ → ℕ → Prop)
    (hP_anti : ∀ u, ¬ P u u) :
    ∀ (k a b : ℕ), b - a ≤ k → a ≤ b →
      ∃ (r : ℕ) (t : ℕ → ℕ),
        t 0 = a ∧ t r ≤ b ∧
        (∀ i < r, t i < t (i + 1) ∧ P (t i) (t (i + 1)) ∧ ¬ P (t i) (t (i + 1) - 1)) ∧
        ¬ P (t r) b := by
  classical
  intro k
  induction k with
  | zero =>
    intro a b hba hab
    have heq : a = b := by omega
    subst heq
    exact ⟨0, fun _ ↦ a, rfl, le_rfl, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), hP_anti a⟩
  | succ k ih =>
    intro a b hba hab
    by_cases hPab : P a b
    · have hab_lt : a < b := lt_of_le_of_ne hab (fun h ↦ hP_anti a (h ▸ hPab))
      let S := (Finset.Icc (a + 1) b).filter (fun m ↦ P a m)
      have hS_ne : S.Nonempty :=
        ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hab_lt, le_rfl⟩, hPab⟩⟩
      let v := S.min' hS_ne
      have hv_mem := Finset.mem_filter.mp (S.min'_mem hS_ne)
      have hv_icc := Finset.mem_Icc.mp hv_mem.1
      have hv_not_prev : ¬ P a (v - 1) := by
        by_cases hv1 : v = a + 1
        · rw [hv1, Nat.add_sub_cancel]; exact hP_anti a
        · intro hprev
          have hle := S.min'_le (v - 1)
            (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hprev⟩)
          omega
      rcases ih v b (by omega) hv_icc.2 with ⟨r', t', ht'0, ht'r, ht'_step, ht'_end⟩
      refine ⟨r' + 1, fun i ↦ if i = 0 then a else t' (i - 1), rfl, ht'r, ?_, ?_⟩
      · intro i hi; cases i with
        | zero =>
          simp only [↓reduceIte, Nat.add_sub_cancel, ht'0]
          exact ⟨hv_icc.1, hv_mem.2, hv_not_prev⟩
        | succ j => simpa using ht'_step j (Nat.lt_of_succ_lt_succ hi)
      · simpa using ht'_end
    · exact ⟨0, fun _ ↦ a, rfl, hab, fun _ hi ↦ absurd hi (Nat.not_lt_zero _), hPab⟩

/-- Quadratic Lyapunov descent along a block `[u, v]` on which iterates stay within
`K_blk * (‖x u‖ + 1 + ∑ ‖e k‖)`. -/
theorem quadratic_block_descent
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [FiniteDimensional ℝ X]
    {𝒜 : Finset (AffineSubspace ℝ X)} {p : AffineSubspace ℝ X → X}
    (hp : ∀ A ∈ 𝒜, p A ∈ A) {M₀ : ℝ} (hM₀ : ∀ A ∈ 𝒜, ‖p A‖ ≤ M₀) (hM₀0 : 0 ≤ M₀)
    {lam K_blk : ℝ} (hlam2 : lam < 2)
    {x e : ℕ → X} {A : ℕ → AffineSubspace ℝ X} {μ : ℕ → ℝ} {u v : ℕ}
    (huv : u ≤ v) (htraj : IsPerturbedAffineTraj 𝒜 lam x e A μ u v)
    (hx_blk : ∀ n ∈ Finset.Icc u v,
      ‖x n‖ ≤ K_blk * (‖x u‖ + 1 + ∑ k ∈ Finset.Ico u v, ‖e k‖)) :
    ‖x v‖ ^ 2 ≤
      ‖x u‖ ^ 2 -
        (2 - lam) * (∑ k ∈ Finset.Ico u v,
          μ k * ‖x k - Optimization.metricProj (A k : Set X) (x k)‖ ^ 2) +
        2 * M₀ * (∑ k ∈ Finset.Ico u v,
          μ k * ‖x k - Optimization.metricProj (A k : Set X) (x k)‖) +
        (6 * K_blk + 4 * M₀ + 1) * (‖x u‖ + 1 + ∑ k ∈ Finset.Ico u v, ‖e k‖) *
          (∑ k ∈ Finset.Ico u v, ‖e k‖) := by
  set E : ℝ := ∑ k ∈ Finset.Ico u v, ‖e k‖
  set R : ℝ := ‖x u‖ + 1 + E
  have hE_nn : 0 ≤ E := Finset.sum_nonneg (fun _ _ ↦ norm_nonneg _)
  have hR_nn : 0 ≤ R := by positivity
  have hind : ∀ m, u ≤ m → m ≤ v →
      ‖x m‖ ^ 2 ≤
        ‖x u‖ ^ 2 -
          (2 - lam) * (∑ k ∈ Finset.Ico u m,
            μ k * ‖x k - Optimization.metricProj (A k : Set X) (x k)‖ ^ 2) +
          2 * M₀ * (∑ k ∈ Finset.Ico u m,
            μ k * ‖x k - Optimization.metricProj (A k : Set X) (x k)‖) +
          (6 * K_blk + 4 * M₀ + 1) * R * (∑ k ∈ Finset.Ico u m, ‖e k‖) := by
    intro m hum
    induction m, hum using Nat.le_induction with
    | base => intro _; simp
    | succ k huk ih =>
      intro hk1
      have hkv : k ≤ v := Nat.le_of_succ_le hk1
      have hk_in : k ∈ Finset.Ico u v := Finset.mem_Ico.mpr ⟨huk, hk1⟩
      rcases htraj k hk_in with ⟨hAk, hμ0, hμlam, hstep⟩
      set dk := ‖x k - Optimization.metricProj (A k : Set X) (x k)‖
      set y := relaxedProj (A k : Set X) (μ k) (x k)
      have hy_sq := norm_sq_relaxedProj_le_of_mem_base (hp (A k) hAk) hμ0 hμlam (x k)
      have hxk_le : ‖x k‖ ≤ K_blk * R := hx_blk k (Finset.mem_Icc.mpr ⟨huk, hkv⟩)
      have hdk_le : dk ≤ ‖x k‖ + M₀ :=
        le_trans (norm_sub_metricProj_affine_le (hp (A k) hAk) (x k))
          (add_le_add_right (hM₀ (A k) hAk) _)
      have hy_norm : ‖y‖ ≤ (3 * K_blk + 2 * M₀) * R := by
        have hydiff :
            y - x k = -(μ k • (x k - Optimization.metricProj (A k : Set X) (x k))) := by
          simp only [y, relaxedProj_apply]; module
        have hy_tri : ‖y‖ ≤ ‖x k‖ + μ k * dk := by
          have : ‖y‖ ≤ ‖x k‖ + ‖y - x k‖ := by
            simpa [add_sub_cancel] using norm_add_le (x k) (y - x k)
          rwa [hydiff, norm_neg, norm_smul, Real.norm_of_nonneg hμ0] at this
        have hμ2 : μ k ≤ 2 := by linarith
        have hdk0 : 0 ≤ dk := norm_nonneg _
        have h1 : ‖x k‖ + μ k * dk ≤ 3 * (K_blk * R) + 2 * M₀ := by nlinarith
        have h2 : 1 ≤ R := by linarith [norm_nonneg (x u)]
        nlinarith
      have hek_le : ‖e k‖ ≤ R := by
        have hle_E : ‖e k‖ ≤ E := Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hk_in
        linarith [norm_nonneg (x u)]
      have hxk1_sq : ‖x (k + 1)‖ ^ 2 ≤ ‖y‖ ^ 2 + (6 * K_blk + 4 * M₀ + 1) * R * ‖e k‖ := by
        have htri : ‖x (k + 1)‖ ≤ ‖y‖ + ‖e k‖ := hstep ▸ norm_add_le y (e k)
        have hsq1 : ‖x (k + 1)‖ ^ 2 ≤ (‖y‖ + ‖e k‖) ^ 2 := by
          nlinarith [norm_nonneg (x (k + 1)), norm_nonneg y, norm_nonneg (e k)]
        nlinarith [norm_nonneg y, norm_nonneg (e k)]
      have hbase_le : 2 * ‖p (A k)‖ * (μ k * dk) ≤ 2 * M₀ * (μ k * dk) := by
        have := hM₀ (A k) hAk; gcongr
      rw [Finset.sum_Ico_succ_top huk, Finset.sum_Ico_succ_top huk, Finset.sum_Ico_succ_top huk]
      have hih := ih hkv
      linarith
  exact hind v huv le_rfl

/-- Orthogonal decomposition of `W_Bᗮ.starProjection v` along `W₀ᗮ` and `W_Bᗮ ⊓ W₀` when
`W_B ≤ W₀`, together with the corresponding Pythagorean norm identity. -/
theorem orth_decomp_subspace
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {W_B W₀ : Submodule ℝ X} (hW_le : W_B ≤ W₀) (v : X) :
    W_Bᗮ.starProjection v = W₀ᗮ.starProjection v + (W_Bᗮ ⊓ W₀).starProjection v ∧
      ‖W_Bᗮ.starProjection v‖ ^ 2 =
        ‖W₀ᗮ.starProjection v‖ ^ 2 + ‖(W_Bᗮ ⊓ W₀).starProjection v‖ ^ 2 := by
  set U : Submodule ℝ X := W_Bᗮ ⊓ W₀
  set q : X := W₀.starProjection v - W_B.starProjection v
  have hq_mem : q ∈ U := by
    refine ⟨?_, W₀.sub_mem (W₀.starProjection_apply_mem v) (hW_le (W_B.starProjection_apply_mem v))⟩
    have hq_eq : q = (v - W_B.starProjection v) - (v - W₀.starProjection v) := by
      dsimp only [q]; abel
    rw [hq_eq]
    exact W_Bᗮ.sub_mem (W_B.sub_starProjection_mem_orthogonal v)
      (Submodule.orthogonal_le hW_le (W₀.sub_starProjection_mem_orthogonal v))
  have hvq_orth : v - q ∈ Uᗮ := by
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hvq_eq : v - q = (v - W₀.starProjection v) + W_B.starProjection v := by
      dsimp only [q]; abel
    rw [hvq_eq, inner_add_right]
    have h1 : ⟪u, v - W₀.starProjection v⟫ = 0 :=
      Submodule.inner_right_of_mem_orthogonal hu.2 (W₀.sub_starProjection_mem_orthogonal v)
    have h2 : ⟪u, W_B.starProjection v⟫ = 0 :=
      Submodule.inner_left_of_mem_orthogonal (W_B.starProjection_apply_mem v) hu.1
    rw [h1, h2, add_zero]
  have hUq : U.starProjection v = q := by
    have hself : U.starProjection q = q := U.starProjection_eq_self_iff.mpr hq_mem
    have horth_self : Uᗮ.starProjection (v - q) = v - q :=
      Uᗮ.starProjection_eq_self_iff.mpr hvq_orth
    have hval := U.starProjection_orthogonal_val (v - q)
    have hzero : U.starProjection (v - q) = 0 := by
      rw [horth_self] at hval
      exact sub_eq_self.mp hval.symm
    calc U.starProjection v = U.starProjection (q + (v - q)) := by rw [add_sub_cancel]
      _ = U.starProjection q + U.starProjection (v - q) := map_add _ _ _
      _ = q := by rw [hself, hzero, add_zero]
  have hsum : W_Bᗮ.starProjection v = W₀ᗮ.starProjection v + U.starProjection v := by
    have hB : W_B.starProjection v + W_Bᗮ.starProjection v = v :=
      W_B.starProjection_add_starProjection_orthogonal v
    have h0 : W₀.starProjection v + W₀ᗮ.starProjection v = v :=
      W₀.starProjection_add_starProjection_orthogonal v
    rw [hUq]
    dsimp only [q]
    calc W_Bᗮ.starProjection v = v - W_B.starProjection v := eq_sub_of_add_eq' hB
      _ = (W₀.starProjection v + W₀ᗮ.starProjection v) - W_B.starProjection v := by rw [h0]
      _ = W₀ᗮ.starProjection v + (W₀.starProjection v - W_B.starProjection v) := by abel
  have horth_inner : ⟪W₀ᗮ.starProjection v, U.starProjection v⟫ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (U.starProjection_apply_mem v).2
      (W₀ᗮ.starProjection_apply_mem v)
  refine ⟨hsum, ?_⟩
  rw [hsum, norm_add_sq_real, horth_inner]
  ring

/-- One-step contraction of `(W_Bᗮ ⊓ W₀).starProjection` under a relaxed projection onto `A_star`
when `W_B = W₀ ⊓ A_star.direction`, with explicit cross-coupling to `W₀ᗮ.starProjection`. -/
theorem proj_subspace_orth_contract_restricted
    {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [FiniteDimensional ℝ X]
    {W_B W₀ : Submodule ℝ X} {A_star : AffineSubspace ℝ X}
    (hA_mem : (A_star : Set X).Nonempty)
    (hW_eq : W_B = W₀ ⊓ A_star.direction)
    {lam : ℝ} (hlam2 : lam < 2) :
    ∃ (c_star M_star : ℝ),
      0 < c_star ∧ 0 ≤ M_star ∧
      ∀ {x e_step : X} {μ : ℝ}, 0 ≤ μ → μ ≤ lam →
        ‖(W_Bᗮ ⊓ W₀).starProjection (relaxedProj (A_star : Set X) μ x + e_step)‖ ≤
          Real.exp (-c_star ^ 2 * (2 - lam) * μ / 2) *
              ‖(W_Bᗮ ⊓ W₀).starProjection x‖ +
            μ * (‖W₀ᗮ.starProjection x‖ + M_star) + ‖e_step‖ ∧
        ‖W₀ᗮ.starProjection (relaxedProj (A_star : Set X) μ x + e_step)‖ ≤
          (1 + μ) * ‖W₀ᗮ.starProjection x‖ +
            μ * (‖(W_Bᗮ ⊓ W₀).starProjection x‖ + M_star) + ‖e_step‖ := by
  have hW_le₀ : W_B ≤ W₀ := hW_eq ▸ inf_le_left
  have hW_leA : W_B ≤ A_star.direction := hW_eq ▸ inf_le_right
  set U : Submodule ℝ X := W_Bᗮ ⊓ W₀
  rcases hA_mem with ⟨p_star, hp_star⟩
  have hW₀_step : ∀ {x e_step : X} {μ : ℝ}, 0 ≤ μ →
      ‖W₀ᗮ.starProjection (relaxedProj (A_star : Set X) μ x + e_step)‖ ≤
        (1 + μ) * ‖W₀ᗮ.starProjection x‖ + μ * (‖U.starProjection x‖ + ‖p_star‖) + ‖e_step‖ := by
    intro x e_step μ hμ0
    have hdiff : relaxedProj (A_star : Set X) μ x - x =
        -(μ • A_star.directionᗮ.starProjection (x - p_star)) := by
      rw [relaxedProj_affine_eq hp_star μ x]; module
    have horth_WB : A_star.directionᗮ.starProjection (W_B.starProjection x) = 0 := by
      have hmem : W_B.starProjection x ∈ A_star.direction := hW_leA (W_B.starProjection_apply_mem x)
      have hself : A_star.direction.starProjection (W_B.starProjection x) =
          W_B.starProjection x := A_star.direction.starProjection_eq_self_iff.mpr hmem
      have hval := A_star.direction.starProjection_orthogonal_val (W_B.starProjection x)
      rw [hself, sub_self] at hval
      exact hval
    have hdecomp_xp : x - p_star =
        W_B.starProjection x + (W₀ᗮ.starProjection x + U.starProjection x - p_star) := by
      have hB := W_B.starProjection_add_starProjection_orthogonal x
      have hU := (orth_decomp_subspace hW_le₀ x).1
      calc x - p_star = (W_B.starProjection x + W_Bᗮ.starProjection x) - p_star := by rw [hB]
        _ = W_B.starProjection x + (W₀ᗮ.starProjection x + U.starProjection x - p_star) := by
              rw [hU]; abel
    have horth_norm : ‖A_star.directionᗮ.starProjection (x - p_star)‖ ≤
        ‖W₀ᗮ.starProjection x‖ + ‖U.starProjection x‖ + ‖p_star‖ := by
      rw [hdecomp_xp, map_add, horth_WB, zero_add]
      have hle1 :
          ‖A_star.directionᗮ.starProjection
              (W₀ᗮ.starProjection x + U.starProjection x - p_star)‖ ≤
            ‖W₀ᗮ.starProjection x + U.starProjection x - p_star‖ :=
        le_trans (ContinuousLinearMap.le_opNorm _ _)
          (mul_le_of_le_one_left (norm_nonneg _)
            (Submodule.starProjection_norm_le A_star.directionᗮ))
      have hle2 : ‖W₀ᗮ.starProjection x + U.starProjection x - p_star‖ ≤
          ‖W₀ᗮ.starProjection x‖ + ‖U.starProjection x‖ + ‖p_star‖ := by
        linarith [norm_sub_le (W₀ᗮ.starProjection x + U.starProjection x) p_star,
          norm_add_le (W₀ᗮ.starProjection x) (U.starProjection x)]
      exact le_trans hle1 hle2
    have hW₀_norm : ∀ v : X, ‖W₀ᗮ.starProjection v‖ ≤ ‖v‖ := fun v ↦
      le_trans (ContinuousLinearMap.le_opNorm _ _)
        (mul_le_of_le_one_left (norm_nonneg _) (Submodule.starProjection_norm_le W₀ᗮ))
    have hstep_split :
        W₀ᗮ.starProjection (relaxedProj (A_star : Set X) μ x + e_step) =
          W₀ᗮ.starProjection x + W₀ᗮ.starProjection (relaxedProj (A_star : Set X) μ x - x) +
            W₀ᗮ.starProjection e_step := by
      rw [← map_add, ← map_add]
      congr 1
      abel
    have htri : ‖W₀ᗮ.starProjection (relaxedProj (A_star : Set X) μ x + e_step)‖ ≤
        ‖W₀ᗮ.starProjection x‖ +
          ‖W₀ᗮ.starProjection (relaxedProj (A_star : Set X) μ x - x)‖ +
          ‖W₀ᗮ.starProjection e_step‖ := by
      rw [hstep_split]
      linarith [norm_add_le
          (W₀ᗮ.starProjection x + W₀ᗮ.starProjection (relaxedProj (A_star : Set X) μ x - x))
          (W₀ᗮ.starProjection e_step),
        norm_add_le (W₀ᗮ.starProjection x)
          (W₀ᗮ.starProjection (relaxedProj (A_star : Set X) μ x - x))]
    calc ‖W₀ᗮ.starProjection (relaxedProj (A_star : Set X) μ x + e_step)‖
        ≤ ‖W₀ᗮ.starProjection x‖ +
            ‖W₀ᗮ.starProjection (relaxedProj (A_star : Set X) μ x - x)‖ +
            ‖W₀ᗮ.starProjection e_step‖ := htri
      _ ≤ ‖W₀ᗮ.starProjection x‖ + ‖relaxedProj (A_star : Set X) μ x - x‖ + ‖e_step‖ := by
          gcongr
          · exact hW₀_norm _
          · exact hW₀_norm _
      _ = ‖W₀ᗮ.starProjection x‖ +
            μ * ‖A_star.directionᗮ.starProjection (x - p_star)‖ + ‖e_step‖ := by
          rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hμ0]
      _ ≤ ‖W₀ᗮ.starProjection x‖ +
            μ * (‖W₀ᗮ.starProjection x‖ + ‖U.starProjection x‖ + ‖p_star‖) + ‖e_step‖ := by
          gcongr
      _ = (1 + μ) * ‖W₀ᗮ.starProjection x‖ +
            μ * (‖U.starProjection x‖ + ‖p_star‖) + ‖e_step‖ := by ring
  by_cases hU_bot : U = ⊥
  · refine ⟨1, ‖p_star‖, zero_lt_one, norm_nonneg p_star, fun {x e_step μ} hμ0 _ ↦ ?_⟩
    have hU0 : ∀ v : X, U.starProjection v = 0 := fun v ↦ by
      have hmem : U.starProjection v ∈ (⊥ : Submodule ℝ X) :=
        hU_bot ▸ U.starProjection_apply_mem v
      exact (Submodule.mem_bot ℝ).mp hmem
    refine ⟨?_, hW₀_step hμ0⟩
    rw [hU0, norm_zero]
    positivity
  · set π_B := W_Bᗮ.orthogonalProjectionOnto
    set A_star' : AffineSubspace ℝ W_Bᗮ := A_star.map π_B.toAffineMap
    set U' : Submodule ℝ W_Bᗮ := U.comap W_Bᗮ.subtype
    have hA'_mem : (A_star' : Set W_Bᗮ).Nonempty :=
      ⟨π_B p_star, AffineSubspace.mem_map.mpr ⟨p_star, hp_star, rfl⟩⟩
    have hU'_ne : U' ≠ ⊥ := by
      intro hbot
      apply hU_bot
      rw [eq_bot_iff]
      intro z hz
      have hz' : (⟨z, hz.1⟩ : W_Bᗮ) ∈ U' := hz
      rw [hbot, Submodule.mem_bot] at hz'
      exact congrArg Subtype.val hz'
    have hdisj' : U' ⊓ A_star'.direction = ⊥ := by
      rw [eq_bot_iff]
      intro u' hu'
      have hu_U : (u' : X) ∈ U := hu'.1
      have hsum_mem : u' +ᵥ π_B p_star ∈ A_star' :=
        AffineSubspace.vadd_mem_of_mem_direction hu'.2
          (AffineSubspace.mem_map.mpr ⟨p_star, hp_star, rfl⟩)
      rcases AffineSubspace.mem_map.mp hsum_mem with ⟨q, hq, hq_eq⟩
      have hπ_qp : π_B (q - p_star) = u' := by
        rw [map_sub, show π_B q = u' +ᵥ π_B p_star from hq_eq, vadd_eq_add, add_sub_cancel_right]
      have horth_qp : W_Bᗮ.starProjection (q - p_star) = (u' : X) := by
        calc W_Bᗮ.starProjection (q - p_star) = (π_B (q - p_star) : X) := by
              rw [Submodule.starProjection_apply]
          _ = (u' : X) := congrArg Subtype.val hπ_qp
      have hdecomp_qp := W_B.starProjection_add_starProjection_orthogonal (q - p_star)
      rw [horth_qp] at hdecomp_qp
      have hu_dir : (u' : X) ∈ A_star.direction := by
        have hsub : (q - p_star) - W_B.starProjection (q - p_star) = (u' : X) :=
          sub_eq_of_eq_add' hdecomp_qp.symm
        rw [← hsub]
        exact A_star.direction.sub_mem (AffineSubspace.vsub_mem_direction hq hp_star)
          (hW_leA (W_B.starProjection_apply_mem (q - p_star)))
      have hbot : (u' : X) ∈ U ⊓ A_star.direction := ⟨hu_U, hu_dir⟩
      have hU_disj : U ⊓ A_star.direction = ⊥ := by
        dsimp only [U]
        rw [hW_eq, inf_assoc, inf_comm, Submodule.inf_orthogonal_eq_bot]
      rw [hU_disj, Submodule.mem_bot] at hbot
      exact Subtype.ext hbot
    rcases proj_subspace_orth_contract hA'_mem hU'_ne hdisj' hlam2 with
      ⟨c_star, M_star', hc_star, hM_star', hcontract'⟩
    have hU'_norm : ∀ v : X, ‖U'.starProjection (π_B v)‖ = ‖U.starProjection v‖ := by
      intro v
      set q' : W_Bᗮ := U'.starProjection (π_B v)
      have hself_eq : (q' : X) = U.starProjection v := by
        have hmem_U : (q' : X) ∈ U := U'.starProjection_apply_mem (π_B v)
        have horth_U : v - (q' : X) ∈ Uᗮ := by
          rw [Submodule.mem_orthogonal]
          intro u hu
          let u' : W_Bᗮ := ⟨u, hu.1⟩
          have hv_split : v - (q' : X) =
              W_B.starProjection v + ((π_B v - q' : W_Bᗮ) : X) := by
            have hB := W_B.starProjection_add_starProjection_orthogonal v
            have hπ : (π_B v : X) = W_Bᗮ.starProjection v := by
              rw [Submodule.starProjection_apply]
            have hsub_coe : ((π_B v - q' : W_Bᗮ) : X) = (π_B v : X) - (q' : X) := rfl
            rw [hsub_coe, hπ]
            calc v - (q' : X) = (W_B.starProjection v + W_Bᗮ.starProjection v) - (q' : X) := by
                  rw [hB]
              _ = W_B.starProjection v + (W_Bᗮ.starProjection v - (q' : X)) := by abel
          rw [hv_split, inner_add_right]
          have h1 : ⟪u, W_B.starProjection v⟫ = 0 :=
            Submodule.inner_left_of_mem_orthogonal (W_B.starProjection_apply_mem v) hu.1
          have h2 : ⟪u, ((π_B v - q' : W_Bᗮ) : X)⟫ = 0 := by
            change ⟪u', π_B v - q'⟫ = 0
            exact Submodule.inner_right_of_mem_orthogonal hu
              (U'.sub_starProjection_mem_orthogonal (π_B v))
          rw [h1, h2, add_zero]
        have hself : U.starProjection (q' : X) = (q' : X) :=
          U.starProjection_eq_self_iff.mpr hmem_U
        have horth_self : Uᗮ.starProjection (v - (q' : X)) = v - (q' : X) :=
          Uᗮ.starProjection_eq_self_iff.mpr horth_U
        have hval := U.starProjection_orthogonal_val (v - (q' : X))
        have hzero : U.starProjection (v - (q' : X)) = 0 := by
          rw [horth_self] at hval
          exact sub_eq_self.mp hval.symm
        calc (q' : X) = U.starProjection (q' : X) + U.starProjection (v - (q' : X)) := by
              rw [hself, hzero, add_zero]
          _ = U.starProjection ((q' : X) + (v - (q' : X))) := (map_add _ _ _).symm
          _ = U.starProjection v := by rw [add_sub_cancel]
      rw [← hself_eq]
      rfl
    have hU'orth_norm : ∀ v : X, ‖U'ᗮ.starProjection (π_B v)‖ = ‖W₀ᗮ.starProjection v‖ := by
      intro v
      have hpy1 : ‖U'.starProjection (π_B v)‖ ^ 2 + ‖U'ᗮ.starProjection (π_B v)‖ ^ 2 =
          ‖π_B v‖ ^ 2 := by
        have hsum := U'.starProjection_add_starProjection_orthogonal (π_B v)
        have horth := Submodule.inner_right_of_mem_orthogonal
          (U'.starProjection_apply_mem (π_B v)) (U'ᗮ.starProjection_apply_mem (π_B v))
        calc ‖U'.starProjection (π_B v)‖ ^ 2 + ‖U'ᗮ.starProjection (π_B v)‖ ^ 2
            = ‖U'.starProjection (π_B v) + U'ᗮ.starProjection (π_B v)‖ ^ 2 := by
                rw [norm_add_sq_real, horth]; ring
          _ = ‖π_B v‖ ^ 2 := by rw [hsum]
      have hπ_norm : ‖π_B v‖ = ‖W_Bᗮ.starProjection v‖ := by
        rw [Submodule.starProjection_apply]; rfl
      have hpy2 := (orth_decomp_subspace hW_le₀ v).2
      rw [hU'_norm v, hπ_norm, hpy2] at hpy1
      nlinarith [norm_nonneg (U'ᗮ.starProjection (π_B v)), norm_nonneg (W₀ᗮ.starProjection v)]
    refine ⟨c_star, max M_star' ‖p_star‖, hc_star,
      le_trans hM_star' (le_max_left _ _), fun {x e_step μ} hμ0 hμlam ↦ ?_⟩
    refine ⟨?_, ?_⟩
    · have hstep_π : π_B (relaxedProj (A_star : Set X) μ x + e_step) =
          relaxedProj (A_star' : Set W_Bᗮ) μ (π_B x) + π_B e_step := by
        dsimp only [π_B, A_star']
        rw [map_add, orthogonalProjection_relaxedProj_eq_of_le (W := W_B) hW_leA ⟨p_star, hp_star⟩]
      have hπ_e : ‖π_B e_step‖ ≤ ‖e_step‖ :=
        le_trans (ContinuousLinearMap.le_opNorm _ _)
          (mul_le_of_le_one_left (norm_nonneg _) (Submodule.orthogonalProjectionOnto_norm_le W_Bᗮ))
      have hc := hcontract' (x := π_B x) (e_step := π_B e_step) hμ0 hμlam
      rw [← hstep_π, hU'_norm, hU'_norm, hU'orth_norm] at hc
      have hM_le : M_star' ≤ max M_star' ‖p_star‖ := le_max_left _ _
      have hexp_nn : 0 ≤ Real.exp (-c_star ^ 2 * (2 - lam) * μ / 2) := Real.exp_nonneg _
      nlinarith
    · have hM_le : ‖p_star‖ ≤ max M_star' ‖p_star‖ := le_max_right _ _
      have h1 := hW₀_step (x := x) (e_step := e_step) hμ0
      nlinarith

end TrajectoryInduction

end Papers.arxiv_2506_22553

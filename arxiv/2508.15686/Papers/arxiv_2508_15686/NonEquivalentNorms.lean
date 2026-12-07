module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan J. S. Isneri, Josias V. Baca, Lucas
   M. Fernandes, "Norms and Non-Equivalence in Infinite-Dimensional Banach Spaces",
   arXiv:2508.15686, https://arxiv.org/abs/2508.15686. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.RCLike.Basic
public import Papers.arxiv_2508_15686.NormEquivalenceCore

import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Non-Equivalent Norms via Discontinuous Linear Involutions

This module formalizes the first part of Section 3 of Isneri, Baca, and Fernandes
(*Norms and Non-Equivalence in Infinite-Dimensional Banach Spaces*, `arXiv:2508.15686`):
- Remark 3.1: in every infinite-dimensional `𝕜`-normed space `(E, ν₁)`
  (`𝕜 = ℝ` or `ℂ`), there exists an involutive linear bijection `T : E ≃ₗ[𝕜] E` (`T (T u) = u`)
  such that `T` and `T⁻¹` fail to be continuous (`exists_discontinuous_linearEquiv_involution`).
- Theorem 1.3: every infinite-dimensional Banach space `(E, ν₁)` admits a
  second norm `ν₂` such that `(E, ν₂)` is a Banach space and `¬ NormsEquivalent ν₁ ν₂`
  (`theorem1_3`).
- Corollaries 3.2, 3.3, and 3.4: existence of non-equivalent norms preserving the Hilbert space,
  non-separable normed space, and separable normed space structures respectively (`corollary3_1`,
  `corollary3_2`, `corollary3_3`).

## Main declarations

- `exists_discontinuous_linearEquiv_involution`: Remark 3.1.
- `theorem1_3`: Theorem 1.3.
- `corollary3_1`: Corollary 3.2.
- `corollary3_2`: Corollary 3.3.
- `corollary3_3`: Corollary 3.4.

## Source correspondence

- Theorem 1.3 (`Ren-Jos-Luc__2025_.tex:176-178, 331-357`): `theorem1_3`.
- Remark 3.1 (`Ren-Jos-Luc__2025_.tex:359-361`): `exists_discontinuous_linearEquiv_involution`.
- Corollary 3.2 (`Ren-Jos-Luc__2025_.tex:363-365`): `corollary3_1`.
- Corollary 3.3 (`Ren-Jos-Luc__2025_.tex:370-372`): `corollary3_2`.
- Corollary 3.4 (`Ren-Jos-Luc__2025_.tex:379-381`): `corollary3_3`.
-/

public section

namespace Papers.arxiv_2508_15686

section InvolutionConstruction

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]

/-- Any Hamel basis of a non-finite-dimensional `𝕜`-vector space has an infinite index type. -/
private theorem infinite_basis_index {ι : Type*} (b : Module.Basis ι 𝕜 E)
    (hinf : ¬ FiniteDimensional 𝕜 E) : Infinite ι := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  exact hinf (Module.Finite.of_basis b)

/-- Reverse triangle inequality for `VectorNorm`: `ν x - ν y ≤ ν (x - y)`. -/
private theorem vectorNorm_sub_ge_sub (ν : VectorNorm 𝕜 E) (x y : E) :
    ν x - ν y ≤ ν (x - y) := by
  have h1 : ν x ≤ ν (x - y) + ν y := by
    simpa [sub_add_cancel] using ν.add_le' (x - y) y
  linarith

/-- **Remark 3.1**: On any infinite-dimensional `𝕜`-normed space `(E, ν₁)`,
there exists a linear bijection `T : E ≃ₗ[𝕜] E` with `T (T u) = u` for all `u ∈ E` (so `T⁻¹ = T`)
such that neither `T` nor `T⁻¹` is continuous with respect to `ν₁`. -/
theorem exists_discontinuous_linearEquiv_involution (ν₁ : VectorNorm 𝕜 E)
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ T : E ≃ₗ[𝕜] E,
      (∀ u : E, T (T u) = u) ∧
      ¬ @Continuous E E ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace
          ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace T ∧
      ¬ @Continuous E E ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace
          ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace T.symm := by
  let ι := Module.Free.ChooseBasisIndex 𝕜 E
  let b : Module.Basis ι 𝕜 E := Module.Free.chooseBasis 𝕜 E
  have hι_inf : Infinite ι := infinite_basis_index b hinf
  let u : ℕ ↪ ι := Infinite.natEmbedding ι
  have hu_pos : ∀ n : ℕ, 0 < ν₁ (b (u n)) := by
    intro n
    by_contra hle
    push Not at hle
    have h0 : ν₁ (b (u n)) = 0 := le_antisymm hle (ν₁.nonneg _)
    exact b.ne_zero (u n) (ν₁.eq_zero_of_map_eq_zero' _ h0)
  let g : ℕ → 𝕜 := fun n ↦ (((n : ℝ) * ν₁ (b (u n)) : ℝ) : 𝕜)
  let w : ι → 𝕜 := Function.extend u g 0
  let φ : E →ₗ[𝕜] 𝕜 := b.constr 𝕜 w
  have hφ_u : ∀ n : ℕ, φ (b (u n)) = (((n : ℝ) * ν₁ (b (u n)) : ℝ) : 𝕜) := by
    intro n
    simp [φ, w, u.injective.extend_apply, g]
  let n₂ : ℝ := ν₁ (b (u 2))
  have hn₂_pos : 0 < n₂ := hu_pos 2
  let e : E := ((n₂ : 𝕜)⁻¹) • b (u 2)
  have he_norm : ν₁ e = 1 := by
    simp only [e, ν₁.map_smul', norm_inv, RCLike.norm_ofReal, abs_of_pos hn₂_pos]
    exact inv_mul_cancel₀ hn₂_pos.ne'
  have hφ_e : φ e = 2 := by
    simp only [e, map_smul, hφ_u 2, smul_eq_mul]
    have hcast : (((2 : ℕ) : ℝ) * ν₁ (b (u 2)) : ℝ) = 2 * n₂ := by
      norm_num [n₂]
    rw [hcast, RCLike.ofReal_mul, RCLike.ofReal_ofNat]
    have hn₂_k : (n₂ : 𝕜) ≠ 0 := by
      exact_mod_cast hn₂_pos.ne'
    field_simp [hn₂_k]
  let Tₗ : E →ₗ[𝕜] E := LinearMap.id - φ.smulRight e
  have hT_inv : Function.Involutive Tₗ := by
    intro x
    simp only [Tₗ, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
      map_sub, map_smul, hφ_e]
    module
  let T : E ≃ₗ[𝕜] E := LinearEquiv.ofInvolutive Tₗ hT_inv
  have hT_apply : ∀ x : E, T x = x - φ x • e := fun _ ↦ rfl
  have hT_symm : T.symm = T := by
    ext x
    apply T.injective
    rw [T.apply_symm_apply]
    exact (hT_inv x).symm
  have hT_not_cont :
      ¬ @Continuous E E ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace
          ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace T := by
    intro hcont
    have hbound := (@linearMap_continuous_iff_bound 𝕜 _ E E
      ν₁.toNormedAddCommGroup ν₁.toNormedSpace ν₁.toNormedAddCommGroup ν₁.toNormedSpace
      T.toLinearMap).mp hcont
    obtain ⟨C, _, hC⟩ := hbound
    obtain ⟨n, hn⟩ := exists_nat_gt (C + 2)
    have hstep : ν₁ (T (b (u n))) ≤ C * ν₁ (b (u n)) := hC (b (u n))
    have hTun : T (b (u n)) = b (u n) - φ (b (u n)) • e := hT_apply (b (u n))
    have hrev : ν₁ (φ (b (u n)) • e) - ν₁ (b (u n)) ≤ ν₁ (T (b (u n))) := by
      have hneg : ν₁ (T (b (u n))) = ν₁ (φ (b (u n)) • e - b (u n)) := by
        rw [hTun, ← neg_sub, ν₁.neg']
      rw [hneg]
      exact vectorNorm_sub_ge_sub ν₁ (φ (b (u n)) • e) (b (u n))
    have hφ_norm : ν₁ (φ (b (u n)) • e) = (n : ℝ) * ν₁ (b (u n)) := by
      have hnonneg : 0 ≤ (n : ℝ) * ν₁ (b (u n)) := mul_nonneg (Nat.cast_nonneg n) (hu_pos n).le
      simp only [ν₁.map_smul', hφ_u n, RCLike.norm_ofReal, abs_of_nonneg hnonneg, he_norm, mul_one]
    have hcomb : ((n : ℝ) - 1) * ν₁ (b (u n)) ≤ C * ν₁ (b (u n)) := by
      nlinarith
    have hle : (n : ℝ) - 1 ≤ C := le_of_mul_le_mul_right hcomb (hu_pos n)
    linarith
  refine ⟨T, hT_inv, hT_not_cont, ?_⟩
  rw [hT_symm]
  exact hT_not_cont

end InvolutionConstruction

section MainResults

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [AddCommGroup E] [Module 𝕜 E]

/-- **Theorem 1.3**: For every infinite-dimensional Banach space
`(E, ν₁)` over `𝕜` (`ℝ` or `ℂ`), there exists another norm `ν₂` on `E` such that `(E, ν₂)` is
also a Banach space, and `ν₁` and `ν₂` are not equivalent. -/
theorem theorem1_3 (ν₁ : VectorNorm 𝕜 E)
    (hcomplete : @CompleteSpace E ν₁.toNormedAddCommGroup.toUniformSpace)
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ ν₂ : VectorNorm 𝕜 E,
      @CompleteSpace E ν₂.toNormedAddCommGroup.toUniformSpace ∧
      ¬ NormsEquivalent ν₁ ν₂ := by
  obtain ⟨T, _, hT_not_cont, _⟩ := exists_discontinuous_linearEquiv_involution ν₁ hinf
  let _ := ν₁.toNormedAddCommGroup
  let _ := ν₁.toNormedSpace
  refine ⟨VectorNorm.induced T, lemma3_1_c T, ?_⟩
  rw [lemma3_1_g ν₁ T]
  exact Or.inl hT_not_cont

/-- **Corollary 3.3**: If `(E, ν₁)` is an infinite-dimensional
non-separable normed space over `𝕜`, then there exists a norm `ν₂` on `E` such that `(E, ν₂)` is
also non-separable, and `ν₁` and `ν₂` are not equivalent. -/
theorem corollary3_2 (ν₁ : VectorNorm 𝕜 E)
    (hnotsep : ¬ @TopologicalSpace.SeparableSpace E
      ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace)
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ ν₂ : VectorNorm 𝕜 E,
      ¬ @TopologicalSpace.SeparableSpace E
          ν₂.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace ∧
      ¬ NormsEquivalent ν₁ ν₂ := by
  obtain ⟨T, _, hT_not_cont, _⟩ := exists_discontinuous_linearEquiv_involution ν₁ hinf
  let _ := ν₁.toNormedAddCommGroup
  let _ := ν₁.toNormedSpace
  refine ⟨VectorNorm.induced T, lemma3_1_d hnotsep T, ?_⟩
  rw [lemma3_1_g ν₁ T]
  exact Or.inl hT_not_cont

/-- **Corollary 3.4**: If `(E, ν₁)` is an infinite-dimensional
separable normed space over `𝕜`, then there exists a norm `ν₂` on `E` such that `(E, ν₂)` is also
separable, and `ν₁` and `ν₂` are not equivalent. -/
theorem corollary3_3 (ν₁ : VectorNorm 𝕜 E)
    (hsep : @TopologicalSpace.SeparableSpace E
      ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace)
    (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ ν₂ : VectorNorm 𝕜 E,
      @TopologicalSpace.SeparableSpace E
        ν₂.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace ∧
      ¬ NormsEquivalent ν₁ ν₂ := by
  obtain ⟨T, _, hT_not_cont, _⟩ := exists_discontinuous_linearEquiv_involution ν₁ hinf
  let _ := ν₁.toNormedAddCommGroup
  let _ := ν₁.toNormedSpace
  refine ⟨VectorNorm.induced T, @lemma3_1_e 𝕜 _ E _ _ E _ _ hsep T, ?_⟩
  rw [lemma3_1_g ν₁ T]
  exact Or.inl hT_not_cont

end MainResults

section HilbertCorollary

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- **Corollary 3.2**: If `E` is an infinite-dimensional Hilbert space
over `𝕜`, there exists a norm `ν₂` on `E` induced by an inner product such that `(E, ν₂)` is also
a Hilbert space and `ν₂` is not equivalent to the original norm of `E`. -/
theorem corollary3_1 (hinf : ¬ FiniteDimensional 𝕜 E) :
    ∃ ν₂ : VectorNorm 𝕜 E,
      (∃ _ : @InnerProductSpace 𝕜 E _ ν₂.toNormedAddCommGroup.toSeminormedAddCommGroup,
        @CompleteSpace E ν₂.toNormedAddCommGroup.toUniformSpace) ∧
      ¬ NormsEquivalent (VectorNorm.ofNormedSpace 𝕜 E) ν₂ := by
  let ν₁ := VectorNorm.ofNormedSpace 𝕜 E
  obtain ⟨T, _, hT_not_cont, _⟩ := exists_discontinuous_linearEquiv_involution ν₁ hinf
  refine ⟨VectorNorm.induced T, ⟨inducedInnerProductSpace T, lemma3_1_c T⟩, ?_⟩
  rw [lemma3_1_g ν₁ T]
  have htop : ν₁.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace =
      ‹NormedAddCommGroup E›.toUniformSpace.toTopologicalSpace := by
    refine TopologicalSpace.ext_iff.mpr fun s ↦ ?_
    simp only [@Metric.isOpen_iff E ν₁.toNormedAddCommGroup.toPseudoMetricSpace,
      @Metric.isOpen_iff E ‹NormedAddCommGroup E›.toPseudoMetricSpace,
      Metric.mem_ball, Set.subset_def, dist_eq_norm]
    rfl
  rw [← htop]
  exact Or.inl hT_not_cont

end HilbertCorollary

end Papers.arxiv_2508_15686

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

public import PaperLib.Analysis.Normed.BanachBasisCardinality
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2508_15686.HamelBasisPNormCore
public import Papers.arxiv_2508_15686.NormEquivalenceCore

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Topology.Bases

/-!
# Hamel-Basis `p`-Norms, Completeness, and Coordinate Continuity

This module formalizes the remaining Section 1 and Section 4 results of Isneri, Baca, and
Fernandes (*Norms and Non-Equivalence in Infinite-Dimensional Banach Spaces*, `arXiv:2508.15686`),
building on `HamelBasisPNormCore`, `NormEquivalenceCore`, and `BanachBasisCardinality`:

- **Section 1 inner product structure for `p = 2`**: for any `𝕜`-vector space `E` with Hamel
  basis `b`, the `2`-norm `hamelPNorm b 2 _` is induced by an inner product
  (`hamelPNormTwoInnerProductSpace`).
- **Section 4 unnumbered Corollary**: for a nontrivial `𝕜`-vector space `E` and every
  `1 ≤ p ≤ ∞`, `(E, ‖·‖_p)` is separable if and only if the Hamel bases of `E` are countable
  (`hamelPNorm_separable_iff_countable`).
- **Remark 4.4**: continuity of coordinate functionals `b.coord k` with
  respect to a norm `ν` on `E` is equivalent to the bound `‖b.coord k u‖ ≤ M_k * ν u`
  (`coord_continuous_iff_bound`).
- **Theorem 4.3** (`Ren-Jos-Luc__2025_.tex:606-616`, Eq. (4.1)): if every coordinate functional of a
  Hamel basis is bounded with respect to a norm `ν` on `E`, then `(E, ν)` is a Banach space if and
  only if `E` is finite-dimensional (`theorem4_3`).
- **Section 4 unnumbered Corollary**: the coordinate functionals on a Banach space `(E, ν)` are
  continuous if and only if `E` is finite-dimensional (`coord_continuous_iff_finiteDimensional`).
- **Theorem 1.1**: for every `1 ≤ p ≤ ∞`, `(E, ‖·‖_p)` is a Banach space
  if and only if `E` is finite-dimensional (`theorem1_1`).
- **Section 1 & Section 4 Polynomial Examples**: `Polynomial ℝ` cannot be a Banach space under any
  norm (`polynomial_not_complete_any_norm`), and in particular is not a Banach space under the
  maximum-coefficient norm `‖P‖_∞ = max_j |P.coeff j|` (`polynomialMaxCoeffNorm`,
  `polynomial_maxCoeffNorm_not_complete`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2508_15686

open scoped Topology NNReal ENNReal Cardinal

section InnerProductTwo

variable {𝕜 : Type*} {E : Type*} {ι : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- **Section 1** (p. 2): When `p = 2`, the Hamel-basis `2`-norm `hamelPNorm b 2 _` on `E`
defines an inner product on `E`. -/
@[expose, instance_reducible]
noncomputable def hamelPNormTwoInnerProductSpace (b : Module.Basis ι 𝕜 E) :
    @InnerProductSpace 𝕜 E _
      (hamelPNorm b 2 (by norm_num)).toNormedAddCommGroup.toSeminormedAddCommGroup :=
  let _ := (hamelPNorm b 2 (by norm_num)).toNormedAddCommGroup
  { (hamelPNorm b 2 (by norm_num)).toNormedSpace with
    inner := fun u v ↦ (b.repr u).sum fun i x ↦ inner 𝕜 x ((b.repr v) i)
    norm_sq_eq_re_inner := fun u ↦ by
      have hp2 : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
      have htoReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
      have hsum_nonneg : 0 ≤ ∑ i ∈ (b.repr u).support, ‖(b.repr u) i‖ ^ (2 : ℝ) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      change (hamelPNorm b 2 (by norm_num) u) ^ 2 =
        RCLike.re ((b.repr u).sum fun i x ↦ inner 𝕜 x ((b.repr u) i))
      rw [hamelPNorm_apply, finsuppPNorm_apply_of_ne_top (by norm_num) hp2, htoReal,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul hsum_nonneg]
      have hexp : (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 := by norm_num
      rw [hexp, Real.rpow_one]
      simp only [Finsupp.sum, map_sum, ← InnerProductSpace.norm_sq_eq_re_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      norm_num
    conj_inner_symm := fun u v ↦ by
      classical
      let s : Finset ι := (b.repr u).support ∪ (b.repr v).support
      have hvu : ((b.repr v).sum fun i y ↦ inner 𝕜 y ((b.repr u) i)) =
          ∑ i ∈ s, inner 𝕜 ((b.repr v) i) ((b.repr u) i) := by
        refine Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ ?_
        dsimp only
        rw [Finsupp.notMem_support_iff.mp hi, inner_zero_left]
      have huv : ((b.repr u).sum fun i x ↦ inner 𝕜 x ((b.repr v) i)) =
          ∑ i ∈ s, inner 𝕜 ((b.repr u) i) ((b.repr v) i) := by
        refine Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ ?_
        dsimp only
        rw [Finsupp.notMem_support_iff.mp hi, inner_zero_left]
      rw [hvu, huv, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ InnerProductSpace.conj_inner_symm _ _
    add_left := fun u v w ↦ by
      rw [map_add]
      exact Finsupp.sum_add_index' (fun _ ↦ inner_zero_left _)
        (fun i x y ↦ InnerProductSpace.add_left x y ((b.repr w) i))
    smul_left := fun u v r ↦ by
      classical
      let s : Finset ι := (b.repr (r • u)).support ∪ (b.repr u).support
      have h1 : ((b.repr (r • u)).sum fun i x ↦ inner 𝕜 x ((b.repr v) i)) =
          ∑ i ∈ s, inner 𝕜 (r • (b.repr u) i) ((b.repr v) i) := by
        calc ((b.repr (r • u)).sum fun i x ↦ inner 𝕜 x ((b.repr v) i))
          _ = ∑ i ∈ s, inner 𝕜 ((b.repr (r • u)) i) ((b.repr v) i) := by
            refine Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ ?_
            dsimp only
            rw [Finsupp.notMem_support_iff.mp hi, inner_zero_left]
          _ = ∑ i ∈ s, inner 𝕜 (r • (b.repr u) i) ((b.repr v) i) := by
            simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply]
      have h2 : ((b.repr u).sum fun i x ↦ inner 𝕜 x ((b.repr v) i)) =
          ∑ i ∈ s, inner 𝕜 ((b.repr u) i) ((b.repr v) i) := by
        refine Finset.sum_subset Finset.subset_union_right fun i _ hi ↦ ?_
        dsimp only
        rw [Finsupp.notMem_support_iff.mp hi, inner_zero_left]
      rw [h1, h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ InnerProductSpace.smul_left _ _ r }

/-- Evaluation of the inner product on `(E, ‖·‖_2)` as a `Finsupp.sum`. -/
theorem hamelPNorm_two_inner_eq_sum (b : Module.Basis ι 𝕜 E) (u v : E) :
    @inner 𝕜 E (hamelPNormTwoInnerProductSpace b).toInner u v =
      (b.repr u).sum fun i x ↦ inner 𝕜 x ((b.repr v) i) :=
  rfl

/-- Simp-normal-form evaluation of the inner product on `(E, ‖·‖_2)`. -/
@[simp]
theorem hamelPNorm_two_inner_eq_sum_conj (b : Module.Basis ι 𝕜 E) (u v : E) :
    @inner 𝕜 E (hamelPNormTwoInnerProductSpace b).toInner u v =
      (b.repr u).sum fun i x ↦ (b.repr v) i * (starRingEnd 𝕜) x := by
  simp only [hamelPNorm_two_inner_eq_sum, RCLike.inner_apply]

/-- Evaluation of the inner product on `(E, ‖·‖_2)` over the joint support of coordinates. -/
theorem hamelPNorm_two_inner_apply (b : Module.Basis ι 𝕜 E) [DecidableEq ι] (u v : E) :
    @inner 𝕜 E (hamelPNormTwoInnerProductSpace b).toInner u v =
      ∑ i ∈ (b.repr u).support ∪ (b.repr v).support,
        inner 𝕜 ((b.repr u) i) ((b.repr v) i) := by
  rw [hamelPNorm_two_inner_eq_sum]
  refine Finset.sum_subset Finset.subset_union_left fun i _ hi ↦ ?_
  dsimp only
  rw [Finsupp.notMem_support_iff.mp hi, inner_zero_left]

end InnerProductTwo

section Section4Results

section PrivateHelpers

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem basis_index_countable_iff.{u, v, w} {E : Type w} [AddCommGroup E] [Module 𝕜 E]
    {ι : Type u} {ι' : Type v} (b : Module.Basis ι 𝕜 E) (b' : Module.Basis ι' 𝕜 E) :
    Countable ι ↔ Countable ι' := by
  have h1 := b.mk_eq_rank
  have h2 := b'.mk_eq_rank
  have hlift : Cardinal.lift.{max w v, u} (Cardinal.mk ι) =
      Cardinal.lift.{max w u, v} (Cardinal.mk ι') := by
    have h1' := congrArg Cardinal.lift.{max w v} h1
    have h2' := congrArg Cardinal.lift.{max w u} h2
    simp only [Cardinal.lift_lift] at h1' h2'
    exact h1'.trans h2'.symm
  simp only [← Cardinal.mk_le_aleph0_iff]
  have h_aleph : Cardinal.lift.{max w v, u} ℵ₀ = Cardinal.lift.{max w u, v} ℵ₀ := by simp
  rw [← Cardinal.lift_le.{max w v}, hlift, h_aleph, Cardinal.lift_le.{max w u}]

private theorem finiteDimensional_iff_basis_finite {E : Type*} {ι : Type*}
    [AddCommGroup E] [Module 𝕜 E] (b : Module.Basis ι 𝕜 E) :
    FiniteDimensional 𝕜 E ↔ Finite ι := by
  constructor
  · intro _
    exact Module.Basis.finite_index_of_rank_lt_aleph0 b (Module.rank_lt_aleph0 𝕜 E)
  · intro _
    have : FiniteDimensional 𝕜 (ι →₀ 𝕜) :=
      Module.Finite.of_basis (Finsupp.basisSingleOne : Module.Basis ι 𝕜 (ι →₀ 𝕜))
    exact b.repr.symm.finiteDimensional

private theorem hamelPNorm_eq_induced {E : Type*} {ι : Type*} [AddCommGroup E] [Module 𝕜 E]
    (b : Module.Basis ι 𝕜 E) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    hamelPNorm b p hp = @VectorNorm.induced 𝕜 _ E _ _ (ι →₀ 𝕜)
      (finsuppPNorm 𝕜 ι p hp).toNormedAddCommGroup
      (finsuppPNorm 𝕜 ι p hp).toNormedSpace b.repr := by
  ext u
  rw [hamelPNorm_apply, @VectorNorm.induced_apply 𝕜 _ E _ _ (ι →₀ 𝕜)
    (finsuppPNorm 𝕜 ι p hp).toNormedAddCommGroup
    (finsuppPNorm 𝕜 ι p hp).toNormedSpace b.repr u]
  rfl

private theorem induced_symm_hamelPNorm_eq {E : Type*} {ι : Type*} [AddCommGroup E] [Module 𝕜 E]
    (b : Module.Basis ι 𝕜 E) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    @VectorNorm.induced 𝕜 _ (ι →₀ 𝕜) _ _ E
      (hamelPNorm b p hp).toNormedAddCommGroup
      (hamelPNorm b p hp).toNormedSpace b.repr.symm =
      finsuppPNorm 𝕜 ι p hp := by
  ext f
  rw [@VectorNorm.induced_apply 𝕜 _ (ι →₀ 𝕜) _ _ E
      (hamelPNorm b p hp).toNormedAddCommGroup
      (hamelPNorm b p hp).toNormedSpace b.repr.symm f,
    VectorNorm.norm_toNormedAddCommGroup, hamelPNorm_apply, b.repr.apply_symm_apply]

end PrivateHelpers

variable {𝕜 : Type*} {E : Type*} {ι : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]

/-- **Section 4, unnumbered Corollary** (p. 11): Let `E` be a `𝕜`-vector space (in particular a
nontrivial one) and `1 ≤ p ≤ ∞`. Then `(E, ‖·‖_p)` is separable if and only if the Hamel bases of
`E` are countable. -/
theorem hamelPNorm_separable_iff_countable (b : Module.Basis ι 𝕜 E)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    @TopologicalSpace.SeparableSpace E
      (hamelPNorm b p hp).toNormedAddCommGroup.toUniformSpace.toTopologicalSpace ↔
      Countable ι ∧ ∀ {ι' : Type*}, Nonempty (Module.Basis ι' 𝕜 E) → Countable ι' := by
  have h_iff_ι :
      @TopologicalSpace.SeparableSpace E
        (hamelPNorm b p hp).toNormedAddCommGroup.toUniformSpace.toTopologicalSpace ↔
        Countable ι := by
    constructor
    · intro hsep
      let νind := @VectorNorm.induced 𝕜 _ (ι →₀ 𝕜) _ _ E
        (hamelPNorm b p hp).toNormedAddCommGroup (hamelPNorm b p hp).toNormedSpace
        b.repr.symm
      have hsep_ind : @TopologicalSpace.SeparableSpace (ι →₀ 𝕜)
          νind.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace :=
        @lemma3_1_e 𝕜 _ (ι →₀ 𝕜) _ _ E
          (hamelPNorm b p hp).toNormedAddCommGroup (hamelPNorm b p hp).toNormedSpace
          hsep b.repr.symm
      have hν_eq : νind = finsuppPNorm 𝕜 ι p hp := induced_symm_hamelPNorm_eq b p hp
      rw [hν_eq] at hsep_ind
      exact (finsuppPNorm_separable_iff_countable 𝕜 ι p hp).mp hsep_ind
    · intro hcount
      have hsep_f := finsuppPNorm_separable_of_countable (𝕜 := 𝕜) (ι := ι) hp
      let νind := @VectorNorm.induced 𝕜 _ E _ _ (ι →₀ 𝕜)
        (finsuppPNorm 𝕜 ι p hp).toNormedAddCommGroup (finsuppPNorm 𝕜 ι p hp).toNormedSpace
        b.repr
      have hsep_ind : @TopologicalSpace.SeparableSpace E
          νind.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace :=
        @lemma3_1_e 𝕜 _ E _ _ (ι →₀ 𝕜)
          (finsuppPNorm 𝕜 ι p hp).toNormedAddCommGroup (finsuppPNorm 𝕜 ι p hp).toNormedSpace
          hsep_f b.repr
      have hν_eq : νind = hamelPNorm b p hp := (hamelPNorm_eq_induced b p hp).symm
      rwa [hν_eq] at hsep_ind
  rw [h_iff_ι]
  exact ⟨fun h ↦ ⟨h, fun ⟨b'⟩ ↦ (basis_index_countable_iff b b').mp h⟩, fun h ↦ h.1⟩

/-- **Remark 4.4**: For a norm `ν` on `E` and a Hamel basis
`b : Module.Basis ι 𝕜 E`, the coordinate functional `b.coord k : E →ₗ[𝕜] 𝕜` is continuous with
respect to `ν` if and only if there exists `M > 0` such that `‖b.coord k u‖ ≤ M * ν u` for all
`u ∈ E`. -/
theorem coord_continuous_iff_bound (ν : VectorNorm 𝕜 E) (b : Module.Basis ι 𝕜 E) (k : ι) :
    @Continuous E 𝕜 ν.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace _ (b.coord k) ↔
      ∃ M : ℝ, 0 < M ∧ ∀ u : E, ‖b.coord k u‖ ≤ M * ν u :=
  @linearMap_continuous_iff_bound 𝕜 _ E 𝕜
    ν.toNormedAddCommGroup ν.toNormedSpace inferInstance inferInstance (b.coord k)

/-- **Theorem 4.3** (`Ren-Jos-Luc__2025_.tex:606-616`, Eq. (4.1)):
Let `(E, ν)` be a normed space and `b : Module.Basis ι 𝕜 E` a Hamel basis. Suppose that for each
`k ∈ ι`, there exists `M_k > 0` such that `‖b.coord k u‖ ≤ M_k * ν u` for all `u ∈ E`. Then
`(E, ν)` is a Banach space if and only if `E` is finite-dimensional. -/
theorem theorem4_3 (ν : VectorNorm 𝕜 E) (b : Module.Basis ι 𝕜 E)
    (hcoord : ∀ k : ι, ∃ M : ℝ, 0 < M ∧ ∀ u : E, ‖b.coord k u‖ ≤ M * ν u) :
    @CompleteSpace E ν.toNormedAddCommGroup.toUniformSpace ↔ FiniteDimensional 𝕜 E := by
  let _ := ν.toNormedAddCommGroup
  let _ := ν.toNormedSpace
  constructor
  · intro hcomp
    by_contra hnotfd
    have hinf : Infinite ι := not_finite_iff_infinite.mp
      fun hfin ↦ hnotfd ((finiteDimensional_iff_basis_finite (𝕜 := 𝕜) (E := E) b).mpr hfin)
    let k : ℕ ↪ ι := Infinite.natEmbedding ι
    have hb_pos : ∀ m : ℕ, 0 < ν (b (k m)) := by
      intro m
      by_contra hle
      push Not at hle
      have h0 : ν (b (k m)) = 0 := le_antisymm hle (ν.nonneg (b (k m)))
      exact b.ne_zero (k m) (ν.eq_zero_of_map_eq_zero' (b (k m)) h0)
    let coeff : ℕ → 𝕜 := fun m ↦ (((2 : ℝ) ^ (m + 1) * ν (b (k m)) : ℝ) : 𝕜)⁻¹
    let term : ℕ → E := fun m ↦ coeff m • b (k m)
    have hterm_norm : ∀ m : ℕ, ν (term m) = (1 / 2 : ℝ) ^ (m + 1) := by
      intro m
      have hden_pos : 0 < (2 : ℝ) ^ (m + 1) * ν (b (k m)) := mul_pos (by positivity) (hb_pos m)
      simp only [term, coeff, ν.map_smul', norm_inv, RCLike.norm_ofReal, abs_of_pos hden_pos]
      rw [mul_inv, mul_assoc, inv_mul_cancel₀ (hb_pos m).ne', mul_one, one_div, inv_pow]
    have hsumm_geom : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 1)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective
        (fun _ _ h ↦ by omega)
    have hsumm : Summable term :=
      Summable.of_norm_bounded hsumm_geom (fun m ↦ (hterm_norm m).le)
    let u : E := ∑' m : ℕ, term m
    have hu_hasSum : HasSum term u := hsumm.hasSum
    have hcoord_u : ∀ j : ℕ, b.coord (k j) u = coeff j := by
      intro j
      have hcont : Continuous (b.coord (k j)) :=
        (coord_continuous_iff_bound ν b (k j)).mpr (hcoord (k j))
      let clm : E →L[𝕜] 𝕜 := ⟨b.coord (k j), hcont⟩
      have hmap : HasSum (fun m : ℕ ↦ clm (term m)) (clm u) := clm.hasSum hu_hasSum
      have hsingle : HasSum (fun m : ℕ ↦ clm (term m)) (coeff j) := by
        have hzero : ∀ m : ℕ, m ≠ j → clm (term m) = 0 := by
          intro m hmj
          have hne : k j ≠ k m := fun h ↦ hmj (k.injective h.symm)
          simp [clm, term, b.repr_self, Finsupp.single_eq_of_ne hne]
        have h1 : clm (term j) = coeff j := by
          simp [clm, term]
        rw [← h1]
        exact hasSum_single j hzero
      exact hmap.unique hsingle
    have hsub : Set.range k ⊆ (b.repr u).support := by
      rintro _ ⟨j, rfl⟩
      simp only [Finset.mem_coe, Finsupp.mem_support_iff]
      change b.coord (k j) u ≠ 0
      rw [hcoord_u j]
      have hden_pos : 0 < (2 : ℝ) ^ (j + 1) * ν (b (k j)) := mul_pos (by positivity) (hb_pos j)
      simp only [coeff, ne_eq, inv_eq_zero, RCLike.ofReal_eq_zero]
      exact hden_pos.ne'
    exact (Set.infinite_range_of_injective k.injective)
      ((b.repr u).support.finite_toSet.subset hsub)
  · intro hfd
    exact FiniteDimensional.completeSpace 𝕜 E

/-- **Section 4, unnumbered Corollary** (p. 11): For a Banach space `(E, ν)` and any Hamel
basis `b : Module.Basis ι 𝕜 E`, every coordinate functional `b.coord k` is continuous if and only
if `E` is finite-dimensional. -/
theorem coord_continuous_iff_finiteDimensional (ν : VectorNorm 𝕜 E)
    (hcomp : @CompleteSpace E ν.toNormedAddCommGroup.toUniformSpace)
    (b : Module.Basis ι 𝕜 E) :
    (∀ k : ι, @Continuous E 𝕜 ν.toNormedAddCommGroup.toUniformSpace.toTopologicalSpace _
      (b.coord k)) ↔ FiniteDimensional 𝕜 E := by
  constructor
  · intro hcont
    exact (theorem4_3 ν b fun k ↦ (coord_continuous_iff_bound ν b k).mp (hcont k)).mp hcomp
  · intro hfd k
    let _ := ν.toNormedAddCommGroup
    let _ := ν.toNormedSpace
    exact LinearMap.continuous_of_finiteDimensional (b.coord k)

/-- **Theorem 1.1**: Let `E` be a `𝕜`-vector space with Hamel basis
`b : Module.Basis ι 𝕜 E` and `1 ≤ p ≤ ∞`. Then `(E, ‖·‖_p)` is a Banach space if and only if
`E` is finite-dimensional. -/
theorem theorem1_1 (b : Module.Basis ι 𝕜 E) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    @CompleteSpace E (hamelPNorm b p hp).toNormedAddCommGroup.toUniformSpace ↔
      FiniteDimensional 𝕜 E := by
  by_cases hp_top : p = ⊤
  · subst hp_top
    refine theorem4_3 (hamelPNorm b ⊤ hp) b fun k ↦ ⟨1, zero_lt_one, fun u ↦ ?_⟩
    rw [one_mul, hamelPNorm_apply]
    exact norm_apply_le_finsuppPNorm hp (b.repr u) k
  · constructor
    · intro hcomp
      by_contra hnotfd
      have hinf : Infinite ι := not_finite_iff_infinite.mp
        fun hfin ↦ hnotfd ((finiteDimensional_iff_basis_finite (𝕜 := 𝕜) (E := E) b).mpr hfin)
      have hcomp_f : @CompleteSpace (ι →₀ 𝕜)
          (finsuppPNorm 𝕜 ι p hp).toNormedAddCommGroup.toUniformSpace := by
        have hcomp_ind := @lemma3_1_c 𝕜 _ (ι →₀ 𝕜) _ _ E
          (hamelPNorm b p hp).toNormedAddCommGroup (hamelPNorm b p hp).toNormedSpace
          hcomp b.repr.symm
        change @CompleteSpace (ι →₀ 𝕜)
          (@VectorNorm.induced 𝕜 _ (ι →₀ 𝕜) _ _ E
            (hamelPNorm b p hp).toNormedAddCommGroup (hamelPNorm b p hp).toNormedSpace
            b.repr.symm).toNormedAddCommGroup.toUniformSpace at hcomp_ind
        rwa [induced_symm_hamelPNorm_eq b p hp] at hcomp_ind
      exact lemma4_1_a 𝕜 ι p hp hp_top hcomp_f
    · intro hfd
      let _ := (hamelPNorm b p hp).toNormedAddCommGroup
      let _ := (hamelPNorm b p hp).toNormedSpace
      exact FiniteDimensional.completeSpace 𝕜 E

end Section4Results

section PolynomialExamples

/-- The maximum-coefficient norm `‖P‖ = max_j |P.coeff j|` on `Polynomial ℝ`, equal to the
Hamel-basis `∞`-norm with respect to the monomial basis `{1, t, t^2, ...}` (Section 4,
unnumbered Example, p. 12). -/
noncomputable def polynomialMaxCoeffNorm : VectorNorm ℝ (Polynomial ℝ) :=
  hamelPNorm (Polynomial.basisMonomials ℝ) ⊤ le_top

@[simp]
theorem polynomialMaxCoeffNorm_apply (P : Polynomial ℝ) :
    polynomialMaxCoeffNorm P = ((P.support.sup fun j ↦ ‖P.coeff j‖₊ : ℝ≥0) : ℝ) := by
  rw [polynomialMaxCoeffNorm, hamelPNorm_apply, finsuppPNorm_apply_top]
  rfl

/-- **Section 1** (p. 3): The space of real polynomials `Polynomial ℝ` cannot be a Banach space
under any norm, since its monomial Hamel basis is countable whereas every Hamel basis of an
infinite-dimensional Banach space has cardinality at least `𝔠`. -/
theorem polynomial_not_complete_any_norm (ν : VectorNorm ℝ (Polynomial ℝ)) :
    ¬ @CompleteSpace (Polynomial ℝ) ν.toNormedAddCommGroup.toUniformSpace := by
  intro hcomp
  have hinf : ¬ FiniteDimensional ℝ (Polynomial ℝ) := fun hfd ↦ by
    have _ := (finiteDimensional_iff_basis_finite (Polynomial.basisMonomials ℝ)).mp hfd
    exact not_finite ℕ
  have hcard : Cardinal.continuum.{0} ≤ Cardinal.mk ℕ :=
    @NormedSpace.continuum_le_card_basis_of_complete ℝ _ (Polynomial ℝ)
      ν.toNormedAddCommGroup ν.toNormedSpace hcomp hinf ℕ (Polynomial.basisMonomials ℝ)
  exact not_le_of_gt Cardinal.aleph0_lt_continuum (by simpa using hcard)

/-- **Section 4, unnumbered Example** (p. 12): The space of real polynomials `Polynomial ℝ`
equipped with `‖P‖ = max_j |P.coeff j|` is not a Banach space. -/
theorem polynomial_maxCoeffNorm_not_complete :
    ¬ @CompleteSpace (Polynomial ℝ) polynomialMaxCoeffNorm.toNormedAddCommGroup.toUniformSpace := by
  intro hcomp
  have hfd : FiniteDimensional ℝ (Polynomial ℝ) :=
    (theorem1_1 (Polynomial.basisMonomials ℝ) ⊤ le_top).mp hcomp
  have _ := (finiteDimensional_iff_basis_finite (Polynomial.basisMonomials ℝ)).mp hfd
  exact not_finite ℕ

end PolynomialExamples

end Papers.arxiv_2508_15686

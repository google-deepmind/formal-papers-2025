module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gavin Robertson, "Spectral Properties of the
Gramian of Finite Ultrametric Spaces", arXiv:2504.14840 (v1), https://arxiv.org/abs/2504.14840v1.
Original paper copyright (c) 2025 Gavin Robertson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import PaperLib.Topology.MetricSpace.NegativeType.Basic
public import Papers.arxiv_2504_14840.Ultrametric

import PaperLib.Topology.MetricSpace.NegativeType.Schoenberg
import PaperLib.Topology.MetricSpace.NegativeType.Supremal
import PaperLib.Topology.MetricSpace.NegativeType.Ultrametric

/-!
# Tuple Characterizations of Negative Type, Affine-Independent Embeddings, and the Gap $\Gamma_X(p)$

Formalizes the finite-tuple negative-type characterizations, Li–Weston's affine-independent
Hilbert-space embedding theorem, the Doust–Weston $p$-negative type gap $\Gamma_X(p)$, its
positivity characterization of strict $p$-negative type on finite metric spaces (and finite
ultrametric spaces), and Li–Weston's quantitative exponent-extension interval $[p, p + \epsilon)$
from Sections 1 and 3 of Gavin Robertson, *Spectral Properties Of The Gramian Of Finite Ultrametric
Spaces* (`arXiv:2504.14840v1`), building directly on
`PaperLib.Topology.MetricSpace.NegativeType`.

## Main declarations

- **Finite-tuple characterizations of `Metric.IsPNegativeType` and `Metric.IsStrictPNegativeType`**:
  `isPNegativeType_iff_forall_fin`, `isPNegativeType_iff_forall_injective`,
  `isStrictPNegativeType_iff_forall_injective_lt`,
  `isStrictPNegativeType_iff_forall_injective_eq_zero`.
- **Li–Weston affine-independent Hilbert-space embedding theorem**:
  `sum_distPow_mul_eq_neg_two_mul_norm_sq`,
  `isStrictPNegativeType_iff_exists_hilbert_affineIndependent`.
- **Doust–Weston $p$-negative type gap**:
  `IsNegativeTypeGapBound`, `isNegativeTypeGapBound_def`, `negativeTypeGap`, `negativeTypeGap_def`,
  `negativeTypeGap_nonneg`, `isNegativeTypeGapBound_le_distPow`, `isGreatest_negativeTypeGap`,
  `isStrictPNegativeType_of_negativeTypeGap_pos`, `isStrictPNegativeType_iff_negativeTypeGap_pos`,
  `negativeTypeGap_pos_of_isUltrametricDist`.
- **Li–Weston quantitative exponent extension**:
  `maxDist`, `maxDist_def`, `maxDist_eq_max'`, `maxDist_pos`, `dist_le_maxDist`,
  `isGreatest_maxDist`, `minDistNe`, `minDistNe_def`, `minDistNe_eq_minPosDist`, `distRatio`,
  `distRatio_def`, `one_le_distRatio`, `isStrictPNegativeType_of_distRatio_eq_one`,
  `liWestonGamma`, `liWestonGamma_def`, `liWestonGamma_pos`, `liWestonEpsilon`,
  `liWestonEpsilon_def`, `liWestonEpsilon_pos`,
  `isStrictPNegativeType_of_mem_Ico_liWestonEpsilon`.

## Source correspondence

- `main.tex` (`arXiv:2504.14840v1`):
  - Section 1:
    - Definition 1.1 (lines 55–60): `isPNegativeType_iff_forall_injective`,
      `isStrictPNegativeType_iff_forall_injective_eq_zero`,
      `isStrictPNegativeType_iff_forall_injective_lt` (connecting directly to `Metric.distPow`,
      `Metric.IsPNegativeType`, and `Metric.IsStrictPNegativeType`).
    - Theorem 1.2 (2) (line 68): `isStrictPNegativeType_iff_exists_hilbert_affineIndependent`
      (alongside `Metric.isPNegativeType_iff_exists_hilbert_embedding`,
      `Metric.IsPNegativeType.isStrictPNegativeType_of_lt`, `Metric.supremalPNegativeType`,
      `Metric.setOf_isPNegativeType_eq_Icc`, and `Metric.setOf_isPNegativeType_eq_Ici` from
      `PaperLib.Topology.MetricSpace.NegativeType`).
    - Lines 78–86: `IsNegativeTypeGapBound`, `negativeTypeGap`,
      `isStrictPNegativeType_iff_negativeTypeGap_pos`, `maxDist`, `distRatio`, `liWestonGamma`,
      `liWestonEpsilon`, `isStrictPNegativeType_of_mem_Ico_liWestonEpsilon`,
      `isStrictPNegativeType_of_distRatio_eq_one`.
  - Section 3:
    - Line 175: `negativeTypeGap_pos_of_isUltrametricDist` (alongside
      `Metric.supremalPNegativeType_eq_top_iff_isUltrametricDist` from
      `PaperLib.Topology.MetricSpace.NegativeType`).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2504_14840

/-! ### 1. Finite-Tuple Characterizations of Negative Type and Strict Negative Type -/

section TupleCharacterizations

/-- Unconditional finite-tuple characterization of `Metric.IsPNegativeType`: a pseudometric space
`X` has $p$-negative type if and only if every zero-sum $p$-power distance quadratic form on any
finite tuple `x : Fin n → X` is nonpositive. -/
theorem isPNegativeType_iff_forall_fin {X : Type*} [PseudoMetricSpace X] {p : ℝ} :
    Metric.IsPNegativeType p X ↔
      ∀ (n : ℕ) (x : Fin n → X) (ξ : Fin n → ℝ), ∑ i, ξ i = 0 →
        ∑ i, ∑ j, Metric.distPow p (x i) (x j) * ξ i * ξ j ≤ 0 := by
  rw [Metric.isPNegativeType_iff_isConditionallyNegDef, TauCeti.isConditionallyNegDef_iff]
  refine ⟨fun ⟨_, h⟩ n x ξ hξ ↦ (h n x ξ hξ).trans_eq' ?_,
    fun h ↦ ⟨Metric.distPow_comm p, fun n x ξ hξ ↦ (h n x ξ hξ).trans_eq' ?_⟩⟩ <;>
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Injective-tuple characterization of `Metric.IsPNegativeType`: a pseudometric space `X` has
$p$-negative type if and only if every zero-sum $p$-power distance quadratic form on `2 ≤ n`
pairwise distinct points is nonpositive. -/
theorem isPNegativeType_iff_forall_injective {X : Type*} [PseudoMetricSpace X] {p : ℝ} :
    Metric.IsPNegativeType p X ↔
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ (x : Fin n → X), Function.Injective x →
        ∀ (ξ : Fin n → ℝ), ∑ i, ξ i = 0 →
          ∑ i, ∑ j, Metric.distPow p (x i) (x j) * ξ i * ξ j ≤ 0 := by
  rw [isPNegativeType_iff_forall_fin]
  refine ⟨fun h n _ x _ ξ hξ ↦ h n x ξ hξ, fun h n x ξ hξ0 ↦ ?_⟩
  classical
  let s : Finset X := Finset.univ.image x
  let η (u : X) : ℝ := ∑ i ∈ Finset.univ.filter (fun i ↦ x i = u), ξ i
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin n)), x i ∈ s :=
    fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i)
  have hη_sum : ∑ u ∈ s, η u = 0 := by
    dsimp only [η]
    rwa [Finset.sum_fiberwise_of_maps_to hmaps]
  have hquad_eq : (∑ i, ∑ j, Metric.distPow p (x i) (x j) * ξ i * ξ j) =
      ∑ u ∈ s, ∑ v ∈ s, Metric.distPow p u v * η u * η v := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hinner (i : Fin n) (hi : i ∈ Finset.univ.filter (fun i ↦ x i = u)) :
        (∑ j, Metric.distPow p (x i) (x j) * ξ i * ξ j) =
          ∑ v ∈ s, Metric.distPow p u v * ξ i * η v := by
      rw [(Finset.mem_filter.mp hi).2, ← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      dsimp only [η]
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    dsimp only [η]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
  rw [hquad_eq]
  by_cases hs : s.card < 2
  · refine (Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_).le
    rw [Finset.card_le_one.mp (by omega) u hu v hv, Metric.distPow_self, zero_mul, zero_mul]
  · push Not at hs
    let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    have hζ : ∑ k, η (e k).1 = 0 := by
      rw [e.sum_comp (fun u : s ↦ η u.1), Finset.sum_coe_sort s, hη_sum]
    rw [← Finset.sum_coe_sort s]
    simp_rw [← Finset.sum_coe_sort s]
    rw [← Fintype.sum_equiv e
      (fun k ↦ ∑ l, Metric.distPow p (e k).1 (e l).1 * η (e k).1 * η (e l).1)
      (fun u : s ↦ ∑ v : s, Metric.distPow p u.1 v.1 * η u.1 * η v.1)
      fun k ↦ e.sum_comp (fun v : s ↦ Metric.distPow p (e k).1 v.1 * η (e k).1 * η v.1)]
    exact h hs (fun k ↦ (e k).1) (Subtype.val_injective.comp e.injective) _ hζ

/-- Strict-inequality injective-tuple characterization of `Metric.IsStrictPNegativeType`: a
pseudometric space `X` has strict $p$-negative type if and only if every nontrivial zero-sum
$p$-power distance quadratic form on `2 ≤ n` pairwise distinct points is strictly negative. -/
theorem isStrictPNegativeType_iff_forall_injective_lt {X : Type*} [PseudoMetricSpace X] {p : ℝ} :
    Metric.IsStrictPNegativeType p X ↔
      ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ (x : Fin n → X), Function.Injective x →
        ∀ (ξ : Fin n → ℝ), ∑ i, ξ i = 0 → ξ ≠ 0 →
          ∑ i, ∑ j, Metric.distPow p (x i) (x j) * ξ i * ξ j < 0 := by
  rw [Metric.isStrictPNegativeType_iff]
  constructor
  · intro h n _ x hx ξ hξ0 hξ_ne
    classical
    let s : Finset X := Finset.univ.image x
    let e : Fin n ≃ s := Equiv.ofBijective
      (fun i ↦ ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩)
      ⟨fun i j hij ↦ hx (Subtype.mk.inj hij), fun ⟨y, hy⟩ ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
        exact ⟨i, rfl⟩⟩
    let η : EuclideanSpace ℝ s := WithLp.toLp 2 fun u : s ↦ ξ (e.symm u)
    have hη_mem : η ∈ EuclideanSpace.zeroSumSubmodule s := by
      rw [EuclideanSpace.mem_zeroSumSubmodule_iff]
      change ∑ u : s, ξ (e.symm u) = 0
      rw [e.symm.sum_comp ξ, hξ0]
    have hη_ne : η ≠ 0 := fun h0 ↦ hξ_ne <| funext fun i ↦ by
      have hi : η.ofLp (e i) = 0 := by simp [h0]
      simpa [η] using hi
    have hlt := h s η hη_mem hη_ne
    rw [Metric.inner_pDistLin_self] at hlt
    have hquad :
        (∑ u : s, ∑ v : s, Metric.distPow p u v * η.ofLp u * η.ofLp v) =
          ∑ i : Fin n, ∑ j : Fin n, Metric.distPow p (x i) (x j) * ξ i * ξ j := by
      refine Fintype.sum_equiv e.symm _ _ fun u ↦ ?_
      refine Fintype.sum_equiv e.symm _ _ fun v ↦ ?_
      have hu : x (e.symm u) = u.1 := congrArg Subtype.val (e.apply_symm_apply u)
      have hv : x (e.symm v) = v.1 := congrArg Subtype.val (e.apply_symm_apply v)
      have hd : Metric.distPow p u v = Metric.distPow p (x (e.symm u)) (x (e.symm v)) := by
        simp only [Metric.distPow_def, Subtype.dist_eq, hu, hv]
      change Metric.distPow p u v * ξ (e.symm u) * ξ (e.symm v) =
        Metric.distPow p (x (e.symm u)) (x (e.symm v)) * ξ (e.symm u) * ξ (e.symm v)
      rw [hd]
    rwa [hquad] at hlt
  · intro h s η hη_mem hη_ne
    rw [EuclideanSpace.mem_zeroSumSubmodule_iff] at hη_mem
    have hs2 : 2 ≤ s.card := by
      by_contra hlt
      have hle1 : s.card ≤ 1 := by omega
      apply hη_ne
      ext u
      have hall : ∀ v : s, v = u := fun v ↦
        Subtype.ext (Finset.card_le_one.mp hle1 v.1 v.2 u.1 u.2)
      have hsingle : (∑ v : s, η.ofLp v) = η.ofLp u := by
        rw [Finset.sum_eq_single u (fun v _ hvu ↦ absurd (hall v) hvu)
          (fun hu_abs ↦ absurd (Finset.mem_univ u) hu_abs)]
      simpa [← hsingle] using hη_mem
    let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    let x : Fin s.card → X := fun i ↦ (e i).1
    let ξ : Fin s.card → ℝ := fun i ↦ η.ofLp (e i)
    have hξ0 : ∑ i, ξ i = 0 := by
      dsimp only [ξ]
      rw [e.sum_comp (fun u : s ↦ η.ofLp u), hη_mem]
    have hξ_ne : ξ ≠ 0 := fun h0 ↦ hη_ne <| by
      ext u
      have hu := congrFun h0 (e.symm u)
      simpa [ξ] using hu
    have hlt := h hs2 x (Subtype.val_injective.comp e.injective) ξ hξ0 hξ_ne
    rw [Metric.inner_pDistLin_self]
    have hquad :
        (∑ i : Fin s.card, ∑ j : Fin s.card, Metric.distPow p (x i) (x j) * ξ i * ξ j) =
          ∑ u : s, ∑ v : s, Metric.distPow p u v * η.ofLp u * η.ofLp v := by
      refine Fintype.sum_equiv e _ _ fun i ↦ ?_
      refine Fintype.sum_equiv e _ _ fun j ↦ ?_
      simp [Metric.distPow_def, Subtype.dist_eq, x, ξ]
    rwa [← hquad]

/-- Equality-case injective-tuple characterization of `Metric.IsStrictPNegativeType`: a
pseudometric space `X` has strict $p$-negative type if and only if it has $p$-negative type and
equality in the zero-sum $p$-power distance inequality on `2 ≤ n` distinct points holds only for
the zero weight vector. -/
theorem isStrictPNegativeType_iff_forall_injective_eq_zero {X : Type*} [PseudoMetricSpace X]
    {p : ℝ} :
    Metric.IsStrictPNegativeType p X ↔
      Metric.IsPNegativeType p X ∧
        ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ (x : Fin n → X), Function.Injective x →
          ∀ (ξ : Fin n → ℝ), ∑ i, ξ i = 0 →
            ∑ i, ∑ j, Metric.distPow p (x i) (x j) * ξ i * ξ j = 0 → ξ = 0 := by
  rw [isPNegativeType_iff_forall_injective, isStrictPNegativeType_iff_forall_injective_lt]
  refine ⟨fun hlt ↦ ⟨fun n hn x hx ξ hξ0 ↦ ?_, fun n hn x hx ξ hξ0 heq ↦ ?_⟩,
    fun ⟨hneg, hstr⟩ n hn x hx ξ hξ0 hξ_ne ↦
      lt_of_le_of_ne (hneg hn x hx ξ hξ0) fun heq ↦ hξ_ne (hstr hn x hx ξ hξ0 heq)⟩
  · by_cases hξ : ξ = 0
    · subst hξ; simp
    · exact (hlt hn x hx ξ hξ0 hξ).le
  · by_contra hξ
    exact (hlt hn x hx ξ hξ0 hξ).ne heq

end TupleCharacterizations

/-! ### 2. Li–Weston Strict Affine-Independent Hilbert Embedding Theorem -/

section HilbertEmbedding

universe u

/-- Zero-sum quadratic identity in a real inner-product space: if
`dist (φ x) (φ y) = Metric.distPow (p / 2) x y` for all `x, y : X`, then any finite zero-sum
$p$-power distance quadratic form equals `-2 * ‖∑ i ∈ s, w i • φ (x i)‖ ^ 2`. -/
theorem sum_distPow_mul_eq_neg_two_mul_norm_sq {X H ι : Type*} [PseudoMetricSpace X]
    [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] {p : ℝ} {φ : X → H}
    (hφ : ∀ x y : X, dist (φ x) (φ y) = Metric.distPow (p / 2) x y)
    (s : Finset ι) (x : ι → X) {w : ι → ℝ} (hw : ∑ i ∈ s, w i = 0) :
    (∑ i ∈ s, ∑ j ∈ s, Metric.distPow p (x i) (x j) * w i * w j) =
      -2 * ‖∑ i ∈ s, w i • φ (x i)‖ ^ 2 := by
  have hsq (i j : ι) : Metric.distPow p (x i) (x j) = ‖φ (x i) - φ (x j)‖ ^ 2 := by
    rw [← Metric.distPow_div_two_sq, ← hφ, dist_eq_norm]
  have hgram : (∑ i ∈ s, ∑ j ∈ s, ⟪φ (x i), φ (x j)⟫_ℝ * w i * w j) =
      ‖∑ i ∈ s, w i • φ (x i)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  have hsep₁ : (∑ i ∈ s, ∑ j ∈ s, ‖φ (x i)‖ ^ 2 * w i * w j) = 0 := by
    rw [← Finset.sum_mul_sum, hw, mul_zero]
  have hsep₂ : (∑ i ∈ s, ∑ j ∈ s, w i * (‖φ (x j)‖ ^ 2 * w j)) = 0 := by
    rw [← Finset.sum_mul_sum, hw, zero_mul]
  have hexp : (∑ i ∈ s, ∑ j ∈ s, Metric.distPow p (x i) (x j) * w i * w j) =
      (∑ i ∈ s, ∑ j ∈ s, ‖φ (x i)‖ ^ 2 * w i * w j) +
        (∑ i ∈ s, ∑ j ∈ s, w i * (‖φ (x j)‖ ^ 2 * w j)) -
        2 * ∑ i ∈ s, ∑ j ∈ s, ⟪φ (x i), φ (x j)⟫_ℝ * w i * w j := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, hsq,
      norm_sub_sq_real]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hexp, hsep₁, hsep₂, zero_add, zero_sub, hgram, neg_mul]

/-- **Li–Weston strict Hilbert-space embedding theorem**: a metric space `X` has strict
$p$-negative type if and only if there exist a real Hilbert space `H` (in the same universe as `X`)
and an affinely independent map `φ : X → H` satisfying
`dist (φ x) (φ y) = Metric.distPow (p / 2) x y` for all `x, y : X`. -/
theorem isStrictPNegativeType_iff_exists_hilbert_affineIndependent {X : Type u} [MetricSpace X]
    {p : ℝ} :
    Metric.IsStrictPNegativeType p X ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
        (φ : X → H),
        (∀ x y : X, dist (φ x) (φ y) = Metric.distPow (p / 2) x y) ∧ AffineIndependent ℝ φ := by
  rw [isStrictPNegativeType_iff_forall_injective_eq_zero]
  constructor
  · rintro ⟨hneg, hstr⟩
    obtain ⟨H, _, _, _, φ, hφ_norm⟩ := Metric.isPNegativeType_iff_exists_hilbert_embedding.mp hneg
    have hφ (x y : X) : dist (φ x) (φ y) = Metric.distPow (p / 2) x y := by
      rw [dist_eq_norm, hφ_norm]
    refine ⟨H, inferInstance, inferInstance, inferInstance, φ, hφ, affineIndependent_iff.mpr ?_⟩
    intro s w hw0 hcomb z hz
    by_cases hs : s.card < 2
    · have hsingle : s = {z} := Finset.Subset.antisymm
        (fun u hu ↦ Finset.mem_singleton.mpr (Finset.card_le_one.mp (by omega) u hu z hz))
        (Finset.singleton_subset_iff.mpr hz)
      simpa [hsingle] using hw0
    · push Not at hs
      let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
      let x (i : Fin s.card) : X := (e i).1
      let ξ (i : Fin s.card) : ℝ := w (e i).1
      have hξ0 : ∑ i, ξ i = 0 := by
        rw [e.sum_comp (fun u : s ↦ w u.1), Finset.sum_coe_sort s, hw0]
      have hcomb' : ∑ i, ξ i • φ (x i) = 0 := by
        rw [e.sum_comp (fun u : s ↦ w u.1 • φ u.1)]
        simpa only [Finset.sum_coe_sort s (fun u ↦ w u • φ u)] using hcomb
      have hquad : ∑ i, ∑ j, Metric.distPow p (x i) (x j) * ξ i * ξ j = 0 := by
        rw [sum_distPow_mul_eq_neg_two_mul_norm_sq hφ Finset.univ x hξ0, hcomb', norm_zero]
        ring
      simpa [ξ] using congrFun (hstr hs x (Subtype.val_injective.comp e.injective) ξ hξ0 hquad)
        (e.symm ⟨z, hz⟩)
  · rintro ⟨H, _, _, _, φ, hφ, haff⟩
    have hφ_norm (x y : X) : ‖φ x - φ y‖ = Metric.distPow (p / 2) x y := by
      rw [← dist_eq_norm, hφ]
    refine ⟨Metric.isPNegativeType_iff_exists_hilbert_embedding.mpr
      ⟨H, inferInstance, inferInstance, inferInstance, φ, hφ_norm⟩, fun n _ x hx ξ hξ0 hquad ↦ ?_⟩
    rw [sum_distPow_mul_eq_neg_two_mul_norm_sq hφ Finset.univ x hξ0] at hquad
    have hnorm : ‖∑ i : Fin n, ξ i • φ (x i)‖ = 0 := by
      nlinarith [norm_nonneg (∑ i, ξ i • φ (x i))]
    ext i
    exact affineIndependent_iff.mp (haff.comp_embedding ⟨x, hx⟩) Finset.univ ξ hξ0
      (norm_eq_zero.mp hnorm) i (Finset.mem_univ i)

end HilbertEmbedding

/-! ### 3. The Doust–Weston $p$-Negative Type Gap $\Gamma_X(p)$ -/

section NegativeTypeGap

/-- `IsNegativeTypeGapBound X p Γ` states that `Γ ≥ 0` satisfies the Doust–Weston $p$-negative
type gap inequality `(Γ / 2) * (∑ k, |ξ k|) ^ 2 + ∑ i, ∑ j, d(x_i, x_j)^p ξ_i ξ_j ≤ 0` for all
`2 ≤ n`, injective `x : Fin n → X`, and zero-sum `ξ : Fin n → ℝ`. -/
def IsNegativeTypeGapBound (X : Type*) [MetricSpace X] (p Γ : ℝ) : Prop :=
  0 ≤ Γ ∧ ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ (x : Fin n → X), Function.Injective x → ∀ (ξ : Fin n → ℝ),
    ∑ i, ξ i = 0 →
      (Γ / 2) * (∑ k, |ξ k|) ^ 2 + ∑ i, ∑ j, Metric.distPow p (x i) (x j) * ξ i * ξ j ≤ 0

/-- Explicit unfolding of `IsNegativeTypeGapBound`. -/
theorem isNegativeTypeGapBound_def (X : Type*) [MetricSpace X] (p Γ : ℝ) :
    IsNegativeTypeGapBound X p Γ ↔
      0 ≤ Γ ∧ ∀ ⦃n : ℕ⦄, 2 ≤ n → ∀ (x : Fin n → X), Function.Injective x → ∀ (ξ : Fin n → ℝ),
        ∑ i, ξ i = 0 →
          (Γ / 2) * (∑ k, |ξ k|) ^ 2 +
            ∑ i, ∑ j, Metric.distPow p (x i) (x j) * ξ i * ξ j ≤ 0 := by
  rfl

/-- The Doust–Weston *$p$-negative type gap* $\Gamma_X(p)$ of a metric space `X`. -/
noncomputable def negativeTypeGap (X : Type*) [MetricSpace X] (p : ℝ) : ℝ :=
  sSup {Γ : ℝ | IsNegativeTypeGapBound X p Γ}

/-- Explicit unfolding of `negativeTypeGap`. -/
theorem negativeTypeGap_def (X : Type*) [MetricSpace X] (p : ℝ) :
    negativeTypeGap X p = sSup {Γ : ℝ | IsNegativeTypeGapBound X p Γ} := by
  rfl

/-- The $p$-negative type gap is always nonnegative. -/
theorem negativeTypeGap_nonneg (X : Type*) [MetricSpace X] (p : ℝ) : 0 ≤ negativeTypeGap X p :=
  Real.sSup_nonneg fun _ hΓ ↦ hΓ.1

variable {X : Type*} [MetricSpace X]

private lemma injective_pair_of_ne {α : Type*} {a b : α} (h : a ≠ b) :
    Function.Injective ![a, b] := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij h | exact absurd hij.symm h

/-- Any $p$-negative type gap bound `Γ` is bounded above by `Metric.distPow p x₁ x₂` whenever
`x₁ ≠ x₂`. -/
theorem isNegativeTypeGapBound_le_distPow {p Γ : ℝ} (hΓ : IsNegativeTypeGapBound X p Γ)
    {x₁ x₂ : X} (hne : x₁ ≠ x₂) : Γ ≤ Metric.distPow p x₁ x₂ := by
  have hle := hΓ.2 (by decide : 2 ≤ 2) ![x₁, x₂] (injective_pair_of_ne hne) ![(1 : ℝ), -1]
    (by simp [Fin.sum_univ_two])
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Metric.distPow_self,
    Metric.distPow_comm p x₂ x₁] at hle
  norm_num at hle
  linarith

/-- On any nontrivial metric space `X` of $p$-negative type, `negativeTypeGap X p` is the greatest
element of `{Γ : ℝ | IsNegativeTypeGapBound X p Γ}`. -/
theorem isGreatest_negativeTypeGap [Nontrivial X] {p : ℝ} (h : Metric.IsPNegativeType p X) :
    IsGreatest {Γ : ℝ | IsNegativeTypeGapBound X p Γ} (negativeTypeGap X p) := by
  have hfin := isPNegativeType_iff_forall_injective.mp h
  let S : Set ℝ := {Γ : ℝ | IsNegativeTypeGapBound X p Γ}
  have h0 : (0 : ℝ) ∈ S := ⟨le_rfl, fun n hn x hx ξ hξ0 ↦ by simpa using hfin hn x hx ξ hξ0⟩
  obtain ⟨x₁, x₂, hne⟩ := exists_pair_ne X
  have hbdd : BddAbove S := ⟨Metric.distPow p x₁ x₂,
    fun Γ hΓ ↦ isNegativeTypeGapBound_le_distPow hΓ hne⟩
  refine ⟨⟨negativeTypeGap_nonneg X p, fun n hn x hx ξ hξ0 ↦ ?_⟩, fun Γ hΓ ↦ le_csSup hbdd hΓ⟩
  set A : ℝ := (∑ k, |ξ k|) ^ 2 / 2
  set Q : ℝ := ∑ i, ∑ j, Metric.distPow p (x i) (x j) * ξ i * ξ j
  have hrew : (negativeTypeGap X p / 2) * (∑ k, |ξ k|) ^ 2 = negativeTypeGap X p * A := by
    dsimp only [A]; ring
  rw [hrew]
  have hA_nn : 0 ≤ A := div_nonneg (sq_nonneg _) zero_le_two
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · rw [← hA0, mul_zero, zero_add]
    exact hfin hn x hx ξ hξ0
  · have hsup_le : negativeTypeGap X p ≤ -Q / A := csSup_le ⟨0, h0⟩ fun Γ hΓ ↦ by
      have hraw := hΓ.2 hn x hx ξ hξ0
      have hrewΓ : (Γ / 2) * (∑ k, |ξ k|) ^ 2 = Γ * A := by dsimp only [A]; ring
      rw [hrewΓ] at hraw
      exact (le_div_iff₀ hA_pos).mpr (by linarith)
    linarith [(le_div_iff₀ hA_pos).mp hsup_le]

/-- Strict positivity of `negativeTypeGap X p` implies strict $p$-negative type. -/
theorem isStrictPNegativeType_of_negativeTypeGap_pos {p : ℝ} (hpos : 0 < negativeTypeGap X p) :
    Metric.IsStrictPNegativeType p X := by
  have hne : {Γ : ℝ | IsNegativeTypeGapBound X p Γ}.Nonempty := by
    by_contra hempty
    rw [negativeTypeGap_def, Set.not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨Γ, hΓ, hΓ_pos⟩ := exists_lt_of_lt_csSup hne hpos
  rw [isStrictPNegativeType_iff_forall_injective_lt]
  intro n hn x hx ξ hξ0 hξ_ne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hξ_ne
  have hl1_pos : 0 < ∑ k, |ξ k| :=
    Finset.sum_pos' (fun k _ ↦ abs_nonneg (ξ k)) ⟨i₀, Finset.mem_univ i₀, abs_pos.mpr hi₀⟩
  have hterm_pos : 0 < (Γ / 2) * (∑ k, |ξ k|) ^ 2 := by positivity
  linarith [hΓ.2 hn x hx ξ hξ0]

/-- On any finite nontrivial metric space `X`, strict $p$-negative type is equivalent to strict
positivity of the Doust–Weston $p$-negative type gap `0 < negativeTypeGap X p`. -/
theorem isStrictPNegativeType_iff_negativeTypeGap_pos [Finite X] [Nontrivial X] {p : ℝ} :
    Metric.IsStrictPNegativeType p X ↔ 0 < negativeTypeGap X p := by
  refine ⟨fun hstrict ↦ ?_, isStrictPNegativeType_of_negativeTypeGap_pos⟩
  classical
  let _ : Fintype X := Fintype.ofFinite X
  have hexists_gamma : ∀ (n : ℕ), 2 ≤ n → ∀ (x : Fin n → X), Function.Injective x →
      ∃ γ : ℝ, 0 < γ ∧ ∀ (ξ : Fin n → ℝ), ∑ i, ξ i = 0 →
        (γ / 2) * (∑ k, |ξ k|) ^ 2 +
          ∑ i, ∑ j, Metric.distPow p (x i) (x j) * ξ i * ξ j ≤ 0 := by
    intro n hn x hx
    let K : Set (Fin n → ℝ) := {ξ | ∑ i, ξ i = 0 ∧ ∑ i, |ξ i| = 1}
    have hK_closed : IsClosed K :=
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).abs) continuous_const)
    have hK_compact : IsCompact K :=
      (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset hK_closed fun ξ hξ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
        exact fun i ↦ (Real.norm_eq_abs (ξ i)).trans_le <| hξ.2 ▸
          Finset.single_le_sum (fun k _ ↦ abs_nonneg (ξ k)) (Finset.mem_univ i)
    let i₀ : Fin n := ⟨0, by omega⟩
    let i₁ : Fin n := ⟨1, by omega⟩
    have hi10 : i₁ ≠ i₀ := by simp [i₀, i₁]
    let ξ₀ (k : Fin n) : ℝ := (if k = i₀ then (1 / 2 : ℝ) else 0) +
      (if k = i₁ then (-1 / 2 : ℝ) else 0)
    have hK_nonempty : K.Nonempty := ⟨ξ₀, by simp [ξ₀, Finset.sum_add_distrib]; norm_num, by
      rw [← Finset.sum_subset (Finset.subset_univ ({i₀, i₁} : Finset (Fin n))) (fun k _ hk ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [ξ₀, hk.1, hk.2]),
        Finset.sum_pair hi10.symm]
      simp [ξ₀, hi10, hi10.symm]
      norm_num⟩
    let f (ξ : Fin n → ℝ) : ℝ := -2 * ∑ i, ∑ j, Metric.distPow p (x i) (x j) * ξ i * ξ j
    have hf_cont : Continuous f := continuous_const.mul <| continuous_finsetSum _ fun i _ ↦
      continuous_finsetSum _ fun j _ ↦ (continuous_const.mul (continuous_apply i)).mul
        (continuous_apply j)
    obtain ⟨ξ_min, hξ_min_mem, hξ_min_le⟩ :=
      hK_compact.exists_isMinOn hK_nonempty hf_cont.continuousOn
    have hξ_min_ne : ξ_min ≠ 0 := fun h0 ↦ by
      have h1 := hξ_min_mem.2
      simp [h0] at h1
    have hγ_pos : 0 < f ξ_min := by
      dsimp [f]
      linarith [(isStrictPNegativeType_iff_forall_injective_lt.mp hstrict) hn x hx ξ_min
        hξ_min_mem.1 hξ_min_ne]
    refine ⟨f ξ_min, hγ_pos, fun ξ hξ0 ↦ ?_⟩
    by_cases hξ : ξ = 0
    · subst hξ; simp
    · obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hξ
      let L : ℝ := ∑ k, |ξ k|
      have hL_pos : 0 < L :=
        Finset.sum_pos' (fun k _ ↦ abs_nonneg (ξ k)) ⟨k₀, Finset.mem_univ k₀, abs_pos.mpr hk₀⟩
      let η (i : Fin n) : ℝ := ξ i / L
      have hη_abs : (∑ i, |η i|) = (∑ i, |ξ i|) / L := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [η, abs_div, abs_of_pos hL_pos]
      have hmin : f ξ_min ≤ f η := hξ_min_le ⟨by simp_rw [η, ← Finset.sum_div, hξ0, zero_div], by
        rw [hη_abs, div_self hL_pos.ne']⟩
      have hhom : f η = f ξ / L ^ 2 := by
        dsimp only [f, η]
        rw [mul_div_assoc, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun _ _ ↦ ?_
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hL_pos.ne']
      rw [hhom, le_div_iff₀ (sq_pos_of_pos hL_pos)] at hmin
      dsimp only [f, L] at hmin ⊢
      linarith
  let Idx := Σ (n : Finset.Icc 2 (Fintype.card X)), {x : Fin n.1 → X // Function.Injective x}
  obtain ⟨a₁, a₂, ha12⟩ := exists_pair_ne X
  let idx₀ : Idx := ⟨⟨2, Finset.mem_Icc.mpr ⟨le_rfl, Fintype.one_lt_card⟩⟩,
    ⟨![a₁, a₂], injective_pair_of_ne ha12⟩⟩
  have hIdx_ne : (Finset.univ : Finset Idx).Nonempty := ⟨idx₀, Finset.mem_univ idx₀⟩
  choose γ_fn hγ_pos hγ_bound using fun (idx : Idx) ↦
    hexists_gamma idx.1.1 (Finset.mem_Icc.mp idx.1.2).1 idx.2.1 idx.2.2
  let Γ₀ : ℝ := (Finset.univ : Finset Idx).inf' hIdx_ne γ_fn
  have hΓ₀_pos : 0 < Γ₀ := (Finset.lt_inf'_iff hIdx_ne).mpr fun idx _ ↦ hγ_pos idx
  refine hΓ₀_pos.trans_le ((isGreatest_negativeTypeGap hstrict.isPNegativeType).2 ⟨hΓ₀_pos.le,
    fun n hn x hx ξ hξ0 ↦ ?_⟩)
  have hn_le : n ≤ Fintype.card X := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective x hx
  let idx : Idx := ⟨⟨n, Finset.mem_Icc.mpr ⟨hn, hn_le⟩⟩, ⟨x, hx⟩⟩
  have hle_γ : Γ₀ ≤ γ_fn idx := Finset.inf'_le γ_fn (Finset.mem_univ idx)
  have hmon : (Γ₀ / 2) * (∑ k, |ξ k|) ^ 2 ≤ (γ_fn idx / 2) * (∑ k, |ξ k|) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith [hγ_bound idx ξ hξ0]

/-- Every finite nontrivial ultrametric space has strictly positive $p$-negative type gap for all
`0 ≤ p`. -/
theorem negativeTypeGap_pos_of_isUltrametricDist [IsUltrametricDist X]
    [Finite X] [Nontrivial X] {p : ℝ} (hp : 0 ≤ p) :
    0 < negativeTypeGap X p :=
  isStrictPNegativeType_iff_negativeTypeGap_pos.mp
    (Metric.isStrictPNegativeType_of_isUltrametricDist hp)

end NegativeTypeGap

/-! ### 4. Li–Weston Quantitative Exponent-Extension Interval $[p, p + \epsilon)$ -/

section LiWestonExtension

/-- Maximum pairwise distance $D_X = \max_{x, y \in X} d_X(x, y)$ of a finite metric space `X`
(equal to `0` when `X` has at most one point). -/
noncomputable def maxDist (X : Type*) [Fintype X] [MetricSpace X] : ℝ :=
  if h : (posDistFinset X).Nonempty then (posDistFinset X).max' h else 0

/-- Explicit unfolding of `maxDist`. -/
theorem maxDist_def (X : Type*) [Fintype X] [MetricSpace X] :
    maxDist X = if h : (posDistFinset X).Nonempty then (posDistFinset X).max' h else 0 := by
  rfl

/-- On a nontrivial finite metric space `X`, `maxDist X` is the maximum of `posDistFinset X`. -/
@[simp]
theorem maxDist_eq_max' (X : Type*) [Fintype X] [MetricSpace X] [Nontrivial X] :
    maxDist X = (posDistFinset X).max' (posDistFinset_nonempty X) := by
  simp [maxDist_def, posDistFinset_nonempty X]

/-- On a nontrivial finite metric space `X`, `0 < maxDist X`. -/
theorem maxDist_pos (X : Type*) [Fintype X] [MetricSpace X] [Nontrivial X] : 0 < maxDist X := by
  rw [maxDist_eq_max']
  exact pos_of_mem_posDistFinset (Finset.max'_mem (posDistFinset X) (posDistFinset_nonempty X))

/-- Every pairwise distance in a finite metric space `X` is bounded above by `maxDist X`. -/
theorem dist_le_maxDist {X : Type*} [Fintype X] [MetricSpace X] (x y : X) :
    dist x y ≤ maxDist X := by
  by_cases hxy : x = y
  · subst hxy
    rw [dist_self, maxDist_def]
    split_ifs with h
    · exact (pos_of_mem_posDistFinset (Finset.max'_mem _ h)).le
    · exact le_rfl
  · have hmem : dist x y ∈ posDistFinset X := (mem_posDistFinset (X := X)).mpr ⟨x, y, hxy, rfl⟩
    have hne : (posDistFinset X).Nonempty := ⟨dist x y, hmem⟩
    rw [maxDist_def, dite_eq_left_of_eq_true (eq_true hne)]
    exact Finset.le_max' (posDistFinset X) (dist x y) hmem

/-- On a nonempty finite metric space `X`, `maxDist X` is the greatest element of
`{d(x, y) | x, y ∈ X}`. -/
theorem isGreatest_maxDist (X : Type*) [Fintype X] [MetricSpace X] [Nonempty X] :
    IsGreatest (Set.range fun p : X × X ↦ dist p.1 p.2) (maxDist X) := by
  refine ⟨?_, ?_⟩
  · rw [maxDist_def]
    split_ifs with h
    · obtain ⟨x, y, _, hdist⟩ := (mem_posDistFinset (X := X)).mp (Finset.max'_mem _ h)
      exact ⟨(x, y), hdist⟩
    · obtain ⟨x₀⟩ := ‹Nonempty X›
      exact ⟨(x₀, x₀), dist_self x₀⟩
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    exact dist_le_maxDist x y

/-- Minimum nonzero pairwise distance $\min_{x \neq y} d_X(x, y)$ of a finite metric space `X`
(without requiring a `[Nontrivial X]` typeclass argument in signatures; agrees with `minPosDist X`
whenever `[Nontrivial X]`). -/
noncomputable def minDistNe (X : Type*) [Fintype X] [MetricSpace X] : ℝ :=
  if h : (posDistFinset X).Nonempty then (posDistFinset X).min' h else 0

/-- Explicit unfolding of `minDistNe`. -/
theorem minDistNe_def (X : Type*) [Fintype X] [MetricSpace X] :
    minDistNe X = if h : (posDistFinset X).Nonempty then (posDistFinset X).min' h else 0 := by
  rfl

/-- On a nontrivial finite metric space `X`, `minDistNe X = minPosDist X`. -/
@[simp]
theorem minDistNe_eq_minPosDist (X : Type*) [Fintype X] [MetricSpace X] [Nontrivial X] :
    minDistNe X = minPosDist X := by
  simp [minDistNe_def, minPosDist_def, posDistFinset_nonempty X]

/-- Distance aspect ratio $\mathcal{D}_X = D_X / \min_{x \neq y} d_X(x, y)$ of a finite metric
space `X`. -/
noncomputable def distRatio (X : Type*) [Fintype X] [MetricSpace X] : ℝ :=
  maxDist X / minDistNe X

/-- Explicit unfolding of `distRatio`. -/
theorem distRatio_def (X : Type*) [Fintype X] [MetricSpace X] :
    distRatio X = maxDist X / minDistNe X := by
  rfl

/-- On any nontrivial finite metric space `X`, `1 ≤ distRatio X`. -/
theorem one_le_distRatio (X : Type*) [Fintype X] [MetricSpace X] [Nontrivial X] :
    1 ≤ distRatio X := by
  rw [distRatio_def, minDistNe_eq_minPosDist, one_le_div (minPosDist_pos X)]
  obtain ⟨x, y, hxy, hdist⟩ := exists_ne_dist_eq_minPosDist X
  exact hdist ▸ dist_le_maxDist x y

/-- When a nontrivial finite metric space `X` has `distRatio X = 1`, all nonzero distances in `X`
are equal, so `X` is ultrametric and has strict $q$-negative type for every `0 ≤ q`. -/
theorem isStrictPNegativeType_of_distRatio_eq_one {X : Type*} [Fintype X] [MetricSpace X]
    [Nontrivial X] (hratio : distRatio X = 1) {q : ℝ} (hq : 0 ≤ q) :
    Metric.IsStrictPNegativeType q X := by
  have hmax_eq : maxDist X = minPosDist X := by
    rw [distRatio_def, minDistNe_eq_minPosDist, div_eq_one_iff_eq (minPosDist_pos X).ne'] at hratio
    exact hratio
  have hU : IsUltrametricDist X := ⟨fun x y z ↦ by
    by_cases hxz : x = z
    · subst hxz; simp
    · by_cases hxy : x = y
      · subst hxy; exact le_max_right _ _
      · have h1 : dist x z = minPosDist X :=
          le_antisymm (hmax_eq ▸ dist_le_maxDist x z) (minPosDist_le_dist_of_ne hxz)
        have h2 : dist x y = minPosDist X :=
          le_antisymm (hmax_eq ▸ dist_le_maxDist x y) (minPosDist_le_dist_of_ne hxy)
        rw [h1, h2]
        exact le_max_left _ _⟩
  exact @Metric.isStrictPNegativeType_of_isUltrametricDist X _ hU q hq

/-- Li–Weston combinatorial constant
$\gamma(n) = 1 - \frac{1}{2}(\lfloor \frac{n}{2} \rfloor^{-1} + \lceil \frac{n}{2} \rceil^{-1})$. -/
noncomputable def liWestonGamma (n : ℕ) : ℝ :=
  1 - (1 / 2 : ℝ) * (((⌊(n : ℝ) / 2⌋₊ : ℕ) : ℝ)⁻¹ + ((⌈(n : ℝ) / 2⌉₊ : ℕ) : ℝ)⁻¹)

/-- Explicit unfolding of `liWestonGamma`. -/
theorem liWestonGamma_def (n : ℕ) :
    liWestonGamma n =
      1 - (1 / 2 : ℝ) * (((⌊(n : ℝ) / 2⌋₊ : ℕ) : ℝ)⁻¹ + ((⌈(n : ℝ) / 2⌉₊ : ℕ) : ℝ)⁻¹) := by
  rfl

private lemma nat_floor_half (n : ℕ) : ⌊(n : ℝ) / 2⌋₊ = n / 2 := by
  rw [Nat.floor_eq_iff (by positivity)]
  have hdiv : 2 * (n / 2) + n % 2 = n := Nat.div_add_mod n 2
  have hmod : n % 2 < 2 := Nat.mod_lt n (by decide)
  have hdiv_r : (2 : ℝ) * (n / 2 : ℕ) + (n % 2 : ℕ) = (n : ℝ) := by exact_mod_cast hdiv
  have hmod_r : ((n % 2 : ℕ) : ℝ) < 2 := by exact_mod_cast hmod
  have hmod_nn : (0 : ℝ) ≤ (n % 2 : ℕ) := Nat.cast_nonneg _
  constructor <;> linarith

private lemma nat_ceil_half (n : ℕ) : ⌈(n : ℝ) / 2⌉₊ = (n + 1) / 2 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [Nat.ceil_eq_iff (by omega)]
    have hdiv : 2 * ((n + 1) / 2) + (n + 1) % 2 = n + 1 := Nat.div_add_mod (n + 1) 2
    have hmod : (n + 1) % 2 ≤ 1 := by omega
    have hpos : 1 ≤ (n + 1) / 2 := by omega
    have hdiv_r : (2 : ℝ) * ((n + 1) / 2 : ℕ) + ((n + 1) % 2 : ℕ) = (n : ℝ) + 1 := by
      exact_mod_cast hdiv
    have hmod_le : (((n + 1) % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hmod
    have hmod_nn : (0 : ℝ) ≤ ((n + 1) % 2 : ℕ) := Nat.cast_nonneg _
    rw [Nat.cast_sub hpos, Nat.cast_one]
    constructor <;> linarith

/-- For every `n ≥ 3`, `0 < liWestonGamma n`. -/
theorem liWestonGamma_pos {n : ℕ} (hn : 3 ≤ n) : 0 < liWestonGamma n := by
  rw [liWestonGamma_def, nat_floor_half, nat_ceil_half]
  have hf : (1 : ℝ) ≤ (n / 2 : ℕ) := by exact_mod_cast (show 1 ≤ n / 2 by omega)
  have hc : (2 : ℝ) ≤ ((n + 1) / 2 : ℕ) := by exact_mod_cast (show 2 ≤ (n + 1) / 2 by omega)
  have hfi : ((n / 2 : ℕ) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hf
  have hci : (((n + 1) / 2 : ℕ) : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ zero_lt_two hc
  linarith

private lemma inv_floor_add_inv_ceil_le {n a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ n) :
    (((n / 2 : ℕ) : ℝ)⁻¹ + (((n + 1) / 2 : ℕ) : ℝ)⁻¹) ≤ (a : ℝ)⁻¹ + (b : ℝ)⁻¹ := by
  let b' : ℕ := n - a
  have hb_le : b ≤ b' := by omega
  have hb'1 : 1 ≤ b' := by omega
  have hab' : a + b' = n := by omega
  let f : ℕ := n / 2
  let c : ℕ := (n + 1) / 2
  have hfc : f + c = n := by omega
  have hf1 : 1 ≤ f := by omega
  have hc1 : 1 ≤ c := by omega
  have hprod : a * b' ≤ f * c := by
    have hsum_z : (a : ℤ) + (b' : ℤ) = (f : ℤ) + (c : ℤ) := by exact_mod_cast hab'.trans hfc.symm
    have hdiff_fc : ((f : ℤ) - (c : ℤ)) ^ 2 ≤ ((a : ℤ) - (b' : ℤ)) ^ 2 := by
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · have hfk : f = k := by omega
        have hck : c = k := by omega
        rw [hfk, hck, sub_self]
        norm_num
        exact sq_nonneg _
      · have hfk : f = k := by omega
        have hck : c = k + 1 := by omega
        have hne : (a : ℤ) ≠ (b' : ℤ) := by omega
        have habs : (1 : ℤ) ≤ |(a : ℤ) - (b' : ℤ)| :=
          Int.add_one_le_iff.mpr (abs_pos.mpr (sub_ne_zero.mpr hne))
        have hsq1 : (1 : ℤ) ≤ ((a : ℤ) - (b' : ℤ)) ^ 2 := by
          rw [← sq_abs]
          nlinarith
        rw [hfk, hck]
        push_cast
        linarith
    have h4 : (4 : ℤ) * ((a : ℤ) * (b' : ℤ)) ≤ (4 : ℤ) * ((f : ℤ) * (c : ℤ)) := by
      have hid : (4 : ℤ) * ((f : ℤ) * (c : ℤ) - (a : ℤ) * (b' : ℤ)) =
          ((a : ℤ) - (b' : ℤ)) ^ 2 - ((f : ℤ) - (c : ℤ)) ^ 2 := by
        have hsq_eq : ((a : ℤ) + (b' : ℤ)) ^ 2 = ((f : ℤ) + (c : ℤ)) ^ 2 := by rw [hsum_z]
        linarith
      linarith
    exact_mod_cast Int.le_of_mul_le_mul_left h4 (by decide : (0 : ℤ) < 4)
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb
  have hb'_pos : (0 : ℝ) < b' := by exact_mod_cast hb'1
  have hf_pos : (0 : ℝ) < f := by exact_mod_cast hf1
  have hc_pos : (0 : ℝ) < c := by exact_mod_cast hc1
  have hprod_r : (a : ℝ) * (b' : ℝ) ≤ (f : ℝ) * (c : ℝ) := by exact_mod_cast hprod
  have hstep1 : (f : ℝ)⁻¹ + (c : ℝ)⁻¹ ≤ (a : ℝ)⁻¹ + (b' : ℝ)⁻¹ := by
    rw [inv_add_inv hf_pos.ne' hc_pos.ne', inv_add_inv ha_pos.ne' hb'_pos.ne']
    have hnum1 : (f : ℝ) + (c : ℝ) = (n : ℝ) := by exact_mod_cast hfc
    have hnum2 : (a : ℝ) + (b' : ℝ) = (n : ℝ) := by exact_mod_cast hab'
    rw [hnum1, hnum2]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg n) (mul_pos ha_pos hb'_pos) hprod_r
  have hstep2 : (b' : ℝ)⁻¹ ≤ (b : ℝ)⁻¹ := inv_anti₀ hb_pos (by exact_mod_cast hb_le)
  change (f : ℝ)⁻¹ + (c : ℝ)⁻¹ ≤ (a : ℝ)⁻¹ + (b : ℝ)⁻¹
  linarith

private lemma offDiag_posNeg_le_liWestonGamma {m n : ℕ} (hmn : m ≤ n)
    {ξ : Fin m → ℝ} (hξ0 : ∑ i, ξ i = 0) (hξ_ne : ξ ≠ 0) :
    (∑ i : Fin m, ∑ j : Fin m,
      if i = j then (0 : ℝ)
      else max (ξ i) 0 * max (ξ j) 0 + max (-ξ i) 0 * max (-ξ j) 0) ≤
      ((∑ k, |ξ k|) ^ 2 / 2) * liWestonGamma n := by
  let s (i : Fin m) : ℝ := max (ξ i) 0
  let t (i : Fin m) : ℝ := max (-ξ i) 0
  let L : ℝ := ∑ k, |ξ k|
  have hs_nn (i : Fin m) : 0 ≤ s i := le_max_right _ _
  have ht_nn (i : Fin m) : 0 ≤ t i := le_max_right _ _
  have hsub (i : Fin m) : s i - t i = ξ i := by
    dsimp only [s, t]
    by_cases h : 0 ≤ ξ i
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · push Not at h
      rw [max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le), zero_sub, neg_neg]
  have hadd (i : Fin m) : s i + t i = |ξ i| := by
    dsimp only [s, t]
    by_cases h : 0 ≤ ξ i
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
    · push Not at h
      rw [max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le), zero_add, abs_of_neg h]
  have hmul0 (i : Fin m) : s i * t i = 0 := by
    dsimp only [s, t]
    by_cases h : 0 ≤ ξ i
    · rw [max_eq_right (neg_nonpos.mpr h), mul_zero]
    · push Not at h
      rw [max_eq_right h.le, zero_mul]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hξ_ne
  have hL_pos : 0 < L :=
    Finset.sum_pos' (fun k _ ↦ abs_nonneg (ξ k)) ⟨i₀, Finset.mem_univ i₀, abs_pos.mpr hi₀⟩
  have hsum_sub : ∑ i, s i - ∑ i, t i = 0 := by
    rw [← Finset.sum_sub_distrib]
    simpa only [hsub] using hξ0
  have hsum_add : ∑ i, s i + ∑ i, t i = L := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hadd i
  have hsum_s : ∑ i, s i = L / 2 := by linarith
  have hsum_t : ∑ i, t i = L / 2 := by linarith
  let P : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < s i
  let N : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < t i
  have hPN_disj : Disjoint P N := Finset.disjoint_left.mpr fun i hiP hiN ↦ by
    have hs_pos := (Finset.mem_filter.mp hiP).2
    have ht_pos := (Finset.mem_filter.mp hiN).2
    exact (mul_pos hs_pos ht_pos).ne' (hmul0 i)
  have hcard_PN : P.card + N.card ≤ n := by
    calc P.card + N.card = (P ∪ N).card := (Finset.card_union_of_disjoint hPN_disj).symm
      _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := Finset.card_fin m
      _ ≤ n := hmn
  have hsum_P : ∑ i ∈ P, s i = L / 2 := by
    rw [← hsum_s]
    refine Finset.sum_subset (Finset.subset_univ P) fun i _ hiP ↦ ?_
    have hle : s i ≤ 0 := not_lt.mp fun hpos ↦
      hiP (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
    exact le_antisymm hle (hs_nn i)
  have hsum_N : ∑ i ∈ N, t i = L / 2 := by
    rw [← hsum_t]
    refine Finset.sum_subset (Finset.subset_univ N) fun i _ hiN ↦ ?_
    have hle : t i ≤ 0 := not_lt.mp fun hpos ↦
      hiN (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩)
    exact le_antisymm hle (ht_nn i)
  have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr <|
    Finset.nonempty_of_sum_ne_zero (hsum_P.trans_ne (half_pos hL_pos).ne')
  have hN_pos : 1 ≤ N.card := Finset.card_pos.mpr <|
    Finset.nonempty_of_sum_ne_zero (hsum_N.trans_ne (half_pos hL_pos).ne')
  have hP_r : (0 : ℝ) < P.card := by exact_mod_cast hP_pos
  have hN_r : (0 : ℝ) < N.card := by exact_mod_cast hN_pos
  have hcs_s : (P.card : ℝ)⁻¹ * (L / 2) ^ 2 ≤ ∑ i, s i ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq P s (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, hsum_P] at h1
    have hsub_sq : ∑ i ∈ P, s i ^ 2 ≤ ∑ i, s i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ P) fun _ _ _ ↦ sq_nonneg _
    rw [inv_mul_le_iff₀ hP_r]
    nlinarith
  have hcs_t : (N.card : ℝ)⁻¹ * (L / 2) ^ 2 ≤ ∑ i, t i ^ 2 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq N t (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul, hsum_N] at h1
    have hsub_sq : ∑ i ∈ N, t i ^ 2 ≤ ∑ i, t i ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ N) fun _ _ _ ↦ sq_nonneg _
    rw [inv_mul_le_iff₀ hN_r]
    nlinarith
  have hoff_eq :
      (∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℝ) else s i * s j + t i * t j) =
        ((∑ i, s i) ^ 2 - ∑ i, s i ^ 2) + ((∑ i, t i) ^ 2 - ∑ i, t i ^ 2) := by
    have hsplit (u : Fin m → ℝ) :
        (∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℝ) else u i * u j) =
          (∑ i, u i) ^ 2 - ∑ i, u i ^ 2 := by
      have hall : (∑ i : Fin m, ∑ j : Fin m, u i * u j) =
          (∑ i : Fin m, u i ^ 2) + ∑ i : Fin m, ∑ j : Fin m, if i = j then 0 else u i * u j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdiag : u i ^ 2 = ∑ j : Fin m, if i = j then u i * u j else 0 := by
          simp [sq]
        rw [hdiag, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
      rw [sq, Finset.sum_mul_sum]
      linarith
    have hsum2 :
        (∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℝ) else s i * s j + t i * t j) =
          (∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℝ) else s i * s j) +
            ∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℝ) else t i * t j := by
      simp_rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    rw [hsum2, hsplit s, hsplit t]
  have hinv_le := inv_floor_add_inv_ceil_le hP_pos hN_pos hcard_PN
  have hgamma_ge : (2 : ℝ) - ((P.card : ℝ)⁻¹ + (N.card : ℝ)⁻¹) ≤ 2 * liWestonGamma n := by
    rw [liWestonGamma_def, nat_floor_half, nat_ceil_half]
    linarith
  change (∑ i : Fin m, ∑ j : Fin m, if i = j then (0 : ℝ) else s i * s j + t i * t j) ≤
    (L ^ 2 / 2) * liWestonGamma n
  rw [hoff_eq, hsum_s, hsum_t]
  have hprod_le :
      ((2 : ℝ) - ((P.card : ℝ)⁻¹ + (N.card : ℝ)⁻¹)) * (L / 2) ^ 2 ≤
        (2 * liWestonGamma n) * (L / 2) ^ 2 :=
    mul_le_mul_of_nonneg_right hgamma_ge (sq_nonneg _)
  linarith

/-- Li–Weston exponent-extension radius
$\epsilon = \frac{\ln(1 + \Gamma_X(p) / (D_X^p \gamma(|X|)))}{\ln \mathcal{D}_X}$ for a finite
metric space `X`. -/
noncomputable def liWestonEpsilon (X : Type*) [Fintype X] [MetricSpace X] (p : ℝ) : ℝ :=
  Real.log (1 + negativeTypeGap X p / (maxDist X ^ p * liWestonGamma (Fintype.card X))) /
    Real.log (distRatio X)

/-- Explicit unfolding of `liWestonEpsilon`. -/
theorem liWestonEpsilon_def (X : Type*) [Fintype X] [MetricSpace X] (p : ℝ) :
    liWestonEpsilon X p =
      Real.log (1 + negativeTypeGap X p / (maxDist X ^ p * liWestonGamma (Fintype.card X))) /
        Real.log (distRatio X) := by
  rfl

/-- For a finite metric space `X` with `3 ≤ Fintype.card X`, `1 < distRatio X`, and strict
$p$-negative type, the Li–Weston extension radius `liWestonEpsilon X p` is strictly positive. -/
theorem liWestonEpsilon_pos {X : Type*} [Fintype X] [MetricSpace X]
    (hcard : 3 ≤ Fintype.card X) (hratio : 1 < distRatio X) {p : ℝ}
    (hstrict : Metric.IsStrictPNegativeType p X) :
    0 < liWestonEpsilon X p := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hΓ_pos : 0 < negativeTypeGap X p := isStrictPNegativeType_iff_negativeTypeGap_pos.mp hstrict
  have hD_pos : 0 < maxDist X ^ p := Real.rpow_pos_of_pos (maxDist_pos X) p
  have hγ_pos : 0 < liWestonGamma (Fintype.card X) := liWestonGamma_pos hcard
  have hnum_pos :
      0 < Real.log (1 + negativeTypeGap X p / (maxDist X ^ p * liWestonGamma (Fintype.card X))) :=
    Real.log_pos (by linarith [div_pos hΓ_pos (mul_pos hD_pos hγ_pos)])
  have hden_pos : 0 < Real.log (distRatio X) := Real.log_pos hratio
  exact div_pos hnum_pos hden_pos

/-- **Li–Weston quantitative exponent-extension theorem**: if a finite metric space `X` satisfies
`3 ≤ Fintype.card X`, `1 < distRatio X`, `0 ≤ p`, and has strict $p$-negative type, then `X` also
has strict $q$-negative type for every `q ∈ Set.Ico p (p + liWestonEpsilon X p)`. -/
theorem isStrictPNegativeType_of_mem_Ico_liWestonEpsilon {X : Type*} [Fintype X] [MetricSpace X]
    (hcard : 3 ≤ Fintype.card X) (hratio : 1 < distRatio X) {p q : ℝ} (hp : 0 ≤ p)
    (hstrict : Metric.IsStrictPNegativeType p X)
    (hq : q ∈ Set.Ico p (p + liWestonEpsilon X p)) :
    Metric.IsStrictPNegativeType q X := by
  have : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rcases hq.1.eq_or_lt with rfl | hpq
  · exact hstrict
  set δ : ℝ := q - p
  have hδ_pos : 0 < δ := sub_pos.mpr hpq
  have hq_pos : 0 < q := hp.trans_lt hpq
  set m₀ : ℝ := minPosDist X
  have hm₀_pos : 0 < m₀ := minPosDist_pos X
  have hm₀δ_pos : 0 < m₀ ^ δ := Real.rpow_pos_of_pos hm₀_pos δ
  set D : ℝ := maxDist X
  have hD_pos : 0 < D := maxDist_pos X
  have hDp_pos : 0 < D ^ p := Real.rpow_pos_of_pos hD_pos p
  have hγ_pos : 0 < liWestonGamma (Fintype.card X) := liWestonGamma_pos hcard
  have hΓ_pos : 0 < negativeTypeGap X p := isStrictPNegativeType_iff_negativeTypeGap_pos.mp hstrict
  have hlogD_pos : 0 < Real.log (distRatio X) := Real.log_pos hratio
  have hratio_pos : 0 < distRatio X := zero_lt_one.trans hratio
  have hδ_lt : δ < liWestonEpsilon X p := by
    dsimp only [δ]; linarith [hq.2]
  have hrpow_lt :
      distRatio X ^ δ - 1 <
        negativeTypeGap X p / (D ^ p * liWestonGamma (Fintype.card X)) := by
    rw [liWestonEpsilon_def, lt_div_iff₀ hlogD_pos] at hδ_lt
    have hexp_lt := Real.exp_lt_exp.mpr hδ_lt
    have harg_pos :
        0 < 1 + negativeTypeGap X p / (D ^ p * liWestonGamma (Fintype.card X)) := by
      positivity
    rw [Real.exp_log harg_pos] at hexp_lt
    rw [Real.rpow_def_of_pos hratio_pos, mul_comm (Real.log (distRatio X)) δ]
    linarith
  have hcoeff_neg :
      D ^ p * liWestonGamma (Fintype.card X) * (distRatio X ^ δ - 1) -
        negativeTypeGap X p < 0 := by
    have hmul_lt := (lt_div_iff₀ (mul_pos hDp_pos hγ_pos)).mp hrpow_lt
    linarith
  have hratio_nn : 0 ≤ distRatio X ^ δ - 1 :=
    sub_nonneg.mpr (Real.one_le_rpow hratio.le hδ_pos.le)
  have hgap_bound := (isGreatest_negativeTypeGap hstrict.isPNegativeType).1
  rw [isStrictPNegativeType_iff_forall_injective_lt]
  intro m hm x hx ξ hξ0 hξ_ne
  have hm_le : m ≤ Fintype.card X := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective x hx
  let η (i j : Fin m) : ℝ :=
    Metric.distPow q (x i) (x j) - m₀ ^ δ * Metric.distPow p (x i) (x j)
  have hη_diag (i : Fin m) : η i i = 0 := by
    simp [η]
  have hη_bounds {i j : Fin m} (hij : i ≠ j) :
      0 ≤ η i j ∧ η i j ≤ m₀ ^ δ * D ^ p * (distRatio X ^ δ - 1) := by
    have hxij : x i ≠ x j := hx.ne hij
    have hd_pos : 0 < dist (x i) (x j) := dist_pos.mpr hxij
    have hd_ge : m₀ ≤ dist (x i) (x j) := minPosDist_le_dist_of_ne hxij
    have hd_le : dist (x i) (x j) ≤ D := dist_le_maxDist (x i) (x j)
    have hrew : η i j = dist (x i) (x j) ^ p * (dist (x i) (x j) ^ δ - m₀ ^ δ) := by
      dsimp only [η]
      rw [Metric.distPow_of_ne q hxij, Metric.distPow_of_ne p hxij,
        show q = p + δ by dsimp only [δ]; ring, Real.rpow_add hd_pos]
      ring
    rw [hrew]
    have hp_le : dist (x i) (x j) ^ p ≤ D ^ p := Real.rpow_le_rpow hd_pos.le hd_le hp
    have hδ_ge : m₀ ^ δ ≤ dist (x i) (x j) ^ δ := Real.rpow_le_rpow hm₀_pos.le hd_ge hδ_pos.le
    have hδ_le : dist (x i) (x j) ^ δ - m₀ ^ δ ≤ m₀ ^ δ * (distRatio X ^ δ - 1) := by
      have hdiv_rpow : dist (x i) (x j) ^ δ = m₀ ^ δ * (dist (x i) (x j) / m₀) ^ δ := by
        rw [← Real.mul_rpow hm₀_pos.le (div_nonneg hd_pos.le hm₀_pos.le),
          mul_div_cancel₀ _ hm₀_pos.ne']
      have hdiv_le : (dist (x i) (x j) / m₀) ^ δ ≤ distRatio X ^ δ := by
        rw [distRatio_def, minDistNe_eq_minPosDist]
        exact Real.rpow_le_rpow (div_nonneg hd_pos.le hm₀_pos.le)
          (div_le_div_of_nonneg_right hd_le hm₀_pos.le) hδ_pos.le
      rw [hdiv_rpow]
      nlinarith
    refine ⟨mul_nonneg (Real.rpow_nonneg hd_pos.le p) (sub_nonneg.mpr hδ_ge), ?_⟩
    calc dist (x i) (x j) ^ p * (dist (x i) (x j) ^ δ - m₀ ^ δ)
        ≤ D ^ p * (m₀ ^ δ * (distRatio X ^ δ - 1)) :=
          mul_le_mul hp_le hδ_le (sub_nonneg.mpr hδ_ge) hDp_pos.le
      _ = m₀ ^ δ * D ^ p * (distRatio X ^ δ - 1) := by ring
  let s (i : Fin m) : ℝ := max (ξ i) 0
  let t (i : Fin m) : ℝ := max (-ξ i) 0
  have hsub (i : Fin m) : ξ i = s i - t i := by
    dsimp only [s, t]
    by_cases h : 0 ≤ ξ i
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
    · push Not at h
      rw [max_eq_right h.le, max_eq_left (neg_nonneg.mpr h.le), zero_sub, neg_neg]
  let B : ℝ := m₀ ^ δ * D ^ p * (distRatio X ^ δ - 1)
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg hm₀δ_pos.le hDp_pos.le) hratio_nn
  have hterm_le (i j : Fin m) :
      η i j * ξ i * ξ j ≤ B * if i = j then 0 else s i * s j + t i * t j := by
    by_cases hij : i = j
    · subst hij
      simp [hη_diag]
    · obtain ⟨hη_nn, hη_le⟩ := hη_bounds hij
      simp only [hij, ↓reduceIte]
      rw [hsub i, hsub j]
      have hs_nn : 0 ≤ s i ∧ 0 ≤ s j := ⟨le_max_right _ _, le_max_right _ _⟩
      have ht_nn : 0 ≤ t i ∧ 0 ≤ t j := ⟨le_max_right _ _, le_max_right _ _⟩
      have hcross_nn : 0 ≤ η i j * (s i * t j + t i * s j) :=
        mul_nonneg hη_nn (add_nonneg (mul_nonneg hs_nn.1 ht_nn.2) (mul_nonneg ht_nn.1 hs_nn.2))
      have hsame_nn : 0 ≤ s i * s j + t i * t j :=
        add_nonneg (mul_nonneg hs_nn.1 hs_nn.2) (mul_nonneg ht_nn.1 ht_nn.2)
      calc η i j * (s i - t i) * (s j - t j)
          = η i j * (s i * s j + t i * t j) - η i j * (s i * t j + t i * s j) := by ring
        _ ≤ η i j * (s i * s j + t i * t j) := sub_le_self _ hcross_nn
        _ ≤ B * (s i * s j + t i * t j) := mul_le_mul_of_nonneg_right hη_le hsame_nn
  have hη_sum_le :
      (∑ i, ∑ j, η i j * ξ i * ξ j) ≤
        B * (((∑ k, |ξ k|) ^ 2 / 2) * liWestonGamma (Fintype.card X)) := by
    calc (∑ i, ∑ j, η i j * ξ i * ξ j)
        ≤ ∑ i, ∑ j, B * if i = j then 0 else s i * s j + t i * t j :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hterm_le i j
      _ = B * ∑ i, ∑ j, if i = j then 0 else s i * s j + t i * t j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ B * (((∑ k, |ξ k|) ^ 2 / 2) * liWestonGamma (Fintype.card X)) :=
          mul_le_mul_of_nonneg_left (offDiag_posNeg_le_liWestonGamma hm_le hξ0 hξ_ne) hB_nn
  have hp_sum_le :
      m₀ ^ δ * (∑ i, ∑ j, Metric.distPow p (x i) (x j) * ξ i * ξ j) ≤
        -m₀ ^ δ * ((negativeTypeGap X p / 2) * (∑ k, |ξ k|) ^ 2) := by
    have hraw := hgap_bound.2 hm x hx ξ hξ0
    nlinarith
  have hdecomp :
      (∑ i, ∑ j, Metric.distPow q (x i) (x j) * ξ i * ξ j) =
        m₀ ^ δ * (∑ i, ∑ j, Metric.distPow p (x i) (x j) * ξ i * ξ j) +
          ∑ i, ∑ j, η i j * ξ i * ξ j := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [η]; ring
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hξ_ne
  have hL_pos : 0 < ∑ k, |ξ k| :=
    Finset.sum_pos' (fun k _ ↦ abs_nonneg (ξ k)) ⟨k₀, Finset.mem_univ k₀, abs_pos.mpr hk₀⟩
  have hfac_pos : 0 < m₀ ^ δ * ((∑ k, |ξ k|) ^ 2 / 2) := by positivity
  have hprod_neg :
      (m₀ ^ δ * ((∑ k, |ξ k|) ^ 2 / 2)) *
        (D ^ p * liWestonGamma (Fintype.card X) * (distRatio X ^ δ - 1) -
          negativeTypeGap X p) < 0 :=
    mul_neg_of_pos_of_neg hfac_pos hcoeff_neg
  rw [hdecomp]
  dsimp only [B] at hη_sum_le
  linarith

end LiWestonExtension

end Papers.arxiv_2504_14840

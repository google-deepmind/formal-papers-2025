module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tran T. A. Nghia, Nghia V. Vo, Khoa V. H.
   Vu, "Nonsmooth Newton methods with effective subspaces for polyhedral regularization",
   arXiv:2511.16514, https://arxiv.org/abs/2511.16514. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Papers.arxiv_2511_16514.CompositeRegularizers
public import Papers.arxiv_2511_16514.Defs
public import Papers.arxiv_2511_16514.RegularizersBasic
public import Papers.arxiv_2511_16514.SortedL1
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Analysis.Convex.Majorization
import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution

/-!
# Formal Counterexamples for Compiled Source Discrepancies

Genuine-carrier counterexamples (under all standing and local assumptions) refuting the compiled
source formulas in Tran T. A. Nghia, Nghia V. Vo, and Khoa V. H. Vu, *Nonsmooth Newton methods
with effective subspaces for polyhedral regularization* (`arXiv:2511.16514`) whose hypotheses or
edge cases require sharpening. All proofs rely only on standard Lean axioms.

## Main declarations

- **$\ell_\infty$ interior-point counterexamples**:
  `counterexample_normalCone_l1UnitBall_interior`,
  `not_forall_normalCone_l1UnitBall_eq_cone_subdiff`,
  `counterexample_effectiveSubspace_lInfFun_interior`,
  `not_forall_effectiveSubspace_lInfFun_eq_signSpan`.
- **Sorted $\ell_1$ boundary-cardinality counterexample**:
  `counterexample_span_subdifferential_topKAbsSum_pos`,
  `not_forall_span_subdifferential_topKAbsSum_pos`.
- **FISTA extrapolation factor counterexamples and sharpness**:
  `counterexample_fista_extrapolate_bound`,
  `counterexample_fista_extrapolate_bound_of_gt_half`,
  `not_forall_fista_extrapolate_bound_two`.
- **Nonnegative $\ell_1$ proximal formula counterexample**:
  `counterexample_proximalMap_nonnegL1Fun`,
  `not_forall_proximalMap_nonnegL1Fun_paperFormula`.

## Source correspondence

Read against `main.tex` (`arXiv:2511.16514v3`):

- Section 4, Example (ii) (Eqs. (4) and (6)):
  `counterexample_normalCone_l1UnitBall_interior`,
  `not_forall_normalCone_l1UnitBall_eq_cone_subdiff`,
  `counterexample_effectiveSubspace_lInfFun_interior`,
  `not_forall_effectiveSubspace_lInfFun_eq_signSpan`.
- Section 4, Example (iii) (Proposition 4.2 and Eq. (10)):
  `counterexample_span_subdifferential_topKAbsSum_pos`,
  `not_forall_span_subdifferential_topKAbsSum_pos`.
- Section 3 (Eq. (41)):
  `counterexample_fista_extrapolate_bound`,
  `counterexample_fista_extrapolate_bound_of_gt_half`,
  `not_forall_fista_extrapolate_bound_two`.
- Section 5.4 (nonnegative $\ell_1$ proximal operator formula):
  `counterexample_proximalMap_nonnegL1Fun`,
  `not_forall_proximalMap_nonnegL1Fun_paperFormula`.

## Formalization notes

Each theorem in this module constructs an explicit counterexample on the canonical Euclidean
carrier establishing the necessity of the sharp hypotheses proved in `RegularizersBasic.lean`,
`SortedL1.lean`, `QuadraticConvergence.lean`, and `CompositeRegularizers.lean`. Note that the FISTA
extrapolation factor-`2` bound refuted in Section 3 below appeared in the earlier `v1` preprint and
was already corrected to `3` in `arXiv:2511.16514v3`.
-/

public section

namespace Papers.arxiv_2511_16514

open scoped InnerProductSpace NNReal BigOperators

/-! ### 1. Interior-Point Counterexamples for the $\ell_\infty$ Regularizer -/

section LInfInteriorErrata

/-- At the nonzero interior point `z = (1/2, 0)` of the $\ell_1$ unit ball in `ℝ²`, the vector
`w = (1, 0)` lies in the pointed conic hull of `∂‖·‖₁(z)` but not in the normal cone
`normalCone (l1UnitBall 2) z = {0}`, showing that the normal-cone formula
`N_{B₁}(z) = cone(∂‖·‖₁(z))` fails without the boundary condition `‖z‖₁ = 1`. -/
theorem counterexample_normalCone_l1UnitBall_interior :
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    z ≠ 0 ∧
      z ∈ l1UnitBall 2 ∧
      ∑ i : Fin 2, |z.ofLp i| < 1 ∧
      w ∈ (PointedCone.hull ℝ
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) l1Fun z) :
        Set (EuclideanSpace ℝ (Fin 2))) ∧
      w ∉ Optimization.normalCone (l1UnitBall 2) z ∧
      Optimization.normalCone (l1UnitBall 2) z ≠
        (PointedCone.hull ℝ
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) l1Fun z) :
          Set (EuclideanSpace ℝ (Fin 2))) := by
  intro z w
  have hz_ne : z ≠ 0 := by
    intro h
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) h
    norm_num [z] at h0
  have hz_sum : ∑ i : Fin 2, |z.ofLp i| < 1 := by
    rw [Fin.sum_univ_two]
    norm_num [z]
  have hz_ball : z ∈ l1UnitBall 2 := mem_l1UnitBall_iff.mpr hz_sum.le
  have hw_sub :
      w ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) l1Fun z := by
    rw [mem_subdifferential_l1Fun_iff]
    refine ⟨Fin.forall_fin_two.mpr ⟨?_, ?_⟩, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · intro h0; norm_num [z] at h0
    · intro _; norm_num [w]
    · intro _; norm_num [z, w]
    · intro h0; simp [z] at h0
  have hw_cone :
      w ∈ (PointedCone.hull ℝ
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) l1Fun z) :
        Set (EuclideanSpace ℝ (Fin 2))) :=
    PointedCone.subset_hull hw_sub
  have hw_not_nc : w ∉ Optimization.normalCone (l1UnitBall 2) z := by
    rw [normalCone_l1UnitBall_of_lt_one hz_sum, Set.mem_singleton_iff]
    intro h
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) h
    norm_num [w] at h0
  exact ⟨hz_ne, hz_ball, hz_sum, hw_cone, hw_not_nc, fun h ↦ hw_not_nc (h.symm ▸ hw_cone)⟩

/-- Refutation of the unrestricted normal-cone identity `N_{B₁}(z) = cone(∂‖·‖₁(z))` over all
`z ∈ l1UnitBall 2`. -/
theorem not_forall_normalCone_l1UnitBall_eq_cone_subdiff :
    ¬ ∀ z ∈ l1UnitBall 2,
      Optimization.normalCone (l1UnitBall 2) z =
        (PointedCone.hull ℝ
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) l1Fun z) :
          Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hall
  obtain ⟨-, hz_ball, -, -, -, hne⟩ := counterexample_normalCone_l1UnitBall_interior
  exact hne (hall _ hz_ball)

/-- At the nonzero interior point `z = (1/2, 0)` of the $\ell_1$ unit ball in `ℝ²`, the effective
subspace `effectiveSubspace lInfFun z` is `⊥`, whereas `w = (1, 0)` satisfies
`w_i = 1 * realSign (z_i)` on the support of `z`, showing that the boundary effective-subspace
formula fails without `‖z‖₁ = 1`. -/
theorem counterexample_effectiveSubspace_lInfFun_interior :
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 / 2 : ℝ), 0]
    let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    z ≠ 0 ∧
      z ∈ l1UnitBall 2 ∧
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) lInfFun z ≠ ⊤ ∧
      ∑ i : Fin 2, |z.ofLp i| < 1 ∧
      w ∉ effectiveSubspace lInfFun z ∧
      (∃ α : ℝ, ∀ i : Fin 2, z.ofLp i ≠ 0 → w.ofLp i = α * realSign (z.ofLp i)) ∧
      (effectiveSubspace lInfFun z : Set (EuclideanSpace ℝ (Fin 2))) ≠
        {x | ∃ α : ℝ, ∀ i : Fin 2, z.ofLp i ≠ 0 → x.ofLp i = α * realSign (z.ofLp i)} := by
  intro z w
  have hz_ne : z ≠ 0 := by
    intro h
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) h
    norm_num [z] at h0
  have hz_sum : ∑ i : Fin 2, |z.ofLp i| < 1 := by
    rw [Fin.sum_univ_two]
    norm_num [z]
  have hz_ball : z ∈ l1UnitBall 2 := mem_l1UnitBall_iff.mpr hz_sum.le
  have hz_dom :
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) lInfFun z ≠ ⊤ := by
    rw [fenchelConjugate_lInfFun 2, VariationalAnalysis.charIndicator_of_mem hz_ball]
    exact EReal.zero_ne_top
  have hw_not_eff : w ∉ effectiveSubspace lInfFun z := by
    rw [effectiveSubspace_lInfFun_of_lt_one hz_sum, Submodule.mem_bot]
    intro h
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) h
    norm_num [w] at h0
  have hw_rhs :
      ∃ α : ℝ, ∀ i : Fin 2, z.ofLp i ≠ 0 → w.ofLp i = α * realSign (z.ofLp i) := by
    refine ⟨1, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
    · intro _; norm_num [z, w]
    · intro h0; simp [z] at h0
  refine ⟨hz_ne, hz_ball, hz_dom, hz_sum, hw_not_eff, hw_rhs, fun h ↦ ?_⟩
  have hw_mem : w ∈ (effectiveSubspace lInfFun z : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [h]
    exact hw_rhs
  exact hw_not_eff hw_mem

/-- Refutation of the unrestricted $\ell_\infty$ effective-subspace identity over all
`z ∈ l1UnitBall 2`. -/
theorem not_forall_effectiveSubspace_lInfFun_eq_signSpan :
    ¬ ∀ z ∈ l1UnitBall 2,
      (effectiveSubspace lInfFun z : Set (EuclideanSpace ℝ (Fin 2))) =
        {x | ∃ α : ℝ, ∀ i : Fin 2, z.ofLp i ≠ 0 → x.ofLp i = α * realSign (z.ofLp i)} := by
  intro hall
  obtain ⟨-, hz_ball, -, -, -, -, hne⟩ := counterexample_effectiveSubspace_lInfFun_interior
  exact hne (hall _ hz_ball)

end LInfInteriorErrata

/-! ### 2. Boundary-Cardinality Counterexample for the Sorted $\ell_1$ Span Formula -/

section SortedL1SpanErratum

/-- For the antitone positive weights `lam = (2, 1) = oscarWeights 2 1 1` and the dual-ball point
`z = (3/2, 3/2) ∈ C_lam` in `ℝ²`, the active index `k = 1` satisfies `|z|_{(k)} = 3/2 > 0` and
`k + 1 = |T_k| + |E_k| = 2`. Consequently `∂s_k(z) = {(1, 1)}` is a singleton and both
`span ∂s_k(z)` and `effectiveSubspace (sortedL1Fun lam) z` equal `span{(1, 1)}`, whereas the
difference generator `e_0 - (sign z_0 / sign z_1) e_1 = (1, -1)` lies in the unguarded spanning
set but outside both `span ∂s_k(z)` and `effectiveSubspace (sortedL1Fun lam) z`. -/
theorem counterexample_span_subdifferential_topKAbsSum_pos :
    let lam : Fin 2 → ℝ := ![(2 : ℝ), 1]
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(3 / 2 : ℝ), (3 / 2 : ℝ)]
    let k : Fin 2 := 1
    let vk : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
    let mk : Fin 2 := (topKEqual k z).max' (topKEqual_nonempty k z)
    let d : EuclideanSpace ℝ (Fin 2) :=
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
        (realSign (z.ofLp 0) / realSign (z.ofLp mk)) • EuclideanSpace.single mk (1 : ℝ)
    let paperRhs : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℝ ({vk} ∪
        (fun j ↦ EuclideanSpace.single j (1 : ℝ) -
          (realSign (z.ofLp j) / realSign (z.ofLp mk)) • EuclideanSpace.single mk (1 : ℝ)) ''
          ((topKEqual k z).erase mk : Set (Fin 2)))
    (Antitone lam ∧ (∀ i : Fin 2, 0 ≤ lam i) ∧ 0 < lam 0 ∧ lam = oscarWeights 2 1 1) ∧
      z ∈ sortedL1DualBall lam ∧
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) (sortedL1Fun lam) z ≠ ⊤ ∧
      k ∈ sortedL1ActiveSet lam z ∧
      0 < absSorted z k ∧
      k.val + 1 = (topKStrictAbove k z).card + (topKEqual k z).card ∧
      vk ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun w ↦ (topKAbsSum k w : EReal)) z ∧
      d ∈ paperRhs ∧
      d ∉ Submodule.span ℝ
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun w ↦ (topKAbsSum k w : EReal)) z) ∧
      Submodule.span ℝ
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun w ↦ (topKAbsSum k w : EReal)) z) ≠ paperRhs ∧
      d ∉ effectiveSubspace (sortedL1Fun lam) z := by
  intro lam z k vk mk d paperRhs
  have hlam_oscar : lam = oscarWeights 2 1 1 := by
    ext i
    fin_cases i <;> norm_num [lam, oscarWeights_apply]
  have hlam_anti : Antitone lam := by
    rw [hlam_oscar]
    exact antitone_oscarWeights 2 1 (by norm_num)
  have hlam_nn : ∀ i : Fin 2, 0 ≤ lam i := by
    intro i
    fin_cases i <;> norm_num [lam]
  have hlam_pos : 0 < lam 0 := by norm_num [lam]
  have habs_z : (fun i : Fin 2 ↦ |z.ofLp i|) = fun _ ↦ (3 / 2 : ℝ) := by
    ext i
    fin_cases i <;> simp [z] <;> norm_num
  have habsSorted : absSorted z = fun _ ↦ (3 / 2 : ℝ) := by
    rw [absSorted_def, habs_z]
    exact TauCeti.decSort_eq_self_of_antitone antitone_const
  have hfilt0 : Finset.univ.filter (· ≤ (0 : Fin 2)) = {(0 : Fin 2)} := by
    ext i; fin_cases i <;> simp
  have hfilt1 : Finset.univ.filter (· ≤ (1 : Fin 2)) = Finset.univ := by
    ext i; fin_cases i <;> simp
  have hs0 : topKAbsSum (0 : Fin 2) z = 3 / 2 := by
    rw [topKAbsSum_apply, hfilt0, Finset.sum_singleton, habsSorted]
  have hs1 : topKAbsSum (1 : Fin 2) z = 3 := by
    rw [topKAbsSum_apply, hfilt1, Fin.sum_univ_two, habsSorted]
    norm_num
  have hL0 : cumWeight lam (0 : Fin 2) = 2 := by
    rw [cumWeight_apply, hfilt0, Finset.sum_singleton]
    rfl
  have hL1 : cumWeight lam (1 : Fin 2) = 3 := by
    rw [cumWeight_apply, hfilt1, Fin.sum_univ_two]
    norm_num [lam]
  have hz_ball : z ∈ sortedL1DualBall lam := by
    rw [mem_sortedL1DualBall_iff]
    exact Fin.forall_fin_two.mpr ⟨by rw [hs0, hL0]; norm_num, by rw [hs1, hL1]⟩
  have hz_dom :
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) (sortedL1Fun lam) z ≠ ⊤ := by
    rw [fenchelConjugate_sortedL1Fun hlam_anti hlam_nn,
      VariationalAnalysis.charIndicator_of_mem hz_ball]
    exact EReal.zero_ne_top
  have hactive : sortedL1ActiveSet lam z = {k} := by
    ext j
    rw [mem_sortedL1ActiveSet_iff, Finset.mem_singleton]
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, hs0, hL0, k]
      constructor <;> intro h
      · norm_num at h
      · exact absurd h (by decide)
    · simp [k, hs1, hL1]
  have hk_act : k ∈ sortedL1ActiveSet lam z := by rw [hactive]; exact Finset.mem_singleton_self k
  have hpos : 0 < absSorted z k := by rw [habsSorted]; norm_num
  have hT : topKStrictAbove k z = ∅ := by
    ext i
    rw [mem_topKStrictAbove_iff, habsSorted]
    fin_cases i <;> simp [z] <;> norm_num
  have hE : topKEqual k z = Finset.univ := by
    ext i
    rw [mem_topKEqual_iff, habsSorted]
    fin_cases i <;> simp [z] <;> norm_num
  have hR : topKStrictBelow k z = ∅ := by
    ext i
    rw [mem_topKStrictBelow_iff, habsSorted]
    fin_cases i <;> simp [z] <;> norm_num
  have hcard : k.val + 1 = (topKStrictAbove k z).card + (topKEqual k z).card := by
    rw [hT, hE]
    simp [k]
  have hvk :
      vk ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (fun w ↦ (topKAbsSum k w : EReal)) z := by
    rw [subdifferential_topKAbsSum_of_pos hpos, Set.mem_ofPred_eq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> norm_num [vk]
    · intro i hi; rw [hT] at hi; exact absurd hi (Finset.notMem_empty i)
    · intro i _
      refine ⟨1, zero_le_one, ?_⟩
      fin_cases i <;> norm_num [z, vk]
    · intro i hi; rw [hR] at hi; exact absurd hi (Finset.notMem_empty i)
    · rw [hT, hE, Fin.sum_univ_two]
      norm_num [vk, k]
  have hmk : mk = (1 : Fin 2) := by
    refine le_antisymm (Fin.le_last mk) ?_
    exact Finset.le_max' (topKEqual k z) (1 : Fin 2) (by rw [hE]; exact Finset.mem_univ 1)
  have h0_mem : (0 : Fin 2) ∈ (topKEqual k z).erase mk := by
    rw [Finset.mem_erase, hmk, hE]
    exact ⟨by decide, Finset.mem_univ 0⟩
  have hd_rhs : d ∈ paperRhs :=
    Submodule.subset_span (Set.mem_union_right _ ⟨(0 : Fin 2), Finset.mem_coe.mpr h0_mem, rfl⟩)
  have hspan_eq :
      Submodule.span ℝ
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun w ↦ (topKAbsSum k w : EReal)) z) = Submodule.span ℝ {vk} :=
    span_subdifferential_topKAbsSum_of_pos_of_eq_card hpos hcard hvk
  have hd_not_vk : d ∉ Submodule.span ℝ {vk} := by
    rw [Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    have hc0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) hc
    have hc1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) hc
    simp only [d, hmk, PiLp.smul_apply, PiLp.sub_apply, PiLp.ofLp_single, Pi.single_apply,
      smul_eq_mul] at hc0 hc1
    norm_num [z, vk] at hc0 hc1
    linarith
  have hd_not_span :
      d ∉ Submodule.span ℝ
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun w ↦ (topKAbsSum k w : EReal)) z) := by
    rw [hspan_eq]
    exact hd_not_vk
  have hne :
      Submodule.span ℝ
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun w ↦ (topKAbsSum k w : EReal)) z) ≠ paperRhs :=
    fun h ↦ hd_not_span (h.symm ▸ hd_rhs)
  have hd_not_eff : d ∉ effectiveSubspace (sortedL1Fun lam) z := by
    rw [effectiveSubspace_def,
      vectorSpan_subdifferential_fenchelConjugate_sortedL1Fun hlam_anti hlam_nn hz_ball,
      hactive]
    simp only [Finset.coe_singleton, Set.mem_singleton_iff, Set.iUnion_iUnion_eq_left,
      Submodule.span_eq, hspan_eq]
    exact hd_not_vk
  exact ⟨⟨hlam_anti, hlam_nn, hlam_pos, hlam_oscar⟩, hz_ball, hz_dom, hk_act, hpos, hcard, hvk,
    hd_rhs, hd_not_span, hne, hd_not_eff⟩

/-- Refutation of the unguarded positive-threshold span formula for `∂s_k(z)` over all valid
sorted $\ell_1$ weights, dual-ball points, active indices with `|z|_{(k)} > 0`, and subgradients
`v_k ∈ ∂s_k(z)`. -/
theorem not_forall_span_subdifferential_topKAbsSum_pos :
    ¬ ∀ (lam : Fin 2 → ℝ), Antitone lam → (∀ i : Fin 2, 0 ≤ lam i) → 0 < lam 0 →
      ∀ (z : EuclideanSpace ℝ (Fin 2)), z ∈ sortedL1DualBall lam →
        ∀ (k : Fin 2), k ∈ sortedL1ActiveSet lam z → 0 < absSorted z k →
          ∀ (vk : EuclideanSpace ℝ (Fin 2)),
            vk ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
              (fun w ↦ (topKAbsSum k w : EReal)) z →
            Submodule.span ℝ
              (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
                (fun w ↦ (topKAbsSum k w : EReal)) z) =
              Submodule.span ℝ ({vk} ∪
                (fun j ↦ EuclideanSpace.single j (1 : ℝ) -
                  (realSign (z.ofLp j) /
                    realSign (z.ofLp ((topKEqual k z).max' (topKEqual_nonempty k z)))) •
                    EuclideanSpace.single ((topKEqual k z).max' (topKEqual_nonempty k z))
                      (1 : ℝ)) ''
                  ((topKEqual k z).erase ((topKEqual k z).max' (topKEqual_nonempty k z)) :
                    Set (Fin 2))) := by
  intro hall
  obtain ⟨⟨hanti, hnn, hpos0, -⟩, hz_ball, -, hk_act, hpos, -, hvk, -, -, hne, -⟩ :=
    counterexample_span_subdifferential_topKAbsSum_pos
  exact hne (hall _ hanti hnn hpos0 _ hz_ball _ hk_act hpos _ hvk)

end SortedL1SpanErratum

/-! ### 3. Counterexamples and Sharpness for the FISTA Extrapolation Bound -/

section FistaBoundErratum

/-- On `ℝ`, the iterates `x_0 = -1`, `x_1 = 1` around `xBar = 0` with extrapolation parameter
`β_k = 1 ∈ (0, 1]` satisfy `‖u_1 - xBar‖ = ‖(1 + β_1)(x_1 - xBar) - β_1(x_0 - xBar)‖ = 3`
while `max ‖x_1 - xBar‖ ‖x_0 - xBar‖ = 1`. This refutes the factor-`2` bound and shows that the
repaired factor `3` is attained with equality. -/
theorem counterexample_fista_extrapolate_bound :
    let β : ℕ → ℝ := fun _ ↦ 1
    let x : ℕ → ℝ := fun n ↦ if n = 0 then (-1 : ℝ) else 1
    let xBar : ℝ := 0
    (∀ k : ℕ, β k ∈ Set.Ioc (0 : ℝ) 1) ∧
      fistaExtrapolate β x 1 - xBar = (1 + β 1) • (x 1 - xBar) - β 1 • (x 0 - xBar) ∧
      ‖fistaExtrapolate β x 1 - xBar‖ = 3 ∧
      fistaErrorSeq x xBar 1 = 1 ∧
      2 * fistaErrorSeq x xBar 1 < ‖fistaExtrapolate β x 1 - xBar‖ ∧
      ‖fistaExtrapolate β x 1 - xBar‖ = 3 * fistaErrorSeq x xBar 1 := by
  intro β x xBar
  have hβ : ∀ k : ℕ, β k ∈ Set.Ioc (0 : ℝ) 1 := fun _ ↦ ⟨by norm_num [β], by norm_num [β]⟩
  have hrewrite :
      fistaExtrapolate β x 1 - xBar = (1 + β 1) • (x 1 - xBar) - β 1 • (x 0 - xBar) := by
    rw [fistaExtrapolate_succ]
    simp only [smul_eq_mul]
    ring
  have hnorm : ‖fistaExtrapolate β x 1 - xBar‖ = 3 := by
    rw [fistaExtrapolate_succ]
    norm_num [β, x, xBar]
  have herr : fistaErrorSeq x xBar 1 = 1 := by
    rw [fistaErrorSeq_succ]
    norm_num [x, xBar]
  exact ⟨hβ, hrewrite, hnorm, herr, by linarith, by linarith⟩

/-- The factor-`2` FISTA extrapolation bound fails for every constant extrapolation parameter
`b ∈ (1/2, 1]`, including strictly interior parameters `b ∈ (1/2, 1)`. -/
theorem counterexample_fista_extrapolate_bound_of_gt_half {b : ℝ} (hb_gt : 1 / 2 < b)
    (hb_le : b ≤ 1) :
    let β : ℕ → ℝ := fun _ ↦ b
    let x : ℕ → ℝ := fun n ↦ if n = 0 then (-1 : ℝ) else 1
    let xBar : ℝ := 0
    (∀ k : ℕ, β k ∈ Set.Ioc (0 : ℝ) 1) ∧
      ‖fistaExtrapolate β x 1 - xBar‖ = 1 + 2 * b ∧
      2 * fistaErrorSeq x xBar 1 < ‖fistaExtrapolate β x 1 - xBar‖ := by
  intro β x xBar
  have hβ : ∀ k : ℕ, β k ∈ Set.Ioc (0 : ℝ) 1 := fun _ ↦ ⟨by linarith, hb_le⟩
  have hval : fistaExtrapolate β x 1 - xBar = 1 + 2 * b := by
    rw [fistaExtrapolate_succ]
    simp only [β, x, xBar, sub_zero, smul_eq_mul]
    norm_num
    ring
  have hnorm : ‖fistaExtrapolate β x 1 - xBar‖ = 1 + 2 * b := by
    rw [hval, Real.norm_of_nonneg (by linarith)]
  have herr : fistaErrorSeq x xBar 1 = 1 := by
    rw [fistaErrorSeq_succ]
    norm_num [x, xBar]
  exact ⟨hβ, hnorm, by linarith⟩

/-- Refutation of the universal factor-`2` FISTA extrapolation bound over sequences with
`β k ∈ (0, 1]`. -/
theorem not_forall_fista_extrapolate_bound_two :
    ¬ ∀ (β : ℕ → ℝ) (x : ℕ → ℝ) (xBar : ℝ) (k : ℕ),
      (∀ j : ℕ, β j ∈ Set.Ioc (0 : ℝ) 1) →
      ‖fistaExtrapolate β x k - xBar‖ ≤ 2 * fistaErrorSeq x xBar k := by
  intro hall
  obtain ⟨hβ, -, -, -, hlt, -⟩ := counterexample_fista_extrapolate_bound
  linarith [hall (fun _ ↦ 1) (fun n ↦ if n = 0 then (-1 : ℝ) else 1) 0 1 hβ]

end FistaBoundErratum

/-! ### 4. Counterexample for the Nonnegative $\ell_1$ Proximal Formula -/

section NonnegL1ProxErratum

/-- On `ℝ¹` with `lam = 2 > 0`, `α = 1 > 0`, and `v = -1`, the true proximal point
`prox_{α (lam ‖·‖₁ + δ_{ℝ₊})}(v)` equals `0`, whereas the unclamped expression
`max(0, sign(v) * (|v| - α * lam))` evaluates to `max(0, (-1) * (1 - 2)) = 1 ≠ 0`. -/
theorem counterexample_proximalMap_nonnegL1Fun :
    let lam : ℝ := 2
    let α : ℝ≥0 := 1
    let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(-1 : ℝ)]
    let paperFormula : EuclideanSpace ℝ (Fin 1) :=
      WithLp.toLp 2 fun i : Fin 1 ↦
        max (0 : ℝ) (realSign (v.ofLp i) * (|v.ofLp i| - (α : ℝ) * lam))
    0 < lam ∧
      0 < α ∧
      (TauCeti.proximalMap (nonnegL1Fun lam) α v).ofLp 0 = 0 ∧
      paperFormula.ofLp 0 = 1 ∧
      TauCeti.proximalMap (nonnegL1Fun lam) α v ≠ paperFormula := by
  intro lam α v paperFormula
  have hlam : (0 : ℝ) < lam := by norm_num [lam]
  have hα : (0 : ℝ≥0) < α := by norm_num [α]
  have hprox : (TauCeti.proximalMap (nonnegL1Fun lam) α v).ofLp 0 = 0 := by
    rw [proximalMap_nonnegL1Fun hα v 0]
    norm_num [v, α, lam]
  have hpaper : paperFormula.ofLp 0 = 1 := by
    have hv0 : v.ofLp 0 = -1 := rfl
    change max (0 : ℝ) (realSign (v.ofLp 0) * (|v.ofLp 0| - (α : ℝ) * lam)) = 1
    rw [hv0, realSign_neg (by norm_num : (-1 : ℝ) < 0)]
    norm_num [α, lam]
  refine ⟨hlam, hα, hprox, hpaper, fun h ↦ ?_⟩
  have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u.ofLp 0) h
  rw [hprox, hpaper] at h0
  norm_num at h0

/-- Refutation of the unclamped coordinate formula `max(0, sign(v_i) * (|v_i| - α * lam))` for
`prox_{α (lam ‖·‖₁ + δ_{ℝ₊})}` under `lam > 0` and `α > 0`. -/
theorem not_forall_proximalMap_nonnegL1Fun_paperFormula :
    ¬ ∀ (lam : ℝ), 0 < lam → ∀ (α : ℝ≥0), 0 < α →
      ∀ (v : EuclideanSpace ℝ (Fin 1)) (i : Fin 1),
        (TauCeti.proximalMap (nonnegL1Fun lam) α v).ofLp i =
          max (0 : ℝ) (realSign (v.ofLp i) * (|v.ofLp i| - (α : ℝ) * lam)) := by
  intro hall
  obtain ⟨hlam, hα, -, -, hne⟩ := counterexample_proximalMap_nonnegL1Fun
  exact hne (by ext i; exact hall 2 hlam 1 hα _ i)

end NonnegL1ProxErratum

end Papers.arxiv_2511_16514

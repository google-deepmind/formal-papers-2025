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

public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Optimization.VariationalAnalysis.PolyhedralFunction
public import PaperLib.Optimization.VariationalAnalysis.PolyhedralSecondOrder
public import PaperLib.Optimization.VariationalAnalysis.SubspaceContainingDeriv
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2511_16514.Defs
public import Papers.arxiv_2511_16514.RegularizersBasic
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Optimization.Convex.PolyhedralErrorBound
import PaperLib.Optimization.VariationalAnalysis.TiltStability
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Papers.arxiv_2511_16514.QuadraticConvergence
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Comparisons with Coderivative-Based and SCD Nonsmooth Newton Methods

Formalization of Proposition 3.6 and Corollary 3.7 of Tran T. A. Nghia, Nghia V. Vo, and
Khoa V. H. Vu, *Nonsmooth Newton methods with effective subspaces for polyhedral regularization*
(`arXiv:2511.16514`), together with concrete non-degenerate witnesses.

## Main declarations

- **Effective-subspace identification and Proposition 3.6 (indicator and support cases)**:
  `effectiveSubspace_charIndicator_eq_span_criticalCone`,
  `prop_compare_charIndicator_limitingNormalCone`, `prop_compare_charIndicator_scDerivative`,
  `effectiveSubspace_supportFun_eq_span_normalCone`,
  `prop_compare_supportFun_limitingNormalCone`, `prop_compare_supportFun_scDerivative`,
  `prop_compare`.
- **SCD Newton direction and Corollary 3.7**: `IsScdNewtonDir`, `isScdNewtonDir_def`,
  `isScdNewtonDir_iff`, `coro_compare_dir`, `coro_compare_ista`.
- **Concrete witnesses on `C = Set.Icc (-1 : ℝ) 1`**:
  `witness_compare_charIndicator_Icc`, `witness_compare_supportFun_Icc`.
- **Concrete non-degenerate witnesses on `EuclideanSpace ℝ (Fin 2)`**:
  `isConvexPolyhedron_lInfUnitBall`, `isConvexPolyhedron_lInfUnitBall_two`,
  `witness_compare_charIndicator_lInfUnitBall_two`,
  `witness_compare_supportFun_lInfUnitBall_two`, `witness_compare_ista_lInfUnitBall_two`.

## Source correspondence

Read against `main.tex` (`arXiv:2511.16514v3`, Section 3):

- Proposition 3.6, Section 3, Eqs. (35)–(36):
  `effectiveSubspace_charIndicator_eq_span_criticalCone`,
  `prop_compare_charIndicator_limitingNormalCone`, `prop_compare_charIndicator_scDerivative`,
  `effectiveSubspace_supportFun_eq_span_normalCone`,
  `prop_compare_supportFun_limitingNormalCone`, `prop_compare_supportFun_scDerivative`,
  `prop_compare`.
- Corollary 3.7: `IsScdNewtonDir`, `isScdNewtonDir_def`, `isScdNewtonDir_iff`,
  `coro_compare_dir`, `coro_compare_ista`.
-/

public section

namespace Papers.arxiv_2511_16514

open Filter Set Topology
open scoped InnerProductSpace NNReal

/-! ### 1. Basic Subdifferential and Duality Bridges -/

section DualityBridges

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma subdifferential_charIndicator_eq_normalCone_fun (C : Set H) :
    TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator C) =
      Optimization.normalCone C := by
  funext x
  ext v
  rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff, Optimization.mem_normalCone_iff]
  simp only [innerₗ_apply_apply, real_inner_comm]

private lemma nonempty_of_mem_subdifferential_supportFun {C : Set H} {xBar zBar : H}
    (hzBar : zBar ∈ TauCeti.subdifferential (innerₗ H)
      (VariationalAnalysis.supportFun (innerₗ H) C) xBar) :
    C.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  subst h
  have hbot : VariationalAnalysis.supportFun (innerₗ H) (∅ : Set H) xBar ≠ ⊥ :=
    TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hzBar
  exact hbot (VariationalAnalysis.supportFun_empty (innerₗ H) xBar)

private lemma subdifferential_supportFun_eq_inv_normalCone [CompleteSpace H] {C : Set H}
    (hCconv : Convex ℝ C) (hCcl : IsClosed C) :
    TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.supportFun (innerₗ H) C) =
      SetValuedMap.inv (Optimization.normalCone C) := by
  have hbiconj :
      TauCeti.fenchelConjugate (innerₗ H).flip
          (TauCeti.fenchelConjugate (innerₗ H) (VariationalAnalysis.charIndicator C)) =
        VariationalAnalysis.charIndicator C := by
    rw [flip_innerₗ, VariationalAnalysis.fenchelConjugate_charIndicator,
      VariationalAnalysis.fenchelConjugate_innerₗ_supportFun_eq_charIndicator hCconv hCcl]
  funext x
  ext z
  rw [SetValuedMap.inv_def]
  change z ∈ TauCeti.subdifferential (innerₗ H)
      (VariationalAnalysis.supportFun (innerₗ H) C) x ↔ x ∈ Optimization.normalCone C z
  rw [← VariationalAnalysis.fenchelConjugate_charIndicator (innerₗ H) C,
    ← subdifferential_charIndicator_eq_normalCone_fun]
  have hiff := TauCeti.mem_subdifferential_fenchelConjugate_iff (B := innerₗ H)
    (f := VariationalAnalysis.charIndicator C) (x := z) (y := x) (congrFun hbiconj z)
  rwa [flip_innerₗ] at hiff

private lemma isProper_supportFun_of_nonempty {C : Set H} (hCne : C.Nonempty) :
    TauCeti.IsProper (VariationalAnalysis.supportFun (innerₗ H) C) := by
  rw [TauCeti.isProper_iff]
  refine ⟨fun x ↦ ?_, 0, ?_⟩
  · obtain ⟨c₀, hc₀⟩ := hCne
    have hle := VariationalAnalysis.le_supportFun (innerₗ H) hc₀ x
    intro hbot
    rw [hbot] at hle
    exact (EReal.coe_ne_bot _) (le_bot_iff.mp hle)
  · rw [VariationalAnalysis.supportFun_zero_right (innerₗ H) hCne]
    exact EReal.coe_ne_top 0

private lemma lowerSemicontinuous_supportFun (C : Set H) :
    LowerSemicontinuous (VariationalAnalysis.supportFun (innerₗ H) C) := by
  rw [← VariationalAnalysis.fenchelConjugate_charIndicator (innerₗ H) C]
  exact TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _

private lemma mem_innerSecondOrderSubdiff_of_mem_innerLimitingNormalCone
    {g : H → EReal} (hconv : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)})
    {y z u d : H}
    (hmem : WithLp.toLp 2 (u, -d) ∈
      VariationalAnalysis.innerLimitingNormalCone
        (WithLp.ofLp ⁻¹' SetValuedMap.graph (TauCeti.subdifferential (innerₗ H) g))
        (WithLp.toLp 2 (y, z))) :
    u ∈ VariationalAnalysis.innerSecondOrderSubdiff g y z d := by
  have hsub : VariationalAnalysis.innerLimitingSubdiff g =
      TauCeti.subdifferential (innerₗ H) g :=
    funext fun x ↦ VariationalAnalysis.innerLimitingSubdiff_eq_subdifferential_of_convex hconv x
  rw [VariationalAnalysis.mem_innerSecondOrderSubdiff_iff, hsub,
    VariationalAnalysis.mem_innerLimitingCoderivative_iff,
    VariationalAnalysis.mem_limitingCoderivative_iff]
  let e : WithLp 2 (H × H) ≃L[ℝ] H × H := WithLp.prodContinuousLinearEquiv 2 ℝ H H
  have hpre : WithLp.ofLp ⁻¹' SetValuedMap.graph (TauCeti.subdifferential (innerₗ H) g) =
      e ⁻¹' SetValuedMap.graph (TauCeti.subdifferential (innerₗ H) g) := rfl
  rw [VariationalAnalysis.mem_innerLimitingNormalCone_iff, hpre,
    VariationalAnalysis.mem_limitingNormalCone_preimage_iff e] at hmem
  have hcomp :
      (innerSL ℝ (WithLp.toLp 2 (u, -d))).comp (e.symm : (H × H) →L[ℝ] WithLp 2 (H × H)) =
        (innerSL ℝ u).comp (.fst ℝ H H) - (innerSL ℝ d).comp (.snd ℝ H H) := by
    refine ContinuousLinearMap.ext fun p ↦ ?_
    change ⟪WithLp.toLp 2 (u, -d), WithLp.toLp 2 p⟫_ℝ = ⟪u, p.1⟫_ℝ - ⟪d, p.2⟫_ℝ
    rw [WithLp.prod_inner_apply]
    simp [inner_neg_left, sub_eq_add_neg]
  simpa only [hcomp, e, WithLp.prodContinuousLinearEquiv_apply, WithLp.ofLp_toLp] using hmem

end DualityBridges

/-! ### 2. Proposition 3.6: Indicator and Support Cases -/

section PropCompare

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Effective subspace of a polyhedral indicator function**: for a convex polyhedron `C` and
`zBar ∈ ∂δ_C(xBar)`, the effective subspace `effectiveSubspace (charIndicator C) zBar` coincides
with the linear span of the critical cone `polyhedralCriticalCone C xBar zBar`. -/
theorem effectiveSubspace_charIndicator_eq_span_criticalCone {C : Set H}
    (hC : TauCeti.IsConvexPolyhedron C) {xBar zBar : H}
    (hzBar : zBar ∈ TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator C) xBar) :
    effectiveSubspace (VariationalAnalysis.charIndicator C) zBar =
      Submodule.span ℝ (VariationalAnalysis.polyhedralCriticalCone C xBar zBar) := by
  have hxC : xBar ∈ C :=
    (VariationalAnalysis.mem_subdifferential_charIndicator_iff (innerₗ H)).mp hzBar |>.1
  have hzN : zBar ∈ Optimization.normalCone C xBar := by
    rwa [← subdifferential_charIndicator_eq_normalCone_fun]
  have hconj :
      TauCeti.subdifferential (innerₗ H)
          (TauCeti.fenchelConjugate (innerₗ H) (VariationalAnalysis.charIndicator C)) zBar =
        {x ∈ C | ∀ y ∈ C, ⟪zBar, y - x⟫_ℝ ≤ 0} := by
    rw [VariationalAnalysis.fenchelConjugate_charIndicator,
      subdifferential_supportFun_eq_inv_normalCone hC.convex hC.isClosed]
    ext x
    rw [SetValuedMap.inv_def]
    exact Optimization.mem_normalCone_iff
  have hx_face : xBar ∈ TauCeti.subdifferential (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) (VariationalAnalysis.charIndicator C)) zBar := by
    rw [hconj]
    exact Optimization.mem_normalCone_iff.mp hzN
  rw [effectiveSubspace_eq_span_sub_of_mem hx_face]
  set F : Set H :=
    TauCeti.subdifferential (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) (VariationalAnalysis.charIndicator C)) zBar
  set K : Set H := VariationalAnalysis.polyhedralCriticalCone C xBar zBar
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨y, hyF, rfl⟩
    have hy_norm : y ∈ C ∧ ∀ w ∈ C, ⟪zBar, w - y⟫_ℝ ≤ 0 := by
      rwa [hconj] at hyF
    have htan : y - xBar ∈ posTangentConeAt C xBar := by
      have hrad : y - xBar ∈ Optimization.radialCone C xBar :=
        Optimization.sub_mem_radialCone hxC hy_norm.1
      have hbou := Optimization.radialCone_subset_bouligandTangentCone hC.convex hxC hrad
      rwa [Optimization.mem_bouligandTangentCone_iff] at hbou
    have horth : ⟪zBar, y - xBar⟫_ℝ = 0 := by
      have h1 : ⟪zBar, y - xBar⟫_ℝ ≤ 0 := (Optimization.mem_normalCone_iff.mp hzN).2 y hy_norm.1
      have h2 : ⟪zBar, xBar - y⟫_ℝ ≤ 0 := hy_norm.2 xBar hxC
      rw [show xBar - y = -(y - xBar) by abel, inner_neg_right] at h2
      linarith
    exact Submodule.subset_span
      (VariationalAnalysis.mem_polyhedralCriticalCone_iff.mpr ⟨htan, horth⟩)
  · rw [Submodule.span_le]
    intro d hdK
    obtain ⟨hdtan, hdorth⟩ := VariationalAnalysis.mem_polyhedralCriticalCone_iff.mp hdK
    obtain ⟨m, a, b, hCeq⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp hC
    subst hCeq
    rw [VariationalAnalysis.posTangentConeAt_halfspaceInter a b hxC] at hdtan
    have h_exists_t : ∃ t : ℝ, 0 < t ∧ xBar + t • d ∈ {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} := by
      classical
      let J : Finset (Fin m) := Finset.univ.filter fun i ↦ ⟪a i, xBar⟫_ℝ < b i
      let r : ℝ := if hJ : J.Nonempty then J.inf' hJ (fun i ↦ b i - ⟪a i, xBar⟫_ℝ) else 1
      have hr_pos : 0 < r := by
        dsimp only [r]
        split_ifs with hJ
        · rw [Finset.lt_inf'_iff]
          intro i hi
          exact sub_pos.mpr (Finset.mem_filter.mp hi).2
        · exact zero_lt_one
      let M : ℝ := 1 + ∑ i : Fin m, ‖a i‖ * ‖d‖
      have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
      refine ⟨r / M, div_pos hr_pos hM_pos, fun i ↦ ?_⟩
      rw [inner_add_right, real_inner_smul_right]
      rcases (hxC i).eq_or_lt with heq | hlt
      · have hle : ⟪a i, d⟫_ℝ ≤ 0 := hdtan i heq
        have hmul : (r / M) * ⟪a i, d⟫_ℝ ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (div_pos hr_pos hM_pos).le hle
        linarith
      · have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩
        have hr_le : r ≤ b i - ⟪a i, xBar⟫_ℝ := by
          dsimp only [r]
          split_ifs with hJ
          · exact Finset.inf'_le (fun k ↦ b k - ⟪a k, xBar⟫_ℝ) hiJ
          · exact (hJ ⟨i, hiJ⟩).elim
        have hinner_le : ⟪a i, d⟫_ℝ ≤ M := by
          have hcs : ⟪a i, d⟫_ℝ ≤ ‖a i‖ * ‖d‖ := real_inner_le_norm (a i) d
          have hsum : ‖a i‖ * ‖d‖ ≤ ∑ k : Fin m, ‖a k‖ * ‖d‖ :=
            Finset.single_le_sum (f := fun k : Fin m ↦ ‖a k‖ * ‖d‖)
              (fun k _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Finset.mem_univ i)
          linarith [hcs, hsum]
        have hmul : (r / M) * ⟪a i, d⟫_ℝ ≤ r := by
          calc
            (r / M) * ⟪a i, d⟫_ℝ ≤ (r / M) * M :=
              mul_le_mul_of_nonneg_left hinner_le (div_pos hr_pos hM_pos).le
            _ = r := div_mul_cancel₀ r hM_pos.ne'
        linarith
    obtain ⟨t, ht_pos, hxt_mem⟩ := h_exists_t
    have hxt_F : xBar + t • d ∈ F := by
      rw [hconj]
      refine ⟨hxt_mem, fun w hw ↦ ?_⟩
      have hsub : w - (xBar + t • d) = (w - xBar) - t • d := by abel
      rw [hsub, inner_sub_right, inner_smul_right, hdorth, mul_zero, sub_zero]
      exact (Optimization.mem_normalCone_iff.mp hzN).2 w hw
    have htd_mem : t • d ∈ Submodule.span ℝ ((fun y ↦ y - xBar) '' F) := by
      refine Submodule.subset_span ⟨xBar + t • d, hxt_F, ?_⟩
      simp
    have hd_mem := (Submodule.span ℝ ((fun y ↦ y - xBar) '' F)).smul_mem t⁻¹ htd_mem
    rwa [inv_smul_smul₀ ht_pos.ne'] at hd_mem

/-- **Proposition 3.6, limiting normal cone inclusion (indicator case)**: for a convex polyhedron
`C` and `zBar ∈ ∂δ_C(xBar)` with `L = effectiveSubspace (charIndicator C) zBar`,
`prodSubmoduleL2 Lᗮ L` is contained in the limiting normal cone to `gph ∂δ_C` at `(xBar, zBar)`. -/
theorem prop_compare_charIndicator_limitingNormalCone {C : Set H}
    (hC : TauCeti.IsConvexPolyhedron C) {xBar zBar : H}
    (hzBar : zBar ∈ TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator C) xBar) :
    let L := effectiveSubspace (VariationalAnalysis.charIndicator C) zBar
    (VariationalAnalysis.prodSubmoduleL2 Lᗮ L : Set (WithLp 2 (H × H))) ⊆
      VariationalAnalysis.innerLimitingNormalCone
        (WithLp.ofLp ⁻¹'
          SetValuedMap.graph (TauCeti.subdifferential (innerₗ H)
            (VariationalAnalysis.charIndicator C)))
        (WithLp.toLp 2 (xBar, zBar)) := by
  intro L
  have hzN : zBar ∈ Optimization.normalCone C xBar := by
    rwa [← subdifferential_charIndicator_eq_normalCone_fun]
  have hL : L = Submodule.span ℝ
      ((posTangentConeAt C xBar ∩ {d : H | ⟪zBar, d⟫_ℝ = 0}) ∩ {d : H | ⟪(0 : H), d⟫_ℝ = 0}) := by
    have h0 : {d : H | ⟪(0 : H), d⟫_ℝ = 0} = Set.univ := by
      ext d; simp
    rw [h0, Set.inter_univ, ← VariationalAnalysis.polyhedralCriticalCone_def]
    exact effectiveSubspace_charIndicator_eq_span_criticalCone hC hzBar
  rw [subdifferential_charIndicator_eq_normalCone_fun, hL]
  exact VariationalAnalysis.prodSubmoduleL2_orthogonal_subset_innerLimitingNormalCone_normalCone
    hC hzN (Optimization.zero_mem_polarCone _)

/-- **Proposition 3.6, SC derivative inclusion (indicator case)**: for a convex polyhedron `C` and
`zBar ∈ ∂δ_C(xBar)` with `L = effectiveSubspace (charIndicator C) zBar`,
`prodSubmoduleL2 L Lᗮ` belongs to `scDerivative (∂δ_C) xBar zBar`. -/
theorem prop_compare_charIndicator_scDerivative {C : Set H}
    (hC : TauCeti.IsConvexPolyhedron C) {xBar zBar : H}
    (hzBar : zBar ∈ TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator C) xBar) :
    let L := effectiveSubspace (VariationalAnalysis.charIndicator C) zBar
    VariationalAnalysis.prodSubmoduleL2 L Lᗮ ∈
      VariationalAnalysis.scDerivative
        (TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.charIndicator C)) xBar zBar := by
  intro L
  have hzN : zBar ∈ Optimization.normalCone C xBar := by
    rwa [← subdifferential_charIndicator_eq_normalCone_fun]
  have hL : L = Submodule.span ℝ
      ((posTangentConeAt C xBar ∩ {d : H | ⟪zBar, d⟫_ℝ = 0}) ∩ {d : H | ⟪(0 : H), d⟫_ℝ = 0}) := by
    have h0 : {d : H | ⟪(0 : H), d⟫_ℝ = 0} = Set.univ := by
      ext d; simp
    rw [h0, Set.inter_univ, ← VariationalAnalysis.polyhedralCriticalCone_def]
    exact effectiveSubspace_charIndicator_eq_span_criticalCone hC hzBar
  rw [subdifferential_charIndicator_eq_normalCone_fun, hL]
  exact VariationalAnalysis.prodSubmoduleL2_mem_scDerivative_normalCone
    hC hzN (Optimization.zero_mem_polarCone _)

/-- **Effective subspace of a polyhedral support function**: for a convex polyhedron `C` and
`zBar ∈ ∂σ_C(xBar)`, the effective subspace `effectiveSubspace (supportFun (innerₗ H) C) zBar`
equals `Submodule.span ℝ (Optimization.normalCone C zBar)`. -/
theorem effectiveSubspace_supportFun_eq_span_normalCone {C : Set H}
    (hC : TauCeti.IsConvexPolyhedron C) {xBar zBar : H}
    (hzBar : zBar ∈ TauCeti.subdifferential (innerₗ H)
      (VariationalAnalysis.supportFun (innerₗ H) C) xBar) :
    effectiveSubspace (VariationalAnalysis.supportFun (innerₗ H) C) zBar =
      Submodule.span ℝ (Optimization.normalCone C zBar) := by
  have hxN : xBar ∈ Optimization.normalCone C zBar := by
    rw [subdifferential_supportFun_eq_inv_normalCone hC.convex hC.isClosed,
      SetValuedMap.inv_def] at hzBar
    exact hzBar
  have hzC : zBar ∈ C := (Optimization.mem_normalCone_iff.mp hxN).1
  rw [effectiveSubspace_def,
    VariationalAnalysis.fenchelConjugate_innerₗ_supportFun_eq_charIndicator hC.convex hC.isClosed,
    subdifferential_charIndicator_eq_normalCone_fun]
  exact vectorSpan_eq_span_of_zero_mem (Optimization.zero_mem_normalCone hzC)

private lemma exists_exposed_face_eq_orthogonal_normalCone {C : Set H}
    (hC : TauCeti.IsConvexPolyhedron C) {xBar zBar : H}
    (hxN : xBar ∈ Optimization.normalCone C zBar) :
    ∃ u : H,
      u ∈ Optimization.polarCone (posTangentConeAt C zBar ∩ {d : H | ⟪xBar, d⟫_ℝ = 0}) ∧
      Submodule.span ℝ
          ((posTangentConeAt C zBar ∩ {d : H | ⟪xBar, d⟫_ℝ = 0}) ∩ {d : H | ⟪u, d⟫_ℝ = 0}) =
        (Submodule.span ℝ (Optimization.normalCone C zBar))ᗮ := by
  classical
  obtain ⟨m, a, b, hCeq⟩ := TauCeti.isConvexPolyhedron_iff_exists_inner_le.mp hC
  subst hCeq
  have hzC : zBar ∈ {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} :=
    (Optimization.mem_normalCone_iff.mp hxN).1
  obtain ⟨c, hc0, hc_inact, hxBar_eq⟩ :=
    TauCeti.mem_active_cone_of_forall_inner_le_zero a b hzC
      (Optimization.mem_normalCone_iff.mp hxN).2
  let I : Finset (Fin m) := Finset.univ.filter fun i ↦ ⟪a i, zBar⟫_ℝ = b i
  let J : Finset (Fin m) := I.filter fun i ↦ 0 < c i
  let u : H := ∑ i ∈ I \ J, a i
  have hspan_N :
      Submodule.span ℝ (Optimization.normalCone {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} zBar) =
        Submodule.span ℝ (a '' (I : Set (Fin m))) := by
    rw [VariationalAnalysis.normalCone_halfspaceInter_eq_hull a b hzC]
    have hAeq : {v : H | ∃ i : Fin m, ⟪a i, zBar⟫_ℝ = b i ∧ v = a i} = a '' (I : Set (Fin m)) := by
      ext v
      simp [I, eq_comm]
    rw [hAeq]
    apply le_antisymm
    · rw [Submodule.span_le]
      intro v hv
      have hle : PointedCone.hull ℝ (a '' (I : Set (Fin m))) ≤
          (Submodule.span ℝ (a '' (I : Set (Fin m)))).restrictScalars (Nonneg ℝ) := by
        rw [PointedCone.hull, Submodule.span_le]
        intro w hw
        exact Submodule.subset_span hw
      exact hle hv
    · exact Submodule.span_mono PointedCone.subset_hull
  have hK_char :
      ∀ d : H, d ∈ posTangentConeAt {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} zBar ∩
          {d : H | ⟪xBar, d⟫_ℝ = 0} ↔
        (∀ i ∈ J, ⟪a i, d⟫_ℝ = 0) ∧ (∀ i ∈ I \ J, ⟪a i, d⟫_ℝ ≤ 0) := by
    intro d
    rw [Set.mem_inter_iff, VariationalAnalysis.posTangentConeAt_halfspaceInter a b hzC]
    have hx_sum : ⟪xBar, d⟫_ℝ = ∑ i ∈ J, c i * ⟪a i, d⟫_ℝ := by
      rw [hxBar_eq, sum_inner]
      have hsub : J ⊆ Finset.univ := Finset.subset_univ J
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_smul_left]
      · intro i _ hiJ
        have hc_zero : c i = 0 := by
          rcases (hzC i).eq_or_lt with heq | hlt
          · have hiI : i ∈ I := by simp [I, heq]
            have hnotpos : ¬ 0 < c i := fun hpos ↦ hiJ (Finset.mem_filter.mpr ⟨hiI, hpos⟩)
            exact le_antisymm (not_lt.mp hnotpos) (hc0 i)
          · exact hc_inact i hlt
        simp [hc_zero]
    constructor
    · rintro ⟨htan, horth⟩
      have htanI : ∀ i ∈ I, ⟪a i, d⟫_ℝ ≤ 0 := fun i hi ↦
        htan i (Finset.mem_filter.mp hi).2
      have hJ0 : ∀ i ∈ J, ⟪a i, d⟫_ℝ = 0 := by
        intro i hiJ
        have hsum0 : ∑ k ∈ J, (-(c k * ⟪a k, d⟫_ℝ)) = 0 := by
          rw [Finset.sum_neg_distrib, ← hx_sum, horth, neg_zero]
        have hnn : ∀ k ∈ J, 0 ≤ -(c k * ⟪a k, d⟫_ℝ) := fun k hk ↦ by
          have hkI : k ∈ I := (Finset.mem_filter.mp hk).1
          have hck : 0 < c k := (Finset.mem_filter.mp hk).2
          exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hck.le (htanI k hkI))
        have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i hiJ
        have hci : 0 < c i := (Finset.mem_filter.mp hiJ).2
        have hmul0 : c i * ⟪a i, d⟫_ℝ = 0 := neg_eq_zero.mp hzero
        exact (mul_eq_zero.mp hmul0).resolve_left hci.ne'
      exact ⟨hJ0, fun i hi ↦ htanI i (Finset.mem_sdiff.mp hi).1⟩
    · rintro ⟨hJ0, hIJle⟩
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · have hiI : i ∈ I := by simp [I, hi]
        by_cases hiJ : i ∈ J
        · exact (hJ0 i hiJ).le
        · exact hIJle i (Finset.mem_sdiff.mpr ⟨hiI, hiJ⟩)
      · change ⟪xBar, d⟫_ℝ = 0
        rw [hx_sum]
        exact Finset.sum_eq_zero fun i hi ↦ by rw [hJ0 i hi, mul_zero]
  have hu_polar : u ∈ Optimization.polarCone
      (posTangentConeAt {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} zBar ∩ {d : H | ⟪xBar, d⟫_ℝ = 0}) := by
    rw [Optimization.mem_polarCone_iff]
    intro d hd
    have hIJle := (hK_char d).mp hd |>.2
    rw [sum_inner]
    exact Finset.sum_nonpos fun i hi ↦ hIJle i hi
  have hface_eq :
      (posTangentConeAt {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} zBar ∩ {d : H | ⟪xBar, d⟫_ℝ = 0}) ∩
          {d : H | ⟪u, d⟫_ℝ = 0} =
        ((Submodule.span ℝ (Optimization.normalCone {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i} zBar))ᗮ :
          Set H) := by
    rw [hspan_N]
    ext d
    rw [Set.mem_inter_iff, hK_char d, Set.mem_ofPred_eq, SetLike.mem_coe,
      Submodule.mem_orthogonal]
    constructor
    · rintro ⟨⟨hJ0, hIJle⟩, hu0⟩ w hw
      have hIJ0 : ∀ i ∈ I \ J, ⟪a i, d⟫_ℝ = 0 := by
        intro i hi
        have hsum0 : ∑ k ∈ I \ J, (-⟪a k, d⟫_ℝ) = 0 := by
          rw [Finset.sum_neg_distrib, ← sum_inner, hu0, neg_zero]
        have hnn : ∀ k ∈ I \ J, 0 ≤ -⟪a k, d⟫_ℝ := fun k hk ↦ neg_nonneg.mpr (hIJle k hk)
        exact neg_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i hi)
      have hI0 : ∀ i ∈ I, ⟪a i, d⟫_ℝ = 0 := fun i hiI ↦ by
        by_cases hiJ : i ∈ J
        · exact hJ0 i hiJ
        · exact hIJ0 i (Finset.mem_sdiff.mpr ⟨hiI, hiJ⟩)
      have hle : Submodule.span ℝ (a '' (I : Set (Fin m))) ≤ (Submodule.span ℝ {d})ᗮ := by
        rw [Submodule.span_le]
        rintro _ ⟨i, hiI, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
        exact hI0 i hiI
      have hd_orth : w ∈ (Submodule.span ℝ {d})ᗮ := hle hw
      exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mp hd_orth
    · intro horth
      have hI0 : ∀ i ∈ I, ⟪a i, d⟫_ℝ = 0 := fun i hiI ↦
        horth (a i) (Submodule.subset_span ⟨i, hiI, rfl⟩)
      refine ⟨⟨fun i hiJ ↦ hI0 i (Finset.mem_filter.mp hiJ).1,
        fun i hi ↦ (hI0 i (Finset.mem_sdiff.mp hi).1).le⟩, ?_⟩
      rw [sum_inner]
      exact Finset.sum_eq_zero fun i hi ↦ hI0 i (Finset.mem_sdiff.mp hi).1
  refine ⟨u, hu_polar, ?_⟩
  rw [hface_eq, Submodule.span_eq]

/-- **Proposition 3.6, limiting normal cone inclusion (support case)**: for a convex polyhedron `C`
and `zBar ∈ ∂σ_C(xBar)` with `L = effectiveSubspace (supportFun (innerₗ H) C) zBar`,
`prodSubmoduleL2 Lᗮ L` is contained in the limiting normal cone to `gph ∂σ_C` at `(xBar, zBar)`. -/
theorem prop_compare_supportFun_limitingNormalCone {C : Set H}
    (hC : TauCeti.IsConvexPolyhedron C) {xBar zBar : H}
    (hzBar : zBar ∈ TauCeti.subdifferential (innerₗ H)
      (VariationalAnalysis.supportFun (innerₗ H) C) xBar) :
    let L := effectiveSubspace (VariationalAnalysis.supportFun (innerₗ H) C) zBar
    (VariationalAnalysis.prodSubmoduleL2 Lᗮ L : Set (WithLp 2 (H × H))) ⊆
      VariationalAnalysis.innerLimitingNormalCone
        (WithLp.ofLp ⁻¹'
          SetValuedMap.graph (TauCeti.subdifferential (innerₗ H)
            (VariationalAnalysis.supportFun (innerₗ H) C)))
        (WithLp.toLp 2 (xBar, zBar)) := by
  intro L
  have hxN : xBar ∈ Optimization.normalCone C zBar := by
    rw [subdifferential_supportFun_eq_inv_normalCone hC.convex hC.isClosed,
      SetValuedMap.inv_def] at hzBar
    exact hzBar
  obtain ⟨u, hu_polar, hface_span⟩ := exists_exposed_face_eq_orthogonal_normalCone hC hxN
  have hL : L = Submodule.span ℝ (Optimization.normalCone C zBar) :=
    effectiveSubspace_supportFun_eq_span_normalCone hC hzBar
  have hdual :=
    VariationalAnalysis.prodSubmoduleL2_orthogonal_subset_innerLimitingNormalCone_normalCone
      hC hxN hu_polar
  rw [hface_span, ← hL, Submodule.orthogonal_orthogonal] at hdual
  intro p hp
  have hp_mem : p.fst ∈ Lᗮ ∧ p.snd ∈ L :=
    (VariationalAnalysis.mem_prodSubmoduleL2_iff).mp hp
  have hp_swap : WithLp.toLp 2 (p.snd, p.fst) ∈ VariationalAnalysis.prodSubmoduleL2 L Lᗮ :=
    (VariationalAnalysis.mem_prodSubmoduleL2_iff).mpr ⟨hp_mem.2, hp_mem.1⟩
  have hdual_mem := hdual hp_swap
  have hp_eq : p = WithLp.toLp 2 (p.fst, p.snd) := rfl
  rw [hp_eq, subdifferential_supportFun_eq_inv_normalCone hC.convex hC.isClosed,
    VariationalAnalysis.mem_innerLimitingNormalCone_graph_inv_iff]
  exact hdual_mem

/-- **Proposition 3.6, SC derivative inclusion (support case)**: for a convex polyhedron `C` and
`zBar ∈ ∂σ_C(xBar)` with `L = effectiveSubspace (supportFun (innerₗ H) C) zBar`,
`prodSubmoduleL2 L Lᗮ` belongs to `scDerivative (∂σ_C) xBar zBar`. -/
theorem prop_compare_supportFun_scDerivative {C : Set H}
    (hC : TauCeti.IsConvexPolyhedron C) {xBar zBar : H}
    (hzBar : zBar ∈ TauCeti.subdifferential (innerₗ H)
      (VariationalAnalysis.supportFun (innerₗ H) C) xBar) :
    let L := effectiveSubspace (VariationalAnalysis.supportFun (innerₗ H) C) zBar
    VariationalAnalysis.prodSubmoduleL2 L Lᗮ ∈
      VariationalAnalysis.scDerivative
        (TauCeti.subdifferential (innerₗ H) (VariationalAnalysis.supportFun (innerₗ H) C))
        xBar zBar := by
  intro L
  have hxN : xBar ∈ Optimization.normalCone C zBar := by
    rw [subdifferential_supportFun_eq_inv_normalCone hC.convex hC.isClosed,
      SetValuedMap.inv_def] at hzBar
    exact hzBar
  obtain ⟨u, hu_polar, hface_span⟩ := exists_exposed_face_eq_orthogonal_normalCone hC hxN
  have hL : L = Submodule.span ℝ (Optimization.normalCone C zBar) :=
    effectiveSubspace_supportFun_eq_span_normalCone hC hzBar
  have hdual := VariationalAnalysis.prodSubmoduleL2_mem_scDerivative_normalCone hC hxN hu_polar
  rw [hface_span, ← hL, Submodule.orthogonal_orthogonal] at hdual
  rw [subdifferential_supportFun_eq_inv_normalCone hC.convex hC.isClosed,
    VariationalAnalysis.mem_scDerivative_inv_iff,
    VariationalAnalysis.swapSubmoduleL2_prodSubmoduleL2]
  exact hdual

/-- **Proposition 3.6 (combined statement)**: if `C` is a convex polyhedron in a finite-dimensional
real inner product space `H`, `g` is either the indicator function `charIndicator C` or the
support function `supportFun (innerₗ H) C`, `zBar ∈ ∂g(xBar)`, and `L = effectiveSubspace g zBar`,
then `prodSubmoduleL2 Lᗮ L ⊆ N_{gph ∂g}(xBar, zBar)` and
`prodSubmoduleL2 L Lᗮ ∈ scDerivative (∂g) xBar zBar`. -/
theorem prop_compare {C : Set H} (hC : TauCeti.IsConvexPolyhedron C) {g : H → EReal}
    (hg : g = VariationalAnalysis.charIndicator C ∨ g = VariationalAnalysis.supportFun (innerₗ H) C)
    {xBar zBar : H} (hzBar : zBar ∈ TauCeti.subdifferential (innerₗ H) g xBar) :
    let L := effectiveSubspace g zBar
    (VariationalAnalysis.prodSubmoduleL2 Lᗮ L : Set (WithLp 2 (H × H))) ⊆
        VariationalAnalysis.innerLimitingNormalCone
          (WithLp.ofLp ⁻¹' SetValuedMap.graph (TauCeti.subdifferential (innerₗ H) g))
          (WithLp.toLp 2 (xBar, zBar)) ∧
      VariationalAnalysis.prodSubmoduleL2 L Lᗮ ∈
        VariationalAnalysis.scDerivative (TauCeti.subdifferential (innerₗ H) g) xBar zBar := by
  rcases hg with rfl | rfl
  · exact ⟨prop_compare_charIndicator_limitingNormalCone hC hzBar,
      prop_compare_charIndicator_scDerivative hC hzBar⟩
  · exact ⟨prop_compare_supportFun_limitingNormalCone hC hzBar,
      prop_compare_supportFun_scDerivative hC hzBar⟩

end PropCompare

/-! ### 3. SCD Newton Direction and Corollary 3.7 -/

section CoroCompare

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Predicate stating that `s` is an SCD (Subspace Containing Derivative) Newton direction at
`(y, z)` for `min_x f(x) + g(x)` (Gfrerer 2025, Algorithm 4.2): there exists an SC derivative
subspace `S ∈ scDerivative (∂g) y z` such that `(s, -(∇²f(y) s + z + ∇f(y))) ∈ S`. -/
def IsScdNewtonDir (f : H → ℝ) (g : H → EReal) (y z s : H) : Prop :=
  ∃ S ∈ VariationalAnalysis.scDerivative (TauCeti.subdifferential (innerₗ H) g) y z,
    WithLp.toLp 2 (s, -(hessianOp f y s + z + gradient f y)) ∈ S

/-- Definitional unfolding of `IsScdNewtonDir`. -/
theorem isScdNewtonDir_def (f : H → ℝ) (g : H → EReal) (y z s : H) :
    IsScdNewtonDir f g y z s =
      (∃ S ∈ VariationalAnalysis.scDerivative (TauCeti.subdifferential (innerₗ H) g) y z,
        WithLp.toLp 2 (s, -(hessianOp f y s + z + gradient f y)) ∈ S) := by
  rw [IsScdNewtonDir]

/-- Equivalence characterization of `IsScdNewtonDir`. -/
@[simp]
theorem isScdNewtonDir_iff {f : H → ℝ} {g : H → EReal} {y z s : H} :
    IsScdNewtonDir f g y z s ↔
      ∃ S ∈ VariationalAnalysis.scDerivative (TauCeti.subdifferential (innerₗ H) g) y z,
        WithLp.toLp 2 (s, -(hessianOp f y s + z + gradient f y)) ∈ S :=
  Iff.rfl

/-- **Corollary 3.7 (Newton direction level)**: when `C` is a convex polyhedron, `g` is either
`charIndicator C` or `supportFun (innerₗ H) C`, `f` is convex and `C²` at `y`, and `z ∈ ∂g(y)`,
every effective-subspace Newton direction `d` is simultaneously a coderivative Newton direction
(`IsCoderivativeNewtonDir f g y z d`) and yields an SCD Newton direction `-d`
(`IsScdNewtonDir f g y z (-d)`). -/
theorem coro_compare_dir {C : Set H} (hC : TauCeti.IsConvexPolyhedron C) {f : H → ℝ}
    {g : H → EReal}
    (hg : g = VariationalAnalysis.charIndicator C ∨ g = VariationalAnalysis.supportFun (innerₗ H) C)
    {y z d : H} (hf_conv : ConvexOn ℝ Set.univ f) (hf : ContDiffAt ℝ 2 f y)
    (hz : z ∈ TauCeti.subdifferential (innerₗ H) g y)
    (hd : IsEffectiveSubspaceNewtonDir f g y z d) :
    IsCoderivativeNewtonDir f g y z d ∧ IsScdNewtonDir f g y z (-d) := by
  have hpsd : ∀ w ∈ effectiveSubspace g z, 0 ≤ ⟪hessianOp f y w, w⟫_ℝ := fun w _ ↦
    inner_hessianOp_nonneg hf_conv hf w
  obtain ⟨hdL, hresL⟩ := (isEffectiveSubspaceNewtonDir_iff_linearSystem hf hpsd).mp hd
  obtain ⟨hLinN, hSCD⟩ := prop_compare hC hg hz
  have hconv_g : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} := by
    rcases hg with rfl | rfl
    · exact VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr hC.convex
    · exact VariationalAnalysis.convex_epigraph_supportFun (innerₗ H) C
  constructor
  · rw [isCoderivativeNewtonDir_iff]
    refine mem_innerSecondOrderSubdiff_of_mem_innerLimitingNormalCone hconv_g ?_
    refine hLinN ?_
    exact (VariationalAnalysis.mem_prodSubmoduleL2_iff).mpr
      ⟨hresL, (effectiveSubspace g z).neg_mem hdL⟩
  · refine ⟨VariationalAnalysis.prodSubmoduleL2 (effectiveSubspace g z)
      (effectiveSubspace g z)ᗮ, hSCD, ?_⟩
    rw [VariationalAnalysis.mem_prodSubmoduleL2_iff]
    refine ⟨(effectiveSubspace g z).neg_mem hdL, ?_⟩
    change -(hessianOp f y (-d) + z + gradient f y) ∈ (effectiveSubspace g z)ᗮ
    rw [map_neg]
    exact (effectiveSubspace g z)ᗮ.neg_mem hresL

/-- **Corollary 3.7 (ISTA-Newton sequence level)**: along any ISTA-Newton sequence
`IsIstaNewtonSeq f g α x` with step size `0 < α`, convex `C²` objective `f`, and polyhedral
indicator or support regularizer `g` for a nonempty convex polyhedron `C`, at every iteration `k`
the Newton step `d_k = y_k - x_{k+1}` from
`(y_k, z_k) = (istaPrimal f g α (x k), istaDual f g α (x k))` is both a coderivative Newton
direction and (up to sign) an SCD Newton direction. -/
theorem coro_compare_ista {C : Set H} (hC : TauCeti.IsConvexPolyhedron C) (hCne : C.Nonempty)
    {f : H → ℝ} {g : H → EReal}
    (hg : g = VariationalAnalysis.charIndicator C ∨ g = VariationalAnalysis.supportFun (innerₗ H) C)
    {α : ℝ≥0} {x : ℕ → H} (hf_conv : ConvexOn ℝ Set.univ f) (hf : ContDiff ℝ 2 f)
    (hα : 0 < α) (hx : IsIstaNewtonSeq f g α x) (k : ℕ) :
    let y := istaPrimal f g α (x k)
    let z := istaDual f g α (x k)
    let d := y - x (k + 1)
    IsCoderivativeNewtonDir f g y z d ∧ IsScdNewtonDir f g y z (-d) := by
  intro y z d
  have hprop_g : TauCeti.IsProper g := by
    rcases hg with rfl | rfl
    · exact (VariationalAnalysis.isPolyhedralConvexFun_charIndicator hC hCne).isProper
    · exact isProper_supportFun_of_nonempty hCne
  have hconv_g : Convex ℝ {p : H × ℝ | g p.1 ≤ (p.2 : EReal)} := by
    rcases hg with rfl | rfl
    · exact VariationalAnalysis.convex_epigraph_charIndicator_iff.mpr hC.convex
    · exact VariationalAnalysis.convex_epigraph_supportFun (innerₗ H) C
  have hlsc_g : LowerSemicontinuous g := by
    rcases hg with rfl | rfl
    · exact VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr hC.isClosed
    · exact lowerSemicontinuous_supportFun C
  have hz : z ∈ TauCeti.subdifferential (innerₗ H) g y :=
    istaDual_mem_subdifferential hprop_g hconv_g hlsc_g hα (x k)
  obtain ⟨d', hd', hx_next⟩ := isEffectiveSubspaceNewtonStep_iff.mp ((isIstaNewtonSeq_iff.mp hx) k)
  have hd_eq : d = d' := by
    change y - x (k + 1) = d'
    rw [hx_next]
    abel
  rw [hd_eq]
  exact coro_compare_dir hC hg hf_conv (hf.contDiffAt) hz hd'

end CoroCompare

/-! ### 4. Concrete Non-Degenerate Witnesses -/

section ConcreteWitnesses

private lemma gradient_half_sq_sub (c x : ℝ) :
    gradient (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 - c * t) x = x - c := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 - c * t) (x - c) x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      have hmul := (hasDerivAt_id' x).mul (hasDerivAt_id' x)
      convert hmul using 1
      · funext t; simp [sq]
      · ring
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) ((1 / 2 : ℝ) * (2 * x)) x :=
      hsq.const_mul (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ c * t) (c * 1) x := (hasDerivAt_id' x).const_mul c
    convert h1.sub h2 using 1
    ring
  exact hderiv.hasGradientAt.gradient

private lemma hessianOp_half_sq_sub (c x d : ℝ) :
    hessianOp (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 - c * t) x d = d := by
  rw [hessianOp_def]
  have hgrad : gradient (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 - c * t) = fun t : ℝ ↦ t - c :=
    funext (gradient_half_sq_sub c)
  rw [hgrad, ((hasDerivAt_id' x).sub_const c).hasFDerivAt.fderiv]
  simp

private lemma convexOn_half_sq_sub (c : ℝ) :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 - c * t) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsq : 0 ≤ a * b * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  have hid :
      a * ((1 / 2 : ℝ) * x ^ 2 - c * x) + b * ((1 / 2 : ℝ) * y ^ 2 - c * y) -
        ((1 / 2 : ℝ) * (a * x + b * y) ^ 2 - c * (a * x + b * y)) =
        (1 / 2 : ℝ) * (a * b * (x - y) ^ 2) +
          (1 / 2 : ℝ) * (1 - (a + b)) * (a * x ^ 2 + b * y ^ 2) := by
    ring
  rw [hab, sub_self, mul_zero, zero_mul, add_zero] at hid
  linarith

private lemma contDiffAt_half_sq_sub (c x : ℝ) :
    ContDiffAt ℝ 2 (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2 - c * t) x :=
  ((contDiffAt_const.mul (contDiffAt_id.pow 2)).sub (contDiffAt_const.mul contDiffAt_id))

/-- **Concrete witness (indicator case)**: for `C = Set.Icc (-1 : ℝ) 1`, `g = charIndicator C`,
`f(t) = (1 / 2) * t ^ 2 - 2 * t`, at `(y, z) = (1, 1) ∈ gph ∂g`, the effective subspace is `⊥`,
the unique effective-subspace Newton direction is `d = 0`, and both Proposition 3.6 and
Corollary 3.7 hold simultaneously. -/
theorem witness_compare_charIndicator_Icc :
    let C : Set ℝ := Set.Icc (-1 : ℝ) 1
    let g : ℝ → EReal := VariationalAnalysis.charIndicator C
    let f : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2 - 2 * t
    let L := effectiveSubspace g 1
    (VariationalAnalysis.prodSubmoduleL2 Lᗮ L : Set (WithLp 2 (ℝ × ℝ))) ⊆
        VariationalAnalysis.innerLimitingNormalCone
          (WithLp.ofLp ⁻¹' SetValuedMap.graph (TauCeti.subdifferential (innerₗ ℝ) g))
          (WithLp.toLp 2 (1, 1)) ∧
      VariationalAnalysis.prodSubmoduleL2 L Lᗮ ∈
        VariationalAnalysis.scDerivative (TauCeti.subdifferential (innerₗ ℝ) g) 1 1 ∧
      IsEffectiveSubspaceNewtonDir f g 1 1 0 ∧
      IsCoderivativeNewtonDir f g 1 1 0 ∧
      IsScdNewtonDir f g 1 1 0 := by
  intro C g f L
  have hC : TauCeti.IsConvexPolyhedron C := TauCeti.isConvexPolyhedron_Icc (-1) 1
  have h1C : (1 : ℝ) ∈ C := by
    change (-1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1
    norm_num
  have hz : (1 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) g 1 := by
    rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff]
    refine ⟨h1C, fun w hw ↦ ?_⟩
    rw [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
    linarith [hw.2]
  have hprop := prop_compare hC (Or.inl rfl) hz
  have hL : L = ⊥ := by
    have hconj : TauCeti.subdifferential (innerₗ ℝ) (TauCeti.fenchelConjugate (innerₗ ℝ) g) 1 =
        {1} := by
      rw [VariationalAnalysis.fenchelConjugate_charIndicator,
        subdifferential_supportFun_eq_inv_normalCone hC.convex hC.isClosed]
      ext w
      rw [SetValuedMap.inv_def, Set.mem_singleton_iff]
      change (1 : ℝ) ∈ Optimization.normalCone C w ↔ w = 1
      rw [Optimization.mem_normalCone_iff]
      constructor
      · rintro ⟨hwC, hle⟩
        have h1 := hle 1 h1C
        rw [RCLike.inner_apply, conj_trivial] at h1
        linarith [hwC.2]
      · rintro rfl
        refine ⟨h1C, fun u hu ↦ ?_⟩
        rw [RCLike.inner_apply, conj_trivial]
        linarith [hu.2]
    rw [show L = effectiveSubspace g 1 from rfl, effectiveSubspace_def, hconj, vectorSpan_singleton]
  have hd : IsEffectiveSubspaceNewtonDir f g 1 1 0 := by
    have hpsd : ∀ w ∈ effectiveSubspace g 1, 0 ≤ ⟪hessianOp f 1 w, w⟫_ℝ := fun w _ ↦
      inner_hessianOp_nonneg (convexOn_half_sq_sub 2) (contDiffAt_half_sq_sub 2 1) w
    rw [isEffectiveSubspaceNewtonDir_iff_linearSystem (contDiffAt_half_sq_sub 2 1) hpsd]
    refine ⟨Submodule.zero_mem _, ?_⟩
    change -(hessianOp f 1 0) + 1 + gradient f 1 ∈ Lᗮ
    rw [hL, Submodule.bot_orthogonal_eq_top]
    trivial
  have hcoro := coro_compare_dir hC (Or.inl rfl)
    (convexOn_half_sq_sub 2) (contDiffAt_half_sq_sub 2 1) hz hd
  have hscd : IsScdNewtonDir f g 1 1 0 := by
    have h := hcoro.2
    rwa [neg_zero] at h
  exact ⟨hprop.1, hprop.2, hd, hcoro.1, hscd⟩

/-- **Concrete witness (support case with nonzero Newton direction)**: for `C = Set.Icc (-1 : ℝ) 1`,
`g = supportFun (innerₗ ℝ) C` (the absolute value `|·|`), `f(t) = (1 / 2) * t ^ 2 - 4 * t`, at
`(y, z) = (2, 1) ∈ gph ∂g`, the effective subspace is `⊤`, the nonzero direction `d = -1` solves
the effective-subspace Newton subproblem, and both Proposition 3.6 and Corollary 3.7 hold
simultaneously. -/
theorem witness_compare_supportFun_Icc :
    let C : Set ℝ := Set.Icc (-1 : ℝ) 1
    let g : ℝ → EReal := VariationalAnalysis.supportFun (innerₗ ℝ) C
    let f : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * t ^ 2 - 4 * t
    let L := effectiveSubspace g 1
    (VariationalAnalysis.prodSubmoduleL2 Lᗮ L : Set (WithLp 2 (ℝ × ℝ))) ⊆
        VariationalAnalysis.innerLimitingNormalCone
          (WithLp.ofLp ⁻¹' SetValuedMap.graph (TauCeti.subdifferential (innerₗ ℝ) g))
          (WithLp.toLp 2 (2, 1)) ∧
      VariationalAnalysis.prodSubmoduleL2 L Lᗮ ∈
        VariationalAnalysis.scDerivative (TauCeti.subdifferential (innerₗ ℝ) g) 2 1 ∧
      IsEffectiveSubspaceNewtonDir f g 2 1 (-1) ∧
      IsCoderivativeNewtonDir f g 2 1 (-1) ∧
      IsScdNewtonDir f g 2 1 1 := by
  intro C g f L
  have hC : TauCeti.IsConvexPolyhedron C := TauCeti.isConvexPolyhedron_Icc (-1) 1
  have h1C : (1 : ℝ) ∈ C := by
    change (-1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1
    norm_num
  have h2N : (2 : ℝ) ∈ Optimization.normalCone C 1 := by
    rw [Optimization.mem_normalCone_iff]
    refine ⟨h1C, fun w hw ↦ ?_⟩
    rw [RCLike.inner_apply, conj_trivial]
    linarith [hw.2]
  have hz : (1 : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ) g 2 := by
    rw [subdifferential_supportFun_eq_inv_normalCone hC.convex hC.isClosed, SetValuedMap.inv_def]
    exact h2N
  have hprop := prop_compare hC (Or.inr rfl) hz
  have hL : L = ⊤ := by
    have hL_eq : L = Submodule.span ℝ (Optimization.normalCone C 1) :=
      effectiveSubspace_supportFun_eq_span_normalCone hC hz
    rw [hL_eq, Submodule.eq_top_iff']
    intro x
    have hspan := Submodule.smul_mem (Submodule.span ℝ (Optimization.normalCone C 1))
      (x / 2) (Submodule.subset_span h2N)
    simpa [smul_eq_mul] using hspan
  have hd : IsEffectiveSubspaceNewtonDir f g 2 1 (-1) := by
    have hpsd : ∀ w ∈ effectiveSubspace g 1, 0 ≤ ⟪hessianOp f 2 w, w⟫_ℝ := fun w _ ↦
      inner_hessianOp_nonneg (convexOn_half_sq_sub 4) (contDiffAt_half_sq_sub 4 2) w
    rw [isEffectiveSubspaceNewtonDir_iff_linearSystem (contDiffAt_half_sq_sub 4 2) hpsd]
    refine ⟨by change (-1 : ℝ) ∈ L; rw [hL]; trivial, ?_⟩
    change -(hessianOp f 2 (-1)) + 1 + gradient f 2 ∈ Lᗮ
    rw [hessianOp_half_sq_sub, gradient_half_sq_sub]
    have hzero : -(-1 : ℝ) + 1 + (2 - 4) = 0 := by norm_num
    rw [hzero]
    exact Submodule.zero_mem _
  have hcoro := coro_compare_dir hC (Or.inr rfl)
    (convexOn_half_sq_sub 4) (contDiffAt_half_sq_sub 4 2) hz hd
  have hscd : IsScdNewtonDir f g 2 1 1 := by
    have h := hcoro.2
    rwa [neg_neg] at h
  exact ⟨hprop.1, hprop.2, hd, hcoro.1, hscd⟩

private lemma inner_single_left_euclidean {n : ℕ} (i : Fin n) (a : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ⟪EuclideanSpace.single i a, v⟫_ℝ = a * v.ofLp i := by
  rw [PiLp.inner_apply]
  have h1 : ∀ j : Fin n, ⟪(EuclideanSpace.single i a).ofLp j, v.ofLp j⟫_ℝ =
      (EuclideanSpace.single i a).ofLp j * v.ofLp j := fun j ↦ by
    rw [RCLike.inner_apply, conj_trivial, mul_comm]
  simp_rw [h1]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hmem; exact absurd (Finset.mem_univ i) hmem

private lemma gradient_half_norm_sq_sub (c x : EuclideanSpace ℝ (Fin 2)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) x = x - c := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) =
      (1 / 2 : ℝ) • fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y - c‖ ^ 2 := by
    ext y; rw [Pi.smul_apply, smul_eq_mul]
  rw [hfun, TauCeti.gradient_const_smul, TauCeti.gradient_norm_sq_sub, starRingEnd_apply,
    star_trivial, smul_smul]
  norm_num

private lemma hessianOp_half_norm_sq_sub (c x : EuclideanSpace ℝ (Fin 2)) :
    hessianOp (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
  rw [hessianOp_def]
  have hgrad : gradient (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) =
      fun y ↦ y - c :=
    funext (gradient_half_norm_sq_sub c)
  rw [hgrad]
  exact ((hasFDerivAt_id x).sub (hasFDerivAt_const _ x)).fderiv.trans (by simp)

private lemma convexOn_half_norm_sq_sub (c : EuclideanSpace ℝ (Fin 2)) :
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hcomb : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    calc
      a • x + b • y - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
      _ = a • (x - c) + b • (y - c) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [hcomb]
  have htri : ‖a • (x - c) + b • (y - c)‖ ≤ a * ‖x - c‖ + b * ‖y - c‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
  have hsq1 : ‖a • (x - c) + b • (y - c)‖ ^ 2 ≤ (a * ‖x - c‖ + b * ‖y - c‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq2 : (a * ‖x - c‖ + b * ‖y - c‖) ^ 2 ≤ a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    have hdiff : a * ‖x - c‖ ^ 2 + b * ‖y - c‖ ^ 2 - (a * ‖x - c‖ + b * ‖y - c‖) ^ 2 =
        a * b * (‖x - c‖ - ‖y - c‖) ^ 2 := by
      rw [hb_eq]; ring
    have hnonneg : 0 ≤ a * b * (‖x - c‖ - ‖y - c‖) ^ 2 := by positivity
    linarith
  linarith

private lemma contDiff_half_norm_sq_sub (c : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y - c‖ ^ 2) := by
  have hsub : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - c) :=
    contDiff_id.sub contDiff_const
  exact contDiff_const.mul (hsub.norm_sq ℝ)

/-- The $\ell_\infty$ unit ball `lInfUnitBall n` is a convex polyhedron in
`EuclideanSpace ℝ (Fin n)`. -/
theorem isConvexPolyhedron_lInfUnitBall (n : ℕ) :
    TauCeti.IsConvexPolyhedron (lInfUnitBall n) := by
  let aff : Fin n × Bool → (EuclideanSpace ℝ (Fin n) →ᴬ[ℝ] ℝ) := fun p ↦
    (innerSL ℝ (EuclideanSpace.single p.1 (if p.2 then (1 : ℝ) else -1))).toContinuousAffineMap +
      ContinuousAffineMap.const ℝ (EuclideanSpace ℝ (Fin n)) (-1)
  have haff (p : Fin n × Bool) (v : EuclideanSpace ℝ (Fin n)) :
      aff p v = ⟪EuclideanSpace.single p.1 (if p.2 then (1 : ℝ) else -1), v⟫_ℝ + (-1) := rfl
  have heq : lInfUnitBall n = {v : EuclideanSpace ℝ (Fin n) | ∀ p : Fin n × Bool, aff p v ≤ 0} := by
    ext v
    rw [mem_lInfUnitBall_iff]
    constructor
    · intro hv ⟨i, b⟩
      rw [haff]
      cases b
      · change ⟪EuclideanSpace.single i (-1 : ℝ), v⟫_ℝ + (-1) ≤ 0
        rw [inner_single_left_euclidean]
        linarith [(abs_le.mp (hv i)).1]
      · change ⟪EuclideanSpace.single i (1 : ℝ), v⟫_ℝ + (-1) ≤ 0
        rw [inner_single_left_euclidean]
        linarith [(abs_le.mp (hv i)).2]
    · intro hv i
      have hpos := hv (i, true)
      have hneg := hv (i, false)
      rw [haff] at hpos hneg
      change ⟪EuclideanSpace.single i (1 : ℝ), v⟫_ℝ + (-1) ≤ 0 at hpos
      change ⟪EuclideanSpace.single i (-1 : ℝ), v⟫_ℝ + (-1) ≤ 0 at hneg
      rw [inner_single_left_euclidean] at hpos hneg
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall aff

/-- The 2D $\ell_\infty$ unit ball `lInfUnitBall 2` is a nonempty convex polyhedron in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isConvexPolyhedron_lInfUnitBall_two :
    TauCeti.IsConvexPolyhedron (lInfUnitBall 2) ∧ (lInfUnitBall 2).Nonempty :=
  ⟨isConvexPolyhedron_lInfUnitBall 2, ⟨0, zero_mem_lInfUnitBall 2⟩⟩

/-- **Concrete 2D non-degenerate joint-hypothesis witness (indicator case)**: for
`C = lInfUnitBall 2`, `g = charIndicator C`, `f(x) = (1 / 2) * ‖x - (0, -2)‖²`, and
`(y, z) = ((1, 0), (1, 0)) ∈ gph ∂g`, the effective subspace is the proper 1D subspace `{0} × ℝ`,
the nonzero Newton direction `d = (0, 2)` solves the quadratic subproblem with nonzero orthogonal
residual `(2, 0) ∈ Lᗮ`, and all hypotheses and conclusions of Proposition 3.6 and Corollary 3.7
hold simultaneously. -/
theorem witness_compare_charIndicator_lInfUnitBall_two :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := lInfUnitBall 2
    let g : EuclideanSpace ℝ (Fin 2) → EReal := VariationalAnalysis.charIndicator C
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * ‖x - WithLp.toLp 2 ![(0 : ℝ), -2]‖ ^ 2
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(0 : ℝ), 2]
    let L := effectiveSubspace g z
    TauCeti.IsConvexPolyhedron C ∧
      C.Nonempty ∧
      ConvexOn ℝ Set.univ f ∧
      ContDiffAt ℝ 2 f y ∧
      z ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) g y ∧
      d ≠ 0 ∧
      L ≠ ⊥ ∧
      L ≠ ⊤ ∧
      (VariationalAnalysis.prodSubmoduleL2 Lᗮ L :
          Set (WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))) ⊆
        VariationalAnalysis.innerLimitingNormalCone
          (WithLp.ofLp ⁻¹' SetValuedMap.graph
            (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) g))
          (WithLp.toLp 2 (y, z)) ∧
      VariationalAnalysis.prodSubmoduleL2 L Lᗮ ∈
        VariationalAnalysis.scDerivative
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) g) y z ∧
      IsEffectiveSubspaceNewtonDir f g y z d ∧
      IsCoderivativeNewtonDir f g y z d ∧
      IsScdNewtonDir f g y z (-d) := by
  intro C g f y z d L
  obtain ⟨hC, hCne⟩ := isConvexPolyhedron_lInfUnitBall_two
  have hf_conv : ConvexOn ℝ Set.univ f := convexOn_half_norm_sq_sub _
  have hf_c2 : ContDiffAt ℝ 2 f y := (contDiff_half_norm_sq_sub _).contDiffAt
  have hyC : y ∈ C := by
    rw [mem_lInfUnitBall_iff]
    intro i
    fin_cases i
    · change |(1 : ℝ)| ≤ 1; norm_num
    · change |(0 : ℝ)| ≤ 1; norm_num
  have hz : z ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) g y := by
    rw [VariationalAnalysis.mem_subdifferential_charIndicator_iff]
    refine ⟨hyC, fun w hw ↦ ?_⟩
    rw [innerₗ_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
    have hw0 := (abs_le.mp ((mem_lInfUnitBall_iff.mp hw) 0)).2
    have h0 : ⟪(w - y).ofLp 0, z.ofLp 0⟫_ℝ = w.ofLp 0 - 1 := by
      rw [RCLike.inner_apply, conj_trivial]
      change (1 : ℝ) * (w.ofLp 0 - 1) = _
      ring
    have h1 : ⟪(w - y).ofLp 1, z.ofLp 1⟫_ℝ = 0 := by
      rw [RCLike.inner_apply, conj_trivial]
      change (0 : ℝ) * (w.ofLp 1 - 0) = 0
      ring
    rw [h0, h1, add_zero]
    linarith
  have hconj_eq :
      TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) g = l1Fun (n := 2) := by
    dsimp [g, C]
    rw [VariationalAnalysis.fenchelConjugate_charIndicator, ← l1Fun_eq_supportFun_lInfUnitBall]
  have hy_conj :
      y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) g) z := by
    rw [hconj_eq, mem_subdifferential_l1Fun_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i
      · exfalso; change (1 : ℝ) = 0 at hi; norm_num at hi
      · change |(0 : ℝ)| ≤ 1; norm_num
    · fin_cases i
      · change (1 : ℝ) = realSign 1; exact (realSign_pos one_pos).symm
      · exfalso; exact hi rfl
  have hL_iff : ∀ v : EuclideanSpace ℝ (Fin 2), v ∈ L ↔ v.ofLp 0 = 0 := by
    intro v
    have hspan : L = Submodule.span ℝ ((fun x ↦ x - y) ''
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (l1Fun (n := 2)) z) := by
      dsimp [L]
      rw [effectiveSubspace_eq_span_sub_of_mem hy_conj, hconj_eq]
    rw [hspan]
    constructor
    · intro hv
      let S₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
        { carrier := {u | u.ofLp 0 = 0}
          zero_mem' := rfl
          add_mem' := fun {a b} ha hb ↦ by
            change (a + b).ofLp 0 = 0
            change a.ofLp 0 = 0 at ha
            change b.ofLp 0 = 0 at hb
            change a.ofLp 0 + b.ofLp 0 = 0
            linarith
          smul_mem' := fun c {a} ha ↦ by
            change (c • a).ofLp 0 = 0
            change a.ofLp 0 = 0 at ha
            change c * a.ofLp 0 = 0
            simp [ha] }
      have hle : Submodule.span ℝ ((fun x ↦ x - y) ''
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (l1Fun (n := 2)) z) ≤
          S₀ := by
        rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        have hx0 := (mem_subdifferential_l1Fun_iff.mp hx).2 0 (by change (1 : ℝ) ≠ 0; norm_num)
        change x.ofLp 0 - y.ofLp 0 = 0
        have hy0 : y.ofLp 0 = 1 := rfl
        have hz0 : z.ofLp 0 = 1 := rfl
        rw [hz0, realSign_pos one_pos] at hx0
        linarith
      exact hle hv
    · intro hv0
      let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
      have hu₁ : u₁ ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (l1Fun (n := 2)) z := by
        rw [mem_subdifferential_l1Fun_iff]
        refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
        · fin_cases i
          · exfalso; change (1 : ℝ) = 0 at hi; norm_num at hi
          · change |(1 : ℝ)| ≤ 1; norm_num
        · fin_cases i
          · change (1 : ℝ) = realSign 1; exact (realSign_pos one_pos).symm
          · exfalso; exact hi rfl
      have he₁ : u₁ - y ∈ Submodule.span ℝ ((fun x ↦ x - y) ''
          TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (l1Fun (n := 2)) z) :=
        Submodule.subset_span ⟨u₁, hu₁, rfl⟩
      have hv_eq : v = v.ofLp 1 • (u₁ - y) := by
        ext i
        fin_cases i
        · change v.ofLp 0 = v.ofLp 1 * (1 - 1); linarith
        · change v.ofLp 1 = v.ofLp 1 * (1 - 0); ring
      rw [hv_eq]
      exact Submodule.smul_mem _ _ he₁
  have hd_ne : d ≠ 0 := by
    intro h
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 1) h
    change (2 : ℝ) = 0 at h1
    norm_num at h1
  have hL_bot : L ≠ ⊥ := by
    intro h
    have hdL : d ∈ L := (hL_iff d).mpr rfl
    rw [h, Submodule.mem_bot] at hdL
    exact hd_ne hdL
  have hL_top : L ≠ ⊤ := by
    intro h
    have hyL : y ∈ L := by rw [h]; trivial
    have hy0 := (hL_iff y).mp hyL
    change (1 : ℝ) = 0 at hy0
    norm_num at hy0
  have hd : IsEffectiveSubspaceNewtonDir f g y z d := by
    have hpsd : ∀ w ∈ effectiveSubspace g z, 0 ≤ ⟪hessianOp f y w, w⟫_ℝ := fun w _ ↦
      inner_hessianOp_nonneg hf_conv hf_c2 w
    rw [isEffectiveSubspaceNewtonDir_iff_linearSystem hf_c2 hpsd]
    refine ⟨(hL_iff d).mpr rfl, ?_⟩
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hw0 := (hL_iff w).mp hw
    have hres : -(hessianOp f y d) + z + gradient f y = WithLp.toLp 2 ![(2 : ℝ), 0] := by
      rw [hessianOp_half_norm_sq_sub, gradient_half_norm_sq_sub]
      ext i
      fin_cases i
      · change -(0 : ℝ) + 1 + (1 - 0) = 2; norm_num
      · change -(2 : ℝ) + 0 + (0 - (-2)) = 0; norm_num
    rw [hres, PiLp.inner_apply, Fin.sum_univ_two]
    have hi0 : ⟪w.ofLp 0, (WithLp.toLp 2 ![(2 : ℝ), 0]).ofLp 0⟫_ℝ = 0 := by
      rw [RCLike.inner_apply, conj_trivial, hw0, mul_zero]
    have hi1 : ⟪w.ofLp 1, (WithLp.toLp 2 ![(2 : ℝ), 0]).ofLp 1⟫_ℝ = 0 := by
      rw [RCLike.inner_apply, conj_trivial]
      change (0 : ℝ) * w.ofLp 1 = 0
      ring
    rw [hi0, hi1, add_zero]
  have hprop := prop_compare hC (Or.inl rfl) hz
  have hcoro := coro_compare_dir hC (Or.inl rfl) hf_conv hf_c2 hz hd
  exact ⟨hC, hCne, hf_conv, hf_c2, hz, hd_ne, hL_bot, hL_top,
    hprop.1, hprop.2, hd, hcoro.1, hcoro.2⟩

/-- **Concrete 2D non-degenerate joint-hypothesis witness (support case)**: for
`C = lInfUnitBall 2`, `g = supportFun (innerₗ _) C` (the 2D `ℓ₁` norm),
`f(x) = (1 / 2) * ‖x - (2, -1)‖²`, and `(y, z) = ((2, 2), (1, 1)) ∈ gph ∂g`, the effective
subspace is `⊤`, the nonzero Newton direction `d = (1, 4)` solves the quadratic subproblem, and
all hypotheses and conclusions of Proposition 3.6 and Corollary 3.7 hold simultaneously. -/
theorem witness_compare_supportFun_lInfUnitBall_two :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := lInfUnitBall 2
    let g : EuclideanSpace ℝ (Fin 2) → EReal :=
      VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ (Fin 2))) C
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * ‖x - WithLp.toLp 2 ![(2 : ℝ), -1]‖ ^ 2
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(2 : ℝ), 2]
    let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 1]
    let d : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 4]
    let L := effectiveSubspace g z
    TauCeti.IsConvexPolyhedron C ∧
      C.Nonempty ∧
      ConvexOn ℝ Set.univ f ∧
      ContDiffAt ℝ 2 f y ∧
      z ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) g y ∧
      d ≠ 0 ∧
      L = ⊤ ∧
      (VariationalAnalysis.prodSubmoduleL2 Lᗮ L :
          Set (WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))) ⊆
        VariationalAnalysis.innerLimitingNormalCone
          (WithLp.ofLp ⁻¹' SetValuedMap.graph
            (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) g))
          (WithLp.toLp 2 (y, z)) ∧
      VariationalAnalysis.prodSubmoduleL2 L Lᗮ ∈
        VariationalAnalysis.scDerivative
          (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) g) y z ∧
      IsEffectiveSubspaceNewtonDir f g y z d ∧
      IsCoderivativeNewtonDir f g y z d ∧
      IsScdNewtonDir f g y z (-d) := by
  intro C g f y z d L
  obtain ⟨hC, hCne⟩ := isConvexPolyhedron_lInfUnitBall_two
  have hf_conv : ConvexOn ℝ Set.univ f := convexOn_half_norm_sq_sub _
  have hf_c2 : ContDiffAt ℝ 2 f y := (contDiff_half_norm_sq_sub _).contDiffAt
  have hg_eq : g = l1Fun (n := 2) := (l1Fun_eq_supportFun_lInfUnitBall 2).symm
  have hz : z ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) g y := by
    rw [hg_eq, mem_subdifferential_l1Fun_iff]
    refine ⟨fun i hi ↦ ?_, fun i _ ↦ ?_⟩
    · exfalso
      fin_cases i
      · change (2 : ℝ) = 0 at hi; norm_num at hi
      · change (2 : ℝ) = 0 at hi; norm_num at hi
    · fin_cases i
      · change (1 : ℝ) = realSign 2; exact (realSign_pos (by norm_num)).symm
      · change (1 : ℝ) = realSign 2; exact (realSign_pos (by norm_num)).symm
  have hzC : z ∈ C := by
    rw [mem_lInfUnitBall_iff]
    intro i
    fin_cases i
    · change |(1 : ℝ)| ≤ 1; norm_num
    · change |(1 : ℝ)| ≤ 1; norm_num
  have hL : L = ⊤ := by
    rw [show L = effectiveSubspace g z from rfl, hg_eq, Submodule.eq_top_iff']
    intro u
    rw [mem_effectiveSubspace_l1Fun_iff hzC]
    intro i hi
    exfalso
    fin_cases i
    · change |(1 : ℝ)| < 1 at hi; norm_num at hi
    · change |(1 : ℝ)| < 1 at hi; norm_num at hi
  have hd_ne : d ≠ 0 := by
    intro h
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) h
    change (1 : ℝ) = 0 at h0
    norm_num at h0
  have hd : IsEffectiveSubspaceNewtonDir f g y z d := by
    have hpsd : ∀ w ∈ effectiveSubspace g z, 0 ≤ ⟪hessianOp f y w, w⟫_ℝ := fun w _ ↦
      inner_hessianOp_nonneg hf_conv hf_c2 w
    rw [isEffectiveSubspaceNewtonDir_iff_linearSystem hf_c2 hpsd]
    refine ⟨by change d ∈ L; rw [hL]; trivial, ?_⟩
    have hzero : -(hessianOp f y d) + z + gradient f y = 0 := by
      rw [hessianOp_half_norm_sq_sub, gradient_half_norm_sq_sub]
      ext i
      fin_cases i
      · change -(1 : ℝ) + 1 + (2 - 2) = 0; norm_num
      · change -(4 : ℝ) + 1 + (2 - (-1)) = 0; norm_num
    rw [hzero]
    exact Submodule.zero_mem _
  have hprop := prop_compare hC (Or.inr rfl) hz
  have hcoro := coro_compare_dir hC (Or.inr rfl) hf_conv hf_c2 hz hd
  exact ⟨hC, hCne, hf_conv, hf_c2, hz, hd_ne, hL,
    hprop.1, hprop.2, hd, hcoro.1, hcoro.2⟩

/-- **Concrete 2D non-degenerate joint-hypothesis witness (ISTA-Newton sequence level)**: for
`C = lInfUnitBall 2`, `g = supportFun (innerₗ _) C` (the 2D `ℓ₁` norm),
`f(x) = (1 / 2) * ‖x - (2, -1)‖²`, step size `α = 1`, and tilt-stable minimizer `xBar = (1, 0)`,
the explicit non-constant sequence `x 0 = (3 / 2, 0)`, `x (k + 1) = (1, 0)` satisfies
`IsIstaNewtonSeq f g 1 x`, converges quadratically to `xBar`, and satisfies both conclusions of
`coro_compare_ista` at every iteration `k`. -/
theorem witness_compare_ista_lInfUnitBall_two :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := lInfUnitBall 2
    let g : EuclideanSpace ℝ (Fin 2) → EReal :=
      VariationalAnalysis.supportFun (innerₗ (EuclideanSpace ℝ (Fin 2))) C
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun u ↦ (1 / 2 : ℝ) * ‖u - WithLp.toLp 2 ![(2 : ℝ), -1]‖ ^ 2
    let xBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
    let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ if k = 0 then WithLp.toLp 2 ![(3 / 2 : ℝ), 0] else xBar
    TauCeti.IsConvexPolyhedron C ∧
      C.Nonempty ∧
      ConvexOn ℝ Set.univ f ∧
      ContDiff ℝ 2 f ∧
      (0 : ℝ≥0) < (1 : ℝ≥0) ∧
      VariationalAnalysis.IsTiltStableMin (fun u ↦ (f u : EReal) + g u) xBar ∧
      x 0 ≠ xBar ∧
      x 1 ≠ x 0 ∧
      IsIstaNewtonSeq f g 1 x ∧
      ConvergesQuadraticallyWith x xBar 1 ∧
      ∀ k : ℕ,
        IsCoderivativeNewtonDir f g (istaPrimal f g 1 (x k)) (istaDual f g 1 (x k))
            (istaPrimal f g 1 (x k) - x (k + 1)) ∧
          IsScdNewtonDir f g (istaPrimal f g 1 (x k)) (istaDual f g 1 (x k))
            (-(istaPrimal f g 1 (x k) - x (k + 1))) := by
  intro C g f xBar x
  obtain ⟨hC, hCne⟩ := isConvexPolyhedron_lInfUnitBall_two
  have hf_conv : ConvexOn ℝ Set.univ f := convexOn_half_norm_sq_sub _
  have hf_c2 : ContDiff ℝ 2 f := contDiff_half_norm_sq_sub _
  have hg_eq : g = l1Fun (n := 2) := (l1Fun_eq_supportFun_lInfUnitBall 2).symm
  have hg_poly : VariationalAnalysis.IsPolyhedralConvexFun g := by
    rw [hg_eq]
    exact isPolyhedralConvexFun_l1Fun 2
  let zBar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), -1]
  have hzBar_eq : -gradient f xBar = zBar := by
    rw [gradient_half_norm_sq_sub]
    ext i
    fin_cases i
    · change -(1 - 2 : ℝ) = 1; norm_num
    · change -(0 - (-1) : ℝ) = -1; norm_num
  have hzBar_sub : zBar ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) g xBar := by
    rw [hg_eq, mem_subdifferential_l1Fun_iff]
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i
      · exfalso; change (1 : ℝ) = 0 at hi; norm_num at hi
      · change |(-1 : ℝ)| ≤ 1; norm_num
    · fin_cases i
      · change (1 : ℝ) = realSign 1; exact (realSign_pos one_pos).symm
      · exfalso; exact hi rfl
  have htilt : VariationalAnalysis.IsTiltStableMin (fun u ↦ (f u : EReal) + g u) xBar := by
    rw [composite_tiltStable_iff_effectiveSubspace hf_conv hf_c2.contDiffAt hg_poly]
    refine ⟨by rwa [hzBar_eq], ?_⟩
    rw [hessianOp_half_norm_sq_sub]
    simp
  have hx0_ne_xBar : x 0 ≠ xBar := by
    intro h
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) h
    change (3 / 2 : ℝ) = 1 at h0
    norm_num at h0
  have hx1_ne_x0 : x 1 ≠ x 0 := by
    intro h
    have hx1 : x 1 = xBar := ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (by decide)
    rw [hx1] at h
    exact hx0_ne_xBar h.symm
  have hista : IsIstaNewtonSeq f g 1 x := by
    rw [isIstaNewtonSeq_iff]
    intro k
    have hstep_pt : x k - ((1 : ℝ≥0) : ℝ) • gradient f (x k) =
        WithLp.toLp 2 ![(2 : ℝ), -1] := by
      rw [gradient_half_norm_sq_sub, NNReal.coe_one, one_smul, sub_sub_cancel]
    have hres : xBar ∈ TauCeti.moreauYosidaResolvent g 1 (WithLp.toLp 2 ![(2 : ℝ), -1]) := by
      rw [TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
        hg_poly.isProper hg_poly.convex_epigraph zero_lt_one]
      have heq : ((1 : ℝ≥0) : ℝ)⁻¹ • (WithLp.toLp 2 ![(2 : ℝ), -1] - xBar) = zBar := by
        rw [NNReal.coe_one, inv_one, one_smul]
        ext i
        fin_cases i
        · change (2 : ℝ) - 1 = 1; norm_num
        · change (-1 : ℝ) - 0 = -1; norm_num
      rw [heq]
      exact hzBar_sub
    have hprimal : istaPrimal f g 1 (x k) = xBar := by
      rw [istaPrimal_apply, hstep_pt]
      exact ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
        hg_poly.isProper hg_poly.convex_epigraph hg_poly.lowerSemicontinuous zero_lt_one).2
        hres).symm
    have hdual : istaDual f g 1 (x k) = zBar := by
      rw [istaDual_apply, hprimal, gradient_half_norm_sq_sub, NNReal.coe_one, inv_one, one_smul]
      have hrew : (x k - xBar) - (x k - WithLp.toLp 2 ![(2 : ℝ), -1]) =
          WithLp.toLp 2 ![(2 : ℝ), -1] - xBar := by
        abel
      rw [hrew]
      ext i
      fin_cases i
      · change (2 : ℝ) - 1 = 1; norm_num
      · change (-1 : ℝ) - 0 = -1; norm_num
    refine isEffectiveSubspaceNewtonStep_iff.mpr ⟨0, ?_, ?_⟩
    · have hpsd : ∀ w ∈ effectiveSubspace g (istaDual f g 1 (x k)),
          0 ≤ ⟪hessianOp f (istaPrimal f g 1 (x k)) w, w⟫_ℝ := fun w _ ↦
        inner_hessianOp_nonneg hf_conv hf_c2.contDiffAt w
      rw [isEffectiveSubspaceNewtonDir_iff_linearSystem hf_c2.contDiffAt hpsd, hprimal, hdual]
      refine ⟨Submodule.zero_mem _, ?_⟩
      have hzero : -(hessianOp f xBar 0) + zBar + gradient f xBar = 0 := by
        rw [hessianOp_half_norm_sq_sub, gradient_half_norm_sq_sub]
        ext i
        fin_cases i
        · change -(0 : ℝ) + 1 + (1 - 2) = 0; norm_num
        · change -(0 : ℝ) + (-1) + (0 - (-1)) = 0; norm_num
      rw [hzero]
      exact Submodule.zero_mem _
    · rw [hprimal, sub_zero]
      exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.succ_ne_zero k)
  have hquad : ConvergesQuadraticallyWith x xBar 1 := by
    rw [convergesQuadraticallyWith_iff]
    refine ⟨zero_lt_one, ?_, fun k ↦ ?_⟩
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      exact (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.ne_of_gt hk)).symm
    · have hxk1 : x (k + 1) = xBar :=
        ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Nat.succ_ne_zero k)
      rw [hxk1, sub_self, norm_zero]
      positivity
  have hcoro : ∀ k : ℕ,
      IsCoderivativeNewtonDir f g (istaPrimal f g 1 (x k)) (istaDual f g 1 (x k))
          (istaPrimal f g 1 (x k) - x (k + 1)) ∧
        IsScdNewtonDir f g (istaPrimal f g 1 (x k)) (istaDual f g 1 (x k))
          (-(istaPrimal f g 1 (x k) - x (k + 1))) :=
    coro_compare_ista hC hCne (Or.inr rfl) hf_conv hf_c2 zero_lt_one hista
  exact ⟨hC, hCne, hf_conv, hf_c2, zero_lt_one, htilt, hx0_ne_xBar, hx1_ne_x0,
    hista, hquad, hcoro⟩

end ConcreteWitnesses

end Papers.arxiv_2511_16514

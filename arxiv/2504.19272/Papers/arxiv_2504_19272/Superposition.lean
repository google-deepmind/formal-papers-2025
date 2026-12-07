module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Fischer, Claudio F. Paganini,
   "Causal Fermion Systems: Spacetime as the web of correlations of a many-body quantum system",
   arXiv:2504.19272 (v1), https://arxiv.org/abs/2504.19272, DOI:
   https://doi.org/10.1088/1361-6382/ae2379. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2504_19272.SubsystemsAndObservables
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Sum
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Spacetime Superposition and Localization of States

Formalization of Section 3.2 (`main.tex`, L703-829) of
Fischer and Paganini (arXiv:2504.19272v1):

* `subsystemMeasure`, `oneParticleMeasure`, `subsystemSpacetime`, `oneParticleSpacetime`, and
  agreement with `expectationValue` (`def:subsystem`).
* `prop_superposition_measure_tsum`, `prop_superposition_measure_sum`, and
  `prop_superposition_expectationValue_sum` (`prop:superposition` part 1).
* Errata Item 2 (`prop:superposition` part 2): finite- and infinite-dimensional counterexamples
  (`errata_superposition_two_disproof_zero_op`, `errata_superposition_two_disproof_infinite_dim`)
  and sharp repairs (`prop_superposition_two_repair_closure`, `_finiteDimensional`, `_regular`).
* `cor_fixcausalstructure`, `IsCausallySeparated`, `IsLocalizedIn`, `IsDelocalized`,
  `exists_localized_not_delocalized_witness` (`fig:localized-state`), and delocalization
  observability (`oneParticleMeasure_ne_zero_of_isDelocalized`,
  `positionObservable_ne_zero_of_isDelocalized`).

## Source correspondence

* `main.tex`, Section 3.2 (L703-829).

## Formalization Notes

* `prop:superposition` part 2 (`main.tex:727, 741-744`): disproved and sharply repaired below.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped InnerProductSpace Polynomial Topology ENNReal

namespace Papers.arxiv_2504_19272

section PrivateHelpers

section GenericHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma symm_inner_of_isSelfAdjoint [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) (u v : H) : ⟪T u, v⟫_ℂ = ⟪u, T v⟫_ℂ := hT.isSymmetric u v

private lemma isSelfAdjoint_rankOne_self [CompleteSpace H] (v : H) :
    IsSelfAdjoint (InnerProductSpace.rankOne ℂ v v) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro x y
  change ⟪InnerProductSpace.rankOne ℂ v v x, y⟫_ℂ = ⟪x, InnerProductSpace.rankOne ℂ v v y⟫_ℂ
  simp only [InnerProductSpace.rankOne_apply, inner_smul_left, inner_smul_right,
    inner_conj_symm x v]; ring

private lemma hasFiniteRange_of_range_le {T : H →L[ℂ] H} {V : Submodule ℂ H}
    [FiniteDimensional ℂ V] (hV : LinearMap.range T.toLinearMap ≤ V) :
    T.toLinearMap.HasFiniteRange :=
  have _ := Submodule.finiteDimensional_of_le hV
  LinearMap.hasFiniteRange_iff_range.mpr ((Submodule.fg_iff_finiteDimensional _).mpr inferInstance)

private lemma range_spinProjection_le [CompleteSpace H] {n : ℕ} {x : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) :
    LinearMap.range (spinProjection x).toLinearMap ≤ LinearMap.range x.toLinearMap := by
  have hx' := (mem_cfsOperatorSet_iff H n x).mp hx
  have _ := hasOrthogonalProjection_range_of_mem_cfsOperatorSet hx
  rintro _ ⟨w, rfl⟩; change spinProjection x w ∈ LinearMap.range x.toLinearMap
  rw [spinProjection_def, ContinuousLinearMap.rangeStarProjection_eq_starProjection hx'.2.1]
  exact Submodule.starProjection_apply_mem _ w

private lemma hasFiniteRange_spinProjection_of_mem_cfsOperatorSet [CompleteSpace H] {n : ℕ}
    {x : H →L[ℂ] H} (hx : x ∈ cfsOperatorSet H n) :
    (spinProjection x).toLinearMap.HasFiniteRange :=
  have _ := finiteDimensional_range_of_mem_cfsOperatorSet hx
  hasFiniteRange_of_range_le (range_spinProjection_le hx)

private lemma hasFiniteRange_mem_traceClass [CompleteSpace H] {T : H →L[ℂ] H}
    (hFR : T.toLinearMap.HasFiniteRange) :
    T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  have _ := ContinuousLinearMap.finiteDimensional_range_of_hasFiniteRange hFR
  have _ := ContinuousLinearMap.hasOrthogonalProjection_range_of_hasFiniteRange hFR
  let V := LinearMap.range T.toLinearMap; let e := stdOrthonormalBasis ℂ V
  have hsum : T = ∑ j : Fin (Module.finrank ℂ V),
      InnerProductSpace.rankOne ℂ (e j : H) (T.adjoint (e j : H)) := by
    ext v; have hv : V.starProjection (T v) = T v :=
      Submodule.starProjection_eq_self_iff.mpr ⟨v, rfl⟩
    rw [← hv, e.starProjection_eq_sum_rankOne]
    simp [InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hsum]; exact Submodule.sum_mem _ fun j _ ↦ ContinuousLinearMap.rankOne_mem_traceClass _ _

private lemma countable_of_orthonormal_of_separableSpace [TopologicalSpace.SeparableSpace H]
    {ι : Type*} {v : ι → H} (hv : Orthonormal ℂ v) : Countable ι := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun i ↦ Metric.ball (v i) (1 / 2))
    (fun i j hij ↦ Metric.ball_disjoint_ball ?_) (fun _ ↦ Metric.isOpen_ball)
    (fun _ ↦ Metric.nonempty_ball.2 (by positivity))
  have hsq : ‖v i - v j‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), hv.1 i, hv.1 j, hv.2 hij, map_zero]; ring
  rw [dist_eq_norm]; nlinarith [norm_nonneg (v i - v j)]

private lemma measure_compl_support_eq_zero_of_ac [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (cfs : CausalFermionSystem H n)
    {ν : Measure (H →L[ℂ] H)} (hν : ν ≪ cfs.measure) : ν ν.supportᶜ = 0 := by
  classical
  have _ := secondCountableTopology_cfsOperatorSet (H := H) n
  have hlind : IsLindelof (ν.supportᶜ ∩ cfsOperatorSet H n) := by
    have hl := (HereditarilyLindelofSpace.isLindelof ((Subtype.val : cfsOperatorSet H n →
      H →L[ℂ] H) ⁻¹' ν.supportᶜ)).image continuous_subtype_val
    rwa [Set.image_preimage_eq_inter_range, Subtype.range_coe] at hl
  have hU : ∀ x ∈ ν.supportᶜ ∩ cfsOperatorSet H n, ∃ U ∈ 𝓝 x, ν U = 0 :=
    fun _ hx ↦ Measure.notMem_support_iff_exists.mp hx.1
  let V : (H →L[ℂ] H) → Set (H →L[ℂ] H) := fun x ↦
    if hx : x ∈ ν.supportᶜ ∩ cfsOperatorSet H n then (hU x hx).choose else Set.univ
  obtain ⟨t, ht_cnt, ht_sub, hcov⟩ := hlind.elim_nhds_subcover V fun x hx ↦ by
    simp only [V, dite_eq_left_of_eq_true (eq_true hx)]; exact (hU x hx).choose_spec.1
  have hnull_in : ν (ν.supportᶜ ∩ cfsOperatorSet H n) = 0 :=
    measure_mono_null hcov ((MeasureTheory.measure_biUnion_null_iff ht_cnt).mpr fun x hx ↦ by
      simp only [V, dite_eq_left_of_eq_true (eq_true (ht_sub x hx))]
      exact (hU x (ht_sub x hx)).choose_spec.2)
  refine le_antisymm ?_ (by positivity)
  calc ν ν.supportᶜ ≤ ν (ν.supportᶜ ∩ cfsOperatorSet H n ∪ (cfsOperatorSet H n)ᶜ) :=
        measure_mono fun x hx ↦ if hm : x ∈ cfsOperatorSet H n then Or.inl ⟨hx, hm⟩ else Or.inr hm
    _ ≤ ν (ν.supportᶜ ∩ cfsOperatorSet H n) + ν (cfsOperatorSet H n)ᶜ := measure_union_le _ _
    _ = 0 := by rw [hnull_in, hν cfs.measure_compl_cfsOperatorSet, add_zero]

private lemma one_le_eigenvalueCount_of_inner [CompleteSpace H] {x : H →L[ℂ] H}
    (hSA : IsSelfAdjoint x) (hFR : x.toLinearMap.HasFiniteRange) {v : H} (hv : ‖v‖ = 1) {r : ℝ}
    (hinner : ⟪v, x v⟫_ℂ = (r : ℂ)) :
    (0 < r → 1 ≤ x.posEigenvalueCount) ∧ (r < 0 → 1 ≤ x.negEigenvalueCount) := by
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hv
  have hre : ∀ w ∈ Submodule.span ℂ {v}, w ≠ 0 → ∃ c : ℝ, 0 < c ∧ (⟪w, x w⟫_ℂ).re = c * r := by
    rintro w hw hw0; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
    have heq : ⟪c • v, x (c • v)⟫_ℂ = ((‖c‖ ^ 2 * r : ℝ) : ℂ) := by
      rw [map_smul, inner_smul_left, inner_smul_right, hinner, ← mul_assoc, Complex.conj_mul']
      push_cast; rfl
    exact ⟨‖c‖ ^ 2, sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hw0 (by simp [h0])),
      by rw [heq, Complex.ofReal_re]⟩
  refine ⟨fun hr ↦ ?_, fun hr ↦ ?_⟩ <;> rw [← finrank_span_singleton (K := ℂ) hv0]
  · refine ContinuousLinearMap.finrank_le_posEigenvalueCount_of_re_inner_pos hSA hFR
      fun w hw h0 ↦ ?_; obtain ⟨c, hc, hce⟩ := hre w hw h0; rw [hce]; positivity
  · refine ContinuousLinearMap.finrank_le_negEigenvalueCount_of_re_inner_neg hSA hFR
      fun w hw h0 ↦ ?_; obtain ⟨c, hc, hce⟩ := hre w hw h0; rw [hce]; nlinarith

private lemma fin2_onb_inner (b : OrthonormalBasis (Fin 2) ℂ H) :
    ⟪b 0, b 0⟫_ℂ = 1 ∧ ⟪b 1, b 1⟫_ℂ = 1 ∧ ⟪b 0, b 1⟫_ℂ = 0 ∧ ⟪b 1, b 0⟫_ℂ = 0 := by
  have h := orthonormal_iff_ite.mp b.orthonormal
  exact ⟨by rw [h]; simp, by rw [h]; simp, by rw [h]; simp, by rw [h]; simp⟩

private lemma fin2_toMatrix_apply (b : OrthonormalBasis (Fin 2) ℂ H) (T : H →L[ℂ] H)
    (i j : Fin 2) :
    LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap i j = ⟪b i, T (b j)⟫_ℂ := by
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, ContinuousLinearMap.coe_coe,
    OrthonormalBasis.coe_toBasis_repr_apply, b.repr_apply_apply]

private lemma fin2_toMatrix_eq_of_apply (b : OrthonormalBasis (Fin 2) ℂ H) (T : H →L[ℂ] H)
    {a c d e : ℂ} (h0 : T (b 0) = a • b 0 + d • b 1) (h1 : T (b 1) = c • b 0 + e • b 1) :
    LinearMap.toMatrix b.toBasis b.toBasis T.toLinearMap = Matrix.of ![![a, c], ![d, e]] := by
  ext i j; rw [fin2_toMatrix_apply b]
  fin_cases j <;> dsimp <;> [rw [h0]; rw [h1]] <;> fin_cases i <;>
    simp [inner_add_right, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]

end GenericHelpers

private lemma rankOne_mem_cfs_fin2 (v : EuclideanSpace ℂ (Fin 2)) :
    InnerProductSpace.rankOne ℂ v v ∈ cfsOperatorSet (EuclideanSpace ℂ (Fin 2)) 1 := by
  have hsub : LinearMap.range (InnerProductSpace.rankOne ℂ v v).toLinearMap ≤
      Submodule.span ℂ {v} := fun _ ⟨w, hw⟩ ↦ by
    rw [← hw]; change InnerProductSpace.rankOne ℂ v v w ∈ _
    rw [InnerProductSpace.rankOne_apply]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  have hle : Module.finrank ℂ
      (LinearMap.range (InnerProductSpace.rankOne ℂ v v).toLinearMap) ≤ 1 :=
    (Submodule.finrank_mono hsub).trans ((finrank_span_le_card _).trans (by simp))
  have hSA := isSelfAdjoint_rankOne_self v
  have hFR : (InnerProductSpace.rankOne ℂ v v).toLinearMap.HasFiniteRange :=
    LinearMap.HasFiniteRange.of_finite_dom
  have hsum :=
    ContinuousLinearMap.finrank_range_eq_posEigenvalueCount_add_negEigenvalueCount hSA hFR
  exact (mem_cfsOperatorSet_iff _ _ _).mpr ⟨hSA, hFR, by omega, by omega⟩

private lemma fin2_paddedCharpoly_eq
    (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
    T.paddedCharpoly 2 = (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis
        (EuclideanSpace.basisFun (Fin 2) ℂ).toBasis T.toLinearMap).charpoly := by
  let E := EuclideanSpace ℂ (Fin 2); let b := EuclideanSpace.basisFun (Fin 2) ℂ
  have htop : Module.finrank ℂ (⊤ : Submodule ℂ E) = 2 := by
    rw [finrank_top, finrank_euclideanSpace_fin]
  have hsub := ContinuousLinearMap.paddedCharpoly_eq_of_range_le (m := 2) (T := T)
    (V := (⊤ : Submodule ℂ E)) le_top htop.le
  rw [htop, Nat.sub_self, pow_zero, one_mul] at hsub
  rw [← hsub, LinearMap.charpoly_toMatrix T.toLinearMap b.toBasis]
  let fTop := T.toLinearMap.restrict fun z (_ : z ∈ (⊤ : Submodule ℂ E)) ↦
    (le_top : LinearMap.range T.toLinearMap ≤ ⊤) (LinearMap.mem_range_self T.toLinearMap z)
  have heq : (Submodule.topEquiv : (⊤ : Submodule ℂ E) ≃ₗ[ℂ] E).conj fTop = T.toLinearMap := by
    ext z; simp [fTop]
  rw [← (Submodule.topEquiv : (⊤ : Submodule ℂ E) ≃ₗ[ℂ] E).charpoly_conj fTop, heq]

private lemma fin2_spinProjection_rankOne_self {v : EuclideanSpace ℂ (Fin 2)} (hv : ‖v‖ = 1) :
    spinProjection (InnerProductSpace.rankOne ℂ v v) = InnerProductSpace.rankOne ℂ v v := by
  let x := InnerProductSpace.rankOne ℂ v v
  have hx := (mem_cfsOperatorSet_iff _ _ _).mp (rankOne_mem_cfs_fin2 v)
  have _ := ContinuousLinearMap.hasOrthogonalProjection_range_of_hasFiniteRange hx.2.1
  ext1 w; rw [spinProjection_def, ContinuousLinearMap.rangeStarProjection_eq_starProjection hx.2.1]
  have hx_sq : x (x w) = x w := by
    simp [x, InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, hv]
  refine Submodule.eq_starProjection_of_mem_orthogonal (LinearMap.mem_range_self _ w) ?_
  rw [Submodule.mem_orthogonal]; rintro _ ⟨u, rfl⟩; change ⟪x u, w - x w⟫_ℂ = 0
  rw [symm_inner_of_isSelfAdjoint hx.1, map_sub, hx_sq, sub_self, inner_zero_right]

private lemma fin2_sqrt2_inv_sq :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  have h2 : (↑√2 : ℂ) * (↑√2 : ℂ) = 2 := by norm_cast; exact Real.mul_self_sqrt (by norm_num)
  rw [Complex.ofReal_div, Complex.ofReal_one, one_div, ← mul_inv, h2, one_div]

private lemma fin2_halfDiagVec_norm :
    let b := EuclideanSpace.basisFun (Fin 2) ℂ
    let v : EuclideanSpace ℂ (Fin 2) := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (b 0 + b 1)
    ⟪v, v⟫_ℂ = 1 ∧ ‖v‖ = 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let v : EuclideanSpace ℂ (Fin 2) := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (b 0 + b 1)
  obtain ⟨hb00, hb11, hb01, hb10⟩ := fin2_onb_inner b
  have hinner : ⟪v, v⟫_ℂ = 1 := by
    simp only [v, inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_add_left,
      inner_add_right, hb00, hb11, hb01, hb10]
    linear_combination 2 * fin2_sqrt2_inv_sq
  have hsq : ‖v‖ ^ 2 = 1 := by
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using congrArg Complex.re hinner
  exact ⟨hinner, by nlinarith [norm_nonneg v]⟩

private lemma measure_dirac_compl_eq_zero_of_mem {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {s : Set α} {a : α} (ha : a ∈ s) : Measure.dirac a sᶜ = 0 :=
  measure_mono_null (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr ha))
    (by rw [Measure.dirac_apply' _ (measurableSet_singleton _).compl]; simp)

private lemma mem_support_dirac_add_right {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (x : α) (μ : Measure α) : x ∈ (μ + Measure.dirac x).support := by
  rw [Measure.mem_support_iff_forall]; intro W hW
  simp only [add_apply, Measure.dirac_apply_of_mem (mem_of_mem_nhds hW)]; positivity

private lemma fin2_isTimelike_of_charpoly
    {A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)} {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hne : r ≠ s)
    (hcp : (A ∘L B).paddedCharpoly 2 =
      (Polynomial.X - Polynomial.C (r : ℂ)) * (Polynomial.X - Polynomial.C (s : ℂ))) :
    eigenvalueMultiset 1 A B = {(r : ℂ), (s : ℂ)} ∧ IsTimelike 1 A B := by
  have hroots : eigenvalueMultiset 1 A B = {(r : ℂ), (s : ℂ)} := by
    rw [eigenvalueMultiset_def, show (2 : ℕ) * 1 = 2 from rfl, hcp,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _)), Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  refine ⟨hroots, ?_⟩
  rw [isTimelike_def, isSpacelike_def, hroots]; refine ⟨fun z hz ↦ ?_, fun h ↦ hne ?_⟩
  · simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> simp
  · simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg hs] using
      h (r : ℂ) (by simp) (s : ℂ) (by simp)

private lemma fin2_e0_halfDiag_timelike :
    let b := EuclideanSpace.basisFun (Fin 2) ℂ
    let v₁ : EuclideanSpace ℂ (Fin 2) := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (b 0 + b 1)
    let x₁ := InnerProductSpace.rankOne ℂ (b 0) (b 0)
    let x₂ := InnerProductSpace.rankOne ℂ v₁ v₁
    IsTimelike 1 x₁ x₂ ∧ IsTimelike 1 x₂ x₂ := by
  let E := EuclideanSpace ℂ (Fin 2); let b := EuclideanSpace.basisFun (Fin 2) ℂ
  let v₀ : E := b 0; let v₁ : E := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (b 0 + b 1)
  let x₁ := InnerProductSpace.rankOne ℂ v₀ v₀; let x₂ := InnerProductSpace.rankOne ℂ v₁ v₁
  obtain ⟨hb00, _, hb01, _⟩ := fin2_onb_inner b
  have hv01 : ⟪v₀, v₁⟫_ℂ = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    simp [v₀, v₁, inner_smul_right, inner_add_right, hb01]
  have hv10 : ⟪v₁, v₀⟫_ℂ = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hv01, Complex.conj_ofReal]
  have hv1b1 : ⟪v₁, b 1⟫_ℂ = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    simp [v₁, inner_smul_left, inner_add_left, hb01]
  have hx2_0 : x₂ (b 0) = (1 / 2 : ℂ) • (b 0 + b 1) := by
    change x₂ v₀ = _; rw [InnerProductSpace.rankOne_apply, hv10, smul_smul, fin2_sqrt2_inv_sq]
  have hx2_1 : x₂ (b 1) = (1 / 2 : ℂ) • (b 0 + b 1) := by
    rw [InnerProductSpace.rankOne_apply, hv1b1, smul_smul, fin2_sqrt2_inv_sq]
  have hx1_add : x₁ (b 0 + b 1) = b 0 := by
    change ⟪b 0, b 0 + b 1⟫_ℂ • b 0 = b 0
    rw [inner_add_right, hb00, hb01, add_zero, one_smul]
  have hmat12 := fin2_toMatrix_eq_of_apply b (x₁ ∘L x₂) (a := (1 / 2 : ℂ)) (c := (1 / 2 : ℂ))
    (d := 0) (e := 0)
    (by rw [ContinuousLinearMap.comp_apply, hx2_0, map_smul, hx1_add, zero_smul, add_zero])
    (by rw [ContinuousLinearMap.comp_apply, hx2_1, map_smul, hx1_add, zero_smul, add_zero])
  have hmat22 : LinearMap.toMatrix b.toBasis b.toBasis (x₂ ∘L x₂).toLinearMap =
      Matrix.of ![![(1 / 2 : ℂ), (1 / 2 : ℂ)], ![(1 / 2 : ℂ), (1 / 2 : ℂ)]] := by
    rw [show x₂ ∘L x₂ = x₂ by
      ext1 w; change ⟪v₁, ⟪v₁, w⟫_ℂ • v₁⟫_ℂ • v₁ = ⟪v₁, w⟫_ℂ • v₁
      rw [inner_smul_right, fin2_halfDiagVec_norm.1, mul_one]]
    exact fin2_toMatrix_eq_of_apply b x₂ (by rw [hx2_0, smul_add]) (by rw [hx2_1, smul_add])
  refine ⟨(fin2_isTimelike_of_charpoly (r := 0) (s := 1 / 2)
      le_rfl (by norm_num) (by norm_num) ?_).2,
    (fin2_isTimelike_of_charpoly (r := 0) (s := 1) le_rfl zero_le_one zero_ne_one ?_).2⟩
  · rw [fin2_paddedCharpoly_eq, hmat12, Matrix.charpoly_fin_two]
    simp only [Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.det_fin_two, add_zero, mul_zero, sub_self, map_zero,
      Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]; ring
  · rw [fin2_paddedCharpoly_eq, hmat22, Matrix.charpoly_fin_two]
    simp only [Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.det_fin_two, sub_self, map_zero, add_zero,
      Complex.ofReal_zero, Complex.ofReal_one]
    rw [show (1 / 2 : ℂ) + 1 / 2 = 1 by norm_num, map_one]; ring

end PrivateHelpers

section SubsystemMeasures

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Subsystem measure** $\rho_{\omega_A}$ (`def:subsystem`, `main.tex:707-711`). -/
def subsystemMeasure [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (n : ℕ)
    (cfs : CausalFermionSystem H n) (P : Submodule ℂ H) [P.HasOrthogonalProjection] :
    Measure (H →L[ℂ] H) := cfs.measure.withDensity fun x ↦
  ENNReal.ofReal ((1 / (2 * (n : ℝ))) * (P.starProjection ∘L spinProjection x).operatorTrace.re)

theorem subsystemMeasure_def [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (n : ℕ)
    (cfs : CausalFermionSystem H n) (P : Submodule ℂ H) [P.HasOrthogonalProjection] :
    subsystemMeasure n cfs P = cfs.measure.withDensity fun x ↦ ENNReal.ofReal
      ((1 / (2 * (n : ℝ))) * (P.starProjection ∘L spinProjection x).operatorTrace.re) :=
  show subsystemMeasure n cfs P = _ from by rw [subsystemMeasure]

/-- **One-particle measure** $\rho_u$ (`main.tex:718-720`). -/
def oneParticleMeasure [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (u : H) : Measure (H →L[ℂ] H) :=
  cfs.measure.withDensity fun x ↦
    ENNReal.ofReal ((1 / (2 * (n : ℝ))) * ‖physicalWaveFunction u x‖ ^ 2)

theorem oneParticleMeasure_def [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (u : H) :
    oneParticleMeasure cfs u = cfs.measure.withDensity fun x ↦
      ENNReal.ofReal ((1 / (2 * (n : ℝ))) * ‖physicalWaveFunction u x‖ ^ 2) :=
  show oneParticleMeasure cfs u = _ from by rw [oneParticleMeasure]

/-- **Subsystem spacetime** $M_{\omega_A} := \mathrm{supp}\,\rho_{\omega_A}$
(`def:subsystem`, `main.tex:712-715`). -/
def subsystemSpacetime [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (n : ℕ)
    (cfs : CausalFermionSystem H n) (P : Submodule ℂ H) [P.HasOrthogonalProjection] :
    Set (H →L[ℂ] H) := (subsystemMeasure n cfs P).support

theorem subsystemSpacetime_def [CompleteSpace H] [TopologicalSpace.SeparableSpace H] (n : ℕ)
    (cfs : CausalFermionSystem H n) (P : Submodule ℂ H) [P.HasOrthogonalProjection] :
    subsystemSpacetime n cfs P = (subsystemMeasure n cfs P).support :=
  show subsystemSpacetime n cfs P = _ from by rw [subsystemSpacetime]

theorem isClosed_subsystemSpacetime [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    (n : ℕ) (cfs : CausalFermionSystem H n) (P : Submodule ℂ H) [P.HasOrthogonalProjection] :
    IsClosed (subsystemSpacetime n cfs P) := by
  rw [subsystemSpacetime_def n cfs P]; exact Measure.isClosed_support

/-- **One-particle spacetime** $M_u := \mathrm{supp}\,\rho_u$ (`main.tex:718-720`). -/
def oneParticleSpacetime [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (u : H) : Set (H →L[ℂ] H) :=
  (oneParticleMeasure cfs u).support

theorem oneParticleSpacetime_def [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (u : H) :
    oneParticleSpacetime cfs u = (oneParticleMeasure cfs u).support :=
  show oneParticleSpacetime cfs u = _ from by rw [oneParticleSpacetime]

theorem isClosed_oneParticleSpacetime [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {n : ℕ} (cfs : CausalFermionSystem H n) (u : H) : IsClosed (oneParticleSpacetime cfs u) := by
  rw [oneParticleSpacetime_def cfs u]; exact Measure.isClosed_support

theorem subsystemMeasure_absolutelyContinuous [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (n : ℕ) (cfs : CausalFermionSystem H n)
    (P : Submodule ℂ H) [P.HasOrthogonalProjection] :
    subsystemMeasure n cfs P ≪ cfs.measure := by
  rw [subsystemMeasure_def n cfs P]; exact withDensity_absolutelyContinuous _ _

theorem oneParticleMeasure_absolutelyContinuous [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (cfs : CausalFermionSystem H n) (u : H) :
    oneParticleMeasure cfs u ≪ cfs.measure := by
  rw [oneParticleMeasure_def cfs u]; exact withDensity_absolutelyContinuous _ _

theorem subsystemSpacetime_subset_spacetime [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (n : ℕ) (cfs : CausalFermionSystem H n)
    (P : Submodule ℂ H) [P.HasOrthogonalProjection] :
    subsystemSpacetime n cfs P ⊆ cfs.spacetime := by
  rw [subsystemSpacetime_def, CausalFermionSystem.spacetime_def]
  exact (subsystemMeasure_absolutelyContinuous n cfs P).support_mono

theorem oneParticleSpacetime_subset_spacetime [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (cfs : CausalFermionSystem H n) (u : H) :
    oneParticleSpacetime cfs u ⊆ cfs.spacetime := by
  rw [oneParticleSpacetime_def, CausalFermionSystem.spacetime_def]
  exact (oneParticleMeasure_absolutelyContinuous cfs u).support_mono

private lemma oneParticleMeasure_eq_zero_of_ae [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (cfs : CausalFermionSystem H n) {u : H}
    {V : Set (H →L[ℂ] H)} (hV : MeasurableSet V)
    (hae : ∀ᵐ x ∂(cfs.measure.restrict V), physicalWaveFunction u x = 0) :
    oneParticleMeasure cfs u V = 0 := by
  rw [oneParticleMeasure_def, withDensity_apply _ hV]
  have h0 : (fun x ↦ ENNReal.ofReal ((1 / (2 * (n : ℝ))) * ‖physicalWaveFunction u x‖ ^ 2)) =ᵐ[
      cfs.measure.restrict V] fun _ ↦ (0 : ℝ≥0∞) := by
    filter_upwards [hae] with x hx; simp [hx]
  rw [lintegral_congr_ae h0, lintegral_zero]

private lemma notMem_oneParticleSpacetime_of_open [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (cfs : CausalFermionSystem H n) {u : H}
    {x : H →L[ℂ] H} {V : Set (H →L[ℂ] H)} (hV : IsOpen V) (hxV : x ∈ V)
    (hae : ∀ᵐ y ∂(cfs.measure.restrict V), physicalWaveFunction u y = 0) :
    x ∉ oneParticleSpacetime cfs u := fun hxM ↦ by
  rw [oneParticleSpacetime_def, Measure.mem_support_iff_forall] at hxM
  exact (hxM V (hV.mem_nhds hxV)).ne' (oneParticleMeasure_eq_zero_of_ae cfs hV.measurableSet hae)

private lemma span_singleton_starProjection_eq {u : H} (hu : ‖u‖ = 1)
    [(Submodule.span ℂ {u}).HasOrthogonalProjection] :
    (Submodule.span ℂ {u}).starProjection = InnerProductSpace.rankOne ℂ u u := by
  ext1 w; rw [Submodule.starProjection_singleton, InnerProductSpace.rankOne_apply, hu]; simp

/-- For `‖u‖ = 1`, `oneParticleMeasure cfs u` equals `subsystemMeasure n cfs (ℂ ∙ u)`. -/
theorem oneParticleMeasure_eq_subsystemMeasure [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (cfs : CausalFermionSystem H n)
    {u : H} (hu : ‖u‖ = 1) [(Submodule.span ℂ {u}).HasOrthogonalProjection] :
    oneParticleMeasure cfs u = subsystemMeasure n cfs (Submodule.span ℂ {u}) := by
  rw [oneParticleMeasure_def cfs u, subsystemMeasure_def n cfs (Submodule.span ℂ {u})]
  congr 1; funext x; congr 2
  have hcomp : (Submodule.span ℂ {u}).starProjection ∘L spinProjection x =
      InnerProductSpace.rankOne ℂ u (spinProjection x u) := by
    rw [span_singleton_starProjection_eq hu]; ext1 w
    simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.rankOne_apply]
    rw [symm_inner_of_isSelfAdjoint (isSelfAdjoint_spinProjection x) u w]
  rw [hcomp, ContinuousLinearMap.operatorTrace_rankOne,
    symm_inner_of_isSelfAdjoint (isSelfAdjoint_spinProjection x) u u, spinProjection_def,
    ContinuousLinearMap.inner_rangeStarProjection_self x u, ← spinProjection_def,
    ← physicalWaveFunction_def, ← Complex.ofReal_pow, Complex.ofReal_re]

theorem oneParticleSpacetime_eq_subsystemSpacetime [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (cfs : CausalFermionSystem H n)
    {u : H} (hu : ‖u‖ = 1) [(Submodule.span ℂ {u}).HasOrthogonalProjection] :
    oneParticleSpacetime cfs u = subsystemSpacetime n cfs (Submodule.span ℂ {u}) := by
  rw [oneParticleSpacetime_def, subsystemSpacetime_def,
    oneParticleMeasure_eq_subsystemMeasure cfs hu]

/-- Agreement of `subsystemMeasure` with `(expectationValue n P (positionObservable cfs U)).re`
on measurable finite-measure sets `U` for any closed subspace `P` (`def:subsystem`,
`main.tex:707-711`). -/
theorem subsystemMeasure_apply_eq_expectationValue [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] (n : ℕ) (cfs : CausalFermionSystem H n)
    (P : Submodule ℂ H) [P.HasOrthogonalProjection]
    {U : Set (H →L[ℂ] H)} (hU_meas : MeasurableSet U) (hU_fin : cfs.measure U < ⊤) :
    subsystemMeasure n cfs P U =
      ENNReal.ofReal (expectationValue n P (positionObservable cfs U)).re := by
  let _ := exists_hilbertBasis ℂ H
  let b := (exists_hilbertBasis ℂ H).choose_spec.choose
  let _ : Countable _ := countable_of_orthonormal_of_separableSpace b.orthonormal
  let T := positionObservable cfs U
  have hT_tc := positionObservable_mem_traceClass cfs hU_fin
  have hT_fin : T.nuclearENorm < ∞ := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at hT_tc
  have hcomp_tc : P.starProjection ∘L T ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hT_fin P.starProjection
  have htriple_tc : P.starProjection ∘L T ∘L P.starProjection ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    have hcomp_lt := hcomp_tc
    rw [TauCeti.OperatorGauge.mem_finiteSubmodule, TauCeti.OperatorIdealFamily.operatorGauge_apply,
      TauCeti.OperatorIdealFamily.gauge_traceClass] at hcomp_lt ⊢
    simpa [ContinuousLinearMap.comp_assoc] using
      (ContinuousLinearMap.nuclearENorm_comp_comp_le (ContinuousLinearMap.id ℂ H)
        (P.starProjection ∘L T) P.starProjection).trans_lt
        (ENNReal.mul_lt_top (ENNReal.mul_lt_top eNorm_lt_top hcomp_lt) eNorm_lt_top)
  have hPP : P.starProjection ∘L P.starProjection = P.starProjection := by
    simpa [IsIdempotentElem, ContinuousLinearMap.mul_def] using P.isIdempotentElem_starProjection
  have hPsa : IsSelfAdjoint P.starProjection := isSelfAdjoint_starProjection P
  have hsymm_T : ∀ i,
      ⟪b i, (P.starProjection ∘L T ∘L P.starProjection) (b i)⟫_ℂ =
        ⟪P.starProjection (b i), T (P.starProjection (b i))⟫_ℂ := fun i ↦ by
    simp only [ContinuousLinearMap.comp_apply]
    exact (hPsa.isSymmetric (b i) _).symm
  have hdiag_T : ∀ i, ⟪P.starProjection (b i), T (P.starProjection (b i))⟫_ℂ =
      ((∫ x in U, ‖physicalWaveFunction (P.starProjection (b i)) x‖ ^ 2 ∂cfs.measure : ℝ) : ℂ) :=
    fun i ↦ by
      rw [inner_positionObservable_eq_integral cfs hU_fin (P.starProjection (b i))]
      have hpow : (fun x : H →L[ℂ] H ↦
          (‖physicalWaveFunction (P.starProjection (b i)) x‖ ^ 2 : ℂ)) =
          fun x ↦ ((‖physicalWaveFunction (P.starProjection (b i)) x‖ ^ 2 : ℝ) : ℂ) := by
        ext x; simp
      rw [hpow]; exact integral_ofReal
  have htr_T : (P.starProjection ∘L T).operatorTrace =
      ∑' i, ((∫ x in U,
        ‖physicalWaveFunction (P.starProjection (b i)) x‖ ^ 2 ∂cfs.measure : ℝ) : ℂ) := by
    calc (P.starProjection ∘L T).operatorTrace
        = ((P.starProjection ∘L P.starProjection) ∘L T).operatorTrace := by rw [hPP]
      _ = (P.starProjection ∘L (P.starProjection ∘L T)).operatorTrace := by
            rw [ContinuousLinearMap.comp_assoc]
      _ = ((P.starProjection ∘L T) ∘L P.starProjection).operatorTrace :=
            ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hcomp_tc P.starProjection
      _ = (P.starProjection ∘L T ∘L P.starProjection).operatorTrace := by
            rw [ContinuousLinearMap.comp_assoc]
      _ = ∑' i, ⟪b i, (P.starProjection ∘L T ∘L P.starProjection) (b i)⟫_ℂ :=
            (ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
              htriple_tc b).symm
      _ = ∑' i, ((∫ x in U,
            ‖physicalWaveFunction (P.starProjection (b i)) x‖ ^ 2 ∂cfs.measure : ℝ) : ℂ) :=
            tsum_congr fun i ↦ (hsymm_T i).trans (hdiag_T i)
  have hs_T : Summable fun i ↦
      ∫ x in U, (1 / (2 * (n : ℝ))) *
        ‖physicalWaveFunction (P.starProjection (b i)) x‖ ^ 2 ∂cfs.measure := by
    have hdiag := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass htriple_tc b
    rw [ContinuousLinearMap.hasSummableDiagonalTrace_iff] at hdiag
    have hre := Complex.reCLM.summable (hdiag.congr fun i ↦ (hsymm_T i).trans (hdiag_T i))
    have hre' : Summable fun i ↦
        ∫ x in U, ‖physicalWaveFunction (P.starProjection (b i)) x‖ ^ 2 ∂cfs.measure := by
      simpa [Complex.reCLM_apply, Complex.ofReal_re] using hre
    simpa [integral_const_mul] using hre'.mul_left (1 / (2 * (n : ℝ)))
  have hre_exp : (expectationValue n P T).re =
      ∑' i, ∫ x in U, (1 / (2 * (n : ℝ))) *
        ‖physicalWaveFunction (P.starProjection (b i)) x‖ ^ 2 ∂cfs.measure := by
    rw [expectationValue_def, htr_T]
    have hs_C : Summable fun i ↦ ((∫ x in U,
        ‖physicalWaveFunction (P.starProjection (b i)) x‖ ^ 2 ∂cfs.measure : ℝ) : ℂ) := by
      have hdiag := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass htriple_tc b
      rw [ContinuousLinearMap.hasSummableDiagonalTrace_iff] at hdiag
      exact hdiag.congr fun i ↦ (hsymm_T i).trans (hdiag_T i)
    rw [← Complex.ofReal_tsum]
    have hcoeff : (1 / (2 * (n : ℂ))) = (((1 / (2 * (n : ℝ)) : ℝ) : ℂ)) := by push_cast; rfl
    rw [hcoeff, ← Complex.ofReal_mul, Complex.ofReal_re, ← tsum_mul_left]
    exact tsum_congr fun i ↦ (integral_const_mul _ _).symm
  have hint_fn : ∀ i, Integrable (fun x : H →L[ℂ] H ↦
      (1 / (2 * (n : ℝ))) * ‖physicalWaveFunction (P.starProjection (b i)) x‖ ^ 2)
      (cfs.measure.restrict U) := fun i ↦ by
    have hsm : AEStronglyMeasurable (fun x : H →L[ℂ] H ↦
        physicalWaveFunction (P.starProjection (b i)) x) (cfs.measure.restrict U) := by
      simp_rw [physicalWaveFunction_def]
      exact (ContinuousLinearMap.apply ℂ H (P.starProjection (b i))).continuous
        |>.comp_aestronglyMeasurable (aeStronglyMeasurable_spinProjection cfs).restrict
    refine IntegrableOn.of_bound hU_fin ((hsm.norm.pow 2).const_mul _)
      ((1 / (2 * (n : ℝ))) * ‖P.starProjection (b i)‖ ^ 2) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _)), physicalWaveFunction_def,
      spinProjection_def]
    have hle : ‖x.rangeStarProjection (P.starProjection (b i))‖ ≤ ‖P.starProjection (b i)‖ :=
      (x.rangeStarProjection.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (ContinuousLinearMap.norm_rangeStarProjection_le_one x))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) (by positivity)
  have hae_meas : ∀ i, AEMeasurable (fun x : H →L[ℂ] H ↦
      ENNReal.ofReal ((1 / (2 * (n : ℝ))) *
        ‖physicalWaveFunction (P.starProjection (b i)) x‖ ^ 2))
      (cfs.measure.restrict U) := fun i ↦
    (hint_fn i).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  rw [hre_exp, ENNReal.ofReal_tsum_of_nonneg
    (fun i ↦ integral_nonneg fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _)) hs_T]
  have hstep : ∀ i, ENNReal.ofReal (∫ x in U, (1 / (2 * (n : ℝ))) *
        ‖physicalWaveFunction (P.starProjection (b i)) x‖ ^ 2 ∂cfs.measure) =
      ∫⁻ x in U, ENNReal.ofReal ((1 / (2 * (n : ℝ))) *
        ‖physicalWaveFunction (P.starProjection (b i)) x‖ ^ 2) ∂cfs.measure := fun i ↦
    ofReal_integral_eq_lintegral_ofReal (hint_fn i)
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (by positivity) (sq_nonneg _))
  simp_rw [hstep]
  rw [← lintegral_tsum hae_meas, subsystemMeasure_def, withDensity_apply _ hU_meas]
  refine lintegral_congr_ae ?_
  have hae_cfs : ∀ᵐ x ∂(cfs.measure.restrict U), x ∈ cfsOperatorSet H n := by
    have hnull : (cfs.measure.restrict U) (cfsOperatorSet H n)ᶜ = 0 :=
      le_antisymm ((Measure.restrict_apply_le _ _).trans_eq cfs.measure_compl_cfsOperatorSet) bot_le
    exact ae_iff.mpr hnull
  filter_upwards [hae_cfs] with x hx
  have hpi_fr := hasFiniteRange_spinProjection_of_mem_cfsOperatorSet hx
  have hcomp_x : P.starProjection ∘L spinProjection x ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    hasFiniteRange_mem_traceClass (hpi_fr.comp_left P.starProjection.toLinearMap)
  have htriple_x : P.starProjection ∘L spinProjection x ∘L P.starProjection ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule :=
    hasFiniteRange_mem_traceClass
      ((hpi_fr.comp_right P.starProjection.toLinearMap).comp_left P.starProjection.toLinearMap)
  have hsymm_x : ∀ i,
      ⟪b i, (P.starProjection ∘L spinProjection x ∘L P.starProjection) (b i)⟫_ℂ =
        (‖physicalWaveFunction (P.starProjection (b i)) x‖ ^ 2 : ℂ) := fun i ↦ by
    change ⟪b i, P.starProjection (spinProjection x (P.starProjection (b i)))⟫_ℂ = _
    rw [← symm_inner_of_isSelfAdjoint hPsa (b i) _, physicalWaveFunction_def, spinProjection_def,
      ContinuousLinearMap.inner_rangeStarProjection_self]
  have htr_x : (P.starProjection ∘L spinProjection x).operatorTrace =
      ∑' i, (‖physicalWaveFunction (P.starProjection (b i)) x‖ ^ 2 : ℂ) := by
    calc (P.starProjection ∘L spinProjection x).operatorTrace
        = ((P.starProjection ∘L P.starProjection) ∘L spinProjection x).operatorTrace := by rw [hPP]
      _ = (P.starProjection ∘L (P.starProjection ∘L spinProjection x)).operatorTrace := by
            rw [ContinuousLinearMap.comp_assoc]
      _ = ((P.starProjection ∘L spinProjection x) ∘L P.starProjection).operatorTrace :=
            ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass hcomp_x P.starProjection
      _ = (P.starProjection ∘L spinProjection x ∘L P.starProjection).operatorTrace := by
            rw [ContinuousLinearMap.comp_assoc]
      _ = ∑' i, ⟪b i, (P.starProjection ∘L spinProjection x ∘L P.starProjection) (b i)⟫_ℂ :=
            (ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass
              htriple_x b).symm
      _ = ∑' i, (‖physicalWaveFunction (P.starProjection (b i)) x‖ ^ 2 : ℂ) :=
            tsum_congr hsymm_x
  have hsum_x : Summable fun i ↦
      (1 / (2 * (n : ℝ))) * ‖physicalWaveFunction (P.starProjection (b i)) x‖ ^ 2 := by
    have hd := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass htriple_x b
    rw [ContinuousLinearMap.hasSummableDiagonalTrace_iff] at hd
    have hre := Complex.reCLM.summable (hd.congr hsymm_x)
    have hre' : Summable fun i ↦ ‖physicalWaveFunction (P.starProjection (b i)) x‖ ^ 2 := by
      simpa [Complex.reCLM_apply, ← Complex.ofReal_pow, Complex.ofReal_re] using hre
    exact hre'.mul_left _
  have hre_x : (P.starProjection ∘L spinProjection x).operatorTrace.re =
      ∑' i, ‖physicalWaveFunction (P.starProjection (b i)) x‖ ^ 2 := by
    have hd := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass htriple_x b
    rw [ContinuousLinearMap.hasSummableDiagonalTrace_iff] at hd
    rw [htr_x, Complex.re_tsum (hd.congr hsymm_x)]
    simp [← Complex.ofReal_pow]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (by positivity) (sq_nonneg _)) hsum_x,
    tsum_mul_left, ← hre_x]

theorem subsystemMeasure_toReal_eq_expectationValue [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (hn : 0 < n)
    (cfs : CausalFermionSystem H n) (P : Submodule ℂ H) [P.HasOrthogonalProjection]
    {U : Set (H →L[ℂ] H)} (hU_meas : MeasurableSet U) (hU_fin : cfs.measure U < ⊤) :
    (subsystemMeasure n cfs P U).toReal =
      (expectationValue n P (positionObservable cfs U)).re := by
  rw [subsystemMeasure_apply_eq_expectationValue n cfs P hU_meas hU_fin,
    ENNReal.toReal_ofReal (prop_positivity_of_spacetime_observables_one hn cfs hU_fin P).1]

theorem oneParticleMeasure_apply_eq_expectationValue [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (cfs : CausalFermionSystem H n)
    {u : H} (hu : ‖u‖ = 1) {U : Set (H →L[ℂ] H)} (hU_meas : MeasurableSet U)
    (hU_fin : cfs.measure U < ⊤) :
    oneParticleMeasure cfs u U = ENNReal.ofReal
      (expectationValue n (Submodule.span ℂ {u}) (positionObservable cfs U)).re := by
  have _ := Submodule.HasOrthogonalProjection.ofCompleteSpace (Submodule.span ℂ {u})
  rw [oneParticleMeasure_eq_subsystemMeasure cfs hu]
  exact subsystemMeasure_apply_eq_expectationValue n cfs _ hU_meas hU_fin

theorem oneParticleMeasure_toReal_eq_expectationValue [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (cfs : CausalFermionSystem H n)
    {u : H} (hu : ‖u‖ = 1) {U : Set (H →L[ℂ] H)} (hU_meas : MeasurableSet U)
    (hU_fin : cfs.measure U < ⊤) :
    (oneParticleMeasure cfs u U).toReal =
      (expectationValue n (Submodule.span ℂ {u}) (positionObservable cfs U)).re := by
  rw [oneParticleMeasure_apply_eq_expectationValue cfs hu hU_meas hU_fin,
    ENNReal.toReal_ofReal (prop_positivity_of_spacetime_observables_one_particle cfs hU_fin hu).1]

private lemma aemeasurable_oneParticleDensity [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (cfs : CausalFermionSystem H n) (u : H)
    (U : Set (H →L[ℂ] H)) :
    AEMeasurable (fun x : H →L[ℂ] H ↦
      ENNReal.ofReal ((1 / (2 * (n : ℝ))) * ‖physicalWaveFunction u x‖ ^ 2))
      (cfs.measure.restrict U) := by
  have hsm : AEStronglyMeasurable (fun x : H →L[ℂ] H ↦ physicalWaveFunction u x)
      (cfs.measure.restrict U) := by
    simp_rw [physicalWaveFunction_def]
    exact (ContinuousLinearMap.apply ℂ H u).continuous.comp_aestronglyMeasurable
      (aeStronglyMeasurable_spinProjection cfs).restrict
  exact (hsm.norm.aemeasurable.pow_const 2 |>.const_mul _).ennreal_ofReal

end SubsystemMeasures

section Superposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Spacetime superposition, measure decomposition over any Hilbert basis**
(`prop:superposition` part 1, `main.tex:726`): for `0 < n` and measurable
`U ⊆ cfsRegularSet H n`, `∑' i, oneParticleMeasure cfs (b i) U = cfs.measure U`. -/
theorem prop_superposition_measure_tsum [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (hn : 0 < n)
    (cfs : CausalFermionSystem H n) {ι : Type*} (b : HilbertBasis ι ℂ H)
    {U : Set (H →L[ℂ] H)} (hU_meas : MeasurableSet U) (hU_sub : U ⊆ cfsRegularSet H n) :
    ∑' i : ι, oneParticleMeasure cfs (b i) U = cfs.measure U := by
  let _ : Countable ι := countable_of_orthonormal_of_separableSpace b.orthonormal
  simp_rw [oneParticleMeasure_def, withDensity_apply _ hU_meas]
  rw [← lintegral_tsum fun i ↦ aemeasurable_oneParticleDensity cfs (b i) U]
  have hcongr : (fun x : H →L[ℂ] H ↦ ∑' i : ι,
      ENNReal.ofReal ((1 / (2 * (n : ℝ))) * ‖physicalWaveFunction (b i) x‖ ^ 2)) =ᵐ[
      cfs.measure.restrict U] fun _ ↦ (1 : ℝ≥0∞) := by
    filter_upwards [ae_restrict_mem hU_meas] with x hx
    have hpi_tc := hasFiniteRange_mem_traceClass
      (hasFiniteRange_spinProjection_of_mem_cfsOperatorSet
        (cfsRegularSet_subset_cfsOperatorSet H n (hU_sub hx)))
    have hdiag := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass hpi_tc b
    rw [ContinuousLinearMap.hasSummableDiagonalTrace_iff] at hdiag
    have hterm : ∀ i : ι,
        ⟪b i, spinProjection x (b i)⟫_ℂ = (‖physicalWaveFunction (b i) x‖ ^ 2 : ℂ) := fun i ↦ by
      rw [physicalWaveFunction_def, spinProjection_def,
        ContinuousLinearMap.inner_rangeStarProjection_self]
    have hsum_sc : Summable fun i : ι ↦
        (1 / (2 * (n : ℝ))) * ‖physicalWaveFunction (b i) x‖ ^ 2 := by
      have hre := Complex.reCLM.summable
        (by simpa [← Complex.ofReal_pow] using hdiag.congr hterm :
          Summable fun i : ι ↦ ((‖physicalWaveFunction (b i) x‖ ^ 2 : ℝ) : ℂ))
      simp only [Complex.reCLM_apply, Complex.ofReal_re] at hre; exact hre.mul_left _
    have htr : (∑' i : ι, ⟪b i, spinProjection x (b i)⟫_ℂ) = (2 * n : ℂ) := by
      rw [ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hpi_tc b,
        operatorTrace_spinProjection_of_mem_cfsRegularSet (hU_sub hx)]
    have hre : (∑' i : ι, ‖physicalWaveFunction (b i) x‖ ^ 2) = 2 * (n : ℝ) := by
      have h := congrArg Complex.re htr; rw [Complex.re_tsum hdiag] at h
      simpa [hterm, ← Complex.ofReal_pow, Complex.ofReal_re] using h
    have hsum_eq : ∑' i : ι, (1 / (2 * (n : ℝ))) * ‖physicalWaveFunction (b i) x‖ ^ 2 = 1 := by
      rw [tsum_mul_left, hre]; field_simp [Nat.cast_ne_zero.mpr hn.ne']
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ mul_nonneg (by positivity) (sq_nonneg _))
      hsum_sc, hsum_eq, ENNReal.ofReal_one]
  rw [lintegral_congr_ae hcongr, lintegral_const,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, one_mul]

/-- **Spacetime superposition, finite-dimensional measure sum** (`prop:superposition` part 1). -/
theorem prop_superposition_measure_sum [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (hn : 0 < n)
    (cfs : CausalFermionSystem H n) {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℂ H)
    {U : Set (H →L[ℂ] H)} (hU_meas : MeasurableSet U) (hU_sub : U ⊆ cfsRegularSet H n) :
    ∑ i : ι, oneParticleMeasure cfs (u i) U = cfs.measure U := by
  have h := prop_superposition_measure_tsum hn cfs u.toHilbertBasis hU_meas hU_sub
  rw [tsum_fintype] at h; simpa [OrthonormalBasis.coe_toHilbertBasis] using h

/-- **Spacetime superposition, finite-dimensional expectation-value sum** (`prop:superposition`
part 1, `main.tex:726`). -/
theorem prop_superposition_expectationValue_sum [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (hn : 0 < n)
    (cfs : CausalFermionSystem H n) {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℂ H)
    {U : Set (H →L[ℂ] H)} (hU_meas : MeasurableSet U) (hU_sub : U ⊆ cfsRegularSet H n)
    (hU_fin : cfs.measure U < ⊤) :
    ∑ i : ι, expectationValue n (Submodule.span ℂ {u i}) (positionObservable cfs U) =
      (cfs.measure.real U : ℂ) := by
  have hmeas := prop_superposition_measure_sum hn cfs u hU_meas hU_sub
  have hfin : ∀ i ∈ (Finset.univ : Finset ι), oneParticleMeasure cfs (u i) U ≠ ⊤ := fun i _ ↦
    ((Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ i) |>.trans_eq hmeas).trans_lt
      hU_fin).ne
  apply Complex.ext
  · calc (∑ i : ι, expectationValue n (Submodule.span ℂ {u i}) (positionObservable cfs U)).re
        = ∑ i : ι, (oneParticleMeasure cfs (u i) U).toReal := by
            rw [Complex.re_sum]
            exact Finset.sum_congr rfl fun i _ ↦
              (oneParticleMeasure_toReal_eq_expectationValue cfs
                (u.orthonormal.norm_eq_one i) hU_meas hU_fin).symm
      _ = (∑ i : ι, oneParticleMeasure cfs (u i) U).toReal := (ENNReal.toReal_sum hfin).symm
      _ = (cfs.measure.real U : ℂ).re := by rw [hmeas]; rfl
  · simp [fun i ↦ (prop_positivity_of_spacetime_observables_one_particle cfs hU_fin
      (u.orthonormal.norm_eq_one i)).2]

end Superposition

section ErrataItem2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Errata Item 2, finite-dimensional counterexample** (`prop:superposition` part 2,
`main.tex:727, 741-744`): `cfs.measure = Measure.dirac 0` gives `⋃ i, M_i = ∅ ≠ {0} = M`. -/
theorem errata_superposition_two_disproof_zero_op :
    ∃ (cfs : CausalFermionSystem (EuclideanSpace ℂ (Fin 2)) 1)
      (u : OrthonormalBasis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))),
      IsProbabilityMeasure cfs.measure ∧
      (0 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∈ cfs.spacetime ∧
      ⋃ i : Fin 2, oneParticleSpacetime cfs (u i) = ∅ ∧
      ⋃ i : Fin 2, oneParticleSpacetime cfs (u i) ≠ cfs.spacetime := by
  let E := EuclideanSpace ℂ (Fin 2); let u := EuclideanSpace.basisFun (Fin 2) ℂ
  let cfs : CausalFermionSystem E 1 :=
    { measure := Measure.dirac (0 : E →L[ℂ] E)
      measure_compl_cfsOperatorSet :=
        measure_dirac_compl_eq_zero_of_mem (zero_mem_cfsOperatorSet E 1) }
  have hprob : IsProbabilityMeasure cfs.measure := by
    change IsProbabilityMeasure (Measure.dirac (0 : E →L[ℂ] E))
    infer_instance
  have hsp0 : (0 : E →L[ℂ] E) ∈ cfs.spacetime := by
    rw [CausalFermionSystem.spacetime_def, Measure.mem_support_iff_forall]
    intro s hs; rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hs)]; exact one_pos
  have hzero_meas : ∀ i : Fin 2, oneParticleMeasure cfs (u i) = 0 := fun i ↦ by
    ext s hs; simp only [FunLike.coe_zero, Pi.zero_apply]
    refine oneParticleMeasure_eq_zero_of_ae cfs hs ?_
    have hsupp : ∀ᵐ x ∂cfs.measure, x = (0 : E →L[ℂ] E) := by
      rw [ae_iff]; change Measure.dirac (0 : E →L[ℂ] E) ({(0 : E →L[ℂ] E)}ᶜ) = 0
      exact measure_dirac_compl_eq_zero_of_mem rfl
    filter_upwards [ae_restrict_of_ae hsupp] with x hx
    rw [hx, physicalWaveFunction_def, spinProjection_def,
      ContinuousLinearMap.rangeStarProjection_zero]; simp
  have hempty : ⋃ i : Fin 2, oneParticleSpacetime cfs (u i) = ∅ := by
    ext x; simp [oneParticleSpacetime_def, hzero_meas]
  exact ⟨cfs, u, hprob, hsp0, hempty, fun heq ↦ absurd hsp0 (by rw [← heq, hempty]; simp)⟩

/-- **Errata Item 2, infinite-dimensional regular counterexample** (`prop:superposition` part 2,
`main.tex:727, 741-744`): on `lp (fun _ : ℕ ↦ ℂ) 2`, regular operators
`x_k = (k + 1)⁻¹ • (|b_{2k}⟩⟨b_{2k}| - |b_{2k+1}⟩⟨b_{2k+1}|)` with `ρ = ∑ 2^{-(k+1)} δ_{x_k}`
satisfy `ρ (cfsRegularSet H 1)ᶜ = 0` and `ρ {0} = 0`, yet `0 ∈ M \ ⋃ i, M_i`. -/
theorem errata_superposition_two_disproof_infinite_dim :
    have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℂ) 2) :=
      lp.separableSpace (by norm_num)
    ∃ (cfs : CausalFermionSystem (lp (fun _ : ℕ ↦ ℂ) 2) 1)
      (b : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2)),
      IsProbabilityMeasure cfs.measure ∧
      cfs.measure (cfsRegularSet (lp (fun _ : ℕ ↦ ℂ) 2) 1)ᶜ = 0 ∧
      cfs.measure {(0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)} = 0 ∧
      (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∈ cfs.spacetime ∧
      (0 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) ∉
        ⋃ i : ℕ, oneParticleSpacetime cfs (b i) ∧
      ⋃ i : ℕ, oneParticleSpacetime cfs (b i) ≠ cfs.spacetime := by
  let H₀ := lp (fun _ : ℕ ↦ ℂ) 2
  have _ : TopologicalSpace.SeparableSpace H₀ := lp.separableSpace (by norm_num)
  let b : HilbertBasis ℕ ℂ H₀ := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H₀)
  let x : ℕ → H₀ →L[ℂ] H₀ := fun k ↦ ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) •
    (InnerProductSpace.rankOne ℂ (b (2 * k)) (b (2 * k)) -
      InnerProductSpace.rankOne ℂ (b (2 * k + 1)) (b (2 * k + 1)))
  have hx_apply (k : ℕ) (w : H₀) : x k w = ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) •
      (⟪b (2 * k), w⟫_ℂ • b (2 * k) - ⟪b (2 * k + 1), w⟫_ℂ • b (2 * k + 1)) := by
    simp [x, InnerProductSpace.rankOne_apply]
  have horth := orthonormal_iff_ite.mp b.orthonormal
  have hbb (i : ℕ) : ⟪b i, b i⟫_ℂ = 1 := by rw [horth]; simp
  have hbij {i j : ℕ} (h : i ≠ j) : ⟪b i, b j⟫_ℂ = 0 := by
    rw [horth, ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
  have hinner1 (k : ℕ) : ⟪b (2 * k), x k (b (2 * k))⟫_ℂ = ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) := by
    rw [hx_apply, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right, hbb,
      hbij (by omega)]; simp
  have hx_reg : ∀ k : ℕ, x k ∈ cfsRegularSet H₀ 1 := fun k ↦ by
    have hSA : IsSelfAdjoint (x k) := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro u v
      change ⟪x k u, v⟫_ℂ = ⟪u, x k v⟫_ℂ
      simp only [hx_apply, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
        Complex.conj_ofReal, inner_conj_symm]; ring
    have hsub : LinearMap.range (x k).toLinearMap ≤
        Submodule.span ℂ (Set.range ![b (2 * k), b (2 * k + 1)]) := fun _ ⟨w, hw⟩ ↦ by
      rw [← hw]; change x k w ∈ _; rw [hx_apply]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
    have _ : FiniteDimensional ℂ (Submodule.span ℂ (Set.range ![b (2 * k), b (2 * k + 1)])) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    have hFR : (x k).toLinearMap.HasFiniteRange := hasFiniteRange_of_range_le hsub
    have _ := ContinuousLinearMap.finiteDimensional_range_of_hasFiniteRange hFR
    have hdim_le : Module.finrank ℂ (LinearMap.range (x k).toLinearMap) ≤ 2 :=
      (Submodule.finrank_mono hsub).trans ((finrank_range_le_card _).trans (by simp))
    have hinner2 : ⟪b (2 * k + 1), x k (b (2 * k + 1))⟫_ℂ =
        ((-(1 / ((k : ℝ) + 1)) : ℝ) : ℂ) := by
      rw [hx_apply, inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right, hbb,
        hbij (by omega)]; simp
    have hp := (one_le_eigenvalueCount_of_inner hSA hFR (b.orthonormal.norm_eq_one _)
      (hinner1 k)).1 (by positivity)
    have hn := (one_le_eigenvalueCount_of_inner hSA hFR (b.orthonormal.norm_eq_one _) hinner2).2
      (neg_neg_iff_pos.mpr (by positivity))
    have hsum :=
      ContinuousLinearMap.finrank_range_eq_posEigenvalueCount_add_negEigenvalueCount hSA hFR
    exact (mem_cfsRegularSet_iff _ _ _).mpr ⟨hSA, hFR, by omega, by omega⟩
  have hx_ne0 : ∀ k : ℕ, x k ≠ 0 := fun k h0 ↦ by
    have hre :=
      congrArg Complex.re (congrArg (fun L : H₀ →L[ℂ] H₀ ↦ ⟪b (2 * k), L (b (2 * k))⟫_ℂ) h0)
    rw [hinner1 k, zero_apply, inner_zero_right, Complex.ofReal_re, Complex.zero_re] at hre
    exact (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)).ne' hre
  have hx_tendsto : Filter.Tendsto x Filter.atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun k hk ↦ ?_⟩; rw [dist_zero_right]
    have hr1 : ∀ u : H₀, ‖u‖ = 1 → ‖InnerProductSpace.rankOne ℂ u u‖ ≤ 1 := fun u hu ↦
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
        rw [InnerProductSpace.rankOne_apply, norm_smul, hu, mul_one, one_mul]
        exact (norm_inner_le_norm u w).trans_eq (by rw [hu, one_mul])
    have hle : ‖x k‖ ≤ 2 / ((k : ℝ) + 1) := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc (1 / ((k : ℝ) + 1)) * ‖InnerProductSpace.rankOne ℂ (b (2 * k)) (b (2 * k)) -
              InnerProductSpace.rankOne ℂ (b (2 * k + 1)) (b (2 * k + 1))‖
          ≤ (1 / ((k : ℝ) + 1)) * (1 + 1) := by
              gcongr
              exact (norm_sub_le _ _).trans (add_le_add (hr1 _ (b.orthonormal.norm_eq_one _))
                (hr1 _ (b.orthonormal.norm_eq_one _)))
        _ = 2 / ((k : ℝ) + 1) := by ring
    have hN' : 2 / ε < (k : ℝ) + 1 := hN.trans_le (le_trans (Nat.cast_le.mpr hk) (by linarith))
    exact hle.trans_lt ((div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
      (by calc (2 : ℝ) = ε * (2 / ε) := by field_simp [hε.ne']
        _ < ε * ((k : ℝ) + 1) := mul_lt_mul_of_pos_left hN' hε))
  let ρ : Measure (H₀ →L[ℂ] H₀) :=
    Measure.sum fun k : ℕ ↦ ((2⁻¹ : ℝ≥0∞) ^ (k + 1)) • Measure.dirac (x k)
  have hρ_univ : ρ Set.univ = 1 := by
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, ENNReal.tsum_geometric_add_one]
    norm_num; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hcompl_range : ρ (Set.range x)ᶜ = 0 := by
    have hm : MeasurableSet (Set.range x) := by
      rw [show Set.range x = ⋃ k : ℕ, {x k} by ext y; simp [eq_comm]]
      exact MeasurableSet.iUnion fun k ↦ measurableSet_singleton (x k)
    rw [Measure.sum_apply _ hm.compl]; simp only [smul_apply, smul_eq_mul, tsum_eq_zero_iff]
    intro k; rw [Measure.dirac_apply' _ hm.compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (Set.mem_range_self k)), mul_zero]
  have hcompl_reg : ρ (cfsRegularSet H₀ 1)ᶜ = 0 := measure_mono_null
    (Set.compl_subset_compl.mpr (by rintro _ ⟨k, rfl⟩; exact hx_reg k)) hcompl_range
  let cfs : CausalFermionSystem H₀ 1 :=
    { measure := ρ
      measure_compl_cfsOperatorSet := measure_mono_null
        (Set.compl_subset_compl.mpr (cfsRegularSet_subset_cfsOperatorSet H₀ 1)) hcompl_reg }
  have hzero_atom : cfs.measure {(0 : H₀ →L[ℂ] H₀)} = 0 := by
    change ρ {0} = 0; rw [Measure.sum_apply _ (measurableSet_singleton _)]
    simp only [smul_apply, smul_eq_mul, tsum_eq_zero_iff]; intro k
    rw [Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_notMem (a := x k) (by simp [hx_ne0 k]), mul_zero]
  have hsp0 : (0 : H₀ →L[ℂ] H₀) ∈ cfs.spacetime := by
    rw [CausalFermionSystem.spacetime_def, Measure.mem_support_iff_forall]; intro V hV
    obtain ⟨k, hk⟩ := ((hx_tendsto.eventually (isOpen_interior.mem_nhds
      (mem_interior_iff_mem_nhds.mpr hV))).and (Filter.eventually_ge_atTop 0)).exists
    have hle : ((2⁻¹ : ℝ≥0∞) ^ (k + 1)) ≤ ρ (interior V) := by
      rw [Measure.sum_apply _ isOpen_interior.measurableSet]
      refine le_trans (le_of_eq ?_) (le_tsum (fun i ↦ ((2⁻¹ : ℝ≥0∞) ^ (i + 1) •
        Measure.dirac (x i)) (interior V)) k)
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ isOpen_interior.measurableSet,
        Set.indicator_of_mem hk.1, Pi.one_apply, mul_one]
    exact ((ENNReal.pow_pos (by norm_num) _).trans_le hle).trans_le (measure_mono interior_subset)
  have hnot_union : (0 : H₀ →L[ℂ] H₀) ∉ ⋃ i : ℕ, oneParticleSpacetime cfs (b i) := by
    simp only [Set.mem_iUnion]; rintro ⟨i, hi⟩
    let k₀ : ℕ := i / 2; let V : Set (H₀ →L[ℂ] H₀) := ({x k₀} : Set (H₀ →L[ℂ] H₀))ᶜ
    have hV_open : IsOpen V := isClosed_singleton.isOpen_compl
    refine notMem_oneParticleSpacetime_of_open cfs hV_open (by simp [V, (hx_ne0 k₀).symm]) ?_ hi
    filter_upwards [ae_restrict_mem hV_open.measurableSet,
      ae_restrict_of_ae (ae_iff.mpr hcompl_range)] with y hyV hy_rng
    obtain ⟨k, hk⟩ := hy_rng; rw [← hk] at hyV ⊢
    have hk_ne : k ≠ k₀ := fun h ↦ hyV (by simp [h])
    have hFR := ((mem_cfsRegularSet_iff _ _ _).mp (hx_reg k)).2.1
    have _ := ContinuousLinearMap.hasOrthogonalProjection_range_of_hasFiniteRange hFR
    rw [physicalWaveFunction_def, spinProjection_def,
      ContinuousLinearMap.rangeStarProjection_eq_starProjection hFR]
    refine Submodule.eq_starProjection_of_mem_orthogonal (Submodule.zero_mem _) ?_
    rw [sub_zero, Submodule.mem_orthogonal]; rintro _ ⟨w, rfl⟩; change ⟪x k w, b i⟫_ℂ = 0
    rw [hx_apply, inner_smul_left, inner_sub_left, inner_smul_left, inner_smul_left,
      hbij (by omega), hbij (by omega)]; simp
  exact ⟨cfs, b, ⟨hρ_univ⟩, hcompl_reg, hzero_atom, hsp0, hnot_union,
    fun heq ↦ hnot_union (heq.symm ▸ hsp0)⟩

/-- **Sharp repair 1 (`prop:superposition` part 2)**: on any separable Hilbert space `H`, when
`0 < n` and `cfs.measure {0} = 0`,
`closure (⋃ i, oneParticleSpacetime cfs (b i)) = cfs.spacetime`. -/
theorem prop_superposition_two_repair_closure [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (hn : 0 < n)
    (cfs : CausalFermionSystem H n) {ι : Type*} (b : HilbertBasis ι ℂ H)
    (hzero : cfs.measure {(0 : H →L[ℂ] H)} = 0) :
    closure (⋃ i : ι, oneParticleSpacetime cfs (b i)) = cfs.spacetime := by
  classical
  let _ : Countable ι := countable_of_orthonormal_of_separableSpace b.orthonormal
  apply Set.Subset.antisymm
  · rw [cfs.isClosed_spacetime.closure_subset_iff]
    exact Set.iUnion_subset fun i ↦ oneParticleSpacetime_subset_spacetime cfs (b i)
  · intro x hx; rw [mem_closure_iff]; intro V hV_open hxV
    rw [CausalFermionSystem.spacetime_def, Measure.mem_support_iff_forall] at hx
    have hV0_pos : 0 < cfs.measure (V \ {(0 : H →L[ℂ] H)}) := by
      refine (hx V (hV_open.mem_nhds hxV)).trans_le ?_
      calc cfs.measure V ≤ cfs.measure ((V \ {(0 : H →L[ℂ] H)}) ∪ {(0 : H →L[ℂ] H)}) :=
            measure_mono fun y hy ↦ if hy0 : y = 0 then Or.inr hy0 else Or.inl ⟨hy, hy0⟩
        _ ≤ cfs.measure (V \ {(0 : H →L[ℂ] H)}) + cfs.measure {(0 : H →L[ℂ] H)} :=
            measure_union_le _ _
        _ = cfs.measure (V \ {(0 : H →L[ℂ] H)}) := by rw [hzero, add_zero]
    by_contra hdisj; rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hVs_meas : MeasurableSet (V \ {(0 : H →L[ℂ] H)}) :=
      hV_open.measurableSet.diff (measurableSet_singleton _)
    have hae_meas := fun i : ι ↦ aemeasurable_oneParticleDensity cfs (b i) (V \ {(0 : H →L[ℂ] H)})
    have hlint_zero : ∫⁻ y in V \ {(0 : H →L[ℂ] H)},
        ∑' i : ι, ENNReal.ofReal ((1 / (2 * (n : ℝ))) * ‖physicalWaveFunction (b i) y‖ ^ 2)
        ∂cfs.measure = 0 := by
      rw [lintegral_tsum hae_meas, tsum_eq_zero_iff]; intro i
      rw [← withDensity_apply _ hVs_meas, ← oneParticleMeasure_def]
      refine measure_mono_null (s := V \ {(0 : H →L[ℂ] H)})
        (t := (oneParticleSpacetime cfs (b i))ᶜ) (fun y hy hyM ↦ ?_)
        (measure_compl_support_eq_zero_of_ac cfs (oneParticleMeasure_absolutelyContinuous cfs _))
      have hmem : y ∈ V ∩ ⋃ j : ι, oneParticleSpacetime cfs (b j) :=
        ⟨hy.1, Set.mem_iUnion.mpr ⟨i, hyM⟩⟩
      rw [hdisj] at hmem; exact hmem
    have hae_sum0 := (lintegral_eq_zero_iff' (AEMeasurable.tsum hae_meas)).mp hlint_zero
    have hae_mem : ∀ᵐ y ∂(cfs.measure.restrict (V \ {(0 : H →L[ℂ] H)})),
        y ∈ cfsOperatorSet H n ∧ y ∈ V \ {(0 : H →L[ℂ] H)} :=
      (ae_restrict_of_ae (ae_iff.mpr (by
        simpa only [Set.compl_def, not_not] using cfs.measure_compl_cfsOperatorSet))).and
        (ae_restrict_mem hVs_meas)
    have hae_false : ∀ᵐ y ∂(cfs.measure.restrict (V \ {(0 : H →L[ℂ] H)})), False := by
      filter_upwards [hae_sum0, hae_mem] with y hsum_y ⟨hy_cfs, hy_diff⟩
      have hpi0 : ∀ i : ι, spinProjection y (b i) = 0 := fun i ↦ by
        have ht0 : ENNReal.ofReal
            ((1 / (2 * (n : ℝ))) * ‖physicalWaveFunction (b i) y‖ ^ 2) = 0 :=
          le_antisymm ((le_tsum _ i).trans_eq hsum_y) bot_le
        have hle0 := nonpos_of_mul_nonpos_right (ENNReal.ofReal_eq_zero.mp ht0) (by positivity)
        rw [← physicalWaveFunction_def]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _)))
      have hker : spinProjection y = 0 := by
        ext1 v; exact ((b.hasSum_repr v).map (spinProjection y)
          (spinProjection y).continuous).unique (by simp [Function.comp_def, hpi0, hasSum_zero])
      rw [spinProjection_def] at hker
      exact hy_diff.2 ((ContinuousLinearMap.rangeStarProjection_eq_zero_iff
        ((mem_cfsOperatorSet_iff H n y).mp hy_cfs).2.1).mp hker)
    have hzero_res := ae_iff.mp hae_false
    rw [show ({a : H →L[ℂ] H | ¬False} : Set (H →L[ℂ] H)) = Set.univ by ext; simp,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at hzero_res
    exact hV0_pos.ne' hzero_res

/-- **Sharp repair 2 (`prop:superposition` part 2)** in finite dimension
(finite orthonormal basis `u : OrthonormalBasis ι ℂ H`): when `0 < n` and `cfs.measure {0} = 0`,
`⋃ i, oneParticleSpacetime cfs (u i) = cfs.spacetime`. -/
theorem prop_superposition_two_repair_finiteDimensional [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (hn : 0 < n)
    (cfs : CausalFermionSystem H n) {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℂ H)
    (hzero : cfs.measure {(0 : H →L[ℂ] H)} = 0) :
    ⋃ i : ι, oneParticleSpacetime cfs (u i) = cfs.spacetime := by
  have hcl := prop_superposition_two_repair_closure hn cfs u.toHilbertBasis hzero
  have hclosed : IsClosed (⋃ i : ι, oneParticleSpacetime cfs (u i)) :=
    isClosed_iUnion_of_finite fun i ↦ isClosed_oneParticleSpacetime cfs (u i)
  simpa [OrthonormalBasis.coe_toHilbertBasis, hclosed.closure_eq] using hcl

theorem prop_superposition_two_repair_regular [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (hn : 0 < n)
    (cfs : CausalFermionSystem H n) {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℂ H)
    (hreg : cfs.measure (cfsRegularSet H n)ᶜ = 0) :
    ⋃ i : ι, oneParticleSpacetime cfs (u i) = cfs.spacetime := by
  refine prop_superposition_two_repair_finiteDimensional hn cfs u (measure_mono_null
    (Set.singleton_subset_iff.mpr fun h0 ↦ ?_) hreg)
  have hpos := ((mem_cfsRegularSet_iff H n 0).mp h0).2.2.1
  rw [ContinuousLinearMap.posEigenvalueCount_zero] at hpos; omega

end ErrataItem2

section CausalInvarianceAndLocalization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Invariance of the causal structure across overlapping one-particle spacetimes**
(`cor:fixcausalstructure`, `main.tex:762-769`). -/
theorem cor_fixcausalstructure [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (u v : H) {x y : H →L[ℂ] H}
    (hx : x ∈ oneParticleSpacetime cfs u ∩ oneParticleSpacetime cfs v)
    (hy : y ∈ oneParticleSpacetime cfs u ∩ oneParticleSpacetime cfs v) :
    x ∈ cfs.spacetime ∧ y ∈ cfs.spacetime ∧
      (let x_u : oneParticleSpacetime cfs u := ⟨x, hx.1⟩
       let y_u : oneParticleSpacetime cfs u := ⟨y, hy.1⟩
       let x_v : oneParticleSpacetime cfs v := ⟨x, hx.2⟩
       let y_v : oneParticleSpacetime cfs v := ⟨y, hy.2⟩
       let x_m : cfs.spacetime := ⟨x, oneParticleSpacetime_subset_spacetime cfs u hx.1⟩
       let y_m : cfs.spacetime := ⟨y, oneParticleSpacetime_subset_spacetime cfs u hy.1⟩
       (IsSpacelike n (x_u : H →L[ℂ] H) y_u ↔ IsSpacelike n (x_v : H →L[ℂ] H) y_v) ∧
       (IsSpacelike n (x_u : H →L[ℂ] H) y_u ↔ IsSpacelike n (x_m : H →L[ℂ] H) y_m) ∧
       (IsTimelike n (x_u : H →L[ℂ] H) y_u ↔ IsTimelike n (x_v : H →L[ℂ] H) y_v) ∧
       (IsLightlike n (x_u : H →L[ℂ] H) y_u ↔ IsLightlike n (x_v : H →L[ℂ] H) y_v) ∧
       causalLagrangian n (x_u : H →L[ℂ] H) y_u = causalLagrangian n (x_v : H →L[ℂ] H) y_v) :=
  ⟨oneParticleSpacetime_subset_spacetime cfs u hx.1,
    oneParticleSpacetime_subset_spacetime cfs u hy.1, ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl, rfl⟩⟩

/-- **Causal separation** (`def:localization-of-states`, `main.tex:777, 921-923`). -/
def IsCausallySeparated (n : ℕ) (x y : H →L[ℂ] H) : Prop := ¬ IsSpacelike n x y

theorem isCausallySeparated_def (n : ℕ) (x y : H →L[ℂ] H) :
    IsCausallySeparated n x y = ¬ IsSpacelike n x y := by rw [IsCausallySeparated]

@[simp, grind =]
theorem isCausallySeparated_iff (n : ℕ) (x y : H →L[ℂ] H) :
    IsCausallySeparated n x y ↔ ¬ IsSpacelike n x y := by rw [isCausallySeparated_def]

theorem isCausallySeparated_iff_isTimelike_or_isLightlike (n : ℕ) (x y : H →L[ℂ] H) :
    IsCausallySeparated n x y ↔ IsTimelike n x y ∨ IsLightlike n x y := by
  rw [isCausallySeparated_iff]
  rcases causal_trichotomy n x y with ⟨hs, _, _⟩ | ⟨ht, hns, _⟩ | ⟨hl, hns, _⟩
  · refine ⟨fun h ↦ (h hs).elim, fun h hs' ↦ ?_⟩
    rcases h with ht | hl
    · exact ((isTimelike_def n x y).mp ht).2 hs'
    · exact ((isLightlike_def n x y).mp hl).1 hs'
  · exact ⟨fun _ ↦ Or.inl ht, fun _ ↦ hns⟩
  · exact ⟨fun _ ↦ Or.inr hl, fun _ ↦ hns⟩

theorem isCausallySeparated_comm [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) (hy : y ∈ cfsOperatorSet H n) :
    IsCausallySeparated n x y ↔ IsCausallySeparated n y x := by
  simp only [isCausallySeparated_iff, not_isSpacelike_comm hx hy]

/-- **Localization of states** (`def:localization-of-states`, `main.tex:775-778`). -/
def IsLocalizedIn [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (u : H) (U : Set (H →L[ℂ] H)) : Prop :=
  U ⊆ cfs.spacetime ∧ ∀ x ∈ oneParticleSpacetime cfs u, ∃ y ∈ U, IsCausallySeparated n x y

theorem isLocalizedIn_def [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (u : H) (U : Set (H →L[ℂ] H)) :
    IsLocalizedIn cfs u U = (U ⊆ cfs.spacetime ∧
      ∀ x ∈ oneParticleSpacetime cfs u, ∃ y ∈ U, IsCausallySeparated n x y) :=
  show IsLocalizedIn cfs u U = _ from by rw [IsLocalizedIn]

theorem isLocalizedIn_iff [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (u : H) (U : Set (H →L[ℂ] H)) :
    IsLocalizedIn cfs u U ↔ (U ⊆ cfs.spacetime ∧
      ∀ x ∈ oneParticleSpacetime cfs u, ∃ y ∈ U, IsCausallySeparated n x y) := by
  rw [isLocalizedIn_def cfs u U]

/-- **Delocalized states** (`def:delocalized-states`, `main.tex:823-825`). -/
def IsDelocalized [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (u : H) : Prop := oneParticleSpacetime cfs u = cfs.spacetime

theorem isDelocalized_def [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (u : H) :
    IsDelocalized cfs u = (oneParticleSpacetime cfs u = cfs.spacetime) :=
  show IsDelocalized cfs u = _ from by rw [IsDelocalized]

@[simp, grind =]
theorem isDelocalized_iff [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) (u : H) :
    IsDelocalized cfs u ↔ oneParticleSpacetime cfs u = cfs.spacetime := by
  rw [isDelocalized_def cfs u]

/-- **Delocalized-state observability** (`main.tex:826`). -/
theorem oneParticleMeasure_ne_zero_of_isDelocalized [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ} (cfs : CausalFermionSystem H n) {u : H}
    (hdel : IsDelocalized cfs u) {U : Set (H →L[ℂ] H)} (hU_open : IsOpen U)
    (hne : (U ∩ cfs.spacetime).Nonempty) : oneParticleMeasure cfs u U ≠ 0 := by
  obtain ⟨x, hxU, hxM⟩ := hne
  rw [← hdel, oneParticleSpacetime_def, Measure.mem_support_iff_forall] at hxM
  exact (hxM U (hU_open.mem_nhds hxU)).ne'

theorem positionObservable_ne_zero_of_isDelocalized [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {n : ℕ}
    (cfs : CausalFermionSystem H n) {u : H} (hu : ‖u‖ = 1) (hdel : IsDelocalized cfs u)
    {U : Set (H →L[ℂ] H)} (hU_open : IsOpen U) (hU_fin : cfs.measure U < ⊤)
    (hne : (U ∩ cfs.spacetime).Nonempty) :
    0 < (expectationValue n (Submodule.span ℂ {u}) (positionObservable cfs U)).re ∧
      positionObservable cfs U ≠ 0 := by
  obtain ⟨x, hxU, hxM⟩ := hne
  rw [← hdel, oneParticleSpacetime_def, Measure.mem_support_iff_forall] at hxM
  have hpos : 0 < oneParticleMeasure cfs u U := hxM U (hU_open.mem_nhds hxU)
  rw [oneParticleMeasure_apply_eq_expectationValue cfs hu hU_open.measurableSet hU_fin,
    ENNReal.ofReal_pos] at hpos
  refine ⟨hpos, fun h0 ↦ ?_⟩
  rw [h0, expectationValue_span_singleton n hu, zero_apply, inner_zero_right, mul_zero,
    Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- **Figure 1 (`fig:localized-state`, `main.tex:787-819`) & `cor:fixcausalstructure`
non-vacuity witness**. -/
theorem exists_localized_not_delocalized_witness :
    ∃ (cfs : CausalFermionSystem (EuclideanSpace ℂ (Fin 2)) 1)
      (u v : EuclideanSpace ℂ (Fin 2))
      (U : Set (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ IsLocalizedIn cfs u U ∧ ¬ IsDelocalized cfs u ∧
      (U ∩ oneParticleSpacetime cfs u).Nonempty ∧
      (oneParticleSpacetime cfs u ∩ oneParticleSpacetime cfs v).Nonempty := by
  let E := EuclideanSpace ℂ (Fin 2); let b := EuclideanSpace.basisFun (Fin 2) ℂ
  obtain ⟨_, _, hb01, hb10⟩ := fin2_onb_inner b
  let v₀ : E := b 0; let v₁ : E := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (b 0 + b 1); let v₂ : E := b 1
  let x₁ := InnerProductSpace.rankOne ℂ v₀ v₀; let x₂ := InnerProductSpace.rankOne ℂ v₁ v₁
  let x₃ := InnerProductSpace.rankOne ℂ v₂ v₂
  have hv₁_in := fin2_halfDiagVec_norm.1; have hv₁_nm := fin2_halfDiagVec_norm.2
  let ρ : Measure (E →L[ℂ] E) := Measure.dirac x₁ + Measure.dirac x₂ + Measure.dirac x₃
  let cfs : CausalFermionSystem E 1 :=
    { measure := ρ
      measure_compl_cfsOperatorSet := by
        rw [add_apply, add_apply, measure_dirac_compl_eq_zero_of_mem (rankOne_mem_cfs_fin2 v₀),
          measure_dirac_compl_eq_zero_of_mem (rankOne_mem_cfs_fin2 v₁),
          measure_dirac_compl_eq_zero_of_mem (rankOne_mem_cfs_fin2 v₂), add_zero, add_zero] }
  have hx₂_M : x₂ ∈ cfs.spacetime := by
    rw [CausalFermionSystem.spacetime_def]
    change x₂ ∈ (Measure.dirac x₁ + Measure.dirac x₂ + Measure.dirac x₃).support
    rw [add_right_comm]; exact mem_support_dirac_add_right _ _
  have hx₃_M : x₃ ∈ cfs.spacetime := by
    rw [CausalFermionSystem.spacetime_def]; exact mem_support_dirac_add_right _ _
  have hcompl_S : ρ ({x₁, x₂, x₃} : Set (E →L[ℂ] E))ᶜ = 0 := by
    rw [add_apply, add_apply, measure_dirac_compl_eq_zero_of_mem (by simp),
      measure_dirac_compl_eq_zero_of_mem (by simp),
      measure_dirac_compl_eq_zero_of_mem (by simp), add_zero, add_zero]
  have hM_sub : cfs.spacetime ⊆ {x₁, x₂, x₃} := by
    rw [CausalFermionSystem.spacetime_def]
    exact Measure.support_subset_of_isClosed (Set.Finite.isClosed (Set.toFinite _)) hcompl_S
  have hv01 : ⟪v₀, v₁⟫_ℂ = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    simp [v₀, v₁, inner_smul_right, inner_add_right, hb01]
  have hv10 : ⟪v₁, v₀⟫_ℂ = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hv01, Complex.conj_ofReal]
  have hx_ne13 : x₁ ≠ x₃ := fun h ↦ by
    have hv := congrArg (fun L : E →L[ℂ] E ↦ ⟪v₀, L v₀⟫_ℂ) h
    simp [x₁, x₃, v₂, InnerProductSpace.rankOne_apply, hb10, v₀] at hv
  have hx_ne23 : x₂ ≠ x₃ := fun h ↦ by
    have hv := congrArg (fun L : E →L[ℂ] E ↦ ⟪v₀, L v₀⟫_ℂ) h
    simp only [x₂, x₃, InnerProductSpace.rankOne_apply, inner_smul_right, hv10, hv01,
      show ⟪v₂, v₀⟫_ℂ = 0 from hb10, zero_smul, inner_zero_right, fin2_sqrt2_inv_sq] at hv
    norm_num at hv
  have hpi_x₂ := fin2_spinProjection_rankOne_self hv₁_nm
  have hx₂_in_M : ∀ w : E, physicalWaveFunction w x₂ ≠ 0 → x₂ ∈ oneParticleSpacetime cfs w :=
    fun w hw ↦ by
      rw [oneParticleSpacetime_def, Measure.mem_support_iff_forall]; intro W hW
      let g : (E →L[ℂ] E) → ℝ≥0∞ := fun a ↦
        ENNReal.ofReal ((1 / (2 * ((1 : ℕ) : ℝ))) * ‖physicalWaveFunction w a‖ ^ 2)
      have hpos : (0 : ℝ≥0∞) < g x₂ := by
        dsimp [g]; rw [ENNReal.ofReal_pos]; have := norm_pos_iff.mpr hw; positivity
      have hdir : (0 : ℝ≥0∞) < cfs.measure {x₂} := by
        simp only [cfs, ρ, add_apply, Measure.dirac_apply_of_mem (Set.mem_singleton x₂)]
        positivity
      calc (0 : ℝ≥0∞) < g x₂ * cfs.measure {x₂} := ENNReal.mul_pos hpos.ne' hdir.ne'
        _ = ∫⁻ a in {x₂}, g a ∂cfs.measure := (lintegral_singleton g x₂).symm
        _ ≤ ∫⁻ a in interior W, g a ∂cfs.measure :=
              lintegral_mono_set (Set.singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hW))
        _ ≤ oneParticleMeasure cfs w W := by
              rw [oneParticleMeasure_def, ← withDensity_apply _ isOpen_interior.measurableSet]
              exact measure_mono interior_subset
  have hx₂_in_Mu : x₂ ∈ oneParticleSpacetime cfs v₀ := by
    refine hx₂_in_M v₀ fun h0 ↦ ?_
    have h1 : spinProjection x₂ v₀ = ((1 / Real.sqrt 2 : ℝ) : ℂ) • v₁ := by
      rw [hpi_x₂]; change ⟪v₁, v₀⟫_ℂ • v₁ = _; rw [hv10]
    rw [physicalWaveFunction_def, h1] at h0
    have hv := congrArg (fun w : E ↦ ⟪v₁, w⟫_ℂ) h0
    rw [inner_smul_right, hv₁_in, mul_one, inner_zero_right] at hv
    exact (by positivity : (0 : ℝ) < 1 / Real.sqrt 2).ne'
      (by simpa using congrArg Complex.re hv)
  have hx₂_in_Mv : x₂ ∈ oneParticleSpacetime cfs v₁ := by
    refine hx₂_in_M v₁ fun h0 ↦ ?_
    rw [physicalWaveFunction_def, hpi_x₂] at h0
    change ⟪v₁, v₁⟫_ℂ • v₁ = 0 at h0; rw [hv₁_in, one_smul] at h0
    have hv1_zero : v₁ = 0 := h0
    have hnorm0 : ‖((1 / Real.sqrt 2 : ℝ) : ℂ) • (b 0 + b 1)‖ = 0 := by
      change ‖v₁‖ = 0; rw [hv1_zero, norm_zero]
    exact one_ne_zero (hv₁_nm.symm.trans hnorm0)
  have hx₃_not_Mu : x₃ ∉ oneParticleSpacetime cfs v₀ := by
    let W : Set (E →L[ℂ] E) := ({x₁, x₂} : Set (E →L[ℂ] E))ᶜ
    have hW_open : IsOpen W := (Set.Finite.isClosed (Set.toFinite {x₁, x₂})).isOpen_compl
    refine notMem_oneParticleSpacetime_of_open cfs hW_open
      (by simp [W, hx_ne13.symm, hx_ne23.symm]) ?_
    filter_upwards [ae_restrict_mem hW_open.measurableSet,
      ae_restrict_of_ae (ae_iff.mpr hcompl_S)] with a haW haS
    have ha3 : a = x₃ := by
      rcases haS with rfl | rfl | rfl
      · exact (haW (Set.mem_insert _ _)).elim
      · exact (haW (Set.mem_insert_of_mem _ rfl)).elim
      · rfl
    rw [ha3, physicalWaveFunction_def, fin2_spinProjection_rankOne_self
      (b.orthonormal.norm_eq_one 1)]
    change ⟪v₂, v₀⟫_ℂ • v₂ = 0; rw [hb10, zero_smul]
  have hMu_sub : oneParticleSpacetime cfs v₀ ⊆ {x₁, x₂} := fun a ha ↦
    (hM_sub (oneParticleSpacetime_subset_spacetime cfs v₀ ha)).elim (fun h ↦ by simp [h])
      fun h ↦ h.elim (fun h ↦ by simp [h]) fun h ↦ absurd (h ▸ ha) hx₃_not_Mu
  obtain ⟨ht12, ht22⟩ := fin2_e0_halfDiag_timelike
  refine ⟨cfs, v₀, v₁, {x₂}, b.orthonormal.norm_eq_one 0, hv₁_nm, ?_,
    fun hdel ↦ hx₃_not_Mu ((isDelocalized_iff cfs v₀).mp hdel ▸ hx₃_M),
    ⟨x₂, rfl, hx₂_in_Mu⟩, ⟨x₂, hx₂_in_Mu, hx₂_in_Mv⟩⟩
  refine ⟨Set.singleton_subset_iff.mpr hx₂_M, fun a ha ↦ ?_⟩
  rcases hMu_sub ha with rfl | rfl
  · exact ⟨x₂, rfl, (isCausallySeparated_iff 1 x₁ x₂).mpr ((isTimelike_def 1 x₁ x₂).mp ht12).2⟩
  · exact ⟨x₂, rfl, (isCausallySeparated_iff 1 x₂ x₂).mpr ((isTimelike_def 1 x₂ x₂).mp ht22).2⟩

end CausalInvarianceAndLocalization

end Papers.arxiv_2504_19272

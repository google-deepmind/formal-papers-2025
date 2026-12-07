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


public import Papers.arxiv_2504_19272.Superposition
public import Mathlib.LinearAlgebra.Semisimple

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Causal Correlations, Fermionic Projector, and Two-Point Correlation Strength

Formalization of Section 3.3 (`main.tex`, L831-1003) of
Fischer and Paganini (arXiv:2504.19272v1):

* `fermionicProjector`, `closedChain`, basis expansions, `prop_properties_of_closed_chain_one`/
  `two`, and `paddedCharpoly_closedChain_eq`.
* `causalCorrelationOperator`, `oneParticleCorrelationStrength`, Errata Item 3 disproofs and sharp
  repairs of Lemma 3.18, `totalCorrelationStrength`, and `lemma_totalCorrelationStrength_real`.

## Source correspondence

* `main.tex`, Section 3.3 (`L831-1003`).

## Formalization Notes

* Lemma 3.18 (`main.tex:952-975`): both parts disproved and sharply repaired below.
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

private lemma comp_spinProjection_of_mem [CompleteSpace H] {n : ℕ} {x : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) : x ∘L spinProjection x = x ∧ spinProjection x ∘L x = x := by
  have hx' := (mem_cfsOperatorSet_iff H n x).mp hx
  simpa [spinProjection_def] using
    ContinuousLinearMap.comp_rangeStarProjection_of_isSelfAdjoint hx'.1 hx'.2.1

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

private lemma spinProjection_eq_id_of_range_eq_top {x : H →L[ℂ] H}
    (hFR : x.toLinearMap.HasFiniteRange) (htop : LinearMap.range x.toLinearMap = ⊤) :
    spinProjection x = ContinuousLinearMap.id ℂ H := by
  have _ := ContinuousLinearMap.hasOrthogonalProjection_range_of_hasFiniteRange hFR
  ext1 w; rw [spinProjection_def, ContinuousLinearMap.rangeStarProjection_eq_starProjection hFR,
    ContinuousLinearMap.id_apply]
  exact Submodule.starProjection_eq_self_iff.mpr (htop ▸ Submodule.mem_top)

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

private lemma fin2_ext_inner (b : OrthonormalBasis (Fin 2) ℂ H) {u v : H}
    (h0 : ⟪b 0, u⟫_ℂ = ⟪b 0, v⟫_ℂ) (h1 : ⟪b 1, u⟫_ℂ = ⟪b 1, v⟫_ℂ) : u = v := by
  rw [← b.sum_repr' u, ← b.sum_repr' v, Fin.sum_univ_two, Fin.sum_univ_two, h0, h1]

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

private lemma fin2_mem_cfsRegularSet_of_inner
    {T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)} (hSA : IsSelfAdjoint T)
    {u v : EuclideanSpace ℂ (Fin 2)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {r s : ℝ} (hr : 0 < r)
    (hs : s < 0) (hur : ⟪u, T u⟫_ℂ = (r : ℂ)) (hvs : ⟪v, T v⟫_ℂ = (s : ℂ)) :
    T ∈ cfsRegularSet (EuclideanSpace ℂ (Fin 2)) 1 := by
  have hFR : T.toLinearMap.HasFiniteRange := LinearMap.HasFiniteRange.of_finite_dom
  have hp := (one_le_eigenvalueCount_of_inner hSA hFR hu hur).1 hr
  have hn := (one_le_eigenvalueCount_of_inner hSA hFR hv hvs).2 hs
  have hsum :=
    ContinuousLinearMap.finrank_range_eq_posEigenvalueCount_add_negEigenvalueCount hSA hFR
  have hle : Module.finrank ℂ (LinearMap.range T.toLinearMap) ≤ 2 := by
    simpa [finrank_euclideanSpace] using Submodule.finrank_le (LinearMap.range T.toLinearMap)
  exact (mem_cfsRegularSet_iff _ _ _).mpr ⟨hSA, hFR, by omega, by omega⟩

private lemma fin2_isSemisimple_of_eigenbasis {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : Module.End ℂ E) (eigBasis : Module.Basis (Fin 2) ℂ E) {a b : ℂ} (hab : a ≠ b)
    (ha : f (eigBasis 0) = a • eigBasis 0) (hb : f (eigBasis 1) = b • eigBasis 1) :
    f.IsSemisimple := by
  have hcop : IsCoprime (Polynomial.X - Polynomial.C b) (Polynomial.X - Polynomial.C a) :=
    ⟨-Polynomial.C ((b - a)⁻¹), Polynomial.C ((b - a)⁻¹), by
      rw [← map_one (Polynomial.C (R := ℂ)), ← inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm),
        map_mul, map_sub]; ring⟩
  have hsqf : Squarefree ((Polynomial.X - Polynomial.C b) * (Polynomial.X - Polynomial.C a)) :=
    squarefree_mul_iff.mpr ⟨hcop.isRelPrime, (Polynomial.irreducible_X_sub_C _).squarefree,
      (Polynomial.irreducible_X_sub_C _).squarefree⟩
  have hsub : ∀ c v, (f - algebraMap ℂ (Module.End ℂ E) c) v = f v - c • v := fun _ _ ↦ rfl
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hsqf (eigBasis.ext fun i ↦ ?_)
  fin_cases i
  · simp [Polynomial.aeval_mul, mul_apply_eq_comp, hsub, ha]
  · simp [Polynomial.aeval_mul, mul_apply_eq_comp, hsub, hb, map_sub, mul_comm]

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

private lemma mem_support_dirac_add_left {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (x : α) (μ : Measure α) : x ∈ (Measure.dirac x + μ).support := by
  rw [add_comm]; exact mem_support_dirac_add_right x μ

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

section FermionicProjectorAndClosedChain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Single-state information transfer operator** $|\psi^u(x)\succ \prec\psi^u(y)|$
(`eq:informationtransferoperator`, `main.tex:838`). -/
def informationTransferOp (u : H) (x y : H →L[ℂ] H) : H →L[ℂ] H :=
  InnerProductSpace.rankOne ℂ (physicalWaveFunction u x) (physicalWaveFunction u y) ∘L y

theorem informationTransferOp_def (u : H) (x y : H →L[ℂ] H) :
    informationTransferOp u x y =
      InnerProductSpace.rankOne ℂ (physicalWaveFunction u x) (physicalWaveFunction u y) ∘L y := by
  rw [informationTransferOp]

@[simp, grind =]
theorem informationTransferOp_apply (u : H) (x y : H →L[ℂ] H) (v : H) :
    informationTransferOp u x y v =
      spinInnerProduct y (physicalWaveFunction u y) v • physicalWaveFunction u x := by
  rw [informationTransferOp_def, ContinuousLinearMap.comp_apply,
    InnerProductSpace.rankOne_apply, spinInnerProduct_def]

/-- **Kernel of the fermionic projector** $P(x, y) := \pi_x y \pi_y$
(`eq:kernel-of-the-fermionic-projector`, `main.tex:886, 890`). -/
def fermionicProjector (x y : H →L[ℂ] H) : H →L[ℂ] H :=
  spinProjection x ∘L y ∘L spinProjection y

theorem fermionicProjector_def (x y : H →L[ℂ] H) :
    fermionicProjector x y = spinProjection x ∘L y ∘L spinProjection y := by
  rw [fermionicProjector]

@[simp, grind =]
theorem fermionicProjector_apply (x y : H →L[ℂ] H) (v : H) :
    fermionicProjector x y v = spinProjection x (y (spinProjection y v)) := by
  rw [fermionicProjector_def]; rfl

theorem fermionicProjector_mem_spinSpace [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) (v : H) : fermionicProjector x y v ∈ spinSpace x := by
  rw [fermionicProjector_apply, ← physicalWaveFunction_def]
  exact physicalWaveFunction_mem_spinSpace hx _

/-- **Closed chain** $A_{xy} := \pi_x y x \pi_x$ (`main.tex:881, 891`). -/
def closedChain (x y : H →L[ℂ] H) : H →L[ℂ] H :=
  spinProjection x ∘L y ∘L x ∘L spinProjection x

theorem closedChain_def (x y : H →L[ℂ] H) :
    closedChain x y = spinProjection x ∘L y ∘L x ∘L spinProjection x := by rw [closedChain]

@[simp, grind =]
theorem closedChain_apply (x y : H →L[ℂ] H) (v : H) :
    closedChain x y v = spinProjection x (y (x (spinProjection x v))) := by
  rw [closedChain_def]; rfl

@[simp]
theorem closedChain_comp_spinProjection (x y : H →L[ℂ] H) :
    closedChain x y ∘L spinProjection x = closedChain x y := by
  rw [closedChain_def, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc, spinProjection_idem]

/-- Factorization $A_{xy} = P(x, y) P(y, x)$ (`main.tex:891`) whenever
`y ∈ cfsOperatorSet H n`. -/
theorem fermionicProjector_comp_eq_closedChain [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (hy : y ∈ cfsOperatorSet H n) :
    fermionicProjector x y ∘L fermionicProjector y x = closedChain x y := by
  rw [fermionicProjector_def, fermionicProjector_def, closedChain_def]
  simp only [ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc (spinProjection y) (spinProjection y), spinProjection_idem,
    ← ContinuousLinearMap.comp_assoc y (spinProjection y), (comp_spinProjection_of_mem hy).1]

/-- Basis expansion of `fermionicProjector x y` in any Hilbert basis `b` (`main.tex:886, 890`). -/
theorem fermionicProjector_hasSum_basis [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (hy : y ∈ cfsOperatorSet H n) {ι : Type*} (b : HilbertBasis ι ℂ H) (v : H) :
    HasSum (fun i : ι ↦ ⟪physicalWaveFunction (b i) y, y (spinProjection y v)⟫_ℂ •
        physicalWaveFunction (b i) x) (fermionicProjector x y v) ∧
      HasSum (fun i : ι ↦ (spinInnerProduct y (physicalWaveFunction (b i) y) v) •
        physicalWaveFunction (b i) x) (fermionicProjector x y v) := by
  obtain ⟨hy_pi, hpi_y⟩ := comp_spinProjection_of_mem hy
  have hmap : HasSum (fun i : ι ↦ (b.repr (y (spinProjection y v)) i) • spinProjection x (b i))
      (spinProjection x (y (spinProjection y v))) := by
    simpa [Function.comp_def, map_smul] using (b.hasSum_repr (y (spinProjection y v))).map
      (spinProjection x) (spinProjection x).continuous
  have hterm1 : (fun i : ι ↦ (b.repr (y (spinProjection y v)) i) • spinProjection x (b i)) =
      fun i : ι ↦ ⟪physicalWaveFunction (b i) y, y (spinProjection y v)⟫_ℂ •
        physicalWaveFunction (b i) x := by
    ext i; rw [b.repr_apply_apply, physicalWaveFunction_def, physicalWaveFunction_def]; congr 1
    rw [symm_inner_of_isSelfAdjoint (isSelfAdjoint_spinProjection y) (b i),
      ← ContinuousLinearMap.comp_apply (spinProjection y) y, hpi_y]
  have hterm2 : (fun i : ι ↦ ⟪physicalWaveFunction (b i) y, y (spinProjection y v)⟫_ℂ •
      physicalWaveFunction (b i) x) = fun i : ι ↦
      (spinInnerProduct y (physicalWaveFunction (b i) y) v) • physicalWaveFunction (b i) x := by
    ext i; rw [spinInnerProduct_def,
      show y (spinProjection y v) = (y ∘L spinProjection y) v from rfl, hy_pi]
  rw [hterm1] at hmap; exact ⟨hmap, hterm2 ▸ hmap⟩

/-- Finite-dimensional orthonormal basis sum for `fermionicProjector x y`
(`eq:kernel-of-the-fermionic-projector`, `main.tex:886, 890`). -/
theorem fermionicProjector_basis_eq [CompleteSpace H] {n : ℕ}
    {x y : H →L[ℂ] H} (hy : y ∈ cfsOperatorSet H n) {ι : Type*} [Fintype ι]
    (u : OrthonormalBasis ι ℂ H) (v : H) :
    (∑ i : ι, ⟪physicalWaveFunction (u i) y, y (spinProjection y v)⟫_ℂ •
        physicalWaveFunction (u i) x = fermionicProjector x y v) ∧
      (∑ i : ι, (spinInnerProduct y (physicalWaveFunction (u i) y) v) •
        physicalWaveFunction (u i) x = fermionicProjector x y v) := by
  obtain ⟨h1, h2⟩ := fermionicProjector_hasSum_basis (x := x) hy u.toHilbertBasis v
  simp only [OrthonormalBasis.coe_toHilbertBasis] at h1 h2
  exact ⟨(hasSum_fintype _).unique h1, (hasSum_fintype _).unique h2⟩

/-- Operator-level decomposition $P(x, y) = \sum_{i=1}^N |\psi^{u_i}(x)\succ \prec\psi^{u_i}(y)|$
(`eq:kernel-of-the-fermionic-projector`, `main.tex:886`). -/
theorem sum_informationTransferOp_eq_fermionicProjector [CompleteSpace H] {n : ℕ}
    {x y : H →L[ℂ] H} (hy : y ∈ cfsOperatorSet H n) {ι : Type*} [Fintype ι]
    (u : OrthonormalBasis ι ℂ H) :
    ∑ i : ι, informationTransferOp (u i) x y = fermionicProjector x y := by
  ext v
  simp only [FunLike.coe_sum, Finset.sum_apply, informationTransferOp_apply]
  exact (fermionicProjector_basis_eq (x := x) hy u v).2

/-- Finite-dimensional orthonormal basis sum for `closedChain x y` (`main.tex:881, 891`). -/
theorem prop_closedChain_basis_eq [CompleteSpace H] {n : ℕ}
    {x y : H →L[ℂ] H} (hx : x ∈ cfsOperatorSet H n) (hy : y ∈ cfsOperatorSet H n)
    {ι : Type*} [Fintype ι] (u : OrthonormalBasis ι ℂ H) (v : H) :
    ∑ i : ι, ∑ j : ι,
      (spinInnerProduct y (physicalWaveFunction (u j) y) (physicalWaveFunction (u i) y) *
        spinInnerProduct x (physicalWaveFunction (u i) x) v) •
      physicalWaveFunction (u j) x = closedChain x y v := by
  calc ∑ i : ι, ∑ j : ι,
        (spinInnerProduct y (physicalWaveFunction (u j) y) (physicalWaveFunction (u i) y) *
          spinInnerProduct x (physicalWaveFunction (u i) x) v) •
        physicalWaveFunction (u j) x
      = ∑ i : ι, (spinInnerProduct x (physicalWaveFunction (u i) x) v) •
          (∑ j : ι, (spinInnerProduct y (physicalWaveFunction (u j) y)
            (physicalWaveFunction (u i) y)) • physicalWaveFunction (u j) x) :=
          Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm]
    _ = ∑ i : ι, (spinInnerProduct x (physicalWaveFunction (u i) x) v) •
          fermionicProjector x y (physicalWaveFunction (u i) y) :=
          Finset.sum_congr rfl fun i _ ↦ congrArg _
            (fermionicProjector_basis_eq (x := x) hy u _).2
    _ = fermionicProjector x y (∑ i : ι, (spinInnerProduct x (physicalWaveFunction (u i) x) v) •
          physicalWaveFunction (u i) y) := by
          simp only [map_sum, map_smul]
    _ = closedChain x y v := by
          rw [(fermionicProjector_basis_eq (x := y) hx u v).2, ← ContinuousLinearMap.comp_apply,
            fermionicProjector_comp_eq_closedChain hy]

/-- **Symmetry of the fermionic projector** (`prop:properties-of-closed-chain` part 1,
`main.tex:898, 904-909`). -/
theorem prop_properties_of_closed_chain_one [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) (hy : y ∈ cfsOperatorSet H n) (u v : H) :
    spinInnerProduct x u (fermionicProjector x y v) =
      spinInnerProduct y (fermionicProjector y x u) v := by
  have hx_pi := (comp_spinProjection_of_mem hx).1
  have hy_pi := (comp_spinProjection_of_mem hy).1
  rw [spinInnerProduct_def, spinInnerProduct_def, fermionicProjector_apply,
    fermionicProjector_apply]
  have h1 : x (spinProjection x (y (spinProjection y v))) = x (y v) := by
    rw [← ContinuousLinearMap.comp_apply x (spinProjection x), hx_pi,
      ← ContinuousLinearMap.comp_apply y (spinProjection y), hy_pi]
  have h2 : ⟪spinProjection y (x (spinProjection x u)), y v⟫_ℂ = ⟪x u, y v⟫_ℂ := by
    rw [symm_inner_of_isSelfAdjoint (isSelfAdjoint_spinProjection y),
      ← ContinuousLinearMap.comp_apply (spinProjection y) y, (comp_spinProjection_of_mem hy).2,
      ← ContinuousLinearMap.comp_apply x (spinProjection x), hx_pi]
  rw [h1, h2, ← symm_inner_of_isSelfAdjoint ((mem_cfsOperatorSet_iff H n x).mp hx).1 u (y v)]

/-- **Symmetry of the closed chain** (`prop:properties-of-closed-chain` part 2,
`main.tex:899, 912`). -/
theorem prop_properties_of_closed_chain_two [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) (hy : y ∈ cfsOperatorSet H n) (u v : H) :
    spinInnerProduct x u (closedChain x y v) = spinInnerProduct x (closedChain x y u) v := by
  simp_rw [← fermionicProjector_comp_eq_closedChain hy, ContinuousLinearMap.comp_apply]
  rw [prop_properties_of_closed_chain_one hx hy u _,
    prop_properties_of_closed_chain_one hy hx _ v]

/-- **Isospectrality of `closedChain x y` and `x ∘L y`** (`main.tex:915-916`). -/
theorem paddedCharpoly_closedChain_eq [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) (hy : y ∈ cfsOperatorSet H n) :
    (closedChain x y).paddedCharpoly (2 * n) = (x ∘L y).paddedCharpoly (2 * n) := by
  have hx' := (mem_cfsOperatorSet_iff H n x).mp hx
  have hy' := (mem_cfsOperatorSet_iff H n y).mp hy
  have hx_pi := (comp_spinProjection_of_mem hx).1
  have hpi_dim : Module.finrank ℂ (LinearMap.range (spinProjection x).toLinearMap) ≤ 2 * n := by
    have _ := finiteDimensional_range_of_mem_cfsOperatorSet hx
    exact (Submodule.finrank_mono (range_spinProjection_le hx)).trans
      (finrank_range_le_two_mul_of_mem_cfsOperatorSet hx)
  rw [show closedChain x y = spinProjection x ∘L (y ∘L x) by rw [closedChain_def, hx_pi],
    ContinuousLinearMap.paddedCharpoly_comp_comm
      (hasFiniteRange_spinProjection_of_mem_cfsOperatorSet hx)
      (hasFiniteRange_comp_of_mem_cfsOperatorSet hy) hpi_dim
      (finrank_range_comp_le_two_mul_of_mem_cfsOperatorSet hy),
    ContinuousLinearMap.comp_assoc, hx_pi]
  exact ContinuousLinearMap.paddedCharpoly_comp_comm hy'.2.1 hx'.2.1
    (finrank_range_le_two_mul_of_mem_cfsOperatorSet hy)
    (finrank_range_le_two_mul_of_mem_cfsOperatorSet hx)

end FermionicProjectorAndClosedChain

section CausalCorrelationAndErrata3

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **Causal correlation operator** (`def:causal-correlation-operator`, `main.tex:925-935`). -/
def causalCorrelationOperator (n : ℕ) (x y : H →L[ℂ] H) : H →L[ℂ] H :=
  @ite (H →L[ℂ] H) (IsSpacelike n x y) (Classical.propDecidable _) 0
    (closedChain x y ∘L spinProjection x)

theorem causalCorrelationOperator_def (n : ℕ) (x y : H →L[ℂ] H) :
    causalCorrelationOperator n x y = @ite (H →L[ℂ] H) (IsSpacelike n x y)
      (Classical.propDecidable _) 0 (closedChain x y ∘L spinProjection x) := by
  rw [causalCorrelationOperator]

@[simp]
theorem causalCorrelationOperator_of_isSpacelike {n : ℕ} {x y : H →L[ℂ] H}
    (hs : IsSpacelike n x y) : causalCorrelationOperator n x y = 0 := by
  rw [causalCorrelationOperator_def]; split_ifs; rfl

@[simp]
theorem causalCorrelationOperator_of_not_isSpacelike {n : ℕ} {x y : H →L[ℂ] H}
    (hns : ¬ IsSpacelike n x y) : causalCorrelationOperator n x y = closedChain x y := by
  rw [causalCorrelationOperator_def]; split_ifs; exact closedChain_comp_spinProjection x y

/-- **One-particle two-point correlation strength** (`def:1Pcorrelation`, `main.tex:940-946`):
$b_u(x, y) := (2n)^{-1}\,\mathrm{tr}_{\mathcal{H}}(\lvert u\rangle\langle u\rvert
\tilde{A}_{xy})$. -/
def oneParticleCorrelationStrength [CompleteSpace H] (n : ℕ) (u : H) (x y : H →L[ℂ] H) : ℂ :=
  (1 / (2 * (n : ℂ))) *
    (InnerProductSpace.rankOne ℂ u u ∘L causalCorrelationOperator n x y).operatorTrace

theorem oneParticleCorrelationStrength_def [CompleteSpace H] (n : ℕ) (u : H)
    (x y : H →L[ℂ] H) :
    oneParticleCorrelationStrength n u x y = (1 / (2 * (n : ℂ))) *
      (InnerProductSpace.rankOne ℂ u u ∘L causalCorrelationOperator n x y).operatorTrace := by
  rw [oneParticleCorrelationStrength]

theorem oneParticleCorrelationStrength_eq_inner [CompleteSpace H] (n : ℕ) (u : H)
    (x y : H →L[ℂ] H) :
    oneParticleCorrelationStrength n u x y =
      (1 / (2 * (n : ℂ))) * ⟪u, causalCorrelationOperator n x y u⟫_ℂ := by
  have hcomp : InnerProductSpace.rankOne ℂ u u ∘L causalCorrelationOperator n x y =
      InnerProductSpace.rankOne ℂ u ((causalCorrelationOperator n x y).adjoint u) := by
    ext1 w; simp [InnerProductSpace.rankOne_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [oneParticleCorrelationStrength_def, hcomp, ContinuousLinearMap.operatorTrace_rankOne,
    ContinuousLinearMap.adjoint_inner_left]

theorem oneParticleCorrelationStrength_eq_inner_physicalWaveFunction [CompleteSpace H] {n : ℕ}
    {x y : H →L[ℂ] H} (hns : ¬ IsSpacelike n x y) (u : H) :
    oneParticleCorrelationStrength n u x y =
      (1 / (2 * (n : ℂ))) * ⟪physicalWaveFunction u x, y (x (physicalWaveFunction u x))⟫_ℂ := by
  rw [oneParticleCorrelationStrength_eq_inner, causalCorrelationOperator_of_not_isSpacelike hns,
    closedChain_apply, ← symm_inner_of_isSelfAdjoint (isSelfAdjoint_spinProjection x) u
      (y (x (spinProjection x u))), physicalWaveFunction_def]

/-- **Errata Item 3, disproof 1** (Lemma 3.18 part 1, `main.tex:955, 960-969`):
`(b_u(x, y))^* = b_u(y, x)` fails in general for timelike `x, y ∈ cfs.spacetime` and `‖u‖ = 1`:
for `x = |e₀⟩⟨e₀|`, `y = |v⟩⟨v|` (`v = (e₀ + e₁)/√2`), `u = v`,
`b_v(x, y) = 1/8 ≠ 1/4 = b_v(y, x)`. -/
theorem errata_oneParticleCorrelation_conj_disproof :
    ∃ (cfs : CausalFermionSystem (EuclideanSpace ℂ (Fin 2)) 1)
      (x y : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (vec : EuclideanSpace ℂ (Fin 2)),
      x ∈ cfs.spacetime ∧ y ∈ cfs.spacetime ∧
      x ∈ cfsOperatorSet (EuclideanSpace ℂ (Fin 2)) 1 ∧
      y ∈ cfsOperatorSet (EuclideanSpace ℂ (Fin 2)) 1 ∧
      ‖vec‖ = 1 ∧ IsTimelike 1 x y ∧
      star (oneParticleCorrelationStrength 1 vec x y) ≠
        oneParticleCorrelationStrength 1 vec y x := by
  let E := EuclideanSpace ℂ (Fin 2); let b := EuclideanSpace.basisFun (Fin 2) ℂ
  obtain ⟨hb00, _, hb01, _⟩ := fin2_onb_inner b
  let v₀ : E := b 0; let v₁ : E := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (b 0 + b 1)
  let x := InnerProductSpace.rankOne ℂ v₀ v₀; let y := InnerProductSpace.rankOne ℂ v₁ v₁
  have hv₁_in := fin2_halfDiagVec_norm.1; have hv₁_nm := fin2_halfDiagVec_norm.2
  have hxm := rankOne_mem_cfs_fin2 v₀; have hym := rankOne_mem_cfs_fin2 v₁
  let cfs : CausalFermionSystem E 1 :=
    { measure := Measure.dirac x + Measure.dirac y
      measure_compl_cfsOperatorSet := by
        rw [add_apply, measure_dirac_compl_eq_zero_of_mem hxm,
          measure_dirac_compl_eq_zero_of_mem hym, add_zero] }
  have hv01 : ⟪v₀, v₁⟫_ℂ = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    simp [v₀, v₁, inner_smul_right, inner_add_right, hb01]
  have hv10 : ⟪v₁, v₀⟫_ℂ = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hv01, Complex.conj_ofReal]
  have htl := fin2_e0_halfDiag_timelike.1
  have hns_xy : ¬ IsSpacelike 1 x y := ((isTimelike_def 1 x y).mp htl).2
  have hns_yx : ¬ IsSpacelike 1 y x := (not_isSpacelike_comm hxm hym).mp hns_xy
  have hxv : x v₁ = ((1 / Real.sqrt 2 : ℝ) : ℂ) • v₀ := by
    simp [x, InnerProductSpace.rankOne_apply, hv01]
  have hyv : y v₀ = ((1 / Real.sqrt 2 : ℝ) : ℂ) • v₁ := by
    simp [y, InnerProductSpace.rankOne_apply, hv10]
  have hb_xy : oneParticleCorrelationStrength 1 v₁ x y = (1 / 8 : ℂ) := by
    rw [oneParticleCorrelationStrength_eq_inner,
      causalCorrelationOperator_of_not_isSpacelike hns_xy, closedChain_apply,
      fin2_spinProjection_rankOne_self (b.orthonormal.norm_eq_one 0)]
    have hx0 : x v₀ = v₀ := by rw [InnerProductSpace.rankOne_apply, hb00, one_smul]
    rw [hxv, map_smul, hx0, map_smul, hyv, smul_smul, fin2_sqrt2_inv_sq, map_smul, hxv, smul_smul,
      inner_smul_right, hv10, mul_assoc, fin2_sqrt2_inv_sq]; norm_num
  have hb_yx : oneParticleCorrelationStrength 1 v₁ y x = (1 / 4 : ℂ) := by
    rw [oneParticleCorrelationStrength_eq_inner,
      causalCorrelationOperator_of_not_isSpacelike hns_yx, closedChain_apply,
      fin2_spinProjection_rankOne_self hv₁_nm]
    have hy1 : y v₁ = v₁ := by rw [InnerProductSpace.rankOne_apply, hv₁_in, one_smul]
    rw [hy1, hy1, hxv, map_smul, hyv, smul_smul, fin2_sqrt2_inv_sq, inner_smul_right, hv₁_in,
      mul_one]; norm_num
  refine ⟨cfs, x, y, v₁, ?_, ?_, hxm, hym, hv₁_nm, htl, by rw [hb_xy, hb_yx]; norm_num⟩
  · rw [CausalFermionSystem.spacetime_def]; exact mem_support_dirac_add_left _ _
  · rw [CausalFermionSystem.spacetime_def]; exact mem_support_dirac_add_right _ _

/-- **Errata Item 3, disproof 2** (Lemma 3.18 part 2, `main.tex:956, 971-975`):
`b_u(x, y) ∈ ℝ` fails in general even when `x, y ∈ cfsRegularSet E 1 ∩ cfs.spacetime`,
`IsTimelike 1 x y`, and `closedChain x y` is diagonalizable (`IsSemisimple`, eigenspaces span `⊤`,
and admits an eigenbasis). Taking `x = diag(1, -1)`, `y = [[4, i], [-i, -1]]`, `u = (e₀ + e₁)/√2`
gives `b_u(x, y) = 5/4 - i/2`. -/
theorem errata_oneParticleCorrelation_real_disproof :
    ∃ (cfs : CausalFermionSystem (EuclideanSpace ℂ (Fin 2)) 1)
      (x y : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (vec : EuclideanSpace ℂ (Fin 2)),
      x ∈ cfs.spacetime ∧ y ∈ cfs.spacetime ∧
      x ∈ cfsRegularSet (EuclideanSpace ℂ (Fin 2)) 1 ∧
      y ∈ cfsRegularSet (EuclideanSpace ℂ (Fin 2)) 1 ∧
      ‖vec‖ = 1 ∧ IsTimelike 1 x y ∧
      Module.End.IsSemisimple (closedChain x y).toLinearMap ∧
      (⨆ μ : ℂ, Module.End.eigenspace (closedChain x y).toLinearMap μ) = ⊤ ∧
      (∃ (basis : Module.Basis (Fin 2) ℂ (EuclideanSpace ℂ (Fin 2))) (eig : Fin 2 → ℂ),
        ∀ i, closedChain x y (basis i) = eig i • basis i) ∧
      (oneParticleCorrelationStrength 1 vec x y).im ≠ 0 := by
  let E := EuclideanSpace ℂ (Fin 2); let b := EuclideanSpace.basisFun (Fin 2) ℂ
  obtain ⟨hb00, hb11, hb01, hb10⟩ := fin2_onb_inner b
  let x := InnerProductSpace.rankOne ℂ (b 0) (b 0) - InnerProductSpace.rankOne ℂ (b 1) (b 1)
  let y : E →L[ℂ] E := (4 : ℂ) • InnerProductSpace.rankOne ℂ (b 0) (b 0) +
    Complex.I • InnerProductSpace.rankOne ℂ (b 0) (b 1) +
    (-Complex.I) • InnerProductSpace.rankOne ℂ (b 1) (b 0) -
    InnerProductSpace.rankOne ℂ (b 1) (b 1)
  have hx0 : x (b 0) = b 0 := by simp [x, InnerProductSpace.rankOne_apply, hb10]
  have hx1 : x (b 1) = -b 1 := by simp [x, InnerProductSpace.rankOne_apply, hb01]
  have hy0 : y (b 0) = (4 : ℂ) • b 0 + (-Complex.I) • b 1 := by
    simp [y, InnerProductSpace.rankOne_apply, hb10]
  have hy1 : y (b 1) = Complex.I • b 0 - b 1 := by simp [y, InnerProductSpace.rankOne_apply, hb01]
  have hx_SA : IsSelfAdjoint x :=
    (isSelfAdjoint_rankOne_self (b 0)).sub (isSelfAdjoint_rankOne_self (b 1))
  have hy_SA : IsSelfAdjoint y := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro u v; change ⟪y u, v⟫_ℂ = ⟪u, y v⟫_ℂ
    simp only [y, sub_apply, add_apply, smul_apply, InnerProductSpace.rankOne_apply,
      inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, map_ofNat, Complex.conj_I, map_neg, neg_neg, inner_conj_symm]; ring
  have hx_reg : x ∈ cfsRegularSet E 1 := fin2_mem_cfsRegularSet_of_inner hx_SA
    (b.orthonormal.norm_eq_one 0) (b.orthonormal.norm_eq_one 1) (r := 1) (s := -1)
    zero_lt_one (by norm_num) (by rw [hx0, hb00]; push_cast; rfl)
    (by rw [hx1, inner_neg_right, hb11]; push_cast; rfl)
  have hy_reg : y ∈ cfsRegularSet E 1 := fin2_mem_cfsRegularSet_of_inner hy_SA
    (b.orthonormal.norm_eq_one 0) (b.orthonormal.norm_eq_one 1) (r := 4) (s := -1)
    (by norm_num) (by norm_num)
    (by rw [hy0, inner_add_right, inner_smul_right, inner_smul_right, hb00, hb01]; norm_num)
    (by rw [hy1, inner_sub_right, inner_smul_right, hb10, hb11]; norm_num)
  have hx_top : LinearMap.range x.toLinearMap = ⊤ := by
    rw [eq_top_iff]; intro w _
    rw [show w = ⟪b 0, w⟫_ℂ • b 0 + ⟪b 1, w⟫_ℂ • b 1 by
      simpa [Fin.sum_univ_two] using (b.sum_repr' w).symm]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ ⟨b 0, hx0⟩)
      (Submodule.smul_mem _ _ ⟨-b 1, by simp [hx1]⟩)
  have hcc_eq : closedChain x y = y ∘L x := by
    rw [closedChain_def, spinProjection_eq_id_of_range_eq_top
      LinearMap.HasFiniteRange.of_finite_dom hx_top,
      ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id]
  let cfs : CausalFermionSystem E 1 :=
    { measure := Measure.dirac x + Measure.dirac y
      measure_compl_cfsOperatorSet := by rw [add_apply,
        measure_dirac_compl_eq_zero_of_mem (cfsRegularSet_subset_cfsOperatorSet _ _ hx_reg),
        measure_dirac_compl_eq_zero_of_mem (cfsRegularSet_subset_cfsOperatorSet _ _ hy_reg),
        add_zero] }
  have hmat_xy := fin2_toMatrix_eq_of_apply b (x ∘L y) (a := (4 : ℂ)) (c := Complex.I)
    (d := Complex.I) (e := 1)
    (by simp [hy0, hx0, hx1]) (by simp [hy1, hx0, hx1, sub_eq_add_neg])
  let r₁ : ℝ := (5 + Real.sqrt 5) / 2; let r₂ : ℝ := (5 - Real.sqrt 5) / 2
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hr_sum : (r₁ : ℂ) + (r₂ : ℂ) = 5 := by norm_cast; dsimp [r₁, r₂]; ring
  have hr_prod : (r₁ : ℂ) * (r₂ : ℂ) = 5 := by norm_cast; dsimp [r₁, r₂]; nlinarith
  have hr_ne : r₁ ≠ r₂ := by
    have := Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5); dsimp [r₁, r₂]; linarith
  have hlt5 : Real.sqrt 5 < 5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have htimelike : IsTimelike 1 x y := by
    refine (fin2_isTimelike_of_charpoly (by dsimp [r₁]; positivity)
      (by dsimp [r₂]; linarith) hr_ne ?_).2
    rw [fin2_paddedCharpoly_eq, hmat_xy, Matrix.charpoly_fin_two]
    simp only [Matrix.trace_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.det_fin_two]
    rw [show (4 : ℂ) + 1 = (r₁ : ℂ) + r₂ by rw [hr_sum]; norm_num,
      show (4 : ℂ) * 1 - Complex.I * Complex.I = (r₁ : ℂ) * r₂ by
        rw [Complex.I_mul_I, hr_prod]; norm_num]
    simp only [map_add, map_mul]; ring
  let w₁ : E := Complex.I • b 0 + (4 - (r₁ : ℂ)) • b 1
  let w₂ : E := Complex.I • b 0 + (4 - (r₂ : ℂ)) • b 1
  have hyx0 : (y ∘L x) (b 0) = (4 : ℂ) • b 0 + (-Complex.I) • b 1 := by
    simp [ContinuousLinearMap.comp_apply, hx0, hy0]
  have hyx1 : (y ∘L x) (b 1) = (-Complex.I) • b 0 + b 1 := by
    simp [ContinuousLinearMap.comp_apply, hx1, hy1, neg_smul, sub_eq_add_neg]; abel
  have heig_w : ∀ r : ℝ, (r : ℂ) ^ 2 = 5 * (r : ℂ) - 5 →
      closedChain x y (Complex.I • b 0 + (4 - (r : ℂ)) • b 1) =
        (r : ℂ) • (Complex.I • b 0 + (4 - (r : ℂ)) • b 1) := fun r hr2 ↦ by
    rw [hcc_eq]; apply fin2_ext_inner b
    · simp only [map_add, map_smul, hyx0, hyx1, inner_add_right, inner_smul_right, hb00, hb01]
      ring
    · simp only [map_add, map_smul, hyx0, hyx1, inner_add_right, inner_smul_right, hb10, hb11]
      linear_combination -Complex.I_sq + hr2
  have hw₁_eig : closedChain x y w₁ = (r₁ : ℂ) • w₁ :=
    heig_w r₁ (by norm_cast; dsimp [r₁]; nlinarith)
  have hw₂_eig : closedChain x y w₂ = (r₂ : ℂ) • w₂ :=
    heig_w r₂ (by norm_cast; dsimp [r₂]; nlinarith)
  have hw_li : LinearIndependent ℂ ![w₁, w₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congrArg (fun z : E ↦ ⟪b 0, z⟫_ℂ) hc
    have h1 := congrArg (fun z : E ↦ ⟪b 1, z⟫_ℂ) hc
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, w₁, w₂,
      inner_add_right, inner_smul_right, hb00, hb01, hb10, hb11, mul_one, mul_zero,
      add_zero, zero_add, inner_zero_right] at h0 h1
    have hcs : c 0 + c 1 = 0 := mul_right_cancel₀ Complex.I_ne_zero (by linear_combination h0)
    have hc1 : c 1 = 0 := (mul_eq_zero.mp (by
      rw [eq_neg_of_add_eq_zero_left hcs] at h1; linear_combination h1 :
        ((r₁ : ℂ) - r₂) * c 1 = 0)).resolve_left
      (sub_ne_zero.mpr (Complex.ofReal_injective.ne hr_ne))
    have hc0 : c 0 = 0 := by linear_combination hcs - hc1
    intro i; fin_cases i <;> [exact hc0; exact hc1]
  have hw_span : ⊤ ≤ Submodule.span ℂ (Set.range ![w₁, w₂]) := (Submodule.eq_top_of_finrank_eq
    ((finrank_span_eq_card hw_li).trans (by simp [E, finrank_euclideanSpace]))).ge
  let eigBasis := Module.Basis.mk hw_li hw_span
  have heig_eval : ∀ i : Fin 2,
      closedChain x y (eigBasis i) = ![(r₁ : ℂ), (r₂ : ℂ)] i • eigBasis i := fun i ↦ by
    fin_cases i <;> simp [eigBasis, hw₁_eig, hw₂_eig]
  have hsemi : Module.End.IsSemisimple (closedChain x y).toLinearMap :=
    fin2_isSemisimple_of_eigenbasis _ eigBasis (Complex.ofReal_injective.ne hr_ne)
      (by simpa using heig_eval 0) (by simpa using heig_eval 1)
  have hsup : (⨆ μ : ℂ, Module.End.eigenspace (closedChain x y).toLinearMap μ) = ⊤ := by
    rw [eq_top_iff]
    refine hw_span.trans (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_))
    fin_cases i
    · exact Submodule.mem_iSup_of_mem _ (Module.End.mem_eigenspace_iff.mpr hw₁_eig)
    · exact Submodule.mem_iSup_of_mem _ (Module.End.mem_eigenspace_iff.mpr hw₂_eig)
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ); let u : E := c • (b 0 + b 1)
  have hns : ¬ IsSpacelike 1 x y := ((isTimelike_def 1 x y).mp htimelike).2
  have hb_val :
      oneParticleCorrelationStrength 1 u x y = (5 / 4 : ℂ) - (1 / 2 : ℂ) * Complex.I := by
    rw [oneParticleCorrelationStrength_eq_inner, causalCorrelationOperator_of_not_isSpacelike hns,
      hcc_eq]
    have hdot : ⟪u, (y ∘L x) u⟫_ℂ = (5 / 2 : ℂ) - Complex.I := by
      simp only [u, c, map_smul, map_add, hyx0, hyx1, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, inner_add_left, inner_add_right, hb00, hb01, hb10, hb11]
      linear_combination ((5 : ℂ) - 2 * Complex.I) * fin2_sqrt2_inv_sq
    rw [hdot]; ring
  refine ⟨cfs, x, y, u, ?_, ?_, hx_reg, hy_reg, fin2_halfDiagVec_norm.2, htimelike, hsemi, hsup,
    ⟨eigBasis, ![(r₁ : ℂ), (r₂ : ℂ)], heig_eval⟩, by rw [hb_val]; norm_num⟩
  · rw [CausalFermionSystem.spacetime_def]; exact mem_support_dirac_add_left _ _
  · rw [CausalFermionSystem.spacetime_def]; exact mem_support_dirac_add_right _ _

/-- **Sharp conjugate formula for `oneParticleCorrelationStrength`** (`main.tex:965-969`). -/
theorem oneParticleCorrelationStrength_conj_eq [CompleteSpace H] {n : ℕ}
    {x y : H →L[ℂ] H} (hx : x ∈ cfsOperatorSet H n) (hy : y ∈ cfsOperatorSet H n) (u : H) :
    star (oneParticleCorrelationStrength n u x y) = (1 / (2 * (n : ℂ))) *
      @ite ℂ (IsSpacelike n x y) (Classical.propDecidable _) 0
        ⟪physicalWaveFunction u x, x (y (physicalWaveFunction u x))⟫_ℂ := by
  have hx_SA := ((mem_cfsOperatorSet_iff H n x).mp hx).1
  have hy_SA := ((mem_cfsOperatorSet_iff H n y).mp hy).1
  by_cases hs : IsSpacelike n x y
  · rw [oneParticleCorrelationStrength_eq_inner, causalCorrelationOperator_of_isSpacelike hs]
    split_ifs; simp
  · rw [oneParticleCorrelationStrength_eq_inner_physicalWaveFunction hs, star_mul']; split_ifs
    rw [show star (1 / (2 * (n : ℂ))) = 1 / (2 * (n : ℂ)) by
        rw [Complex.star_def, show (1 / (2 * (n : ℂ))) = ((1 / (2 * (n : ℝ)) : ℝ) : ℂ) by
          push_cast; rfl, Complex.conj_ofReal],
      Complex.star_def, inner_conj_symm, symm_inner_of_isSelfAdjoint hy_SA,
      symm_inner_of_isSelfAdjoint hx_SA]

/-- **Sharp repair 1 for Lemma 3.18 part 1**: if
`physicalWaveFunction u x = physicalWaveFunction u y`, then `(b_u(x, y))^* = b_u(y, x)`. -/
theorem oneParticleCorrelationStrength_conj_eq_swap_of_waveFunction_eq [CompleteSpace H] {n : ℕ}
    {x y : H →L[ℂ] H} (hx : x ∈ cfsOperatorSet H n) (hy : y ∈ cfsOperatorSet H n) {u : H}
    (hpsi : physicalWaveFunction u x = physicalWaveFunction u y) :
    star (oneParticleCorrelationStrength n u x y) = oneParticleCorrelationStrength n u y x := by
  by_cases hs : IsSpacelike n x y
  · rw [oneParticleCorrelationStrength_eq_inner, causalCorrelationOperator_of_isSpacelike hs,
      oneParticleCorrelationStrength_eq_inner,
      causalCorrelationOperator_of_isSpacelike ((isSpacelike_comm hx hy).mp hs)]; simp
  · rw [oneParticleCorrelationStrength_conj_eq hx hy u,
      oneParticleCorrelationStrength_eq_inner_physicalWaveFunction
        ((not_isSpacelike_comm hx hy).mp hs), ← hpsi]
    split_ifs; rfl

theorem oneParticleCorrelationStrength_im_eq_zero_of_isSpacelike [CompleteSpace H] {n : ℕ}
    {x y : H →L[ℂ] H} (hs : IsSpacelike n x y) (u : H) :
    (oneParticleCorrelationStrength n u x y).im = 0 := by
  rw [oneParticleCorrelationStrength_eq_inner, causalCorrelationOperator_of_isSpacelike hs]; simp

/-- **Sharp repair 2 for Lemma 3.18 (commuting case)**. -/
theorem oneParticleCorrelationStrength_comm_of_commute [CompleteSpace H] {n : ℕ}
    {x y : H →L[ℂ] H} (hx : x ∈ cfsOperatorSet H n) (hy : y ∈ cfsOperatorSet H n)
    (hcomm : Commute x y) (u : H) :
    oneParticleCorrelationStrength n u x y = oneParticleCorrelationStrength n u y x ∧
      star (oneParticleCorrelationStrength n u x y) = oneParticleCorrelationStrength n u y x ∧
      (oneParticleCorrelationStrength n u x y).im = 0 := by
  have hx' := (mem_cfsOperatorSet_iff H n x).mp hx
  have hy' := (mem_cfsOperatorSet_iff H n y).mp hy
  obtain ⟨hx_pi, hpi_x⟩ := comp_spinProjection_of_mem hx
  obtain ⟨hy_pi, hpi_y⟩ := comp_spinProjection_of_mem hy
  have hxy_eq : x ∘L y = y ∘L x := hcomm
  have hcc_xy : closedChain x y = x ∘L y := by
    rw [closedChain_def, hx_pi, ← hxy_eq, ← ContinuousLinearMap.comp_assoc, hpi_x]
  have hcc_yx : closedChain y x = x ∘L y := by
    rw [closedChain_def, hy_pi, hxy_eq, ← ContinuousLinearMap.comp_assoc, hpi_y, ← hxy_eq]
  have hSA_xy : IsSelfAdjoint (x ∘L y) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      hx'.1.adjoint_eq, hy'.1.adjoint_eq, hxy_eq]
  by_cases hs : IsSpacelike n x y
  · rw [oneParticleCorrelationStrength_eq_inner, causalCorrelationOperator_of_isSpacelike hs,
      oneParticleCorrelationStrength_eq_inner,
      causalCorrelationOperator_of_isSpacelike ((isSpacelike_comm hx hy).mp hs)]; simp
  · have hns' := (not_isSpacelike_comm hx hy).mp hs
    have him_in : (⟪u, (x ∘L y) u⟫_ℂ).im = 0 := by
      rw [← Complex.conj_eq_iff_im, inner_conj_symm, symm_inner_of_isSelfAdjoint hSA_xy]
    have heq :
        oneParticleCorrelationStrength n u x y = oneParticleCorrelationStrength n u y x := by
      rw [oneParticleCorrelationStrength_eq_inner, oneParticleCorrelationStrength_eq_inner,
        causalCorrelationOperator_of_not_isSpacelike hs,
        causalCorrelationOperator_of_not_isSpacelike hns', hcc_xy, hcc_yx]
    have him : (oneParticleCorrelationStrength n u x y).im = 0 := by
      rw [oneParticleCorrelationStrength_eq_inner,
        causalCorrelationOperator_of_not_isSpacelike hs, hcc_xy,
        show ⟪u, (x ∘L y) u⟫_ℂ = ((⟪u, (x ∘L y) u⟫_ℂ).re : ℂ) from Complex.ext rfl him_in,
        show (1 / (2 * (n : ℂ))) = ((1 / (2 * (n : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_mul, Complex.ofReal_im]
    exact ⟨heq, by rw [← heq, Complex.star_def, Complex.conj_eq_iff_im.mpr him], him⟩

/-- **Sharp repair 3 for Lemma 3.18 part 2 (eigenvector case)**. -/
theorem oneParticleCorrelationStrength_im_eq_zero_of_eigenvector [CompleteSpace H] {n : ℕ}
    {x y : H →L[ℂ] H} (hx : x ∈ cfsOperatorSet H n) (hy : y ∈ cfsOperatorSet H n)
    (ht : IsTimelike n x y) {u : H} {μ : ℂ} (heig : closedChain x y u = μ • u) :
    (oneParticleCorrelationStrength n u x y).im = 0 := by
  have hns : ¬ IsSpacelike n x y := ((isTimelike_def n x y).mp ht).2
  rw [oneParticleCorrelationStrength_eq_inner, causalCorrelationOperator_of_not_isSpacelike hns,
    heig, inner_smul_right]
  by_cases hμ0 : μ = 0
  · simp [hμ0]
  · by_cases hu0 : u = 0
    · simp [hu0]
    · let V := LinearMap.range (closedChain x y).toLinearMap
      have _ := finiteDimensional_range_of_mem_cfsOperatorSet hx
      have hV_le : V ≤ LinearMap.range x.toLinearMap := by
        rintro _ ⟨w, rfl⟩; change closedChain x y w ∈ LinearMap.range x.toLinearMap
        rw [closedChain_apply]; exact range_spinProjection_le hx ⟨_, rfl⟩
      have _ : FiniteDimensional ℂ V := Submodule.finiteDimensional_of_le hV_le
      have hV_dim : Module.finrank ℂ V ≤ 2 * n :=
        (Submodule.finrank_mono hV_le).trans (finrank_range_le_two_mul_of_mem_cfsOperatorSet hx)
      have huV : u ∈ V := ⟨μ⁻¹ • u, by
        change closedChain x y (μ⁻¹ • u) = u
        rw [map_smul, heig, smul_smul, inv_mul_cancel₀ hμ0, one_smul]⟩
      let fV : Module.End ℂ V := (closedChain x y).toLinearMap.restrict
        fun z (_ : z ∈ V) ↦ LinearMap.mem_range_self _ z
      have hev : fV.HasEigenvalue μ := by
        rw [Module.End.hasEigenvalue_iff]; intro hbot
        have hmem : (⟨u, huV⟩ : V) ∈ fV.eigenspace μ := by
          rw [Module.End.mem_eigenspace_iff]; ext; exact heig
        rw [hbot] at hmem; exact hu0 (congrArg Subtype.val hmem)
      have hroot_pad : ((closedChain x y).paddedCharpoly (2 * n)).IsRoot μ := by
        rw [← ContinuousLinearMap.paddedCharpoly_eq_of_range_le (m := 2 * n)
          (T := closedChain x y) (V := V) le_rfl hV_dim, Polynomial.IsRoot.def,
          Polynomial.eval_mul, (Module.End.hasEigenvalue_iff_isRoot_charpoly fV μ).mp hev,
          mul_zero]
      rw [paddedCharpoly_closedChain_eq hx hy] at hroot_pad
      have hμ_im : μ.im = 0 := ((isTimelike_def n x y).mp ht).1 μ (by
        rw [eigenvalueMultiset_def,
          Polynomial.mem_roots (ContinuousLinearMap.paddedCharpoly_monic _ _).ne_zero]
        exact hroot_pad)
      have him_u : (⟪u, u⟫_ℂ).im = 0 := by rw [← Complex.conj_eq_iff_im, inner_conj_symm]
      rw [show μ = (μ.re : ℂ) from Complex.ext rfl hμ_im,
        show ⟪u, u⟫_ℂ = ((⟪u, u⟫_ℂ).re : ℂ) from Complex.ext rfl him_u,
        show (1 / (2 * (n : ℂ))) = ((1 / (2 * (n : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_im]

private lemma operatorTrace_closedChain [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) : (closedChain x y).operatorTrace = (y ∘L x).operatorTrace := by
  have hx_pi := (comp_spinProjection_of_mem hx).1
  have htc :=
    hasFiniteRange_mem_traceClass (hasFiniteRange_spinProjection_of_mem_cfsOperatorSet hx)
  calc (closedChain x y).operatorTrace
      = (spinProjection x ∘L (y ∘L x ∘L spinProjection x)).operatorTrace := by
          rw [closedChain_def]
    _ = ((y ∘L x ∘L spinProjection x) ∘L spinProjection x).operatorTrace :=
          (ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass htc _).symm
    _ = (y ∘L (x ∘L (spinProjection x ∘L spinProjection x))).operatorTrace := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = (y ∘L x).operatorTrace := by rw [spinProjection_idem, hx_pi]

/-- **Total two-point correlation strength** (`main.tex:981-986`). -/
def totalCorrelationStrength [CompleteSpace H] (n : ℕ) (x y : H →L[ℂ] H) : ℂ :=
  (1 / (2 * (n : ℂ))) * (causalCorrelationOperator n x y).operatorTrace

theorem totalCorrelationStrength_def [CompleteSpace H] (n : ℕ) (x y : H →L[ℂ] H) :
    totalCorrelationStrength n x y =
      (1 / (2 * (n : ℂ))) * (causalCorrelationOperator n x y).operatorTrace := by
  rw [totalCorrelationStrength]

/-- Hilbert-basis sum decomposition $b(x, y) = \sum_i b_{u_i}(x, y)$ (`main.tex:985`). -/
theorem totalCorrelationStrength_eq_tsum [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) {ι : Type*} (b : HilbertBasis ι ℂ H) :
    HasSum (fun i : ι ↦ oneParticleCorrelationStrength n (b i) x y)
      (totalCorrelationStrength n x y) ∧
      ∑' i : ι, oneParticleCorrelationStrength n (b i) x y = totalCorrelationStrength n x y := by
  have hFR : (causalCorrelationOperator n x y).toLinearMap.HasFiniteRange := by
    by_cases hs : IsSpacelike n x y
    · rw [causalCorrelationOperator_of_isSpacelike hs]; exact LinearMap.HasFiniteRange.zero
    · rw [causalCorrelationOperator_of_not_isSpacelike hs, closedChain_def]
      exact (hasFiniteRange_spinProjection_of_mem_cfsOperatorSet hx).comp_right _
  have htc := hasFiniteRange_mem_traceClass hFR
  have hsum_tr : HasSum (fun i : ι ↦ ⟪b i, causalCorrelationOperator n x y (b i)⟫_ℂ)
      (causalCorrelationOperator n x y).operatorTrace := by
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass htc b]
    have hd := ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass htc b
    rw [ContinuousLinearMap.hasSummableDiagonalTrace_iff] at hd; exact hd.hasSum
  have hsum : HasSum (fun i : ι ↦ oneParticleCorrelationStrength n (b i) x y)
      (totalCorrelationStrength n x y) := by
    simp_rw [oneParticleCorrelationStrength_eq_inner]; rw [totalCorrelationStrength_def]
    exact hsum_tr.const_smul (1 / (2 * (n : ℂ)))
  exact ⟨hsum, hsum.tsum_eq⟩

theorem totalCorrelationStrength_eq_sum [CompleteSpace H] {n : ℕ}
    {x y : H →L[ℂ] H} (hx : x ∈ cfsOperatorSet H n) {ι : Type*} [Fintype ι]
    (u : OrthonormalBasis ι ℂ H) :
    ∑ i : ι, oneParticleCorrelationStrength n (u i) x y = totalCorrelationStrength n x y := by
  have h := (totalCorrelationStrength_eq_tsum (y := y) hx u.toHilbertBasis).2
  rw [tsum_fintype] at h; simpa [OrthonormalBasis.coe_toHilbertBasis] using h

/-- Symmetry $b(x, y) = b(y, x)$ on `cfsOperatorSet H n`. -/
theorem totalCorrelationStrength_comm [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) (hy : y ∈ cfsOperatorSet H n) :
    totalCorrelationStrength n x y = totalCorrelationStrength n y x := by
  by_cases hs : IsSpacelike n x y
  · rw [totalCorrelationStrength_def, causalCorrelationOperator_of_isSpacelike hs,
      totalCorrelationStrength_def,
      causalCorrelationOperator_of_isSpacelike ((isSpacelike_comm hx hy).mp hs)]
  · rw [totalCorrelationStrength_def, causalCorrelationOperator_of_not_isSpacelike hs,
      operatorTrace_closedChain hx, totalCorrelationStrength_def,
      causalCorrelationOperator_of_not_isSpacelike ((not_isSpacelike_comm hx hy).mp hs),
      operatorTrace_closedChain hy,
      ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass
        (hasFiniteRange_mem_traceClass ((mem_cfsOperatorSet_iff H n x).mp hx).2.1) y]

/-- **Reality of the total two-point correlation strength** (`main.tex:992-999`):
for all `x, y ∈ cfsOperatorSet H n`, `(totalCorrelationStrength n x y).im = 0`. -/
theorem lemma_totalCorrelationStrength_real [CompleteSpace H] {n : ℕ} {x y : H →L[ℂ] H}
    (hx : x ∈ cfsOperatorSet H n) (hy : y ∈ cfsOperatorSet H n) :
    (totalCorrelationStrength n x y).im = 0 := by
  have hx' := (mem_cfsOperatorSet_iff H n x).mp hx
  have hy' := (mem_cfsOperatorSet_iff H n y).mp hy
  by_cases hs : IsSpacelike n x y
  · rw [totalCorrelationStrength_def, causalCorrelationOperator_of_isSpacelike hs]; simp
  · have hconj : starRingEnd ℂ (closedChain x y).operatorTrace =
        (closedChain x y).operatorTrace := by
      rw [operatorTrace_closedChain hx, ← Complex.star_def,
        ← ContinuousLinearMap.operatorTrace_adjoint, ContinuousLinearMap.adjoint_comp,
        hx'.1.adjoint_eq, hy'.1.adjoint_eq,
        ContinuousLinearMap.operatorTrace_comp_comm_of_mem_traceClass
          (hasFiniteRange_mem_traceClass hy'.2.1) x]
    rw [totalCorrelationStrength_def, causalCorrelationOperator_of_not_isSpacelike hs,
      show (closedChain x y).operatorTrace = (((closedChain x y).operatorTrace).re : ℂ) from
        Complex.ext rfl (Complex.conj_eq_iff_im.mp hconj),
      show (1 / (2 * (n : ℂ))) = ((1 / (2 * (n : ℝ)) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_mul, Complex.ofReal_im]

end CausalCorrelationAndErrata3

end Papers.arxiv_2504_19272

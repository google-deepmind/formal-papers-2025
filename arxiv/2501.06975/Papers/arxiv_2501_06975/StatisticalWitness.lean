module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongseok Lim, Kyeongsik Nam, Jinwon Sohn,
   "Monotone Curve Estimation via Convex Duality", arXiv:2501.06975 (v2),
   https://arxiv.org/abs/2501.06975v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06975.EmpiricalMSE
public import Papers.arxiv_2501_06975.Existence

import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Non-Degenerate Joint-Hypothesis Witness for Statistical MSE Bounds

Constructs an explicit, non-degenerate finite probability space and additive monotone curve model
in dimension $k = 2$ with sample size $n = 2$ and strictly positive noise variance
$\mathbb{E}[\|\mathbf{R}_0\|^2] = 2 > 0$, verifying that all joint hypotheses of:

- `Papers.arxiv_2501_06975.expected_empiricalMSE_le` (`Theorem \ref{main}`, general noise),
- `Papers.arxiv_2501_06975.expected_empiricalMSE_le_of_uncorrelated` (`Theorem \ref{main}`,
  uncorrelated noise),
- `Papers.arxiv_2501_06975.abs_generalizedMSE_sub_empiricalMSE_le` (`Theorem \ref{cor:gen_error}`,
  generalization gap),
- `Papers.arxiv_2501_06975.generalizedMSE_le` and
  `Papers.arxiv_2501_06975.generalizedMSE_le_of_uncorrelated` (`Theorem \ref{cor:gen_error}`,
  combined generalized MSE bounds)

are simultaneously satisfiable without vacuity.
-/

public section

noncomputable section

namespace Papers.arxiv_2501_06975

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

section WitnessConstructions

private def boolHalf : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count

private lemma isProbabilityMeasure_boolHalf : IsProbabilityMeasure boolHalf := by
  refine ⟨?_⟩
  rw [boolHalf, smul_apply, smul_eq_mul, Measure.count_univ]
  simp [ENNReal.inv_mul_cancel]

private instance : IsProbabilityMeasure boolHalf := isProbabilityMeasure_boolHalf

private lemma boolHalf_real_singleton (b : Bool) : boolHalf.real {b} = 1 / 2 := by
  rw [Measure.real, boolHalf, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
  norm_num

private def rad (b : Bool) : ℝ := if b then 1 else -1

private lemma rad_mem_Icc (b : Bool) : rad b ∈ Set.Icc (-1 : ℝ) 1 := by
  cases b <;> simp [rad]

private lemma integral_rad : ∫ b, rad b ∂boolHalf = 0 := by
  rw [integral_fintype (μ := boolHalf) (f := rad) Integrable.of_finite]
  simp [boolHalf_real_singleton, rad]

private lemma integral_rad_sq : ∫ b, (rad b) ^ 2 ∂boolHalf = 1 := by
  rw [integral_fintype (μ := boolHalf) (f := fun b ↦ (rad b) ^ 2) Integrable.of_finite]
  simp [boolHalf_real_singleton, rad]

private abbrev RowSpace : Type := Fin 6 → Bool
private abbrev SampleSpace : Type := Fin 2 → RowSpace
private abbrev BaseSampleSpace : Type := Fin 2 → Fin 3 → Bool

private def rowMeas : Measure RowSpace := Measure.pi fun _ : Fin 6 ↦ boolHalf
private def sampleMeas : Measure SampleSpace := Measure.pi fun _ : Fin 2 ↦ rowMeas

private instance : IsProbabilityMeasure rowMeas := Measure.pi.instIsProbabilityMeasure _
private instance : IsProbabilityMeasure sampleMeas := Measure.pi.instIsProbabilityMeasure _

private def mkSignal (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![rad b, rad b]

private def mkNoise (b₁ b₂ : Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![rad b₁, rad b₂]

private lemma diagSum_add_mem_Icc (b₀ b₁ b₂ : Bool) :
    diagSum (mkSignal b₀ + mkNoise b₁ b₂) ∈ Set.Icc (-4 : ℝ) 4 := by
  rw [diagSum_add, diagSum_apply, diagSum_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [mkSignal, mkNoise, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h₀ := rad_mem_Icc b₀
  have h₁ := rad_mem_Icc b₁
  have h₂ := rad_mem_Icc b₂
  rw [Set.mem_Icc] at h₀ h₁ h₂ ⊢
  constructor <;> linarith

private lemma measurePreserving_of_equiv_singleton {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) (e : α ≃ α)
    (h : ∀ x : α, μ {e x} = μ {x}) : MeasurePreserving e μ μ := by
  refine ⟨Measurable.of_discrete, ?_⟩
  rw [Measure.ext_iff_singleton]
  intro x
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton x)]
  have hpre : (e ⁻¹' {x} : Set α) = {e.symm x} := by
    ext y; simp [Equiv.eq_symm_apply]
  rw [hpre, ← h (e.symm x), Equiv.apply_symm_apply]

private def swapRowPerm : Equiv.Perm (Fin 6) :=
  Equiv.swap (0 : Fin 6) 3 * Equiv.swap 1 4 * Equiv.swap 2 5

private def swapRowEquiv : RowSpace ≃ RowSpace where
  toFun r i := r (swapRowPerm i)
  invFun r i := r (swapRowPerm.symm i)
  left_inv r := by ext i; simp
  right_inv r := by ext i; simp

private lemma swapRowPerm_zero : swapRowPerm 0 = 3 := by decide
private lemma swapRowPerm_one : swapRowPerm 1 = 4 := by decide
private lemma swapRowPerm_two : swapRowPerm 2 = 5 := by decide

private lemma measurePreserving_swapRow : MeasurePreserving swapRowEquiv rowMeas rowMeas := by
  refine measurePreserving_of_equiv_singleton rowMeas swapRowEquiv fun r ↦ ?_
  have hsing : ∀ r' : RowSpace, rowMeas {r'} = (1 / 2 : ℝ≥0∞) ^ 6 := fun r' ↦ by
    rw [rowMeas, Measure.pi_singleton]
    simp only [boolHalf, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hsing (swapRowEquiv r), hsing r]

private lemma swapRowEquiv_apply_zero (r : RowSpace) : swapRowEquiv r 0 = r 3 := by
  change r (swapRowPerm 0) = r 3
  rw [swapRowPerm_zero]

private lemma swapRowEquiv_apply_one (r : RowSpace) : swapRowEquiv r 1 = r 4 := by
  change r (swapRowPerm 1) = r 4
  rw [swapRowPerm_one]

private lemma swapRowEquiv_apply_two (r : RowSpace) : swapRowEquiv r 2 = r 5 := by
  change r (swapRowPerm 2) = r 5
  rw [swapRowPerm_two]

private abbrev FlatSampleSpace : Type := Fin 2 × Fin 6 → Bool

private def flatSampleMeas : Measure FlatSampleSpace := Measure.pi fun _ : Fin 2 × Fin 6 ↦ boolHalf

private def flatSampleEquiv : SampleSpace ≃ FlatSampleSpace where
  toFun ω p := ω p.1 p.2
  invFun r m i := r (m, i)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma measurePreserving_flatSampleEquiv :
    MeasurePreserving flatSampleEquiv sampleMeas flatSampleMeas := by
  refine ⟨Measurable.of_discrete, ?_⟩
  rw [Measure.ext_iff_singleton]
  intro r
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton r)]
  have hpre : (flatSampleEquiv ⁻¹' {r} : Set SampleSpace) = {flatSampleEquiv.symm r} := by
    ext ω; simp [Equiv.eq_symm_apply]
  have hsing_sample : sampleMeas {flatSampleEquiv.symm r} = (1 / 2 : ℝ≥0∞) ^ 12 := by
    rw [sampleMeas, Measure.pi_singleton]
    have hrow : ∀ x : RowSpace, rowMeas {x} = (1 / 2 : ℝ≥0∞) ^ 6 := fun x ↦ by
      rw [rowMeas, Measure.pi_singleton]
      simp only [boolHalf, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp only [hrow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul]
  have hsing_flat : flatSampleMeas {r} = (1 / 2 : ℝ≥0∞) ^ 12 := by
    rw [flatSampleMeas, Measure.pi_singleton]
    simp only [boolHalf, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, Fintype.card_prod]
  rw [hpre, hsing_sample, hsing_flat]

private lemma indepFun_precomp_measurePreserving {Ω Ω' α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} {ν : Measure Ω'} {φ : Ω → Ω'} (hmp : MeasurePreserving φ μ ν)
    {f : Ω' → α} {g : Ω' → β} (hf : Measurable f) (hg : Measurable g)
    (h : IndepFun f g ν) : IndepFun (f ∘ φ) (g ∘ φ) μ := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul] at h ⊢
  intro s t hs ht
  rw [Set.preimage_comp, Set.preimage_comp, ← Set.preimage_inter,
    hmp.measure_preimage (hf hs).nullMeasurableSet,
    hmp.measure_preimage (hg ht).nullMeasurableSet,
    hmp.measure_preimage ((hf hs).inter (hg ht)).nullMeasurableSet]
  exact h s t hs ht

end WitnessConstructions

/-- Unconditional, non-degenerate joint-hypothesis witness for `expected_empiricalMSE_le`,
`expected_empiricalMSE_le_of_uncorrelated`, `abs_generalizedMSE_sub_empiricalMSE_le`,
`generalizedMSE_le`, and `generalizedMSE_le_of_uncorrelated` in dimension `k = 2` with sample
size `n = 2` and positive noise second moment `∫ ‖R₀‖² = 2 > 0`. -/
theorem statistical_mse_nonvacuity :
    ∃ (Ω : Type) (instM : MeasurableSpace Ω) (P : @Measure Ω instM)
      (_ : @IsProbabilityMeasure Ω instM P)
      (f : Fin 2 → ℝ → ℝ)
      (U R X : Fin 2 → Ω → EuclideanSpace ℝ (Fin 2))
      (R₀ Y₀ : Ω → EuclideanSpace ℝ (Fin 2))
      (fHat : Ω → AdmissibleTuple 2 0 0 1 0),
      (0 : ℝ) < @integral Ω ℝ _ _ _ P (fun ω ↦ ‖R₀ ω‖ ^ 2) ∧
      (∀ i : Fin 2, f i ∈ admissibleClass 0 0 1 0) ∧
      IsCConjugate (coeTuple f) ∧
      (∀ m ω, X m ω = U m ω + R m ω) ∧
      (∀ m, Measurable (U m)) ∧
      (∀ m, Measurable (R m)) ∧
      Measurable Y₀ ∧
      (∀ m, ∀ᵐ ω ∂P, U m ω ∈ zeroSetGamma (coeTuple f)) ∧
      (∀ m, IndepFun (U m) (R m) P) ∧
      (∀ m, ∀ i : Fin 2, ∫ ω, (R m ω).ofLp i ∂P = 0) ∧
      (∀ m, ∫ ω, ‖R m ω‖ ^ 2 ∂P = ∫ ω, ‖R₀ ω‖ ^ 2 ∂P) ∧
      (∀ m, Integrable (fun ω ↦ ‖X m ω‖ ^ 2) P) ∧
      iIndepFun X P ∧
      (∀ m, IdentDistrib (X m) Y₀ P P) ∧
      (∀ᵐ ω ∂P, diagSum (Y₀ ω) ∈ Set.Icc (-4 : ℝ) 4) ∧
      (∀ ω, IsCConjugate (coeTuple (fun i ↦ (fHat ω i).1))) ∧
      (∀ ω, (2 : ℝ)⁻¹ * ∑ m : Fin 2, lossIntegrand 1 (fun i ↦ (fHat ω i).1) (X m ω) ≤
        (2 : ℝ)⁻¹ * ∑ m : Fin 2, lossIntegrand 1 f (X m ω)) ∧
      Measurable fHat ∧
      IndepFun fHat Y₀ P ∧
      (∀ m, AEStronglyMeasurable
        (fun ω ↦ curveFromRealTuple (fun i ↦ (fHat ω i).1) (diagSum (X m ω))) P) ∧
      (∀ m, ∀ i j : Fin 2, i ≠ j → ∫ ω, (R m ω).ofLp i * (R m ω).ofLp j ∂P = 0) := by
  let f : Fin 2 → ℝ → ℝ := fun _ t ↦ t ^ 2 / 2
  have hf_adm : ∀ i : Fin 2, f i ∈ admissibleClass 0 0 1 0 := fun i ↦ by
    have hc2 : ContDiff ℝ 2 (f i) := (contDiff_id.pow 2).div_const 2
    have hd1 : deriv (f i) = fun t : ℝ ↦ t := by
      ext t
      have hh : HasDerivAt (f i) t t := by
        convert ((hasDerivAt_pow 2 t).div_const 2) using 1
        ring
      exact hh.deriv
    have hd2 : iteratedDeriv 2 (f i) = fun _ : ℝ ↦ 1 := by
      ext t
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd1, deriv_id'']
    rw [mem_admissibleClass_iff]
    refine ⟨hc2, by simp [f], by simp [hd1], fun x ↦ by rw [hd2]; norm_num,
      fun x y ↦ by rw [hd2]; simp⟩
  have hf_plc : ∀ i : Fin 2, IsProperLscConvex (coeTuple f i) := fun i ↦ by
    rw [show coeTuple f i = fun t ↦ (f i t : EReal) from funext (coeTuple_apply f i)]
    exact isProperLscConvex_coe_of_mem_admissibleClass (hf_adm i)
  have hf_dual : IsInDuality (coeTuple f) := by
    rw [isInDuality_def]
    refine ⟨hf_plc, fun x ↦ ?_⟩
    rw [lossH_coeTuple, ← EReal.coe_zero, EReal.coe_le_coe_iff, lossHReal_apply,
      Fin.sum_univ_two, multiCost_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [f]
    norm_num
    nlinarith [sq_nonneg (x.ofLp 0 - x.ofLp 1)]
  have hf_cconj : IsCConjugate (coeTuple f) := by
    have hid : ∀ s : ℝ, diagSum (curveFromTuple (coeTuple f) s) = s := fun s ↦ by
      have hprox : ∀ i : Fin 2, TauCeti.proximalMap (coeTuple f i) 1 s = s / 2 := fun i ↦ by
        have hcoe : coeTuple f i = fun u : ℝ ↦ ((u ^ 2 / 2 : ℝ) : EReal) := by
          funext u; rw [coeTuple_apply]
        have hsub := TauCeti.smul_sub_proximalMap_mem_subdifferential (hf_plc i).isProper
          (hf_plc i).convex_epigraph (hf_plc i).lowerSemicontinuous one_pos s
        simp only [NNReal.coe_one, inv_one, one_smul] at hsub
        rw [hcoe] at hsub ⊢
        set p := TauCeti.proximalMap (fun u : ℝ ↦ ((u ^ 2 / 2 : ℝ) : EReal)) 1 s
        rw [TauCeti.mem_subdifferential_coe_iff] at hsub
        have h1 := hsub (s - p)
        simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial] at h1
        have hsq : (2 * p - s) ^ 2 ≤ 0 := by nlinarith
        have hzero : (2 * p - s) ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
        rw [sq_eq_zero_iff] at hzero
        linarith
      rw [diagSum_def, Fin.sum_univ_two]
      simp [curveFromTuple_apply_ofLp, hprox]
    have hne : (zeroSetGamma (coeTuple f)).Nonempty := by
      refine ⟨mkSignal true, ?_⟩
      rw [mem_zeroSetGamma_iff, lossH_coeTuple, ← EReal.coe_zero, EReal.coe_eq_coe_iff,
        lossHReal_apply, Fin.sum_univ_two, multiCost_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [mkSignal, f]
      ring
    exact isCConjugate_of_diagSum_curveFromTuple_and_nonempty (by decide) hf_dual hid hne
  let Xbase : Fin 2 → BaseSampleSpace → EuclideanSpace ℝ (Fin 2) :=
    fun m b ↦ mkSignal (b m 0) + mkNoise (b m 1) (b m 2)
  obtain ⟨fHatBase, _, hfHatBase_min⟩ :=
    exists_measurable_cConj_empirical_minimizer (k := 2) (n := 2) (by decide) Xbase
      (fun _ ↦ Measurable.of_discrete) (le_rfl : (0 : ℝ) ≤ 0) (le_rfl : (0 : ℝ) ≤ 0)
      (zero_le_one : (0 : ℝ) ≤ 1) (by norm_num : ((2 : ℕ) : ℝ) - 1 ≤ 1)
      (le_rfl : (0 : ℝ) ≤ 0) zero_le_one
  let projBase : SampleSpace → BaseSampleSpace := fun ω m i ↦ ω m ⟨i.1, by omega⟩
  let U : Fin 2 → SampleSpace → EuclideanSpace ℝ (Fin 2) := fun m ω ↦ mkSignal (ω m 0)
  let R : Fin 2 → SampleSpace → EuclideanSpace ℝ (Fin 2) := fun m ω ↦ mkNoise (ω m 1) (ω m 2)
  let X : Fin 2 → SampleSpace → EuclideanSpace ℝ (Fin 2) := fun m ω ↦ U m ω + R m ω
  let Y₀ : SampleSpace → EuclideanSpace ℝ (Fin 2) :=
    fun ω ↦ mkSignal (ω 0 3) + mkNoise (ω 0 4) (ω 0 5)
  let R₀ : SampleSpace → EuclideanSpace ℝ (Fin 2) := R 0
  let fHat : SampleSpace → AdmissibleTuple 2 0 0 1 0 := fun ω ↦ fHatBase (projBase ω)
  have hmp_row : ∀ m : Fin 2, MeasurePreserving (fun ω : SampleSpace ↦ ω m) sampleMeas rowMeas :=
    fun m ↦ MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ rowMeas) m
  have hmp_coord : ∀ (m : Fin 2) (j : Fin 6),
      MeasurePreserving (fun ω : SampleSpace ↦ ω m j) sampleMeas boolHalf := fun m j ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin 6 ↦ boolHalf) j).comp (hmp_row m)
  have hint_coord : ∀ (m : Fin 2) (j : Fin 6) (g : Bool → ℝ),
      ∫ ω, g (ω m j) ∂sampleMeas = ∫ b, g b ∂boolHalf := fun m j g ↦ by
    rw [← (hmp_coord m j).map_eq,
      integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
  have hind_row_base : iIndepFun (fun j : Fin 6 ↦ fun r : RowSpace ↦ r j) rowMeas :=
    ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hR_norm_sq : ∫ ω, ‖R₀ ω‖ ^ 2 ∂sampleMeas = 2 := by
    have heq : (fun ω : SampleSpace ↦ ‖R₀ ω‖ ^ 2) =
        fun ω ↦ (rad (ω 0 1)) ^ 2 + (rad (ω 0 2)) ^ 2 := by
      ext ω
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [R₀, R, mkNoise]
    rw [heq, integral_add Integrable.of_finite Integrable.of_finite,
      hint_coord 0 1 (fun b ↦ (rad b) ^ 2), hint_coord 0 2 (fun b ↦ (rad b) ^ 2),
      integral_rad_sq]
    norm_num
  refine ⟨SampleSpace, inferInstance, sampleMeas, inferInstance, f, U, R, X, R₀, Y₀, fHat,
    ?_, hf_adm, hf_cconj, fun _ _ ↦ rfl, fun _ ↦ Measurable.of_discrete,
    fun _ ↦ Measurable.of_discrete, Measurable.of_discrete, ?_, ?_, ?_, ?_,
    fun _ ↦ Integrable.of_finite, ?_, ?_, ?_,
    fun ω ↦ ((isCConjMinimizer_def _ _ _ _).mp (hfHatBase_min (projBase ω))).2.1,
    fun ω ↦ ?_, Measurable.of_discrete, ?_,
    fun _ ↦ Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  · rw [hR_norm_sq]; norm_num
  · refine fun m ↦ Eventually.of_forall fun ω ↦ ?_
    rw [mem_zeroSetGamma_iff, lossH_coeTuple, ← EReal.coe_zero, EReal.coe_eq_coe_iff,
      lossHReal_apply, Fin.sum_univ_two, multiCost_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [U, mkSignal, f]
    ring
  · intro m
    let S : Finset (Fin 6) := {0}
    let T : Finset (Fin 6) := {1, 2}
    have hST : Disjoint S T := by decide
    have hindST := hind_row_base.indepFun_finset S T hST fun _ ↦ Measurable.of_discrete
    let φ₁ : (↥S → Bool) → EuclideanSpace ℝ (Fin 2) :=
      fun u ↦ mkSignal (u ⟨0, Finset.mem_singleton_self 0⟩)
    let φ₂ : (↥T → Bool) → EuclideanSpace ℝ (Fin 2) :=
      fun v ↦ mkNoise (v ⟨1, by simp [T]⟩) (v ⟨2, by simp [T]⟩)
    have hind_row := hindST.comp (Measurable.of_discrete (f := φ₁)) (Measurable.of_discrete (f :=
      φ₂))
    exact indepFun_precomp_measurePreserving (hmp_row m) Measurable.of_discrete
      Measurable.of_discrete hind_row
  · intro m i
    fin_cases i
    · change ∫ ω, rad (ω m 1) ∂sampleMeas = 0
      rw [hint_coord m 1 rad, integral_rad]
    · change ∫ ω, rad (ω m 2) ∂sampleMeas = 0
      rw [hint_coord m 2 rad, integral_rad]
  · intro m
    have heq : (fun ω : SampleSpace ↦ ‖R m ω‖ ^ 2) =
        fun ω ↦ (rad (ω m 1)) ^ 2 + (rad (ω m 2)) ^ 2 := by
      ext ω
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [R, mkNoise]
    rw [heq, integral_add Integrable.of_finite Integrable.of_finite,
      hint_coord m 1 (fun b ↦ (rad b) ^ 2), hint_coord m 2 (fun b ↦ (rad b) ^ 2),
      integral_rad_sq, hR_norm_sq]
    norm_num
  · have hpi : iIndepFun (fun m : Fin 2 ↦ fun ω : SampleSpace ↦ ω m) sampleMeas :=
      ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    exact hpi.comp (fun _ r ↦ mkSignal (r 0) + mkNoise (r 1) (r 2))
      (fun _ ↦ Measurable.of_discrete)
  · intro m
    let g : RowSpace → EuclideanSpace ℝ (Fin 2) := fun r ↦ mkSignal (r 0) + mkNoise (r 1) (r 2)
    have hX_eq : X m = g ∘ (fun ω : SampleSpace ↦ ω m) := rfl
    have hY₀_eq : Y₀ = g ∘ (swapRowEquiv ∘ fun ω : SampleSpace ↦ ω 0) := by
      ext ω
      simp [Y₀, g, swapRowEquiv_apply_zero, swapRowEquiv_apply_one, swapRowEquiv_apply_two]
    rw [hX_eq, hY₀_eq]
    have hmp1 := hmp_row m
    have hmp2 := measurePreserving_swapRow.comp (hmp_row 0)
    refine ⟨Measurable.of_discrete.aemeasurable, Measurable.of_discrete.aemeasurable, ?_⟩
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmp1.map_eq,
      ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmp2.map_eq]
  · exact Eventually.of_forall fun ω ↦ diagSum_add_mem_Icc (ω 0 3) (ω 0 4) (ω 0 5)
  · have hmin := ((isCConjMinimizer_def _ _ _ _).mp (hfHatBase_min (projBase ω))).2.2
      f hf_adm hf_cconj
    rw [lossObjective_def, lossObjective_def, empiricalSampleMeasure_def] at hmin
    have hint1 : StronglyMeasurable (lossIntegrand 1 (fun i ↦ (fHatBase (projBase ω) i).1)) :=
      (continuous_lossIntegrand 1 fun i ↦ (fHatBase (projBase ω) i).2).stronglyMeasurable
    have hint2 : StronglyMeasurable (lossIntegrand 1 f) :=
      (continuous_lossIntegrand 1 hf_adm).stronglyMeasurable
    rw [TauCeti.Probability.integral_empiricalFiniteMeasure hint1,
      TauCeti.Probability.integral_empiricalFiniteMeasure hint2,
      Fintype.card_fin, smul_eq_mul, smul_eq_mul] at hmin
    have hX_base : ∀ m : Fin 2, Xbase m (projBase ω) = X m ω := fun m ↦ rfl
    simpa [fHat, hX_base] using hmin
  · have hind_flat : iIndepFun (fun p : Fin 2 × Fin 6 ↦ fun r : FlatSampleSpace ↦ r p)
        flatSampleMeas :=
      ProbabilityTheory.iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
    let S₁ : Finset (Fin 2 × Fin 6) := {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)}
    let T₁ : Finset (Fin 2 × Fin 6) := {(0, 3), (0, 4), (0, 5)}
    have hdisj : Disjoint S₁ T₁ := by decide
    have hindST := hind_flat.indepFun_finset S₁ T₁ hdisj fun _ ↦ Measurable.of_discrete
    let φ₁ : (↥S₁ → Bool) → AdmissibleTuple 2 0 0 1 0 := fun u ↦
      fHatBase (fun m i ↦ u ⟨(m, ⟨i.1, by omega⟩), by fin_cases m <;> fin_cases i <;> decide⟩)
    let φ₂ : (↥T₁ → Bool) → EuclideanSpace ℝ (Fin 2) := fun v ↦
      mkSignal (v ⟨(0, 3), by simp [T₁]⟩) +
        mkNoise (v ⟨(0, 4), by simp [T₁]⟩) (v ⟨(0, 5), by simp [T₁]⟩)
    have hind_comp := hindST.comp (Measurable.of_discrete (f := φ₁))
      (Measurable.of_discrete (f := φ₂))
    exact indepFun_precomp_measurePreserving measurePreserving_flatSampleEquiv
      Measurable.of_discrete Measurable.of_discrete hind_comp
  · intro m i j hij
    have hind : IndepFun (fun ω : SampleSpace ↦ (R m ω).ofLp i)
        (fun ω : SampleSpace ↦ (R m ω).ofLp j) sampleMeas := by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact indepFun_precomp_measurePreserving (hmp_row m) Measurable.of_discrete
          Measurable.of_discrete ((hind_row_base.indepFun (by decide : (1 : Fin 6) ≠ 2)).comp
            (Measurable.of_discrete (f := rad)) (Measurable.of_discrete (f := rad)))
      · exact indepFun_precomp_measurePreserving (hmp_row m) Measurable.of_discrete
          Measurable.of_discrete ((hind_row_base.indepFun (by decide : (2 : Fin 6) ≠ 1)).comp
            (Measurable.of_discrete (f := rad)) (Measurable.of_discrete (f := rad)))
      · exact absurd rfl hij
    have hmul := hind.integral_mul_eq_mul_integral Integrable.of_finite.aestronglyMeasurable
      Integrable.of_finite.aestronglyMeasurable
    change ∫ ω, (R m ω).ofLp i * (R m ω).ofLp j ∂sampleMeas =
      (∫ ω, (R m ω).ofLp i ∂sampleMeas) * (∫ ω, (R m ω).ofLp j ∂sampleMeas) at hmul
    rw [hmul]
    fin_cases i
    · change (∫ ω, rad (ω m 1) ∂sampleMeas) * (∫ ω, (R m ω).ofLp j ∂sampleMeas) = 0
      rw [hint_coord m 1 rad, integral_rad, zero_mul]
    · change (∫ ω, rad (ω m 2) ∂sampleMeas) * (∫ ω, (R m ω).ofLp j ∂sampleMeas) = 0
      rw [hint_coord m 2 rad, integral_rad, zero_mul]

end Papers.arxiv_2501_06975

end
end

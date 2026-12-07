module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Yehuda, Amir Yehudayoff, "A LYM
   Inequality For Product Measures", arXiv:2509.01160 (v1), https://arxiv.org/abs/2509.01160v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2509_01160.ProductCube

/-!
# Conditioned Level Distributions, Odds Ratios, and Symmetric Polynomial Formulas

This file develops the conditioned Hamming-weight level distributions `levelDist P ℓ` on
`Finset (Fin n)`, the coordinate odds ratios `prodOdds P j = p_j / (1 - p_j)`, and the exact
elementary symmetric polynomial formulas (`Multiset.esymm` via `Finset.esymm_map_val`) for level
and singleton conditional probabilities under non-trivial product measures on `Fin n → Bool`.

## Main declarations

- **Conditioned level distributions**:
  - `Papers.arxiv_2509_01160.levelDist`, `Papers.arxiv_2509_01160.levelDist_def`,
    `Papers.arxiv_2509_01160.isFiniteMeasure_levelDist`,
    `Papers.arxiv_2509_01160.isProbabilityMeasure_levelDist_of_ne_zero`,
    `Papers.arxiv_2509_01160.isProbabilityMeasure_levelDist`,
    `Papers.arxiv_2509_01160.levelDist_eq_zero_of_card_ne`,
    `Papers.arxiv_2509_01160.levelDist_real_singleton`,
    `Papers.arxiv_2509_01160.levelDist_real_subset`,
    `Papers.arxiv_2509_01160.levelDist_real_finset`,
    `Papers.arxiv_2509_01160.levelDist_zero_eq_dirac`,
    `Papers.arxiv_2509_01160.levelDist_real_image_boolSupport`,
    `Papers.arxiv_2509_01160.cond_cubeWeight_real_apply`,
    `Papers.arxiv_2509_01160.measureReal_eq_sum_cubeWeight_mul_cond`.
- **Odds ratios and elementary symmetric formulas (`prop:Probconst`)**:
  - `Papers.arxiv_2509_01160.prodOdds`, `Papers.arxiv_2509_01160.prodOdds_def`,
    `Papers.arxiv_2509_01160.prodOdds_nonneg`,
    `Papers.arxiv_2509_01160.IsNontrivialProductMeasure.prodOdds_pos`,
    `Papers.arxiv_2509_01160.one_add_prodOdds`,
    `Papers.arxiv_2509_01160.esymm_map_prodOdds_pos`,
    `Papers.arxiv_2509_01160.measureReal_singleton_eq_prod_one_sub_mul_prod_odds`,
    `Papers.arxiv_2509_01160.measureReal_cubeWeight_eq_prod_one_sub_mul_esymm`,
    `Papers.arxiv_2509_01160.cond_cubeWeight_real_singleton_eq_div_esymm`,
    `Papers.arxiv_2509_01160.levelDist_real_singleton_eq_div_esymm`,
    `Papers.arxiv_2509_01160.levelDist_real_singleton_pos`.
- **Non-vacuity and sharpness witnesses**:
  - `Papers.arxiv_2509_01160.productCube_fin2_nontrivial_witness`,
    `Papers.arxiv_2509_01160.productCube_fin2_trivial_witness`.

## Source correspondence

- `main.tex`:
  - Section 1 (`195-197`, `229-230`): conditioned level distribution `P_ℓ` (`levelDist P ℓ`).
  - `\label{prop:Probconst}` (`257-272`): odds ratios `q_j = p_j / (1 - p_j)` (`prodOdds`),
    elementary symmetric polynomials `g_ℓ(q)` (`Multiset.esymm`), and conditional ratio
    `P_ℓ(s) = (∏_{a ∈ s} q_a) / g_ℓ(q)` (`levelDist_real_singleton_eq_div_esymm`).

## Formalization Notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2509_01160

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Finset NNReal ProbabilityTheory Papers.arxiv_2509_01160

/-! ### Conditioned level distributions -/

section LevelDist

/-- The distribution on `Finset (Fin n)` obtained by conditioning `P` on the level
`{z | cubeWeight z = ℓ}` and pushing forward via `BooleanFunction.boolSupport`. -/
noncomputable def levelDist {n : ℕ} (P : Measure (Fin n → Bool)) (ℓ : ℕ) :
    Measure (Finset (Fin n)) :=
  (P[|{z | cubeWeight z = ℓ}]).map BooleanFunction.boolSupport

/-- Definitional unfolding of `Papers.arxiv_2509_01160.levelDist`. -/
theorem levelDist_def {n : ℕ} (P : Measure (Fin n → Bool)) (ℓ : ℕ) :
    levelDist P ℓ = (P[|{z | cubeWeight z = ℓ}]).map BooleanFunction.boolSupport :=
  rfl

/-- `levelDist P ℓ` is always a finite measure (in fact, zero or a probability measure). -/
instance isFiniteMeasure_levelDist {n : ℕ} (P : Measure (Fin n → Bool)) (ℓ : ℕ) :
    IsFiniteMeasure (levelDist P ℓ) := by
  rw [levelDist_def]
  infer_instance

/-- `levelDist P ℓ` is a probability measure whenever the level `{z | cubeWeight z = ℓ}` has
nonzero finite measure. -/
theorem isProbabilityMeasure_levelDist_of_ne_zero {n : ℕ} (P : Measure (Fin n → Bool))
    [IsFiniteMeasure P] {ℓ : ℕ} (hℓ : P {z | cubeWeight z = ℓ} ≠ 0) :
    IsProbabilityMeasure (levelDist P ℓ) := by
  have _ : IsProbabilityMeasure (P[|{z | cubeWeight z = ℓ}]) := cond_isProbabilityMeasure hℓ
  rw [levelDist_def]
  infer_instance

/-- Under a non-trivial product measure `P` on `Fin n → Bool`, `levelDist P ℓ` is a probability
measure for every `ℓ ≤ n`. -/
theorem isProbabilityMeasure_levelDist {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    IsProbabilityMeasure (levelDist P ℓ) :=
  isProbabilityMeasure_levelDist_of_ne_zero P (hP.measure_cubeWeight_ne_zero hindep hℓ)

/-- Pushing forward a conditional measure by `BooleanFunction.boolSupport` vanishes on singletons of
wrong cardinality. -/
theorem levelDist_eq_zero_of_card_ne {n : ℕ} (P : Measure (Fin n → Bool)) {ℓ : ℕ}
    {s : Finset (Fin n)} (hs : s.card ≠ ℓ) :
    levelDist P ℓ {s} = 0 := by
  rw [levelDist_def, Measure.map_apply measurable_boolSupport (measurableSet_singleton s),
    boolSupport_preimage_singleton, cond_apply MeasurableSet.of_discrete]
  have hinter :
      {z : Fin n → Bool | cubeWeight z = ℓ} ∩
          {(BooleanFunction.boolSupportOrderIso (Fin n)).symm s} =
        ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hwt hzs
    rw [hzs, cubeWeight_symm_boolSupportOrderIso] at hwt
    exact hs hwt
  simp [hinter]

/-- Real singleton mass of `levelDist P ℓ` for any measure `P`. -/
theorem levelDist_real_singleton {n : ℕ} (P : Measure (Fin n → Bool))
    (ℓ : ℕ) (s : Finset (Fin n)) :
    (levelDist P ℓ).real {s} =
      if s.card = ℓ then
        P.real {(BooleanFunction.boolSupportOrderIso (Fin n)).symm s} /
          P.real {z | cubeWeight z = ℓ}
      else 0 := by
  by_cases hs : s.card = ℓ
  · rw [ite_eq_left hs]
    by_cases h0 : P {z | cubeWeight z = ℓ} = 0
    · have hind : P {(BooleanFunction.boolSupportOrderIso (Fin n)).symm s} = 0 := by
        refine measure_mono_null (fun z hz ↦ ?_) h0
        have hzs : z = (BooleanFunction.boolSupportOrderIso (Fin n)).symm s := hz
        simp [hzs, hs]
      simp [levelDist_def, cond_eq_zero_of_meas_eq_zero h0, measureReal_def, h0, hind]
    · have hinter :
          {z : Fin n → Bool | cubeWeight z = ℓ} ∩
              {(BooleanFunction.boolSupportOrderIso (Fin n)).symm s} =
            {(BooleanFunction.boolSupportOrderIso (Fin n)).symm s} := by
        ext z
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          and_iff_right_iff_imp]
        intro hzs
        simp [hzs, hs]
      rw [measureReal_def, levelDist_def,
        Measure.map_apply measurable_boolSupport (measurableSet_singleton s),
        boolSupport_preimage_singleton, cond_apply MeasurableSet.of_discrete, hinter,
        ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul, measureReal_def, measureReal_def,
        mul_comm]
  · rw [ite_eq_right hs, measureReal_def, levelDist_eq_zero_of_card_ne P hs, ENNReal.toReal_zero]

/-- Real probability of a subset `𝒜 : Set (Finset (Fin n))` under `levelDist P ℓ` for any measure
`P` on `Fin n → Bool`. -/
theorem levelDist_real_subset {n : ℕ} (P : Measure (Fin n → Bool))
    (ℓ : ℕ) (𝒜 : Set (Finset (Fin n))) :
    (levelDist P ℓ).real 𝒜 =
      P.real ({z | cubeWeight z = ℓ} ∩ BooleanFunction.boolSupport ⁻¹' 𝒜) /
        P.real {z | cubeWeight z = ℓ} := by
  by_cases h0 : P {z | cubeWeight z = ℓ} = 0
  · have hinter0 : P ({z | cubeWeight z = ℓ} ∩ BooleanFunction.boolSupport ⁻¹' 𝒜) = 0 :=
      measure_mono_null Set.inter_subset_left h0
    simp [levelDist_def, cond_eq_zero_of_meas_eq_zero h0, measureReal_def, h0, hinter0]
  · rw [measureReal_def, levelDist_def,
      Measure.map_apply measurable_boolSupport MeasurableSet.of_discrete,
      cond_apply MeasurableSet.of_discrete, ENNReal.toReal_mul, ENNReal.toReal_inv,
      div_eq_inv_mul, measureReal_def, measureReal_def, mul_comm]

/-- Real probability of a finite family `𝒜 : Finset (Finset (Fin n))` under `levelDist P ℓ` as a
sum of singleton masses for any measure `P` on `Fin n → Bool`. -/
theorem levelDist_real_finset {n : ℕ} (P : Measure (Fin n → Bool))
    (ℓ : ℕ) (𝒜 : Finset (Finset (Fin n))) :
    (levelDist P ℓ).real (𝒜 : Set (Finset (Fin n))) = ∑ s ∈ 𝒜, (levelDist P ℓ).real {s} := by
  have hdisj :
      (𝒜 : Set (Finset (Fin n))).PairwiseDisjoint fun s ↦ ({s} : Set (Finset (Fin n))) :=
    fun _ _ _ _ hst ↦ Set.disjoint_singleton.mpr hst
  have hmeas : ∀ s ∈ 𝒜, MeasurableSet ({s} : Set (Finset (Fin n))) :=
    fun s _ ↦ measurableSet_singleton s
  have hunion : (𝒜 : Set (Finset (Fin n))) = ⋃ s ∈ 𝒜, ({s} : Set (Finset (Fin n))) := by
    ext s
    simp
  conv_lhs => rw [hunion]
  exact measureReal_biUnion_finset hdisj hmeas

/-- At level `0`, whenever `{z | cubeWeight z = 0}` has nonzero finite measure, `levelDist P 0` is
the Dirac measure at `∅`. -/
theorem levelDist_zero_eq_dirac {n : ℕ} (P : Measure (Fin n → Bool)) [IsFiniteMeasure P]
    (h0 : P {z | cubeWeight z = 0} ≠ 0) :
    levelDist P 0 = Measure.dirac ∅ := by
  have _ : IsProbabilityMeasure (levelDist P 0) :=
    isProbabilityMeasure_levelDist_of_ne_zero P h0
  have hreal : (levelDist P 0).real {∅} = 1 := by
    rw [levelDist_real_singleton, ite_eq_left Finset.card_empty]
    have hset :
        ({(BooleanFunction.boolSupportOrderIso (Fin n)).symm (∅ : Finset (Fin n))} :
            Set (Fin n → Bool)) =
          {z | cubeWeight z = 0} := by
      ext z
      simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq, cubeWeight_def, Finset.card_eq_zero]
      exact ⟨fun h ↦ by rw [h, boolSupport_symm_boolSupportOrderIso],
        fun h ↦ by rw [← symm_boolSupportOrderIso_boolSupport z, h]⟩
    rw [hset, div_self]
    rw [measureReal_def]
    exact ENNReal.toReal_ne_zero.mpr ⟨h0, measure_ne_top P _⟩
  have hsingleton : levelDist P 0 {∅} = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def, hreal, ENNReal.ofReal_one]
  refine Measure.ext fun 𝒜 _ ↦ ?_
  rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]
  by_cases hmem : ∅ ∈ 𝒜
  · rw [Set.indicator_of_mem hmem]
    exact le_antisymm prob_le_one (hsingleton.symm.le.trans (measure_mono (by simpa)))
  · rw [Set.indicator_of_notMem hmem]
    have hzero : levelDist P 0 ({∅} : Set (Finset (Fin n)))ᶜ = 0 := by
      rw [prob_compl_eq_one_sub (measurableSet_singleton ∅), hsingleton, tsub_self]
    exact measure_mono_null (Set.disjoint_singleton_right.mpr hmem).subset_compl_right hzero

/-- Relating `(levelDist P ℓ).real (BooleanFunction.boolSupport '' A)` directly to the
conditional probability `(P[|{z | cubeWeight z = ℓ}]).real A`. -/
theorem levelDist_real_image_boolSupport {n : ℕ} (P : Measure (Fin n → Bool))
    (ℓ : ℕ) (A : Set (Fin n → Bool)) :
    (levelDist P ℓ).real (BooleanFunction.boolSupport '' A) =
      (P[|{z | cubeWeight z = ℓ}]).real A := by
  have hpre : BooleanFunction.boolSupport ⁻¹' (BooleanFunction.boolSupport '' A) = A :=
    (BooleanFunction.boolSupportOrderIso (Fin n)).injective.preimage_image A
  rw [measureReal_def, levelDist_def,
    Measure.map_apply measurable_boolSupport MeasurableSet.of_discrete, hpre, ← measureReal_def]

/-- Conditional probability identity for `(P[|{z | cubeWeight z = ℓ}]).real A`. -/
theorem cond_cubeWeight_real_apply {n : ℕ} (P : Measure (Fin n → Bool))
    (ℓ : ℕ) (A : Set (Fin n → Bool)) :
    (P[|{z | cubeWeight z = ℓ}]).real A =
      P.real ({z | cubeWeight z = ℓ} ∩ A) / P.real {z | cubeWeight z = ℓ} := by
  have hpre : BooleanFunction.boolSupport ⁻¹' (BooleanFunction.boolSupport '' A) = A :=
    (BooleanFunction.boolSupportOrderIso (Fin n)).injective.preimage_image A
  rw [← levelDist_real_image_boolSupport P ℓ A, levelDist_real_subset, hpre]

/-- Law of total probability decomposing `P.real A` across the Hamming weight levels
`0 ≤ ℓ ≤ n` for any finite measure `P` on `Fin n → Bool`. -/
theorem measureReal_eq_sum_cubeWeight_mul_cond {n : ℕ} (P : Measure (Fin n → Bool))
    [IsFiniteMeasure P] (A : Set (Fin n → Bool)) :
    P.real A = ∑ ℓ ∈ Finset.range (n + 1),
      P.real {z | cubeWeight z = ℓ} * (P[|{z | cubeWeight z = ℓ}]).real A := by
  have hpart : A = ⋃ ℓ ∈ Finset.range (n + 1), ({z | cubeWeight z = ℓ} ∩ A) := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_range,
      exists_and_right]
    refine ⟨fun hz ↦ ⟨⟨cubeWeight z, Nat.lt_succ_of_le (cubeWeight_le z), rfl⟩, hz⟩, ?_⟩
    rintro ⟨⟨_, _, _⟩, hz⟩
    exact hz
  have hdisj : (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint
      fun ℓ ↦ {z : Fin n → Bool | cubeWeight z = ℓ} ∩ A := by
    intro ℓ₁ _ ℓ₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz1 hz2
    exact hne (hz1.1.symm.trans hz2.1)
  have hmeas : ∀ ℓ ∈ Finset.range (n + 1),
      MeasurableSet ({z : Fin n → Bool | cubeWeight z = ℓ} ∩ A) :=
    fun _ _ ↦ MeasurableSet.of_discrete
  conv_lhs => rw [hpart]
  rw [measureReal_biUnion_finset hdisj hmeas]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [cond_cubeWeight_real_apply]
  by_cases h0 : P.real {z | cubeWeight z = ℓ} = 0
  · have hP0 : P {z | cubeWeight z = ℓ} = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top P _)).mp h0
    have hinter0 : P.real ({z | cubeWeight z = ℓ} ∩ A) = 0 := by
      rw [measureReal_def, measure_mono_null Set.inter_subset_left hP0, ENNReal.toReal_zero]
    simp [h0, hinter0]
  · rw [mul_div_cancel₀ _ h0]

end LevelDist

/-! ### Coordinate odds and elementary symmetric polynomial formulas -/

section OddsAndEsymm

/-- The odds `q_j = p_j / (1 - p_j)` of coordinate `j : Fin n`. -/
noncomputable def prodOdds {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (j : Fin n) : ℝ :=
  (prodMarginalProb P j : ℝ) / (1 - prodMarginalProb P j)

/-- Definitional unfolding of `Papers.arxiv_2509_01160.prodOdds`. -/
theorem prodOdds_def {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P] (j : Fin n) :
    prodOdds P j = (prodMarginalProb P j : ℝ) / (1 - prodMarginalProb P j) :=
  rfl

/-- `prodOdds P j` is always nonnegative. -/
theorem prodOdds_nonneg {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (j : Fin n) :
    0 ≤ prodOdds P j :=
  div_nonneg (prodMarginalProb P j).2.1 (sub_nonneg.mpr (prodMarginalProb P j).2.2)

/-- For a probability measure `P` satisfying `IsNontrivialProductMeasure P`, every coordinate
odds `prodOdds P j` is strictly positive. -/
theorem IsNontrivialProductMeasure.prodOdds_pos {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P) (j : Fin n) :
    0 < prodOdds P j :=
  div_pos (hP.marginal_pos j) (hP.one_sub_marginal_pos j)

/-- For a probability measure `P` satisfying `IsNontrivialProductMeasure P`,
`1 + q_j = (1 - p_j)⁻¹`. -/
theorem one_add_prodOdds {n : ℕ} {P : Measure (Fin n → Bool)} [IsProbabilityMeasure P]
    (hP : IsNontrivialProductMeasure P) (j : Fin n) :
    1 + prodOdds P j = (1 - (prodMarginalProb P j : ℝ))⁻¹ := by
  have hsub : 1 - (prodMarginalProb P j : ℝ) ≠ 0 := (hP.one_sub_marginal_pos j).ne'
  rw [prodOdds_def]
  field_simp [hsub]
  ring

/-- For `ℓ ≤ n` and a probability measure `P` satisfying `IsNontrivialProductMeasure P`, the
`ℓ`-th elementary symmetric polynomial `Multiset.esymm` in the odds `prodOdds P` is strictly
positive. -/
theorem esymm_map_prodOdds_pos {n ℓ : ℕ} {P : Measure (Fin n → Bool)} [IsProbabilityMeasure P]
    (hP : IsNontrivialProductMeasure P) (hℓ : ℓ ≤ n) :
    0 < ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm ℓ := by
  rw [Finset.esymm_map_val]
  obtain ⟨t, _, htcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (by simpa using hℓ)
  refine Finset.sum_pos' (fun s _ ↦ Finset.prod_nonneg fun j _ ↦ prodOdds_nonneg P j) ?_
  refine ⟨t, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ t, htcard⟩, ?_⟩
  exact Finset.prod_pos fun j _ ↦ hP.prodOdds_pos j

/-- Evaluation of the degree-`1` elementary symmetric polynomial in `prodOdds P`. -/
theorem esymm_map_prodOdds_one {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P] :
    ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm 1 = ∑ j : Fin n, prodOdds P j := by
  rw [Finset.esymm_map_val, Finset.powersetCard_one]
  simp

/-- Evaluation of the degree-`n` elementary symmetric polynomial in `prodOdds P`. -/
theorem esymm_map_prodOdds_self {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P] :
    ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm n = ∏ j : Fin n, prodOdds P j := by
  rw [Finset.esymm_map_val]
  have hpow : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
  rw [hpow, Finset.sum_singleton]

private lemma prod_marginal_eq_prod_one_sub_mul_odds {n : ℕ}
    {P : Measure (Fin n → Bool)} [IsProbabilityMeasure P]
    (hP : IsNontrivialProductMeasure P) (s : Finset (Fin n)) :
    (∏ j ∈ s, (prodMarginalProb P j : ℝ)) * (∏ j ∈ sᶜ, (1 - (prodMarginalProb P j : ℝ))) =
      (∏ j : Fin n, (1 - (prodMarginalProb P j : ℝ))) * ∏ a ∈ s, prodOdds P a := by
  have hp_eq : ∏ j ∈ s, (prodMarginalProb P j : ℝ) =
      (∏ j ∈ s, (1 - (prodMarginalProb P j : ℝ))) * ∏ a ∈ s, prodOdds P a := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [prodOdds_def, mul_div_cancel₀ _ (hP.one_sub_marginal_pos j).ne']
  rw [hp_eq, mul_assoc, mul_comm (∏ a ∈ s, prodOdds P a), ← mul_assoc,
    Finset.prod_mul_prod_compl]

/-- Under a non-trivial product probability measure `P` on `Fin n → Bool`, the singleton weight
factors in terms of `∏ j, (1 - p_j)` and `prodOdds P`. -/
theorem measureReal_singleton_eq_prod_one_sub_mul_prod_odds {n : ℕ}
    {P : Measure (Fin n → Bool)} [IsProbabilityMeasure P]
    (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    (s : Finset (Fin n)) :
    P.real {(BooleanFunction.boolSupportOrderIso (Fin n)).symm s} =
      (∏ j : Fin n, (1 - (prodMarginalProb P j : ℝ))) * ∏ a ∈ s, prodOdds P a := by
  rw [measureReal_singleton_eq_prod hindep _, ← Finset.prod_mul_prod_compl s]
  have h1 :
      ∏ j ∈ s,
          (if (BooleanFunction.boolSupportOrderIso (Fin n)).symm s j then
            (prodMarginalProb P j : ℝ)
          else 1 - (prodMarginalProb P j : ℝ)) =
        ∏ j ∈ s, (prodMarginalProb P j : ℝ) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [hj]
  have h2 :
      ∏ j ∈ sᶜ,
          (if (BooleanFunction.boolSupportOrderIso (Fin n)).symm s j then
            (prodMarginalProb P j : ℝ)
          else 1 - (prodMarginalProb P j : ℝ)) =
        ∏ j ∈ sᶜ, (1 - (prodMarginalProb P j : ℝ)) :=
    Finset.prod_congr rfl fun j hj ↦ by simp [Finset.mem_compl.mp hj]
  rw [h1, h2]
  exact prod_marginal_eq_prod_one_sub_mul_odds hP s

/-- Under a non-trivial product probability measure `P` on `Fin n → Bool`, the level probability
satisfies `P[|z| = ℓ] = (∏ j, (1 - p_j)) * ((Finset.univ.val.map (prodOdds P)).esymm ℓ)`. -/
theorem measureReal_cubeWeight_eq_prod_one_sub_mul_esymm {n : ℕ}
    {P : Measure (Fin n → Bool)} [IsProbabilityMeasure P]
    (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P) (ℓ : ℕ) :
    P.real {z | cubeWeight z = ℓ} =
      (∏ j : Fin n, (1 - (prodMarginalProb P j : ℝ))) *
        ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm ℓ := by
  rw [measureReal_cubeWeight_eq hindep ℓ,
    TauCeti.Probability.poissonBinomialMeasure_real_singleton, Finset.esymm_map_val, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [TauCeti.Probability.poissonBinomialWeight_def]
  push_cast
  simp only [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq]
  exact prod_marginal_eq_prod_one_sub_mul_odds hP s

/-- Under a non-trivial product probability measure `P` on `Fin n → Bool`, the conditional
singleton probability `(P[|{z | cubeWeight z = ℓ}]).real {z_s}` equals
`(∏ a ∈ s, q_a) / g_ℓ(q)` if `s.card = ℓ` and `0` otherwise. -/
theorem cond_cubeWeight_real_singleton_eq_div_esymm {n : ℕ}
    {P : Measure (Fin n → Bool)} [IsProbabilityMeasure P]
    (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    (ℓ : ℕ) (s : Finset (Fin n)) :
    (P[|{z | cubeWeight z = ℓ}]).real {(BooleanFunction.boolSupportOrderIso (Fin n)).symm s} =
      if s.card = ℓ then
        (∏ a ∈ s, prodOdds P a) /
          ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm ℓ
      else 0 := by
  have hden_prod : ∏ j : Fin n, (1 - (prodMarginalProb P j : ℝ)) ≠ 0 :=
    (Finset.prod_pos fun j _ ↦ hP.one_sub_marginal_pos j).ne'
  rw [cond_cubeWeight_real_apply]
  by_cases hs : s.card = ℓ
  · have hinter :
        {z : Fin n → Bool | cubeWeight z = ℓ} ∩
            {(BooleanFunction.boolSupportOrderIso (Fin n)).symm s} =
          {(BooleanFunction.boolSupportOrderIso (Fin n)).symm s} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        and_iff_right_iff_imp]
      intro hzs
      simp [hzs, hs]
    rw [ite_eq_left hs, hinter, measureReal_singleton_eq_prod_one_sub_mul_prod_odds hP hindep s,
      measureReal_cubeWeight_eq_prod_one_sub_mul_esymm hP hindep ℓ,
      mul_div_mul_left _ _ hden_prod]
  · have hinter :
        {z : Fin n → Bool | cubeWeight z = ℓ} ∩
            {(BooleanFunction.boolSupportOrderIso (Fin n)).symm s} =
          ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro hwt hzs
      rw [hzs, cubeWeight_symm_boolSupportOrderIso] at hwt
      exact hs hwt
    rw [ite_eq_right hs, hinter, measureReal_empty, zero_div]

/-- Under a non-trivial product probability measure `P` on `Fin n → Bool`, the conditional
level singleton probability `(levelDist P ℓ).real {s}` equals
`(∏ a ∈ s, prodOdds P a) / ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm ℓ` when
`s.card = ℓ` and `0` otherwise. -/
theorem levelDist_real_singleton_eq_div_esymm {n : ℕ}
    {P : Measure (Fin n → Bool)} [IsProbabilityMeasure P]
    (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    (ℓ : ℕ) (s : Finset (Fin n)) :
    (levelDist P ℓ).real {s} =
      if s.card = ℓ then
        (∏ a ∈ s, prodOdds P a) /
          ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm ℓ
      else 0 := by
  have hcond := cond_cubeWeight_real_singleton_eq_div_esymm hP hindep ℓ s
  rwa [← levelDist_real_image_boolSupport P ℓ
      {(BooleanFunction.boolSupportOrderIso (Fin n)).symm s},
    Set.image_singleton, boolSupport_symm_boolSupportOrderIso] at hcond

/-- Under a non-trivial product probability measure `P` on `Fin n → Bool`, every subset `s` of
size `ℓ` has strictly positive probability under `levelDist P ℓ`. -/
theorem levelDist_real_singleton_pos {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {ℓ : ℕ} {s : Finset (Fin n)} (hs : s.card = ℓ) :
    0 < (levelDist P ℓ).real {s} := by
  rw [levelDist_real_singleton_eq_div_esymm hP hindep ℓ s, ite_eq_left hs]
  have hℓ : ℓ ≤ n := hs ▸ by simpa using s.card_le_univ
  exact div_pos (Finset.prod_pos fun a _ ↦ hP.prodOdds_pos a)
    (esymm_map_prodOdds_pos hP hℓ)

end OddsAndEsymm

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete asymmetric non-trivial product measure on `Fin 2 → Bool` with `p 0 = 1/3` and
`p 1 = 1/2`, verifying joint satisfiability of `iIndepFun` and `IsNontrivialProductMeasure`,
positive variance `17/36`, and exact level probabilities `1/3` and `2/3` on level `1`. -/
theorem productCube_fin2_nontrivial_witness :
    let p : Fin 2 → unitInterval :=
      ![⟨1 / 3, by norm_num, by norm_num⟩, ⟨1 / 2, by norm_num, by norm_num⟩]
    let P : Measure (Fin 2 → Bool) := Measure.pi fun j ↦ Ber(true, false, p j)
    iIndepFun (fun (j : Fin 2) (z : Fin 2 → Bool) ↦ z j) P ∧
      IsNontrivialProductMeasure P ∧
      prodCubeVar P = 17 / 36 ∧
      (levelDist P 1).real {({0} : Finset (Fin 2))} = 1 / 3 ∧
      (levelDist P 1).real {({1} : Finset (Fin 2))} = 2 / 3 := by
  intro p P
  have hindep : iIndepFun (fun (j : Fin 2) (z : Fin 2 → Bool) ↦ z j) P :=
    iIndepFun_eval_pi_boolBernoulliMeasure p
  have hp0 : (prodMarginalProb P 0 : ℝ) = 1 / 3 := by simp [P, p]
  have hp1 : (prodMarginalProb P 1 : ℝ) = 1 / 2 := by simp [P, p]
  have hP : IsNontrivialProductMeasure P := by
    rw [isNontrivialProductMeasure_iff]
    intro j
    have hpj : (prodMarginalProb P j : ℝ) = (p j : ℝ) := by simp [P]
    rw [hpj]
    fin_cases j <;> norm_num [p]
  have hvar : prodCubeVar P = 17 / 36 := by
    rw [prodCubeVar_def, Fin.sum_univ_two, hp0, hp1]
    norm_num
  have hq0 : prodOdds P 0 = 1 / 2 := by rw [prodOdds_def, hp0]; norm_num
  have hq1 : prodOdds P 1 = 1 := by rw [prodOdds_def, hp1]; norm_num
  have hg1 : ((Finset.univ : Finset (Fin 2)).val.map (prodOdds P)).esymm 1 = 3 / 2 := by
    rw [esymm_map_prodOdds_one, Fin.sum_univ_two, hq0, hq1]
    norm_num
  have h0 : (levelDist P 1).real {({0} : Finset (Fin 2))} = 1 / 3 := by
    rw [levelDist_real_singleton_eq_div_esymm hP hindep,
      ite_eq_left (by decide : ({0} : Finset (Fin 2)).card = 1),
      Finset.prod_singleton, hq0, hg1]
    norm_num
  have h1 : (levelDist P 1).real {({1} : Finset (Fin 2))} = 2 / 3 := by
    rw [levelDist_real_singleton_eq_div_esymm hP hindep,
      ite_eq_left (by decide : ({1} : Finset (Fin 2)).card = 1),
      Finset.prod_singleton, hq1, hg1]
    norm_num
  exact ⟨hindep, hP, hvar, h0, h1⟩

/-- Degenerate deterministic product measure on `Fin 2 → Bool` (`p ≡ 0`) fails
`IsNontrivialProductMeasure` and has zero variance `prodCubeVar P = 0`. -/
theorem productCube_fin2_trivial_witness :
    let P : Measure (Fin 2 → Bool) := Measure.pi fun _ : Fin 2 ↦ Ber(true, false, 0)
    iIndepFun (fun (j : Fin 2) (z : Fin 2 → Bool) ↦ z j) P ∧
      ¬ IsNontrivialProductMeasure P ∧
      prodCubeVar P = 0 := by
  intro P
  have hindep : iIndepFun (fun (j : Fin 2) (z : Fin 2 → Bool) ↦ z j) P :=
    iIndepFun_eval_pi_boolBernoulliMeasure (fun _ ↦ 0)
  have hpj (j : Fin 2) : (prodMarginalProb P j : ℝ) = 0 := by
    have h := congrArg (fun x : unitInterval ↦ (x : ℝ))
      (prodMarginalProb_pi_boolBernoulliMeasure (fun _ : Fin 2 ↦ (0 : unitInterval)) j)
    simpa [P] using h
  have hnot : ¬ IsNontrivialProductMeasure P := by
    rw [isNontrivialProductMeasure_iff]
    intro h
    have h0 := (h 0).1
    rw [hpj 0] at h0
    exact lt_irrefl 0 h0
  have hvar : prodCubeVar P = 0 := by
    rw [prodCubeVar_def]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hpj j]
    norm_num
  exact ⟨hindep, hnot, hvar⟩

end Witnesses

end Papers.arxiv_2509_01160

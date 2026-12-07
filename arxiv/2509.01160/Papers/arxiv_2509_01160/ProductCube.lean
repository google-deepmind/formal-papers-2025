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

public import PaperLib.Combinatorics.BooleanFunction.Sensitivity
public import TauCeti.Probability.Distributions.PoissonBinomial.Basic

import TauCeti.Probability.Distributions.PoissonBinomial.Count
import TauCeti.Probability.Distributions.PoissonBinomial.Moments

/-!
# Boolean Cube and Product Measures

This file bridges `BooleanFunction.boolSupport` and `BooleanFunction.boolSupportOrderIso`
(`PaperLib.Combinatorics.BooleanFunction.Sensitivity`) on the Boolean hypercube `Fin n → Bool`
with independent product probability distributions on `Fin n → Bool`, their coordinate marginals,
non-triviality, Poisson–binomial Hamming weight laws, variance, and standard deviation.

## Main declarations

- **Boolean cube support, Hamming weight, and antichain correspondence**:
  - `Papers.arxiv_2509_01160.cubeWeight`, `Papers.arxiv_2509_01160.cubeWeight_def`,
    `Papers.arxiv_2509_01160.cubeWeight_eq_sum`, `Papers.arxiv_2509_01160.cubeWeight_le`,
    `Papers.arxiv_2509_01160.isAntichain_le_iff_image_boolSupport`,
    `Papers.arxiv_2509_01160.measurable_boolSupport`,
    `Papers.arxiv_2509_01160.measurable_symm_boolSupportOrderIso`,
    `Papers.arxiv_2509_01160.measurable_cubeWeight`.
- **Product distributions, marginals, variance, and weight law**:
  - `Papers.arxiv_2509_01160.prodMarginalProb`,
    `Papers.arxiv_2509_01160.prodMarginalProb_def`,
    `Papers.arxiv_2509_01160.eq_pi_bernoulliMeasure_of_iIndepFun`,
    `Papers.arxiv_2509_01160.iIndepFun_eval_pi_boolBernoulliMeasure`,
    `Papers.arxiv_2509_01160.prodMarginalProb_pi_boolBernoulliMeasure`,
    `Papers.arxiv_2509_01160.iIndepFun_eval_iff_eq_pi_boolBernoulliMeasure`,
    `Papers.arxiv_2509_01160.measureReal_singleton_eq_prod`,
    `Papers.arxiv_2509_01160.hasLaw_cubeWeight`,
    `Papers.arxiv_2509_01160.measure_cubeWeight_eq`,
    `Papers.arxiv_2509_01160.measureReal_cubeWeight_eq`,
    `Papers.arxiv_2509_01160.measure_cubeWeight_eq_zero_of_lt`,
    `Papers.arxiv_2509_01160.prodCubeVar`, `Papers.arxiv_2509_01160.prodCubeStdDev`,
    `Papers.arxiv_2509_01160.prodCubeVar_eq_variance_cubeWeight`.
- **Non-triviality**:
  - `Papers.arxiv_2509_01160.IsNontrivialProductMeasure`,
    `Papers.arxiv_2509_01160.isNontrivialProductMeasure_iff`,
    `Papers.arxiv_2509_01160.IsNontrivialProductMeasure.marginal_pos`,
    `Papers.arxiv_2509_01160.IsNontrivialProductMeasure.one_sub_marginal_pos`,
    `Papers.arxiv_2509_01160.IsNontrivialProductMeasure.singleton_pos`,
    `Papers.arxiv_2509_01160.IsNontrivialProductMeasure.measure_cubeWeight_ne_zero`,
    `Papers.arxiv_2509_01160.measureReal_cubeWeight_eq_ne_zero_of_isNontrivial`,
    `Papers.arxiv_2509_01160.IsNontrivialProductMeasure.prodCubeVar_pos`,
    `Papers.arxiv_2509_01160.IsNontrivialProductMeasure.prodCubeStdDev_pos`.

## Source correspondence

- `main.tex`:
  - Section 1 (`123-138`): antichains in `{0,1}^n`, product distributions `P`, marginals `p_j`,
    and non-triviality (`IsNontrivialProductMeasure`).
  - `\label{thm:anticon}` (`215-216`): variance `\sigma_P^2` (`prodCubeVar`) and standard deviation
    `\sigma_P` (`prodCubeStdDev`).

## Formalization Notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2509_01160

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Finset NNReal ProbabilityTheory unitInterval

/-! ### Boolean cube support bridges and Hamming weight -/

section CubeSupport

/-- Forward-inverse cancellation for `BooleanFunction.boolSupportOrderIso` on `Fin n`:
`boolSupport ((boolSupportOrderIso (Fin n)).symm s) = s`. -/
@[scoped simp, scoped grind =]
theorem boolSupport_symm_boolSupportOrderIso {n : ℕ} (s : Finset (Fin n)) :
    BooleanFunction.boolSupport ((BooleanFunction.boolSupportOrderIso (Fin n)).symm s) = s := by
  change (BooleanFunction.boolSupportOrderIso (Fin n))
    ((BooleanFunction.boolSupportOrderIso (Fin n)).symm s) = s
  exact (BooleanFunction.boolSupportOrderIso (Fin n)).apply_symm_apply s

/-- Inverse-forward cancellation for `BooleanFunction.boolSupportOrderIso` on `Fin n`:
`(boolSupportOrderIso (Fin n)).symm (boolSupport z) = z`. -/
@[scoped simp, scoped grind =]
theorem symm_boolSupportOrderIso_boolSupport {n : ℕ} (z : Fin n → Bool) :
    (BooleanFunction.boolSupportOrderIso (Fin n)).symm (BooleanFunction.boolSupport z) = z :=
  (BooleanFunction.boolSupportOrderIso (Fin n)).left_inv z

private lemma boolSupport_injective {n : ℕ} :
    Function.Injective (BooleanFunction.boolSupport (ι := Fin n)) :=
  fun _ _ h ↦ BooleanFunction.boolSupport_inj.mp h

private lemma boolSupport_subset_iff {n : ℕ} {z w : Fin n → Bool} :
    BooleanFunction.boolSupport z ⊆ BooleanFunction.boolSupport w ↔ z ≤ w :=
  (BooleanFunction.boolSupportOrderIso (Fin n)).le_iff_le

/-- A family `A : Set (Fin n → Bool)` is a `(· ≤ ·)`-antichain if and only if its support image
`BooleanFunction.boolSupport '' A` is a `(· ⊆ ·)`-antichain in `Finset (Fin n)`. -/
theorem isAntichain_le_iff_image_boolSupport {n : ℕ} (A : Set (Fin n → Bool)) :
    IsAntichain (· ≤ ·) A ↔ IsAntichain (· ⊆ ·) (BooleanFunction.boolSupport '' A) := by
  constructor
  · intro hA s hs t ht hne hsub
    rcases hs with ⟨z, hz, rfl⟩
    rcases ht with ⟨w, hw, rfl⟩
    exact hA hz hw (fun hzw ↦ hne (congrArg BooleanFunction.boolSupport hzw))
      (boolSupport_subset_iff.mp hsub)
  · intro hA z hz w hw hne hle
    exact hA (Set.mem_image_of_mem _ hz) (Set.mem_image_of_mem _ hw)
      (fun hzw ↦ hne (boolSupport_injective hzw)) (boolSupport_subset_iff.mpr hle)

/-- Preimage of a singleton `{s}` under `BooleanFunction.boolSupport` is
`{(BooleanFunction.boolSupportOrderIso (Fin n)).symm s}`. -/
@[scoped simp]
theorem boolSupport_preimage_singleton {n : ℕ} (s : Finset (Fin n)) :
    BooleanFunction.boolSupport ⁻¹' ({s} : Set (Finset (Fin n))) =
      {(BooleanFunction.boolSupportOrderIso (Fin n)).symm s} := by
  ext z
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun h ↦ by simp [← h], fun h ↦ by simp [h]⟩

/-- The Hamming weight of a Boolean cube vertex `z : Fin n → Bool`, i.e., the cardinality of its
`true` support `BooleanFunction.boolSupport z`. -/
def cubeWeight {n : ℕ} (z : Fin n → Bool) : ℕ :=
  (BooleanFunction.boolSupport z).card

/-- Definitional unfolding of `Papers.arxiv_2509_01160.cubeWeight`. -/
theorem cubeWeight_def {n : ℕ} (z : Fin n → Bool) :
    cubeWeight z = (BooleanFunction.boolSupport z).card :=
  rfl

/-- The Hamming weight equals the sum of `0`/`1` coordinate indicators. -/
theorem cubeWeight_eq_sum {n : ℕ} (z : Fin n → Bool) :
    cubeWeight z = ∑ j : Fin n, if z j then 1 else 0 := by
  rw [cubeWeight_def, BooleanFunction.boolSupport_def, Finset.card_filter]

/-- The Hamming weight of `z : Fin n → Bool` is at most `n`. -/
theorem cubeWeight_le {n : ℕ} (z : Fin n → Bool) : cubeWeight z ≤ n := by
  simpa [cubeWeight_def] using (BooleanFunction.boolSupport z).card_le_univ

/-- The Hamming weight of the all-`false` vertex is `0`. -/
@[simp]
theorem cubeWeight_const_false {n : ℕ} :
    cubeWeight (fun _ : Fin n ↦ false) = 0 := by
  simp [cubeWeight_def]

/-- The Hamming weight of the all-`true` vertex is `n`. -/
@[simp]
theorem cubeWeight_const_true {n : ℕ} :
    cubeWeight (fun _ : Fin n ↦ true) = n := by
  simp [cubeWeight_def]

/-- The Hamming weight of `(BooleanFunction.boolSupportOrderIso (Fin n)).symm s` equals `s.card`. -/
@[simp]
theorem cubeWeight_symm_boolSupportOrderIso {n : ℕ} (s : Finset (Fin n)) :
    cubeWeight ((BooleanFunction.boolSupportOrderIso (Fin n)).symm s) = s.card := by
  simp [cubeWeight_def]

/-- `BooleanFunction.boolSupport` on `Fin n → Bool` is measurable. -/
@[scoped fun_prop]
theorem measurable_boolSupport {n : ℕ} :
    Measurable (BooleanFunction.boolSupport (ι := Fin n)) :=
  Measurable.of_discrete

/-- `(BooleanFunction.boolSupportOrderIso (Fin n)).symm` is measurable. -/
@[scoped fun_prop]
theorem measurable_symm_boolSupportOrderIso {n : ℕ} :
    Measurable ((BooleanFunction.boolSupportOrderIso (Fin n)).symm) :=
  Measurable.of_discrete

/-- `Papers.arxiv_2509_01160.cubeWeight` is measurable. -/
@[fun_prop]
theorem measurable_cubeWeight {n : ℕ} : Measurable (cubeWeight (n := n)) :=
  Measurable.of_discrete

end CubeSupport

/-! ### Product distributions and marginal probabilities -/

section ProductMeasure

/-- The marginal success probability `P.real {z | z j = true}` of coordinate `j : Fin n` under a
probability measure `P` on `Fin n → Bool`, packaged in `unitInterval`. -/
noncomputable def prodMarginalProb {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (j : Fin n) : unitInterval :=
  ⟨P.real {z | z j = true}, measureReal_nonneg, measureReal_le_one⟩

/-- Definitional unfolding of `Papers.arxiv_2509_01160.prodMarginalProb`. -/
theorem prodMarginalProb_def {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (j : Fin n) :
    prodMarginalProb P j = ⟨P.real {z | z j = true}, measureReal_nonneg, measureReal_le_one⟩ :=
  rfl

/-- Coercion of `Papers.arxiv_2509_01160.prodMarginalProb` to `ℝ`. -/
@[simp, grind =]
theorem prodMarginalProb_coe {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (j : Fin n) :
    (prodMarginalProb P j : ℝ) = P.real {z | z j = true} :=
  rfl

/-- The complementary marginal probability `1 - p_j` equals `P.real {z | z j = false}`. -/
theorem one_sub_prodMarginalProb {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (j : Fin n) :
    1 - (prodMarginalProb P j : ℝ) = P.real {z | z j = false} := by
  have hcompl : ({z : Fin n → Bool | z j = false}) = ({z : Fin n → Bool | z j = true})ᶜ := by
    ext z
    cases hz : z j <;> simp
  rw [prodMarginalProb_coe, hcompl, measureReal_compl MeasurableSet.of_discrete, probReal_univ]

/-- Pushing `P` forward along the `j`-th coordinate evaluation gives `Ber(true, false, p_j)`. -/
theorem map_eval_eq_bernoulliMeasure {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (j : Fin n) :
    P.map (fun z ↦ z j) = Ber(true, false, prodMarginalProb P j) := by
  refine eq_bernoulliMeasure ?_ ?_ ?_ ?_
  · intro s hs htrue hfalse
    have huniv : s = Set.univ := by
      ext b
      cases b <;> simp [htrue, hfalse]
    rw [huniv, Measure.map_apply (measurable_pi_apply j) hs, Set.preimage_univ, measure_univ]
  · intro s _ htrue hfalse
    have hs_eq : s = ({true} : Set Bool) := by
      ext b
      cases b <;> simp [htrue, hfalse]
    rw [hs_eq, Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton true)]
    have hpre : (fun z : Fin n → Bool ↦ z j) ⁻¹' {true} = {z | z j = true} := rfl
    rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def,
      ← prodMarginalProb_coe, ← unitInterval.coe_toNNReal (prodMarginalProb P j),
      ENNReal.ofReal_coe_nnreal]
  · intro s _ htrue hfalse
    have hs_eq : s = ({false} : Set Bool) := by
      ext b
      cases b <;> simp [htrue, hfalse]
    rw [hs_eq, Measure.map_apply (measurable_pi_apply j) (measurableSet_singleton false)]
    have hpre : (fun z : Fin n → Bool ↦ z j) ⁻¹' {false} = {z | z j = false} := rfl
    rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def,
      ← one_sub_prodMarginalProb, ← unitInterval.coe_symm_eq,
      ← unitInterval.coe_toNNReal (σ (prodMarginalProb P j)), ENNReal.ofReal_coe_nnreal]
  · intro s _ htrue hfalse
    have hempty : s = ∅ := by
      ext b
      cases b <;> simp [htrue, hfalse]
    simp [hempty]

/-- Each coordinate evaluation `z ↦ z j` has law `Ber(true, false, prodMarginalProb P j)`. -/
theorem hasLaw_eval_bernoulliMeasure {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (j : Fin n) :
    HasLaw (fun z : Fin n → Bool ↦ z j) Ber(true, false, prodMarginalProb P j) P where
  aemeasurable := (measurable_pi_apply j).aemeasurable
  map_eq := map_eval_eq_bernoulliMeasure P j

/-- If the coordinates of a probability measure `P` on `Fin n → Bool` are mutually independent,
then `P` equals the product measure `Measure.pi fun j ↦ Ber(true, false, prodMarginalProb P j)`. -/
theorem eq_pi_bernoulliMeasure_of_iIndepFun {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P]
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P) :
    P = Measure.pi fun j ↦ Ber(true, false, prodMarginalProb P j) := by
  have hmap := hindep.map_fun_eq_pi_map fun j ↦ (measurable_pi_apply j).aemeasurable
  have hid : (fun (z : Fin n → Bool) (j : Fin n) ↦ z j) = id := rfl
  rw [hid, Measure.map_id] at hmap
  conv_lhs => rw [hmap]
  exact congrArg Measure.pi (funext fun j ↦ map_eval_eq_bernoulliMeasure P j)

/-- The coordinate evaluations on `Fin n → Bool` are mutually independent under any product of
Boolean Bernoulli measures `Measure.pi fun j ↦ Ber(true, false, p j)`. -/
theorem iIndepFun_eval_pi_boolBernoulliMeasure {n : ℕ} (p : Fin n → unitInterval) :
    iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j)
      (Measure.pi fun j ↦ Ber(true, false, p j)) :=
  iIndepFun_pi (X := fun _ ↦ (id : Bool → Bool)) fun _ ↦ aemeasurable_id

/-- The coordinate marginal probabilities of `Measure.pi fun i ↦ Ber(true, false, p i)` recover
`p`. -/
@[simp]
theorem prodMarginalProb_pi_boolBernoulliMeasure {n : ℕ} (p : Fin n → unitInterval) (j : Fin n) :
    prodMarginalProb (Measure.pi fun i ↦ Ber(true, false, p i)) j = p j := by
  ext
  rw [prodMarginalProb_coe]
  have hpre : {z : Fin n → Bool | z j = true} = (fun z : Fin n → Bool ↦ z j) ⁻¹' {true} := rfl
  rw [hpre, (measurePreserving_eval (fun i ↦ Ber(true, false, p i)) j).measureReal_preimage
    (measurableSet_singleton true).nullMeasurableSet]
  simp

/-- Equivalence between coordinate independence and factorization as a Boolean Bernoulli product
measure for a probability measure `P` on `Fin n → Bool`. -/
theorem iIndepFun_eval_iff_eq_pi_boolBernoulliMeasure {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] :
    iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P ↔
      P = Measure.pi fun j ↦ Ber(true, false, prodMarginalProb P j) := by
  refine ⟨eq_pi_bernoulliMeasure_of_iIndepFun, fun hP ↦ ?_⟩
  rw [hP]
  exact iIndepFun_eval_pi_boolBernoulliMeasure (prodMarginalProb P)

/-- Under a product probability measure `P` on `Fin n → Bool`, the singleton probability of
`z : Fin n → Bool` factors as the product of the coordinate marginal probabilities. -/
theorem measureReal_singleton_eq_prod {n : ℕ} {P : Measure (Fin n → Bool)} [IsProbabilityMeasure P]
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P) (z : Fin n → Bool) :
    P.real {z} =
      ∏ j : Fin n, if z j then (prodMarginalProb P j : ℝ) else 1 - (prodMarginalProb P j : ℝ) := by
  have hP := eq_pi_bernoulliMeasure_of_iIndepFun hindep
  rw [measureReal_def]
  conv_lhs => rw [hP]
  rw [Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← measureReal_def]
  cases z j <;> simp

/-- Under a product probability measure `P` on `Fin n → Bool`, the Hamming weight `cubeWeight` has
the Poisson–binomial distribution with parameters `prodMarginalProb P`. -/
theorem hasLaw_cubeWeight {n : ℕ} {P : Measure (Fin n → Bool)} [IsProbabilityMeasure P]
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P) :
    HasLaw (cubeWeight : (Fin n → Bool) → ℕ)
      (TauCeti.Probability.poissonBinomialMeasure (prodMarginalProb P)) P := by
  have hcard :
      (fun z : Fin n → Bool ↦ #{j : Fin n | z j ∈ ({true} : Set Bool)}) = cubeWeight := by
    ext z
    simp [cubeWeight_def, BooleanFunction.boolSupport_def]
  have hp :
      (fun j : Fin n ↦
          (⟨Ber(true, false, prodMarginalProb P j).real {true}, by simp⟩ : unitInterval)) =
        prodMarginalProb P := by
    ext j
    simp
  have hlaw := hindep.hasLaw_card_filter_mem
    (hasLaw_eval_bernoulliMeasure P) (s := fun _ ↦ ({true} : Set Bool))
    (fun _ ↦ measurableSet_singleton true)
  rw [hcard, hp] at hlaw
  exact hlaw

/-- Exact `ℝ≥0∞`-probability of the level `{z | cubeWeight z = ℓ}` under a product probability
measure. -/
theorem measure_cubeWeight_eq {n : ℕ} {P : Measure (Fin n → Bool)} [IsProbabilityMeasure P]
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P) (ℓ : ℕ) :
    P {z | cubeWeight z = ℓ} =
      TauCeti.Probability.poissonBinomialMeasure (prodMarginalProb P) {ℓ} :=
  (hasLaw_cubeWeight hindep).measure_eq (measurableSet_singleton ℓ)

/-- Exact real probability of the level `{z | cubeWeight z = ℓ}` under a product probability
measure. -/
theorem measureReal_cubeWeight_eq {n : ℕ} {P : Measure (Fin n → Bool)} [IsProbabilityMeasure P]
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P) (ℓ : ℕ) :
    P.real {z | cubeWeight z = ℓ} =
      (TauCeti.Probability.poissonBinomialMeasure (prodMarginalProb P)).real {ℓ} :=
  (hasLaw_cubeWeight hindep).measureReal_eq (measurableSet_singleton ℓ)

/-- Above dimension `n`, every level `{z | cubeWeight z = ℓ}` is empty and hence has measure
zero for any measure `P` on `Fin n → Bool`. -/
theorem measure_cubeWeight_eq_zero_of_lt {n : ℕ} (P : Measure (Fin n → Bool))
    {ℓ : ℕ} (hℓ : n < ℓ) :
    P {z | cubeWeight z = ℓ} = 0 := by
  have hempty : ({z : Fin n → Bool | cubeWeight z = ℓ} : Set (Fin n → Bool)) = ∅ := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro hz
    have hle := cubeWeight_le z
    omega
  rw [hempty, measure_empty]

/-- The product-cube variance `σ_P^2 = ∑ j, p_j (1 - p_j)` associated to a probability measure `P`
on `Fin n → Bool`. -/
noncomputable def prodCubeVar {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P] : ℝ :=
  ∑ j : Fin n, (prodMarginalProb P j : ℝ) * (1 - prodMarginalProb P j)

/-- Definitional unfolding of `Papers.arxiv_2509_01160.prodCubeVar`. -/
theorem prodCubeVar_def {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P] :
    prodCubeVar P = ∑ j : Fin n, (prodMarginalProb P j : ℝ) * (1 - prodMarginalProb P j) :=
  rfl

/-- `Papers.arxiv_2509_01160.prodCubeVar` is always nonnegative. -/
theorem prodCubeVar_nonneg {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P] :
    0 ≤ prodCubeVar P := by
  rw [prodCubeVar_def]
  exact Finset.sum_nonneg fun j _ ↦
    mul_nonneg (prodMarginalProb P j).2.1 (sub_nonneg.mpr (prodMarginalProb P j).2.2)

/-- The product-cube standard deviation `σ_P = √(prodCubeVar P)`. -/
noncomputable def prodCubeStdDev {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] : ℝ :=
  Real.sqrt (prodCubeVar P)

/-- Definitional unfolding of `Papers.arxiv_2509_01160.prodCubeStdDev`. -/
theorem prodCubeStdDev_def {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P] :
    prodCubeStdDev P = Real.sqrt (prodCubeVar P) :=
  rfl

/-- `Papers.arxiv_2509_01160.prodCubeStdDev` is always nonnegative. -/
theorem prodCubeStdDev_nonneg {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P] :
    0 ≤ prodCubeStdDev P :=
  Real.sqrt_nonneg _

/-- Squaring `Papers.arxiv_2509_01160.prodCubeStdDev` recovers
`Papers.arxiv_2509_01160.prodCubeVar`. -/
@[simp, grind =]
theorem prodCubeStdDev_sq {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P] :
    (prodCubeStdDev P) ^ 2 = prodCubeVar P :=
  Real.sq_sqrt (prodCubeVar_nonneg P)

/-- `prodCubeStdDev P` is strictly positive if and only if `prodCubeVar P` is strictly
positive. -/
theorem prodCubeStdDev_pos_iff {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P] :
    0 < prodCubeStdDev P ↔ 0 < prodCubeVar P := by
  rw [prodCubeStdDev_def, Real.sqrt_pos]

/-- Under a product probability measure `P` on `Fin n → Bool`, `prodCubeVar P` equals the
measure-theoretic variance of `z ↦ (cubeWeight z : ℝ)`. -/
theorem prodCubeVar_eq_variance_cubeWeight {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P]
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P) :
    prodCubeVar P = variance (fun z ↦ (cubeWeight z : ℝ)) P := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ)
      ((TauCeti.Probability.poissonBinomialMeasure (prodMarginalProb P)).map (Nat.cast : ℕ → ℝ))
      (TauCeti.Probability.poissonBinomialMeasure (prodMarginalProb P)) :=
    hasLaw_map Measurable.of_discrete.aemeasurable
  have hlaw : HasLaw (fun z ↦ (cubeWeight z : ℝ))
      ((TauCeti.Probability.poissonBinomialMeasure (prodMarginalProb P)).map (Nat.cast : ℕ → ℝ))
      P :=
    hcast.comp (hasLaw_cubeWeight hindep)
  rw [hlaw.variance_eq, TauCeti.Probability.variance_id_map_cast_poissonBinomialMeasure,
    prodCubeVar_def]

end ProductMeasure

/-! ### Non-triviality -/

section Nontriviality

/-- A probability measure `P` on `Fin n → Bool` is non-trivial if `p_j (1 - p_j) > 0` for every
coordinate `j : Fin n`. -/
def IsNontrivialProductMeasure {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] : Prop :=
  ∀ j : Fin n, 0 < (prodMarginalProb P j : ℝ) * (1 - prodMarginalProb P j)

/-- Definitional unfolding of `Papers.arxiv_2509_01160.IsNontrivialProductMeasure`. -/
theorem isNontrivialProductMeasure_def {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] :
    IsNontrivialProductMeasure P ↔
      ∀ j : Fin n, 0 < (prodMarginalProb P j : ℝ) * (1 - prodMarginalProb P j) :=
  Iff.rfl

/-- Non-triviality is equivalent to `0 < p_j < 1` for every coordinate `j : Fin n`. -/
@[simp, grind =]
theorem isNontrivialProductMeasure_iff {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] :
    IsNontrivialProductMeasure P ↔
      ∀ j : Fin n, 0 < (prodMarginalProb P j : ℝ) ∧ (prodMarginalProb P j : ℝ) < 1 := by
  rw [isNontrivialProductMeasure_def]
  refine forall_congr' fun j ↦ ?_
  have h0 : 0 ≤ (prodMarginalProb P j : ℝ) := (prodMarginalProb P j).2.1
  have h1 : (prodMarginalProb P j : ℝ) ≤ 1 := (prodMarginalProb P j).2.2
  constructor
  · intro h
    refine ⟨lt_of_le_of_ne h0 ?_, lt_of_le_of_ne h1 ?_⟩
    · intro hzero
      rw [← hzero, zero_mul] at h
      exact lt_irrefl 0 h
    · intro hone
      rw [hone, sub_self, mul_zero] at h
      exact lt_irrefl 0 h
  · rintro ⟨hp0, hp1⟩
    exact mul_pos hp0 (sub_pos.mpr hp1)

/-- Non-triviality is equivalent to `prodMarginalProb P j ≠ 0` and `prodMarginalProb P j ≠ 1` for
all `j : Fin n`. -/
theorem isNontrivialProductMeasure_iff_ne {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] :
    IsNontrivialProductMeasure P ↔
      ∀ j : Fin n, prodMarginalProb P j ≠ 0 ∧ prodMarginalProb P j ≠ 1 := by
  rw [isNontrivialProductMeasure_iff]
  refine forall_congr' fun j ↦ ?_
  have h0 : 0 ≤ (prodMarginalProb P j : ℝ) := (prodMarginalProb P j).2.1
  have h1 : (prodMarginalProb P j : ℝ) ≤ 1 := (prodMarginalProb P j).2.2
  constructor
  · rintro ⟨hp0, hp1⟩
    exact ⟨fun h ↦ hp0.ne' (congrArg Subtype.val h), fun h ↦ hp1.ne (congrArg Subtype.val h)⟩
  · rintro ⟨hp0, hp1⟩
    exact ⟨lt_of_le_of_ne h0 fun h ↦ hp0 (Subtype.ext h.symm),
      lt_of_le_of_ne h1 fun h ↦ hp1 (Subtype.ext h)⟩

namespace IsNontrivialProductMeasure

variable {n : ℕ} {P : Measure (Fin n → Bool)} [IsProbabilityMeasure P]

/-- Every coordinate marginal of a probability measure `P` satisfying
`IsNontrivialProductMeasure P` is strictly positive. -/
theorem marginal_pos (hP : IsNontrivialProductMeasure P) (j : Fin n) :
    0 < (prodMarginalProb P j : ℝ) :=
  ((isNontrivialProductMeasure_iff P).mp hP j).1

/-- Every coordinate marginal of a probability measure `P` satisfying
`IsNontrivialProductMeasure P` is strictly less than `1`. -/
theorem marginal_lt_one (hP : IsNontrivialProductMeasure P) (j : Fin n) :
    (prodMarginalProb P j : ℝ) < 1 :=
  ((isNontrivialProductMeasure_iff P).mp hP j).2

/-- Every complementary marginal `1 - p_j` of a probability measure `P` satisfying
`IsNontrivialProductMeasure P` is strictly positive. -/
theorem one_sub_marginal_pos (hP : IsNontrivialProductMeasure P) (j : Fin n) :
    0 < 1 - (prodMarginalProb P j : ℝ) :=
  sub_pos.mpr (hP.marginal_lt_one j)

/-- Every coordinate marginal of a probability measure `P` satisfying
`IsNontrivialProductMeasure P` differs from `0`. -/
theorem marginal_ne_zero (hP : IsNontrivialProductMeasure P) (j : Fin n) :
    prodMarginalProb P j ≠ 0 :=
  ((isNontrivialProductMeasure_iff_ne P).mp hP j).1

/-- Every coordinate marginal of a probability measure `P` satisfying
`IsNontrivialProductMeasure P` differs from `1`. -/
theorem marginal_ne_one (hP : IsNontrivialProductMeasure P) (j : Fin n) :
    prodMarginalProb P j ≠ 1 :=
  ((isNontrivialProductMeasure_iff_ne P).mp hP j).2

/-- Every vertex of `Fin n → Bool` has strictly positive probability under a non-trivial product
probability measure. -/
theorem singleton_pos (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P) (z : Fin n → Bool) :
    0 < P.real {z} := by
  rw [measureReal_singleton_eq_prod hindep z]
  refine Finset.prod_pos fun j _ ↦ ?_
  cases z j
  · simpa using hP.one_sub_marginal_pos j
  · simpa using hP.marginal_pos j

/-- For every level `ℓ ≤ n`, `{z | cubeWeight z = ℓ}` has nonzero measure under a non-trivial
product probability measure. -/
theorem measure_cubeWeight_ne_zero (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    P {z | cubeWeight z = ℓ} ≠ 0 := by
  rw [measure_cubeWeight_eq hindep ℓ,
    TauCeti.Probability.poissonBinomialMeasure_singleton_ne_zero_iff]
  have h1 : (Finset.univ.filter fun j : Fin n ↦ prodMarginalProb P j = 1) = ∅ := by
    ext j
    simp [hP.marginal_ne_one j]
  have h0 : (Finset.univ.filter fun j : Fin n ↦ prodMarginalProb P j ≠ 0) = Finset.univ := by
    ext j
    simp [hP.marginal_ne_zero j]
  rw [h1, h0]
  simpa using hℓ

/-- For `0 < n`, the variance `prodCubeVar P` of a probability measure `P` satisfying
`IsNontrivialProductMeasure P` is strictly positive. -/
theorem prodCubeVar_pos (hP : IsNontrivialProductMeasure P) (hn : 0 < n) :
    0 < prodCubeVar P := by
  rw [prodCubeVar_def]
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun j _ ↦ (isNontrivialProductMeasure_def P).mp hP j) hne

/-- For `0 < n`, the standard deviation `prodCubeStdDev P` of a probability measure `P` satisfying
`IsNontrivialProductMeasure P` is strictly positive. -/
theorem prodCubeStdDev_pos (hP : IsNontrivialProductMeasure P) (hn : 0 < n) :
    0 < prodCubeStdDev P :=
  Real.sqrt_pos.mpr (hP.prodCubeVar_pos hn)

end IsNontrivialProductMeasure

/-- For `ℓ ≤ n`, `{z | cubeWeight z = ℓ}` has nonzero real probability under a non-trivial
product probability measure. -/
theorem measureReal_cubeWeight_eq_ne_zero_of_isNontrivial {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    P.real {z | cubeWeight z = ℓ} ≠ 0 := by
  rw [measureReal_def]
  exact ENNReal.toReal_ne_zero.mpr ⟨hP.measure_cubeWeight_ne_zero hindep hℓ, measure_ne_top P _⟩

/-- For `ℓ ≤ n`, `{z | cubeWeight z = ℓ}` has strictly positive real probability under a
non-trivial product probability measure. -/
theorem measureReal_cubeWeight_eq_pos_of_isNontrivial {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {ℓ : ℕ} (hℓ : ℓ ≤ n) :
    0 < P.real {z | cubeWeight z = ℓ} :=
  lt_of_le_of_ne measureReal_nonneg
    (measureReal_cubeWeight_eq_ne_zero_of_isNontrivial hP hindep hℓ).symm

end Nontriviality

end Papers.arxiv_2509_01160

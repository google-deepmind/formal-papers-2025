module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Jiang, Cong Ma, "The Adaptivity
   Barrier in Batched Nonparametric Bandits: Sharp Characterization of the Price of Unknown
   Margin", arXiv:2511.03708, https://arxiv.org/abs/2511.03708. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.Multinomial
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Binomial
public import TauCeti.Probability.Distributions.Multinomial.Marginal

import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Categorical.Basic
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Coin-Model Probability Laws and Multinomial Coin Counts

Defines the auxiliary coin-model probability laws (`coinNullLaw`, `coinParamRound`,
`coinParamLaw`, `coinAltLaw`), coin-selection and head-count statistics (`coinCount`,
`coinHeads`), and the uniform simplex `uniformFinSimplex` used to prove indistinguishability
between consecutive hard-instance mixtures (`Section 5.3.1` of `arXiv:2511.03708v2`).

## Main declarations

- `Papers.arxiv_2511_03708.coinBias`, `Papers.arxiv_2511_03708.coinNullLaw`,
  `Papers.arxiv_2511_03708.coinParamRound`, `Papers.arxiv_2511_03708.coinParamLaw`,
  `Papers.arxiv_2511_03708.coinAltLaw`
- `Papers.arxiv_2511_03708.coinCount`, `Papers.arxiv_2511_03708.coinHeads`,
  `Papers.arxiv_2511_03708.uniformFinSimplex`
- `Papers.arxiv_2511_03708.hasLaw_coinCount_coinNullLaw`,
  `Papers.arxiv_2511_03708.hasLaw_coinCount_apply_coinNullLaw`
- `Papers.arxiv_2511_03708.coinAltLaw_absolutelyContinuous_coinNullLaw`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):

- Section 5.3.1: null model `P₀` (`coinNullLaw`), fixed-parameter
  alternative `P_{S,σ}` (`coinParamLaw`), mixture alternative `Q` (`coinAltLaw`), and multinomial
  coin counts (`coinCount`, `coinHeads`).

## Formalization Notes

None.
-/

public section

open Convexity MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2511_03708

/-! ### Coin-model probability laws -/

section CoinLaws

/-- Unit-interval bias parameter for coin `i` under support `S`, sign assignment `σ`, and
perturbation magnitude `δ ∈ [0, 1/2)`. -/
noncomputable def coinBias {z : ℕ} (S : Finset (Fin z)) (σ : Fin z → Bool) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (i : Fin z) : unitInterval :=
  ⟨if i ∈ S then 1 / 2 + (if σ i then δ else -δ) else 1 / 2,
    by split_ifs <;> linarith,
    by split_ifs <;> linarith⟩

/-- Definitional formula for `coinBias`. -/
theorem coinBias_def {z : ℕ} (S : Finset (Fin z)) (σ : Fin z → Bool) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (i : Fin z) :
    (coinBias S σ hδ0 hδ1 i : ℝ) =
      if i ∈ S then 1 / 2 + (if σ i then δ else -δ) else 1 / 2 := by rfl

@[simp, grind =]
theorem coinBias_of_mem {z : ℕ} {S : Finset (Fin z)} (σ : Fin z → Bool) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) {i : Fin z} (hi : i ∈ S) :
    (coinBias S σ hδ0 hδ1 i : ℝ) = 1 / 2 + (if σ i then δ else -δ) := by
  simp [coinBias_def, hi]

@[simp, grind =]
theorem coinBias_of_notMem {z : ℕ} {S : Finset (Fin z)} (σ : Fin z → Bool) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) {i : Fin z} (hi : i ∉ S) :
    (coinBias S σ hδ0 hδ1 i : ℝ) = 1 / 2 := by
  simp [coinBias_def, hi]

/-- The null coin-model law `P₀` on `Fin n → Fin z × Bool`: `n` independent rounds, each drawing a
uniform coin `i ∈ Fin z` and flipping a fair Bernoulli outcome `Bool`. -/
noncomputable def coinNullLaw (z n : ℕ) : Measure (Fin n → Fin z × Bool) :=
  Measure.pi fun _ : Fin n ↦
    (uniformOn (Set.univ : Set (Fin z))).prod
      (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)

/-- Definitional formula for `coinNullLaw`. -/
theorem coinNullLaw_def (z n : ℕ) :
    coinNullLaw z n =
      Measure.pi fun _ : Fin n ↦
        (uniformOn (Set.univ : Set (Fin z))).prod
          (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) := by rfl

/-- Single-round coin-flip law `P_{S,σ}` on `Fin z × Bool` for fixed biased subset `S` and signs
`σ`. -/
noncomputable def coinParamRound (z : ℕ) (S : Finset (Fin z)) (σ : Fin z → Bool) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) : Measure (Fin z × Bool) :=
  (uniformOn (Set.univ : Set (Fin z))).bind fun i ↦
    (bernoulliMeasure true false (coinBias S σ hδ0 hδ1 i)).map (Prod.mk i)

/-- Definitional formula for `coinParamRound`. -/
theorem coinParamRound_def (z : ℕ) (S : Finset (Fin z)) (σ : Fin z → Bool) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    coinParamRound z S σ δ hδ0 hδ1 =
      (uniformOn (Set.univ : Set (Fin z))).bind fun i ↦
        (bernoulliMeasure true false (coinBias S σ hδ0 hδ1 i)).map (Prod.mk i) := by rfl

/-- The parametric coin-model law `P_{S,σ}` on `Fin n → Fin z × Bool`: `n` independent rounds
where coin `i ∈ S` has bias `1/2 + σᵢ δ` and coin `i ∉ S` is fair. -/
noncomputable def coinParamLaw (z n : ℕ) (S : Finset (Fin z)) (σ : Fin z → Bool) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) : Measure (Fin n → Fin z × Bool) :=
  Measure.pi fun _ : Fin n ↦ coinParamRound z S σ δ hδ0 hδ1

/-- Definitional formula for `coinParamLaw`. -/
theorem coinParamLaw_def (z n : ℕ) (S : Finset (Fin z)) (σ : Fin z → Bool) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    coinParamLaw z n S σ δ hδ0 hδ1 =
      Measure.pi fun _ : Fin n ↦ coinParamRound z S σ δ hδ0 hδ1 := by rfl

/-- The mixture alternative coin-model law `Q` on `Fin n → Fin z × Bool`: draw `S` uniformly among
`s`-element subsets of `Fin z`, draw i.i.d. Rademacher signs `σ : Fin z → Bool`, and observe
`coinParamLaw z n S σ δ`. -/
noncomputable def coinAltLaw (z s n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    Measure (Fin n → Fin z × Bool) :=
  (ProbabilityTheory.uniformPowersetCardMeasure z s).bind fun S ↦
    (Measure.pi fun _ : Fin z ↦
      bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩).bind fun σ ↦
        coinParamLaw z n S σ δ hδ0 hδ1

/-- Definitional formula for `coinAltLaw`. -/
theorem coinAltLaw_def (z s n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    coinAltLaw z s n δ hδ0 hδ1 =
      (ProbabilityTheory.uniformPowersetCardMeasure z s).bind fun S ↦
        (Measure.pi fun _ : Fin z ↦
          bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩).bind fun σ ↦
            coinParamLaw z n S σ δ hδ0 hδ1 := by rfl

/-- Whenever `1 ≤ z`, `coinNullLaw z n` is a probability measure. -/
theorem isProbabilityMeasure_coinNullLaw {z : ℕ} (hz : 1 ≤ z) (n : ℕ) :
    IsProbabilityMeasure (coinNullLaw z n) := by
  have : Nonempty (Fin z) := ⟨⟨0, hz⟩⟩
  rw [coinNullLaw_def]
  infer_instance

/-- Whenever `1 ≤ z`, `coinParamRound z S σ δ hδ0 hδ1` is a probability measure. -/
theorem isProbabilityMeasure_coinParamRound {z : ℕ} (hz : 1 ≤ z) (S : Finset (Fin z))
    (σ : Fin z → Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    IsProbabilityMeasure (coinParamRound z S σ δ hδ0 hδ1) := by
  have : Nonempty (Fin z) := ⟨⟨0, hz⟩⟩
  rw [coinParamRound_def]
  refine MeasureTheory.isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable ?_
  filter_upwards with i
  exact (Measure.isProbabilityMeasure_map_iff
    (Measurable.of_discrete (f := Prod.mk i)).aemeasurable).mpr inferInstance

/-- Whenever `1 ≤ z`, `coinParamLaw z n S σ δ hδ0 hδ1` is a probability measure. -/
theorem isProbabilityMeasure_coinParamLaw {z : ℕ} (hz : 1 ≤ z) (n : ℕ) (S : Finset (Fin z))
    (σ : Fin z → Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    IsProbabilityMeasure (coinParamLaw z n S σ δ hδ0 hδ1) := by
  have := isProbabilityMeasure_coinParamRound hz S σ hδ0 hδ1
  rw [coinParamLaw_def]
  infer_instance

/-- Whenever `1 ≤ z` and `s ≤ z`, `coinAltLaw z s n δ hδ0 hδ1` is a probability measure. -/
theorem isProbabilityMeasure_coinAltLaw {z s : ℕ} (hz : 1 ≤ z) (hs : s ≤ z) (n : ℕ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    IsProbabilityMeasure (coinAltLaw z s n δ hδ0 hδ1) := by
  have := ProbabilityTheory.isProbabilityMeasure_uniformPowersetCardMeasure hs
  rw [coinAltLaw_def]
  refine MeasureTheory.isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable ?_
  filter_upwards with S
  refine MeasureTheory.isProbabilityMeasure_bind Measurable.of_discrete.aemeasurable ?_
  filter_upwards with σ
  exact isProbabilityMeasure_coinParamLaw hz n S σ hδ0 hδ1

end CoinLaws

/-! ### Coin counts, uniform simplex, multinomial law, and binomial marginals -/

section CountsAndMultinomial

/-- Number of rounds in which coin `i` is selected (`Nᵢ`). -/
def coinCount {z n : ℕ} (ω : Fin n → Fin z × Bool) (i : Fin z) : ℕ :=
  (Finset.univ.filter fun t : Fin n ↦ (ω t).1 = i).card

/-- Definitional formula for `coinCount`. -/
theorem coinCount_def {z n : ℕ} (ω : Fin n → Fin z × Bool) (i : Fin z) :
    coinCount ω i = (Finset.univ.filter fun t : Fin n ↦ (ω t).1 = i).card := by rfl

/-- Number of rounds in which coin `i` is selected and lands heads (`Rᵢ`). -/
def coinHeads {z n : ℕ} (ω : Fin n → Fin z × Bool) (i : Fin z) : ℕ :=
  (Finset.univ.filter fun t : Fin n ↦ (ω t).1 = i ∧ (ω t).2 = true).card

/-- Definitional formula for `coinHeads`. -/
theorem coinHeads_def {z n : ℕ} (ω : Fin n → Fin z × Bool) (i : Fin z) :
    coinHeads ω i =
      (Finset.univ.filter fun t : Fin n ↦ (ω t).1 = i ∧ (ω t).2 = true).card := by rfl

/-- The number of heads for coin `i` never exceeds its number of tosses (`Rᵢ ≤ Nᵢ`). -/
theorem coinHeads_le_coinCount {z n : ℕ} (ω : Fin n → Fin z × Bool) (i : Fin z) :
    coinHeads ω i ≤ coinCount ω i := by
  rw [coinHeads_def, coinCount_def]
  refine Finset.card_le_card fun t ht ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  exact ht.1

/-- The coin counts sum to the total number of tosses `n`. -/
@[simp, grind =]
theorem sum_coinCount {z n : ℕ} (ω : Fin n → Fin z × Bool) :
    ∑ i : Fin z, coinCount ω i = n := by
  simp only [coinCount_def]
  rw [← Finset.card_biUnion]
  · have huniv : Finset.univ.biUnion (fun i : Fin z ↦
        Finset.univ.filter fun t : Fin n ↦ (ω t).1 = i) = Finset.univ := by
      ext t
      simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro t hti htj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hti htj
    exact hij (hti.symm.trans htj)

/-- The uniform probability vector on `Fin z` (`1 ≤ z`). -/
noncomputable def uniformFinSimplex (z : ℕ) (hz : 1 ≤ z) : StdSimplex ℝ≥0 (Fin z) where
  weights := Finsupp.equivFunOnFinite.symm fun _ ↦ (z : ℝ≥0)⁻¹
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hz0 : (z : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
    exact mul_inv_cancel₀ hz0

@[simp, grind =]
theorem uniformFinSimplex_weights {z : ℕ} (hz : 1 ≤ z) (i : Fin z) :
    (uniformFinSimplex z hz).weights i = (z : ℝ≥0)⁻¹ := by
  simp [uniformFinSimplex]

@[grind =]
theorem coe_multinomialCellProbability_uniformFinSimplex {z : ℕ} (hz : 1 ≤ z) (i : Fin z) :
    ((uniformFinSimplex z hz).multinomialCellProbability i : ℝ) = (z : ℝ)⁻¹ := by
  rw [StdSimplex.coe_multinomialCellProbability, uniformFinSimplex_weights, NNReal.coe_inv,
    NNReal.coe_natCast]

private lemma uniformOn_univ_fin_singleton {z : ℕ} (_hz : 1 ≤ z) (i : Fin z) :
    (uniformOn (Set.univ : Set (Fin z))) {i} = (z : ℝ≥0∞)⁻¹ := by
  rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
  simp

private lemma uniformOn_univ_fin_eq_categoricalMeasure {z : ℕ} (hz : 1 ≤ z) :
    (uniformOn (Set.univ : Set (Fin z))) =
      TauCeti.Probability.categoricalMeasure (uniformFinSimplex z hz) := by
  apply Measure.ext_of_singleton
  intro i
  rw [TauCeti.Probability.categoricalMeasure_singleton, uniformFinSimplex_weights,
    uniformOn_univ_fin_singleton hz, ENNReal.coe_inv
      (Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne')]
  simp

/-- Under `coinNullLaw z n`, the coin-count vector `coinCount` has law
`multinomialMeasure n (uniformFinSimplex z hz)`. -/
theorem hasLaw_coinCount_coinNullLaw {z : ℕ} (hz : 1 ≤ z) (n : ℕ) :
    HasLaw (fun ω : Fin n → Fin z × Bool ↦ coinCount ω)
      (TauCeti.Probability.multinomialMeasure n (uniformFinSimplex z hz)) (coinNullLaw z n) := by
  have : Nonempty (Fin z) := ⟨⟨0, hz⟩⟩
  let round₀ : Measure (Fin z × Bool) :=
    (uniformOn (Set.univ : Set (Fin z))).prod
      (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)
  have hind : iIndepFun (fun (t : Fin n) (ω : Fin n → Fin z × Bool) ↦ (ω t).1)
      (coinNullLaw z n) := by
    rw [coinNullLaw_def]
    exact iIndepFun_pi (fun _ ↦ measurable_fst.aemeasurable)
  have hlaw (t : Fin n) : HasLaw (fun ω : Fin n → Fin z × Bool ↦ (ω t).1)
      (TauCeti.Probability.categoricalMeasure (uniformFinSimplex z hz)) (coinNullLaw z n) := by
    refine ⟨(measurable_fst.comp (measurable_pi_apply t)).aemeasurable, ?_⟩
    rw [coinNullLaw_def]
    have heval := (measurePreserving_eval (fun _ : Fin n ↦ round₀) t).map_eq
    change (Measure.pi fun _ : Fin n ↦ round₀).map
      (Prod.fst ∘ fun ω : Fin n → Fin z × Bool ↦ ω t) = _
    rw [← Measure.map_map measurable_fst (measurable_pi_apply t), heval]
    simp only [round₀, Measure.map_fst_prod, measure_univ, one_smul,
      uniformOn_univ_fin_eq_categoricalMeasure hz]
  have hmult := hind.hasLaw_card_filter_multinomialMeasure hlaw Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hmult
  exact hmult.congr (Filter.Eventually.of_forall fun ω ↦ by ext i; rfl)

/-- Under `coinNullLaw z n`, each marginal coin count `coinCount · i` is binomial
`Bin(n, 1 / z)`. -/
theorem hasLaw_coinCount_apply_coinNullLaw {z : ℕ} (hz : 1 ≤ z) (n : ℕ) (i : Fin z) :
    HasLaw (fun ω : Fin n → Fin z × Bool ↦ coinCount ω i)
      Bin(n, (uniformFinSimplex z hz).multinomialCellProbability i) (coinNullLaw z n) := by
  have hmult := hasLaw_coinCount_coinNullLaw hz n
  have heval : HasLaw (fun k : Fin z → ℕ ↦ k i)
      Bin(n, (uniformFinSimplex z hz).multinomialCellProbability i)
      (TauCeti.Probability.multinomialMeasure n (uniformFinSimplex z hz)) :=
    ⟨(measurable_pi_apply i).aemeasurable,
      TauCeti.Probability.map_eval_multinomialMeasure n (uniformFinSimplex z hz) i⟩
  exact heval.comp hmult

end CountsAndMultinomial

/-! ### Singleton support and absolute continuity under the null law -/

section NullSupport

private lemma half_unit_singleton (y : Bool) :
    bernoulliMeasure true false (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) {y} =
      (2 : ℝ≥0∞)⁻¹ := by
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).mp ?_
  rw [← measureReal_def, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  cases y
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by simp) rfl]
    norm_num
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      rfl (by simp)]
    norm_num

/-- Singleton mass of `coinNullLaw z n`. -/
theorem coinNullLaw_singleton {z : ℕ} (hz : 1 ≤ z) (n : ℕ) (ω : Fin n → Fin z × Bool) :
    coinNullLaw z n {ω} = ((z : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) ^ n := by
  have : Nonempty (Fin z) := ⟨⟨0, hz⟩⟩
  rw [coinNullLaw_def, Measure.pi_singleton]
  have hround (p : Fin z × Bool) :
      ((uniformOn (Set.univ : Set (Fin z))).prod
        (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)) {p} =
        (z : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformOn_univ_fin_singleton hz,
      half_unit_singleton]
  simp_rw [hround]
  simp

/-- Every trajectory has nonzero mass under `coinNullLaw z n` when `1 ≤ z`. -/
theorem coinNullLaw_singleton_ne_zero {z : ℕ} (hz : 1 ≤ z) (n : ℕ) (ω : Fin n → Fin z × Bool) :
    coinNullLaw z n {ω} ≠ 0 := by
  rw [coinNullLaw_singleton hz n ω]
  refine pow_ne_zero _ (mul_ne_zero (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top z)) ?_)
  simp

/-- Every trajectory has strictly positive real mass under `coinNullLaw z n` when `1 ≤ z`. -/
theorem coinNullLaw_real_singleton_pos {z : ℕ} (hz : 1 ≤ z) (n : ℕ) (ω : Fin n → Fin z × Bool) :
    0 < (coinNullLaw z n).real {ω} := by
  have : IsProbabilityMeasure (coinNullLaw z n) := isProbabilityMeasure_coinNullLaw hz n
  rw [measureReal_def]
  exact ENNReal.toReal_pos (coinNullLaw_singleton_ne_zero hz n ω) (measure_ne_top _ _)

/-- For `1 ≤ z`, `coinAltLaw` is absolutely continuous with respect to `coinNullLaw`. -/
theorem coinAltLaw_absolutelyContinuous_coinNullLaw {z s : ℕ} (hz : 1 ≤ z) (n : ℕ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    coinAltLaw z s n δ hδ0 hδ1 ≪ coinNullLaw z n :=
  TauCeti.absolutelyContinuous_of_forall_singleton_ne_zero (coinNullLaw_singleton_ne_zero hz n)

end NullSupport

end Papers.arxiv_2511_03708

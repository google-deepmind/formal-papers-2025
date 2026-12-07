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

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import Papers.arxiv_2511_03708.CoinModel.Moments

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.GeneratingFunction

/-!
# Coin-Model Second Moment, Pearson `χ²`, and Pinsker Total Variation Bounds

Establishes conditional independence given `coinCount`, the second-moment `χ²`-divergence
representation `chiSqDiv_coinAltLaw_coinNullLaw_eq`, multinomial negative association and
hypergeometric MGF bounds, the Pearson `χ²`-divergence bound,
the Pinsker total-variation bound, and explicit non-vacuity witnesses
(`Section 5.3` of `arXiv:2511.03708v2`).

## Main declarations

- `Papers.arxiv_2511_03708.chiSqDiv_coinAltLaw_coinNullLaw_eq`
- `Papers.arxiv_2511_03708.integral_mul_prod_symCoinFactor_eq_integral_mul_coinMixFactor`
- `Papers.arxiv_2511_03708.integral_coinMixFactor_coinCount`,
  `Papers.arxiv_2511_03708.integral_prod_coinMixFactor_coinCount_le`,
  `Papers.arxiv_2511_03708.integral_sq_likelihoodRatio_le_exp`
- `Papers.arxiv_2511_03708.chiSqDiv_coinAltLaw_coinNullLaw_le`
- `Papers.arxiv_2511_03708.probTvDist_coinNullLaw_coinAltLaw_le`
- `Papers.arxiv_2511_03708.exists_coinModel_bounds_witness`,
  `Papers.arxiv_2511_03708.exists_coinModel_pos_chiSqDiv_witness`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):

- Section 5.3.1: `chiSqDiv_coinAltLaw_coinNullLaw_le`.
- Section 5.3.2: `probTvDist_coinNullLaw_coinAltLaw_le`.
- Section 5.3.3: `integral_coinMixFactor_coinCount`,
  `integral_prod_coinMixFactor_coinCount_le`, `integral_sq_likelihoodRatio_le_exp`.

## Formalization Notes

- `Lemma 5` (`main.tex:1633–1637`) assumes the asymptotic condition
  `$n \delta^2 z^{-1} < o(1)$`; here it is expressed by the explicit non-asymptotic guard
  `4 * (n : ℝ) * δ ^ 2 / z ≤ 1`.
-/

public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2511_03708

/-! ### Conditional independence given `coinCount` and second-moment `χ²` identity -/

section SecondMoment

/-- Second-moment representation of the Pearson `χ²`-divergence between `coinAltLaw` and
`coinNullLaw`: `χ²(Q, P₀) = ENNReal.ofReal (E_{P₀}[Λ²] - 1)`. -/
theorem chiSqDiv_coinAltLaw_coinNullLaw_eq {z s : ℕ} (hz : 1 ≤ z) (hs : s ≤ z) (n : ℕ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    chiSqDiv (coinAltLaw z s n δ hδ0 hδ1) (coinNullLaw z n) =
      ENNReal.ofReal
        ((∫ ω, (∫ S, (∏ i ∈ S, symCoinFactor (coinHeads ω i) (coinCount ω i) δ)
          ∂(ProbabilityTheory.uniformPowersetCardMeasure z s)) ^ 2 ∂(coinNullLaw z n)) - 1) := by
  have : IsProbabilityMeasure (coinNullLaw z n) := isProbabilityMeasure_coinNullLaw hz n
  have : IsProbabilityMeasure (coinAltLaw z s n δ hδ0 hδ1) :=
    isProbabilityMeasure_coinAltLaw hz hs n hδ0 hδ1
  let Λ (ω : Fin n → Fin z × Bool) : ℝ :=
    ∫ S, (∏ i ∈ S, symCoinFactor (coinHeads ω i) (coinCount ω i) δ)
      ∂(ProbabilityTheory.uniformPowersetCardMeasure z s)
  rw [chiSqDiv_of_ac (coinAltLaw_absolutelyContinuous_coinNullLaw hz n hδ0 hδ1), lintegral_fintype]
  have hsum : ∑ ω : Fin n → Fin z × Bool,
      ENNReal.ofReal ((((coinAltLaw z s n δ hδ0 hδ1).rnDeriv (coinNullLaw z n) ω).toReal - 1) ^ 2) *
        coinNullLaw z n {ω} =
      ENNReal.ofReal (∑ ω : Fin n → Fin z × Bool, (coinNullLaw z n).real {ω} * (Λ ω - 1) ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun ω _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [rnDeriv_coinAltLaw_coinNullLaw_toReal hz s n hδ0 hδ1 ω,
      show coinNullLaw z n {ω} = ENNReal.ofReal ((coinNullLaw z n).real {ω}) from
        (ofReal_measureReal (measure_ne_top _ _)).symm,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  rw [hsum]
  congr 1
  have hmean : ∑ ω : Fin n → Fin z × Bool, (coinNullLaw z n).real {ω} * Λ ω = 1 := by
    calc ∑ ω : Fin n → Fin z × Bool, (coinNullLaw z n).real {ω} * Λ ω
        = ∑ ω : Fin n → Fin z × Bool, (coinAltLaw z s n δ hδ0 hδ1).real {ω} := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          dsimp only [Λ]
          rw [← coinAltLaw_real_singleton_div_coinNullLaw hz s n hδ0 hδ1 ω,
            mul_div_cancel₀ _ (coinNullLaw_real_singleton_pos hz n ω).ne']
      _ = 1 := by simp
  have htot : ∑ ω : Fin n → Fin z × Bool, (coinNullLaw z n).real {ω} = 1 := by simp
  have hint : ∫ ω, Λ ω ^ 2 ∂(coinNullLaw z n) =
      ∑ ω : Fin n → Fin z × Bool, (coinNullLaw z n).real {ω} * Λ ω ^ 2 := by
    rw [integral_fintype Integrable.of_finite]
    simp [smul_eq_mul]
  rw [hint]
  calc ∑ ω : Fin n → Fin z × Bool, (coinNullLaw z n).real {ω} * (Λ ω - 1) ^ 2
      = ∑ ω, ((coinNullLaw z n).real {ω} * Λ ω ^ 2 - 2 * ((coinNullLaw z n).real {ω} * Λ ω) +
          (coinNullLaw z n).real {ω}) := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_; ring
    _ = (∑ ω, (coinNullLaw z n).real {ω} * Λ ω ^ 2) -
          2 * (∑ ω, (coinNullLaw z n).real {ω} * Λ ω) +
          (∑ ω, (coinNullLaw z n).real {ω}) := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    _ = (∑ ω, (coinNullLaw z n).real {ω} * Λ ω ^ 2) - 1 := by
        rw [hmean, htot]; ring

private lemma half_unit_singleton_local (y : Bool) :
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

private lemma uniformOn_univ_fin_singleton_local {z : ℕ} (_hz : 1 ≤ z) (i : Fin z) :
    (uniformOn (Set.univ : Set (Fin z))) {i} = (z : ℝ≥0∞)⁻¹ := by
  rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
  simp

private lemma integral_coinNullLaw_fubini {z : ℕ} (hz : 1 ≤ z) (n : ℕ)
    (f : (Fin n → Fin z × Bool) → ℝ) :
    ∫ ω, f ω ∂(coinNullLaw z n) =
      ∫ I : Fin n → Fin z, (∫ Y : Fin n → Bool, f (fun t ↦ (I t, Y t))
        ∂(Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩))
        ∂(Measure.pi fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin z))) := by
  have : Nonempty (Fin z) := ⟨⟨0, hz⟩⟩
  have : IsProbabilityMeasure (coinNullLaw z n) := isProbabilityMeasure_coinNullLaw hz n
  let P_I : Measure (Fin n → Fin z) :=
    Measure.pi fun _ : Fin n ↦ uniformOn (Set.univ : Set (Fin z))
  let P_Y : Measure (Fin n → Bool) :=
    Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  let e : (Fin n → Fin z × Bool) ≃ (Fin n → Fin z) × (Fin n → Bool) :=
    { toFun := fun ω ↦ (fun t ↦ (ω t).1, fun t ↦ (ω t).2)
      invFun := fun p t ↦ (p.1 t, p.2 t)
      left_inv := fun ω ↦ by ext t <;> rfl
      right_inv := fun p ↦ by ext t <;> rfl }
  have hmass (p : (Fin n → Fin z) × (Fin n → Bool)) :
      (coinNullLaw z n).real {e.symm p} = P_I.real {p.1} * P_Y.real {p.2} := by
    rw [measureReal_def, coinNullLaw_def, Measure.pi_singleton, ENNReal.toReal_prod,
      measureReal_def, measureReal_def, Measure.pi_singleton, Measure.pi_singleton,
      ENNReal.toReal_prod, ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    change (((uniformOn (Set.univ : Set (Fin z))).prod
      (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)) {(p.1 t, p.2 t)}).toReal = _
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformOn_univ_fin_singleton_local hz,
      half_unit_singleton_local, ENNReal.toReal_mul]
  rw [integral_fintype Integrable.of_finite, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp_rw [smul_eq_mul, hmass, mul_assoc, ← Finset.mul_sum]
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [smul_eq_mul, integral_fintype Integrable.of_finite]
  congr 1

private lemma hasLaw_card_filter_pi_bernoulli_local {ι : Type*} [Fintype ι] :
    HasLaw (fun y : ι → Bool ↦ (Finset.univ.filter fun t : ι ↦ y t = true).card)
      Bin(Fintype.card ι, ⟨1 / 2, by norm_num, by norm_num⟩)
      (Measure.pi fun _ : ι ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) := by
  let ν := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  let φ : Bool → ℕ := fun b ↦ if b = true then 1 else 0
  have hind : iIndepFun (fun (t : ι) (y : ι → Bool) ↦ φ (y t)) (Measure.pi fun _ : ι ↦ ν) :=
    iIndepFun_pi (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hcoord (t : ι) : HasLaw (fun y : ι → Bool ↦ φ (y t))
      Ber((1 : ℕ), 0, ⟨1 / 2, by norm_num, by norm_num⟩) (Measure.pi fun _ : ι ↦ ν) := by
    have hφ : HasLaw φ Ber((1 : ℕ), 0, ⟨1 / 2, by norm_num, by norm_num⟩) ν :=
      ⟨Measurable.of_discrete.aemeasurable, by
        dsimp [ν]
        rw [map_bernoulliMeasure]
        simp [φ]⟩
    exact hφ.comp (measurePreserving_eval (fun _ : ι ↦ ν) t).hasLaw
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind hcoord
  refine hsum.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [φ, Finset.sum_boole]
  rw [Finset.card_filter]
  simp

private lemma integral_prod_coinHeads_given_coins (z n : ℕ) (I : Fin n → Fin z)
    (h : Fin z → ℕ → ℝ) :
    ∫ Y : Fin n → Bool, (∏ i : Fin z, h i (coinHeads (fun t ↦ (I t, Y t)) i))
        ∂(Measure.pi fun _ : Fin n ↦
          bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) =
      ∏ i : Fin z, ∫ r, h i r ∂Bin((Finset.univ.filter fun t : Fin n ↦ I t = i).card,
        ⟨1 / 2, by norm_num, by norm_num⟩) := by
  let ν := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  let P_Y : Measure (Fin n → Bool) := Measure.pi fun _ : Fin n ↦ ν
  let T (i : Fin z) : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦ I t = i
  let e : (Fin n → Bool) ≃ ((i : Fin z) → T i → Bool) :=
    { toFun := fun Y i t ↦ Y t.1
      invFun := fun g t ↦ g (I t) ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun g ↦ by
        ext i ⟨t, ht⟩
        have hti : I t = i := (Finset.mem_filter.mp ht).2
        subst hti
        rfl }
  let Q : Measure ((i : Fin z) → T i → Bool) :=
    Measure.pi fun i : Fin z ↦ Measure.pi fun _ : T i ↦ ν
  let eIdx : ((i : Fin z) × T i) ≃ Fin n :=
    { toFun := fun p ↦ p.2.1
      invFun := fun t ↦ ⟨I t, ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
      left_inv := fun ⟨i, ⟨t, ht⟩⟩ ↦ by
        have hti : I t = i := (Finset.mem_filter.mp ht).2
        subst hti
        rfl
      right_inv := fun _ ↦ rfl }
  have hsigma (g : (i : Fin z) → T i → Bool) (i : Fin z) (t : T i) :
      e.symm g t.1 = g i t := by
    rcases t with ⟨t0, ht0⟩
    have hti : I t0 = i := (Finset.mem_filter.mp ht0).2
    have hpair : (⟨I t0, ⟨t0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩ :
        (j : Fin z) × T j) = ⟨i, ⟨t0, ht0⟩⟩ :=
      Sigma.ext hti (Subtype.heq_iff_coe_eq (fun _ ↦ by simp [T, hti]) |>.mpr rfl)
    exact congrArg (fun p : (j : Fin z) × T j ↦ g p.1 p.2) hpair
  have hmass (g : (i : Fin z) → T i → Bool) : P_Y.real {e.symm g} = Q.real {g} := by
    rw [measureReal_def, measureReal_def, Measure.pi_singleton, Measure.pi_singleton,
      ENNReal.toReal_prod, ENNReal.toReal_prod]
    rw [Fintype.prod_equiv eIdx.symm _ (fun p : (i : Fin z) × T i ↦ (ν {g p.1 p.2}).toReal)
      fun t ↦ by
        dsimp [eIdx]
        rfl]
    rw [Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Measure.pi_singleton, ENNReal.toReal_prod]
  have hR (i : Fin z) (Y : Fin n → Bool) :
      coinHeads (fun t ↦ (I t, Y t)) i =
        (Finset.univ.filter fun t : T i ↦ Y t.1 = true).card := by
    rw [coinHeads_def]
    exact Finset.card_bij
      (fun t ht ↦ ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.1⟩⟩)
      (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2.2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun ⟨t, ht⟩ hyt ↦ ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp ht).2, (Finset.mem_filter.mp hyt).2⟩, rfl⟩)
  calc ∫ Y : Fin n → Bool, (∏ i : Fin z, h i (coinHeads (fun t ↦ (I t, Y t)) i)) ∂P_Y
      = ∑ g : (i : Fin z) → T i → Bool, Q.real {g} *
          ∏ i : Fin z, h i (Finset.univ.filter fun t : T i ↦ g i t = true).card := by
        rw [integral_fintype Integrable.of_finite, ← Equiv.sum_comp e.symm]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [smul_eq_mul, hmass g]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [hR i (e.symm g)]
        congr 1
        refine congrArg Finset.card (Finset.filter_congr fun t _ ↦ ?_)
        simp [hsigma g i t]
    _ = ∫ g : (i : Fin z) → T i → Bool,
          (∏ i : Fin z, h i (Finset.univ.filter fun t : T i ↦ g i t = true).card)
          ∂(Measure.pi fun i : Fin z ↦ Measure.pi fun _ : T i ↦ ν) := by
        change _ = ∫ g, _ ∂Q
        rw [integral_fintype Integrable.of_finite]
        simp [smul_eq_mul]
    _ = ∏ i : Fin z, ∫ y : T i → Bool,
          h i (Finset.univ.filter fun t : T i ↦ y t = true).card
          ∂(Measure.pi fun _ : T i ↦ ν) :=
        MeasureTheory.integral_fintype_prod_eq_prod
          (fun i (y : T i → Bool) ↦ h i (Finset.univ.filter fun t : T i ↦ y t = true).card)
    _ = ∏ i : Fin z, ∫ r, h i r ∂Bin((T i).card, ⟨1 / 2, by norm_num, by norm_num⟩) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have hX_law := hasLaw_card_filter_pi_bernoulli_local (ι := T i)
        rw [Fintype.card_coe] at hX_law
        rw [← hX_law.map_eq, integral_map hX_law.aemeasurable
          (Measurable.of_discrete (f := h i)).aestronglyMeasurable]

/-- **Conditional expectation given `coinCount`** (`Section 5.3.3`): for any weight function `g`
of the coin counts `coinCount`, the expectation of
`g (coinCount ω) * (∏_{i ∈ S} mᵢ) (∏_{j ∈ S'} mⱼ)` under `coinNullLaw` equals
`E[g (coinCount ω) * ∏_{i ∈ S ∩ S'} g_δ(Nᵢ)]`. -/
theorem integral_mul_prod_symCoinFactor_eq_integral_mul_coinMixFactor {z : ℕ} (hz : 1 ≤ z)
    (n : ℕ) (S S' : Finset (Fin z)) (δ : ℝ) (g : (Fin z → ℕ) → ℝ) :
    ∫ ω, g (coinCount ω) *
        ((∏ i ∈ S, symCoinFactor (coinHeads ω i) (coinCount ω i) δ) *
          (∏ j ∈ S', symCoinFactor (coinHeads ω j) (coinCount ω j) δ)) ∂(coinNullLaw z n) =
      ∫ ω, g (coinCount ω) *
        (∏ i ∈ S ∩ S', coinMixFactor δ (coinCount ω i)) ∂(coinNullLaw z n) := by
  rw [integral_coinNullLaw_fubini hz n, integral_coinNullLaw_fubini hz n]
  refine integral_congr_ae (Filter.Eventually.of_forall fun I ↦ ?_)
  let N (i : Fin z) : ℕ := (Finset.univ.filter fun t : Fin n ↦ I t = i).card
  have hcount (Y : Fin n → Bool) : coinCount (fun t ↦ (I t, Y t)) = N := by
    ext i; rw [coinCount_def]
  let h : Fin z → ℕ → ℝ := fun i r ↦
    if i ∈ S ∩ S' then symCoinFactor r (N i) δ ^ 2
    else if i ∈ (S \ S') ∪ (S' \ S) then symCoinFactor r (N i) δ
    else 1
  have hprod_eq (Y : Fin n → Bool) :
      (∏ i ∈ S, symCoinFactor (coinHeads (fun t ↦ (I t, Y t)) i) (N i) δ) *
        (∏ j ∈ S', symCoinFactor (coinHeads (fun t ↦ (I t, Y t)) j) (N j) δ) =
        ∏ i : Fin z, h i (coinHeads (fun t ↦ (I t, Y t)) i) := by
    have hS : ∏ i ∈ S, symCoinFactor (coinHeads (fun t ↦ (I t, Y t)) i) (N i) δ =
        ∏ i : Fin z, if i ∈ S then
          symCoinFactor (coinHeads (fun t ↦ (I t, Y t)) i) (N i) δ else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    have hS' : ∏ j ∈ S', symCoinFactor (coinHeads (fun t ↦ (I t, Y t)) j) (N j) δ =
        ∏ j : Fin z, if j ∈ S' then
          symCoinFactor (coinHeads (fun t ↦ (I t, Y t)) j) (N j) δ else 1 := by
      rw [Finset.prod_ite_mem, Finset.univ_inter]
    rw [hS, hS', ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [h]
    by_cases hiS : i ∈ S <;> by_cases hiS' : i ∈ S' <;>
      simp [hiS, hiS', Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, sq]
  simp_rw [hcount, integral_const_mul, hprod_eq, integral_prod_coinHeads_given_coins]
  congr 1
  calc ∏ i : Fin z, ∫ r, h i r ∂Bin(N i, ⟨1 / 2, by norm_num, by norm_num⟩)
      = ∏ i : Fin z, if i ∈ S ∩ S' then coinMixFactor δ (N i) else 1 := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp [h]
        by_cases hi : i ∈ S ∩ S'
        · simp only [hi, ↓reduceIte, integral_sq_symCoinFactor_binomial]
        · by_cases hi2 : i ∈ (S \ S') ∪ (S' \ S)
          · simp only [hi, ↓reduceIte, hi2, integral_symCoinFactor_binomial]
          · simp only [hi, ↓reduceIte, hi2, integral_const, probReal_univ, one_smul]
    _ = ∏ i ∈ S ∩ S', coinMixFactor δ (N i) := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]
    _ = ∫ _ : Fin n → Bool, (∏ i ∈ S ∩ S', coinMixFactor δ (N i))
          ∂(Measure.pi fun _ : Fin n ↦
            bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) := by
        rw [integral_const, probReal_univ, one_smul]

/-- Unconditional second-moment reduction (`Section 5.3.3`):
`E_{P₀}[(∏_{i ∈ S} mᵢ)(∏_{j ∈ S'} mⱼ)] = E_{P₀}[∏_{i ∈ S ∩ S'} g_δ(Nᵢ)]`. -/
theorem integral_prod_symCoinFactor_mul_eq_integral_coinMixFactor {z : ℕ} (hz : 1 ≤ z)
    (n : ℕ) (S S' : Finset (Fin z)) (δ : ℝ) :
    ∫ ω, (∏ i ∈ S, symCoinFactor (coinHeads ω i) (coinCount ω i) δ) *
        (∏ j ∈ S', symCoinFactor (coinHeads ω j) (coinCount ω j) δ) ∂(coinNullLaw z n) =
      ∫ ω, ∏ i ∈ S ∩ S', coinMixFactor δ (coinCount ω i) ∂(coinNullLaw z n) := by
  simpa using integral_mul_prod_symCoinFactor_eq_integral_mul_coinMixFactor hz n S S' δ
    (fun _ ↦ 1)

end SecondMoment

/-! ### Multinomial negative association, hypergeometric MGF, `χ²` bound, and Pinsker TV bound -/

section Bounds

/-- Binomial PGF evaluation of `E_{P₀}[g_δ(Nᵢ)] = g_{δ/√z}(n)` (`Section 5.3.3`). -/
theorem integral_coinMixFactor_coinCount {z : ℕ} (hz : 1 ≤ z) (n : ℕ) (i : Fin z) (δ : ℝ) :
    ∫ ω, coinMixFactor δ (coinCount ω i) ∂(coinNullLaw z n) =
      coinMixFactor (δ / Real.sqrt z) n := by
  have hz_pos : (0 : ℝ) < z := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  let p_i := (uniformFinSimplex z hz).multinomialCellProbability i
  have hp_i : (p_i : ℝ) = (z : ℝ)⁻¹ := coe_multinomialCellProbability_uniformFinSimplex hz i
  have hlaw := hasLaw_coinCount_apply_coinNullLaw hz n i
  have hint : ∫ ω, coinMixFactor δ (coinCount ω i) ∂(coinNullLaw z n) =
      ∫ m : ℕ, coinMixFactor δ m ∂((coinNullLaw z n).map fun ω ↦ coinCount ω i) :=
    (integral_map hlaw.aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm
  rw [hint, hlaw.map_eq]
  have hpgf (t : ℝ) :
      ∫ m : ℕ, t ^ m ∂Bin(n, p_i) = (1 - (z : ℝ)⁻¹ + (z : ℝ)⁻¹ * t) ^ n := by
    have h := TauCeti.Probability.pgf_binomial n p_i t
    rw [TauCeti.Probability.pgf_def, hp_i] at h
    simpa only [id_eq] using h
  have hexp : (fun m : ℕ ↦ coinMixFactor δ m) =
      fun m ↦ ((1 + 4 * δ ^ 2) ^ m + (1 - 4 * δ ^ 2) ^ m) / 2 := by
    ext m; rw [coinMixFactor_def]
  rw [hexp, integral_div,
    integral_add (integrable_binomial _) (integrable_binomial _),
    hpgf (1 + 4 * δ ^ 2), hpgf (1 - 4 * δ ^ 2), coinMixFactor_def]
  have hsqz : Real.sqrt (z : ℝ) ^ 2 = z := Real.sq_sqrt hz_pos.le
  have h1 : 1 - (z : ℝ)⁻¹ + (z : ℝ)⁻¹ * (1 + 4 * δ ^ 2) = 1 + 4 * (δ / Real.sqrt z) ^ 2 := by
    rw [div_pow, hsqz]; field_simp [hz_pos.ne']; ring
  have h2 : 1 - (z : ℝ)⁻¹ + (z : ℝ)⁻¹ * (1 - 4 * δ ^ 2) = 1 - 4 * (δ / Real.sqrt z) ^ 2 := by
    rw [div_pow, hsqz]; field_simp [hz_pos.ne']; ring
  rw [h1, h2]

/-- Multinomial negative association bound (`Section 5.3.3`):
`E_{P₀}[∏_{i ∈ S ∩ S'} g_δ(Nᵢ)] ≤ (g_{δ/√z}(n))^{|S ∩ S'|}`. -/
theorem integral_prod_coinMixFactor_coinCount_le {z : ℕ} (hz : 1 ≤ z) (n : ℕ)
    (S S' : Finset (Fin z)) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    ∫ ω, ∏ i ∈ S ∩ S', coinMixFactor δ (coinCount ω i) ∂(coinNullLaw z n) ≤
      coinMixFactor (δ / Real.sqrt z) n ^ (S ∩ S').card := by
  have hlaw := hasLaw_coinCount_coinNullLaw hz n
  have hint : ∫ ω, ∏ i ∈ S ∩ S', coinMixFactor δ (coinCount ω i) ∂(coinNullLaw z n) =
      ∫ k : Fin z → ℕ, ∏ i ∈ S ∩ S', coinMixFactor δ (k i)
        ∂((coinNullLaw z n).map fun ω ↦ coinCount ω) :=
    (integral_map (f := fun k : Fin z → ℕ ↦ ∏ i ∈ S ∩ S', coinMixFactor δ (k i))
      hlaw.aemeasurable Measurable.of_discrete.aestronglyMeasurable).symm
  rw [hint, hlaw.map_eq]
  have hna := ProbabilityTheory.integral_prod_le_prod_integral_multinomialMeasure
    n (uniformFinSimplex z hz) (S ∩ S') (f := fun _ m ↦ coinMixFactor δ m)
    (fun _ _ m ↦ coinMixFactor_nonneg hδ0 hδ1 m)
    (fun _ _ ↦ monotone_coinMixFactor hδ0 hδ1)
  refine hna.trans_eq ?_
  have hterm (i : Fin z) :
      ∫ k : Fin z → ℕ, coinMixFactor δ (k i)
        ∂(TauCeti.Probability.multinomialMeasure n (uniformFinSimplex z hz)) =
        coinMixFactor (δ / Real.sqrt z) n := by
    rw [← hlaw.map_eq,
      integral_map hlaw.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    exact integral_coinMixFactor_coinCount hz n i δ
  simp_rw [hterm, Finset.prod_const]

/-- Hypergeometric MGF second-moment bound:
`E_{P₀}[Λ²] ≤ exp ((s² / z) * (g_{δ/√z}(n) - 1))`. -/
theorem integral_sq_likelihoodRatio_le_exp {z s : ℕ} (hz : 1 ≤ z) (hs : s ≤ z) (n : ℕ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    ∫ ω, (∫ S, (∏ i ∈ S, symCoinFactor (coinHeads ω i) (coinCount ω i) δ)
        ∂(ProbabilityTheory.uniformPowersetCardMeasure z s)) ^ 2 ∂(coinNullLaw z n) ≤
      Real.exp ((s : ℝ) ^ 2 / z * (coinMixFactor (δ / Real.sqrt z) n - 1)) := by
  have : IsProbabilityMeasure (coinNullLaw z n) := isProbabilityMeasure_coinNullLaw hz n
  let μS := ProbabilityTheory.uniformPowersetCardMeasure z s
  have : IsProbabilityMeasure μS :=
    ProbabilityTheory.isProbabilityMeasure_uniformPowersetCardMeasure hs
  let m (ω : Fin n → Fin z × Bool) (i : Fin z) : ℝ :=
    symCoinFactor (coinHeads ω i) (coinCount ω i) δ
  have hsq_expand (ω : Fin n → Fin z × Bool) :
      (∫ S, ∏ i ∈ S, m ω i ∂μS) ^ 2 =
        ∑ S : Finset (Fin z), ∑ S' : Finset (Fin z),
          (μS.real {S} * μS.real {S'}) * ((∏ i ∈ S, m ω i) * (∏ j ∈ S', m ω j)) := by
    rw [integral_fintype Integrable.of_finite, sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S' _ ↦ ?_
    simp only [smul_eq_mul]
    ring
  change ∫ ω, (∫ S, ∏ i ∈ S, m ω i ∂μS) ^ 2 ∂(coinNullLaw z n) ≤ _
  simp_rw [hsq_expand]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hsum_eq :
      (∑ S : Finset (Fin z), ∫ ω, ∑ S' : Finset (Fin z),
          (μS.real {S} * μS.real {S'}) * ((∏ i ∈ S, m ω i) * (∏ j ∈ S', m ω j))
          ∂(coinNullLaw z n)) =
      ∑ S : Finset (Fin z), ∑ S' : Finset (Fin z),
        (μS.real {S} * μS.real {S'}) *
          ∫ ω, ∏ i ∈ S ∩ S', coinMixFactor δ (coinCount ω i) ∂(coinNullLaw z n) := by
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun S' _ ↦ ?_
    rw [integral_const_mul]
    congr 1
    exact integral_prod_symCoinFactor_mul_eq_integral_coinMixFactor hz n S S' δ
  rw [hsum_eq]
  have hz_ge_one : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hsqrt_ge_one : 1 ≤ Real.sqrt z := Real.one_le_sqrt.mpr hz_ge_one
  have hb0 : 0 ≤ δ / Real.sqrt z := div_nonneg hδ0 (by positivity)
  have hb1 : δ / Real.sqrt z < 1 / 2 := (div_le_self hδ0 hsqrt_ge_one).trans_lt hδ1
  have ht : 1 ≤ coinMixFactor (δ / Real.sqrt z) n := one_le_coinMixFactor hb0 hb1 n
  have hinner_le (S : Finset (Fin z)) :
      μS.real {S} * ∑ S' : Finset (Fin z), μS.real {S'} *
          ∫ ω, ∏ i ∈ S ∩ S', coinMixFactor δ (coinCount ω i) ∂(coinNullLaw z n) ≤
        μS.real {S} * Real.exp ((s : ℝ) ^ 2 / z * (coinMixFactor (δ / Real.sqrt z) n - 1)) := by
    by_cases hScard : S.card = s
    · refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      calc ∑ S' : Finset (Fin z), μS.real {S'} *
              ∫ ω, ∏ i ∈ S ∩ S', coinMixFactor δ (coinCount ω i) ∂(coinNullLaw z n)
          ≤ ∑ S' : Finset (Fin z), μS.real {S'} *
              coinMixFactor (δ / Real.sqrt z) n ^ (S ∩ S').card :=
            Finset.sum_le_sum fun S' _ ↦ mul_le_mul_of_nonneg_left
              (integral_prod_coinMixFactor_coinCount_le hz n S S' hδ0 hδ1) measureReal_nonneg
        _ = ∫ S' : Finset (Fin z),
              coinMixFactor (δ / Real.sqrt z) n ^ ((S ∩ S').card : ℝ) ∂μS := by
            rw [integral_fintype Integrable.of_finite]
            refine Finset.sum_congr rfl fun S' _ ↦ ?_
            rw [smul_eq_mul, Real.rpow_natCast]
        _ ≤ Real.exp ((s : ℝ) ^ 2 / z * (coinMixFactor (δ / Real.sqrt z) n - 1)) :=
            ProbabilityTheory.integral_rpow_card_inter_le_exp hScard ht
    · have hzero : μS.real {S} = 0 := by rw [measureReal_def]; simp [μS, hScard]
      simp [hzero]
  calc ∑ S : Finset (Fin z), ∑ S' : Finset (Fin z), (μS.real {S} * μS.real {S'}) *
          ∫ ω, ∏ i ∈ S ∩ S', coinMixFactor δ (coinCount ω i) ∂(coinNullLaw z n)
      = ∑ S : Finset (Fin z), μS.real {S} * ∑ S' : Finset (Fin z), μS.real {S'} *
          ∫ ω, ∏ i ∈ S ∩ S', coinMixFactor δ (coinCount ω i) ∂(coinNullLaw z n) := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S' _ ↦ by ring
    _ ≤ ∑ S : Finset (Fin z),
          μS.real {S} * Real.exp ((s : ℝ) ^ 2 / z * (coinMixFactor (δ / Real.sqrt z) n - 1)) :=
        Finset.sum_le_sum fun S _ ↦ hinner_le S
    _ = Real.exp ((s : ℝ) ^ 2 / z * (coinMixFactor (δ / Real.sqrt z) n - 1)) := by
        rw [← Finset.sum_mul]
        simp

private lemma coinMixFactor_sub_one_le_sq {z : ℕ} (hz : 1 ≤ z) (n : ℕ) (δ : ℝ)
    (hsmall : 4 * (n : ℝ) * δ ^ 2 / z ≤ 1) :
    coinMixFactor (δ / Real.sqrt z) n - 1 ≤ (4 * (n : ℝ) * δ ^ 2 / z) ^ 2 := by
  have hz_pos : (0 : ℝ) < z := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set ε : ℝ := 4 * (δ / Real.sqrt z) ^ 2
  have hε_eq : ε = 4 * δ ^ 2 / z := by
    rw [show ε = 4 * (δ / Real.sqrt z) ^ 2 from rfl, div_pow, Real.sq_sqrt hz_pos.le]
    ring
  have hε0 : 0 ≤ ε := by positivity
  set u : ℝ := (n : ℝ) * ε
  have hu0 : 0 ≤ u := by positivity
  have hu1 : u ≤ 1 := by
    have hu_eq : u = 4 * (n : ℝ) * δ ^ 2 / z := by dsimp [u]; rw [hε_eq]; ring
    linarith [hu_eq, hsmall]
  have hg_le : coinMixFactor (δ / Real.sqrt z) n ≤ (Real.exp u + Real.exp (-u)) / 2 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [u]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hε1 : ε ≤ 1 := by
        have hmul : (1 : ℝ) * ε ≤ (n : ℝ) * ε := mul_le_mul_of_nonneg_right hn1 hε0
        linarith
      have h1 : (1 + ε) ^ n ≤ Real.exp u := by
        calc (1 + ε) ^ n ≤ Real.exp ε ^ n :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ε]) n
          _ = Real.exp u := by rw [← Real.exp_nat_mul]
      have h2 : (1 - ε) ^ n ≤ Real.exp (-u) := by
        calc (1 - ε) ^ n ≤ Real.exp (-ε) ^ n :=
              pow_le_pow_left₀ (sub_nonneg.mpr hε1)
                (by linarith [Real.add_one_le_exp (-ε)]) n
          _ = Real.exp (-u) := by rw [← Real.exp_nat_mul]; dsimp [u]; ring_nf
      rw [coinMixFactor_def]
      change ((1 + ε) ^ n + (1 - ε) ^ n) / 2 ≤ (Real.exp u + Real.exp (-u)) / 2
      linarith
  have hexp_pos : Real.exp u ≤ 1 + u + (3 / 4 : ℝ) * u ^ 2 := by
    have h := Real.exp_le_one_add_add_sq_div_of_le hu1 zero_le_one (by norm_num)
    linarith [show u ^ 2 / (2 * (1 - (1 : ℝ) / 3)) = (3 / 4 : ℝ) * u ^ 2 by ring]
  have hexp_neg : Real.exp (-u) ≤ 1 - u + (1 / 2 : ℝ) * u ^ 2 := by
    have h := Real.exp_le_one_add_add_sq_div_two_of_nonpos (neg_nonpos.mpr hu0)
    linarith [show (-u) ^ 2 / 2 = (1 / 2 : ℝ) * u ^ 2 by ring]
  have hcosh_le : (Real.exp u + Real.exp (-u)) / 2 - 1 ≤ u ^ 2 := by
    have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
    linarith
  have hu_eq : u = 4 * (n : ℝ) * δ ^ 2 / z := by dsimp [u]; rw [hε_eq]; ring
  rw [← hu_eq]
  linarith

/-- **Pearson `χ²`-divergence bound for the coin model**:
assuming `1 ≤ z`, `s ≤ z`, `0 ≤ δ < 1 / 2`, `4 n δ² / z ≤ 1`, and `n² s² δ⁴ / z³ ≤ 1 / 32`,
`chiSqDiv (coinAltLaw z s n δ hδ0 hδ1) (coinNullLaw z n) ≤ ENNReal.ofReal (32 * n² s² δ⁴ / z³)`. -/
theorem chiSqDiv_coinAltLaw_coinNullLaw_le {z s : ℕ} (hz : 1 ≤ z) (hs : s ≤ z) (n : ℕ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (hsmall : 4 * (n : ℝ) * δ ^ 2 / z ≤ 1)
    (hquad : (n : ℝ) ^ 2 * s ^ 2 * δ ^ 4 / (z : ℝ) ^ 3 ≤ 1 / 32) :
    chiSqDiv (coinAltLaw z s n δ hδ0 hδ1) (coinNullLaw z n) ≤
      ENNReal.ofReal (32 * (n : ℝ) ^ 2 * s ^ 2 * δ ^ 4 / (z : ℝ) ^ 3) := by
  have hz_pos : (0 : ℝ) < z := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  rw [chiSqDiv_coinAltLaw_coinNullLaw_eq hz hs n hδ0 hδ1]
  refine ENNReal.ofReal_le_ofReal ?_
  have h_l2 := integral_sq_likelihoodRatio_le_exp hz hs n hδ0 hδ1
  have hg_bound := coinMixFactor_sub_one_le_sq hz n δ hsmall
  set x : ℝ := 16 * (n : ℝ) ^ 2 * s ^ 2 * δ ^ 4 / (z : ℝ) ^ 3
  have harg : (s : ℝ) ^ 2 / z * (coinMixFactor (δ / Real.sqrt z) n - 1) ≤ x := by
    calc (s : ℝ) ^ 2 / z * (coinMixFactor (δ / Real.sqrt z) n - 1)
        ≤ (s : ℝ) ^ 2 / z * (4 * (n : ℝ) * δ ^ 2 / z) ^ 2 :=
          mul_le_mul_of_nonneg_left hg_bound (by positivity)
      _ = x := by dsimp [x]; field_simp [hz_pos.ne']; ring
  have hx0 : 0 ≤ x := by positivity
  have hx_half : x ≤ 1 / 2 := by
    have hx_eq : x = 16 * ((n : ℝ) ^ 2 * s ^ 2 * δ ^ 4 / (z : ℝ) ^ 3) := by dsimp [x]; ring
    linarith
  have hx1 : x ≤ 1 := hx_half.trans (by norm_num)
  have hexp_x : Real.exp x ≤ 1 + x + (3 / 4 : ℝ) * x ^ 2 := by
    have h := Real.exp_le_one_add_add_sq_div_of_le hx1 zero_le_one (by norm_num)
    linarith [show x ^ 2 / (2 * (1 - (1 : ℝ) / 3)) = (3 / 4 : ℝ) * x ^ 2 by ring]
  have hxsq : x ^ 2 ≤ x := by nlinarith
  have hexp_lin : Real.exp x - 1 ≤ 2 * x := by linarith
  have h2x : 2 * x = 32 * (n : ℝ) ^ 2 * s ^ 2 * δ ^ 4 / (z : ℝ) ^ 3 := by dsimp [x]; ring
  linarith [h_l2, Real.exp_le_exp.mpr harg, hexp_lin, h2x]

/-- **Pinsker total-variation bound for the coin model**:
under the hypotheses of `chiSqDiv_coinAltLaw_coinNullLaw_le`,
`probTvDist (coinNullLaw z n) (coinAltLaw z s n δ hδ0 hδ1) ≤ 4 n s δ² / z^(3/2)`. -/
theorem probTvDist_coinNullLaw_coinAltLaw_le {z s : ℕ} (hz : 1 ≤ z) (hs : s ≤ z) (n : ℕ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (hsmall : 4 * (n : ℝ) * δ ^ 2 / z ≤ 1)
    (hquad : (n : ℝ) ^ 2 * s ^ 2 * δ ^ 4 / (z : ℝ) ^ 3 ≤ 1 / 32) :
    probTvDist (coinNullLaw z n) (coinAltLaw z s n δ hδ0 hδ1) ≤
      4 * (n : ℝ) * s * δ ^ 2 / (z : ℝ) ^ (3 / 2 : ℝ) := by
  have : IsProbabilityMeasure (coinNullLaw z n) := isProbabilityMeasure_coinNullLaw hz n
  have : IsProbabilityMeasure (coinAltLaw z s n δ hδ0 hδ1) :=
    isProbabilityMeasure_coinAltLaw hz hs n hδ0 hδ1
  have hz_pos : (0 : ℝ) < z := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hχ := chiSqDiv_coinAltLaw_coinNullLaw_le hz hs n hδ0 hδ1 hsmall hquad
  have hkl_le : klDiv (coinAltLaw z s n δ hδ0 hδ1) (coinNullLaw z n) ≤
      ENNReal.ofReal (32 * (n : ℝ) ^ 2 * s ^ 2 * δ ^ 4 / (z : ℝ) ^ 3) :=
    (klDiv_le_chiSqDiv _ _).trans hχ
  have hkl_fin : klDiv (coinAltLaw z s n δ hδ0 hδ1) (coinNullLaw z n) ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl_le
  have hkl_real : (klDiv (coinAltLaw z s n δ hδ0 hδ1) (coinNullLaw z n)).toReal ≤
      32 * (n : ℝ) ^ 2 * s ^ 2 * δ ^ 4 / (z : ℝ) ^ 3 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hkl_le
  have hpin := probTvDist_le_sqrt_half_klDiv hkl_fin
  rw [probTvDist_comm] at hpin
  have hsqrt_le : √((klDiv (coinAltLaw z s n δ hδ0 hδ1) (coinNullLaw z n)).toReal / 2) ≤
      √(16 * (n : ℝ) ^ 2 * s ^ 2 * δ ^ 4 / (z : ℝ) ^ 3) := by
    refine Real.sqrt_le_sqrt ?_
    have hdiv : (32 * (n : ℝ) ^ 2 * s ^ 2 * δ ^ 4 / (z : ℝ) ^ 3) / 2 =
        16 * (n : ℝ) ^ 2 * s ^ 2 * δ ^ 4 / (z : ℝ) ^ 3 := by ring
    linarith
  have hz_rpow : ((z : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (z : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast ((z : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hz_pos.le]
    norm_num
  have hrhs_sq : (4 * (n : ℝ) * s * δ ^ 2 / (z : ℝ) ^ (3 / 2 : ℝ)) ^ 2 =
      16 * (n : ℝ) ^ 2 * s ^ 2 * δ ^ 4 / (z : ℝ) ^ 3 := by
    rw [div_pow, hz_rpow]
    ring
  calc probTvDist (coinNullLaw z n) (coinAltLaw z s n δ hδ0 hδ1)
      ≤ √(16 * (n : ℝ) ^ 2 * s ^ 2 * δ ^ 4 / (z : ℝ) ^ 3) := hpin.trans hsqrt_le
    _ = √((4 * (n : ℝ) * s * δ ^ 2 / (z : ℝ) ^ (3 / 2 : ℝ)) ^ 2) := by rw [hrhs_sq]
    _ = 4 * (n : ℝ) * s * δ ^ 2 / (z : ℝ) ^ (3 / 2 : ℝ) :=
        Real.sqrt_sq (by positivity)

end Bounds

/-! ### Non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity witness at `z = 4`, `s = 1`, `n = 1`, `δ = 1 / 4`: all parameter, growth, and
quadratic hypotheses hold jointly alongside the `χ²` and total-variation bounds. -/
theorem exists_coinModel_bounds_witness :
    ∃ (z s n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2),
      1 ≤ z ∧ s ≤ z ∧ 0 < n ∧ 0 < s ∧ 0 < δ ∧
      4 * (n : ℝ) * δ ^ 2 / z ≤ 1 ∧
      (n : ℝ) ^ 2 * s ^ 2 * δ ^ 4 / (z : ℝ) ^ 3 ≤ 1 / 32 ∧
      IsProbabilityMeasure (coinNullLaw z n) ∧
      IsProbabilityMeasure (coinAltLaw z s n δ hδ0 hδ1) ∧
      chiSqDiv (coinAltLaw z s n δ hδ0 hδ1) (coinNullLaw z n) ≤
        ENNReal.ofReal (32 * (n : ℝ) ^ 2 * s ^ 2 * δ ^ 4 / (z : ℝ) ^ 3) ∧
      probTvDist (coinNullLaw z n) (coinAltLaw z s n δ hδ0 hδ1) ≤
        4 * (n : ℝ) * s * δ ^ 2 / (z : ℝ) ^ (3 / 2 : ℝ) := by
  have hδ0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hδ1 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hz : 1 ≤ 4 := by norm_num
  have hs : 1 ≤ 4 := by norm_num
  have hsmall : 4 * ((1 : ℕ) : ℝ) * (1 / 4) ^ 2 / ((4 : ℕ) : ℝ) ≤ 1 := by norm_num
  have hquad :
      ((1 : ℕ) : ℝ) ^ 2 * ((1 : ℕ) : ℝ) ^ 2 * (1 / 4) ^ 4 / ((4 : ℕ) : ℝ) ^ 3 ≤ 1 / 32 := by
    norm_num
  exact ⟨4, 1, 1, 1 / 4, hδ0, hδ1, hz, hs, by norm_num, by norm_num, by norm_num,
    hsmall, hquad,
    isProbabilityMeasure_coinNullLaw hz 1,
    isProbabilityMeasure_coinAltLaw hz hs 1 hδ0 hδ1,
    chiSqDiv_coinAltLaw_coinNullLaw_le hz hs 1 hδ0 hδ1 hsmall hquad,
    probTvDist_coinNullLaw_coinAltLaw_le hz hs 1 hδ0 hδ1 hsmall hquad⟩

/-- Strict-positivity witness at `z = 4`, `s = 1`, `n = 2`, `δ = 1 / 4`: all hypotheses hold
jointly while `coinAltLaw` and `coinNullLaw` are genuinely distinct (`0 < chiSqDiv` and
`0 < probTvDist`). -/
theorem exists_coinModel_pos_chiSqDiv_witness :
    ∃ (z s n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2),
      1 ≤ z ∧ s ≤ z ∧ 4 * (n : ℝ) * δ ^ 2 / z ≤ 1 ∧
      (n : ℝ) ^ 2 * s ^ 2 * δ ^ 4 / (z : ℝ) ^ 3 ≤ 1 / 32 ∧
      0 < chiSqDiv (coinAltLaw z s n δ hδ0 hδ1) (coinNullLaw z n) ∧
      0 < probTvDist (coinNullLaw z n) (coinAltLaw z s n δ hδ0 hδ1) := by
  have hδ0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hδ1 : (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hz : 1 ≤ 4 := by norm_num
  have hs : 1 ≤ 4 := by norm_num
  have hsmall : 4 * ((2 : ℕ) : ℝ) * (1 / 4) ^ 2 / ((4 : ℕ) : ℝ) ≤ 1 := by norm_num
  have hquad :
      ((2 : ℕ) : ℝ) ^ 2 * ((1 : ℕ) : ℝ) ^ 2 * (1 / 4) ^ 4 / ((4 : ℕ) : ℝ) ^ 3 ≤ 1 / 32 := by
    norm_num
  let P₀ := coinNullLaw 4 2
  let Q := coinAltLaw 4 1 2 (1 / 4) hδ0 hδ1
  have : IsProbabilityMeasure P₀ := isProbabilityMeasure_coinNullLaw hz 2
  have : IsProbabilityMeasure Q := isProbabilityMeasure_coinAltLaw hz hs 2 hδ0 hδ1
  let ω₀ : Fin 2 → Fin 4 × Bool := fun _ ↦ (0, true)
  have hc0 : coinCount ω₀ 0 = 2 := by
    rw [coinCount_def, Finset.filter_true_of_mem (fun _ _ ↦ rfl),
      Finset.card_univ, Fintype.card_fin]
  have hh0 : coinHeads ω₀ 0 = 2 := by
    rw [coinHeads_def, Finset.filter_true_of_mem (fun _ _ ↦ ⟨rfl, rfl⟩),
      Finset.card_univ, Fintype.card_fin]
  have hc_ne {i : Fin 4} (hi : i ≠ 0) : coinCount ω₀ i = 0 := by
    rw [coinCount_def, Finset.filter_false_of_mem (fun _ _ ↦ by simp [ω₀, hi.symm]),
      Finset.card_empty]
  have hh_ne {i : Fin 4} (hi : i ≠ 0) : coinHeads ω₀ i = 0 := by
    rw [coinHeads_def, Finset.filter_false_of_mem (fun _ _ ↦ by simp [ω₀, hi.symm]),
      Finset.card_empty]
  have hratio : Q.real {ω₀} / P₀.real {ω₀} = 17 / 16 := by
    rw [coinAltLaw_real_singleton_div_coinNullLaw hz 1 2 hδ0 hδ1 ω₀,
      ProbabilityTheory.integral_uniformPowersetCardMeasure, smul_eq_mul]
    have hsum : ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard 1,
        (∏ i ∈ S, symCoinFactor (coinHeads ω₀ i) (coinCount ω₀ i) (1 / 4)) =
        ∑ i : Fin 4, symCoinFactor (coinHeads ω₀ i) (coinCount ω₀ i) (1 / 4) :=
      (Finset.sum_bij (fun (i : Fin 4) _ ↦ ({i} : Finset (Fin 4)))
        (fun i _ ↦ by simp)
        (fun _ _ _ _ hij ↦ Finset.singleton_injective hij)
        (fun S hS ↦ by
          obtain ⟨i, hi⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hS).2
          exact ⟨i, Finset.mem_univ _, hi.symm⟩)
        (fun i _ ↦ by simp)).symm
    rw [hsum, Fin.sum_univ_four, hc0, hh0, hc_ne (by decide), hh_ne (by decide),
      hc_ne (by decide), hh_ne (by decide), hc_ne (by decide), hh_ne (by decide)]
    simp only [symCoinFactor_def, coinFactor_true, coinFactor_false]
    norm_num
  have hne_real : P₀.real {ω₀} ≠ Q.real {ω₀} := by
    have hpos := coinNullLaw_real_singleton_pos hz 2 ω₀
    intro heq
    rw [← heq, div_self hpos.ne'] at hratio
    norm_num at hratio
  have hne : Q ≠ P₀ := fun h ↦ hne_real (by rw [h])
  have hχ_pos : 0 < chiSqDiv Q P₀ :=
    pos_iff_ne_zero.mpr (mt chiSqDiv_eq_zero_iff.mp hne)
  have htv_pos : 0 < probTvDist P₀ Q :=
    lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hne_real))
      (abs_measureReal_sub_le_probTvDist P₀ Q (measurableSet_singleton ω₀))
  exact ⟨4, 1, 2, 1 / 4, hδ0, hδ1, hz, hs, hsmall, hquad, hχ_pos, htv_pos⟩

end Witnesses

end Papers.arxiv_2511_03708

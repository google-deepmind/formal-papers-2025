module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoyue Liu, Sheng Liu, Mingyao Qi,
   "Recommend-to-Match with Random Supply Rejections: Formulation, Approximation, and Analysis",
   arXiv:2510.19122 (v3), https://arxiv.org/abs/2510.19122v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19122.Formulation
public import Papers.arxiv_2510_19122.PerformanceBounds
public import Papers.arxiv_2510_19122.HomogeneousSelectors
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Ring

/-!
# Uniform Order-Statistic Expectation and Step 3 Lower Bound

Exact layer-cake and Fubini evaluation of `E[max_{j ∈ T} u_{ij} ξ_{ij}]` for i.i.d. uniform
utilities in `[a_i, b_i]` and independent Bernoulli(`p₀`) acceptances (`Step 3` of Theorem 1 in
Liu, Liu, and Qi, `arXiv:2510.19122v3`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `sum_rankProb_eq_one_sub_pow_hg`: telescoping geometric identity
  `∑ r : Fin θ, p (1 - p)^r = 1 - (1 - p)^θ`.
- `binomial_order_stat_identity`: binomial order-statistic identity for Step 3 of Theorem 1.
- `integral_subsetValE_uniform`: exact expected maximum utility over a fixed `θ`-subset `T`.
- `expected_opt_objE_homo_ge`: Step 3 lower bound on `E[Obj^E(x_star)]` via block allocation.
- `denom_coeff_pos_hg`: positivity of `1 - (1 - (1 - p₀)^(θ + 1)) / ((θ + 1) p₀)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators ProbabilityTheory unitInterval Topology

namespace Papers.arxiv_2510_19122

section UniformOrderStats

variable {D S Ωu Ωξ : Type*}

/-- Telescoping geometric sum `∑ r : Fin θ, p * (1 - p)^r = 1 - (1 - p)^θ`. -/
lemma sum_rankProb_eq_one_sub_pow_hg (p : ℝ) (θ : ℕ) :
    ∑ r : Fin θ, p * (1 - p) ^ r.1 = 1 - (1 - p) ^ θ := by
  have hterm : ∀ r : ℕ, p * (1 - p) ^ r = (1 - p) ^ r - (1 - p) ^ (r + 1) := fun r ↦ by ring
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ p * (1 - p) ^ r)]
  simp_rw [hterm]
  simpa using Finset.sum_range_sub' (fun r ↦ (1 - p) ^ r) θ

/-- Binomial identity used in Step 3 of Theorem 1:
`∑ m ∈ Icc 1 θ, C(θ, m) p^m (1 - p)^(θ - m) (m / (m + 1))` equals
`1 - (1 - (1 - p)^(θ + 1)) / ((θ + 1) p)`. -/
theorem binomial_order_stat_identity (θ : ℕ) {p : ℝ} (hp0 : p ≠ 0) :
    ∑ m ∈ Finset.Icc 1 θ,
        (Nat.choose θ m : ℝ) * p ^ m * (1 - p) ^ (θ - m) * ((m : ℝ) / ((m : ℝ) + 1)) =
      1 - (1 - (1 - p) ^ (θ + 1)) / (((θ : ℝ) + 1) * p) := by
  have hθ1_ne : ((θ : ℝ) + 1) ≠ 0 := by positivity
  have hbinom0 : ∑ m ∈ Finset.range (θ + 1),
      (Nat.choose θ m : ℝ) * p ^ m * (1 - p) ^ (θ - m) = 1 := by
    have h := add_pow p (1 - p) θ
    simp only [add_sub_cancel, one_pow] at h
    calc
      ∑ m ∈ Finset.range (θ + 1), (Nat.choose θ m : ℝ) * p ^ m * (1 - p) ^ (θ - m)
          = ∑ m ∈ Finset.range (θ + 1), p ^ m * (1 - p) ^ (θ - m) * (Nat.choose θ m : ℝ) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 1 := h.symm
  have hbinom1 : ∑ m ∈ Finset.range (θ + 1),
      (Nat.choose θ m : ℝ) * p ^ m * (1 - p) ^ (θ - m) / ((m : ℝ) + 1) =
      (1 - (1 - p) ^ (θ + 1)) / (((θ : ℝ) + 1) * p) := by
    have hterm : ∀ m ∈ Finset.range (θ + 1),
        (Nat.choose θ m : ℝ) * p ^ m * (1 - p) ^ (θ - m) / ((m : ℝ) + 1) =
          (Nat.choose (θ + 1) (m + 1) : ℝ) * p ^ (m + 1) * (1 - p) ^ ((θ + 1) - (m + 1)) /
            (((θ : ℝ) + 1) * p) := by
      intro m _
      have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have hch : ((θ + 1 : ℕ) : ℝ) * (Nat.choose θ m : ℝ) =
          (Nat.choose (θ + 1) (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq θ m
      push_cast at hch
      have hpow : p ^ (m + 1) = p ^ m * p := pow_succ p m
      have hsub : θ + 1 - (m + 1) = θ - m := by omega
      rw [hpow, hsub]
      field_simp [hp0, hθ1_ne, hm1]
      calc
        (Nat.choose θ m : ℝ) * (1 - p) ^ (θ - m) * ((θ : ℝ) + 1)
            = (1 - p) ^ (θ - m) * (((θ : ℝ) + 1) * (Nat.choose θ m : ℝ)) := by ring
        _ = (1 - p) ^ (θ - m) * ((Nat.choose (θ + 1) (m + 1) : ℝ) * ((m : ℝ) + 1)) := by
              rw [hch]
        _ = (1 - p) ^ (θ - m) * ((m : ℝ) + 1) * (Nat.choose (θ + 1) (m + 1) : ℝ) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
    have hshift :
        ∑ m ∈ Finset.range (θ + 1),
          (Nat.choose (θ + 1) (m + 1) : ℝ) * p ^ (m + 1) * (1 - p) ^ ((θ + 1) - (m + 1)) =
        (∑ k ∈ Finset.range (θ + 2),
          (Nat.choose (θ + 1) k : ℝ) * p ^ k * (1 - p) ^ ((θ + 1) - k)) - (1 - p) ^ (θ + 1) := by
      rw [Finset.sum_range_succ' (fun k ↦
        (Nat.choose (θ + 1) k : ℝ) * p ^ k * (1 - p) ^ ((θ + 1) - k)) (θ + 1)]
      simp
    have hadd := add_pow p (1 - p) (θ + 1)
    simp only [add_sub_cancel, one_pow] at hadd
    have hsum_one : ∑ k ∈ Finset.range (θ + 2),
        (Nat.choose (θ + 1) k : ℝ) * p ^ k * (1 - p) ^ ((θ + 1) - k) = 1 := by
      calc
        ∑ k ∈ Finset.range (θ + 2),
            (Nat.choose (θ + 1) k : ℝ) * p ^ k * (1 - p) ^ ((θ + 1) - k)
            = ∑ k ∈ Finset.range (θ + 2),
                p ^ k * (1 - p) ^ ((θ + 1) - k) * (Nat.choose (θ + 1) k : ℝ) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = 1 := hadd.symm
    rw [hshift, hsum_one]
  have heq_sub : ∑ m ∈ Finset.Icc 1 θ,
      (Nat.choose θ m : ℝ) * p ^ m * (1 - p) ^ (θ - m) * ((m : ℝ) / ((m : ℝ) + 1)) =
      (∑ m ∈ Finset.range (θ + 1), (Nat.choose θ m : ℝ) * p ^ m * (1 - p) ^ (θ - m)) -
        ∑ m ∈ Finset.range (θ + 1),
          (Nat.choose θ m : ℝ) * p ^ m * (1 - p) ^ (θ - m) / ((m : ℝ) + 1) := by
    rw [← Finset.sum_sub_distrib]
    have hrange : Finset.range (θ + 1) = insert 0 (Finset.Icc 1 θ) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, zero_add, div_one, sub_self, zero_add]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hm1]
    ring
  rw [heq_sub, hbinom0, hbinom1]

private lemma fold_max_nonneg_hg {α : Type*} (T : Finset α) (f : α → ℝ) :
    0 ≤ T.fold max 0 f := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih

private lemma le_fold_max_of_mem_hg {α : Type*} (T : Finset α) (f : α → ℝ) {a : α}
    (ha : a ∈ T) : f a ≤ T.fold max 0 f := by
  classical
  induction T using Finset.induction with
  | empty => cases ha
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | has
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih has)

private lemma fold_max_le_iff_hg {α : Type*} (T : Finset α) (f : α → ℝ) (c : ℝ) :
    T.fold max 0 f ≤ c ↔ 0 ≤ c ∧ ∀ a ∈ T, f a ≤ c := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha, max_le_iff, ih]
    exact ⟨fun ⟨hfa, hc0, hs⟩ ↦ ⟨hc0, fun b hb ↦ by
      rcases Finset.mem_insert.mp hb with rfl | hbs; exacts [hfa, hs b hbs]⟩,
      fun ⟨hc0, hb⟩ ↦ ⟨hb a (Finset.mem_insert_self a s), hc0,
        fun b hb' ↦ hb b (Finset.mem_insert_of_mem hb')⟩⟩

private lemma fold_max_eq_max_insert_hg {α : Type*} [DecidableEq α] (T : Finset α) (f : α → ℝ)
    (a : α) : (insert a T).fold max 0 f = max (f a) (T.fold max 0 f) := by
  by_cases ha : a ∈ T
  · rw [Finset.insert_eq_of_mem ha]
    exact (max_eq_right (le_fold_max_of_mem_hg T f ha)).symm
  · exact Finset.fold_insert ha

private lemma measurable_fold_max_hg {α Ω : Type*} [MeasurableSpace Ω] (T : Finset α)
    (f : α → Ω → ℝ) (hf : ∀ a ∈ T, Measurable (f a)) :
    Measurable (fun ω ↦ T.fold max 0 (fun a ↦ f a ω)) := by
  classical
  induction T using Finset.induction with
  | empty => simp [measurable_const]
  | insert a s ha ih =>
    simp_rw [fold_max_eq_max_insert_hg]
    exact (hf a (Finset.mem_insert_self a s)).max
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

/-- Exact expected maximum utility over a fixed `θ`-subset `T` for i.i.d. uniform utilities in
`[a_i, b_i]` (`0 ≤ a_i < b_i`) and independent Bernoulli(`p₀`) acceptances (`p₀ > 0`):
`E[subsetValE] = a_i (1 - (1 - p₀)^θ) + (b_i - a_i) (1 - (1 - (1 - p₀)^(θ + 1)) / ((θ + 1) p₀))`. -/
theorem integral_subsetValE_uniform [MeasurableSpace Ωu] [MeasurableSpace Ωξ]
    {μu : Measure Ωu} [IsProbabilityMeasure μu] {μξ : Measure Ωξ} [IsProbabilityMeasure μξ]
    {u : Ωu → D → S → ℝ} {ξ : D → S → Ωξ → ℝ} {p₀ : unitInterval} (hp₀ : 0 < (p₀ : ℝ))
    {ai bi : ℝ} (hai : 0 ≤ ai) (hab : ai < bi) {i : D} {θ : ℕ} (T : Finset S)
    (hT_card : T.card = θ)
    (hLaw_u : ∀ j ∈ T, HasLaw (fun ωu ↦ u ωu i j) (TauCeti.Probability.uniformMeasure ai bi) μu)
    (hIndep_u : iIndepFun (fun (j : T) (ωu : Ωu) ↦ u ωu i j.1) μu)
    (hLaw_ξ : ∀ j ∈ T, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μξ)
    (hIndep_ξ : iIndepFun (fun (j : T) (ωξ : Ωξ) ↦ ξ i j.1 ωξ) μξ) :
    ∫ ωu, subsetValE (u ωu) ξ μξ T i ∂μu =
      ai * (1 - (1 - (p₀ : ℝ)) ^ θ) +
        (bi - ai) * (1 - (1 - (1 - (p₀ : ℝ)) ^ (θ + 1)) / (((θ : ℝ) + 1) * (p₀ : ℝ))) := by
  classical
  let U : T → Ωu → ℝ := fun j ↦ (hLaw_u j.1 j.2).aemeasurable.mk _
  let Ξ : T → Ωξ → ℝ := fun j ↦ (hLaw_ξ j.1 j.2).aemeasurable.mk _
  have hU_meas : ∀ j : T, Measurable (U j) := fun j ↦ (hLaw_u j.1 j.2).aemeasurable.measurable_mk
  have hΞ_meas : ∀ j : T, Measurable (Ξ j) := fun j ↦ (hLaw_ξ j.1 j.2).aemeasurable.measurable_mk
  have hU_ae : ∀ j : T, (fun ωu ↦ u ωu i j.1) =ᵐ[μu] U j := fun j ↦
    (hLaw_u j.1 j.2).aemeasurable.ae_eq_mk
  have hΞ_ae : ∀ j : T, ξ i j.1 =ᵐ[μξ] Ξ j := fun j ↦ (hLaw_ξ j.1 j.2).aemeasurable.ae_eq_mk
  have hLaw_U : ∀ j : T, HasLaw (U j) (TauCeti.Probability.uniformMeasure ai bi) μu := fun j ↦
    (hLaw_u j.1 j.2).congr (hU_ae j).symm
  have hLaw_Ξ : ∀ j : T, HasLaw (Ξ j) Ber((1 : ℝ), 0, p₀) μξ := fun j ↦
    (hLaw_ξ j.1 j.2).congr (hΞ_ae j).symm
  have hIndep_U : iIndepFun U μu := (iIndepFun_congr hU_ae).mp hIndep_u
  have hIndep_Ξ : iIndepFun Ξ μξ := (iIndepFun_congr hΞ_ae).mp hIndep_ξ
  let M : Ωu × Ωξ → ℝ := fun p ↦ T.attach.fold max 0 (fun j ↦ U j p.1 * Ξ j p.2)
  have hM_meas : Measurable M := measurable_fold_max_hg T.attach
    (fun j (p : Ωu × Ωξ) ↦ U j p.1 * Ξ j p.2) fun j _ ↦
      ((hU_meas j).comp measurable_fst).mul ((hΞ_meas j).comp measurable_snd)
  let P : Measure (Ωu × Ωξ) := μu.prod μξ
  have hM_nn : 0 ≤ M := fun p ↦ fold_max_nonneg_hg T.attach _
  have hM_bdd : M ≤ᵐ[P] fun _ ↦ bi := by
    have hall_u : ∀ᵐ ωu ∂μu, ∀ j : T, U j ωu ∈ Set.Ioc ai bi := by
      rw [ae_all_iff]
      exact fun j ↦ ae_mem_Ioc_of_hasLaw_uniformMeasure (hLaw_U j)
    have hall_ξ : ∀ᵐ ωξ ∂μξ, ∀ j : T, Ξ j ωξ = 0 ∨ Ξ j ωξ = 1 := by
      rw [ae_all_iff]
      exact fun j ↦ ae_zero_or_one_of_hasLaw_bernoulli (hLaw_Ξ j)
    have hae_u : ∀ᵐ p : Ωu × Ωξ ∂P, ∀ j : T, U j p.1 ∈ Set.Ioc ai bi :=
      Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually hall_u
    have hae_ξ : ∀ᵐ p : Ωu × Ωξ ∂P, ∀ j : T, Ξ j p.2 = 0 ∨ Ξ j p.2 = 1 :=
      Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually hall_ξ
    filter_upwards [hae_u, hae_ξ] with p hpu hpξ
    rw [fold_max_le_iff_hg]
    refine ⟨hai.trans hab.le, fun j _ ↦ ?_⟩
    rcases hpξ j with h0 | h1
    · simp [h0, hai.trans hab.le]
    · simp only [h1, mul_one]
      exact (hpu j).2
  have hM_int : Integrable M P := by
    refine Integrable.of_bound hM_meas.aestronglyMeasurable bi ?_
    filter_upwards [hM_bdd] with p hp
    rw [Real.norm_of_nonneg (hM_nn p)]
    exact hp
  have hsub_eq_M : ∫ ωu, subsetValE (u ωu) ξ μξ T i ∂μu = ∫ p, M p ∂P := by
    have hae_u : ∀ᵐ ωu ∂μu, ∀ j : T, u ωu i j.1 = U j ωu := by
      rw [ae_all_iff]
      exact hU_ae
    have hae_int : (fun ωu ↦ subsetValE (u ωu) ξ μξ T i) =ᵐ[μu]
        fun ωu ↦ ∫ ωξ, M (ωu, ωξ) ∂μξ := by
      filter_upwards [hae_u] with ωu hωu
      have hall_ξ : ∀ᵐ ωξ ∂μξ, ∀ j : T, ξ i j.1 ωξ = Ξ j ωξ := by
        rw [ae_all_iff]
        exact hΞ_ae
      rw [subsetValE_def]
      refine integral_congr_ae ?_
      filter_upwards [hall_ξ] with ωξ hωξ
      refine le_antisymm ?_ ?_
      · rw [subsetMaxUtil_le_iff]
        refine ⟨hM_nn (ωu, ωξ), fun j hj ↦ ?_⟩
        have heq : u ωu i j * ξ i j ωξ = U ⟨j, hj⟩ ωu * Ξ ⟨j, hj⟩ ωξ := by
          rw [hωu ⟨j, hj⟩, hωξ ⟨j, hj⟩]
        rw [heq]
        exact le_fold_max_of_mem_hg T.attach (fun k ↦ U k ωu * Ξ k ωξ) (Finset.mem_attach T ⟨j, hj⟩)
      · rw [fold_max_le_iff_hg]
        refine ⟨subsetMaxUtil_nonneg _ _ _ _ _, fun j _ ↦ ?_⟩
        have heq : U j ωu * Ξ j ωξ = u ωu i j.1 * ξ i j.1 ωξ := by
          rw [hωu j, hωξ j]
        rw [heq]
        exact le_subsetMaxUtil_of_mem (u ωu) ξ j.2 i ωξ
    rw [integral_congr_ae hae_int, ← integral_prod M hM_int]
  rw [hsub_eq_M, hM_int.integral_eq_integral_Ioc_meas_le (Eventually.of_forall hM_nn) hM_bdd]
  have hmeas_lt_eq :
      (fun t : ℝ ↦ P.real {p : Ωu × Ωξ | t ≤ M p}) =ᵐ[volume.restrict (Set.Ioc 0 bi)]
        fun t : ℝ ↦ 1 - (1 - (p₀ : ℝ) + (p₀ : ℝ) *
          cdf (TauCeti.Probability.uniformMeasure ai bi) t) ^ θ := by
    have hae_lt := meas_le_ae_eq_meas_lt P (volume.restrict (Set.Ioc (0 : ℝ) bi)) M
    have hev_pos : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) bi)), (0 : ℝ) < t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact ht.1
    filter_upwards [hae_lt, hev_pos] with t ht_meas ht_pos
    have hreal_lt : P.real {p | t ≤ M p} = 1 - P.real {p | M p ≤ t} := by
      rw [measureReal_def, ht_meas, ← measureReal_def]
      have hcompl : {p : Ωu × Ωξ | t < M p} = {p : Ωu × Ωξ | M p ≤ t}ᶜ := by
        ext p; simp [not_le]
      rw [hcompl, measureReal_compl (measurableSet_le hM_meas measurable_const),
        probReal_univ]
    rw [hreal_lt]
    congr 1
    let c : ℝ := cdf (TauCeti.Probability.uniformMeasure ai bi) t
    have hc_nn : 0 ≤ c := cdf_nonneg _ t
    have hc_le : c ≤ 1 := cdf_le_one _ t
    let g : Ωξ → ℝ := fun ωξ ↦ ∏ j : T, (1 + (c - 1) * Ξ j ωξ)
    have hg_meas : Measurable g :=
      Finset.measurable_prod Finset.univ fun j _ ↦
        measurable_const.add (measurable_const.mul (hΞ_meas j))
    have hall_ξ : ∀ᵐ ωξ ∂μξ, ∀ j : T, Ξ j ωξ = 0 ∨ Ξ j ωξ = 1 := by
      rw [ae_all_iff]
      exact fun j ↦ ae_zero_or_one_of_hasLaw_bernoulli (hLaw_Ξ j)
    have hg_ae : ∀ᵐ ωξ ∂μξ,
        μu {ωu | M (ωu, ωξ) ≤ t} = ENNReal.ofReal (g ωξ) := by
      filter_upwards [hall_ξ] with ωξ hωξ
      let T₁ : Finset T := Finset.univ.filter (fun j : T ↦ Ξ j ωξ = 1)
      have hset_eq : {ωu : Ωu | M (ωu, ωξ) ≤ t} = ⋂ j ∈ T₁, U j ⁻¹' Set.Iic t := by
        ext ωu
        simp only [M, fold_max_le_iff_hg, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
          Set.mem_Iic, T₁, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨_, h⟩ j hj1 ↦ ?_, fun h ↦ ⟨ht_pos.le, fun j _ ↦ ?_⟩⟩
        · simpa [hj1] using h j (Finset.mem_attach T j)
        · rcases hωξ j with h0 | h1
          · simp [h0, ht_pos.le]
          · simpa [h1] using h j h1
      rw [hset_eq, hIndep_U.measure_inter_preimage_eq_mul T₁ (fun _ _ ↦ measurableSet_Iic)]
      have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure ai bi) :=
        TauCeti.Probability.isProbabilityMeasure_uniformMeasure hab
      have hfac : ∀ j : T, μu (U j ⁻¹' Set.Iic t) = ENNReal.ofReal c := fun j ↦ by
        rw [← Measure.map_apply (hU_meas j) measurableSet_Iic, (hLaw_U j).map_eq, ofReal_cdf]
      rw [Finset.prod_congr rfl fun j _ ↦ hfac j, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ ↦ hc_nn)]
      congr 1
      have hprod_eq : ∏ _j ∈ T₁, c = ∏ j : T, (1 + (c - 1) * Ξ j ωξ) := by
        have hsplit := (Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset T)
          (fun j ↦ Ξ j ωξ = 1) (fun j ↦ 1 + (c - 1) * Ξ j ωξ)).symm
        rw [hsplit]
        have h1 : ∏ j ∈ T₁, (1 + (c - 1) * Ξ j ωξ) = ∏ _j ∈ T₁, c :=
          Finset.prod_congr rfl fun j hj ↦ by
            have h1j : Ξ j ωξ = 1 := (Finset.mem_filter.mp hj).2
            simp [h1j]
        have h0 : ∏ j ∈ Finset.univ.filter (fun j : T ↦ ¬Ξ j ωξ = 1),
            (1 + (c - 1) * Ξ j ωξ) = 1 :=
          Finset.prod_eq_one fun j hj ↦ by
            have h0j : Ξ j ωξ = 0 := (hωξ j).resolve_right (Finset.mem_filter.mp hj).2
            simp [h0j]
        rw [h1, h0, mul_one]
      exact hprod_eq
    have hg_nn : 0 ≤ᵐ[μξ] g := by
      filter_upwards [hall_ξ] with ωξ hωξ
      refine Finset.prod_nonneg fun j _ ↦ ?_
      rcases hωξ j with h0 | h1
      · simp [h0]
      · simp [h1, hc_nn]
    have hg_bdd : ∀ᵐ ωξ ∂μξ, ‖g ωξ‖ ≤ 1 := by
      filter_upwards [hall_ξ] with ωξ hωξ
      have h01 : 0 ≤ g ωξ ∧ g ωξ ≤ 1 := by
        dsimp only [g]
        refine Finset.univ.prod_induction (fun j ↦ 1 + (c - 1) * Ξ j ωξ)
          (fun x ↦ 0 ≤ x ∧ x ≤ 1)
          (fun _ _ ha hb ↦ ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩)
          ⟨zero_le_one, le_rfl⟩ fun j _ ↦ ?_
        rcases hωξ j with h0 | h1
        · simp [h0]
        · simp [h1, hc_nn, hc_le]
      rw [Real.norm_of_nonneg h01.1]
      exact h01.2
    have hg_int : Integrable g μξ := Integrable.of_bound hg_meas.aestronglyMeasurable 1 hg_bdd
    have hP_eq : P {p : Ωu × Ωξ | M p ≤ t} = ENNReal.ofReal (∫ ωξ, g ωξ ∂μξ) := by
      have hmeas_set : MeasurableSet {p : Ωu × Ωξ | M p ≤ t} :=
        measurableSet_le hM_meas measurable_const
      have hg_ae' : ∀ᵐ ωξ ∂μξ,
          μu ((fun x ↦ (x, ωξ)) ⁻¹' {p | M p ≤ t}) = ENNReal.ofReal (g ωξ) := by
        filter_upwards [hg_ae] with ωξ hωξ
        exact hωξ
      rw [Measure.prod_apply_symm hmeas_set, lintegral_congr_ae hg_ae',
        ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]
    have hint_g_nn : 0 ≤ ∫ ωξ, g ωξ ∂μξ := integral_nonneg_of_ae hg_nn
    have hP_real : P.real {p : Ωu × Ωξ | M p ≤ t} = ∫ ωξ, g ωξ ∂μξ := by
      rw [measureReal_def, hP_eq, ENNReal.toReal_ofReal hint_g_nn]
    rw [hP_real]
    have hprod_indep := hIndep_Ξ.integral_fun_prod_comp (f := fun _ x ↦ 1 + (c - 1) * x)
      (fun j ↦ (hΞ_meas j).aemeasurable)
      (fun _ ↦ (continuous_const.add (continuous_const.mul continuous_id)).aestronglyMeasurable)
    have heach : ∀ j : T, ∫ ωξ, (1 + (c - 1) * Ξ j ωξ) ∂μξ =
        1 - (p₀ : ℝ) + (p₀ : ℝ) * c := fun j ↦ by
      have hInt_Ξ : Integrable (Ξ j) μξ := integrable_bernoulli_var (hLaw_Ξ j)
      rw [integral_add (integrable_const 1) (hInt_Ξ.const_mul (c - 1)), integral_const,
        integral_const_mul, TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hLaw_Ξ j),
        probReal_univ, smul_eq_mul, mul_one]
      ring
    calc
      ∫ ωξ, g ωξ ∂μξ = ∏ j : T, ∫ ωξ, (1 + (c - 1) * Ξ j ωξ) ∂μξ := hprod_indep
      _ = ∏ _j : T, (1 - (p₀ : ℝ) + (p₀ : ℝ) * c) := Finset.prod_congr rfl fun j _ ↦ heach j
      _ = (1 - (p₀ : ℝ) + (p₀ : ℝ) * c) ^ θ := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hT_card]
  rw [setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp hmeas_lt_eq),
    ← intervalIntegral.integral_of_le (hai.trans hab.le)]
  have hcdf_intble_full : IntervalIntegrable (fun t : ℝ ↦ 1 - (1 - (p₀ : ℝ) + (p₀ : ℝ) *
      cdf (TauCeti.Probability.uniformMeasure ai bi) t) ^ θ) volume 0 bi := by
    have hc0 : ∀ t, 0 ≤ cdf (TauCeti.Probability.uniformMeasure ai bi) t := cdf_nonneg _
    have hc1 : ∀ t, cdf (TauCeti.Probability.uniformMeasure ai bi) t ≤ 1 := cdf_le_one _
    have hmeas_cdf : Measurable (fun t ↦ 1 - (1 - (p₀ : ℝ) + (p₀ : ℝ) *
        cdf (TauCeti.Probability.uniformMeasure ai bi) t) ^ θ) := by
      have hmon : Monotone (fun t ↦ (cdf (TauCeti.Probability.uniformMeasure ai bi) t : ℝ)) :=
        monotone_cdf _
      exact measurable_const.sub ((measurable_const.add
        (measurable_const.mul hmon.measurable)).pow_const θ)
    refine intervalIntegrable_iff_integrableOn_Ioc_of_le (hai.trans hab.le) |>.mpr ?_
    refine IntegrableOn.of_bound (measure_Ioc_lt_top) hmeas_cdf.aestronglyMeasurable 2 ?_
    filter_upwards with t
    have h01 : 0 ≤ (1 - (p₀ : ℝ) + (p₀ : ℝ) *
        cdf (TauCeti.Probability.uniformMeasure ai bi) t) ∧
        (1 - (p₀ : ℝ) + (p₀ : ℝ) *
          cdf (TauCeti.Probability.uniformMeasure ai bi) t) ≤ 1 := by
      constructor
      · exact add_nonneg (sub_nonneg.mpr p₀.2.2) (mul_nonneg p₀.2.1 (hc0 t))
      · nlinarith [hc1 t, p₀.2.1]
    have hpow : 0 ≤ (1 - (p₀ : ℝ) + (p₀ : ℝ) *
        cdf (TauCeti.Probability.uniformMeasure ai bi) t) ^ θ ∧
        (1 - (p₀ : ℝ) + (p₀ : ℝ) *
          cdf (TauCeti.Probability.uniformMeasure ai bi) t) ^ θ ≤ 1 :=
      ⟨pow_nonneg h01.1 θ, pow_le_one₀ h01.1 h01.2⟩
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hcdf_intble_full.mono_set
      (Set.uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hai, hab.le⟩))))
    (hcdf_intble_full.mono_set
      (Set.uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hai, hab.le⟩))))
  rw [← hsplit]
  have hint_left :
      ∫ t in (0 : ℝ)..ai, (1 - (1 - (p₀ : ℝ) + (p₀ : ℝ) *
          cdf (TauCeti.Probability.uniformMeasure ai bi) t) ^ θ) =
        ai * (1 - (1 - (p₀ : ℝ)) ^ θ) := by
    have hcongr : Set.EqOn
        (fun t ↦ 1 - (1 - (p₀ : ℝ) + (p₀ : ℝ) *
          cdf (TauCeti.Probability.uniformMeasure ai bi) t) ^ θ)
        (fun _ ↦ 1 - (1 - (p₀ : ℝ)) ^ θ) (Set.uIcc 0 ai) := fun t ht ↦ by
      rw [Set.uIcc_of_le hai] at ht
      dsimp only
      simp only [TauCeti.Probability.cdf_uniformMeasure hab t, ht.2, ↓reduceIte, mul_zero,
        add_zero]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
  have hint_right :
      ∫ t in ai..bi, (1 - (1 - (p₀ : ℝ) + (p₀ : ℝ) *
          cdf (TauCeti.Probability.uniformMeasure ai bi) t) ^ θ) =
        (bi - ai) * (1 - (1 - (1 - (p₀ : ℝ)) ^ (θ + 1)) / (((θ : ℝ) + 1) * (p₀ : ℝ))) := by
    let phi : ℝ → ℝ := fun t ↦ 1 - (p₀ : ℝ) + (p₀ : ℝ) * ((t - ai) / (bi - ai))
    have hcongr : ∀ᵐ t ∂volume, t ∈ Set.uIoc ai bi →
        1 - (1 - (p₀ : ℝ) + (p₀ : ℝ) *
          cdf (TauCeti.Probability.uniformMeasure ai bi) t) ^ θ =
        1 - (phi t) ^ θ := by
      have hne_b : ∀ᵐ t ∂volume, t ≠ bi := ae_iff.mpr (by simp)
      filter_upwards [hne_b] with t hne ht
      rw [Set.uIoc_of_le hab.le] at ht
      have hnot_le_a : ¬t ≤ ai := not_le.mpr ht.1
      have hnot_le_b : ¬bi ≤ t := not_le.mpr (lt_of_le_of_ne ht.2 hne)
      simp only [TauCeti.Probability.cdf_uniformMeasure hab t, hnot_le_a, hnot_le_b, ↓reduceIte]
      rfl
    rw [intervalIntegral.integral_congr_ae hcongr]
    let C : ℝ := (bi - ai) / (((θ : ℝ) + 1) * (p₀ : ℝ))
    let F : ℝ → ℝ := fun t ↦ t - C * (phi t) ^ (θ + 1)
    have hderiv : ∀ t ∈ Set.uIcc ai bi, HasDerivAt F (1 - (phi t) ^ θ) t := fun t _ ↦ by
      have hphi_deriv : HasDerivAt phi ((p₀ : ℝ) / (bi - ai)) t := by
        have hlin : HasDerivAt (fun x : ℝ ↦ (x - ai) / (bi - ai)) ((bi - ai)⁻¹) t := by
          simpa using ((hasDerivAt_id' t).sub_const ai).div_const (bi - ai)
        have hmul := hlin.const_mul (p₀ : ℝ)
        simpa [phi, div_eq_mul_inv] using hmul.const_add (1 - (p₀ : ℝ))
      have hpow_deriv := hphi_deriv.pow (θ + 1)
      have hsub : HasDerivAt F (1 - C * ((↑(θ + 1) : ℝ) * (phi t) ^ θ *
          ((p₀ : ℝ) / (bi - ai)))) t := by
        refine ((hasDerivAt_id' t).sub (hpow_deriv.const_mul C)).congr_of_eventuallyEq ?_
        filter_upwards with x
        simp [F]
      have hcoeff : 1 - C * ((↑(θ + 1) : ℝ) * (phi t) ^ θ * ((p₀ : ℝ) / (bi - ai))) =
          1 - (phi t) ^ θ := by
        have hba_ne : bi - ai ≠ 0 := (sub_pos.mpr hab).ne'
        have hθ1_ne : (θ : ℝ) + 1 ≠ 0 := by positivity
        dsimp [C]
        field_simp [hba_ne, hp₀.ne', hθ1_ne]
        push_cast
        ring
      exact hcoeff ▸ hsub
    have hint_phi : IntervalIntegrable (fun t ↦ 1 - (phi t) ^ θ) volume ai bi :=
      (Continuous.intervalIntegrable (continuous_const.sub
        ((continuous_const.add (continuous_const.mul
          ((continuous_id.sub continuous_const).div_const _))).pow θ)) ai bi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_phi]
    have hphi_a : phi ai = 1 - (p₀ : ℝ) := by simp [phi]
    have hphi_b : phi bi = 1 := by
      have hba_ne : bi - ai ≠ 0 := (sub_pos.mpr hab).ne'
      simp [phi, hba_ne]
    simp only [F, hphi_a, hphi_b, one_pow]
    have hba_ne : bi - ai ≠ 0 := (sub_pos.mpr hab).ne'
    have hθ1_ne : (θ : ℝ) + 1 ≠ 0 := by positivity
    dsimp [C]
    field_simp [hp₀.ne', hθ1_ne]
    ring
  rw [hint_left, hint_right]

/-- Step 3 lower bound on `E[Obj^E(x_star)]` via block allocation when `|S| = θ * |D|`. -/
lemma expected_opt_objE_homo_ge [Fintype D] [Fintype S] [MeasurableSpace Ωu]
    [MeasurableSpace Ωξ] {μu : Measure Ωu} [IsProbabilityMeasure μu] {μξ : Measure Ωξ}
    [IsProbabilityMeasure μξ] {θ : ℕ} (hS : Fintype.card S = θ * Fintype.card D)
    {p₀ : unitInterval} (hp₀ : 0 < (p₀ : ℝ)) {a b : D → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hab : ∀ i, a i < b i) {u : Ωu → D → S → ℝ}
    (hLaw_u : ∀ i j, HasLaw (fun ωu ↦ u ωu i j) (TauCeti.Probability.uniformMeasure (a i) (b i)) μu)
    (hIndep_u : ∀ i, iIndepFun (fun j ωu ↦ u ωu i j) μu)
    {ξ : D → S → Ωξ → ℝ} (hLaw_ξ : ∀ i j, HasLaw (ξ i j) Ber((1 : ℝ), 0, p₀) μξ)
    (hIndep_ξ : ∀ i, iIndepFun (fun j ωξ ↦ ξ i j ωξ) μξ)
    {x_star : Ωu → D → S → ℝ} (hx_star : ∀ ωu, IsOptimalSP θ (u ωu) ξ μξ (x_star ωu))
    (hx_star_int : Integrable (fun ωu ↦ objE (u ωu) ξ μξ (x_star ωu)) μu) :
    (1 - (1 - (p₀ : ℝ)) ^ θ) * ∑ i : D, a i +
        (((θ : ℝ) - (1 - (1 - (p₀ : ℝ)) ^ θ) / (p₀ : ℝ) + (1 - (1 - (p₀ : ℝ)) ^ θ)) /
          ((θ : ℝ) + 1)) * ∑ i : D, (b i - a i) ≤
      ∫ ωu, objE (u ωu) ξ μξ (x_star ωu) ∂μu := by
  classical
  let eD : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let eS : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let x_blk : D → S → ℝ := fun i j ↦
    if (eD i).1 * θ ≤ (eS j).1 ∧ (eS j).1 < ((eD i).1 + 1) * θ then 1 else 0
  have hcard_act : ∀ i : D, (activeSupSet x_blk i).card = θ := fun i ↦ by
    have hlt_S : ∀ r : Fin θ, (eD i).1 * θ + r.1 < Fintype.card S := fun r ↦ by
      have h1 : (eD i).1 * θ + r.1 < (eD i).1 * θ + θ := Nat.add_lt_add_left r.isLt _
      have h2 : (eD i).1 * θ + θ = ((eD i).1 + 1) * θ := by ring
      have h3 : ((eD i).1 + 1) * θ ≤ Fintype.card D * θ := Nat.mul_le_mul_right θ (eD i).isLt
      have h4 : Fintype.card D * θ = Fintype.card S := by linarith
      exact h1.trans_le (h2 ▸ h3.trans_eq h4)
    have heq : (activeSupSet x_blk i).card = Fintype.card (Fin θ) :=
      Finset.card_bij
        (fun j hj ↦ ⟨(eS j).1 - (eD i).1 * θ, by
          have hxj : x_blk i j = 1 := mem_activeSupSet_iff.mp hj
          dsimp only [x_blk] at hxj
          split_ifs at hxj with h
          · have hlt : (eS j).1 < (eD i).1 * θ + θ := by linarith [h.2]
            omega
          · norm_num at hxj⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have hx1 : x_blk i j₁ = 1 := mem_activeSupSet_iff.mp hj₁
          have hx2 : x_blk i j₂ = 1 := mem_activeSupSet_iff.mp hj₂
          dsimp only [x_blk] at hx1 hx2
          split_ifs at hx1 with h1 <;> [skip; norm_num at hx1]
          split_ifs at hx2 with h2 <;> [skip; norm_num at hx2]
          exact eS.injective (Fin.ext (by have := Fin.mk.inj h; omega)))
        (fun r _ ↦ ⟨eS.symm ⟨(eD i).1 * θ + r.1, hlt_S r⟩,
          mem_activeSupSet_iff.mpr (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (by
            have hr2 : (eD i).1 * θ + r.1 < ((eD i).1 + 1) * θ := by nlinarith [r.isLt]
            simp [hr2]))),
          by ext; simp⟩)
    simpa using heq
  have hx_feas : IsFeasibleRec θ x_blk := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · dsimp only [x_blk]; split_ifs <;> simp
    · have hsum_ind : ∑ j : S, x_blk i j = ((activeSupSet x_blk i).card : ℝ) := by
        have heq : ∑ j : S, x_blk i j = ∑ j : S, if x_blk i j = 1 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by
            dsimp only [x_blk]
            by_cases h : (eD i).1 * θ ≤ (eS j).1 ∧ (eS j).1 < ((eD i).1 + 1) * θ <;> simp [h]
        rw [heq, Finset.sum_boole]
        congr 1
      rw [hsum_ind, hcard_act i]
    · by_cases hex : ∃ i₀ : D, (eD i₀).1 * θ ≤ (eS j).1 ∧ (eS j).1 < ((eD i₀).1 + 1) * θ
      · obtain ⟨i₀, hi₀⟩ := hex
        rw [Finset.sum_eq_single i₀]
        · exact le_of_eq (ite_eq_left_iff.mpr fun h ↦ False.elim (h hi₀))
        · intro i _ hne
          refine ite_eq_right_iff.mpr fun hi ↦ False.elim (hne (eD.injective (Fin.ext ?_)))
          by_contra hne_val
          rcases Nat.lt_or_gt_of_ne hne_val with hlt | hgt
          · have hle : ((eD i).1 + 1) * θ ≤ (eD i₀).1 * θ := Nat.mul_le_mul_right θ hlt
            omega
          · have hle : ((eD i₀).1 + 1) * θ ≤ (eD i).1 * θ := Nat.mul_le_mul_right θ hgt
            omega
        · intro hi; exact False.elim (hi (Finset.mem_univ i₀))
      · push Not at hex
        have h0 : ∀ i : D, x_blk i j = 0 := fun i ↦
          ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt.mpr (hex i h.1))
        simp [h0]
  have hu_bnd : ∀ i j, ∀ᵐ ωu ∂μu, 0 ≤ u ωu i j ∧ u ωu i j ≤ b i := fun i j ↦ by
    filter_upwards [ae_mem_Ioc_of_hasLaw_uniformMeasure (hLaw_u i j)] with ωu hωu
    exact ⟨(ha i).trans hωu.1.le, hωu.2⟩
  have hblk_int : Integrable (fun ωu ↦ objE (u ωu) ξ μξ x_blk) μu :=
    integrable_objE_of_bdd hu_bnd hLaw_ξ
      (aemeasurable_objE_const (fun i j ↦ (hLaw_u i j).aemeasurable)
        (fun i j ↦ (hu_bnd i j).mono fun _ h ↦ h.1) hLaw_ξ hIndep_ξ x_blk)
  have hrow_int : ∀ i : D, Integrable (fun ωu ↦ valE (u ωu) ξ μξ x_blk i) μu := fun i ↦ by
    have hm : AEMeasurable (fun ωu ↦ valE (u ωu) ξ μξ x_blk i) μu := by
      simpa only [valE_eq_subsetValE] using
        aemeasurable_subsetValE (fun k j ↦ (hLaw_u k j).aemeasurable)
          (fun k j ↦ (hu_bnd k j).mono fun _ h ↦ h.1) hLaw_ξ hIndep_ξ (activeSupSet x_blk i) i
    refine Integrable.of_bound hm.aestronglyMeasurable (max (b i) 0) ?_
    have hall : ∀ᵐ ωu ∂μu, ∀ j : S, 0 ≤ u ωu i j ∧ u ωu i j ≤ b i := by
      rw [ae_all_iff]; exact fun j ↦ hu_bnd i j
    filter_upwards [hall] with ωu hωu
    rw [valE_def, Real.norm_of_nonneg (integral_nonneg fun _ ↦ by
      rw [demandMaxUtil_def]; exact subsetMaxUtil_nonneg _ _ _ _ _)]
    have hae_ξ : ∀ᵐ ωξ ∂μξ, demandMaxUtil (u ωu) ξ x_blk i ωξ ≤ max (b i) 0 := by
      have hξ := (ae_ball_iff (activeSupSet x_blk i).countable_toSet).mpr
        fun j _ ↦ ae_zero_or_one_of_hasLaw_bernoulli (hLaw_ξ i j)
      filter_upwards [hξ] with ωξ hωξ
      rw [demandMaxUtil_def, subsetMaxUtil_le_iff]
      refine ⟨le_max_right _ _, fun j hj ↦ ?_⟩
      rcases hωξ j hj with h0 | h1
      · simp [h0]
      · simp only [h1, mul_one]; exact (hωu j).2.trans (le_max_left _ _)
    simpa [valE_def, demandMaxUtil_def] using integral_mono_ae
      (integrable_subsetMaxUtil (p := fun _ _ ↦ p₀) (hLaw_ξ i) (activeSupSet x_blk i))
      (integrable_const (max (b i) 0)) hae_ξ
  have hblk_eq : ∫ ωu, objE (u ωu) ξ μξ x_blk ∂μu =
      (1 - (1 - (p₀ : ℝ)) ^ θ) * ∑ i : D, a i +
        (((θ : ℝ) - (1 - (1 - (p₀ : ℝ)) ^ θ) / (p₀ : ℝ) + (1 - (1 - (p₀ : ℝ)) ^ θ)) /
          ((θ : ℝ) + 1)) * ∑ i : D, (b i - a i) := by
    simp_rw [objE_def]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hrow_int i]
    have heach : ∀ i : D, ∫ ωu, valE (u ωu) ξ μξ x_blk i ∂μu =
        a i * (1 - (1 - (p₀ : ℝ)) ^ θ) +
          (b i - a i) *
            (((θ : ℝ) - (1 - (1 - (p₀ : ℝ)) ^ θ) / (p₀ : ℝ) + (1 - (1 - (p₀ : ℝ)) ^ θ)) /
              ((θ : ℝ) + 1)) := fun i ↦ by
      simp_rw [valE_eq_subsetValE]
      have hint := integral_subsetValE_uniform hp₀ (ha i) (hab i) (activeSupSet x_blk i)
        (hcard_act i) (fun j _ ↦ hLaw_u i j)
        ((hIndep_u i).precomp Subtype.val_injective) (fun j _ ↦ hLaw_ξ i j)
        ((hIndep_ξ i).precomp Subtype.val_injective)
      rw [hint]
      have hcoeff : 1 - (1 - (1 - (p₀ : ℝ)) ^ (θ + 1)) / (((θ : ℝ) + 1) * (p₀ : ℝ)) =
          ((θ : ℝ) - (1 - (1 - (p₀ : ℝ)) ^ θ) / (p₀ : ℝ) + (1 - (1 - (p₀ : ℝ)) ^ θ)) /
            ((θ : ℝ) + 1) := by
        have hθ1_ne : (θ : ℝ) + 1 ≠ 0 := by positivity
        rw [pow_succ]
        field_simp [hp₀.ne', hθ1_ne]
        ring
      rw [hcoeff]
    simp_rw [heach, Finset.sum_add_distrib, ← Finset.sum_mul]
    ring
  calc
    (1 - (1 - (p₀ : ℝ)) ^ θ) * ∑ i : D, a i +
        (((θ : ℝ) - (1 - (1 - (p₀ : ℝ)) ^ θ) / (p₀ : ℝ) + (1 - (1 - (p₀ : ℝ)) ^ θ)) /
          ((θ : ℝ) + 1)) * ∑ i : D, (b i - a i)
      = ∫ ωu, objE (u ωu) ξ μξ x_blk ∂μu := hblk_eq.symm
    _ ≤ ∫ ωu, objE (u ωu) ξ μξ (x_star ωu) ∂μu :=
        integral_mono hblk_int hx_star_int fun ωu ↦ (hx_star ωu).2 x_blk hx_feas

/-- Positivity of the Step 3 range-spread coefficient `1 - (1 - (1 - p₀)^(θ + 1)) / ((θ + 1) p₀)`
for `θ ≥ 1` and `p₀ > 0`. -/
lemma denom_coeff_pos_hg {θ : ℕ} (hθ : 1 ≤ θ) {p₀ : unitInterval} (hp₀ : 0 < (p₀ : ℝ)) :
    0 < 1 - (1 - (1 - (p₀ : ℝ)) ^ (θ + 1)) / (((θ : ℝ) + 1) * (p₀ : ℝ)) := by
  have hr_nn : 0 ≤ 1 - (p₀ : ℝ) := sub_nonneg.mpr p₀.2.2
  have hr_lt : 1 - (p₀ : ℝ) < 1 := sub_lt_self 1 hp₀
  have hgeom : (1 - (1 - (p₀ : ℝ)) ^ (θ + 1)) =
      (p₀ : ℝ) * ∑ k ∈ Finset.range (θ + 1), (1 - (p₀ : ℝ)) ^ k := by
    have h := mul_geom_sum (1 - (p₀ : ℝ)) (θ + 1)
    have h1 : 1 - (p₀ : ℝ) - 1 = -(p₀ : ℝ) := by ring
    rw [h1] at h
    linarith
  have hsum_lt : ∑ k ∈ Finset.range (θ + 1), (1 - (p₀ : ℝ)) ^ k < (θ : ℝ) + 1 := by
    have hle : ∀ k ∈ Finset.range (θ + 1), (1 - (p₀ : ℝ)) ^ k ≤ 1 := fun k _ ↦
      pow_le_one₀ hr_nn hr_lt.le
    have h1_mem : 1 ∈ Finset.range (θ + 1) := Finset.mem_range.mpr (by omega)
    have h1_lt : (1 - (p₀ : ℝ)) ^ 1 < 1 := by simpa using hr_lt
    have hlt := Finset.sum_lt_sum hle ⟨1, h1_mem, h1_lt⟩
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
      Nat.cast_one] using hlt
  have hdiv_lt : (1 - (1 - (p₀ : ℝ)) ^ (θ + 1)) / (((θ : ℝ) + 1) * (p₀ : ℝ)) < 1 := by
    rw [hgeom, div_lt_one (mul_pos (by positivity) hp₀)]
    nlinarith [hp₀]
  linarith

end UniformOrderStats

end Papers.arxiv_2510_19122

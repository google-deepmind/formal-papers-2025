module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rina Foygel Barber, Ashwin Pananjady,
   "Predictive inference for time series: why is split conformal effective despite temporal
   dependence?", arXiv:2510.02471 (v2), https://arxiv.org/abs/2510.02471. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_02471.PretrainedConformal

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matching Lower Bound and Infinite-Space Counterexample

This module formalizes the matching lower bound on pretrained conformal coverage over stationary
`\beta`-mixing time series (Theorem 2) and the infinite-cardinality zero-slack counterexample on
countable data spaces from Barber and Pananjady (`arXiv:2510.02471v2`, Section 3.2 and
Appendix A.2).

## Main declarations

* `Papers.«arxiv-2510.02471».pretrainedConformal_coverage_lowerBound_of_emb`: matching lower
  bound construction on any `K`-element subset of `\mathcal{X} \times \mathcal{Y}` (`K \ge 1`).
* `Papers.«arxiv-2510.02471».pretrainedConformal_coverage_lowerBound_finite`: specialization to
  arbitrary finite nonempty data spaces `\mathcal{X} \times \mathcal{Y}`.
* `Papers.«arxiv-2510.02471».pretrainedConformal_coverage_lowerBound_infinite`: arbitrary positive
  slack `\varepsilon > 0` specialization when `\mathcal{X} \times \mathcal{Y}` is infinite.
* `Papers.«arxiv-2510.02471».infinite_space_zero_slack_counterexample`: disproof of the zero-slack
  infinite-cardinality inequality on `\mathbb{N} \times \mathrm{PUnit}` (`n = 1, \alpha = 1/2,
  b = 0`).

## Source correspondence

* Theorem 2 (`\label{thm:lb}`, `main1.tex` lines 347–354 & Appendix A.2 lines 473–515):
  `pretrainedConformal_coverage_lowerBound_of_emb`,
  `pretrainedConformal_coverage_lowerBound_finite`,
  `pretrainedConformal_coverage_lowerBound_infinite`.
* Section 3.2 infinite-cardinality display (`main1.tex` lines 356–359):
  `infinite_space_zero_slack_counterexample`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2510_02471

section LowerBound

private lemma map_finset_sum {α β ι : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (s : Finset ι) (μ : ι → Measure α) {f : α → β} (hf : Measurable f) :
    (∑ i ∈ s, μ i).map f = ∑ i ∈ s, (μ i).map f :=
  Measure.ext fun A hA ↦ by simp [Measure.map_apply hf hA, sum_apply]

private def cycPath (n K : ℕ) (hK : 0 < K) (j₀ : Fin K) : Fin (n + 1) → Fin K :=
  fun i ↦ ⟨(j₀.1 + i.1) % K, Nat.mod_lt _ hK⟩

private noncomputable def cycMeasure (n K : ℕ) (hK : 0 < K) : Measure (Fin (n + 1) → Fin K) :=
  ENNReal.ofReal (1 / (K : ℝ)) • ∑ j₀ : Fin K, Measure.dirac (cycPath n K hK j₀)

private noncomputable def unifPathMeasure (n K : ℕ) : Measure (Fin (n + 1) → Fin K) :=
  ENNReal.ofReal (1 / ((K ^ (n + 1) : ℕ) : ℝ)) •
    ∑ ω : Fin (n + 1) → Fin K, Measure.dirac ω

private noncomputable def lbMixtureMeasure (n K : ℕ) (hK : 0 < K) (b : ℝ) :
    Measure (Fin (n + 1) → Fin K) :=
  ENNReal.ofReal (b / 4) • cycMeasure n K hK + ENNReal.ofReal (1 - b / 4) • unifPathMeasure n K

private lemma isProbabilityMeasure_cycMeasure (n K : ℕ) (hK : 0 < K) :
    IsProbabilityMeasure (cycMeasure n K hK) where
  measure_univ := by
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    simp only [cycMeasure, smul_apply, sum_apply, measure_univ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      one_div_mul_cancel hK_pos.ne', ENNReal.ofReal_one]

private lemma isProbabilityMeasure_unifPathMeasure (n K : ℕ) (hK : 0 < K) :
    IsProbabilityMeasure (unifPathMeasure n K) where
  measure_univ := by
    have hK_pow_pos : (0 : ℝ) < (K ^ (n + 1) : ℕ) := Nat.cast_pos.mpr (Nat.pow_pos hK)
    simp only [unifPathMeasure, smul_apply, sum_apply, measure_univ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      one_div_mul_cancel hK_pow_pos.ne', ENNReal.ofReal_one]

private lemma isProbabilityMeasure_lbMixtureMeasure (n K : ℕ) (hK : 0 < K) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    IsProbabilityMeasure (lbMixtureMeasure n K hK b) where
  measure_univ := by
    have _ := isProbabilityMeasure_cycMeasure n K hK
    have _ := isProbabilityMeasure_unifPathMeasure n K hK
    simp only [lbMixtureMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) (by linarith)]
    norm_num

private lemma cycMeasure_real_apply (n K : ℕ) (hK : 0 < K)
    (p : (Fin (n + 1) → Fin K) → Prop) [DecidablePred p] :
    (cycMeasure n K hK).real {ω | p ω} =
      (1 / (K : ℝ)) *
        ((Finset.univ.filter fun j₀ : Fin K ↦ p (cycPath n K hK j₀)).card : ℝ) := by
  have _ := isProbabilityMeasure_cycMeasure n K hK
  simp only [Measure.real, cycMeasure, smul_apply, sum_apply,
    Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply, Pi.one_apply,
    smul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  congr 1
  have hsum :
      (∑ x : Fin K, if cycPath n K hK x ∈ {ω | p ω} then (1 : ℝ≥0∞) else 0) =
        ((Finset.univ.filter fun j₀ : Fin K ↦ p (cycPath n K hK j₀)).card : ℝ≥0∞) := by
    simp only [Set.mem_ofPred_eq, Finset.sum_boole]
  rw [hsum, ENNReal.toReal_natCast]

private lemma unifPathMeasure_real_apply (n K : ℕ) (hK : 0 < K)
    (p : (Fin (n + 1) → Fin K) → Prop) [DecidablePred p] :
    (unifPathMeasure n K).real {ω | p ω} =
      (1 / ((K ^ (n + 1) : ℕ) : ℝ)) *
        ((Finset.univ.filter fun ω : Fin (n + 1) → Fin K ↦ p ω).card : ℝ) := by
  have _ := isProbabilityMeasure_unifPathMeasure n K hK
  simp only [Measure.real, unifPathMeasure, smul_apply, sum_apply,
    Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply, Pi.one_apply,
    smul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  congr 1
  have hsum :
      (∑ x : Fin (n + 1) → Fin K, if x ∈ {ω | p ω} then (1 : ℝ≥0∞) else 0) =
        ((Finset.univ.filter fun ω : Fin (n + 1) → Fin K ↦ p ω).card : ℝ≥0∞) := by
    simp only [Set.mem_ofPred_eq, Finset.sum_boole]
  rw [hsum, ENNReal.toReal_natCast]

private lemma isStationaryTimeSeries_cycMeasure (n K : ℕ) (hK : 0 < K) :
    IsStationaryTimeSeries (cycMeasure n K hK) id := by
  refine ⟨measurable_id, fun len a b ha hb ↦ ?_⟩
  have hblock (c : ℕ) (hc : c + len ≤ n + 1) :
      (cycMeasure n K hK).map
          (fun (ω : Fin (n + 1) → Fin K) (i : Fin len) ↦ ω ⟨c + i.1, by omega⟩) =
        ENNReal.ofReal (1 / (K : ℝ)) •
          ∑ j : Fin K, Measure.dirac (fun i : Fin len ↦ ⟨(j.1 + i.1) % K, Nat.mod_lt _ hK⟩) := by
    rw [cycMeasure, Measure.map_smul _ Measurable.of_discrete.aemeasurable,
      map_finset_sum _ _ Measurable.of_discrete]
    congr 1
    let fwd : Fin K → Fin K := fun j₀ ↦ ⟨(j₀.1 + c) % K, Nat.mod_lt _ hK⟩
    let bwd : Fin K → Fin K := fun j₁ ↦ ⟨(j₁.1 + (K - c % K)) % K, Nat.mod_lt _ hK⟩
    have hbij : ∀ j₀ ∈ (Finset.univ : Finset (Fin K)), bwd (fwd j₀) = j₀ := by
      intro j₀ _
      ext
      dsimp only [fwd, bwd]
      have hmod_le : c % K ≤ K := (Nat.mod_lt c hK).le
      have hdecomp : j₀.1 + c + (K - c % K) = j₀.1 + (c / K + 1) * K := by
        calc j₀.1 + c + (K - c % K)
          _ = j₀.1 + (K * (c / K) + c % K) + (K - c % K) := by rw [Nat.div_add_mod c K]
          _ = j₀.1 + K * (c / K) + K := by omega
          _ = j₀.1 + (c / K + 1) * K := by ring
      rw [Nat.mod_add_mod, hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j₀.2]
    have hbij' : ∀ j₁ ∈ (Finset.univ : Finset (Fin K)), fwd (bwd j₁) = j₁ := by
      intro j₁ _
      ext
      dsimp only [fwd, bwd]
      have hmod_le : c % K ≤ K := (Nat.mod_lt c hK).le
      have hdecomp : j₁.1 + (K - c % K) + c = j₁.1 + (c / K + 1) * K := by
        calc j₁.1 + (K - c % K) + c
          _ = j₁.1 + (K - c % K) + (K * (c / K) + c % K) := by rw [Nat.div_add_mod c K]
          _ = j₁.1 + K * (c / K) + K := by omega
          _ = j₁.1 + (c / K + 1) * K := by ring
      rw [Nat.mod_add_mod, hdecomp, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j₁.2]
    refine Finset.sum_bij (fun j₀ _ ↦ fwd j₀) (fun _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ a₂ _ h ↦ by
        rw [← hbij a₁ (Finset.mem_univ _), ← hbij a₂ (Finset.mem_univ _), h])
      (fun j₁ _ ↦ ⟨bwd j₁, Finset.mem_univ _, hbij' j₁ (Finset.mem_univ _)⟩) fun j₀ _ ↦ ?_
    rw [Measure.map_dirac' Measurable.of_discrete (cycPath n K hK j₀)]
    congr 1
    funext i
    ext
    simp only [cycPath, fwd, Nat.mod_add_mod, Nat.add_assoc]
  exact (hblock a ha).trans (hblock b hb).symm

private lemma card_restrict_eq_pow {n K r : ℕ}
    (ι : Fin r → Fin (n + 1)) (hι : Function.Injective ι) (v : Fin r → Fin K) :
    (Finset.univ.filter fun ω : Fin (n + 1) → Fin K ↦ (fun i ↦ ω (ι i)) = v).card =
      K ^ (n + 1 - r) := by
  classical
  let S : Finset (Fin (n + 1)) := Finset.univ.image ι
  have hS_card : S.card = r := by
    rw [Finset.card_image_of_injective _ hι, Finset.card_univ, Fintype.card_fin]
  have hcompl_card : (Finset.univ \ S).card = n + 1 - r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hS_card]
  let subType := {m : Fin (n + 1) // m ∈ Finset.univ \ S}
  let tgtType := {ω : Fin (n + 1) → Fin K // (fun i ↦ ω (ι i)) = v}
  let toFun : (subType → Fin K) → tgtType := fun u ↦
    ⟨fun m ↦ if hm : m ∈ S then v (Classical.choose (Finset.mem_image.mp hm))
      else u ⟨m, Finset.mem_sdiff.mpr ⟨Finset.mem_univ m, hm⟩⟩, by
      funext i
      dsimp only
      have hm : ι i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      rw [dite_eq_left hm]
      have hspec := (Classical.choose_spec (Finset.mem_image.mp hm)).2
      exact congrArg v (hι hspec)⟩
  let invFun : tgtType → (subType → Fin K) := fun ω m ↦ ω.1 m.1
  have h_equiv : (subType → Fin K) ≃ tgtType :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun u ↦ by
        funext ⟨m, hm⟩
        have hm' : m ∉ S := (Finset.mem_sdiff.mp hm).2
        simp only [toFun, invFun, dite_eq_right hm']
      right_inv := fun ⟨ω, hω⟩ ↦ by
        ext m
        simp only [toFun, invFun]
        split_ifs with hm
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hm
          have hspec := (Classical.choose_spec (Finset.mem_image.mp hm)).2
          rw [hι hspec, ← congrFun hω i]
        · rfl }
  have hcard1 : Fintype.card tgtType = (Finset.univ.filter
      fun ω : Fin (n + 1) → Fin K ↦ (fun i ↦ ω (ι i)) = v).card :=
    Fintype.card_subtype _
  rw [← hcard1, ← Fintype.card_congr h_equiv, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, hcompl_card]

private lemma unifPathMeasure_map_inj (n K r : ℕ) (hK : 0 < K) (hr : r ≤ n + 1)
    (ι : Fin r → Fin (n + 1)) (hι : Function.Injective ι) :
    (unifPathMeasure n K).map (fun ω (i : Fin r) ↦ ω (ι i)) =
      ENNReal.ofReal (1 / ((K ^ r : ℕ) : ℝ)) • ∑ v : Fin r → Fin K, Measure.dirac v := by
  classical
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hKr_pos : (0 : ℝ) < (K ^ r : ℕ) := Nat.cast_pos.mpr (Nat.pow_pos hK)
  have hKnr_pos : (0 : ℝ) < (K ^ (n + 1 - r) : ℕ) := Nat.cast_pos.mpr (Nat.pow_pos hK)
  rw [unifPathMeasure, Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    map_finset_sum _ _ Measurable.of_discrete]
  have hsum :
      (∑ x : Fin (n + 1) → Fin K,
        (Measure.dirac x).map (fun ω (i : Fin r) ↦ ω (ι i))) =
      ∑ v : Fin r → Fin K,
        ((K ^ (n + 1 - r) : ℕ) : ℝ≥0∞) • Measure.dirac v := by
    have hdir :
        ∀ x : Fin (n + 1) → Fin K,
          (Measure.dirac x).map (fun ω (i : Fin r) ↦ ω (ι i)) =
            ∑ v : Fin r → Fin K, if (fun i ↦ x (ι i)) = v then Measure.dirac v else 0 := by
      intro x
      rw [Measure.map_dirac' Measurable.of_discrete x, Finset.sum_ite_eq]
      simp
    simp_rw [hdir]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, card_restrict_eq_pow ι hι v]
    exact Measure.ext fun A _ ↦ by simp
  rw [hsum, ← Finset.smul_sum, smul_smul]
  congr 1
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have hpow : (K ^ (n + 1) : ℕ) = (K ^ r : ℕ) * (K ^ (n + 1 - r) : ℕ) := by
    rw [← pow_add, Nat.add_sub_of_le hr]
  rw [hpow, Nat.cast_mul]
  field_simp [hKr_pos.ne', hKnr_pos.ne']

private lemma isStationaryTimeSeries_unifPathMeasure (n K : ℕ) (hK : 0 < K) :
    IsStationaryTimeSeries (unifPathMeasure n K) id := by
  refine ⟨measurable_id, fun len a b ha hb ↦ ?_⟩
  have hinj (c : ℕ) (hc : c + len ≤ n + 1) :
      Function.Injective (fun i : Fin len ↦ (⟨c + i.1, by omega⟩ : Fin (n + 1))) := by
    intro i j hij
    ext
    have := Fin.mk.inj hij
    omega
  exact (unifPathMeasure_map_inj n K len hK (by omega) _ (hinj a ha)).trans
    (unifPathMeasure_map_inj n K len hK (by omega) _ (hinj b hb)).symm

private lemma isStationaryTimeSeries_lbMixtureMeasure (n K : ℕ) (hK : 0 < K) {b : ℝ}
    (_hb0 : 0 ≤ b) (_hb1 : b ≤ 1) :
    IsStationaryTimeSeries (lbMixtureMeasure n K hK b) id := by
  refine ⟨measurable_id, fun len a b' ha hb' ↦ ?_⟩
  simp only [lbMixtureMeasure]
  rw [Measure.map_add _ _ Measurable.of_discrete, Measure.map_add _ _ Measurable.of_discrete,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable,
    Measure.map_smul _ Measurable.of_discrete.aemeasurable]
  rw [(isStationaryTimeSeries_cycMeasure n K hK).2 len a b' ha hb',
    (isStationaryTimeSeries_unifPathMeasure n K hK).2 len a b' ha hb']

private lemma unifPathMeasure_blocks_prod (n K k τ : ℕ) (hK : 0 < K) (hkτ : k + τ ≤ n + 1) :
    (unifPathMeasure n K).map
        (fun ω ↦ (prefixBlock id k (by omega) ω, suffixBlock id k τ hkτ ω)) =
      ((unifPathMeasure n K).map (prefixBlock id k (by omega))).prod
        ((unifPathMeasure n K).map (suffixBlock id k τ hkτ)) := by
  classical
  have _ := isProbabilityMeasure_unifPathMeasure n K hK
  let r₁ := k
  let r₂ := n + 1 - (k + τ)
  let r := r₁ + r₂
  have hr : r ≤ n + 1 := by dsimp only [r, r₁, r₂]; omega
  let ι : Fin r → Fin (n + 1) := fun i ↦
    if hi : i.1 < r₁ then ⟨i.1, by omega⟩ else ⟨k + τ + (i.1 - r₁), by have := i.2; omega⟩
  have hι : Function.Injective ι := by
    intro i j hij
    dsimp only [ι] at hij
    split_ifs at hij with hi hj hj
    · ext; exact Fin.mk.inj hij
    · exfalso; have := Fin.mk.inj hij; omega
    · exfalso; have := Fin.mk.inj hij; omega
    · ext; have := Fin.mk.inj hij; omega
  let splitVec : (Fin r → Fin K) → (Fin r₁ → Fin K) × (Fin r₂ → Fin K) :=
    fun v ↦ (fun i ↦ v ⟨i.1, by omega⟩, fun j ↦ v ⟨r₁ + j.1, by have := j.2; omega⟩)
  have h_comp :
      (fun ω ↦ (prefixBlock id k (by omega) ω, suffixBlock id k τ hkτ ω)) =
        splitVec ∘ (fun ω (i : Fin r) ↦ ω (ι i)) := by
    funext ω
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · simp only [Function.comp_apply, splitVec, prefixBlock_apply, id_eq, ι]
      rw [dite_eq_left i.2]
    · simp only [Function.comp_apply, splitVec, suffixBlock_apply, id_eq, ι]
      have hnot : ¬ (r₁ + j.1 < r₁) := by omega
      rw [dite_eq_right hnot]
      congr 1; ext; dsimp; omega
  have h_pref_inj :
      Function.Injective (fun i : Fin r₁ ↦ (⟨i.1, by omega⟩ : Fin (n + 1))) := by
    intro i j hij; ext; exact Fin.mk.inj hij
  have h_suf_inj :
      Function.Injective
        (fun j : Fin r₂ ↦ (⟨k + τ + j.1, by have := j.2; omega⟩ : Fin (n + 1))) := by
    intro i j hij; ext; have := Fin.mk.inj hij; omega
  have h_pref_eq :
      (unifPathMeasure n K).map (prefixBlock id k (by omega)) =
        ENNReal.ofReal (1 / ((K ^ r₁ : ℕ) : ℝ)) • ∑ u : Fin r₁ → Fin K, Measure.dirac u :=
    unifPathMeasure_map_inj n K r₁ hK (by omega) _ h_pref_inj
  have h_suf_eq :
      (unifPathMeasure n K).map (suffixBlock id k τ hkτ) =
        ENNReal.ofReal (1 / ((K ^ r₂ : ℕ) : ℝ)) • ∑ w : Fin r₂ → Fin K, Measure.dirac w :=
    unifPathMeasure_map_inj n K r₂ hK (by omega) _ h_suf_inj
  have h_joint_eq :
      (unifPathMeasure n K).map
          (fun ω ↦ (prefixBlock id k (by omega) ω, suffixBlock id k τ hkτ ω)) =
        ENNReal.ofReal (1 / ((K ^ r : ℕ) : ℝ)) •
          ∑ v : Fin r → Fin K, Measure.dirac (splitVec v) := by
    rw [h_comp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      unifPathMeasure_map_inj n K r hK hr ι hι,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable,
      map_finset_sum _ _ Measurable.of_discrete]
    congr 1
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact Measure.map_dirac' Measurable.of_discrete v
  rw [h_joint_eq, h_pref_eq, h_suf_eq]
  refine Measure.ext fun A _ ↦ ?_
  have hKr_pos : (0 : ℝ) < (K ^ r : ℕ) := Nat.cast_pos.mpr (Nat.pow_pos hK)
  have hKr1_pos : (0 : ℝ) < (K ^ r₁ : ℕ) := Nat.cast_pos.mpr (Nat.pow_pos hK)
  have hKr2_pos : (0 : ℝ) < (K ^ r₂ : ℕ) := Nat.cast_pos.mpr (Nat.pow_pos hK)
  have hpow : (K ^ r : ℕ) = (K ^ r₁ : ℕ) * (K ^ r₂ : ℕ) := by
    dsimp only [r]; rw [pow_add]
  have h_prod_dirac :
      ((ENNReal.ofReal (1 / ((K ^ r₁ : ℕ) : ℝ)) • ∑ u : Fin r₁ → Fin K, Measure.dirac u).prod
        (ENNReal.ofReal (1 / ((K ^ r₂ : ℕ) : ℝ)) • ∑ w : Fin r₂ → Fin K, Measure.dirac w)) A =
      ENNReal.ofReal (1 / ((K ^ r : ℕ) : ℝ)) *
        ∑ u : Fin r₁ → Fin K, ∑ w : Fin r₂ → Fin K, if (u, w) ∈ A then (1 : ℝ≥0∞) else 0 := by
    rw [Measure.prod_apply MeasurableSet.of_discrete]
    simp only [smul_apply, sum_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply, Pi.one_apply]
    rw [lintegral_const_mul _ Measurable.of_discrete,
      lintegral_smul_measure, lintegral_finsetSum_measure]
    simp only [lintegral_dirac, smul_eq_mul, Set.mem_preimage]
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (1 / ((K ^ r₂ : ℕ) : ℝ))),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [hpow, Nat.cast_mul]
    field_simp [hKr1_pos.ne', hKr2_pos.ne']
  rw [h_prod_dirac]
  simp only [smul_apply, sum_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply, Pi.one_apply]
  congr 1
  let merge : (Fin r₁ → Fin K) × (Fin r₂ → Fin K) → (Fin r → Fin K) :=
    fun uw i ↦ if hi : i.1 < r₁ then uw.1 ⟨i.1, hi⟩ else uw.2 ⟨i.1 - r₁, by have := i.2; omega⟩
  have hmerge1 : ∀ v : Fin r → Fin K, merge (splitVec v) = v := by
    intro v; funext i; dsimp only [merge, splitVec]
    split_ifs with hi
    · rfl
    · congr 1; ext; dsimp; omega
  have hmerge2 : ∀ u w, splitVec (merge (u, w)) = (u, w) := by
    intro u w
    refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
    · simp only [splitVec, merge, dite_eq_left i.2]
    · simp only [splitVec, merge]
      have hnot : ¬ (r₁ + j.1 < r₁) := by omega
      rw [dite_eq_right hnot]
      congr 1; ext; dsimp; omega
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun v _ ↦ splitVec v) (fun _ _ ↦ Finset.mem_univ _)
    (fun v₁ _ v₂ _ h ↦ by rw [← hmerge1 v₁, ← hmerge1 v₂, h])
    (fun uw _ ↦ ⟨merge uw, Finset.mem_univ _, hmerge2 uw.1 uw.2⟩) fun _ _ ↦ rfl

private lemma measure_prod_smul_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] (c : ℝ≥0∞) :
    μ.prod (c • ν) = c • μ.prod ν := by
  rw [← Measure.prod_swap (μ := c • ν) (ν := μ), Measure.prod_smul_left,
    Measure.map_smul _ measurable_swap.aemeasurable, Measure.prod_swap]

private lemma betaMixingCoeff_lbMixtureMeasure_le (n K τ : ℕ) (hK : 0 < K) {b : ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    betaMixingCoeff (lbMixtureMeasure n K hK b) id τ ≤ b / 2 := by
  rw [betaMixingCoeff_def, Finset.fold_max_le]
  refine ⟨by linarith, fun k hk ↦ ?_⟩
  rw [Finset.mem_Icc] at hk
  rw [dite_eq_left hk]
  have _ := isProbabilityMeasure_cycMeasure n K hK
  have _ := isProbabilityMeasure_unifPathMeasure n K hK
  let p := b / 4
  have hp0 : 0 ≤ p := by dsimp only [p]; linarith
  have hp1 : p ≤ 1 / 4 := by dsimp only [p]; linarith
  have h1p : 0 ≤ 1 - p := by linarith
  let P₀ := (cycMeasure n K hK).map
    (fun ω ↦ (prefixBlock id k (by omega) ω, suffixBlock id k τ (by omega) ω))
  let P₁ := (cycMeasure n K hK).map (prefixBlock id k (by omega))
  let P₂ := (cycMeasure n K hK).map (suffixBlock id k τ (by omega))
  let Q₁ := (unifPathMeasure n K).map (prefixBlock id k (by omega))
  let Q₂ := (unifPathMeasure n K).map (suffixBlock id k τ (by omega))
  let Q₀ := (unifPathMeasure n K).map
    (fun ω ↦ (prefixBlock id k (by omega) ω, suffixBlock id k τ (by omega) ω))
  have _ : IsProbabilityMeasure P₀ :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure P₁ :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure P₂ :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure Q₁ :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure Q₂ :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure Q₀ :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have hQ₀ : Q₀ = Q₁.prod Q₂ := unifPathMeasure_blocks_prod n K k τ hK (by omega)
  have h_joint :
      (lbMixtureMeasure n K hK b).map
          (fun ω ↦ (prefixBlock id k (by omega) ω, suffixBlock id k τ (by omega) ω)) =
        ENNReal.ofReal p • P₀ + ENNReal.ofReal (1 - p) • Q₀ := by
    dsimp only [lbMixtureMeasure, p, P₀, Q₀]
    rw [Measure.map_add _ _ Measurable.of_discrete,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable]
  have h_prod :
      ((lbMixtureMeasure n K hK b).map (prefixBlock id k (by omega))).prod
          ((lbMixtureMeasure n K hK b).map (suffixBlock id k τ (by omega))) =
        (ENNReal.ofReal p • P₁ + ENNReal.ofReal (1 - p) • Q₁).prod
          (ENNReal.ofReal p • P₂ + ENNReal.ofReal (1 - p) • Q₂) := by
    dsimp only [lbMixtureMeasure, p, P₁, P₂, Q₁, Q₂]
    rw [Measure.map_add _ _ Measurable.of_discrete, Measure.map_add _ _ Measurable.of_discrete,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable]
  by_cases hp_zero : p = 0
  · rw [h_joint, h_prod, hp_zero, hQ₀]
    simp only [sub_zero, ENNReal.ofReal_zero, zero_smul, zero_add, ENNReal.ofReal_one, one_smul,
      probTvDist_self]
    linarith
  · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp_zero)
    let q := 1 - (1 - p) ^ 2
    have hq_eq : q = p * (2 - p) := by dsimp only [q]; ring
    have hq_pos : 0 < q := by rw [hq_eq]; nlinarith
    have hpq : p ≤ q := by rw [hq_eq]; nlinarith
    have hq1 : q ≤ 1 := by dsimp only [q]; nlinarith
    have h1q : 0 ≤ 1 - q := by linarith
    let P₃ :=
      ENNReal.ofReal (p * p / q) • (P₁.prod P₂) +
        ENNReal.ofReal (p * (1 - p) / q) • (P₁.prod Q₂) +
        ENNReal.ofReal ((1 - p) * p / q) • (Q₁.prod P₂)
    have hP₃_prob : IsProbabilityMeasure P₃ := by
      refine ⟨?_⟩
      simp only [P₃, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      have hsum1 : p * p / q + p * (1 - p) / q + (1 - p) * p / q = 1 := by
        have hnum : p * p + p * (1 - p) + (1 - p) * p = q := by rw [hq_eq]; ring
        field_simp [hq_pos.ne']
        linarith
      rw [hsum1, ENNReal.ofReal_one]
    have h_prod_expand :
        (ENNReal.ofReal p • P₁ + ENNReal.ofReal (1 - p) • Q₁).prod
            (ENNReal.ofReal p • P₂ + ENNReal.ofReal (1 - p) • Q₂) =
          ENNReal.ofReal q • P₃ + ENNReal.ofReal (1 - q) • Q₀ := by
      rw [Measure.add_prod, Measure.prod_add, Measure.prod_add,
        measure_prod_smul_right, measure_prod_smul_right,
        measure_prod_smul_right, measure_prod_smul_right,
        Measure.prod_smul_left, Measure.prod_smul_left,
        Measure.prod_smul_left, Measure.prod_smul_left,
        smul_smul, smul_smul, smul_smul, smul_smul,
        ← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul h1p,
        ← ENNReal.ofReal_mul hp0, ← ENNReal.ofReal_mul h1p]
      simp only [P₃, smul_add, smul_smul, ← ENNReal.ofReal_mul hq_pos.le]
      have h1 : q * (p * p / q) = p * p := by field_simp [hq_pos.ne']
      have h2 : q * (p * (1 - p) / q) = p * (1 - p) := by field_simp [hq_pos.ne']
      have h3 : q * ((1 - p) * p / q) = (1 - p) * p := by field_simp [hq_pos.ne']
      have h4 : (1 - p) * (1 - p) = 1 - q := by dsimp only [q]; ring
      rw [h1, h2, h3, h4, hQ₀]
      ac_rfl
    rw [h_joint, h_prod, h_prod_expand]
    have hmix := probTvDist_mixture_le hp0 hpq hq1 P₀ P₃ Q₀
    have hq_le : q ≤ b / 2 := by
      dsimp only [q, p]
      nlinarith
    exact hmix.trans hq_le

private lemma cycMeasure_coverage_le (n K : ℕ) (hn : 1 ≤ n) (hK : 0 < K) {α : ℝ}
    (hα0 : 0 < α) {m : ℤ} (hm : (m : ℝ) = (1 - α) * ((n + 1 : ℕ) : ℝ)) :
    (cycMeasure n K hK).real
        {ω : Fin (n + 1) → Fin K |
          ((ω ⟨n, by omega⟩).1 : EReal) ≤
            finQuantile (fun i : Fin n ↦ ((ω ⟨i.1, by omega⟩).1 : ℝ))
              ((1 - α) * (1 + 1 / (n : ℝ)))} ≤
      (n : ℝ) / (K : ℝ) := by
  classical
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  by_cases hKn : K ≤ n
  · have _ := isProbabilityMeasure_cycMeasure n K hK
    calc (cycMeasure n K hK).real _ ≤ 1 := measureReal_le_one
      _ ≤ (n : ℝ) / (K : ℝ) := (one_le_div hK_pos).mpr (Nat.cast_le.mpr hKn)
  · have hKn_lt : n < K := Nat.lt_of_not_ge hKn
    have hm_lt : (m : ℝ) < ((n + 1 : ℕ) : ℝ) := by
      rw [hm]; nlinarith [show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) by positivity]
    have hm_int_lt : m < ((n + 1 : ℕ) : ℤ) := Int.cast_lt.mp hm_lt
    have hm_ceil : Nat.ceil ((1 - α) * ((n + 1 : ℕ) : ℝ)) ≤ n := by
      rw [← hm, Nat.ceil_intCast]
      omega
    rw [cycMeasure_real_apply n K hK (fun ω ↦
      ((ω ⟨n, by omega⟩).1 : EReal) ≤
        finQuantile (fun i : Fin n ↦ ((ω ⟨i.1, by omega⟩).1 : ℝ))
          ((1 - α) * (1 + 1 / (n : ℝ))))]
    let filt := Finset.univ.filter fun j₀ : Fin K ↦
      ((cycPath n K hK j₀ ⟨n, by omega⟩).1 : EReal) ≤
        finQuantile (fun i : Fin n ↦ ((cycPath n K hK j₀ ⟨i.1, by omega⟩).1 : ℝ))
          ((1 - α) * (1 + 1 / (n : ℝ)))
    have hsub : filt ⊆ Finset.univ.filter fun j₀ : Fin K ↦ K - n ≤ j₀.1 := by
      intro j₀ hj₀
      simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and] at hj₀ ⊢
      by_contra hlt
      have hj₀_lt : j₀.1 < K - n := Nat.lt_of_not_ge hlt
      have hval : ∀ i : Fin (n + 1), (cycPath n K hK j₀ i).1 = j₀.1 + i.1 := by
        intro i
        simp only [cycPath]
        exact Nat.mod_eq_of_lt (by have := i.2; omega)
      have hcal := (le_finQuantile_cal_iff
        (fun i : Fin n ↦ ((cycPath n K hK j₀ ⟨i.1, by omega⟩).1 : ℝ))
        (fun i : Fin (n + 1) ↦ ((cycPath n K hK j₀ i).1 : ℝ))
        ((cycPath n K hK j₀ ⟨n, by omega⟩).1 : ℝ) α (fun _ ↦ rfl) rfl).mp hj₀
      rw [le_finQuantile_iff (by omega)] at hcal
      have hcard_n :
          (Finset.univ.filter fun i : Fin (n + 1) ↦
            ((cycPath n K hK j₀ i).1 : ℝ) <
              ((cycPath n K hK j₀ ⟨n, by omega⟩).1 : ℝ)).card = n := by
        have heq_f :
            (Finset.univ.filter fun i : Fin (n + 1) ↦
              ((cycPath n K hK j₀ i).1 : ℝ) < ((cycPath n K hK j₀ ⟨n, by omega⟩).1 : ℝ)) =
            Finset.univ.image (fun i : Fin n ↦ (⟨i.1, by omega⟩ : Fin (n + 1))) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          rw [hval i, hval ⟨n, by omega⟩, Nat.cast_lt]
          simp only [Nat.add_lt_add_iff_left]
          exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨r, hr⟩ ↦ by subst hr; exact r.2⟩
        rw [heq_f, Finset.card_image_of_injective _ (fun a b h ↦ by ext; exact Fin.mk.inj h),
          Finset.card_univ, Fintype.card_fin]
      omega
    have hcard_rhs :
        (Finset.univ.filter fun j₀ : Fin K ↦ K - n ≤ j₀.1).card = n := by
      let emb : Fin n ↪ Fin K :=
        ⟨fun i ↦ ⟨K - n + i.1, by omega⟩, fun a b h ↦ by
          ext
          have := Fin.mk.inj h
          omega⟩
      have heq_im :
          (Finset.univ.filter fun j₀ : Fin K ↦ K - n ≤ j₀.1) = Finset.univ.map emb := by
        ext j₀
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hj
          refine ⟨⟨j₀.1 - (K - n), by omega⟩, Fin.ext ?_⟩
          change K - n + (j₀.1 - (K - n)) = j₀.1
          omega
        · rintro ⟨i, rfl⟩
          change K - n ≤ K - n + i.1
          omega
      rw [heq_im, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hcard_le : (filt.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans_eq hcard_rhs
    calc (1 / (K : ℝ)) * (filt.card : ℝ)
      _ ≤ (1 / (K : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_left hcard_le (by positivity)
      _ = (n : ℝ) / (K : ℝ) := by ring

private lemma unifPathMeasure_tie_le (n K : ℕ) (hK : 0 < K) :
    (unifPathMeasure n K).real {ω : Fin (n + 1) → Fin K | ¬ Function.Injective ω} ≤
      ((n * (n + 1) : ℕ) : ℝ) / (2 * (K : ℝ)) := by
  classical
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [unifPathMeasure_real_apply n K hK (fun ω ↦ ¬ Function.Injective ω)]
  let P : Finset (Fin (n + 1) × Fin (n + 1)) :=
    Finset.univ.filter fun p : Fin (n + 1) × Fin (n + 1) ↦ p.1 < p.2
  have hP_card : 2 * P.card = n * (n + 1) := by
    have hoff :
        (Finset.univ : Finset (Fin (n + 1))).offDiag = P ∪ P.image Prod.swap := by
      ext ⟨i, j⟩
      simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_image, P, Finset.mem_filter, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · intro hij
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact Or.inl hlt
        · exact absurd rfl hij
        · exact Or.inr ⟨j, i, hgt, rfl, rfl⟩
      · rintro (hlt | ⟨a, b, hab, rfl, rfl⟩)
        · exact hlt.ne
        · exact hab.ne'
    have hdisj : Disjoint P (P.image Prod.swap) := by
      rw [Finset.disjoint_left]
      intro ⟨i, j⟩ h1 h2
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq] at h1 h2
      rcases h2 with ⟨a, b, hab, rfl, rfl⟩
      exact lt_asymm h1 hab
    have hcard_off : (Finset.univ : Finset (Fin (n + 1))).offDiag.card = n * (n + 1) := by
      rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
      calc (n + 1) * (n + 1) - (n + 1)
        _ = n * (n + 1) + (n + 1) - (n + 1) := by ring_nf
        _ = n * (n + 1) := Nat.add_sub_cancel _ _
    rw [hoff, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Prod.swap_injective] at hcard_off
    omega
  let E_tie := Finset.univ.filter fun ω : Fin (n + 1) → Fin K ↦ ¬ Function.Injective ω
  let E_pair : Fin (n + 1) × Fin (n + 1) → Finset (Fin (n + 1) → Fin K) :=
    fun p ↦ Finset.univ.filter fun ω : Fin (n + 1) → Fin K ↦ ω p.1 = ω p.2
  have hsub : E_tie ⊆ P.biUnion E_pair := by
    intro ω hω
    simp only [E_tie, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Injective, not_forall] at hω
    rcases hω with ⟨i, j, heq, hne⟩
    rw [Finset.mem_biUnion]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩⟩
    · exact absurd rfl hne
    · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩⟩
  have hcard_pair : ∀ p ∈ P, (E_pair p).card = K ^ n := by
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : p.1 ≠ p.2 := hp.ne
    let subType := {m : Fin (n + 1) // m ≠ p.2}
    let tgtType := {ω : Fin (n + 1) → Fin K // ω p.1 = ω p.2}
    have hsub_card : Fintype.card subType = n := by
      have h1 : Fintype.card subType =
          (Finset.univ.filter (fun m : Fin (n + 1) ↦ m ≠ p.2)).card :=
        Fintype.card_subtype _
      have h2 : (Finset.univ.filter (fun m : Fin (n + 1) ↦ m ≠ p.2)) =
          Finset.univ.erase p.2 := by
        ext m; simp [and_comm]
      rw [h1, h2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    let e : (subType → Fin K) ≃ tgtType :=
      { toFun := fun u ↦ ⟨fun m ↦ if hm : m = p.2 then u ⟨p.1, hne⟩ else u ⟨m, hm⟩, by
          dsimp only
          rw [dite_eq_right hne, dite_eq_left rfl]⟩
        invFun := fun ω m ↦ ω.1 m.1
        left_inv := fun u ↦ by
          funext ⟨m, hm⟩
          simp only [dite_eq_right hm]
        right_inv := fun ⟨ω, hω⟩ ↦ by
          refine Subtype.ext (funext fun m ↦ ?_)
          dsimp only
          split_ifs with hm
          · rw [hm, hω]
          · rfl }
    have h1 : Fintype.card tgtType = (E_pair p).card := Fintype.card_subtype _
    rw [← h1, ← Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin, hsub_card]
  have hcard_le : E_tie.card ≤ P.card * K ^ n := by
    calc E_tie.card
      _ ≤ (P.biUnion E_pair).card := Finset.card_le_card hsub
      _ ≤ ∑ p ∈ P, (E_pair p).card := Finset.card_biUnion_le
      _ = ∑ _ ∈ P, K ^ n := Finset.sum_congr rfl hcard_pair
      _ = P.card * K ^ n := by simp
  have hcard_real : (E_tie.card : ℝ) ≤ (P.card : ℝ) * (K : ℝ) ^ n := by
    exact_mod_cast hcard_le
  have hP_real : 2 * (P.card : ℝ) = ((n * (n + 1) : ℕ) : ℝ) := by
    exact_mod_cast hP_card
  have hpow_real : ((K ^ (n + 1) : ℕ) : ℝ) = (K : ℝ) ^ n * (K : ℝ) := by
    rw [Nat.cast_pow, pow_succ]
  calc (1 / ((K ^ (n + 1) : ℕ) : ℝ)) * (E_tie.card : ℝ)
    _ ≤ (1 / ((K ^ (n + 1) : ℕ) : ℝ)) * ((P.card : ℝ) * (K : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left hcard_real (by positivity)
    _ = (P.card : ℝ) / (K : ℝ) := by
        rw [hpow_real]
        field_simp [hK_pos.ne']
    _ = ((n * (n + 1) : ℕ) : ℝ) / (2 * (K : ℝ)) := by
        rw [← hP_real]
        field_simp [hK_pos.ne']

private lemma unifPathMeasure_cov_distinct_le (n K : ℕ) (hK : 0 < K) {α : ℝ}
    (_hα0 : 0 < α) (hα1 : α < 1) {m : ℤ} (hm : (m : ℝ) = (1 - α) * ((n + 1 : ℕ) : ℝ)) :
    (unifPathMeasure n K).real
        ({ω : Fin (n + 1) → Fin K |
          ((ω ⟨n, by omega⟩).1 : EReal) ≤
            finQuantile (fun i : Fin n ↦ ((ω ⟨i.1, by omega⟩).1 : ℝ))
              ((1 - α) * (1 + 1 / (n : ℝ)))} ∩
          {ω : Fin (n + 1) → Fin K | Function.Injective ω}) ≤
      1 - α := by
  classical
  have _ := isProbabilityMeasure_unifPathMeasure n K hK
  have hK_pow_pos : (0 : ℝ) < (K ^ (n + 1) : ℕ) := Nat.cast_pos.mpr (Nat.pow_pos hK)
  have hm_nonneg : 0 ≤ m := by
    have : 0 < (m : ℝ) := by rw [hm]; nlinarith [show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) by positivity]
    exact Int.cast_nonneg_iff.mp this.le
  lift m to ℕ using hm_nonneg
  let last : Fin (n + 1) := ⟨n, by omega⟩
  let covPred : (Fin (n + 1) → Fin K) → Prop := fun ω ↦
    ((ω last).1 : EReal) ≤
      finQuantile (fun i : Fin n ↦ ((ω ⟨i.1, by omega⟩).1 : ℝ))
        ((1 - α) * (1 + 1 / (n : ℝ)))
  have hcov_iff :
      ∀ ω : Fin (n + 1) → Fin K,
        covPred ω ↔
          ((ω last).1 : EReal) ≤ finQuantile (fun i : Fin (n + 1) ↦ ((ω i).1 : ℝ)) (1 - α) := by
    intro ω
    exact le_finQuantile_cal_iff (fun i : Fin n ↦ ((ω ⟨i.1, by omega⟩).1 : ℝ))
      (fun i : Fin (n + 1) ↦ ((ω i).1 : ℝ)) ((ω last).1 : ℝ) α (fun _ ↦ rfl) rfl
  have hq_perm :
      ∀ (ω : Fin (n + 1) → Fin K) (σ : Equiv.Perm (Fin (n + 1))),
        finQuantile (fun i : Fin (n + 1) ↦ ((ω (σ i)).1 : ℝ)) (1 - α) =
          finQuantile (fun i : Fin (n + 1) ↦ ((ω i).1 : ℝ)) (1 - α) := by
    intro ω σ
    have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    refine le_antisymm ?_ ?_
    · have h := finQuantile_subvec_le (r := n + 1) (m := n + 1) (by omega) le_rfl
        (v := fun i : Fin (n + 1) ↦ ((ω i).1 : ℝ))
        (w := fun i : Fin (n + 1) ↦ ((ω (σ i)).1 : ℝ)) σ σ.injective (fun _ ↦ rfl) α
      rw [div_self hn1_ne, mul_one] at h
      exact h
    · have h := finQuantile_subvec_ge (r := n + 1) (m := n + 1) (by omega) le_rfl
        (v := fun i : Fin (n + 1) ↦ ((ω i).1 : ℝ))
        (w := fun i : Fin (n + 1) ↦ ((ω (σ i)).1 : ℝ)) σ σ.injective (fun _ ↦ rfl) α
      rw [div_self hn1_ne, mul_one] at h
      exact h
  let fiber : Fin (n + 1) → Finset (Equiv.Perm (Fin (n + 1))) :=
    fun k ↦ Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) ↦ σ last = k
  let c : ℕ := (fiber last).card
  have hfiber_card : ∀ k : Fin (n + 1), (fiber k).card = c := by
    intro k
    refine Finset.card_bij (fun σ _ ↦ Equiv.swap last k * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply] at hσ ⊢
      rw [hσ, Equiv.swap_apply_right]
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro τ hτ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at hτ
      refine ⟨Equiv.swap last k * τ, ?_, ?_⟩
      · simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, hτ,
          Equiv.swap_apply_left]
      · rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hperm_total : Fintype.card (Equiv.Perm (Fin (n + 1))) = (n + 1) * c := by
    have hpart :
        (Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).card =
          ∑ k : Fin (n + 1), (fiber k).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext σ
        simp [fiber]
      · intro k₁ _ k₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro σ h1 h2
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (h1.symm.trans h2)
    rw [← Finset.card_univ, hpart]
    simp_rw [hfiber_card]
    simp
  have hc_pos : 0 < c := by
    have hpos : 0 < Fintype.card (Equiv.Perm (Fin (n + 1))) := Fintype.card_pos
    rw [hperm_total] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  let E_good : Finset (Fin (n + 1) → Fin K) :=
    Finset.univ.filter fun ω ↦ covPred ω ∧ Function.Injective ω
  let E_inj : Finset (Fin (n + 1) → Fin K) :=
    Finset.univ.filter fun ω ↦ Function.Injective ω
  have hperm_count :
      ∀ σ : Equiv.Perm (Fin (n + 1)),
        (Finset.univ.filter fun ω : Fin (n + 1) → Fin K ↦
          covPred (fun i ↦ ω (σ i)) ∧ Function.Injective (fun i ↦ ω (σ i))).card = E_good.card := by
    intro σ
    refine Finset.card_bij (fun ω _ i ↦ ω (σ i)) ?_ ?_ ?_
    · intro ω hω
      simpa [E_good] using hω
    · intro ω₁ _ ω₂ _ h
      funext i
      have h' := congrFun h (σ.symm i)
      simpa using h'
    · intro η hη
      simp only [E_good, Finset.mem_filter, Finset.mem_univ, true_and] at hη
      refine ⟨fun i ↦ η (σ.symm i), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have heq : (fun i ↦ η (σ.symm (σ i))) = η := by funext i; simp
        rw [heq]
        exact hη
      · funext i; simp
  have h_double :
      Fintype.card (Equiv.Perm (Fin (n + 1))) * E_good.card ≤ E_inj.card * (m * c) := by
    have hsum_eq :
        Fintype.card (Equiv.Perm (Fin (n + 1))) * E_good.card =
          ∑ ω ∈ E_inj,
            (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) ↦
              covPred (fun i ↦ ω (σ i))).card := by
      calc Fintype.card (Equiv.Perm (Fin (n + 1))) * E_good.card
        _ = ∑ _ : Equiv.Perm (Fin (n + 1)), E_good.card := by simp
        _ = ∑ σ : Equiv.Perm (Fin (n + 1)),
              (Finset.univ.filter fun ω : Fin (n + 1) → Fin K ↦
                covPred (fun i ↦ ω (σ i)) ∧ Function.Injective (fun i ↦ ω (σ i))).card := by
            refine Finset.sum_congr rfl fun σ _ ↦ (hperm_count σ).symm
        _ = ∑ σ : Equiv.Perm (Fin (n + 1)),
              ∑ ω ∈ E_inj, if covPred (fun i ↦ ω (σ i)) then (1 : ℕ) else 0 := by
            refine Finset.sum_congr rfl fun σ _ ↦ ?_
            simp only [Finset.sum_boole, Nat.cast_id]
            congr 1
            ext ω
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, E_inj]
            constructor
            · rintro ⟨hc, hi⟩
              exact ⟨fun a b hab ↦ σ.symm.injective (hi (by simpa using hab)), hc⟩
            · rintro ⟨hi, hc⟩
              exact ⟨hc, hi.comp σ.injective⟩
        _ = ∑ ω ∈ E_inj,
              ∑ σ : Equiv.Perm (Fin (n + 1)), if covPred (fun i ↦ ω (σ i)) then (1 : ℕ) else 0 :=
            Finset.sum_comm
        _ = ∑ ω ∈ E_inj,
              (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) ↦
                covPred (fun i ↦ ω (σ i))).card := by
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            simp [Finset.sum_boole]
    rw [hsum_eq]
    calc ∑ ω ∈ E_inj,
          (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) ↦ covPred (fun i ↦ ω (σ i))).card
      _ ≤ ∑ _ ∈ E_inj, m * c := by
          refine Finset.sum_le_sum fun ω hω ↦ ?_
          simp only [E_inj, Finset.mem_filter, Finset.mem_univ, true_and] at hω
          let v : Fin (n + 1) → ℝ := fun i ↦ ((ω i).1 : ℝ)
          have hv_inj : Function.Injective v := by
            intro i j hij
            exact hω (Fin.ext (Nat.cast_injective hij))
          let S_ω : Finset (Fin (n + 1)) :=
            Finset.univ.filter fun k : Fin (n + 1) ↦ (v k : EReal) ≤ finQuantile v (1 - α)
          have hS_card : S_ω.card ≤ m := by
            have hcdf := empCdf_finQuantile_le_of_injective (by omega : 1 ≤ n + 1) v hv_inj hα1.le
            have hceil_m : Nat.ceil ((1 - α) * ((n + 1 : ℕ) : ℝ)) = m := by
              rw [← hm]
              simp
            rw [hceil_m] at hcdf
            have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            have hsum_s :
                (∑ i : Fin (n + 1), if (v i : EReal) ≤ finQuantile v (1 - α) then (1 : ℝ) else 0) =
                  (S_ω.card : ℝ) := by
              simp [S_ω]
            rw [hsum_s] at hcdf
            have hle_real : (S_ω.card : ℝ) ≤ (m : ℝ) := by
              have h1 := mul_le_mul_of_nonneg_left hcdf hn1_pos.le
              have h2 : ((n + 1 : ℕ) : ℝ) * ((1 / ((n + 1 : ℕ) : ℝ)) * (S_ω.card : ℝ)) =
                  (S_ω.card : ℝ) := by field_simp [hn1_pos.ne']
              have h3 : ((n + 1 : ℕ) : ℝ) * ((m : ℝ) / ((n + 1 : ℕ) : ℝ)) = (m : ℝ) := by
                field_simp [hn1_pos.ne']
              linarith
            exact Nat.cast_le.mp hle_real
          have h_fib_eq :
              (Finset.univ.filter fun σ : Equiv.Perm (Fin (n + 1)) ↦ covPred (fun i ↦ ω (σ i))) =
                S_ω.biUnion fiber := by
            ext σ
            rw [Finset.mem_filter, Finset.mem_biUnion]
            simp only [Finset.mem_univ, true_and, S_ω, fiber, Finset.mem_filter]
            rw [hcov_iff (fun i ↦ ω (σ i)), hq_perm ω σ]
            constructor
            · intro hcov
              exact ⟨σ last, hcov, rfl⟩
            · rintro ⟨k, hk, rfl⟩
              exact hk
          rw [h_fib_eq, Finset.card_biUnion (fun k₁ _ k₂ _ hne ↦ by
            rw [Function.onFun, Finset.disjoint_left]
            intro σ h1 h2
            simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact hne (h1.symm.trans h2))]
          simp_rw [hfiber_card]
          simp only [Finset.sum_const, nsmul_eq_mul]
          exact Nat.mul_le_mul_right c hS_card
      _ = E_inj.card * (m * c) := by simp
  have hEinj_le : E_inj.card ≤ K ^ (n + 1) := by
    calc E_inj.card ≤ (Finset.univ : Finset (Fin (n + 1) → Fin K)).card := Finset.card_le_univ _
      _ = K ^ (n + 1) := by simp
  have hEgood_le : (n + 1) * E_good.card ≤ K ^ (n + 1) * m := by
    have h1 : ((n + 1) * E_good.card) * c ≤ (K ^ (n + 1) * m) * c := by
      calc ((n + 1) * E_good.card) * c
        _ = ((n + 1) * c) * E_good.card := by ring
        _ = Fintype.card (Equiv.Perm (Fin (n + 1))) * E_good.card := by rw [hperm_total]
        _ ≤ E_inj.card * (m * c) := h_double
        _ ≤ K ^ (n + 1) * (m * c) := Nat.mul_le_mul_right _ hEinj_le
        _ = (K ^ (n + 1) * m) * c := by ring
    exact Nat.le_of_mul_le_mul_right h1 hc_pos
  have hinter_eq :
      ({ω : Fin (n + 1) → Fin K | covPred ω} ∩
        {ω : Fin (n + 1) → Fin K | Function.Injective ω}) =
      {ω : Fin (n + 1) → Fin K | covPred ω ∧ Function.Injective ω} := rfl
  rw [hinter_eq, unifPathMeasure_real_apply n K hK (fun ω ↦ covPred ω ∧ Function.Injective ω)]
  have hreal_ineq :
      ((n + 1 : ℕ) : ℝ) * (E_good.card : ℝ) ≤ ((K ^ (n + 1) : ℕ) : ℝ) * (m : ℝ) := by
    exact_mod_cast hEgood_le
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  calc (1 / ((K ^ (n + 1) : ℕ) : ℝ)) * (E_good.card : ℝ)
    _ ≤ (m : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        rw [one_div, inv_mul_le_iff₀ hK_pow_pos, ← mul_div_assoc, le_div_iff₀ hn1_pos]
        linarith
    _ = 1 - α := by
        have hm' : (m : ℝ) = (1 - α) * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hm
        rw [hm']
        field_simp [hn1_pos.ne']

/-- Theorem 2 (`\label{thm:lb}`): for any `K`-element subset of `\mathcal{X} \times \mathcal{Y}`
(`K \ge 1`), sample size `n \ge 1`, `\alpha \in (0, 1)` with `(1 - \alpha)(n + 1) \in \mathbb{Z}`,
and `b \in [0, 1]`, there exist a stationary time series `\mathbf{Z}` on `\mathcal{X} \times
\mathcal{Y}` and a measurable pretrained score `s_0 : \mathcal{X} \times \mathcal{Y} \to \mathbb{R}`
such that `\min_{\tau \in \{0, \dots, n\}} \{\frac{\tau}{n + 1} + 2\beta(\tau)\} \le b` and
`\mathbb{P}\{Y_{n+1} \in \widehat{C}_n(X_{n+1})\} \le (1 - \frac{b}{4})(1 - \alpha) +
\frac{n(n + 1)}{2K}`. -/
theorem pretrainedConformal_coverage_lowerBound_of_emb {n K : ℕ} (hn : 1 ≤ n) (hK : 1 ≤ K)
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (emb : Fin K ↪ X × Y) {α b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (h_int : ∃ m : ℤ, (m : ℝ) = (1 - α) * ((n + 1 : ℕ) : ℝ))
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Z : Ω → Fin (n + 1) → X × Y) (s₀ : X × Y → ℝ),
      IsStationaryTimeSeries μ Z ∧
      Measurable s₀ ∧
      ((Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty fun τ ↦
        (τ.1 : ℝ) / ((n + 1 : ℕ) : ℝ) + 2 * betaMixingCoeff μ Z τ.1) ≤ b ∧
      μ.real {ω : Ω |
        (Z ω ⟨n, by omega⟩).2 ∈
          memorylessConformalSet s₀ (fun i : Fin n ↦ Z ω ⟨i.1, by omega⟩) α
            (Z ω ⟨n, by omega⟩).1} ≤
        (1 - b / 4) * (1 - α) + ((n * (n + 1) : ℕ) : ℝ) / (2 * (K : ℝ)) := by
  rcases h_int with ⟨m, hm⟩
  have hK_pos : 0 < K := by omega
  let Ω := Fin (n + 1) → Fin K
  let μ : Measure Ω := lbMixtureMeasure n K hK_pos b
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_lbMixtureMeasure n K hK_pos hb0 hb1
  let mapPath : (Fin (n + 1) → Fin K) → (Fin (n + 1) → X × Y) := fun ω i ↦ emb (ω i)
  have hmapPath : Measurable mapPath := Measurable.of_discrete
  let Z : Ω → Fin (n + 1) → X × Y := mapPath
  classical
  let s₀ : X × Y → ℝ := fun p ↦ ∑ k : Fin K, if p = emb k then (k.1 : ℝ) else 0
  have hs₀ : Measurable s₀ := by
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    exact Measurable.ite (measurableSet_singleton (emb k)) measurable_const measurable_const
  have hs₀_emb : ∀ k : Fin K, s₀ (emb k) = (k.1 : ℝ) := by
    intro k
    simp only [s₀]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      rw [ite_eq_right]
      intro heq
      exact absurd (emb.injective heq) hjk.symm
    · intro hk_mem
      exact absurd (Finset.mem_univ k) hk_mem
  have hstat : IsStationaryTimeSeries μ Z := by
    have hstat_id := isStationaryTimeSeries_lbMixtureMeasure n K hK_pos hb0 hb1
    refine ⟨hmapPath, fun len a b' ha hb' ↦ ?_⟩
    let proj : (Fin len → Fin K) → (Fin len → X × Y) := fun u i ↦ emb (u i)
    have hproj : Measurable proj := Measurable.of_discrete
    have h1 :
        (fun ω (i : Fin len) ↦ Z ω ⟨a + i.1, by omega⟩) =
          proj ∘ (fun (ω : Ω) (i : Fin len) ↦ ω ⟨a + i.1, by omega⟩) := rfl
    have h2 :
        (fun ω (i : Fin len) ↦ Z ω ⟨b' + i.1, by omega⟩) =
          proj ∘ (fun (ω : Ω) (i : Fin len) ↦ ω ⟨b' + i.1, by omega⟩) := rfl
    rw [h1, h2, ← Measure.map_map hproj Measurable.of_discrete,
      ← Measure.map_map hproj Measurable.of_discrete]
    exact congrArg (Measure.map proj) (hstat_id.2 len a b' ha hb')
  have hbeta0 : betaMixingCoeff μ Z 0 ≤ b / 2 := by
    have hbeta_id := betaMixingCoeff_lbMixtureMeasure_le n K 0 hK_pos hb0 hb1
    rw [betaMixingCoeff_def, Finset.fold_max_le]
    refine ⟨by linarith, fun k hk ↦ ?_⟩
    rw [Finset.mem_Icc] at hk
    rw [dite_eq_left hk]
    let f_pair : (Fin k → Fin K) × (Fin (n + 1 - (k + 0)) → Fin K) →
        (Fin k → X × Y) × (Fin (n + 1 - (k + 0)) → X × Y) :=
      Prod.map (fun u i ↦ emb (u i)) (fun v j ↦ emb (v j))
    have hf_pair : Measurable f_pair := Measurable.of_discrete
    have h_j :
        μ.map (fun ω ↦ (prefixBlock Z k (by omega) ω, suffixBlock Z k 0 (by omega) ω)) =
          (μ.map (fun ω ↦ (prefixBlock id k (by omega) ω, suffixBlock id k 0 (by omega) ω))).map
            f_pair := by
      rw [Measure.map_map hf_pair Measurable.of_discrete]
      rfl
    have h_pref :
        μ.map (prefixBlock Z k (by omega)) =
          (μ.map (prefixBlock id k (by omega))).map (fun u i ↦ emb (u i)) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl
    have h_suf :
        μ.map (suffixBlock Z k 0 (by omega)) =
          (μ.map (suffixBlock id k 0 (by omega))).map (fun v j ↦ emb (v j)) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl
    have h_p :
        (μ.map (prefixBlock Z k (by omega))).prod (μ.map (suffixBlock Z k 0 (by omega))) =
          ((μ.map (prefixBlock id k (by omega))).prod (μ.map (suffixBlock id k 0 (by omega)))).map
            f_pair := by
      rw [h_pref, h_suf, Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete]
    rw [h_j, h_p]
    exact (probTvDist_map_le hf_pair _ _).trans
      ((le_betaMixingCoeff μ id 0 k hk.1 hk.2).trans hbeta_id)
  have hmin :
      ((Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty fun τ ↦
        (τ.1 : ℝ) / ((n + 1 : ℕ) : ℝ) + 2 * betaMixingCoeff μ Z τ.1) ≤ b := by
    have h0 := Finset.inf'_le (f := fun τ : Fin (n + 1) ↦
      (τ.1 : ℝ) / ((n + 1 : ℕ) : ℝ) + 2 * betaMixingCoeff μ Z τ.1)
      (Finset.mem_univ (⟨0, by omega⟩ : Fin (n + 1)))
    dsimp only at h0
    simp only [Nat.cast_zero, zero_div, zero_add] at h0
    linarith
  let covEvent : Set Ω :=
    {ω : Ω |
      ((ω ⟨n, by omega⟩).1 : EReal) ≤
        finQuantile (fun i : Fin n ↦ ((ω ⟨i.1, by omega⟩).1 : ℝ))
          ((1 - α) * (1 + 1 / (n : ℝ)))}
  have hcov_eq :
      {ω : Ω |
        (Z ω ⟨n, by omega⟩).2 ∈
          memorylessConformalSet s₀ (fun i : Fin n ↦ Z ω ⟨i.1, by omega⟩) α
            (Z ω ⟨n, by omega⟩).1} = covEvent := by
    ext ω
    simp only [Set.mem_ofPred_eq, mem_memorylessConformalSet_iff, covEvent, Z, mapPath,
      Prod.mk.eta, hs₀_emb, EReal.coe_natCast]
  have _ := isProbabilityMeasure_cycMeasure n K hK_pos
  have _ := isProbabilityMeasure_unifPathMeasure n K hK_pos
  have h_cyc_le := cycMeasure_coverage_le n K hn hK_pos hα0 hm
  have h_tie_le := unifPathMeasure_tie_le n K hK_pos
  have h_dist_le := unifPathMeasure_cov_distinct_le n K hK_pos hα0 hα1 hm
  have h_unif_le :
      (unifPathMeasure n K).real covEvent ≤
        (1 - α) + ((n * (n + 1) : ℕ) : ℝ) / (2 * (K : ℝ)) := by
    have hsub :
        covEvent ⊆
          (covEvent ∩ {ω : Ω | Function.Injective ω}) ∪
            {ω : Ω | ¬ Function.Injective ω} := by
      intro ω hω
      by_cases hinj : Function.Injective ω
      · exact Or.inl ⟨hω, hinj⟩
      · exact Or.inr hinj
    calc (unifPathMeasure n K).real covEvent
      _ ≤ (unifPathMeasure n K).real
            ((covEvent ∩ {ω : Ω | Function.Injective ω}) ∪
              {ω : Ω | ¬ Function.Injective ω}) := measureReal_mono hsub
      _ ≤ (unifPathMeasure n K).real (covEvent ∩ {ω : Ω | Function.Injective ω}) +
            (unifPathMeasure n K).real {ω : Ω | ¬ Function.Injective ω} :=
          measureReal_union_le _ _
      _ ≤ (1 - α) + ((n * (n + 1) : ℕ) : ℝ) / (2 * (K : ℝ)) := add_le_add h_dist_le h_tie_le
  have h_mix_real :
      μ.real covEvent =
        (b / 4) * (cycMeasure n K hK_pos).real covEvent +
          (1 - b / 4) * (unifPathMeasure n K).real covEvent := by
    simp only [μ, lbMixtureMeasure, Measure.real, add_apply, smul_apply, smul_eq_mul]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  have hn_le_comb : (n : ℝ) / (K : ℝ) ≤ ((n * (n + 1) : ℕ) : ℝ) / (2 * (K : ℝ)) := by
    have hK_pos_r : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos
    have hnum : 2 * (n : ℝ) ≤ ((n * (n + 1) : ℕ) : ℝ) := by
      have : 2 * n ≤ n * (n + 1) := by nlinarith
      exact_mod_cast this
    rw [div_le_div_iff₀ hK_pos_r (by positivity)]
    nlinarith
  have h_cov_bound :
      μ.real covEvent ≤ (1 - b / 4) * (1 - α) + ((n * (n + 1) : ℕ) : ℝ) / (2 * (K : ℝ)) := by
    rw [h_mix_real]
    calc (b / 4) * (cycMeasure n K hK_pos).real covEvent +
          (1 - b / 4) * (unifPathMeasure n K).real covEvent
      _ ≤ (b / 4) * ((n : ℝ) / (K : ℝ)) +
            (1 - b / 4) * ((1 - α) + ((n * (n + 1) : ℕ) : ℝ) / (2 * (K : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left h_cyc_le (by linarith))
            (mul_le_mul_of_nonneg_left h_unif_le (by linarith))
      _ ≤ (b / 4) * (((n * (n + 1) : ℕ) : ℝ) / (2 * (K : ℝ))) +
            (1 - b / 4) * ((1 - α) + ((n * (n + 1) : ℕ) : ℝ) / (2 * (K : ℝ))) :=
          add_le_add (mul_le_mul_of_nonneg_left hn_le_comb (by linarith)) le_rfl
      _ = (1 - b / 4) * (1 - α) + ((n * (n + 1) : ℕ) : ℝ) / (2 * (K : ℝ)) := by ring
  refine ⟨Ω, inferInstance, μ, inferInstance, Z, s₀, hstat, hs₀, hmin, ?_⟩
  rw [hcov_eq]
  exact h_cov_bound

/-- Theorem 2 (`\label{thm:lb}`) for finite nonempty data spaces `\mathcal{X} \times \mathcal{Y}`:
achieves the exact finite-cardinality upper bound
`(1 - \frac{b}{4})(1 - \alpha) + \frac{n(n + 1)}{2|\mathcal{X} \times \mathcal{Y}|}`. -/
theorem pretrainedConformal_coverage_lowerBound_finite {n : ℕ} (hn : 1 ≤ n)
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {α b : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (h_int : ∃ m : ℤ, (m : ℝ) = (1 - α) * ((n + 1 : ℕ) : ℝ))
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Z : Ω → Fin (n + 1) → X × Y) (s₀ : X × Y → ℝ),
      IsStationaryTimeSeries μ Z ∧
      Measurable s₀ ∧
      ((Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty fun τ ↦
        (τ.1 : ℝ) / ((n + 1 : ℕ) : ℝ) + 2 * betaMixingCoeff μ Z τ.1) ≤ b ∧
      μ.real {ω : Ω |
        (Z ω ⟨n, by omega⟩).2 ∈
          memorylessConformalSet s₀ (fun i : Fin n ↦ Z ω ⟨i.1, by omega⟩) α
            (Z ω ⟨n, by omega⟩).1} ≤
        (1 - b / 4) * (1 - α) +
          ((n * (n + 1) : ℕ) : ℝ) / (2 * (Fintype.card (X × Y) : ℝ)) := by
  exact pretrainedConformal_coverage_lowerBound_of_emb hn Fintype.card_pos
    (Fintype.equivFin (X × Y)).symm.toEmbedding hα0 hα1 h_int hb0 hb1

/-- Infinite-space corollary of Theorem 2 (`\label{thm:lb}`): whenever `\mathcal{X} \times
\mathcal{Y}` is infinite, for every positive slack `\varepsilon > 0`, there exist a stationary
time series `\mathbf{Z}` and measurable pretrained score `s_0` with
`\min_{\tau \in \{0, \dots, n\}} \{\frac{\tau}{n + 1} + 2\beta(\tau)\} \le b` and
`\mathbb{P}\{Y_{n+1} \in \widehat{C}_n(X_{n+1})\} \le (1 - \frac{b}{4})(1 - \alpha) +
\varepsilon`. -/
theorem pretrainedConformal_coverage_lowerBound_infinite {n : ℕ} (hn : 1 ≤ n)
    {X Y : Type*} [Infinite (X × Y)] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    {α b ε : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (h_int : ∃ m : ℤ, (m : ℝ) = (1 - α) * ((n + 1 : ℕ) : ℝ))
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hε : 0 < ε) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (Z : Ω → Fin (n + 1) → X × Y) (s₀ : X × Y → ℝ),
      IsStationaryTimeSeries μ Z ∧
      Measurable s₀ ∧
      ((Finset.univ : Finset (Fin (n + 1))).inf' Finset.univ_nonempty fun τ ↦
        (τ.1 : ℝ) / ((n + 1 : ℕ) : ℝ) + 2 * betaMixingCoeff μ Z τ.1) ≤ b ∧
      μ.real {ω : Ω |
        (Z ω ⟨n, by omega⟩).2 ∈
          memorylessConformalSet s₀ (fun i : Fin n ↦ Z ω ⟨i.1, by omega⟩) α
            (Z ω ⟨n, by omega⟩).1} ≤
        (1 - b / 4) * (1 - α) + ε := by
  let K : ℕ := max 1 (Nat.ceil (((n * (n + 1) : ℕ) : ℝ) / (2 * ε)))
  have hK1 : 1 ≤ K := le_max_left 1 _
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hK_ge : ((n * (n + 1) : ℕ) : ℝ) / (2 * ε) ≤ (K : ℝ) := by
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hslack : ((n * (n + 1) : ℕ) : ℝ) / (2 * (K : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ (by positivity)).mp hK_ge
    linarith
  let emb : Fin K ↪ X × Y :=
    ⟨fun k ↦ Infinite.natEmbedding (X × Y) k.1, fun a b h ↦
      Fin.ext ((Infinite.natEmbedding (X × Y)).injective h)⟩
  obtain ⟨Ω, instΩ, μ, instμ, Z, s₀, hstat, hs₀, hmin, hcov⟩ :=
    pretrainedConformal_coverage_lowerBound_of_emb hn hK1 emb hα0 hα1 h_int hb0 hb1
  exact ⟨Ω, instΩ, μ, instμ, Z, s₀, hstat, hs₀, hmin, hcov.trans (by linarith)⟩

end LowerBound

section Counterexample

/-- Disproof of the zero-slack infinite-cardinality inequality (`main1.tex` line 358): on the
countably infinite space `\mathbb{N} \times \mathrm{PUnit}` with `n = 1`, `\alpha = 1/2`, and
`b = 0`, any stationary time series `Z` satisfying
`\min_{\tau \in \{0, 1\}} \{\frac{\tau}{2} + 2\beta(\tau)\} \le 0` has independent coordinates and
a positive tie probability, so for every score function `s_0 : \mathbb{N} \times \mathrm{PUnit}
\to \mathbb{R}`, the coverage probability strictly exceeds `(1 - \alpha) - \frac{1 - \alpha}{4} b
= 1/2`. -/
theorem infinite_space_zero_slack_counterexample :
    Infinite (ℕ × PUnit) ∧
    (∃ m : ℤ, (m : ℝ) = (1 - (1 : ℝ) / 2) * ((1 + 1 : ℕ) : ℝ)) ∧
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Z : Ω → Fin (1 + 1) → ℕ × PUnit),
      IsStationaryTimeSeries μ Z →
      ∀ (s₀ : ℕ × PUnit → ℝ),
        ((Finset.univ : Finset (Fin (1 + 1))).inf' Finset.univ_nonempty fun τ ↦
          (τ.1 : ℝ) / ((1 + 1 : ℕ) : ℝ) + 2 * betaMixingCoeff μ Z τ.1) ≤ 0 →
        (1 - (1 : ℝ) / 2) - ((1 - (1 : ℝ) / 2) / 4) * 0 <
          μ.real {ω : Ω |
            (Z ω ⟨1, by omega⟩).2 ∈
              memorylessConformalSet s₀ (fun i : Fin 1 ↦ Z ω ⟨i.1, by omega⟩) ((1 : ℝ) / 2)
                (Z ω ⟨1, by omega⟩).1} := by
  refine ⟨inferInstance, ⟨1, by norm_num⟩, ?_⟩
  intro Ω _ μ _ Z hstat s₀ hmin
  have hbeta0 : betaMixingCoeff μ Z 0 = 0 := by
    obtain ⟨τ, _, hτ_le⟩ := (Finset.inf'_le_iff Finset.univ_nonempty).mp hmin
    fin_cases τ
    · simp only [Nat.cast_zero, zero_div, zero_add] at hτ_le
      exact le_antisymm (by linarith) (betaMixingCoeff_nonneg μ Z 0)
    · have hb1 := betaMixingCoeff_nonneg μ Z 1
      simp only [Nat.cast_one] at hτ_le
      norm_num at hτ_le
      linarith
  let jointBlock : Ω → (Fin 1 → ℕ × PUnit) × (Fin 1 → ℕ × PUnit) :=
    fun ω ↦ (prefixBlock Z 1 (by omega) ω, suffixBlock Z 1 0 (by omega) ω)
  have hjoint_meas : Measurable jointBlock :=
    (measurable_prefixBlock hstat.1 1 (by omega)).prodMk
      (measurable_suffixBlock hstat.1 1 0 (by omega))
  have _ : IsProbabilityMeasure (μ.map jointBlock) :=
    (Measure.isProbabilityMeasure_map_iff hjoint_meas.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (μ.map (prefixBlock Z 1 (by omega))) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_prefixBlock hstat.1 1 (by omega)).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (μ.map (suffixBlock Z 1 0 (by omega))) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_suffixBlock hstat.1 1 0 (by omega)).aemeasurable).mpr inferInstance
  have htv0 :
      probTvDist (μ.map jointBlock)
        ((μ.map (prefixBlock Z 1 (by omega))).prod (μ.map (suffixBlock Z 1 0 (by omega)))) = 0 := by
    refine le_antisymm ?_ (probTvDist_nonneg _ _)
    have h := le_betaMixingCoeff μ Z 0 1 le_rfl (by omega)
    linarith
  have hblocks_eq :
      μ.map jointBlock =
        (μ.map (prefixBlock Z 1 (by omega))).prod (μ.map (suffixBlock Z 1 0 (by omega))) := by
    refine Measure.ext fun A hA ↦ ?_
    have habs := abs_measureReal_sub_le_probTvDist
      (μ := μ.map jointBlock)
      (ν := (μ.map (prefixBlock Z 1 (by omega))).prod (μ.map (suffixBlock Z 1 0 (by omega)))) hA
    rw [htv0] at habs
    have hreal_eq :
        (μ.map jointBlock).real A =
          ((μ.map (prefixBlock Z 1 (by omega))).prod
            (μ.map (suffixBlock Z 1 0 (by omega)))).real A :=
      sub_eq_zero.mp (abs_nonpos_iff.mp habs)
    exact (ENNReal.ofReal_toReal (measure_ne_top _ A)).symm.trans
      ((congrArg ENNReal.ofReal hreal_eq).trans (ENNReal.ofReal_toReal (measure_ne_top _ A)))
  let eval0 : (Fin 1 → ℕ × PUnit) → ℕ × PUnit := fun u ↦ u 0
  have heval0 : Measurable eval0 := Measurable.of_discrete
  have hpair_prod :
      μ.map (fun ω ↦ (Z ω 0, Z ω 1)) =
        (μ.map (fun ω ↦ Z ω 0)).prod (μ.map (fun ω ↦ Z ω 1)) := by
    have h1 :
        (fun ω ↦ (Z ω 0, Z ω 1)) = Prod.map eval0 eval0 ∘ jointBlock := by
      funext ω
      refine Prod.ext rfl ?_
      simp [eval0, jointBlock, suffixBlock_apply]
    have h2 : (fun ω ↦ Z ω 0) = eval0 ∘ prefixBlock Z 1 (by omega) := rfl
    have h3 : (fun ω ↦ Z ω 1) = eval0 ∘ suffixBlock Z 1 0 (by omega) := by
      funext ω; simp [eval0, suffixBlock_apply]
    rw [h1, h2, h3, ← Measure.map_map (heval0.prodMap heval0) hjoint_meas, hblocks_eq,
      ← Measure.map_prod_map _ _ heval0 heval0,
      ← Measure.map_map heval0 (measurable_prefixBlock hstat.1 1 (by omega)),
      ← Measure.map_map heval0 (measurable_suffixBlock hstat.1 1 0 (by omega))]
  let P : Measure (ℕ × PUnit) := μ.map (fun ω ↦ Z ω 0)
  have _ : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff
      ((measurable_pi_apply 0).comp hstat.1).aemeasurable).mpr inferInstance
  have hZ1_eq_P : μ.map (fun ω ↦ Z ω 1) = P := by
    have hst := hstat.2 1 1 0 (by omega) (by omega)
    have h_a : (fun ω (i : Fin 1) ↦ Z ω ⟨1 + i.1, by omega⟩) =
        (fun ω (_ : Fin 1) ↦ Z ω 1) := by
      funext ω i; fin_cases i; rfl
    have h_b : (fun ω (i : Fin 1) ↦ Z ω ⟨0 + i.1, by omega⟩) =
        (fun ω (_ : Fin 1) ↦ Z ω 0) := by
      funext ω i; fin_cases i; rfl
    rw [h_a, h_b] at hst
    have hm1 : Measurable (fun ω (_ : Fin 1) ↦ Z ω 1) :=
      Measurable.of_eval fun _ ↦ (measurable_pi_apply 1).comp hstat.1
    have hm0 : Measurable (fun ω (_ : Fin 1) ↦ Z ω 0) :=
      Measurable.of_eval fun _ ↦ (measurable_pi_apply 0).comp hstat.1
    have hmap_eval := congrArg (Measure.map eval0) hst
    rw [Measure.map_map heval0 hm1, Measure.map_map heval0 hm0] at hmap_eval
    exact hmap_eval
  let covSet : Set Ω := {ω : Ω |
    (Z ω ⟨1, by omega⟩).2 ∈
      memorylessConformalSet s₀ (fun i : Fin 1 ↦ Z ω ⟨i.1, by omega⟩) ((1 : ℝ) / 2)
        (Z ω ⟨1, by omega⟩).1}
  have hcov_eq :
      covSet = (fun ω ↦ (Z ω 0, Z ω 1)) ⁻¹' {p : (ℕ × PUnit) × (ℕ × PUnit) | s₀ p.2 ≤ s₀ p.1} := by
    ext ω
    simp only [covSet, Set.mem_ofPred_eq, mem_memorylessConformalSet_iff, Set.mem_preimage]
    have h_pt : (Z ω ⟨1, by omega⟩).1 = (Z ω 1).1 ∧ (Z ω ⟨1, by omega⟩).2 = (Z ω 1).2 :=
      ⟨rfl, rfl⟩
    rw [h_pt.1, h_pt.2, Prod.mk.eta]
    have hlvl : (1 - (1 : ℝ) / 2) * (1 + 1 / ((1 : ℕ) : ℝ)) = 1 := by norm_num
    rw [hlvl, le_finQuantile_iff (m := 1) le_rfl]
    simp only [Nat.cast_one, mul_one, Nat.ceil_one]
    constructor
    · intro hlt
      have hzero :
          (Finset.univ.filter fun i : Fin 1 ↦ s₀ (Z ω ⟨i.1, by omega⟩) < s₀ (Z ω 1)) = ∅ :=
        Finset.card_eq_zero.mp (by omega)
      rw [Finset.filter_eq_empty_iff] at hzero
      exact le_of_not_gt (hzero (Finset.mem_univ (0 : Fin 1)))
    · intro hle
      have hzero :
          (Finset.univ.filter fun i : Fin 1 ↦ s₀ (Z ω ⟨i.1, by omega⟩) < s₀ (Z ω 1)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro i _
        fin_cases i
        exact not_lt.mpr hle
      rw [hzero]
      simp
  let A : Set ((ℕ × PUnit) × (ℕ × PUnit)) := {p | s₀ p.2 ≤ s₀ p.1}
  let B : Set ((ℕ × PUnit) × (ℕ × PUnit)) := {p | s₀ p.1 ≤ s₀ p.2}
  let D : Set ((ℕ × PUnit) × (ℕ × PUnit)) := {p | s₀ p.1 = s₀ p.2}
  have hmeas_pair : Measurable (fun ω : Ω ↦ (Z ω 0, Z ω 1)) :=
    ((measurable_pi_apply 0).comp hstat.1).prodMk ((measurable_pi_apply 1).comp hstat.1)
  have hcov_real : μ.real covSet = (P.prod P).real A := by
    rw [hcov_eq, ← map_measureReal_apply hmeas_pair MeasurableSet.of_discrete, hpair_prod, hZ1_eq_P]
  have hAB_union : A ∪ B = Set.univ := by
    ext p
    simp only [A, B, Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact le_total (s₀ p.2) (s₀ p.1)
  have hAB_inter : A ∩ B = D := by
    ext p
    simp only [A, B, D, Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1, fun h ↦ ⟨h.ge, h.le⟩⟩
  have hA_eq_B : (P.prod P).real B = (P.prod P).real A := by
    calc (P.prod P).real B
      _ = (P.prod P).real (Prod.swap ⁻¹' A) := rfl
      _ = ((P.prod P).map Prod.swap).real A :=
          (map_measureReal_apply measurable_swap MeasurableSet.of_discrete).symm
      _ = (P.prod P).real A := by rw [Measure.prod_swap]
  have hsum_AB : 2 * (P.prod P).real A = 1 + (P.prod P).real D := by
    have hu := measureReal_union_add_inter (μ := P.prod P) (s := A) (t := B)
      MeasurableSet.of_discrete
    rw [hAB_union, hAB_inter, probReal_univ, hA_eq_B] at hu
    linarith
  have hex_atom : ∃ z₀ : ℕ × PUnit, P {z₀} ≠ 0 := by
    by_contra hall
    push Not at hall
    have huniv : (Set.univ : Set (ℕ × PUnit)) = ⋃ z : ℕ × PUnit, {z} := by
      ext z; simp
    have hzero : P Set.univ = 0 := by
      rw [huniv]
      exact measure_iUnion_null hall
    exact absurd hzero (by simp)
  rcases hex_atom with ⟨z₀, hz₀⟩
  have hz₀_pos : 0 < P.real {z₀} :=
    ENNReal.toReal_pos hz₀ (measure_ne_top P {z₀})
  have hD_pos : 0 < (P.prod P).real D := by
    have hsub : ({(z₀, z₀)} : Set ((ℕ × PUnit) × (ℕ × PUnit))) ⊆ D := by
      intro p hp
      rw [Set.mem_singleton_iff] at hp
      subst hp
      rfl
    have hmono := measureReal_mono (μ := P.prod P) hsub
    have hsing : (P.prod P).real {(z₀, z₀)} = P.real {z₀} * P.real {z₀} := by
      rw [← Set.singleton_prod_singleton, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
      rfl
    rw [hsing] at hmono
    exact lt_of_lt_of_le (mul_pos hz₀_pos hz₀_pos) hmono
  change (1 - (1 : ℝ) / 2) - ((1 - (1 : ℝ) / 2) / 4) * 0 < μ.real covSet
  rw [hcov_real]
  linarith

end Counterexample

end Papers.arxiv_2510_02471

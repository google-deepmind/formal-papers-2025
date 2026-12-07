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

public import PaperLib.Order.MobiusInversion.MaximalChainBound
public import Papers.arxiv_2509_01160.StepCoupling

import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Maximal Chain Distributions on the Boolean Cube

This file constructs the maximal-chain probability distribution `chainDist` on
`Fin (n + 1) → Finset (Fin n)` by Markov chaining of `couplingStepProb` across levels `0`
through `n`, proves its full characterization API (`chainDist_def`, `chainDist_singleton`,
`chainDist_real_singleton`, `chainDist_singleton_ne_zero_iff`, `chainDist_map_eval`,
`chainDist_map_pair`), deduces Lemma `\label{lem:distChain}` in both `Finset` and Boolean-cube
forms, and verifies a `Fin 3` asymmetric domain witness.

## Main declarations

- **Maximal chain distribution (`lem:distChain`)**:
  - `Papers.arxiv_2509_01160.chainDist`, `Papers.arxiv_2509_01160.chainDist_def`,
    `Papers.arxiv_2509_01160.isFiniteMeasure_chainDist`,
    `Papers.arxiv_2509_01160.chainDist_singleton`,
    `Papers.arxiv_2509_01160.chainDist_real_singleton`,
    `Papers.arxiv_2509_01160.chainDist_singleton_ne_zero_spec`,
    `Papers.arxiv_2509_01160.chainDist_singleton_ne_zero_iff`,
    `Papers.arxiv_2509_01160.isProbabilityMeasure_chainDist`,
    `Papers.arxiv_2509_01160.chainDist_maximalChain_measure_eq_one`,
    `Papers.arxiv_2509_01160.chainDist_map_eval`,
    `Papers.arxiv_2509_01160.chainDist_map_pair`,
    `Papers.arxiv_2509_01160.exists_maximalChain_dist_finset`,
    `Papers.arxiv_2509_01160.exists_maximalChain_dist`.
- **Non-vacuity witness**:
  - `Papers.arxiv_2509_01160.chainCoupling_fin3_witness`.

## Source correspondence

- `main.tex`:
  - `\label{lem:distChain}` (`191-202`, `317-321`): `chainDist`,
    `chainDist_maximalChain_measure_eq_one`, `chainDist_map_eval`, `chainDist_map_pair`,
    `exists_maximalChain_dist_finset`, and `exists_maximalChain_dist`.

## Formalization Notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2509_01160

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Finset NNReal ProbabilityTheory Papers.arxiv_2509_01160

/-! ### Maximal chain distribution and singleton API -/

section MaximalChainDist

/-- The probability distribution on maximal chains `(∅ = c₀ ⊂ c₁ ⊂ ... ⊂ cₙ = [n])` in
`Finset (Fin n)` induced by the one-step Markov transitions `couplingStepProb` of a probability
measure `P` on `Fin n → Bool`. -/
noncomputable def chainDist {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P] :
    Measure (Fin (n + 1) → Finset (Fin n)) :=
  ∑ c : Fin (n + 1) → Finset (Fin n),
    (if StrictMono c ∧ c 0 = ∅ ∧ ∀ i : Fin (n + 1), (c i).card = i.1 then
      ENNReal.ofReal (∏ k : Fin n, couplingStepProb P k.1 (c k.castSucc) (c k.succ))
    else 0) • Measure.dirac c

/-- Definitional unfolding of `Papers.arxiv_2509_01160.chainDist`. -/
theorem chainDist_def {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P] :
    chainDist P =
      ∑ c : Fin (n + 1) → Finset (Fin n),
        (if StrictMono c ∧ c 0 = ∅ ∧ ∀ i : Fin (n + 1), (c i).card = i.1 then
          ENNReal.ofReal (∏ k : Fin n, couplingStepProb P k.1 (c k.castSucc) (c k.succ))
        else 0) • Measure.dirac c :=
  rfl

/-- `chainDist P` is always a finite measure. -/
instance isFiniteMeasure_chainDist {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] :
    IsFiniteMeasure (chainDist P) :=
  ⟨by
    rw [chainDist_def, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ,
      tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun c _ ↦ by
      rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
      split_ifs
      · exact ENNReal.ofReal_lt_top
      · exact ENNReal.zero_lt_top⟩

/-- Exact `ℝ≥0∞`-singleton measure of `chainDist P`. -/
@[simp, grind =]
theorem chainDist_singleton {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (c : Fin (n + 1) → Finset (Fin n)) :
    chainDist P {c} =
      if StrictMono c ∧ c 0 = ∅ ∧ ∀ i : Fin (n + 1), (c i).card = i.1 then
        ENNReal.ofReal (∏ k : Fin n, couplingStepProb P k.1 (c k.castSucc) (c k.succ))
      else 0 := by
  rw [chainDist_def, ← Measure.sum_fintype, Measure.sum_apply _ (measurableSet_singleton c),
    tsum_fintype, Finset.sum_eq_single c]
  · rw [smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_singleton c), mul_one]
  · intro d _ hd
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton c),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hd), mul_zero]
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- Exact real singleton mass of `chainDist P`. -/
@[simp, grind =]
theorem chainDist_real_singleton {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (c : Fin (n + 1) → Finset (Fin n)) :
    (chainDist P).real {c} =
      if StrictMono c ∧ c 0 = ∅ ∧ ∀ i : Fin (n + 1), (c i).card = i.1 then
        ∏ k : Fin n, couplingStepProb P k.1 (c k.castSucc) (c k.succ)
      else 0 := by
  rw [measureReal_def, chainDist_singleton]
  split_ifs
  · exact ENNReal.toReal_ofReal (Finset.prod_nonneg fun k _ ↦ couplingStepProb_nonneg P k.1 _ _)
  · exact ENNReal.toReal_zero

/-- For any probability measure `P` on `Fin n → Bool`, every chain
`c : Fin (n + 1) → Finset (Fin n)` with positive probability under `chainDist P` is a strictly
monotone maximal chain from `∅` to `Finset.univ` with `(c i).card = i`. -/
theorem chainDist_singleton_ne_zero_spec {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] {c : Fin (n + 1) → Finset (Fin n)} (hc : chainDist P {c} ≠ 0) :
    StrictMono c ∧ c 0 = ∅ ∧ c (Fin.last n) = Finset.univ ∧
      (∀ i : Fin (n + 1), (c i).card = i.1) ∧
      PosetChain.IsMaximalChainIcc ∅ Finset.univ (Finset.univ.image c) := by
  have hcond : StrictMono c ∧ c 0 = ∅ ∧ ∀ i : Fin (n + 1), (c i).card = i.1 := by
    by_contra hnot
    apply hc
    rw [chainDist_singleton, ite_eq_right hnot]
  obtain ⟨hc_mono, hc_zero, hc_card⟩ := hcond
  have hc_univ : c (Fin.last n) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [hc_card (Fin.last n), Fin.val_last, Fintype.card_fin]
  refine ⟨hc_mono, hc_zero, hc_univ, hc_card, ?_⟩
  rw [PosetChain.isMaximalChainIcc_iff, PosetChain.mem_strictChainFinsetsIcc]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro s _
    exact Finset.mem_Icc.mpr ⟨Finset.empty_subset s, Finset.subset_univ s⟩
  · intro s hs t ht hne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hs) with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ht) with ⟨j, _, rfl⟩
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact Or.inl (hc_mono hij)
    · exact (hne rfl).elim
    · exact Or.inr (hc_mono hji)
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ 0, hc_zero⟩
  · exact Finset.mem_image.mpr ⟨Fin.last n, Finset.mem_univ (Fin.last n), hc_univ⟩
  · intro x _ hx_not hx_chain
    let i : Fin (n + 1) := ⟨x.card, Nat.lt_succ_of_le (by simpa using x.card_le_univ)⟩
    have hci_mem : c i ∈ Finset.univ.image c := Finset.mem_image_of_mem c (Finset.mem_univ i)
    have hne : x ≠ c i := fun h ↦ hx_not (h ▸ hci_mem)
    rcases hx_chain (Finset.mem_coe.mpr (Finset.mem_insert_self x _))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hci_mem)) hne with hlt | hgt
    · have hcard_lt : x.card < (c i).card := Finset.card_lt_card hlt
      rw [hc_card i] at hcard_lt
      exact (lt_irrefl x.card) hcard_lt
    · have hcard_lt : (c i).card < x.card := Finset.card_lt_card hgt
      rw [hc_card i] at hcard_lt
      exact (lt_irrefl x.card) hcard_lt

/-- For a probability measure `P` on `Fin n → Bool` satisfying `IsNontrivialProductMeasure P`,
`chainDist P {c} ≠ 0` if and only if `c` is a strictly monotone maximal chain from `∅` to
`Finset.univ` with `(c i).card = i`. -/
theorem chainDist_singleton_ne_zero_iff {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (c : Fin (n + 1) → Finset (Fin n)) :
    chainDist P {c} ≠ 0 ↔
      StrictMono c ∧ c 0 = ∅ ∧ c (Fin.last n) = Finset.univ ∧
        (∀ i : Fin (n + 1), (c i).card = i.1) ∧
        PosetChain.IsMaximalChainIcc ∅ Finset.univ (Finset.univ.image c) := by
  refine ⟨chainDist_singleton_ne_zero_spec, fun hc ↦ ?_⟩
  obtain ⟨hc_mono, hc_zero, _, hc_card, _⟩ := hc
  rw [chainDist_singleton, ite_eq_left ⟨hc_mono, hc_zero, hc_card⟩, ne_eq, ENNReal.ofReal_eq_zero,
    not_le]
  refine Finset.prod_pos fun k _ ↦ couplingStepProb_pos hP k.2 ⟨?_, ?_, ?_⟩
  · exact hc_mono k.castSucc_lt_succ
  · rw [hc_card k.castSucc, Fin.val_castSucc]
  · rw [hc_card k.succ, Fin.val_succ]

end MaximalChainDist

/-! ### Prefix Markov construction and marginal proofs -/

section PrefixPMF

private lemma isProbDist_couplingStepProb {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {ℓ : ℕ} (hℓ : ℓ < n) {s : Finset (Fin n)} (hs : s.card = ℓ) :
    IsProbDist (couplingStepProb P ℓ s) :=
  isProbDist_iff.mpr ⟨couplingStepProb_nonneg P ℓ s,
    sum_couplingStepProb_eq_one hP hindep hℓ hs⟩

private noncomputable def chainStepKernel {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    (ℓ : ℕ) (hℓ : ℓ < n) (s : Finset (Fin n)) : PMF (Finset (Fin n)) :=
  if hs : s.card = ℓ then (isProbDist_couplingStepProb hP hindep hℓ hs).toPMF
  else PMF.pure ∅

private lemma chainStepKernel_apply {n : ℕ} {P : Measure (Fin n → Bool)} [IsProbabilityMeasure P]
    (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {ℓ : ℕ} (hℓ : ℓ < n) {s : Finset (Fin n)} (hs : s.card = ℓ) (s' : Finset (Fin n)) :
    chainStepKernel P hP hindep ℓ hℓ s s' = ENNReal.ofReal (couplingStepProb P ℓ s s') := by
  rw [chainStepKernel, dite_eq_left hs, IsProbDist.toPMF_apply]

private lemma bind_chainStepKernel_levelDist {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {ℓ : ℕ} (hℓ : ℓ < n) :
    have _ : IsProbabilityMeasure (levelDist P ℓ) :=
      isProbabilityMeasure_levelDist hP hindep hℓ.le
    have _ : IsProbabilityMeasure (levelDist P (ℓ + 1)) :=
      isProbabilityMeasure_levelDist hP hindep hℓ
    (levelDist P ℓ).toPMF.bind (chainStepKernel P hP hindep ℓ hℓ) =
      (levelDist P (ℓ + 1)).toPMF := by
  have _ : IsProbabilityMeasure (levelDist P ℓ) :=
    isProbabilityMeasure_levelDist hP hindep hℓ.le
  have _ : IsProbabilityMeasure (levelDist P (ℓ + 1)) :=
    isProbabilityMeasure_levelDist hP hindep hℓ
  ext s'
  rw [PMF.bind_apply, tsum_fintype, Measure.toPMF_apply]
  have hsum :
      ∑ s : Finset (Fin n),
          (levelDist P ℓ).toPMF s * chainStepKernel P hP hindep ℓ hℓ s s' =
        ∑ s : Finset (Fin n),
          ENNReal.ofReal ((levelDist P ℓ).real {s} * couplingStepProb P ℓ s s') := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Measure.toPMF_apply]
    by_cases hs : s.card = ℓ
    · rw [chainStepKernel_apply hP hindep hℓ hs s',
        ← ENNReal.ofReal_toReal (measure_ne_top (levelDist P ℓ) _), ← measureReal_def,
        ← ENNReal.ofReal_mul measureReal_nonneg]
    · rw [levelDist_eq_zero_of_card_ne P hs, zero_mul, measureReal_def,
        levelDist_eq_zero_of_card_ne P hs, ENNReal.toReal_zero, zero_mul, ENNReal.ofReal_zero]
  rw [hsum, ← ENNReal.ofReal_sum_of_nonneg, sum_levelDist_mul_couplingStepProb hP hindep hℓ s',
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (levelDist P (ℓ + 1)) _)]
  intro s _
  exact mul_nonneg measureReal_nonneg (couplingStepProb_nonneg P ℓ s s')

private lemma stepCouplingDist_toPMF_eq {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {ℓ : ℕ} (hℓ : ℓ < n) :
    have _ : IsProbabilityMeasure (levelDist P ℓ) :=
      isProbabilityMeasure_levelDist hP hindep hℓ.le
    have _ : IsProbabilityMeasure (stepCouplingDist P ℓ) :=
      isProbabilityMeasure_stepCouplingDist P hP hindep hℓ
    (levelDist P ℓ).toPMF.bind
        (fun s ↦ (chainStepKernel P hP hindep ℓ hℓ s).map (fun s' ↦ (s, s'))) =
      (stepCouplingDist P ℓ).toPMF := by
  have _ : IsProbabilityMeasure (levelDist P ℓ) :=
    isProbabilityMeasure_levelDist hP hindep hℓ.le
  have _ : IsProbabilityMeasure (stepCouplingDist P ℓ) :=
    isProbabilityMeasure_stepCouplingDist P hP hindep hℓ
  ext ⟨s, s'⟩
  rw [PMF.bind_apply, tsum_fintype, Measure.toPMF_apply, stepCouplingDist_singleton,
    Finset.sum_eq_single s]
  · rw [Measure.toPMF_apply, PMF.map_apply, tsum_fintype, Finset.sum_eq_single s']
    · simp only [↓reduceIte]
      by_cases hs : s.card = ℓ
      · rw [chainStepKernel_apply hP hindep hℓ hs s',
          ← ENNReal.ofReal_toReal (measure_ne_top (levelDist P ℓ) _), ← measureReal_def,
          ← ENNReal.ofReal_mul measureReal_nonneg]
      · rw [levelDist_eq_zero_of_card_ne P hs, zero_mul, measureReal_def,
          levelDist_eq_zero_of_card_ne P hs, ENNReal.toReal_zero, zero_mul, ENNReal.ofReal_zero]
    · intro s₂ _ hs₂
      rw [ite_eq_right (fun h ↦ hs₂ (Prod.mk.inj h).2.symm)]
    · intro h
      exact absurd (Finset.mem_univ s') h
  · intro s₁ _ hs₁
    have hzero : ((chainStepKernel P hP hindep ℓ hℓ s₁).map (fun s₂ ↦ (s₁, s₂))) (s, s') = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      exact Finset.sum_eq_zero fun s₂ _ ↦ ite_eq_right (fun h ↦ hs₁ (Prod.mk.inj h).1.symm)
    rw [hzero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ s) h

private noncomputable def snocChain {k n : ℕ} (c : Fin (k + 1) → Finset (Fin n))
    (s' : Finset (Fin n)) : Fin (k + 2) → Finset (Fin n) :=
  Fin.snoc (α := fun _ ↦ Finset (Fin n)) c s'

private lemma snocChain_castSucc {k n : ℕ} (c : Fin (k + 1) → Finset (Fin n))
    (s' : Finset (Fin n)) (j : Fin (k + 1)) :
    snocChain c s' j.castSucc = c j :=
  Fin.snoc_castSucc (α := fun _ ↦ Finset (Fin n)) s' c j

private lemma snocChain_last {k n : ℕ} (c : Fin (k + 1) → Finset (Fin n))
    (s' : Finset (Fin n)) :
    snocChain c s' (Fin.last (k + 1)) = s' :=
  Fin.snoc_last (α := fun _ ↦ Finset (Fin n)) s' c

private noncomputable def chainPrefixPMF {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P) :
    ∀ k : ℕ, k ≤ n → PMF (Fin (k + 1) → Finset (Fin n))
  | 0, _ => PMF.pure (fun (_ : Fin 1) ↦ ∅)
  | k + 1, hk =>
      (chainPrefixPMF P hP hindep k (Nat.le_of_lt hk)).bind fun c ↦
        (chainStepKernel P hP hindep k hk (c ⟨k, Nat.lt_succ_self k⟩)).map (snocChain c)

private lemma chainPrefixPMF_apply {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P) :
    ∀ (k : ℕ) (hk : k ≤ n) (c : Fin (k + 1) → Finset (Fin n)),
      chainPrefixPMF P hP hindep k hk c =
        if StrictMono c ∧ c 0 = ∅ ∧ ∀ i : Fin (k + 1), (c i).card = i.1 then
          ENNReal.ofReal (∏ j : Fin k, couplingStepProb P j.1 (c j.castSucc) (c j.succ))
        else 0
  | 0, _, c => by
      have hc0 : (c = fun (_ : Fin 1) ↦ ∅) ↔ c 0 = ∅ := by
        refine ⟨fun h ↦ by simp [h], fun h ↦ funext fun i ↦ ?_⟩
        rw [Fin.eq_zero i]
        exact h
      by_cases hzero : c 0 = ∅
      · have hcond : StrictMono c ∧ c 0 = ∅ ∧ ∀ i : Fin 1, (c i).card = i.1 :=
          ⟨fun i j hij ↦ absurd hij (by omega), hzero,
            fun i ↦ by rw [Fin.eq_zero i, hzero]; rfl⟩
        have hceq : c = fun (_ : Fin 1) ↦ ∅ := hc0.mpr hzero
        rw [chainPrefixPMF, ite_eq_left hcond, hceq]
        simp
      · have hnot : ¬ (StrictMono c ∧ c 0 = ∅ ∧ ∀ i : Fin 1, (c i).card = i.1) :=
          fun h ↦ hzero h.2.1
        have hcne : c ≠ fun (_ : Fin 1) ↦ ∅ := fun h ↦ hzero (hc0.mp h)
        rw [chainPrefixPMF, ite_eq_right hnot, PMF.pure_apply, ite_eq_right hcne]
  | k + 1, hk, c' => by
      let c₀ : Fin (k + 1) → Finset (Fin n) := fun i ↦ c' i.castSucc
      let s' : Finset (Fin n) := c' (Fin.last (k + 1))
      have hsnoc : snocChain c₀ s' = c' := by
        funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · exact snocChain_last c₀ s'
        · exact snocChain_castSucc c₀ s' j
      have hstep_val :
          chainPrefixPMF P hP hindep (k + 1) hk c' =
            chainPrefixPMF P hP hindep k (Nat.le_of_lt hk) c₀ *
              chainStepKernel P hP hindep k hk (c₀ ⟨k, Nat.lt_succ_self k⟩) s' := by
        rw [chainPrefixPMF, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single c₀]
        · rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single s']
          · rw [ite_eq_left hsnoc.symm]
          · intro u _ hu
            refine ite_eq_right fun heq ↦ False.elim (hu ?_)
            have hlast := congrArg (fun f : Fin (k + 2) → Finset (Fin n) ↦ f (Fin.last (k + 1)))
              heq
            rw [snocChain_last] at hlast
            exact hlast.symm
          · intro h
            exact absurd (Finset.mem_univ s') h
        · intro c _ hc
          have hmap0 :
              ((chainStepKernel P hP hindep k hk (c ⟨k, Nat.lt_succ_self k⟩)).map
                (snocChain c)) c' = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            refine Finset.sum_eq_zero fun u _ ↦ ite_eq_right fun heq ↦ ?_
            apply hc
            funext i
            have hi := congrArg (fun f : Fin (k + 2) → Finset (Fin n) ↦ f i.castSucc) heq
            rw [snocChain_castSucc] at hi
            exact hi.symm
          rw [hmap0, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ c₀) h
      rw [hstep_val, chainPrefixPMF_apply hP hindep k (Nat.le_of_lt hk) c₀]
      by_cases hcond :
          StrictMono c' ∧ c' 0 = ∅ ∧ ∀ i : Fin (k + 1 + 1), (c' i).card = i.1
      · obtain ⟨hc'_mono, hc'_zero, hc'_card⟩ := hcond
        have hcond_c' :
            StrictMono c' ∧ c' 0 = ∅ ∧ ∀ i : Fin (k + 1 + 1), (c' i).card = i.1 :=
          ⟨hc'_mono, hc'_zero, hc'_card⟩
        have hcond0 : StrictMono c₀ ∧ c₀ 0 = ∅ ∧ ∀ i : Fin (k + 1), (c₀ i).card = i.1 :=
          ⟨fun _ _ hij ↦ hc'_mono (Fin.castSucc_lt_castSucc_iff.mpr hij), hc'_zero,
            fun i ↦ by simpa [c₀] using hc'_card i.castSucc⟩
        have hk_card : (c₀ ⟨k, Nat.lt_succ_self k⟩).card = k := hcond0.2.2 ⟨k, Nat.lt_succ_self k⟩
        rw [ite_eq_left hcond0, ite_eq_left hcond_c',
          chainStepKernel_apply hP hindep hk hk_card s',
          ← ENNReal.ofReal_mul (Finset.prod_nonneg fun j _ ↦ couplingStepProb_nonneg P j.1 _ _)]
        congr 1
        rw [Fin.prod_univ_castSucc]
        congr 1
      · rw [ite_eq_right hcond]
        by_cases hcond0 : StrictMono c₀ ∧ c₀ 0 = ∅ ∧ ∀ i : Fin (k + 1), (c₀ i).card = i.1
        · have hk_card : (c₀ ⟨k, Nat.lt_succ_self k⟩).card = k := hcond0.2.2 ⟨k, Nat.lt_succ_self k⟩
          have hnot_step :
              ¬ (c₀ ⟨k, Nat.lt_succ_self k⟩ ⊂ s' ∧
                  (c₀ ⟨k, Nat.lt_succ_self k⟩).card = k ∧ s'.card = k + 1) := by
            rintro ⟨hsub, _, hs'_card⟩
            apply hcond
            refine ⟨?_, hcond0.2.1, ?_⟩
            · intro i₁ i₂ hi
              induction i₂ using Fin.lastCases with
              | last =>
                rcases Fin.exists_castSucc_eq.mpr hi.ne with ⟨j₁, rfl⟩
                have hj₁_le : j₁ ≤ ⟨k, Nat.lt_succ_self k⟩ :=
                  Fin.le_def.mpr (Nat.lt_succ_iff.mp j₁.2)
                exact lt_of_le_of_lt (hcond0.1.monotone hj₁_le) hsub
              | cast j₂ =>
                have hi₁_lt : i₁.1 < j₂.1 := hi
                have hi₁_ne : i₁ ≠ Fin.last (k + 1) := by
                  intro h
                  rw [h, Fin.val_last] at hi₁_lt
                  omega
                rcases Fin.exists_castSucc_eq.mpr hi₁_ne with ⟨j₁, rfl⟩
                exact hcond0.1 hi₁_lt
            · intro i
              refine Fin.lastCases ?_ (fun j ↦ ?_) i
              · simpa [s'] using hs'_card
              · simpa [c₀] using hcond0.2.2 j
          rw [ite_eq_left hcond0, chainStepKernel_apply hP hindep hk hk_card s',
            couplingStepProb_eq_zero_of_not P k hnot_step, ENNReal.ofReal_zero, mul_zero]
        · rw [ite_eq_right hcond0, zero_mul]

private lemma chainPrefixPMF_map_eval {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P) :
    ∀ (k : ℕ) (hk : k ≤ n) (i : Fin (k + 1)),
      have _ : IsProbabilityMeasure (levelDist P i.1) :=
        isProbabilityMeasure_levelDist hP hindep (Nat.le_trans (Nat.lt_succ_iff.mp i.2) hk)
      (chainPrefixPMF P hP hindep k hk).map (fun c ↦ c i) = (levelDist P i.1).toPMF
  | 0, _, i => by
      obtain rfl : i = 0 := Fin.eq_zero i
      have h0 : P {z | cubeWeight z = 0} ≠ 0 :=
        hP.measure_cubeWeight_ne_zero hindep (Nat.zero_le n)
      have _ : IsProbabilityMeasure (levelDist P 0) :=
        isProbabilityMeasure_levelDist hP hindep (Nat.zero_le n)
      have hpmf0 : PMF.pure (∅ : Finset (Fin n)) = (levelDist P 0).toPMF := by
        symm
        rw [PMF.toPMF_eq_iff_toMeasure_eq, PMF.toMeasure_pure, levelDist_zero_eq_dirac P h0]
      rw [chainPrefixPMF]
      change (PMF.pure (fun (_ : Fin 1) ↦ (∅ : Finset (Fin n)))).bind
          (PMF.pure ∘ fun c ↦ c 0) = _
      rw [PMF.pure_bind]
      convert hpmf0 <;> rfl
  | k + 1, hk, i => by
      refine Fin.lastCases ?_ ?_ i
      · have hprobk : IsProbabilityMeasure (levelDist P k) :=
          isProbabilityMeasure_levelDist hP hindep (Nat.le_of_lt hk)
        have hprobk1 : IsProbabilityMeasure (levelDist P (k + 1)) :=
          isProbabilityMeasure_levelDist hP hindep hk
        have hlast_eq : (Fin.last (k + 1)).1 = k + 1 := Fin.val_last (k + 1)
        rw [chainPrefixPMF, PMF.map_bind]
        have hstep : (fun c : Fin (k + 1) → Finset (Fin n) ↦
            ((chainStepKernel P hP hindep k hk (c ⟨k, Nat.lt_succ_self k⟩)).map
              (snocChain c)).map (fun c' ↦ c' (Fin.last (k + 1)))) =
            fun c ↦ chainStepKernel P hP hindep k hk (c ⟨k, Nat.lt_succ_self k⟩) := by
          ext c s'
          rw [PMF.map_comp]
          have hid : (fun c' ↦ c' (Fin.last (k + 1))) ∘ snocChain c = id := by
            funext x
            exact snocChain_last c x
          rw [hid, PMF.map_id]
        rw [hstep]
        change ((chainPrefixPMF P hP hindep k (Nat.le_of_lt hk)).bind
            ((chainStepKernel P hP hindep k hk) ∘ fun c ↦ c ⟨k, Nat.lt_succ_self k⟩)) = _
        rw [← PMF.bind_map,
          chainPrefixPMF_map_eval hP hindep k (Nat.le_of_lt hk) ⟨k, Nat.lt_succ_self k⟩]
        have hbind := bind_chainStepKernel_levelDist hP hindep hk
        simpa [hlast_eq] using hbind
      · intro j
        have hval : (j.castSucc).1 = j.1 := Fin.val_castSucc j
        have hprobj : IsProbabilityMeasure (levelDist P j.1) :=
          isProbabilityMeasure_levelDist hP hindep
            (Nat.le_trans (Nat.lt_succ_iff.mp j.2) (Nat.le_of_lt hk))
        rw [chainPrefixPMF, PMF.map_bind]
        have hstep : (fun c : Fin (k + 1) → Finset (Fin n) ↦
            ((chainStepKernel P hP hindep k hk (c ⟨k, Nat.lt_succ_self k⟩)).map
              (snocChain c)).map (fun c' ↦ c' j.castSucc)) =
            fun c ↦ PMF.pure (c j) := by
          ext c s'
          rw [PMF.map_comp]
          have hconst : (fun c' ↦ c' j.castSucc) ∘ snocChain c = Function.const _ (c j) := by
            funext x
            exact snocChain_castSucc c x j
          rw [hconst, PMF.map_const]
        rw [hstep]
        change ((chainPrefixPMF P hP hindep k (Nat.le_of_lt hk)).bind
            (PMF.pure ∘ fun c ↦ c j)) = _
        rw [PMF.bind_pure_comp]
        simpa [hval] using chainPrefixPMF_map_eval hP hindep k (Nat.le_of_lt hk) j

private lemma chainPrefixPMF_map_pair {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P) :
    ∀ (m : ℕ) (hm : m ≤ n) {ℓ : ℕ} (hℓ : ℓ < m),
      have _ : IsProbabilityMeasure (stepCouplingDist P ℓ) :=
        isProbabilityMeasure_stepCouplingDist P hP hindep (lt_of_lt_of_le hℓ hm)
      (chainPrefixPMF P hP hindep m hm).map
          (fun c ↦ (c ⟨ℓ, Nat.lt_succ_of_lt hℓ⟩, c ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩)) =
        (stepCouplingDist P ℓ).toPMF
  | 0, _, _, hℓ => absurd hℓ (Nat.not_lt_zero _)
  | k + 1, hm, ℓ, hℓ => by
      have _ : IsProbabilityMeasure (stepCouplingDist P ℓ) :=
        isProbabilityMeasure_stepCouplingDist P hP hindep (lt_of_lt_of_le hℓ hm)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hℓ with hlt | rfl
      · rw [chainPrefixPMF, PMF.map_bind]
        have hstep : (fun c : Fin (k + 1) → Finset (Fin n) ↦
            ((chainStepKernel P hP hindep k hm (c ⟨k, Nat.lt_succ_self k⟩)).map
              (snocChain c)).map
              (fun c' ↦ (c' ⟨ℓ, Nat.lt_succ_of_lt hℓ⟩, c' ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩))) =
            fun c ↦ PMF.pure (c ⟨ℓ, Nat.lt_succ_of_lt hlt⟩, c ⟨ℓ + 1, Nat.succ_lt_succ hlt⟩) := by
          ext c p
          rw [PMF.map_comp]
          have hconst :
              (fun c' : Fin (k + 2) → Finset (Fin n) ↦
                  (c' ⟨ℓ, Nat.lt_succ_of_lt hℓ⟩, c' ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩)) ∘
                snocChain c =
                Function.const _ (c ⟨ℓ, Nat.lt_succ_of_lt hlt⟩,
                  c ⟨ℓ + 1, Nat.succ_lt_succ hlt⟩) := by
            funext x
            dsimp [Function.comp]
            congr 1
            · exact snocChain_castSucc c x ⟨ℓ, Nat.lt_succ_of_lt hlt⟩
            · exact snocChain_castSucc c x ⟨ℓ + 1, Nat.succ_lt_succ hlt⟩
          rw [hconst, PMF.map_const]
        rw [hstep]
        change ((chainPrefixPMF P hP hindep k (Nat.le_of_lt hm)).bind
            (PMF.pure ∘ fun c ↦
              (c ⟨ℓ, Nat.lt_succ_of_lt hlt⟩, c ⟨ℓ + 1, Nat.succ_lt_succ hlt⟩))) = _
        rw [PMF.bind_pure_comp]
        exact chainPrefixPMF_map_pair hP hindep k (Nat.le_of_lt hm) hlt
      · have hprobℓ : IsProbabilityMeasure (levelDist P ℓ) :=
          isProbabilityMeasure_levelDist hP hindep (Nat.le_of_lt hm)
        rw [chainPrefixPMF, PMF.map_bind]
        have hstep : (fun c : Fin (ℓ + 1) → Finset (Fin n) ↦
            ((chainStepKernel P hP hindep ℓ hm (c ⟨ℓ, Nat.lt_succ_self ℓ⟩)).map
              (snocChain c)).map
              (fun c' ↦ (c' ⟨ℓ, Nat.lt_succ_of_lt hℓ⟩, c' ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩))) =
            fun c ↦ (chainStepKernel P hP hindep ℓ hm (c ⟨ℓ, Nat.lt_succ_self ℓ⟩)).map
              (fun s' ↦ (c ⟨ℓ, Nat.lt_succ_self ℓ⟩, s')) := by
          ext c p
          rw [PMF.map_comp]
          have hfn :
              (fun c' : Fin (ℓ + 2) → Finset (Fin n) ↦
                  (c' ⟨ℓ, Nat.lt_succ_of_lt hℓ⟩, c' ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩)) ∘
                snocChain c =
                fun s' ↦ (c ⟨ℓ, Nat.lt_succ_self ℓ⟩, s') := by
            funext s'
            dsimp [Function.comp]
            congr 1
            · exact snocChain_castSucc c s' ⟨ℓ, Nat.lt_succ_self ℓ⟩
            · exact snocChain_last c s'
          rw [hfn]
        rw [hstep]
        change ((chainPrefixPMF P hP hindep ℓ (Nat.le_of_lt hm)).bind
            ((fun s ↦ (chainStepKernel P hP hindep ℓ hm s).map (fun s' ↦ (s, s'))) ∘
              fun c ↦ c ⟨ℓ, Nat.lt_succ_self ℓ⟩)) = _
        rw [← PMF.bind_map,
          chainPrefixPMF_map_eval hP hindep ℓ (Nat.le_of_lt hm) ⟨ℓ, Nat.lt_succ_self ℓ⟩]
        exact stepCouplingDist_toPMF_eq hP hindep hm

private lemma chainDist_eq_chainPrefixPMF_toMeasure {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P) :
    chainDist P = (chainPrefixPMF P hP hindep n le_rfl).toMeasure := by
  refine Measure.ext_of_singleton fun c ↦ ?_
  rw [chainDist_singleton, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c),
    chainPrefixPMF_apply hP hindep n le_rfl c]

end PrefixPMF

/-! ### Probability, maximal-chain support, and marginal theorems -/

section MaximalChainTheorems

/-- Under a non-trivial product measure `P`, `chainDist P` is a probability measure. -/
theorem isProbabilityMeasure_chainDist {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P) :
    IsProbabilityMeasure (chainDist P) := by
  rw [chainDist_eq_chainPrefixPMF_toMeasure hP hindep]
  infer_instance

/-- Under a non-trivial product probability measure `P` on `Fin n → Bool`, `chainDist P` assigns
measure `1` to the set of strictly monotone maximal chains from `∅` to `Finset.univ`. -/
theorem chainDist_maximalChain_measure_eq_one {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P) :
    chainDist P
      {c | StrictMono c ∧ c 0 = ∅ ∧ c (Fin.last n) = Finset.univ ∧
        (∀ i : Fin (n + 1), (c i).card = i.1) ∧
        PosetChain.IsMaximalChainIcc ∅ Finset.univ (Finset.univ.image c)} = 1 := by
  rw [chainDist_eq_chainPrefixPMF_toMeasure hP hindep,
    PMF.toMeasure_apply_eq_one_iff _ MeasurableSet.of_discrete]
  intro c hc
  rw [PMF.mem_support_iff, ← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c),
    ← chainDist_eq_chainPrefixPMF_toMeasure hP hindep] at hc
  exact chainDist_singleton_ne_zero_spec hc

/-- Under a non-trivial product probability measure `P` on `Fin n → Bool`, the `i`-th marginal of
`chainDist P` equals `levelDist P i.1`. -/
theorem chainDist_map_eval {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    (i : Fin (n + 1)) :
    (chainDist P).map (fun c ↦ c i) = levelDist P i.1 := by
  have hprob : IsProbabilityMeasure (levelDist P i.1) :=
    isProbabilityMeasure_levelDist hP hindep (Nat.lt_succ_iff.mp i.2)
  rw [chainDist_eq_chainPrefixPMF_toMeasure hP hindep,
    PMF.toMeasure_map _ (chainPrefixPMF P hP hindep n le_rfl) Measurable.of_discrete,
    chainPrefixPMF_map_eval hP hindep n le_rfl i, Measure.toPMF_toMeasure]

/-- Under a non-trivial product probability measure `P` on `Fin n → Bool` with `ℓ < n`, the
consecutive pair marginal `(c_ℓ, c_{ℓ+1})` of `chainDist P` equals `stepCouplingDist P ℓ`. -/
theorem chainDist_map_pair {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {ℓ : ℕ} (hℓ : ℓ < n) :
    (chainDist P).map
        (fun c ↦ (c ⟨ℓ, Nat.lt_succ_of_lt hℓ⟩, c ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩)) =
      stepCouplingDist P ℓ := by
  have hprob : IsProbabilityMeasure (stepCouplingDist P ℓ) :=
    isProbabilityMeasure_stepCouplingDist P hP hindep hℓ
  rw [chainDist_eq_chainPrefixPMF_toMeasure hP hindep,
    PMF.toMeasure_map _ (chainPrefixPMF P hP hindep n le_rfl) Measurable.of_discrete,
    chainPrefixPMF_map_pair hP hindep n le_rfl hℓ, Measure.toPMF_toMeasure]

/-- **Maximal chain distribution (`lem:distChain`, Finset form)**: for every non-trivial product
distribution `P` on `Fin n → Bool`, there exists a probability distribution `μ` on strictly monotone
maximal chains `∅ = c₀ ⊂ c₁ ⊂ ... ⊂ cₙ = [n]` in `Finset (Fin n)` such that for every
`i : Fin (n + 1)`, the `i`-th marginal of `μ` is `levelDist P i.1`. -/
theorem exists_maximalChain_dist_finset {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P) :
    ∃ μ : Measure (Fin (n + 1) → Finset (Fin n)),
      IsProbabilityMeasure μ ∧
      μ {c | StrictMono c ∧ c 0 = ∅ ∧ c (Fin.last n) = Finset.univ ∧
        (∀ i : Fin (n + 1), (c i).card = i.1) ∧
        PosetChain.IsMaximalChainIcc ∅ Finset.univ (Finset.univ.image c)} = 1 ∧
      ∀ i : Fin (n + 1), μ.map (fun c ↦ c i) = levelDist P i.1 :=
  ⟨chainDist P, isProbabilityMeasure_chainDist P hP hindep,
    chainDist_maximalChain_measure_eq_one P hP hindep, chainDist_map_eval P hP hindep⟩

/-- **Maximal chain distribution (`lem:distChain`, Boolean cube form)**: for every non-trivial
product distribution `P` on `Fin n → Bool`, there exists a probability distribution `μ` on maximal
chains `(fun _ ↦ false) = c₀ < c₁ < ... < cₙ = (fun _ ↦ true)` in `Fin n → Bool` such that for
every `i : Fin (n + 1)`, the `i`-th marginal of `μ` equals `P[|{z | cubeWeight z = i.1}]`. -/
theorem exists_maximalChain_dist {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P) :
    ∃ μ : Measure (Fin (n + 1) → Fin n → Bool),
      IsProbabilityMeasure μ ∧
      μ {c | StrictMono c ∧ c 0 = (fun _ ↦ false) ∧ c (Fin.last n) = (fun _ ↦ true) ∧
        (∀ i : Fin (n + 1), cubeWeight (c i) = i.1) ∧
        PosetChain.IsMaximalChainIcc ∅ Finset.univ
          (Finset.univ.image fun i ↦ BooleanFunction.boolSupport (c i))} =
        1 ∧
      ∀ i : Fin (n + 1), μ.map (fun c ↦ c i) = P[|{z | cubeWeight z = i.1}] := by
  let ψ : (Fin (n + 1) → Finset (Fin n)) → (Fin (n + 1) → Fin n → Bool) :=
    fun c i ↦ (BooleanFunction.boolSupportOrderIso (Fin n)).symm (c i)
  have hψ : Measurable ψ := Measurable.of_discrete
  have _ : IsProbabilityMeasure (chainDist P) := isProbabilityMeasure_chainDist P hP hindep
  refine ⟨(chainDist P).map ψ, inferInstance, ?_, ?_⟩
  · rw [Measure.map_apply hψ MeasurableSet.of_discrete]
    refine le_antisymm prob_le_one ?_
    rw [← chainDist_maximalChain_measure_eq_one P hP hindep]
    refine measure_mono fun c hc ↦ ?_
    rcases hc with ⟨hc_mono, hc_zero, hc_univ, hc_card, hc_max⟩
    refine ⟨fun i j hij ↦ ?_, ?_, ?_, fun i ↦ ?_, ?_⟩
    · exact ((BooleanFunction.boolSupportOrderIso (Fin n)).symm.lt_iff_lt).mpr (hc_mono hij)
    · ext j; simp [ψ, hc_zero]
    · ext j; simp [ψ, hc_univ]
    · simp [ψ, hc_card i]
    · simpa [ψ, boolSupport_symm_boolSupportOrderIso] using hc_max
  · intro i
    rw [Measure.map_map Measurable.of_discrete hψ]
    have hcomp : (fun c : Fin (n + 1) → Fin n → Bool ↦ c i) ∘ ψ =
        (BooleanFunction.boolSupportOrderIso (Fin n)).symm ∘ (fun c ↦ c i) := rfl
    rw [hcomp, ← Measure.map_map measurable_symm_boolSupportOrderIso Measurable.of_discrete,
      chainDist_map_eval P hP hindep i, levelDist_def,
      Measure.map_map measurable_symm_boolSupportOrderIso measurable_boolSupport]
    have hid : (BooleanFunction.boolSupportOrderIso (Fin n)).symm ∘ BooleanFunction.boolSupport =
        (id : (Fin n → Bool) → (Fin n → Bool)) :=
      funext (symm_boolSupportOrderIso_boolSupport (n := n))
    rw [hid, Measure.map_id]

end MaximalChainTheorems

/-! ### Domain-authentic non-vacuity witness -/

section Witnesses

/-- Domain-authentic non-vacuity witness on `Fin 3 → Bool` with asymmetric marginals
`p = ![1/2, 1/3, 1/4]`: verifies joint satisfiability of `IsNontrivialProductMeasure` and
coordinate independence, `#(maximalChainFinsetsIcc ∅ univ) = 6`, `chainDist` assigning measure `1`
to maximal chains, positive singleton probability `(chainDist P).real {c₀} > 0`, consecutive pair
marginal `(chainDist P).map (c 1, c 2) = stepCouplingDist P 1`, level-marginal preservation, and
exact level probabilities `6/11` and `1/2`. -/
theorem chainCoupling_fin3_witness :
    let p : Fin 3 → unitInterval :=
      ![⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨1 / 3, by norm_num, by norm_num⟩,
        ⟨1 / 4, by norm_num, by norm_num⟩]
    let P : Measure (Fin 3 → Bool) := Measure.pi fun j ↦ Ber(true, false, p j)
    let c₀ : Fin 4 → Finset (Fin 3) := ![∅, {0}, {0, 1}, Finset.univ]
    IsNontrivialProductMeasure P ∧
      iIndepFun (fun (j : Fin 3) (z : Fin 3 → Bool) ↦ z j) P ∧
      #(PosetChain.maximalChainFinsetsIcc (∅ : Finset (Fin 3)) Finset.univ) = 6 ∧
      chainDist P
        {c | Finset.univ.image c ∈
          PosetChain.maximalChainFinsetsIcc (∅ : Finset (Fin 3)) Finset.univ} = 1 ∧
      0 < (chainDist P).real {c₀} ∧
      (chainDist P).map (fun c ↦ (c 1, c 2)) = stepCouplingDist P 1 ∧
      (∀ i : Fin 4, (chainDist P).map (fun c ↦ c i) = levelDist P i.1) ∧
      (levelDist P 1).real {({0} : Finset (Fin 3))} = 6 / 11 ∧
      (levelDist P 2).real {({0, 1} : Finset (Fin 3))} = 1 / 2 ∧
      ((chainDist P).map (fun c ↦ c 1)).real {({0} : Finset (Fin 3))} = 6 / 11 ∧
      ((chainDist P).map (fun c ↦ c 2)).real {({0, 1} : Finset (Fin 3))} = 1 / 2 := by
  intro p P c₀
  have hindep : iIndepFun (fun (j : Fin 3) (z : Fin 3 → Bool) ↦ z j) P :=
    iIndepFun_eval_pi_boolBernoulliMeasure p
  have hp0 : (prodMarginalProb P 0 : ℝ) = 1 / 2 := by simp [P, p]
  have hp1 : (prodMarginalProb P 1 : ℝ) = 1 / 3 := by simp [P, p]
  have hp2 : (prodMarginalProb P 2 : ℝ) = 1 / 4 := by simp [P, p]
  have hP : IsNontrivialProductMeasure P := by
    rw [isNontrivialProductMeasure_iff]
    intro j
    have hpj : (prodMarginalProb P j : ℝ) = (p j : ℝ) := by simp [P]
    rw [hpj]
    fin_cases j <;> norm_num [p]
  have hq0 : prodOdds P 0 = 1 := by rw [prodOdds_def, hp0]; norm_num
  have hq1 : prodOdds P 1 = 1 / 2 := by rw [prodOdds_def, hp1]; norm_num
  have hq2 : prodOdds P 2 = 1 / 3 := by rw [prodOdds_def, hp2]; norm_num
  have hg1 : ((Finset.univ : Finset (Fin 3)).val.map (prodOdds P)).esymm 1 = 11 / 6 := by
    rw [esymm_map_prodOdds_one, Fin.sum_univ_three, hq0, hq1, hq2]
    norm_num
  have hg2 : ((Finset.univ : Finset (Fin 3)).val.map (prodOdds P)).esymm 2 = 1 := by
    rw [Finset.esymm_map_val,
      (by decide : (Finset.univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}}),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.prod_pair (by decide), Finset.prod_pair (by decide), Finset.prod_pair (by decide),
      hq0, hq1, hq2]
    norm_num
  have hL1 : (levelDist P 1).real {({0} : Finset (Fin 3))} = 6 / 11 := by
    rw [levelDist_real_singleton_eq_div_esymm hP hindep,
      ite_eq_left (by decide : ({0} : Finset (Fin 3)).card = 1),
      Finset.prod_singleton, hq0, hg1]
    norm_num
  have hL2 : (levelDist P 2).real {({0, 1} : Finset (Fin 3))} = 1 / 2 := by
    rw [levelDist_real_singleton_eq_div_esymm hP hindep,
      ite_eq_left (by decide : ({0, 1} : Finset (Fin 3)).card = 2),
      Finset.prod_pair (by decide), hq0, hq1, hg2]
    norm_num
  have _ : IsProbabilityMeasure (chainDist P) := isProbabilityMeasure_chainDist P hP hindep
  have hchain : chainDist P
      {c | Finset.univ.image c ∈
        PosetChain.maximalChainFinsetsIcc (∅ : Finset (Fin 3)) Finset.univ} = 1 := by
    refine le_antisymm prob_le_one ?_
    rw [← chainDist_maximalChain_measure_eq_one P hP hindep]
    refine measure_mono fun c hc ↦ ?_
    rw [Set.mem_ofPred_eq, PosetChain.mem_maximalChainFinsetsIcc]
    exact hc.2.2.2.2
  have hc0_mono : StrictMono c₀ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (dsimp [c₀]; decide)
  have hc0_card : ∀ i : Fin 4, (c₀ i).card = i.1 := by
    intro i
    fin_cases i <;> decide
  have hc0_pos : 0 < (chainDist P).real {c₀} := by
    rw [chainDist_real_singleton, ite_eq_left ⟨hc0_mono, rfl, hc0_card⟩]
    refine Finset.prod_pos fun k _ ↦ couplingStepProb_pos hP k.2 ⟨?_, ?_, ?_⟩
    · exact hc0_mono k.castSucc_lt_succ
    · rw [hc0_card k.castSucc, Fin.val_castSucc]
    · rw [hc0_card k.succ, Fin.val_succ]
  have hmap : ∀ i : Fin 4, (chainDist P).map (fun c ↦ c i) = levelDist P i.1 :=
    chainDist_map_eval P hP hindep
  refine ⟨hP, hindep, PosetChain.finset_fin3_maximalChain_witness.2.2.2.2.2.1,
    hchain, hc0_pos, chainDist_map_pair P hP hindep (ℓ := 1) (by decide),
    hmap, hL1, hL2, ?_, ?_⟩
  · rw [hmap 1]; exact hL1
  · rw [hmap 2]; exact hL2

end Witnesses

end Papers.arxiv_2509_01160

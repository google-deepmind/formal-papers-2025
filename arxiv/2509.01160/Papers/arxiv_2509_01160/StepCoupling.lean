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

public import Papers.arxiv_2509_01160.LevelDist

import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# One-Step Markov Level Couplings on the Boolean Cube

This file constructs the one-step Markov coupling `stepCouplingDist` between consecutive
Hamming-weight levels `ℓ` and `ℓ + 1` of a non-trivial product probability measure `P` on
`Fin n → Bool`, proves the algebraic row and column normalizations for `couplingKernelWeight`,
establishes the complete marginal, support, and singleton evaluation API for `stepCouplingDist`,
and proves Proposition `\label{prop:Probconst}` in both `Finset` and Boolean-cube forms.

## Main declarations

- **Coupling transition weights, step probabilities, and normalization identities**:
  - `Papers.arxiv_2509_01160.couplingKernelWeight`,
    `Papers.arxiv_2509_01160.couplingKernelWeight_def`,
    `Papers.arxiv_2509_01160.couplingKernelWeight_zero`,
    `Papers.arxiv_2509_01160.couplingKernelWeight_nonneg`,
    `Papers.arxiv_2509_01160.couplingKernelWeight_pos`,
    `Papers.arxiv_2509_01160.sum_compl_prodOdds_mul_couplingKernelWeight`,
    `Papers.arxiv_2509_01160.sum_couplingKernelWeight_erase`,
    `Papers.arxiv_2509_01160.couplingStepProb`,
    `Papers.arxiv_2509_01160.couplingStepProb_def`,
    `Papers.arxiv_2509_01160.couplingStepProb_nonneg`,
    `Papers.arxiv_2509_01160.couplingStepProb_pos`,
    `Papers.arxiv_2509_01160.couplingStepProb_eq_zero_of_not`.
- **One-step Markov level coupling (`prop:Probconst`)**:
  - `Papers.arxiv_2509_01160.stepCouplingDist`,
    `Papers.arxiv_2509_01160.stepCouplingDist_def`,
    `Papers.arxiv_2509_01160.isFiniteMeasure_stepCouplingDist`,
    `Papers.arxiv_2509_01160.stepCouplingDist_singleton`,
    `Papers.arxiv_2509_01160.stepCouplingDist_real_singleton`,
    `Papers.arxiv_2509_01160.stepCouplingDist_singleton_ne_zero_spec`,
    `Papers.arxiv_2509_01160.stepCouplingDist_singleton_ne_zero_iff`,
    `Papers.arxiv_2509_01160.isProbabilityMeasure_stepCouplingDist`,
    `Papers.arxiv_2509_01160.stepCouplingDist_support_measure_eq_one`,
    `Papers.arxiv_2509_01160.stepCouplingDist_map_fst`,
    `Papers.arxiv_2509_01160.stepCouplingDist_map_snd`,
    `Papers.arxiv_2509_01160.sum_couplingStepProb_eq_one`,
    `Papers.arxiv_2509_01160.sum_levelDist_mul_couplingStepProb`,
    `Papers.arxiv_2509_01160.exists_levelStep_coupling_finset`,
    `Papers.arxiv_2509_01160.exists_levelStep_coupling`.

## Source correspondence

- `main.tex`:
  - `\label{prop:Probconst}` (`234-312`): `couplingKernelWeight` (`h_{s,j}`), row normalization
    `sum_compl_prodOdds_mul_couplingKernelWeight`, column normalization
    `sum_couplingKernelWeight_erase`, step transition probability `couplingStepProb`, coupling
    measure `stepCouplingDist`, `exists_levelStep_coupling_finset`, and
    `exists_levelStep_coupling`.

## Formalization Notes

None for this module.
-/

@[expose] public section

namespace Papers.arxiv_2509_01160

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Finset NNReal ProbabilityTheory Papers.arxiv_2509_01160

/-! ### Coupling kernel weights, normalization identities, and step probabilities -/

section CouplingKernelWeight

/-- Transition weight `h_{s, j}` entering the one-step Markov coupling from level `ℓ` to level
`ℓ + 1` of a probability measure `P` on `Fin n → Bool`. -/
noncomputable def couplingKernelWeight {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] (ℓ : ℕ) (s : Finset (Fin n)) (j : Fin n) : ℝ :=
  if ℓ = 0 then 1 else
    ∑ t ∈ ((Finset.univ : Finset (Fin n)).powersetCard ℓ).filter (j ∉ ·),
      (∏ a ∈ t, prodOdds P a) / (1 + ((s \ t).card : ℝ))

/-- Definitional unfolding of `Papers.arxiv_2509_01160.couplingKernelWeight`. -/
theorem couplingKernelWeight_def {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (ℓ : ℕ) (s : Finset (Fin n)) (j : Fin n) :
    couplingKernelWeight P ℓ s j =
      if ℓ = 0 then 1 else
        ∑ t ∈ ((Finset.univ : Finset (Fin n)).powersetCard ℓ).filter (j ∉ ·),
          (∏ a ∈ t, prodOdds P a) / (1 + ((s \ t).card : ℝ)) :=
  rfl

/-- At level `0`, `couplingKernelWeight P 0 s j = 1`. -/
@[simp]
theorem couplingKernelWeight_zero {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (s : Finset (Fin n)) (j : Fin n) :
    couplingKernelWeight P 0 s j = 1 :=
  ite_eq_left rfl

/-- `couplingKernelWeight P ℓ s j` is always nonnegative. -/
theorem couplingKernelWeight_nonneg {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (ℓ : ℕ) (s : Finset (Fin n)) (j : Fin n) :
    0 ≤ couplingKernelWeight P ℓ s j := by
  rw [couplingKernelWeight_def]
  split_ifs
  · exact zero_le_one
  · refine Finset.sum_nonneg fun t _ ↦ ?_
    exact div_nonneg (Finset.prod_nonneg fun a _ ↦ prodOdds_nonneg P a) (by positivity)

/-- For a probability measure `P` satisfying `IsNontrivialProductMeasure P`,
`couplingKernelWeight P ℓ s j` is strictly positive for every `ℓ < n`. -/
theorem couplingKernelWeight_pos {n : ℕ} {P : Measure (Fin n → Bool)} [IsProbabilityMeasure P]
    (hP : IsNontrivialProductMeasure P) {ℓ : ℕ} (hℓ : ℓ < n) (s : Finset (Fin n)) (j : Fin n) :
    0 < couplingKernelWeight P ℓ s j := by
  rw [couplingKernelWeight_def]
  split_ifs with h0
  · exact zero_lt_one
  · have hle : ℓ ≤ (Finset.univ.erase j : Finset (Fin n)).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hle
    have ht_mem : t ∈ ((Finset.univ : Finset (Fin n)).powersetCard ℓ).filter (j ∉ ·) := by
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨Finset.subset_univ t, ht_card⟩, fun hj ↦ (Finset.mem_erase.mp (ht_sub hj)).1 rfl⟩
    refine Finset.sum_pos (fun u _ ↦ ?_) ⟨t, ht_mem⟩
    exact div_pos (Finset.prod_pos fun a _ ↦ hP.prodOdds_pos a) (by positivity)

/-- Row normalization identity for `couplingKernelWeight`: for any probability measure `P` on
`Fin n → Bool` and any subset `s` of size `ℓ`, `∑ j ∈ sᶜ, q_j * h_{s, j} = g_{ℓ + 1}(q)`. -/
theorem sum_compl_prodOdds_mul_couplingKernelWeight {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] {ℓ : ℕ} {s : Finset (Fin n)} (hs : s.card = ℓ) :
    ∑ j ∈ sᶜ, prodOdds P j * couplingKernelWeight P ℓ s j =
      ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm (ℓ + 1) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
  · have hs0 : s = ∅ := Finset.card_eq_zero.mp hs
    rw [hs0, Finset.compl_empty, esymm_map_prodOdds_one]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [couplingKernelWeight_zero, mul_one]
  · have hℓ0 : ℓ ≠ 0 := hℓpos.ne'
    have hcard_diff : ∀ {t' : Finset (Fin n)}, t'.card = ℓ + 1 →
        (t' \ s).card = 1 + (s \ t').card := by
      intro t' ht'
      have h1 := Finset.card_sdiff_add_card_inter t' s
      have h2 := Finset.card_sdiff_add_card_inter s t'
      rw [Finset.inter_comm s t'] at h2
      omega
    have hlhs :
        ∑ j ∈ sᶜ, prodOdds P j * couplingKernelWeight P ℓ s j =
          ∑ p ∈ sᶜ.sigma (fun j ↦
              ((Finset.univ : Finset (Fin n)).powersetCard ℓ).filter (j ∉ ·)),
            prodOdds P p.1 * ((∏ a ∈ p.2, prodOdds P a) / (1 + ((s \ p.2).card : ℝ))) := by
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (Finset.sum_sigma' sᶜ
        (fun j ↦ ((Finset.univ : Finset (Fin n)).powersetCard ℓ).filter (j ∉ ·))
        (fun j t ↦ prodOdds P j * ((∏ a ∈ t, prodOdds P a) / (1 + ((s \ t).card : ℝ)))))
      rw [couplingKernelWeight_def, ite_eq_right hℓ0, Finset.mul_sum]
    have hrhs :
        ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm (ℓ + 1) =
          ∑ q ∈ ((Finset.univ : Finset (Fin n)).powersetCard (ℓ + 1)).sigma (fun t' ↦ t' \ s),
            (∏ a ∈ q.1, prodOdds P a) / ((q.1 \ s).card : ℝ) := by
      rw [Finset.esymm_map_val]
      refine (Finset.sum_congr rfl fun t' ht' ↦ ?_).trans (Finset.sum_sigma'
        ((Finset.univ : Finset (Fin n)).powersetCard (ℓ + 1))
        (fun t' ↦ t' \ s)
        (fun t' _ ↦ (∏ a ∈ t', prodOdds P a) / ((t' \ s).card : ℝ)))
      have ht'card : t'.card = ℓ + 1 := (Finset.mem_powersetCard.mp ht').2
      have hpos : 0 < (t' \ s).card := by
        have := hcard_diff ht'card
        omega
      have hne : ((t' \ s).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hne]
    rw [hlhs, hrhs]
    refine Finset.sum_nbij' (fun p ↦ ⟨insert p.1 p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1.erase q.2⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨j, t⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hj, ht⟩
      rcases Finset.mem_filter.mp ht with ⟨ht_pow, hjt⟩
      rw [Finset.mem_powersetCard] at ht_pow
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self j t, Finset.mem_compl.mp hj⟩⟩
      rw [Finset.card_insert_of_notMem hjt, ht_pow.2]
    · rintro ⟨t', j⟩ hq
      rcases Finset.mem_sigma.mp hq with ⟨ht', hj⟩
      rw [Finset.mem_powersetCard] at ht'
      rcases Finset.mem_sdiff.mp hj with ⟨hjt', hjs⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_compl.mpr hjs, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, Finset.notMem_erase j t'⟩⟩
      rw [Finset.card_erase_of_mem hjt', ht'.2, Nat.add_sub_cancel]
    · rintro ⟨j, t⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨_, ht⟩
      have hjt : j ∉ t := (Finset.mem_filter.mp ht).2
      ext <;> simp [Finset.erase_insert hjt]
    · rintro ⟨t', j⟩ hq
      rcases Finset.mem_sigma.mp hq with ⟨_, hj⟩
      have hjt' : j ∈ t' := (Finset.mem_sdiff.mp hj).1
      ext <;> simp [Finset.insert_erase hjt']
    · rintro ⟨j, t⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hj, ht⟩
      have hjs : j ∉ s := Finset.mem_compl.mp hj
      have hjt : j ∉ t := (Finset.mem_filter.mp ht).2
      have ht_card : t.card = ℓ := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
      have ht'_card : (insert j t).card = ℓ + 1 := by
        rw [Finset.card_insert_of_notMem hjt, ht_card]
      have hsdiff : s \ insert j t = s \ t := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_insert, not_or]
        exact ⟨fun ⟨ha1, _, ha3⟩ ↦ ⟨ha1, ha3⟩,
          fun ⟨ha1, ha3⟩ ↦ ⟨ha1, fun h ↦ hjs (h ▸ ha1), ha3⟩⟩
      have hden : (1 + ((s \ t).card : ℝ)) = ((insert j t \ s).card : ℝ) := by
        have hc := hcard_diff ht'_card
        rw [hsdiff] at hc
        exact_mod_cast hc.symm
      rw [mul_div_assoc', Finset.prod_insert hjt, hden]

/-- Column normalization identity for `couplingKernelWeight`: for any probability measure `P` on
`Fin n → Bool` and any subset `s'` of size `ℓ + 1`, `∑ j ∈ s', h_{s' \ {j}, j} = g_ℓ(q)`. -/
theorem sum_couplingKernelWeight_erase {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] {ℓ : ℕ} {s' : Finset (Fin n)} (hs' : s'.card = ℓ + 1) :
    ∑ j ∈ s', couplingKernelWeight P ℓ (s'.erase j) j =
      ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓpos
  · rw [Multiset.esymm_zero]
    have hsum : ∑ j ∈ s', couplingKernelWeight P 0 (s'.erase j) j = ∑ _j ∈ s', (1 : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ couplingKernelWeight_zero P (s'.erase j) j
    rw [hsum, Finset.sum_const, nsmul_eq_mul, mul_one, hs']
    norm_num
  · have hℓ0 : ℓ ≠ 0 := hℓpos.ne'
    have hlhs :
        ∑ j ∈ s', couplingKernelWeight P ℓ (s'.erase j) j =
          ∑ p ∈ s'.sigma (fun j ↦
              ((Finset.univ : Finset (Fin n)).powersetCard ℓ).filter (j ∉ ·)),
            (∏ a ∈ p.2, prodOdds P a) / (1 + (((s'.erase p.1) \ p.2).card : ℝ)) := by
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans (Finset.sum_sigma' s'
        (fun j ↦ ((Finset.univ : Finset (Fin n)).powersetCard ℓ).filter (j ∉ ·))
        (fun j t ↦ (∏ a ∈ t, prodOdds P a) / (1 + (((s'.erase j) \ t).card : ℝ))))
      rw [couplingKernelWeight_def, ite_eq_right hℓ0]
    have hrhs :
        ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm ℓ =
          ∑ q ∈ ((Finset.univ : Finset (Fin n)).powersetCard ℓ).sigma (fun t ↦ s' \ t),
            (∏ a ∈ q.1, prodOdds P a) / ((s' \ q.1).card : ℝ) := by
      rw [Finset.esymm_map_val]
      refine (Finset.sum_congr rfl fun t ht ↦ ?_).trans (Finset.sum_sigma'
        ((Finset.univ : Finset (Fin n)).powersetCard ℓ)
        (fun t ↦ s' \ t)
        (fun t _ ↦ (∏ a ∈ t, prodOdds P a) / ((s' \ t).card : ℝ)))
      have ht_card : t.card = ℓ := (Finset.mem_powersetCard.mp ht).2
      have hpos : 0 < (s' \ t).card := by
        have h1 := Finset.card_sdiff_add_card_inter s' t
        have h2 : (s' ∩ t).card ≤ t.card := Finset.card_le_card Finset.inter_subset_right
        omega
      have hne : ((s' \ t).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpos.ne'
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hne]
    rw [hlhs, hrhs]
    refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨j, t⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hj, ht⟩
      rcases Finset.mem_filter.mp ht with ⟨ht_pow, hjt⟩
      exact Finset.mem_sigma.mpr ⟨ht_pow, Finset.mem_sdiff.mpr ⟨hj, hjt⟩⟩
    · rintro ⟨t, j⟩ hq
      rcases Finset.mem_sigma.mp hq with ⟨ht, hj⟩
      rcases Finset.mem_sdiff.mp hj with ⟨hjs', hjt⟩
      exact Finset.mem_sigma.mpr ⟨hjs', Finset.mem_filter.mpr ⟨ht, hjt⟩⟩
    · rintro ⟨j, t⟩ _; rfl
    · rintro ⟨t, j⟩ _; rfl
    · rintro ⟨j, t⟩ hp
      rcases Finset.mem_sigma.mp hp with ⟨hj, ht⟩
      have hjt : j ∉ t := (Finset.mem_filter.mp ht).2
      have hj_diff : j ∈ s' \ t := Finset.mem_sdiff.mpr ⟨hj, hjt⟩
      have herase : (s'.erase j) \ t = (s' \ t).erase j := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_erase]
        tauto
      have hden : 1 + (((s'.erase j) \ t).card : ℝ) = ((s' \ t).card : ℝ) := by
        rw [herase]
        have hc := Finset.card_erase_add_one hj_diff
        exact_mod_cast (by omega : 1 + ((s' \ t).erase j).card = (s' \ t).card)
      rw [hden]

/-- One-step Markov transition probability from subset `s` at level `ℓ` to subset `s'` at level
`ℓ + 1` for a probability measure `P` on `Fin n → Bool`. -/
noncomputable def couplingStepProb {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (ℓ : ℕ) (s s' : Finset (Fin n)) : ℝ :=
  if s ⊂ s' ∧ s.card = ℓ ∧ s'.card = ℓ + 1 then
    (∑ j ∈ s' \ s, prodOdds P j * couplingKernelWeight P ℓ s j) /
      ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm (ℓ + 1)
  else 0

/-- Definitional unfolding of `Papers.arxiv_2509_01160.couplingStepProb`. -/
theorem couplingStepProb_def {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (ℓ : ℕ) (s s' : Finset (Fin n)) :
    couplingStepProb P ℓ s s' =
      if s ⊂ s' ∧ s.card = ℓ ∧ s'.card = ℓ + 1 then
        (∑ j ∈ s' \ s, prodOdds P j * couplingKernelWeight P ℓ s j) /
          ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm (ℓ + 1)
      else 0 :=
  rfl

/-- `couplingStepProb P ℓ s s'` is always nonnegative. -/
theorem couplingStepProb_nonneg {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (ℓ : ℕ) (s s' : Finset (Fin n)) :
    0 ≤ couplingStepProb P ℓ s s' := by
  rw [couplingStepProb_def]
  split_ifs
  · refine div_nonneg (Finset.sum_nonneg fun j _ ↦ ?_) ?_
    · exact mul_nonneg (prodOdds_nonneg P j) (couplingKernelWeight_nonneg P ℓ s j)
    · rw [Finset.esymm_map_val]
      exact Finset.sum_nonneg fun t _ ↦ Finset.prod_nonneg fun j _ ↦ prodOdds_nonneg P j
  · exact le_rfl

/-- For a probability measure `P` satisfying `IsNontrivialProductMeasure P` with `ℓ < n`, every
valid step `(s, s')` satisfying `s ⊂ s'`, `s.card = ℓ`, and `s'.card = ℓ + 1` has strictly positive
`couplingStepProb`. -/
theorem couplingStepProb_pos {n : ℕ} {P : Measure (Fin n → Bool)} [IsProbabilityMeasure P]
    (hP : IsNontrivialProductMeasure P) {ℓ : ℕ} (hℓ : ℓ < n) {s s' : Finset (Fin n)}
    (hs : s ⊂ s' ∧ s.card = ℓ ∧ s'.card = ℓ + 1) :
    0 < couplingStepProb P ℓ s s' := by
  rw [couplingStepProb_def, ite_eq_left hs]
  have hne : (s' \ s).Nonempty :=
    Finset.sdiff_nonempty.mpr fun hsub ↦ hs.1.ne (Finset.Subset.antisymm hs.1.subset hsub)
  refine div_pos (Finset.sum_pos (fun j _ ↦ ?_) hne) (esymm_map_prodOdds_pos hP hℓ)
  exact mul_pos (hP.prodOdds_pos j) (couplingKernelWeight_pos hP hℓ s j)

/-- Outside valid one-step transitions `s ⊂ s' ∧ s.card = ℓ ∧ s'.card = ℓ + 1`,
`couplingStepProb` vanishes. -/
theorem couplingStepProb_eq_zero_of_not {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] (ℓ : ℕ) {s s' : Finset (Fin n)}
    (hs : ¬ (s ⊂ s' ∧ s.card = ℓ ∧ s'.card = ℓ + 1)) :
    couplingStepProb P ℓ s s' = 0 := by
  rw [couplingStepProb_def, ite_eq_right hs]

end CouplingKernelWeight

/-! ### One-step Markov level coupling -/

section StepCoupling

private noncomputable def couplingStepKernelWeights {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] (ℓ : ℕ) (s : Finset (Fin n)) : Fin n → ℝ :=
  fun j ↦ if j ∈ sᶜ then
    prodOdds P j * couplingKernelWeight P ℓ s j /
      ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm (ℓ + 1)
  else 0

private lemma isProbDist_couplingStepKernelWeights {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P) {ℓ : ℕ} (hℓ : ℓ < n)
    {s : Finset (Fin n)} (hs : s.card = ℓ) :
    IsProbDist (couplingStepKernelWeights P ℓ s) := by
  have hg_pos : 0 < ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm (ℓ + 1) :=
    esymm_map_prodOdds_pos hP hℓ
  rw [isProbDist_iff]
  refine ⟨fun j ↦ ?_, ?_⟩
  · dsimp [couplingStepKernelWeights]
    split_ifs
    · exact div_nonneg (mul_nonneg (hP.prodOdds_pos j).le
        (couplingKernelWeight_pos hP hℓ s j).le) hg_pos.le
    · exact le_rfl
  · dsimp [couplingStepKernelWeights]
    rw [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div,
      sum_compl_prodOdds_mul_couplingKernelWeight P hs, div_self hg_pos.ne']

private noncomputable def couplingStepKernel {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P) (ℓ : ℕ) (hℓ : ℓ < n)
    (s : Finset (Fin n)) : PMF (Finset (Fin n)) :=
  if hs : s.card = ℓ then
    (isProbDist_couplingStepKernelWeights hP hℓ hs).toPMF.map (fun j ↦ insert j s)
  else
    PMF.pure ∅

private lemma couplingStepKernel_support_spec {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P) {ℓ : ℕ} (hℓ : ℓ < n)
    {s s' : Finset (Fin n)} (hs : s.card = ℓ)
    (hs' : s' ∈ (couplingStepKernel P hP ℓ hℓ s).support) :
    s ⊂ s' ∧ s'.card = ℓ + 1 := by
  rw [couplingStepKernel, dite_eq_left hs, PMF.mem_support_map_iff] at hs'
  rcases hs' with ⟨j, hj, rfl⟩
  rw [PMF.mem_support_iff, IsProbDist.toPMF_apply] at hj
  have hw_ne : couplingStepKernelWeights P ℓ s j ≠ 0 := by
    intro h0
    apply hj
    rw [h0, ENNReal.ofReal_zero]
  have hj_not : j ∉ s := by
    by_contra hjs
    apply hw_ne
    dsimp [couplingStepKernelWeights]
    rw [ite_eq_right (by simp [hjs])]
  exact ⟨Finset.ssubset_insert hj_not, by rw [Finset.card_insert_of_notMem hj_not, hs]⟩

private lemma couplingStepKernel_apply_eq_couplingStepProb {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P) {ℓ : ℕ} (hℓ : ℓ < n)
    {s : Finset (Fin n)} (hs : s.card = ℓ) (s' : Finset (Fin n)) :
    couplingStepKernel P hP ℓ hℓ s s' = ENNReal.ofReal (couplingStepProb P ℓ s s') := by
  by_cases hc : s ⊂ s' ∧ s'.card = ℓ + 1
  · rw [couplingStepProb_def, ite_eq_left ⟨hc.1, hs, hc.2⟩]
    rw [couplingStepKernel, dite_eq_left hs, PMF.map_apply, tsum_fintype]
    have hcard_one : (s' \ s).card = 1 := by
      rw [Finset.card_sdiff_of_subset hc.1.subset, hc.2, hs, Nat.add_sub_cancel_left]
    obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hcard_one
    have hj₀_mem : j₀ ∈ s' \ s := hj₀ ▸ Finset.mem_singleton_self j₀
    have hj₀_s' : j₀ ∈ s' := (Finset.mem_sdiff.mp hj₀_mem).1
    have hj₀_s : j₀ ∉ s := (Finset.mem_sdiff.mp hj₀_mem).2
    have hs'_eq : insert j₀ s = s' := by
      ext a
      simp only [Finset.mem_insert]
      constructor
      · rintro (rfl | ha)
        · exact hj₀_s'
        · exact hc.1.subset ha
      · intro ha
        by_cases has : a ∈ s
        · exact Or.inr has
        · have : a ∈ s' \ s := Finset.mem_sdiff.mpr ⟨ha, has⟩
          rw [hj₀, Finset.mem_singleton] at this
          exact Or.inl this
    rw [hj₀, Finset.sum_singleton, Finset.sum_eq_single j₀]
    · rw [ite_eq_left hs'_eq.symm, IsProbDist.toPMF_apply]
      dsimp [couplingStepKernelWeights]
      rw [ite_eq_left (Finset.mem_compl.mpr hj₀_s)]
    · intro j _ hne
      split_ifs with heq
      · exfalso
        by_cases hjs : j ∈ s
        · have hcard := congrArg Finset.card heq
          rw [Finset.insert_eq_of_mem hjs, hc.2, hs] at hcard
          omega
        · have hj_diff : j ∈ s' \ s := Finset.mem_sdiff.mpr ⟨heq ▸ Finset.mem_insert_self j s, hjs⟩
          rw [hj₀, Finset.mem_singleton] at hj_diff
          exact hne hj_diff
      · rfl
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  · have hnot_supp : s' ∉ (couplingStepKernel P hP ℓ hℓ s).support := by
      intro hsupp
      exact hc (couplingStepKernel_support_spec hP hℓ hs hsupp)
    rw [PMF.mem_support_iff, not_not] at hnot_supp
    have hnot : ¬ (s ⊂ s' ∧ s.card = ℓ ∧ s'.card = ℓ + 1) := fun h ↦ hc ⟨h.1, h.2.2⟩
    rw [hnot_supp, couplingStepProb_eq_zero_of_not P ℓ hnot, ENNReal.ofReal_zero]

private lemma bind_couplingStepKernel_levelDist {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {ℓ : ℕ} (hℓ : ℓ < n) :
    have _ : IsProbabilityMeasure (levelDist P ℓ) :=
      isProbabilityMeasure_levelDist hP hindep hℓ.le
    have _ : IsProbabilityMeasure (levelDist P (ℓ + 1)) :=
      isProbabilityMeasure_levelDist hP hindep hℓ
    (levelDist P ℓ).toPMF.bind (couplingStepKernel P hP ℓ hℓ) = (levelDist P (ℓ + 1)).toPMF := by
  have hprob0 : IsProbabilityMeasure (levelDist P ℓ) :=
    isProbabilityMeasure_levelDist hP hindep hℓ.le
  have hprob1 : IsProbabilityMeasure (levelDist P (ℓ + 1)) :=
    isProbabilityMeasure_levelDist hP hindep hℓ
  ext s'
  rw [PMF.bind_apply, tsum_fintype, Measure.toPMF_apply]
  simp_rw [Measure.toPMF_apply]
  by_cases hs' : s'.card = ℓ + 1
  · have hterm_zero : ∀ s : Finset (Fin n), s ∉ s'.image (s'.erase ·) →
        levelDist P ℓ {s} * couplingStepKernel P hP ℓ hℓ s s' = 0 := by
      intro s hs_not
      by_cases hcard : s.card = ℓ
      · rw [couplingStepKernel_apply_eq_couplingStepProb hP hℓ hcard s']
        by_cases hsub : s ⊆ s'
        · exfalso
          apply hs_not
          have hcard1 : (s' \ s).card = 1 := by
            rw [Finset.card_sdiff_of_subset hsub, hs', hcard, Nat.add_sub_cancel_left]
          obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hcard1
          have hj_s' : j ∈ s' := (Finset.mem_sdiff.mp (hj ▸ Finset.mem_singleton_self j)).1
          refine Finset.mem_image.mpr ⟨j, hj_s', ?_⟩
          refine Finset.ext fun a ↦ ?_
          simp only [Finset.mem_erase]
          constructor
          · rintro ⟨hna, has'⟩
            by_contra has
            have : a ∈ s' \ s := Finset.mem_sdiff.mpr ⟨has', has⟩
            rw [hj, Finset.mem_singleton] at this
            exact hna this
          · intro ha
            refine ⟨fun h ↦ ?_, hsub ha⟩
            subst h
            exact (Finset.mem_sdiff.mp (hj ▸ Finset.mem_singleton_self a)).2 ha
        · have hnot : ¬ (s ⊂ s' ∧ s.card = ℓ ∧ s'.card = ℓ + 1) :=
            fun h ↦ hsub h.1.subset
          rw [couplingStepProb_eq_zero_of_not P ℓ hnot, ENNReal.ofReal_zero, mul_zero]
      · rw [levelDist_eq_zero_of_card_ne P hcard, zero_mul]
    rw [← Finset.sum_subset (Finset.subset_univ (s'.image (s'.erase ·)))
      (fun s _ hs_not ↦ hterm_zero s hs_not)]
    have hinj : Set.InjOn (s'.erase ·) (s' : Set (Fin n)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      dsimp only at heq
      by_contra hne
      have h1 : j₁ ∈ s'.erase j₂ := Finset.mem_erase.mpr ⟨hne, hj₁⟩
      rw [← heq] at h1
      exact (Finset.mem_erase.mp h1).1 rfl
    rw [Finset.sum_image (fun j₁ hj₁ j₂ hj₂ heq ↦ hinj hj₁ hj₂ heq)]
    have hsum_eq :
        ∑ j ∈ s', levelDist P ℓ {s'.erase j} *
            couplingStepKernel P hP ℓ hℓ (s'.erase j) s' =
          ∑ j ∈ s', ENNReal.ofReal
            (((levelDist P ℓ).real {s'.erase j}) *
              (prodOdds P j * couplingKernelWeight P ℓ (s'.erase j) j /
                ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm (ℓ + 1))) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hcard_e : (s'.erase j).card = ℓ := by
        rw [Finset.card_erase_of_mem hj, hs', Nat.add_sub_cancel]
      have hsub_e : s'.erase j ⊂ s' := Finset.erase_ssubset hj
      have hsdiff_e : s' \ s'.erase j = {j} := by
        ext a
        simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
        exact ⟨fun ⟨ha, h⟩ ↦ by_contra fun hne ↦ h ⟨hne, ha⟩,
          fun ha ↦ by rcases ha with rfl; exact ⟨hj, fun ⟨hne, _⟩ ↦ hne rfl⟩⟩
      rw [couplingStepKernel_apply_eq_couplingStepProb hP hℓ hcard_e s', couplingStepProb_def,
        ite_eq_left ⟨hsub_e, hcard_e, hs'⟩, hsdiff_e, Finset.sum_singleton,
        ← ENNReal.ofReal_toReal (measure_ne_top (levelDist P ℓ) _), ← measureReal_def,
        ← ENNReal.ofReal_mul measureReal_nonneg]
    rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg]
    · have hg0_pos : 0 < ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm ℓ :=
        esymm_map_prodOdds_pos hP hℓ.le
      have hg1_pos : 0 < ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm (ℓ + 1) :=
        esymm_map_prodOdds_pos hP hℓ
      have hreal_sum :
          ∑ j ∈ s', (levelDist P ℓ).real {s'.erase j} *
              (prodOdds P j * couplingKernelWeight P ℓ (s'.erase j) j /
                ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm (ℓ + 1)) =
            (levelDist P (ℓ + 1)).real {s'} := by
        calc
          ∑ j ∈ s', (levelDist P ℓ).real {s'.erase j} *
              (prodOdds P j * couplingKernelWeight P ℓ (s'.erase j) j /
                ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm (ℓ + 1))
            = ∑ j ∈ s',
                ((∏ a ∈ s'.erase j, prodOdds P a) /
                  ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm ℓ) *
                  (prodOdds P j * couplingKernelWeight P ℓ (s'.erase j) j /
                    ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm (ℓ + 1)) := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hcard_e : (s'.erase j).card = ℓ := by
                rw [Finset.card_erase_of_mem hj, hs', Nat.add_sub_cancel]
              rw [levelDist_real_singleton_eq_div_esymm hP hindep ℓ (s'.erase j),
                ite_eq_left hcard_e]
          _ = ∑ j ∈ s',
                ((∏ a ∈ s', prodOdds P a) /
                  (((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm ℓ *
                    ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm (ℓ + 1))) *
                  couplingKernelWeight P ℓ (s'.erase j) j := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [← Finset.prod_erase_mul s' (prodOdds P) hj]
              ring
          _ = ((∏ a ∈ s', prodOdds P a) /
                (((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm ℓ *
                  ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm (ℓ + 1))) *
                ∑ j ∈ s', couplingKernelWeight P ℓ (s'.erase j) j := by
              rw [← Finset.mul_sum]
          _ = ((∏ a ∈ s', prodOdds P a) /
                (((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm ℓ *
                  ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm (ℓ + 1))) *
                ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm ℓ := by
              rw [sum_couplingKernelWeight_erase P hs']
          _ = (∏ a ∈ s', prodOdds P a) /
                ((Finset.univ : Finset (Fin n)).val.map (prodOdds P)).esymm (ℓ + 1) := by
              field_simp [hg0_pos.ne', hg1_pos.ne']
          _ = (levelDist P (ℓ + 1)).real {s'} := by
              rw [levelDist_real_singleton_eq_div_esymm hP hindep (ℓ + 1) s', ite_eq_left hs']
      rw [hreal_sum, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top (levelDist P (ℓ + 1)) _)]
    · intro j _
      exact mul_nonneg measureReal_nonneg (div_nonneg
        (mul_nonneg (hP.prodOdds_pos j).le (couplingKernelWeight_pos hP hℓ (s'.erase j) j).le)
        (esymm_map_prodOdds_pos hP hℓ).le)
  · rw [levelDist_eq_zero_of_card_ne P hs']
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    by_cases hs : s.card = ℓ
    · by_cases hsupp : s' ∈ (couplingStepKernel P hP ℓ hℓ s).support
      · exact absurd (couplingStepKernel_support_spec hP hℓ hs hsupp).2 hs'
      · rw [PMF.mem_support_iff, not_not] at hsupp
        rw [hsupp, mul_zero]
    · rw [levelDist_eq_zero_of_card_ne P hs, zero_mul]

private noncomputable def stepCouplingPMF {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    (ℓ : ℕ) (hℓ : ℓ < n) : PMF (Finset (Fin n) × Finset (Fin n)) :=
  have _ : IsProbabilityMeasure (levelDist P ℓ) :=
    isProbabilityMeasure_levelDist hP hindep hℓ.le
  (levelDist P ℓ).toPMF.bind fun s ↦ (couplingStepKernel P hP ℓ hℓ s).map (fun s' ↦ (s, s'))

/-- The one-step Markov coupling distribution on `Finset (Fin n) × Finset (Fin n)` between
levels `ℓ` and `ℓ + 1` of a probability measure `P` on `Fin n → Bool`. -/
noncomputable def stepCouplingDist {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (ℓ : ℕ) : Measure (Finset (Fin n) × Finset (Fin n)) :=
  ∑ c : Finset (Fin n) × Finset (Fin n),
    ENNReal.ofReal ((levelDist P ℓ).real {c.1} * couplingStepProb P ℓ c.1 c.2) • Measure.dirac c

/-- Definitional unfolding of `Papers.arxiv_2509_01160.stepCouplingDist`. -/
theorem stepCouplingDist_def {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (ℓ : ℕ) :
    stepCouplingDist P ℓ =
      ∑ c : Finset (Fin n) × Finset (Fin n),
        ENNReal.ofReal ((levelDist P ℓ).real {c.1} * couplingStepProb P ℓ c.1 c.2) •
          Measure.dirac c :=
  rfl

/-- `stepCouplingDist P ℓ` is always a finite measure. -/
instance isFiniteMeasure_stepCouplingDist {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] (ℓ : ℕ) :
    IsFiniteMeasure (stepCouplingDist P ℓ) :=
  ⟨by
    rw [stepCouplingDist_def, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ,
      tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun c _ ↦ by
      rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
      exact ENNReal.ofReal_lt_top⟩

/-- Exact `ℝ≥0∞`-singleton measure of `stepCouplingDist P ℓ`. -/
@[simp, grind =]
theorem stepCouplingDist_singleton {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (ℓ : ℕ) (c : Finset (Fin n) × Finset (Fin n)) :
    stepCouplingDist P ℓ {c} =
      ENNReal.ofReal ((levelDist P ℓ).real {c.1} * couplingStepProb P ℓ c.1 c.2) := by
  rw [stepCouplingDist_def, ← Measure.sum_fintype,
    Measure.sum_apply _ (measurableSet_singleton c), tsum_fintype, Finset.sum_eq_single c]
  · simp
  · intro d _ hd
    simp [Measure.dirac_apply' _ (measurableSet_singleton c), hd.symm]
  · intro h
    exact absurd (Finset.mem_univ c) h

/-- Exact real singleton mass of `stepCouplingDist P ℓ`. -/
@[simp, grind =]
theorem stepCouplingDist_real_singleton {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] (ℓ : ℕ) (c : Finset (Fin n) × Finset (Fin n)) :
    (stepCouplingDist P ℓ).real {c} =
      (levelDist P ℓ).real {c.1} * couplingStepProb P ℓ c.1 c.2 := by
  rw [measureReal_def, stepCouplingDist_singleton,
    ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg (couplingStepProb_nonneg P ℓ c.1 c.2))]

private lemma stepCouplingDist_eq_stepCouplingPMF_toMeasure {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {ℓ : ℕ} (hℓ : ℓ < n) :
    stepCouplingDist P ℓ = (stepCouplingPMF P hP hindep ℓ hℓ).toMeasure := by
  have hprob0 : IsProbabilityMeasure (levelDist P ℓ) :=
    isProbabilityMeasure_levelDist hP hindep hℓ.le
  refine Measure.ext_of_singleton fun c ↦ ?_
  rcases c with ⟨s, s'⟩
  rw [stepCouplingDist_singleton,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (s, s')),
    stepCouplingPMF, PMF.bind_apply, tsum_fintype, Finset.sum_eq_single s]
  · rw [Measure.toPMF_apply, PMF.map_apply, tsum_fintype, Finset.sum_eq_single s']
    · simp only [↓reduceIte]
      by_cases hs : s.card = ℓ
      · rw [couplingStepKernel_apply_eq_couplingStepProb hP hℓ hs s',
          ← ENNReal.ofReal_toReal (measure_ne_top (levelDist P ℓ) _), ← measureReal_def,
          ← ENNReal.ofReal_mul measureReal_nonneg]
      · rw [levelDist_eq_zero_of_card_ne P hs, zero_mul, measureReal_def,
          levelDist_eq_zero_of_card_ne P hs, ENNReal.toReal_zero, zero_mul, ENNReal.ofReal_zero]
    · intro s₂ _ hs₂
      rw [ite_eq_right (fun h ↦ hs₂ (Prod.mk.inj h).2.symm)]
    · intro h
      exact absurd (Finset.mem_univ s') h
  · intro s₁ _ hs₁
    have hzero : ((couplingStepKernel P hP ℓ hℓ s₁).map (fun s₂ ↦ (s₁, s₂))) (s, s') = 0 := by
      rw [PMF.map_apply, tsum_fintype]
      exact Finset.sum_eq_zero fun s₂ _ ↦ ite_eq_right (fun h ↦ hs₁ (Prod.mk.inj h).1.symm)
    rw [hzero, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ s) h

/-- For any probability measure `P` on `Fin n → Bool`, every pair `c` carrying nonzero mass
under `stepCouplingDist P ℓ` satisfies `c.1 ⊂ c.2`, `c.1.card = ℓ`, and `c.2.card = ℓ + 1`. -/
theorem stepCouplingDist_singleton_ne_zero_spec {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] {ℓ : ℕ} {c : Finset (Fin n) × Finset (Fin n)}
    (hc : stepCouplingDist P ℓ {c} ≠ 0) :
    c.1 ⊂ c.2 ∧ c.1.card = ℓ ∧ c.2.card = ℓ + 1 := by
  by_contra hnot
  apply hc
  rw [stepCouplingDist_singleton, couplingStepProb_eq_zero_of_not P ℓ hnot, mul_zero,
    ENNReal.ofReal_zero]

/-- Under a non-trivial product measure `P` with `ℓ < n`, `stepCouplingDist P ℓ {c} ≠ 0` if and
only if `c.1 ⊂ c.2 ∧ c.1.card = ℓ ∧ c.2.card = ℓ + 1`. -/
theorem stepCouplingDist_singleton_ne_zero_iff {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {ℓ : ℕ} (hℓ : ℓ < n) (c : Finset (Fin n) × Finset (Fin n)) :
    stepCouplingDist P ℓ {c} ≠ 0 ↔ c.1 ⊂ c.2 ∧ c.1.card = ℓ ∧ c.2.card = ℓ + 1 := by
  refine ⟨stepCouplingDist_singleton_ne_zero_spec, fun hc ↦ ?_⟩
  rw [stepCouplingDist_singleton, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact mul_pos (levelDist_real_singleton_pos hP hindep hc.2.1) (couplingStepProb_pos hP hℓ hc)

/-- Under a non-trivial product measure `P` with `ℓ < n`, `stepCouplingDist P ℓ` is a probability
measure. -/
theorem isProbabilityMeasure_stepCouplingDist {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {ℓ : ℕ} (hℓ : ℓ < n) :
    IsProbabilityMeasure (stepCouplingDist P ℓ) := by
  rw [stepCouplingDist_eq_stepCouplingPMF_toMeasure hP hindep hℓ]
  infer_instance

/-- Under a non-trivial product probability measure `P` on `Fin n → Bool` with `ℓ < n`,
`stepCouplingDist P ℓ` assigns measure `1` to consecutive strictly increasing pairs
`{c | c.1 ⊂ c.2 ∧ c.1.card = ℓ ∧ c.2.card = ℓ + 1}`. -/
theorem stepCouplingDist_support_measure_eq_one {n : ℕ} (P : Measure (Fin n → Bool))
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {ℓ : ℕ} (hℓ : ℓ < n) :
    stepCouplingDist P ℓ {c | c.1 ⊂ c.2 ∧ c.1.card = ℓ ∧ c.2.card = ℓ + 1} = 1 := by
  rw [stepCouplingDist_eq_stepCouplingPMF_toMeasure hP hindep hℓ,
    PMF.toMeasure_apply_eq_one_iff _ MeasurableSet.of_discrete]
  intro c hc
  rw [PMF.mem_support_iff, ← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c),
    ← stepCouplingDist_eq_stepCouplingPMF_toMeasure hP hindep hℓ] at hc
  exact stepCouplingDist_singleton_ne_zero_spec hc

/-- Under a non-trivial product probability measure `P` on `Fin n → Bool` with `ℓ < n`, the
first marginal of `stepCouplingDist P ℓ` is `levelDist P ℓ`. -/
theorem stepCouplingDist_map_fst {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {ℓ : ℕ} (hℓ : ℓ < n) :
    (stepCouplingDist P ℓ).map Prod.fst = levelDist P ℓ := by
  have hprob0 : IsProbabilityMeasure (levelDist P ℓ) :=
    isProbabilityMeasure_levelDist hP hindep hℓ.le
  rw [stepCouplingDist_eq_stepCouplingPMF_toMeasure hP hindep hℓ,
    PMF.toMeasure_map Prod.fst _ Measurable.of_discrete]
  have hmap : (stepCouplingPMF P hP hindep ℓ hℓ).map Prod.fst = (levelDist P ℓ).toPMF := by
    rw [stepCouplingPMF, PMF.map_bind]
    have hfst : (fun s : Finset (Fin n) ↦
        ((couplingStepKernel P hP ℓ hℓ s).map (fun s' ↦ (s, s'))).map Prod.fst) =
        fun s ↦ PMF.pure s := by
      ext s a
      rw [PMF.map_comp]
      have hconst : Prod.fst ∘ (fun s' : Finset (Fin n) ↦ (s, s')) = Function.const _ s := rfl
      rw [hconst, PMF.map_const]
    rw [hfst]
    change ((levelDist P ℓ).toPMF.bind (PMF.pure ∘ id)) = (levelDist P ℓ).toPMF
    rw [PMF.bind_pure_comp, PMF.map_id]
  rw [hmap, Measure.toPMF_toMeasure]

/-- Under a non-trivial product probability measure `P` on `Fin n → Bool` with `ℓ < n`, the
second marginal of `stepCouplingDist P ℓ` is `levelDist P (ℓ + 1)`. -/
theorem stepCouplingDist_map_snd {n : ℕ} (P : Measure (Fin n → Bool)) [IsProbabilityMeasure P]
    (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {ℓ : ℕ} (hℓ : ℓ < n) :
    (stepCouplingDist P ℓ).map Prod.snd = levelDist P (ℓ + 1) := by
  have hprob1 : IsProbabilityMeasure (levelDist P (ℓ + 1)) :=
    isProbabilityMeasure_levelDist hP hindep hℓ
  rw [stepCouplingDist_eq_stepCouplingPMF_toMeasure hP hindep hℓ,
    PMF.toMeasure_map Prod.snd _ Measurable.of_discrete]
  have hmap : (stepCouplingPMF P hP hindep ℓ hℓ).map Prod.snd =
      (levelDist P (ℓ + 1)).toPMF := by
    rw [stepCouplingPMF, PMF.map_bind]
    have hsnd : (fun s : Finset (Fin n) ↦
        ((couplingStepKernel P hP ℓ hℓ s).map (fun s' ↦ (s, s'))).map Prod.snd) =
        couplingStepKernel P hP ℓ hℓ := by
      ext s s'
      rw [PMF.map_comp]
      have hid : Prod.snd ∘ (fun s' : Finset (Fin n) ↦ (s, s')) = id := rfl
      rw [hid, PMF.map_id]
    rw [hsnd]
    exact bind_couplingStepKernel_levelDist hP hindep hℓ
  rw [hmap, Measure.toPMF_toMeasure]

/-- For every non-trivial product measure `P`, `ℓ < n`, and `s` of cardinality `ℓ`, the one-step
transition probabilities `couplingStepProb P ℓ s s'` sum to `1` over `s' : Finset (Fin n)`. -/
theorem sum_couplingStepProb_eq_one {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {ℓ : ℕ} (hℓ : ℓ < n) {s : Finset (Fin n)} (hs : s.card = ℓ) :
    ∑ s' : Finset (Fin n), couplingStepProb P ℓ s s' = 1 := by
  have _ : IsProbabilityMeasure (stepCouplingDist P ℓ) :=
    isProbabilityMeasure_stepCouplingDist P hP hindep hℓ
  have hm := congrArg (fun μ : Measure (Finset (Fin n)) ↦ μ.real {s})
    (stepCouplingDist_map_fst P hP hindep hℓ)
  rw [map_measureReal_apply (μ := stepCouplingDist P ℓ) Measurable.of_discrete
    (measurableSet_singleton s)] at hm
  have hpre : Prod.fst ⁻¹' ({s} : Set (Finset (Fin n))) =
      ⋃ s' ∈ (Finset.univ : Finset (Finset (Fin n))),
        ({(s, s')} : Set (Finset (Fin n) × Finset (Fin n))) := by
    ext ⟨a, b⟩
    simp [eq_comm]
  have hdisj :
      (((Finset.univ : Finset (Finset (Fin n))) : Set (Finset (Fin n)))).PairwiseDisjoint
        fun s' ↦ ({(s, s')} : Set (Finset (Fin n) × Finset (Fin n))) :=
    fun s₁ _ s₂ _ hne ↦ Set.disjoint_singleton.mpr fun h ↦ hne (Prod.mk.inj h).2
  have hmeas : ∀ s' ∈ (Finset.univ : Finset (Finset (Fin n))),
      MeasurableSet ({(s, s')} : Set (Finset (Fin n) × Finset (Fin n))) :=
    fun _ _ ↦ measurableSet_singleton _
  rw [hpre, measureReal_biUnion_finset hdisj hmeas] at hm
  simp_rw [stepCouplingDist_real_singleton, ← Finset.mul_sum] at hm
  have hs_pos : 0 < (levelDist P ℓ).real {s} := levelDist_real_singleton_pos hP hindep hs
  exact mul_left_cancel₀ hs_pos.ne' (hm.trans (mul_one _).symm)

/-- Under a non-trivial product probability measure `P` on `Fin n → Bool` with `ℓ < n`, pushing
`levelDist P ℓ` forward by `couplingStepProb P ℓ` yields `levelDist P (ℓ + 1)`. -/
theorem sum_levelDist_mul_couplingStepProb {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {ℓ : ℕ} (hℓ : ℓ < n) (s' : Finset (Fin n)) :
    ∑ s : Finset (Fin n), (levelDist P ℓ).real {s} * couplingStepProb P ℓ s s' =
      (levelDist P (ℓ + 1)).real {s'} := by
  have _ : IsProbabilityMeasure (stepCouplingDist P ℓ) :=
    isProbabilityMeasure_stepCouplingDist P hP hindep hℓ
  have hm := congrArg (fun μ : Measure (Finset (Fin n)) ↦ μ.real {s'})
    (stepCouplingDist_map_snd P hP hindep hℓ)
  rw [map_measureReal_apply (μ := stepCouplingDist P ℓ) Measurable.of_discrete
    (measurableSet_singleton s')] at hm
  have hpre : Prod.snd ⁻¹' ({s'} : Set (Finset (Fin n))) =
      ⋃ s ∈ (Finset.univ : Finset (Finset (Fin n))),
        ({(s, s')} : Set (Finset (Fin n) × Finset (Fin n))) := by
    ext ⟨a, b⟩
    simp [eq_comm]
  have hdisj :
      (((Finset.univ : Finset (Finset (Fin n))) : Set (Finset (Fin n)))).PairwiseDisjoint
        fun s ↦ ({(s, s')} : Set (Finset (Fin n) × Finset (Fin n))) :=
    fun s₁ _ s₂ _ hne ↦ Set.disjoint_singleton.mpr fun h ↦ hne (Prod.mk.inj h).1
  have hmeas : ∀ s ∈ (Finset.univ : Finset (Finset (Fin n))),
      MeasurableSet ({(s, s')} : Set (Finset (Fin n) × Finset (Fin n))) :=
    fun _ _ ↦ measurableSet_singleton _
  rw [hpre, measureReal_biUnion_finset hdisj hmeas] at hm
  simpa only [stepCouplingDist_real_singleton] using hm

/-- **One-step Markov level coupling (Finset form, `prop:Probconst`)**: for every non-trivial
product distribution `P` on `Fin n → Bool` and every `ℓ < n`, there exists a probability
distribution `μ` on pairs `(c_ℓ, c_{ℓ+1})` in `Finset (Fin n)` such that `c_ℓ ⊂ c_{ℓ+1}` and
`|c_ℓ| = ℓ`, `|c_{ℓ+1}| = ℓ + 1` almost surely, with marginals `levelDist P ℓ` and
`levelDist P (ℓ + 1)`. -/
theorem exists_levelStep_coupling_finset {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {ℓ : ℕ} (hℓ : ℓ < n) :
    ∃ μ : Measure (Finset (Fin n) × Finset (Fin n)),
      IsProbabilityMeasure μ ∧
      μ {c | c.1 ⊂ c.2 ∧ c.1.card = ℓ ∧ c.2.card = ℓ + 1} = 1 ∧
      μ.map Prod.fst = levelDist P ℓ ∧
      μ.map Prod.snd = levelDist P (ℓ + 1) :=
  ⟨stepCouplingDist P ℓ,
    isProbabilityMeasure_stepCouplingDist P hP hindep hℓ,
    stepCouplingDist_support_measure_eq_one P hP hindep hℓ,
    stepCouplingDist_map_fst P hP hindep hℓ,
    stepCouplingDist_map_snd P hP hindep hℓ⟩

/-- **One-step Markov level coupling (Boolean cube form, `prop:Probconst`)**: for every non-trivial
product distribution `P` on `Fin n → Bool` and every `ℓ < n`, there exists a probability
distribution `μ` on pairs `(c_ℓ, c_{ℓ+1})` in `(Fin n → Bool) × (Fin n → Bool)` such that
`c_ℓ < c_{ℓ+1}` and `cubeWeight c_ℓ = ℓ`, `cubeWeight c_{ℓ+1} = ℓ + 1` almost surely, with
marginals `P[|{z | cubeWeight z = ℓ}]` and `P[|{z | cubeWeight z = ℓ + 1}]`. -/
theorem exists_levelStep_coupling {n : ℕ} {P : Measure (Fin n → Bool)}
    [IsProbabilityMeasure P] (hP : IsNontrivialProductMeasure P)
    (hindep : iIndepFun (fun (j : Fin n) (z : Fin n → Bool) ↦ z j) P)
    {ℓ : ℕ} (hℓ : ℓ < n) :
    ∃ μ : Measure ((Fin n → Bool) × (Fin n → Bool)),
      IsProbabilityMeasure μ ∧
      μ {c | c.1 < c.2 ∧ cubeWeight c.1 = ℓ ∧ cubeWeight c.2 = ℓ + 1} = 1 ∧
      μ.map Prod.fst = P[|{z | cubeWeight z = ℓ}] ∧
      μ.map Prod.snd = P[|{z | cubeWeight z = ℓ + 1}] := by
  obtain ⟨ν, hν_prob, hν_supp, hν_fst, hν_snd⟩ :=
    exists_levelStep_coupling_finset hP hindep hℓ
  let φ : Finset (Fin n) × Finset (Fin n) → (Fin n → Bool) × (Fin n → Bool) :=
    Prod.map (BooleanFunction.boolSupportOrderIso (Fin n)).symm
      (BooleanFunction.boolSupportOrderIso (Fin n)).symm
  have hφ : Measurable φ := Measurable.of_discrete
  refine ⟨ν.map φ, inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_apply hφ MeasurableSet.of_discrete]
    have hpre : φ ⁻¹' {c | c.1 < c.2 ∧ cubeWeight c.1 = ℓ ∧ cubeWeight c.2 = ℓ + 1} =
        {s | s.1 ⊂ s.2 ∧ s.1.card = ℓ ∧ s.2.card = ℓ + 1} := by
      ext ⟨s₁, s₂⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, φ, Prod.map_fst, Prod.map_snd,
        cubeWeight_symm_boolSupportOrderIso]
      rw [(BooleanFunction.boolSupportOrderIso (Fin n)).symm.lt_iff_lt (x := s₁) (y := s₂)]
    rw [hpre, hν_supp]
  · rw [Measure.map_map measurable_fst hφ]
    have hcomp : Prod.fst ∘ φ =
        (BooleanFunction.boolSupportOrderIso (Fin n)).symm ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map measurable_symm_boolSupportOrderIso measurable_fst, hν_fst,
      levelDist_def, Measure.map_map measurable_symm_boolSupportOrderIso measurable_boolSupport]
    have hid : (BooleanFunction.boolSupportOrderIso (Fin n)).symm ∘ BooleanFunction.boolSupport =
        (id : (Fin n → Bool) → (Fin n → Bool)) :=
      funext (symm_boolSupportOrderIso_boolSupport (n := n))
    rw [hid, Measure.map_id]
  · rw [Measure.map_map measurable_snd hφ]
    have hcomp : Prod.snd ∘ φ =
        (BooleanFunction.boolSupportOrderIso (Fin n)).symm ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map measurable_symm_boolSupportOrderIso measurable_snd, hν_snd,
      levelDist_def, Measure.map_map measurable_symm_boolSupportOrderIso measurable_boolSupport]
    have hid : (BooleanFunction.boolSupportOrderIso (Fin n)).symm ∘ BooleanFunction.boolSupport =
        (id : (Fin n → Bool) → (Fin n → Bool)) :=
      funext (symm_boolSupportOrderIso_boolSupport (n := n))
    rw [hid, Measure.map_id]

end StepCoupling

end Papers.arxiv_2509_01160

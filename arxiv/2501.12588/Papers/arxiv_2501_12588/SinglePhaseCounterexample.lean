module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Narayan Ravi, Ilan Shomorony,
   "Fundamental Limits of Non-Adaptive Group Testing with Markovian Correlation",
   arXiv:2501.12588 (v3), https://arxiv.org/abs/2501.12588. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_12588.AsymptoticLimits
public import Papers.arxiv_2501_12588.MarkovConcentration

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Asymptotic Single-Phase `p_2 = 1 - 1 / n` Disproof for Lemma 2 (`arXiv:2501.12588v3`)

Formalizes the block-internal false-positive lower bound and the full asymptotic disproof of
Lemma 2's single-phase `p_2 = 1 - 1 / n` parameterization (`Proof_of_thm_1/proof.tex:317-328`,
`Appendix/testlowerbound.tex:59-61`) from Aditya Narayan Ravi and Ilan Shomorony,
*"Fundamental Limits of Non-Adaptive Group Testing with Markovian Correlation"*
(`arXiv:2501.12588v3`).

## Main declarations

- **Block-pair false-positive lower bounds**: `singlePhaseBinomialTailProb`,
  `singlePhaseBinomialTailProb_def`, `singlePhase_blockPair_fp_lower_bound`,
  `singlePhase_infectedBlock_fp_lower_bound`,
  `singlePhase_p2_one_sub_inv_infectedBlock_fp_lower_bound`.
- **Asymptotic retention & disproof of Lemma 2's single-phase parameterization**:
  `tendsto_one_sub_inv_pow_of_le_log_sq`, `lemma2P1Unit`, `lemma2P1Unit_def`, `lemma2P2Unit`,
  `lemma2P2Unit_def`, `lemma2TestCount`, `lemma2TestCount_def`,
  `tendsto_randomGroupTestErrorProb_lemma2SinglePhase_one`,
  `not_tendsto_randomGroupTestErrorProb_lemma2SinglePhase_zero`.
- **Finite explicit counterexample**: `singlePhase_p2_one_sub_inv_counterexample`.

## Formalization notes

- **Lemma 2 single-phase `p_2 = 1 - 1/n` (Section IV-B / Appendix B)**: Under `markovInfectionPMF`,
  `C \ge 2`, `p_1(n) = \nu C / (n \tilde{q}_n)`, `p_2(n) = 1 - 1 / n`, and
  `T(n) = \lceil \tau n q_n \log_2 n \rceil`, `tendsto_prob_exists_inBlockBurstStart` shows that
  the probability of at least one block containing an uninfected-infected pair
  `(u(\ell C), u(\ell C + 1)) = (0, 1)` converges to `1`, while
  `tendsto_one_sub_inv_pow_of_le_log_sq` and Binomial Chebyshev concentration show that on every
  such configuration the conditional false-positive probability on `u(\ell C)` converges to `1`.
  Consequently, the total single-phase error probability
  `InformationTheory.randomGroupTestErrorProb` converges to `1` and does not tend to `0`
  (`not_tendsto_randomGroupTestErrorProb_lemma2SinglePhase_zero`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_12588

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology

/-! ### Block-internal false-positive lower bound for `twoStageMatrixPMF` -/

section BlockPairLowerBound

private lemma measureReal_iidPMF_pi {T : ℕ} {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) (E : Fin T → Set α) :
    ((PMF.iidPMF T μ).toMeasure).real (Set.univ.pi E) =
      ∏ t : Fin T, (μ.toMeasure).real (E t) := by
  have hmeas_eq : (PMF.iidPMF T μ).toMeasure = Measure.pi fun _ : Fin T ↦ μ.toMeasure := by
    refine Measure.ext_of_singleton fun f ↦ ?_
    have hpi : ({f} : Set (Fin T → α)) = Set.univ.pi fun t : Fin T ↦ {f t} := by
      ext g
      simp [funext_iff]
    have hsing : ∀ t : Fin T, μ.toMeasure {f t} = μ (f t) := fun t ↦
      PMF.toMeasure_apply_singleton μ (f t) (measurableSet_singleton (f t))
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton f), PMF.iidPMF_apply, hpi,
      Measure.pi_pi]
    simp only [hsing]
  rw [Measure.real, hmeas_eq, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private lemma twoStageRowPMF_blockPair_event_ge {m C : ℕ} (hC : 2 ≤ C) (ℓ : Fin m)
    (p₁ p₂ : unitInterval) (b : Bool) :
    let hC_pos : 0 < C := by omega
    let i₀ : Fin (m * C) := ⟨ℓ.1 * C, by nlinarith [ℓ.2, hC]⟩
    let i₁ : Fin (m * C) := ⟨ℓ.1 * C + 1, by nlinarith [ℓ.2, hC]⟩
    let pu : unitInterval :=
      ⟨(p₁ : ℝ) * (p₂ : ℝ), mul_nonneg p₁.2.1 p₂.2.1,
        (mul_le_of_le_one_left p₂.2.1 p₁.2.2).trans p₂.2.2⟩
    (p₂ : ℝ) * ((ProbabilityTheory.boolPMF pu).toMeasure).real {b} ≤
      ((twoStageRowPMF m C hC_pos p₁ p₂).toMeasure).real
        {row : Fin (m * C) → Bool | row i₀ = b ∧ (b = true → row i₁ = true)} := by
  intro hC_pos i₀ i₁ pu
  cases b
  · have hset :
        {row : Fin (m * C) → Bool | row i₀ = false ∧ (false = true → row i₁ = true)} =
          ((Finset.univ.filter fun row : Fin (m * C) → Bool ↦ row i₀ = false) :
            Set (Fin (m * C) → Bool)) := by
      ext row
      simp
    have hmap :
        ((twoStageRowPMF m C hC_pos p₁ p₂).toMeasure).real
          {row : Fin (m * C) → Bool | row i₀ = false ∧ (false = true → row i₁ = true)} =
        ((twoStageRowPMF m C hC_pos p₁ p₂).map
          (fun row : Fin (m * C) → Bool ↦ row i₀) false).toReal := by
      rw [hset, Measure.real, PMF.toMeasure_apply_finset, Finset.sum_filter, PMF.map_apply,
        tsum_fintype]
      congr 1
      refine Finset.sum_congr rfl fun row _ ↦ ?_
      by_cases hrow : row i₀ = false
      · rw [ite_eq_left hrow, ite_eq_left hrow.symm]
      · rw [ite_eq_right hrow, ite_eq_right (fun h ↦ hrow h.symm)]
    rw [hmap, map_eval_twoStageRowPMF m C hC_pos p₁ p₂ i₀,
      ← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton false), ← Measure.real]
    exact mul_le_of_le_one_left MeasureTheory.measureReal_nonneg p₂.2.2
  · have hi₀_ne : i₀ ≠ i₁ := by
      intro h
      have := congrArg Fin.val h
      simp [i₀, i₁] at this
    have hi₀_div : (⟨i₀.1 / C, (Nat.div_lt_iff_lt_mul hC_pos).mpr i₀.2⟩ : Fin m) = ℓ := by
      apply Fin.ext
      dsimp only [i₀]
      exact Nat.mul_div_left ℓ.1 hC_pos
    have hi₁_div : (⟨i₁.1 / C, (Nat.div_lt_iff_lt_mul hC_pos).mpr i₁.2⟩ : Fin m) = ℓ := by
      apply Fin.ext
      dsimp only [i₁]
      rw [Nat.mul_comm ℓ.1 C, Nat.mul_add_div hC_pos, Nat.div_eq_of_lt (by omega : 1 < C),
        add_zero]
    let S : Finset (Fin (m * C)) := {i₀, i₁}
    have hScard : S.card = 2 := Finset.card_pair hi₀_ne
    have hmap_single :
        ((twoStageRowPMF m C hC_pos p₁ p₂).toMeasure).real
          {row : Fin (m * C) → Bool | row i₀ = true ∧ (true = true → row i₁ = true)} =
        ((twoStageRowPMF m C hC_pos p₁ p₂).toMeasure
          {row : Fin (m * C) → Bool | row i₀ = true ∧ row i₁ = true}).toReal := by
      simp [Measure.real]
    have hbind :
        (twoStageRowPMF m C hC_pos p₁ p₂).toMeasure
          {row : Fin (m * C) → Bool | row i₀ = true ∧ row i₁ = true} =
        ((PMF.iidPMF m (ProbabilityTheory.boolPMF p₁)).bind fun w : Fin m → Bool ↦
          (PMF.iidPMF (m * C) (ProbabilityTheory.boolPMF p₂)).map fun z : Fin (m * C) → Bool ↦
            decide (combineBlockItem m C hC_pos w z i₀ = true ∧
              combineBlockItem m C hC_pos w z i₁ = true)) true := by
      rw [← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true)]
      have hmap_eq :
          (twoStageRowPMF m C hC_pos p₁ p₂).map
              (fun row : Fin (m * C) → Bool ↦ decide (row i₀ = true ∧ row i₁ = true)) =
            (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁)).bind fun w : Fin m → Bool ↦
              (PMF.iidPMF (m * C) (ProbabilityTheory.boolPMF p₂)).map fun z : Fin (m * C) → Bool ↦
                decide (combineBlockItem m C hC_pos w z i₀ = true ∧
                  combineBlockItem m C hC_pos w z i₁ = true) := by
        rw [twoStageRowPMF_def, PMF.map_bind]
        refine congrArg _ (funext fun w ↦ ?_)
        rw [PMF.map_comp]
        rfl
      have hfin :
          ({row : Fin (m * C) → Bool | row i₀ = true ∧ row i₁ = true} :
            Set (Fin (m * C) → Bool)) =
          ((Finset.univ.filter fun row : Fin (m * C) → Bool ↦
            row i₀ = true ∧ row i₁ = true) : Set (Fin (m * C) → Bool)) := by
        ext row; simp
      rw [← hmap_eq, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton true),
        hfin, PMF.toMeasure_apply_finset, Finset.sum_filter, PMF.map_apply, tsum_fintype]
      refine Finset.sum_congr rfl fun row _ ↦ ?_
      by_cases hrow : row i₀ = true ∧ row i₁ = true
      · rw [ite_eq_left hrow, ite_eq_left (by simp [hrow])]
      · rw [ite_eq_right hrow, ite_eq_right (by simp [hrow])]
    have hval :
        ((twoStageRowPMF m C hC_pos p₁ p₂).toMeasure).real
          {row : Fin (m * C) → Bool | row i₀ = true ∧ (true = true → row i₁ = true)} =
        (p₁ : ℝ) * (p₂ : ℝ) ^ 2 := by
      rw [hmap_single, hbind, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun w _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      have hterm_w : ∀ w : Fin m → Bool,
          ((PMF.iidPMF m (ProbabilityTheory.boolPMF p₁) w) *
            ((PMF.iidPMF (m * C) (ProbabilityTheory.boolPMF p₂)).map fun z ↦
              decide (combineBlockItem m C hC_pos w z i₀ = true ∧
                combineBlockItem m C hC_pos w z i₁ = true)) true).toReal =
          if w ℓ = true then
            (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁) w).toReal * (p₂ : ℝ) ^ 2
          else 0 := by
        intro w
        rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype]
        by_cases hw0 : w ℓ = true
        · rw [ite_eq_left hw0]
          congr 1
          have hcond : ∀ z : Fin (m * C) → Bool,
              (true = decide (combineBlockItem m C hC_pos w z i₀ = true ∧
                combineBlockItem m C hC_pos w z i₁ = true)) ↔
              (z i₀ = true ∧ z i₁ = true) := by
            intro z
            rw [eq_comm, decide_eq_true_iff, combineBlockItem_apply, combineBlockItem_apply,
              hi₀_div, hi₁_div]
            simp [hw0]
          have hpi_fin :
              (Set.univ.pi fun j : Fin (m * C) ↦
                if j = i₀ ∨ j = i₁ then ({true} : Set Bool) else Set.univ) =
              ((Finset.univ.filter fun z : Fin (m * C) → Bool ↦
                z i₀ = true ∧ z i₁ = true) : Set (Fin (m * C) → Bool)) := by
            ext z
            simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Finset.coe_filter,
              Finset.mem_univ, true_and, Set.mem_ofPred_eq]
            refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hz0, hz1⟩ j ↦ ?_⟩
            · simpa using h i₀
            · simpa using h i₁
            · split_ifs with hj
              · rcases hj with rfl | rfl <;> simp [hz0, hz1]
              · exact Set.mem_univ _
          have hpi_val :
              ((PMF.iidPMF (m * C) (ProbabilityTheory.boolPMF p₂)).toMeasure).real
                (Set.univ.pi fun j : Fin (m * C) ↦
                  if j = i₀ ∨ j = i₁ then {true} else Set.univ) = (p₂ : ℝ) ^ 2 := by
            rw [measureReal_iidPMF_pi]
            have hfac : ∀ j : Fin (m * C),
                ((ProbabilityTheory.boolPMF p₂).toMeasure).real
                  (if j = i₀ ∨ j = i₁ then ({true} : Set Bool) else Set.univ) =
                if j ∈ S then (p₂ : ℝ) else 1 := fun j ↦ by
              have hj_mem : (j = i₀ ∨ j = i₁) ↔ j ∈ S := by simp [S]
              by_cases hj : j ∈ S
              · rw [ite_eq_left (hj_mem.mpr hj), ite_eq_left hj,
                  ProbabilityTheory.boolPMF_toMeasure_real_true]
              · rw [ite_eq_right (fun h ↦ hj (hj_mem.mp h)), ite_eq_right hj,
                  MeasureTheory.probReal_univ]
            rw [Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_ite_mem, Finset.univ_inter,
              Finset.prod_const, hScard]
          rw [← hpi_val, hpi_fin,
            ← MeasureTheory.sum_measureReal_singleton
              (μ := (PMF.iidPMF (m * C) (ProbabilityTheory.boolPMF p₂)).toMeasure),
            Finset.sum_filter,
            ENNReal.toReal_sum (fun z _ ↦ by split_ifs <;> [exact PMF.apply_ne_top _ _; simp])]
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          by_cases hc : z i₀ = true ∧ z i₁ = true
          · rw [ite_eq_left ((hcond z).mpr hc), ite_eq_left hc, Measure.real,
              PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z)]
          · rw [ite_eq_right (fun h ↦ hc ((hcond z).mp h)), ite_eq_right hc, ENNReal.toReal_zero]
        · rw [ite_eq_right hw0]
          refine mul_eq_zero_of_right _ ?_
          rw [ENNReal.toReal_eq_zero_iff]
          left
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          split_ifs with h
          · exfalso
            rw [eq_comm, decide_eq_true_iff, combineBlockItem_apply, hi₀_div] at h
            exact hw0 (Bool.and_eq_true_iff.mp h.1).1
          · rfl
      have hite_mul : ∀ w : Fin m → Bool,
          (if w ℓ = true then (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁) w).toReal * (p₂ : ℝ) ^ 2
            else 0) =
          (if w ℓ = true then (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁) w).toReal else 0) *
            (p₂ : ℝ) ^ 2 := fun w ↦ by split_ifs <;> ring
      rw [Finset.sum_congr rfl fun w _ ↦ (hterm_w w).trans (hite_mul w), ← Finset.sum_mul]
      have hmarg_w :
          (∑ w : Fin m → Bool,
            if w ℓ = true then (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁) w).toReal else 0) =
          (p₁ : ℝ) := by
        have hpi :
            (∑ w : Fin m → Bool,
              if w ℓ = true then (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁) w).toReal else 0) =
            ((PMF.iidPMF m (ProbabilityTheory.boolPMF p₁)).toMeasure).real
              (Set.univ.pi fun ℓ' : Fin m ↦ if ℓ' = ℓ then ({true} : Set Bool) else Set.univ) := by
          have hpi_fin :
              (Set.univ.pi fun ℓ' : Fin m ↦ if ℓ' = ℓ then ({true} : Set Bool) else Set.univ) =
              ((Finset.univ.filter fun w : Fin m → Bool ↦ w ℓ = true) :
                Set (Fin m → Bool)) := by
            ext w
            simp only [Set.mem_pi, Set.mem_univ, forall_true_left, Finset.coe_filter,
              Finset.mem_univ, true_and, Set.mem_ofPred_eq]
            refine ⟨fun h ↦ by simpa using h ℓ, fun hw ℓ' ↦ ?_⟩
            split_ifs with hℓ'
            · subst hℓ'; simp [hw]
            · exact Set.mem_univ _
          rw [hpi_fin, Measure.real, PMF.toMeasure_apply_finset, Finset.sum_filter,
            ENNReal.toReal_sum (fun w _ ↦ by
              split_ifs <;> [exact PMF.apply_ne_top _ _; simp])]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hw : w ℓ = true
          · rw [ite_eq_left hw, ite_eq_left hw]
          · rw [ite_eq_right hw, ite_eq_right hw, ENNReal.toReal_zero]
        rw [hpi, measureReal_iidPMF_pi]
        have hfac : ∀ ℓ' : Fin m,
            ((ProbabilityTheory.boolPMF p₁).toMeasure).real
              (if ℓ' = ℓ then ({true} : Set Bool) else Set.univ) =
            if ℓ' = ℓ then (p₁ : ℝ) else 1 := fun ℓ' ↦ by
          by_cases hℓ' : ℓ' = ℓ
          · rw [ite_eq_left hℓ', ite_eq_left hℓ', ProbabilityTheory.boolPMF_toMeasure_real_true]
          · rw [ite_eq_right hℓ', ite_eq_right hℓ', MeasureTheory.probReal_univ]
        simp_rw [hfac, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
      rw [hmarg_w]
    rw [hval, ProbabilityTheory.boolPMF_toMeasure_real_true]
    dsimp only [pu]
    exact le_of_eq (by ring)

/-- Binomial threshold-crossing tail probability for `T` i.i.d. `Bernoulli(p₁ * p₂)` tests at
fractional threshold `1 - ε`. -/
def singlePhaseBinomialTailProb (T : ℕ) (p₁ p₂ : unitInterval) (ε : ℝ) : ℝ :=
  let pu : unitInterval :=
    ⟨(p₁ : ℝ) * (p₂ : ℝ), mul_nonneg p₁.2.1 p₂.2.1,
      (mul_le_of_le_one_left p₂.2.1 p₁.2.2).trans p₂.2.2⟩
  ((PMF.iidPMF T (ProbabilityTheory.boolPMF pu)).toMeasure).real
    {f : Fin T → Bool |
      (p₁ : ℝ) * (p₂ : ℝ) * (1 - ε) * (T : ℝ) ≤
        ((Finset.univ.filter fun t : Fin T ↦ f t = true).card : ℝ)}

/-- Definitional unfolding of `singlePhaseBinomialTailProb`. -/
lemma singlePhaseBinomialTailProb_def (T : ℕ) (p₁ p₂ : unitInterval) (ε : ℝ) :
    singlePhaseBinomialTailProb T p₁ p₂ ε =
      let pu : unitInterval :=
        ⟨(p₁ : ℝ) * (p₂ : ℝ), mul_nonneg p₁.2.1 p₂.2.1,
          (mul_le_of_le_one_left p₂.2.1 p₁.2.2).trans p₂.2.2⟩
      ((PMF.iidPMF T (ProbabilityTheory.boolPMF pu)).toMeasure).real
        {f : Fin T → Bool |
          (p₁ : ℝ) * (p₂ : ℝ) * (1 - ε) * (T : ℝ) ≤
            ((Finset.univ.filter fun t : Fin T ↦ f t = true).card : ℝ)} := by rfl

/-- **Block-pair single-phase false-positive lower bound**: when `2 ≤ C` and
`u : Fin (m * C) → Bool` has a block `ℓ : Fin m` with `u (ℓ * C) = false` and
`u (ℓ * C + 1) = true`, the single-phase decoder `twoStageDecoder p₁ p₂ ε` commits a false
positive on `u (ℓ * C)` with probability at least `p₂^T * singlePhaseBinomialTailProb T p₁ p₂ ε`.
-/
theorem singlePhase_blockPair_fp_lower_bound {m C : ℕ} (hC : 2 ≤ C) (ℓ : Fin m)
    (T : ℕ) (p₁ p₂ : unitInterval) (ε : ℝ) (u : Fin (m * C) → Bool)
    (_hu0 : u ⟨ℓ.1 * C, by nlinarith [ℓ.2, hC]⟩ = false)
    (hu1 : u ⟨ℓ.1 * C + 1, by nlinarith [ℓ.2, hC]⟩ = true) :
    let hC_pos : 0 < C := by omega
    let i₀ : Fin (m * C) := ⟨ℓ.1 * C, by nlinarith [ℓ.2, hC]⟩
    (p₂ : ℝ) ^ T * singlePhaseBinomialTailProb T p₁ p₂ ε ≤
      ((twoStageMatrixPMF m C T hC_pos p₁ p₂).toMeasure).real
        {X : Fin T → Fin (m * C) → Bool |
          twoStageDecoder p₁ p₂ ε X (InformationTheory.groupTestOutcome X u) i₀ = true} := by
  intro hC_pos i₀
  rw [singlePhaseBinomialTailProb_def]
  dsimp only
  let pu : unitInterval :=
    ⟨(p₁ : ℝ) * (p₂ : ℝ), mul_nonneg p₁.2.1 p₂.2.1,
      (mul_le_of_le_one_left p₂.2.1 p₁.2.2).trans p₂.2.2⟩
  let i₁ : Fin (m * C) := ⟨ℓ.1 * C + 1, by nlinarith [ℓ.2, hC]⟩
  let F : Finset (Fin T → Bool) :=
    Finset.univ.filter fun f : Fin T → Bool ↦
      (p₁ : ℝ) * (p₂ : ℝ) * (1 - ε) * (T : ℝ) ≤
        ((Finset.univ.filter fun t : Fin T ↦ f t = true).card : ℝ)
  let Sf : (Fin T → Bool) → Set (Fin T → Fin (m * C) → Bool) := fun f ↦
    Set.univ.pi fun t : Fin T ↦
      {row : Fin (m * C) → Bool | row i₀ = f t ∧ (f t = true → row i₁ = true)}
  have hsub :
      (⋃ f ∈ F, Sf f) ⊆
        {X : Fin T → Fin (m * C) → Bool |
          twoStageDecoder p₁ p₂ ε X (InformationTheory.groupTestOutcome X u) i₀ = true} := by
    intro X hX
    simp only [Set.mem_iUnion, exists_prop, Sf, Set.mem_pi, Set.mem_univ, forall_true_left,
      Set.mem_ofPred_eq, F, Finset.mem_filter, Finset.mem_univ, true_and] at hX ⊢
    obtain ⟨f, hf_thr, hXf⟩ := hX
    rw [twoStageDecoder_eq_true_iff, InformationTheory.compScreen_groupTestOutcome_eq_true_iff]
    refine ⟨fun t ht0 ↦ ?_, ?_⟩
    · exact ⟨i₁, hu1, (hXf t).2 ((hXf t).1.symm.trans ht0)⟩
    · have hcnt : InformationTheory.itemTestCount X i₀ =
          (Finset.univ.filter fun t : Fin T ↦ f t = true).card := by
        rw [InformationTheory.itemTestCount_def]; congr 1; ext t; simp [(hXf t).1]
      rwa [hcnt]
  have hdisj : (F : Set (Fin T → Bool)).PairwiseDisjoint Sf := by
    intro f₁ _ f₂ _ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro X hX₁ hX₂
    apply hne; ext t
    exact (Set.mem_pi.mp hX₁ t (Set.mem_univ t)).1.symm.trans
      (Set.mem_pi.mp hX₂ t (Set.mem_univ t)).1
  have hunion_eq :
      ((twoStageMatrixPMF m C T hC_pos p₁ p₂).toMeasure).real (⋃ f ∈ F, Sf f) =
        ∑ f ∈ F, ((twoStageMatrixPMF m C T hC_pos p₁ p₂).toMeasure).real (Sf f) := by
    rw [MeasureTheory.measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hprod_le : ∀ (N : ℕ) (a b : Fin N → ℝ),
      (∀ t, 0 ≤ a t) → (∀ t, a t ≤ b t) → ∏ t : Fin N, a t ≤ ∏ t : Fin N, b t := by
    intro N
    induction N with
    | zero => intro a b _ _; simp
    | succ N ih =>
      intro a b ha hab
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      exact mul_le_mul (hab 0) (ih _ _ (fun t ↦ ha t.succ) (fun t ↦ hab t.succ))
        (Finset.prod_nonneg fun t _ ↦ ha t.succ) ((ha 0).trans (hab 0))
  have hterm_ge : ∀ f ∈ F,
      (p₂ : ℝ) ^ T * ((PMF.iidPMF T (ProbabilityTheory.boolPMF pu)) f).toReal ≤
        ((twoStageMatrixPMF m C T hC_pos p₁ p₂).toMeasure).real (Sf f) := by
    intro f _
    have hp2_prod : (p₂ : ℝ) ^ T = ∏ _t : Fin T, (p₂ : ℝ) := by simp
    rw [twoStageMatrixPMF_def, measureReal_iidPMF_pi, PMF.iidPMF_apply, ENNReal.toReal_prod,
      hp2_prod, ← Finset.prod_mul_distrib]
    refine hprod_le T (fun t ↦ (p₂ : ℝ) * (ProbabilityTheory.boolPMF pu (f t)).toReal) _
      (fun _ ↦ mul_nonneg p₂.2.1 ENNReal.toReal_nonneg) fun t ↦ ?_
    rw [← PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton (f t)), ← Measure.real]
    exact twoStageRowPMF_blockPair_event_ge hC ℓ p₁ p₂ (f t)
  have hsum_f :
      (∑ f ∈ F, ((PMF.iidPMF T (ProbabilityTheory.boolPMF pu)) f).toReal) =
        ((PMF.iidPMF T (ProbabilityTheory.boolPMF pu)).toMeasure).real
          {f : Fin T → Bool |
            (p₁ : ℝ) * (p₂ : ℝ) * (1 - ε) * (T : ℝ) ≤
              ((Finset.univ.filter fun t : Fin T ↦ f t = true).card : ℝ)} := by
    have hF_set :
        {f : Fin T → Bool |
          (p₁ : ℝ) * (p₂ : ℝ) * (1 - ε) * (T : ℝ) ≤
            ((Finset.univ.filter fun t : Fin T ↦ f t = true).card : ℝ)} =
          (F : Set (Fin T → Bool)) := by
      ext f; simp [F]
    rw [hF_set, Measure.real, PMF.toMeasure_apply_finset, ENNReal.toReal_sum
      (fun _ _ ↦ PMF.apply_ne_top _ _)]
  calc
    (p₂ : ℝ) ^ T *
        ((PMF.iidPMF T (ProbabilityTheory.boolPMF pu)).toMeasure).real
          {f : Fin T → Bool |
            (p₁ : ℝ) * (p₂ : ℝ) * (1 - ε) * (T : ℝ) ≤
              ((Finset.univ.filter fun t : Fin T ↦ f t = true).card : ℝ)}
      = ∑ f ∈ F, (p₂ : ℝ) ^ T * ((PMF.iidPMF T (ProbabilityTheory.boolPMF pu)) f).toReal := by
          rw [← hsum_f, Finset.mul_sum]
    _ ≤ ∑ f ∈ F, ((twoStageMatrixPMF m C T hC_pos p₁ p₂).toMeasure).real (Sf f) :=
          Finset.sum_le_sum hterm_ge
    _ = ((twoStageMatrixPMF m C T hC_pos p₁ p₂).toMeasure).real (⋃ f ∈ F, Sf f) := hunion_eq.symm
    _ ≤ ((twoStageMatrixPMF m C T hC_pos p₁ p₂).toMeasure).real
          {X : Fin T → Fin (m * C) → Bool |
            twoStageDecoder p₁ p₂ ε X (InformationTheory.groupTestOutcome X u) i₀ = true} :=
          MeasureTheory.measureReal_mono hsub

/-- **General single-phase block-internal false-positive lower bound** at block `0`:
specializes `singlePhase_blockPair_fp_lower_bound` to `ℓ = ⟨0, hm⟩`. -/
theorem singlePhase_infectedBlock_fp_lower_bound {m C : ℕ} (hm : 1 ≤ m) (hC : 2 ≤ C)
    (T : ℕ) (p₁ p₂ : unitInterval) (ε : ℝ) (u : Fin (m * C) → Bool)
    (hu0 : u ⟨0, by nlinarith⟩ = false) (hu1 : u ⟨1, by nlinarith⟩ = true) :
    let hC_pos : 0 < C := by omega
    let i₀ : Fin (m * C) := ⟨0, by nlinarith⟩
    (p₂ : ℝ) ^ T * singlePhaseBinomialTailProb T p₁ p₂ ε ≤
      ((twoStageMatrixPMF m C T hC_pos p₁ p₂).toMeasure).real
        {X : Fin T → Fin (m * C) → Bool |
          twoStageDecoder p₁ p₂ ε X (InformationTheory.groupTestOutcome X u) i₀ = true} := by
  simpa using singlePhase_blockPair_fp_lower_bound hC ⟨0, hm⟩ T p₁ p₂ ε u
    (by simpa using hu0) (by simpa using hu1)

/-- **Single-phase `p_2 = 1 - 1 / (m * C)` block-internal false-positive lower bound**:
specializes `singlePhase_infectedBlock_fp_lower_bound` to `(p₂ : ℝ) = 1 - 1 / ((m * C : ℕ) : ℝ)`. -/
theorem singlePhase_p2_one_sub_inv_infectedBlock_fp_lower_bound {m C : ℕ} (hm : 1 ≤ m) (hC : 2 ≤ C)
    (T : ℕ) (p₁ p₂ : unitInterval) (hp₂ : (p₂ : ℝ) = 1 - 1 / ((m * C : ℕ) : ℝ))
    (ε : ℝ) (u : Fin (m * C) → Bool)
    (hu0 : u ⟨0, by nlinarith⟩ = false) (hu1 : u ⟨1, by nlinarith⟩ = true) :
    let hC_pos : 0 < C := by omega
    let i₀ : Fin (m * C) := ⟨0, by nlinarith⟩
    (1 - 1 / ((m * C : ℕ) : ℝ)) ^ T * singlePhaseBinomialTailProb T p₁ p₂ ε ≤
      ((twoStageMatrixPMF m C T hC_pos p₁ p₂).toMeasure).real
        {X : Fin T → Fin (m * C) → Bool |
          twoStageDecoder p₁ p₂ ε X (InformationTheory.groupTestOutcome X u) i₀ = true} := by
  intro hC_pos i₀
  rw [← hp₂]
  exact singlePhase_infectedBlock_fp_lower_bound hm hC T p₁ p₂ ε u hu0 hu1

end BlockPairLowerBound

/-! ### Asymptotic single-phase `p_2 = 1 - 1 / n` disproof of Lemma 2 -/

section AsymptoticDisproof

/-- For any test schedule `T(n) = O(\log^2 n)`, the same-block retention factor
`(1 - 1 / n)^{T(n)}` converges to `1` as `n → ∞`. -/
theorem tendsto_one_sub_inv_pow_of_le_log_sq (T : ℕ → ℕ) (K : ℝ)
    (hT : ∀ᶠ n : ℕ in atTop, (T n : ℝ) ≤ K * (Real.log (n : ℝ)) ^ 2) :
    Tendsto (fun n : ℕ ↦ (1 - 1 / (n : ℝ)) ^ (T n)) atTop (nhds 1) := by
  have hK_nn : 0 ≤ K := by
    obtain ⟨n, hnT, hn2⟩ := (hT.and (eventually_gt_atTop 2)).exists
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hsq_pos : 0 < (Real.log (n : ℝ)) ^ 2 := sq_pos_of_pos hlog_pos
    have hTn_nn : (0 : ℝ) ≤ (T n : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hlog_sub_lim :
      Tendsto (fun n : ℕ ↦ K * ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) - 1))) atTop (nhds 0) := by
    have hlog_sq_div :
        Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ 2 / (n : ℝ)) atTop (nhds 0) := by
      have hhalf :
          Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 2 : ℝ)) ^ 2)
            atTop (nhds (0 ^ 2)) :=
        (((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
          tendsto_natCast_atTop_atTop)).pow 2
      rw [zero_pow (by norm_num)] at hhalf
      refine hhalf.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [div_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]
      norm_num
    have hratio :
        Tendsto (fun n : ℕ ↦ ((Real.log (n : ℝ)) ^ 2 / (n : ℝ)) * (1 / lemma2P2 n))
          atTop (nhds (0 * (1 / 1))) :=
      hlog_sq_div.mul (tendsto_const_nhds.div tendsto_lemma2P2_atTop one_ne_zero)
    have hmul := hratio.const_mul K
    rw [zero_mul, mul_zero] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : (n : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : n ≠ 1))
    rw [lemma2P2_def]
    field_simp [hn0, hn1]
  have hlow :
      Tendsto (fun n : ℕ ↦ Real.exp (-K * ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) - 1))))
        atTop (nhds 1) := by
    have hlow0 := Real.continuous_exp.continuousAt.tendsto.comp hlog_sub_lim.neg
    simp only [Function.comp_def, neg_zero, Real.exp_zero, ← neg_mul] at hlow0
    exact hlow0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 2, hT] with n hn hTn
    have hn_gt2 : (2 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hbase_pos : 0 < 1 - 1 / (n : ℝ) := by rw [sub_pos, div_lt_one hn_pos]; linarith
    have hinv_eq : (1 - 1 / (n : ℝ))⁻¹ = 1 + 1 / ((n : ℝ) - 1) := by
      field_simp [hn_pos.ne', hn1_pos.ne']; ring
    have hlog_ge : -(1 / ((n : ℝ) - 1)) ≤ Real.log (1 - 1 / (n : ℝ)) := by
      have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hbase_pos)
      rw [Real.log_inv, hinv_eq] at hle; linarith
    have hexp_le :
        -K * ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) - 1)) ≤
          (T n : ℝ) * Real.log (1 - 1 / (n : ℝ)) := by
      have h1 : -K * ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) - 1)) ≤
          (T n : ℝ) * (-(1 / ((n : ℝ) - 1))) := by
        have h := mul_le_mul_of_nonpos_right hTn
          (neg_nonpos.mpr (by positivity : 0 ≤ 1 / ((n : ℝ) - 1)))
        linarith [show -K * ((Real.log (n : ℝ)) ^ 2 / ((n : ℝ) - 1)) =
          (K * (Real.log (n : ℝ)) ^ 2) * (-(1 / ((n : ℝ) - 1))) by ring]
      exact h1.trans (mul_le_mul_of_nonneg_left hlog_ge (Nat.cast_nonneg _))
    rw [← Real.rpow_natCast (1 - 1 / (n : ℝ)) (T n), Real.rpow_def_of_pos hbase_pos]
    exact Real.exp_le_exp.mpr (hexp_le.trans_eq (mul_comm _ _))
  · filter_upwards [eventually_gt_atTop 2] with n hn
    have hn_gt2 : (2 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hdiv1 : 1 / (n : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    exact pow_le_one₀ (by linarith) (by linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity])

private lemma iidPMF_boolPMF_tail_lower_bound (T : ℕ) (pu : unitInterval) (ε : ℝ)
    (hT : 0 < T) (hpu : 0 < (pu : ℝ)) (hε : 0 < ε) :
    1 - 1 / (ε ^ 2 * (T : ℝ) * (pu : ℝ)) ≤
      ((PMF.iidPMF T (ProbabilityTheory.boolPMF pu)).toMeasure).real
        {f : Fin T → Bool |
          (pu : ℝ) * (1 - ε) * (T : ℝ) ≤
            ((Finset.univ.filter fun t : Fin T ↦ f t = true).card : ℝ)} := by
  let μ := PMF.iidPMF T (ProbabilityTheory.boolPMF pu)
  let P : Fin T → (Fin T → Bool) → Prop := fun t f ↦ f t = true
  have hp_single : ∀ t : Fin T, (μ.toMeasure).real {f : Fin T → Bool | P t f} = (pu : ℝ) := by
    intro t
    have hpi : {f : Fin T → Bool | P t f} =
        Set.univ.pi fun s : Fin T ↦ if s = t then ({true} : Set Bool) else Set.univ := by
      ext f
      simp only [Set.mem_ofPred_eq, P, Set.mem_pi, Set.mem_univ, forall_true_left]
      refine ⟨fun hf s ↦ ?_, fun h ↦ by simpa using h t⟩
      split_ifs with hs
      · subst hs; simp [hf]
      · exact Set.mem_univ _
    rw [hpi, measureReal_iidPMF_pi]
    have hfac : ∀ s : Fin T,
        ((ProbabilityTheory.boolPMF pu).toMeasure).real
          (if s = t then ({true} : Set Bool) else Set.univ) =
        if s = t then (pu : ℝ) else 1 := fun s ↦ by
      by_cases hs : s = t
      · rw [ite_eq_left hs, ite_eq_left hs, ProbabilityTheory.boolPMF_toMeasure_real_true]
      · rw [ite_eq_right hs, ite_eq_right hs, MeasureTheory.probReal_univ]
    simp_rw [hfac, Finset.prod_ite_eq', Finset.mem_univ, ite_true]
  have hcov_zero : ∀ i j : Fin T, i < j →
      (μ.toMeasure).real {f : Fin T → Bool | P i f ∧ P j f} - (pu : ℝ) ^ 2 = 0 := by
    intro i j hij
    have hij' : i ≠ j := ne_of_lt hij
    have hpi : {f : Fin T → Bool | P i f ∧ P j f} =
        Set.univ.pi fun s : Fin T ↦
          if s = i ∨ s = j then ({true} : Set Bool) else Set.univ := by
      ext f
      simp only [Set.mem_ofPred_eq, P, Set.mem_pi, Set.mem_univ, forall_true_left]
      refine ⟨fun ⟨hi, hj⟩ s ↦ ?_, fun h ↦ ⟨by simpa using h i, by simpa using h j⟩⟩
      split_ifs with hs
      · rcases hs with rfl | rfl <;> simp [hi, hj]
      · exact Set.mem_univ _
    rw [hpi, measureReal_iidPMF_pi]
    let S : Finset (Fin T) := {i, j}
    have hScard : S.card = 2 := Finset.card_pair hij'
    have hfac : ∀ s : Fin T,
        ((ProbabilityTheory.boolPMF pu).toMeasure).real
          (if s = i ∨ s = j then ({true} : Set Bool) else Set.univ) =
        if s ∈ S then (pu : ℝ) else 1 := fun s ↦ by
      have hs_mem : (s = i ∨ s = j) ↔ s ∈ S := by simp [S]
      by_cases hs : s ∈ S
      · rw [ite_eq_left (hs_mem.mpr hs), ite_eq_left hs,
          ProbabilityTheory.boolPMF_toMeasure_real_true]
      · rw [ite_eq_right (fun h ↦ hs (hs_mem.mp h)), ite_eq_right hs,
          MeasureTheory.probReal_univ]
    rw [Finset.prod_congr rfl fun s _ ↦ hfac s, Finset.prod_ite_mem, Finset.univ_inter,
      Finset.prod_const, hScard, sub_self]
  have hvar :
      ∑ f : Fin T → Bool, (μ f).toReal *
          (((Finset.univ.filter fun t : Fin T ↦ f t = true).card : ℝ) -
            (T : ℝ) * (pu : ℝ)) ^ 2 ≤
        (T : ℝ) * (pu : ℝ) := by
    have hbase := sum_toReal_card_filter_sub_sq_le μ P hp_single
    have hsum0 : ∑ i : Fin T, ∑ j ∈ Finset.univ.filter (fun j : Fin T ↦ i < j),
        ((μ.toMeasure).real {f : Fin T → Bool | P i f ∧ P j f} - (pu : ℝ) ^ 2) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦
        hcov_zero i j (Finset.mem_filter.mp hj).2
    rw [hsum0, mul_zero, add_zero] at hbase
    exact hbase
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hm_pos : 0 < (T : ℝ) * (pu : ℝ) := mul_pos hT_pos hpu
  have hsub :
      {f : Fin T → Bool |
        ((Finset.univ.filter fun t : Fin T ↦ f t = true).card : ℝ) <
          (pu : ℝ) * (1 - ε) * (T : ℝ)} ⊆
      {f : Fin T → Bool |
        ε * ((T : ℝ) * (pu : ℝ)) ≤
          |((Finset.univ.filter fun t : Fin T ↦ f t = true).card : ℝ) -
            (T : ℝ) * (pu : ℝ)|} := by
    intro f hf
    simp only [Set.mem_ofPred_eq] at hf ⊢
    exact (show ε * ((T : ℝ) * (pu : ℝ)) ≤
      -(((Finset.univ.filter fun t : Fin T ↦ f t = true).card : ℝ) - (T : ℝ) * (pu : ℝ)) by
        linarith).trans (neg_le_abs _)
  have hcheb :
      (μ.toMeasure).real
          {f : Fin T → Bool |
            ((Finset.univ.filter fun t : Fin T ↦ f t = true).card : ℝ) <
              (pu : ℝ) * (1 - ε) * (T : ℝ)} ≤
        1 / (ε ^ 2 * (T : ℝ) * (pu : ℝ)) := by
    calc
      (μ.toMeasure).real
          {f : Fin T → Bool |
            ((Finset.univ.filter fun t : Fin T ↦ f t = true).card : ℝ) <
              (pu : ℝ) * (1 - ε) * (T : ℝ)}
        ≤ (μ.toMeasure).real
            {f : Fin T → Bool |
              ε * ((T : ℝ) * (pu : ℝ)) ≤
                |((Finset.univ.filter fun t : Fin T ↦ f t = true).card : ℝ) -
                  (T : ℝ) * (pu : ℝ)|} := measureReal_mono hsub
      _ ≤ (∑ f : Fin T → Bool, (μ f).toReal *
            (((Finset.univ.filter fun t : Fin T ↦ f t = true).card : ℝ) -
              (T : ℝ) * (pu : ℝ)) ^ 2) / (ε * ((T : ℝ) * (pu : ℝ))) ^ 2 :=
          pmf_real_abs_sub_ge_le μ _ ((T : ℝ) * (pu : ℝ)) (ε * ((T : ℝ) * (pu : ℝ)))
            (mul_pos hε hm_pos)
      _ ≤ ((T : ℝ) * (pu : ℝ)) / (ε * ((T : ℝ) * (pu : ℝ))) ^ 2 :=
          div_le_div_of_nonneg_right hvar (sq_nonneg _)
      _ = 1 / (ε ^ 2 * (T : ℝ) * (pu : ℝ)) := by
          field_simp [hε.ne', hT_pos.ne', hpu.ne']
  have hcompl :
      {f : Fin T → Bool |
        (pu : ℝ) * (1 - ε) * (T : ℝ) ≤
          ((Finset.univ.filter fun t : Fin T ↦ f t = true).card : ℝ)} =
      ({f : Fin T → Bool |
        ((Finset.univ.filter fun t : Fin T ↦ f t = true).card : ℝ) <
          (pu : ℝ) * (1 - ε) * (T : ℝ)})ᶜ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_lt]
  rw [hcompl, MeasureTheory.probReal_compl_eq_one_sub MeasurableSet.of_discrete]
  linarith

/-- Clamped `unitInterval` parameter `p₁(n) = \nu C / (n \tilde{q}_n)` from Lemma 2. -/
def lemma2P1Unit (k' : ℝ) (β : unitInterval) (C : ℕ) (ν : ℝ) (n : ℕ) : unitInterval :=
  ⟨max 0 (min 1 (lemma2P1 k' β C ν n)), le_max_left _ _,
    max_le zero_le_one (min_le_left _ _)⟩

/-- Definitional unfolding of `lemma2P1Unit`. -/
lemma lemma2P1Unit_def (k' : ℝ) (β : unitInterval) (C : ℕ) (ν : ℝ) (n : ℕ) :
    (lemma2P1Unit k' β C ν n : ℝ) = max 0 (min 1 (lemma2P1 k' β C ν n)) := by rfl

/-- Clamped `unitInterval` parameter `p₂(n) = 1 - 1 / n` from Lemma 2. -/
def lemma2P2Unit (n : ℕ) : unitInterval :=
  ⟨lemma2P2 n, lemma2P2_nonneg n, lemma2P2_le_one n⟩

/-- Definitional unfolding of `lemma2P2Unit`. -/
lemma lemma2P2Unit_def (n : ℕ) : (lemma2P2Unit n : ℝ) = lemma2P2 n := by rfl

/-- Test count `T(n) = \lceil \tau n q_n \log_2 n \rceil` from Lemma 2. -/
def lemma2TestCount (k' : ℝ) (β : unitInterval) (τ : ℝ) (n : ℕ) : ℕ :=
  Nat.ceil (τ * ((n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n))

/-- Definitional unfolding of `lemma2TestCount`. -/
lemma lemma2TestCount_def (k' : ℝ) (β : unitInterval) (τ : ℝ) (n : ℕ) :
    lemma2TestCount k' β τ n =
      Nat.ceil (τ * ((n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n)) := by rfl

/-- **Asymptotic failure of single-phase `p_2 = 1 - 1/n` under Lemma 2's schedule**:
for any `k' > 0`, `0 < β < 1`, `C ≥ 2`, `ν > 0`, `0 < ε < 1`, and `τ > 0`, the total error
probability `randomGroupTestErrorProb` of the single-phase two-stage scheme (`lemma2P1Unit`,
`lemma2P2Unit`, `lemma2TestCount`, `twoStageDecoder`) under `markovInfectionPMF k' β hβ (m * C)`
converges to `1` as `m → ∞`. -/
theorem tendsto_randomGroupTestErrorProb_lemma2SinglePhase_one {k' : ℝ} (hk' : 0 < k')
    {β : unitInterval} (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1) {C : ℕ} (hC : 2 ≤ C)
    {ν ε τ : ℝ} (hν : 0 < ν) (hε0 : 0 < ε) (_hε1 : ε < 1) (hτ : 0 < τ) :
    let hC_pos : 0 < C := by omega
    Tendsto
      (fun m : ℕ ↦
        InformationTheory.randomGroupTestErrorProb
          (markovInfectionPMF k' β hβ (m * C))
          (twoStageMatrixPMF m C (lemma2TestCount k' β τ (m * C)) hC_pos
            (lemma2P1Unit k' β C ν (m * C)) (lemma2P2Unit (m * C)))
          (twoStageDecoder (lemma2P1Unit k' β C ν (m * C)) (lemma2P2Unit (m * C)) ε))
      atTop (nhds 1) := by
  intro hC_pos
  let nFn : ℕ → ℕ := fun m ↦ m * C
  let p₁Fn : ℕ → unitInterval := fun m ↦ lemma2P1Unit k' β C ν (nFn m)
  let p₂Fn : ℕ → unitInterval := fun m ↦ lemma2P2Unit (nFn m)
  let TFn : ℕ → ℕ := fun m ↦ lemma2TestCount k' β τ (nFn m)
  let puFn : ℕ → unitInterval := fun m ↦
    ⟨(p₁Fn m : ℝ) * (p₂Fn m : ℝ), mul_nonneg (p₁Fn m).2.1 (p₂Fn m).2.1,
      (mul_le_of_le_one_left (p₂Fn m).2.1 (p₁Fn m).2.2).trans (p₂Fn m).2.2⟩
  let G : ∀ m : ℕ, Set (Fin (nFn m) → Bool) := fun m ↦
    {u : Fin (m * C) → Bool | ∃ ℓ : Fin m,
      u ⟨ℓ.1 * C, by nlinarith [ℓ.2, hC]⟩ = false ∧
      u ⟨ℓ.1 * C + 1, by nlinarith [ℓ.2, hC]⟩ = true}
  have hmulC : Tendsto nFn atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun m hm ↦ hm.trans (Nat.le_mul_of_pos_right m hC_pos)⟩
  have hG_lim :
      Tendsto (fun m : ℕ ↦ ((markovInfectionPMF k' β hβ (nFn m)).toMeasure).real (G m))
        atTop (nhds 1) :=
    tendsto_prob_exists_inBlockBurstStart hk' hβ hβ1 hC
  have hp₁_ev : ∀ᶠ m : ℕ in atTop,
      (p₁Fn m : ℝ) = lemma2P1 k' β C ν (nFn m) ∧
      0 < lemma2P1 k' β C ν (nFn m) ∧ lemma2P1 k' β C ν (nFn m) < 1 := by
    filter_upwards [hmulC.eventually (tendsto_lemma2P1_pos_and_lt_one hk' hβ hC_pos hν).1]
      with m hm
    refine ⟨?_, hm.1, hm.2⟩
    dsimp only [p₁Fn]
    rw [lemma2P1Unit_def, min_eq_right hm.2.le, max_eq_right hm.1.le]
  have hp₂_lim : Tendsto (fun m : ℕ ↦ (p₂Fn m : ℝ)) atTop (nhds 1) := by
    refine tendsto_lemma2P2_atTop.comp hmulC |>.congr fun m ↦ ?_
    dsimp only [Function.comp_def, p₂Fn]
    rw [lemma2P2Unit_def]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hT_le : ∀ᶠ n : ℕ in atTop,
      (lemma2TestCount k' β τ n : ℝ) ≤
        (τ * (k' / (β : ℝ)) / (Real.log 2) ^ 2 + 1) * (Real.log (n : ℝ)) ^ 2 := by
    filter_upwards [eventually_gt_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog2_le : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
    have hlog_ge1 : (Real.log 2) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 :=
      sq_le_sq' (by linarith [hlog2_pos]) hlog2_le
    have hx_eq :
        τ * ((n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n) =
          (τ * (k' / (β : ℝ)) / (Real.log 2) ^ 2) * (Real.log (n : ℝ)) ^ 2 := by
      rw [markovAsymptoticQ_def, Real.logb]; field_simp [hn_pos.ne', hlog2_pos.ne']
    have hceil := Nat.ceil_lt_add_one
      (show 0 ≤ τ * ((n : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) n * Real.logb 2 n) by
        rw [hx_eq]; positivity)
    have h1_le : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
      have hlog3 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
        have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        rw [← Real.exp_le_exp, Real.exp_log hn_pos]
        exact h3.trans (by exact_mod_cast (by omega : (3 : ℕ) ≤ n))
      nlinarith
    rw [lemma2TestCount_def]
    linarith [hceil, hx_eq, h1_le]
  have hret_lim : Tendsto (fun m : ℕ ↦ (p₂Fn m : ℝ) ^ (TFn m)) atTop (nhds 1) := by
    have hret := (tendsto_one_sub_inv_pow_of_le_log_sq (lemma2TestCount k' β τ)
      (τ * (k' / (β : ℝ)) / (Real.log 2) ^ 2 + 1) hT_le).comp hmulC
    refine hret.congr fun m ↦ ?_
    dsimp only [Function.comp_def, p₂Fn, TFn]
    rw [lemma2P2Unit_def, lemma2P2_def]
  have hTpu_atTop : Tendsto (fun m : ℕ ↦ (TFn m : ℝ) * (puFn m : ℝ)) atTop atTop := by
    have hC_posR : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC_pos
    have hL_pos : 0 < k' + (k' / (β : ℝ) - k') / (C : ℝ) := by
      have hk_ge : k' ≤ k' / (β : ℝ) := (le_div_iff₀ hβ).mpr (mul_le_of_le_one_right hk'.le β.2.2)
      have h2 : 0 ≤ (k' / (β : ℝ) - k') / (C : ℝ) := div_nonneg (sub_nonneg.mpr hk_ge) hC_posR.le
      linarith
    have hplogb_lim :
        Tendsto (fun m : ℕ ↦ (p₁Fn m : ℝ) * (p₂Fn m : ℝ) * Real.logb 2 (nFn m))
          atTop (nhds (ν / (k' + (k' / (β : ℝ) - k') / (C : ℝ)))) := by
      have hinv := (tendsto_inv_mul_lemma2P1_lemma2P2_logb hk' hβ hC_pos hν).comp hmulC
      have hinv2 := hinv.inv₀ (div_pos hL_pos hν).ne'
      have hlim0 :
          Tendsto (fun m : ℕ ↦ lemma2P1 k' β C ν (nFn m) * lemma2P2 (nFn m) * Real.logb 2 (nFn m))
            atTop (nhds (ν / (k' + (k' / (β : ℝ) - k') / (C : ℝ)))) := by
        simpa [Function.comp_def, one_div, inv_div] using hinv2
      refine hlim0.congr' ?_
      filter_upwards [hp₁_ev] with m hm
      dsimp only [p₂Fn]
      rw [hm.1, lemma2P2Unit_def]
    have hplogb_pos : 0 < ν / (k' + (k' / (β : ℝ) - k') / (C : ℝ)) := div_pos hν hL_pos
    have hlogb_atTop : Tendsto (fun m : ℕ ↦ Real.logb 2 (nFn m)) atTop atTop :=
      ((Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).comp hmulC
    have hprod_atTop :
        Tendsto
          (fun m : ℕ ↦
            (τ * (k' / (β : ℝ))) * ((p₁Fn m : ℝ) * (p₂Fn m : ℝ) * Real.logb 2 (nFn m)) *
              Real.logb 2 (nFn m))
          atTop atTop :=
      ((tendsto_const_nhds.mul hplogb_lim).pos_mul_atTop
        (mul_pos (mul_pos hτ (div_pos hk' hβ)) hplogb_pos) hlogb_atTop)
    refine tendsto_atTop_mono' atTop ?_ hprod_atTop
    filter_upwards [hmulC.eventually (eventually_gt_atTop 1), hp₁_ev] with m hm _
    have hn_pos : (0 : ℝ) < (nFn m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpu_nn : 0 ≤ (puFn m : ℝ) := (puFn m).2.1
    have hle_ceil :
        τ * ((nFn m : ℝ) * markovAsymptoticQ (k' / (β : ℝ)) (nFn m) * Real.logb 2 (nFn m)) ≤
          (TFn m : ℝ) := by
      dsimp only [TFn]
      rw [lemma2TestCount_def]
      exact Nat.le_ceil _
    have hmul_le := mul_le_mul_of_nonneg_right hle_ceil hpu_nn
    refine hmul_le.trans_eq' ?_
    dsimp only [puFn]
    rw [markovAsymptoticQ_def]
    field_simp [hn_pos.ne']
  have hbin_lim :
      Tendsto
        (fun m : ℕ ↦ 1 - 1 / (ε ^ 2 * (TFn m : ℝ) * (puFn m : ℝ)))
        atTop (nhds 1) := by
    have hden_atTop : Tendsto (fun m : ℕ ↦ ε ^ 2 * ((TFn m : ℝ) * (puFn m : ℝ))) atTop atTop :=
      hTpu_atTop.const_mul_atTop (sq_pos_of_pos hε0)
    have hinv0 : Tendsto (fun m : ℕ ↦ 1 / (ε ^ 2 * (TFn m : ℝ) * (puFn m : ℝ))) atTop (nhds 0) :=
      (tendsto_const_nhds (x := (1 : ℝ)).div_atTop hden_atTop).congr fun m ↦ by ring
    simpa using tendsto_const_nhds.sub hinv0
  have hlow_lim :
      Tendsto
        (fun m : ℕ ↦
          ((markovInfectionPMF k' β hβ (nFn m)).toMeasure).real (G m) *
            ((p₂Fn m : ℝ) ^ (TFn m) * (1 - 1 / (ε ^ 2 * (TFn m : ℝ) * (puFn m : ℝ)))))
        atTop (nhds 1) := by
    simpa using hG_lim.mul (hret_lim.mul hbin_lim)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [hmulC.eventually (eventually_gt_atTop 1), hp₁_ev,
      hp₂_lim (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
      hTpu_atTop.eventually_gt_atTop 0] with m _ hp₁ hp₂ hTpu
    have hT_pos : 0 < TFn m := by
      by_contra hT0
      have hTz : TFn m = 0 := by omega
      simp [hTz] at hTpu
    have hp₂_pos : 0 < (p₂Fn m : ℝ) := by
      have hp₂' : (1 / 2 : ℝ) < (p₂Fn m : ℝ) := hp₂
      linarith
    have hpu_pos : 0 < (puFn m : ℝ) := mul_pos (hp₁.1 ▸ hp₁.2.1) hp₂_pos
    have hG_bound : ∀ u ∈ G m,
        (p₂Fn m : ℝ) ^ (TFn m) * (1 - 1 / (ε ^ 2 * (TFn m : ℝ) * (puFn m : ℝ))) ≤
          ((twoStageMatrixPMF m C (TFn m) hC_pos (p₁Fn m) (p₂Fn m)).toMeasure).real
            {X : Fin (TFn m) → Fin (nFn m) → Bool |
              twoStageDecoder (p₁Fn m) (p₂Fn m) ε X (InformationTheory.groupTestOutcome X u) ≠
                u} := by
      intro u hu
      obtain ⟨ℓ, hu0, hu1⟩ := hu
      let i₀ : Fin (m * C) := ⟨ℓ.1 * C, by nlinarith [ℓ.2, hC]⟩
      have hbin := iidPMF_boolPMF_tail_lower_bound (TFn m) (puFn m) ε hT_pos hpu_pos hε0
      have hfp := singlePhase_blockPair_fp_lower_bound hC ℓ (TFn m) (p₁Fn m) (p₂Fn m) ε u hu0 hu1
      rw [singlePhaseBinomialTailProb_def] at hfp
      dsimp only at hfp
      have hsub_ne :
          {X : Fin (TFn m) → Fin (nFn m) → Bool |
            twoStageDecoder (p₁Fn m) (p₂Fn m) ε X
              (InformationTheory.groupTestOutcome X u) i₀ = true} ⊆
          {X : Fin (TFn m) → Fin (nFn m) → Bool |
            twoStageDecoder (p₁Fn m) (p₂Fn m) ε X
              (InformationTheory.groupTestOutcome X u) ≠ u} := by
        intro X hX heq
        have hval := congrArg (fun f : Fin (nFn m) → Bool ↦ f i₀) heq
        simp only [Set.mem_ofPred_eq] at hX
        rw [hX, hu0] at hval
        exact Bool.noConfusion hval
      exact (mul_le_mul_of_nonneg_left hbin (pow_nonneg (p₂Fn m).2.1 _)).trans
        (hfp.trans (measureReal_mono hsub_ne))
    let hGf : Finset (Fin (nFn m) → Bool) := Finset.univ.filter fun u ↦ u ∈ G m
    have hG_sum :
        ((markovInfectionPMF k' β hβ (nFn m)).toMeasure).real (G m) =
          ∑ u ∈ hGf, (markovInfectionPMF k' β hβ (nFn m) u).toReal := by
      have hG_eq : G m = (hGf : Set (Fin (nFn m) → Bool)) := by ext u; simp [hGf]
      rw [hG_eq, Measure.real, PMF.toMeasure_apply_finset,
        ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _)]
    have herr_swap :
        InformationTheory.randomGroupTestErrorProb
            (markovInfectionPMF k' β hβ (nFn m))
            (twoStageMatrixPMF m C (TFn m) hC_pos (p₁Fn m) (p₂Fn m))
            (twoStageDecoder (p₁Fn m) (p₂Fn m) ε) =
          ∑ u : Fin (nFn m) → Bool, (markovInfectionPMF k' β hβ (nFn m) u).toReal *
            ((twoStageMatrixPMF m C (TFn m) hC_pos (p₁Fn m) (p₂Fn m)).toMeasure).real
              {X : Fin (TFn m) → Fin (nFn m) → Bool |
                twoStageDecoder (p₁Fn m) (p₂Fn m) ε X
                  (InformationTheory.groupTestOutcome X u) ≠ u} := by
      rw [InformationTheory.randomGroupTestErrorProb_eq_sum_swap]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      congr 1
      let Su : Finset (Fin (TFn m) → Fin (nFn m) → Bool) :=
        Finset.univ.filter fun X ↦
          twoStageDecoder (p₁Fn m) (p₂Fn m) ε X (InformationTheory.groupTestOutcome X u) ≠ u
      have hSu :
          {X : Fin (TFn m) → Fin (nFn m) → Bool |
            twoStageDecoder (p₁Fn m) (p₂Fn m) ε X
              (InformationTheory.groupTestOutcome X u) ≠ u} =
          (Su : Set (Fin (TFn m) → Fin (nFn m) → Bool)) := by
        ext X; simp [Su]
      rw [hSu, Measure.real, PMF.toMeasure_apply_finset,
        ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), Finset.sum_filter]
      refine Finset.sum_congr rfl fun X _ ↦ ?_
      by_cases hX : twoStageDecoder (p₁Fn m) (p₂Fn m) ε X
          (InformationTheory.groupTestOutcome X u) = u
      · simp [hX]
      · simp [hX]
    rw [herr_swap, hG_sum, Finset.sum_mul]
    calc
      ∑ u ∈ hGf, (markovInfectionPMF k' β hβ (nFn m) u).toReal *
          ((p₂Fn m : ℝ) ^ (TFn m) * (1 - 1 / (ε ^ 2 * (TFn m : ℝ) * (puFn m : ℝ))))
        ≤ ∑ u ∈ hGf, (markovInfectionPMF k' β hβ (nFn m) u).toReal *
            ((twoStageMatrixPMF m C (TFn m) hC_pos (p₁Fn m) (p₂Fn m)).toMeasure).real
              {X : Fin (TFn m) → Fin (nFn m) → Bool |
                twoStageDecoder (p₁Fn m) (p₂Fn m) ε X
                  (InformationTheory.groupTestOutcome X u) ≠ u} :=
          Finset.sum_le_sum fun u hu ↦
            mul_le_mul_of_nonneg_left (hG_bound u (Finset.mem_filter.mp hu).2) ENNReal.toReal_nonneg
      _ ≤ ∑ u : Fin (nFn m) → Bool, (markovInfectionPMF k' β hβ (nFn m) u).toReal *
            ((twoStageMatrixPMF m C (TFn m) hC_pos (p₁Fn m) (p₂Fn m)).toMeasure).real
              {X : Fin (TFn m) → Fin (nFn m) → Bool |
                twoStageDecoder (p₁Fn m) (p₂Fn m) ε X
                  (InformationTheory.groupTestOutcome X u) ≠ u} :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦
            mul_nonneg ENNReal.toReal_nonneg measureReal_nonneg
  · exact Eventually.of_forall fun _ ↦ InformationTheory.randomGroupTestErrorProb_le_one _ _ _

/-- **Asymptotic disproof of Lemma 2 (`\label{lem:finaltestbound}`,
`Proof_of_thm_1/proof.tex:317-328`, `arXiv:2501.12588v3`)**: for every valid parameter tuple
(`0 < k'`, `0 < β < 1`, `2 ≤ C`, `0 < ν`, `0 < ε < 1`, `0 < τ`), the single-phase error probability
with `p_1 = ν C / (n q̃_n)`, `p_2 = 1 - 1 / n`, and `T = ⌈τ n q_n log₂ n⌉` does not converge to
`0` as `m → ∞` along `n = m * C`. -/
theorem not_tendsto_randomGroupTestErrorProb_lemma2SinglePhase_zero {k' : ℝ} (hk' : 0 < k')
    {β : unitInterval} (hβ : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1) {C : ℕ} (hC : 2 ≤ C)
    {ν ε τ : ℝ} (hν : 0 < ν) (hε0 : 0 < ε) (hε1 : ε < 1) (hτ : 0 < τ) :
    let hC_pos : 0 < C := by omega
    ¬ Tendsto
        (fun m : ℕ ↦
          InformationTheory.randomGroupTestErrorProb
            (markovInfectionPMF k' β hβ (m * C))
            (twoStageMatrixPMF m C (lemma2TestCount k' β τ (m * C)) hC_pos
              (lemma2P1Unit k' β C ν (m * C)) (lemma2P2Unit (m * C)))
            (twoStageDecoder (lemma2P1Unit k' β C ν (m * C)) (lemma2P2Unit (m * C)) ε))
        atTop (nhds 0) := by
  intro hC_pos hzero
  have hone := tendsto_randomGroupTestErrorProb_lemma2SinglePhase_one hk' hβ hβ1 hC hν hε0 hε1 hτ
  exact one_ne_zero (tendsto_nhds_unique hone hzero)

end AsymptoticDisproof

/-! ### Finite explicit `p_2 = 1 - 1 / n` counterexample -/

section FiniteCounterexample

/-- **Lemma 2 (`\label{lem:finaltestbound}`, Appendix B) finite single-phase `p_2 = 1 - 1/n`
counterexample**: for `m = 2`, `C = 2` (`n = 4`), `T = 2`, `p₁ = 1 / 2`,
`p₂ = 1 - 1 / 4 = 3 / 4`, `\varepsilon = 1 / 2`, and `u = ![false, true, false, false]`, item `0`
is uninfected (`u 0 = false`), item `1` in the same block is infected (`u 1 = true`), and the
single-phase decoder `twoStageDecoder p₁ p₂ ε` commits a false positive on item `0` with
probability at least `9 / 64 > 0`. -/
theorem singlePhase_p2_one_sub_inv_counterexample :
    let m : ℕ := 2
    let C : ℕ := 2
    let hC : 0 < C := by decide
    let T : ℕ := 2
    let p₁ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let p₂ : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
    let ε : ℝ := 1 / 2
    let u : Fin (m * C) → Bool := ![false, true, false, false]
    (p₂ : ℝ) = 1 - 1 / ((m * C : ℕ) : ℝ) ∧
      u ⟨0, by decide⟩ = false ∧
      u ⟨1, by decide⟩ = true ∧
      0 < (9 / 64 : ℝ) ∧
      (9 / 64 : ℝ) ≤
        ((twoStageMatrixPMF m C T hC p₁ p₂).toMeasure).real
          {X : Fin T → Fin (m * C) → Bool |
            twoStageDecoder p₁ p₂ ε X (InformationTheory.groupTestOutcome X u) ⟨0, by decide⟩ =
              true} := by
  dsimp only
  let p₁ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p₂ : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let ε : ℝ := 1 / 2
  let u : Fin (2 * 2) → Bool := ![false, true, false, false]
  have hp₂ : (p₂ : ℝ) = 1 - 1 / ((2 * 2 : ℕ) : ℝ) := by norm_num [p₂]
  have hu0 : u ⟨0, by decide⟩ = false := by rfl
  have hu1 : u ⟨1, by decide⟩ = true := by rfl
  refine ⟨hp₂, hu0, hu1, by norm_num, ?_⟩
  let pu : unitInterval :=
    ⟨(p₁ : ℝ) * (p₂ : ℝ), mul_nonneg p₁.2.1 p₂.2.1,
      (mul_le_of_le_one_left p₂.2.1 p₁.2.2).trans p₂.2.2⟩
  have hlow := singlePhase_p2_one_sub_inv_infectedBlock_fp_lower_bound
    (by decide : 1 ≤ 2) (by decide : 2 ≤ 2) 2 p₁ p₂ hp₂ ε u hu0 hu1
  rw [singlePhaseBinomialTailProb_def] at hlow
  dsimp only at hlow
  let f₁ : Fin 2 → Bool := ![true, true]
  let f₂ : Fin 2 → Bool := ![true, false]
  have hf₁₂ : f₁ ≠ f₂ := by decide
  let S₀ : Finset (Fin 2 → Bool) := {f₁, f₂}
  have hS₀_sub :
      (S₀ : Set (Fin 2 → Bool)) ⊆
        {f : Fin 2 → Bool |
          (p₁ : ℝ) * (p₂ : ℝ) * (1 - ε) * (2 : ℝ) ≤
            ((Finset.univ.filter fun t : Fin 2 ↦ f t = true).card : ℝ)} := by
    intro f hf
    dsimp only [S₀] at hf
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hf
    simp only [Set.mem_ofPred_eq]
    rcases hf with hf1 | hf2
    · rw [hf1]
      have hcard : (Finset.univ.filter fun t : Fin 2 ↦ f₁ t = true).card = 2 := by decide
      rw [hcard]; norm_num [p₁, p₂, ε]
    · rw [hf2]
      have hcard : (Finset.univ.filter fun t : Fin 2 ↦ f₂ t = true).card = 1 := by decide
      rw [hcard]; norm_num [p₁, p₂, ε]
  have hS₀_le :
      ((PMF.iidPMF 2 (ProbabilityTheory.boolPMF pu)).toMeasure).real (S₀ : Set (Fin 2 → Bool)) ≤
        ((PMF.iidPMF 2 (ProbabilityTheory.boolPMF pu)).toMeasure).real
          {f : Fin 2 → Bool |
            (p₁ : ℝ) * (p₂ : ℝ) * (1 - ε) * (2 : ℝ) ≤
              ((Finset.univ.filter fun t : Fin 2 ↦ f t = true).card : ℝ)} :=
    MeasureTheory.measureReal_mono hS₀_sub
  have htrue : (ProbabilityTheory.boolPMF pu true).toReal = 3 / 8 := by
    rw [ProbabilityTheory.toReal_boolPMF_true]; norm_num [pu, p₁, p₂]
  have hfalse : (ProbabilityTheory.boolPMF pu false).toReal = 5 / 8 := by
    rw [ProbabilityTheory.toReal_boolPMF_false]; norm_num [pu, p₁, p₂]
  have hS₀_val :
      ((PMF.iidPMF 2 (ProbabilityTheory.boolPMF pu)).toMeasure).real
        (S₀ : Set (Fin 2 → Bool)) = 3 / 8 := by
    rw [Measure.real, PMF.toMeasure_apply_finset,
      ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _)]
    dsimp only [S₀]
    rw [Finset.sum_pair hf₁₂, PMF.iidPMF_apply, PMF.iidPMF_apply, ENNReal.toReal_prod,
      ENNReal.toReal_prod, Fin.prod_univ_two, Fin.prod_univ_two]
    dsimp only [f₁, f₂]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [htrue, hfalse]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hS₀_le (sq_nonneg (1 - 1 / ((2 * 2 : ℕ) : ℝ)))
  rw [hS₀_val] at hmul
  exact (by linarith : (9 / 64 : ℝ) ≤ (1 - 1 / ((2 * 2 : ℕ) : ℝ)) ^ 2 * (3 / 8 : ℝ)).trans
    (hmul.trans hlow)

end FiniteCounterexample

end Papers.arxiv_2501_12588

end

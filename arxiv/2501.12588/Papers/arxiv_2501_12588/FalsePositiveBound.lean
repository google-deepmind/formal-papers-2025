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

public import PaperLib.Probability.Concentration.ChernoffKL
public import Papers.arxiv_2501_12588.Defs

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Error Analysis, False-Negative KL Bound, and False-Positive Bounds (`arXiv:2501.12588v3`)

Formalization of the single-item union bound, false-negative Kullback--Leibler Chernoff bound,
conditional COMP masking probability analysis (Lemma 1 in Appendix A), and uninfected-block
false-positive upper bound from Aditya Narayan Ravi and Ilan Shomorony,
*"Fundamental Limits of Non-Adaptive Group Testing with Markovian Correlation"*
(`arXiv:2501.12588v3`, Section IV-B and Appendix A).

## Main declarations

- **Union bound & FN/FP decomposition**: `randomGroupTestErrorProb_le_sum`,
  `randomGroupTestErrorProb_twoStageDecoder_le`,
  `randomGroupTestErrorProb_twoStageDecoder_fn_fp_le`.
- **False-negative KL Chernoff bound**: `prob_twoStageDecoder_false_of_infected_le`.
- **Conditional COMP masking probability (Lemma 1)**: `singleTestMaskProb`,
  `singleTestMaskProb_def`, `singleTestMaskProb_apply_of_pos`, `condCompMaskProb`,
  `condCompMaskProb_def`, `condCompMaskProb_antitone`, `condCompMaskProb_one_le`,
  `lem_nonIncreasing_part2_counterexample`.
- **Uninfected-block false-positive upper bound**:
  `prob_twoStageDecoder_true_of_uninfectedBlock_le`.

## Source correspondence

- **Section IV-B (`Proof_of_thm_1/proof.tex`)**:
  - Union bound over per-item decoding errors:
    `randomGroupTestErrorProb_le_sum`, `randomGroupTestErrorProb_twoStageDecoder_le`.
  - False-negative / false-positive decomposition:
    `randomGroupTestErrorProb_twoStageDecoder_fn_fp_le`.
  - False-negative binary-KL Chernoff bound:
    `prob_twoStageDecoder_false_of_infected_le`.
- **Appendix A (`Appendix/FPupperbound.tex`)**:
  - Single-test conditional COMP masking probability `p_{\mathrm{FP}}` and `γ`-test conditional
    masking probability `f(\gamma)`: `singleTestMaskProb`, `condCompMaskProb`.
  - Lemma 1, Part 1 (monotonicity `f(\gamma_2) \le f(\gamma_1)` for `\gamma_1 \le \gamma_2`):
    `condCompMaskProb_antitone`.
  - Lemma 1, Part 2 at `\gamma = 1` (`f(1) \le r_n`): `condCompMaskProb_one_le`.
  - Counterexample to Lemma 1, Part 2 for `\gamma = 2` (see `Papers/arxiv_2501_12588/README.md`
    `## Formalization Notes`): `lem_nonIncreasing_part2_counterexample`.
- **Two-phase achievability Phase 1**:
  - Uninfected-block multi-test false-positive bound:
    `prob_twoStageDecoder_true_of_uninfectedBlock_le`.

## Formalization notes

- **Lemma 1 (`lem:non-increasing`, Appendix A)**: The paper states `f(\gamma) \le r_n^\gamma`
  for all `\gamma`, deriving it via Jensen's inequality on `\Phi(A) = 1 - 2^A` at `\gamma = 1`
  and raising to the `\gamma`-th power without accounting for the non-concavity of
  `(1 - 2^A)^\gamma` when `\gamma \ge 2`. While the bound holds at `\gamma = 1`
  (`condCompMaskProb_one_le`), it fails for `\gamma = 2`: `lem_nonIncreasing_part2_counterexample`
  constructs an explicit counterexample (`m = 2, C = 2, p_1 = p_2 = \beta = 1/2, k' = 1/500`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2501_12588

/-! ### Finite PMF and i.i.d. product helpers -/

section Helpers

private lemma measureReal_pmf_eq_sum {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) (s : Set α) [DecidablePred (· ∈ s)] :
    (μ.toMeasure).real s = ∑ a : α, if a ∈ s then (μ a).toReal else 0 := by
  let sf : Finset α := Finset.univ.filter fun a ↦ a ∈ s
  have hsf : (sf : Set α) = s := by ext a; simp [sf]
  have h1 : (μ.toMeasure).real s = (μ.toMeasure).real (sf : Set α) := congrArg _ hsf.symm
  rw [h1, ← MeasureTheory.sum_measureReal_singleton (μ := μ.toMeasure) (s := sf),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ s
  · rw [ite_eq_left ha, ite_eq_left ha, Measure.real,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]
  · rw [ite_eq_right ha, ite_eq_right ha]

private lemma sum_toReal_pmf_eq_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) :
    (∑ a : α, (μ a).toReal) = 1 := by
  have h : (μ.toMeasure).real Set.univ = ∑ a : α, (μ a).toReal := by
    simpa using measureReal_pmf_eq_sum μ Set.univ
  rw [← h, MeasureTheory.probReal_univ]

private lemma measureReal_map_pmf {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : PMF α) {f : α → β} (hf : Measurable f) {s : Set β} (hs : MeasurableSet s) :
    ((μ.map f).toMeasure).real s = (μ.toMeasure).real (f ⁻¹' s) := by
  rw [Measure.real, ← PMF.toMeasure_map f μ hf, Measure.map_apply hf hs, Measure.real]

private lemma toMeasure_iidPMF_eq_pi {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (n : ℕ) (μ : PMF α) :
    (PMF.iidPMF n μ).toMeasure = Measure.pi fun _ : Fin n ↦ μ.toMeasure := by
  refine Measure.ext_of_singleton fun f ↦ ?_
  have hpi : ({f} : Set (Fin n → α)) = Set.univ.pi fun t : Fin n ↦ {f t} := by
    ext g; simp [funext_iff]
  have hsing : ∀ t : Fin n, μ.toMeasure {f t} = μ (f t) := fun t ↦
    PMF.toMeasure_apply_singleton μ (f t) (measurableSet_singleton (f t))
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton f), PMF.iidPMF_apply, hpi,
    Measure.pi_pi]
  simp only [hsing]

private lemma iIndepFun_eval_iidPMF {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (n : ℕ) (μ : PMF α) :
    iIndepFun (fun (t : Fin n) (f : Fin n → α) ↦ f t) (PMF.iidPMF n μ).toMeasure := by
  rw [toMeasure_iidPMF_eq_pi]
  exact iIndepFun_pi fun _ ↦ aemeasurable_id

private lemma sum_iidPMF_mul_prod {N : ℕ} (μ : PMF Bool) (f : Fin N → Bool → ℝ) :
    (∑ w : Fin N → Bool, (PMF.iidPMF N μ w).toReal * ∏ ℓ : Fin N, f ℓ (w ℓ)) =
      ∏ ℓ : Fin N, ((μ true).toReal * f ℓ true + (μ false).toReal * f ℓ false) := by
  induction N with
  | zero =>
    rw [Fintype.sum_unique, Fin.prod_univ_zero, Fin.prod_univ_zero, PMF.iidPMF_zero,
      PMF.pure_apply, ite_eq_left (Subsingleton.elim _ _)]
    simp
  | succ N ih =>
    let e : Bool × (Fin N → Bool) ≃ (Fin (N + 1) → Bool) :=
      Fin.snocEquiv (fun _ : Fin (N + 1) ↦ Bool)
    rw [← e.sum_comp, Fintype.sum_prod_type_right]
    have hterm : ∀ (tl : Fin N → Bool) (hd : Bool),
        (PMF.iidPMF (N + 1) μ (e (hd, tl))).toReal * ∏ ℓ : Fin (N + 1), f ℓ (e (hd, tl) ℓ) =
          ((PMF.iidPMF N μ tl).toReal * ∏ j : Fin N, f j.castSucc (tl j)) *
            ((μ hd).toReal * f (Fin.last N) hd) := by
      intro tl hd
      rw [PMF.iidPMF_apply, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, ENNReal.toReal_mul]
      have hcast_pmf : (∏ j : Fin N, μ (e (hd, tl) j.castSucc)) = ∏ j : Fin N, μ (tl j) :=
        Finset.prod_congr rfl fun j _ ↦ by
          dsimp only [e]; rw [Fin.snocEquiv_apply, Fin.snoc_castSucc (α := fun _ ↦ Bool)]
      have hlast_pmf : μ (e (hd, tl) (Fin.last N)) = μ hd := by
        dsimp only [e]; rw [Fin.snocEquiv_apply, Fin.snoc_last (α := fun _ ↦ Bool)]
      have hcast_f : (∏ j : Fin N, f j.castSucc (e (hd, tl) j.castSucc)) =
          ∏ j : Fin N, f j.castSucc (tl j) :=
        Finset.prod_congr rfl fun j _ ↦ by
          dsimp only [e]; rw [Fin.snocEquiv_apply, Fin.snoc_castSucc (α := fun _ ↦ Bool)]
      have hlast_f : f (Fin.last N) (e (hd, tl) (Fin.last N)) = f (Fin.last N) hd := by
        dsimp only [e]; rw [Fin.snocEquiv_apply, Fin.snoc_last (α := fun _ ↦ Bool)]
      rw [hcast_pmf, hlast_pmf, hcast_f, hlast_f, ← PMF.iidPMF_apply]; ring
    simp_rw [hterm, ← Finset.mul_sum, Fintype.sum_bool, ← Finset.sum_mul, ih,
      Fin.prod_univ_castSucc]

private lemma sum_iidPMF_boolPMF_forall_false {N : ℕ} (p : unitInterval) (S : Finset (Fin N)) :
    (∑ z : Fin N → Bool,
      if ∀ j ∈ S, z j = false then (PMF.iidPMF N (ProbabilityTheory.boolPMF p) z).toReal
      else 0) =
    (1 - (p : ℝ)) ^ S.card := by
  have hpt : ∀ z : Fin N → Bool,
      (if ∀ j ∈ S, z j = false then (PMF.iidPMF N (ProbabilityTheory.boolPMF p) z).toReal
        else 0) =
      (PMF.iidPMF N (ProbabilityTheory.boolPMF p) z).toReal *
        ∏ j : Fin N, (if j ∈ S then (if z j = false then (1 : ℝ) else 0) else 1) := by
    intro z
    by_cases hz : ∀ j ∈ S, z j = false
    · rw [ite_eq_left hz, Finset.prod_eq_one
        (fun j _ ↦ by by_cases hj : j ∈ S <;> simp [hj, hz]), mul_one]
    · rw [ite_eq_right hz]
      push Not at hz
      obtain ⟨j₀, hj₀S, hj₀⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀S, hj₀]), mul_zero]
  simp_rw [hpt]
  rw [sum_iidPMF_mul_prod (f := fun j b ↦ if j ∈ S then if b = false then (1 : ℝ) else 0 else 1)]
  have hfac : ∀ j : Fin N,
      ((ProbabilityTheory.boolPMF p true).toReal *
          (if j ∈ S then (if true = false then (1 : ℝ) else 0) else 1) +
        (ProbabilityTheory.boolPMF p false).toReal *
          (if j ∈ S then (if false = false then (1 : ℝ) else 0) else 1)) =
      if j ∈ S then 1 - (p : ℝ) else 1 := fun j ↦ by
    rw [ProbabilityTheory.toReal_boolPMF_true, ProbabilityTheory.toReal_boolPMF_false]
    by_cases hj : j ∈ S <;> simp [hj]
  rw [Finset.prod_congr rfl fun j _ ↦ hfac j, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

private lemma sum_iidPMF_true_and_not_forall_false {N : ℕ} (p : unitInterval)
    (i₀ : Fin N) (S : Finset (Fin N)) (hi₀ : i₀ ∉ S) :
    (∑ z : Fin N → Bool,
      if z i₀ = true ∧ ¬ (∀ j ∈ S, z j = false) then
        (PMF.iidPMF N (ProbabilityTheory.boolPMF p) z).toReal
      else 0) = (p : ℝ) * (1 - (1 - (p : ℝ)) ^ S.card) := by
  let μ := PMF.iidPMF N (ProbabilityTheory.boolPMF p)
  have hdecomp : ∀ z : Fin N → Bool,
      (if z i₀ = true ∧ ¬ (∀ j ∈ S, z j = false) then (μ z).toReal else 0) =
        (μ z).toReal -
          (if ∀ j ∈ ({i₀} : Finset (Fin N)), z j = false then (μ z).toReal else 0) -
          (if ∀ j ∈ S, z j = false then (μ z).toReal else 0) +
          (if ∀ j ∈ insert i₀ S, z j = false then (μ z).toReal else 0) := by
    intro z
    by_cases hzi : z i₀ = true <;> by_cases hall : ∀ j ∈ S, z j = false
    · have hni : ¬ (∀ j ∈ ({i₀} : Finset (Fin N)), z j = false) :=
        fun h ↦ Bool.false_ne_true ((h i₀ (Finset.mem_singleton_self i₀)).symm.trans hzi)
      have hnins : ¬ (∀ j ∈ insert i₀ S, z j = false) :=
        fun h ↦ Bool.false_ne_true ((h i₀ (Finset.mem_insert_self i₀ S)).symm.trans hzi)
      rw [ite_eq_right (fun h ↦ h.2 hall), ite_eq_right hni, ite_eq_left hall, ite_eq_right hnins]
      ring
    · have hni : ¬ (∀ j ∈ ({i₀} : Finset (Fin N)), z j = false) :=
        fun h ↦ Bool.false_ne_true ((h i₀ (Finset.mem_singleton_self i₀)).symm.trans hzi)
      have hnins : ¬ (∀ j ∈ insert i₀ S, z j = false) :=
        fun h ↦ hall fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
      rw [ite_eq_left ⟨hzi, hall⟩, ite_eq_right hni, ite_eq_right hall, ite_eq_right hnins]; ring
    · have hzf : z i₀ = false := Bool.eq_false_iff.mpr hzi
      have hi : ∀ j ∈ ({i₀} : Finset (Fin N)), z j = false := by simp [hzf]
      have hins : ∀ j ∈ insert i₀ S, z j = false := fun j hj ↦
        (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ hzf) (hall j)
      rw [ite_eq_right (fun h ↦ hzi h.1), ite_eq_left hi, ite_eq_left hall, ite_eq_left hins]; ring
    · have hzf : z i₀ = false := Bool.eq_false_iff.mpr hzi
      have hi : ∀ j ∈ ({i₀} : Finset (Fin N)), z j = false := by simp [hzf]
      have hnins : ¬ (∀ j ∈ insert i₀ S, z j = false) :=
        fun h ↦ hall fun j hj ↦ h j (Finset.mem_insert_of_mem hj)
      rw [ite_eq_right (fun h ↦ hzi h.1), ite_eq_left hi, ite_eq_right hall, ite_eq_right hnins]
      ring
  rw [Finset.sum_congr rfl fun z _ ↦ hdecomp z, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, sum_toReal_pmf_eq_one, sum_iidPMF_boolPMF_forall_false,
    sum_iidPMF_boolPMF_forall_false, sum_iidPMF_boolPMF_forall_false, Finset.card_singleton,
    Finset.card_insert_of_notMem hi₀, pow_one, pow_succ']
  ring

end Helpers

/-! ### Union bound and false-negative / false-positive decomposition -/

section UnionBound

/-- **Per-item union bound**: the ensemble decoding error probability of
any decoder `g` is bounded by the sum over items `i : Fin n` of the single-item error
probabilities. -/
theorem randomGroupTestErrorProb_le_sum {T n : ℕ} (μ : PMF (Fin n → Bool))
    (ν : PMF (Fin T → Fin n → Bool))
    (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → (Fin n → Bool)) :
    InformationTheory.randomGroupTestErrorProb μ ν g ≤
      ∑ i : Fin n, ∑ u : Fin n → Bool, (μ u).toReal *
        (ν.toMeasure).real {X | g X (InformationTheory.groupTestOutcome X u) i ≠ u i} := by
  classical
  rw [InformationTheory.randomGroupTestErrorProb_eq_sum_swap]
  have hinner : ∀ u : Fin n → Bool,
      (∑ X : Fin T → Fin n → Bool,
        if g X (InformationTheory.groupTestOutcome X u) = u then (0 : ℝ) else (ν X).toReal) ≤
      ∑ i : Fin n, (ν.toMeasure).real
        {X | g X (InformationTheory.groupTestOutcome X u) i ≠ u i} := by
    intro u
    have hpt : ∀ X : Fin T → Fin n → Bool,
        (if g X (InformationTheory.groupTestOutcome X u) = u then (0 : ℝ) else (ν X).toReal) ≤
        ∑ i : Fin n, if g X (InformationTheory.groupTestOutcome X u) i ≠ u i then (ν X).toReal
          else 0 := by
      intro X
      by_cases heq : g X (InformationTheory.groupTestOutcome X u) = u
      · rw [ite_eq_left heq]
        exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; rfl]
      · rw [ite_eq_right heq]
        have hex : ∃ i : Fin n, g X (InformationTheory.groupTestOutcome X u) i ≠ u i := by
          by_contra hall; push Not at hall; exact heq (funext hall)
        obtain ⟨i₀, hi₀⟩ := hex
        calc
          (ν X).toReal =
              if g X (InformationTheory.groupTestOutcome X u) i₀ ≠ u i₀ then (ν X).toReal else 0 :=
            (ite_eq_left hi₀).symm
          _ ≤ ∑ i : Fin n,
              if g X (InformationTheory.groupTestOutcome X u) i ≠ u i then (ν X).toReal else 0 :=
            Finset.single_le_sum
              (f := fun i : Fin n ↦
                if g X (InformationTheory.groupTestOutcome X u) i ≠ u i then (ν X).toReal else 0)
              (fun i _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; rfl])
              (Finset.mem_univ i₀)
    calc
      (∑ X : Fin T → Fin n → Bool,
          if g X (InformationTheory.groupTestOutcome X u) = u then (0 : ℝ) else (ν X).toReal)
        ≤ ∑ X : Fin T → Fin n → Bool, ∑ i : Fin n,
            if g X (InformationTheory.groupTestOutcome X u) i ≠ u i then (ν X).toReal else 0 :=
          Finset.sum_le_sum fun X _ ↦ hpt X
      _ = ∑ i : Fin n, ∑ X : Fin T → Fin n → Bool,
            if g X (InformationTheory.groupTestOutcome X u) i ≠ u i then (ν X).toReal else 0 :=
          Finset.sum_comm
      _ = ∑ i : Fin n, (ν.toMeasure).real
            {X | g X (InformationTheory.groupTestOutcome X u) i ≠ u i} :=
          Finset.sum_congr rfl fun i _ ↦ by rw [measureReal_pmf_eq_sum]; rfl
  calc
    (∑ u : Fin n → Bool, (μ u).toReal *
        ∑ X : Fin T → Fin n → Bool,
          if g X (InformationTheory.groupTestOutcome X u) = u then (0 : ℝ) else (ν X).toReal)
      ≤ ∑ u : Fin n → Bool, (μ u).toReal *
          ∑ i : Fin n, (ν.toMeasure).real
            {X | g X (InformationTheory.groupTestOutcome X u) i ≠ u i} :=
        Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hinner u) ENNReal.toReal_nonneg
    _ = ∑ i : Fin n, ∑ u : Fin n → Bool, (μ u).toReal *
          (ν.toMeasure).real {X | g X (InformationTheory.groupTestOutcome X u) i ≠ u i} := by
        simp_rw [Finset.mul_sum]; exact Finset.sum_comm

/-- **Per-item union bound specialized to `twoStageDecoder`**:
expected decoding error probability of `twoStageDecoder p₁ p₂ ε` is bounded by the sum of per-item
misclassification probabilities. -/
theorem randomGroupTestErrorProb_twoStageDecoder_le {T n : ℕ} (μ : PMF (Fin n → Bool))
    (ν : PMF (Fin T → Fin n → Bool)) (p₁ p₂ : unitInterval) (ε : ℝ) :
    InformationTheory.randomGroupTestErrorProb μ ν (twoStageDecoder p₁ p₂ ε) ≤
      ∑ i : Fin n, (∑ u : Fin n → Bool, (μ u).toReal *
        (ν.toMeasure).real
          {X | twoStageDecoder p₁ p₂ ε X (InformationTheory.groupTestOutcome X u) i ≠ u i}) :=
  randomGroupTestErrorProb_le_sum μ ν (twoStageDecoder p₁ p₂ ε)

/-- **False-negative and false-positive decomposition**: splits each per-item error probability
into the infected
false-negative branch (`u i = true`, decoded `false`) and uninfected false-positive branch
(`u i = false`, decoded `true`). -/
theorem randomGroupTestErrorProb_twoStageDecoder_fn_fp_le {T n : ℕ} (μ : PMF (Fin n → Bool))
    (ν : PMF (Fin T → Fin n → Bool)) (p₁ p₂ : unitInterval) (ε : ℝ) :
    InformationTheory.randomGroupTestErrorProb μ ν (twoStageDecoder p₁ p₂ ε) ≤
      ∑ i : Fin n,
        ((∑ u : Fin n → Bool, if u i = true then (μ u).toReal *
            (ν.toMeasure).real
              {X | twoStageDecoder p₁ p₂ ε X (InformationTheory.groupTestOutcome X u) i = false}
          else 0) +
         (∑ u : Fin n → Bool, if u i = false then (μ u).toReal *
            (ν.toMeasure).real
              {X | twoStageDecoder p₁ p₂ ε X (InformationTheory.groupTestOutcome X u) i = true}
          else 0)) := by
  refine (randomGroupTestErrorProb_twoStageDecoder_le μ ν p₁ p₂ ε).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  cases hui : u i <;>
    (simp only [ne_eq, Bool.false_eq_true, Bool.true_eq_false, Bool.not_eq_false, Bool.not_eq_true,
      ↓reduceIte, zero_add, add_zero]; exact le_rfl)

end UnionBound

/-! ### False-negative binary-KL Chernoff bound -/

section FalseNegativeBound

/-- **False-negative binary-KL Chernoff upper bound**: for an infected item
`i` (`u i = true`), the probability under `twoStageMatrixPMF m C T hC p₁ p₂` that `twoStageDecoder`
outputs `false` is at most `exp (-T * binaryKLDiv (p₁ * p₂ * (1 - ε)) (p₁ * p₂))`. -/
theorem prob_twoStageDecoder_false_of_infected_le (m C T : ℕ) (hC : 0 < C)
    (p₁ p₂ : unitInterval) (hp0 : 0 < (p₁ : ℝ) * (p₂ : ℝ)) (hp1 : (p₁ : ℝ) * (p₂ : ℝ) < 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (u : Fin (m * C) → Bool) (i : Fin (m * C)) (hu : u i = true) :
    ((twoStageMatrixPMF m C T hC p₁ p₂).toMeasure).real
        {X | twoStageDecoder p₁ p₂ ε X (InformationTheory.groupTestOutcome X u) i = false} ≤
      Real.exp (-(T : ℝ) *
        InformationTheory.binaryKLDiv ((p₁ : ℝ) * (p₂ : ℝ) * (1 - ε)) ((p₁ : ℝ) * (p₂ : ℝ))) := by
  let pu : unitInterval :=
    ⟨(p₁ : ℝ) * (p₂ : ℝ), mul_nonneg p₁.2.1 p₂.2.1,
      (mul_le_of_le_one_left p₂.2.1 p₁.2.2).trans p₂.2.2⟩
  let col : (Fin T → Fin (m * C) → Bool) → (Fin T → Bool) := fun X t ↦ X t i
  have hsub :
      {X : Fin T → Fin (m * C) → Bool |
        twoStageDecoder p₁ p₂ ε X (InformationTheory.groupTestOutcome X u) i = false} ⊆
      col ⁻¹' {f : Fin T → Bool |
        (∑ t : Fin T, if f t then (1 : ℝ) else 0) ≤
          ((pu : ℝ) * (1 - ε)) * (Finset.univ : Finset (Fin T)).card} := by
    intro X hX
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, col] at hX ⊢
    have hnot :
        ¬ (twoStageDecoder p₁ p₂ ε X (InformationTheory.groupTestOutcome X u) i = true) := by
      simp [hX]
    rw [twoStageDecoder_groupTestOutcome_of_infected_iff p₁ p₂ ε X u hu, not_le] at hnot
    have hsum_cast : (∑ t : Fin T, if X t i then (1 : ℝ) else 0) =
        (InformationTheory.itemTestCount X i : ℝ) := by
      rw [InformationTheory.itemTestCount_def, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by cases X t i <;> simp
    rw [hsum_cast, Finset.card_fin]; exact hnot.le
  have hmono :
      ((twoStageMatrixPMF m C T hC p₁ p₂).toMeasure).real
        {X | twoStageDecoder p₁ p₂ ε X (InformationTheory.groupTestOutcome X u) i = false} ≤
      ((PMF.iidPMF T (ProbabilityTheory.boolPMF pu)).toMeasure).real
        {f : Fin T → Bool |
          (∑ t : Fin T, if f t then (1 : ℝ) else 0) ≤
            ((pu : ℝ) * (1 - ε)) * (Finset.univ : Finset (Fin T)).card} := by
    calc
      ((twoStageMatrixPMF m C T hC p₁ p₂).toMeasure).real
          {X | twoStageDecoder p₁ p₂ ε X (InformationTheory.groupTestOutcome X u) i = false}
        ≤ ((twoStageMatrixPMF m C T hC p₁ p₂).toMeasure).real
            (col ⁻¹' {f : Fin T → Bool |
              (∑ t : Fin T, if f t then (1 : ℝ) else 0) ≤
                ((pu : ℝ) * (1 - ε)) * (Finset.univ : Finset (Fin T)).card}) :=
          measureReal_mono hsub
      _ = ((PMF.iidPMF T (ProbabilityTheory.boolPMF pu)).toMeasure).real
            {f : Fin T → Bool |
              (∑ t : Fin T, if f t then (1 : ℝ) else 0) ≤
                ((pu : ℝ) * (1 - ε)) * (Finset.univ : Finset (Fin T)).card} := by
          rw [← measureReal_map_pmf _ Measurable.of_discrete MeasurableSet.of_discrete,
            map_col_twoStageMatrixPMF m C T hC p₁ p₂ i]
  let νcol : Measure (Fin T → Bool) := (PMF.iidPMF T (ProbabilityTheory.boolPMF pu)).toMeasure
  let Y : Fin T → (Fin T → Bool) → ℝ := fun t f ↦ if f t then 1 else 0
  have hindep : iIndepFun Y νcol :=
    (iIndepFun_eval_iidPMF T (ProbabilityTheory.boolPMF pu)).comp
      (fun _ b ↦ if b then (1 : ℝ) else 0) (fun _ ↦ Measurable.of_discrete)
  have hmeas : ∀ t ∈ (Finset.univ : Finset (Fin T)), AEMeasurable (Y t) νcol :=
    fun _ _ ↦ Measurable.of_discrete.aemeasurable
  have hbdd : ∀ t ∈ (Finset.univ : Finset (Fin T)), ∀ᵐ f ∂νcol, Y t f ∈ Set.Icc (0 : ℝ) 1 :=
    fun t _ ↦ Eventually.of_forall fun f ↦ by
      dsimp only [Y]; split_ifs <;> constructor <;> norm_num
  have hmean : ((Finset.univ : Finset (Fin T)).card : ℝ) * (pu : ℝ) ≤
      ∑ t ∈ (Finset.univ : Finset (Fin T)), ∫ f, Y t f ∂νcol := by
    have hcoord : ∀ t : Fin T, ∫ f, Y t f ∂νcol = (pu : ℝ) := fun t ↦ by
      rw [integral_fintype Integrable.of_finite]
      have hpt : ∀ f : Fin T → Bool,
          νcol.real {f} • Y t f =
            if f t = true then ((PMF.iidPMF T (ProbabilityTheory.boolPMF pu)) f).toReal else 0 :=
        fun f ↦ by
          rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton f),
            smul_eq_mul]
          dsimp only [Y]; cases f t <;> simp
      simp_rw [hpt]
      have hmarg := DFunLike.congr_fun
        (PMF.map_eval_iidPMF (ProbabilityTheory.boolPMF pu) t) true
      rw [PMF.map_apply, ProbabilityTheory.boolPMF_true, tsum_fintype] at hmarg
      have hreal := congrArg ENNReal.toReal hmarg
      rw [ENNReal.toReal_sum (fun f _ ↦ by split_ifs <;> [exact PMF.apply_ne_top _ _; simp]),
        ENNReal.toReal_ofReal pu.2.1] at hreal
      convert hreal using 2 with f
      by_cases hft : f t = true <;> simp [hft]
    simp [hcoord]
  have hchernoff := hindep.measureReal_sum_le_le_exp_neg_card_mul_binaryKLDiv
    (s := Finset.univ) (p := (pu : ℝ)) (q := (pu : ℝ) * (1 - ε))
    hmeas hbdd hp0 hp1 hmean
    (mul_nonneg hp0.le (sub_nonneg.mpr hε1.le))
    (mul_le_of_le_one_right hp0.le (by linarith))
  rw [Finset.card_fin] at hmono hchernoff
  exact hmono.trans hchernoff

end FalseNegativeBound

/-! ### Conditional COMP masking probability (Lemma 1, Appendix A) -/

section ConditionalMasking

/-- Single-test conditional COMP masking probability `p_{\mathrm{FP}}(u)` for a fixed infection
vector `u : Fin (m * C) → Bool`: the probability under `twoStageRowPMF m C hC p₁ p₂` that a test
containing item `0` (`row ⟨0, _⟩ = true`) also contains at least one infected item `j`
(`u j = true`, `row j = true`), divided by `p₁ * p₂`. -/
def singleTestMaskProb (m C : ℕ) (hC : 0 < C) (p₁ p₂ : unitInterval)
    (u : Fin (m * C) → Bool) : ℝ :=
  if hm : 0 < m then
    ((twoStageRowPMF m C hC p₁ p₂).toMeasure).real
      {row | row ⟨0, Nat.mul_pos hm hC⟩ = true ∧
        ∃ j : Fin (m * C), u j = true ∧ row j = true} / ((p₁ : ℝ) * (p₂ : ℝ))
  else 0

/-- Definitional unfolding of `singleTestMaskProb`. -/
lemma singleTestMaskProb_def (m C : ℕ) (hC : 0 < C) (p₁ p₂ : unitInterval)
    (u : Fin (m * C) → Bool) :
    singleTestMaskProb m C hC p₁ p₂ u =
      if hm : 0 < m then
        ((twoStageRowPMF m C hC p₁ p₂).toMeasure).real
          {row | row ⟨0, Nat.mul_pos hm hC⟩ = true ∧
            ∃ j : Fin (m * C), u j = true ∧ row j = true} / ((p₁ : ℝ) * (p₂ : ℝ))
      else 0 := by rfl

/-- Evaluation of `singleTestMaskProb` when `0 < m`. -/
lemma singleTestMaskProb_apply_of_pos {m C : ℕ} (hm : 0 < m) (hC : 0 < C)
    (p₁ p₂ : unitInterval) (u : Fin (m * C) → Bool) :
    singleTestMaskProb m C hC p₁ p₂ u =
      ((twoStageRowPMF m C hC p₁ p₂).toMeasure).real
        {row | row ⟨0, Nat.mul_pos hm hC⟩ = true ∧
          ∃ j : Fin (m * C), u j = true ∧ row j = true} / ((p₁ : ℝ) * (p₂ : ℝ)) := by
  rw [singleTestMaskProb_def, dite_eq_left hm]

private lemma singleTestMaskProb_nonneg (m C : ℕ) (hC : 0 < C) (p₁ p₂ : unitInterval)
    (u : Fin (m * C) → Bool) :
    0 ≤ singleTestMaskProb m C hC p₁ p₂ u := by
  rw [singleTestMaskProb_def]
  split_ifs with hm
  · exact div_nonneg MeasureTheory.measureReal_nonneg (mul_nonneg p₁.2.1 p₂.2.1)
  · exact le_rfl

private lemma singleTestMaskProb_le_one (m C : ℕ) (hC : 0 < C) (p₁ p₂ : unitInterval)
    (u : Fin (m * C) → Bool) :
    singleTestMaskProb m C hC p₁ p₂ u ≤ 1 := by
  rw [singleTestMaskProb_def]
  split_ifs with hm
  · by_cases hp : (p₁ : ℝ) * (p₂ : ℝ) = 0
    · simp [hp]
    · have hp_pos : 0 < (p₁ : ℝ) * (p₂ : ℝ) :=
        lt_of_le_of_ne (mul_nonneg p₁.2.1 p₂.2.1) (Ne.symm hp)
      rw [div_le_one hp_pos]
      have hmarg :
          ((twoStageRowPMF m C hC p₁ p₂).toMeasure).real
            {row : Fin (m * C) → Bool | row ⟨0, Nat.mul_pos hm hC⟩ = true} =
            (p₁ : ℝ) * (p₂ : ℝ) := by
        let ev : (Fin (m * C) → Bool) → Bool := fun row ↦ row ⟨0, Nat.mul_pos hm hC⟩
        have hpre : {row : Fin (m * C) → Bool | row ⟨0, Nat.mul_pos hm hC⟩ = true} =
            ev ⁻¹' {true} := by ext row; simp [ev]
        rw [hpre, ← measureReal_map_pmf _ Measurable.of_discrete (measurableSet_singleton true),
          map_eval_twoStageRowPMF m C hC p₁ p₂ ⟨0, Nat.mul_pos hm hC⟩,
          ProbabilityTheory.boolPMF_toMeasure_real_true]
      calc
        ((twoStageRowPMF m C hC p₁ p₂).toMeasure).real
            {row | row ⟨0, Nat.mul_pos hm hC⟩ = true ∧
              ∃ j : Fin (m * C), u j = true ∧ row j = true}
          ≤ ((twoStageRowPMF m C hC p₁ p₂).toMeasure).real
              {row | row ⟨0, Nat.mul_pos hm hC⟩ = true} :=
            measureReal_mono fun _ h ↦ h.1
        _ = (p₁ : ℝ) * (p₂ : ℝ) := hmarg
  · exact zero_le_one

private def blockInfectedCount (m C : ℕ) (u : Fin (m * C) → Bool) (ℓ : Fin m) : ℕ :=
  (Finset.univ.filter fun r : Fin C ↦ u ⟨ℓ.1 * C + r.1, by nlinarith [ℓ.2, r.2]⟩ = true).card

private lemma singleTestMaskProb_eq_one_sub_prod {m C : ℕ} (hm : 0 < m) (hC : 0 < C)
    (p₁ p₂ : unitInterval) (hp₁0 : 0 < (p₁ : ℝ)) (hp₂0 : 0 < (p₂ : ℝ))
    (u : Fin (m * C) → Bool) (hu0 : u ⟨0, Nat.mul_pos hm hC⟩ = false) :
    singleTestMaskProb m C hC p₁ p₂ u =
      1 - (∏ ℓ ∈ Finset.univ.erase ⟨0, hm⟩,
        if isBlockInfected m C u ℓ = true then
          (1 - (p₁ : ℝ)) + (p₁ : ℝ) * (1 - (p₂ : ℝ)) ^ blockInfectedCount m C u ℓ
        else 1) *
      (1 - (p₂ : ℝ)) ^ blockInfectedCount m C u ⟨0, hm⟩ := by
  classical
  let i₀ : Fin (m * C) := ⟨0, Nat.mul_pos hm hC⟩
  let ℓ₀ : Fin m := ⟨0, hm⟩
  let μ₁ := PMF.iidPMF m (ProbabilityTheory.boolPMF p₁)
  let μ₂ := PMF.iidPMF (m * C) (ProbabilityTheory.boolPMF p₂)
  rw [singleTestMaskProb_apply_of_pos hm hC p₁ p₂ u]
  have hmeas_row :
      ((twoStageRowPMF m C hC p₁ p₂).toMeasure).real
        {row | row i₀ = true ∧ ∃ j : Fin (m * C), u j = true ∧ row j = true} =
      ∑ w : Fin m → Bool, (μ₁ w).toReal *
        ∑ z : Fin (m * C) → Bool,
          if combineBlockItem m C hC w z i₀ = true ∧
              ∃ j : Fin (m * C), u j = true ∧ combineBlockItem m C hC w z j = true then
            (μ₂ z).toReal
          else 0 := by
    rw [measureReal_pmf_eq_sum]
    simp only [Set.mem_ofPred_eq]
    have hexp : ∀ row : Fin (m * C) → Bool,
        (twoStageRowPMF m C hC p₁ p₂ row).toReal =
          ∑ w : Fin m → Bool, (μ₁ w).toReal *
            ∑ z : Fin (m * C) → Bool,
              if combineBlockItem m C hC w z = row then (μ₂ z).toReal else 0 := by
      intro row
      rw [twoStageRowPMF_def, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun w _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun z _ ↦ by split_ifs <;> [exact PMF.apply_ne_top _ _; simp])]
      congr 1
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hcz : row = combineBlockItem m C hC w z
      · subst hcz; simp [μ₂]
      · have hcz' : ¬ (combineBlockItem m C hC w z = row) := fun h ↦ hcz h.symm
        simp [hcz, hcz']
    simp_rw [hexp]
    have hpt_row : ∀ row : Fin (m * C) → Bool,
        (if row i₀ = true ∧ ∃ j : Fin (m * C), u j = true ∧ row j = true then
          ∑ w : Fin m → Bool, (μ₁ w).toReal *
            ∑ z : Fin (m * C) → Bool,
              if combineBlockItem m C hC w z = row then (μ₂ z).toReal else 0
        else 0) =
        ∑ w : Fin m → Bool, (μ₁ w).toReal *
          ∑ z : Fin (m * C) → Bool, (μ₂ z).toReal *
            if (row i₀ = true ∧ ∃ j : Fin (m * C), u j = true ∧ row j = true) ∧
                combineBlockItem m C hC w z = row then (1 : ℝ) else 0 := fun row ↦ by
      by_cases hP : row i₀ = true ∧ ∃ j : Fin (m * C), u j = true ∧ row j = true
      · rw [ite_eq_left hP]
        refine Finset.sum_congr rfl fun w _ ↦ congrArg ((μ₁ w).toReal * ·) ?_
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hcz : combineBlockItem m C hC w z = row <;> simp [hP, hcz]
      · rw [ite_eq_right hP]
        symm
        refine Finset.sum_eq_zero fun w _ ↦ mul_eq_zero_of_right _ ?_
        exact Finset.sum_eq_zero fun z _ ↦ mul_eq_zero_of_right _ (ite_eq_right fun h ↦ hP h.1)
    rw [Finset.sum_congr rfl fun row _ ↦ hpt_row row, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_eq_single (combineBlockItem m C hC w z)
      (fun row _ hne ↦ by simp [hne.symm]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    by_cases hp : combineBlockItem m C hC w z i₀ = true ∧
        ∃ j : Fin (m * C), u j = true ∧ combineBlockItem m C hC w z j = true <;> simp
  have hinner_z : ∀ w : Fin m → Bool,
      (∑ z : Fin (m * C) → Bool,
        if combineBlockItem m C hC w z i₀ = true ∧
            ∃ j : Fin (m * C), u j = true ∧ combineBlockItem m C hC w z j = true then
          (μ₂ z).toReal
        else 0) =
      if w ℓ₀ = true then
        (p₂ : ℝ) * (1 - ∏ ℓ : Fin m,
          if w ℓ = true then (1 - (p₂ : ℝ)) ^ blockInfectedCount m C u ℓ else 1)
      else 0 := by
    intro w
    have hi₀_div : (⟨i₀.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr i₀.2⟩ : Fin m) = ℓ₀ := by
      apply Fin.ext; simp [i₀, ℓ₀]
    by_cases hw₀ : w ℓ₀ = true
    · rw [ite_eq_left hw₀]
      let Sw : Finset (Fin (m * C)) := Finset.univ.filter fun j : Fin (m * C) ↦
        u j = true ∧ w ⟨j.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr j.2⟩ = true
      have hi₀_not : i₀ ∉ Sw := by simp [Sw, i₀, hu0]
      have hcard_Sw : Sw.card =
          ∑ ℓ : Fin m, if w ℓ = true then blockInfectedCount m C u ℓ else 0 := by
        let e : Fin m × Fin C ≃ Fin (m * C) :=
          { toFun := fun p ↦ ⟨p.1.1 * C + p.2.1, by nlinarith [p.1.2, p.2.2]⟩
            invFun := fun j ↦
              (⟨j.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr j.2⟩, ⟨j.1 % C, Nat.mod_lt j.1 hC⟩)
            left_inv := fun p ↦ by
              ext
              · dsimp only
                rw [Nat.mul_comm p.1.1 C, Nat.mul_add_div hC, Nat.div_eq_of_lt p.2.2, add_zero]
              · dsimp only
                rw [Nat.mul_comm p.1.1 C, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]
            right_inv := fun j ↦ by
              apply Fin.ext; dsimp only; rw [Nat.mul_comm]; exact Nat.div_add_mod j.1 C }
        have hbij : Sw.card =
            (Finset.univ.filter fun p : Fin m × Fin C ↦
              u (e p) = true ∧ w p.1 = true).card := by
          refine Finset.card_bij (fun j _ ↦ e.symm j)
            (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ e.symm.injective h)
            (fun p hp ↦ ⟨e p, ?_, e.symm_apply_apply p⟩)
          · simp only [Sw, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            refine ⟨?_, hj.2⟩
            have he_eq : e (e.symm j) = j := e.apply_symm_apply j
            rw [he_eq]; exact hj.1
          · simp only [Sw, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            have hdiv : ((e p).1 / C) = p.1.1 := by
              change (p.1.1 * C + p.2.1) / C = p.1.1
              rw [Nat.mul_comm p.1.1 C, Nat.mul_add_div hC, Nat.div_eq_of_lt p.2.2, add_zero]
            have hfin : (⟨(e p).1 / C, (Nat.div_lt_iff_lt_mul hC).mpr (e p).2⟩ : Fin m) = p.1 :=
              Fin.ext hdiv
            rw [hfin]; exact hp
        rw [hbij, Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        by_cases hwℓ : w ℓ = true
        · simp only [hwℓ, and_true, blockInfectedCount, Finset.card_filter]; rfl
        · simp [hwℓ]
      have hcond_iff : ∀ z : Fin (m * C) → Bool,
          (combineBlockItem m C hC w z i₀ = true ∧
            ∃ j : Fin (m * C), u j = true ∧ combineBlockItem m C hC w z j = true) ↔
          (z i₀ = true ∧ ¬ (∀ j ∈ Sw, z j = false)) := by
        intro z
        have hci₀ : combineBlockItem m C hC w z i₀ = true ↔ z i₀ = true := by
          rw [combineBlockItem_apply, hi₀_div, hw₀, Bool.true_and]
        have hex : (∃ j : Fin (m * C), u j = true ∧ combineBlockItem m C hC w z j = true) ↔
            ¬ (∀ j ∈ Sw, z j = false) := by
          simp only [Sw, Finset.mem_filter, Finset.mem_univ, true_and, combineBlockItem_apply,
            Bool.and_eq_true, not_forall, Bool.not_eq_false]
          exact ⟨fun ⟨j, huj, hwj, hzj⟩ ↦ ⟨j, ⟨huj, hwj⟩, hzj⟩,
            fun ⟨j, ⟨huj, hwj⟩, hzj⟩ ↦ ⟨j, huj, hwj, hzj⟩⟩
        rw [hci₀, hex]
      have hite_eq : ∀ z : Fin (m * C) → Bool,
          (if combineBlockItem m C hC w z i₀ = true ∧
              ∃ j : Fin (m * C), u j = true ∧ combineBlockItem m C hC w z j = true then
            (μ₂ z).toReal else 0) =
          if z i₀ = true ∧ ¬ (∀ j ∈ Sw, z j = false) then (μ₂ z).toReal else 0 :=
        fun z ↦ if_congr (hcond_iff z) rfl rfl
      simp_rw [hite_eq]
      rw [sum_iidPMF_true_and_not_forall_false p₂ i₀ Sw hi₀_not, hcard_Sw,
        ← Finset.prod_pow_eq_pow_sum]
      congr 2; refine Finset.prod_congr rfl fun ℓ _ ↦ ?_
      by_cases hwℓ : w ℓ = true <;> simp [hwℓ]
    · rw [ite_eq_right hw₀]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      have hnot : ¬ (combineBlockItem m C hC w z i₀ = true ∧
          ∃ j : Fin (m * C), u j = true ∧ combineBlockItem m C hC w z j = true) := by
        rw [combineBlockItem_apply, hi₀_div]; simp [hw₀]
      rw [ite_eq_right hnot]
  rw [hmeas_row]
  simp_rw [hinner_z]
  let f₁ : Fin m → Bool → ℝ := fun ℓ b ↦
    if ℓ = ℓ₀ then (if b = true then 1 else 0) else 1
  let f₂ : Fin m → Bool → ℝ := fun ℓ b ↦
    if ℓ = ℓ₀ then
      (if b = true then (1 - (p₂ : ℝ)) ^ blockInfectedCount m C u ℓ else 0)
    else
      (if b = true then (1 - (p₂ : ℝ)) ^ blockInfectedCount m C u ℓ else 1)
  have houter_pt : ∀ w : Fin m → Bool,
      (μ₁ w).toReal *
        (if w ℓ₀ = true then
          (p₂ : ℝ) * (1 - ∏ ℓ : Fin m,
            if w ℓ = true then (1 - (p₂ : ℝ)) ^ blockInfectedCount m C u ℓ else 1)
        else 0) =
      (p₂ : ℝ) * ((μ₁ w).toReal * ∏ ℓ : Fin m, f₁ ℓ (w ℓ)) -
      (p₂ : ℝ) * ((μ₁ w).toReal * ∏ ℓ : Fin m, f₂ ℓ (w ℓ)) := by
    intro w
    by_cases hw₀ : w ℓ₀ = true
    · have hp1 : (∏ ℓ : Fin m, f₁ ℓ (w ℓ)) = 1 :=
        Finset.prod_eq_one fun ℓ _ ↦ by dsimp only [f₁]; by_cases hℓ : ℓ = ℓ₀ <;> simp [hℓ, hw₀]
      have hp2 : (∏ ℓ : Fin m, f₂ ℓ (w ℓ)) =
          ∏ ℓ : Fin m, if w ℓ = true then (1 - (p₂ : ℝ)) ^ blockInfectedCount m C u ℓ else 1 :=
        Finset.prod_congr rfl fun ℓ _ ↦ by dsimp only [f₂]; by_cases hℓ : ℓ = ℓ₀ <;> simp [hℓ, hw₀]
      rw [ite_eq_left hw₀, hp1, hp2]; ring
    · have hp1 : (∏ ℓ : Fin m, f₁ ℓ (w ℓ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (by dsimp only [f₁]; simp [hw₀])
      have hp2 : (∏ ℓ : Fin m, f₂ ℓ (w ℓ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ ℓ₀) (by dsimp only [f₂]; simp [hw₀])
      rw [ite_eq_right hw₀, hp1, hp2]; ring
  simp_rw [houter_pt]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_iidPMF_mul_prod (f := f₁), sum_iidPMF_mul_prod (f := f₂)]
  have hprod1 : (∏ ℓ : Fin m,
      ((ProbabilityTheory.boolPMF p₁ true).toReal * f₁ ℓ true +
        (ProbabilityTheory.boolPMF p₁ false).toReal * f₁ ℓ false)) = (p₁ : ℝ) := by
    have hfac : ∀ ℓ : Fin m,
        ((ProbabilityTheory.boolPMF p₁ true).toReal * f₁ ℓ true +
          (ProbabilityTheory.boolPMF p₁ false).toReal * f₁ ℓ false) =
        if ℓ = ℓ₀ then (p₁ : ℝ) else 1 := fun ℓ ↦ by
      dsimp only [f₁]
      rw [ProbabilityTheory.toReal_boolPMF_true, ProbabilityTheory.toReal_boolPMF_false]
      by_cases hℓ : ℓ = ℓ₀ <;> simp [hℓ]
    simp_rw [hfac]
    simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hprod2 : (∏ ℓ : Fin m,
      ((ProbabilityTheory.boolPMF p₁ true).toReal * f₂ ℓ true +
        (ProbabilityTheory.boolPMF p₁ false).toReal * f₂ ℓ false)) =
      (p₁ : ℝ) * ((∏ ℓ ∈ Finset.univ.erase ℓ₀,
        if isBlockInfected m C u ℓ = true then
          (1 - (p₁ : ℝ)) + (p₁ : ℝ) * (1 - (p₂ : ℝ)) ^ blockInfectedCount m C u ℓ
        else 1) *
      (1 - (p₂ : ℝ)) ^ blockInfectedCount m C u ℓ₀) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ ℓ₀)]
    have h0 :
        ((ProbabilityTheory.boolPMF p₁ true).toReal * f₂ ℓ₀ true +
          (ProbabilityTheory.boolPMF p₁ false).toReal * f₂ ℓ₀ false) =
        (p₁ : ℝ) * (1 - (p₂ : ℝ)) ^ blockInfectedCount m C u ℓ₀ := by
      dsimp only [f₂]
      rw [ProbabilityTheory.toReal_boolPMF_true, ProbabilityTheory.toReal_boolPMF_false]; simp
    have hrest : ∀ ℓ ∈ Finset.univ.erase ℓ₀,
        ((ProbabilityTheory.boolPMF p₁ true).toReal * f₂ ℓ true +
          (ProbabilityTheory.boolPMF p₁ false).toReal * f₂ ℓ false) =
        if isBlockInfected m C u ℓ = true then
          (1 - (p₁ : ℝ)) + (p₁ : ℝ) * (1 - (p₂ : ℝ)) ^ blockInfectedCount m C u ℓ
        else 1 := fun ℓ hℓ ↦ by
      have hne : ℓ ≠ ℓ₀ := (Finset.mem_erase.mp hℓ).1
      dsimp only [f₂]
      rw [ProbabilityTheory.toReal_boolPMF_true, ProbabilityTheory.toReal_boolPMF_false]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, mul_one]
      by_cases hblk : isBlockInfected m C u ℓ = true
      · rw [ite_eq_left hblk]; ring
      · rw [ite_eq_right hblk]
        have hcnt0 : blockInfectedCount m C u ℓ = 0 := by
          rw [blockInfectedCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro r _ hru
          exact hblk ((isBlockInfected_eq_true_iff m C u ℓ).mpr ⟨r, hru⟩)
        rw [hcnt0, pow_zero]; ring
    rw [h0, Finset.prod_congr rfl hrest]; ring
  rw [hprod1, hprod2]
  have halg : (p₂ : ℝ) * (p₁ : ℝ) -
      (p₂ : ℝ) * ((p₁ : ℝ) *
        ((∏ ℓ ∈ Finset.univ.erase ℓ₀,
          if isBlockInfected m C u ℓ = true then
            (1 - (p₁ : ℝ)) + (p₁ : ℝ) * (1 - (p₂ : ℝ)) ^ blockInfectedCount m C u ℓ
          else 1) *
        (1 - (p₂ : ℝ)) ^ blockInfectedCount m C u ℓ₀)) =
      ((p₁ : ℝ) * (p₂ : ℝ)) *
        (1 - (∏ ℓ ∈ Finset.univ.erase ℓ₀,
          if isBlockInfected m C u ℓ = true then
            (1 - (p₁ : ℝ)) + (p₁ : ℝ) * (1 - (p₂ : ℝ)) ^ blockInfectedCount m C u ℓ
          else 1) *
        (1 - (p₂ : ℝ)) ^ blockInfectedCount m C u ℓ₀) := by ring
  rw [halg, mul_div_cancel_left₀ _ (mul_pos hp₁0 hp₂0).ne']

/-- Conditional `γ`-test COMP masking probability `f(γ) = E[(p_{FP}(U))^γ | U_0 = 0]` under the
stationary Markov infection distribution `markovInfectionPMF k' β hβ (m * C)`. -/
def condCompMaskProb (k' : ℝ) (β : unitInterval) (hβ : 0 < (β : ℝ)) (m C : ℕ) (hC : 0 < C)
    (p₁ p₂ : unitInterval) (γ : ℕ) : ℝ :=
  if hm : 0 < m then
    (∑ u : Fin (m * C) → Bool,
      if u ⟨0, Nat.mul_pos hm hC⟩ = false then
        (markovInfectionPMF k' β hβ (m * C) u).toReal * (singleTestMaskProb m C hC p₁ p₂ u) ^ γ
      else 0) /
    ((markovInfectionPMF k' β hβ (m * C)).toMeasure).real
      {u : Fin (m * C) → Bool | u ⟨0, Nat.mul_pos hm hC⟩ = false}
  else 0

/-- Definitional unfolding of `condCompMaskProb`. -/
lemma condCompMaskProb_def (k' : ℝ) (β : unitInterval) (hβ : 0 < (β : ℝ)) (m C : ℕ) (hC : 0 < C)
    (p₁ p₂ : unitInterval) (γ : ℕ) :
    condCompMaskProb k' β hβ m C hC p₁ p₂ γ =
      if hm : 0 < m then
        (∑ u : Fin (m * C) → Bool,
          if u ⟨0, Nat.mul_pos hm hC⟩ = false then
            (markovInfectionPMF k' β hβ (m * C) u).toReal *
              (singleTestMaskProb m C hC p₁ p₂ u) ^ γ
          else 0) /
        ((markovInfectionPMF k' β hβ (m * C)).toMeasure).real
          {u : Fin (m * C) → Bool | u ⟨0, Nat.mul_pos hm hC⟩ = false}
      else 0 := by rfl

/-- **Lemma 1, Part 1 (`\label{lem:non-increasing}`, Appendix A)**: `condCompMaskProb` is
antitone (non-increasing) in the number of tests `γ` containing the uninfected item. -/
theorem condCompMaskProb_antitone (k' : ℝ) (β : unitInterval) (hβ : 0 < (β : ℝ))
    (m C : ℕ) (hC : 0 < C) (p₁ p₂ : unitInterval) {γ₁ γ₂ : ℕ} (hγ : γ₁ ≤ γ₂) :
    condCompMaskProb k' β hβ m C hC p₁ p₂ γ₂ ≤ condCompMaskProb k' β hβ m C hC p₁ p₂ γ₁ := by
  rw [condCompMaskProb_def, condCompMaskProb_def]
  split_ifs with hm
  · refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun u _ ↦ ?_)
      MeasureTheory.measureReal_nonneg
    split_ifs with hu
    · exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (singleTestMaskProb_nonneg m C hC p₁ p₂ u)
          (singleTestMaskProb_le_one m C hC p₁ p₂ u) hγ)
        ENNReal.toReal_nonneg
    · exact le_rfl
  · exact le_rfl

private lemma markovInfectionPMF_coord_false_real (k' : ℝ) (β : unitInterval) (hβ : 0 < (β : ℝ))
    {N : ℕ} (i : Fin N) :
    ((markovInfectionPMF k' β hβ N).toMeasure).real {u : Fin N → Bool | u i = false} =
      1 - markovStationaryQ (markovAlphaUnit k' N : ℝ) (β : ℝ) := by
  let αu := markovAlphaUnit k' N
  have hpos : 0 < (αu : ℝ) + (β : ℝ) := add_pos_of_nonneg_of_pos αu.2.1 hβ
  let ev : (Fin N → Bool) → Bool := fun u ↦ u i
  have hpre : {u : Fin N → Bool | u i = false} = ev ⁻¹' {false} := by ext u; simp [ev]
  rw [hpre, Measure.real,
    ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton false),
    toMeasure_markovInfectionPMF]
  have hmap := Measure.map_map (g := ev)
    (f := fun (ω : ℕ → Bool) (j : Fin N) ↦ ω j.1)
    (μ := TauCeti.Probability.markovChainLaw
      (ProbabilityTheory.twoStateStatPMF αu β hpos).toMeasure
      (ProbabilityTheory.twoStateKernel αu β))
    Measurable.of_discrete (measurable_pi_iff.2 fun j : Fin N ↦ measurable_pi_apply j.1)
  have hcomp : (ev ∘ fun (ω : ℕ → Bool) (j : Fin N) ↦ ω j.1) = fun ω : ℕ → Bool ↦ ω i.1 := rfl
  rw [hmap, hcomp, ProbabilityTheory.markovChainLaw_stat_map_eval αu β hpos i.1]
  exact (ProbabilityTheory.twoStateStatPMF_toMeasure_real_false αu β hpos).trans
    (congrArg (1 - ·) (markovStationaryQ_eq_twoStateStatProb αu β).symm)

private lemma markovInfectionPMF_coord_true_real (k' : ℝ) (β : unitInterval) (hβ : 0 < (β : ℝ))
    {N : ℕ} (i : Fin N) :
    ((markovInfectionPMF k' β hβ N).toMeasure).real {u : Fin N → Bool | u i = true} =
      markovStationaryQ (markovAlphaUnit k' N : ℝ) (β : ℝ) := by
  let αu := markovAlphaUnit k' N
  have hpos : 0 < (αu : ℝ) + (β : ℝ) := add_pos_of_nonneg_of_pos αu.2.1 hβ
  let ev : (Fin N → Bool) → Bool := fun u ↦ u i
  have hpre : {u : Fin N → Bool | u i = true} = ev ⁻¹' {true} := by ext u; simp [ev]
  rw [hpre, Measure.real, ← Measure.map_apply Measurable.of_discrete (measurableSet_singleton true),
    toMeasure_markovInfectionPMF]
  have hmap := Measure.map_map (g := ev) (f := fun (ω : ℕ → Bool) (j : Fin N) ↦ ω j.1)
    (μ := TauCeti.Probability.markovChainLaw
      (ProbabilityTheory.twoStateStatPMF αu β hpos).toMeasure
      (ProbabilityTheory.twoStateKernel αu β))
    Measurable.of_discrete (measurable_pi_iff.2 fun j : Fin N ↦ measurable_pi_apply j.1)
  have hcomp : (ev ∘ fun (ω : ℕ → Bool) (j : Fin N) ↦ ω j.1) = fun ω : ℕ → Bool ↦ ω i.1 := rfl
  rw [hmap, hcomp, ProbabilityTheory.markovChainLaw_stat_map_eval αu β hpos i.1]
  exact (ProbabilityTheory.twoStateStatPMF_toMeasure_real_true αu β hpos).trans
    (markovStationaryQ_eq_twoStateStatProb αu β).symm

/-- **Lemma 1, Part 2 at `γ = 1` (`\label{lem:non-increasing}`, Appendix A)**: for a single test
containing uninfected item `0`, Jensen's inequality applied to the concave function
`\Phi(A) = 1 - e^A` yields `f(1) \le r_n`. -/
theorem condCompMaskProb_one_le (k' : ℝ) (β : unitInterval) (hβ : 0 < (β : ℝ))
    (m C : ℕ) (hm : 1 ≤ m) (hC : 1 ≤ C)
    (hα0 : 0 ≤ markovAlpha k' (m * C)) (hα1 : markovAlpha k' (m * C) ≤ 1)
    (p₁ p₂ : unitInterval) (hp₁0 : 0 < (p₁ : ℝ)) (hp₁1 : (p₁ : ℝ) < 1)
    (hp₂0 : 0 < (p₂ : ℝ)) (hp₂1 : (p₂ : ℝ) < 1) :
    condCompMaskProb k' β hβ m C (by omega) p₁ p₂ 1 ≤
      (1 - (1 - (p₁ : ℝ)) ^ (blockInfectionProb
          (markovStationaryQ (markovAlpha k' (m * C)) β) (markovAlpha k' (m * C)) C *
          ((m : ℝ) - 1)) *
        (1 - (p₂ : ℝ)) ^ (markovStationaryQ (markovAlpha k' (m * C)) β * ((C : ℝ) - 1))) /
      (1 - markovStationaryQ (markovAlpha k' (m * C)) β) := by
  have hm_pos : 0 < m := by omega
  have hC_pos : 0 < C := by omega
  let α : ℝ := markovAlpha k' (m * C)
  let q : ℝ := markovStationaryQ α β
  have hαu : (markovAlphaUnit k' (m * C) : ℝ) = α :=
    coe_markovAlphaUnit_eq_of_bounds hα0 hα1
  have hq_lt1 : q < 1 := markovStationaryQ_lt_one hα0 hβ
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq_lt1
  let μ := markovInfectionPMF k' β hβ (m * C)
  let ℓ₀ : Fin m := ⟨0, hm_pos⟩
  let r₀ : Fin C := ⟨0, hC_pos⟩
  let Vrest : (Fin (m * C) → Bool) → ℕ := fun u ↦
    ∑ ℓ ∈ Finset.univ.erase ℓ₀, if isBlockInfected m C u ℓ = true then 1 else 0
  let Urest : (Fin (m * C) → Bool) → ℕ := fun u ↦
    ∑ r ∈ Finset.univ.erase r₀,
      if u ⟨0 * C + r.1, by nlinarith [hm_pos, r.2]⟩ = true then 1 else 0
  rw [condCompMaskProb_def, dite_eq_left hm_pos]
  have hdenom :
      ((markovInfectionPMF k' β hβ (m * C)).toMeasure).real
        {u : Fin (m * C) → Bool | u ⟨0, Nat.mul_pos hm_pos hC_pos⟩ = false} = 1 - q := by
    rw [markovInfectionPMF_coord_false_real k' β hβ ⟨0, Nat.mul_pos hm_pos hC_pos⟩, hαu]
  rw [hdenom]
  refine div_le_div_of_nonneg_right ?_ h1q_pos.le
  have h1p₁_pos : 0 < 1 - (p₁ : ℝ) := sub_pos.mpr hp₁1
  have h1p₂_pos : 0 < 1 - (p₂ : ℝ) := sub_pos.mpr hp₂1
  have hpoint_u : ∀ u : Fin (m * C) → Bool,
      (if u ⟨0, Nat.mul_pos hm_pos hC_pos⟩ = false then
        (μ u).toReal * (singleTestMaskProb m C hC_pos p₁ p₂ u) ^ 1
      else 0) ≤
      (μ u).toReal * (1 - (1 - (p₁ : ℝ)) ^ Vrest u * (1 - (p₂ : ℝ)) ^ Urest u) := by
    intro u
    by_cases hu0 : u ⟨0, Nat.mul_pos hm_pos hC_pos⟩ = false
    · rw [ite_eq_left hu0, pow_one]
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [singleTestMaskProb_eq_one_sub_prod hm_pos hC_pos p₁ p₂ hp₁0 hp₂0 u hu0]
      have hcnt_eq : blockInfectedCount m C u ℓ₀ = Urest u := by
        rw [blockInfectedCount, Finset.card_filter,
          ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r₀)]
        have hr0_val : (if u ⟨ℓ₀.1 * C + r₀.1, by nlinarith [ℓ₀.2, r₀.2]⟩ = true then 1 else 0) =
            0 := by
          have : (⟨ℓ₀.1 * C + r₀.1, by nlinarith [ℓ₀.2, r₀.2]⟩ : Fin (m * C)) =
              ⟨0, Nat.mul_pos hm_pos hC_pos⟩ := by apply Fin.ext; simp [ℓ₀, r₀]
          rw [this, hu0]; simp
        rw [hr0_val, zero_add]
      have hprod_ge : (1 - (p₁ : ℝ)) ^ Vrest u ≤
          ∏ ℓ ∈ Finset.univ.erase ℓ₀,
            if isBlockInfected m C u ℓ = true then
              (1 - (p₁ : ℝ)) + (p₁ : ℝ) * (1 - (p₂ : ℝ)) ^ blockInfectedCount m C u ℓ
            else 1 := by
        have hpow_sum : (1 - (p₁ : ℝ)) ^ Vrest u =
            ∏ ℓ ∈ Finset.univ.erase ℓ₀,
              (1 - (p₁ : ℝ)) ^ (if isBlockInfected m C u ℓ = true then 1 else 0) :=
          (Finset.prod_pow_eq_pow_sum _ _ _).symm
        rw [hpow_sum]
        gcongr with ℓ _
        by_cases hblk : isBlockInfected m C u ℓ = true
        · rw [ite_eq_left hblk, ite_eq_left hblk, pow_one]
          linarith [mul_nonneg hp₁0.le (pow_nonneg h1p₂_pos.le (blockInfectedCount m C u ℓ))]
        · rw [ite_eq_right hblk, ite_eq_right hblk, pow_zero]
      rw [hcnt_eq]
      have hpow2_nn : 0 ≤ (1 - (p₂ : ℝ)) ^ Urest u := pow_nonneg h1p₂_pos.le _
      nlinarith
    · rw [ite_eq_right hu0]
      refine mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.mpr ?_)
      exact (mul_le_of_le_one_left (pow_nonneg h1p₂_pos.le _)
        (pow_le_one₀ h1p₁_pos.le (by linarith))).trans (pow_le_one₀ h1p₂_pos.le (by linarith))
  let A : (Fin (m * C) → Bool) → ℝ := fun u ↦
    (Vrest u : ℝ) * Real.log (1 - (p₁ : ℝ)) + (Urest u : ℝ) * Real.log (1 - (p₂ : ℝ))
  have hexp_A : ∀ u : Fin (m * C) → Bool,
      Real.exp (A u) = (1 - (p₁ : ℝ)) ^ Vrest u * (1 - (p₂ : ℝ)) ^ Urest u := by
    intro u; dsimp only [A]
    rw [Real.exp_add, ← Real.rpow_natCast (1 - (p₁ : ℝ)), ← Real.rpow_natCast (1 - (p₂ : ℝ)),
      Real.rpow_def_of_pos h1p₁_pos, Real.rpow_def_of_pos h1p₂_pos, mul_comm (Real.log _),
      mul_comm (Real.log _)]
  have hjensen := convexOn_exp.map_sum_le
    (t := Finset.univ) (w := fun u : Fin (m * C) → Bool ↦ (μ u).toReal) (p := A)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (sum_toReal_pmf_eq_one μ) (fun _ _ ↦ Set.mem_univ _)
  have hexp_V : (∑ u : Fin (m * C) → Bool, (μ u).toReal * (Vrest u : ℝ)) =
      blockInfectionProb q α C * ((m : ℝ) - 1) := by
    have hpt : ∀ u : Fin (m * C) → Bool,
        (μ u).toReal * (Vrest u : ℝ) =
          ∑ ℓ ∈ Finset.univ.erase ℓ₀,
            if isBlockInfected m C u ℓ = true then (μ u).toReal else 0 := fun u ↦ by
      dsimp only [Vrest]; rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      by_cases hblk : isBlockInfected m C u ℓ = true <;> simp [hblk]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    have hblk_prob : ∀ ℓ ∈ Finset.univ.erase ℓ₀,
        (∑ u : Fin (m * C) → Bool, if isBlockInfected m C u ℓ = true then (μ u).toReal else 0) =
          blockInfectionProb q α C := fun ℓ _ ↦ by
      have hmeas_eq :
          (∑ u : Fin (m * C) → Bool, if isBlockInfected m C u ℓ = true then (μ u).toReal else 0) =
            (μ.toMeasure).real {u | isBlockInfected m C u ℓ = true} := by
        simp only [measureReal_pmf_eq_sum, Set.mem_ofPred_eq]
      rw [hmeas_eq]
      have hpos : 0 < (markovAlphaUnit k' (m * C) : ℝ) + (β : ℝ) :=
        add_pos_of_nonneg_of_pos (markovAlphaUnit k' (m * C)).2.1 hβ
      simp only [μ, markovInfectionPMF_def]
      rw [prob_isBlockInfected_twoStatePrefixPMF (markovAlphaUnit k' (m * C)) β hpos hC_pos ℓ,
        ← markovStationaryQ_eq_twoStateStatProb, hαu]
    rw [Finset.sum_congr rfl hblk_prob, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ ℓ₀), Finset.card_fin,
      Nat.cast_sub hm, Nat.cast_one, mul_comm]
  have hexp_U : (∑ u : Fin (m * C) → Bool, (μ u).toReal * (Urest u : ℝ)) =
      q * ((C : ℝ) - 1) := by
    have hpt : ∀ u : Fin (m * C) → Bool,
        (μ u).toReal * (Urest u : ℝ) =
          ∑ r ∈ Finset.univ.erase r₀,
            if u ⟨0 * C + r.1, by nlinarith [hm_pos, r.2]⟩ = true then (μ u).toReal else 0 :=
      fun u ↦ by
        dsimp only [Urest]; rw [Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hur : u ⟨0 * C + r.1, by nlinarith [hm_pos, r.2]⟩ = true <;> simp
    simp_rw [hpt]
    rw [Finset.sum_comm]
    have hu_prob : ∀ r ∈ Finset.univ.erase r₀,
        (∑ u : Fin (m * C) → Bool,
          if u ⟨0 * C + r.1, by nlinarith [hm_pos, r.2]⟩ = true then (μ u).toReal else 0) = q :=
      fun r _ ↦ by
        have hmeas_eq :
            (∑ u : Fin (m * C) → Bool,
              if u ⟨0 * C + r.1, by nlinarith [hm_pos, r.2]⟩ = true then (μ u).toReal else 0) =
              (μ.toMeasure).real {u | u ⟨0 * C + r.1, by nlinarith [hm_pos, r.2]⟩ = true} := by
          simp only [measureReal_pmf_eq_sum, Set.mem_ofPred_eq]
        rw [hmeas_eq, markovInfectionPMF_coord_true_real k' β hβ _, hαu]
    rw [Finset.sum_congr rfl hu_prob, Finset.sum_const, nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_fin,
      Nat.cast_sub hC, Nat.cast_one, mul_comm]
  have hmean_A : (∑ u : Fin (m * C) → Bool, (μ u).toReal • A u) =
      (blockInfectionProb q α C * ((m : ℝ) - 1)) * Real.log (1 - (p₁ : ℝ)) +
      (q * ((C : ℝ) - 1)) * Real.log (1 - (p₂ : ℝ)) := by
    simp only [smul_eq_mul, A, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul,
      hexp_V, hexp_U]
  have hexp_mean :
      Real.exp (∑ u : Fin (m * C) → Bool, (μ u).toReal • A u) =
      (1 - (p₁ : ℝ)) ^ (blockInfectionProb q α C * ((m : ℝ) - 1)) *
        (1 - (p₂ : ℝ)) ^ (q * ((C : ℝ) - 1)) := by
    rw [hmean_A, Real.exp_add, Real.rpow_def_of_pos h1p₁_pos, Real.rpow_def_of_pos h1p₂_pos,
      mul_comm (Real.log (1 - (p₁ : ℝ))), mul_comm (Real.log (1 - (p₂ : ℝ)))]
  calc
    (∑ u : Fin (m * C) → Bool,
        if u ⟨0, Nat.mul_pos hm_pos hC_pos⟩ = false then
          (μ u).toReal * (singleTestMaskProb m C hC_pos p₁ p₂ u) ^ 1
        else 0)
      ≤ ∑ u : Fin (m * C) → Bool,
          (μ u).toReal * (1 - (1 - (p₁ : ℝ)) ^ Vrest u * (1 - (p₂ : ℝ)) ^ Urest u) :=
        Finset.sum_le_sum fun u _ ↦ hpoint_u u
    _ = (∑ u : Fin (m * C) → Bool, (μ u).toReal) -
          ∑ u : Fin (m * C) → Bool, (μ u).toReal • Real.exp (A u) := by
        simp_rw [mul_sub, mul_one, smul_eq_mul, hexp_A, Finset.sum_sub_distrib]
    _ = 1 - ∑ u : Fin (m * C) → Bool, (μ u).toReal • Real.exp (A u) := by
        rw [sum_toReal_pmf_eq_one]
    _ ≤ 1 - Real.exp (∑ u : Fin (m * C) → Bool, (μ u).toReal • A u) := by linarith
    _ = 1 - (1 - (p₁ : ℝ)) ^ (blockInfectionProb q α C * ((m : ℝ) - 1)) *
          (1 - (p₂ : ℝ)) ^ (q * ((C : ℝ) - 1)) := by rw [hexp_mean]

/-- **Lemma 1 (`\label{lem:non-increasing}`, Appendix A) counterexample for `γ = 2`**:
for `γ = 2`, `m = 2`, `C = 2`, `p₁ = 1 / 2`, `p₂ = 1 / 2`, `β = 1 / 2`, and `k' = 1 / 500`
(`α = 1 / 1000`, `q = 1 / 501`), the claimed bound `r_n^2` is strictly smaller than the true
conditional masking probability `condCompMaskProb k' β hβ 2 2 hC p₁ p₂ 2` (`1 / 40000` vs
`≥ 121 / 1024000`). -/
theorem lem_nonIncreasing_part2_counterexample :
    let m : ℕ := 2
    let C : ℕ := 2
    let hC : 0 < C := by decide
    let p₁ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let p₂ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let β : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let hβ : 0 < (β : ℝ) := by norm_num [β]
    let k' : ℝ := 1 / 500
    let α : ℝ := markovAlpha k' (m * C)
    let q : ℝ := markovStationaryQ α β
    ((1 - (1 - (p₁ : ℝ)) ^ (blockInfectionProb q α C * ((m : ℝ) - 1)) *
        (1 - (p₂ : ℝ)) ^ (q * ((C : ℝ) - 1))) / (1 - q)) ^ 2 <
      condCompMaskProb k' β hβ m C hC p₁ p₂ 2 := by
  dsimp only
  have hm : (0 : ℕ) < 2 := by decide
  have hC : (0 : ℕ) < 2 := by decide
  let p₁ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p₂ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let β : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hβ : 0 < (β : ℝ) := by norm_num [β]
  let k' : ℝ := 1 / 500
  have hlog4 : Real.logb 2 ((2 * 2 : ℕ) : ℝ) = 2 := by
    rw [show ((2 * 2 : ℕ) : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow]; simp
  have hα : markovAlpha k' (2 * 2) = 1 / 1000 := by
    rw [markovAlpha_def, hlog4]; norm_num [k']
  have hαu : (markovAlphaUnit k' (2 * 2) : ℝ) = 1 / 1000 := by
    rw [coe_markovAlphaUnit_eq_of_bounds (by rw [hα]; norm_num) (by rw [hα]; norm_num), hα]
  have hq : markovStationaryQ (markovAlpha k' (2 * 2)) β = 1 / 501 := by
    rw [markovStationaryQ_def, hα]; norm_num [β]
  have hqc : blockInfectionProb (markovStationaryQ (markovAlpha k' (2 * 2)) β)
      (markovAlpha k' (2 * 2)) 2 = 1 / 334 := by
    rw [blockInfectionProb_def, hq, hα]; norm_num
  have hrhs_lt :
      ((1 - (1 - (p₁ : ℝ)) ^ (blockInfectionProb (markovStationaryQ (markovAlpha k' (2 * 2)) β)
          (markovAlpha k' (2 * 2)) 2 * ((2 : ℝ) - 1)) *
        (1 - (p₂ : ℝ)) ^ (markovStationaryQ (markovAlpha k' (2 * 2)) β * ((2 : ℝ) - 1))) /
      (1 - markovStationaryQ (markovAlpha k' (2 * 2)) β)) ^ 2 < 1 / 40000 := by
    rw [hqc, hq]
    have hhalf : (1 - (p₁ : ℝ)) = 1 / 2 := by norm_num [p₁]
    rw [hhalf, ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
    have hexp_eq :
        ((1 / 2 : ℝ)) ^ ((1 / 334 : ℝ) * ((2 : ℝ) - 1) + (1 / 501 : ℝ) * ((2 : ℝ) - 1)) =
          Real.exp (-(5 / 1002 : ℝ) * Real.log 2) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
      congr 1; ring
    rw [hexp_eq]
    have hlog2_lt1 : Real.log 2 < 1 := by
      have he : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      simpa using Real.log_lt_log (by norm_num) he
    have hexp_ge : 1 - (5 / 1002 : ℝ) * Real.log 2 ≤ Real.exp (-(5 / 1002 : ℝ) * Real.log 2) := by
      linarith [Real.add_one_le_exp (-(5 / 1002 : ℝ) * Real.log 2)]
    have hdiv500 : (1 : ℝ) - 1 / 501 = 500 / 501 := by norm_num
    rw [hdiv500]
    have hbase_nn : 0 ≤ (1 - Real.exp (-(5 / 1002 : ℝ) * Real.log 2)) / (500 / 501) := by
      have hle1 : Real.exp (-(5 / 1002 : ℝ) * Real.log 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); nlinarith)
      linarith
    have hbase_lt :
        (1 - Real.exp (-(5 / 1002 : ℝ) * Real.log 2)) / (500 / 501) < 1 / 200 := by
      nlinarith
    nlinarith
  let u₁ : Fin (2 * 2) → Bool := fun j ↦ decide (j.1 ≠ 0)
  have hu₁0 : u₁ ⟨0, Nat.mul_pos hm hC⟩ = false := by rfl
  have hmask_u₁ : singleTestMaskProb 2 2 hC p₁ p₂ u₁ = 11 / 16 := by
    rw [singleTestMaskProb_eq_one_sub_prod hm hC p₁ p₂
      (by norm_num [p₁]) (by norm_num [p₂]) u₁ hu₁0]
    have h0 : blockInfectedCount 2 2 u₁ (0 : Fin 2) = 1 := by decide
    have h1 : blockInfectedCount 2 2 u₁ (1 : Fin 2) = 2 := by decide
    have hblk1 : isBlockInfected 2 2 u₁ (1 : Fin 2) = true := by
      rw [isBlockInfected_eq_true_iff]
      exact ⟨(0 : Fin 2), rfl⟩
    have herase : (Finset.univ.erase (0 : Fin 2)) = {(1 : Fin 2)} := by decide
    change 1 - (∏ ℓ ∈ Finset.univ.erase (0 : Fin 2),
      if isBlockInfected 2 2 u₁ ℓ = true then
        1 - (p₁ : ℝ) + (p₁ : ℝ) * (1 - (p₂ : ℝ)) ^ blockInfectedCount 2 2 u₁ ℓ
      else 1) * (1 - (p₂ : ℝ)) ^ blockInfectedCount 2 2 u₁ (0 : Fin 2) = 11 / 16
    rw [herase, Finset.prod_singleton, ite_eq_left hblk1, h0, h1]
    norm_num [p₁, p₂]
  have hμ_u₁ : (markovInfectionPMF k' β hβ (2 * 2) u₁).toReal = (500 / 501) * (1 / 4000) := by
    rw [markovInfectionPMF_def, ProbabilityTheory.twoStatePrefixPMF_apply]
    have hpos4 : 0 < 2 * 2 := by decide
    have hs0 : u₁ ⟨0, by decide⟩ = false := by rfl
    have hs1 : u₁ ⟨1, by decide⟩ = true := by rfl
    have hs2 : u₁ ⟨2, by decide⟩ = true := by rfl
    have hs3 : u₁ ⟨3, by decide⟩ = true := by rfl
    rw [dite_eq_left hpos4, hs0, ENNReal.toReal_mul, ProbabilityTheory.toReal_twoStateStatPMF_false,
      ← markovStationaryQ_eq_twoStateStatProb, hαu]
    have hq_u : markovStationaryQ (1 / 1000) β = 1 / 501 := by
      rw [markovStationaryQ_def]; norm_num [β]
    rw [hq_u, Fin.prod_univ_three, ENNReal.toReal_mul, ENNReal.toReal_mul]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, zero_add]
    rw [hs0, hs1, hs2, hs3,
      ProbabilityTheory.toReal_twoStateStepPMF_false_true,
      ProbabilityTheory.toReal_twoStateStepPMF_true_true, hαu]
    norm_num [β]
  have hdenom :
      ((markovInfectionPMF k' β hβ (2 * 2)).toMeasure).real
        {u : Fin (2 * 2) → Bool | u ⟨0, Nat.mul_pos hm hC⟩ = false} = 500 / 501 := by
    rw [markovInfectionPMF_coord_false_real k' β hβ ⟨0, Nat.mul_pos hm hC⟩, hαu]
    have hq_u : markovStationaryQ (1 / 1000) β = 1 / 501 := by
      rw [markovStationaryQ_def]; norm_num [β]
    rw [hq_u]; norm_num
  have hlhs_ge : (121 / 1024000 : ℝ) ≤ condCompMaskProb k' β hβ 2 2 hC p₁ p₂ 2 := by
    rw [condCompMaskProb_def, dite_eq_left hm, hdenom]
    have hsingle := Finset.single_le_sum
      (f := fun u : Fin (2 * 2) → Bool ↦
        if u ⟨0, Nat.mul_pos hm hC⟩ = false then
          (markovInfectionPMF k' β hβ (2 * 2) u).toReal * (singleTestMaskProb 2 2 hC p₁ p₂ u) ^ 2
        else 0)
      (fun u _ ↦ by
        split_ifs
        · exact mul_nonneg ENNReal.toReal_nonneg
            (pow_nonneg (singleTestMaskProb_nonneg 2 2 hC p₁ p₂ u) 2)
        · exact le_rfl)
      (Finset.mem_univ u₁)
    rw [ite_eq_left hu₁0, hμ_u₁, hmask_u₁] at hsingle
    linarith [div_le_div_of_nonneg_right hsingle (by norm_num : (0 : ℝ) ≤ 500 / 501)]
  linarith

end ConditionalMasking

/-! ### Conditional uninfected-block false-positive bound -/

section UninfectedBlockBound

private lemma twoStageRowPMF_one_eq_map (m C : ℕ) (hC : 0 < C) (p₁ : unitInterval) :
    twoStageRowPMF m C hC p₁ 1 =
      (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁)).map
        (fun w j ↦ w ⟨j.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr j.2⟩) := by
  have hbool1 : ProbabilityTheory.boolPMF (1 : unitInterval) = PMF.pure true := by
    ext b; cases b <;> simp [ProbabilityTheory.boolPMF_true, ProbabilityTheory.boolPMF_false]
  have hiid1 : ∀ N : ℕ, PMF.iidPMF N (PMF.pure true) = PMF.pure (fun _ : Fin N ↦ true) := by
    intro N; induction N with
    | zero => rw [PMF.iidPMF_zero]; congr 1; ext t; exact t.elim0
    | succ N ih =>
      rw [PMF.iidPMF_succ, PMF.pure_bind, ih, PMF.pure_map]
      congr 1; ext t; cases t using Fin.cases <;> rfl
  rw [twoStageRowPMF_def, hbool1, hiid1]
  refine congrArg ((PMF.iidPMF m (ProbabilityTheory.boolPMF p₁)).bind ·) (funext fun w ↦ ?_)
  rw [PMF.pure_map]
  congr 1; ext j; simp [combineBlockItem_apply]

private lemma sum_iidPMF_uninfectedBlock_indep_le {m T : ℕ} (p₁ : unitInterval)
    (ℓ₀ : Fin m) (Sblk : Finset (Fin m)) (hℓ₀ : ℓ₀ ∉ Sblk)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    (∑ W : Fin T → Fin m → Bool,
      if (∀ t : Fin T, W t ℓ₀ = true → ∃ ℓ' ∈ Sblk, W t ℓ' = true) ∧
          θ ≤ ((Finset.univ.filter fun t : Fin T ↦ W t ℓ₀ = true).card : ℝ) then
        (PMF.iidPMF T (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁)) W).toReal
      else 0) ≤
    if θ ≤ (T : ℝ) then (1 - (1 - (p₁ : ℝ)) ^ Sblk.card) ^ θ else 0 := by
  let qm : ℝ := 1 - (1 - (p₁ : ℝ)) ^ Sblk.card
  have h1p_nn : 0 ≤ 1 - (p₁ : ℝ) := sub_nonneg.mpr p₁.2.2
  have h1p_le1 : 1 - (p₁ : ℝ) ≤ 1 := sub_le_self 1 p₁.2.1
  have hqm0 : 0 ≤ qm := sub_nonneg.mpr (pow_le_one₀ h1p_nn h1p_le1)
  have hqm1 : qm ≤ 1 := sub_le_self 1 (pow_nonneg h1p_nn _)
  induction T generalizing θ with
  | zero =>
    rw [Fintype.sum_unique]
    simp only [Nat.cast_zero, Finset.univ_eq_empty, Finset.filter_empty, Finset.card_empty,
      IsEmpty.forall_iff, true_and]
    by_cases hθ0 : θ ≤ 0
    · have hθeq : θ = 0 := le_antisymm hθ0 hθ
      subst hθeq
      rw [PMF.iidPMF_zero, PMF.pure_apply, ite_eq_left (Subsingleton.elim _ _)]
      simp
    · rw [ite_eq_right hθ0, ite_eq_right hθ0]
  | succ T ih =>
    let e : (Fin m → Bool) × (Fin T → Fin m → Bool) ≃ (Fin (T + 1) → Fin m → Bool) :=
      Fin.snocEquiv (fun _ : Fin (T + 1) ↦ Fin m → Bool)
    rw [← e.sum_comp, Fintype.sum_prod_type]
    have hsplit_w0 : ∀ w₀ : Fin m → Bool,
        (∑ W' : Fin T → Fin m → Bool,
          if (∀ t : Fin (T + 1), e (w₀, W') t ℓ₀ = true →
              ∃ ℓ' ∈ Sblk, e (w₀, W') t ℓ' = true) ∧
              θ ≤ ((Finset.univ.filter fun t : Fin (T + 1) ↦ e (w₀, W') t ℓ₀ = true).card : ℝ) then
            (PMF.iidPMF (T + 1) (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁)) (e (w₀, W'))).toReal
          else 0) =
        (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁) w₀).toReal *
          if w₀ ℓ₀ = true then
            (if ∃ ℓ' ∈ Sblk, w₀ ℓ' = true then
              ∑ W' : Fin T → Fin m → Bool,
                if (∀ t : Fin T, W' t ℓ₀ = true → ∃ ℓ' ∈ Sblk, W' t ℓ' = true) ∧ max 0 (θ - 1) ≤
                    ((Finset.univ.filter fun t : Fin T ↦ W' t ℓ₀ = true).card : ℝ) then
                  (PMF.iidPMF T (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁)) W').toReal else 0
            else 0)
          else
            ∑ W' : Fin T → Fin m → Bool,
              if (∀ t : Fin T, W' t ℓ₀ = true → ∃ ℓ' ∈ Sblk, W' t ℓ' = true) ∧
                  θ ≤ ((Finset.univ.filter fun t : Fin T ↦ W' t ℓ₀ = true).card : ℝ) then
                (PMF.iidPMF T (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁)) W').toReal else 0 := by
      intro w₀
      have hpmf : ∀ W' : Fin T → Fin m → Bool,
          (PMF.iidPMF (T + 1) (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁)) (e (w₀, W'))).toReal =
            (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁) w₀).toReal *
              (PMF.iidPMF T (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁)) W').toReal := fun W' ↦ by
        rw [PMF.iidPMF_apply, Fin.prod_univ_castSucc, ENNReal.toReal_mul, mul_comm]
        congr 2
        · dsimp only [e]; rw [Fin.snocEquiv_apply, Fin.snoc_last (α := fun _ ↦ Fin m → Bool)]
        · rw [PMF.iidPMF_apply]; refine Finset.prod_congr rfl fun t _ ↦ ?_
          dsimp only [e]; rw [Fin.snocEquiv_apply, Fin.snoc_castSucc (α := fun _ ↦ Fin m → Bool)]
      have hterm : ∀ W' : Fin T → Fin m → Bool,
          (if (∀ t : Fin (T + 1), e (w₀, W') t ℓ₀ = true → ∃ ℓ' ∈ Sblk, e (w₀, W') t ℓ' = true) ∧
              θ ≤ ((Finset.univ.filter fun t : Fin (T + 1) ↦ e (w₀, W') t ℓ₀ = true).card : ℝ) then
            (PMF.iidPMF (T + 1) (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁)) (e (w₀, W'))).toReal
          else 0) =
          (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁) w₀).toReal *
            if (∀ t : Fin (T + 1), e (w₀, W') t ℓ₀ = true → ∃ ℓ' ∈ Sblk, e (w₀, W') t ℓ' = true) ∧
                θ ≤ ((Finset.univ.filter fun t : Fin (T + 1) ↦
                  e (w₀, W') t ℓ₀ = true).card : ℝ) then
              (PMF.iidPMF T (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁)) W').toReal
            else 0 := fun W' ↦ by
        by_cases hp :
            (∀ t : Fin (T + 1), e (w₀, W') t ℓ₀ = true → ∃ ℓ' ∈ Sblk, e (w₀, W') t ℓ' = true) ∧
              θ ≤ ((Finset.univ.filter fun t : Fin (T + 1) ↦ e (w₀, W') t ℓ₀ = true).card : ℝ)
        · rw [ite_eq_left hp, ite_eq_left hp, hpmf]
        · rw [ite_eq_right hp, ite_eq_right hp, mul_zero]
      simp_rw [hterm]; rw [← Finset.mul_sum]
      refine congrArg ((PMF.iidPMF m (ProbabilityTheory.boolPMF p₁) w₀).toReal * ·) ?_
      have hforall_iff : ∀ W' : Fin T → Fin m → Bool,
          (∀ t : Fin (T + 1), e (w₀, W') t ℓ₀ = true → ∃ ℓ' ∈ Sblk, e (w₀, W') t ℓ' = true) ↔
            (w₀ ℓ₀ = true → ∃ ℓ' ∈ Sblk, w₀ ℓ' = true) ∧
              (∀ t : Fin T, W' t ℓ₀ = true → ∃ ℓ' ∈ Sblk, W' t ℓ' = true) := fun W' ↦ by
        rw [Fin.forall_fin_succ']; dsimp only [e]
        simp only [Fin.snocEquiv_apply, Fin.snoc_last (α := fun _ ↦ Fin m → Bool),
          Fin.snoc_castSucc (α := fun _ ↦ Fin m → Bool), and_comm]
      have hcard_eq : ∀ W' : Fin T → Fin m → Bool,
          (Finset.univ.filter fun t : Fin (T + 1) ↦ e (w₀, W') t ℓ₀ = true).card =
            (Finset.univ.filter fun t : Fin T ↦ W' t ℓ₀ = true).card +
              (if w₀ ℓ₀ = true then 1 else 0) := fun W' ↦ by
        rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]; dsimp only [e]
        simp only [Fin.snocEquiv_apply, Fin.snoc_last (α := fun _ ↦ Fin m → Bool),
          Fin.snoc_castSucc (α := fun _ ↦ Fin m → Bool), add_comm]
      have hθ_iff : ∀ W' : Fin T → Fin m → Bool,
          θ ≤ ((Finset.univ.filter fun t : Fin T ↦ W' t ℓ₀ = true).card : ℝ) + 1 ↔
            max 0 (θ - 1) ≤ ((Finset.univ.filter fun t : Fin T ↦ W' t ℓ₀ = true).card : ℝ) :=
        fun _ ↦ ⟨fun h ↦ max_le_iff.mpr ⟨Nat.cast_nonneg _, by linarith⟩,
          fun h ↦ by linarith [(max_le_iff.mp h).2]⟩
      cases hw₀ : w₀ ℓ₀ <;> by_cases hex : ∃ ℓ' ∈ Sblk, w₀ ℓ' = true
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine Finset.sum_congr rfl fun W' _ ↦ ite_congr ?_ (fun _ ↦ rfl) (fun _ ↦ rfl)
        rw [hforall_iff W', hcard_eq W']; simp [hw₀]
      · simp only [Bool.false_eq_true, ↓reduceIte]
        refine Finset.sum_congr rfl fun W' _ ↦ ite_congr ?_ (fun _ ↦ rfl) (fun _ ↦ rfl)
        rw [hforall_iff W', hcard_eq W']; simp [hw₀]
      · simp only [↓reduceIte, ite_eq_left hex]
        refine Finset.sum_congr rfl fun W' _ ↦ ite_congr ?_ (fun _ ↦ rfl) (fun _ ↦ rfl)
        rw [hforall_iff W', hcard_eq W']
        simp only [hw₀, ↓reduceIte, true_imp_iff, Nat.cast_add, Nat.cast_one]
        rw [hθ_iff W']; exact propext ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨hex, h.1⟩, h.2⟩⟩
      · simp only [↓reduceIte, ite_eq_right hex]
        exact Finset.sum_eq_zero fun W' _ ↦
          ite_eq_right fun h ↦ hex (((hforall_iff W').mp h.1).1 hw₀)
    simp_rw [hsplit_w0]
    let B₁ : ℝ := if max 0 (θ - 1) ≤ (T : ℝ) then qm ^ max 0 (θ - 1) else 0
    let B₀ : ℝ := if θ ≤ (T : ℝ) then qm ^ θ else 0
    have hstep_w0 :
        (∑ w₀ : Fin m → Bool,
          (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁) w₀).toReal *
            if w₀ ℓ₀ = true then
              (if ∃ ℓ' ∈ Sblk, w₀ ℓ' = true then
                ∑ W' : Fin T → Fin m → Bool,
                  if (∀ t : Fin T, W' t ℓ₀ = true → ∃ ℓ' ∈ Sblk, W' t ℓ' = true) ∧ max 0 (θ - 1) ≤
                      ((Finset.univ.filter fun t : Fin T ↦ W' t ℓ₀ = true).card : ℝ) then
                    (PMF.iidPMF T (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁)) W').toReal else 0
              else 0)
            else
              ∑ W' : Fin T → Fin m → Bool,
                if (∀ t : Fin T, W' t ℓ₀ = true → ∃ ℓ' ∈ Sblk, W' t ℓ' = true) ∧
                    θ ≤ ((Finset.univ.filter fun t : Fin T ↦ W' t ℓ₀ = true).card : ℝ) then
                  (PMF.iidPMF T (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁)) W').toReal else 0) ≤
        ∑ w₀ : Fin m → Bool,
          (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁) w₀).toReal *
            if w₀ ℓ₀ = true then (if ∃ ℓ' ∈ Sblk, w₀ ℓ' = true then B₁ else 0) else B₀ := by
      refine Finset.sum_le_sum fun w₀ _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      split_ifs with hw₀ hex
      · exact ih (le_max_left 0 (θ - 1))
      · exact le_rfl
      · exact ih hθ
    have hmass_true_ex :
        (∑ w₀ : Fin m → Bool,
          (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁) w₀).toReal *
            if w₀ ℓ₀ = true ∧ ∃ ℓ' ∈ Sblk, w₀ ℓ' = true then (1 : ℝ) else 0) =
          (p₁ : ℝ) * qm := by
      have hpt : ∀ w₀ : Fin m → Bool,
          (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁) w₀).toReal *
            (if w₀ ℓ₀ = true ∧ ∃ ℓ' ∈ Sblk, w₀ ℓ' = true then (1 : ℝ) else 0) =
          if w₀ ℓ₀ = true ∧ ¬ (∀ ℓ' ∈ Sblk, w₀ ℓ' = false) then
            (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁) w₀).toReal else 0 := fun w₀ ↦ by
        have hex_iff : (∃ ℓ' ∈ Sblk, w₀ ℓ' = true) ↔ ¬ (∀ ℓ' ∈ Sblk, w₀ ℓ' = false) := by
          simp [not_forall]
        by_cases h1 : w₀ ℓ₀ = true ∧ ∃ ℓ' ∈ Sblk, w₀ ℓ' = true
        · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, hex_iff.mp h1.2⟩, mul_one]
        · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 ⟨h.1, hex_iff.mpr h.2⟩), mul_zero]
      simp_rw [hpt]; exact sum_iidPMF_true_and_not_forall_false p₁ ℓ₀ Sblk hℓ₀
    have hmass_false :
        (∑ w₀ : Fin m → Bool,
          (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁) w₀).toReal *
            if w₀ ℓ₀ = false then (1 : ℝ) else 0) = 1 - (p₁ : ℝ) := by
      have hpt : ∀ w₀ : Fin m → Bool,
          (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁) w₀).toReal *
            (if w₀ ℓ₀ = false then (1 : ℝ) else 0) =
          if ∀ ℓ' ∈ ({ℓ₀} : Finset (Fin m)), w₀ ℓ' = false then
            (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁) w₀).toReal else 0 := fun w₀ ↦ by
        by_cases hw₀ : w₀ ℓ₀ = false <;> simp [hw₀]
      simp_rw [hpt, sum_iidPMF_boolPMF_forall_false, Finset.card_singleton, pow_one]
    have hlin :
        (∑ w₀ : Fin m → Bool,
          (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁) w₀).toReal *
            if w₀ ℓ₀ = true then (if ∃ ℓ' ∈ Sblk, w₀ ℓ' = true then B₁ else 0) else B₀) =
        ((p₁ : ℝ) * qm) * B₁ + (1 - (p₁ : ℝ)) * B₀ := by
      have hpt : ∀ w₀ : Fin m → Bool,
          (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁) w₀).toReal *
            (if w₀ ℓ₀ = true then (if ∃ ℓ' ∈ Sblk, w₀ ℓ' = true then B₁ else 0) else B₀) =
          ((PMF.iidPMF m (ProbabilityTheory.boolPMF p₁) w₀).toReal *
            (if w₀ ℓ₀ = true ∧ ∃ ℓ' ∈ Sblk, w₀ ℓ' = true then (1 : ℝ) else 0)) * B₁ +
          ((PMF.iidPMF m (ProbabilityTheory.boolPMF p₁) w₀).toReal *
            (if w₀ ℓ₀ = false then (1 : ℝ) else 0)) * B₀ := fun w₀ ↦ by
        cases hw₀ : w₀ ℓ₀ <;> by_cases hex : ∃ ℓ' ∈ Sblk, w₀ ℓ' = true <;> simp [hex]
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, hmass_true_ex, hmass_false]
    have hcomb : ((p₁ : ℝ) * qm) * B₁ + (1 - (p₁ : ℝ)) * B₀ ≤
        if θ ≤ ((T + 1 : ℕ) : ℝ) then qm ^ θ else 0 := by
      rw [Nat.cast_add, Nat.cast_one]
      by_cases hθT1 : θ ≤ (T : ℝ) + 1
      · rw [ite_eq_left hθT1]
        have hθ'T : max 0 (θ - 1) ≤ (T : ℝ) := max_le_iff.mpr ⟨Nat.cast_nonneg T, by linarith⟩
        have hqm_B₁ : qm * B₁ ≤ qm ^ θ := by
          rw [show B₁ = qm ^ max 0 (θ - 1) from ite_eq_left hθ'T]
          by_cases hqm_eq0 : qm = 0
          · by_cases hθ0 : θ = 0
            · subst hθ0; simp [hqm_eq0]
            · rw [hqm_eq0, zero_mul, Real.zero_rpow (lt_of_le_of_ne hθ (Ne.symm hθ0)).ne']
          · have hqm_pos : 0 < qm := lt_of_le_of_ne hqm0 (Ne.symm hqm_eq0)
            calc
              qm * qm ^ max 0 (θ - 1) = qm ^ ((1 : ℝ) + max 0 (θ - 1)) := by
                rw [Real.rpow_add hqm_pos, Real.rpow_one]
              _ ≤ qm ^ θ :=
                Real.rpow_le_rpow_of_exponent_ge hqm_pos hqm1 (by linarith [le_max_right 0 (θ - 1)])
        have hB₀_le : B₀ ≤ qm ^ θ := by
          dsimp only [B₀]; split_ifs
          · exact le_rfl
          · exact Real.rpow_nonneg hqm0 θ
        have hp₁_nn : 0 ≤ (p₁ : ℝ) := p₁.2.1
        calc
          ((p₁ : ℝ) * qm) * B₁ + (1 - (p₁ : ℝ)) * B₀
            = (p₁ : ℝ) * (qm * B₁) + (1 - (p₁ : ℝ)) * B₀ := by ring
          _ ≤ (p₁ : ℝ) * (qm ^ θ) + (1 - (p₁ : ℝ)) * (qm ^ θ) := by gcongr
          _ = qm ^ θ := by ring
      · rw [ite_eq_right hθT1]
        have h1 : ¬ (max 0 (θ - 1) ≤ (T : ℝ)) :=
          fun h ↦ hθT1 (by linarith [le_max_right 0 (θ - 1), max_le_iff.mp h])
        have h2 : ¬ (θ ≤ (T : ℝ)) := fun h ↦ hθT1 (by linarith)
        simp [B₁, B₀, h1, h2]
    exact hstep_w0.trans (hlin.trans_le hcomb)

/-- **Conditional uninfected-block false-positive upper bound (Phase 1 of Achievability)**:
when item `i` lies in an uninfected block `ℓ = ⌊i / C⌋` (`isBlockInfected m C u ℓ = false`),
the probability under `twoStageMatrixPMF m C T hC p₁ 1` that `twoStageDecoder p₁ 1 ε` declares
item `i` infected is at most `(1 - (1 - p₁) ^ K_blk) ^ (p₁ * (1 - ε) * T)`. -/
theorem prob_twoStageDecoder_true_of_uninfectedBlock_le (m C T : ℕ) (hC : 0 < C)
    (p₁ : unitInterval) (hp₁0 : 0 < (p₁ : ℝ)) (hp₁1 : (p₁ : ℝ) < 1)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (u : Fin (m * C) → Bool) (i : Fin (m * C))
    (hblk : isBlockInfected m C u ⟨i.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr i.2⟩ = false)
    (K_blk : ℕ)
    (hK : (Finset.univ.filter fun ℓ' : Fin m ↦ isBlockInfected m C u ℓ' = true).card ≤ K_blk) :
    ((twoStageMatrixPMF m C T hC p₁ 1).toMeasure).real
        {X | twoStageDecoder p₁ 1 ε X (InformationTheory.groupTestOutcome X u) i = true} ≤
      (1 - (1 - (p₁ : ℝ)) ^ K_blk) ^ ((p₁ : ℝ) * (1 - ε) * (T : ℝ)) := by
  let ℓ₀ : Fin m := ⟨i.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr i.2⟩
  let Sblk : Finset (Fin m) := Finset.univ.filter fun ℓ' : Fin m ↦ isBlockInfected m C u ℓ' = true
  have hℓ₀_not : ℓ₀ ∉ Sblk := fun hmem ↦
    Bool.false_ne_true (hblk.symm.trans (Finset.mem_filter.mp hmem).2)
  let expand : (Fin T → Fin m → Bool) → (Fin T → Fin (m * C) → Bool) :=
    fun W t j ↦ W t ⟨j.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr j.2⟩
  have hexp_pmf :
      twoStageMatrixPMF m C T hC p₁ 1 =
        (PMF.iidPMF T (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁))).map expand := by
    rw [twoStageMatrixPMF_def, twoStageRowPMF_one_eq_map m C hC p₁]
    induction T with
    | zero => rw [PMF.iidPMF_zero, PMF.iidPMF_zero, PMF.pure_map]; congr 1; ext t; exact t.elim0
    | succ T ih =>
      rw [PMF.iidPMF_succ, PMF.iidPMF_succ, PMF.map_bind, PMF.bind_map]
      refine congrArg _ (funext fun w₀ ↦ ?_)
      dsimp only [Function.comp_def]; rw [ih, PMF.map_comp, PMF.map_comp]
      congr 1; funext W'; ext t; cases t using Fin.cases <;> rfl
  let θ : ℝ := (p₁ : ℝ) * (1 - ε) * (T : ℝ)
  have hθ0 : 0 ≤ θ := mul_nonneg (mul_nonneg hp₁0.le (sub_nonneg.mpr hε1.le)) (Nat.cast_nonneg T)
  have hθT : θ ≤ (T : ℝ) := by
    have hprod_le1 : (p₁ : ℝ) * (1 - ε) ≤ 1 := by nlinarith [hp₁0.le, hp₁1.le, hε0, hε1.le]
    nlinarith [Nat.cast_nonneg (α := ℝ) T]
  have hsub :
      expand ⁻¹'
        {X : Fin T → Fin (m * C) → Bool |
          twoStageDecoder p₁ 1 ε X (InformationTheory.groupTestOutcome X u) i = true} ⊆
      {W : Fin T → Fin m → Bool |
        (∀ t : Fin T, W t ℓ₀ = true → ∃ ℓ' ∈ Sblk, W t ℓ' = true) ∧
          θ ≤ ((Finset.univ.filter fun t : Fin T ↦ W t ℓ₀ = true).card : ℝ)} := by
    intro W hW
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, twoStageDecoder_eq_true_iff,
      InformationTheory.compScreen_groupTestOutcome_eq_true_iff] at hW
    refine ⟨fun t ht ↦ ?_, ?_⟩
    · obtain ⟨j, huj, hXj⟩ := hW.1 t ht
      let ℓ' : Fin m := ⟨j.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr j.2⟩
      let r' : Fin C := ⟨j.1 % C, Nat.mod_lt j.1 hC⟩
      have hidx : (⟨ℓ'.1 * C + r'.1, by nlinarith [ℓ'.2, r'.2]⟩ : Fin (m * C)) = j := by
        apply Fin.ext; dsimp only [ℓ', r']; rw [Nat.mul_comm]; exact Nat.div_add_mod j.1 C
      have hblk' : ℓ' ∈ Sblk := by
        simp only [Sblk, Finset.mem_filter, Finset.mem_univ, true_and, isBlockInfected_eq_true_iff]
        exact ⟨r', hidx.symm ▸ huj⟩
      exact ⟨ℓ', hblk', hXj⟩
    · have hone : ((1 : unitInterval) : ℝ) = 1 := rfl
      have hcnt : InformationTheory.itemTestCount (expand W) i =
          (Finset.univ.filter fun t : Fin T ↦ W t ℓ₀ = true).card := by
        rw [InformationTheory.itemTestCount_def]
      have h2 := hW.2; rw [hone, mul_one, hcnt] at h2; exact h2
  have hstep1 :
      ((twoStageMatrixPMF m C T hC p₁ 1).toMeasure).real
        {X | twoStageDecoder p₁ 1 ε X (InformationTheory.groupTestOutcome X u) i = true} ≤
      (1 - (1 - (p₁ : ℝ)) ^ Sblk.card) ^ θ := by
    rw [hexp_pmf, measureReal_map_pmf _ Measurable.of_discrete MeasurableSet.of_discrete]
    calc
      ((PMF.iidPMF T (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁))).toMeasure).real
          (expand ⁻¹'
            {X | twoStageDecoder p₁ 1 ε X (InformationTheory.groupTestOutcome X u) i = true})
        ≤ ((PMF.iidPMF T (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁))).toMeasure).real
            {W : Fin T → Fin m → Bool |
              (∀ t : Fin T, W t ℓ₀ = true → ∃ ℓ' ∈ Sblk, W t ℓ' = true) ∧
                θ ≤ ((Finset.univ.filter fun t : Fin T ↦ W t ℓ₀ = true).card : ℝ)} :=
          measureReal_mono hsub
      _ = ∑ W : Fin T → Fin m → Bool,
            if (∀ t : Fin T, W t ℓ₀ = true → ∃ ℓ' ∈ Sblk, W t ℓ' = true) ∧
                θ ≤ ((Finset.univ.filter fun t : Fin T ↦ W t ℓ₀ = true).card : ℝ) then
              (PMF.iidPMF T (PMF.iidPMF m (ProbabilityTheory.boolPMF p₁)) W).toReal
            else 0 := by rw [measureReal_pmf_eq_sum]; rfl
      _ ≤ if θ ≤ (T : ℝ) then (1 - (1 - (p₁ : ℝ)) ^ Sblk.card) ^ θ else 0 :=
          sum_iidPMF_uninfectedBlock_indep_le p₁ ℓ₀ Sblk hℓ₀_not hθ0
      _ = (1 - (1 - (p₁ : ℝ)) ^ Sblk.card) ^ θ := ite_eq_left hθT
  have h1p_nn : 0 ≤ 1 - (p₁ : ℝ) := sub_nonneg.mpr hp₁1.le
  have h1p_le1 : 1 - (p₁ : ℝ) ≤ 1 := sub_le_self 1 hp₁0.le
  exact hstep1.trans (Real.rpow_le_rpow (sub_nonneg.mpr (pow_le_one₀ h1p_nn h1p_le1))
    (sub_le_sub_left (pow_le_pow_of_le_one h1p_nn h1p_le1 hK) 1) hθ0)

end UninfectedBlockBound

end Papers.arxiv_2501_12588

end

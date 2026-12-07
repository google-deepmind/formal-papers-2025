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

public import Papers.arxiv_2501_12588.FalsePositiveBound
public import Papers.arxiv_2501_12588.MarkovConcentration

/-!
# Two-Phase Non-Adaptive Block-Item Scheme and Error Decomposition (`arXiv:2501.12588v3`)

Formalization of the two-phase non-adaptive group testing matrix ensemble `twoPhaseMatrixPMF`,
its per-item decoder `twoPhaseDecoder`, and the non-asymptotic random-ensemble error probability
upper bound from Aditya Narayan Ravi and Ilan Shomorony, *"Fundamental Limits of Non-Adaptive Group
Testing with Markovian Correlation"* (`arXiv:2501.12588v3`, Section IV-A and Section IV-B).

## Main declarations

- **Two-phase matrix ensemble & per-item decoder**: `extendPhase1Matrix`, `twoPhaseMatrixPMF`,
  `twoPhaseDecoder`, `isPerItemDecoder_twoPhaseDecoder`.
- **Phase-2 COMP false-positive bound**: `prob_compScreen_true_of_uninfected_le`.
- **Two-phase ensemble error decomposition**: `randomGroupTestErrorProb_twoPhase_le`.

## Source correspondence

- **Section IV-A & IV-B (`Proof_of_thm_1/proof.tex`)**:
  - Phase 1 block-level selection (`p_2 = 1`) on `m = ⌊n / C⌋` blocks of size `C` combined with
    Phase 2 i.i.d. `Bernoulli(p_2')` COMP refinement across all `n` items (including `< C`
    remainder items and candidate infected blocks): `extendPhase1Matrix`, `twoPhaseMatrixPMF`,
    `twoPhaseDecoder`, `isPerItemDecoder_twoPhaseDecoder`.
  - Four-term non-asymptotic ensemble error bound (infected-block overflow tail, infected-item
    Phase-1 KL false-negative bound, uninfected-block Phase-1 false-positive bound, and candidate
    Phase-2 COMP false-positive bound): `prob_compScreen_true_of_uninfected_le`,
    `randomGroupTestErrorProb_twoPhase_le`.

## Formalization notes

- Resolves the single-phase `p_2 = 1 - 1/n` obstruction (see `Papers/arxiv_2501_12588/README.md`
  `## Formalization Notes`) by pairing Phase-1 block selection (`p_2 = 1`) with an independent
  non-adaptive Phase-2 `Bernoulli(p_2')` COMP refinement stage, preserving both non-adaptivity
  and per-item decoding (`isPerItemDecoder_twoPhaseDecoder`).
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2501_12588

/-! ### Two-phase matrix ensemble and per-item decoder -/

section TwoPhaseDefinitions

/-- Zero-pad a Phase-1 block-testing matrix `X₁ : Fin T₁ → Fin (m * C) → Bool` to `n` items
(`m * C ≤ n`) by setting entries at remainder coordinates `j.1 ≥ m * C` to `false`. -/
def extendPhase1Matrix (m C n : ℕ) (_hmC : m * C ≤ n) {T₁ : ℕ}
    (X₁ : Fin T₁ → Fin (m * C) → Bool) : Fin T₁ → Fin n → Bool :=
  fun t j ↦ if h : j.1 < m * C then X₁ t ⟨j.1, h⟩ else false

/-- Definitional unfolding of `extendPhase1Matrix`. -/
lemma extendPhase1Matrix_def (m C n : ℕ) (hmC : m * C ≤ n) {T₁ : ℕ}
    (X₁ : Fin T₁ → Fin (m * C) → Bool) :
    extendPhase1Matrix m C n hmC X₁ =
      fun t j ↦ if h : j.1 < m * C then X₁ t ⟨j.1, h⟩ else false := by rfl

/-- Evaluation of `extendPhase1Matrix` on a block coordinate `j.1 < m * C`. -/
@[simp]
lemma extendPhase1Matrix_apply_lt (m C n : ℕ) (hmC : m * C ≤ n) {T₁ : ℕ}
    (X₁ : Fin T₁ → Fin (m * C) → Bool) (t : Fin T₁) (j : Fin n) (hj : j.1 < m * C) :
    extendPhase1Matrix m C n hmC X₁ t j = X₁ t ⟨j.1, hj⟩ :=
  dite_eq_left hj

/-- Evaluation of `extendPhase1Matrix` on a remainder coordinate `m * C ≤ j.1`. -/
@[simp]
lemma extendPhase1Matrix_apply_ge (m C n : ℕ) (hmC : m * C ≤ n) {T₁ : ℕ}
    (X₁ : Fin T₁ → Fin (m * C) → Bool) (t : Fin T₁) (j : Fin n) (hj : m * C ≤ j.1) :
    extendPhase1Matrix m C n hmC X₁ t j = false :=
  dite_eq_right (not_lt.mpr hj)

/-- Two-phase non-adaptive test-matrix `PMF` on `Fin (T₁ + T₂) → Fin n → Bool`: concatenates `T₁`
Phase-1 block-selection tests (`twoStageMatrixPMF m C T₁ hC p₁ 1` padded to `n` items) and `T₂`
independent Phase-2 `Bernoulli(p₂')` pooled tests across all `n` items. -/
def twoPhaseMatrixPMF (m C n T₁ T₂ : ℕ) (hC : 0 < C) (hmC : m * C ≤ n)
    (p₁ p₂' : unitInterval) : PMF (Fin (T₁ + T₂) → Fin n → Bool) :=
  (twoStageMatrixPMF m C T₁ hC p₁ 1).bind fun X₁ ↦
    (PMF.iidPMF T₂ (PMF.iidPMF n (ProbabilityTheory.boolPMF p₂'))).map fun X₂ ↦
      Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂

/-- Definitional unfolding of `twoPhaseMatrixPMF`. -/
lemma twoPhaseMatrixPMF_def (m C n T₁ T₂ : ℕ) (hC : 0 < C) (hmC : m * C ≤ n)
    (p₁ p₂' : unitInterval) :
    twoPhaseMatrixPMF m C n T₁ T₂ hC hmC p₁ p₂' =
      (twoStageMatrixPMF m C T₁ hC p₁ 1).bind fun X₁ ↦
        (PMF.iidPMF T₂ (PMF.iidPMF n (ProbabilityTheory.boolPMF p₂'))).map fun X₂ ↦
          Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂ := by rfl

/-- Two-phase per-item decoder on `Fin (T₁ + T₂) → Fin n → Bool`: for `i.1 < m * C`, item `i` is
declared infected iff both the Phase-1 two-stage decoder `twoStageDecoder p₁ 1 ε` and the Phase-2
COMP screener `compScreen` output `true`; for remainder items `m * C ≤ i.1`, `compScreen` on
Phase 2 is used directly. -/
def twoPhaseDecoder (m C n : ℕ) (hmC : m * C ≤ n) (p₁ : unitInterval) (ε : ℝ) (T₁ T₂ : ℕ)
    (X : Fin (T₁ + T₂) → Fin n → Bool) (y : Fin (T₁ + T₂) → Bool) (i : Fin n) : Bool :=
  let X₁ : Fin T₁ → Fin (m * C) → Bool :=
    fun t j ↦ X (Fin.castAdd T₂ t) ⟨j.1, lt_of_lt_of_le j.2 hmC⟩
  let y₁ : Fin T₁ → Bool := fun t ↦ y (Fin.castAdd T₂ t)
  let X₂ : Fin T₂ → Fin n → Bool := fun t j ↦ X (Fin.natAdd T₁ t) j
  let y₂ : Fin T₂ → Bool := fun t ↦ y (Fin.natAdd T₁ t)
  if h : i.1 < m * C then
    twoStageDecoder p₁ 1 ε X₁ y₁ ⟨i.1, h⟩ && InformationTheory.compScreen X₂ y₂ i
  else
    InformationTheory.compScreen X₂ y₂ i

/-- Definitional unfolding of `twoPhaseDecoder`. -/
lemma twoPhaseDecoder_def (m C n : ℕ) (hmC : m * C ≤ n) (p₁ : unitInterval) (ε : ℝ)
    (T₁ T₂ : ℕ) (X : Fin (T₁ + T₂) → Fin n → Bool) (y : Fin (T₁ + T₂) → Bool) (i : Fin n) :
    twoPhaseDecoder m C n hmC p₁ ε T₁ T₂ X y i =
      let X₁ : Fin T₁ → Fin (m * C) → Bool :=
        fun t j ↦ X (Fin.castAdd T₂ t) ⟨j.1, lt_of_lt_of_le j.2 hmC⟩
      let y₁ : Fin T₁ → Bool := fun t ↦ y (Fin.castAdd T₂ t)
      let X₂ : Fin T₂ → Fin n → Bool := fun t j ↦ X (Fin.natAdd T₁ t) j
      let y₂ : Fin T₂ → Bool := fun t ↦ y (Fin.natAdd T₁ t)
      if h : i.1 < m * C then
        twoStageDecoder p₁ 1 ε X₁ y₁ ⟨i.1, h⟩ && InformationTheory.compScreen X₂ y₂ i
      else
        InformationTheory.compScreen X₂ y₂ i := by rfl

/-- `twoPhaseDecoder` is a per-item (column-local) decoder. -/
theorem isPerItemDecoder_twoPhaseDecoder (m C n : ℕ) (hmC : m * C ≤ n) (p₁ : unitInterval)
    (ε : ℝ) (T₁ T₂ : ℕ) :
    InformationTheory.IsPerItemDecoder (twoPhaseDecoder m C n hmC p₁ ε T₁ T₂) := by
  rw [InformationTheory.isPerItemDecoder_iff]
  intro X X' y i hcol
  let X₁ : Fin T₁ → Fin (m * C) → Bool :=
    fun t j ↦ X (Fin.castAdd T₂ t) ⟨j.1, lt_of_lt_of_le j.2 hmC⟩
  let X'₁ : Fin T₁ → Fin (m * C) → Bool :=
    fun t j ↦ X' (Fin.castAdd T₂ t) ⟨j.1, lt_of_lt_of_le j.2 hmC⟩
  let y₁ : Fin T₁ → Bool := fun t ↦ y (Fin.castAdd T₂ t)
  let X₂ : Fin T₂ → Fin n → Bool := fun t j ↦ X (Fin.natAdd T₁ t) j
  let X'₂ : Fin T₂ → Fin n → Bool := fun t j ↦ X' (Fin.natAdd T₁ t) j
  let y₂ : Fin T₂ → Bool := fun t ↦ y (Fin.natAdd T₁ t)
  have hcomp₂ : InformationTheory.compScreen X₂ y₂ i = InformationTheory.compScreen X'₂ y₂ i :=
    (InformationTheory.isPerItemDecoder_iff.mp InformationTheory.isPerItemDecoder_compScreen)
      X₂ X'₂ y₂ i (fun t ↦ hcol (Fin.natAdd T₁ t))
  rw [twoPhaseDecoder_def, twoPhaseDecoder_def]
  dsimp only
  split_ifs with hi
  · have hstage₁ :
        twoStageDecoder p₁ 1 ε X₁ y₁ ⟨i.1, hi⟩ = twoStageDecoder p₁ 1 ε X'₁ y₁ ⟨i.1, hi⟩ :=
      (InformationTheory.isPerItemDecoder_iff.mp (isPerItemDecoder_twoStageDecoder p₁ 1 ε))
        X₁ X'₁ y₁ ⟨i.1, hi⟩ (fun t ↦ hcol (Fin.castAdd T₂ t))
    rw [hstage₁, hcomp₂]
  · exact hcomp₂

end TwoPhaseDefinitions

/-! ### Phase-2 COMP false-positive bound and two-phase error decomposition -/

section TwoPhaseErrorBound

private lemma measureReal_pmf_eq_sum_ite {α : Type*} [Fintype α] [MeasurableSpace α]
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

private lemma measureReal_iidPMF_pi_set {T : ℕ} {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : PMF α) (E : Fin T → Set α) :
    ((PMF.iidPMF T μ).toMeasure).real (Set.univ.pi E) =
      ∏ t : Fin T, (μ.toMeasure).real (E t) := by
  have hmeas_eq : (PMF.iidPMF T μ).toMeasure = Measure.pi fun _ : Fin T ↦ μ.toMeasure := by
    refine Measure.ext_of_singleton fun f ↦ ?_
    have hpi : ({f} : Set (Fin T → α)) = Set.univ.pi fun t : Fin T ↦ {f t} := by
      ext g; simp [funext_iff]
    have hsing : ∀ t : Fin T, μ.toMeasure {f t} = μ (f t) := fun t ↦
      PMF.toMeasure_apply_singleton μ (f t) (measurableSet_singleton (f t))
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton f), PMF.iidPMF_apply, hpi,
      Measure.pi_pi]
    simp only [hsing]
  rw [Measure.real, hmeas_eq, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (μ : PMF α) :
    ∑ a : α, (μ a).toReal = 1 := by
  have h1 : (∑' a : α, μ a) = 1 := μ.tsum_coe
  rw [tsum_fintype] at h1
  have h2 := congrArg ENNReal.toReal h1
  rwa [ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top μ a), ENNReal.toReal_one] at h2

private lemma sum_ite_const_zero {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] (c : ℝ) :
    (∑ i : α, if P i then c else 0) = ((Finset.univ.filter P).card : ℝ) * c := by
  classical
  have h : (∑ i : α, if P i then c else 0) =
      ∑ i ∈ Finset.univ, if i ∈ Finset.univ.filter P then c else 0 :=
    Finset.sum_congr rfl fun i _ ↦ by
      by_cases hi : P i
      · rw [ite_eq_left hi, ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)]
      · rw [ite_eq_right hi, ite_eq_right (fun hmem ↦ hi (Finset.mem_filter.mp hmem).2)]
  rw [h, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]

/-- **Phase-2 COMP false-positive upper bound**: under `T₂` i.i.d. `Bernoulli(p₂')` pooled tests,
for any uninfected item `i` (`u i = false`) and any upper bound `D ≥ defectiveCount u`, the
probability that `compScreen` falsely declares item `i` infected is at most
`(1 - p₂' * (1 - p₂') ^ D) ^ T₂`. -/
theorem prob_compScreen_true_of_uninfected_le (T₂ n : ℕ) (p₂' : unitInterval)
    (u : Fin n → Bool) (i : Fin n) (hu : u i = false) (D : ℕ)
    (hD : InformationTheory.defectiveCount u ≤ D) :
    ((PMF.iidPMF T₂ (PMF.iidPMF n (ProbabilityTheory.boolPMF p₂'))).toMeasure).real
        {X₂ | InformationTheory.compScreen X₂ (InformationTheory.groupTestOutcome X₂ u) i = true} ≤
      (1 - (p₂' : ℝ) * (1 - (p₂' : ℝ)) ^ D) ^ T₂ := by
  classical
  let μrow : PMF (Fin n → Bool) := PMF.iidPMF n (ProbabilityTheory.boolPMF p₂')
  let BadRow : Set (Fin n → Bool) :=
    {row : Fin n → Bool | ¬ (row i = true ∧ ∀ j : Fin n, u j = true → row j = false)}
  have hsub :
      {X₂ : Fin T₂ → Fin n → Bool |
        InformationTheory.compScreen X₂ (InformationTheory.groupTestOutcome X₂ u) i = true} ⊆
      Set.univ.pi fun _ : Fin T₂ ↦ BadRow := by
    intro X₂ hX₂
    simp only [Set.mem_ofPred_eq, InformationTheory.compScreen_groupTestOutcome_eq_true_iff] at hX₂
    rw [Set.mem_pi]
    intro t _
    simp only [BadRow, Set.mem_ofPred_eq, not_and, not_forall, Bool.not_eq_false]
    intro hti
    obtain ⟨j, huj, hXtj⟩ := hX₂ t hti
    exact ⟨j, huj, hXtj⟩
  let GoodRow : Set (Fin n → Bool) :=
    Set.univ.pi fun j : Fin n ↦
      if j = i then ({true} : Set Bool) else if u j = true then {false} else Set.univ
  have hGood_sub : GoodRow ⊆ BadRowᶜ := by
    intro row hrow
    simp only [GoodRow, Set.mem_pi, Set.mem_univ, forall_true_left] at hrow
    simp only [BadRow, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
    refine ⟨?_, fun j huj ↦ ?_⟩
    · have hi := hrow i
      rw [ite_eq_left rfl, Set.mem_singleton_iff] at hi
      exact hi
    · have hj := hrow j
      have hji : j ≠ i := fun h ↦ by subst h; simp [hu] at huj
      rw [ite_eq_right hji, ite_eq_left huj, Set.mem_singleton_iff] at hj
      exact hj
  have hGood_prob :
      (μrow.toMeasure).real GoodRow =
        (p₂' : ℝ) * (1 - (p₂' : ℝ)) ^ InformationTheory.defectiveCount u := by
    rw [measureReal_iidPMF_pi_set]
    let Supp : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ u j = true
    have hi_not : i ∉ Supp := by simp [Supp, hu]
    have hfac : ∀ j : Fin n,
        ((ProbabilityTheory.boolPMF p₂').toMeasure).real
          (if j = i then ({true} : Set Bool) else if u j = true then {false} else Set.univ) =
        if j = i then (p₂' : ℝ) else if j ∈ Supp then 1 - (p₂' : ℝ) else 1 := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp [ProbabilityTheory.boolPMF_toMeasure_real_true]
      · simp only [hji, ↓reduceIte, Supp, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases huj : u j = true
        · rw [ite_eq_left huj, ite_eq_left huj, ProbabilityTheory.boolPMF_toMeasure_real_false]
        · rw [ite_eq_right huj, ite_eq_right huj, MeasureTheory.probReal_univ]
    rw [Finset.prod_congr rfl fun j _ ↦ hfac j,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ite_eq_left (rfl : i = i)]
    have herase :
        (∏ j ∈ Finset.univ.erase i,
          if j = i then (p₂' : ℝ) else if j ∈ Supp then 1 - (p₂' : ℝ) else 1) =
          (1 - (p₂' : ℝ)) ^ Supp.card := by
      have hcongr :
          (∏ j ∈ Finset.univ.erase i,
            if j = i then (p₂' : ℝ) else if j ∈ Supp then 1 - (p₂' : ℝ) else 1) =
          ∏ j ∈ Finset.univ.erase i, if j ∈ Supp then 1 - (p₂' : ℝ) else 1 :=
        Finset.prod_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj)
      rw [hcongr, Finset.prod_ite_mem, Finset.erase_inter, Finset.univ_inter,
        Finset.erase_eq_of_notMem hi_not, Finset.prod_const]
    rw [herase, InformationTheory.defectiveCount_def]
  have hBad_le : (μrow.toMeasure).real BadRow ≤ 1 - (p₂' : ℝ) * (1 - (p₂' : ℝ)) ^ D := by
    have hadd := measureReal_add_measureReal_compl (μ := μrow.toMeasure)
      (MeasurableSet.of_discrete (s := BadRow))
    rw [probReal_univ] at hadd
    have hcompl_ge :
        (p₂' : ℝ) * (1 - (p₂' : ℝ)) ^ InformationTheory.defectiveCount u ≤
          (μrow.toMeasure).real BadRowᶜ :=
      hGood_prob ▸ measureReal_mono hGood_sub
    have hpow_le : (1 - (p₂' : ℝ)) ^ D ≤ (1 - (p₂' : ℝ)) ^ InformationTheory.defectiveCount u :=
      pow_le_pow_of_le_one (sub_nonneg.mpr p₂'.2.2) (sub_le_self 1 p₂'.2.1) hD
    nlinarith [p₂'.2.1]
  calc
    ((PMF.iidPMF T₂ μrow).toMeasure).real
        {X₂ | InformationTheory.compScreen X₂ (InformationTheory.groupTestOutcome X₂ u) i = true}
      ≤ ((PMF.iidPMF T₂ μrow).toMeasure).real (Set.univ.pi fun _ : Fin T₂ ↦ BadRow) :=
          measureReal_mono hsub
    _ = ∏ _ : Fin T₂, (μrow.toMeasure).real BadRow := measureReal_iidPMF_pi_set μrow _
    _ = ((μrow.toMeasure).real BadRow) ^ T₂ := by simp [Finset.prod_const]
    _ ≤ (1 - (p₂' : ℝ) * (1 - (p₂' : ℝ)) ^ D) ^ T₂ :=
          pow_le_pow_left₀ measureReal_nonneg hBad_le T₂

private lemma groupTestOutcome_addCases_extend {m C n T₁ T₂ : ℕ} (hmC : m * C ≤ n)
    (X₁ : Fin T₁ → Fin (m * C) → Bool) (X₂ : Fin T₂ → Fin n → Bool) (u : Fin n → Bool) :
    let u_trunc : Fin (m * C) → Bool := fun j ↦ u ⟨j.1, lt_of_lt_of_le j.2 hmC⟩
    InformationTheory.groupTestOutcome (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂) u =
      Fin.addCases (InformationTheory.groupTestOutcome X₁ u_trunc)
        (InformationTheory.groupTestOutcome X₂ u) := by
  intro u_trunc
  ext t
  refine Fin.addCases (fun t₁ ↦ ?_) (fun t₂ ↦ ?_) t
  · rw [Fin.addCases_left, Bool.eq_iff_iff, InformationTheory.groupTestOutcome_eq_true_iff,
      InformationTheory.groupTestOutcome_eq_true_iff]
    refine ⟨fun ⟨j, huj, hXj⟩ ↦ ?_, fun ⟨j, huj, hXj⟩ ↦ ?_⟩
    · by_cases hj : j.1 < m * C
      · rw [Fin.addCases_left, extendPhase1Matrix_apply_lt m C n hmC X₁ t₁ j hj] at hXj
        exact ⟨⟨j.1, hj⟩, huj, hXj⟩
      · rw [Fin.addCases_left, extendPhase1Matrix_apply_ge m C n hmC X₁ t₁ j (not_lt.mp hj)] at hXj
        simp at hXj
    · refine ⟨⟨j.1, lt_of_lt_of_le j.2 hmC⟩, huj, ?_⟩
      rw [Fin.addCases_left, extendPhase1Matrix_apply_lt m C n hmC X₁ t₁ _ j.2]
      exact hXj
  · rw [Fin.addCases_right, Bool.eq_iff_iff, InformationTheory.groupTestOutcome_eq_true_iff,
      InformationTheory.groupTestOutcome_eq_true_iff]
    simp only [Fin.addCases_right]

private lemma defectiveCount_le_of_infectedBlockCount_le {m C n : ℕ} (hC : 0 < C)
    (hmC : m * C ≤ n) (hnC : n < m * C + C) (u : Fin n → Bool) (K_blk : ℕ)
    (hK : infectedBlockCount m C (fun j ↦ u ⟨j.1, lt_of_lt_of_le j.2 hmC⟩) ≤ K_blk) :
    InformationTheory.defectiveCount u ≤ C * K_blk + C := by
  classical
  let u_trunc : Fin (m * C) → Bool := fun j ↦ u ⟨j.1, lt_of_lt_of_le j.2 hmC⟩
  let S_infBlk : Finset (Fin m) :=
    Finset.univ.filter fun ℓ : Fin m ↦ isBlockInfected m C u_trunc ℓ = true
  let S_all : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ u i = true
  let f_map : Fin n → Fin (m + 1) × Fin C := fun i ↦
    if h : i.1 < m * C then
      (⟨i.1 / C, Nat.lt_succ_of_lt ((Nat.div_lt_iff_lt_mul hC).mpr h)⟩,
        ⟨i.1 % C, Nat.mod_lt i.1 hC⟩)
    else
      (⟨m, Nat.lt_succ_self m⟩, ⟨i.1 - m * C, by omega⟩)
  have hinj : Set.InjOn f_map (S_all : Set (Fin n)) := by
    intro i₁ _ i₂ _ heq
    dsimp only [f_map] at heq
    split_ifs at heq with h₁ h₂ h₂
    · have hdiv := congrArg (fun p : Fin (m + 1) × Fin C ↦ p.1.1) heq
      have hmod := congrArg (fun p : Fin (m + 1) × Fin C ↦ p.2.1) heq
      dsimp only at hdiv hmod
      apply Fin.ext
      rw [← Nat.div_add_mod i₁.1 C, ← Nat.div_add_mod i₂.1 C, hdiv, hmod]
    · have hdiv := congrArg (fun p : Fin (m + 1) × Fin C ↦ p.1.1) heq
      dsimp only at hdiv
      have : i₁.1 / C < m := (Nat.div_lt_iff_lt_mul hC).mpr h₁
      omega
    · have hdiv := congrArg (fun p : Fin (m + 1) × Fin C ↦ p.1.1) heq
      dsimp only at hdiv
      have : i₂.1 / C < m := (Nat.div_lt_iff_lt_mul hC).mpr h₂
      omega
    · have hsub := congrArg (fun p : Fin (m + 1) × Fin C ↦ p.2.1) heq
      dsimp only at hsub
      apply Fin.ext
      omega
  let B_set : Finset (Fin (m + 1)) :=
    (S_infBlk.image fun ℓ : Fin m ↦ (⟨ℓ.1, Nat.lt_succ_of_lt ℓ.2⟩ : Fin (m + 1))) ∪
      {⟨m, Nat.lt_succ_self m⟩}
  have himg : ∀ i ∈ S_all, f_map i ∈ B_set ×ˢ (Finset.univ : Finset (Fin C)) := by
    intro i hi
    have hui : u i = true := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_product]
    refine ⟨?_, Finset.mem_univ _⟩
    dsimp only [f_map]
    split_ifs with hlt
    · apply Finset.mem_union_left
      rw [Finset.mem_image]
      let ℓ : Fin m := ⟨i.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr hlt⟩
      let r : Fin C := ⟨i.1 % C, Nat.mod_lt i.1 hC⟩
      refine ⟨ℓ, ?_, Fin.ext rfl⟩
      simp only [S_infBlk, Finset.mem_filter, Finset.mem_univ, true_and,
        isBlockInfected_eq_true_iff]
      refine ⟨r, ?_⟩
      have hidx : (⟨ℓ.1 * C + r.1, lt_of_lt_of_le (by nlinarith [ℓ.2, r.2]) hmC⟩ : Fin n) = i := by
        apply Fin.ext; dsimp only [ℓ, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod i.1 C
      dsimp only [u_trunc]
      rw [hidx]
      exact hui
    · apply Finset.mem_union_right
      simp
  have hB_card : B_set.card ≤ K_blk + 1 := by
    calc
      B_set.card ≤ (S_infBlk.image fun ℓ : Fin m ↦
          (⟨ℓ.1, Nat.lt_succ_of_lt ℓ.2⟩ : Fin (m + 1))).card + 1 :=
        Finset.card_union_le _ _
      _ ≤ S_infBlk.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ ≤ infectedBlockCount m C u_trunc + 1 := by rw [← infectedBlockCount_def]
      _ ≤ K_blk + 1 := Nat.add_le_add_right hK 1
  have hS_card : S_all.card ≤ (B_set ×ˢ (Finset.univ : Finset (Fin C))).card :=
    Finset.card_le_card_of_injOn f_map himg hinj
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hS_card
  rw [InformationTheory.defectiveCount_def]
  calc
    S_all.card ≤ B_set.card * C := hS_card
    _ ≤ (K_blk + 1) * C := Nat.mul_le_mul_right C hB_card
    _ = C * K_blk + C := by ring

private lemma twoPhase_fixedU_error_le {m C n T₁ T₂ : ℕ} (hC : 0 < C) (hmC : m * C ≤ n)
    (hnC : n < m * C + C) (p₁ p₂' : unitInterval) (hp₁0 : 0 < (p₁ : ℝ)) (hp₁1 : (p₁ : ℝ) < 1)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (K_blk : ℕ) (u : Fin n → Bool)
    (hK : infectedBlockCount m C (fun j ↦ u ⟨j.1, lt_of_lt_of_le j.2 hmC⟩) ≤ K_blk) :
    InformationTheory.randomGroupTestErrorProb (PMF.pure u)
        (twoPhaseMatrixPMF m C n T₁ T₂ hC hmC p₁ p₂')
        (twoPhaseDecoder m C n hmC p₁ ε T₁ T₂) ≤
      (InformationTheory.defectiveCount u : ℝ) *
        Real.exp (-(T₁ : ℝ) * InformationTheory.binaryKLDiv ((p₁ : ℝ) * (1 - ε)) (p₁ : ℝ)) +
      (n : ℝ) * (1 - (1 - (p₁ : ℝ)) ^ K_blk) ^ ((p₁ : ℝ) * (1 - ε) * (T₁ : ℝ)) +
      ((C * K_blk + C : ℕ) : ℝ) *
        (1 - (p₂' : ℝ) * (1 - (p₂' : ℝ)) ^ (C * K_blk + C)) ^ T₂ := by
  classical
  let ν := twoPhaseMatrixPMF m C n T₁ T₂ hC hmC p₁ p₂'
  let g := twoPhaseDecoder m C n hmC p₁ ε T₁ T₂
  let u_trunc : Fin (m * C) → Bool := fun j ↦ u ⟨j.1, lt_of_lt_of_le j.2 hmC⟩
  have hsum_pure :
      InformationTheory.randomGroupTestErrorProb (PMF.pure u) ν g ≤
        ∑ i : Fin n, (ν.toMeasure).real {X | g X (InformationTheory.groupTestOutcome X u) i ≠
          u i} := by
    have h1 := randomGroupTestErrorProb_le_sum (PMF.pure u) ν g
    simpa only [PMF.pure_apply, apply_ite ENNReal.toReal, ENNReal.toReal_one, ENNReal.toReal_zero,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h1
  let μ₁ := twoStageMatrixPMF m C T₁ hC p₁ 1
  let μ₂ := PMF.iidPMF T₂ (PMF.iidPMF n (ProbabilityTheory.boolPMF p₂'))
  have hD : InformationTheory.defectiveCount u ≤ C * K_blk + C :=
    defectiveCount_le_of_infectedBlockCount_le hC hmC hnC u K_blk hK
  -- Bound per-item error probability for each i : Fin n
  have hitem_bound : ∀ i : Fin n,
      (ν.toMeasure).real {X | g X (InformationTheory.groupTestOutcome X u) i ≠ u i} ≤
        (if u i = true then
          Real.exp (-(T₁ : ℝ) * InformationTheory.binaryKLDiv ((p₁ : ℝ) * (1 - ε)) (p₁ : ℝ))
        else 0) +
        (if h : i.1 < m * C then
          if u i = false ∧
            isBlockInfected m C u_trunc ⟨i.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr h⟩ = false then
            (1 - (1 - (p₁ : ℝ)) ^ K_blk) ^ ((p₁ : ℝ) * (1 - ε) * (T₁ : ℝ))
          else 0
        else 0) +
        (if u i = false ∧
            (∀ h : i.1 < m * C, isBlockInfected m C u_trunc ⟨i.1 / C,
              (Nat.div_lt_iff_lt_mul hC).mpr h⟩ = true) then
          (1 - (p₂' : ℝ) * (1 - (p₂' : ℝ)) ^ (C * K_blk + C)) ^ T₂
        else 0) := by
    intro i
    -- Rewrite ν-measure via product sum over X₁ and X₂
    have hν_sum :
        (ν.toMeasure).real {X | g X (InformationTheory.groupTestOutcome X u) i ≠ u i} =
          ∑ X₁ : Fin T₁ → Fin (m * C) → Bool, (μ₁ X₁).toReal *
            ∑ X₂ : Fin T₂ → Fin n → Bool,
              if g (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂)
                  (InformationTheory.groupTestOutcome
                    (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂) u) i ≠ u i then
                (μ₂ X₂).toReal
              else 0 := by
      rw [measureReal_pmf_eq_sum_ite]
      simp only [Set.mem_ofPred_eq]
      have hexp : ∀ X : Fin (T₁ + T₂) → Fin n → Bool,
          (ν X).toReal = ∑ X₁ : Fin T₁ → Fin (m * C) → Bool, (μ₁ X₁).toReal *
            ∑ X₂ : Fin T₂ → Fin n → Bool,
              if Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂ = X then
                (μ₂ X₂).toReal
              else 0 := by
        intro X
        dsimp only [ν]
        rw [twoPhaseMatrixPMF_def, PMF.bind_apply, tsum_fintype,
          ENNReal.toReal_sum (fun X₁ _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
            (PMF.apply_ne_top _ _))]
        refine Finset.sum_congr rfl fun X₁ _ ↦ ?_
        rw [ENNReal.toReal_mul, PMF.map_apply, tsum_fintype,
          ENNReal.toReal_sum (fun X₂ _ ↦ by split_ifs <;> [exact PMF.apply_ne_top _ _; simp])]
        refine congrArg _ (Finset.sum_congr rfl fun X₂ _ ↦ ?_)
        by_cases hmat : Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂ = X
        · rw [ite_eq_left hmat.symm, ite_eq_left hmat]
        · rw [ite_eq_right (fun h ↦ hmat h.symm), ite_eq_right hmat, ENNReal.toReal_zero]
      simp_rw [hexp]
      calc
        (∑ X, if g X (InformationTheory.groupTestOutcome X u) i ≠ u i then
            ∑ X₁, (μ₁ X₁).toReal * ∑ X₂,
              if Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂ = X then (μ₂ X₂).toReal else 0
          else 0)
          = ∑ X, ∑ X₁, ∑ X₂,
              if g X (InformationTheory.groupTestOutcome X u) i ≠ u i then
                if Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂ = X then
                  (μ₁ X₁).toReal * (μ₂ X₂).toReal
                else 0
              else 0 := by
              refine Finset.sum_congr rfl fun X _ ↦ ?_
              by_cases herr : g X (InformationTheory.groupTestOutcome X u) i ≠ u i
              · rw [ite_eq_left herr]
                refine Finset.sum_congr rfl fun X₁ _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun X₂ _ ↦ ?_
                rw [ite_eq_left herr]
                split_ifs <;> ring
              · simp [herr]
        _ = ∑ X₁, ∑ X₂, ∑ X,
              if Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂ = X then
                if g X (InformationTheory.groupTestOutcome X u) i ≠ u i then
                  (μ₁ X₁).toReal * (μ₂ X₂).toReal
                else 0
              else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun X₁ _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun X₂ _ ↦ Finset.sum_congr rfl fun X _ ↦ ?_
              by_cases h1 : g X (InformationTheory.groupTestOutcome X u) i ≠ u i <;>
                by_cases h2 : Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂ = X <;>
                simp [h1, h2]
        _ = ∑ X₁, (μ₁ X₁).toReal * ∑ X₂,
              if g (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂)
                  (InformationTheory.groupTestOutcome
                    (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂) u) i ≠ u i then
                (μ₂ X₂).toReal
              else 0 := by
              refine Finset.sum_congr rfl fun X₁ _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun X₂ _ ↦ ?_
              simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
              split_ifs <;> ring
    have hg_eval : ∀ (X₁ : Fin T₁ → Fin (m * C) → Bool) (X₂ : Fin T₂ → Fin n → Bool),
        g (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂)
          (InformationTheory.groupTestOutcome
            (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂) u) i =
        if h : i.1 < m * C then
          twoStageDecoder p₁ 1 ε X₁ (InformationTheory.groupTestOutcome X₁ u_trunc) ⟨i.1, h⟩ &&
            InformationTheory.compScreen X₂ (InformationTheory.groupTestOutcome X₂ u) i
        else
          InformationTheory.compScreen X₂ (InformationTheory.groupTestOutcome X₂ u) i := by
      intro X₁ X₂
      dsimp only [g]
      rw [twoPhaseDecoder_def, groupTestOutcome_addCases_extend hmC X₁ X₂ u]
      have hX₁_eq :
          (fun (t : Fin T₁) (j : Fin (m * C)) ↦
            Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂ (Fin.castAdd T₂ t)
              ⟨j.1, lt_of_lt_of_le j.2 hmC⟩) = X₁ := by
        ext t j
        rw [Fin.addCases_left, extendPhase1Matrix_apply_lt m C n hmC X₁ t ⟨j.1,
          lt_of_lt_of_le j.2 hmC⟩ j.2]
      have hy₁_eq :
          (fun t : Fin T₁ ↦
            Fin.addCases (InformationTheory.groupTestOutcome X₁ u_trunc)
              (InformationTheory.groupTestOutcome X₂ u) (Fin.castAdd T₂ t)) =
          InformationTheory.groupTestOutcome X₁ u_trunc := by
        ext t; simp [Fin.addCases_left]
      have hX₂_eq :
          (fun (t : Fin T₂) (j : Fin n) ↦
            Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂ (Fin.natAdd T₁ t) j) = X₂ := by
        ext t j; simp [Fin.addCases_right]
      have hy₂_eq :
          (fun t : Fin T₂ ↦
            Fin.addCases (InformationTheory.groupTestOutcome X₁ u_trunc)
              (InformationTheory.groupTestOutcome X₂ u) (Fin.natAdd T₁ t)) =
          InformationTheory.groupTestOutcome X₂ u := by
        ext t; simp [Fin.addCases_right]
      dsimp only
      rw [hX₁_eq, hy₁_eq, hX₂_eq, hy₂_eq]
    cases hui : u i
    · -- Uninfected item: u i = false
      have hcomp_bound :
          (μ₂.toMeasure).real
              {X₂ | InformationTheory.compScreen X₂ (InformationTheory.groupTestOutcome X₂ u) i =
                true} ≤
            (1 - (p₂' : ℝ) * (1 - (p₂' : ℝ)) ^ (C * K_blk + C)) ^ T₂ :=
        prob_compScreen_true_of_uninfected_le T₂ n p₂' u i hui (C * K_blk + C) hD
      by_cases hi : i.1 < m * C
      · by_cases hblk :
            isBlockInfected m C u_trunc ⟨i.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr hi⟩ = false
        · -- Uninfected block: bound via Phase 1
          have hstage₁_bound :
              (μ₁.toMeasure).real
                  {X₁ | twoStageDecoder p₁ 1 ε X₁
                    (InformationTheory.groupTestOutcome X₁ u_trunc) ⟨i.1, hi⟩ = true} ≤
                (1 - (1 - (p₁ : ℝ)) ^ K_blk) ^ ((p₁ : ℝ) * (1 - ε) * (T₁ : ℝ)) :=
            prob_twoStageDecoder_true_of_uninfectedBlock_le m C T₁ hC p₁ hp₁0 hp₁1 ε
              hε0.le hε1 u_trunc ⟨i.1, hi⟩ hblk K_blk ((infectedBlockCount_def m C u_trunc) ▸ hK)
          have hle_stage₁ :
              (ν.toMeasure).real {X | g X (InformationTheory.groupTestOutcome X u) i ≠ u i} ≤
                (μ₁.toMeasure).real
                  {X₁ | twoStageDecoder p₁ 1 ε X₁
                    (InformationTheory.groupTestOutcome X₁ u_trunc) ⟨i.1, hi⟩ = true} := by
            rw [hν_sum, measureReal_pmf_eq_sum_ite]
            refine Finset.sum_le_sum fun X₁ _ ↦ ?_
            simp only [Set.mem_ofPred_eq]
            by_cases h1 : twoStageDecoder p₁ 1 ε X₁
                (InformationTheory.groupTestOutcome X₁ u_trunc) ⟨i.1, hi⟩ = true
            · rw [ite_eq_left h1]
              calc
                (μ₁ X₁).toReal * ∑ X₂,
                    (if g (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂)
                        (InformationTheory.groupTestOutcome
                          (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂) u) i ≠ u i then
                      (μ₂ X₂).toReal
                    else 0)
                  ≤ (μ₁ X₁).toReal * ∑ X₂ : Fin T₂ → Fin n → Bool, (μ₂ X₂).toReal := by
                      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun X₂ _ ↦ ?_)
                        ENNReal.toReal_nonneg
                      split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
                _ = (μ₁ X₁).toReal := by rw [sum_pmf_toReal_eq_one, mul_one]
            · rw [ite_eq_right h1]
              have hzero :
                  (∑ X₂, if g (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂)
                      (InformationTheory.groupTestOutcome
                        (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂) u) i ≠ u i then
                    (μ₂ X₂).toReal
                  else 0) = 0 := by
                refine Finset.sum_eq_zero fun X₂ _ ↦ ite_eq_right fun herr ↦ ?_
                rw [hg_eval, dite_eq_left hi, hui] at herr
                simp [h1] at herr
              rw [hzero, mul_zero]
          have h0 : 0 ≤ (if false = false ∧
              (∀ h : i.1 < m * C,
                isBlockInfected m C u_trunc ⟨i.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr h⟩ = true) then
            (1 - (p₂' : ℝ) * (1 - (p₂' : ℝ)) ^ (C * K_blk + C)) ^ T₂
          else 0) := by
            split_ifs
            · exact pow_nonneg (sub_nonneg.mpr ((mul_le_of_le_one_right p₂'.2.1
                (pow_le_one₀ (sub_nonneg.mpr p₂'.2.2) (sub_le_self 1 p₂'.2.1))).trans p₂'.2.2)) _
            · exact le_rfl
          simp only [Bool.false_eq_true, ↓reduceIte, zero_add, dite_eq_left hi, true_and,
            hblk] at h0 ⊢
          have hle_stage₁' :
              (ν.toMeasure).real {X | g X (InformationTheory.groupTestOutcome X u) i ≠ false} ≤
                (1 - (1 - (p₁ : ℝ)) ^ K_blk) ^ ((p₁ : ℝ) * (1 - ε) * (T₁ : ℝ)) :=
            (hui ▸ hle_stage₁).trans hstage₁_bound
          linarith
        · -- Infected block: bound via Phase 2
          have hblk_true :
              isBlockInfected m C u_trunc ⟨i.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr hi⟩ = true := by
            cases hval : isBlockInfected m C u_trunc ⟨i.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr hi⟩
            · exact False.elim (hblk hval)
            · rfl
          have hle_comp :
              (ν.toMeasure).real {X | g X (InformationTheory.groupTestOutcome X u) i ≠ u i} ≤
                (μ₂.toMeasure).real
                  {X₂ | InformationTheory.compScreen X₂
                    (InformationTheory.groupTestOutcome X₂ u) i = true} := by
            rw [hν_sum, measureReal_pmf_eq_sum_ite]
            have hpt : ∀ X₁,
                (∑ X₂, if g (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂)
                    (InformationTheory.groupTestOutcome
                      (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂) u) i ≠ u i then
                  (μ₂ X₂).toReal
                else 0) ≤
                ∑ X₂, if InformationTheory.compScreen X₂
                    (InformationTheory.groupTestOutcome X₂ u) i = true then
                  (μ₂ X₂).toReal
                else 0 := fun X₁ ↦ by
              refine Finset.sum_le_sum fun X₂ _ ↦ ?_
              by_cases herr : g (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂)
                  (InformationTheory.groupTestOutcome
                    (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂) u) i ≠ u i
              · rw [hg_eval, dite_eq_left hi, hui] at herr ⊢
                simp only [ne_eq, Bool.and_eq_false_iff, not_or, Bool.not_eq_false] at herr
                rw [ite_eq_left (by simp [herr.1, herr.2]), ite_eq_left herr.2]
              · rw [ite_eq_right herr]
                split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_of_eq rfl]
            calc
              (∑ X₁, (μ₁ X₁).toReal * ∑ X₂,
                  if g (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂)
                      (InformationTheory.groupTestOutcome
                        (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂) u) i ≠ u i then
                    (μ₂ X₂).toReal
                  else 0)
                ≤ ∑ X₁, (μ₁ X₁).toReal * ∑ X₂,
                    if InformationTheory.compScreen X₂
                        (InformationTheory.groupTestOutcome X₂ u) i = true then
                      (μ₂ X₂).toReal
                    else 0 :=
                  Finset.sum_le_sum fun X₁ _ ↦
                    mul_le_mul_of_nonneg_left (hpt X₁) ENNReal.toReal_nonneg
              _ = ∑ X₂, if InformationTheory.compScreen X₂
                    (InformationTheory.groupTestOutcome X₂ u) i = true then
                  (μ₂ X₂).toReal
                else 0 := by rw [← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]
          simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, zero_add,
            dite_eq_left hi, true_and, hblk_true]
          rw [ite_eq_left (fun _ : i.1 < m * C ↦ trivial)]
          exact (hui ▸ hle_comp).trans hcomp_bound
      · -- Remainder item (¬ i.1 < m * C): bound via Phase 2
        have hle_comp :
            (ν.toMeasure).real {X | g X (InformationTheory.groupTestOutcome X u) i ≠ u i} ≤
              (μ₂.toMeasure).real
                {X₂ | InformationTheory.compScreen X₂
                  (InformationTheory.groupTestOutcome X₂ u) i = true} := by
          rw [hν_sum, measureReal_pmf_eq_sum_ite]
          calc
            (∑ X₁, (μ₁ X₁).toReal * ∑ X₂,
                if g (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂)
                    (InformationTheory.groupTestOutcome
                      (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂) u) i ≠ u i then
                  (μ₂ X₂).toReal
                else 0)
              = ∑ X₂, if InformationTheory.compScreen X₂
                  (InformationTheory.groupTestOutcome X₂ u) i = true then
                (μ₂ X₂).toReal
              else 0 := by
                have hpt : ∀ X₁,
                    (∑ X₂, if g (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂)
                        (InformationTheory.groupTestOutcome
                          (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂) u) i ≠ u i then
                      (μ₂ X₂).toReal
                    else 0) =
                    ∑ X₂, if InformationTheory.compScreen X₂
                        (InformationTheory.groupTestOutcome X₂ u) i = true then
                      (μ₂ X₂).toReal
                    else 0 := fun X₁ ↦ by
                  refine Finset.sum_congr rfl fun X₂ _ ↦ ?_
                  rw [hg_eval, dite_eq_right hi, hui]
                  simp
                simp_rw [hpt, ← Finset.sum_mul, sum_pmf_toReal_eq_one, one_mul]
          _ ≤ _ := le_rfl
        simp only [Bool.false_eq_true, ↓reduceIte, zero_add, dite_eq_right hi, true_and]
        rw [ite_eq_left (fun h ↦ False.elim (hi h))]
        exact (hui ▸ hle_comp).trans hcomp_bound
    · -- Infected item: u i = true
      have hp_pos : 0 < (p₁ : ℝ) * ((1 : unitInterval) : ℝ) := by
        simpa using hp₁0
      have hp_lt1 : (p₁ : ℝ) * ((1 : unitInterval) : ℝ) < 1 := by
        simpa using hp₁1
      by_cases hi : i.1 < m * C
      · have hfn_bound :
            (μ₁.toMeasure).real
                {X₁ | twoStageDecoder p₁ 1 ε X₁
                  (InformationTheory.groupTestOutcome X₁ u_trunc) ⟨i.1, hi⟩ = false} ≤
              Real.exp (-(T₁ : ℝ) * InformationTheory.binaryKLDiv ((p₁ : ℝ) * (1 -
                ε)) (p₁ : ℝ)) := by
          simpa using prob_twoStageDecoder_false_of_infected_le m C T₁ hC p₁ 1 hp_pos hp_lt1
            ε hε0 hε1 u_trunc ⟨i.1, hi⟩ hui
        have hle_fn :
            (ν.toMeasure).real {X | g X (InformationTheory.groupTestOutcome X u) i ≠ u i} ≤
              (μ₁.toMeasure).real
                {X₁ | twoStageDecoder p₁ 1 ε X₁
                  (InformationTheory.groupTestOutcome X₁ u_trunc) ⟨i.1, hi⟩ = false} := by
          rw [hν_sum, measureReal_pmf_eq_sum_ite]
          refine Finset.sum_le_sum fun X₁ _ ↦ ?_
          simp only [Set.mem_ofPred_eq]
          by_cases h1 : twoStageDecoder p₁ 1 ε X₁
              (InformationTheory.groupTestOutcome X₁ u_trunc) ⟨i.1, hi⟩ = false
          · rw [ite_eq_left h1]
            calc
              (μ₁ X₁).toReal * ∑ X₂,
                  (if g (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂)
                      (InformationTheory.groupTestOutcome
                        (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂) u) i ≠ u i then
                    (μ₂ X₂).toReal
                  else 0)
                ≤ (μ₁ X₁).toReal * ∑ X₂ : Fin T₂ → Fin n → Bool, (μ₂ X₂).toReal := by
                    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun X₂ _ ↦ ?_)
                      ENNReal.toReal_nonneg
                    split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
              _ = (μ₁ X₁).toReal := by rw [sum_pmf_toReal_eq_one, mul_one]
          · rw [ite_eq_right h1]
            have hzero :
                (∑ X₂, if g (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂)
                    (InformationTheory.groupTestOutcome
                      (Fin.addCases (extendPhase1Matrix m C n hmC X₁) X₂) u) i ≠ u i then
                  (μ₂ X₂).toReal
                else 0) = 0 := by
              refine Finset.sum_eq_zero fun X₂ _ ↦ ite_eq_right fun herr ↦ ?_
              rw [hg_eval, dite_eq_left hi, hui,
                InformationTheory.compScreen_groupTestOutcome_of_infected X₂ u hui] at herr
              simp [h1] at herr
            rw [hzero, mul_zero]
        simp only [↓reduceIte, Bool.true_eq_false, false_and, dite_eq_left hi, add_zero]
        exact (hui ▸ hle_fn).trans hfn_bound
      · have hzero :
            (ν.toMeasure).real {X | g X (InformationTheory.groupTestOutcome X u) i ≠ u i} = 0 := by
          rw [hν_sum]
          refine Finset.sum_eq_zero fun X₁ _ ↦ mul_eq_zero_of_right _ ?_
          refine Finset.sum_eq_zero fun X₂ _ ↦ ite_eq_right fun herr ↦ ?_
          rw [hg_eval, dite_eq_right hi, hui,
            InformationTheory.compScreen_groupTestOutcome_of_infected X₂ u hui] at herr
          exact absurd rfl herr
        have hzero' :
            (ν.toMeasure).real {X | g X (InformationTheory.groupTestOutcome X u) i ≠ true} = 0 :=
          hui ▸ hzero
        simp only [↓reduceIte, Bool.true_eq_false, false_and, dite_eq_right hi, add_zero]
        rw [hzero']
        exact Real.exp_nonneg _
  -- Sum over all i : Fin n
  have hsum_fn :
      (∑ i : Fin n, if u i = true then
          Real.exp (-(T₁ : ℝ) * InformationTheory.binaryKLDiv ((p₁ : ℝ) * (1 - ε)) (p₁ : ℝ))
        else 0) =
      (InformationTheory.defectiveCount u : ℝ) *
        Real.exp (-(T₁ : ℝ) * InformationTheory.binaryKLDiv ((p₁ : ℝ) * (1 - ε)) (p₁ : ℝ)) := by
    rw [sum_ite_const_zero, InformationTheory.defectiveCount_def]
  have hsum_fp1 :
      (∑ i : Fin n, if h : i.1 < m * C then
          if u i = false ∧
            isBlockInfected m C u_trunc ⟨i.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr h⟩ = false then
            (1 - (1 - (p₁ : ℝ)) ^ K_blk) ^ ((p₁ : ℝ) * (1 - ε) * (T₁ : ℝ))
          else 0
        else 0) ≤
      (n : ℝ) * (1 - (1 - (p₁ : ℝ)) ^ K_blk) ^ ((p₁ : ℝ) * (1 - ε) * (T₁ : ℝ)) := by
    have hbase_nn : 0 ≤ 1 - (1 - (p₁ : ℝ)) ^ K_blk :=
      sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp₁1.le) (sub_le_self 1 hp₁0.le))
    have hterm_nn : 0 ≤ (1 - (1 - (p₁ : ℝ)) ^ K_blk) ^ ((p₁ : ℝ) * (1 - ε) * (T₁ : ℝ)) :=
      Real.rpow_nonneg hbase_nn _
    calc
      (∑ i : Fin n, if h : i.1 < m * C then
          if u i = false ∧
            isBlockInfected m C u_trunc ⟨i.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr h⟩ = false then
            (1 - (1 - (p₁ : ℝ)) ^ K_blk) ^ ((p₁ : ℝ) * (1 - ε) * (T₁ : ℝ))
          else 0
        else 0) ≤ ∑ _ : Fin n,
          (1 - (1 - (p₁ : ℝ)) ^ K_blk) ^ ((p₁ : ℝ) * (1 - ε) * (T₁ : ℝ)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        split_ifs <;> [exact le_rfl; exact hterm_nn; exact hterm_nn]
      _ = (n : ℝ) * (1 - (1 - (p₁ : ℝ)) ^ K_blk) ^ ((p₁ : ℝ) * (1 - ε) * (T₁ : ℝ)) := by
        simp [nsmul_eq_mul]
  have hcand_card :
      (Finset.univ.filter fun i : Fin n ↦
        u i = false ∧
          (∀ h : i.1 < m * C,
            isBlockInfected m C u_trunc ⟨i.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr h⟩ = true)).card ≤
      C * K_blk + C := by
    let S_cand : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦
      u i = false ∧
        (∀ h : i.1 < m * C,
          isBlockInfected m C u_trunc ⟨i.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr h⟩ = true)
    let S_infBlk : Finset (Fin m) :=
      Finset.univ.filter fun ℓ : Fin m ↦ isBlockInfected m C u_trunc ℓ = true
    let f_map : Fin n → Fin (m + 1) × Fin C := fun i ↦
      if h : i.1 < m * C then
        (⟨i.1 / C, Nat.lt_succ_of_lt ((Nat.div_lt_iff_lt_mul hC).mpr h)⟩,
          ⟨i.1 % C, Nat.mod_lt i.1 hC⟩)
      else
        (⟨m, Nat.lt_succ_self m⟩, ⟨i.1 - m * C, by omega⟩)
    have hinj : Set.InjOn f_map (S_cand : Set (Fin n)) := by
      intro i₁ _ i₂ _ heq
      dsimp only [f_map] at heq
      split_ifs at heq with h₁ h₂ h₂
      · have hdiv := congrArg (fun p : Fin (m + 1) × Fin C ↦ p.1.1) heq
        have hmod := congrArg (fun p : Fin (m + 1) × Fin C ↦ p.2.1) heq
        dsimp only at hdiv hmod
        apply Fin.ext
        rw [← Nat.div_add_mod i₁.1 C, ← Nat.div_add_mod i₂.1 C, hdiv, hmod]
      · have hdiv := congrArg (fun p : Fin (m + 1) × Fin C ↦ p.1.1) heq
        dsimp only at hdiv
        have : i₁.1 / C < m := (Nat.div_lt_iff_lt_mul hC).mpr h₁
        omega
      · have hdiv := congrArg (fun p : Fin (m + 1) × Fin C ↦ p.1.1) heq
        dsimp only at hdiv
        have : i₂.1 / C < m := (Nat.div_lt_iff_lt_mul hC).mpr h₂
        omega
      · have hsub := congrArg (fun p : Fin (m + 1) × Fin C ↦ p.2.1) heq
        dsimp only at hsub
        apply Fin.ext
        omega
    let B_set : Finset (Fin (m + 1)) :=
      (S_infBlk.image fun ℓ : Fin m ↦ (⟨ℓ.1, Nat.lt_succ_of_lt ℓ.2⟩ : Fin (m + 1))) ∪
        {⟨m, Nat.lt_succ_self m⟩}
    have himg : ∀ i ∈ S_cand, f_map i ∈ B_set ×ˢ (Finset.univ : Finset (Fin C)) := by
      intro i hi
      have hprop := (Finset.mem_filter.mp hi).2.2
      rw [Finset.mem_product]
      refine ⟨?_, Finset.mem_univ _⟩
      dsimp only [f_map]
      split_ifs with hlt
      · apply Finset.mem_union_left
        rw [Finset.mem_image]
        let ℓ : Fin m := ⟨i.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr hlt⟩
        refine ⟨ℓ, ?_, Fin.ext rfl⟩
        simp only [S_infBlk, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hprop hlt
      · apply Finset.mem_union_right
        simp
    have hB_card : B_set.card ≤ K_blk + 1 := by
      calc
        B_set.card ≤ (S_infBlk.image fun ℓ : Fin m ↦
            (⟨ℓ.1, Nat.lt_succ_of_lt ℓ.2⟩ : Fin (m + 1))).card + 1 :=
          Finset.card_union_le _ _
        _ ≤ S_infBlk.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ infectedBlockCount m C u_trunc + 1 := by rw [← infectedBlockCount_def]
        _ ≤ K_blk + 1 := Nat.add_le_add_right hK 1
    have hS_card : S_cand.card ≤ (B_set ×ˢ (Finset.univ : Finset (Fin C))).card :=
      Finset.card_le_card_of_injOn f_map himg hinj
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hS_card
    calc
      S_cand.card ≤ B_set.card * C := hS_card
      _ ≤ (K_blk + 1) * C := Nat.mul_le_mul_right C hB_card
      _ = C * K_blk + C := by ring
  have hsum_fp2 :
      (∑ i : Fin n, if u i = false ∧
          (∀ h : i.1 < m * C,
            isBlockInfected m C u_trunc ⟨i.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr h⟩ = true) then
        (1 - (p₂' : ℝ) * (1 - (p₂' : ℝ)) ^ (C * K_blk + C)) ^ T₂
      else 0) ≤
      ((C * K_blk + C : ℕ) : ℝ) *
        (1 - (p₂' : ℝ) * (1 - (p₂' : ℝ)) ^ (C * K_blk + C)) ^ T₂ := by
    rw [sum_ite_const_zero]
    have hterm_nn : 0 ≤ (1 - (p₂' : ℝ) * (1 - (p₂' : ℝ)) ^ (C * K_blk + C)) ^ T₂ :=
      pow_nonneg (sub_nonneg.mpr ((mul_le_of_le_one_right p₂'.2.1
        (pow_le_one₀ (sub_nonneg.mpr p₂'.2.2) (sub_le_self 1 p₂'.2.1))).trans p₂'.2.2)) _
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcand_card) hterm_nn
  calc
    InformationTheory.randomGroupTestErrorProb (PMF.pure u) ν g
      ≤ ∑ i : Fin n, (ν.toMeasure).real {X | g X (InformationTheory.groupTestOutcome X u) i ≠
        u i} :=
          hsum_pure
    _ ≤ ∑ i : Fin n,
          ((if u i = true then
              Real.exp (-(T₁ : ℝ) * InformationTheory.binaryKLDiv ((p₁ : ℝ) * (1 - ε)) (p₁ : ℝ))
            else 0) +
            (if h : i.1 < m * C then
              if u i = false ∧
                isBlockInfected m C u_trunc ⟨i.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr h⟩ = false then
                (1 - (1 - (p₁ : ℝ)) ^ K_blk) ^ ((p₁ : ℝ) * (1 - ε) * (T₁ : ℝ))
              else 0
            else 0) +
            (if u i = false ∧
                (∀ h : i.1 < m * C, isBlockInfected m C u_trunc ⟨i.1 / C,
                  (Nat.div_lt_iff_lt_mul hC).mpr h⟩ = true) then
              (1 - (p₂' : ℝ) * (1 - (p₂' : ℝ)) ^ (C * K_blk + C)) ^ T₂
            else 0)) :=
          Finset.sum_le_sum fun i _ ↦ hitem_bound i
    _ = (∑ i : Fin n, if u i = true then
            Real.exp (-(T₁ : ℝ) * InformationTheory.binaryKLDiv ((p₁ : ℝ) * (1 - ε)) (p₁ : ℝ))
          else 0) +
          (∑ i : Fin n, if h : i.1 < m * C then
            if u i = false ∧
              isBlockInfected m C u_trunc ⟨i.1 / C, (Nat.div_lt_iff_lt_mul hC).mpr h⟩ = false then
              (1 - (1 - (p₁ : ℝ)) ^ K_blk) ^ ((p₁ : ℝ) * (1 - ε) * (T₁ : ℝ))
            else 0
          else 0) +
          (∑ i : Fin n, if u i = false ∧
              (∀ h : i.1 < m * C, isBlockInfected m C u_trunc ⟨i.1 / C,
                (Nat.div_lt_iff_lt_mul hC).mpr h⟩ = true) then
            (1 - (p₂' : ℝ) * (1 - (p₂' : ℝ)) ^ (C * K_blk + C)) ^ T₂
          else 0) := by
          simp only [Finset.sum_add_distrib]
    _ ≤ (InformationTheory.defectiveCount u : ℝ) *
          Real.exp (-(T₁ : ℝ) * InformationTheory.binaryKLDiv ((p₁ : ℝ) * (1 - ε)) (p₁ : ℝ)) +
        (n : ℝ) * (1 - (1 - (p₁ : ℝ)) ^ K_blk) ^ ((p₁ : ℝ) * (1 - ε) * (T₁ : ℝ)) +
        ((C * K_blk + C : ℕ) : ℝ) *
          (1 - (p₂' : ℝ) * (1 - (p₂' : ℝ)) ^ (C * K_blk + C)) ^ T₂ := by
          linarith [hsum_fn, hsum_fp1, hsum_fp2]

private lemma randomGroupTestErrorProb_eq_sum_pure {T n : ℕ}
    (μ : PMF (Fin n → Bool)) (ν : PMF (Fin T → Fin n → Bool))
    (g : (Fin T → Fin n → Bool) → (Fin T → Bool) → Fin n → Bool) :
    InformationTheory.randomGroupTestErrorProb μ ν g =
      ∑ u : Fin n → Bool,
        (μ u).toReal * InformationTheory.randomGroupTestErrorProb (PMF.pure u) ν g := by
  classical
  rw [InformationTheory.randomGroupTestErrorProb_def]
  have h1 : ∀ X : Fin T → Fin n → Bool,
      (ν X).toReal * InformationTheory.groupTestErrorProb μ X g =
        ∑ u : Fin n → Bool, (μ u).toReal *
          if g X (InformationTheory.groupTestOutcome X u) = u then 0 else (ν X).toReal := by
    intro X
    rw [InformationTheory.groupTestErrorProb_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    split_ifs <;> ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.mul_sum, InformationTheory.randomGroupTestErrorProb_def]
  refine congrArg ((μ u).toReal * ·) (Finset.sum_congr rfl fun X _ ↦ ?_)
  rw [InformationTheory.groupTestErrorProb_eq_sum]
  have hcongr :
      (∑ u' : Fin n → Bool,
        if g X (InformationTheory.groupTestOutcome X u') = u' then 0
        else (PMF.pure u u').toReal) =
      ∑ u' : Fin n → Bool,
        if u' = u then (if g X (InformationTheory.groupTestOutcome X u) =
          u then 0 else 1) else 0 := by
    refine Finset.sum_congr rfl fun u' _ ↦ ?_
    by_cases hu' : u' = u
    · subst hu'
      rw [PMF.pure_apply, ite_eq_left rfl, ENNReal.toReal_one, ite_eq_left rfl]
    · rw [PMF.pure_apply, ite_eq_right hu', ENNReal.toReal_zero, ite_self, ite_eq_right hu']
  rw [hcongr, Finset.sum_ite_eq' Finset.univ u, ite_eq_left (Finset.mem_univ u)]
  split_ifs <;> ring

/-- **Non-asymptotic two-phase ensemble error bound**: for any prior `μ : PMF (Fin n → Bool)`
and infected-block threshold `K_blk : ℕ`, the expected error probability of `twoPhaseDecoder`
under `twoPhaseMatrixPMF` is bounded by the sum of:
1. the infected-block overflow probability `P_μ(infectedBlockCount(U_trunc) > K_blk)`,
2. the expected defective count times the Phase-1 binary-KL false-negative bound,
3. `n` times the Phase-1 uninfected-block false-positive bound, and
4. `(C * K_blk + C)` times the Phase-2 COMP false-positive bound. -/
theorem randomGroupTestErrorProb_twoPhase_le {n : ℕ} (μ : PMF (Fin n → Bool)) (m C T₁ T₂ : ℕ)
    (hC : 0 < C) (hmC : m * C ≤ n) (hnC : n < m * C + C) (p₁ p₂' : unitInterval)
    (hp₁0 : 0 < (p₁ : ℝ)) (hp₁1 : (p₁ : ℝ) < 1) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (K_blk : ℕ) :
    InformationTheory.randomGroupTestErrorProb μ
        (twoPhaseMatrixPMF m C n T₁ T₂ hC hmC p₁ p₂')
        (twoPhaseDecoder m C n hmC p₁ ε T₁ T₂) ≤
      (μ.toMeasure).real
          {u : Fin n → Bool | K_blk < infectedBlockCount m C (fun j ↦ u ⟨j.1,
            lt_of_lt_of_le j.2 hmC⟩)} +
        (∑ u : Fin n → Bool, (μ u).toReal * (InformationTheory.defectiveCount u : ℝ)) *
          Real.exp (-(T₁ : ℝ) * InformationTheory.binaryKLDiv ((p₁ : ℝ) * (1 - ε)) (p₁ : ℝ)) +
        (n : ℝ) * (1 - (1 - (p₁ : ℝ)) ^ K_blk) ^ ((p₁ : ℝ) * (1 - ε) * (T₁ : ℝ)) +
        ((C * K_blk + C : ℕ) : ℝ) *
          (1 - (p₂' : ℝ) * (1 - (p₂' : ℝ)) ^ (C * K_blk + C)) ^ T₂ := by
  classical
  let ν := twoPhaseMatrixPMF m C n T₁ T₂ hC hmC p₁ p₂'
  let g := twoPhaseDecoder m C n hmC p₁ ε T₁ T₂
  let u_trunc : (Fin n → Bool) → Fin (m * C) → Bool := fun u j ↦ u ⟨j.1, lt_of_lt_of_le j.2 hmC⟩
  let B_bad : ℝ :=
    (n : ℝ) * (1 - (1 - (p₁ : ℝ)) ^ K_blk) ^ ((p₁ : ℝ) * (1 - ε) * (T₁ : ℝ)) +
    ((C * K_blk + C : ℕ) : ℝ) * (1 - (p₂' : ℝ) * (1 - (p₂' : ℝ)) ^ (C * K_blk + C)) ^ T₂
  have hB_nn : 0 ≤ B_bad := by
    have h1 : 0 ≤ (1 - (1 - (p₁ : ℝ)) ^ K_blk) ^ ((p₁ : ℝ) * (1 - ε) * (T₁ : ℝ)) :=
      Real.rpow_nonneg
        (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp₁1.le) (sub_le_self 1 hp₁0.le))) _
    have h2 : 0 ≤ (1 - (p₂' : ℝ) * (1 - (p₂' : ℝ)) ^ (C * K_blk + C)) ^ T₂ :=
      pow_nonneg (sub_nonneg.mpr ((mul_le_of_le_one_right p₂'.2.1
        (pow_le_one₀ (sub_nonneg.mpr p₂'.2.2) (sub_le_self 1 p₂'.2.1))).trans p₂'.2.2)) _
    dsimp only [B_bad]
    positivity
  have hpoint : ∀ u : Fin n → Bool,
      (μ u).toReal * InformationTheory.randomGroupTestErrorProb (PMF.pure u) ν g ≤
        (if K_blk < infectedBlockCount m C (u_trunc u) then (μ u).toReal else 0) +
        ((μ u).toReal * (InformationTheory.defectiveCount u : ℝ)) *
          Real.exp (-(T₁ : ℝ) * InformationTheory.binaryKLDiv ((p₁ : ℝ) * (1 - ε)) (p₁ : ℝ)) +
        (μ u).toReal * B_bad := by
    intro u
    have hμ0 : 0 ≤ (μ u).toReal := ENNReal.toReal_nonneg
    have hfn_nn : 0 ≤ ((μ u).toReal * (InformationTheory.defectiveCount u : ℝ)) *
        Real.exp (-(T₁ : ℝ) * InformationTheory.binaryKLDiv ((p₁ : ℝ) * (1 - ε)) (p₁ : ℝ)) := by
      positivity
    by_cases hK : K_blk < infectedBlockCount m C (u_trunc u)
    · rw [ite_eq_left hK]
      have herr1 : InformationTheory.randomGroupTestErrorProb (PMF.pure u) ν g ≤ 1 :=
        InformationTheory.randomGroupTestErrorProb_le_one (PMF.pure u) ν g
      have hmul : (μ u).toReal * InformationTheory.randomGroupTestErrorProb (PMF.pure u) ν g ≤
          (μ u).toReal := mul_le_of_le_one_right hμ0 herr1
      linarith [mul_nonneg hμ0 hB_nn]
    · rw [ite_eq_right hK]
      have hfixed := twoPhase_fixedU_error_le (T₁ := T₁) (T₂ := T₂) hC hmC hnC p₁ p₂' hp₁0 hp₁1
        ε hε0 hε1 K_blk u (not_lt.mp hK)
      have hmul := mul_le_mul_of_nonneg_left hfixed hμ0
      dsimp only [B_bad]
      linarith [show (μ u).toReal *
          ((InformationTheory.defectiveCount u : ℝ) *
              Real.exp (-(T₁ : ℝ) * InformationTheory.binaryKLDiv ((p₁ : ℝ) * (1 - ε)) (p₁ : ℝ)) +
            (n : ℝ) * (1 - (1 - (p₁ : ℝ)) ^ K_blk) ^ ((p₁ : ℝ) * (1 - ε) * (T₁ : ℝ)) +
            ((C * K_blk + C : ℕ) : ℝ) *
              (1 - (p₂' : ℝ) * (1 - (p₂' : ℝ)) ^ (C * K_blk + C)) ^ T₂) =
          ((μ u).toReal * (InformationTheory.defectiveCount u : ℝ)) *
            Real.exp (-(T₁ : ℝ) * InformationTheory.binaryKLDiv ((p₁ : ℝ) * (1 - ε)) (p₁ : ℝ)) +
          (μ u).toReal *
            ((n : ℝ) * (1 - (1 - (p₁ : ℝ)) ^ K_blk) ^ ((p₁ : ℝ) * (1 - ε) * (T₁ : ℝ)) +
              ((C * K_blk + C : ℕ) : ℝ) *
                (1 - (p₂' : ℝ) * (1 - (p₂' : ℝ)) ^ (C * K_blk + C)) ^ T₂) by ring]
  have hdecomp :
      InformationTheory.randomGroupTestErrorProb μ ν g =
        ∑ u : Fin n → Bool,
          (μ u).toReal * InformationTheory.randomGroupTestErrorProb (PMF.pure u) ν g :=
    randomGroupTestErrorProb_eq_sum_pure μ ν g
  calc
    InformationTheory.randomGroupTestErrorProb μ ν g
      = ∑ u : Fin n → Bool,
          (μ u).toReal * InformationTheory.randomGroupTestErrorProb (PMF.pure u) ν g :=
          hdecomp
    _ ≤ ∑ u : Fin n → Bool,
          ((if K_blk < infectedBlockCount m C (u_trunc u) then (μ u).toReal else 0) +
            ((μ u).toReal * (InformationTheory.defectiveCount u : ℝ)) *
              Real.exp (-(T₁ : ℝ) * InformationTheory.binaryKLDiv ((p₁ : ℝ) * (1 - ε)) (p₁ : ℝ)) +
            (μ u).toReal * B_bad) := Finset.sum_le_sum fun u _ ↦ hpoint u
    _ = (∑ u : Fin n →
      Bool, if K_blk < infectedBlockCount m C (u_trunc u) then (μ u).toReal else 0) +
          (∑ u : Fin n → Bool, (μ u).toReal * (InformationTheory.defectiveCount u : ℝ)) *
            Real.exp (-(T₁ : ℝ) * InformationTheory.binaryKLDiv ((p₁ : ℝ) * (1 - ε)) (p₁ : ℝ)) +
          (∑ u : Fin n → Bool, (μ u).toReal) * B_bad := by
          simp only [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = (μ.toMeasure).real
          {u : Fin n → Bool | K_blk < infectedBlockCount m C (fun j ↦ u ⟨j.1,
            lt_of_lt_of_le j.2 hmC⟩)} +
        (∑ u : Fin n → Bool, (μ u).toReal * (InformationTheory.defectiveCount u : ℝ)) *
          Real.exp (-(T₁ : ℝ) * InformationTheory.binaryKLDiv ((p₁ : ℝ) * (1 - ε)) (p₁ : ℝ)) +
        (n : ℝ) * (1 - (1 - (p₁ : ℝ)) ^ K_blk) ^ ((p₁ : ℝ) * (1 - ε) * (T₁ : ℝ)) +
        ((C * K_blk + C : ℕ) : ℝ) *
          (1 - (p₂' : ℝ) * (1 - (p₂' : ℝ)) ^ (C * K_blk + C)) ^ T₂ := by
          rw [measureReal_pmf_eq_sum_ite, sum_pmf_toReal_eq_one, one_mul]
          simp only [Set.mem_ofPred_eq]
          dsimp only [B_bad]
          ring

end TwoPhaseErrorBound

end Papers.arxiv_2501_12588

end
